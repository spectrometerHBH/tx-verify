-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.EReal.Operations
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
import Kernels.InklingRelDecode.Proof.Ref.EpiFloatExecV5
public import Lemmas.V5.Core.Values
public import Lemmas.V5.Step.OutRun
import Lemmas.V5.Arith
public import Kernels.InklingRelDecode.Proof.Softmax.Data.WindowValues
public import Lemmas.V5.Core.Exec
public import Kernels.InklingRelDecode.Spec
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
public import Kernels.InklingRelDecode.Proof.Lib.Word32

/-! ## Lib.SoftFold -/

section

public section

/-!
The online softmax of the Inkling 2 relative-attention decode kernel computes the plain softmax.

The per-row update is `_verify_softmax` of vLLM `vllm/models/inkling2/ops/attention.py:790-799`.
The state `(m, l, o)` is the running maximum (an `EReal`, `-∞` before the first visible key), the
running denominator and one output dimension of the running numerator, all stored relative to `m`.
A block is the list of its visible keys `(score, value)`; masked keys have weight `0` and are
absent.  The rescale of the old state by `alpha` is skipped (lazy rescaling) while
`alpha_log2 ≥ -8`.

The theorems below show, by induction over the blocks, that after any list of blocks the state is
the plain softmax sums relative to some real `M`:
`l = Σ 2^(sl (s - M))` and `o = Σ 2^(sl (s - M)) v`, so the normalized output `o / l` and the
log2-sum-exp `m * sl + log2 l` equal the ones stated for the plain weights `2^(sl s)`.
-/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib.SoftFold

open Classical

/-- The running state of one row: `m` (row max, `-∞` initially), `l` (denominator), `o` (one
output dimension of the numerator). -/
structure St where
  m : EReal
  l : ℝ
  o : ℝ

/-- The maximum of the scores of a block, `-∞` for an empty block
(`m_new = max(m, tl.max(s, 1))`, source line 790). -/
@[expose] noncomputable def blockMax (blk : List (ℝ × ℝ)) : EReal :=
  blk.foldr (fun p acc => max (p.1 : EReal) acc) ⊥

/-- `m_safe = tl.where(m_new == -inf, 0, m_new)` (source line 791). -/
@[expose] noncomputable def mSafe (mNew : EReal) : ℝ := if mNew = ⊥ then 0 else mNew.toReal

/-- `alpha_log2 = (m - m_safe) * scale_log2` in `EReal` (source line 792); `m = -∞` gives `-∞`. -/
@[expose] noncomputable def alphaLog2 (sl : ℝ) (m mNew : EReal) : EReal :=
  (m - (mSafe mNew : EReal)) * (sl : EReal)

/-- The lazy-rescale test `alpha_log2 >= -8` (source line 793). -/
@[expose] def Keep (a : EReal) : Prop := ((-8 : ℝ) : EReal) ≤ a

/-- `2 ^ alpha_log2` with `2 ^ (-∞) = 0`, for `alpha_log2 < -8` (so never `+∞`). -/
@[expose] noncomputable def pow2 (a : EReal) : ℝ := if a = ⊥ then 0 else (2 : ℝ) ^ a.toReal

/-- One block of the kernel's online softmax (source lines 790-799).

* `alpha = 1` if `keep` else `2 ^ alpha_log2` (line 794);
* `m_use = m` if `keep` else `m_safe` (line 795); when `keep`, `m` is finite, so `m.toReal` is `m`;
* `m' = m` if `keep` else `m_new` (line 796);
* `x_k = scale_log2 * s_k - m_use * scale_log2`, `p_k = 2 ^ x_k` (line 797);
* `l' = l * alpha + Σ p_k`, `o' = o * alpha + Σ p_k v_k` (lines 798-799). -/
@[expose] noncomputable def step (sl : ℝ) (blk : List (ℝ × ℝ)) (st : St) : St :=
  let mNew : EReal := max st.m (blockMax blk)
  let a : EReal := alphaLog2 sl st.m mNew
  let alpha : ℝ := if Keep a then 1 else pow2 a
  let mUse : ℝ := if Keep a then st.m.toReal else mSafe mNew
  let p : (ℝ × ℝ) → ℝ := fun q => (2 : ℝ) ^ (sl * q.1 - mUse * sl)
  { m := if Keep a then st.m else mNew
    l := st.l * alpha + (blk.map p).sum
    o := st.o * alpha + (blk.map fun q => p q * q.2).sum }

/-- The state after a list of blocks. -/
@[expose] noncomputable def run (sl : ℝ) (bs : List (List (ℝ × ℝ))) : St :=
  bs.foldl (fun st blk => step sl blk st) ⟨⊥, 0, 0⟩

/-- The plain softmax weight `2 ^ (scale_log2 * s)`. -/
@[expose] noncomputable def W (sl s : ℝ) : ℝ := (2 : ℝ) ^ (sl * s)

/-- The denominator relative to `M`: `Σ 2^(sl (s - M))`. -/
@[expose] noncomputable def lsum (sl M : ℝ) (A : List (ℝ × ℝ)) : ℝ :=
  (A.map fun q => (2 : ℝ) ^ (sl * (q.1 - M))).sum

/-- The numerator relative to `M`: `Σ 2^(sl (s - M)) v`. -/
@[expose] noncomputable def osum (sl M : ℝ) (A : List (ℝ × ℝ)) : ℝ :=
  (A.map fun q => (2 : ℝ) ^ (sl * (q.1 - M)) * q.2).sum

/-- The invariant after the keys `A` have been processed. -/
@[expose] def Inv (sl : ℝ) (A : List (ℝ × ℝ)) (st : St) : Prop :=
  (A = [] → st = ⟨⊥, 0, 0⟩) ∧
  (A ≠ [] → ∃ M : ℝ, st.m = (M : EReal) ∧ st.l = lsum sl M A ∧ st.o = osum sl M A ∧
    ∀ q ∈ A, q.1 ≤ M + 8 / sl)

theorem blockMax_nil : blockMax [] = ⊥ := rfl

theorem blockMax_real :
    ∀ blk : List (ℝ × ℝ), blk ≠ [] → ∃ b : ℝ, blockMax blk = (b : EReal) ∧ ∀ q ∈ blk, q.1 ≤ b
  | [], h => absurd rfl h
  | q :: t, _ => by
    rcases eq_or_ne t [] with rfl | ht
    · refine ⟨q.1, ?_, by simp⟩
      simp [blockMax]
    · obtain ⟨b, hb, hle⟩ := blockMax_real t ht
      refine ⟨max q.1 b, ?_, ?_⟩
      · have : blockMax (q :: t) = max (q.1 : EReal) (blockMax t) := rfl
        rw [this, hb]
        norm_cast
      · intro r hr
        rcases List.mem_cons.1 hr with rfl | hr
        · exact le_max_left _ _
        · exact (hle r hr).trans (le_max_right _ _)


theorem mSafe_coe (x : ℝ) : mSafe (x : EReal) = x := by
  simp [mSafe]

theorem mSafe_bot : mSafe ⊥ = 0 := by
  simp [mSafe]

theorem not_keep_bot : ¬ Keep ⊥ := by
  simp [Keep]

theorem keep_coe_iff (x : ℝ) : Keep (x : EReal) ↔ -8 ≤ x := by
  simp only [Keep]
  exact EReal.coe_le_coe_iff

theorem step_nil_bot (sl : ℝ) (hsl : 0 < sl) : step sl [] ⟨⊥, 0, 0⟩ = ⟨⊥, 0, 0⟩ := by
  have ha : alphaLog2 sl ⊥ (max ⊥ (blockMax [])) = ⊥ := by
    simp [alphaLog2, blockMax_nil, mSafe_bot, EReal.bot_mul_coe_of_pos hsl]
  simp [step, blockMax_nil, mSafe_bot, pow2]

theorem step_nil_coe (sl : ℝ) (M l o : ℝ) :
    step sl [] ⟨(M : EReal), l, o⟩ = ⟨(M : EReal), l, o⟩ := by
  have hm : max (M : EReal) (blockMax []) = (M : EReal) := by
    simp [blockMax_nil]
  have ha : alphaLog2 sl (M : EReal) (max (M : EReal) (blockMax [])) = ((0 : ℝ) : EReal) := by
    simp [alphaLog2, hm, mSafe_coe]
  have hk : Keep (alphaLog2 sl (M : EReal) (max (M : EReal) (blockMax []))) := by
    rw [ha, keep_coe_iff]; norm_num
  simp [step, hk]


theorem alphaLog2_coe_coe (sl M M2 : ℝ) :
    alphaLog2 sl (M : EReal) (M2 : EReal) = (((M - M2) * sl : ℝ) : EReal) := by
  rw [alphaLog2, mSafe_coe]
  norm_cast

/-- The exponent of the rescale factor of a finite state against a block with maximum `b`. -/
theorem alphaLog2_coe (sl M b : ℝ) {blk : List (ℝ × ℝ)} (hb : blockMax blk = (b : EReal)) :
    alphaLog2 sl (M : EReal) (max (M : EReal) (blockMax blk)) =
      (((M - max M b) * sl : ℝ) : EReal) := by
  have hm : max (M : EReal) (blockMax blk) = ((max M b : ℝ) : EReal) := by
    rw [hb]; norm_cast
  rw [alphaLog2, hm, mSafe_coe]
  norm_cast

theorem pow2_coe (x : ℝ) : pow2 (x : EReal) = (2 : ℝ) ^ x := by
  simp [pow2]

theorem step_keep (sl M b l o : ℝ) {blk : List (ℝ × ℝ)} (hb : blockMax blk = (b : EReal))
    (hk : -8 ≤ (M - max M b) * sl) :
    step sl blk ⟨(M : EReal), l, o⟩ =
      ⟨(M : EReal), l + (blk.map fun q => (2 : ℝ) ^ (sl * q.1 - M * sl)).sum,
        o + (blk.map fun q => (2 : ℝ) ^ (sl * q.1 - M * sl) * q.2).sum⟩ := by
  have hk' : Keep (((M - max M b) * sl : ℝ) : EReal) := (keep_coe_iff _).2 hk
  simp only [step, alphaLog2_coe sl M b hb, hk', ite_true, EReal.toReal_coe, mul_one]

theorem step_nokeep (sl M b l o : ℝ) {blk : List (ℝ × ℝ)} (hb : blockMax blk = (b : EReal))
    (hk : ¬ -8 ≤ (M - max M b) * sl) :
    step sl blk ⟨(M : EReal), l, o⟩ =
      ⟨((max M b : ℝ) : EReal),
        l * (2 : ℝ) ^ ((M - max M b) * sl) +
          (blk.map fun q => (2 : ℝ) ^ (sl * q.1 - max M b * sl)).sum,
        o * (2 : ℝ) ^ ((M - max M b) * sl) +
          (blk.map fun q => (2 : ℝ) ^ (sl * q.1 - max M b * sl) * q.2).sum⟩ := by
  have hm : max (M : EReal) (blockMax blk) = ((max M b : ℝ) : EReal) := by
    rw [hb]; norm_cast
  have hk' : ¬ Keep (((M - max M b) * sl : ℝ) : EReal) := fun h => hk ((keep_coe_iff _).1 h)
  simp only [step, hm, alphaLog2_coe_coe, hk', ite_false, pow2_coe, mSafe_coe]

theorem step_bot (sl b l o : ℝ) (hsl : 0 < sl) {blk : List (ℝ × ℝ)}
    (hb : blockMax blk = (b : EReal)) :
    step sl blk ⟨⊥, l, o⟩ =
      ⟨(b : EReal), (blk.map fun q => (2 : ℝ) ^ (sl * q.1 - b * sl)).sum,
        (blk.map fun q => (2 : ℝ) ^ (sl * q.1 - b * sl) * q.2).sum⟩ := by
  have hm : max (⊥ : EReal) (blockMax blk) = (b : EReal) := by
    rw [hb]; exact max_eq_right bot_le
  have ha : alphaLog2 sl ⊥ (b : EReal) = ⊥ := by
    simp [alphaLog2, mSafe_coe, EReal.bot_mul_coe_of_pos hsl]
  simp only [step, hm, ha, not_keep_bot, ite_false, mSafe_coe, pow2, ite_true, mul_zero, zero_add]


theorem lsum_eq (sl M : ℝ) (blk : List (ℝ × ℝ)) :
    lsum sl M blk = (blk.map fun q => (2 : ℝ) ^ (sl * q.1 - M * sl)).sum := by
  unfold lsum
  congr 1
  apply List.map_congr_left
  intro q _
  congr 1
  ring

theorem osum_eq (sl M : ℝ) (blk : List (ℝ × ℝ)) :
    osum sl M blk = (blk.map fun q => (2 : ℝ) ^ (sl * q.1 - M * sl) * q.2).sum := by
  unfold osum
  congr 1
  apply List.map_congr_left
  intro q _
  congr 1
  congr 1
  ring

theorem lsum_append (sl M : ℝ) (A B : List (ℝ × ℝ)) :
    lsum sl M (A ++ B) = lsum sl M A + lsum sl M B := by
  simp [lsum, List.sum_append]

theorem osum_append (sl M : ℝ) (A B : List (ℝ × ℝ)) :
    osum sl M (A ++ B) = osum sl M A + osum sl M B := by
  simp [osum, List.sum_append]

theorem rpow_rescale (sl M M2 s : ℝ) :
    (2 : ℝ) ^ (sl * (s - M2)) = (2 : ℝ) ^ (sl * (s - M)) * (2 : ℝ) ^ ((M - M2) * sl) := by
  rw [← Real.rpow_add (by norm_num)]
  congr 1
  ring

/-- Moving the reference point from `M` to `M2` multiplies the denominator by `2^((M-M2) sl)`. -/
theorem lsum_rescale (sl M M2 : ℝ) (A : List (ℝ × ℝ)) :
    lsum sl M2 A = lsum sl M A * (2 : ℝ) ^ ((M - M2) * sl) := by
  unfold lsum
  rw [← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  intro q _
  exact rpow_rescale ..

theorem osum_rescale (sl M M2 : ℝ) (A : List (ℝ × ℝ)) :
    osum sl M2 A = osum sl M A * (2 : ℝ) ^ ((M - M2) * sl) := by
  unfold osum
  rw [← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  intro q _
  rw [rpow_rescale sl M M2 q.1]
  ring

theorem step_empty (sl : ℝ) (hsl : 0 < sl) {A : List (ℝ × ℝ)} {st : St} (h : Inv sl A st) :
    step sl [] st = st := by
  by_cases hA : A = []
  · rw [h.1 hA]
    exact step_nil_bot sl hsl
  · obtain ⟨M, hm, hl, ho, -⟩ := h.2 hA
    obtain ⟨m, l, o⟩ := st
    dsimp only at hm
    subst hm
    exact step_nil_coe sl M l o

theorem step_inv (sl : ℝ) (hsl : 0 < sl) {A : List (ℝ × ℝ)} {st : St} (h : Inv sl A st)
    (blk : List (ℝ × ℝ)) : Inv sl (A ++ blk) (step sl blk st) := by
  rcases eq_or_ne blk [] with rfl | hbl
  · rw [step_empty sl hsl h, List.append_nil]
    exact h
  obtain ⟨b, hb, hle⟩ := blockMax_real blk hbl
  have hpos : 0 < 8 / sl := by positivity
  by_cases hA : A = []
  · subst hA
    rw [h.1 rfl, step_bot sl b 0 0 hsl hb, List.nil_append]
    refine ⟨fun h => absurd h hbl, fun _ => ⟨b, rfl, (lsum_eq ..).symm, (osum_eq ..).symm, ?_⟩⟩
    intro q hq
    linarith [hle q hq]
  obtain ⟨M, hm, hl, ho, hbd⟩ := h.2 hA
  obtain ⟨m, l, o⟩ := st
  dsimp only at hm hl ho
  subst hm hl ho
  have hne : A ++ blk ≠ [] := by simp [hbl]
  by_cases hk : -8 ≤ (M - max M b) * sl
  · rw [step_keep sl M b _ _ hb hk]
    refine ⟨fun h => absurd h hne, fun _ => ⟨M, rfl, ?_, ?_, ?_⟩⟩
    · rw [lsum_append, lsum_eq sl M blk]
    · rw [osum_append, osum_eq sl M blk]
    · intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · exact hbd q hq
      · have h1 : (max M b - M) * sl ≤ 8 := by nlinarith
        have h2 : max M b - M ≤ 8 / sl := (le_div_iff₀ hsl).2 h1
        linarith [hle q hq, le_max_right M b]
  · rw [step_nokeep sl M b _ _ hb hk]
    refine ⟨fun h => absurd h hne, fun _ => ⟨max M b, rfl, ?_, ?_, ?_⟩⟩
    · rw [lsum_append, lsum_rescale sl M (max M b), lsum_eq sl (max M b) blk]
    · rw [osum_append, osum_rescale sl M (max M b), osum_eq sl (max M b) blk]
    · intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · linarith [hbd q hq, le_max_left M b]
      · linarith [hle q hq, le_max_right M b]

/-- The invariant holds after every list of blocks. -/
theorem foldl_inv (sl : ℝ) (hsl : 0 < sl) (bs : List (List (ℝ × ℝ))) :
    ∀ (A : List (ℝ × ℝ)) (st : St), Inv sl A st →
      Inv sl (A ++ bs.flatten) (bs.foldl (fun st blk => step sl blk st) st) := by
  induction bs with
  | nil => intro A st h; simpa using h
  | cons blk bs ih =>
    intro A st h
    have := ih (A ++ blk) _ (step_inv sl hsl h blk)
    simpa [List.append_assoc] using this

theorem run_inv (sl : ℝ) (hsl : 0 < sl) (bs : List (List (ℝ × ℝ))) :
    Inv sl bs.flatten (run sl bs) := by
  have := foldl_inv sl hsl bs [] ⟨⊥, 0, 0⟩ ⟨fun _ => rfl, fun h => absurd rfl h⟩
  simpa [run] using this


/-- With no visible key the state is the initial one. -/
theorem fold_empty (sl : ℝ) (hsl : 0 < sl) (bs : List (List (ℝ × ℝ))) (h : bs.flatten = []) :
    (run sl bs).l = 0 ∧ (run sl bs).o = 0 ∧ (run sl bs).m = ⊥ := by
  have := (run_inv sl hsl bs).1 h
  rw [this]
  exact ⟨rfl, rfl, rfl⟩

/-- After the blocks `bs` the state is the plain softmax sums relative to a finite `M`, which is
within `8 / sl` of the largest score (lazy rescaling). -/
theorem fold_invariant (sl : ℝ) (hsl : 0 < sl) (bs : List (List (ℝ × ℝ)))
    (h : bs.flatten ≠ []) :
    ∃ M : ℝ, (run sl bs).m = (M : EReal) ∧
      (run sl bs).l = (bs.flatten.map fun q => (2 : ℝ) ^ (sl * (q.1 - M))).sum ∧
      (run sl bs).o = (bs.flatten.map fun q => (2 : ℝ) ^ (sl * (q.1 - M)) * q.2).sum ∧
      ∀ q ∈ bs.flatten, q.1 ≤ M + 8 / sl :=
  (run_inv sl hsl bs).2 h

theorem lsum_eq_div (sl M : ℝ) (A : List (ℝ × ℝ)) :
    lsum sl M A = (A.map fun q => W sl q.1).sum / (2 : ℝ) ^ (sl * M) := by
  rw [div_eq_mul_inv, ← List.sum_map_mul_right]
  unfold lsum
  congr 1
  apply List.map_congr_left
  intro q _
  rw [W, mul_sub, Real.rpow_sub (by norm_num), div_eq_mul_inv]

theorem osum_eq_div (sl M : ℝ) (A : List (ℝ × ℝ)) :
    osum sl M A = (A.map fun q => W sl q.1 * q.2).sum / (2 : ℝ) ^ (sl * M) := by
  rw [div_eq_mul_inv, ← List.sum_map_mul_right]
  unfold osum
  congr 1
  apply List.map_congr_left
  intro q _
  rw [W, mul_sub, Real.rpow_sub (by norm_num), div_eq_mul_inv]
  ring

theorem sumW_pos (sl : ℝ) {A : List (ℝ × ℝ)} (h : A ≠ []) :
    0 < (A.map fun q => W sl q.1).sum := by
  apply List.sum_pos
  · intro x hx
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hx
    exact Real.rpow_pos_of_pos (by norm_num) _
  · simpa using h

/-- The normalized output `o / l` is the plain softmax-weighted average, and `l > 0`. -/
theorem fold_normalized (sl : ℝ) (hsl : 0 < sl) (bs : List (List (ℝ × ℝ)))
    (h : bs.flatten ≠ []) :
    (run sl bs).o / (run sl bs).l =
        (bs.flatten.map fun q => W sl q.1 * q.2).sum / (bs.flatten.map fun q => W sl q.1).sum ∧
      0 < (run sl bs).l := by
  obtain ⟨M, -, hl, ho, -⟩ := fold_invariant sl hsl bs h
  have hl' : (run sl bs).l = lsum sl M bs.flatten := hl
  have ho' : (run sl bs).o = osum sl M bs.flatten := ho
  have hc : 0 < (2 : ℝ) ^ (sl * M) := Real.rpow_pos_of_pos (by norm_num) _
  have hS := sumW_pos sl h
  refine ⟨?_, ?_⟩
  · rw [hl', ho', lsum_eq_div, osum_eq_div]
    exact div_div_div_cancel_right₀ hc.ne' _ _
  · rw [hl', lsum_eq_div]
    exact div_pos hS hc

/-- The log2-sum-exp `m * sl + log2 l` is the one of the plain weights. -/
theorem fold_lse (sl : ℝ) (hsl : 0 < sl) (bs : List (List (ℝ × ℝ))) (h : bs.flatten ≠ []) :
    ((run sl bs).m).toReal * sl + Real.logb 2 (run sl bs).l =
      Real.logb 2 (bs.flatten.map fun q => W sl q.1).sum := by
  obtain ⟨M, hm, hl, -, -⟩ := fold_invariant sl hsl bs h
  have hl' : (run sl bs).l = lsum sl M bs.flatten := hl
  have hc : 0 < (2 : ℝ) ^ (sl * M) := Real.rpow_pos_of_pos (by norm_num) _
  have hS := sumW_pos sl h
  rw [hm, hl', lsum_eq_div, Real.logb_div hS.ne' hc.ne', Real.logb_rpow (by norm_num)
    (by norm_num), EReal.toReal_coe]
  ring

end PTX.Kernels.InklingRelDecode.Proof.Lib.SoftFold

end
end

/-! ## Lib.SoftRow -/

section

public section

/-!
# The row fold against the specification's sums

The blocks of a row are the blocks `s + i * splits` for `i < numIters`; block `i` holds the visible
keys in key order, each as the pair `(scale * S + bias, V[k, d])`. `SoftFold.run` of that list of
blocks is the kernel's `(m, l, o)` state, and its sums are the specification's `rowSum` and
`numerator` (`weight` is `SoftFold.W` of `log2eF32`).
-/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib.SoftRow

open Classical Finset

/-- The visible keys of iteration `i`. -/
@[expose] noncomputable def blockKeys (P : Params) (r s tok i : Nat) : Finset Nat :=
  (keys P r s tok).filter fun k => k / 128 = s + i * P.splits

/-- The `(logit, value)` pair of a key for head `h`, dimension `d`. -/
@[expose] noncomputable def pair (P : Params) (r tok h d k : Nat) : ℝ × ℝ :=
  (P.scale * score P r tok h k + bias P r tok h k, P.vVal r (h / group) k d)

/-- Block `i` of the row. -/
@[expose] noncomputable def blockList (P : Params) (r s tok h d i : Nat) : List (ℝ × ℝ) :=
  ((blockKeys P r s tok i).sort (· ≤ ·)).map (pair P r tok h d)

/-- The blocks of the row. -/
@[expose] noncomputable def rowBlocks (P : Params) (r s tok h d : Nat) : List (List (ℝ × ℝ)) :=
  (List.range (P.numIters r s)).map (blockList P r s tok h d)

/-- The kernel's final state of a row. -/
@[expose] noncomputable def rowState (P : Params) (r s tok h d : Nat) : SoftFold.St :=
  SoftFold.run log2eF32 (rowBlocks P r s tok h d)

private theorem sum_blocks (P : Params) (r s tok h d : Nat) (F : ℝ × ℝ → ℝ) :
    ((rowBlocks P r s tok h d).flatten.map F).sum =
      ∑ i ∈ range (P.numIters r s), ∑ k ∈ blockKeys P r s tok i, F (pair P r tok h d k) := by
  have key : ∀ n : Nat, (((List.range n).map (blockList P r s tok h d)).flatten.map F).sum =
      ∑ i ∈ range n, ∑ k ∈ blockKeys P r s tok i, F (pair P r tok h d k) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.flatten_append, List.map_append,
        List.sum_append, ih, sum_range_succ]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, blockList, List.map_map]
      congr 1
      rw [← List.sum_toFinset _ (sort_nodup _ _), sort_toFinset]
      rfl
  exact key _

private theorem mem_keys {P : Params} {r s tok k : Nat} :
    k ∈ keys P r s tok ↔ k < P.blocks r * 128 ∧ P.inSplit r s k ∧ k ≤ P.past r + tok := by
  simp [keys]

private theorem blockKeys_eq (P : Params) (hsp : 0 < P.splits) (r s tok i : Nat) :
    blockKeys P r s tok i =
      (keys P r s tok).filter fun k => (k / 128 - s) / P.splits = i := by
  ext k
  rw [blockKeys, mem_filter, mem_filter]
  refine and_congr_right fun hk => ?_
  obtain ⟨-, ⟨h1, h2, -⟩, -⟩ := mem_keys.1 hk
  constructor
  · intro h5
    rw [h5]
    simp [Nat.mul_div_cancel _ hsp]
  · intro h5
    have := Nat.div_add_mod (k / 128 - s) P.splits
    rw [h2, h5, Nat.mul_comm] at this
    omega

private theorem sum_keys (P : Params) (hsp : 0 < P.splits) (r s tok h d : Nat)
    (F : ℝ × ℝ → ℝ) :
    ((rowBlocks P r s tok h d).flatten.map F).sum =
      ∑ k ∈ keys P r s tok, F (pair P r tok h d k) := by
  rw [sum_blocks]
  simp only [blockKeys_eq P hsp]
  refine sum_fiberwise_of_maps_to (g := fun k => (k / 128 - s) / P.splits) ?_
    (fun k => F (pair P r tok h d k))
  intro k hk
  obtain ⟨-, hs, -⟩ := mem_keys.1 hk
  obtain ⟨-, i, hi, hk3⟩ := (numIters_spec (r := r) (s := s) (k := k) hsp).1 hs
  rw [mem_range]
  have : (k / 128 - s) / P.splits = i := by rw [hk3]; simp [Nat.mul_div_cancel _ hsp]
  rw [this]
  exact hi

theorem log2e_pos : 0 < log2eF32 := by norm_num [log2eF32]

private theorem flat_sum (P : Params) (hsp : 0 < P.splits) (r s tok h d : Nat) :
    ((rowBlocks P r s tok h d).flatten.map fun q => SoftFold.W log2eF32 q.1).sum =
        rowSum P r s tok h ∧
      ((rowBlocks P r s tok h d).flatten.map fun q => SoftFold.W log2eF32 q.1 * q.2).sum =
        numerator P r s tok h d :=
  ⟨sum_keys P hsp r s tok h d _, sum_keys P hsp r s tok h d _⟩

/-- A row with no visible key has the empty state, any other row has a positive denominator. -/
theorem rowSum_zero_iff (P : Params) (hsp : 0 < P.splits) (r s tok h d : Nat) :
    rowSum P r s tok h = 0 ↔ (rowState P r s tok h d).l = 0 := by
  obtain ⟨hS, -⟩ := flat_sum P hsp r s tok h d
  by_cases e : (rowBlocks P r s tok h d).flatten = []
  · rw [e] at hS
    simp only [List.map_nil, List.sum_nil] at hS
    exact iff_of_true hS.symm (SoftFold.fold_empty _ log2e_pos _ e).1
  · obtain ⟨-, hl⟩ := SoftFold.fold_normalized _ log2e_pos _ e
    rw [← hS]
    exact iff_of_false (SoftFold.sumW_pos _ e).ne' hl.ne'

/-- **The normalized output of the row fold is `oPart`.** -/
theorem oPart_eq (P : Params) (hsp : 0 < P.splits) (r s tok h d : Nat) :
    oPart P r s tok h d = (rowState P r s tok h d).o / (rowState P r s tok h d).l := by
  obtain ⟨hS, hN⟩ := flat_sum P hsp r s tok h d
  by_cases e : (rowBlocks P r s tok h d).flatten = []
  · obtain ⟨hl, ho, -⟩ := SoftFold.fold_empty _ log2e_pos _ e
    have : rowSum P r s tok h = 0 := (rowSum_zero_iff P hsp r s tok h d).2 hl
    have ho' : (rowState P r s tok h d).o = 0 := ho
    simp [oPart, this, ho']
  · obtain ⟨hq, -⟩ := SoftFold.fold_normalized _ log2e_pos _ e
    have : rowSum P r s tok h ≠ 0 := by
      rw [← hS]
      exact (SoftFold.sumW_pos _ e).ne'
    simp only [oPart, this, ↓reduceIte]
    rw [← hS, ← hN]
    exact hq.symm

/-- **The log2 normalizer of a nonempty row is the fold's `m * sl + log2 l`.** -/
theorem lsePart_eq (P : Params) (hsp : 0 < P.splits) (r s tok h d : Nat)
    (nz : rowSum P r s tok h ≠ 0) :
    lsePart P r s tok h = (rowState P r s tok h d).m.toReal * log2eF32 +
      Real.logb 2 (rowState P r s tok h d).l := by
  obtain ⟨hS, -⟩ := flat_sum P hsp r s tok h d
  have e : (rowBlocks P r s tok h d).flatten ≠ [] := by
    intro e
    rw [e] at hS
    exact nz (by simpa using hS.symm)
  rw [lsePart, ← hS]
  exact (SoftFold.fold_lse _ log2e_pos _ e).symm

end PTX.Kernels.InklingRelDecode.Proof.Lib.SoftRow

end
end

/-! ## Lib.SoftScale -/

section

public section

/-!
# The kernel works in the unscaled domain

The kernel keeps its scores as `s' = S + bias / scale` and multiplies by `scale_log2 = scale * c`,
so its running maximum is the specification's divided by `scale`. `step` is the same function in
both domains: the step of the scaled state on the scaled blocks (constant `sl`) is the scaled step
of the kernel's state with constant `scale * sl` (`run_scale`).
-/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib.SoftFold

open Classical

/-- The state with the maximum multiplied by `c`. -/
@[expose] noncomputable def scaleSt (c : ℝ) (st : St) : St := ⟨(c : EReal) * st.m, st.l, st.o⟩

/-- The blocks with every score multiplied by `c`. -/
@[expose]
def scaleBlk (c : ℝ) (blk : List (ℝ × ℝ)) : List (ℝ × ℝ) := blk.map fun q => (c * q.1, q.2)

theorem cmul_mono {c : ℝ} (hc : 0 < c) : Monotone (fun x : EReal => (c : EReal) * x) := by
  intro a b h
  induction a using EReal.rec <;> induction b using EReal.rec <;>
    simp [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_top_of_pos hc] at h ⊢
  norm_cast at h ⊢
  exact mul_le_mul_of_nonneg_left h hc.le

theorem cmul_max {c : ℝ} (hc : 0 < c) (a b : EReal) :
    (c : EReal) * max a b = max ((c : EReal) * a) ((c : EReal) * b) :=
  (cmul_mono hc).map_max

theorem cmul_bot {c : ℝ} (hc : 0 < c) : (c : EReal) * ⊥ = ⊥ := EReal.coe_mul_bot_of_pos hc

theorem cmul_eq_bot {c : ℝ} (hc : 0 < c) (x : EReal) : (c : EReal) * x = ⊥ ↔ x = ⊥ := by
  induction x using EReal.rec <;> simp [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_top_of_pos hc,
    ← EReal.coe_mul]

theorem blockMax_scale {c : ℝ} (hc : 0 < c) (blk : List (ℝ × ℝ)) :
    blockMax (scaleBlk c blk) = (c : EReal) * blockMax blk := by
  induction blk with
  | nil => simp [scaleBlk, blockMax, cmul_bot hc]
  | cons q t ih =>
    have h : blockMax (scaleBlk c (q :: t)) =
        max ((c * q.1 : ℝ) : EReal) (blockMax (scaleBlk c t)) := rfl
    rw [h, ih]
    change _ = (c : EReal) * max (q.1 : EReal) (blockMax t)
    rw [cmul_max hc, EReal.coe_mul]

theorem mSafe_scale {c : ℝ} (hc : 0 < c) (x : EReal) :
    mSafe ((c : EReal) * x) = c * mSafe x := by
  by_cases h : x = ⊥
  · simp [h, cmul_bot hc, mSafe]
  · have h' : (c : EReal) * x ≠ ⊥ := fun e => h ((cmul_eq_bot hc x).mp e)
    simp only [mSafe, h, h', ite_false]
    induction x using EReal.rec with
    | bot => exact absurd rfl h
    | coe r => rw [← EReal.coe_mul, EReal.toReal_coe, EReal.toReal_coe]
    | top => simp [EReal.coe_mul_top_of_pos hc]

theorem alphaLog2_scale {c sl : ℝ} (hc : 0 < c) (hsl : 0 < sl) (m mn : EReal) :
    alphaLog2 sl ((c : EReal) * m) ((c : EReal) * mn) = alphaLog2 (c * sl) m mn := by
  unfold alphaLog2
  rw [mSafe_scale hc]
  induction m using EReal.rec with
  | bot =>
    rw [cmul_bot hc, EReal.bot_sub, EReal.bot_sub, EReal.bot_mul_coe_of_pos hsl,
      EReal.bot_mul_coe_of_pos (mul_pos hc hsl)]
  | coe r =>
    rw [← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_mul]
    congr 1; ring
  | top =>
    rw [EReal.coe_mul_top_of_pos hc, EReal.top_sub_coe, EReal.top_sub_coe,
      EReal.top_mul_coe_of_pos hsl, EReal.top_mul_coe_of_pos (mul_pos hc hsl)]

theorem toReal_cmul {c : ℝ} (hc : 0 < c) (x : EReal) : ((c : EReal) * x).toReal = c * x.toReal := by
  induction x using EReal.rec with
  | bot => simp [cmul_bot hc]
  | coe r => rw [← EReal.coe_mul, EReal.toReal_coe, EReal.toReal_coe]
  | top => simp [EReal.coe_mul_top_of_pos hc]

theorem step_scale {c sl : ℝ} (hc : 0 < c) (hsl : 0 < sl) (blk : List (ℝ × ℝ)) (st : St) :
    step sl (scaleBlk c blk) (scaleSt c st) = scaleSt c (step (c * sl) blk st) := by
  have hm : max ((c : EReal) * st.m) (blockMax (scaleBlk c blk)) =
      (c : EReal) * max st.m (blockMax blk) := by rw [blockMax_scale hc, cmul_max hc]
  have hp : ∀ u : ℝ, (scaleBlk c blk).map (fun q => (2 : ℝ) ^ (sl * q.1 - c * u * sl)) =
      blk.map (fun q => (2 : ℝ) ^ (c * sl * q.1 - u * (c * sl))) := by
    intro u
    simp only [scaleBlk, List.map_map]
    refine List.map_congr_left fun q _ => ?_
    simp only [Function.comp]
    congr 1; ring
  have ho : ∀ u : ℝ, (scaleBlk c blk).map (fun q => (2 : ℝ) ^ (sl * q.1 - c * u * sl) * q.2) =
      blk.map (fun q => (2 : ℝ) ^ (c * sl * q.1 - u * (c * sl)) * q.2) := by
    intro u
    simp only [scaleBlk, List.map_map]
    refine List.map_congr_left fun q _ => ?_
    simp only [Function.comp]
    congr 2; ring
  simp only [step, scaleSt, hm, alphaLog2_scale hc hsl, mSafe_scale hc, toReal_cmul hc]
  split_ifs <;> simp [hp, ho]

theorem run_scale {c sl : ℝ} (hc : 0 < c) (hsl : 0 < sl) (bs : List (List (ℝ × ℝ))) :
    run sl (bs.map (scaleBlk c)) = scaleSt c (run (c * sl) bs) := by
  have h0 : (⟨⊥, 0, 0⟩ : St) = scaleSt c ⟨⊥, 0, 0⟩ := by simp [scaleSt, cmul_bot hc]
  suffices ∀ st, List.foldl (fun st blk => step sl blk st) (scaleSt c st) (bs.map (scaleBlk c)) =
      scaleSt c (List.foldl (fun st blk => step (c * sl) blk st) st bs) by
    unfold run; have := this ⟨⊥, 0, 0⟩; rw [← h0] at this; exact this
  induction bs with
  | nil => intro st; rfl
  | cons b t ih => intro st; simp only [List.map_cons, List.foldl_cons]; rw [step_scale hc hsl, ih]

end PTX.Kernels.InklingRelDecode.Proof.Lib.SoftFold

end
end

/-! ## Lib.SoftmaxMaximum -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.SoftmaxMaximum
open PTX PTX.Assumption Ref.Vals

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! ### The data `classify` gives -/

/-- A datum other than the number `0` written as `.fin` (the decoder writes it `.zero`). -/
private def _root_.PTX.FVal.FiniteNonzero : FVal → Prop
  | .fin q => q ≠ 0
  | _ => True

private theorem fieldVal_nz (eb mb F : Nat) (neg : Bool)
    : (Layout.fieldVal eb mb F neg).FiniteNonzero := by
  unfold Layout.fieldVal
  split_ifs with hF hn
  · trivial
  · exact neg_ne_zero.mpr (Layout.magnitude_pos (eb := eb) (mb := mb) (Nat.pos_of_ne_zero hF)).ne'
  · exact (Layout.magnitude_pos (eb := eb) (mb := mb) (Nat.pos_of_ne_zero hF)).ne'

private theorem decode_nz {eb mb : Nat} {signed : Bool} {sp : Specials} {n : Nat} {v : FVal}
    (h : (Layout.binary eb mb signed sp).decode n = some v) : v.FiniteNonzero := by
  rcases Layout.decode_binary_cases h with h1 | h1 | ⟨h1, -⟩ <;> subst h1
  · trivial
  · exact fieldVal_nz _ _ _ _
  · trivial

private theorem classify_nz {fmt : FloatFmt} {v : Value} {x : FVal} (h : classify fmt v = .ok x) :
    x.FiniteNonzero := by
  unfold classify at h
  split at h
  · split_ifs at h
    cases h; trivial
  · split at h
    · split_ifs at h
      split at h
      · rename_i y hy
        cases h
        cases fmt <;> exact decode_nz hy
      · cases h
    · cases h

/-! ### `max_num` on the data -/

/-- `max_num` (`FVal.minMax true false`). -/
private def mx (x y : FVal) : FVal := FVal.minMax true false x y

local macro "fcases" x:ident : tactic => `(tactic| rcases $x:ident with ⟨_ | _⟩ | _ | ⟨_ | _⟩ | _)

/-- Unfold `FVal.lt` to propositions, then the numbers. -/
local macro "ltp" : tactic => `(tactic| (
  simp only [FVal.lt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.not_eq_true, ← Bool.not_eq_true, not_or, not_and] at *
  simp_all [FVal.toRat, FVal.FiniteNonzero, FVal.isNaN]))

private theorem lt_irrefl (x : FVal) : ¬ FVal.lt true x x = true := by
  fcases x <;> ltp

private theorem lt_asymm {x y : FVal} (h : FVal.lt true x y = true)
    : ¬ FVal.lt true y x = true := by
  fcases x <;> fcases y <;> ltp <;> linarith

private theorem lt_trans {x y z : FVal} (h1 : FVal.lt true x y = true)
    (h2 : FVal.lt true y z = true) :
    FVal.lt true x z = true := by
  fcases x <;> fcases y <;> fcases z <;> ltp <;> linarith

private theorem lt_total {x y : FVal} (hx : x.isNaN = false) (hy : y.isNaN = false)
    (nx : x.FiniteNonzero)
    (ny : y.FiniteNonzero) (hne : x ≠ y) : FVal.lt true x y = true ∨ FVal.lt true y x = true := by
  fcases x <;> fcases y <;>
    simp only [FVal.lt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] <;>
    simp only [FVal.toRat] <;> simp_all [FVal.FiniteNonzero, FVal.isNaN] <;>
    (first | exact lt_or_gt_of_ne hne | exact lt_or_gt_of_ne nx | exact lt_or_gt_of_ne ny |
      exact (lt_or_gt_of_ne nx).symm | exact (lt_or_gt_of_ne ny).symm |
      exact fun h => nx h.symm | exact fun h => ny h.symm | exact Ne.symm nx | exact Ne.symm ny |
      skip)

private theorem lt_tri {x y : FVal} (hx : x.isNaN = false) (hy : y.isNaN = false)
    (nx : x.FiniteNonzero)
    (ny : y.FiniteNonzero) : FVal.lt true x y = true ∨ x = y ∨ FVal.lt true y x = true := by
  by_cases h : x = y
  · exact .inr (.inl h)
  · rcases lt_total hx hy nx ny h with h | h
    · exact .inl h
    · exact .inr (.inr h)

private theorem mx_num {x y : FVal} (hx : x.isNaN = false) (hy : y.isNaN = false) :
    mx x y = if FVal.lt true y x then x else y := by
  simp [mx, FVal.minMax, hx, hy]

private theorem mx_nanL {x y : FVal} (hx : x.isNaN = true) :
    mx x y = if y.isNaN then .nan none else y := by
  cases hy : y.isNaN <;> simp [mx, FVal.minMax, hx, hy]

private theorem mx_nanR {x y : FVal} (hx : x.isNaN = false) (hy : y.isNaN = true) : mx x y = x := by
  simp [mx, FVal.minMax, hx, hy]

private theorem mx_isNaN {x y : FVal} : (mx x y).isNaN = (x.isNaN && y.isNaN) := by
  cases hx : x.isNaN <;> cases hy : y.isNaN
  · rw [mx_num hx hy]; split <;> simp [hx, hy]
  · rw [mx_nanR hx hy, hx]; rfl
  · rw [mx_nanL hx, hy]; simp [hy]
  · rw [mx_nanL hx, hy]; rfl

private theorem mx_nz {x y : FVal}
    (nx : x.FiniteNonzero) (ny : y.FiniteNonzero) : (mx x y).FiniteNonzero := by
  cases hx : x.isNaN <;> cases hy : y.isNaN
  · rw [mx_num hx hy]; split <;> assumption
  · rw [mx_nanR hx hy]; exact nx
  · rw [mx_nanL hx, hy]; exact ny
  · rw [mx_nanL hx, hy]; trivial

private theorem mx_comm {x y : FVal}
    (nx : x.FiniteNonzero) (ny : y.FiniteNonzero) : mx x y = mx y x := by
  cases hx : x.isNaN <;> cases hy : y.isNaN
  · rw [mx_num hx hy, mx_num hy hx]
    rcases lt_tri hx hy nx ny with h | rfl | h
    · simp [h, lt_asymm h]
    · rfl
    · simp [h, lt_asymm h]
  · rw [mx_nanR hx hy, mx_nanL hy, hx]; rfl
  · rw [mx_nanL hx, mx_nanR hy hx, hy]; rfl
  · rw [mx_nanL hx, mx_nanL hy, hx, hy]; rfl

/-- `m` is a datum of `S` that no datum of `S` is above. -/
private def Top (m : FVal) (S : List FVal) : Prop := m ∈ S ∧ ∀ u ∈ S, ¬ FVal.lt true m u = true

private theorem top_unique {S : List FVal} (hS : ∀ u ∈ S, u.isNaN = false ∧ u.FiniteNonzero)
    {m m' : FVal}
    (h : Top m S) (h' : Top m' S) : m = m' := by
  by_contra hne
  obtain ⟨a, b⟩ := hS m h.1
  obtain ⟨a', b'⟩ := hS m' h'.1
  rcases lt_total a a' b b' hne with hl | hl
  · exact h.2 m' h'.1 hl
  · exact h'.2 m h.1 hl

private theorem notlt_trans {a b c : FVal} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (na : a.FiniteNonzero) (nb : b.FiniteNonzero) (h1 : ¬ FVal.lt true a b = true)
    (h2 : ¬ FVal.lt true b c = true) :
    ¬ FVal.lt true a c = true := by
  intro h
  by_cases e : a = b
  · subst e; exact h2 h
  · rcases lt_total ha hb na nb e with hl | hl
    · exact h1 hl
    · exact h2 (lt_trans hl h)

private theorem mx_top {x y : FVal} (hx : x.isNaN = false) (hy : y.isNaN = false) :
    (mx x y = x ∨ mx x y = y) ∧ ¬ FVal.lt true (mx x y) x = true ∧
      ¬ FVal.lt true (mx x y) y = true := by
  rw [mx_num hx hy]
  split
  · rename_i h
    exact ⟨.inl rfl, lt_irrefl x, lt_asymm h⟩
  · rename_i h
    exact ⟨.inr rfl, h, lt_irrefl y⟩

private theorem mx_top3 {x y z : FVal} (hx : x.isNaN = false) (hy : y.isNaN = false)
    (hz : z.isNaN = false) (nx : x.FiniteNonzero) (ny : y.FiniteNonzero) (nz : z.FiniteNonzero) :
    Top (mx (mx x y) z) [x, y, z] := by
  have hn : (mx x y).isNaN = false := by rw [mx_isNaN, hx]; rfl
  obtain ⟨e1, a1, b1⟩ := mx_top hx hy
  obtain ⟨e2, a2, b2⟩ := mx_top hn hz
  have nn : (mx x y).FiniteNonzero := mx_nz nx ny
  have hm : (mx (mx x y) z).isNaN = false := by rw [mx_isNaN, hn]; rfl
  have nm : (mx (mx x y) z).FiniteNonzero := by
    rcases e2 with e | e <;> rw [e] <;>
      first | exact nn | exact nz
  refine ⟨?_, fun u hu => ?_⟩
  · rcases e2 with e | e <;> rw [e]
    · rcases e1 with e' | e' <;> rw [e'] <;> simp
    · simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact notlt_trans hm hn nm nn a2 a1
    · exact notlt_trans hm hn nm nn a2 b1
    · exact b2

private theorem mx_assoc {x y z : FVal} (nx : x.FiniteNonzero) (ny : y.FiniteNonzero)
    (nz : z.FiniteNonzero) :
    mx (mx x y) z = mx x (mx y z) := by
  cases hx : x.isNaN <;> cases hy : y.isNaN <;> cases hz : z.isNaN
  · rw [mx_comm nx (mx_nz ny nz)]
    have hyz : (mx y z).isNaN = false := by rw [mx_isNaN, hy]; rfl
    have t1 := mx_top3 hx hy hz nx ny nz
    have t2 := mx_top3 hy hz hx ny nz nx
    have hS : ∀ u ∈ [x, y, z], u.isNaN = false ∧ u.FiniteNonzero := by
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
    refine top_unique hS t1 ⟨?_, fun u hu => t2.2 u ?_⟩
    · have := t2.1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢; tauto
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu ⊢; tauto
  · have h1 : (mx x y).isNaN = false := by rw [mx_isNaN, hx]; rfl
    rw [mx_nanR h1 hz, mx_nanR hy hz]
  · rw [mx_nanR hx hy, mx_nanL hy, hz]; rfl
  · rw [mx_nanR hx hy, mx_nanR hx hz, mx_nanL hy, hz]
    simp only [↓reduceIte]
    exact (mx_nanR hx rfl).symm
  · have h1 : (mx y z).isNaN = false := by rw [mx_isNaN, hy]; rfl
    rw [mx_nanL hx, hy, mx_nanL hx, h1]; rfl
  · rw [mx_nanL hx, hy, mx_nanL hx, mx_isNaN, hy, hz]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
  · rw [mx_nanL hx, hy, mx_nanL hy, hz]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [mx_nanL rfl, hz, mx_nanL hx, hz]
  · rw [mx_nanL hx, hy, mx_nanL hy, hz]
    simp only [↓reduceIte]
    rw [mx_nanL rfl, hz, mx_nanL hx]; rfl

private theorem mx_swap {a b c : FVal} (na : a.FiniteNonzero) (nb : b.FiniteNonzero)
    (nc : c.FiniteNonzero) :
    mx (mx a b) c = mx (mx a c) b := by
  rw [mx_assoc na nb nc, mx_comm nb nc, ← mx_assoc na nc nb]

/-! ### The Core rule of `max.f32` of three sources -/

private theorem maxI_lane (x y z : FVal) :
    FloatInstr.lane maxI [x, y, z] = some (.val (mx (mx x y) z)) := by
  simp [FloatInstr.lane, FloatInstr.rule, FloatInstr.ieee, FloatInstr.flushIn, minMaxOp, mx,
    ty1]

private theorem coreFloat_max3 (a b c : Value) :
    coreFloat maxI [a, b, c] = (do
      let x ← classify .f32 a
      let y ← classify .f32 b
      let z ← classify .f32 c
      pure ((mx (mx x y) z).toValue .f32)) := by
  simp only [coreFloat, ty1, show List.range 1 = [0] from rfl, List.mapM_cons, List.mapM_nil,
    floatLane, bind, Except.bind, pure, Except.pure, ite_true]
  cases classify .f32 a <;> cases classify .f32 b <;> cases classify .f32 c <;>
    simp [maxI_lane, throw, throwThe, MonadExceptOf.throw]

/-- Two outcomes are both faults, or the same value. -/
private def SameOk (e e' : Exec Value) : Prop := ∀ v, e = .ok v ↔ e' = .ok v

private theorem SameOk.okVal {e e' : Exec Value} (h : SameOk e e') (dflt : Value) :
    okVal dflt e = okVal dflt e' := by
  rcases e with x | v <;> rcases e' with x' | v'
  · rfl
  · exact absurd ((h v').2 rfl) (by simp)
  · exact absurd ((h v).1 rfl) (by simp)
  · rw [(h v).1 rfl]

private theorem coreFloat_max3_swap (a b c : Value) :
    SameOk (coreFloat maxI [a, b, c]) (coreFloat maxI [a, c, b]) := by
  intro v
  rw [coreFloat_max3, coreFloat_max3]
  rcases ha : classify .f32 a with e | x <;> simp only [bind, Except.bind]
  rcases hb : classify .f32 b with e | y <;> rcases hc : classify .f32 c with e' | z <;>
    simp [pure, Except.pure]
  rw [mx_swap (classify_nz ha) (classify_nz hb) (classify_nz hc)]

private theorem readEReal_error_classify {v : Value} {e : Fault}
    (h : readEReal .f32 v = some (.error e)) : classify .f32 v = .error e := by
  unfold readEReal at h
  split at h
  · split_ifs at h
    · simp [pure, Except.pure] at h
    · simp only [readEReal.ofDatum] at h
      split at h <;> simp_all [pure, Except.pure]
  · simp only [readEReal.ofDatum] at h
    split at h <;> simp_all [pure, Except.pure]

private theorem coreFloat_max3_error_b {a b c : Value} {e : Fault}
    (h : classify .f32 b = .error e) :
    ∀ v, coreFloat maxI [a, b, c] ≠ .ok v := by
  intro v
  rw [coreFloat_max3]
  rcases classify .f32 a with e | x <;> simp [bind, Except.bind, h]

private theorem coreFloat_max3_error_c {a b c : Value} {e : Fault}
    (h : classify .f32 c = .error e) :
    ∀ v, coreFloat maxI [a, b, c] ≠ .ok v := by
  intro v
  rw [coreFloat_max3]
  rcases classify .f32 a with e | x <;> rcases classify .f32 b with e | y <;>
    simp [bind, Except.bind, h]

/-- **`max.f32 d, a, b, c` does not depend on the order of `b` and `c`**: the same value, or a
fault in both orders. -/
private theorem maxE_swap (a b c : Value) : SameOk (maxE [a, b, c]) (maxE [a, c, b]) := by
  intro v
  unfold maxE idealMax
  rcases ha : readEReal .f32 a with _ | (ea | x) <;> simp only [bindRead, ha]
  · exact coreFloat_max3_swap a b c v
  rcases hb : readEReal .f32 b with _ | (eb | y) <;>
    rcases hc : readEReal .f32 c with _ | (ec | z) <;> simp only [bindRead, hb, hc]
  all_goals first
    | exact coreFloat_max3_swap a b c v
    | (simp only [pure, Except.pure]; rw [max_assoc, max_comm y z, ← max_assoc])
    | (have := coreFloat_max3_error_b (a := a) (b := c) (c := b)
        (readEReal_error_classify hc) v; simp [this]; done)
    | (have := coreFloat_max3_error_b (a := a) (b := b) (c := c)
        (readEReal_error_classify hb) v; simp [this]; done)
    | (have := coreFloat_max3_error_c (a := a) (b := b) (c := c)
        (readEReal_error_classify hc) v; simp [this]; done)
    | (have := coreFloat_max3_error_c (a := a) (b := c) (c := b)
        (readEReal_error_classify hb) v; simp [this]; done)
    | simp

/-- The carried maximum is independent of the order of the two halves. -/
theorem swap (m a b : Value) : Lib.mxWord m a b = Lib.mxWord m b a := by
  unfold Lib.mxWord
  exact (maxE_swap m a b).okVal (.bits 32 0)

end
end PTX.Kernels.InklingRelDecode.Proof.SoftmaxMaximum

end
end

/-! ## Lib.FloatKinds -/

section

public section

/-! # Floating values used by the score, exponent and reduction proofs

The scalar kinds track positive, nonnegative and finite numbers, with a separate kind for a
number or negative infinity. The packed kinds track the two scalars produced by an unpack.
-/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Assumption
open PTX.V5.Core (Clean clean_float clean_negInf negInf32 readEReal_float readEReal_negInf)
open PTX.V5.Step (erealValue_bot erealValue_coe)

noncomputable section

/-- A value accepted by a 64-bit unpack into two 32-bit scalar registers. -/
@[expose] def UnpackOk (v : Value) : Prop :=
  v.bytes = 8 ∧ (splitValue 64 v).1.bytes = 4 ∧ (splitValue 64 v).2.bytes = 4

/-- Kinds of four-byte values. -/
inductive SK where
  | pw | nn | fl | ni | w4
  deriving @[expose] DecidableEq

namespace SK

@[expose] def rank : SK → Nat
  | pw => 0 | nn => 1 | fl => 2 | ni => 3 | w4 => 4

@[expose] def le (a b : SK) : Bool := Nat.ble a.rank b.rank

@[expose] def max (a b : SK) : SK := if a.le b then b else a

/-- The values of a kind. -/
@[expose] def Has : SK → Value → Prop
  | pw, v => Clean v ∧ ∃ r : ℝ, 0 < r ∧ readEReal .f32 v = some (.ok (r : EReal))
  | nn, v => Clean v ∧ ∃ r : ℝ, 0 ≤ r ∧ readEReal .f32 v = some (.ok (r : EReal))
  | fl, v => Clean v ∧ ∃ r : ℝ, readEReal .f32 v = some (.ok (r : EReal))
  | ni, v => (Clean v ∧ ∃ r : ℝ, readEReal .f32 v = some (.ok (r : EReal))) ∨ v = negInf32
  | w4, v => Clean v

end SK

/-- Kinds of register values. -/
inductive Kd where
  | no | h16
  | s (k : SK)
  | pr (k : SK)
  deriving @[expose] DecidableEq

/-- The values of a kind (`no`: any value). -/
@[expose] def Kd.Has : Kd → Value → Prop
  | .no, _ => True
  | .h16, v => (∃ r, v = .float .bf16 r) ∨ v = .bits 16 (BitVec.ofNat 64 0xFF80)
  | .s k, v => k.Has v
  | .pr k, v => UnpackOk v ∧ k.Has (splitValue 64 v).1 ∧ k.Has (splitValue 64 v).2

theorem SK.clean : ∀ {k : SK} {v : Value}, k.Has v → Clean v
  | .pw, _, h => h.1
  | .nn, _, h => h.1
  | .fl, _, h => h.1
  | .ni, _, h => by
    rcases h with h | rfl
    · exact h.1
    · exact clean_negInf
  | .w4, _, h => h

theorem SK.reads_fl : ∀ {k : SK} {v : Value}, k.le .fl = true → k.Has v →
    ∃ r : ℝ, readEReal .f32 v = some (.ok (r : EReal))
  | .pw, _, _, h => let ⟨r, _, h⟩ := h.2; ⟨r, h⟩
  | .nn, _, _, h => let ⟨r, _, h⟩ := h.2; ⟨r, h⟩
  | .fl, _, _, h => h.2
  | .ni, _, h, _ => by cases h
  | .w4, _, h, _ => by cases h

/-- A value of the ideal arithmetic with a finite result has every kind its sign allows. -/
theorem has_float_fl (r : ℝ) : SK.fl.Has (.float .f32 r) :=
  ⟨clean_float r, r, readEReal_float r⟩

theorem SK.mono : ∀ {a b : SK} {v : Value}, a.le b = true → a.Has v → b.Has v := by
  intro a b v hab h
  cases a <;> cases b <;> simp only [le, rank, Nat.ble_eq] at hab <;> try omega
  all_goals first
    | exact SK.clean h
    | exact ⟨h.1, let ⟨r, hr, e⟩ := h.2; ⟨r, hr.le, e⟩⟩
    | exact ⟨h.1, let ⟨r, _, e⟩ := h.2; ⟨r, e⟩⟩
    | exact .inl ⟨h.1, let ⟨r, _, e⟩ := h.2; ⟨r, e⟩⟩
    | exact .inl h

/-! ### Lanes: the extended reals of the kinds -/

/-- The extended reals a value of kind `k` (up to `ni`) reads as. -/
@[expose] def SK.Lane : SK → EReal → Prop
  | pw, x => ∃ r : ℝ, 0 < r ∧ x = r
  | nn, x => ∃ r : ℝ, 0 ≤ r ∧ x = r
  | fl, x => ∃ r : ℝ, x = r
  | ni, x => (∃ r : ℝ, x = r) ∨ x = ⊥
  | w4, _ => False

theorem SK.lane_of : ∀ {k : SK} {v : Value}, k.le .ni = true → k.Has v →
    ∃ x, readEReal .f32 v = some (.ok x) ∧ k.Lane x
  | .pw, _, _, h => let ⟨r, hr, e⟩ := h.2; ⟨r, e, r, hr, rfl⟩
  | .nn, _, _, h => let ⟨r, hr, e⟩ := h.2; ⟨r, e, r, hr, rfl⟩
  | .fl, _, _, h => let ⟨r, e⟩ := h.2; ⟨r, e, r, rfl⟩
  | .ni, _, _, h => by
    rcases h with h | rfl
    · obtain ⟨r, e⟩ := h.2
      exact ⟨r, e, .inl ⟨r, rfl⟩⟩
    · exact ⟨⊥, readEReal_negInf, .inr rfl⟩
  | .w4, _, h, _ => by cases h

theorem SK.has_erealValue : ∀ {k : SK} {x : EReal}, k.Lane x → k.Has (erealValue .f32 x)
  | .pw, _, ⟨r, hr, e⟩ => by
    subst e; rw [erealValue_coe]; exact ⟨clean_float r, r, hr, readEReal_float r⟩
  | .nn, _, ⟨r, hr, e⟩ => by
    subst e; rw [erealValue_coe]; exact ⟨clean_float r, r, hr, readEReal_float r⟩
  | .fl, _, ⟨r, e⟩ => by
    subst e; rw [erealValue_coe]; exact ⟨clean_float r, r, readEReal_float r⟩
  | .ni, _, h => by
    rcases h with ⟨r, e⟩ | e
    · subst e; rw [erealValue_coe]; exact .inl ⟨clean_float r, r, readEReal_float r⟩
    · subst e; rw [erealValue_bot]; exact .inr rfl
  | .w4, _, h => h.elim

/-- The word written by the ideal rule reads back the same extended real. -/
theorem readEReal_erealValue_f32 (e : EReal) :
    readEReal .f32 (erealValue .f32 e) = some (.ok e) := by
  unfold erealValue
  split_ifs with hbot htop
  · subst hbot
    rfl
  · subst htop
    rfl
  · simp only [readEReal, ite_true, pure, Except.pure, EReal.coe_toReal hbot htop]

theorem d32_float (r : ℝ) : Ref.Epilogue.D32 (.float .f32 r) :=
  Ref.Epilogue.d32_float r

theorem pairRead_of_reads {v : Value} {x0 x1 : EReal}
    (h0 : readEReal .f32 (splitValue 64 v).1 = some (.ok x0))
    (h1 : readEReal .f32 (splitValue 64 v).2 = some (.ok x1)) :
    V5.Step.readPairV v = some (.ok (x0, x1)) := by
  simp only [V5.Step.readPairV, h0, h1, pure, Except.pure]

theorem mulE_reads {fz : Bool} {va vb : Value} {x y z : EReal}
    (hx : readEReal .f32 va = some (.ok x)) (hy : readEReal .f32 vb = some (.ok y))
    (hz : mulEReal x y = some z) : Ref.Vals.mulE fz va vb = .ok (erealValue .f32 z) := by
  simp only [Ref.Vals.mulE, Ref.Vals.idealMul, hx, hy, bindRead, hz,
    Option.map_some, pure, Except.pure]

theorem subE_reads {fz : Bool} {va vb : Value} {x y z : EReal}
    (hx : readEReal .f32 va = some (.ok x)) (hy : readEReal .f32 vb = some (.ok y))
    (hz : addEReal x (-y) = some z) : Ref.Vals.subE fz va vb = .ok (erealValue .f32 z) := by
  simp only [Ref.Vals.subE, Ref.Vals.idealSub, hx, hy, bindRead, hz,
    Option.map_some, pure, Except.pure]

theorem addE_reads {fz : Bool} {va vb : Value} {x y z : EReal}
    (hx : readEReal .f32 va = some (.ok x)) (hy : readEReal .f32 vb = some (.ok y))
    (hz : addEReal x y = some z) :
    Ref.Vals.floatE (Ref.Vals.addI fz) [va, vb] = .ok (erealValue .f32 z) := by
  simp only [Ref.Vals.floatE, Ref.Vals.idealVal, hx, hy, bindRead, hz,
    Option.map_some, pure, Except.pure]

theorem ex2E_real {fz : Bool} {v : Value} {r : ℝ}
    (h : readEReal .f32 v = some (.ok (r : EReal))) :
    Ref.Vals.ex2E fz v = .ok (.float .f32 (Real.rpow 2 r)) := by
  simp only [Ref.Vals.ex2E, Ref.Vals.ex2Val, Ref.Vals.finiteVal, h, bindRead,
    EReal.coe_ne_top, EReal.coe_ne_bot, or_self, ↓reduceIte, EReal.toReal_coe, pure, Except.pure]

theorem ex2E_negInf (fz : Bool) : Ref.Vals.ex2E fz negInf32 = .ok (.float .f32 0) := by
  have h : Ref.Vals.ex2Val negInf32 = none := by
    simp [Ref.Vals.ex2Val, Ref.Vals.finiteVal, readEReal_negInf, bindRead]
  have hc : Ref.Vals.coreFloat (Ref.Vals.ex2I fz) [negInf32] =
      .ok (FVal.toValue .f32 (.zero false)) := by
    cases fz <;> rfl
  unfold Ref.Vals.ex2E
  rw [h]
  exact hc

private theorem toNat_or_shl32_lo {a b : BitVec 64} :
    (a ||| b <<< 32).toNat % 2 ^ 32 = a.toNat % 2 ^ 32 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_mod_two_pow, BitVec.testBit_toNat, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft]
  by_cases hi : i < 32 <;> simp [hi]

private theorem toNat_or_shl32_hi {a b : BitVec 64} (ha : a.toNat < 2 ^ 32) :
    (a ||| b <<< 32).toNat / 2 ^ 32 % 2 ^ 32 = b.toNat % 2 ^ 32 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, BitVec.testBit_toNat,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases hi : i < 32
  · have : a.getLsbD (i + 32) = false := by
      rw [← BitVec.testBit_toNat]
      exact Nat.testBit_lt_two_pow
        (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hi, this]; omega
  · simp [hi]

/-- A pack of two four-byte values, the first no slice, is accepted by the unpack. -/
private theorem unpackOk_join {x y : Value} (hx : x.bytes = 4) (hy : y.bytes = 4)
    (hns : ∀ w o n, x ≠ .slice w o n) : UnpackOk (joinValue x y) := by
  unfold UnpackOk joinValue
  split
  · exact absurd rfl (hns _ _ _)
  · rename_i w x' w' y'
    simp only [Value.bytes] at hx hy
    split_ifs with hw
    · obtain ⟨rfl, hw⟩ := hw
      exact ⟨by simp only [Value.bytes]; omega, rfl, rfl⟩
    · simp only [splitValue, Value.bytes]
      omega
  · simp [splitValue, Value.bytes, hx, hy]


private theorem truncBits32_toNat (x : BitVec 64) :
    (truncBits 32 x).toNat = x.toNat % 2 ^ 32 := by
  rw [V5.Arith.truncBits_toNat]

/-- A pair of two clean values splits back into them. -/
theorem split_join_clean {a b : Value} (ha : Clean a) (hb : Clean b) :
    splitValue 64 (joinValue a b) = (a, b) := by
  obtain ⟨ha4, has, hab⟩ := ha
  obtain ⟨hb4, hbs, hbb⟩ := hb
  cases a with
  | slice w o n => exact absurd rfl (has w o n)
  | bits w x =>
    cases b with
    | bits w' y =>
      simp only [Value.bytes] at ha4 hb4
      have hx := hab w x rfl
      have hy := hbb w' y rfl
      unfold joinValue
      by_cases hw : w = w' ∧ 2 * w ≤ 64
      · obtain ⟨rfl, hw2⟩ := hw
        have h32 : w = 32 := by omega
        subst h32
        simp only [and_self, Nat.reduceMul, Nat.reduceLeDiff, ↓reduceIte, splitValue,
          Nat.reduceDiv, Prod.mk.injEq, Value.bits.injEq, true_and]
        constructor
        · apply BitVec.eq_of_toNat_eq
          rw [truncBits32_toNat, toNat_or_shl32_lo, Nat.mod_eq_of_lt hx]
        · apply BitVec.eq_of_toNat_eq
          rw [truncBits32_toNat, BitVec.toNat_ofNat,
            Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), toNat_or_shl32_hi hx,
            Nat.mod_eq_of_lt hy]
      · simp only [hw, ↓reduceIte, splitValue]
    | _ => rfl
  | _ =>
    cases b with
    | slice w o n =>
      simp only [joinValue]
      all_goals rfl
    | _ => rfl

theorem join_has {ka kb : SK} {a b : Value} (ha : ka.Has a) (hb : kb.Has b) :
    (Kd.pr (SK.max ka kb)).Has (joinValue a b) := by
  have ca := SK.clean ha
  have cb := SK.clean hb
  have hs := split_join_clean ca cb
  refine ⟨unpackOk_join ca.1 cb.1 ca.2.1, ?_, ?_⟩
  · rw [hs]
    unfold SK.max
    split
    · exact SK.mono (by assumption) ha
    · exact SK.mono (by cases ka <;> cases kb <;> simp_all [SK.le, SK.rank]) ha
  · rw [hs]
    unfold SK.max
    split
    · exact hb
    · exact SK.mono (by cases ka <;> cases kb <;> simp_all [SK.le, SK.rank]) hb

theorem pair_has {k : SK} {a b : Value} (ha : k.Has a) (hb : k.Has b) :
    (Kd.pr k).Has (.pair a b) := by
  have ca := SK.clean ha
  have cb := SK.clean hb
  exact ⟨⟨by simp [Value.bytes, ca.1, cb.1], ca.1, cb.1⟩, ha, hb⟩

/-- What a reading of `max.f32` (two or three sources) gives on values of one kind `fl` or `ni`:
a value of that kind. -/
@[expose] def MaxSpec (f : List Value → Exec Value) : Prop :=
  ∀ k : SK, (k = .fl ∨ k = .ni) → ∀ vs : List Value, (vs.length = 2 ∨ vs.length = 3) →
    (∀ v ∈ vs, k.Has v) → ∃ r, f vs = .ok r ∧ k.Has r

theorem SK.lane_max {k : SK} (hk : k = .fl ∨ k = .ni) {x y : EReal} (hx : k.Lane x)
    (hy : k.Lane y) : k.Lane (Max.max x y) := by
  rcases hk with rfl | rfl
  · obtain ⟨r, rfl⟩ := hx
    obtain ⟨s, rfl⟩ := hy
    exact ⟨Max.max r s, Option.some.inj (V5.Step.maxOp_coe r s)⟩
  · rcases hx with ⟨r, rfl⟩ | rfl
    · rcases hy with ⟨s, rfl⟩ | rfl
      · exact .inl ⟨Max.max r s, Option.some.inj (V5.Step.maxOp_coe r s)⟩
      · exact .inl ⟨r, max_eq_left bot_le⟩
    · rw [max_eq_right bot_le]; exact hy

/-- The ideal outcome of `max.f32` meets the specification. -/
theorem maxE_maxSpec : MaxSpec Ref.Vals.maxE := by
  intro k hk vs hl hv
  have hni : k.le .ni = true := by rcases hk with rfl | rfl <;> rfl
  rcases hl with hl | hl
  · match vs, hl with
    | [a, b], _ =>
      obtain ⟨x, hxa, lx⟩ := SK.lane_of hni (hv a (by simp))
      obtain ⟨y, hyb, ly⟩ := SK.lane_of hni (hv b (by simp))
      refine ⟨erealValue .f32 (max x y), ?_, SK.has_erealValue (SK.lane_max hk lx ly)⟩
      unfold Ref.Vals.maxE
      simp only [Ref.Vals.idealMax, hxa, hyb, bindRead, pure, Except.pure]
  · match vs, hl with
    | [a, b, c], _ =>
      obtain ⟨x, hxa, lx⟩ := SK.lane_of hni (hv a (by simp))
      obtain ⟨y, hyb, ly⟩ := SK.lane_of hni (hv b (by simp))
      obtain ⟨z, hzc, lz⟩ := SK.lane_of hni (hv c (by simp))
      refine ⟨erealValue .f32 (max (max x y) z), ?_,
        SK.has_erealValue (SK.lane_max hk (SK.lane_max hk lx ly) lz)⟩
      unfold Ref.Vals.maxE
      simp only [Ref.Vals.idealMax, hxa, hyb, hzc, bindRead, pure, Except.pure]

theorem okVal_ok {dflt v : Value} {E : Exec Value} (h : E = .ok v) : Ref.Vals.okVal dflt E = v := by
  rw [h]; rfl

theorem mem_of_lookupK {α : Type} : ∀ {ys : List (Nat × α)} {r : Nat} {v : α},
    ys.lookup r = some v → (r, v) ∈ ys
  | [], _, _, h => by cases h
  | (q, w) :: ys, r, v, h => by
    by_cases e : r = q
    · subst e
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h; simp
    · have hb : (r == q) = false := by simpa using e
      simp only [List.lookup, hb] at h
      exact List.mem_cons_of_mem _ (mem_of_lookupK h)

end
/-- A positive real times `-∞` is `-∞`. -/
theorem mulEReal_coe_bot_pos {y : ℝ} (hy : 0 < y) :
    Assumption.mulEReal (y : EReal) ⊥ = some ⊥ := by
  simp [Assumption.mulEReal, hy.ne', EReal.coe_mul_bot_of_pos hy]


end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Lib.Alpha -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Assumption Ref.Vals

noncomputable section

theorem setpE_reads {c : FCmp} {cmp : Cmp} {fz : Bool} {va vb : Value} {x y : EReal}
    (hc : c = .ord cmp ∨ c = .unord cmp) (hx : readEReal .f32 va = some (.ok x))
    (hy : readEReal .f32 vb = some (.ok y)) :
    setpE c fz va vb = .ok (erealCompare cmp x y) := by
  have hbase : Ref.Vals.fcmpBase c = some cmp := by rcases hc with rfl | rfl <;> rfl
  simp only [Ref.Vals.setpE, Ref.Vals.idealSetp, hbase, hx, hy, bindRead, pure, Except.pure]

theorem setpE_fin {c : FCmp} {cmp : Cmp} {fz : Bool} {va vb : Value} {x y : ℝ}
    (hc : c = .ord cmp ∨ c = .unord cmp) (hx : valFloat .f32 va = .ok x)
    (hy : valFloat .f32 vb = .ok y) :
    setpE c fz va vb = .ok (erealCompare cmp (x : EReal) (y : EReal)) :=
  setpE_reads hc (V5.Step.readEReal_of_valFloat hx) (V5.Step.readEReal_of_valFloat hy)

theorem mulE_fin {fz : Bool} {va vb : Value} {x y : ℝ} (hx : valFloat .f32 va = .ok x)
    (hy : valFloat .f32 vb = .ok y) : mulE fz va vb = .ok (.float .f32 (x * y)) := by
  rw [Proof.mulE_reads (V5.Step.readEReal_of_valFloat hx) (V5.Step.readEReal_of_valFloat hy)
    (V5.Step.mulEReal_coe x y), V5.Step.erealValue_coe]
  rfl

theorem fmaE_reads {fz : Bool} {va vb vc : Value} {x y z w : EReal}
    (hx : readEReal .f32 va = some (.ok x)) (hy : readEReal .f32 vb = some (.ok y))
    (hz : readEReal .f32 vc = some (.ok z)) (hw : (mulEReal x y).bind (addEReal · z) = some w) :
    floatE (fmaI .rn fz) [va, vb, vc] = .ok (erealValue .f32 w) := by
  simp only [Ref.Vals.floatE, Ref.Vals.idealVal, hx, hy, hz, bindRead, hw, Option.map_some, pure,
    Except.pure]

theorem pairRead_of_reads {v : Value} {x0 x1 : EReal}
    (h0 : readEReal .f32 (splitValue 64 v).1 = some (.ok x0))
    (h1 : readEReal .f32 (splitValue 64 v).2 = some (.ok x1)) :
    V5.Step.readPairV v = some (.ok (x0, x1)) :=
  Proof.pairRead_of_reads h0 h1

theorem mulE_reads {fz : Bool} {va vb : Value} {x y z : EReal}
    (hx : readEReal .f32 va = some (.ok x)) (hy : readEReal .f32 vb = some (.ok y))
    (hz : mulEReal x y = some z) : mulE fz va vb = .ok (erealValue .f32 z) := by
  exact Proof.mulE_reads hx hy hz

theorem subE_reads {fz : Bool} {va vb : Value} {x y z : EReal}
    (hx : readEReal .f32 va = some (.ok x)) (hy : readEReal .f32 vb = some (.ok y))
    (hz : addEReal x (-y) = some z) : subE fz va vb = .ok (erealValue .f32 z) := by
  exact Proof.subE_reads hx hy hz

theorem addE_reads {fz : Bool} {va vb : Value} {x y z : EReal}
    (hx : readEReal .f32 va = some (.ok x)) (hy : readEReal .f32 vb = some (.ok y))
    (hz : addEReal x y = some z) : floatE (addI fz) [va, vb] = .ok (erealValue .f32 z) := by
  exact Proof.addE_reads hx hy hz

theorem fma2E_reads {va vb vc : Value} {x0 x1 y0 y1 z0 z1 w0 w1 : EReal}
    (hx : V5.Step.readPairV va = some (.ok (x0, x1)))
    (hy : V5.Step.readPairV vb = some (.ok (y0, y1)))
    (hz : V5.Step.readPairV vc = some (.ok (z0, z1)))
    (hw0 : (mulEReal x0 y0).bind (addEReal · z0) = some w0)
    (hw1 : (mulEReal x1 y1).bind (addEReal · z1) = some w1) :
    Softmax.Gen.biasFma va vb vc = .ok (.pair (erealValue .f32 w0) (erealValue .f32 w1)) := by
  simp only [Softmax.Gen.biasFma, V5.Step.idealOr, Softmax.Gen.idealBiasFma,
    hx, hy, hz, bindRead, hw0, hw1, Option.getD_some]

theorem ex2E_real {fz : Bool} {v : Value} {r : ℝ}
    (h : readEReal .f32 v = some (.ok (r : EReal))) :
    ex2E fz v = .ok (.float .f32 (Real.rpow 2 r)) := by
  exact Proof.ex2E_real h

theorem ex2E_negInf (fz : Bool) : ex2E fz V5.Core.negInf32 = .ok (.float .f32 0) := by
  exact Proof.ex2E_negInf fz

theorem okVal_ok {dflt v : Value} {E : Exec Value} (h : E = .ok v) : okVal dflt E = v := by
  exact Proof.okVal_ok h

theorem psWord_flow (s r : Value) :
    psWord s r = okVal (.bits 32 0) (floatE (addI false) [s, r]) := rfl

theorem lStep_flow (l f ps : Value) :
    lStep l f ps = okVal (.bits 32 0) (floatE (fmaI .rn false) [l, f, ps]) := rfl

/-- The maximum of the carried maximum and the two halves does not depend on their order. -/
theorem mxWord_swap (m a b : Value) : mxWord m a b = mxWord m b a :=
  SoftmaxMaximum.swap m a b

end

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.AlphaAt -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof PTX.Assumption

noncomputable section
variable {L : Launch} {g : Nat}

theorem forms_at {f : FloatForm} (hf : f ∈ idealForms) {pc : Nat}
    (emu : Assumptions.emuSites.contains pc = false) (h1 : pc ≠ 2562) (h2 : pc ≠ 600)
    (h3 : pc ≠ 807) : ∀ s : TState, s.pc = pc →
      IdealAt Assumptions.all f L g s ∧ V5.Step.DeclineAt Assumptions.all f L g s := by
  intro s hs
  subst hs
  exact ⟨ideal_at hf emu, decline_at hf emu h1 h2 h3⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.RoundWords -/

section

public section

/-! # The words of the softmax rounds, as functions of the trace

The scale word of the launch and the running maximum and the round's new maximum as functions of
the words the thread's shuffles of pc 1838 sent and received. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Core (b32)
open PTX PTX.Proof

noncomputable section

/-- The words an event adds: the sent and received words of a shuffle of pc 1838. -/
@[expose] def wordOf : Event → List (Value × Value)
  | ⟨1838, .shfl _ sent _ _ recv _⟩ => [(sent, recv)]
  | _ => []

/-- **The sent and received words** of the shuffles of pc 1838 among the first `j` events of a
lane. -/
@[expose] def roundWords (X : Execution) (g j : Nat) : List (Value × Value) :=
  ((X.tr g).take j).flatMap wordOf

/-- The running maximum after the rounds of these words: `-inf`, then each round's new maximum
and update. -/
@[expose] def mAfter (c : Value) (ps : List (Value × Value)) : Value :=
  ps.foldl (fun m p => Lib.mNext c m (Lib.mxWord m p.1 p.2)) (b32 4286578688)

theorem mAfter_append (c : Value) (ps : List (Value × Value)) (p : Value × Value) :
    mAfter c (ps ++ [p]) = Lib.mNext c (mAfter c ps) (Lib.mxWord (mAfter c ps) p.1 p.2) := by
  simp [mAfter]

/-- The running maximum a lane carries into its last round of the first `j` events. -/
@[expose] def mRound (L : Launch) (X : Execution) (g j : Nat) : Value :=
  mAfter (scaleW L) (roundWords X g j).dropLast

/-- The new maximum of a lane's last round of the first `j` events. -/
@[expose] def mxRound (L : Launch) (X : Execution) (g j : Nat) : Value :=
  match (roundWords X g j).getLast? with
  | some p => Lib.mxWord (mRound L X g j) p.1 p.2
  | none => b32 0

/-- The rescale factor (register 507) the round's words leave. -/
@[expose] def alphaWord (c m mx : Value) : Value := Lib.alphaVal c m mx 507

theorem roundWords_succ {X : Execution} {g k : Nat} {ev : Event} (get : X.get (g, k) = some ev) :
    roundWords X g (k + 1) = roundWords X g k ++ wordOf ev := by
  have : (X.tr g)[k]? = some ev := get
  simp [roundWords, List.take_add_one, this, List.flatMap_append]

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Lib.SoftWords -/

section

public section

/-! # Words that are the exact value of an extended real

`Ev v x`: the word `v` is `erealValue .f32 x` (`.float .f32 r` for a real, the `-inf` pattern for
`⊥`) and `x` is no `+inf`. `Rd v x`: the word reads as `x`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Core (b32)
open PTX PTX.Proof PTX.Assumption

noncomputable section

/-- The word is the `f32` word of the extended real `x`, which is no `+inf`. -/
@[expose] def Ev (v : Value) (x : EReal) : Prop := v = erealValue .f32 x ∧ x ≠ ⊤

theorem Ev.read {v : Value} {x : EReal} (h : Ev v x) : readEReal .f32 v = some (.ok x) := by
  rw [h.1]
  induction x using EReal.rec with
  | bot =>
    rw [V5.Step.erealValue_bot]
    exact V5.Core.readEReal_negInf
  | coe r =>
    rw [V5.Step.erealValue_coe]
    exact V5.Core.readEReal_float r
  | top => exact (h.2 rfl).elim

/-- The word reads as `x`. -/
@[expose] def Rd (v : Value) (x : EReal) : Prop := readEReal .f32 v = some (.ok x)

end
end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # The words of a row's rounds

The carried maximum (register 1914) and sum (register 1915) after a round, as functions of the
words the round brought: the halves' maxima (pc 1838), the lane's and its partner's sums (pc 2234)
and the words before (`lmAfter`). A round's words are exact (`RoundOk`) when they are the exact
words of the fold's block relative to the state before. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Core (b32)
open PTX PTX.Proof PTX.Assumption Lib.SoftFold Classical

noncomputable section

/-- The words of a round: the maxima of the two halves and the two halves' sums. -/
structure Rw where
  a : Value
  b : Value
  s : Value
  r : Value

/-- The running sum after a round (pcs 2235 and 950). -/
@[expose] def lNext (l f s r : Value) : Value := lStep l f (psWord s r)

/-- The carried maximum and sum after a round. -/
@[expose] def lmNext (c : Value) (p : Value × Value) (w : Rw) : Value × Value :=
  (Lib.mNext c p.1 (Lib.mxWord p.1 w.a w.b),
    lNext p.2 (Lib.alphaVal c p.1 (Lib.mxWord p.1 w.a w.b) 507) w.s w.r)

/-- The carried maximum and sum after the rounds. -/
@[expose] def lmAfter (c : Value) (rs : List Rw) : Value × Value :=
  rs.foldl (lmNext c) (b32 4286578688, b32 0)

/-- The exponent of a key relative to the maximum used. -/
@[expose] def pExp (sl mUse : ℝ) (q : ℝ × ℝ) : ℝ := (2 : ℝ) ^ (sl * q.1 - mUse * sl)

/-- The maximum a block's exponents are taken relative to (`SoftFold.step`'s `mUse`). -/
@[expose] def mUseOf (sl : ℝ) (blk : List (ℝ × ℝ)) (st : St) : ℝ :=
  if Keep (alphaLog2 sl st.m (max st.m (blockMax blk))) then st.m.toReal
  else mSafe (max st.m (blockMax blk))

theorem step_l (sl : ℝ) (blk : List (ℝ × ℝ)) (st : St) :
    (step sl blk st).l = st.l * (if Keep (alphaLog2 sl st.m (max st.m (blockMax blk))) then 1
      else pow2 (alphaLog2 sl st.m (max st.m (blockMax blk)))) +
      (blk.map (pExp sl (mUseOf sl blk st))).sum := rfl

/-- **A round's words are exact**: the halves' maxima, and sums that add up to the block's. -/
@[expose] def RoundOk (sl : ℝ) (st : St) (w : Rw) (blk : List (ℝ × ℝ)) : Prop :=
  ∃ (aE bE : EReal) (u v : ℝ), Ev w.a aE ∧ Ev w.b bE ∧ max aE bE = blockMax blk ∧
    Ev w.s (u : EReal) ∧ Ev w.r (v : EReal) ∧
    u + v = (blk.map (pExp sl (mUseOf sl blk st))).sum


end
end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-!
# The row's state in the kernel's domain

`kBlocks` are the row's blocks with the scores divided by `scale` (the kernel's `S + bias / scale`);
`rowState` is the scaled `SoftFold.run` of them with the constant `scale * log2e`, so `l` and `o`
are the kernel's and the maximum is `scale` times the kernel's.
-/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib.SoftRow
open PTX.V5.Core (b32)

open SoftFold

/-- The row's blocks in the kernel's domain. -/
@[expose] noncomputable def kBlocks (P : Params) (r s tok h d : Nat) : List (List (ℝ × ℝ)) :=
  (rowBlocks P r s tok h d).map fun blk => blk.map fun q => (q.1 / P.scale, q.2)

/-- The kernel's final state of a row, in its own domain. -/
@[expose] noncomputable def kState (P : Params) (r s tok h d : Nat) : St :=
  SoftFold.run (P.scale * log2eF32) (kBlocks P r s tok h d)

theorem rowState_eq (P : Params) {r s tok h d : Nat} (hs : 0 < P.scale) :
    rowState P r s tok h d = scaleSt P.scale (kState P r s tok h d) := by
  have hl : 0 < log2eF32 := by norm_num [log2eF32]
  unfold rowState kState kBlocks
  rw [← run_scale hs hl, List.map_map]
  congr 1
  conv_lhs => rw [← List.map_id (rowBlocks P r s tok h d)]
  refine List.map_congr_left fun blk _ => ?_
  simp only [scaleBlk, Function.comp, List.map_map, id]
  refine ((List.map_congr_left fun q _ => ?_).trans (List.map_id' blk)).symm
  simp [mul_div_cancel₀ _ hs.ne']

theorem oPart_kernel (P : Params) (hsp : 0 < P.splits) (hs : 0 < P.scale) (r s tok h d : Nat) :
    oPart P r s tok h d = (kState P r s tok h d).o / (kState P r s tok h d).l := by
  rw [oPart_eq P hsp, rowState_eq P hs]
  rfl

theorem rowSum_kernel (P : Params) (hsp : 0 < P.splits) (hs : 0 < P.scale) (r s tok h d : Nat) :
    rowSum P r s tok h = 0 ↔ (kState P r s tok h d).l = 0 := by
  rw [rowSum_zero_iff P hsp r s tok h d, rowState_eq P hs]
  rfl

theorem lsePart_kernel (P : Params) (hsp : 0 < P.splits) (hs : 0 < P.scale) {r s tok h : Nat}
    (d : Nat) (nz : rowSum P r s tok h ≠ 0) :
    lsePart P r s tok h = (kState P r s tok h d).m.toReal * (P.scale * log2eF32) +
      Real.logb 2 (kState P r s tok h d).l := by
  rw [lsePart_eq P hsp r s tok h d nz, rowState_eq P hs]
  simp only [scaleSt, toReal_cmul hs]
  ring

end PTX.Kernels.InklingRelDecode.Proof.Lib.SoftRow
end

public section

/-! # The epilogue's words as functions of the row's state

The epilogue stores `o * rcp l` for the accumulator word `o` (the operand of `rcp` is `1.0` when
`l = 0`) and `scale * log2e * m + log2 l` (the `-inf` pattern when `l = 0`). With the kernel's
state `kState` (sum `l`, maximum `m`) and the accumulator word of `rowState` these are the
specification's words. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Core (b32)
open PTX PTX.Proof Lib.SoftRow Lib.SoftFold

noncomputable section

/-- The word the epilogue stores for an accumulator word `o` and the row sum `l`. -/
@[expose] def epiOutWord (o l : ℝ) : Value := .float .f32 (o * (1 / if l = 0 then 1 else l))

/-- The log2 normalizer the epilogue stores for the carried maximum `m` and sum `l`. -/
@[expose] def epiLseWord (sc : ℝ) (m : EReal) (l : ℝ) : Value :=
  if l = 0 then (FVal.inf true).toValue .f32 else .float .f32 (sc * m.toReal + Real.logb 2 l)

theorem epiOut_eq (P : Params) (hsp : 0 < P.splits) (hs : 0 < P.scale) (r s tok h d : Nat) :
    epiOutWord (rowState P r s tok h d).o (kState P r s tok h d).l =
      .float .f32 (oPart P r s tok h d) := by
  have key := oPart_kernel P hsp hs r s tok h d
  have ho : (rowState P r s tok h d).o = (kState P r s tok h d).o := by rw [rowState_eq P hs]; rfl
  unfold epiOutWord
  by_cases hl : (kState P r s tok h d).l = 0
  · have hz : rowSum P r s tok h = 0 := (rowSum_kernel P hsp hs r s tok h d).2 hl
    have hrs : (rowState P r s tok h d).l = 0 := (rowSum_zero_iff P hsp r s tok h d).1 hz
    have hflat : (rowBlocks P r s tok h d).flatten = [] := by
      by_contra e
      exact (fold_normalized _ log2e_pos _ e).2.ne' hrs
    have h0 := (fold_empty _ log2e_pos _ hflat).2.1
    have : (rowState P r s tok h d).o = 0 := h0
    simp [hl, this, oPart, hz]
  · simp only [hl, ↓reduceIte, ho, key]
    congr 1
    field_simp

theorem epiLse_eq (P : Params) (hsp : 0 < P.splits) (hs : 0 < P.scale) (r s tok h d : Nat) :
    epiLseWord (P.scale * log2eF32) (kState P r s tok h d).m (kState P r s tok h d).l =
      if rowSum P r s tok h = 0 then (FVal.inf true).toValue .f32
      else .float .f32 (lsePart P r s tok h) := by
  by_cases hz : rowSum P r s tok h = 0
  · simp [epiLseWord, hz, (rowSum_kernel P hsp hs r s tok h d).1 hz]
  · have hl : (kState P r s tok h d).l ≠ 0 := fun e => hz ((rowSum_kernel P hsp hs r s tok h d).2 e)
    simp only [epiLseWord, hl, hz, ↓reduceIte, lsePart_kernel P hsp hs d hz]
    congr 2
    ring

end
end PTX.Kernels.InklingRelDecode.Proof.Lib
end

end

/-! ## Lib.PvFold -/

section

public section

/-! # The accumulator of a row after `n` blocks is the fold's numerator

`clAcc` is the closed form the PV accumulator follows: after block `b` the old value scaled by the
rescale factor `Al b` plus the products of the block's probability words `Pw b` with the values of
the keys. When the words are the fold's (`pExp` of the key relative to `mUseOf`, `0` for the keys
the row does not see) and the factors are the fold's `stepAlpha`, it is the `o` of `kSt n`.
-/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib.SoftRow

open Classical SoftFold Finset

/-- The factor the fold's step applies to the old state. -/
@[expose] noncomputable def stepAlpha (sl : ℝ) (blk : List (ℝ × ℝ)) (st : St) : ℝ :=
  if Keep (alphaLog2 sl st.m (max st.m (blockMax blk))) then 1
  else pow2 (alphaLog2 sl st.m (max st.m (blockMax blk)))

/-- Block `i` of the row, in the kernel's domain. -/
@[expose] noncomputable def kBlk (P : Params) (r s tok h d i : Nat) : List (ℝ × ℝ) :=
  (blockList P r s tok h d i).map fun q => (q.1 / P.scale, q.2)

/-- The state of the kernel's fold after `n` blocks. -/
@[expose] noncomputable def kSt (P : Params) (r s tok h d n : Nat) : St :=
  SoftFold.run (P.scale * log2eF32) ((List.range n).map (kBlk P r s tok h d))

/-- The pair of a key in the kernel's domain. -/
@[expose] noncomputable def keyPair (P : Params) (r tok h d k : Nat) : ℝ × ℝ :=
  ((pair P r tok h d k).1 / P.scale, (pair P r tok h d k).2)

theorem kState_eq (P : Params) (r s tok h d : Nat) :
    kState P r s tok h d = kSt P r s tok h d (P.numIters r s) := by
  simp only [kState, kSt, kBlocks, rowBlocks, List.map_map]
  rfl

theorem kSt_succ (P : Params) (r s tok h d n : Nat) :
    kSt P r s tok h d (n + 1) = step (P.scale * log2eF32) (kBlk P r s tok h d n)
      (kSt P r s tok h d n) := by
  simp [kSt, SoftFold.run, List.range_succ]

theorem kSt_o (P : Params) (r s tok h d n : Nat) :
    (kSt P r s tok h d (n + 1)).o = (kSt P r s tok h d n).o *
      stepAlpha (P.scale * log2eF32) (kBlk P r s tok h d n) (kSt P r s tok h d n) +
      ((kBlk P r s tok h d n).map fun q => pExp (P.scale * log2eF32)
        (mUseOf (P.scale * log2eF32) (kBlk P r s tok h d n) (kSt P r s tok h d n)) q *
          q.2).sum := by
  rw [kSt_succ]
  rfl

theorem kBlk_sum (P : Params) (r s tok h d n : Nat) (G : ℝ × ℝ → ℝ) :
    ((kBlk P r s tok h d n).map G).sum =
      ∑ k ∈ blockKeys P r s tok n, G (keyPair P r tok h d k) := by
  simp only [kBlk, blockList, List.map_map]
  rw [← List.sum_toFinset _ (sort_nodup _ _), sort_toFinset]
  rfl

theorem blockKeys_sub (P : Params) (r s tok n : Nat) :
    blockKeys P r s tok n ⊆ Ico (128 * (P.splits * n + s)) (128 * (P.splits * n + s) + 128) := by
  intro k hk
  simp only [blockKeys, mem_filter] at hk
  have h := hk.2
  rw [mem_Ico]
  have : P.splits * n = n * P.splits := Nat.mul_comm _ _
  omega

/-- The sum over the 128 positions of a block with the words of the keys it has. -/
theorem sum_block (P : Params) (r s tok n : Nat) (g : ℕ → ℝ) :
    ∑ κ ∈ range 128, (if 128 * (P.splits * n + s) + κ ∈ blockKeys P r s tok n then
      g (128 * (P.splits * n + s) + κ) else 0) = ∑ k ∈ blockKeys P r s tok n, g k := by
  have e := Finset.sum_Ico_eq_sum_range
    (fun k => if k ∈ blockKeys P r s tok n then g k else 0) (128 * (P.splits * n + s))
    (128 * (P.splits * n + s) + 128)
  rw [Nat.add_sub_cancel_left] at e
  rw [← e, Finset.sum_ite_mem, Finset.inter_eq_right.2 (blockKeys_sub P r s tok n)]

/-- The closed form of the accumulator: block `b` adds its products to the rescaled old value. -/
@[expose] noncomputable def clAcc (V : ℕ → ℝ) (Pw : ℕ → ℕ → ℝ) (Al : ℕ → ℝ) (sp x : Nat) : ℕ → ℝ
  | 0 => 0
  | b + 1 => (∑ κ ∈ range 128, Pw b κ * V (128 * (sp * b + x) + κ)) + Al b * clAcc V Pw Al sp x b

/-- **The closed form is the fold's numerator**, for words and factors that are the fold's. -/
theorem clAcc_eq (P : Params) (r s tok h d : Nat) {Pw : ℕ → ℕ → ℝ} {Al : ℕ → ℝ} :
    ∀ n, (∀ b < n, ∀ κ < 128, Pw b κ =
      if 128 * (P.splits * b + s) + κ ∈ blockKeys P r s tok b then
        pExp (P.scale * log2eF32) (mUseOf (P.scale * log2eF32) (kBlk P r s tok h d b)
          (kSt P r s tok h d b)) (keyPair P r tok h d (128 * (P.splits * b + s) + κ)) else 0) →
    (∀ b < n, Al b = stepAlpha (P.scale * log2eF32) (kBlk P r s tok h d b)
      (kSt P r s tok h d b)) →
    clAcc (fun k => (keyPair P r tok h d k).2) Pw Al P.splits s n = (kSt P r s tok h d n).o := by
  intro n
  induction n with
  | zero => intro _ _; simp [clAcc, kSt, SoftFold.run]
  | succ n ih =>
    intro hp ha
    rw [clAcc, kSt_o, ih (fun b hb => hp b (by omega)) (fun b hb => ha b (by omega)),
      ha n (by omega), kBlk_sum]
    have hs : ∑ κ ∈ range 128, Pw n κ * (keyPair P r tok h d (128 * (P.splits * n + s) + κ)).2 =
        ∑ k ∈ blockKeys P r s tok n, pExp (P.scale * log2eF32) (mUseOf (P.scale * log2eF32)
          (kBlk P r s tok h d n) (kSt P r s tok h d n)) (keyPair P r tok h d k) *
            (keyPair P r tok h d k).2 := by
      rw [← sum_block P r s tok n]
      refine sum_congr rfl fun κ hκ => ?_
      rw [hp n (by omega) κ (mem_range.1 hκ)]
      split_ifs <;> simp
    rw [hs]
    ring

end PTX.Kernels.InklingRelDecode.Proof.Lib.SoftRow

end
end

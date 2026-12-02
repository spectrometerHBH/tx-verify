-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Mathlib.Tactic.IntervalCases
public import Kernels.InklingRelDecode.Proof.Softmax.Data.ExponentValues

/-! ## Softmax.Data.W1Pair -/

section

public section

/-! # Pairs of exact words

`PE v x y`: the 64-bit pair `v` splits into the exact words of `x` and `y`. The join of two exact
words is one, and the packed fused multiply-add of exact pairs is the pair of the exact results. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open Ref.Vals (okVal)
open PTX.V5.Step (addEReal_coe erealValue_coe mulEReal_coe)
open PTX PTX.Proof PTX.Assumption

noncomputable section

@[expose] def PE (v : Value) (x y : EReal) : Prop :=
  ∃ a b, splitValue 64 v = (a, b) ∧ Ev a x ∧ Ev b y

theorem clean_ev {v : Value} {x : EReal} (h : Ev v x) : V5.Core.Clean v := by
  obtain ⟨rfl, hx⟩ := h
  induction x using EReal.rec with
  | bot => rw [V5.Step.erealValue_bot]; exact ⟨rfl, nofun, by intro w y h; cases h; decide⟩
  | top => exact absurd rfl hx
  | coe r => rw [erealValue_coe]; exact ⟨rfl, nofun, nofun⟩

theorem pe_join {a b : Value} {x y : EReal} (ha : Ev a x) (hb : Ev b y) :
    PE (joinValue a b) x y :=
  ⟨a, b, split_join_clean (clean_ev ha) (clean_ev hb), ha, hb⟩

theorem PE.read {v : Value} {x y : EReal} (h : PE v x y) :
    V5.Step.readPairV v = some (.ok (x, y)) := by
  obtain ⟨a, b, e, ha, hb⟩ := h
  exact Lib.pairRead_of_reads (by rw [e]; exact ha.read) (by rw [e]; exact hb.read)

theorem pe_fma2 {d a b c : Value} {x0 x1 y0 y1 z0 z1 : ℝ} (ha : PE a x0 x1) (hb : PE b y0 y1)
    (hc : PE c z0 z1) :
    PE (okVal d (Gen.biasFma a b c)) ((x0 * y0 + z0 : ℝ) : EReal) ((x1 * y1 + z1 : ℝ) : EReal) := by
  have e := Lib.fma2E_reads (w0 := ((x0 * y0 + z0 : ℝ) : EReal))
    (w1 := ((x1 * y1 + z1 : ℝ) : EReal))
    ha.read hb.read hc.read (by rw [mulEReal_coe, Option.bind_some, addEReal_coe])
    (by rw [mulEReal_coe, Option.bind_some, addEReal_coe])
  rw [Lib.okVal_ok e]
  exact ⟨_, _, rfl, ⟨rfl, EReal.coe_ne_top _⟩, ⟨rfl, EReal.coe_ne_top _⟩⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.W1Max -/

section

public section

/-! # The first window's maximum on exact scores

The last run of the first window (`runM`) takes the maximum of the 64 scores of the 32 pairs
(registers 2447 to 2478). When each score is the exact word of `xs i` (no `+inf`), register 1520
is the exact word of the maximum. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open Ref.Vals (maxE okVal)
open PTX PTX.Proof PTX.Assumption

set_option maxRecDepth 100000
noncomputable section

theorem ev_max2 {d a b : Value} {x y : EReal} (ha : Ev a x) (hb : Ev b y) :
    Ev (okVal d (maxE [a, b])) (max x y) := by
  have e : maxE [a, b] = pure (erealValue .f32 (max x y)) := by
    unfold maxE
    simp only [Ref.Vals.idealMax, ha.read, hb.read, bindRead]
  rw [e]
  exact ⟨rfl, ne_top_max ha.2 hb.2⟩

/-- The pairs the maximum reads: the exact words of `xs`. -/
@[expose] def PairsEv (W : Nat → Value) (xs : Nat → EReal) : Prop :=
  ∀ r, 2447 ≤ r → r < 2479 → PE (W r) (xs (2 * (r - 2447))) (xs (2 * (r - 2447) + 1))

theorem ev_of_eq {v : Value} {x y : EReal} (h : Ev v x) (e : x = y) : Ev v y := e ▸ h

/-- The maximum of the first `n` scores. -/
@[expose] def maxOf (xs : Nat → EReal) (n : Nat) : EReal := (Finset.range n).sup xs

theorem leaf1 {W : Nat → Value} {xs : Nat → EReal} (h : PairsEv W xs) {r : Nat}
    (h1 : 2447 ≤ r) (h2 : r < 2479) :
    Ev (splitValue 64 (W r)).1 (xs (2 * (r - 2447))) := by
  obtain ⟨a, b, e, ha, hb⟩ := h r h1 h2
  rw [e]
  exact ha

theorem leaf2 {W : Nat → Value} {xs : Nat → EReal} (h : PairsEv W xs) {r : Nat}
    (h1 : 2447 ≤ r) (h2 : r < 2479) :
    Ev (splitValue 64 (W r)).2 (xs (2 * (r - 2447) + 1)) := by
  obtain ⟨a, b, e, ha, hb⟩ := h r h1 h2
  rw [e]
  exact hb

private theorem ev_scoreMax2 {d a b : Value} {x y : EReal} (ha : Ev a x) (hb : Ev b y) :
    Ev (Ref.Vals.okVal d (Ref.Vals.maxE [a, b])) (max x y) := by
  exact ev_max2 ha hb

private theorem ev_scoreMax3 {d a b c : Value} {x y z : EReal}
    (ha : Ev a x) (hb : Ev b y) (hc : Ev c z) :
    Ev (Ref.Vals.okVal d (Ref.Vals.maxE [a, b, c])) (max (max x y) z) := by
  exact ev_max3 ha hb hc

theorem m_exact {W : Nat → Value} {xs : Nat → EReal} (h : PairsEv W xs) :
    Ev (runM.V' W 1520) (maxOf xs 64) := by
  show Ev (Gen.w1m_v1837 W) _
  obtain ⟨x, hx, e⟩ : ∃ x, Ev (Gen.w1m_v1837 W) x ∧ x = maxOf xs 64 :=
    ⟨_, by
    repeat' first
      | (apply leaf1 h <;> omega)
      | (apply leaf2 h <;> omega)
      | apply ev_scoreMax3 | apply ev_scoreMax2, by
    refine le_antisymm ?_ (Finset.sup_le fun i hi => ?_)
    · simp only [maxOf, max_le_iff]
      repeat' constructor
      all_goals exact Finset.le_sup (f := xs) (Finset.mem_range.2 (by norm_num))
    · have : i < 64 := Finset.mem_range.1 hi
      interval_cases i <;> simp only [Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, le_max_iff,
        le_refl, true_or, or_true]⟩
  exact e ▸ hx

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.IntWord -/

section

public section

/-! # 32-bit integer words and the predicate select

`w32 z` is the 32-bit word of the integer `z`. The adds and subtracts of the first window's mask
run (pcs 1467 to 1755) act on such words as on integers, a compare with an immediate reads the
word's signed value, and `selp` with the `-inf` immediate gives the word or `-inf`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Assumption

set_option maxRecDepth 100000
noncomputable section

/-- The 32-bit word of an integer. -/
@[expose] def w32 (z : ℤ) : Value := .bits 32 (truncBits 32 (BitVec.ofInt 64 z))

theorem toNat_w (z : ℤ) : (truncBits 32 (BitVec.ofInt 64 z)).toNat = (z % 2 ^ 32).toNat := by
  unfold truncBits
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have : (2:ℕ) ^ 64 = 2^32 * 2^32 := by norm_num
  have h2 : (0:ℤ) ≤ z % 2 ^ 64 := Int.emod_nonneg _ (by norm_num)
  have h3 : (z % 2 ^ 64) % 2 ^ 32 = z % 2 ^ 32 := Int.emod_emod_of_dvd _ (by norm_num)
  have h4 : 0 ≤ z % 2 ^ 32 := Int.emod_nonneg _ (by norm_num)
  have h5 : z % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by norm_num)
  have h6 : z % 2 ^ 64 < 2 ^ 64 := Int.emod_lt_of_pos _ (by norm_num)
  omega

theorem toSigned_w {z : ℤ} (h1 : -2 ^ 31 ≤ z) (h2 : z < 2 ^ 31) :
    toSigned 32 (truncBits 32 (BitVec.ofInt 64 z)) = z := by
  unfold toSigned
  have : (truncBits 32 (BitVec.ofInt 64 z)).toNat % 2 ^ 32 = (z % 2 ^ 32).toNat := by
    rw [toNat_w]
    have h4 : 0 ≤ z % 2 ^ 32 := Int.emod_nonneg _ (by norm_num)
    have h5 : z % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by norm_num)
    omega
  rw [this]
  have h4 : 0 ≤ z % 2 ^ 32 := Int.emod_nonneg _ (by norm_num)
  have h5 : z % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by norm_num)
  dsimp only
  split_ifs with h <;> omega

theorem trunc_add (x y : ℤ) : truncBits 32 (truncBits 32 (BitVec.ofInt 64 x) +
    truncBits 32 (BitVec.ofInt 64 y)) = truncBits 32 (BitVec.ofInt 64 (x + y)) := by
  apply BitVec.eq_of_toNat_eq
  have hx := toNat_w x
  have hy := toNat_w y
  have hxy := toNat_w (x + y)
  generalize truncBits 32 (BitVec.ofInt 64 x) = A at *
  generalize truncBits 32 (BitVec.ofInt 64 y) = B at *
  rw [hxy]
  unfold truncBits
  rw [BitVec.toNat_ofNat, BitVec.toNat_add, hx, hy]
  have h4 : 0 ≤ x % 2 ^ 32 := Int.emod_nonneg _ (by norm_num)
  have h5 : 0 ≤ y % 2 ^ 32 := Int.emod_nonneg _ (by norm_num)
  have h6 : x % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by norm_num)
  have h7 : y % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by norm_num)
  have h8 : (x + y) % 2 ^ 32 = ((x % 2 ^ 32) + (y % 2 ^ 32)) % 2 ^ 32 := by
    rw [Int.add_emod]
  omega

theorem trunc_idem (z : ℤ) :
    truncBits 32 (truncBits 32 (BitVec.ofInt 64 z)) = truncBits 32 (BitVec.ofInt 64 z) := by
  apply BitVec.eq_of_toNat_eq
  have h := toNat_w z
  generalize truncBits 32 (BitVec.ofInt 64 z) = A at *
  rw [h]
  unfold truncBits
  rw [BitVec.toNat_ofNat, h]
  have h4 : 0 ≤ z % 2 ^ 32 := Int.emod_nonneg _ (by norm_num)
  have h5 : z % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by norm_num)
  omega

theorem trunc_sub (x y : ℤ) : truncBits 32 (truncBits 32 (BitVec.ofInt 64 x) -
    truncBits 32 (BitVec.ofInt 64 y)) = truncBits 32 (BitVec.ofInt 64 (x - y)) := by
  apply BitVec.eq_of_toNat_eq
  have hx := toNat_w x
  have hy := toNat_w y
  have hxy := toNat_w (x - y)
  generalize truncBits 32 (BitVec.ofInt 64 x) = A at *
  generalize truncBits 32 (BitVec.ofInt 64 y) = B at *
  rw [hxy]
  unfold truncBits
  rw [BitVec.toNat_ofNat, BitVec.toNat_sub, hx, hy]
  have h4 : 0 ≤ x % 2 ^ 32 := Int.emod_nonneg _ (by norm_num)
  have h5 : 0 ≤ y % 2 ^ 32 := Int.emod_nonneg _ (by norm_num)
  have h6 : x % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by norm_num)
  have h7 : y % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by norm_num)
  have h8 : (x - y) % 2 ^ 32 = ((x % 2 ^ 32) - (y % 2 ^ 32)) % 2 ^ 32 := by
    rw [Int.sub_emod]
  omega

theorem add_w (x y : ℤ) :
    Gen.valOrZero (Gen.addColumns (w32 x) (w32 y)) = w32 (x + y) := by
  simp [Gen.addColumns, Gen.word32, w32, Gen.valOrZero, Ref.Vals.okVal, bind, Except.bind,
    pure, Except.pure, trunc_idem, trunc_add]

theorem sub_w (x y : ℤ) :
    Gen.valOrZero (Gen.subColumns (w32 x) (w32 y)) = w32 (x - y) := by
  simp [Gen.subColumns, Gen.word32, w32, Gen.valOrZero, Ref.Vals.okVal, bind, Except.bind,
    pure, Except.pure, trunc_idem, trunc_sub]

/-- The signed value of the 32-bit word of an integer. -/
@[expose] def sg (z : ℤ) : ℤ := toSigned 32 (truncBits 32 (BitVec.ofInt 64 z))

theorem sg_eq {z : ℤ} (h1 : -2 ^ 31 ≤ z) (h2 : z < 2 ^ 31) : sg z = z := toSigned_w h1 h2

theorem setp_gt_w (z : ℤ) :
    Gen.valOrZero (Gen.compareWords .gt .s (w32 z) (Gen.immWord (-1))) =
      .pred (decide (0 ≤ sg z)) := by
  have hm : sg (-1) = -1 := sg_eq (by norm_num) (by norm_num)
  simp only [Gen.compareWords, Gen.word32, w32, Gen.valOrZero, Ref.Vals.okVal,
    bind, Except.bind, pure, Except.pure, trunc_idem, compare]
  change Value.pred (decide (sg (-1) < sg z)) = _
  rw [hm]
  exact congrArg Value.pred (decide_eq_decide.mpr (by omega))

theorem setp_lt_w (z : ℤ) :
    Gen.valOrZero (Gen.compareWords .lt .s (w32 z) (Gen.immWord 0)) =
      .pred (decide (sg z < 0)) := by
  have hm : sg 0 = 0 := sg_eq (by norm_num) (by norm_num)
  simp only [Gen.compareWords, Gen.word32, w32, Gen.valOrZero, Ref.Vals.okVal,
    bind, Except.bind, pure, Except.pure, trunc_idem, compare]
  change Value.pred (decide (sg z < sg 0)) = _
  rw [hm]

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.W1Bias -/

section

public section

/-! # The bias run on exact scores

The bias run of the first window (`runA`, pcs 1303 to 1465) adds the bias to the score pairs:
score pair `2447 + i` becomes `bias * (1 / scale) + S` on its two columns, the bias halves of the
pack `1916 + i` widened from `bf16`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Assumption

set_option maxRecDepth 100000
noncomputable section

/-- **What the bias run reads, exactly**: the scores `S`, the biases `β` (as `bf16` halves of the
packs) and the reciprocal `isc` of the scale. -/
structure BiasIn (V : Nat → Value) (S β : Nat → ℝ) (isc : ℝ) : Prop where
  score : ∀ r, 2447 ≤ r → r < 2479 →
    PE (V r) ((S (2 * (r - 2447)) : ℝ) : EReal) ((S (2 * (r - 2447) + 1) : ℝ) : EReal)
  lo : ∀ r, 1916 ≤ r → r < 1948 →
    readEReal .bf16 (splitValue 32 (V r)).1 = some (.ok ((β (2 * (r - 1916)) : ℝ) : EReal))
  hi : ∀ r, 1916 ≤ r → r < 1948 →
    readEReal .bf16 (splitValue 32 (V r)).2 = some (.ok ((β (2 * (r - 1916) + 1) : ℝ) : EReal))
  step : PE (V 1960) (isc : EReal) (isc : EReal)

theorem BiasIn.lo' {V S β isc} (h : BiasIn V S β isc) {r : Nat} (h1 : 1916 ≤ r) (h2 : r < 1948) :
    readEReal .bf16 (splitValue 32 (V r)).1 = some (.ok ((β (2 * (r - 1916)) : ℝ) : EReal)) :=
  h.lo r h1 h2

theorem BiasIn.hi' {V S β isc} (h : BiasIn V S β isc) {r : Nat} (h1 : 1916 ≤ r) (h2 : r < 1948) :
    readEReal .bf16 (splitValue 32 (V r)).2 =
      some (.ok ((β (2 * (r - 1916) + 1) : ℝ) : EReal)) :=
  h.hi r h1 h2

/-- The score of a column after the bias. -/
@[expose] def biased (S β : Nat → ℝ) (isc : ℝ) (j : Nat) : ℝ := β j * isc + S j

theorem ev_widen {d h : Value} {b : ℝ}
    (e : readEReal .bf16 h = some (.ok (b : EReal))) :
    Ev (Ref.Vals.okVal d (Gen.widenBias h)) (b : EReal) := by
  have he : Gen.widenBias h = .ok (erealValue .f32 (b : EReal)) := by
    simp only [Gen.widenBias, e]
  rw [he]
  exact ⟨rfl, EReal.coe_ne_top _⟩

private theorem pe_biasFma {d a b c : Value} {x0 x1 y0 y1 z0 z1 : ℝ}
    (ha : PE a x0 x1) (hb : PE b y0 y1) (hc : PE c z0 z1) :
    PE (Ref.Vals.okVal d (Gen.biasFma a b c))
      ((x0 * y0 + z0 : ℝ) : EReal) ((x1 * y1 + z1 : ℝ) : EReal) := by
  exact pe_fma2 ha hb hc

theorem a_exact {V : Nat → Value} {S β : Nat → ℝ} {isc : ℝ} (h : BiasIn V S β isc) :
    ∀ r, 2447 ≤ r → r < 2479 → PE (runA.V' V r) ((biased S β isc (2 * (r - 2447)) : ℝ) : EReal)
      ((biased S β isc (2 * (r - 2447) + 1) : ℝ) : EReal) := by
  intro r h1 h2
  have hm : r ∈ runA.outs := by
    have : ∀ r, 2447 ≤ r → r < 2479 → r ∈ runA.outs := by decide +kernel
    exact this r h1 h2
  refine V'_out runA runA_ok (P := fun r v => 2447 ≤ r → r < 2479 →
    PE v ((biased S β isc (2 * (r - 2447)) : ℝ) : EReal)
      ((biased S β isc (2 * (r - 2447) + 1) : ℝ) : EReal)) ?_ hm h1 h2
  intro p hp
  change p ∈ Gen.w1a_facts6 V at hp
  simp only [Gen.w1a_facts6, List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat' (rcases hp with rfl | hp)
  all_goals first
    | (intro h1 h2; dsimp only at h1 h2; exfalso; omega)
    | (intro _ _
       dsimp only
       refine pe_biasFma (pe_join ?_ ?_) h.step (h.score _ (by omega) (by omega))
       · apply ev_widen; apply BiasIn.lo' h <;> omega
       · apply ev_widen; apply BiasIn.hi' h <;> omega)

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.MaskExact -/

section

public section

/-! # The mask runs on exact scores

The mask of the first window (`runB`, pcs 1467 to 1599, and `runC`, pcs 1600 to 1755) keeps the
score of column `c` of the thread's 64 when `cO + b + c <= P`, with `cO` the thread's column
offset (registers 1901), `b` the block's first key (1912) and `P` the last visible key (the
constants of registers 1961 to 1992 hold `P - 2u` and `P - 2u - 1`, the odd one of the first
pair as `cO - P`). The runs compute the signed 32-bit differences and select the score or `-inf`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Assumption

set_option maxRecDepth 100000
noncomputable section

/-- The word is that of the integer. -/
@[expose] def IW (v : Value) (z : ℤ) : Prop := v = w32 z

/-- The difference column `c` is tested with (the odd column of the first pair is special). -/
@[expose] def zc (cO b P : ℤ) (c : Nat) : ℤ := if c = 1 then cO - P + b else P - c - (cO + b)

/-- Whether column `c` passes the test. -/
@[expose] def vis (cO b P : ℤ) (c : Nat) : Bool :=
  if c = 1 then decide (sg (zc cO b P 1) < 0) else decide (0 ≤ sg (zc cO b P c))

/-- The column a predicate register 98 to 133 tests. -/
@[expose] def colOfPred (p : Nat) : Nat := 62 - 2 * ((p - 98) / 2) + (p - 98) % 2

/-- The registers of the differences of the first 28 columns. -/
@[expose] def IsSub (r : Nat) : Prop :=
  r = 1014 ∨ r = 1015 ∨ r = 1018 ∨ (1021 ≤ r ∧ r ≤ 1066 ∧ (r - 1021) % 4 < 2)

instance : DecidablePred IsSub := fun r => by unfold IsSub; infer_instance

/-- The column a difference register belongs to. -/
@[expose] def colOfSub (r : Nat) : Nat :=
  if r = 1018 then 0 else if r = 1015 then 2 else if r = 1014 then 3
  else 2 * ((r - 1021) / 4) + (if (r - 1021) % 4 = 0 then 5 else 4)

/-- **What the mask runs read**: the column offset, the block's first key, the constants. -/
structure MaskIn (W : Nat → Value) (cO b P : ℤ) : Prop where
  col : IW (W 1901) cO
  base : IW (W 1912) b
  cst : ∀ u < 32, W (1961 + u) = joinValue (w32 (P - 2 * u))
    (w32 (if u = 0 then cO - P else P - 2 * u - 1))

theorem gt_p {x : Value} {z : ℤ} {b : Bool} (hx : IW x z) (hb : decide (0 ≤ sg z) = b) :
    Gen.valOrZero (Gen.compareWords .gt .s x (Gen.immWord (-1))) = .pred b := by
  rw [hx, setp_gt_w, hb]

theorem lt_p {x : Value} {z : ℤ} {b : Bool} (hx : IW x z) (hb : decide (sg z < 0) = b) :
    Gen.valOrZero (Gen.compareWords .lt .s x (Gen.immWord 0)) = .pred b := by
  rw [hx, setp_lt_w, hb]

theorem clean_w32 (z : ℤ) : V5.Core.Clean (w32 z) := by
  refine ⟨rfl, nofun, ?_⟩
  intro w x h
  have e : x = truncBits 32 (BitVec.ofInt 64 z) := (Value.bits.inj h).2.symm
  rw [e, toNat_w]
  have h5 : z % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by norm_num)
  have h4 : 0 ≤ z % 2 ^ 32 := Int.emod_nonneg _ (by norm_num)
  omega

theorem lo_iw {W : Nat → Value} {cO b P : ℤ} (h : MaskIn W cO b P) {r : Nat} (h1 : 1961 ≤ r)
    (h2 : r < 1993) : IW (splitValue 64 (W r)).1 (P - 2 * ((r : ℤ) - 1961)) := by
  have e := h.cst (r - 1961) (by omega)
  rw [show 1961 + (r - 1961) = r by omega] at e
  rw [e, split_join_clean (clean_w32 _) (clean_w32 _)]
  unfold IW
  dsimp only
  congr 1
  omega

theorem hi_iw {W : Nat → Value} {cO b P : ℤ} (h : MaskIn W cO b P) {r : Nat} (h1 : 1961 ≤ r)
    (h2 : r < 1993) : IW (splitValue 64 (W r)).2
      (if r = 1961 then cO - P else P - 2 * ((r : ℤ) - 1961) - 1) := by
  have e := h.cst (r - 1961) (by omega)
  rw [show 1961 + (r - 1961) = r by omega] at e
  rw [e, split_join_clean (clean_w32 _) (clean_w32 _)]
  unfold IW
  dsimp only
  congr 1
  split_ifs <;> omega

theorem pe_lo {v : Value} {x y : EReal} (h : PE v x y) : Ev (splitValue 64 v).1 x := by
  obtain ⟨a, b, e, ha, -⟩ := h
  rw [e]; exact ha

theorem pe_hi {v : Value} {x y : EReal} (h : PE v x y) : Ev (splitValue 64 v).2 y := by
  obtain ⟨a, b, e, -, hb⟩ := h
  rw [e]; exact hb

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.W1Fin -/

section

public section

/-! # The first window's word on the paths without a mask

On the path that skips the bias (`pick96`) register 1520 at pc 1838 is the maximum of the scores;
on the path that adds the bias without a mask (`pick97`) it is the maximum of the biased scores. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Assumption

set_option maxRecDepth 100000
noncomputable section

theorem vP_bias {V : Nat → Value} {x : Nat} (h1 : 1916 ≤ x) (h2 : x < 1948) : vP V x = V x :=
  V'_pass runP runP_ok (by decide +kernel) V h1 h2

theorem vP_score {V : Nat → Value} {x : Nat} (h1 : 2447 ≤ x) (h2 : x < 2479) : vP V x = V x :=
  V'_pass runP runP_ok (by decide +kernel) V h1 h2

theorem vP_step {V : Nat → Value} : vP V 1960 = V 1960 :=
  V'_pass runP runP_ok (lo := 1960) (hi := 1961) (by decide +kernel) V (by omega) (by omega)

theorem vT_score {W : Nat → Value} {x : Nat} (h1 : 2447 ≤ x) (h2 : x < 2479) :
    runT.V' W x = W x :=
  V'_pass runT runT_ok (by decide +kernel) W h1 h2

theorem fin96 {V : Nat → Value} {xs : Nat → EReal}
    (h : PairsEv V xs) (h96 : pick96 V = true) : Ev (vFin V 1520) (maxOf xs 64) := by
  have : vFin V 1520 = runM.V' (vP V) 1520 := by simp [vFin, h96, vS]
  rw [this]
  exact m_exact fun r h1 h2 => by rw [vP_score h1 h2]; exact h r h1 h2

theorem biasIn_vP {V : Nat → Value} {S β : Nat → ℝ} {isc : ℝ} (h : BiasIn V S β isc) :
    BiasIn (vP V) S β isc :=
  { score := fun r h1 h2 => by rw [vP_score h1 h2]; exact h.score r h1 h2
    lo := fun r h1 h2 => by rw [vP_bias h1 h2]; exact h.lo r h1 h2
    hi := fun r h1 h2 => by rw [vP_bias h1 h2]; exact h.hi r h1 h2
    step := by rw [vP_step]; exact h.step }

theorem fin97 {V : Nat → Value} {S β : Nat → ℝ} {isc : ℝ} (h : BiasIn V S β isc)
    (h96 : pick96 V = false) (h97 : pick97 V = true) :
    Ev (vFin V 1520) (maxOf (fun j => ((biased S β isc j : ℝ) : EReal)) 64) := by
  have : vFin V 1520 = runM.V' (runT.V' (vA V)) 1520 := by simp [vFin, h96, h97, vU]
  rw [this]
  exact m_exact fun r h1 h2 => by rw [vT_score h1 h2]; exact a_exact (biasIn_vP h) r h1 h2

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.MaskB -/

section

public section

/-! # The differences run of the mask

The run of pcs 1467 to 1599 writes, for each of the 64 columns of the thread, either the predicate
of the column's test (columns 28 to 63) or the signed difference the next run tests (the others). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Assumption

set_option maxRecDepth 100000
noncomputable section

/-- **What the run writes**: the predicates and the differences. -/
@[expose] def BOut (cO b P : ℤ) (r : Nat) (v : Value) : Prop :=
  (98 ≤ r → r < 134 → v = .pred (vis cO b P (colOfPred r))) ∧
  (IsSub r → IW v (zc cO b P (colOfSub r))) ∧ (r = 1139 → IW v (zc cO b P 1))

theorem iw_of {v : Value} {z z' : ℤ} (h : IW v z) (e : z = z') : IW v z' := e ▸ h

theorem addColumns_iw {x y : Value} {p q : ℤ} (hx : IW x p) (hy : IW y q) :
    IW (Gen.valOrZero (Gen.addColumns x y)) (p + q) := by
  rw [hx, hy]
  exact add_w p q

theorem subColumns_iw {x y : Value} {p q : ℤ} (hx : IW x p) (hy : IW y q) :
    IW (Gen.valOrZero (Gen.subColumns x y)) (p - q) := by
  rw [hx, hy]
  exact sub_w p q

private theorem columnGeZero {x : Value} {z : ℤ} {q : Bool}
    (hx : IW x z) (hq : decide (0 ≤ sg z) = q) :
    Gen.valOrZero (Gen.compareWords .gt .s x (Gen.immWord (-1))) = .pred q :=
  gt_p hx hq

theorem mask_b {W : Nat → Value} {cO b P : ℤ} (m : MaskIn W cO b P) {r : Nat}
    (hr : r ∈ runB.outs) : BOut cO b P r (runB.V' W r) := by
  refine V'_out runB runB_ok (P := BOut cO b P) (fun p hp => ?_) hr
  change p ∈ Gen.w1b_facts5 W at hp
  simp only [Gen.w1b_facts5, List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat' (rcases hp with rfl | hp)
  all_goals refine ⟨fun h1 h2 => ?_, fun h1 => ?_, fun h => ?_⟩
  all_goals dsimp only at *
  all_goals try (exfalso; first | omega | (simp only [IsSub] at *; omega))
  all_goals first
    | (apply columnGeZero
       · repeat' first
           | apply subColumns_iw | apply addColumns_iw | exact m.col | exact m.base
           | apply lo_iw m | apply hi_iw m | decide
       · simp only [vis, zc, colOfPred]
         first | (norm_num; done) | (norm_num; ring_nf))
    | (apply iw_of
       · repeat' first
           | apply subColumns_iw | apply addColumns_iw | exact m.col | exact m.base
           | apply lo_iw m | apply hi_iw m | decide
       · simp only [zc, colOfSub]
         first | (norm_num; done) | (norm_num; omega))

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.MaskC -/

section

public section

/-! # The select run of the mask

The run of pcs 1600 to 1755 replaces the score of each column by `-inf` unless its test passed. On
exact scores `xs` and the differences and predicates the previous run left, the pairs are exact
pairs of the scores of the columns that pass (`vis`) and `-inf`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Step (erealValue_coe)
open PTX PTX.Proof PTX.Assumption

set_option maxRecDepth 100000
noncomputable section

private theorem maskScore_ev {p w : Value} {q : Bool} {x : EReal}
    (hp : p = .pred q) (hw : Ev w x) :
    Ev (Gen.valOrZero (Gen.maskScore w p)) (if q then x else ⊥) := by
  subst p
  cases q
  · exact ev_bot
  · have hb : w.bytes = 4 := by
      obtain ⟨rfl, hx⟩ := hw
      induction x using EReal.rec with
      | bot => rw [V5.Step.erealValue_bot]; rfl
      | coe a => rw [erealValue_coe]; rfl
      | top => exact absurd rfl hx
    simpa [Gen.maskScore, pure, Except.pure, Ref.Vals.okVal, hb] using hw

private theorem maskGt {x : Value} {z : ℤ} {q : Bool}
    (hx : IW x z) (hq : decide (0 ≤ sg z) = q) :
    Gen.valOrZero (Gen.compareWords .gt .s x (Gen.immWord (-1))) = .pred q :=
  gt_p hx hq

private theorem maskLt {x : Value} {z : ℤ} {q : Bool}
    (hx : IW x z) (hq : decide (sg z < 0) = q) :
    Gen.valOrZero (Gen.compareWords .lt .s x (Gen.immWord 0)) = .pred q :=
  lt_p hx hq

/-- **The select run on exact scores.** -/
theorem mask_c {V : Nat → Value} {cO b P : ℤ} {xs : Nat → EReal}
    (hs : ∀ r, IsSub r → IW (V r) (zc cO b P (colOfSub r))) (h1139 : IW (V 1139) (zc cO b P 1))
    (hp : ∀ r, 98 ≤ r → r < 134 → V r = .pred (vis cO b P (colOfPred r)))
    (hx : PairsEv V xs) : PairsEv (runC.V' V) (fun c => if vis cO b P c then xs c else ⊥) := by
  intro r h1 h2
  have hm : r ∈ runC.outs := by
    have : ∀ r, 2447 ≤ r → r < 2479 → r ∈ runC.outs := by decide +kernel
    exact this r h1 h2
  refine V'_out runC runC_ok (P := fun r v => 2447 ≤ r → r < 2479 →
    PE v ((fun c => if vis cO b P c then xs c else ⊥) (2 * (r - 2447)))
      ((fun c => if vis cO b P c then xs c else ⊥) (2 * (r - 2447) + 1))) ?_ hm h1 h2
  intro p hq
  change p ∈ Gen.w1c_facts5 V at hq
  simp only [Gen.w1c_facts5, List.mem_cons, List.not_mem_nil, or_false] at hq
  repeat' (rcases hq with rfl | hq)
  all_goals
    intro _ _
    dsimp only
    refine pe_join ?_ ?_ <;> apply maskScore_ev
    all_goals first
      | exact pe_lo (hx _ (by norm_num) (by norm_num))
      | exact pe_hi (hx _ (by norm_num) (by norm_num))
      | exact hp _ (by norm_num) (by norm_num)
      | (apply maskGt
         · exact hs _ (by decide)
         · simp only [vis, zc, colOfSub]
           norm_num)
      | (apply maskLt
         · exact h1139
         · rfl)

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.MaskFin -/

section

public section

/-! # The first window's maximum on the masked path

On the path that adds the bias and masks, register 1520 at pc 1838 is the exact maximum of the
biased scores of the columns whose key is visible: `cO + b + c <= P`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Assumption

set_option maxRecDepth 100000
noncomputable section

/-- **The test is the key comparison** on 32-bit words that do not wrap. -/
theorem vis_iff {cO b P : ℤ} (h0 : 0 ≤ cO) (h1 : 0 ≤ b) (h2 : cO + b + 64 ≤ 2 ^ 31) (h3 : 0 ≤ P)
    (h4 : P < 2 ^ 31) {c : Nat} (hc : c < 64) : vis cO b P c = decide (cO + b + c ≤ P) := by
  unfold vis zc
  by_cases e : c = 1
  · subst e
    simp only [↓reduceIte, sg_eq (z := cO - P + b) (by omega) (by omega)]
    exact decide_eq_decide.mpr (by omega)
  · simp only [e, ↓reduceIte, sg_eq (z := P - c - (cO + b)) (by omega) (by omega)]
    exact decide_eq_decide.mpr (by omega)

theorem vB_score {W : Nat → Value} {x : Nat} (h1 : 2447 ≤ x) (h2 : x < 2479) :
    runB.V' W x = W x :=
  V'_pass runB runB_ok (by decide +kernel) W h1 h2

theorem isSub_out {r : Nat} (h : IsSub r) : r ∈ runB.outs := by
  have : ∀ r < 1067, IsSub r → r ∈ runB.outs := by decide +kernel
  exact this r (by unfold IsSub at h; omega) h

theorem pred_out {r : Nat} (h1 : 98 ≤ r) (h2 : r < 134) : r ∈ runB.outs := by
  have : ∀ r, 98 ≤ r → r < 134 → r ∈ runB.outs := by decide +kernel
  exact this r h1 h2

theorem mask_fin {V : Nat → Value} {S β : Nat → ℝ} {isc : ℝ} {cO b P : ℤ}
    (h : BiasIn V S β isc) (h96 : pick96 V = false) (h97 : pick97 V = false)
    (m : MaskIn (vA V) cO b P) :
    Ev (vFin V 1520) (maxOf (fun c => if vis cO b P c then ((biased S β isc c : ℝ) : EReal)
      else ⊥) 64) := by
  have e : vFin V 1520 = runM.V' (runT.V' (runC.V' (runB.V' (vA V)))) 1520 := by
    simp [vFin, h96, h97, vM]
  rw [e]
  have hB : PairsEv (runB.V' (vA V)) (fun c => ((biased S β isc c : ℝ) : EReal)) :=
    fun r h1 h2 => by rw [vB_score h1 h2]; exact a_exact (biasIn_vP h) r h1 h2
  have hC := mask_c (V := runB.V' (vA V)) (cO := cO) (b := b) (P := P)
    (fun r hr => (mask_b m (isSub_out hr)).2.1 hr)
    ((mask_b m (r := 1139) (by decide +kernel)).2.2 rfl)
    (fun r h1 h2 => (mask_b m (pred_out h1 h2)).1 h1 h2) hB
  exact m_exact fun r h1 h2 => by rw [vT_score h1 h2]; exact hC r h1 h2

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.MaskConst -/

section

public section

/-! # The constants the mask reads, from the entry

At the wait of the score load the registers the mask runs read are the column offset
(`t / 16 % 2 * 64` for thread `t`, register 1956 and its 32-bit copy 1901), the block's first key
(register 1912, `128 * (split + i * splits)`) and the 32 pairs of constants (registers 1961 to
1992) the setup code derives from the words past the first token (`P0`, register 482) and the
thread's token (register 496): `P = P0 + token`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open RegisterFacts (lookupD lookup_some)
open PTX.V5.Core (b32 b64)
open PTX PTX.Proof PTX.Assumption Control

set_option maxRecDepth 100000
noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

theorem en496 {V : Nat → Value} {t : Nat} (ht : t < 256) (h : V 462 = b32 t) :
    Gen.en_v583 V = b32 (token t) := by
  have : ∀ t < 256, Gen.en_v583 (fun r => if r = 462 then b32 t else b32 0) = b32 (token t) := by
    decide +kernel
  rw [← this t ht]
  simp only [Gen.en_v583, Gen.en_v582, Gen.en_v581, Gen.en_v580, Gen.en_v579, Gen.en_v578,
    Gen.en_v577, Gen.en_v576, h, ↓reduceIte]

theorem en798 {V : Nat → Value} {t : Nat} (ht : t < 256) (h : V 462 = b32 t) :
    Gen.en_v588 V = b32 (t / 16 % 2 * 64) := by
  have : ∀ t < 256, Gen.en_v588 (fun r => if r = 462 then b32 t else b32 0) =
      b32 (t / 16 % 2 * 64) := by decide +kernel
  rw [← this t ht]
  simp only [Gen.en_v588, Gen.en_v587, h, ↓reduceIte]

theorem add_imm_w (k x : ℤ) :
    Gen.valOrZero (Gen.addColumns (w32 x) (Gen.entryImm 32 k)) = w32 (x + k) :=
  addColumns_iw (q := k) rfl rfl

/-- The pair of two words of integers. -/
@[expose] def JW (v : Value) (x y : ℤ) : Prop := v = joinValue (w32 x) (w32 y)

theorem jw_join {a b : Value} {x y : ℤ} (ha : IW a x) (hb : IW b y) : JW (joinValue a b) x y := by
  rw [ha, hb]; rfl

theorem add_imm_iw {x : Value} {p : ℤ} (k : ℤ) (hx : IW x p) :
    IW (Gen.valOrZero (Gen.addColumns x (Gen.entryImm 32 k))) (p + k) :=
  addColumns_iw hx rfl

theorem io_cst {V : Nat → Value} {cO P : ℤ} (h810 : IW (V 810) P) (h811 : IW (V 811) (cO - P)) :
    ∀ p ∈ Gen.io_facts3 V, 1961 ≤ p.1 → p.1 < 1993 →
      JW p.2 (P - 2 * ((p.1 : ℤ) - 1961))
        (if p.1 = 1961 then cO - P else P - 2 * ((p.1 : ℤ) - 1961) - 1) := by
  intro p hp
  simp only [Gen.io_facts3, List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat' (rcases hp with rfl | hp)
  all_goals first
    | (intro h1 h2; dsimp only at h1 h2; exfalso; omega)
    | (intro _ _
       dsimp only
       apply jw_join
       all_goals first
         | (refine iw_of h810 ?_; omega)
         | (refine iw_of h811 ?_; split_ifs <;> omega)
         | (refine iw_of (add_imm_iw _ h810) ?_; omega))


theorem g4_496 (ht : g % L.block < 256) : lookupD (G4 e L g) 496 = b32 (token (g % L.block)) := by
  have : lookupD (G4 e L g) 496 = Gen.en_v583 (lookupD (G0 e L g)) := by
    simp [G4, G3, G2, G1, lookupD, Gen.ng_facts1, Gen.e8_facts1, Gen.dv_facts1, Gen.en_facts1,
      List.lookup]
  rw [this]
  exact en496 ht (by simp [G0, lookupD])

theorem g4_798 (ht : g % L.block < 256) :
    lookupD (G4 e L g) 798 = b32 (g % L.block / 16 % 2 * 64) := by
  have : lookupD (G4 e L g) 798 = Gen.en_v588 (lookupD (G0 e L g)) := by
    simp [G4, G3, G2, G1, lookupD, Gen.ng_facts1, Gen.e8_facts1, Gen.dv_facts1, Gen.en_facts1,
      List.lookup]
  rw [this]
  exact en798 ht (by simp [G0, lookupD])

theorem g4_482 : lookupD (G4 e L g) 482 = e.prior := by
  simp [G4, G3, G2, G1, G0, lookupD, Gen.ng_facts1, Gen.e8_facts1, Gen.dv_facts1, Gen.en_facts1,
    List.lookup]


theorem b32_iw {n : Nat} (h : n < 2 ^ 32) : IW (b32 n) n := by
  unfold IW w32 b32
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [toNat_w]
  simp only [BitVec.toNat_ofNat]
  have h1 : ((n : ℤ) % 2 ^ 32).toNat = n := by omega
  rw [h1]
  omega

theorem g5_810 {P0 : ℤ} (hp : e.prior = w32 P0) (ht : g % L.block < 256) :
    IW (lookupD (G5 e L g) 810) (P0 + (token (g % L.block) : Nat)) := by
  have : lookupD (G5 e L g) 810 = Gen.ie_v814 (lookupD (G4 e L g)) := by
    simp [G5, lookupD, Gen.ie_facts1]
  rw [this]
  apply addColumns_iw
  · rw [g4_482]; exact hp
  · rw [g4_496 ht]; exact b32_iw (by unfold token row; omega)

theorem g5_811 {P0 : ℤ} (hp : e.prior = w32 P0) (ht : g % L.block < 256) :
    IW (lookupD (G5 e L g) 811)
      ((g % L.block / 16 % 2 * 64 : Nat) - (P0 + (token (g % L.block) : Nat))) := by
  have : lookupD (G5 e L g) 811 = Gen.ie_v815 (lookupD (G4 e L g)) := by
    simp [G5, lookupD, Gen.ie_facts1, List.lookup]
  rw [this]
  apply subColumns_iw
  · rw [g4_798 ht]; exact b32_iw (by omega)
  · apply addColumns_iw
    · rw [g4_482]; exact hp
    · rw [g4_496 ht]; exact b32_iw (by unfold token row; omega)

theorem derV_cst {P0 : ℤ} (hp : e.prior = w32 P0) (ht : g % L.block < 256) {r : Nat}
    (h1 : 1961 ≤ r) (h2 : r < 1993) :
    JW (derV e L g r) (P0 + (token (g % L.block) : Nat) - 2 * ((r : ℤ) - 1961))
      (if r = 1961 then ((g % L.block / 16 % 2 * 64 : Nat) : ℤ) - (P0 + (token (g % L.block) : Nat))
        else P0 + (token (g % L.block) : Nat) - 2 * ((r : ℤ) - 1961) - 1) := by
  have hk : r ∈ (Gen.io_facts3 (lookupD (G5 e L g))).map Prod.fst := by
    simp only [Gen.io_facts3, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false]
    omega
  obtain ⟨v, hv⟩ := lookup_some hk
  have e6 : derV e L g r = v := by
    simp [derV, G6, lookupD, lookup_app_left hv]
  have := io_cst (g5_810 hp ht) (g5_811 hp ht) (r, v) (mem_of_lookupK hv) h1 h2
  rw [e6]
  exact this


theorem w1V_1912 {d : D} (hs : d.c.site = .waitLd) :
    w1V e L g d 1912 = u32 ((e.split + d.c.i * e.splits) * 128) := by
  rw [w1V_eq hs (by decide +kernel)]
  unfold lookupD baseF
  simp only [lookup_append_eq, waitControlFacts, lookup_factsFrom]
  have h : 1912 ∈ waitControlRegs := by decide +kernel
  simp [h]
  simp [valueOf, scalarValue]

theorem w1V_1956 {d : D} (hs : d.c.site = .waitLd) :
    w1V e L g d 1956 = b64 (g % L.block / 16 % 2 * 64) := by
  rw [w1V_eq hs (by decide +kernel)]
  unfold lookupD baseF
  simp only [lookup_append_eq, waitControlFacts, lookup_factsFrom]
  have h : 1956 ∈ waitControlRegs := by decide +kernel
  simp [h]
  simp [valueOf, scalarValue]

theorem w1V_cst {d : D} (hs : d.c.site = .waitLd) {r : Nat} (h1 : 1961 ≤ r) (h2 : r < 1993) :
    w1V e L g d r = derV e L g r := by
  rw [w1V_eq hs (by simp only [kW1, List.mem_append, List.mem_range'_1]; omega)]
  unfold lookupD baseF
  simp only [lookup_append_eq, waitControlFacts, lookup_factsFrom]
  have h : r ∉ waitControlRegs := by
    have : ∀ r, 1961 ≤ r → r < 1993 → r ∉ waitControlRegs := by decide +kernel
    exact this r h1 h2
  have h' : r ∈ keysC := by
    simp only [keysC, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inr ⟨r - 1960, by omega, by omega⟩
  simp [dF, dFS, startF, pF, wF, wFS, hs, inRound, derF, lookup_factsFrom, h, h']
  simp only [List.lookup, beq_false_of_ne (show r ≠ 498 by omega),
    beq_false_of_ne (show r ≠ 1914 by omega), beq_false_of_ne (show r ≠ 482 by omega),
    beq_false_of_ne (show r ≠ 484 by omega), beq_false_of_ne (show r ≠ 483 by omega),
    beq_false_of_ne (show r ≠ 199 by omega), Option.getD_none]
theorem cvt_1901 (x : Nat) (v : Value) :
    IW (Ref.Vals.okVal v (Gen.narrowIndex (b64 x))) x := by
  have e : Gen.narrowIndex (b64 x) = .ok (.bits 32 (truncBits 32 (BitVec.ofNat 64 x))) := by
    simp only [Gen.narrowIndex, Gen.word64, b64, Except.map]
    have h64 : truncBits 64 (BitVec.ofNat 64 x) = BitVec.ofNat 64 x := by
      apply BitVec.eq_of_toNat_eq
      simp [truncBits, BitVec.toNat_ofNat]
    rw [h64]
  rw [e]
  unfold Ref.Vals.okVal IW w32
  congr 1

/-- **The mask's inputs at the wait of the score load.** -/
theorem maskIn_w1 {d : D} (hs : d.c.site = .waitLd) {P0 : ℤ} (hp : e.prior = w32 P0)
    (ht : g % L.block < 256) (hb : (e.split + d.c.i * e.splits) * 128 < 2 ^ 32) :
    MaskIn (vA (w1V e L g d)) ((g % L.block / 16 % 2 * 64 : Nat) : ℤ)
      (((e.split + d.c.i * e.splits) * 128 : Nat) : ℤ)
      (P0 + (token (g % L.block) : Nat)) := by
  have p1956 : vP (w1V e L g d) 1956 = b64 (g % L.block / 16 % 2 * 64) := by
    rw [vP, V'_notin runP runP_ok _ (by decide +kernel), w1V_1956 hs]
  refine ⟨?_, ?_, fun u hu => ?_⟩
  · refine V'_out runA runA_ok
      (P := fun r v => r = 1901 → IW v ((g % L.block / 16 % 2 * 64 : Nat) : ℤ))
      (fun q hq => ?_) (show 1901 ∈ runA.outs by decide +kernel) rfl
    change q ∈ Gen.w1a_facts6 (vP (w1V e L g d)) at hq
    simp only [Gen.w1a_facts6, List.mem_cons, List.not_mem_nil, or_false] at hq
    repeat' (rcases hq with rfl | hq)
    all_goals first
      | (intro h; dsimp only at h; omega)
      | (intro _
         show IW (Gen.valOrZero (Gen.narrowIndex (vP (w1V e L g d) 1956))) _
         rw [p1956]
         exact cvt_1901 _ _)
  · rw [vA, V'_notin runA runA_ok _ (by decide +kernel), vP,
      V'_notin runP runP_ok _ (by decide +kernel), w1V_1912 hs]
    unfold u32
    rw [Nat.mod_eq_of_lt hb]
    exact b32_iw hb
  · have h1 : 1961 + u < 1993 := by omega
    rw [vA, V'_notin runA runA_ok _ (by
      have : ∀ r, 1961 ≤ r → r < 1993 → r ∉ runA.outs := by decide +kernel
      exact this _ (by omega) h1), vP, V'_notin runP runP_ok _ (by
      have : ∀ r, 1961 ≤ r → r < 1993 → r ∉ runP.outs := by decide +kernel
      exact this _ (by omega) h1), w1V_cst hs (by omega) h1]
    have := derV_cst (e := e) (L := L) (g := g) hp ht (r := 1961 + u) (by omega) h1
    unfold JW at this
    rw [this]
    congr 2 <;> omega

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.PredIn -/

section

public section

/-! # The two predicates the first window leaves are predicates

Registers 179 and 180 are copies of the head predicates (registers 1 and 2) when the window skips
the bias, and the conjunctions of the window's tests (`runT`) on the other paths; either way the
exponent window selects on predicates. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Assumption

set_option maxRecDepth 100000
noncomputable section

theorem runT_preds {W : Nat → Value} (h1901 : ∃ w x, W 1901 = .bits w x)
    (h1912 : ∃ w x, W 1912 = .bits w x) (h484 : ∃ w x, W 484 = .bits w x) :
    (∃ q, Gen.w1t_v1762 W = .pred q) ∧ ∃ q, Gen.w1t_v1763 W = .pred q := by
  obtain ⟨w1, x1, e1⟩ := h1901
  obtain ⟨w2, x2, e2⟩ := h1912
  obtain ⟨w3, x3, e3⟩ := h484
  obtain ⟨y, e58⟩ : ∃ y, Gen.w1t_v1758 W = .bits 32 y := by
    rw [Gen.w1t_v1758, e2]
    exact ⟨_, rfl⟩
  obtain ⟨p9, e59⟩ : ∃ q, Gen.w1t_v1759 W = .pred q := by
    rw [Gen.w1t_v1759, e58, e3]
    exact ⟨_, rfl⟩
  obtain ⟨p0, e60⟩ : ∃ q, Gen.w1t_v1760 W = .pred q := by
    rw [Gen.w1t_v1760, e58]
    exact ⟨_, rfl⟩
  have e61 : Gen.w1t_v1761 W = .pred (p9 && p0) := by
    rw [Gen.w1t_v1761, e59, e60]
    rfl
  constructor
  · obtain ⟨p7, e57⟩ : ∃ q, Gen.w1t_v1757 W = .pred q := by
      rw [Gen.w1t_v1757, e1]
      exact ⟨_, rfl⟩
    rw [Gen.w1t_v1762, e57, e61]
    exact ⟨_, rfl⟩
  · obtain ⟨p6, e56⟩ : ∃ q, Gen.w1t_v1756 W = .pred q := by
      rw [Gen.w1t_v1756, e1]
      exact ⟨_, rfl⟩
    rw [Gen.w1t_v1763, e56, e61]
    exact ⟨_, rfl⟩

theorem runT_q {W : Nat → Value} (h1901 : ∃ w x, W 1901 = .bits w x)
    (h1912 : ∃ w x, W 1912 = .bits w x) (h484 : ∃ w x, W 484 = .bits w x) :
    (∃ q, runT.V' W 179 = .pred q) ∧ ∃ q, runT.V' W 180 = .pred q := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := runT_preds h1901 h1912 h484
  constructor
  · refine ⟨a, ?_⟩
    refine V'_out runT runT_ok (P := fun r v => r = 179 → v = .pred a) (fun p hp => ?_)
      (show 179 ∈ runT.outs by decide +kernel) rfl
    change p ∈ Gen.w1t_facts1 W at hp
    simp only [Gen.w1t_facts1, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · intro _; exact ha
    · intro h; dsimp only at h; omega
  · refine ⟨b, ?_⟩
    refine V'_out runT runT_ok (P := fun r v => r = 180 → v = .pred b) (fun p hp => ?_)
      (show 180 ∈ runT.outs by decide +kernel) rfl
    change p ∈ Gen.w1t_facts1 W at hp
    simp only [Gen.w1t_facts1, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · intro h; dsimp only at h; omega
    · intro _; exact hb

/-- **The predicates the exponent window selects on** exist on every path. -/
theorem fin_q {V : Nat → Value} (h1 : ∃ q, V 1 = .pred q) (h2 : ∃ q, V 2 = .pred q)
    (hA : ∃ w x, vA V 1901 = .bits w x) (hB : ∃ w x, vA V 1912 = .bits w x)
    (hC : ∃ w x, vA V 484 = .bits w x) :
    (∃ q, vFin V 179 = .pred q) ∧ ∃ q, vFin V 180 = .pred q := by
  have n179 : (179 : Nat) ∉ runM.outs := by decide +kernel
  have n180 : (180 : Nat) ∉ runM.outs := by decide +kernel
  by_cases h96 : pick96 V = true
  · simp only [vFin, h96, ↓reduceIte, vS, V'_notin runM runM_ok _ n179,
      V'_notin runM runM_ok _ n180]
    obtain ⟨q1, e1⟩ := h1
    obtain ⟨q2, e2⟩ := h2
    constructor
    · refine ⟨q1, ?_⟩
      refine V'_out runP runP_ok (P := fun r v => r = 179 → v = .pred q1) (fun p hp => ?_)
        (show 179 ∈ runP.outs by decide +kernel) rfl
      change p ∈ Gen.w1p_facts1 V at hp
      simp only [Gen.w1p_facts1, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      all_goals first
        | (intro h; dsimp only at h; omega)
        | (intro _; exact Gen.w1p_copy_left _ _ e1)
    · refine ⟨q2, ?_⟩
      refine V'_out runP runP_ok (P := fun r v => r = 180 → v = .pred q2) (fun p hp => ?_)
        (show 180 ∈ runP.outs by decide +kernel) rfl
      change p ∈ Gen.w1p_facts1 V at hp
      simp only [Gen.w1p_facts1, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      all_goals first
        | (intro h; dsimp only at h; omega)
        | (intro _; exact Gen.w1p_copy_right _ _ e2)
  · by_cases h97 : pick97 V = true
    · simp only [vFin, h96, h97, vU, ↓reduceIte, V'_notin runM runM_ok _ n179,
        V'_notin runM runM_ok _ n180]
      exact runT_q hA hB hC
    · simp only [vFin, h96, h97, vM, ↓reduceIte, V'_notin runM runM_ok _ n179,
        V'_notin runM runM_ok _ n180, Bool.false_eq_true]
      refine runT_q ?_ ?_ ?_
      · rwa [V'_notin runC runC_ok _ (by decide +kernel),
          V'_notin runB runB_ok _ (by decide +kernel)]
      · rwa [V'_notin runC runC_ok _ (by decide +kernel),
          V'_notin runB runB_ok _ (by decide +kernel)]
      · rwa [V'_notin runC runC_ok _ (by decide +kernel),
          V'_notin runB runB_ok _ (by decide +kernel)]

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.W1Score -/

section

public section

/-! # The scores the first window leaves, exactly

Whatever path the first window takes, the 64 score registers it leaves (`scoreRegs`) hold the exact
word of the score of their column: the raw score without a bias (`pick96`), the biased score
(`pick97`) or the biased score of the visible columns and `-inf` of the others. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Assumption

set_option maxRecDepth 100000
noncomputable section

/-- The column a score register holds. -/
@[expose] def colOfSrc (r : Nat) : Nat := ((List.range 64).map srcTab).idxOf r

/-- The exact score of a column on the path the predicates choose. -/
@[expose] def w1Score (V : Nat → Value) (S β : Nat → ℝ) (isc : ℝ) (cO b P : ℤ) (c : Nat) : EReal :=
  if pick96 V = true then ((S c : ℝ) : EReal)
  else if pick97 V = true then ((biased S β isc c : ℝ) : EReal)
  else if vis cO b P c then ((biased S β isc c : ℝ) : EReal) else ⊥

theorem scores_ev {W : Nat → Value} {xs : Nat → EReal} (h : PairsEv W xs) :
    ∀ r ∈ scoreRegs, Ev (runM.V' W r) (xs (colOfSrc r)) := by
  intro r hr
  refine V'_out runM runM_ok (P := fun r v => r ∈ scoreRegs → Ev v (xs (colOfSrc r)))
    (fun p hp => ?_) (scoreRegs_runM r hr) hr
  change p ∈ Gen.w1m_facts3 W at hp
  simp only [Gen.w1m_facts3, List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat' (rcases hp with rfl | hp)
  all_goals first
    | (intro h1; dsimp only at h1; exfalso; revert h1; decide +kernel)
    | (intro _
       first
         | exact pe_lo (h _ (by norm_num) (by norm_num))
         | exact pe_hi (h _ (by norm_num) (by norm_num)))

/-- **The first window's registers are those of the exact scores**, on every path. -/
theorem w1_pairs {V : Nat → Value} {S β : Nat → ℝ} {isc : ℝ} {cO b P : ℤ}
    (h : BiasIn V S β isc) (m : MaskIn (vA V) cO b P) :
    ∃ W, vFin V = runM.V' W ∧ PairsEv W (w1Score V S β isc cO b P) := by
  by_cases h96 : pick96 V = true
  · refine ⟨vP V, by funext r; simp [vFin, h96, vS], fun r h1 h2 => ?_⟩
    simp only [w1Score, h96, ↓reduceIte]
    rw [vP_score h1 h2]
    exact h.score r h1 h2
  by_cases h97 : pick97 V = true
  · have hA := a_exact (biasIn_vP h)
    refine ⟨runT.V' (vA V), by funext r; simp [vFin, h96, h97, vU], fun r h1 h2 => ?_⟩
    simp only [w1Score, h96, h97, ↓reduceIte]
    rw [vT_score h1 h2]
    exact hA r h1 h2
  · have hB : PairsEv (runB.V' (vA V)) (fun c => ((biased S β isc c : ℝ) : EReal)) :=
      fun r h1 h2 => by rw [vB_score h1 h2]; exact a_exact (biasIn_vP h) r h1 h2
    have hC := mask_c (V := runB.V' (vA V)) (cO := cO) (b := b) (P := P)
      (fun r hr => (mask_b m (isSub_out hr)).2.1 hr)
      ((mask_b m (r := 1139) (by decide +kernel)).2.2 rfl)
      (fun r h1 h2 => (mask_b m (pred_out h1 h2)).1 h1 h2) hB
    have hk : w1Score V S β isc cO b P = fun c =>
        if vis cO b P c then ((biased S β isc c : ℝ) : EReal) else ⊥ := by
      funext c
      simp [w1Score, h96, h97]
    refine ⟨runT.V' (runC.V' (runB.V' (vA V))), by funext r; simp [vFin, h96, h97, vM],
      fun r h1 h2 => ?_⟩
    rw [hk, vT_score h1 h2]
    exact hC r h1 h2

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

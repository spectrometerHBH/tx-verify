-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Softmax.Data.NumericFacts

/-! ## Softmax.Data.AlphaNum -/

section

public section

/-! # The rescale factor is a number

The rescale factor of a round (`Lib.alphaVal`, register 507) is `1` or `2 ^ x` with `x` the scaled
difference of the running maximum and the round's maximum, where the maximum is replaced by `0` when
it is `-inf`. With a positive scale and both maxima a number or `-inf` the difference is a number
or `-inf`, so the factor is a number whichever way the test falls. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open Ref.Vals (ex2E mulE okVal setpE subE)
open PTX.V5.Step (addEReal_coe mulEReal_coe)
open PTX PTX.Proof PTX.Assumption PTX.Kernels.InklingRelDecode.Proof

noncomputable section

theorem sub_has {fz : Bool} {d a b : Value} (ha : (Kd.s .ni).Has a) (hb : (Kd.s .fl).Has b) :
    (Kd.s .ni).Has (okVal d (subE fz a b)) := by
  obtain ⟨x, hx, lx⟩ := SK.lane_of (k := .ni) (by decide) ha
  obtain ⟨y, hy, ly⟩ := SK.lane_of (k := .fl) (by decide) hb
  obtain ⟨s, rfl⟩ := ly
  have hz : ∃ z, addEReal x (-(s : EReal)) = some z ∧ SK.ni.Lane z := by
    rcases lx with ⟨r, rfl⟩ | rfl
    · rw [← EReal.coe_neg]
      exact ⟨_, addEReal_coe r (-s), .inl ⟨_, rfl⟩⟩
    · rw [← EReal.coe_neg]
      exact ⟨⊥, V5.Step.addEReal_bot_coe _, .inr rfl⟩
  obtain ⟨z, hz, lz⟩ := hz
  rw [Lib.okVal_ok (Lib.subE_reads hx hy hz)]
  exact SK.has_erealValue lz

theorem mul_has {fz : Bool} {d a b : Value} (ha : (Kd.s .pw).Has a) (hb : (Kd.s .ni).Has b) :
    (Kd.s .ni).Has (okVal d (mulE fz a b)) := by
  obtain ⟨-, r, hr, hx⟩ := ha
  obtain ⟨y, hy, ly⟩ := SK.lane_of (k := .ni) (by decide) hb
  have hz : ∃ z, mulEReal (r : EReal) y = some z ∧ SK.ni.Lane z := by
    rcases ly with ⟨s, rfl⟩ | rfl
    · exact ⟨_, mulEReal_coe r s, .inl ⟨_, rfl⟩⟩
    · exact ⟨⊥, by simp [mulEReal, hr.ne', EReal.coe_mul_bot_of_pos hr], .inr rfl⟩
  obtain ⟨z, hz, lz⟩ := hz
  rw [Lib.okVal_ok (Lib.mulE_reads hx hy hz)]
  exact SK.has_erealValue lz

theorem ex2_has {fz : Bool} {d a : Value} (ha : (Kd.s .ni).Has a) :
    (Kd.s .fl).Has (okVal d (ex2E fz a)) := by
  rcases ha with ⟨-, r, hr⟩ | rfl
  · rw [Lib.okVal_ok (Lib.ex2E_real hr)]
    exact has_float_fl _
  · rw [Lib.okVal_ok (Lib.ex2E_negInf fz)]
    exact has_float_fl _

/-- The maximum the factor uses: `0` when the new maximum is `-inf`, else the maximum. -/
theorem sel_mx_has {mx : Value} (hmx : (Kd.s .ni).Has mx) :
    (Kd.s .fl).Has (if Ref.Vals.predOf (.pred (Ref.Vals.okPred (setpE (.ord .eq) false mx
      (.bits 32 4286578688)))) = true then Value.bits 32 0 else mx) := by
  rcases hmx with h | rfl
  · obtain ⟨r, hr⟩ := h.2
    have hy : readEReal .f32 (.bits 32 4286578688) = some (.ok ⊥) := V5.Core.readEReal_negInf
    rw [Lib.setpE_reads (cmp := .eq) (Or.inl rfl) hr hy]
    simp only [Ref.Vals.okPred, erealCompare, Ref.Vals.predOf, EReal.coe_ne_bot, decide_false,
      Bool.false_eq_true,
      ↓reduceIte]
    exact ⟨h.1, r, hr⟩
  · have hy : readEReal .f32 (.bits 32 4286578688) = some (.ok ⊥) := V5.Core.readEReal_negInf
    rw [Lib.setpE_reads (cmp := .eq) (Or.inl rfl) V5.Core.readEReal_negInf hy]
    simp only [Ref.Vals.okPred, erealCompare, Ref.Vals.predOf, decide_true, ↓reduceIte]
    exact zero_has

/-- **The rescale factor is a number**: for a positive scale word and maxima that are a number or
`-inf`. -/
theorem alpha_real {c m mx : Value} (hc : (Kd.s .pw).Has c) (hm : (Kd.s .ni).Has m)
    (hmx : (Kd.s .ni).Has mx) : (Kd.s .fl).Has (Lib.alphaVal c m mx 507) := by
  have hs := sel_mx_has hmx
  simp [Lib.alphaVal, Function.update, Lib.alphaIn, Ref.Vals.opndVal]
  generalize (if Ref.Vals.predOf
      (.pred (Ref.Vals.okPred (setpE (.ord .eq) false mx (.bits 32 4286578688)))) = true
    then Value.bits 32 0 else mx) = s at hs ⊢
  split_ifs
  · exact one_has
  · exact ex2_has (mul_has hc (sub_has hm hs))

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.NumExp -/

section

public section

/-! # Words that read as numbers: the exponent and the probability pack

Closure lemmas for the operations of the exponent window and of the probability pack, in the style
of `NumLib.lean`: the scaled score minus the maximum (`fma`), the product of two numbers (the
rescale), and the conversion of two numbers to a pair of `bf16` numbers (`cvt.rn.bf16x2.f32`,
`bf16Exact`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open Ref.Vals (floatE fmaI mulE okVal)
open PTX.V5.Step (addEReal_coe erealValue_coe mulEReal_coe)
open PTX PTX.Proof PTX.Assumption

noncomputable section

/-- **A number or `-inf` times a positive number plus a number is a number or `-inf`.** -/
theorem fma_has {fz : Bool} {d a b c : Value} (ha : (Kd.s .ni).Has a) (hb : (Kd.s .pw).Has b)
    (hc : (Kd.s .fl).Has c) : (Kd.s .ni).Has (okVal d (floatE (fmaI .rn fz) [a, b, c])) := by
  obtain ⟨x, hx, lx⟩ := SK.lane_of (k := .ni) (by decide) ha
  obtain ⟨-, r, hr, hy⟩ := hb
  obtain ⟨z, hz, lz⟩ := SK.lane_of (k := .fl) (by decide) hc
  obtain ⟨s, rfl⟩ := lz
  have hw : ∃ w, (mulEReal x (r : EReal)).bind (addEReal · (s : EReal)) = some w ∧
      SK.ni.Lane w := by
    rcases lx with ⟨q, rfl⟩ | rfl
    · exact ⟨_, by rw [mulEReal_coe]; exact addEReal_coe .., .inl ⟨_, rfl⟩⟩
    · exact ⟨⊥, by rw [mul_inf_pos hr]; exact V5.Step.addEReal_bot_coe _, .inr rfl⟩
  obtain ⟨w, hw, lw⟩ := hw
  rw [Lib.okVal_ok (Lib.fmaE_reads hx hy hz hw)]
  exact SK.has_erealValue lw

/-- **The product of two numbers is a number.** -/
theorem mul_fl_has {fz : Bool} {d a b : Value} (ha : (Kd.s .fl).Has a) (hb : (Kd.s .fl).Has b) :
    (Kd.s .fl).Has (okVal d (mulE fz a b)) := by
  obtain ⟨-, r, hr⟩ := ha
  obtain ⟨-, s, hs⟩ := hb
  rw [Lib.okVal_ok (Lib.mulE_reads hr hs (mulEReal_coe r s))]
  rw [erealValue_coe]
  exact has_float_fl _

/-- A pair of `bf16` numbers (the words of the probability store). -/
@[expose] def BfNum (v : Value) : Prop := ∃ x y : ℝ, v = .pair (.float .bf16 x) (.float .bf16 y)


end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.NumVal -/

section

public section

/-! # Words that are the exact value of an extended real

`Ev v x` says the word `v` is `erealValue .f32 x` (`.float .f32 r` for a real, the `-inf`
pattern for `⊥`) and `x` is no `+inf`. Each lemma gives the outcome of an instruction on such
words: the word of the exact result (`idealArith` is exact on reals, `-inf` times a positive real
or plus a real stays `-inf`). The generated values of a window are terms of these outcomes, so a
window's registers are read off by applying the lemmas. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open Ref.Vals (addI ex2E floatE fmaI mulE okVal)
open PTX.V5.Step (addEReal_coe erealValue_coe mulEReal_coe)
open PTX PTX.Proof PTX.Assumption

noncomputable section

export Lib (Ev Rd)

theorem ev_real (r : ℝ) : Ev (.float .f32 r) (r : EReal) :=
  ⟨(erealValue_coe r).symm, EReal.coe_ne_top r⟩

theorem ev_bot : Ev V5.Core.negInf32 ⊥ := ⟨(V5.Step.erealValue_bot).symm, (by simp)⟩

/-- The `f32` product of a number or `-inf` and a positive number. -/
theorem mulEReal_pos {x : EReal} (hx : x ≠ ⊤) {y : ℝ} (hy : 0 < y) :
    mulEReal x (y : EReal) = some (x * y) := by
  induction x using EReal.rec with
  | bot => rw [mul_inf_pos hy, EReal.bot_mul_coe_of_pos hy]
  | coe r => rw [mulEReal_coe, EReal.coe_mul]
  | top => exact absurd rfl hx

theorem addEReal_real {x : EReal} (hx : x ≠ ⊤) (z : ℝ) :
    addEReal x (z : EReal) = some (x + z) := by
  induction x using EReal.rec with
  | bot => rw [V5.Step.addEReal_bot_coe, EReal.bot_add]
  | coe r => rw [addEReal_coe, EReal.coe_add]
  | top => exact absurd rfl hx

theorem ne_top_mul {x : EReal} (hx : x ≠ ⊤) {y : ℝ} (hy : 0 < y) : x * y ≠ ⊤ := by
  induction x using EReal.rec with
  | bot => rw [EReal.bot_mul_coe_of_pos hy]; exact (by simp)
  | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_top _
  | top => exact absurd rfl hx

theorem ne_top_add {x : EReal} (hx : x ≠ ⊤) (z : ℝ) : x + z ≠ ⊤ := by
  induction x using EReal.rec with
  | bot => rw [EReal.bot_add]; exact (by simp)
  | coe r => rw [← EReal.coe_add]; exact EReal.coe_ne_top _
  | top => exact absurd rfl hx

theorem ev_mul {fz : Bool} {d a b : Value} {x : EReal} {y : ℝ} (ha : Ev a x) (hb : Ev b y)
    (hy : 0 < y) : Ev (okVal d (mulE fz a b)) (x * y) :=
  ⟨by rw [Lib.okVal_ok (Lib.mulE_reads ha.read hb.read (mulEReal_pos ha.2 hy))],
    ne_top_mul ha.2 hy⟩

theorem ev_fma {fz : Bool} {d a b c : Value} {x : EReal} {y z : ℝ} (ha : Ev a x) (hb : Ev b y)
    (hc : Ev c z) (hy : 0 < y) : Ev (okVal d (floatE (fmaI .rn fz) [a, b, c])) (x * y + z) := by
  have h : (mulEReal x (y : EReal)).bind (addEReal · (z : EReal)) = some (x * y + z) := by
    rw [mulEReal_pos ha.2 hy]; exact addEReal_real (ne_top_mul ha.2 hy) z
  exact ⟨by rw [Lib.okVal_ok (Lib.fmaE_reads ha.read hb.read hc.read h)],
    ne_top_add (ne_top_mul ha.2 hy) z⟩

/-- `2 ^ x`, `0` for `-inf`. -/
@[expose] def pw2 (x : EReal) : ℝ := if x = ⊥ then 0 else (2 : ℝ) ^ x.toReal

theorem ev_ex2 {fz : Bool} {d a : Value} {x : EReal} (ha : Ev a x) :
    Ev (okVal d (ex2E fz a)) (pw2 x : ℝ) := by
  have hx := ha.2
  have : Ev (okVal d (ex2E fz a)) ((pw2 x : ℝ) : EReal) := by
    induction x using EReal.rec with
    | bot =>
      rw [ha.1, V5.Step.erealValue_bot, Lib.okVal_ok (Lib.ex2E_negInf fz)]
      simpa [pw2] using ev_real 0
    | coe r =>
      rw [Lib.okVal_ok (Lib.ex2E_real ha.read)]
      simpa [pw2] using ev_real _
    | top => exact absurd rfl hx
  exact this

theorem ev_add {fz : Bool} {d a b : Value} {x y : ℝ} (ha : Ev a x) (hb : Ev b y) :
    Ev (okVal d (floatE (addI fz) [a, b])) ((x + y : ℝ) : EReal) :=
  ⟨by rw [Lib.okVal_ok (Lib.addE_reads ha.read hb.read (addEReal_coe x y))],
    EReal.coe_ne_top _⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.RoundNum -/

section

public section

/-! # The maxima of the rounds are numbers or `-inf`

The scale word is a positive number (`Pre.scalePos`). When the words a lane's shuffles of pc 1838
sent and received are each a number or `-inf`, the running maximum and the round's new maximum
(`mRound`, `mxRound`) are, and so the rescale factor `alphaWord` is a number
(`Data/AlphaNum.lean`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open Ref.Vals (okVal)
open PTX.V5.Core (b32)
open PTX PTX.Proof PTX.Assumption PTX.Kernels.InklingRelDecode

noncomputable section

/-- **The scale word of the launch is a positive number.** -/
theorem scaleW_has {Q : Params} {L : Launch} {m : Mem0} (hp : Pre Q L m) :
    (Kd.s .pw).Has (scaleW L) := by
  have h := scaleVal_float hp
  have e : scaleW L = .float .f32 (Q.scale * log2eF32) := by
    simp [scaleW, Lib.scaleWord, Lib.mulE_fin h valFloat_log2e, okVal]
  have pos : 0 < Q.scale * log2eF32 := mul_pos hp.scalePos (by unfold log2eF32; norm_num)
  rw [e]
  exact ⟨V5.Core.clean_float _, _, pos, V5.Core.readEReal_float _⟩

theorem mxWord_has {m a b : Value} (hm : (Kd.s .ni).Has m) (ha : (Kd.s .ni).Has a)
    (hb : (Kd.s .ni).Has b) : (Kd.s .ni).Has (Lib.mxWord m a b) := by
  simp only [Lib.mxWord]
  exact max3_has hm ha hb

theorem mNext_has {c m mx : Value} (hm : (Kd.s .ni).Has m) (hmx : (Kd.s .ni).Has mx) :
    (Kd.s .ni).Has (Lib.mNext c m mx) := by
  simp only [Lib.mNext, Ref.Vals.opndVal, alphaVal_m, alphaVal_mx]
  split_ifs <;> assumption

theorem init_has : (Kd.s .ni).Has (b32 4286578688) := Or.inr rfl

/-- The running maximum after any rounds of words that are numbers or `-inf`. -/
theorem mAfter_has (c : Value) (ps : List (Value × Value))
    (h : ∀ p ∈ ps, (Kd.s .ni).Has p.1 ∧ (Kd.s .ni).Has p.2) : (Kd.s .ni).Has (mAfter c ps) := by
  induction ps using List.reverseRecOn with
  | nil => exact init_has
  | append_singleton ps p ih =>
    rw [mAfter_append]
    have ih := ih fun q hq => h q (List.mem_append_left _ hq)
    have hp := h p (List.mem_append_right _ (List.mem_singleton_self p))
    exact mNext_has ih (mxWord_has ih hp.1 hp.2)

/-- **The running maximum of a round** is a number or `-inf` when the words of the earlier
rounds are. -/
theorem mRound_has {L : Launch} {X : Execution} {g j : Nat}
    (h : ∀ p ∈ roundWords X g j, (Kd.s .ni).Has p.1 ∧ (Kd.s .ni).Has p.2) :
    (Kd.s .ni).Has (mRound L X g j) :=
  mAfter_has _ _ fun p hp => h p (List.mem_of_mem_dropLast hp)

/-- **The new maximum of a round** is a number or `-inf` when the words of the rounds are. -/
theorem mxRound_has {L : Launch} {X : Execution} {g j : Nat}
    (h : ∀ p ∈ roundWords X g j, (Kd.s .ni).Has p.1 ∧ (Kd.s .ni).Has p.2) :
    (Kd.s .ni).Has (mxRound L X g j) := by
  unfold mxRound
  cases hl : (roundWords X g j).getLast? with
  | none => exact SK.mono (a := .fl) (b := .ni) (by decide) zero_has
  | some p =>
    have hp := h p (List.mem_of_getLast? hl)
    exact mxWord_has (mRound_has h) hp.1 hp.2

/-- **The rescale factor of a round is a number.** -/
theorem alphaWord_has {Q : Params} {L : Launch} {m : Mem0} (hp : Pre Q L m) {X : Execution}
    {g j : Nat}
    (h : ∀ p ∈ roundWords X g j, (Kd.s .ni).Has p.1 ∧ (Kd.s .ni).Has p.2) :
    (Kd.s .fl).Has (alphaWord (scaleW L) (mRound L X g j) (mxRound L X g j)) :=
  alpha_real (scaleW_has hp) (mRound_has h) (mxRound_has h)

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

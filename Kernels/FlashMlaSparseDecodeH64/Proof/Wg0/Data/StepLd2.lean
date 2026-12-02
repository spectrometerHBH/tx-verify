-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Wg0
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.NumBlockFull
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.OutputChunk
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.Kinds
import Lemmas.V5.Step.OutRun
import Mathlib.Tactic.FinCases
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.ProbabilityWindow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control.StrictSmr
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.CertLookup
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.ControlPath
public import Tactics.KernelRfl
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.LocalRules
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control.SuccPc
import Kernels.FlashMlaSparseDecodeH64.Proof.Ref.Wg0SinkV5
import Lemmas.V5.Core.Tmpl
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Epi.StepAt
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Loop.StepAt
import Kernels.FlashMlaSparseDecodeH64.Proof.Ref.Wg0V5
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.NoUbMem
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard1
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard2
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard0
import Lemmas.V5.Core.Values

section

open scoped PTX.Kernels.FlashMlaSparseDecodeH64.Proof.CertLookup

open PTX.V5.Cert (codeTable_at)

section

-- domain: valid-rows
public section

/-! # The epilogue's row-sum stages against the extended reals

The runs `e1` (the masked maximum and sum: the true maximum `r` is `-inf` where the row has no kept
column), `e3` (the final sum `l + p` with the peer's word `p`), `e5` and `e6`/`e7` (the factor:
zero for a zero sum, else `1 / (sum + 2^(sink - maximum))`), as "reads as" statements on the words
the runs leave in their registers. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Assumption PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

noncomputable section

set_option linter.unusedSimpArgs false

theorem w0e_pred_bot {V : Nat → Value} {r : EReal} (hr : Rd (V 2885) r) :
    predOf (e1_v1147 V) = decide (r = ⊥) := by
  unfold e1_v1147
  rw [setpE_reads (.inl rfl) (rd_read hr) readEReal_negInf]
  rfl

theorem w0e_e1 (V : Nat → Value) {r : EReal} {m l : ℝ} (hr : Rd (V 2885) r)
    (hm : Rd (V 2950) m) (hl : Rd (V 2955) l) :
    Rd (lookupD (e1_facts1 V) 481) (w0EMax r m) ∧
      Rd (lookupD (e1_facts1 V) 1727) ((w0ESum r l : ℝ) : EReal) := by
  have hp := w0e_pred_bot hr
  constructor
  · change Rd (e1_v1151 V) _
    unfold e1_v1151 w0EMax
    rw [hp]
    by_cases h : r = ⊥
    · simp only [h, decide_true, ↓reduceIte]
      exact rd_negInf
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact hm
  · change Rd (e1_v1150 V) _
    unfold e1_v1150 w0ESum
    rw [hp]
    by_cases h : r = ⊥
    · simp only [h, decide_true, ↓reduceIte]
      exact w0_rd_lI
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact hl

/-- **The final sum** (`e3`): the masked sum plus the peer's word. -/
theorem w0e_e3 (V : Nat → Value) {a p : ℝ} (ha : Rd (V 1727) a) (hp : Rd (V 1728) p) :
    Rd (lookupD (e3_facts1 V) 482) ((a + p : ℝ) : EReal) := by
  change Rd (e3_v1158 V) _
  unfold e3_v1158
  rw [addE_reads (rd_read ha) (rd_read hp) (V5.Step.addEReal_coe a p), erealValue_f32]
  exact rd_float _

theorem w0e_pred_zero (W : Nat → Value) {s : ℝ} (hs : Rd (W 482) s) :
    predOf (e5_v1189 W) = decide (s = 0) := by
  unfold e5_v1189
  rw [setpE_reads (.inl rfl) (rd_read hs) (V5.Step.readEReal_of_valFloat valFloat_zeroWord)]
  simp [erealCompare]
  rfl

theorem w0e_fac_core (W : Nat → Value) {s e : ℝ} (hs : Rd (W 482) s)
    (hv : e6_v1193 W = .float .f32 e) (hs0 : 0 ≤ s) (hne : s ≠ 0) (he : 0 ≤ e) :
    Rd (e6_v1196 W) ((1 / (s + e) : ℝ) : EReal) := by
  have h2 : e6_v1194 W = .float .f32 (s + e) := by
    unfold e6_v1194
    rw [hv, addE_reads (rd_read hs) (readEReal_float e) (V5.Step.addEReal_coe s e),
      erealValue_f32]
    rfl
  have hpos : s + e ≠ 0 := by
    have : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hne)
    positivity
  have e1 : fF (approxE (divI true)) [.reg 1744, .reg 1743] [e6_v1195 W, e6_v1194 W] =
      approxE (divI true) [e6_v1195 W, e6_v1194 W] := by
    simp [fF, fOpnd, lk, regsOf, regOf, List.lookup]
  have hd : approxE (divI true) [e6_v1195 W, e6_v1194 W] = .ok (.float .f32 (1 / (s + e))) :=
    approxE_div_fin valFloat_oneWord (by rw [h2]; simp [valFloat, pure, Except.pure]) hpos
  unfold e6_v1196
  rw [e1, hd]
  exact rd_float _

theorem w0e_e6_ex2 (W : Nat → Value) {m : ℝ} {sk : EReal} (hm : Rd (W 481) m)
    (hk : Rd (W 2880) sk) : e6_v1193 W = .float .f32 (w0Sk2 sk m) := by
  unfold e6_v1193 e6_v1192
  rcases rd_lane hk with ⟨k, rfl⟩ | rfl
  · rw [subE_reads (z := ((k + -m : ℝ) : EReal)) (rd_read hk) (rd_read hm)
      (by rw [← EReal.coe_neg]; exact V5.Step.addEReal_coe k (-m))]
    simp only [okVal, erealValue_f32]
    rw [ex2E_real (readEReal_float _)]
    simp [w0Sk2, sub_eq_add_neg]
  · rw [subE_reads (z := ⊥) (rd_read hk) (rd_read hm) (by simp [addEReal])]
    simp only [okVal, erealValue_bot]
    rw [ex2E_negInf]
    simp [w0Sk2]

theorem w0e_e6 (W : Nat → Value) {s m : ℝ} {sk : EReal} (hs : Rd (W 482) s) (hm : Rd (W 481) m)
    (hk : Rd (W 2880) sk) (hs0 : 0 ≤ s) (hne : s ≠ 0) :
    Rd (e6_v1196 W) (((1 / (s + w0Sk2 sk m) : ℝ)) : EReal) :=
  w0e_fac_core W hs (w0e_e6_ex2 W hm hk) hs0 hne (by
    unfold w0Sk2; split_ifs <;> positivity)

/-- **The zero-sum test and the factor** (`e5`, `e6`): zero for a zero sum, else the quotient. -/
theorem w0e_zj (W : Nat → Value) {s m : ℝ} {sk : EReal} (hs : Rd (W 482) s)
    (hm : s ≠ 0 → Rd (W 481) m) (hk : Rd (W 2880) sk) (hs0 : 0 ≤ s) :
    Rd (if predOf (e5_v1189 W) then e5_v1190 W else e6_v1196 W) ((w0Fac s sk m : ℝ) : EReal) := by
  rw [w0e_pred_zero W hs]
  by_cases h : s = 0
  · have h0 : e5_v1190 W = lI := rfl
    simp only [h, decide_true, ↓reduceIte, w0Fac]
    exact w0_rd_lI
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, w0Fac]
    exact w0e_e6 W hs (hm h) hk hs0 h

/-- **The factor pair** (`e7`): the pair register `%rd588` holds the factor twice. -/
theorem w0e_e7 (V : Nat → Value) {f : ℝ} (hf : Rd (V 2956) f) :
    pairRead (lookupD (e7_facts1 V) 3577) = some (.ok ((f : EReal), (f : EReal))) :=
  pairRead_join hf hf

/-- **The factor pair of the epilogue** from the loop's end values (`e1`, `e3`, `e5`-`e7`): with
the maximum `r`, the carried statistics `m`, `l`, the sink word `sk` and the peer's word `p`, the
pair register holds `w0Fac (w0ESum r l + p) sk m` twice. A row without a kept column has no peer
sum (`r = -inf` needs `p = 0`). -/
theorem w0e_fac (V : Nat → Value) (pe : Value) {r : EReal} {m l p : ℝ} {sk : EReal}
    (hr : Rd (V 2885) r) (hm : Rd (V 2950) m) (hl : Rd (V 2955) l) (hk : Rd (V 2880) sk)
    (hp : Rd pe p) (hl0 : 0 ≤ l) (hp0 : 0 ≤ p) (hrp : r = ⊥ → p = 0) :
    pairRead (lookupD (f_fac V pe) 3577) =
      some (.ok ((w0Fac (w0ESum r l + p) sk m : ℝ), (w0Fac (w0ESum r l + p) sk m : ℝ))) := by
  obtain ⟨h481, h1727⟩ := w0e_e1 V hr hm hl
  have h0 : 0 ≤ w0ESum r l := by unfold w0ESum; split_ifs <;> first | exact le_rfl | exact hl0
  have h482 : Rd (lookupD (f_ew V pe) 482) ((w0ESum r l + p : ℝ) : EReal) :=
    w0e_e3 (f_ex1 V pe) (a := w0ESum r l) h1727 hp
  have hz : Rd (lookupD (f_ew V pe) 2880) sk := hk
  have hzj : Rd (f_zj V pe) ((w0Fac (w0ESum r l + p) sk m : ℝ) : EReal) := by
    refine w0e_zj (lookupD (f_ew V pe)) h482 (fun hne => ?_) hz (by positivity)
    have hr' : r ≠ ⊥ := fun h => hne (by simp [w0ESum, h, hrp h])
    have h481' : Rd (lookupD (f_ew V pe) 481) (w0EMax r m) := h481
    simpa [w0EMax, hr'] using h481'
  exact w0e_e7 _ (f := w0Fac (w0ESum r l + p) sk m) hzj

theorem f32Value_ln2 : f32Value 1060205080 = some (1453635 / 2097152) := by
  simp [f32Value, FloatFmt.decode, FloatFmt.layout, Layout.decode, Layout.fieldVal,
    Layout.magnitude, Layout.bias, Layout.width, FVal.num]
  norm_num

theorem valFloat_ln2 :
    valFloat .f32 (.bits 32 (BitVec.ofNat 64 1060205080)) = .ok lseLog2Factor := by
  have := V5.Core.valFloat_b32 f32Value_ln2 (by norm_num)
  simpa [b32, lseLog2Factor] using this

theorem w0e_v1163 (W : Nat → Value) {s : ℝ} (hs : W 482 = .float .f32 s) (h0 : 0 < s) :
    e4_v1163 W = .float .f32 (Real.log s / Real.log 2 * lseLog2Factor) := by
  have h1 : e4_v1162 W = .float .f32 (Real.log s / Real.log 2) := by
    unfold e4_v1162
    simp [lg2E, hs, valFloat, pure, Except.pure, Except.toOption, h0, okVal]
  have e1 : fF (mulL true) [.reg 1730, .f32imm 1060205080] [e4_v1162 W] =
      mulE true (e4_v1162 W) (.bits 32 (BitVec.ofNat 64 1060205080)) := by
    simp [fF, fOpnd, lk, regsOf, regOf, mulL]
  unfold e4_v1163
  rw [e1, h1, mulE_reads (readEReal_float _) (V5.Step.readEReal_of_valFloat valFloat_ln2)
    (V5.Step.mulEReal_coe _ _), erealValue_f32]
  rfl

private theorem zeroScaleProduct {y : ℝ} (hy : 0 < y) :
    Assumption.mulEReal ⊥ (y : EReal) = some ⊥ := by
  simp [Assumption.mulEReal, hy.ne', EReal.bot_mul_coe_of_pos hy]

theorem w0e_v1164 (W : Nat → Value) {s : ℝ} {M : EReal} (hs : W 482 = .float .f32 s)
    (hM : Rd (W 481) M) (h0 : 0 < s) :
    e4_v1164 W = erealValue .f32 (M * (lseLog2Factor : EReal) +
      ((Real.log s / Real.log 2 * lseLog2Factor : ℝ) : EReal)) := by
  have hc := V5.Step.readEReal_of_valFloat valFloat_ln2
  have e1 : fF (floatE (fmaI .rn true)) [.reg 481, .f32imm 1060205080, .reg 1731]
      [W 481, e4_v1163 W] =
      floatE (fmaI .rn true) [W 481, .bits 32 (BitVec.ofNat 64 1060205080), e4_v1163 W] := by
    simp [fF, fOpnd, lk, regsOf, regOf, List.lookup]
  have hpos : (0 : ℝ) < lseLog2Factor := by unfold lseLog2Factor; norm_num
  unfold e4_v1164
  rw [e1, w0e_v1163 W hs h0]
  have hw : (mulEReal M (lseLog2Factor : EReal)).bind (addEReal · ((Real.log s / Real.log 2 *
      lseLog2Factor : ℝ) : EReal)) = some (M * (lseLog2Factor : EReal) +
      ((Real.log s / Real.log 2 * lseLog2Factor : ℝ) : EReal)) := by
    rcases rd_lane hM with ⟨m, rfl⟩ | rfl
    · rw [V5.Step.mulEReal_coe]; simp only [Option.bind_some]
      rw [V5.Step.addEReal_coe]; rfl
    · rw [zeroScaleProduct hpos, Option.bind_some, addEReal_bot_coe,
        EReal.bot_mul_of_pos (by exact_mod_cast hpos), EReal.bot_add]
  rw [fmaE_reads (rd_read hM) hc (readEReal_float _) hw]
  rfl

theorem w0e_e4_pos (W : Nat → Value) {s : ℝ} {M : EReal} (hs : W 482 = .float .f32 s)
    (hM : Rd (W 481) M) (hp : 0 < s) : e4_v1166 W = w0LseV s M := by
  have h4 := w0e_v1164 W hs hM hp
  have hpos : (0 : ℝ) < lseLog2Factor := by unfold lseLog2Factor; norm_num
  have hs0 : ¬ s = 0 := hp.ne'
  unfold e4_v1166 e4_v1165
  rw [h4]
  rcases rd_lane hM with ⟨m, rfl⟩ | rfl
  · have hz : (m : EReal) * (lseLog2Factor : EReal) + ((Real.log s / Real.log 2 *
        lseLog2Factor : ℝ) : EReal) = ((m * lseLog2Factor + Real.log s / Real.log 2 *
        lseLog2Factor : ℝ) : EReal) := by push_cast; rfl
    have hcmp : erealCompare .eq ((m * lseLog2Factor + Real.log s / Real.log 2 *
        lseLog2Factor : ℝ) : EReal) ⊥ = false := decide_eq_false (EReal.coe_ne_bot _)
    rw [hz, erealValue_f32, setpE_reads (.inl rfl) (readEReal_float _) readEReal_negInf,
      hcmp]
    simp only [okPred, predOf, Bool.false_eq_true, ↓reduceIte]
    simp [w0LseV, hs0]
  · rw [EReal.bot_mul_of_pos (by exact_mod_cast hpos), EReal.bot_add, erealValue_bot,
      setpE_reads (.inl rfl) readEReal_negInf readEReal_negInf]
    simp [w0LseV, erealCompare, okPred, predOf, opndVal]

theorem w0e_lg2_zero : lg2E [.float .f32 0] = .ok negInf32 := by
  have hv : (valFloat .f32 (.float .f32 0)).toOption = some 0 := by
    simp [valFloat, pure, Except.pure, Except.toOption]
  unfold lg2E
  simp only [hv, lt_self_iff_false, ite_false]
  exact coreFloat_lg2_zero true

/-- The zero sum's chain (`e4`): `lg2` of zero, its scaling and the maximum's fma are `-inf`. -/
theorem w0e_zero_v1162 (W : Nat → Value) (hs : W 482 = .float .f32 0) :
    e4_v1162 W = negInf32 := by
  unfold e4_v1162
  rw [hs, w0e_lg2_zero]
  rfl

theorem w0e_zero_v1163 (W : Nat → Value) (hs : W 482 = .float .f32 0) :
    e4_v1163 W = negInf32 := by
  have hpos : (0 : ℝ) < lseLog2Factor := by unfold lseLog2Factor; norm_num
  have e1 : fF (mulL true) [.reg 1730, .f32imm 1060205080] [e4_v1162 W] =
      mulE true (e4_v1162 W) (.bits 32 (BitVec.ofNat 64 1060205080)) := by
    simp [fF, fOpnd, lk, regsOf, regOf, mulL]
  unfold e4_v1163
  rw [e1, w0e_zero_v1162 W hs, mulE_reads (z := ⊥) readEReal_negInf
    (V5.Step.readEReal_of_valFloat valFloat_ln2) (zeroScaleProduct hpos)]
  rfl

theorem w0e_zero_v1164 (W : Nat → Value) {M : EReal} (hs : W 482 = .float .f32 0)
    (hM : Rd (W 481) M) : e4_v1164 W = negInf32 := by
  have hpos : (0 : ℝ) < lseLog2Factor := by unfold lseLog2Factor; norm_num
  have e2 : fF (floatE (fmaI .rn true)) [.reg 481, .f32imm 1060205080, .reg 1731]
      [W 481, e4_v1163 W] =
      floatE (fmaI .rn true) [W 481, .bits 32 (BitVec.ofNat 64 1060205080), e4_v1163 W] := by
    simp [fF, fOpnd, lk, regsOf, regOf, List.lookup]
  unfold e4_v1164
  rw [e2, w0e_zero_v1163 W hs, fmaE_reads (z := ⊥) (rd_read hM)
    (V5.Step.readEReal_of_valFloat valFloat_ln2) readEReal_negInf (w := ⊥) ?_]
  · rw [erealValue_bot]; rfl
  · rcases rd_lane hM with ⟨m, rfl⟩ | rfl
    · rw [V5.Step.mulEReal_coe, Option.bind_some]
      unfold addEReal
      split_ifs with h
      · rcases h with ⟨h, -⟩ | ⟨-, h⟩
        · exact absurd h (EReal.coe_ne_top _)
        · exact absurd h (by simp)
      · simp
    · rw [zeroScaleProduct hpos]; simp [addEReal]

theorem w0e_e4_zero (W : Nat → Value) {M : EReal} (hs : W 482 = .float .f32 0)
    (hM : Rd (W 481) M) : e4_v1166 W = w0LseV 0 M := by
  have h4 := w0e_zero_v1164 W hs hM
  unfold e4_v1166 e4_v1165
  rw [h4, setpE_reads (.inl rfl) readEReal_negInf readEReal_negInf]
  simp [w0LseV, erealCompare, okPred, predOf, opndVal]

theorem w0e_e4 (W : Nat → Value) {s : ℝ} {M : EReal} (hs : W 482 = .float .f32 s)
    (hM : Rd (W 481) M) (h0 : 0 ≤ s) : lookupD (e4_facts1 W) 1733 = w0LseV s M := by
  rcases h0.lt_or_eq with hp | hz
  · exact w0e_e4_pos W hs hM hp
  · subst hz; exact w0e_e4_zero W hs hM

theorem w0e_e3_eq (V : Nat → Value) {a p : ℝ} (ha : Rd (V 1727) a) (hp : Rd (V 1728) p) :
    lookupD (e3_facts1 V) 482 = .float .f32 (a + p) := by
  change e3_v1158 V = _
  unfold e3_v1158
  rw [addE_reads (rd_read ha) (rd_read hp) (V5.Step.addEReal_coe a p), erealValue_f32]
  rfl

/-- **The LSE word of the epilogue** from the loop's end values (`e1`, `e3`, `e4`). -/
theorem w0e_lse (V : Nat → Value) (pe : Value) {r : EReal} {m l p : ℝ}
    (hr : Rd (V 2885) r) (hm : Rd (V 2950) m) (hl : Rd (V 2955) l) (hp : Rd pe p)
    (hl0 : 0 ≤ l) (hp0 : 0 ≤ p) :
    lookupD (f_lse V pe) 1733 = w0LseV (w0ESum r l + p) (w0EMax r m) := by
  obtain ⟨h481, h1727⟩ := w0e_e1 V hr hm hl
  have h0 : 0 ≤ w0ESum r l := by unfold w0ESum; split_ifs <;> first | exact le_rfl | exact hl0
  have h482 : lookupD (f_ew V pe) 482 = .float .f32 (w0ESum r l + p) :=
    w0e_e3_eq (f_ex1 V pe) (a := w0ESum r l) h1727 hp
  have h481' : Rd (lookupD (f_ew V pe) 481) (w0EMax r m) := h481
  exact w0e_e4 (lookupD (f_ew V pe)) h482 h481' (by positivity)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

/-! # Packed values of the epilogue output windows -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Assumption

noncomputable section

/-- Apply the epilogue's scalar factor to both lanes of the packed output. -/
private theorem epilogueProduct {a b c : Value} {x0 x1 f : ℝ}
    (ha : Rd a x0) (hb : Rd b x1)
    (hc : pairRead c = some (.ok ((f : EReal), (f : EReal)))) :
    floatE mul2NI [joinValue a b, c] =
      .ok (.pair (.float .f32 (x0 * f)) (.float .f32 (x1 * f))) := by
  have hxy : V5.Step.readPairV (joinValue a b) = some (.ok ((x0 : EReal), (x1 : EReal))) :=
    pairRead_join ha hb
  have hf : V5.Step.readPairV c = some (.ok ((f : EReal), (f : EReal))) := hc
  have hp : V5.Step.idealPair mulEReal (joinValue a b) c =
      some (.ok (.pair (.float .f32 (x0 * f)) (.float .f32 (x1 * f)))) := by
    simp only [V5.Step.idealPair, hxy, hf, bindRead, V5.Step.mulEReal_coe,
      erealValue_f32]
  unfold floatE
  rw [show idealVal mul2NI [joinValue a b, c] =
    V5.Step.idealPair mulEReal (joinValue a b) c from rfl, hp]
  rfl

theorem w0e_word {p q : Nat} (hpq : p ≠ q) {a b c : Value} {x0 x1 f : ℝ} (ha : Rd a x0)
    (hb : Rd b x1) (hc : pairRead c = some (.ok ((f : EReal), (f : EReal)))) :
    okVal (.bits 32 0) (bfE [(splitValue 64 (okVal (.bits 32 0)
        (fF mul2NL [.reg p, .reg q] [joinValue a b, c]))).2,
      (splitValue 64 (okVal (.bits 32 0) (fF mul2NL [.reg p, .reg q] [joinValue a b, c]))).1]) =
      Assumptions.bf16Pair (x0 * f) (x1 * f) := by
  have hq : lk [p, q] [joinValue a b, c] q = c := by
    have e : (q == p) = false := beq_false_of_ne (Ne.symm hpq)
    simp [lk, List.lookup, e]
  have hp : lk [p, q] [joinValue a b, c] p = joinValue a b := by simp [lk]
  have e : fF mul2NL [.reg p, .reg q] [joinValue a b, c] = floatE mul2NI [joinValue a b, c] := by
    simp only [fF, regsOf, regOf, List.flatMap_cons, List.flatMap_nil, List.cons_append,
      List.nil_append, List.append_nil, List.map_cons, List.map_nil, fOpnd, hp, hq, mul2NL]
  rw [e, epilogueProduct ha hb hc]
  simp only [okVal, splitValue]
  exact w0p_bf


theorem product_ne_factor (c : Fin 4) (j : Nat) :
    (outputChunk c.val).product j + 1 ≠ OutputChunk.factor := by
  fin_cases c <;> simp [outputChunk, OutputChunk.product, OutputChunk.factor]
  all_goals first | omega | split <;> omega

private theorem lookupPacked (c : OutputChunk) (V : Nat → Value) {j : Nat}
    (indices : List Nat) (hj : j ∈ indices) :
    lookupD (indices.map fun i => (c.packed i, c.value V i)) (c.packed j) = c.value V j := by
  induction indices with
  | nil => cases hj
  | cons i indices ih =>
    rcases List.mem_cons.mp hj with rfl | hj
    · simp [lookupD]
    · by_cases h : j = i
      · subst i
        simp [lookupD]
      · have hk : c.packed j ≠ c.packed i := by
          unfold OutputChunk.packed
          omega
        simpa only [List.map_cons, lookupD, List.lookup_cons, beq_false_of_ne hk,
          Bool.false_eq_true, ↓reduceIte] using ih hj

/-- Normalize the two accumulator values and narrow them into the selected staging word. -/
theorem outputChunk_word (c : Fin 4) (V : Nat → Value) (O : Nat → ℝ) {f : ℝ}
    (hO : ∀ i < 64, Rd (V ((outputChunk c.val).input + i)) (O i))
    (hc : pairRead (V OutputChunk.factor) = some (.ok ((f : EReal), (f : EReal)))) :
    ∀ j < 32, lookupD ((outputChunk c.val).facts 4 V) ((outputChunk c.val).packed j) =
      Assumptions.bf16Pair (O (2 * j) * f) (O (2 * j + 1) * f) := by
  intro j hj
  let layout := outputChunk c.val
  change lookupD ((List.range 32).map fun i => (layout.packed i, layout.value V i))
    (layout.packed j) = _
  rw [lookupPacked _ _ _ (List.mem_range.mpr hj)]
  exact w0e_word (product_ne_factor c j) (hO (2 * j) (by omega))
    (hO (2 * j + 1) (by omega)) hc

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

/-! # Conditions of the epilogue's output words

One output word of the epilogue (`pack`, `mul.f32x2`, `unpack`, `cvt.bf16x2`) is no fault when
the two loaded words read as numbers and the factor pair reads as `(f, f)` (`w0e_word`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Assumption PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

noncomputable section

/-- **The four items of an output word are no fault.** -/
theorem c_esword {p q : Nat} (hpq : p ≠ q) {a b c : Value} {x0 x1 f : ℝ} (ha : Rd a x0)
    (hb : Rd b x1) (hc : pairRead c = some (.ok ((f : EReal), (f : EReal)))) :
    (a.bytes = 4 ∧ b.bytes = 4) ∧
      (∃ v, fF mul2NL [.reg p, .reg q] [joinValue a b, c] = .ok v) ∧
      ((okVal (.bits 32 0) (fF mul2NL [.reg p, .reg q] [joinValue a b, c])).bytes = 8 ∧
        (splitValue 64 (okVal (.bits 32 0) (fF mul2NL [.reg p, .reg q] [joinValue a b, c]))).1.bytes
          = 4 ∧
        (splitValue 64 (okVal (.bits 32 0) (fF mul2NL [.reg p, .reg q] [joinValue a b, c]))).2.bytes
          = 4) ∧
      (∃ v, bfE [(splitValue 64 (okVal (.bits 32 0)
          (fF mul2NL [.reg p, .reg q] [joinValue a b, c]))).2,
        (splitValue 64 (okVal (.bits 32 0) (fF mul2NL [.reg p, .reg q] [joinValue a b, c]))).1] =
          .ok v) := by
  have e : fF mul2NL [.reg p, .reg q] [joinValue a b, c] = floatE mul2NI [joinValue a b, c] := by
    have hq : lk [p, q] [joinValue a b, c] q = c := by
      have e : (q == p) = false := beq_false_of_ne (Ne.symm hpq)
      simp [lk, List.lookup, e]
    have hp : lk [p, q] [joinValue a b, c] p = joinValue a b := by simp [lk]
    simp only [fF, regsOf, regOf, List.flatMap_cons, List.flatMap_nil, List.cons_append,
      List.nil_append, List.append_nil, List.map_cons, List.map_nil, fOpnd, hp, hq, mul2NL]
  have hm := epilogueProduct ha hb hc
  have hM : okVal (.bits 32 0) (fF mul2NL [.reg p, .reg q] [joinValue a b, c]) =
      .pair (.float .f32 (x0 * f)) (.float .f32 (x1 * f)) := by
    rw [e, hm]; rfl
  refine ⟨⟨ha.1.1, hb.1.1⟩, ⟨_, by rw [e, hm]⟩, ?_, ?_⟩
  · rw [hM]; exact upk_cond rfl rfl rfl
  · rw [hM]; exact bf_cond rfl rfl

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: consistent
public section

/-! # The data flag holds at every inner site of the loop

`OkInv d`: at an inner site (on the chain and past the `setmaxnreg`) the data flag `ok` is set,
so the data facts of the site (`dF`) are present. `okInv_next`: every followed data step keeps it
(from `OkSite.lean` for the chain's and the epilogue's sites; the softmax-ready arrival keeps the
flag); `okInv_init`: the initial state is at the `setmaxnreg`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

@[expose]
def OkInv (d : D) : Prop := innerSite d.c.site = true → d.ok = true

theorem okInv_next {d d' : D} {e : Event} (hd : OkInv d)
    (h : (sites P L g w).next d e = some (some d')) : OkInv d' := by
  obtain ⟨c', hc, rfl⟩ := next_ctl h
  by_cases hs : d.c.site = .arrS
  · intro hi
    rw [dataNext_c] at hi
    have hok : d.ok = true := hd (by simp [innerSite, onChain, hs, isStart])
    simp only [dataNext, hs, hok]
  · intro hi
    rw [dataNext_c] at hi
    rw [dataNext_eq hs]
    by_cases hch : onChain d.c.site = true
    · have hsu : succOk d.c c' = true := (okc_chain hch hs hc).resolve_right (by simpa using hi)
      have h1 : (isStart d.c.site || d.ok) = true := by
        by_cases hst : isStart d.c.site = true
        · simp [hst]
        · have : innerSite d.c.site = true := by simp_all [innerSite]
          simp [hd this]
      simp [h1, hsu]
    · rw [okc_off (by simpa using hch) hc] at hi; cases hi

theorem okInv_init : OkInv (sites P L g w).init := by
  intro h
  exact absurd h (by decide : ¬innerSite .smr = true)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

/-! # The strict steps of warpgroup 0's data machine at the data-only windows, by kind

`skW_<kind>`: the strict data step (`V5.SiteMachine.StepFor`) at a site whose window
to the next event writes data registers only (`Gen/SegS*.lean`). The local code from the event to
the successor's event is an exact segment from the control facts and the data facts to the
successor's, taken as a hypothesis of the kind and given per site by `segS_<pc>`. The state is on
the chain (`ok`), so its data facts are the site's.

* `skW_nx`: an event that continues at the next instruction (`bar.sync`, `tcgen05.wait::ld`);
* `skW_st`: a one-source store;
* `skW_ld1`: a one-register shared load that follows only bytes that rebuild. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- The facts of the data machine at a state on the chain. -/
theorem facts_ok {d : D} (hok : d.ok = true) :
    stateFacts P L g w d = Control.facts P L g w d.c ++ wF (scX L) d.c.site d.b := by
  simp [dF, hok]

/-- The successor after an event of a non-arrival site on the chain. -/
theorem next_on {d : D} {c' : Control.D} {b' : Blk} (hna : d.c.site ≠ .arrS) (hok : d.ok = true)
    (hso : succOk d.c c' = true) {e : Event} (hrec : record d.c e d.b = b') :
    dataNext L d c' e = ⟨c', b', d.hist, true⟩ := by
  rw [dataNext_eq hna, hrec, hso]
  simp [hok]

theorem facts_next {d : D} {c' : Control.D} {b' : Blk} :
    stateFacts P L g w ⟨c', b', d.hist, true⟩ =
      Control.facts P L g w c' ++ wF (scX L) c'.site b' :=
  facts_ok rfl

/-- The control facts of a state, from those of its registers but one and that register's. -/
theorem facts_of_erase {c : Control.D} {R : Nat → Option Value} {r : Nat}
    (hr : r ∈ Control.ctlLive c.site.pc) (hv : R r = some (Control.valueOf P L g w c r))
    (h : Holds R (factsFrom ((Control.ctlLive c.site.pc).erase r) (Control.valueOf P L g w c))) :
    Holds R (Control.facts P L g w c) := by
  unfold Control.facts
  refine holds_of_pointwise fun r' hr' => ?_
  by_cases he : r' = r
  · subst he; exact hv
  · exact holds_mem h (mem_factsFrom ((List.mem_erase_of_ne he).mpr hr'))

/-- As `facts_sub`, for the facts without one register. -/
theorem facts_sub_erase {c c' : Control.D} {r : Nat}
    (hv : Control.valueOf P L g w c' = Control.valueOf P L g w c)
    (hl : ∀ q ∈ (Control.ctlLive c'.site.pc).erase r, q ∈ Control.ctlLive c.site.pc) :
    ∀ R, Holds R (Control.facts P L g w c) →
      Holds R (factsFrom ((Control.ctlLive c'.site.pc).erase r) (Control.valueOf P L g w c')) := by
  intro R h
  unfold Control.facts at h
  rw [hv]
  exact holds_factsFrom_mono h hl

theorem facts_keys {c : Control.D} {pc : Nat} (h : c.site.pc = pc) :
    (Control.facts P L g w c).map Prod.fst = Control.ctlLive pc := by
  rw [← h]; exact factsFrom_keys

/-- The control facts of a state whose site changes are held by the facts of the state before,
when the registers live there are live before. -/
theorem facts_sub {c c' : Control.D}
    (hv : Control.valueOf P L g w c' = Control.valueOf P L g w c)
    (hl : ∀ r ∈ Control.ctlLive c'.site.pc, r ∈ Control.ctlLive c.site.pc) :
    ∀ R, Holds R (Control.facts P L g w c) → Holds R (Control.facts P L g w c') := by
  intro R h
  unfold Control.facts at h ⊢
  rw [hv]
  exact holds_factsFrom_mono h hl

/-- The successor of a state on the chain is landed on by the exact segment. -/
private theorem skW_path {d : D} {c' : Control.D} {b' : Blk} {pc pc' : Nat}
    (hp : d.c.site.pc = pc) (hp' : c'.site.pc = pc') (hok : d.ok = true)
    (hseg : ∃ n, Seg kernel Assumptions.all L g n (pc + 1)
      (Control.facts P L g w d.c ++ wF (scX L) d.c.site d.b) pc'
      (Control.facts P L g w c' ++ wF (scX L) c'.site b')) :
    ∃ n, Seg kernel Assumptions.all L g n (d.c.site.pc + 1) (stateFacts P L g w d)
      c'.site.pc (stateFacts P L g w ⟨c', b', d.hist, true⟩) := by
  rw [facts_ok hok, facts_next]
  show ∃ n, Seg _ _ _ _ _ (d.c.site.pc + 1) _ c'.site.pc _
  rw [hp, hp']
  exact hseg

theorem skW_next {d : D} {c' : Control.D} {b' : Blk} (hna : d.c.site ≠ .arrS) (hok : d.ok = true)
    (hsucc : ∀ e, Control.succ P L g w d.c e = some (some c')) (hso : succOk d.c c' = true)
    (hrec : ∀ e, record d.c e d.b = b') (e : Event) :
    (sites P L g w).next d e = some (some ⟨c', b', d.hist, true⟩) := by
  show (Control.succ P L g w d.c e).map _ = _
  rw [hsucc e]
  show some (some (dataNext L d c' e)) = _
  rw [next_on hna hok hso (hrec e)]

theorem el0_of_one {d : D} (hel1 : Control.elems d.c.site = 1)
    (hi : d.c.el < Control.elems d.c.site) : d.c.el = 0 := by
  omega

/-- **An event that continues at the next instruction.** -/
theorem skW_nx {d : D} {c' : Control.D} {ins0 : Instr} {b' : Blk} {pc pc' : Nat}
    (hp : d.c.site.pc = pc) (hp' : c'.site.pc = pc') (hna : d.c.site ≠ .arrS)
    (hc : kernel.code[d.c.site.pc]? = some ins0)
    (hadv : ∀ {t e u}, Fires d.c.site.pc (eventTmpl Assumptions.all L g t ins0.op) e (some u) →
      u = PTX.next t)
    (hel1 : Control.elems d.c.site = 1) (hok : d.ok = true)
    (hsucc : ∀ e, Control.succ P L g w d.c e = some (some c'))
    (hso : succOk d.c c' = true) (hrec : ∀ e, record d.c e d.b = b')
    (he1 : d.c.el = 0 → c'.el = 0)
    (hel : d.c.el = 0 → c'.el < Control.elems c'.site)
    (hseg : ∃ n, Seg kernel Assumptions.all L g n (pc + 1)
      (Control.facts P L g w d.c ++ wF (scX L) d.c.site d.b) pc'
      (Control.facts P L g w c' ++ wF (scX L) c'.site b')) (e : Event) :
    (sites P L g w).StepFor d e := by
  refine fun {t u} ins hat hi hc' hf => ?_
  have he0 := el0_of_one hel1 hi
  let dst : D := ⟨c', b', d.hist, true⟩
  have h := skW_path (g := g) (w := w) hp hp' hok hseg
  refine advanceStrictFor (C := sites P L g w) (d := d) (dn := dst)
    hc hadv (skW_next hna hok hsucc hso hrec e) ?_ ?_ (hel he0) h ins hat hi hc' hf
  · intro v hv
    exact ⟨hv.1, hv.2.1.trans he0, hv.2.2.1.trans (by simp [Control.D.acc, he0]), hv.2.2.2⟩
  · intro v hv
    exact ⟨hv.1, hv.2.1.trans (he1 he0).symm,
      hv.2.2.1.trans (by simp [dst, Control.D.acc, he1 he0]), hv.2.2.2⟩

/-- **A one-source store.** -/
theorem skW_st {d : D} {c' : Control.D} {a : MemAccess} {b' : Blk} {pc pc' : Nat}
    (hp : d.c.site.pc = pc) (hp' : c'.site.pc = pc') (hna : d.c.site ≠ .arrS)
    (hc : kernel.code[d.c.site.pc]? = some ⟨none, .mem a⟩) (hk : a.kind = .store)
    (hsr : a.srcs.length = 1)
    (hel1 : Control.elems d.c.site = 1) (hok : d.ok = true)
    (hsucc : ∀ e, Control.succ P L g w d.c e = some (some c'))
    (hso : succOk d.c c' = true) (hrec : ∀ e, record d.c e d.b = b')
    (he1 : d.c.el = 0 → c'.el = 0)
    (hel : d.c.el = 0 → c'.el < Control.elems c'.site)
    (hseg : ∃ n, Seg kernel Assumptions.all L g n (pc + 1)
      (Control.facts P L g w d.c ++ wF (scX L) d.c.site d.b) pc'
      (Control.facts P L g w c' ++ wF (scX L) c'.site b')) (e : Event) :
    (sites P L g w).StepFor d e := by
  refine fun {t u} ins hat hi hc' hf => ?_
  have he0 := el0_of_one hel1 hi
  let dst : D := ⟨c', b', d.hist, true⟩
  have h := skW_path (g := g) (w := w) hp hp' hok hseg
  refine finishStoreFor (C := sites P L g w) (d := d) (dn := dst)
    hc hk (skW_next hna hok hsucc hso hrec e) ?_ ?_ (hel he0) h ins hat hi hc' hf
  · intro v hv
    refine ⟨hv.1, ?_, hv.2.2.1.trans (by simp [Control.D.acc, he0]), hv.2.2.2⟩
    rw [hv.2.1, hsr]
    omega
  · intro v hv
    exact ⟨hv.1, hv.2.1.trans (he1 he0).symm,
      hv.2.2.1.trans (by simp [dst, Control.D.acc, he1 he0]), hv.2.2.2⟩

/-- No fact of the state is on the register `r`. -/
theorem facts_fresh {d : D} {r pc : Nat} (hp : d.c.site.pc = pc) (hr : r ∉ Control.ctlLive pc)
    (hw : ∀ q ∈ wF (scX L) d.c.site d.b, q.1 ≠ r) :
    ∀ q ∈ Control.facts P L g w d.c ++ wF (scX L) d.c.site d.b, q.1 ≠ r := by
  intro q hq hq1
  rcases List.mem_append.mp hq with h | h
  · have h2 : q.1 ∈ (Control.facts P L g w d.c).map Prod.fst := List.mem_map_of_mem h
    rw [facts_keys hp, hq1] at h2
    exact hr h2
  · exact hw q h hq1

/-- **A one-register load** that follows only bytes that rebuild to a value satisfying `Cd`
(the window's condition); the register is fresh. -/
theorem skW_ld1 {d : D} {c' : Control.D} {a : MemAccess} {r pc pc' : Nat} {mk : Value → Blk}
    {e : Event} {Cd : Value → Prop}
    (hOk : ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v ∧ Cd v)
    (hp : d.c.site.pc = pc) (hp' : c'.site.pc = pc') (hna : d.c.site ≠ .arrS)
    (hc : kernel.code[d.c.site.pc]? = some ⟨none, .mem a⟩) (hk : a.kind = .load)
    (hnc0 : a.nc = false) (hx : a.ext = .same) (hr : a.regs = [r])
    (hel1 : Control.elems d.c.site = 1) (hok : d.ok = true)
    (hsucc : ∀ x bs, Control.succ P L g w d.c ⟨d.c.site.pc, .rd x bs⟩ = some (some c'))
    (hso : succOk d.c c' = true)
    (hrec : ∀ x bs v, rebuild 3 bs = .ok v → record d.c ⟨d.c.site.pc, .rd x bs⟩ d.b = mk v)
    (he1 : d.c.el = 0 → c'.el = 0) (hel : d.c.el = 0 → c'.el < Control.elems c'.site)
    (hoff : ∀ q ∈ Control.facts P L g w d.c ++ wF (scX L) d.c.site d.b, q.1 ≠ r)
    (hseg : ∀ v, Cd v → ∃ n, Seg kernel Assumptions.all L g n (pc + 1)
      ((Control.facts P L g w d.c ++ wF (scX L) d.c.site d.b) ++ [(r, v)]) pc'
      (Control.facts P L g w c' ++ wF (scX L) c'.site (mk v))) :
    (sites P L g w).StepFor d e := by
  intro t u ins hat hi hcode hf
  obtain rfl := Option.some.inj (hcode.symm.trans hc)
  obtain ⟨x, bs, rfl, rfl⟩ := readFiring hk hnc0 hf hx
  obtain ⟨v, hv, hvalid⟩ := hOk x bs rfl
  have he0 := el0_of_one hel1 hi
  have hs : t.sub = 0 := hat.2.1.trans he0
  have ha : t.acc = [] := by rw [hat.2.2.1]; simp [Control.D.acc, he0]
  have ht : At t pc (Control.facts P L g w d.c ++ wF (scX L) d.c.site d.b) :=
    ⟨hat.1.trans hp, hs, ha, hat.2.2.2.1, facts_ok hok ▸ hat.2.2.2.2⟩
  have hu : afterLoad t a.regs bs = PTX.next (setReg t r v) := by
    rw [hr, V5.Core.afterLoad_ok hs ha hv]
    cases t
    simp [PTX.next, setReg, hs, ha]
  rw [hu]
  have hstart := ht.set (v := v) hoff
  obtain ⟨n, hrun⟩ := hseg v hvalid
  obtain ⟨t', hr', hAt⟩ := hrun _ (hstart.mono
    ((holds_append _ _ _).mpr ⟨hstart.2.2.2.2.2, ⟨hstart.2.2.2.2.1, trivial⟩⟩))
  refine .inl (.inr ⟨⟨c', mk v, d.hist, true⟩, t', ?_, V5.Core.run_rtg hr', ?_, hel he0⟩)
  · change (Control.succ P L g w d.c ⟨d.c.site.pc, .rd x bs⟩).map _ = _
    rw [hsucc x bs]
    change some (some (dataNext L d c' ⟨d.c.site.pc, .rd x bs⟩)) = _
    rw [next_on hna hok hso (hrec x bs v hv)]
  · refine ⟨hAt.1.trans hp'.symm, hAt.2.1.trans (he1 he0).symm, ?_,
      hAt.2.2.2.1, hAt.2.2.2.2⟩
    rw [hAt.2.2.1]
    simp [Control.D.acc, he1 he0]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

/-! # The strict window after the row-sum read (pcs 1158 to the LSE store or the poll)

The final sum (pc 1158, a value run), the row guard (pcs 1159-1161, exact control), and then either
the logarithm's run (pcs 1162-1166) and the control stretch to the LSE store (pc 1178), or the
control stretch over them to the poll (pc 1184). The data facts are framed over the control
stretches and the control facts over the runs. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64} {m : Mem0}

theorem holds_swap {R : Nat → Option Value} {A B : List (Nat × Value)} (h : Holds R (A ++ B)) :
    Holds R (B ++ A) := by
  rw [holds_append] at h ⊢
  exact ⟨h.2, h.1⟩

/-- The final sum's run (pc 1158), framed over control facts `Hc`. -/
theorem eldRun3 (L : Launch) (g : Nat) (V : Nat → Value) (pe : Value) (Hc : List (Nat × Value))
    (hk : Hc.map Prod.fst = Control.ctlLive 1159) (c3 : Gen.e3_cond (f_ex1 V pe)) :
    ∃ n, Seg kernel Assumptions.all L g n 1158 (Gen.e3_facts0 (f_ex1 V pe) ++
      ([(481, f_ex1 V pe 481), (2880, f_ex1 V pe 2880)] ++ Hc)) 1159 (f_ew V pe ++ Hc) :=
  ⟨_, ((frameLocalSegment (H := [(481, f_ex1 V pe 481), (2880, f_ex1 V pe 2880)] ++ Hc) rulesFrame
    (Gen.e3_run L g (f_ex1 V pe)) rfl (by kernel_rfl)
    (by rw [List.map_append, hk]; kernel_rfl) fun _ _ => w0SegFree _).seg c3).weaken_end
    fun _ h => by simpa only [f_ew, List.append_assoc] using h⟩

/-- The logarithm's run (pcs 1162-1166), framed over control facts `Hc`. -/
theorem eldRun4 (L : Launch) (g : Nat) (V : Nat → Value) (pe : Value) (Hc : List (Nat × Value))
    (hk : Hc.map Prod.fst = Control.ctlLive 1167) (c4 : Gen.e4_cond (lookupD (f_ew V pe))) :
    ∃ n, Seg kernel Assumptions.all L g n 1162 (f_ew V pe ++ Hc) 1167 (f_lse V pe ++ Hc) :=
  ⟨_, ((frameLocalSegment (H := f_ew V pe ++ Hc) rulesFrame (Gen.e4_run L g (lookupD (f_ew V pe)))
    rfl (by kernel_rfl) (by rw [List.map_append, hk]; kernel_rfl)
    fun _ _ => w0SegFree _).seg c4).weaken_start (fun _ h => (holds_append _ _ _).mpr
      ⟨holds_lookupD (live := [481, 482]) ((holds_append _ _ _).mp h).1 (by kernel_rfl), h⟩)
    |>.weaken_end fun _ h => by simpa only [f_lse, List.append_assoc] using h⟩

/-- The start of the window: the facts of the final sum's run and the control facts at pc 1159. -/
theorem eld_start (d : Control.D) (hs : d.site = .eld) (V : Nat → Value) (pe : Value) :
    ∀ R, Holds R ((Control.facts P L g w d ++ f_exit V) ++ [(1728, pe)]) →
      Holds R (Gen.e3_facts0 (f_ex1 V pe) ++ ([(481, f_ex1 V pe 481), (2880, f_ex1 V pe 2880)] ++
        factsFrom (Control.ctlLive 1159) (Control.valueOf P L g w d))) := by
  intro R h
  obtain ⟨⟨hC, hD⟩, hP⟩ := (holds_append _ _ _).mp h |>.imp_left (holds_append _ _ _).mp
  have hD' : Holds R (f_exit V ++ [(1728, pe)]) := (holds_append _ _ _).mpr ⟨hD, hP⟩
  refine (holds_append _ _ _).mpr ⟨holds_lookupD (live := [1727, 1728]) hD' (by kernel_rfl),
    (holds_append _ _ _).mpr ⟨holds_lookupD (live := [481, 2880]) hD' (by kernel_rfl), ?_⟩⟩
  have hpc : d.site.pc = 1157 := by rw [hs]; rfl
  unfold Control.facts at hC
  rw [hpc] at hC
  exact holds_factsFrom_mono hC (by decide +kernel)

/-- **The window of the row-sum read, the head inside the heads**: to the LSE store. -/
theorem eldWinF (hp : Pre P L m) (d : Control.D) (hs : d.site = .eld) (V : Nat → Value)
    (pe : Value) (hb : scmp .ge .s (Control.r5W L g) (pw 64) = false)
    (c3 : Gen.e3_cond (f_ex1 V pe))
    (c4 : Gen.e4_cond (lookupD (f_ew V pe))) :
    ∃ n, Seg kernel Assumptions.all L g n 1158
      ((Control.facts P L g w d ++ f_exit V) ++ [(1728, pe)]) 1178
      (factsFrom (Control.ctlLive 1178) (Control.valueOf P L g w d) ++ f_lse V pe) := by
  obtain ⟨n1, h1⟩ := eldRun3 L g V pe (factsFrom (Control.ctlLive 1159)
    (Control.valueOf P L g w d)) factsFrom_keys c3
  obtain ⟨n2, h2⟩ := Control.eldSegSF (w := w) hp d hb
  obtain ⟨n3, h3⟩ := eldRun4 L g V pe (factsFrom (Control.ctlLive 1167)
    (Control.valueOf P L g w d)) factsFrom_keys c4
  obtain ⟨n4, h4⟩ := Control.lseSegS (w := w) hp d
  have h2' := Control.frameControl (H := f_ew V pe) (S :=
    [1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172,
      1173, 1174, 1175, 1176, 1177, 1179, 1180, 1181, 1182, 1183])
    (by kernel_rfl) (by kernel_rfl) h2
  have h4' := Control.frameControl (H := f_lse V pe) (S :=
    [1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177])
    (by kernel_rfl) (by kernel_rfl) h4
  refine ⟨n1 + (n2 + (n3 + n4)), ((h1.weaken_start (eld_start d hs V pe)).comp
    ((h2'.weaken_start fun _ h => holds_swap h).comp
    ((h3.weaken_start fun R h => ?_).comp (h4'.weaken_start fun _ h => holds_swap h))))⟩
  obtain ⟨hc, hd⟩ := (holds_append _ _ _).mp h
  exact (holds_append _ _ _).mpr ⟨hd, holds_factsFrom_mono hc (by decide +kernel)⟩

/-- **The window of the row-sum read, the head beyond the heads**: to the poll. -/
theorem eldWinT (hp : Pre P L m) (d : Control.D) (hs : d.site = .eld) (V : Nat → Value)
    (pe : Value) (hb : scmp .ge .s (Control.r5W L g) (pw 64) = true)
    (c3 : Gen.e3_cond (f_ex1 V pe)) :
    ∃ n, Seg kernel Assumptions.all L g n 1158
      ((Control.facts P L g w d ++ f_exit V) ++ [(1728, pe)]) 1184
      (factsFrom (Control.ctlLive 1184) (Control.valueOf P L g w d) ++ f_ew V pe) := by
  obtain ⟨n1, h1⟩ := eldRun3 L g V pe (factsFrom (Control.ctlLive 1159)
    (Control.valueOf P L g w d)) factsFrom_keys c3
  obtain ⟨n2, h2⟩ := Control.eldSegST (w := w) hp d hb
  obtain ⟨n4, h4⟩ := Control.wsvSegS (L := L) (g := g) (w := w) (P := P) d
  have h2' := Control.frameControl (H := f_ew V pe) (S :=
    [1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172,
      1173, 1174, 1175, 1176, 1177, 1179, 1180, 1181, 1182, 1183])
    (by kernel_rfl) (by kernel_rfl) h2
  have h4' := Control.frameControl (H := f_ew V pe) (S := [1179, 1180, 1181, 1182, 1183])
    (by kernel_rfl) (by kernel_rfl) h4
  exact ⟨n1 + (n2 + n4), (h1.weaken_start (eld_start d hs V pe)).comp
    ((h2'.weaken_start fun _ h => holds_swap h).comp h4')⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

/-! # The strict step of the row-sum read (pc 1157)

The peer's row-sum word `v` is the event's; the window after it (`eldWinF`, `eldWinT`) runs under
the conditions of the final sum and, inside the heads, of the logarithm. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64} {m : Mem0}

/-- The condition of the window after the row-sum read of the word `v`. -/
@[expose]
def eldCond (b : Blk) (v : Value) : Prop :=
  Gen.e3_cond (f_ex1 (lookupD (f_car (scX L) b.m b.l b.mx b.sk)) v) ∧
    (scmp .ge .s (Control.r5W L g) (pw 64) = false →
      Gen.e4_cond (lookupD (f_ew (lookupD (f_car (scX L) b.m b.l b.mx b.sk)) v)))

/-- **The strict step at pc 1157**. -/
theorem sk_1157 (hp : Pre P L m) (d : D) (hs : d.c.site = .eld) (hok : d.ok = true) (e : Event)
    (hcd : ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v ∧ eldCond (L := L) (g := g)
      d.b v) : (sites P L g w).StepFor d e := by
  refine skW_ld1 (pc := 1157) (pc' := (Control.afterEld L g d.c).site.pc) (r := 1728)
    (mk := fun v => { d.b with pe := v }) (Cd := eldCond (L := L) (g := g) d.b) hcd
    (by rw [hs]; rfl) rfl (c' := Control.afterEld L g d.c) (by rw [hs]; decide)
    (by rw [hs]; exact Shard2.code_load_14) rfl rfl rfl rfl (by rw [hs]; decide) hok
    (fun x bs => by simp [Control.succ, hs, Control.dataRd])
    (by unfold Control.afterEld; split <;> simp [succOk, hs])
    (fun x bs v hv => by simp [record, hs, loadVal_ok hv])
    (fun h => by unfold Control.afterEld; split <;> exact h)
    (fun h => by unfold Control.afterEld; split <;> simp [Control.elems, h])
    (facts_fresh (by rw [hs]) (by decide +kernel) (fun q hq h => by
      rw [hs] at hq
      exact hoff_of (F := wF (scX L) .eld d.b) (ds := [1728]) (by kernel_rfl) q hq
        (by simp [h]))) ?_
  intro v c
  have e1 : wF (scX L) d.c.site d.b =
      f_exit (lookupD (f_car (scX L) d.b.m d.b.l d.b.mx d.b.sk)) := by
    rw [hs]; rfl
  rw [e1]
  cases hb : scmp .ge .s (Control.r5W L g) (pw 64)
  · have h := eldWinF (w := w) hp d.c hs _ v hb c.1 (c.2 hb)
    simp only [Control.afterEld, hb, Bool.false_eq_true, ↓reduceIte]
    exact h
  · have h := eldWinT (w := w) hp d.c hs _ v hb c.1
    simp only [Control.afterEld, hb, ↓reduceIte]
    exact h

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

/-! # Conditions of the epilogue's small runs

The conditions of the runs `e1`, `e3`, `e5`, `e7` (statistics, sums, the factor pair), the
rescale factor `alpha` and the sink word `sk`: no item's outcome is a fault when the words they
read are numbers (`Rd`), the integer words have their widths, and the sum is a real. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Assumption PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

noncomputable section

set_option linter.unusedSimpArgs false

/-- A move of an immediate to a 32-bit register is no fault. -/
theorem c_movImm {op : Op} {d k : Nat}
    (hop : op = .move ⟨.scalar, .int .b 32, [some d], [.imm k]⟩) :
    ∃ v, coreF op [] [] = .ok v := by
  subst hop
  exact ⟨Value.bits 32 (truncBits 32 (BitVec.ofNat 64 k)), by
    simp [coreF, coreW, oVal, oBits, DType.width, Value.bytes]; rfl⟩

theorem e1_cvt {y : Nat} {x : Value} (hx : x = .bits 16 (BitVec.ofNat 64 y)) :
    coreF e1_op1148 [452] [x] = .ok (.bits 32 (BitVec.ofNat 64 (y % 65536 % 4294967296))) := by
  subst hx
  simp [e1_op1148, coreF, coreW, lk, cvtW, oVal, oBits, truncBits, DType.width, pure,
    Except.pure, bind, Except.bind]

theorem c_selpF {W : Nat → Value} {p k r : Nat} (hv : (W r).bytes = 4) :
    (if predOf (W p) then opndVal W (.f32imm k) else opndVal W (.reg r)).bytes = 4 := by
  split <;> simp [opndVal, hv, Value.bytes]

theorem e1_cond_of_reads (V : Nat → Value) {r : EReal} {y : Nat}
    (h452 : V 452 = .bits 16 (BitVec.ofNat 64 y)) (hr : Rd (V 2885) r)
    (hm : (V 2950).bytes = 4) (hl : (V 2955).bytes = 4) :
    windowCond (lookupD (e1_facts0 V)) e1_items0 := by
  have ec := e1_cvt h452
  simp only [e1_items0, windowCond]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨_, setpE_reads (.inl rfl) (rd_read hr) readEReal_negInf⟩
  · exact ⟨_, ec⟩
  · show ∃ v, coreF e1_op1149 [1724] [okVal (.bits 32 0) (coreF e1_op1148 [452] [V 452])] = .ok v
    rw [ec]
    simp only [w0m_okVal]
    exact ⟨_, w0m_and_imm (k := 255) (kn := 255) rfl (by simp) (by omega) (by norm_num)⟩
  · exact c_selpF hl
  · exact c_selpF hm
  · exact c_movImm rfl
  · exact c_movImm rfl

theorem e3_cond_of_reads (V : Nat → Value) {a p : ℝ} (ha : Rd (V 1727) a) (hp : Rd (V 1728) p) :
    windowCond (lookupD (e3_facts0 V)) e3_items0 :=
  ⟨⟨_, addE_reads (rd_read ha) (rd_read hp) (V5.Step.addEReal_coe a p)⟩, trivial⟩

theorem e5_cond_of_reads (V : Nat → Value) {s : ℝ} (hs : Rd (V 482) s) :
    windowCond (lookupD (e5_facts0 V)) e5_items0 :=
  ⟨⟨_, setpE_reads (.inl rfl) (rd_read hs) (V5.Step.readEReal_of_valFloat valFloat_zeroWord)⟩,
    c_movImm rfl, trivial⟩

theorem e7_cond_of_reads (V : Nat → Value) (hf : (V 2956).bytes = 4) :
    windowCond (lookupD (e7_facts0 V)) e7_items0 :=
  ⟨And.intro hf hf, c_movImm rfl, trivial⟩

theorem alpha_cond_of_reads (V : Nat → Value) {A : Value} {s : ℝ} (hA : OkF A s)
    (hf : (∃ y, A = .bits 32 y) ∨ ∃ r, A = .float .f32 r)
    (hV : V 3565 = joinValue A (.bits 32 0)) : alpha_cond V := by
  have hz : Clean (.bits 32 0) := ⟨rfl, fun _ _ _ h => (by cases h), fun _ _ h => by
    simp only [Value.bits.injEq] at h; obtain ⟨-, rfl⟩ := h; simp⟩
  have hj := split_join_clean hA.1 hz
  have hb8 : (joinValue A (.bits 32 0)).bytes = 8 := by
    rcases hf with ⟨y, rfl⟩ | ⟨r, rfl⟩
    · simp [joinValue, Value.bytes]
    · simp [joinValue, Value.bytes]; rfl
  have hA4 := hA.1.1
  have hl : lk [3565] [V 3565] 3565 = joinValue A (.bits 32 0) := by
    rw [hV]; simp [lk]
  have e : sinkW 64 true 3565 (lk [3565] [V 3565]) = .ok A := by
    simp only [hl, sinkW, hb8, hj, hA4]
    simp [Value.bytes]
  have e' : alpha_v713 V = A := by
    unfold alpha_v713
    simp only [e]; rfl
  show windowCond (lookupD (alpha_facts0 V)) alpha_items0
  simp only [alpha_items0, windowCond]
  exact ⟨⟨A, e⟩,
    by show (alpha_v713 V).bytes = 4 ∧ (alpha_v713 V).bytes = 4; rw [e']; exact ⟨hA4, hA4⟩,
    c_movImm rfl, trivial⟩

theorem f32Value_log2e : f32Value 1069066811 = some (12102203 / 8388608) := by
  simp [f32Value, FloatFmt.decode, FloatFmt.layout, Layout.decode, Layout.fieldVal,
    Layout.magnitude, Layout.bias, Layout.width, FVal.num]
  norm_num

theorem valFloat_log2e :
    valFloat .f32 (.bits 32 (BitVec.ofNat 64 1069066811)) = .ok (12102203 / 8388608) := by
  have := V5.Core.valFloat_b32 f32Value_log2e (by norm_num)
  simpa [b32] using this

/-- The sink word's scaling is no fault when the loaded word reads as a number. -/
theorem sinkCondition_of_reads {v : Value} {x : EReal} (hx : Rd v x) : sinkCondition v := by
  obtain ⟨hz, -⟩ := w0r_mulpos (M := x) (rd_lane hx) (sc := 12102203 / 8388608) (by norm_num)
  exact sinkCondition_of_product (rd_read hx) (V5.Step.readEReal_of_valFloat valFloat_log2e) hz

theorem e6_cond_of_reads (W : Nat → Value) {s m : ℝ} {sk : EReal} (hs : Rd (W 482) s)
    (hm : Rd (W 481) m) (hk : Rd (W 2880) sk) (hs0 : 0 ≤ s) (hne : s ≠ 0) :
    windowCond (lookupD (e6_facts0 W)) e6_items0 := by
  have hv := w0e_e6_ex2 W hm hk
  have hsub : ∃ v, subE true (W 2880) (W 481) = .ok v := by
    rcases rd_lane hk with ⟨k, rfl⟩ | rfl
    · exact ⟨_, subE_reads (z := ((k + -m : ℝ) : EReal)) (rd_read hk) (rd_read hm)
        (by rw [← EReal.coe_neg]; exact V5.Step.addEReal_coe k (-m))⟩
    · exact ⟨_, subE_reads (z := ⊥) (rd_read hk) (rd_read hm) (by simp [addEReal])⟩
  have hex : ∃ v, ex2E true (e6_v1192 W) = .ok v := by
    unfold e6_v1192
    rcases rd_lane hk with ⟨k, rfl⟩ | rfl
    · rw [subE_reads (z := ((k + -m : ℝ) : EReal)) (rd_read hk) (rd_read hm)
        (by rw [← EReal.coe_neg]; exact V5.Step.addEReal_coe k (-m))]
      simp only [okVal, erealValue_f32]
      exact ⟨_, ex2E_real (readEReal_float _)⟩
    · rw [subE_reads (z := ⊥) (rd_read hk) (rd_read hm) (by simp [addEReal])]
      simp only [okVal, erealValue_bot]
      exact ⟨_, ex2E_negInf true⟩
  have h2 : e6_v1194 W = .float .f32 (s + w0Sk2 sk m) := by
    unfold e6_v1194
    rw [hv, addE_reads (rd_read hs) (readEReal_float _) (V5.Step.addEReal_coe s _),
      erealValue_f32]
    rfl
  have hadd : ∃ v, floatE (addI true) [W 482, e6_v1193 W] = .ok v := by
    rw [hv]; exact ⟨_, addE_reads (rd_read hs) (readEReal_float _) (V5.Step.addEReal_coe s _)⟩
  have hpos : s + w0Sk2 sk m ≠ 0 := by
    have : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hne)
    have : 0 ≤ w0Sk2 sk m := by unfold w0Sk2; split_ifs <;> positivity
    positivity
  have e1 : fF (approxE (divI true)) [.reg 1744, .reg 1743] [e6_v1195 W, e6_v1194 W] =
      approxE (divI true) [e6_v1195 W, e6_v1194 W] := by
    simp [fF, fOpnd, lk, regsOf, regOf, List.lookup]
  have hd : approxE (divI true) [e6_v1195 W, e6_v1194 W] =
      .ok (.float .f32 (1 / (s + w0Sk2 sk m))) :=
    approxE_div_fin valFloat_oneWord (by rw [h2]; simp [valFloat, pure, Except.pure]) hpos
  simp only [e6_items0, windowCond]
  exact ⟨hsub, hex, hadd, trivial, ⟨_, e1.trans hd⟩, trivial⟩

theorem erealValue_ne_sentinel (x : EReal) : erealValue .f32 x ≠ .bits 32 0 := by
  unfold erealValue
  split_ifs <;> first | decide | simp

theorem e4_cond_of_reads (W : Nat → Value) {s : ℝ} {M : EReal} (hs : W 482 = .float .f32 s)
    (hM : Rd (W 481) M) (h0 : 0 ≤ s) : windowCond (lookupD (e4_facts0 W)) e4_items0 := by
  rcases h0.lt_or_eq with hp | hz
  · have h1 : e4_v1162 W = .float .f32 (Real.log s / Real.log 2) := by
      unfold e4_v1162
      simp [lg2E, hs, valFloat, pure, Except.pure, Except.toOption, hp, okVal]
    have h2 := w0e_v1163 W hs hp
    have h3 := w0e_v1164 W hs hM hp
    have hpos : (0 : ℝ) < lseLog2Factor := by unfold lseLog2Factor; norm_num
    have hl : ScoreLane (M * (lseLog2Factor : EReal) +
        ((Real.log s / Real.log 2 * lseLog2Factor : ℝ) : EReal)) := by
      rcases rd_lane hM with ⟨m, rfl⟩ | rfl
      · exact .inl ⟨m * lseLog2Factor + Real.log s / Real.log 2 * lseLog2Factor, by push_cast; rfl⟩
      · exact .inr (by rw [EReal.bot_mul_of_pos (by exact_mod_cast hpos), EReal.bot_add])
    have hR : Rd (e4_v1164 W) (M * (lseLog2Factor : EReal) +
        ((Real.log s / Real.log 2 * lseLog2Factor : ℝ) : EReal)) := by
      rw [h3]; exact rd_erealValue hl
    simp only [e4_items0, windowCond]
    exact ⟨cond_of_okVal h1 (by simp), cond_of_okVal h2 (by simp),
      cond_of_okVal h3 (erealValue_ne_sentinel _),
      ⟨_, setpE_reads (.inl rfl) (rd_read hR) readEReal_negInf⟩,
      c_selpF (r := 1732) hR.1.1, trivial⟩
  · subst hz
    have h1 := w0e_zero_v1162 W hs
    have h2 := w0e_zero_v1163 W hs
    have h4 := w0e_zero_v1164 W hs hM
    have hR4 : readEReal .f32 (e4_v1164 W) = some (.ok ⊥) := by rw [h4]; exact readEReal_negInf
    simp only [e4_items0, windowCond]
    exact ⟨cond_of_okVal h1 (by decide), cond_of_okVal h2 (by decide),
      cond_of_okVal h4 (by decide),
      ⟨_, setpE_reads (.inl rfl) hR4 readEReal_negInf⟩,
      c_selpF (r := 1732) (show (e4_v1164 W).bytes = 4 by rw [h4]; rfl), trivial⟩


end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof

noncomputable section

/-- The condition of output chunk `c`'s run. -/
@[expose]
def EsCond (c : Fin 4) (V : Nat → Value) : Prop :=
  match c with
  | 0 => es0_cond V
  | 1 => es1_cond V
  | 2 => es2_cond V
  | 3 => es3_cond V

/-- Each output chunk scales and packs its accumulator words before the staging stores. -/
theorem epiChunkWindow (c : Fin 4) (L : Launch) (g : Nat) (V : Nat → Value) (pe : Value)
    (o : List Value) (Hc Hc' : List (Nat × Value))
    (hk : Hc'.map Prod.fst = Control.ctlLive (Site.ost2 c 0).pc)
    (hsub : ∀ R, Holds R Hc → Holds R Hc')
    (hc : EsCond c (lookupD (f_ow c.val V pe o))) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.oldw c).pc + 1)
      (Hc ++ f_ow c.val V pe o) (Site.ost2 c 0).pc (Hc' ++ f_os c.val V pe o) := by
  let F := f_ow c.val V pe o
  let inputs := eRegs c.val ++ [3577]
  let start := (Site.oldw c).pc + 1
  let stop := (Site.ost2 c 0).pc
  let path := (kernel.code.drop start).take 128
  have hrun : SegD kernel Assumptions.all L g 128 start (factsFrom inputs (lookupD F)) stop
      (es_out c.val (lookupD F)) (EsCond c (lookupD F)) := by
    fin_cases c
    · exact es0_run L g (lookupD F)
    · exact es1_run L g (lookupD F)
    · exact es2_run L g (lookupD F)
    · exact es3_run L g (lookupD F)
  have hlen : path.length = 128 := by fin_cases c <;> kernel_rfl
  have hfactor : checkLinearFrame path ((f_fac V pe).map Prod.fst) = true := by
    fin_cases c <;> kernel_rfl
  have hctl : checkLinearFrame path (Hc'.map Prod.fst) = true := by
    rw [hk]
    fin_cases c <;> kernel_rfl
  have hread : inputs.all (fun r => (F.map Prod.fst).contains r) = true := by
    fin_cases c <;> kernel_rfl
  have hfree : ∀ i < 128, V5.Core.SegFreePc Assumptions.all (start + i) :=
    fun _ _ => noSegments.segFreePc
  refine windowS_close
    (frameLocalSegment (H := Hc') rulesFrame
      (frameLocalSegment (H := f_fac V pe) rulesFrame hrun rfl hlen hfactor hfree)
      rfl hlen hctl hfree)
    hc ?_ hsub (fun _ h => h)
  intro R h
  have hF := windowS_snd h
  exact (holds_append _ _ _).mpr ⟨holds_lookupD hF hread, ((holds_append _ _ _).mp hF).1⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

/-! # The predicate the vote takes

At the vote (pc 578) the register of the predicate (`%p109`) holds `w0VoteArg`: the words of the
block's loads, as `w0_block_mst` and the peer's word give the maxima, and the carried maximum. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Assumption PTX.Kernels.FlashMlaSparseDecodeH64.Proof
  PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

noncomputable section

/-- The register of the predicate, from the readings of the three words it uses. -/
theorem w0_vote_of_reads (V : Nat → Value) {loc pm : EReal} {mR : ℝ} (h1 : Rd (V 1109) loc)
    (h2 : Rd (V 1110) pm) (h3 : Rd (V 2950) (mR : EReal)) :
    lookupD (mld_facts1 V) 109 =
      .pred (erealCompare .gt (max loc pm + -(mR : EReal)) ((6 : ℝ) : EReal)) := by
  have h479 : Rd (mld_v573 V) (max loc pm) := w0r_max (by decide) h1 h2
  have hl : ScoreLane (max loc pm) := rd_lane h479
  have hz : addEReal (max loc pm) (-(mR : EReal)) = some (max loc pm + -(mR : EReal)) := by
    have hn : ¬ ((max loc pm = ⊤ ∧ -(mR : EReal) = ⊥) ∨ (max loc pm = ⊥ ∧ -(mR : EReal) = ⊤)) := by
      rintro (⟨-, h⟩ | ⟨-, h⟩) <;> exact absurd h (by simp)
    simp only [addEReal, hn, ↓reduceIte]
  have hne : max loc pm + -(mR : EReal) ≠ ⊤ := by
    rcases hl with ⟨r, hr⟩ | hr <;> rw [hr] <;> simp [← EReal.coe_neg, ← EReal.coe_add]
  have hsub : subE true (mld_v573 V) (V 2950) =
      .ok (erealValue .f32 (max loc pm + -(mR : EReal))) :=
    subE_reads (rd_read h479) (rd_read h3) hz
  have hset := setpE_reads (c := .ord .gt) (fz := true) (Or.inl rfl)
    (x := max loc pm + -(mR : EReal)) (y := ((6 : ℝ) : EReal))
    (va := erealValue .f32 (max loc pm + -(mR : EReal)))
    (vb := .bits 32 (BitVec.ofNat 64 1086324736)) (readEReal_erealValue hne)
    (V5.Step.readEReal_of_valFloat valFloat_six)
  have hok : ∀ v, okVal (.bits 32 0) (Except.ok v) = v := fun _ => rfl
  simp only [mld_facts1, lookupD, List.lookup, beq_self_eq_true, mld_v576, mld_v575, hsub,
    hok, hset, okPred, Option.getD_some]

/-- **The vote's register** (`%p109`, id 109) is the predicate `w0VoteArg`. -/
theorem w0_vote_pred {sc : ℝ} {w : W0Words} (hw : W0Ok sc w) {x : BitVec 64}
    (hx : Rd (.bits 32 x) (sc : EReal)) {b : Blk} (hhi : b.hi = w.hi) (hmw : b.mw = w.mw)
    (hpw : ∀ j, b.pw j = w.pw j) (hpm : b.pm = w.pm) {mR lR : ℝ} (hm : Rd b.m (mR : EReal))
    (hl : Rd b.l (lR : EReal)) {r0 : EReal} (hmx : Rd b.mx r0) :
    lookupD (f_vote x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3)
      (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm) 109 = .pred (w0VoteArg sc w mR) := by
  have h1 : Rd (lookupD (s_mld x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2)
      (b.pw 3) (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm) 1109) (w0Loc sc w) := by
    rw [w0c_sn_mld 1109 (by decide)]
    exact w0_block_mst hw hx hhi hmw hpw hm hl hmx
  have h2 : Rd (lookupD (s_mld x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2)
      (b.pw 3) (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm) 1110) (w0FE w.pm) := by
    rw [w0c_hd_mld, hpm]; exact w0_rd_pm hw
  have h3 : Rd (lookupD (s_mld x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2)
      (b.pw 3) (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm) 2950) (mR : EReal) := by
    rw [w0c_sc_mld 2950 (by decide), w0c_vm_car _ _ _ _ _ _ _ _ 2950 (by decide), w0c_car_2950]
    exact hm
  unfold f_vote
  rw [lk_head_mem (by simp only [mld_facts1, List.map_cons, List.map_nil]; decide)]
  exact w0_vote_of_reads _ h1 h2 h3

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: consistent
public section

/-! # The vote before the probability stores

At the sites of the probability stores (`ost`) the block in progress holds the event of the
warp's vote (pc 578): the chain reaches `ost` only from `vote` or from `ost`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64.Proof

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- The sites of the probability stores. -/
@[expose]
def postVote (s : Site) : Bool := match s with | .ost _ => true | _ => false

theorem succOk_ost {c c' : Control.D} {k : Fin 4} (h : succOk c c' = true)
    (hs : c'.site = .ost k) : c.site = .vote ∨ ∃ k', c.site = .ost k' := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := c
  obtain ⟨s', el', a0', l0', l1', cnt', bi', vs', pv', sl', ps', vt'⟩ := c'
  dsimp only at h hs ⊢
  subst hs
  cases s <;> simp [succOk] at h ⊢
  case sld a k' => fin_cases k' <;> simp at h
  case pst k' => fin_cases k' <;> simp at h
  case pld k' => fin_cases k' <;> simp at h
  case rstw k' => fin_cases k' <;> simp at h
  case ost2 c' k' => fin_cases k' <;> simp at h

/-- Past the vote the block in progress has its event. -/
@[expose]
def VoteInv (l : List Event) (d : D) : Prop :=
  d.ok = true → postVote d.c.site = true → ∃ e ∈ (w0Fin l).2, e.pc = 578

theorem voteInv_step {l : List Event} {d : D} {c' : Control.D} {e : Event}
    (hI : VoteInv l d) (hpc : e.pc = d.c.site.pc)
    (hc : Control.succ P L g w d.c e = some (some c')) :
    VoteInv (l ++ [e]) (dataNext L d c' e) := by
  intro hok hpost
  by_cases hs : d.c.site = .arrS
  · exfalso
    simp only [dataNext, hs] at hok hpost
    simp only [Control.succ, hs] at hc
    split at hc <;> cases hc <;> simp [postVote] at hpost
  rw [dataNext_eq hs] at hok hpost
  simp only at hok hpost
  obtain ⟨k, hk⟩ : ∃ k, c'.site = .ost k := by
    cases h : c'.site <;> simp [postVote, h] at hpost
    exact ⟨_, rfl⟩
  have hsucc : succOk d.c c' = true := (Bool.and_eq_true_iff.mp hok).2
  have hn1122 : ¬ e.pc = w0ArrSPc := fun h => hs (site_pc_1122 (hpc ▸ h))
  have hn200 : ¬ e.pc = w0ArrLPc := fun h => by
    have h1 := site_pc_200 (hpc ▸ h)
    rcases succOk_ost hsucc hk with h2 | ⟨k', h2⟩ <;> rw [h1] at h2 <;> cases h2
  rw [w0Fin_snoc]
  simp only [hn1122, hn200, ite_false]
  rcases succOk_ost hsucc hk with hv | ⟨k', hk'⟩
  · refine ⟨e, by simp, ?_⟩
    rw [hpc, hv]; rfl
  · have hok' : d.ok = true := by
      rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp hok).1 with h | h
      · rw [hk'] at h; simp [isStart] at h
      · exact h
    obtain ⟨f, hf, hf578⟩ := hI hok' (by rw [hk']; rfl)
    exact ⟨f, by simp [hf], hf578⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: consistent
public section

/-! # The dead pack of the scale factor (pc 712)

The `mov.b64` at pc 712 packs the scale factor (`%r2493`, register 2951) with an unwritten word;
the kernel's assumption `sharedBits` makes it the factor with a zero high half
(`Assumptions.deadPackRule`). `seg_712` is the control segment: for any valuation `V`, the facts
`factsFrom keys V` with `V 2951` at the pack, the register 3565 holds `joinValue (V 2951)
(.bits 32 0)` after it, or the thread is dead (the factor is not a 4-byte word). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof

noncomputable section

variable {L : Launch} {g : Nat}

/-- The pack at pc 712. -/
@[expose]
def pack712 : Op :=
  .move ⟨.pack, .int .b 64, [some 3565], [.reg 2951, .reg 1715]⟩

/-- At pc 712 every assumption other than `sharedBits` declines the pack. -/
theorem execLocalA_712 {t : TState} (hpc : t.pc = 712) :
    execLocalA Assumptions.all L g t pack712 =
      (Assumptions.deadPackRule L g t pack712).getD (execLocal L g t pack712) := by
  have hpa : t.pc ∉ paramAdds := by simp [paramAdds, hpc]
  have hpf : t.pc ∉ prefetchTensorMapSites := by simp [prefetchTensorMapSites, hpc]
  have hsb : Assumptions.sharedBitsSites.contains t.pc = false := by
    simp [Assumptions.sharedBitsSites, hpc]
  rw [execLocalA_noSegment (fun a ha => noSegments a ha L g t), execLocalRule]
  simp only [Assumptions.all, List.findSome?_cons, List.findSome?_nil]
  have hpar : Assumptions.paramPointers.localRule L g t pack712 = none := by
    simp [Assumptions.paramPointers, hpa, hpf]
  have hsh : Assumptions.sharedBits.localRule L g t pack712 =
      Assumptions.deadPackRule L g t pack712 := by
    simp only [Assumptions.sharedBits, hsb, Bool.false_eq_true, ↓reduceIte]
    unfold Assumptions.deadPackRule pack712
    rw [hpc]
    simp [Assumptions.deadPackWords, Option.orElse, Assumptions.peerPackRule]
  rw [show Assumptions.idealArith.localRule L g t pack712 = none from rfl,
    show Assumptions.approx.localRule L g t pack712 = none from rfl,
    show Assumptions.mulBf16x2.localRule L g t pack712 = none from rfl,
    show Assumptions.cvtBf16x2.localRule L g t pack712 = none from rfl,
    show Assumptions.cvtUe8m0.localRule L g t pack712 = none from rfl,
    show Assumptions.lg2Exact.localRule L g t pack712 = none from rfl,
    show Assumptions.ncReadOnly.localRule L g t pack712 = none from rfl, hpar,
    show Assumptions.storeDrain.localRule L g t pack712 = none from rfl, hsh,
    show Assumptions.commitOrder.localRule L g t pack712 = none from rfl]
  cases Assumptions.deadPackRule L g t pack712 <;> rfl

/-- The pack either writes the factor with a zero high half or faults. -/
theorem exec_pack712 {t : TState} (hpc : t.pc = 712) {v : Value} (h : t.regs 2951 = some v) :
    execLocalA Assumptions.all L g t pack712 =
        .ok (PTX.next (setReg t 3565 (joinValue v (.bits 32 0)))) ∨
      ∃ f, execLocalA Assumptions.all L g t pack712 = .error f := by
  rw [execLocalA_712 hpc]
  have hd : Assumptions.deadPackWords t.pc = some (3565, 2951, 1715) := by rw [hpc]; rfl
  by_cases h4 : v.bytes = 4
  · left
    simp [Assumptions.deadPackRule, pack712, hd, readValue, readReg, h, h4, bind, Except.bind,
      pure, Except.pure]
  · right
    refine ⟨.typeMismatch, ?_⟩
    simp [Assumptions.deadPackRule, pack712, hd, readValue, readReg, h, h4, bind, Except.bind,
      pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- **The control segment of the dead pack** from any valuation of the facts' registers. -/
theorem seg_712 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegU kernel Assumptions.all L g 712 (factsFrom [2951, 467, 3243, 2950, 2955, 2885, 2880] V) 713
      ((3565, joinValue (V 2951) (.bits 32 0)) ::
        factsFrom [2951, 467, 3243, 2950, 2955, 2885, 2880] V) := by
  intro t ht
  obtain ⟨hpc, hsub, hacc, hflt, hF⟩ := id ht
  have h := holds_mem hF (mem_factsFrom (show 2951 ∈ [2951, 467, 3243, 2950, 2955, 2885, 2880]
    by decide))
  rcases exec_pack712 hpc h with he | ⟨f, he⟩
  · exact .inl ⟨_, V5.Core.run_rtg (runOneLocal (op := pack712) (mla_code% 712) rfl ht he),
      At.set ht (not_mem_factsFrom (by decide))⟩
  · exact .inr (V5.Core.Machine.dead_of_ub (V5.Core.out_ub hflt (hpc ▸ (mla_code% 712))
      rfl (show pack712.isLocal = true from rfl) he))

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: consistent
public section

/-! # The data machine when the role is entered

The events of the startup (pcs below 103) are no loads the block loop reads: the words of the
block in progress are the empty ones, so the initial data state holds the trace invariant for the
whole startup prefix. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64.Proof

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

theorem w0Scan_pre {l : List Event} (h : ∀ f ∈ l, f.pc < 103) : w0Scan l = ([], l) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l e ih =>
    have h1 := ih (fun f hf => h f (List.mem_append_left _ hf))
    have h2 : e.pc < 103 := h e (by simp)
    rw [w0Scan_snoc, h1]
    simp only [show ¬ (e.pc = w0ArrSPc) by unfold w0ArrSPc; omega, ite_false]

theorem w0Words_pre {l : List Event} (h : ∀ f ∈ l, f.pc < 103) : w0Words l = w0Words [] := by
  have hl : ∀ pcs : List Nat, (∀ p ∈ pcs, 103 ≤ p) → ∀ {α : Type} (f : Event → Option α),
      w0Last f pcs l = none := by
    intro pcs hp α f
    unfold w0Last
    have : l.filterMap (fun e => if e.pc ∈ pcs then f e else none) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro e he
      have := h e he
      simp only [show ¬ (e.pc ∈ pcs) from fun hm => by have := hp _ hm; omega, ite_false]
    rw [this]; rfl
  have hpf : ∀ k, (l.filter fun e => e.pc = 477 + 5 * k && (w0RdVal e).isSome) = [] := by
    intro k
    rw [List.filter_eq_nil_iff]
    intro e he
    have := h e he
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
    intro h'; omega
  unfold w0Words
  simp only [hl [280, 283] (by simp) _, hl [278, 285] (by simp) _, hl [289] (by simp) _,
    hl [572] (by simp) _, hl [578] (by simp) _]
  simp only [w0Last, List.filterMap_nil, List.getLast?_nil, Option.getD_none]
  congr 1
  funext k
  simp [w0Peer, hpf k]

theorem invW_pre {l : List Event} (h : ∀ f ∈ l, f.pc < 103) :
    InvW l (sites P L g w).init := by
  have hs : (sites P L g w).init.c.site = .smr := rfl
  have hpf : ∀ k, w0Pf l k = [] := by
    intro k
    unfold w0Pf
    rw [List.filter_eq_nil_iff]
    intro e he
    have := h e he
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
    intro h'; omega
  have hw : w0Words (w0Scan l).2 = w0Words [] := by rw [w0Scan_pre h]; exact w0Words_pre h
  refine ⟨?_, ?_, ?_, fun j => ?_, ?_, ?_, fun k => ?_, fun k h _ => ?_⟩
  all_goals try (rw [hw, w0Words_nil])
  · rw [w0Scan_pre h]
    simp [hpf]
  · rw [hs] at h; cases h

theorem site_pc_ost {s : Site} {j : Nat} (hj : j < 4) (h : s.pc = 704 + j) :
    s = .ost ⟨j, hj⟩ := by
  by_cases hs : ∃ k, s = .ost k
  · obtain ⟨k, rfl⟩ := hs
    have hk := k.isLt
    simp only [Site.pc] at h
    exact congrArg Site.ost (Fin.ext (by simp only; omega))
  · exfalso
    cases s
    all_goals first
      | exact absurd ⟨_, rfl⟩ hs
      | (simp only [Site.pc] at h; omega)
      | (rename_i k; fin_cases k <;> (simp [Site.pc] at h; omega))
      | (rename_i a k; fin_cases a <;> fin_cases k <;> (simp [Site.pc, ost2Base] at h; omega))

theorem holds_of_mem {R : Nat → Option Value} {F : List (Nat × Value)} {r : Nat}
    (h : Holds R F) (hr : r ∈ F.map Prod.fst) : R r = some (lookupD F r) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (lookup_isSome_of_mem hr)
  have := lookup_holds h hv
  unfold lookupD
  rw [hv]
  exact this

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: consistent
public section

/-! # The pcs of a block in progress stay below the machine's site

`PcBound l d`: every event of the block in progress after the trace `l` (`w0Fin`) at a pc of
warpgroup 0 (at least 103) is at a pc at most that of the machine's site. A step keeps it
(`pcBound_step`): the control machine goes forward, and the softmax-ready arrival (pc 1122)
closes the block. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {g : Nat}

/-- **The pcs of the block in progress** are at most the pc of the machine's site. -/
@[expose]
def PcBound (l : List Event) (d : D) : Prop :=
  ∀ a ∈ (w0Fin l).2, 103 ≤ a.pc → a.pc ≤ d.c.site.pc

theorem w0Fin_snoc_snd (l : List Event) (e : Event) (h : e.pc ≠ w0ArrSPc) :
    (w0Fin (l ++ [e])).2 = (w0Fin l).2 ++ [e] := by
  rw [w0Fin_snoc]
  have hne : w0ArrLPc ≠ w0ArrSPc := by unfold w0ArrLPc w0ArrSPc; decide
  by_cases h2 : e.pc = w0ArrLPc <;> simp [h, h2, hne]

theorem w0Fin_mem {l : List Event} {a : Event} (h : a ∈ (w0Fin l).2) : a ∈ l := by
  induction l using List.reverseRecOn with
  | nil => simp [w0Fin] at h
  | append_singleton l e ih =>
    by_cases h1 : e.pc = w0ArrSPc
    · rw [w0Fin_snoc] at h
      simp [h1] at h
    · rw [w0Fin_snoc_snd l e h1] at h
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (ih h)
      · exact List.mem_append_right _ h

theorem pcBound_early {l : List Event} (d : D) (h : ∀ f ∈ l, f.pc < 103) : PcBound l d :=
  fun a ha h103 => absurd (h a (w0Fin_mem ha)) (by omega)

/-- **A step keeps the bound**: the event `ev` is at the machine's site. -/
theorem pcBound_step {l : List Event} {d : D} {c' : Control.D} {ev : Event} (hb : PcBound l d)
    (hpp : ev.pc = d.c.site.pc) (hc : Control.succ P L g (warpW L g) d.c ev = some (some c')) :
    PcBound (l ++ [ev]) (dataNext L d c' ev) := by
  intro a ha h103
  rw [dataNext_c]
  by_cases h1 : ev.pc = w0ArrSPc
  · rw [w0Fin_snoc] at ha
    simp [h1] at ha
  rw [w0Fin_snoc_snd l ev h1] at ha
  have hs : d.c.site ≠ .arrS := fun h => h1 (by rw [hpp, h]; rfl)
  have hmono := Control.succ_pc_mono hc hs
  rcases List.mem_append.mp ha with h | h
  · exact (hb a h h103).trans hmono
  · rw [List.mem_singleton.mp h, hpp]
    exact hmono

/-- **The exchange load and the epilogue's are seen**: in a state past the exchange load (pc 572,
up to the arrival) the block in progress has an event at pc 572; in a state of the epilogue past
its row-sum load (pc 1157) an event at pc 1157. -/
@[expose]
def PcSeen (l : List Event) (d : D) : Prop :=
  (572 < d.c.site.pc → d.c.site.pc ≤ 1122 → ∃ e ∈ (w0Fin l).2, e.pc = 572) ∧
    (1157 < d.c.site.pc → d.c.site.pc < 1840 → ∃ e ∈ (w0Fin l).2, e.pc = 1157)

theorem pcSeen_smr {l : List Event} {d : D} (h : d.c.site = .smr) : PcSeen l d := by
  refine ⟨fun h1 _ => ?_, fun h1 _ => ?_⟩ <;> rw [h] at h1 <;> simp [Site.pc] at h1

theorem pcSeen_step {l : List Event} {d : D} {c' : Control.D} {ev : Event} (hb : PcSeen l d)
    (hpp : ev.pc = d.c.site.pc) (hc : Control.succ P L g (warpW L g) d.c ev = some (some c')) :
    PcSeen (l ++ [ev]) (dataNext L d c' ev) := by
  rw [PcSeen, dataNext_c]
  by_cases h1 : ev.pc = w0ArrSPc
  · have hs : d.c.site = .arrS := site_pc_1122 (by rw [← hpp]; exact h1)
    rcases Control.succ_arrS hc hs with h | h <;> rw [h] <;>
      exact ⟨fun h2 h3 => by simp [Site.pc] at h2 h3, fun h2 h3 => by simp [Site.pc] at h2 h3⟩
  rw [w0Fin_snoc_snd l ev h1]
  have hs : d.c.site ≠ .arrS := fun h => h1 (by rw [hpp, h]; rfl)
  have hst := Control.succ_pc_step hc hs
  obtain ⟨hs1, hs2, hs3⟩ := hst
  obtain ⟨hb1, hb2⟩ := hb
  refine ⟨fun h2 h3 => ?_, fun h2 h3 => ?_⟩
  · by_cases hlt : d.c.site.pc ≤ 572
    · have : d.c.site.pc = 572 := by
        by_contra hne
        rcases hs2 (by omega) with h | h <;> omega
      exact ⟨ev, List.mem_append_right _ (by simp), by rw [hpp, this]⟩
    · obtain ⟨e, he, he'⟩ := hb1 (by omega) (by omega)
      exact ⟨e, List.mem_append_left _ he, he'⟩
  · by_cases hlt : d.c.site.pc ≤ 1157
    · have : d.c.site.pc = 1157 := by
        by_contra hne
        rcases hs3 (by omega) with h | h <;> omega
      exact ⟨ev, List.mem_append_right _ (by simp), by rw [hpp, this]⟩
    · obtain ⟨e, he, he'⟩ := hb2 (by omega) (by omega)
      exact ⟨e, List.mem_append_left _ he, he'⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Assumption

/-- Assemble the eight word conditions of one piece after resolving its register layout. -/
local macro "output_piece" c:num p:num hO:ident hc:ident : tactic =>
  `(tactic|(
    have word (i : Nat) (hi : i < 8) :=
      c_esword (product_ne_factor $c (8 * ($p : Nat) + i))
        ($hO (2 * (8 * ($p : Nat) + i)) (by omega))
        ($hO (2 * (8 * ($p : Nat) + i) + 1) (by omega)) $hc
    have w0 := word 0 (by decide)
    have w1 := word 1 (by decide)
    have w2 := word 2 (by decide)
    have w3 := word 3 (by decide)
    have w4 := word 4 (by decide)
    have w5 := word 5 (by decide)
    have w6 := word 6 (by decide)
    have w7 := word 7 (by decide)
    exact ⟨w0.1, w0.2.1, w0.2.2.1, w0.2.2.2, w1.1, w1.2.1, w1.2.2.1, w1.2.2.2,
      w2.1, w2.2.1, w2.2.2.1, w2.2.2.2, w3.1, w3.2.1, w3.2.2.1, w3.2.2.2,
      w4.1, w4.2.1, w4.2.2.1, w4.2.2.2, w5.1, w5.2.1, w5.2.2.1, w5.2.2.2,
      w6.1, w6.2.1, w6.2.2.1, w6.2.2.2, w7.1, w7.2.1, w7.2.2.1, w7.2.2.2, trivial⟩
  ))

private theorem outputPiece00 (V : Nat → Value) (O : Nat → ℝ) {f : ℝ}
    (hO : ∀ i < 64, Rd (V ((outputChunk 0).input + i)) (O i))
    (hc : pairRead (V OutputChunk.factor) = some (.ok ((f : EReal), (f : EReal)))) :
    windowCond (lookupD ((outputChunk 0).facts 0 V)) ((outputChunk 0).items 0 8) := by
  output_piece 0 0 hO hc

private theorem outputPiece01 (V : Nat → Value) (O : Nat → ℝ) {f : ℝ}
    (hO : ∀ i < 64, Rd (V ((outputChunk 0).input + i)) (O i))
    (hc : pairRead (V OutputChunk.factor) = some (.ok ((f : EReal), (f : EReal)))) :
    windowCond (lookupD ((outputChunk 0).facts 1 V)) ((outputChunk 0).items 8 8) := by
  output_piece 0 1 hO hc

private theorem outputPiece02 (V : Nat → Value) (O : Nat → ℝ) {f : ℝ}
    (hO : ∀ i < 64, Rd (V ((outputChunk 0).input + i)) (O i))
    (hc : pairRead (V OutputChunk.factor) = some (.ok ((f : EReal), (f : EReal)))) :
    windowCond (lookupD ((outputChunk 0).facts 2 V)) ((outputChunk 0).items 16 8) := by
  output_piece 0 2 hO hc

private theorem outputPiece03 (V : Nat → Value) (O : Nat → ℝ) {f : ℝ}
    (hO : ∀ i < 64, Rd (V ((outputChunk 0).input + i)) (O i))
    (hc : pairRead (V OutputChunk.factor) = some (.ok ((f : EReal), (f : EReal)))) :
    windowCond (lookupD ((outputChunk 0).facts 3 V)) ((outputChunk 0).items 24 8) := by
  output_piece 0 3 hO hc

private theorem outputPiece10 (V : Nat → Value) (O : Nat → ℝ) {f : ℝ}
    (hO : ∀ i < 64, Rd (V ((outputChunk 1).input + i)) (O i))
    (hc : pairRead (V OutputChunk.factor) = some (.ok ((f : EReal), (f : EReal)))) :
    windowCond (lookupD ((outputChunk 1).facts 0 V)) ((outputChunk 1).items 0 8) := by
  output_piece 1 0 hO hc

private theorem outputPiece11 (V : Nat → Value) (O : Nat → ℝ) {f : ℝ}
    (hO : ∀ i < 64, Rd (V ((outputChunk 1).input + i)) (O i))
    (hc : pairRead (V OutputChunk.factor) = some (.ok ((f : EReal), (f : EReal)))) :
    windowCond (lookupD ((outputChunk 1).facts 1 V)) ((outputChunk 1).items 8 8) := by
  output_piece 1 1 hO hc

private theorem outputPiece12 (V : Nat → Value) (O : Nat → ℝ) {f : ℝ}
    (hO : ∀ i < 64, Rd (V ((outputChunk 1).input + i)) (O i))
    (hc : pairRead (V OutputChunk.factor) = some (.ok ((f : EReal), (f : EReal)))) :
    windowCond (lookupD ((outputChunk 1).facts 2 V)) ((outputChunk 1).items 16 8) := by
  output_piece 1 2 hO hc

private theorem outputPiece13 (V : Nat → Value) (O : Nat → ℝ) {f : ℝ}
    (hO : ∀ i < 64, Rd (V ((outputChunk 1).input + i)) (O i))
    (hc : pairRead (V OutputChunk.factor) = some (.ok ((f : EReal), (f : EReal)))) :
    windowCond (lookupD ((outputChunk 1).facts 3 V)) ((outputChunk 1).items 24 8) := by
  output_piece 1 3 hO hc

private theorem outputPiece20 (V : Nat → Value) (O : Nat → ℝ) {f : ℝ}
    (hO : ∀ i < 64, Rd (V ((outputChunk 2).input + i)) (O i))
    (hc : pairRead (V OutputChunk.factor) = some (.ok ((f : EReal), (f : EReal)))) :
    windowCond (lookupD ((outputChunk 2).facts 0 V)) ((outputChunk 2).items 0 8) := by
  output_piece 2 0 hO hc

private theorem outputPiece21 (V : Nat → Value) (O : Nat → ℝ) {f : ℝ}
    (hO : ∀ i < 64, Rd (V ((outputChunk 2).input + i)) (O i))
    (hc : pairRead (V OutputChunk.factor) = some (.ok ((f : EReal), (f : EReal)))) :
    windowCond (lookupD ((outputChunk 2).facts 1 V)) ((outputChunk 2).items 8 8) := by
  output_piece 2 1 hO hc

private theorem outputPiece22 (V : Nat → Value) (O : Nat → ℝ) {f : ℝ}
    (hO : ∀ i < 64, Rd (V ((outputChunk 2).input + i)) (O i))
    (hc : pairRead (V OutputChunk.factor) = some (.ok ((f : EReal), (f : EReal)))) :
    windowCond (lookupD ((outputChunk 2).facts 2 V)) ((outputChunk 2).items 16 8) := by
  output_piece 2 2 hO hc

private theorem outputPiece23 (V : Nat → Value) (O : Nat → ℝ) {f : ℝ}
    (hO : ∀ i < 64, Rd (V ((outputChunk 2).input + i)) (O i))
    (hc : pairRead (V OutputChunk.factor) = some (.ok ((f : EReal), (f : EReal)))) :
    windowCond (lookupD ((outputChunk 2).facts 3 V)) ((outputChunk 2).items 24 8) := by
  output_piece 2 3 hO hc

private theorem outputPiece30 (V : Nat → Value) (O : Nat → ℝ) {f : ℝ}
    (hO : ∀ i < 64, Rd (V ((outputChunk 3).input + i)) (O i))
    (hc : pairRead (V OutputChunk.factor) = some (.ok ((f : EReal), (f : EReal)))) :
    windowCond (lookupD ((outputChunk 3).facts 0 V)) ((outputChunk 3).items 0 8) := by
  output_piece 3 0 hO hc

private theorem outputPiece31 (V : Nat → Value) (O : Nat → ℝ) {f : ℝ}
    (hO : ∀ i < 64, Rd (V ((outputChunk 3).input + i)) (O i))
    (hc : pairRead (V OutputChunk.factor) = some (.ok ((f : EReal), (f : EReal)))) :
    windowCond (lookupD ((outputChunk 3).facts 1 V)) ((outputChunk 3).items 8 8) := by
  output_piece 3 1 hO hc

private theorem outputPiece32 (V : Nat → Value) (O : Nat → ℝ) {f : ℝ}
    (hO : ∀ i < 64, Rd (V ((outputChunk 3).input + i)) (O i))
    (hc : pairRead (V OutputChunk.factor) = some (.ok ((f : EReal), (f : EReal)))) :
    windowCond (lookupD ((outputChunk 3).facts 2 V)) ((outputChunk 3).items 16 8) := by
  output_piece 3 2 hO hc

private theorem outputPiece33 (V : Nat → Value) (O : Nat → ℝ) {f : ℝ}
    (hO : ∀ i < 64, Rd (V ((outputChunk 3).input + i)) (O i))
    (hc : pairRead (V OutputChunk.factor) = some (.ok ((f : EReal), (f : EReal)))) :
    windowCond (lookupD ((outputChunk 3).facts 3 V)) ((outputChunk 3).items 24 8) := by
  output_piece 3 3 hO hc

/-- Each output window succeeds on the accumulator words and its normalization factor. -/
theorem outputChunk_cond (c : Fin 4) (V : Nat → Value) (O : Nat → ℝ) {f : ℝ}
    (hO : ∀ i < 64, Rd (V ((outputChunk c.val).input + i)) (O i))
    (hc : pairRead (V OutputChunk.factor) = some (.ok ((f : EReal), (f : EReal)))) :
    EsCond c V := by
  fin_cases c
  · exact ⟨⟨⟨outputPiece00 V O hO hc, outputPiece01 V O hO hc⟩,
      outputPiece02 V O hO hc⟩, outputPiece03 V O hO hc⟩
  · exact ⟨⟨⟨outputPiece10 V O hO hc, outputPiece11 V O hO hc⟩,
      outputPiece12 V O hO hc⟩, outputPiece13 V O hO hc⟩
  · exact ⟨⟨⟨outputPiece20 V O hO hc, outputPiece21 V O hO hc⟩,
      outputPiece22 V O hO hc⟩, outputPiece23 V O hO hc⟩
  · exact ⟨⟨⟨outputPiece30 V O hO hc, outputPiece31 V O hO hc⟩,
      outputPiece32 V O hO hc⟩, outputPiece33 V O hO hc⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

/-! # The strict step of the sink's load (pc 156)

The window after the event: the scaling run (pc 157, data registers), then the control code to the
site after the sink (`Control.sinkSegS`), which keeps the sink word's facts. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof

noncomputable section

/-- The sink's scaling run (pc 157), from the facts after the load to those before pc 158, framed
over the control facts. -/
theorem sinkRunS (L : Launch) (g : Nat) (x : BitVec 64) (sk v : Value)
    (Hc Hc' : List (Nat × Value)) (hk : Hc'.map Prod.fst = Control.ctlLive 158)
    (hsub : ∀ R, Holds R Hc → Holds R Hc')
    (c1 : sinkCondition v) :
    ∃ n, Seg kernel Assumptions.all L g n 157 (Hc ++ s_sink x sk v) 158
      (Hc' ++ f_set x (SinkScale.word v)) :=
  windowS_close (frameLocalSegment (H := Hc') rulesFrame (sinkRun L g x v)
    rfl (by kernel_rfl) (by rw [hk]; kernel_rfl) fun _ _ => w0SegFree _)
    c1 (fun _ h => let hf := windowS_snd h; ⟨hf.2.2.1, hf.1, trivial⟩) hsub (fun _ h => h)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64} {m : Mem0}

/-- The window of the sink's load, from the facts after the event to the site after the sink. -/
theorem sinkWin (hp : Pre P L m) (d : Control.D) (hs : d.site = .sink) (x : BitVec 64)
    (sk v : Value)
    (c1 : sinkCondition v) :
    ∃ n, Seg kernel Assumptions.all L g n 157 (Control.facts P L g w d ++ s_sink x sk v)
      ((Control.sites P L g w).pc (Control.afterSink P L g w d))
      (Control.facts P L g w (Control.afterSink P L g w d) ++
        f_set x (SinkScale.word v)) := by
  obtain ⟨n1, h1⟩ := sinkRunS L g x sk v (Control.facts P L g w d)
    (factsFrom (Control.ctlLive 158) (Control.valueOf P L g w d)) factsFrom_keys
    (fun R h => by
      have hpc : d.site.pc = 156 := by rw [hs]; rfl
      unfold Control.facts at h
      rw [hpc] at h
      exact holds_factsFrom_mono h (by decide +kernel)) c1
  obtain ⟨n2, h2⟩ := Control.sinkSegS (P := P) (L := L) (g := g) (w := w) hp d
  have h3 := Control.frameControl (H := f_set x (SinkScale.word v))
    (S := [158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 170,
        171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 183, 184,
        185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196,
        197, 1836, 1837, 1838, 1839]) (by kernel_rfl) (by kernel_rfl) h2
  exact ⟨n1 + n2, Seg.comp h1 h3⟩

/-- The strict step at pc 156. -/
theorem sk_156 (hp : Pre P L m) (d : D) (hs : d.c.site = .sink) (hok : d.ok = true) (e : Event)
    (hcd : ∀ x bs, e.kind = .nc x bs → ∃ y, rebuild 3 bs = .ok (.bits 32 y) ∧
      sinkCondition (.bits 32 y)) :
    (sites P L g w).StepFor d e := by
  intro t u ins hat hi hc hf
  have hpc : d.c.site.pc = 156 := by rw [hs]; rfl
  change kernel.code[d.c.site.pc]? = some ins at hc
  change Fires d.c.site.pc (eventTmpl Assumptions.all L g t ins.op) e (some u) at hf
  rw [hpc] at hc hf
  obtain ⟨a, bs, he, rfl⟩ := Wg0SinkV5.loadNext hc hf
  obtain ⟨y, hbytes, hcond⟩ := hcd a bs (congrArg Event.kind he)
  subst e
  let c' := Control.afterSink P L g w d.c
  let b' : Blk := { d.b with sk := SinkScale.word (.bits 32 y) }
  let d' : D := ⟨c', b', d.hist, succOk d.c c'⟩
  have hnext : (sites P L g w).next d ⟨156, .nc a bs⟩ = some (some d') := by
    show (Control.succ P L g w d.c _).map _ = _
    rw [show Control.succ P L g w d.c ⟨156, .nc a bs⟩ = some (some c') by
      simp [Control.succ, hs, Control.dataRd, c']]
    show some (some (dataNext L d c' _)) = _
    rw [dataNext_eq (by rw [hs]; decide)]
    simp [hok, hs, loadVal_ok hbytes, record, d', b']
  have he0 : d.c.el = 0 := el0_of_one (by rw [hs]; rfl) hi
  have hs' : c'.el = 0 := (Control.afterSink_el _).trans he0
  have hAt : At t d.c.site.pc (stateFacts P L g w d) :=
    ⟨hat.1, hat.2.1.trans he0, hat.2.2.1.trans (by simp [Control.D.acc, he0]),
      hat.2.2.2.1, hat.2.2.2.2⟩
  have hoff : ∀ q ∈ stateFacts P L g w d, q.1 ≠ 932 := by
    rw [facts_ok hok]
    exact facts_fresh (by rw [hs]) (by decide +kernel) (fun q hq h => by
      rw [hs] at hq
      exact hoff_of (F := wF (scX L) .sink d.b) (ds := [932]) (by kernel_rfl) q hq (by simp [h]))
  have hu : At (afterLoad t [932] bs) (d.c.site.pc + 1)
      ((932, .bits 32 y) :: stateFacts P L g w d) := by
    rw [PTX.V5.Core.afterLoad_ok hAt.2.1 hAt.2.2.1 hbytes]
    simpa [PTX.next, setReg, hAt.2.1, hAt.2.2.1] using
      At.set (v := .bits 32 y) hAt hoff
  have hl : ∃ n, Seg kernel Assumptions.all L g n (d.c.site.pc + 1)
      ((932, .bits 32 y) :: stateFacts P L g w d) c'.site.pc (stateFacts P L g w d') := by
    obtain ⟨n, h⟩ := sinkWin (g := g) (w := w) hp d.c hs (scX L) d.b.sk (.bits 32 y) hcond
    have e1 : wF (scX L) d.c.site d.b ++ [(932, Value.bits 32 y)] =
        s_sink (scX L) d.b.sk (.bits 32 y) := by rw [hs]; rfl
    rw [← e1, ← List.append_assoc] at h
    change ∃ n, Seg kernel Assumptions.all L g n (d.c.site.pc + 1) _ c'.site.pc _
    rw [hpc]
    refine ⟨n, (h.weaken_start ?_).weaken_end ?_⟩
    · intro R hR
      have hF : Holds R ((932, .bits 32 y) :: stateFacts P L g w d) := hR
      rw [facts_ok hok] at hF
      exact (holds_append _ _ _).mpr ⟨hF.2, ⟨hF.1, trivial⟩⟩
    · intro R hR
      have hR' := (holds_append _ _ _).mp hR
      show Holds R (Control.facts P L g w (Control.afterSink P L g w d.c) ++
        (if succOk d.c (Control.afterSink P L g w d.c) = true then
          wF (scX L) (Control.afterSink P L g w d.c).site
            { d.b with sk := SinkScale.word (.bits 32 y) } else []))
      by_cases hso : succOk d.c (Control.afterSink P L g w d.c) = true
      · simp only [hso, ↓reduceIte]
        have e2 : wF (scX L) (Control.afterSink P L g w d.c).site
            { d.b with sk := SinkScale.word (.bits 32 y) } =
            f_set (scX L) (SinkScale.word (.bits 32 y)) := by
          simp only [succOk, hs, decide_eq_true_eq, List.mem_cons, List.not_mem_nil,
            or_false] at hso
          rcases hso with h1 | h1 | h1 <;> (rw [h1]; rfl)
        rw [e2]
        exact hR
      · simp only [hso, Bool.false_eq_true, ↓reduceIte]
        exact (holds_append _ _ _).mpr ⟨hR'.1, trivial⟩
  have hInv : c'.el < Control.elems c'.site := by
    rw [hs']
    exact Control.elems_pos _
  obtain ⟨v, hv⟩ := strictPathTo (C := sites P L g w) (d := d) (dn := d') hnext hu
    (fun _ h => ⟨h.1, h.2.1.trans hs'.symm, h.2.2.1.trans
      (by simp [Control.D.acc, d', hs']), h.2.2.2⟩) hInv hl
  exact .inl (.inr ⟨d', v, hv⟩)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: consistent
public section

/-! # The epilogue's reads along the trace

`InvE l d`: the peer's row-sum word (`pe`, the read at pc 1157, `%r1270`) and the accumulator words
(`o`, the last Tensor Memory load of the rescale chunks, pcs 716, 817, 918, 1019, or of the output
chunks, pcs 1201, 1361, 1519, 1676) of a state are the last such reads of the block in progress
(`w0Scan l`), as the events deliver them ("reads as"). A block restarts at the softmax-ready
arrival, which drops both. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

structure InvE (l : List Event) (d : D) : Prop where
  pe : d.b.pe = w0EpiPe (w0Scan l).2
  o : d.b.o = w0EpiO (w0Scan l).2

theorem site_pc_1157 {s : Site} (h : s.pc = 1157) : s = .eld := by
  cases s
  all_goals first
    | rfl
    | (exfalso; revert h; simp [Site.pc]; done)
    | (rename_i k; fin_cases k <;> (exfalso; revert h; simp [Site.pc]; done))
    | (rename_i a k; fin_cases a <;> fin_cases k <;> (exfalso; revert h; simp [Site.pc, ost2Base]))

theorem site_pc_oPcs {s : Site} (h : s.pc ∈ w0OPcs) :
    (∃ c, s = .rld c) ∨ ∃ c, s = .old c := by
  unfold w0OPcs at h
  cases s
  all_goals first
    | exact .inl ⟨_, rfl⟩
    | exact .inr ⟨_, rfl⟩
    | (exfalso; revert h; simp [Site.pc]; done)
    | (rename_i k; fin_cases k <;> (exfalso; revert h; simp [Site.pc]; done))
    | (rename_i a k; fin_cases a <;> fin_cases k <;> (exfalso; revert h; simp [Site.pc, ost2Base]))

theorem record_pe_rd {c : Control.D} {e : Event} {b : Blk} {a : Acc} {bs : List (Option Byte)}
    (hs : c.site = .eld) (hk : e.kind = .rd a bs) : (record c e b).pe = loadVal bs := by
  simp [record, hs, hk]

theorem record_pe_keep {c : Control.D} {e : Event} {b : Blk}
    (hs : c.site ≠ .eld ∨ ∀ a bs, e.kind ≠ .rd a bs) : (record c e b).pe = b.pe := by
  unfold record
  split <;> (try split) <;> simp_all

theorem record_o_ld {c : Control.D} {e : Event} {b : Blk} {a : Nat} {vals : List Value}
    {y : TcShape} (hs : (∃ c', c.site = .rld c') ∨ ∃ c', c.site = .old c')
    (hk : e.kind = .tc (.ld a vals y)) : (record c e b).o = vals := by
  rcases hs with ⟨c', h⟩ | ⟨c', h⟩ <;> simp [record, h, hk]

theorem record_o_keep {c : Control.D} {e : Event} {b : Blk}
    (hs : (∀ c', c.site ≠ .rld c') ∧ ∀ c', c.site ≠ .old c') : (record c e b).o = b.o := by
  obtain ⟨h1, h2⟩ := hs
  unfold record
  split <;> (try split) <;> simp_all

theorem record_o_nold {c : Control.D} {e : Event}
    {b : Blk} (hk : ∀ a vals y, e.kind ≠ .tc (.ld a vals y)) : (record c e b).o = b.o := by
  unfold record
  split <;> (try split) <;> simp_all

theorem w0Last_none_snoc {α : Type} (f : Event → Option α) (pcs : List Nat) (seg : List Event)
    (e : Event) (h : e.pc ∉ pcs ∨ f e = none) : w0Last f pcs (seg ++ [e]) = w0Last f pcs seg := by
  rw [w0Last_snoc]
  rcases h with h | h
  · simp [h]
  · simp [h]

theorem invE_step {l : List Event} {d : D} {c' : Control.D} {e : Event} (hI : InvE l d)
    (hpc : e.pc = d.c.site.pc) : InvE (l ++ [e]) (dataNext L d c' e) := by
  by_cases hA : d.c.site = .arrS
  · have hp : e.pc = w0ArrSPc := by rw [hpc, hA]; rfl
    have hsc : (w0Scan (l ++ [e])).2 = [] := by simp [w0Scan_snoc, hp]
    simp only [dataNext, hA]
    exact ⟨by dsimp only; rw [hsc]; simp [w0EpiPe, w0Last],
      by dsimp only; rw [hsc]; simp [w0EpiO, w0Last]⟩
  · have h1122 : e.pc ≠ w0ArrSPc := fun h => hA (site_pc_1122 (hpc ▸ h))
    have hsc : (w0Scan (l ++ [e])).2 = (w0Scan l).2 ++ [e] := by simp [w0Scan_snoc, h1122]
    rw [dataNext_eq hA]
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [hsc]
      unfold w0EpiPe
      by_cases hs : d.c.site = .eld
      · have hp : e.pc = 1157 := by rw [hpc, hs]; rfl
        by_cases hk : ∃ a bs, e.kind = .rd a bs
        · obtain ⟨a, bs, hk⟩ := hk
          rw [record_pe_rd hs hk, w0Last_snoc]
          simp [hp, w0RdVal, hk, loadVal]
        · have hk' : ∀ a bs, e.kind ≠ .rd a bs := fun a bs h => hk ⟨a, bs, h⟩
          rw [record_pe_keep (.inr hk'), w0Last_none_snoc _ _ _ _ (.inr (by
            cases hk : e.kind <;> simp_all [w0RdVal]))]
          exact hI.pe
      · have hp : e.pc ≠ 1157 := fun h => hs (site_pc_1157 (hpc ▸ h))
        rw [record_pe_keep (.inl hs), w0Last_none_snoc _ _ _ _ (.inl (by simp [hp]))]
        exact hI.pe
    · dsimp only
      rw [hsc]
      unfold w0EpiO
      by_cases hs : (∃ c', d.c.site = .rld c') ∨ ∃ c', d.c.site = .old c'
      · have hp : e.pc ∈ w0OPcs := by
          rcases hs with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [hpc, hc] <;> fin_cases c <;>
            simp [Site.pc, w0OPcs]
        by_cases hk : ∃ a vals y, e.kind = .tc (.ld a vals y)
        · obtain ⟨a, vals, y, hk⟩ := hk
          rw [record_o_ld hs hk, w0Last_snoc]
          simp [hp, w0TcVals, hk]
        · have hk' : ∀ a vals y, e.kind ≠ .tc (.ld a vals y) := fun a vals y h =>
            hk ⟨a, vals, y, h⟩
          rw [record_o_nold hk', w0Last_none_snoc _ _ _ _ (.inr (by
            unfold w0TcVals; split <;> simp_all))]
          exact hI.o
      · have hp : e.pc ∉ w0OPcs := fun h => hs (site_pc_oPcs (hpc ▸ h))
        rw [record_o_keep ⟨fun c h => hs (.inl ⟨c, h⟩), fun c h => hs (.inr ⟨c, h⟩)⟩,
          w0Last_none_snoc _ _ _ _ (.inl hp)]
        exact hI.o

theorem w0Last_pre {α : Type} (f : Event → Option α) (pcs : List Nat) (seg : List Event)
    (h : ∀ x ∈ seg, x.pc < 103) (hp : ∀ n ∈ pcs, 103 ≤ n) : w0Last f pcs seg = none := by
  unfold w0Last
  rw [List.getLast?_eq_none_iff, List.filterMap_eq_nil_iff]
  intro x hx
  have h1 := h x hx
  have : x.pc ∉ pcs := fun hm => by have := hp _ hm; omega
  simp [this]

theorem invE_pre {l : List Event} (h : ∀ f ∈ l, f.pc < 103) :
    InvE l (sites P L g w).init := by
  have hs : (w0Scan l).2 = l := by rw [w0Scan_pre h]
  refine ⟨?_, ?_⟩
  · have hn := w0Last_pre w0RdVal [1157] l h (by simp)
    show (sites P L g w).init.b.pe = _
    rw [w0EpiPe, hs, hn]; rfl
  · have hn := w0Last_pre w0TcVals w0OPcs l h (by simp [w0OPcs])
    show (sites P L g w).init.b.o = _
    rw [w0EpiO, hs, hn]; rfl

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

/-! # The epilogue's words at the staging stores

The facts at the staging stores of output chunk `c` (`f_os`) from the carried statistics, the
peer's row-sum word, the sink word and the accumulator words the chunk's load returned: word `j`
of the chunk is the bf16 pair of the products of accumulator words `2 j` and `2 j + 1` with the
factor `w0Fac (w0ESum r l + p) sk m`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Assumption PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

noncomputable section

/-- The first register of the scaled words of output chunk `c`. -/
@[expose]
def eStart (c : Fin 4) : Nat := (outputChunk c.val).output

/-- The first register of the loaded words of output chunk `c`. -/
@[expose]
def eLoad (c : Fin 4) : Nat := (outputChunk c.val).input

/-- A site at the pc of a staging store is that store's site. -/
theorem site_pc_ost2 {s : Site} {c : Fin 4} {k : Fin 8} (h : s.pc = ost2Base c + k.val) :
    s = .ost2 c k := by
  revert h
  cases s with
  | ost2 c' k' =>
    intro h
    have hk := k.isLt
    have hk' := k'.isLt
    simp only [Site.pc] at h
    have : c' = c := by
      fin_cases c <;> fin_cases c' <;> simp [ost2Base] at h ⊢ <;> omega
    subst this
    have : k' = k := Fin.ext (by omega)
    rw [this]
  | sld a' k' => intro h; exfalso; revert h; revert a' k'; fin_cases c <;> fin_cases k <;> decide
  | pst k' | pld k' => intro h; exfalso; revert h; revert k'; fin_cases c <;> fin_cases k <;> decide
  | ost c' | rld c' | rldw c' | rst c' | rstw c' | old c' | oldw c' | ofpx c' | obar c' | oel c'
    | otma c' => intro h; exfalso; revert h; revert c'; fin_cases c <;> fin_cases k <;> decide
  | _ => intro h; exfalso; revert h; fin_cases c <;> fin_cases k <;> decide

theorem site_pc_1178 {s : Site} (h : s.pc = 1178) : s = .lse := by
  cases s
  case lse => rfl
  all_goals exfalso
  all_goals simp only [Site.pc] at h
  all_goals try omega
  case sld arm k => cases arm <;> fin_cases k <;> simp at h
  case ost2 c k => fin_cases c <;> simp [ost2Base] at h <;> omega
  all_goals (rename_i c; fin_cases c <;> simp at h)

theorem site_pc_1155 {s : Site} (h : s.pc = 1155) : s = .est := by
  cases s
  all_goals first
    | rfl
    | (exfalso; revert h; simp [Site.pc]; done)
    | (rename_i k; fin_cases k <;> (exfalso; revert h; simp [Site.pc]; done))
    | (rename_i a k; fin_cases a <;> fin_cases k <;> (exfalso; revert h; simp [Site.pc, ost2Base]))

theorem site_pc_566 {s : Site} (h : s.pc = 566) : s = .mst := by
  cases s
  all_goals first
    | rfl
    | (exfalso; revert h; simp [Site.pc]; done)
    | (rename_i k; fin_cases k <;> (exfalso; revert h; simp [Site.pc]; done))
    | (rename_i a k; fin_cases a <;> fin_cases k <;> (exfalso; revert h; simp [Site.pc, ost2Base]))

theorem w0Carry_l_nonneg (sc : ℝ) (bs : List (List Event)) : 0 ≤ (w0Carry sc bs).2 := by
  induction bs using List.reverseRecOn with
  | nil => simp [w0Carry]
  | append_singleton bs seg ih =>
    rw [w0Carry_snoc]
    simp only [w0Next]
    refine add_nonneg (mul_nonneg ih (by positivity)) (Finset.sum_nonneg fun i _ => ?_)
    unfold w0Prob
    split_ifs <;> positivity

/-- The loaded words of chunk `c`, as registers of the facts after its load. -/
theorem ow_rd (c : Fin 4) (V : Nat → Value) (pe : Value) (o : List Value) (ho : o.length = 64)
    {O : Nat → ℝ} (hO : ∀ i < 64, Rd (o.getD i (.pred false)) (O i)) :
    ∀ i < 64, Rd (lookupD (f_ow c.val V pe o) (eLoad c + i)) (O i) := by
  intro i hi
  have hz : ∀ r ∈ eRegs c.val, r ∈ eRegs c.val := fun r h => h
  unfold f_ow
  have hmem : eLoad c + i ∈ eRegs c.val := by
    simp [eLoad, eRegs, List.mem_range'_1, hi]
  rw [lk_frame (K := eRegs c.val) hz (by
    simp only [f_fac, Gen.e7_facts1, List.map_cons, List.map_nil]
    fin_cases c <;> decide) hmem]
  have hlook : lookupD ((eRegs c.val).zip o) (eLoad c + i) = o.getD i (.pred false) := by
    have h := lookup_range_zip (eLoad c) o i (by omega)
    have hr : eRegs c.val = List.range' (eLoad c) o.length := by
      rw [ho]
      rfl
    unfold lookupD
    rw [hr, h]
    simp [List.getElem?_eq_getElem (show i < o.length by omega)]
  rw [hlook]
  exact hO i hi

theorem es_out_key (c : Fin 4) (W : Nat → Value) {j : Nat} (hj : j < 32) :
    eStart c + 3 * j ∈ (es_out c.val W).map Prod.fst := by
  let chunk := outputChunk c.val
  change eStart c + 3 * j ∈
    ((List.range 32).map (fun i => (chunk.packed i, chunk.value W i))).map Prod.fst
  rw [List.map_map]
  exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩

theorem w0e_es_out (c : Fin 4) (W : Nat → Value) (O : Nat → ℝ) {f : ℝ}
    (hO : ∀ i < 64, Rd (W (eLoad c + i)) (O i))
    (hc : pairRead (W 3577) = some (.ok ((f : EReal), (f : EReal)))) :
    ∀ j < 32, lookupD (es_out c.val W) (eStart c + 3 * j) =
      Assumptions.bf16Pair (O (2 * j) * f) (O (2 * j + 1) * f) := by
  exact outputChunk_word c W O hO hc

/-- **The staging words of chunk `c`** from the carried statistics (`r` the true maximum, `m`, `l`
the carried maximum and sum, `sk` the sink word), the peer's row-sum word `pe`, and the loaded
words `o`. -/
theorem w0e_os_word (c : Fin 4) (x : BitVec 64) (mV lV mxV skV pe : Value) (o : List Value)
    {r sk : EReal} {m l p : ℝ} {O : Nat → ℝ}
    (hm : Rd mV m) (hl : Rd lV l) (hr : Rd mxV r) (hk : Rd skV sk) (hp : Rd pe p)
    (hl0 : 0 ≤ l) (hp0 : 0 ≤ p) (hrp : r = ⊥ → p = 0) (ho : o.length = 64)
    (hO : ∀ i < 64, Rd (o.getD i (.pred false)) (O i)) :
    ∀ j < 32, lookupD (f_os c.val (lookupD (f_car x mV lV mxV skV)) pe o) (eStart c + 3 * j) =
      Assumptions.bf16Pair (O (2 * j) * w0Fac (w0ESum r l + p) sk m)
        (O (2 * j + 1) * w0Fac (w0ESum r l + p) sk m) := by
  intro j hj
  set V := lookupD (f_car x mV lV mxV skV) with hV
  have hfac := w0e_fac V pe (r := r) (m := m) (l := l) (p := p) (sk := sk)
    (by simpa [hV, lookupD, f_car, List.lookup] using hr)
    (by simpa [hV, lookupD, f_car, List.lookup] using hm)
    (by simpa [hV, lookupD, f_car, List.lookup] using hl)
    (by simpa [hV, lookupD, f_car, List.lookup] using hk) hp hl0 hp0 hrp
  have hkey := es_out_key c (lookupD (f_ow c.val V pe o)) hj
  unfold f_os
  rw [lk_head_mem hkey]
  refine w0e_es_out c _ O (fun i hi => ?_) ?_ j hj
  · exact ow_rd c V pe o ho hO i hi
  · unfold f_ow
    rw [lk_head_mem (by simp only [f_fac, Gen.e7_facts1, List.map_cons, List.map_nil]; decide)]
    exact hfac

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: consistent
public section

/-! # The factor word (pcs 1188-1201)

After the fence the row sum is tested (pc 1189, `%p120`): a zero sum gives the factor `0`, else
`1 / (sum + 2^(sink - maximum))` (pcs 1192-1196, `e6`); the sides meet at pc 1197 (the join), where
the descriptor address and the staging test (control) precede the pair move (pcs 1199-1200, `e7`)
that forms `%rd588`, the factor twice. The test's predicate is a data value: it is named by
generalizing its outcome and splitting. -/

/-! # The row-sum read and the row guard

After the peer's row-sum word (pc 1157) the final sum (`%r24`, pc 1158) is formed, then the head
test (pc 1161) goes either to the LSE computation (`e4`, pcs 1162-1166) and its store (pc 1178) or
over them to the store's successor (the poll, pc 1184). The branch's side is the control step's
(`afterEld`), so the step's reach is given the control facts: `ds_1157`. -/

/-! # The row guard's control stretch (pcs 1159-1161)

After the row-sum read the code loads the head bound (`ld.param`, pc 1159), compares (pc 1160,
`%p118`) and branches (pc 1161): to the LSE computation (pc 1162) when the row is inside, else
over it to the store's successor (pc 1179). The stretch holds under `Pre` (the bound is the
parameter word `64`); both sides end with no control fact. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat} {w : BitVec 64}

/-- The row is inside the heads: the stretch falls through to pc 1162. -/
theorem eldSegF (hp : Pre P L m) (d : D) (h : scmp .ge .s (r5W L g) (pw 64) = false) :
    SegU kernel Assumptions.all L g 1159 (vF P L g w 1159 d) 1162 [] := by
  w0_ldp 1159 (mla_code% 1159) 8 64 4 d
  w0_br 1161 (mla_code% 1161) 118 (scmp .ge .s (r5W L g) (pw 64)) h d
  w0_seg

/-- The row is beyond the heads: the stretch jumps to pc 1179. -/
theorem eldSegT (hp : Pre P L m) (d : D) (h : scmp .ge .s (r5W L g) (pw 64) = true) :
    SegU kernel Assumptions.all L g 1159 (vF P L g w 1159 d) 1179 [] := by
  w0_ldp 1159 (mla_code% 1159) 8 64 4 d
  w0_br 1161 (mla_code% 1161) 118 (scmp .ge .s (r5W L g) (pw 64)) h d
  w0_seg

/-- The grid-dependency instruction (pc 1188) keeps the facts. -/
theorem gridSeg : SegU kernel Assumptions.all L g 1188 [] 1189 [] := by
  w0_seg

/-- The descriptor address (pc 1197, under `Pre`) and the staging test (pc 1198), up to the pair
move (pc 1199), from the control facts of the zero-sum test. -/
theorem facSeg (hp : Pre P L m) (d : D) :
    SegU kernel Assumptions.all L g 1197 (vF P L g w 1191 d) 1199 [] := by
  refine SegU.comp (SegU.of_seg (n := 1) (fun t ht => ⟨_, run_paramAdd (pc := 1197) (k := 512)
    (mla_code% 1197) ht (by decide) (holds_mem (atHolds ht) (mem_factsFrom_eq
      (by decide +kernel) rfl)) hp.param1Object (by decide),
    At.set ht (fresh_live (by decide +kernel))⟩)) ?_
  w0_seg

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64} {m : Mem0}

/-- The LSE word's run (pcs 1162-1166), then the stretch to the store (pc 1178). -/
theorem reach_lseRun (L : Launch) (g : Nat) (V : Nat → Value) (pe : Value) :
    LocalReach kernel Assumptions.all L g 1162 (f_ew V pe) (f_lse V pe) := by
  let W := lookupD (f_ew V pe)
  refine LocalReach.weaken_start (F := Gen.e4_facts0 W ++ f_ew V pe)
    (localPathThenReach (frameLocalSegment (H := f_ew V pe) rulesFrame (Gen.e4_run L g W) rfl
      (by kernel_rfl) (by kernel_rfl) fun _ _ => w0SegFree _) ?_)
    fun _ h => (holds_append _ _ _).mpr ⟨holds_lookupD (live := [481, 482]) h (by kernel_rfl), h⟩
  exact reachRegisterWindow rulesFrame (S :=
      [1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177])
    (by kernel_rfl) (fun _ _ => w0SegFree _) (by kernel_rfl) fun _ h => h

/-- The final sum (pc 1158) and the head test: the facts of the sum, then the side's reach. -/
theorem reach_sum (hp : Pre P L m) (d : Control.D) (V : Nat → Value) (pe : Value) (pick : Bool)
    (hb : scmp .ge .s (Control.r5W L g) (pw 64) = pick)
    (tail : LocalReach kernel Assumptions.all L g (if pick then 1179 else 1162) (f_ew V pe)
      (if pick then f_ew V pe else f_lse V pe)) :
    LocalReach kernel Assumptions.all L g 1158
      ((f_exit V ++ [1728].zip [pe]) ++ Control.vF P L g w 1159 d)
      (if pick then f_ew V pe else f_lse V pe) := by
  let W := f_ex1 V pe
  let C := Control.vF P L g w 1159 d
  let X : List (Nat × Value) := [(481, W 481), (2880, W 2880)]
  have hseg : SegU kernel Assumptions.all L g 1159 C (if pick then 1179 else 1162) [] := by
    cases pick
    · exact Control.eldSegF hp d hb
    · exact Control.eldSegT hp d hb
  refine LocalReach.weaken_start (F := Gen.e3_facts0 W ++ (X ++ C))
    (localPathThenReach (frameLocalSegment (H := X ++ C) rulesFrame (Gen.e3_run L g W) rfl
      (by kernel_rfl) (by kernel_rfl) fun _ _ => w0SegFree _) ?_) ?_
  · refine LocalReach.weaken_start (F := C ++ f_ew V pe)
      (deferredPathThenReach (frameDeferredPath rulesFrame (S :=
        [1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172,
          1173, 1174, 1175, 1176, 1177, 1179, 1180, 1181, 1182, 1183]) hseg
        (by kernel_rfl) (fun _ _ => w0SegFree _) (by kernel_rfl)) tail)
      fun _ h => holds_rot (A := Gen.e3_facts1 W) (B := X) h
  · intro _ h
    obtain ⟨hD, hC⟩ := (holds_append _ _ _).mp h
    exact (holds_append _ _ _).mpr ⟨holds_lookupD (live := [1727, 1728]) (by simpa using hD)
      (by kernel_rfl), (holds_append _ _ _).mpr ⟨holds_lookupD (live := [481, 2880])
        (by simpa using hD) (by kernel_rfl), hC⟩⟩

/-- **The row-sum read** (pc 1157): the final sum, then the side the head test takes. -/
theorem ds_1157 (hp : Pre P L m) {d : D} (hs : d.c.site = .eld) :
    ValueStep (P := P) (w := w) L g d := by
  refine ds_ld1x hs (by nofun) Shard2.code_load_14 rfl rfl rfl rfl rfl rfl 1159
    (by decide +kernel) (by decide +kernel) (by intro h; cases h) (hoff_of (by kernel_rfl))
    fun x bs c' hc' _ => ?_
  have hrec : record d.c ⟨Site.eld.pc, .rd x bs⟩ d.b = { d.b with pe := loadVal bs } := by
    unfold record; rw [hs]
  have hc'' : c' = Control.afterEld L g d.c := by
    simp only [Control.succ, hs, Control.dataRd] at hc'
    exact (Option.some.inj (Option.some.inj hc')).symm
  subst hc''
  rw [hrec]
  cases hb : scmp .ge .s (Control.r5W L g) (pw 64)
  · have := reach_sum (w := w) hp d.c (lookupD (f_car (scX L) d.b.m d.b.l d.b.mx d.b.sk))
      (loadVal bs) false hb (reach_lseRun L g _ _)
    simpa [Control.afterEld, hb, wF, wcls, wFc, wFe, Site.pc] using this
  · have := reach_sum (w := w) hp d.c (lookupD (f_car (scX L) d.b.m d.b.l d.b.mx d.b.sk))
      (loadVal bs) true hb (reachRegisterWindow rulesFrame (S := [1179, 1180, 1181, 1182, 1183])
        (by kernel_rfl) (fun _ _ => w0SegFree _) (by kernel_rfl) fun _ h => h)
    simpa [Control.afterEld, hb, wF, wcls, wFc, wFe, Site.pc] using this

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64} {m : Mem0}

/-- From the join (pc 1197) to the first output load: the factor pair. -/
theorem reach_join_fac (hp : Pre P L m) (d : Control.D) (V : Nat → Value) (pe K : Value) :
    LocalReach kernel Assumptions.all L g 1197
      ((2956, K) :: f_ew V pe ++ Control.vF P L g w 1191 d)
      (Gen.e7_facts1 (lookupD [(2956, K)])) := by
  let C := Control.vF P L g w 1191 d
  refine LocalReach.weaken_start (F := C ++ ((2956, K) :: f_ew V pe))
    (deferredPathThenReach (frameDeferredPath rulesFrame (S := [1197, 1198, 1199, 1200])
      (Control.facSeg hp d) (by kernel_rfl) (fun _ _ => w0SegFree _) (by kernel_rfl)) ?_)
    fun _ h => ?_
  · show LocalReach kernel Assumptions.all L g 1199 ((2956, K) :: f_ew V pe) _
    refine LocalReach.weaken_start (F := Gen.e7_facts0 (lookupD [(2956, K)]))
      (pathToEvent (Gen.e7_run L g (lookupD [(2956, K)])) Shard2.code_tc_28 trivial rfl
        fun _ _ h => h) fun _ h => ⟨h.1, trivial⟩
  · obtain ⟨hD, hC⟩ := (holds_append _ _ _).mp h
    exact (holds_append _ _ _).mpr ⟨hC, hD⟩

/-- From the fence's end (pc 1188) to the first output load: the zero-sum test, its two sides and
the join. -/
theorem reach_fac (hp : Pre P L m) (d : Control.D) (V : Nat → Value) (pe : Value) :
    LocalReach kernel Assumptions.all L g 1188 (f_ew V pe ++ Control.vF P L g w 1191 d)
      (f_fac V pe) := by
  let W := lookupD (f_ew V pe)
  let C := Control.vF P L g w 1191 d
  refine LocalReach.weaken_start (F := [] ++ (f_ew V pe ++ C))
    (deferredPathThenReach (frameDeferredPath rulesFrame (S :=
      [1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 1197, 1198, 1199, 1200])
      Control.gridSeg (by kernel_rfl) (fun _ _ => w0SegFree _) (by kernel_rfl)) ?_)
    fun _ h => (holds_append _ _ _).mpr ⟨trivial, h⟩
  show LocalReach kernel Assumptions.all L g 1189 (f_ew V pe ++ C) (f_fac V pe)
  refine LocalReach.weaken_start (F := Gen.e5_facts0 W ++ (f_ew V pe ++ C))
    (localPathThenReach (frameLocalSegment (H := f_ew V pe ++ C) rulesFrame (Gen.e5_run L g W) rfl
      (by kernel_rfl) (by kernel_rfl) fun _ _ => w0SegFree _) ?_)
    fun _ h => (holds_append _ _ _).mpr ⟨holds_lookupD (live := [482])
      ((holds_append _ _ _).mp h).1 (by kernel_rfl), h⟩
  show LocalReach kernel Assumptions.all L g 1191 (Gen.e5_facts1 W ++ (f_ew V pe ++ C)) (f_fac V pe)
  obtain ⟨q, hq⟩ : ∃ q, Gen.e5_v1189 W = .pred q := ⟨_, rfl⟩
  have hz : f_zj V pe = if q then Gen.e5_v1190 W else Gen.e6_v1196 W := by
    unfold f_zj; rw [hq]; rfl
  have hf : f_fac V pe = Gen.e7_facts1 (lookupD [(2956, if q then Gen.e5_v1190 W else
      Gen.e6_v1196 W)]) := by
    unfold f_fac; rw [hz]
  have h5 : Gen.e5_facts1 W = [(Regs.w0ZeroSum, .pred q), (2956, Gen.e5_v1190 W)] := by
    unfold Gen.e5_facts1; rw [hq]
  rw [hf, h5]
  cases q
  · refine deferredPathThenReach (branchLocal false (mla_code% 1191)
      bra_rule noSegments.segFreePc) ?_
    refine LocalReach.weaken_start (F := Gen.e6_facts0 W ++ (f_ew V pe ++ C))
      (localPathThenReach (frameLocalSegment (H := f_ew V pe ++ C) rulesFrame (Gen.e6_run L g W) rfl
        (by kernel_rfl) (by kernel_rfl) fun _ _ => w0SegFree _) ?_)
      fun _ h => (holds_append _ _ _).mpr ⟨holds_lookupD (live := [481, 482, 2880])
        ((holds_append _ (f_ew V pe) C).mp h.2).1 (by kernel_rfl), h.2⟩
    refine LocalReach.weaken_start (reach_join_fac (w := w) hp d V pe (Gen.e6_v1196 W))
      fun _ h => ?_
    obtain ⟨h6, hr⟩ := (holds_append _ _ _).mp h
    obtain ⟨-, -, -, -, h2956, -⟩ := h6
    exact ⟨h2956, hr⟩
  · refine deferredPathThenReach (branchLocal true (mla_code% 1191)
      bra_rule noSegments.segFreePc) ?_
    exact LocalReach.weaken_start (reach_join_fac (w := w) hp d V pe (Gen.e5_v1190 W)) fun _ h => h

/-- **The fence before the zero-sum test** (pc 1187): the factor word at the first output load. -/
theorem ds_1187 (hp : Pre P L m) {d : D} (hs : d.c.site = .efa) :
    ValueStep (P := P) (w := w) L g d :=
  ds_nxc (s' := .old 0) hs (by nofun) Shard2.code_tc_27
    (fun _ _ _ hf => tcPlainContinues (.inl rfl) hf) rfl
    (fun c' h => congrArg wcls (by simpa [succOk, hs] using h)) (by intro h; cases h) 1191
    (by decide +kernel) fun e => by
  have hr : record d.c e d.b = d.b := by unfold record; rw [hs]
  rw [hr]
  exact reach_fac (g := g) (w := w) hp d.c (lookupD (f_car (scX L) d.b.m d.b.l d.b.mx d.b.sk))
    d.b.pe

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

/-! # The strict window after the fence before the zero-sum test (pcs 1188 to 1201)

The grid-dependency instruction (pc 1188), the zero-sum test (pcs 1189-1190, a value run), the
branch at pc 1191 on the test's predicate, the factor's run on a non-zero sum (pcs 1192-1196), the
descriptor address and the staging test (pcs 1197-1198, exact control under `Pre`), and the
factor pair (pcs 1199-1200). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64} {m : Mem0}

/-- The factor pair's run, with the constant it moves into register 1809 kept among its facts. -/
theorem e7S (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 2 1199 (Gen.e7_facts0 V) 1201
      ((1809, Gen.e7_v1200 V) :: Gen.e7_facts1 V) (Gen.e7_cond V) :=
  certifiedWindow (items := Gen.e7_items0)
    (checkCodeSubpath Paths2.path_entry_112_ok 2 2)
    ⟨⟨w0SegFree 1199, rule_move 1199 rfl⟩, ⟨w0SegFree 1200, rule_coreMov 1200 rfl rfl⟩, trivial⟩
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

theorem e7_v1200_eq (V : Nat → Value) (c : Control.D) :
    Gen.e7_v1200 V = Control.valueOf P L g w { c with site := .old 0 } 1809 := by
  simp only [Gen.e7_v1200]
  rfl

/-- From the join (pc 1197) to the first output load, with the factor word `K`. -/
theorem facJoin (hp : Pre P L m) (d : Control.D) (V : Nat → Value) (pe K : Value)
    (c7 : Gen.e7_cond (lookupD [(2956, K)])) :
    ∃ n, Seg kernel Assumptions.all L g n 1197
      ((2956, K) :: (f_ew V pe ++ factsFrom (Control.ctlLive 1197) (Control.valueOf P L g w d)))
      1201 (Control.facts P L g w { d with site := .old 0 } ++
        Gen.e7_facts1 (lookupD [(2956, K)])) := by
  obtain ⟨n1, h1⟩ := Control.facSegS (w := w) hp d
  have h1' := Control.frameControl (H := (2956, K) :: f_ew V pe)
    (S := [1197, 1198, 1199, 1200]) (by kernel_rfl) (by kernel_rfl) h1
  have h2 := (frameLocalSegment (H := factsFrom ((Control.ctlLive 1201).erase 1809)
    (Control.valueOf P L g w d)) rulesFrame (e7S L g (lookupD [(2956, K)])) rfl (by kernel_rfl)
    (by rw [factsFrom_keys]; kernel_rfl) fun _ _ => w0SegFree _).seg c7
  refine ⟨n1 + _, (h1'.weaken_start fun R h => ?_).comp
    ((h2.weaken_start fun R h => ?_).weaken_end fun R h => ?_)⟩
  · obtain ⟨hk, hf, hc⟩ : Holds R [(2956, K)] ∧ Holds R (f_ew V pe) ∧
        Holds R (factsFrom (Control.ctlLive 1197) (Control.valueOf P L g w d)) :=
      ⟨⟨h.1, trivial⟩, ((holds_append _ _ _).mp h.2).1, ((holds_append _ _ _).mp h.2).2⟩
    exact (holds_append _ _ _).mpr ⟨holds_factsFrom_mono hc (by decide +kernel),
      (holds_append _ _ _).mpr ⟨hk, hf⟩⟩
  · obtain ⟨hc, hd⟩ := (holds_append _ _ _).mp h
    refine (holds_append _ _ _).mpr ⟨⟨hd.1, trivial⟩, ?_⟩
    exact holds_factsFrom_mono hc (by decide +kernel)
  · obtain ⟨hw, hc'⟩ := (holds_append _ _ _).mp h
    have h4 := facts_of_erase (P := P) (L := L) (g := g) (w := w)
      (c := { d with site := .old 0 }) (r := 1809) (R := R)
      (by show 1809 ∈ Control.ctlLive 1201; decide +kernel)
      (by rw [← e7_v1200_eq (P := P) (L := L) (g := g) (w := w) _ d]; exact hw.1) hc'
    exact (holds_append _ _ _).mpr ⟨h4, hw.2⟩

/-- The condition of the window after the fence: the zero-sum test, the factor's run on a
non-zero sum, and the pair. -/
@[expose]
def facCond (V : Nat → Value) (pe : Value) : Prop :=
  Gen.e5_cond (lookupD (f_ew V pe)) ∧
    (predOf (Gen.e5_v1189 (lookupD (f_ew V pe))) = false → Gen.e6_cond (lookupD (f_ew V pe))) ∧
    Gen.e7_cond (lookupD [(2956, f_zj V pe)])

/-- **The window after the fence**: from the sum's facts to the first output load. -/
theorem facWin (hp : Pre P L m) (d : Control.D) (hs : d.site = .efa) (V : Nat → Value)
    (pe : Value) (c : facCond V pe) :
    ∃ n, Seg kernel Assumptions.all L g n 1188 (Control.facts P L g w d ++ f_ew V pe) 1201
      (Control.facts P L g w { d with site := .old 0 } ++ f_fac V pe) := by
  let W := lookupD (f_ew V pe)
  let Hc := factsFrom (Control.ctlLive 1197) (Control.valueOf P L g w d)
  obtain ⟨n0, h0⟩ := Control.gridSegS (w := w) (P := P) (L := L) (g := g) d
  have h0' := Control.frameControl (H := f_ew V pe) (S := [1188, 1189, 1190, 1191, 1192,
    1193, 1194, 1195, 1196, 1197, 1198, 1199, 1200]) (by kernel_rfl)
    (by kernel_rfl) h0
  have h5 := (frameLocalSegment (H := f_ew V pe ++ Hc) rulesFrame (Gen.e5_run L g W) rfl
    (by kernel_rfl) (by rw [List.map_append, factsFrom_keys]; kernel_rfl)
    fun _ _ => w0SegFree _).seg c.1
  have hpc : d.site.pc = 1187 := by rw [hs]; rfl
  have pre := (h0'.weaken_start fun R (h : Holds R (Control.facts P L g w d ++ f_ew V pe)) => by
      obtain ⟨hc, hd⟩ := (holds_append _ _ _).mp h
      unfold Control.facts at hc
      rw [hpc] at hc
      exact (holds_append _ _ _).mpr ⟨holds_factsFrom_mono hc (by decide +kernel), hd⟩).comp
    (h5.weaken_start fun R (h : Holds R (factsFrom (Control.ctlLive 1189)
        (Control.valueOf P L g w d) ++ f_ew V pe)) => by
      obtain ⟨hc, hd⟩ := (holds_append _ _ _).mp h
      exact (holds_append _ _ _).mpr ⟨holds_lookupD (live := [482]) hd (by kernel_rfl),
        (holds_append _ _ _).mpr ⟨hd, holds_factsFrom_mono hc (by decide +kernel)⟩⟩)
  obtain ⟨q, hq⟩ : ∃ q, Gen.e5_v1189 W = .pred q := ⟨_, rfl⟩
  have hq' : predOf (Gen.e5_v1189 W) = q := by rw [hq]; rfl
  have h5f : Gen.e5_facts1 W = [(Regs.w0ZeroSum, .pred q), (2956, Gen.e5_v1190 W)] := by
    unfold Gen.e5_facts1; rw [hq]
  have hz : f_zj V pe = if q then Gen.e5_v1190 W else Gen.e6_v1196 W := by
    unfold f_zj; rw [hq']
  have hF : (120, Value.pred q) ∈ Gen.e5_facts1 W ++ (f_ew V pe ++ Hc) := by
    rw [h5f]; simp
  rw [h5f] at pre
  cases q
  · have hz' : f_zj V pe = Gen.e6_v1196 W := by rw [hz]; rfl
    have h6 := (frameLocalSegment (H := f_ew V pe ++ Hc) rulesFrame (Gen.e6_run L g W) rfl
      (by kernel_rfl) (by rw [List.map_append, factsFrom_keys]; kernel_rfl)
      fun _ _ => w0SegFree _).seg (c.2.1 hq')
    obtain ⟨n7, h7⟩ := facJoin (w := w) (g := g) hp d V pe (Gen.e6_v1196 W)
      (by rw [← hz']; exact c.2.2)
    refine ⟨_, pre.comp ((exactBranch false (mla_code% 1191)
      bra_rule noSegments.segFreePc (by rw [← h5f]; exact hF)).comp
      ((h6.weaken_start fun R h => ?_).comp
        ((h7.weaken_start fun R h => ?_).weaken_end fun R h => ?_)))⟩
    · obtain ⟨-, -, hr⟩ := h
      have hr' : Holds R (f_ew V pe ++ Hc) := hr
      exact (holds_append _ _ _).mpr ⟨holds_lookupD (live := [481, 482, 2880])
        ((holds_append _ _ _).mp hr').1 (by kernel_rfl), hr'⟩
    · obtain ⟨-, -, -, -, h2956, hr⟩ := h
      exact ⟨h2956, hr⟩
    · simpa only [f_fac, hz'] using h
  · have hz' : f_zj V pe = Gen.e5_v1190 W := by rw [hz]; rfl
    obtain ⟨n7, h7⟩ := facJoin (w := w) (g := g) hp d V pe (Gen.e5_v1190 W)
      (by rw [← hz']; exact c.2.2)
    refine ⟨_, pre.comp ((exactBranch true (mla_code% 1191)
      bra_rule noSegments.segFreePc (by rw [← h5f]; exact hF)).comp
      ((h7.weaken_start fun R h => ?_).weaken_end fun R h => ?_))⟩
    · obtain ⟨-, h2956, hr⟩ := h
      exact ⟨h2956, hr⟩
    · simpa only [f_fac, hz'] using h

/-- **The strict step at pc 1187** (the fence before the zero-sum test). -/
theorem sk_1187 (hp : Pre P L m) (d : D) (hs : d.c.site = .efa) (hok : d.ok = true)
    (hc : facCond (lookupD (f_car (scX L) d.b.m d.b.l d.b.mx d.b.sk)) d.b.pe) (e : Event) :
    (sites P L g w).StepFor d e := by
  refine skW_nx (pc := 1187) (pc' := 1201) (by rw [hs]; rfl) rfl
    (c' := { d.c with site := .old 0 }) (b' := d.b) (by rw [hs]; decide)
    (by rw [hs]; exact Shard2.code_tc_27)
    (fun {t e u} hf => by
      rw [hs] at hf
      exact tcPlainContinues (.inl rfl) hf) (by rw [hs]; decide) hok
    (fun e => by simp [Control.succ, hs]) (by simp [succOk, hs])
    (fun _ => by simp [record, hs]) (fun h => h)
    (fun h => by simp [Control.elems, h]) ?_ e
  have h := facWin (w := w) (g := g) hp d.c hs _ d.b.pe hc
  have e1 : wF (scX L) d.c.site d.b = f_ew (lookupD (f_car (scX L) d.b.m d.b.l d.b.mx d.b.sk))
      d.b.pe := by rw [hs]; rfl
  rw [e1]
  exact h

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: consistent
public section

/-! # The data steps of the set-up's two value sources

* `ds_103`: after the `setmaxnreg` (pc 103) the control code loads the scale word with the
  `ld.param` at pc 146 (`seg_ldp`, under `Pre`) into `%r9`; no later set-up instruction writes it,
  so every set-up site holds it (`reach_103`).
* `ds_200`: after the last-store arrival (pc 200) a site on the chain is the loop's first head
  (`bar0`), so the no-block test (pc 207, `%p74`) is false; the moves at pcs 208–210 make the
  scale's pair `%rd254` (`scPair`) and those at pcs 247–249 the statistics' initial words
  (`reach_200`). -/

/-! # The loop's entry without a block

When the thread has no block (`%r15 < 64`, `%p74`, pc 201) the code initializes the statistics
and the zero-maximum predicate (`%p138 = true`, pc 204) and jumps from pc 207 to the epilogue's
masked moves (pc 1150). The facts at the epilogue's first barrier are those of
the first run on the initial statistics (`f_exit`): the maximum is `-inf`, so the predicate holds
and the masked sum and maximum are `0` and `-inf`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof

noncomputable section

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- After the last-store arrival (pc 200) without a block: the epilogue's first barrier. -/
theorem reach_200e (c : Control.D) (x : BitVec 64) (sk : Value)
    (h74 : scmpi .lt .s (Control.r15 c.l0 c.l1) 64 = true) :
    LocalReach kernel Assumptions.all L g 201
      ((467, .bits 32 x) :: (2880, sk) :: Control.vF P L g w 200 c)
      (f_exit (lookupD (f_car x mI lI mxI sk))) := by
  refine deferredPathThenReach (q := 207)
    (G := [(Regs.w0NoBlock, .pred true), (Regs.w0EmptyMax, .pred true), (2950, mI), (2955, lI), (
            467, .bits 32 x),
      (2880, sk)]) ?_ ?_
  · have h : SegU kernel Assumptions.all L g 201
        ((467, .bits 32 x) :: (2880, sk) :: Control.vF P L g w 200 c) 207
        [(Regs.w0NoBlock, .pred (scmpi .lt .s (Control.r15 c.l0 c.l1) 64)), (Regs.w0EmptyMax, .pred
              true),
          (2950, mI), (2955, lI), (467, .bits 32 x), (2880, sk)] := by
      dsimp only [Control.vF, mI, lI]; ctl_seg
    rwa [h74] at h
  refine deferredPathThenReach (branchLocal true
      (codeTable_at Paths0.path_entry_50_ok (i := 6) rfl) bra_rule (w0SegFree 207)) ?_
  have hE : f_exit (lookupD (f_car x mI lI mxI sk)) =
      [(Regs.w0EmptyMax, .pred true), (481, w32 4286578688), (1727, w32 0), (2880, sk)] := by
    kernel_rfl
  rw [hE]
  refine deferredPathThenReach (q := 1154)
    (G := [(Regs.w0EmptyMax, .pred true), (481, w32 4286578688), (1727, w32 0), (2880, sk)]) ?_ ?_
  · ctl_seg
  · exact reachRegisterWindow rulesFrame (S := []) (by kernel_rfl) (fun _ _ => w0SegFree _)
      (by kernel_rfl) fun _ h => h

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64} {m0 : Mem0}

/-- After the `setmaxnreg` (pc 103): the scale word from the `ld.param` at pc 146. -/
theorem reach_103 (hp : Pre P L m0) (c : Control.D) :
    LocalReach kernel Assumptions.all L g 104 (Control.vF P L g w 103 c) (f_set (scX L) mxI) :=
  deferredPathThenReach (Control.stageSeg hp c)
    (deferredPathThenReach (SegU.of_seg (seg_ldp (off := 28) (x := scaleBits L) (n := 4) hp
      (codeTable_at Paths0.path_entry_35_ok (i := 42) rfl)
      (by decide) (by decide) (by decide) (by simp [p0fields])
      (mem_factsFrom_eq (by decide +kernel) rfl) (Control.fresh_live (by decide +kernel))))
    (reachRegisterWindow rulesFrame (S :=
        [147, 148, 149, 150, 151, 152, 153, 154, 155, 158, 159, 160,
        161, 162, 163, 164, 165, 166, 167, 170, 171, 172, 173, 174,
        175, 176, 177, 178, 179, 180, 183, 184, 185, 186, 187, 188,
        189, 190, 191, 192, 193, 194, 195, 196, 197, 1836, 1837,
        1838, 1839]) (by kernel_rfl) (fun _ _ => w0SegFree _) (by kernel_rfl)
      fun _ h => ⟨h.1, holds_mem h.2 (mem_factsFrom_eq (by decide +kernel) rfl), trivial⟩))

/-- After the last-store arrival (pc 200), on the way to the loop: the scale's pair and the
statistics' initial words. -/
theorem reach_200 (c : Control.D) (x : BitVec 64) (sk : Value)
    (h74 : scmpi .lt .s (Control.r15 c.l0 c.l1) 64 = false) :
    LocalReach kernel Assumptions.all L g 201
      ((467, .bits 32 x) :: (2880, sk) :: Control.vF P L g w 200 c) (f_car x mI lI mxI sk) := by
  refine deferredPathThenReach (q := 207)
    (G := [(Regs.w0NoBlock, .pred false), (467, .bits 32 x), (2880, sk)]) ?_ ?_
  · have h : SegU kernel Assumptions.all L g 201
        ((467, .bits 32 x) :: (2880, sk) :: Control.vF P L g w 200 c) 207
        [(Regs.w0NoBlock, .pred (scmpi .lt .s (Control.r15 c.l0 c.l1) 64)), (467, .bits 32 x),
          (2880, sk)] := by
      dsimp only [Control.vF]; ctl_seg
    rwa [h74] at h
  · refine deferredPathThenReach (branchLocal false
      (codeTable_at Paths0.path_entry_50_ok (i := 6) rfl) bra_rule (w0SegFree 207)) ?_
    refine deferredPathThenReach (q := 256) (G := f_car x mI lI mxI sk)
      (by dsimp only [f_car, mI, lI, mxI]; ctl_seg) ?_
    exact reachRegisterWindow rulesFrame (S := []) (by kernel_rfl) (fun _ _ => w0SegFree _)
      (by kernel_rfl) fun _ h => h

/-- A one-element site's start state after its event, from the control facts. -/
theorem at_ctl {d : D} {s : Site} {t : TState} (hs : d.c.site = s)
    (hat : (sites P L g w).AtD d t) (hi : (sites P L g w).inv d) (he : Control.elems s = 1) :
    At (PTX.next t) (s.pc + 1) (Control.vF P L g w s.pc d.c ++ dF L d) := by
  obtain ⟨hpc, hsb, ha, hf, hF⟩ := hat
  have h0 := el0 hs hi he
  refine ⟨?_, hsb.trans h0, ha.trans (by simp [Control.D.acc, h0]), hf, ?_⟩
  · show t.pc + 1 = _; rw [hpc, hs]
  · show Holds t.regs (factsFrom (Control.ctlLive s.pc) _ ++ _); rw [← hs]; exact hF

/-- **The `setmaxnreg`** (pc 103), the chain's first site. -/
theorem ds_103 (hp : Pre P L m0) : ∀ d : D, d.c.site = .smr →
    ValueStep (P := P) (w := w) L g d := by
  intro d hs
  refine nextDataSite (C := sites P L g w) (DataAt := fun d t => Holds t.regs (dF L d))
    (d := d) (op := .setMaxReg true 224)
    (by rw [pc_eq hs]; exact Wg0V5.acquireCode)
    (fun _ _ _ hf => by rw [pc_eq hs] at hf; exact Wg0V5.acquireNext hf) ?_
  intro hi e d' t hn hat
  obtain ⟨c', -, rfl⟩ := next_ctl hn
  have hrec : wF (scX L) .sink (record d.c e d.b) = f_set (scX L) mxI := by
    unfold record wF wcls wFc; rw [hs]
  refine fin_reach (s' := .sink) (by rw [hs]; nofun)
    (fun h => cls_mem (by unfold succOk at h; rw [hs] at h; exact h) (by decide))
    (fun _ => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := at_ctl hs hat hi rfl
      exact ⟨h1, h2, h3, h4, ((holds_append _ _ _).mp h5).1⟩)
    (fun _ _ => by rw [hrec]; exact reach_103 hp d.c)

/-- **The last-store arrival** (pc 200): on the chain, the loop's first head, or the
epilogue's first barrier when the thread has no block. -/
theorem ds_200 : ∀ d : D, d.c.site = .arrL → ValueStep (P := P) (w := w) L g d := by
  intro d hs
  refine nextDataSite (C := sites P L g w) (DataAt := fun d t => Holds t.regs (dF L d))
    (d := d)
    (op := .mbarArrive 938 0 (.imm 0) (.imm 1) false true .cta none)
    (by rw [pc_eq hs]; exact Wg0V5.arriveCode)
    (fun _ _ _ hf => by rw [pc_eq hs] at hf; exact Wg0V5.arriveNext hf) ?_
  intro hi e d' t hn hat
  obtain ⟨c', hc', rfl⟩ := next_ctl hn
  have hdF : (isStart d.c.site || d.ok) = true → Holds t.regs (f_set (scX L) d.b.sk) := fun h1 => by
    obtain ⟨-, -, -, -, hF⟩ := id hat
    have hd := ((holds_append _ _ _).mp hF).2
    have hok : d.ok = true := by rw [hs] at h1; simpa [isStart] using h1
    unfold dF at hd; rw [hok, hs] at hd; exact hd
  have hu : (isStart d.c.site || d.ok) = true → At (PTX.next t) (Site.arrL.pc + 1)
      ((467, .bits 32 (scX L)) :: (2880, d.b.sk) :: Control.vF P L g w 200 d.c) := fun h1 => by
    obtain ⟨h1', h2, h3, h4, h5⟩ := at_ctl hs hat hi rfl
    exact ⟨h1', h2, h3, h4, (hdF h1).1, (hdF h1).2.1, ((holds_append _ _ _).mp h5).1⟩
  have hc : c' = Control.loopEntry d.c := by
    simp only [Control.succ, hs, Option.some.injEq] at hc'; exact hc'.symm
  have hrec : record d.c e d.b = { d.b with m := mI, l := lI, mx := mxI } := by
    unfold record; rw [hs]
  cases h74 : scmpi .lt .s (Control.r15 d.c.l0 d.c.l1) 64
  · refine fin_reach (s' := .bar0) (by rw [hs]; nofun)
      (fun _ => congrArg wcls (by rw [hc]; simp [Control.loopEntry, h74])) hu (fun _ _ => ?_)
    rw [hrec]
    exact reach_200 d.c (scX L) d.b.sk h74
  · refine fin_reach (s' := .ebar0) (by rw [hs]; nofun)
      (fun _ => congrArg wcls (by rw [hc]; simp [Control.loopEntry, h74])) hu (fun _ _ => ?_)
    rw [hrec]
    exact reach_200e d.c (scX L) d.b.sk h74

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

/-! # The conditions of the rescale runs

`w0k_alpha`, `w0k_rs`: the factor's run (pcs 713-715) and the chunk `c`'s product run (pcs 718-813
and the like) are no fault for the words of a valid block: the factor is a number (`blk_alpha`) and
the loaded words are numbers. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Assumption PTX.Kernels.FlashMlaSparseDecodeH64.Proof
  PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

noncomputable section

/-- The condition of rescale chunk `c`'s run. -/
@[expose]
def RsCond (c : Fin 4) (V : Nat → Value) : Prop :=
  match c with
  | 0 => rs0_cond V
  | 1 => rs1_cond V
  | 2 => rs2_cond V
  | 3 => rs3_cond V

theorem rsCond_vals (c : Fin 4) {V : Nat → Value} {x : Nat → ℝ} {s : ℝ}
    (hX : ∀ j < 64, OkF (V (1199 + 129 * c.val + j)) (x j))
    (hs0 : valFloat .f32 (splitValue 64 (V 3312)).1 = .ok s)
    (hs1 : valFloat .f32 (splitValue 64 (V 3312)).2 = .ok s) : RsCond c V := by
  fin_cases c
  · exact (rs0_vals (V := V) hX hs0 hs1).1
  · exact (rs1_vals (V := V) hX hs0 hs1).1
  · exact (rs2_vals (V := V) hX hs0 hs1).1
  · exact (rs3_vals (V := V) hX hs0 hs1).1

/-- **The factor's run** is no fault for a valid block. -/
theorem w0k_alpha {sc : ℝ} {w : W0Words} {x : BitVec 64} (hx : Rd (.bits 32 x) (sc : EReal))
    {b : Blk} (hb : BlkIs b w) (hvt : b.vt = true → W0Ok sc w) {mR lR : ℝ}
    (hm : Rd b.m (mR : EReal)) (hl : Rd b.l (lR : EReal)) {r0 : EReal} (hmx : Rd b.mx r0) :
    alpha_cond (lookupD (f_a0 x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2)
      (b.pw 3) (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm b.vt)) := by
  obtain ⟨s, hform, hA⟩ := blk_alpha hx hb hvt hm hl hmx
  exact alpha_cond_of_reads _ hA hform (by simp [f_a0, blkA, lookupD])

/-- **The product run of chunk `c`** is no fault when the loaded words are numbers. -/
theorem w0k_rs {sc : ℝ} {w : W0Words} {x : BitVec 64} (hx : Rd (.bits 32 x) (sc : EReal))
    {b : Blk} (hb : BlkIs b w) (hvt : b.vt = true → W0Ok sc w) {mR lR : ℝ}
    (hm : Rd b.m (mR : EReal)) (hl : Rd b.l (lR : EReal)) {r0 : EReal} (hmx : Rd b.mx r0)
    (c : Fin 4) (ho : b.o.length = 64) (hO : ∀ v ∈ b.o, ∃ r : ℝ, OkF v r) :
    RsCond c (lookupD (wF x (.rldw c) b)) := by
  obtain ⟨y, s, hX, h0, h1⟩ := rs_inputs hx hb hvt hm hl hmx c ho hO
  exact rsCond_vals c hX h0 h1


private theorem rescaleFramed (c : Fin 4) (L : Launch) (g : Nat) (x : BitVec 64) (b : Blk) :
    let F := wF x (.rldw c) b
    let H := wF x (.rld c) b
    let V := lookupD F
    SegD kernel Assumptions.all L g 96 ((Site.rldw c).pc + 1)
      (factsFrom (oRegs c.val ++ [RescaleChunk.factor]) V ++ H) (Site.rst c).pc
      (wF x (.rst c) b) (RsCond c V) := by
  dsimp only
  let V := lookupD (wF x (.rldw c) b)
  let start := (Site.rldw c).pc + 1
  let path := (kernel.code.drop start).take 96
  have hrun : SegD kernel Assumptions.all L g 96 start
      (factsFrom (oRegs c.val ++ [RescaleChunk.factor]) V) (Site.rst c).pc
      (rsF c V) (RsCond c V) := by
    fin_cases c
    · exact rs0_run L g V
    · exact rs1_run L g V
    · exact rs2_run L g V
    · exact rs3_run L g V
  have hlen : path.length = 96 := by fin_cases c <;> kernel_rfl
  have hdata : checkLinearFrame path ((wF x (.rld c) b).map Prod.fst) = true := by
    rw [wF_rld_keys]
    fin_cases c <;> kernel_rfl
  rw [wF_rst]
  exact frameLocalSegment rulesFrame hrun rfl hlen hdata (fun _ _ => w0SegFree _)

private theorem rescaleInput (c : Fin 4) (x : BitVec 64) (b : Blk) (R : Nat → Option Value) :
    let F := wF x (.rldw c) b
    Holds R F →
      Holds R (factsFrom (oRegs c.val ++ [RescaleChunk.factor]) (lookupD F) ++
        wF x (.rld c) b) := by
  intro F hF
  have hread : (oRegs c.val ++ [RescaleChunk.factor]).all
      (fun r => (F.map Prod.fst).contains r) = true := by fin_cases c <;> kernel_rfl
  have hF' : Holds R (wF x (.rldw c) b) := hF
  rw [wF_rldw] at hF'
  have hsplit := (holds_append _ _ _).mp hF'
  exact (holds_append _ _ _).mpr ⟨holds_lookupD hF hread, hsplit.1⟩

/-- Close a strict accumulator rescale run over the live control facts of its destination. -/
theorem rescaleWindow (c : Fin 4) (L : Launch) (g : Nat) (x : BitVec 64) (b : Blk)
    (Hc Hc' : List (Nat × Value))
    (hk : Hc'.map Prod.fst = Control.ctlLive (Site.rst c).pc)
    (hsub : ∀ R, Holds R Hc → Holds R Hc')
    (hc : RsCond c (lookupD (wF x (.rldw c) b))) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.rldw c).pc + 1)
      (Hc ++ wF x (.rldw c) b) (Site.rst c).pc (Hc' ++ wF x (.rst c) b) := by
  let path := (kernel.code.drop ((Site.rldw c).pc + 1)).take 96
  have hlen : path.length = 96 := by fin_cases c <;> kernel_rfl
  have hctl : checkLinearFrame path (Hc'.map Prod.fst) = true := by
    rw [hk]
    fin_cases c <;> kernel_rfl
  exact windowS_close
    (frameLocalSegment (H := Hc') rulesFrame (rescaleFramed c L g x b) rfl hlen hctl
      (fun _ _ => w0SegFree _))
    hc (fun R h => rescaleInput c x b R (windowS_snd h)) hsub (fun _ h => h)

/-- Follow the certified rescale run, allowing a failed numeric condition to terminate in UB. -/
private theorem reachRescale (c : Fin 4) (L : Launch) (g : Nat) (x : BitVec 64) (b : Blk) :
    LocalReach kernel Assumptions.all L g ((Site.rldw c).pc + 1)
      (wF x (.rldw c) b) (wF x (.rst c) b) := by
  have h := rescaleFramed c L g x b
  refine LocalReach.weaken_start ?_ (rescaleInput c x b)
  fin_cases c
  · exact pathToEvent h Shard1.code_tc_12 trivial rfl (fun _ _ h => h)
  · exact pathToEvent h Shard1.code_tc_16 trivial rfl (fun _ _ h => h)
  · exact pathToEvent h Shard1.code_tc_20 trivial rfl (fun _ _ h => h)
  · exact pathToEvent h Shard2.code_tc_24 trivial rfl (fun _ _ h => h)

private theorem rescaleLoadWaitCode (c : Fin 4) :
    kernel.code[(Site.rldw c).pc]? = some ⟨none, .tcWaitLd⟩ := by
  fin_cases c
  · exact Shard1.code_tc_11
  · exact Shard1.code_tc_15
  · exact Shard1.code_tc_19
  · exact Shard1.code_tc_23

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- The tolerant load wait follows the same certified run for the selected chunk. -/
theorem rescaleLoadWaitStep (c : Fin 4) (d : D) (hs : d.c.site = .rldw c) :
    ValueStep (P := P) (w := w) L g d := by
  refine @ds_nx P L g w d (.rldw c) (.rst c) _ hs (by intro h; cases h)
    (rescaleLoadWaitCode c) (fun _ _ _ hf => tcPlainContinues (.inr (.inr rfl)) hf) rfl
    (fun c' h => congrArg wcls (by simpa [succOk, hs] using h)) (by intro h; cases h) ?_
  intro e
  rw [show record d.c e d.b = d.b by simp [record, hs]]
  exact reachRescale c L g (scX L) d.b

/-- Each load wait takes the same strict rescale step for its chosen chunk. -/
theorem rescaleStepFor (c : Fin 4) (d : D) (hs : d.c.site = .rldw c)
    (hok : d.ok = true) (hc : RsCond c (lookupD (wF (scX L) (.rldw c) d.b))) (e : Event) :
    (sites P L g w).StepFor d e := by
  let c' : Control.D := { d.c with site := .rst c }
  intro t u
  refine skW_nx (P := P) (L := L) (g := g) (w := w)
    (pc := (Site.rldw c).pc) (pc' := (Site.rst c).pc) (by rw [hs]) rfl
    (c' := c') (b' := d.b) (by rw [hs]; simp) (by rw [hs]; exact rescaleLoadWaitCode c)
    (fun h => by rw [hs] at h; exact tcPlainContinues (.inr (.inr rfl)) h)
    (by rw [hs]; rfl) hok (fun e => by simp [Control.succ, hs, c']) (by simp [succOk, hs, c'])
    (fun _ => by simp [record, hs]) (fun h => h)
    (fun h => by simp [Control.elems, c', h]) ?_ e (t := t) (u := u)
  have h := rescaleWindow c L g (scX L) d.b (Control.facts P L g w d.c) (Control.facts P L g w c')
    (facts_keys rfl) (facts_sub rfl (by
      show ∀ r ∈ Control.ctlLive (Site.rst c).pc, r ∈ Control.ctlLive d.c.site.pc
      rw [hs]
      fin_cases c <;> decide +kernel)) hc
  rw [hs]
  exact h

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: consistent
public section

/-! # The data step of the softmax-ready arrival

At the arrival (`arrS`, pc 1122) the block ends: the block's end values (`%r2492`, `%r2497`,
`%r2427`: the running maximum, sum and true maximum) become the carried statistics of the next
block (`dataNext`), the chain's flag is kept, and the next block's head (`bar0`) has the facts
`f_car` of them (`reachS_1122`). -/

/-! # The loop's exit: the control segment from pc 1123 to the epilogue's first run

At the last block (`%r2426 = 0`, the counter the control machine holds as `cnt = 0` when its
`arrS` step leaves for `ebar0`) the rings' advance is skipped (the branch at pc 1124 on `%p113`
goes to pc 1143), the counters advance (`%r2426 = 1`, `%r2425 + 1`) and the branch at pc 1146 on
`%p117` (`%r2426 ≠ 1`, false) falls through to the epilogue's first run (pc 1147). The segment
keeps the ring parity `%rs313` (id 452), which that run reads. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof

noncomputable section

set_option maxRecDepth 100000

variable {L : Launch} {g : Nat}

/-- **The exit's control segment**: the parity survives to pc 1147. -/
theorem exitSeg (cnt bi ps : BitVec 64) (hz : scmpi .eq .b cnt 0 = true)
    (hb : scmpi .ne .b (addi cnt 1) 1 = false) :
    SegU kernel Assumptions.all L g 1123
      [(2884, w32 cnt), (2883, w32 bi), (452, .bits 16 ps)]
      1147 [(452, .bits 16 ps)] := by
  refine SegU.comp (b := 1124)
      (G := [(Regs.w0FirstBlock, .pred (scmpi .eq .b cnt 0)), (2883, w32 bi),
    (452, .bits 16 ps), (2884, w32 cnt)]) (by ctl_seg) ?_
  rw [hz]
  refine SegU.comp (branchLocal true (mla_code% 1124) bra_rule noSegments.segFreePc) ?_
  refine SegU.comp (b := 1146) (G := [(Regs.w0MoreBlocks, .pred (scmpi .ne .b (addi cnt 1) 1)),
    (452, .bits 16 ps)]) (by ctl_seg) ?_
  rw [hb]
  exact branchLocal false (mla_code% 1146) bra_rule noSegments.segFreePc


/-- The reach from pc 1123 to pc 1154 from the carried facts. -/
theorem reach_exit_core (x : BitVec 64) (V : Nat → Value) (cnt bi ps : BitVec 64)
    (hz : scmpi .eq .b cnt 0 = true) (hb : scmpi .ne .b (addi cnt 1) 1 = false) :
    LocalReach kernel Assumptions.all L g 1123
      ([(2884, w32 cnt), (2883, w32 bi), (452, .bits 16 ps)] ++
        f_car x (V 2950) (V 2955) (V 2885) (V 2880)) (f_exit V) := by
  let W : Nat → Value :=
    lookupD ([(452, .bits 16 ps)] ++ f_car x (V 2950) (V 2955) (V 2885) (V 2880))
  have hW : Gen.e1_facts1 W = Gen.e1_facts1 V := rfl
  refine deferredPathThenReach (q := 1147) (G := [(452, .bits 16 ps)] ++
      f_car x (V 2950) (V 2955) (V 2885) (V 2880))
      (frameDeferredPath rulesFrame (S :=
      [253, 254, 255, 1123, 1124, 1125, 1126, 1127, 1128, 1129, 1130, 1131, 1132, 1133, 1134,
      1135, 1136, 1137, 1138, 1139, 1140, 1141, 1142, 1143, 1144, 1145, 1146, 1147, 1148, 1149,
      1150, 1151, 1152, 1153]) (exitSeg cnt bi ps hz hb)
      (by kernel_rfl) (fun _ _ => w0SegFree _) (by kernel_rfl)) ?_
  refine LocalReach.weaken_start (F := Gen.e1_facts0 W ++ [(2880, V 2880)]) (pathToEvent
    (frameLocalSegment (H := [(2880, V 2880)]) rulesFrame (Gen.e1_run L g W) rfl (by kernel_rfl)
      (by kernel_rfl) fun _ _ => w0SegFree _)
    Shard2.code_bar_4 trivial rfl fun _ _ h => ?_) fun _ h => ?_
  · unfold f_exit
    rw [← hW]
    exact h
  · exact (holds_append _ _ _).mpr ⟨holds_lookupD (live := [452, 2885, 2950, 2955]) h
      (by kernel_rfl), holds_lookupD (live := [2880]) h (by kernel_rfl)⟩

/-- **The reach from pc 1123 to the epilogue's first barrier** at the last block: the first run
of the epilogue (pcs 1147-1153) from the block's end facts. -/
theorem reach_exit (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) (pm : Value) (vt : Bool) (cnt bi ps : BitVec 64)
    (hz : scmpi .eq .b cnt 0 = true) (hb : scmpi .ne .b (addi cnt 1) 1 = false) :
    LocalReach kernel Assumptions.all L g 1123
      ([(2884, w32 cnt), (2883, w32 bi), (452, .bits 16 ps)] ++
        (f_fin x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt))
      (f_exit (lookupD (f_fin x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt))) :=
  LocalReach.weaken_start (reach_exit_core x _ cnt bi ps hz hb) fun _ h =>
    (holds_append _ _ _).mpr ⟨((holds_append _ _ _).mp h).1,
      holds_lookupD (live := [467, 3243, 2950, 2955, 2885, 2880]) ((holds_append _ _ _).mp h).2
        (by kernel_rfl)⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- After the softmax-ready arrival (pc 1122): the next block's head's facts. -/
private theorem reachS_1122 (L : Launch) (g : Nat) (x : BitVec 64) (m l mx sk : Value)
    (lo hi : List Value)
    (mw : Value) (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) (pm : Value) (vt : Bool) :
    StopFacts kernel Assumptions.all L g 1123
        ((f_fin x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt))
      (f_car x
        (lookupD ((f_fin x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt)) 2950)
        (lookupD ((f_fin x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt)) 2955)
        (lookupD ((f_fin x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt)) 2885)
        (lookupD ((f_fin x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt)) 2880)) :=
  stopFacts_of_frame rulesFrame (S :=
      [253, 254, 255, 1123, 1124, 1125, 1126, 1127, 1128, 1129, 1130,
      1131, 1132, 1133, 1134, 1135, 1136, 1137, 1138, 1139, 1140,
      1141, 1142, 1143, 1144, 1145, 1146, 1147, 1148, 1149, 1150,
      1151, 1152, 1153]) (by kernel_rfl)
    (fun _ _ => w0SegFree _) (by kernel_rfl) fun _ h =>
    by
      have h' := holds_lookupD (live :=
      [467, 3243, 2950, 2955, 2885, 2880]) h
        (by kernel_rfl)
      exact h'

/-- After the arrival the control state is the next block's head or the epilogue's start. -/
theorem arrS_site {d : D} {e : Event} {c' : Control.D} (hs : d.c.site = .arrS)
    (h : Control.succ P L g w d.c e = some (some c')) : c'.site = .bar0 ∨ c'.site = .ebar0 := by
  simp only [Control.succ, hs] at h
  split at h
  · cases h; exact .inl rfl
  · cases h; exact .inr rfl

/-- Leaving for the epilogue means the block was the last: the counter is zero. -/
theorem exit_cnt {d : D} {e : Event} {c' : Control.D} (hs : d.c.site = .arrS)
    (h : Control.succ P L g w d.c e = some (some c')) (hb : c'.site = .ebar0) :
    scmpi .eq .b d.c.cnt 0 = true ∧ scmpi .ne .b (addi d.c.cnt 1) 1 = false := by
  simp only [Control.succ, hs] at h
  have hadv : (Control.advance d.c).cnt = addi d.c.cnt 1 := by
    unfold Control.advance; split <;> rfl
  rw [hadv] at h
  split at h
  · cases h; cases hb
  · rename_i hne
    have hne' : scmpi .ne .b (addi d.c.cnt 1) 1 = false := by simpa using hne
    refine ⟨?_, hne'⟩
    simp only [scmpi, addi, r32, i32, PTX.compare, truncBits] at hne' ⊢
    simp at hne' ⊢
    omega

/-- **The softmax-ready arrival** (pc 1122): the facts of the next block's head from the
block's end facts, and at the last block those of the epilogue's first barrier. -/
theorem ds_1122 : ∀ d : D, d.c.site = (.arrS) → ValueStep (P := P) (w := w) L g d := by
  intro d hs
  refine nextDataSite (C := sites P L g w) (DataAt := fun d t => Holds t.regs (dF L d))
    (by rw [pc_eq hs]; exact (mla_code% 1122))
    (by rw [pc_eq hs]; exact fun _ _ _ hf => mbarArriveContinues hf) ?_
  intro hi e d' t hn hat
  obtain ⟨c', hc', rfl⟩ := next_ctl hn
  cases hok : d.ok with
  | false =>
    refine .inl fun _ _ _ => ?_
    simp only [dF, dataNext, hs, hok]
    trivial
  | true =>
    obtain ⟨hp, hsb, ha, hf, hF⟩ := at_site (s := .arrS) hs hat (el0 hs hi rfl)
      (by rw [hok, Bool.or_true]) (fun h => by cases h)
    have hat' : At (PTX.next t) 1123 (wF (scX L) .arrS d.b) :=
      ⟨by simp only [PTX.next]; rw [hp]; rfl, hsb, ha, hf, hF⟩
    rcases arrS_site hs hc' with hb | hb
    · refine .inl fun t' hr hs' => ?_
      have h' := reachS_1122 L g (scX L) d.b.m d.b.l d.b.mx d.b.sk d.b.lo d.b.hi d.b.mw
        (d.b.pw 0) (d.b.pw 1) (d.b.pw 2) (d.b.pw 3) (d.b.pw 4) (d.b.pw 5) (d.b.pw 6) (d.b.pw 7)
        d.b.pm d.b.vt _ hat' t' hr hs'
      simp only [dF, dataNext, hs, hok, ite_true]
      rw [hb]; exact h'
    · obtain ⟨hz, hnz⟩ := exit_cnt hs hc' hb
      have hctl : Holds t.regs (factsFrom (Control.ctlLive 1122)
          (Control.valueOf P L g w d.c)) := by
        obtain ⟨-, -, -, -, hAll⟩ := id hat
        have h0 := ((holds_append _ _ _).mp hAll).1
        change Holds t.regs (factsFrom (Control.ctlLive d.c.site.pc) _) at h0
        rw [hs] at h0
        exact h0
      have hc3 : Holds t.regs [(2884, w32 d.c.cnt), (2883, w32 d.c.bi),
          (452, .bits 16 d.c.ps)] :=
        holds_lookupD (live := [2884, 2883, 452]) hctl (by kernel_rfl)
      have hat'' : At (PTX.next t) 1123 ([(2884, w32 d.c.cnt), (2883, w32 d.c.bi),
          (452, .bits 16 d.c.ps)] ++ wF (scX L) .arrS d.b) :=
        ⟨hat'.1, hsb, ha, hf, (holds_append _ _ _).mpr ⟨hc3, hF⟩⟩
      refine (reach_exit (scX L) d.b.m d.b.l d.b.mx d.b.sk d.b.lo d.b.hi d.b.mw (d.b.pw 0)
        (d.b.pw 1) (d.b.pw 2) (d.b.pw 3) (d.b.pw 4) (d.b.pw 5) (d.b.pw 6) (d.b.pw 7) d.b.pm
        d.b.vt d.c.cnt d.c.bi d.c.ps hz hnz _ hat'').imp_left fun h t' hr hs' => ?_
      have h' := h t' hr hs'
      simp only [dF, dataNext, hs, hok, ite_true]
      rw [hb]; exact h'

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

/-! # The strict step of the rescale vote (pc 578)

The vote's result `r` is the event's; the window after it (`voteWinS`) runs under the conditions of
the factor's run (a clear vote) and of the P run, taken at the result. The control facts of the
site after the vote are the site's, with the vote's register (`%p1`) the result. -/

/-! # The strict window after the rescale vote (pcs 579 to 704)

Over the data facts alone: the moved factor and the negated vote (pcs 579-580, an exact control
piece), the branch at pc 581, the factor's run on the arm of a clear vote (`vt_run`), and the
P run to the first P store (`Gen.pw_run`). The control facts are framed over it by the caller. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section
set_option maxRecDepth 100000

/-- The P run (pc 586 to the first P store), exact under its condition. -/
theorem joinS (L : Launch) (g : Nat) (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value)
    (mw : Value) (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) (pm : Value) (vt : Bool)
    (c : Gen.pw_cond (lookupD (f_join x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt))) :
    ∃ n, Seg kernel Assumptions.all L g n 586
      (f_join x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt) 704
      (f_ost x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt) :=
  ⟨_, ((frameLocalSegment (H := factsFrom
      [2950, 2951, 2885, 467, 3243, 2880]
      (lookupD (f_join x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt))) rulesFrame
      (Gen.pw_run L g (lookupD (f_join x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt)))
      rfl (by kernel_rfl) (by kernel_rfl)
      fun _ _ => w0SegFree _).seg c).weaken_start
    (fun _ h => (holds_append _ _ _).mpr ⟨holds_lookupD (live :=
      [2950, 2951, 2955, 3242, 3243, 3247, 3252, 3256, 3260, 3264,
      3268, 3272, 3276, 3280, 3284, 3288, 3292, 3296, 3300, 3304])
      h (by kernel_rfl),
      holds_lookupD (live :=
      [2950, 2951, 2885, 467, 3243, 2880])
      h (by kernel_rfl)⟩)⟩

/-- The window after the vote's result `r`, from the facts of the site and the result to the
first P store, under the conditions of the two runs; it keeps the negated vote (`%p110`). -/
theorem voteWinS (L : Launch) (g : Nat) (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value)
    (mw : Value) (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) (pm : Value) (r : Bool)
    (c1 : r = true → vt_cond (lookupD (f_vh x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm)))
    (c2 : Gen.pw_cond (lookupD (f_join x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm r))) :
    ∃ n, Seg kernel Assumptions.all L g n 579
      ((1, .pred r) :: f_vote x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm) 704
      (f_ost x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm r ++
          [(Regs.w0VoteFalse, .pred (!r))]) := by
  have h1 := prepareVote (L := L) (g := g) r
    (F := factsFrom
      [109, 479, 1112, 2885, 3300, 3304, 3292, 3296, 3284, 3288,
        3276, 3280, 3268, 3272, 3260, 3264, 3252, 3256, 3242, 3247,
        467, 3243, 2950, 2955, 2880]
      (lookupD (f_vote x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm)))
    (by simp [factsFrom]) (by simp [factsFrom])
  obtain ⟨n3, h3⟩ := joinS L g x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm r c2
  have h0 := h1.weaken_start (F' := (1, .pred r) ::
      f_vote x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm) fun _ h =>
      (⟨h.1, holds_lookupD (live :=
      [109, 479, 1112, 2885, 3300, 3304, 3292, 3296, 3284, 3288,
      3276, 3280, 3268, 3272, 3260, 3264, 3252, 3256, 3242, 3247,
      467, 3243, 2950, 2955, 2880]) h.2 (by kernel_rfl)⟩)
  have hs : ∀ R, Holds R
      ((Regs.w0VoteFalse, .pred (!r)) :: f_vh x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7
      pm ) → Holds R (f_vh x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm ++
          [(Regs.w0VoteFalse, .pred (!r))]) :=
    fun _ h => (holds_append _ _ _).mpr ⟨h.2, ⟨h.1, trivial⟩⟩
  cases r
  · have h4 := Control.frameControl (H := [(110, Value.pred (!false))])
      (S := List.range' 586 118)
      (by kernel_rfl) (by kernel_rfl)
      (h3.weaken_start (F' := f_vh x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm) fun _ h =>
      (holds_append _ _ _).mpr ⟨holds_lookupD (live := [2950, 2951]) h (by kernel_rfl),
      holds_lookupD (live :=
      [2885, 3300, 3304, 3292, 3296, 3284, 3288, 3276, 3280, 3268,
      3272, 3260, 3264, 3252, 3256, 3242, 3247, 467, 3243, 2955,
      2880]) h (by kernel_rfl)⟩)
    exact ⟨2 + (1 + _), h0.comp ((exactBranch true Wg0V5.voteBranchCode
      bra_rule noSegments.segFreePc (by simp)).comp
      (h4.weaken_start hs))⟩
  · have hv := c1 rfl
    obtain ⟨n2, h2⟩ : ∃ n, Seg kernel Assumptions.all L g n 582
        (f_vh x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm) 586
        (f_join x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm true) :=
      ⟨_, ((frameLocalSegment (H := factsFrom
      [2885, 3300, 3304, 3292, 3296, 3284, 3288, 3276, 3280, 3268,
      3272, 3260, 3264, 3252, 3256, 3242, 3247, 467, 3243, 2955,
      2880]
      (lookupD (f_vh x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm))) rulesFrame
      (vt_run L g (lookupD (f_vh x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm)))
      rfl (by kernel_rfl) (by kernel_rfl)
      fun _ _ => w0SegFree _).seg hv).weaken_start fun _ h =>
        (holds_append _ _ _).mpr ⟨holds_lookupD (live := [479, 2950]) h (by kernel_rfl),
        holds_lookupD (live :=
      [2885, 3300, 3304, 3292, 3296, 3284, 3288, 3276, 3280, 3268,
      3272, 3260, 3264, 3252, 3256, 3242, 3247, 467, 3243, 2955,
      2880]) h (by kernel_rfl)⟩⟩
    have h4 := Control.frameControl (H := [(110, Value.pred (!true))])
      (S := List.range' 582 122)
      (by kernel_rfl) (by kernel_rfl) (h2.comp h3)
    exact ⟨2 + (1 + _), h0.comp ((exactBranch false Wg0V5.voteBranchCode
      bra_rule noSegments.segFreePc (by simp)).comp
      (h4.weaken_start hs))⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- The conditions of the window after a vote whose result is `r`. -/
@[expose]
def voteCond (x : BitVec 64) (b : Blk) (r : Bool) : Prop :=
  (r = true → vt_cond (lookupD (f_vh x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1)
    (b.pw 2) (b.pw 3) (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm))) ∧
  Gen.pw_cond (lookupD (f_join x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1)
    (b.pw 2) (b.pw 3) (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm r))

/-- The value table of the state after the vote differs from the state's in the vote's registers
only. -/
theorem valueOf_vote (d : Control.D) (r : Bool) {q : Nat} (h1 : q ≠ 1) (h2 : q ≠ 110) :
    Control.valueOf P L g w { d with site := .ost 0, el := 0, vt := r } q =
      Control.valueOf P L g w d q := by
  simp only [Control.valueOf, Control.values, Control.valuesLen, List.cons_append,
    List.nil_append, List.lookup]
  simp only [beq_false_of_ne h1, beq_false_of_ne h2]
  rfl

/-- The control facts of the site after the vote, but for the negated vote, are held by those of
the vote's site. -/
theorem facts_vote (d : Control.D) (hs : d.site = .vote) (r : Bool) :
    ∀ R, Holds R (Control.facts P L g w d) →
      Holds R (factsFrom ((Control.ctlLive (Site.ost 0).pc).erase 110)
        (Control.valueOf P L g w { d with site := .ost 0, el := 0, vt := r })) := by
  intro R h
  refine holds_of_pointwise fun q hq => ?_
  have hq1 : q ≠ 1 := by
    have : ∀ q ∈ (Control.ctlLive (Site.ost 0).pc).erase 110, q ≠ 1 := by decide +kernel
    exact this q hq
  have hq110 : q ≠ 110 := by
    have : ∀ q ∈ (Control.ctlLive (Site.ost 0).pc).erase 110, q ≠ 110 := by decide +kernel
    exact this q hq
  have hl : ∀ q ∈ (Control.ctlLive (Site.ost 0).pc).erase 110,
      q ∈ Control.ctlLive Site.vote.pc := by decide +kernel
  have hq' : q ∈ Control.ctlLive d.site.pc := by rw [hs]; exact hl q hq
  rw [valueOf_vote (P := P) (L := L) (g := g) (w := w) d r hq1 hq110]
  exact holds_mem h (mem_factsFrom hq')

/-- The window after the vote, from the facts of the site and the result to those of the first
P store. -/
theorem voteWin (d : Control.D) (hs : d.site = .vote) (b : Blk) (r : Bool)
    (hc : voteCond (scX L) b r) :
    ∃ n, Seg kernel Assumptions.all L g n 579
      ((1, .pred r) :: (Control.facts P L g w d ++ wF (scX L) .vote b)) 704
      (Control.facts P L g w { d with site := .ost 0, el := 0, vt := r } ++
        wF (scX L) (.ost 0) { b with vt := r }) := by
  obtain ⟨n, h⟩ := voteWinS L g (scX L) b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1)
    (b.pw 2) (b.pw 3) (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm r hc.1 hc.2
  have h3 := Control.frameControl (H := factsFrom ((Control.ctlLive (Site.ost 0).pc).erase 110)
    (Control.valueOf P L g w { d with site := .ost 0, el := 0, vt := r }))
    (S := List.range' 579 125)
    (by rw [factsFrom_keys]; kernel_rfl) (by kernel_rfl) h
  refine ⟨n, (h3.weaken_start fun R hR => ?_).weaken_end fun R hR => ?_⟩
  · have h2 := (holds_append _ _ _).mp hR.2
    exact (holds_append _ _ _).mpr ⟨⟨hR.1, h2.2⟩, facts_vote d hs r R h2.1⟩
  · rw [holds_append, holds_append] at hR
    obtain ⟨⟨hw, h110⟩, hc'⟩ := hR
    have h4 := facts_of_erase (P := P) (L := L) (g := g) (w := w)
      (c := { d with site := .ost 0, el := 0, vt := r }) (r := 110) (R := R)
      (by show 110 ∈ Control.ctlLive (Site.ost 0).pc; decide +kernel) (by exact h110.1) hc'
    exact (holds_append _ _ _).mpr ⟨h4, hw⟩

/-- **The strict step at pc 578** (the rescale vote), for an event whose result satisfies the
window's conditions. -/
theorem sk_578 (d : D) (hs : d.c.site = .vote) (hok : d.ok = true) (e : Event)
    (hcd : ∀ m p r, e.kind = .voteMode .any m p r → voteCond (scX L) d.b r) :
    (sites P L g w).StepFor d e := by
  intro t u ins hat hi hc hf
  have hpc : d.c.site.pc = 578 := by rw [hs]; rfl
  change kernel.code[d.c.site.pc]? = some ins at hc
  change Fires d.c.site.pc (eventTmpl Assumptions.all L g t ins.op) e (some u) at hf
  rw [hpc] at hc hf
  obtain ⟨mask, p, r, he, rfl⟩ := Wg0V5.voteNext hc hf
  have hcr := hcd mask p r (congrArg Event.kind he)
  subst e
  let c' : Control.D := { d.c with site := .ost 0, el := 0, vt := r }
  let d' : D := ⟨c', { d.b with vt := r }, d.hist, true⟩
  have hnext : (sites P L g w).next d ⟨578, .voteMode .any mask p r⟩ = some (some d') := by
    show (Control.succ P L g w d.c _).map _ = _
    rw [show Control.succ P L g w d.c ⟨578, .voteMode .any mask p r⟩ = some (some c') by
      simp [Control.succ, hs, c']]
    show some (some (dataNext L d c' _)) = _
    rw [next_on (b' := { d.b with vt := r }) (by rw [hs]; decide) hok (by simp [succOk, hs, c'])
      (by simp [record, hs])]
  have hoff : 1 ∉ (stateFacts P L g w d).map Prod.fst := by
    rw [facts_ok hok, hs, List.map_append, List.mem_append, facts_keys hpc]
    intro h
    rcases h with h | h
    · exact absurd h (by decide +kernel)
    · obtain ⟨q, hq, hq1⟩ := List.mem_map.mp h
      exact hoff_of (F := wF (scX L) .vote d.b) (ds := [1]) (by kernel_rfl) q hq (by simp [hq1])
  have he0 : d.c.el = 0 := el0_of_one (by rw [hs]; rfl) hi
  have hAt : At t d.c.site.pc (stateFacts P L g w d) :=
    ⟨hat.1, hat.2.1.trans he0, hat.2.2.1.trans (by simp [Control.D.acc, he0]),
      hat.2.2.2.1, hat.2.2.2.2⟩
  have hu := At.set (r := 1) (v := .pred r) hAt
    (fun q hq h => hoff (h ▸ List.mem_map_of_mem hq))
  have hl : ∃ n, Seg kernel Assumptions.all L g n (d.c.site.pc + 1)
      ((1, .pred r) :: stateFacts P L g w d) c'.site.pc (stateFacts P L g w d') := by
    obtain ⟨n, h⟩ := voteWin (P := P) (L := L) (g := g) (w := w) d.c hs d.b r hcr
    refine ⟨n, ?_⟩
    show Seg _ _ _ _ _ (d.c.site.pc + 1) _ c'.site.pc _
    have hw : wF (scX L) d.c.site d.b = wF (scX L) .vote d.b := by rw [hs]
    rw [hpc, facts_ok hok, facts_next, hw]
    exact h
  obtain ⟨v, hv⟩ := strictPathTo (C := sites P L g w) (d := d) (dn := d') hnext hu
    (fun _ h => h) (Control.elems_pos _) hl
  exact .inl (.inr ⟨d', v, hv⟩)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

/-! # Conditions of the peer packs

A peer pack (`pk394` to `pk464`) widens four half words (`extE`), shifts two of them up
(`upperE`), merges them in pairs (`mergeE`) and packs the two pairs into a 128-bit word. With
every half word a `halfB` word (an `f32` or a 32-bit pattern) no step is a fault. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Assumption PTX.Kernels.FlashMlaSparseDecodeH64
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0 PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

noncomputable section

abbrev PkZ : Value := PTX.Kernels.FlashMlaSparseDecodeH64.Assumptions.peerPackZero


/-- A half word of the peer pack. -/
@[expose]
def PkExt (x : Value) : Value := okVal (.bits 32 0) (extE [x])

/-- The shifted half word. -/
@[expose]
def PkUp (d : Nat) (s : List Nat) (x : Value) : Value :=
  okVal (.bits 32 0) (upperE d s [PkExt x])

theorem pkExt_eq {x : Value} (h : halfB x = true) : PkExt x = .pair x PkZ := by
  have e : extE [x] = .ok (Value.pair x PkZ) := by simp [extE, h]
  simp only [PkExt, e]; rfl

theorem pkUp_eq {d : Nat} {s : List Nat} {x : Value} (h : halfB x = true) :
    PkUp d s x = .pair PkZ x := by
  have e : upperE d s [.pair x PkZ] = .ok (Value.pair PkZ x) := by simp [upperE, h]
  simp only [PkUp, pkExt_eq h, e]; rfl

theorem c_ext {x : Value} (h : halfB x = true) : ∃ v, extE [x] = .ok v :=
  ⟨Value.pair x PkZ, by simp [extE, h]⟩

theorem c_up {d : Nat} {s : List Nat} {x : Value} (h : halfB x = true) :
    ∃ v, upperE d s [PkExt x] = .ok v :=
  ⟨Value.pair PkZ x, by simp [pkExt_eq h, upperE, h]⟩

theorem pkMlt {d : Nat} {s : List Nat} (hs : s.getD 0 0 < s.getD 1 0) {p q : Value}
    (hp : halfB p = true) (hq : halfB q = true) :
    okVal (.bits 32 0) (mergeE d s [PkUp d' s' p, PkExt q]) = .pair q p := by
  have hs' := hs
  simp only [List.getD_eq_getElem?_getD] at hs'
  simp [mergeE, pkUp_eq hp, pkExt_eq hq, hs', mergeOf, hp, hq, okVal]

theorem pkMge {d : Nat} {s : List Nat} (hs : ¬ s.getD 0 0 < s.getD 1 0) {p q : Value}
    (hp : halfB p = true) (hq : halfB q = true) :
    okVal (.bits 32 0) (mergeE d s [PkExt q, PkUp d' s' p]) = .pair q p := by
  have hs' := hs
  simp only [List.getD_eq_getElem?_getD] at hs'
  simp [mergeE, pkUp_eq hp, pkExt_eq hq, hs', mergeOf, hp, hq, okVal]

theorem halfB_bytes {v : Value} (h : halfB v = true) : v.bytes = 4 := by
  unfold halfB at h
  split at h <;> simp_all [Value.bytes]
  rfl

/-- The 128-bit pack of two pairs of half words. -/
theorem c_packPair {op : Op} {r1 r2 : Nat} {ty : DType} {d : Nat} {X Y a b c e : Value}
    (hop : op = .move ⟨.pack, ty, [some d], [.reg r1, .reg r2]⟩) (hty : ty.width = 128)
    (hne : r1 ≠ r2) (hX : X = .pair a b) (hY : Y = .pair c e) (ha : a.bytes = 4)
    (hb : b.bytes = 4) (hc : c.bytes = 4) (he : e.bytes = 4) :
    ∃ v, coreF op [r1, r2] [X, Y] = .ok v := by
  subst hop hX hY
  have h21 : (r2 == r1) = false := beq_false_of_ne (Ne.symm hne)
  simp [coreF, coreW, lk, oVal, ha, hb, hc, he, Value.bytes, List.lookup, hty, h21]
  exact ⟨_, rfl⟩

/-- All eight peer packs have the same no-fault condition on the four source lanes. -/
theorem peerPack_cond_of_reads (k : Fin 8) (V : Nat → Value)
    (h0 : halfB (V (2886 + 4 * k.val)) = true)
    (h1 : halfB (V (2886 + 4 * k.val + 1)) = true)
    (h2 : halfB (V (2886 + 4 * k.val + 2)) = true)
    (h3 : halfB (V (2886 + 4 * k.val + 3)) = true) :
    windowCond (lookupD (peerPackInputs (2886 + 4 * k.val) V))
      (peerPackItems (2886 + 4 * k.val) (3177 + 8 * k.val) (4031 + k.val)) := by
  let a := 2886 + 4 * k.val
  let r := 3177 + 8 * k.val
  have lo : okVal (.bits 32 0) (mergeE (r + 6) [r + 4, r + 5]
      [PkUp (r + 4) [r + 3] (V (a + 1)), PkExt (V a)]) =
      .pair (V a) (V (a + 1)) :=
    pkMlt (by simp [List.getD]) h1 h0
  have hi : okVal (.bits 32 0) (mergeE (r + 7) [r + 2, r + 1]
      [PkExt (V (a + 2)), PkUp (r + 1) [r] (V (a + 3))]) =
      .pair (V (a + 2)) (V (a + 3)) :=
    pkMge (by simp [List.getD]) h3 h2
  have packed := c_packPair (op := peerPackOp r (4031 + k.val)) (r1 := r + 6) (r2 := r + 7)
    rfl rfl (by omega) lo hi (halfB_bytes h0) (halfB_bytes h1) (halfB_bytes h2) (halfB_bytes h3)
  have loOk := cond_of_okVal lo (by intro h; cases h)
  have hiOk := cond_of_okVal hi (by intro h; cases h)
  fin_cases k <;>
    exact ⟨c_ext h3, c_up h3, c_ext h2, c_ext h1, c_up h1, c_ext h0, loOk, hiOk, packed, trivial⟩

/-- The condition of `pk474`. -/
theorem pk474_cond_of_reads (V : Nat → Value) :
    windowCond (lookupD (pk474_facts0 V)) pk474_items0 := by
  simp only [pk474_items0, windowCond]
  exact ⟨⟨Value.bits 32 (truncBits 32 64), by
    simp [coreF, coreW, pk474_op474, oVal, oBits, DType.width, Value.bytes]; rfl⟩, trivial⟩

/-- The condition of `pk476`. -/
theorem pk476_cond_of_reads (V : Nat → Value)
    (h0 : (V 1009).bytes = 4) (h1 : (V 1010).bytes = 4) :
    windowCond (lookupD (pk476_facts0 V)) pk476_items0 := by
  simp only [pk476_items0, windowCond]
  exact ⟨And.intro h0 h1, trivial⟩

set_option maxRecDepth 8192

/-- The condition for the pack after a non-final peer store. -/
@[expose]
def peerStorePackCond (k : Fin 7) (V : Nat → Value) : Prop :=
  let src := 2886 + 4 * (k.val + 1)
  let tmp := 3177 + 8 * (k.val + 1)
  let dst := 4031 + (k.val + 1)
  windowCond (lookupD (peerPackInputs src V)) (peerPackItems src tmp dst)

private theorem peerPackFramed (k : Fin 7) (L : Launch) (g : Nat) (F : List (Nat × Value)) :
    let start := (Site.pst k.castSucc).pc + 1
    let src := 2886 + 4 * (k.val + 1)
    let V := lookupD (peerPacked F (k.val + 1))
    SegD kernel Assumptions.all L g 9 start
      (peerPackInputs src V ++ factsFrom (peerPackLive (k.val + 2)) V)
      (Site.pst k.succ).pc (peerPacked F (k.val + 2)) (peerStorePackCond k V) := by
  dsimp only
  let start := (Site.pst k.castSucc).pc + 1
  let path := (kernel.code.drop start).take 9
  let V := lookupD (peerPacked F (k.val + 1))
  let H := factsFrom (peerPackLive (k.val + 2)) V
  have hrun : SegD kernel Assumptions.all L g 9 start (peerPackInputs (2886 + 4 * (k.val + 1)) V)
      (Site.pst k.succ).pc
      (peerPackOutputs (2886 + 4 * (k.val + 1)) (3177 + 8 * (k.val + 1)) (4031 + (k.val + 1)) V)
      (peerStorePackCond k V) := by
    fin_cases k
    · exact pk404_run L g V
    · exact pk414_run L g V
    · exact pk424_run L g V
    · exact pk434_run L g V
    · exact pk444_run L g V
    · exact pk454_run L g V
    · exact pk464_run L g V
  have hlen : path.length = 9 := by fin_cases k <;> kernel_rfl
  have hframe : checkLinearFrame path (H.map Prod.fst) = true := by fin_cases k <;> kernel_rfl
  have hout : peerPackOutputs (2886 + 4 * (k.val + 1)) (3177 + 8 * (k.val + 1))
      (4031 + (k.val + 1)) V ++ H = peerPacked F (k.val + 2) := by fin_cases k <;> rfl
  rw [← hout]
  exact frameLocalSegment rulesFrame hrun rfl hlen hframe (fun _ _ => w0SegFree _)

private theorem peerPackStart (k : Fin 7) (F : List (Nat × Value)) (R : Nat → Option Value) :
    let F' := peerPacked F (k.val + 1)
    let V := lookupD F'
    Holds R F' →
      Holds R (peerPackInputs (2886 + 4 * (k.val + 1)) V ++
        factsFrom (peerPackLive (k.val + 2)) V) := by
  intro F' V h
  let src := 2886 + 4 * (k.val + 1)
  have hin : [src, src + 1, src + 2, src + 3].all (fun r => (F'.map Prod.fst).contains r) =
      true := by
    fin_cases k <;> kernel_rfl
  have hkeep : (peerPackLive (k.val + 2)).all (fun r => (F'.map Prod.fst).contains r) = true := by
    fin_cases k <;> kernel_rfl
  exact (holds_append _ _ _).mpr ⟨holds_lookupD h hin, holds_lookupD h hkeep⟩

/-- The next peer pack preserves the current control facts and the unconsumed score halves. -/
theorem peerPackWindow (k : Fin 7) (L : Launch) (g : Nat) (F Hc Hc' : List (Nat × Value))
    (hk : Hc'.map Prod.fst = Control.ctlLive (Site.pst k.succ).pc)
    (hsub : ∀ R, Holds R Hc → Holds R Hc')
    (hc : peerStorePackCond k (lookupD (peerPacked F (k.val + 1)))) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.pst k.castSucc).pc + 1)
      (Hc ++ peerPacked F (k.val + 1)) (Site.pst k.succ).pc
      (Hc' ++ peerPacked F (k.val + 2)) := by
  let path := (kernel.code.drop ((Site.pst k.castSucc).pc + 1)).take 9
  have hlen : path.length = 9 := by fin_cases k <;> kernel_rfl
  have hctl : checkLinearFrame path (Hc'.map Prod.fst) = true := by
    rw [hk]
    fin_cases k <;> kernel_rfl
  exact windowS_close
    (frameLocalSegment (H := Hc') rulesFrame (peerPackFramed k L g F) rfl hlen hctl
      (fun _ _ => w0SegFree _))
    hc (fun R h => peerPackStart k F R (windowS_snd h)) hsub (fun _ h => h)

/-- The next peer pack can also discharge the UB-tolerant continuation. -/
theorem reachPeerPack (k : Fin 7) (L : Launch) (g : Nat) (F : List (Nat × Value)) :
    LocalReach kernel Assumptions.all L g ((Site.pst k.castSucc).pc + 1)
      (peerPacked F (k.val + 1)) (peerPacked F (k.val + 2)) := by
  have h := peerPackFramed k L g F
  refine LocalReach.weaken_start ?_ (peerPackStart k F)
  fin_cases k
  · exact pathToEvent h Shard0.code_store_1 trivial rfl (fun _ _ h => h)
  · exact pathToEvent h Shard0.code_store_2 trivial rfl (fun _ _ h => h)
  · exact pathToEvent h Shard0.code_store_3 trivial rfl (fun _ _ h => h)
  · exact pathToEvent h Shard0.code_store_4 trivial rfl (fun _ _ h => h)
  · exact pathToEvent h Shard0.code_store_5 trivial rfl (fun _ _ h => h)
  · exact pathToEvent h Shard0.code_store_6 trivial rfl (fun _ _ h => h)
  · exact pathToEvent h Shard0.code_store_7 trivial rfl (fun _ _ h => h)

/-- The score register frame before the first peer pack. -/
@[expose]
def peerStoreBase (x : BitVec 64) (b : Blk) : List (Nat × Value) :=
  m_vm x b.m b.l b.mx b.sk b.lo b.hi b.mw

theorem wF_peerStore (k : Fin 8) (x : BitVec 64) (b : Blk) :
    wF x (.pst k) b = peerPacked (peerStoreBase x b) (k.val + 1) := by
  fin_cases k <;> rfl

private theorem peerStoreInstr (k : Fin 7) :
    ∃ a, kernel.code[(Site.pst k.castSucc).pc]? = some ⟨none, .mem a⟩ ∧
      a.kind = .store ∧ a.srcs.length = 1 := by
  fin_cases k
  · exact ⟨_, Shard0.code_store_0, rfl, rfl⟩
  · exact ⟨_, Shard0.code_store_1, rfl, rfl⟩
  · exact ⟨_, Shard0.code_store_2, rfl, rfl⟩
  · exact ⟨_, Shard0.code_store_3, rfl, rfl⟩
  · exact ⟨_, Shard0.code_store_4, rfl, rfl⟩
  · exact ⟨_, Shard0.code_store_5, rfl, rfl⟩
  · exact ⟨_, Shard0.code_store_6, rfl, rfl⟩

private theorem peerStoreNext (k : Fin 7) :
    [Site.pst 1, .pst 2, .pst 3, .pst 4, .pst 5, .pst 6, .pst 7].getD k.val .bar1 =
      .pst k.succ := by
  fin_cases k <;> rfl

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- The next peer pack runs after each non-final peer store. -/
theorem peerStoreStepFor (k : Fin 7) (d : D) (hs : d.c.site = .pst k.castSucc)
    (hok : d.ok = true) (hc : peerStorePackCond k (lookupD (wF (scX L) (.pst k.castSucc) d.b)))
    (e : Event) : (sites P L g w).StepFor d e := by
  let c' : Control.D := { d.c with site := .pst k.succ }
  obtain ⟨a, hinstr, hkind, hsrc⟩ := peerStoreInstr k
  intro t u
  refine skW_st (P := P) (L := L) (g := g) (w := w) (pc := (Site.pst k.castSucc).pc)
    (pc' := (Site.pst k.succ).pc) (by rw [hs]) rfl
    (c' := c') (b' := d.b) (by rw [hs]; simp)
    (by rw [hs]; exact hinstr) hkind hsrc (by rw [hs]; rfl) hok
    (fun _ => by simp only [Control.succ, hs, Fin.val_castSucc, peerStoreNext, c'])
    (by simp only [succOk, hs, Fin.val_castSucc, peerStoreNext, decide_eq_true_eq]; rfl)
    (fun _ => by simp [record, hs]) (fun h => h)
    (fun h => by simp [Control.elems, c', h]) ?_ e (t := t) (u := u)
  have h := peerPackWindow k L g (peerStoreBase (scX L) d.b)
    (Control.facts P L g w d.c) (Control.facts P L g w c')
    (facts_keys rfl) (facts_sub rfl (by
      show ∀ r ∈ Control.ctlLive (Site.pst k.succ).pc, r ∈ Control.ctlLive d.c.site.pc
      rw [hs]
      fin_cases k <;> decide +kernel))
  rw [hs, wF_peerStore]
  change ∃ n, Seg kernel Assumptions.all L g n (_ + 1)
    (Control.facts P L g w d.c ++ _) _ (Control.facts P L g w c' ++ wF (scX L) (.pst k.succ) d.b)
  rw [wF_peerStore]
  exact h (by simpa only [wF_peerStore, Fin.val_castSucc] using hc)

/-- The tolerant peer store uses the identical register frame and path certificate. -/
theorem peerStoreStep (k : Fin 7) (d : D) (hs : d.c.site = .pst k.castSucc) :
    ValueStep (P := P) (w := w) L g d := by
  obtain ⟨a, hinstr, hkind, hsrc⟩ := peerStoreInstr k
  refine @ds_st P L g w d (.pst k.castSucc) (.pst k.succ) a hs (by intro h; cases h)
    hinstr hkind hsrc rfl
    (fun c' h => congrArg wcls (by
      simpa only [succOk, hs, Fin.val_castSucc, peerStoreNext, decide_eq_true_eq] using h))
    (by intro h; cases h) ?_
  intro e
  rw [show record d.c e d.b = d.b by simp [record, hs], wF_peerStore, wF_peerStore]
  exact reachPeerPack k L g (peerStoreBase (scX L) d.b)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

/-! # The strict step of a two-element shared load of warpgroup 0's data machine

`skW_ld2`: the peer elements (`pld k`), one element per event. The first element keeps the site
(`el = 1`, the accumulator holds the word read, the facts stay); the second follows only bytes that
rebuild to a value satisfying the window's condition `Cd`, and the exact window segment leads to the
next site. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- The block's reads after the peer element `k` is read as the pair `(a0, v)`. -/
@[expose]
def pwSet (b : Blk) (k : Nat) (a0 v : Value) : Blk :=
  { b with pw := fun j => if j = k then (a0, v) else b.pw j }

/-- No fact of the state is on a register of `ds`. -/
theorem facts_fresh_l {d : D} {ds : List Nat} {pc : Nat} (hp : d.c.site.pc = pc)
    (hr : ∀ r ∈ ds, r ∉ Control.ctlLive pc) (hw : ∀ q ∈ wF (scX L) d.c.site d.b, q.1 ∉ ds) :
    ∀ q ∈ Control.facts P L g w d.c ++ wF (scX L) d.c.site d.b, q.1 ∉ ds := by
  intro q hq hq1
  rcases List.mem_append.mp hq with h | h
  · have h2 : q.1 ∈ (Control.facts P L g w d.c).map Prod.fst := List.mem_map_of_mem h
    rw [facts_keys hp] at h2
    exact hr _ hq1 h2
  · exact hw q h hq1

/-- **A two-element load.** -/
theorem skW_ld2 {d : D} {k : Fin 8} {c' : Control.D} {a : MemAccess} {r0 r1 pc pc' : Nat}
    {e : Event} {Cd : Value → Prop} {mk : Value → Blk}
    (hOk : ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v ∧ (d.c.el ≠ 0 → Cd v))
    (hs : d.c.site = .pld k) (hp : (Site.pld k).pc = pc) (hp' : c'.site.pc = pc')
    (hc : kernel.code[(Site.pld k).pc]? = some ⟨none, .mem a⟩) (hk : a.kind = .load)
    (hnc0 : a.nc = false) (hx : a.ext = .same) (hr : a.regs = [r0, r1]) (hne : r0 ≠ r1)
    (hok : d.ok = true)
    (hsm : d.c.el = 0 → ∀ x bs v, rebuild 3 bs = .ok v →
      Control.succ P L g w d.c ⟨pc, .rd x bs⟩ = some (some { d.c with el := 1, a0 := v }))
    (hsl : d.c.el ≠ 0 → ∀ x bs, Control.succ P L g w d.c ⟨pc, .rd x bs⟩ = some (some c'))
    (hso : d.c.el ≠ 0 → succOk d.c c' = true)
    (hrec : ∀ x bs v, d.c.el ≠ 0 → rebuild 3 bs = .ok v →
      record d.c ⟨pc, .rd x bs⟩ d.b = mk v)
    (he1 : c'.el = 0) (hel : 0 < Control.elems c'.site)
    (hoff : ∀ q ∈ Control.facts P L g w d.c ++ wF (scX L) d.c.site d.b, q.1 ∉ [r0, r1])
    (hseg : ∀ v, Cd v → ∃ n, Seg kernel Assumptions.all L g n (pc + 1)
      ((Control.facts P L g w d.c ++ wF (scX L) d.c.site d.b) ++ [(r0, d.c.a0), (r1, v)]) pc'
      (Control.facts P L g w c' ++ wF (scX L) c'.site (mk v))) :
    (sites P L g w).StepFor d e := by
  intro t u ins hat hi hc' hf
  have hpc : d.c.site.pc = pc := by rw [hs]; exact hp
  have hna : d.c.site ≠ .arrS := by rw [hs]; nofun
  have hcc : kernel.code[d.c.site.pc]? = some ⟨none, .mem a⟩ := by rw [hs]; exact hc
  obtain rfl := Option.some.inj (hc'.symm.trans hcc)
  obtain ⟨x, bs, rfl, rfl⟩ := readFiring hk hnc0 hf hx
  obtain ⟨v, hv, hcd⟩ := hOk x bs rfl
  obtain ⟨hP, hS, hA, hFault, hR⟩ := hat
  by_cases he0 : d.c.el = 0
  · let d' : D := ⟨{ d.c with el := 1, a0 := v }, d.b, d.hist, true⟩
    have hn : (sites P L g w).next d ⟨d.c.site.pc, .rd x bs⟩ = some (some d') := by
      show (Control.succ P L g w d.c _).map _ = _
      rw [hpc, hsm he0 x bs v hv]
      show some (some (dataNext L d _ _)) = _
      rw [dataNext_eq hna]
      simp [d', hok, record, hs, he0, succOk]
    have ht : t.sub = 0 := hS.trans he0
    have hEmpty : t.acc = [] := by simpa [Control.D.acc, he0, hs] using hA
    have hmid : t.sub + 1 < a.regs.length := by simp [ht, hr]
    simp only [afterLoad, hv, hmid, ↓reduceIte]
    refine .inl (.inr ⟨d', _, hn, .refl, ⟨hP, ?_, ?_, hFault, ?_⟩, ?_⟩)
    · show t.sub + 1 = d'.c.el
      simp [d', ht]
    · show t.acc ++ [v] = d'.c.acc
      simp [d', hEmpty, Control.D.acc, hs]
    · simp only [stateFacts, dF, hok, ↓reduceIte] at hR
      change Holds _ (Control.facts P L g w d'.c ++ wF (scX L) d'.c.site d'.b)
      exact hR
    · show d'.c.el < Control.elems d'.c.site
      simp [d', hs, Control.elems]
  · have hel2 : d.c.el < 2 := by
      have h : d.c.el < Control.elems d.c.site := hi
      rw [hs] at h; exact h
    have hsub : d.c.el = 1 := by omega
    have ht : t.sub = 1 := hS.trans hsub
    have hLast : ¬ t.sub + 1 < a.regs.length := by simp [ht, hr]
    have hAcc : t.acc = [d.c.a0] := by simpa [Control.D.acc, hsub, hs] using hA
    let d' : D := ⟨c', mk v, d.hist, true⟩
    have hn : (sites P L g w).next d ⟨d.c.site.pc, .rd x bs⟩ = some (some d') := by
      show (Control.succ P L g w d.c _).map _ = _
      rw [hpc, hsl he0 x bs]
      show some (some (dataNext L d c' _)) = _
      rw [dataNext_eq hna, hrec x bs v he0 hv]
      simp [d', hok, hso he0]
    simp only [afterLoad, hv, hLast, ↓reduceIte]
    obtain ⟨n, walk⟩ := hseg v (hcd he0)
    have hAt : At ({ setRegs t a.regs (t.acc ++ [v]) with pc := t.pc + 1, sub := 0, acc := [] })
        (pc + 1)
        ((Control.facts P L g w d.c ++ wF (scX L) d.c.site d.b) ++ [(r0, d.c.a0), (r1, v)]) := by
      obtain ⟨-, -, -, hSetFault⟩ := setRegsPreservesControl t a.regs (t.acc ++ [v])
      have hpc' : t.pc + 1 = pc + 1 := by
        rw [show t.pc = d.c.site.pc from hP, hpc]
      refine ⟨hpc', rfl, rfl, hSetFault.trans hFault,
        (holds_append _ _ _).mpr ⟨?_, ?_⟩⟩
      · simp only [stateFacts, dF, hok, ↓reduceIte] at hR
        exact holds_setRegs_off hR (by simpa only [hr] using hoff)
      · have hw := holds_setRegs_zip t a.regs (t.acc ++ [v]) (by rw [hr]; simp [hne])
        simpa [hr, hAcc] using hw
    obtain ⟨t', hrun, hout⟩ := walk _ hAt
    refine .inl (.inr ⟨d', t', hn, V5.Core.run_rtg hrun, ⟨?_, ?_, ?_, hout.2.2.2.1, ?_⟩, ?_⟩)
    · exact hout.1.trans hp'.symm
    · exact hout.2.1.trans he1.symm
    · simpa [Control.D.acc, d', he1] using hout.2.2.1
    · change Holds _ (Control.facts P L g w d'.c ++ wF (scX L) d'.c.site d'.b)
      exact hout.2.2.2.2
    · show c'.el < Control.elems c'.site
      simpa [he1] using hel

set_option maxRecDepth 8192

private def peerAddKeep (k : Fin 7) : List Nat :=
  (List.range k.val).reverse.flatMap (fun j => [PeerSum.out (2 * j), PeerSum.out (2 * j + 1)]) ++
    (List.range' (4 * (k.val + 1) + 2) (32 - (4 * (k.val + 1) + 2))).map PeerSum.word ++
    [467, 3243, 2950, 2955, 2885, 2880]

@[expose]
def peerAddFacts (k : Fin 7) (x : BitVec 64) (b : Blk) (a v : Value) :
    List (Nat × Value) :=
  wF x (.pld k.castSucc) b ++
    [(PeerSum.head k.castSucc + 1, a), (PeerSum.head k.castSucc + 3, v)]

private theorem peerAddFrame (k : Fin 7) (L : Launch) (g : Nat) (x : BitVec 64)
    (b : Blk) (a v : Value) :
    let args := lookupD (peerAddFacts k x b a v)
    SegD kernel Assumptions.all L g 4 (PeerSum.start k.castSucc)
      (PeerSum.inputs k.castSucc args ++ factsFrom (peerAddKeep k) args) (Site.pld k.succ).pc
      (wF x (.pld k.succ) (pwSet b k.val a v)) (PeerSum.condition k.castSucc args) := by
  dsimp only
  let args := lookupD (peerAddFacts k x b a v)
  let path := (kernel.code.drop (PeerSum.start k.castSucc)).take 4
  have hrun : SegD kernel Assumptions.all L g 4 (PeerSum.start k.castSucc)
      (PeerSum.inputs k.castSucc args) (Site.pld k.succ).pc
      (PeerSum.outputs k.castSucc args) (PeerSum.condition k.castSucc args) := by
    fin_cases k <;> exact PeerSum.run _ L g args
  have hlen : path.length = 4 := by fin_cases k <;> kernel_rfl
  have hkeep : checkLinearFrame path ((factsFrom (peerAddKeep k) args).map Prod.fst) = true := by
    fin_cases k <;> kernel_rfl
  have hout : wF x (.pld k.succ) (pwSet b k.val a v) =
      PeerSum.outputs k.castSucc args ++ factsFrom (peerAddKeep k) args := by
    fin_cases k <;> rfl
  rw [hout]
  exact frameLocalSegment rulesFrame hrun rfl hlen hkeep (fun _ _ => w0SegFree _)

private theorem peerAddStart (k : Fin 7) (x : BitVec 64) (b : Blk) (a v : Value)
    (R : Nat → Option Value) :
    let F := peerAddFacts k x b a v
    Holds R F →
      Holds R (PeerSum.inputs k.castSucc (lookupD F) ++ factsFrom (peerAddKeep k) (lookupD F)) := by
  intro F h
  let read := (PeerSum.inputs k.castSucc (lookupD F)).map Prod.fst
  have hread : read.all (fun r => (F.map Prod.fst).contains r) = true := by
    fin_cases k <;> kernel_rfl
  have hkeep : (peerAddKeep k).all (fun r => (F.map Prod.fst).contains r) = true := by
    fin_cases k <;> kernel_rfl
  refine (holds_append _ _ _).mpr ⟨?_, holds_lookupD h hkeep⟩
  have hargs := holds_lookupD h hread
  fin_cases k <;> exact hargs

/-- The certified peer sum keeps the earlier sums and the unread score lanes. -/
private theorem peerAddWindow (k : Fin 7) (L : Launch) (g : Nat) (x : BitVec 64) (b : Blk)
    (a v : Value)
    (Hc Hc' : List (Nat × Value))
    (hk : Hc'.map Prod.fst = Control.ctlLive (Site.pld k.succ).pc)
    (hsub : ∀ R, Holds R Hc → Holds R Hc')
    (hc : PeerSum.condition k.castSucc (lookupD (peerAddFacts k x b a v))) :
    ∃ n, Seg kernel Assumptions.all L g n (PeerSum.start k.castSucc)
      (Hc ++ peerAddFacts k x b a v) (Site.pld k.succ).pc
      (Hc' ++ wF x (.pld k.succ) (pwSet b k.val a v)) := by
  let path := (kernel.code.drop (PeerSum.start k.castSucc)).take 4
  have hlen : path.length = 4 := by fin_cases k <;> kernel_rfl
  have hctl : checkLinearFrame path (Hc'.map Prod.fst) = true := by
    rw [hk]
    fin_cases k <;> kernel_rfl
  exact windowS_close
    (frameLocalSegment (H := Hc') rulesFrame (peerAddFrame k L g x b a v) rfl hlen hctl
      (fun _ _ => w0SegFree _))
    hc (fun R h => peerAddStart k x b a v R (windowS_snd h)) hsub (fun _ h => h)

private theorem peerAddLoadCode (k : Fin 7) :
    ∃ a, kernel.code[(Site.pld k.castSucc).pc]? = some ⟨none, .mem a⟩ ∧
      a.kind = .load ∧ a.nc = false ∧ a.ext = .same ∧ (Op.mem a).isLocal = false ∧
      a.regs = [PeerSum.head k.castSucc + 1, PeerSum.head k.castSucc + 3] := by
  fin_cases k
  · exact ⟨_, Shard0.code_load_5, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, Shard0.code_load_6, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, Shard0.code_load_7, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, Shard0.code_load_8, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, Shard0.code_load_9, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, Shard0.code_load_10, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, Shard0.code_load_11, rfl, rfl, rfl, rfl, rfl⟩

private theorem peerAddNext (k : Fin 7) :
    [Site.pld 1, .pld 2, .pld 3, .pld 4, .pld 5, .pld 6, .pld 7].getD k.val .mst =
      .pld k.succ := by fin_cases k <;> rfl

private theorem peerAddStartPc (k : Fin 7) :
    (Site.pld k.castSucc).pc + 1 = PeerSum.start k.castSucc := by fin_cases k <;> rfl

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- Each non-final peer load consumes its two values before running the next sum window. -/
theorem peerAddStepFor (k : Fin 7) (d : D) (hs : d.c.site = .pld k.castSucc)
    (hok : d.ok = true) (e : Event)
    (hOk : ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v ∧
      (d.c.el ≠ 0 → PeerSum.condition k.castSucc
        (lookupD (peerAddFacts k (scX L) d.b d.c.a0 v)))) :
    (sites P L g w).StepFor d e := by
  let c' : Control.D := { d.c with site := .pld k.succ, el := 0, a0 := .pred false }
  obtain ⟨a, hc, hkind, hnc, hext, _, hregs⟩ := peerAddLoadCode k
  intro t u
  refine skW_ld2 (P := P) (L := L) (g := g) (w := w)
    (mk := fun v => pwSet d.b k.val d.c.a0 v) hOk hs rfl rfl (c' := c')
    hc hkind hnc hext hregs (by omega) hok
    (fun he0 x bs v hv => by
      simp only [Control.succ, hs, he0, ite_true, hv, Except.toOption, Option.getD_some])
    (fun he0 x bs => by
      simp only [Control.succ, hs, he0, ite_false, Fin.val_castSucc, peerAddNext, c'])
    (fun he0 => by
      simp only [succOk, hs, he0, ite_false, Fin.val_castSucc, peerAddNext, c']
      rfl)
    (fun x bs v he0 hv => by simp [record, hs, he0, loadVal_ok hv, pwSet])
    rfl (by simp [c', Control.elems]) ?_ ?_ (t := t) (u := u)
  · refine facts_fresh_l (by rw [hs]) (by fin_cases k <;> decide +kernel) ?_
    intro q hq
    rw [hs] at hq
    revert q
    fin_cases k <;> exact hoff_of (by kernel_rfl)
  · intro v hv
    have h := peerAddWindow k L g (scX L) d.b d.c.a0 v
      (Control.facts P L g w d.c) (Control.facts P L g w c') (facts_keys rfl)
      (facts_sub rfl (by
        show ∀ r ∈ Control.ctlLive (Site.pld k.succ).pc, r ∈ Control.ctlLive d.c.site.pc
        rw [hs]
        fin_cases k <;> decide +kernel)) hv
    rw [hs, peerAddStartPc, List.append_assoc]
    exact h

private theorem reachPeerAdd (k : Fin 7) (L : Launch) (g : Nat) (x : BitVec 64) (b : Blk)
    (a v : Value) :
    LocalReach kernel Assumptions.all L g (PeerSum.start k.castSucc) (peerAddFacts k x b a v)
      (wF x (.pld k.succ) (pwSet b k.val a v)) := by
  have h := peerAddFrame k L g x b a v
  refine LocalReach.weaken_start ?_ (peerAddStart k x b a v)
  fin_cases k
  · exact pathToEvent h Shard0.code_load_6 trivial rfl (fun _ _ h => h)
  · exact pathToEvent h Shard0.code_load_7 trivial rfl (fun _ _ h => h)
  · exact pathToEvent h Shard0.code_load_8 trivial rfl (fun _ _ h => h)
  · exact pathToEvent h Shard0.code_load_9 trivial rfl (fun _ _ h => h)
  · exact pathToEvent h Shard0.code_load_10 trivial rfl (fun _ _ h => h)
  · exact pathToEvent h Shard0.code_load_11 trivial rfl (fun _ _ h => h)
  · exact pathToEvent h Shard1.code_load_12 trivial rfl (fun _ _ h => h)

/-- Through a peer load's sum window, with the dead outcome available in the tolerant machine. -/
theorem peerAddStep (k : Fin 7) (d : D) (hs : d.c.site = .pld k.castSucc) :
    ValueStep (P := P) (w := w) L g d := by
  obtain ⟨a, hc, hkind, hnc, hext, hlocal, hregs⟩ := peerAddLoadCode k
  refine @ds_ld2 P L g w d k.castSucc (.pld k.succ) a _ _ hs hc hkind hnc hext hlocal hregs
    (by omega) (fun c' hel h => congrArg wcls (by
      simpa only [succOk, hs, hel, ite_false, Fin.val_castSucc, peerAddNext, decide_eq_true_eq]
        using h)) ?_ ?_
  · fin_cases k <;> exact hoff_of (by kernel_rfl)
  · intro bs _
    rw [peerAddStartPc]
    exact reachPeerAdd k L g (scX L) d.b d.c.a0 (loadVal bs)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

end

section

open PTX.V5.Cert (codeTable_at)

public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64} {m : Mem0}

/-- The scale pair's pack at pc 208. -/
@[expose]
def pack208 : Op :=
  .move ⟨.pack, .int .b 64, [some 3144], [.reg 467, .reg 950]⟩

/-- At pc 208 every assumption other than `sharedBits` declines the pack. -/
theorem execLocalA_208 {t : TState} (hpc : t.pc = 208) :
    execLocalA Assumptions.all L g t pack208 =
      (Assumptions.deadPackRule L g t pack208).getD (execLocal L g t pack208) := by
  have hpa : t.pc ∉ paramAdds := by simp [paramAdds, hpc]
  have hpf : t.pc ∉ prefetchTensorMapSites := by simp [prefetchTensorMapSites, hpc]
  have hsb : Assumptions.sharedBitsSites.contains t.pc = false := by
    simp [Assumptions.sharedBitsSites, hpc]
  rw [execLocalA_noSegment (fun a ha => noSegments a ha L g t), execLocalRule]
  simp only [Assumptions.all, List.findSome?_cons, List.findSome?_nil]
  have hpar : Assumptions.paramPointers.localRule L g t pack208 = none := by
    simp [Assumptions.paramPointers, hpa, hpf]
  have hsh : Assumptions.sharedBits.localRule L g t pack208 =
      Assumptions.deadPackRule L g t pack208 := by
    simp only [Assumptions.sharedBits, hsb, Bool.false_eq_true, ↓reduceIte]
    unfold Assumptions.deadPackRule pack208
    rw [hpc]
    simp [Assumptions.deadPackWords, Option.orElse, Assumptions.peerPackRule]
  rw [show Assumptions.idealArith.localRule L g t pack208 = none from rfl,
    show Assumptions.approx.localRule L g t pack208 = none from rfl,
    show Assumptions.mulBf16x2.localRule L g t pack208 = none from rfl,
    show Assumptions.cvtBf16x2.localRule L g t pack208 = none from rfl,
    show Assumptions.cvtUe8m0.localRule L g t pack208 = none from rfl,
    show Assumptions.lg2Exact.localRule L g t pack208 = none from rfl,
    show Assumptions.ncReadOnly.localRule L g t pack208 = none from rfl, hpar,
    show Assumptions.storeDrain.localRule L g t pack208 = none from rfl, hsh,
    show Assumptions.commitOrder.localRule L g t pack208 = none from rfl]
  cases Assumptions.deadPackRule L g t pack208 <;> rfl

/-- The pack writes the word with a zero high half. -/
theorem exec_pack208_ok {t : TState} (hpc : t.pc = 208) {v : Value}
    (h : t.regs 467 = some v) (h4 : v.bytes = 4) :
    execLocalA Assumptions.all L g t pack208 =
      .ok (PTX.next (setReg t 3144 (joinValue v (.bits 32 0)))) := by
  rw [execLocalA_208 hpc]
  have hd : Assumptions.deadPackWords t.pc = some (3144, 467, 950) := by rw [hpc]; rfl
  simp [Assumptions.deadPackRule, pack208, hd, readValue, readReg, h, h4, bind, Except.bind,
    pure, Except.pure]

/-- The control stretch after the last-store arrival to the no-block test (pc 207). -/
theorem arrLSeg1 (d : Control.D) (x : BitVec 64) (sk : Value) :
    ∃ n, Seg kernel Assumptions.all L g n 201
      ((467, .bits 32 x) :: (2880, sk) :: factsFrom [465, 466, 473] (Control.valueOf P L g w d)) 207
      ((Regs.w0NoBlock, .pred (scmpi .lt .s (Control.r15 d.l0 d.l1) 64)) :: (467, .bits 32 x) :: (
            2880, sk) ::
        factsFrom [465, 466, 473] (Control.valueOf P L g w d)) := by
  refine ⟨6, ?_⟩
  intro t h
  cert_path_frame h

private abbrev arrL209 (d : Control.D) (x : BitVec 64) (sk : Value) :=
  (3144, joinValue (.bits 32 x) (.bits 32 0)) :: (Regs.w0NoBlock, .pred false) ::
    (467, .bits 32 x) :: (2880, sk) :: factsFrom [465, 466, 473] (Control.valueOf P L g w d)

private abbrev arrL222 (d : Control.D) (x : BitVec 64) (sk : Value) :=
  (956, w32 (shl (Control.r8W L g) 4)) :: (961, w32 (sbw L)) ::
    (3243, scPair x) :: (467, .bits 32 x) :: (2880, sk) ::
    factsFrom [465, 473, 474] (Control.valueOf P L g w d)

private abbrev arrL236 (d : Control.D) (x : BitVec 64) (sk : Value) :=
  (3243, scPair x) :: (467, .bits 32 x) :: (2880, sk) ::
    factsFrom [474, 988, 989, 990, 991, 992, 993, 994, 995, 475, 465, 473]
      (Control.valueOf P L g w d)

private theorem arrLSetupBase (d : Control.D) (x : BitVec 64) (sk : Value) :
    Seg kernel Assumptions.all L g 13 209 (arrL209 (P := P) (L := L) (g := g) (w := w) d x sk)
      222 (arrL222 (P := P) (L := L) (g := g) (w := w) d x sk) := by
  intro t h
  cert_path h

private theorem arrLSetupRings (d : Control.D) (x : BitVec 64) (sk : Value) :
    Seg kernel Assumptions.all L g 14 222 (arrL222 (P := P) (L := L) (g := g) (w := w) d x sk)
      236 (arrL236 (P := P) (L := L) (g := g) (w := w) d x sk) := by
  intro t h
  cert_path h

private abbrev arrL244 (d : Control.D) (x : BitVec 64) (sk : Value) :=
  (Regs.w0StageWarp, .pred (scmpi .gt .s w 1)) ::
    (2884, w32 (sub32 (i32 1) (Control.nblk d.l0 d.l1))) ::
    (996, w32 (or32 (andi w 1) (i32 10))) :: arrL236 (P := P) (L := L) (g := g) (w := w) d x sk

private theorem arrLSetupCount (d : Control.D) (x : BitVec 64) (sk : Value) :
    Seg kernel Assumptions.all L g 8 236 (arrL236 (P := P) (L := L) (g := g) (w := w) d x sk)
      244 (arrL244 (P := P) (L := L) (g := g) (w := w) d x sk) := by
  intro t h
  cert_path h

private theorem arrLSetupReg (d : Control.D)
    (h74 : scmpi .lt .s (Control.r15 d.l0 d.l1) 64 = false) {r : Nat}
    (hr : r ∈ [474, 988, 989, 990, 991, 992, 993, 994, 995, 475, 465, 473]) :
    Control.valueOf P L g w d r = Control.valueOf P L g w (Control.loopEntry d) r := by
  simp only [Control.loopEntry, h74, Bool.false_eq_true, ↓reduceIte]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Control.valueOf, Control.values, Control.valuesLen, Control.valuesLoop,
      Control.valuesConst, Control.valuesSetup, Control.valuesLaunch, List.cons_append,
      List.nil_append, List.lookup, Nat.reduceBEq, Option.getD_some,
      Regs.w0VoteFalse, Regs.w0NoBlock, Regs.w0FirstBlock, Regs.w0MoreBlocks, Regs.w0ScoreFlip,
      Regs.w0LastVSlot, Regs.w0ScoreWarp, Regs.w0OutWarp0, Regs.w0OutWarp1, Regs.w0OutWarp2,
      Regs.w0OutWarp3, Regs.w0NoSink, Regs.w0SinkRowOut, Regs.w0PastBatch, Regs.w0NoMainLen,
      Regs.w0NoExtraLen, Regs.wg0Param1, Regs.w0LseRowOut, Regs.w0StageWarp, Regs.w0NotWarp0]

private theorem arrLSetupFinish (d : Control.D) (x : BitVec 64) (sk : Value)
    (h74 : scmpi .lt .s (Control.r15 d.l0 d.l1) 64 = false)
    {R : Nat → Option Value} (hs : Holds R (arrL244 (P := P) (L := L) (g := g) (w := w) d x sk)) :
    Holds R
      ((Regs.w0StageWarp, .pred (scmpi .gt .s w 1)) :: (3243, scPair x) ::
        (467, .bits 32 x) :: (2880, sk) ::
        factsFrom [474, 988, 989, 990, 991, 992, 993, 994, 995, 996, 475, 2884, 465]
          (Control.valueOf P L g w (Control.loopEntry d))) := by
  obtain ⟨hwarp, hcnt, hbar, hpair, hscale, hsink, hbase⟩ := hs
  refine ⟨hwarp, hpair, hscale, hsink, holds_of_pointwise ?_⟩
  intro r hr
  have hkeys : ∀ r ∈ [474, 988, 989, 990, 991, 992, 993, 994, 995, 996, 475, 2884, 465],
      r = 2884 ∨ r = 996 ∨ r ∈ [474, 988, 989, 990, 991, 992, 993, 994, 995, 475, 465, 473] :=
    by decide
  rcases hkeys r hr with rfl | rfl | hreg
  · simp only [Control.loopEntry, h74, Bool.false_eq_true, ↓reduceIte]
    simp only [Control.valueOf, Control.values, Control.valuesLen, Control.valuesLoop,
      Control.valuesConst, Control.valuesSetup, Control.valuesLaunch, List.cons_append,
      List.nil_append, List.lookup, Nat.reduceBEq, Option.getD_some,
      Regs.w0VoteFalse, Regs.w0NoBlock, Regs.w0FirstBlock, Regs.w0MoreBlocks, Regs.w0ScoreFlip,
      Regs.w0LastVSlot, Regs.w0ScoreWarp, Regs.w0OutWarp0, Regs.w0OutWarp1, Regs.w0OutWarp2,
      Regs.w0OutWarp3, Regs.w0NoSink, Regs.w0SinkRowOut, Regs.w0PastBatch, Regs.w0NoMainLen,
      Regs.w0NoExtraLen, Regs.wg0Param1, Regs.w0LseRowOut, Regs.w0StageWarp, Regs.w0NotWarp0]
    exact hcnt
  · simp only [Control.loopEntry, h74, Bool.false_eq_true, ↓reduceIte]
    simp only [Control.valueOf, Control.values, Control.valuesLen, Control.valuesLoop,
      Control.valuesConst, Control.valuesSetup, Control.valuesLaunch, List.cons_append,
      List.nil_append, List.lookup, Nat.reduceBEq, Option.getD_some,
      Regs.w0VoteFalse, Regs.w0NoBlock, Regs.w0FirstBlock, Regs.w0MoreBlocks, Regs.w0ScoreFlip,
      Regs.w0LastVSlot, Regs.w0ScoreWarp, Regs.w0OutWarp0, Regs.w0OutWarp1, Regs.w0OutWarp2,
      Regs.w0OutWarp3, Regs.w0NoSink, Regs.w0SinkRowOut, Regs.w0PastBatch, Regs.w0NoMainLen,
      Regs.w0NoExtraLen, Regs.wg0Param1, Regs.w0LseRowOut, Regs.w0StageWarp, Regs.w0NotWarp0]
    exact hbar
  · have hr0 : R r = some (Control.valueOf P L g w d r) :=
      holds_mem hbase (mem_factsFrom hreg)
    rw [← arrLSetupReg d h74 hreg]
    exact hr0

/-- The scale pair's pack (pc 208), then the addresses of the staging rings up to the `selp`. -/
theorem arrLSeg2 (d : Control.D) (x : BitVec 64) (sk : Value)
    (h74 : scmpi .lt .s (Control.r15 d.l0 d.l1) 64 = false) :
    ∃ n, Seg kernel Assumptions.all L g n 208
      ((Regs.w0NoBlock, .pred false) :: (467, .bits 32 x) :: (2880, sk) ::
        factsFrom [465, 466, 473] (Control.valueOf P L g w d)) 244
      ((Regs.w0StageWarp, .pred (scmpi .gt .s w 1)) :: (3243, scPair x) :: (467, .bits 32 x) :: (
            2880, sk) ::
        factsFrom [474, 988, 989, 990, 991, 992, 993, 994, 995, 996, 475, 2884, 465]
        (Control.valueOf P L g w (Control.loopEntry d))) := by
  refine certThen (q := 209)
    (H := (3144, joinValue (.bits 32 x) (.bits 32 0)) :: ((Regs.w0NoBlock, .pred false) ::
      (467, .bits 32 x) :: (2880, sk) :: factsFrom [465, 466, 473] (Control.valueOf P L g w d)))
    ⟨1, fun t ht => ?_⟩ ?_
  · obtain ⟨hpc, -, -, -, hF⟩ := id ht
    have h := hF.2.1
    have hfr : ∀ p ∈ ((74, Value.pred false) :: (467, Value.bits 32 x) :: (2880, sk) ::
        factsFrom [465, 466, 473] (Control.valueOf P L g w d)), p.1 ≠ 3144 := by
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | rfl | hp
      · decide
      · show (467 : Nat) ≠ 3144; decide
      · show (2880 : Nat) ≠ 3144; decide
      · exact Control.fresh_live (by decide) p hp
    exact ⟨_, runOneLocal (op := pack208)
      (codeTable_at Paths0.path_entry_51_ok (i := 0) rfl) rfl ht
      (exec_pack208_ok hpc h rfl), At.set ht hfr⟩
  exact ⟨_, (arrLSetupBase d x sk).comp ((arrLSetupRings d x sk).comp
    ((arrLSetupCount d x sk).weaken_end (fun _ h => arrLSetupFinish d x sk h74 h)))⟩

/-- The rest of the set-up, from the `selp` on: the statistics' initial words and the barrier's
operands (pcs 245 to 255). -/
theorem arrLSeg3 (d : Control.D) (x : BitVec 64) (sk : Value)
    (h74 : scmpi .lt .s (Control.r15 d.l0 d.l1) 64 = false) :
    ∃ n, Seg kernel Assumptions.all L g n 245
      ((476, w32 (sel (scmpi .gt .s w 1) (i32 4) (i32 0))) ::
        (Regs.w0StageWarp, .pred (scmpi .gt .s w 1)) :: (3243, scPair x) :: (467, .bits 32 x) :: (
            2880, sk) ::
        factsFrom [474, 988, 989, 990, 991, 992, 993, 994, 995, 996, 475, 2884, 465]
        (Control.valueOf P L g w (Control.loopEntry d))) 256
      ((467, .bits 32 x) :: (3243, scPair x) :: (2950, mI) :: (2955, lI) :: (2885, mxI) ::
        (2880, sk) :: factsFrom [76, 451, 452, 474, 475, 476, 972, 973, 988, 989, 990, 991, 992,
        993, 994, 995, 996, 2883, 2884, 2952, 2953]
        (Control.valueOf P L g w (Control.loopEntry d))) := by
  simp only [Control.loopEntry, h74, Bool.false_eq_true, ↓reduceIte]
  dsimp only [mI, lI, mxI, scPair]
  refine ⟨11, ?_⟩
  intro t h
  cert_path_frame h

/-- The set-up with a block (pcs 201 to 255), over the facts it reads. -/
theorem arrLCoreF (d : Control.D) (x : BitVec 64) (sk : Value)
    (h74 : scmpi .lt .s (Control.r15 d.l0 d.l1) 64 = false) :
    ∃ n, Seg kernel Assumptions.all L g n 201
      ((467, .bits 32 x) :: (2880, sk) :: factsFrom [465, 466, 473] (Control.valueOf P L g w d))
      256 ((467, .bits 32 x) :: (3243, scPair x) :: (2950, mI) :: (2955, lI) :: (2885, mxI) ::
        (2880, sk) :: factsFrom [76, 451, 452, 474, 475, 476, 972, 973, 988, 989, 990, 991, 992,
        993, 994, 995, 996, 2883, 2884, 2952, 2953]
        (Control.valueOf P L g w (Control.loopEntry d))) := by
  obtain ⟨n1, h1⟩ := arrLSeg1 (w := w) d x sk
  rw [h74] at h1
  have hb := exactBranch (K := kernel) (A := Assumptions.all) (L := L) (g := g) false
    (codeTable_at Paths0.path_entry_50_ok (i := 6) rfl)
    (F := (Regs.w0NoBlock, .pred false) :: (467, .bits 32 x) :: (2880, sk) ::
      factsFrom [465, 466, 473] (Control.valueOf P L g w d))
    bra_rule noSegments.segFreePc (List.mem_cons_self ..)
  obtain ⟨n2, h2⟩ := arrLSeg2 (w := w) d x sk h74
  obtain ⟨n3, h3⟩ := arrLSeg3 (w := w) d x sk h74
  have hs := Control.selp244 (L := L) (g := g) (scmpi .gt .s w 1)
    (F := (Regs.w0StageWarp, .pred (scmpi .gt .s w 1)) :: (3243, scPair x) :: (467, .bits 32 x) ::
      (2880, sk) :: factsFrom [474, 988, 989, 990, 991, 992, 993, 994, 995, 996, 475, 2884, 465]
      (Control.valueOf P L g w (Control.loopEntry d))) (List.mem_cons_self ..)
    (fun q hq => by
      simp only [List.mem_cons] at hq
      rcases hq with rfl | rfl | rfl | rfl | hq
      · show (75 : Nat) ≠ 476; omega
      · show (3243 : Nat) ≠ 476; omega
      · show (467 : Nat) ≠ 476; omega
      · show (2880 : Nat) ≠ 476; omega
      · exact Control.fresh_live (by decide) q hq)
  exact ⟨_, h1.comp (hb.comp (h2.comp (hs.comp h3)))⟩

/-- The set-up without a block, to the no-block test (pc 207). -/
theorem arrLSegT1 (d : Control.D) (x : BitVec 64) (sk : Value)
    (h74 : scmpi .lt .s (Control.r15 d.l0 d.l1) 64 = true) :
    ∃ n, Seg kernel Assumptions.all L g n 201
      ((467, .bits 32 x) :: (2880, sk) :: factsFrom [465, 466, 473] (Control.valueOf P L g w d))
      207 ((Regs.w0NoBlock, .pred true) :: (Regs.w0EmptyMax, .pred true) :: (2950, mI) :: (2955, lI)
          ::
        (467, .bits 32 x) :: (2880, sk) :: (2953, w32 0) :: [(2954, w32 0)]) := by
  dsimp only [mI, lI]
  have h : ∃ n, Seg kernel Assumptions.all L g n 201
      ((467, .bits 32 x) :: (2880, sk) :: factsFrom [465, 466, 473] (Control.valueOf P L g w d))
      207 ((Regs.w0NoBlock, .pred (scmpi .lt .s (Control.r15 d.l0 d.l1) 64)) :: (Regs.w0EmptyMax,
            .pred true) ::
        (2950, w32 (BitVec.ofNat 64 4048155338)) :: (2955, w32 (BitVec.ofNat 64 0)) ::
        (467, .bits 32 x) :: (2880, sk) :: (2953, w32 0) :: [(2954, w32 0)]) := by
    refine ⟨6, ?_⟩
    intro t h
    cert_path_frame h
  rwa [h74] at h

/-- The epilogue's masked moves (pcs 1150 to 1153). -/
theorem arrLSegT2 (x : BitVec 64) (sk : Value) :
    ∃ n, Seg kernel Assumptions.all L g n 1150
      ((Regs.w0NoBlock, .pred true) :: (Regs.w0EmptyMax, .pred true) :: (2950, mI) :: (2955, lI) ::
        (467, .bits 32 x) :: (2880, sk) :: (2953, w32 0) :: [(2954, w32 0)]) 1154
      ((Regs.w0EmptyMax, .pred true) :: (481, w32 4286578688) :: (1727, w32 0) :: (2880, sk) ::
        (1725, w32 9) :: (1726, w32 128) :: (2953, w32 0) :: [(2954, w32 0)]) := by
  dsimp only [mI, lI]
  refine ⟨4, ?_⟩
  intro t h
  cert_path_frame h

theorem arrL_lookup_off {a b : List (Nat × Value)} {r : Nat} (h : r ∉ a.map Prod.fst) :
    (a ++ b).lookup r = b.lookup r := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    obtain ⟨k, v⟩ := p
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : (r == k) = false := by simpa using h.1
    simp only [List.cons_append, List.lookup_cons, hne]
    exact ih h.2

/-- A register that neither state-dependent part of the value table names has the same value in
every state. -/
theorem arrL_valueOf_off {d d' : Control.D} {r : Nat}
    (h1 : r ∉ (Control.valuesLen d).map Prod.fst)
    (h2 : r ∉ (Control.valuesLoop L w d).map Prod.fst)
    (h3 : r ∉ (Control.valuesLen d').map Prod.fst)
    (h4 : r ∉ (Control.valuesLoop L w d').map Prod.fst) :
    Control.valueOf P L g w d r = Control.valueOf P L g w d' r := by
  simp only [Control.valueOf, Control.values, List.append_assoc]
  rw [arrL_lookup_off h1, arrL_lookup_off h2, arrL_lookup_off h3, arrL_lookup_off h4]

/-- The registers the set-up leaves alone (and the epilogue entry's), of the control table. -/
@[expose]
def arrLKeep : List Nat :=
  [459, 460, 463, 465, 469, 471, 472, 2991, 2992, 2993, 2994, 2995, 2996, 2997, 2998, 2999, 3001]

/-- The positions the set-up's two arms cross (the epilogue's masked moves included). -/
@[expose]
def arrLS : List Nat := List.range' 201 55 ++ [1150, 1151, 1152, 1153]

/-- The registers `arrLKeep` have the same value before and after the set-up. -/
theorem arrL_keep_eq (d d' : Control.D) : ∀ r ∈ arrLKeep,
    Control.valueOf P L g w d r = Control.valueOf P L g w d' r := by
  intro r hr
  simp only [arrLKeep, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;>
  exact arrL_valueOf_off (by simp [Control.valuesLen]) (by simp [Control.valuesLoop])
    (by simp [Control.valuesLen]) (by simp [Control.valuesLoop])

/-- **The set-up with a block** (pcs 201 to 255) on the control table. -/
theorem arrLWinF (d : Control.D) (x : BitVec 64) (sk : Value)
    (h74 : scmpi .lt .s (Control.r15 d.l0 d.l1) 64 = false) :
    ∃ n, Seg kernel Assumptions.all L g n 201
      (factsFrom (Control.ctlLive 200) (Control.valueOf P L g w d) ++ f_set x sk) 256
      (Control.facts P L g w (Control.loopEntry d) ++ f_car x mI lI mxI sk) := by
  obtain ⟨n, h⟩ := arrLCoreF (P := P) (L := L) (g := g) (w := w) d x sk h74
  have hf := Control.frameControl (H := factsFrom arrLKeep (Control.valueOf P L g w d))
    (S := arrLS) (by rw [factsFrom_keys]; kernel_rfl)
    (by kernel_rfl) h
  have hpc : (Control.loopEntry d).site.pc = 256 := by simp [Control.loopEntry, h74, Site.pc]
  refine ⟨n, (hf.weaken_start fun R hR => ?_).weaken_end fun R hR => ?_⟩
  · obtain ⟨hc, hs⟩ := (holds_append _ _ _).mp hR
    obtain ⟨h1, h2, -⟩ := hs
    exact (holds_append _ _ _).mpr ⟨⟨h1, h2, holds_factsFrom_mono hc (by decide +kernel)⟩,
      holds_factsFrom_mono hc (by decide +kernel)⟩
  · obtain ⟨hE, hK⟩ := (holds_append _ _ _).mp hR
    have hK' : Holds R (factsFrom arrLKeep (Control.valueOf P L g w (Control.loopEntry d))) := by
      have : factsFrom arrLKeep (Control.valueOf P L g w d) =
          factsFrom arrLKeep (Control.valueOf P L g w (Control.loopEntry d)) := by
        unfold factsFrom
        exact List.map_congr_left fun r hr => by rw [arrL_keep_eq d _ r hr]
      rwa [this] at hK
    obtain ⟨h467, h3243, h2950, h2955, h2885, h2880, hW⟩ := hE
    have hall : Holds R (factsFrom ([76, 451, 452, 474, 475, 476, 972, 973, 988, 989, 990, 991,
        992, 993, 994, 995, 996, 2883, 2884, 2952, 2953] ++ arrLKeep)
        (Control.valueOf P L g w (Control.loopEntry d))) := by
      unfold factsFrom
      rw [List.map_append]
      exact (holds_append _ _ _).mpr ⟨hW, hK'⟩
    unfold Control.facts
    rw [hpc]
    exact (holds_append _ _ _).mpr ⟨holds_factsFrom_mono hall (by decide +kernel),
      ⟨h467, h3243, h2950, h2955, h2885, h2880, trivial⟩⟩

/-- The registers of the empty entry's epilogue barrier, after the set-up. -/
theorem arrL_vals_T (d : Control.D) :
    Control.valueOf P L g w (Control.loopEntry d) 1725 = w32 9 ∧
    Control.valueOf P L g w (Control.loopEntry d) 1726 = w32 128 := by
  constructor <;>
  · simp only [Control.valueOf, Control.values, List.append_assoc]
    rw [arrL_lookup_off (by simp [Control.valuesLen]),
      arrL_lookup_off (by simp [Control.valuesLoop])]
    rfl

theorem arrL_vals_T2 (d : Control.D)
    (h74 : scmpi .lt .s (Control.r15 d.l0 d.l1) 64 = true) :
    Control.valueOf P L g w (Control.loopEntry d) 2953 = w32 0 ∧
    Control.valueOf P L g w (Control.loopEntry d) 2954 = w32 0 := by
  simp only [Control.loopEntry, h74, ↓reduceIte]
  constructor <;>
  · simp only [Control.valueOf, Control.values, List.append_assoc]
    rw [arrL_lookup_off (by simp [Control.valuesLen])]
    simp [Control.valuesLoop]
    rfl

/-- **The set-up without a block** (pcs 201 to 207 and 1150 to 1153) on the control table. -/
theorem arrLWinT (d : Control.D) (x : BitVec 64) (sk : Value)
    (h74 : scmpi .lt .s (Control.r15 d.l0 d.l1) 64 = true) :
    ∃ n, Seg kernel Assumptions.all L g n 201
      (factsFrom (Control.ctlLive 200) (Control.valueOf P L g w d) ++ f_set x sk) 1154
      (Control.facts P L g w (Control.loopEntry d) ++
        f_exit (lookupD (f_car x mI lI mxI sk))) := by
  obtain ⟨n1, h1⟩ := arrLSegT1 (P := P) (L := L) (g := g) (w := w) d x sk h74
  obtain ⟨n2, h2⟩ := arrLSegT2 (L := L) (g := g) x sk
  have hb := exactBranch (K := kernel) (A := Assumptions.all) (L := L) (g := g) true
    (codeTable_at Paths0.path_entry_50_ok (i := 6) rfl)
    (F := (Regs.w0NoBlock, .pred true) :: (Regs.w0EmptyMax, .pred true) :: (2950, mI) :: (2955, lI)
        ::
        (467, .bits 32 x) :: (2880, sk) :: (2953, w32 0) :: [(2954, w32 0)])
    bra_rule noSegments.segFreePc (List.mem_cons_self ..)
  have h := h1.comp (hb.comp h2)
  have hf := Control.frameControl (H := factsFrom arrLKeep (Control.valueOf P L g w d))
    (S := arrLS) (by rw [factsFrom_keys]; kernel_rfl)
    (by kernel_rfl) h
  have hpc : (Control.loopEntry d).site.pc = 1154 := by simp [Control.loopEntry, h74, Site.pc]
  have hE : f_exit (lookupD (f_car x mI lI mxI sk)) =
      [(Regs.w0EmptyMax, .pred true), (481, w32 4286578688), (1727, w32 0), (2880,
            sk)] := by kernel_rfl
  obtain ⟨v25, v26⟩ := arrL_vals_T (P := P) (L := L) (g := g) (w := w) d
  obtain ⟨v53, v54⟩ := arrL_vals_T2 (P := P) (L := L) (g := g) (w := w) d h74
  refine ⟨_, (hf.weaken_start fun R hR => ?_).weaken_end fun R hR => ?_⟩
  · obtain ⟨hc, hs⟩ := (holds_append _ _ _).mp hR
    obtain ⟨h1, h2, -⟩ := hs
    exact (holds_append _ _ _).mpr ⟨⟨h1, h2, holds_factsFrom_mono hc (by decide +kernel)⟩,
      holds_factsFrom_mono hc (by decide +kernel)⟩
  · obtain ⟨hE', hK⟩ := (holds_append _ _ _).mp hR
    have hK' : Holds R (factsFrom arrLKeep (Control.valueOf P L g w (Control.loopEntry d))) := by
      have : factsFrom arrLKeep (Control.valueOf P L g w d) =
          factsFrom arrLKeep (Control.valueOf P L g w (Control.loopEntry d)) := by
        unfold factsFrom
        exact List.map_congr_left fun r hr => by rw [arrL_keep_eq d _ r hr]
      rwa [this] at hK
    obtain ⟨h138, h481, h1727, h2880, h1725, h1726, h2953, h2954, -⟩ := hE'
    have hn : Holds R (factsFrom [1725, 1726, 2953, 2954]
        (Control.valueOf P L g w (Control.loopEntry d))) := by
      refine ⟨?_, ?_, ?_, ?_, trivial⟩
      · show R 1725 = some (Control.valueOf P L g w (Control.loopEntry d) 1725)
        rw [v25]; exact h1725
      · show R 1726 = some (Control.valueOf P L g w (Control.loopEntry d) 1726)
        rw [v26]; exact h1726
      · show R 2953 = some (Control.valueOf P L g w (Control.loopEntry d) 2953)
        rw [v53]; exact h2953
      · show R 2954 = some (Control.valueOf P L g w (Control.loopEntry d) 2954)
        rw [v54]; exact h2954
    have hall : Holds R (factsFrom (arrLKeep ++ [1725, 1726, 2953, 2954])
        (Control.valueOf P L g w (Control.loopEntry d))) := by
      unfold factsFrom
      rw [List.map_append]
      exact (holds_append _ _ _).mpr ⟨hK', hn⟩
    unfold Control.facts
    rw [hpc, hE]
    exact (holds_append _ _ _).mpr ⟨holds_factsFrom_mono hall (by decide +kernel),
      ⟨h138, h481, h1727, h2880, trivial⟩⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
public import Kernels.TmlFa4Fwd.Proof.Ref.ValuesSoft
public import Kernels.TmlFa4Fwd.Proof.Math.Online
public import Kernels.TmlFa4Fwd.Proof.Ref.BiasReads
import Kernels.TmlFa4Fwd.Proof.Ref.FactsSched
import Kernels.TmlFa4Fwd.Proof.Cert.Shard4
import Lemmas.V5.Cert.ShardLookup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

public section

/-! # The softmax lanes' open values (`SoftOpen`)

A finished lane's rounds (`RdC.rounds_of`), their explicit fold steps (`Softmax.Data.stepM`,
`stepX`, `stepF`) and the per-round links: weights (`laneW_of`), stored factors (`laneF_of`),
final words (`laneEnd_of`) and P stores (`laneP_of`), assembled into `softOpenR_reads`. -/

/-! # The online fold of a softmax lane's round sequence

`fold_of_steps`: a sequence of round results — the first round's (`RFirst`) and the later
rounds' (`RStep`: previous maximum and sum words, the round's subtracted maximum `M`, scores `x`
and rescale factor `f`) — gives `PTX.Numeric.OnlineFold.Fold` with weights `Math.weight σ ∘ x`,
probabilities `Math.prob σ M ∘ x` and scales `Math.scale σ ∘ M`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.Kernels.TmlFa4Fwd.Proof

noncomputable section

/-- The first round's result words: the row sum is the scale of `M` times the round's weights,
and the maximum word is `M`, or `-∞` with every score masked. -/
@[expose] def RFirst (σ : ℝ) (m' l' : Value) (M : ℝ) (x : Nat → EReal) : Prop :=
  l' = .float .f32 (Math.scale σ (M : EReal) * ∑ k ∈ Finset.range 128, Math.weight σ (x k)) ∧
    (m' = .float .f32 M ∨ (m' = SoftOps.ninfB ∧ ∀ k < 128, x k = ⊥))

/-- A later round's result words from the previous maximum `m` and sum `l`: the factor `f`
rescales the sum (`f ≤ 1`; the ratio of the scales from a finite maximum, `0` from `-∞`), the
new sum adds the scale of `M` times the round's weights, and the new maximum word is `M`, or
`-∞` with every score masked and a `-∞` previous maximum. -/
@[expose] def RStep (σ : ℝ) (m l m' l' : Value) (M : ℝ) (x : Nat → EReal) (f : ℝ) : Prop :=
  (∃ lr : ℝ, l = .float .f32 lr ∧ l' = .float .f32
    (lr * f + Math.scale σ (M : EReal) * ∑ k ∈ Finset.range 128, Math.weight σ (x k))) ∧
  f ≤ 1 ∧
  ((∃ mr : ℝ, m = .float .f32 mr ∧ f = Math.scale σ (M : EReal) / Math.scale σ (mr : EReal)) ∨
    (m = SoftOps.ninfB ∧ f = 0)) ∧
  (m' = .float .f32 M ∨
    (m' = SoftOps.ninfB ∧ (∀ k < 128, x k = ⊥) ∧ m = SoftOps.ninfB))

private theorem float_inj {a b : ℝ} (h : (Value.float .f32 a) = .float .f32 b) : a = b := by
  cases h; rfl

private theorem float_ne_bot (a : ℝ) : (Value.float .f32 a) ≠ SoftOps.ninfB := by
  intro h; cases h

/-- **The online fold of a round sequence**: the result words `mv u`, `lv u` of rounds
`0 … n - 1` (the first `RFirst`, the later ones `RStep` from the previous round's words) give the
protocol's fold, with the last row sum. -/
theorem fold_of_steps (σ : ℝ) (n : Nat) (hn : 0 < n) (mv lv : Nat → Value) (M : Nat → ℝ)
    (x : Nat → Nat → EReal) (f : Nat → ℝ) (hf0 : f 0 ≤ 1)
    (h0 : RFirst σ (mv 0) (lv 0) (M 0) (x 0))
    (hs : ∀ u, u + 1 < n → RStep σ (mv u) (lv u) (mv (u + 1)) (lv (u + 1)) (M (u + 1))
      (x (u + 1)) (f (u + 1))) :
    ∃ s : Nat → ℝ, (∀ u < n, lv u = .float .f32 (s u)) ∧
      PTX.Numeric.OnlineFold.Fold n (fun u k => Math.weight σ (x u k))
        (fun u k => Math.prob σ (M u : EReal) (x u k))
        (Math.scale σ ∘ fun u => (M u : EReal)) f (s (n - 1)) := by
  classical
  -- the real sums
  let s : Nat → ℝ := fun u => if h : ∃ r : ℝ, lv u = .float .f32 r then h.choose else 0
  have hs_of : ∀ u r, lv u = .float .f32 r → s u = r := by
    intro u r h
    have hex : ∃ r : ℝ, lv u = .float .f32 r := ⟨r, h⟩
    simp only [s, hex, dite_true]
    exact float_inj (hex.choose_spec.symm.trans h)
  -- the `-∞` invariant: a `-∞` maximum word means every score so far is masked
  have hbot : ∀ u < n, mv u = SoftOps.ninfB → ∀ v ≤ u, ∀ k < 128, x v k = ⊥ := by
    intro u
    induction u with
    | zero =>
      intro _ hm v hv k hk
      obtain rfl : v = 0 := by omega
      rcases h0.2 with h | ⟨-, h⟩
      · exact absurd (h.symm.trans hm) (float_ne_bot _)
      · exact h k hk
    | succ u ih =>
      intro hu hm v hv k hk
      rcases (hs u hu).2.2.2 with h | ⟨-, hx, hm'⟩
      · exact absurd (h.symm.trans hm) (float_ne_bot _)
      · rcases Nat.lt_or_ge v (u + 1) with hv' | hv'
        · exact ih (by omega) hm' v (by omega) k hk
        · obtain rfl : v = u + 1 := by omega
          exact hx k hk
  have hlv : ∀ u < n, lv u = .float .f32 (s u) := by
    intro u hu
    cases u with
    | zero => rw [h0.1, hs_of 0 _ h0.1]
    | succ u =>
      obtain ⟨⟨lr, -, hl'⟩, -⟩ := hs u hu
      rw [hl', hs_of _ _ hl']
  refine ⟨s, hlv, ?_⟩
  refine Math.fold_of_rounds σ n hn (fun u => (M u : EReal)) x f s ?_ ?_ ?_ ?_
  · rw [Softmax.rowSumT_eq, zero_add, hs_of 0 _ h0.1]
    exact (Math.sum_prob σ _ (x 0)).symm
  · intro u hu
    obtain ⟨⟨lr, hl, hl'⟩, -⟩ := hs u hu
    rw [Softmax.rowSumT_eq, hs_of _ _ hl', hs_of _ _ hl]
    exact congrArg _ (Math.sum_prob σ _ (x (u + 1))).symm
  · intro u hu
    obtain ⟨-, -, hfr, -⟩ := hs u hu
    rcases hfr with ⟨mr, hm, hf⟩ | ⟨hm, -⟩
    · left
      rw [hf]
      congr 2
      -- the previous round's subtracted maximum is the maximum word
      rcases (if h : u = 0 then .inl h else .inr h : u = 0 ∨ u ≠ 0) with rfl | hu0
      · rcases h0.2 with h | ⟨h, -⟩
        · exact congrArg _ (float_inj (h.symm.trans hm)).symm
        · exact absurd (hm.symm.trans h) (float_ne_bot _)
      · obtain ⟨w, rfl⟩ : ∃ w, u = w + 1 := ⟨u - 1, by omega⟩
        rcases (hs w (by omega)).2.2.2 with h | ⟨h, -⟩
        · exact congrArg _ (float_inj (h.symm.trans hm)).symm
        · exact absurd (hm.symm.trans h) (float_ne_bot _)
    · exact .inr (hbot u (by omega) hm)
  · intro u hu
    cases u with
    | zero => exact hf0
    | succ u => exact (hs u hu).2.1

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data

/-! ## The rounds as steps of the fold -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.Kernels.TmlFa4Fwd.Proof

noncomputable section

/-- **The first round is a fold step**: scores `xF`, subtracted maximum the guarded maximum. -/
theorem first_step {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V) :
    RFirst (abiFloat p.scaleLog2Bits) (endM p L g .first v) (endL p L g .first v)
      (gBA (maxTR (xF p L g v (abiFloat p.invScaleBits))))
      (xF p L g v (abiFloat p.invScaleBits)) := by
  refine ⟨fE_scale hp g v, ?_⟩
  change vFA p L g v 7256 = _ ∨ (vFA p L g v 7256 = _ ∧ _)
  rw [fa_max hp g v]
  have hne := maxTR_ne_top _ fun n _ => xF_ne_top p L g v (invScale_pair hp).2 n
  generalize hX : maxTR (xF p L g v (abiFloat p.invScaleBits)) = X at hne ⊢
  by_cases hb : X = ⊥
  · subst hb
    right
    constructor
    · exact SoftOps.erealValue_botP
    · intro k hk
      have := le_maxTR (xF p L g v (abiFloat p.invScaleBits)) k hk
      rw [hX] at this
      exact le_bot_iff.mp this
  · left
    obtain ⟨r, rfl⟩ : ∃ r : ℝ, X = r := ⟨_, (EReal.coe_toReal hne hb).symm⟩
    simp only [gBA, EReal.coe_ne_bot, ↓reduceIte, EReal.toReal_coe]
    exact TraceSoft.erealValue_coeR r

/-- **A plain round from a finite maximum is a fold step**: scores `pbScore`, subtracted
maximum the round's new maximum, factor `1` (kept) or `2 ^ (σ (m - M))`. -/
theorem plain_step {p : Params} {L : Launch} {m0 : Mem0} (hp : Pre p L m0) (g : Nat) (v : V)
    {m l : ℝ} (hm : v.m = .float .f32 m) (hl : v.l = .float .f32 l) :
    let σ := abiFloat p.scaleLog2Bits
    let keep := -8 ≤ σ * (m - maxPA v m)
    RStep σ v.m v.l (endM p L g .plain v) (endL p L g .plain v)
      (if keep then m else maxPA v m) (fun k => (pbScore v k : EReal))
      (if keep then 1 else Real.rpow 2 (σ * (m - maxPA v m))) := by
  intro σ keep
  obtain ⟨h1, -, h3⟩ := plain_round hp g v hm hl
  have hσ := (scale_read hp).2
  refine ⟨⟨l, hl, ?_⟩, factor_le_one hσ (le_maxPA v m) _, .inl ⟨m, hm, ?_⟩, .inl h1⟩
  · rw [h3, sumPE_scale]
  · exact factor_ratio σ m (maxPA v m) keep

/-- **A plain round after an all-masked maximum is a fold step** with factor `0`. -/
theorem plain_step_ninf {p : Params} {L : Launch} {m0 : Mem0} (hp : Pre p L m0) (g : Nat)
    (v : V) {l : ℝ} (hm : v.m = SoftOps.ninfB) (hl : v.l = .float .f32 l) :
    RStep (abiFloat p.scaleLog2Bits) v.m v.l (endM p L g .plain v) (endL p L g .plain v)
      (maxPA v (v.sv 0 0)) (fun k => (pbScore v k : EReal)) 0 := by
  obtain ⟨-, h7256, h5514, h1492⟩ := pa_ninf p L g v hm (scale_read hp).1 (scale_read hp).2
  have hl' : vPA p L g v 7257 = .float .f32 l := by rw [vPA_7257, hl]
  have hE := pe_plain hp g v h5514 hl' h1492
  refine ⟨⟨l, hl, ?_⟩, zero_le_one, .inr ⟨hm, rfl⟩, .inl h7256⟩
  change vPE p L g v 7257 = _
  rw [hE, sumPE_scale]

/-- Every Bias score is at most the round's maximum. -/
theorem xB_le_maxBA (v : V) (m : EReal) (ib : ℝ) : ∀ n < 128, xB v ib n ≤ maxBA v m ib := by
  intro n hn
  interval_cases n <;> simp only [xB, maxBA, le_max_iff, le_refl, true_or, or_true]

theorem pw_le_one {σ : ℝ} (hσ : 0 < σ) {m M : EReal} (hM : m ≤ M) (hMt : M ≠ ⊤) :
    pw ((σ : EReal) * (m + -((gBA M : ℝ) : EReal))) ≤ 1 := by
  induction m using EReal.rec with
  | bot =>
    rw [EReal.bot_add, EReal.coe_mul_bot_of_pos hσ]
    simp [pw]
  | top => exact absurd (top_le_iff.mp hM) hMt
  | coe r =>
    have hMb : M ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot r) hM
    obtain ⟨R, rfl⟩ : ∃ R : ℝ, M = R := ⟨_, (EReal.coe_toReal hMt hMb).symm⟩
    simp only [gBA, EReal.coe_ne_bot, ↓reduceIte, EReal.toReal_coe]
    rw [← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_mul]
    simp only [pw, EReal.coe_ne_bot, ↓reduceIte, EReal.toReal_coe, Real.rpow_eq_pow]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    have := EReal.coe_le_coe_iff.mp hM
    nlinarith

theorem scl_eq (p : Params) : ((-Softmax.scl p : ℚ) : ℝ) = -abiFloat p.scaleLog2Bits := by
  simp only [Softmax.scl, abiFloat]; push_cast; ring

set_option maxRecDepth 100000 in
/-- **A Bias round is a fold step**: scores `xB`, subtracted maximum `m` (kept) or the guarded
new maximum, factor `1` (kept) or `2 ^ X`. -/
theorem bias_step {p : Params} {L : Launch} {m0 : Mem0} (hp : Pre p L m0) (g : Nat) (v : V)
    {m : EReal} (hmt : m ≠ ⊤) (hm : v.m = Assumption.erealValue .f32 m) {l : ℝ}
    (hl : v.l = .float .f32 l) :
    let ib := abiFloat p.invScaleBits
    let σ := abiFloat p.scaleLog2Bits
    let M := maxBA v m ib
    let X : EReal := (σ : EReal) * (m + -((gBA M : ℝ) : EReal))
    RStep σ v.m v.l (endM p L g .bias v) (endL p L g .bias v)
      (if ((-8 : ℝ) : EReal) ≤ X then m.toReal else gBA M) (xB v ib)
      (if ((-8 : ℝ) : EReal) ≤ X then 1 else pw X) := by
  intro ib σ M X
  obtain ⟨hib, hib0⟩ := invScale_pair hp
  obtain ⟨hσ, hσ0⟩ := scale_word hp
  have hib' : SoftOps.pairRead (inB p L g v 7896) =
      some (.ok (((abiFloat p.invScaleBits : ℝ) : EReal), ((abiFloat p.invScaleBits : ℝ) :
        EReal))) := by
    simp only [inB]; exact hib
  have hσ' : Assumption.readEReal .f32 (inB p L g v 7132) =
      some (.ok ((abiFloat p.scaleLog2Bits : ℝ) : EReal)) := by
    simp only [inB]; exact hσ
  obtain ⟨-, h7256, h1362⟩ := ba_closed p L g v hm hmt hib' hib0 hσ' hσ0
  have ha := ba_a p L g v hm hmt hib' hib0 hσ' hσ0
  have hMt := maxBA_ne_top v hmt hib0
  have hXt := TraceSoft.x_ne_top hσ0 hmt (gBA (maxBA v m (abiFloat p.invScaleBits)))
  have hσ2 : SoftOps.pairRead (joinValue (inBB p L g v 7132) (inBB p L g v 7132)) =
      some (.ok (((abiFloat p.scaleLog2Bits : ℝ) : EReal), ((abiFloat p.scaleLog2Bits : ℝ) :
        EReal))) := by
    rw [inBB_of (r := 7132) (by decide) (by decide), TraceSoft.vBA_7132]
    exact scale_pair hp
  -- the rescaled previous sum
  have hlf : SoftOps.mulE (vBA p L g v 7257) (vBA p L g v 1362) =
      .ok (.float .f32 (l * (if ((-8 : ℝ) : EReal) ≤ X then 1 else pw X))) := by
    rw [TraceSoft.vBA_7257, hl, h1362]
    split_ifs
    · exact SoftOps.mulE_fone l
    · rw [ex2E_pw hXt, SoftOps.okVal_ok]
      exact SoftOps.mulE_ff _ _
  have ha' : SoftOps.mulE (inBB p L g v 4565) (inBB p L g v 1230) = .ok (.float .f32
      ((if ((-8 : ℝ) : EReal) ≤ X then m.toReal else gBA M) * -σ)) := by
    rw [ha, scl_eq]
  have hE : vBE p L g v 7257 = .float .f32
      (l * (if ((-8 : ℝ) : EReal) ≤ X then 1 else pw X) +
        sumB v ib σ ((if ((-8 : ℝ) : EReal) ≤ X then m.toReal else gBA M) * -σ)) := by
    cases hb : bPath p L g v
    · rw [← vB3h_7257 p L g v hb, ← vB3h_1362 p L g v hb] at hlf
      exact bEh p L g v hb hib' hib0 hσ0 hσ2 ha' hlf
    · rw [← vB3s_7257 p L g v hb, ← vB3s_1362 p L g v hb] at hlf
      exact bEs p L g v hb hib' hib0 hσ0 hσ2 ha' hlf
  have hmM : m ≤ M := le_maxBA v m ib
  refine ⟨⟨l, hl, ?_⟩, ?_, ?_, ?_⟩
  · change vBE p L g v 7257 = _
    rw [hE, sumB_scale v hib0 hσ0]
  · split_ifs
    · exact le_rfl
    · exact pw_le_one hσ0 hmM hMt
  · induction m using EReal.rec with
    | top => exact absurd rfl hmt
    | bot =>
      right
      refine ⟨by rw [hm]; exact SoftOps.erealValue_botP, ?_⟩
      have hX : X = ⊥ := by
        show (σ : EReal) * (⊥ + _) = ⊥
        rw [EReal.bot_add]; exact EReal.coe_mul_bot_of_pos hσ0
      have hk : ¬ ((-8 : ℝ) : EReal) ≤ X := by rw [hX]; simp [le_bot_iff]
      rw [hX] at hk ⊢; simp [pw]
    | coe r =>
      left
      refine ⟨r, by rw [hm]; exact TraceSoft.erealValue_coeR r, ?_⟩
      have hMb : M ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot r) hmM
      obtain ⟨R, hR⟩ : ∃ R : ℝ, M = R := ⟨_, (EReal.coe_toReal hMt hMb).symm⟩
      have hg : gBA M = R := by simp [gBA, hR]
      split_ifs with hk
      · simp only [EReal.toReal_coe]
        exact (div_self (Math.scale_pos _ _).ne').symm
      · rw [hg, Math.scale_ratio]
        simp only [X, hg, pw]
        rw [← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_mul]
        simp only [EReal.coe_ne_bot, ↓reduceIte, EReal.toReal_coe]
  · change vBA p L g v 7256 = _ ∨ (vBA p L g v 7256 = _ ∧ _)
    rw [h7256]
    split_ifs with hk
    · left
      induction m using EReal.rec with
      | top => exact absurd rfl hmt
      | bot =>
        exfalso
        have hX : X = ⊥ := by
          show (σ : EReal) * (⊥ + _) = ⊥
          rw [EReal.bot_add]; exact EReal.coe_mul_bot_of_pos hσ0
        have hk2 : ((-8 : ℝ) : EReal) ≤ X := hk
        rw [hX] at hk2; simp [le_bot_iff] at hk2
      | coe r => simp only [EReal.toReal_coe]; exact TraceSoft.erealValue_coeR r
    · by_cases hMb : M = ⊥
      · right
        have hMb' : maxBA v m (ib : EReal) = ⊥ := hMb
        refine ⟨by rw [hMb']; exact SoftOps.erealValue_botP, fun k hk' => ?_, ?_⟩
        · have := xB_le_maxBA v m ib k hk'
          rw [hMb'] at this
          exact le_bot_iff.mp this
        · have : m = ⊥ := le_bot_iff.mp (calc m ≤ M := hmM
            _ = ⊥ := hMb)
          rw [hm, this]; exact SoftOps.erealValue_botP
      · left
        obtain ⟨R, hR⟩ : ∃ R : ℝ, M = R := ⟨_, (EReal.coe_toReal hMt hMb).symm⟩
        have hg : gBA M = R := by simp [gBA, hR]
        show Assumption.erealValue .f32 M = _
        rw [hg, hR]; exact TraceSoft.erealValue_coeR R

/-- **Every later round is a fold step** from words in form (`TraceSoft.MInvML`). -/
theorem later_step {p : Params} {L : Launch} {m0 : Mem0} (hp : Pre p L m0) (g : Nat) {r : Rd}
    (hr : r ≠ .first) (v : V) (hv : TraceSoft.MInvML v.m v.l) :
    ∃ (M : ℝ) (x : Nat → EReal) (f : ℝ),
      RStep (abiFloat p.scaleLog2Bits) v.m v.l (endM p L g r v) (endL p L g r v) M x f := by
  obtain ⟨⟨m, hmt, hm⟩, l, -, hl⟩ := hv
  cases r with
  | first => exact absurd rfl hr
  | bias => exact ⟨_, _, _, bias_step hp g v hmt hm hl⟩
  | plain =>
    induction m using EReal.rec with
    | top => exact absurd rfl hmt
    | bot =>
      exact ⟨_, _, _, plain_step_ninf hp g v (hm.trans SoftOps.erealValue_botP) hl⟩
    | coe y =>
      exact ⟨_, _, _, plain_step hp g v (hm.trans (TraceSoft.erealValue_coeR y)) hl⟩

/-- **The fold of a lane's rounds**: round data `V u` with kinds `r u` (the first round first,
then Bias or plain rounds), each later round starting from the previous round's end words in
form, give the protocol's fold with the last row sum. -/
theorem lane_fold {p : Params} {L : Launch} {m0 : Mem0} (hp : Pre p L m0) (g : Nat) (n : Nat)
    (hn : 0 < n) (V : Nat → V) (r : Nat → Rd) (hr0 : r 0 = .first)
    (hr : ∀ u, 0 < u → r u ≠ .first)
    (hm : ∀ u, u + 1 < n → (V (u + 1)).m = endM p L g (r u) (V u))
    (hl : ∀ u, u + 1 < n → (V (u + 1)).l = endL p L g (r u) (V u))
    (hv : ∀ u, 0 < u → u < n → TraceSoft.MInvML (V u).m (V u).l) :
    ∃ (M : Nat → ℝ) (x : Nat → Nat → EReal) (f : Nat → ℝ) (s : Nat → ℝ),
      (∀ u < n, endL p L g (r u) (V u) = .float .f32 (s u)) ∧
      PTX.Numeric.OnlineFold.Fold n (fun u k => Math.weight (abiFloat p.scaleLog2Bits) (x u k))
        (fun u k => Math.prob (abiFloat p.scaleLog2Bits) (M u : EReal) (x u k))
        (Math.scale (abiFloat p.scaleLog2Bits) ∘ fun u => (M u : EReal)) f (s (n - 1)) := by
  classical
  have hstep : ∀ u, 0 < u → u < n → ∃ (M : ℝ) (x : Nat → EReal) (f : ℝ),
      RStep (abiFloat p.scaleLog2Bits) (V u).m (V u).l (endM p L g (r u) (V u))
        (endL p L g (r u) (V u)) M x f :=
    fun u hu hun => later_step hp g (hr u hu) (V u) (hv u hu hun)
  let M : Nat → ℝ := fun u => if h : 0 < u ∧ u < n then (hstep u h.1 h.2).choose
    else gBA (maxTR (xF p L g (V 0) (abiFloat p.invScaleBits)))
  let x : Nat → Nat → EReal := fun u => if h : 0 < u ∧ u < n then
      (hstep u h.1 h.2).choose_spec.choose
    else xF p L g (V 0) (abiFloat p.invScaleBits)
  let f : Nat → ℝ := fun u => if h : 0 < u ∧ u < n then
      (hstep u h.1 h.2).choose_spec.choose_spec.choose else 1
  have hS : ∀ u, 0 < u → u < n → RStep (abiFloat p.scaleLog2Bits) (V u).m (V u).l
      (endM p L g (r u) (V u)) (endL p L g (r u) (V u)) (M u) (x u) (f u) := by
    intro u hu hun
    have h : 0 < u ∧ u < n := ⟨hu, hun⟩
    simp only [M, x, f, h, and_self, dite_true]
    exact (hstep u hu hun).choose_spec.choose_spec.choose_spec
  have h0 : RFirst (abiFloat p.scaleLog2Bits) (endM p L g (r 0) (V 0)) (endL p L g (r 0) (V 0))
      (M 0) (x 0) := by
    simp only [M, x, lt_irrefl, false_and, dite_false, hr0]
    exact first_step hp g (V 0)
  obtain ⟨s, hs, hF⟩ := fold_of_steps (abiFloat p.scaleLog2Bits) n hn
    (fun u => endM p L g (r u) (V u)) (fun u => endL p L g (r u) (V u)) M x f
    (by simp only [f, lt_irrefl, false_and, dite_false, le_refl]) h0 (fun u hu => by
      have := hS (u + 1) (by omega) hu
      rw [hm u hu, hl u hu] at this
      exact this)
  exact ⟨M, x, f, s, hs, hF⟩

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data

/-! # The P-store words of the Bias and plain rounds, and `Bf16Pair` -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.SoftOps

noncomputable section

/-- A pair of BF16 numbers packs them as `Iface.Bf16Pair` (low half first). -/
theorem bf16Pair_pair (x y : ℝ) :
    Iface.Bf16Pair (.pair (.float .bf16 x) (.float .bf16 y)) x y := by
  refine ⟨rfl, fun z hz => ⟨?_, ?_⟩⟩
  · simp [Value.byteAt, Value.bytes, FloatFmt.bytes, hz]
  · have h2 : ¬ (2 + z < 2) := by omega
    simp [Value.byteAt, Value.bytes, FloatFmt.bytes, h2]

/-- The plain round's probability of P column `n`: `2 ^ (σ S - σ M)` for the score of load
`n / 32`, element `n % 32`. -/
@[expose] def PcolP (p : Params) (v : V) (M : ℝ) (n : Nat) : ℝ :=
  Real.rpow 2 ((v.sv ⟨n / 32 % 4, Nat.mod_lt _ (by decide)⟩ (n % 32)) *
    abiFloat p.scaleLog2Bits + (M * (-abiFloat p.scaleLog2Bits)))

/-- The Bias round's probability of P column `n` (element `n % 2` of word `n / 2`). -/
@[expose] def PcolB (v : V) (ibr σ a : ℝ) (n : Nat) : ℝ :=
  pw (bel v (n / 2 / 4) (2 * (n / 2 % 4) + n % 2) ibr (n / 2) (n % 2) * (σ : EReal) +
    (a : EReal))

theorem pwB_eq (v : V) (ibr σ a : ℝ) (i : Nat) :
    pwB v ibr σ a i = .pair (.float .bf16 (PcolB v ibr σ a (2 * i)))
      (.float .bf16 (PcolB v ibr σ a (2 * i + 1))) := by
  have h1 : 2 * i / 2 = i := by omega
  have h2 : (2 * i + 1) / 2 = i := by omega
  have h3 : 2 * i % 2 = 0 := by omega
  have h4 : (2 * i + 1) % 2 = 1 := by omega
  simp only [pwB, PcolB, h1, h2, h3, h4, Nat.add_zero]

private theorem tsP0 : TraceSoft.tsSrcs (Site.pst .plain 0).pc =
    [5747, 5748, 5745, 5746, 5743, 5744, 5741, 5742,
     5739, 5740, 5737, 5738, 5735, 5736, 5733, 5734] := by decide +kernel

private theorem tsP1 : TraceSoft.tsSrcs (Site.pst .plain 1).pc =
    [5763, 5764, 5761, 5762, 5759, 5760, 5751, 5752,
     5757, 5758, 5755, 5756, 5753, 5754, 5749, 5750] := by decide +kernel

private theorem tsP2 : TraceSoft.tsSrcs (Site.pst .plain 2).pc =
    [5779, 5780, 5777, 5778, 5775, 5776, 5767, 5768,
     5773, 5774, 5771, 5772, 5769, 5770, 5765, 5766] := by decide +kernel

private theorem tsP3 : TraceSoft.tsSrcs (Site.pst .plain 3).pc =
    [5796, 5797, 5794, 5795, 5792, 5793, 5790, 5791,
     5788, 5789, 5786, 5787, 5784, 5785, 5782, 5783] := by decide +kernel

private theorem tsB0 : TraceSoft.tsSrcs (Site.pst .bias 0).pc =
    [5048, 5049, 5050, 5051, 5052, 5053, 5054, 5055,
     5056, 5057, 5058, 5059, 5060, 5061, 5062, 5063] := by decide +kernel

private theorem tsB1 : TraceSoft.tsSrcs (Site.pst .bias 1).pc =
    [5064, 5065, 5066, 5067, 5068, 5069, 5070, 5071,
     5072, 5073, 5074, 5075, 5076, 5077, 5078, 5079] := by decide +kernel

private theorem tsB2 : TraceSoft.tsSrcs (Site.pst .bias 2).pc =
    [5080, 5081, 5082, 5083, 5084, 5085, 5086, 5087,
     5088, 5089, 5090, 5091, 5092, 5093, 5094, 5095] := by decide +kernel

private theorem tsB3 : TraceSoft.tsSrcs (Site.pst .bias 3).pc =
    [5099, 5100, 5101, 5102, 5103, 5104, 5105, 5106,
     5107, 5108, 5109, 5110, 5111, 5112, 5113, 5114] := by decide +kernel

theorem tblB (p : Params) (L : Launch) (g : Nat) (v : V) :
    tbl p L g (.pst .bias 0) v = vB0 p L g v ∧ tbl p L g (.pst .bias 1) v = vB1 p L g v ∧
      tbl p L g (.pst .bias 2) v = vB2 p L g v ∧ tbl p L g (.pst .bias 3) v = vB3 p L g v := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext r <;> simp only [tbl.eq_def]

/-- **The plain round's P-store words**: word `j` of P store `q` packs the probabilities of
columns `2 (16 q + j)` and `2 (16 q + j) + 1`. -/
theorem pst_plain_vals {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) (q : Fin 4) {j : Nat} (hj : j < 16) :
    ((TraceSoft.tsSrcs (Site.pst .plain q).pc).map (tbl p L g (.pst .plain q) v))[j]? =
      some (.pair (.float .bf16 (PcolP p v M (2 * (16 * q.val + j))))
        (.float .bf16 (PcolP p v M (2 * (16 * q.val + j) + 1)))) := by
  fin_cases q <;> interval_cases j
  · show ((TraceSoft.tsSrcs (Site.pst .plain 0).pc).map (vP0 p L g v))[0]? = _
    rw [tsP0]
    show some (vP0 p L g v 5747) = _
    rw [pb5747 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 0).pc).map (vP0 p L g v))[1]? = _
    rw [tsP0]
    show some (vP0 p L g v 5748) = _
    rw [pb5748 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 0).pc).map (vP0 p L g v))[2]? = _
    rw [tsP0]
    show some (vP0 p L g v 5745) = _
    rw [pb5745 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 0).pc).map (vP0 p L g v))[3]? = _
    rw [tsP0]
    show some (vP0 p L g v 5746) = _
    rw [pb5746 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 0).pc).map (vP0 p L g v))[4]? = _
    rw [tsP0]
    show some (vP0 p L g v 5743) = _
    rw [pb5743 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 0).pc).map (vP0 p L g v))[5]? = _
    rw [tsP0]
    show some (vP0 p L g v 5744) = _
    rw [pb5744 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 0).pc).map (vP0 p L g v))[6]? = _
    rw [tsP0]
    show some (vP0 p L g v 5741) = _
    rw [pb5741 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 0).pc).map (vP0 p L g v))[7]? = _
    rw [tsP0]
    show some (vP0 p L g v 5742) = _
    rw [pb5742 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 0).pc).map (vP0 p L g v))[8]? = _
    rw [tsP0]
    show some (vP0 p L g v 5739) = _
    rw [pb5739 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 0).pc).map (vP0 p L g v))[9]? = _
    rw [tsP0]
    show some (vP0 p L g v 5740) = _
    rw [pb5740 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 0).pc).map (vP0 p L g v))[10]? = _
    rw [tsP0]
    show some (vP0 p L g v 5737) = _
    rw [pb5737 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 0).pc).map (vP0 p L g v))[11]? = _
    rw [tsP0]
    show some (vP0 p L g v 5738) = _
    rw [pb5738 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 0).pc).map (vP0 p L g v))[12]? = _
    rw [tsP0]
    show some (vP0 p L g v 5735) = _
    rw [pb5735 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 0).pc).map (vP0 p L g v))[13]? = _
    rw [tsP0]
    show some (vP0 p L g v 5736) = _
    rw [pb5736 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 0).pc).map (vP0 p L g v))[14]? = _
    rw [tsP0]
    show some (vP0 p L g v 5733) = _
    rw [pb5733 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 0).pc).map (vP0 p L g v))[15]? = _
    rw [tsP0]
    show some (vP0 p L g v 5734) = _
    rw [pb5734 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 1).pc).map (vP1 p L g v))[0]? = _
    rw [tsP1]
    show some (vP1 p L g v 5763) = _
    rw [pu5763 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 1).pc).map (vP1 p L g v))[1]? = _
    rw [tsP1]
    show some (vP1 p L g v 5764) = _
    rw [pu5764 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 1).pc).map (vP1 p L g v))[2]? = _
    rw [tsP1]
    show some (vP1 p L g v 5761) = _
    rw [pu5761 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 1).pc).map (vP1 p L g v))[3]? = _
    rw [tsP1]
    show some (vP1 p L g v 5762) = _
    rw [pu5762 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 1).pc).map (vP1 p L g v))[4]? = _
    rw [tsP1]
    show some (vP1 p L g v 5759) = _
    rw [pu5759 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 1).pc).map (vP1 p L g v))[5]? = _
    rw [tsP1]
    show some (vP1 p L g v 5760) = _
    rw [pu5760 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 1).pc).map (vP1 p L g v))[6]? = _
    rw [tsP1]
    show some (vP1 p L g v 5751) = _
    rw [pu5751 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 1).pc).map (vP1 p L g v))[7]? = _
    rw [tsP1]
    show some (vP1 p L g v 5752) = _
    rw [pu5752 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 1).pc).map (vP1 p L g v))[8]? = _
    rw [tsP1]
    show some (vP1 p L g v 5757) = _
    rw [pu5757 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 1).pc).map (vP1 p L g v))[9]? = _
    rw [tsP1]
    show some (vP1 p L g v 5758) = _
    rw [pu5758 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 1).pc).map (vP1 p L g v))[10]? = _
    rw [tsP1]
    show some (vP1 p L g v 5755) = _
    rw [pu5755 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 1).pc).map (vP1 p L g v))[11]? = _
    rw [tsP1]
    show some (vP1 p L g v 5756) = _
    rw [pu5756 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 1).pc).map (vP1 p L g v))[12]? = _
    rw [tsP1]
    show some (vP1 p L g v 5753) = _
    rw [pu5753 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 1).pc).map (vP1 p L g v))[13]? = _
    rw [tsP1]
    show some (vP1 p L g v 5754) = _
    rw [pu5754 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 1).pc).map (vP1 p L g v))[14]? = _
    rw [tsP1]
    show some (vP1 p L g v 5749) = _
    rw [pu5749 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 1).pc).map (vP1 p L g v))[15]? = _
    rw [tsP1]
    show some (vP1 p L g v 5750) = _
    rw [pu5750 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 2).pc).map (vP2 p L g v))[0]? = _
    rw [tsP2]
    show some (vP2 p L g v 5779) = _
    rw [pu5779 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 2).pc).map (vP2 p L g v))[1]? = _
    rw [tsP2]
    show some (vP2 p L g v 5780) = _
    rw [pu5780 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 2).pc).map (vP2 p L g v))[2]? = _
    rw [tsP2]
    show some (vP2 p L g v 5777) = _
    rw [pu5777 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 2).pc).map (vP2 p L g v))[3]? = _
    rw [tsP2]
    show some (vP2 p L g v 5778) = _
    rw [pu5778 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 2).pc).map (vP2 p L g v))[4]? = _
    rw [tsP2]
    show some (vP2 p L g v 5775) = _
    rw [pu5775 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 2).pc).map (vP2 p L g v))[5]? = _
    rw [tsP2]
    show some (vP2 p L g v 5776) = _
    rw [pu5776 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 2).pc).map (vP2 p L g v))[6]? = _
    rw [tsP2]
    show some (vP2 p L g v 5767) = _
    rw [pu5767 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 2).pc).map (vP2 p L g v))[7]? = _
    rw [tsP2]
    show some (vP2 p L g v 5768) = _
    rw [pu5768 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 2).pc).map (vP2 p L g v))[8]? = _
    rw [tsP2]
    show some (vP2 p L g v 5773) = _
    rw [pu5773 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 2).pc).map (vP2 p L g v))[9]? = _
    rw [tsP2]
    show some (vP2 p L g v 5774) = _
    rw [pu5774 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 2).pc).map (vP2 p L g v))[10]? = _
    rw [tsP2]
    show some (vP2 p L g v 5771) = _
    rw [pu5771 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 2).pc).map (vP2 p L g v))[11]? = _
    rw [tsP2]
    show some (vP2 p L g v 5772) = _
    rw [pu5772 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 2).pc).map (vP2 p L g v))[12]? = _
    rw [tsP2]
    show some (vP2 p L g v 5769) = _
    rw [pu5769 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 2).pc).map (vP2 p L g v))[13]? = _
    rw [tsP2]
    show some (vP2 p L g v 5770) = _
    rw [pu5770 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 2).pc).map (vP2 p L g v))[14]? = _
    rw [tsP2]
    show some (vP2 p L g v 5765) = _
    rw [pu5765 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 2).pc).map (vP2 p L g v))[15]? = _
    rw [tsP2]
    show some (vP2 p L g v 5766) = _
    rw [pu5766 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 3).pc).map (vP3 p L g v))[0]? = _
    rw [tsP3]
    show some (vP3 p L g v 5796) = _
    rw [pu5796 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 3).pc).map (vP3 p L g v))[1]? = _
    rw [tsP3]
    show some (vP3 p L g v 5797) = _
    rw [pu5797 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 3).pc).map (vP3 p L g v))[2]? = _
    rw [tsP3]
    show some (vP3 p L g v 5794) = _
    rw [pu5794 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 3).pc).map (vP3 p L g v))[3]? = _
    rw [tsP3]
    show some (vP3 p L g v 5795) = _
    rw [pu5795 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 3).pc).map (vP3 p L g v))[4]? = _
    rw [tsP3]
    show some (vP3 p L g v 5792) = _
    rw [pu5792 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 3).pc).map (vP3 p L g v))[5]? = _
    rw [tsP3]
    show some (vP3 p L g v 5793) = _
    rw [pu5793 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 3).pc).map (vP3 p L g v))[6]? = _
    rw [tsP3]
    show some (vP3 p L g v 5790) = _
    rw [pu5790 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 3).pc).map (vP3 p L g v))[7]? = _
    rw [tsP3]
    show some (vP3 p L g v 5791) = _
    rw [pu5791 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 3).pc).map (vP3 p L g v))[8]? = _
    rw [tsP3]
    show some (vP3 p L g v 5788) = _
    rw [pu5788 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 3).pc).map (vP3 p L g v))[9]? = _
    rw [tsP3]
    show some (vP3 p L g v 5789) = _
    rw [pu5789 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 3).pc).map (vP3 p L g v))[10]? = _
    rw [tsP3]
    show some (vP3 p L g v 5786) = _
    rw [pu5786 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 3).pc).map (vP3 p L g v))[11]? = _
    rw [tsP3]
    show some (vP3 p L g v 5787) = _
    rw [pu5787 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 3).pc).map (vP3 p L g v))[12]? = _
    rw [tsP3]
    show some (vP3 p L g v 5784) = _
    rw [pu5784 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 3).pc).map (vP3 p L g v))[13]? = _
    rw [tsP3]
    show some (vP3 p L g v 5785) = _
    rw [pu5785 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 3).pc).map (vP3 p L g v))[14]? = _
    rw [tsP3]
    show some (vP3 p L g v 5782) = _
    rw [pu5782 hp g v hM]
    rfl
  · show ((TraceSoft.tsSrcs (Site.pst .plain 3).pc).map (vP3 p L g v))[15]? = _
    rw [tsP3]
    show some (vP3 p L g v 5783) = _
    rw [pu5783 hp g v hM]
    rfl

/-- **The Bias round's P-store words**: word `j` of P store `q` packs the probabilities of
columns `2 (16 q + j)` and `2 (16 q + j) + 1`, on either exponent path. -/
theorem pst_bias_vals (p : Params) (L : Launch) (g : Nat) (v : V) {ibr σ a : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (hib0 : 0 < ibr) (hσ0 : 0 < σ)
    (hσ2 : pairRead (joinValue (inBB p L g v 7132) (inBB p L g v 7132)) =
      some (.ok ((σ : EReal), (σ : EReal))))
    (ha : mulE (inBB p L g v 4565) (inBB p L g v 1230) = .ok (.float .f32 a))
    (q : Fin 4) {j : Nat} (hj : j < 16) :
    ((TraceSoft.tsSrcs (Site.pst .bias q).pc).map (tbl p L g (.pst .bias q) v))[j]? =
      some (.pair (.float .bf16 (PcolB v ibr σ a (2 * (16 * q.val + j))))
        (.float .bf16 (PcolB v ibr σ a (2 * (16 * q.val + j) + 1)))) := by
  rw [← pwB_eq]
  cases hb : bPath p L g v <;> fin_cases q <;> interval_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, tblB] <;>
    simp only [tsB0, tsB1, tsB2, tsB3, List.map_cons, List.map_nil, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq]
  · rw [bPh_5048 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5049 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5050 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5051 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5052 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5053 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5054 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5055 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5056 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5057 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5058 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5059 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5060 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5061 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5062 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5063 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5064 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5065 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5066 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5067 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5068 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5069 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5070 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5071 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5072 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5073 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5074 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5075 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5076 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5077 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5078 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5079 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5080 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5081 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5082 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5083 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5084 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5085 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5086 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5087 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5088 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5089 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5090 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5091 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5092 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5093 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5094 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5095 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5099 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5100 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5101 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5102 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5103 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5104 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5105 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5106 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5107 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5108 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5109 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5110 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5111 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5112 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5113 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPh_5114 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5048 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5049 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5050 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5051 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5052 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5053 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5054 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5055 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5056 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5057 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5058 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5059 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5060 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5061 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5062 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5063 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5064 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5065 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5066 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5067 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5068 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5069 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5070 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5071 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5072 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5073 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5074 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5075 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5076 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5077 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5078 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5079 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5080 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5081 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5082 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5083 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5084 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5085 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5086 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5087 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5088 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5089 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5090 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5091 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5092 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5093 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5094 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5095 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5099 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5100 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5101 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5102 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5103 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5104 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5105 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5106 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5107 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5108 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5109 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5110 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5111 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5112 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5113 p L g v hb hib hib0 hσ0 hσ2 ha]
  · rw [bPs_5114 p L g v hb hib hib0 hσ0 hσ2 ha]

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
open PTX PTX.V5

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **The words and P columns of a P store**: at a followed `pst r q` state, the store writes
the round's P-store registers (`tsSrcs`) of the lane's data state, word `j` at P column
`16 q + j` (`column = 128 · stage + 64 + 16 q + j`). -/
theorem pstore_cols (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hl : SoftLoads L X) (hbw : BiasWords p L X) (hg : g < L.threads) (hw : Iface.IsSoft L g)
    {k : Nat} {e : Event} {a : Nat} {vals : List Value} {sh : TcShape}
    (he : X.get (g, k) = some e) (hk : e.kind = .tc (.st a vals sh)) {d : Softmax.Control.D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    {r : Softmax.Rd} {q : Fin 4} (hs : d.site = .pst r q) :
    ∃ dd : Softmax.D, Frame.stateAt (Thread.code p L) X g k =
        some (some (.inr ⟨.softmax, dd⟩)) ∧ Softmax.erase dd = d ∧ vals.length = 16 ∧
      ∀ j < vals.length, (tcDataCell32 L g a j).column =
          128 * Iface.softStage L g + 64 + (16 * q.val + j) ∧
        vals[j]? = ((tsSrcs (Softmax.Site.pst r q).pc).map
          (Softmax.Data.tbl p L g (.pst r q) dd.v))[j]? := by
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  have hx := evX_at hp hX hg hw he hub hσ
  simp only [EvX, hs] at hx
  rcases hx with ⟨-, -, hk'⟩ | ⟨-, a', vals', hk', hlen, ha⟩
  · rw [hk] at hk'; cases hk'
  rw [hk] at hk'
  simp only [Kind.tc.injEq, TcKind.st.injEq] at hk'
  obtain ⟨rfl, rfl, -⟩ := hk'
  obtain ⟨r', q', hs', dd, hdd, her, hv⟩ := st_vals hp hX hl hbw hg hw he hk hσ
  rw [hs] at hs'
  simp only [Softmax.Site.pst.injEq] at hs'
  obtain ⟨rfl, rfl⟩ := hs'
  refine ⟨dd, hdd, her, hlen, fun j hj => ⟨?_, by rw [hv]⟩⟩
  simp only [tcDataCell32, ha, pCol, Iface.softStage]
  omega

/-- **The P-store clause of `Iface.SoftLink` at one store**: if the round's P-store words of
the lane's data state pack the column values `E` (word `j` of store `q`: columns
`2 (16 q + j)`, `2 (16 q + j) + 1`), every word the store writes at P column `x` is the
`Bf16Pair` of `E (2 x)` and `E (2 x + 1)`. -/
theorem pstore_link (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hl : SoftLoads L X) (hbw : BiasWords p L X) (hg : g < L.threads) (hw : Iface.IsSoft L g)
    {k : Nat} {e : Event} {a : Nat} {vals : List Value} {sh : TcShape}
    (he : X.get (g, k) = some e) (hk : e.kind = .tc (.st a vals sh)) {d : Softmax.Control.D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    {r : Softmax.Rd} {q : Fin 4} (hs : d.site = .pst r q) :
    ∃ dd : Softmax.D, Frame.stateAt (Thread.code p L) X g k =
        some (some (.inr ⟨.softmax, dd⟩)) ∧ Softmax.erase dd = d ∧
      ∀ E : Nat → ℝ, (∀ j < 16, ((tsSrcs (Softmax.Site.pst r q).pc).map
          (Softmax.Data.tbl p L g (.pst r q) dd.v))[j]? =
          some (.pair (.float .bf16 (E (2 * (16 * q.val + j))))
            (.float .bf16 (E (2 * (16 * q.val + j) + 1))))) →
      ∀ j x y, j < vals.length → (tcDataCell32 L g a j).column =
          128 * Iface.softStage L g + 64 + x → y = E (2 * x) →
        ∃ w, vals[j]? = some w ∧ Iface.Bf16Pair w y (E (2 * x + 1)) := by
  obtain ⟨dd, hdd, her, hlen, hc⟩ := pstore_cols hp hX hl hbw hg hw he hk hσ hs
  refine ⟨dd, hdd, her, fun E hE j x y hj hcol hy => ?_⟩
  obtain ⟨hc1, hv⟩ := hc j hj
  have hx : x = 16 * q.val + j := by omega
  subst hx hy
  exact ⟨_, by rw [hv, hE j (by omega)], Softmax.Data.bf16Pair_pair _ _⟩

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft

/-! # The rounds of a softmax lane, positionally

The softmax lane's counters (`ctOf`) step by at most one per event, and a credit poll changes no
other counter (`ct_step`, `ct_C_step`). The ledger (`Led`) gives at a round site the round's credit
count `u + 1`, its S-full polls, loads and warp barriers (`led_round`), and after the rounds the
round count (`led_fin`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft.RdC
open PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Softmax
set_option linter.unusedSimpArgs false

noncomputable section

/-- The score loads of the round done at a site. -/
@[expose] def sA : Site → Nat
  | .ws _ => 0
  | .sld _ c => c.val
  | .sldw c => c.val + 1
  | _ => 4

/-- The round's S-full polls done at a site. -/
@[expose] def sS : Site → Nat
  | .ws _ => 0
  | _ => 1

/-- The round's warp barriers done at a site. -/
@[expose] def sW : Site → Nat
  | .pel _ | .parr2 _ | .pwend _ => 1
  | _ => 0

/-- **The ledger at a round site**: the round's credit count, S-full polls, loads and warp
barriers. -/
theorem led_round {z ldr : Bool} {d : Control.D} {c : Ct} (h : Led z ldr d c)
    (hr : (rk d.site).isSome) :
    ∃ u, c.C = u + 1 ∧ c.S = u + sS d.site ∧ c.LD = 4 * u + sA d.site ∧
      c.W = u + sW d.site := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [rk, Option.isSome_none, Bool.false_eq_true] at hr <;>
    simp only [Led] at h <;>
    first
    | (obtain ⟨u, hR, -⟩ := h
       simp only [Rnd] at hR
       exact ⟨u, by omega, by simp only [sS]; omega, by simp only [sA]; omega,
         by simp only [sW]; omega⟩)
    | (obtain ⟨-, u, hR, -⟩ := h
       simp only [Rnd] at hR
       exact ⟨u, by omega, by simp only [sS]; omega, by simp only [sA]; omega,
         by simp only [sW]; omega⟩)

/-- **The ledger after the rounds**. -/
theorem led_fin {z ldr : Bool} {d : Control.D} {c : Ct} (h : Led z ldr d c)
    (hf : FinS d.site) : ∃ n, c.C = n + 1 ∧ c.S = n ∧ c.LD = 4 * n ∧ c.W = n ∧ c.N = n := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [FinS] at hf <;> simp only [Led] at h <;> obtain ⟨n, hF⟩ := h <;>
    simp only [Fin'] at hF <;> exact ⟨n, by omega, by omega, by omega, by omega, by omega⟩

variable {L : Launch} {X : Execution} {g : Nat}

/-- **One event moves each counter by at most one.** -/
theorem ct_step {k : Nat} {e : Event} (he : X.get (g, k) = some e) :
    (ctOf L X g k).C ≤ (ctOf L X g (k + 1)).C ∧
      (ctOf L X g (k + 1)).C ≤ (ctOf L X g k).C + 1 ∧
      (ctOf L X g k).LD ≤ (ctOf L X g (k + 1)).LD ∧
      (ctOf L X g (k + 1)).LD ≤ (ctOf L X g k).LD + 1 ∧
      (ctOf L X g k).S ≤ (ctOf L X g (k + 1)).S ∧
      (ctOf L X g (k + 1)).S ≤ (ctOf L X g k).S + 1 := by
  rw [ctOf_succ he]
  simp only [tick, b2n]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> split <;> omega

/-- **A credit poll changes no other counter.** -/
theorem ct_C_step {k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hC : (ctOf L X g (k + 1)).C = (ctOf L X g k).C + 1) :
    (ctOf L X g (k + 1)).S = (ctOf L X g k).S ∧
      (ctOf L X g (k + 1)).LD = (ctOf L X g k).LD ∧
      (ctOf L X g (k + 1)).W = (ctOf L X g k).W ∧
      (ctOf L X g (k + 1)).N = (ctOf L X g k).N := by
  rw [ctOf_succ he] at hC ⊢
  obtain ⟨pc, kd⟩ := e
  cases kd with
  | wait mb par ok acq sc =>
    simp only [tick, b2n, okPoll, sourceWaitSuccess, arrivesOn, sourceArrive,
      Execution.isBarId, Execution.isWarpBar, isLd, Tm.isTcSt] at hC ⊢
    by_cases h1 : ok = true
    · subst h1
      by_cases hm : mb = bl L g 192
      · subst hm
        have h80 : bl L g 192 ≠ bl L g 80 := fun h => by rw [bl_eq] at h; omega
        simp [h80]
      · simp [hm] at hC
    · simp [h1] at hC
  | _ =>
    simp [tick, b2n, okPoll, sourceWaitSuccess, arrivesOn, sourceArrive,
      Execution.isBarId, Execution.isWarpBar, isLd, Tm.isTcSt] at hC ⊢

/-! ## The control machine's site successions -/

/-- The settled sites of a round: after its loads and Bias reads, up to its closing poll. -/
@[expose] def Stl : Site → Prop
  | .fence _ | .bsync _ | .barr _ | .stat _ | .narr _ | .pst _ _ | .pwst _ _ | .parr _
  | .pws _ | .pel _ | .parr2 _ | .pwend _ => True
  | _ => False

variable {p : Params}

/-- A round's wait is entered from itself, from a closing poll or from the tile wait. -/
theorem ws_entry {d d' : Control.D} {e : Event} {r : Rd}
    (hn : Control.succ p L g d e = some (some d')) (h' : d'.site = .ws r) :
    d.site = .ws r ∨ (∃ r', d.site = .pwend r') ∨ d.site = .wq := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> (try exact .inr (.inl ⟨_, rfl⟩)) <;> (try exact .inr (.inr rfl)) <;>
    simp only [Control.succ, Control.afterTotal, Control.scanExit, Control.loopHead,
      Control.D.ite, Control.passStart, Control.scAt, Control.word32, Control.afterTiles,
      afterLoads, pstNext] at hn <;>
    (repeat' split at hn) <;> (try simp only [Option.some.injEq, reduceCtorEq,
      Option.map_some, Option.map_none] at hn) <;> (try subst hn) <;>
    simp_all

/-- **A settled site is followed by a settled site with the same values**, except at the closing
poll. -/
theorem stl_succ {d d' : Control.D} {e : Event}
    (hn : Control.succ p L g d e = some (some d')) (hs : Stl d.site)
    (hpw : ∀ r, d.site ≠ .pwend r) : Stl d'.site ∧ d'.v = d.v := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Stl] at hs <;>
    simp only [ne_eq, Site.pwend.injEq, forall_eq', not_true_eq_false,
      not_false_eq_true] at hpw <;>
    simp only [Control.succ, Control.D.ite, afterLoads, pstNext] at hn <;>
    (repeat' split at hn) <;> (try simp only [Option.some.injEq, reduceCtorEq,
      Option.map_some, Option.map_none] at hn) <;> (try subst hn) <;>
    simp_all [Stl, pstNext]

/-- **A step other than a score load does not add loads to the round**, or starts a round. -/
theorem sA_succ {d d' : Control.D} {e : Event}
    (hn : Control.succ p L g d e = some (some d')) (hr : (rk d.site).isSome)
    (hsl : ∀ r c, d.site ≠ .sld r c) (hr' : (rk d'.site).isSome) :
    sA d'.site ≤ sA d.site ∨ ∃ r, d'.site = .ws r := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [rk, Option.isSome_none, Bool.false_eq_true] at hr <;>
    simp only [ne_eq, Site.sld.injEq, not_and, forall_eq', not_true_eq_false,
      not_false_eq_true, imp_false] at hsl <;>
    simp only [Control.succ, Control.D.ite, afterLoads, pstNext, Control.afterRound,
      Control.afterFirst, Control.afterBias, Control.afterPlain, Control.plainEntry] at hn <;>
    (repeat' split at hn) <;> (try simp only [Option.some.injEq, reduceCtorEq,
      Option.map_some, Option.map_none] at hn) <;> (try subst hn) <;>
    simp_all [sA, rk, pstNext]
  all_goals omega

/-- **A score load adds one load to the round.** -/
theorem sld_succ {d d' : Control.D} {e : Event} {r : Rd} {c : Fin 4}
    (hn : Control.succ p L g d e = some (some d')) (hs : d.site = .sld r c) :
    sA d'.site = c.val + 1 ∧ (rk d'.site).isSome := by
  rcases d with ⟨site, v, k, acc⟩
  simp only at hs; subst hs
  simp only [Control.succ] at hn
  (repeat' split at hn) <;> (try simp only [Option.some.injEq, reduceCtorEq,
      Option.map_some, Option.map_none] at hn) <;> (try subst hn) <;>
    simp_all [sA, rk, afterLoads]
  all_goals (try (rcases r with _ | _ | _ <;> simp_all [afterLoads, sA, rk]))
  all_goals (try omega)

/-- **A closing poll** either fails (keeping the data state) or ends the round. -/
theorem pwend_cases {r : Rd} {v : V} {kk : Fin 4} {acc : List Value} {e : Event} {dd' : D}
    (hn : Data.succ p L g ⟨.pwend r, v, kk, acc⟩ e = some (some dd')) :
    dd' = ⟨.pwend r, v, kk, acc⟩ ∨ (dd'.site ≠ .pwend r ∧
      dd'.v.m = Data.endM p L g r v ∧ dd'.v.l = Data.endL p L g r v) := by
  unfold Data.succ at hn
  simp only [Data.dataTag] at hn
  repeat' split at hn
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  · refine .inr ⟨?_, rfl, rfl⟩
    change (Control.afterRound p L g (erase ⟨.pwend r, v, kk, acc⟩) r).site ≠ _
    rcases afterRound_site (p := p) (L := L) (g := g) (erase ⟨.pwend r, v, kk, acc⟩) r with
      ⟨r', h⟩ | h <;> rw [h] <;> simp
  · exact .inl rfl

/-- **The running maximum and sum change only when a round ends.** -/
theorem ml_step {dd dd' : D} {e : Event} (hn : Data.succ p L g dd e = some (some dd')) :
    (dd'.v.m = dd.v.m ∧ dd'.v.l = dd.v.l) ∨ ∃ r, dd.site = .pwend r ∧ dd'.site ≠ .pwend r ∧
      dd'.v.m = Data.endM p L g r dd.v ∧ dd'.v.l = Data.endL p L g r dd.v := by
  rcases (succ_data hn).1 with h | ⟨r, hr, -⟩
  · exact .inl h
  · obtain ⟨site, v, kk, acc⟩ := dd
    simp only at hr; subst hr
    rcases pwend_cases hn with rfl | h
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨r, rfl, h⟩

/-- **The credit count steps only when a round's closing poll succeeds.** -/
theorem c_step {z ldr : Bool} {k : Nat} {d d' : Control.D} {e : Event}
    (he : X.get (g, k) = some e) (hev : Control.Ev p L g d e)
    (hn : Control.succ p L g d e = some (some d'))
    (hl : Led z ldr d (ctOf L X g k)) (hl' : Led z ldr d' (ctOf L X g (k + 1)))
    (h : (rk d.site).isSome ∨ FinS d.site) :
    ((ctOf L X g (k + 1)).C = (ctOf L X g k).C ∧
        ∀ r, d.site = .pwend r → d'.site = .pwend r) ∨
      ((ctOf L X g (k + 1)).C = (ctOf L X g k).C + 1 ∧
        ∃ r, d.site = .pwend r ∧ d'.site ≠ .pwend r) := by
  have hc := ct_step (L := L) he
  by_cases hpw : ∃ r, d.site = .pwend r
  · obtain ⟨r, hr⟩ := hpw
    obtain ⟨pc, mb, par, ok, acq, sc, -, hd'⟩ := pwend_step hn hr
    have hrd : (rk d.site).isSome := by rw [hr]; rfl
    obtain ⟨u, hC, hS, hLD, -⟩ := led_round hl hrd
    rw [hr] at hS hLD
    simp only [sS, sA] at hS hLD
    cases ok
    · simp only [Bool.false_eq_true, ite_false] at hd'
      subst hd'
      obtain ⟨u', hC', -, hLD', -⟩ := led_round hl' hrd
      rw [hr] at hLD'
      simp only [sA] at hLD'
      exact .inl ⟨by omega, fun r' h' => by rw [← h', hr]⟩
    · simp only [ite_true] at hd'
      have hs' : (∃ r', d'.site = .ws r') ∨ d'.site = .fin 0 := by
        rw [hd']; exact afterRound_site (p := p) (L := L) (g := g) d r
      refine .inr ⟨?_, r, hr, by rcases hs' with ⟨r', h'⟩ | h' <;> rw [h'] <;> simp⟩
      rcases hs' with ⟨r', h'⟩ | h'
      · obtain ⟨u', hC', hS', -⟩ := led_round hl' (by rw [h']; rfl)
        rw [h'] at hS'
        simp only [sS] at hS'
        omega
      · obtain ⟨n, hC', hS', -⟩ := led_fin hl' (by rw [h']; trivial)
        omega
  · push Not at hpw
    have hf := credit_free hev h hpw
    refine .inl ⟨?_, fun r h' => absurd h' (hpw r)⟩
    rw [ctOf_succ he]
    simp only [tick, b2n, hf]
    rfl

/-- A round or final site. -/
@[expose] def RF (s : Site) : Prop := (rk s).isSome ∨ FinS s

/-- The rounds are entered only from the tile wait. -/
theorem rf_entry {d d' : Control.D} {e : Event}
    (hn : Control.succ p L g d e = some (some d')) (h : ¬ RF d.site) (h' : RF d'.site) :
    d.site = .wq := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [RF, rk, FinS, Option.isSome_some, Option.isSome_none,
    Bool.false_eq_true, or_false, or_true, not_true_eq_false, not_false_eq_true] at h <;>
    (try rfl) <;>
    simp only [Control.succ, Control.afterTotal, Control.scanExit, Control.loopHead,
      Control.D.ite, Control.passStart, Control.scAt, Control.word32, Control.afterTiles,
      afterLoads, pstNext] at hn <;>
    (repeat' split at hn) <;> (try simp only [Option.some.injEq, reduceCtorEq,
      Option.map_some, Option.map_none] at hn) <;> (try subst hn) <;>
    simp_all [RF, rk, FinS]

/-- The credit count is monotone along the trace. -/
theorem c_mono {k k' : Nat} (h : k ≤ k') : (ctOf L X g k).C ≤ (ctOf L X g k').C := by
  simp only [ctOf, ctL]
  exact (List.take_sublist_take_left h).countP_le

/-- The data machine steps between consecutive followed data states. -/
theorem data_succ {k : Nat} {e : Event} {dd dd' : D} (he : X.get (g, k) = some e)
    (hdd : Frame.stateAt (Thread.code p L) X g k = some (some (.inr ⟨.softmax, dd⟩)))
    (hdd' : Frame.stateAt (Thread.code p L) X g (k + 1) = some (some (.inr ⟨.softmax, dd'⟩))) :
    Data.succ p L g dd e = some (some dd') := by
  have he' : (X.tr g)[k]? = some e := he
  rw [Frame.stateAt_succ he', hdd, Option.bind_some] at hdd'
  have h2 := (Thread.br_next_inr (R := Thread.role p L)).mp hdd'
  change (Data.succ p L g dd e).map _ = _ at h2
  rcases h3 : Data.succ p L g dd e with _ | _ | dn' <;> rw [h3] at h2 <;>
    simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq,
      Sum.inr.injEq] at h2
  obtain rfl := eq_of_heq (Sigma.mk.inj_iff.mp h2).2
  rfl

/-- Followed data states at one position are equal. -/
theorem code_uniq {k : Nat} {dd dd' : D}
    (h : Frame.stateAt (Thread.code p L) X g k = some (some (.inr ⟨.softmax, dd⟩)))
    (h' : Frame.stateAt (Thread.code p L) X g k = some (some (.inr ⟨.softmax, dd'⟩))) :
    dd = dd' := by
  rw [h] at h'
  have := Option.some.inj (Option.some.inj h')
  simp only [Sum.inr.injEq] at this
  exact eq_of_heq (Sigma.mk.inj_iff.mp this).2

/-- The control state after a step. -/
theorem ctl_next {k : Nat} {e : Event} {d d' : Control.D} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    (hn : Control.succ p L g d e = some (some d')) :
    Frame.stateAt (Thread.ctl p L) X g (k + 1) = some (some (.inr ⟨.softmax, d'⟩)) := by
  have he' : (X.tr g)[k]? = some e := he
  rw [Frame.stateAt_succ he', hσ, Option.bind_some]
  exact (Thread.br_next_inr (R := Thread.roleCtl p L)).mpr (by
    change (Control.succ p L g d e).map _ = _; rw [hn]; rfl)

variable {m : Mem0}

/-- **The running maximum and sum are constant within a credit epoch** of the rounds: from a
round or final position `i` to a later one with the same credit count. -/
theorem ml_epoch (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hl : SoftLoads L X) (hbw : BiasWords p L X) (hg : g < L.threads) (hw : Iface.IsSoft L g)
    {i : Nat} {di : Control.D} {ddi : D}
    (hσi : Frame.stateAt (Thread.ctl p L) X g i = some (some (.inr ⟨.softmax, di⟩)))
    (hri : RF di.site)
    (hddi : Frame.stateAt (Thread.code p L) X g i = some (some (.inr ⟨.softmax, ddi⟩))) :
    ∀ k d dd, i ≤ k → k ≤ (X.tr g).length → NoUb X g k →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)) →
      Frame.stateAt (Thread.code p L) X g k = some (some (.inr ⟨.softmax, dd⟩)) →
      RF d.site → (ctOf L X g k).C = (ctOf L X g i).C →
      dd.v.m = ddi.v.m ∧ dd.v.l = ddi.v.l := by
  intro k d dd hik hk hno hσ hdd hrf hC
  refine lift_from (p := p) (L := L) (X := X) (g := g) (i := i)
    (fun d j => NoUb X g j → ∀ dd : D,
      Frame.stateAt (Thread.code p L) X g j = some (some (.inr ⟨.softmax, dd⟩)) →
      RF d.site → (ctOf L X g j).C = (ctOf L X g i).C → dd.v.m = ddi.v.m ∧ dd.v.l = ddi.v.l)
    hσi ?_ ?_ k d hik hk (fun j' e' _ h2 h3 => hno j' h2 e' h3) hσ hno dd hdd hrf hC
  · intro _ dd hdd _ _
    obtain rfl := code_uniq hdd hddi
    exact ⟨rfl, rfl⟩
  · intro j d e d' hij hσj IH he hub hn hno' dd' hdd' hrf' hC'
    have hjl : j < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    have hnoj : NoUb X g j := fun j' h => hno' j' (by omega)
    have hσ' := ctl_next he hσj hn
    have hL := led hp hX hg hw hjl.le hσj hnoj
    have hL' := led hp hX hg hw hjl hσ' hno'
    have hc1 := c_mono (L := L) (X := X) (g := g) hij
    have hc2 := c_mono (L := L) (X := X) (g := g) (show j ≤ j + 1 by omega)
    have hLi := led hp hX hg hw (by omega) hσi (fun j' h => hnoj j' (by omega))
    obtain ⟨dd, hdd, hde⟩ := data_state hp hX hl hbw hg hw hσj
    obtain ⟨dd'', hdd'', hde'⟩ := data_state hp hX hl hbw hg hw hσ'
    obtain rfl := code_uniq hdd'' hdd'
    have hds := data_succ he hdd hdd'
    by_cases hrf : RF d.site
    · obtain ⟨hm, hl0⟩ := IH hnoj dd hdd hrf (by omega)
      have hev := (ev_at hp hX hg he hub hσj).1
      rcases c_step he hev hn hL hL' hrf with ⟨-, hpw⟩ | ⟨hC1, -⟩
      · rcases ml_step hds with ⟨h1, h2⟩ | ⟨r, hr, hr', -⟩
        · exact ⟨h1.trans hm, h2.trans hl0⟩
        · subst hde hde'
          exact absurd (hpw r hr) hr'
      · omega
    · have hq := rf_entry hn hrf hrf'
      simp only [Led, hq, Zero] at hL
      rcases hri with hri | hri
      · obtain ⟨u, hu, -⟩ := led_round hLi hri
        omega
      · obtain ⟨n, hn1, -⟩ := led_fin hLi hri
        omega

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft.RdC

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft.RdC
open PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Softmax

noncomputable section
set_option linter.unusedSimpArgs false

variable {p : Params} {L : Launch} {g : Nat}

/-- **The region after the first round is closed** under steps. -/
theorem pf_closed {d d' : Control.D} {e : Event}
    (hn : Control.succ p L g d e = some (some d')) (h : PF d.site) : PF d'.site := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [PF, ne_eq] at h <;>
    simp only [Control.succ, Control.afterTotal, Control.scanExit, Control.loopHead,
      Control.D.ite, Control.passStart, Control.scAt, Control.word32, Control.afterTiles,
      afterLoads, pstNext, Control.afterRound, Control.afterFirst, Control.afterBias,
      Control.afterPlain, Control.plainEntry] at hn <;>
    (repeat' split at hn) <;> (try simp only [Option.some.injEq, reduceCtorEq,
      Option.map_some, Option.map_none] at hn) <;> (try subst hn) <;>
    simp_all [PF, loopOf]

/-- **A round or final site is left only into the region after the first round.** -/
theorem rf_exit {d d' : Control.D} {e : Event}
    (hn : Control.succ p L g d e = some (some d')) (h : RF d.site) (h' : ¬ RF d'.site) :
    PF d'.site := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [RF, rk, FinS, Option.isSome_some, Option.isSome_none,
    Bool.false_eq_true, or_false, or_true, true_or] at h <;>
    simp only [Control.succ, Control.afterTotal, Control.scanExit, Control.loopHead,
      Control.D.ite, Control.passStart, Control.scAt, Control.word32, Control.afterTiles,
      afterLoads, pstNext, Control.afterRound, Control.afterFirst, Control.afterBias,
      Control.afterPlain, Control.plainEntry] at hn <;>
    (repeat' split at hn) <;> (try simp only [Option.some.injEq, reduceCtorEq,
      Option.map_some, Option.map_none] at hn) <;> (try subst hn) <;>
    simp_all [PF, RF, rk, FinS, loopOf]

/-- Only the closing poll, the tile wait and the end wait make credit polls. -/
theorem credit_only {d : Control.D} {e : Event} (hev : Control.Ev p L g d e)
    (hc : okPoll (bl L g 192) e = true) :
    (∃ r, d.site = .pwend r) ∨ d.site = .wq ∨ ∃ l, d.site = .wend l := by
  obtain ⟨pc, kd⟩ := e
  have hw : ∃ par acq sc, kd = .wait (bl L g 192) par true acq sc := by
    simp only [okPoll, sourceWaitSuccess] at hc
    split at hc
    · simp only [decide_eq_true_eq] at hc
      subst hc; exact ⟨_, _, _, rfl⟩
    · cases hc
  obtain ⟨par, acq, sc, rfl⟩ := hw
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Site.pwend.injEq, exists_eq', reduceCtorEq, Site.wend.injEq,
      true_or, or_true, false_or, or_false, exists_false] <;>
    simp only [Control.Ev, pollOff, rdOrUb, tcLdOrUb] at hev <;>
    (try split at hev) <;> simp_all [bl_eq]

variable {X : Execution} {m : Mem0}

/-- **After the rounds, no round or final site returns.** -/
theorem post_stays {j : Nat} {dj : Control.D}
    (hσj : Frame.stateAt (Thread.ctl p L) X g j = some (some (.inr ⟨.softmax, dj⟩)))
    (hP : PF dj.site) (hR : ¬ RF dj.site) :
    ∀ k d, j ≤ k → k ≤ (X.tr g).length →
      (∀ j' e', j ≤ j' → j' < k → X.get (g, j') = some e' → ∀ f, e'.kind ≠ .ub f) →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)) →
      ¬ RF d.site := by
  intro k d hjk hk hub hσ
  refine (lift_from (p := p) (L := L) (X := X) (g := g)
    (fun d _ => PF d.site ∧ ¬ RF d.site) hσj ⟨hP, hR⟩ ?_ k d hjk hk hub hσ).2
  intro j d e d' _ _ ⟨h1, h2⟩ _ _ hn
  refine ⟨pf_closed hn h1, fun h3 => ?_⟩
  have := rf_entry hn h2 h3
  rw [this] at h1
  exact h1

/-- The control machine steps between consecutive softmax control states. -/
theorem ctl_succ {k : Nat} {e : Event} {d d' : Control.D} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    (hσ' : Frame.stateAt (Thread.ctl p L) X g (k + 1) = some (some (.inr ⟨.softmax, d'⟩))) :
    Control.succ p L g d e = some (some d') := by
  have he' : (X.tr g)[k]? = some e := he
  rw [Frame.stateAt_succ he', hσ, Option.bind_some] at hσ'
  have h2 := (Thread.br_next_inr (R := Thread.roleCtl p L)).mp hσ'
  change (Control.succ p L g d e).map _ = _ at h2
  rcases h3 : Control.succ p L g d e with _ | _ | dn' <;> rw [h3] at h2 <;>
    simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq,
      Sum.inr.injEq] at h2
  obtain rfl := eq_of_heq (Sigma.mk.inj_iff.mp h2).2
  rfl

variable {S : TraceSched.CollSched L} {t : Iface.Tile}

open Classical in
/-- **Round `u` ends at a closing poll** before the final statistics: the credit count steps
from `u + 1` to `u + 2` there, the data state is at `pwend r`, and the next data state, at a
round or final site, holds the round's end words. -/
theorem round_end (c : SoftLane p L m X S g t) (hl : SoftLoads L X) (hbw : BiasWords p L X)
    {k1 : Nat} {d1 : Control.D} (hk1 : k1 ≤ (X.tr g).length)
    (hσ1 : Frame.stateAt (Thread.ctl p L) X g k1 = some (some (.inr ⟨.softmax, d1⟩)))
    (hf1 : FinS d1.site) (hno1 : NoUb X g k1) {u : Nat} (hu : u < t.n) :
    ∃ j, j < k1 ∧ (ctOf L X g j).C = u + 1 ∧ (ctOf L X g (j + 1)).C = u + 2 ∧
      ∃ r, ∃ dd dd' : D, Frame.stateAt (Thread.code p L) X g j =
        some (some (.inr ⟨.softmax, dd⟩)) ∧ dd.site = .pwend r ∧
        Frame.stateAt (Thread.code p L) X g (j + 1) = some (some (.inr ⟨.softmax, dd'⟩)) ∧
        RF dd'.site ∧ dd'.v.m = Data.endM p L g r dd.v ∧ dd'.v.l = Data.endL p L g r dd.v := by
  have hF := fin_of c.hp c.hX c.hI c.hU c.hS c.hrb c.hg c.hw c.hT hk1 hσ1 hno1 hf1
  obtain ⟨-, -, hC1, -⟩ := hF
  have hex : ∃ j, u + 2 ≤ (ctOf L X g (j + 1)).C ∧ j < k1 := by
    refine ⟨k1 - 1, ?_, ?_⟩
    · have hk0 : k1 ≠ 0 := by
        rintro rfl
        simp only [ctOf, ctL, List.take_zero, List.countP_nil] at hC1
        omega
      rw [show k1 - 1 + 1 = k1 by omega]; omega
    · have hk0 : k1 ≠ 0 := by
        rintro rfl
        simp only [ctOf, ctL, List.take_zero, List.countP_nil] at hC1
        omega
      omega
  let j := Nat.find hex
  have hj : u + 2 ≤ (ctOf L X g (j + 1)).C ∧ j < k1 := Nat.find_spec hex
  have hjl : j < (X.tr g).length := by omega
  obtain ⟨e, he⟩ : ∃ e, X.get (g, j) = some e := ⟨_, List.getElem?_eq_getElem hjl⟩
  have hprev : (ctOf L X g j).C ≤ u + 1 := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0]; simp only [ctOf, ctL, List.take_zero, List.countP_nil]; omega
    · have := Nat.find_min hex (show j - 1 < j by omega)
      rw [show j - 1 + 1 = j by omega] at this
      push Not at this
      have := this.mt (by omega)
      omega
  have hst := ct_step (L := L) he
  have hCj : (ctOf L X g j).C = u + 1 := by omega
  have hCj1 : (ctOf L X g (j + 1)).C = u + 2 := by omega
  have hok : okPoll (bl L g 192) e = true := by
    have h := hCj1
    rw [ctOf_succ he] at h
    simp only [tick, b2n] at h
    split at h
    · assumption
    · omega
  have hwait : ∃ pc mb par acq sc, e = ⟨pc, .wait mb par true acq sc⟩ := by
    obtain ⟨pc, kd⟩ := e
    cases kd with
    | wait mb par ok acq sc =>
      cases ok
      · simp [okPoll, sourceWaitSuccess] at hok
      · exact ⟨pc, mb, par, acq, sc, rfl⟩
    | _ => simp [okPoll, sourceWaitSuccess] at hok
  obtain ⟨pc, mb, par, acq, sc, rfl⟩ := hwait
  have hub : ∀ f, Kind.wait mb par true acq sc ≠ .ub f := fun f h => by cases h
  obtain ⟨d, hσ⟩ := soft_state c.hp c.hX c.ht c.hw he hub (by
    rintro (⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | h | h) <;> cases h)
  have hnoj : NoUb X g j := fun j' h e' he' => hno1 j' (by omega) e' he'
  have hL := led c.hp c.hX c.hg c.hw hjl.le hσ hnoj
  obtain ⟨hev, -⟩ := ev_at c.hp c.hX c.hg he hub hσ
  -- the state after
  have hub1 : ∀ j' e', j ≤ j' → j' < k1 → X.get (g, j') = some e' → ∀ f, e'.kind ≠ .ub f :=
    fun j' e' _ h2 h3 => hno1 j' h2 e' h3
  have hpost : ∀ (d' : Control.D) (j' : Nat), j ≤ j' → j' ≤ k1 →
      Frame.stateAt (Thread.ctl p L) X g j' = some (some (.inr ⟨.softmax, d'⟩)) →
      PF d'.site → ¬ RF d'.site → False := by
    intro d' j' h1 h2 hσ' hP hR
    exact post_stays hσ' hP hR k1 d1 h2 hk1
      (fun j'' e' _ h4 h5 => hno1 j'' (by omega) e' h5) hσ1 (.inr hf1)
  rcases credit_only hev hok with ⟨r, hr⟩ | hq | ⟨l, hl'⟩
  · obtain ⟨d', hσ'⟩ : ∃ d' : Control.D, Frame.stateAt (Thread.ctl p L) X g (j + 1) =
        some (some (.inr ⟨.softmax, d'⟩)) := by
      by_cases hjk : j + 1 = k1
      · exact ⟨d1, hjk ▸ hσ1⟩
      · obtain ⟨e', he'⟩ : ∃ e', X.get (g, j + 1) = some e' :=
          ⟨_, List.getElem?_eq_getElem (show j + 1 < (X.tr g).length by omega)⟩
        exact soft_state_after c.hp c.hX c.ht c.hw hσ (Nat.le_succ j) he'
          (hno1 (j + 1) (by omega) e' he')
    have hn := ctl_succ he hσ hσ'
    have hnoj1 : NoUb X g (j + 1) := fun j' h e' he' => hno1 j' (by omega) e' he'
    have hL' := led c.hp c.hX c.hg c.hw hjl hσ' hnoj1
    have hrf : RF d.site := .inl (by rw [hr]; rfl)
    rcases c_step he hev hn hL hL' hrf with ⟨h1, -⟩ | ⟨-, r', hr', hne⟩
    · omega
    rw [hr] at hr'
    obtain rfl := Site.pwend.inj hr'
    obtain ⟨dd, hdd, hde⟩ := data_state c.hp c.hX hl hbw c.hg c.hw hσ
    obtain ⟨dd', hdd', hde'⟩ := data_state c.hp c.hX hl hbw c.hg c.hw hσ'
    have hds := data_succ he hdd hdd'
    have hsd : dd.site = .pwend r := by rw [← hr, ← hde]; rfl
    have hsd' : dd'.site = d'.site := by rw [← hde']; rfl
    refine ⟨j, hj.2, hCj, hCj1, r, dd, dd', hdd, hsd, hdd', ?_, ?_⟩
    · rw [hsd']
      by_contra hR
      exact hpost d' (j + 1) (Nat.le_succ j) (by omega) hσ' (rf_exit hn hrf hR) hR
    · obtain ⟨site, v, kk, acc⟩ := dd
      simp only at hsd; subst hsd
      rcases pwend_cases hds with h | ⟨-, h2, h3⟩
      · subst h; exact absurd hsd'.symm hne
      · exact ⟨h2, h3⟩
  · simp only [Led, hq, Zero] at hL
    omega
  · cases l
    · simp only [Led, hl', Zero] at hL
      simp only [ite_false, Bool.false_eq_true] at hL
      omega
    · exact (hpost d j le_rfl hj.2.le hσ (by rw [hl']; simp [PF])
        (by rw [hl']; simp [RF, rk, FinS])).elim

/-- The values and kind of each round of a lane that reached its final statistics. -/
structure Rounds (p : Params) (L : Launch) (X : Execution) (g : Nat) (t : Iface.Tile) (k1 : Nat)
    (V : Nat → V) (r : Nat → Rd) : Prop where
  at_end : ∀ u < t.n, ∃ j, ∃ dd dd' : D, j < k1 ∧ (ctOf L X g j).C = u + 1 ∧
    (ctOf L X g (j + 1)).C = u + 2 ∧
    Frame.stateAt (Thread.code p L) X g j = some (some (.inr ⟨.softmax, dd⟩)) ∧
    dd.site = .pwend (r u) ∧ dd.v = V u ∧
    Frame.stateAt (Thread.code p L) X g (j + 1) = some (some (.inr ⟨.softmax, dd'⟩)) ∧
    RF dd'.site ∧ dd'.v.m = Data.endM p L g (r u) (V u) ∧
    dd'.v.l = Data.endL p L g (r u) (V u)
  first : ∀ u < t.n, (r u = .first ↔ u = 0)
  bias : ∀ u < t.n, (r u = .bias ↔ 1 ≤ u ∧ u ≤ biasRounds p L g t)
  plain : ∀ u < t.n, (r u = .plain ↔ biasRounds p L g t < u)
  m_step : ∀ u, u + 1 < t.n → (V (u + 1)).m = Data.endM p L g (r u) (V u)
  l_step : ∀ u, u + 1 < t.n → (V (u + 1)).l = Data.endL p L g (r u) (V u)
  inv : ∀ u, 0 < u → u < t.n → MInvML (V u).m (V u).l

open Classical in
/-- **The rounds of a lane** that reached its final statistics at `k1`. -/
theorem rounds_of (c : SoftLane p L m X S g t) (hl : SoftLoads L X) (hbw : BiasWords p L X)
    {k1 : Nat} {d1 : Control.D} (hk1 : k1 ≤ (X.tr g).length)
    (hσ1 : Frame.stateAt (Thread.ctl p L) X g k1 = some (some (.inr ⟨.softmax, d1⟩)))
    (hf1 : FinS d1.site) (hno1 : NoUb X g k1) :
    ∃ V r, Rounds p L X g t k1 V r := by
  have H := fun u (hu : u < t.n) => round_end c hl hbw hk1 hσ1 hf1 hno1 hu
  choose j hj1 hC hC1 r dd dd' hdd hsite hdd' hrf hm hl' using H
  let V : Nat → Softmax.V := fun u => if hu : u < t.n then (dd u hu).v else {}
  let R : Nat → Rd := fun u => if hu : u < t.n then r u hu else .first
  have hV : ∀ u (hu : u < t.n), V u = (dd u hu).v := fun u hu => by simp only [V, hu, dite_true]
  have hR : ∀ u (hu : u < t.n), R u = r u hu := fun u hu => by simp only [R, hu, dite_true]
  -- the round kinds
  have hkind : ∀ u (hu : u < t.n), (r u hu = .first ↔ u = 0) ∧
      (r u hu = .bias ↔ 1 ≤ u ∧ u ≤ biasRounds p L g t) ∧
      (r u hu = .plain ↔ biasRounds p L g t < u) := by
    intro u hu
    have hσ := Thread.ctl_of_code_inr (hdd u hu)
    have hno : NoUb X g (j u hu) := fun j' h e' he' => hno1 j' (by have := hj1 u hu; omega) e' he'
    obtain ⟨u', hCu, -, h1, h2, h3⟩ := round_of c.hp c.hX c.hI c.hU c.hS c.hrb c.hg c.hw c.hT
      (by have := hj1 u hu; omega) hσ hno (r := r u hu)
      (by show rk (dd u hu).site = _; rw [hsite u hu]; rfl)
    have : u' = u := by have := hC u hu; omega
    subst this
    exact ⟨h1, h2, h3⟩
  have hml : ∀ u, u + 1 < t.n → (V (u + 1)).m = Data.endM p L g (R u) (V u) ∧
      (V (u + 1)).l = Data.endL p L g (R u) (V u) := by
    intro u hu
    have hu0 : u < t.n := by omega
    rw [hV u hu0, hV (u + 1) hu, hR u hu0, ← hm u hu0, ← hl' u hu0]
    have hσi := Thread.ctl_of_code_inr (hdd' u hu0)
    have hσk := Thread.ctl_of_code_inr (hdd (u + 1) hu)
    have hik : j u hu0 + 1 ≤ j (u + 1) hu := by
      by_contra hlt
      have := c_mono (L := L) (X := X) (g := g) (show j (u + 1) hu + 1 ≤ j u hu0 + 1 by omega)
      have := hC1 (u + 1) hu
      have := hC1 u hu0
      omega
    have hk1' := hj1 (u + 1) hu
    have hno : NoUb X g (j (u + 1) hu) := fun j' h e' he' => hno1 j' (by omega) e' he'
    exact ml_epoch c.hp c.hX hl hbw c.hg c.hw hσi (hrf u hu0) (hdd' u hu0) _ _ _ hik
      (by omega) hno hσk (hdd (u + 1) hu)
      (by show RF (dd (u + 1) hu).site; rw [hsite]; exact .inl rfl)
      (by rw [hC (u + 1) hu, hC1 u hu0])
  refine ⟨V, R, ⟨fun u hu => ⟨j u hu, dd u hu, dd' u hu, hj1 u hu, hC u hu, hC1 u hu, hdd u hu,
    by rw [hR u hu]; exact hsite u hu, (hV u hu).symm, hdd' u hu, hrf u hu,
    by rw [hR u hu, hV u hu]; exact hm u hu, by rw [hR u hu, hV u hu]; exact hl' u hu⟩,
    fun u hu => by rw [hR u hu]; exact (hkind u hu).1,
    fun u hu => by rw [hR u hu]; exact (hkind u hu).2.1,
    fun u hu => by rw [hR u hu]; exact (hkind u hu).2.2, ?_, ?_, ?_⟩⟩
  · intro u hu
    exact (hml u hu).1
  · intro u hu
    exact (hml u hu).2
  · intro u hu0 hu
    rw [hV u hu]
    refine minv c.hp _ _ (by have := hj1 u hu; omega) (hdd u hu) ?_
    rw [hsite u hu]
    show r u hu ≠ .first
    exact fun h => by have := ((hkind u hu).1.mp h); omega

/-- Data values agree when their control fields and data fields agree. -/
theorem v_ext {v w : V} (hc : v.ctl = w.ctl) (hsv : v.sv = w.sv) (hbk : v.bk = w.bk)
    (hbr : v.br = w.br) (hm : v.m = w.m) (hl : v.l = w.l) : v = w := by
  obtain ⟨sc, ukw, nb, bt, bpar, spar, ppar, pl, sv, bk, br, m, l⟩ := v
  obtain ⟨sc', ukw', nb', bt', bpar', spar', ppar', pl', sv', bk', br', m', l'⟩ := w
  simp only [V.ctl, Control.V.mk.injEq] at hc
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hc
  simp only at hsv hbk hbr hm hl
  subst hsv hbk hbr hm hl
  rfl

/-- **The values are constant over a round's settled positions** (after its loads and Bias
reads, up to its closing poll): from a settled position `i` to any later position with the same
credit count. -/
theorem stl_const (c : SoftLane p L m X S g t) (hl : SoftLoads L X) (hbw : BiasWords p L X)
    {i : Nat} {di : Control.D} {ddi : D}
    (hσi : Frame.stateAt (Thread.ctl p L) X g i = some (some (.inr ⟨.softmax, di⟩)))
    (hsi : Stl di.site)
    (hddi : Frame.stateAt (Thread.code p L) X g i = some (some (.inr ⟨.softmax, ddi⟩))) :
    ∀ k d, i ≤ k → k ≤ (X.tr g).length → NoUb X g k →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)) →
      (ctOf L X g k).C = (ctOf L X g i).C →
      Stl d.site ∧ ∀ dd, Frame.stateAt (Thread.code p L) X g k =
        some (some (.inr ⟨.softmax, dd⟩)) → dd.v = ddi.v := by
  intro k d hik hk hno hσ hC
  refine lift_from (p := p) (L := L) (X := X) (g := g) (i := i)
    (fun d j => NoUb X g j → (ctOf L X g j).C = (ctOf L X g i).C → Stl d.site ∧
      ∀ dd : D, Frame.stateAt (Thread.code p L) X g j = some (some (.inr ⟨.softmax, dd⟩)) →
        dd.v = ddi.v)
    hσi ?_ ?_ k d hik hk (fun j' e' _ h2 h3 => hno j' h2 e' h3) hσ hno hC
  · intro _ _
    exact ⟨hsi, fun dd hdd => by rw [code_uniq hdd hddi]⟩
  · intro j d e d' hij hσj IH he hub hn hno' hC'
    have hjl : j < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    have hnoj : NoUb X g j := fun j' h => hno' j' (by omega)
    have hc1 := c_mono (L := L) (X := X) (g := g) hij
    have hc2 := ct_step (L := L) he
    have hCj : (ctOf L X g j).C = (ctOf L X g i).C := by omega
    obtain ⟨hs, hv⟩ := IH hnoj hCj
    have hσ' := ctl_next he hσj hn
    obtain ⟨dd, hdd, hde⟩ := data_state c.hp c.hX hl hbw c.hg c.hw hσj
    obtain ⟨dd', hdd', hde'⟩ := data_state c.hp c.hX hl hbw c.hg c.hw hσ'
    have hds := data_succ he hdd hdd'
    have hvi := hv dd hdd
    by_cases hpw : ∃ r, d.site = .pwend r
    · obtain ⟨r, hr⟩ := hpw
      have hL := led c.hp c.hX c.hg c.hw hjl.le hσj hnoj
      have hL' := led c.hp c.hX c.hg c.hw hjl hσ' hno'
      have hev := (ev_at c.hp c.hX c.hg he hub hσj).1
      rcases c_step he hev hn hL hL' (.inl (by rw [hr]; rfl)) with ⟨-, hst⟩ | ⟨h1, -⟩
      · refine ⟨by rw [hst r hr]; trivial, fun dd2 hdd2 => ?_⟩
        rw [code_uniq hdd2 hdd']
        have hsd : dd.site = .pwend r := by rw [← hr, ← hde]; rfl
        obtain ⟨site, v, kk, acc⟩ := dd
        simp only at hsd; subst hsd
        rcases pwend_cases hds with h | ⟨hne, -⟩
        · rw [h]; exact hvi
        · have h2 : dd'.site = d'.site := by rw [← hde']; rfl
          exact absurd (h2.trans (hst r hr)) hne
      · omega
    · push Not at hpw
      obtain ⟨hs', hv'⟩ := stl_succ hn hs hpw
      refine ⟨hs', fun dd2 hdd2 => ?_⟩
      rw [code_uniq hdd2 hdd']
      rw [← hvi]
      obtain ⟨hml, hsv, hb⟩ := succ_data hds
      have hsd : dd.site = d.site := by rw [← hde]; rfl
      refine v_ext ?_ ?_ ?_ ?_ ?_ ?_
      · have h1 : (erase dd').v = (erase dd).v := by rw [hde, hde']; exact hv'
        exact h1
      · rcases hsv with h | ⟨r, cc, h⟩
        · exact h
        · rw [hsd] at h; rw [h] at hs; exact hs.elim
      · rcases hb with h | ⟨b, cc, h⟩
        · exact h.1
        · rw [hsd] at h; rw [h] at hs; exact hs.elim
      · rcases hb with h | ⟨b, cc, h⟩
        · exact h.2
        · rw [hsd] at h; rw [h] at hs; exact hs.elim
      · rcases hml with h | ⟨r, h, -⟩
        · exact h.1
        · rw [hsd] at h; exact absurd h (hpw r)
      · rcases hml with h | ⟨r, h, -⟩
        · exact h.2
        · rw [hsd] at h; exact absurd h (hpw r)

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft.RdC

/-! # The explicit fold step of each round kind -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.Kernels.TmlFa4Fwd.Proof

noncomputable section

open Classical in
/-- The running maximum of a round's values, as an extended real (`⊥` if not in form). -/
@[expose] def mOf (v : V) : EReal :=
  if h : ∃ x : EReal, x ≠ ⊤ ∧ v.m = Assumption.erealValue .f32 x then h.choose else ⊥

theorem erealValue_inj {a b : EReal} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (h : Assumption.erealValue .f32 a = Assumption.erealValue .f32 b) : a = b := by
  induction a using EReal.rec with
  | top => exact absurd rfl ha
  | bot =>
    induction b using EReal.rec with
    | top => exact absurd rfl hb
    | bot => rfl
    | coe y =>
      rw [SoftOps.erealValue_botP, TraceSoft.erealValue_coeR] at h
      cases h
  | coe x =>
    induction b using EReal.rec with
    | top => exact absurd rfl hb
    | bot =>
      rw [SoftOps.erealValue_botP, TraceSoft.erealValue_coeR] at h
      cases h
    | coe y =>
      rw [TraceSoft.erealValue_coeR, TraceSoft.erealValue_coeR] at h
      cases h; rfl

theorem mOf_eq {v : V} {x : EReal} (hx : x ≠ ⊤) (h : v.m = Assumption.erealValue .f32 x) :
    mOf v = x := by
  have hex : ∃ x : EReal, x ≠ ⊤ ∧ v.m = Assumption.erealValue .f32 x := ⟨x, hx, h⟩
  unfold mOf
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact erealValue_inj hex.choose_spec.1 hx (hex.choose_spec.2.symm.trans h)

/-- The Bias round's exponent of the kept maximum. -/
@[expose] def xBias (p : Params) (v : V) : EReal :=
  (abiFloat p.scaleLog2Bits : EReal) *
    (mOf v + -((gBA (maxBA v (mOf v) (abiFloat p.invScaleBits)) : ℝ) : EReal))

/-- Whether a Bias round keeps its maximum. -/
@[expose] def keepBR (p : Params) (v : V) : Prop := ((-8 : ℝ) : EReal) ≤ xBias p v

/-- Whether a plain round keeps its (finite) maximum. -/
@[expose] def keepP (p : Params) (v : V) : Prop :=
  -8 ≤ abiFloat p.scaleLog2Bits * ((mOf v).toReal - maxPA v (mOf v).toReal)

/-- The column of the plain round's element `n` (row-sum order). -/
@[expose] def pmP (n : Nat) : Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 48, 49, 50, 51, 52,
    53, 54, 55, 56, 57, 58, 59, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 80, 81, 82, 83,
    84, 85, 86, 87, 88, 89, 90, 91, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108,
    109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126,
    127, 44, 45, 46, 47, 60, 61, 62, 63, 76, 77, 78, 79, 92, 93, 94, 95].getD n 0

/-- The plain round's element of column `n`. -/
@[expose] def pmQ (n : Nat) : Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 112, 113, 114, 115,
    44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 116, 117, 118, 119, 56, 57, 58, 59, 60, 61,
    62, 63, 64, 65, 66, 67, 120, 121, 122, 123, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
    124, 125, 126, 127, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97,
    98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111].getD n 0

/-- The plain round's score of column `n`. -/
@[expose] def pcol (v : V) (n : Nat) : ℝ := v.sv ⟨n / 32 % 4, Nat.mod_lt _ (by decide)⟩ (n % 32)

theorem pmP_ok : ∀ n < 128, pmP n < 128 ∧ pmQ (pmP n) = n := by decide

theorem pmQ_ok : ∀ n < 128, pmQ n < 128 ∧ pmP (pmQ n) = n := by decide

theorem pbScore_pm (v : V) {n : Nat} (hn : n < 128) : pbScore v n = pcol v (pmP n) := by
  interval_cases n <;> rfl

/-- **The plain round's elements are its columns, permuted.** -/
theorem sum_pb (v : V) (f : ℝ → ℝ) :
    ∑ k ∈ Finset.range 128, f (pbScore v k) = ∑ k ∈ Finset.range 128, f (pcol v k) := by
  refine Finset.sum_nbij' pmP pmQ (fun a ha => ?_) (fun a ha => ?_) (fun a ha => ?_)
    (fun a ha => ?_) (fun a ha => ?_)
  all_goals simp only [Finset.mem_range] at ha ⊢
  · exact (pmP_ok a ha).1
  · exact (pmQ_ok a ha).1
  · exact (pmP_ok a ha).2
  · exact (pmQ_ok a ha).2
  · rw [pbScore_pm v ha]

/-- A later round's step with the scores permuted (same weight sum, never `-∞`). -/
theorem rstep_perm {σ : ℝ} {m l m' l' : Value} {M f : ℝ} {x y : Nat → ℝ}
    (h : RStep σ m l m' l' M (fun k => (x k : EReal)) f)
    (hs : ∑ k ∈ Finset.range 128, Math.weight σ (x k : EReal) =
      ∑ k ∈ Finset.range 128, Math.weight σ (y k : EReal)) :
    RStep σ m l m' l' M (fun k => (y k : EReal)) f := by
  obtain ⟨⟨lr, hl, hl'⟩, hf, hm, hm'⟩ := h
  refine ⟨⟨lr, hl, by rw [hl', hs]⟩, hf, hm, ?_⟩
  rcases hm' with h1 | ⟨-, h2, -⟩
  · exact .inl h1
  · exact absurd (h2 0 (by decide)) (EReal.coe_ne_bot _)

open Classical in
/-- **The subtracted maximum of a round.** -/
@[expose] def stepM (p : Params) (L : Launch) (g : Nat) : Rd → V → ℝ
  | .first, v => gBA (maxTR (xF p L g v (abiFloat p.invScaleBits)))
  | .bias, v => if keepBR p v then (mOf v).toReal
      else gBA (maxBA v (mOf v) (abiFloat p.invScaleBits))
  | .plain, v => if mOf v = ⊥ then maxPA v (v.sv 0 0)
      else if keepP p v then (mOf v).toReal else maxPA v (mOf v).toReal

/-- **The scores of a round**, in element order. -/
@[expose] def stepX (p : Params) (L : Launch) (g : Nat) : Rd → V → Nat → EReal
  | .first, v => xF p L g v (abiFloat p.invScaleBits)
  | .bias, v => xB v (abiFloat p.invScaleBits)
  | .plain, v => fun k => (pcol v k : EReal)

open Classical in
/-- **The rescale factor of a round** (`1` for the first). -/
@[expose] def stepF (p : Params) : Rd → V → ℝ
  | .first, _ => 1
  | .bias, v => if keepBR p v then 1 else pw (xBias p v)
  | .plain, v => if mOf v = ⊥ then 0 else if keepP p v then 1
      else Real.rpow 2 (abiFloat p.scaleLog2Bits * ((mOf v).toReal - maxPA v (mOf v).toReal))

/-- **A later round is the explicit fold step.** -/
theorem step_ok {p : Params} {L : Launch} {m0 : Mem0} (hp : Pre p L m0) (g : Nat) {r : Rd}
    (hr : r ≠ .first) (v : V) (hv : TraceSoft.MInvML v.m v.l) :
    RStep (abiFloat p.scaleLog2Bits) v.m v.l (endM p L g r v) (endL p L g r v)
      (stepM p L g r v) (stepX p L g r v) (stepF p r v) := by
  obtain ⟨⟨m, hmt, hm⟩, l, -, hl⟩ := hv
  have hmo := mOf_eq hmt hm
  cases r with
  | first => exact absurd rfl hr
  | bias =>
    have h := bias_step hp g v hmt hm hl
    simp only [stepM, stepX, stepF, keepBR, xBias, hmo]
    exact h
  | plain =>
    induction m using EReal.rec with
    | top => exact absurd rfl hmt
    | bot =>
      have h := plain_step_ninf hp g v (hm.trans SoftOps.erealValue_botP) hl
      simp only [stepM, stepX, stepF, hmo, ite_true]
      exact rstep_perm h (sum_pb v (fun z => Math.weight _ (z : EReal)))
    | coe y =>
      have h := plain_step hp g v (hm.trans (TraceSoft.erealValue_coeR y)) hl
      simp only [stepM, stepX, stepF, keepP, hmo, EReal.coe_ne_bot, ite_false, EReal.toReal_coe]
      exact rstep_perm h (sum_pb v (fun z => Math.weight _ (z : EReal)))

/-- **The fold of a lane's rounds** with the explicit steps. -/
theorem rounds_fold {p : Params} {L : Launch} {m0 : Mem0} (hp : Pre p L m0) {X : Execution}
    {g : Nat} {t : Iface.Tile} {k1 : Nat} {V : Nat → V} {r : Nat → Rd} (hn : 0 < t.n)
    (hR : TraceSoft.RdC.Rounds p L X g t k1 V r) :
    ∃ s : Nat → ℝ, (∀ u < t.n, endL p L g (r u) (V u) = .float .f32 (s u)) ∧
      PTX.Numeric.OnlineFold.Fold t.n
        (fun u k => Math.weight (abiFloat p.scaleLog2Bits) (stepX p L g (r u) (V u) k))
        (fun u k => Math.prob (abiFloat p.scaleLog2Bits) (stepM p L g (r u) (V u) : EReal)
          (stepX p L g (r u) (V u) k))
        (Math.scale (abiFloat p.scaleLog2Bits) ∘ fun u => (stepM p L g (r u) (V u) : EReal))
        (fun u => stepF p (r u) (V u)) (s (t.n - 1)) := by
  have hr0 : r 0 = .first := (hR.first 0 hn).mpr rfl
  refine fold_of_steps _ t.n hn (fun u => endM p L g (r u) (V u))
    (fun u => endL p L g (r u) (V u)) (fun u => stepM p L g (r u) (V u))
    (fun u => stepX p L g (r u) (V u)) (fun u => stepF p (r u) (V u))
    (by simp only [hr0, stepF]; exact le_rfl) ?_ ?_
  · simp only [hr0, stepM, stepX]
    exact first_step hp g (V 0)
  · intro u hu
    have hne : r (u + 1) ≠ .first := fun h => by
      have := (hR.first (u + 1) hu).mp h; omega
    have h := step_ok hp g hne (V (u + 1)) (hR.inv (u + 1) (by omega) hu)
    rw [hR.m_step u hu, hR.l_step u hu] at h
    exact h

/-- **A fold is determined on its range** (weights, probabilities, factors). -/
theorem fold_congr {n : Nat} {w w' P P' : Nat → Nat → ℝ} {c f f' : Nat → ℝ} {rs : ℝ}
    (h : PTX.Numeric.OnlineFold.Fold n w P c f rs)
    (hw : ∀ u < n, ∀ k < 128, w u k = w' u k) (hP : ∀ u < n, ∀ k < 128, P u k = P' u k)
    (hf : ∀ u < n, f u = f' u) : PTX.Numeric.OnlineFold.Fold n w' P' c f' rs := by
  refine ⟨h.pos, fun u hu k hk => ?_, fun u hu => ?_, fun u hu => ?_, ?_⟩
  · rw [← hP u hu k hk, ← hw u hu k hk]; exact h.prob u hu k hk
  · rw [← hf (u + 1) hu]
    rcases h.factor u hu with h1 | h1
    · exact .inl h1
    · exact .inr fun v hv k hk => by rw [← hw v (by omega) k hk]; exact h1 v hv k hk
  · rw [← hf u hu]; exact h.le u hu
  · rw [h.sum]
    congr 1
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun k hk => ?_
    exact hw u (Finset.mem_range.mp hu) k (Finset.mem_range.mp hk)

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data

/-! # The restated softmax link and the open softmax values

`Iface.SoftLink` asks the fold of every valid row for every scores `S` that the lane's loads
return. A lane that has not run all its rounds constrains no later round's `S`, so the fold part
is restated with the premise that the lane stored its row maximum (`MaxStored`, after all
rounds; `SoftStats.max_stored` gives it to every reader of the final statistics). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Values
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.Iface PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
open PTX.Numeric.OnlineFold

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The lane stored its row maximum (after all its rounds). -/
@[expose] def MaxStored (L : Launch) (X : Execution) (h : Nat) : Prop :=
  ∃ k pc a bs, At X h k ⟨pc, .wr a bs⟩ ∧ a.loc = statLoc L (cta L h) (softStage L h) (row L h) 1

/-- **`Iface.SoftLink` restated**: the fold part for lanes that stored their row maximum. -/
@[expose] def SoftLinkR (p : Params) (L : Launch) (X : Execution) (T : TileMap)
    (D : Nat → RowData) : Prop :=
  ∀ h < L.threads, IsSoft L h → ∀ S : Nat → Nat → ℝ,
    (∀ i a j u vals, X.TLd (h, i) a vals .s32x32b → j < vals.length →
      polls L X h i (.sFull ⟨softStage L h % 2, Nat.mod_lt _ (by decide)⟩) = u + 1 →
      vals[j]? = some (.float .f32 (S u ((tcDataCell32 L h a j).column - 128 * softStage L h)))) →
    (∀ i a vals j u x y, X.TSt (h, i) a vals .s32x32b → j < vals.length →
      polls L X h i (.sFull ⟨softStage L h % 2, Nat.mod_lt _ (by decide)⟩) = u + 1 →
      (tcDataCell32 L h a j).column = 128 * softStage L h + 64 + x →
      y = (D h).P u (2 * x) → ∃ v, vals[j]? = some v ∧ Bf16Pair v y ((D h).P u (2 * x + 1))) ∧
    ∀ t, T (cta L h) = some t → t.Valid p (softStage L h) (row L h) → MaxStored L X h →
    (∀ i pc a bs u w, At X h i ⟨pc, .rd a bs⟩ →
      a.loc = biasLoc L (cta L h) (softStage L h) (row L h) w →
      polls L X h i (.sFull ⟨softStage L h % 2, Nat.mod_lt _ (by decide)⟩) = u + 1 →
      (u ≠ 0 ∨ t.key u (2 * w) < p.keyCount t.batch (t.rowOf (softStage L h) (row L h))) →
      bs = ((biasValue (biasRd p t.batch t.head (t.rowOf (softStage L h) (row L h))
          (t.key u (2 * w)))).toBytes ++
        (biasValue (biasRd p t.batch t.head (t.rowOf (softStage L h) (row L h))
          (t.key u (2 * w + 1)))).toBytes).map some) →
      Fold t.n (weightOf p t (t.rowOf (softStage L h) (row L h)) S) (D h).P (D h).c (D h).f
        (D h).rs ∧
      (D h).c (t.n - 1) = (2 : ℝ) ^ (-(abiFloat p.scaleLog2Bits * (D h).rm))

/-- **`SoftOpen` with the restated link.** -/
structure SoftOpenR (p : Params) (L : Launch) (X : Execution) (T : TileMap) (D : Nat → RowData) :
    Prop where
  link : SoftLinkR p L X T D
  factor : ∀ {h k e} {a : Acc} {bs : List Byte}, h < L.threads → IsSoft L h → At X h k e →
    e.kind = .wr a bs → a.loc = statLoc L (cta L h) (softStage L h) (row L h) 0 →
    ∀ t, T (cta L h) = some t →
      ∀ u, bars X h k (statId (softStage L h) (Iface.warp L h % 4)) = u → 1 ≤ u → u ≤ t.n →
      (u < t.n → bs = (Value.float .f32 ((D h).f u)).toBytes ∨
        ((D h).f u = 1 ∧ bs = (Value.bits 32 (BitVec.ofNat 64 1065353216)).toBytes)) ∧
        (u = t.n → bs = (Value.float .f32 ((D h).rs)).toBytes)
  rowMax : ∀ {h k e} {a : Acc} {bs : List Byte}, h < L.threads → IsSoft L h → At X h k e →
    e.kind = .wr a bs → a.loc = statLoc L (cta L h) (softStage L h) (row L h) 1 →
    ∀ t, T (cta L h) = some t → t.Valid p (softStage L h) (row L h) →
    bs = (Value.float .f32 ((D h).rm)).toBytes

/-! ## The round values of a lane -/

/-- The kind of round `u` of lane `h` with tile `t`. -/
@[expose] def rdAt (p : Params) (L : Launch) (h : Nat) (t : Tile) (u : Nat) : Softmax.Rd :=
  if u = 0 then .first else if u ≤ biasRounds p L h t then .bias else .plain

/-- A settled position of round `u` (after its loads and Bias reads, up to its closing poll). -/
@[expose] def SetAt (p : Params) (L : Launch) (X : Execution) (h u k : Nat) (dd : Softmax.D) :
    Prop :=
  k ≤ (X.tr h).length ∧ NoUb X h k ∧
    Frame.stateAt (Thread.code p L) X h k = some (some (.inr ⟨.softmax, dd⟩)) ∧
    RdC.Stl dd.site ∧ (ctOf L X h k).C = u + 1

open Classical in
/-- **The values of round `u`** of lane `h`: those of any settled position of the round. -/
@[expose] def setV (p : Params) (L : Launch) (X : Execution) (h u : Nat) : Softmax.V :=
  if H : ∃ k dd, SetAt p L X h u k dd then H.choose_spec.choose.v else {}

/-- The subtracted maximum of round `u` of lane `h`. -/
@[expose] def mAt (p : Params) (L : Launch) (X : Execution) (h u : Nat) : ℝ :=
  match Thread.tileMap p L (cta L h) with
  | some t => Softmax.Data.stepM p L h (rdAt p L h t u) (setV p L X h u)
  | none => 0

/-- **The probabilities of the lanes**. -/
@[expose] def pAt (p : Params) (L : Launch) (X : Execution) (h u k : Nat) : ℝ :=
  match Thread.tileMap p L (cta L h) with
  | some t => Math.prob (abiFloat p.scaleLog2Bits) (mAt p L X h u : EReal)
      (Softmax.Data.stepX p L h (rdAt p L h t u) (setV p L X h u) k)
  | none => 0

/-- **The scales of the lanes**. -/
@[expose] def cAt (p : Params) (L : Launch) (X : Execution) (h u : Nat) : ℝ :=
  Math.scale (abiFloat p.scaleLog2Bits) (mAt p L X h u : EReal)

/-! ## The per-round links (open) -/

/-- The weights of a finished valid row's rounds are the tile's. -/
@[expose] def LaneW (p : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ h < L.threads, IsSoft L h → ∀ S : Nat → Nat → ℝ,
    (∀ i a j u vals, X.TLd (h, i) a vals .s32x32b → j < vals.length →
      polls L X h i (.sFull ⟨softStage L h % 2, Nat.mod_lt _ (by decide)⟩) = u + 1 →
      vals[j]? = some (.float .f32 (S u ((tcDataCell32 L h a j).column - 128 * softStage L h)))) →
    ∀ t, Thread.tileMap p L (cta L h) = some t → t.Valid p (softStage L h) (row L h) →
    MaxStored L X h →
    (∀ i pc a bs u w, At X h i ⟨pc, .rd a bs⟩ →
      a.loc = biasLoc L (cta L h) (softStage L h) (row L h) w →
      polls L X h i (.sFull ⟨softStage L h % 2, Nat.mod_lt _ (by decide)⟩) = u + 1 →
      (u ≠ 0 ∨ t.key u (2 * w) < p.keyCount t.batch (t.rowOf (softStage L h) (row L h))) →
      bs = ((biasValue (biasRd p t.batch t.head (t.rowOf (softStage L h) (row L h))
          (t.key u (2 * w)))).toBytes ++
        (biasValue (biasRd p t.batch t.head (t.rowOf (softStage L h) (row L h))
          (t.key u (2 * w + 1)))).toBytes).map some) →
    ∀ u < t.n, ∀ k < 128, Math.weight (abiFloat p.scaleLog2Bits)
      (Softmax.Data.stepX p L h (rdAt p L h t u) (setV p L X h u) k) =
      weightOf p t (t.rowOf (softStage L h) (row L h)) S u k

/-- The factor words of a finished lane are its rounds' factors. -/
@[expose] def LaneF (p : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ h < L.threads, IsSoft L h → ∀ t, Thread.tileMap p L (cta L h) = some t → MaxStored L X h →
    ∀ u, 1 ≤ u → u < t.n →
      wordReal X L h 0 u 1 = Softmax.Data.stepF p (rdAt p L h t u) (setV p L X h u)

/-- The final words of a finished lane: the row sum is the last round's end sum, the row maximum
(of a valid row) the last round's subtracted maximum. -/
@[expose] def LaneEnd (p : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ h < L.threads, IsSoft L h → ∀ t, Thread.tileMap p L (cta L h) = some t → MaxStored L X h →
    Softmax.Data.endL p L h (rdAt p L h t (t.n - 1)) (setV p L X h (t.n - 1)) =
      .float .f32 (wordReal X L h 0 t.n 0) ∧
    (t.Valid p (softStage L h) (row L h) → wordReal X L h 1 t.n 0 = mAt p L X h (t.n - 1))

/-- The P stores pack the lanes' probabilities. -/
@[expose] def LaneP (p : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ h < L.threads, IsSoft L h →
    ∀ i a vals j u x y, X.TSt (h, i) a vals .s32x32b → j < vals.length →
      polls L X h i (.sFull ⟨softStage L h % 2, Nat.mod_lt _ (by decide)⟩) = u + 1 →
      (tcDataCell32 L h a j).column = 128 * softStage L h + 64 + x →
      y = pAt p L X h u (2 * x) → ∃ v, vals[j]? = some v ∧ Bf16Pair v y (pAt p L X h u (2 * x + 1))

/-! ## The finished lanes' rounds -/

section Lane
variable {S : TraceSched.CollSched L} {h : Nat} {t : Tile}

/-- **A finished lane's rounds are its settled values**, with the kinds `rdAt`. -/
theorem setV_eq (c : SoftLane p L m X S h t) (hl : SoftLoads L X) (hbw : BiasWords p L X)
    {k1 : Nat} {V : Nat → Softmax.V} {r : Nat → Softmax.Rd}
    (hR : RdC.Rounds p L X h t k1 V r) (hk1 : k1 ≤ (X.tr h).length) (hno1 : NoUb X h k1)
    {u : Nat} (hu : u < t.n) : setV p L X h u = V u ∧ rdAt p L h t u = r u := by
  obtain ⟨j, dd, -, hj, hC, -, hdd, hs, hv, -⟩ := hR.at_end u hu
  have hset : SetAt p L X h u j dd :=
    ⟨by omega, fun j' h e' he' => hno1 j' (by omega) e' he', hdd,
      by rw [hs]; trivial, hC⟩
  have hex : ∃ k dd, SetAt p L X h u k dd := ⟨j, dd, hset⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨k', dd', ⟨hk', hno', hdd', hst', hC'⟩, hsv⟩ : ∃ k' dd', SetAt p L X h u k' dd' ∧
        setV p L X h u = dd'.v :=
      ⟨_, _, hex.choose_spec.choose_spec,
        by unfold setV; rw [dite_eq_left_of_eq_true (eq_true hex)]⟩
    rw [hsv, ← hv]
    rcases Nat.le_total k' j with hle | hle
    · exact ((RdC.stl_const c hl hbw (Thread.ctl_of_code_inr hdd') hst' hdd' j _ hle
        (by omega) hset.2.1 (Thread.ctl_of_code_inr hdd) (by rw [hC, hC'])).2 dd hdd).symm
    · exact ((RdC.stl_const c hl hbw (Thread.ctl_of_code_inr hdd)
        (by show RdC.Stl dd.site; rw [hs]; trivial) hdd k'
        _ hle hk' hno' (Thread.ctl_of_code_inr hdd') (by rw [hC, hC'])).2 dd' hdd')
  · unfold rdAt
    rcases Nat.eq_zero_or_pos u with h0 | h0
    · rw [ite_eq_left_iff.mpr (fun h' => absurd h0 h')]; exact ((hR.first u hu).mpr h0).symm
    · rw [ite_eq_right_iff.mpr (fun h' => absurd h' (by omega))]
      split_ifs with hb
      · exact ((hR.bias u hu).mpr ⟨h0, hb⟩).symm
      · exact ((hR.plain u hu).mpr (by omega)).symm

/-- A lane stores no word at no arrival. -/
theorem wordReal_zero (c : SoftLane p L m X S h t) : wordReal X L h 0 0 1 = 1 := by
  unfold wordReal
  split
  · rename_i hex
    exfalso
    obtain ⟨bs, k, pc, a, he, hloc, hb⟩ := hex
    obtain ⟨d, -, hs⟩ := stat_word0 c he rfl hloc
    have hn := ((Thread.tileCover c.hp).ok _ _ c.hT).2.blocks
    rcases hs with ⟨-, -, h1, -, -⟩ | ⟨-, h1⟩ <;> omega
  · rfl

end Lane

/-- `fold_congr` with the scales and the row sum too. -/
theorem fold_congr' {n : Nat} {w w' P P' : Nat → Nat → ℝ} {c c' f f' : Nat → ℝ} {rs rs' : ℝ}
    (h : Fold n w P c f rs)
    (hw : ∀ u < n, ∀ k < 128, w u k = w' u k) (hP : ∀ u < n, ∀ k < 128, P u k = P' u k)
    (hc : ∀ u < n, c u = c' u) (hf : ∀ u < n, f u = f' u) (hrs : rs = rs') :
    Fold n w' P' c' f' rs' := by
  have h' := Softmax.Data.fold_congr h hw hP hf
  subst hrs
  refine ⟨fun u hu => by rw [← hc u hu]; exact h'.pos u hu,
    fun u hu k hk => by rw [← hc u hu]; exact h'.prob u hu k hk,
    fun u hu => ?_, h'.le, ?_⟩
  · rw [← hc u (by omega), ← hc (u + 1) hu]; exact h'.factor u hu
  · rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h'.sum, h0]; simp
    · rw [← hc (n - 1) (by omega)]; exact h'.sum

/-- **The open softmax values with the restated link**, from the per-round links. -/
theorem softOpenR_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {S : TraceSched.CollSched L} (hS : SchedW p L X S)
    (hl : SoftLoads L X) (hbw : BiasWords p L X) (hlb : LastBk p L X)
    (hW : LaneW p L X) (hF : LaneF p L X) (hE : LaneEnd p L X) (hP : LaneP p L X) :
    ∃ D, SoftOpenR p L X (Thread.tileMap p L) D ∧ ∀ h, IsSoft L h → 0 ≤ (D h).rs := by
  refine ⟨softD p L X (pAt p L X) (cAt p L X), ⟨?_,
    softD_factor hp hX htr hS hl hbw _ _,
    softD_rowMax hp hX htr hS hl hbw (maxFinite_of hp hX htr hS hl hbw hlb) _ _⟩,
    softD_rs hp hX htr hS hl hbw _ _⟩
  intro h hh hw Sc hld
  refine ⟨fun i a vals j u x y hst hj hu hc hy => hP h hh hw i a vals j u x y hst hj hu hc hy, ?_⟩
  intro t hT hval hmax hbias
  have cl := softLaneOf hp hX htr hS hh hw hT
  obtain ⟨k, pc, a, bs, he, hloc⟩ := hmax
  obtain ⟨d1, hσ1, hs1, -⟩ := stat_word1 cl he rfl hloc
  have hk1 : k ≤ (X.tr h).length := (List.getElem?_eq_some_iff.mp he).1.le
  have hno1 := noUb_of hX he
  obtain ⟨V, r, hR⟩ := RdC.rounds_of cl hl hbw hk1 hσ1 (by rw [hs1]; trivial) hno1
  have hn := ((Thread.tileCover hp).ok _ _ hT).2.blocks
  obtain ⟨s, hsL, hfold⟩ := Softmax.Data.rounds_fold hp hn hR
  have hq := fun u (hu : u < t.n) => setV_eq cl hl hbw hR hk1 hno1 hu
  have hmA : ∀ u < t.n, Softmax.Data.stepM p L h (r u) (V u) = mAt p L X h u := by
    intro u hu
    simp only [mAt, hT, (hq u hu).1, (hq u hu).2]
  have hWl := hW h hh hw Sc hld t hT hval ⟨k, pc, a, bs, he, hloc⟩ hbias
  have hEl := hE h hh hw t hT ⟨k, pc, a, bs, he, hloc⟩
  refine ⟨fold_congr' hfold ?_ ?_ ?_ ?_ ?_, ?_⟩
  · intro u hu kk hkk
    rw [← (hq u hu).1, ← (hq u hu).2]
    exact hWl u hu kk hkk
  · intro u hu kk hkk
    simp only [softD, pAt, hT, ← hmA u hu, (hq u hu).1, (hq u hu).2]
  · intro u hu
    simp only [Function.comp, softD, cAt, hmA u hu]
  · intro u hu
    simp only [softD]
    rcases Nat.eq_zero_or_pos u with h0 | h0
    · subst h0
      rw [wordReal_zero cl, (hR.first 0 hu).mpr rfl]
      rfl
    · rw [hF h hh hw t hT ⟨k, pc, a, bs, he, hloc⟩ u h0 hu, (hq u hu).1, (hq u hu).2]
  · have h1 := hsL (t.n - 1) (by omega)
    rw [← (hq _ (by omega)).1, ← (hq _ (by omega)).2, hEl.1] at h1
    injection h1 with _ h2
    simp only [softD]
    rw [hT]
    exact h2.symm
  · simp only [softD, cAt, hT, Math.scale, EReal.toReal_coe, hEl.2 hval]
    ring_nf

end
end PTX.Kernels.TmlFa4Fwd.Proof.Values

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft.RdC
open PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Softmax

noncomputable section
set_option linter.unusedSimpArgs false

variable {p : Params} {L : Launch} {g : Nat}

/-- The row-maximum store is entered only from the row-sum store. -/
theorem fin1_pred {d d' : Control.D} {e : Event}
    (hn : Control.succ p L g d e = some (some d')) (h' : d'.site = .fin 1) :
    d.site = .fin 0 := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;>
    simp only [Control.succ, Control.afterTotal, Control.scanExit, Control.loopHead,
      Control.D.ite, Control.passStart, Control.scAt, Control.word32, Control.afterTiles,
      afterLoads, pstNext, Control.afterRound, Control.afterFirst, Control.afterBias,
      Control.afterPlain, Control.plainEntry] at hn <;>
    (repeat' split at hn) <;> (try simp only [Option.some.injEq, reduceCtorEq,
      Option.map_some, Option.map_none] at hn) <;> (try subst hn) <;>
    simp_all

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft.RdC

namespace PTX.Kernels.TmlFa4Fwd.Proof.Values
open PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Iface

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A round's end maximum is its subtracted maximum, or `-∞`. -/
theorem endM_cases (hp : Pre p L m) {g : Nat} {t : Tile} {k1 : Nat} {V : Nat → Softmax.V}
    {r : Nat → Softmax.Rd} (hR : RdC.Rounds p L X g t k1 V r) {u : Nat} (hu : u < t.n) :
    Softmax.Data.endM p L g (r u) (V u) =
        .float .f32 (Softmax.Data.stepM p L g (r u) (V u)) ∨
      Softmax.Data.endM p L g (r u) (V u) = SoftOps.ninfB := by
  rcases Nat.eq_zero_or_pos u with h0 | h0
  · subst h0
    rw [(hR.first 0 hu).mpr rfl]
    exact (Softmax.Data.first_step hp g (V 0)).2.imp_right (·.1)
  · have hne : r u ≠ .first := fun h => by have := (hR.first u hu).mp h; omega
    exact (Softmax.Data.step_ok hp g hne (V u) (hR.inv u h0 hu)).2.2.2.imp_right (·.1)

/-- **The final words of the finished lanes.** -/
theorem laneEnd_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {S : TraceSched.CollSched L} (hS : SchedW p L X S)
    (hl : SoftLoads L X) (hbw : BiasWords p L X) (hlb : LastBk p L X) : LaneEnd p L X := by
  intro h hh hw t hT hmax
  have cl := softLaneOf hp hX htr hS hh hw hT
  obtain ⟨k, pc, a, bs, he, hloc⟩ := hmax
  obtain ⟨d1, hσ1, hs1, hb1⟩ := stat_word1 cl he rfl hloc
  have hk1 : k ≤ (X.tr h).length := (List.getElem?_eq_some_iff.mp he).1.le
  have hkl : k < (X.tr h).length := (List.getElem?_eq_some_iff.mp he).1
  have hno1 := noUb_of hX he
  obtain ⟨V, r, hR⟩ := RdC.rounds_of cl hl hbw hk1 hσ1 (by rw [hs1]; trivial) hno1
  have hn := ((Thread.tileCover hp).ok _ _ hT).2.blocks
  have hq := setV_eq cl hl hbw hR hk1 hno1 (u := t.n - 1) (by omega)
  obtain ⟨j, dd, dd', hj, hC, hC1, hdd, hs, hv, hdd', hrf, hm, hl'⟩ :=
    hR.at_end (t.n - 1) (by omega)
  have hF1 := cl.fin he hσ1 (by rw [hs1]; trivial)
  simp only [Fin'] at hF1
  have hσ' := Thread.ctl_of_code_inr hdd'
  -- the row-maximum store
  obtain ⟨-, dd1, hdd1, her1, v1, hv1, hbs1⟩ := wr_bytes hp hX hl hbw hh hw he rfl hσ1
  have hsd1 : dd1.site = .fin 1 := by rw [← hs1, ← her1]; rfl
  have hml1 := RdC.ml_epoch hp hX hl hbw hh hw hσ' hrf hdd' k _ dd1 (by omega) hk1 hno1
    (Thread.ctl_of_code_inr hdd1) hdd1 (by show RdC.RF dd1.site; rw [hsd1]; exact .inr trivial)
    (by omega)
  -- the row-sum store, just before
  have hk0 : k - 1 < (X.tr h).length := by omega
  obtain ⟨e0, he0⟩ : ∃ e0, X.get (h, k - 1) = some e0 :=
    ⟨_, List.getElem?_eq_getElem hk0⟩
  have hub0 : ∀ f, e0.kind ≠ .ub f := hno1 (k - 1) (by omega) e0 he0
  obtain ⟨d0, hσ0⟩ := soft_state_after hp hX htr hw (Thread.ctl_of_code_inr hdd)
    (show j ≤ k - 1 by omega) he0 hub0
  have hσ1' : Frame.stateAt (Thread.ctl p L) X h (k - 1 + 1) =
      some (some (.inr ⟨.softmax, d1⟩)) := by rw [Nat.sub_add_cancel (by omega)]; exact hσ1
  have hs0 := RdC.fin1_pred (RdC.ctl_succ he0 hσ0 hσ1') hs1
  have hjk : j ≠ k - 1 := by
    rintro rfl
    rw [Thread.ctl_of_code_inr hdd] at hσ0
    simp only [Option.some.injEq, Sum.inr.injEq] at hσ0
    obtain rfl := eq_of_heq (Sigma.mk.inj_iff.mp hσ0).2
    have h3 : dd.site = .fin 0 := hs0
    rw [hs] at h3
    cases h3
  have hx := evX_at hp hX hh hw he0 hub0 hσ0
  simp only [EvX, hs0] at hx
  obtain ⟨a0, bs0, hk0', hl0, -⟩ := hx
  have hl0' : a0.loc = statLoc L (cta L h) (softStage L h) (row L h) 0 := hl0
  obtain ⟨d0', hσ0', hb0⟩ := stat_word0 cl he0 hk0' hl0'
  rw [hσ0] at hσ0'
  simp only [Option.some.injEq, Sum.inr.injEq] at hσ0'
  obtain rfl := eq_of_heq (Sigma.mk.inj_iff.mp hσ0').2
  have hb0' : nBars X L h (k - 1) = t.n := by
    rcases hb0 with ⟨pl, h1, -⟩ | ⟨-, h1⟩
    · rw [hs0] at h1; cases h1
    · exact h1
  obtain ⟨-, dd0, hdd0, her0, v0, hv0, hbs0⟩ := wr_bytes hp hX hl hbw hh hw he0 hk0' hσ0
  have hsd0 : dd0.site = .fin 0 := by rw [← hs0, ← her0]; rfl
  have hC0 := RdC.c_mono (L := L) (X := X) (g := h) (show j + 1 ≤ k - 1 by omega)
  have hC0' := RdC.c_mono (L := L) (X := X) (g := h) (show k - 1 ≤ k by omega)
  have hml0 := RdC.ml_epoch hp hX hl hbw hh hw hσ' hrf hdd' (k - 1) _ dd0 (by omega)
    hk0.le (fun j' hj' => hno1 j' (by omega)) (Thread.ctl_of_code_inr hdd0) hdd0
    (by show RdC.RF dd0.site; rw [hsd0]; exact .inr trivial) (by omega)
  obtain ⟨-, l0, -, hl0v⟩ := minv hp (k - 1) dd0 hk0.le hdd0 (by rw [hsd0]; trivial)
  rw [hs0] at hv0
  change storeValue 32 (if (7257 : Nat) = 7257 then dd0.v.l else dd0.v.m) = _ at hv0
  simp only [↓reduceIte, hl0v] at hv0
  rw [storeValue_of_bytes (by rfl)] at hv0
  obtain rfl := (Except.ok.inj hv0).symm
  have hget0 : X.get (h, k - 1) = some ⟨e0.pc, .wr a0 bs0⟩ := by
    rw [he0, ← hk0']
  have hW0 : WStore X L h 0 t.n bs0 := ⟨k - 1, e0.pc, a0, hget0, hl0', hb0'⟩
  refine ⟨?_, fun hval => ?_⟩
  · rw [hq.1, hq.2, ← hl', ← hml0.2, hl0v, wordReal_of cl (.inl rfl) hW0, hbs0, readF_f32]
  · simp only [mAt, hT, hq.1, hq.2]
    obtain ⟨x, hxt, hxb, hx⟩ :=
      finS_finM hp hX htr hS hlb hh hw hT hval k dd1 hk1 hdd1 (by rw [hsd1]; trivial)
    induction x using EReal.rec with
    | top => exact absurd rfl hxt
    | bot => exact absurd rfl hxb
    | coe y =>
      rw [erealValue_coeR] at hx
      rw [hs1] at hv1
      change storeValue 32 (if (7256 : Nat) = 7257 then dd1.v.l else dd1.v.m) = _ at hv1
      simp only [show (7256 : Nat) ≠ 7257 by decide, ↓reduceIte, hx] at hv1
      rw [storeValue_of_bytes (by rfl)] at hv1
      obtain rfl := (Except.ok.inj hv1).symm
      have hW1 : WStore X L h 1 t.n bs := ⟨k, pc, a, he, hloc, hb1⟩
      rw [wordReal_of cl (.inr rfl) hW1, hbs1, readF_f32]
      have hM : Softmax.Data.endM p L h (r (t.n - 1)) (V (t.n - 1)) = .float .f32 y := by
        rw [← hm, ← hml1.1, hx]
      rcases endM_cases hp hR (u := t.n - 1) (by omega) with h1 | h1 <;> rw [hM] at h1
      · injection h1
      · cases h1

end
end PTX.Kernels.TmlFa4Fwd.Proof.Values

/-! # The stored factors of the rounds -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.Kernels.TmlFa4Fwd.Proof

noncomputable section

/-- A factor word reads as a real factor `y`: the bits of one for `1`, else FP32 `y`. -/
@[expose] def FacW (w : Value) (y : ℝ) : Prop :=
  (w = TraceSoft.oneW ∧ y = 1) ∨ w = .float .f32 y

set_option maxRecDepth 100000 in
/-- **The Bias round's factor word** is its fold factor. -/
theorem factorB_val {p : Params} {L : Launch} {m0 : Mem0} (hp : Pre p L m0) (g : Nat) (v : V)
    (hv : TraceSoft.MInvML v.m v.l) : FacW (vBA p L g v 1362) (stepF p .bias v) := by
  obtain ⟨⟨x, hxt, hx⟩, -⟩ := hv
  obtain ⟨hib, hib0⟩ := invScale_pair hp
  obtain ⟨hσ, hσ0⟩ := scale_word hp
  have hib' : SoftOps.pairRead (inB p L g v 7896) =
      some (.ok (((abiFloat p.invScaleBits : ℝ) : EReal), ((abiFloat p.invScaleBits : ℝ) :
        EReal))) := by
    simp only [inB]; exact hib
  have hσ' : Assumption.readEReal .f32 (inB p L g v 7132) =
      some (.ok ((abiFloat p.scaleLog2Bits : ℝ) : EReal)) := by
    simp only [inB]; exact hσ
  obtain ⟨-, -, h1362⟩ := ba_closed p L g v hx hxt hib' hib0 hσ' hσ0
  have hXt := TraceSoft.x_ne_top hσ0 hxt (gBA (maxBA v x (abiFloat p.invScaleBits)))
  have hmo := mOf_eq hxt hx
  rw [h1362]
  simp only [stepF, keepBR, xBias, hmo]
  split_ifs
  · exact .inl ⟨rfl, rfl⟩
  · rw [ex2E_pw hXt, SoftOps.okVal_ok]
    exact .inr rfl

/-- **The plain round's factor word** is its fold factor. -/
theorem factorP_val {p : Params} {L : Launch} {m0 : Mem0} (hp : Pre p L m0) (g : Nat) (v : V)
    (hv : TraceSoft.MInvML v.m v.l) : FacW (vPA p L g v 1492) (stepF p .plain v) := by
  obtain ⟨⟨x, hxt, hx⟩, l, -, hl⟩ := hv
  have hmo := mOf_eq hxt hx
  induction x using EReal.rec with
  | top => exact absurd rfl hxt
  | coe x =>
    rw [TraceSoft.erealValue_coeR] at hx
    obtain ⟨-, h2, -⟩ := plain_round hp g v hx hl
    rw [h2]
    simp only [stepF, keepP, hmo, EReal.coe_ne_bot, ↓reduceIte, EReal.toReal_coe]
    split_ifs
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr rfl
  | bot =>
    rw [SoftOps.erealValue_botP] at hx
    obtain ⟨-, -, -, h1492⟩ := pa_ninf p L g v hx (scale_read hp).1 (scale_read hp).2
    rw [h1492]
    simp only [stepF, hmo, ↓reduceIte]
    exact .inr rfl

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft.RdC
open PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Softmax

noncomputable section
set_option linter.unusedSimpArgs false

variable {p : Params} {L : Launch} {g : Nat}

/-- The sites of a later round after its statistics store. -/
@[expose] def AS : Site → Prop
  | .narr r | .pst r _ | .pwst r _ | .parr r | .pws r | .pel r | .parr2 r | .pwend r =>
    r ≠ .first
  | _ => False

/-- A site after a round's statistics store is entered from one, or from the store. -/
theorem as_entry {d d' : Control.D} {e : Event}
    (hn : Control.succ p L g d e = some (some d')) (h' : AS d'.site) :
    AS d.site ∨ ∃ pl, d.site = .stat pl := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;>
    simp only [Control.succ, Control.afterTotal, Control.scanExit, Control.loopHead,
      Control.D.ite, Control.passStart, Control.scAt, Control.word32, Control.afterTiles,
      afterLoads, pstNext, Control.afterRound, Control.afterFirst, Control.afterBias,
      Control.afterPlain, Control.plainEntry] at hn <;>
    (repeat' split at hn) <;> (try simp only [Option.some.injEq, reduceCtorEq,
      Option.map_some, Option.map_none] at hn) <;> (try subst hn) <;>
    simp_all [AS]

/-- A closing poll stays at a site after the statistics store only by staying. -/
theorem pwend_as {d d' : Control.D} {e : Event} {r : Rd}
    (hn : Control.succ p L g d e = some (some d')) (hs : d.site = .pwend r)
    (h' : AS d'.site) : d'.site = .pwend r := by
  rcases d with ⟨site, v, k, acc⟩
  simp only at hs
  subst hs
  simp only [Control.succ, Control.D.ite] at hn
  (repeat' split at hn) <;> (try simp only [Option.some.injEq, reduceCtorEq,
      Option.map_some, Option.map_none] at hn) <;> (try subst hn) <;> try rfl
  exfalso
  rcases afterRound_site (p := p) (L := L) (g := g) ⟨.pwend r, v, k, acc⟩ r with
    ⟨r', h⟩ | h <;> rw [h] at h' <;> exact h'

variable {X : Execution} {m : Mem0}

/-- A statistics store at position `k`. -/
@[expose] def StatAt (p : Params) (L : Launch) (X : Execution) (g k : Nat) : Prop :=
  (∃ d pl, Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)) ∧
    d.site = .stat pl) ∧
  ∃ pc a bs, X.get (g, k) = some ⟨pc, .wr a bs⟩ ∧
    a.loc = Iface.statLoc L (Iface.cta L g) (Iface.softStage L g) (Iface.row L g) 0

/-- **A site after a round's statistics store follows the store** within its credit epoch. -/
theorem stat_before (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hg : g < L.threads) (hw : Iface.IsSoft L g) {i : Nat} {di : Control.D}
    (hσi : Frame.stateAt (Thread.ctl p L) X g i = some (some (.inr ⟨.softmax, di⟩)))
    (hi0 : ¬ AS di.site) :
    ∀ k d, i ≤ k → k ≤ (X.tr g).length →
      (∀ j' e', i ≤ j' → j' < k → X.get (g, j') = some e' → ∀ f, e'.kind ≠ .ub f) →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)) →
      AS d.site → (ctOf L X g k).C = (ctOf L X g i).C →
      ∃ k', i ≤ k' ∧ k' < k ∧ (ctOf L X g k').C = (ctOf L X g i).C ∧ StatAt p L X g k' := by
  intro k d hik hk hub hσ
  refine lift_from (p := p) (L := L) (X := X) (g := g) (i := i)
    (fun d j => AS d.site → (ctOf L X g j).C = (ctOf L X g i).C →
      ∃ k', i ≤ k' ∧ k' < j ∧ (ctOf L X g k').C = (ctOf L X g i).C ∧ StatAt p L X g k')
    hσi (fun h => absurd h hi0) ?_ k d hik hk hub hσ
  intro j d e d' hij hσj IH he hub' hn has hC
  have hc := ct_step (L := L) he
  have hm := c_mono (L := L) (X := X) (g := g) hij
  rcases as_entry hn has with h1 | ⟨pl, h1⟩
  · obtain ⟨k', h2, h3, h4, h5⟩ := IH h1 (by omega)
    exact ⟨k', h2, by omega, h4, h5⟩
  · refine ⟨j, hij, by omega, by omega, ⟨d, pl, hσj, h1⟩, ?_⟩
    have hx := evX_at hp hX hg hw he hub' hσj
    simp only [EvX, h1] at hx
    obtain ⟨a, bs, hk', hl, -⟩ := hx
    exact ⟨e.pc, a, bs, by rw [he, ← hk'], hl⟩

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft.RdC

namespace PTX.Kernels.TmlFa4Fwd.Proof.Values
open PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Iface

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

theorem readF_facW {w : Value} {y : ℝ} (h : Softmax.Data.FacW w y) {v' : Value}
    (hv : storeValue 32 w = .ok v') : readF v'.toBytes 1 = y := by
  rcases h with ⟨rfl, rfl⟩ | rfl
  · rw [storeValue_of_bytes (by rfl)] at hv
    obtain rfl := (Except.ok.inj hv).symm
    exact readF_one 1
  · rw [storeValue_of_bytes (by rfl)] at hv
    obtain rfl := (Except.ok.inj hv).symm
    exact readF_f32 y 1

/-- **The stored factors of the finished lanes.** -/
theorem laneF_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {S : TraceSched.CollSched L} (hS : SchedW p L X S)
    (hl : SoftLoads L X) (hbw : BiasWords p L X) : LaneF p L X := by
  intro h hh hw t hT hmax u hu1 hun
  have cl := softLaneOf hp hX htr hS hh hw hT
  obtain ⟨k, pc, a, bs, he, hloc⟩ := hmax
  obtain ⟨d1, hσ1, hs1, -⟩ := stat_word1 cl he rfl hloc
  have hk1 : k ≤ (X.tr h).length := (List.getElem?_eq_some_iff.mp he).1.le
  have hno1 := noUb_of hX he
  obtain ⟨V, r, hR⟩ := RdC.rounds_of cl hl hbw hk1 hσ1 (by rw [hs1]; trivial) hno1
  have hq := setV_eq cl hl hbw hR hk1 hno1 hun
  obtain ⟨j, dd, dd', hj, hC, hC1, hdd, hs, -, hdd', -⟩ := hR.at_end (u - 1) (by omega)
  obtain ⟨j2, ee, -, hj2, hC2, -, hee, hs2, hv2, -⟩ := hR.at_end u hun
  have hσj := Thread.ctl_of_code_inr hdd
  have hσj1 := Thread.ctl_of_code_inr hdd'
  have hwl : warp L h < 8 := hw
  obtain ⟨ej, hej⟩ : ∃ ej, X.get (h, j) = some ej :=
    ⟨_, List.getElem?_eq_getElem (show j < (X.tr h).length by omega)⟩
  have hubj : ∀ f, ej.kind ≠ .ub f := hno1 j hj ej hej
  have hsucc := RdC.ctl_succ hej hσj hσj1
  have hL := led hp hX hh hwl (show j ≤ (X.tr h).length by omega) hσj
    (fun j' hj' => hno1 j' (by omega))
  have hL' := led hp hX hh hwl (show j + 1 ≤ (X.tr h).length by omega) hσj1
    (fun j' hj' => hno1 j' (by omega))
  have hev := (ev_at hp hX hh hej hubj hσj).1
  have hnAS : ¬ RdC.AS (Softmax.erase dd').site := by
    rcases RdC.c_step hej hev hsucc hL hL'
        (by show (rk dd.site).isSome ∨ _; rw [hs]; exact .inl rfl) with
      ⟨h1, -⟩ | ⟨-, r', hr', hne⟩
    · omega
    · exact fun has => hne (RdC.pwend_as hsucc hr' has)
  have hjj : j + 1 ≤ j2 := by
    by_contra hc
    have := RdC.c_mono (L := L) (X := X) (g := h) (show j2 ≤ j by omega)
    omega
  have hru : r u ≠ .first := fun h' => by have := (hR.first u hun).mp h'; omega
  obtain ⟨k', hk'1, hk'2, hCk', ⟨d0, pl, hσ0, hs0⟩, pc0, a0, bs0, hget, hloc0⟩ :=
    RdC.stat_before hp hX hh hw hσj1 hnAS j2 _ hjj (by omega)
      (fun j' e' _ h2 h3 => hno1 j' (by omega) e' h3) (Thread.ctl_of_code_inr hee)
      (by show RdC.AS ee.site; rw [hs2]; exact hru) (by omega)
  have hub0 : ∀ f, Kind.wr a0 bs0 ≠ .ub f := fun f h' => by cases h'
  have hcr := credit_wr_at (sat_of hp hX hh hwl hget hub0 hσ0) (.inl ⟨pl, hs0⟩)
  rw [← ct_C hwl] at hcr
  have hW : WStore X L h 0 u bs0 := ⟨k', pc0, a0, hget, hloc0, by simp only [nBars]; omega⟩
  obtain ⟨-, dd0, hdd0, her0, v0, hv0, hbs0⟩ := wr_bytes hp hX hl hbw hh hw hget rfl hσ0
  have hsd0 : dd0.site = .stat pl := by rw [← hs0, ← her0]; rfl
  have hk0 : k' ≤ (X.tr h).length := (List.getElem?_eq_some_iff.mp hget).1.le
  have hvv : ee.v = dd0.v :=
    (RdC.stl_const cl hl hbw (Thread.ctl_of_code_inr hdd0)
      (by show RdC.Stl dd0.site; rw [hsd0]; trivial) hdd0 j2 _ (by omega) (by omega)
      (fun j' h' e' he' => hno1 j' (by omega) e' he') (Thread.ctl_of_code_inr hee)
      (by omega)).2 ee hee
  have hI := minv hp k' dd0 hk0 hdd0 (by rw [hsd0]; trivial)
  obtain ⟨d0', hσ0', hcase⟩ := stat_word0 cl hget rfl hloc0
  rw [hσ0] at hσ0'
  simp only [Option.some.injEq, Sum.inr.injEq] at hσ0'
  obtain rfl := eq_of_heq (Sigma.mk.inj_iff.mp hσ0').2
  have hnb : nBars X L h k' = u := by simp only [nBars]; omega
  obtain ⟨pl', hs', -, -, hpl⟩ : ∃ pl', d0.site = .stat pl' ∧ 1 ≤ nBars X L h k' ∧
      nBars X L h k' < t.n ∧ (pl' = false ↔ nBars X L h k' ≤ biasRounds p L h t) := by
    rcases hcase with h5 | ⟨h5, -⟩
    · exact h5
    · rw [hs0] at h5; cases h5
  rw [hs0] at hs'
  cases hs'
  rw [hnb] at hpl
  rw [wordReal_of cl (.inl rfl) hW, hbs0, hq.1, hq.2, ← hv2, hvv]
  rw [hs0] at hv0
  cases pl
  · have hb : r u = .bias := (hR.bias u hun).mpr ⟨hu1, hpl.mp rfl⟩
    rw [hb]
    change storeValue 32 (Softmax.Data.vBA p L h dd0.v 1362) = _ at hv0
    exact readF_facW (Softmax.Data.factorB_val hp h dd0.v hI) hv0
  · have hb : r u = .plain := (hR.plain u hun).mpr (by
      by_contra hc; exact absurd (hpl.mpr (by omega)) (by simp))
    rw [hb]
    change storeValue 32 (Softmax.Data.vPA p L h dd0.v 1492) = _ at hv0
    exact readF_facW (Softmax.Data.factorP_val hp h dd0.v hI) hv0

end
end PTX.Kernels.TmlFa4Fwd.Proof.Values

/-! # The P stores' values as the fold's probabilities -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.Kernels.TmlFa4Fwd.Proof

noncomputable section

theorem PcolP_prob (p : Params) (v : V) (M : ℝ) (n : Nat) :
    PcolP p v M n = Math.prob (abiFloat p.scaleLog2Bits) (M : EReal) (pcol v n : EReal) := by
  simp only [PcolP, pcol, Math.prob, EReal.coe_ne_bot, ↓reduceIte, EReal.toReal_coe]

theorem PcolB_prob (v : V) {ibr σ : ℝ} (hib : 0 < ibr) (hσ : 0 < σ) (M : ℝ) (n : Nat) :
    PcolB v ibr σ (M * -σ) n = Math.prob σ (M : EReal) (xB v ibr n) := by
  unfold PcolB
  exact pw_prob hσ M (bel_ne_top v _ _ hib _ _)

set_option maxRecDepth 100000 in
/-- **The P-store words of every round** pack the fold's probabilities of its columns. -/
theorem pst_vals_prob {p : Params} {L : Launch} {m0 : Mem0} (hp : Pre p L m0) (g : Nat) (r : Rd)
    (v : V) (hv : r ≠ .first → TraceSoft.MInvML v.m v.l) (q : Fin 4) {j : Nat} (hj : j < 16) :
    ((TraceSoft.tsSrcs (Site.pst r q).pc).map (tbl p L g (.pst r q) v))[j]? =
      some (.pair
        (.float .bf16 (Math.prob (abiFloat p.scaleLog2Bits) (stepM p L g r v : EReal)
          (stepX p L g r v (2 * (16 * q.val + j)))))
        (.float .bf16 (Math.prob (abiFloat p.scaleLog2Bits) (stepM p L g r v : EReal)
          (stepX p L g r v (2 * (16 * q.val + j) + 1))))) := by
  cases r with
  | first =>
    rw [pst_first_vals hp g v q hj, PF_prob hp g v, PF_prob hp g v]
    rfl
  | plain =>
    obtain ⟨⟨x, hxt, hx⟩, -⟩ := hv (by simp)
    have hmo := mOf_eq hxt hx
    have hM : vPA p L g v 5514 = .float .f32 (stepM p L g .plain v) := by
      induction x using EReal.rec with
      | top => exact absurd rfl hxt
      | coe y =>
        rw [TraceSoft.erealValue_coeR] at hx
        rw [(pa_closed p L g v hx (scale_read hp).1).2.2.1]
        simp only [stepM, keepP, hmo, EReal.coe_ne_bot, ↓reduceIte, EReal.toReal_coe]
      | bot =>
        rw [SoftOps.erealValue_botP] at hx
        rw [(pa_ninf p L g v hx (scale_read hp).1 (scale_read hp).2).2.2.1]
        simp only [stepM, hmo, ↓reduceIte]
    rw [pst_plain_vals hp g v hM q hj, PcolP_prob, PcolP_prob]
    rfl
  | bias =>
    obtain ⟨⟨x, hxt, hx⟩, -⟩ := hv (by simp)
    have hmo := mOf_eq hxt hx
    obtain ⟨hib, hib0⟩ := invScale_pair hp
    obtain ⟨hσ, hσ0⟩ := scale_word hp
    have hib' : SoftOps.pairRead (inB p L g v 7896) =
        some (.ok (((abiFloat p.invScaleBits : ℝ) : EReal), ((abiFloat p.invScaleBits : ℝ) :
          EReal))) := by
      simp only [inB]; exact hib
    have hσ' : Assumption.readEReal .f32 (inB p L g v 7132) =
        some (.ok ((abiFloat p.scaleLog2Bits : ℝ) : EReal)) := by
      simp only [inB]; exact hσ
    have hσ2 : SoftOps.pairRead (joinValue (inBB p L g v 7132) (inBB p L g v 7132)) =
        some (.ok (((abiFloat p.scaleLog2Bits : ℝ) : EReal), ((abiFloat p.scaleLog2Bits : ℝ) :
          EReal))) := by
      rw [inBB_of (r := 7132) (by decide) (by decide), TraceSoft.vBA_7132]
      exact scale_pair hp
    have ha := ba_a p L g v hx hxt hib' hib0 hσ' hσ0
    rw [scl_eq] at ha
    have ha' : SoftOps.mulE (inBB p L g v 4565) (inBB p L g v 1230) = .ok (.float .f32
        (stepM p L g .bias v * -abiFloat p.scaleLog2Bits)) := by
      rw [ha]
      simp only [stepM, keepBR, xBias, hmo]
    rw [pst_bias_vals p L g v hib' hib0 hσ0 hσ2 ha' q hj, PcolB_prob v hib0 hσ0,
      PcolB_prob v hib0 hσ0]
    rfl

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data

namespace PTX.Kernels.TmlFa4Fwd.Proof.Values
open PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Iface

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A round's values are those of any of its settled positions.** -/
theorem setV_of {S : TraceSched.CollSched L} {h : Nat} {t : Tile} (c : SoftLane p L m X S h t)
    (hl : SoftLoads L X) (hbw : BiasWords p L X) {u k : Nat} {dd : Softmax.D}
    (hset : SetAt p L X h u k dd) : setV p L X h u = dd.v := by
  have hex : ∃ k dd, SetAt p L X h u k dd := ⟨k, dd, hset⟩
  obtain ⟨hk, hno, hdd, hst, hC⟩ := hset
  obtain ⟨k', dd', ⟨hk', hno', hdd', hst', hC'⟩, hsv⟩ : ∃ k' dd', SetAt p L X h u k' dd' ∧
      setV p L X h u = dd'.v :=
    ⟨_, _, hex.choose_spec.choose_spec, by unfold setV; rw [dite_eq_left_of_eq_true (eq_true hex)]⟩
  rw [hsv]
  rcases Nat.le_total k' k with hle | hle
  · exact ((RdC.stl_const c hl hbw (Thread.ctl_of_code_inr hdd') hst' hdd' k _ hle
      hk hno (Thread.ctl_of_code_inr hdd) (by rw [hC, hC'])).2 dd hdd).symm
  · exact (RdC.stl_const c hl hbw (Thread.ctl_of_code_inr hdd) hst hdd k'
      _ hle hk' hno' (Thread.ctl_of_code_inr hdd') (by rw [hC, hC'])).2 dd' hdd'

/-- **The P stores of the softmax lanes pack the probabilities.** -/
theorem laneP_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {S : TraceSched.CollSched L} (hS : SchedW p L X S)
    (hl : SoftLoads L X) (hbw : BiasWords p L X) : LaneP p L X := by
  intro h hh hw i a vals j u x y hst hj hu hc hy
  obtain ⟨pc, he⟩ := hst
  have hk : (Event.mk pc (.tc (.st a vals .s32x32b))).kind = .tc (.st a vals .s32x32b) := rfl
  have hub : ∀ f, (Event.mk pc (.tc (.st a vals .s32x32b))).kind ≠ .ub f :=
    fun f h' => by cases h'
  have hwl : warp L h < 8 := hw
  obtain ⟨d, hσ⟩ := soft_state hp hX htr hwl he hub (by simp)
  obtain ⟨hE, hi⟩ := ev_at hp hX hh he hub hσ
  obtain ⟨r, q, hs, -⟩ := st_site hE hi hk
  have hr : Role.ofWarp (Thread.warp L h) = .softmax := by
    have hw' : Thread.warp L h < 8 := hw
    unfold Role.ofWarp; simp [hw']
  have hkl : i < (X.tr h).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨t, hT⟩ := tile_at hp hX (Local.inputWords hp hX) hS.soft hh hr hkl hσ
    (hS.rb h hh i) (.inl (by rw [hs]; trivial))
  have hT' : Thread.tileMap p L (cta L h) = some t := hT
  have cl := softLaneOf hp hX htr hS hh hw hT'
  obtain ⟨dd, hdd, her, hlink⟩ := pstore_link hp hX hl hbw hh hw he hk hσ hs
  have hsd : dd.site = .pst r q := by rw [← hs, ← her]; rfl
  obtain ⟨u', hC, -, h1, h2, h3⟩ := cl.round he hσ (r := r) (by rw [hs]; rfl)
  have hL := cl.led he hσ
  simp only [Led, hs] at hL
  obtain ⟨u'', hR, -⟩ := hL
  simp only [Rnd] at hR
  rw [← ct_S cl.hw] at hu
  have hu' : u' = u := by omega
  subst hu'
  have hset : SetAt p L X h u' i dd :=
    ⟨hkl.le, noUb_of hX he, hdd, by show RdC.Stl dd.site; rw [hsd]; trivial, hC⟩
  have hsv := setV_of cl hl hbw hset
  have hrd : rdAt p L h t u' = r := by
    unfold rdAt
    rcases Nat.eq_zero_or_pos u' with h0 | h0
    · rw [ite_eq_left_iff.mpr (fun h' => absurd h0 h')]; exact (h1.mpr h0).symm
    · rw [ite_eq_right_iff.mpr (fun h' => absurd h' (by omega))]
      split_ifs with hb
      · exact (h2.mpr ⟨h0, hb⟩).symm
      · exact (h3.mpr (by omega)).symm
  have hpA : ∀ n, pAt p L X h u' n = Math.prob (abiFloat p.scaleLog2Bits)
      (Softmax.Data.stepM p L h r dd.v : EReal) (Softmax.Data.stepX p L h r dd.v n) := by
    intro n
    simp only [pAt, mAt, hT', hrd, hsv]
  refine hlink (pAt p L X h u') (fun j hj => ?_) j x y hj hc hy
  rw [hpA, hpA]
  refine Softmax.Data.pst_vals_prob hp h r dd.v (fun hne => ?_) q hj
  exact minv hp i dd hkl.le hdd (by rw [hsd]; exact hne)

end
end PTX.Kernels.TmlFa4Fwd.Proof.Values

/-! # The plain rounds' keys -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
open PTX PTX.V5 PTX.V5.Core

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- **A plain round's keys are attended and left of the packed Bias window.** -/
theorem plain_geom (hp : Pre p L m) {t : Iface.Tile}
    (hT : Thread.tileMap p L (Iface.cta L g) = some t) (hw : Iface.warp L g < 8)
    (hval : t.Valid p (Iface.softStage L g) (Iface.row L g)) {u : Nat}
    (hu : biasRounds p L g t < u) (hn : u < t.n) {k : Nat} (hk : k < 128) :
    t.key u k < p.keyCount t.batch (t.rowOf (Iface.softStage L g) (Iface.row L g)) ∧
      p.biasColumn t.batch (t.rowOf (Iface.softStage L g) (Iface.row L g)) (t.key u k) < 0 := by
  obtain ⟨-, b, hW, rfl⟩ := Thread.tileMap_some hT
  have hbb := hW.1
  obtain ⟨-, hqk, -⟩ := hp.lengths b hbb
  have hst : (if Softmax.stg L g = true then 1 else 0) = Iface.softStage L g := by
    rw [stg_eq hw]; unfold Iface.softStage; split <;> simp_all <;> omega
  have hst1 : Iface.softStage L g ≤ 1 := by unfold Iface.softStage; omega
  have hrow : Iface.row L g < 128 := by unfold Iface.row; omega
  simp only [biasRounds, sbOf, hst, plainW, stageBlocks] at hu
  simp only [Thread.workTile, Iface.Tile.Valid, Iface.Tile.rowOf, Iface.Tile.key,
    Params.qLength, Params.keyCount, Params.biasColumn] at hval hu hn ⊢
  generalize (Epilogue.assignedCoordinates p b (Iface.cta L g)).1 = a at hval hu hn ⊢
  simp only [Thread.tileBlocks, Params.qLength] at hu hn ⊢
  generalize Iface.softStage L g = st at hval hu hst1 ⊢
  generalize Iface.row L g = ρ at hval hrow ⊢
  simp only [Params.qLength] at hqk
  have h1 : (256 * a + 128 * st + ρ) / 128 = 2 * a + st := by omega
  rw [h1]
  constructor <;> omega

/-- **Every round's keys are left of the packed Bias window's end** (the first round's attended
ones), and a key left of the window is attended. -/
theorem key_cover (hp : Pre p L m) {t : Iface.Tile}
    (hT : Thread.tileMap p L (Iface.cta L g) = some t) (hw : Iface.warp L g < 8)
    (hval : t.Valid p (Iface.softStage L g) (Iface.row L g)) {u : Nat} (hn : u < t.n) {k : Nat}
    (hk : k < 128) :
    ((u ≠ 0 ∨ t.key u k < p.keyCount t.batch (t.rowOf (Iface.softStage L g) (Iface.row L g))) →
      p.biasColumn t.batch (t.rowOf (Iface.softStage L g) (Iface.row L g)) (t.key u k) < 1280) ∧
    (p.biasColumn t.batch (t.rowOf (Iface.softStage L g) (Iface.row L g)) (t.key u k) < 0 →
      t.key u k < p.keyCount t.batch (t.rowOf (Iface.softStage L g) (Iface.row L g))) := by
  obtain ⟨-, b, hW, rfl⟩ := Thread.tileMap_some hT
  have hbb := hW.1
  obtain ⟨-, hqk, -⟩ := hp.lengths b hbb
  have hst1 : Iface.softStage L g ≤ 1 := by unfold Iface.softStage; omega
  have hrow : Iface.row L g < 128 := by unfold Iface.row; omega
  simp only [Thread.workTile, Iface.Tile.Valid, Iface.Tile.rowOf, Iface.Tile.key,
    Params.qLength, Params.keyCount, Params.biasColumn] at hval hn ⊢
  generalize (Epilogue.assignedCoordinates p b (Iface.cta L g)).1 = a at hval hn ⊢
  simp only [Thread.tileBlocks, Params.qLength] at hn ⊢
  generalize Iface.softStage L g = st at hval hst1 ⊢
  generalize Iface.row L g = ρ at hval hrow ⊢
  simp only [Params.qLength] at hqk
  have h1 : (256 * a + 128 * st + ρ) / 128 = 2 * a + st := by omega
  rw [h1]
  constructor <;> omega

end PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft

/-! # The Bias read of every chunk and sub-step -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft.BldL
open PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32 PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open PTX.Kernels.TmlFa4Fwd.Proof.Cert

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

private def dstOfInstrG (ins : Instr) : Nat :=
  match ins.op with
  | .move m => match m.dsts with | some d :: _ => d | _ => 0
  | .int i => match i.dsts with | some d :: _ => d | _ => 0
  | .warp w => match w.dsts with | some d :: _ => d | _ => 0
  | .mem m => match m.dsts with | some d :: _ => d | _ => 0
  | .float f => match f.dsts with | some d :: _ => d | _ => 0
  | .cvt c => c.d
  | .addr (.cvta _ _ _ d _) => d
  | .addr (.mapa _ _ d _ _) => d
  | .addr (.isspacep _ d _) => d
  | .addr (.getctarank _ _ d _) => d
  | .mbarWait d .. => d
  | _ => 0

private theorem dstAt_shardG {basePc : Nat} {shard : List Instr}
    (hslice : checkCodeSlice kernel basePc shard) {pc r : Nat}
    (hle : basePc ≤ pc)
    (h : (match shard[pc - basePc]? with
        | some ins => dstOfInstrG ins == r
        | none => false) = true) :
    dstAt pc = r := by
  cases hs : shard[pc - basePc]? with
  | none => simp [hs] at h
  | some ins =>
    simp only [hs, beq_iff_eq] at h
    have hc : Decoded.kernel.code[pc]? = some ins :=
      shard_code hslice (by simp [shardInstr, hle, hs])
    cases ins with
    | mk gd op =>
      cases op <;> simp only [dstAt, dstOfInstrG, hc] at h ⊢ <;> exact h

private theorem rD_eqG : dstAt 3302 = 2784 ∧ dstAt 5188 = 4170 := by
  refine ⟨?_, ?_⟩ <;> exact dstAt_shardG Shard4.shardCode_ok (by decide) (by kernel_rfl)

private theorem readBits_w32G {t : TState} {r : Nat} {x : BitVec 64}
    (hr : t.regs r = some (w32 x)) : readBits L g t 32 (.reg r) = .ok (truncBits 32 x) := by
  simp [readBits, readReg, hr, w32, bind, Except.bind, pure, Except.pure]

private theorem fires_load_shG {pc base : Nat} {a : MemAccess}
    {t : TState} {e : Event} {o : Option TState} {x : BitVec 64} {off : Nat}
    (hr0 : a.rule = some .threadAccess) (hl : a.locSpace? = some .shared)
    (hb : a.addr.base = .reg base 32) (hk : a.kind = .load) (hs : a.sem = .weak)
    (hnc : a.nc = false) (hoff : a.addr.off = (off : Int)) (hw : a.elem.width = 32)
    (hreg : t.regs base = some (w32 x))
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e o)
    (hub : ∀ f, e.kind ≠ .ub f) :
    ∃ acc bs, e.kind = .rd acc bs ∧ acc.loc = ⟨.shared, g / L.block,
      (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat + 4 * t.sub⟩ := by
  change Fires pc (memTmpl Assumptions.all L g t a) e o at hf
  rw [memTmpl_direct_weakLoad hr0 hl hb hk hs] at hf
  unfold loadTmpl at hf
  have heff : effAddr L g t .shared base a.addr.off = .ok ⟨.shared, g / L.block,
      (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat⟩ := by
    simp only [effAddr, sharedEffAddr, readReg, hreg, w32, readBits_w32G hreg, hoff, bind,
      Except.bind, pure, Except.pure]
  rw [heff, hnc, hw] at hf
  simp only [bind, Except.bind, elemAcc] at hf
  by_cases hal : (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat %
      (4 * a.regs.length) = 0
  · have hc : ¬(32 / 8 = 0 ∨ (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat %
        (32 / 8 * a.regs.length) ≠ 0) := by
      simp only [show (32 : Nat) / 8 = 4 from rfl]; omega
    simp only [hc, ↓reduceIte, pure, Except.pure, Bool.false_eq_true, Fires] at hf
    obtain ⟨bs, -, he, -⟩ := hf
    exact ⟨_, bs, by rw [he], by simp [Loc.at]⟩
  · have hc : (32 / 8 = 0 ∨ (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat %
        (32 / 8 * a.regs.length) ≠ 0) := by
      simp only [show (32 : Nat) / 8 = 4 from rfl]; omega
    simp only [hc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, Fires] at hf
    exact absurd (by rw [hf.1]) (hub _)


private theorem trG (x : BitVec 64) : (truncBits 32 x).toNat = x.toNat % 2 ^ 32 := by
  simp only [truncBits, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))

private theorem i32G {n : Nat} (h : n < 2 ^ 31) : (i32 (n : Int)).toNat = n := by
  simp only [i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega

private theorem andiG (x : BitVec 64) {n : Nat} (hn : n < 2 ^ 31) :
    (andi x (n : Int)).toNat = (x.toNat % 2 ^ 32) &&& n := by
  simp only [andi, BitVec.toNat_and, r32, trG, i32G hn]

private theorem shr112G : ∀ R < 8, ∀ C < 8, (16 * R + 2 * C) &&& 112 = 16 * R := by decide
private theorem xor16G : ∀ R < 8, ∀ C < 8, (16 * C) ^^^ (16 * R) = 16 * (C ^^^ R) := by
  decide

private theorem swz_natG {Q R C : Nat} (hR : R < 8) (hC : C < 8) :
    (1024 * Q + 128 * R + 16 * C) ^^^ (16 * R) = 1024 * Q + 128 * R + 16 * (C ^^^ R) := by
  have hx : C ^^^ R < 8 := Nat.xor_lt_two_pow (n := 3) hC hR
  have h1 := Nat.xor_div_two_pow (a := 1024 * Q + 128 * R + 16 * C) (b := 16 * R) (n := 7)
  have h2 := Nat.xor_mod_two_pow (a := 1024 * Q + 128 * R + 16 * C) (b := 16 * R) (n := 7)
  have e1 : (1024 * Q + 128 * R + 16 * C) / 2 ^ 7 = 8 * Q + R := by omega
  have e2 : 16 * R / 2 ^ 7 = 0 := by omega
  have e3 : (1024 * Q + 128 * R + 16 * C) % 2 ^ 7 = 16 * C := by omega
  have e4 : 16 * R % 2 ^ 7 = 16 * R := by omega
  rw [e1, e2, Nat.xor_zero] at h1
  rw [e3, e4, xor16G R hR C hC] at h2
  have := Nat.div_add_mod ((1024 * Q + 128 * R + 16 * C) ^^^ (16 * R)) (2 ^ 7)
  rw [h1, h2] at this
  omega

private theorem swz_valG {x : BitVec 64} {Q R C : Nat} (hR : R < 8) (hC : C < 8)
    (hx : x.toNat = 1024 * Q + 128 * R + 16 * C) (hlt : 1024 * Q + 128 * R + 16 * C < 2 ^ 32) :
    (swz x).toNat = 1024 * Q + 128 * R + 16 * (C ^^^ R) := by
  have h3 : (shru x ((3 : Nat) : Int)).toNat = 128 * Q + 16 * R + 2 * C := by
    unfold shru
    simp only [i32G (show 3 < 2 ^ 31 by omega), show ¬ (3 ≥ 32) by omega, ↓reduceIte]
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, r32, trG, hx,
      Nat.mod_eq_of_lt hlt]
    omega
  have ha : (andi (shru x ((3 : Nat) : Int)) ((112 : Nat) : Int)).toNat = 16 * R := by
    rw [andiG _ (by decide), h3, Nat.mod_eq_of_lt (by omega)]
    have h1 : (128 * Q + 16 * R + 2 * C) &&& 112 < 2 ^ 7 :=
      lt_of_le_of_lt Nat.and_le_right (by decide)
    have h2 := Nat.and_mod_two_pow (a := 128 * Q + 16 * R + 2 * C) (b := 112) (n := 7)
    rw [Nat.mod_eq_of_lt h1, show 112 % 2 ^ 7 = 112 by decide,
      show (128 * Q + 16 * R + 2 * C) % 2 ^ 7 = 16 * R + 2 * C by omega] at h2
    rw [h2, shr112G R hR C hC]
  show (xor32 (andi (shru x ((3 : Nat) : Int)) ((112 : Nat) : Int)) x).toNat = _
  simp only [xor32, BitVec.toNat_xor, r32, trG]
  rw [ha, hx, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt, Nat.xor_comm,
    swz_natG hR hC]

private theorem rowSb_valG (hp : Pre p L m) :
    (rowSb L g).toNat = L.sharedBase + 128 * Iface.row L g := by
  have hs := hp.shared
  have hb := hp.block
  have hlt : g % L.block < 512 := by rw [hb]; exact Nat.mod_lt _ (by decide)
  have ht : (tidW L g).toNat = g % L.block := by
    simp only [tidW, Launch.oneDim_tidOf hp.cluster.2.2, Dim3.get, trG, BitVec.toNat_ofNat]
    omega
  have h7 : (i32 7).toNat = 7 := by decide
  have hsh : (shl (tidW L g) 7).toNat = (g % L.block) * 128 := by
    simp only [shl, h7, show ¬ (7 ≥ 32) by decide, ↓reduceIte, r32, trG,
      BitVec.toNat_shiftLeft, ht]
    generalize g % L.block = u at hlt ⊢
    rw [Nat.shiftLeft_eq]; omega
  have hand : (andi (shl (tidW L g) 7) 16256).toNat = 128 * Iface.row L g := by
    simp only [andi, r32, i32, trG, BitVec.toNat_and, hsh, Iface.row]
    have h1 : (BitVec.ofInt 64 16256).toNat % 2 ^ 32 = 16256 := by decide
    rw [h1]
    generalize g % L.block = u at hlt ⊢
    have h2 : u * 128 % 2 ^ 32 = u <<< 7 := by rw [Nat.shiftLeft_eq]; omega
    rw [h2, show (16256 : Nat) = 127 <<< 7 from rfl, ← Nat.shiftLeft_and_distrib,
      show (127 : Nat) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
    omega
  simp only [rowSb, add32, r32, trG, BitVec.toNat_add, sbW, BitVec.toNat_ofNat, hand]
  have : Iface.row L g < 128 := by simp only [Iface.row]; omega
  omega

private theorem bOff_valG (hw : Iface.warp L g < 8) :
    (bOff L g).toNat = 32768 * (Iface.warp L g / 4) := by
  have key : ∀ w, w < 8 → (sel (compare Cmp.gt IType.s 32 (r32 (BitVec.ofNat 64 w)) (i32 3))
      (i32 32768) (i32 0)).toNat = 32768 * (w / 4) := by decide
  exact key _ hw


private theorem dstAt_shard_allG {basePc : Nat} {shard : List Instr}
    (hslice : checkCodeSlice kernel basePc shard) {ps : List (Nat × Nat)}
    (h : ps.all (fun p => decide (basePc ≤ p.1) &&
      match shard[p.1 - basePc]? with | some ins => dstOfInstrG ins == p.2 | none => false) =
        true) :
    ∀ pc r, (pc, r) ∈ ps → dstAt pc = r := by
  intro pc r hp
  have hr := List.all_eq_true.mp h (pc, r) hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  exact dstAt_shardG hslice hr.1 hr.2

private theorem rBias1G (i : Fin 14) : dstAt (3312 + 4 * i.val) = 2794 + 4 * i.val := by
  have hall := dstAt_shard_allG Shard4.shardCode_ok
    (ps := (List.finRange 14).map fun k => (3312 + 4 * k.val, 2794 + 4 * k.val))
    (by decide +kernel)
  exact hall _ _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

private theorem rBias2G (i : Fin 14) : dstAt (5049 + 4 * i.val) = 3982 + 4 * i.val := by
  have hall := dstAt_shard_allG Shard4.shardCode_ok
    (ps := (List.finRange 14).map fun k => (5049 + 4 * k.val, 3982 + 4 * k.val))
    (by decide +kernel)
  exact hall _ _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

private theorem ofIntG {n : Nat} (h : n < 2 ^ 32) : (BitVec.ofInt 64 (n : Int)).toNat = n := by
  simp only [BitVec.toNat_ofInt]
  omega

/-- The address of chunk `8 Q + C` of the Bias row through the precomputed registers. -/
theorem bAddr_exact (hp : Pre p L m) (hw : Iface.warp L g < 8) {Q C : Nat} (hQ : Q < 2)
    (hC : C < 8) :
    (bAddr L g ((166912 + 16384 * Q + 16 * C : Nat) : Int)).toNat =
      L.sharedBase + 166912 + 32768 * (Iface.warp L g / 4) + 16384 * Q +
        128 * Iface.row L g + 16 * (C ^^^ Iface.row L g % 8) := by
  obtain ⟨hsb0, hsb, -⟩ := hp.shared
  have hr : Iface.row L g < 128 := by simp only [Iface.row]; omega
  have hR : Iface.row L g % 8 < 8 := Nat.mod_lt _ (by decide)
  have hw4 : Iface.warp L g / 4 ≤ 1 := by omega
  have hx : (addi (add32 (rowSb L g) (bOff L g)) ((166912 + 16384 * Q + 16 * C : Nat) : Int)).toNat
      = 1024 * (L.sharedBase / 1024 + Iface.row L g / 8 + 32 * (Iface.warp L g / 4) + 163 +
        16 * Q) + 128 * (Iface.row L g % 8) + 16 * C := by
    simp only [addi, add32, r32, trG, BitVec.toNat_add, rowSb_valG hp, bOff_valG hw]
    simp only [BitVec.toNat_ofInt]
    omega
  have hsw := swz_valG hR hC hx (by omega)
  simp only [bAddr]
  rw [hsw]
  omega

/-- The address of chunk `0` or `8` through the stage's first-chunk register. -/
theorem bAddr0_exact (hp : Pre p L m) (hw : Iface.warp L g < 8) {Q : Nat} (hQ : Q < 2) :
    (truncBits 32 (truncBits 32 (bAddr0 L g) + BitVec.ofInt 64 ((16384 * Q : Nat) : Int))).toNat
      = L.sharedBase + 166912 + 32768 * (Iface.warp L g / 4) + 16384 * Q +
        128 * Iface.row L g + 16 * (0 ^^^ Iface.row L g % 8) := by
  obtain ⟨hsb0, hsb, -⟩ := hp.shared
  have h0 := bAddr0_val hp hw
  have hr : Iface.row L g < 128 := by simp only [Iface.row]; omega
  have hw4 : Iface.warp L g / 4 ≤ 1 := by omega
  have hz : (BitVec.ofInt 64 ((0 : Nat) : Int)).toNat = 0 := by decide
  simp only [trG, BitVec.toNat_add, hz] at h0
  simp only [trG, BitVec.toNat_add, ofIntG (show 16384 * Q < 2 ^ 32 by omega), Nat.zero_xor]
  omega

/-- A chunk register read with offset zero. -/
theorem off0 (x : BitVec 64) (hx : x.toNat < 2 ^ 32) :
    (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 ((0 : Nat) : Int))).toNat = x.toNat := by
  have hz : (BitVec.ofInt 64 ((0 : Nat) : Int)).toNat = 0 := by decide
  simp only [trG, BitVec.toNat_add, hz]
  omega

/-- **The Bias load at an exact address** reads word `4 cc + sub` of the row. -/
theorem bld_one_loc (hw : Iface.warp L g < 8) {pc base : Nat} {a : MemAccess}
    {t : TState} {e : Event} {o : Option TState} {x : BitVec 64} {off cc : Nat}
    (hr0 : a.rule = some .threadAccess) (hl : a.locSpace? = some .shared)
    (hb : a.addr.base = .reg base 32) (hk : a.kind = .load) (hs : a.sem = .weak)
    (hnc : a.nc = false) (hoff : a.addr.off = (off : Int)) (hw32 : a.elem.width = 32)
    (hreg : t.regs base = some (w32 x)) (hsub : t.sub < 4)
    (hval : (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 (off : Int))).toNat =
      L.sharedBase + 166912 + 32768 * (Iface.warp L g / 4) + 16384 * (cc / 8) +
        128 * Iface.row L g + 16 * (cc % 8 ^^^ Iface.row L g % 8))
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e o)
    (hub : ∀ f, e.kind ≠ .ub f) {acc : Acc} {bs : List (Option Byte)} (he : e.kind = .rd acc bs) :
    acc.loc = Iface.biasLoc L (Iface.cta L g) (Iface.softStage L g) (Iface.row L g)
      (4 * cc + t.sub) := by
  obtain ⟨acc', bs', hk', hloc⟩ := fires_load_shG hr0 hl hb hk hs hnc hoff hw32 hreg hf hub
  rw [he] at hk'
  simp only [Kind.rd.injEq] at hk'
  obtain ⟨rfl, -⟩ := hk'
  rw [hloc, hval]
  have hw4 : Iface.warp L g / 4 % 2 = Iface.warp L g / 4 := by omega
  have e1 : (4 * cc + t.sub) / 32 = cc / 8 := by omega
  have e2 : (4 * cc + t.sub) % 32 / 4 = cc % 8 := by omega
  have e3 : (4 * cc + t.sub) % 4 = t.sub := by omega
  simp only [Iface.biasLoc, Iface.Sh.base, Iface.softStage, Iface.cta, hw4, e1, e2, e3]
  congr 1
  omega

/-- The exact address of a chunk read through a precomputed register. -/
theorem bAddr_hval (hp : Pre p L m) (hw : Iface.warp L g < 8) {cc : Nat} (hcc : cc < 16) :
    (truncBits 32 (truncBits 32 (bAddr L g ((166912 + 16384 * (cc / 8) + 16 * (cc % 8) : Nat) :
      Int)) + BitVec.ofInt 64 ((0 : Nat) : Int))).toNat =
      L.sharedBase + 166912 + 32768 * (Iface.warp L g / 4) + 16384 * (cc / 8) +
        128 * Iface.row L g + 16 * (cc % 8 ^^^ Iface.row L g % 8) := by
  obtain ⟨hsb0, hsb, -⟩ := hp.shared
  have h := bAddr_exact hp hw (Q := cc / 8) (C := cc % 8) (by omega) (by omega)
  have hr : Iface.row L g < 128 := by simp only [Iface.row]; omega
  have hw4 : Iface.warp L g / 4 ≤ 1 := by omega
  have hx : cc % 8 ^^^ Iface.row L g % 8 < 8 :=
    Nat.xor_lt_two_pow (n := 3) (by omega) (Nat.mod_lt _ (by decide))
  rw [off0 _ (by rw [h]; omega), h]

/-- The exact address of chunk `0` or `8`, through the first-chunk register. -/
theorem bAddr0_hval (hp : Pre p L m) (hw : Iface.warp L g < 8) {cc : Nat} (hcc : cc < 16)
    (h8 : cc % 8 = 0) :
    (truncBits 32 (truncBits 32 (bAddr0 L g) + BitVec.ofInt 64 ((16384 * (cc / 8) : Nat) :
      Int))).toNat =
      L.sharedBase + 166912 + 32768 * (Iface.warp L g / 4) + 16384 * (cc / 8) +
        128 * Iface.row L g + 16 * (cc % 8 ^^^ Iface.row L g % 8) := by
  rw [bAddr0_exact hp hw (Q := cc / 8) (by omega), h8]

/-- **The Bias read of chunk `c` at sub-step `k`** is the row's word `4 c + k`. -/
theorem bld_loc (hp : Pre p L m) (hw : Iface.warp L g < 8) {d : Control.D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} {b : Bool} {c : Fin 16} {a : Acc}
    {bs : List (Option Byte)}
    (hat : Control.AtD p L g d t) (hs : d.site = .bld b c)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (he : e.kind = .rd a bs) :
    a.loc = Iface.biasLoc L (Iface.cta L g) (Iface.softStage L g) (Iface.row L g)
      (4 * c.val + d.k.val) := by
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [he] at h; cases h
  have hsub : t.sub = d.k.val := hat.2.2.1
  have hsub4 : t.sub < 4 := by rw [hsub]; exact d.k.isLt
  rw [← hsub]
  have hsr := hat.2.2.2.2.2
  simp only [Control.SiteRegs, hs] at hsr
  rw [hs] at hc hf
  obtain ⟨d1, d2⟩ := rD_eqG
  cases b
  · obtain ⟨-, -, ⟨-, -, -, -, -, -, h0, -, -, -, hB⟩, -⟩ := hsr
    rw [d1] at h0
    replace hB : ∀ i : Fin 14, t.regs (2794 + 4 * i.val) =
        some (w32 (bAddr L g (bOffs.getD i.val 0))) := fun i => by
      rw [← rBias1G]; exact hB i
    fin_cases c
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_53)
      exact bld_one_loc hw (hf := hf) (off := 16384 * (0 / 8)) (cc := 0) rfl rfl rfl rfl rfl rfl
        rfl rfl h0 hsub4 (bAddr0_hval hp hw (by decide) (by decide)) hub he
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_54)
      have hr := hB ⟨13, by decide⟩
      rw [show bOffs.getD 13 0 = ((166912 + 16384 * (1 / 8) + 16 * (1 % 8) : Nat) : Int)
        by decide] at hr
      exact bld_one_loc hw (hf := hf) (off := 0) (cc := 1) rfl rfl rfl rfl rfl rfl rfl rfl hr
        hsub4 (bAddr_hval hp hw (by decide)) hub he
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_55)
      have hr := hB ⟨12, by decide⟩
      rw [show bOffs.getD 12 0 = ((166912 + 16384 * (2 / 8) + 16 * (2 % 8) : Nat) : Int)
        by decide] at hr
      exact bld_one_loc hw (hf := hf) (off := 0) (cc := 2) rfl rfl rfl rfl rfl rfl rfl rfl hr
        hsub4 (bAddr_hval hp hw (by decide)) hub he
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_56)
      have hr := hB ⟨11, by decide⟩
      rw [show bOffs.getD 11 0 = ((166912 + 16384 * (3 / 8) + 16 * (3 % 8) : Nat) : Int)
        by decide] at hr
      exact bld_one_loc hw (hf := hf) (off := 0) (cc := 3) rfl rfl rfl rfl rfl rfl rfl rfl hr
        hsub4 (bAddr_hval hp hw (by decide)) hub he
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_57)
      have hr := hB ⟨10, by decide⟩
      rw [show bOffs.getD 10 0 = ((166912 + 16384 * (4 / 8) + 16 * (4 % 8) : Nat) : Int)
        by decide] at hr
      exact bld_one_loc hw (hf := hf) (off := 0) (cc := 4) rfl rfl rfl rfl rfl rfl rfl rfl hr
        hsub4 (bAddr_hval hp hw (by decide)) hub he
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_58)
      have hr := hB ⟨9, by decide⟩
      rw [show bOffs.getD 9 0 = ((166912 + 16384 * (5 / 8) + 16 * (5 % 8) : Nat) : Int)
        by decide] at hr
      exact bld_one_loc hw (hf := hf) (off := 0) (cc := 5) rfl rfl rfl rfl rfl rfl rfl rfl hr
        hsub4 (bAddr_hval hp hw (by decide)) hub he
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_59)
      have hr := hB ⟨8, by decide⟩
      rw [show bOffs.getD 8 0 = ((166912 + 16384 * (6 / 8) + 16 * (6 % 8) : Nat) : Int)
        by decide] at hr
      exact bld_one_loc hw (hf := hf) (off := 0) (cc := 6) rfl rfl rfl rfl rfl rfl rfl rfl hr
        hsub4 (bAddr_hval hp hw (by decide)) hub he
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_60)
      have hr := hB ⟨7, by decide⟩
      rw [show bOffs.getD 7 0 = ((166912 + 16384 * (7 / 8) + 16 * (7 % 8) : Nat) : Int)
        by decide] at hr
      exact bld_one_loc hw (hf := hf) (off := 0) (cc := 7) rfl rfl rfl rfl rfl rfl rfl rfl hr
        hsub4 (bAddr_hval hp hw (by decide)) hub he
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_61)
      exact bld_one_loc hw (hf := hf) (off := 16384 * (8 / 8)) (cc := 8) rfl rfl rfl rfl rfl rfl
        rfl rfl h0 hsub4 (bAddr0_hval hp hw (by decide) (by decide)) hub he
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_62)
      have hr := hB ⟨6, by decide⟩
      rw [show bOffs.getD 6 0 = ((166912 + 16384 * (9 / 8) + 16 * (9 % 8) : Nat) : Int)
        by decide] at hr
      exact bld_one_loc hw (hf := hf) (off := 0) (cc := 9) rfl rfl rfl rfl rfl rfl rfl rfl hr
        hsub4 (bAddr_hval hp hw (by decide)) hub he
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_63)
      have hr := hB ⟨5, by decide⟩
      rw [show bOffs.getD 5 0 = ((166912 + 16384 * (10 / 8) + 16 * (10 % 8) : Nat) : Int)
        by decide] at hr
      exact bld_one_loc hw (hf := hf) (off := 0) (cc := 10) rfl rfl rfl rfl rfl rfl rfl rfl hr
        hsub4 (bAddr_hval hp hw (by decide)) hub he
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_64)
      have hr := hB ⟨4, by decide⟩
      rw [show bOffs.getD 4 0 = ((166912 + 16384 * (11 / 8) + 16 * (11 % 8) : Nat) : Int)
        by decide] at hr
      exact bld_one_loc hw (hf := hf) (off := 0) (cc := 11) rfl rfl rfl rfl rfl rfl rfl rfl hr
        hsub4 (bAddr_hval hp hw (by decide)) hub he
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_65)
      have hr := hB ⟨3, by decide⟩
      rw [show bOffs.getD 3 0 = ((166912 + 16384 * (12 / 8) + 16 * (12 % 8) : Nat) : Int)
        by decide] at hr
      exact bld_one_loc hw (hf := hf) (off := 0) (cc := 12) rfl rfl rfl rfl rfl rfl rfl rfl hr
        hsub4 (bAddr_hval hp hw (by decide)) hub he
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_66)
      have hr := hB ⟨2, by decide⟩
      rw [show bOffs.getD 2 0 = ((166912 + 16384 * (13 / 8) + 16 * (13 % 8) : Nat) : Int)
        by decide] at hr
      exact bld_one_loc hw (hf := hf) (off := 0) (cc := 13) rfl rfl rfl rfl rfl rfl rfl rfl hr
        hsub4 (bAddr_hval hp hw (by decide)) hub he
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_67)
      have hr := hB ⟨1, by decide⟩
      rw [show bOffs.getD 1 0 = ((166912 + 16384 * (14 / 8) + 16 * (14 % 8) : Nat) : Int)
        by decide] at hr
      exact bld_one_loc hw (hf := hf) (off := 0) (cc := 14) rfl rfl rfl rfl rfl rfl rfl rfl hr
        hsub4 (bAddr_hval hp hw (by decide)) hub he
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_68)
      have hr := hB ⟨0, by decide⟩
      rw [show bOffs.getD 0 0 = ((166912 + 16384 * (15 / 8) + 16 * (15 % 8) : Nat) : Int)
        by decide] at hr
      exact bld_one_loc hw (hf := hf) (off := 0) (cc := 15) rfl rfl rfl rfl rfl rfl rfl rfl hr
        hsub4 (bAddr_hval hp hw (by decide)) hub he
  · obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hB, -, h0,
      -⟩⟩ := hsr
    replace h0 := h0 (by simp only [Site.pc, ↓reduceIte]; omega)
    rw [d2] at h0
    replace hB : ∀ i : Fin 14, t.regs (3982 + 4 * i.val) =
        some (w32 (bAddr L g (bOffs.getD i.val 0))) := fun i => by
      rw [← rBias2G]; exact hB i
    fin_cases c
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_69)
      exact bld_one_loc hw (hf := hf) (off := 16384 * (0 / 8)) (cc := 0) rfl rfl rfl rfl rfl rfl
        rfl rfl h0 hsub4 (bAddr0_hval hp hw (by decide) (by decide)) hub he
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_70)
      have hr := hB ⟨13, by decide⟩
      rw [show bOffs.getD 13 0 = ((166912 + 16384 * (1 / 8) + 16 * (1 % 8) : Nat) : Int)
        by decide] at hr
      exact bld_one_loc hw (hf := hf) (off := 0) (cc := 1) rfl rfl rfl rfl rfl rfl rfl rfl hr
        hsub4 (bAddr_hval hp hw (by decide)) hub he
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_71)
      have hr := hB ⟨12, by decide⟩
      rw [show bOffs.getD 12 0 = ((166912 + 16384 * (2 / 8) + 16 * (2 % 8) : Nat) : Int)
        by decide] at hr
      exact bld_one_loc hw (hf := hf) (off := 0) (cc := 2) rfl rfl rfl rfl rfl rfl rfl rfl hr
        hsub4 (bAddr_hval hp hw (by decide)) hub he
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_72)
      have hr := hB ⟨11, by decide⟩
      rw [show bOffs.getD 11 0 = ((166912 + 16384 * (3 / 8) + 16 * (3 % 8) : Nat) : Int)
        by decide] at hr
      exact bld_one_loc hw (hf := hf) (off := 0) (cc := 3) rfl rfl rfl rfl rfl rfl rfl rfl hr
        hsub4 (bAddr_hval hp hw (by decide)) hub he
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_73)
      have hr := hB ⟨10, by decide⟩
      rw [show bOffs.getD 10 0 = ((166912 + 16384 * (4 / 8) + 16 * (4 % 8) : Nat) : Int)
        by decide] at hr
      exact bld_one_loc hw (hf := hf) (off := 0) (cc := 4) rfl rfl rfl rfl rfl rfl rfl rfl hr
        hsub4 (bAddr_hval hp hw (by decide)) hub he
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_74)
      have hr := hB ⟨9, by decide⟩
      rw [show bOffs.getD 9 0 = ((166912 + 16384 * (5 / 8) + 16 * (5 % 8) : Nat) : Int)
        by decide] at hr
      exact bld_one_loc hw (hf := hf) (off := 0) (cc := 5) rfl rfl rfl rfl rfl rfl rfl rfl hr
        hsub4 (bAddr_hval hp hw (by decide)) hub he
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_75)
      have hr := hB ⟨8, by decide⟩
      rw [show bOffs.getD 8 0 = ((166912 + 16384 * (6 / 8) + 16 * (6 % 8) : Nat) : Int)
        by decide] at hr
      exact bld_one_loc hw (hf := hf) (off := 0) (cc := 6) rfl rfl rfl rfl rfl rfl rfl rfl hr
        hsub4 (bAddr_hval hp hw (by decide)) hub he
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_76)
      have hr := hB ⟨7, by decide⟩
      rw [show bOffs.getD 7 0 = ((166912 + 16384 * (7 / 8) + 16 * (7 % 8) : Nat) : Int)
        by decide] at hr
      exact bld_one_loc hw (hf := hf) (off := 0) (cc := 7) rfl rfl rfl rfl rfl rfl rfl rfl hr
        hsub4 (bAddr_hval hp hw (by decide)) hub he
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_77)
      exact bld_one_loc hw (hf := hf) (off := 16384 * (8 / 8)) (cc := 8) rfl rfl rfl rfl rfl rfl
        rfl rfl h0 hsub4 (bAddr0_hval hp hw (by decide) (by decide)) hub he
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_78)
      have hr := hB ⟨6, by decide⟩
      rw [show bOffs.getD 6 0 = ((166912 + 16384 * (9 / 8) + 16 * (9 % 8) : Nat) : Int)
        by decide] at hr
      exact bld_one_loc hw (hf := hf) (off := 0) (cc := 9) rfl rfl rfl rfl rfl rfl rfl rfl hr
        hsub4 (bAddr_hval hp hw (by decide)) hub he
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_79)
      have hr := hB ⟨5, by decide⟩
      rw [show bOffs.getD 5 0 = ((166912 + 16384 * (10 / 8) + 16 * (10 % 8) : Nat) : Int)
        by decide] at hr
      exact bld_one_loc hw (hf := hf) (off := 0) (cc := 10) rfl rfl rfl rfl rfl rfl rfl rfl hr
        hsub4 (bAddr_hval hp hw (by decide)) hub he
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_80)
      have hr := hB ⟨4, by decide⟩
      rw [show bOffs.getD 4 0 = ((166912 + 16384 * (11 / 8) + 16 * (11 % 8) : Nat) : Int)
        by decide] at hr
      exact bld_one_loc hw (hf := hf) (off := 0) (cc := 11) rfl rfl rfl rfl rfl rfl rfl rfl hr
        hsub4 (bAddr_hval hp hw (by decide)) hub he
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_81)
      have hr := hB ⟨3, by decide⟩
      rw [show bOffs.getD 3 0 = ((166912 + 16384 * (12 / 8) + 16 * (12 % 8) : Nat) : Int)
        by decide] at hr
      exact bld_one_loc hw (hf := hf) (off := 0) (cc := 12) rfl rfl rfl rfl rfl rfl rfl rfl hr
        hsub4 (bAddr_hval hp hw (by decide)) hub he
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_82)
      have hr := hB ⟨2, by decide⟩
      rw [show bOffs.getD 2 0 = ((166912 + 16384 * (13 / 8) + 16 * (13 % 8) : Nat) : Int)
        by decide] at hr
      exact bld_one_loc hw (hf := hf) (off := 0) (cc := 13) rfl rfl rfl rfl rfl rfl rfl rfl hr
        hsub4 (bAddr_hval hp hw (by decide)) hub he
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_83)
      have hr := hB ⟨1, by decide⟩
      rw [show bOffs.getD 1 0 = ((166912 + 16384 * (14 / 8) + 16 * (14 % 8) : Nat) : Int)
        by decide] at hr
      exact bld_one_loc hw (hf := hf) (off := 0) (cc := 14) rfl rfl rfl rfl rfl rfl rfl rfl hr
        hsub4 (bAddr_hval hp hw (by decide)) hub he
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_84)
      have hr := hB ⟨0, by decide⟩
      rw [show bOffs.getD 0 0 = ((166912 + 16384 * (15 / 8) + 16 * (15 % 8) : Nat) : Int)
        by decide] at hr
      exact bld_one_loc hw (hf := hf) (off := 0) (cc := 15) rfl rfl rfl rfl rfl rfl rfl rfl hr
        hsub4 (bAddr_hval hp hw (by decide)) hub he

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft.BldL

/-! # The round invariant of the scores and the Bias halves -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft.WL
open PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Softmax

noncomputable section
set_option linter.unusedSimpArgs false

variable {p : Params} {L : Launch} {g : Nat}

/-- The Bias chunks recorded by a round kind's later sites. -/
@[expose] def rB : Rd → Nat
  | .plain => 0
  | _ => 16

/-- The Bias chunks of the round recorded at a site. -/
@[expose] def bD : Site → Nat
  | .bld _ c => c.val
  | .fence _ | .bsync _ | .barr _ => 16
  | .stat pl => if pl then 0 else 16
  | .narr r | .pst r _ | .pwst r _ | .parr r | .pws r | .pel r | .parr2 r | .pwend r => rB r
  | _ => 0

/-- A round site is entered from outside the rounds only at a round's wait. -/
theorem rk_entry {d d' : Control.D} {e : Event}
    (hn : Control.succ p L g d e = some (some d')) (h : (rk d.site).isSome = false)
    (h' : (rk d'.site).isSome) : ∃ r, d'.site = .ws r := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [rk, Option.isSome_some, Option.isSome_none] at h <;>
    simp only [Control.succ, Control.afterTotal, Control.scanExit, Control.loopHead,
      Control.D.ite, Control.passStart, Control.scAt, Control.word32, Control.afterTiles,
      afterLoads, pstNext, Control.afterRound, Control.afterFirst, Control.afterBias,
      Control.afterPlain, Control.plainEntry] at hn <;>
    (repeat' split at hn) <;> (try simp only [Option.some.injEq, reduceCtorEq,
      Option.map_some, Option.map_none] at hn) <;> (try subst hn) <;>
    simp_all [rk]

/-- A closing poll that leaves its site enters a round's wait (or leaves the rounds). -/
theorem pw_exit {d d' : Control.D} {e : Event} {r : Rd}
    (hn : Control.succ p L g d e = some (some d')) (hs : d.site = .pwend r)
    (hne : d'.site ≠ .pwend r) (h' : (rk d'.site).isSome) : ∃ r', d'.site = .ws r' := by
  rcases d with ⟨site, v, k, acc⟩
  simp only at hs
  subst hs
  simp only [Control.succ, Control.D.ite] at hn
  (repeat' split at hn) <;> (try simp only [Option.some.injEq, reduceCtorEq,
      Option.map_some, Option.map_none] at hn) <;> (try subst hn) <;> try simp_all
  rcases afterRound_site (p := p) (L := L) (g := g) ⟨.pwend r, v, k, acc⟩ r with
    ⟨r', h⟩ | h <;> rw [h] at h' ⊢
  · exact ⟨r', rfl⟩
  · simp [rk] at h'

/-- After a score load no Bias chunk is recorded and no Bias read is pending. -/
theorem sld_bD {d d' : Control.D} {e : Event} {r : Rd} {c : Fin 4}
    (hn : Control.succ p L g d e = some (some d')) (hs : d.site = .sld r c) :
    bD d'.site = 0 ∧ ∀ b cc, d'.site ≠ .bld b cc := by
  rcases d with ⟨site, v, k, acc⟩
  simp only at hs; subst hs
  simp only [Control.succ] at hn
  (repeat' split at hn) <;> (try simp only [Option.some.injEq, reduceCtorEq,
      Option.map_some, Option.map_none] at hn) <;> (try subst hn) <;>
    (try rcases r with _ | _ | _) <;> simp_all [bD, afterLoads]

/-- **A step other than a load or a Bias read** keeps the recorded Bias chunks (or starts a
round), and enters a Bias read with no word read. -/
theorem gen_succ {d d' : Control.D} {e : Event}
    (hn : Control.succ p L g d e = some (some d')) (hr : (rk d.site).isSome)
    (hsl : ∀ r c, d.site ≠ .sld r c) (hbl : ∀ b c, d.site ≠ .bld b c)
    (hr' : (rk d'.site).isSome) :
    (bD d'.site ≤ bD d.site ∨ ∃ r, d'.site = .ws r) ∧
      ∀ b c, d'.site = .bld b c → d'.acc = [] := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [rk, Option.isSome_none, Bool.false_eq_true] at hr <;>
    simp only [ne_eq, Site.sld.injEq, Site.bld.injEq, not_and, forall_eq', not_true_eq_false,
      not_false_eq_true, imp_false] at hsl hbl <;>
    simp only [Control.succ, Control.D.ite, afterLoads, pstNext, Control.afterRound,
      Control.afterFirst, Control.afterBias, Control.afterPlain, Control.plainEntry] at hn <;>
    (repeat' split at hn) <;> (try simp only [Option.some.injEq, reduceCtorEq,
      Option.map_some, Option.map_none] at hn) <;> (try subst hn) <;>
    simp_all [bD, rk, pstNext, rB]

theorem masked_bv (o : Option ℝ) : maskedReal (biasValue o) = o := by
  cases o <;> rfl

/-- **The halves of a rebuilt Bias word.** -/
theorem halves_of {o1 o2 : Option ℝ} {x : Value}
    (h : rebuild 3 (((biasValue o1).toBytes ++ (biasValue o2).toBytes).map some) = .ok x) :
    maskedReal (splitValue 32 x).1 = o1 ∧ maskedReal (splitValue 32 x).2 = o2 := by
  rcases o1 with _ | y
  · have h2 : List.range 2 = [0, 1] := rfl
    simp only [biasValue, Value.toBytes, Value.bytes, FloatFmt.bytes, h2, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append] at h
    unfold rebuild at h
    simp only [Value.byteAt] at h
    rcases o2 with _ | z
    · unfold rebuild.halves at h
      simp [rebuildBits, littleEndianBits, intByte, Value.bytes, FloatFmt.bytes, Value.toBytes,
        Value.byteAt, h2, pure, Except.pure, bind, Except.bind] at h
      split at h
      · obtain rfl := (Except.ok.inj h).symm
        rename_i hh
        simp only [Option.bind_eq_some_iff] at hh
        obtain ⟨_, -, hh⟩ := hh
        obtain rfl := (Option.some.inj hh).symm
        exact ⟨rfl, rfl⟩
      · cases h
    · unfold rebuild.halves at h
      simp [Value.bytes, FloatFmt.bytes, intByte, Value.toBytes, Value.byteAt, h2] at h
      unfold rebuild at h
      simp [Value.bytes, FloatFmt.bytes, Value.toBytes, Value.byteAt, h2, pure,
        Except.pure, bind, Except.bind] at h
      subst h
      exact ⟨rfl, rfl⟩
  · rw [rb_pairB] at h
    obtain rfl := (Except.ok.inj h).symm
    exact ⟨rfl, masked_bv o2⟩

/-- The halves of an appended word list. -/
theorem halfOf_snoc {acc : List Value} {x : Value} {i : Nat} (hi : i < 2 * acc.length) :
    halfOf (acc ++ [x]) i = halfOf acc i := by
  unfold halfOf
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by omega)]

theorem halfOf_last {acc : List Value} {x : Value} {i : Nat} (hi : i / 2 = acc.length) :
    halfOf (acc ++ [x]) i =
      if i % 2 = 0 then maskedReal (splitValue 32 x).1 else maskedReal (splitValue 32 x).2 := by
  unfold halfOf
  rw [List.getD_eq_getElem?_getD, hi, List.getElem?_append_right le_rfl]
  simp

/-- **A Bias-read data step.** -/
theorem bld_succ {b : Bool} {c : Fin 16} {v : V} {kk : Fin 4} {acc : List Value} {e : Event}
    {dd' : D} {a : Acc} {bs : List (Option Byte)}
    (hn : Data.succ p L g ⟨.bld b c, v, kk, acc⟩ e = some (some dd')) (he : e.kind = .rd a bs) :
    ∃ x, rebuild 3 bs = .ok x ∧ dd' = (if kk.val < 3 then ⟨.bld b c, v, kk + 1, acc ++ [x]⟩
        else D.mk' (if c.val = 15 then .fence b else .bld b (c + 1))
          (recordBias v c (acc ++ [x]))) := by
  obtain ⟨pc, kd⟩ := e
  simp only at he; subst he
  unfold Data.succ at hn
  simp only [Data.dataTag] at hn
  repeat' split at hn
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals simp_all

theorem flAll_get {vals : List Value} {xs : Nat → ℝ} (h : flAll vals = some xs) {i : Nat}
    {y : ℝ} (hv : vals[i]? = some (.float .f32 y)) : xs i = y := by
  unfold flAll at h
  split at h
  · obtain rfl := (Option.some.inj h).symm
    simp [List.getD_eq_getElem?_getD, hv, fl32]
  · cases h

/-! ## The invariant -/

/-- The Bias half of round `u`'s element `n` for query row `row` of tile `t`. -/
@[expose] def bO (p : Params) (t : Iface.Tile) (row u n : Nat) : Option ℝ :=
  Iface.biasRd p t.batch t.head row (t.key u n)

/-- Bias word `w` of round `u` is pinned: a later round, or a key the row attends. -/
@[expose] def bG (p : Params) (t : Iface.Tile) (row u w : Nat) : Prop :=
  u ≠ 0 ∨ t.key u (2 * w) < p.keyCount t.batch row

/-- The lane's score loads return the scores `S`. -/
@[expose] def LdS (L : Launch) (X : Execution) (g : Nat) (S : Nat → Nat → ℝ) : Prop :=
  ∀ i a j u vals, X.TLd (g, i) a vals .s32x32b → j < vals.length →
    Iface.polls L X g i (.sFull ⟨Iface.softStage L g % 2, Nat.mod_lt _ (by decide)⟩) = u + 1 →
    vals[j]? = some (.float .f32
      (S u ((tcDataCell32 L g a j).column - 128 * Iface.softStage L g)))

/-- The lane's pinned Bias reads return the row's Bias words. -/
@[expose] def BiasR (p : Params) (L : Launch) (X : Execution) (g : Nat) (t : Iface.Tile) :
    Prop :=
  ∀ i pc a bs u w, Iface.At X g i ⟨pc, .rd a bs⟩ →
    a.loc = Iface.biasLoc L (Iface.cta L g) (Iface.softStage L g) (Iface.row L g) w →
    Iface.polls L X g i (.sFull ⟨Iface.softStage L g % 2, Nat.mod_lt _ (by decide)⟩) = u + 1 →
    bG p t (t.rowOf (Iface.softStage L g) (Iface.row L g)) u w →
    bs = ((biasValue (bO p t (t.rowOf (Iface.softStage L g) (Iface.row L g)) u (2 * w))).toBytes ++
      (biasValue (bO p t (t.rowOf (Iface.softStage L g) (Iface.row L g)) u
        (2 * w + 1))).toBytes).map some

/-- **The round invariant**: in round `u`, the loaded score chunks are `S u`, the recorded Bias
chunks and the words read of the current chunk hold the row's pinned Bias halves. -/
@[expose] def RInv (p : Params) (L : Launch) (X : Execution) (g : Nat) (S : Nat → Nat → ℝ)
    (t : Iface.Tile) (dd : D) (k : Nat) : Prop :=
  ∀ u, (ctOf L X g k).C = u + 1 →
    (∀ c : Fin 4, c.val < RdC.sA dd.site → ∀ i < 32, dd.v.sv c i = S u (32 * c.val + i)) ∧
    (∀ c : Fin 16, c.val < bD dd.site → ∀ i < 8,
      bG p t (t.rowOf (Iface.softStage L g) (Iface.row L g)) u (4 * c.val + i / 2) →
      dd.v.bk c i = (bO p t (t.rowOf (Iface.softStage L g) (Iface.row L g)) u
        (8 * c.val + i)).isSome ∧
      dd.v.br c i = (bO p t (t.rowOf (Iface.softStage L g) (Iface.row L g)) u
        (8 * c.val + i)).getD 0) ∧
    (∀ b (c : Fin 16), dd.site = .bld b c → ∀ i < 2 * dd.acc.length,
      bG p t (t.rowOf (Iface.softStage L g) (Iface.row L g)) u (4 * c.val + i / 2) →
      halfOf dd.acc i = bO p t (t.rowOf (Iface.softStage L g) (Iface.row L g)) u (8 * c.val + i))

variable {m : Mem0} {X : Execution}

theorem rinv_ws {S : Nat → Nat → ℝ} {t : Iface.Tile} {dd : D} {k : Nat} {r : Rd}
    (h : dd.site = .ws r) : RInv p L X g S t dd k := by
  intro u _
  rw [h]
  exact ⟨fun c hc => absurd hc (by simp [RdC.sA]), fun c hc => absurd hc (by simp [bD]),
    fun b c h => by simp at h⟩

/-- **The round invariant holds along a softmax lane.** -/
theorem rinv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hl : SoftLoads L X) (hbw : BiasWords p L X) (hg : g < L.threads) (hw : Iface.IsSoft L g)
    {S : Nat → Nat → ℝ} (hld : LdS L X g S) {t : Iface.Tile} (hb : BiasR p L X g t) :
    ∀ k d, k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)) →
      NoUb X g k → (rk d.site).isSome → ∀ dd,
        Frame.stateAt (Thread.code p L) X g k = some (some (.inr ⟨.softmax, dd⟩)) →
        RInv p L X g S t dd k := by
  have hwl : Iface.warp L g < 8 := hw
  refine Thread.lift (R := Thread.roleCtl p L) (i := .softmax)
    (fun d k => NoUb X g k → (rk d.site).isSome → ∀ dd,
      Frame.stateAt (Thread.code p L) X g k = some (some (.inr ⟨.softmax, dd⟩)) →
      RInv p L X g S t dd k) ?_ ?_
  · intro k s e hσ he h1 _ hr
    change (rk Site.setmax).isSome = true at hr
    simp [rk] at hr
  intro k d e d' hσ hP he hn hno hr' dd' hdd'
  change Control.succ p L g d e = some (some d') at hn
  have hkl : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hnok : NoUb X g k := fun j hj => hno j (by omega)
  have hub : ∀ f, e.kind ≠ .ub f := hno k (by omega) e he
  have hσ' := RdC.ctl_next he hσ hn
  obtain ⟨dd, hdd, hde⟩ := data_state hp hX hl hbw hg hw hσ
  obtain ⟨dd'', hdd'', hde'⟩ := data_state hp hX hl hbw hg hw hσ'
  obtain rfl := RdC.code_uniq hdd'' hdd'
  have hds := RdC.data_succ he hdd hdd'
  have hsd : dd.site = d.site := by rw [← hde]; rfl
  have hsd' : dd''.site = d'.site := by rw [← hde']; rfl
  by_cases hrk : (rk d.site).isSome
  swap
  · obtain ⟨r, hr⟩ := rk_entry hn (by simpa using hrk) hr'
    exact rinv_ws (hsd'.trans hr)
  have hL := led hp hX hg hwl hkl.le hσ hnok
  have hL' := led hp hX hg hwl (by omega) hσ' hno
  have hev := (ev_at hp hX hg he hub hσ).1
  have IH := hP hnok hrk dd hdd
  rcases RdC.c_step he hev hn hL hL' (.inl hrk) with ⟨hC, -⟩ | ⟨-, r, hr, hne⟩
  swap
  · obtain ⟨r', h'⟩ := pw_exit hn hr hne hr'
    exact rinv_ws (hsd'.trans h')
  obtain ⟨u0, hC0, hS0, -, -⟩ := RdC.led_round hL hrk
  have hpoll : Iface.polls L X g k
      (.sFull ⟨Iface.softStage L g % 2, Nat.mod_lt _ (by decide)⟩) = u0 + RdC.sS d.site := by
    rw [← ct_S hwl]; exact hS0
  by_cases hsl : ∃ r c, d.site = .sld r c
  · obtain ⟨r, c, hs⟩ := hsl
    have hx := evX_at hp hX hg hwl he hub hσ
    simp only [EvX, hs] at hx
    obtain ⟨a, vals, hk, hlen, ha⟩ := hx
    obtain ⟨r1, c1, hs1, xs, hxs, dd1, dd1', hdd1, -, hdd1', hv⟩ :=
      ld_sv hp hX hl hbw hg hw he hk hσ
    obtain rfl := RdC.code_uniq hdd1 hdd
    obtain rfl := RdC.code_uniq hdd1' hdd'
    rw [hs] at hs1
    obtain ⟨rfl, rfl⟩ := Site.sld.inj hs1
    obtain ⟨hsA, -⟩ := RdC.sld_succ hn hs
    obtain ⟨hbD, hnb⟩ := sld_bD hn hs
    rw [hs] at hpoll
    intro u hu
    obtain ⟨hA, -, -⟩ := IH u (by rw [← hC]; exact hu)
    have hu0 : u0 = u := by omega
    subst hu0
    refine ⟨fun c' hc' i hi => ?_, fun c' hc' => ?_, fun b c' h => ?_⟩
    · rw [hsd', hsA] at hc'
      rw [hv]
      by_cases hcc : c' = c
      · subst hcc
        simp only [Function.update_self]
        have hy := hld k a i u0 vals ⟨e.pc, by rw [he, ← hk]⟩ (by omega) hpoll
        rw [flAll_get hxs hy]
        congr 1
        simp only [tcDataCell32, sCol] at ha ⊢
        unfold Iface.softStage
        omega
      · show Function.update dd1.v.sv c xs c' i = _
        rw [Function.update_of_ne hcc]
        refine hA c' ?_ i hi
        rw [hsd, hs]
        simp only [RdC.sA]
        have : c'.val ≠ c.val := fun h => hcc (Fin.ext h)
        omega
    · rw [hsd', hbD] at hc'; omega
    · rw [hsd'] at h; exact absurd h (hnb b c')
  by_cases hbl : ∃ b c, d.site = .bld b c
  · obtain ⟨b, c, hs⟩ := hbl
    have hx := evX_at hp hX hg hwl he hub hσ
    simp only [EvX, hs] at hx
    obtain ⟨a, bs, hk, -, -⟩ := hx
    obtain ⟨t0, ins, o, hat, hinv, hc, hf⟩ := Thread.fires hp hX he hub hσ
    have hloc := BldL.bld_loc hp hwl hat hs hc hf hk
    have hacc : d.acc.length = d.k.val := by
      have := hinv.1
      simp only [Control.Inv, hs] at this
      exact this
    rw [hs] at hpoll
    obtain ⟨site, v, kk, acc⟩ := dd
    simp only at hsd
    rw [hs] at hsd
    subst hsd
    subst hde
    obtain ⟨x, hrb, rfl⟩ := bld_succ hds hk
    intro u hu
    obtain ⟨hA, hB, hCc⟩ := IH u (by rw [← hC]; exact hu)
    have hu0 : u0 = u := by omega
    subst hu0
    have hnew : ∀ i < 2 * (acc.length + 1),
        bG p t (t.rowOf (Iface.softStage L g) (Iface.row L g)) u0 (4 * c.val + i / 2) →
        halfOf (acc ++ [x]) i =
          bO p t (t.rowOf (Iface.softStage L g) (Iface.row L g)) u0 (8 * c.val + i) := by
      intro i hi hgi
      by_cases hlt : i < 2 * acc.length
      · rw [halfOf_snoc hlt]
        exact hCc b c rfl i hlt hgi
      · have hi2 : i / 2 = acc.length := by omega
        rw [halfOf_last hi2]
        have hacc' : acc.length = kk.val := hacc
        rw [hi2, hacc'] at hgi
        have hbs := hb k e.pc a bs u0 (4 * c.val + kk.val)
          (by show X.get (g, k) = _; rw [he, ← hk]) hloc hpoll hgi
        rw [hbs] at hrb
        obtain ⟨h1, h2⟩ := halves_of hrb
        split_ifs with hm
        · rw [h1, show 8 * c.val + i = 2 * (4 * c.val + kk.val) by omega]
        · rw [h2, show 8 * c.val + i = 2 * (4 * c.val + kk.val) + 1 by omega]
    by_cases hk3 : kk.val < 3
    · simp only [hk3, ↓reduceIte]
      refine ⟨fun c' hc' i hi => hA c' hc' i hi, fun c' hc' i hi hgi => hB c' hc' i hi hgi,
        fun b' c' h i hi hgi => ?_⟩
      obtain ⟨rfl, rfl⟩ := Site.bld.inj h
      simp only [List.length_append, List.length_singleton] at hi
      exact hnew i (by omega) hgi
    simp only [hk3, ↓reduceIte]
    have hk3' : kk.val = 3 := by omega
    have hl3 : acc.length = 3 := by rw [← hk3']; exact hacc
    have hrec : ∀ c' : Fin 16, c'.val < c.val + 1 → ∀ i < 8,
        bG p t (t.rowOf (Iface.softStage L g) (Iface.row L g)) u0 (4 * c'.val + i / 2) →
        (recordBias v c (acc ++ [x])).bk c' i = (bO p t (t.rowOf (Iface.softStage L g)
          (Iface.row L g)) u0 (8 * c'.val + i)).isSome ∧
        (recordBias v c (acc ++ [x])).br c' i = (bO p t (t.rowOf (Iface.softStage L g)
          (Iface.row L g)) u0 (8 * c'.val + i)).getD 0 := by
      intro c' hc1 i hi hgi
      simp only [recordBias]
      by_cases hcc : c' = c
      · subst hcc
        simp only [Function.update_self]
        rw [hnew i (by omega) hgi]
        exact ⟨rfl, rfl⟩
      · rw [Function.update_of_ne hcc, Function.update_of_ne hcc]
        have : c'.val ≠ c.val := fun h => hcc (Fin.ext h)
        exact hB c' (by simp only [bD]; omega) i hi hgi
    by_cases h15 : c.val = 15
    · simp only [h15, ↓reduceIte]
      refine ⟨fun c' hc' i hi => hA c' (by simp only [RdC.sA]; omega) i hi,
        fun c' hc' i hi hgi => hrec c' (by simp only [bD] at hc'; omega) i hi hgi,
        fun b' c' h => by cases h⟩
    · simp only [h15, ↓reduceIte]
      have hc1 : (c + 1).val = c.val + 1 :=
        Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_last]; omega)
      refine ⟨fun c' hc' i hi => hA c' (by simp only [RdC.sA]; omega) i hi,
        fun c' hc' i hi hgi => hrec c' (by simp only [bD] at hc'; rw [hc1] at hc'; omega) i hi
          hgi, fun b' c' h i hi => by simp at hi⟩
  · push Not at hsl hbl
    obtain ⟨hbd, hent⟩ := gen_succ hn hrk hsl hbl hr'
    have hsa := RdC.sA_succ hn hrk hsl hr'
    obtain ⟨-, hsv, hbk⟩ := succ_data hds
    rcases hsa with hsa | ⟨r, hr⟩
    swap
    · exact rinv_ws (hsd'.trans hr)
    rcases hbd with hbd | ⟨r, hr⟩
    swap
    · exact rinv_ws (hsd'.trans hr)
    have hsv' : dd''.v.sv = dd.v.sv := by
      rcases hsv with h | ⟨r, c, h⟩
      · exact h
      · exact absurd (hsd.symm.trans h) (hsl r c)
    have hbk' : dd''.v.bk = dd.v.bk ∧ dd''.v.br = dd.v.br := by
      rcases hbk with h | ⟨b, c, h⟩
      · exact h
      · exact absurd (hsd.symm.trans h) (hbl b c)
    intro u hu
    obtain ⟨hA, hB, -⟩ := IH u (by rw [← hC]; exact hu)
    refine ⟨fun c hc i hi => ?_, fun c hc i hi hgi => ?_, fun b c h => ?_⟩
    · rw [hsv']
      exact hA c (by rw [hsd]; rw [hsd'] at hc; omega) i hi
    · rw [hbk'.1, hbk'.2]
      exact hB c (by rw [hsd]; rw [hsd'] at hc; omega) i hi hgi
    · rw [hsd'] at h
      have h0 := hent b c h
      have h1 : dd''.acc = d'.acc := by rw [← hde']; rfl
      rw [h1, h0]
      intro i hi
      simp at hi

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft.WL

/-! # The weights of the finished lanes' rounds -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Values
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.Iface PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
open PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft.WL

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

theorem biasAt_rd (p : Params) (b hd row key : Nat) :
    biasAt p b hd row key = (biasRd p b hd row key).getD 0 := by
  simp only [biasAt, biasRd]
  split_ifs <;> rfl

/-- The weight of a pinned Bias half plus a score. -/
theorem wt_half (o : Option ℝ) (s : ℝ) {ι : ℝ} (hι : 0 < ι) (σ : ℝ) :
    Math.weight σ (SoftOps.ev o.isSome (o.getD 0) * (ι : EReal) + (s : EReal)) =
      match o with
      | some y => (2 : ℝ) ^ (σ * (s + ι * y))
      | none => 0 := by
  rcases o with _ | y
  · simp only [Option.isSome_none, SoftOps.ev, Bool.false_eq_true, ↓reduceIte]
    rw [EReal.bot_mul_coe_of_pos hι, EReal.bot_add]
    simp [Math.weight]
  · simp only [Option.isSome_some, SoftOps.ev, ↓reduceIte, Option.getD_some]
    rw [← EReal.coe_mul, ← EReal.coe_add]
    simp only [Math.weight, EReal.coe_ne_bot, ↓reduceIte, EReal.toReal_coe]
    congr 1
    ring

/-- A pinned Bias half is present iff the row attends the key. -/
theorem bO_some (hp : Pre p L m) {g : Nat} {t : Tile}
    (hT : Thread.tileMap p L (cta L g) = some t) (hw : warp L g < 8)
    (hval : t.Valid p (softStage L g) (row L g)) {u : Nat} (hn : u < t.n) {k : Nat}
    (hk : k < 128)
    (hg : u ≠ 0 ∨ t.key u k < p.keyCount t.batch (t.rowOf (softStage L g) (row L g))) :
    (bO p t (t.rowOf (softStage L g) (row L g)) u k).isSome =
      decide (t.key u k < p.keyCount t.batch (t.rowOf (softStage L g) (row L g))) := by
  obtain ⟨h1, h2⟩ := key_cover hp hT hw hval hn hk
  have hok := ((Thread.tileCover hp).ok _ _ hT).2
  simp only [bO, biasRd]
  split_ifs with hc
  · exact hp.biasMask _ hok.batch _ hval _ hok.head _ hc.1 hc.2
  · have hneg : p.biasColumn t.batch (t.rowOf (softStage L g) (row L g)) (t.key u k) < 0 := by
      have := h1 hg
      omega
    simp [h2 hneg]

/-- A score pair element is its column. -/
theorem svv_col (v : Softmax.V) (n : Nat) :
    Softmax.Data.svv v (n / 2) (n % 2) = v.sv ⟨n / 32 % 4, Nat.mod_lt _ (by decide)⟩ (n % 32) := by
  simp only [Softmax.Data.svv]
  rw [show 2 * (n / 2 % 16) + n % 2 = n % 32 by omega]
  congr 2
  omega

/-- **The weights of a finished valid row's rounds are the tile's.** -/
theorem laneW_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {S : TraceSched.CollSched L} (hS : SchedW p L X S)
    (hl : SoftLoads L X) (hbw : BiasWords p L X) : LaneW p L X := by
  intro h hh hw Sc hld t hT hval hmax hbias u hu k hk
  have cl := softLaneOf hp hX htr hS hh hw hT
  have hwl : warp L h < 8 := hw
  obtain ⟨k1, pc, a, bs, he, hloc⟩ := hmax
  obtain ⟨d1, hσ1, hs1, -⟩ := stat_word1 cl he rfl hloc
  have hk1 : k1 ≤ (X.tr h).length := (List.getElem?_eq_some_iff.mp he).1.le
  have hno1 := noUb_of hX he
  obtain ⟨V, r, hR⟩ := RdC.rounds_of cl hl hbw hk1 hσ1 (by rw [hs1]; trivial) hno1
  obtain ⟨hsv, hrd⟩ := setV_eq cl hl hbw hR hk1 hno1 hu
  obtain ⟨j, dd, -, hj, hC, -, hdd, hs, hv, -⟩ := hR.at_end u hu
  rw [hsv, hrd, ← hv]
  have hσj := Thread.ctl_of_code_inr hdd
  have hnoj : NoUb X h j := fun j' h' => hno1 j' (by omega)
  obtain ⟨hA, hB, -⟩ := rinv hp hX hl hbw hh hw hld hbias j _ (by omega) hσj hnoj
    (by show (rk dd.site).isSome = true; rw [hs]; rfl) dd hdd u hC
  have hι := (invScale_pair hp).2
  have hsc : ∀ n < 128, Softmax.Data.svv dd.v (n / 2) (n % 2) = Sc u n := by
    intro n hn
    rw [svv_col, hA ⟨n / 32 % 4, Nat.mod_lt _ (by decide)⟩ (by rw [hs]; simp only [RdC.sA]; omega)
      (n % 32) (Nat.mod_lt _ (by decide))]
    congr 1
    simp only
    omega
  have hbv : r u ≠ .plain → ∀ n < 128,
      bG p t (t.rowOf (softStage L h) (row L h)) u (4 * (n / 8) + n % 8 / 2) →
      Softmax.Data.bev dd.v (n / 8) (n % 8) =
        SoftOps.ev (bO p t (t.rowOf (softStage L h) (row L h)) u n).isSome
          ((bO p t (t.rowOf (softStage L h) (row L h)) u n).getD 0) := by
    intro hpl n hn hg
    have hc : n / 8 % 16 < WL.bD dd.site := by
      rw [hs]
      simp only [WL.bD]
      rcases hr : r u <;> simp_all [WL.rB] <;> omega
    obtain ⟨h1, h2⟩ := hB ⟨n / 8 % 16, Nat.mod_lt _ (by decide)⟩ hc (n % 8) (Nat.mod_lt _
      (by decide)) (by
        show bG _ _ _ _ (4 * (n / 8 % 16) + n % 8 / 2)
        rw [show n / 8 % 16 = n / 8 by omega]; exact hg)
    rw [show 8 * (n / 8 % 16) + n % 8 = n by omega] at h1 h2
    simp only [Softmax.Data.bev]
    rw [h1, h2]
  have hba : biasAt p t.batch t.head (t.rowOf (softStage L h) (row L h)) (t.key u k) =
      (bO p t (t.rowOf (softStage L h) (row L h)) u k).getD 0 := biasAt_rd _ _ _ _ _
  rcases hr : r u
  · -- the first round
    have hu0 : u = 0 := (hR.first u hu).mp hr
    subst hu0
    have hpw := post_words cl.hp cl.hX cl.hI cl.hU cl.hS cl.hrb cl.hg cl.hw
      (show j < (X.tr h).length by omega) hσj (by show TraceSoft.Post dd.site; rw [hs]; trivial) hT
    simp only [Softmax.Data.stepX]
    rw [Softmax.Data.xF_mre p L h dd.v _ hk, first_mask hp hT hwl hpw hval hk]
    unfold weightOf
    by_cases hkc : t.key 0 k < p.keyCount t.batch (t.rowOf (softStage L h) (row L h))
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hkc), ite_eq_left_of_eq_true _ _ (eq_true hkc)]
      unfold Softmax.Data.feF Softmax.Data.bel
      rw [hbv (by rw [hr]; decide) k hk (.inr (by simp only [Tile.key] at hkc ⊢; omega)),
        hsc k hk, wt_half _ _ hι, hba]
      have hsome := bO_some hp hT hwl hval hu hk (.inr hkc)
      rw [decide_eq_true hkc] at hsome
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
      rw [hy]
      rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hkc), ite_eq_right_of_eq_false _ _ (eq_false hkc)]
      simp [Math.weight]
  · -- a Bias round
    have hu1 := ((hR.bias u hu).mp hr).1
    simp only [Softmax.Data.stepX]
    unfold Softmax.Data.xB Softmax.Data.bel
    rw [show k / 2 / 4 = k / 8 by omega, show 2 * (k / 2 % 4) + k % 2 = k % 8 by omega,
      hbv (by rw [hr]; decide) k hk (.inl (by omega)), hsc k hk, wt_half _ _ hι]
    have hsome := bO_some hp hT hwl hval hu hk (.inl (by omega))
    unfold weightOf
    rw [hba]
    rcases ho : bO p t (t.rowOf (softStage L h) (row L h)) u k with _ | y
    · rw [ho] at hsome
      have : ¬ t.key u k < p.keyCount t.batch (t.rowOf (softStage L h) (row L h)) := by
        simpa using hsome.symm
      rw [ite_eq_right_of_eq_false _ _ (eq_false this)]
    · rw [ho] at hsome
      have : t.key u k < p.keyCount t.batch (t.rowOf (softStage L h) (row L h)) := by
        simpa using hsome.symm
      rw [ite_eq_left_of_eq_true _ _ (eq_true this)]
      rfl
  · -- a plain round
    have hpl := (hR.plain u hu).mp hr
    obtain ⟨hkc, hcol⟩ := plain_geom hp hT hwl hval hpl hu hk
    simp only [Softmax.Data.stepX, Softmax.Data.pcol]
    have h1 := hsc k hk
    rw [svv_col] at h1
    rw [h1]
    unfold weightOf
    rw [ite_eq_left_of_eq_true _ _ (eq_true hkc)]
    have hb0 : biasAt p t.batch t.head (t.rowOf (softStage L h) (row L h)) (t.key u k) = 0 := by
      simp only [biasAt]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    rw [hb0]
    simp [Math.weight]

/-- **The softmax lanes' rows are their tiles' online softmax**, given the last round's first
Bias half (`LastBk`). -/
theorem softOpenR_full (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {S : TraceSched.CollSched L} (hS : SchedW p L X S)
    (hl : SoftLoads L X) (hbw : BiasWords p L X) (hlb : LastBk p L X) :
    ∃ D, SoftOpenR p L X (Thread.tileMap p L) D ∧
      ∀ h, IsSoft L h → 0 ≤ (D h).rs :=
  softOpenR_of hp hX htr hS hl hbw hlb (laneW_of hp hX htr hS hl hbw)
    (laneF_of hp hX htr hS hl hbw) (laneEnd_of hp hX htr hS hl hbw hlb)
    (laneP_of hp hX htr hS hl hbw)

end
end PTX.Kernels.TmlFa4Fwd.Proof.Values

/-! # The softmax lanes' open values from the guarded Bias reads -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Values
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.Iface PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A softmax lane is the softmax lane of its CTA, stage and row. -/
theorem softLane_self (hp : Pre p L m) (h : Nat) :
    softLane L (cta L h) (softStage L h) (row L h) = h := by
  have hb := hp.block
  have hd := Nat.div_add_mod h L.block
  simp only [softStage, row, cta, softLane, warp]
  rw [hb] at hd ⊢
  omega

/-- **The last round's first Bias half**, from the guarded Bias reads of every valid row. -/
theorem lastBk_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {S : TraceSched.CollSched L} (hS : SchedW p L X S)
    (hbr : ∀ c t st ρ, Thread.tileMap p L c = some t → st < 2 → ρ < 128 → t.Valid p st ρ →
      BiasReadsG p L X t (softLane L c st ρ)) : LastBk p L X :=
  lastBk_body hp hX htr hS fun g _ hw t hT hval => by
    have h := hbr _ t _ _ hT (by unfold softStage; unfold IsSoft at hw; omega)
      (by unfold row; omega) hval
    rw [softLane_self hp g] at h
    exact h

/-- **The softmax lanes' open values** (`SoftOpenR`), from their score loads, Bias words and
guarded Bias reads. -/
theorem softOpenR_reads (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {S : TraceSched.CollSched L} (hS : SchedW p L X S)
    (hl : SoftLoads L X) (hbw : BiasWords p L X)
    (hbr : ∀ c t st ρ, Thread.tileMap p L c = some t → st < 2 → ρ < 128 → t.Valid p st ρ →
      BiasReadsG p L X t (softLane L c st ρ)) :
    ∃ D, SoftOpenR p L X (Thread.tileMap p L) D ∧
      ∀ h, IsSoft L h → 0 ≤ (D h).rs :=
  softOpenR_full hp hX htr hS hl hbw (lastBk_of hp hX htr hS hbr)

end
end PTX.Kernels.TmlFa4Fwd.Proof.Values

namespace PTX.Kernels.TmlFa4Fwd.Proof.Values
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.Iface PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The softmax lanes' open values** (`SoftOpen`), from their score loads, Bias words and
guarded Bias reads (`SoftOpenR` is `SoftOpen`, the restated `Iface.SoftLink`). -/
theorem softOpen_reads (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {S : TraceSched.CollSched L} (hS : SchedW p L X S)
    (hl : SoftLoads L X) (hbw : BiasWords p L X)
    (hbr : ∀ c t st ρ, Thread.tileMap p L c = some t → st < 2 → ρ < 128 → t.Valid p st ρ →
      BiasReadsG p L X t (softLane L c st ρ)) :
    ∃ D, SoftOpen p L X (Thread.tileMap p L) D ∧ ∀ h, IsSoft L h → 0 ≤ (D h).rs :=
  let ⟨D, h, hrs⟩ := softOpenR_reads hp hX htr hS hl hbw hbr
  ⟨D, ⟨h.link, h.factor, h.rowMax⟩, hrs⟩

end PTX.Kernels.TmlFa4Fwd.Proof.Values

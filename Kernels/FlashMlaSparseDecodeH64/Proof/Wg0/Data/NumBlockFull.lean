-- SPDX-License-Identifier: Apache-2.0
module

import Lemmas.V5.Step.OutRun
import Lemmas.V5.Core.Values

public import Lemmas.V5.Core.Tmpl
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.ControlPath

public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.Kinds
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.ProbabilityWindow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Loop.StepAt
import Lemmas.V5.Core.Exec
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.OutputChunk
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.LocalRules
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
public import Tactics.KernelRfl
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard0
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard1
import Kernels.FlashMlaSparseDecodeH64.Proof.Ref.Wg0V5

section

-- domain: valid-rows
public section

/-! # The value of one block, and the conditions of its runs

From the words of a valid block (`W0Ok`) and the statistics it starts from (`m`, `l`, `mx`, read
as numbers), the facts at the probability stores (`f_ost`) hold the new maximum (`w0Max`), the new
running sum (`w0Next`) and the sixteen bf16 probabilities; the conditions of the row-maximum, the
maximum exchange, the vote and the probability runs hold at their stages. -/

/-! # The scale pair

The pair of the scale's word twice reads as the scale. -/

/-! # The peer maximum's run has no fault outcome

`mld_cond_of_reads` (pcs 573-577) and `vt_cond_of_reads` (pcs 582-585): the conditions of the
runs (`mld_cond`: each item's outcome is no fault) from the readings of the words they read
(`%r1109`, `%r1110`, the true maximum `%r2885`, the carried maximum `%r2950`). The strict twin of
the tolerant `LocalReach` of the sites. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Assumption

/-- A scalar value: the byte `k` of its stored form is `(v, k)`. -/
@[expose]
def Scal (v : Value) : Prop := ∀ k, v.byteAt k = (v, k)

/-- A scalar value of at least one byte rebuilds from its own bytes. -/
theorem rebuild_of_scal {v : Value} (hb : 0 < v.bytes) (hs : Scal v) :
    rebuild 3 (v.toBytes.map some) = .ok v :=
  PTX.V5.Core.rebuild_scalar hb (hs 0)

theorem scal_bits (w : Nat) (x : BitVec 64) : Scal (.bits w x) := fun _ => rfl

private theorem scal_float (f : FloatFmt) (x : ℝ) : Scal (.float f x) := fun _ => rfl

private theorem scal_toValue (fmt : FloatFmt) (v : FVal) : Scal (v.toValue fmt) := by
  cases v with
  | zero b => cases b <;> exact fun _ => rfl
  | fin q => exact fun _ => rfl
  | inf b => exact fun _ => rfl
  | nan o => cases o <;> exact fun _ => rfl

private theorem scal_erealValue (fmt : FloatFmt) (x : EReal) : Scal (erealValue fmt x) := by
  unfold erealValue
  split_ifs
  · exact scal_toValue _ _
  · exact scal_toValue _ _
  · exact scal_float _ _

/-- A one-lane `coreFloat` outcome is scalar. -/
private theorem scal_coreFloat {f : FloatInstr} (hl : f.ty.lanes = 1) {vs : List Value} {v : Value}
    (h : coreFloat f vs = .ok v) : Scal v := by
  unfold coreFloat at h
  rw [hl] at h
  simp only [List.range_one, List.mapM_cons, List.mapM_nil, bind, Except.bind, pure,
    Except.pure] at h
  split at h
  · simp at h
  · split at h
    · rename_i q
      simp only [Except.ok.injEq] at h
      subst h
      exact scal_toValue _ _
    · rename_i hxs
      split at hxs <;> simp at hxs
    · simp at h

private theorem bindRead_success {α β : Type} {x : Option (Exec α)}
    {k : α → Option (Exec β)} {v : β} (h : bindRead x k = some (.ok v)) :
    ∃ a, x = some (.ok a) ∧ k a = some (.ok v) := by
  rcases x with _ | (_ | a)
  · cases h
  · cases h
  · exact ⟨a, rfl, h⟩

/-- The last step of an ideal outcome: a `pure (erealValue ..)` that is `ok v` gives a scalar. -/
private theorem scal_pure_ereal {fmt : FloatFmt} {r : Option EReal} {v : Value}
    (h : (r.map fun r => (pure (erealValue fmt r) : Exec Value)) = some (.ok v)) : Scal v := by
  cases r with
  | none => simp at h
  | some r =>
    simp only [Option.map_some, Option.some.injEq, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact scal_erealValue _ _

private theorem scal_idealVal {f : FloatInstr} (hl : f.ty.lanes = 1) {vs : List Value} {v : Value}
    (hr : idealVal f vs = some (.ok v)) : Scal v := by
  unfold idealVal at hr
  rw [hl] at hr
  split at hr
  · obtain ⟨_, -, h⟩ := bindRead_success hr
    obtain ⟨_, -, h⟩ := bindRead_success h
    exact scal_pure_ereal h
  · obtain ⟨_, -, h⟩ := bindRead_success hr
    obtain ⟨_, -, h⟩ := bindRead_success h
    obtain ⟨_, -, h⟩ := bindRead_success h
    exact scal_pure_ereal h
  · rename_i hh; exact absurd hh (by omega)
  · simp [throw, throwThe, MonadExceptOf.throw] at hr

private theorem scal_floatE {f : FloatInstr} (hl : f.ty.lanes = 1) {vs : List Value} {v : Value}
    (h : floatE f vs = .ok v) : Scal v := by
  unfold floatE at h
  cases hi : idealVal f vs with
  | some r =>
    rw [hi] at h
    cases r with
    | error e => cases h
    | ok w => cases h; exact scal_idealVal hl hi
  | none => rw [hi] at h; exact scal_coreFloat hl h

private theorem scal_mulE {fz : Bool} {a b v : Value} (h : mulE fz a b = .ok v) : Scal v := by
  unfold mulE at h
  cases hi : idealMul a b with
  | some r =>
    rw [hi] at h
    cases r with
    | error e => cases h
    | ok w =>
      cases h
      unfold idealMul at hi
      obtain ⟨_, -, h⟩ := bindRead_success hi
      obtain ⟨_, -, h⟩ := bindRead_success h
      exact scal_pure_ereal h
  | none => rw [hi] at h; exact scal_coreFloat rfl h

/-- An `okVal` with a scalar default is scalar when every outcome is. -/
private theorem scal_okVal {d : Value} {e : Exec Value} (hd : Scal d)
    (h : ∀ v, e = .ok v → Scal v) : Scal (okVal d e) := by
  cases he : e with
  | ok v => exact h v he
  | error _ => exact hd

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Assumption PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen
  PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

noncomputable section

/-- F32 comparison of operands evaluated by the ideal extended-real rule. -/
theorem setpE_reads {c : FCmp} {cmp : Cmp} {fz : Bool} {va vb : Value} {x y : EReal}
    (hc : c = .ord cmp ∨ c = .unord cmp) (hx : readEReal .f32 va = some (.ok x))
    (hy : readEReal .f32 vb = some (.ok y)) :
    setpE c fz va vb = .ok (erealCompare cmp x y) := by
  have hbase : fcmpBase c = some cmp := by rcases hc with rfl | rfl <;> rfl
  simp only [setpE, idealSetp, hbase, hx, hy, bindRead, pure, Except.pure]

set_option linter.unusedSimpArgs false

/-- The condition of piece 0 of the P block. -/
theorem pw_cond0_of_reads (V : Nat → Value) (S : Nat → EReal) (sc m l al : ℝ) (hsc : 0 < sc)
    (hS : ∀ c < 32, ScoreLane (S c))
    (hV : ∀ j < 16, V (w0SumReg j) = w0SumV (S (2 * j)) (S (2 * j + 1)))
    (h3243 : pairRead (V 3243) = some (.ok ((sc : EReal), (sc : EReal))))
    (h2950 : Rd (V 2950) (m : EReal)) (h2951 : readEReal .f32 (V 2951) = some (.ok (al : EReal)))
    (h2955 : readEReal .f32 (V 2955) = some (.ok (l : EReal))) :
    windowCond (lookupD (pw_facts0 V)) pw_items0 := by
  have hn0 := w0p_neg h2950
  have hn1 : pw_v586 V = .float .f32 (-m) := hn0
  have hn : pw_v587 V = .pair (.float .f32 (-m)) (.float .f32 (-m)) := by
    have := w0p_neg h2950
    simp only [pw_v587, pw_v586]
    rw [this]; rfl
  have hc : pairRead (pw_v587 V) = some (.ok (((-m : ℝ) : EReal), ((-m : ℝ) : EReal))) := by
    rw [hn]; exact pairRead_pair (rd_float _) (rd_float _)
  have h0 : pw_v593 V = .bits 64 0 := rfl
  have f0 : pw_v588 V = .pair (erealValue .f32 (S 0 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 1 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3242 = w0SumV (S 0) (S 1) := hV 0 (by norm_num)
    have l0 := hS 0 (by norm_num)
    have l1 := hS 1 (by norm_num)
    have hp : pairRead (V 3242) = some (.ok (S 0, S 1)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a0 : pw_v590 V = .float .f32 (w0Prob sc m (S 0)) := by
    rw [pw_v590, pw_v589_0, f0, split_pair_fst]
    exact w0p_ex2 (hS 0 (by norm_num)) hsc
  have b0 : pw_v591 V = .float .f32 (w0Prob sc m (S 1)) := by
    rw [pw_v591, pw_v589_1, f0, split_pair_snd]
    exact w0p_ex2 (hS 1 (by norm_num)) hsc
  have jn0 : pw_v592 V =
      .pair (.float .f32 (w0Prob sc m (S 0))) (.float .f32 (w0Prob sc m (S 1))) := by
    rw [pw_v592, a0, b0]; rfl
  have d0 : pw_v594 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 1))
      (.float .f32 (w0Se (w0Po sc m S) 1)) := by
    have := w0p_add (r1 := 3244) (r2 := 3245) (by decide) (va := pw_v593 V) (vb := pw_v592 V)
      (a := 0) (b := 0) (by rw [h0]; exact pairRead_zero) jn0
    simp only [pw_v594]
    simpa [w0Se, w0Pe, w0Po] using this
  have f1 : pw_v596 V = .pair (erealValue .f32 (S 2 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 3 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3247 = w0SumV (S 2) (S 3) := hV 1 (by norm_num)
    have l0 := hS 2 (by norm_num)
    have l1 := hS 3 (by norm_num)
    have hp : pairRead (V 3247) = some (.ok (S 2, S 3)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a1 : pw_v598 V = .float .f32 (w0Prob sc m (S 2)) := by
    rw [pw_v598, pw_v597_0, f1, split_pair_fst]
    exact w0p_ex2 (hS 2 (by norm_num)) hsc
  have b1 : pw_v599 V = .float .f32 (w0Prob sc m (S 3)) := by
    rw [pw_v599, pw_v597_1, f1, split_pair_snd]
    exact w0p_ex2 (hS 3 (by norm_num)) hsc
  have jn1 : pw_v600 V =
      .pair (.float .f32 (w0Prob sc m (S 2))) (.float .f32 (w0Prob sc m (S 3))) := by
    rw [pw_v600, a1, b1]; rfl
  have d1 : pw_v601 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 2))
      (.float .f32 (w0Se (w0Po sc m S) 2)) := by
    exact w0p_add (by decide) (by rw [d0]; exact pairRead_pair (rd_float _) (rd_float _)) jn1
  have f2 : pw_v603 V = .pair (erealValue .f32 (S 4 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 5 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3252 = w0SumV (S 4) (S 5) := hV 2 (by norm_num)
    have l0 := hS 4 (by norm_num)
    have l1 := hS 5 (by norm_num)
    have hp : pairRead (V 3252) = some (.ok (S 4, S 5)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a2 : pw_v605 V = .float .f32 (w0Prob sc m (S 4)) := by
    rw [pw_v605, pw_v604_0, f2, split_pair_fst]
    exact w0p_ex2 (hS 4 (by norm_num)) hsc
  have b2 : pw_v606 V = .float .f32 (w0Prob sc m (S 5)) := by
    rw [pw_v606, pw_v604_1, f2, split_pair_snd]
    exact w0p_ex2 (hS 5 (by norm_num)) hsc
  have jn2 : pw_v607 V =
      .pair (.float .f32 (w0Prob sc m (S 4))) (.float .f32 (w0Prob sc m (S 5))) := by
    rw [pw_v607, a2, b2]; rfl
  have d2 : pw_v608 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 3))
      (.float .f32 (w0Se (w0Po sc m S) 3)) := by
    exact w0p_add (by decide) (by rw [d1]; exact pairRead_pair (rd_float _) (rd_float _)) jn2
  have f3 : pw_v610 V = .pair (erealValue .f32 (S 6 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 7 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3256 = w0SumV (S 6) (S 7) := hV 3 (by norm_num)
    have l0 := hS 6 (by norm_num)
    have l1 := hS 7 (by norm_num)
    have hp : pairRead (V 3256) = some (.ok (S 6, S 7)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a3 : pw_v612 V = .float .f32 (w0Prob sc m (S 6)) := by
    rw [pw_v612, pw_v611_0, f3, split_pair_fst]
    exact w0p_ex2 (hS 6 (by norm_num)) hsc
  have b3 : pw_v613 V = .float .f32 (w0Prob sc m (S 7)) := by
    rw [pw_v613, pw_v611_1, f3, split_pair_snd]
    exact w0p_ex2 (hS 7 (by norm_num)) hsc
  have jn3 : pw_v614 V =
      .pair (.float .f32 (w0Prob sc m (S 6))) (.float .f32 (w0Prob sc m (S 7))) := by
    rw [pw_v614, a3, b3]; rfl
  have d3 : pw_v615 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 4))
      (.float .f32 (w0Se (w0Po sc m S) 4)) := by
    exact w0p_add (by decide) (by rw [d2]; exact pairRead_pair (rd_float _) (rd_float _)) jn3
  have f4 : pw_v617 V = .pair (erealValue .f32 (S 8 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 9 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3260 = w0SumV (S 8) (S 9) := hV 4 (by norm_num)
    have l0 := hS 8 (by norm_num)
    have l1 := hS 9 (by norm_num)
    have hp : pairRead (V 3260) = some (.ok (S 8, S 9)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a4 : pw_v619 V = .float .f32 (w0Prob sc m (S 8)) := by
    rw [pw_v619, pw_v618_0, f4, split_pair_fst]
    exact w0p_ex2 (hS 8 (by norm_num)) hsc
  have b4 : pw_v620 V = .float .f32 (w0Prob sc m (S 9)) := by
    rw [pw_v620, pw_v618_1, f4, split_pair_snd]
    exact w0p_ex2 (hS 9 (by norm_num)) hsc
  have jn4 : pw_v621 V =
      .pair (.float .f32 (w0Prob sc m (S 8))) (.float .f32 (w0Prob sc m (S 9))) := by
    rw [pw_v621, a4, b4]; rfl
  have d4 : pw_v622 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 5))
      (.float .f32 (w0Se (w0Po sc m S) 5)) := by
    exact w0p_add (by decide) (by rw [d3]; exact pairRead_pair (rd_float _) (rd_float _)) jn4
  have f5 : pw_v624 V = .pair (erealValue .f32 (S 10 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 11 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3264 = w0SumV (S 10) (S 11) := hV 5 (by norm_num)
    have l0 := hS 10 (by norm_num)
    have l1 := hS 11 (by norm_num)
    have hp : pairRead (V 3264) = some (.ok (S 10, S 11)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a5 : pw_v626 V = .float .f32 (w0Prob sc m (S 10)) := by
    rw [pw_v626, pw_v625_0, f5, split_pair_fst]
    exact w0p_ex2 (hS 10 (by norm_num)) hsc
  have b5 : pw_v627 V = .float .f32 (w0Prob sc m (S 11)) := by
    rw [pw_v627, pw_v625_1, f5, split_pair_snd]
    exact w0p_ex2 (hS 11 (by norm_num)) hsc
  have jn5 : pw_v628 V =
      .pair (.float .f32 (w0Prob sc m (S 10))) (.float .f32 (w0Prob sc m (S 11))) := by
    rw [pw_v628, a5, b5]; rfl
  have d5 : pw_v629 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 6))
      (.float .f32 (w0Se (w0Po sc m S) 6)) := by
    exact w0p_add (by decide) (by rw [d4]; exact pairRead_pair (rd_float _) (rd_float _)) jn5
  have f6 : pw_v631 V = .pair (erealValue .f32 (S 12 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 13 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3268 = w0SumV (S 12) (S 13) := hV 6 (by norm_num)
    have l0 := hS 12 (by norm_num)
    have l1 := hS 13 (by norm_num)
    have hp : pairRead (V 3268) = some (.ok (S 12, S 13)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a6 : pw_v633 V = .float .f32 (w0Prob sc m (S 12)) := by
    rw [pw_v633, pw_v632_0, f6, split_pair_fst]
    exact w0p_ex2 (hS 12 (by norm_num)) hsc
  have b6 : pw_v634 V = .float .f32 (w0Prob sc m (S 13)) := by
    rw [pw_v634, pw_v632_1, f6, split_pair_snd]
    exact w0p_ex2 (hS 13 (by norm_num)) hsc
  have jn6 : pw_v635 V =
      .pair (.float .f32 (w0Prob sc m (S 12))) (.float .f32 (w0Prob sc m (S 13))) := by
    rw [pw_v635, a6, b6]; rfl
  have d6 : pw_v636 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 7))
      (.float .f32 (w0Se (w0Po sc m S) 7)) := by
    exact w0p_add (by decide) (by rw [d5]; exact pairRead_pair (rd_float _) (rd_float _)) jn6
  have f7 : pw_v638 V = .pair (erealValue .f32 (S 14 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 15 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3272 = w0SumV (S 14) (S 15) := hV 7 (by norm_num)
    have l0 := hS 14 (by norm_num)
    have l1 := hS 15 (by norm_num)
    have hp : pairRead (V 3272) = some (.ok (S 14, S 15)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a7 : pw_v640 V = .float .f32 (w0Prob sc m (S 14)) := by
    rw [pw_v640, pw_v639_0, f7, split_pair_fst]
    exact w0p_ex2 (hS 14 (by norm_num)) hsc
  have b7 : pw_v641 V = .float .f32 (w0Prob sc m (S 15)) := by
    rw [pw_v641, pw_v639_1, f7, split_pair_snd]
    exact w0p_ex2 (hS 15 (by norm_num)) hsc
  have jn7 : pw_v642 V =
      .pair (.float .f32 (w0Prob sc m (S 14))) (.float .f32 (w0Prob sc m (S 15))) := by
    rw [pw_v642, a7, b7]; rfl
  have d7 : pw_v643 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 8))
      (.float .f32 (w0Se (w0Po sc m S) 8)) := by
    exact w0p_add (by decide) (by rw [d6]; exact pairRead_pair (rd_float _) (rd_float _)) jn7
  have f8 : pw_v645 V = .pair (erealValue .f32 (S 16 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 17 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3276 = w0SumV (S 16) (S 17) := hV 8 (by norm_num)
    have l0 := hS 16 (by norm_num)
    have l1 := hS 17 (by norm_num)
    have hp : pairRead (V 3276) = some (.ok (S 16, S 17)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a8 : pw_v647 V = .float .f32 (w0Prob sc m (S 16)) := by
    rw [pw_v647, pw_v646_0, f8, split_pair_fst]
    exact w0p_ex2 (hS 16 (by norm_num)) hsc
  have b8 : pw_v648 V = .float .f32 (w0Prob sc m (S 17)) := by
    rw [pw_v648, pw_v646_1, f8, split_pair_snd]
    exact w0p_ex2 (hS 17 (by norm_num)) hsc
  have jn8 : pw_v649 V =
      .pair (.float .f32 (w0Prob sc m (S 16))) (.float .f32 (w0Prob sc m (S 17))) := by
    rw [pw_v649, a8, b8]; rfl
  have d8 : pw_v650 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 9))
      (.float .f32 (w0Se (w0Po sc m S) 9)) := by
    exact w0p_add (by decide) (by rw [d7]; exact pairRead_pair (rd_float _) (rd_float _)) jn8
  have f9 : pw_v652 V = .pair (erealValue .f32 (S 18 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 19 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3280 = w0SumV (S 18) (S 19) := hV 9 (by norm_num)
    have l0 := hS 18 (by norm_num)
    have l1 := hS 19 (by norm_num)
    have hp : pairRead (V 3280) = some (.ok (S 18, S 19)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a9 : pw_v654 V = .float .f32 (w0Prob sc m (S 18)) := by
    rw [pw_v654, pw_v653_0, f9, split_pair_fst]
    exact w0p_ex2 (hS 18 (by norm_num)) hsc
  have b9 : pw_v655 V = .float .f32 (w0Prob sc m (S 19)) := by
    rw [pw_v655, pw_v653_1, f9, split_pair_snd]
    exact w0p_ex2 (hS 19 (by norm_num)) hsc
  have jn9 : pw_v656 V =
      .pair (.float .f32 (w0Prob sc m (S 18))) (.float .f32 (w0Prob sc m (S 19))) := by
    rw [pw_v656, a9, b9]; rfl
  have d9 : pw_v657 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 10))
      (.float .f32 (w0Se (w0Po sc m S) 10)) := by
    exact w0p_add (by decide) (by rw [d8]; exact pairRead_pair (rd_float _) (rd_float _)) jn9
  have f10 : pw_v659 V = .pair (erealValue .f32 (S 20 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 21 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3284 = w0SumV (S 20) (S 21) := hV 10 (by norm_num)
    have l0 := hS 20 (by norm_num)
    have l1 := hS 21 (by norm_num)
    have hp : pairRead (V 3284) = some (.ok (S 20, S 21)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a10 : pw_v661 V = .float .f32 (w0Prob sc m (S 20)) := by
    rw [pw_v661, pw_v660_0, f10, split_pair_fst]
    exact w0p_ex2 (hS 20 (by norm_num)) hsc
  have b10 : pw_v662 V = .float .f32 (w0Prob sc m (S 21)) := by
    rw [pw_v662, pw_v660_1, f10, split_pair_snd]
    exact w0p_ex2 (hS 21 (by norm_num)) hsc
  have jn10 : pw_v663 V =
      .pair (.float .f32 (w0Prob sc m (S 20))) (.float .f32 (w0Prob sc m (S 21))) := by
    rw [pw_v663, a10, b10]; rfl
  have d10 : pw_v664 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 11))
      (.float .f32 (w0Se (w0Po sc m S) 11)) := by
    exact w0p_add (by decide) (by rw [d9]; exact pairRead_pair (rd_float _) (rd_float _)) jn10
  have f11 : pw_v666 V = .pair (erealValue .f32 (S 22 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 23 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3288 = w0SumV (S 22) (S 23) := hV 11 (by norm_num)
    have l0 := hS 22 (by norm_num)
    have l1 := hS 23 (by norm_num)
    have hp : pairRead (V 3288) = some (.ok (S 22, S 23)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a11 : pw_v668 V = .float .f32 (w0Prob sc m (S 22)) := by
    rw [pw_v668, pw_v667_0, f11, split_pair_fst]
    exact w0p_ex2 (hS 22 (by norm_num)) hsc
  have b11 : pw_v669 V = .float .f32 (w0Prob sc m (S 23)) := by
    rw [pw_v669, pw_v667_1, f11, split_pair_snd]
    exact w0p_ex2 (hS 23 (by norm_num)) hsc
  have jn11 : pw_v670 V =
      .pair (.float .f32 (w0Prob sc m (S 22))) (.float .f32 (w0Prob sc m (S 23))) := by
    rw [pw_v670, a11, b11]; rfl
  have d11 : pw_v671 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 12))
      (.float .f32 (w0Se (w0Po sc m S) 12)) := by
    exact w0p_add (by decide) (by rw [d10]; exact pairRead_pair (rd_float _) (rd_float _)) jn11
  have f12 : pw_v673 V = .pair (erealValue .f32 (S 24 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 25 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3292 = w0SumV (S 24) (S 25) := hV 12 (by norm_num)
    have l0 := hS 24 (by norm_num)
    have l1 := hS 25 (by norm_num)
    have hp : pairRead (V 3292) = some (.ok (S 24, S 25)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a12 : pw_v675 V = .float .f32 (w0Prob sc m (S 24)) := by
    rw [pw_v675, pw_v674_0, f12, split_pair_fst]
    exact w0p_ex2 (hS 24 (by norm_num)) hsc
  have b12 : pw_v676 V = .float .f32 (w0Prob sc m (S 25)) := by
    rw [pw_v676, pw_v674_1, f12, split_pair_snd]
    exact w0p_ex2 (hS 25 (by norm_num)) hsc
  have jn12 : pw_v677 V =
      .pair (.float .f32 (w0Prob sc m (S 24))) (.float .f32 (w0Prob sc m (S 25))) := by
    rw [pw_v677, a12, b12]; rfl
  have d12 : pw_v678 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 13))
      (.float .f32 (w0Se (w0Po sc m S) 13)) := by
    exact w0p_add (by decide) (by rw [d11]; exact pairRead_pair (rd_float _) (rd_float _)) jn12
  have f13 : pw_v680 V = .pair (erealValue .f32 (S 26 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 27 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3296 = w0SumV (S 26) (S 27) := hV 13 (by norm_num)
    have l0 := hS 26 (by norm_num)
    have l1 := hS 27 (by norm_num)
    have hp : pairRead (V 3296) = some (.ok (S 26, S 27)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a13 : pw_v682 V = .float .f32 (w0Prob sc m (S 26)) := by
    rw [pw_v682, pw_v681_0, f13, split_pair_fst]
    exact w0p_ex2 (hS 26 (by norm_num)) hsc
  have b13 : pw_v683 V = .float .f32 (w0Prob sc m (S 27)) := by
    rw [pw_v683, pw_v681_1, f13, split_pair_snd]
    exact w0p_ex2 (hS 27 (by norm_num)) hsc
  have jn13 : pw_v684 V =
      .pair (.float .f32 (w0Prob sc m (S 26))) (.float .f32 (w0Prob sc m (S 27))) := by
    rw [pw_v684, a13, b13]; rfl
  have d13 : pw_v685 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 14))
      (.float .f32 (w0Se (w0Po sc m S) 14)) := by
    exact w0p_add (by decide) (by rw [d12]; exact pairRead_pair (rd_float _) (rd_float _)) jn13
  have f14 : pw_v687 V = .pair (erealValue .f32 (S 28 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 29 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3300 = w0SumV (S 28) (S 29) := hV 14 (by norm_num)
    have l0 := hS 28 (by norm_num)
    have l1 := hS 29 (by norm_num)
    have hp : pairRead (V 3300) = some (.ok (S 28, S 29)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a14 : pw_v689 V = .float .f32 (w0Prob sc m (S 28)) := by
    rw [pw_v689, pw_v688_0, f14, split_pair_fst]
    exact w0p_ex2 (hS 28 (by norm_num)) hsc
  have b14 : pw_v690 V = .float .f32 (w0Prob sc m (S 29)) := by
    rw [pw_v690, pw_v688_1, f14, split_pair_snd]
    exact w0p_ex2 (hS 29 (by norm_num)) hsc
  have jn14 : pw_v691 V =
      .pair (.float .f32 (w0Prob sc m (S 28))) (.float .f32 (w0Prob sc m (S 29))) := by
    rw [pw_v691, a14, b14]; rfl
  have d14 : pw_v692 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 15))
      (.float .f32 (w0Se (w0Po sc m S) 15)) := by
    exact w0p_add (by decide) (by rw [d13]; exact pairRead_pair (rd_float _) (rd_float _)) jn14
  have f15 : pw_v694 V = .pair (erealValue .f32 (S 30 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 31 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3304 = w0SumV (S 30) (S 31) := hV 15 (by norm_num)
    have l0 := hS 30 (by norm_num)
    have l1 := hS 31 (by norm_num)
    have hp : pairRead (V 3304) = some (.ok (S 30, S 31)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a15 : pw_v696 V = .float .f32 (w0Prob sc m (S 30)) := by
    rw [pw_v696, pw_v695_0, f15, split_pair_fst]
    exact w0p_ex2 (hS 30 (by norm_num)) hsc
  have b15 : pw_v697 V = .float .f32 (w0Prob sc m (S 31)) := by
    rw [pw_v697, pw_v695_1, f15, split_pair_snd]
    exact w0p_ex2 (hS 31 (by norm_num)) hsc
  have jn15 : pw_v698 V =
      .pair (.float .f32 (w0Prob sc m (S 30))) (.float .f32 (w0Prob sc m (S 31))) := by
    rw [pw_v698, a15, b15]; rfl
  have d15 : pw_v699 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 16))
      (.float .f32 (w0Se (w0Po sc m S) 16)) := by
    exact w0p_add (by decide) (by rw [d14]; exact pairRead_pair (rd_float _) (rd_float _)) jn15
  have s16 := d15
  have v702 : pw_v702 V = .float .f32 (w0Se (w0Pe sc m S) 16 +
      w0Se (w0Po sc m S) 16) := by
    have h0 : pw_v700_0 V = .float .f32 (w0Se (w0Pe sc m S) 16) := by
      rw [pw_v700_0, s16, split_pair_fst]
    have h1 : pw_v700_1 V = .float .f32 (w0Se (w0Po sc m S) 16) := by
      rw [pw_v700_1, s16, split_pair_snd]
    simp only [pw_v702, h0, h1]
    rw [addE_reads (readEReal_float _) (readEReal_float _) (V5.Step.addEReal_coe _ _),
      erealValue_f32]
    rfl
  have v703 : Rd (pw_v703 V) ((l * al + (w0Se (w0Pe sc m S) 16 +
      w0Se (w0Po sc m S) 16) : ℝ) : EReal) := by
    have e : fF (floatE (fmaI .rn true)) [.reg 2955, .reg 2951, .reg 1198]
        [V 2955, V 2951, pw_v702 V] = floatE (fmaI .rn true) [V 2955, V 2951, pw_v702 V] := by
      simp [fF, fOpnd, lk, regsOf, regOf, List.lookup]
    simp only [pw_v703, e]
    rw [fmaE_reads h2955 h2951 (by rw [v702]; exact readEReal_float _)
      (by rw [V5.Step.mulEReal_coe]; exact V5.Step.addEReal_coe _ _), erealValue_f32]
    exact rd_float _
  have e703 : floatE (fmaI .rn true) [V 2955, V 2951, pw_v702 V] =
      .ok (erealValue .f32 ((l * al + (w0Se (w0Pe sc m S) 16 + w0Se (w0Po sc m S) 16) : ℝ))) := by
    rw [fmaE_reads h2955 h2951 (by rw [v702]; exact readEReal_float _)
      (by rw [V5.Step.mulEReal_coe]; exact V5.Step.addEReal_coe _ _)]
  have e703' : fF (floatE (fmaI .rn true)) [.reg 2955, .reg 2951, .reg 1198]
      [V 2955, V 2951, pw_v702 V] =
      .ok (erealValue .f32 ((l * al + (w0Se (w0Pe sc m S) 16 + w0Se (w0Po sc m S) 16) : ℝ))) := by
    have e : fF (floatE (fmaI .rn true)) [.reg 2955, .reg 2951, .reg 1198]
        [V 2955, V 2951, pw_v702 V] = floatE (fmaI .rn true) [V 2955, V 2951, pw_v702 V] := by
      simp [fF, fOpnd, lk, regsOf, regOf, List.lookup]
    exact e.trans e703
  simp only [pw_items0, windowCond]
  exact ⟨cond_of_okVal hn0 (by intro h; cases h),
      And.intro (fl_bytes hn1) (fl_bytes hn1),
      cond_of_okVal f0 (by intro h; cases h),
      upk_cond f0 (erealValue_bytes _) (erealValue_bytes _),
      cond_of_okVal a0 (by intro h; cases h),
      cond_of_okVal b0 (by intro h; cases h),
      And.intro (fl_bytes a0) (fl_bytes b0),
      ⟨_, rfl⟩,
      cond_of_okVal d0 (by intro h; cases h),
      bf_cond b0 a0,
      cond_of_okVal f1 (by intro h; cases h),
      upk_cond f1 (erealValue_bytes _) (erealValue_bytes _),
      cond_of_okVal a1 (by intro h; cases h),
      cond_of_okVal b1 (by intro h; cases h),
      And.intro (fl_bytes a1) (fl_bytes b1),
      cond_of_okVal d1 (by intro h; cases h),
      bf_cond b1 a1,
      cond_of_okVal f2 (by intro h; cases h),
      upk_cond f2 (erealValue_bytes _) (erealValue_bytes _),
      cond_of_okVal a2 (by intro h; cases h),
      cond_of_okVal b2 (by intro h; cases h),
      And.intro (fl_bytes a2) (fl_bytes b2),
      cond_of_okVal d2 (by intro h; cases h),
      bf_cond b2 a2,
      cond_of_okVal f3 (by intro h; cases h),
      upk_cond f3 (erealValue_bytes _) (erealValue_bytes _),
      cond_of_okVal a3 (by intro h; cases h),
      cond_of_okVal b3 (by intro h; cases h),
      And.intro (fl_bytes a3) (fl_bytes b3),
      cond_of_okVal d3 (by intro h; cases h),
      bf_cond b3 a3,
      cond_of_okVal f4 (by intro h; cases h),
      trivial⟩

/-- The condition of piece 1 of the P block. -/
theorem pw_cond1_of_reads (V : Nat → Value) (S : Nat → EReal) (sc m l al : ℝ) (hsc : 0 < sc)
    (hS : ∀ c < 32, ScoreLane (S c))
    (hV : ∀ j < 16, V (w0SumReg j) = w0SumV (S (2 * j)) (S (2 * j + 1)))
    (h3243 : pairRead (V 3243) = some (.ok ((sc : EReal), (sc : EReal))))
    (h2950 : Rd (V 2950) (m : EReal)) (h2951 : readEReal .f32 (V 2951) = some (.ok (al : EReal)))
    (h2955 : readEReal .f32 (V 2955) = some (.ok (l : EReal))) :
    windowCond (lookupD (pw_facts1 V)) pw_items1 := by
  have hn0 := w0p_neg h2950
  have hn1 : pw_v586 V = .float .f32 (-m) := hn0
  have hn : pw_v587 V = .pair (.float .f32 (-m)) (.float .f32 (-m)) := by
    have := w0p_neg h2950
    simp only [pw_v587, pw_v586]
    rw [this]; rfl
  have hc : pairRead (pw_v587 V) = some (.ok (((-m : ℝ) : EReal), ((-m : ℝ) : EReal))) := by
    rw [hn]; exact pairRead_pair (rd_float _) (rd_float _)
  have h0 : pw_v593 V = .bits 64 0 := rfl
  have f0 : pw_v588 V = .pair (erealValue .f32 (S 0 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 1 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3242 = w0SumV (S 0) (S 1) := hV 0 (by norm_num)
    have l0 := hS 0 (by norm_num)
    have l1 := hS 1 (by norm_num)
    have hp : pairRead (V 3242) = some (.ok (S 0, S 1)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a0 : pw_v590 V = .float .f32 (w0Prob sc m (S 0)) := by
    rw [pw_v590, pw_v589_0, f0, split_pair_fst]
    exact w0p_ex2 (hS 0 (by norm_num)) hsc
  have b0 : pw_v591 V = .float .f32 (w0Prob sc m (S 1)) := by
    rw [pw_v591, pw_v589_1, f0, split_pair_snd]
    exact w0p_ex2 (hS 1 (by norm_num)) hsc
  have jn0 : pw_v592 V =
      .pair (.float .f32 (w0Prob sc m (S 0))) (.float .f32 (w0Prob sc m (S 1))) := by
    rw [pw_v592, a0, b0]; rfl
  have d0 : pw_v594 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 1))
      (.float .f32 (w0Se (w0Po sc m S) 1)) := by
    have := w0p_add (r1 := 3244) (r2 := 3245) (by decide) (va := pw_v593 V) (vb := pw_v592 V)
      (a := 0) (b := 0) (by rw [h0]; exact pairRead_zero) jn0
    simp only [pw_v594]
    simpa [w0Se, w0Pe, w0Po] using this
  have f1 : pw_v596 V = .pair (erealValue .f32 (S 2 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 3 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3247 = w0SumV (S 2) (S 3) := hV 1 (by norm_num)
    have l0 := hS 2 (by norm_num)
    have l1 := hS 3 (by norm_num)
    have hp : pairRead (V 3247) = some (.ok (S 2, S 3)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a1 : pw_v598 V = .float .f32 (w0Prob sc m (S 2)) := by
    rw [pw_v598, pw_v597_0, f1, split_pair_fst]
    exact w0p_ex2 (hS 2 (by norm_num)) hsc
  have b1 : pw_v599 V = .float .f32 (w0Prob sc m (S 3)) := by
    rw [pw_v599, pw_v597_1, f1, split_pair_snd]
    exact w0p_ex2 (hS 3 (by norm_num)) hsc
  have jn1 : pw_v600 V =
      .pair (.float .f32 (w0Prob sc m (S 2))) (.float .f32 (w0Prob sc m (S 3))) := by
    rw [pw_v600, a1, b1]; rfl
  have d1 : pw_v601 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 2))
      (.float .f32 (w0Se (w0Po sc m S) 2)) := by
    exact w0p_add (by decide) (by rw [d0]; exact pairRead_pair (rd_float _) (rd_float _)) jn1
  have f2 : pw_v603 V = .pair (erealValue .f32 (S 4 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 5 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3252 = w0SumV (S 4) (S 5) := hV 2 (by norm_num)
    have l0 := hS 4 (by norm_num)
    have l1 := hS 5 (by norm_num)
    have hp : pairRead (V 3252) = some (.ok (S 4, S 5)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a2 : pw_v605 V = .float .f32 (w0Prob sc m (S 4)) := by
    rw [pw_v605, pw_v604_0, f2, split_pair_fst]
    exact w0p_ex2 (hS 4 (by norm_num)) hsc
  have b2 : pw_v606 V = .float .f32 (w0Prob sc m (S 5)) := by
    rw [pw_v606, pw_v604_1, f2, split_pair_snd]
    exact w0p_ex2 (hS 5 (by norm_num)) hsc
  have jn2 : pw_v607 V =
      .pair (.float .f32 (w0Prob sc m (S 4))) (.float .f32 (w0Prob sc m (S 5))) := by
    rw [pw_v607, a2, b2]; rfl
  have d2 : pw_v608 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 3))
      (.float .f32 (w0Se (w0Po sc m S) 3)) := by
    exact w0p_add (by decide) (by rw [d1]; exact pairRead_pair (rd_float _) (rd_float _)) jn2
  have f3 : pw_v610 V = .pair (erealValue .f32 (S 6 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 7 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3256 = w0SumV (S 6) (S 7) := hV 3 (by norm_num)
    have l0 := hS 6 (by norm_num)
    have l1 := hS 7 (by norm_num)
    have hp : pairRead (V 3256) = some (.ok (S 6, S 7)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a3 : pw_v612 V = .float .f32 (w0Prob sc m (S 6)) := by
    rw [pw_v612, pw_v611_0, f3, split_pair_fst]
    exact w0p_ex2 (hS 6 (by norm_num)) hsc
  have b3 : pw_v613 V = .float .f32 (w0Prob sc m (S 7)) := by
    rw [pw_v613, pw_v611_1, f3, split_pair_snd]
    exact w0p_ex2 (hS 7 (by norm_num)) hsc
  have jn3 : pw_v614 V =
      .pair (.float .f32 (w0Prob sc m (S 6))) (.float .f32 (w0Prob sc m (S 7))) := by
    rw [pw_v614, a3, b3]; rfl
  have d3 : pw_v615 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 4))
      (.float .f32 (w0Se (w0Po sc m S) 4)) := by
    exact w0p_add (by decide) (by rw [d2]; exact pairRead_pair (rd_float _) (rd_float _)) jn3
  have f4 : pw_v617 V = .pair (erealValue .f32 (S 8 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 9 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3260 = w0SumV (S 8) (S 9) := hV 4 (by norm_num)
    have l0 := hS 8 (by norm_num)
    have l1 := hS 9 (by norm_num)
    have hp : pairRead (V 3260) = some (.ok (S 8, S 9)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a4 : pw_v619 V = .float .f32 (w0Prob sc m (S 8)) := by
    rw [pw_v619, pw_v618_0, f4, split_pair_fst]
    exact w0p_ex2 (hS 8 (by norm_num)) hsc
  have b4 : pw_v620 V = .float .f32 (w0Prob sc m (S 9)) := by
    rw [pw_v620, pw_v618_1, f4, split_pair_snd]
    exact w0p_ex2 (hS 9 (by norm_num)) hsc
  have jn4 : pw_v621 V =
      .pair (.float .f32 (w0Prob sc m (S 8))) (.float .f32 (w0Prob sc m (S 9))) := by
    rw [pw_v621, a4, b4]; rfl
  have d4 : pw_v622 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 5))
      (.float .f32 (w0Se (w0Po sc m S) 5)) := by
    exact w0p_add (by decide) (by rw [d3]; exact pairRead_pair (rd_float _) (rd_float _)) jn4
  have f5 : pw_v624 V = .pair (erealValue .f32 (S 10 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 11 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3264 = w0SumV (S 10) (S 11) := hV 5 (by norm_num)
    have l0 := hS 10 (by norm_num)
    have l1 := hS 11 (by norm_num)
    have hp : pairRead (V 3264) = some (.ok (S 10, S 11)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a5 : pw_v626 V = .float .f32 (w0Prob sc m (S 10)) := by
    rw [pw_v626, pw_v625_0, f5, split_pair_fst]
    exact w0p_ex2 (hS 10 (by norm_num)) hsc
  have b5 : pw_v627 V = .float .f32 (w0Prob sc m (S 11)) := by
    rw [pw_v627, pw_v625_1, f5, split_pair_snd]
    exact w0p_ex2 (hS 11 (by norm_num)) hsc
  have jn5 : pw_v628 V =
      .pair (.float .f32 (w0Prob sc m (S 10))) (.float .f32 (w0Prob sc m (S 11))) := by
    rw [pw_v628, a5, b5]; rfl
  have d5 : pw_v629 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 6))
      (.float .f32 (w0Se (w0Po sc m S) 6)) := by
    exact w0p_add (by decide) (by rw [d4]; exact pairRead_pair (rd_float _) (rd_float _)) jn5
  have f6 : pw_v631 V = .pair (erealValue .f32 (S 12 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 13 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3268 = w0SumV (S 12) (S 13) := hV 6 (by norm_num)
    have l0 := hS 12 (by norm_num)
    have l1 := hS 13 (by norm_num)
    have hp : pairRead (V 3268) = some (.ok (S 12, S 13)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a6 : pw_v633 V = .float .f32 (w0Prob sc m (S 12)) := by
    rw [pw_v633, pw_v632_0, f6, split_pair_fst]
    exact w0p_ex2 (hS 12 (by norm_num)) hsc
  have b6 : pw_v634 V = .float .f32 (w0Prob sc m (S 13)) := by
    rw [pw_v634, pw_v632_1, f6, split_pair_snd]
    exact w0p_ex2 (hS 13 (by norm_num)) hsc
  have jn6 : pw_v635 V =
      .pair (.float .f32 (w0Prob sc m (S 12))) (.float .f32 (w0Prob sc m (S 13))) := by
    rw [pw_v635, a6, b6]; rfl
  have d6 : pw_v636 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 7))
      (.float .f32 (w0Se (w0Po sc m S) 7)) := by
    exact w0p_add (by decide) (by rw [d5]; exact pairRead_pair (rd_float _) (rd_float _)) jn6
  have f7 : pw_v638 V = .pair (erealValue .f32 (S 14 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 15 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3272 = w0SumV (S 14) (S 15) := hV 7 (by norm_num)
    have l0 := hS 14 (by norm_num)
    have l1 := hS 15 (by norm_num)
    have hp : pairRead (V 3272) = some (.ok (S 14, S 15)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a7 : pw_v640 V = .float .f32 (w0Prob sc m (S 14)) := by
    rw [pw_v640, pw_v639_0, f7, split_pair_fst]
    exact w0p_ex2 (hS 14 (by norm_num)) hsc
  have b7 : pw_v641 V = .float .f32 (w0Prob sc m (S 15)) := by
    rw [pw_v641, pw_v639_1, f7, split_pair_snd]
    exact w0p_ex2 (hS 15 (by norm_num)) hsc
  have jn7 : pw_v642 V =
      .pair (.float .f32 (w0Prob sc m (S 14))) (.float .f32 (w0Prob sc m (S 15))) := by
    rw [pw_v642, a7, b7]; rfl
  have d7 : pw_v643 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 8))
      (.float .f32 (w0Se (w0Po sc m S) 8)) := by
    exact w0p_add (by decide) (by rw [d6]; exact pairRead_pair (rd_float _) (rd_float _)) jn7
  have f8 : pw_v645 V = .pair (erealValue .f32 (S 16 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 17 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3276 = w0SumV (S 16) (S 17) := hV 8 (by norm_num)
    have l0 := hS 16 (by norm_num)
    have l1 := hS 17 (by norm_num)
    have hp : pairRead (V 3276) = some (.ok (S 16, S 17)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a8 : pw_v647 V = .float .f32 (w0Prob sc m (S 16)) := by
    rw [pw_v647, pw_v646_0, f8, split_pair_fst]
    exact w0p_ex2 (hS 16 (by norm_num)) hsc
  have b8 : pw_v648 V = .float .f32 (w0Prob sc m (S 17)) := by
    rw [pw_v648, pw_v646_1, f8, split_pair_snd]
    exact w0p_ex2 (hS 17 (by norm_num)) hsc
  have jn8 : pw_v649 V =
      .pair (.float .f32 (w0Prob sc m (S 16))) (.float .f32 (w0Prob sc m (S 17))) := by
    rw [pw_v649, a8, b8]; rfl
  have d8 : pw_v650 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 9))
      (.float .f32 (w0Se (w0Po sc m S) 9)) := by
    exact w0p_add (by decide) (by rw [d7]; exact pairRead_pair (rd_float _) (rd_float _)) jn8
  have f9 : pw_v652 V = .pair (erealValue .f32 (S 18 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 19 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3280 = w0SumV (S 18) (S 19) := hV 9 (by norm_num)
    have l0 := hS 18 (by norm_num)
    have l1 := hS 19 (by norm_num)
    have hp : pairRead (V 3280) = some (.ok (S 18, S 19)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a9 : pw_v654 V = .float .f32 (w0Prob sc m (S 18)) := by
    rw [pw_v654, pw_v653_0, f9, split_pair_fst]
    exact w0p_ex2 (hS 18 (by norm_num)) hsc
  have b9 : pw_v655 V = .float .f32 (w0Prob sc m (S 19)) := by
    rw [pw_v655, pw_v653_1, f9, split_pair_snd]
    exact w0p_ex2 (hS 19 (by norm_num)) hsc
  have jn9 : pw_v656 V =
      .pair (.float .f32 (w0Prob sc m (S 18))) (.float .f32 (w0Prob sc m (S 19))) := by
    rw [pw_v656, a9, b9]; rfl
  have d9 : pw_v657 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 10))
      (.float .f32 (w0Se (w0Po sc m S) 10)) := by
    exact w0p_add (by decide) (by rw [d8]; exact pairRead_pair (rd_float _) (rd_float _)) jn9
  have f10 : pw_v659 V = .pair (erealValue .f32 (S 20 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 21 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3284 = w0SumV (S 20) (S 21) := hV 10 (by norm_num)
    have l0 := hS 20 (by norm_num)
    have l1 := hS 21 (by norm_num)
    have hp : pairRead (V 3284) = some (.ok (S 20, S 21)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a10 : pw_v661 V = .float .f32 (w0Prob sc m (S 20)) := by
    rw [pw_v661, pw_v660_0, f10, split_pair_fst]
    exact w0p_ex2 (hS 20 (by norm_num)) hsc
  have b10 : pw_v662 V = .float .f32 (w0Prob sc m (S 21)) := by
    rw [pw_v662, pw_v660_1, f10, split_pair_snd]
    exact w0p_ex2 (hS 21 (by norm_num)) hsc
  have jn10 : pw_v663 V =
      .pair (.float .f32 (w0Prob sc m (S 20))) (.float .f32 (w0Prob sc m (S 21))) := by
    rw [pw_v663, a10, b10]; rfl
  have d10 : pw_v664 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 11))
      (.float .f32 (w0Se (w0Po sc m S) 11)) := by
    exact w0p_add (by decide) (by rw [d9]; exact pairRead_pair (rd_float _) (rd_float _)) jn10
  have f11 : pw_v666 V = .pair (erealValue .f32 (S 22 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 23 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3288 = w0SumV (S 22) (S 23) := hV 11 (by norm_num)
    have l0 := hS 22 (by norm_num)
    have l1 := hS 23 (by norm_num)
    have hp : pairRead (V 3288) = some (.ok (S 22, S 23)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a11 : pw_v668 V = .float .f32 (w0Prob sc m (S 22)) := by
    rw [pw_v668, pw_v667_0, f11, split_pair_fst]
    exact w0p_ex2 (hS 22 (by norm_num)) hsc
  have b11 : pw_v669 V = .float .f32 (w0Prob sc m (S 23)) := by
    rw [pw_v669, pw_v667_1, f11, split_pair_snd]
    exact w0p_ex2 (hS 23 (by norm_num)) hsc
  have jn11 : pw_v670 V =
      .pair (.float .f32 (w0Prob sc m (S 22))) (.float .f32 (w0Prob sc m (S 23))) := by
    rw [pw_v670, a11, b11]; rfl
  have d11 : pw_v671 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 12))
      (.float .f32 (w0Se (w0Po sc m S) 12)) := by
    exact w0p_add (by decide) (by rw [d10]; exact pairRead_pair (rd_float _) (rd_float _)) jn11
  have f12 : pw_v673 V = .pair (erealValue .f32 (S 24 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 25 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3292 = w0SumV (S 24) (S 25) := hV 12 (by norm_num)
    have l0 := hS 24 (by norm_num)
    have l1 := hS 25 (by norm_num)
    have hp : pairRead (V 3292) = some (.ok (S 24, S 25)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a12 : pw_v675 V = .float .f32 (w0Prob sc m (S 24)) := by
    rw [pw_v675, pw_v674_0, f12, split_pair_fst]
    exact w0p_ex2 (hS 24 (by norm_num)) hsc
  have b12 : pw_v676 V = .float .f32 (w0Prob sc m (S 25)) := by
    rw [pw_v676, pw_v674_1, f12, split_pair_snd]
    exact w0p_ex2 (hS 25 (by norm_num)) hsc
  have jn12 : pw_v677 V =
      .pair (.float .f32 (w0Prob sc m (S 24))) (.float .f32 (w0Prob sc m (S 25))) := by
    rw [pw_v677, a12, b12]; rfl
  have d12 : pw_v678 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 13))
      (.float .f32 (w0Se (w0Po sc m S) 13)) := by
    exact w0p_add (by decide) (by rw [d11]; exact pairRead_pair (rd_float _) (rd_float _)) jn12
  have f13 : pw_v680 V = .pair (erealValue .f32 (S 26 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 27 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3296 = w0SumV (S 26) (S 27) := hV 13 (by norm_num)
    have l0 := hS 26 (by norm_num)
    have l1 := hS 27 (by norm_num)
    have hp : pairRead (V 3296) = some (.ok (S 26, S 27)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a13 : pw_v682 V = .float .f32 (w0Prob sc m (S 26)) := by
    rw [pw_v682, pw_v681_0, f13, split_pair_fst]
    exact w0p_ex2 (hS 26 (by norm_num)) hsc
  have b13 : pw_v683 V = .float .f32 (w0Prob sc m (S 27)) := by
    rw [pw_v683, pw_v681_1, f13, split_pair_snd]
    exact w0p_ex2 (hS 27 (by norm_num)) hsc
  have jn13 : pw_v684 V =
      .pair (.float .f32 (w0Prob sc m (S 26))) (.float .f32 (w0Prob sc m (S 27))) := by
    rw [pw_v684, a13, b13]; rfl
  have d13 : pw_v685 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 14))
      (.float .f32 (w0Se (w0Po sc m S) 14)) := by
    exact w0p_add (by decide) (by rw [d12]; exact pairRead_pair (rd_float _) (rd_float _)) jn13
  have f14 : pw_v687 V = .pair (erealValue .f32 (S 28 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 29 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3300 = w0SumV (S 28) (S 29) := hV 14 (by norm_num)
    have l0 := hS 28 (by norm_num)
    have l1 := hS 29 (by norm_num)
    have hp : pairRead (V 3300) = some (.ok (S 28, S 29)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a14 : pw_v689 V = .float .f32 (w0Prob sc m (S 28)) := by
    rw [pw_v689, pw_v688_0, f14, split_pair_fst]
    exact w0p_ex2 (hS 28 (by norm_num)) hsc
  have b14 : pw_v690 V = .float .f32 (w0Prob sc m (S 29)) := by
    rw [pw_v690, pw_v688_1, f14, split_pair_snd]
    exact w0p_ex2 (hS 29 (by norm_num)) hsc
  have jn14 : pw_v691 V =
      .pair (.float .f32 (w0Prob sc m (S 28))) (.float .f32 (w0Prob sc m (S 29))) := by
    rw [pw_v691, a14, b14]; rfl
  have d14 : pw_v692 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 15))
      (.float .f32 (w0Se (w0Po sc m S) 15)) := by
    exact w0p_add (by decide) (by rw [d13]; exact pairRead_pair (rd_float _) (rd_float _)) jn14
  have f15 : pw_v694 V = .pair (erealValue .f32 (S 30 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 31 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3304 = w0SumV (S 30) (S 31) := hV 15 (by norm_num)
    have l0 := hS 30 (by norm_num)
    have l1 := hS 31 (by norm_num)
    have hp : pairRead (V 3304) = some (.ok (S 30, S 31)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a15 : pw_v696 V = .float .f32 (w0Prob sc m (S 30)) := by
    rw [pw_v696, pw_v695_0, f15, split_pair_fst]
    exact w0p_ex2 (hS 30 (by norm_num)) hsc
  have b15 : pw_v697 V = .float .f32 (w0Prob sc m (S 31)) := by
    rw [pw_v697, pw_v695_1, f15, split_pair_snd]
    exact w0p_ex2 (hS 31 (by norm_num)) hsc
  have jn15 : pw_v698 V =
      .pair (.float .f32 (w0Prob sc m (S 30))) (.float .f32 (w0Prob sc m (S 31))) := by
    rw [pw_v698, a15, b15]; rfl
  have d15 : pw_v699 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 16))
      (.float .f32 (w0Se (w0Po sc m S) 16)) := by
    exact w0p_add (by decide) (by rw [d14]; exact pairRead_pair (rd_float _) (rd_float _)) jn15
  have s16 := d15
  have v702 : pw_v702 V = .float .f32 (w0Se (w0Pe sc m S) 16 +
      w0Se (w0Po sc m S) 16) := by
    have h0 : pw_v700_0 V = .float .f32 (w0Se (w0Pe sc m S) 16) := by
      rw [pw_v700_0, s16, split_pair_fst]
    have h1 : pw_v700_1 V = .float .f32 (w0Se (w0Po sc m S) 16) := by
      rw [pw_v700_1, s16, split_pair_snd]
    simp only [pw_v702, h0, h1]
    rw [addE_reads (readEReal_float _) (readEReal_float _) (V5.Step.addEReal_coe _ _),
      erealValue_f32]
    rfl
  have v703 : Rd (pw_v703 V) ((l * al + (w0Se (w0Pe sc m S) 16 +
      w0Se (w0Po sc m S) 16) : ℝ) : EReal) := by
    have e : fF (floatE (fmaI .rn true)) [.reg 2955, .reg 2951, .reg 1198]
        [V 2955, V 2951, pw_v702 V] = floatE (fmaI .rn true) [V 2955, V 2951, pw_v702 V] := by
      simp [fF, fOpnd, lk, regsOf, regOf, List.lookup]
    simp only [pw_v703, e]
    rw [fmaE_reads h2955 h2951 (by rw [v702]; exact readEReal_float _)
      (by rw [V5.Step.mulEReal_coe]; exact V5.Step.addEReal_coe _ _), erealValue_f32]
    exact rd_float _
  have e703 : floatE (fmaI .rn true) [V 2955, V 2951, pw_v702 V] =
      .ok (erealValue .f32 ((l * al + (w0Se (w0Pe sc m S) 16 + w0Se (w0Po sc m S) 16) : ℝ))) := by
    rw [fmaE_reads h2955 h2951 (by rw [v702]; exact readEReal_float _)
      (by rw [V5.Step.mulEReal_coe]; exact V5.Step.addEReal_coe _ _)]
  have e703' : fF (floatE (fmaI .rn true)) [.reg 2955, .reg 2951, .reg 1198]
      [V 2955, V 2951, pw_v702 V] =
      .ok (erealValue .f32 ((l * al + (w0Se (w0Pe sc m S) 16 + w0Se (w0Po sc m S) 16) : ℝ))) := by
    have e : fF (floatE (fmaI .rn true)) [.reg 2955, .reg 2951, .reg 1198]
        [V 2955, V 2951, pw_v702 V] = floatE (fmaI .rn true) [V 2955, V 2951, pw_v702 V] := by
      simp [fF, fOpnd, lk, regsOf, regOf, List.lookup]
    exact e.trans e703
  simp only [pw_items1, windowCond]
  exact ⟨upk_cond f4 (erealValue_bytes _) (erealValue_bytes _),
      cond_of_okVal a4 (by intro h; cases h),
      cond_of_okVal b4 (by intro h; cases h),
      And.intro (fl_bytes a4) (fl_bytes b4),
      cond_of_okVal d4 (by intro h; cases h),
      bf_cond b4 a4,
      cond_of_okVal f5 (by intro h; cases h),
      upk_cond f5 (erealValue_bytes _) (erealValue_bytes _),
      cond_of_okVal a5 (by intro h; cases h),
      cond_of_okVal b5 (by intro h; cases h),
      And.intro (fl_bytes a5) (fl_bytes b5),
      cond_of_okVal d5 (by intro h; cases h),
      bf_cond b5 a5,
      cond_of_okVal f6 (by intro h; cases h),
      upk_cond f6 (erealValue_bytes _) (erealValue_bytes _),
      cond_of_okVal a6 (by intro h; cases h),
      cond_of_okVal b6 (by intro h; cases h),
      And.intro (fl_bytes a6) (fl_bytes b6),
      cond_of_okVal d6 (by intro h; cases h),
      bf_cond b6 a6,
      cond_of_okVal f7 (by intro h; cases h),
      upk_cond f7 (erealValue_bytes _) (erealValue_bytes _),
      cond_of_okVal a7 (by intro h; cases h),
      cond_of_okVal b7 (by intro h; cases h),
      And.intro (fl_bytes a7) (fl_bytes b7),
      cond_of_okVal d7 (by intro h; cases h),
      bf_cond b7 a7,
      cond_of_okVal f8 (by intro h; cases h),
      upk_cond f8 (erealValue_bytes _) (erealValue_bytes _),
      cond_of_okVal a8 (by intro h; cases h),
      cond_of_okVal b8 (by intro h; cases h),
      And.intro (fl_bytes a8) (fl_bytes b8),
      trivial⟩

/-- The condition of piece 2 of the P block. -/
theorem pw_cond2_of_reads (V : Nat → Value) (S : Nat → EReal) (sc m l al : ℝ) (hsc : 0 < sc)
    (hS : ∀ c < 32, ScoreLane (S c))
    (hV : ∀ j < 16, V (w0SumReg j) = w0SumV (S (2 * j)) (S (2 * j + 1)))
    (h3243 : pairRead (V 3243) = some (.ok ((sc : EReal), (sc : EReal))))
    (h2950 : Rd (V 2950) (m : EReal)) (h2951 : readEReal .f32 (V 2951) = some (.ok (al : EReal)))
    (h2955 : readEReal .f32 (V 2955) = some (.ok (l : EReal))) :
    windowCond (lookupD (pw_facts2 V)) pw_items2 := by
  have hn0 := w0p_neg h2950
  have hn1 : pw_v586 V = .float .f32 (-m) := hn0
  have hn : pw_v587 V = .pair (.float .f32 (-m)) (.float .f32 (-m)) := by
    have := w0p_neg h2950
    simp only [pw_v587, pw_v586]
    rw [this]; rfl
  have hc : pairRead (pw_v587 V) = some (.ok (((-m : ℝ) : EReal), ((-m : ℝ) : EReal))) := by
    rw [hn]; exact pairRead_pair (rd_float _) (rd_float _)
  have h0 : pw_v593 V = .bits 64 0 := rfl
  have f0 : pw_v588 V = .pair (erealValue .f32 (S 0 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 1 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3242 = w0SumV (S 0) (S 1) := hV 0 (by norm_num)
    have l0 := hS 0 (by norm_num)
    have l1 := hS 1 (by norm_num)
    have hp : pairRead (V 3242) = some (.ok (S 0, S 1)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a0 : pw_v590 V = .float .f32 (w0Prob sc m (S 0)) := by
    rw [pw_v590, pw_v589_0, f0, split_pair_fst]
    exact w0p_ex2 (hS 0 (by norm_num)) hsc
  have b0 : pw_v591 V = .float .f32 (w0Prob sc m (S 1)) := by
    rw [pw_v591, pw_v589_1, f0, split_pair_snd]
    exact w0p_ex2 (hS 1 (by norm_num)) hsc
  have jn0 : pw_v592 V =
      .pair (.float .f32 (w0Prob sc m (S 0))) (.float .f32 (w0Prob sc m (S 1))) := by
    rw [pw_v592, a0, b0]; rfl
  have d0 : pw_v594 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 1))
      (.float .f32 (w0Se (w0Po sc m S) 1)) := by
    have := w0p_add (r1 := 3244) (r2 := 3245) (by decide) (va := pw_v593 V) (vb := pw_v592 V)
      (a := 0) (b := 0) (by rw [h0]; exact pairRead_zero) jn0
    simp only [pw_v594]
    simpa [w0Se, w0Pe, w0Po] using this
  have f1 : pw_v596 V = .pair (erealValue .f32 (S 2 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 3 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3247 = w0SumV (S 2) (S 3) := hV 1 (by norm_num)
    have l0 := hS 2 (by norm_num)
    have l1 := hS 3 (by norm_num)
    have hp : pairRead (V 3247) = some (.ok (S 2, S 3)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a1 : pw_v598 V = .float .f32 (w0Prob sc m (S 2)) := by
    rw [pw_v598, pw_v597_0, f1, split_pair_fst]
    exact w0p_ex2 (hS 2 (by norm_num)) hsc
  have b1 : pw_v599 V = .float .f32 (w0Prob sc m (S 3)) := by
    rw [pw_v599, pw_v597_1, f1, split_pair_snd]
    exact w0p_ex2 (hS 3 (by norm_num)) hsc
  have jn1 : pw_v600 V =
      .pair (.float .f32 (w0Prob sc m (S 2))) (.float .f32 (w0Prob sc m (S 3))) := by
    rw [pw_v600, a1, b1]; rfl
  have d1 : pw_v601 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 2))
      (.float .f32 (w0Se (w0Po sc m S) 2)) := by
    exact w0p_add (by decide) (by rw [d0]; exact pairRead_pair (rd_float _) (rd_float _)) jn1
  have f2 : pw_v603 V = .pair (erealValue .f32 (S 4 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 5 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3252 = w0SumV (S 4) (S 5) := hV 2 (by norm_num)
    have l0 := hS 4 (by norm_num)
    have l1 := hS 5 (by norm_num)
    have hp : pairRead (V 3252) = some (.ok (S 4, S 5)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a2 : pw_v605 V = .float .f32 (w0Prob sc m (S 4)) := by
    rw [pw_v605, pw_v604_0, f2, split_pair_fst]
    exact w0p_ex2 (hS 4 (by norm_num)) hsc
  have b2 : pw_v606 V = .float .f32 (w0Prob sc m (S 5)) := by
    rw [pw_v606, pw_v604_1, f2, split_pair_snd]
    exact w0p_ex2 (hS 5 (by norm_num)) hsc
  have jn2 : pw_v607 V =
      .pair (.float .f32 (w0Prob sc m (S 4))) (.float .f32 (w0Prob sc m (S 5))) := by
    rw [pw_v607, a2, b2]; rfl
  have d2 : pw_v608 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 3))
      (.float .f32 (w0Se (w0Po sc m S) 3)) := by
    exact w0p_add (by decide) (by rw [d1]; exact pairRead_pair (rd_float _) (rd_float _)) jn2
  have f3 : pw_v610 V = .pair (erealValue .f32 (S 6 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 7 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3256 = w0SumV (S 6) (S 7) := hV 3 (by norm_num)
    have l0 := hS 6 (by norm_num)
    have l1 := hS 7 (by norm_num)
    have hp : pairRead (V 3256) = some (.ok (S 6, S 7)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a3 : pw_v612 V = .float .f32 (w0Prob sc m (S 6)) := by
    rw [pw_v612, pw_v611_0, f3, split_pair_fst]
    exact w0p_ex2 (hS 6 (by norm_num)) hsc
  have b3 : pw_v613 V = .float .f32 (w0Prob sc m (S 7)) := by
    rw [pw_v613, pw_v611_1, f3, split_pair_snd]
    exact w0p_ex2 (hS 7 (by norm_num)) hsc
  have jn3 : pw_v614 V =
      .pair (.float .f32 (w0Prob sc m (S 6))) (.float .f32 (w0Prob sc m (S 7))) := by
    rw [pw_v614, a3, b3]; rfl
  have d3 : pw_v615 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 4))
      (.float .f32 (w0Se (w0Po sc m S) 4)) := by
    exact w0p_add (by decide) (by rw [d2]; exact pairRead_pair (rd_float _) (rd_float _)) jn3
  have f4 : pw_v617 V = .pair (erealValue .f32 (S 8 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 9 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3260 = w0SumV (S 8) (S 9) := hV 4 (by norm_num)
    have l0 := hS 8 (by norm_num)
    have l1 := hS 9 (by norm_num)
    have hp : pairRead (V 3260) = some (.ok (S 8, S 9)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a4 : pw_v619 V = .float .f32 (w0Prob sc m (S 8)) := by
    rw [pw_v619, pw_v618_0, f4, split_pair_fst]
    exact w0p_ex2 (hS 8 (by norm_num)) hsc
  have b4 : pw_v620 V = .float .f32 (w0Prob sc m (S 9)) := by
    rw [pw_v620, pw_v618_1, f4, split_pair_snd]
    exact w0p_ex2 (hS 9 (by norm_num)) hsc
  have jn4 : pw_v621 V =
      .pair (.float .f32 (w0Prob sc m (S 8))) (.float .f32 (w0Prob sc m (S 9))) := by
    rw [pw_v621, a4, b4]; rfl
  have d4 : pw_v622 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 5))
      (.float .f32 (w0Se (w0Po sc m S) 5)) := by
    exact w0p_add (by decide) (by rw [d3]; exact pairRead_pair (rd_float _) (rd_float _)) jn4
  have f5 : pw_v624 V = .pair (erealValue .f32 (S 10 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 11 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3264 = w0SumV (S 10) (S 11) := hV 5 (by norm_num)
    have l0 := hS 10 (by norm_num)
    have l1 := hS 11 (by norm_num)
    have hp : pairRead (V 3264) = some (.ok (S 10, S 11)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a5 : pw_v626 V = .float .f32 (w0Prob sc m (S 10)) := by
    rw [pw_v626, pw_v625_0, f5, split_pair_fst]
    exact w0p_ex2 (hS 10 (by norm_num)) hsc
  have b5 : pw_v627 V = .float .f32 (w0Prob sc m (S 11)) := by
    rw [pw_v627, pw_v625_1, f5, split_pair_snd]
    exact w0p_ex2 (hS 11 (by norm_num)) hsc
  have jn5 : pw_v628 V =
      .pair (.float .f32 (w0Prob sc m (S 10))) (.float .f32 (w0Prob sc m (S 11))) := by
    rw [pw_v628, a5, b5]; rfl
  have d5 : pw_v629 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 6))
      (.float .f32 (w0Se (w0Po sc m S) 6)) := by
    exact w0p_add (by decide) (by rw [d4]; exact pairRead_pair (rd_float _) (rd_float _)) jn5
  have f6 : pw_v631 V = .pair (erealValue .f32 (S 12 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 13 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3268 = w0SumV (S 12) (S 13) := hV 6 (by norm_num)
    have l0 := hS 12 (by norm_num)
    have l1 := hS 13 (by norm_num)
    have hp : pairRead (V 3268) = some (.ok (S 12, S 13)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a6 : pw_v633 V = .float .f32 (w0Prob sc m (S 12)) := by
    rw [pw_v633, pw_v632_0, f6, split_pair_fst]
    exact w0p_ex2 (hS 12 (by norm_num)) hsc
  have b6 : pw_v634 V = .float .f32 (w0Prob sc m (S 13)) := by
    rw [pw_v634, pw_v632_1, f6, split_pair_snd]
    exact w0p_ex2 (hS 13 (by norm_num)) hsc
  have jn6 : pw_v635 V =
      .pair (.float .f32 (w0Prob sc m (S 12))) (.float .f32 (w0Prob sc m (S 13))) := by
    rw [pw_v635, a6, b6]; rfl
  have d6 : pw_v636 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 7))
      (.float .f32 (w0Se (w0Po sc m S) 7)) := by
    exact w0p_add (by decide) (by rw [d5]; exact pairRead_pair (rd_float _) (rd_float _)) jn6
  have f7 : pw_v638 V = .pair (erealValue .f32 (S 14 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 15 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3272 = w0SumV (S 14) (S 15) := hV 7 (by norm_num)
    have l0 := hS 14 (by norm_num)
    have l1 := hS 15 (by norm_num)
    have hp : pairRead (V 3272) = some (.ok (S 14, S 15)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a7 : pw_v640 V = .float .f32 (w0Prob sc m (S 14)) := by
    rw [pw_v640, pw_v639_0, f7, split_pair_fst]
    exact w0p_ex2 (hS 14 (by norm_num)) hsc
  have b7 : pw_v641 V = .float .f32 (w0Prob sc m (S 15)) := by
    rw [pw_v641, pw_v639_1, f7, split_pair_snd]
    exact w0p_ex2 (hS 15 (by norm_num)) hsc
  have jn7 : pw_v642 V =
      .pair (.float .f32 (w0Prob sc m (S 14))) (.float .f32 (w0Prob sc m (S 15))) := by
    rw [pw_v642, a7, b7]; rfl
  have d7 : pw_v643 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 8))
      (.float .f32 (w0Se (w0Po sc m S) 8)) := by
    exact w0p_add (by decide) (by rw [d6]; exact pairRead_pair (rd_float _) (rd_float _)) jn7
  have f8 : pw_v645 V = .pair (erealValue .f32 (S 16 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 17 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3276 = w0SumV (S 16) (S 17) := hV 8 (by norm_num)
    have l0 := hS 16 (by norm_num)
    have l1 := hS 17 (by norm_num)
    have hp : pairRead (V 3276) = some (.ok (S 16, S 17)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a8 : pw_v647 V = .float .f32 (w0Prob sc m (S 16)) := by
    rw [pw_v647, pw_v646_0, f8, split_pair_fst]
    exact w0p_ex2 (hS 16 (by norm_num)) hsc
  have b8 : pw_v648 V = .float .f32 (w0Prob sc m (S 17)) := by
    rw [pw_v648, pw_v646_1, f8, split_pair_snd]
    exact w0p_ex2 (hS 17 (by norm_num)) hsc
  have jn8 : pw_v649 V =
      .pair (.float .f32 (w0Prob sc m (S 16))) (.float .f32 (w0Prob sc m (S 17))) := by
    rw [pw_v649, a8, b8]; rfl
  have d8 : pw_v650 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 9))
      (.float .f32 (w0Se (w0Po sc m S) 9)) := by
    exact w0p_add (by decide) (by rw [d7]; exact pairRead_pair (rd_float _) (rd_float _)) jn8
  have f9 : pw_v652 V = .pair (erealValue .f32 (S 18 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 19 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3280 = w0SumV (S 18) (S 19) := hV 9 (by norm_num)
    have l0 := hS 18 (by norm_num)
    have l1 := hS 19 (by norm_num)
    have hp : pairRead (V 3280) = some (.ok (S 18, S 19)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a9 : pw_v654 V = .float .f32 (w0Prob sc m (S 18)) := by
    rw [pw_v654, pw_v653_0, f9, split_pair_fst]
    exact w0p_ex2 (hS 18 (by norm_num)) hsc
  have b9 : pw_v655 V = .float .f32 (w0Prob sc m (S 19)) := by
    rw [pw_v655, pw_v653_1, f9, split_pair_snd]
    exact w0p_ex2 (hS 19 (by norm_num)) hsc
  have jn9 : pw_v656 V =
      .pair (.float .f32 (w0Prob sc m (S 18))) (.float .f32 (w0Prob sc m (S 19))) := by
    rw [pw_v656, a9, b9]; rfl
  have d9 : pw_v657 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 10))
      (.float .f32 (w0Se (w0Po sc m S) 10)) := by
    exact w0p_add (by decide) (by rw [d8]; exact pairRead_pair (rd_float _) (rd_float _)) jn9
  have f10 : pw_v659 V = .pair (erealValue .f32 (S 20 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 21 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3284 = w0SumV (S 20) (S 21) := hV 10 (by norm_num)
    have l0 := hS 20 (by norm_num)
    have l1 := hS 21 (by norm_num)
    have hp : pairRead (V 3284) = some (.ok (S 20, S 21)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a10 : pw_v661 V = .float .f32 (w0Prob sc m (S 20)) := by
    rw [pw_v661, pw_v660_0, f10, split_pair_fst]
    exact w0p_ex2 (hS 20 (by norm_num)) hsc
  have b10 : pw_v662 V = .float .f32 (w0Prob sc m (S 21)) := by
    rw [pw_v662, pw_v660_1, f10, split_pair_snd]
    exact w0p_ex2 (hS 21 (by norm_num)) hsc
  have jn10 : pw_v663 V =
      .pair (.float .f32 (w0Prob sc m (S 20))) (.float .f32 (w0Prob sc m (S 21))) := by
    rw [pw_v663, a10, b10]; rfl
  have d10 : pw_v664 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 11))
      (.float .f32 (w0Se (w0Po sc m S) 11)) := by
    exact w0p_add (by decide) (by rw [d9]; exact pairRead_pair (rd_float _) (rd_float _)) jn10
  have f11 : pw_v666 V = .pair (erealValue .f32 (S 22 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 23 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3288 = w0SumV (S 22) (S 23) := hV 11 (by norm_num)
    have l0 := hS 22 (by norm_num)
    have l1 := hS 23 (by norm_num)
    have hp : pairRead (V 3288) = some (.ok (S 22, S 23)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a11 : pw_v668 V = .float .f32 (w0Prob sc m (S 22)) := by
    rw [pw_v668, pw_v667_0, f11, split_pair_fst]
    exact w0p_ex2 (hS 22 (by norm_num)) hsc
  have b11 : pw_v669 V = .float .f32 (w0Prob sc m (S 23)) := by
    rw [pw_v669, pw_v667_1, f11, split_pair_snd]
    exact w0p_ex2 (hS 23 (by norm_num)) hsc
  have jn11 : pw_v670 V =
      .pair (.float .f32 (w0Prob sc m (S 22))) (.float .f32 (w0Prob sc m (S 23))) := by
    rw [pw_v670, a11, b11]; rfl
  have d11 : pw_v671 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 12))
      (.float .f32 (w0Se (w0Po sc m S) 12)) := by
    exact w0p_add (by decide) (by rw [d10]; exact pairRead_pair (rd_float _) (rd_float _)) jn11
  have f12 : pw_v673 V = .pair (erealValue .f32 (S 24 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 25 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3292 = w0SumV (S 24) (S 25) := hV 12 (by norm_num)
    have l0 := hS 24 (by norm_num)
    have l1 := hS 25 (by norm_num)
    have hp : pairRead (V 3292) = some (.ok (S 24, S 25)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a12 : pw_v675 V = .float .f32 (w0Prob sc m (S 24)) := by
    rw [pw_v675, pw_v674_0, f12, split_pair_fst]
    exact w0p_ex2 (hS 24 (by norm_num)) hsc
  have b12 : pw_v676 V = .float .f32 (w0Prob sc m (S 25)) := by
    rw [pw_v676, pw_v674_1, f12, split_pair_snd]
    exact w0p_ex2 (hS 25 (by norm_num)) hsc
  have jn12 : pw_v677 V =
      .pair (.float .f32 (w0Prob sc m (S 24))) (.float .f32 (w0Prob sc m (S 25))) := by
    rw [pw_v677, a12, b12]; rfl
  have d12 : pw_v678 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 13))
      (.float .f32 (w0Se (w0Po sc m S) 13)) := by
    exact w0p_add (by decide) (by rw [d11]; exact pairRead_pair (rd_float _) (rd_float _)) jn12
  have f13 : pw_v680 V = .pair (erealValue .f32 (S 26 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 27 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3296 = w0SumV (S 26) (S 27) := hV 13 (by norm_num)
    have l0 := hS 26 (by norm_num)
    have l1 := hS 27 (by norm_num)
    have hp : pairRead (V 3296) = some (.ok (S 26, S 27)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a13 : pw_v682 V = .float .f32 (w0Prob sc m (S 26)) := by
    rw [pw_v682, pw_v681_0, f13, split_pair_fst]
    exact w0p_ex2 (hS 26 (by norm_num)) hsc
  have b13 : pw_v683 V = .float .f32 (w0Prob sc m (S 27)) := by
    rw [pw_v683, pw_v681_1, f13, split_pair_snd]
    exact w0p_ex2 (hS 27 (by norm_num)) hsc
  have jn13 : pw_v684 V =
      .pair (.float .f32 (w0Prob sc m (S 26))) (.float .f32 (w0Prob sc m (S 27))) := by
    rw [pw_v684, a13, b13]; rfl
  have d13 : pw_v685 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 14))
      (.float .f32 (w0Se (w0Po sc m S) 14)) := by
    exact w0p_add (by decide) (by rw [d12]; exact pairRead_pair (rd_float _) (rd_float _)) jn13
  have f14 : pw_v687 V = .pair (erealValue .f32 (S 28 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 29 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3300 = w0SumV (S 28) (S 29) := hV 14 (by norm_num)
    have l0 := hS 28 (by norm_num)
    have l1 := hS 29 (by norm_num)
    have hp : pairRead (V 3300) = some (.ok (S 28, S 29)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a14 : pw_v689 V = .float .f32 (w0Prob sc m (S 28)) := by
    rw [pw_v689, pw_v688_0, f14, split_pair_fst]
    exact w0p_ex2 (hS 28 (by norm_num)) hsc
  have b14 : pw_v690 V = .float .f32 (w0Prob sc m (S 29)) := by
    rw [pw_v690, pw_v688_1, f14, split_pair_snd]
    exact w0p_ex2 (hS 29 (by norm_num)) hsc
  have jn14 : pw_v691 V =
      .pair (.float .f32 (w0Prob sc m (S 28))) (.float .f32 (w0Prob sc m (S 29))) := by
    rw [pw_v691, a14, b14]; rfl
  have d14 : pw_v692 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 15))
      (.float .f32 (w0Se (w0Po sc m S) 15)) := by
    exact w0p_add (by decide) (by rw [d13]; exact pairRead_pair (rd_float _) (rd_float _)) jn14
  have f15 : pw_v694 V = .pair (erealValue .f32 (S 30 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 31 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3304 = w0SumV (S 30) (S 31) := hV 15 (by norm_num)
    have l0 := hS 30 (by norm_num)
    have l1 := hS 31 (by norm_num)
    have hp : pairRead (V 3304) = some (.ok (S 30, S 31)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a15 : pw_v696 V = .float .f32 (w0Prob sc m (S 30)) := by
    rw [pw_v696, pw_v695_0, f15, split_pair_fst]
    exact w0p_ex2 (hS 30 (by norm_num)) hsc
  have b15 : pw_v697 V = .float .f32 (w0Prob sc m (S 31)) := by
    rw [pw_v697, pw_v695_1, f15, split_pair_snd]
    exact w0p_ex2 (hS 31 (by norm_num)) hsc
  have jn15 : pw_v698 V =
      .pair (.float .f32 (w0Prob sc m (S 30))) (.float .f32 (w0Prob sc m (S 31))) := by
    rw [pw_v698, a15, b15]; rfl
  have d15 : pw_v699 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 16))
      (.float .f32 (w0Se (w0Po sc m S) 16)) := by
    exact w0p_add (by decide) (by rw [d14]; exact pairRead_pair (rd_float _) (rd_float _)) jn15
  have s16 := d15
  have v702 : pw_v702 V = .float .f32 (w0Se (w0Pe sc m S) 16 +
      w0Se (w0Po sc m S) 16) := by
    have h0 : pw_v700_0 V = .float .f32 (w0Se (w0Pe sc m S) 16) := by
      rw [pw_v700_0, s16, split_pair_fst]
    have h1 : pw_v700_1 V = .float .f32 (w0Se (w0Po sc m S) 16) := by
      rw [pw_v700_1, s16, split_pair_snd]
    simp only [pw_v702, h0, h1]
    rw [addE_reads (readEReal_float _) (readEReal_float _) (V5.Step.addEReal_coe _ _),
      erealValue_f32]
    rfl
  have v703 : Rd (pw_v703 V) ((l * al + (w0Se (w0Pe sc m S) 16 +
      w0Se (w0Po sc m S) 16) : ℝ) : EReal) := by
    have e : fF (floatE (fmaI .rn true)) [.reg 2955, .reg 2951, .reg 1198]
        [V 2955, V 2951, pw_v702 V] = floatE (fmaI .rn true) [V 2955, V 2951, pw_v702 V] := by
      simp [fF, fOpnd, lk, regsOf, regOf, List.lookup]
    simp only [pw_v703, e]
    rw [fmaE_reads h2955 h2951 (by rw [v702]; exact readEReal_float _)
      (by rw [V5.Step.mulEReal_coe]; exact V5.Step.addEReal_coe _ _), erealValue_f32]
    exact rd_float _
  have e703 : floatE (fmaI .rn true) [V 2955, V 2951, pw_v702 V] =
      .ok (erealValue .f32 ((l * al + (w0Se (w0Pe sc m S) 16 + w0Se (w0Po sc m S) 16) : ℝ))) := by
    rw [fmaE_reads h2955 h2951 (by rw [v702]; exact readEReal_float _)
      (by rw [V5.Step.mulEReal_coe]; exact V5.Step.addEReal_coe _ _)]
  have e703' : fF (floatE (fmaI .rn true)) [.reg 2955, .reg 2951, .reg 1198]
      [V 2955, V 2951, pw_v702 V] =
      .ok (erealValue .f32 ((l * al + (w0Se (w0Pe sc m S) 16 + w0Se (w0Po sc m S) 16) : ℝ))) := by
    have e : fF (floatE (fmaI .rn true)) [.reg 2955, .reg 2951, .reg 1198]
        [V 2955, V 2951, pw_v702 V] = floatE (fmaI .rn true) [V 2955, V 2951, pw_v702 V] := by
      simp [fF, fOpnd, lk, regsOf, regOf, List.lookup]
    exact e.trans e703
  simp only [pw_items2, windowCond]
  exact ⟨cond_of_okVal d8 (by intro h; cases h),
      bf_cond b8 a8,
      cond_of_okVal f9 (by intro h; cases h),
      upk_cond f9 (erealValue_bytes _) (erealValue_bytes _),
      cond_of_okVal a9 (by intro h; cases h),
      cond_of_okVal b9 (by intro h; cases h),
      And.intro (fl_bytes a9) (fl_bytes b9),
      cond_of_okVal d9 (by intro h; cases h),
      bf_cond b9 a9,
      cond_of_okVal f10 (by intro h; cases h),
      upk_cond f10 (erealValue_bytes _) (erealValue_bytes _),
      cond_of_okVal a10 (by intro h; cases h),
      cond_of_okVal b10 (by intro h; cases h),
      And.intro (fl_bytes a10) (fl_bytes b10),
      cond_of_okVal d10 (by intro h; cases h),
      bf_cond b10 a10,
      cond_of_okVal f11 (by intro h; cases h),
      upk_cond f11 (erealValue_bytes _) (erealValue_bytes _),
      cond_of_okVal a11 (by intro h; cases h),
      cond_of_okVal b11 (by intro h; cases h),
      And.intro (fl_bytes a11) (fl_bytes b11),
      cond_of_okVal d11 (by intro h; cases h),
      bf_cond b11 a11,
      cond_of_okVal f12 (by intro h; cases h),
      upk_cond f12 (erealValue_bytes _) (erealValue_bytes _),
      cond_of_okVal a12 (by intro h; cases h),
      cond_of_okVal b12 (by intro h; cases h),
      And.intro (fl_bytes a12) (fl_bytes b12),
      cond_of_okVal d12 (by intro h; cases h),
      bf_cond b12 a12,
      cond_of_okVal f13 (by intro h; cases h),
      upk_cond f13 (erealValue_bytes _) (erealValue_bytes _),
      trivial⟩

/-- The condition of piece 3 of the P block. -/
theorem pw_cond3_of_reads (V : Nat → Value) (S : Nat → EReal) (sc m l al : ℝ) (hsc : 0 < sc)
    (hS : ∀ c < 32, ScoreLane (S c))
    (hV : ∀ j < 16, V (w0SumReg j) = w0SumV (S (2 * j)) (S (2 * j + 1)))
    (h3243 : pairRead (V 3243) = some (.ok ((sc : EReal), (sc : EReal))))
    (h2950 : Rd (V 2950) (m : EReal)) (h2951 : readEReal .f32 (V 2951) = some (.ok (al : EReal)))
    (h2955 : readEReal .f32 (V 2955) = some (.ok (l : EReal))) :
    windowCond (lookupD (pw_facts3 V)) pw_items3 := by
  have hn0 := w0p_neg h2950
  have hn1 : pw_v586 V = .float .f32 (-m) := hn0
  have hn : pw_v587 V = .pair (.float .f32 (-m)) (.float .f32 (-m)) := by
    have := w0p_neg h2950
    simp only [pw_v587, pw_v586]
    rw [this]; rfl
  have hc : pairRead (pw_v587 V) = some (.ok (((-m : ℝ) : EReal), ((-m : ℝ) : EReal))) := by
    rw [hn]; exact pairRead_pair (rd_float _) (rd_float _)
  have h0 : pw_v593 V = .bits 64 0 := rfl
  have f0 : pw_v588 V = .pair (erealValue .f32 (S 0 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 1 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3242 = w0SumV (S 0) (S 1) := hV 0 (by norm_num)
    have l0 := hS 0 (by norm_num)
    have l1 := hS 1 (by norm_num)
    have hp : pairRead (V 3242) = some (.ok (S 0, S 1)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a0 : pw_v590 V = .float .f32 (w0Prob sc m (S 0)) := by
    rw [pw_v590, pw_v589_0, f0, split_pair_fst]
    exact w0p_ex2 (hS 0 (by norm_num)) hsc
  have b0 : pw_v591 V = .float .f32 (w0Prob sc m (S 1)) := by
    rw [pw_v591, pw_v589_1, f0, split_pair_snd]
    exact w0p_ex2 (hS 1 (by norm_num)) hsc
  have jn0 : pw_v592 V =
      .pair (.float .f32 (w0Prob sc m (S 0))) (.float .f32 (w0Prob sc m (S 1))) := by
    rw [pw_v592, a0, b0]; rfl
  have d0 : pw_v594 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 1))
      (.float .f32 (w0Se (w0Po sc m S) 1)) := by
    have := w0p_add (r1 := 3244) (r2 := 3245) (by decide) (va := pw_v593 V) (vb := pw_v592 V)
      (a := 0) (b := 0) (by rw [h0]; exact pairRead_zero) jn0
    simp only [pw_v594]
    simpa [w0Se, w0Pe, w0Po] using this
  have f1 : pw_v596 V = .pair (erealValue .f32 (S 2 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 3 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3247 = w0SumV (S 2) (S 3) := hV 1 (by norm_num)
    have l0 := hS 2 (by norm_num)
    have l1 := hS 3 (by norm_num)
    have hp : pairRead (V 3247) = some (.ok (S 2, S 3)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a1 : pw_v598 V = .float .f32 (w0Prob sc m (S 2)) := by
    rw [pw_v598, pw_v597_0, f1, split_pair_fst]
    exact w0p_ex2 (hS 2 (by norm_num)) hsc
  have b1 : pw_v599 V = .float .f32 (w0Prob sc m (S 3)) := by
    rw [pw_v599, pw_v597_1, f1, split_pair_snd]
    exact w0p_ex2 (hS 3 (by norm_num)) hsc
  have jn1 : pw_v600 V =
      .pair (.float .f32 (w0Prob sc m (S 2))) (.float .f32 (w0Prob sc m (S 3))) := by
    rw [pw_v600, a1, b1]; rfl
  have d1 : pw_v601 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 2))
      (.float .f32 (w0Se (w0Po sc m S) 2)) := by
    exact w0p_add (by decide) (by rw [d0]; exact pairRead_pair (rd_float _) (rd_float _)) jn1
  have f2 : pw_v603 V = .pair (erealValue .f32 (S 4 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 5 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3252 = w0SumV (S 4) (S 5) := hV 2 (by norm_num)
    have l0 := hS 4 (by norm_num)
    have l1 := hS 5 (by norm_num)
    have hp : pairRead (V 3252) = some (.ok (S 4, S 5)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a2 : pw_v605 V = .float .f32 (w0Prob sc m (S 4)) := by
    rw [pw_v605, pw_v604_0, f2, split_pair_fst]
    exact w0p_ex2 (hS 4 (by norm_num)) hsc
  have b2 : pw_v606 V = .float .f32 (w0Prob sc m (S 5)) := by
    rw [pw_v606, pw_v604_1, f2, split_pair_snd]
    exact w0p_ex2 (hS 5 (by norm_num)) hsc
  have jn2 : pw_v607 V =
      .pair (.float .f32 (w0Prob sc m (S 4))) (.float .f32 (w0Prob sc m (S 5))) := by
    rw [pw_v607, a2, b2]; rfl
  have d2 : pw_v608 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 3))
      (.float .f32 (w0Se (w0Po sc m S) 3)) := by
    exact w0p_add (by decide) (by rw [d1]; exact pairRead_pair (rd_float _) (rd_float _)) jn2
  have f3 : pw_v610 V = .pair (erealValue .f32 (S 6 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 7 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3256 = w0SumV (S 6) (S 7) := hV 3 (by norm_num)
    have l0 := hS 6 (by norm_num)
    have l1 := hS 7 (by norm_num)
    have hp : pairRead (V 3256) = some (.ok (S 6, S 7)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a3 : pw_v612 V = .float .f32 (w0Prob sc m (S 6)) := by
    rw [pw_v612, pw_v611_0, f3, split_pair_fst]
    exact w0p_ex2 (hS 6 (by norm_num)) hsc
  have b3 : pw_v613 V = .float .f32 (w0Prob sc m (S 7)) := by
    rw [pw_v613, pw_v611_1, f3, split_pair_snd]
    exact w0p_ex2 (hS 7 (by norm_num)) hsc
  have jn3 : pw_v614 V =
      .pair (.float .f32 (w0Prob sc m (S 6))) (.float .f32 (w0Prob sc m (S 7))) := by
    rw [pw_v614, a3, b3]; rfl
  have d3 : pw_v615 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 4))
      (.float .f32 (w0Se (w0Po sc m S) 4)) := by
    exact w0p_add (by decide) (by rw [d2]; exact pairRead_pair (rd_float _) (rd_float _)) jn3
  have f4 : pw_v617 V = .pair (erealValue .f32 (S 8 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 9 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3260 = w0SumV (S 8) (S 9) := hV 4 (by norm_num)
    have l0 := hS 8 (by norm_num)
    have l1 := hS 9 (by norm_num)
    have hp : pairRead (V 3260) = some (.ok (S 8, S 9)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a4 : pw_v619 V = .float .f32 (w0Prob sc m (S 8)) := by
    rw [pw_v619, pw_v618_0, f4, split_pair_fst]
    exact w0p_ex2 (hS 8 (by norm_num)) hsc
  have b4 : pw_v620 V = .float .f32 (w0Prob sc m (S 9)) := by
    rw [pw_v620, pw_v618_1, f4, split_pair_snd]
    exact w0p_ex2 (hS 9 (by norm_num)) hsc
  have jn4 : pw_v621 V =
      .pair (.float .f32 (w0Prob sc m (S 8))) (.float .f32 (w0Prob sc m (S 9))) := by
    rw [pw_v621, a4, b4]; rfl
  have d4 : pw_v622 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 5))
      (.float .f32 (w0Se (w0Po sc m S) 5)) := by
    exact w0p_add (by decide) (by rw [d3]; exact pairRead_pair (rd_float _) (rd_float _)) jn4
  have f5 : pw_v624 V = .pair (erealValue .f32 (S 10 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 11 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3264 = w0SumV (S 10) (S 11) := hV 5 (by norm_num)
    have l0 := hS 10 (by norm_num)
    have l1 := hS 11 (by norm_num)
    have hp : pairRead (V 3264) = some (.ok (S 10, S 11)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a5 : pw_v626 V = .float .f32 (w0Prob sc m (S 10)) := by
    rw [pw_v626, pw_v625_0, f5, split_pair_fst]
    exact w0p_ex2 (hS 10 (by norm_num)) hsc
  have b5 : pw_v627 V = .float .f32 (w0Prob sc m (S 11)) := by
    rw [pw_v627, pw_v625_1, f5, split_pair_snd]
    exact w0p_ex2 (hS 11 (by norm_num)) hsc
  have jn5 : pw_v628 V =
      .pair (.float .f32 (w0Prob sc m (S 10))) (.float .f32 (w0Prob sc m (S 11))) := by
    rw [pw_v628, a5, b5]; rfl
  have d5 : pw_v629 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 6))
      (.float .f32 (w0Se (w0Po sc m S) 6)) := by
    exact w0p_add (by decide) (by rw [d4]; exact pairRead_pair (rd_float _) (rd_float _)) jn5
  have f6 : pw_v631 V = .pair (erealValue .f32 (S 12 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 13 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3268 = w0SumV (S 12) (S 13) := hV 6 (by norm_num)
    have l0 := hS 12 (by norm_num)
    have l1 := hS 13 (by norm_num)
    have hp : pairRead (V 3268) = some (.ok (S 12, S 13)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a6 : pw_v633 V = .float .f32 (w0Prob sc m (S 12)) := by
    rw [pw_v633, pw_v632_0, f6, split_pair_fst]
    exact w0p_ex2 (hS 12 (by norm_num)) hsc
  have b6 : pw_v634 V = .float .f32 (w0Prob sc m (S 13)) := by
    rw [pw_v634, pw_v632_1, f6, split_pair_snd]
    exact w0p_ex2 (hS 13 (by norm_num)) hsc
  have jn6 : pw_v635 V =
      .pair (.float .f32 (w0Prob sc m (S 12))) (.float .f32 (w0Prob sc m (S 13))) := by
    rw [pw_v635, a6, b6]; rfl
  have d6 : pw_v636 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 7))
      (.float .f32 (w0Se (w0Po sc m S) 7)) := by
    exact w0p_add (by decide) (by rw [d5]; exact pairRead_pair (rd_float _) (rd_float _)) jn6
  have f7 : pw_v638 V = .pair (erealValue .f32 (S 14 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 15 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3272 = w0SumV (S 14) (S 15) := hV 7 (by norm_num)
    have l0 := hS 14 (by norm_num)
    have l1 := hS 15 (by norm_num)
    have hp : pairRead (V 3272) = some (.ok (S 14, S 15)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a7 : pw_v640 V = .float .f32 (w0Prob sc m (S 14)) := by
    rw [pw_v640, pw_v639_0, f7, split_pair_fst]
    exact w0p_ex2 (hS 14 (by norm_num)) hsc
  have b7 : pw_v641 V = .float .f32 (w0Prob sc m (S 15)) := by
    rw [pw_v641, pw_v639_1, f7, split_pair_snd]
    exact w0p_ex2 (hS 15 (by norm_num)) hsc
  have jn7 : pw_v642 V =
      .pair (.float .f32 (w0Prob sc m (S 14))) (.float .f32 (w0Prob sc m (S 15))) := by
    rw [pw_v642, a7, b7]; rfl
  have d7 : pw_v643 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 8))
      (.float .f32 (w0Se (w0Po sc m S) 8)) := by
    exact w0p_add (by decide) (by rw [d6]; exact pairRead_pair (rd_float _) (rd_float _)) jn7
  have f8 : pw_v645 V = .pair (erealValue .f32 (S 16 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 17 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3276 = w0SumV (S 16) (S 17) := hV 8 (by norm_num)
    have l0 := hS 16 (by norm_num)
    have l1 := hS 17 (by norm_num)
    have hp : pairRead (V 3276) = some (.ok (S 16, S 17)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a8 : pw_v647 V = .float .f32 (w0Prob sc m (S 16)) := by
    rw [pw_v647, pw_v646_0, f8, split_pair_fst]
    exact w0p_ex2 (hS 16 (by norm_num)) hsc
  have b8 : pw_v648 V = .float .f32 (w0Prob sc m (S 17)) := by
    rw [pw_v648, pw_v646_1, f8, split_pair_snd]
    exact w0p_ex2 (hS 17 (by norm_num)) hsc
  have jn8 : pw_v649 V =
      .pair (.float .f32 (w0Prob sc m (S 16))) (.float .f32 (w0Prob sc m (S 17))) := by
    rw [pw_v649, a8, b8]; rfl
  have d8 : pw_v650 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 9))
      (.float .f32 (w0Se (w0Po sc m S) 9)) := by
    exact w0p_add (by decide) (by rw [d7]; exact pairRead_pair (rd_float _) (rd_float _)) jn8
  have f9 : pw_v652 V = .pair (erealValue .f32 (S 18 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 19 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3280 = w0SumV (S 18) (S 19) := hV 9 (by norm_num)
    have l0 := hS 18 (by norm_num)
    have l1 := hS 19 (by norm_num)
    have hp : pairRead (V 3280) = some (.ok (S 18, S 19)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a9 : pw_v654 V = .float .f32 (w0Prob sc m (S 18)) := by
    rw [pw_v654, pw_v653_0, f9, split_pair_fst]
    exact w0p_ex2 (hS 18 (by norm_num)) hsc
  have b9 : pw_v655 V = .float .f32 (w0Prob sc m (S 19)) := by
    rw [pw_v655, pw_v653_1, f9, split_pair_snd]
    exact w0p_ex2 (hS 19 (by norm_num)) hsc
  have jn9 : pw_v656 V =
      .pair (.float .f32 (w0Prob sc m (S 18))) (.float .f32 (w0Prob sc m (S 19))) := by
    rw [pw_v656, a9, b9]; rfl
  have d9 : pw_v657 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 10))
      (.float .f32 (w0Se (w0Po sc m S) 10)) := by
    exact w0p_add (by decide) (by rw [d8]; exact pairRead_pair (rd_float _) (rd_float _)) jn9
  have f10 : pw_v659 V = .pair (erealValue .f32 (S 20 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 21 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3284 = w0SumV (S 20) (S 21) := hV 10 (by norm_num)
    have l0 := hS 20 (by norm_num)
    have l1 := hS 21 (by norm_num)
    have hp : pairRead (V 3284) = some (.ok (S 20, S 21)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a10 : pw_v661 V = .float .f32 (w0Prob sc m (S 20)) := by
    rw [pw_v661, pw_v660_0, f10, split_pair_fst]
    exact w0p_ex2 (hS 20 (by norm_num)) hsc
  have b10 : pw_v662 V = .float .f32 (w0Prob sc m (S 21)) := by
    rw [pw_v662, pw_v660_1, f10, split_pair_snd]
    exact w0p_ex2 (hS 21 (by norm_num)) hsc
  have jn10 : pw_v663 V =
      .pair (.float .f32 (w0Prob sc m (S 20))) (.float .f32 (w0Prob sc m (S 21))) := by
    rw [pw_v663, a10, b10]; rfl
  have d10 : pw_v664 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 11))
      (.float .f32 (w0Se (w0Po sc m S) 11)) := by
    exact w0p_add (by decide) (by rw [d9]; exact pairRead_pair (rd_float _) (rd_float _)) jn10
  have f11 : pw_v666 V = .pair (erealValue .f32 (S 22 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 23 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3288 = w0SumV (S 22) (S 23) := hV 11 (by norm_num)
    have l0 := hS 22 (by norm_num)
    have l1 := hS 23 (by norm_num)
    have hp : pairRead (V 3288) = some (.ok (S 22, S 23)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a11 : pw_v668 V = .float .f32 (w0Prob sc m (S 22)) := by
    rw [pw_v668, pw_v667_0, f11, split_pair_fst]
    exact w0p_ex2 (hS 22 (by norm_num)) hsc
  have b11 : pw_v669 V = .float .f32 (w0Prob sc m (S 23)) := by
    rw [pw_v669, pw_v667_1, f11, split_pair_snd]
    exact w0p_ex2 (hS 23 (by norm_num)) hsc
  have jn11 : pw_v670 V =
      .pair (.float .f32 (w0Prob sc m (S 22))) (.float .f32 (w0Prob sc m (S 23))) := by
    rw [pw_v670, a11, b11]; rfl
  have d11 : pw_v671 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 12))
      (.float .f32 (w0Se (w0Po sc m S) 12)) := by
    exact w0p_add (by decide) (by rw [d10]; exact pairRead_pair (rd_float _) (rd_float _)) jn11
  have f12 : pw_v673 V = .pair (erealValue .f32 (S 24 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 25 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3292 = w0SumV (S 24) (S 25) := hV 12 (by norm_num)
    have l0 := hS 24 (by norm_num)
    have l1 := hS 25 (by norm_num)
    have hp : pairRead (V 3292) = some (.ok (S 24, S 25)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a12 : pw_v675 V = .float .f32 (w0Prob sc m (S 24)) := by
    rw [pw_v675, pw_v674_0, f12, split_pair_fst]
    exact w0p_ex2 (hS 24 (by norm_num)) hsc
  have b12 : pw_v676 V = .float .f32 (w0Prob sc m (S 25)) := by
    rw [pw_v676, pw_v674_1, f12, split_pair_snd]
    exact w0p_ex2 (hS 25 (by norm_num)) hsc
  have jn12 : pw_v677 V =
      .pair (.float .f32 (w0Prob sc m (S 24))) (.float .f32 (w0Prob sc m (S 25))) := by
    rw [pw_v677, a12, b12]; rfl
  have d12 : pw_v678 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 13))
      (.float .f32 (w0Se (w0Po sc m S) 13)) := by
    exact w0p_add (by decide) (by rw [d11]; exact pairRead_pair (rd_float _) (rd_float _)) jn12
  have f13 : pw_v680 V = .pair (erealValue .f32 (S 26 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 27 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3296 = w0SumV (S 26) (S 27) := hV 13 (by norm_num)
    have l0 := hS 26 (by norm_num)
    have l1 := hS 27 (by norm_num)
    have hp : pairRead (V 3296) = some (.ok (S 26, S 27)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a13 : pw_v682 V = .float .f32 (w0Prob sc m (S 26)) := by
    rw [pw_v682, pw_v681_0, f13, split_pair_fst]
    exact w0p_ex2 (hS 26 (by norm_num)) hsc
  have b13 : pw_v683 V = .float .f32 (w0Prob sc m (S 27)) := by
    rw [pw_v683, pw_v681_1, f13, split_pair_snd]
    exact w0p_ex2 (hS 27 (by norm_num)) hsc
  have jn13 : pw_v684 V =
      .pair (.float .f32 (w0Prob sc m (S 26))) (.float .f32 (w0Prob sc m (S 27))) := by
    rw [pw_v684, a13, b13]; rfl
  have d13 : pw_v685 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 14))
      (.float .f32 (w0Se (w0Po sc m S) 14)) := by
    exact w0p_add (by decide) (by rw [d12]; exact pairRead_pair (rd_float _) (rd_float _)) jn13
  have f14 : pw_v687 V = .pair (erealValue .f32 (S 28 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 29 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3300 = w0SumV (S 28) (S 29) := hV 14 (by norm_num)
    have l0 := hS 28 (by norm_num)
    have l1 := hS 29 (by norm_num)
    have hp : pairRead (V 3300) = some (.ok (S 28, S 29)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a14 : pw_v689 V = .float .f32 (w0Prob sc m (S 28)) := by
    rw [pw_v689, pw_v688_0, f14, split_pair_fst]
    exact w0p_ex2 (hS 28 (by norm_num)) hsc
  have b14 : pw_v690 V = .float .f32 (w0Prob sc m (S 29)) := by
    rw [pw_v690, pw_v688_1, f14, split_pair_snd]
    exact w0p_ex2 (hS 29 (by norm_num)) hsc
  have jn14 : pw_v691 V =
      .pair (.float .f32 (w0Prob sc m (S 28))) (.float .f32 (w0Prob sc m (S 29))) := by
    rw [pw_v691, a14, b14]; rfl
  have d14 : pw_v692 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 15))
      (.float .f32 (w0Se (w0Po sc m S) 15)) := by
    exact w0p_add (by decide) (by rw [d13]; exact pairRead_pair (rd_float _) (rd_float _)) jn14
  have f15 : pw_v694 V = .pair (erealValue .f32 (S 30 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 31 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3304 = w0SumV (S 30) (S 31) := hV 15 (by norm_num)
    have l0 := hS 30 (by norm_num)
    have l1 := hS 31 (by norm_num)
    have hp : pairRead (V 3304) = some (.ok (S 30, S 31)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a15 : pw_v696 V = .float .f32 (w0Prob sc m (S 30)) := by
    rw [pw_v696, pw_v695_0, f15, split_pair_fst]
    exact w0p_ex2 (hS 30 (by norm_num)) hsc
  have b15 : pw_v697 V = .float .f32 (w0Prob sc m (S 31)) := by
    rw [pw_v697, pw_v695_1, f15, split_pair_snd]
    exact w0p_ex2 (hS 31 (by norm_num)) hsc
  have jn15 : pw_v698 V =
      .pair (.float .f32 (w0Prob sc m (S 30))) (.float .f32 (w0Prob sc m (S 31))) := by
    rw [pw_v698, a15, b15]; rfl
  have d15 : pw_v699 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 16))
      (.float .f32 (w0Se (w0Po sc m S) 16)) := by
    exact w0p_add (by decide) (by rw [d14]; exact pairRead_pair (rd_float _) (rd_float _)) jn15
  have s16 := d15
  have v702 : pw_v702 V = .float .f32 (w0Se (w0Pe sc m S) 16 +
      w0Se (w0Po sc m S) 16) := by
    have h0 : pw_v700_0 V = .float .f32 (w0Se (w0Pe sc m S) 16) := by
      rw [pw_v700_0, s16, split_pair_fst]
    have h1 : pw_v700_1 V = .float .f32 (w0Se (w0Po sc m S) 16) := by
      rw [pw_v700_1, s16, split_pair_snd]
    simp only [pw_v702, h0, h1]
    rw [addE_reads (readEReal_float _) (readEReal_float _) (V5.Step.addEReal_coe _ _),
      erealValue_f32]
    rfl
  have v703 : Rd (pw_v703 V) ((l * al + (w0Se (w0Pe sc m S) 16 +
      w0Se (w0Po sc m S) 16) : ℝ) : EReal) := by
    have e : fF (floatE (fmaI .rn true)) [.reg 2955, .reg 2951, .reg 1198]
        [V 2955, V 2951, pw_v702 V] = floatE (fmaI .rn true) [V 2955, V 2951, pw_v702 V] := by
      simp [fF, fOpnd, lk, regsOf, regOf, List.lookup]
    simp only [pw_v703, e]
    rw [fmaE_reads h2955 h2951 (by rw [v702]; exact readEReal_float _)
      (by rw [V5.Step.mulEReal_coe]; exact V5.Step.addEReal_coe _ _), erealValue_f32]
    exact rd_float _
  have e703 : floatE (fmaI .rn true) [V 2955, V 2951, pw_v702 V] =
      .ok (erealValue .f32 ((l * al + (w0Se (w0Pe sc m S) 16 + w0Se (w0Po sc m S) 16) : ℝ))) := by
    rw [fmaE_reads h2955 h2951 (by rw [v702]; exact readEReal_float _)
      (by rw [V5.Step.mulEReal_coe]; exact V5.Step.addEReal_coe _ _)]
  have e703' : fF (floatE (fmaI .rn true)) [.reg 2955, .reg 2951, .reg 1198]
      [V 2955, V 2951, pw_v702 V] =
      .ok (erealValue .f32 ((l * al + (w0Se (w0Pe sc m S) 16 + w0Se (w0Po sc m S) 16) : ℝ))) := by
    have e : fF (floatE (fmaI .rn true)) [.reg 2955, .reg 2951, .reg 1198]
        [V 2955, V 2951, pw_v702 V] = floatE (fmaI .rn true) [V 2955, V 2951, pw_v702 V] := by
      simp [fF, fOpnd, lk, regsOf, regOf, List.lookup]
    exact e.trans e703
  simp only [pw_items3, windowCond]
  exact ⟨cond_of_okVal a13 (by intro h; cases h),
      cond_of_okVal b13 (by intro h; cases h),
      And.intro (fl_bytes a13) (fl_bytes b13),
      cond_of_okVal d13 (by intro h; cases h),
      bf_cond b13 a13,
      cond_of_okVal f14 (by intro h; cases h),
      upk_cond f14 (erealValue_bytes _) (erealValue_bytes _),
      cond_of_okVal a14 (by intro h; cases h),
      cond_of_okVal b14 (by intro h; cases h),
      And.intro (fl_bytes a14) (fl_bytes b14),
      cond_of_okVal d14 (by intro h; cases h),
      bf_cond b14 a14,
      cond_of_okVal f15 (by intro h; cases h),
      upk_cond f15 (erealValue_bytes _) (erealValue_bytes _),
      cond_of_okVal a15 (by intro h; cases h),
      cond_of_okVal b15 (by intro h; cases h),
      And.intro (fl_bytes a15) (fl_bytes b15),
      cond_of_okVal d15 (by intro h; cases h),
      upk_cond d15 rfl rfl,
      bf_cond b15 a15,
      cond_of_okVal v702 (by intro h; cases h),
      ⟨_, e703'⟩,
      trivial⟩

/-- **The P block's run has no fault outcome** (the premises of `w0p_block`). -/
theorem pw_cond_of_reads (V : Nat → Value) (S : Nat → EReal) (sc m l al : ℝ) (hsc : 0 < sc)
    (hS : ∀ c < 32, ScoreLane (S c))
    (hV : ∀ j < 16, V (w0SumReg j) = w0SumV (S (2 * j)) (S (2 * j + 1)))
    (h3243 : pairRead (V 3243) = some (.ok ((sc : EReal), (sc : EReal))))
    (h2950 : Rd (V 2950) (m : EReal)) (h2951 : readEReal .f32 (V 2951) = some (.ok (al : EReal)))
    (h2955 : readEReal .f32 (V 2955) = some (.ok (l : EReal))) :
    pw_cond V :=
  ⟨⟨⟨pw_cond0_of_reads V S sc m l al hsc hS hV h3243 h2950 h2951 h2955,
    pw_cond1_of_reads V S sc m l al hsc hS hV h3243 h2950 h2951 h2955⟩,
    pw_cond2_of_reads V S sc m l al hsc hS hV h3243 h2950 h2951 h2955⟩,
    pw_cond3_of_reads V S sc m l al hsc hS hV h3243 h2950 h2951 h2955⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Assumption PTX.Kernels.FlashMlaSparseDecodeH64.Proof
  PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

noncomputable section

/-- `max.f32` of two words that read as lanes is no fault. -/
theorem w0k_max {r1 r2 : Nat} (hne : r1 ≠ r2) {va vb : Value} {x y : EReal} (ha : Rd va x)
    (hb : Rd vb y) : ∃ v, fF maxFL [.reg r1, .reg r2] [va, vb] = .ok v := by
  have e : fF maxFL [.reg r1, .reg r2] [va, vb] = maxFE va vb := by
    have h21 : (r2 == r1) = false := beq_false_of_ne (Ne.symm hne)
    simp [fF, fOpnd, lk, regsOf, regOf, maxFL, List.lookup, h21]
  exact ⟨_, e.trans (maxFE_reads (rd_read ha) (rd_read hb))⟩

/-- **The run of `mld` has no fault outcome.** -/
theorem mld_cond_of_reads (V : Nat → Value) {loc pm mx : EReal} {mR : ℝ} (h1 : Rd (V 1109) loc)
    (h2 : Rd (V 1110) pm) (h3 : Rd (V 2885) mx) (h4 : Rd (V 2950) (mR : EReal)) : mld_cond V := by
  have h479 : Rd (mld_v573 V) (max loc pm) := w0r_max (by decide) h1 h2
  unfold mld_cond
  simp only [mld_items0, windowCond]
  refine ⟨w0k_max (by decide) h1 h2, ?_⟩
  rw [upd_one _ _ (d := 479) (v := mld_v573 V) rfl]
  refine ⟨w0k_max (by decide) h3 h479, ?_⟩
  rw [upd_one _ _ (d := 2885) (v := mld_v574 V) rfl]
  have hl : ScoreLane (max loc pm) := rd_lane h479
  have hz : addEReal (max loc pm) (-(mR : EReal)) = some (max loc pm + -(mR : EReal)) := by
    have hn : ¬ ((max loc pm = ⊤ ∧ -(mR : EReal) = ⊥) ∨ (max loc pm = ⊥ ∧ -(mR : EReal) = ⊤)) := by
      rintro (⟨-, h⟩ | ⟨-, h⟩) <;> exact absurd h (by simp)
    simp only [addEReal, hn, ↓reduceIte]
  have hne : max loc pm + -(mR : EReal) ≠ ⊤ := by
    rcases hl with ⟨r, hr⟩ | hr <;> rw [hr] <;> simp [← EReal.coe_neg, ← EReal.coe_add]
  have hsub : subE true (mld_v573 V) (V 2950) =
      .ok (erealValue .f32 (max loc pm + -(mR : EReal))) :=
    subE_reads (rd_read h479) (rd_read h4) hz
  refine ⟨⟨_, hsub⟩, ?_⟩
  rw [upd_one _ _ (d := 1111) (v := erealValue .f32 (max loc pm + -(mR : EReal))) (by
    show [(1111, okVal _ (subE true (mld_v573 V) (V 2950)))] = _
    rw [hsub]; rfl)]
  refine ⟨⟨_, setpE_reads (c := .ord .gt) (fz := true) (Or.inl rfl)
    (x := max loc pm + -(mR : EReal)) (y := ((6 : ℝ) : EReal)) (readEReal_erealValue hne)
    (V5.Step.readEReal_of_valFloat valFloat_six)⟩, ?_⟩
  exact ⟨⟨_, rfl⟩, trivial⟩

/-- **The run of `vt` has no fault outcome**: `r21` and the carried maximum read as numbers. -/
theorem vt_cond_of_reads (V : Nat → Value) {r21 : EReal} {m : ℝ} (h479 : Rd (V 479) r21)
    (h2950 : Rd (V 2950) (m : EReal)) : vt_cond V := by
  have hmax : Rd (vt_v582 V) (max r21 (m : EReal)) := w0r_max (by decide) h479 h2950
  rw [w0Moved_eq (rd_lane h479)] at hmax
  have hv : ScoreLane r21 := rd_lane h479
  unfold vt_cond
  simp only [vt_items0, windowCond]
  refine ⟨w0k_max (by decide) h479 h2950, ?_⟩
  rw [upd_one _ _ (d := 480) (v := vt_v582 V) rfl]
  have e : vt_v583 V = .float .f32 (m - w0Moved r21 m) :=
    okVal_ok (w0v_sub (rd_read h2950) (rd_read hmax))
  refine ⟨⟨_, w0v_sub (rd_read h2950) (rd_read hmax)⟩, ?_⟩
  rw [upd_one _ _ (d := 1114) (v := vt_v583 V) rfl]
  refine ⟨⟨_, by
    show ex2E true (vt_v583 V) = _
    rw [e]; exact ex2E_real (readEReal_float _)⟩, ?_⟩
  rw [upd_one _ _ (d := 2951) (v := vt_v584 V) rfl]
  exact ⟨hmax.1.1, trivial⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Assumption PTX.Kernels.FlashMlaSparseDecodeH64.Proof
  PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

noncomputable section

set_option linter.unusedSimpArgs false

theorem w0c_scPair {x : BitVec 64} {sc : ℝ} (hx : Rd (.bits 32 x) (sc : EReal)) :
    pairRead (scPair x) = some (.ok ((sc : EReal), (sc : EReal))) := by
  have h32 : x.toNat < 2 ^ 32 := hx.1.2.2 32 x rfl
  have e : truncBits (64 / 2) (x ||| (0 <<< 32)) = x := by
    simp only [truncBits]
    apply BitVec.eq_of_toNat_eq
    simp only [Nat.zero_shiftLeft, Nat.cast_zero, BitVec.or_zero, BitVec.toNat_ofNat,
      show 64 / 2 = 32 by norm_num]
    rw [show (x ||| 0 : BitVec 64) = x by ext i; simp, Nat.mod_eq_of_lt h32,
      Nat.mod_eq_of_lt (by omega)]
  unfold scPair
  rw [e]
  exact pairRead_join hx hx

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Assumption PTX.Kernels.FlashMlaSparseDecodeH64.Proof
  PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

noncomputable section

set_option linter.unusedSimpArgs false

/-- The statistics a block starts from, read as numbers: the value the block gives and the
conditions of its runs. -/
theorem w0_block_full_has {sc : ℝ} {w : W0Words} (hw : W0Ok sc w) {x : BitVec 64}
    (hx : Rd (.bits 32 x) (sc : EReal)) {m l mx sk : Value} {lo : List Value} {mR lR : ℝ}
    (hm : Rd m (mR : EReal)) (hl : Rd l (lR : EReal)) {r0 : EReal} (hmx : Rd mx r0) :
    let V := lookupD (f_ost x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3) (w.pw 4)
      (w.pw 5) (w.pw 6) (w.pw 7) w.pm w.vt)
    let Vr := lookupD (f_pld8 x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3)
      (w.pw 4) (w.pw 5) (w.pw 6) (w.pw 7))
    let Vm := lookupD (s_mld x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3)
      (w.pw 4) (w.pw 5) (w.pw 6) (w.pw 7) w.pm)
    let Vh := lookupD (f_vh x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3)
      (w.pw 4) (w.pw 5) (w.pw 6) (w.pw 7) w.pm)
    let Vj := lookupD (f_join x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3)
      (w.pw 4) (w.pw 5) (w.pw 6) (w.pw 7) w.pm w.vt)
    (Rd (V 2950) ((w0Max sc mR w : ℝ) : EReal) ∧
      Rd (V 2955) (((w0Next sc (mR, lR) w).2 : ℝ) : EReal) ∧
      (∀ t < 16, V (1115 + 3 * t) =
        Assumptions.bf16Pair (w0Prob sc (w0Max sc mR w) (w0Score w (2 * t)))
          (w0Prob sc (w0Max sc mR w) (w0Score w (2 * t + 1)))) ∧
      Rd (V 2885) (max r0 (max (w0Loc sc w) (w0FE w.pm))) ∧
      Rd (lookupD (f_mst x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3) (w.pw 4)
        (w.pw 5) (w.pw 6) (w.pw 7)) 1109) (w0Loc sc w)) ∧
    rmax_cond Vr ∧ mld_cond Vm ∧ vt_cond Vh ∧ pw_cond Vj ∧
      ScoreWord (lookupD (f_mst x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3)
        (w.pw 4) (w.pw 5) (w.pw 6) (w.pw 7)) 1109) := by
  intro V Vr Vm Vh Vj
  have hsc := hw.scale
  have hS : ∀ c < 32, ScoreLane (w0Score w c) := fun c _ => w0Score_lane w c
  have st (k : Fin 8) :=
    let h := blockPeerReads k hw x m l mx sk lo
    sumOutputs k (lookupD (blockPeerInput k w x m l mx sk lo)) (w0A w) (w0PeerF w)
      h.joined (w0A_lane w _) (w0A_lane w _) (h.masked 0 (by decide) (by omega))
      (h.masked 1 (by decide) (by omega)) h.peer0 h.peer1
  have hVp : ∀ j < 16, lookupD (f_pld8 x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw
      3) (w.pw 4) (w.pw 5) (w.pw 6) (w.pw 7)) (w0SumReg j) =
      w0SumV (w0Score w (2 * j)) (w0Score w (2 * j + 1)) := by
    intro j hj
    match j, hj with
    | 0, _ =>
      show lookupD _ 3242 = w0SumV (w0Score w 0) (w0Score w 1)
      rw [w0c_up0 3242 (by decide), w0c_hs0 3242 (by decide), ← w0A_add, ← w0A_add]
      exact (st 0).1
    | 1, _ =>
      show lookupD _ 3247 = w0SumV (w0Score w 2) (w0Score w 3)
      rw [w0c_up0 3247 (by decide), w0c_hs0 3247 (by decide), ← w0A_add, ← w0A_add]
      exact (st 0).2
    | 2, _ =>
      show lookupD _ 3252 = w0SumV (w0Score w 4) (w0Score w 5)
      rw [w0c_up1 3252 (by decide), w0c_hs1 3252 (by decide), ← w0A_add, ← w0A_add]
      exact (st 1).1
    | 3, _ =>
      show lookupD _ 3256 = w0SumV (w0Score w 6) (w0Score w 7)
      rw [w0c_up1 3256 (by decide), w0c_hs1 3256 (by decide), ← w0A_add, ← w0A_add]
      exact (st 1).2
    | 4, _ =>
      show lookupD _ 3260 = w0SumV (w0Score w 8) (w0Score w 9)
      rw [w0c_up2 3260 (by decide), w0c_hs2 3260 (by decide), ← w0A_add, ← w0A_add]
      exact (st 2).1
    | 5, _ =>
      show lookupD _ 3264 = w0SumV (w0Score w 10) (w0Score w 11)
      rw [w0c_up2 3264 (by decide), w0c_hs2 3264 (by decide), ← w0A_add, ← w0A_add]
      exact (st 2).2
    | 6, _ =>
      show lookupD _ 3268 = w0SumV (w0Score w 12) (w0Score w 13)
      rw [w0c_up3 3268 (by decide), w0c_hs3 3268 (by decide), ← w0A_add, ← w0A_add]
      exact (st 3).1
    | 7, _ =>
      show lookupD _ 3272 = w0SumV (w0Score w 14) (w0Score w 15)
      rw [w0c_up3 3272 (by decide), w0c_hs3 3272 (by decide), ← w0A_add, ← w0A_add]
      exact (st 3).2
    | 8, _ =>
      show lookupD _ 3276 = w0SumV (w0Score w 16) (w0Score w 17)
      rw [w0c_up4 3276 (by decide), w0c_hs4 3276 (by decide), ← w0A_add, ← w0A_add]
      exact (st 4).1
    | 9, _ =>
      show lookupD _ 3280 = w0SumV (w0Score w 18) (w0Score w 19)
      rw [w0c_up4 3280 (by decide), w0c_hs4 3280 (by decide), ← w0A_add, ← w0A_add]
      exact (st 4).2
    | 10, _ =>
      show lookupD _ 3284 = w0SumV (w0Score w 20) (w0Score w 21)
      rw [w0c_up5 3284 (by decide), w0c_hs5 3284 (by decide), ← w0A_add, ← w0A_add]
      exact (st 5).1
    | 11, _ =>
      show lookupD _ 3288 = w0SumV (w0Score w 22) (w0Score w 23)
      rw [w0c_up5 3288 (by decide), w0c_hs5 3288 (by decide), ← w0A_add, ← w0A_add]
      exact (st 5).2
    | 12, _ =>
      show lookupD _ 3292 = w0SumV (w0Score w 24) (w0Score w 25)
      rw [w0c_up6 3292 (by decide), w0c_hs6 3292 (by decide), ← w0A_add, ← w0A_add]
      exact (st 6).1
    | 13, _ =>
      show lookupD _ 3296 = w0SumV (w0Score w 26) (w0Score w 27)
      rw [w0c_up6 3296 (by decide), w0c_hs6 3296 (by decide), ← w0A_add, ← w0A_add]
      exact (st 6).2
    | 14, _ =>
      show lookupD _ 3300 = w0SumV (w0Score w 28) (w0Score w 29)
      rw [w0c_up7 3300 (by decide), w0c_hs7 3300 (by decide), ← w0A_add, ← w0A_add]
      exact (st 7).1
    | 15, _ =>
      show lookupD _ 3304 = w0SumV (w0Score w 30) (w0Score w 31)
      rw [w0c_up7 3304 (by decide), w0c_hs7 3304 (by decide), ← w0A_add, ← w0A_add]
      exact (st 7).2
    | _ + 16, h => exact absurd h (by omega)
  have h467 : readEReal .f32 (lookupD (f_pld8 x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2)
      (w.pw 3) (w.pw 4) (w.pw 5) (w.pw 6) (w.pw 7)) 467) = some (.ok (sc : EReal)) := by
    rw [w0c_sc_p8 467 (by decide), w0c_vm_car x m l mx sk lo w.hi w.mw 467 (by decide),
      w0c_car_467]
    exact rd_read hx
  have hr := w0r_rmax (lookupD (f_pld8 x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw
      3) (w.pw 4) (w.pw 5) (w.pw 6) (w.pw 7))) (w0Score w) sc hsc h467 hVp hS
  have h1109 : Rd (lookupD (s_mld x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3)
      (w.pw 4) (w.pw 5) (w.pw 6) (w.pw 7) w.pm) 1109)
      ((sc : EReal) * (Finset.range 32).sup (w0Score w)) := by
    rw [w0c_sn_mld 1109 (by decide)]
    unfold f_mst
    rw [lk_head_mem (by simp only [rmax_facts2, List.map_cons, List.map_nil]; decide)]
    exact hr.1
  have h1110 : Rd (lookupD (s_mld x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3)
      (w.pw 4) (w.pw 5) (w.pw 6) (w.pw 7) w.pm) 1110) (w0FE w.pm) := by
    rw [w0c_hd_mld]; exact w0_rd_pm hw
  have hmxr : Rd (lookupD (s_mld x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2)
      (w.pw 3) (w.pw 4) (w.pw 5) (w.pw 6) (w.pw 7) w.pm) 2885) r0 := by
    rw [w0c_sc_mld 2885 (by decide), w0c_vm_car x m l mx sk lo w.hi w.mw 2885 (by decide),
      w0c_car_2885]
    exact hmx
  have mld := w0v_mld (lookupD (s_mld x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3)
      (w.pw 4) (w.pw 5) (w.pw 6) (w.pw 7) w.pm)) h1109 h1110 hmxr
  have h479 : Rd (lookupD (f_vh x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3) (w.pw
      4) (w.pw 5) (w.pw 6) (w.pw 7) w.pm) 479)
      (max ((sc : EReal) * (Finset.range 32).sup (w0Score w)) (w0FE w.pm)) := by
    rw [w0c_fr_vh 479 (by decide)]
    unfold f_vote
    rw [lk_head_mem (by simp only [mld_facts1, List.map_cons, List.map_nil]; decide)]
    exact mld.1
  have h2950 : Rd (lookupD (f_vh x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3)
      (w.pw 4) (w.pw 5) (w.pw 6) (w.pw 7) w.pm) 2950) (mR : EReal) := by
    rw [w0c_sc_vh 2950 (by decide), w0c_vm_car x m l mx sk lo w.hi w.mw 2950 (by decide),
      w0c_car_2950]
    exact hm
  have h2951 : lookupD (f_vh x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3) (w.pw 4)
      (w.pw 5) (w.pw 6) (w.pw 7) w.pm) 2951 = .bits 32 (BitVec.ofNat 64 1065353216) := by
    unfold f_vh
    simp [lookupD, List.lookup]
  have jn := w0v_join (lookupD (f_vh x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3)
      (w.pw 4) (w.pw 5) (w.pw 6) (w.pw 7) w.pm)) w.vt h479 h2950 h2951
  have hmax : (if w.vt then w0Moved (max ((sc : EReal) * (Finset.range 32).sup (w0Score w))
      (w0FE w.pm)) mR else mR) = w0Max sc mR w := rfl
  rw [hmax] at jn
  have e2950 : lookupD (f_join x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3) (w.pw
      4) (w.pw 5) (w.pw 6) (w.pw 7) w.pm w.vt) 2950 =
      if w.vt then vt_v585 (lookupD (f_vh x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2)
          (w.pw 3) (w.pw 4) (w.pw 5) (w.pw 6) (w.pw 7) w.pm)) else lookupD (f_vh x m l mx sk lo
          w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3) (w.pw 4) (w.pw 5) (w.pw 6) (w.pw 7) w.pm)
          2950 := by
    dsimp only [f_join]
    exact lk_head (by simp [List.lookup])
  have e2951 : lookupD (f_join x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3) (w.pw
      4) (w.pw 5) (w.pw 6) (w.pw 7) w.pm w.vt) 2951 =
      if w.vt then vt_v584 (lookupD (f_vh x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2)
          (w.pw 3) (w.pw 4) (w.pw 5) (w.pw 6) (w.pw 7) w.pm)) else lookupD (f_vh x m l mx sk lo
          w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3) (w.pw 4) (w.pw 5) (w.pw 6) (w.pw 7) w.pm)
          2951 := by
    dsimp only [f_join]
    exact lk_head (by simp [List.lookup])
  have hVj : ∀ j < 16, lookupD (f_join x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw
      3) (w.pw 4) (w.pw 5) (w.pw 6) (w.pw 7) w.pm w.vt) (w0SumReg j) =
      w0SumV (w0Score w (2 * j)) (w0Score w (2 * j + 1)) := by
    intro j hj
    rw [w0c_su_join (w0SumReg j) (by revert hj; revert j; decide)]
    exact hVp j hj
  have h3243 : pairRead (lookupD (f_join x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw
      3) (w.pw 4) (w.pw 5) (w.pw 6) (w.pw 7) w.pm w.vt) 3243) =
      some (.ok ((sc : EReal), (sc : EReal))) := by
    rw [w0c_sc_join 3243 (by decide), w0c_vm_car x m l mx sk lo w.hi w.mw 3243 (by decide),
      w0c_car_3243]
    exact w0c_scPair hx
  have h2955 : readEReal .f32 (lookupD (f_join x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2)
      (w.pw 3) (w.pw 4) (w.pw 5) (w.pw 6) (w.pw 7) w.pm w.vt) 2955) = some (.ok (lR : EReal)) :=
      by
    rw [w0c_sc_join 2955 (by decide), w0c_vm_car x m l mx sk lo w.hi w.mw 2955 (by decide),
      w0c_car_2955]
    exact rd_read hl
  have hP := w0p_block (lookupD (f_join x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw
      3) (w.pw 4) (w.pw 5) (w.pw 6) (w.pw 7) w.pm w.vt)) (w0Score w) sc (w0Max sc mR w) lR
    ((2 : ℝ) ^ (mR - w0Max sc mR w)) hsc hS hVj h3243 (by rw [e2950]; exact jn.1)
    (by rw [e2951]; exact jn.2) h2955
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show Rd (lookupD (f_ost x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3) (w.pw 4)
      (w.pw 5) (w.pw 6) (w.pw 7) w.pm w.vt) 2950) _
    unfold f_ost
    rw [lk_frame (K := w0KeepOst) (r := 2950) (by decide)
      (by simp only [pw_facts4, List.map_cons, List.map_nil]; decide) (by decide)]
    rw [e2950]; exact jn.1
  · show Rd (lookupD (f_ost x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3) (w.pw 4)
      (w.pw 5) (w.pw 6) (w.pw 7) w.pm w.vt) 2955) _
    unfold f_ost
    rw [lk_head_mem (by simp only [pw_facts4, List.map_cons, List.map_nil]; decide)]
    exact hP.2
  · intro t ht
    show lookupD (f_ost x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3) (w.pw 4)
        (w.pw 5) (w.pw 6) (w.pw 7) w.pm w.vt) (1115 + 3 * t) = _
    unfold f_ost
    rw [lk_head_mem (by
      simp only [pw_facts4, List.map_cons, List.map_nil]
      revert ht; revert t; decide)]
    exact hP.1 t ht
  · show Rd (lookupD (f_ost x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3) (w.pw 4)
        (w.pw 5) (w.pw 6) (w.pw 7) w.pm w.vt) 2885) (max r0 (max (w0Loc sc w) (w0FE w.pm)))
    unfold f_ost
    rw [lk_frame (K := w0KeepOst) (r := 2885) (by decide)
      (by simp only [pw_facts4, List.map_cons, List.map_nil]; decide) (by decide)]
    rw [w0c_fr_join 2885 (by decide), w0c_fr_vh 2885 (by decide)]
    unfold f_vote
    rw [lk_head_mem (by simp only [mld_facts1, List.map_cons, List.map_nil]; decide)]
    exact mld.2
  · unfold f_mst
    rw [lk_head_mem (by simp only [rmax_facts2, List.map_cons, List.map_nil]; decide)]
    exact hr.1
  · exact rmax_cond_of_reads _ (w0Score w) sc hsc h467 hVp hS
  · have h2950s : Rd (Vm 2950) (mR : EReal) := by
      show Rd (lookupD (s_mld x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3)
        (w.pw 4) (w.pw 5) (w.pw 6) (w.pw 7) w.pm) 2950) _
      rw [w0c_sc_mld 2950 (by decide), w0c_vm_car x m l mx sk lo w.hi w.mw 2950 (by decide),
        w0c_car_2950]
      exact hm
    exact mld_cond_of_reads _ h1109 h1110 hmxr h2950s
  · exact vt_cond_of_reads _ h479 h2950
  · exact pw_cond_of_reads _ (w0Score w) sc (w0Max sc mR w) lR ((2 : ℝ) ^ (mR - w0Max sc mR w))
      hsc hS hVj h3243 (by simp only [Vj]; rw [e2950]; exact jn.1)
      (by simp only [Vj]; rw [e2951]; exact jn.2) h2955
  · unfold f_mst
    rw [lk_head_mem (by simp only [rmax_facts2, List.map_cons, List.map_nil]; decide)]
    exact hr.2

/-- The block's statistics read as numbers (without the kind of the row maximum). -/
theorem w0_block_full {sc : ℝ} {w : W0Words} (hw : W0Ok sc w) {x : BitVec 64}
    (hx : Rd (.bits 32 x) (sc : EReal)) {m l mx sk : Value} {lo : List Value} {mR lR : ℝ}
    (hm : Rd m (mR : EReal)) (hl : Rd l (lR : EReal)) {r0 : EReal} (hmx : Rd mx r0) :
    let V := lookupD (f_ost x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3) (w.pw 4)
      (w.pw 5) (w.pw 6) (w.pw 7) w.pm w.vt)
    let Vr := lookupD (f_pld8 x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3)
      (w.pw 4) (w.pw 5) (w.pw 6) (w.pw 7))
    let Vm := lookupD (s_mld x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3)
      (w.pw 4) (w.pw 5) (w.pw 6) (w.pw 7) w.pm)
    let Vh := lookupD (f_vh x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3)
      (w.pw 4) (w.pw 5) (w.pw 6) (w.pw 7) w.pm)
    let Vj := lookupD (f_join x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3)
      (w.pw 4) (w.pw 5) (w.pw 6) (w.pw 7) w.pm w.vt)
    (Rd (V 2950) ((w0Max sc mR w : ℝ) : EReal) ∧
      Rd (V 2955) (((w0Next sc (mR, lR) w).2 : ℝ) : EReal) ∧
      (∀ t < 16, V (1115 + 3 * t) =
        Assumptions.bf16Pair (w0Prob sc (w0Max sc mR w) (w0Score w (2 * t)))
          (w0Prob sc (w0Max sc mR w) (w0Score w (2 * t + 1)))) ∧
      Rd (V 2885) (max r0 (max (w0Loc sc w) (w0FE w.pm))) ∧
      Rd (lookupD (f_mst x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3) (w.pw 4)
        (w.pw 5) (w.pw 6) (w.pw 7)) 1109) (w0Loc sc w)) ∧
    rmax_cond Vr ∧ mld_cond Vm ∧ vt_cond Vh ∧ pw_cond Vj := by
  intro V Vr Vm Vh Vj
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9, -⟩ := w0_block_full_has hw hx hm hl hmx
  exact ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

/-! # The value of a block of the data machine

`w0_block`: a block `b` of the data machine that holds the words `w` of a valid block
(`BlkIs`, which the trace invariant `InvW` gives) and the statistics it starts from, read as
numbers, has at its last link the new maximum, the new running sum and the bf16 words of the
probabilities of `w0Next`. -/

/-! # The value of one block

From the words of a valid block (`W0Ok`) and the statistics it starts from (`m`, `l`, `mx`, read
as numbers), the facts at the probability stores (`f_ost`) hold the new maximum (`w0Max`), the new
running sum (`w0Next`) and the sixteen bf16 probabilities. The proof is `w0_block_full`'s. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Assumption PTX.Kernels.FlashMlaSparseDecodeH64.Proof
  PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

noncomputable section

set_option linter.unusedSimpArgs false

/-- The statistics a block starts from, read as numbers, and the value the block gives. -/
theorem w0_block_vars {sc : ℝ} {w : W0Words} (hw : W0Ok sc w) {x : BitVec 64}
    (hx : Rd (.bits 32 x) (sc : EReal)) {m l mx sk : Value} {lo : List Value} {mR lR : ℝ}
    (hm : Rd m (mR : EReal)) (hl : Rd l (lR : EReal)) {r0 : EReal} (hmx : Rd mx r0) :
    let V := lookupD (f_ost x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3) (w.pw 4)
      (w.pw 5) (w.pw 6) (w.pw 7) w.pm w.vt)
    Rd (V 2950) ((w0Max sc mR w : ℝ) : EReal) ∧
      Rd (V 2955) (((w0Next sc (mR, lR) w).2 : ℝ) : EReal) ∧
      (∀ t < 16, V (1115 + 3 * t) =
        Assumptions.bf16Pair (w0Prob sc (w0Max sc mR w) (w0Score w (2 * t)))
          (w0Prob sc (w0Max sc mR w) (w0Score w (2 * t + 1)))) ∧
      Rd (V 2885) (max r0 (max (w0Loc sc w) (w0FE w.pm))) ∧
      Rd (lookupD (f_mst x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3) (w.pw 4)
        (w.pw 5) (w.pw 6) (w.pw 7)) 1109) (w0Loc sc w) := by
  intro V
  exact (w0_block_full hw hx hm hl hmx).1

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Assumption PTX.Kernels.FlashMlaSparseDecodeH64.Proof
  PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

noncomputable section

/-- The block's reads are the words `w` of a trace block. -/
structure BlkIs (b : Blk) (w : W0Words) : Prop where
  hi : b.hi = w.hi
  mw : b.mw = w.mw
  pw : ∀ j, b.pw j = w.pw j
  pm : b.pm = w.pm
  vt : b.vt = w.vt

/-- The facts at the probability stores of block `b`. -/
@[expose]
def blkOst (x : BitVec 64) (b : Blk) : Nat → Value :=
  lookupD (f_ost x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3) (b.pw 4)
    (b.pw 5) (b.pw 6) (b.pw 7) b.pm b.vt)

/-- The facts at the row-maximum store of block `b`. -/
@[expose]
def blkMst (x : BitVec 64) (b : Blk) : Nat → Value :=
  lookupD (f_mst x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3) (b.pw 4)
    (b.pw 5) (b.pw 6) (b.pw 7))

/-- **The value of a block.** -/
theorem w0_block {sc : ℝ} {w : W0Words} (hw : W0Ok sc w) {x : BitVec 64}
    (hx : Rd (.bits 32 x) (sc : EReal)) {b : Blk} (hb : BlkIs b w) {mR lR : ℝ}
    (hm : Rd b.m (mR : EReal)) (hl : Rd b.l (lR : EReal)) {r0 : EReal} (hmx : Rd b.mx r0) :
    Rd (blkOst x b 2950) ((w0Max sc mR w : ℝ) : EReal) ∧
      Rd (blkOst x b 2955) (((w0Next sc (mR, lR) w).2 : ℝ) : EReal) ∧
      (∀ t < 16, blkOst x b (1115 + 3 * t) =
        Assumptions.bf16Pair (w0Prob sc (w0Max sc mR w) (w0Score w (2 * t)))
          (w0Prob sc (w0Max sc mR w) (w0Score w (2 * t + 1)))) ∧
      Rd (blkOst x b 2885) (max r0 (max (w0Loc sc w) (w0FE w.pm))) := by
  have h := w0_block_vars hw hx hm hl hmx (lo := b.lo) (sk := b.sk)
  obtain ⟨h1, h2, h3, h4, -⟩ := show _ ∧ _ ∧ _ ∧ _ ∧ _ from h
  simp only [blkOst, hb.hi, hb.mw, hb.pm, hb.vt, hb.pw]
  exact ⟨h1, h2, h3, h4⟩

/-- **The row maximum a block stores**: the register the store at pc 566 reads (id 1109) reads as
the lane's own scaled maximum `w0Loc`. The facts at the store do not use the peer's word or the
vote, so only the block's loads before the store are named. -/
theorem w0_block_mst {sc : ℝ} {w : W0Words} (hw : W0Ok sc w) {x : BitVec 64}
    (hx : Rd (.bits 32 x) (sc : EReal)) {b : Blk} (hhi : b.hi = w.hi) (hmw : b.mw = w.mw)
    (hpw : ∀ j, b.pw j = w.pw j) {mR lR : ℝ} (hm : Rd b.m (mR : EReal))
    (hl : Rd b.l (lR : EReal)) {r0 : EReal} (hmx : Rd b.mx r0) :
    Rd (blkMst x b 1109) (w0Loc sc w) := by
  have h0 := w0_block_vars hw hx hm hl hmx (lo := b.lo) (sk := b.sk)
  obtain ⟨-, -, -, -, h⟩ := show _ ∧ _ ∧ _ ∧ _ ∧ _ from h0
  simp only [blkMst, hhi, hmw, hpw]
  exact h

/-- The register the store at pc 566 reads is a four-byte value of the kind of a row maximum
(the score-word predicate): the clean finite number or the pattern of negative infinity. -/
theorem w0_block_mst_has {sc : ℝ} {w : W0Words} (hw : W0Ok sc w) {x : BitVec 64}
    (hx : Rd (.bits 32 x) (sc : EReal)) {b : Blk} (hhi : b.hi = w.hi) (hmw : b.mw = w.mw)
    (hpw : ∀ j, b.pw j = w.pw j) {mR lR : ℝ} (hm : Rd b.m (mR : EReal))
    (hl : Rd b.l (lR : EReal)) {r0 : EReal} (hmx : Rd b.mx r0) :
    ScoreWord (blkMst x b 1109) := by
  obtain ⟨-, -, -, -, -, h⟩ := w0_block_full_has hw hx hm hl hmx (lo := b.lo) (sk := b.sk)
  simp only [blkMst, hhi, hmw, hpw]
  exact h

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

/-! # The words a lane exchanges are scalar

A word another lane reads back through memory is read from its bytes. The row maximum stored at
pc 566 is the last result of a `mul.f32` (`scal_mst_word`); the carried row sum is the last
result of an `fma.f32` (`scal_blkOst_l`), and the sum the epilogue stores at pc 1155 is that sum
or the constant zero (`scal_est_word`). Each is a scalar value (`Scal`), so its bytes rebuild to
itself (`rebuild_of_scal`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Assumption PTX.Kernels.FlashMlaSparseDecodeH64.Proof
  PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

noncomputable section

/-- The maximum a block stores (pc 566, register 1109) is scalar. -/
theorem scal_mst_word (V : Nat → Value) : Scal (rmax_v565 V) := by
  unfold rmax_v565
  refine scal_okVal (scal_bits _ _) fun v h => ?_
  unfold fF at h
  simp only [List.map_cons, List.map_nil] at h
  exact scal_mulE h

/-- The running sum a block ends with (register 2955) is scalar. -/
theorem scal_blkOst_l (x : BitVec 64) (b : Blk) : Scal (blkOst x b 2955) := by
  unfold blkOst f_ost
  rw [lk_head_mem (by simp only [pw_facts4, List.map_cons, List.map_nil]; decide)]
  change Scal (pw_v703 _)
  unfold pw_v703
  refine scal_okVal (scal_bits _ _) fun v h => ?_
  unfold fF at h
  simp only [List.map_cons, List.map_nil] at h
  exact scal_floatE (f := fmaI .rn true) rfl h

/-- The sum the epilogue stores (pc 1155, register 1727): the carried sum or zero. -/
theorem scal_est_word (x : BitVec 64) (m l mx sk : Value) (hl : Scal l) :
    Scal (lookupD (f_exit (lookupD (f_car x m l mx sk))) 1727) := by
  unfold f_exit
  rw [lk_head_mem (by simp only [e1_facts1, List.map_cons, List.map_nil]; decide)]
  change Scal (e1_v1150 _)
  unfold e1_v1150
  split
  · exact scal_bits _ _
  · simpa [lookupD, f_car, List.lookup] using hl

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: consistent
public section

/-! # Data steps whose reach reads the control facts

The row guard (pc 1161) and the row-sum test's stretch (pc 1197) need control registers, which the
data facts do not state. These two kinds of steps give the local continuation the state's control
facts (`Control.vF`), after the data facts.

* `ds_ld1x`: a one-register shared load whose successor depends on the control state;
* `ds_nxc`: an event that continues at the next instruction. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- The control facts at `q` from those of the state, when their registers are live at its pc. -/
theorem hold_ctl {d : D} {s : Site} {t : TState} (hs : d.c.site = s)
    (hat : (sites P L g w).AtD d t) (q : Nat)
    (hsub : ∀ r ∈ Control.ctlLive q, r ∈ Control.ctlLive s.pc) :
    Holds t.regs (Control.vF P L g w q d.c) := by
  obtain ⟨-, -, -, -, hAll⟩ := hat
  have h0 := ((holds_append _ _ _).mp hAll).1
  change Holds t.regs (factsFrom (Control.ctlLive d.c.site.pc) _) at h0
  rw [hs] at h0
  exact holds_factsFrom_mono h0 hsub

/-- `Holds` of three lists, reordered. -/
theorem holds_rot {R : Nat → Option Value} {A B C : List (Nat × Value)}
    (h : Holds R (A ++ (B ++ C))) : Holds R (C ++ (A ++ B)) := by
  obtain ⟨ha, hbc⟩ := (holds_append _ _ _).mp h
  obtain ⟨hb, hc⟩ := (holds_append _ _ _).mp hbc
  exact (holds_append _ _ _).mpr ⟨hc, (holds_append _ _ _).mpr ⟨ha, hb⟩⟩

/-- **A one-register shared load**, the successor's facts given by the control step. -/
theorem ds_ld1x {d : D} {s : Site} {a : MemAccess} {r : Nat} (hs : d.c.site = s)
    (hna : s ≠ .arrS) (hc : kernel.code[s.pc]? = some ⟨none, .mem a⟩) (hk : a.kind = .load)
    (hnc : a.nc = false) (hx : a.ext = .same) (hl : (Op.mem a).isLocal = false)
    (hr : a.regs = [r]) (he : Control.elems s = 1) (q : Nat)
    (hsub : ∀ r' ∈ Control.ctlLive q, r' ∈ Control.ctlLive s.pc)
    (hrc : r ∉ Control.ctlLive q) (hst : isStart s = true → wF (scX L) s d.b = [])
    (hoff : ∀ q ∈ wF (scX L) s d.b, q.1 ∉ [r])
    (hR : ∀ x bs c', Control.succ P L g w d.c ⟨s.pc, .rd x bs⟩ = some (some c') →
      succOk d.c c' = true → LocalReach kernel Assumptions.all L g (s.pc + 1)
        ((wF (scX L) s d.b ++ [r].zip [loadVal bs]) ++ Control.vF P L g w q d.c)
        (wF (scX L) c'.site (record d.c ⟨s.pc, .rd x bs⟩ d.b))) :
    ValueStep (P := P) (w := w) L g d := by
  refine dataVectorSite (C := sites P L g w) (dF := dF L)
    (Q := fun v d' => ∃ x bs c', loadVal bs = v ∧ d' = dataNext L d c' ⟨s.pc, .rd x bs⟩ ∧
      Control.succ P L g w d.c ⟨s.pc, .rd x bs⟩ = some (some c'))
    (fun h => ⟨h.2.1, h.2.2.2.2⟩) (by rw [pc_eq hs]; exact hc) hk hnc hx hl ?_ ?_ ?_
  · intro hm; rw [hr] at hm; simp at hm
  · intro _ x bs d' v hn hv
    obtain ⟨c', hc', rfl⟩ := next_ctl hn
    rw [pc_eq hs] at hc'
    exact ⟨x, bs, c', loadVal_ok hv, by rw [pc_eq hs], hc'⟩
  · intro hi v d' t ⟨x, bs, c', hv, hd, hc'⟩ hat
    subst hd hv
    have h0 := el0 hs hi he
    obtain ⟨-, -, hat3, -, -⟩ := id hat
    have hacc : t.acc = [] := hat3.trans (by simp [Control.D.acc, h0])
    rw [hacc]
    refine fin_reach (hs ▸ hna) (fun _ => rfl) (fun h1 => ?_) (fun _ h2 => hR x bs c' hc' h2)
    rw [hr]
    obtain ⟨hp, -, -, hf, hF⟩ := at_site hs hat h0 (hs ▸ h1) hst
    have hC := hold_ctl hs hat q hsub
    obtain ⟨hp', hs', ha', hf', hF'⟩ :=
      at_load (acc := []) ⟨hp, rfl, rfl, hf, hF⟩ (List.nodup_singleton r) hoff
    refine ⟨hp', hs', ha', hf', (holds_append _ _ _).mpr ⟨hF', ?_⟩⟩
    refine holds_setRegs_off hC fun q' hq' => ?_
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hq'
    simp only [List.mem_singleton]
    rintro rfl
    exact hrc hr0

/-- **An event that continues at the next instruction**, its reach given the control facts. -/
theorem ds_nxc {d : D} {s s' : Site} {op : Op} (hs : d.c.site = s) (hna : s ≠ .arrS)
    (hc : kernel.code[s.pc]? = some ⟨none, op⟩)
    (hu : ∀ t e u, Fires s.pc (eventTmpl Assumptions.all L g t op) e (some u) →
      u = PTX.next t)
    (he : Control.elems s = 1) (hsucc : ∀ c', succOk d.c c' = true → wcls c'.site = wcls s')
    (hst : isStart s = true → wF (scX L) s d.b = []) (q : Nat)
    (hsub : ∀ r' ∈ Control.ctlLive q, r' ∈ Control.ctlLive s.pc)
    (hR : ∀ e, LocalReach kernel Assumptions.all L g (s.pc + 1)
      (wF (scX L) s d.b ++ Control.vF P L g w q d.c)
      (wF (scX L) s' (record d.c e d.b))) :
    ValueStep (P := P) (w := w) L g d := by
  refine nextDataSite (C := sites P L g w) (DataAt := fun d t => Holds t.regs (dF L d))
    (by rw [pc_eq hs]; exact hc)
    (by rw [pc_eq hs]; exact hu) ?_
  intro hi e d' t hn hat
  obtain ⟨c', -, rfl⟩ := next_ctl hn
  refine fin_reach (hs ▸ hna) (hsucc c') (fun h1 => ?_) (fun _ _ => hR e)
  obtain ⟨hp, hsb, ha, hf, hF⟩ := at_site hs hat (el0 hs hi he) (hs ▸ h1) hst
  exact ⟨by simp only [PTX.next]; omega, hsb, ha, hf,
    (holds_append _ _ _).mpr ⟨hF, hold_ctl (t := t) hs hat q hsub⟩⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: consistent
public section

/-! # The output chunks' tails

After the last staging store of a chunk the proxy fence, the named barrier, the election and the
TMA store keep the factor pair; the barrier and the election branch either on to the next chunk
or to the next site of the chunk: the sites of these facts form one class (`.old 0`), so the
successors of each are equal in it (`cls_obar`, `cls_oel`, `cls_otma`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

theorem cls_mem3 {s : Site} (h : s ∈ [Site.old 1, Site.old 2, Site.old 3]) :
    wcls s = wcls (.old 1) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h <;> simp [h, wcls]

theorem cls_obar (k : Fin 4) {c c' : Control.D} (hs : c.site = .obar k)
    (h : succOk c c' = true) : wcls c'.site = wcls (.oel k) := by
  simp only [succOk, hs, decide_eq_true_eq] at h
  rcases h with h | h
  · rw [h]
  · rw [cls_mem3 h]; simp [wcls]

theorem cls_oel (k : Fin 4) {c c' : Control.D} (hs : c.site = .oel k)
    (h : succOk c c' = true) : wcls c'.site = wcls (.otma k) := by
  simp only [succOk, hs, decide_eq_true_eq] at h
  rcases h with h | h
  · rw [h]
  · rw [cls_mem3 h]; simp [wcls]

theorem cls_otma (k : Fin 4) {c c' : Control.D} (hs : c.site = .otma k)
    (h : succOk c c' = true) : wcls c'.site = wcls (.old 1) := by
  simp only [succOk, hs, decide_eq_true_eq] at h
  exact cls_mem3 h

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: consistent
public section

/-! # The strict data steps of warpgroup 0, by kind

`dsS_<kind>`: the strict data step of the corresponding instruction kind, with
`ReachS` for `LocalReach`, for one event `e`. A load's step is for an event whose bytes rebuild
(`EvRdOk e`, `EvNcOk e`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- The specified facts hold at every stopping state reached from the instruction. -/
@[expose]
def StopFacts (K : Kernel) (A : List Assumption) (L : Launch) (g pc : Nat)
    (F G : List (Nat × Value)) : Prop :=
  ∀ u, At u pc F → ∀ t, Relation.ReflTransGen (Tau K A L g) u t →
    V5.Core.Stops K A L g t → Holds t.regs G

/-- A checked frame preserves its facts up to the next V5 event. -/
theorem stopFacts_of_frame {K : Kernel} {A : List Assumption} {S : List Nat}
    {F H : List (Nat × Value)} {pc : Nat} (hA : RulesFrame A)
    (hB : checkRegisterWindow K S (H.map Prod.fst) = true)
    (hS : ∀ p ∈ S, V5.Core.SegFreePc A p)
    (hpc : (S.contains pc || eventBoundary K pc) = true) (hF : ∀ R, Holds R F → Holds R H) :
    StopFacts K A L g pc F H := by
  intro u hu t hτ _
  exact registerWindowFacts hA hB hS (hu.1 ▸ hpc) (hF _ hu.2.2.2.2) hτ

section
open PTX.V5

variable {mode : SafetyMode} {K : Kernel} {A : List Assumption}
  {C' C : SiteMachine mode K A L g} {er : C'.D → C.D} {DataAt : C'.D → TState → Prop}

/-- Check a data predicate after the given event's local continuation. -/
@[expose]
def DataStepFor (C' : SiteMachine mode K A L g) (DataAt : C'.D → TState → Prop)
    (d : C'.D) (e : Event) : Prop :=
  ∀ {t u d'} ins, C'.AtD d t → C'.inv d → K.code[C'.pc d]? = some ins →
    Fires (C'.pc d) (eventTmpl A L g t ins.op) e (some u) → C'.next d e = some (some d') →
    ∀ t', Relation.ReflTransGen (Tau K A L g) u t' → V5.Core.Stops K A L g t' → DataAt d' t'

/-- Combine the control and data proofs of a strict event. -/
theorem strict_stepFor_of_over (hO : V5.SiteMachine.Over C' C er DataAt) {d : C'.D} {e : Event}
    (hsite : ∀ c, C.StepAt c) (hS : C.inv (er d) → C.StepFor (er d) e)
    (hD : DataStepFor C' DataAt d e) : C'.StepFor d e := by
  intro t u ins ha hi hc hf
  have hic := (hO.inv d).mp hi
  have hat := ((hO.atD d t).mp ha).1
  have hc' := hc
  have hf' := hf
  rw [hO.pc] at hc hf
  rcases hS hic ins hat hic hc hf with (hy | ⟨c', t', hy, hl, hat', hi'⟩) | ⟨hy, hd⟩
  · rcases hn : C'.next d e with _ | _ | d'
    · rw [hO.stop hn] at hy
      cases hy
    · exact .inl (.inl rfl)
    · rw [hO.next hn] at hy
      cases hy
  · rcases hn : C'.next d e with _ | _ | d'
    · rw [hO.stop hn] at hy
      cases hy
    · exact .inl (.inl rfl)
    · rw [hO.next hn] at hy
      obtain rfl := Option.some.inj (Option.some.inj hy)
      obtain ⟨_, _, hout⟩ := V5.SiteMachine.site_out_steps (C := C) hsite hat' hi'
      have hw := hD ins ha hi hc' hf' hn t' hl ⟨_, hout⟩
      exact .inl (.inr ⟨d', t', rfl, hl, (hO.atD d' t').mpr ⟨hat', hw⟩,
        (hO.inv d').mpr hi'⟩)
  · rcases hn : C'.next d e with _ | _ | d'
    · exact .inr ⟨rfl, hd⟩
    · exact .inl (.inl rfl)
    · rw [hO.next hn] at hy
      cases hy

end

/-- Warpgroup zero's carried facts after the continuation of a particular event. -/
abbrev DataStepAtEvent {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}
    (d : D) (e : Event) : Prop :=
  DataStepFor (sites P L g w) (fun d t => Holds t.regs (dF L d)) d e

private theorem sites_pc_eq {d : D} {s : Site} (hs : d.c.site = s) :
    (sites P L g w).pc d = s.pc := congrArg Site.pc hs

/-- A noncoherent read carries bytes that build a value. -/
@[expose]
def EvNcOk (e : Event) : Prop := ∀ x bs, e.kind = .nc x bs → ∃ v, rebuild 3 bs = .ok v

private theorem DataStepFor.tcLoad {d : D}
    {e : Event} {ds : List Nat} {ta : Nat} {sh : TcShape}
    (hc : kernel.code[(sites P L g w).pc d]? = some ⟨none, .tcLd ds ta sh none⟩)
    (hsh : ∀ s, sh ≠ .packed16 s)
    (hw : Assumptions.all.any (·.tcLdWait ((sites P L g w).pc d)) = false)
    (hrun : (sites P L g w).inv d → ∀ a vals d' t,
      (sites P L g w).next d ⟨(sites P L g w).pc d, .tc (.ld a vals sh)⟩ = some (some d') →
      vals.length = ds.length →
      (sites P L g w).AtD d t →
      ∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g)
        (setRegs (PTX.next t) ds vals) t' →
        V5.Core.Stops kernel Assumptions.all L g t' → Holds t'.regs (dF L d')) :
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  intro t u d' ins hat hi hc' hf hn
  obtain rfl := Option.some.inj (hc'.symm.trans hc)
  have hw' : Assumptions.all.any (·.tcLdWait t.pc) = false := by rw [hat.1]; exact hw
  obtain ⟨a, vals, hl, rfl, rfl⟩ := V5.Core.fires_tcLd hsh hf hw'
  exact hrun hi a vals d' t hn hl hat

private theorem DataStepFor.store {d : D}
    {e : Event} {a : MemAccess} (hc : kernel.code[(sites P L g w).pc d]? = some ⟨none, .mem a⟩)
    (hk : a.kind = .store) (hs : a.srcs.length = 1)
    (hrun : (sites P L g w).inv d → ∀ e d' t,
      (sites P L g w).next d e = some (some d') →
      (sites P L g w).AtD d t →
      ∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g)
        { t with pc := t.pc + 1, sub := 0 } t' →
        V5.Core.Stops kernel Assumptions.all L g t' → Holds t'.regs (dF L d')) :
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  intro t u d' ins hat hi hc' hf hn
  obtain rfl := Option.some.inj (hc'.symm.trans hc)
  obtain ⟨-, -, -, rfl⟩ := V5.Core.fires_st hk hf
  have hu : afterStore t a.srcs = { t with pc := t.pc + 1, sub := 0 } := by
    simp [afterStore, hs]
  rw [hu]
  exact hrun hi _ d' t hn hat

private theorem DataStepFor.storeE {d : D}
    {e : Event} {a : MemAccess} (hc : kernel.code[(sites P L g w).pc d]? = some ⟨none, .mem a⟩)
    (hl : (Op.mem a).isLocal = false) (hk : a.kind = .store)
    (hmid : (sites P L g w).sub d + 1 < a.srcs.length → ∀ e d',
      (sites P L g w).next d e = some (some d') →
      ∀ R, Holds R (stateFacts P L g w d) → Holds R (dF L d'))
    (hrun : (sites P L g w).inv d → ¬ (sites P L g w).sub d + 1 < a.srcs.length → ∀ e d' t,
      (sites P L g w).next d e = some (some d') →
      (sites P L g w).AtD d t →
      ∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g)
        { t with pc := t.pc + 1, sub := 0 } t' →
        V5.Core.Stops kernel Assumptions.all L g t' → Holds t'.regs (dF L d')) :
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  intro t u d' ins hat hi hc' hf hn
  obtain rfl := Option.some.inj (hc'.symm.trans hc)
  obtain ⟨_, _, rfl, rfl⟩ := V5.Core.fires_st hk hf
  obtain ⟨hp, hsb, hac, hft, hF⟩ := hat
  by_cases hm : (sites P L g w).sub d + 1 < a.srcs.length
  · have hm' : t.sub + 1 < a.srcs.length := by rw [hsb]; exact hm
    simp only [afterStore, hm', ↓reduceIte]
    exact stopKeepsRegs ⟨_, V5.Core.out_event (t := { t with sub := t.sub + 1 }) hft
      (by rw [show t.pc = (sites P L g w).pc d from hp]; exact hc) rfl hl⟩ rfl
      (hmid hm _ d' hn _ hF)
  · have hm' : ¬ t.sub + 1 < a.srcs.length := by rw [hsb]; exact hm
    simp only [afterStore, hm', ↓reduceIte]
    exact hrun hi hm _ d' t hn ⟨hp, hsb, hac, hft, hF⟩

private theorem DataStepFor.next {d : D}
    {e : Event} {op : Op} (hc : kernel.code[(sites P L g w).pc d]? = some ⟨none, op⟩)
    (hu : ∀ t e u, Fires ((sites P L g w).pc d) (eventTmpl Assumptions.all L g t op)
      e (some u) → u = PTX.next t)
    (hrun : (sites P L g w).inv d → ∀ e d' t,
      (sites P L g w).next d e = some (some d') →
      (sites P L g w).AtD d t →
      ∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) (PTX.next t) t' →
        V5.Core.Stops kernel Assumptions.all L g t' →
        Holds t'.regs (dF L d')) :
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  intro t u d' ins hat hi hc' hf hn
  obtain rfl := Option.some.inj (hc'.symm.trans hc)
  obtain rfl := hu t e u hf
  exact hrun hi e d' t hn hat

private theorem DataStepFor.tcSt {d : D}
    {e : Event} {ta : Nat} {ss : List Opnd} {sh : TcShape}
    (hc : kernel.code[(sites P L g w).pc d]? = some ⟨none, .tcSt ta ss sh⟩)
    (hw : Assumptions.all.any (·.tcStWaitLd ((sites P L g w).pc d)) = false)
    (hrun : (sites P L g w).inv d → ∀ e d' t,
      (sites P L g w).next d e = some (some d') →
      (sites P L g w).AtD d t →
      ∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) (PTX.next t) t' →
        V5.Core.Stops kernel Assumptions.all L g t' →
        Holds t'.regs (dF L d')) :
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  intro t u d' ins hat hi hc' hf hn
  obtain rfl := Option.some.inj (hc'.symm.trans hc)
  obtain ⟨_, _, _, rfl⟩ := V5.Core.fires_tcSt hf (hat.1 ▸ hw)
  exact hrun hi e d' t hn hat

private theorem DataStepFor.loadNcV {d : D}
    {e : Event} {a : MemAccess} {r base width : Nat} {sp : Space} (hwf : EvNcOk e)
    (hc : kernel.code[(sites P L g w).pc d]? = some ⟨none, .mem a⟩)
    (hru : a.rule = some .threadAccess) (hloc : a.locSpace? = some sp)
    (hb : a.addr.base = .reg base width) (hk : a.kind = .load) (hsem : a.sem = .weak)
    (hnc : a.nc = true) (hr : a.regs = [r]) (hs : (sites P L g w).inv d → (sites P L g w).sub d = 0)
    (ha : (sites P L g w).inv d → (sites P L g w).acc d = [])
    (hrun : (sites P L g w).inv d → ∀ x bs v, rebuild 3 bs = .ok v → ∀ d' t,
      (sites P L g w).next d ⟨(sites P L g w).pc d, .nc x bs⟩ = some (some d') →
      (sites P L g w).AtD d t →
      ∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g)
        { setReg t r v with pc := t.pc + 1, sub := 0, acc := [] } t' →
        V5.Core.Stops kernel Assumptions.all L g t' →
        Holds t'.regs (dF L d')) :
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  intro t u d' ins hat hi hc' hf hn
  obtain rfl := Option.some.inj (hc'.symm.trans hc)
  obtain ⟨x, bs, rfl, rfl⟩ := ncFiring hru hloc hb hk hsem hnc hf
  rw [hr]
  obtain ⟨v, hv⟩ := hwf x bs rfl
  rw [V5.Core.afterLoad_ok (hat.2.1.trans (hs hi)) (hat.2.2.1.trans (ha hi)) hv]
  exact hrun hi x bs v hv d' t hn hat

private theorem DataStepFor.loadNc {d : D}
    {e : Event} {a : MemAccess} {r base width : Nat} {sp : Space} (hwf : EvNcOk e)
    (hc : kernel.code[(sites P L g w).pc d]? = some ⟨none, .mem a⟩)
    (hru : a.rule = some .threadAccess) (hloc : a.locSpace? = some sp)
    (hb : a.addr.base = .reg base width) (hk : a.kind = .load) (hsem : a.sem = .weak)
    (hnc : a.nc = true) (hr : a.regs = [r]) (hs : (sites P L g w).inv d → (sites P L g w).sub d = 0)
    (ha : (sites P L g w).inv d → (sites P L g w).acc d = [])
    (hrun : (sites P L g w).inv d → ∀ x bs v d' t,
      (sites P L g w).next d ⟨(sites P L g w).pc d, .nc x bs⟩ = some (some d') →
      (sites P L g w).AtD d t →
      ∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g)
        { setReg t r v with pc := t.pc + 1, sub := 0, acc := [] } t' →
        V5.Core.Stops kernel Assumptions.all L g t' →
        Holds t'.regs (dF L d')) :
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e :=
  DataStepFor.loadNcV hwf hc hru hloc hb hk hsem hnc hr hs ha
    fun hi x bs v _ d' t hn hat => hrun hi x bs v d' t hn hat

private theorem DataStepFor.wait {d : D}
    {e : Event} {p base : Nat} {off : Int} {par : Opnd} {acq : Bool} {sc : MbarScope}
    (hc : kernel.code[(sites P L g w).pc d]? = some ⟨none, .mbarWait p base off par acq sc⟩)
    (hrun : (sites P L g w).inv d → ∀ m q ok s d' t,
      (sites P L g w).next d ⟨(sites P L g w).pc d, .wait m q ok acq s⟩ = some (some d') →
      (sites P L g w).AtD d t →
      ∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g)
        (PTX.next (setReg t p (.pred ok))) t' →
        V5.Core.Stops kernel Assumptions.all L g t' → Holds t'.regs (dF L d')) :
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  intro t u d' ins hat hi hc' hf hn
  obtain rfl := Option.some.inj (hc'.symm.trans hc)
  rw [← (sites P L g w).atD_pc hat] at hf
  obtain ⟨m, q, ok, s, rfl, rfl⟩ := pollFiring hf
  rw [(sites P L g w).atD_pc hat] at hn
  exact hrun hi m q ok s d' t hn hat

private theorem DataStepFor.elect {d : D}
    {e : Event} {ty : Option DType} {r p : Nat} {mask : Opnd}
    (hc : kernel.code[(sites P L g w).pc d]? = some
      ⟨none, .warp ⟨.elect, ty, [some r, some p], [], some mask⟩⟩)
    (hrun : (sites P L g w).inv d → ∀ mk inst ld d' t,
      (sites P L g w).next d ⟨(sites P L g w).pc d, .elect mk inst ld⟩ = some (some d') →
      (sites P L g w).AtD d t →
      ∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g)
          (PTX.next (setReg (setReg t r (.bits 32 (BitVec.ofNat 64 ld))) p
            (.pred (PTX.laneOf L g == ld)))) t' →
        V5.Core.Stops kernel Assumptions.all L g t' → Holds t'.regs (dF L d')) :
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  intro t u d' ins hat hi hc' hf hn
  obtain rfl := Option.some.inj (hc'.symm.trans hc)
  obtain ⟨mk, inst, ld, rfl, rfl⟩ := electFiring hf
  exact hrun hi mk inst ld d' t hn hat

/-- **A site off the chain**: every successor has no data facts. -/
theorem dsS_off {d : D} {e : Event} (hna : d.c.site ≠ .arrS) (h : ∀ c', succOk d.c c' = false) :
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  intro t u d' ins _ _ _ _ hn _ _ _
  obtain ⟨c', -, rfl⟩ := next_ctl hn
  rw [dF_next_off hna (by rw [h c']; simp)]
  trivial

/-- The successor's facts at a stopping state, from a `ReachS` of the next site's facts. -/
theorem fin_reachS {d : D} {c' : Control.D} {e : Event} {s' : Site} {p : Nat}
    {F : List (Nat × Value)} {u : TState} (hna : d.c.site ≠ .arrS)
    (hsucc : succOk d.c c' = true → wcls c'.site = wcls s')
    (hu : (isStart d.c.site || d.ok) = true → At u p F)
    (hR : (isStart d.c.site || d.ok) = true → succOk d.c c' = true →
      StopFacts kernel Assumptions.all L g p F (wF (scX L) s' (record d.c e d.b))) :
    ∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
      V5.Core.Stops kernel Assumptions.all L g t' → Holds t'.regs (dF L (dataNext L d c' e)) := by
  cases h12 : (isStart d.c.site || d.ok) && succOk d.c c' with
  | false =>
    intro _ _ _
    rw [dF_next_off hna h12]; trivial
  | true =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
    exact fun t' hr hs => dF_next_on hna h1 hsucc _ (hR h1 h2 u (hu h1) t' hr hs)

/-- Tensor memory loads preserve the live facts and supply the destination words. -/
private theorem atLoaded {t : TState} {p : Nat} {F : List (Nat × Value)} {ds : List Nat}
    {vals : List Value} (hat : At t p F) (hnd : ds.Nodup) (hoff : ∀ q ∈ F, q.1 ∉ ds) :
    At (setRegs (PTX.next t) ds vals) (p + 1) (F ++ ds.zip vals) := by
  obtain ⟨hp, hs, ha, hf, hF⟩ := hat
  obtain ⟨hpc, hsub, hacc, hfl⟩ := setRegsPreservesControl (PTX.next t) ds vals
  exact ⟨hpc.trans (congrArg (· + 1) hp), hsub.trans hs, hacc.trans ha, hfl.trans hf,
    (holds_append _ _ _).mpr ⟨holds_setRegs_off (t := PTX.next t) hF hoff,
      holds_setRegs_zip (PTX.next t) ds vals hnd⟩⟩

/-- **A Tensor Memory load.** -/
theorem dsS_tc {d : D} {e : Event} {s s' : Site} {ds : List Nat} {ta : Nat} (hs : d.c.site = s)
    (hna : s ≠ .arrS) (hc : kernel.code[s.pc]? = some ⟨none, .tcLd ds ta .s32x32b none⟩)
    (he : Control.elems s = 1) (hsucc : ∀ c', succOk d.c c' = true → wcls c'.site = wcls s')
    (hst : isStart s = true → wF (scX L) s d.b = []) (hnd : ds.Nodup)
    (hoff : ∀ q ∈ wF (scX L) s d.b, q.1 ∉ ds)
    (hR : ∀ a vals, vals.length = ds.length → StopFacts kernel Assumptions.all L g (s.pc + 1)
      (wF (scX L) s d.b ++ ds.zip vals)
      (wF (scX L) s' (record d.c ⟨s.pc, .tc (.ld a vals .s32x32b)⟩ d.b))) :
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  refine DataStepFor.tcLoad (P := P) (w := w) (by rw [sites_pc_eq hs]; exact hc)
    (by intro _ h; cases h) (noLdWait _) ?_
  intro hi a vals d' t hn hl hat
  obtain ⟨c', -, rfl⟩ := next_ctl hn
  rw [sites_pc_eq hs]
  have hel := el0 (P := P) (L := L) (g := g) (w := w) hs hi he
  exact fin_reachS (hs ▸ hna) (hsucc c')
    (fun h1 => atLoaded (at_site hs hat hel (hs ▸ h1) hst) hnd hoff)
    (fun _ _ => hR a vals hl)

/-- **A one-source store.** -/
theorem dsS_st {d : D} {e : Event} {s s' : Site} {a : MemAccess} (hs : d.c.site = s)
    (hna : s ≠ .arrS)
    (hc : kernel.code[s.pc]? = some ⟨none, .mem a⟩) (hk : a.kind = .store)
    (h1s : a.srcs.length = 1) (he : Control.elems s = 1)
    (hsucc : ∀ c', succOk d.c c' = true → wcls c'.site = wcls s')
    (hst : isStart s = true → wF (scX L) s d.b = [])
    (hR : ∀ e, StopFacts kernel Assumptions.all L g (s.pc + 1) (wF (scX L) s d.b)
      (wF (scX L) s' (record d.c e d.b))) :
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  refine DataStepFor.store (P := P) (w := w) (by rw [sites_pc_eq hs]; exact hc) hk h1s ?_
  intro hi e d' t hn hat
  obtain ⟨c', -, rfl⟩ := next_ctl hn
  refine fin_reachS (hs ▸ hna) (hsucc c') (fun h1 => ?_) (fun _ _ => hR e)
  have hel := el0 (P := P) (L := L) (g := g) (w := w) hs hi he
  obtain ⟨hp, hsb, ha, hf, hF⟩ := at_site hs hat hel (hs ▸ h1) hst
  exact ⟨by simp only; omega, rfl, ha, hf, hF⟩

/-- **A store of several elements** (`n` sources, one per event): before the last element the
site and its facts stay; after it the successor's facts follow from a `LocalReach`. -/
theorem dsS_stE {d : D} {e : Event} {s s' : Site} {a : MemAccess} {n : Nat} (hs : d.c.site = s)
    (hna : s ≠ .arrS) (hc : kernel.code[s.pc]? = some ⟨none, .mem a⟩)
    (hl : (Op.mem a).isLocal = false) (hk : a.kind = .store) (hn : a.srcs.length = n)
    (hacc : Control.D.acc d.c = [])
    (hsame : ∀ c', d.c.el + 1 < n → succOk d.c c' = true → wcls c'.site = wcls s)
    (hrec : ∀ e, record d.c e d.b = d.b) (hst : isStart s = false)
    (hsucc : ∀ c', ¬ d.c.el + 1 < n → succOk d.c c' = true → wcls c'.site = wcls s')
    (hR : ¬ d.c.el + 1 < n → ∀ e c', succOk d.c c' = true →
      StopFacts kernel Assumptions.all L g (s.pc + 1) (wF (scX L) s d.b)
        (wF (scX L) s' (record d.c e d.b))) :
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  refine DataStepFor.storeE (P := P) (w := w) (by rw [sites_pc_eq hs]; exact hc) hl hk
    ?_ ?_
  · intro hm e d' hn' R hR'
    obtain ⟨c', -, rfl⟩ := next_ctl hn'
    exact dF_mid_keep (hs ▸ hna) hs hst (hsame c' (by rw [hn] at hm; exact hm)) (hrec e) R
      ((holds_append _ _ _).mp hR').2
  · intro hi hm e d' t hn' hat
    obtain ⟨c', -, rfl⟩ := next_ctl hn'
    have hm' : ¬ d.c.el + 1 < n := by rw [hn] at hm; exact hm
    refine fin_reachS (hs ▸ hna) (hsucc c' hm') (fun h1 => ?_) (fun _ h2 => hR hm' e c' h2)
    obtain ⟨hp, hsb, ha, hf, hF⟩ := hat
    have hok : d.ok = true := by rw [hs, hst, Bool.false_or] at h1; exact h1
    have hd := ((holds_append _ _ _).mp hF).2
    unfold dF at hd; rw [hok, hs] at hd
    exact ⟨by show t.pc + 1 = _; rw [hp, hs], rfl, ha.trans hacc, hf, hd⟩

/-- **An event that continues at the next instruction.** -/
theorem dsS_nx {d : D} {e : Event} {s s' : Site} {op : Op} (hs : d.c.site = s) (hna : s ≠ .arrS)
    (hc : kernel.code[s.pc]? = some ⟨none, op⟩)
    (hu : ∀ t e u, Fires s.pc (eventTmpl Assumptions.all L g t op) e (some u) →
      u = PTX.next t)
    (he : Control.elems s = 1) (hsucc : ∀ c', succOk d.c c' = true → wcls c'.site = wcls s')
    (hst : isStart s = true → wF (scX L) s d.b = [])
    (hR : ∀ e, StopFacts kernel Assumptions.all L g (s.pc + 1) (wF (scX L) s d.b)
      (wF (scX L) s' (record d.c e d.b))) :
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  refine DataStepFor.next (P := P) (w := w) (by rw [sites_pc_eq hs]; exact hc)
    (by rw [sites_pc_eq hs]; exact hu) ?_
  intro hi e d' t hn hat
  obtain ⟨c', -, rfl⟩ := next_ctl hn
  refine fin_reachS (hs ▸ hna) (hsucc c') (fun h1 => ?_) (fun _ _ => hR e)
  have hel := el0 (P := P) (L := L) (g := g) (w := w) hs hi he
  obtain ⟨hp, hsb, ha, hf, hF⟩ := at_site hs hat hel (hs ▸ h1) hst
  exact ⟨by simp only [PTX.next]; omega, hsb, ha, hf, hF⟩

/-- **A Tensor Memory store**: the registers are unchanged and the thread continues at the next
instruction. -/
theorem dsS_tcSt {d : D} {e : Event} {s s' : Site} {ta : Nat} {ss : List Opnd} {sh : TcShape}
    (hs : d.c.site = s) (hna : s ≠ .arrS) (hc : kernel.code[s.pc]? = some ⟨none, .tcSt ta ss sh⟩)
    (hw : Assumptions.all.any (·.tcStWaitLd s.pc) = false) (he : Control.elems s = 1)
    (hsucc : ∀ c', succOk d.c c' = true → wcls c'.site = wcls s')
    (hst : isStart s = true → wF (scX L) s d.b = [])
    (hR : ∀ e, StopFacts kernel Assumptions.all L g (s.pc + 1) (wF (scX L) s d.b)
      (wF (scX L) s' (record d.c e d.b))) :
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  refine DataStepFor.tcSt (P := P) (w := w) (by rw [sites_pc_eq hs]; exact hc)
    (by rw [sites_pc_eq hs]; exact hw) ?_
  intro hi e d' t hn hat
  obtain ⟨c', -, rfl⟩ := next_ctl hn
  refine fin_reachS (hs ▸ hna) (hsucc c') (fun h1 => ?_) (fun _ _ => hR e)
  have hel := el0 (P := P) (L := L) (g := g) (w := w) hs hi he
  obtain ⟨hp, hsb, ha, hf, hF⟩ := at_site hs hat hel (hs ▸ h1) hst
  exact ⟨by simp only [PTX.next]; omega, hsb, ha, hf, hF⟩

/-- **A scalar `.nc` load** into a register the facts do not name. -/
theorem dsS_nc {d : D} {e : Event} {s s' : Site} {a : MemAccess} {r base wd : Nat} {sp : Space}
    (hwf : EvNcOk e) (hs : d.c.site = s) (hna : s ≠ .arrS)
    (hc : kernel.code[s.pc]? = some ⟨none, .mem a⟩)
    (hru : a.rule = some .threadAccess) (hloc : a.locSpace? = some sp)
    (hb : a.addr.base = .reg base wd) (hk : a.kind = .load) (hsem : a.sem = .weak)
    (hnc : a.nc = true) (hr : a.regs = [r]) (he : Control.elems s = 1)
    (hsucc : ∀ c', succOk d.c c' = true → wcls c'.site = wcls s')
    (hst : isStart s = true → wF (scX L) s d.b = []) (hoff : ∀ q ∈ wF (scX L) s d.b, q.1 ≠ r)
    (hR : ∀ e, StopFacts kernel Assumptions.all L g (s.pc + 1) (wF (scX L) s d.b)
      (wF (scX L) s' (record d.c e d.b))) :
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  have hel (hi : (sites P L g w).inv d) : d.c.el = 0 :=
    el0 (P := P) (L := L) (g := g) (w := w) hs hi he
  refine fun {t u d'} => DataStepFor.loadNc (P := P) (w := w) (e := e) hwf
    (by rw [sites_pc_eq hs]; exact hc) hru hloc hb hk hsem hnc hr hel
    (fun hi => by simp [Control.D.acc, hel hi]) ?_ (t := t) (u := u) (d' := d')
  intro hi x bs v d' t hn hat
  obtain ⟨c', -, rfl⟩ := next_ctl hn
  refine fin_reachS (hs ▸ hna) (hsucc c') (fun h1 => ?_) (fun _ _ => hR _)
  have hel := el0 (P := P) (L := L) (g := g) (w := w) hs hi he
  obtain ⟨hp, -, -, hf, hF⟩ := at_site hs hat hel (hs ▸ h1) hst
  exact ⟨show t.pc + 1 = _ by rw [hp], rfl, rfl, hf, holds_update hF hoff⟩

/-- **An `mbarrier` wait** into a predicate register the facts do not name. -/
theorem dsS_wait {d : D} {e : Event} {s s' : Site} {p base : Nat} {off : Int} {par : Opnd}
    {acq : Bool}
    {sc : MbarScope} (hs : d.c.site = s) (hna : s ≠ .arrS)
    (hc : kernel.code[s.pc]? = some ⟨none, .mbarWait p base off par acq sc⟩)
    (he : Control.elems s = 1) (hsucc : ∀ c', succOk d.c c' = true → wcls c'.site = wcls s')
    (hst : isStart s = true → wF (scX L) s d.b = []) (hoff : ∀ q ∈ wF (scX L) s d.b, q.1 ≠ p)
    (hR : ∀ e, StopFacts kernel Assumptions.all L g (s.pc + 1) (wF (scX L) s d.b)
      (wF (scX L) s' (record d.c e d.b))) :
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  refine DataStepFor.wait (P := P) (w := w) (by rw [sites_pc_eq hs]; exact hc) ?_
  intro hi m q ok sc' d' t hn hat
  obtain ⟨c', -, rfl⟩ := next_ctl hn
  refine fin_reachS (hs ▸ hna) (hsucc c') (fun h1 => ?_) (fun _ _ => hR _)
  have hel := el0 (P := P) (L := L) (g := g) (w := w) hs hi he
  obtain ⟨hp, hsb, ha, hf, hF⟩ := at_site hs hat hel (hs ▸ h1) hst
  exact ⟨by simp only [PTX.next, setReg]; omega, hsb, ha, hf, holds_update hF hoff⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: consistent
public section

/-! # The strict data step of an election

`dsS_el` keeps the carried facts when election updates its two destinations. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- At an unguarded event, the local execution stops immediately. -/
theorem reachEvent {pc : Nat} {op : Op} {F G : List (Nat × Value)}
    (hc : kernel.code[pc]? = some ⟨none, op⟩) (hl : op.isLocal = false)
    (hF : ∀ R, Holds R F → Holds R G) :
    StopFacts kernel Assumptions.all L g pc F G := by
  intro u hu t ht _
  have hstop : PTX.V5.Core.Stops kernel Assumptions.all L g u :=
    ⟨_, PTX.V5.Core.out_event hu.2.2.2.1 (hu.1.symm ▸ hc) rfl hl⟩
  rcases Relation.ReflTransGen.cases_head ht with rfl | ⟨v, hv, _⟩
  · exact hF _ hu.2.2.2.2
  · exact False.elim (PTX.V5.Core.not_tau_of_stops hstop hv)

/-- A continuation proved with no dead alternative also discharges the tolerant obligation. -/
theorem reachTolerant {L : Launch} {g pc : Nat} {F G : List (Nat × Value)}
    (h : StopFacts kernel Assumptions.all L g pc F G) :
    LocalReach kernel Assumptions.all L g pc F G :=
  fun t ht => .inl (h t ht)

/-- A uniform strict data step also supplies the tolerant data step. -/
theorem dataStepOfStrict {d : D}
    (h : ∀ e, DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e) :
    ValueStep (P := P) (w := w) L g d :=
  fun {_ e _ _} ins hat hi hc hf hn => .inl (h e ins hat hi hc hf hn)

/-- **An election** into a leader register and a predicate the facts do not name. -/
theorem dsS_el {d : D} {e : Event} {s s' : Site} {ty : Option DType} {r p : Nat} {mask : Opnd}
    (hs : d.c.site = s) (hna : s ≠ .arrS)
    (hc : kernel.code[s.pc]? = some
      ⟨none, .warp ⟨.elect, ty, [some r, some p], [], some mask⟩⟩)
    (he : Control.elems s = 1) (hsucc : ∀ c', succOk d.c c' = true → wcls c'.site = wcls s')
    (hst : isStart s = true → wF (scX L) s d.b = [])
    (hr : ∀ q ∈ wF (scX L) s d.b, q.1 ≠ r) (hp : ∀ q ∈ wF (scX L) s d.b, q.1 ≠ p)
    (hR : ∀ e, StopFacts kernel Assumptions.all L g (s.pc + 1) (wF (scX L) s d.b)
      (wF (scX L) s' (record d.c e d.b))) :
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  refine DataStepFor.elect (P := P) (w := w) (by rw [sites_pc_eq hs]; exact hc) ?_
  intro hi mk inst ld d' t hn hat
  obtain ⟨c', -, rfl⟩ := next_ctl hn
  refine fin_reachS (hs ▸ hna) (hsucc c') (fun h1 => ?_) (fun _ _ => hR _)
  have hel := el0 (P := P) (L := L) (g := g) (w := w) hs hi he
  obtain ⟨hp', hsb, ha, hf, hF⟩ := at_site hs hat hel (hs ▸ h1) hst
  exact ⟨by simp only [PTX.next, setReg]; omega, hsb, ha, hf,
    holds_update (holds_update hF hr) (fun q hq => hp q hq)⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: consistent
public section

/-! # The carried statistics: the sites and the initial words

The sites whose arrival event has the pcs of the block cut (`1122`, `arrS`) and of the statistics'
restart (`200`, `arrL`); the data machine's `record` leaves the statistics alone off `arrL`; the
chain's step table does not go back to the set-up sites (`earlyS`) except from `arrL`; and the
words the statistics start from read as `w0M0`, `0` and `-inf`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64.Proof

noncomputable section

/-- The set-up sites, before the loop's first block. -/
@[expose]
def earlyS (s : Site) : Bool := decide (s ∈ [.smr, .sink, .lenA, .lenB, .bwait, .arrL])

theorem site_pc_200 {s : Site} (h : s.pc = w0ArrLPc) : s = .arrL := by
  unfold w0ArrLPc at h
  cases s
  all_goals first
    | rfl
    | (exfalso; revert h; simp [Site.pc]; done)
    | (rename_i k; fin_cases k <;> (exfalso; revert h; simp [Site.pc]; done))
    | (rename_i a k; fin_cases a <;> fin_cases k <;> (exfalso; revert h; simp [Site.pc, ost2Base]))

theorem site_pc_1122 {s : Site} (h : s.pc = w0ArrSPc) : s = .arrS := by
  unfold w0ArrSPc at h
  cases s
  all_goals first
    | rfl
    | (exfalso; revert h; simp [Site.pc]; done)
    | (rename_i k; fin_cases k <;> (exfalso; revert h; simp [Site.pc]; done))
    | (rename_i a k; fin_cases a <;> fin_cases k <;> (exfalso; revert h; simp [Site.pc, ost2Base]))

/-- The chain's step table never goes back to a set-up site, except from `arrL`. -/
theorem succOk_back {c c' : Control.D} (h : succOk c c' = true) (hn : earlyS c'.site = false) :
    earlyS c.site = false ∨ c.site = .arrL := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := c
  obtain ⟨s', el', a0', l0', l1', cnt', bi', vs', pv', sl', ps', vt'⟩ := c'
  dsimp only at h hn ⊢
  by_cases hs : s = .arrL
  · exact .inr hs
  · left
    revert h hn
    cases s <;> simp [succOk, earlyS] <;> (intros; simp_all)

theorem record_stats {c : Control.D} {e : Event} {b : Blk} (h : c.site ≠ .arrL) :
    (record c e b).m = b.m ∧ (record c e b).l = b.l ∧ (record c e b).mx = b.mx := by
  unfold record
  split <;> first | exact absurd ‹_› h | exact ⟨rfl, rfl, rfl⟩ | (split <;> exact ⟨rfl, rfl, rfl⟩)

theorem record_arrL {c : Control.D} {e : Event} {b : Blk} (h : c.site = .arrL) :
    (record c e b).m = mI ∧ (record c e b).l = lI ∧ (record c e b).mx = mxI := by
  unfold record
  split <;> first | exact ⟨rfl, rfl, rfl⟩ | (exfalso; simp_all)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

/-! # The carried statistics along the trace

`CarryW sc l d`: at a state of the chain after the set-up, the carried words of the block in
progress (`d.b.m`, `d.b.l`, `d.b.mx`: `%r2492`, `%r2497`, `%r2427`) read as the statistics after
the blocks finished since the arrival at pc `w0ArrLPc` (`w0Carry`), the true maximum as an
extended real. `carryW_step`: one event keeps it. At `arrL` the words restart (`mI`, `lI`,
`mxI`); at `arrS` the block's value (`w0_block`, from the words `InvW` gives and the valid rows
`W0Valid`) becomes the carry; elsewhere the words stay. The carried sum is also a scalar word
(`Scal`), so its bytes rebuild to itself. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Assumption PTX.Kernels.FlashMlaSparseDecodeH64.Proof
  PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

theorem f32Value_mI : (f32Value 4048155338).isSome = true := by
  simp [f32Value, FloatFmt.decode, FloatFmt.layout, Layout.decode, Layout.fieldVal,
    Layout.magnitude, Layout.bias, Layout.width, FVal.num]

theorem w0_rd_mI : Rd mI (w0M0 : EReal) := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp f32Value_mI
  have h : valFloat .f32 mI = .ok (q : ℝ) := V5.Core.valFloat_b32 hq (by norm_num)
  have hc : Clean mI := ⟨rfl, fun _ _ _ => by simp [mI], fun w x hx => by
    simp only [mI, w32, Value.bits.injEq] at hx
    obtain ⟨-, rfl⟩ := hx
    simp [BitVec.toNat_ofNat]⟩
  unfold w0M0
  rw [show Value.bits 32 (BitVec.ofNat 64 4048155338) = mI from rfl, w0F_of_valFloat h]
  exact rd_of_valFloat hc h

theorem w0_rd_lI : Rd lI ((0 : ℝ) : EReal) := by
  have h : valFloat .f32 lI = .ok 0 := valFloat_zeroWord
  have hc : Clean lI := ⟨rfl, fun _ _ _ => by simp [lI], fun w x hx => by
    simp only [lI, w32, Value.bits.injEq] at hx
    obtain ⟨-, rfl⟩ := hx
    simp⟩
  exact rd_of_valFloat hc h

theorem w0_rd_mxI : Rd mxI ⊥ := rd_negInf

/-- The carried statistics of a state (valid rows). -/
@[expose]
def CarryW (sc : ℝ) (l : List Event) (d : D) : Prop :=
  d.ok = true → earlyS d.c.site = false →
    Rd d.b.m ((w0Carry sc (w0Fin l).1).1 : EReal) ∧ Rd d.b.l ((w0Carry sc (w0Fin l).1).2 : EReal) ∧
      Rd d.b.mx (w0MxCarry sc (w0Fin l).1) ∧ Scal d.b.l

theorem isStart_early {s : Site} (h : isStart s = true) : earlyS s = true := by
  cases s <;> simp [isStart, earlyS] at h ⊢

/-- A block's end (`arrS`): the carry moves to the next block's start. -/
theorem carryW_arrS {sc : ℝ} {l : List Event} {d : D} {c' : Control.D} {e : Event}
    (hx : Rd (.bits 32 (scX L)) (sc : EReal)) (hI : InvW l d) (hC : CarryW sc l d)
    (hs : d.c.site = .arrS) (hpc : e.pc = d.c.site.pc) (hv : W0Valid sc (l ++ [e])) :
    CarryW sc (l ++ [e]) (dataNext L d c' e) := by
  have hp : e.pc = w0ArrSPc := by rw [hpc, hs]; rfl
  intro hok _
  simp only [dataNext, hs] at hok ⊢
  obtain ⟨hm, hl, hmx, -⟩ := hC hok (by rw [hs]; rfl)
  have hfin : w0Fin (l ++ [e]) = ((w0Fin l).1 ++ [(w0Fin l).2], []) := by
    rw [w0Fin_snoc]; simp [hp]
  have hw : W0Ok sc (w0Words (w0Fin l).2) :=
    hv.now.1 _ (by rw [hfin]; simp)
  have hb : BlkIs d.b (w0Words (w0Fin l).2) := by
    rw [w0Fin_snd]
    exact ⟨hI.hi, hI.mw, hI.pw, hI.pm, hI.vt⟩
  obtain ⟨h1, h2, -, h4⟩ := w0_block hw hx hb hm hl hmx
  rw [hfin, w0Carry_snoc]
  have e1 : ∀ r' ∈ [2951, 467, 3243, 2950, 2955, 2885, 2880],
      lookupD (wF (scX L) .arrS d.b) r' = blkOst (scX L) d.b r' := by
    intro r' hr'
    unfold wF wcls
    exact lookupD_factsFrom hr'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1 2950 (by decide)]; exact h1
  · rw [e1 2955 (by decide)]; exact h2
  · rw [e1 2885 (by decide), w0MxCarry_snoc]; exact h4
  · rw [e1 2955 (by decide)]; exact scal_blkOst_l _ _

/-- **One event keeps the carried statistics.** -/
theorem carryW_step {sc : ℝ} {l : List Event} {d : D} {c' : Control.D} {e : Event}
    (hx : Rd (.bits 32 (scX L)) (sc : EReal)) (hI : InvW l d) (hC : CarryW sc l d)
    (hpc : e.pc = d.c.site.pc) (_hc : Control.succ P L g w d.c e = some (some c'))
    (hv : W0Valid sc (l ++ [e])) : CarryW sc (l ++ [e]) (dataNext L d c' e) := by
  by_cases hs : d.c.site = .arrS
  · exact carryW_arrS hx hI hC hs hpc hv
  intro hok hearly
  rw [dataNext_eq hs] at hok hearly ⊢
  simp only at hok hearly ⊢
  have hsucc : succOk d.c c' = true := (Bool.and_eq_true_iff.mp hok).2
  have h1 : (isStart d.c.site || d.ok) = true := (Bool.and_eq_true_iff.mp hok).1
  by_cases harr : d.c.site = .arrL
  · have hp : e.pc = w0ArrLPc := by rw [hpc, harr]; rfl
    have hn : ¬ e.pc = w0ArrSPc := by rw [hp]; unfold w0ArrLPc w0ArrSPc; decide
    have hne : ¬ (w0ArrLPc = w0ArrSPc) := by unfold w0ArrLPc w0ArrSPc; decide
    have hfin : (w0Fin (l ++ [e])).1 = [] := by
      rw [w0Fin_snoc]; simp [hp, hne]
    obtain ⟨a, b, c⟩ := record_arrL (e := e) (b := d.b) harr
    rw [hfin, a, b, c]
    exact ⟨w0_rd_mI, w0_rd_lI, w0_rd_mxI, scal_bits _ _⟩
  · have hn200 : ¬ e.pc = w0ArrLPc := fun h => harr (site_pc_200 (hpc ▸ h))
    have hn1122 : ¬ e.pc = w0ArrSPc := fun h => hs (site_pc_1122 (hpc ▸ h))
    have hfin : (w0Fin (l ++ [e])).1 = (w0Fin l).1 := by
      rw [w0Fin_snoc]; simp [hn1122, hn200]
    have he : earlyS d.c.site = false := (succOk_back hsucc hearly).resolve_right harr
    have hok' : d.ok = true := by
      rcases Bool.or_eq_true_iff.mp h1 with h | h
      · rw [isStart_early h] at he; cases he
      · exact h
    obtain ⟨a, b, c⟩ := record_stats (e := e) (b := d.b) harr
    rw [hfin, a, b, c]
    exact hC hok' he

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: consistent
public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section

/-- After the score load at pc 278. -/
theorem reachS_278 (L : Launch) (g : Nat) (x : BitVec 64) (m l mx sk : Value) (vals : List Value)
    (hl : vals.length = hiRegs.length) :
    StopFacts kernel Assumptions.all L g 279 (f_car x m l mx sk ++ hiRegs.zip vals)
        (f_sld1F x m l mx sk vals) :=
  stopFacts_of_frame rulesFrame (S := [279]) (by kernel_rfl)
    (fun _ _ => w0SegFree _) (by kernel_rfl) fun _ h =>
    (holds_append _ _ _).mpr ⟨((holds_append _ _ _).mp h).1,
      holds_zip_lookupD ((holds_append _ _ _).mp h).2 hl⟩

/-- After the score load at pc 283. -/
theorem reachS_283 (L : Launch) (g : Nat) (x : BitVec 64) (m l mx sk : Value) (vals : List Value)
    (hl : vals.length = loRegs.length) :
    StopFacts kernel Assumptions.all L g 284 (f_car x m l mx sk ++ loRegs.zip vals)
        (f_sld1T x m l mx sk vals) :=
  stopFacts_of_frame rulesFrame (S := [284]) (by kernel_rfl)
    (fun _ _ => w0SegFree _) (by kernel_rfl) fun _ h =>
    (holds_append _ _ _).mpr ⟨holds_zip_lookupD ((holds_append _ _ _).mp h).2 hl,
      ((holds_append _ _ _).mp h).1⟩

/-- After the score load at pc 280. -/
theorem reachS_280 (L : Launch) (g : Nat) (x : BitVec 64) (m l mx sk : Value) (hi : List Value)
    (vals : List Value)
    (hl : vals.length = loRegs.length) :
    StopFacts kernel Assumptions.all L g 281 (f_sld1F x m l mx sk hi ++ loRegs.zip vals)
        (f_sldw x m l mx sk vals hi) :=
  stopFacts_of_frame rulesFrame (S := [281, 282]) (by kernel_rfl)
    (fun _ _ => w0SegFree _) (by kernel_rfl) fun _ h =>
    (holds_append _ _ _).mpr ⟨holds_zip_lookupD ((holds_append _ _ _).mp h).2 hl,
      ((holds_append _ _ _).mp h).1⟩

/-- After the score load at pc 285. -/
theorem reachS_285 (L : Launch) (g : Nat) (x : BitVec 64) (m l mx sk : Value) (lo : List Value)
    (vals : List Value)
    (hl : vals.length = hiRegs.length) :
    StopFacts kernel Assumptions.all L g 286 (f_sld1T x m l mx sk lo ++ hiRegs.zip vals)
        (f_sldw x m l mx sk lo vals) :=
  reachEvent Shard0.code_tc_7 rfl fun _ h =>
    (holds_append _ _ _).mpr ⟨((holds_append _ _ _).mp ((holds_append _ _ _).mp h).1).1,
      (holds_append _ _ _).mpr
        ⟨((holds_append _ _ _).mp ((holds_append _ _ _).mp h).1).2,
          holds_zip_lookupD ((holds_append _ _ _).mp h).2 hl⟩⟩

/-- After the sink's load (pc 156): the scaled word (pc 157) is the sink word. -/
theorem reach_156 (L : Launch) (g : Nat) (x : BitVec 64) (sk v : Value) :
    LocalReach kernel Assumptions.all L g 157 (s_sink x sk v) (f_set x (SinkScale.word v)) := by
  refine LocalReach.weaken_start
    (localPathThenReach (sinkRun L g x v)
      (reachRegisterWindow rulesFrame (S :=
        [158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 170,
        171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 183, 184,
        185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196,
        197, 1836, 1837, 1838, 1839]) (by kernel_rfl)
        (fun _ _ => w0SegFree _) (by kernel_rfl) (fun _ h => h)))
    (fun _ h => ⟨h.2.2.1, h.1, trivial⟩)

/-- After the event at pc 168: the facts kept. -/
theorem reachS_168 (L : Launch) (g : Nat) (x : BitVec 64) (sk : Value) :
    StopFacts kernel Assumptions.all L g 169 (f_set x sk) (f_set x sk) :=
  stopFacts_of_frame rulesFrame (S :=
      [169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180,
      183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194,
      195, 196, 197]) (by kernel_rfl)
    (fun _ _ => w0SegFree _) (by kernel_rfl) fun _ h => h

/-- After the event at pc 181: the facts kept. -/
theorem reachS_181 (L : Launch) (g : Nat) (x : BitVec 64) (sk : Value) :
    StopFacts kernel Assumptions.all L g 182 (f_set x sk) (f_set x sk) :=
  stopFacts_of_frame rulesFrame (S :=
      [182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193,
      194, 195, 196, 197]) (by kernel_rfl)
    (fun _ _ => w0SegFree _) (by kernel_rfl) fun _ h => h

/-- After the event at pc 198: the facts kept. -/
theorem reachS_198 (L : Launch) (g : Nat) (x : BitVec 64) (sk : Value) :
    StopFacts kernel Assumptions.all L g 199 (f_set x sk) (f_set x sk) :=
  stopFacts_of_frame rulesFrame (S :=
      [199]) (by kernel_rfl)
    (fun _ _ => w0SegFree _) (by kernel_rfl) fun _ h => h

/-- After the event at pc 256: the facts kept. -/
theorem reachS_256 (L : Launch) (g : Nat) (x : BitVec 64) (m l mx sk : Value) :
    StopFacts kernel Assumptions.all L g 257 (f_car x m l mx sk) (f_car x m l mx sk) :=
  stopFacts_of_frame rulesFrame (S :=
      [257, 258, 259, 260, 261, 262, 263]) (by kernel_rfl)
    (fun _ _ => w0SegFree _) (by kernel_rfl) fun _ h => h

/-- After the event at pc 264: the facts kept. -/
theorem reachS_264 (L : Launch) (g : Nat) (x : BitVec 64) (m l mx sk : Value) :
    StopFacts kernel Assumptions.all L g 265 (f_car x m l mx sk) (f_car x m l mx sk) :=
  stopFacts_of_frame rulesFrame (S :=
      [265, 266, 267, 268, 269, 270, 271]) (by kernel_rfl)
    (fun _ _ => w0SegFree _) (by kernel_rfl) fun _ h => h

/-- After the event at pc 272: the facts kept. -/
theorem reachS_272 (L : Launch) (g : Nat) (x : BitVec 64) (m l mx sk : Value) :
    StopFacts kernel Assumptions.all L g 273 (f_car x m l mx sk) (f_car x m l mx sk) :=
  stopFacts_of_frame rulesFrame (S :=
      [273, 274]) (by kernel_rfl)
    (fun _ _ => w0SegFree _) (by kernel_rfl) fun _ h => h

/-- After the event at pc 275: the facts kept. -/
theorem reachS_275 (L : Launch) (g : Nat) (x : BitVec 64) (m l mx sk : Value) :
    StopFacts kernel Assumptions.all L g 276 (f_car x m l mx sk) (f_car x m l mx sk) :=
  stopFacts_of_frame rulesFrame (S :=
      [276, 277, 282]) (by kernel_rfl)
    (fun _ _ => w0SegFree _) (by kernel_rfl) fun _ h => h

/-- After the event at pc 286: the facts kept. -/
theorem reachS_286 (L : Launch) (g : Nat) (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) :
    StopFacts kernel Assumptions.all L g 287
      (f_sldw x m l mx sk lo hi) (f_sldw x m l mx sk lo hi) :=
  reachEvent Shard0.code_tc_8 rfl fun _ h => h

/-- After the event at pc 287: the facts kept. -/
theorem reachS_287 (L : Launch) (g : Nat) (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) :
    StopFacts kernel Assumptions.all L g 288
      (f_sldw x m l mx sk lo hi) (f_sldw x m l mx sk lo hi) :=
  stopFacts_of_frame rulesFrame (S :=
      [288]) (by kernel_rfl)
    (fun _ _ => w0SegFree _) (by kernel_rfl) fun _ h => h

/-- After the event at pc 473: the facts kept. -/
theorem reachS_473 (L : Launch) (g : Nat) (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value)
    (mw : Value) :
    StopFacts kernel Assumptions.all L g 474
      (f_pst7 x m l mx sk lo hi mw) (f_pst7 x m l mx sk lo hi mw) :=
  stopFacts_of_frame rulesFrame (S :=
      [474]) (by kernel_rfl)
    (fun _ _ => w0SegFree _) (by kernel_rfl) fun _ h => h

/-- After the event at pc 566: the facts kept. -/
theorem reachS_566 (L : Launch) (g : Nat) (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value)
    (mw : Value) (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) :
    StopFacts kernel Assumptions.all L g 567 (f_mst x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7)
        (f_mst x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7) :=
  stopFacts_of_frame rulesFrame (S :=
      [567, 568]) (by kernel_rfl)
    (fun _ _ => w0SegFree _) (by kernel_rfl) fun _ h => h

/-- After the event at pc 569: the facts kept. -/
theorem reachS_569 (L : Launch) (g : Nat) (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value)
    (mw : Value) (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) :
    StopFacts kernel Assumptions.all L g 570 (f_mst x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7)
        (f_mst x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7) :=
  stopFacts_of_frame rulesFrame (S :=
      [570]) (by kernel_rfl)
    (fun _ _ => w0SegFree _) (by kernel_rfl) fun _ h => h

/-- After the event at pc 571: the facts kept. -/
theorem reachS_571 (L : Launch) (g : Nat) (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value)
    (mw : Value) (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) :
    StopFacts kernel Assumptions.all L g 572 (f_mst x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7)
        (f_mst x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7) :=
  reachEvent Shard1.code_load_13 rfl fun _ h => h

/-- After the event at pc 704: the facts kept. -/
theorem reachS_704 (L : Launch) (g : Nat) (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value)
    (mw : Value) (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) (pm : Value) (vt : Bool) :
    StopFacts kernel Assumptions.all L g 705
      (f_ost x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt)
        (f_ost x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt) :=
  reachEvent Shard1.code_store_10 rfl fun _ h => h

/-- After the event at pc 705: the facts kept. -/
theorem reachS_705 (L : Launch) (g : Nat) (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value)
    (mw : Value) (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) (pm : Value) (vt : Bool) :
    StopFacts kernel Assumptions.all L g 706
      (f_ost x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt)
        (f_ost x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt) :=
  reachEvent Shard1.code_store_11 rfl fun _ h => h

/-- After the event at pc 706: the facts kept. -/
theorem reachS_706 (L : Launch) (g : Nat) (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value)
    (mw : Value) (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) (pm : Value) (vt : Bool) :
    StopFacts kernel Assumptions.all L g 707
      (f_ost x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt)
        (f_ost x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt) :=
  reachEvent Shard1.code_store_12 rfl fun _ h => h

/-- After the event at pc 289. -/
theorem reach_289 (L : Launch) (g : Nat)
    (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value) :
    LocalReach kernel Assumptions.all L g 290
      (s_vm x m l mx sk lo hi mw)
      (f_pst0 x m l mx sk lo hi mw) :=
  LocalReach.weaken_start (localPathThenReach (frameLocalSegment (H := factsFrom
      [2886, 2887, 2888, 2889, 2890, 2891, 2892, 2893, 2894, 2895,
      2896, 2897, 2898, 2899, 2900, 2901, 2902, 2903, 2904, 2905,
      2906, 2907, 2908, 2909, 2910, 2911, 2912, 2913, 2914, 2915,
      2916, 2917, 467, 3243, 2950, 2955, 2885, 2880]
      (lookupD (s_vm x m l mx sk lo hi mw))) rulesFrame
      (Gen.mask_run L g (lookupD (s_vm x m l mx sk lo hi mw)))
      rfl (by kernel_rfl) (by kernel_rfl)
      fun _ _ => w0SegFree _)
      (LocalReach.weaken_start (pathToEvent (frameLocalSegment (H := factsFrom
      [1009, 1010, 1011, 1012, 1013, 1014, 1015, 1016, 1018, 1019,
      1020, 1021, 1022, 1023, 1024, 1025, 1027, 1028, 1029, 1030,
      1031, 1032, 1033, 1034, 1036, 1037, 1038, 1039, 1040, 1041,
      1042, 1043, 2890, 2891, 2892, 2893, 2894, 2895, 2896, 2897,
      2898, 2899, 2900, 2901, 2902, 2903, 2904, 2905, 2906, 2907,
      2908, 2909, 2910, 2911, 2912, 2913, 2914, 2915, 2916, 2917,
      467, 3243, 2950, 2955, 2885, 2880]
      (lookupD (m_vm x m l mx sk lo hi mw))) rulesFrame
      (pk394_run L g (lookupD (m_vm x m l mx sk lo hi mw)))
      rfl (by kernel_rfl) (by kernel_rfl)
      fun _ _ => w0SegFree _)
      Shard0.code_store_0 trivial rfl fun _ _ h => h)
    (fun _ h => (holds_append _ _ _).mpr ⟨holds_lookupD (live :=
      [2886, 2887, 2888, 2889])
      h (by kernel_rfl),
      holds_lookupD (live :=
      [1009, 1010, 1011, 1012, 1013, 1014, 1015, 1016, 1018, 1019,
      1020, 1021, 1022, 1023, 1024, 1025, 1027, 1028, 1029, 1030,
      1031, 1032, 1033, 1034, 1036, 1037, 1038, 1039, 1040, 1041,
      1042, 1043, 2890, 2891, 2892, 2893, 2894, 2895, 2896, 2897,
      2898, 2899, 2900, 2901, 2902, 2903, 2904, 2905, 2906, 2907,
      2908, 2909, 2910, 2911, 2912, 2913, 2914, 2915, 2916, 2917,
      467, 3243, 2950, 2955, 2885, 2880])
      h (by kernel_rfl)⟩)))
    (fun _ h => (holds_append _ _ _).mpr ⟨holds_lookupD (live :=
      [1002, 2918, 2919, 2920, 2921, 2922, 2923, 2924, 2925, 2926,
      2927, 2928, 2929, 2930, 2931, 2932, 2933, 2934, 2935, 2936,
      2937, 2938, 2939, 2940, 2941, 2942, 2943, 2944, 2945, 2946,
      2947, 2948, 2949])
      h (by kernel_rfl),
      holds_lookupD (live :=
      [2886, 2887, 2888, 2889, 2890, 2891, 2892, 2893, 2894, 2895,
      2896, 2897, 2898, 2899, 2900, 2901, 2902, 2903, 2904, 2905,
      2906, 2907, 2908, 2909, 2910, 2911, 2912, 2913, 2914, 2915,
      2916, 2917, 467, 3243, 2950, 2955, 2885, 2880])
      h (by kernel_rfl)⟩)

/-- After the event at pc 475. -/
theorem reach_475 (L : Launch) (g : Nat)
    (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value) :
    LocalReach kernel Assumptions.all L g 476
      (f_pst7 x m l mx sk lo hi mw)
      (f_pld0 x m l mx sk lo hi mw) :=
  LocalReach.weaken_start (pathToEvent (frameLocalSegment (H := factsFrom
      [1011, 1012, 1013, 1014, 1015, 1016, 1018, 1019, 1020, 1021,
      1022, 1023, 1024, 1025, 1027, 1028, 1029, 1030, 1031, 1032,
      1033, 1034, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043,
      467, 3243, 2950, 2955, 2885, 2880]
      (lookupD (f_pst7 x m l mx sk lo hi mw))) rulesFrame
      (pk476_run L g (lookupD (f_pst7 x m l mx sk lo hi mw)))
      rfl (by kernel_rfl) (by kernel_rfl)
      fun _ _ => w0SegFree _)
      Shard0.code_load_5 trivial rfl fun _ _ h => h)
    (fun _ h => (holds_append _ _ _).mpr ⟨holds_lookupD (live :=
      [1009, 1010])
      h (by kernel_rfl),
      holds_lookupD (live :=
      [1011, 1012, 1013, 1014, 1015, 1016, 1018, 1019, 1020, 1021,
      1022, 1023, 1024, 1025, 1027, 1028, 1029, 1030, 1031, 1032,
      1033, 1034, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043,
      467, 3243, 2950, 2955, 2885, 2880])
      h (by kernel_rfl)⟩)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section

/-- After the event at pc 512. -/
theorem reach_512 (L : Launch) (g : Nat)
    (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
        (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) :
    LocalReach kernel Assumptions.all L g 513
      (s_pld7 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7)
      (f_mst x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7) :=
  LocalReach.weaken_start (localPathThenReach (frameLocalSegment (H := factsFrom
      [3292, 3296, 3284, 3288, 3276, 3280, 3268, 3272, 3260, 3264,
      3252, 3256, 3242, 3247, 467, 3243, 2950, 2955, 2885, 2880]
      (lookupD (s_pld7 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7))) rulesFrame
      (PeerSum.run 7 L g (lookupD (s_pld7 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7)))
      rfl (by kernel_rfl) (by kernel_rfl)
      fun _ _ => w0SegFree _)
      (LocalReach.weaken_start (pathToEvent (frameLocalSegment (H := factsFrom
      [3300, 3304, 3292, 3296, 3284, 3288, 3276, 3280, 3268, 3272,
      3260, 3264, 3252, 3256, 3242, 3247, 467, 3243, 2950, 2955,
      2885, 2880]
      (lookupD (f_pld8 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7))) rulesFrame
      (Gen.rmax_run L g (lookupD (f_pld8 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7)))
      rfl (by kernel_rfl) (by kernel_rfl)
      fun _ _ => w0SegFree _)
      Shard1.code_store_8 trivial rfl fun _ _ h => h)
    (fun _ h => (holds_append _ _ _).mpr ⟨holds_lookupD (live :=
      [467, 3242, 3247, 3252, 3256, 3260, 3264, 3268, 3272, 3276,
      3280, 3284, 3288, 3292, 3296, 3300, 3304])
      h (by kernel_rfl),
      holds_lookupD (live :=
      [3300, 3304, 3292, 3296, 3284, 3288, 3276, 3280, 3268, 3272,
      3260, 3264, 3252, 3256, 3242, 3247, 467, 3243, 2950, 2955,
      2885, 2880])
      h (by kernel_rfl)⟩)))
    (fun _ h => (holds_append _ _ _).mpr ⟨holds_lookupD (live :=
      [1042, 1043, 3173, 3174, 3176])
      h (by kernel_rfl),
      holds_lookupD (live :=
      [3292, 3296, 3284, 3288, 3276, 3280, 3268, 3272, 3260, 3264,
      3252, 3256, 3242, 3247, 467, 3243, 2950, 2955, 2885, 2880])
      h (by kernel_rfl)⟩)

/-- After the event at pc 572. -/
theorem reach_572 (L : Launch) (g : Nat)
    (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
        (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) (pm : Value) :
    LocalReach kernel Assumptions.all L g 573
      (s_mld x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm)
      (f_vote x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm) :=
  LocalReach.weaken_start (pathToEvent (frameLocalSegment (H := factsFrom
      [3300, 3304, 3292, 3296, 3284, 3288, 3276, 3280, 3268, 3272,
      3260, 3264, 3252, 3256, 3242, 3247, 467, 3243, 2950, 2955,
      2880]
      (lookupD (s_mld x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm))) rulesFrame
      (mld_run L g (lookupD (s_mld x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm)))
      rfl (by kernel_rfl) (by kernel_rfl)
      fun _ _ => w0SegFree _)
      Shard1.code_vote_0 trivial rfl fun _ _ h => h)
    (fun _ h => (holds_append _ _ _).mpr ⟨holds_lookupD (live :=
      [1109, 1110, 2885, 2950])
      h (by kernel_rfl),
      holds_lookupD (live :=
      [3300, 3304, 3292, 3296, 3284, 3288, 3276, 3280, 3268, 3272,
      3260, 3264, 3252, 3256, 3242, 3247, 467, 3243, 2950, 2955,
      2880])
      h (by kernel_rfl)⟩)

/-- After the vote's two arms (pc 586): the P run to the first P store. -/
theorem reach_join (L : Launch) (g : Nat)
    (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
        (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) (pm : Value) (vt : Bool) :
    LocalReach kernel Assumptions.all L g 586
      (f_join x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt)
      (f_ost x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt) :=
  LocalReach.weaken_start (pathToEvent (frameLocalSegment (H := factsFrom
      [2950, 2951, 2885, 467, 3243, 2880]
      (lookupD (f_join x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt))) rulesFrame
      (Gen.pw_run L g (lookupD (f_join x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt)))
      rfl (by kernel_rfl) (by kernel_rfl)
      fun _ _ => w0SegFree _)
      Shard1.code_store_9 trivial rfl fun _ _ h => h)
    (fun _ h => (holds_append _ _ _).mpr ⟨holds_lookupD (live :=
      [2950, 2951, 2955, 3242, 3243, 3247, 3252, 3256, 3260, 3264,
      3268, 3272, 3276, 3280, 3284, 3288, 3292, 3296, 3300, 3304])
      h (by kernel_rfl),
      holds_lookupD (live :=
      [2950, 2951, 2885, 467, 3243, 2880])
      h (by kernel_rfl)⟩)

set_option maxRecDepth 100000 in
/-- The control code after the vote (pcs 579-580): the moved one for the factor and the
negated vote, from any values of the carried registers. -/
theorem seg_vote (L : Launch) (g : Nat) (vt : Bool) (V : Nat → Value) :
    SegU kernel Assumptions.all L g 579 ((1, .pred vt) :: factsFrom
      [109, 479, 1112, 2885, 3300, 3304, 3292, 3296, 3284, 3288,
      3276, 3280, 3268, 3272, 3260, 3264, 3252, 3256, 3242, 3247,
      467, 3243, 2950, 2955, 2880]
      V) 581
      ((Regs.w0VoteFalse, .pred (!vt)) :: (2951, .bits 32 (BitVec.ofNat 64 1065353216)) ::
        factsFrom
      [109, 479, 1112, 2885, 3300, 3304, 3292, 3296, 3284, 3288,
      3276, 3280, 3268, 3272, 3260, 3264, 3252, 3256, 3242, 3247,
      467, 3243, 2950, 2955, 2880]
        V) := by
  exact SegU.of_seg
    (prepareVote vt (by simp [factsFrom]) (by simp [factsFrom]))

/-- After the vote (pc 578): both arms of the branch at pc 581 reach the P run. -/
theorem reach_578 (L : Launch) (g : Nat)
    (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
        (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) (pm : Value) (vt : Bool) :
    LocalReach kernel Assumptions.all L g 579
      ((1, .pred vt) :: f_vote x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm)
      ((f_ost x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt)) := by
  refine LocalReach.weaken_start (F := (1, .pred vt) :: factsFrom
      [109, 479, 1112, 2885, 3300, 3304, 3292, 3296, 3284, 3288,
      3276, 3280, 3268, 3272, 3260, 3264, 3252, 3256, 3242, 3247,
      467, 3243, 2950, 2955, 2880]
      (lookupD (f_vote x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm)))
    (deferredPathThenReach (q := 581)
      (G := (Regs.w0VoteFalse, .pred (!vt)) :: f_vh x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm)
      (seg_vote L g vt _) ?_)
    (fun _ h => ⟨h.1, holds_lookupD (live :=
      [109, 479, 1112, 2885, 3300, 3304, 3292, 3296, 3284, 3288,
      3276, 3280, 3268, 3272, 3260, 3264, 3252, 3256, 3242, 3247,
      467, 3243, 2950, 2955, 2880]) h.2 (by kernel_rfl)⟩)
  cases vt
  · exact deferredPathThenReach (branchLocal true Wg0V5.voteBranchCode bra_rule (w0SegFree 581))
      (LocalReach.weaken_start
        (reach_join L g x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm false)
        (fun _ h => (holds_append _ _ _).mpr ⟨holds_lookupD (live := [2950, 2951]) h
        (by kernel_rfl), holds_lookupD (live :=
      [2885, 3300, 3304, 3292, 3296, 3284, 3288, 3276, 3280, 3268,
      3272, 3260, 3264, 3252, 3256, 3242, 3247, 467, 3243, 2955,
      2880]) h
        (by kernel_rfl)⟩))
  · exact deferredPathThenReach (branchLocal false Wg0V5.voteBranchCode bra_rule (w0SegFree 581))
      (LocalReach.weaken_start (localPathThenReach (frameLocalSegment (H := factsFrom
      [2885, 3300, 3304, 3292, 3296, 3284, 3288, 3276, 3280, 3268,
      3272, 3260, 3264, 3252, 3256, 3242, 3247, 467, 3243, 2955,
      2880]
      (lookupD (f_vh x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm))) rulesFrame
      (vt_run L g (lookupD (f_vh x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm)))
      rfl (by kernel_rfl) (by kernel_rfl)
      fun _ _ => w0SegFree _)
        (LocalReach.weaken_start
          (reach_join L g x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm true) fun _ h => h))
        (fun _ h => (holds_append _ _ _).mpr ⟨holds_lookupD (live :=
      [479, 2950])
      h (by kernel_rfl),
      holds_lookupD (live :=
      [2885, 3300, 3304, 3292, 3296, 3284, 3288, 3276, 3280, 3268,
      3272, 3260, 3264, 3252, 3256, 3242, 3247, 467, 3243, 2955,
      2880])
      h (by kernel_rfl)⟩))

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

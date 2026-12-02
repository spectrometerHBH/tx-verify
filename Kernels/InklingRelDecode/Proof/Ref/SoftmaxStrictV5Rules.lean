-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5RulesE
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5RulesF

/-! ## Ref.SoftmaxStrictV5Rules -/

section

public section

/-! # The transfers of the softmax's table are sound (pure V5)

`rules_ok`: `RulesOk L g` (`Ref/SoftmaxStrictV5Lane.lean`) for a nonzero scale (`ScaleOk`).

A decidable scan of the domain (`scan_ok`) pins every instruction with a transfer to one of the
shapes of `RulesC`/`RulesD` (`shapeB`), or to a software `exp2` site, a single reading, a pack
of `fpackPcs` or a transfer of 64-bit data (`p64Rule`, `RulesF`), and every instruction without
one away from those and from the bf16 conversions (`bfFree`). Each shape is then the lemma of its
kind; the lemmas under `SiteR` hold under the stronger `SiteS`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict
open PTX PTX.Assumption PTX.V5.Cert PTX.V5.Core

noncomputable section

variable {L : Launch} {g : Nat}

/-! ## The pcs of the lane facts -/

theorem lane_pcs {pc : Nat} {i : Instr} (hd : inDom pc = true)
    (hemu : Assumptions.emuSites.contains pc = false) (hc : kernel.code[pc]? = some i) :
    (declineOp i.op = true → declinePc pc = true) ∧ (packOp i.op = true → packPc pc = true) ∧
      ((halfSrcs i.op).isSome = true → halfPc pc = true) := by
  have hr := inDom_range hd
  have hb : ((574 ≤ pc && pc < 2331) || (2560 ≤ pc && pc < 2853)) = true := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [declinePc, hb, hemu, hc, h, Bool.true_and, Bool.not_false]
  · simp only [packPc, hb, hemu, hc, h, Bool.true_and, Bool.not_false]
  · simp only [halfPc, hb, hemu, hc, h, Bool.true_and, Bool.not_false]

/-- The transfer at a pc of no special kind. -/
theorem ruleAt_plain {pc : Nat} {op : Op} (hemu : Assumptions.emuSites.contains pc = false)
    (h6 : pc ≠ 600) (h8 : pc ≠ 807) (h2 : pc ≠ 2562) (hfp : fpackPcs.contains pc = false)
    (hp : p64Rule (shAt · pc) op = none) :
    ruleAt pc op = match op with
      | .float f => floatRule f
      | op => moveRule op := by
  have hs : (pc == 600 || pc == 807 || pc == 2562) = false := by simp [h6, h8, h2]
  simp only [ruleAt, ruleAtWith, hemu, hfp, hs, hp, Bool.false_eq_true, ↓reduceIte]
  cases op <;> rfl

/-- **The shapes of the transfers are sound.** -/
theorem shape_sound {pc : Nat} {ins : Instr} {r : TypedLocalRule}
    (hc : kernel.code[pc]? = some ins) (hd : inDom pc = true)
    (hemu : Assumptions.emuSites.contains pc = false) (h6 : pc ≠ 600) (h8 : pc ≠ 807)
    (h2 : pc ≠ 2562) (hfp : fpackPcs.contains pc = false) (hp : p64Rule (shAt · pc) ins.op = none)
    (hsh : shapeB ins = true)
    (hr : ruleAt pc ins.op = some r) : r.Sound Assumptions.all L g pc ins (SiteR L g) := by
  rw [ruleAt_plain hemu h6 h8 h2 hfp hp] at hr
  obtain ⟨hdp, hpp, hhp⟩ := lane_pcs hd hemu hc
  obtain ⟨gd, op⟩ := ins
  cases gd with
  | some _ => simp [shapeB] at hsh
  | none =>
  cases op with
  | float f =>
    simp only [shapeB] at hsh
    split at hsh
    · rename_i d a b _ _
      rcases Bool.or_eq_true _ _ ▸ hsh with h1 | h1
      · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1
        obtain ⟨⟨ho, ha⟩, hb⟩ := h1
        rcases ho with (rfl | rfl) | rfl
        · replace hr : floatRule (decl1F .add d a b) = some r := hr
          rw [show floatRule (decl1F .add d a b) = some (TypedLocalRule.write
            ((regsOf [a, b]).map (·, .floatData .f32)) d (.floatData .f32)) from rfl] at hr
          cases hr
          exact decline1_sound (Or.inl rfl) ha hb hemu (hdp rfl) hc
        · replace hr : floatRule (decl1F .sub d a b) = some r := hr
          rw [show floatRule (decl1F .sub d a b) = some (TypedLocalRule.write
            ((regsOf [a, b]).map (·, .floatData .f32)) d (.floatData .f32)) from rfl] at hr
          cases hr
          exact decline1_sound (Or.inr (Or.inl rfl)) ha hb hemu (hdp rfl) hc
        · replace hr : floatRule (decl1F .mul d a b) = some r := hr
          rw [show floatRule (decl1F .mul d a b) = some (TypedLocalRule.write
            ((regsOf [a, b]).map (·, .floatData .f32)) d (.floatData .f32)) from rfl] at hr
          cases hr
          exact decline1_sound (Or.inr (Or.inr rfl)) ha hb hemu (hdp rfl) hc
      · split at h1
        · rename_i a' b' _
          obtain rfl := beq_iff_eq.mp h1
          replace hr : floatRule (decl2F d a' b') = some r := hr
          rw [show floatRule (decl2F d a' b') = some (TypedLocalRule.write
            [(a', .floatDataPair), (b', .floatDataPair)] d .floatDataPair) from rfl] at hr
          cases hr
          exact decline2_sound hemu (hdp rfl) hc
        · cases h1
    · rename_i d a _ _
      obtain rfl := beq_iff_eq.mp hsh
      replace hr : floatRule (ex2F d a) = some r := hr
      rw [show floatRule (ex2F d a) = some (TypedLocalRule.write
        ((regsOf [.reg a]).map (·, .floatData .f32)) d (.floatData .f32)) from rfl] at hr
      cases hr
      exact ex2_sound hemu
    · cases hsh
  | cvt c =>
    simp only [shapeB] at hsh
    split at hsh
    · rename_i a b _
      obtain ⟨d, rfl⟩ : ∃ d, c = bf16PackInstr d a b := ⟨c.d, beq_iff_eq.mp hsh⟩
      replace hr : moveRule (.cvt (bf16PackInstr d a b)) = some r := hr
      rw [show moveRule (.cvt (bf16PackInstr d a b)) =
        some (TypedLocalRule.write [] d (.dat 4)) from rfl] at hr
      cases hr
      exact pack_sound hemu (hpp rfl) hc
    · rename_i a _
      obtain ⟨d, rfl⟩ : ∃ d, c = bf16Widen d (.reg a) := ⟨c.d, beq_iff_eq.mp hsh⟩
      replace hr : moveRule (.cvt (bf16Widen d (.reg a))) = some r := hr
      rw [show moveRule (.cvt (bf16Widen d (.reg a))) =
        some (TypedLocalRule.write [] d (.floatData .f32)) from rfl] at hr
      cases hr
      exact widen_sound hemu (hhp rfl) hc
    · cases hsh
  | move m =>
    simp only [shapeB] at hsh
    split at hsh
    · rename_i lo hj a _ _
      obtain rfl := beq_iff_eq.mp hsh
      replace hr : moveRule (.move (unpack32 lo hj a)) = some r := hr
      rw [show moveRule (.move (unpack32 lo hj a)) = some
        { length := 1, needs := [], outputs := [], clobbers := [lo, hj] } from rfl] at hr
      cases hr
      exact unpack_sound hemu (hhp rfl) hc
    · rename_i d a b _ _
      obtain rfl := beq_iff_eq.mp hsh
      replace hr : moveRule (.move (pack32 d a b)) = some r := hr
      rw [show moveRule (.move (pack32 d a b)) = some
        { length := 1, needs := [], outputs := [], clobbers := [d] } from rfl] at hr
      cases hr
      exact pack32_sound hemu (hhp rfl) hc
    · cases hsh
  | _ => simp [shapeB] at hsh

/-! ## The transfers are sound -/

/-- **The transfers of the table are sound** (`RulesOk`), for a nonzero scale and sound packs of
two data into a pair. -/
theorem rules_ok {L : Launch} {g : Nat} (hsc : ScaleOk L) : RulesOk L g := by
  refine ⟨fun {pc ins r} hc hd hr => ?_, fun {pc ins} hc hd _ hr _ => ?_⟩
  · have mono : r.Sound Assumptions.all L g pc ins (SiteR L g) →
        r.Sound Assumptions.all L g pc ins (SiteS L g) := fun h => sound_mono h fun _ h => h.1
    have h := scanIns_of hc hd
    simp only [scanIns, hr] at h
    by_cases he : Assumptions.emuSites.contains pc = true
    · have hr' : ruleAt pc ins.op = emuRule pc := by
        simp only [ruleAt, ruleAtWith, he, ↓reduceIte]
      exact mono (emu_sound he (hr' ▸ hr))
    have he' : Assumptions.emuSites.contains pc = false := by simpa using he
    simp only [he', Bool.false_eq_true, ↓reduceIte] at h
    by_cases h6 : pc = 600
    · subst h6
      simp only [beq_self_eq_true, ↓reduceIte] at h
      obtain rfl := isF_eq h
      replace hr : some (TypedLocalRule.write ((regsOf [.reg 804, .reg 525]).map
        (·, .floatData .f32)) 805 (.floatData .f32)) = some r := hr
      cases hr
      exact mono (single600_sound hsc)
    by_cases h8 : pc = 807
    · subst h8
      simp only [beq_self_eq_true, ↓reduceIte, show (807 == 600) = false from rfl,
        Bool.false_eq_true] at h
      obtain rfl := isF_eq h
      replace hr : some (TypedLocalRule.write ((regsOf [.reg 498]).map
        (·, .floatData .f32)) 499 (.floatData .f32)) = some r := hr
      cases hr
      exact mono single807_sound
    by_cases h2 : pc = 2562
    · subst h2
      simp only [beq_self_eq_true, ↓reduceIte, show (2562 == 600) = false from rfl,
        show (2562 == 807) = false from rfl, Bool.false_eq_true] at h
      obtain rfl := isF_eq h
      replace hr : some (TypedLocalRule.write ((regsOf [.reg 1915]).map
        (·, .floatData .f32)) 1759 (.floatData .f32)) = some r := hr
      cases hr
      exact mono single2562_sound
    have n6 : (pc == 600) = false := by simpa using h6
    have n8 : (pc == 807) = false := by simpa using h8
    have n2 : (pc == 2562) = false := by simpa using h2
    simp only [n6, n8, n2, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at h
    have hs : (pc == 600 || pc == 807 || pc == 2562) = false := by simp [n6, n8, n2]
    by_cases hf : fpackPcs.contains pc = true
    · have hr' : ruleAt pc ins.op = fpackRule (shAt · pc) ins.op := by
        simp only [ruleAt, ruleAtWith, he', hs, hf, Bool.false_eq_true, ↓reduceIte]
      exact fpack_sound he' (hr' ▸ hr)
    have hf' : fpackPcs.contains pc = false := by simpa using hf
    obtain ⟨hdp, -, -⟩ := lane_pcs hd he' hc
    cases hp : p64Rule (shAt · pc) ins.op with
    | some r' =>
      have hr' : ruleAt pc ins.op = some r' := by
        simp only [ruleAt, ruleAtWith, he', hs, hf', hp, Bool.false_eq_true, ↓reduceIte]
      rw [hr'] at hr
      cases hr
      exact p64_sound hc he' h6 h8 h2 hdp hp
    | none =>
    rcases h with (h | h) | h
    · exact absurd h hf
    · simp [hp] at h
    · exact mono (shape_sound hc hd he' h6 h8 h2 hf' hp h hr)
  · have h := scanIns_of hc hd
    simp only [scanIns, hr, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨⟨he, h6⟩, h8⟩, h2⟩, hb⟩ := h
    exact op_rules he h6 h8 h2 hb

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict

end
end

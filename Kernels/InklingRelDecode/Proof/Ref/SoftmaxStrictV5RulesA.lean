-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Cert.TypedRun
public import Lemmas.V5.Machine
public import Lemmas.Hw.Register.EventRegFrame
public import Lemmas.V5.Step.OutRun
public import Kernels.InklingRelDecode.Assumptions

/-! ## Ref.SoftmaxStrictV5RulesA -/

section

public section

/-! # Value facts for the softmax's strict transfers (pure V5)

The facts of floating data (`V5.Cert.FloatDatum`) the transfers of `ruleAt` read:

* an `.f32` or `.bf16` datum reads in the extended reals as a number or declines on a NaN, never a
  fault (`readEReal_datum`); every IEEE pattern decodes (`decode_ieee`);
* the results the assumptions and Core's table write are data (`erealValue_datum`,
  `toValue_datum`);
* Core's tables of `ex2.approx.ftz.f32`, `neg.f32` and `lg2.approx.ftz.f32` have a row for every
  datum the exact readings decline (`ex2_lane`, `neg_lane`, `lg2_lane` with `lg2_nonpos`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict
open PTX PTX.Assumption PTX.V5.Cert

noncomputable section

/-! ## Reading data -/

theorem decode_ieee {fmt : FloatFmt} (hf : fmt = .f32 ∨ fmt = .bf16) (n : Nat) :
    ∃ c, fmt.layout.decode n = some c := by
  have hne : ∀ (p q : Prop) [Decidable p] [Decidable q] (a b c : FVal),
      (if p then (if q then some a else some b) else some c) ≠ none := by
    intro p q _ _ a b c
    split_ifs <;> simp
  rcases h : fmt.layout.decode n with _ | c
  · rcases hf with rfl | rfl <;> exact absurd h (hne _ _ _ _ _)
  · exact ⟨c, rfl⟩

/-- A datum of an IEEE format classifies. -/
theorem classify_datum {fmt : FloatFmt} (hf : fmt = .f32 ∨ fmt = .bf16) {v : Value}
    (h : FloatDatum fmt v) : ∃ c, classify fmt v = .ok c := by
  rcases h with ⟨hb, hp⟩ | rfl
  · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hp
    obtain ⟨c, hc⟩ := decode_ieee hf n
    refine ⟨c, ?_⟩
    cases v with
    | nan f => simp [Value.bitPattern] at hn
    | _ => simp only [classify, hn, hb, ite_true, hc, pure, Except.pure]
  · exact ⟨.nan none, by simp [classify, pure, Except.pure]⟩

theorem readEReal_eq_ofDatum {fmt : FloatFmt} {v : Value} (h : ∀ x, v ≠ .float fmt x) :
    readEReal fmt v = readEReal.ofDatum (classify fmt v) := by
  cases v with
  | float f x =>
    by_cases hf : f = fmt
    · subst hf; exact absurd rfl (h x)
    · simp [readEReal, hf]
  | _ => rfl

/-- **A datum reads as an extended real or declines (a NaN)**, never a fault. -/
theorem readEReal_datum {fmt : FloatFmt} (hf : fmt = .f32 ∨ fmt = .bf16) {v : Value}
    (h : FloatDatum fmt v) :
    (readEReal fmt v = none ∧ ∃ b, classify fmt v = .ok (.nan b)) ∨
      ∃ x, readEReal fmt v = some (.ok x) := by
  by_cases hv : ∃ x, v = .float fmt x
  · obtain ⟨x, rfl⟩ := hv
    exact .inr ⟨x, by simp [readEReal, pure, Except.pure]⟩
  · push Not at hv
    rw [readEReal_eq_ofDatum hv]
    obtain ⟨c, hc⟩ := classify_datum hf h
    rw [hc]
    rcases c with neg | q | neg | p
    · exact .inr ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
    · exact .inl ⟨rfl, _, rfl⟩

/-- A register operand holding a datum reads as an extended real or declines. -/
theorem readOpnd_datum {fmt : FloatFmt} (hf : fmt = .f32 ∨ fmt = .bf16) {t : TState} {r : Nat}
    {v : Value} (hr : t.regs r = some v) (h : FloatDatum fmt v) :
    readERealOpnd t fmt (.reg r) = none ∨ ∃ x, readERealOpnd t fmt (.reg r) = some (.ok x) := by
  rw [V5.Step.readERealOpnd_reg hr]
  rcases readEReal_datum hf h with ⟨h1, _⟩ | h1
  · exact .inl h1
  · exact .inr h1

/-- A `0f` constant reads as an extended real or declines. -/
theorem readOpnd_imm {t : TState} (b : Nat) :
    readERealOpnd t .f32 (.f32imm b) = none ∨
      ∃ x, readERealOpnd t .f32 (.f32imm b) = some (.ok x) := by
  simp only [readERealOpnd]
  rcases readEReal_datum (Or.inl rfl) (v := .bits 32 (BitVec.ofNat 64 b))
      (.inl ⟨rfl, rfl⟩) with ⟨h1, _⟩ | h1
  · exact .inl h1
  · exact .inr h1

/-! ## Data written -/

theorem toValue_datum (c : FVal) : FloatDatum .f32 (c.toValue .f32) := by
  rcases c with neg | q | neg | p
  · cases neg
    · exact .inl ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
  · cases p
    · exact .inr rfl
    · exact .inl ⟨rfl, rfl⟩

theorem float_datum (x : ℝ) : FloatDatum .f32 (.float .f32 x) := .inl ⟨rfl, rfl⟩

theorem erealValue_datum (x : EReal) : FloatDatum .f32 (erealValue .f32 x) := by
  unfold erealValue
  split_ifs
  · exact toValue_datum _
  · exact toValue_datum _
  · exact float_datum _

theorem erealValue_bf16_pattern (x : EReal) :
    (erealValue .bf16 x).bitPattern.isSome = true := by
  unfold erealValue
  split_ifs <;> rfl

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict
open PTX PTX.Assumption PTX.V5.Cert

noncomputable section

/-! ## Core's tables of the approximations -/

/-- `ex2.approx.ftz.f32 d, a`. -/
abbrev ex2F (d a : Nat) : FloatInstr :=
  { op := .ex2, ty := ⟨.f32, 1⟩, mode := .approx, ftz := true, dsts := [some d], srcs := [.reg a] }

/-- `lg2.approx.ftz.f32 d, a`. -/
abbrev lg2F (d a : Nat) : FloatInstr :=
  { op := .lg2, ty := ⟨.f32, 1⟩, mode := .approx, ftz := true, dsts := [some d], srcs := [.reg a] }

theorem ex2_lane (d a : Nat) (x : FVal) (h : ∀ q, x ≠ .fin q) :
    ∃ o, (ex2F d a).lane [x] = some (.val o) := by
  cases x with
  | zero n => cases n <;> exact ⟨_, rfl⟩
  | fin q => exact absurd rfl (h q)
  | inf n => cases n <;> exact ⟨_, rfl⟩
  | nan b => exact ⟨_, rfl⟩

/-- Core's rule of a one-source approximation on a register that classifies. -/
theorem execLocal_approx1 {L : Launch} {g : Nat} {t : TState} {f : FloatInstr} {d a : Nat}
    {v : Value} {c : FVal} {o : FVal}
    (hf : f = ex2F d a ∨ f = lg2F d a) (ha : t.regs a = some v)
    (hc : classify .f32 v = .ok c) (hl : f.lane [c] = some (.val o)) :
    execLocal L g t (.float f) = .ok (PTX.next (setReg t d (o.toValue .f32))) := by
  rcases hf with rfl | rfl <;>
  · rw [V5.Cert.execLocal_float rfl]
    simp [execFloat, boolCombine, readValue, readReg, ha, FloatFmt.bytes, floatLane, hc, hl,
      pure, Except.pure, bind, Except.bind]

/-! ### The logarithm's table on numbers that are not positive -/

theorem encode_f32_neg {y : ℝ} (hy : y < 0) :
    ∃ F, F ≤ FloatFmt.f32.maxField ∧ FloatFmt.f32.encode y = 2 ^ 31 + F := by
  rw [FloatFmt.encode_eq]
  have e : FloatFmt.f32.expBits + FloatFmt.f32.mantBits = 31 := rfl
  simp only [e, hy, ite_true]
  have hle := Nat.findGreatest_le (P := fun F => (FloatFmt.f32.magnitude F : ℝ) ≤ |y|)
    FloatFmt.f32.maxField
  split_ifs with h
  · exact ⟨_, h.1, rfl⟩
  · exact ⟨_, hle, rfl⟩

theorem magnitude_pos {F : Nat} (hz : F ≠ 0) : (0 : ℚ) < Layout.magnitude 8 23 F := by
  have := Layout.magnitude_strictMono 8 23 (Nat.pos_of_ne_zero hz)
  simpa [Layout.magnitude_zero] using this

theorem decode_f32_neg {F : Nat} (hF : F < 2 ^ 31) :
    ∃ c, FloatFmt.f32.layout.decode (2 ^ 31 + F) = some c ∧ ∀ q, c = .fin q → q < 0 := by
  have h1 : (2147483648 + F) % 4294967296 = 2147483648 + F := Nat.mod_eq_of_lt (by omega)
  have h2 : (2147483648 + F) % 2147483648 = F := by omega
  have h3 : (2147483648 + F) / 2147483648 % 2 = 1 := by omega
  simp only [FloatFmt.layout, Layout.decode, Layout.width, ite_true, Nat.reduceAdd, Nat.reducePow,
    h1, h2, h3, Bool.true_and, beq_self_eq_true]
  split_ifs with ha hb
  · exact ⟨_, rfl, nofun⟩
  · exact ⟨_, rfl, nofun⟩
  · refine ⟨_, rfl, fun q hq => ?_⟩
    by_cases hz : F = 0
    · simp [Layout.fieldVal, hz] at hq
    · simp only [Layout.fieldVal, hz, ↓reduceIte, FVal.fin.injEq] at hq
      have hp := magnitude_pos hz
      rw [← hq]
      linarith

theorem classify_f32_neg {y : ℝ} (hy : y < 0) :
    ∃ c, classify .f32 (.float .f32 y) = .ok c ∧ ∀ q, c = .fin q → q < 0 := by
  obtain ⟨F, hF, hn⟩ := encode_f32_neg hy
  obtain ⟨c, hc, hq⟩ := decode_f32_neg (F := F) (lt_of_le_of_lt hF (by decide))
  have hc' : FloatFmt.f32.layout.decode (2147483648 + F) = some c := by simpa using hc
  refine ⟨c, ?_, hq⟩
  simp [classify, Value.bitPattern, hn, Value.bytes, hc', pure, Except.pure]

theorem decode_f32_fin_ne {n : Nat} {q : ℚ} (h : FloatFmt.f32.layout.decode n = some (.fin q)) :
    q ≠ 0 := by
  simp only [FloatFmt.layout, Layout.decode, Layout.width, ite_true, Nat.reduceAdd,
    Nat.reducePow, Layout.fieldVal] at h
  split_ifs at h with h1 h2 h3 h4
  · cases h
  · cases h
  · cases h
  · simp only [Option.some.injEq, FVal.fin.injEq] at h
    have := magnitude_pos h3
    subst h
    linarith
  · simp only [Option.some.injEq, FVal.fin.injEq] at h
    have := magnitude_pos h3
    subst h
    exact this.ne'

theorem classify_fin_ne {v : Value} {q : ℚ} (h : classify .f32 v = .ok (.fin q)) : q ≠ 0 := by
  cases v with
  | nan f =>
    simp only [classify] at h
    split_ifs at h
    all_goals cases h
  | _ =>
    simp only [classify] at h
    split at h
    · split_ifs at h
      · split at h
        · rename_i hd
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          exact decode_f32_fin_ne hd
        · cases h
    · cases h

/-- A datum the exact logarithm declines is no positive number. -/
theorem lg2_nonpos {va : Value} {c : FVal} {x : EReal} (hc : classify .f32 va = .ok c)
    (hx : readEReal .f32 va = some (.ok x)) (h0 : ¬(0 < x ∧ x ≠ ⊤)) :
    ∀ q, c = .fin q → q < 0 := by
  intro q hq
  subst hq
  have hne := classify_fin_ne hc
  by_cases hf : ∃ y, va = .float .f32 y
  · obtain ⟨y, rfl⟩ := hf
    simp only [readEReal, ↓reduceIte, pure, Except.pure, Option.some.injEq, Except.ok.injEq] at hx
    subst hx
    rcases lt_trichotomy y 0 with hl | hz | hg
    · obtain ⟨c', hc', hq'⟩ := classify_f32_neg hl
      rw [hc'] at hc
      cases hc
      exact hq' q rfl
    · subst hz
      rw [V5.Step.classify_f32_zero] at hc
      cases hc
    · exact absurd ⟨by exact_mod_cast hg, EReal.coe_ne_top _⟩ h0
  · push Not at hf
    rw [readEReal_eq_ofDatum hf, hc] at hx
    simp only [readEReal.ofDatum, pure, Except.pure, Option.some.injEq, Except.ok.injEq] at hx
    subst hx
    by_contra hqn
    exact h0 ⟨by
      have : (0 : ℚ) < q := lt_of_le_of_ne (not_lt.mp hqn) (Ne.symm hne)
      exact_mod_cast this, EReal.coe_ne_top _⟩

theorem lg2_lane (d a : Nat) (c : FVal) (h : ∀ q, c = .fin q → q < 0) :
    ∃ o, (lg2F d a).lane [c] = some (.val o) := by
  cases c with
  | zero n => cases n <;> exact ⟨_, rfl⟩
  | inf n => cases n <;> exact ⟨_, rfl⟩
  | nan b => exact ⟨_, rfl⟩
  | fin q =>
    have hq := h q rfl
    by_cases hs : FloatFmt.f32.layout.subnormal q = true
    · simp [FloatInstr.lane, FloatInstr.approx, FloatInstr.flushIn, FloatInstr.approxTable?,
        FloatInstr.rule, FloatInstr.srcFmt, Layout.flush, lg2Table, ACls.of, hs, hq]
      exact ⟨_, rfl⟩
    · simp [FloatInstr.lane, FloatInstr.approx, FloatInstr.flushIn, FloatInstr.approxTable?,
        FloatInstr.rule, FloatInstr.srcFmt, Layout.flush, lg2Table, ACls.of, hs, hq]
      exact ⟨_, rfl⟩

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict

end
end

/-! ## Ref.SoftmaxStrictV5RulesB -/

section

public section

/-! # The assumption dispatch at the softmax's instructions (pure V5)

* `segFree_pc`: no assumption takes a segment outside the software `exp2` blocks;
* `findSome_all`: the local rule of the kernel's assumptions is the first of the six floating
  readings that applies (the others never have one);
* `exec_ideal`: a form the ideal reading names, where it does not decline, is its outcome;
* `write_sound`: a one-destination transfer is sound when the step writes a value of the tag, or
  when it is Core's step of an instruction the Core checker `absStepOp` types. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict
open PTX PTX.Assumption PTX.V5.Cert PTX.V5.Core

noncomputable section

variable {L : Launch} {g : Nat}

/-- No assumption of the kernel takes a segment outside the software `exp2` instances. -/
theorem segFree_pc {pc : Nat} (h : Assumptions.emuSites.contains pc = false) :
    SegFreePc Assumptions.all pc := by
  intro a ha L g t htpc
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  rotate_right
  · rfl
  · rfl
  · rfl
  · show (if Assumptions.emuSites.contains t.pc ∧ t.sub = 0 ∧ t.acc.isEmpty then _ else none) = none
    rw [htpc, h]
    simp
  all_goals rfl

theorem execLocalA_rule {t : TState} {op : Op} (h : Assumptions.emuSites.contains t.pc = false) :
    execLocalA Assumptions.all L g t op = execLocalRule Assumptions.all L g t op :=
  (segFree_pc h).exec rfl

/-- The local rule of the kernel's assumptions: the first floating reading that applies. -/
theorem findSome_all (t : TState) (op : Op) :
    Assumptions.all.findSome? (fun a => a.localRule L g t op) =
      ((Assumptions.idealArith.localRule L g t op).or
        ((Assumptions.approx.localRule L g t op).or
        ((Assumptions.lg2Exact.localRule L g t op).or
        ((Assumptions.divFullExact.localRule L g t op).or
        ((Assumptions.negExact.localRule L g t op).or
          (Assumptions.bf16Exact.localRule L g t op)))))) := by
  have r1 : (Assumptions.swExp2 kernel).localRule L g t op = none := rfl
  have r2 : Assumptions.commitOrder.localRule L g t op = none := rfl
  have r3 : Assumptions.pollAgree.localRule L g t op = none := rfl
  have r4 : Assumptions.setMaxNRegSync.localRule L g t op = none := rfl
  have r5 : Assumptions.inputReadOnly.localRule L g t op = none := rfl
  simp only [Assumptions.all, List.findSome?_cons, r1, r2, r3, r4, r5, List.findSome?_nil]
  cases Assumptions.idealArith.localRule L g t op <;>
    cases Assumptions.approx.localRule L g t op <;>
    cases Assumptions.lg2Exact.localRule L g t op <;>
    cases Assumptions.divFullExact.localRule L g t op <;>
    cases Assumptions.negExact.localRule L g t op <;>
    cases Assumptions.bf16Exact.localRule L g t op <;> rfl

/-- The step outside the software `exp2` blocks: the first reading that applies, or Core's. -/
theorem exec_dispatch {t : TState} {op : Op} (h : Assumptions.emuSites.contains t.pc = false) :
    execLocalA Assumptions.all L g t op =
      (((Assumptions.idealArith.localRule L g t op).or
        ((Assumptions.approx.localRule L g t op).or
        ((Assumptions.lg2Exact.localRule L g t op).or
        ((Assumptions.divFullExact.localRule L g t op).or
        ((Assumptions.negExact.localRule L g t op).or
          (Assumptions.bf16Exact.localRule L g t op))))))).getD (execLocal L g t op) := by
  rw [execLocalA_rule h, execLocalRule, findSome_all]
  cases (Assumptions.idealArith.localRule L g t op).or _ <;> rfl

/-- **A form the ideal reading names**, where it does not decline, is the ideal outcome. -/
theorem exec_ideal {t : TState} {op : Op} {f : FloatForm} {e : Exec TState}
    (h : Assumptions.emuSites.contains t.pc = false) (hf : FloatForm.ofOp op = some f)
    (hs : f ∈ [.add .f32, .mul .f32, .fma .f32, .subRn .f32, .mulF32x2, .addRnF32x2,
        .fmaRnF32x2, .min .f32, .max .f32, .setp .f32, .setpInf .f32])
    (he : execIdealFloat L g t op = some e) : execLocalA Assumptions.all L g t op = e := by
  show execLocalA (Assumption.idealReal _ _ _ :: _) L g t op = e
  exact execLocalA_idealReal hf hs (segFree_pc h).tail he

/-- The lookup of a register in a list of registers of one tag. -/
theorem lookup_map_const {l : List Nat} {r : Nat} {tg : VTag} (h : r ∈ l) :
    (l.map (·, tg)).lookup r = some tg := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    simp only [List.map_cons, List.lookup_cons]
    split
    · rfl
    · rename_i hx
      exact ih (by
        rcases List.mem_cons.mp h with rfl | h
        · simp at hx
        · exact h)

/-- **A one-destination transfer**: the step writes a value of the tag, or it is Core's step and
Core's checker types it from facts of the state. -/
theorem write_sound {pc d : Nat} {ins : Instr} {needs : List (Nat × VTag)} {tag : VTag}
    {siteInv : TState → Prop}
    (h : ∀ t, t.pc = pc → t.fault = none → siteInv t → EnvTyped needs t →
      (∃ v, execLocalA Assumptions.all L g t ins.op = .ok (PTX.next (setReg t d v)) ∧
        tag.sat v) ∨
      ∃ env, EnvTyped env t ∧ absStepOp env ins.op = some ((d, tag) :: env, [d]) ∧
        execLocalA Assumptions.all L g t ins.op = execLocal L g t ins.op) :
    (TypedLocalRule.write needs d tag).Sound Assumptions.all L g pc ins siteInv := by
  intro t hp hf hi ht
  rcases h t hp hf hi ht with ⟨v, hv, hs⟩ | ⟨env, he, hstep, hex⟩
  · refine ⟨_, hv, by simp [PTX.next, setReg, hp, TypedLocalRule.write], hf, ?_, ?_⟩
    · intro r tg hr
      simp only [TypedLocalRule.write, List.lookup_cons, List.lookup_nil] at hr
      split at hr
      · rename_i hrd
        cases hr
        rw [beq_iff_eq.mp hrd]
        exact ⟨v, by simp [PTX.next, setReg], hs⟩
      · cases hr
    · intro r hr
      have hne : r ≠ d := by
        simpa [TypedLocalRule.writes, TypedLocalRule.write] using hr
      simp [PTX.next, setReg, Function.update_of_ne hne]
  · obtain ⟨t1, h1, hpc, hf1, htyp, hfr⟩ := absStepOp_sound (L := L) (g := g) hstep hf he
    refine ⟨t1, hex.trans h1, by rw [hpc, hp]; rfl, hf1, ?_, ?_⟩
    · intro r tg hr
      simp only [TypedLocalRule.write, List.lookup_cons, List.lookup_nil] at hr
      split at hr
      · rename_i hrd
        cases hr
        rw [beq_iff_eq.mp hrd]
        exact htyp d tag (by simp)
      · cases hr
    · intro r hr
      exact hfr r (by simpa [TypedLocalRule.writes, TypedLocalRule.write] using hr)

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict

end
end

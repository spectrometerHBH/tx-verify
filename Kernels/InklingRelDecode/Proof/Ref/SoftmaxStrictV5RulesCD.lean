-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5Lane
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5RulesA

/-! ## Ref.SoftmaxStrictV5RulesC -/

section

public section

/-! # The floating transfers of the softmax (pure V5)

The transfers `ruleAt` gives the floating instructions the path checker has no rule for, sound
under `SiteR`:

* `decline1_sound`, `decline2_sound`: `add`, `sub`, `mul.f32` and `add.f32x2` without a rounding
  modifier, which the ideal reading does not decline (`LaneR`), write data;
* `ex2_sound`: `ex2.approx.ftz.f32` of a datum is the exact power or Core's table;
* `single600_sound`, `single807_sound`, `single2562_sound`: the three single-instruction
  readings (`divFullExact` on `1.0 / scale`, `negExact`, `lg2Exact`) or Core's rule. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict
open PTX PTX.Assumption PTX.V5.Cert PTX.V5.Core

noncomputable section

variable {L : Launch} {g : Nat}

/-! ## Operands -/

/-- A register or a `0f` constant. -/
@[expose] def okOpnd : Opnd → Bool
  | .reg _ => true
  | .f32imm _ => true
  | _ => false

theorem mem_regsOf {r : Nat} {os : List Opnd} (h : .reg r ∈ os) : r ∈ regsOf os := by
  simp only [regsOf, List.mem_filterMap]
  exact ⟨_, h, rfl⟩

/-- An operand of a transfer whose registers are data reads as an extended real or declines. -/
theorem read_of_needs {t : TState} {os : List Opnd} {a : Opnd}
    (ht : EnvTyped ((regsOf os).map (·, .floatData .f32)) t) (hm : a ∈ os)
    (ha : okOpnd a = true) :
    readERealOpnd t .f32 a = none ∨ ∃ x, readERealOpnd t .f32 a = some (.ok x) := by
  cases a with
  | reg r =>
    obtain ⟨v, hv, hd⟩ := ht r _ (lookup_map_const (mem_regsOf hm))
    exact readOpnd_datum (Or.inl rfl) hv hd
  | f32imm b => exact readOpnd_imm b
  | _ => simp [okOpnd] at ha

/-- The ideal outcome of a two-source operation that did not decline writes a datum. -/
theorem bin_ok {t : TState} {d : Nat} {ra rb : Option (Exec EReal)}
    {op : EReal → EReal → Option EReal} {e : Exec TState}
    (hra : ra = none ∨ ∃ x, ra = some (.ok x)) (hrb : rb = none ∨ ∃ y, rb = some (.ok y))
    (he : bindRead ra (fun x => bindRead rb fun y => (op x y).map fun r =>
      (pure (PTX.next (setReg t d (erealValue .f32 r))) : Exec TState)) = some e) :
    ∃ v, e = .ok (PTX.next (setReg t d v)) ∧ (VTag.floatData .f32).sat v := by
  rcases hra with rfl | ⟨x, rfl⟩
  · cases he
  rcases hrb with rfl | ⟨y, rfl⟩
  · cases he
  simp only [bindRead] at he
  cases hop : op x y with
  | none => rw [hop] at he; cases he
  | some r =>
    rw [hop] at he
    cases he
    exact ⟨_, rfl, erealValue_datum r⟩

/-! ## `add`, `sub`, `mul` without a rounding modifier -/

/-- `add`, `sub` or `mul.f32 d, a, b`. -/
abbrev decl1F (o : FOp) (d : Nat) (a b : Opnd) : FloatInstr :=
  { op := o, ty := ⟨.f32, 1⟩, dsts := [some d], srcs := [a, b] }

/-- **`add`, `sub`, `mul.f32` without a rounding modifier** on data write a datum. -/
theorem decline1_sound {pc d : Nat} {o : FOp} {a b : Opnd} (ho : o = .add ∨ o = .sub ∨ o = .mul)
    (ha : okOpnd a = true) (hb : okOpnd b = true)
    (hemu : Assumptions.emuSites.contains pc = false) (hdp : declinePc pc = true)
    (hc : kernel.code[pc]? = some ⟨none, .float (decl1F o d a b)⟩) :
    (TypedLocalRule.write ((regsOf [a, b]).map (·, .floatData .f32)) d (.floatData .f32)).Sound
      Assumptions.all L g pc ⟨none, .float (decl1F o d a b)⟩ (SiteR L g) := by
  apply write_sound
  intro t hp _ hi ht
  left
  subst hp
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp (hi.1.1.1 hdp _ hc)
  have hra := read_of_needs ht (by simp) ha
  have hrb := read_of_needs ht (by simp) hb
  rcases ho with rfl | rfl | rfl
  · rw [exec_ideal hemu (f := .add .f32) rfl (by simp) he]
    exact bin_ok (op := addEReal) hra hrb he
  · rw [exec_ideal hemu (f := .subRn .f32) rfl (by simp) he]
    exact bin_ok (op := fun x y => addEReal x (-y)) hra hrb he
  · rw [exec_ideal hemu (f := .mul .f32) rfl (by simp) he]
    exact bin_ok (op := mulEReal) hra hrb he

theorem readPairV_datum {v : Value} (h : (VTag.floatDataPair).sat v) :
    V5.Step.readPairV v = none ∨ ∃ p, V5.Step.readPairV v = some (.ok p) := by
  obtain ⟨lo, hi, rfl, hl, hh⟩ := h
  simp only [V5.Step.readPairV, splitValue]
  rcases readEReal_datum (Or.inl rfl) hl with ⟨h1, _⟩ | ⟨x, h1⟩ <;>
    rcases readEReal_datum (Or.inl rfl) hh with ⟨h2, _⟩ | ⟨y, h2⟩ <;>
    simp [h1, h2, pure, Except.pure]

/-- **`add.f32x2` without a rounding modifier** on pairs of data writes a pair of data. -/
theorem decline2_sound {pc d a b : Nat} (hemu : Assumptions.emuSites.contains pc = false)
    (hdp : declinePc pc = true) (hc : kernel.code[pc]? = some ⟨none, .float (decl2F d a b)⟩) :
    (TypedLocalRule.write [(a, .floatDataPair), (b, .floatDataPair)] d .floatDataPair).Sound
      Assumptions.all L g pc ⟨none, .float (decl2F d a b)⟩ (SiteR L g) := by
  apply TypedLocalRule.sound_binary
  intro t va vb hp _ hi hva hsa hvb hsb
  subst hp
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp (hi.1.1.1 hdp _ hc)
  rw [exec_ideal hemu (f := .addRnF32x2) rfl (by simp) he]
  rw [V5.Step.execIdeal_add2 rfl rfl rfl rfl hva hvb] at he
  have hr : ∀ r, V5.Step.idealPair addEReal va vb = some r →
      ∃ v, r = .ok v ∧ (VTag.floatDataPair).sat v := by
    intro r hr
    simp only [V5.Step.idealPair] at hr
    rcases readPairV_datum hsa with h1 | ⟨⟨x0, x1⟩, h1⟩
    · rw [h1] at hr; cases hr
    rcases readPairV_datum hsb with h2 | ⟨⟨y0, y1⟩, h2⟩
    · rw [h1, h2] at hr; cases hr
    rw [h1, h2] at hr
    simp only [bindRead] at hr
    split at hr
    · cases hr
      exact ⟨_, rfl, _, _, rfl, erealValue_datum _, erealValue_datum _⟩
    · cases hr
  cases hi2 : V5.Step.idealPair addEReal va vb with
  | none => rw [hi2] at he; cases he
  | some r =>
    rw [hi2] at he
    obtain ⟨v, rfl, hv⟩ := hr r hi2
    cases he
    exact ⟨v, rfl, hv⟩

/-! ## `ex2.approx.ftz.f32` -/

theorem readEReal_fin {v : Value} {q : ℚ} (h : classify .f32 v = .ok (.fin q)) :
    ∃ x : ℝ, readEReal .f32 v = some (.ok (x : EReal)) := by
  by_cases hv : ∃ y, v = .float .f32 y
  · obtain ⟨y, rfl⟩ := hv
    exact ⟨y, by simp [readEReal, pure, Except.pure]⟩
  · push Not at hv
    exact ⟨q, by rw [readEReal_eq_ofDatum hv, h]; rfl⟩

/-- The readings after `approx` have no rule for an `ex2`. -/
theorem ex2_rest {t : TState} {d a : Nat} :
    Assumptions.lg2Exact.localRule L g t (.float (ex2F d a)) = none ∧
    Assumptions.divFullExact.localRule L g t (.float (ex2F d a)) = none ∧
    Assumptions.negExact.localRule L g t (.float (ex2F d a)) = none ∧
    Assumptions.bf16Exact.localRule L g t (.float (ex2F d a)) = none := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · simp only [Assumptions.lg2Exact]; split_ifs <;> rfl
  · simp only [Assumptions.divFullExact]; split_ifs <;> rfl
  · simp only [Assumptions.negExact]; split_ifs <;> rfl

/-- **`ex2.approx.ftz.f32` of a datum** writes a datum: the exact power of a number, Core's
table for an infinity or NaN. -/
theorem ex2_sound {pc d a : Nat} (hemu : Assumptions.emuSites.contains pc = false) :
    (TypedLocalRule.write ((regsOf [.reg a]).map (·, .floatData .f32)) d (.floatData .f32)).Sound
      Assumptions.all L g pc ⟨none, .float (ex2F d a)⟩ (SiteR L g) := by
  apply write_sound
  intro t hp _ _ ht
  left
  obtain ⟨v, hv, hd⟩ := ht a _ (lookup_map_const (mem_regsOf (by simp)))
  rw [exec_dispatch (hp ▸ hemu)]
  have h1 : Assumptions.idealArith.localRule L g t (.float (ex2F d a)) = none := by
    simp [Assumptions.idealArith, Assumption.idealReal, FloatForm.ofOp]
  have h2 : Assumptions.approx.localRule L g t (.float (ex2F d a)) =
      execApproxExact t (.float (ex2F d a)) := approxExact_localRule_of rfl (by simp)
  obtain ⟨h3, h4, h5, h6⟩ := ex2_rest (L := L) (g := g) (t := t) (d := d) (a := a)
  have hx : execApproxExact t (.float (ex2F d a)) =
      bindRead (readEReal .f32 v) fun x => if x = ⊤ ∨ x = ⊥ then none else
        some (pure (PTX.next (setReg t d (.float .f32 (Real.rpow 2 x.toReal))))) := by
    simp only [execApproxExact, readFinite, V5.Step.readERealOpnd_reg hv]
    rcases readEReal .f32 v with _ | (e | x)
    · rfl
    · rfl
    · simp only [bindRead]; split_ifs <;> rfl
  have core : (∀ x, readEReal .f32 v = some (.ok x) → x = ⊤ ∨ x = ⊥) →
      ∃ w, execLocal L g t (.float (ex2F d a)) = .ok (PTX.next (setReg t d w)) ∧
        (VTag.floatData .f32).sat w := by
    intro hn
    obtain ⟨c, hc⟩ := classify_datum (Or.inl rfl) hd
    have hfin : ∀ q, c ≠ .fin q := by
      intro q hq
      subst hq
      obtain ⟨y, hy⟩ := readEReal_fin hc
      rcases hn _ hy with h | h
      · exact EReal.coe_ne_top y h
      · exact EReal.coe_ne_bot y h
    obtain ⟨o, ho⟩ := ex2_lane d a c hfin
    exact ⟨_, execLocal_approx1 (Or.inl rfl) hv hc ho, toValue_datum o⟩
  rw [h1, h2, h3, h4, h5, h6, hx]
  rcases readEReal_datum (Or.inl rfl) hd with ⟨hr, _⟩ | ⟨x, hr⟩
  · rw [hr]
    simpa [bindRead] using core (by simp [hr])
  · rw [hr]
    simp only [bindRead]
    split_ifs with hb
    · simpa using core (fun y hy => by rw [hr] at hy; cases hy; exact hb)
    · exact ⟨_, rfl, float_datum _⟩

/-! ## The single-instruction readings -/

/-- `div.full.f32 %r805, %r804, %r525` at pc 600. -/
abbrev div600 : FloatInstr :=
  { op := .div, ty := ⟨.f32, 1⟩, mode := .full, dsts := [some 805], srcs := [.reg 804, .reg 525] }

/-- `neg.f32 %r499, %r498` at pc 807. -/
abbrev neg807 : FloatInstr :=
  { op := .neg, ty := ⟨.f32, 1⟩, dsts := [some 499], srcs := [.reg 498] }

theorem f32Value_one : f32Value 1065353216 = some 1 := by
  simp [f32Value, FloatFmt.decode, FloatFmt.layout, Layout.decode, Layout.fieldVal,
    Layout.magnitude, Layout.bias, Layout.width, FVal.num]
  norm_num

theorem readEReal_one : readEReal .f32 (.bits 32 (BitVec.ofNat 64 1065353216)) =
    some (.ok ((1 : ℝ) : EReal)) := by
  have h := valFloat_b32 f32Value_one (by norm_num)
  exact V5.Step.readEReal_of_valFloat (by simpa [b32] using h)

/-- **The division of pc 600**, `1.0 / scale` by `divFullExact`, writes a number. -/
theorem single600_sound (hsc : ScaleOk L) :
    (TypedLocalRule.write ((regsOf [.reg 804, .reg 525]).map (·, .floatData .f32)) 805
      (.floatData .f32)).Sound Assumptions.all L g 600 ⟨none, .float div600⟩ (SiteR L g) := by
  apply write_sound
  intro t hp _ hi _
  left
  obtain ⟨s, hs, hs0⟩ := hsc
  obtain ⟨h525, h804⟩ := hi.2.1
  have h804 := h804 hp
  have hr1 := readEReal_one
  have hr2 := V5.Step.readEReal_of_valFloat hs
  have hne : ¬((1 : EReal) = ⊤ ∨ (1 : EReal) = ⊥) := by
    rw [not_or]
    exact ⟨fun h => EReal.coe_ne_top 1 (by rw [EReal.coe_one]; exact h),
      fun h => EReal.coe_ne_bot 1 (by rw [EReal.coe_one]; exact h)⟩
  rw [exec_dispatch (by rw [hp]; decide)]
  have h1 : Assumptions.idealArith.localRule L g t (.float div600) = none := by
    simp [Assumptions.idealArith, Assumption.idealReal, FloatForm.ofOp]
  have h2 : Assumptions.approx.localRule L g t (.float div600) = none := by
    simp [Assumptions.approx, Assumption.approxExact, ApproxForm.ofOp]
  have h3 : Assumptions.lg2Exact.localRule L g t (.float div600) = none := by
    simp [Assumptions.lg2Exact, Assumptions.lg2Sites, hp]
  have h4 : Assumptions.divFullExact.localRule L g t (.float div600) =
      some (.ok (PTX.next (setReg t 805 (.float .f32 (1 / s))))) := by
    simp [Assumptions.divFullExact, Assumptions.divFullSites, hp, readFinite, readERealOpnd,
      readReg, h804, h525, hr1, hr2, bindRead, hs0, hne, pure, Except.pure, EReal.coe_ne_top,
      EReal.coe_ne_bot]
  rw [h1, h2, h3, h4]
  exact ⟨_, rfl, float_datum _⟩

/-- **The negation of pc 807** of a datum writes a datum: the exact negation, Core's on a NaN. -/
theorem single807_sound :
    (TypedLocalRule.write ((regsOf [.reg 498]).map (·, .floatData .f32)) 499
      (.floatData .f32)).Sound Assumptions.all L g 807 ⟨none, .float neg807⟩ (SiteR L g) := by
  apply write_sound
  intro t hp _ _ ht
  obtain ⟨v, hv, hd⟩ := ht 498 _ (lookup_map_const (mem_regsOf (by simp)))
  have h1 : Assumptions.idealArith.localRule L g t (.float neg807) = none :=
    idealReal_localRule_none fun f h => by
      simp only [FloatForm.ofOp] at h
      cases h
      decide
  have h2 : Assumptions.approx.localRule L g t (.float neg807) = none := by
    simp [Assumptions.approx, Assumption.approxExact, ApproxForm.ofOp]
  have h3 : Assumptions.lg2Exact.localRule L g t (.float neg807) = none := by
    simp [Assumptions.lg2Exact, Assumptions.lg2Sites, hp]
  have h4 : Assumptions.divFullExact.localRule L g t (.float neg807) = none := by
    simp [Assumptions.divFullExact, Assumptions.divFullSites, hp]
  have h6 : Assumptions.bf16Exact.localRule L g t (.float neg807) = none := rfl
  have h5 : Assumptions.negExact.localRule L g t (.float neg807) =
      bindRead (readEReal .f32 v) fun x =>
        some (pure (PTX.next (setReg t 499 (erealValue .f32 (-x))))) := by
    simp [Assumptions.negExact, Assumptions.negSites, hp, V5.Step.readERealOpnd_reg hv]
  rw [exec_dispatch (by rw [hp]; decide), h1, h2, h3, h4, h5, h6]
  rcases readEReal_datum (Or.inl rfl) hd with ⟨hr, _⟩ | ⟨x, hr⟩
  · right
    refine ⟨[(498, .floatData .f32)], fun r tg h => ?_, by decide, by simp [hr, bindRead]⟩
    simp only [List.lookup_cons, List.lookup_nil] at h
    split at h
    · rename_i hrd
      cases h
      rw [beq_iff_eq.mp hrd]
      exact ⟨v, hv, hd⟩
    · cases h
  · left
    rw [hr]
    exact ⟨_, rfl, erealValue_datum _⟩

/-- **The logarithm of pc 2562** of a datum writes a datum: the exact logarithm of a positive
number, Core's table otherwise. -/
theorem single2562_sound :
    (TypedLocalRule.write ((regsOf [.reg 1915]).map (·, .floatData .f32)) 1759
      (.floatData .f32)).Sound Assumptions.all L g 2562 ⟨none, .float (lg2F 1759 1915)⟩
      (SiteR L g) := by
  apply write_sound
  intro t hp _ _ ht
  left
  obtain ⟨v, hv, hd⟩ := ht 1915 _ (lookup_map_const (mem_regsOf (by simp)))
  have h1 : Assumptions.idealArith.localRule L g t (.float (lg2F 1759 1915)) = none := by
    simp [Assumptions.idealArith, Assumption.idealReal, FloatForm.ofOp]
  have h2 : Assumptions.approx.localRule L g t (.float (lg2F 1759 1915)) = none := by
    simp [Assumptions.approx, Assumption.approxExact, ApproxForm.ofOp]
  have h3 : Assumptions.lg2Exact.localRule L g t (.float (lg2F 1759 1915)) =
      bindRead (readEReal .f32 v) fun x => if 0 < x ∧ x ≠ ⊤ then
        some (pure (PTX.next (setReg t 1759 (.float .f32 (Real.logb 2 x.toReal))))) else none := by
    simp [Assumptions.lg2Exact, Assumptions.lg2Sites, hp, V5.Step.readERealOpnd_reg hv]
  have h4 : Assumptions.divFullExact.localRule L g t (.float (lg2F 1759 1915)) = none := by
    simp [Assumptions.divFullExact, Assumptions.divFullSites, hp]
  have h5 : Assumptions.negExact.localRule L g t (.float (lg2F 1759 1915)) = none := by
    simp [Assumptions.negExact, Assumptions.negSites, hp]
  have h6 : Assumptions.bf16Exact.localRule L g t (.float (lg2F 1759 1915)) = none := rfl
  rw [exec_dispatch (by rw [hp]; decide), h1, h2, h3, h4, h5, h6]
  obtain ⟨c, hc⟩ := classify_datum (Or.inl rfl) hd
  have core : (∀ q, c = .fin q → q < 0) →
      ∃ w, execLocal L g t (.float (lg2F 1759 1915)) = .ok (PTX.next (setReg t 1759 w)) ∧
        (VTag.floatData .f32).sat w := by
    intro hn
    obtain ⟨o, ho⟩ := lg2_lane 1759 1915 c hn
    exact ⟨_, execLocal_approx1 (Or.inr rfl) hv hc ho, toValue_datum o⟩
  rcases readEReal_datum (Or.inl rfl) hd with ⟨hr, b, hb⟩ | ⟨x, hr⟩
  · rw [hr]
    rw [hc] at hb
    cases hb
    simpa [bindRead] using core (fun q h => by cases h)
  · rw [hr]
    simp only [bindRead]
    split_ifs with h0
    · exact ⟨_, rfl, float_datum _⟩
    · simpa using core (lg2_nonpos hc hr h0)

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict

end
end

/-! ## Ref.SoftmaxStrictV5RulesD -/

section

public section

/-! # The segment, conversion and move transfers of the softmax, and the plain dispatch (pure V5)

* `emu_sound`: a software `exp2` block whose input is a real or `-∞` (`LaneR`) is one step of
  `swExp2` that writes a number and clears the other registers of the template;
* `pack_sound`: `cvt.rn.bf16x2.f32` of two operands that read as extended reals is `bf16Exact`'s
  pair of bf16 numbers, four bytes with a pattern;
* `widen_sound`, `unpack_sound`, `pack32_sound`: the bias path on halves (`LaneR`);
* `op_rules`: the assumption dispatch at an instruction without a transfer, outside the software
  `exp2` blocks, the single readings and the bf16 conversions. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict
open PTX PTX.Assumption PTX.V5.Cert PTX.V5.Core

noncomputable section

variable {L : Launch} {g : Nat}

/-! ## The software `exp2` blocks -/

private theorem foldl_update_other {β : Type} {f : β → Nat} {v : β → Option Value}
    {rs : Nat → Option Value} {r : Nat} :
    ∀ l : List β, (∀ x ∈ l, f x ≠ r) →
      (l.foldl (fun rs x => Function.update rs (f x) (v x)) rs) r = rs r
  | [], _ => rfl
  | x :: l, h => by
    rw [List.foldl_cons, foldl_update_other l (fun y hy => h y (List.mem_cons_of_mem _ hy)),
      Function.update_of_ne (h x (by simp)).symm]

/-- **A software `exp2` block** is one step of `swExp2` when its input is a real or `-∞`. -/
theorem emu_sound {pc : Nat} {ins : Instr} {r : TypedLocalRule}
    (hin : Assumptions.emuSites.contains pc = true) (hr : emuRule pc = some r) :
    r.Sound Assumptions.all L g pc ins (SiteR L g) := by
  unfold emuRule at hr
  split at hr
  · rename_i asg hm
    cases hr
    apply TypedLocalRule.sound_of_segment
    intro t hp hf hi _
    subst hp
    obtain ⟨x, hx, hxt⟩ := hi.1.2.2 hin hi.2.2.1 hi.2.2.2 asg hm
    let y := Assumptions.emuReg asg .y
    let cleared : Nat → Option Value := Assumptions.emuWrites.foldl
      (fun rs s => Function.update rs (Assumptions.emuReg asg s) none) t.regs
    let out : Value := .float .f32 (if x = ⊥ then 0 else Real.rpow 2 x.toReal)
    let regs' := Function.update cleared y (some out)
    let u : TState := { t with regs := regs', pc := t.pc + 11, sub := 0, acc := [] }
    have hseg : (Assumptions.swExp2 kernel).segmentRule L g t = some (.ok u) := by
      show (if Assumptions.emuSites.contains t.pc ∧ t.sub = 0 ∧ t.acc.isEmpty then
        (Assumptions.matchEmu Assumptions.emuBody (kernel.code.drop t.pc) []).bind
          (Assumptions.execEmu · t) else none) = _
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hin, hi.2.2.1, by simp [hi.2.2.2]⟩), hm]
      simp only [Option.bind_some, Assumptions.execEmu, hx, bindRead, hxt, ↓reduceIte]
      rfl
    refine ⟨u, ?_, rfl, hf, ?_, ?_⟩
    · have h1 : Assumptions.idealArith.segmentRule L g t = none := rfl
      have h2 : Assumptions.approx.segmentRule L g t = none := rfl
      simp only [Assumptions.all, List.findSome?_cons, h1, h2, hseg]
    · intro r tg hl
      simp only [List.lookup_cons, List.lookup_nil] at hl
      split at hl
      · rename_i hry
        cases hl
        rw [beq_iff_eq.mp hry]
        exact ⟨out, by simp [u, regs', y], _, rfl⟩
      · cases hl
    · intro r hw
      have hy : r ≠ y := fun he => hw (by simp [TypedLocalRule.writes, he, y])
      have hc : r ∉ Assumptions.emuWrites.map (Assumptions.emuReg asg) := by
        intro hmem
        apply hw
        simp only [TypedLocalRule.writes, List.map_cons, List.map_nil, List.cons_append,
          List.nil_append, List.mem_cons, List.mem_filter, bne_iff_ne, ne_eq]
        exact .inr ⟨hmem, hy⟩
      show Function.update cleared y (some out) r = t.regs r
      rw [Function.update_of_ne hy]
      exact foldl_update_other (f := Assumptions.emuReg asg) (v := fun _ => none) _
        (fun s hs he => hc (List.mem_map.mpr ⟨s, hs, he⟩))
  · cases hr

/-! ## The conversions and moves of the bias path and the pack of `P` -/

/-- The readings after `approx` have no rule for an operation that is no floating one. -/
theorem rest_nonfloat {t : TState} {op : Op} (h : ∀ f, op ≠ .float f) :
    Assumptions.lg2Exact.localRule L g t op = none ∧
    Assumptions.divFullExact.localRule L g t op = none ∧
    Assumptions.negExact.localRule L g t op = none := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [Assumptions.lg2Exact, Assumptions.divFullExact, Assumptions.negExact]
    split_ifs
    · cases op <;> rfl
    · rfl

/-- `ideal` and `approx` have no rule for a move. -/
theorem move_plain {t : TState} {m : MoveInstr} (h : Assumptions.emuSites.contains t.pc = false) :
    execLocalA Assumptions.all L g t (.move m) = execLocal L g t (.move m) := by
  obtain ⟨h3, h4, h5⟩ := rest_nonfloat (L := L) (g := g) (t := t) (op := .move m)
    (fun _ h => Op.noConfusion h)
  have h1 : Assumptions.idealArith.localRule L g t (.move m) = none :=
    idealReal_localRule_none fun f hf => by simp [FloatForm.ofOp] at hf
  have h2 : Assumptions.approx.localRule L g t (.move m) = none :=
    approxExact_localRule_none fun f hf => by simp [ApproxForm.ofOp] at hf
  have h6 : Assumptions.bf16Exact.localRule L g t (.move m) = none := rfl
  rw [exec_dispatch h, h1, h2, h3, h4, h5, h6]
  rfl

/-- **The pack `cvt.rn.bf16x2.f32 d, a, b`** of two operands that read as extended reals writes
four bytes with a pattern. -/
theorem pack_sound {pc d a b : Nat} (hemu : Assumptions.emuSites.contains pc = false)
    (hpp : packPc pc = true) (hc : kernel.code[pc]? = some ⟨none, .cvt (bf16PackInstr d a b)⟩) :
    (TypedLocalRule.write [] d (.dat 4)).Sound Assumptions.all L g pc
      ⟨none, .cvt (bf16PackInstr d a b)⟩ (SiteR L g) := by
  apply write_sound
  intro t hp _ hi _
  left
  subst hp
  have hr := hi.1.1.2 hpp _ hc
  obtain ⟨x, hx⟩ := hr (.reg a) (by simp [bf16PackInstr]) a rfl
  obtain ⟨y, hy⟩ := hr (.reg b) (by simp [bf16PackInstr]) b rfl
  obtain ⟨h3, h4, h5⟩ := rest_nonfloat (L := L) (g := g) (t := t)
    (op := .cvt (bf16PackInstr d a b)) (fun _ h => Op.noConfusion h)
  have h1 : Assumptions.idealArith.localRule L g t (.cvt (bf16PackInstr d a b)) = none :=
    idealReal_localRule_none fun f hf => by
      simp [FloatForm.ofOp, CvtInstr.widenF16?, CvtInstr.packF16?, bf16PackInstr] at hf
  have h2 : Assumptions.approx.localRule L g t (.cvt (bf16PackInstr d a b)) = none :=
    approxExact_localRule_none fun f hf => by simp [ApproxForm.ofOp] at hf
  have h6 : Assumptions.bf16Exact.localRule L g t (.cvt (bf16PackInstr d a b)) =
      some (.ok (PTX.next (setReg t d (.pair (erealValue .bf16 y) (erealValue .bf16 x))))) := by
    simp [Assumptions.bf16Exact, bf16PackInstr, CvtInstr.plain, hx, hy, bindRead, pure,
      Except.pure]
  rw [exec_dispatch hemu, h1, h2, h3, h4, h5, h6]
  refine ⟨_, rfl, ?_, ?_⟩
  · simp [Value.bytes, V5.Step.erealValue_bf16_bytes]
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (erealValue_bf16_pattern y)
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (erealValue_bf16_pattern x)
    simp [Value.bitPattern, hp, hq]

theorem half_bytes {v : Value} (h : Half16 v) : v.bytes = 2 := by
  rcases h with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rfl

theorem half_datum {v : Value} (h : Half16 v) : FloatDatum .bf16 v := by
  rcases h with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> exact .inl ⟨rfl, rfl⟩

/-- **The widening `cvt.f32.bf16 d, a`** of a half writes a datum: `bf16Exact`'s number, Core's
rule on a NaN. -/
theorem widen_sound {pc d a : Nat} (hemu : Assumptions.emuSites.contains pc = false)
    (hh : halfPc pc = true) (hc : kernel.code[pc]? = some ⟨none, .cvt (bf16Widen d (.reg a))⟩) :
    (TypedLocalRule.write [] d (.floatData .f32)).Sound Assumptions.all L g pc
      ⟨none, .cvt (bf16Widen d (.reg a))⟩ (SiteR L g) := by
  apply write_sound
  intro t hp _ hi _
  subst hp
  obtain ⟨v, hv, hhalf⟩ := hi.1.2.1 hh _ hc [.reg a] rfl a (by simp)
  have hd : FloatDatum .bf16 v := half_datum hhalf
  obtain ⟨h3, h4, h5⟩ := rest_nonfloat (L := L) (g := g) (t := t)
    (op := .cvt (bf16Widen d (.reg a))) (fun _ h => Op.noConfusion h)
  have h1 : Assumptions.idealArith.localRule L g t (.cvt (bf16Widen d (.reg a))) = none :=
    idealReal_localRule_none fun f hf => by
      simp [FloatForm.ofOp, CvtInstr.widenF16?, CvtInstr.packF16?, bf16Widen] at hf
  have h2 : Assumptions.approx.localRule L g t (.cvt (bf16Widen d (.reg a))) = none :=
    approxExact_localRule_none fun f hf => by simp [ApproxForm.ofOp] at hf
  have h6 : Assumptions.bf16Exact.localRule L g t (.cvt (bf16Widen d (.reg a))) =
      bindRead (readEReal .bf16 v) fun x =>
        some (pure (PTX.next (setReg t d (erealValue .f32 x)))) := by
    simp [Assumptions.bf16Exact, bf16Widen, CvtInstr.plain, V5.Step.readERealOpnd_reg hv]
  rw [exec_dispatch hemu, h1, h2, h3, h4, h5, h6]
  rcases readEReal_datum (Or.inr rfl) hd with ⟨hr, _⟩ | ⟨x, hr⟩
  · right
    refine ⟨[(a, .floatData .bf16)], fun r tg h => ?_, ?_, by simp [hr, bindRead]⟩
    · simp only [List.lookup_cons, List.lookup_nil] at h
      split at h
      · rename_i hra
        cases h
        rw [beq_iff_eq.mp hra]
        exact ⟨v, hv, hd⟩
      · cases h
    · simp [absStepOp, absStepCvtFloat, bf16Widen, hasFloatData, VTag.sub]
  · left
    rw [hr]
    exact ⟨_, rfl, erealValue_datum _⟩

/-- `mov.b32 {lo, hi}, a`. -/
abbrev unpack32 (lo hi a : Nat) : MoveInstr := ⟨.unpack, .int .b 32, [some lo, some hi], [.reg a]⟩

/-- `mov.b32 d, {a, b}`. -/
abbrev pack32 (d a b : Nat) : MoveInstr := ⟨.pack, .int .b 32, [some d], [.reg a, .reg b]⟩

/-- **The unpack of a word of two halves** succeeds and writes its two destinations. -/
theorem unpack_sound {pc lo hj a : Nat} (hemu : Assumptions.emuSites.contains pc = false)
    (hh : halfPc pc = true) (hc : kernel.code[pc]? = some ⟨none, .move (unpack32 lo hj a)⟩) :
    TypedLocalRule.Sound Assumptions.all L g pc ⟨none, .move (unpack32 lo hj a)⟩
      { length := 1, needs := [], outputs := [], clobbers := [lo, hj] } (SiteR L g) := by
  intro t hp hf hi _
  subst hp
  obtain ⟨v, hv, hw⟩ := hi.1.2.1 hh _ hc [.reg a] rfl a (by simp)
  have hsplit : ∃ x y, v.bytes = 4 ∧ splitValue 32 v = (x, y) ∧ x.bytes = 2 ∧ y.bytes = 2 := by
    rcases hw with ⟨w, rfl⟩ | ⟨x, y, rfl, hx, hy⟩
    · exact ⟨_, _, rfl, rfl, rfl, rfl⟩
    · exact ⟨x, y, by simp [Value.bytes, half_bytes hx, half_bytes hy], rfl, half_bytes hx,
        half_bytes hy⟩
  obtain ⟨x, y, hb, hs, hx, hy⟩ := hsplit
  have he : execLocal L g t (.move (unpack32 lo hj a)) =
      .ok (PTX.next (setReg (setReg t lo x) hj y)) := by
    simp [execLocal, Op.rule, MoveInstr.rule, execMove, readValue, readReg, hv, hb, hs, hx, hy,
      DType.width, bind, Except.bind, pure, Except.pure]
  refine ⟨_, (move_plain hemu).trans he, by simp [PTX.next, setReg], hf,
    fun r tg h => by simp at h, fun r hr => ?_⟩
  simp only [TypedLocalRule.writes, List.map_nil, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hr
  simp [PTX.next, setReg, Function.update_of_ne hr.1, Function.update_of_ne hr.2]

/-- **The pack of two halves** succeeds and writes its destination. -/
theorem pack32_sound {pc d a b : Nat} (hemu : Assumptions.emuSites.contains pc = false)
    (hh : halfPc pc = true) (hc : kernel.code[pc]? = some ⟨none, .move (pack32 d a b)⟩) :
    TypedLocalRule.Sound Assumptions.all L g pc ⟨none, .move (pack32 d a b)⟩
      { length := 1, needs := [], outputs := [], clobbers := [d] } (SiteR L g) := by
  intro t hp hf hi _
  subst hp
  obtain ⟨va, hva, ha⟩ := hi.1.2.1 hh _ hc [.reg a, .reg b] rfl a (by simp)
  obtain ⟨vb, hvb, hb⟩ := hi.1.2.1 hh _ hc [.reg a, .reg b] rfl b (by simp)
  have he : execLocal L g t (.move (pack32 d a b)) =
      .ok (PTX.next (setReg t d (joinValue va vb))) := by
    simp [execLocal, Op.rule, MoveInstr.rule, execMove, readValue, readReg, hva, hvb,
      half_bytes ha, half_bytes hb, DType.width, bind, Except.bind, pure, Except.pure]
  refine ⟨_, (move_plain hemu).trans he, by simp [PTX.next, setReg], hf,
    fun r tg h => by simp at h, fun r hr => ?_⟩
  simp only [TypedLocalRule.writes, List.map_nil, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  simp [PTX.next, setReg, Function.update_of_ne hr]

/-! ## The dispatch at an instruction without a transfer -/

/-- An operation that is no bf16 conversion, which `bf16Exact` reads. -/
@[expose] def bfFree : Op → Bool
  | .cvt c => !(c.src == .float .bf16) && !(c.dst == .packed (.float .bf16) 2)
  | _ => true

theorem bf16_none {t : TState} {op : Op} (h : bfFree op = true) :
    Assumptions.bf16Exact.localRule L g t op = none := by
  cases op with
  | cvt c =>
    simp only [bfFree, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h
    simp only [Assumptions.bf16Exact]
    split <;> simp_all
  | _ => rfl

theorem approx_none_of_float {op : Op} {f : FloatForm} (h : FloatForm.ofOp op = some f) :
    ApproxForm.ofOp op = none := by
  cases op with
  | float fi =>
    cases hA : ApproxForm.ofOp (.float fi) with
    | none => rfl
    | some a =>
      simp only [ApproxForm.ofOp] at hA
      split_ifs at hA
      rcases hop : fi.op <;> simp [hop] at hA <;> simp [FloatForm.ofOp, hop] at h
  | _ => simp [ApproxForm.ofOp]

/-- The single readings have no rule away from their pcs. -/
theorem singles_none {t : TState} {op : Op} (h1 : t.pc ≠ 600) (h2 : t.pc ≠ 807)
    (h3 : t.pc ≠ 2562) :
    Assumptions.lg2Exact.localRule L g t op = none ∧
    Assumptions.divFullExact.localRule L g t op = none ∧
    Assumptions.negExact.localRule L g t op = none := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Assumptions.lg2Exact, Assumptions.lg2Sites, h3]
  · simp [Assumptions.divFullExact, Assumptions.divFullSites, h1]
  · simp [Assumptions.negExact, Assumptions.negSites, h2]

/-- **The assumption dispatch at an instruction without a transfer**: the ideal forms of the
checker are read as exact, their declines and every other operation take Core's rule. -/
theorem op_rules {pc : Nat} {op : Op} (hemu : Assumptions.emuSites.contains pc = false)
    (h1 : pc ≠ 600) (h2 : pc ≠ 807) (h3 : pc ≠ 2562) (hbf : bfFree op = true) :
    ∀ s : TState, s.pc = pc → TypedOpRules Assumptions.all L g s op ideal ideal [] := by
  intro s hs
  subst hs
  obtain ⟨n1, n2, n3⟩ := singles_none (L := L) (g := g) (op := op) h1 h2 h3
  have n4 := bf16_none (L := L) (g := g) (t := s) hbf
  have hsc : ∀ f ∈ ideal, f ∈ [FloatForm.add .f32, .mul .f32, .fma .f32, .subRn .f32,
      .mulF32x2, .addRnF32x2, .fmaRnF32x2, .min .f32, .max .f32, .setp .f32, .setpInf .f32] := by
    intro f hf
    simp only [ideal, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  refine ⟨fun f hf => ?_, fun f hf => (List.not_mem_nil hf).elim, fun f hf hfo hn => ?_,
    fun hf ha => ?_⟩
  · show IdealAt (Assumption.idealReal _ _ _ :: _) f L g s
    exact idealAt_head (hsc f hf) (segFree_pc hemu).tail
  · have i1 : Assumptions.idealArith.localRule L g s op = none := by
      unfold Assumptions.idealArith
      rw [idealReal_localRule_of hfo (hsc f hf)]; exact hn
    have i2 : Assumptions.approx.localRule L g s op = none :=
      approxExact_localRule_none fun f' h' => by rw [approx_none_of_float hfo] at h'; cases h'
    rw [exec_dispatch hemu, i1, i2, n1, n2, n3, n4]
    rfl
  · have i1 : Assumptions.idealArith.localRule L g s op = none :=
      idealReal_localRule_none fun f h => by rw [hf] at h; cases h
    have i2 : Assumptions.approx.localRule L g s op = none :=
      approxExact_localRule_none fun f h => by rw [ha] at h; cases h
    rw [exec_dispatch hemu, i1, i2, n1, n2, n3, n4]
    rfl

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict

end
end

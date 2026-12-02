-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
public import Lemmas.V5.Step.OutRun
import Tactics.KernelRfl
public import Kernels.InklingRelDecode.Proof.Ref.EpilogueV5Run

public section

/-! # The floating steps of the epilogue on the Core rules (`Ref/EpiFloatExecV5.lean`)

The three floating steps of `EpiFloat` (`Lib/EpiData5.lean`) by the assumption rules and the Core
rules they decline to:

* the row-sum test `setp.unord.eq.f32` at 2568 is read ideally (`execIdealFloat`), and on a NaN
  operand by the Core comparison, which has a result for every pair of data;
* the reciprocal `rcp.approx.ftz.f32` at 2602 is read as the exact `1 / x` of a nonzero number,
  and on an infinite or NaN operand by the Core table of `rcp.approx`, which has a row for each;
* the packed products `mul.f32x2` at 2642 to 2673 have no Core rule (no rounding modifier), so
  the lane's fact that the ideal rule does not decline them gives their ideal outcome.

`execLocalA_split` reads the kernel's assumption list at a floating step off the single-instruction
sites: the ideal rule, else the approximate one, else Core. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Epilogue
open PTX PTX.V5 PTX.V5.Core PTX.Proof

noncomputable section

/-! ## `.f32` data -/

/-- Every 32-bit pattern decodes to an `.f32` datum. -/
theorem decode_f32 (n : Nat) : ∃ c, FloatFmt.f32.layout.decode n = some c := by
  rcases h : FloatFmt.f32.layout.decode n with _ | c
  · have hne : ∀ {α : Type} (p q : Prop) [Decidable p] [Decidable q] (a b c : α),
        (if p then (if q then some a else some b) else some c) ≠ none := by
      intro α p q _ _ a b c
      split_ifs <;> simp
    exact absurd h (hne _ _ _ _ _)
  · exact ⟨c, rfl⟩

private theorem classify_pattern {v : Value} {n : Nat} (hn : ∀ f, v ≠ .nan f)
    (hp : v.bitPattern = some n) (hb : v.bytes = 4) : ∃ c, classify .f32 v = .ok c := by
  obtain ⟨c, hc⟩ := decode_f32 n
  refine ⟨c, ?_⟩
  have hb' : v.bytes = FloatFmt.f32.bytes := hb
  cases v with
  | nan f => exact absurd rfl (hn f)
  | _ => simp only [classify, hp, hb', ite_true, hc, pure, Except.pure]

theorem d32_bits (x : BitVec 64) : D32 (.bits 32 x) :=
  ⟨classify_pattern (fun _ => by simp) rfl rfl, rfl, nofun⟩

theorem d32_float (r : ℝ) : D32 (.float .f32 r) :=
  ⟨classify_pattern (fun _ => by simp) rfl rfl, rfl, nofun⟩

theorem d32_toValue (c : FVal) : D32 (c.toValue .f32) := by
  rcases c with neg | q | neg | p
  · cases neg
    · exact d32_float 0
    · exact d32_bits _
  · exact d32_float _
  · exact d32_bits _
  · cases p
    · exact ⟨⟨.nan none, rfl⟩, rfl, nofun⟩
    · exact d32_bits _

theorem d32_erealValue (r : EReal) : D32 (Assumption.erealValue .f32 r) := by
  unfold Assumption.erealValue
  split_ifs
  · exact d32_toValue _
  · exact d32_toValue _
  · exact d32_float _

/-- A datum's extended-real reading is a number or declines (NaN); it is never a fault. -/
theorem readEReal_d32 {v : Value} (h : ∃ c, classify .f32 v = .ok c) :
    Assumption.readEReal .f32 v = none ∨ ∃ x, Assumption.readEReal .f32 v = some (.ok x) := by
  obtain ⟨c, hc⟩ := h
  have hd : Assumption.readEReal.ofDatum (.ok c) = none ∨
      ∃ x, Assumption.readEReal.ofDatum (.ok c) = some (.ok x) := by
    rcases c with neg | q | neg | p <;> simp [Assumption.readEReal.ofDatum, pure, Except.pure]
  cases v with
  | float f x =>
    by_cases hf : f = .f32
    · subst hf
      exact Or.inr ⟨(x : EReal), by simp [Assumption.readEReal, pure, Except.pure]⟩
    · simp only [Assumption.readEReal, hf, ite_false, hc]
      exact hd
  | _ => simp only [Assumption.readEReal, hc]; exact hd

/-- A datum that classifies as a number reads as a real. -/
theorem readEReal_fin {v : Value} {q : ℚ} (h : classify .f32 v = .ok (.fin q)) :
    ∃ x : ℝ, Assumption.readEReal .f32 v = some (.ok (x : EReal)) := by
  cases v with
  | float f x =>
    by_cases hf : f = .f32
    · subst hf; exact ⟨x, by simp [Assumption.readEReal, pure, Except.pure]⟩
    · exact ⟨q, by simp [Assumption.readEReal, hf, h, Assumption.readEReal.ofDatum, pure,
        Except.pure]⟩
  | _ => exact ⟨q, by simp [Assumption.readEReal, h, Assumption.readEReal.ofDatum, pure,
      Except.pure]⟩

/-! ## The assumption list at a floating step -/

variable {L : Launch} {g : Nat}

/-- The assumptions after the first two have no local rule for an operation that is no conversion
at a pc that is none of the single-instruction readings' sites. -/
theorem other_rules_none {t : TState} {op : Op} (h1 : t.pc ≠ 2562) (h2 : t.pc ≠ 600)
    (h3 : t.pc ≠ 807) (hc : ∀ c, op ≠ .cvt c) :
    ∀ a ∈ Assumptions.all.drop 2, a.localRule L g t op = none := by
  have hl : Assumptions.lg2Sites.contains t.pc = false := by
    simp [Assumptions.lg2Sites]; omega
  have hd : Assumptions.divFullSites.contains t.pc = false := by
    simp [Assumptions.divFullSites]; omega
  have hn : Assumptions.negSites.contains t.pc = false := by
    simp [Assumptions.negSites]; omega
  intro a ha
  simp only [Assumptions.all, List.drop_succ_cons, List.drop_zero, List.mem_cons,
    List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  rotate_right
  · rfl
  · rfl
  · simp only [Assumptions.lg2Exact, hl]; simp
  · simp only [Assumptions.divFullExact, hd]; simp
  · simp only [Assumptions.negExact, hn]; simp
  · simp only [Assumptions.bf16Exact]
  · rfl
  · rfl
  · rfl

/-- **A floating step off the single-instruction sites**: the ideal rule, else the approximate
rule, else the Core rule. -/
theorem execLocalA_split {t : TState} {op : Op}
    (hpc : Assumptions.emuSites.contains t.pc = false) (h1 : t.pc ≠ 2562) (h2 : t.pc ≠ 600)
    (h3 : t.pc ≠ 807) (hc : ∀ c, op ≠ .cvt c) :
    execLocalA Assumptions.all L g t op =
      ((Assumptions.idealArith.localRule L g t op).getD
        ((Assumptions.approx.localRule L g t op).getD (execLocal L g t op))) := by
  rw [execLocalA_noSegment (segFree_all hpc)]
  have hr : (Assumptions.all.drop 2).findSome? (fun a => a.localRule L g t op) = none :=
    List.findSome?_eq_none_iff.mpr (other_rules_none h1 h2 h3 hc)
  unfold execLocalRule
  show (match (Assumptions.idealArith :: Assumptions.approx :: Assumptions.all.drop 2).findSome?
    (fun a => a.localRule L g t op) with | some r => r | none => execLocal L g t op) = _
  simp only [List.findSome?_cons, hr]
  cases Assumptions.idealArith.localRule L g t op <;>
    cases Assumptions.approx.localRule L g t op <;> rfl

/-! ## The row-sum test at 2568 -/

/-- `setp.unord.eq.f32 %p178, %f1915, 0f00000000`. -/
abbrev setpF : FloatInstr :=
  { op := .setp (.unord .eq) none, ty := ⟨.f32, 1⟩, dsts := [some 178],
    srcs := [.reg 1915, .f32imm 0] }

theorem code_2568 : kernel.code[2568]? = some ⟨none, .float setpF⟩ := by kernel_rfl

theorem classify_zero32 : classify .f32 (.bits 32 (BitVec.ofNat 64 0)) = .ok (.zero false) := by
  rfl

theorem zero32 : Assumption.readEReal .f32 (.bits 32 (BitVec.ofNat 64 0)) = some (.ok 0) := by
  simp only [Assumption.readEReal, classify_zero32]
  rfl

/-- The Core comparison `setp.unord.eq.f32` of a datum with zero has a result. -/
theorem setpF_lane (c : FVal) : ∃ r, setpF.lane [c, .zero false] = some (.pred r) := by
  have h : ∃ r, (FCmp.unord .eq).eval c (.zero false) = some r := by
    simp only [FCmp.eval, Cmp.evalF]; split_ifs <;> exact ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := h
  refine ⟨r, ?_⟩
  simp [FloatInstr.lane, FloatInstr.rule, FloatInstr.compare, FloatInstr.flushIn, hr]

theorem exec_setp {t : TState} (hpc : t.pc = 2568) {x : Value} (hx : t.regs 1915 = some x)
    (hd : D32 x) :
    ∃ b, execLocalA Assumptions.all L g t (.float setpF) =
      .ok (PTX.next (setReg t 178 (.pred b))) := by
  rw [execLocalA_split (by rw [hpc]; decide) (by omega) (by omega) (by omega)
    (fun _ h => Op.noConfusion h)]
  obtain ⟨c, hc⟩ := hd.1
  rcases readEReal_d32 hd.1 with hn | ⟨e, he⟩
  · obtain ⟨r, hr⟩ := setpF_lane c
    refine ⟨r, ?_⟩
    simp [Assumptions.idealArith, Assumption.idealReal, Assumption.FloatForm.ofOp,
      Assumption.isInfConst, Assumption.execIdealFloat, Assumption.readERealOpnd, readReg, hx, hn,
      Assumption.bindRead, pure, Except.pure, Assumptions.approx, Assumption.approxExact,
      Assumption.ApproxForm.ofOp]
    simp [execLocal, Op.rule, FloatInstr.rule, execFloat, boolCombine, FloatFmt.bytes, floatLane,
      readValue, readBits, readReg, hx, hc, classify_zero32, hr, bind, Except.bind, pure,
      Except.pure]
  · refine ⟨Assumption.erealCompare .eq e 0, ?_⟩
    simp [Assumptions.idealArith, Assumption.idealReal, Assumption.FloatForm.ofOp,
      Assumption.isInfConst, Assumption.execIdealFloat, Assumption.readERealOpnd, readReg, hx, he,
      Assumption.bindRead, zero32, pure, Except.pure]

/-! ## The reciprocal at 2602 -/

/-- `rcp.approx.ftz.f32 %f1761, %f1762`. -/
abbrev rcpF : FloatInstr :=
  { op := .rcp, ty := ⟨.f32, 1⟩, mode := .approx, ftz := true, dsts := [some 1761],
    srcs := [.reg 1762] }

theorem code_2602 : kernel.code[2602]? = some ⟨none, .float rcpF⟩ := by kernel_rfl

/-- The Core table of `rcp.approx` has a row for every datum that is no number. -/
theorem rcpF_lane (c : FVal) (h : ∀ q, c ≠ .fin q) : ∃ o, rcpF.lane [c] = some (.val o) := by
  cases c with
  | zero n => cases n <;> exact ⟨_, rfl⟩
  | fin q => exact absurd rfl (h q)
  | inf n => cases n <;> exact ⟨_, rfl⟩
  | nan b => exact ⟨_, rfl⟩

theorem core_rcp {t : TState} {x : Value} {c : FVal} {o : FVal} (hx : t.regs 1762 = some x)
    (hc : classify .f32 x = .ok c) (ho : rcpF.lane [c] = some (.val o)) :
    execLocal L g t (.float rcpF) = .ok (PTX.next (setReg t 1761 (o.toValue .f32))) := by
  simp [execLocal, Op.rule, FloatInstr.rule, execFloat, boolCombine, FloatFmt.bytes, floatLane,
    readValue, readReg, hx, hc, ho, bind, Except.bind, pure, Except.pure]

/-- **The reciprocal at 2602** of a datum that is not a zero writes a datum. -/
theorem exec_rcp {t : TState} (hpc : t.pc = 2602) {x : Value} (hx : t.regs 1762 = some x)
    (hd : D32 x)
    (h0 : ∀ e : EReal, Assumption.readERealOpnd t .f32 (.reg 1762) = some (.ok e) → e ≠ 0) :
    ∃ v, execLocalA Assumptions.all L g t (.float rcpF) =
      .ok (PTX.next (setReg t 1761 v)) ∧ D32 v := by
  rw [execLocalA_split (by rw [hpc]; decide) (by omega) (by omega) (by omega)
    (fun _ h => Op.noConfusion h)]
  obtain ⟨c, hc⟩ := hd.1
  have hI : Assumptions.idealArith.localRule L g t (.float rcpF) = none := by
    simp [Assumptions.idealArith, Assumption.idealReal, Assumption.FloatForm.ofOp]
  have hcore : Assumption.execApproxExact t (.float rcpF) = none →
      (∀ q, c ≠ .fin q) → ∃ v, ((Assumptions.idealArith.localRule L g t (.float rcpF)).getD
        ((Assumptions.approx.localRule L g t (.float rcpF)).getD
          (execLocal L g t (.float rcpF)))) = .ok (PTX.next (setReg t 1761 v)) ∧ D32 v := by
    intro hn hfin
    obtain ⟨o, ho⟩ := rcpF_lane c hfin
    refine ⟨o.toValue .f32, ?_, d32_toValue o⟩
    simp only [hI, Option.getD_none, Assumptions.approx, Assumption.approxExact,
      Assumption.ApproxForm.ofOp]
    simp [hn, core_rcp hx hc ho]
  have hR : Assumption.readERealOpnd t .f32 (.reg 1762) = Assumption.readEReal .f32 x := by
    simp [Assumption.readERealOpnd, readReg, hx, pure, Except.pure]
  rcases readEReal_d32 hd.1 with hn | ⟨e, he⟩
  · refine hcore ?_ fun q hq => ?_
    · simp [Assumption.execApproxExact, Assumption.readFinite, hR, hn, Assumption.bindRead]
    · subst hq
      obtain ⟨r, hr⟩ := readEReal_fin hc
      rw [hn] at hr; cases hr
  by_cases hb : e = ⊤ ∨ e = ⊥
  · refine hcore ?_ fun q hq => ?_
    · simp [Assumption.execApproxExact, Assumption.readFinite, hR, he, hb, Assumption.bindRead]
    · subst hq
      obtain ⟨r, hr⟩ := readEReal_fin hc
      rw [he] at hr
      cases hr
      rcases hb with hb | hb
      · exact EReal.coe_ne_top r hb
      · exact EReal.coe_ne_bot r hb
  have hz : e.toReal ≠ 0 := fun h => by
    rcases EReal.toReal_eq_zero_iff.mp h with h | h | h
    exacts [h0 e (hR.trans he) h, hb (.inl h), hb (.inr h)]
  refine ⟨.float .f32 (1 / e.toReal), ?_, d32_float _⟩
  simp only [hI, Option.getD_none, Assumptions.approx, Assumption.approxExact,
    Assumption.ApproxForm.ofOp]
  simp [Assumption.execApproxExact, Assumption.readFinite, hR, he, hb, hz, Assumption.bindRead,
    pure, Except.pure]

/-! ## The packed products at 2642 to 2673 -/

/-- The packed product at `pc`: `mul.f32x2 %rd(5152 - pc), %rd2378, %rd(5019 - pc)`. -/
@[expose] def mulCheck (pc : Nat) : Bool :=
  match kernel.code[pc]? with
  | some ⟨none, .float f⟩ =>
    decide (f.op = .mul ∧ f.ty = ⟨.f32, 2⟩ ∧ f.srcTys = [] ∧ f.dsts = [some (5152 - pc)] ∧
      f.srcs = [.reg 2378, .reg (5019 - pc)])
  | _ => false

theorem mul_checks : ∀ i < 32, mulCheck (2642 + i) = true := by decide +kernel

theorem emu_ge {pc : Nat} (h : 2560 ≤ pc) : Assumptions.emuSites.contains pc = false := by
  have hlt : ∀ x ∈ Assumptions.emuSites, x < 2560 := by decide +kernel
  rw [Bool.eq_false_iff]
  intro h'
  have := hlt pc (by simpa using h')
  omega

/-- The halves of a 64-bit datum are `.f32` data. -/
theorem d64_halves {x : Value} (h : D64 x) :
    (∃ c, classify .f32 (splitValue 64 x).1 = .ok c) ∧
      ∃ c, classify .f32 (splitValue 64 x).2 = .ok c := by
  rcases h with ⟨y, rfl⟩ | ⟨lo, hi, rfl, hl, hh⟩
  · exact ⟨(d32_bits _).1, (d32_bits _).1⟩
  · exact ⟨hl.1, hh.1⟩

/-- A 64-bit datum's packed reading is a pair of extended reals or declines; never a fault. -/
theorem readPairV_d64 {x : Value} (h : D64 x) :
    Step.readPairV x = none ∨ ∃ p, Step.readPairV x = some (.ok p) := by
  obtain ⟨h0, h1⟩ := d64_halves h
  unfold Step.readPairV
  rcases readEReal_d32 h0 with h0 | ⟨a, h0⟩ <;> rcases readEReal_d32 h1 with h1 | ⟨b, h1⟩ <;>
    simp [h0, h1, pure, Except.pure]

/-- **The ideal packed product of 64-bit data** that does not decline is a pair of results. -/
theorem idealPair_d64 {x y : Value} (hx : D64 x) (hy : D64 y)
    (hn : Step.idealPair Assumption.mulEReal x y ≠ none) :
    ∃ v, Step.idealPair Assumption.mulEReal x y = some (.ok v) ∧ D64 v := by
  unfold Step.idealPair at hn ⊢
  rcases readPairV_d64 hx with h0 | ⟨⟨x0, x1⟩, h0⟩
  · simp [h0, Assumption.bindRead] at hn
  rcases readPairV_d64 hy with h1 | ⟨⟨y0, y1⟩, h1⟩
  · simp [h0, h1, Assumption.bindRead] at hn
  simp only [h0, h1, Assumption.bindRead] at hn ⊢
  rcases hr0 : Assumption.mulEReal x0 y0 with _ | r0 <;>
    rcases hr1 : Assumption.mulEReal x1 y1 with _ | r1 <;> simp only [hr0, hr1] at hn ⊢
  · exact absurd rfl hn
  · exact absurd rfl hn
  · exact absurd rfl hn
  · exact ⟨_, rfl, .inr ⟨_, _, rfl, d32_erealValue _, d32_erealValue _⟩⟩

/-- **A packed product at 2642 to 2673** of 64-bit data that the ideal rule does not decline
writes a 64-bit datum. -/
theorem exec_mul {pc : Nat} {t : TState} {ins : Instr} (h1 : 2642 ≤ pc) (h2 : pc ≤ 2673)
    (hpc : t.pc = pc) (hc : kernel.code[pc]? = some ins) {x y : Value}
    (hx : t.regs 2378 = some x) (hdx : D64 x) (hy : t.regs (5019 - pc) = some y) (hdy : D64 y)
    (hn : Assumption.execIdealFloat L g t ins.op ≠ none) :
    ∃ v, execLocalA Assumptions.all L g t ins.op =
      .ok (PTX.next (setReg t (5152 - pc) v)) ∧ D64 v := by
  have hm := mul_checks (pc - 2642) (by omega)
  rw [show 2642 + (pc - 2642) = pc by omega] at hm
  unfold mulCheck at hm
  rw [hc] at hm
  obtain ⟨gd, op⟩ := ins
  cases gd with
  | some _ => simp at hm
  | none =>
  cases op with
  | float f =>
    obtain ⟨hop, hty, hst, hd, hs⟩ := of_decide_eq_true hm
    have hE := Step.execIdeal_mul2 (L := L) (g := g) hop hty hd hs hx hy
    obtain ⟨v, hv, hdv⟩ := idealPair_d64 hdx hdy fun h => hn (by rw [hE, h]; rfl)
    refine ⟨v, ?_, hdv⟩
    rw [execLocalA_split (by rw [hpc]; exact emu_ge (by omega)) (by omega) (by omega)
      (by omega) (fun _ h => Op.noConfusion h)]
    have hF : Assumption.FloatForm.ofOp (.float f) = some .mulF32x2 := by
      simp [Assumption.FloatForm.ofOp, hop, hty, hst]
    simp only [Assumptions.idealArith, Assumption.idealReal, hF]
    simp [hE, hv, Except.map]
  | _ => simp at hm

/-! ## The floating steps -/

/-- **The floating steps of the epilogue** (`EpiFloat`) for a fact `R` of the lane's states under
which the operand of `rcp.approx` is not a zero and the ideal rule does not decline the packed
products. -/
theorem epiFloat_v5 {R : TState → Prop}
    (h0 : ∀ t, R t → t.pc = 2602 →
      ∀ x : EReal, Assumption.readERealOpnd t .f32 (.reg 1762) = some (.ok x) → x ≠ 0)
    (hd : ∀ t, R t → 2642 ≤ t.pc → t.pc ≤ 2673 → ∀ i, kernel.code[t.pc]? = some i →
      Assumption.execIdealFloat L g t i.op ≠ none) :
    EpiFloat L g R where
  setp t ins hpc _ hc h1915 := by
    obtain rfl := Option.some.inj (hc.symm.trans code_2568)
    obtain ⟨x, hx, hdx⟩ := h1915
    exact exec_setp hpc hx hdx
  rcp t ins hR hpc _ hc h1762 := by
    obtain rfl := Option.some.inj (hc.symm.trans code_2602)
    obtain ⟨x, hx, hdx⟩ := h1762
    have hdx' : D32 x := by
      rcases hdx with hdx | ⟨a, rfl⟩
      · exact hdx
      · exact d32_bits a
    exact exec_rcp hpc hx hdx' (h0 t hR hpc)
  mul pc t ins h1 h2 hR hpc _ hc h2378 hy := by
    obtain ⟨x, hx, hdx⟩ := h2378
    obtain ⟨y, hy, hdy⟩ := hy
    exact exec_mul h1 h2 hpc hc hx hdx hy hdy (hd t hR (hpc ▸ h1) (hpc ▸ h2) ins (hpc ▸ hc))

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Epilogue

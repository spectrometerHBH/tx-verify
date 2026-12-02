-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5Regs
public import Kernels.InklingRelDecode.Proof.Ref.EpiFloatExecV5
public import Kernels.InklingRelDecode.Proof.Ref.EpiFloatV5
public import Kernels.InklingRelDecode.Proof.Ref.Mma
public import Kernels.InklingRelDecode.Proof.Ref.PrologueValsV5
import Mathlib.Tactic.FinCases
import Tactics.KernelRfl
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5
import Lemmas.V5.Step.OutRun
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
import Kernels.InklingRelDecode.Proof.Ref.PrologueKit
import Mathlib.Tactic.IntervalCases

/-! ## Ref.SoftmaxStrictV5Shape -/

section

public section

/-! # The shapes the softmax's floating steps write (pure V5) -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict
open PTX PTX.Assumption PTX.V5.Cert PTX.V5.Core
open Ref.Epilogue (D32 D64 d32_toValue d32_erealValue d32_float d32_bits)

noncomputable section

variable {L : Launch} {g : Nat}

/-- An outcome writes one destination, a value of `Q`. -/
@[expose] def OutW (t : TState) (d : Nat) (Q : Value → Prop) (e : Option (Exec TState)) : Prop :=
  ∀ u, e = some (.ok u) → ∃ v, u = PTX.next (setReg t d v) ∧ Q v

theorem outW_bindRead {t : TState} {d : Nat} {Q : Value → Prop} {α : Type}
    {x : Option (Exec α)} {k : α → Option (Exec TState)} (h : ∀ a, OutW t d Q (k a)) :
    OutW t d Q (bindRead x k) := by
  intro u hu
  unfold bindRead at hu
  split at hu
  · cases hu
  · cases hu
  · exact h _ u hu

theorem outW_map {t : TState} {d : Nat} {Q : Value → Prop} {α : Type} {o : Option α}
    {V : α → Value} (h : ∀ a, Q (V a)) :
    OutW t d Q (o.map fun r => (pure (PTX.next (setReg t d (V r))) : Exec TState)) := by
  intro u hu
  cases o with
  | none => cases hu
  | some a =>
    simp only [Option.map_some, Option.some.injEq, pure, Except.pure, Except.ok.injEq] at hu
    exact ⟨_, hu.symm, h a⟩

theorem outW_put {t : TState} {d : Nat} {Q : Value → Prop} {v : Value} (h : Q v) :
    OutW t d Q (some (pure (PTX.next (setReg t d v)))) := by
  intro u hu
  simp only [Option.some.injEq, pure, Except.pure, Except.ok.injEq] at hu
  exact ⟨v, hu.symm, h⟩

theorem outW_throw {t : TState} {d : Nat} {Q : Value → Prop} {e : Fault} :
    OutW t d Q (some (.error e)) := by
  intro u hu
  cases hu

theorem outW_none {t : TState} {d : Nat} {Q : Value → Prop} : OutW t d Q none := by
  intro u hu
  cases hu

/-- The floating operations whose result is a shape. -/
@[expose] def ShFloat (f : FloatInstr) : Prop :=
  (f.ty = ⟨.f32, 1⟩ ∧ sh1Op f.op = true) ∨ (f.ty = ⟨.f32, 2⟩ ∧ (f.op = .fma ∨ f.op = .add))

/-- **The ideal reading of a floating operation of a shape** writes that shape. -/
theorem ideal_out {t : TState} {f : FloatInstr} {d : Nat} (hd : f.dsts = [some d])
    (hf : ShFloat f) :
    OutW t d (ShV (f.ty.lanes == 2)) (execIdealFloat L g t (.float f)) := by
  obtain ⟨fop, ⟨fmt, lanes⟩, srcTys, cmpTy, rnd, mode, ftz, sat, relu, oob, nanMod, xorsign,
    absMod, dsts, srcs⟩ := f
  simp only at hd
  subst hd
  rcases hf with ⟨hty, hop⟩ | ⟨hty, hop⟩
  · simp only [FTy.mk.injEq] at hty
    obtain ⟨rfl, rfl⟩ := hty
    simp only [sh1Op, Bool.or_eq_true, beq_iff_eq] at hop
    have hq : ∀ r : EReal, ShV ((1 : Nat) == 2) (erealValue .f32 r) := fun r => d32_erealValue r
    rcases hop with ((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
    all_goals
      simp only [execIdealFloat]
      try split
      all_goals (try simp only [List.cons.injEq, Option.some.injEq, and_true,
        reduceCtorEq] at *); try subst_vars
      all_goals try (exfalso; omega)
      all_goals
        repeat (first
          | exact outW_throw
          | exact outW_put (hq _)
          | exact outW_map hq
          | split
          | apply outW_bindRead; intro)
  · simp only [FTy.mk.injEq] at hty
    obtain ⟨rfl, rfl⟩ := hty
    have hq : ∀ r s : EReal, ShV ((2 : Nat) == 2)
        (.pair (erealValue .f32 r) (erealValue .f32 s)) := fun r s =>
      .inr ⟨_, _, rfl, d32_erealValue r, d32_erealValue s⟩
    rcases hop with rfl | rfl
    all_goals
      simp only [execIdealFloat]
      try split
      all_goals (try simp only [List.cons.injEq, Option.some.injEq, and_true,
        reduceCtorEq] at *); try subst_vars
      all_goals try (exfalso; omega)
      all_goals
        repeat (first
          | exact outW_throw
          | exact outW_none
          | exact outW_put (hq _ _)
          | split
          | apply outW_bindRead; intro)

theorem bind_ok {ε α β : Type} {x : Except ε α} {k : α → Except ε β} {u : β}
    (h : (x >>= k) = .ok u) : ∃ a, x = .ok a ∧ k a = .ok u := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem mapM_one {ε β : Type} {f : Nat → Except ε β} {l : List β}
    (h : (List.range 1).mapM f = .ok l) : ∃ o, l = [o] := by
  simp only [List.range_one, List.mapM_cons, List.mapM_nil] at h
  obtain ⟨o, -, h⟩ := bind_ok h
  exact ⟨o, by simpa [bind, Except.bind, pure, Except.pure] using h.symm⟩

theorem mapM_two {ε β : Type} {f : Nat → Except ε β} {l : List β}
    (h : (List.range 2).mapM f = .ok l) : ∃ o0 o1, l = [o0, o1] := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.mapM_cons, List.mapM_nil] at h
  obtain ⟨o0, -, h⟩ := bind_ok h
  obtain ⟨l', h1, h⟩ := bind_ok h
  obtain ⟨o1, -, h1⟩ := bind_ok h1
  refine ⟨o0, o1, ?_⟩
  simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h h1
  rw [← h, ← h1]

/-- **Core's step of a floating operation of a shape** writes that shape. -/
theorem core_out {t u : TState} {f : FloatInstr} {d : Nat} (hd : f.dsts = [some d])
    (hf : ShFloat f) (h : execFloat L g t f = .ok u) :
    ∃ v, u = PTX.next (setReg t d v) ∧ ShV (f.ty.lanes == 2) v := by
  obtain ⟨fop, ⟨fmt, lanes⟩, srcTys, cmpTy, rnd, mode, ftz, sat, relu, oob, nanMod, xorsign,
    absMod, dsts, srcs⟩ := f
  simp only at hd
  subst hd
  rcases hf with ⟨hty, hop⟩ | ⟨hty, hop⟩
  · simp only [FTy.mk.injEq] at hty
    obtain ⟨rfl, rfl⟩ := hty
    simp only [sh1Op, Bool.or_eq_true, beq_iff_eq] at hop
    rcases hop with ((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
    all_goals
      simp only [execFloat] at h
      obtain ⟨comb, -, h⟩ := bind_ok h
      split at h
      · obtain ⟨_, h1, -⟩ := bind_ok h
        cases h1
      split_ifs at h
      all_goals first
        | (obtain ⟨vs, -, h⟩ := bind_ok h
           obtain ⟨outs, ho, h⟩ := bind_ok h
           obtain ⟨o, rfl⟩ := mapM_one ho
           cases o with
           | pred r => cases h
           | val v =>
             simp only [pure, Except.pure, Except.ok.injEq] at h
             exact ⟨_, h.symm, d32_toValue v⟩)
        | cases h
  · simp only [FTy.mk.injEq] at hty
    obtain ⟨rfl, rfl⟩ := hty
    rcases hop with rfl | rfl
    all_goals
      simp only [execFloat] at h
      obtain ⟨comb, -, h⟩ := bind_ok h
      split at h
      · obtain ⟨_, h1, -⟩ := bind_ok h
        cases h1
      split_ifs at h
      all_goals first
        | (obtain ⟨vs, -, h⟩ := bind_ok h
           obtain ⟨outs, ho, h⟩ := bind_ok h
           obtain ⟨o0, o1, rfl⟩ := mapM_two ho
           cases o0 <;> cases o1
           all_goals first
             | (simp only [pure, Except.pure, Except.ok.injEq] at h
                exact ⟨_, h.symm, .inr ⟨_, _, rfl, d32_toValue _, d32_toValue _⟩⟩)
             | cases h)
        | cases h

/-- The approximate readings of a floating operation of a shape write that shape. -/
theorem approx_out {t : TState} {f : FloatInstr} {d : Nat} (hd : f.dsts = [some d])
    (hf : ShFloat f) :
    OutW t d (ShV (f.ty.lanes == 2)) (Assumptions.approx.localRule L g t (.float f)) := by
  intro u hu
  simp only [Assumptions.approx, Assumption.approxExact] at hu
  split at hu
  · rename_i af haf
    split_ifs at hu
    have hl : f.ty.lanes = 1 := by
      simp only [ApproxForm.ofOp] at haf
      split_ifs at haf with h1
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      exact h1.2
    have hfmt : f.ty.fmt = .f32 := by rcases hf with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    rw [hl]
    simp only [execApproxExact, hd, hfmt] at hu
    revert u hu
    show OutW t d (ShV ((1 : Nat) == 2)) _
    split
    all_goals (try simp only [List.cons.injEq, Option.some.injEq, and_true] at *); try subst_vars
    all_goals
      repeat (first
        | exact outW_throw
        | exact outW_put (d32_float _)
        | split
        | apply outW_bindRead; intro)
  · cases hu

/-- The single readings of pcs 600, 807 and 2562 write a `D32`. -/
theorem singles_out {t : TState} {f : FloatInstr} {d : Nat} (hd : f.dsts = [some d]) :
    OutW t d (ShV (f.ty.lanes == 2)) (Assumptions.lg2Exact.localRule L g t (.float f)) ∧
    OutW t d (ShV (f.ty.lanes == 2)) (Assumptions.divFullExact.localRule L g t (.float f)) ∧
    OutW t d (ShV (f.ty.lanes == 2)) (Assumptions.negExact.localRule L g t (.float f)) := by
  obtain ⟨fop, ⟨fmt, lanes⟩, srcTys, cmpTy, rnd, mode, ftz, sat, relu, oob, nanMod, xorsign,
    absMod, dsts, srcs⟩ := f
  simp only at hd
  subst hd
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro u hu
    simp only [Assumptions.lg2Exact, Assumptions.divFullExact, Assumptions.negExact] at hu
    split_ifs at hu
    revert u hu
    simp only
    split
    all_goals (try simp only [List.cons.injEq, Option.some.injEq, and_true, FTy.mk.injEq,
      reduceCtorEq] at *); try subst_vars
    all_goals (try casesm* _ ∧ _); try subst_vars
    all_goals
      repeat (first
        | exact outW_none
        | (intro _ hc; exact hc.elim)
        | exact outW_throw
        | exact outW_put (d32_float _)
        | exact outW_put (d32_erealValue _)
        | split
        | apply outW_bindRead; intro)

theorem ideal_some {t : TState} {op : Op} {e : Exec TState}
    (h : Assumptions.idealArith.localRule L g t op = some e) :
    execIdealFloat L g t op = some e := by
  simp only [Assumptions.idealArith, Assumption.idealReal] at h
  split at h
  · split_ifs at h
    exact h
  · cases h

theorem core_float {t u : TState} {f : FloatInstr} (h : execLocal L g t (.float f) = .ok u) :
    execFloat L g t f = .ok u := by
  unfold execLocal at h
  simp only [Op.rule, FloatInstr.rule] at h
  split_ifs at h
  exact h

/-- **A floating step of a shape writes that shape**, off the software `exp2` blocks. -/
theorem float_shape {t u : TState} {f : FloatInstr} {d : Nat}
    (hemu : Assumptions.emuSites.contains t.pc = false) (hd : f.dsts = [some d])
    (hf : ShFloat f) (h : execLocalA Assumptions.all L g t (.float f) = .ok u) :
    ∃ v, u = PTX.next (setReg t d v) ∧ ShV (f.ty.lanes == 2) v := by
  rw [exec_dispatch hemu] at h
  have hb : Assumptions.bf16Exact.localRule L g t (.float f) = none := rfl
  obtain ⟨s1, s2, s3⟩ := singles_out (L := L) (g := g) (t := t) hd
  cases hI : Assumptions.idealArith.localRule L g t (.float f) with
  | some e =>
    rw [hI] at h
    exact ideal_out hd hf u (by rw [ideal_some hI]; exact congrArg some h)
  | none =>
  cases hA : Assumptions.approx.localRule L g t (.float f) with
  | some e =>
    rw [hI, hA] at h
    exact approx_out hd hf u (by rw [hA]; exact congrArg some h)
  | none =>
  cases hL : Assumptions.lg2Exact.localRule L g t (.float f) with
  | some e =>
    rw [hI, hA, hL] at h
    exact s1 u (by rw [hL]; exact congrArg some h)
  | none =>
  cases hD : Assumptions.divFullExact.localRule L g t (.float f) with
  | some e =>
    rw [hI, hA, hL, hD] at h
    exact s2 u (by rw [hD]; exact congrArg some h)
  | none =>
  cases hN : Assumptions.negExact.localRule L g t (.float f) with
  | some e =>
    rw [hI, hA, hL, hD, hN] at h
    exact s3 u (by rw [hN]; exact congrArg some h)
  | none =>
    rw [hI, hA, hL, hD, hN, hb] at h
    exact core_out hd hf (core_float h)

/-- The readings of a conversion `cvt.f32.bf16` write a `D32`. -/
theorem cvt_shape {t u : TState} {c : CvtInstr}
    (hemu : Assumptions.emuSites.contains t.pc = false) (hdst : c.dst = .float .f32)
    (hsrc : c.src = .float .bf16) (hext : c.ext = .same) (hn : c.srcs.length = 1)
    (h : execLocalA Assumptions.all L g t (.cvt c) = .ok u) :
    ∃ v, u = PTX.next (setReg t c.d v) ∧ D32 v := by
  rw [exec_dispatch hemu] at h
  obtain ⟨h3, h4, h5⟩ := rest_nonfloat (L := L) (g := g) (t := t) (op := .cvt c)
    (fun _ h => Op.noConfusion h)
  have hw : c.widenF16? = none := by
    unfold CvtInstr.widenF16?
    rw [hdst, hsrc]
  have hp : c.packF16? = none := by
    unfold CvtInstr.packF16?
    rw [hdst]
  have h1 : Assumptions.idealArith.localRule L g t (.cvt c) = none :=
    idealReal_localRule_none fun f hf => by
      simp only [FloatForm.ofOp, hw, hp, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, reduceCtorEq] at hf
  have h2 : Assumptions.approx.localRule L g t (.cvt c) = none :=
    approxExact_localRule_none fun f hf => by simp [ApproxForm.ofOp] at hf
  rw [h1, h2, h3, h4, h5] at h
  obtain ⟨a, ha⟩ : ∃ a, c.srcs = [a] := by
    match hs : c.srcs, hn with
    | [a], _ => exact ⟨a, rfl⟩
  cases hb : Assumptions.bf16Exact.localRule L g t (.cvt c) with
  | some e =>
    rw [hb] at h
    have hw : OutW t c.d D32 (Assumptions.bf16Exact.localRule L g t (.cvt c)) := by
      simp only [Assumptions.bf16Exact, hdst, hsrc, ha]
      cases c.rnd <;> simp only
      all_goals
        repeat (first
          | exact outW_none
          | exact outW_put (d32_erealValue _)
          | split
          | apply outW_bindRead; intro)
    exact hw u (by rw [hb]; exact congrArg some h)
  | none =>
    rw [hb] at h
    simp only [Option.none_or, Option.getD_none] at h
    unfold execLocal at h
    simp only [Op.rule, CvtInstr.rule] at h
    split_ifs at h
    simp only [execCvt, hdst, hsrc, ha, FType.fmt?, hext, cvtFloatDst_same] at h
    obtain ⟨x, -, h⟩ := bind_ok h
    have fin : ∀ {y : Exec FVal}, (y >>= fun y =>
        (pure (PTX.next (setReg t c.d (FVal.toValue .f32 y))) : Exec TState)) = .ok u →
        ∃ v, u = PTX.next (setReg t c.d v) ∧ D32 v := by
      intro y hy
      obtain ⟨y, -, hy⟩ := bind_ok hy
      simp only [pure, Except.pure, Except.ok.injEq] at hy
      exact ⟨_, hy.symm, d32_toValue y⟩
    split at h
    · exact fin h
    · split at h
      · exact fin h
      · exact fin h

/-! ## Moves and selections -/

/-- A 32-bit read of a `D32` operand is a `D32`. -/
theorem read_d32 {t : TState} {sh : ShF} {o : Opnd} {v : Value} (ho : d32Opnd sh o = true)
    (hr : ∀ r, o = .reg r → ∀ x, t.regs r = some x → D32 x)
    (h : readValue L g t 32 o = .ok v) : D32 v := by
  cases o with
  | reg r =>
    simp only [readValue, readReg] at h
    split at h
    · rename_i x hx
      cases h
      exact hr r rfl _ hx
    · cases h
  | f32imm n =>
    simp only [readValue, readBits] at h
    obtain ⟨x, -, h⟩ := bind_ok h
    cases h
    exact d32_bits _
  | _ => simp [d32Opnd] at ho

/-- Two `D32` words join into a `D64`. -/
theorem join_d64 {x y : Value} (hx : D32 x) (hy : D32 y) : D64 (joinValue x y) := by
  unfold joinValue
  split
  · exact absurd rfl (hx.2.2 _ _ _)
  · rename_i w a w' b
    have h1 : w / 8 = 4 := by simpa [Value.bytes] using hx.2.1
    have h2 : w' / 8 = 4 := by simpa [Value.bytes] using hy.2.1
    split_ifs with hc
    · rw [show 2 * w = 64 by omega]
      exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, _, rfl, hx, hy⟩
  · exact .inr ⟨x, y, rfl, hx, hy⟩

/-- The halves of a `D64` are `D32`. -/
theorem split_d32 {x : Value} (h : D64 x) :
    D32 (splitValue 64 x).1 ∧ D32 (splitValue 64 x).2 := by
  rcases h with ⟨y, rfl⟩ | ⟨lo, hi, rfl, hl, hh⟩
  · exact ⟨d32_bits _, d32_bits _⟩
  · exact ⟨hl, hh⟩

theorem move_exec {t : TState} {m : MoveInstr} (hr : m.rule = some .threadMove) :
    execLocal L g t (.move m) = execMove L g t (.move m) := by
  simp [execLocal, Op.rule, hr]

theorem selp_exec {t : TState} {i : IntInstr} (hr : i.rule = some .threadMove) :
    execLocal L g t (.int i) = execMove L g t (.int i) := by
  simp [execLocal, Op.rule, hr]

/-- An operation that is no floating one or conversion takes Core's rule. -/
theorem plain_exec {t : TState} {op : Op} (hemu : Assumptions.emuSites.contains t.pc = false)
    (hf : ∀ f, op ≠ .float f) (hc : ∀ c, op ≠ .cvt c) :
    execLocalA Assumptions.all L g t op = execLocal L g t op := by
  rw [exec_dispatch hemu]
  obtain ⟨h3, h4, h5⟩ := rest_nonfloat (L := L) (g := g) (t := t) hf
  have hF : FloatForm.ofOp op = none := by
    cases op with
    | float f => exact absurd rfl (hf f)
    | cvt c => exact absurd rfl (hc c)
    | _ => rfl
  have h1 : Assumptions.idealArith.localRule L g t op = none :=
    idealReal_localRule_none fun f h => by rw [hF] at h; cases h
  have h2 : Assumptions.approx.localRule L g t op = none :=
    approxExact_localRule_none fun f h => by
      cases op with
      | float f => exact absurd rfl (hf f)
      | _ => simp [ApproxForm.ofOp] at h
  have h6 : Assumptions.bf16Exact.localRule L g t op = none := by
    cases op with
    | cvt c => exact absurd rfl (hc c)
    | _ => rfl
  rw [h1, h2, h3, h4, h5, h6]
  rfl

theorem ite_ok {α : Type} {c : Prop} [Decidable c] {x : Exec α} {k : Unit → Exec α}
    {e : Fault} {u : α} (h : (if c then x else (throw e >>= k)) = .ok u) : x = .ok u := by
  by_cases hc : c
  · simpa [hc] using h
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨_, h1, -⟩ := bind_ok h
    cases h1

theorem scalar_out {t u : TState} {d : Nat} {a : Opnd}
    (h : execMove L g t (.move ⟨.scalar, .int .b 32, [some d], [a]⟩) = .ok u) :
    ∃ v, readValue L g t 32 a = .ok v ∧ u = PTX.next (setReg t d v) := by
  simp only [execMove, DType.width, reduceCtorEq, ↓reduceIte] at h
  obtain ⟨v, hv, h⟩ := bind_ok h
  refine ⟨v, hv, ?_⟩
  have h' := ite_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h'
  exact h'.symm

theorem pack_out {t u : TState} {d a b : Nat}
    (h : execMove L g t (.move ⟨.pack, .int .b 64, [some d], [.reg a, .reg b]⟩) = .ok u) :
    ∃ x y, t.regs a = some x ∧ t.regs b = some y ∧ u = PTX.next (setReg t d (joinValue x y)) := by
  simp only [execMove, DType.width, readValue, readReg] at h
  obtain ⟨x, hx, h⟩ := bind_ok h
  obtain ⟨y, hy, h⟩ := bind_ok h
  cases hx' : t.regs a with
  | none => simp [hx'] at hx
  | some x' =>
  cases hy' : t.regs b with
  | none => simp [hy'] at hy
  | some y' =>
  simp only [hx', hy', pure, Except.pure, Except.ok.injEq] at hx hy
  subst hx hy
  refine ⟨_, _, rfl, rfl, ?_⟩
  have h' := ite_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h'
  exact h'.symm

theorem unpack_out {t u : TState} {lo hi a : Nat}
    (h : execMove L g t (.move ⟨.unpack, .int .b 64, [some lo, some hi], [.reg a]⟩) = .ok u) :
    ∃ v, t.regs a = some v ∧
      u = PTX.next (setReg (setReg t lo (splitValue 64 v).1) hi (splitValue 64 v).2) := by
  simp only [execMove, DType.width, readValue, readReg] at h
  obtain ⟨v, hv, h⟩ := bind_ok h
  cases hv' : t.regs a with
  | none => simp [hv'] at hv
  | some v' =>
    simp only [hv', pure, Except.pure, Except.ok.injEq] at hv
    subst hv
    refine ⟨_, rfl, ?_⟩
    have h2 := ite_ok (ite_ok h)
    simp only [pure, Except.pure, Except.ok.injEq] at h2
    exact h2.symm

theorem selp_out {t u : TState} {i : IntInstr} {d p : Nat} {a b : Opnd} (hop : i.op = .selp)
    (hd : i.dsts = [some d]) (hs : i.srcs = [a, b, .reg p])
    (h : execMove L g t (.int i) = .ok u) :
    ∃ (pick : Bool) (v : Value), readValue L g t i.ty.width (if pick then a else b) = .ok v ∧
      u = PTX.next (setReg t d v) := by
  simp only [execMove, hop, hd, hs] at h
  obtain ⟨x, -, h⟩ := bind_ok h
  split at h
  · rename_i pick
    obtain ⟨v, hv, h⟩ := bind_ok h
    refine ⟨pick, v, hv, ?_⟩
    have h' := ite_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h'
    exact h'.symm
  · cases h

/-! ## The shapes of `shOut` -/

theorem regs_next {t : TState} {d : Nat} {v : Value} :
    (PTX.next (setReg t d v)).regs d = some v := by
  simp [PTX.next, setReg]

/-- **The shapes an instruction writes hold after its step.** -/
theorem shOut_sound {t u : TState} {op : Op} (hsh : ShOk t.pc t)
    (h : execLocalA Assumptions.all L g t op = .ok u) :
    ∀ w k, (w, k) ∈ shOut t.pc op → ∃ v, u.regs w = some v ∧ ShV k v := by
  intro w k hm
  unfold shOut shOutWith at hm
  cases hemu : Assumptions.emuSites.contains t.pc with
  | true => simp only [hemu, ↓reduceIte, List.not_mem_nil] at hm
  | false =>
  simp only [hemu, Bool.false_eq_true, ↓reduceIte] at hm
  have shr : ∀ r k, shAt r t.pc = some k → ∀ x, t.regs r = some x → ShV k x := by
    intro r k hr x hx
    obtain ⟨v, hv, hd⟩ := hsh r k hr
    rw [hx] at hv
    cases hv
    exact hd
  cases op with
  | float f =>
    simp only at hm
    split at hm
    · rename_i d hd
      split_ifs at hm with h1 h2
      · simp only [List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        simp only [Bool.and_eq_true, beq_iff_eq] at h1
        obtain ⟨v, rfl, hv⟩ := float_shape hemu hd (.inl h1) h
        rw [h1.1] at hv
        exact ⟨v, regs_next, hv⟩
      · simp only [List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h2
        obtain ⟨v, rfl, hv⟩ := float_shape hemu hd (.inr ⟨h2.1.1, h2.1.2⟩) h
        rw [h2.1.1] at hv
        exact ⟨v, regs_next, hv⟩
      · simp at hm
    · simp at hm
  | cvt c =>
    simp only at hm
    split_ifs at hm with h1
    · simp only [List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      obtain ⟨v, rfl, hv⟩ := cvt_shape hemu h1.1.1.1 h1.1.1.2 h1.1.2 h1.2 h
      exact ⟨v, regs_next, hv⟩
    · simp at hm
  | move m =>
    simp only at hm
    split_ifs at hm with hr
    · simp at hm
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hr
    rw [plain_exec hemu (fun _ h => Op.noConfusion h) (fun _ h => Op.noConfusion h),
      move_exec hr] at h
    obtain ⟨kind, ty, dsts, srcs⟩ := m
    simp only at hm
    split at hm
    · rename_i d a
      split_ifs at hm with h1
      · simp only [List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        obtain ⟨v, hv, rfl⟩ := scalar_out h
        exact ⟨v, regs_next, read_d32 h1 (fun r hr x hx => shr r false (by
          subst hr; simpa [d32Opnd] using h1) x hx) hv⟩
      · simp at hm
    · rename_i d a b
      split_ifs at hm with h1
      · simp only [List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        simp only [Bool.and_eq_true, beq_iff_eq] at h1
        obtain ⟨x, y, hx, hy, rfl⟩ := pack_out h
        exact ⟨_, regs_next, join_d64 (shr a false h1.1.2 x hx) (shr b false h1.2 y hy)⟩
      · simp at hm
    · rename_i lo hi a
      split_ifs at hm with h1
      · simp only [beq_iff_eq] at h1
        obtain ⟨v, hv, rfl⟩ := unpack_out h
        have hd := split_d32 (shr a true h1 v hv)
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        by_cases he : hi = w
        · subst he
          refine ⟨(splitValue 64 v).2, by simp [PTX.next, setReg], ?_⟩
          rcases hm with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact hd.2
        · rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨(splitValue 64 v).1, ?_, hd.1⟩
            simp [PTX.next, setReg, Function.update_of_ne (Ne.symm he)]
          · exact absurd rfl he
      · simp at hm
    · simp at hm
  | int i =>
    simp only at hm
    split at hm
    · rename_i d a b p hop hd hs
      split_ifs at hm with h1
      · simp only [List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        simp only [Bool.and_eq_true, beq_iff_eq] at h1
        obtain ⟨⟨⟨hr, hw⟩, ha⟩, hb⟩ := h1
        rw [plain_exec hemu (fun _ h => Op.noConfusion h) (fun _ h => Op.noConfusion h),
          selp_exec hr] at h
        obtain ⟨pick, v, hv, rfl⟩ := selp_out hop hd hs h
        rw [hw] at hv
        refine ⟨v, regs_next, ?_⟩
        cases pick
        · exact read_d32 hb (fun r hr x hx => shr r false (by
            subst hr; simpa [d32Opnd] using hb) x hx) hv
        · exact read_d32 ha (fun r hr x hx => shr r false (by
            subst hr; simpa [d32Opnd] using ha) x hx) hv
      · simp at hm
    · simp at hm
  | _ => simp at hm

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict

end
end

/-! ## Ref.PrologueStrictV5Step -/

section

public section

/-! # The strict step of the prologue's value machine (pure V5)

`OkP Q L g d`: the window's predicate of a value state. The request words the state has loaded
are the launch's (`cu_seqlens_q[r]`, `cu_seqlens_q[r + 1]`, `seq_lens[r]` with `r` the CTA's
`%ctaid.z`), and every query half is two bytes. It holds at the first state (`okP_init`) and is
kept by the successor on well-formed events (`okP_next`).

`stepForQ`: every value state but the exit, satisfying `OkP`, meets the strict step obligation
under the typed invariant `Inv` for every well-formed event (`WfP`): the post-event state
satisfies the invariant (`inv_event`); the local steps from it never fail at a division (`noDiv`
away from the walks of pcs 41 and 180, `div_ld2` and `div_bar2` on them); so the control step
reaches its successor's concrete state of the invariant (`post_strict`), where the data facts
hold (`dataStep_all`, whose local undefined behaviour is refuted the same way).

The typed invariant holds at the prologue's entry (pc 27): at the startup's `.dp` exit
(`inv_entry`) and at the prologue's first state (`inv_init`), when the Tensor Memory base word is
a 32-bit word. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueStrict
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open Proof.Prologue Ref.Prologue

noncomputable section

variable {Q : Params} {L : Launch} {g : Nat} {w : Value} {m : Mem0}

/-- **The window's predicate of a value state**: the loaded request words are the launch's and
every query half is two bytes. -/
@[expose] def OkP (Q : Params) (L : Launch) (g : Nat) (d : Data.D) : Prop :=
  (37 ≤ Site.pc d.c.site → d.c.first = b32 (Q.qStart (ctaZ L g))) ∧
  (41 ≤ Site.pc d.c.site → d.c.last = b32 (Q.qStart (ctaZ L g + 1))) ∧
  (130 ≤ Site.pc d.c.site → d.c.seq = b32 (Q.seqK (ctaZ L g))) ∧
  ∀ k : Fin 64, (d.v.q k).bytes = 2

/-! ## The sites' positions -/

/-- The positions of the sites other than the last request load and the barrier of pc 180
avoid the walks to the divisions. -/
@[expose] def farB (s : Site) : Bool :=
  s == .ld 2 || s == .bar2 || decide (Site.pc s ≤ 37) ||
    (decide (130 ≤ Site.pc s) && decide (Site.pc s < 180)) || decide (183 ≤ Site.pc s)

theorem farB_all (s : Site) : farB s = true := by
  cases s <;> repeat' (rename_i j; revert j)
  all_goals decide +kernel

theorem pc_le (s : Site) : Site.pc s ≤ 574 := by
  cases s <;> repeat' (rename_i j; revert j)
  all_goals decide +kernel

theorem site_far {s : Site} (h1 : s ≠ .ld 2) (h2 : s ≠ .bar2) :
    Site.pc s ≤ 37 ∨ (130 ≤ Site.pc s ∧ Site.pc s < 180) ∨ 183 ≤ Site.pc s := by
  have := farB_all s
  simp only [farB, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.and_eq_true] at this
  rcases this with ((((h | h) | h) | h) | h)
  · exact absurd h h1
  · exact absurd h h2
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-! ## The control successor -/

/-- Only the exit hands the thread over. -/
theorem next_none_exit {c : Control.D} {e : Event} (h : Ref.Prologue.next Q L g c e = some none) :
    c.site = .exit := by
  obtain ⟨s, a1, a2, a3, a4, a5⟩ := c
  cases s <;> simp only [Ref.Prologue.next] at h <;> (try split at h) <;>
    (try split at h) <;> simp_all

/-- The successor of a site past the request loads keeps the request words. -/
theorem next_words {c c' : Control.D} {e : Event} (h0 : c.site ≠ .sMax)
    (hl : ∀ k, c.site ≠ .ld k) (h : Ref.Prologue.next Q L g c e = some (some c')) :
    c'.first = c.first ∧ c'.last = c.last ∧ c'.seq = c.seq := by
  obtain ⟨s, a1, a2, a3, a4, a5⟩ := c
  cases s <;> simp only [Ref.Prologue.next] at h <;> (try split at h) <;>
    (try split at h) <;> simp_all <;> (try (obtain rfl := h; simp))

/-- The sites from the first election on. -/
@[expose] def late : Site → Bool
  | .sMax | .ld _ => false
  | _ => true

/-- The successors of the sites from the first election on are from it on. -/
@[expose] def lateB (s : Site) : Bool :=
  !late s || ((PrologueVals.succs s).all late && decide (130 ≤ Site.pc s))

theorem lateB_all (s : Site) : lateB s = true := by
  cases s <;> repeat' (rename_i j; revert j)
  all_goals decide +kernel

theorem late_pc {s : Site} (h : late s = true) : 130 ≤ Site.pc s := by
  have := lateB_all s
  simp only [lateB, h, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at this
  exact this.2

theorem late_of_bare {s : Site} (h : PrologueVals.Bare s) : late s = true := by
  cases s with
  | sMax => simp [PrologueVals.Bare, Data.tags, Data.oldTags, Data.pos, Data.early] at h
  | ld k => simp [PrologueVals.Bare, Data.tags, Data.oldTags, Data.pos, Data.early] at h
  | _ => rfl

/-- The successor of a site from the first election on is from it on. -/
theorem next_late {c c' : Control.D} {e : Event} (hl : late c.site = true)
    (h : Ref.Prologue.next Q L g c e = some (some c')) : late c'.site = true := by
  by_cases hb : PrologueVals.Bare c.site
  · exact late_of_bare (PrologueVals.bare_next Q L g hb h)
  · have hm := (PrologueVals.next_succ Q L g hb h).1
    have := lateB_all c.site
    simp only [lateB, hl, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      List.all_eq_true] at this
    exact this.1 _ hm

/-! ## The window's predicate along the successor -/

theorem loadVal_of {bs : List (Option Byte)} {v : Value} (h : rebuild 3 bs = .ok v) :
    (rebuild 3 bs).toOption.getD (b32 0) = v := by
  rw [h]; rfl

/-- **The window's predicate is kept** by the successor on a well-formed event. -/
theorem okP_next {d d' : Data.D} {e : Event} (hk : OkP Q L g d) (hW : WfP Q L g e)
    (hpc : e.pc = Site.pc d.c.site) (h : PrologueVals.succ Q L g d e = some (some d')) :
    OkP Q L g d' := by
  obtain ⟨c, hn, rfl⟩ := PrologueVals.succ_split h
  obtain ⟨h1, h2, h3, hq⟩ := hk
  have hq' : ∀ k : Fin 64, ((Data.record d e).q k).bytes = 2 := by
    intro k
    unfold Data.record
    split
    · exact hq k
    · rename_i j acc bs hs he
      simp only
      by_cases hkj : k = j
      · subst hkj
        rw [hs] at hpc
        obtain ⟨x, hx⟩ := hW.qry k.val k.isLt hpc acc bs he
        simp only [Function.update_self, Data.loadVal, loadVal_of hx]
        rfl
      · rw [Function.update_of_ne hkj]
        exact hq k
    · exact hq k
  suffices H : (37 ≤ Site.pc c.site → c.first = b32 (Q.qStart (ctaZ L g))) ∧
      (41 ≤ Site.pc c.site → c.last = b32 (Q.qStart (ctaZ L g + 1))) ∧
      (130 ≤ Site.pc c.site → c.seq = b32 (Q.seqK (ctaZ L g))) from
    ⟨H.1, H.2.1, H.2.2, hq'⟩
  clear hq' hq h
  by_cases hl : late d.c.site = true
  · obtain ⟨e1, e2, e3⟩ := next_words (by rintro h; rw [h] at hl; cases hl)
      (fun k h => by rw [h] at hl; cases hl) hn
    have hp := late_pc hl
    have hp' := late_pc (next_late hl hn)
    exact ⟨fun _ => e1 ▸ h1 (by omega), fun _ => e2 ▸ h2 (by omega), fun _ => e3 ▸ h3 hp⟩
  obtain ⟨⟨s, a1, a2, a3, a4, a5⟩, v⟩ := d
  simp only at hl h1 h2 h3 hpc hn ⊢
  cases s with
  | sMax =>
    simp only [Ref.Prologue.next, Option.some.injEq] at hn
    subst hn
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> (simp [Site.pc] at h)
  | ld k =>
    simp only [Ref.Prologue.next] at hn
    split at hn
    · rename_i acc bs he
      fin_cases k
      · simp only [Option.some.injEq] at hn
        subst hn
        refine ⟨fun _ => loadVal_of (hW.first hpc acc bs he), fun h => ?_, fun h => ?_⟩ <;>
          (simp [Site.pc] at h)
      · simp only [Option.some.injEq] at hn
        subst hn
        refine ⟨fun _ => h1 (by simp [Site.pc]), fun _ => loadVal_of (hW.last hpc acc bs he),
          fun h => ?_⟩
        all_goals simp [Site.pc] at h
      · simp only [Option.some.injEq] at hn
        subst hn
        exact ⟨fun _ => h1 (by simp [Site.pc]), fun _ => h2 (by simp [Site.pc]),
          fun _ => loadVal_of (hW.seq hpc acc bs he)⟩
    · cases hn
  | _ => simp [late] at hl

/-- **The window's predicate at the first state.** -/
theorem okP_init : OkP Q L g (PrologueVals.machine Q L g w).init := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun _ => rfl⟩ <;>
    (have h' : _ ≤ 27 := h; omega)

/-! ## The strict step -/

/-- No local step from a post-event state reaches a failing division. -/
theorem post_noDiv (hp : Pre Q L m) (hg : g < L.threads) {d : Data.D} {t u : TState}
    {e : Event} {ins : Instr} (hk : OkP Q L g d) (hW : WfP Q L g e)
    (hat : Ref.Prologue.AtD Q L g w d.c t) (hc : kernel.code[Site.pc d.c.site]? = some ins)
    (hf : Fires (Site.pc d.c.site) (eventTmpl Assumptions.all L g t ins.op) e (some u))
    (hu : Inv u) :
    ∀ s, Relation.ReflTransGen (Tau kernel Assumptions.all L g) u s → Inv s →
      (s.pc = 59 ∨ s.pc = 182) → ¬ LocalUb L g s := by
  obtain ⟨h1, h2, h3, -⟩ := hk
  have hepc := PTX.Proof.fires_event_pc hf
  by_cases hs2 : d.c.site = .ld 2
  · have hpc : Site.pc d.c.site = 41 := by rw [hs2]; rfl
    rw [hpc] at hc hf h1 h2
    exact div_ld2 hp hg hs2 hat hc hf (h1 (by decide)) (h2 (by decide))
      (hW.seq (hepc.trans hpc)) hu
  by_cases hsb : d.c.site = .bar2
  · have hpc : Site.pc d.c.site = 180 := by rw [hsb]; rfl
    rw [hpc] at hc hf h1 h2 h3
    exact div_bar2 hp hg hsb hat hc hf (h1 (by decide)) (h2 (by decide)) (h3 (by decide)) hu
  intro s hr hi
  have hpc := Ref.Prologue.atD_pc hat
  have h27 := PrologueVals.pc_ge d.c.site
  have hle := pc_le d.c.site
  obtain ⟨hup, -⟩ := PrologueVals.event_keep (L := L) (g := g) hpc h27 hle hf
  have := noDiv hu (by have := site_far hs2 hsb; omega) hr
  omega

/-- **The strict step of the prologue's value machine**: from a value state other than the exit
satisfying `OkP`, every well-formed event leads to a successor's concrete state of the typed
invariant, or is dead. -/
theorem stepForQ (hp : Pre Q L m) (hg : g < L.threads) (d : Data.D) (hs : d.c.site ≠ .exit)
    (hk : OkP Q L g d) (e : Event) :
    (PrologueVals.machine Q L g w).StepForQ Inv (WfP Q L g) d e := by
  intro t u ins hat hinv hc hI hW hf
  change kernel.code[Site.pc d.c.site]? = some ins at hc
  change Fires (Site.pc d.c.site) (eventTmpl Assumptions.all L g t ins.op) e (some u) at hf
  have hstep := Ref.Prologue.stepR_all (g := g) (w := w) hp d.c
  obtain ⟨ins0, hc0, hpost⟩ := hstep.post
  obtain rfl : ins0 = ins := Option.some.inj (hc0.symm.trans hc)
  obtain ⟨ins1, hc1, hl, -⟩ := hstep.step.site hinv
  obtain rfl : ins1 = ins0 := Option.some.inj (hc1.symm.trans hc)
  have hpc := Ref.Prologue.atD_pc hat.1
  have hu : Inv u := inv_event hp hat.1 (hpc ▸ hc) hl hI hW (hpc ▸ hf)
  have hdiv := post_noDiv hp hg hk hW hat.1 hc hf hu
  rcases post_strict hpost hat.1 hinv hf hu hdiv with hn | ⟨c', t', hn, hr, hat', hinv', hI'⟩ |
    ⟨hn, hd⟩
  · exact absurd (next_none_exit hn) hs
  · have hsucc : PrologueVals.succ Q L g d e = some (some ⟨c', Data.record d e⟩) := by
      simp [PrologueVals.succ, hn]
    have hstops := SiteMachine.stops_of_atD (C := Ref.Prologue.machine Q L g w)
      (fun c => Ref.Prologue.stepAt_all hp c) hat' hinv'
    rcases PrologueVals.dataStep_all (g := g) (w := w) hp d _ hat hinv hc hf hsucc hr hstops
      hat' hinv' with hD | ⟨s, hrs, hub⟩
    · exact .inl ⟨_, t', hsucc, hr, ⟨hat', hD⟩, hinv', hI'⟩
    · have his := tauStar_inv hrs hu
      exact absurd hub (hdiv s hrs his (localUb_div his hub))
  · refine .inr ⟨?_, hd⟩
    change (Ref.Prologue.next Q L g d.c e).map _ = none
    rw [hn]
    rfl

/-! ## The typed invariant at the prologue's entry -/

theorem mem_of_lookup {l : List (Nat × VTag)} {r : Nat} {tg : VTag} (h : l.lookup r = some tg) :
    (r, tg) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    by_cases hr : r = a
    · subst hr
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self ..
    · simp only [List.lookup, beq_false_of_ne hr] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem tab27 : tab 27 = [(2022, .bits 64), (2021, .bits 64), (526, .bits 32), (2018, .bits 64),
    (464, .bits 32), (528, .bits 32), (2020, .bits 64), (530, .bits 32), (531, .bits 32),
    (532, .bits 32), (529, .bits 32), (463, .bits 32), (462, .bits 32)] := by
  decide +kernel

/-- **The typed invariant at the startup's `.dp` exit** (pc 27), when the Tensor Memory base word
is a 32-bit word. -/
theorem inv_entry {d : Ref.Startup.D} {t : TState} (h : Ref.Startup.AtD Q L g d t)
    (hs : d.site = .enter .dp) (hw : ∃ x, d.w = .bits 32 x) : Inv t := by
  obtain ⟨hpc, -, -, hf, hC, hR⟩ := h
  have h27 : t.pc = 27 := by rw [hpc, hs]; rfl
  rw [Ref.Startup.Regs, hs] at hR
  obtain ⟨hT, hW, -, hD⟩ := hR
  obtain ⟨-, hTid, hSp, hHc, hHr, hPr, hSb, hBt, -, -⟩ := hC
  obtain ⟨-, hSq, -, hCu, hSeq, -, hQ⟩ := hD
  have e1 : Ref.Startup.regTid = 462 := by kernel_rfl
  have e2 : Ref.Startup.regSplits = 532 := by kernel_rfl
  have e3 : Ref.Startup.regHeadCols = 531 := by kernel_rfl
  have e4 : Ref.Startup.regHeadRows = 530 := by kernel_rfl
  have e5 : Ref.Startup.regPageRows = 529 := by kernel_rfl
  have e6 : Ref.Startup.regStrideBt = 528 := by kernel_rfl
  have e7 : Ref.Startup.regBt = 2020 := by kernel_rfl
  have e8 : Ref.Startup.regTmem = 463 := by kernel_rfl
  have e9 : Ref.Startup.regWarp = 464 := by kernel_rfl
  have e10 : Ref.Startup.regStrideQ = 526 := by kernel_rfl
  have e11 : Ref.Startup.regCu = 2022 := by kernel_rfl
  have e12 : Ref.Startup.regSeq = 2021 := by kernel_rfl
  have e13 : Ref.Startup.regQ = 2018 := by kernel_rfl
  obtain ⟨x, hx⟩ := hw
  refine ⟨by omega, by omega, hf, fun r tg hl => ?_⟩
  rw [h27, tab27] at hl
  have hm := mem_of_lookup hl
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, e11 ▸ hCu, _, rfl⟩
  · exact ⟨_, e12 ▸ hSeq, _, rfl⟩
  · exact ⟨_, e10 ▸ hSq, _, rfl⟩
  · exact ⟨_, e13 ▸ hQ, _, rfl⟩
  · exact ⟨_, e9 ▸ hW, _, rfl⟩
  · exact ⟨_, e6 ▸ hSb, _, rfl⟩
  · exact ⟨_, e7 ▸ hBt, _, rfl⟩
  · exact ⟨_, e4 ▸ hHr, _, rfl⟩
  · exact ⟨_, e3 ▸ hHc, _, rfl⟩
  · exact ⟨_, e2 ▸ hSp, _, rfl⟩
  · exact ⟨_, e5 ▸ hPr, _, rfl⟩
  · exact ⟨_, e8 ▸ hx ▸ hT, _, rfl⟩
  · exact ⟨_, e1 ▸ hTid, _, rfl⟩

/-- **The typed invariant at the prologue's first state**, when the Tensor Memory base word is a
32-bit word. -/
theorem inv_init {t : TState} (h : Ref.Prologue.AtD Q L g w Ref.Prologue.init t)
    (hw : ∃ x, w = .bits 32 x) : Inv t := by
  obtain ⟨R0, hpc, -, -, hf, hR, hF, -⟩ := h
  obtain ⟨-, h462, h463, h464, h532, h531, h530, h529, h528, h2020, -, -, -, h526, h2022, h2021,
    -, h2018⟩ := entry_regs (regs := t.regs) hR hF
  obtain ⟨x, rfl⟩ := hw
  have h27 : t.pc = 27 := hpc
  refine ⟨by omega, by omega, hf, fun r tg hl => ?_⟩
  rw [h27, tab27] at hl
  have hm := mem_of_lookup hl
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, h2022, _, rfl⟩
  · exact ⟨_, h2021, _, rfl⟩
  · exact ⟨_, h526, _, rfl⟩
  · exact ⟨_, h2018, _, rfl⟩
  · exact ⟨_, h464, _, rfl⟩
  · exact ⟨_, h528, _, rfl⟩
  · exact ⟨_, h2020, _, rfl⟩
  · exact ⟨_, h530, _, rfl⟩
  · exact ⟨_, h531, _, rfl⟩
  · exact ⟨_, h532, _, rfl⟩
  · exact ⟨_, h529, _, rfl⟩
  · exact ⟨_, h463, _, rfl⟩
  · exact ⟨_, h462, _, rfl⟩

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueStrict

end

end

/-! ## Ref.SoftmaxValsAlpha -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX PTX.V5 PTX.V5.Core
open Proof.Softmax.Data

noncomputable section

variable {L : Launch} {g : Nat}

private theorem alpha_float_rule {t : TState} {f : FloatInstr}
    (hpc : 1839 ≤ t.pc ∧ t.pc ≤ 1845) :
    execLocalA Assumptions.all L g t (.float f) =
      ((Assumptions.idealArith.localRule L g t (.float f)).orElse fun _ =>
        Assumptions.approx.localRule L g t (.float f)).getD
        (execLocal L g t (.float f)) := by
  let i : Fin 7 := ⟨t.pc - 1839, by omega⟩
  have ht : t.pc = 1839 + i.val := by dsimp [i]; omega
  have hc := (by decide : ∀ j : Fin 7,
    Assumptions.emuSites.contains (1839 + j.val) = false ∧
      (1839 + j.val) ∉ Assumptions.lg2Sites ∧
      (1839 + j.val) ∉ Assumptions.divFullSites ∧
      (1839 + j.val) ∉ Assumptions.negSites) i
  rw [← ht] at hc
  obtain ⟨hseg, n1, n2, n3⟩ := hc
  rw [execLocalA_noSegment (Ref.Softmax.segFree_all hseg)]
  have r1 : (Assumptions.swExp2 kernel).localRule L g t (.float f) = none := rfl
  have r2 : Assumptions.commitOrder.localRule L g t (.float f) = none := rfl
  have r3 : Assumptions.pollAgree.localRule L g t (.float f) = none := rfl
  have r4 : Assumptions.setMaxNRegSync.localRule L g t (.float f) = none := rfl
  have r5 : Assumptions.inputReadOnly.localRule L g t (.float f) = none := rfl
  cases h1 : Assumptions.idealArith.localRule L g t (.float f) <;>
    cases h2 : Assumptions.approx.localRule L g t (.float f) <;>
    simp [execLocalRule, Assumptions.all, List.findSome?, h1, h2, r1, r2, r3, r4, r5,
      Assumptions.lg2Exact, Assumptions.divFullExact, Assumptions.negExact,
      Assumptions.bf16Exact, n1, n2, n3]

private abbrev maxInstr : FloatInstr :=
  { Ref.Vals.maxI with dsts := [some 1522], srcs := [.reg 1914, .reg 1520, .reg 1521] }

private theorem max_exec {t : TState} {m a b : Value} (hpc : t.pc = 1839)
    (hm : t.regs 1914 = some m) (ha : t.regs 1520 = some a) (hb : t.regs 1521 = some b) :
    execLocalA Assumptions.all L g t (.float maxInstr) =
      (Ref.Vals.maxE [m, a, b]).map fun v => PTX.next (setReg t 1522 v) := by
  let ideal := Ref.Vals.idealMax [m, a, b]
  have hf : Assumption.execIdealFloat L g t (.float maxInstr) =
      ideal.map (Except.map fun v => PTX.next (setReg t 1522 v)) := by
    unfold ideal Assumption.execIdealFloat Ref.Vals.idealMax
    simp only [Assumption.readERealOpnd, readReg, hm, ha, hb, Except.pure, pure,
      V5.Step.bindRead_map]
    rfl
  rw [alpha_float_rule (by omega)]
  have hform : Assumption.FloatForm.ofOp (.float maxInstr) = some (.max .f32) := rfl
  have happrox : Assumptions.approx.localRule L g t (.float maxInstr) = none := rfl
  unfold Ref.Vals.maxE
  cases hr : ideal with
  | some r =>
    rw [hr] at hf
    change Ref.Vals.idealMax [m, a, b] = some r at hr
    simp [Assumptions.idealArith, Assumption.idealReal, hform, hf, hr]
  | none =>
    rw [hr] at hf
    change Ref.Vals.idealMax [m, a, b] = none at hr
    simp [Assumptions.idealArith, Assumption.idealReal, hform, hf, hr, happrox]
    rw [V5.Cert.execLocal_float rfl]
    simp [execFloat, maxInstr, Ref.Vals.maxI, Ref.Vals.ty1, Ref.Vals.coreFloat, boolCombine,
      readValue, readReg, hm, ha, hb, FloatFmt.bytes, pure, Except.pure, bind, Except.bind]
    cases classify .f32 (floatLane ⟨.f32, 1⟩ m 0) <;>
      cases classify .f32 (floatLane ⟨.f32, 1⟩ a 0) <;>
      cases classify .f32 (floatLane ⟨.f32, 1⟩ b 0) <;> rfl

/-- The first step of the scale-factor calculation combines the carried maximum
and the two halves of the row maximum. -/
theorem seg_alpha_max (m a b : Value) :
    Ref.Softmax.Seg L g 1839 1840
      (fun R => R 1914 = some m ∧ R 1520 = some a ∧ R 1521 = some b)
      (fun R => R 1522 = some (Lib.mxWord m a b)) := by
  apply Ref.Softmax.seg_one (op := .float maxInstr) (by kernel_rfl) rfl
  rintro t hpc hs ha hf ⟨hm, hleft, hright⟩
  have h := max_exec (L := L) (g := g) hpc hm hleft hright
  cases he : Ref.Vals.maxE [m, a, b] with
  | error f => exact .inl ⟨f, h.trans (congrArg _ he)⟩
  | ok v =>
    refine .inr ⟨PTX.next (setReg t 1522 v), h.trans (congrArg _ he),
      by simp [PTX.next, setReg, hpc], hs, ha, hf, ?_⟩
    simp [PTX.next, setReg, Lib.mxWord, he, Ref.Vals.okVal]

private abbrev subInstr : FloatInstr :=
  { Ref.Vals.subI false with dsts := [some 1524], srcs := [.reg 1914, .reg 1523] }

private theorem sub_exec {t : TState} {m a : Value} (hpc : t.pc = 1842)
    (hm : t.regs 1914 = some m) (ha : t.regs 1523 = some a) :
    execLocalA Assumptions.all L g t (.float subInstr) =
      (Ref.Vals.subE false m a).map fun v => PTX.next (setReg t 1524 v) := by
  let ideal := Ref.Vals.idealSub m a
  have hf : Assumption.execIdealFloat L g t (.float subInstr) =
      ideal.map (Except.map fun v => PTX.next (setReg t 1524 v)) := by
    unfold ideal Assumption.execIdealFloat Ref.Vals.idealSub
    simp only [Assumption.readERealOpnd, readReg, hm, ha, Except.pure, pure,
      V5.Step.bindRead_map, Option.map_map]
    rfl
  rw [alpha_float_rule (by omega)]
  have hform : Assumption.FloatForm.ofOp (.float subInstr) = some (.subRn .f32) := rfl
  have happrox : Assumptions.approx.localRule L g t (.float subInstr) = none := rfl
  unfold Ref.Vals.subE
  cases hr : ideal with
  | some r =>
    rw [hr] at hf
    change Ref.Vals.idealSub m a = some r at hr
    simp [Assumptions.idealArith, Assumption.idealReal, hform, hf, hr]
  | none =>
    rw [hr] at hf
    change Ref.Vals.idealSub m a = none at hr
    simp [Assumptions.idealArith, Assumption.idealReal, hform, hf, hr, happrox]
    rw [V5.Cert.execLocal_float rfl]
    simp [execFloat, subInstr, Ref.Vals.subI, Ref.Vals.ty1, Ref.Vals.coreFloat, boolCombine,
      readValue, readReg, hm, ha, FloatFmt.bytes, pure, Except.pure, bind, Except.bind]
    cases classify .f32 (floatLane ⟨.f32, 1⟩ m 0) <;>
      cases classify .f32 (floatLane ⟨.f32, 1⟩ a 0) <;> rfl

private abbrev cmpInstr (d a : Nat) (cmp : Cmp) (b : Nat) : FloatInstr :=
  { Ref.Vals.setpI (.ord cmp) false with dsts := [some d], srcs := [.reg a, .f32imm b] }

private theorem setp_exec {t : TState} {d a : Nat} {cmp : Cmp} {av : Value} {b : Nat}
    (hpc : 1839 ≤ t.pc ∧ t.pc ≤ 1845) (ha : t.regs a = some av) :
    execLocalA Assumptions.all L g t (.float (cmpInstr d a cmp b)) =
      (Ref.Vals.setpE (.ord cmp) false av (b32 b)).map
        fun p => PTX.next (setReg t d (.pred p)) := by
  let f := cmpInstr d a cmp b
  let ideal := Ref.Vals.idealSetp (.ord cmp) av (b32 b)
  have hf : Assumption.execIdealFloat L g t (.float f) =
      ideal.map (Except.map fun p => PTX.next (setReg t d (.pred p))) := by
    unfold ideal Assumption.execIdealFloat Ref.Vals.idealSetp
    simp only [f, Ref.Vals.fcmpBase, Assumption.readERealOpnd, readReg, ha, Except.pure,
      pure, V5.Step.bindRead_map]
    rfl
  change execLocalA Assumptions.all L g t (.float f) = _
  rw [alpha_float_rule hpc]
  have hform : Assumption.FloatForm.ofOp (.float f) =
      if Assumption.isInfConst (.f32imm b) then some (.setpInf .f32) else some (.setp .f32) := by
    simp [f, Assumption.FloatForm.ofOp, Assumption.isInfConst]
    split <;> rfl
  have happrox : Assumptions.approx.localRule L g t (.float f) = none := rfl
  have hideal : Assumptions.idealArith.localRule L g t (.float f) =
      Assumption.execIdealFloat L g t (.float f) := by
    cases h : Assumption.isInfConst (.f32imm b) <;>
      simp [Assumptions.idealArith, Assumption.idealReal, hform, h]
  rw [hideal, happrox, hf]
  unfold Ref.Vals.setpE
  cases hr : ideal with
  | some r =>
    change Ref.Vals.idealSetp (.ord cmp) av (b32 b) = some r at hr
    simp [hr]
  | none =>
    change Ref.Vals.idealSetp (.ord cmp) av (b32 b) = none at hr
    simp [hr]
    rw [V5.Cert.execLocal_float rfl]
    simp [execFloat, f, Ref.Vals.setpI, Ref.Vals.ty1, Ref.Vals.coreSetp, boolCombine,
      readValue, readReg, readBits, ha, b32, FloatFmt.bytes, floatLane, pure, Except.pure,
      bind, Except.bind]
    cases classify .f32 av with
    | error e => rfl
    | ok x =>
      cases classify .f32 (.bits 32 (BitVec.ofNat 64 b)) with
      | error e => rfl
      | ok y =>
        dsimp only
        rw [show (cmpInstr d a cmp b).lane [x, y] =
          (Ref.Vals.setpI (.ord cmp) false).lane [x, y] from rfl]
        cases hresult : (Ref.Vals.setpI (.ord cmp) false).lane [x, y] with
        | none => rfl
        | some o =>
          cases o with
          | pred r => rfl
          | val v =>
            simp only [FloatInstr.lane] at hresult
            split at hresult <;> simp_all

private abbrev ex2Instr : FloatInstr :=
  { Ref.Vals.ex2I true with dsts := [some 1269], srcs := [.reg 1270] }

private theorem ex2_exec {t : TState} {a : Value} (hpc : t.pc = 1845)
    (ha : t.regs 1270 = some a) :
    execLocalA Assumptions.all L g t (.float ex2Instr) =
      (Ref.Vals.ex2E true a).map fun v => PTX.next (setReg t 1269 v) := by
  let approx := Ref.Vals.ex2Val a
  have hf : Assumption.execApproxExact t (.float ex2Instr) =
      approx.map (Except.map fun v => PTX.next (setReg t 1269 v)) := by
    unfold approx Ref.Vals.ex2Val Ref.Vals.finiteVal Assumption.execApproxExact
    simp only [Assumption.readFinite, Assumption.readERealOpnd, readReg, ha, pure, Except.pure,
      V5.Step.bindRead_map]
    congr 1
  rw [alpha_float_rule (by omega)]
  have hform : Assumption.ApproxForm.ofOp (.float ex2Instr) = some (.ex2 .f32) := rfl
  have hideal : Assumptions.idealArith.localRule L g t (.float ex2Instr) = none := rfl
  unfold Ref.Vals.ex2E
  cases hr : approx with
  | some r =>
    rw [hr] at hf
    change Ref.Vals.ex2Val a = some r at hr
    simp [Assumptions.approx, Assumption.approxExact, hform, hf, hr, hideal]
  | none =>
    rw [hr] at hf
    change Ref.Vals.ex2Val a = none at hr
    simp [Assumptions.approx, Assumption.approxExact, hform, hf, hr, hideal]
    rw [V5.Cert.execLocal_float rfl]
    simp [execFloat, ex2Instr, Ref.Vals.ex2I, Ref.Vals.ty1, Ref.Vals.coreFloat, boolCombine,
      readValue, readReg, ha, FloatFmt.bytes, pure, Except.pure, bind, Except.bind]
    cases classify .f32 (floatLane ⟨.f32, 1⟩ a 0) with
    | error e => rfl
    | ok x =>
      dsimp only
      rw [show ex2Instr.lane [x] = (Ref.Vals.ex2I true).lane [x] from rfl]
      cases (Ref.Vals.ex2I true).lane [x] with
      | none => rfl
      | some o => cases o <;> rfl

private abbrev selpOp (d p b : Nat) (literal : Nat) : Op :=
  .int ⟨.selp, .float .f32, false, [some d], [.f32imm literal, .reg b, .reg p]⟩

private theorem selp_exec {t : TState} {d p b : Nat} {literal : Nat} {bv : Value} {c : Bool}
    (hpc : t.pc = 1841 ∨ t.pc = 1846)
    (hp : t.regs p = some (.pred c)) (hb : t.regs b = some bv) :
    execLocalA Assumptions.all L g t (selpOp d p b literal) =
      let v := if c then b32 literal else bv
      if v.bytes = 4 then .ok (PTX.next (setReg t d v)) else .error .typeMismatch := by
  have hn : Assumptions.emuSites.contains t.pc = false := by
    rcases hpc with h | h <;> rw [h] <;> decide
  rw [Ref.Softmax.execLocalA_plain hn rfl, PTX.execLocal_selp rfl]
  cases c <;> simp [execMove, readReg, hp, hb, readValue, readBits, b32, DType.width,
    bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] <;>
    split <;> simp_all

private def Registers (facts : List (Nat × Value)) (R : Nat → Option Value) : Prop :=
  ∀ p ∈ facts, R p.1 = some p.2

/-- A crossing whose undefined behaviour can occur only before the destination pc. -/
@[expose] def AlphaPrefix (L : Launch) (g a b : Nat)
    (P Q : (Nat → Option Value) → Prop) : Prop :=
  ∀ t : TState, t.pc = a → t.sub = 0 → t.acc = [] → t.fault = none → P t.regs →
    ∃ u, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t u ∧
      ((u.pc = b ∧ u.sub = 0 ∧ u.acc = [] ∧ u.fault = none ∧ Q u.regs) ∨
        (u.pc < b ∧ ∃ f, out kernel Assumptions.all L g u = .ev (.ub f)))

private theorem AlphaPrefix.comp {a b c : Nat} {P Q R : (Nat → Option Value) → Prop}
    (h : AlphaPrefix L g a b P Q) (h' : AlphaPrefix L g b c Q R) (hbc : b ≤ c) :
    AlphaPrefix L g a c P R := by
  intro t hpc hsub hacc ht hp
  obtain ⟨u, hu, hq | ⟨hb, hf⟩⟩ := h t hpc hsub hacc ht hp
  · obtain ⟨v, hv, hr⟩ := h' u hq.1 hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2
    exact ⟨v, hu.trans hv, hr⟩
  · exact ⟨u, hu, .inr ⟨hb.trans_le hbc, hf⟩⟩

private theorem AlphaPrefix.mono {a b : Nat} {P P' Q Q' : (Nat → Option Value) → Prop}
    (h : AlphaPrefix L g a b P Q) (hp : ∀ R, P' R → P R) (hq : ∀ R, Q R → Q' R) :
    AlphaPrefix L g a b P' Q' := by
  intro t hpc hsub hacc ht hp'
  obtain ⟨u, hu, ⟨hpc', hs, ha, hf, hq'⟩ | hf⟩ := h t hpc hsub hacc ht (hp _ hp')
  · exact ⟨u, hu, .inl ⟨hpc', hs, ha, hf, hq _ hq'⟩⟩
  · exact ⟨u, hu, .inr hf⟩

/-- A state reached at the boundary of a forward local prefix has its register facts. -/
theorem AlphaPrefix.at_of_forward {a b : Nat} {P Q : (Nat → Option Value) → Prop}
    (h : AlphaPrefix L g a b P Q) {s t : TState}
    (hpc : s.pc = a) (hsub : s.sub = 0) (hacc : s.acc = []) (hf : s.fault = none)
    (hp : P s.regs) (htpc : t.pc = b)
    (ht : Relation.ReflTransGen (Tau kernel Assumptions.all L g) s t)
    (hnext : ∀ u, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t u →
      t.pc ≤ u.pc ∧ (u.pc = t.pc → u = t))
    (hprev : ∀ u, u.pc = b →
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t → u = t) :
    t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧ Q t.regs := by
  rcases h s hpc hsub hacc hf hp with ⟨u, hu, hq | ⟨hbefore, f, ho⟩⟩
  · rcases V5.Core.rtg_tau_total ht hu with htu | hut
    · have e : u = t := (hnext u htu).2 (hq.1.trans htpc.symm)
      exact e ▸ hq.2
    · have e : u = t := hprev u hq.1 hut
      exact e ▸ hq.2
  · rcases V5.Core.rtg_tau_total ht hu with htu | hut
    · have hh := (hnext u htu).1
      omega
    · rcases Relation.ReflTransGen.cases_head hut with e | ⟨v, huv, _⟩
      · subst u
        omega
      · exact (V5.Core.not_tau_of_stops ⟨_, ho⟩ huv).elim

private theorem seg_value {pc dst : Nat} {op : Op} {facts : List (Nat × Value)}
    {r : Exec Value} {v : Value}
    (hc : kernel.code[pc]? = some ⟨none, op⟩) (hl : op.isLocal = true)
    (hnew : dst ∉ facts.map Prod.fst)
    (hv : ∀ a, r = .ok a → a = v)
    (he : ∀ t, t.pc = pc → Registers facts t.regs →
      execLocalA Assumptions.all L g t op = r.map fun a => PTX.next (setReg t dst a)) :
    AlphaPrefix L g pc (pc + 1) (Registers facts) (Registers ((dst, v) :: facts)) := by
  intro t hpc hsub hacc hf hF
  have hex := he t hpc hF
  have hc' : kernel.code[t.pc]? = some ⟨none, op⟩ := hpc ▸ hc
  cases h : r with
  | error f =>
    have herror : execLocalA Assumptions.all L g t op = .error f := hex.trans (congrArg _ h)
    refine ⟨t, .refl, .inr ⟨by omega, f, ?_⟩⟩
    simp [out, hf, hc', guardHolds, pure, Except.pure, hl, herror]
  | ok a =>
    have hval := hv a h
    subst a
    let u := PTX.next (setReg t dst v)
    have hstep : execLocalA Assumptions.all L g t op = .ok u := hex.trans (congrArg _ h)
    have htau : Tau kernel Assumptions.all L g t u := by
      simp [Tau, out, hf, hc', guardHolds, pure, Except.pure, hl, hstep]
    refine ⟨u, .single htau, .inl ⟨by simp [u, PTX.next, setReg, hpc], hsub, hacc, hf, ?_⟩⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · simp [u, PTX.next, setReg]
    · have hne : p.1 ≠ dst := fun e => hnew (e ▸ List.mem_map_of_mem hp)
      simpa [u, PTX.next, setReg, Function.update_of_ne hne] using hF p hp

private theorem okVal_eq_of_ok {r : Exec Value} {a d : Value} (h : r = .ok a) :
    a = Ref.Vals.okVal d r := by
  rw [h]
  rfl

private theorem pred_eq_of_ok {r : Exec Bool} {a : Value} (h : r.map Value.pred = .ok a) :
    a = .pred (Ref.Vals.okPred r) := by
  cases r with
  | ok b => exact (Except.ok.inj h).symm
  | error f => cases h

private def select (v : Value) : Exec Value :=
  if v.bytes = 4 then .ok v else .error .typeMismatch

private theorem select_eq_of_ok {v a : Value} (h : select v = .ok a) : a = v := by
  unfold select at h
  split at h
  · exact (Except.ok.inj h).symm
  · cases h

private theorem map_select (v : Value) (f : Value → TState) :
    (select v).map f = (if v.bytes = 4 then .ok (f v) else .error .typeMismatch) := by
  unfold select
  split <;> rfl

/-- The arithmetic inputs and the final rescale facts come from the same checked steps. -/
theorem alpha_prefixes (m a b : Value) :
    let V := Lib.alphaVal (scaleW L) m (Lib.mxWord m a b)
    AlphaPrefix L g 1839 1842 (AlphaIn L m a b)
      (fun R => R 1914 = some m ∧ R 1523 = some (V 1523)) ∧
    AlphaPrefix L g 1839 1843 (AlphaIn L m a b)
      (fun R => R 498 = some (scaleW L) ∧ R 1524 = some (V 1524)) ∧
    AlphaPrefix L g 1839 1847 (AlphaIn L m a b)
      (fun R => R 1523 = some (V 1523) ∧ AlphaOut L m a b R) := by
  dsimp only
  let c := scaleW L
  let mx := Lib.mxWord m a b
  let p0 := Ref.Vals.okPred (Ref.Vals.setpE (.ord .eq) false mx (b32 4286578688))
  let mu := if p0 then b32 0 else mx
  let delta := Ref.Vals.okVal (.bits 32 0) (Ref.Vals.subE false m mu)
  let log := Ref.Vals.okVal (.bits 32 0) (Ref.Vals.mulE false c delta)
  let keep := Ref.Vals.okPred (Ref.Vals.setpE (.ord .ge) false log (b32 3238002688))
  let pow := Ref.Vals.okVal (.bits 32 0) (Ref.Vals.ex2E true log)
  let factor := if keep then b32 1065353216 else pow
  let f0 := [(498, c), (1914, m), (1520, a), (1521, b)]
  let f1 := (1522, mx) :: f0
  let zeroPred := match (Ref.Softmax.insAt 1840).op with
    | .float f => (f.dsts.head?.join).getD 0
    | _ => 0
  let f2 := (zeroPred, .pred p0) :: f1
  let f3 := (1523, mu) :: f2
  let f4 := (1524, delta) :: f3
  let f5 := (1270, log) :: f4
  let keepPred := match (Ref.Softmax.insAt 1844).op with
    | .float f => (f.dsts.head?.join).getD 0
    | _ => 0
  let f6 := (keepPred, .pred keep) :: f5
  let f7 := (1269, pow) :: f6
  let f8 := (507, factor) :: f7
  have hzreg : zeroPred = 167 := by kernel_rfl
  have hkreg : keepPred = 168 := by kernel_rfl
  have s1 : AlphaPrefix L g 1839 1840 (Registers f0) (Registers f1) := by
    refine seg_value (op := .float maxInstr) (by kernel_rfl) rfl (by simp [f0])
      (fun _ h => okVal_eq_of_ok h) fun t hp h => ?_
    exact max_exec hp (h (1914, m) (by simp [f0])) (h (1520, a) (by simp [f0]))
      (h (1521, b) (by simp [f0]))
  have s2 : AlphaPrefix L g 1840 1841 (Registers f1) (Registers f2) := by
    refine seg_value (op := .float (cmpInstr 167 1522 .eq 4286578688))
      (by kernel_rfl) rfl (by simp [hzreg, f1, f0])
      (fun _ h => pred_eq_of_ok h) fun t hp h => ?_
    exact (setp_exec (by omega) (h (1522, mx) (by simp [f1]))).trans
      (by cases Ref.Vals.setpE (.ord .eq) false mx (b32 4286578688) <;> rfl)
  have s3 : AlphaPrefix L g 1841 1842 (Registers f2) (Registers f3) := by
    refine seg_value (op := selpOp 1523 167 1522 0) (by kernel_rfl) rfl
      (by simp [hzreg, f2, f1, f0])
      (fun _ h => select_eq_of_ok h) fun t hp h => ?_
    exact (selp_exec (.inl hp) (h (zeroPred, .pred p0) (by simp [f2]))
      (h (1522, mx) (by simp [hzreg, f2, f1]))).trans
        (map_select mu (fun v => PTX.next (setReg t 1523 v))).symm
  have s4 : AlphaPrefix L g 1842 1843 (Registers f3) (Registers f4) := by
    refine seg_value (op := .float subInstr) (by kernel_rfl) rfl (by simp [f3, hzreg, f2, f1, f0])
      (fun _ h => okVal_eq_of_ok h) fun t hp h => ?_
    exact sub_exec hp (h (1914, m) (by simp [f3, hzreg, f2, f1, f0]))
      (h (1523, mu) (by simp [f3]))
  have s5 : AlphaPrefix L g 1843 1844 (Registers f4) (Registers f5) := by
    refine seg_value (op := .float (mulInstr 1270 (.reg 498) (.reg 1524)))
      (by kernel_rfl) rfl (by simp [f4, f3, hzreg, f2, f1, f0])
      (fun _ h => okVal_eq_of_ok h) fun t hp h => ?_
    have h498 := h (498, c) (by simp [f4, f3, hzreg, f2, f1, f0])
    have h1524 := h (1524, delta) (by simp [f4])
    exact mul_exec (.inr (.inl hp)) (V5.Step.readValue_reg h498) (V5.Step.readValue_reg h1524)
      (V5.Step.readERealOpnd_reg h498) (V5.Step.readERealOpnd_reg h1524)
  have s6 : AlphaPrefix L g 1844 1845 (Registers f5) (Registers f6) := by
    refine seg_value (op := .float (cmpInstr 168 1270 .ge 3238002688))
      (by kernel_rfl) rfl (by simp [hkreg, f5, f4, f3, hzreg, f2, f1, f0])
      (fun _ h => pred_eq_of_ok h) fun t hp h => ?_
    exact (setp_exec (by omega) (h (1270, log) (by simp [f5]))).trans
      (by cases Ref.Vals.setpE (.ord .ge) false log (b32 3238002688) <;> rfl)
  have s7 : AlphaPrefix L g 1845 1846 (Registers f6) (Registers f7) := by
    refine seg_value (op := .float ex2Instr) (by kernel_rfl) rfl
      (by simp [hkreg, f6, f5, f4, f3, hzreg, f2, f1, f0])
      (fun _ h => okVal_eq_of_ok h) fun t hp h => ?_
    exact ex2_exec hp (h (1270, log) (by simp [hkreg, f6, f5]))
  have s8 : AlphaPrefix L g 1846 1847 (Registers f7) (Registers f8) := by
    refine seg_value (op := selpOp 507 168 1269 1065353216)
      (by kernel_rfl) rfl (by simp [f7, hkreg, f6, f5, f4, f3, hzreg, f2, f1, f0])
      (fun _ h => select_eq_of_ok h) fun t hp h => ?_
    exact (selp_exec (.inr hp) (h (keepPred, .pred keep) (by simp [f7, f6]))
      (h (1269, pow) (by simp [f7]))).trans
        (map_select factor (fun v => PTX.next (setReg t 507 v))).symm
  have input : ∀ R, AlphaIn L m a b R → Registers f0 R := by
    rintro R ⟨hc, hm, ha, hb⟩ p hp
    simp only [f0, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hc
    · exact hm
    · exact ha
    · exact hb
  have hmu : Lib.alphaVal c m mx 1523 = mu := by
    simp [Lib.alphaVal, Lib.alphaIn, mu, p0, Ref.Vals.predOf, Ref.Vals.opndVal, b32]
    rfl
  have hdelta : Lib.alphaVal c m mx 1524 = delta := by
    simp [Lib.alphaVal, Lib.alphaIn, delta, mu, p0, Ref.Vals.predOf, Ref.Vals.opndVal, b32]
    rfl
  have cut3 := (s1.comp s2 (by decide)).comp s3 (by decide)
  have cut4 := cut3.comp s4 (by decide)
  have cut8 := (((cut4.comp s5 (by decide)).comp s6 (by decide)).comp s7 (by decide)).comp s8
    (by decide)
  refine ⟨cut3.mono input ?_, cut4.mono input ?_, cut8.mono input ?_⟩
  · intro R h
    rw [hmu]
    exact ⟨h (1914, m) (by simp [f3, hzreg, f2, f1, f0]), h (1523, mu) (by simp [f3])⟩
  · intro R h
    rw [hdelta]
    exact ⟨h (498, c) (by simp [f4, f3, hzreg, f2, f1, f0]), h (1524, delta) (by simp [f4])⟩
  · intro R h
    refine ⟨?_, ?_⟩
    · rw [hmu]
      exact h (1523, mu) (by simp [f8, f7, hkreg, f6, f5, f4, f3])
    intro p hp
    have hk : Lib.alphaVal c m mx 168 = .pred keep := by
      simp [Lib.alphaVal, Lib.alphaIn, keep, log, delta, mu, p0,
        Ref.Vals.predOf, Ref.Vals.opndVal, b32]
      rfl
    have hf : Lib.alphaVal c m mx 507 = factor := by
      simp [Lib.alphaVal, Lib.alphaIn, factor, pow, keep, log, delta, mu, p0,
        Ref.Vals.predOf, Ref.Vals.opndVal, b32]
      rfl
    change p ∈ [(498, c), (1914, m), (1522, mx), (168, Lib.alphaVal c m mx 168),
      (507, Lib.alphaVal c m mx 507)] at hp
    simp only [hk, hf, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      apply h <;> simp [f8, f7, hkreg, f6, f5, f4, f3, hzreg, f2, f1, f0]

/-- The calculation of the round's factor from the two half maxima. -/
theorem alpha_run (m a b : Value) :
    Ref.Softmax.Seg L g 1839 1847 (AlphaIn L m a b) (AlphaOut L m a b) := by
  intro t hpc hsub hacc hf hp
  obtain ⟨u, hu, hq | he⟩ := (alpha_prefixes (L := L) (g := g) m a b).2.2
    t hpc hsub hacc hf hp
  · exact ⟨u, hu, .inl ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.2⟩⟩
  · exact ⟨u, hu, .inr he.2⟩

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

end
end

/-! ## Ref.SoftmaxValsV5Blk -/

section

public section

/-! # The round's key column over the softmax value machine (`Ref/SoftmaxValsV5Blk.lean`)

The round's key column `%r1912` (`block e i * 128`) with the words that compute it: the column
stride `%r501` (`splits * 128`, pc 943), the next column `%r503` (pc 1057), the key block `%r1913`
and the next key block `%r502`. Six instructions write them (`bkW`): pc 943, the first round's
block at pc 947, the round increment at pcs 1046 and 1047, and the next round's words at pcs 1051
and 1057. A table of relations between the words (`bkAt`, the atoms `BA`) holds at every pc of
the softmax code (`bk_run`); the facts `BlkAt` of a state are the table's at its site's pc, and
`blkStep` proves that they hold after every step of the value machine. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.EventFrame
open PTX.Kernels.InklingRelDecode.Proof.Softmax PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax (EvPost writesOf insAt hooks u32 block slook
  spath reduceSPath)

noncomputable section

variable {e : Entry} {L : Launch} {g : Nat} {R0 : Nat → Option Value}

/-! ## The table -/

/-- The registers of the atoms. -/
@[expose] def bkRegs : List Nat := [1912, 1913, 501, 502, 503, 532, 478]

theorem holds_congr {a : BA} {R R' : Nat → Option Value} (hk : ∀ r ∈ bkRegs, R' r = R r)
    (h : a.holds e R) : a.holds e R' := by
  have k : ∀ r ∈ bkRegs, R' r = R r := hk
  simp only [bkRegs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at k
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := k
  cases a <;> simp only [BA.holds, k1, k2, k3, k4, k5, k6, k7] at h ⊢ <;> exact h

/-- **The table holds at a state.** -/
@[expose] def BkT (e : Entry) (t : TState) : Prop := ∀ a ∈ bkAt t.pc, a.holds e t.regs

/-- The pcs of the softmax code. -/
@[expose] def bkIvs : List (Nat × Nat) := [(576, 1755), (2560, 6)]

/-- The writers of the words. -/
@[expose] def bkW : List Nat := [943, 947, 1046, 1047, 1051, 1057]

/-- A step from `pc` to `a` writing `w`: `a` lands well, its atoms are `pc`'s and `w` writes no
word. -/
@[expose] def bkStepOk (pc a : Nat) (w : List Nat) : Bool :=
  okPc bkIvs a && (bkAt a).all (bkAt pc).contains && bkRegs.all (fun r => !w.contains r)

/-- The check of an instruction of the softmax code. -/
@[expose] def bkIns (pc : Nat) (ins : Instr) : Bool :=
  if bkW.contains pc then
    ins.guard.isNone && ins.op.isLocal && (hooks pc).isNone &&
      !Assumptions.emuSites.contains pc && Ref.Softmax.plainOp ins.op &&
      okPc bkIvs (pc + 1)
  else
    (ins.guard.isNone || bkStepOk pc (pc + 1) []) &&
    (!ins.op.isLocal ||
      (match ins.op with
        | .bra target _ => bkStepOk pc target (Proof.writesRegs ins.op)
        | .brx .. => false
        | _ => bkStepOk pc (pc + 1) (Proof.writesRegs ins.op)) &&
      match hooks pc with
      | none => true
      | some h => bkStepOk pc h.stop h.writes)

/-- **The check of the softmax code**, interval by interval. -/
@[expose] def BkOk : Bool :=
  bkIvs.all fun x => (((kernel.code.drop x.1).take x.2).zipIdx x.1).all fun p =>
    bkIns p.2 p.1

theorem bkOk : BkOk = true := by decide +kernel

private theorem bk_at {pc : Nat} {ins : Instr} (hi : inIvs bkIvs pc = true)
    (hcode : kernel.code[pc]? = some ins) : bkIns pc ins = true := by
  simp only [inIvs, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨⟨a, n⟩, hm, h1, h2⟩ := hi
  have hall := List.all_eq_true.mp bkOk _ hm
  refine List.all_eq_true.mp hall (ins, pc) ?_
  apply List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mpr
  refine ⟨h1, ?_⟩
  simp only at h2
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_of_le h1]
  exact hcode

/-- A step that keeps the words keeps the table. -/
private theorem bk_keep {pc : Nat} {w : List Nat} {s s' : TState}
    (hok : bkStepOk pc s'.pc w = true) (hpc : s.pc = pc) (hT : BkT e s)
    (hreg : ∀ r, r ∉ w → s'.regs r = s.regs r) :
    okPc bkIvs s'.pc = true ∧ BkT e s' := by
  simp only [bkStepOk, Bool.and_eq_true] at hok
  obtain ⟨⟨h1, h2⟩, h3⟩ := hok
  refine ⟨h1, fun a ha => holds_congr (fun r hr => hreg r ?_) (hT a ?_)⟩
  · intro hm
    have := List.all_eq_true.mp h3 r hr
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
    rw [List.contains_iff_mem.mpr hm] at this
    cases this
  · rw [hpc]; exact List.contains_iff_mem.mp (List.all_eq_true.mp h2 a ha)

/-! ## The writers -/

/-- The outcome of a writer at `p` on the states of its atoms. -/
@[expose] def WrOk (e : Entry) (L : Launch) (g p : Nat) : Prop :=
  ∀ s : TState, s.pc = p → s.sub = 0 → s.acc = [] → s.fault = none →
    (∀ a ∈ bkAt p, a.holds e s.regs) →
    ∃ u, execPath [] L g (spath [p]) s = some u ∧ u.pc = p + 1 ∧ u.sub = 0 ∧ u.acc = [] ∧
      u.fault = none ∧ ∀ a ∈ bkAt (p + 1), a.holds e u.regs

open Ref.Softmax in
theorem wr943 (ok : e.Ok) : WrOk e L g 943 := by
  intro s hpc hs ha hf hT
  simp only [show bkAt 943 = [.k0] from rfl, show bkAt (943 + 1) = [.k0, .s] from rfl,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, BA.holds] at hT ⊢
  obtain ⟨h478, h532, h1912⟩ := hT
  have hk := ok.keyRange
  simp only [reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h532, hpc]
  · refine ⟨rfl, hs, ha, rfl, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    all_goals pcc_read_eval [h478, h532, h1912]
    simp only [Option.some.injEq, Value.bits.injEq, u32, b32, true_and]
    split_ifs with h7
    · simp [truncBits] at h7
    · apply BitVec.eq_of_toNat_eq
      simp [truncBits, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

open Ref.Softmax in
theorem wr947 (ok : e.Ok) : WrOk e L g 947 := by
  intro s hpc hs ha hf hT
  simp only [show bkAt 947 = [.k0, .s] from rfl, show bkAt (947 + 1) = [.s, .kn] from rfl,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, BA.holds] at hT ⊢
  obtain ⟨⟨h478, h532, h1912⟩, -, h501⟩ := hT
  have hk := ok.keyRange
  simp only [reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h478, hpc]
  · refine ⟨rfl, hs, ha, rfl, ⟨?_, ?_⟩, e.split, ?_, ?_⟩
    all_goals pcc_read_eval [h478, h532, h1912, h501]
    nf_close []

open Ref.Softmax in
theorem wr1046 : WrOk e L g 1046 := by
  intro s hpc hs ha hf hT
  simp only [show bkAt 1046 = [.s, .kn, .kn1] from rfl,
    show bkAt (1046 + 1) = [.s, .kn1, .eq] from rfl,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, BA.holds] at hT ⊢
  obtain ⟨⟨h532, h501⟩, -, x, h502, h503⟩ := hT
  simp only [reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h502, hpc]
  · refine ⟨rfl, hs, ha, rfl, ⟨?_, ?_⟩, ⟨x, ?_, ?_⟩, ?_⟩
    all_goals pcc_read_eval [h532, h501, h502, h503]

open Ref.Softmax in
theorem wr1047 : WrOk e L g 1047 := by
  intro s hpc hs ha hf hT
  simp only [show bkAt 1047 = [.s, .kn1, .eq] from rfl,
    show bkAt (1047 + 1) = [.s, .kn, .kn1] from rfl,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, BA.holds] at hT ⊢
  obtain ⟨⟨h532, h501⟩, ⟨x, h502, h503⟩, heq⟩ := hT
  rw [h502] at heq
  simp only [reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h503, hpc]
  · refine ⟨rfl, hs, ha, rfl, ⟨?_, ?_⟩, ⟨x, ?_, ?_⟩, ⟨x, ?_, ?_⟩⟩
    all_goals pcc_read_eval [h532, h501, h502, h503, heq]

open Ref.Softmax in
theorem wr1051 (ok : e.Ok) : WrOk e L g 1051 := by
  intro s hpc hs ha hf hT
  simp only [show bkAt 1051 = [.s, .kn] from rfl, show bkAt (1051 + 1) = [.s, .n1] from rfl,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, BA.holds] at hT ⊢
  obtain ⟨⟨h532, h501⟩, x, h1913, h1912⟩ := hT
  have hk := ok.keyRange
  simp only [reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h532, h1913, hpc]
  · refine ⟨rfl, hs, ha, rfl, ⟨?_, ?_⟩, ⟨x, ?_, ?_, ?_⟩⟩
    all_goals pcc_read_eval [h532, h501, h1913, h1912]
    all_goals nf_close []

open Ref.Softmax in
theorem wr1057 (ok : e.Ok) : WrOk e L g 1057 := by
  intro s hpc hs ha hf hT
  simp only [show bkAt 1057 = [.s, .n1] from rfl,
    show bkAt (1057 + 1) = [.s, .kn, .kn1] from rfl,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, BA.holds] at hT ⊢
  obtain ⟨⟨h532, h501⟩, x, h1913, h1912, h502⟩ := hT
  have hk := ok.keyRange
  simp only [reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h501, h1912, hpc]
  · refine ⟨rfl, hs, ha, rfl, ⟨?_, ?_⟩, ⟨x, ?_, ?_⟩, ⟨e.splits + x, ?_, ?_⟩⟩
    all_goals pcc_read_eval [h532, h501, h1913, h1912, h502]
    all_goals nf_close []

/-! ## Runs -/

theorem wr_tau {p : Nat} (hw : WrOk e L g p) {s s' : TState} (hpc : s.pc = p) (hP : PlainS s)
    (hT : ∀ a ∈ bkAt p, a.holds e s.regs) (hsl : (slook p).isSome = true)
    (hg : (insAt p).guard = none) (hl : (insAt p).op.isLocal = true)
    (hemu : Assumptions.emuSites.contains p = false)
    (hop : Ref.Softmax.plainOp (insAt p).op = true)
    (ht : Tau kernel Assumptions.all L g s s') :
    s'.pc = p + 1 ∧ PlainS s' ∧ ∀ a ∈ bkAt (p + 1), a.holds e s'.regs := by
  obtain ⟨hs, ha, hf⟩ := hP
  obtain ⟨u, hx, h1, h2, h3, h4, h5⟩ := hw s hpc hs ha hf hT
  have hcode : kernel.code[s.pc]? = some (insAt p) := by
    rw [hpc]; exact Ref.Softmax.code_at hsl
  have hx' : execInstr [] L g (insAt p) s = some u := by
    change execPath [] L g [(p, insAt p)] s = some u at hx
    simpa [execPath, hpc] using hx
  have hex : execLocalA Assumptions.all L g s (insAt p).op = .ok u := by
    rw [Ref.Softmax.execLocalA_plain (hpc ▸ hemu) hop, ← execLocalA_nil]
    revert hg hl hx'
    generalize insAt p = ins
    obtain ⟨gd, op⟩ := ins
    intro hg hl hx'
    simp only at hg hl hx' ⊢
    subst hg
    cases h : execLocalA [] L g s op with
    | error f => simp [execInstr, hf, guardHolds, hl, h, pure, Except.pure] at hx'
    | ok v => simp [execInstr, hf, guardHolds, hl, h, pure, Except.pure] at hx'; rw [hx']
  have hu : s' = u := by
    unfold Tau out at ht
    simp [hf, hcode, hg, guardHolds, hl, hex, pure, Except.pure] at ht
    exact ht.symm
  subst hu
  exact ⟨h1, ⟨h2, h3, h4⟩, h5⟩

theorem wrOk_all (ok : e.Ok) {p : Nat} (h : bkW.contains p = true) :
    WrOk e L g p ∧ (slook p).isSome = true := by
  simp only [bkW, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false,
    decide_eq_true_eq] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨wr943 ok, by decide +kernel⟩
  · exact ⟨wr947 ok, by decide +kernel⟩
  · exact ⟨wr1046, by decide +kernel⟩
  · exact ⟨wr1047, by decide +kernel⟩
  · exact ⟨wr1051 ok, by decide +kernel⟩
  · exact ⟨wr1057 ok, by decide +kernel⟩

/-- **One local step of the softmax code keeps the table.** -/
theorem bk_tau (ok : e.Ok) {s s' : TState} (hp : okPc bkIvs s.pc = true) (hP : PlainS s)
    (hT : BkT e s) (ht : Tau kernel Assumptions.all L g s s') :
    okPc bkIvs s'.pc = true ∧ PlainS s' ∧ BkT e s' := by
  obtain ⟨hs, ha, hf⟩ := hP
  have ht0 := ht
  unfold Tau out at ht
  cases hcode : kernel.code[s.pc]? with
  | none => simp [hf, hcode] at ht
  | some ins =>
  have hin : inIvs bkIvs s.pc = true := by
    simp only [okPc, Bool.or_eq_true] at hp
    rcases hp with hp | hp
    · exact hp
    · exfalso
      simp only [evAt, hcode, Bool.and_eq_true, Option.isNone_iff_eq_none,
        Bool.not_eq_eq_eq_not, Bool.not_true] at hp
      simp [hf, hcode, hp.1, guardHolds, pure, Except.pure, hp.2] at ht
  have hk := bk_at hin hcode
  by_cases hw : bkW.contains s.pc = true
  · simp only [bkIns, hw, ↓reduceIte, Bool.and_eq_true, Option.isNone_iff_eq_none,
      Bool.not_eq_eq_eq_not, Bool.not_true] at hk
    obtain ⟨⟨⟨⟨⟨hg, hl⟩, -⟩, hemu⟩, hop⟩, hnx⟩ := hk
    obtain ⟨hW, hsl⟩ := wrOk_all ok hw
    have hins : insAt s.pc = ins :=
      Option.some.inj ((Ref.Softmax.code_at hsl).symm.trans hcode)
    obtain ⟨h1, h2, h3⟩ := wr_tau hW rfl ⟨hs, ha, hf⟩ hT hsl (hins ▸ hg) (hins ▸ hl) hemu
      (hins ▸ hop) ht0
    refine ⟨h1 ▸ hnx, h2, fun a ha => ?_⟩
    rw [h1] at ha
    exact h3 a ha
  simp only [bkIns, hw, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    Option.isNone_iff_eq_none, Bool.not_eq_eq_eq_not, Bool.not_true] at hk
  obtain ⟨hgd, hloc⟩ := hk
  simp only [hf, hcode] at ht
  cases hg : guardHolds s ins.guard with
  | error f => simp [hg] at ht
  | ok b =>
  cases b with
  | false =>
    simp only [hg, Out.tau.injEq] at ht
    subst ht
    rcases hgd with h | h
    · simp [h, guardHolds, pure, Except.pure] at hg
    · obtain ⟨h1, h2⟩ := bk_keep (s := s) (s' := skip s) (by simpa [skip] using h) rfl
        hT (fun _ _ => rfl)
      exact ⟨h1, ⟨rfl, rfl, hf⟩, h2⟩
  | true =>
  simp only [hg] at ht
  by_cases hl : ins.op.isLocal = true
  · simp only [hl, ↓reduceIte] at ht
    rcases hloc with h | hloc
    · rw [hl] at h; cases h
    cases hex : execLocalA Assumptions.all L g s ins.op with
    | error f => simp [hex] at ht
    | ok u =>
    simp only [hex, Out.tau.injEq] at ht
    subst ht
    obtain ⟨hsucc, hhook⟩ := hloc
    unfold execLocalA at hex
    split at hex
    · rename_i v hv
      obtain ⟨asmp, ham, hr⟩ := List.exists_of_findSome?_eq_some hv
      obtain ⟨h, htab, hpc, hsub, hacc, hfu, hreg⟩ :=
        Ref.Softmax.hooks_ok (L := L) (g := g) s asmp _ hs ha ham (hex ▸ hr)
      simp only [htab] at hhook
      obtain ⟨h1, h2⟩ := bk_keep (s := s) (s' := u) (by rw [hpc]; exact hhook) rfl hT hreg
      exact ⟨h1, ⟨hsub, hacc, hfu.trans hf⟩, h2⟩
    · have fr := Ref.Softmax.localFrameOfRule hex
      have hst : bkStepOk s.pc u.pc (Proof.writesRegs ins.op) = true := by
        rcases fr.pc with h | h
        · rw [h]
          revert hsucc
          cases ins.op <;> simp [Proof.nextPc]
        · revert hsucc h
          cases ins.op <;> simp [Proof.BrxTarget]
      obtain ⟨h1, h2⟩ := bk_keep hst rfl hT fr.regs
      exact ⟨h1, ⟨fr.sub.trans hs, fr.acc.trans ha, fr.fault.trans hf⟩, h2⟩
  · simp [hl] at ht

/-- **Every local run of the softmax code keeps the table.** -/
theorem bk_run (ok : e.Ok) {s s' : TState} (hp : okPc bkIvs s.pc = true) (hP : PlainS s)
    (hT : BkT e s) (ht : Relation.ReflTransGen (Tau kernel Assumptions.all L g) s s') :
    BkT e s' := by
  induction ht using Relation.ReflTransGen.head_induction_on with
  | refl => exact hT
  | head h1 _ ih =>
    obtain ⟨hp', hP', hT'⟩ := bk_tau ok hp hP hT h1
    exact ih hp' hP' hT'

/-! ## The steps of the value machine -/

/-- **The key column's step** of a state: from a state with its facts, every stop of the
successor holds the successor's facts, or the run after the event is dead. -/
@[expose] def BlkStep (e : Entry) (L : Launch) (g : Nat) (R0 : Nat → Option Value) (d : D) :
    Prop :=
  ∀ ⦃t ev u d'⦄ (ins : Instr), (machine e L g R0).AtD d t →
    Control.Inv e (g % L.block) d.c → Ref.Softmax.EntryRegs e L g R0 → BlkAt e d t.regs →
    kernel.code[(machine e L g R0).pc d]? = some ins →
    Fires ((machine e L g R0).pc d) (eventTmpl Assumptions.all L g t ins.op) ev (some u) →
    succ e L g d ev = some (some d') →
    (∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
      Stops kernel Assumptions.all L g t' → BlkAt e d' t'.regs) ∨
    Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u

/-- The checks of a site: its event writes no word and its successor lands well with the
site's atoms. -/
@[expose] def blkOk (pc : Nat) : Bool :=
  (slook pc).isSome && evB (insAt pc).op && okPc bkIvs (pc + 1) &&
    (bkAt (pc + 1)).all (bkAt pc).contains &&
    bkRegs.all (fun r => !(writesOf (insAt pc).op).contains r)

/-- The pcs of the sites but the epilogue. -/
@[expose] def blkPcs : List Nat :=
  [574, 575, 1257, 1261, 1265, 1298, 1838, 2234, 2239, 2241, 2242, 2244, 2246, 2248, 2250, 2251,
    2252, 2253, 2255, 2260, 2261, 2326, 2328, 2329, 999, 1009, 1010, 1012, 1013] ++
    (List.range 64).map (680 + 2 * ·) ++ (List.range 64).map (1124 + 2 * ·)

private theorem blk_oks : blkPcs.all blkOk = true := by decide +kernel

private theorem site_mem {s : Site} (h : s ≠ .epilogue) : Ref.Softmax.Site.pc s ∈ blkPcs := by
  cases s with
  | pre j =>
    simp only [blkPcs, Ref.Softmax.Site.pc, List.mem_append, List.mem_map, List.mem_range]
    exact .inl (.inr ⟨j.val, j.isLt, rfl⟩)
  | nxt j =>
    simp only [blkPcs, Ref.Softmax.Site.pc, List.mem_append, List.mem_map, List.mem_range]
    exact .inr ⟨j.val, j.isLt, rfl⟩
  | epilogue => exact absurd rfl h
  | _ => simp [blkPcs, Ref.Softmax.Site.pc]

/-- **The key column's step of every state.** -/
theorem blkStep (d : D) : BlkStep e L g R0 d := by
  intro t ev u d' ins hat hi hE hB hc hf hn
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  have hne : d.c.site ≠ .epilogue := by
    intro h
    simp [Control.next, h] at hnc
  have hok := List.all_eq_true.mp blk_oks _ (site_mem hne)
  simp only [blkOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hok
  have hcode := Ref.Softmax.code_at h1
  have hc0 := hc
  have hf0 := hf
  change kernel.code[Ref.Softmax.Site.pc d.c.site]? = some ins at hc
  rw [hcode] at hc
  obtain rfl := (Option.some.inj hc).symm
  obtain ⟨⟨hpc, hs0, ha0, hft, -⟩, -⟩ := id hat
  have hev' : EvPost t (writesOf (insAt (Ref.Softmax.Site.pc d.c.site)).op) u :=
    callbackFrame_fires (ev_of h2 ⟨hs0, ha0, hft⟩) hf
  rcases hev' with ⟨f, hfu⟩ | ⟨hupc, hus, hua, hfu, hreg⟩
  · exact .inr ⟨u, f, .refl, by simp [out, hfu]⟩
  by_cases hdead : Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u
  · exact .inr hdead
  refine .inl fun t' hr hst => ?_
  have hgood : ∀ f, out kernel Assumptions.all L g t' ≠ .ev (.ub f) :=
    fun f h => hdead ⟨t', f, hr, h⟩
  have hstop := control_stop_pc hE hat.1 hi hc0 hf0 hnc hr hst hgood
  have hu : BkT e u := by
    intro a ha
    rw [hupc, hpc] at ha
    refine holds_congr (fun r hr' => hreg r ?_) (hB a ?_)
    · have := List.all_eq_true.mp h5 r hr'
      simpa using this
    · exact List.contains_iff_mem.mp (List.all_eq_true.mp h4 a ha)
  have hT := bk_run hi.entry (by rw [hupc, hpc]; exact h3) ⟨hus, hua, hfu⟩ hu hr
  intro a ha
  have := hT a
  rw [hstop] at this
  exact this ha

/-- **The round's key column** at the wait of the score load, from the round's key block. -/
theorem blk_waitLd {d : D} {R : Nat → Option Value} (hs : d.c.site = .waitLd)
    (hB : BlkAt e d R) (h1913 : R 1913 = some (u32 (block e d.c.i))) :
    R 1912 = some (u32 (block e d.c.i * 128)) := by
  have hkn := hB .kn (by rw [hs]; decide)
  obtain ⟨x, hx, h1912⟩ := hkn
  rw [h1912]
  rw [hx] at h1913
  simp only [Option.some.injEq, u32, b32, Value.bits.injEq, true_and] at h1913 ⊢
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat h1913
  simp only [BitVec.toNat_ofNat] at this ⊢
  omega

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

end
end

/-! ## Ref.SoftmaxValsV5Adr -/

section

public section

/-! # The address words over the softmax value machine (`Ref/SoftmaxValsV5Adr.lean`)

The table `adAt` of the address atoms (`Ref/SoftmaxValsAdr.lean`) holds at every pc of the
softmax code (`ad_run`, `Ref/SoftmaxValsV5AdrRun.lean`): every instruction keeps the atoms of
its successor whose registers it does not write (`AdOk`), and the writers `adW` establish the
fresh ones (`adNew`, `AdWr`); the writers of the address words are proved here, those of the bias
addresses in `Ref/SoftmaxValsV5AdrBias.lean`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.EventFrame
open PTX.Kernels.InklingRelDecode.Proof.Softmax PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax (EvPost writesOf insAt hooks u32 slook
  spath reduceSPath)

noncomputable section

variable {e : Entry} {L : Launch} {g : Nat} {R0 : Nat → Option Value}

/-! ## The table -/

theorem aa_congr {a : AA} {R R' : Nat → Option Value} (hk : ∀ r ∈ a.regs, R' r = R r)
    (h : a.holds e L g R) : a.holds e L g R' := by
  cases a <;>
    simp only [AA.regs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hk <;>
    simp only [AA.holds, hk] at h ⊢ <;> exact h

/-- **The table holds at a state.** -/
@[expose] def AdT (e : Entry) (L : Launch) (g : Nat) (t : TState) : Prop :=
  ∀ a ∈ adAt t.pc, a.holds e L g t.regs

/-- The writers of the address words. -/
@[expose] def adW0 : List Nat := [577, 587, 808, 809, 810, 811, 946, 1048, 1053, 1251, 1252, 1253,
  1254, 1011]

/-- The writers of the row words, the row pointer and the columns. -/
@[expose] def biasW : List Nat :=
  [576, 578, 579, 580, 581, 582, 583, 588, 593, 594, 595, 596, 597, 598, 602, 603, 604, 605, 606,
    607, 608, 610, 943, 1047, 1057]

/-- The writers of the atoms: with the bias loads' addresses. -/
@[expose] def adW : List Nat :=
  adW0 ++ biasW ++ (List.range 64).map (615 + ·) ++ (List.range 64).map (1058 + ·)

/-- A step from `pc` to `a` writing `w` keeps the atoms of `a`: they are `pc`'s and `w` writes
none of their registers. -/
@[expose] def adStepOk (pc a : Nat) (w : List Nat) : Bool :=
  okPc bkIvs a && (adAt a).all fun x => (adAt pc).contains x && x.regs.all (fun r => !w.contains r)

/-- The atoms a writer establishes: those of its successor it does not keep. -/
@[expose] def adNew (p : Nat) : List AA :=
  (adAt (p + 1)).filter fun x =>
    !((adAt p).contains x && x.regs.all (fun r => !(Proof.writesRegs (insAt p).op).contains r))

/-- The check of an instruction of the softmax code. -/
@[expose] def adIns (pc : Nat) (ins : Instr) : Bool :=
  if adW.contains pc then
    ins.guard.isNone && ins.op.isLocal && (hooks pc).isNone &&
      !Assumptions.emuSites.contains pc && Ref.Softmax.plainOp ins.op &&
      okPc bkIvs (pc + 1)
  else
    (ins.guard.isNone || adStepOk pc (pc + 1) []) &&
    (!ins.op.isLocal ||
      (match ins.op with
        | .bra target _ => adStepOk pc target (Proof.writesRegs ins.op)
        | .brx .. => false
        | _ => adStepOk pc (pc + 1) (Proof.writesRegs ins.op)) &&
      match hooks pc with
      | none => true
      | some h => adStepOk pc h.stop h.writes)

/-- **The check of the softmax code**, interval by interval. -/
@[expose] def AdOk : Bool :=
  bkIvs.all fun x => (((kernel.code.drop x.1).take x.2).zipIdx x.1).all fun p =>
    adIns p.2 p.1

theorem adOk : AdOk = true := by decide +kernel

theorem ad_at {pc : Nat} {ins : Instr} (hi : inIvs bkIvs pc = true)
    (hcode : kernel.code[pc]? = some ins) : adIns pc ins = true := by
  simp only [inIvs, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨⟨a, n⟩, hm, h1, h2⟩ := hi
  have hall := List.all_eq_true.mp adOk _ hm
  refine List.all_eq_true.mp hall (ins, pc) ?_
  apply List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mpr
  refine ⟨h1, ?_⟩
  simp only at h2
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_of_le h1]
  exact hcode

/-- A step that keeps the atoms keeps the table. -/
theorem ad_keep {pc : Nat} {w : List Nat} {s s' : TState}
    (hok : adStepOk pc s'.pc w = true) (hpc : s.pc = pc) (hT : AdT e L g s)
    (hreg : ∀ r, r ∉ w → s'.regs r = s.regs r) :
    okPc bkIvs s'.pc = true ∧ AdT e L g s' := by
  simp only [adStepOk, Bool.and_eq_true] at hok
  obtain ⟨h1, h2⟩ := hok
  refine ⟨h1, fun a ha => ?_⟩
  have hx := List.all_eq_true.mp h2 a ha
  simp only [Bool.and_eq_true] at hx
  obtain ⟨hm, hr⟩ := hx
  refine aa_congr (fun r hr' => hreg r ?_) (hT a ?_)
  · intro hw
    have := List.all_eq_true.mp hr r hr'
    rw [List.contains_iff_mem.mpr hw] at this
    cases this
  · rw [hpc]; exact List.contains_iff_mem.mp hm

/-! ## The writers -/

/-- The outcome of a writer at `p` on the states of its atoms: its fresh atoms hold. -/
@[expose] def AdWr (e : Entry) (L : Launch) (g p : Nat) : Prop :=
  ∀ s : TState, s.pc = p → s.sub = 0 → s.acc = [] → s.fault = none →
    (∀ a ∈ adAt p, a.holds e L g s.regs) →
    ∃ u, execPath [] L g (spath [p]) s = some u ∧ u.pc = p + 1 ∧ u.sub = 0 ∧ u.acc = [] ∧
      u.fault = none ∧ ∀ a ∈ adNew p, a.holds e L g u.regs

/-- A writer's step keeps the table. -/
theorem adWr_tau {p : Nat} (hw : AdWr e L g p) {s s' : TState} (hpc : s.pc = p)
    (hP : PlainS s) (hT : AdT e L g s) (hsl : (slook p).isSome = true)
    (hg : (insAt p).guard = none) (hl : (insAt p).op.isLocal = true)
    (hhk : (hooks p).isNone = true)
    (hemu : Assumptions.emuSites.contains p = false)
    (hop : Ref.Softmax.plainOp (insAt p).op = true)
    (ht : Tau kernel Assumptions.all L g s s') :
    s'.pc = p + 1 ∧ PlainS s' ∧ AdT e L g s' := by
  obtain ⟨hs, ha, hf⟩ := hP
  obtain ⟨u, hx, h1, h2, h3, h4, h5⟩ := hw s hpc hs ha hf (hpc ▸ hT)
  have hcode : kernel.code[s.pc]? = some (insAt p) := by
    rw [hpc]; exact Ref.Softmax.code_at hsl
  have hx' : execInstr [] L g (insAt p) s = some u := by
    change execPath [] L g [(p, insAt p)] s = some u at hx
    simpa [execPath, hpc] using hx
  have hex : execLocalA Assumptions.all L g s (insAt p).op = .ok u := by
    rw [Ref.Softmax.execLocalA_plain (hpc ▸ hemu) hop, ← execLocalA_nil]
    revert hg hl hx'
    generalize insAt p = ins
    obtain ⟨gd, op⟩ := ins
    intro hg hl hx'
    simp only at hg hl hx' ⊢
    subst hg
    cases h : execLocalA [] L g s op with
    | error f => simp [execInstr, hf, guardHolds, hl, h, pure, Except.pure] at hx'
    | ok v => simp [execInstr, hf, guardHolds, hl, h, pure, Except.pure] at hx'; rw [hx']
  have hu : s' = u := by
    unfold Tau out at ht
    simp [hf, hcode, hg, guardHolds, hl, hex, pure, Except.pure] at ht
    exact ht.symm
  subst hu
  have hfr : ∀ r, r ∉ Proof.writesRegs (insAt p).op → s'.regs r = s.regs r := by
    have hex2 := hex
    unfold execLocalA at hex2
    split at hex2
    · rename_i v hv
      obtain ⟨asmp, ham, hr⟩ := List.exists_of_findSome?_eq_some hv
      obtain ⟨h, htab, -⟩ :=
        Ref.Softmax.hooks_ok (L := L) (g := g) s asmp _ hs ha ham (hex2 ▸ hr)
      rw [hpc] at htab
      rw [htab] at hhk
      cases hhk
    · exact (Ref.Softmax.localFrameOfRule hex2).regs
  refine ⟨h1, ⟨h2, h3, h4⟩, fun a ha' => ?_⟩
  rw [h1] at ha'
  by_cases hn : a ∈ adNew p
  · exact h5 a hn
  · have hk : ((adAt p).contains a &&
        a.regs.all (fun r => !(Proof.writesRegs (insAt p).op).contains r)) = true := by
      cases hb : ((adAt p).contains a &&
          a.regs.all (fun r => !(Proof.writesRegs (insAt p).op).contains r))
      · exact absurd (List.mem_filter.mpr ⟨ha', by rw [hb]; rfl⟩) hn
      · rfl
    simp only [Bool.and_eq_true] at hk
    obtain ⟨hc, hall⟩ := hk
    refine aa_congr (fun r hr => hfr r ?_) (hT a ?_)
    · intro hw
      have := List.all_eq_true.mp hall r hr
      rw [List.contains_iff_mem.mpr hw] at this
      cases this
    · rw [hpc]; exact List.contains_iff_mem.mp hc

/-! ### The setup's words -/

set_option hygiene false in
/-- A word of the thread index alone, checked for each of the 256 threads. -/
local macro "tid_check'" : tactic => `(tactic| (
  simp only [Option.some.injEq, Value.bits.injEq, b32, u32, true_and]
  clear * - ht
  revert ht
  generalize g % L.block = m
  revert m
  apply Ref.Softmax.forall_tid
  decide +kernel))

theorem ad577 : AdWr e L g 577 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, -, -⟩ := hT .base (by decide +kernel)
  simp only [show adNew 577 = [.w794] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval []
    tid_check'

theorem ad587 : AdWr e L g 587 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, h666, h792⟩ := hT .base (by decide +kernel)
  have hr := h462
  simp only [show adNew 587 = [.w797] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, h666, h792, hr, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval [h462, h666, h792, hr]
    tid_check'

theorem ad808 : AdWr e L g 808 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, h666, h792⟩ := hT .base (by decide +kernel)
  have hr := hT .w794 (by decide +kernel)
  simp only [AA.holds] at hr
  simp only [show adNew 808 = [.w808] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, h666, h792, hr, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval [h462, h666, h792, hr]
    tid_check'

open Ref.Softmax in
theorem ad809 : AdWr e L g 809 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, h666, h792⟩ := hT .base (by decide +kernel)
  have hr := hT .w808 (by decide +kernel)
  simp only [AA.holds] at hr
  simp only [show adNew 809 = [.a1533] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, h666, h792, hr, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval [h462, h666, h792, hr]
    nf_close []

theorem ad810 : AdWr e L g 810 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, h666, h792⟩ := hT .base (by decide +kernel)
  have hr := hT .w797 (by decide +kernel)
  simp only [AA.holds] at hr
  simp only [show adNew 810 = [.w809] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, h666, h792, hr, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval [h462, h666, h792, hr]
    tid_check'

open Ref.Softmax in
theorem ad811 : AdWr e L g 811 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, h666, h792⟩ := hT .base (by decide +kernel)
  have hr := hT .w809 (by decide +kernel)
  simp only [AA.holds] at hr
  simp only [show adNew 811 = [.a500] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, h666, h792, hr, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval [h462, h666, h792, hr]
    nf_close []

/-! ### The round's words -/

open Ref.Softmax in
theorem ad946 : AdWr e L g 946 := by
  intro s hpc hs ha hf hT
  simp only [show adNew 946 = [.k2446] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [hpc]
  · refine ⟨rfl, hs, ha, rfl, 0, by decide, ?_⟩
    pcc_read_eval []

open Ref.Softmax in
theorem ad1053 : AdWr e L g 1053 := by
  intro s hpc hs ha hf hT
  obtain ⟨x, hx, h2446⟩ := hT .k2446 (by decide +kernel)
  simp only [show adNew 1053 = [.k1993] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h2446, hpc]
  · refine ⟨rfl, hs, ha, rfl, (x + 1) % 2 ^ 64, Nat.mod_lt _ (by decide), ?_⟩
    pcc_read_eval [h2446]
    nf_close []

open Ref.Softmax in
theorem ad1048 : AdWr e L g 1048 := by
  intro s hpc hs ha hf hT
  obtain ⟨x, hx, h1993⟩ := hT .k1993 (by decide +kernel)
  simp only [show adNew 1048 = [.k2446] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h1993, hpc]
  · refine ⟨rfl, hs, ha, rfl, x, hx, ?_⟩
    pcc_read_eval [h1993]

open Ref.Softmax in
theorem ad1251 : AdWr e L g 1251 := by
  intro s hpc hs ha hf hT
  obtain ⟨x, hx, h2446⟩ := hT .k2446 (by decide +kernel)
  simp only [show adNew 1251 = [.c940] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h2446, hpc]
  · refine ⟨rfl, hs, ha, rfl, x, hx, ?_, ?_⟩
    · pcc_read_eval [h2446]
    · pcc_read_eval [h2446]
      nf_close []

open Ref.Softmax in
theorem ad1252 : AdWr e L g 1252 := by
  intro s hpc hs ha hf hT
  obtain ⟨-, -, h666, -⟩ := hT .base (by decide +kernel)
  obtain ⟨x, hx, h2446, hr⟩ := hT .c940 (by decide +kernel)
  simp only [show adNew 1252 = [.c504] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h666, h2446, hr, hpc]
  · refine ⟨rfl, hs, ha, rfl, x, hx, ?_, ?_⟩
    · pcc_read_eval [h2446]
    · pcc_read_eval [h666, h2446, hr]
      simp only [Option.some.injEq, Value.bits.injEq, b32, true_and]
      apply BitVec.eq_of_toNat_eq
      have h1 : (BitVec.ofInt 64 (Int.ofNat 1)).toNat = 1 := rfl
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat, truncBits, h1]
      norm_num [Nat.and_one_is_mod]
      omega

open Ref.Softmax in
theorem ad1253 : AdWr e L g 1253 := by
  intro s hpc hs ha hf hT
  obtain ⟨-, -, h666, -⟩ := hT .base (by decide +kernel)
  obtain ⟨x, hx, h2446, hr⟩ := hT .c504 (by decide +kernel)
  simp only [show adNew 1253 = [.c941] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h666, h2446, hr, hpc]
  · refine ⟨rfl, hs, ha, rfl, x, hx, ?_, ?_⟩
    · pcc_read_eval [h2446]
    · pcc_read_eval [h666, h2446, hr]
      simp only [Option.some.injEq, Value.bits.injEq, b32, true_and]
      apply BitVec.eq_of_toNat_eq
      have h3 : (BitVec.ofInt 64 (Int.ofNat 3)).toNat = 3 := rfl
      simp only [truncBits, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, h3]
      norm_num
      omega

set_option maxRecDepth 100000 in
open Ref.Softmax in
theorem ad1254 : AdWr e L g 1254 := by
  intro s hpc hs ha hf hT
  obtain ⟨-, -, h666, -⟩ := hT .base (by decide +kernel)
  obtain ⟨x, hx, h2446, hr⟩ := hT .c941 (by decide +kernel)
  simp only [show adNew 1254 = [.c505] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h666, h2446, hr, hpc]
  · refine ⟨rfl, hs, ha, rfl, x, hx, ?_, ?_⟩
    · pcc_read_eval [h2446]
    · pcc_read_eval [h666, h2446, hr]
      nf_close []

set_option maxRecDepth 100000 in
open Ref.Softmax in
theorem ad1011 : AdWr e L g 1011 := by
  intro s hpc hs ha hf hT
  obtain ⟨-, -, h666, -⟩ := hT .base (by decide +kernel)
  obtain ⟨x, hx, h2446, hr⟩ := hT .c505 (by decide +kernel)
  simp only [show adNew 1011 = [.c1709] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h666, h2446, hr, hpc]
  · refine ⟨rfl, hs, ha, rfl, x, hx, ?_, ?_⟩
    · pcc_read_eval [h2446]
    · simp only [PTX.V5.Tactics.reduceToRegsOver, u32, b32, Option.some.injEq,
        Value.bits.injEq, true_and]
      apply BitVec.eq_of_toNat_eq
      simp [truncBits, BitVec.toNat_add]

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

end
end

/-! ## Ref.SoftmaxValsV5AdrBias -/

section

public section

/-! # The bias addresses' writers (`Ref/SoftmaxValsV5AdrBias.lean`)

The writers of the bias addresses' atoms of the address table (`biasW`): the row words of the
thread index (pcs 576 to 597), the row pointer `%r1957` (pcs 598 to 610), the 32-bit shape of the
columns `%r1912`, `%r501`, `%r503` (pcs 943, 1047, 1057) and the addresses of the bias loads
(pcs 615 to 678 and 1058 to 1121). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open PTX.Kernels.InklingRelDecode.Proof.Softmax PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax (insAt u32 slook spath reduceSPath sx)

noncomputable section

variable {e : Entry} {L : Launch} {g : Nat}

set_option hygiene false in
/-- A word of the thread index alone, checked for each of the 256 threads. -/
local macro "tid_check'" : tactic => `(tactic| (
  simp only [Option.some.injEq, Value.bits.injEq, b32, u32, true_and]
  clear * - ht
  revert ht
  generalize g % L.block = m
  revert m
  apply Ref.Softmax.forall_tid
  decide +kernel))

theorem mod64_32 (n : Nat) : n % 18446744073709551616 % 4294967296 = n % 4294967296 :=
  Nat.mod_mod_of_dvd n (by decide)

theorem mod32_64 (n : Nat) : n % 4294967296 % 18446744073709551616 = n % 4294967296 :=
  Nat.mod_eq_of_lt (by omega)

set_option hygiene false in
/-- Closes an equation of 32- or 64-bit words by their numbers. -/
local macro "wclose" : tactic => `(tactic| (
  simp only [Option.some.injEq, Value.bits.injEq, true_and, u32, b32, b64]
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_sub,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofInt, Int.ofNat_eq_natCast,
    Nat.cast_ofNat, Int.reduceMod, Int.reduceToNat, Nat.reducePow, Nat.reduceMod,
    Nat.reduceLeDiff, ↓reduceIte, Nat.reduceMul, Nat.mod_mod, mod64_32, mod32_64, Nat.cast_one,
    Nat.cast_zero, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.add_mod_mod, Nat.mod_add_mod]
  try omega))

/-- The register reads of a straight-line run, without closing the goal by evaluation. -/
local macro "rd_eval" : tactic => `(tactic| (
  simp only [PTX.V5.Tactics.reduceToRegs, PTX.V5.Tactics.reduceToRegsOver,
    PTX.V5.Tactics.reduceToRegsSym, PTX.V5.Tactics.reduceToRegsOverSym,
    PTX.V5.Cert.ite_bits, PTX.V5.Cert.ite_pred, Bool.bne_false, Bool.bne_true,
    PTX.V5.Tactics.reduceInsReg, PTX.V5.Cert.toRegsOver_insReg_apply,
    PTX.V5.Cert.toRegs_insReg_apply,
    PTX.next, PTX.skip, PTX.setReg, PTX.V5.Cert.update_toRegs, PTX.V5.Cert.update_toRegsOver,
    Nat.reduceBEq, Bool.false_eq_true, Bool.not_true, Bool.not_false,
    beq_self_eq_true, ↓reduceIte]))

theorem trunc64 (x : BitVec 64) : truncBits 64 x = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)) |>.trans (Nat.mod_eq_of_lt x.isLt)

theorem ofInt_nat (k : Nat) : BitVec.ofInt 64 (Int.ofNat k) = BitVec.ofNat 64 k := by
  rw [Int.ofNat_eq_natCast, BitVec.ofInt_natCast]

private theorem sx_eq (n : Nat) : Ref.Prologue.sx n = sx n := rfl

theorem sx_mod32 (n : Nat) : sx (n % 2 ^ 32) = sx n := by
  unfold sx; simp

theorem ofInt_two : BitVec.ofInt 64 (Int.ofNat 2) = BitVec.ofNat 64 2 := by decide

/-- `mad.wide.u32 d, a, 2, c`. -/
theorem madw2u (a c : Nat) :
    intBits 64 (intOf IType.u 32 (truncBits 32 (BitVec.ofNat 64 a)) *
      intOf IType.u 32 (truncBits 32 (BitVec.ofInt 64 (Int.ofNat 2))) +
      intOf IType.u 64 (truncBits 64 (BitVec.ofNat 64 c))) =
      BitVec.ofNat 64 (a % 2 ^ 32 * 2 + c) := by
  rw [ofInt_two]
  apply BitVec.eq_of_toNat_eq
  simp only [intBits, intOf, truncBits, BitVec.toNat_ofInt, BitVec.toNat_ofNat, reduceCtorEq,
    ↓reduceIte]
  norm_num
  omega

/-- `mad.wide.s32 d, a, 2, c`. -/
theorem madw2 (a c : Nat) :
    intBits 64 (intOf IType.s 32 (truncBits 32 (BitVec.ofNat 64 a)) *
      intOf IType.s 32 (truncBits 32 (BitVec.ofInt 64 (Int.ofNat 2))) +
      intOf IType.s 64 (truncBits 64 (BitVec.ofNat 64 c))) =
      BitVec.ofNat 64 (sx a * 2 + c) := by
  rw [ofInt_two, Ref.Prologue.madwide_s32, sx_eq, sx_eq,
    show sx 2 = 2 by decide]
  apply BitVec.eq_of_toNat_eq
  simp

/-! ## The row words -/

theorem ad576 : AdWr e L g 576 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, -, -⟩ := hT .base (by decide +kernel)
  simp only [show adNew 576 = [.tw 793] by decide +kernel, List.mem_singleton,
    forall_eq, AA.holds, twV, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval []
    tid_check'

theorem ad578 : AdWr e L g 578 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, -, -⟩ := hT .base (by decide +kernel)
  have h794 : s.regs 794 = _ := hT .w794 (by decide +kernel)
  simp only [show adNew 578 = [.tw 795] by decide +kernel, List.mem_singleton,
    forall_eq, AA.holds, twV, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, h794, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval []
    tid_check'

theorem ad579 : AdWr e L g 579 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, -, -⟩ := hT .base (by decide +kernel)
  have h793 : s.regs 793 = _ := hT (.tw 793) (by decide +kernel)
  have h795 : s.regs 795 = _ := hT (.tw 795) (by decide +kernel)
  simp only [twV] at h793 h795
  simp only [show adNew 579 = [.tw 796] by decide +kernel, List.mem_singleton,
    forall_eq, AA.holds, twV, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, h793, h795, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval []
    tid_check'

theorem ad580 : AdWr e L g 580 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, -, -⟩ := hT .base (by decide +kernel)
  have h796 : s.regs 796 = _ := hT (.tw 796) (by decide +kernel)
  simp only [twV] at h796
  simp only [show adNew 580 = [.tw 327] by decide +kernel, List.mem_singleton,
    forall_eq, AA.holds, twV, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, h796, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval []
    tid_check'

theorem ad581 : AdWr e L g 581 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, -, -⟩ := hT .base (by decide +kernel)
  have h327 : s.regs 327 = _ := hT (.tw 327) (by decide +kernel)
  simp only [twV] at h327
  simp only [show adNew 581 = [.tw 328] by decide +kernel, List.mem_singleton,
    forall_eq, AA.holds, twV, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, h327, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval []
    tid_check'

theorem ad582 : AdWr e L g 582 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, -, -⟩ := hT .base (by decide +kernel)
  have h328 : s.regs 328 = _ := hT (.tw 328) (by decide +kernel)
  simp only [twV] at h328
  simp only [show adNew 582 = [.tw 329] by decide +kernel, List.mem_singleton,
    forall_eq, AA.holds, twV, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, h328, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval []
    tid_check'

theorem ad583 : AdWr e L g 583 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, -, -⟩ := hT .base (by decide +kernel)
  have h329 : s.regs 329 = _ := hT (.tw 329) (by decide +kernel)
  simp only [twV] at h329
  simp only [show adNew 583 = [.tw 496] by decide +kernel, List.mem_singleton,
    forall_eq, AA.holds, twV, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, h329, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval []
    tid_check'

theorem ad588 : AdWr e L g 588 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, -, -⟩ := hT .base (by decide +kernel)
  have h797 : s.regs 797 = _ := hT .w797 (by decide +kernel)
  simp only [show adNew 588 = [.tw 798] by decide +kernel, List.mem_singleton,
    forall_eq, AA.holds, twV, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, h797, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval []
    tid_check'

theorem ad593 : AdWr e L g 593 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, -, -⟩ := hT .base (by decide +kernel)
  have h329 : s.regs 329 = _ := hT (.tw 329) (by decide +kernel)
  simp only [twV] at h329
  simp only [show adNew 593 = [.tw 330] by decide +kernel, List.mem_singleton,
    forall_eq, AA.holds, twV, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, h329, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval []
    tid_check'

theorem ad594 : AdWr e L g 594 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, -, -⟩ := hT .base (by decide +kernel)
  have h327 : s.regs 327 = _ := hT (.tw 327) (by decide +kernel)
  have h330 : s.regs 330 = _ := hT (.tw 330) (by decide +kernel)
  simp only [twV] at h327 h330
  simp only [show adNew 594 = [.tw 331] by decide +kernel, List.mem_singleton,
    forall_eq, AA.holds, twV, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, h327, h330, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval []
    tid_check'

theorem ad595 : AdWr e L g 595 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, -, -⟩ := hT .base (by decide +kernel)
  have h331 : s.regs 331 = _ := hT (.tw 331) (by decide +kernel)
  simp only [twV] at h331
  simp only [show adNew 595 = [.tw 801] by decide +kernel, List.mem_singleton,
    forall_eq, AA.holds, twV, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, h331, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval []
    tid_check'

theorem ad596 : AdWr e L g 596 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, -, -⟩ := hT .base (by decide +kernel)
  have h801 : s.regs 801 = _ := hT (.tw 801) (by decide +kernel)
  simp only [twV] at h801
  simp only [show adNew 596 = [.tw 802] by decide +kernel, List.mem_singleton,
    forall_eq, AA.holds, twV, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, h801, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval []
    tid_check'

theorem ad597 : AdWr e L g 597 := by
  intro s hpc hs ha hf hT
  obtain ⟨-, -, -, -, -, h490, -⟩ := hT .inp (by decide +kernel)
  have h802 : s.regs 802 = _ := hT (.tw 802) (by decide +kernel)
  simp only [twV] at h802
  simp only [show adNew 597 = [.h497] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h490, h802, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval []
    wclose


/-! ## The row pointer -/

theorem ad598 : AdWr e L g 598 := by
  intro s hpc hs ha hf hT
  obtain ⟨h610, hfw, -⟩ := hT .inp (by decide +kernel)
  have h496 : s.regs 496 = _ := hT (.tw 496) (by decide +kernel)
  simp only [twV] at h496
  simp only [show adNew 598 = [.c803] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath, fwN]
  revert h610 hfw
  generalize e.firstWord = fw
  intro h610 hfw
  cases fw with
  | bits w y =>
    apply Exists.intro; constructor
    · pcc_unroll_run [h610, h496, hpc]
    · refine ⟨rfl, hs, ha, rfl, ?_⟩
      rd_eval
      wclose
      simp [Control.bitsOf]
  | ptr => simp [Control.bitsOf] at hfw
  | policy => simp [Control.bitsOf, Value.bitPattern] at hfw
  | _ =>
    simp only [Control.bitsOf] at hfw ⊢
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hfw
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hn
    simp only [hn, Option.getD_some]
    apply Exists.intro; constructor
    · pcc_unroll_run [h610, h496, hpc, hk]
    · refine ⟨rfl, hs, ha, rfl, ?_⟩
      rd_eval
      wclose

theorem ad602 : AdWr e L g 602 := by
  intro s hpc hs ha hf hT
  obtain ⟨-, -, h527, -⟩ := hT .inp (by decide +kernel)
  have h803 : s.regs 803 = _ := hT .c803 (by decide +kernel)
  simp only [show adNew 602 = [.c2206] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h527, h803, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    rd_eval
    rw [Ref.Prologue.mulwide_s32, sx_eq, sx_eq, sx_mod32]
    unfold v2206
    generalize sx (fwN e + Control.token (g % L.block)) * sx e.stride = P
    wclose

set_option maxRecDepth 100000 in
theorem ad603 : AdWr e L g 603 := by
  intro s hpc hs ha hf hT
  have h2206 : s.regs 2206 = _ := hT .c2206 (by decide +kernel)
  simp only [show adNew 603 = [.c2207] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h2206, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    rd_eval
    generalize v2206 e (g % L.block) = P
    wclose

theorem ad604 : AdWr e L g 604 := by
  intro s hpc hs ha hf hT
  obtain ⟨-, -, -, h2019, -⟩ := hT .inp (by decide +kernel)
  have h2207 : s.regs 2207 = _ := hT .c2207 (by decide +kernel)
  simp only [show adNew 604 = [.c2208] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h2019, h2207, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    rd_eval
    rw [show v2208 e (g % L.block) = e.rel + v2206 e (g % L.block) * 2 from rfl]
    simp only [trunc64, b64, ← BitVec.ofNat_add]

theorem ad605 : AdWr e L g 605 := by
  intro s hpc hs ha hf hT
  have h497 : s.regs 497 = _ := hT .h497 (by decide +kernel)
  simp only [show adNew 605 = [.c806] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h497, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    rd_eval
    generalize Control.headInGroup (g % L.block) = H
    wclose

theorem ad606 : AdWr e L g 606 := by
  intro s hpc hs ha hf hT
  have h806 : s.regs 806 = _ := hT .c806 (by decide +kernel)
  have h2208 : s.regs 2208 = _ := hT .c2208 (by decide +kernel)
  simp only [show adNew 606 = [.c2209] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h806, h2208, hpc, PTX.intResult, PTX.DType.intLanes?]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    rd_eval
    rw [madw2u, show v2209 e (g % L.block) = (e.head + Control.headInGroup (g % L.block)) * 1280 %
      2 ^ 32 * 2 + v2208 e (g % L.block) from rfl]
    generalize v2208 e (g % L.block) = P
    generalize Control.headInGroup (g % L.block) = H
    wclose

set_option maxRecDepth 100000 in
theorem ad607 : AdWr e L g 607 := by
  intro s hpc hs ha hf hT
  obtain ⟨-, -, -, -, h485, -⟩ := hT .inp (by decide +kernel)
  simp only [show adNew 607 = [.c807] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h485, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    rd_eval
    wclose

theorem ad608 : AdWr e L g 608 := by
  intro s hpc hs ha hf hT
  have h807 : s.regs 807 = _ := hT .c807 (by decide +kernel)
  have h2209 : s.regs 2209 = _ := hT .c2209 (by decide +kernel)
  simp only [show adNew 608 = [.c2210] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h807, h2209, hpc, PTX.intResult, PTX.DType.intLanes?]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    rd_eval
    rw [madw2, sx_mod32]
    rfl

theorem ad610 : AdWr e L g 610 := by
  intro s hpc hs ha hf hT
  have h798 : s.regs 798 = _ := hT (.tw 798) (by decide +kernel)
  have h2210 : s.regs 2210 = _ := hT .c2210 (by decide +kernel)
  simp only [twV] at h798
  simp only [show adNew 610 = [.c1957] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h798, h2210, hpc, PTX.intResult, PTX.DType.intLanes?]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    rd_eval
    rw [madw2u, show bbN e (g % L.block) = g % L.block / 16 % 2 * 64 * 2 + v2210 e (g % L.block)
      from rfl]
    generalize v2210 e (g % L.block) = P
    wclose

/-! ## The columns -/

theorem ad943 : AdWr e L g 943 := by
  intro s hpc hs ha hf hT
  obtain ⟨-, -, -, -, -, -, h532⟩ := hT .inp (by decide +kernel)
  simp only [show adNew 943 = [.u501] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h532, hpc]
  · refine ⟨rfl, hs, ha, rfl, e.splits * 128, ?_⟩
    pcc_read_eval []
    wclose

theorem ad1047 : AdWr e L g 1047 := by
  intro s hpc hs ha hf hT
  obtain ⟨x, h503⟩ := hT .u503 (by decide +kernel)
  simp only [show adNew 1047 = [.u1912] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h503, hpc]
  · refine ⟨rfl, hs, ha, rfl, x, ?_⟩
    pcc_read_eval []

theorem ad1057 : AdWr e L g 1057 := by
  intro s hpc hs ha hf hT
  obtain ⟨x, h501⟩ := hT .u501 (by decide +kernel)
  obtain ⟨y, h1912⟩ := hT .u1912 (by decide +kernel)
  simp only [show adNew 1057 = [.u503] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h501, h1912, hpc]
  · refine ⟨rfl, hs, ha, rfl, x + y, ?_⟩
    pcc_read_eval []
    wclose

/-! ## The bias addresses -/

theorem ad615 : AdWr e L g 615 := by
  intro s hpc hs ha hf hT
  obtain ⟨x, h1912⟩ := hT .u1912 (by decide +kernel)
  have h1957 : s.regs 1957 = _ := hT .c1957 (by decide +kernel)
  simp only [show adNew 615 = [.pre 0] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h1912, h1957, hpc, PTX.intResult, PTX.DType.intLanes?]
  · refine ⟨rfl, hs, ha, rfl, x, bbN e (g % L.block), ?_, ?_, ?_⟩
    · pcc_read_eval [h1912]
    · pcc_read_eval [h1957]
    · pcc_read_eval []
      rw [madw2, sx_mod32, Nat.mul_zero, Nat.add_zero]
      rfl



set_option hygiene false in
/-- The writer of the address `j` of a family of bias loads (`add.s64` from its first address). -/
local macro "fam_tac" b:term:max p:num j:num : tactic => `(tactic| (
  intro s hpc hs ha hf hT
  obtain ⟨x, b, h1, h1957, h0⟩ := hT ($b 0) (by decide +kernel)
  simp only [show adNew $p = [$b $j] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  simp only [Nat.add_zero, Nat.mul_zero] at h0
  apply Exists.intro; constructor
  · pcc_unroll_run [h0, hpc]
  · refine ⟨rfl, hs, ha, rfl, x, b, ?_, ?_, ?_⟩
    · pcc_read_eval [h1]
    · pcc_read_eval [h1957]
    · rd_eval
      simp only [trunc64, b64, ofInt_nat, ← BitVec.ofNat_add, Nat.reduceMul]))

theorem adP1 : AdWr e L g 616 := by fam_tac AA.pre 616 1
theorem adP2 : AdWr e L g 617 := by fam_tac AA.pre 617 2
theorem adP3 : AdWr e L g 618 := by fam_tac AA.pre 618 3
theorem adP4 : AdWr e L g 619 := by fam_tac AA.pre 619 4
theorem adP5 : AdWr e L g 620 := by fam_tac AA.pre 620 5
theorem adP6 : AdWr e L g 621 := by fam_tac AA.pre 621 6
theorem adP7 : AdWr e L g 622 := by fam_tac AA.pre 622 7
theorem adP8 : AdWr e L g 623 := by fam_tac AA.pre 623 8
theorem adP9 : AdWr e L g 624 := by fam_tac AA.pre 624 9
theorem adP10 : AdWr e L g 625 := by fam_tac AA.pre 625 10
theorem adP11 : AdWr e L g 626 := by fam_tac AA.pre 626 11
theorem adP12 : AdWr e L g 627 := by fam_tac AA.pre 627 12
theorem adP13 : AdWr e L g 628 := by fam_tac AA.pre 628 13
theorem adP14 : AdWr e L g 629 := by fam_tac AA.pre 629 14
theorem adP15 : AdWr e L g 630 := by fam_tac AA.pre 630 15
theorem adP16 : AdWr e L g 631 := by fam_tac AA.pre 631 16
theorem adP17 : AdWr e L g 632 := by fam_tac AA.pre 632 17
theorem adP18 : AdWr e L g 633 := by fam_tac AA.pre 633 18
theorem adP19 : AdWr e L g 634 := by fam_tac AA.pre 634 19
theorem adP20 : AdWr e L g 635 := by fam_tac AA.pre 635 20
theorem adP21 : AdWr e L g 636 := by fam_tac AA.pre 636 21
theorem adP22 : AdWr e L g 637 := by fam_tac AA.pre 637 22
theorem adP23 : AdWr e L g 638 := by fam_tac AA.pre 638 23
theorem adP24 : AdWr e L g 639 := by fam_tac AA.pre 639 24
theorem adP25 : AdWr e L g 640 := by fam_tac AA.pre 640 25
theorem adP26 : AdWr e L g 641 := by fam_tac AA.pre 641 26
theorem adP27 : AdWr e L g 642 := by fam_tac AA.pre 642 27
theorem adP28 : AdWr e L g 643 := by fam_tac AA.pre 643 28
theorem adP29 : AdWr e L g 644 := by fam_tac AA.pre 644 29
theorem adP30 : AdWr e L g 645 := by fam_tac AA.pre 645 30
theorem adP31 : AdWr e L g 646 := by fam_tac AA.pre 646 31
theorem adP32 : AdWr e L g 647 := by fam_tac AA.pre 647 32
theorem adP33 : AdWr e L g 648 := by fam_tac AA.pre 648 33
theorem adP34 : AdWr e L g 649 := by fam_tac AA.pre 649 34
theorem adP35 : AdWr e L g 650 := by fam_tac AA.pre 650 35
theorem adP36 : AdWr e L g 651 := by fam_tac AA.pre 651 36
theorem adP37 : AdWr e L g 652 := by fam_tac AA.pre 652 37
theorem adP38 : AdWr e L g 653 := by fam_tac AA.pre 653 38
theorem adP39 : AdWr e L g 654 := by fam_tac AA.pre 654 39
theorem adP40 : AdWr e L g 655 := by fam_tac AA.pre 655 40
theorem adP41 : AdWr e L g 656 := by fam_tac AA.pre 656 41
theorem adP42 : AdWr e L g 657 := by fam_tac AA.pre 657 42
theorem adP43 : AdWr e L g 658 := by fam_tac AA.pre 658 43
theorem adP44 : AdWr e L g 659 := by fam_tac AA.pre 659 44
theorem adP45 : AdWr e L g 660 := by fam_tac AA.pre 660 45
theorem adP46 : AdWr e L g 661 := by fam_tac AA.pre 661 46
theorem adP47 : AdWr e L g 662 := by fam_tac AA.pre 662 47
theorem adP48 : AdWr e L g 663 := by fam_tac AA.pre 663 48
theorem adP49 : AdWr e L g 664 := by fam_tac AA.pre 664 49
theorem adP50 : AdWr e L g 665 := by fam_tac AA.pre 665 50
theorem adP51 : AdWr e L g 666 := by fam_tac AA.pre 666 51
theorem adP52 : AdWr e L g 667 := by fam_tac AA.pre 667 52
theorem adP53 : AdWr e L g 668 := by fam_tac AA.pre 668 53
theorem adP54 : AdWr e L g 669 := by fam_tac AA.pre 669 54
theorem adP55 : AdWr e L g 670 := by fam_tac AA.pre 670 55
theorem adP56 : AdWr e L g 671 := by fam_tac AA.pre 671 56
theorem adP57 : AdWr e L g 672 := by fam_tac AA.pre 672 57
theorem adP58 : AdWr e L g 673 := by fam_tac AA.pre 673 58
theorem adP59 : AdWr e L g 674 := by fam_tac AA.pre 674 59
theorem adP60 : AdWr e L g 675 := by fam_tac AA.pre 675 60
theorem adP61 : AdWr e L g 676 := by fam_tac AA.pre 676 61
theorem adP62 : AdWr e L g 677 := by fam_tac AA.pre 677 62
theorem adP63 : AdWr e L g 678 := by fam_tac AA.pre 678 63

theorem adN1 : AdWr e L g 1059 := by fam_tac AA.nxt 1059 1
theorem adN2 : AdWr e L g 1060 := by fam_tac AA.nxt 1060 2
theorem adN3 : AdWr e L g 1061 := by fam_tac AA.nxt 1061 3
theorem adN4 : AdWr e L g 1062 := by fam_tac AA.nxt 1062 4
theorem adN5 : AdWr e L g 1063 := by fam_tac AA.nxt 1063 5
theorem adN6 : AdWr e L g 1064 := by fam_tac AA.nxt 1064 6
theorem adN7 : AdWr e L g 1065 := by fam_tac AA.nxt 1065 7
theorem adN8 : AdWr e L g 1066 := by fam_tac AA.nxt 1066 8
theorem adN9 : AdWr e L g 1067 := by fam_tac AA.nxt 1067 9
theorem adN10 : AdWr e L g 1068 := by fam_tac AA.nxt 1068 10
theorem adN11 : AdWr e L g 1069 := by fam_tac AA.nxt 1069 11
theorem adN12 : AdWr e L g 1070 := by fam_tac AA.nxt 1070 12
theorem adN13 : AdWr e L g 1071 := by fam_tac AA.nxt 1071 13
theorem adN14 : AdWr e L g 1072 := by fam_tac AA.nxt 1072 14
theorem adN15 : AdWr e L g 1073 := by fam_tac AA.nxt 1073 15
theorem adN16 : AdWr e L g 1074 := by fam_tac AA.nxt 1074 16
theorem adN17 : AdWr e L g 1075 := by fam_tac AA.nxt 1075 17
theorem adN18 : AdWr e L g 1076 := by fam_tac AA.nxt 1076 18
theorem adN19 : AdWr e L g 1077 := by fam_tac AA.nxt 1077 19
theorem adN20 : AdWr e L g 1078 := by fam_tac AA.nxt 1078 20
theorem adN21 : AdWr e L g 1079 := by fam_tac AA.nxt 1079 21
theorem adN22 : AdWr e L g 1080 := by fam_tac AA.nxt 1080 22
theorem adN23 : AdWr e L g 1081 := by fam_tac AA.nxt 1081 23
theorem adN24 : AdWr e L g 1082 := by fam_tac AA.nxt 1082 24
theorem adN25 : AdWr e L g 1083 := by fam_tac AA.nxt 1083 25
theorem adN26 : AdWr e L g 1084 := by fam_tac AA.nxt 1084 26
theorem adN27 : AdWr e L g 1085 := by fam_tac AA.nxt 1085 27
theorem adN28 : AdWr e L g 1086 := by fam_tac AA.nxt 1086 28
theorem adN29 : AdWr e L g 1087 := by fam_tac AA.nxt 1087 29
theorem adN30 : AdWr e L g 1088 := by fam_tac AA.nxt 1088 30
theorem adN31 : AdWr e L g 1089 := by fam_tac AA.nxt 1089 31
theorem adN32 : AdWr e L g 1090 := by fam_tac AA.nxt 1090 32
theorem adN33 : AdWr e L g 1091 := by fam_tac AA.nxt 1091 33
theorem adN34 : AdWr e L g 1092 := by fam_tac AA.nxt 1092 34
theorem adN35 : AdWr e L g 1093 := by fam_tac AA.nxt 1093 35
theorem adN36 : AdWr e L g 1094 := by fam_tac AA.nxt 1094 36
theorem adN37 : AdWr e L g 1095 := by fam_tac AA.nxt 1095 37
theorem adN38 : AdWr e L g 1096 := by fam_tac AA.nxt 1096 38
theorem adN39 : AdWr e L g 1097 := by fam_tac AA.nxt 1097 39
theorem adN40 : AdWr e L g 1098 := by fam_tac AA.nxt 1098 40
theorem adN41 : AdWr e L g 1099 := by fam_tac AA.nxt 1099 41
theorem adN42 : AdWr e L g 1100 := by fam_tac AA.nxt 1100 42
theorem adN43 : AdWr e L g 1101 := by fam_tac AA.nxt 1101 43
theorem adN44 : AdWr e L g 1102 := by fam_tac AA.nxt 1102 44
theorem adN45 : AdWr e L g 1103 := by fam_tac AA.nxt 1103 45
theorem adN46 : AdWr e L g 1104 := by fam_tac AA.nxt 1104 46
theorem adN47 : AdWr e L g 1105 := by fam_tac AA.nxt 1105 47
theorem adN48 : AdWr e L g 1106 := by fam_tac AA.nxt 1106 48
theorem adN49 : AdWr e L g 1107 := by fam_tac AA.nxt 1107 49
theorem adN50 : AdWr e L g 1108 := by fam_tac AA.nxt 1108 50
theorem adN51 : AdWr e L g 1109 := by fam_tac AA.nxt 1109 51
theorem adN52 : AdWr e L g 1110 := by fam_tac AA.nxt 1110 52
theorem adN53 : AdWr e L g 1111 := by fam_tac AA.nxt 1111 53
theorem adN54 : AdWr e L g 1112 := by fam_tac AA.nxt 1112 54
theorem adN55 : AdWr e L g 1113 := by fam_tac AA.nxt 1113 55
theorem adN56 : AdWr e L g 1114 := by fam_tac AA.nxt 1114 56
theorem adN57 : AdWr e L g 1115 := by fam_tac AA.nxt 1115 57
theorem adN58 : AdWr e L g 1116 := by fam_tac AA.nxt 1116 58
theorem adN59 : AdWr e L g 1117 := by fam_tac AA.nxt 1117 59
theorem adN60 : AdWr e L g 1118 := by fam_tac AA.nxt 1118 60
theorem adN61 : AdWr e L g 1119 := by fam_tac AA.nxt 1119 61
theorem adN62 : AdWr e L g 1120 := by fam_tac AA.nxt 1120 62
theorem adN63 : AdWr e L g 1121 := by fam_tac AA.nxt 1121 63

/-- The `j`-th address of the first block's bias loads (pc `615 + j`). -/
theorem adPre {j : Nat} (h1 : 1 ≤ j) (h2 : j < 64) : AdWr e L g (615 + j) := by
  interval_cases j
  exacts [adP1, adP2, adP3, adP4, adP5, adP6, adP7, adP8, adP9, adP10, adP11, adP12, adP13, adP14,
    adP15, adP16, adP17, adP18, adP19, adP20, adP21, adP22, adP23, adP24, adP25, adP26, adP27,
    adP28, adP29, adP30, adP31, adP32, adP33, adP34, adP35, adP36, adP37, adP38, adP39, adP40,
    adP41, adP42, adP43, adP44, adP45, adP46, adP47, adP48, adP49, adP50, adP51, adP52, adP53,
    adP54, adP55, adP56, adP57, adP58, adP59, adP60, adP61, adP62, adP63]

/-- The `j`-th address of the next block's bias loads (pc `1058 + j`). -/
theorem adNxt {j : Nat} (h1 : 1 ≤ j) (h2 : j < 64) : AdWr e L g (1058 + j) := by
  interval_cases j
  exacts [adN1, adN2, adN3, adN4, adN5, adN6, adN7, adN8, adN9, adN10, adN11, adN12, adN13, adN14,
    adN15, adN16, adN17, adN18, adN19, adN20, adN21, adN22, adN23, adN24, adN25, adN26, adN27,
    adN28, adN29, adN30, adN31, adN32, adN33, adN34, adN35, adN36, adN37, adN38, adN39, adN40,
    adN41, adN42, adN43, adN44, adN45, adN46, adN47, adN48, adN49, adN50, adN51, adN52, adN53,
    adN54, adN55, adN56, adN57, adN58, adN59, adN60, adN61, adN62, adN63]

theorem ad1058 : AdWr e L g 1058 := by
  intro s hpc hs ha hf hT
  obtain ⟨x, h503⟩ := hT .u503 (by decide +kernel)
  have h1957 : s.regs 1957 = _ := hT .c1957 (by decide +kernel)
  simp only [show adNew 1058 = [.nxt 0] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h503, h1957, hpc, PTX.intResult, PTX.DType.intLanes?]
  · refine ⟨rfl, hs, ha, rfl, x, bbN e (g % L.block), ?_, ?_, ?_⟩
    · pcc_read_eval [h503]
    · pcc_read_eval [h1957]
    · pcc_read_eval []
      rw [madw2, sx_mod32, Nat.mul_zero, Nat.add_zero]
      rfl

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

end
end

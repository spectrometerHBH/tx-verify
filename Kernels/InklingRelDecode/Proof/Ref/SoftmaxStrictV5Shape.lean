-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
public import Kernels.InklingRelDecode.Proof.Ref.EpiFloatExecV5
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5RulesCD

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

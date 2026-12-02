-- SPDX-License-Identifier: Apache-2.0
module

import Lemmas.Hw.Cluster.Unit
public import Kernels.InklingRelDecode.Proof.Ref.PrologueStrictV5Tab

/-! ## Ref.PrologueStrictV5Typed -/

section

public section

/-! # The typed invariant of the prologue's concrete states (pure V5)

`Inv t`: the thread is at a position of the prologue (27 to 573) without a fault, and its registers
have the tags of the table at that position (`tab`). Every local step keeps the invariant
(`tau_inv`, from `ok_all`): a local instruction with typed operands runs and types its result, a
branch and a skipped guard keep the registers. A state of the invariant is never the undefined
behaviour of a local step (`not_localUb`), but at the positions whose success depends on values
(`exactPc`). So local steps from a state of the invariant reach a state of `P` whenever the
prologue's walks reach `P` or local undefined behaviour (`reach_strict`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueStrict
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open Ref.Prologue (exactPc plainAt LocalUb Reach)

noncomputable section

variable {L : Launch} {g : Nat}

/-- **The typed invariant** of the prologue's concrete states. -/
@[expose] def Inv (t : TState) : Prop :=
  27 ≤ t.pc ∧ t.pc ≤ 573 ∧ t.fault = none ∧ EnvTyped (tab t.pc) t

theorem okAt_of {pc : Nat} (h1 : 27 ≤ pc) (h2 : pc ≤ 573) : okAt pc = true :=
  List.all_eq_true.mp ok_all pc (List.mem_range'_1.mpr ⟨h1, by omega⟩)

/-! ## The typed transfers -/

theorem hasDat2_sound {env : List (Nat × VTag)} {t : TState} {o : Opnd}
    (h : hasDat2 env o = true) (ht : EnvTyped env t) :
    ∃ r v, o = .reg r ∧ t.regs r = some v ∧ v.bytes = 2 := by
  cases o with
  | reg r =>
    simp only [hasDat2, Option.any_eq_true] at h
    obtain ⟨tg, hl, hs⟩ := h
    obtain ⟨v, hv, hsat⟩ := ht r tg hl
    exact ⟨r, v, rfl, hv, (VTag.sub_sound hs hsat).1⟩
  | _ => simp [hasDat2] at h

theorem packStep_sound {env env' : List (Nat × VTag)} {ws : List Nat} {op : Op} {t : TState}
    (hs : packStep env op = some (env', ws)) (hf : t.fault = none) (ht : EnvTyped env t) :
    ∃ t1, execLocal L g t op = .ok t1 ∧ t1.pc = t.pc + 1 ∧ t1.fault = none ∧
      EnvTyped env' t1 := by
  cases op with
  | move m =>
    obtain ⟨k, ty, ds, srcs⟩ := m
    simp only [packStep] at hs
    split at hs <;> try cases hs
    rename_i d a b
    split at hs <;> try cases hs
    rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hc
    obtain ⟨⟨⟨⟨hr, hw⟩, ha⟩, hb⟩, hd⟩ := hc
    obtain ⟨ra, va, rfl, hva, hba⟩ := hasDat2_sound ha ht
    obtain ⟨rb, vb, rfl, hvb, hbb⟩ := hasDat2_sound hb ht
    have hex : execLocal L g t (.move ⟨.pack, ty, [some d], [.reg ra, .reg rb]⟩) =
        .ok (PTX.next (setReg t d (joinValue va vb))) := by
      simp only [execLocal, Op.rule] at hr ⊢
      rw [hr]
      simp only [execMove, readValue, readReg, hva, hvb, hw, hba, hbb, bind, Except.bind, pure,
        Except.pure]
      simp
    refine ⟨_, hex, rfl, hf, fun r tg hl => ?_⟩
    have hne : r ≠ d := by rintro rfl; rw [hd] at hl; cases hl
    obtain ⟨v, hv, hsat⟩ := ht r tg hl
    exact ⟨v, by simp [PTX.next, setReg, Function.update, hne, hv], hsat⟩
  | _ => simp [packStep] at hs


theorem stepL_sound {env env' : List (Nat × VTag)} {ws : List Nat} {op : Op} {t : TState}
    (hs : stepL env op = some (env', ws)) (hf : t.fault = none) (ht : EnvTyped env t) :
    ∃ t1, execLocal L g t op = .ok t1 ∧ t1.pc = t.pc + 1 ∧ t1.fault = none ∧
      EnvTyped env' t1 := by
  unfold stepL at hs
  cases h1 : absStepOp env op with
  | some r =>
    rw [h1] at hs
    obtain rfl := Option.some.inj hs
    obtain ⟨t1, a, b, c, d, -⟩ := absStepOp_sound h1 hf ht
    exact ⟨t1, a, b, c, d⟩
  | none =>
    rw [h1] at hs
    cases h2 : absStepOpExt env op with
    | some r =>
      rw [h2] at hs
      obtain rfl := Option.some.inj hs
      obtain ⟨t1, a, b, c, d, -⟩ := absStepOpExt_sound h2 hf ht
      exact ⟨t1, a, b, c, d⟩
    | none =>
      rw [h2] at hs
      exact packStep_sound hs hf ht


/-! ## The positions checked only for their result -/

theorem div_shape {t t1 : TState} {d : Nat} {a b : Opnd}
    (h : execLocal L g t (.int ⟨.div, .int .s 32, false, [some d], [a, b]⟩) = .ok t1) :
    ∃ x, t1 = PTX.next (setReg t d (.bits 32 x)) := by
  have e1 : execLocal L g t (.int ⟨.div, .int .s 32, false, [some d], [a, b]⟩) =
      (do let v ← intResult L g t ⟨.div, .int .s 32, false, [some d], [a, b]⟩
          pure (PTX.next (setReg t d v))) := rfl
  have e2 : intResult L g t ⟨.div, .int .s 32, false, [some d], [a, b]⟩ =
      (do pure (.bits 32 (intBits 32 (← intDiv .s 32 (← readBits L g t 32 a)
        (← readBits L g t 32 b))))) := rfl
  rw [e1, e2] at h
  cases ha : readBits L g t 32 a <;> cases hb : readBits L g t 32 b <;>
    simp only [ha, hb, bind, Except.bind, pure, Except.pure, reduceCtorEq] at h
  rename_i x y
  cases hd : intDiv .s 32 x y <;> simp only [hd, reduceCtorEq, Except.ok.injEq] at h
  exact ⟨_, h.symm⟩

theorem param_shape32 {t t1 : TState} {d : Nat} {p : String}
    (h : execLocal L g t (.mem ⟨.load, some .param, .weak, none, .int .b 32, 1, .same, false,
      false, ⟨none, none, none, none, none⟩, ⟨.param p false, 0⟩, [some d], [], false⟩) = .ok t1) :
    ∃ x, t1 = PTX.next (setReg t d (.bits 32 x)) := by
  have e1 : execLocal L g t (.mem ⟨.load, some .param, .weak, none, .int .b 32, 1, .same, false,
      false, ⟨none, none, none, none, none⟩, ⟨.param p false, 0⟩, [some d], [], false⟩) =
      match L.params p with
        | some x => pure (PTX.next (setReg t d (MemExt.same.extendBits 32 x)))
        | none => throw .badParam := rfl
  rw [e1] at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

theorem param_shape64 {t t1 : TState} {d : Nat} {p : String}
    (h : execLocal L g t (.mem ⟨.load, some .param, .weak, none, .int .b 64, 1, .same, false,
      false, ⟨none, none, none, none, none⟩, ⟨.param p false, 0⟩, [some d], [], false⟩) = .ok t1) :
    ∃ x, t1 = PTX.next (setReg t d (.bits 64 x)) := by
  have e1 : execLocal L g t (.mem ⟨.load, some .param, .weak, none, .int .b 64, 1, .same, false,
      false, ⟨none, none, none, none, none⟩, ⟨.param p false, 0⟩, [some d], [], false⟩) =
      match L.params p with
        | some x => pure (PTX.next (setReg t d (MemExt.same.extendBits 64 x)))
        | none => throw .badParam := rfl
  rw [e1] at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

theorem exactStep_sound {env env' : List (Nat × VTag)} {ws : List Nat} {op : Op}
    {t t1 : TState} (hs : exactStep env op = some (env', ws))
    (hex : execLocal L g t op = .ok t1) (hf : t.fault = none) (ht : EnvTyped env t) :
    t1.pc = t.pc + 1 ∧ t1.fault = none ∧ EnvTyped env' t1 := by
  unfold exactStep at hs
  split at hs
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    obtain ⟨x, rfl⟩ := div_shape hex
    exact ⟨rfl, hf, envTyped_next_setReg ht ⟨x, rfl⟩⟩
  · rename_i w d _
    split at hs
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
      rename_i hw
      simp only [Bool.or_eq_true, beq_iff_eq] at hw
      rcases hw with rfl | rfl
      · obtain ⟨x, rfl⟩ := param_shape32 hex
        exact ⟨rfl, hf, envTyped_next_setReg ht ⟨x, rfl⟩⟩
      · obtain ⟨x, rfl⟩ := param_shape64 hex
        exact ⟨rfl, hf, envTyped_next_setReg ht ⟨x, rfl⟩⟩
    · cases hs
  · cases hs


/-! ## Local steps keep the invariant -/

theorem guard_typed {env : List (Nat × VTag)} {t : TState} {gd : Option (Nat × Bool)}
    (hc : checkGuard env gd = true) (ht : EnvTyped env t) : ∃ b, guardHolds t gd = .ok b := by
  cases gd with
  | none => exact ⟨true, rfl⟩
  | some pn =>
    obtain ⟨p, neg⟩ := pn
    have hp : env.lookup p = some .pred := by simpa [checkGuard] using hc
    obtain ⟨_, hreg, b, rfl⟩ := ht p .pred hp
    exact ⟨b != neg, by simp [guardHolds, readReg, hreg, bind, Except.bind, pure, Except.pure]⟩

theorem skip_typed {env env' : List (Nat × VTag)} {t : TState} (he : envEntails env env' = true)
    (ht : EnvTyped env t) : EnvTyped env' (skip t) :=
  envEntails_sound he (fun r tg hl => by simpa [skip] using ht r tg hl)

/-- The step of a typed state at a local instruction. -/
theorem local_step {t : TState} {ins : Instr} (hi : Inv t) (hc : kernel.code[t.pc]? = some ins)
    (hl : ins.op.isLocal = true) :
    (∃ b, guardHolds t ins.guard = .ok b) ∧
    (guardHolds t ins.guard = .ok false → Inv (skip t)) ∧
    (guardHolds t ins.guard = .ok true → ∀ t1,
      execLocalA Assumptions.all L g t ins.op = .ok t1 → Inv t1) ∧
    (guardHolds t ins.guard = .ok true → partialPc t.pc = false →
      ∃ t1, execLocalA Assumptions.all L g t ins.op = .ok t1) := by
  obtain ⟨h27, h573, hf, hty⟩ := hi
  have hok := okAt_of h27 h573
  unfold okAt at hok
  rw [hc] at hok
  simp only [hl, ↓reduceIte, Bool.and_eq_true] at hok
  obtain ⟨⟨hpl, hgd⟩, hop⟩ := hok
  have hA : ∀ op, ins.op = op → execLocalA Assumptions.all L g t op = execLocal L g t op := by
    intro op hop'
    simp only [plainAt, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hpl
    subst hop'
    exact Ref.Prologue.execLocalA_plain hpl.1 hpl.2
  refine ⟨guard_typed hgd hty, fun hg => ?_, fun hg t1 he => ?_, fun hg hpart => ?_⟩
  · -- a skipped guard: the instruction is a guarded branch
    have hgs : ins.guard.isSome := by
      cases hgi : ins.guard with
      | none => rw [hgi] at hg; simp [guardHolds, pure, Except.pure] at hg
      | some _ => rfl
    split at hop
    · simp only [Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none,
        Nat.ble_eq, Nat.blt_eq] at hop
      obtain ⟨-, hr⟩ := hop
      rcases hr with hn | ⟨hlt, he⟩
      · rw [hn] at hgs; cases hgs
      · exact ⟨by simp [skip]; omega, by simp [skip]; omega, by simpa [skip] using hf,
          by simpa [skip] using skip_typed he hty⟩
    · cases hop
    · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hop
      rw [hop.1.1] at hgs; cases hgs
  · rw [hA _ rfl] at he
    split at hop
    · rename_i tgt uni hbra
      rw [hbra] at he
      simp only [Bool.and_eq_true, Nat.ble_eq] at hop
      obtain ⟨⟨⟨h1, h2⟩, hent⟩, -⟩ := hop
      have he' : t1 = { t with pc := tgt } := by
        have : execLocal L g t (.bra tgt uni) = .ok { t with pc := tgt } := rfl
        rw [this] at he; exact (Except.ok.inj he).symm
      subst he'
      exact ⟨h1, h2, hf, envEntails_sound hent (fun r tg hl => by simpa using hty r tg hl)⟩
    · cases hop
    · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Nat.blt_eq] at hop
      obtain ⟨⟨-, hlt⟩, hm⟩ := hop
      split at hm
      · rename_i env' ws hs
        split at hs
        · obtain ⟨hpc, hf1, ht1⟩ := exactStep_sound hs he hf hty
          exact ⟨by omega, by omega, hf1, hpc ▸ envEntails_sound hm ht1⟩
        · obtain ⟨t2, he2, hpc, hf2, ht2⟩ := stepL_sound (L := L) (g := g) hs hf hty
          rw [he] at he2
          obtain rfl := Except.ok.inj he2
          exact ⟨by omega, by omega, hf2, hpc ▸ envEntails_sound hm ht2⟩
      · cases hm
  · rw [hA _ rfl]
    split at hop
    · rename_i tgt _ hbra
      rw [hbra]
      exact ⟨_, rfl⟩
    · cases hop
    · simp only [Bool.and_eq_true] at hop
      obtain ⟨-, hm⟩ := hop
      split at hm
      · rename_i env' ws hs
        split at hs
        · rename_i hp; rw [hp] at hpart; cases hpart
        · obtain ⟨t2, he2, -⟩ := stepL_sound (L := L) (g := g) hs hf hty
          exact ⟨t2, he2⟩
      · cases hm

/-- **A local step keeps the typed invariant.** -/
theorem tau_inv {t t' : TState} (hi : Inv t) (ht : Tau kernel Assumptions.all L g t t') :
    Inv t' := by
  have hf := hi.2.2.1
  unfold Tau out at ht
  rw [hf] at ht
  cases hc : kernel.code[t.pc]? with
  | none => rw [hc] at ht; cases ht
  | some ins =>
    rw [hc] at ht
    simp only at ht
    by_cases hl : ins.op.isLocal = true
    · obtain ⟨-, hskip, hrun, -⟩ := local_step (L := L) (g := g) hi hc hl
      cases hg : guardHolds t ins.guard with
      | error f => rw [hg] at ht; cases ht
      | ok b =>
        rw [hg] at ht
        cases b with
        | false => cases ht; exact hskip hg
        | true =>
          simp only [hl, ↓reduceIte] at ht
          cases he : execLocalA Assumptions.all L g t ins.op with
          | error f => rw [he] at ht; cases ht
          | ok t1 =>
            rw [he] at ht
            injection ht with ht
            subst ht
            exact hrun hg _ he
    · cases hg : guardHolds t ins.guard with
      | error f => rw [hg] at ht; cases ht
      | ok b =>
        rw [hg] at ht
        cases b with
        | true => simp only [hl, ↓reduceIte, Bool.false_eq_true] at ht; cases ht
        | false =>
          cases ht
          obtain ⟨h27, h573, -, hty⟩ := hi
          have hok := okAt_of h27 h573
          unfold okAt at hok
          rw [hc] at hok
          simp only [hl, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
            Option.isNone_iff_eq_none, Bool.and_eq_true, Nat.blt_eq] at hok
          rcases hok with hn | ⟨hlt, he⟩
          · rw [hn] at hg; simp [guardHolds, pure, Except.pure] at hg
          · exact ⟨by simp [skip]; omega, by simp [skip]; omega, by simpa [skip] using hf,
              by simpa [skip] using skip_typed he hty⟩

/-- **Local steps keep the typed invariant.** -/
theorem tauStar_inv {t t' : TState} (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g)
    t t') (hi : Inv t) : Inv t' := by
  induction h with
  | refl => exact hi
  | tail _ ht ih => exact tau_inv ih ht

/-- **A typed state is the undefined behaviour of a local step only at a signed division.** -/
theorem localUb_div {t : TState} (hi : Inv t) (hu : LocalUb L g t) : t.pc = 59 ∨ t.pc = 182 := by
  obtain ⟨⟨f, hout⟩, hloc⟩ := hu
  have hf := hi.2.2.1
  rcases hloc with hfl | ⟨ins, hc, hl, hex⟩
  · exact absurd hf hfl
  · by_contra hne
    have hpart : partialPc t.pc = false := by
      simp only [partialPc, hex, Bool.or_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      omega
    obtain ⟨⟨b, hg⟩, -, -, hok⟩ := local_step (L := L) (g := g) hi hc hl
    unfold out at hout
    rw [hf, hc] at hout
    simp only [hg] at hout
    cases b with
    | false => cases hout
    | true =>
      obtain ⟨t1, he⟩ := hok hg hpart
      simp only [hl, ↓reduceIte, he] at hout
      cases hout

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueStrict

end
end

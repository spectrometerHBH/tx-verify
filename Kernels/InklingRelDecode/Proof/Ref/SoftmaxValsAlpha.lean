-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
import Mathlib.Tactic.IntervalCases
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5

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

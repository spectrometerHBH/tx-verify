-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Lib.CodeLookup

public import Kernels.TmlFa4Fwd.Proof.Ref.Softmax
public import Kernels.TmlFa4Fwd.Assumptions.Transparency
import Kernels.TmlFa4Fwd.Proof.Cert.Shard0
public import Kernels.TmlFa4Fwd.Data.Shard0Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard3
public import Kernels.TmlFa4Fwd.Data.Shard3Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard4
public import Kernels.TmlFa4Fwd.Data.Shard4Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard5
public import Kernels.TmlFa4Fwd.Data.Shard5Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
public import Kernels.TmlFa4Fwd.Data.Shard6Code
import Kernels.TmlFa4Fwd.Proof.Cert.Regs
public import Lemmas.Hw.Register.RegisterFrame
public import Lemmas.V5.Cert.ShardLookup
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Tc
public import Lemmas.V5.SiteStep.Tma
public import Lemmas.V5.Step.Combinators
public import Lemmas.V5.Step.OutRun
import Tactics.PccClose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

import Tactics.KernelRfl
public import Lemmas.V5.Cert.SymExec
public import Lemmas.V5.Cert.UnrollCheck

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.DataProof
open PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Control
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Arith PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open Cert

noncomputable section
set_option maxRecDepth 8192

/-! ## 0. Control helpers (private restatements of `SoftmaxControlV5` sections 1 to 5) -/

/-! ## 1. `RulesFrame Assumptions.all`, `execSwExp2_frame`, and `ctlSkip_shard` -/

private theorem lg2_frame {L : Launch} {g : Nat} {t t' : TState} {op : Op}
    (h : Assumptions.lg2.localRule L g t op = some (.ok t')) :
    PTX.Proof.LocalFrame op t t' := by
  simp only [Assumptions.lg2] at h
  cases ho : Assumptions.lg2Operands op with
  | none => simp [ho] at h
  | some p =>
    rcases p with ⟨d, a⟩
    simp only [ho, bind, Option.bind] at h
    split at h
    · cases h
    · cases hr : Assumption.readFinite t .f32 a with
      | none => simp [hr, Assumption.bindRead] at h
      | some ev =>
        cases ev with
        | error f => simp [hr, Assumption.bindRead] at h
        | ok x =>
          simp only [hr, Assumption.bindRead] at h
          split at h
          · simp only [pure, Except.pure, Option.some.injEq, Except.ok.injEq] at h
            subst h
            cases op with
            | float f =>
              simp only [Assumptions.lg2Operands] at ho
              cases hop : f.op <;> simp only [hop] at ho
              all_goals try cases ho
              cases hds : f.dsts with
              | nil => simp [hds] at ho
              | cons d0 ds =>
                cases d0 <;> cases ds <;> simp only [hds] at ho
                all_goals try cases ho
                cases hss : f.srcs with
                | nil => simp [hss] at ho
                | cons s0 ss =>
                  cases s0 <;> cases ss <;> simp only [hss] at ho
                  all_goals try cases ho
                  split at ho
                  · simp only [Option.some.injEq, Prod.mk.injEq] at ho
                    rcases ho with ⟨rfl, rfl⟩
                    refine ⟨.inl rfl, rfl, rfl, rfl, fun r hr' => ?_⟩
                    exact Function.update_of_ne (fun he => hr' (by
                      subst he; simp [PTX.Proof.writesRegs, hds])) _ _
                  · cases ho
            | _ => simp [Assumptions.lg2Operands] at ho
          · cases h

private theorem bf16Convert_frame {L : Launch} {g : Nat} {t t' : TState} {op : Op}
    (h : Assumptions.bf16Convert.localRule L g t op = some (.ok t')) :
    PTX.Proof.LocalFrame op t t' := by
  simp only [Assumptions.bf16Convert] at h
  cases hw : Assumptions.biasWidenOperands op with
  | some p =>
    rcases p with ⟨d, a⟩
    simp only [hw] at h
    split at h
    · cases h
    · cases hr : Assumption.readFinite t .bf16 a with
      | none => simp [hr, Assumption.bindRead] at h
      | some ev =>
        cases ev with
        | error f => simp [hr, Assumption.bindRead] at h
        | ok x =>
          simp only [hr, Assumption.bindRead, pure, Except.pure, Option.some.injEq,
            Except.ok.injEq] at h
          subst h
          cases op with
          | cvt c =>
            simp only [Assumptions.biasWidenOperands] at hw
            split at hw
            · split at hw
              · simp only [Option.some.injEq, Prod.mk.injEq] at hw
                rcases hw with ⟨rfl, rfl⟩
                refine ⟨.inl rfl, rfl, rfl, rfl, fun r hr' => ?_⟩
                exact Function.update_of_ne (fun he => hr' (by
                  subst he; simp [PTX.Proof.writesRegs])) _ _
              · cases hw
            · cases hw
          | _ => simp [Assumptions.biasWidenOperands] at hw
  | none =>
    simp only [hw] at h
    cases hp : Assumptions.probPackOperands op with
    | none => simp [hp, bind, Option.bind] at h
    | some p =>
      rcases p with ⟨d, a, b⟩
      simp only [hp, bind, Option.bind] at h
      split at h
      · cases h
      · cases hra : Assumption.readFinite t .f32 a with
        | none => simp [hra, Assumption.bindRead] at h
        | some eva =>
          cases eva with
          | error f => simp [hra, Assumption.bindRead] at h
          | ok x =>
            cases hrb : Assumption.readFinite t .f32 b with
            | none => simp [hra, hrb, Assumption.bindRead] at h
            | some evb =>
              cases evb with
              | error f => simp [hra, hrb, Assumption.bindRead] at h
              | ok y =>
                simp only [hra, hrb, Assumption.bindRead, pure, Except.pure, Option.some.injEq,
                  Except.ok.injEq] at h
                subst h
                cases op with
                | cvt c =>
                  simp only [Assumptions.probPackOperands] at hp
                  split at hp
                  · split at hp
                    · simp only [Option.some.injEq, Prod.mk.injEq] at hp
                      rcases hp with ⟨rfl, rfl, rfl⟩
                      refine ⟨.inl rfl, rfl, rfl, rfl, fun r hr' => ?_⟩
                      exact Function.update_of_ne (fun he => hr' (by
                        subst he; simp [PTX.Proof.writesRegs])) _ _
                    · cases hp
                  · cases hp
                | _ => simp [Assumptions.probPackOperands] at hp

private theorem rulesFrame_all : PTX.Proof.RulesFrame Assumptions.all := by
  intro a ha L g t op t' hr
  simp only [Assumptions.all, Assumptions.numeric, Assumptions.synchronization,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with ((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | rfl
  · exact PTX.Proof.idealReal_frame hr
  · exact PTX.Proof.approxExact_frame hr
  · exact lg2_frame hr
  · exact bf16Convert_frame hr
  · simp [Assumptions.swExp2, Assumption.segmentExact] at hr
  · simp [Assumptions.pollAgree, Assumption.pollAgreeAt] at hr
  · simp [Assumptions.commitOrder, Assumption.commitOrderAt] at hr
  · simp [Assumptions.tcLdDataflow, Assumption.tcLdDataflowAt] at hr
  · simp [Assumptions.delayedTmem] at hr
  · simp [Assumptions.inputReadOnly] at hr

private theorem foldl_update_ne {α : Type} {l : List α} {f : α → Nat} {v : α → Option Value}
    {rs : Nat → Option Value} {r : Nat} (h : ∀ x ∈ l, f x ≠ r) :
    (l.foldl (fun m x => Function.update m (f x) (v x)) rs) r = rs r := by
  induction l generalizing rs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    exact Function.update_of_ne (Ne.symm (h x (by simp))) _ _

private theorem segInstr_bind_writes {σ : Type} {p : Assumption.SegInstr σ} {i : Instr}
    {pairs : List (σ × Nat)} (hb : p.bind i = some pairs) {s : σ} (hs : s ∈ p.writes) :
    ∃ r, (s, r) ∈ pairs ∧ r ∈ PTX.Proof.writesRegs i.op := by
  unfold Assumption.SegInstr.bind at hb
  split at hb
  · split at hb; swap; · cases hb
    split at hb; swap; · cases hb
    simp only [Option.some.injEq] at hb; subst hb
    simp only [Assumption.SegInstr.writes, List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by simp [PTX.Proof.writesRegs, *]⟩
  · split at hb; swap; · cases hb
    simp only [Option.some.injEq] at hb; subst hb
    simp only [Assumption.SegInstr.writes, List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
      by simp [PTX.Proof.writesRegs]⟩
  · split at hb; swap; · cases hb
    simp only [Option.some.injEq] at hb; subst hb
    simp only [Assumption.SegInstr.writes, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by simp [PTX.Proof.writesRegs]⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
        by simp [PTX.Proof.writesRegs]⟩
  · split at hb; swap; · cases hb
    simp only [Option.some.injEq] at hb; subst hb
    simp only [Assumption.SegInstr.writes, List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    exact ⟨_, List.mem_cons_self .., by simp [PTX.Proof.writesRegs]⟩
  · split at hb; swap; · cases hb
    simp only [Option.some.injEq] at hb; subst hb
    simp only [Assumption.SegInstr.writes, List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by simp [PTX.Proof.writesRegs]⟩
  · split at hb; swap; · cases hb
    split at hb; swap; · cases hb
    simp only [Option.some.injEq] at hb; subst hb
    simp only [Assumption.SegInstr.writes, List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
      by simp [PTX.Proof.writesRegs, *]⟩
  · split at hb; swap; · cases hb
    split at hb; swap; · cases hb
    simp only [Option.some.injEq] at hb; subst hb
    simp only [Assumption.SegInstr.writes, List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
      by simp [PTX.Proof.writesRegs, *]⟩
  · split at hb; swap; · cases hb
    split at hb; swap; · cases hb
    simp only [Option.some.injEq] at hb; subst hb
    simp only [Assumption.SegInstr.writes, List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self ..))), by simp [PTX.Proof.writesRegs, *]⟩
  · split at hb; swap; · cases hb
    simp only [Option.some.injEq] at hb; subst hb
    simp only [Assumption.SegInstr.writes, List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by simp [PTX.Proof.writesRegs]⟩
  · split at hb; swap; · cases hb
    simp only [Option.some.injEq] at hb; subst hb
    simp only [Assumption.SegInstr.writes, List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
      by simp [PTX.Proof.writesRegs]⟩
  · cases hb

private theorem foldlM_bind_extends {σ : Type} [DecidableEq σ] :
    ∀ {pairs : List (σ × Nat)} {asg asg' : List (σ × Nat)},
      pairs.foldlM (m := Option) (init := asg) (fun acc (s, r) =>
        match acc.lookup s with
        | some r' => if r' = r then some acc else none
        | none => if acc.any (·.2 == r) then none else some ((s, r) :: acc)) = some asg' →
      (∀ s r, asg.lookup s = some r → asg'.lookup s = some r) ∧
      (∀ s r, (s, r) ∈ pairs → asg'.lookup s = some r)
  | [], asg, asg', h => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    subst h
    exact ⟨fun _ _ h => h, fun _ _ hm => by cases hm⟩
  | (s0, r0) :: rest, asg, asg', h => by
    simp only [List.foldlM_cons, bind, Option.bind] at h
    cases hl : asg.lookup s0 with
    | some r' =>
      simp only [hl] at h
      by_cases hrr : r' = r0
      · subst hrr
        simp only [↓reduceIte] at h
        obtain ⟨hext, hmem⟩ := foldlM_bind_extends h
        refine ⟨hext, fun s r hm => ?_⟩
        rcases List.mem_cons.mp hm with h1 | hm'
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact hext _ _ hl
        · exact hmem s r hm'
      · simp [hrr] at h
    | none =>
      simp only [hl] at h
      by_cases hany : asg.any (·.2 == r0) = true
      · simp [hany] at h
      · have hf : asg.any (·.2 == r0) = false := Bool.eq_false_iff.mpr hany
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hext, hmem⟩ := foldlM_bind_extends h
        refine ⟨fun s r hs => hext s r ?_, fun s r hm => ?_⟩
        · by_cases he : s = s0
          · subst he; rw [hl] at hs; cases hs
          · simp [List.lookup, beq_false_of_ne he, hs]
        · rcases List.mem_cons.mp hm with h1 | hm'
          · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact hext _ _ (by simp)
          · exact hmem s r hm'

private theorem matchBody_extends {σ : Type} [DecidableEq σ] :
    ∀ {body : List (Assumption.SegInstr σ)} {code : List Instr} {asg asg' : List (σ × Nat)},
      Assumption.matchBody body code asg = some asg' →
      ∀ s r, asg.lookup s = some r → asg'.lookup s = some r
  | [], _, asg, asg', h => by
    simp only [Assumption.matchBody, Option.some.injEq] at h; subst h; exact fun _ _ h => h
  | _ :: _, [], _, _, h => by simp [Assumption.matchBody] at h
  | p :: ps, i :: is, asg, asg', h => by
    simp only [Assumption.matchBody, bind, Option.bind] at h
    cases hb : p.bind i with
    | none => simp [hb] at h
    | some pairs =>
      simp only [hb] at h
      obtain ⟨asg1, hf, h'⟩ := Option.bind_eq_some_iff.mp h
      intro s r hs
      exact matchBody_extends h' s r ((foldlM_bind_extends hf).1 s r hs)

private theorem matchBody_writes_mem {σ : Type} [DecidableEq σ] :
    ∀ {body : List (Assumption.SegInstr σ)} {code : List Instr} {asg asg' : List (σ × Nat)},
      Assumption.matchBody body code asg = some asg' →
      ∀ s ∈ body.flatMap Assumption.SegInstr.writes,
        ∃ i ∈ code.take body.length,
          ∃ r, asg'.lookup s = some r ∧ r ∈ PTX.Proof.writesRegs i.op
  | [], _, _, _, _, s, hs => by simp at hs
  | _ :: _, [], _, _, h, _, _ => by simp [Assumption.matchBody] at h
  | p :: ps, i :: is, asg, asg', h, s, hs => by
    simp only [Assumption.matchBody, bind, Option.bind] at h
    cases hb : p.bind i with
    | none => simp [hb] at h
    | some pairs =>
      simp only [hb] at h
      obtain ⟨asg1, hf, h'⟩ := Option.bind_eq_some_iff.mp h
      simp only [List.flatMap_cons, List.mem_append] at hs
      rcases hs with hp | hps
      · obtain ⟨r, hrp, hrw⟩ := segInstr_bind_writes hb hp
        have hl1 := (foldlM_bind_extends hf).2 s r hrp
        have hl2 := matchBody_extends h' s r hl1
        exact ⟨i, by simp, r, hl2, hrw⟩
      · obtain ⟨j, hj, r, hlr, hrw⟩ := matchBody_writes_mem h' s hps
        exact ⟨j, by simp [hj], r, hlr, hrw⟩

private theorem cuteExp2_consts_writes :
    (Assumption.cuteExp2Define.consts.map Prod.fst).all
      (fun sl => Assumption.cuteExp2Define.writes.contains sl) = true := by decide

private theorem cuteExp2_io_writes :
    (Assumption.cuteExp2Define.io.map Prod.snd).all
      (fun sl => Assumption.cuteExp2Define.writes.contains sl) = true ∧
    (Assumption.cuteExp2Reuse.io.map Prod.snd).all
      (fun sl => Assumption.cuteExp2Reuse.writes.contains sl) = true := by decide

private theorem execSwExp2_frame {pc : Nat} {m : Assumption.SegMatch Assumption.CuteSlot}
    {t u : TState} (hm : Assumption.cuteExp2.matchAt kernel pc = some m)
    (he : Assumptions.execSwExp2 m t = .ok u) :
    m.stop = pc + m.shape.body.length ∧ 0 < m.shape.body.length ∧ m.shape.body.length ≤ 31 ∧
    u.pc = m.stop ∧ u.fault = t.fault ∧ u.sub = 0 ∧ u.acc = [] ∧
    ∀ r, (∀ i ∈ (kernel.code.drop pc).take m.shape.body.length, r ∉ PTX.Proof.writesRegs i.op) →
      u.regs r = t.regs r := by
  simp only [Assumption.SegTemplate.matchAt, Assumption.cuteExp2, List.findSome?_cons,
    List.findSome?_nil] at hm
  have hsh : (m.shape = Assumption.cuteExp2Define ∨ m.shape = Assumption.cuteExp2Reuse) ∧
      Assumption.matchBody m.shape.body (kernel.code.drop pc) [] = some m.reg ∧
      m.stop = pc + m.shape.body.length := by
    cases h1 : Assumption.matchBody Assumption.cuteExp2Define.body (kernel.code.drop pc) [] with
    | some asg =>
      simp only [h1, Option.map_some, Option.some.injEq] at hm
      subst hm; exact ⟨.inl rfl, h1, rfl⟩
    | none =>
      simp only [h1, Option.map_none] at hm
      cases h2 : Assumption.matchBody Assumption.cuteExp2Reuse.body (kernel.code.drop pc) [] with
      | some asg =>
        simp only [h2, Option.map_some, Option.some.injEq] at hm
        subst hm; exact ⟨.inr rfl, h2, rfl⟩
      | none => simp [h2] at hm
  obtain ⟨hshape, hbody, hstop⟩ := hsh
  have hlen : 0 < m.shape.body.length ∧ m.shape.body.length ≤ 31 := by
    rcases hshape with h | h <;> rw [h] <;> decide
  unfold Assumptions.execSwExp2 at he
  simp only [bind, Except.bind, pure, Except.pure] at he
  split at he
  · split at he
    · cases he
    · rename_i outs ho
      simp only [Except.ok.injEq] at he
      subst he
      refine ⟨hstop, hlen.1, hlen.2, rfl, rfl, rfl, rfl, fun r hfree => ?_⟩
      have hreg_ne : ∀ sl ∈ m.shape.writes, (m.reg.lookup sl).getD 0 ≠ r := by
        intro sl hs heq
        obtain ⟨i, hi, r', hlk, hrw⟩ := matchBody_writes_mem hbody sl hs
        rw [hlk, Option.getD_some] at heq
        subst heq
        exact hfree i hi hrw
      have hout_ne : ∀ p ∈ outs, p.1 ≠ r := by
        intro p hp
        have hmem : ∀ (l : List (Assumption.CuteSlot × Assumption.CuteSlot))
            (outs' : List (Nat × Value)),
            l.mapM (m := Except Fault) (fun io => do
              let v ← readReg t ((m.reg.lookup io.1).getD 0)
              let w ← Assumptions.swExp2Lane v
              pure ((m.reg.lookup io.2).getD 0, Value.float .f32 w)) = .ok outs' →
            ∀ q ∈ outs', ∃ io ∈ l, q.1 = (m.reg.lookup io.2).getD 0 := by
          intro l
          induction l with
          | nil =>
            intro outs' ho' q hq
            simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at ho'
            subst ho'; cases hq
          | cons io ios ih =>
            intro outs' ho' q hq
            simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at ho'
            cases h1 : readReg t ((m.reg.lookup io.1).getD 0) with
            | error f => simp [h1] at ho'
            | ok v1 =>
              simp only [h1] at ho'
              cases h2 : Assumptions.swExp2Lane v1 with
              | error f => simp [h2] at ho'
              | ok v2 =>
                simp only [h2] at ho'
                split at ho'
                · cases ho'
                · rename_i rest h3
                  simp only [Except.ok.injEq] at ho'
                  subst ho'
                  rcases List.mem_cons.mp hq with rfl | hq'
                  · exact ⟨io, by simp, rfl⟩
                  · obtain ⟨io', hio', hqe⟩ := ih _ h3 q hq'
                    exact ⟨io', List.mem_cons_of_mem _ hio', hqe⟩
        obtain ⟨io, hio, hpe⟩ := hmem m.shape.io outs ho p hp
        rw [hpe]
        apply hreg_ne
        rcases hshape with hs | hs
        · rw [hs] at hio ⊢
          have := List.all_eq_true.mp cuteExp2_io_writes.1 io.2 (List.mem_map_of_mem hio)
          simpa using this
        · rw [hs] at hio ⊢
          have := List.all_eq_true.mp cuteExp2_io_writes.2 io.2 (List.mem_map_of_mem hio)
          simpa using this
      dsimp only
      rw [foldl_update_ne (f := fun p : Nat × Value => p.1) (v := fun p => some p.2) hout_ne]
      have hconst : (if m.shape.defines = true then
          m.shape.consts.foldl
            (fun rs p => Function.update rs ((m.reg.lookup p.1).getD 0) (some p.2))
            (m.shape.writes.foldl (fun rs sl => Function.update rs ((m.reg.lookup sl).getD 0) none)
              t.regs)
        else
          m.shape.writes.foldl (fun rs sl => Function.update rs ((m.reg.lookup sl).getD 0) none)
            t.regs) r =
          (m.shape.writes.foldl (fun rs sl => Function.update rs ((m.reg.lookup sl).getD 0) none)
            t.regs) r := by
        split_ifs with hdef
        · apply foldl_update_ne
          intro p hp
          apply hreg_ne
          rcases hshape with hs | hs
          · rw [hs] at hp ⊢
            have := List.all_eq_true.mp cuteExp2_consts_writes p.1 (List.mem_map_of_mem hp)
            simpa using this
          · rw [hs] at hdef; simp [Assumption.cuteExp2Reuse] at hdef
        · rfl
      rw [hconst]
      exact foldl_update_ne (f := fun sl => (m.reg.lookup sl).getD 0) (v := fun _ => none) hreg_ne
  · simp [throw, throwThe, MonadExceptOf.throw] at he


/-! ## 2. Semantic register anchor equalities and frame lemmas -/

@[expose] def dstOfInstr (ins : Instr) : Nat :=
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


/-! ## 3. Arithmetic, parameter, and event-firing helpers -/


private theorem tcTmpl_st_shape {L : Launch} {g ta : Nat} {ss : List Opnd} {sh : TcShape}
    {t : TState} :
    (∃ a vals, tcTmpl L g t (.tcSt ta ss sh) = .tc (.st a vals sh) (PTX.next t)) ∨
    ∃ f, tcTmpl L g t (.tcSt ta ss sh) = .ub f := by
  cases sh <;> simp only [tcTmpl, ofExec, bind, Except.bind, pure, Except.pure] <;>
    (split_ifs <;> try (exact .inr ⟨_, rfl⟩)) <;>
    (cases readBits L g t 32 (.reg ta) with
     | error _ => exact .inr ⟨_, rfl⟩
     | ok a =>
       dsimp only; split_ifs <;> try (exact .inr ⟨_, rfl⟩)
       cases ss.mapM (readValue L g t 32) with
       | error _ => exact .inr ⟨_, rfl⟩
       | ok vals => dsimp only; split_ifs <;> first | exact .inl ⟨_, _, rfl⟩ | exact .inr ⟨_, rfl⟩)


/-! ## 4. Event-shape theorem (`Control.shape`) -/

@[expose] def bldInstr (b : Bool) (c : Fin 16) : Instr :=
  match b, c.val with
  | false, 0 => Shard4.instr_load_53 | false, 1 => Shard4.instr_load_54
  | false, 2 => Shard4.instr_load_55 | false, 3 => Shard4.instr_load_56
  | false, 4 => Shard4.instr_load_57 | false, 5 => Shard4.instr_load_58
  | false, 6 => Shard4.instr_load_59 | false, 7 => Shard4.instr_load_60
  | false, 8 => Shard4.instr_load_61 | false, 9 => Shard4.instr_load_62
  | false, 10 => Shard4.instr_load_63 | false, 11 => Shard4.instr_load_64
  | false, 12 => Shard4.instr_load_65 | false, 13 => Shard4.instr_load_66
  | false, 14 => Shard4.instr_load_67 | false, _ => Shard4.instr_load_68
  | true, 0 => Shard4.instr_load_69 | true, 1 => Shard4.instr_load_70
  | true, 2 => Shard4.instr_load_71 | true, 3 => Shard4.instr_load_72
  | true, 4 => Shard4.instr_load_73 | true, 5 => Shard4.instr_load_74
  | true, 6 => Shard4.instr_load_75 | true, 7 => Shard4.instr_load_76
  | true, 8 => Shard4.instr_load_77 | true, 9 => Shard4.instr_load_78
  | true, 10 => Shard4.instr_load_79 | true, 11 => Shard4.instr_load_80
  | true, 12 => Shard4.instr_load_81 | true, 13 => Shard4.instr_load_82
  | true, 14 => Shard4.instr_load_83 | true, _ => Shard4.instr_load_84

theorem bldInstr_code (b : Bool) (c : Fin 16) :
    kernel.code[(Site.bld b c).pc]? = some (bldInstr b c) := by
  cases b <;> fin_cases c
  · exact Shard4.code_load_53
  · exact Shard4.code_load_54
  · exact Shard4.code_load_55
  · exact Shard4.code_load_56
  · exact Shard4.code_load_57
  · exact Shard4.code_load_58
  · exact Shard4.code_load_59
  · exact Shard4.code_load_60
  · exact Shard4.code_load_61
  · exact Shard4.code_load_62
  · exact Shard4.code_load_63
  · exact Shard4.code_load_64
  · exact Shard4.code_load_65
  · exact Shard4.code_load_66
  · exact Shard4.code_load_67
  · exact Shard4.code_load_68
  · exact Shard4.code_load_69
  · exact Shard4.code_load_70
  · exact Shard4.code_load_71
  · exact Shard4.code_load_72
  · exact Shard4.code_load_73
  · exact Shard4.code_load_74
  · exact Shard4.code_load_75
  · exact Shard4.code_load_76
  · exact Shard4.code_load_77
  · exact Shard4.code_load_78
  · exact Shard4.code_load_79
  · exact Shard4.code_load_80
  · exact Shard4.code_load_81
  · exact Shard4.code_load_82
  · exact Shard4.code_load_83
  · exact Shard4.code_load_84

theorem bldInstr_isLoad (b : Bool) (c : Fin 16) :
    match bldInstr b c with
    | ⟨none, .mem a⟩ =>
      a.kind = .load ∧ a.nc = false ∧ a.rule = some .threadAccess ∧
      a.locSpace? = some .shared ∧ a.sem = .weak ∧
      (∃ br bw, a.addr.base = .reg br bw)
    | _ => False := by
  cases b <;> fin_cases c <;> exact ⟨rfl, rfl, rfl, rfl, rfl, _, _, rfl⟩


theorem tcLdWait_first_bias (r : Rd) (c : Fin 4) (hr : r ≠ .plain) :
    Assumptions.all.any (·.tcLdWait (Site.sld r c).pc) = false := by
  rw [Assumptions.all_tcLdWait]
  cases r with
  | plain => exact absurd rfl hr
  | first => fin_cases c <;> decide
  | bias => fin_cases c <;> decide

theorem tcLdWait_plain (c : Fin 4) :
    Assumptions.all.any (·.tcLdWait (Site.sld .plain c).pc) = true := by
  rw [Assumptions.all_tcLdWait]
  fin_cases c <;> kernel_rfl


/-! ## 5. Control `stepAt`: frame helpers, parameter lemmas, and continuation combinators -/


/-! ### General continuation firing lemmas -/

theorem fires_mem_store_cont {L : Launch} {g pc base w : Nat} {sp : Space}
    {a : MemAccess} {t u : TState} {e : Event}
    (hr : a.rule = some .threadAccess) (hl : a.locSpace? = some sp)
    (hb : a.addr.base = .reg base w) (hk : a.kind = .store) (hs : a.sem = .weak)
    (hlen : a.srcs.length = 1) (hsub : t.sub = 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e (some u)) :
    (∃ acc bs, e = ⟨pc, .wr acc bs⟩) ∧ u = PTX.next t := by
  change Fires pc (memTmpl Assumptions.all L g t a) e (some u) at hf
  rw [memTmpl_direct_weakStore hr hl hb hk hs] at hf
  unfold storeTmpl at hf
  cases h1 : (effAddr L g t sp base a.addr.off >>= fun loc =>
      elemAcc loc (a.elem.width / 8) a.srcs.length t.sub) with
  | error f => simp [h1, Fires] at hf
  | ok acc =>
    simp only [h1] at hf
    cases h2 : a.srcs[t.sub]? with
    | none => simp [h2, Fires] at hf
    | some o =>
      simp only [h2] at hf
      cases h3 : (readValue L g t a.elem.width o >>= storeValue a.elem.width) with
      | error f => simp [h3, Fires] at hf
      | ok v =>
        simp only [h3, Fires, afterStore, hlen, hsub, Nat.zero_add, Nat.lt_irrefl, ↓reduceIte] at hf
        exact ⟨⟨acc, v.toBytes, hf.1⟩, by cases t; simp_all [PTX.next]⟩

theorem fires_mem_load_cont {L : Launch} {g pc base w : Nat} {sp : Space}
    {a : MemAccess} {t u : TState} {e : Event}
    (hr : a.rule = some .threadAccess) (hl : a.locSpace? = some sp)
    (hb : a.addr.base = .reg base w) (hk : a.kind = .load) (hs : a.sem = .weak)
    (hnc : a.nc = false)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e (some u)) :
    ∃ acc bs, e = ⟨pc, .rd acc bs⟩ ∧ u = afterLoad t a.regs bs := by
  change Fires pc (memTmpl Assumptions.all L g t a) e (some u) at hf
  rw [memTmpl_direct_weakLoad hr hl hb hk hs] at hf
  unfold loadTmpl at hf
  cases h1 : (effAddr L g t sp base a.addr.off >>= fun loc =>
      elemAcc loc (a.elem.width / 8) a.regs.length t.sub) with
  | error f => simp [h1, Fires] at hf
  | ok acc =>
    simp only [h1, hnc, Bool.false_eq_true, ↓reduceIte, Fires] at hf
    obtain ⟨bs, -, he, ho⟩ := hf
    exact ⟨acc, bs, he, Option.some.inj ho⟩

theorem fires_tcWaitSt_cont {L : Launch} {g pc : Nat} {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t .tcWaitSt) e (some u)) :
    e = ⟨pc, .tc .waitSt⟩ ∧ u = PTX.next t := by
  simp only [eventTmpl, tcTmpl, ofExec, bind, Except.bind, pure, Except.pure] at hf
  by_cases hb : L.block % 32 = 0
  · simp only [hb, ↓reduceIte, Fires] at hf
    exact ⟨hf.1, Option.some.inj hf.2⟩
  · simp only [hb, ↓reduceIte, Fires] at hf; exact absurd hf.2 (by simp)

theorem fires_tcSt_cont {L : Launch} {g pc ta : Nat} {ss : List Opnd} {sh : TcShape}
    {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcSt ta ss sh)) e (some u)) :
    if Assumptions.all.any (·.tcStWaitLd t.pc) && t.sub == 0 then
      e = ⟨pc, .tc .waitLd⟩ ∧ u = { t with sub := 1 }
    else
      (∃ a vals, e = ⟨pc, .tc (.st a vals sh)⟩) ∧
        u = (if Assumptions.all.any (·.tcStWaitLd t.pc) then { PTX.next t with sub := 0 }
             else PTX.next t) := by
  have hbody := tcTmpl_st_shape (L := L) (g := g) (ta := ta) (ss := ss) (sh := sh) (t := t)
  simp only [eventTmpl, tcStTmpl] at hf
  split at hf
  · rename_i hwt
    split at hf
    · rename_i hsub0
      simp only [hwt, hsub0, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hf ⊢
      by_cases hb : L.block % 32 = 0
      · simp only [hb, ↓reduceIte, Fires] at hf; exact ⟨hf.1, Option.some.inj hf.2⟩
      · simp only [hb, ↓reduceIte, Fires] at hf; exact absurd hf.2 (by simp)
    · rename_i hsubne
      have hbeq : (t.sub == 0) = false := beq_false_of_ne hsubne
      simp only [hwt, hbeq, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have hbody' := tcTmpl_st_shape (L := L) (g := g) (ta := ta) (ss := ss) (sh := sh)
        (t := { t with sub := 0 })
      rcases hbody' with ⟨a, vals, h⟩ | ⟨f, h⟩
      · rw [h] at hf
        exact ⟨⟨a, vals, hf.1⟩, by simpa [hwt, PTX.next] using Option.some.inj hf.2⟩
      · rw [h] at hf; simp [Fires] at hf
  · rename_i hwn
    have hwf : Assumptions.all.any (·.tcStWaitLd t.pc) = false := Bool.eq_false_iff.mpr hwn
    simp only [hwf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rcases hbody with ⟨a, vals, h⟩ | ⟨f, h⟩
    · rw [h] at hf; exact ⟨⟨a, vals, hf.1⟩, Option.some.inj hf.2⟩
    · rw [h] at hf; simp [Fires] at hf

private theorem tcTmpl_ld_cont_shape {L : Launch} {g ta : Nat} {ds : List Nat} {sh : TcShape}
    {t : TState} (hsh : ∀ s, sh ≠ .packed16 s) :
    (∃ a, tcTmpl L g t (.tcLd ds ta sh none) =
      .tcLd a ds.length sh (fun vals => setRegs (PTX.next t) ds vals)) ∨
    ∃ f, tcTmpl L g t (.tcLd ds ta sh none) = .ub f := by
  cases sh with
  | packed16 s => exact absurd rfl (hsh s)
  | _ =>
    simp only [tcTmpl, ofExec, bind, Except.bind, pure, Except.pure, ldResult]
    split_ifs <;> try (exact .inr ⟨_, rfl⟩)
    cases readBits L g t 32 (.reg ta) with
    | error _ => exact .inr ⟨_, rfl⟩
    | ok a => dsimp only; split_ifs <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩

theorem fires_tcLd_cont {L : Launch} {g pc ta : Nat} {ds : List Nat} {sh : TcShape}
    {t u : TState} {e : Event} (hsh : ∀ s, sh ≠ .packed16 s)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcLd ds ta sh none)) e (some u)) :
    if Assumptions.all.any (·.tcLdWait t.pc) then
      if t.sub = 0 then
        ∃ a vals, vals.length = ds.length ∧ e = ⟨pc, .tc (.ld a vals sh)⟩ ∧
          u = { setRegs (PTX.next t) ds vals with pc := t.pc, sub := 1 }
      else e = ⟨pc, .tc .waitLd⟩ ∧ u = { PTX.next t with sub := 0 }
    else
      ∃ a vals, vals.length = ds.length ∧ e = ⟨pc, .tc (.ld a vals sh)⟩ ∧
        u = setRegs (PTX.next t) ds vals := by
  have hbody := tcTmpl_ld_cont_shape (L := L) (g := g) (ta := ta) (ds := ds) (t := t) hsh
  simp only [eventTmpl, tcLdTmpl] at hf
  split at hf
  · rename_i hwt
    simp only [hwt, ↓reduceIte]
    split at hf
    · rename_i hsub0
      simp only [hsub0, ↓reduceIte]
      rcases hbody with ⟨a, h⟩ | ⟨f, h⟩
      · rw [h] at hf; simp only [Tmpl.thenWaitLd, Fires] at hf
        obtain ⟨vals, hlen, he, ho⟩ := hf
        exact ⟨a, vals, hlen, he, Option.some.inj ho⟩
      · rw [h] at hf; simp [Tmpl.thenWaitLd, Fires] at hf
    · rename_i hsubne
      simp only [hsubne, ↓reduceIte, Fires] at hf ⊢
      exact ⟨hf.1, Option.some.inj hf.2⟩
  · rename_i hwn
    have hwf : Assumptions.all.any (·.tcLdWait t.pc) = false := Bool.eq_false_iff.mpr hwn
    simp only [hwf, Bool.false_eq_true, ↓reduceIte]
    rcases hbody with ⟨a, h⟩ | ⟨f, h⟩
    · rw [h] at hf; obtain ⟨vals, hlen, he, ho⟩ := hf
      exact ⟨a, vals, hlen, he, Option.some.inj ho⟩
    · rw [h] at hf; simp [Fires] at hf

theorem setRegs_get_not_mem (t : TState) (ds : List Nat) (vs : List Value) (r : Nat)
    (h : r ∉ ds) : (setRegs t ds vs).regs r = t.regs r := by
  induction ds generalizing t vs with
  | nil => rfl
  | cons d ds ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [setRegs]
      rw [ih _ _ (fun hm => h (List.mem_cons_of_mem _ hm))]
      exact Function.update_of_ne (fun he => h (by subst he; simp)) _ _

theorem setRegs_skel (t : TState) (ds : List Nat) (vs : List Value) :
    (setRegs t ds vs).pc = t.pc ∧ (setRegs t ds vs).fault = t.fault ∧
    (setRegs t ds vs).sub = t.sub ∧ (setRegs t ds vs).acc = t.acc := by
  induction ds generalizing t vs with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons d ds ih =>
    cases vs with
    | nil => exact ⟨rfl, rfl, rfl, rfl⟩
    | cons v vs => exact ih (setReg t d v) vs


private theorem fires_widen_ub {pc tpc : Nat} {f : Fault} {e : Event} {u : TState}
    (hf : Fires pc (widenMbarScope Assumptions.all tpc (.ub f)) e (some u)) : False := by
  unfold widenMbarScope at hf
  split_ifs at hf <;> (dsimp only [Fires] at hf; exact absurd hf.2 (by simp))

theorem fires_mbarArrive_cont {L : Launch} {g pc base : Nat} {off : Int}
    {tx count : Opnd} {cl rel : Bool} {sc : MbarScope} {st : Option Nat}
    {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.mbarArrive base off tx count cl rel sc st)) e (some u)) :
    u = PTX.next (mbarStateDest t st) := by
  simp only [eventTmpl, tmaTmpl, bind, Except.bind, pure, Except.pure, ofExec] at hf
  cases cl <;> simp only [↓reduceIte, Bool.false_eq_true] at hf
  · cases h1 : mbarLoc L g t base off with
    | error f => rw [h1] at hf; exact (fires_widen_ub hf).elim
    | ok m =>
      rw [h1] at hf
      cases h2 : readBits L g t 32 tx with
      | error f => rw [h2] at hf; exact (fires_widen_ub hf).elim
      | ok bt =>
        rw [h2] at hf
        cases h3 : readBits L g t 32 count with
        | error f => rw [h3] at hf; exact (fires_widen_ub hf).elim
        | ok bc =>
          rw [h3] at hf; dsimp only at hf; unfold widenMbarScope at hf
          cases rel <;> cases sc <;> split_ifs at hf <;>
            (dsimp only [Fires] at hf; exact Option.some.inj hf.2)
  · cases h1 : mbarClusterLoc L g t base off with
    | error f => rw [h1] at hf; exact (fires_widen_ub hf).elim
    | ok m =>
      rw [h1] at hf
      cases h2 : readBits L g t 32 tx with
      | error f => rw [h2] at hf; exact (fires_widen_ub hf).elim
      | ok bt =>
        rw [h2] at hf
        cases h3 : readBits L g t 32 count with
        | error f => rw [h3] at hf; exact (fires_widen_ub hf).elim
        | ok bc =>
          rw [h3] at hf; dsimp only at hf; unfold widenMbarScope at hf
          cases rel <;> cases sc <;> split_ifs at hf <;>
            (dsimp only [Fires] at hf; exact Option.some.inj hf.2)

private theorem fires_mbarWait_cont {L : Launch} {g pc p base : Nat} {off : Int}
    {par : Opnd} {acq : Bool} {sc : MbarScope} {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.mbarWait p base off par acq sc)) e (some u)) :
    ∃ m q ok acq' sc', e = ⟨pc, .wait m q ok acq' sc'⟩ ∧
      u = PTX.next (setReg t p (.pred ok)) := by
  simp only [eventTmpl, tmaTmpl, bind, Except.bind, pure, Except.pure, ofExec] at hf
  cases h1 : mbarLoc L g t base off with
  | error f => rw [h1] at hf; exact (fires_widen_ub hf).elim
  | ok m =>
    rw [h1] at hf
    cases h2 : readBits L g t 32 par with
    | error f => rw [h2] at hf; exact (fires_widen_ub hf).elim
    | ok bv =>
      rw [h2] at hf; dsimp only at hf
      unfold widenMbarScope at hf
      cases acq <;> cases sc <;> split_ifs at hf <;>
        (dsimp only [Fires] at hf; obtain ⟨ok, he, hu⟩ := hf
         exact ⟨_, _, ok, _, _, he, Option.some.inj hu⟩)

theorem fires_barSyncN_cont {L : Launch} {g pc : Nat} {idOp nOp : Opnd} {al : Bool}
    {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.barSyncN idOp nOp al)) e (some u)) :
    u = PTX.next t := by
  simp only [eventTmpl, barTmpl] at hf
  cases h1 : readBits L g t 32 idOp with
  | error f => rw [h1] at hf; dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
  | ok id =>
    rw [h1] at hf; dsimp only at hf
    split_ifs at hf
    · dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
    · cases h2 : readBits L g t 32 nOp with
      | error f => rw [h2] at hf; dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
      | ok n =>
        rw [h2] at hf; dsimp only at hf
        split_ifs at hf
        · dsimp only [Fires] at hf; exact Option.some.inj hf.2
        · dsimp only [Fires] at hf; exact Option.some.inj hf.2
        · dsimp only [Fires] at hf; exact absurd hf.2 (by simp)

theorem fires_barArrive_cont {L : Launch} {g pc : Nat} {idOp nOp : Opnd} {al : Bool}
    {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.barArrive idOp nOp al)) e (some u)) :
    u = PTX.next t := by
  simp only [eventTmpl, barTmpl] at hf
  cases h1 : readBits L g t 32 idOp with
  | error f => rw [h1] at hf; dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
  | ok id =>
    rw [h1] at hf; dsimp only at hf
    split_ifs at hf
    · dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
    · cases h2 : readBits L g t 32 nOp with
      | error f => rw [h2] at hf; dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
      | ok n =>
        rw [h2] at hf; dsimp only at hf
        split_ifs at hf
        · dsimp only [Fires] at hf; exact Option.some.inj hf.2
        · dsimp only [Fires] at hf; exact Option.some.inj hf.2
        · dsimp only [Fires] at hf; exact absurd hf.2 (by simp)

theorem fires_elect_cont {L : Launch} {g pc d p : Nat} {ty : Option DType} {mask : Opnd}
    {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.warp ⟨.elect, ty, [some d, some p], [], some mask⟩)) e (some u)) :
    ∃ bits inst ld, e = ⟨pc, .elect bits inst ld⟩ ∧
      u = PTX.next (setReg (setReg t d (.bits 32 (BitVec.ofNat 64 ld))) p
        (.pred (laneOf L g == ld))) := by
  simp only [eventTmpl, warpTmpl, WarpInstr.rule, electTmpl] at hf
  cases h1 : readBits L g t 32 mask with
  | error f => rw [h1] at hf; dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
  | ok bits =>
    rw [h1] at hf; dsimp only at hf
    split_ifs at hf
    · dsimp only [Fires] at hf; obtain ⟨inst, ld, he, hu⟩ := hf
      exact ⟨_, inst, ld, he, Option.some.inj hu⟩
    · dsimp only [Fires] at hf; exact absurd hf.2 (by simp)


theorem canon_of_first {d : Control.D} (hf : d.site.first = true) (hb : ∀ b c, d.site ≠ .bld b c)
    (hm : ∀ k acc, ¬ midOk d.site k acc) : Control.Inv d → d = Control.D.mk' d.site d.v := by
  rcases d with ⟨s, v, k, acc⟩
  intro hi
  unfold Control.Inv at hi
  split at hi
  · rename_i b c heq; exact absurd heq (hb b c)
  · rcases hi with ⟨rfl, rfl, -⟩ | hmo
    · rfl
    · exact absurd hmo (hm k acc)

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.DataProof

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Arith PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open Cert

noncomputable section
set_option maxRecDepth 8192

/-! ## 1. Data infrastructure: shard lookup, local-step frames, closed regions -/


/-! ## D1. Shard lookup over the softmax code (shards 3 to 6) -/

@[expose] def sAt (pc : Nat) : Option Instr :=
  if Shard6.basePc ≤ pc then CodeLookup.shard6Instr pc
  else if Shard5.basePc ≤ pc then CodeLookup.shard5Instr pc
  else if Shard4.basePc ≤ pc then CodeLookup.shard4Instr pc
  else CodeLookup.shard3Instr pc

theorem sAt_kernel {pc : Nat} {ins : Instr} (h : sAt pc = some ins) :
    kernel.code[pc]? = some ins := by
  unfold sAt at h
  split_ifs at h
  · exact shard_code Shard6.shardCode_ok ((CodeLookup.shard6Instr_eq pc) ▸ h)
  · exact shard_code Shard5.shardCode_ok ((CodeLookup.shard5Instr_eq pc) ▸ h)
  · exact shard_code Shard4.shardCode_ok ((CodeLookup.shard4Instr_eq pc) ▸ h)
  · exact shard_code Shard3.shardCode_ok ((CodeLookup.shard3Instr_eq pc) ▸ h)

/-! ## D2. The effect of one local step -/

/-- One local step: a skipped guard, a local instruction (`LocalFrame`), or a `swExp2` segment. -/
private theorem tau_eff {L : Launch} {g : Nat} {t u : TState}
    (h : Tau kernel Assumptions.all L g t u) :
    ∃ ins, kernel.code[t.pc]? = some ins ∧
      ((ins.guard.isSome = true ∧ u.pc = t.pc + 1 ∧ u.regs = t.regs) ∨
       (ins.op.isLocal = true ∧ PTX.Proof.LocalFrame ins.op t u) ∨
       (ins.op.isLocal = true ∧ t.pc ∈ Assumptions.swExp2Sites ∧
        ∃ len, 0 < len ∧ len ≤ 31 ∧ u.pc = t.pc + len ∧
        ∀ r, (∀ i ∈ (kernel.code.drop t.pc).take len, r ∉ PTX.Proof.writesRegs i.op) →
          u.regs r = t.regs r)) := by
  unfold Tau out at h
  cases hfault : t.fault with
  | some f => simp [hfault] at h
  | none =>
    simp only [hfault] at h
    cases hcode : kernel.code[t.pc]? with
    | none => simp [hcode] at h
    | some ins =>
      simp only [hcode] at h
      refine ⟨ins, rfl, ?_⟩
      cases hg : guardHolds t ins.guard with
      | error f => simp [hg] at h
      | ok b =>
        cases b with
        | false =>
          simp only [hg, Out.tau.injEq] at h; subst h
          refine .inl ⟨?_, rfl, rfl⟩
          cases hgd : ins.guard with
          | none => simp [hgd, guardHolds, pure, Except.pure] at hg
          | some _ => rfl
        | true =>
          simp only [hg] at h
          by_cases hloc : ins.op.isLocal = true
          · simp only [hloc, ↓reduceIte] at h
            cases hex : execLocalA Assumptions.all L g t ins.op with
            | error f => simp [hex] at h
            | ok u' =>
              simp only [hex, Out.tau.injEq] at h; subst h
              have hnone : ∀ a ∈ [Assumptions.idealArith, Assumptions.approx,
                  Assumptions.lg2, Assumptions.bf16Convert, Assumptions.pollAgree,
                  Assumptions.commitOrder, Assumptions.tcLdDataflow, Assumptions.delayedTmem,
                  Assumptions.inputReadOnly], a.segmentRule L g t = none := by
                intro a ha
                simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
              have hfs : (Assumptions.all.findSome? fun a => a.segmentRule L g t) =
                  Assumptions.swExp2.segmentRule L g t := by
                simp only [Assumptions.all, Assumptions.numeric, Assumptions.synchronization,
                  List.cons_append, List.nil_append, List.findSome?_cons,
                  List.findSome?_nil]
                rw [hnone _ (by simp), hnone _ (by simp), hnone _ (by simp), hnone _ (by simp)]
                simp only
                cases Assumptions.swExp2.segmentRule L g t with
                | some _ => rfl
                | none =>
                  rw [hnone _ (by simp), hnone _ (by simp), hnone _ (by simp),
                    hnone _ (by simp), hnone _ (by simp)]
              have hrule : execLocalRule Assumptions.all L g t ins.op = .ok u' →
                  PTX.Proof.LocalFrame ins.op t u' := by
                intro hex2
                unfold execLocalRule at hex2
                cases hlocr : Assumptions.all.findSome? (fun a => a.localRule L g t ins.op) with
                | none => simp only [hlocr] at hex2; exact PTX.Proof.execLocal_frame hex2
                | some r =>
                  simp only [hlocr] at hex2; subst hex2
                  obtain ⟨a, ha, hr⟩ := List.exists_of_findSome?_eq_some hlocr
                  exact DataProof.rulesFrame_all a ha L g t ins.op u' hr
              cases hsr : Assumptions.swExp2.segmentRule L g t with
              | none =>
                refine .inr (.inl ⟨hloc, hrule ?_⟩)
                simpa [execLocalA, hfs, hsr] using hex
              | some r =>
                have hsw : t.pc ∈ Assumptions.swExp2Sites ∧ t.sub = 0 ∧ t.acc = [] := by
                  by_contra hc
                  have : Assumptions.swExp2.segmentRule L g t = none := by
                    simp only [Assumptions.swExp2, Assumption.segmentExact]
                    split_ifs with h1
                    · exact absurd ⟨by simpa using h1.1, h1.2.1, by simpa using h1.2.2⟩ hc
                    · rfl
                  rw [this] at hsr; cases hsr
                have hsw_r : Assumptions.swExp2.segmentRule L g t =
                    (Assumption.cuteExp2.matchAt kernel t.pc).map fun m =>
                      Assumptions.execSwExp2 m t := by
                  simp [Assumptions.swExp2, Assumption.segmentExact, hsw.1, hsw.2.1, hsw.2.2]
                cases hmatch : Assumption.cuteExp2.matchAt kernel t.pc with
                | none => rw [hsw_r, hmatch] at hsr; cases hsr
                | some m =>
                  have hex2 : Assumptions.execSwExp2 m t = .ok u' := by
                    simpa [execLocalA, hfs, hsw_r, hmatch] using hex
                  obtain ⟨hstop, hpos, hle31, hpc_u, -, -, -, hfr_u⟩ :=
                    DataProof.execSwExp2_frame hmatch hex2
                  exact .inr (.inr ⟨hloc, hsw.1, _, hpos, hle31, hpc_u.trans hstop, hfr_u⟩)
          · simp only [hloc] at h; simp at h

/-! ## D3. Closed-region register preservation -/

@[expose] def inR (R : List (Nat × Nat)) (pc : Nat) : Bool :=
  R.any fun ab => decide (ab.1 ≤ pc) && decide (pc < ab.2)

@[expose] def stopAt (pc : Nat) : Bool :=
  match sAt pc with
  | some ⟨none, op⟩ => !op.isLocal
  | _ => false

@[expose] def okNext (R : List (Nat × Nat)) (pc : Nat) : Bool := inR R pc || stopAt pc

@[expose] def wfree (keep : List Nat) (pc : Nat) : Bool :=
  match sAt pc with
  | some ins => keep.all fun r => !(PTX.Proof.writesRegs ins.op).contains r
  | none => false

@[expose] def stepOk (R : List (Nat × Nat)) (keep : List Nat) (pc : Nat) : Bool :=
  match sAt pc with
  | none => false
  | some ins =>
    (ins.guard.isNone || okNext R (pc + 1)) &&
    (!ins.op.isLocal || (wfree keep pc &&
      match ins.op with
      | .bra tgt _ => okNext R tgt
      | .brx .. => false
      | _ => okNext R (pc + 1))) &&
    (!Assumptions.swExp2Sites.contains pc ||
      (List.range 31).all fun k => wfree keep (pc + k) && okNext R (pc + k + 1))

@[expose] def regionOk (R : List (Nat × Nat)) (keep : List Nat) : Bool :=
  R.all fun ab => (List.range (ab.2 - ab.1)).all fun k => stepOk R keep (ab.1 + k)

private theorem stepOk_of_inR {R : List (Nat × Nat)} {keep : List Nat} {pc : Nat}
    (hok : regionOk R keep = true) (h : inR R pc = true) : stepOk R keep pc = true := by
  simp only [inR, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ab, hab, h1, h2⟩ := h
  have := List.all_eq_true.mp (List.all_eq_true.mp hok ab hab) (pc - ab.1)
    (List.mem_range.mpr (by omega))
  rwa [show ab.1 + (pc - ab.1) = pc by omega] at this

theorem not_tau_of_stopAt {L : Launch} {g : Nat} {a b : TState} (hs : stopAt a.pc = true)
    (h : Tau kernel Assumptions.all L g a b) : False := by
  obtain ⟨ins, hc, hx⟩ := tau_eff h
  unfold stopAt at hs
  cases hsa : sAt a.pc with
  | none => simp [hsa] at hs
  | some ins' =>
    rcases ins' with ⟨gd, op⟩
    cases gd with
    | some _ => simp [hsa] at hs
    | none =>
      simp only [hsa, Bool.not_eq_true'] at hs
      obtain rfl := Option.some.inj ((sAt_kernel hsa).symm.trans hc)
      rcases hx with ⟨hg, -⟩ | ⟨hl, -⟩ | ⟨hl, -⟩
      · simp at hg
      · rw [hs] at hl; cases hl
      · rw [hs] at hl; cases hl

private theorem wfree_spec {keep : List Nat} {pc : Nat} (h : wfree keep pc = true) :
    ∃ ins, kernel.code[pc]? = some ins ∧ ∀ r ∈ keep, r ∉ PTX.Proof.writesRegs ins.op := by
  unfold wfree at h
  cases hs : sAt pc with
  | none => simp [hs] at h
  | some ins =>
    simp only [hs] at h
    refine ⟨ins, sAt_kernel hs, fun r hr hw => ?_⟩
    have h1 := List.all_eq_true.mp h r hr
    rw [List.contains_iff_mem.mpr hw] at h1; cases h1

private theorem tau_keep {L : Launch} {g : Nat} {R : List (Nat × Nat)} {keep : List Nat}
    (hok : regionOk R keep = true) {a b : TState} (ha : okNext R a.pc = true)
    (h : Tau kernel Assumptions.all L g a b) :
    okNext R b.pc = true ∧ ∀ r ∈ keep, b.regs r = a.regs r := by
  unfold okNext at ha
  rcases Bool.or_eq_true_iff.mp ha with hin | hst
  swap
  · exact (not_tau_of_stopAt hst h).elim
  have hs := stepOk_of_inR hok hin
  obtain ⟨ins, hc, hx⟩ := tau_eff h
  unfold stepOk at hs
  cases hsa : sAt a.pc with
  | none => simp [hsa] at hs
  | some ins' =>
    obtain rfl := Option.some.inj ((sAt_kernel hsa).symm.trans hc)
    simp only [hsa, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hs
    obtain ⟨⟨hgd, hloc⟩, hsw⟩ := hs
    rcases hx with ⟨hg, hpc, hregs⟩ | ⟨hl, hfr⟩ | ⟨hl, hsw', len, hpos, hle, hpc, hfr⟩
    · refine ⟨?_, fun r _ => by rw [hregs]⟩
      rw [hpc]
      rcases hgd with h1 | h1
      · rw [Option.isNone_iff_eq_none] at h1; rw [h1] at hg; cases hg
      · exact h1
    · rw [hl] at hloc
      rcases hloc with h1 | ⟨hw, hn⟩
      · cases h1
      obtain ⟨ins2, hc2, hw2⟩ := wfree_spec hw
      obtain rfl := Option.some.inj (hc2.symm.trans hc)
      clear hc2
      refine ⟨?_, fun r hr => hfr.regs r (hw2 r hr)⟩
      rcases hfr.pc with hp | hb
      · rw [hp]
        revert hn
        cases ins2.op <;> simp [PTX.Proof.nextPc]
      · revert hn hb
        cases ins2.op <;> simp [PTX.Proof.BrxTarget]
    · rcases hsw with h1 | h1
      · rw [List.contains_iff_mem.mpr hsw'] at h1; cases h1
      have hk := List.all_eq_true.mp h1 (len - 1) (List.mem_range.mpr (by omega))
      simp only [Bool.and_eq_true] at hk
      refine ⟨by rw [hpc, show a.pc + len = a.pc + (len - 1) + 1 by omega]; exact hk.2, ?_⟩
      intro r hr
      apply hfr r
      intro i hi
      obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hi
      have hklt : k < len := by rw [List.length_take] at hk'; omega
      have hw := List.all_eq_true.mp h1 k (List.mem_range.mpr (by omega))
      simp only [Bool.and_eq_true] at hw
      obtain ⟨insk, hck, hwk⟩ := wfree_spec hw.1
      have hget : ((kernel.code.drop a.pc).take len)[k]? = some insk := by
        rw [List.getElem?_take_of_lt hklt, List.getElem?_drop, hck]
      rw [Option.some.inj ((List.getElem?_eq_getElem hk').symm.trans hget)]
      exact hwk r hr

theorem rtg_keep {L : Launch} {g : Nat} {R : List (Nat × Nat)} {keep : List Nat}
    (hok : regionOk R keep = true) {u t : TState} (hu : okNext R u.pc = true)
    (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t) :
    okNext R t.pc = true ∧ ∀ r ∈ keep, t.regs r = u.regs r := by
  induction h with
  | refl => exact ⟨hu, fun _ _ => rfl⟩
  | tail _ hbc ih =>
    obtain ⟨h1, h2⟩ := tau_keep hok ih.1 hbc
    exact ⟨h1, fun r hr => (h2 r hr).trans (ih.2 r hr)⟩

/-! ## D4. Register tables through `sAt` -/

private theorem dstAt_sAt {pc : Nat} {ins : Instr} (h : sAt pc = some ins) :
    dstAt pc = DataProof.dstOfInstr ins := by
  have hc : Decoded.kernel.code[pc]? = some ins := sAt_kernel h
  cases ins with
  | mk gd op =>
    cases op <;> simp only [dstAt, DataProof.dstOfInstr, hc] <;> rfl

@[expose] def dst1Of (ins : Instr) : Nat :=
  match ins.op with
  | .move m => (m.dsts[1]?).join.getD 0
  | .mem m => (m.dsts[1]?).join.getD 0
  | .warp w => (w.dsts[1]?).join.getD 0
  | _ => 0

private theorem dst1At_sAt {pc : Nat} {ins : Instr} (h : sAt pc = some ins) :
    dst1At pc = dst1Of ins := by
  have hc : Decoded.kernel.code[pc]? = some ins := sAt_kernel h
  cases ins with
  | mk gd op => cases op <;> simp only [dst1At, dst1Of, hc]

@[expose] def tcDstOf (ins : Instr) (i : Nat) : Nat :=
  match ins.op with
  | .tcLd ds .. => ds.getD i 0
  | _ => 0

private theorem tcDstAt_sAt {pc i : Nat} {ins : Instr} (h : sAt pc = some ins) :
    tcDstAt pc i = tcDstOf ins i := by
  have hc : Decoded.kernel.code[pc]? = some ins := sAt_kernel h
  cases ins with
  | mk gd op => cases op <;> simp only [tcDstAt, tcDstOf, hc]

/-- `dstAt` read through the shards (total: `0` off the shards). -/
@[expose] def dstS (pc : Nat) : Nat := ((sAt pc).map DataProof.dstOfInstr).getD 0

@[expose] def dst1S (pc : Nat) : Nat := ((sAt pc).map dst1Of).getD 0

@[expose] def tcDstS (pc i : Nat) : Nat := ((sAt pc).map (tcDstOf · i)).getD 0

theorem dstAt_eq {pc : Nat} (h : (sAt pc).isSome = true) : dstAt pc = dstS pc := by
  cases hs : sAt pc with
  | none => rw [hs] at h; cases h
  | some ins => simp [dstS, hs, dstAt_sAt hs]

private theorem dst1At_eq {pc : Nat} (h : (sAt pc).isSome = true) : dst1At pc = dst1S pc := by
  cases hs : sAt pc with
  | none => rw [hs] at h; cases h
  | some ins => simp [dst1S, hs, dst1At_sAt hs]

theorem tcDstAt_eq {pc i : Nat} (h : (sAt pc).isSome = true) :
    tcDstAt pc i = tcDstS pc i := by
  cases hs : sAt pc with
  | none => rw [hs] at h; cases h
  | some ins => simp [tcDstS, hs, tcDstAt_sAt hs]

/-! ## D5. The generic data step: a closed region preserving the data registers -/

theorem dstep_keep {p : Params} {L : Launch} {g : Nat} {d : D}
    (R : List (Nat × Nat)) (keep : List Nat) (hok : regionOk R keep = true)
    (hev : ∀ {t e u} ins, AtD p L g d t → kernel.code[d.site.pc]? = some ins →
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e (some u) →
      okNext R u.pc = true ∧ ∀ r ∈ keep, u.regs r = t.regs r)
    (hD : ∀ {t e d'}, AtD p L g d t → succ p L g d e = some (some d') →
      ∀ t', (∀ r ∈ keep, t'.regs r = t.regs r) → DataAt0' p L g d' t') :
    Step0 p L g d := by
  intro t e u d' ins hat _ hc hf hn
  obtain ⟨hu, hku⟩ := hev ins hat hc hf
  refine .inl fun t' hrt _ => hD hat hn t' fun r hr => ?_
  exact ((rtg_keep hok hu hrt).2 r hr).trans (hku r hr)

/-! ## D6. Data-register keep lists and transport -/

@[expose] def pairPc (r : Rd) (c : Fin 4) (j : Fin 16) : Nat := (Site.sld r c).pc + 16 - j.val

@[expose] def kPairs (r : Rd) : List Nat :=
  (List.finRange 4).flatMap fun c => (List.finRange 16).map fun j => dstS (pairPc r c j)

@[expose] def halfPc (b : Bool) (c : Fin 16) (h : Fin 8) : Nat := (Site.bld b c).pc + 4 - h.val / 2

@[expose] def halfS (b : Bool) (c : Fin 16) (h : Fin 8) : Nat :=
  if h.val % 2 = 0 then dstS (halfPc b c h) else dst1S (halfPc b c h)

@[expose] def kHalves (b : Bool) : List Nat :=
  (List.finRange 16).flatMap fun c => (List.finRange 8).map fun h => halfS b c h

@[expose] def kNeg : List Nat := [dstS 4398]

private theorem pairPc_some (r : Rd) (c : Fin 4) (j : Fin 16) :
    (sAt (pairPc r c j)).isSome = true := by
  revert c j; cases r <;> decide +kernel

private theorem halfPc_some (b : Bool) (c : Fin 16) (h : Fin 8) :
    (sAt (halfPc b c h)).isSome = true := by
  revert c h; cases b <;> decide +kernel

theorem rScorePair_eq (r : Rd) (c : Fin 4) (j : Fin 16) :
    rScorePair r c j = dstS (pairPc r c j) := dstAt_eq (pairPc_some r c j)

theorem rBiasHalf_eq (b : Bool) (c : Fin 16) (h : Fin 8) :
    rBiasHalf b c h = halfS b c h := by
  unfold rBiasHalf halfS
  split
  · exact dstAt_eq (halfPc_some b c h)
  · exact dst1At_eq (halfPc_some b c h)

theorem rNegScale_eq : rNegScale = dstS 4398 := dstAt_eq (by decide +kernel)

theorem pairs_mem (r : Rd) (c : Fin 4) (j : Fin 16) : rScorePair r c j ∈ kPairs r := by
  rw [rScorePair_eq]
  exact List.mem_flatMap.mpr
    ⟨c, List.mem_finRange _, List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩⟩

private theorem halves_mem (b : Bool) (c : Fin 16) (h : Fin 8) : rBiasHalf b c h ∈ kHalves b := by
  rw [rBiasHalf_eq]
  exact List.mem_flatMap.mpr
    ⟨c, List.mem_finRange _, List.mem_map.mpr ⟨h, List.mem_finRange _, rfl⟩⟩

theorem neg_mem : rNegScale ∈ kNeg := by rw [rNegScale_eq]; simp [kNeg]

theorem pairs_frame {r : Rd} {v : V} {n : Nat} {t t' : TState} {keep : List Nat}
    (h : ScorePairsPrefix r v n t) (hk : ∀ x ∈ kPairs r, x ∈ keep)
    (he : ∀ x ∈ keep, t'.regs x = t.regs x) : ScorePairsPrefix r v n t' :=
  fun c hc j => (he _ (hk _ (pairs_mem r c j))).trans (h c hc j)

theorem halves_frame {b : Bool} {v : V} {n : Nat} {t t' : TState} {keep : List Nat}
    (h : BiasHalvesPrefix b v n t) (hk : ∀ x ∈ kHalves b, x ∈ keep)
    (he : ∀ x ∈ keep, t'.regs x = t.regs x) : BiasHalvesPrefix b v n t' :=
  fun c hc j => (he _ (hk _ (halves_mem b c j))).trans (h c hc j)

theorem neg_frame {p : Params} {t t' : TState} {keep : List Nat}
    (h : t.regs rNegScale = some (negS p)) (hk : ∀ x ∈ kNeg, x ∈ keep)
    (he : ∀ x ∈ keep, t'.regs x = t.regs x) : t'.regs rNegScale = some (negS p) :=
  (he _ (hk _ neg_mem)).trans h

/-! ## D7. Small helpers for event effects, canonical states, and trivial successors -/

theorem keep_next {t : TState} {keep : List Nat} :
    ∀ r ∈ keep, (PTX.next t).regs r = t.regs r := fun _ _ => rfl

private theorem keep_setReg {t : TState} {d : Nat} {v : Value} {keep : List Nat}
    (h : keep.contains d = false) : ∀ r ∈ keep, (PTX.next (setReg t d v)).regs r = t.regs r := by
  intro r hr
  simp only [PTX.next, setReg]
  rw [Function.update_of_ne]
  rintro rfl; rw [List.contains_iff_mem.mpr hr] at h; cases h

theorem dstep_canon {p : Params} {L : Launch} {g : Nat} {d : D}
    (hc : Control.Inv (erase d) → d = D.mk' d.site d.v)
    (h : Step0 p L g (D.mk' d.site d.v)) :
    Step0 p L g d := by
  intro t e u d' ins hat hi hcode hf hn
  have heq := hc hi
  rw [heq] at hat hi hcode hf hn
  exact h ins hat hi hcode hf hn

/-- A data step whose successors all carry a trivial data predicate. -/
theorem dstep_triv {p : Params} {L : Launch} {g : Nat} {d : D}
    (h : ∀ e d', succ p L g d e = some (some d') → ∀ t, DataAt0' p L g d' t) :
    Step0 p L g d :=
  fun _ _ _ _ _ hn => .inl fun t' _ _ => h _ _ hn t'


theorem dA_ev_wait {L : Launch} {g pc pr b : Nat} {o : Int} {par : Opnd} {acq : Bool}
    {sc : MbarScope} {R : List (Nat × Nat)} {keep : List Nat} {t u : TState} {e : Event}
    {ins : Instr} (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨none, .mbarWait pr b o par acq sc⟩)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e (some u)) (hpc : t.pc = pc)
    (hk : keep.contains pr = false) (hn : okNext R (pc + 1) = true) :
    okNext R u.pc = true ∧ ∀ r ∈ keep, u.regs r = t.regs r := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  obtain ⟨_, _, _, _, _, -, rfl⟩ := DataProof.fires_mbarWait_cont hf
  exact ⟨by simpa [PTX.next, setReg, hpc] using hn, keep_setReg hk⟩
theorem dA_ev_arrive {L : Launch} {g pc base : Nat} {off : Int} {tx count : Opnd}
    {cl rel : Bool} {sc : MbarScope} {st : Nat}
    {R : List (Nat × Nat)} {keep : List Nat} {t u : TState} {e : Event}
    {ins : Instr} (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some
      ⟨none, .mbarArrive base off tx count cl rel sc (some st)⟩)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e (some u)) (hpc : t.pc = pc)
    (hk : keep.contains st = false) (hn : okNext R (pc + 1) = true) :
    okNext R u.pc = true ∧ ∀ r ∈ keep, u.regs r = t.regs r := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  obtain rfl := DataProof.fires_mbarArrive_cont hf
  refine ⟨by simpa [PTX.next, mbarStateDest, hpc] using hn, fun r hr => ?_⟩
  simp only [PTX.next, mbarStateDest]
  rw [Function.update_of_ne]
  rintro rfl; rw [List.contains_iff_mem.mpr hr] at hk; cases hk
@[expose] def dS_ldOk (keep : List Nat) (ins : Instr) : Bool :=
  match ins.guard, ins.op with
  | none, .tcLd ds _ sh none =>
    (match sh with | .packed16 _ => false | _ => true) && ds.length == 32 &&
      decide ds.Nodup && keep.all (fun r => !ds.contains r)
  | _, _ => false
theorem dS_ldOk_spec {keep : List Nat} {ins : Instr} (h : dS_ldOk keep ins = true) :
    ∃ ds ta sh, ins = ⟨none, .tcLd ds ta sh none⟩ ∧ (∀ s, sh ≠ .packed16 s) ∧
      ds.length = 32 ∧ ds.Nodup ∧ ∀ r ∈ keep, r ∉ ds := by
  rcases ins with ⟨gd, op⟩
  cases gd with
  | some _ => simp [dS_ldOk] at h
  | none =>
    cases op <;> simp only [dS_ldOk, Bool.false_eq_true] at h
    rename_i ds ta sh red
    cases red with
    | some _ => simp at h
    | none =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
        Bool.not_eq_true'] at h
      obtain ⟨⟨⟨hsh, hl⟩, hnd⟩, hk⟩ := h
      refine ⟨ds, ta, sh, rfl, fun s hs => ?_, hl, hnd, fun r hr hm => ?_⟩
      · subst hs; simp at hsh
      · have := hk r hr
        rw [List.contains_iff_mem.mpr hm] at this; cases this
@[expose] def dK_unpack (lo hi s : Nat) : Instr :=
  ⟨none, .move ⟨.unpack, .int .b 32, [some lo, some hi], [.reg s]⟩⟩
private def dK_isUnpack (ins : Instr) (lo hi s : Nat) : Bool :=
  match ins with
  | ⟨none, .move ⟨.unpack, .int .b 32, [some lo', some hi'], [.reg s']⟩⟩ =>
    lo' == lo && hi' == hi && s' == s
  | _ => false
private theorem dK_isUnpack_eq {ins : Instr} {lo hi s : Nat} (h : dK_isUnpack ins lo hi s = true) :
    ins = dK_unpack lo hi s := by
  unfold dK_isUnpack at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; rfl
  · cases h
@[expose] def dK_ds (b : Bool) (c : Fin 16) : List Nat :=
  match DataProof.bldInstr b c with
  | ⟨_, .mem a⟩ => a.regs
  | _ => []
/-- The twelve registers written by the bias load `(b, c)` and its unpacks. -/
@[expose] def dK_W (b : Bool) (c : Fin 16) : List Nat :=
  [(dK_ds b c).getD 0 0, (dK_ds b c).getD 1 0, (dK_ds b c).getD 2 0, (dK_ds b c).getD 3 0,
    halfS b c 0, halfS b c 1, halfS b c 2, halfS b c 3, halfS b c 4, halfS b c 5,
    halfS b c 6, halfS b c 7]
/-- Data registers that a bias load `(b, c)` must keep. -/
@[expose] def dK_keepO (b : Bool) (c : Fin 16) : List Nat :=
  kPairs (rdOf b) ++ kNeg ++
    ((List.finRange 16).filter (· ≠ c)).flatMap fun c' => (List.finRange 8).map (halfS b c')
private def dK_chk (b : Bool) (c : Fin 16) : Bool :=
  let P := (Site.bld b c).pc
  let r := (dK_ds b c).getD
  (dK_ds b c).length == 4 &&
  ((sAt (P + 1)).map (dK_isUnpack · (halfS b c 6) (halfS b c 7) (r 3 0))).getD false &&
  ((sAt (P + 2)).map (dK_isUnpack · (halfS b c 4) (halfS b c 5) (r 2 0))).getD false &&
  ((sAt (P + 3)).map (dK_isUnpack · (halfS b c 2) (halfS b c 3) (r 1 0))).getD false &&
  ((sAt (P + 4)).map (dK_isUnpack · (halfS b c 0) (halfS b c 1) (r 0 0))).getD false &&
  decide (P + 4 < 6059) && decide (dK_W b c).Nodup &&
  (dK_keepO b c).all (fun x => !(dK_W b c).contains x) &&
  stopAt P && stopAt (P + 5)
private theorem dK_chk_all : ∀ b c, dK_chk b c = true := by decide +kernel
private theorem dK_code_of {pc lo hi s : Nat}
    (h : ((sAt pc).map (dK_isUnpack · lo hi s)).getD false = true) :
    kernel.code[pc]? = some (dK_unpack lo hi s) := by
  cases hs : sAt pc with
  | none => rw [hs] at h; cases h
  | some ins =>
    rw [hs] at h
    rw [sAt_kernel hs, dK_isUnpack_eq h]
theorem dK_facts (b : Bool) (c : Fin 16) :
    let P := (Site.bld b c).pc
    let r := (dK_ds b c).getD
    dK_ds b c = [r 0 0, r 1 0, r 2 0, r 3 0] ∧
    kernel.code[P + 1]? = some (dK_unpack (halfS b c 6) (halfS b c 7) (r 3 0)) ∧
    kernel.code[P + 2]? = some (dK_unpack (halfS b c 4) (halfS b c 5) (r 2 0)) ∧
    kernel.code[P + 3]? = some (dK_unpack (halfS b c 2) (halfS b c 3) (r 1 0)) ∧
    kernel.code[P + 4]? = some (dK_unpack (halfS b c 0) (halfS b c 1) (r 0 0)) ∧
    P + 4 < 6059 ∧ (dK_W b c).Nodup ∧ (∀ x ∈ dK_keepO b c, x ∉ dK_W b c) ∧
    stopAt P = true ∧ stopAt (P + 5) = true := by
  have h := dK_chk_all b c
  simp only [dK_chk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hl, h1⟩, h2⟩, h3⟩, h4⟩, hP⟩, hnd⟩, hk⟩, hs0⟩, hs5⟩ := h
  refine ⟨?_, dK_code_of h1, dK_code_of h2, dK_code_of h3, dK_code_of h4, hP, hnd,
    fun x hx hw => ?_, hs0, hs5⟩
  · generalize dK_ds b c = l at hl ⊢
    match l, hl with
    | [a0, a1, a2, a3], _ => rfl
  · have := List.all_eq_true.mp hk x hx
    rw [List.contains_iff_mem.mpr hw] at this; cases this

theorem dB_canon {s : Site} {v : V} {k : Fin 4} {acc : List Value}
    (hf : s.first = true) (hb : ∀ b c, s ≠ .bld b c)
    (hm : ∀ k acc, ¬ Control.midOk s k acc) :
    Control.Inv (erase ⟨s, v, k, acc⟩) → (⟨s, v, k, acc⟩ : D) = D.mk' s v := by
  intro hi
  have h := DataProof.canon_of_first (d := erase ⟨s, v, k, acc⟩) hf hb hm hi
  simp only [erase, Control.D.mk.injEq] at h
  obtain ⟨-, -, rfl, rfl⟩ := h
  rfl

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data

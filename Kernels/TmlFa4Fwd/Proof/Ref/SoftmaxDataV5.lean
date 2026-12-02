-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Softmax
public import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxControlV5
import Kernels.TmlFa4Fwd.Assumptions.Transparency
import Kernels.TmlFa4Fwd.Proof.Cert.Shard0
import Kernels.TmlFa4Fwd.Proof.Cert.Shard3
import Kernels.TmlFa4Fwd.Proof.Cert.Shard4
import Kernels.TmlFa4Fwd.Proof.Cert.Shard5
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
import Kernels.TmlFa4Fwd.Proof.Cert.Paths4
import Kernels.TmlFa4Fwd.Proof.Cert.Paths5
import Kernels.TmlFa4Fwd.Proof.Cert.Paths6
import Kernels.TmlFa4Fwd.Proof.Cert.Regs
import Lemmas.Register.RegisterFrame
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.SiteStep.Mem
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tc
import Lemmas.V5.SiteStep.Tma
import Lemmas.V5.Step.Combinators
import Lemmas.V5.Step.OutRun
import Tactics.PccClose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

import Kernels.TmlFa4Fwd.Proof.Ref.SoftOpsRun
import Tactics.KernelRfl

public section

/-! # Pure-PCC v5.3 softmax data refinement (`Ref/SoftmaxDataV5.lean`)

Proves `Data.shape` (`Ev`), `Data.stepAt` and `Data.warpCode_stepAt` for `Softmax.Data.code` by
layering `DataAt` over `Control.code` through `Data.over` (`SiteMachine.Over.stepAt`), with zero
`Lemmas.Flow` imports and zero `sorry`. Each `DataStep` follows the data registers through a
statically closed code region (`regionOk`, `rtg_keep`): the score-pair packs, the bias unpacks and
the negated scale are run explicitly, everything else is preserved. Section 0 restates the
control file's private helpers (shard frames, register anchors, event continuations). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Control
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

/-- Boolean check that every instruction in `[lo, hi)` of `shard` (at `basePc`) is unguarded,
straight-line local (non-branch), and writes no register in `keep`, with any `swExp2` site
having `pc + 31 ≤ hi` (or `pc + 21 ≤ hi` for reusing sites). -/
private def isStraightLocal : Op → Bool
  | .bra .. | .brx .. => false
  | op => op.isLocal

private def checkCtlSkip (shard : List Instr) (basePc lo hi : Nat) (keep : List Nat) : Bool :=
  decide (lo ≤ hi) &&
  (List.range (hi - lo)).all fun k =>
    let pc := lo + k
    match shard[pc - basePc]? with
    | some ⟨none, op⟩ =>
      isStraightLocal op &&
      (PTX.Proof.writesRegs op).all (fun r => !keep.contains r) &&
      (!Assumptions.swExp2Sites.contains pc || decide (pc + 31 ≤ hi) ||
        (decide (pc + 21 ≤ hi) && match shard[pc + 3 - basePc]? with
          | some ⟨none, .move _⟩ => false
          | _ => true))
    | _ => false

/-- **Deferred-mode frame-preserving local skip**: crosses any straight-line local stretch
`[lo, hi)` (including `swExp2` segments and fallible FP ops) in O(1) via `decide +kernel`. -/
private theorem ctlSkip_shard {L : Launch} {g basePc lo hi : Nat} {shard : List Instr}
    {keep : List Nat} (hslice : checkCodeSlice kernel basePc shard) (hle : basePc ≤ lo)
    (hchk : checkCtlSkip shard basePc lo hi keep = true) :
    ∀ n (t : TState), lo ≤ t.pc → t.pc ≤ hi → hi - t.pc = n →
      t.fault = none → t.sub = 0 → t.acc = [] →
      ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
        ((t'.pc = hi ∧ t'.fault = none ∧ t'.sub = 0 ∧ t'.acc = [] ∧
          ∀ r ∈ keep, t'.regs r = t.regs r) ∨
         ∃ f, out kernel Assumptions.all L g t' = .ev (.ub f)) := by
  simp only [checkCtlSkip, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hlohi, hchk⟩ := hchk
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t hlo hhi hdiff hfault hsub hacc
    by_cases hdone : t.pc = hi
    · exact ⟨t, .refl, .inl ⟨hdone, hfault, hsub, hacc, fun _ _ => rfl⟩⟩
    have hlt : t.pc < hi := by omega
    have hmem : t.pc - lo ∈ List.range (hi - lo) := List.mem_range.mpr (by omega)
    have hrow := List.all_eq_true.mp hchk (t.pc - lo) hmem
    have hpc_eq : lo + (t.pc - lo) = t.pc := by omega
    simp only [hpc_eq] at hrow
    cases hins : shard[t.pc - basePc]? with
    | none => simp [hins] at hrow
    | some ins =>
      cases ins with
      | mk gd op =>
        cases gd with
        | some _ => simp [hins] at hrow
        | none =>
          simp only [hins, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hrow
          obtain ⟨⟨hstr, hwfree⟩, hsw_ok⟩ := hrow
          have hloc : op.isLocal = true := by
            cases op <;> simp [isStraightLocal] at hstr ⊢ <;> exact hstr
          have hcode : kernel.code[t.pc]? = some ⟨none, op⟩ :=
            shard_code hslice (by simp [shardInstr, hle.trans hlo, hins])
          have hout : out kernel Assumptions.all L g t =
              match execLocalA Assumptions.all L g t op with
              | .ok u => .tau u
              | .error f => .ev (.ub f) := by
            simp only [out, hfault, hcode, guardHolds, hloc, ↓reduceIte]; rfl
          cases hex : execLocalA Assumptions.all L g t op with
          | error f =>
            exact ⟨t, .refl, .inr ⟨f, by rw [hout, hex]⟩⟩
          | ok u =>
            have htau : Tau kernel Assumptions.all L g t u := by
              unfold Tau; rw [hout, hex]
            by_cases hsw : t.pc ∈ Assumptions.swExp2Sites
            · -- Software exp2 segment step (or fallback if no match)
              have hseg_eq : (Assumptions.all.findSome? fun a => a.segmentRule L g t) =
                  (Assumption.cuteExp2.matchAt kernel t.pc).map fun m =>
                    Assumptions.execSwExp2 m t := by
                have hnone : ∀ a ∈ [Assumptions.idealArith, Assumptions.approx, Assumptions.lg2,
                    Assumptions.bf16Convert, Assumptions.pollAgree, Assumptions.commitOrder,
                    Assumptions.tcLdDataflow, Assumptions.delayedTmem, Assumptions.inputReadOnly],
                    a.segmentRule L g t = none := by
                  intro a ha
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
                simp only [Assumptions.all, Assumptions.numeric, Assumptions.synchronization,
                  List.cons_append, List.nil_append, List.findSome?_cons,
                  List.findSome?_nil]
                rw [hnone _ (by simp), hnone _ (by simp), hnone _ (by simp), hnone _ (by simp)]
                simp only
                have hsw_r : Assumptions.swExp2.segmentRule L g t =
                    (Assumption.cuteExp2.matchAt kernel t.pc).map fun m =>
                      Assumptions.execSwExp2 m t := by
                  simp [Assumptions.swExp2, Assumption.segmentExact, hsw, hsub, hacc]
                rw [hsw_r]
                cases Assumption.cuteExp2.matchAt kernel t.pc with
                | some _ => rfl
                | none =>
                  simp only [Option.map_none]
                  rw [hnone _ (by simp), hnone _ (by simp), hnone _ (by simp), hnone _ (by simp),
                    hnone _ (by simp)]
              cases hmatch : Assumption.cuteExp2.matchAt kernel t.pc with
              | none =>
                have hex2 : execLocalRule Assumptions.all L g t op = .ok u := by
                  simpa [execLocalA, hseg_eq, hmatch] using hex
                have hfr : PTX.Proof.LocalFrame op t u := by
                  unfold execLocalRule at hex2
                  cases hlocr : Assumptions.all.findSome? (fun a => a.localRule L g t op) with
                  | none => simp only [hlocr] at hex2; exact PTX.Proof.execLocal_frame hex2
                  | some r =>
                    simp only [hlocr] at hex2; subst hex2
                    obtain ⟨a, ha, hr⟩ := List.exists_of_findSome?_eq_some hlocr
                    exact rulesFrame_all a ha L g t op u hr
                have hpc_u : u.pc = t.pc + 1 := by
                  cases op <;> simp [isStraightLocal] at hstr
                  all_goals rcases hfr.pc with hp | hb <;>
                    first | exact hp | (simp [PTX.Proof.BrxTarget] at hb)
                have hregs_u : ∀ r ∈ keep, u.regs r = t.regs r := fun r hr =>
                  hfr.regs r fun hw => by
                    have h1 := List.all_eq_true.mp hwfree r hw
                    rw [List.contains_iff_mem.mpr hr] at h1; cases h1
                obtain ⟨t', hrtg, hres⟩ :=
                  ih (hi - u.pc) (by omega) u (by omega) (by omega) rfl (hfr.fault.trans hfault)
                    (hfr.sub.trans hsub) (hfr.acc.trans hacc)
                refine ⟨t', Relation.ReflTransGen.head htau hrtg, ?_⟩
                rcases hres with ⟨hpc', hf', hs', ha', hreq⟩ | hub
                · exact .inl ⟨hpc', hf', hs', ha', fun r hr => (hreq r hr).trans (hregs_u r hr)⟩
                · exact .inr hub
              | some m =>
                have hex2 : Assumptions.execSwExp2 m t = .ok u := by
                  simpa [execLocalA, hseg_eq, hmatch] using hex
                obtain ⟨hstop, hpos, hle31, hpc_u, hf_u, hs_u, ha_u, hfr_u⟩ :=
                  execSwExp2_frame hmatch hex2
                have hm_le : u.pc ≤ hi := by
                  rw [hpc_u, hstop]
                  have hcon : Assumptions.swExp2Sites.contains t.pc = true :=
                    List.contains_iff_mem.mpr hsw
                  rcases hsw_ok with (hfalse | h31) | h21
                  · rw [hcon] at hfalse; cases hfalse
                  · simp only [decide_eq_true_eq] at h31; omega
                  · simp only [decide_eq_true_eq] at h21
                    by_cases hlen21 : m.shape.body.length ≤ 21
                    · omega
                    · exfalso
                      have hdef : Assumption.matchBody Assumption.cuteExp2Define.body
                          (kernel.code.drop t.pc) [] = some m.reg := by
                        simp only [Assumption.SegTemplate.matchAt, Assumption.cuteExp2,
                          List.findSome?_cons, List.findSome?_nil] at hmatch
                        cases h1 : Assumption.matchBody Assumption.cuteExp2Define.body
                            (kernel.code.drop t.pc) [] with
                        | some asg =>
                          simp only [h1, Option.map_some, Option.some.injEq] at hmatch
                          rw [← hmatch]
                        | none =>
                          simp only [h1, Option.map_none] at hmatch
                          cases h2 : Assumption.matchBody Assumption.cuteExp2Reuse.body
                              (kernel.code.drop t.pc) [] with
                          | some _ =>
                            simp only [h2, Option.map_some, Option.some.injEq] at hmatch
                            rw [← hmatch] at hlen21
                            exact (hlen21
                                (by change Assumption.cuteExp2Reuse.body.length ≤ 21; decide)).elim
                          | none => simp [h2] at hmatch
                      have h3 : ∃ ins3, kernel.code[t.pc + 3]? = some ins3 ∧
                          ((Assumption.SegInstr.movF32 Assumption.CuteSlot.kM 0x4B400000).bind
                            ins3).isSome = true := by
                        have hd : ∃ i0 i1 i2 i3 rest,
                            kernel.code.drop t.pc = i0 :: i1 :: i2 :: i3 :: rest := by
                          cases hc0 : kernel.code.drop t.pc with
                          | nil => simp [Assumption.cuteExp2Define, Assumption.matchBody,
                              hc0] at hdef
                          | cons i0 r0 =>
                            cases r0 with
                            | nil => simp [Assumption.cuteExp2Define, Assumption.matchBody,
                                hc0] at hdef
                            | cons i1 r1 =>
                              cases r1 with
                              | nil =>
                                simp [Assumption.cuteExp2Define, Assumption.matchBody, hc0] at hdef
                              | cons i2 r2 =>
                                cases r2 with
                                | nil =>
                                  simp [Assumption.cuteExp2Define, Assumption.matchBody,
                                      hc0] at hdef
                                | cons i3 rest => exact ⟨i0, i1, i2, i3, rest, rfl⟩
                        obtain ⟨i0, i1, i2, i3, rest, hdrop⟩ := hd
                        refine ⟨i3, ?_, ?_⟩
                        · have hget := congrArg (fun l => l[3]?) hdrop
                          simpa [List.getElem?_drop] using hget
                        · rw [hdrop] at hdef
                          simp only [Assumption.cuteExp2Define, Assumption.matchBody,
                            List.cons_append, bind, Option.bind] at hdef
                          obtain ⟨_, _, hdef⟩ := Option.bind_eq_some_iff.mp hdef
                          obtain ⟨_, _, hdef⟩ := Option.bind_eq_some_iff.mp hdef
                          obtain ⟨_, _, hdef⟩ := Option.bind_eq_some_iff.mp hdef
                          obtain ⟨_, _, hdef⟩ := Option.bind_eq_some_iff.mp hdef
                          obtain ⟨_, _, hdef⟩ := Option.bind_eq_some_iff.mp hdef
                          obtain ⟨_, _, hdef⟩ := Option.bind_eq_some_iff.mp hdef
                          obtain ⟨_, hbind, _⟩ := Option.bind_eq_some_iff.mp hdef
                          simp [hbind]
                      obtain ⟨ins3, hc3, hb3⟩ := h3
                      have hsh3 := h21.2
                      cases hs3 : shard[t.pc + 3 - basePc]? with
                      | none =>
                        have hmem3 : t.pc + 3 - lo ∈ List.range (hi - lo) :=
                          List.mem_range.mpr (by omega)
                        have hrow3 := List.all_eq_true.mp hchk (t.pc + 3 - lo) hmem3
                        have hp3 : lo + (t.pc + 3 - lo) = t.pc + 3 := by omega
                        simp [hp3, hs3] at hrow3
                      | some j3 =>
                        have hcj : kernel.code[t.pc + 3]? = some j3 :=
                          shard_code hslice (by
                            simp only [shardInstr, show basePc ≤ t.pc + 3 by omega, ↓reduceIte,
                                hs3])
                        obtain rfl := Option.some.inj (hc3.symm.trans hcj)
                        rw [hs3] at hsh3
                        cases ins3 with
                        | mk gd3 op3 =>
                          cases gd3 with
                          | some _ => simp [Assumption.SegInstr.bind] at hb3
                          | none =>
                            cases op3 <;> simp [Assumption.SegInstr.bind] at hb3 hsh3
                have hregs_u : ∀ r ∈ keep, u.regs r = t.regs r := by
                  intro r hr
                  apply hfr_u r
                  intro i hi_mem
                  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi_mem
                  have hk_lt : k < m.shape.body.length := by rw [List.length_take] at hk; omega
                  have hki : t.pc + k < hi := by omega
                  have hmemk : t.pc + k - lo ∈ List.range (hi - lo) :=
                    List.mem_range.mpr (by omega)
                  have hrowk := List.all_eq_true.mp hchk (t.pc + k - lo) hmemk
                  have hpk : lo + (t.pc + k - lo) = t.pc + k := by omega
                  simp only [hpk] at hrowk
                  cases hinsk : shard[t.pc + k - basePc]? with
                  | none => simp [hinsk] at hrowk
                  | some insk =>
                    cases insk with
                    | mk gdk opk =>
                      cases gdk with
                      | some _ => simp [hinsk] at hrowk
                      | none =>
                        simp only [hinsk, Bool.and_eq_true] at hrowk
                        have hcodek : kernel.code[t.pc + k]? = some ⟨none, opk⟩ :=
                          shard_code hslice
                            (by simp [shardInstr, show basePc ≤ t.pc + k by omega, hinsk])
                        have heq_i : ((kernel.code.drop t.pc).take m.shape.body.length)[k] =
                            ⟨none, opk⟩ := by
                          have hget : ((kernel.code.drop t.pc).take m.shape.body.length)[k]? =
                              some ⟨none, opk⟩ := by
                            rw [List.getElem?_take_of_lt hk_lt, List.getElem?_drop, hcodek]
                          exact Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hget)
                        rw [heq_i]
                        intro hwr
                        have h1 := List.all_eq_true.mp hrowk.1.2 r hwr
                        rw [List.contains_iff_mem.mpr hr] at h1; cases h1
                obtain ⟨t', hrtg, hres⟩ :=
                  ih (hi - u.pc) (by omega) u (by omega) (by omega) rfl
                      (hf_u.trans hfault) hs_u ha_u
                refine ⟨t', Relation.ReflTransGen.head htau hrtg, ?_⟩
                rcases hres with ⟨hpc', hf', hs', ha', hreq⟩ | hub
                · exact .inl ⟨hpc', hf', hs', ha', fun r hr => (hreq r hr).trans (hregs_u r hr)⟩
                · exact .inr hub
            · -- Off swExp2Sites: standard LocalFrame
              have hseg : SegFreePc Assumptions.all t.pc := by
                intro a ha L' g' s hsp
                simp only [Assumptions.all, Assumptions.numeric, Assumptions.synchronization,
                  List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
                rcases ha with ((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | rfl
                all_goals first
                  | rfl
                  | (simp [Assumptions.swExp2, Assumption.segmentExact, hsp, hsw])
              have hfr := PTX.Proof.execLocalA_frame rulesFrame_all hex hseg
              have hpc_u : u.pc = t.pc + 1 := by
                cases op <;> simp [isStraightLocal] at hstr
                all_goals rcases hfr.pc with hp | hb <;>
                  first | exact hp | (simp [PTX.Proof.BrxTarget] at hb)
              have hregs_u : ∀ r ∈ keep, u.regs r = t.regs r := fun r hr =>
                hfr.regs r fun hw => by
                  have h1 := List.all_eq_true.mp hwfree r hw
                  rw [List.contains_iff_mem.mpr hr] at h1; cases h1
              obtain ⟨t', hrtg, hres⟩ :=
                ih (hi - u.pc) (by omega) u (by omega) (by omega) rfl (hfr.fault.trans hfault)
                  (hfr.sub.trans hsub) (hfr.acc.trans hacc)
              refine ⟨t', Relation.ReflTransGen.head htau hrtg, ?_⟩
              rcases hres with ⟨hpc', hf', hs', ha', hreq⟩ | hub
              · exact .inl ⟨hpc', hf', hs', ha', fun r hr => (hreq r hr).trans (hregs_u r hr)⟩
              · exact .inr hub

/-! ## 2. Semantic register anchor equalities and frame lemmas -/

private def dstOfInstr (ins : Instr) : Nat :=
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

private theorem dstAt_shard {basePc : Nat} {shard : List Instr}
    (hslice : checkCodeSlice kernel basePc shard) {pc r : Nat}
    (hle : basePc ≤ pc)
    (h : (match shard[pc - basePc]? with
        | some ins => dstOfInstr ins == r
        | none => false) = true) :
    dstAt pc = r := by
  cases hs : shard[pc - basePc]? with
  | none => simp [hs] at h
  | some ins =>
    simp only [hs, beq_iff_eq] at h
    have hc : Decoded.kernel.code[pc]? = some ins :=
      shard_code hslice (by simp [shardInstr, hle, hs])
    cases ins with
    | mk gd op =>
      cases op <;> simp only [dstAt, dstOfInstr, hc] at h ⊢ <;> exact h

private theorem dstAt_shard_all {basePc : Nat} {shard : List Instr}
    (hslice : checkCodeSlice kernel basePc shard) {ps : List (Nat × Nat)}
    (h : ps.all (fun p => decide (basePc ≤ p.1) &&
      match shard[p.1 - basePc]? with | some ins => dstOfInstr ins == p.2 | none => false) = true) :
    ∀ pc r, (pc, r) ∈ ps → dstAt pc = r := by
  intro pc r hp
  have hr := List.all_eq_true.mp h (pc, r) hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  exact dstAt_shard hslice hr.1 hr.2

private theorem rStart_eq :
    dstAt 35 = 1062 ∧ dstAt 133 = 1069 ∧ dstAt 174 = 1072 ∧ dstAt 131 = 2390 ∧
    dstAt 25 = 2535 ∧ dstAt 102 = 6495 ∧ dstAt 149 = 6497 ∧ dstAt 11 = 7500 ∧
    dstAt 10 = 7501 ∧ dstAt 12 = 7502 ∧ dstAt 13 = 7503 ∧ dstAt 19 = 7506 := by
  have hall := dstAt_shard_all Shard0.shardCode_ok
    (ps := [(35, 1062), (133, 1069), (174, 1072), (131, 2390), (25, 2535), (102, 6495),
      (149, 6497), (11, 7500), (10, 7501), (12, 7502), (13, 7503), (19, 7506)])
    (by decide +kernel)
  refine ⟨hall _ _ (by simp), hall _ _ (by simp), hall _ _ (by simp), hall _ _ (by simp),
    hall _ _ (by simp), hall _ _ (by simp), hall _ _ (by simp), hall _ _ (by simp),
    hall _ _ (by simp), hall _ _ (by simp), hall _ _ (by simp), hall _ _ (by simp)⟩

private theorem rBatch0_eq : dstAt 3101 = 7247 :=
  dstAt_shard Shard3.shardCode_ok (by decide) (by kernel_rfl)

private theorem rS4_eq :
    dstAt 3104 = 1215 ∧ dstAt 3117 = 441 ∧ dstAt 3129 = 7140 ∧ dstAt 3286 = 481 ∧
    dstAt 3366 = 482 ∧ dstAt 3287 = 2772 ∧ dstAt 3290 = 2774 ∧ dstAt 3291 = 2769 ∧
    dstAt 3292 = 2771 ∧ dstAt 3302 = 2784 ∧ dstAt 3306 = 2788 ∧ dstAt 3307 = 2789 ∧
    dstAt 3282 = 5127 ∧ dstAt 3109 = 7888 ∧ dstAt 3106 = 7237 ∧ dstAt 3116 = 7240 ∧
    dstAt 3149 = 7241 ∧ dstAt 3133 = 2692 ∧ dstAt 3137 = 2695 ∧ dstAt 3141 = 2698 ∧
    dstAt 3145 = 2701 ∧ dstAt 3155 = 1217 ∧ dstAt 3163 = 1219 ∧ dstAt 3157 = 7238 ∧
    dstAt 3156 = 7243 ∧ dstAt 3168 = 7890 ∧ dstAt 3170 = 453 ∧ dstAt 3165 = 7239 ∧
    dstAt 3187 = 459 ∧ dstAt 3188 = 460 ∧ dstAt 3189 = 461 ∧ dstAt 3190 = 462 ∧
    dstAt 3191 = 463 ∧ dstAt 3194 = 2713 ∧ dstAt 3197 = 2716 ∧ dstAt 3200 = 2719 ∧
    dstAt 3203 = 2722 ∧ dstAt 3219 = 466 ∧ dstAt 3217 = 1221 ∧ dstAt 3221 = 1222 ∧
    dstAt 3226 = 2728 ∧ dstAt 3224 = 7245 ∧ dstAt 3230 = 7150 ∧ dstAt 3229 = 7157 := by
  have hall := dstAt_shard_all Shard4.shardCode_ok
    (ps := [(3104, 1215), (3117, 441), (3129, 7140), (3286, 481), (3366, 482), (3287, 2772),
      (3290, 2774), (3291, 2769), (3292, 2771), (3302, 2784), (3306, 2788), (3307, 2789),
      (3282, 5127), (3109, 7888), (3106, 7237), (3116, 7240), (3149, 7241), (3133, 2692),
      (3137, 2695), (3141, 2698), (3145, 2701), (3155, 1217), (3163, 1219), (3157, 7238),
      (3156, 7243), (3168, 7890), (3170, 453), (3165, 7239), (3187, 459), (3188, 460),
      (3189, 461), (3190, 462), (3191, 463), (3194, 2713), (3197, 2716), (3200, 2719),
      (3203, 2722), (3219, 466), (3217, 1221), (3221, 1222), (3226, 2728), (3224, 7245),
      (3230, 7150), (3229, 7157)]) (by decide +kernel)
  repeat' first
    | (constructor; · exact hall _ _ (by decide))
    | exact hall _ _ (by decide)

private theorem rS4b_eq :
    dstAt 3272 = 7246 ∧ dstAt 3367 = 7891 ∧ dstAt 3368 = 7892 ∧ dstAt 3369 = 2848 ∧
    dstAt 3371 = 1223 ∧ dstAt 3372 = 7893 ∧ dstAt 3373 = 1224 ∧ dstAt 3387 = 1225 ∧
    dstAt 3398 = 1226 ∧ dstAt 3417 = 1228 ∧ dstAt 3423 = 1229 ∧ dstAt 3401 = 2868 ∧
    dstAt 3418 = 2767 ∧ dstAt 3419 = 2768 ∧ dstAt 3424 = 2770 ∧ dstAt 3445 = 2913 ∧
    dstAt 3480 = 2978 ∧ dstAt 3582 = 3075 ∧ dstAt 3588 = 3077 ∧ dstAt 3589 = 3078 ∧
    dstAt 3592 = 7132 ∧ dstAt 3596 = 7896 ∧ dstAt 3853 = 3217 ∧ dstAt 3859 = 3223 ∧
    dstAt 3860 = 3224 ∧ dstAt 3861 = 3225 ∧ dstAt 3862 = 3226 ∧ dstAt 4846 = 3927 ∧
    dstAt 4865 = 3946 ∧ dstAt 4866 = 3947 ∧ dstAt 4872 = 3948 ∧ dstAt 4873 = 3949 := by
  have hall := dstAt_shard_all Shard4.shardCode_ok
    (ps := [(3272, 7246), (3367, 7891), (3368, 7892), (3369, 2848), (3371, 1223), (3372, 7893),
      (3373, 1224), (3387, 1225), (3398, 1226), (3417, 1228), (3423, 1229), (3401, 2868),
      (3418, 2767), (3419, 2768), (3424, 2770), (3445, 2913), (3480, 2978), (3582, 3075),
      (3588, 3077), (3589, 3078), (3592, 7132), (3596, 7896), (3853, 3217), (3859, 3223),
      (3860, 3224), (3861, 3225), (3862, 3226), (4846, 3927), (4865, 3946), (4866, 3947),
      (4872, 3948), (4873, 3949)]) (by decide +kernel)
  repeat' first
    | (constructor; · exact hall _ _ (by decide))
    | exact hall _ _ (by decide)

private theorem rS4c_eq :
    dstAt 5032 = 631 ∧ dstAt 5103 = 632 ∧ dstAt 5008 = 1359 ∧ dstAt 5026 = 1361 ∧
    dstAt 5108 = 3964 ∧ dstAt 5180 = 3965 ∧ dstAt 5037 = 3970 ∧ dstAt 5038 = 3971 ∧
    dstAt 5039 = 3972 ∧ dstAt 5040 = 3973 ∧ dstAt 5043 = 3976 ∧ dstAt 5044 = 3977 ∧
    dstAt 5107 = 4037 ∧ dstAt 5188 = 4170 ∧ dstAt 5270 = 4235 ∧ dstAt 5276 = 4237 ∧
    dstAt 5277 = 4238 ∧ dstAt 5025 = 7248 ∧ dstAt 5028 = 7249 ∧ dstAt 5029 = 7250 ∧
    dstAt 5023 = 7253 ∧ dstAt 5022 = 7258 := by
  have hall := dstAt_shard_all Shard4.shardCode_ok
    (ps := [(5032, 631), (5103, 632), (5008, 1359), (5026, 1361), (5108, 3964), (5180, 3965),
      (5037, 3970), (5038, 3971), (5039, 3972), (5040, 3973), (5043, 3976), (5044, 3977),
      (5107, 4037), (5188, 4170), (5270, 4235), (5276, 4237), (5277, 4238), (5025, 7248),
      (5028, 7249), (5029, 7250), (5023, 7253), (5022, 7258)]) (by decide +kernel)
  repeat' first
    | (constructor; · exact hall _ _ (by decide))
    | exact hall _ _ (by decide)

private theorem rS5_eq :
    dstAt 5535 = 634 ∧ dstAt 5675 = 637 ∧ dstAt 5681 = 4571 ∧ dstAt 6304 = 4821 ∧
    dstAt 6305 = 4822 ∧ dstAt 6306 = 4823 ∧ dstAt 6307 = 4824 ∧ dstAt 6530 = 5097 ∧
    dstAt 6531 = 5098 ∧ dstAt 6550 = 5117 ∧ dstAt 6551 = 5118 ∧ dstAt 6557 = 5119 ∧
    dstAt 6675 = 5126 ∧ dstAt 6662 = 5176 ∧ dstAt 6663 = 5177 ∧ dstAt 6666 = 5180 ∧
    dstAt 6667 = 5181 ∧ dstAt 6668 = 5182 ∧ dstAt 6669 = 5183 ∧ dstAt 6670 = 5184 ∧
    dstAt 6671 = 5185 ∧ dstAt 6674 = 5187 ∧ dstAt 6658 = 7133 ∧ dstAt 6659 = 8692 ∧
    dstAt 6889 = 5518 ∧ dstAt 7436 = 5781 ∧ dstAt 7455 = 5800 ∧ dstAt 7456 = 5801 ∧
    dstAt 7462 = 5802 ∧ dstAt 6657 = 7254 ∧ dstAt 7606 = 652 ∧ dstAt 7613 = 5814 ∧
    dstAt 7605 = 7151 ∧ dstAt 7737 = 5864 ∧ dstAt 7636 = 7141 := by
  have hall := dstAt_shard_all Shard5.shardCode_ok
    (ps := [(5535, 634), (5675, 637), (5681, 4571), (6304, 4821), (6305, 4822), (6306, 4823),
      (6307, 4824), (6530, 5097), (6531, 5098), (6550, 5117), (6551, 5118), (6557, 5119),
      (6675, 5126), (6662, 5176), (6663, 5177), (6666, 5180), (6667, 5181), (6668, 5182),
      (6669, 5183), (6670, 5184), (6671, 5185), (6674, 5187), (6658, 7133), (6659, 8692),
      (6889, 5518), (7436, 5781), (7455, 5800), (7456, 5801), (7462, 5802), (6657, 7254),
      (7606, 652), (7613, 5814), (7605, 7151), (7737, 5864), (7636, 7141)]) (by decide +kernel)
  repeat' first
    | (constructor; · exact hall _ _ (by decide))
    | exact hall _ _ (by decide)

private theorem rS5b_eq :
    dstAt 7620 = 8982 ∧ dstAt 7617 = 7259 ∧ dstAt 7624 = 7262 ∧ dstAt 7656 = 7263 ∧
    dstAt 7637 = 657 ∧ dstAt 7638 = 658 ∧ dstAt 7639 = 659 ∧ dstAt 7640 = 660 ∧
    dstAt 7641 = 661 ∧ dstAt 7644 = 5824 ∧ dstAt 7647 = 5827 ∧ dstAt 7650 = 5830 ∧
    dstAt 7653 = 5833 ∧ dstAt 7659 = 1606 ∧ dstAt 7663 = 1607 ∧ dstAt 7671 = 1609 ∧
    dstAt 7665 = 7260 ∧ dstAt 7661 = 7265 ∧ dstAt 7676 = 8984 ∧ dstAt 7678 = 665 ∧
    dstAt 7673 = 7261 ∧ dstAt 7695 = 671 ∧ dstAt 7696 = 672 ∧ dstAt 7697 = 673 ∧
    dstAt 7698 = 674 ∧ dstAt 7699 = 675 ∧ dstAt 7702 = 5845 ∧ dstAt 7705 = 5848 ∧
    dstAt 7708 = 5851 ∧ dstAt 7711 = 5854 ∧ dstAt 7725 = 678 ∧ dstAt 7727 = 1611 ∧
    dstAt 7730 = 5861 := by
  have hall := dstAt_shard_all Shard5.shardCode_ok
    (ps := [(7620, 8982), (7617, 7259), (7624, 7262), (7656, 7263), (7637, 657), (7638, 658),
      (7639, 659), (7640, 660), (7641, 661), (7644, 5824), (7647, 5827), (7650, 5830),
      (7653, 5833), (7659, 1606), (7663, 1607), (7671, 1609), (7665, 7260), (7661, 7265),
      (7676, 8984), (7678, 665), (7673, 7261), (7695, 671), (7696, 672), (7697, 673),
      (7698, 674), (7699, 675), (7702, 5845), (7705, 5848), (7708, 5851), (7711, 5854),
      (7725, 678), (7727, 1611), (7730, 5861)]) (by decide +kernel)
  repeat' first
    | (constructor; · exact hall _ _ (by decide))
    | exact hall _ _ (by decide)

private theorem rBiasAddr1_eq (i : Fin 14) : dstAt (3312 + 4 * i.val) = 2794 + 4 * i.val := by
  have hall := dstAt_shard_all Shard4.shardCode_ok
    (ps := (List.finRange 14).map fun k => (3312 + 4 * k.val, 2794 + 4 * k.val))
    (by decide +kernel)
  exact hall _ _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

private theorem rBiasAddr2_eq (i : Fin 14) : dstAt (5049 + 4 * i.val) = 3982 + 4 * i.val := by
  have hall := dstAt_shard_all Shard4.shardCode_ok
    (ps := (List.finRange 14).map fun k => (5049 + 4 * k.val, 3982 + 4 * k.val))
    (by decide +kernel)
  exact hall _ _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

/-! ## 3. Arithmetic, parameter, and event-firing helpers -/

private theorem stS_cases (L : Launch) (g : Nat) : stS L g = 0 ∨ stS L g = 8 := by
  unfold stS; split <;> simp

private theorem sbS_val {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) :
    sbS L g = BitVec.ofNat 64 (L.sharedBase + (stS L g + 0)) := by
  have hs := hp.shared.2.1
  apply BitVec.eq_of_toNat_eq
  simp only [sbS, stS, add32, sel16, r32, truncBits, sbW]
  cases stg L g <;>
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, BitVec.toNat_add] <;>
    norm_num <;> omega

private theorem sbSi_val {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {n : Int} (h0 : 0 ≤ n) (hn : n < 1024) :
    addi (sbS L g) n = BitVec.ofNat 64 (L.sharedBase + (stS L g + n.toNat)) := by
  have hs := hp.shared.2.1
  rw [sbS_val hp]
  have h8 := stS_cases L g
  apply BitVec.eq_of_toNat_eq
  simp only [addi, r32, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
  have h1 : (n % ((2 ^ 64 : Nat) : Int)).toNat = n.toNat := by omega
  rw [h1]
  rcases h8 with h8 | h8 <;> rw [h8] <;> omega

private theorem loc_bl {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {t : TState} {r n : Nat} {off : Int} (h0 : 0 ≤ off) (hn : n + off.toNat < 1000)
    (h8 : (n + off.toNat) % 8 = 0)
    (hr : t.regs r = some (b32 (L.sharedBase + (stS L g + n)))) :
    mbarLoc L g t r off = .ok (bl L g (n + off.toNat)) := by
  have hs := hp.shared
  have hc := stS_cases L g
  have haddr : L.sharedBase + (stS L g + n) < 2 ^ 32 := by omega
  have hrb : readBits L g t 32 (.reg r) = .ok (BitVec.ofNat 64 (L.sharedBase + (stS L g + n))) :=
    readBits_b32 hr haddr
  have hto : (truncBits 32 (BitVec.ofNat 64 (L.sharedBase + (stS L g + n)) +
      BitVec.ofInt 64 off)).toNat = L.sharedBase + (stS L g + (n + off.toNat)) := by
    simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
    have h1 : (off % ((2 ^ 64 : Nat) : Int)).toNat = off.toNat := by omega
    rw [h1]; omega
  have hmod : (L.sharedBase + (stS L g + (n + off.toNat))) % 8 = 0 := by omega
  simp only [mbarLoc, effAddr, sharedEffAddr, readReg, hr, b32, hrb, hto, hmod, ↓reduceIte, bind,
    Except.bind, pure, Except.pure, bl]

private theorem stg_bar_tval (L : Launch) (g : Nat) :
    (truncBits 32 (sel (stg L g) (i32 12) (i32 11))).toNat = if stg L g then 12 else 11 := by
  cases stg L g <;> decide

private theorem stg_bar_tlt (L : Launch) (g : Nat) :
    (truncBits 32 (sel (stg L g) (i32 12) (i32 11))).toNat < 16 := by
  cases stg L g <;> decide

private theorem nbW_lt {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) :
    (nbW L g).toNat < 16 := by
  have hb := hp.block
  simp only [nbW, stg, warpW]
  have hw : g % L.block / 32 < 16 := by rw [hb]; omega
  generalize g % L.block / 32 = w at hw ⊢
  interval_cases w <;> decide

private theorem nbW_tval {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) :
    (truncBits 32 (nbW L g)).toNat = (nbW L g).toNat := by
  have := nbW_lt (g := g) hp
  simp only [truncBits, BitVec.toNat_ofNat]; omega

private theorem readBits_w32 {L : Launch} {g : Nat} {t : TState} {r : Nat} {x : BitVec 64}
    (hr : t.regs r = some (w32 x)) : readBits L g t 32 (.reg r) = .ok (truncBits 32 x) := by
  simp [readBits, readReg, hr, w32, bind, Except.bind, pure, Except.pure]

private theorem fires_mem_load_rdOrUb {L : Launch} {g pc base w : Nat} {sp : Space}
    {a : MemAccess} {t : TState} {e : Event} {o : Option TState}
    (hr : a.rule = some .threadAccess) (hl : a.locSpace? = some sp)
    (hb : a.addr.base = .reg base w) (hk : a.kind = .load) (hs : a.sem = .weak)
    (hnc : a.nc = false)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e o) : rdOrUb e := by
  change Fires pc (memTmpl Assumptions.all L g t a) e o at hf
  rw [memTmpl_direct_weakLoad hr hl hb hk hs] at hf
  unfold loadTmpl at hf
  cases h1 : (effAddr L g t sp base a.addr.off >>= fun loc =>
      elemAcc loc (a.elem.width / 8) a.regs.length t.sub) with
  | error f => simp only [h1, Fires] at hf; exact .inr ⟨f, by rw [hf.1]⟩
  | ok acc =>
    simp only [h1, hnc, Bool.false_eq_true, ↓reduceIte, Fires] at hf
    obtain ⟨bs, -, he, -⟩ := hf; exact .inl ⟨acc, bs, by rw [he]⟩

private theorem fires_mem_store_wrOrUb {L : Launch} {g pc : Nat} {a : MemAccess} {t : TState}
    {e : Event} {o : Option TState} (hk : a.kind = .store)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e o) :
    (∃ acc bs, e.kind = .wr acc bs) ∨ ∃ f, e.kind = .ub f := by
  have hcls := fires_eventClass hf
  simp only [opEventClass, hk] at hcls
  cases hkind : e.kind <;> simp [EventInClass, hkind] at hcls
  · exact .inl ⟨_, _, rfl⟩
  · exact .inr ⟨_, rfl⟩

private theorem tcTmpl_ld_shape {L : Launch} {g ta : Nat} {ds : List Nat} {sh : TcShape}
    {t : TState} :
    (∃ a n k, tcTmpl L g t (.tcLd ds ta sh none) = .tcLd a n sh k) ∨
    ∃ f, tcTmpl L g t (.tcLd ds ta sh none) = .ub f := by
  cases sh <;> simp only [tcTmpl, ofExec, bind, Except.bind, pure, Except.pure] <;>
    (split_ifs <;> try (exact .inr ⟨_, rfl⟩)) <;>
    (cases readBits L g t 32 (.reg ta) with
     | error _ => exact .inr ⟨_, rfl⟩
     | ok a => dsimp only; split_ifs <;> first | exact .inl ⟨_, _, _, rfl⟩ | exact .inr ⟨_, rfl⟩)

private theorem fires_tcLd_orUb {L : Launch} {g pc ta : Nat} {ds : List Nat} {sh : TcShape}
    {t : TState} {e : Event} {o : Option TState}
    (hw : Assumptions.all.any (·.tcLdWait t.pc) = false ∨ t.sub = 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcLd ds ta sh none)) e o) :
    tcLdOrUb e := by
  have hbody := tcTmpl_ld_shape (L := L) (g := g) (ta := ta) (ds := ds) (sh := sh) (t := t)
  simp only [eventTmpl, tcLdTmpl] at hf
  split at hf
  · rename_i hwt
    rcases hw with hfalse | hsub0
    · rw [hfalse] at hwt; cases hwt
    · simp only [hsub0, ↓reduceIte] at hf
      rcases hbody with ⟨a, n, k, h⟩ | ⟨f, h⟩
      · rw [h] at hf; simp only [Tmpl.thenWaitLd, Fires] at hf
        obtain ⟨vals, -, he, -⟩ := hf; exact .inl ⟨a, vals, sh, by rw [he]⟩
      · rw [h] at hf; simp only [Tmpl.thenWaitLd, Fires] at hf
        exact .inr ⟨f, by rw [hf.1]⟩
  · rcases hbody with ⟨a, n, k, h⟩ | ⟨f, h⟩
    · rw [h] at hf; obtain ⟨vals, -, he, -⟩ := hf; exact .inl ⟨a, vals, sh, by rw [he]⟩
    · rw [h] at hf; exact .inr ⟨f, by rw [hf.1]⟩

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

private theorem fires_tcSt_orUb {L : Launch} {g pc ta : Nat} {ss : List Opnd} {sh : TcShape}
    {t : TState} {e : Event} {o : Option TState} (hb : L.block % 32 = 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcSt ta ss sh)) e o) :
    if Assumptions.all.any (·.tcStWaitLd t.pc) && t.sub == 0 then e.kind = .tc .waitLd
    else (∃ a vals sh', e.kind = .tc (.st a vals sh')) ∨ ∃ f, e.kind = .ub f := by
  have hbody := tcTmpl_st_shape (L := L) (g := g) (ta := ta) (ss := ss) (sh := sh) (t := t)
  simp only [eventTmpl, tcStTmpl] at hf
  split at hf
  · rename_i hwt
    split at hf
    · rename_i hsub0
      simp only [hwt, hsub0, beq_self_eq_true, Bool.and_self, ↓reduceIte, Fires] at hf ⊢
      rw [hf.1]
    · rename_i hsubne
      have hbeq : (t.sub == 0) = false := beq_false_of_ne hsubne
      simp only [hwt, hbeq, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have hbody' := tcTmpl_st_shape (L := L) (g := g) (ta := ta) (ss := ss) (sh := sh)
        (t := { t with sub := 0 })
      rcases hbody' with ⟨a, vals, h⟩ | ⟨f, h⟩
      · rw [h] at hf; exact .inl ⟨a, vals, sh, by rw [hf.1]⟩
      · rw [h] at hf; exact .inr ⟨f, by rw [hf.1]⟩
  · rename_i hwn
    have hwf : Assumptions.all.any (·.tcStWaitLd t.pc) = false := Bool.eq_false_iff.mpr hwn
    simp only [hwf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rcases hbody with ⟨a, vals, h⟩ | ⟨f, h⟩
    · rw [h] at hf; exact .inl ⟨a, vals, sh, by rw [hf.1]⟩
    · rw [h] at hf; exact .inr ⟨f, by rw [hf.1]⟩

private theorem fires_tcWaitSt_orUb {L : Launch} {g pc : Nat} {t : TState} {e : Event}
    {o : Option TState} (hf : Fires pc (eventTmpl Assumptions.all L g t .tcWaitSt) e o) :
    e.kind = .tc .waitSt ∨ ∃ f, e.kind = .ub f := by
  simp only [eventTmpl, tcTmpl, ofExec, bind, Except.bind, pure, Except.pure] at hf
  split_ifs at hf with hb
  · exact .inl (by rw [hf.1])
  · exact .inr ⟨_, by rw [hf.1]⟩

/-! ## 4. Event-shape theorem (`Control.shape`) -/

private def bldInstr (b : Bool) (c : Fin 16) : Instr :=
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

private theorem bldInstr_code (b : Bool) (c : Fin 16) :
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

private theorem bldInstr_isLoad (b : Bool) (c : Fin 16) :
    match bldInstr b c with
    | ⟨none, .mem a⟩ =>
      a.kind = .load ∧ a.nc = false ∧ a.rule = some .threadAccess ∧
      a.locSpace? = some .shared ∧ a.sem = .weak ∧
      (∃ br bw, a.addr.base = .reg br bw)
    | _ => False := by
  cases b <;> fin_cases c <;> exact ⟨rfl, rfl, rfl, rfl, rfl, _, _, rfl⟩

private def sldInstr (r : Rd) (c : Fin 4) : Instr :=
  match r, c.val with
  | .first, 0 => Shard4.instr_tc_15 | .first, 1 => Shard4.instr_tc_16
  | .first, 2 => Shard4.instr_tc_17 | .first, _ => Shard4.instr_tc_18
  | .bias, 0 => Shard4.instr_tc_25 | .bias, 1 => Shard4.instr_tc_26
  | .bias, 2 => Shard4.instr_tc_27 | .bias, _ => Shard4.instr_tc_28
  | .plain, 0 => Shard5.instr_tc_35 | .plain, 1 => Shard5.instr_tc_36
  | .plain, 2 => Shard5.instr_tc_37 | .plain, _ => Shard5.instr_tc_38

private theorem sldInstr_code (r : Rd) (c : Fin 4) :
    kernel.code[(Site.sld r c).pc]? = some (sldInstr r c) := by
  cases r <;> fin_cases c
  · exact Shard4.code_tc_15
  · exact Shard4.code_tc_16
  · exact Shard4.code_tc_17
  · exact Shard4.code_tc_18
  · exact Shard4.code_tc_25
  · exact Shard4.code_tc_26
  · exact Shard4.code_tc_27
  · exact Shard4.code_tc_28
  · exact Shard5.code_tc_35
  · exact Shard5.code_tc_36
  · exact Shard5.code_tc_37
  · exact Shard5.code_tc_38

private theorem tcLdWait_first_bias (r : Rd) (c : Fin 4) (hr : r ≠ .plain) :
    Assumptions.all.any (·.tcLdWait (Site.sld r c).pc) = false := by
  rw [Assumptions.all_tcLdWait]
  cases r with
  | plain => exact absurd rfl hr
  | first => fin_cases c <;> decide
  | bias => fin_cases c <;> decide

private theorem tcLdWait_plain (c : Fin 4) :
    Assumptions.all.any (·.tcLdWait (Site.sld .plain c).pc) = true := by
  rw [Assumptions.all_tcLdWait]
  fin_cases c <;> kernel_rfl

private def pstInstr (r : Rd) (q : Fin 4) : Instr :=
  match r, q.val with
  | .first, 0 => Shard4.instr_tc_19 | .first, 1 => Shard4.instr_tc_20
  | .first, 2 => Shard4.instr_tc_21 | .first, _ => Shard4.instr_tc_23
  | .bias, 0 => Shard5.instr_tc_29 | .bias, 1 => Shard5.instr_tc_30
  | .bias, 2 => Shard5.instr_tc_31 | .bias, _ => Shard5.instr_tc_33
  | .plain, 0 => Shard5.instr_tc_39 | .plain, 1 => Shard5.instr_tc_40
  | .plain, 2 => Shard5.instr_tc_41 | .plain, _ => Shard5.instr_tc_43

private theorem pstInstr_code (r : Rd) (q : Fin 4) :
    kernel.code[(Site.pst r q).pc]? = some (pstInstr r q) := by
  cases r <;> fin_cases q
  · exact Shard4.code_tc_19
  · exact Shard4.code_tc_20
  · exact Shard4.code_tc_21
  · exact Shard4.code_tc_23
  · exact Shard5.code_tc_29
  · exact Shard5.code_tc_30
  · exact Shard5.code_tc_31
  · exact Shard5.code_tc_33
  · exact Shard5.code_tc_39
  · exact Shard5.code_tc_40
  · exact Shard5.code_tc_41
  · exact Shard5.code_tc_43

private theorem tcStWaitLd_pst (r : Rd) (q : Fin 4) :
    Assumptions.all.any (·.tcStWaitLd (Site.pst r q).pc) = (Site.pst r q).delayed := by
  rw [Assumptions.all_tcStWaitLd]
  cases r <;> fin_cases q <;> decide

private theorem shape_mbarWait {p : Params} {L : Launch} {m : Mem0} {g pc pr base par off : Nat}
    {pw : BitVec 64} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hp : Pre p L m) (hoff : off < 1000) (h8 : off % 8 = 0)
    (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨none, .mbarWait pr base 0 (.reg par) true .cta⟩)
    (hb : t.regs base = some (sbSi L g (off : Int)))
    (hpw : t.regs par = some (w32 pw))
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ ok, e.kind = .wait (bl L g off) ((truncBits 32 pw).toNat % 2) ok true .cta := by
  have hloc : mbarLoc L g t base 0 = .ok (bl L g off) := by
    have h1 := sbSi_val (g := g) hp (n := (off : Int)) (by omega) (by omega)
    have hr : t.regs base = some (b32 (L.sharedBase + (stS L g + off))) := by
      simpa [sbSi, h1, b32] using hb
    simpa using loc_bl hp (r := base) (n := off) (off := 0) (by decide) (by omega) (by omega) hr
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl, tmaTmpl, hloc, readBits_w32 hpw, widenMbarScope, bind, Except.bind, pure,
    Except.pure, ofExec] at hf
  obtain ⟨ok, he, -⟩ := hf
  exact ⟨ok, by rw [he]⟩

private theorem shape_mbarArrive {p : Params} {L : Launch} {m : Mem0} {g pc base cnt : Nat}
    {off : Int} {st : Option Nat} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hp : Pre p L m) (h0 : 0 ≤ off) (hoff : off.toNat < 1000) (h8 : off.toNat % 8 = 0)
    (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨none, .mbarArrive base off (.imm 0) (.reg cnt) false true
      .cta st⟩)
    (hb : t.regs base = some (w32 (sbS L g)))
    (hcnt : t.regs cnt = some (w32 (i32 1)))
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    e.kind = .arrive (bl L g off.toNat) 0 1 true .cta := by
  have hloc : mbarLoc L g t base off = .ok (bl L g off.toNat) := by
    have hr : t.regs base = some (b32 (L.sharedBase + (stS L g + 0))) := by
      simpa [w32, sbS_val hp, b32] using hb
    simpa using loc_bl hp (r := base) (n := 0) (off := off) h0 (by omega) (by omega) hr
  have hrc : readBits L g t 32 (.reg cnt) = .ok (BitVec.ofNat 64 1) := by
    simpa [i32, truncBits] using readBits_w32 (L := L) (g := g) hcnt
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl, tmaTmpl, hloc, hrc, widenMbarScope, bind, Except.bind, pure, Except.pure,
    ofExec] at hf
  rw [hf.1]
  rfl

private theorem shape_barArrive_nb {p : Params} {L : Launch} {m : Mem0} {g pc : Nat}
    {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hp : Pre p L m) (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨none, .barArrive (.reg 5127) (.imm 64) true⟩)
    (hnb : t.regs 5127 = some (w32 (nbW L g)))
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    e.kind = .bar (nbW L g).toNat (some 64) .arrive := by
  have hlt := nbW_lt (g := g) hp
  have htval := nbW_tval (g := g) hp
  obtain ⟨he, -⟩ := site_bar_arrive hc hcode (readBits_w32 hnb) (by omega)
    (readBits_imm (n := 64) (by decide)) (by decide) (by decide) hf
  rw [he]; simp [htval, hp.block]

private theorem shape_shfl_site {p : Params} {L : Launch} {m : Mem0} {g pc dreg areg : Nat}
    {mode : ShflMode} {bop cop : Opnd} {av bv cv : BitVec 64}
    {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hp : Pre p L m) (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨none, .warp ⟨.shfl mode, some (.int .b 32),
      [some dreg], [.reg areg, bop, cop], some (.imm (-1))⟩⟩)
    (ha : t.regs areg = some (w32 av))
    (hb : readBits L g t 32 bop = .ok bv) (hcv : readBits L g t 32 cop = .ok cv)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ r ok, e.kind = .shfl mode (w32 av) bv.toNat cv.toNat r ok := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hm : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
    pcc_close [readBits, truncBits, pure, Except.pure]
  have hva : readValue L g t 32 (.reg areg) = .ok (w32 av) := by
    simp [readValue, readReg, ha, pure, Except.pure]
  obtain ⟨r, ok, he, -⟩ := site_shfl (p := none) hc hcode hm (by decide) hb32 hva rfl hb hcv hf
  exact ⟨r, ok, by rw [he]⟩

private theorem shape_elect_site {p : Params} {L : Launch} {m : Mem0} {g pc dreg preg : Nat}
    {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (_hp : Pre p L m) (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨none, .warp ⟨.elect, none, [some dreg, some preg], [],
      some (.imm (-1))⟩⟩)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    (∃ inst ld, e.pc = pc ∧ e.kind = .elect (2 ^ 32 - 1) inst ld) ∨ ∃ f, e.kind = .ub f := by
  have hm : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
    pcc_close [readBits, truncBits, pure, Except.pure]
  have hmem : electMember (BitVec.ofNat 64 (2 ^ 32 - 1)).toNat (laneOf L g) := by
    have hlt : laneOf L g < 32 := Nat.mod_lt _ (by decide)
    generalize laneOf L g = l at hlt ⊢
    interval_cases l <;> decide
  obtain ⟨inst, ld, he, -⟩ := site_elect hc hcode hm hmem hf
  exact .inl ⟨inst, ld, by rw [he], by rw [he]; rfl⟩

private theorem shape_warpBar_site {p : Params} {L : Launch} {m : Mem0} {g pc : Nat}
    {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (_hp : Pre p L m) (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨none, .warp ⟨.barWarp, none, [], [], some (.imm (-1))⟩⟩)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    (∃ inst, e.kind = .warpBar 4294967295 inst) ∨ ∃ f, e.kind = .ub f := by
  have hm : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
    pcc_close [readBits, truncBits, pure, Except.pure]
  have hmem : electMember (BitVec.ofNat 64 (2 ^ 32 - 1)).toNat (laneOf L g) := by
    have hlt : laneOf L g < 32 := Nat.mod_lt _ (by decide)
    generalize laneOf L g = l at hlt ⊢
    interval_cases l <;> decide
  obtain ⟨inst, he, -⟩ := site_warp_bar hc hcode hm hmem hf
  exact .inl ⟨inst, by rw [he]; rfl⟩

/-! ## 5. Control `stepAt`: frame helpers, parameter lemmas, and continuation combinators -/

private theorem execLocalA_core {L : Launch} {g : Nat} {t : TState} {op : Op}
    (hpc : t.pc ∉ Assumptions.swExp2Sites) (hop : Assumptions.coreOp op = true) :
    execLocalA Assumptions.all L g t op = execLocal L g t op := by
  rw [Assumptions.execLocalA_all_eq_numeric, Assumptions.execLocalA_eq_nil hpc hop]
  simp [execLocalA, execLocalRule]

private theorem execInstr_core_eq {L : Launch} {g : Nat} {ins : Instr} {t : TState}
    (hpc : t.pc ∉ Assumptions.swExp2Sites) (hop : Assumptions.coreOp ins.op = true) :
    execInstr Assumptions.all L g ins t = execInstr [] L g ins t := by
  unfold execInstr
  cases t.fault with
  | some _ => rfl
  | none =>
    cases guardHolds t ins.guard with
    | error _ => rfl
    | ok b =>
      cases b
      · rfl
      · by_cases hloc : ins.op.isLocal = true
        · simp only [hloc, ↓reduceIte]
          rw [execLocalA_core hpc hop]
          simp [execLocalA, execLocalRule]
        · simp only [hloc, Bool.false_eq_true, ↓reduceIte]

private theorem execPath_core_eq {L : Launch} {g : Nat} {path : List (Nat × Instr)} {t : TState}
    (hcore : path.all (fun p =>
      !(Assumptions.swExp2Sites.contains p.1) && Assumptions.coreOp p.2.op) = true) :
    execPath Assumptions.all L g path t = execPath [] L g path t := by
  induction path generalizing t with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hcore
    obtain ⟨⟨hns, hop⟩, htl⟩ := hcore
    simp only [execPath]
    split
    · rename_i hpc
      have hnot : t.pc ∉ Assumptions.swExp2Sites := by
        rw [hpc]; intro hm; rw [List.contains_iff_mem.mpr hm] at hns; cases hns
      rw [execInstr_core_eq hnot hop]
      cases execInstr [] L g hd.2 t with
      | none => rfl
      | some u => exact ih htl
    · rfl

private theorem checkCodeTable_drop_take {path : List (Nat × Instr)} (k n : Nat)
    (h : checkCodeTable kernel path) : checkCodeTable kernel ((path.drop k).take n) := by
  have hmem : ∀ l : List (Nat × Instr), checkCodeTable kernel l →
      ∀ p ∈ l, kernel.code[p.1]? = some p.2 := by
    intro l
    induction l with
    | nil => intro _ p hp; cases hp
    | cons hd tl ih =>
      intro hc p hp
      simp only [checkCodeTable, List.map_cons, List.cons.injEq] at hc
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hc.1
      · exact ih hc.2 p hp'
  have hof : ∀ l : List (Nat × Instr), (∀ p ∈ l, kernel.code[p.1]? = some p.2) →
      checkCodeTable kernel l := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons hd tl ih =>
      intro hm
      simp only [checkCodeTable, List.map_cons, List.cons.injEq]
      exact ⟨hm hd (by simp), ih fun p hp => hm p (List.mem_cons_of_mem _ hp)⟩
  exact hof _ fun p hp => hmem path h p (List.mem_of_mem_drop (List.mem_of_mem_take hp))

private theorem execInstr_selp_bits {L : Launch} {g d p w : Nat} {ik : IType} {a b : Opnd}
    {pc : Nat} {regs : Nat → Option Value} {cf : Option Bool} {c : Bool} {xa xb : BitVec 64}
    (hl : (Op.int ⟨.selp, .int ik w, false, [some d], [a, b, .reg p]⟩).isLocal = true)
    (hr : regs p = some (.pred c))
    (ha : readValue L g { pc := pc, regs := regs, cf := cf } w a = .ok (.bits w xa))
    (hb : readValue L g { pc := pc, regs := regs, cf := cf } w b = .ok (.bits w xb))
    (hw : (Value.bits w xa).bytes = w / 8) (hwb : (Value.bits w xb).bytes = w / 8) :
    execInstr [] L g ⟨none, .int ⟨.selp, .int ik w, false, [some d], [a, b, .reg p]⟩⟩
        { pc := pc, regs := regs, cf := cf } =
      some (TState.mk (pc + 1)
        (Function.update regs d (some (.bits w (if c then xa else xb)))) cf 0 [] none) := by
  have hrule : (Op.int ⟨.selp, .int ik w, false, [some d], [a, b, .reg p]⟩).rule =
      some .threadMove := rfl
  simp only [execInstr, guardHolds, hl, ↓reduceIte, execLocalA, execLocalRule,
    List.findSome?_nil, execLocal, hrule, execMove, bind, Except.bind, pure, Except.pure,
    readReg, hr, DType.width, PTX.next, setReg]
  cases c <;> simp [ha, hb, hw, hwb]

local macro "pcc_sm_step" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    first
    | pcc_unroll_step [$ts,*]
    | (apply PTX.V5.Cert.execPath_step
       (on_goal 1 => first
         | rfl
         | (simp only [PTX.next, PTX.skip, PTX.setReg, $ts,*]; try rfl)
         | omega)
       (on_goal 1 =>
         apply execInstr_selp_bits rfl
         · pcc_read_eval [$ts,*]
         · simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Core.b32, PTX.V5.Core.b64,
             PTX.V5.Tactics.reduceToRegs, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Tactics.reduceToRegsSym, PTX.V5.Tactics.reduceToRegsOverSym,
             bind, Except.bind, pure, Except.pure, Function.update, $ts,*]; rfl
         · simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Core.b32, PTX.V5.Core.b64,
             PTX.V5.Tactics.reduceToRegs, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Tactics.reduceToRegsSym, PTX.V5.Tactics.reduceToRegsOverSym,
             bind, Except.bind, pure, Except.pure, Function.update, $ts,*]; rfl
         · rfl
         · rfl))))

local macro "pcc_sm" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try dsimp only at *
    try rw [execPath_core_eq (by decide +kernel)]
    try (conv_lhs => arg 4; simp only [List.drop, List.take, List.append, $ts,*])
    try (conv_lhs => arg 5; simp only [PTX.next, setReg, mbarStateDest, Site.pc, Rd.pc,
      Fin.val_zero, Fin.val_one, Fin.val_two, Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd])
    try rw [PTX.V5.Cert.init_tstate_toRegs]
    try pcc_over_init
    (repeat pcc_sm_step [PTX.next, setReg, w32, Function.update, $ts,*])
    try rfl))

private theorem kernelName : kernel.name =
    "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
    ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16\
    gmemalign16o1i64div8_0" := rfl

private theorem param_at {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m)
    (i val : Nat) (s : String) (hs : param i = s) (hm : (i, val) ∈ p.scalarWords) :
    L.params s = some val := by
  rw [← hs]; exact (hp.values (i, val) hm).2

private theorem dec12 : toString (12 : Nat) = "12" := by
  rw [Nat.toString_eq_repr, Nat.repr_eq_repr_append_repr (by decide)]
  simp only [show (12 / 10 : Nat) = 1 by decide, show (12 % 10 : Nat) = 2 by decide,
    Nat.repr_of_lt (n := 1) (by decide), Nat.repr_of_lt (n := 2) (by decide),
    Nat.digitChar_eq_one.mpr rfl, Nat.digitChar_eq_two.mpr rfl]; rfl

private theorem dec14 : toString (14 : Nat) = "14" := by
  rw [Nat.toString_eq_repr, Nat.repr_eq_repr_append_repr (by decide)]
  simp only [show (14 / 10 : Nat) = 1 by decide, show (14 % 10 : Nat) = 4 by decide,
    Nat.repr_of_lt (n := 1) (by decide), Nat.repr_of_lt (n := 4) (by decide),
    Nat.digitChar_eq_one.mpr rfl, Nat.digitChar_eq_four.mpr rfl]; rfl

private theorem dec17 : toString (17 : Nat) = "17" := by
  rw [Nat.toString_eq_repr, Nat.repr_eq_repr_append_repr (by decide)]
  simp only [show (17 / 10 : Nat) = 1 by decide, show (17 % 10 : Nat) = 7 by decide,
    Nat.repr_of_lt (n := 1) (by decide), Nat.repr_of_lt (n := 7) (by decide),
    Nat.digitChar_eq_one.mpr rfl, Nat.digitChar_eq_seven.mpr rfl]; rfl

private theorem dec19 : toString (19 : Nat) = "19" := by
  rw [Nat.toString_eq_repr, Nat.repr_eq_repr_append_repr (by decide)]
  simp only [show (19 / 10 : Nat) = 1 by decide, show (19 % 10 : Nat) = 9 by decide,
    Nat.repr_of_lt (n := 1) (by decide), Nat.repr_of_lt (n := 9) (by decide),
    Nat.digitChar_eq_one.mpr rfl, Nat.digitChar_eq_nine.mpr rfl]; rfl

private theorem dec22 : toString (22 : Nat) = "22" := by
  rw [Nat.toString_eq_repr, Nat.repr_eq_repr_append_repr (by decide)]
  simp only [show (22 / 10 : Nat) = 2 by decide, show (22 % 10 : Nat) = 2 by decide,
    Nat.repr_of_lt (n := 2) (by decide), Nat.digitChar_eq_two.mpr rfl]; rfl

private theorem param12_eq {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16\
      gmemalign16o1i64div8_0_param_12" = some p.scaleLog2Bits :=
  param_at hp 12 p.scaleLog2Bits _ (by rw [param, kernelName, dec12]; rfl)
    (by simp [Params.scalarWords])

private theorem param14_eq {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16\
      gmemalign16o1i64div8_0_param_14" = some p.invScaleBits :=
  param_at hp 14 p.invScaleBits _ (by rw [param, kernelName, dec14]; rfl)
    (by simp [Params.scalarWords])

private theorem param17_eq {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16\
      gmemalign16o1i64div8_0_param_17" = some p.heads :=
  param_at hp 17 p.heads _ (by rw [param, kernelName, dec17]; rfl)
    (by simp [Params.scalarWords])

private theorem param19_eq {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16\
      gmemalign16o1i64div8_0_param_19" = some p.batch :=
  param_at hp 19 p.batch _ (by rw [param, kernelName, dec19]; rfl)
    (by simp [Params.scalarWords])

private theorem param22_eq {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16\
      gmemalign16o1i64div8_0_param_22" = some 800 :=
  param_at hp 22 800 _ (by rw [param, kernelName, dec22]; rfl)
    (by simp [Params.scalarWords])

/-- Control register keep-lists for frame preservation across local stretches. -/
private def kStart : List Nat :=
  [1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]

private def kStage : List Nat :=
  [481, 482, 2772, 2774, 2769, 2771, 2784, 2788, 2789, 5127] ++
  (List.range 14).map (fun i => 2794 + 4 * i)

private def kTile : List Nat :=
  [1223, 1224, 1225, 1226, 1228, 1229, 2868, 2767, 2768, 2770, 2913, 2978,
   3075, 3077, 3078, 7132]

private def kP1 : List Nat :=
  [7896, 3217, 3223, 3224, 3225, 3226, 3927, 3946, 3947, 3948, 3949]

private def kP1All : List Nat := [1215, 441, 1226, 1229] ++ kStart ++ kP1

private def kBias : List Nat :=
  [631, 632, 1359, 1361, 3964, 3965, 3970, 3971, 3972, 3973, 3976, 3977,
   4037, 4170, 4235, 4237, 4238, 634, 637, 4571, 4821, 4822, 4823, 4824,
   5097, 5098, 5117, 5118, 5119, 7248, 7249, 7250, 7253, 7258, 7132, 7896] ++
  (List.range 14).map (fun i => 3982 + 4 * i)

private def kPlain : List Nat :=
  [5126, 5176, 5177, 5180, 5181, 5182, 5183, 5184, 5185, 5187, 7133, 8692,
   5518, 5781, 5800, 5801, 5802, 7253, 7254, 7258]

private def kFirstAll : List Nat := [1215, 441] ++ kStart ++ kStage ++ kTile ++ kP1
private def kBiasAll : List Nat := [1215, 441, 5127, 1226, 1229] ++ kStart ++ kBias
private def kPlainAll : List Nat := [1215, 441, 5127] ++ kStart ++ kPlain

private theorem startRegs_frame {p : Params} {L : Launch} {g : Nat} {t t' : TState}
    (h : StartRegs p L g t) (heq : ∀ r ∈ kStart, t'.regs r = t.regs r) :
    StartRegs p L g t' := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  simp only [StartRegs, rStart_eq] at *
  refine ⟨(heq _ (by simp [kStart])).trans h0, (heq _ (by simp [kStart])).trans h1,
    (heq _ (by simp [kStart])).trans h2, (heq _ (by simp [kStart])).trans h3,
    (heq _ (by simp [kStart])).trans h4, (heq _ (by simp [kStart])).trans h5,
    (heq _ (by simp [kStart])).trans h6, (heq _ (by simp [kStart])).trans h7,
    (heq _ (by simp [kStart])).trans h8, (heq _ (by simp [kStart])).trans h9,
    (heq _ (by simp [kStart])).trans h10, (heq _ (by simp [kStart])).trans h11⟩

private theorem stageRegs_frame {L : Launch} {g : Nat} {t t' : TState}
    (h : StageRegs L g t) (heq : ∀ r ∈ kStage, t'.regs r = t.regs r) :
    StageRegs L g t' := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  simp only [StageRegs, rS4_eq] at *
  refine ⟨(heq _ (by simp [kStage])).trans h0, (heq _ (by simp [kStage])).trans h1,
    (heq _ (by simp [kStage])).trans h2, (heq _ (by simp [kStage])).trans h3,
    (heq _ (by simp [kStage])).trans h4, (heq _ (by simp [kStage])).trans h5,
    (heq _ (by simp [kStage])).trans h6, (heq _ (by simp [kStage])).trans h7,
    (heq _ (by simp [kStage])).trans h8, (heq _ (by simp [kStage])).trans h9, fun i => ?_⟩
  have hi := h10 i
  rw [rBiasAddr1_eq] at hi ⊢
  exact (heq _ (by
    simp only [kStage, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inr ⟨i.val, i.isLt, rfl⟩)).trans hi

private theorem tileRegs_frame {p : Params} {L : Launch} {g pc pc' : Nat} {v : V} {t t' : TState}
    (h : TileRegs p L g v pc t)
    (hgap : ∀ d ∈ [3424, 3445, 3480, 3582, 3589, 3592], d < pc' → d < pc)
    (heq : ∀ r ∈ kTile, t'.regs r = t.regs r)
    (h90 : pc' = 3590 → pc = 3590 := by
      first | exact id | decide | (intro h; simp_all [Site.pc, Rd.pc]) | omega) :
    TileRegs p L g v pc' t' := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  simp only [TileRegs, rS4b_eq] at *
  refine ⟨(heq _ (by simp [kTile])).trans h0, (heq _ (by simp [kTile])).trans h1,
    (heq _ (by simp [kTile])).trans h2, (heq _ (by simp [kTile])).trans h3,
    (heq _ (by simp [kTile])).trans h4, (heq _ (by simp [kTile])).trans h5,
    (heq _ (by simp [kTile])).trans h6, (heq _ (by simp [kTile])).trans h7,
    fun hlt => ⟨(heq _ (by simp [kTile])).trans (h8 (hgap 3424 (by simp) hlt)).1,
      (heq _ (by simp [kTile])).trans (h8 (hgap 3424 (by simp) hlt)).2⟩,
    fun hlt => (heq _ (by simp [kTile])).trans (h9 (hgap 3445 (by simp) hlt)),
    fun hlt => (heq _ (by simp [kTile])).trans (h10 (hgap 3480 (by simp) hlt)),
    fun hlt => (heq _ (by simp [kTile])).trans (h11 (hgap 3582 (by simp) hlt)),
    fun hlt => ⟨(heq _ (by simp [kTile])).trans (h12 (h90 hlt)).1,
      (heq _ (by simp [kTile])).trans (h12 (h90 hlt)).2⟩,
    fun hlt => (heq _ (by simp [kTile])).trans (h13 (hgap 3592 (by simp) hlt))⟩

private theorem p1Regs_frame {p : Params} {L : Launch} {g pc pc' : Nat} {t t' : TState}
    (h : P1Regs p L g pc t)
    (hgap : ∀ d ∈ [4846, 4866, 4873], d < pc' → d < pc)
    (heq : ∀ r ∈ kP1, t'.regs r = t.regs r)
    (h67 : pc' = 4867 → pc = 4867 := by
      first | exact id | decide | (intro h; simp_all [Site.pc, Rd.pc]) | omega) :
    P1Regs p L g pc' t' := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  simp only [P1Regs, rS4b_eq] at *
  refine ⟨(heq _ (by simp [kP1])).trans h0, (heq _ (by simp [kP1])).trans h1,
    (heq _ (by simp [kP1])).trans h2, (heq _ (by simp [kP1])).trans h3,
    (heq _ (by simp [kP1])).trans h4, (heq _ (by simp [kP1])).trans h5,
    fun hlt => (heq _ (by simp [kP1])).trans (h6 (hgap 4846 (by simp) hlt)),
    fun hlt => ⟨(heq _ (by simp [kP1])).trans (h7 (h67 hlt)).1,
      (heq _ (by simp [kP1])).trans (h7 (h67 hlt)).2⟩,
    fun hlt => ⟨(heq _ (by simp [kP1])).trans (h8 (hgap 4873 (by simp) hlt)).1,
      (heq _ (by simp [kP1])).trans (h8 (hgap 4873 (by simp) hlt)).2⟩⟩

private theorem biasRegs_frame {p : Params} {L : Launch} {g pc pc' : Nat} {v : V} {t t' : TState}
    (h : BiasRegs p L g v pc t)
    (hgap : ∀ d ∈ [5180, 5188, 5270, 5277, 5535, 5681, 6307, 6531, 6551, 6557], d < pc' → d < pc)
    (heq : ∀ r ∈ kBias, t'.regs r = t.regs r)
    (h52 : pc' = 6552 → pc = 6552 := by
      first | exact id | decide | (intro h; simp_all [Site.pc, Rd.pc]) | omega)
    (h78 : pc' = 5278 → pc = 5278 := by
      first | exact id | decide | (intro h; simp_all [Site.pc, Rd.pc]) | omega) :
    BiasRegs p L g v pc' t' := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  simp only [BiasRegs, rS4b_eq, rS4c_eq, rS5_eq] at *
  refine ⟨(heq _ (by simp [kBias])).trans h0, (heq _ (by simp [kBias])).trans h1,
    (heq _ (by simp [kBias])).trans h2, (heq _ (by simp [kBias])).trans h3,
    (heq _ (by simp [kBias])).trans h4, (heq _ (by simp [kBias])).trans h5,
    (heq _ (by simp [kBias])).trans h6, (heq _ (by simp [kBias])).trans h7,
    (heq _ (by simp [kBias])).trans h8, (heq _ (by simp [kBias])).trans h9,
    (heq _ (by simp [kBias])).trans h10, (heq _ (by simp [kBias])).trans h11,
    (heq _ (by simp [kBias])).trans h12, (heq _ (by simp [kBias])).trans h13,
    (heq _ (by simp [kBias])).trans h14, (heq _ (by simp [kBias])).trans h15,
    (heq _ (by simp [kBias])).trans h16, (heq _ (by simp [kBias])).trans h17,
    (heq _ (by simp [kBias])).trans h18, fun i => ?_,
    fun hlt => (heq _ (by simp [kBias])).trans (h20 (hgap 5180 (by simp) hlt)),
    fun hlt => (heq _ (by simp [kBias])).trans (h21 (hgap 5188 (by simp) hlt)),
    fun hlt => (heq _ (by simp [kBias])).trans (h22 (hgap 5270 (by simp) hlt)),
    fun hlt => ⟨(heq _ (by simp [kBias])).trans (h23 (h78 hlt)).1,
      (heq _ (by simp [kBias])).trans (h23 (h78 hlt)).2⟩,
    fun hlt => (heq _ (by simp [kBias])).trans (h24 (hgap 5535 (by simp) hlt)),
    fun hlt => ⟨(heq _ (by simp [kBias])).trans (h25 (hgap 5681 (by simp) hlt)).1,
      (heq _ (by simp [kBias])).trans (h25 (hgap 5681 (by simp) hlt)).2⟩,
    fun hlt => ⟨(heq _ (by simp [kBias])).trans (h26 (hgap 6307 (by simp) hlt)).1,
      (heq _ (by simp [kBias])).trans (h26 (hgap 6307 (by simp) hlt)).2.1,
      (heq _ (by simp [kBias])).trans (h26 (hgap 6307 (by simp) hlt)).2.2.1,
      (heq _ (by simp [kBias])).trans (h26 (hgap 6307 (by simp) hlt)).2.2.2⟩,
    fun hlt => ⟨(heq _ (by simp [kBias])).trans (h27 (hgap 6531 (by simp) hlt)).1,
      (heq _ (by simp [kBias])).trans (h27 (hgap 6531 (by simp) hlt)).2⟩,
    fun hlt => ⟨(heq _ (by simp [kBias])).trans (h28 (h52 hlt)).1,
      (heq _ (by simp [kBias])).trans (h28 (h52 hlt)).2⟩,
    fun hlt => (heq _ (by simp [kBias])).trans (h29 (hgap 6557 (by simp) hlt))⟩
  have hi := h19 i
  rw [rBiasAddr2_eq] at hi ⊢
  exact (heq _ (by
    simp only [kBias, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inr ⟨i.val, i.isLt, rfl⟩)).trans hi

private theorem plainRegs_frame {p : Params} {L : Launch} {g pc pc' : Nat} {v : V} {t t' : TState}
    (h : PlainRegs p L g v pc t)
    (hgap : ∀ d ∈ [6889, 7436, 7456, 7462], d < pc' → d < pc)
    (heq : ∀ r ∈ kPlain, t'.regs r = t.regs r)
    (h57 : pc' = 7457 → pc = 7457 := by
      first | exact id | decide | (intro h; simp_all [Site.pc, Rd.pc]) | omega) :
    PlainRegs p L g v pc' t' := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18⟩
  simp only [PlainRegs, rS4c_eq, rS5_eq] at *
  refine ⟨(heq _ (by simp [kPlain])).trans h0, (heq _ (by simp [kPlain])).trans h1,
    (heq _ (by simp [kPlain])).trans h2, (heq _ (by simp [kPlain])).trans h3,
    (heq _ (by simp [kPlain])).trans h4, (heq _ (by simp [kPlain])).trans h5,
    (heq _ (by simp [kPlain])).trans h6, (heq _ (by simp [kPlain])).trans h7,
    (heq _ (by simp [kPlain])).trans h8, (heq _ (by simp [kPlain])).trans h9,
    (heq _ (by simp [kPlain])).trans h10, (heq _ (by simp [kPlain])).trans h11,
    (heq _ (by simp [kPlain])).trans h12, (heq _ (by simp [kPlain])).trans h13,
    (heq _ (by simp [kPlain])).trans h14,
    fun hlt => (heq _ (by simp [kPlain])).trans (h15 (hgap 6889 (by simp) hlt)),
    fun hlt => (heq _ (by simp [kPlain])).trans (h16 (hgap 7436 (by simp) hlt)),
    fun hlt => ⟨(heq _ (by simp [kPlain])).trans (h17 (h57 hlt)).1,
      (heq _ (by simp [kPlain])).trans (h17 (h57 hlt)).2⟩,
    fun hlt => (heq _ (by simp [kPlain])).trans (h18 (hgap 7462 (by simp) hlt))⟩

private theorem ctlSkip_good {p : Params} {L : Launch} {g basePc lo hi : Nat}
    {shard : List Instr} {keep : List Nat} {d' : D} {u : TState}
    (hslice : checkCodeSlice kernel basePc shard) (hle : basePc ≤ lo)
    (hchk : checkCtlSkip shard basePc lo hi keep = true)
    (hpc : u.pc = lo) (hf : u.fault = none) (hsub : u.sub = 0) (hacc : u.acc = [])
    (hcont : ∀ t1, t1.pc = hi → t1.fault = none → t1.sub = 0 → t1.acc = [] →
      (∀ r ∈ keep, t1.regs r = u.regs r) →
      ∃ t2, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t1 t2 ∧
        (code p L g).Good (some d') t2) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧
      (code p L g).Good (some d') t' := by
  have hlohi : lo ≤ hi := by
    have := (Bool.and_eq_true _ _).mp hchk |>.1
    exact of_decide_eq_true this
  obtain ⟨t1, hrtg, hres⟩ :=
    ctlSkip_shard hslice hle hchk (hi - u.pc) u (by omega) (by omega) rfl hf hsub hacc
  rcases hres with ⟨hpc1, hf1, hsub1, hacc1, hreg1⟩ | ⟨f, hub⟩
  · obtain ⟨t2, hrtg2, hg2⟩ := hcont t1 hpc1 hf1 hsub1 hacc1 hreg1
    exact ⟨t2, hrtg.trans hrtg2, hg2⟩
  · exact ⟨t1, hrtg, .inr ⟨f, hub⟩⟩

/-! ### General continuation firing lemmas -/

private theorem fires_mem_store_cont {L : Launch} {g pc base w : Nat} {sp : Space}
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

private theorem fires_mem_load_cont {L : Launch} {g pc base w : Nat} {sp : Space}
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

private theorem fires_tcWaitSt_cont {L : Launch} {g pc : Nat} {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t .tcWaitSt) e (some u)) :
    e = ⟨pc, .tc .waitSt⟩ ∧ u = PTX.next t := by
  simp only [eventTmpl, tcTmpl, ofExec, bind, Except.bind, pure, Except.pure] at hf
  by_cases hb : L.block % 32 = 0
  · simp only [hb, ↓reduceIte, Fires] at hf
    exact ⟨hf.1, Option.some.inj hf.2⟩
  · simp only [hb, ↓reduceIte, Fires] at hf; exact absurd hf.2 (by simp)

private theorem fires_tcSt_cont {L : Launch} {g pc ta : Nat} {ss : List Opnd} {sh : TcShape}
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

private theorem fires_tcLd_cont {L : Launch} {g pc ta : Nat} {ds : List Nat} {sh : TcShape}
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

private theorem setRegs_get_not_mem (t : TState) (ds : List Nat) (vs : List Value) (r : Nat)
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

private theorem setRegs_skel (t : TState) (ds : List Nat) (vs : List Value) :
    (setRegs t ds vs).pc = t.pc ∧ (setRegs t ds vs).fault = t.fault ∧
    (setRegs t ds vs).sub = t.sub ∧ (setRegs t ds vs).acc = t.acc := by
  induction ds generalizing t vs with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons d ds ih =>
    cases vs with
    | nil => exact ⟨rfl, rfl, rfl, rfl⟩
    | cons v vs => exact ih (setReg t d v) vs

private theorem stepTo {p : Params} {L : Launch} {g : Nat} {d d' : D} {e : Event} {u : TState}
    (hs : succ p L g d e = some (some d'))
    (hr : ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧
      (code p L g).Good (some d') t') :
    (succ p L g d e = some none ∨
      ∃ d' t', succ p L g d e = some (some d') ∧
        Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧
        (code p L g).Good (some d') t') ∨
    (succ p L g d e = none ∧ Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L)
      (g := g) u) :=
  let ⟨t', h1, h2⟩ := hr; .inl (.inr ⟨d', t', hs, h1, h2⟩)

private theorem fires_widen_ub {pc tpc : Nat} {f : Fault} {e : Event} {u : TState}
    (hf : Fires pc (widenMbarScope Assumptions.all tpc (.ub f)) e (some u)) : False := by
  unfold widenMbarScope at hf
  split_ifs at hf <;> (dsimp only [Fires] at hf; exact absurd hf.2 (by simp))

private theorem fires_mbarArrive_cont {L : Launch} {g pc base : Nat} {off : Int}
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

private theorem fires_barSyncN_cont {L : Launch} {g pc : Nat} {idOp nOp : Opnd} {al : Bool}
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

private theorem fires_barArrive_cont {L : Launch} {g pc : Nat} {idOp nOp : Opnd} {al : Bool}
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

private theorem fires_elect_cont {L : Launch} {g pc d p : Nat} {ty : Option DType} {mask : Opnd}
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

private theorem fires_shfl_cont {L : Launch} {g pc d : Nat} {mode : ShflMode}
    {s1 s2 s3 m : Opnd} {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.warp ⟨.shfl mode, some (.int .b 32), [some d], [s1, s2, s3], some m⟩)) e (some u)) :
    ∃ mode' val a b v ok, e = ⟨pc, .shfl mode' val a b v ok⟩ ∧
      u = PTX.next (setReg t d v) := by
  have hrule : WarpInstr.rule
      ⟨.shfl mode, some (.int .b 32), [some d], [s1, s2, s3], some m⟩ =
      some .threadShfl := rfl
  simp only [eventTmpl, warpTmpl, hrule, shflTmpl
    ] at hf
  cases h1 : readBits L g t 32 m with
  | error _ => rw [h1] at hf; dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
  | ok bm =>
    rw [h1] at hf
    cases h2 : readValue L g t 32 s1 with
    | error _ => rw [h2] at hf; dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
    | ok b1 =>
      rw [h2] at hf
      cases h3 : readBits L g t 32 s2 with
      | error _ => rw [h3] at hf; dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
      | ok b2 =>
        rw [h3] at hf
        cases h4 : readBits L g t 32 s3 with
        | error _ => rw [h4] at hf; dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
        | ok b3 =>
          rw [h4] at hf; dsimp only at hf
          split_ifs at hf
          · dsimp only [Fires] at hf; obtain ⟨v, ok, he, hu⟩ := hf
            exact ⟨mode, b1, _, _, v, ok, he, Option.some.inj hu⟩
          · dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
          · dsimp only [Fires] at hf; exact absurd hf.2 (by simp)

private theorem fires_shfl_pred_cont {L : Launch} {g pc d pr : Nat} {mode : ShflMode}
    {s1 s2 s3 m : Opnd} {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.warp ⟨.shfl mode, some (.int .b 32), [some d, some pr], [s1, s2, s3], some m⟩))
      e (some u)) :
    ∃ mode' val a b v ok, e = ⟨pc, .shfl mode' val a b v ok⟩ ∧
      u = PTX.next (setReg (setReg t d v) pr (.pred ok)) := by
  have hrule : WarpInstr.rule
      ⟨.shfl mode, some (.int .b 32), [some d, some pr], [s1, s2, s3], some m⟩ =
      some .threadShfl := rfl
  simp only [eventTmpl, warpTmpl, hrule, shflTmpl
    ] at hf
  cases h1 : readBits L g t 32 m with
  | error _ => rw [h1] at hf; dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
  | ok bm =>
    rw [h1] at hf
    cases h2 : readValue L g t 32 s1 with
    | error _ => rw [h2] at hf; dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
    | ok b1 =>
      rw [h2] at hf
      cases h3 : readBits L g t 32 s2 with
      | error _ => rw [h3] at hf; dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
      | ok b2 =>
        rw [h3] at hf
        cases h4 : readBits L g t 32 s3 with
        | error _ => rw [h4] at hf; dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
        | ok b3 =>
          rw [h4] at hf; dsimp only at hf
          split_ifs at hf
          · dsimp only [Fires] at hf; obtain ⟨v, ok, he, hu⟩ := hf
            exact ⟨mode, b1, _, _, v, ok, he, Option.some.inj hu⟩
          · dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
          · dsimp only [Fires] at hf; exact absurd hf.2 (by simp)

private theorem fires_vote_cont {L : Launch} {g pc d sr : Nat} {neg : Bool} {m : Opnd}
    {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.warp ⟨.vote .ballot neg, some (.int .b 32), [some d], [.reg sr], some m⟩)) e (some u)) :
    ∃ mask' neg' b, e = ⟨pc, .vote mask' neg' b⟩ ∧
      u = PTX.next (setReg t d (.bits 32 (BitVec.ofNat 64 b.toNat))) := by
  have hrule : WarpInstr.rule
      ⟨.vote .ballot neg, some (.int .b 32), [some d], [.reg sr], some m⟩ =
      some .threadVote := rfl
  simp only [eventTmpl, warpTmpl, hrule, voteTmpl
    ] at hf
  cases h1 : readBits L g t 32 m with
  | error _ => rw [h1] at hf; dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
  | ok bm =>
    rw [h1] at hf
    cases h2 : readPred L g t (.reg sr) with
    | error _ => rw [h2] at hf; dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
    | ok pv =>
      rw [h2] at hf; dsimp only at hf
      split_ifs at hf
      · dsimp only [Fires] at hf; obtain ⟨b, he, hu⟩ := hf
        exact ⟨_, _, b, he, Option.some.inj hu⟩
      · dsimp only [Fires] at hf; exact absurd hf.2 (by simp)

private theorem stepAt_of_tau {p : Params} {L : Launch} {g : Nat} {d : D} {ins : Instr}
    (hcode : kernel.code[d.site.pc]? = some ins) (hloc : ins.op.isLocal = false)
    (hgd : ins.guard = none)
    (hstep : ∀ {t e u}, AtD p L g d t → Inv d →
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e (some u) →
      (succ p L g d e = some none ∨
        ∃ d' t', succ p L g d e = some (some d') ∧
          Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧
          (code p L g).Good (some d') t') ∨
      (succ p L g d e = none ∧ Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L)
        (g := g) u)) :
    (code p L g).StepAt d where
  site _ := ⟨ins, hcode, hloc, hgd⟩
  step ins' hat hi hc hf := by
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    exact hstep hat hi hf

private theorem run_good {p : Params} {L : Launch} {g : Nat} {path : List (Nat × Instr)}
    {u : TState} {d' : D} (hc : checkCodeTable kernel path)
    (h : ∃ t', execPath Assumptions.all L g path u = some t' ∧ AtD p L g d' t' ∧ Inv d') :
    ∃ t'', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t'' ∧
      (code p L g).Good (some d') t'' :=
  let ⟨t', hx, ha, hi⟩ := h
  ⟨t', run_rtg (runPath_generic hc hx), .inl ⟨ha, hi⟩⟩

private theorem run_then {L : Launch} {g : Nat} {path : List (Nat × Instr)} {u t1 : TState}
    {P : TState → Prop} (hc : checkCodeTable kernel path)
    (hx : execPath Assumptions.all L g path u = some t1)
    (h : ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t1 t' ∧ P t') :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧ P t' :=
  let ⟨t', hr, hp⟩ := h
  ⟨t', (run_rtg (runPath_generic hc hx)).trans hr, hp⟩

private theorem execPath_append {L : Launch} {g : Nat} {p1 p2 : List (Nat × Instr)}
    {t t1 t2 : TState} (h1 : execPath Assumptions.all L g p1 t = some t1)
    (h2 : execPath Assumptions.all L g p2 t1 = some t2) :
    execPath Assumptions.all L g (p1 ++ p2) t = some t2 := by
  induction p1 generalizing t with
  | nil => simp only [execPath, Option.some.injEq] at h1; subst h1; exact h2
  | cons hd tl ih =>
    simp only [List.cons_append, execPath] at h1 ⊢
    split at h1
    · rename_i hpc
      simp only [hpc, ↓reduceIte]
      cases hs : execInstr Assumptions.all L g hd.2 t with
      | none => simp [hs] at h1
      | some u => simp only [hs, Option.bind_some] at h1 ⊢; exact ih h1
    · cases h1


private theorem inv_mk {s : Site} (v : V) (h : s.first = true) : Inv (D.mk' s v) := by
  unfold Inv
  split
  · rfl
  · exact Or.inl ⟨rfl, rfl, h⟩

private theorem stepAt_canon {p : Params} {L : Launch} {g : Nat} {d : D}
    (hc : Inv d → d = D.mk' d.site d.v) (h : (code p L g).StepAt (D.mk' d.site d.v)) :
    (code p L g).StepAt d := by
  by_cases hi : Inv d
  · rw [hc hi]; exact h
  · exact ⟨fun h' => absurd h' hi, fun _ _ h' => absurd h' hi⟩

private theorem canon_of_first {d : D} (hf : d.site.first = true) (hb : ∀ b c, d.site ≠ .bld b c)
    (hm : ∀ k acc, ¬ midOk d.site k acc) : Inv d → d = D.mk' d.site d.v := by
  rcases d with ⟨s, v, k, acc⟩
  intro hi
  unfold Inv at hi
  split at hi
  · rename_i b c heq; exact absurd heq (hb b c)
  · rcases hi with ⟨rfl, rfl, -⟩ | hmo
    · rfl
    · exact absurd hmo (hm k acc)

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Control

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Arith PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open Cert

noncomputable section
set_option maxRecDepth 8192

/-! ## 1. Data infrastructure: shard lookup, local-step frames, closed regions -/


/-! ## D1. Shard lookup over the softmax code (shards 3 to 6) -/

private def sAt (pc : Nat) : Option Instr :=
  if Shard6.basePc ≤ pc then shardInstr Shard6.shardCode Shard6.basePc pc
  else if Shard5.basePc ≤ pc then shardInstr Shard5.shardCode Shard5.basePc pc
  else if Shard4.basePc ≤ pc then shardInstr Shard4.shardCode Shard4.basePc pc
  else shardInstr Shard3.shardCode Shard3.basePc pc

private theorem sAt_kernel {pc : Nat} {ins : Instr} (h : sAt pc = some ins) :
    kernel.code[pc]? = some ins := by
  unfold sAt at h
  split_ifs at h
  · exact shard_code Shard6.shardCode_ok h
  · exact shard_code Shard5.shardCode_ok h
  · exact shard_code Shard4.shardCode_ok h
  · exact shard_code Shard3.shardCode_ok h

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
                  exact Control.rulesFrame_all a ha L g t ins.op u' hr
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
                    Control.execSwExp2_frame hmatch hex2
                  exact .inr (.inr ⟨hloc, hsw.1, _, hpos, hle31, hpc_u.trans hstop, hfr_u⟩)
          · simp only [hloc] at h; simp at h

/-! ## D3. Closed-region register preservation -/

private def inR (R : List (Nat × Nat)) (pc : Nat) : Bool :=
  R.any fun ab => decide (ab.1 ≤ pc) && decide (pc < ab.2)

private def stopAt (pc : Nat) : Bool :=
  match sAt pc with
  | some ⟨none, op⟩ => !op.isLocal
  | _ => false

private def okNext (R : List (Nat × Nat)) (pc : Nat) : Bool := inR R pc || stopAt pc

private def wfree (keep : List Nat) (pc : Nat) : Bool :=
  match sAt pc with
  | some ins => keep.all fun r => !(PTX.Proof.writesRegs ins.op).contains r
  | none => false

private def stepOk (R : List (Nat × Nat)) (keep : List Nat) (pc : Nat) : Bool :=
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

private def regionOk (R : List (Nat × Nat)) (keep : List Nat) : Bool :=
  R.all fun ab => (List.range (ab.2 - ab.1)).all fun k => stepOk R keep (ab.1 + k)

private theorem stepOk_of_inR {R : List (Nat × Nat)} {keep : List Nat} {pc : Nat}
    (hok : regionOk R keep = true) (h : inR R pc = true) : stepOk R keep pc = true := by
  simp only [inR, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ab, hab, h1, h2⟩ := h
  have := List.all_eq_true.mp (List.all_eq_true.mp hok ab hab) (pc - ab.1)
    (List.mem_range.mpr (by omega))
  rwa [show ab.1 + (pc - ab.1) = pc by omega] at this

private theorem not_tau_of_stopAt {L : Launch} {g : Nat} {a b : TState} (hs : stopAt a.pc = true)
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

private theorem rtg_keep {L : Launch} {g : Nat} {R : List (Nat × Nat)} {keep : List Nat}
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
    dstAt pc = Control.dstOfInstr ins := by
  have hc : Decoded.kernel.code[pc]? = some ins := sAt_kernel h
  cases ins with
  | mk gd op =>
    cases op <;> simp only [dstAt, Control.dstOfInstr, hc] <;> rfl

private def dst1Of (ins : Instr) : Nat :=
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

private def tcDstOf (ins : Instr) (i : Nat) : Nat :=
  match ins.op with
  | .tcLd ds .. => ds.getD i 0
  | _ => 0

private theorem tcDstAt_sAt {pc i : Nat} {ins : Instr} (h : sAt pc = some ins) :
    tcDstAt pc i = tcDstOf ins i := by
  have hc : Decoded.kernel.code[pc]? = some ins := sAt_kernel h
  cases ins with
  | mk gd op => cases op <;> simp only [tcDstAt, tcDstOf, hc]

/-- `dstAt` read through the shards (total: `0` off the shards). -/
private def dstS (pc : Nat) : Nat := ((sAt pc).map Control.dstOfInstr).getD 0

private def dst1S (pc : Nat) : Nat := ((sAt pc).map dst1Of).getD 0

private def tcDstS (pc i : Nat) : Nat := ((sAt pc).map (tcDstOf · i)).getD 0

private theorem dstAt_eq {pc : Nat} (h : (sAt pc).isSome = true) : dstAt pc = dstS pc := by
  cases hs : sAt pc with
  | none => rw [hs] at h; cases h
  | some ins => simp [dstS, hs, dstAt_sAt hs]

private theorem dst1At_eq {pc : Nat} (h : (sAt pc).isSome = true) : dst1At pc = dst1S pc := by
  cases hs : sAt pc with
  | none => rw [hs] at h; cases h
  | some ins => simp [dst1S, hs, dst1At_sAt hs]

private theorem tcDstAt_eq {pc i : Nat} (h : (sAt pc).isSome = true) :
    tcDstAt pc i = tcDstS pc i := by
  cases hs : sAt pc with
  | none => rw [hs] at h; cases h
  | some ins => simp [tcDstS, hs, tcDstAt_sAt hs]

/-! ## D5. The generic data step: a closed region preserving the data registers -/

private theorem dstep_keep {p : Params} {L : Launch} {g : Nat} {d : D}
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

private def pairPc (r : Rd) (c : Fin 4) (j : Fin 16) : Nat := (Site.sld r c).pc + 16 - j.val

private def kPairs (r : Rd) : List Nat :=
  (List.finRange 4).flatMap fun c => (List.finRange 16).map fun j => dstS (pairPc r c j)

private def halfPc (b : Bool) (c : Fin 16) (h : Fin 8) : Nat := (Site.bld b c).pc + 4 - h.val / 2

private def halfS (b : Bool) (c : Fin 16) (h : Fin 8) : Nat :=
  if h.val % 2 = 0 then dstS (halfPc b c h) else dst1S (halfPc b c h)

private def kHalves (b : Bool) : List Nat :=
  (List.finRange 16).flatMap fun c => (List.finRange 8).map fun h => halfS b c h

private def kNeg : List Nat := [dstS 4398]

private theorem pairPc_some (r : Rd) (c : Fin 4) (j : Fin 16) :
    (sAt (pairPc r c j)).isSome = true := by
  revert c j; cases r <;> decide +kernel

private theorem halfPc_some (b : Bool) (c : Fin 16) (h : Fin 8) :
    (sAt (halfPc b c h)).isSome = true := by
  revert c h; cases b <;> decide +kernel

private theorem rScorePair_eq (r : Rd) (c : Fin 4) (j : Fin 16) :
    rScorePair r c j = dstS (pairPc r c j) := dstAt_eq (pairPc_some r c j)

private theorem rBiasHalf_eq (b : Bool) (c : Fin 16) (h : Fin 8) :
    rBiasHalf b c h = halfS b c h := by
  unfold rBiasHalf halfS
  split
  · exact dstAt_eq (halfPc_some b c h)
  · exact dst1At_eq (halfPc_some b c h)

private theorem rNegScale_eq : rNegScale = dstS 4398 := dstAt_eq (by decide +kernel)

private theorem pairs_mem (r : Rd) (c : Fin 4) (j : Fin 16) : rScorePair r c j ∈ kPairs r := by
  rw [rScorePair_eq]
  exact List.mem_flatMap.mpr
    ⟨c, List.mem_finRange _, List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩⟩

private theorem halves_mem (b : Bool) (c : Fin 16) (h : Fin 8) : rBiasHalf b c h ∈ kHalves b := by
  rw [rBiasHalf_eq]
  exact List.mem_flatMap.mpr
    ⟨c, List.mem_finRange _, List.mem_map.mpr ⟨h, List.mem_finRange _, rfl⟩⟩

private theorem neg_mem : rNegScale ∈ kNeg := by rw [rNegScale_eq]; simp [kNeg]

private theorem pairs_frame {r : Rd} {v : V} {n : Nat} {t t' : TState} {keep : List Nat}
    (h : ScorePairsPrefix r v n t) (hk : ∀ x ∈ kPairs r, x ∈ keep)
    (he : ∀ x ∈ keep, t'.regs x = t.regs x) : ScorePairsPrefix r v n t' :=
  fun c hc j => (he _ (hk _ (pairs_mem r c j))).trans (h c hc j)

private theorem halves_frame {b : Bool} {v : V} {n : Nat} {t t' : TState} {keep : List Nat}
    (h : BiasHalvesPrefix b v n t) (hk : ∀ x ∈ kHalves b, x ∈ keep)
    (he : ∀ x ∈ keep, t'.regs x = t.regs x) : BiasHalvesPrefix b v n t' :=
  fun c hc j => (he _ (hk _ (halves_mem b c j))).trans (h c hc j)

private theorem neg_frame {p : Params} {t t' : TState} {keep : List Nat}
    (h : t.regs rNegScale = some (negS p)) (hk : ∀ x ∈ kNeg, x ∈ keep)
    (he : ∀ x ∈ keep, t'.regs x = t.regs x) : t'.regs rNegScale = some (negS p) :=
  (he _ (hk _ neg_mem)).trans h

/-! ## D7. Small helpers for event effects, canonical states, and trivial successors -/

private theorem keep_next {t : TState} {keep : List Nat} :
    ∀ r ∈ keep, (PTX.next t).regs r = t.regs r := fun _ _ => rfl

private theorem keep_setReg {t : TState} {d : Nat} {v : Value} {keep : List Nat}
    (h : keep.contains d = false) : ∀ r ∈ keep, (PTX.next (setReg t d v)).regs r = t.regs r := by
  intro r hr
  simp only [PTX.next, setReg]
  rw [Function.update_of_ne]
  rintro rfl; rw [List.contains_iff_mem.mpr hr] at h; cases h

private theorem dstep_canon {p : Params} {L : Launch} {g : Nat} {d : D}
    (hc : Control.Inv (erase d) → d = D.mk' d.site d.v)
    (h : Step0 p L g (D.mk' d.site d.v)) :
    Step0 p L g d := by
  intro t e u d' ins hat hi hcode hf hn
  have heq := hc hi
  rw [heq] at hat hi hcode hf hn
  exact h ins hat hi hcode hf hn

/-- A data step whose successors all carry a trivial data predicate. -/
private theorem dstep_triv {p : Params} {L : Launch} {g : Nat} {d : D}
    (h : ∀ e d', succ p L g d e = some (some d') → ∀ t, DataAt0' p L g d' t) :
    Step0 p L g d :=
  fun _ _ _ _ _ hn => .inl fun t' _ _ => h _ _ hn t'


/-! ## 2. Data steps per site -/

/-- Sites whose data predicate is `True`. -/
private def dT_triv : Site → Bool
  | .sld _ _ | .sldw _ | .wb _ | .bld _ _ | .fence _ | .bsync _ | .barr _ | .ws .bias
  | .ws .plain | .stat _ | .narr .bias | .narr .plain | .pst _ _ | .pwst _ _ | .parr _
  | .pws _ | .pel _ | .parr2 _ | .pwend _ => false
  | _ => true

private theorem dT_dataAt {p : Params} {L : Launch} {g : Nat} {d : D} {t : TState}
    (h : dT_triv d.site = true) : DataAt0' p L g d t := by
  rcases d with ⟨s, v, k, acc⟩
  cases s <;> simp_all [dT_triv, DataAt0', DataAt0] <;> rename_i r <;> cases r <;> simp_all

private theorem dT_ite {c : Bool} {a b : Control.D} (ha : dT_triv a.site = true)
    (hb : dT_triv b.site = true) : dT_triv (Control.D.ite c a b).site = true := by
  unfold Control.D.ite; split <;> assumption

private theorem dT_scanExit {p : Params} {late : Bool} {d : Control.D} {gx cur : BitVec 64} :
    dT_triv (Control.scanExit p late d gx cur).site = true :=
  dT_ite rfl rfl

private theorem dT_loopHead {p : Params} {L : Launch} {g : Nat} {late : Bool} {d : Control.D}
    {grp acc : BitVec 64} : dT_triv (Control.loopHead p L g late d grp acc).site = true :=
  dT_ite dT_scanExit (dT_ite rfl rfl)

private theorem dT_afterTotal {p : Params} {L : Launch} {g : Nat} {k : Epilogue.Scan}
    {d : Control.D}
    {x : BitVec 64} : dT_triv (Control.afterTotal p L g k d x).site = true := by
  unfold Control.afterTotal
  cases k <;> exact dT_ite (by first | exact dT_scanExit | exact dT_loopHead)
    (by first | exact dT_scanExit | exact dT_loopHead)

private theorem dT_passStart {p : Params} {L : Launch} {g : Nat} {late : Bool} {d : Control.D} :
    dT_triv (Control.passStart p L g late d).site = true := by
  unfold Control.passStart; cases late <;> exact dT_ite rfl rfl

private theorem dT_word32 {v : Value} {f : BitVec 64 → Control.D} {c : Control.D}
    (hf : ∀ x, dT_triv (f x).site = true) (h : Control.word32 v f = some (some c)) :
    dT_triv c.site = true := by
  unfold Control.word32 at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; exact hf _
  · simp at h

/-- Sources all of whose successors carry a trivial data predicate. -/
private def dT_src : Site → Bool
  | .setmax | .bar1 | .word _ | .down _ | .up _ _ | .total _ | .vote _ | .pre _ | .tiles _
  | .q0 | .q1 | .uk | .wq | .fin _ | .finarr | .wend _ | .barEnd _ | .exit _ => true
  | _ => false

private theorem dT_afterTiles {p : Params} {L : Launch} {g : Nat} {d c : Control.D}
    {x : BitVec 64} (h : Control.afterTiles p L g d x = some c) : dT_triv c.site = true := by
  unfold Control.afterTiles at h
  dsimp only at h
  split_ifs at h
  simp only [Option.some.injEq] at h; subst h; exact dT_ite rfl rfl

private theorem dT_ctl {p : Params} {L : Launch} {g : Nat} {s : Site} {v : Control.V} {k : Fin 4}
    {acc : List Value} {e : Event} {c : Control.D} (hs : dT_src s = true)
    (h : Control.succ p L g ⟨s, v, k, acc⟩ e = some (some c)) : dT_triv c.site = true := by
  cases s <;> (try exact absurd hs Bool.false_ne_true) <;> simp only [Control.succ] at h
  all_goals (repeat' split at h)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at h)
  all_goals (try subst h)
  all_goals first
    | contradiction
    | rfl
    | exact dT_passStart
    | exact dT_word32 (fun _ => rfl) h
    | exact dT_word32 (fun _ => dT_afterTotal) h
    | exact dT_ite rfl rfl
    | (obtain ⟨a, ha, hac⟩ := Option.map_eq_some_iff.mp h
       cases hac; exact dT_afterTiles ha)

private theorem dT_step {p : Params} {L : Launch} {g : Nat} {d : D} (hs : dT_src d.site = true) :
    Step0 p L g d :=
  dstep_triv fun e d' hn _ =>
    dT_dataAt (dT_ctl (s := d.site) (v := d.v.ctl) (k := d.k) (acc := d.acc) hs
      ((over p L g).next (show (code p L g).next d e = some (some d') from hn)))


/-! ### Data steps of the polls, the fences and the named barriers -/

private theorem dA_ev_wait {L : Launch} {g pc pr b : Nat} {o : Int} {par : Opnd} {acq : Bool}
    {sc : MbarScope} {R : List (Nat × Nat)} {keep : List Nat} {t u : TState} {e : Event}
    {ins : Instr} (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨none, .mbarWait pr b o par acq sc⟩)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e (some u)) (hpc : t.pc = pc)
    (hk : keep.contains pr = false) (hn : okNext R (pc + 1) = true) :
    okNext R u.pc = true ∧ ∀ r ∈ keep, u.regs r = t.regs r := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  obtain ⟨_, _, _, _, _, -, rfl⟩ := Control.fires_mbarWait_cont hf
  exact ⟨by simpa [PTX.next, setReg, hpc] using hn, keep_setReg hk⟩

private theorem dA_ev_bar {L : Launch} {g pc : Nat} {idOp nOp : Opnd} {al : Bool}
    {R : List (Nat × Nat)} {keep : List Nat} {t u : TState} {e : Event}
    {ins : Instr} (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨none, .barSyncN idOp nOp al⟩)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e (some u)) (hpc : t.pc = pc)
    (hn : okNext R (pc + 1) = true) :
    okNext R u.pc = true ∧ ∀ r ∈ keep, u.regs r = t.regs r := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  obtain rfl := Control.fires_barSyncN_cont hf
  exact ⟨by simpa [PTX.next, hpc] using hn, keep_next⟩

private theorem dA_ev_arrive {L : Launch} {g pc base : Nat} {off : Int} {tx count : Opnd}
    {cl rel : Bool} {sc : MbarScope} {st : Nat}
    {R : List (Nat × Nat)} {keep : List Nat} {t u : TState} {e : Event}
    {ins : Instr} (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some
      ⟨none, .mbarArrive base off tx count cl rel sc (some st)⟩)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e (some u)) (hpc : t.pc = pc)
    (hk : keep.contains st = false) (hn : okNext R (pc + 1) = true) :
    okNext R u.pc = true ∧ ∀ r ∈ keep, u.regs r = t.regs r := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  obtain rfl := Control.fires_mbarArrive_cont hf
  refine ⟨by simpa [PTX.next, mbarStateDest, hpc] using hn, fun r hr => ?_⟩
  simp only [PTX.next, mbarStateDest]
  rw [Function.update_of_ne]
  rintro rfl; rw [List.contains_iff_mem.mpr hr] at hk; cases hk

private theorem dA_mP0 : ∀ x ∈ kPairs (rdOf false), x ∈ List.range' 7303 64 := by
  decide +kernel
private theorem dA_mP1 : ∀ x ∈ kPairs (rdOf true), x ∈ List.range' 7367 64 := by
  decide +kernel
private theorem dA_mH0 : ∀ x ∈ kHalves false, x ∈ List.range' 786 128 := by decide +kernel
private theorem dA_mH1 : ∀ x ∈ kHalves true, x ∈ List.range' 914 128 := by decide +kernel
private theorem dA_mN : ∀ x ∈ kNeg, x ∈ [1230] := by decide +kernel

private theorem dA_l {a b : List Nat} : ∀ x ∈ a, x ∈ a ++ b :=
  fun _ hx => List.mem_append_left _ hx
private theorem dA_r {a b : List Nat} : ∀ x ∈ b, x ∈ a ++ b :=
  fun _ hx => List.mem_append_right _ hx

private theorem dA_sub {a b c : List Nat} (h : ∀ x ∈ a, x ∈ b) (hb : ∀ x ∈ b, x ∈ c) :
    ∀ x ∈ a, x ∈ c := fun x hx => hb x (h x hx)

/-- The first round's data registers (score pairs, bias halves). -/
private abbrev dA_k0 : List Nat := List.range' 7303 64 ++ List.range' 786 128
/-- The later rounds' data registers (score pairs, bias halves, negated scale). -/
private abbrev dA_k1 : List Nat := List.range' 7367 64 ++ List.range' 914 128 ++ [1230]

private theorem dA_ok1 : regionOk [(3426, 3428)] [1230] = true := by decide +kernel
private theorem dA_ok2 : regionOk [(5110, 5112)] [1230] = true := by decide +kernel
private theorem dA_ok3 : regionOk [(6677, 6679)] [1230] = true := by decide +kernel
private theorem dA_ok4 : regionOk [(3499, 3501)] (List.range' 7303 64 ++ [1230]) = true := by
  decide +kernel
private theorem dA_ok5 : regionOk [(5182, 5189)] (List.range' 7367 64 ++ [1230]) = true := by
  decide +kernel
private theorem dA_ok6 : regionOk [(4875, 5109), (6654, 6676), (7605, 7614)] [1230] = true := by
  decide +kernel
private theorem dA_ok7 : regionOk [(5032, 5109), (6559, 6676), (7605, 7614)] [1230] = true := by
  decide +kernel
private theorem dA_ok8 : regionOk [(6661, 6676), (7464, 7614)] [1230] = true := by decide +kernel
private theorem dA_ok9 : regionOk [(3584, 3590), (3591, 4397)] dA_k0 = true := by decide +kernel
private theorem dA_ok10 : regionOk [(5272, 5278), (5279, 5682)] dA_k1 = true := by decide +kernel
private theorem dA_ok11 : regionOk [(5279, 5682)] [1230] = true := by decide +kernel

private theorem dataStep_fence {p : Params} {L : Launch} {g : Nat} (b : Bool) (v : V) (k : Fin 4)
    (acc : List Value) :
    Step0 p L g ⟨.fence b, v, k, acc⟩ := by
  refine dstep_keep (if b then [(5270, 5271)] else [(3582, 3583)])
    (kPairs (rdOf b) ++ kHalves b ++ kNeg) (by cases b <;> decide +kernel) ?_ ?_
  · intro t e u ins hat hc hf
    have hpc : t.pc = (Site.fence b).pc := hat.1.1
    cases b
    · obtain ⟨-, hu⟩ := site_fence_proxy hc Shard4.code_fence_1 hf
      obtain rfl := Option.some.inj hu
      exact ⟨by simp only [PTX.next, hpc, Site.pc]; decide +kernel, fun _ _ => rfl⟩
    · obtain ⟨-, hu⟩ := site_fence_proxy hc Shard4.code_fence_2 hf
      obtain rfl := Option.some.inj hu
      exact ⟨by simp only [PTX.next, hpc, Site.pc]; decide +kernel, fun _ _ => rfl⟩
  · intro t e d' hat hn t' he
    simp only [succ, dataTag, Control.succ, erase, Option.map_some, Option.some.injEq] at hn
    subst hn
    obtain ⟨h1, h2, h3⟩ := hat.2.1
    exact ⟨pairs_frame h1 (fun x hx => by simp [hx]) he,
      halves_frame h2 (fun x hx => by simp [hx]) he,
      fun hb => neg_frame (h3 hb) (fun x hx => by simp [hx]) he⟩

private theorem dA_ws_D {p : Params} {L : Launch} {g : Nat} {r : Rd} {v : V} {k : Fin 4}
    {acc : List Value} {keep : List Nat} (hk : ∀ x ∈ kNeg, x ∈ keep) {t : TState} {e : Event}
    {d' : D} (hat : AtD p L g ⟨.ws r, v, k, acc⟩ t)
    (hn : succ p L g ⟨.ws r, v, k, acc⟩ e = some (some d')) (t' : TState)
    (he : ∀ x ∈ keep, t'.regs x = t.regs x) : DataAt0' p L g d' t' := by
  simp only [succ, dataTag, Control.succ, erase] at hn
  cases hk' : e.kind <;> simp only [hk', reduceCtorEq, Option.map_none, Option.map_some,
    Option.some.injEq] at hn
  subst hn
  have hneg := hat.2.1
  split <;> cases r <;> simp only [DataAt0', DataAt0, liftCtl] at hneg ⊢
  all_goals first
    | exact neg_frame hneg hk he
    | exact ⟨fun c hc => absurd hc (by simp), fun _ => neg_frame hneg hk he⟩
    | exact ⟨fun c hc => absurd hc (by simp), fun h => absurd rfl h⟩

private theorem dataStep_ws {p : Params} {L : Launch} {g : Nat} (r : Rd) (v : V) (k : Fin 4)
    (acc : List Value) :
    Step0 p L g ⟨.ws r, v, k, acc⟩ := by
  cases r
  · refine dstep_keep [(3426, 3428)] [1230] dA_ok1 ?_
      (fun hat hn t' he => dA_ws_D dA_mN hat hn t' he)
    intro t e u ins hat hc hf
    exact dA_ev_wait (pc := 3425) hc Shard4.code_mbarWait_34 hf hat.1.1 (by decide +kernel)
      (by decide +kernel)
  · refine dstep_keep [(5110, 5112)] [1230] dA_ok2 ?_
      (fun hat hn t' he => dA_ws_D dA_mN hat hn t' he)
    intro t e u ins hat hc hf
    exact dA_ev_wait (pc := 5109) hc Shard4.code_mbarWait_37 hf hat.1.1 (by decide +kernel)
      (by decide +kernel)
  · refine dstep_keep [(6677, 6679)] [1230] dA_ok3 ?_
      (fun hat hn t' he => dA_ws_D dA_mN hat hn t' he)
    intro t e u ins hat hc hf
    exact dA_ev_wait (pc := 6676) hc Shard5.code_mbarWait_40 hf hat.1.1 (by decide +kernel)
      (by decide +kernel)

private theorem dA_wb_D {p : Params} {L : Launch} {g : Nat} {b : Bool} {v : V} {k : Fin 4}
    {acc : List Value} {keep : List Nat} (hkp : ∀ x ∈ kPairs (rdOf b), x ∈ keep)
    (hkn : ∀ x ∈ kNeg, x ∈ keep) {t : TState} {e : Event}
    {d' : D} (hat : AtD p L g ⟨.wb b, v, k, acc⟩ t)
    (hn : succ p L g ⟨.wb b, v, k, acc⟩ e = some (some d')) (t' : TState)
    (he : ∀ x ∈ keep, t'.regs x = t.regs x) : DataAt0' p L g d' t' := by
  simp only [succ, dataTag, Control.succ, erase] at hn
  cases hk : e.kind <;> simp only [hk, reduceCtorEq, Option.map_none, Option.map_some,
    Option.some.injEq] at hn
  subst hn
  obtain ⟨h1, h2⟩ := hat.2.1
  have hp := pairs_frame h1 hkp he
  have hn' := fun hb => neg_frame (h2 hb) hkn he
  split <;> simp only [DataAt0', DataAt0, liftCtl]
  · exact ⟨by simp, hp, fun c hc => absurd hc (by simp), hn'⟩
  · exact ⟨hp, hn'⟩

private theorem dataStep_wb {p : Params} {L : Launch} {g : Nat} (b : Bool) (v : V) (k : Fin 4)
    (acc : List Value) :
    Step0 p L g ⟨.wb b, v, k, acc⟩ := by
  cases b
  · refine dstep_keep [(3499, 3501)] (List.range' 7303 64 ++ [1230]) dA_ok4 ?_
      (fun hat hn t' he => dA_wb_D (dA_sub dA_mP0 dA_l) (dA_sub dA_mN dA_r)
        hat hn t' he)
    intro t e u ins hat hc hf
    exact dA_ev_wait (pc := 3498) hc Shard4.code_mbarWait_35 hf hat.1.1 (by decide +kernel)
      (by decide +kernel)
  · refine dstep_keep [(5182, 5189)] (List.range' 7367 64 ++ [1230]) dA_ok5 ?_
      (fun hat hn t' he => dA_wb_D (dA_sub dA_mP1 dA_l) (dA_sub dA_mN dA_r)
        hat hn t' he)
    intro t e u ins hat hc hf
    exact dA_ev_wait (pc := 5181) hc Shard4.code_mbarWait_38 hf hat.1.1 (by decide +kernel)
      (by decide +kernel)

private theorem dA_ite_or {P : Site → Prop} (c : Bool) (a b : Control.D) (ha : P a.site)
    (hb : P b.site) : P (Control.D.ite c a b).site := by cases c <;> assumption

private abbrev dA_RS (s : Site) : Prop := s = .ws .bias ∨ s = .ws .plain ∨ s = .fin 0

private theorem dA_round_site {p : Params} {L : Launch} {g : Nat} (c : Control.D) (r : Rd) :
    dA_RS (Control.afterRound p L g c r).site := by
  cases r
  · simp only [Control.afterRound, Control.afterFirst, Control.plainEntry]
    exact dA_ite_or _ _ _ (dA_ite_or _ _ _ (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)))
      (Or.inl rfl)
  · simp only [Control.afterRound, Control.afterBias, Control.plainEntry]
    exact dA_ite_or _ _ _ (Or.inl rfl)
      (dA_ite_or _ _ _ (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)))
  · simp only [Control.afterRound, Control.afterPlain]
    exact dA_ite_or _ _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))

private theorem dA_pwend_D {p : Params} {L : Launch} {g : Nat} {r : Rd} {v : V} {k : Fin 4}
    {acc : List Value} {keep : List Nat} (hk : ∀ x ∈ kNeg, x ∈ keep) {t : TState} {e : Event}
    {d' : D} (hat : AtD p L g ⟨.pwend r, v, k, acc⟩ t)
    (hn : succ p L g ⟨.pwend r, v, k, acc⟩ e = some (some d')) (t' : TState)
    (he : ∀ x ∈ keep, t'.regs x = t.regs x) : DataAt0' p L g d' t' := by
  have hneg := neg_frame hat.2.1 hk he
  have hc := (over p L g).next
    (show (code p L g).next ⟨.pwend r, v, k, acc⟩ e = some (some d') from hn)
  rcases d' with ⟨s, v', k', acc'⟩
  simp only [Control.code, Control.succ, erase] at hc
  cases hk' : e.kind <;> simp only [hk', reduceCtorEq, Option.some.injEq] at hc
  split at hc
  · have hs := dA_round_site (p := p) (L := L) (g := g) ⟨.pwend r, v.ctl, k, acc⟩ r
    rw [hc] at hs
    rcases hs with rfl | rfl | rfl <;> simp only [DataAt0', DataAt0]
    · exact hneg
    · exact hneg
  · injection hc with hs; subst hs; exact hneg

private theorem dataStep_pwend {p : Params} {L : Launch} {g : Nat} (r : Rd) (v : V) (k : Fin 4)
    (acc : List Value) :
    Step0 p L g ⟨.pwend r, v, k, acc⟩ := by
  cases r
  · refine dstep_keep [(4875, 5109), (6654, 6676), (7605, 7614)] [1230] dA_ok6 ?_
      (fun hat hn t' he => dA_pwend_D dA_mN hat hn t' he)
    intro t e u ins hat hc hf
    exact dA_ev_wait (pc := 4874) hc Shard4.code_mbarWait_36 hf hat.1.1 (by decide +kernel)
      (by decide +kernel)
  · refine dstep_keep [(5032, 5109), (6559, 6676), (7605, 7614)] [1230] dA_ok7 ?_
      (fun hat hn t' he => dA_pwend_D dA_mN hat hn t' he)
    intro t e u ins hat hc hf
    exact dA_ev_wait (pc := 6558) hc Shard5.code_mbarWait_39 hf hat.1.1 (by decide +kernel)
      (by decide +kernel)
  · refine dstep_keep [(6661, 6676), (7464, 7614)] [1230] dA_ok8 ?_
      (fun hat hn t' he => dA_pwend_D dA_mN hat hn t' he)
    intro t e u ins hat hc hf
    exact dA_ev_wait (pc := 7463) hc Shard5.code_mbarWait_41 hf hat.1.1 (by decide +kernel)
      (by decide +kernel)

private theorem dA_bsync_D {p : Params} {L : Launch} {g : Nat} {b : Bool} {v : V} {k : Fin 4}
    {acc : List Value} {keep : List Nat} (hkp : ∀ x ∈ kPairs (rdOf b), x ∈ keep)
    (hkh : ∀ x ∈ kHalves b, x ∈ keep) (hkn : b = true → ∀ x ∈ kNeg, x ∈ keep)
    {t : TState} {e : Event}
    {d' : D} (hat : AtD p L g ⟨.bsync b, v, k, acc⟩ t)
    (hn : succ p L g ⟨.bsync b, v, k, acc⟩ e = some (some d')) (t' : TState)
    (he : ∀ x ∈ keep, t'.regs x = t.regs x) : DataAt0' p L g d' t' := by
  simp only [succ, dataTag, Control.succ, erase, Option.map_some, Option.some.injEq] at hn
  subst hn
  obtain ⟨h1, h2, h3⟩ := hat.2.1
  have hp := pairs_frame h1 hkp he
  have hh := halves_frame h2 hkh he
  have hn' := fun hb => neg_frame (h3 hb) (hkn hb) he
  simp only [Control.D.ite]
  cases b <;> split <;> simp only [DataAt0', DataAt0, liftCtl, Bool.false_eq_true, ↓reduceIte]
  all_goals first
    | exact ⟨hp, hh, fun _ => hn' rfl⟩
    | exact ⟨hp, hh, fun h => h.elim⟩
    | exact hn' rfl

private theorem dataStep_bsync {p : Params} {L : Launch} {g : Nat} (b : Bool) (v : V) (k : Fin 4)
    (acc : List Value) :
    Step0 p L g ⟨.bsync b, v, k, acc⟩ := by
  cases b
  · refine dstep_keep [(3584, 3590), (3591, 4397)] dA_k0 dA_ok9 ?_
      (fun hat hn t' he => dA_bsync_D (dA_sub dA_mP0 dA_l) (dA_sub dA_mH0 dA_r)
        (fun h => absurd h (by decide)) hat hn t' he)
    intro t e u ins hat hc hf
    exact dA_ev_bar (pc := 3583) hc Shard4.code_bar_4 hf hat.1.1 (by decide +kernel)
  · refine dstep_keep [(5272, 5278), (5279, 5682)] dA_k1 dA_ok10 ?_
      (fun hat hn t' he => dA_bsync_D (dA_sub (dA_sub dA_mP1 dA_l) dA_l)
        (dA_sub (dA_sub dA_mH1 dA_r) dA_l) (fun _ => dA_sub dA_mN dA_r) hat hn t' he)
    intro t e u ins hat hc hf
    exact dA_ev_bar (pc := 5271) hc Shard4.code_bar_7 hf hat.1.1 (by decide +kernel)

private theorem dataStep_barr {p : Params} {L : Launch} {g : Nat} (b : Bool) (v : V) (k : Fin 4)
    (acc : List Value) :
    Step0 p L g ⟨.barr b, v, k, acc⟩ := by
  cases b
  · refine dstep_triv fun e d' hn t => ?_
    simp only [succ, dataTag, Control.succ, erase, Option.map_some, Option.some.injEq] at hn
    subst hn
    simp only [DataAt0', DataAt0, liftCtl, Bool.false_eq_true, ↓reduceIte]
  · refine dstep_keep [(5279, 5682)] [1230] dA_ok11 ?_ ?_
    · intro t e u ins hat hc hf
      exact dA_ev_arrive (pc := 5278) hc Shard4.code_mbarArrive_13 hf hat.1.1
        (by decide +kernel) (by decide +kernel)
    · intro t e d' hat hn t' he
      simp only [succ, dataTag, Control.succ, erase, Option.map_some, Option.some.injEq] at hn
      subst hn
      obtain ⟨-, -, h3⟩ := hat.2.1
      simp only [DataAt0', DataAt0, liftCtl, ↓reduceIte]
      exact neg_frame (h3 rfl) dA_mN he


/-! ### dB: `kNeg` preservation through the P-part sites, and `rNegScale` at `narr .first` -/

private theorem dB_neg : dstS 4398 = 1230 := by decide +kernel

private theorem dB_ev {R : List (Nat × Nat)} {pc : Nat} {t u : TState}
    (hpc : t.pc = pc) (hR : okNext R pc = true ∧ okNext R (pc + 1) = true)
    (hu : u.pc = t.pc ∨ u.pc = t.pc + 1) (hreg : u.regs 1230 = t.regs 1230) :
    okNext R u.pc = true ∧ ∀ r ∈ kNeg, u.regs r = t.regs r := by
  refine ⟨?_, fun r hr => ?_⟩
  · rcases hu with h | h <;> rw [h, hpc]
    exacts [hR.1, hR.2]
  · simp only [kNeg, List.mem_singleton] at hr; subst hr; rw [dB_neg]; exact hreg

private theorem dB_hD {p : Params} {L : Launch} {g : Nat} {d : D}
    (hneg : ∀ t, DataAt0' p L g d t → t.regs rNegScale = some (negS p))
    (hsucc : ∀ e d', succ p L g d e = some (some d') → ∀ t,
      t.regs rNegScale = some (negS p) → DataAt0' p L g d' t) :
    ∀ {t e d'}, AtD p L g d t → succ p L g d e = some (some d') →
      ∀ t', (∀ r ∈ kNeg, t'.regs r = t.regs r) → DataAt0' p L g d' t' :=
  fun hat hn t' he => hsucc _ _ hn t' (neg_frame (hneg _ hat.2.1) (fun _ h => h) he)

private theorem dB_canon {s : Site} {v : V} {k : Fin 4} {acc : List Value}
    (hf : s.first = true) (hb : ∀ b c, s ≠ .bld b c)
    (hm : ∀ k acc, ¬ Control.midOk s k acc) :
    Control.Inv (erase ⟨s, v, k, acc⟩) → (⟨s, v, k, acc⟩ : D) = D.mk' s v := by
  intro hi
  have h := Control.canon_of_first (d := erase ⟨s, v, k, acc⟩) hf hb hm hi
  simp only [erase, Control.D.mk.injEq] at h
  obtain ⟨-, -, rfl, rfl⟩ := h
  rfl

local macro "dB_cn" : tactic => `(tactic|
  exact dB_canon rfl (fun _ _ h => by cases h) (fun _ _ h => by simp only [Control.midOk] at h))

local macro "dB_succ" : tactic => `(tactic| (
  intro e d' hn t h
  simp only [succ, dataTag, Control.succ, erase, pstNext] at hn
  (repeat' split at hn) <;>
    (try simp only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at *) <;>
    subst_vars <;> (first | exact h | (split <;> exact h))))

/-- The union of the closed regions after the P-part sites (`kNeg` is never written there). -/
private def dB_R : List (Nat × Nat) :=
  [(4827, 4835), (4836, 4844), (4846, 4847), (4848, 4856), (4860, 4867), (4868, 4874),
    (5684, 6508), (6509, 6517), (6518, 6526), (6528, 6532), (6533, 6541), (6545, 6552),
    (6553, 6558), (6892, 7416), (7417, 7425), (7426, 7434), (7436, 7437), (7438, 7446),
    (7450, 7457), (7458, 7463)]

private theorem dB_Rok : regionOk dB_R kNeg = true := by decide +kernel

local macro "dB_go " pc:term:max h:term : tactic => `(tactic|
  exact dB_ev (pc := $pc) ($h).1.1 (by decide +kernel) (by simp [PTX.next, setReg, mbarStateDest])
    (by simp [PTX.next, setReg, mbarStateDest, Function.update]))

private theorem dataStep_pws {p : Params} {L : Launch} {g : Nat} (r : Rd) (v : V) (k : Fin 4)
    (acc : List Value) :
    Step0 p L g ⟨.pws r, v, k, acc⟩ := by
  refine dstep_keep (p := p) (L := L) (g := g) dB_R kNeg dB_Rok (fun ins hat hc hf => ?_)
    (dB_hD ?_ ?_)
  rotate_left
  · exact fun _ h => h
  · dB_succ
  have hm : ∀ t, readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) :=
    fun _ => by pcc_close [readBits, truncBits, pure, Except.pure]
  have hmem : electMember (BitVec.ofNat 64 (2 ^ 32 - 1)).toNat (laneOf L g) := by
    have hlt : laneOf L g < 32 := Nat.mod_lt _ (by decide)
    generalize laneOf L g = l at hlt ⊢
    interval_cases l <;> decide
  cases r
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_bar_6)
    obtain ⟨_, _, ho⟩ := site_warp_bar Shard4.code_bar_6 Shard4.code_bar_6 (hm _) hmem hf
    obtain rfl := Option.some.inj ho.symm
    dB_go 4858 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_bar_9)
    obtain ⟨_, _, ho⟩ := site_warp_bar Shard5.code_bar_9 Shard5.code_bar_9 (hm _) hmem hf
    obtain rfl := Option.some.inj ho.symm
    dB_go 6543 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_bar_11)
    obtain ⟨_, _, ho⟩ := site_warp_bar Shard5.code_bar_11 Shard5.code_bar_11 (hm _) hmem hf
    obtain rfl := Option.some.inj ho.symm
    dB_go 7448 hat

private theorem dataStep_pwst {p : Params} {L : Launch} {g : Nat} (r : Rd) (j : Fin 2) (v : V)
    (k : Fin 4) (acc : List Value) :
    Step0 p L g ⟨.pwst r j, v, k, acc⟩ := by
  refine dstep_keep (p := p) (L := L) (g := g) dB_R kNeg dB_Rok (fun ins hat hc hf => ?_)
    (dB_hD ?_ ?_)
  rotate_left
  · exact fun _ h => h
  · dB_succ
  cases r <;> fin_cases j
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_22)
    obtain ⟨_, rfl⟩ := Control.fires_tcWaitSt_cont hf; dB_go 4845 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_24)
    obtain ⟨_, rfl⟩ := Control.fires_tcWaitSt_cont hf; dB_go 4857 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_32)
    obtain ⟨_, rfl⟩ := Control.fires_tcWaitSt_cont hf; dB_go 6527 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_34)
    obtain ⟨_, rfl⟩ := Control.fires_tcWaitSt_cont hf; dB_go 6542 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_42)
    obtain ⟨_, rfl⟩ := Control.fires_tcWaitSt_cont hf; dB_go 7435 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_44)
    obtain ⟨_, rfl⟩ := Control.fires_tcWaitSt_cont hf; dB_go 7447 hat

private theorem dataStep_parr {p : Params} {L : Launch} {g : Nat} (r : Rd) (v : V) (k : Fin 4)
    (acc : List Value) :
    Step0 p L g ⟨.parr r, v, k, acc⟩ := by
  refine dstep_keep (p := p) (L := L) (g := g) dB_R kNeg dB_Rok (fun ins hat hc hf => ?_)
    (dB_hD ?_ ?_)
  rotate_left
  · exact fun _ h => h
  · dB_succ
  cases r
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_mbarArrive_11)
    obtain rfl := Control.fires_mbarArrive_cont hf; dB_go 4847 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_mbarArrive_14)
    obtain rfl := Control.fires_mbarArrive_cont hf; dB_go 6532 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_mbarArrive_16)
    obtain rfl := Control.fires_mbarArrive_cont hf; dB_go 7437 hat

private theorem dataStep_parr2 {p : Params} {L : Launch} {g : Nat} (r : Rd) (v : V) (k : Fin 4)
    (acc : List Value) :
    Step0 p L g ⟨.parr2 r, v, k, acc⟩ := by
  refine dstep_keep (p := p) (L := L) (g := g) dB_R kNeg dB_Rok (fun ins hat hc hf => ?_)
    (dB_hD ?_ ?_)
  rotate_left
  · exact fun _ h => h
  · dB_succ
  cases r
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_mbarArrive_12)
    obtain rfl := Control.fires_mbarArrive_cont hf; dB_go 4867 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_mbarArrive_15)
    obtain rfl := Control.fires_mbarArrive_cont hf; dB_go 6552 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_mbarArrive_17)
    obtain rfl := Control.fires_mbarArrive_cont hf; dB_go 7457 hat

private theorem dataStep_pel {p : Params} {L : Launch} {g : Nat} (r : Rd) (v : V) (k : Fin 4)
    (acc : List Value) :
    Step0 p L g ⟨.pel r, v, k, acc⟩ := by
  refine dstep_keep (p := p) (L := L) (g := g) dB_R kNeg dB_Rok (fun ins hat hc hf => ?_)
    (dB_hD ?_ ?_)
  rotate_left
  · exact fun _ h => h
  · dB_succ
  cases r
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_elect_58)
    obtain ⟨_, _, _, -, rfl⟩ := Control.fires_elect_cont hf; dB_go 4859 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_elect_59)
    obtain ⟨_, _, _, -, rfl⟩ := Control.fires_elect_cont hf; dB_go 6544 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_elect_60)
    obtain ⟨_, _, _, -, rfl⟩ := Control.fires_elect_cont hf; dB_go 7449 hat

private theorem dataStep_stat {p : Params} {L : Launch} {g : Nat} (pl : Bool) (v : V)
    (k : Fin 4) (acc : List Value) :
    Step0 p L g ⟨.stat pl, v, k, acc⟩ := by
  refine dstep_canon (by dB_cn) ?_
  refine dstep_keep (p := p) (L := L) (g := g) dB_R kNeg dB_Rok (fun ins hat hc hf => ?_)
    (dB_hD ?_ ?_)
  rotate_left
  · exact fun _ h => h
  · dB_succ
  cases pl
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_store_12)
    obtain ⟨-, rfl⟩ := Control.fires_mem_store_cont rfl rfl rfl rfl rfl rfl hat.1.2.2.1 hf
    dB_go 5682 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_store_13)
    obtain ⟨-, rfl⟩ := Control.fires_mem_store_cont rfl rfl rfl rfl rfl rfl hat.1.2.2.1 hf
    dB_go 6890 hat

private theorem dB_pst0 {p : Params} {L : Launch} {g : Nat} (r : Rd) (v : V) (k : Fin 4)
    (acc : List Value) : ∀ e d', succ p L g ⟨.pst r 0, v, k, acc⟩ e = some (some d') →
      ∀ t, t.regs rNegScale = some (negS p) → DataAt0' p L g d' t := by
  intro e d' hn t h
  cases r
  all_goals
    simp only [succ, dataTag, Control.succ, erase, pstNext] at hn
    by_cases hk : k = 0 <;> simp [hk] at hn <;> subst hn <;> exact h

private theorem dB_pst_first {p : Params} {L : Launch} {g : Nat} (q : Fin 4) (v : V)
    (k : Fin 4) (acc : List Value) :
    Step0 p L g ⟨.pst .first q, v, k, acc⟩ := by
  refine dstep_keep (p := p) (L := L) (g := g) dB_R kNeg dB_Rok (fun ins hat hc hf => ?_)
    (dB_hD ?_ ?_)
  rotate_left
  · exact fun _ h => h
  · rcases (by fin_cases q <;> simp : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with
      rfl | rfl | rfl | rfl
    · exact dB_pst0 _ v k acc
    all_goals dB_succ
  fin_cases q
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_19)
    have hcont := Control.fires_tcSt_cont hf
    split_ifs at hcont <;> obtain ⟨-, rfl⟩ := hcont <;> dB_go 4826 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_20)
    have hcont := Control.fires_tcSt_cont hf
    split_ifs at hcont <;> obtain ⟨-, rfl⟩ := hcont <;> dB_go 4835 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_21)
    have hcont := Control.fires_tcSt_cont hf
    split_ifs at hcont <;> obtain ⟨-, rfl⟩ := hcont <;> dB_go 4844 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_23)
    have hcont := Control.fires_tcSt_cont hf
    split_ifs at hcont <;> obtain ⟨-, rfl⟩ := hcont <;> dB_go 4856 hat

private theorem dB_pst_bias {p : Params} {L : Launch} {g : Nat} (q : Fin 4) (v : V)
    (k : Fin 4) (acc : List Value) :
    Step0 p L g ⟨.pst .bias q, v, k, acc⟩ := by
  refine dstep_keep (p := p) (L := L) (g := g) dB_R kNeg dB_Rok (fun ins hat hc hf => ?_)
    (dB_hD ?_ ?_)
  rotate_left
  · exact fun _ h => h
  · rcases (by fin_cases q <;> simp : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with
      rfl | rfl | rfl | rfl
    · exact dB_pst0 _ v k acc
    all_goals dB_succ
  fin_cases q
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_29)
    have hcont := Control.fires_tcSt_cont hf
    split_ifs at hcont <;> obtain ⟨-, rfl⟩ := hcont <;> dB_go 6508 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_30)
    have hcont := Control.fires_tcSt_cont hf
    split_ifs at hcont <;> obtain ⟨-, rfl⟩ := hcont <;> dB_go 6517 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_31)
    have hcont := Control.fires_tcSt_cont hf
    split_ifs at hcont <;> obtain ⟨-, rfl⟩ := hcont <;> dB_go 6526 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_33)
    have hcont := Control.fires_tcSt_cont hf
    split_ifs at hcont <;> obtain ⟨-, rfl⟩ := hcont <;> dB_go 6541 hat

private theorem dB_pst_plain {p : Params} {L : Launch} {g : Nat} (q : Fin 4) (v : V)
    (k : Fin 4) (acc : List Value) :
    Step0 p L g ⟨.pst .plain q, v, k, acc⟩ := by
  refine dstep_keep (p := p) (L := L) (g := g) dB_R kNeg dB_Rok (fun ins hat hc hf => ?_)
    (dB_hD ?_ ?_)
  rotate_left
  · exact fun _ h => h
  · rcases (by fin_cases q <;> simp : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with
      rfl | rfl | rfl | rfl
    · exact dB_pst0 _ v k acc
    all_goals dB_succ
  fin_cases q
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_39)
    have hcont := Control.fires_tcSt_cont hf
    split_ifs at hcont <;> obtain ⟨-, rfl⟩ := hcont <;> dB_go 7416 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_40)
    have hcont := Control.fires_tcSt_cont hf
    split_ifs at hcont <;> obtain ⟨-, rfl⟩ := hcont <;> dB_go 7425 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_41)
    have hcont := Control.fires_tcSt_cont hf
    split_ifs at hcont <;> obtain ⟨-, rfl⟩ := hcont <;> dB_go 7434 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_43)
    have hcont := Control.fires_tcSt_cont hf
    split_ifs at hcont <;> obtain ⟨-, rfl⟩ := hcont <;> dB_go 7446 hat

private theorem dataStep_pst {p : Params} {L : Launch} {g : Nat} (r : Rd) (q : Fin 4) (v : V)
    (k : Fin 4) (acc : List Value) :
    Step0 p L g ⟨.pst r q, v, k, acc⟩ := by
  cases r
  · exact dB_pst_first q v k acc
  · exact dB_pst_bias q v k acc
  · exact dB_pst_plain q v k acc

private def dB_negOp : Op :=
  .float { op := .neg, ty := ⟨.f32, 1⟩, dsts := [some 1230], srcs := [.reg 7132] }

/-- `neg.f32` at pc 4398 of the scale word writes `negS p` (`Pre.scales`: a positive finite
binary32 number). -/
private theorem dB_negTau {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 4398) (hf : u.fault = none)
    (hr : u.regs 7132 = some (w32 (paramW p.scaleLog2Bits))) :
    Tau kernel Assumptions.all L g u (PTX.next (setReg u 1230 (negS p))) := by
  obtain ⟨s, -, hs, -, hs0, -⟩ := hp.scales
  have h32 := (hp.values (12, p.scaleLog2Bits) (by simp [Params.scalarWords])).1
  have hcl : classify .f32 (.bits 32 (truncBits 32 (BitVec.ofNat 64 p.scaleLog2Bits))) =
      .ok (FVal.fin s) := by
    have hx : (truncBits 32 (BitVec.ofNat 64 p.scaleLog2Bits)).toNat = p.scaleLog2Bits := by
      simp only [truncBits, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : p.scaleLog2Bits < 2 ^ 64), Nat.mod_eq_of_lt h32,
        Nat.mod_eq_of_lt (by omega : p.scaleLog2Bits < 2 ^ 64)]
    have hs' := hs
    rw [← hx] at hs'
    simp only [f32Value, FloatFmt.decode, Option.bind_eq_some_iff] at hs'
    obtain ⟨w, hw, hn⟩ := hs'
    have hb : (Value.bits 32 (truncBits 32 (BitVec.ofNat 64 p.scaleLog2Bits))).bytes =
      FloatFmt.f32.bytes := rfl
    cases w with
    | zero _ =>
      simp only [FVal.num, Option.some.injEq] at hn; subst hn; exact absurd hs0 (lt_irrefl 0)
    | fin q =>
      simp only [FVal.num, Option.some.injEq] at hn
      subst hn
      simp [classify, Value.bitPattern, hb, hw, pure, Except.pure]
    | inf _ => simp [FVal.num] at hn
    | nan _ => simp [FVal.num] at hn
  have hneg : negS p = .float .f32 ((-s : ℚ) : ℝ) := by simp [negS, scl, hs]
  have hcode : kernel.code[4398]? = some ⟨none, dB_negOp⟩ := sAt_kernel (by rfl)
  have hseg : SegFreeAt Assumptions.numeric L g u := fun a ha =>
    Assumptions.numeric_segSites a ha L g u (by rw [hpc]; decide)
  unfold Tau out
  rw [hf, hpc, hcode]
  simp only [guardHolds, pure, Except.pure]
  rw [Assumptions.execLocalA_all_eq_numeric, hseg.exec, hneg]
  have hrule : (Assumptions.numeric.findSome? fun a => a.localRule L g u dB_negOp) = none := by
    rfl
  simp only [execLocalRule, hrule]
  simp [execLocal, Op.rule, FloatInstr.rule, execFloat, boolCombine,
    readValue, readReg, hr, floatLane, hcl, FloatInstr.lane, FloatInstr.ieee, FloatInstr.flushIn,
    FVal.negate, FVal.toValue, bind, Except.bind, pure, Except.pure, dB_negOp, Op.isLocal]

private theorem dB_R1ok : regionOk [(4399, 4826)] kNeg = true := by decide +kernel

private theorem dB_narr_first {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (v : V) (k : Fin 4) (acc : List Value) :
    Step0 p L g ⟨.narr .first, v, k, acc⟩ := by
  intro t e u d' ins hat _ hc hf hn
  obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_bar_5)
  obtain rfl := Control.fires_barArrive_cont hf
  simp only [code, succ, dataTag, Control.succ, erase, Option.map_some, Option.some.injEq] at hn
  subst hn
  have hti := hat.1.2.2.2.2.2.2.2.2.1
  have h7132 : t.regs 7132 = some (w32 (paramW p.scaleLog2Bits)) := by
    have h := hti.2.2.2.2.2.2.2.2.2.2.2.2.2 (by show 3592 < 4397; decide)
    rwa [dstAt_eq (by decide +kernel), show dstS 3592 = 7132 by decide +kernel] at h
  have hpc : t.pc = 4397 := hat.1.1
  have htau := dB_negTau (g := g) hp (u := PTX.next t) (by simp [PTX.next, hpc]) hat.1.2.1
    (by simpa [PTX.next] using h7132)
  refine .inl fun t' hrt hst => ?_
  cases hrt using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd htau (not_tau_of_stops hst)
  | head h1 hrest =>
    obtain rfl := tau_det h1 htau
    have hk := (rtg_keep dB_R1ok (by simp [PTX.next, setReg, hpc]; decide +kernel) hrest).2
      1230 (by simp [kNeg, dB_neg])
    show t'.regs rNegScale = some (negS p)
    rw [rNegScale_eq, dB_neg, hk]
    simp [PTX.next, setReg]

private theorem dataStep_narr {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (r : Rd) (v : V) (k : Fin 4) (acc : List Value) :
    Step0 p L g ⟨.narr r, v, k, acc⟩ := by
  cases r
  · exact dB_narr_first hp v k acc
  · refine dstep_keep (p := p) (L := L) (g := g) dB_R kNeg dB_Rok (fun ins hat hc hf => ?_)
      (dB_hD ?_ ?_)
    rotate_left
    · exact fun _ h => h
    · dB_succ
    obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_bar_8)
    obtain rfl := Control.fires_barArrive_cont hf; dB_go 5683 hat
  · refine dstep_keep (p := p) (L := L) (g := g) dB_R kNeg dB_Rok (fun ins hat hc hf => ?_)
      (dB_hD ?_ ?_)
    rotate_left
    · exact fun _ h => h
    · dB_succ
    obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_bar_10)
    obtain rfl := Control.fires_barArrive_cont hf; dB_go 6891 hat


/-! ### Score loads (`sld r c`, `sldw c`): data steps -/

private theorem dS_tau_pack {L : Launch} {g d a b : Nat} {x y : ℝ} {t : TState}
    (hcode : kernel.code[t.pc]? = some ⟨none, .move ⟨.pack, .int .b 64, [some d],
      [.reg a, .reg b]⟩⟩)
    (hsw : t.pc ∉ Assumptions.swExp2Sites) (hflt : t.fault = none)
    (ha : t.regs a = some (.float .f32 x)) (hb : t.regs b = some (.float .f32 y)) :
    Tau kernel Assumptions.all L g t
      (PTX.next (setReg t d (.pair (.float .f32 x) (.float .f32 y)))) := by
  have hex : execLocalA Assumptions.all L g t
      (.move ⟨.pack, .int .b 64, [some d], [.reg a, .reg b]⟩) =
      .ok (PTX.next (setReg t d (.pair (.float .f32 x) (.float .f32 y)))) := by
    have hx : (Value.float .f32 x).bytes = 4 := rfl
    have hy : (Value.float .f32 y).bytes = 4 := rfl
    rw [Assumptions.execLocalA_all_eq_numeric, Assumptions.execLocalA_eq_nil hsw rfl]
    simp [hx, hy, execLocalA_nil, execLocal, Op.rule, MoveInstr.rule, execMove, DType.width,
      readValue, readReg, ha, hb, bind, Except.bind, pure, Except.pure, setReg, joinValue]
  unfold Tau out
  simp only [hflt, hcode, guardHolds]
  rw [hex]; rfl

private def dS_isPack (ins : Instr) (d a b : Nat) : Bool :=
  match ins.guard, ins.op with
  | none, .move m => decide (m = ⟨.pack, .int .b 64, [some d], [.reg a, .reg b]⟩)
  | _, _ => false

private theorem dS_isPack_eq {ins : Instr} {d a b : Nat} (h : dS_isPack ins d a b = true) :
    ins = ⟨none, .move ⟨.pack, .int .b 64, [some d], [.reg a, .reg b]⟩⟩ := by
  rcases ins with ⟨gd, op⟩
  cases gd with
  | some _ => simp [dS_isPack] at h
  | none => cases op <;> simp [dS_isPack] at h; rw [h]

/-- The 16 packs after a score load at `pc0`: shape, no `swExp2` site, sources disjoint from
destinations, destinations pairwise distinct. -/
private def dS_packOk (pc0 : Nat) : Bool :=
  (List.range 16).all fun j =>
    (match sAt (pc0 + 16 - j) with
     | some ins =>
       dS_isPack ins (dstS (pc0 + 16 - j)) (tcDstS pc0 (2 * j)) (tcDstS pc0 (2 * j + 1))
     | none => false) &&
    !Assumptions.swExp2Sites.contains (pc0 + 16 - j) &&
    (List.range 32).all (fun i => tcDstS pc0 i != dstS (pc0 + 16 - j)) &&
    (List.range 16).all (fun j' => j' == j || dstS (pc0 + 16 - j') != dstS (pc0 + 16 - j))

private abbrev dS_pv (xs : Nat → ℝ) (j : Nat) : Value :=
  .pair (.float .f32 (xs (2 * j))) (.float .f32 (xs (2 * j + 1)))

private theorem dS_packs_aux {L : Launch} {g pc0 : Nat} (hok : dS_packOk pc0 = true)
    {xs : Nat → ℝ} {t0 : TState} (hpc : t0.pc = pc0 + 1) (hf : t0.fault = none)
    (hv : ∀ i < 32, t0.regs (tcDstS pc0 i) = some (.float .f32 (xs i))) :
    ∀ n ≤ 16, ∃ tn, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0 tn ∧
      tn.pc = pc0 + 1 + n ∧ tn.fault = none ∧
      (∀ j < 16, 16 ≤ j + n → tn.regs (dstS (pc0 + 16 - j)) = some (dS_pv xs j)) ∧
      (∀ r, (∀ j < 16, 16 ≤ j + n → r ≠ dstS (pc0 + 16 - j)) →
        tn.regs r = t0.regs r) := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨t0, .refl, hpc, hf, fun j hj h => by omega, fun _ _ => rfl⟩
  | succ n ih =>
    intro hn
    obtain ⟨tn, hrt, hpcn, hfn, hpv, hfr⟩ := ih (by omega)
    have hrow := List.all_eq_true.mp hok (15 - n) (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrow
    obtain ⟨⟨⟨hpk, hsw⟩, hsrc⟩, hdist⟩ := hrow
    have hpcj : pc0 + 16 - (15 - n) = tn.pc := by omega
    rw [hpcj] at hpk hsw
    cases hs : sAt tn.pc with
    | none => rw [hs] at hpk; cases hpk
    | some ins =>
      rw [hs] at hpk
      have hcode := sAt_kernel hs
      rw [dS_isPack_eq hpk] at hcode
      have hsrc' : ∀ i < 32, ∀ j < 16, tcDstS pc0 i ≠ dstS (pc0 + 16 - j) := by
        intro i hi j hj
        have hr := List.all_eq_true.mp hok j (List.mem_range.mpr hj)
        simp only [Bool.and_eq_true] at hr
        have := List.all_eq_true.mp hr.1.2 i (List.mem_range.mpr hi)
        simpa using this
      have hval : ∀ i < 32, tn.regs (tcDstS pc0 i) = some (.float .f32 (xs i)) := fun i hi =>
        (hfr _ fun j hj _ => hsrc' i hi j hj).trans (hv i hi)
      have htau := dS_tau_pack (L := L) (g := g) hcode
        (by simpa [List.contains_iff_mem] using hsw) hfn
        (hval (2 * (15 - n)) (by omega)) (hval (2 * (15 - n) + 1) (by omega))
      refine ⟨_, hrt.tail htau, by simp [PTX.next, setReg, hpcn]; omega, by
        simp [PTX.next, setReg, hfn], ?_, ?_⟩
      · intro j hj hjn
        by_cases hjj : j = 15 - n
        · subst hjj; rw [hpcj]; simp [PTX.next, setReg]
        · have hne : dstS (pc0 + 16 - j) ≠ dstS (tn.pc) := by
            rw [← hpcj]
            have := List.all_eq_true.mp hdist j (List.mem_range.mpr hj)
            simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at this
            rcases this with h | h
            · exact absurd h hjj
            · exact h
          simp only [PTX.next, setReg]
          rw [Function.update_of_ne hne]
          exact hpv j hj (by omega)
      · intro r hr
        simp only [PTX.next, setReg]
        rw [Function.update_of_ne (by rw [← hpcj]; exact hr _ (by omega) (by omega))]
        exact hfr r fun j hj hjn => hr j hj (by omega)

private theorem dS_after {L : Launch} {g : Nat} {u t1 t' : TState}
    (h1 : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t1)
    (h2 : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t')
    (hs : Stops kernel Assumptions.all L g t') :
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) t1 t' := by
  rcases rtg_tau_total h1 h2 with h | h
  · exact h
  · rcases Relation.ReflTransGen.cases_head h with rfl | ⟨d, hd, -⟩
    · exact .refl
    · exact (not_tau_of_stops hs hd).elim

private def dS_ldOk (keep : List Nat) (ins : Instr) : Bool :=
  match ins.guard, ins.op with
  | none, .tcLd ds _ sh none =>
    (match sh with | .packed16 _ => false | _ => true) && ds.length == 32 &&
      decide ds.Nodup && keep.all (fun r => !ds.contains r)
  | _, _ => false

private theorem dS_ldOk_spec {keep : List Nat} {ins : Instr} (h : dS_ldOk keep ins = true) :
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

private theorem dS_setRegs_get {t : TState} : ∀ {ds : List Nat} {vals : List Value},
    ds.Nodup → vals.length = ds.length → ∀ i < ds.length,
      (setRegs t ds vals).regs (ds.getD i 0) = some (vals.getD i (.pred false)) := by
  intro ds
  induction ds generalizing t with
  | nil => intro _ _ _ i hi; simp at hi
  | cons d ds ih =>
    intro vals hnd hl i hi
    cases vals with
    | nil => simp at hl
    | cons v vs =>
      simp only [setRegs]
      rcases List.nodup_cons.mp hnd with ⟨hd, hnd'⟩
      cases i with
      | zero =>
        simp only [List.getD_cons_zero]
        rw [Control.setRegs_get_not_mem _ _ _ _ hd]
        simp [setReg]
      | succ i =>
        simp only [List.getD_cons_succ]
        exact ih hnd' (by simpa using hl) i (by simpa using hi)

private theorem dS_flAll_get {vals : List Value} {xs : Nat → ℝ} (h : flAll vals = some xs)
    {i : Nat} (hi : i < vals.length) : vals.getD i (.pred false) = .float .f32 (xs i) := by
  unfold flAll at h
  split at h
  · rename_i hall
    obtain rfl := Option.some.inj h
    have hs := List.all_eq_true.mp hall _ (List.getElem_mem hi)
    dsimp only
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    revert hs
    cases vals[i] with
    | float fmt x => cases fmt <;> simp [fl32]
    | _ => simp [fl32]
  · cases h

private theorem dS_tcDstS {pc0 : Nat} {ds : List Nat} {ta : Nat} {sh : TcShape}
    (hs : sAt pc0 = some ⟨none, .tcLd ds ta sh none⟩) (i : Nat) :
    tcDstS pc0 i = ds.getD i 0 := by
  simp [tcDstS, hs, tcDstOf]

/-- The local region after the packs of score load `(r, c)`, up to the next site. -/
private def dS_R : Rd → Fin 4 → List (Nat × Nat)
  | .first, 0 => [(3445, 3446)]
  | .first, 2 => [(3480, 3481)]
  | .bias, 3 => [(5180, 5181)]
  | .plain, 3 => [(6747, 6890)]
  | _, _ => []

private def dS_chk (r : Rd) (c : Fin 4) : Bool :=
  (match sAt (Site.sld r c).pc with
   | some ins => dS_ldOk (kPairs r ++ kNeg) ins
   | none => false) &&
  dS_packOk (Site.sld r c).pc &&
  regionOk (dS_R r c) (kPairs r ++ kNeg) && okNext (dS_R r c) ((Site.sld r c).pc + 17) &&
  stopAt (Site.sld r c).pc && !(kPairs r).contains (dstS 4398)

private theorem dS_chk_all (r : Rd) (c : Fin 4) : dS_chk r c = true := by
  revert c; cases r <;> decide +kernel

private theorem dS_nodup (r : Rd) : (kPairs r).Nodup := by
  cases r <;> decide +kernel

private theorem dS_pairs_ne {r : Rd} {c c' : Fin 4} (h : c' ≠ c) (j j' : Fin 16) :
    rScorePair r c' j ≠ rScorePair r c j' := by
  have hnd := dS_nodup r
  unfold kPairs at hnd
  rw [List.nodup_flatMap] at hnd
  have hdis := @List.Pairwise.forall _ _ _ ⟨fun _ _ hab => List.Disjoint.symm hab⟩ hnd.2 c'
    (List.mem_finRange c') c (List.mem_finRange c) h
  rw [rScorePair_eq, rScorePair_eq]
  intro heq
  exact hdis (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩)
    (List.mem_map.mpr ⟨j', List.mem_finRange _, heq.symm⟩)

private theorem dS_prefix {r : Rd} {c : Fin 4} {v v' : V} {xs : Nat → ℝ} {t t1 t' : TState}
    (hold : ScorePairsPrefix r v c.val t)
    (hsv : ∀ c', c' ≠ c → v'.sv c' = v.sv c') (hsc : v'.sv c = xs)
    (hnew : ∀ j : Fin 16, t1.regs (rScorePair r c j) = some (dS_pv xs j.val))
    (hold1 : ∀ c', c' ≠ c → ∀ j, t1.regs (rScorePair r c' j) = t.regs (rScorePair r c' j))
    (hk : ∀ x ∈ kPairs r, t'.regs x = t1.regs x) :
    ScorePairsPrefix r v' (c.val + 1) t' := by
  intro c' hc' j
  rw [hk _ (pairs_mem r c' j)]
  by_cases h : c' = c
  · subst h; rw [hnew j, hsc]
  · have hlt : c'.val < c.val := by
      have := Fin.val_ne_of_ne h; omega
    rw [hold1 c' h j, hold c' hlt j, hsv c' h]

private theorem dS_hnew {r : Rd} {c : Fin 4} {xs : Nat → ℝ} {t1 : TState}
    (hpv : ∀ j < 16, 16 ≤ j + 16 →
      t1.regs (dstS ((Site.sld r c).pc + 16 - j)) = some (dS_pv xs j)) :
    ∀ j : Fin 16, t1.regs (rScorePair r c j) = some (dS_pv xs j.val) := fun j => by
  rw [rScorePair_eq]; exact hpv j.val j.isLt (by omega)

private theorem dS_hold1 {r : Rd} {c : Fin 4} {t0 t1 : TState}
    (hfr : ∀ x, (∀ j < 16, 16 ≤ j + 16 → x ≠ dstS ((Site.sld r c).pc + 16 - j)) →
      t1.regs x = t0.regs x) (c' : Fin 4) (h : c' ≠ c) (j : Fin 16) :
    t1.regs (rScorePair r c' j) = t0.regs (rScorePair r c' j) :=
  hfr _ fun j' hj' _ => by
    have := dS_pairs_ne (r := r) h j ⟨j', hj'⟩
    rwa [rScorePair_eq (c := c)] at this

private theorem dS_neg16 {r : Rd} {c : Fin 4} {t0 t1 : TState}
    (hnk : (kPairs r).contains (dstS 4398) = false)
    (hfr : ∀ x, (∀ j < 16, 16 ≤ j + 16 → x ≠ dstS ((Site.sld r c).pc + 16 - j)) →
      t1.regs x = t0.regs x) : t1.regs rNegScale = t0.regs rNegScale :=
  hfr _ fun j hj _ heq => by
    have hm := pairs_mem r c ⟨j, hj⟩
    rw [rScorePair_eq] at hm
    have hm' : dstS ((Site.sld r c).pc + 16 - j) ∈ kPairs r := hm
    rw [rNegScale_eq] at heq
    rw [heq, List.contains_iff_mem.mpr hm'] at hnk
    cases hnk

private theorem dS_sld_fb {p : Params} {L : Launch} {g : Nat} (r : Rd) (hr : r ≠ .plain)
    (c : Fin 4) (v : V) :
    Step0 p L g (D.mk' (.sld r c) v) := by
  intro t e u d' ins hat _ hc hf hn
  have hchk := dS_chk_all r c
  simp only [dS_chk, Bool.and_eq_true, Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨⟨⟨hld, hpk⟩, hreg⟩, hnx⟩, -⟩, hnk⟩ := hchk
  have hpc : t.pc = (Site.sld r c).pc := hat.1.1
  cases hs : sAt (Site.sld r c).pc with
  | none => rw [hs] at hld; cases hld
  | some ins0 =>
  rw [hs] at hld
  obtain ⟨ds, ta, sh, rfl, hsh, hlen, hnd, hdisj⟩ := dS_ldOk_spec hld
  obtain rfl := Option.some.inj (hc.symm.trans (sAt_kernel hs))
  have hcont := Control.fires_tcLd_cont hsh hf
  rw [hpc, Control.tcLdWait_first_bias r c hr] at hcont
  simp only [Bool.false_eq_true, ↓reduceIte] at hcont
  obtain ⟨a, vals, hvl, rfl, rfl⟩ := hcont
  simp only [code, succ, dataTag] at hn
  cases hfl : flAll vals with
  | none => simp [hfl] at hn
  | some xs =>
  simp only [hfl] at hn
  have hd' : d' = D.mk' (if c.val = 3 then afterLoads r else .sld r (c + 1))
      { v with sv := Function.update v.sv c xs } := by
    cases r with
    | plain => exact absurd rfl hr
    | first => simp only [Option.some.injEq] at hn; exact hn.symm
    | bias => simp only [Option.some.injEq] at hn; exact hn.symm
  subst hd'
  have hskel := Control.setRegs_skel (PTX.next t) ds vals
  have hv : ∀ i < 32, (setRegs (PTX.next t) ds vals).regs (tcDstS (Site.sld r c).pc i) =
      some (.float .f32 (xs i)) := by
    intro i hi
    rw [dS_tcDstS hs, dS_setRegs_get hnd (by omega) i (by omega), dS_flAll_get hfl (by omega)]
  have hds : ∀ x ∈ kPairs r ++ kNeg, (setRegs (PTX.next t) ds vals).regs x = t.regs x :=
    fun x hx => Control.setRegs_get_not_mem _ _ _ _ (hdisj x hx)
  obtain ⟨t1, hrt1, hpc1, -, hpv, hfr⟩ := dS_packs_aux (L := L) (g := g) hpk
    (t0 := setRegs (PTX.next t) ds vals) (by rw [hskel.1]; simp [PTX.next, hpc])
    (by rw [hskel.2.1]; exact hat.1.2.1) hv 16 le_rfl
  refine .inl fun t' hrt hst => ?_
  have hk := (rtg_keep hreg (by rw [hpc1]; exact hnx) (dS_after hrt1 hrt hst)).2
  have hpre : ScorePairsPrefix r { v with sv := Function.update v.sv c xs } (c.val + 1) t' :=
    dS_prefix hat.2.1.1 (fun c' h => Function.update_of_ne h _ _) (Function.update_self ..)
      (dS_hnew hpv)
      (fun c' h j => (dS_hold1 hfr c' h j).trans (hds _ (by simp [pairs_mem])))
      (fun x hx => hk x (by simp [hx]))
  have hneg : r ≠ .first → t'.regs rNegScale = some (negS p) := fun h1 =>
    (hk _ (by simp [neg_mem])).trans ((dS_neg16 hnk hfr).trans
      ((hds _ (by simp [neg_mem])).trans (hat.2.1.2 h1)))
  split
  · rename_i h3
    have hc3 : c.val + 1 = 4 := by omega
    rw [hc3] at hpre
    cases r with
    | plain => exact absurd rfl hr
    | first => exact ⟨hpre, fun h => by cases h⟩
    | bias => exact ⟨hpre, fun _ => hneg (by decide)⟩
  · rename_i h3
    have hc1 : (c + 1).val = c.val + 1 := by
      have h3' : c.val < 3 := by omega
      exact Fin.val_add_one_of_lt (Fin.lt_def.mpr h3')
    refine ⟨by rw [hc1]; exact hpre, hneg⟩

private theorem dS_sld_plain {p : Params} {L : Launch} {g : Nat} (c : Fin 4) (v : V) :
    Step0 p L g (D.mk' (.sld .plain c) v) := by
  intro t e u d' ins hat _ hc hf hn
  have hchk := dS_chk_all .plain c
  simp only [dS_chk, Bool.and_eq_true, Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨⟨⟨hld, -⟩, -⟩, -⟩, hstop⟩, -⟩ := hchk
  have hpc : t.pc = (Site.sld .plain c).pc := hat.1.1
  have hsub : t.sub = 0 := hat.1.2.2.1
  cases hs : sAt (Site.sld .plain c).pc with
  | none => rw [hs] at hld; cases hld
  | some ins0 =>
  rw [hs] at hld
  obtain ⟨ds, ta, sh, rfl, hsh, hlen, hnd, hdisj⟩ := dS_ldOk_spec hld
  obtain rfl := Option.some.inj (hc.symm.trans (sAt_kernel hs))
  have hcont := Control.fires_tcLd_cont hsh hf
  rw [hpc, Control.tcLdWait_plain c] at hcont
  simp only [↓reduceIte, ← hpc, hsub] at hcont
  obtain ⟨a, vals, hvl, rfl, rfl⟩ := hcont
  simp only [code, succ, dataTag] at hn
  cases hfl : flAll vals with
  | none => simp [hfl] at hn
  | some xs =>
  simp only [hfl, Option.some.injEq] at hn
  subst hn
  refine .inl fun t' hrt _ => ?_
  have ht' : t' = { setRegs (PTX.next t) ds vals with pc := t.pc, sub := 1 } := by
    rcases Relation.ReflTransGen.cases_head hrt with h | ⟨d, hd, -⟩
    · exact h.symm
    · exact (not_tau_of_stopAt (by rw [hpc]; exact hstop) hd).elim
  subst ht'
  have hds : ∀ x ∈ kPairs .plain ++ kNeg, (setRegs (PTX.next t) ds vals).regs x = t.regs x :=
    fun x hx => Control.setRegs_get_not_mem _ _ _ _ (hdisj x hx)
  refine ⟨fun i => ?_, fun c' hc' j => ?_, ?_⟩
  · show (setRegs (PTX.next t) ds vals).regs _ = _
    rw [rLoaded, tcDstAt_eq (by rw [hs]; rfl), dS_tcDstS hs,
      dS_setRegs_get hnd (by omega) i.val (by omega), dS_flAll_get hfl (by omega)]
    simp
  · show (setRegs (PTX.next t) ds vals).regs _ = _
    have hne : c' ≠ c := fun h => by subst h; omega
    rw [hds _ (by simp [pairs_mem]), hat.2.1.1 c' hc' j]
    simp [Function.update_of_ne hne]
  · show (setRegs (PTX.next t) ds vals).regs _ = _
    rw [hds _ (by simp [neg_mem])]
    exact hat.2.1.2 (by decide)

private theorem dS_sldw_pc (c : Fin 4) : (Site.sldw c).pc = (Site.sld .plain c).pc := by
  fin_cases c <;> rfl

private theorem dS_sldw {p : Params} {L : Launch} {g : Nat} (c : Fin 4) (v : V) :
    Step0 p L g ⟨.sldw c, v, 1, []⟩ := by
  intro t e u d' ins hat _ hc hf hn
  have hchk := dS_chk_all .plain c
  simp only [dS_chk, Bool.and_eq_true, Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨⟨⟨hld, hpk⟩, hreg⟩, hnx⟩, -⟩, hnk⟩ := hchk
  have hpc : t.pc = (Site.sld .plain c).pc := hat.1.1.trans (dS_sldw_pc c)
  have hsub : t.sub = 1 := hat.1.2.2.1
  cases hs : sAt (Site.sld .plain c).pc with
  | none => rw [hs] at hld; cases hld
  | some ins0 =>
  rw [hs] at hld
  obtain ⟨ds, ta, sh, rfl, hsh, -, -, -⟩ := dS_ldOk_spec hld
  have hc' : kernel.code[(Site.sldw c).pc]? = some ins := hc
  rw [dS_sldw_pc] at hc'
  obtain rfl := Option.some.inj (hc'.symm.trans (sAt_kernel hs))
  have hcont := Control.fires_tcLd_cont hsh hf
  rw [hpc, Control.tcLdWait_plain c] at hcont
  simp only [↓reduceIte, hsub, one_ne_zero] at hcont
  obtain ⟨rfl, rfl⟩ := hcont
  have hd' : d' = ⟨if c.val = 3 then .stat true else .sld .plain (c + 1), v, 0, []⟩ := by
    simp only [code, succ, dataTag, Control.succ, erase, ↓reduceIte, Option.map_some,
      Option.some.injEq] at hn
    rw [← hn]; rfl
  subst hd'
  have hv : ∀ i < 32, ({ PTX.next t with sub := 0 } : TState).regs
      (tcDstS (Site.sld .plain c).pc i) = some (.float .f32 (v.sv c i)) := by
    intro i hi
    have := hat.2.1.1 ⟨i, hi⟩
    rwa [rLoaded, tcDstAt_eq (by rw [hs]; rfl)] at this
  obtain ⟨t1, hrt1, hpc1, -, hpv, hfr⟩ := dS_packs_aux (L := L) (g := g) hpk
    (t0 := { PTX.next t with sub := 0 }) (by simp [PTX.next, hpc]) hat.1.2.1 hv 16 le_rfl
  refine .inl fun t' hrt hst => ?_
  have hk := (rtg_keep hreg (by rw [hpc1]; exact hnx) (dS_after hrt1 hrt hst)).2
  have hneg : t'.regs rNegScale = some (negS p) :=
    (hk _ (by simp [neg_mem])).trans ((dS_neg16 hnk hfr).trans hat.2.1.2.2)
  split
  · exact hneg
  · rename_i h3
    have hc1 : (c + 1).val = c.val + 1 := by
      have h3' : c.val < 3 := by omega
      exact Fin.val_add_one_of_lt (Fin.lt_def.mpr h3')
    refine ⟨?_, fun _ => hneg⟩
    rw [hc1]
    exact dS_prefix (v' := v) hat.2.1.2.1 (fun _ _ => rfl) rfl (dS_hnew hpv)
      (fun c' h j => dS_hold1 hfr c' h j) (fun x hx => hk x (by simp [hx]))

/-- Data step of a score load `sld r c` (all states). -/
private theorem dataStep_sld {p : Params} {L : Launch} {g : Nat} (r : Rd) (c : Fin 4) (v : V)
    (k : Fin 4) (acc : List Value) :
    Step0 p L g ⟨.sld r c, v, k, acc⟩ := by
  refine dstep_canon (fun hi => ?_) ?_
  · simp only [Control.Inv, erase, Site.first, Control.midOk, and_true, or_false] at hi
    obtain ⟨rfl, rfl⟩ := hi; rfl
  · cases r with
    | plain => exact dS_sld_plain c v
    | first => exact dS_sld_fb .first (by decide) c v
    | bias => exact dS_sld_fb .bias (by decide) c v

/-- Data step of the implicit wait `sldw c` of a plain score load (all states). -/
private theorem dataStep_sldw {p : Params} {L : Launch} {g : Nat} (c : Fin 4) (v : V)
    (k : Fin 4) (acc : List Value) :
    Step0 p L g ⟨.sldw c, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  have h1 : k = 1 ∧ acc = [] := by
    simp only [Control.Inv, erase, Site.first, Control.midOk] at hi
    rcases hi with ⟨-, -, h⟩ | h
    · cases h
    · exact h
  obtain ⟨rfl, rfl⟩ := h1
  exact dS_sldw c v ins hat hi hc hf hn


/-! ### Bias loads (`bld b c`): the data step -/

private theorem dK_masked_bytes {a : Value} (h : bfMaskedElem a = true) : a.bytes = 2 := by
  cases a <;> simp [bfMaskedElem] at h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · subst h; rfl

private theorem dK_masked_hv {a : Value} (h : bfMaskedElem a = true) :
    hv16 (maskedReal a).isSome ((maskedReal a).getD 0) = a := by
  cases a <;> simp [bfMaskedElem] at h
  · obtain ⟨rfl, rfl⟩ := h; simp [maskedReal]
  · subst h; simp [maskedReal]

private theorem dK_split_ok {w : Value} (h : biasOk w = true) :
    w.bytes = 4 ∧ bfMaskedElem (splitValue 32 w).1 = true ∧
      bfMaskedElem (splitValue 32 w).2 = true := by
  cases w <;> simp only [biasOk, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
  · rename_i wd x
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    refine ⟨rfl, h1, ?_⟩
    have hs : x >>> 16 = BitVec.ofNat 64 (x.toNat / 2 ^ 16) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]
    simpa [splitValue, hs] using h2
  · rename_i a b
    obtain ⟨h1, h2⟩ := h
    exact ⟨by simp [Value.bytes, dK_masked_bytes h1, dK_masked_bytes h2], h1, h2⟩

private def dK_unpack (lo hi s : Nat) : Instr :=
  ⟨none, .move ⟨.unpack, .int .b 32, [some lo, some hi], [.reg s]⟩⟩

/-- The state after the unpack `lo, hi ← w`. -/
private def dK_st (t : TState) (lo hi : Nat) (w : Value) : TState :=
  PTX.next (setReg (setReg t lo (splitValue 32 w).1) hi (splitValue 32 w).2)

private theorem dK_st_pc (t : TState) (lo hi : Nat) (w : Value) :
    (dK_st t lo hi w).pc = t.pc + 1 := rfl

private theorem dK_st_fault (t : TState) (lo hi : Nat) (w : Value) :
    (dK_st t lo hi w).fault = t.fault := rfl

private theorem dK_st_regs (t : TState) (lo hi : Nat) (w : Value) (r : Nat) :
    (dK_st t lo hi w).regs r = if r = hi then some (splitValue 32 w).2
      else if r = lo then some (splitValue 32 w).1 else t.regs r := by
  simp only [dK_st, PTX.next, setReg, Function.update_apply]

private theorem dK_st_ne {t : TState} {lo hi : Nat} {w : Value} {r : Nat} (h1 : ¬r = lo)
    (h2 : ¬r = hi) : (dK_st t lo hi w).regs r = t.regs r := by
  simp only [dK_st_regs, h1, h2, ↓reduceIte]

private theorem dK_st_lo {t : TState} {lo hi : Nat} {w : Value} (h : ¬lo = hi) :
    (dK_st t lo hi w).regs lo = some (splitValue 32 w).1 := by
  simp only [dK_st_regs, h, ↓reduceIte]

private theorem dK_st_hi {t : TState} {lo hi : Nat} {w : Value} :
    (dK_st t lo hi w).regs hi = some (splitValue 32 w).2 := by
  simp only [dK_st_regs, ↓reduceIte]

private theorem dK_tau_unpack {L : Launch} {g lo hi s : Nat} {w : Value} {t : TState}
    (hcode : kernel.code[t.pc]? = some (dK_unpack lo hi s))
    (hsw : t.pc ∉ Assumptions.swExp2Sites) (hflt : t.fault = none) (hs : t.regs s = some w)
    (hw : biasOk w = true) :
    Tau kernel Assumptions.all L g t (dK_st t lo hi w) := by
  obtain ⟨hb, h1, h2⟩ := dK_split_ok hw
  have hstep := localStep_or_dead (A := Assumptions.all) (L := L) (g := g) hcode rfl hflt rfl
  have he : execLocalA Assumptions.all L g t (dK_unpack lo hi s).op = .ok (dK_st t lo hi w) := by
    rw [Assumptions.execLocalA_all_eq_numeric, Assumptions.execLocalA_eq_nil hsw rfl]
    simp [dK_unpack, dK_st, execLocalA_nil, execLocal, Op.rule, MoveInstr.rule, execMove,
      DType.width, readValue, readReg, hs, hb, dK_masked_bytes h1, dK_masked_bytes h2, bind,
      Except.bind, pure, Except.pure]
  change (match execLocalA Assumptions.all L g t (dK_unpack lo hi s).op with
    | .ok u => Tau kernel Assumptions.all L g t u
    | .error _ => Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t) at hstep
  rwa [he] at hstep

private theorem dK_noSw {pc : Nat} (h : pc < 6059) : pc ∉ Assumptions.swExp2Sites := by
  intro hm
  have hge : ∀ q ∈ Assumptions.swExp2Sites, 6059 ≤ q := by decide
  exact absurd (hge pc hm) (by omega)

/-- The four unpacks after a bias load, run from the post-load state. -/
private theorem dK_core {L : Launch} {g P r0 r1 r2 r3 l0 l1 l2 l3 h0 h1 h2 h3 : Nat}
    {t : TState} {w0 w1 w2 w3 : Value}
    (hc1 : kernel.code[P + 1]? = some (dK_unpack l3 h3 r3))
    (hc2 : kernel.code[P + 2]? = some (dK_unpack l2 h2 r2))
    (hc3 : kernel.code[P + 3]? = some (dK_unpack l1 h1 r1))
    (hc4 : kernel.code[P + 4]? = some (dK_unpack l0 h0 r0))
    (hP : P + 4 < 6059) (hnd : [r0, r1, r2, r3, l0, h0, l1, h1, l2, h2, l3, h3].Nodup)
    (hflt : t.fault = none) (hb : [w0, w1, w2, w3].all biasOk = true) :
    ∃ t4, Relation.ReflTransGen (Tau kernel Assumptions.all L g)
        { setRegs t [r0, r1, r2, r3] [w0, w1, w2, w3] with pc := P + 1, sub := 0, acc := [] } t4 ∧
      t4.pc = P + 5 ∧ t4.fault = none ∧
      (∀ r, r ∉ [r0, r1, r2, r3, l0, h0, l1, h1, l2, h2, l3, h3] → t4.regs r = t.regs r) ∧
      t4.regs l0 = some (splitValue 32 w0).1 ∧ t4.regs h0 = some (splitValue 32 w0).2 ∧
      t4.regs l1 = some (splitValue 32 w1).1 ∧ t4.regs h1 = some (splitValue 32 w1).2 ∧
      t4.regs l2 = some (splitValue 32 w2).1 ∧ t4.regs h2 = some (splitValue 32 w2).2 ∧
      t4.regs l3 = some (splitValue 32 w3).1 ∧ t4.regs h3 = some (splitValue 32 w3).2 := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hb
  obtain ⟨hb0, hb1, hb2, hb3⟩ := hb
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨n01, n02, n03, n04, n05, n06, n07, n08, n09, n0a, n0b⟩,
    ⟨n12, n13, n14, n15, n16, n17, n18, n19, n1a, n1b⟩,
    ⟨n23, n24, n25, n26, n27, n28, n29, n2a, n2b⟩,
    ⟨n34, n35, n36, n37, n38, n39, n3a, n3b⟩,
    ⟨n45, n46, n47, n48, n49, n4a, n4b⟩, ⟨n56, n57, n58, n59, n5a, n5b⟩,
    ⟨n67, n68, n69, n6a, n6b⟩, ⟨n78, n79, n7a, n7b⟩, ⟨n89, n8a, n8b⟩, ⟨n9a, n9b⟩,
    nab, -⟩ := hnd
  have hP1 := dK_noSw (pc := P + 1) (by omega)
  have hP2 := dK_noSw (pc := P + 2) (by omega)
  have hP3 := dK_noSw (pc := P + 3) (by omega)
  have hP4 := dK_noSw (pc := P + 4) (by omega)
  have hr0 : ∀ r, (setRegs t [r0, r1, r2, r3] [w0, w1, w2, w3]).regs r =
      if r = r3 then some w3 else if r = r2 then some w2 else if r = r1 then some w1
      else if r = r0 then some w0 else t.regs r := by
    intro r; simp only [setRegs, setReg, Function.update_apply]
  let t0 : TState :=
    { setRegs t [r0, r1, r2, r3] [w0, w1, w2, w3] with pc := P + 1, sub := 0, acc := [] }
  have hf0 : t0.fault = none := by
    show (setRegs t [r0, r1, r2, r3] [w0, w1, w2, w3]).fault = none
    simp only [setRegs, setReg]; exact hflt
  have ht0 : ∀ r, t0.regs r = _ := hr0
  have e1 := dK_tau_unpack (L := L) (g := g) (t := t0) (w := w3) hc1 hP1 hf0
    (by rw [ht0]; simp) hb3
  have e2 := dK_tau_unpack (L := L) (g := g) (t := dK_st t0 l3 h3 w3) (w := w2) hc2 hP2 hf0
    (by simp only [dK_st_regs, ht0]; split_ifs; rfl) hb2
  have e3 := dK_tau_unpack (L := L) (g := g) (t := dK_st (dK_st t0 l3 h3 w3) l2 h2 w2)
    (w := w1) hc3 hP3 hf0
    (by simp only [dK_st_regs, ht0]; split_ifs; rfl) hb1
  have e4 := dK_tau_unpack (L := L) (g := g)
    (t := dK_st (dK_st (dK_st t0 l3 h3 w3) l2 h2 w2) l1 h1 w1) (w := w0) hc4 hP4 hf0
    (by simp only [dK_st_regs, ht0]; split_ifs; rfl) hb0
  refine ⟨_, .tail (.tail (.tail (.single e1) e2) e3) e4, rfl, hf0, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨a0, a1, a2, a3, b0, c0, b1, c1, b2, c2, b3, c3⟩ := hr
    rw [dK_st_ne b0 c0, dK_st_ne b1 c1, dK_st_ne b2 c2, dK_st_ne b3 c3, ht0]
    simp only [a0, a1, a2, a3, ↓reduceIte]
  · refine ⟨dK_st_lo n45, dK_st_hi, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [dK_st_ne (Ne.symm n46) (Ne.symm n56), dK_st_lo n67]
    · rw [dK_st_ne (Ne.symm n47) (Ne.symm n57), dK_st_hi]
    · rw [dK_st_ne (Ne.symm n48) (Ne.symm n58), dK_st_ne (Ne.symm n68) (Ne.symm n78),
        dK_st_lo n89]
    · rw [dK_st_ne (Ne.symm n49) (Ne.symm n59), dK_st_ne (Ne.symm n69) (Ne.symm n79),
        dK_st_hi]
    · rw [dK_st_ne (Ne.symm n4a) (Ne.symm n5a), dK_st_ne (Ne.symm n6a) (Ne.symm n7a),
        dK_st_ne (Ne.symm n8a) (Ne.symm n9a), dK_st_lo nab]
    · rw [dK_st_ne (Ne.symm n4b) (Ne.symm n5b), dK_st_ne (Ne.symm n6b) (Ne.symm n7b),
        dK_st_ne (Ne.symm n8b) (Ne.symm n9b), dK_st_hi]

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

private def dK_ds (b : Bool) (c : Fin 16) : List Nat :=
  match Control.bldInstr b c with
  | ⟨_, .mem a⟩ => a.regs
  | _ => []

/-- The twelve registers written by the bias load `(b, c)` and its unpacks. -/
private def dK_W (b : Bool) (c : Fin 16) : List Nat :=
  [(dK_ds b c).getD 0 0, (dK_ds b c).getD 1 0, (dK_ds b c).getD 2 0, (dK_ds b c).getD 3 0,
    halfS b c 0, halfS b c 1, halfS b c 2, halfS b c 3, halfS b c 4, halfS b c 5,
    halfS b c 6, halfS b c 7]

/-- Data registers that a bias load `(b, c)` must keep. -/
private def dK_keepO (b : Bool) (c : Fin 16) : List Nat :=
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

private theorem dK_stops {L : Launch} {g : Nat} {t : TState} (hs : stopAt t.pc = true)
    (hf : t.fault = none) : Stops kernel Assumptions.all L g t := by
  unfold stopAt at hs
  cases hsa : sAt t.pc with
  | none => rw [hsa] at hs; cases hs
  | some ins =>
    rcases ins with ⟨gd, op⟩
    cases gd with
    | some _ => rw [hsa] at hs; cases hs
    | none =>
      rw [hsa] at hs
      simp only [Bool.not_eq_true'] at hs
      exact ⟨eventTmpl Assumptions.all L g t op,
        by simp [out, hf, sAt_kernel hsa, guardHolds, hs, pure, Except.pure]⟩

private theorem dK_facts (b : Bool) (c : Fin 16) :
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

private theorem dK_new_half {w : Value} (hw : biasOk w = true) :
    hv16 (maskedReal (splitValue 32 w).1).isSome ((maskedReal (splitValue 32 w).1).getD 0) =
      (splitValue 32 w).1 ∧
    hv16 (maskedReal (splitValue 32 w).2).isSome ((maskedReal (splitValue 32 w).2).getD 0) =
      (splitValue 32 w).2 :=
  ⟨dK_masked_hv (dK_split_ok hw).2.1, dK_masked_hv (dK_split_ok hw).2.2⟩

/-- The halves after the bias load `(b, c)`: chunk `c` fresh, the earlier chunks kept. -/
private theorem dK_halves {b : Bool} {c : Fin 16} {v : V} {t t4 : TState}
    {w0 w1 w2 w3 : Value} (hb : [w0, w1, w2, w3].all biasOk = true)
    (hprev : BiasHalvesPrefix b v c.val t)
    (hfr : ∀ c' : Fin 16, c' ≠ c → ∀ h, t4.regs (halfS b c' h) = t.regs (halfS b c' h))
    (e0 : t4.regs (halfS b c 0) = some (splitValue 32 w0).1)
    (e1 : t4.regs (halfS b c 1) = some (splitValue 32 w0).2)
    (e2 : t4.regs (halfS b c 2) = some (splitValue 32 w1).1)
    (e3 : t4.regs (halfS b c 3) = some (splitValue 32 w1).2)
    (e4 : t4.regs (halfS b c 4) = some (splitValue 32 w2).1)
    (e5 : t4.regs (halfS b c 5) = some (splitValue 32 w2).2)
    (e6 : t4.regs (halfS b c 6) = some (splitValue 32 w3).1)
    (e7 : t4.regs (halfS b c 7) = some (splitValue 32 w3).2) :
    BiasHalvesPrefix b (recordBias v c [w0, w1, w2, w3]) (c.val + 1) t4 := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hb
  obtain ⟨hb0, hb1, hb2, hb3⟩ := hb
  intro c' hc' h
  rw [rBiasHalf_eq]
  by_cases hcc : c' = c
  · subst hcc
    simp only [recordBias, Function.update_self]
    fin_cases h
    · exact e0.trans <| congrArg some (dK_new_half hb0).1.symm
    · exact e1.trans <| congrArg some (dK_new_half hb0).2.symm
    · exact e2.trans <| congrArg some (dK_new_half hb1).1.symm
    · exact e3.trans <| congrArg some (dK_new_half hb1).2.symm
    · exact e4.trans <| congrArg some (dK_new_half hb2).1.symm
    · exact e5.trans <| congrArg some (dK_new_half hb2).2.symm
    · exact e6.trans <| congrArg some (dK_new_half hb3).1.symm
    · exact e7.trans <| congrArg some (dK_new_half hb3).2.symm
  · have hlt : c'.val < c.val := by
      have : c'.val ≠ c.val := fun h' => hcc (Fin.ext h'); omega
    simp only [recordBias, Function.update_of_ne hcc]
    rw [hfr c' hcc h, ← rBiasHalf_eq]
    exact hprev c' hlt h

private theorem dK_keep_pairs {b : Bool} {c : Fin 16} : ∀ x ∈ kPairs (rdOf b), x ∈ dK_keepO b c :=
  fun x hx => by simp [dK_keepO, hx]

private theorem dK_keep_neg {b : Bool} {c : Fin 16} : ∀ x ∈ kNeg, x ∈ dK_keepO b c :=
  fun x hx => by simp [dK_keepO, hx]

private theorem dK_keep_half {b : Bool} {c c' : Fin 16} (h : c' ≠ c) (j : Fin 8) :
    halfS b c' j ∈ dK_keepO b c := by
  simp only [dK_keepO, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_finRange,
    List.mem_map, true_and]
  exact .inr ⟨c', by simpa using h, j, rfl⟩

/-- The data step of a bias load `(b, c)`: a partial element keeps everything; the last element
fills the four registers, whose unpacks give the halves of chunk `c`. -/
private theorem dataStep_bld {p : Params} {L : Launch} {g : Nat} (b : Bool) (c : Fin 16)
    (v : V) (k : Fin 4) (acc : List Value) :
    Step0 p L g ⟨.bld b c, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain ⟨hds, hc1, hc2, hc3, hc4, hP, hnd, hko, hs0, hs5⟩ := dK_facts b c
  change kernel.code[(Site.bld b c).pc]? = some ins at hc
  obtain rfl := Option.some.inj (hc.symm.trans (Control.bldInstr_code b c))
  have hload := Control.bldInstr_isLoad b c
  obtain ⟨a, ha⟩ : ∃ a, Control.bldInstr b c = ⟨none, .mem a⟩ := by
    cases b <;> fin_cases c <;> exact ⟨_, rfl⟩
  rw [ha] at hload hf
  obtain ⟨hkind, hnc, hrule, hsp, hsem, br, bw, hbase⟩ := hload
  have hda : a.regs = dK_ds b c := by simp [dK_ds, ha]
  obtain ⟨acc', bs, he, rfl⟩ := Control.fires_mem_load_cont hrule hsp hbase hkind hsem hnc hf
  obtain ⟨⟨hpc, hflt, hsub, hacc, -, -⟩, ⟨hall, hpre, hhalf, hneg⟩, -⟩ := hat
  change t.pc = (Site.bld b c).pc at hpc
  change t.sub = k.val at hsub
  change t.acc = acc at hacc
  change succ p L g ⟨.bld b c, v, k, acc⟩ e = some (some d') at hn
  simp only [succ, dataTag, he] at hn
  cases hrb : rebuild 3 bs with
  | error f => rw [hrb] at hn; cases hn
  | ok x =>
    rw [hrb] at hn
    by_cases hbx : biasOk x = true
    swap
    · simp [hbx] at hn
    simp only [hbx, ↓reduceIte] at hn
    by_cases hk3 : k.val < 3
    · simp only [hk3, ↓reduceIte, Option.some.injEq] at hn
      subst hn
      have hu : afterLoad t a.regs bs = { t with sub := t.sub + 1, acc := t.acc ++ [x] } := by
        have hl : t.sub + 1 < a.regs.length := by rw [hda, hds, hsub]; simp; omega
        simp [afterLoad, hrb, hl]
      rw [hu]
      refine .inl fun t' hrt _ => ?_
      have hr := rtg_keep (R := []) (keep := kPairs (rdOf b) ++ kHalves b ++ kNeg) rfl
        (by simp [okNext, inR, hpc, hs0]) hrt
      have he' : ∀ x ∈ kPairs (rdOf b) ++ kHalves b ++ kNeg, t'.regs x = t.regs x :=
        fun x hx => hr.2 x hx
      exact ⟨by simp at hall ⊢; exact ⟨hall, hbx⟩,
        pairs_frame hpre (fun x hx => by simp [hx]) he',
        halves_frame hhalf (fun x hx => by simp [hx]) he',
        fun hb => neg_frame (hneg hb) (fun x hx => by simp [hx]) he'⟩
    · simp only [hk3, ↓reduceIte, Option.some.injEq] at hn
      subst hn
      have hk : k.val = 3 := by omega
      have hlen : acc.length = 3 := by
        have := hi; simp only [Control.Inv, erase] at this; omega
      obtain ⟨w0, w1, w2, rfl⟩ : ∃ w0 w1 w2, acc = [w0, w1, w2] := by
        match acc, hlen with
        | [w0, w1, w2], _ => exact ⟨w0, w1, w2, rfl⟩
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hall
      obtain ⟨hb0, hb1, hb2⟩ := hall
      have hu : afterLoad t a.regs bs = { setRegs t (dK_ds b c) [w0, w1, w2, x] with
          pc := (Site.bld b c).pc + 1, sub := 0, acc := [] } := by
        have hlen4 : (dK_ds b c).length = 4 := by rw [hds]; rfl
        simp [afterLoad, hrb, hda, hlen4, hsub, hk, hacc, hpc]
      rw [hu, hds]
      obtain ⟨t4, hrt, hpc4, hf4, hfr, e0, e1, e2, e3, e4, e5, e6, e7⟩ :=
        dK_core (L := L) (g := g) (t := t) (w0 := w0) (w1 := w1) (w2 := w2) (w3 := x)
          hc1 hc2 hc3 hc4 hP hnd hflt
          (by simp [hb0, hb1, hb2, hbx])
      have hfr' : ∀ y ∈ dK_keepO b c, t4.regs y = t.regs y := fun y hy => hfr y (hko y hy)
      refine .inl (SiteMachine.Over.DataStep.of_run hrt
        (dK_stops (by rw [hpc4]; exact hs5) hf4) ?_)
      have hH := dK_halves (v := v) (by simp [hb0, hb1, hb2, hbx]) hhalf
        (fun c' hne j => hfr' _ (dK_keep_half hne j)) e0 e1 e2 e3 e4 e5 e6 e7
      have hp' := pairs_frame hpre dK_keep_pairs hfr'
      have hn' := fun hb => neg_frame (hneg hb) dK_keep_neg hfr'
      by_cases hc15 : c.val = 15
      · have h16 : c.val + 1 = 16 := by omega
        rw [h16] at hH
        simp only [hc15, ↓reduceIte, DataAt0', DataAt0, List.cons_append, List.nil_append]
        exact ⟨hp', hH, hn'⟩
      · simp only [hc15, ↓reduceIte, DataAt0', DataAt0, List.cons_append, List.nil_append]
        have hcv : (c + 1).val = c.val + 1 := by
          rw [Fin.val_add]; simp only [Fin.val_one]; omega
        exact ⟨rfl, hp', by rw [hcv]; exact hH, hn'⟩


/-! ## Data dispatcher -/

private theorem dataStep {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (d : D) : Step0 p L g d := by
  rcases d with ⟨site, v, k, acc⟩
  cases site with
  | sld r c => exact dataStep_sld r c v k acc
  | sldw c => exact dataStep_sldw c v k acc
  | bld b c => exact dataStep_bld b c v k acc
  | ws r => exact dataStep_ws r v k acc
  | wb b => exact dataStep_wb b v k acc
  | pwend r => exact dataStep_pwend r v k acc
  | fence b => exact dataStep_fence b v k acc
  | bsync b => exact dataStep_bsync b v k acc
  | barr b => exact dataStep_barr b v k acc
  | stat pl => exact dataStep_stat pl v k acc
  | narr r => exact dataStep_narr hp r v k acc
  | pst r q => exact dataStep_pst r q v k acc
  | pwst r j => exact dataStep_pwst r j v k acc
  | parr r => exact dataStep_parr r v k acc
  | pws r => exact dataStep_pws r v k acc
  | pel r => exact dataStep_pel r v k acc
  | parr2 r => exact dataStep_parr2 r v k acc
  | setmax | bar1 | word _ | down _ | up _ _ | total _ | vote _ | pre _ | tiles _ | q0 | q1
  | uk | wq | fin _ | finarr | wend _ | barEnd _ | exit _ => exact dT_step rfl


end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data



namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Arith PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open Cert

noncomputable section
set_option maxRecDepth 8192

local macro "dB_cn" : tactic => `(tactic|
  exact dB_canon rfl (fun _ _ h => by cases h) (fun _ _ h => by simp only [Control.midOk] at h))

/-! ## T. The tracked registers: steps that keep them -/

/-- **A tracked step through a closed region**: the event and the region keep the source's
tracked registers, and every successor tracks the same registers with the same values. -/
private theorem tstep_keep {p : Params} {L : Launch} {g : Nat} {d : D}
    (R : List (Nat × Nat)) (keep : List Nat) (hk : trk d.site = keep)
    (hok : regionOk R keep = true)
    (hev : ∀ {t e u} ins, AtD p L g d t → kernel.code[d.site.pc]? = some ins →
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e (some u) →
      okNext R u.pc = true ∧ ∀ r ∈ keep, u.regs r = t.regs r)
    (hD : ∀ {e d'}, succ p L g d e = some (some d') →
      trk d'.site = trk d.site ∧ ∀ r, tbl p L g d'.site d'.v r = tbl p L g d.site d.v r) :
    TrkStep p L g d := by
  intro t e u d' ins hat _ hc hf hn
  obtain ⟨hu, hku⟩ := hev ins hat hc hf
  obtain ⟨htr, htb⟩ := hD hn
  refine .inl fun t' hrt _ _ r hr => ?_
  rw [htr] at hr
  have hr' : r ∈ keep := hk ▸ hr
  rw [(rtg_keep hok hu hrt).2 r hr', hku r hr', htb]
  exact hat.2.2 r hr

/-- Sites that track nothing. -/
private def tN (s : Site) : Bool := (trk s).isEmpty

private theorem tN_ite {c : Bool} {a b : Control.D} (ha : tN a.site = true)
    (hb : tN b.site = true) : tN (Control.D.ite c a b).site = true := by
  unfold Control.D.ite; split <;> assumption

private theorem tN_scanExit {p : Params} {late : Bool} {d : Control.D} {gx cur : BitVec 64} :
    tN (Control.scanExit p late d gx cur).site = true :=
  tN_ite rfl rfl

private theorem tN_loopHead {p : Params} {L : Launch} {g : Nat} {late : Bool} {d : Control.D}
    {grp acc : BitVec 64} : tN (Control.loopHead p L g late d grp acc).site = true :=
  tN_ite tN_scanExit (tN_ite rfl rfl)

private theorem tN_afterTotal {p : Params} {L : Launch} {g : Nat} {k : Epilogue.Scan}
    {d : Control.D} {x : BitVec 64} : tN (Control.afterTotal p L g k d x).site = true := by
  unfold Control.afterTotal
  cases k <;> exact tN_ite (by first | exact tN_scanExit | exact tN_loopHead)
    (by first | exact tN_scanExit | exact tN_loopHead)

private theorem tN_passStart {p : Params} {L : Launch} {g : Nat} {late : Bool} {d : Control.D} :
    tN (Control.passStart p L g late d).site = true := by
  unfold Control.passStart; cases late <;> exact tN_ite rfl rfl

private theorem tN_word32 {v : Value} {f : BitVec 64 → Control.D} {c : Control.D}
    (hf : ∀ x, tN (f x).site = true) (h : Control.word32 v f = some (some c)) :
    tN c.site = true := by
  unfold Control.word32 at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; exact hf _
  · simp at h

private theorem tN_afterTiles {p : Params} {L : Launch} {g : Nat} {d c : Control.D}
    {x : BitVec 64} (h : Control.afterTiles p L g d x = some c) : tN c.site = true := by
  unfold Control.afterTiles at h
  dsimp only at h
  split_ifs at h
  simp only [Option.some.injEq] at h; subst h; exact tN_ite rfl rfl

/-- Sources all of whose successors track nothing. -/
private def tN_src : Site → Bool
  | .setmax | .bar1 | .word _ | .down _ | .up _ _ | .total _ | .vote _ | .pre _ | .tiles _
  | .q0 | .q1 | .uk | .wq | .finarr | .wend _ | .barEnd _ | .exit _ | .ws .first
  | .sld .first _ | .wb false | .bld false _ | .fence false => true
  | _ => false

private theorem tN_ctl {p : Params} {L : Launch} {g : Nat} {s : Site} {v : Control.V}
    {k : Fin 4} {acc : List Value} {e : Event} {c : Control.D} (hs : tN_src s = true)
    (h : Control.succ p L g ⟨s, v, k, acc⟩ e = some (some c)) : tN c.site = true := by
  cases s
  all_goals (try cases ‹Rd›)
  all_goals (try cases ‹Bool›)
  all_goals (try exact absurd hs Bool.false_ne_true)
  all_goals simp only [Control.succ] at h
  all_goals (repeat' split at h)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at h)
  all_goals (try subst h)
  all_goals first
    | contradiction
    | rfl
    | exact tN_passStart
    | exact tN_word32 (fun _ => rfl) h
    | exact tN_word32 (fun _ => tN_afterTotal) h
    | exact tN_ite rfl rfl
    | (obtain ⟨a, ha, hac⟩ := Option.map_eq_some_iff.mp h
       cases hac; exact tN_afterTiles ha)

private theorem tN_step {p : Params} {L : Launch} {g : Nat} {d : D} (hs : tN_src d.site = true) :
    TrkStep p L g d :=
  trkStep_nil fun e d' hn => by
    have h := tN_ctl (s := d.site) (v := d.v.ctl) (k := d.k) (acc := d.acc) hs
      ((over p L g).next (show (code p L g).next d e = some (some d') from hn))
    simp only [tN, List.isEmpty_iff] at h
    exact h

private theorem tstep_canon {p : Params} {L : Launch} {g : Nat} {d : D}
    (hc : Control.Inv (erase d) → d = D.mk' d.site d.v)
    (h : TrkStep p L g (D.mk' d.site d.v)) : TrkStep p L g d := by
  intro t e u d' ins hat hi hcode hf hn
  have heq := hc hi
  rw [heq] at hat hi hcode hf hn
  exact h ins hat hi hcode hf hn

local macro "tk_hD" : tactic => `(tactic| (
  intro e d' hn
  simp only [succ, dataTag, Control.succ, erase] at hn
  (repeat' split at hn) <;>
    (try simp only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq,
      not_true_eq_false] at *) <;>
    subst_vars <;> (try split) <;> exact ⟨rfl, fun _ => rfl⟩))

/-- Each round's region between its P-part sites (no tracked register is written there). -/
private def tk_RP : Rd → List (Nat × Nat)
  | .first => [(4846, 4847), (4860, 4867), (4868, 4874)]
  | .bias => [(6528, 6532), (6545, 6552), (6553, 6558)]
  | .plain => [(7436, 7437), (7450, 7457), (7458, 7463)]

/-- The tracked registers of a round's P part. -/
private def tk_K : Rd → List Nat
  | .first => trkPF
  | .bias => trkPB
  | .plain => trkPP

private theorem tk_RP_okF : regionOk (tk_RP .first) trkPF = true := by decide +kernel
private theorem tk_RP_okB : regionOk (tk_RP .bias) trkPB = true := by decide +kernel
private theorem tk_RP_okP : regionOk (tk_RP .plain) trkPP = true := by decide +kernel

private theorem tk_RP_ok (r : Rd) : regionOk (tk_RP r) (tk_K r) = true := by
  cases r
  exacts [tk_RP_okF, tk_RP_okB, tk_RP_okP]

/-- An event that leaves the thread at `pc + 1` and writes no tracked register. -/
private theorem tk_ev_next {R : List (Nat × Nat)} {keep : List Nat} {pc : Nat} {t u : TState}
    (hpc : t.pc = pc) (hu : u = PTX.next t) (hn : okNext R (pc + 1) = true) :
    okNext R u.pc = true ∧ ∀ r ∈ keep, u.regs r = t.regs r := by
  subst hu
  exact ⟨by simpa [PTX.next, hpc] using hn, fun _ _ => rfl⟩

private theorem trk_ws {p : Params} {L : Launch} {g : Nat} (r : Rd) (v : V) (k : Fin 4)
    (acc : List Value) : TrkStep p L g ⟨.ws r, v, k, acc⟩ := by
  cases r
  · exact tN_step rfl
  · refine tstep_keep [(5110, 5112)] [7251, 7256, 7257] rfl (by decide +kernel)
        (fun ins hat hc hf => ?_) (by tk_hD)
    exact dA_ev_wait (pc := 5109) hc Shard4.code_mbarWait_37 hf hat.1.1 (by decide +kernel)
      (by decide +kernel)
  · refine tstep_keep [(6677, 6679)] [7255, 7256, 7257] rfl (by decide +kernel)
        (fun ins hat hc hf => ?_) (by tk_hD)
    exact dA_ev_wait (pc := 6676) hc Shard5.code_mbarWait_40 hf hat.1.1 (by decide +kernel)
      (by decide +kernel)

private theorem trk_wb {p : Params} {L : Launch} {g : Nat} (b : Bool) (v : V) (k : Fin 4)
    (acc : List Value) : TrkStep p L g ⟨.wb b, v, k, acc⟩ := by
  cases b
  · exact tN_step rfl
  · refine tstep_keep [(5182, 5189)] [7251, 7256, 7257] rfl (by decide +kernel)
        (fun ins hat hc hf => ?_) (by tk_hD)
    exact dA_ev_wait (pc := 5181) hc Shard4.code_mbarWait_38 hf hat.1.1 (by decide +kernel)
      (by decide +kernel)

private theorem trk_fence {p : Params} {L : Launch} {g : Nat} (b : Bool) (v : V) (k : Fin 4)
    (acc : List Value) : TrkStep p L g ⟨.fence b, v, k, acc⟩ := by
  cases b
  · exact tN_step rfl
  · refine tstep_keep [(5270, 5271)] [7251, 7256, 7257] rfl (by decide +kernel)
        (fun ins hat hc hf => ?_) (by tk_hD)
    obtain ⟨-, hu⟩ := site_fence_proxy hc Shard4.code_fence_2 hf
    exact tk_ev_next (pc := 5269) hat.1.1 (Option.some.inj hu) (by decide +kernel)

private theorem trk_stat {p : Params} {L : Launch} {g : Nat} (pl : Bool) (v : V) (k : Fin 4)
    (acc : List Value) : TrkStep p L g ⟨.stat pl, v, k, acc⟩ := by
  refine tstep_canon (by dB_cn) ?_
  refine tstep_keep (p := p) (L := L) (g := g) (d := D.mk' (.stat pl) v) [] (if pl then trkSP else
      trkSB)
    (by cases pl <;> rfl) rfl (fun ins hat hc hf => ?_) (by cases pl <;> tk_hD)
  cases pl
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_store_12)
    obtain ⟨-, hu⟩ := Control.fires_mem_store_cont rfl rfl rfl rfl rfl rfl hat.1.2.2.1 hf
    exact tk_ev_next (pc := 5682) hat.1.1 hu (by decide +kernel)
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_store_13)
    obtain ⟨-, hu⟩ := Control.fires_mem_store_cont rfl rfl rfl rfl rfl rfl hat.1.2.2.1 hf
    exact tk_ev_next (pc := 6890) hat.1.1 hu (by decide +kernel)

private theorem trk_fin {p : Params} {L : Launch} {g : Nat} (j : Fin 2) (v : V) (k : Fin 4)
    (acc : List Value) : TrkStep p L g ⟨.fin j, v, k, acc⟩ := by
  refine tstep_canon (by dB_cn) ?_
  refine tstep_keep [] [7256, 7257] (by fin_cases j <;> rfl) rfl (fun ins hat hc hf => ?_)
    (by fin_cases j <;> tk_hD)
  fin_cases j
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_store_14)
    obtain ⟨-, hu⟩ := Control.fires_mem_store_cont rfl rfl rfl rfl rfl rfl hat.1.2.2.1 hf
    exact tk_ev_next (pc := 7614) hat.1.1 hu (by decide +kernel)
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_store_15)
    obtain ⟨-, hu⟩ := Control.fires_mem_store_cont rfl rfl rfl rfl rfl rfl hat.1.2.2.1 hf
    exact tk_ev_next (pc := 7615) hat.1.1 hu (by decide +kernel)

private theorem trk_pwst {p : Params} {L : Launch} {g : Nat} (r : Rd) (j : Fin 2) (v : V)
    (k : Fin 4) (acc : List Value) : TrkStep p L g ⟨.pwst r j, v, k, acc⟩ := by
  refine tstep_keep (p := p) (L := L) (g := g) (d := ⟨.pwst r j, v, k, acc⟩) (tk_RP r) (tk_K r)
    (by cases r <;> fin_cases j <;> rfl) (tk_RP_ok r) (fun ins hat hc hf => ?_)
    (by cases r <;> rcases j with ⟨_ | _ | j, hj⟩ <;> first | (exfalso; omega) | tk_hD)
  cases r <;> fin_cases j
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_22)
    obtain ⟨_, hu⟩ := Control.fires_tcWaitSt_cont hf
    exact tk_ev_next (pc := 4845) hat.1.1 hu (by decide +kernel)
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_24)
    obtain ⟨_, hu⟩ := Control.fires_tcWaitSt_cont hf
    exact tk_ev_next (pc := 4857) hat.1.1 hu (by decide +kernel)
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_32)
    obtain ⟨_, hu⟩ := Control.fires_tcWaitSt_cont hf
    exact tk_ev_next (pc := 6527) hat.1.1 hu (by decide +kernel)
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_34)
    obtain ⟨_, hu⟩ := Control.fires_tcWaitSt_cont hf
    exact tk_ev_next (pc := 6542) hat.1.1 hu (by decide +kernel)
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_42)
    obtain ⟨_, hu⟩ := Control.fires_tcWaitSt_cont hf
    exact tk_ev_next (pc := 7435) hat.1.1 hu (by decide +kernel)
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_44)
    obtain ⟨_, hu⟩ := Control.fires_tcWaitSt_cont hf
    exact tk_ev_next (pc := 7447) hat.1.1 hu (by decide +kernel)

private theorem trk_pws {p : Params} {L : Launch} {g : Nat} (r : Rd) (v : V) (k : Fin 4)
    (acc : List Value) : TrkStep p L g ⟨.pws r, v, k, acc⟩ := by
  refine tstep_keep (p := p) (L := L) (g := g) (d := ⟨.pws r, v, k, acc⟩) (tk_RP r) (tk_K r)
    (by cases r <;> rfl) (tk_RP_ok r) (fun ins hat hc hf => ?_) (by cases r <;> tk_hD)
  have hm : ∀ t, readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) :=
    fun _ => by pcc_close [readBits, truncBits, pure, Except.pure]
  have hmem : electMember (BitVec.ofNat 64 (2 ^ 32 - 1)).toNat (laneOf L g) := by
    have hlt : laneOf L g < 32 := Nat.mod_lt _ (by decide)
    generalize laneOf L g = l at hlt ⊢
    interval_cases l <;> decide
  cases r
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_bar_6)
    obtain ⟨_, _, ho⟩ := site_warp_bar Shard4.code_bar_6 Shard4.code_bar_6 (hm _) hmem hf
    exact tk_ev_next (pc := 4858) hat.1.1 (Option.some.inj ho) (by decide +kernel)
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_bar_9)
    obtain ⟨_, _, ho⟩ := site_warp_bar Shard5.code_bar_9 Shard5.code_bar_9 (hm _) hmem hf
    exact tk_ev_next (pc := 6543) hat.1.1 (Option.some.inj ho) (by decide +kernel)
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_bar_11)
    obtain ⟨_, _, ho⟩ := site_warp_bar Shard5.code_bar_11 Shard5.code_bar_11 (hm _) hmem hf
    exact tk_ev_next (pc := 7448) hat.1.1 (Option.some.inj ho) (by decide +kernel)

private theorem tk_ev_elect {R : List (Nat × Nat)} {keep : List Nat} {pc d q : Nat}
    {t u : TState} {v1 v2 : Value} (hpc : t.pc = pc)
    (hu : u = PTX.next (setReg (setReg t d v1) q v2)) (hn : okNext R (pc + 1) = true)
    (hd : keep.contains d = false) (hq : keep.contains q = false) :
    okNext R u.pc = true ∧ ∀ r ∈ keep, u.regs r = t.regs r := by
  subst hu
  refine ⟨by simpa [PTX.next, setReg, hpc] using hn, fun r hr => ?_⟩
  have h1 : r ≠ d := by rintro rfl; rw [List.contains_iff_mem.mpr hr] at hd; cases hd
  have h2 : r ≠ q := by rintro rfl; rw [List.contains_iff_mem.mpr hr] at hq; cases hq
  simp [PTX.next, setReg, Function.update_of_ne h1, Function.update_of_ne h2]

private theorem trk_pel {p : Params} {L : Launch} {g : Nat} (r : Rd) (v : V) (k : Fin 4)
    (acc : List Value) : TrkStep p L g ⟨.pel r, v, k, acc⟩ := by
  refine tstep_keep (p := p) (L := L) (g := g) (d := ⟨.pel r, v, k, acc⟩) (tk_RP r) (tk_K r)
      (by cases r <;> rfl)
    (tk_RP_ok r) (fun ins hat hc hf => ?_) (by cases r <;> tk_hD)
  cases r
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_elect_58)
    obtain ⟨_, _, _, -, hu⟩ := Control.fires_elect_cont hf
    exact tk_ev_elect (pc := 4859) hat.1.1 hu (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_elect_59)
    obtain ⟨_, _, _, -, hu⟩ := Control.fires_elect_cont hf
    exact tk_ev_elect (pc := 6544) hat.1.1 hu (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_elect_60)
    obtain ⟨_, _, _, -, hu⟩ := Control.fires_elect_cont hf
    exact tk_ev_elect (pc := 7449) hat.1.1 hu (by decide +kernel) (by decide +kernel)
        (by decide +kernel)

private theorem trk_parr2 {p : Params} {L : Launch} {g : Nat} (r : Rd) (v : V) (k : Fin 4)
    (acc : List Value) : TrkStep p L g ⟨.parr2 r, v, k, acc⟩ := by
  refine tstep_keep (p := p) (L := L) (g := g) (d := ⟨.parr2 r, v, k, acc⟩) (tk_RP r) (tk_K r)
      (by cases r <;> rfl)
    (tk_RP_ok r) (fun ins hat hc hf => ?_) (by cases r <;> tk_hD)
  cases r
  · exact dA_ev_arrive (pc := 4867) hc Shard4.code_mbarArrive_12 hf hat.1.1
      (by decide +kernel) (by decide +kernel)
  · exact dA_ev_arrive (pc := 6552) hc Shard5.code_mbarArrive_15 hf hat.1.1
      (by decide +kernel) (by decide +kernel)
  · exact dA_ev_arrive (pc := 7457) hc Shard5.code_mbarArrive_17 hf hat.1.1
      (by decide +kernel) (by decide +kernel)

/-- The score loads of a Bias or plain round write no tracked register. -/
private def tS_chk (r : Rd) (c : Fin 4) : Bool :=
  match sAt (Site.sld r c).pc with
  | some ins => dS_ldOk (trk (.sld r c)) ins
  | none => false

private theorem tS_chk_bias (c : Fin 4) : tS_chk .bias c = true := by
  revert c; decide +kernel
private theorem tS_chk_plain (c : Fin 4) : tS_chk .plain c = true := by
  revert c; decide +kernel

private theorem trk_sld_bias {p : Params} {L : Launch} {g : Nat} (c : Fin 4) (v : V) :
    TrkStep p L g (D.mk' (.sld .bias c) v) := by
  refine tstep_keep (p := p) (L := L) (g := g) (d := D.mk' (.sld .bias c) v) [(5113, 5181)] [7251,
      7256, 7257] rfl
    (by decide +kernel) (fun {t _ _} ins hat hc hf => ?_) (by tk_hD)
  have hpc : t.pc = (Site.sld .bias c).pc := hat.1.1
  have hchk := tS_chk_bias c
  unfold tS_chk at hchk
  cases hs : sAt (Site.sld .bias c).pc with
  | none => rw [hs] at hchk; cases hchk
  | some ins0 =>
  rw [hs] at hchk
  obtain ⟨ds, ta, sh, rfl, hsh, -, -, hdisj⟩ := dS_ldOk_spec hchk
  obtain rfl := Option.some.inj (hc.symm.trans (sAt_kernel hs))
  have hcont := Control.fires_tcLd_cont hsh hf
  rw [hpc, Control.tcLdWait_first_bias .bias c (by decide)] at hcont
  simp only [Bool.false_eq_true, ↓reduceIte] at hcont
  obtain ⟨a, vals, -, -, rfl⟩ := hcont
  refine ⟨?_, fun x hx => Control.setRegs_get_not_mem _ _ _ _ (hdisj x hx)⟩
  rw [(Control.setRegs_skel _ _ _).1]
  simp only [PTX.next, hpc]
  fin_cases c <;> decide +kernel

private theorem trk_sld_plain {p : Params} {L : Launch} {g : Nat} (c : Fin 4) (v : V) :
    TrkStep p L g (D.mk' (.sld .plain c) v) := by
  refine tstep_keep (p := p) (L := L) (g := g) (d := D.mk' (.sld .plain c) v) [] [7255, 7256,
      7257] rfl rfl
    (fun {t _ _} ins hat hc hf => ?_) (by tk_hD)
  have hpc : t.pc = (Site.sld .plain c).pc := hat.1.1
  have hsub : t.sub = 0 := hat.1.2.2.1
  have hchk := tS_chk_plain c
  unfold tS_chk at hchk
  cases hs : sAt (Site.sld .plain c).pc with
  | none => rw [hs] at hchk; cases hchk
  | some ins0 =>
  rw [hs] at hchk
  obtain ⟨ds, ta, sh, rfl, hsh, -, -, hdisj⟩ := dS_ldOk_spec hchk
  obtain rfl := Option.some.inj (hc.symm.trans (sAt_kernel hs))
  have hcont := Control.fires_tcLd_cont hsh hf
  rw [hpc, Control.tcLdWait_plain c] at hcont
  simp only [↓reduceIte, ← hpc, hsub] at hcont
  obtain ⟨a, vals, -, -, rfl⟩ := hcont
  refine ⟨?_, fun x hx => Control.setRegs_get_not_mem _ _ _ _ (hdisj x hx)⟩
  show okNext [] t.pc = true
  rw [hpc]
  fin_cases c <;> decide +kernel

private theorem trk_sld {p : Params} {L : Launch} {g : Nat} (r : Rd) (c : Fin 4) (v : V)
    (k : Fin 4) (acc : List Value) : TrkStep p L g ⟨.sld r c, v, k, acc⟩ := by
  cases r
  · exact tN_step rfl
  · exact tstep_canon (by dB_cn) (trk_sld_bias c v)
  · exact tstep_canon (by dB_cn) (trk_sld_plain c v)

private theorem bld_keep_disj :
    ∀ c : Fin 16, ∀ x ∈ [7251, 7256, 7257], x ∉ dK_ds true c := by
  decide +kernel

private theorem trk_bld {p : Params} {L : Launch} {g : Nat} (b : Bool) (c : Fin 16) (v : V)
    (k : Fin 4) (acc : List Value) : TrkStep p L g ⟨.bld b c, v, k, acc⟩ := by
  cases b
  · exact tN_step rfl
  refine tstep_keep (p := p) (L := L) (g := g) (d := ⟨.bld true c, v, k, acc⟩) [(5190, 5269)]
      [7251, 7256, 7257] rfl
    (by decide +kernel) (fun {t _ _} ins hat hc hf => ?_) (by tk_hD)
  obtain ⟨-, -, -, -, -, -, -, -, hs0, -⟩ := dK_facts true c
  change kernel.code[(Site.bld true c).pc]? = some ins at hc
  obtain rfl := Option.some.inj (hc.symm.trans (Control.bldInstr_code true c))
  have hload := Control.bldInstr_isLoad true c
  obtain ⟨a, ha⟩ : ∃ a, Control.bldInstr true c = ⟨none, .mem a⟩ := by
    fin_cases c <;> exact ⟨_, rfl⟩
  rw [ha] at hload hf
  obtain ⟨hkind, hnc, hrule, hsp, hsem, br, bw, hbase⟩ := hload
  have hda : a.regs = dK_ds true c := by simp [dK_ds, ha]
  obtain ⟨acc', bs, -, rfl⟩ := Control.fires_mem_load_cont hrule hsp hbase hkind hsem hnc hf
  have hpc : t.pc = (Site.bld true c).pc := hat.1.1
  have hkd : ∀ x ∈ [7251, 7256, 7257], x ∉ dK_ds true c := bld_keep_disj c
  have h0 : okNext [(5190, 5269)] t.pc = true := by
    simp only [okNext, hpc, hs0, Bool.or_true]
  unfold afterLoad
  split
  · exact ⟨h0, fun _ _ => rfl⟩
  · split
    · exact ⟨h0, fun _ _ => rfl⟩
    · refine ⟨?_, fun x hx => Control.setRegs_get_not_mem _ _ _ _ (hda ▸ hkd x hx)⟩
      show okNext [(5190, 5269)] (t.pc + 1) = true
      rw [hpc]
      fin_cases c <;> decide +kernel


/-- **The tracked-register step of every site**. -/
private theorem trkStep {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (hw : g % L.block / 32 < 8) (d : D) : TrkStep p L g d := by
  rcases d with ⟨site, v, k, acc⟩
  cases site with
  | sld r c => exact trk_sld r c v k acc
  | sldw c => exact trkStep_sldw hp hg hw c v k acc
  | bld b c => exact trk_bld b c v k acc
  | ws r => exact trk_ws r v k acc
  | wb b => exact trk_wb b v k acc
  | fence b => exact trk_fence b v k acc
  | stat pl => exact trk_stat pl v k acc
  | pwst r j => exact trk_pwst r j v k acc
  | pws r => exact trk_pws r v k acc
  | pel r => exact trk_pel r v k acc
  | parr2 r => exact trk_parr2 r v k acc
  | fin j => exact trk_fin j v k acc
  | bsync b =>
    cases b
    · exact trkStep_bsync_false hp hg hw v k acc
    · exact trkStep_bsync_true hp hg hw v k acc
  | barr b =>
    cases b
    · exact trkStep_barr_false hp hg hw v k acc
    · exact trkStep_barr_true hp hg hw v k acc
  | narr r =>
    cases r
    · exact trkStep_narr_first hp hg hw v k acc
    · exact trkStep_narr_bias hp hg hw v k acc
    · exact trkStep_narr_plain hp hg hw v k acc
  | pst r q =>
    cases r
    · exact trkStep_pst_first hp hg hw q v k acc
    · exact trkStep_pst_bias hp hg hw q v k acc
    · exact trkStep_pst_plain hp hg hw q v k acc
  | parr r =>
    cases r
    · exact trkStep_parr_first hp hg hw v k acc
    · exact trkStep_parr_bias hp hg hw v k acc
    · exact trkStep_parr_plain hp hg hw v k acc
  | pwend r =>
    cases r
    · exact trkStep_pwend_first hp hg hw v k acc
    · exact trkStep_pwend_bias hp hg hw v k acc
    · exact trkStep_pwend_plain hp hg hw v k acc
  | setmax | bar1 | word _ | down _ | up _ _ | total _ | vote _ | pre _ | tiles _ | q0 | q1
  | uk | wq | finarr | wend _ | barEnd _ | exit _ => exact tN_step rfl


/-! ## Top-level `Data.shape`, `Data.stepAt` and `Data.warpCode_stepAt` -/

/-- **Event-shape theorem for the softmax data machine (`Ev`)**, from `Control.shape`. -/
public theorem shape {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : AtD p L g d t) (hi : Control.Inv (erase d))
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev p L g d e :=
  Control.shape hp hg hat.1 hi hc hf

/-- Every data site obeys its step obligation (`hw`: the softmax warp bound, as for
`Control.stepAt`). -/
public theorem stepAt {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (hw : g % L.block / 32 < 8) (d : D) : (code p L g).StepAt d :=
  (over p L g).stepAtC (Control.stepAt hp hg hw) (dataStepC (dataStep hp d) (trkStep hp hg hw d))

/-- **A strict softmax data step with a carried invariant**: from the control machine's
local-fault landings (`Control.stepAtL`), an unfaulted run of every continuing post-state to a
non-local site instruction whose guard holds at a state satisfying `Q` (`hl`), and the absence of
undefined behaviour at a concrete control state of the successor satisfying `Q` (`hsite`). -/
public theorem stepForQ {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (hw : g % L.block / 32 < 8) {d : D} {e : Event} {d0 : D}
    (hn : (code p L g).next d e = some (some d0)) {Q : TState → Prop}
    (hl : ∀ {t u : TState} (ins : Instr), (code p L g).AtD d t → (code p L g).inv d →
      kernel.code[(code p L g).pc d]? = some ins → Q t →
      Fires ((code p L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e (some u) →
      ∃ t' ins', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧
        t'.fault = none ∧ kernel.code[t'.pc]? = some ins' ∧ ins'.op.isLocal = false ∧
        guardHolds t' ins'.guard = .ok true ∧ Q t')
    (hsite : ∀ t', (Control.code p L g).AtD (erase d0) t' → (Control.code p L g).inv (erase d0) →
      Q t' → ∀ f, out kernel Assumptions.all L g t' ≠ .ev (.ub f)) :
    (code p L g).StepForQ Q (fun _ => True) d e :=
  SiteMachine.Over.stepForQ_of_ctlL (over p L g) (Control.stepAt hp hg hw)
    (Control.stepAtL hp hg hw (erase d)) (dataStepC (dataStep hp d) (trkStep hp hg hw d)) hn hl
    hsite

/-- The warp-bounded data machine obeys every step obligation (its invariant carries `hw`). -/
public theorem warpCode_stepAt {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (d : D) : (warpCode p L g).StepAt d where
  site hi := (stepAt hp hg hi.2 d).site hi.1
  step ins hat hi hc hf := by
    rcases (stepAt hp hg hi.2 d).step ins hat hi.1 hc hf with
      (h | ⟨d', t', hn, hr, hgd⟩) | h
    · exact .inl (.inl h)
    · refine .inl (.inr ⟨d', t', hn, hr, ?_⟩)
      rcases hgd with ⟨ha, hi'⟩ | hub
      · exact .inl ⟨ha, hi', hi.2⟩
      · exact .inr hub
    · exact .inr h

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data



/-! # The softmax data machine follows the control machine (`Data.keep`)

Where the control machine steps, the data machine steps to a state erasing to the control
successor, given the data checks of the event (`Keep`): a score load returns `f32` numbers only
and a Bias word read rebuilds to a value the machine accepts (`biasOk`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.V5

noncomputable section

variable {p : Params} {L : Launch} {g : Nat}

/-- The data checks of an event at a data state. -/
@[expose] def Keep (d : D) (e : Event) : Prop :=
  (∀ a vals sh, e.kind = .tc (.ld a vals sh) → (flAll vals).isSome = true) ∧
  (∀ b c a bs x, d.site = .bld b c → e.kind = .rd a bs → rebuild 3 bs = .ok x →
    biasOk x = true)

theorem erase_afterRound (p : Params) (L : Launch) (g : Nat) (d : D) (r : Rd) :
    erase (afterRound p L g d r) = Control.afterRound p L g (erase d) r := by
  unfold afterRound
  generalize Control.afterRound p L g (erase d) r = c
  cases c with | mk s v k acc => cases v; rfl

/-- **The data machine follows where the control machine does**, under `Keep`. -/
theorem keep {d : D} {e : Event} {c' : Control.D}
    (hc : Control.succ p L g (erase d) e = some (some c')) (hk : Keep d e) :
    ∃ d', succ p L g d e = some (some d') ∧ erase d' = c' := by
  obtain ⟨hld, hb⟩ := hk
  obtain ⟨site, v, k, acc⟩ := d
  unfold succ
  cases ht : dataTag site with
  | none =>
    change Control.succ p L g ⟨site, v.ctl, k, acc⟩ e = _ at hc
    have : erase ⟨site, v, k, acc⟩ = ⟨site, v.ctl, k, acc⟩ := rfl
    simp only
    rw [this, hc]
    exact ⟨_, rfl, erase_liftCtl _ _⟩
  | some tag =>
    rcases tag with ⟨r, cc⟩ | ⟨b, cc⟩ | r
    · have hs : site = .sld r cc := by
        cases site
        all_goals simp [dataTag] at ht
        rw [ht.1, ht.2]
      subst hs
      change Control.succ p L g ⟨.sld r cc, v.ctl, k, acc⟩ e = _ at hc
      cases he : e.kind with
      | tc tk =>
        cases tk with
        | ld a vals sh =>
          obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.mp (hld a vals sh he)
          simp only [Control.succ, he] at hc
          simp only [hxs]
          cases r <;> simp only [Option.some.injEq] at hc ⊢ <;> subst hc <;> exact ⟨_, rfl, rfl⟩
        | _ => simp [Control.succ, he] at hc
      | _ => simp [Control.succ, he] at hc
    · have hs : site = .bld b cc := by
        cases site
        all_goals simp [dataTag] at ht
        rw [ht.1, ht.2]
      subst hs
      change Control.succ p L g ⟨.bld b cc, v.ctl, k, acc⟩ e = _ at hc
      cases he : e.kind with
      | rd a bs =>
        cases hr : rebuild 3 bs with
        | error f => simp [Control.succ, he, hr] at hc
        | ok x =>
          have hx := hb b cc a bs x rfl he hr
          simp only [Control.succ, he, hr] at hc
          simp only [hr, hx, ite_true]
          by_cases hk : k.val < 3
          · simp only [hk, ite_true, Option.some.injEq] at hc ⊢
            subst hc; exact ⟨_, rfl, rfl⟩
          · simp only [hk, ite_false, Option.some.injEq] at hc ⊢
            subst hc; exact ⟨_, rfl, rfl⟩
      | _ => simp [Control.succ, he] at hc
    · have hs : site = .pwend r := by
        cases site
        all_goals simp [dataTag] at ht
        rw [ht]
      subst hs
      change Control.succ p L g ⟨.pwend r, v.ctl, k, acc⟩ e = _ at hc
      cases he : e.kind with
      | wait l par ok acq sc =>
        simp only [Control.succ, he, Option.some.injEq] at hc
        subst hc
        cases ok
        · exact ⟨_, rfl, rfl⟩
        · exact ⟨_, rfl, erase_afterRound p L g _ r⟩
      | _ => simp [Control.succ, he] at hc

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data

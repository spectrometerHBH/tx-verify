-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
public import Kernels.TmlFa4Fwd.Proof.Ref.Softmax
public import Kernels.TmlFa4Fwd.Proof.Ref.Correction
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
public import Lemmas.V5.Cert.SymExec
public import Lemmas.V5.Cert.UnrollCheck

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Control
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Arith PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open Cert

noncomputable section
set_option maxRecDepth 8192
set_option maxRecDepth 8192

/-! ## 0. Post-event obligations with local-fault landings (`PostL`) -/

/-- `Step.Post` with `GoodF` landings. -/
@[expose] def PostL (C : SiteMachine .deferred kernel Assumptions.all L g) (d : C.D) (e : Event)
    (u : TState) : Prop :=
  C.next d e = some none ∨
  (∃ d' path t', C.next d e = some (some d') ∧ checkCodeTable kernel path ∧
    execPath Assumptions.all L g path u = some t' ∧ GoodF C d' t') ∨
  (C.next d e = none ∧ UbEnd kernel Assumptions.all L g u)

theorem PostL.stop {C : SiteMachine .deferred kernel Assumptions.all L g} {d : C.D}
    {e : Event} {u : TState} (h : C.next d e = some none) : PostL C d e u := .inl h

theorem PostL.lands {C : SiteMachine .deferred kernel Assumptions.all L g} {d d' : C.D}
    {e : Event} {u : TState} {path : List (Nat × Instr)} (hn : C.next d e = some (some d'))
    (ht : checkCodeTable kernel path) (hl : Step.Lands C path d' u) : PostL C d e u := by
  obtain ⟨t', hx, ha, hi⟩ := hl
  exact .inr (.inl ⟨d', path, t', hn, ht, hx, .inl ⟨ha, hi⟩⟩)

theorem PostL.here {C : SiteMachine .deferred kernel Assumptions.all L g} {d d' : C.D}
    {e : Event} {u : TState} (hn : C.next d e = some (some d')) (ha : C.AtD d' u)
    (hi : C.inv d') : PostL C d e u :=
  .lands (path := []) hn checkCodeTable_nil ⟨u, rfl, ha, hi⟩

theorem PostL.dead {C : SiteMachine .deferred kernel Assumptions.all L g} {d : C.D}
    {e : Event} {u : TState} (hn : C.next d e = none) (hd : UbEnd kernel Assumptions.all L g u) :
    PostL C d e u := .inr (.inr ⟨hn, hd⟩)

theorem PostL.fault {C : SiteMachine .deferred kernel Assumptions.all L g} {d : C.D}
    {e : Event} {u : TState} {f : Fault} (hn : C.next d e = none) (hf : u.fault = some f) :
    PostL C d e u :=
  .dead hn ⟨u, f, .refl, out_fault hf⟩

theorem PostL.good {C : SiteMachine .deferred kernel Assumptions.all L g} {d d' : C.D}
    {e : Event} {u t' : TState} {path : List (Nat × Instr)} (hn : C.next d e = some (some d'))
    (ht : checkCodeTable kernel path) (hx : execPath Assumptions.all L g path u = some t')
    (hg : GoodF C d' t') : PostL C d e u :=
  .inr (.inl ⟨d', path, t', hn, ht, hx, hg⟩)

/-- `Step.stepAt_of_post` with `PostL`. -/
theorem stepAtL_of_post {C : SiteMachine .deferred kernel Assumptions.all L g} {d : C.D}
    {ins : Instr} (hcode : kernel.code[C.pc d]? = some ins) (hloc : ins.op.isLocal = false)
    (hguard : C.guardOk d ins.guard)
    (hpost : ∀ {t e u}, C.AtD d t → C.inv d →
      Fires (C.pc d) (eventTmpl Assumptions.all L g t ins.op) e (some u) → PostL C d e u) :
    StepAtL C d where
  site := fun _ => ⟨ins, hcode, hloc, hguard⟩
  step := by
    intro t e u ins' ha hi hc hf
    obtain rfl : ins' = ins := Option.some.inj (hc.symm.trans hcode)
    rcases hpost ha hi hf with hn | ⟨d', path, t', hn, ht, hx, hg⟩ | hd
    · exact .inl (.inl hn)
    · exact .inl (.inr ⟨d', t', hn, run_rtg (runPath_generic ht hx), hg⟩)
    · exact .inr hd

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
@[expose] def isStraightLocal : Op → Bool
  | .bra .. | .brx .. => false
  | op => op.isLocal

@[expose] def checkCtlSkip (shard : List Instr) (basePc lo hi : Nat) (keep : List Nat) : Bool :=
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
         FaultAt kernel Assumptions.all L g t') := by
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
            exact ⟨t, .refl, .inr ⟨⟨f, by rw [hout, hex]⟩, .inr ⟨_, hcode, .inl hloc⟩⟩⟩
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

theorem rStart_eq :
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

theorem rBatch0_eq : dstAt 3101 = 7247 :=
  dstAt_shard Shard3.shardCode_ok (by decide) (by kernel_rfl)

theorem rS4_eq :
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

theorem rS4b_eq :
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

theorem rS4c_eq :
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

theorem rS5_eq :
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

theorem rS5b_eq :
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

theorem rBiasAddr1_eq (i : Fin 14) : dstAt (3312 + 4 * i.val) = 2794 + 4 * i.val := by
  have hall := dstAt_shard_all Shard4.shardCode_ok
    (ps := (List.finRange 14).map fun k => (3312 + 4 * k.val, 2794 + 4 * k.val))
    (by decide +kernel)
  exact hall _ _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

theorem rBiasAddr2_eq (i : Fin 14) : dstAt (5049 + 4 * i.val) = 3982 + 4 * i.val := by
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

theorem stg_bar_tval (L : Launch) (g : Nat) :
    (truncBits 32 (sel (stg L g) (i32 12) (i32 11))).toNat = if stg L g then 12 else 11 := by
  cases stg L g <;> decide

theorem stg_bar_tlt (L : Launch) (g : Nat) :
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

theorem readBits_w32 {L : Launch} {g : Nat} {t : TState} {r : Nat} {x : BitVec 64}
    (hr : t.regs r = some (w32 x)) : readBits L g t 32 (.reg r) = .ok (truncBits 32 x) := by
  simp [readBits, readReg, hr, w32, bind, Except.bind, pure, Except.pure]

theorem fires_mem_load_rdOrUb {L : Launch} {g pc base w : Nat} {sp : Space}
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

theorem fires_mem_store_wrOrUb {L : Launch} {g pc : Nat} {a : MemAccess} {t : TState}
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

theorem fires_tcLd_orUb {L : Launch} {g pc ta : Nat} {ds : List Nat} {sh : TcShape}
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

theorem fires_tcSt_orUb {L : Launch} {g pc ta : Nat} {ss : List Opnd} {sh : TcShape}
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

theorem fires_tcWaitSt_orUb {L : Launch} {g pc : Nat} {t : TState} {e : Event}
    {o : Option TState} (hf : Fires pc (eventTmpl Assumptions.all L g t .tcWaitSt) e o) :
    e.kind = .tc .waitSt ∨ ∃ f, e.kind = .ub f := by
  simp only [eventTmpl, tcTmpl, ofExec, bind, Except.bind, pure, Except.pure] at hf
  split_ifs at hf with hb
  · exact .inl (by rw [hf.1])
  · exact .inr ⟨_, by rw [hf.1]⟩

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

@[expose] def sldInstr (r : Rd) (c : Fin 4) : Instr :=
  match r, c.val with
  | .first, 0 => Shard4.instr_tc_15 | .first, 1 => Shard4.instr_tc_16
  | .first, 2 => Shard4.instr_tc_17 | .first, _ => Shard4.instr_tc_18
  | .bias, 0 => Shard4.instr_tc_25 | .bias, 1 => Shard4.instr_tc_26
  | .bias, 2 => Shard4.instr_tc_27 | .bias, _ => Shard4.instr_tc_28
  | .plain, 0 => Shard5.instr_tc_35 | .plain, 1 => Shard5.instr_tc_36
  | .plain, 2 => Shard5.instr_tc_37 | .plain, _ => Shard5.instr_tc_38

theorem sldInstr_code (r : Rd) (c : Fin 4) :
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

@[expose] def pstInstr (r : Rd) (q : Fin 4) : Instr :=
  match r, q.val with
  | .first, 0 => Shard4.instr_tc_19 | .first, 1 => Shard4.instr_tc_20
  | .first, 2 => Shard4.instr_tc_21 | .first, _ => Shard4.instr_tc_23
  | .bias, 0 => Shard5.instr_tc_29 | .bias, 1 => Shard5.instr_tc_30
  | .bias, 2 => Shard5.instr_tc_31 | .bias, _ => Shard5.instr_tc_33
  | .plain, 0 => Shard5.instr_tc_39 | .plain, 1 => Shard5.instr_tc_40
  | .plain, 2 => Shard5.instr_tc_41 | .plain, _ => Shard5.instr_tc_43

theorem pstInstr_code (r : Rd) (q : Fin 4) :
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

theorem tcStWaitLd_pst (r : Rd) (q : Fin 4) :
    Assumptions.all.any (·.tcStWaitLd (Site.pst r q).pc) = (Site.pst r q).delayed := by
  rw [Assumptions.all_tcStWaitLd]
  cases r <;> fin_cases q <;> decide

theorem shape_mbarWait {p : Params} {L : Launch} {m : Mem0} {g pc pr base par off : Nat}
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

theorem shape_mbarArrive {p : Params} {L : Launch} {m : Mem0} {g pc base cnt : Nat}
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

theorem shape_barArrive_nb {p : Params} {L : Launch} {m : Mem0} {g pc : Nat}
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

theorem shape_shfl_site {p : Params} {L : Launch} {m : Mem0} {g pc dreg areg : Nat}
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

theorem shape_elect_site {p : Params} {L : Launch} {m : Mem0} {g pc dreg preg : Nat}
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

theorem shape_warpBar_site {p : Params} {L : Launch} {m : Mem0} {g pc : Nat}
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

theorem execLocalA_core {L : Launch} {g : Nat} {t : TState} {op : Op}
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

theorem execPath_core_eq {L : Launch} {g : Nat} {path : List (Nat × Instr)} {t : TState}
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

theorem checkCodeTable_drop_take {path : List (Nat × Instr)} (k n : Nat)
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

theorem execInstr_selp_bits {L : Launch} {g d p w : Nat} {ik : IType} {a b : Opnd}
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

theorem param12_eq {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16\
      gmemalign16o1i64div8_0_param_12" = some p.scaleLog2Bits :=
  param_at hp 12 p.scaleLog2Bits _ (by rw [param, kernelName, dec12]; rfl)
    (by simp [Params.scalarWords])

theorem param14_eq {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16\
      gmemalign16o1i64div8_0_param_14" = some p.invScaleBits :=
  param_at hp 14 p.invScaleBits _ (by rw [param, kernelName, dec14]; rfl)
    (by simp [Params.scalarWords])

theorem param17_eq {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16\
      gmemalign16o1i64div8_0_param_17" = some p.heads :=
  param_at hp 17 p.heads _ (by rw [param, kernelName, dec17]; rfl)
    (by simp [Params.scalarWords])

theorem param19_eq {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16\
      gmemalign16o1i64div8_0_param_19" = some p.batch :=
  param_at hp 19 p.batch _ (by rw [param, kernelName, dec19]; rfl)
    (by simp [Params.scalarWords])

theorem param22_eq {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16\
      gmemalign16o1i64div8_0_param_22" = some 800 :=
  param_at hp 22 800 _ (by rw [param, kernelName, dec22]; rfl)
    (by simp [Params.scalarWords])

/-- Control register keep-lists for frame preservation across local stretches. -/
@[expose] def kStart : List Nat :=
  [1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]

@[expose] def kStage : List Nat :=
  [481, 482, 2772, 2774, 2769, 2771, 2784, 2788, 2789, 5127] ++
  (List.range 14).map (fun i => 2794 + 4 * i)

@[expose] def kTile : List Nat :=
  [1223, 1224, 1225, 1226, 1228, 1229, 2868, 2767, 2768, 2770, 2913, 2978,
   3075, 3077, 3078, 7132]

@[expose] def kP1 : List Nat :=
  [7896, 3217, 3223, 3224, 3225, 3226, 3927, 3946, 3947, 3948, 3949]

private def kP1All : List Nat := [1215, 441, 1226, 1229] ++ kStart ++ kP1

@[expose] def kBias : List Nat :=
  [631, 632, 1359, 1361, 3964, 3965, 3970, 3971, 3972, 3973, 3976, 3977,
   4037, 4170, 4235, 4237, 4238, 634, 637, 4571, 4821, 4822, 4823, 4824,
   5097, 5098, 5117, 5118, 5119, 7248, 7249, 7250, 7253, 7258, 7132, 7896] ++
  (List.range 14).map (fun i => 3982 + 4 * i)

@[expose] def kPlain : List Nat :=
  [5126, 5176, 5177, 5180, 5181, 5182, 5183, 5184, 5185, 5187, 7133, 8692,
   5518, 5781, 5800, 5801, 5802, 7253, 7254, 7258]

@[expose] def kFirstAll : List Nat := [1215, 441] ++ kStart ++ kStage ++ kTile ++ kP1
@[expose] def kBiasAll : List Nat := [1215, 441, 5127, 1226, 1229] ++ kStart ++ kBias
@[expose] def kPlainAll : List Nat := [1215, 441, 5127] ++ kStart ++ kPlain

theorem startRegs_frame {p : Params} {L : Launch} {g : Nat} {t t' : TState}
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

theorem stageRegs_frame {L : Launch} {g : Nat} {t t' : TState}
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

theorem tileRegs_frame {p : Params} {L : Launch} {g pc pc' : Nat} {v : V} {t t' : TState}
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

theorem p1Regs_frame {p : Params} {L : Launch} {g pc pc' : Nat} {t t' : TState}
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

theorem biasRegs_frame {p : Params} {L : Launch} {g pc pc' : Nat} {v : V} {t t' : TState}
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

theorem plainRegs_frame {p : Params} {L : Launch} {g pc pc' : Nat} {v : V} {t t' : TState}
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

theorem ctlSkip_good {p : Params} {L : Launch} {g basePc lo hi : Nat}
    {shard : List Instr} {keep : List Nat} {d' : D} {u : TState}
    (hslice : checkCodeSlice kernel basePc shard) (hle : basePc ≤ lo)
    (hchk : checkCtlSkip shard basePc lo hi keep = true)
    (hpc : u.pc = lo) (hf : u.fault = none) (hsub : u.sub = 0) (hacc : u.acc = [])
    (hcont : ∀ t1, t1.pc = hi → t1.fault = none → t1.sub = 0 → t1.acc = [] →
      (∀ r ∈ keep, t1.regs r = u.regs r) →
      ∃ t2, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t1 t2 ∧
        GoodF (code p L g) d' t2) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧
      GoodF (code p L g) d' t' := by
  have hlohi : lo ≤ hi := by
    have := (Bool.and_eq_true _ _).mp hchk |>.1
    exact of_decide_eq_true this
  obtain ⟨t1, hrtg, hres⟩ :=
    ctlSkip_shard hslice hle hchk (hi - u.pc) u (by omega) (by omega) rfl hf hsub hacc
  rcases hres with ⟨hpc1, hf1, hsub1, hacc1, hreg1⟩ | hub
  · obtain ⟨t2, hrtg2, hg2⟩ := hcont t1 hpc1 hf1 hsub1 hacc1 hreg1
    exact ⟨t2, hrtg.trans hrtg2, hg2⟩
  · exact ⟨t1, hrtg, .inr hub⟩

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

theorem stepTo {p : Params} {L : Launch} {g : Nat} {d d' : D} {e : Event} {u : TState}
    (hs : succ p L g d e = some (some d'))
    (hr : ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧
      GoodF (code p L g) d' t') :
    (succ p L g d e = some none ∨
      ∃ d' t', succ p L g d e = some (some d') ∧
        Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧
        GoodF (code p L g) d' t') ∨
    (succ p L g d e = none ∧ Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L)
      (g := g) u) :=
  let ⟨t', h1, h2⟩ := hr; .inl (.inr ⟨d', t', hs, h1, h2⟩)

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

theorem fires_mbarWait_cont {L : Launch} {g pc p base : Nat} {off : Int}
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

theorem fires_shfl_cont {L : Launch} {g pc d : Nat} {mode : ShflMode}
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

theorem fires_vote_cont {L : Launch} {g pc d sr : Nat} {neg : Bool} {m : Opnd}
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

theorem stepAt_of_tau {p : Params} {L : Launch} {g : Nat} {d : D} {ins : Instr}
    (hcode : kernel.code[d.site.pc]? = some ins) (hloc : ins.op.isLocal = false)
    (hgd : ins.guard = none)
    (hstep : ∀ {t e u}, AtD p L g d t → Inv d →
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e (some u) →
      (succ p L g d e = some none ∨
        ∃ d' t', succ p L g d e = some (some d') ∧
          Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧
          GoodF (code p L g) d' t') ∨
      (succ p L g d e = none ∧ Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L)
        (g := g) u)) :
    StepAtL (code p L g) d where
  site _ := ⟨ins, hcode, hloc, hgd⟩
  step ins' hat hi hc hf := by
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    exact hstep hat hi hf

theorem run_good {p : Params} {L : Launch} {g : Nat} {path : List (Nat × Instr)}
    {u : TState} {d' : D} (hc : checkCodeTable kernel path)
    (h : ∃ t', execPath Assumptions.all L g path u = some t' ∧ AtD p L g d' t' ∧ Inv d') :
    ∃ t'', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t'' ∧
      GoodF (code p L g) d' t'' :=
  let ⟨t', hx, ha, hi⟩ := h
  ⟨t', run_rtg (runPath_generic hc hx), .inl ⟨ha, hi⟩⟩

theorem run_then {L : Launch} {g : Nat} {path : List (Nat × Instr)} {u t1 : TState}
    {P : TState → Prop} (hc : checkCodeTable kernel path)
    (hx : execPath Assumptions.all L g path u = some t1)
    (h : ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t1 t' ∧ P t') :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧ P t' :=
  let ⟨t', hr, hp⟩ := h
  ⟨t', (run_rtg (runPath_generic hc hx)).trans hr, hp⟩

theorem execPath_append {L : Launch} {g : Nat} {p1 p2 : List (Nat × Instr)}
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


theorem inv_mk {s : Site} (v : V) (h : s.first = true) : Inv (D.mk' s v) := by
  unfold Inv
  split
  · rfl
  · exact Or.inl ⟨rfl, rfl, h⟩

theorem sc4_upd {l : List Nat} {x : Nat} {regs : Nat → Option Value} {val : Option Value}
    (hx : l.contains x = false) : ∀ r ∈ l, Function.update regs x val r = regs r := by
  intro r hr
  have hne : r ≠ x := by
    rintro rfl; rw [List.contains_iff_mem.mpr hr] at hx; cases hx
  simp [Function.update, hne]
theorem sc4_fr_first {p : Params} {L : Launch} {g pc pc' : Nat} {v : V} {t t' : TState}
    (h : t.regs (dstAt 3104) = some (w32 (laneW L g)) ∧
      t.regs (dstAt 3117) = some (.pred (skipFirst p L g)) ∧
      StageRegs L g t ∧ TileRegs p L g v pc t)
    (hgap : ∀ d ∈ [3424, 3445, 3480, 3582, 3589, 3592], d < pc' → d < pc)
    (heq : ∀ r ∈ kFirstAll, t'.regs r = t.regs r)
    (h90 : pc' = 3590 → pc = 3590 := by
      first | exact id | decide | (intro h; simp_all [Site.pc, Rd.pc]) | omega) :
    t'.regs (dstAt 3104) = some (w32 (laneW L g)) ∧
      t'.regs (dstAt 3117) = some (.pred (skipFirst p L g)) ∧
      StageRegs L g t' ∧ TileRegs p L g v pc' t' :=
  ⟨by rw [rS4_eq.1]; exact (heq 1215 (by simp [kFirstAll])).trans (by simpa [rS4_eq] using h.1),
    by rw [rS4_eq.2.1]; exact (heq 441 (by simp [kFirstAll])).trans (by simpa [rS4_eq] using h.2.1),
    stageRegs_frame h.2.2.1 (fun r hr => heq r (by simp [kFirstAll, hr])),
    tileRegs_frame h.2.2.2 hgap (fun r hr => heq r (by simp [kFirstAll, hr])) h90⟩
theorem sc4_fr_bias {p : Params} {L : Launch} {g pc pc' : Nat} {v : V} {t t' : TState}
    (h : t.regs (dstAt 3104) = some (w32 (laneW L g)) ∧
      t.regs (dstAt 3117) = some (.pred (skipFirst p L g)) ∧
      t.regs (dstAt 3282) = some (w32 (nbW L g)) ∧
      t.regs (dstAt 3398) = some (w32 (r166 p L g v)) ∧
      t.regs (dstAt 3423) = some (w32 (r169 p L g v)) ∧ BiasRegs p L g v pc t)
    (hgap : ∀ d ∈ [5180, 5188, 5270, 5277, 5535, 5681, 6307, 6531, 6551, 6557],
      d < pc' → d < pc)
    (heq : ∀ r ∈ kBiasAll, t'.regs r = t.regs r)
    (h52 : pc' = 6552 → pc = 6552 := by
      first | exact id | decide | (intro h; simp_all [Site.pc, Rd.pc]) | omega)
    (h78 : pc' = 5278 → pc = 5278 := by
      first | exact id | decide | (intro h; simp_all [Site.pc, Rd.pc]) | omega) :
    t'.regs (dstAt 3104) = some (w32 (laneW L g)) ∧
      t'.regs (dstAt 3117) = some (.pred (skipFirst p L g)) ∧
      t'.regs (dstAt 3282) = some (w32 (nbW L g)) ∧
      t'.regs (dstAt 3398) = some (w32 (r166 p L g v)) ∧
      t'.regs (dstAt 3423) = some (w32 (r169 p L g v)) ∧ BiasRegs p L g v pc' t' := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  simp only [rS4_eq, rS4b_eq] at h1 h2 h3 h4 h5 ⊢
  exact ⟨(heq _ (by simp [kBiasAll])).trans h1, (heq _ (by simp [kBiasAll])).trans h2,
    (heq _ (by simp [kBiasAll])).trans h3, (heq _ (by simp [kBiasAll])).trans h4,
    (heq _ (by simp [kBiasAll])).trans h5,
    biasRegs_frame h6 hgap (fun r hr => heq r (by simp [kBiasAll, hr])) h52 h78⟩
theorem sc4_fr_plain {p : Params} {L : Launch} {g pc pc' : Nat} {v : V} {t t' : TState}
    (h : t.regs (dstAt 3104) = some (w32 (laneW L g)) ∧
      t.regs (dstAt 3117) = some (.pred (skipFirst p L g)) ∧
      t.regs (dstAt 3282) = some (w32 (nbW L g)) ∧ PlainRegs p L g v pc t)
    (hgap : ∀ d ∈ [6889, 7436, 7456, 7462], d < pc' → d < pc)
    (heq : ∀ r ∈ kPlainAll, t'.regs r = t.regs r)
    (h57 : pc' = 7457 → pc = 7457 := by
      first | exact id | decide | (intro h; simp_all [Site.pc, Rd.pc]) | omega) :
    t'.regs (dstAt 3104) = some (w32 (laneW L g)) ∧
      t'.regs (dstAt 3117) = some (.pred (skipFirst p L g)) ∧
      t'.regs (dstAt 3282) = some (w32 (nbW L g)) ∧ PlainRegs p L g v pc' t' := by
  rcases h with ⟨h1, h2, h3, h6⟩
  simp only [rS4_eq] at h1 h2 h3 ⊢
  exact ⟨(heq _ (by simp [kPlainAll])).trans h1, (heq _ (by simp [kPlainAll])).trans h2,
    (heq _ (by simp [kPlainAll])).trans h3,
    plainRegs_frame h6 hgap (fun r hr => heq r (by simp [kPlainAll, hr])) h57⟩

theorem fd2_keep {keep : List Nat} {f g : Nat → Option Value} {a : Nat}
    {x : Option Value} (ha : a ∉ keep) (h : ∀ r ∈ keep, f r = g r) :
    ∀ r ∈ keep, Function.update f a x r = g r := fun r hr => by
  rw [Function.update_of_ne (by rintro rfl; exact ha hr)]; exact h r hr

theorem fd2_bias {p : Params} {L : Launch} {g pc pc' : Nat} {v : V} {t t' : TState}
    (h : BiasRegs p L g v pc t)
    (heq : ∀ r ∈ [631, 632, 1359, 1361, 3964, 3970, 3971, 3972, 3973, 3976, 3977, 4037,
      7248, 7249, 7250, 7253, 7258, 7132, 7896], t'.regs r = t.regs r)
    (hb : ∀ i : Fin 14, t'.regs (3982 + 4 * i.val) = t.regs (3982 + 4 * i.val))
    (h20 : 5180 < pc' → (5180 < pc → t.regs 3965 = some (sbSi L g 320)) →
      t'.regs 3965 = some (sbSi L g 320))
    (h21 : 5188 < pc' → (5188 < pc → t.regs 4170 = some (w32 (bAddr0 L g))) →
      t'.regs 4170 = some (w32 (bAddr0 L g)))
    (h22 : 5270 < pc' →
      (5270 < pc → t.regs 4235 = some (w32 (sel (stg L g) (i32 12) (i32 11)))) →
      t'.regs 4235 = some (w32 (sel (stg L g) (i32 12) (i32 11))))
    (h23 : pc' = 5278 →
      (pc = 5278 → t.regs 4237 = some (w32 (sbS L g)) ∧ t.regs 4238 = some (w32 (i32 1))) →
      t'.regs 4237 = some (w32 (sbS L g)) ∧ t'.regs 4238 = some (w32 (i32 1)))
    (h24 : 5535 < pc' →
      (5535 < pc → t.regs 634 = some (.pred (scmp .lt .u v.bt (r301 p L g v)))) →
      t'.regs 634 = some (.pred (scmp .lt .u v.bt (r301 p L g v))))
    (h25 : 5681 < pc' →
      (5681 < pc →
        t.regs 637 = some (.pred (stg L g)) ∧ t.regs 4571 = some (w32 (statA L g))) →
      t'.regs 637 = some (.pred (stg L g)) ∧ t'.regs 4571 = some (w32 (statA L g)))
    (h26 : 6307 < pc' →
      (6307 < pc → t.regs 4821 = some (w32 (ori (tmS L g) 64)) ∧
        t.regs 4822 = some (w32 (ori (tmS L g) 112)) ∧
        t.regs 4823 = some (w32 (ori (tmS L g) 96)) ∧
        t.regs 4824 = some (w32 (ori (tmS L g) 80))) →
      t'.regs 4821 = some (w32 (ori (tmS L g) 64)) ∧
      t'.regs 4822 = some (w32 (ori (tmS L g) 112)) ∧
      t'.regs 4823 = some (w32 (ori (tmS L g) 96)) ∧
      t'.regs 4824 = some (w32 (ori (tmS L g) 80)))
    (h27 : 6531 < pc' →
      (6531 < pc → t.regs 5097 = some (w32 (sbS L g)) ∧ t.regs 5098 = some (w32 (i32 1))) →
      t'.regs 5097 = some (w32 (sbS L g)) ∧ t'.regs 5098 = some (w32 (i32 1)))
    (h28 : pc' = 6552 →
      (pc = 6552 → t.regs 5117 = some (w32 (sbS L g)) ∧ t.regs 5118 = some (w32 (i32 1))) →
      t'.regs 5117 = some (w32 (sbS L g)) ∧ t'.regs 5118 = some (w32 (i32 1)))
    (h29 : 6557 < pc' → (6557 < pc → t.regs 5119 = some (sbSi L g 192)) →
      t'.regs 5119 = some (sbSi L g 192)) :
    BiasRegs p L g v pc' t' := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29⟩
  simp only [BiasRegs, rS4b_eq, rS4c_eq, rS5_eq] at *
  refine ⟨(heq _ (by simp)).trans h0, (heq _ (by simp)).trans h1,
    (heq _ (by simp)).trans h2, (heq _ (by simp)).trans h3,
    (heq _ (by simp)).trans h4, (heq _ (by simp)).trans h5,
    (heq _ (by simp)).trans h6, (heq _ (by simp)).trans h7,
    (heq _ (by simp)).trans h8, (heq _ (by simp)).trans h9,
    (heq _ (by simp)).trans h10, (heq _ (by simp)).trans h11,
    (heq _ (by simp)).trans h12, (heq _ (by simp)).trans h13,
    (heq _ (by simp)).trans h14, (heq _ (by simp)).trans h15,
    (heq _ (by simp)).trans h16, (heq _ (by simp)).trans h17,
    (heq _ (by simp)).trans h18, fun i => ?_, fun x => h20 x g20, fun x => h21 x g21,
    fun x => h22 x g22, fun x => h23 x g23, fun x => h24 x g24, fun x => h25 x g25,
    fun x => h26 x g26, fun x => h27 x g27, fun x => h28 x g28, fun x => h29 x g29⟩
  have hi := h19 i
  rw [rBiasAddr2_eq] at hi ⊢
  exact (hb i).trans hi

theorem fd2_trans {K K' : List Nat} {t2 s : TState} {f : Nat → Option Value}
    (h1 : ∀ r ∈ K', t2.regs r = s.regs r) (h2 : ∀ r ∈ K, s.regs r = f r)
    (hs : ∀ r ∈ K, r ∈ K' := by decide +kernel) : ∀ r ∈ K, t2.regs r = f r :=
  fun r hr => (h1 r (hs r hr)).trans (h2 r hr)

theorem fd2_monoF {keep keep' : List Nat} {f g : Nat → Option Value}
    (h : ∀ r ∈ keep, f r = g r)
    (hs : ∀ r ∈ keep', r ∈ keep := by decide +kernel) :
    ∀ r ∈ keep', f r = g r := fun r hr => h r (hs r hr)

@[expose] def fd2_kB : List Nat :=
  [1215, 441, 5127, 1226, 1229] ++ kStart ++ [631, 632, 1359, 1361, 3964, 3965, 3970, 3971,
    3972, 3973, 3976, 3977, 4037, 4170, 4235, 4237, 4238, 7248, 7249, 7250, 7253, 7258, 7132,
    7896] ++ (List.range 14).map (fun i => 3982 + 4 * i)

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Control

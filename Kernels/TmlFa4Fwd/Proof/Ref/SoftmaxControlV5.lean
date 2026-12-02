-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Softmax
public import Kernels.TmlFa4Fwd.Proof.Ref.Correction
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

public section

/-! # Pure-PCC v5.3 softmax control refinement (`Ref/SoftmaxControlV5.lean`)

Proves `Control.shape` (`Control.Ev`), `Control.stepAt`, and `Control.warpCode_stepAt` over
`Cert.Shard3..6` and `Cert.Paths4..6`, with zero `Lemmas.Flow` imports, zero `sorry`, and zero
external `public_rdeps`. Floating-point stretches that do not write control registers are crossed
in O(1) via `ctlSkip_shard` (deferred-mode frame preservation + `execSwExp2` segment frame). -/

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
private def PostL (C : SiteMachine .deferred kernel Assumptions.all L g) (d : C.D) (e : Event)
    (u : TState) : Prop :=
  C.next d e = some none ∨
  (∃ d' path t', C.next d e = some (some d') ∧ checkCodeTable kernel path ∧
    execPath Assumptions.all L g path u = some t' ∧ GoodF C d' t') ∨
  (C.next d e = none ∧ UbEnd kernel Assumptions.all L g u)

private theorem PostL.stop {C : SiteMachine .deferred kernel Assumptions.all L g} {d : C.D}
    {e : Event} {u : TState} (h : C.next d e = some none) : PostL C d e u := .inl h

private theorem PostL.lands {C : SiteMachine .deferred kernel Assumptions.all L g} {d d' : C.D}
    {e : Event} {u : TState} {path : List (Nat × Instr)} (hn : C.next d e = some (some d'))
    (ht : checkCodeTable kernel path) (hl : Step.Lands C path d' u) : PostL C d e u := by
  obtain ⟨t', hx, ha, hi⟩ := hl
  exact .inr (.inl ⟨d', path, t', hn, ht, hx, .inl ⟨ha, hi⟩⟩)

private theorem PostL.here {C : SiteMachine .deferred kernel Assumptions.all L g} {d d' : C.D}
    {e : Event} {u : TState} (hn : C.next d e = some (some d')) (ha : C.AtD d' u)
    (hi : C.inv d') : PostL C d e u :=
  .lands (path := []) hn checkCodeTable_nil ⟨u, rfl, ha, hi⟩

private theorem PostL.dead {C : SiteMachine .deferred kernel Assumptions.all L g} {d : C.D}
    {e : Event} {u : TState} (hn : C.next d e = none) (hd : UbEnd kernel Assumptions.all L g u) :
    PostL C d e u := .inr (.inr ⟨hn, hd⟩)

private theorem PostL.fault {C : SiteMachine .deferred kernel Assumptions.all L g} {d : C.D}
    {e : Event} {u : TState} {f : Fault} (hn : C.next d e = none) (hf : u.fault = some f) :
    PostL C d e u :=
  .dead hn ⟨u, f, .refl, out_fault hf⟩

private theorem PostL.good {C : SiteMachine .deferred kernel Assumptions.all L g} {d d' : C.D}
    {e : Event} {u t' : TState} {path : List (Nat × Instr)} (hn : C.next d e = some (some d'))
    (ht : checkCodeTable kernel path) (hx : execPath Assumptions.all L g path u = some t')
    (hg : GoodF C d' t') : PostL C d e u :=
  .inr (.inl ⟨d', path, t', hn, ht, hx, hg⟩)

/-- `Step.stepAt_of_post` with `PostL`. -/
private theorem stepAtL_of_post {C : SiteMachine .deferred kernel Assumptions.all L g} {d : C.D}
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

/-- **Event-shape theorem for the softmax control machine (`Control.Ev`).** -/
theorem shape {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : AtD p L g d t) (hi : Inv d) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev p L g d e := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hm1 : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
    pcc_close [readBits, truncBits, pure, Except.pure]
  have hsr := hat.2.2.2.2.2
  cases hs : d.site with
  | setmax =>
    rw [hs] at hc hf; simp only [Ev, hs]
    obtain ⟨inst, he, -⟩ := site_set_max_reg hc Shard3.code_setMaxReg_3 (by decide) hf
    exact ⟨_, _, inst, by rw [he]⟩
  | bar1 =>
    rw [hs] at hc hf; simp only [Ev, hs]
    obtain ⟨he, -⟩ := site_bar_sync_n hc Shard3.code_bar_3
      (readBits_imm (n := 2) (by decide)) (by decide)
      (readBits_imm (n := 416) (by decide)) (by decide) hf
    rw [he]; simp [hp.block]
  | barEnd l =>
    rw [hs] at hc hf; simp only [Ev, hs]
    obtain ⟨he, -⟩ := site_bar_arrive hc Shard5.code_bar_13
      (readBits_imm (n := 2) (by decide)) (by decide)
      (readBits_imm (n := 416) (by decide)) (by decide) (by decide) hf
    exact .inl (by rw [he]; simp [hp.block])
  | bsync b =>
    rw [hs] at hc hf; simp only [Ev, hs]; simp only [SiteRegs, hs] at hsr
    cases b
    · rcases hsr.2.2.2 with ⟨_, _, _, _, _, _, _, _, _, _, _, hbar, _, _⟩
      have hr := hbar (by decide)
      simp only [rS4b_eq] at hr
      obtain ⟨he, -⟩ := site_bar_sync_n hc Shard4.code_bar_4 (readBits_w32 hr)
        (stg_bar_tlt L g) (readBits_imm (n := 128) (by decide)) (by decide) hf
      rw [he]; simp [stg_bar_tval, hp.block]
    · rcases hsr.2.2.2.2.2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, hbar, _, _, _, _, _, _, _⟩
      have hr := hbar (by decide)
      simp only [rS4c_eq] at hr
      obtain ⟨he, -⟩ := site_bar_sync_n hc Shard4.code_bar_7 (readBits_w32 hr)
        (stg_bar_tlt L g) (readBits_imm (n := 128) (by decide)) (by decide) hf
      rw [he]; simp [stg_bar_tval, hp.block]
  | narr r =>
    rw [hs] at hc hf; simp only [Ev, hs]; simp only [SiteRegs, hs] at hsr
    cases r
    · have hnb := hsr.2.2.1.2.2.2.2.2.2.2.2.2.1; simp only [rS4_eq] at hnb
      exact shape_barArrive_nb hp hc Shard4.code_bar_5 hnb hf
    · have hnb := hsr.2.2.1; simp only [rS4_eq] at hnb
      exact shape_barArrive_nb hp hc Shard5.code_bar_8 hnb hf
    · have hnb := hsr.2.2.1; simp only [rS4_eq] at hnb
      exact shape_barArrive_nb hp hc Shard5.code_bar_10 hnb hf
  | finarr =>
    rw [hs] at hc hf; simp only [Ev, hs]; simp only [SiteRegs, hs] at hsr
    have hnb := hsr.2.2.1; simp only [rS4_eq] at hnb
    exact shape_barArrive_nb hp hc Shard5.code_bar_12 hnb hf
  | wq =>
    rw [hs] at hc hf; simp only [Ev, hs, pollOff, pollW]; simp only [SiteRegs, hs] at hsr
    have h1 := hsr.2.2.2.2.2.2.2.2.2.1; have h2 := hsr.2.2.2.2.2.2.2.2.2.2.1
    simp only [rS4b_eq] at h1 h2
    exact shape_mbarWait hp (by decide) (by decide) hc Shard4.code_mbarWait_33 h1 h2 hf
  | ws r =>
    rw [hs] at hc hf; simp only [Ev, hs, pollOff, pollW]; simp only [SiteRegs, hs] at hsr
    cases r
    · have h1 := hsr.2.2.1.2.2.2.2.1; have h2 := (hsr.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)).2
      simp only [rS4_eq, rS4b_eq] at h1 h2
      exact shape_mbarWait hp (by decide) (by decide) hc Shard4.code_mbarWait_34 h1 h2 hf
    · have h1 := hsr.2.2.2.2.2.2.2.2.2.1; have h2 := hsr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [rS4c_eq] at h1 h2
      exact shape_mbarWait hp (by decide) (by decide) hc Shard4.code_mbarWait_37 h1 h2 hf
    · have h1 := hsr.2.2.2.1; have h2 := hsr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [rS5_eq, rS4c_eq] at h1 h2
      exact shape_mbarWait hp (by decide) (by decide) hc Shard5.code_mbarWait_40 h1 h2 hf
  | wb b =>
    rw [hs] at hc hf; simp only [Ev, hs, pollOff, pollW]; simp only [SiteRegs, hs] at hsr
    cases b
    · have h1 := hsr.2.2.1.2.2.2.2.2.1; have h2 := (hsr.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)).2
      simp only [rS4_eq, rS4b_eq] at h1 h2
      exact shape_mbarWait hp (by decide) (by decide) hc Shard4.code_mbarWait_35 h1 h2 hf
    · rcases hsr.2.2.2.2.2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hbp, _, _, _, _, _,
        hwb, _, _, _, _, _, _, _, _, _⟩
      have h1 := hwb (by decide)
      have h2 := hbp
      simp only [rS4c_eq] at h1 h2
      exact shape_mbarWait hp (by decide) (by decide) hc Shard4.code_mbarWait_38 h1 h2 hf
  | pwend r =>
    rw [hs] at hc hf; simp only [Ev, hs, pollOff, pollW]; simp only [SiteRegs, hs] at hsr
    cases r
    · rcases hsr with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hpw⟩
      have h1 := (hpw (by decide)).1; have h2 := (hpw (by decide)).2
      simp only [rS4b_eq] at h1 h2
      exact shape_mbarWait hp (by decide) (by decide) hc Shard4.code_mbarWait_36 h1 h2 hf
    · rcases hsr with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        hpp, _, _, _, _, _, _, _, _, _, _, _, _, hpw⟩
      have h1 := hpw (by decide); have h2 := hpp
      simp only [rS5_eq, rS4c_eq] at h1 h2
      exact shape_mbarWait hp (by decide) (by decide) hc Shard5.code_mbarWait_39 h1 h2 hf
    · rcases hsr with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpp, _, _, _, hpw⟩
      have h1 := hpw (by decide); have h2 := hpp
      simp only [rS5_eq, rS4c_eq] at h1 h2
      exact shape_mbarWait hp (by decide) (by decide) hc Shard5.code_mbarWait_41 h1 h2 hf
  | wend l =>
    rw [hs] at hc hf; simp only [Ev, hs, pollOff, pollW]; simp only [SiteRegs, hs] at hsr
    have h1 := hsr.2; have h2 := hsr.1
    simp only [rS5_eq, rS4c_eq] at h1 h2
    exact shape_mbarWait hp (by decide) (by decide) hc Shard5.code_mbarWait_42 h1 h2 hf
  | barr b =>
    rw [hs] at hc hf; simp only [Ev, hs, arrOff]; simp only [SiteRegs, hs] at hsr
    cases b
    · rcases hsr.2.2.2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hbar, _⟩
      have h1 := (hbar (by decide)).1; have h2 := (hbar (by decide)).2
      simp only [rS4b_eq] at h1 h2
      exact shape_mbarArrive hp (by decide) (by decide) (by decide) hc Shard4.code_mbarArrive_10
        h1 h2 hf
    · rcases hsr.2.2.2.2.2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, hbar, _, _, _, _, _, _⟩
      have h1 := (hbar (by decide)).1; have h2 := (hbar (by decide)).2
      simp only [rS4c_eq] at h1 h2
      exact shape_mbarArrive hp (by decide) (by decide) (by decide) hc Shard4.code_mbarArrive_13
        h1 h2 hf
  | parr r =>
    rw [hs] at hc hf; simp only [Ev, hs, arrOff]; simp only [SiteRegs, hs] at hsr
    cases r
    · rcases hsr with ⟨_, _, _, _, _, h1, _, _, _, _, h2f, _, _⟩
      have h2 := h2f (by decide)
      simp only [rS4b_eq] at h1 h2
      exact shape_mbarArrive hp (by decide) (by decide) (by decide) hc Shard4.code_mbarArrive_11
        h1 h2 hf
    · rcases hsr with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, hpa, _, _⟩
      have h1 := (hpa (by decide)).1; have h2 := (hpa (by decide)).2
      simp only [rS5_eq] at h1 h2
      exact shape_mbarArrive hp (by decide) (by decide) (by decide) hc Shard5.code_mbarArrive_14
        h1 h2 hf
    · rcases hsr with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, h2f, _, _⟩
      have h2 := h2f (by decide)
      simp only [rS5_eq] at h1 h2
      exact shape_mbarArrive hp (by decide) (by decide) (by decide) hc Shard5.code_mbarArrive_16
        h1 h2 hf
  | parr2 r =>
    rw [hs] at hc hf; simp only [Ev, hs, arrOff]; simp only [SiteRegs, hs] at hsr
    cases r
    · rcases hsr with ⟨_, _, _, _, _, _, _, _, _, _, _, hpa2, _⟩
      have h1 := (hpa2 (by decide)).1; have h2 := (hpa2 (by decide)).2
      simp only [rS4b_eq] at h1 h2
      exact shape_mbarArrive hp (by decide) (by decide) (by decide) hc Shard4.code_mbarArrive_12
        h1 h2 hf
    · rcases hsr with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, hpa2, _⟩
      have h1 := (hpa2 (by decide)).1; have h2 := (hpa2 (by decide)).2
      simp only [rS5_eq] at h1 h2
      exact shape_mbarArrive hp (by decide) (by decide) (by decide) hc Shard5.code_mbarArrive_15
        h1 h2 hf
    · rcases hsr with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpa2, _⟩
      have h1 := (hpa2 (by decide)).1; have h2 := (hpa2 (by decide)).2
      simp only [rS5_eq] at h1 h2
      exact shape_mbarArrive hp (by decide) (by decide) (by decide) hc Shard5.code_mbarArrive_17
        h1 h2 hf
  | word k =>
    rw [hs] at hc hf; simp only [Ev, hs]
    cases k
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_48)
      exact fires_mem_load_rdOrUb rfl rfl rfl rfl rfl rfl hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_49)
      exact fires_mem_load_rdOrUb rfl rfl rfl rfl rfl rfl hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_load_85)
      exact fires_mem_load_rdOrUb rfl rfl rfl rfl rfl rfl hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_load_86)
      exact fires_mem_load_rdOrUb rfl rfl rfl rfl rfl rfl hf
  | q0 =>
    rw [hs] at hc hf; simp only [Ev, hs]
    obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_50)
    exact fires_mem_load_rdOrUb rfl rfl rfl rfl rfl rfl hf
  | q1 =>
    rw [hs] at hc hf; simp only [Ev, hs]
    obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_51)
    exact fires_mem_load_rdOrUb rfl rfl rfl rfl rfl rfl hf
  | uk =>
    rw [hs] at hc hf; simp only [Ev, hs]
    obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_52)
    exact fires_mem_load_rdOrUb rfl rfl rfl rfl rfl rfl hf
  | bld b c =>
    rw [hs] at hc hf; simp only [Ev, hs]
    obtain rfl := Option.some.inj (hc.symm.trans (bldInstr_code b c))
    have hld := bldInstr_isLoad b c
    cases hbi : bldInstr b c with
    | mk gd op =>
      rw [hbi] at hld hf
      cases gd with
      | some _ => cases hld
      | none =>
        cases op with
        | mem a =>
          obtain ⟨hk, hnc, hr, hl, hsem, br, bw, hb⟩ := hld
          exact fires_mem_load_rdOrUb hr hl hb hk hsem hnc hf
        | _ => cases hld
  | vote l =>
    rw [hs] at hc hf; simp only [Ev, hs, votePredS]; simp only [SiteRegs, hs] at hsr
    cases l
    · have hpr := hsr.2.2.2.2.2.2.2; simp only [rS4_eq] at hpr
      have hcta : ctaOf L g false = ctaW L g := by
        have := hp.cluster.2.2
        simp only [ctaOf, ctaW, Launch.oneDim_ctaidOf this, Dim3.get]
        apply BitVec.eq_of_toNat_eq
        simp only [truncBits, BitVec.toNat_ofNat]
        have hdiv : g / L.block < 2 ^ 32 := by
          have hgr := hp.grid
          have hbl := hp.block
          have hth : g < L.grid * L.block := hg
          have : g / L.block < L.grid := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth)
          omega
        simp only [Nat.mod_eq_of_lt (by omega : g / L.block < 2 ^ 64),
          Nat.mod_eq_of_lt hdiv]
      obtain ⟨b, he, -⟩ := site_vote hc Shard4.code_vote_6 hm1 (by decide) hb32 hpr hf
      exact ⟨b, by rw [he, hcta]; simp⟩
    · have hpr := hsr.2.2.2.2.2; simp only [rS5b_eq] at hpr
      obtain ⟨b, he, -⟩ := site_vote hc Shard5.code_vote_7 hm1 (by decide) hb32 hpr hf
      exact ⟨b, by rw [he]; simp⟩
  | down k =>
    rw [hs] at hc hf; simp only [Ev, hs]; simp only [SiteRegs, hs] at hsr
    cases k
    · have hw := hsr.2.2; simp only [rS4_eq] at hw
      exact shape_shfl_site hp hc Shard4.code_shfl_306 hw
        (readBits_imm (n := 1) (by decide)) (readBits_imm (n := 31) (by decide)) hf
    · have hw := hsr.2.2.2.2.2.2.2.2.1; simp only [rS4_eq] at hw
      exact shape_shfl_site hp hc Shard4.code_shfl_313 hw
        (readBits_imm (n := 1) (by decide)) (readBits_imm (n := 31) (by decide)) hf
    · have hw := hsr.2.2.2.2; simp only [rS5b_eq] at hw
      exact shape_shfl_site hp hc Shard5.code_shfl_322 hw
        (readBits_imm (n := 1) (by decide)) (readBits_imm (n := 31) (by decide)) hf
    · have hw := hsr.2.2.2.2.2.2.2.2.2.1; simp only [rS5b_eq] at hw
      exact shape_shfl_site hp hc Shard5.code_shfl_329 hw
        (readBits_imm (n := 1) (by decide)) (readBits_imm (n := 31) (by decide)) hf
  | up k j =>
    rw [hs] at hc hf; simp only [Ev, hs, partialAt]; simp only [SiteRegs, hs] at hsr
    cases k <;> fin_cases j
    · have ha := hsr.2.2.2.2.1; simp only [rS4_eq] at ha
      exact shape_shfl_site hp hc Shard4.code_shfl_307 ha
        (readBits_imm (n := 1) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.1 (by decide); simp only [rS4_eq] at ha
      exact shape_shfl_site hp hc Shard4.code_shfl_308 ha
        (readBits_imm (n := 2) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.1 (by decide); simp only [rS4_eq] at ha
      exact shape_shfl_site hp hc Shard4.code_shfl_309 ha
        (readBits_imm (n := 4) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.1 (by decide); simp only [rS4_eq] at ha
      exact shape_shfl_site hp hc Shard4.code_shfl_310 ha
        (readBits_imm (n := 8) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.2 (by decide); simp only [rS4_eq] at ha
      exact shape_shfl_site hp hc Shard4.code_shfl_311 ha
        (readBits_imm (n := 16) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.2.1; simp only [rS4_eq] at ha
      exact shape_shfl_site hp hc Shard4.code_shfl_314 ha
        (readBits_imm (n := 1) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.2.2.2.1 (by decide); simp only [rS4_eq] at ha
      exact shape_shfl_site hp hc Shard4.code_shfl_315 ha
        (readBits_imm (n := 2) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.2.2.2.2.1 (by decide); simp only [rS4_eq] at ha
      exact shape_shfl_site hp hc Shard4.code_shfl_316 ha
        (readBits_imm (n := 4) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide); simp only [rS4_eq] at ha
      exact shape_shfl_site hp hc Shard4.code_shfl_317 ha
        (readBits_imm (n := 8) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide); simp only [rS4_eq] at ha
      exact shape_shfl_site hp hc Shard4.code_shfl_318 ha
        (readBits_imm (n := 16) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.1; simp only [rS5b_eq] at ha
      exact shape_shfl_site hp hc Shard5.code_shfl_323 ha
        (readBits_imm (n := 1) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.1 (by decide); simp only [rS5b_eq] at ha
      exact shape_shfl_site hp hc Shard5.code_shfl_324 ha
        (readBits_imm (n := 2) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.2.1 (by decide); simp only [rS5b_eq] at ha
      exact shape_shfl_site hp hc Shard5.code_shfl_325 ha
        (readBits_imm (n := 4) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.2.2.1 (by decide); simp only [rS5b_eq] at ha
      exact shape_shfl_site hp hc Shard5.code_shfl_326 ha
        (readBits_imm (n := 8) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.2.2.2 (by decide); simp only [rS5b_eq] at ha
      exact shape_shfl_site hp hc Shard5.code_shfl_327 ha
        (readBits_imm (n := 16) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.2.2.1; simp only [rS5b_eq] at ha
      exact shape_shfl_site hp hc Shard5.code_shfl_330 ha
        (readBits_imm (n := 1) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.2.2.2.2.1 (by decide); simp only [rS5b_eq] at ha
      exact shape_shfl_site hp hc Shard5.code_shfl_331 ha
        (readBits_imm (n := 2) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide); simp only [rS5b_eq] at ha
      exact shape_shfl_site hp hc Shard5.code_shfl_332 ha
        (readBits_imm (n := 4) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide); simp only [rS5b_eq] at ha
      exact shape_shfl_site hp hc Shard5.code_shfl_333 ha
        (readBits_imm (n := 8) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide); simp only [rS5b_eq] at ha
      exact shape_shfl_site hp hc Shard5.code_shfl_334 ha
        (readBits_imm (n := 16) (by decide)) (readBits_imm (n := 0) (by decide)) hf
  | total k =>
    rw [hs] at hc hf; simp only [Ev, hs]; simp only [SiteRegs, hs] at hsr
    cases k
    · have ha := hsr.2.2.2.2.2; simp only [rS4_eq] at ha
      exact shape_shfl_site hp hc Shard4.code_shfl_312 ha
        (readBits_imm (n := 31) (by decide)) (readBits_imm (n := 31) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.2.2; simp only [rS4_eq] at ha
      exact shape_shfl_site hp hc Shard4.code_shfl_319 ha
        (readBits_imm (n := 31) (by decide)) (readBits_imm (n := 31) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2; simp only [rS5b_eq] at ha
      exact shape_shfl_site hp hc Shard5.code_shfl_328 ha
        (readBits_imm (n := 31) (by decide)) (readBits_imm (n := 31) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.2.2.2; simp only [rS5b_eq] at ha
      exact shape_shfl_site hp hc Shard5.code_shfl_335 ha
        (readBits_imm (n := 31) (by decide)) (readBits_imm (n := 31) (by decide)) hf
  | pre l =>
    rw [hs] at hc hf; simp only [Ev, hs]; simp only [SiteRegs, hs] at hsr
    cases l
    · have ha := hsr.2.2.2.2.2.1; have hb := hsr.2.2.2.2.2.2.2.2.1
      simp only [rS4_eq] at ha hb
      exact shape_shfl_site hp hc Shard4.code_shfl_320 ha (readBits_w32 hb)
        (readBits_imm (n := 31) (by decide)) hf
    · have ha := hsr.2.2.2.2.1; have hb := hsr.2.2.2.2.2.2
      simp only [rS5b_eq] at ha hb
      exact shape_shfl_site hp hc Shard5.code_shfl_336 ha (readBits_w32 hb)
        (readBits_imm (n := 31) (by decide)) hf
  | tiles l =>
    rw [hs] at hc hf; simp only [Ev, hs]; simp only [SiteRegs, hs] at hsr
    cases l
    · have ha := hsr.2.2.2.2.1; have hb := hsr.2.2.2.2.2.2.2.1
      simp only [rS4_eq] at ha hb
      exact shape_shfl_site hp hc Shard4.code_shfl_321 ha (readBits_w32 hb)
        (readBits_imm (n := 31) (by decide)) hf
    · have ha := hsr.2.2.2.1; have hb := hsr.2.2.2.2.2
      simp only [rS5b_eq] at ha hb
      exact shape_shfl_site hp hc Shard5.code_shfl_337 ha (readBits_w32 hb)
        (readBits_imm (n := 31) (by decide)) hf
  | sld r c =>
    rw [hs] at hc hf; simp only [Ev, hs]
    obtain rfl := Option.some.inj (hc.symm.trans (sldInstr_code r c))
    have hsub0 : t.sub = 0 := by
      have h1 := hat.2.2.1
      simp only [Inv, hs, midOk, or_false] at hi
      rw [h1, hi.1]; rfl
    have hchk : (List.finRange 4).all (fun k =>
        (match sldInstr .first k with | ⟨none, .tcLd _ _ _ none⟩ => true | _ => false) &&
        (match sldInstr .bias k with | ⟨none, .tcLd _ _ _ none⟩ => true | _ => false) &&
        (match sldInstr .plain k with | ⟨none, .tcLd _ _ _ none⟩ => true | _ => false)) = true := by
      decide +kernel
    have hk := fin_all_of_check hchk c
    cases r <;> simp only [Bool.and_eq_true] at hk
    · have h := hk.1.1; cases hsi : sldInstr .first c with
      | mk gd op => rw [hsi] at h hf; cases gd <;> try contradiction
                    cases op <;> try contradiction
                    rename_i ds ta sh red; cases red <;> try contradiction
                    exact fires_tcLd_orUb (.inr hsub0) hf
    · have h := hk.1.2; cases hsi : sldInstr .bias c with
      | mk gd op => rw [hsi] at h hf; cases gd <;> try contradiction
                    cases op <;> try contradiction
                    rename_i ds ta sh red; cases red <;> try contradiction
                    exact fires_tcLd_orUb (.inr hsub0) hf
    · have h := hk.2; cases hsi : sldInstr .plain c with
      | mk gd op => rw [hsi] at h hf; cases gd <;> try contradiction
                    cases op <;> try contradiction
                    rename_i ds ta sh red; cases red <;> try contradiction
                    exact fires_tcLd_orUb (.inr hsub0) hf
  | sldw c =>
    rw [hs] at hc hf; simp only [Ev, hs]
    have hpc_eq : (Site.sldw c).pc = (Site.sld .plain c).pc := rfl
    rw [hpc_eq] at hc hf
    obtain rfl := Option.some.inj (hc.symm.trans (sldInstr_code .plain c))
    simp only [Inv, hs, Site.first, midOk, Bool.false_eq_true, and_false, false_or] at hi
    obtain ⟨hk1, -⟩ := hi
    have hsub1 : t.sub = 1 := by rw [hat.2.2.1, hk1]; rfl
    have hwt : Assumptions.all.any (·.tcLdWait t.pc) = true := by
      rw [hat.1, hs, hpc_eq]; exact tcLdWait_plain c
    simp only [hk1, Fin.val_one, beq_self_eq_true, ↓reduceIte]
    have hchk : (List.finRange 4).all (fun k =>
        match sldInstr .plain k with | ⟨none, .tcLd _ _ _ none⟩ => true | _ => false) = true := by
      decide +kernel
    have h := fin_all_of_check hchk c
    cases hsi : sldInstr .plain c with
    | mk gd op =>
      rw [hsi] at h; cases gd <;> try contradiction
      cases op <;> try contradiction
      rename_i ds ta sh red; cases red <;> try contradiction
      obtain ⟨he, -⟩ := site_tc_ld_wait1 (sldInstr_code .plain c)
        (by rw [sldInstr_code .plain c, hsi]) hwt hsub1 hf
      exact .inl (by rw [he])
  | pst r q =>
    rw [hs] at hc hf; simp only [Ev, hs]
    obtain rfl := Option.some.inj (hc.symm.trans (pstInstr_code r q))
    have hwt : Assumptions.all.any (·.tcStWaitLd t.pc) = (Site.pst r q).delayed := by
      rw [hat.1, hs]; exact tcStWaitLd_pst r q
    have hchk : (List.finRange 4).all (fun k =>
        (match pstInstr .first k with | ⟨none, .tcSt _ _ _⟩ => true | _ => false) &&
        (match pstInstr .bias k with | ⟨none, .tcSt _ _ _⟩ => true | _ => false) &&
        (match pstInstr .plain k with | ⟨none, .tcSt _ _ _⟩ => true | _ => false)) = true := by
      decide +kernel
    have hk := fin_all_of_check hchk q
    have hsub : t.sub = d.k.val := hat.2.2.1
    have hblk : L.block % 32 = 0 := by rw [hp.block]
    cases r <;> simp only [Bool.and_eq_true] at hk
    · have h := hk.1.1; cases hpi : pstInstr .first q with
      | mk gd op =>
        rw [hpi] at h hf; cases gd <;> try contradiction
        cases op <;> try contradiction
        have hres := fires_tcSt_orUb hblk hf
        rwa [hwt, hsub] at hres
    · have h := hk.1.2; cases hpi : pstInstr .bias q with
      | mk gd op =>
        rw [hpi] at h hf; cases gd <;> try contradiction
        cases op <;> try contradiction
        have hres := fires_tcSt_orUb hblk hf
        rwa [hwt, hsub] at hres
    · have h := hk.2; cases hpi : pstInstr .plain q with
      | mk gd op =>
        rw [hpi] at h hf; cases gd <;> try contradiction
        cases op <;> try contradiction
        have hres := fires_tcSt_orUb hblk hf
        rwa [hwt, hsub] at hres
  | pwst r k =>
    rw [hs] at hc hf; simp only [Ev, hs]
    cases r <;> fin_cases k
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_22)
      exact fires_tcWaitSt_orUb hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_24)
      exact fires_tcWaitSt_orUb hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_32)
      exact fires_tcWaitSt_orUb hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_34)
      exact fires_tcWaitSt_orUb hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_42)
      exact fires_tcWaitSt_orUb hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_44)
      exact fires_tcWaitSt_orUb hf
  | stat pl =>
    rw [hs] at hc hf; simp only [Ev, hs]
    cases pl
    · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_store_12)
      exact fires_mem_store_wrOrUb rfl hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_store_13)
      exact fires_mem_store_wrOrUb rfl hf
  | fin k =>
    rw [hs] at hc hf; simp only [Ev, hs]
    fin_cases k
    · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_store_14)
      exact fires_mem_store_wrOrUb rfl hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_store_15)
      exact fires_mem_store_wrOrUb rfl hf
  | fence b =>
    rw [hs] at hc hf; simp only [Ev, hs]
    cases b
    · obtain ⟨he, -⟩ := site_fence_proxy hc Shard4.code_fence_1 hf
      exact ⟨_, _, by rw [he]⟩
    · obtain ⟨he, -⟩ := site_fence_proxy hc Shard4.code_fence_2 hf
      exact ⟨_, _, by rw [he]⟩
  | pws r =>
    rw [hs] at hc hf; simp only [Ev, hs]
    cases r
    · exact shape_warpBar_site hp hc Shard4.code_bar_6 hf
    · exact shape_warpBar_site hp hc Shard5.code_bar_9 hf
    · exact shape_warpBar_site hp hc Shard5.code_bar_11 hf
  | pel r =>
    rw [hs] at hc hf; simp only [Ev, hs]
    cases r
    · exact shape_elect_site hp hc Shard4.code_elect_58 hf
    · exact shape_elect_site hp hc Shard5.code_elect_59 hf
    · exact shape_elect_site hp hc Shard5.code_elect_60 hf
  | exit l =>
    rw [hs] at hc hf; simp only [Ev, hs]
    have hce : kernel.code[(Site.exit l).pc]? = some ⟨none, .ret⟩ := by
      cases l <;> simpa [Site.pc, Shard6.pc_exit_0, Shard6.instr_exit_0] using Shard6.code_exit_0
    obtain ⟨he, -⟩ := site_ret hc hce hf
    rw [he]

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
          GoodF (code p L g) d' t') ∨
      (succ p L g d e = none ∧ Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L)
        (g := g) u)) :
    StepAtL (code p L g) d where
  site _ := ⟨ins, hcode, hloc, hgd⟩
  step ins' hat hi hc hf := by
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    exact hstep hat hi hf

private theorem run_good {p : Params} {L : Launch} {g : Nat} {path : List (Nat × Instr)}
    {u : TState} {d' : D} (hc : checkCodeTable kernel path)
    (h : ∃ t', execPath Assumptions.all L g path u = some t' ∧ AtD p L g d' t' ∧ Inv d') :
    ∃ t'', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t'' ∧
      GoodF (code p L g) d' t'' :=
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
    (hc : Inv d → d = D.mk' d.site d.v) (h : StepAtL (code p L g) (D.mk' d.site d.v)) :
    StepAtL (code p L g) d := by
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
/-! ## 6. Control `stepAt` by site family -/

/-! ### Family A: `setmax`, `fin`, `exit`, `pws`, `stat`, `fence` -/

private theorem stepAt_setmax {p : Params} {L : Launch} {g : Nat} {v : V} :
    StepAtL (code p L g) (D.mk' .setmax v) := by
  refine stepAt_of_tau Shard3.code_setMaxReg_3 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨_, _, ho⟩ := site_set_max_reg Shard3.code_setMaxReg_3 Shard3.code_setMaxReg_3
    (by decide) hf
  obtain rfl := Option.some.inj ho.symm
  refine .inl (.inr ⟨D.mk' .bar1 v, PTX.next t, rfl, .refl, .inl ⟨?_, .inl ⟨rfl, rfl, rfl⟩⟩⟩)
  exact ⟨by simp [PTX.next, hat.1]; decide, hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1,
    hat.2.2.2.2.2⟩

private theorem stepAt_exit {p : Params} {L : Launch} {g : Nat} {l : Bool} {v : V} :
    StepAtL (code p L g) (D.mk' (.exit l) v) := by
  have hce : kernel.code[(Site.exit l).pc]? = some ⟨none, .ret⟩ := by
    cases l <;> simpa [Site.pc, Shard6.pc_exit_0, Shard6.instr_exit_0] using Shard6.code_exit_0
  refine stepAt_of_tau hce rfl rfl fun {t e u} _ _ hf => ?_
  obtain ⟨-, ho⟩ := site_ret hce hce hf
  cases ho

private theorem stepAt_fin {p : Params} {L : Launch} {g : Nat} (k : Fin 2) (v : V) :
    StepAtL (code p L g) (D.mk' (.fin k) v) := by
  fin_cases k
  · refine stepAt_of_tau Shard5.code_store_14 rfl rfl fun {t e u} hat _ hf => ?_
    obtain ⟨-, rfl⟩ := fires_mem_store_cont rfl rfl rfl rfl rfl rfl hat.2.2.1 hf
    refine .inl (.inr ⟨D.mk' (.fin 1) v, PTX.next t, rfl, .refl, .inl ⟨?_, .inl ⟨rfl, rfl, rfl⟩⟩⟩)
    exact ⟨by simp [PTX.next, hat.1]; decide, hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1,
      hat.2.2.2.2.2⟩
  · refine stepAt_of_tau Shard5.code_store_15 rfl rfl fun {t e u} hat _ hf => ?_
    obtain ⟨-, rfl⟩ := fires_mem_store_cont rfl rfl rfl rfl rfl rfl hat.2.2.1 hf
    refine .inl (.inr ⟨D.mk' .finarr v, PTX.next t, rfl, .refl, .inl ⟨?_, .inl ⟨rfl, rfl, rfl⟩⟩⟩)
    exact ⟨by simp [PTX.next, hat.1]; decide, hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1,
      hat.2.2.2.2.2⟩

private theorem stepAt_stat {p : Params} {L : Launch} {g : Nat} (pl : Bool) (v : V) :
    StepAtL (code p L g) (D.mk' (.stat pl) v) := by
  cases pl
  · refine stepAt_of_tau Shard5.code_store_12 rfl rfl fun {t e u} hat _ hf => ?_
    obtain ⟨-, rfl⟩ := fires_mem_store_cont rfl rfl rfl rfl rfl rfl hat.2.2.1 hf
    refine .inl (.inr ⟨D.mk' (.narr .bias) v, PTX.next t, rfl, .refl,
      .inl ⟨?_, .inl ⟨rfl, rfl, rfl⟩⟩⟩)
    have hsr := hat.2.2.2.2.2
    refine ⟨by simp [PTX.next, hat.1]; decide, hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1,
      hsr.1, hsr.2.1, hsr.2.2.1, hsr.2.2.2.1, hsr.2.2.2.2.1, ?_⟩
    exact biasRegs_frame hsr.2.2.2.2.2 (by dsimp only [D.mk']; decide) fun _ _ => rfl
  · refine stepAt_of_tau Shard5.code_store_13 rfl rfl fun {t e u} hat _ hf => ?_
    obtain ⟨-, rfl⟩ := fires_mem_store_cont rfl rfl rfl rfl rfl rfl hat.2.2.1 hf
    refine .inl (.inr ⟨D.mk' (.narr .plain) v, PTX.next t, rfl, .refl,
      .inl ⟨?_, .inl ⟨rfl, rfl, rfl⟩⟩⟩)
    have hsr := hat.2.2.2.2.2
    refine ⟨by simp [PTX.next, hat.1]; decide, hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1,
      hsr.1, hsr.2.1, hsr.2.2.1, ?_⟩
    exact plainRegs_frame hsr.2.2.2 (by dsimp only [D.mk']; decide) fun _ _ => rfl

private theorem stepAt_pws {p : Params} {L : Launch} {g : Nat}
    (r : Rd) (v : V) : StepAtL (code p L g) (D.mk' (.pws r) v) := by
  have hm : ∀ t, readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := fun _ => by
    pcc_close [readBits, truncBits, pure, Except.pure]
  have hmem : electMember (BitVec.ofNat 64 (2 ^ 32 - 1)).toNat (laneOf L g) := by
    have hlt : laneOf L g < 32 := Nat.mod_lt _ (by decide)
    generalize laneOf L g = l at hlt ⊢
    interval_cases l <;> decide
  cases r
  · refine stepAt_of_tau Shard4.code_bar_6 rfl rfl fun {t e u} hat _ hf => ?_
    obtain ⟨_, _, ho⟩ := site_warp_bar Shard4.code_bar_6 Shard4.code_bar_6 (hm t) hmem hf
    obtain rfl := Option.some.inj ho.symm
    have hsr := hat.2.2.2.2.2
    refine .inl (.inr ⟨D.mk' (.pel .first) v, PTX.next t, rfl, .refl,
      .inl ⟨⟨by simp [PTX.next, hat.1]; decide, hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1,
        hsr.1, hsr.2.1, hsr.2.2.1,
        tileRegs_frame hsr.2.2.2.1 (by dsimp only [D.mk']; decide) (fun _ _ => rfl),
        p1Regs_frame hsr.2.2.2.2 (by dsimp only [D.mk']; decide) (fun _ _ => rfl)⟩,
        .inl ⟨rfl, rfl, rfl⟩⟩⟩)
  · refine stepAt_of_tau Shard5.code_bar_9 rfl rfl fun {t e u} hat _ hf => ?_
    obtain ⟨_, _, ho⟩ := site_warp_bar Shard5.code_bar_9 Shard5.code_bar_9 (hm t) hmem hf
    obtain rfl := Option.some.inj ho.symm
    have hsr := hat.2.2.2.2.2
    refine .inl (.inr ⟨D.mk' (.pel .bias) v, PTX.next t, rfl, .refl,
      .inl ⟨⟨by simp [PTX.next, hat.1]; decide, hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1,
        hsr.1, hsr.2.1, hsr.2.2.1, hsr.2.2.2.1, hsr.2.2.2.2.1,
        biasRegs_frame hsr.2.2.2.2.2 (by dsimp only [D.mk']; decide) (fun _ _ => rfl)⟩,
        .inl ⟨rfl, rfl, rfl⟩⟩⟩)
  · refine stepAt_of_tau Shard5.code_bar_11 rfl rfl fun {t e u} hat _ hf => ?_
    obtain ⟨_, _, ho⟩ := site_warp_bar Shard5.code_bar_11 Shard5.code_bar_11 (hm t) hmem hf
    obtain rfl := Option.some.inj ho.symm
    have hsr := hat.2.2.2.2.2
    refine .inl (.inr ⟨D.mk' (.pel .plain) v, PTX.next t, rfl, .refl,
      .inl ⟨⟨by simp [PTX.next, hat.1]; decide, hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1,
        hsr.1, hsr.2.1, hsr.2.2.1,
        plainRegs_frame hsr.2.2.2 (by dsimp only [D.mk']; decide) (fun _ _ => rfl)⟩,
        .inl ⟨rfl, rfl, rfl⟩⟩⟩)

/-! ### Family B: All 32 bias loads `.bld b c` (`b : Bool`, `c : Fin 16`) -/

private theorem bld_meta_ok :
    (List.finRange 16).all (fun c =>
      (match bldInstr false c with
       | ⟨none, .mem a⟩ =>
         (a.rule == some .threadAccess) && (a.locSpace? == some .shared) &&
         (match a.addr.base with | .reg _ _ => true | _ => false) &&
         (a.kind == .load) && (a.sem == .weak) && (a.regs.length == 4) &&
         a.regs.all (fun r => !kFirstAll.contains r) &&
         checkCtlSkip Shard4.shardCode Shard4.basePc ((Site.bld false c).pc + 1)
           ((if c.val = 15 then Site.fence false else Site.bld false (c + 1)).pc) kFirstAll
       | _ => false) &&
      (match bldInstr true c with
       | ⟨none, .mem a⟩ =>
         (a.rule == some .threadAccess) && (a.locSpace? == some .shared) &&
         (match a.addr.base with | .reg _ _ => true | _ => false) &&
         (a.kind == .load) && (a.sem == .weak) && (a.regs.length == 4) &&
         a.regs.all (fun r => !kBiasAll.contains r) &&
         checkCtlSkip Shard4.shardCode Shard4.basePc ((Site.bld true c).pc + 1)
           ((if c.val = 15 then Site.fence true else Site.bld true (c + 1)).pc) kBiasAll
       | _ => false)) = true := by decide +kernel

private theorem stepAt_bld {p : Params} {L : Launch} {g : Nat} (b : Bool) (c : Fin 16)
    (v : V) (k : Fin 4) (acc : List Value) :
    StepAtL (code p L g) ⟨.bld b c, v, k, acc⟩ := by
  have hcode := bldInstr_code b c
  have hmeta := fin_all_of_check bld_meta_ok c
  simp only [Bool.and_eq_true] at hmeta
  have hmb : match bldInstr b c with
      | ⟨none, .mem a⟩ =>
        a.rule = some .threadAccess ∧ a.locSpace? = some .shared ∧
        (∃ br bw, a.addr.base = .reg br bw) ∧ a.kind = .load ∧ a.sem = .weak ∧
        a.regs.length = 4 ∧
        a.regs.all (fun r => !(if b then kBiasAll else kFirstAll).contains r) = true ∧
        checkCtlSkip Shard4.shardCode Shard4.basePc ((Site.bld b c).pc + 1)
          ((if c.val = 15 then Site.fence b else Site.bld b (c + 1)).pc)
          (if b then kBiasAll else kFirstAll) = true
      | _ => False := by
    cases b
    · have h := hmeta.1
      cases hbi : bldInstr false c with
      | mk gd op =>
        rw [hbi] at h; cases gd <;> try contradiction
        cases op <;> try contradiction
        rename_i a
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        refine ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, ?_, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
        cases hab : a.addr.base <;> simp [hab] at h
        exact ⟨_, _, rfl⟩
    · have h := hmeta.2
      cases hbi : bldInstr true c with
      | mk gd op =>
        rw [hbi] at h; cases gd <;> try contradiction
        cases op <;> try contradiction
        rename_i a
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        refine ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, ?_, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
        cases hab : a.addr.base <;> simp [hab] at h
        exact ⟨_, _, rfl⟩
  cases hbi : bldInstr b c with
  | mk gd op =>
    rw [hbi] at hmb hcode
    cases gd with
    | some _ => cases hmb
    | none =>
      cases op with
      | mem a =>
        obtain ⟨hrule, hsp, ⟨br, bw, hbase⟩, hkind, hsem, hlen, hdisj, hskip⟩ := hmb
        have hloc : (Op.mem a).isLocal = false := by
          have : a.space ≠ some .param := by
            intro hpar; simp [MemAccess.locSpace?, hpar] at hsp
          simp [Op.isLocal, this]
        have hnc := bldInstr_isLoad b c; rw [hbi] at hnc
        refine stepAt_of_tau hcode hloc rfl fun {t e u} hat hi hf => ?_
        obtain ⟨_, bs, he, hu⟩ := fires_mem_load_cont hrule hsp hbase hkind hsem hnc.2.1 hf
        subst hu
        simp only [afterLoad, hat.2.2.1, hat.2.2.2.1, hlen]
        cases hrb : rebuild 3 bs with
        | error f =>
          refine .inr ⟨by simp [succ, he, hrb], ⟨_, f, .refl, by simp [out]⟩⟩
        | ok x =>
          by_cases hk3 : k.val < 3
          · have hk1 : k.val + 1 < 4 := by omega
            have hkv : (k + 1).val = k.val + 1 := by
              rw [Fin.val_add]; simp only [Fin.val_one]; omega
            simp only [hk1, ↓reduceIte]
            refine .inl (.inr ⟨⟨.bld b c, v, k + 1, acc ++ [x]⟩,
              { t with sub := k.val + 1, acc := acc ++ [x] },
              by simp [succ, he, hrb, hk3], .refl, .inl ⟨?_, ?_⟩⟩)
            · exact ⟨hat.1, hat.2.1, hkv.symm, rfl, hat.2.2.2.2.1, hat.2.2.2.2.2⟩
            · simp only [Inv] at hi ⊢; simp [hi, hkv]
          · have hk1 : ¬ (k.val + 1 < 4) := by omega
            simp only [hk1, ↓reduceIte]
            have hbase_le : Shard4.basePc ≤ (Site.bld b c).pc + 1 := by
              cases b <;> fin_cases c <;> decide
            have hdisj' : ∀ r ∈ (if b then kBiasAll else kFirstAll), r ∉ a.regs := by
              intro r hr hmem
              have := List.all_eq_true.mp hdisj r hmem
              rw [List.contains_iff_mem.mpr hr] at this; cases this
            have hskel := setRegs_skel t a.regs (acc ++ [x])
            refine stepTo (d' := D.mk' (if c.val = 15 then .fence b else .bld b (c + 1)) v)
              (by simp [succ, he, hrb, hk3]) ?_
            refine ctlSkip_good Shard4.shardCode_ok hbase_le hskip
              (by simp [hat.1]) (hskel.2.1.trans hat.2.1) rfl rfl
              fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
            have hkeep : ∀ r ∈ (if b then kBiasAll else kFirstAll), t1.regs r = t.regs r := by
              intro r hr
              exact (hreg1 r hr).trans (setRegs_get_not_mem t a.regs _ r (hdisj' r hr))
            refine ⟨t1, .refl, .inl ⟨⟨hpc1, hf1, hs1, ha1, ?_, ?_⟩, ?_⟩⟩
            · exact startRegs_frame hat.2.2.2.2.1 fun r hr => hkeep r (by
                cases b <;> simp [kFirstAll, kBiasAll, hr])
            · have hsr := hat.2.2.2.2.2
              cases b
              · have hgap : ∀ d ∈ [3424, 3445, 3480, 3582, 3589, 3592],
                    d < (if c.val = 15 then Site.fence false else Site.bld false (c + 1)).pc →
                    d < (Site.bld false c).pc := by fin_cases c <;> decide
                have hst := stageRegs_frame hsr.2.2.1 fun r hr =>
                  hkeep r (by simp [kFirstAll, hr])
                have hti := tileRegs_frame hsr.2.2.2 hgap (fun r hr =>
                  hkeep r (by simp [kFirstAll, hr])) (by fin_cases c <;> simp [Site.pc])
                have h1215 : t1.regs (dstAt 3104) = some (w32 (laneW L g)) := by
                  rw [rS4_eq.1]; exact (hkeep 1215 (by simp [kFirstAll])).trans (by
                    simpa [rS4_eq] using hsr.1)
                have h441 : t1.regs (dstAt 3117) = some (.pred (skipFirst p L g)) := by
                  rw [rS4_eq.2.1]; exact (hkeep 441 (by simp [kFirstAll])).trans (by
                    simpa [rS4_eq] using hsr.2.1)
                split <;> rename_i hc <;> exact ⟨h1215, h441, hst, by simpa [hc] using hti⟩
              · have hgap : ∀ d ∈ [5180, 5188, 5270, 5277, 5535, 5681, 6307, 6531, 6551, 6557],
                    d < (if c.val = 15 then Site.fence true else Site.bld true (c + 1)).pc →
                    d < (Site.bld true c).pc := by fin_cases c <;> decide
                have hbi := biasRegs_frame hsr.2.2.2.2.2 hgap (fun r hr =>
                  hkeep r (by simp [kBiasAll, hr])) (by fin_cases c <;> simp [Site.pc])
                  (by fin_cases c <;> simp [Site.pc])
                have h1215 : t1.regs (dstAt 3104) = some (w32 (laneW L g)) := by
                  rw [rS4_eq.1]; exact (hkeep 1215 (by simp [kBiasAll])).trans (by
                    simpa [rS4_eq] using hsr.1)
                have h441 : t1.regs (dstAt 3117) = some (.pred (skipFirst p L g)) := by
                  rw [rS4_eq.2.1]; exact (hkeep 441 (by simp [kBiasAll])).trans (by
                    simpa [rS4_eq] using hsr.2.1)
                have h5127 : t1.regs (dstAt 3282) = some (w32 (nbW L g)) := by
                  rw [rS4_eq.2.2.2.2.2.2.2.2.2.2.2.2.1]
                  exact (hkeep 5127 (by simp [kBiasAll])).trans (by simpa [rS4_eq] using hsr.2.2.1)
                have h1226 : t1.regs (dstAt 3398) = some (w32 (r166 p L g v)) := by
                  rw [rS4b_eq.2.2.2.2.2.2.2.2.1]
                  exact (hkeep 1226 (by simp [kBiasAll])).trans (by
                    simpa [rS4b_eq] using hsr.2.2.2.1)
                have h1229 : t1.regs (dstAt 3423) = some (w32 (r169 p L g v)) := by
                  rw [rS4b_eq.2.2.2.2.2.2.2.2.2.2.1]
                  exact (hkeep 1229 (by simp [kBiasAll])).trans (by
                    simpa [rS4b_eq] using hsr.2.2.2.2.1)
                split <;> rename_i hc <;>
                  exact ⟨h1215, h441, h5127, h1226, h1229, by simpa [hc] using hbi⟩
            · exact inv_mk _ (by split <;> rfl)
      | _ => cases hmb

/-! ### Family C: All 12 `sld r c` and 4 `sldw c` -/

private theorem sld_plain_meta_ok :
    (List.finRange 4).all (fun c =>
      match sldInstr .plain c with
      | ⟨none, .tcLd ds _ .s32x32b none⟩ => ds.all (fun r => !kPlainAll.contains r)
      | _ => false) = true := by decide +kernel

private theorem stepAt_sld_plain {p : Params} {L : Launch} {g : Nat} (c : Fin 4) (v : V) :
    StepAtL (code p L g) (D.mk' (.sld .plain c) v) := by
  have hcode := sldInstr_code .plain c
  have hmeta := fin_all_of_check sld_plain_meta_ok c
  cases hsi : sldInstr .plain c with
  | mk gd op =>
    rw [hsi] at hmeta hcode
    cases gd <;> try contradiction
    cases op <;> try contradiction
    rename_i ds ta sh red
    cases sh <;> try contradiction
    cases red <;> try contradiction
    refine stepAt_of_tau hcode rfl rfl fun {t e u} hat _ hf => ?_
    have hcont := fires_tcLd_cont (fun _ h => by cases h) hf
    have hwt : Assumptions.all.any (·.tcLdWait t.pc) = true := by
      rw [hat.1]; exact tcLdWait_plain c
    simp only [hwt, hat.2.2.1, ↓reduceIte] at hcont
    obtain ⟨_, vals, _, he, rfl⟩ := hcont
    have hdisj : ∀ r ∈ kPlainAll, r ∉ ds := fun r hr hm => by
      have := List.all_eq_true.mp hmeta r hm
      rw [List.contains_iff_mem.mpr hr] at this; cases this
    have hskel := setRegs_skel (PTX.next t) ds vals
    have hsr := hat.2.2.2.2.2
    refine .inl (.inr ⟨⟨.sldw c, v, 1, []⟩, _, by simp [succ, he], .refl,
      .inl ⟨⟨hat.1, hskel.2.1.trans hat.2.1, rfl, hskel.2.2.2.trans hat.2.2.2.1, ?_, ?_⟩,
        .inr ⟨rfl, rfl⟩⟩⟩)
    · exact startRegs_frame hat.2.2.2.2.1 fun r hr =>
        setRegs_get_not_mem (PTX.next t) ds _ r (hdisj r (by simp [kPlainAll, hr]))
    · refine ⟨?_, ?_, ?_, plainRegs_frame hsr.2.2.2 (fun _ _ h => h) fun r hr =>
        setRegs_get_not_mem (PTX.next t) ds _ r (hdisj r (by simp [kPlainAll, hr]))⟩
      · rw [rS4_eq.1]
        exact (setRegs_get_not_mem (PTX.next t) ds _ 1215 (hdisj 1215 (by simp [kPlainAll]))).trans
          (by simpa [PTX.next, rS4_eq] using hsr.1)
      · rw [rS4_eq.2.1]
        exact (setRegs_get_not_mem (PTX.next t) ds _ 441 (hdisj 441 (by simp [kPlainAll]))).trans
          (by simpa [PTX.next, rS4_eq] using hsr.2.1)
      · rw [rS4_eq.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact (setRegs_get_not_mem (PTX.next t) ds _ 5127 (hdisj 5127 (by simp [kPlainAll]))).trans
          (by simpa [PTX.next, rS4_eq] using hsr.2.2.1)

/-! ### Family D: All 12 `pst r q` and 6 `pwst r k` -/

private theorem pst_meta_ok :
    (List.finRange 4).all (fun q =>
      (match pstInstr .first q with
       | ⟨none, .tcSt _ _ _⟩ =>
         checkCtlSkip Shard4.shardCode Shard4.basePc ((Site.pst .first q).pc + 1)
           (pstNext .first q).pc kFirstAll
       | _ => false) &&
      (match pstInstr .bias q with
       | ⟨none, .tcSt _ _ _⟩ =>
         checkCtlSkip Shard5.shardCode Shard5.basePc ((Site.pst .bias q).pc + 1)
           (pstNext .bias q).pc kBiasAll
       | _ => false) &&
      (match pstInstr .plain q with
       | ⟨none, .tcSt _ _ _⟩ =>
         checkCtlSkip Shard5.shardCode Shard5.basePc ((Site.pst .plain q).pc + 1)
           (pstNext .plain q).pc kPlainAll
       | _ => false)) = true := by decide +kernel

private theorem stepAt_pst {p : Params} {L : Launch} {g : Nat} (r : Rd) (q : Fin 4)
    (v : V) (k : Fin 4) (acc : List Value) :
    StepAtL (code p L g) ⟨.pst r q, v, k, acc⟩ := by
  have hcode := pstInstr_code r q
  have hmeta := fin_all_of_check pst_meta_ok q
  simp only [Bool.and_eq_true] at hmeta
  cases r
  · have hm := hmeta.1.1
    cases hpi : pstInstr .first q with
    | mk gd op =>
      rw [hpi] at hm hcode
      cases gd <;> try contradiction
      cases op <;> try contradiction
      refine stepAt_of_tau hcode rfl rfl fun {t e u} hat hi hf => ?_
      have hcont := fires_tcSt_cont hf
      have hwt : Assumptions.all.any (·.tcStWaitLd t.pc) = (Site.pst .first q).delayed := by
        rw [hat.1]; exact tcStWaitLd_pst .first q
      rw [hwt, hat.2.2.1] at hcont
      by_cases hd0 : (Site.pst .first q).delayed = true ∧ k = 0
      · obtain ⟨hdel, rfl⟩ := hd0
        have hq0 : q = 0 := by fin_cases q <;> simp [Site.delayed] at hdel ⊢
        subst hq0
        simp only [hdel, Fin.val_zero, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hcont
        obtain ⟨_, rfl⟩ := hcont
        have ha0 : acc = [] := by
          simp only [Inv, midOk] at hi
          rcases hi with ⟨_, ha0, _⟩ | ⟨hk1, _⟩
          · exact ha0
          · cases hk1
        exact .inl (.inr ⟨⟨.pst .first 0, v, 1, []⟩, { t with sub := 1 },
          by simp [succ, ha0], .refl,
          .inl ⟨⟨hat.1, hat.2.1, rfl, by rw [hat.2.2.2.1, ha0],
            hat.2.2.2.2.1, hat.2.2.2.2.2⟩, .inr ⟨rfl, rfl⟩⟩⟩)
      · have hcond : ((Site.pst .first q).delayed && (k.val == 0)) = false := by
          cases hdel : (Site.pst .first q).delayed
          · rfl
          · have hkn : k.val ≠ 0 := fun h0 => hd0 ⟨hdel, Fin.ext h0⟩
            simp [beq_false_of_ne hkn]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hcont
        obtain ⟨_, rfl⟩ := hcont
        have hnext : succ p L g ⟨.pst .first q, v, k, acc⟩ e =
            some (some (D.mk' (pstNext .first q) v)) := by
          fin_cases q
          · have hkn : k ≠ 0 := fun h0 => hd0 ⟨rfl, h0⟩
            simp [succ, hkn, pstNext]
          · rfl
          · rfl
          · rfl
        have hpc_u : (if (Site.pst .first q).delayed = true then { PTX.next t with sub := 0 }
            else PTX.next t).pc = (Site.pst .first q).pc + 1 := by
          split_ifs <;> simp [PTX.next, hat.1]
        have hf_u : (if (Site.pst .first q).delayed = true then { PTX.next t with sub := 0 }
            else PTX.next t).fault = none := by
          split_ifs <;> exact hat.2.1
        have hs_u : (if (Site.pst .first q).delayed = true then { PTX.next t with sub := 0 }
            else PTX.next t).sub = 0 := by
          split_ifs
          · rfl
          · rename_i hnw
            have hk0 : k = 0 := by
              simp only [Inv, midOk] at hi
              rcases hi with ⟨hk0, _, _⟩ | hm'
              · exact hk0
              · fin_cases q <;> simp [Site.delayed] at hnw hm'
            rw [PTX.next, hat.2.2.1, hk0]; rfl
        have ha_u : (if (Site.pst .first q).delayed = true then { PTX.next t with sub := 0 }
            else PTX.next t).acc = [] := by
          have ha0 : acc = [] := by
            simp only [Inv, midOk] at hi
            rcases hi with ⟨_, ha0, _⟩ | hm'
            · exact ha0
            · fin_cases q <;> simp at hm'; exact hm'.2
          split_ifs <;> simp [PTX.next, hat.2.2.2.1, ha0]
        have hreg_u : ∀ r, (if (Site.pst .first q).delayed = true then
            { PTX.next t with sub := 0 } else PTX.next t).regs r = t.regs r := fun r => by
          split_ifs <;> rfl
        refine stepTo hnext ?_
        refine ctlSkip_good Shard4.shardCode_ok (by fin_cases q <;> decide) hm
          hpc_u hf_u hs_u ha_u fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
        have hsr := hat.2.2.2.2.2
        have hreg_eq : ∀ r ∈ kFirstAll, t1.regs r = t.regs r := fun r hr =>
          (hreg1 r hr).trans (hreg_u r)
        have hgapT : ∀ d ∈ [3424, 3445, 3480, 3582, 3589, 3592],
            d < (pstNext .first q).pc → d < (Site.pst .first q).pc := by fin_cases q <;> decide
        have hgapP : ∀ d ∈ [4846, 4866, 4873],
            d < (pstNext .first q).pc → d < (Site.pst .first q).pc := by fin_cases q <;> decide
        refine ⟨t1, .refl, .inl ⟨⟨hpc1, hf1, hs1, ha1,
          startRegs_frame hat.2.2.2.2.1 (fun r' hr' => hreg_eq r' (by simp [kFirstAll, hr'])), ?_⟩,
          inv_mk _ (by fin_cases q <;> rfl)⟩⟩
        have h1215 : t1.regs (dstAt 3104) = some (w32 (laneW L g)) := by
          rw [rS4_eq.1]
          exact (hreg_eq 1215 (by simp [kFirstAll])).trans (by simpa [rS4_eq] using hsr.1)
        have h441 : t1.regs (dstAt 3117) = some (.pred (skipFirst p L g)) := by
          rw [rS4_eq.2.1]
          exact (hreg_eq 441 (by simp [kFirstAll])).trans (by simpa [rS4_eq] using hsr.2.1)
        have hst := stageRegs_frame hsr.2.2.1 fun r' hr' => hreg_eq r' (by simp [kFirstAll, hr'])
        have hti := tileRegs_frame hsr.2.2.2.1 hgapT (fun r' hr' =>
          hreg_eq r' (by simp [kFirstAll, hr'])) (by fin_cases q <;> simp [Site.pc, Rd.pc, pstNext])
        have hp1 := p1Regs_frame hsr.2.2.2.2 hgapP (fun r' hr' =>
          hreg_eq r' (by simp [kFirstAll, hr'])) (by fin_cases q <;> simp [Site.pc, Rd.pc, pstNext])
        fin_cases q <;> exact ⟨h1215, h441, hst, hti, hp1⟩
  · have hm := hmeta.1.2
    cases hpi : pstInstr .bias q with
    | mk gd op =>
      rw [hpi] at hm hcode
      cases gd <;> try contradiction
      cases op <;> try contradiction
      refine stepAt_of_tau hcode rfl rfl fun {t e u} hat hi hf => ?_
      have hcont := fires_tcSt_cont hf
      have hwt : Assumptions.all.any (·.tcStWaitLd t.pc) = (Site.pst .bias q).delayed := by
        rw [hat.1]; exact tcStWaitLd_pst .bias q
      rw [hwt, hat.2.2.1] at hcont
      by_cases hd0 : (Site.pst .bias q).delayed = true ∧ k = 0
      · obtain ⟨hdel, rfl⟩ := hd0
        have hq0 : q = 0 := by fin_cases q <;> simp [Site.delayed] at hdel ⊢
        subst hq0
        simp only [hdel, Fin.val_zero, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hcont
        obtain ⟨_, rfl⟩ := hcont
        have ha0 : acc = [] := by
          simp only [Inv, midOk] at hi
          rcases hi with ⟨_, ha0, _⟩ | ⟨hk1, _⟩
          · exact ha0
          · cases hk1
        exact .inl (.inr ⟨⟨.pst .bias 0, v, 1, []⟩, { t with sub := 1 },
          by simp [succ, ha0], .refl,
          .inl ⟨⟨hat.1, hat.2.1, rfl, by rw [hat.2.2.2.1, ha0],
            hat.2.2.2.2.1, hat.2.2.2.2.2⟩, .inr ⟨rfl, rfl⟩⟩⟩)
      · have hcond : ((Site.pst .bias q).delayed && (k.val == 0)) = false := by
          cases hdel : (Site.pst .bias q).delayed
          · rfl
          · have hkn : k.val ≠ 0 := fun h0 => hd0 ⟨hdel, Fin.ext h0⟩
            simp [beq_false_of_ne hkn]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hcont
        obtain ⟨_, rfl⟩ := hcont
        have hnext : succ p L g ⟨.pst .bias q, v, k, acc⟩ e =
            some (some (D.mk' (pstNext .bias q) v)) := by
          fin_cases q
          · have hkn : k ≠ 0 := fun h0 => hd0 ⟨rfl, h0⟩
            simp [succ, hkn, pstNext]
          · rfl
          · rfl
          · rfl
        have hpc_u : (if (Site.pst .bias q).delayed = true then { PTX.next t with sub := 0 }
            else PTX.next t).pc = (Site.pst .bias q).pc + 1 := by
          split_ifs <;> simp [PTX.next, hat.1]
        have hf_u : (if (Site.pst .bias q).delayed = true then { PTX.next t with sub := 0 }
            else PTX.next t).fault = none := by
          split_ifs <;> exact hat.2.1
        have hs_u : (if (Site.pst .bias q).delayed = true then { PTX.next t with sub := 0 }
            else PTX.next t).sub = 0 := by
          split_ifs
          · rfl
          · rename_i hnw
            have hk0 : k = 0 := by
              simp only [Inv, midOk] at hi
              rcases hi with ⟨hk0, _, _⟩ | hm'
              · exact hk0
              · fin_cases q <;> simp [Site.delayed] at hnw hm'
            rw [PTX.next, hat.2.2.1, hk0]; rfl
        have ha_u : (if (Site.pst .bias q).delayed = true then { PTX.next t with sub := 0 }
            else PTX.next t).acc = [] := by
          have ha0 : acc = [] := by
            simp only [Inv, midOk] at hi
            rcases hi with ⟨_, ha0, _⟩ | hm'
            · exact ha0
            · fin_cases q <;> simp at hm'; exact hm'.2
          split_ifs <;> simp [PTX.next, hat.2.2.2.1, ha0]
        have hreg_u : ∀ r, (if (Site.pst .bias q).delayed = true then
            { PTX.next t with sub := 0 } else PTX.next t).regs r = t.regs r := fun r => by
          split_ifs <;> rfl
        refine stepTo hnext ?_
        refine ctlSkip_good Shard5.shardCode_ok (by fin_cases q <;> decide) hm
          hpc_u hf_u hs_u ha_u fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
        have hsr := hat.2.2.2.2.2
        have hreg_eq : ∀ r ∈ kBiasAll, t1.regs r = t.regs r := fun r hr =>
          (hreg1 r hr).trans (hreg_u r)
        have hgap : ∀ d ∈ [5180, 5188, 5270, 5277, 5535, 5681, 6307, 6531, 6551, 6557],
            d < (pstNext .bias q).pc → d < (Site.pst .bias q).pc := by fin_cases q <;> decide
        refine ⟨t1, .refl, .inl ⟨⟨hpc1, hf1, hs1, ha1,
          startRegs_frame hat.2.2.2.2.1 (fun r' hr' => hreg_eq r' (by simp [kBiasAll, hr'])), ?_⟩,
          inv_mk _ (by fin_cases q <;> rfl)⟩⟩
        have h1215 : t1.regs (dstAt 3104) = some (w32 (laneW L g)) := by
          rw [rS4_eq.1]
          exact (hreg_eq 1215 (by simp [kBiasAll])).trans (by simpa [rS4_eq] using hsr.1)
        have h441 : t1.regs (dstAt 3117) = some (.pred (skipFirst p L g)) := by
          rw [rS4_eq.2.1]
          exact (hreg_eq 441 (by simp [kBiasAll])).trans (by simpa [rS4_eq] using hsr.2.1)
        have h5127 : t1.regs (dstAt 3282) = some (w32 (nbW L g)) := by
          rw [rS4_eq.2.2.2.2.2.2.2.2.2.2.2.2.1]
          exact (hreg_eq 5127 (by simp [kBiasAll])).trans (by simpa [rS4_eq] using hsr.2.2.1)
        have h1226 : t1.regs (dstAt 3398) = some (w32 (r166 p L g v)) := by
          rw [rS4b_eq.2.2.2.2.2.2.2.2.1]
          exact (hreg_eq 1226 (by simp [kBiasAll])).trans (by simpa [rS4b_eq] using hsr.2.2.2.1)
        have h1229 : t1.regs (dstAt 3423) = some (w32 (r169 p L g v)) := by
          rw [rS4b_eq.2.2.2.2.2.2.2.2.2.2.1]
          exact (hreg_eq 1229 (by simp [kBiasAll])).trans (by simpa [rS4b_eq] using hsr.2.2.2.2.1)
        have hbi := biasRegs_frame hsr.2.2.2.2.2 hgap (fun r' hr' =>
          hreg_eq r' (by simp [kBiasAll, hr'])) (by fin_cases q <;> simp [Site.pc, Rd.pc, pstNext])
          (by fin_cases q <;> simp [Site.pc, Rd.pc, pstNext])
        fin_cases q <;> exact ⟨h1215, h441, h5127, h1226, h1229, hbi⟩
  · have hm := hmeta.2
    cases hpi : pstInstr .plain q with
    | mk gd op =>
      rw [hpi] at hm hcode
      cases gd <;> try contradiction
      cases op <;> try contradiction
      refine stepAt_of_tau hcode rfl rfl fun {t e u} hat hi hf => ?_
      have hcont := fires_tcSt_cont hf
      have hwt : Assumptions.all.any (·.tcStWaitLd t.pc) = false := by
        rw [hat.1]; exact tcStWaitLd_pst .plain q
      simp only [hwt, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hcont
      obtain ⟨_, rfl⟩ := hcont
      have hk0 : k = 0 ∧ acc = [] := by
        simp only [Inv, midOk, or_false] at hi; exact ⟨hi.1, hi.2.1⟩
      refine stepTo rfl ?_
      refine ctlSkip_good Shard5.shardCode_ok (by fin_cases q <;> decide) hm
        (by simp [PTX.next, hat.1]) hat.2.1 (hat.2.2.1.trans (by rw [hk0.1]; rfl))
        (hat.2.2.2.1.trans hk0.2)
        fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
      have hsr := hat.2.2.2.2.2
      have hgap : ∀ d ∈ [6889, 7436, 7456, 7462],
          d < (pstNext .plain q).pc → d < (Site.pst .plain q).pc := by fin_cases q <;> decide
      refine ⟨t1, .refl, .inl ⟨⟨hpc1, hf1, hs1, ha1,
        startRegs_frame hat.2.2.2.2.1 (fun r' hr' => hreg1 r' (by simp [kPlainAll, hr'])), ?_⟩,
        inv_mk _ (by fin_cases q <;> rfl)⟩⟩
      have h1215 : t1.regs (dstAt 3104) = some (w32 (laneW L g)) := by
        rw [rS4_eq.1]
        exact (hreg1 1215 (by simp [kPlainAll])).trans (by simpa [PTX.next, rS4_eq] using hsr.1)
      have h441 : t1.regs (dstAt 3117) = some (.pred (skipFirst p L g)) := by
        rw [rS4_eq.2.1]
        exact (hreg1 441 (by simp [kPlainAll])).trans (by simpa [PTX.next, rS4_eq] using hsr.2.1)
      have h5127 : t1.regs (dstAt 3282) = some (w32 (nbW L g)) := by
        rw [rS4_eq.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact (hreg1 5127 (by simp [kPlainAll])).trans (by simpa [PTX.next, rS4_eq] using hsr.2.2.1)
      have hpl := plainRegs_frame hsr.2.2.2 hgap (fun r' hr' =>
        hreg1 r' (by simp [kPlainAll, hr'])) (by fin_cases q <;> simp [Site.pc, Rd.pc, pstNext])
      fin_cases q <;> exact ⟨h1215, h441, h5127, hpl⟩

/-! ### Remaining Family C: `sld .first`, `sld .bias`, `sldw` -/

private theorem sld_fb_meta_ok :
    (List.finRange 4).all (fun c =>
      (match sldInstr .first c with
       | ⟨none, .tcLd ds _ .s32x32b none⟩ => ds.all (fun r => !kFirstAll.contains r)
       | _ => false) &&
      (match sldInstr .bias c with
       | ⟨none, .tcLd ds _ .s32x32b none⟩ => ds.all (fun r => !kBiasAll.contains r)
       | _ => false)) = true := by decide +kernel

private theorem stepAt_sld_first {p : Params} {L : Launch} {g : Nat} (c : Fin 4) (v : V) :
    StepAtL (code p L g) (D.mk' (.sld .first c) v) := by
  have hcode := sldInstr_code .first c
  have hmeta := (Bool.and_eq_true _ _).mp (fin_all_of_check sld_fb_meta_ok c) |>.1
  cases hsi : sldInstr .first c with
  | mk gd op =>
    rw [hsi] at hmeta hcode
    cases gd <;> try contradiction
    cases op <;> try contradiction
    rename_i ds ta sh red
    cases sh <;> try contradiction
    cases red <;> try contradiction
    refine stepAt_of_tau hcode rfl rfl fun {t e u} hat _ hf => ?_
    have hcont := fires_tcLd_cont (fun _ h => by cases h) hf
    have hwt : Assumptions.all.any (·.tcLdWait t.pc) = false := by
      rw [hat.1]; exact tcLdWait_first_bias .first c (by decide)
    simp only [hwt, Bool.false_eq_true, ↓reduceIte] at hcont
    obtain ⟨_, vals, _, he, rfl⟩ := hcont
    have hdisj : ∀ r ∈ kFirstAll, r ∉ ds := fun r hr hm => by
      have := List.all_eq_true.mp hmeta r hm
      rw [List.contains_iff_mem.mpr hr] at this; cases this
    have hskel := setRegs_skel (PTX.next t) ds vals
    have hsr := hat.2.2.2.2.2
    refine stepTo (d' := D.mk' (if c.val = 3 then .wb false else .sld .first (c + 1)) v)
      (by simp [succ, he, afterLoads]) ?_
    fin_cases c <;> dsimp only at hat hsr ⊢
    · -- c = 0: ctlSkip 3429..3445 then ori 3445 (r2913 = ori tmS 32)
      refine ctlSkip_good Shard4.shardCode_ok (lo := 3429) (hi := 3445) (keep := kFirstAll)
        (by decide) (by decide +kernel) (hskel.1.trans (by simp [PTX.next, hat.1]; decide))
        (hskel.2.1.trans hat.2.1) (hskel.2.2.1.trans hat.2.2.1) (hskel.2.2.2.trans hat.2.2.2.1)
        fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
      have hkeep : ∀ r ∈ kFirstAll, t1.regs r = t.regs r := fun r hr =>
        (hreg1 r hr).trans (setRegs_get_not_mem (PTX.next t) ds _ r (hdisj r hr))
      have htm : t1.regs 2788 = some (w32 (tmS L g)) := by
        exact (hkeep 2788 (by simp [kFirstAll, kStage])).trans
          (by simpa [rS4_eq] using hsr.2.2.1.2.2.2.2.2.2.2.1)
      cases t1; simp only at hpc1 hf1 hs1 ha1; subst hpc1 hf1 hs1 ha1
      refine run_good (checkCodeTable_drop_take 16 1 Paths4.path_entry_716_ok) ⟨_,
          by pcc_sm [Paths4.path_entry_716, execLocalA_core, htm, PTX.next, setReg,
              Function.update], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      · refine ⟨rfl, rfl, rfl, rfl,
          startRegs_frame hat.2.2.2.2.1 (fun r hr => by
            have := hkeep r (by simp [kFirstAll, hr]); simp [kStart] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simpa [Function.update] using this), ?_⟩
        refine ⟨by rw [rS4_eq.1]; simpa [Function.update] using
            (hkeep 1215 (by simp [kFirstAll])).trans (by simpa [rS4_eq] using hsr.1),
          by rw [rS4_eq.2.1]; simpa [Function.update] using
            (hkeep 441 (by simp [kFirstAll])).trans (by simpa [rS4_eq] using hsr.2.1),
          stageRegs_frame hsr.2.2.1 (fun r hr => by
            have hne : r ≠ 2913 := by
              simp [kStage, List.mem_map, List.mem_range] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                ⟨i, hi, rfl⟩ <;> omega
            simpa [Function.update, hne] using hkeep r (by simp [kFirstAll, hr])), ?_⟩
        have hti := tileRegs_frame hsr.2.2.2 (pc' := 3428)
            (by dsimp only [D.mk']; decide) fun r hr =>
          hkeep r (by simp [kFirstAll, hr])
        rcases hti with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, h10, h11, h12, h13⟩
        simp only [TileRegs, rS4b_eq] at *
        refine ⟨by simpa [Function.update] using h0, by simpa [Function.update] using h1,
          by simpa [Function.update] using h2, by simpa [Function.update] using h3,
          by simpa [Function.update] using h4, by simpa [Function.update] using h5,
          by simpa [Function.update] using h6, by simpa [Function.update] using h7,
          fun _ => ⟨by simpa [Function.update] using (h8 (by decide)).1,
            by simpa [Function.update] using (h8 (by decide)).2⟩,
          fun _ => by simp [Function.update, ori, w32, r32, i32, truncBits],
          fun hlt => absurd hlt (by decide), fun hlt => absurd hlt (by decide),
          fun hlt => absurd hlt (by decide), fun hlt => absurd hlt (by decide)⟩
    · -- c = 1: ctlSkip 3447..3463
      refine ctlSkip_good Shard4.shardCode_ok (lo := 3447) (hi := 3463) (keep := kFirstAll)
        (by decide) (by decide +kernel) (hskel.1.trans (by simp [PTX.next, hat.1]; decide))
        (hskel.2.1.trans hat.2.1) (hskel.2.2.1.trans hat.2.2.1) (hskel.2.2.2.trans hat.2.2.2.1)
        fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
      have hkeep : ∀ r ∈ kFirstAll, t1.regs r = t.regs r := fun r hr =>
        (hreg1 r hr).trans (setRegs_get_not_mem (PTX.next t) ds _ r (hdisj r hr))
      refine ⟨t1, .refl, .inl ⟨⟨hpc1, hf1, hs1, ha1,
        startRegs_frame hat.2.2.2.2.1 (fun r hr => hkeep r (by simp [kFirstAll, hr])),
        by rw [rS4_eq.1]; exact (hkeep 1215 (by simp [kFirstAll])).trans
            (by simpa [rS4_eq] using hsr.1),
        by rw [rS4_eq.2.1]; exact (hkeep 441 (by simp [kFirstAll])).trans
            (by simpa [rS4_eq] using hsr.2.1),
        stageRegs_frame hsr.2.2.1 (fun r hr => hkeep r (by simp [kFirstAll, hr])),
        tileRegs_frame hsr.2.2.2 (by dsimp only [D.mk']; decide)
            (fun r hr => hkeep r (by simp [kFirstAll, hr]))⟩,
        .inl ⟨rfl, rfl, rfl⟩⟩⟩
    · -- c = 2: ctlSkip 3464..3480 then ori 3480 (r2978 = ori tmS 96)
      refine ctlSkip_good Shard4.shardCode_ok (lo := 3464) (hi := 3480) (keep := kFirstAll)
        (by decide) (by decide +kernel) (hskel.1.trans (by simp [PTX.next, hat.1]; decide))
        (hskel.2.1.trans hat.2.1) (hskel.2.2.1.trans hat.2.2.1) (hskel.2.2.2.trans hat.2.2.2.1)
        fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
      have hkeep : ∀ r ∈ kFirstAll, t1.regs r = t.regs r := fun r hr =>
        (hreg1 r hr).trans (setRegs_get_not_mem (PTX.next t) ds _ r (hdisj r hr))
      have htm : t1.regs 2788 = some (w32 (tmS L g)) := by
        exact (hkeep 2788 (by simp [kFirstAll, kStage])).trans
          (by simpa [rS4_eq] using hsr.2.2.1.2.2.2.2.2.2.2.1)
      cases t1; simp only at hpc1 hf1 hs1 ha1; subst hpc1 hf1 hs1 ha1
      refine run_good (checkCodeTable_drop_take 16 1 Paths4.path_entry_718_ok) ⟨_,
          by pcc_sm [Paths4.path_entry_718, execLocalA_core, htm, PTX.next, setReg,
              Function.update], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      · refine ⟨rfl, rfl, rfl, rfl,
          startRegs_frame hat.2.2.2.2.1 (fun r hr => by
            have := hkeep r (by simp [kFirstAll, hr]); simp [kStart] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simpa [Function.update] using this), ?_⟩
        refine ⟨by rw [rS4_eq.1]; simpa [Function.update] using
            (hkeep 1215 (by simp [kFirstAll])).trans (by simpa [rS4_eq] using hsr.1),
          by rw [rS4_eq.2.1]; simpa [Function.update] using
            (hkeep 441 (by simp [kFirstAll])).trans (by simpa [rS4_eq] using hsr.2.1),
          stageRegs_frame hsr.2.2.1 (fun r hr => by
            have hne : r ≠ 2978 := by
              simp [kStage, List.mem_map, List.mem_range] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                ⟨i, hi, rfl⟩ <;> omega
            simpa [Function.update, hne] using hkeep r (by simp [kFirstAll, hr])), ?_⟩
        have hti := tileRegs_frame hsr.2.2.2 (pc' := 3463)
            (by dsimp only [D.mk']; decide) fun r hr =>
          hkeep r (by simp [kFirstAll, hr])
        rcases hti with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, _, h11, h12, h13⟩
        simp only [TileRegs, rS4b_eq] at *
        refine ⟨by simpa [Function.update] using h0, by simpa [Function.update] using h1,
          by simpa [Function.update] using h2, by simpa [Function.update] using h3,
          by simpa [Function.update] using h4, by simpa [Function.update] using h5,
          by simpa [Function.update] using h6, by simpa [Function.update] using h7,
          fun _ => ⟨by simpa [Function.update] using (h8 (by decide)).1,
            by simpa [Function.update] using (h8 (by decide)).2⟩,
          fun _ => by simpa [Function.update] using h9 (by decide),
          fun _ => by simp [Function.update, ori, w32, r32, i32, truncBits],
          fun hlt => absurd hlt (by decide), fun hlt => absurd hlt (by decide),
          fun hlt => absurd hlt (by decide)⟩
    · -- c = 3: ctlSkip 3482..3498
      refine ctlSkip_good Shard4.shardCode_ok (lo := 3482) (hi := 3498) (keep := kFirstAll)
        (by decide) (by decide +kernel) (hskel.1.trans (by simp [PTX.next, hat.1]; decide))
        (hskel.2.1.trans hat.2.1) (hskel.2.2.1.trans hat.2.2.1) (hskel.2.2.2.trans hat.2.2.2.1)
        fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
      have hkeep : ∀ r ∈ kFirstAll, t1.regs r = t.regs r := fun r hr =>
        (hreg1 r hr).trans (setRegs_get_not_mem (PTX.next t) ds _ r (hdisj r hr))
      refine ⟨t1, .refl, .inl ⟨⟨hpc1, hf1, hs1, ha1,
        startRegs_frame hat.2.2.2.2.1 (fun r hr => hkeep r (by simp [kFirstAll, hr])),
        by rw [rS4_eq.1]; exact (hkeep 1215 (by simp [kFirstAll])).trans
            (by simpa [rS4_eq] using hsr.1),
        by rw [rS4_eq.2.1]; exact (hkeep 441 (by simp [kFirstAll])).trans
            (by simpa [rS4_eq] using hsr.2.1),
        stageRegs_frame hsr.2.2.1 (fun r hr => hkeep r (by simp [kFirstAll, hr])),
        tileRegs_frame hsr.2.2.2 (by dsimp only [D.mk']; decide)
            (fun r hr => hkeep r (by simp [kFirstAll, hr]))⟩,
        .inl ⟨rfl, rfl, rfl⟩⟩⟩

private theorem stepAt_sld_bias {p : Params} {L : Launch} {g : Nat} (c : Fin 4) (v : V) :
    StepAtL (code p L g) (D.mk' (.sld .bias c) v) := by
  have hcode := sldInstr_code .bias c
  have hmeta := (Bool.and_eq_true _ _).mp (fin_all_of_check sld_fb_meta_ok c) |>.2
  cases hsi : sldInstr .bias c with
  | mk gd op =>
    rw [hsi] at hmeta hcode
    cases gd <;> try contradiction
    cases op <;> try contradiction
    rename_i ds ta sh red
    cases sh <;> try contradiction
    cases red <;> try contradiction
    refine stepAt_of_tau hcode rfl rfl fun {t e u} hat _ hf => ?_
    have hcont := fires_tcLd_cont (fun _ h => by cases h) hf
    have hwt : Assumptions.all.any (·.tcLdWait t.pc) = false := by
      rw [hat.1]; exact tcLdWait_first_bias .bias c (by decide)
    simp only [hwt, Bool.false_eq_true, ↓reduceIte] at hcont
    obtain ⟨_, vals, _, he, rfl⟩ := hcont
    have hdisj : ∀ r ∈ kBiasAll, r ∉ ds := fun r hr hm => by
      have := List.all_eq_true.mp hmeta r hm
      rw [List.contains_iff_mem.mpr hr] at this; cases this
    have hskel := setRegs_skel (PTX.next t) ds vals
    have hsr := hat.2.2.2.2.2
    refine stepTo (d' := D.mk' (if c.val = 3 then .wb true else .sld .bias (c + 1)) v)
      (by simp [succ, he, afterLoads]) ?_
    by_cases hc3 : c.val < 3
    · have hskip : checkCtlSkip Shard4.shardCode Shard4.basePc ((Site.sld .bias c).pc + 1)
          ((Site.sld .bias (c + 1)).pc) kBiasAll = true := by
        fin_cases c <;> dsimp only at hc3 ⊢ <;> first | decide +kernel | omega
      have hne3 : c.val ≠ 3 := by omega
      simp only [hne3, ↓reduceIte]
      refine ctlSkip_good Shard4.shardCode_ok (by fin_cases c <;> decide) hskip
        (hskel.1.trans (by simp [PTX.next, hat.1])) (hskel.2.1.trans hat.2.1)
        (hskel.2.2.1.trans hat.2.2.1) (hskel.2.2.2.trans hat.2.2.2.1)
        fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
      have hkeep : ∀ r ∈ kBiasAll, t1.regs r = t.regs r := fun r hr =>
        (hreg1 r hr).trans (setRegs_get_not_mem (PTX.next t) ds _ r (hdisj r hr))
      have hgap : ∀ d ∈ [5180, 5188, 5270, 5277, 5535, 5681, 6307, 6531, 6551, 6557],
          d < (Site.sld .bias (c + 1)).pc → d < (Site.sld .bias c).pc := by
        fin_cases c <;> decide
      refine ⟨t1, .refl, .inl ⟨⟨hpc1, hf1, hs1, ha1,
        startRegs_frame hat.2.2.2.2.1 (fun r hr => hkeep r (by simp [kBiasAll, hr])),
        by rw [rS4_eq.1]; exact (hkeep 1215 (by simp [kBiasAll])).trans
            (by simpa [rS4_eq] using hsr.1),
        by rw [rS4_eq.2.1]; exact (hkeep 441 (by simp [kBiasAll])).trans
            (by simpa [rS4_eq] using hsr.2.1),
        by rw [rS4_eq.2.2.2.2.2.2.2.2.2.2.2.2.1]
           exact (hkeep 5127 (by simp [kBiasAll])).trans (by simpa [rS4_eq] using hsr.2.2.1),
        by rw [rS4b_eq.2.2.2.2.2.2.2.2.1]
           exact (hkeep 1226 (by simp [kBiasAll])).trans (by simpa [rS4b_eq] using hsr.2.2.2.1),
        by rw [rS4b_eq.2.2.2.2.2.2.2.2.2.2.1]
           exact (hkeep 1229 (by simp [kBiasAll])).trans (by simpa [rS4b_eq] using hsr.2.2.2.2.1),
        biasRegs_frame hsr.2.2.2.2.2 hgap (fun r hr => hkeep r (by simp [kBiasAll, hr]))
          (by fin_cases c <;> simp [Site.pc, Rd.pc]) (by fin_cases c <;> simp [Site.pc, Rd.pc])⟩,
        .inl ⟨rfl, rfl, rfl⟩⟩⟩
    · have hc_eq : c = 3 := Fin.ext (by omega)
      subst hc_eq
      refine ctlSkip_good Shard4.shardCode_ok (lo := 5164) (hi := 5180) (keep := kBiasAll)
        (by decide) (by decide +kernel) (hskel.1.trans (by simp [PTX.next, hat.1]; decide))
        (hskel.2.1.trans hat.2.1) (hskel.2.2.1.trans hat.2.2.1) (hskel.2.2.2.trans hat.2.2.2.1)
        fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
      have hkeep : ∀ r ∈ kBiasAll, t1.regs r = t.regs r := fun r hr =>
        (hreg1 r hr).trans (setRegs_get_not_mem (PTX.next t) ds _ r (hdisj r hr))
      have hsbs : t1.regs 4037 = some (w32 (sbS L g)) :=
        (hkeep 4037 (by simp [kBiasAll, kBias])).trans
          (by simpa [rS4c_eq] using hsr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      cases t1; simp only at hpc1 hf1 hs1 ha1; subst hpc1 hf1 hs1 ha1
      refine run_good (checkCodeTable_drop_take 16 1 Paths4.path_entry_760_ok) ⟨_,
          by pcc_sm [Paths4.path_entry_760, execLocalA_core, hsbs, PTX.next, setReg,
              Function.update], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      · refine ⟨rfl, rfl, rfl, rfl,
          startRegs_frame hat.2.2.2.2.1 (fun r hr => by
            have := hkeep r (by simp [kBiasAll, hr]); simp [kStart] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simpa [Function.update] using this),
          by rw [rS4_eq.1]; simpa [Function.update] using
            (hkeep 1215 (by simp [kBiasAll])).trans (by simpa [rS4_eq] using hsr.1),
          by rw [rS4_eq.2.1]; simpa [Function.update] using
            (hkeep 441 (by simp [kBiasAll])).trans (by simpa [rS4_eq] using hsr.2.1),
          by rw [rS4_eq.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa [Function.update] using
            (hkeep 5127 (by simp [kBiasAll])).trans (by simpa [rS4_eq] using hsr.2.2.1),
          by rw [rS4b_eq.2.2.2.2.2.2.2.2.1]; simpa [Function.update] using
            (hkeep 1226 (by simp [kBiasAll])).trans (by simpa [rS4b_eq] using hsr.2.2.2.1),
          by rw [rS4b_eq.2.2.2.2.2.2.2.2.2.2.1]; simpa [Function.update] using
            (hkeep 1229 (by simp [kBiasAll])).trans (by simpa [rS4b_eq] using hsr.2.2.2.2.1), ?_⟩
        have hbi := biasRegs_frame hsr.2.2.2.2.2 (pc' := 5163)
            (by dsimp only [D.mk']; decide) fun r hr =>
          hkeep r (by simp [kBiasAll, hr])
        rcases hbi with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
          h16, h17, h18, h19, _, _, _, _, _, _, _, _, _, _⟩
        simp only [BiasRegs, rS4b_eq, rS4c_eq, rS5_eq] at *
        refine ⟨by simpa [Function.update] using h0, by simpa [Function.update] using h1,
          by simpa [Function.update] using h2, by simpa [Function.update] using h3,
          by simpa [Function.update] using h4, by simpa [Function.update] using h5,
          by simpa [Function.update] using h6, by simpa [Function.update] using h7,
          by simpa [Function.update] using h8, by simpa [Function.update] using h9,
          by simpa [Function.update] using h10, by simpa [Function.update] using h11,
          by simpa [Function.update] using h12, by simpa [Function.update] using h13,
          by simpa [Function.update] using h14, by simpa [Function.update] using h15,
          by simpa [Function.update] using h16, by simpa [Function.update] using h17,
          by simpa [Function.update] using h18, fun i => by
            have hi := h19 i; rw [rBiasAddr2_eq] at hi ⊢
            have hne : 3982 + 4 * i.val ≠ 3965 := by omega
            simpa [Function.update, hne] using hi,
          fun _ => by simp [Function.update, sbSi, sbS, stg, scmpi, compare, addi, add32,
            sel16, sbW, r32, i32, truncBits],
          fun hlt => absurd hlt (by decide), fun hlt => absurd hlt (by decide),
          fun hlt => absurd hlt (by decide), fun hlt => absurd hlt (by decide),
          fun hlt => absurd hlt (by decide), fun hlt => absurd hlt (by decide),
          fun hlt => absurd hlt (by decide), fun hlt => absurd hlt (by decide),
          fun hlt => absurd hlt (by decide)⟩

private theorem stepAt_sldw {p : Params} {L : Launch} {g : Nat} (c : Fin 4) (v : V) :
    StepAtL (code p L g) ⟨.sldw c, v, 1, []⟩ := by
  have hcode : kernel.code[(Site.sldw c).pc]? = some (sldInstr .plain c) := sldInstr_code .plain c
  have hmeta := fin_all_of_check sld_plain_meta_ok c
  cases hsi : sldInstr .plain c with
  | mk gd op =>
    rw [hsi] at hmeta hcode
    cases gd <;> try contradiction
    cases op <;> try contradiction
    rename_i ds ta sh red
    cases sh <;> try contradiction
    cases red <;> try contradiction
    refine stepAt_of_tau hcode rfl rfl fun {t e u} hat _ hf => ?_
    have hcont := fires_tcLd_cont (fun _ h => by cases h) hf
    have hwt : Assumptions.all.any (·.tcLdWait t.pc) = true := by
      rw [hat.1]; exact tcLdWait_plain c
    have hsub1 : t.sub = 1 := hat.2.2.1
    simp only [hwt, hsub1, one_ne_zero, ↓reduceIte] at hcont
    obtain ⟨_, rfl⟩ := hcont
    have hsr := hat.2.2.2.2.2
    refine stepTo rfl ?_
    by_cases hc3 : c.val < 3
    · have hskip : checkCtlSkip Shard5.shardCode Shard5.basePc ((Site.sldw c).pc + 1)
          ((Site.sld .plain (c + 1)).pc) kPlainAll = true := by
        fin_cases c <;> dsimp only at hc3 ⊢ <;> first | decide +kernel | omega
      have hne3 : c.val ≠ 3 := by omega
      simp only [hne3, ↓reduceIte]
      refine ctlSkip_good Shard5.shardCode_ok (by fin_cases c <;> decide) hskip
        (by simp [PTX.next, hat.1]) hat.2.1 rfl hat.2.2.2.1 fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
      have hgap : ∀ d ∈ [6889, 7436, 7456, 7462],
          d < (Site.sld .plain (c + 1)).pc → d < (Site.sldw c).pc := by
        fin_cases c <;> decide
      refine ⟨t1, .refl, .inl ⟨⟨hpc1, hf1, hs1, ha1,
        startRegs_frame hat.2.2.2.2.1 (fun r hr => hreg1 r (by simp [kPlainAll, hr])),
        by rw [rS4_eq.1]; exact (hreg1 1215 (by simp [kPlainAll])).trans (by simpa [PTX.next,
            rS4_eq] using hsr.1),
        by rw [rS4_eq.2.1]; exact (hreg1 441 (by simp [kPlainAll])).trans (by simpa [PTX.next,
            rS4_eq] using hsr.2.1),
        by rw [rS4_eq.2.2.2.2.2.2.2.2.2.2.2.2.1]
           exact (hreg1 5127 (by simp [kPlainAll])).trans (by simpa [PTX.next,
               rS4_eq] using hsr.2.2.1),
        plainRegs_frame hsr.2.2.2 hgap (fun r hr => (hreg1 r (by simp [kPlainAll, hr])).trans rfl)
          (by fin_cases c <;> simp [Site.pc, Rd.pc])⟩,
        .inl ⟨rfl, rfl, rfl⟩⟩⟩
    · have hc_eq : c = 3 := Fin.ext (by omega)
      subst hc_eq
      simp only
      refine ctlSkip_good Shard5.shardCode_ok (lo := 6731) (hi := 6886) (keep := kPlainAll)
        (by decide) (by decide +kernel) (by simp [PTX.next, hat.1]; decide) hat.2.1 rfl hat.2.2.2.1
        fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
      have hsb : t1.regs 2535 = some (b32 L.sharedBase) :=
        (hreg1 2535 (by simp [kPlainAll, kStart])).trans
          (by simpa [PTX.next, rStart_eq] using hat.2.2.2.2.1.2.2.2.2.1)
      have hst128 : t1.regs 5176 = some (w32 (sel (stg L g) (i32 128) (i32 0))) :=
        (hreg1 5176 (by simp [kPlainAll, kPlain])).trans
          (by simpa [PTX.next, rS5_eq] using hsr.2.2.2.2.1)
      have htid : t1.regs 5177 = some (w32 (tidW L g)) :=
        (hreg1 5177 (by simp [kPlainAll, kPlain])).trans
          (by simpa [PTX.next, rS5_eq] using hsr.2.2.2.2.2.1)
      cases t1; simp only at hpc1 hf1 hs1 ha1; subst hpc1 hf1 hs1 ha1
      refine run_good (checkCodeTable_drop_take 155 4 Paths5.path_entry_806_ok) ⟨_,
          by pcc_sm [Paths5.path_entry_806, execLocalA_core, hsb, hst128, htid, PTX.next, setReg,
              Function.update], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      · refine ⟨rfl, rfl, rfl, rfl,
          startRegs_frame hat.2.2.2.2.1 (fun r hr => by
            have := hreg1 r (by simp [kPlainAll, hr]); simp [kStart] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simpa [PTX.next, Function.update] using this),
          by rw [rS4_eq.1]; simpa [PTX.next, Function.update] using
            (hreg1 1215 (by simp [kPlainAll])).trans (by simpa [PTX.next, rS4_eq] using hsr.1),
          by rw [rS4_eq.2.1]; simpa [PTX.next, Function.update] using
            (hreg1 441 (by simp [kPlainAll])).trans (by simpa [PTX.next, rS4_eq] using hsr.2.1),
          by rw [rS4_eq.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa [PTX.next, Function.update] using
            (hreg1 5127 (by simp [kPlainAll])).trans (by simpa [PTX.next,
                rS4_eq] using hsr.2.2.1), ?_⟩
        have hpl := plainRegs_frame hsr.2.2.2 (pc' := 6730)
            (by dsimp only [D.mk']; decide) fun r hr =>
          hreg1 r (by simp [kPlainAll, hr])
        rcases hpl with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
          _, _, _, _⟩
        simp only [PlainRegs, rS4c_eq, rS5_eq] at *
        refine ⟨by simpa [Function.update] using h0, by simpa [Function.update] using h1,
          by simpa [Function.update] using h2, by simpa [Function.update] using h3,
          by simpa [Function.update] using h4, by simpa [Function.update] using h5,
          by simpa [Function.update] using h6, by simpa [Function.update] using h7,
          by simpa [Function.update] using h8, by simpa [Function.update] using h9,
          by simpa [Function.update] using h10, by simpa [Function.update] using h11,
          by simpa [Function.update] using h12, by simpa [Function.update] using h13,
          by simpa [Function.update] using h14,
          fun _ => by simp [Function.update, statA, sel, stg, scmpi, compare, tidW, add32,
            shl, or32, andi, sbW, w32, r32, i32, truncBits],
          fun hlt => absurd hlt (by decide), fun hlt => absurd hlt (by decide),
          fun hlt => absurd hlt (by decide)⟩

/-! ### Remaining sites (Family D tail, scan, request, polls) -/

/-! ### Family D: P-wait/arrive/elect, fence/bsync/barr, narr -/

private theorem sd_keep {keep : List Nat} {f g : Nat → Option Value} {a : Nat}
    {x : Option Value} (ha : a ∉ keep) (h : ∀ r ∈ keep, f r = g r) :
    ∀ r ∈ keep, Function.update f a x r = g r := fun r hr => by
  rw [Function.update_of_ne (by rintro rfl; exact ha hr)]; exact h r hr

/-- Frame a keep-list through a chain of register updates at literal registers. -/
local macro "sd_keep_tac" : tactic =>
  `(tactic| ((repeat (apply sd_keep (by decide))); exact fun _ _ => rfl))

/-- Evaluate a chain of register updates at a register (literal or `base + 4 * i`). -/
local macro "sd_upd" : tactic =>
  `(tactic| simp (disch := omega) only [Function.update_of_ne, Function.update_self])

private theorem sd_tile {p : Params} {L : Launch} {g pc pc' : Nat} {v : V} {t t' : TState}
    (h : TileRegs p L g v pc t)
    (heq : ∀ r ∈ [1223, 1224, 1225, 1226, 1228, 2868, 2767, 2768], t'.regs r = t.regs r)
    (h8 : 3424 < pc' →
      (3424 < pc →
        t.regs 1229 = some (w32 (r169 p L g v)) ∧ t.regs 2770 = some (w32 (i32 0))) →
      t'.regs 1229 = some (w32 (r169 p L g v)) ∧ t'.regs 2770 = some (w32 (i32 0)))
    (h9 : 3445 < pc' → (3445 < pc → t.regs 2913 = some (w32 (ori (tmS L g) 32))) →
      t'.regs 2913 = some (w32 (ori (tmS L g) 32)))
    (h10 : 3480 < pc' → (3480 < pc → t.regs 2978 = some (w32 (ori (tmS L g) 96))) →
      t'.regs 2978 = some (w32 (ori (tmS L g) 96)))
    (h11 : 3582 < pc' →
      (3582 < pc → t.regs 3075 = some (w32 (sel (stg L g) (i32 12) (i32 11)))) →
      t'.regs 3075 = some (w32 (sel (stg L g) (i32 12) (i32 11))))
    (h12 : pc' = 3590 →
      (pc = 3590 → t.regs 3077 = some (w32 (sbS L g)) ∧ t.regs 3078 = some (w32 (i32 1))) →
      t'.regs 3077 = some (w32 (sbS L g)) ∧ t'.regs 3078 = some (w32 (i32 1)))
    (h13 : 3592 < pc' → (3592 < pc → t.regs 7132 = some (w32 (paramW p.scaleLog2Bits))) →
      t'.regs 7132 = some (w32 (paramW p.scaleLog2Bits))) :
    TileRegs p L g v pc' t' := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, g8, g9, g10, g11, g12, g13⟩
  simp only [TileRegs, rS4b_eq] at *
  exact ⟨(heq _ (by simp)).trans h0, (heq _ (by simp)).trans h1,
    (heq _ (by simp)).trans h2, (heq _ (by simp)).trans h3,
    (heq _ (by simp)).trans h4, (heq _ (by simp)).trans h5,
    (heq _ (by simp)).trans h6, (heq _ (by simp)).trans h7, fun x => h8 x g8,
    fun x => h9 x g9, fun x => h10 x g10, fun x => h11 x g11, fun x => h12 x g12,
    fun x => h13 x g13⟩

private theorem sd_p1 {p : Params} {L : Launch} {g pc pc' : Nat} {t t' : TState}
    (h : P1Regs p L g pc t)
    (heq : ∀ r ∈ [7896, 3217, 3223, 3224, 3225, 3226], t'.regs r = t.regs r)
    (h6 : 4846 < pc' → (4846 < pc → t.regs 3927 = some (w32 (i32 1))) →
      t'.regs 3927 = some (w32 (i32 1)))
    (h7 : pc' = 4867 →
      (pc = 4867 → t.regs 3946 = some (w32 (sbS L g)) ∧ t.regs 3947 = some (w32 (i32 1))) →
      t'.regs 3946 = some (w32 (sbS L g)) ∧ t'.regs 3947 = some (w32 (i32 1)))
    (h8 : 4873 < pc' →
      (4873 < pc → t.regs 3948 = some (sbSi L g 192) ∧ t.regs 3949 = some (w32 (i32 0))) →
      t'.regs 3948 = some (sbSi L g 192) ∧ t'.regs 3949 = some (w32 (i32 0))) :
    P1Regs p L g pc' t' := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, g6, g7, g8⟩
  simp only [P1Regs, rS4b_eq] at *
  exact ⟨(heq _ (by simp)).trans h0, (heq _ (by simp)).trans h1,
    (heq _ (by simp)).trans h2, (heq _ (by simp)).trans h3,
    (heq _ (by simp)).trans h4, (heq _ (by simp)).trans h5, fun x => h6 x g6,
    fun x => h7 x g7, fun x => h8 x g8⟩

private theorem sd_bias {p : Params} {L : Launch} {g pc pc' : Nat} {v : V} {t t' : TState}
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

private theorem sd_plain {p : Params} {L : Launch} {g pc pc' : Nat} {v : V} {t t' : TState}
    (h : PlainRegs p L g v pc t)
    (heq : ∀ r ∈ [5126, 5176, 5177, 5180, 5181, 5182, 5183, 5184, 5185, 5187, 7133, 8692,
      7253, 7254, 7258], t'.regs r = t.regs r)
    (h15 : 6889 < pc' → (6889 < pc → t.regs 5518 = some (w32 (statA L g))) →
      t'.regs 5518 = some (w32 (statA L g)))
    (h16 : 7436 < pc' → (7436 < pc → t.regs 5781 = some (w32 (i32 1))) →
      t'.regs 5781 = some (w32 (i32 1)))
    (h17 : pc' = 7457 →
      (pc = 7457 → t.regs 5800 = some (w32 (sbS L g)) ∧ t.regs 5801 = some (w32 (i32 1))) →
      t'.regs 5800 = some (w32 (sbS L g)) ∧ t'.regs 5801 = some (w32 (i32 1)))
    (h18 : 7462 < pc' → (7462 < pc → t.regs 5802 = some (sbSi L g 192)) →
      t'.regs 5802 = some (sbSi L g 192)) :
    PlainRegs p L g v pc' t' := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, g15, g16,
    g17, g18⟩
  simp only [PlainRegs, rS4c_eq, rS5_eq] at *
  exact ⟨(heq _ (by simp)).trans h0, (heq _ (by simp)).trans h1,
    (heq _ (by simp)).trans h2, (heq _ (by simp)).trans h3,
    (heq _ (by simp)).trans h4, (heq _ (by simp)).trans h5,
    (heq _ (by simp)).trans h6, (heq _ (by simp)).trans h7,
    (heq _ (by simp)).trans h8, (heq _ (by simp)).trans h9,
    (heq _ (by simp)).trans h10, (heq _ (by simp)).trans h11,
    (heq _ (by simp)).trans h12, (heq _ (by simp)).trans h13,
    (heq _ (by simp)).trans h14, fun x => h15 x g15, fun x => h16 x g16, fun x => h17 x g17,
    fun x => h18 x g18⟩

/-- Discharge a guarded register fact preserved from the source site. -/
local macro "sd_old" : tactic =>
  `(tactic| first
    | exact fun h _ => absurd h (by dsimp only [D.mk']; decide)
    | exact fun _ ho => by sd_upd; exact ho (by dsimp only [D.mk']; decide))

/-- Discharge a guarded register fact whose guard is false at the target site. -/
local macro "sd_no" : tactic =>
  `(tactic| exact fun h _ => absurd h (by dsimp only [D.mk']; decide))

/-- Transport an unguarded anchor-register fact through a chain of updates. -/
local macro "sd_r " h:ident : tactic =>
  `(tactic| (simp only [rS4_eq, rS4b_eq] at $h:ident ⊢; sd_upd; exact $h:ident))

private theorem sd_mono {keep keep' : List Nat} {t t' : TState}
    (h : ∀ r ∈ keep, t'.regs r = t.regs r)
    (hs : ∀ r ∈ keep', r ∈ keep := by decide +kernel) :
    ∀ r ∈ keep', t'.regs r = t.regs r := fun r hr => h r (hs r hr)

private theorem sd_mbar_keep {keep : List Nat} {t : TState} {d : Nat} (hd : d ∉ keep) :
    ∀ r ∈ keep, (PTX.next (mbarStateDest t (some d))).regs r = t.regs r := fun _ hr =>
  Function.update_of_ne (by rintro rfl; exact hd hr) _ _

/-- Frame a keep-list through a chain of updates on top of an existing frame `h`. -/
local macro "sd_keep_from " h:term : tactic =>
  `(tactic| ((repeat (apply sd_keep (by decide))); exact $h))


/-- The `sbS` arrival address after a chain of updates. -/
local macro "sd_sb" : tactic => `(tactic| (sd_upd; simp [sbS, stg, add32, sel16, scmpi, compare,
  sbW, w32, r32, i32, truncBits]))

/-- The `sbS + 192` poll address after a chain of updates. -/
local macro "sd_sbi" : tactic => `(tactic| (sd_upd; simp [sbSi, sbS, stg, addi, add32, sel16,
  scmpi, compare, sbW, r32, i32, truncBits]))

private theorem sd_pwst_first0 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.pwst .first 0) v) := by
  refine stepAt_of_tau Shard4.code_tc_22 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨_, rfl⟩ := fires_tcWaitSt_cont hf
  refine stepTo (d' := D.mk' (.parr .first) v) rfl ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, hstg, hti, hp1⟩ := hat
  cases t; dsimp only at hpc hf0 hs ha; subst hpc hf0 hs ha
  refine run_good Paths4.path_entry_745_ok
    ⟨_, by pcc_sm [Paths4.path_entry_745], ?_, inv_mk _ rfl⟩
  refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by sd_keep_tac), by sd_r h1215,
    by sd_r h441, stageRegs_frame hstg (by sd_keep_tac),
    tileRegs_frame hti (by dsimp only [D.mk']; decide) (by sd_keep_tac),
    sd_p1 hp1 (by sd_keep_tac) (fun _ _ => by sd_upd) (by sd_no) (by sd_no)⟩

private theorem sd_pwst_first1 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.pwst .first 1) v) := by
  refine stepAt_of_tau Shard4.code_tc_24 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨_, rfl⟩ := fires_tcWaitSt_cont hf
  refine stepTo (d' := D.mk' (.pws .first) v) rfl ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, hstg, hti, hp1⟩ := hat
  exact ⟨PTX.next t, .refl, .inl ⟨⟨by simp [PTX.next, hpc]; decide, hf0, hs, ha, hst, h1215,
    h441, hstg, tileRegs_frame hti (by dsimp only [D.mk']; decide) (fun _ _ => rfl),
    p1Regs_frame hp1 (by dsimp only [D.mk']; decide) fun _ _ => rfl⟩,
    .inl ⟨rfl, rfl, rfl⟩⟩⟩

private theorem sd_pwst_bias0 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.pwst .bias 0) v) := by
  refine stepAt_of_tau Shard5.code_tc_32 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨_, rfl⟩ := fires_tcWaitSt_cont hf
  refine stepTo (d' := D.mk' (.parr .bias) v) rfl ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, h5127, h1226, h1229, hb⟩ := hat
  have h637 : t.regs 637 = some (.pred (stg L g)) := by
    simpa only [rS5_eq] using (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (by dsimp only [D.mk']; decide)).1
  have hsb : t.regs 2535 = some (b32 L.sharedBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.1
  cases t; dsimp only at hpc hf0 hs ha h637 hsb; subst hpc hf0 hs ha
  refine run_good Paths5.path_entry_790_ok
    ⟨_, by pcc_sm [Paths5.path_entry_790, h637, hsb], ?_, inv_mk _ rfl⟩
  refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by sd_keep_tac), by sd_r h1215,
    by sd_r h441, by sd_r h5127, by sd_r h1226, by sd_r h1229,
    sd_bias hb (by sd_keep_tac) (fun _ => by sd_upd) (by sd_old) (by sd_old) (by sd_old)
      (by sd_old) (by sd_old) (by sd_old) (by sd_old)
      (fun _ _ => ⟨by sd_upd; simp [sbS, stg, add32, sel16, scmpi, compare, sbW, w32, r32, i32,
        truncBits], by sd_upd⟩) (by sd_no) (by sd_no)⟩

private theorem sd_pwst_bias1 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.pwst .bias 1) v) := by
  refine stepAt_of_tau Shard5.code_tc_34 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨_, rfl⟩ := fires_tcWaitSt_cont hf
  refine stepTo (d' := D.mk' (.pws .bias) v) rfl ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, h5127, h1226, h1229, hb⟩ := hat
  exact ⟨PTX.next t, .refl, .inl ⟨⟨by simp [PTX.next, hpc]; decide, hf0, hs, ha, hst, h1215,
    h441, h5127, h1226, h1229,
    biasRegs_frame hb (by dsimp only [D.mk']; decide) fun _ _ => rfl⟩,
    .inl ⟨rfl, rfl, rfl⟩⟩⟩

private theorem sd_pwst_plain0 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.pwst .plain 0) v) := by
  refine stepAt_of_tau Shard5.code_tc_42 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨_, rfl⟩ := fires_tcWaitSt_cont hf
  refine stepTo (d' := D.mk' (.parr .plain) v) rfl ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, h5127, hpl⟩ := hat
  cases t; dsimp only at hpc hf0 hs ha; subst hpc hf0 hs ha
  refine run_good Paths5.path_entry_810_ok
    ⟨_, by pcc_sm [Paths5.path_entry_810], ?_, inv_mk _ rfl⟩
  refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by sd_keep_tac), by sd_r h1215,
    by sd_r h441, by sd_r h5127,
    sd_plain hpl (by sd_keep_tac) (by sd_old) (fun _ _ => by sd_upd) (by sd_no) (by sd_no)⟩

private theorem sd_pwst_plain1 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.pwst .plain 1) v) := by
  refine stepAt_of_tau Shard5.code_tc_44 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨_, rfl⟩ := fires_tcWaitSt_cont hf
  refine stepTo (d' := D.mk' (.pws .plain) v) rfl ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, h5127, hpl⟩ := hat
  exact ⟨PTX.next t, .refl, .inl ⟨⟨by simp [PTX.next, hpc]; decide, hf0, hs, ha, hst, h1215,
    h441, h5127, plainRegs_frame hpl (by dsimp only [D.mk']; decide) fun _ _ => rfl⟩,
    .inl ⟨rfl, rfl, rfl⟩⟩⟩

private theorem stepAt_pwst {p : Params} {L : Launch} {g : Nat} (r : Rd) (k : Fin 2) (v : V) :
    StepAtL (code p L g) (D.mk' (.pwst r k) v) := by
  cases r <;> fin_cases k
  · exact sd_pwst_first0 v
  · exact sd_pwst_first1 v
  · exact sd_pwst_bias0 v
  · exact sd_pwst_bias1 v
  · exact sd_pwst_plain0 v
  · exact sd_pwst_plain1 v


private theorem sd_parr_first {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.parr .first) v) := by
  refine stepAt_of_tau Shard4.code_mbarArrive_11 rfl rfl fun {t e u} hat _ hf => ?_
  obtain rfl := fires_mbarArrive_cont hf
  refine stepTo (d' := D.mk' (.pst .first 3) v) rfl ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, hstg, hti, hp1⟩ := hat
  refine ctlSkip_good Shard4.shardCode_ok (lo := 4848) (hi := 4856) (keep := kFirstAll)
    (by decide) (by decide +kernel) (by simp [PTX.next, mbarStateDest, hpc]; decide)
    hf0 hs ha fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
  have hkeep : ∀ r ∈ kFirstAll, t1.regs r = t.regs r := fun r hr =>
    (hreg1 r hr).trans (sd_mbar_keep (by decide +kernel) r hr)
  exact ⟨t1, .refl, .inl ⟨⟨hpc1, hf1, hs1, ha1, startRegs_frame hst (sd_mono hkeep),
    (hkeep _ (by rw [rS4_eq.1]; decide)).trans h1215,
    (hkeep _ (by rw [rS4_eq.2.1]; decide)).trans h441,
    stageRegs_frame hstg (sd_mono hkeep),
    tileRegs_frame hti (by dsimp only [D.mk']; decide) (sd_mono hkeep),
    p1Regs_frame hp1 (by dsimp only [D.mk']; decide) (sd_mono hkeep)⟩,
    .inl ⟨rfl, rfl, rfl⟩⟩⟩

private theorem sd_parr_bias {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.parr .bias) v) := by
  refine stepAt_of_tau Shard5.code_mbarArrive_14 rfl rfl fun {t e u} hat _ hf => ?_
  obtain rfl := fires_mbarArrive_cont hf
  refine stepTo (d' := D.mk' (.pst .bias 3) v) rfl ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, h5127, h1226, h1229, hb⟩ := hat
  refine ctlSkip_good Shard5.shardCode_ok (lo := 6533) (hi := 6541) (keep := kBiasAll)
    (by decide) (by decide +kernel) (by simp [PTX.next, mbarStateDest, hpc]; decide)
    hf0 hs ha fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
  have hkeep : ∀ r ∈ kBiasAll, t1.regs r = t.regs r := fun r hr =>
    (hreg1 r hr).trans (sd_mbar_keep (by decide +kernel) r hr)
  exact ⟨t1, .refl, .inl ⟨⟨hpc1, hf1, hs1, ha1, startRegs_frame hst (sd_mono hkeep),
    (hkeep _ (by rw [rS4_eq.1]; decide)).trans h1215,
    (hkeep _ (by rw [rS4_eq.2.1]; decide)).trans h441,
    (hkeep _ (by simp only [rS4_eq]; decide)).trans h5127,
    (hkeep _ (by simp only [rS4b_eq]; decide)).trans h1226,
    (hkeep _ (by simp only [rS4b_eq]; decide)).trans h1229,
    biasRegs_frame hb (by dsimp only [D.mk']; decide) (sd_mono hkeep)⟩,
    .inl ⟨rfl, rfl, rfl⟩⟩⟩

private theorem sd_parr_plain {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.parr .plain) v) := by
  refine stepAt_of_tau Shard5.code_mbarArrive_16 rfl rfl fun {t e u} hat _ hf => ?_
  obtain rfl := fires_mbarArrive_cont hf
  refine stepTo (d' := D.mk' (.pst .plain 3) v) rfl ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, h5127, hpl⟩ := hat
  refine ctlSkip_good Shard5.shardCode_ok (lo := 7438) (hi := 7446) (keep := kPlainAll)
    (by decide) (by decide +kernel) (by simp [PTX.next, mbarStateDest, hpc]; decide)
    hf0 hs ha fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
  have hkeep : ∀ r ∈ kPlainAll, t1.regs r = t.regs r := fun r hr =>
    (hreg1 r hr).trans (sd_mbar_keep (by decide +kernel) r hr)
  exact ⟨t1, .refl, .inl ⟨⟨hpc1, hf1, hs1, ha1, startRegs_frame hst (sd_mono hkeep),
    (hkeep _ (by rw [rS4_eq.1]; decide)).trans h1215,
    (hkeep _ (by rw [rS4_eq.2.1]; decide)).trans h441,
    (hkeep _ (by simp only [rS4_eq]; decide)).trans h5127,
    plainRegs_frame hpl (by dsimp only [D.mk']; decide) (sd_mono hkeep)⟩,
    .inl ⟨rfl, rfl, rfl⟩⟩⟩

private theorem stepAt_parr {p : Params} {L : Launch} {g : Nat} (r : Rd) (v : V) :
    StepAtL (code p L g) (D.mk' (.parr r) v) := by
  cases r
  · exact sd_parr_first v
  · exact sd_parr_bias v
  · exact sd_parr_plain v


private theorem sd_parr2_first {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.parr2 .first) v) := by
  refine stepAt_of_tau Shard4.code_mbarArrive_12 rfl rfl fun {t e u} hat _ hf => ?_
  obtain rfl := fires_mbarArrive_cont hf
  refine stepTo (d' := D.mk' (.pwend .first) v) rfl ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, hstg, hti, hp1⟩ := hat
  have hcta : t.regs 1062 = some (b32 (g % L.block / 32)) := by
    simpa only [rStart_eq] using hst.1
  have hsb : t.regs 2535 = some (b32 L.sharedBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.1
  cases t; dsimp only at hpc hf0 hs ha hcta hsb; subst hpc hf0 hs ha
  refine run_good Paths4.path_entry_749_ok
    ⟨_, by pcc_sm [Paths4.path_entry_749, hcta, hsb], ?_, inv_mk _ rfl⟩
  refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by sd_keep_tac), by sd_r h1215,
    by sd_r h441, stageRegs_frame hstg (by sd_keep_tac),
    tileRegs_frame hti (by dsimp only [D.mk']; decide) (by sd_keep_tac),
    sd_p1 hp1 (by sd_keep_tac) (by sd_old) (by sd_no) (fun _ _ => ⟨(by sd_sbi), by sd_upd⟩)⟩

private theorem sd_parr2_bias {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.parr2 .bias) v) := by
  refine stepAt_of_tau Shard5.code_mbarArrive_15 rfl rfl fun {t e u} hat _ hf => ?_
  obtain rfl := fires_mbarArrive_cont hf
  refine stepTo (d' := D.mk' (.pwend .bias) v) rfl ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, h5127, h1226, h1229, hb⟩ := hat
  have hcta : t.regs 1062 = some (b32 (g % L.block / 32)) := by
    simpa only [rStart_eq] using hst.1
  have hsb : t.regs 2535 = some (b32 L.sharedBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.1
  cases t; dsimp only at hpc hf0 hs ha hcta hsb; subst hpc hf0 hs ha
  refine run_good Paths5.path_entry_794_ok
    ⟨_, by pcc_sm [Paths5.path_entry_794, hcta, hsb], ?_, inv_mk _ rfl⟩
  refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by sd_keep_tac), by sd_r h1215,
    by sd_r h441, by sd_r h5127, by sd_r h1226, by sd_r h1229,
    sd_bias hb (by sd_keep_tac) (fun _ => by sd_upd) (by sd_old) (by sd_old) (by sd_old)
      (by sd_old) (by sd_old) (by sd_old) (by sd_old) (by sd_old) (by sd_no)
      (fun _ _ => (by sd_sbi))⟩

private theorem sd_parr2_plain {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.parr2 .plain) v) := by
  refine stepAt_of_tau Shard5.code_mbarArrive_17 rfl rfl fun {t e u} hat _ hf => ?_
  obtain rfl := fires_mbarArrive_cont hf
  refine stepTo (d' := D.mk' (.pwend .plain) v) rfl ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, h5127, hpl⟩ := hat
  have hcta : t.regs 1062 = some (b32 (g % L.block / 32)) := by
    simpa only [rStart_eq] using hst.1
  have hsb : t.regs 2535 = some (b32 L.sharedBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.1
  cases t; dsimp only at hpc hf0 hs ha hcta hsb; subst hpc hf0 hs ha
  refine run_good Paths5.path_entry_814_ok
    ⟨_, by pcc_sm [Paths5.path_entry_814, hcta, hsb], ?_, inv_mk _ rfl⟩
  refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by sd_keep_tac), by sd_r h1215,
    by sd_r h441, by sd_r h5127,
    sd_plain hpl (by sd_keep_tac) (by sd_old) (by sd_old) (by sd_no) (fun _ _ => (by sd_sbi))⟩

private theorem stepAt_parr2 {p : Params} {L : Launch} {g : Nat} (r : Rd) (v : V) :
    StepAtL (code p L g) (D.mk' (.parr2 r) v) := by
  cases r
  · exact sd_parr2_first v
  · exact sd_parr2_bias v
  · exact sd_parr2_plain v


private theorem sd_pel_first {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.pel .first) v) := by
  refine stepAt_of_tau Shard4.code_elect_58 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨_, _, ld, he, rfl⟩ := fires_elect_cont hf
  refine stepTo (d' := D.mk' (if laneOf L g = ld then .parr2 .first else .pwend .first) v)
    (by simp [succ, he]) ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, hstg, hti, hp1⟩ := hat
  have hcta : t.regs 1062 = some (b32 (g % L.block / 32)) := by
    simpa only [rStart_eq] using hst.1
  have hsb : t.regs 2535 = some (b32 L.sharedBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.1
  cases t; dsimp only at hpc hf0 hs ha hcta hsb; subst hpc hf0 hs ha
  by_cases hld : laneOf L g = ld
  · subst hld
    simp only [↓reduceIte]
    refine run_good (PTX.V5.Cert.checkCodeTable_append
        Paths4.path_entry_747_ok Paths4.path_entry_748_ok)
      ⟨_, by pcc_sm [Paths4.path_entry_747,
        Paths4.path_entry_748, hcta, hsb, beq_self_eq_true], ?_,
        inv_mk _ rfl⟩
    refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by sd_keep_tac), by sd_r h1215,
      by sd_r h441, stageRegs_frame hstg (by sd_keep_tac),
      tileRegs_frame hti (by dsimp only [D.mk']; decide) (by sd_keep_tac),
      sd_p1 hp1 (by sd_keep_tac) (by sd_old) (fun _ _ => ⟨(by sd_sb), by sd_upd⟩) (by sd_no)⟩
  · simp only [hld, ↓reduceIte]
    have hbeq : (laneOf L g == ld) = false := beq_false_of_ne hld
    refine run_good (PTX.V5.Cert.checkCodeTable_append
        Paths4.path_entry_747_ok Paths4.path_entry_749_ok)
      ⟨_, by pcc_sm [Paths4.path_entry_747,
        Paths4.path_entry_749, hcta, hsb, hbeq], ?_, inv_mk _ rfl⟩
    refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by sd_keep_tac), by sd_r h1215,
      by sd_r h441, stageRegs_frame hstg (by sd_keep_tac),
      tileRegs_frame hti (by dsimp only [D.mk']; decide) (by sd_keep_tac),
      sd_p1 hp1 (by sd_keep_tac) (by sd_old) (by sd_no)
        (fun _ _ => ⟨(by sd_sbi), by sd_upd⟩)⟩

private theorem sd_pel_bias {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.pel .bias) v) := by
  refine stepAt_of_tau Shard5.code_elect_59 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨_, _, ld, he, rfl⟩ := fires_elect_cont hf
  refine stepTo (d' := D.mk' (if laneOf L g = ld then .parr2 .bias else .pwend .bias) v)
    (by simp [succ, he]) ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, h5127, h1226, h1229, hb⟩ := hat
  have hcta : t.regs 1062 = some (b32 (g % L.block / 32)) := by
    simpa only [rStart_eq] using hst.1
  have hsb : t.regs 2535 = some (b32 L.sharedBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.1
  cases t; dsimp only at hpc hf0 hs ha hcta hsb; subst hpc hf0 hs ha
  by_cases hld : laneOf L g = ld
  · subst hld
    simp only [↓reduceIte]
    refine run_good (PTX.V5.Cert.checkCodeTable_append
        Paths5.path_entry_792_ok Paths5.path_entry_793_ok)
      ⟨_, by pcc_sm [Paths5.path_entry_792,
        Paths5.path_entry_793, hcta, hsb, beq_self_eq_true], ?_,
        inv_mk _ rfl⟩
    refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by sd_keep_tac), by sd_r h1215,
      by sd_r h441, by sd_r h5127, by sd_r h1226, by sd_r h1229,
      sd_bias hb (by sd_keep_tac) (fun _ => by sd_upd) (by sd_old) (by sd_old) (by sd_old)
        (by sd_old) (by sd_old) (by sd_old) (by sd_old) (by sd_old)
        (fun _ _ => ⟨(by sd_sb), by sd_upd⟩) (by sd_no)⟩
  · simp only [hld, ↓reduceIte]
    have hbeq : (laneOf L g == ld) = false := beq_false_of_ne hld
    refine run_good (PTX.V5.Cert.checkCodeTable_append
        Paths5.path_entry_792_ok Paths5.path_entry_794_ok)
      ⟨_, by pcc_sm [Paths5.path_entry_792,
        Paths5.path_entry_794, hcta, hsb, hbeq], ?_, inv_mk _ rfl⟩
    refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by sd_keep_tac), by sd_r h1215,
      by sd_r h441, by sd_r h5127, by sd_r h1226, by sd_r h1229,
      sd_bias hb (by sd_keep_tac) (fun _ => by sd_upd) (by sd_old) (by sd_old) (by sd_old)
        (by sd_old) (by sd_old) (by sd_old) (by sd_old) (by sd_old)
        (by sd_no) (fun _ _ => (by sd_sbi))⟩

private theorem sd_pel_plain {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.pel .plain) v) := by
  refine stepAt_of_tau Shard5.code_elect_60 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨_, _, ld, he, rfl⟩ := fires_elect_cont hf
  refine stepTo (d' := D.mk' (if laneOf L g = ld then .parr2 .plain else .pwend .plain) v)
    (by simp [succ, he]) ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, h5127, hpl⟩ := hat
  have hcta : t.regs 1062 = some (b32 (g % L.block / 32)) := by
    simpa only [rStart_eq] using hst.1
  have hsb : t.regs 2535 = some (b32 L.sharedBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.1
  cases t; dsimp only at hpc hf0 hs ha hcta hsb; subst hpc hf0 hs ha
  by_cases hld : laneOf L g = ld
  · subst hld
    simp only [↓reduceIte]
    refine run_good (PTX.V5.Cert.checkCodeTable_append
        Paths5.path_entry_812_ok Paths5.path_entry_813_ok)
      ⟨_, by pcc_sm [Paths5.path_entry_812,
        Paths5.path_entry_813, hcta, hsb, beq_self_eq_true], ?_,
        inv_mk _ rfl⟩
    refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by sd_keep_tac), by sd_r h1215,
      by sd_r h441, by sd_r h5127,
      sd_plain hpl (by sd_keep_tac) (by sd_old) (by sd_old) (fun _ _ => ⟨(by sd_sb), by sd_upd⟩)
        (by sd_no)⟩
  · simp only [hld, ↓reduceIte]
    have hbeq : (laneOf L g == ld) = false := beq_false_of_ne hld
    refine run_good (PTX.V5.Cert.checkCodeTable_append
        Paths5.path_entry_812_ok Paths5.path_entry_814_ok)
      ⟨_, by pcc_sm [Paths5.path_entry_812,
        Paths5.path_entry_814, hcta, hsb, hbeq], ?_, inv_mk _ rfl⟩
    refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by sd_keep_tac), by sd_r h1215,
      by sd_r h441, by sd_r h5127,
      sd_plain hpl (by sd_keep_tac) (by sd_old) (by sd_old)
        (by sd_no) (fun _ _ => (by sd_sbi))⟩

private theorem stepAt_pel {p : Params} {L : Launch} {g : Nat} (r : Rd) (v : V) :
    StepAtL (code p L g) (D.mk' (.pel r) v) := by
  cases r
  · exact sd_pel_first v
  · exact sd_pel_bias v
  · exact sd_pel_plain v


/-! ## SC1: first-pass scheduler scan sites -/

private theorem sc1_fresh {m : List (Nat × Value)} {base : Nat → Option Value} {ks : List Nat}
    (h : ks.all (fun r => freshFrom (m.map Prod.fst) r) = true) :
    ∀ r ∈ ks, toRegsOver m base r = base r :=
  fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp h r hr)

private theorem sc1_fresh2 {m1 m2 : List (Nat × Value)} {base : Nat → Option Value}
    {ks : List Nat} (h1 : ks.all (fun r => freshFrom (m1.map Prod.fst) r) = true)
    (h2 : ks.all (fun r => freshFrom (m2.map Prod.fst) r) = true) :
    ∀ r ∈ ks, toRegsOver m1 (toRegsOver m2 base) r = base r :=
  fun r hr => (toRegsOver_of_fresh (List.all_eq_true.mp h1 r hr)).trans
    (toRegsOver_of_fresh (List.all_eq_true.mp h2 r hr))

private theorem sc1_upd {f g : Nat → Option Value} {a : Nat} {b : Option Value} {ks : List Nat}
    (ha : ks.contains a = false) (hg : ∀ r ∈ ks, f r = g r) :
    ∀ r ∈ ks, Function.update f a b r = g r := by
  intro r hr
  rw [Function.update_of_ne (by rintro rfl; simp [hr] at ha)]
  exact hg r hr

local macro "sc1_keep" : tactic => `(tactic| (
  try dsimp only
  first
  | exact sc1_fresh (by simp only [List.map_cons, List.map_nil]; decide)
  | exact sc1_fresh2 (by simp only [List.map_cons, List.map_nil]; decide)
      (by simp only [List.map_cons, List.map_nil]; decide)
  | repeat (first | exact fun _ _ => rfl | refine sc1_upd (by decide) ?_)))

private theorem sc1_next_setReg {pc r : Nat} {regs : Nat → Option Value} {cf : Option Bool}
    {v : Value} : PTX.next (setReg ⟨pc, regs, cf, 0, [], none⟩ r v) =
      ⟨pc + 1, toRegsOver [(r, v)] regs, cf, 0, [], none⟩ := by
  simp only [PTX.next, setReg, TState.mk.injEq, true_and, and_true]
  funext k; by_cases hk : k = r
  · subst hk; simp [toRegsOver, Function.update]
  · simp [toRegsOver, Function.update, hk]

private theorem stepAt_bar1 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' .bar1 v) := by
  refine stepAtL_of_post Shard3.code_bar_3 rfl rfl ?_
  intro t e u hat _ hf
  have hu := fires_barSyncN_cont hf
  subst hu
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hb⟩ := hat
  dsimp only [D.mk', Site.pc, Fin.val_zero] at hpc hflt hsub hacc
  subst hpc hflt hsub hacc
  simp only [SiteRegs, rBatch0_eq] at hb
  have hq : regs 7506 = some (b64 p.cuQBase) := by
    have := hst.2.2.2.2.2.2.2.2.2.2.2; simpa only [rStart_eq] using this
  by_cases hgt : scmp .gt .s (laneW L g) (BitVec.ofNat 64 p.batch) = true
  · refine .lands (path := Paths4.path_entry_674) (by simp [succ, passStart, D.ite, hgt]; rfl)
      Paths4.path_entry_674_ok ?_
    simp only [scmp, PTX.compare, laneW, r32, truncBits_idem, gt_iff_lt] at hgt
    refine ⟨_, by pcc_sm [hb, hgt, Paths4.path_entry_674], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
    refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
    · sc1_keep
    · simp only [SiteRegs, rS4_eq, rBatch0_eq]
      refine ⟨?_, ?_, ?_⟩ <;> simp [Function.update, hb, i32, truncBits]
  · have hgt' : scmp .gt .s (laneW L g) (BitVec.ofNat 64 p.batch) = false := by simpa using hgt
    refine .lands (path := Paths4.path_entry_674 ++ Paths4.path_entry_675)
      (by simp [succ, passStart, D.ite, hgt']; rfl)
      (Step.checkCodeTable_append Paths4.path_entry_674_ok Paths4.path_entry_675_ok) ?_
    simp only [scmp, PTX.compare, laneW, r32, truncBits_idem, gt_iff_lt] at hgt'
    refine ⟨_, by pcc_sm [hb, hq, hgt', Paths4.path_entry_674, Paths4.path_entry_675], ?_,
      .inl ⟨rfl, rfl, rfl⟩⟩
    refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
    · sc1_keep
    · simp only [SiteRegs, rS4_eq, rBatch0_eq]
      refine ⟨?_, ?_, ?_⟩ <;> simp [Function.update, hb, i32, truncBits]

private theorem sc1_afterLoad1 {pc r : Nat} {regs : Nat → Option Value} {cf : Option Bool}
    {ds : List Nat} {bs : List (Option Byte)} {v : Value} (hds : ds = [r])
    (h : rebuild 3 bs = .ok v) :
    afterLoad ⟨pc, regs, cf, 0, [], none⟩ ds bs =
      ⟨pc + 1, Function.update regs r (some v), cf, 0, [], none⟩ := by
  subst hds; simp [afterLoad, h, setRegs, setReg]

private theorem stepAt_word_first {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.word .first) v) := by
  refine stepAtL_of_post Shard4.code_load_48 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, bs, he, rfl⟩ := fires_mem_load_cont rfl rfl rfl rfl rfl rfl hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  dsimp only [D.mk', Site.pc, Fin.val_zero] at hpc hflt hsub hacc
  subst hpc hflt hsub hacc
  simp only [SiteRegs, rBatch0_eq, rS4_eq] at hsr
  obtain ⟨hl, hb, -⟩ := hsr
  cases hrb : rebuild 3 bs with
  | error f => exact .fault (f := f) (by simp [succ, he, hrb]) (by simp [afterLoad, hrb])
  | ok x =>
    cases x with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .here (by simp [succ, he, hrb, word32]; rfl) ?_ ?_
        rotate_left; · exact .inl ⟨rfl, rfl, rfl⟩
        simp only [MemAccess.regs, List.filterMap_cons, List.filterMap_nil, id]
        rw [sc1_afterLoad1 rfl hrb]
        refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
        · sc1_keep
        · simp only [SiteRegs, rS4_eq, rBatch0_eq]
          refine ⟨?_, ?_, ?_⟩ <;> simp [Function.update, hl, hb]
      · exact .stop (by simp [succ, he, hrb, word32, hbw])
    | _ => exact .stop (by simp [succ, he, hrb, word32])

private theorem stepAt_word_loop {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.word .loop) v) := by
  refine stepAtL_of_post Shard4.code_load_49 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, bs, he, rfl⟩ := fires_mem_load_cont rfl rfl rfl rfl rfl rfl hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  dsimp only [D.mk', Site.pc, Fin.val_zero] at hpc hflt hsub hacc
  subst hpc hflt hsub hacc
  simp only [SiteRegs, rBatch0_eq, rS4_eq] at hsr
  obtain ⟨hl, hb, hsk, hh, hc1, hrq, hac, hgr, -⟩ := hsr
  cases hrb : rebuild 3 bs with
  | error f => exact .fault (f := f) (by simp [succ, he, hrb]) (by simp [afterLoad, hrb])
  | ok x =>
    cases x with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .lands (path := Paths4.path_entry_689) (by simp [succ, he, hrb, word32]; rfl)
          Paths4.path_entry_689_ok ?_
        simp only [MemAccess.regs, List.filterMap_cons, List.filterMap_nil, id]
        rw [sc1_afterLoad1 rfl hrb]
        refine ⟨_, by pcc_sm [hl, Paths4.path_entry_689], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
        refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
        · sc1_keep
        · simp only [SiteRegs, rS4_eq, rBatch0_eq]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [Function.update, hl, hb, hsk, hh, hc1, hrq, hac, hgr, scmpi, PTX.compare, i32]
      · exact .stop (by simp [succ, he, hrb, word32, hbw])
    | _ => exact .stop (by simp [succ, he, hrb, word32])

private theorem sc1_notin {ks ws : List Nat} {r : Nat}
    (h : ks.all (fun k => !ws.contains k) = true) (hr : r ∈ ks) : r ∉ ws := by
  have := List.all_eq_true.mp h r hr
  simpa using this

private theorem sc1_seg676F {p : Params} {L : Launch} {g : Nat}
    {t : TState} {x w : BitVec 64} (hpc : t.pc = 3112) (hf : t.fault = none) (hs : t.sub = 0)
    (ha : t.acc = []) (hx : t.regs 2683 = some (.bits 32 x)) (hw : t.regs 7237 = some (w32 w))
    (hl : t.regs 1215 = some (w32 (laneW L g))) (hb : t.regs 7247 = some (b32 p.batch))
    (hsk1 : skipFirst p L g = false) :
    ∃ t', execPath Assumptions.all L g Paths4.path_entry_676 t = some t' ∧ t'.pc = 3119 ∧
      t'.fault = none ∧ t'.sub = 0 ∧ t'.acc = [] ∧
      (∀ k, k ∉ [1216, 439, 440, 16, 7240, 441] → t'.regs k = t.regs k) ∧
      t'.regs 1216 = some (w32 (sub32 x w)) ∧ t'.regs 441 = some (.pred (skipFirst p L g)) := by
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  dsimp only at hpc hf hs ha hx hw hl hb; subst hpc hf hs ha
  have hsk := hsk1
  simp only [skipFirst, scmpi, scmp, PTX.compare, laneW, r32, i32, truncBits_idem] at hsk
  refine ⟨_, by
    pcc_sm [hx, hw, hl, hb, Paths4.path_entry_676]
    , by erw [hsk]; rfl, by erw [hsk]; rfl, by erw [hsk]; rfl, by erw [hsk]; rfl,
    fun k hk => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    erw [hsk]; simp [skip, hk]
  · erw [hsk]; simp [skip, sub32]
  · erw [hsk]; simp [skip, hsk1]

private theorem sc1_seg677 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {t : TState} {x w : BitVec 64} (hpc : t.pc = 3119) (hf : t.fault = none) (hs : t.sub = 0)
    (ha : t.acc = []) (h1216 : t.regs 1216 = some (w32 (sub32 x w))) :
    ∃ t', execPath Assumptions.all L g (Paths4.path_entry_677 ++ Paths4.path_entry_678) t =
      some t' ∧ t'.pc = 3130 ∧ t'.fault = none ∧ t'.sub = 0 ∧ t'.acc = [] ∧
      (∀ k, k ∉ [2684, 2685, 2686, 2687, 2688, 442, 443, 444, 2689, 7240, 7140] →
        t'.regs k = t.regs k) ∧
      t'.regs 7240 = some (w32 (tilesOf x w)) ∧ t'.regs 7140 = some (w32 (headsW p)) := by
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  dsimp only at hpc hf hs ha h1216; subst hpc hf hs ha
  have h17 := param17_eq hp
  refine ⟨_, by pcc_sm [h1216, h17, Paths4.path_entry_677, Paths4.path_entry_678], rfl, rfl,
    rfl, rfl, fun k hk => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    simp [hk]
  · simp [tilesOf, sel, sub32, add32, shru, shrs, andi, scmpi, scmp, PTX.compare,
      i32, r32, truncBits_idem]
  · simp [headsW, paramW]

set_option maxRecDepth 32768 in
private theorem stepAt_down_first {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) : StepAtL (code p L g) (D.mk' (.down .first) v) := by
  refine stepAtL_of_post Shard4.code_shfl_306 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  dsimp only [D.mk', Site.pc, Fin.val_zero] at hpc hflt hsub hacc
  subst hpc hflt hsub hacc
  simp only [SiteRegs, rBatch0_eq, rS4_eq] at hsr
  obtain ⟨hl, hb, hw⟩ := hsr
  have h17 := param17_eq hp
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc1_next_setReg]
      by_cases hsk0 : skipFirst p L g = true
      · refine .lands (path := Paths4.path_entry_676 ++ Paths4.path_entry_678)
          (by simp [succ, he, word32]; rfl)
          (Step.checkCodeTable_append Paths4.path_entry_676_ok Paths4.path_entry_678_ok) ?_
        have hsk := hsk0
        simp only [skipFirst, scmpi, scmp, PTX.compare, laneW, r32, i32, truncBits_idem] at hsk
        refine ⟨_, by
          pcc_sm [hl, hb, hw, h17, Paths4.path_entry_676, Paths4.path_entry_678]
          split
          · pcc_sm [h17]
          · rename_i hc; erw [hsk] at hc; exact absurd rfl hc, ?_, .inl ⟨rfl, rfl, rfl⟩⟩
        refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
        · sc1_keep
        · simp only [SiteRegs, rS4_eq, rBatch0_eq]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            first
            | (rw [hsk0]; simp only [PTX.V5.Tactics.reduceToRegsOver]; erw [hsk])
            | simp [toRegsOver, hl, hb, hsk0, tlOf, headsW, paramW, sel, i32, truncBits]
      · have hsk1 : skipFirst p L g = false := by simpa using hsk0
        refine .lands (path := Paths4.path_entry_676 ++ (Paths4.path_entry_677 ++
            Paths4.path_entry_678))
          (by simp [succ, he, word32]; rfl)
          (Step.checkCodeTable_append Paths4.path_entry_676_ok (Step.checkCodeTable_append
            Paths4.path_entry_677_ok Paths4.path_entry_678_ok)) ?_
        obtain ⟨t1, hx1, hpc1, hf1, hs1, ha1, hfr1, h1216, h441⟩ :=
          sc1_seg676F (x := x) (w := v.sc.w)
            (t := ⟨3111 + 1, toRegsOver [(2683, .bits 32 x)] regs, cf, 0, [], none⟩)
            rfl rfl rfl rfl (by simp) (by simp [hw]) (by simp [hl]) (by simp [hb]) hsk1
        obtain ⟨t2, hx2, hpc2, hf2, hs2, ha2, hfr2, h7240, h7140⟩ :=
          sc1_seg677 hp hpc1 hf1 hs1 ha1 h1216
        have hfr : ∀ r, r ∉ [1216, 439, 440, 16, 7240, 441] →
            r ∉ [2684, 2685, 2686, 2687, 2688, 442, 443, 444, 2689, 7240, 7140] → r ≠ 2683 →
            t2.regs r = regs r := fun r h1 h2 h3 => by
          rw [hfr2 r h2, hfr1 r h1]; simp [h3]
        refine ⟨t2, execPath_append hx1 hx2, ?_, .inl ⟨rfl, rfl, rfl⟩⟩
        refine ⟨hpc2, hf2, hs2, ha2, startRegs_frame hst fun r hr =>
          hfr r (sc1_notin (by decide) hr) (sc1_notin (by decide) hr)
            (by rintro rfl; exact absurd hr (by decide)), ?_⟩
        simp only [SiteRegs, rS4_eq, rBatch0_eq]
        refine ⟨(hfr 1215 (by decide) (by decide) (by decide)).trans hl,
          (hfr 7247 (by decide) (by decide) (by decide)).trans hb,
          (hfr2 441 (by decide)).trans h441, h7140, ?_, fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide)⟩
        rw [h7240]; simp [tlOf, hsk1, sel]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])
private theorem sc1_seg690T {p : Params} {L : Launch} {g : Nat}
    {t : TState} {x w grp : BitVec 64} (hpc : t.pc = 3172) (hf : t.fault = none)
    (hs : t.sub = 0) (ha : t.acc = []) (hx : t.regs 2704 = some (.bits 32 x))
    (hw : t.regs 7239 = some (w32 w)) (hq : t.regs 1219 = some (w32 (reqOf L g grp)))
    (hb : t.regs 7247 = some (b32 p.batch))
    (h453 : t.regs 453 = some (.pred (scmpi .eq .b (laneW L g) 31)))
    (hsk : skipLoop p L g false grp = true) :
    ∃ t', execPath Assumptions.all L g Paths4.path_entry_690 t = some t' ∧ t'.pc = 3187 ∧
      t'.fault = none ∧ t'.sub = 0 ∧ t'.acc = [] ∧
      (∀ k, k ∉ [1220, 454, 7240, 455] → t'.regs k = t.regs k) ∧
      t'.regs 7240 = some (w32 (i32 0)) := by
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  dsimp only at hpc hf hs ha hx hw hq hb h453; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [hx, hw, hq, hb, h453, Paths4.path_entry_690], ?_⟩
  split
  · refine ⟨rfl, rfl, rfl, rfl, fun k hk => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      simp [hk]
    · simp [i32]
  · rename_i hc
    simp only [skipLoop, reqOf, batchOf, scmpi, scmp, PTX.compare, laneW, add32, addi, r32,
      i32, truncBits_idem, Bool.false_eq_true, ↓reduceIte] at hsk hc
    simp at hsk hc
    omega

private theorem sc1_seg690F {p : Params} {L : Launch} {g : Nat}
    {t : TState} {x w grp : BitVec 64} (hpc : t.pc = 3172) (hf : t.fault = none)
    (hs : t.sub = 0) (ha : t.acc = []) (hx : t.regs 2704 = some (.bits 32 x))
    (hw : t.regs 7239 = some (w32 w)) (hq : t.regs 1219 = some (w32 (reqOf L g grp)))
    (hb : t.regs 7247 = some (b32 p.batch))
    (h453 : t.regs 453 = some (.pred (scmpi .eq .b (laneW L g) 31)))
    (hsk : skipLoop p L g false grp = false) :
    ∃ t', execPath Assumptions.all L g Paths4.path_entry_690 t = some t' ∧ t'.pc = 3177 ∧
      t'.fault = none ∧ t'.sub = 0 ∧ t'.acc = [] ∧
      (∀ k, k ∉ [1220, 454, 7240, 455] → t'.regs k = t.regs k) ∧
      t'.regs 1220 = some (w32 (sub32 x w)) := by
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  dsimp only at hpc hf hs ha hx hw hq hb h453; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [hx, hw, hq, hb, h453, Paths4.path_entry_690], ?_⟩
  split
  · rename_i hc
    simp only [skipLoop, reqOf, batchOf, scmpi, scmp, PTX.compare, laneW, add32, addi, r32,
      i32, truncBits_idem, Bool.false_eq_true, ↓reduceIte] at hsk hc
    simp at hsk hc
    omega
  · refine ⟨rfl, rfl, rfl, rfl, fun k hk => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      simp [skip, hk]
    · simp [skip, sub32]

private theorem sc1_seg691 {L : Launch} {g : Nat}
    {t : TState} {x w : BitVec 64} (hpc : t.pc = 3177) (hf : t.fault = none) (hs : t.sub = 0)
    (ha : t.acc = []) (h1220 : t.regs 1220 = some (w32 (sub32 x w))) :
    ∃ t', execPath Assumptions.all L g Paths4.path_entry_691 t = some t' ∧ t'.pc = 3187 ∧
      t'.fault = none ∧ t'.sub = 0 ∧ t'.acc = [] ∧
      (∀ k, k ∉ [2705, 2706, 2707, 2708, 2709, 456, 457, 458, 2710, 7240] →
        t'.regs k = t.regs k) ∧
      t'.regs 7240 = some (w32 (tilesOf x w)) := by
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  dsimp only at hpc hf hs ha h1220; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [h1220, Paths4.path_entry_691], rfl, rfl, rfl, rfl, fun k hk => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    simp [hk]
  · simp [tilesOf, sel, sub32, add32, shru, shrs, andi, scmpi, scmp, PTX.compare, i32, r32,
      truncBits_idem]

private theorem sc1_seg692 {L : Launch} {g : Nat}
    {t : TState} (hpc : t.pc = 3187) (hf : t.fault = none) (hs : t.sub = 0)
    (ha : t.acc = []) (hl : t.regs 1215 = some (w32 (laneW L g))) :
    ∃ t', execPath Assumptions.all L g Paths4.path_entry_692 t = some t' ∧ t'.pc = 3192 ∧
      t'.fault = none ∧ t'.sub = 0 ∧ t'.acc = [] ∧
      (∀ k, k ∉ [459, 460, 461, 462, 463] → t'.regs k = t.regs k) ∧
      LanePredRegs L g 3187 t' := by
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  dsimp only at hpc hf hs ha hl; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [hl, Paths4.path_entry_692], rfl, rfl, rfl, rfl, fun k hk => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    simp [hk]
  · simp only [LanePredRegs, Nat.reduceAdd, rS4_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [scmpi, PTX.compare, laneW, r32, i32, truncBits_idem]

private theorem stepAt_down_loop {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.down .loop) v) := by
  refine stepAtL_of_post Shard4.code_shfl_313 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  dsimp only [D.mk', Site.pc, Fin.val_zero] at hpc hflt hsub hacc
  subst hpc hflt hsub hacc
  simp only [SiteRegs, rBatch0_eq, rS4_eq] at hsr
  obtain ⟨hl, hb, hsk, hh, h3155, hq, hac, hgr, hw, h453⟩ := hsr
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc1_next_setReg]
      have hx0 : toRegsOver [(2704, .bits 32 x)] regs 2704 = some (.bits 32 x) := by simp
      have hfr0 : ∀ r, r ≠ 2704 → toRegsOver [(2704, .bits 32 x)] regs r = regs r :=
        fun r h => by simp [h]
      cases hsl : skipLoop p L g false v.sc.grp
      · refine .lands (path := Paths4.path_entry_690 ++ (Paths4.path_entry_691 ++
            Paths4.path_entry_692)) (by simp [succ, he, word32]; rfl)
          (Step.checkCodeTable_append Paths4.path_entry_690_ok (Step.checkCodeTable_append
            Paths4.path_entry_691_ok Paths4.path_entry_692_ok)) ?_
        obtain ⟨t1, hx1, hpc1, hf1, hs1, ha1, hfr1, h1220⟩ :=
          sc1_seg690F (x := x) (w := v.sc.w) (grp := v.sc.grp)
            (t := ⟨3171 + 1, toRegsOver [(2704, .bits 32 x)] regs, cf, 0, [], none⟩)
            rfl rfl rfl rfl hx0 ((hfr0 _ (by decide)).trans hw)
            ((hfr0 _ (by decide)).trans hq) ((hfr0 _ (by decide)).trans hb)
            ((hfr0 _ (by decide)).trans h453) hsl
        obtain ⟨t2, hx2, hpc2, hf2, hs2, ha2, hfr2, h7240⟩ := sc1_seg691 (L := L) (g := g)
          hpc1 hf1 hs1 ha1 h1220
        obtain ⟨t3, hx3, hpc3, hf3, hs3, ha3, hfr3, hlp⟩ := sc1_seg692 hpc2 hf2 hs2 ha2
          ((hfr2 _ (by decide)).trans ((hfr1 _ (by decide)).trans
            ((hfr0 _ (by decide)).trans hl)))
        have hfr : ∀ r, r ∉ [1220, 454, 7240, 455] →
            r ∉ [2705, 2706, 2707, 2708, 2709, 456, 457, 458, 2710, 7240] →
            r ∉ [459, 460, 461, 462, 463] → r ≠ 2704 → t3.regs r = regs r :=
          fun r h1 h2 h3 h0 => by rw [hfr3 r h3, hfr2 r h2, hfr1 r h1]; exact hfr0 r h0
        refine ⟨t3, execPath_append hx1 (execPath_append hx2 hx3), ?_, .inl ⟨rfl, rfl, rfl⟩⟩
        refine ⟨hpc3, hf3, hs3, ha3, startRegs_frame hst fun r hr =>
          hfr r (sc1_notin (by decide) hr) (sc1_notin (by decide) hr) (sc1_notin (by decide) hr)
            (by rintro rfl; exact absurd hr (by decide)), ?_⟩
        simp only [SiteRegs, rS4_eq, rBatch0_eq]
        refine ⟨(hfr 1215 (by decide) (by decide) (by decide) (by decide)).trans hl,
          (hfr 7247 (by decide) (by decide) (by decide) (by decide)).trans hb,
          (hfr 441 (by decide) (by decide) (by decide) (by decide)).trans hsk,
          (hfr 7140 (by decide) (by decide) (by decide) (by decide)).trans hh,
          (hfr 1217 (by decide) (by decide) (by decide) (by decide)).trans h3155,
          (hfr 1219 (by decide) (by decide) (by decide) (by decide)).trans hq,
          (hfr 7238 (by decide) (by decide) (by decide) (by decide)).trans hac,
          (hfr 7243 (by decide) (by decide) (by decide) (by decide)).trans hgr, ?_, hlp,
          fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
        rw [hfr3 _ (by decide), h7240]; simp [tlOf, hsl, sel]
      · refine .lands (path := Paths4.path_entry_690 ++ Paths4.path_entry_692)
          (by simp [succ, he, word32]; rfl)
          (Step.checkCodeTable_append Paths4.path_entry_690_ok Paths4.path_entry_692_ok) ?_
        obtain ⟨t1, hx1, hpc1, hf1, hs1, ha1, hfr1, h7240⟩ :=
          sc1_seg690T (x := x) (w := v.sc.w) (grp := v.sc.grp)
            (t := ⟨3171 + 1, toRegsOver [(2704, .bits 32 x)] regs, cf, 0, [], none⟩)
            rfl rfl rfl rfl hx0 ((hfr0 _ (by decide)).trans hw)
            ((hfr0 _ (by decide)).trans hq) ((hfr0 _ (by decide)).trans hb)
            ((hfr0 _ (by decide)).trans h453) hsl
        obtain ⟨t3, hx3, hpc3, hf3, hs3, ha3, hfr3, hlp⟩ := sc1_seg692 hpc1 hf1 hs1 ha1
          ((hfr1 _ (by decide)).trans ((hfr0 _ (by decide)).trans hl))
        have hfr : ∀ r, r ∉ [1220, 454, 7240, 455] →
            r ∉ [459, 460, 461, 462, 463] → r ≠ 2704 → t3.regs r = regs r :=
          fun r h1 h3 h0 => by rw [hfr3 r h3, hfr1 r h1]; exact hfr0 r h0
        refine ⟨t3, execPath_append hx1 hx3, ?_, .inl ⟨rfl, rfl, rfl⟩⟩
        refine ⟨hpc3, hf3, hs3, ha3, startRegs_frame hst fun r hr =>
          hfr r (sc1_notin (by decide) hr) (sc1_notin (by decide) hr)
            (by rintro rfl; exact absurd hr (by decide)), ?_⟩
        simp only [SiteRegs, rS4_eq, rBatch0_eq]
        refine ⟨(hfr 1215 (by decide) (by decide) (by decide)).trans hl,
          (hfr 7247 (by decide) (by decide) (by decide)).trans hb,
          (hfr 441 (by decide) (by decide) (by decide)).trans hsk,
          (hfr 7140 (by decide) (by decide) (by decide)).trans hh,
          (hfr 1217 (by decide) (by decide) (by decide)).trans h3155,
          (hfr 1219 (by decide) (by decide) (by decide)).trans hq,
          (hfr 7238 (by decide) (by decide) (by decide)).trans hac,
          (hfr 7243 (by decide) (by decide) (by decide)).trans hgr, ?_, hlp,
          fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
        rw [hfr3 _ (by decide), h7240]; simp [tlOf, hsl, sel]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc1_up_first_0 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .first 0) v) := by
  refine stepAtL_of_post Shard4.code_shfl_307 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 3130 := hpc
  obtain rfl : flt = none := hflt
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  simp only [SiteRegs, rBatch0_eq, rS4_eq] at hsr
  obtain ⟨hl, hb, hsk, hh, htl, h1, h2, h3, h4⟩ := hsr
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc1_next_setReg]
      refine .lands (path := Paths4.path_entry_679) (by simp [succ, he, word32]; rfl)
        Paths4.path_entry_679_ok ?_
      refine ⟨_, by pcc_sm [hl, htl, Paths4.path_entry_679], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc1_keep
      · simp only [SiteRegs, rS4_eq, rBatch0_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [toRegsOver, hl, hb, hsk, hh, htl, ps1, psk, add32, sel, scmpi, PTX.compare,
            laneW, r32, i32, truncBits_idem]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc1_up_first_1 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .first 1) v) := by
  refine stepAtL_of_post Shard4.code_shfl_308 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 3134 := hpc
  obtain rfl : flt = none := hflt
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  simp only [SiteRegs, rBatch0_eq, rS4_eq] at hsr
  obtain ⟨hl, hb, hsk, hh, htl, h1, h2, h3, h4⟩ := hsr
  have hp1 := h1 (by decide)
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc1_next_setReg]
      refine .lands (path := Paths4.path_entry_680) (by simp [succ, he, word32]; rfl)
        Paths4.path_entry_680_ok ?_
      refine ⟨_, by pcc_sm [hl, hp1, Paths4.path_entry_680], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc1_keep
      · simp only [SiteRegs, rS4_eq, rBatch0_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [toRegsOver, hl, hb, hsk, hh, htl, hp1, ps1, psk, add32, sel, scmpi, PTX.compare,
            laneW, r32, i32, truncBits_idem]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc1_up_first_2 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .first 2) v) := by
  refine stepAtL_of_post Shard4.code_shfl_309 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 3138 := hpc
  obtain rfl : flt = none := hflt
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  simp only [SiteRegs, rBatch0_eq, rS4_eq] at hsr
  obtain ⟨hl, hb, hsk, hh, htl, h1, h2, h3, h4⟩ := hsr
  have hp1 := h1 (by decide)
  have hp2 := h2 (by decide)
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc1_next_setReg]
      refine .lands (path := Paths4.path_entry_681) (by simp [succ, he, word32]; rfl)
        Paths4.path_entry_681_ok ?_
      refine ⟨_, by pcc_sm [hl, hp2, Paths4.path_entry_681], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc1_keep
      · simp only [SiteRegs, rS4_eq, rBatch0_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [toRegsOver, hl, hb, hsk, hh, htl, hp1, hp2, ps1, psk, add32, sel, scmpi,
            PTX.compare,
            laneW, r32, i32, truncBits_idem]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc1_up_first_3 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .first 3) v) := by
  refine stepAtL_of_post Shard4.code_shfl_310 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 3142 := hpc
  obtain rfl : flt = none := hflt
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  simp only [SiteRegs, rBatch0_eq, rS4_eq] at hsr
  obtain ⟨hl, hb, hsk, hh, htl, h1, h2, h3, h4⟩ := hsr
  have hp1 := h1 (by decide)
  have hp2 := h2 (by decide)
  have hp3 := h3 (by decide)
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc1_next_setReg]
      refine .lands (path := Paths4.path_entry_682) (by simp [succ, he, word32]; rfl)
        Paths4.path_entry_682_ok ?_
      refine ⟨_, by pcc_sm [hl, hp3, Paths4.path_entry_682], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc1_keep
      · simp only [SiteRegs, rS4_eq, rBatch0_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [toRegsOver, hl, hb, hsk, hh, htl, hp1, hp2, hp3, ps1, psk, add32, sel, scmpi,
            PTX.compare,
            laneW, r32, i32, truncBits_idem]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc1_up_first_4 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .first 4) v) := by
  refine stepAtL_of_post Shard4.code_shfl_311 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 3146 := hpc
  obtain rfl : flt = none := hflt
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  simp only [SiteRegs, rBatch0_eq, rS4_eq] at hsr
  obtain ⟨hl, hb, hsk, hh, htl, -, -, -, h4⟩ := hsr
  have hp4 := h4 (by decide)
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc1_next_setReg]
      refine .lands (path := Paths4.path_entry_683) (by simp [succ, he, word32]; rfl)
        Paths4.path_entry_683_ok ?_
      refine ⟨_, by pcc_sm [hl, hp4, Paths4.path_entry_683], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc1_keep
      · simp only [SiteRegs, rS4_eq, rBatch0_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [toRegsOver, hl, hb, hsk, hh, htl, prefixD, prefixOf, ps1, psk, add32, sel, scmpi,
            PTX.compare,
            laneW, r32, i32, truncBits_idem]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem stepAt_up_first {p : Params} {L : Launch} {g : Nat} (j : Fin 5) (v : V) :
    StepAtL (code p L g) (D.mk' (.up .first j) v) := by
  fin_cases j
  · exact sc1_up_first_0 v
  · exact sc1_up_first_1 v
  · exact sc1_up_first_2 v
  · exact sc1_up_first_3 v
  · exact sc1_up_first_4 v

private theorem sc1_up_loop_0 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .loop 0) v) := by
  refine stepAtL_of_post Shard4.code_shfl_314 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 3192 := hpc
  obtain rfl : flt = none := hflt
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rBatch0_eq, rS4_eq] at hsr
  obtain ⟨hl, hb, hsk, hh, h3155, hq, hac, hgr, htl, ⟨hq0, hq1, hq2, hq3, hq4⟩,
    -, -, -, -⟩ := hsr
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc1_next_setReg]
      refine .lands (path := Paths4.path_entry_693) (by simp [succ, he, word32]; rfl)
        Paths4.path_entry_693_ok ?_
      refine ⟨_, by pcc_sm [hq4, htl, Paths4.path_entry_693], ?_,
        .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc1_keep
      · simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rBatch0_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩,
          ?_, ?_, ?_, ?_⟩ <;>
          simp [toRegsOver, hl, hb, hsk, hh, h3155, hq, hac, hgr, htl, hq0, hq1, hq2, hq3, hq4,
            ps1, psk, add32, sel, scmpi, PTX.compare,
            laneW, r32, i32, truncBits_idem]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc1_up_loop_1 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .loop 1) v) := by
  refine stepAtL_of_post Shard4.code_shfl_315 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 3195 := hpc
  obtain rfl : flt = none := hflt
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rBatch0_eq, rS4_eq] at hsr
  obtain ⟨hl, hb, hsk, hh, h3155, hq, hac, hgr, htl, ⟨hq0, hq1, hq2, hq3, hq4⟩,
    h1, -, -, -⟩ := hsr
  have hp1 := h1 (by decide)
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc1_next_setReg]
      refine .lands (path := Paths4.path_entry_694) (by simp [succ, he, word32]; rfl)
        Paths4.path_entry_694_ok ?_
      refine ⟨_, by pcc_sm [hq3, hp1, Paths4.path_entry_694], ?_,
        .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc1_keep
      · simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rBatch0_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩,
          ?_, ?_, ?_, ?_⟩ <;>
          simp [toRegsOver, hl, hb, hsk, hh, h3155, hq, hac, hgr, htl, hq0, hq1, hq2, hq3, hq4,
            hp1, ps1, psk, add32, sel, scmpi, PTX.compare,
            laneW, r32, i32, truncBits_idem]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc1_up_loop_2 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .loop 2) v) := by
  refine stepAtL_of_post Shard4.code_shfl_316 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 3198 := hpc
  obtain rfl : flt = none := hflt
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rBatch0_eq, rS4_eq] at hsr
  obtain ⟨hl, hb, hsk, hh, h3155, hq, hac, hgr, htl, ⟨hq0, hq1, hq2, hq3, hq4⟩,
    h1, h2, -, -⟩ := hsr
  have hp1 := h1 (by decide)
  have hp2 := h2 (by decide)
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc1_next_setReg]
      refine .lands (path := Paths4.path_entry_695) (by simp [succ, he, word32]; rfl)
        Paths4.path_entry_695_ok ?_
      refine ⟨_, by pcc_sm [hq2, hp2, Paths4.path_entry_695], ?_,
        .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc1_keep
      · simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rBatch0_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩,
          ?_, ?_, ?_, ?_⟩ <;>
          simp [toRegsOver, hl, hb, hsk, hh, h3155, hq, hac, hgr, htl, hq0, hq1, hq2, hq3, hq4,
            hp1, hp2, ps1, psk, add32, sel, scmpi, PTX.compare,
            laneW, r32, i32, truncBits_idem]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc1_up_loop_3 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .loop 3) v) := by
  refine stepAtL_of_post Shard4.code_shfl_317 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 3201 := hpc
  obtain rfl : flt = none := hflt
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rBatch0_eq, rS4_eq] at hsr
  obtain ⟨hl, hb, hsk, hh, h3155, hq, hac, hgr, htl, ⟨hq0, hq1, hq2, hq3, hq4⟩, h1, h2, h3,
    -⟩ := hsr
  have hp1 := h1 (by decide)
  have hp2 := h2 (by decide)
  have hp3 := h3 (by decide)
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc1_next_setReg]
      refine .lands (path := Paths4.path_entry_696) (by simp [succ, he, word32]; rfl)
        Paths4.path_entry_696_ok ?_
      refine ⟨_, by pcc_sm [hq1, hp3, Paths4.path_entry_696], ?_,
        .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc1_keep
      · simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rBatch0_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩,
          ?_, ?_, ?_, ?_⟩ <;>
          simp [toRegsOver, hl, hb, hsk, hh, h3155, hq, hac, hgr, htl, hq0, hq1, hq2, hq3, hq4,
            hp1, hp2, hp3, ps1, psk, add32, sel, scmpi, PTX.compare,
            laneW, r32, i32, truncBits_idem]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc1_up_loop_4 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .loop 4) v) := by
  refine stepAtL_of_post Shard4.code_shfl_318 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 3204 := hpc
  obtain rfl : flt = none := hflt
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rBatch0_eq, rS4_eq] at hsr
  obtain ⟨hl, hb, hsk, hh, h3155, hq, hac, hgr, htl, ⟨hq0, hq1, hq2, hq3, hq4⟩,
    -, -, -, h4⟩ := hsr
  have hp4 := h4 (by decide)
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc1_next_setReg]
      refine .lands (path := Paths4.path_entry_697) (by simp [succ, he, word32]; rfl)
        Paths4.path_entry_697_ok ?_
      refine ⟨_, by pcc_sm [hq0, hp4, Paths4.path_entry_697], ?_,
        .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc1_keep
      · simp only [SiteRegs, rS4_eq, rBatch0_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [toRegsOver, hl, hb, hsk, hh, h3155, hq, hac, hgr, htl, prefixD, prefixOf, ps1,
            psk, add32, sel, scmpi, PTX.compare,
            laneW, r32, i32, truncBits_idem]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem stepAt_up_loop {p : Params} {L : Launch} {g : Nat} (j : Fin 5) (v : V) :
    StepAtL (code p L g) (D.mk' (.up .loop j) v) := by
  fin_cases j
  · exact sc1_up_loop_0 v
  · exact sc1_up_loop_1 v
  · exact sc1_up_loop_2 v
  · exact sc1_up_loop_3 v
  · exact sc1_up_loop_4 v



private theorem sc2_trunc32_idem (x : BitVec 64) :
    truncBits 32 (truncBits 32 x) = truncBits 32 x := by
  simp [truncBits]

private theorem sc2_rtg {L : Launch} {g : Nat} {path : List (Nat × Instr)} {u t1 : TState}
    (hc : checkCodeTable kernel path) (hx : execPath Assumptions.all L g path u = some t1) :
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t1 :=
  run_rtg (runPath_generic hc hx)

/-- The outcome of a local run from `u`: a reached state at `pc` with clean control fields,
registers outside `W` unchanged, and the facts `P`. -/
private def sc2_Run (L : Launch) (g : Nat) (u : TState) (pc : Nat) (W : List Nat)
    (P : TState → Prop) : Prop :=
  ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧ t'.pc = pc ∧
    t'.fault = none ∧ t'.sub = 0 ∧ t'.acc = [] ∧ (∀ r, r ∉ W → t'.regs r = u.regs r) ∧
    P t'

set_option hygiene false in
local macro "sc2_frame" : tactic => `(tactic| (
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Function.update, hr]))

local macro "sc2_val" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
  try simp only [sel, w32, sub32, add32, shrs, shru, andi, scmpi, scmp, r32, i32,
    sc2_trunc32_idem, PTX.compare, gt_iff_lt, ge_iff_le, Bool.false_eq_true, ↓reduceIte,
    Int.ofNat_lt, Nat.cast_inj, BitVec.natCast_eq_ofNat, $ts,*]))

set_option hygiene false in
local macro "sc2_br" : tactic => `(tactic| first
  | exact (sc2_contra1 hb hc).elim
  | exact (sc2_contra2 hb hc).elim
  | rfl
  | sc2_frame
  | (rw [Function.update_self]; rfl)
  | sc2_val []
  | (intro r hr
     simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
     try dsimp only [PTX.skip]
     rw [Function.update_of_ne hr.2, Function.update_of_ne hr.1]))

private theorem sc2_min_beq_max : (IntOp.min false == IntOp.max false) = false := rfl
private theorem sc2_contra1 {x : Bool} (hb : (x != false) = true) (hc : x = false) : False := by
  subst hc; cases hb
private theorem sc2_contra2 {x : Bool} (hb : ¬(x != false) = true) (hc : x = true) : False :=
  hb (by subst hc; rfl)
private theorem sc2_u_beq_s : (some IType.u == some IType.s) = false := rfl
private theorem sc2_tr16_8 : (truncBits 16 (BitVec.ofInt 64 8)).toNat = 8 := by decide

/-- Path 829, first half: `cur = x * heads` and `%ctaid.x`. -/
private theorem sc2_seg829a {L : Launch} {g : Nat} {u : TState} {x h : BitVec 64}
    (hpc : u.pc = 7658) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7264 : u.regs 7264 = some (w32 x)) (h7141 : u.regs 7141 = some (w32 h)) :
    sc2_Run L g u 7660 [7266, 1606] fun t =>
      t.regs 7266 = some (w32 (mul32 x h)) ∧ t.regs 1606 = some (w32 (ctaOf L g true)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7264 h7141; subst hpc hf hs ha
  refine ⟨_, sc2_rtg (checkCodeTable_drop_take 0 2 Paths5.path_entry_829_ok)
    (by pcc_sm [Paths5.path_entry_829, execLocalA_core, h7264, h7141]),
    rfl, rfl, rfl, rfl, by sc2_frame, ?_⟩
  refine ⟨?_, ?_⟩ <;> sc2_val [mul32]

/-- Path 829, second half: compare `cur` against the CTA index. -/
private theorem sc2_seg829b {L : Launch} {g : Nat} {u : TState} {a c : BitVec 64}
    (hpc : u.pc = 7660) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7266 : u.regs 7266 = some (w32 a)) (h1606 : u.regs 1606 = some (w32 c)) :
    sc2_Run L g u (if scmp .gt .s a c then 7720 else 7663) [662, 7265] fun t =>
      t.regs 7265 = some (w32 (i32 0)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7266 h1606; subst hpc hf hs ha
  cases hc : scmp .gt .s a c
  · simp only [scmp, r32, PTX.compare, gt_iff_lt] at hc
    refine ⟨_, sc2_rtg (checkCodeTable_drop_take 2 3 Paths5.path_entry_829_ok)
      (by pcc_sm [Paths5.path_entry_829, execLocalA_core, h7266, h1606, hc]),
      rfl, rfl, rfl, rfl, by sc2_frame, ?_⟩
    sc2_val []
  · simp only [scmp, r32, PTX.compare, gt_iff_lt] at hc
    refine ⟨_, sc2_rtg (checkCodeTable_drop_take 2 3 Paths5.path_entry_829_ok)
      (by pcc_sm [Paths5.path_entry_829, execLocalA_core, h7266, h1606, hc]),
      rfl, rfl, rfl, rfl, by sc2_frame, ?_⟩
    sc2_val []

/-- Path 830: enter the loop with `grp = 0`, `acc = cur`, and `cta + 1`. -/
private theorem sc2_seg830 {L : Launch} {g : Nat} {u : TState} {a c : BitVec 64}
    (hpc : u.pc = 7663) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7266 : u.regs 7266 = some (w32 a)) (h1606 : u.regs 1606 = some (w32 c)) :
    sc2_Run L g u 7666 [1607, 7265, 7260] fun t =>
      t.regs 1607 = some (w32 (addi c 1)) ∧ t.regs 7265 = some (w32 (i32 0)) ∧
      t.regs 7260 = some (w32 a) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7266 h1606; subst hpc hf hs ha
  refine ⟨_, sc2_rtg Paths5.path_entry_830_ok
    (by pcc_sm [Paths5.path_entry_830, execLocalA_core, h7266, h1606]),
    rfl, rfl, rfl, rfl, by sc2_frame, ?_⟩
  refine ⟨?_, ?_, ?_⟩ <;> sc2_val [addi]

/-- Path 831: loop head; `grp + 31 ≥ batch` exits through 7717. -/
private theorem sc2_seg831 {L : Launch} {g : Nat} {u : TState} {grp b c1 : BitVec 64}
    (hpc : u.pc = 7666) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7265 : u.regs 7265 = some (w32 grp)) (h7151 : u.regs 7151 = some (w32 b))
    (h1607 : u.regs 1607 = some (w32 c1)) :
    sc2_Run L g u (if scmp .ge .s (addi grp 31) b then 7717 else 7671) [1608, 663, 7265, 7266]
      fun t => t.regs 1608 = some (w32 (addi grp 31)) ∧
        t.regs 7265 = some (w32 (min32 (addi grp 31) b)) ∧ t.regs 7266 = some (w32 c1) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7265 h7151 h1607; subst hpc hf hs ha
  cases hc : scmp .ge .s (addi grp 31) b
  · simp only [scmp, addi, r32, i32, PTX.compare, ge_iff_le, sc2_trunc32_idem] at hc
    refine ⟨_, sc2_rtg Paths5.path_entry_831_ok (by pcc_sm [Paths5.path_entry_831,
      execLocalA_core, h7265, h7151, h1607, hc]), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (try simp only [Bool.false_eq_true, ↓reduceIte])
    · sc2_frame
    · refine ⟨?_, ?_, ?_⟩ <;> sc2_val [addi, min32, sc2_min_beq_max]
  · simp only [scmp, addi, r32, i32, PTX.compare, ge_iff_le, sc2_trunc32_idem] at hc
    refine ⟨_, sc2_rtg Paths5.path_entry_831_ok (by pcc_sm [Paths5.path_entry_831,
      execLocalA_core, h7265, h7151, h1607, hc]), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (try simp only [↓reduceIte])
    · sc2_frame
    · refine ⟨?_, ?_, ?_⟩ <;> sc2_val [addi, min32, sc2_min_beq_max]

/-- Path 832: `req = grp + 31 + lane`; a request past the batch skips the load (to 7678). -/
private theorem sc2_seg832 {L : Launch} {g : Nat} {u : TState} {y l b : BitVec 64}
    (hpc : u.pc = 7671) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1608 : u.regs 1608 = some (w32 y)) (h1215 : u.regs 1215 = some (w32 l))
    (h7151 : u.regs 7151 = some (w32 b)) :
    sc2_Run L g u (if scmp .gt .s (add32 y l) b then 7678 else 7675) [1609, 664, 7261]
      fun t => t.regs 1609 = some (w32 (add32 y l)) ∧ t.regs 7261 = some (w32 (i32 0)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1608 h1215 h7151; subst hpc hf hs ha
  cases hc : scmp .gt .s (add32 y l) b
  all_goals
    simp only [scmp, add32, r32, PTX.compare, gt_iff_lt, sc2_trunc32_idem] at hc
    refine ⟨_, sc2_rtg Paths5.path_entry_832_ok (by pcc_sm [Paths5.path_entry_832,
      execLocalA_core, h1608, h1215, h7151, hc]), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (try simp only [Bool.false_eq_true, ↓reduceIte])
    · sc2_frame
    · refine ⟨?_, ?_⟩ <;> sc2_val [add32]

/-- Path 833: the request's `cu_seqlens_q` address. -/
private theorem sc2_seg833 {L : Launch} {g : Nat} {u : TState} {q : Nat} {y : BitVec 64}
    (hpc : u.pc = 7675) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1609 : u.regs 1609 = some (w32 y)) (h7506 : u.regs 7506 = some (b64 q)) :
    sc2_Run L g u 7677 [8983, 8984] fun t => t.regs 8984 = some (addrS q y) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1609 h7506; subst hpc hf hs ha
  refine ⟨_, sc2_rtg Paths5.path_entry_833_ok
    (by pcc_sm [Paths5.path_entry_833, execLocalA_core, h1609, h7506]),
    rfl, rfl, rfl, rfl, by sc2_frame, ?_⟩
  sc2_val [b64]

/-- Path 834: the lane-31 predicate of the skipped-load `down` step. -/
private theorem sc2_seg834 {L : Launch} {g : Nat} {u : TState} {l : BitVec 64}
    (hpc : u.pc = 7678) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1215 : u.regs 1215 = some (w32 l)) :
    sc2_Run L g u 7679 [665] fun t => t.regs 665 = some (.pred (scmpi .eq .b l 31)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1215; subst hpc hf hs ha
  refine ⟨_, sc2_rtg Paths5.path_entry_834_ok
    (by pcc_sm [Paths5.path_entry_834, execLocalA_core, h1215]),
    rfl, rfl, rfl, rfl, by sc2_frame, ?_⟩
  sc2_val []

/-- Path 843: `cur = tot * heads + acc` of the loop scan. -/
private theorem sc2_seg843 {L : Launch} {g : Nat} {u : TState} {x h a : BitVec 64}
    (hpc : u.pc = 7716) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7264 : u.regs 7264 = some (w32 x)) (h7141 : u.regs 7141 = some (w32 h))
    (h7260 : u.regs 7260 = some (w32 a)) :
    sc2_Run L g u 7717 [7266] fun t => t.regs 7266 = some (w32 (mad32 x h a)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7264 h7141 h7260; subst hpc hf hs ha
  refine ⟨_, sc2_rtg Paths5.path_entry_843_ok
    (by pcc_sm [Paths5.path_entry_843, execLocalA_core, h7264, h7141, h7260]),
    rfl, rfl, rfl, rfl, by sc2_frame, ?_⟩
  sc2_val [mad32]

/-- Path 844: `cur ≤ cta` loops back to the head (7666), else exits to 7720. -/
private theorem sc2_seg844 {L : Launch} {g : Nat} {u : TState} {a c : BitVec 64}
    (hpc : u.pc = 7717) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7266 : u.regs 7266 = some (w32 a)) (h1606 : u.regs 1606 = some (w32 c)) :
    sc2_Run L g u (if scmp .le .s a c then 7666 else 7720) [676, 7260]
      fun t => t.regs 7260 = some (w32 a) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7266 h1606; subst hpc hf hs ha
  cases hc : scmp .le .s a c
  all_goals
    simp only [scmp, r32, PTX.compare] at hc
    refine ⟨_, sc2_rtg Paths5.path_entry_844_ok (by pcc_sm [Paths5.path_entry_844,
      execLocalA_core, h7266, h1606]), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (try simp only [Bool.false_eq_true, ↓reduceIte]) <;> split <;> rename_i hb <;>
      sc2_br

/-- Path 845: `gx ≥ batch` ends the scan (to 7733), else the vote (7722). -/
private theorem sc2_seg845 {L : Launch} {g : Nat} {u : TState} {x b : BitVec 64}
    (hpc : u.pc = 7720) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7265 : u.regs 7265 = some (w32 x)) (h7151 : u.regs 7151 = some (w32 b)) :
    sc2_Run L g u (if scmp .ge .s x b then 7733 else 7722) [677] fun _ => True := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7265 h7151; subst hpc hf hs ha
  cases hc : scmp .ge .s x b
  all_goals
    simp only [scmp, r32, PTX.compare, ge_iff_le] at hc
    refine ⟨_, sc2_rtg Paths5.path_entry_845_ok (by pcc_sm [Paths5.path_entry_845,
      execLocalA_core, h7265, h7151, hc]), ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
      (try simp only [Bool.false_eq_true, ↓reduceIte])
    sc2_frame

/-- Path 846: the vote predicate `prefix * heads + (cur - tot * heads) ≤ cta`. -/
private theorem sc2_seg846 {L : Launch} {g : Nat} {u : TState} {x h cur pf c : BitVec 64}
    (hpc : u.pc = 7722) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7264 : u.regs 7264 = some (w32 x)) (h7141 : u.regs 7141 = some (w32 h))
    (h7266 : u.regs 7266 = some (w32 cur)) (h7263 : u.regs 7263 = some (w32 pf))
    (h1606 : u.regs 1606 = some (w32 c)) :
    sc2_Run L g u 7726 [5857, 5858, 5859, 678] fun t =>
      t.regs 678 = some (.pred (scmp .le .s (mad32 pf h (sub32 cur (mul32 x h))) c)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7264 h7141 h7266 h7263 h1606; subst hpc hf hs ha
  refine ⟨_, sc2_rtg Paths5.path_entry_846_ok
    (by pcc_sm [Paths5.path_entry_846, execLocalA_core, h7264, h7141, h7266, h7263, h1606]),
    rfl, rfl, rfl, rfl, by sc2_frame, ?_⟩
  sc2_val [mad32, mul32]

/-- Path 849: the end-poll address `sb + stage * 8 + 192`. -/
private theorem sc2_seg849 {L : Launch} {g : Nat} {u : TState}
    (hpc : u.pc = 7733) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1062 : u.regs 1062 = some (b32 (g % L.block / 32)))
    (h2535 : u.regs 2535 = some (b32 L.sharedBase)) :
    sc2_Run L g u 7738 [680, 1058, 5865, 5866, 5864] fun t =>
      t.regs 5864 = some (sbSi L g 192) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1062 h2535; subst hpc hf hs ha
  refine ⟨_, sc2_rtg Paths5.path_entry_849_ok
    (by pcc_sm [Paths5.path_entry_849, execLocalA_core, h1062, h2535, b32]),
    rfl, rfl, rfl, rfl, by sc2_frame, ?_⟩
  sc2_val [sbSi, sbS, sel16, stg, warpW, sbW, addi, b32, sc2_u_beq_s, sc2_tr16_8]

/-! ### Frame and CTA helpers -/

private theorem sc2_get {t u : TState} {W : List Nat} {r : Nat} {x : Option Value}
    (hfr : ∀ r, r ∉ W → t.regs r = u.regs r) (hr : r ∉ W) (h : u.regs r = x) :
    t.regs r = x :=
  (hfr r hr).trans h

private theorem sc2_frT {t1 t0 u : TState} {W1 W0 : List Nat}
    (h1 : ∀ r, r ∉ W1 → t1.regs r = t0.regs r)
    (h0 : ∀ r, r ∉ W0 → t0.regs r = u.regs r) :
    ∀ r, r ∉ W1 ++ W0 → t1.regs r = u.regs r := by
  intro r hr
  rw [List.mem_append, not_or] at hr
  exact (h1 r hr.1).trans (h0 r hr.2)

private theorem sc2_keep {t u : TState} {W : List Nat}
    (hfr : ∀ r, r ∉ W → t.regs r = u.regs r)
    (hd : kStart.all (fun r => !W.contains r) = true) :
    ∀ r ∈ kStart, t.regs r = u.regs r := by
  intro r hr
  apply hfr
  have := List.all_eq_true.mp hd r hr
  simpa using this

private theorem sc2_set {t : TState} {d : Nat} {v : Value} :
    ∀ r, r ∉ [d] → (PTX.next (setReg t d v)).regs r = t.regs r := by
  intro r hr
  simp only [List.mem_singleton] at hr
  simp [PTX.next, setReg, Function.update_of_ne hr]

private theorem sc2_cta {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) : ctaOf L g true = ctaW L g := by
  have := hp.cluster.2.2
  simp only [ctaOf, ctaW, Launch.oneDim_ctaidOf this, Dim3.get]
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat]
  have hdiv : g / L.block < 2 ^ 32 := by
    have hgr := hp.grid
    have hbl := hp.block
    have hth : g < L.grid * L.block := hg
    have : g / L.block < L.grid := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth)
    omega
  simp only [Nat.mod_eq_of_lt (by omega : g / L.block < 2 ^ 64), Nat.mod_eq_of_lt hdiv]

private theorem sc2_cta_succ {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) :
    scmp .le .s (addi (ctaOf L g true) 1) (ctaOf L g true) = false := by
  rw [sc2_cta hp hg]
  have hb := hp.block
  have hgr := hp.grid
  have hc : g / L.block < 2 ^ 31 - 1 := by
    simp only [Launch.threads] at hg
    rw [hb] at hg ⊢
    have : g / 512 < L.grid := by omega
    omega
  simp only [scmp, addi, r32, i32, ctaW, truncBits, PTX.compare, toSigned, BitVec.toNat_ofNat,
    BitVec.toNat_add, BitVec.toNat_ofInt]
  generalize g / L.block = c at hc ⊢
  have h1 : (1 % ((2 ^ 64 : ℕ) : ℤ)).toNat = 1 := by norm_num
  rw [h1]
  have hc' : c < 2 ^ 31 := by omega
  simp only [Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show c < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show c + 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show c + 1 < 2 ^ 32 by omega),
    show (1 : Nat) % 2 ^ 32 = 1 from rfl, show (1 : Nat) % 2 ^ 64 = 1 from rfl,
    show 2 ^ (32 - 1) = 2 ^ 31 from rfl, show c < 2 ^ 31 from hc', show c + 1 < 2 ^ 31 by omega,
    ite_true]
  simp

/-! ### The end of the second-pass scan (pc 7720) -/

private theorem sc2_exit {p : Params} {L : Launch} {g : Nat} {t : TState} {d : D}
    {gx cur : BitVec 64}
    (hpc : t.pc = 7720) (hf : t.fault = none) (hs : t.sub = 0) (ha : t.acc = [])
    (hst : StartRegs p L g t)
    (h1215 : t.regs 1215 = some (w32 (laneW L g)))
    (h7141 : t.regs 7141 = some (w32 (headsW p)))
    (h7151 : t.regs 7151 = some (w32 (paramW p.batch)))
    (h7258 : t.regs 7258 = some (w32 d.v.ppar))
    (h7262 : t.regs 7262 = some (w32 d.v.sc.tl))
    (h7263 : t.regs 7263 = some (w32 (prefixD L g d.v.sc)))
    (h7264 : t.regs 7264 = some (w32 d.v.sc.tot))
    (h1606 : t.regs 1606 = some (w32 (ctaOf L g true)))
    (h7265 : t.regs 7265 = some (w32 gx)) (h7266 : t.regs 7266 = some (w32 cur)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      GoodF (code p L g) (scanExit p true d gx cur) t' := by
  obtain ⟨t1, hr1, hpc1, hf1, hs1, ha1, hfr1, -⟩ :=
    sc2_seg845 (L := L) (g := g) hpc hf hs ha h7265 h7151
  have hst1 := startRegs_frame hst (sc2_keep hfr1 (by decide))
  cases hge : scmp .ge .s gx (paramW p.batch)
  · simp only [hge, Bool.false_eq_true, ↓reduceIte] at hpc1
    obtain ⟨t2, hr2, hpc2, hf2, hs2, ha2, hfr2, h678⟩ := sc2_seg846 hpc1 hf1 hs1 ha1
      (sc2_get hfr1 (by decide) h7264) (sc2_get hfr1 (by decide) h7141)
      (sc2_get hfr1 (by decide) h7266) (sc2_get hfr1 (by decide) h7263)
      (sc2_get hfr1 (by decide) h1606)
    have hfr := sc2_frT hfr2 hfr1
    have e : scanExit p true d gx cur =
        D.mk' (.vote true) { d.v with sc := { d.v.sc with gx := gx, cur := cur } } := by
      simp only [scanExit, D.ite, batchOf, hge, Bool.false_eq_true, ↓reduceIte, scAt]
    rw [e]
    refine ⟨t2, hr1.trans hr2, .inl ⟨⟨hpc2, hf2, hs2, ha2,
      startRegs_frame hst1 (sc2_keep hfr2 (by decide)), ?_⟩, inv_mk (s := .vote true) _ rfl⟩⟩
    simp only [SiteRegs, rS4_eq, rS5_eq, rS4c_eq, rS5b_eq]
    exact ⟨sc2_get hfr (by decide) h1215, sc2_get hfr (by decide) h7141,
      sc2_get hfr (by decide) h7258, sc2_get hfr (by decide) h7262,
      sc2_get hfr (by decide) h7263, h678⟩
  · simp only [hge, ↓reduceIte] at hpc1
    have h1062 : t1.regs 1062 = some (b32 (g % L.block / 32)) := by
      simpa only [rStart_eq] using hst1.1
    have h2535 : t1.regs 2535 = some (b32 L.sharedBase) := by
      simpa only [rStart_eq] using hst1.2.2.2.2.1
    obtain ⟨t2, hr2, hpc2, hf2, hs2, ha2, hfr2, h5864⟩ :=
      sc2_seg849 hpc1 hf1 hs1 ha1 h1062 h2535
    have hfr := sc2_frT hfr2 hfr1
    have e : scanExit p true d gx cur = D.mk' (.wend true) d.v := by
      simp only [scanExit, D.ite, batchOf, hge, ↓reduceIte]
    rw [e]
    refine ⟨t2, hr1.trans hr2, .inl ⟨⟨hpc2, hf2, hs2, ha2,
      startRegs_frame hst1 (sc2_keep hfr2 (by decide)), ?_⟩, inv_mk (s := .wend true) _ rfl⟩⟩
    simp only [SiteRegs, rS4c_eq, rS5_eq]
    exact ⟨sc2_get hfr (by decide) h7258, h5864⟩

/-! ### The head of the second-pass loop scan (pc 7666) -/

private theorem sc2_head {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) {t : TState} {d : D} {grp acc : BitVec 64}
    (hpc : t.pc = 7666) (hf : t.fault = none) (hs : t.sub = 0) (ha : t.acc = [])
    (hst : StartRegs p L g t)
    (h1215 : t.regs 1215 = some (w32 (laneW L g)))
    (h7141 : t.regs 7141 = some (w32 (headsW p)))
    (h7151 : t.regs 7151 = some (w32 (paramW p.batch)))
    (h7258 : t.regs 7258 = some (w32 d.v.ppar))
    (h7262 : t.regs 7262 = some (w32 d.v.sc.tl))
    (h7263 : t.regs 7263 = some (w32 (prefixD L g d.v.sc)))
    (h7264 : t.regs 7264 = some (w32 d.v.sc.tot))
    (h1606 : t.regs 1606 = some (w32 (ctaOf L g true)))
    (h1607 : t.regs 1607 = some (w32 (addi (ctaOf L g true) 1)))
    (h7265 : t.regs 7265 = some (w32 grp)) (h7260 : t.regs 7260 = some (w32 acc)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      GoodF (code p L g) (loopHead p L g true d grp acc) t' := by
  obtain ⟨t1, hr1, hpc1, hf1, hs1, ha1, hfr1, h1608, h7265', h7266⟩ :=
    sc2_seg831 (L := L) (g := g) hpc hf hs ha h7265 h7151 h1607
  have hst1 := startRegs_frame hst (sc2_keep hfr1 (by decide))
  cases hge : scmp .ge .s (addi grp 31) (paramW p.batch)
  · simp only [hge, Bool.false_eq_true, ↓reduceIte] at hpc1
    obtain ⟨t2, hr2, hpc2, hf2, hs2, ha2, hfr2, h1609, h7261⟩ := sc2_seg832 hpc1 hf1 hs1 ha1
      h1608 (sc2_get hfr1 (by decide) h1215) (sc2_get hfr1 (by decide) h7151)
    have hfr := sc2_frT hfr2 hfr1
    have hst2 := startRegs_frame hst1 (sc2_keep hfr2 (by decide))
    have hmin : t2.regs 7265 = some (w32 (min32 (addi grp 31) (batchOf p true))) :=
      sc2_get hfr2 (by decide) h7265'
    have hlp : loopOf true = .loop2 := rfl
    cases hgt : scmp .gt .s (add32 (addi grp 31) (laneW L g)) (paramW p.batch)
    · simp only [hgt, Bool.false_eq_true, ↓reduceIte] at hpc2
      have h7506 : t2.regs 7506 = some (b64 p.cuQBase) := by
        simpa only [rStart_eq] using hst2.2.2.2.2.2.2.2.2.2.2.2
      obtain ⟨t3, hr3, hpc3, hf3, hs3, ha3, hfr3, h8984⟩ :=
        sc2_seg833 hpc2 hf2 hs2 ha2 h1609 h7506
      have hfr' := sc2_frT hfr3 hfr
      have e : loopHead p L g true d grp acc =
          D.mk' (.word .loop2) { d.v with sc := { d.v.sc with grp := grp, acc := acc } } := by
        simp only [loopHead, D.ite, batchOf, hge, hgt, reqOf, hlp, Bool.false_eq_true,
          ↓reduceIte, scAt]
      rw [e]
      refine ⟨t3, (hr1.trans hr2).trans hr3, .inl ⟨⟨hpc3, hf3, hs3, ha3,
        startRegs_frame hst2 (sc2_keep hfr3 (by decide)), ?_⟩,
        inv_mk (s := .word .loop2) _ rfl⟩⟩
      simp only [SiteRegs, rS4_eq, rS5_eq, rS4c_eq, rS5b_eq]
      exact ⟨sc2_get hfr' (by decide) h1215, sc2_get hfr' (by decide) h7141,
        sc2_get hfr' (by decide) h7151, sc2_get hfr' (by decide) h7258,
        sc2_get hfr' (by decide) h1606, sc2_get hfr' (by decide) h1607,
        sc2_get hfr3 (by decide) h1609, sc2_get hfr' (by decide) h7260,
        sc2_get hfr3 (by decide) hmin, h8984⟩
    · simp only [hgt, ↓reduceIte] at hpc2
      obtain ⟨t3, hr3, hpc3, hf3, hs3, ha3, hfr3, h665⟩ := sc2_seg834 hpc2 hf2 hs2 ha2
        (sc2_get hfr (by decide) h1215)
      have hfr' := sc2_frT hfr3 hfr
      have e : loopHead p L g true d grp acc =
          D.mk' (.down .loop2)
            { d.v with sc := { d.v.sc with grp := grp, acc := acc, w := i32 0 } } := by
        simp only [loopHead, D.ite, batchOf, hge, hgt, reqOf, hlp, Bool.false_eq_true,
          ↓reduceIte, scAt]
      rw [e]
      refine ⟨t3, (hr1.trans hr2).trans hr3, .inl ⟨⟨hpc3, hf3, hs3, ha3,
        startRegs_frame hst2 (sc2_keep hfr3 (by decide)), ?_⟩,
        inv_mk (s := .down .loop2) _ rfl⟩⟩
      simp only [SiteRegs, rS4_eq, rS5_eq, rS4c_eq, rS5b_eq]
      exact ⟨sc2_get hfr' (by decide) h1215, sc2_get hfr' (by decide) h7141,
        sc2_get hfr' (by decide) h7151, sc2_get hfr' (by decide) h7258,
        sc2_get hfr' (by decide) h1606, sc2_get hfr' (by decide) h1607,
        sc2_get hfr3 (by decide) h1609, sc2_get hfr' (by decide) h7260,
        sc2_get hfr3 (by decide) hmin, sc2_get hfr3 (by decide) h7261, h665⟩
  · simp only [hge, ↓reduceIte] at hpc1
    obtain ⟨t2, hr2, hpc2, hf2, hs2, ha2, hfr2, -⟩ := sc2_seg844 hpc1 hf1 hs1 ha1 h7266
      (sc2_get hfr1 (by decide) h1606)
    rw [sc2_cta_succ hp hg] at hpc2
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc2
    have hfr := sc2_frT hfr2 hfr1
    have e : loopHead p L g true d grp acc =
        scanExit p true d (min32 (addi grp 31) (paramW p.batch)) (addi (ctaOf L g true) 1) := by
      simp only [loopHead, D.ite, batchOf, hge, ↓reduceIte]
    rw [e]
    obtain ⟨t3, hr3, hg3⟩ := sc2_exit (d := d) hpc2 hf2 hs2 ha2
      (startRegs_frame hst1 (sc2_keep hfr2 (by decide)))
      (sc2_get hfr (by decide) h1215) (sc2_get hfr (by decide) h7141)
      (sc2_get hfr (by decide) h7151) (sc2_get hfr (by decide) h7258)
      (sc2_get hfr (by decide) h7262) (sc2_get hfr (by decide) h7263)
      (sc2_get hfr (by decide) h7264) (sc2_get hfr (by decide) h1606)
      (sc2_get hfr2 (by decide) h7265') (sc2_get hfr2 (by decide) h7266)
    exact ⟨t3, (hr1.trans hr2).trans hr3, hg3⟩

private theorem sc2_pfx {L : Launch} {g : Nat} (c : ScanD) (x : BitVec 64) :
    prefixD L g { c with tot := x } = prefixD L g c := rfl

/-! ### `total .second` (pc 7657) and `total .loop2` (pc 7715) -/

private theorem stepAt_total_second {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) (v : V) :
    StepAtL (code p L g) (D.mk' (.total .second) v) := by
  refine stepAt_of_tau Shard5.code_shfl_328 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  simp only [SiteRegs, rS4_eq, rS5_eq, rS4c_eq, rS5b_eq] at hsr
  obtain ⟨h1215, -, h7151, h7258, h7141, h7262, h7263⟩ := hsr
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      refine stepTo (d' := afterTotal p L g .second (D.mk' (.total .second) v) x)
        (by simp [succ, he, word32]) ?_
      have hfr0 := sc2_set (t := t) (d := 7264) (v := .bits 32 x)
      generalize hu : PTX.next (setReg t 7264 (.bits 32 x)) = u at hfr0
      have hpcu : u.pc = 7658 := by rw [← hu]; simp [PTX.next, setReg, hpc, Site.pc]
      have hfu : u.fault = none := by rw [← hu]; exact hflt
      have hsu : u.sub = 0 := by rw [← hu]; exact hsub
      have hau : u.acc = [] := by rw [← hu]; exact hacc
      have h7264 : u.regs 7264 = some (w32 x) := by rw [← hu]; simp [PTX.next, setReg, w32]
      have hstu := startRegs_frame hst (sc2_keep hfr0 (by decide))
      obtain ⟨t1, hr1, hpc1, hf1, hs1, ha1, hfr1, h7266, h1606⟩ :=
        sc2_seg829a (L := L) (g := g) hpcu hfu hsu hau h7264 (sc2_get hfr0 (by decide) h7141)
      obtain ⟨t2, hr2, hpc2, hf2, hs2, ha2, hfr2, h7265⟩ :=
        sc2_seg829b hpc1 hf1 hs1 ha1 h7266 h1606
      have hfr := sc2_frT hfr2 (sc2_frT hfr1 hfr0)
      have hst2 := startRegs_frame hstu (sc2_keep (sc2_frT hfr2 hfr1) (by decide))
      cases hgt : scmp .gt .s (mul32 x (headsW p)) (ctaOf L g true)
      · simp only [hgt, Bool.false_eq_true, ↓reduceIte] at hpc2
        obtain ⟨t3, hr3, hpc3, hf3, hs3, ha3, hfr3, h1607, h7265', h7260⟩ :=
          sc2_seg830 hpc2 hf2 hs2 ha2 (sc2_get hfr2 (by decide) h7266)
            (sc2_get hfr2 (by decide) h1606)
        have hfr' := sc2_frT hfr3 hfr
        have e : afterTotal p L g .second (D.mk' (.total .second) v) x =
            loopHead p L g true (scAt (D.mk' (.total .second) v) (.total .second)
              fun c => { c with tot := x }) (i32 0) (mul32 x (headsW p)) := by
          simp only [afterTotal, D.ite, hgt, Bool.false_eq_true, ↓reduceIte, D.mk']
        rw [e]
        obtain ⟨t4, hr4, hg4⟩ := sc2_head (d := scAt (D.mk' (.total .second) v)
            (.total .second) fun c => { c with tot := x }) hp hg hpc3 hf3 hs3 ha3
          (startRegs_frame hst2 (sc2_keep hfr3 (by decide)))
          (sc2_get hfr' (by decide) h1215) (sc2_get hfr' (by decide) h7141)
          (sc2_get hfr' (by decide) h7151) (sc2_get hfr' (by decide) h7258)
          (sc2_get hfr' (by decide) h7262)
          (by rw [sc2_pfx]; exact sc2_get hfr' (by decide) h7263)
          (sc2_get (sc2_frT hfr3 (sc2_frT hfr2 hfr1)) (by decide) h7264)
          (sc2_get (sc2_frT hfr3 hfr2) (by decide) h1606) h1607 h7265' h7260
        exact ⟨t4, ((hr1.trans hr2).trans hr3).trans hr4, hg4⟩
      · simp only [hgt, ↓reduceIte] at hpc2
        have e : afterTotal p L g .second (D.mk' (.total .second) v) x =
            scanExit p true (scAt (D.mk' (.total .second) v) (.total .second)
              fun c => { c with tot := x }) (i32 0) (mul32 x (headsW p)) := by
          simp only [afterTotal, D.ite, hgt, ↓reduceIte, D.mk']
        rw [e]
        obtain ⟨t3, hr3, hg3⟩ := sc2_exit (d := scAt (D.mk' (.total .second) v)
            (.total .second) fun c => { c with tot := x }) hpc2 hf2 hs2 ha2 hst2
          (sc2_get hfr (by decide) h1215) (sc2_get hfr (by decide) h7141)
          (sc2_get hfr (by decide) h7151) (sc2_get hfr (by decide) h7258)
          (sc2_get hfr (by decide) h7262)
          (by rw [sc2_pfx]; exact sc2_get hfr (by decide) h7263)
          (sc2_get (sc2_frT hfr2 hfr1) (by decide) h7264)
          (sc2_get hfr2 (by decide) h1606) h7265 (sc2_get hfr2 (by decide) h7266)
        exact ⟨t3, (hr1.trans hr2).trans hr3, hg3⟩
    · exact .inl (.inl (by simp [succ, he, word32, hbw]))
  | _ => exact .inl (.inl (by simp [succ, he, word32]))

private theorem stepAt_total_loop2 {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) (v : V) :
    StepAtL (code p L g) (D.mk' (.total .loop2) v) := by
  refine stepAt_of_tau Shard5.code_shfl_335 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  simp only [SiteRegs, rS4_eq, rS5_eq, rS4c_eq, rS5b_eq] at hsr
  obtain ⟨h1215, h7141, h7151, h7258, h1606, h1607, -, h7260, h7265, h7262, h7263⟩ := hsr
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      refine stepTo (d' := afterTotal p L g .loop2 (D.mk' (.total .loop2) v) x)
        (by simp [succ, he, word32]) ?_
      have hfr0 := sc2_set (t := t) (d := 7264) (v := .bits 32 x)
      generalize hu : PTX.next (setReg t 7264 (.bits 32 x)) = u at hfr0
      have hpcu : u.pc = 7716 := by rw [← hu]; simp [PTX.next, setReg, hpc, Site.pc]
      have hfu : u.fault = none := by rw [← hu]; exact hflt
      have hsu : u.sub = 0 := by rw [← hu]; exact hsub
      have hau : u.acc = [] := by rw [← hu]; exact hacc
      have h7264 : u.regs 7264 = some (w32 x) := by rw [← hu]; simp [PTX.next, setReg, w32]
      have hstu := startRegs_frame hst (sc2_keep hfr0 (by decide))
      obtain ⟨t1, hr1, hpc1, hf1, hs1, ha1, hfr1, h7266⟩ :=
        sc2_seg843 (L := L) (g := g) hpcu hfu hsu hau h7264 (sc2_get hfr0 (by decide) h7141)
          (sc2_get hfr0 (by decide) h7260)
      obtain ⟨t2, hr2, hpc2, hf2, hs2, ha2, hfr2, h7260'⟩ :=
        sc2_seg844 hpc1 hf1 hs1 ha1 h7266 (sc2_get (sc2_frT hfr1 hfr0) (by decide) h1606)
      have hfr := sc2_frT hfr2 (sc2_frT hfr1 hfr0)
      have hst2 := startRegs_frame hstu (sc2_keep (sc2_frT hfr2 hfr1) (by decide))
      cases hle : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaOf L g true)
      · simp only [hle, Bool.false_eq_true, ↓reduceIte] at hpc2
        have e : afterTotal p L g .loop2 (D.mk' (.total .loop2) v) x =
            scanExit p true (scAt (D.mk' (.total .loop2) v) (.total .loop2)
              fun c => { c with tot := x }) (min32 (addi v.sc.grp 31) (batchOf p true))
              (mad32 x (headsW p) v.sc.acc) := by
          simp only [afterTotal, D.ite, hle, Bool.false_eq_true, ↓reduceIte, D.mk']
        rw [e]
        obtain ⟨t3, hr3, hg3⟩ := sc2_exit (d := scAt (D.mk' (.total .loop2) v)
            (.total .loop2) fun c => { c with tot := x }) hpc2 hf2 hs2 ha2 hst2
          (sc2_get hfr (by decide) h1215) (sc2_get hfr (by decide) h7141)
          (sc2_get hfr (by decide) h7151) (sc2_get hfr (by decide) h7258)
          (sc2_get hfr (by decide) h7262)
          (by rw [sc2_pfx]; exact sc2_get hfr (by decide) h7263)
          (sc2_get (sc2_frT hfr2 hfr1) (by decide) h7264)
          (sc2_get hfr (by decide) h1606) (sc2_get hfr (by decide) h7265)
          (sc2_get hfr2 (by decide) h7266)
        exact ⟨t3, (hr1.trans hr2).trans hr3, hg3⟩
      · simp only [hle, ↓reduceIte] at hpc2
        have e : afterTotal p L g .loop2 (D.mk' (.total .loop2) v) x =
            loopHead p L g true (scAt (D.mk' (.total .loop2) v) (.total .loop2)
              fun c => { c with tot := x }) (min32 (addi v.sc.grp 31) (batchOf p true))
              (mad32 x (headsW p) v.sc.acc) := by
          simp only [afterTotal, D.ite, hle, ↓reduceIte, D.mk']
        rw [e]
        obtain ⟨t3, hr3, hg3⟩ := sc2_head (d := scAt (D.mk' (.total .loop2) v)
            (.total .loop2) fun c => { c with tot := x }) hp hg hpc2 hf2 hs2 ha2 hst2
          (sc2_get hfr (by decide) h1215) (sc2_get hfr (by decide) h7141)
          (sc2_get hfr (by decide) h7151) (sc2_get hfr (by decide) h7258)
          (sc2_get hfr (by decide) h7262)
          (by rw [sc2_pfx]; exact sc2_get hfr (by decide) h7263)
          (sc2_get (sc2_frT hfr2 hfr1) (by decide) h7264)
          (sc2_get hfr (by decide) h1606) (sc2_get hfr (by decide) h1607)
          (sc2_get hfr (by decide) h7265) h7260'
        exact ⟨t3, (hr1.trans hr2).trans hr3, hg3⟩
    · exact .inl (.inl (by simp [succ, he, word32, hbw]))
  | _ => exact .inl (.inl (by simp [succ, he, word32]))

/-! ## SC3: `vote`, `pre`, `tiles`, `q0`, `q1`, `uk` -/

private theorem sc3_execInstr_selp {L : Launch} {g d p w : Nat} {ik : IType} {a b : Opnd}
    {t : TState} {c : Bool} {va vb : BitVec 64} (hf : t.fault = none)
    (hloc : (Op.int ⟨.selp, .int ik w, false, [some d], [a, b, .reg p]⟩).isLocal = true)
    (hp : readReg t p = .ok (.pred c))
    (ha : readValue L g t w a = .ok (.bits w va))
    (hb : readValue L g t w b = .ok (.bits w vb)) (hw : (Value.bits w va).bytes = w / 8)
    (hwb : (Value.bits w vb).bytes = w / 8) :
    execInstr [] L g ⟨none, .int ⟨.selp, .int ik w, false, [some d], [a, b, .reg p]⟩⟩ t =
      some (PTX.next (setReg t d (.bits w (if c = true then va else vb)))) := by
  apply execInstr_unguarded hf hloc
  rw [execLocalA_nil, execLocal_selp rfl]
  simp only [execMove, hp, bind, Except.bind]
  cases c <;> simp [DType.width, ha, hb, hw, hwb, pure, Except.pure]

private theorem sc3_execPath_cons_selp {L : Launch} {g pc pc0 sub d p w : Nat} {ik : IType}
    {a b : Opnd} {rest : List (Nat × Instr)} {m : List (Nat × Value)}
    {regs : Nat → Option Value} {cf : Option Bool} {acc : List Value} {t' : TState} {c : Bool}
    {va vb : BitVec 64} (hpc : pc = pc0)
    (hloc : (Op.int ⟨.selp, .int ik w, false, [some d], [a, b, .reg p]⟩).isLocal = true)
    (hp : readReg ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ p = .ok (.pred c))
    (ha : readValue L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ w a = .ok (.bits w va))
    (hb : readValue L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ w b = .ok (.bits w vb))
    (hw : (Value.bits w va).bytes = w / 8) (hwb : (Value.bits w vb).bytes = w / 8)
    (hrest : execPath [] L g rest
      ⟨pc + 1, toRegsOver (insReg d (.bits w (if c = true then va else vb)) m) regs,
        cf, sub, acc, none⟩ = some t') :
    execPath [] L g
      ((pc0, ⟨none, .int ⟨.selp, .int ik w, false, [some d], [a, b, .reg p]⟩⟩) :: rest)
      ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ = some t' := by
  have hx := sc3_execInstr_selp rfl hloc hp ha hb hw hwb
  simp only [PTX.next, setReg_mk_toRegsOver] at hx
  exact (execPath_cons_some hpc hx).trans hrest

private theorem sc3_execInstr_div {L : Launch} {g d : Nat} {a b : Opnd} {t : TState}
    {va vb : BitVec 64} {q : Int} (hf : t.fault = none)
    (hloc : (Op.int ⟨.div, .int .s 32, false, [some d], [a, b]⟩).isLocal = true)
    (ha : readBits L g t 32 a = .ok va) (hb : readBits L g t 32 b = .ok vb)
    (hd : intDiv .s 32 va vb = .ok q) :
    execInstr [] L g ⟨none, .int ⟨.div, .int .s 32, false, [some d], [a, b]⟩⟩ t =
      some (PTX.next (setReg t d (.bits 32 (intBits 32 q)))) := by
  apply execInstr_unguarded hf hloc
  rw [execLocalA_nil]
  simp [execLocal, Op.rule, IntInstr.rule, execInt, DType.intLanes?, DType.width,
    ha, hb, hd, bind, Except.bind, pure, Except.pure, intResult]

private theorem sc3_execPath_cons_div {L : Launch} {g pc pc0 sub d : Nat} {a b : Opnd}
    {rest : List (Nat × Instr)} {m : List (Nat × Value)} {regs : Nat → Option Value}
    {cf : Option Bool} {acc : List Value} {t' : TState} {va vb : BitVec 64} {q : Int}
    (hpc : pc = pc0)
    (hloc : (Op.int ⟨.div, .int .s 32, false, [some d], [a, b]⟩).isLocal = true)
    (ha : readBits L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 a = .ok va)
    (hb : readBits L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 b = .ok vb)
    (hd : intDiv .s 32 va vb = .ok q)
    (hrest : execPath [] L g rest
      ⟨pc + 1, toRegsOver (insReg d (.bits 32 (intBits 32 q)) m) regs,
        cf, sub, acc, none⟩ = some t') :
    execPath [] L g
      ((pc0, ⟨none, .int ⟨.div, .int .s 32, false, [some d], [a, b]⟩⟩) :: rest)
      ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ = some t' := by
  have hx := sc3_execInstr_div rfl hloc ha hb hd
  simp only [PTX.next, setReg_mk_toRegsOver] at hx
  exact (execPath_cons_some hpc hx).trans hrest

private theorem sc3_mod32_mod64 (n : Nat) :
    n % 4294967296 % 18446744073709551616 = n % 4294967296 := Nat.mod_eq_of_lt (by omega)

private theorem sc3_mod64_mod32 (n : Nat) :
    n % 18446744073709551616 % 4294967296 = n % 4294967296 := Nat.mod_mod_of_dvd _ (by decide)

private theorem sc3_trunc32_idem (x : BitVec 64) :
    truncBits 32 (truncBits 32 x) = truncBits 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, sc3_mod32_mod64, Nat.mod_mod, Nat.reducePow]

private theorem sc3_trunc64 (x : BitVec 64) : truncBits 64 x = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, Nat.mod_mod]
  exact Nat.mod_eq_of_lt x.isLt

private theorem sc3_toSigned32_trunc (x : BitVec 64) :
    toSigned 32 (truncBits 32 x) = toSigned 32 x := by
  simp only [toSigned, truncBits, BitVec.toNat_ofNat, sc3_mod32_mod64, Nat.mod_mod,
    Nat.reducePow]

private theorem sc3_trunc32_ite (c : Prop) [Decidable c] (a b : BitVec 64) :
    truncBits 32 (if c then a else b) = if c then truncBits 32 a else truncBits 32 b := by
  split_ifs <;> rfl

private theorem sc3_execPath_ite_true {A : List Assumption} {L : Launch} {g : Nat}
    {path : List (Nat × Instr)} {c : Prop} [Decidable c] {t1 t2 : TState} {r : Option TState}
    (hc : c) (h : execPath A L g path t1 = r) :
    execPath A L g path (if c then t1 else t2) = r := by
  simpa [hc] using h

private theorem sc3_execPath_ite_false {A : List Assumption} {L : Launch} {g : Nat}
    {path : List (Nat × Instr)} {c : Prop} [Decidable c] {t1 t2 : TState} {r : Option TState}
    (hc : ¬ c) (h : execPath A L g path t2 = r) :
    execPath A L g path (if c then t1 else t2) = r := by
  simpa [hc] using h

local macro "sc3_step" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    first
      | (pcc_unroll_step [Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
           Int.ofNat_eq_natCast, $ts,*]
         try simp only [Bool.bne_false, Bool.bne_true, Bool.false_eq_true, Bool.not_false,
           Bool.not_true, ↓reduceIte, Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow,
           Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]
         try (first
           | (apply sc3_execPath_ite_true; on_goal 1 =>
               (simp_all [PTX.compare, sc3_mod32_mod64, sc3_mod64_mod32,
                  Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
                  sc3_trunc32_idem, sc3_toSigned32_trunc,
                  ge_iff_le, Int.ofNat_inj, Bool.not_eq_true', Bool.not_eq_false',
                  Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff,
                  Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
                  decide_eq_false_iff_not, Int.not_lt, $ts,*]
                (try grind)
                done))
           | (apply sc3_execPath_ite_false; on_goal 1 =>
               (simp_all [PTX.compare, sc3_mod32_mod64, sc3_mod64_mod32,
                  Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
                  sc3_trunc32_idem, sc3_toSigned32_trunc,
                  ge_iff_le, Int.ofNat_inj, Bool.not_eq_true', Bool.not_eq_false',
                  Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff,
                  Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
                  decide_eq_false_iff_not, Int.not_lt, $ts,*]
                (try grind)
                done)))
         try simp only [PTX.skip])
      | (apply sc3_execPath_cons_selp
         (on_goal 1 => first | rfl | omega)
         (on_goal 1 => rfl)
         (on_goal 1 =>
           simp only [PTX.readReg, PTX.V5.Tactics.reduceToRegsOver, PTX.V5.Cert.toRegsOver_nil,
             Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
             Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 =>
           simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 =>
           simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 => rfl)
         (on_goal 1 => rfl)
         (try simp only [PTX.V5.Tactics.reduceInsReg]))
      | (apply sc3_execPath_cons_div
         (on_goal 1 => first | rfl | omega)
         (on_goal 1 => rfl)
         (on_goal 1 =>
           simp only [PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 =>
           simp only [PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 => first | assumption | (simp only [$ts,*]; done))
         (try simp only [PTX.V5.Tactics.reduceInsReg]))))

local macro "sc3_pcc" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try rw [execPath_core_eq (by decide +kernel)]
    try dsimp only [HAppend.hAppend, Append.append, List.append, List.take, List.drop, $ts,*]
    try pcc_over_init
    (repeat sc3_step [$ts,*])
    try rfl))

private theorem sc3_setReg_ne {t : TState} {d r : Nat} {v : Value} (h : r ≠ d) :
    (setReg t d v).regs r = t.regs r := by
  simp [setReg, Function.update_of_ne h]

private theorem sc3_afterLoad1 {t : TState} {ds : List Nat} {d : Nat} {bs : List (Option Byte)}
    {v : Value} (hd : ds = [d]) (hs : t.sub = 0) (ha : t.acc = []) (hr : rebuild 3 bs = .ok v) :
    afterLoad t ds bs = PTX.next (setReg t d v) := by
  subst hd; cases t; simp only at hs ha; subst hs ha
  simp [afterLoad, hr, setRegs, PTX.next, setReg]

private theorem sc3_afterLoad1_err {t : TState} {ds : List Nat} {bs : List (Option Byte)}
    {f : Fault} (hr : rebuild 3 bs = .error f) : (afterLoad t ds bs).fault = some f := by
  simp [afterLoad, hr]

private theorem sc3_sub {l1 l2 : List Nat} (h : l1.all (fun r => l2.contains r) = true) :
    ∀ r ∈ l1, r ∈ l2 := fun r hr => by
  have := List.all_eq_true.mp h r hr
  simpa using this

/-- Frame a keep-list through a `toRegsOver` overlay and a prior frame fact `hfr`. -/
local macro "sc3_fr" hfr:term : tactic =>
  `(tactic| exact fun r hr => (toRegsOver_of_fresh (List.all_eq_true.mp
    (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
    ($hfr r (sc3_sub (by decide +kernel) r hr)))

/-- Read one overlay register written on the path. -/
local macro "sc3_rd" : tactic =>
  `(tactic| (simp only [PTX.V5.Tactics.reduceToRegsOver, PTX.V5.Cert.toRegsOver_nil]; try rfl))

private theorem sc3_u_beq_s : (some IType.u == some IType.s) = false := rfl
private theorem sc3_s_beq_s : (some IType.s == some IType.s) = true := rfl
private theorem sc3_tr16_8 : (truncBits 16 (BitVec.ofInt 64 8)).toNat = 8 := by decide

/-! ### Site-register builders from raw register facts -/

private theorem sc3_regs_tilesF {p : Params} {L : Launch} {g : Nat} {v : V} {t : TState}
    (h1215 : t.regs 1215 = some (w32 (laneW L g)))
    (h441 : t.regs 441 = some (.pred (skipFirst p L g)))
    (h7140 : t.regs 7140 = some (w32 (headsW p)))
    (h7243 : t.regs 7243 = some (w32 v.sc.gx))
    (h7240 : t.regs 7240 = some (w32 v.sc.tl))
    (h7241 : t.regs 7241 = some (w32 (prefixD L g v.sc)))
    (h1221 : t.regs 1221 = some (w32 (sub32 v.sc.cur (mul32 v.sc.tot (headsW p)))))
    (h1222 : t.regs 1222 = some (w32 (popc v.sc.bal)))
    (h7247 : t.regs 7247 = some (w32 (chosen v.sc)))
    (h7245 : t.regs 7245 = some (w32 v.sc.pv))
    (h7150 : t.regs 7150 = some (w32 (paramW p.batch)))
    (h7157 : t.regs 7157 = some (w32 (paramW 800))) :
    SiteRegs p L g (D.mk' (.tiles false) v) t := by
  simp only [SiteRegs, rS4_eq, rBatch0_eq]
  exact ⟨h1215, h441, h7140, h7243, h7240, h7241, h1221, h1222, h7247, h7245, h7150, h7157⟩

private theorem sc3_regs_preF {p : Params} {L : Launch} {g : Nat} {v : V} {t : TState}
    (h1215 : t.regs 1215 = some (w32 (laneW L g)))
    (h441 : t.regs 441 = some (.pred (skipFirst p L g)))
    (h7140 : t.regs 7140 = some (w32 (headsW p)))
    (h7243 : t.regs 7243 = some (w32 v.sc.gx))
    (h7240 : t.regs 7240 = some (w32 v.sc.tl))
    (h7241 : t.regs 7241 = some (w32 (prefixD L g v.sc)))
    (h1221 : t.regs 1221 = some (w32 (sub32 v.sc.cur (mul32 v.sc.tot (headsW p)))))
    (h1222 : t.regs 1222 = some (w32 (popc v.sc.bal)))
    (h2728 : t.regs 2728 = some (w32 (addi (popc v.sc.bal) (-1))))
    (h7247 : t.regs 7247 = some (w32 (chosen v.sc))) :
    SiteRegs p L g (D.mk' (.pre false) v) t := by
  simp only [SiteRegs, rS4_eq, rBatch0_eq]
  exact ⟨h1215, h441, h7140, h7243, h7240, h7241, h1221, h1222, h2728, h7247⟩

private theorem sc3_regs_tilesT {p : Params} {L : Launch} {g : Nat} {v : V} {t : TState}
    (h1215 : t.regs 1215 = some (w32 (laneW L g)))
    (h7141 : t.regs 7141 = some (w32 (headsW p)))
    (h7258 : t.regs 7258 = some (w32 v.ppar))
    (h7262 : t.regs 7262 = some (w32 v.sc.tl))
    (h7263 : t.regs 7263 = some (w32 (prefixD L g v.sc)))
    (h1611 : t.regs 1611 = some (w32 (popc v.sc.bal))) :
    SiteRegs p L g (D.mk' (.tiles true) v) t := by
  simp only [SiteRegs, rS4_eq, rS5_eq, rS4c_eq, rS5b_eq]
  exact ⟨h1215, h7141, h7258, h7262, h7263, h1611⟩

private theorem sc3_regs_preT {p : Params} {L : Launch} {g : Nat} {v : V} {t : TState}
    (h1215 : t.regs 1215 = some (w32 (laneW L g)))
    (h7141 : t.regs 7141 = some (w32 (headsW p)))
    (h7258 : t.regs 7258 = some (w32 v.ppar))
    (h7262 : t.regs 7262 = some (w32 v.sc.tl))
    (h7263 : t.regs 7263 = some (w32 (prefixD L g v.sc)))
    (h1611 : t.regs 1611 = some (w32 (popc v.sc.bal)))
    (h5861 : t.regs 5861 = some (w32 (addi (popc v.sc.bal) (-1)))) :
    SiteRegs p L g (D.mk' (.pre true) v) t := by
  simp only [SiteRegs, rS4_eq, rS5_eq, rS4c_eq, rS5b_eq]
  exact ⟨h1215, h7141, h7258, h7262, h7263, h1611, h5861⟩

private theorem sc3_regs_wend {p : Params} {L : Launch} {g : Nat} {v : V} {l : Bool}
    {t : TState} (h7258 : t.regs 7258 = some (w32 v.ppar))
    (h5864 : t.regs 5864 = some (sbSi L g 192)) :
    SiteRegs p L g (D.mk' (.wend l) v) t := by
  simp only [SiteRegs, rS4c_eq, rS5_eq]
  exact ⟨h7258, h5864⟩

private theorem sc3_vote_false {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (v : V) : StepAtL (code p L g) (D.mk' (.vote false) v) := by
  have hp19 := param19_eq hp
  have hp22 := param22_eq hp
  refine stepAtL_of_post Shard4.code_vote_6 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain ⟨h1215, h441, h7140, h7243, h7240, h7241, h1221, -⟩ := hsr
  simp only [rS4_eq] at h1215 h441 h7140 h7243 h7240 h7241 h1221
  obtain ⟨_, _, b, rfl, rfl⟩ := fires_vote_cont hf
  have hpc' : (PTX.next (setReg t 2727 (.bits 32 (BitVec.ofNat 64 b.toNat)))).pc = 3221 := by
    simp [PTX.next, setReg, hpc, Site.pc]
  have hflt' : (PTX.next (setReg t 2727 (.bits 32 (BitVec.ofNat 64 b.toNat)))).fault = none :=
    hflt
  have hsub' : (PTX.next (setReg t 2727 (.bits 32 (BitVec.ofNat 64 b.toNat)))).sub = 0 := hsub
  have hacc' : (PTX.next (setReg t 2727 (.bits 32 (BitVec.ofNat 64 b.toNat)))).acc = [] := hacc
  have hb : (PTX.next (setReg t 2727 (.bits 32 (BitVec.ofNat 64 b.toNat)))).regs 2727 =
      some (.bits 32 (BitVec.ofNat 64 b.toNat)) := by simp [PTX.next, setReg]
  have hfr : ∀ r ∈ kStart ++ [1215, 441, 7140, 7243, 7240, 7241, 1221],
      (PTX.next (setReg t 2727 (.bits 32 (BitVec.ofNat 64 b.toNat)))).regs r = t.regs r :=
    fun r hr => sc3_setReg_ne (by rintro rfl; exact absurd hr (by decide))
  have hgx : (PTX.next (setReg t 2727 (.bits 32 (BitVec.ofNat 64 b.toNat)))).regs 7243 =
      some (w32 v.sc.gx) := (hfr 7243 (by decide)).trans h7243
  generalize PTX.next (setReg t 2727 (.bits 32 (BitVec.ofNat 64 b.toNat))) = t1 at *
  by_cases h0 : scmpi .eq .b (BitVec.ofNat 64 b.toNat) 0 = true
  · have h0' : scmpi .eq .b (BitVec.setWidth 64 b) 0 = true := by simpa using h0
    refine PostL.lands (d' := D.mk' (.tiles false)
        { v with sc := { v.sc with bal := BitVec.ofNat 64 b.toNat, pv := i32 0 } })
      (path := Paths4.path_entry_702 ++ Paths4.path_entry_705)
      (by simp [code, succ, h0', D.ite])
      (Step.checkCodeTable_append Paths4.path_entry_702_ok Paths4.path_entry_705_ok) ?_
    apply Exists.intro; refine ⟨?_, ?_, inv_mk (s := .tiles false) _ rfl⟩
    · sc3_pcc [Paths4.path_entry_702, Paths4.path_entry_705, hpc', hflt', hb, hgx, h0, hp19,
        hp22, w32, intResult]
    · refine ⟨rfl, rfl, hsub', hacc', ?_, ?_⟩
      · exact startRegs_frame hst (by sc3_fr hfr)
      · refine sc3_regs_tilesF ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        all_goals sc3_rd
        all_goals rwa [hfr _ (by decide)]
  · have h0' : scmpi .eq .b (BitVec.setWidth 64 b) 0 = false := by simpa using h0
    have h0f : scmpi .eq .b (BitVec.ofNat 64 b.toNat) 0 = false := by simpa using h0
    refine PostL.lands (d' := D.mk' (.pre false)
        { v with sc := { v.sc with bal := BitVec.ofNat 64 b.toNat } })
      (path := Paths4.path_entry_702 ++ Paths4.path_entry_703)
      (by simp [code, succ, h0', D.ite])
      (Step.checkCodeTable_append Paths4.path_entry_702_ok Paths4.path_entry_703_ok) ?_
    apply Exists.intro; refine ⟨?_, ?_, inv_mk (s := .pre false) _ rfl⟩
    · sc3_pcc [Paths4.path_entry_702, Paths4.path_entry_703, hpc', hflt', hb, hgx, h0f, w32,
        intResult]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by sc3_fr hfr), ?_⟩
      refine sc3_regs_preF ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals sc3_rd
      all_goals rwa [hfr _ (by decide)]

private theorem sc3_vote_true {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.vote true) v) := by
  refine stepAtL_of_post Shard5.code_vote_7 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain ⟨h1215, h7141, h7258, h7262, h7263, -⟩ := hsr
  simp only [rS4_eq, rS5_eq, rS4c_eq, rS5b_eq] at h1215 h7141 h7258 h7262 h7263
  obtain ⟨_, _, b, rfl, rfl⟩ := fires_vote_cont hf
  have hpc' : (PTX.next (setReg t 5860 (.bits 32 (BitVec.ofNat 64 b.toNat)))).pc = 7727 := by
    simp [PTX.next, setReg, hpc, Site.pc]
  have hflt' : (PTX.next (setReg t 5860 (.bits 32 (BitVec.ofNat 64 b.toNat)))).fault = none :=
    hflt
  have hsub' : (PTX.next (setReg t 5860 (.bits 32 (BitVec.ofNat 64 b.toNat)))).sub = 0 := hsub
  have hacc' : (PTX.next (setReg t 5860 (.bits 32 (BitVec.ofNat 64 b.toNat)))).acc = [] := hacc
  have hb : (PTX.next (setReg t 5860 (.bits 32 (BitVec.ofNat 64 b.toNat)))).regs 5860 =
      some (.bits 32 (BitVec.ofNat 64 b.toNat)) := by simp [PTX.next, setReg]
  have hfr : ∀ r ∈ kStart ++ [1215, 7141, 7258, 7262, 7263],
      (PTX.next (setReg t 5860 (.bits 32 (BitVec.ofNat 64 b.toNat)))).regs r = t.regs r :=
    fun r hr => sc3_setReg_ne (by rintro rfl; exact absurd hr (by decide))
  generalize PTX.next (setReg t 5860 (.bits 32 (BitVec.ofNat 64 b.toNat))) = t1 at *
  by_cases h0 : scmpi .eq .b (BitVec.ofNat 64 b.toNat) 0 = true
  · have h0' : scmpi .eq .b (BitVec.setWidth 64 b) 0 = true := by simpa using h0
    refine PostL.lands (d' := D.mk' (.tiles true)
        { v with sc := { v.sc with bal := BitVec.ofNat 64 b.toNat, pv := i32 0 } })
      (path := Paths5.path_entry_847) (by simp [code, succ, h0', D.ite])
      Paths5.path_entry_847_ok ?_
    apply Exists.intro; refine ⟨?_, ?_, inv_mk (s := .tiles true) _ rfl⟩
    · sc3_pcc [Paths5.path_entry_847, hpc', hflt', hb, h0, w32, intResult]
    · refine ⟨rfl, rfl, hsub', hacc', startRegs_frame hst (by sc3_fr hfr), ?_⟩
      refine sc3_regs_tilesT ?_ ?_ ?_ ?_ ?_ ?_
      all_goals sc3_rd
      all_goals rwa [hfr _ (by decide)]
  · have h0' : scmpi .eq .b (BitVec.setWidth 64 b) 0 = false := by simpa using h0
    have h0f : scmpi .eq .b (BitVec.ofNat 64 b.toNat) 0 = false := by simpa using h0
    refine PostL.lands (d' := D.mk' (.pre true)
        { v with sc := { v.sc with bal := BitVec.ofNat 64 b.toNat } })
      (path := Paths5.path_entry_847 ++ Paths5.path_entry_848)
      (by simp [code, succ, h0', D.ite])
      (Step.checkCodeTable_append Paths5.path_entry_847_ok Paths5.path_entry_848_ok) ?_
    apply Exists.intro; refine ⟨?_, ?_, inv_mk (s := .pre true) _ rfl⟩
    · sc3_pcc [Paths5.path_entry_847, Paths5.path_entry_848, hpc', hflt', hb, h0f, w32,
        intResult]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by sc3_fr hfr), ?_⟩
      refine sc3_regs_preT ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals sc3_rd
      all_goals rwa [hfr _ (by decide)]

private theorem stepAt_vote {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (l : Bool) (v : V) : StepAtL (code p L g) (D.mk' (.vote l) v) := by
  cases l
  · exact sc3_vote_false hp v
  · exact sc3_vote_true v

private theorem sc3_pre_false {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (v : V) : StepAtL (code p L g) (D.mk' (.pre false) v) := by
  have hp19 := param19_eq hp
  have hp22 := param22_eq hp
  refine stepAtL_of_post Shard4.code_shfl_320 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain ⟨h1215, h441, h7140, h7243, h7240, h7241, h1221, h1222, -, h7247⟩ := hsr
  simp only [rS4_eq, rBatch0_eq] at h1215 h441 h7140 h7243 h7240 h7241 h1221 h1222 h7247
  obtain ⟨_, _, _, _, rv, _, rfl, rfl⟩ := fires_shfl_cont hf
  cases rv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hpc' : (PTX.next (setReg t 2729 (.bits 32 x))).pc = 3228 := by
        simp [PTX.next, setReg, hpc, Site.pc]
      have hflt' : (PTX.next (setReg t 2729 (.bits 32 x))).fault = none := hflt
      have hsub' : (PTX.next (setReg t 2729 (.bits 32 x))).sub = 0 := hsub
      have hacc' : (PTX.next (setReg t 2729 (.bits 32 x))).acc = [] := hacc
      have hx : (PTX.next (setReg t 2729 (.bits 32 x))).regs 2729 = some (.bits 32 x) := by
        simp [PTX.next, setReg]
      have hfr : ∀ r ∈ kStart ++ [1215, 441, 7140, 7243, 7240, 7241, 1221, 1222, 7247],
          (PTX.next (setReg t 2729 (.bits 32 x))).regs r = t.regs r :=
        fun r hr => sc3_setReg_ne (by rintro rfl; exact absurd hr (by decide))
      have hh : (PTX.next (setReg t 2729 (.bits 32 x))).regs 7140 = some (w32 (headsW p)) :=
        (hfr 7140 (by decide)).trans h7140
      generalize PTX.next (setReg t 2729 (.bits 32 x)) = t1 at *
      refine PostL.lands (d' := D.mk' (.tiles false)
          { v with sc := { v.sc with pv := mul32 x (headsW p) } })
        (path := Paths4.path_entry_704 ++ Paths4.path_entry_705)
        (by simp [code, succ, word32])
        (Step.checkCodeTable_append Paths4.path_entry_704_ok Paths4.path_entry_705_ok) ?_
      apply Exists.intro; refine ⟨?_, ?_, inv_mk (s := .tiles false) _ rfl⟩
      · sc3_pcc [Paths4.path_entry_704, Paths4.path_entry_705, hpc', hflt', hx, hh, hp19, hp22,
          w32]
      · refine ⟨rfl, rfl, hsub', hacc', startRegs_frame hst (by sc3_fr hfr), ?_⟩
        refine sc3_regs_tilesF ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        all_goals sc3_rd
        all_goals first
          | rwa [hfr _ (by decide)]
          | simp only [w32, mul32, headsW, paramW, r32, sc3_trunc32_idem]
    · exact PostL.stop (by simp [code, succ, word32, hbw])
  | _ => exact PostL.stop (by simp [code, succ, word32])

private theorem sc3_pre_true {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.pre true) v) := by
  refine stepAtL_of_post Shard5.code_shfl_336 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain ⟨h1215, h7141, h7258, h7262, h7263, h1611, -⟩ := hsr
  simp only [rS4_eq, rS5_eq, rS4c_eq, rS5b_eq] at h1215 h7141 h7258 h7262 h7263 h1611
  obtain ⟨_, _, _, _, rv, _, rfl, rfl⟩ := fires_shfl_cont hf
  cases rv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      refine PostL.here (d' := D.mk' (.tiles true) v) (by simp [code, succ, word32]) ?_
        (inv_mk (s := .tiles true) _ rfl)
      have hfr : ∀ r ∈ kStart ++ [1215, 7141, 7258, 7262, 7263, 1611],
          (PTX.next (setReg t 5862 (.bits 32 x))).regs r = t.regs r :=
        fun r hr => sc3_setReg_ne (by rintro rfl; exact absurd hr (by decide))
      refine ⟨by simp [PTX.next, setReg, hpc, Site.pc], hflt, hsub, hacc,
        startRegs_frame hst (fun r hr => hfr r (sc3_sub (by decide +kernel) r hr)), ?_⟩
      exact sc3_regs_tilesT ((hfr 1215 (by decide)).trans h1215)
        ((hfr 7141 (by decide)).trans h7141) ((hfr 7258 (by decide)).trans h7258)
        ((hfr 7262 (by decide)).trans h7262) ((hfr 7263 (by decide)).trans h7263)
        ((hfr 1611 (by decide)).trans h1611)
    · exact PostL.stop (by simp [code, succ, word32, hbw])
  | _ => exact PostL.stop (by simp [code, succ, word32])

private theorem stepAt_pre {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (l : Bool) (v : V) : StepAtL (code p L g) (D.mk' (.pre l) v) := by
  cases l
  · exact sc3_pre_false hp v
  · exact sc3_pre_true v

private theorem stepAt_q0 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' .q0 v) := by
  refine stepAtL_of_post Shard4.code_load_50 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain ⟨_, bs, rfl, hu⟩ := fires_mem_load_cont rfl rfl rfl rfl rfl rfl hf
  cases hrb : rebuild 3 bs with
  | error f => exact PostL.fault (by simp [code, succ, hrb]) (hu ▸ sc3_afterLoad1_err hrb)
  | ok val =>
    obtain rfl : u = PTX.next (setReg t 2848 val) := hu.trans (sc3_afterLoad1 rfl hsub hacc hrb)
    cases val with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine PostL.here (d' := D.mk' .q1 { v with sc := { v.sc with c0 := x } })
          (by simp [code, succ, hrb, word32]) ?_ (inv_mk (s := .q1) _ rfl)
        obtain ⟨h1, h2, hstg, h3, h4, h5, -, -⟩ := hsr
        have hfr : ∀ r ∈ kStart ++ [1215, 441, 7246, 7891, 7892] ++ kStage,
            (PTX.next (setReg t 2848 (w32 x))).regs r = t.regs r := fun r hr =>
          sc3_setReg_ne (by rintro rfl; exact absurd hr (by decide))
        refine ⟨by simp [PTX.next, setReg, hpc, Site.pc], hflt, hsub, hacc,
          startRegs_frame hst (fun r hr => hfr r (by simp [hr])), ?_⟩
        refine ⟨?_, ?_, stageRegs_frame hstg (fun r hr => hfr r (by simp [hr])), ?_, ?_, ?_,
          fun _ => ?_, fun h => by simp at h⟩
        · rw [rS4_eq.1] at h1 ⊢; rw [hfr 1215 (by simp)]; exact h1
        · rw [rS4_eq.2.1] at h2 ⊢; rw [hfr 441 (by simp)]; exact h2
        · rw [rS4b_eq.1] at h3 ⊢; rw [hfr 7246 (by simp)]; exact h3
        · rw [rS4b_eq.2.1] at h4 ⊢; rw [hfr 7891 (by simp)]; exact h4
        · rw [rS4b_eq.2.2.1] at h5 ⊢; rw [hfr 7892 (by simp)]; exact h5
        · rw [rS4b_eq.2.2.2.1]; simp [PTX.next, setReg]
      · exact PostL.stop (by simp [code, succ, hrb, word32, hbw])
    | _ => exact PostL.stop (by simp [code, succ, hrb, word32])

private theorem stepAt_q1 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' .q1 v) := by
  refine stepAtL_of_post Shard4.code_load_51 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain ⟨_, bs, rfl, hu⟩ := fires_mem_load_cont rfl rfl rfl rfl rfl rfl hf
  cases hrb : rebuild 3 bs with
  | error f => exact PostL.fault (by simp [code, succ, hrb]) (hu ▸ sc3_afterLoad1_err hrb)
  | ok val =>
    obtain rfl : u = PTX.next (setReg t 2849 val) := hu.trans (sc3_afterLoad1 rfl hsub hacc hrb)
    cases val with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine PostL.lands (d' := D.mk' .uk { v with sc := { v.sc with c1 := x } })
          (path := Paths4.path_entry_709) (by simp [code, succ, hrb, word32])
          Paths4.path_entry_709_ok ?_
        obtain ⟨h1, h2, hstg, h3, h4, h5, h6, -⟩ := hsr
        simp only [rS4_eq, rS4b_eq] at h1 h2 h3 h4 h5 h6
        have h7503 : t.regs 7503 = some (b64 p.usedKBase) := by
          have := hst.2.2.2.2.2.2.2.2.2.2.1; simpa only [rStart_eq] using this
        have hpc' : (PTX.next (setReg t 2849 (.bits 32 x))).pc = 3371 := by
          simp [PTX.next, setReg, hpc, Site.pc]
        have hflt' : (PTX.next (setReg t 2849 (.bits 32 x))).fault = none := hflt
        have h2849 : (PTX.next (setReg t 2849 (.bits 32 x))).regs 2849 = some (w32 x) := by
          simp [PTX.next, setReg]
        have h2848 : (PTX.next (setReg t 2849 (.bits 32 x))).regs 2848 = some (w32 v.sc.c0) := by
          rw [PTX.next, sc3_setReg_ne (by decide)]; exact h6 (by simp)
        have h7503' : (PTX.next (setReg t 2849 (.bits 32 x))).regs 7503 =
            some (b64 p.usedKBase) := by
          rw [PTX.next, sc3_setReg_ne (by decide)]; exact h7503
        have h7891 : (PTX.next (setReg t 2849 (.bits 32 x))).regs 7891 =
            some (wideS (chosen v.sc)) := by
          rw [PTX.next, sc3_setReg_ne (by decide)]; exact h4
        have hsub' : (PTX.next (setReg t 2849 (.bits 32 x))).sub = 0 := hsub
        have hacc' : (PTX.next (setReg t 2849 (.bits 32 x))).acc = [] := hacc
        have hfr : ∀ r ∈ kStart ++ [1215, 441, 7246, 7891, 7892, 2848] ++ kStage,
            (PTX.next (setReg t 2849 (.bits 32 x))).regs r = t.regs r := fun r hr =>
          sc3_setReg_ne (by rintro rfl; exact absurd hr (by decide))
        generalize PTX.next (setReg t 2849 (.bits 32 x)) = t1 at *
        apply Exists.intro; refine ⟨?_, ?_, inv_mk (s := .uk) _ rfl⟩
        · sc3_pcc [Paths4.path_entry_709, hpc', hflt', h2849, h2848, h7503', h7891,
            w32]
        · refine ⟨rfl, rfl, hsub', hacc', startRegs_frame hst (by sc3_fr hfr), ?_⟩
          have hk : ∀ r ∈ [1215, 441, 7246, 7891, 7892, 2848], toRegsOver
              [(1223, Value.bits 32 (truncBits 32 (truncBits 32 v.sc.c0 - truncBits 32 x))),
                (7893, Value.bits 64 (truncBits 64 (truncBits 64 (BitVec.ofNat 64 p.usedKBase) +
                  truncBits 64 (BitVec.ofInt 64 (toSigned 32 (truncBits 32
                    (r32 (popc v.sc.bal) + r32 v.sc.gx)) * toSigned 32 (i32 4))))))] t1.regs r =
              t.regs r := by sc3_fr hfr
          refine ⟨?_, ?_, stageRegs_frame hstg (by sc3_fr hfr), ?_, ?_, ?_, fun _ => ?_,
            fun _ => ⟨?_, ?_⟩⟩ <;> simp only [rS4_eq, rS4b_eq]
          · rw [hk 1215 (by simp)]; exact h1
          · rw [hk 441 (by simp)]; exact h2
          · rw [hk 7246 (by simp)]; exact h3
          · rw [hk 7891 (by simp)]; exact h4
          · rw [hk 7892 (by simp)]; exact h5
          · rw [hk 2848 (by simp)]; exact h6 (by simp)
          · sc3_rd
          · sc3_rd; simp only [addrS, chosen, add32, r32, sc3_trunc32_idem, sc3_trunc64,
              Nat.reduceMul]
      · exact PostL.stop (by simp [code, succ, hrb, word32, hbw])
    | _ => exact PostL.stop (by simp [code, succ, hrb, word32])

private theorem stepAt_tiles_true {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.tiles true) v) := by
  refine stepAtL_of_post Shard5.code_shfl_337 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain ⟨-, -, h7258, -, -, -⟩ := hsr
  simp only [rS4c_eq] at h7258
  have h1062 : t.regs 1062 = some (b32 (g % L.block / 32)) := by
    simpa only [rStart_eq] using hst.1
  have h2535 : t.regs 2535 = some (b32 L.sharedBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.1
  obtain ⟨_, _, _, _, rv, _, rfl, rfl⟩ := fires_shfl_cont hf
  cases rv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hpc' : (PTX.next (setReg t 5863 (.bits 32 x))).pc = 7733 := by
        simp [PTX.next, setReg, hpc, Site.pc]
      have hflt' : (PTX.next (setReg t 5863 (.bits 32 x))).fault = none := hflt
      have hsub' : (PTX.next (setReg t 5863 (.bits 32 x))).sub = 0 := hsub
      have hacc' : (PTX.next (setReg t 5863 (.bits 32 x))).acc = [] := hacc
      have hfr : ∀ r ∈ kStart ++ [7258],
          (PTX.next (setReg t 5863 (.bits 32 x))).regs r = t.regs r :=
        fun r hr => sc3_setReg_ne (by rintro rfl; exact absurd hr (by decide))
      have h1062' := (hfr 1062 (by decide)).trans h1062
      have h2535' := (hfr 2535 (by decide)).trans h2535
      generalize PTX.next (setReg t 5863 (.bits 32 x)) = t1 at *
      refine PostL.lands (d' := D.mk' (.wend true) v) (path := Paths5.path_entry_849)
        (by simp [code, succ]) Paths5.path_entry_849_ok ?_
      apply Exists.intro; refine ⟨?_, ?_, inv_mk (s := .wend true) _ rfl⟩
      · sc3_pcc [Paths5.path_entry_849, hpc', hflt', h1062', h2535', b32]
      · refine ⟨rfl, rfl, hsub', hacc', startRegs_frame hst (by sc3_fr hfr), ?_⟩
        refine sc3_regs_wend ?_ ?_
        all_goals sc3_rd
        all_goals first
          | rwa [hfr _ (by decide)]
          | simp only [sbSi, sbS, addi, add32, sel16, stg, scmpi, PTX.compare, warpW, sbW, r32,
              i32, sc3_u_beq_s, sc3_tr16_8, sc3_trunc32_idem, gt_iff_lt, Bool.false_eq_true,
              ↓reduceIte]
    · exact PostL.stop (by simp [code, succ, hbw])
  | _ => exact PostL.stop (by simp [code, succ])

/-! ### `uk`: the request-length path 3374..3420 in six segments -/

/-- A local run of `path` from `u` to a clean state at `pc`, registers outside `W` unchanged. -/
private def sc3_Ex (L : Launch) (g : Nat) (path : List (Nat × Instr)) (u : TState) (pc : Nat)
    (W : List Nat) (P : TState → Prop) : Prop :=
  ∃ t', execPath Assumptions.all L g path u = some t' ∧ t'.pc = pc ∧ t'.fault = none ∧
    t'.sub = 0 ∧ t'.acc = [] ∧ (∀ r, r ∉ W → t'.regs r = u.regs r) ∧ P t'

set_option hygiene false in
local macro "sc3_frame" : tactic => `(tactic| (
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Function.update, hr]))

local macro "sc3_val" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
  try simp only [sel, w32, sub32, add32, shrs, shru, andi, scmpi, scmp, r32, i32,
    sc3_trunc32_idem, PTX.compare, gt_iff_lt, ge_iff_le, Bool.false_eq_true, ↓reduceIte,
    Int.ofNat_lt, Nat.cast_inj, BitVec.natCast_eq_ofNat, $ts,*]))

private theorem sc3_uk1 {L : Launch} {g : Nat} {u : TState} {x : BitVec 64}
    (hpc : u.pc = 3374) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1224 : u.regs 1224 = some (w32 x)) :
    sc3_Ex L g (Paths4.path_entry_710.take 10) u 3384
      [2850, 2851, 2852, 2853, 2854, 483, 484, 485, 2855, 2856]
      fun t => t.regs 2856 = some (w32 (ceil128 x)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1224; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_710, execLocalA_core, h1224], rfl, rfl, rfl, rfl,
    by sc3_frame, ?_⟩
  sc3_val [ceil128]
  rfl

private theorem sc3_uk2 {L : Launch} {g : Nat} {u : TState} {x a r : BitVec 64}
    (hpc : u.pc = 3384) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1224 : u.regs 1224 = some (w32 x)) (h1223 : u.regs 1223 = some (w32 a))
    (h7246 : u.regs 7246 = some (w32 r)) :
    sc3_Ex L g ((Paths4.path_entry_710.drop 10).take 4) u 3388 [2857, 2858, 2859, 1225]
      fun t => t.regs 1225 = some (w32 (addi (add32 (add32 (shl r 8) x) a) 256)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1224 h1223 h7246; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_710, execLocalA_core, h1224, h1223, h7246], rfl, rfl,
    rfl, rfl, by sc3_frame, ?_⟩
  sc3_val [addi, shl]

private theorem sc3_uk3 {L : Launch} {g : Nat} {u : TState} {y z : BitVec 64}
    (hpc : u.pc = 3388) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1225 : u.regs 1225 = some (w32 y)) (h2856 : u.regs 2856 = some (w32 z)) :
    sc3_Ex L g ((Paths4.path_entry_710.drop 14).take 11) u 3399
      [2860, 2861, 2862, 2863, 2864, 486, 487, 488, 2865, 2866, 1226]
      fun t => t.regs 1226 = some (w32 (min32 z (ceil128 y))) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1225 h2856; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_710, execLocalA_core, h1225, h2856], rfl, rfl,
    rfl, rfl, by sc3_frame, ?_⟩
  sc3_val [ceil128, min32]
  rfl

private theorem sc3_uk4 {L : Launch} {g : Nat} {u : TState} {x a r s : BitVec 64}
    (hpc : u.pc = 3399) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1224 : u.regs 1224 = some (w32 x)) (h1223 : u.regs 1223 = some (w32 a))
    (h7246 : u.regs 7246 = some (w32 r)) (h2772 : u.regs 2772 = some (w32 s)) :
    sc3_Ex L g ((Paths4.path_entry_710.drop 25).take 6) u 3405
      [2867, 1227, 2868, 2869, 2870, 2871]
      fun t => t.regs 2868 = some (w32 (shl (or32 (shl r 1) s) 7)) ∧
        t.regs 2871 = some (w32 (addi (add32 (add32 (shl (or32 (shl r 1) s) 7) x) a) 128)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1224 h1223 h7246 h2772; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_710, execLocalA_core, h1224, h1223, h7246, h2772],
    rfl, rfl, rfl, rfl, by sc3_frame, ?_⟩
  constructor
  · sc3_val [shl, or32]
  · sc3_val [addi, shl, or32]

private theorem sc3_uk5 {L : Launch} {g : Nat} {u : TState} {y z m : BitVec 64}
    (hpc : u.pc = 3405) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h2871 : u.regs 2871 = some (w32 y)) (h2856 : u.regs 2856 = some (w32 z))
    (h1226 : u.regs 1226 = some (w32 m)) :
    sc3_Ex L g ((Paths4.path_entry_710.drop 31).take 13) u 3418
      [2872, 2873, 2874, 2875, 2876, 489, 490, 491, 2877, 2878, 2879, 2880, 1228]
      fun t => t.regs 1228 = some (w32 (addi (sub32 m (min32 z (ceil128 y))) 10)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h2871 h2856 h1226; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_710, execLocalA_core, h2871, h2856, h1226], rfl, rfl,
    rfl, rfl, by sc3_frame, ?_⟩
  sc3_val [ceil128, min32, addi]
  rfl

private theorem sc3_uk6 {L : Launch} {g : Nat} {u : TState} {b : BitVec 64}
    (hpc : u.pc = 3418) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h2774 : u.regs 2774 = some (w32 b)) :
    sc3_Ex L g (Paths4.path_entry_710.drop 44) u 3420 [2767, 2768]
      fun t => t.regs 2767 = some (.bits 32 (addi b 192)) ∧ t.regs 2768 = some (w32 (i32 1)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h2774; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_710, execLocalA_core, h2774], rfl, rfl,
    rfl, rfl, by sc3_frame, ?_⟩
  constructor
  · sc3_val [addi]
  · sc3_val []

/-- The registers written on the `uk` path. -/
private def sc3_ukW : List Nat :=
  [2850, 2851, 2852, 2853, 2854, 483, 484, 485, 2855, 2856, 2857, 2858, 2859, 1225,
    2860, 2861, 2862, 2863, 2864, 486, 487, 488, 2865, 2866, 1226,
    2867, 1227, 2868, 2869, 2870, 2871,
    2872, 2873, 2874, 2875, 2876, 489, 490, 491, 2877, 2878, 2879, 2880, 1228, 2767, 2768]

private theorem sc3_uk_split : Paths4.path_entry_710 =
    Paths4.path_entry_710.take 10 ++ ((Paths4.path_entry_710.drop 10).take 4 ++
      ((Paths4.path_entry_710.drop 14).take 11 ++ ((Paths4.path_entry_710.drop 25).take 6 ++
        ((Paths4.path_entry_710.drop 31).take 13 ++ Paths4.path_entry_710.drop 44)))) := by
  rfl

/-- The whole `uk` path 3374..3420 from the loaded `ukw = x`. -/
private theorem sc3_uk_run {L : Launch} {g : Nat} {u : TState} {x a r s b : BitVec 64}
    (hpc : u.pc = 3374) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1224 : u.regs 1224 = some (w32 x)) (h1223 : u.regs 1223 = some (w32 a))
    (h7246 : u.regs 7246 = some (w32 r)) (h2772 : u.regs 2772 = some (w32 s))
    (h2774 : u.regs 2774 = some (w32 b)) :
    sc3_Ex L g Paths4.path_entry_710 u 3420 sc3_ukW
      fun t =>
        t.regs 1225 = some (w32 (addi (add32 (add32 (shl r 8) x) a) 256)) ∧
        t.regs 1226 = some (w32 (min32 (ceil128 x)
          (ceil128 (addi (add32 (add32 (shl r 8) x) a) 256)))) ∧
        t.regs 2868 = some (w32 (shl (or32 (shl r 1) s) 7)) ∧
        t.regs 1228 = some (w32 (addi (sub32 (min32 (ceil128 x)
          (ceil128 (addi (add32 (add32 (shl r 8) x) a) 256)))
          (min32 (ceil128 x)
            (ceil128 (addi (add32 (add32 (shl (or32 (shl r 1) s) 7) x) a) 128)))) 10)) ∧
        t.regs 2767 = some (.bits 32 (addi b 192)) ∧ t.regs 2768 = some (w32 (i32 1)) := by
  obtain ⟨t1, e1, p1, f1, s1, a1, fr1, q1⟩ := sc3_uk1 (L := L) (g := g) hpc hf hs ha h1224
  obtain ⟨t2, e2, p2, f2, s2, a2, fr2, q2⟩ := sc3_uk2 (L := L) (g := g) p1 f1 s1 a1
    ((fr1 _ (by decide)).trans h1224) ((fr1 _ (by decide)).trans h1223)
    ((fr1 _ (by decide)).trans h7246)
  obtain ⟨t3, e3, p3, f3, s3, a3, fr3, q3⟩ := sc3_uk3 (L := L) (g := g) p2 f2 s2 a2
    q2 ((fr2 _ (by decide)).trans q1)
  obtain ⟨t4, e4, p4, f4, s4, a4, fr4, q4, q4'⟩ := sc3_uk4 (L := L) (g := g) p3 f3 s3 a3
    ((fr3 _ (by decide)).trans ((fr2 _ (by decide)).trans ((fr1 _ (by decide)).trans h1224)))
    ((fr3 _ (by decide)).trans ((fr2 _ (by decide)).trans ((fr1 _ (by decide)).trans h1223)))
    ((fr3 _ (by decide)).trans ((fr2 _ (by decide)).trans ((fr1 _ (by decide)).trans h7246)))
    ((fr3 _ (by decide)).trans ((fr2 _ (by decide)).trans ((fr1 _ (by decide)).trans h2772)))
  obtain ⟨t5, e5, p5, f5, s5, a5, fr5, q5⟩ := sc3_uk5 (L := L) (g := g) p4 f4 s4 a4 q4'
    ((fr4 _ (by decide)).trans ((fr3 _ (by decide)).trans ((fr2 _ (by decide)).trans q1)))
    ((fr4 _ (by decide)).trans q3)
  obtain ⟨t6, e6, p6, f6, s6, a6, fr6, q6, q6'⟩ := sc3_uk6 (L := L) (g := g) p5 f5 s5 a5
    ((fr5 _ (by decide)).trans ((fr4 _ (by decide)).trans ((fr3 _ (by decide)).trans
      ((fr2 _ (by decide)).trans ((fr1 _ (by decide)).trans h2774)))))
  refine ⟨t6, ?_, p6, f6, s6, a6, ?_, ?_⟩
  · rw [sc3_uk_split]
    exact execPath_append e1 (execPath_append e2 (execPath_append e3 (execPath_append e4
      (execPath_append e5 e6))))
  · intro r hr
    simp only [sc3_ukW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [fr6 r (by simp [hr]), fr5 r (by simp [hr]), fr4 r (by simp [hr]),
      fr3 r (by simp [hr]), fr2 r (by simp [hr]), fr1 r (by simp [hr])]
  · refine ⟨?_, ?_, ?_, ?_, q6, q6'⟩
    · rw [fr6 _ (by decide), fr5 _ (by decide), fr4 _ (by decide), fr3 _ (by decide)]; exact q2
    · rw [fr6 _ (by decide), fr5 _ (by decide), fr4 _ (by decide)]; exact q3
    · rw [fr6 _ (by decide), fr5 _ (by decide)]; exact q4
    · rw [fr6 _ (by decide)]; exact q5

private theorem stepAt_uk {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' .uk v) := by
  refine stepAtL_of_post Shard4.code_load_52 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain ⟨_, bs, rfl, hu⟩ := fires_mem_load_cont rfl rfl rfl rfl rfl rfl hf
  cases hrb : rebuild 3 bs with
  | error f => exact PostL.fault (by simp [code, succ, hrb]) (hu ▸ sc3_afterLoad1_err hrb)
  | ok val =>
    obtain rfl : u = PTX.next (setReg t 1224 val) := hu.trans (sc3_afterLoad1 rfl hsub hacc hrb)
    cases val with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine PostL.lands (d' := D.mk' .wq { v with ukw := x })
          (path := Paths4.path_entry_710) (by simp [code, succ, hrb, word32])
          Paths4.path_entry_710_ok ?_
        obtain ⟨h1, h2, hstg, h3, -, -, -, h7⟩ := hsr
        have h1223 := (h7 rfl).1
        simp only [rS4_eq, rS4b_eq] at h1 h2 h3 h1223
        obtain ⟨-, -, h2772, h2774, -⟩ := id hstg
        simp only [rS4_eq] at h2772 h2774
        have hfr : ∀ r ∈ kStart ++ [1215, 441, 7246, 1223] ++ kStage,
            (PTX.next (setReg t 1224 (.bits 32 x))).regs r = t.regs r := fun r hr =>
          sc3_setReg_ne (by rintro rfl; exact absurd hr (by decide))
        obtain ⟨t2, hex, hpc2, hf2, hs2, ha2, hfr2, q1, q2, q3, q4, q5, q6⟩ :=
          sc3_uk_run (L := L) (g := g) (u := PTX.next (setReg t 1224 (.bits 32 x)))
            (by simp [PTX.next, setReg, hpc, Site.pc]) hflt hsub hacc
            (x := x) (by simp [PTX.next, setReg]) ((hfr 1223 (by simp)).trans h1223)
            ((hfr 7246 (by simp)).trans h3) ((hfr 2772 (by simp [kStage])).trans h2772)
            ((hfr 2774 (by simp [kStage])).trans h2774)
        have hdis : ∀ r ∈ kStart ++ [1215, 441, 7246, 1223, 1224] ++ kStage, r ∉ sc3_ukW := by
          decide +kernel
        have hk : ∀ r ∈ kStart ++ [1215, 441, 7246, 1223] ++ kStage,
            t2.regs r = t.regs r := fun r hr =>
          (hfr2 r (hdis r (sc3_sub (by decide +kernel) r hr))).trans (hfr r hr)
        have h1224 : t2.regs 1224 = some (w32 x) :=
          (hfr2 1224 (hdis 1224 (by simp))).trans (by simp [PTX.next, setReg])
        refine ⟨t2, hex, ⟨hpc2, hf2, hs2, ha2, startRegs_frame hst (fun r hr => hk r
          (by simp [hr])), ?_⟩, inv_mk (s := .wq) _ rfl⟩
        refine ⟨?_, ?_, stageRegs_frame hstg (fun r hr => hk r (by simp [hr])), ?_⟩
        · simp only [rS4_eq]; rw [hk 1215 (by simp)]; exact h1
        · simp only [rS4_eq]; rw [hk 441 (by simp)]; exact h2
        unfold TileRegs
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => absurd h (by simp [Site.pc]),
          fun h => absurd h (by simp [Site.pc]), fun h => absurd h (by simp [Site.pc]),
          fun h => absurd h (by simp [Site.pc]), fun h => absurd h (by simp [Site.pc]),
          fun h => absurd h (by simp [Site.pc])⟩ <;> simp only [rS4b_eq]
        · rw [hk 1223 (by simp)]; exact h1223
        · exact h1224
        · exact q1
        · exact q2
        · exact q4
        · exact q3
        · exact q5
        · exact q6
      · exact PostL.stop (by simp [code, succ, hrb, word32, hbw])
    | _ => exact PostL.stop (by simp [code, succ, hrb, word32])

private theorem sc4_upd {l : List Nat} {x : Nat} {regs : Nat → Option Value} {val : Option Value}
    (hx : l.contains x = false) : ∀ r ∈ l, Function.update regs x val r = regs r := by
  intro r hr
  have hne : r ≠ x := by
    rintro rfl; rw [List.contains_iff_mem.mpr hr] at hx; cases hx
  simp [Function.update, hne]

private theorem sc4_fr_first {p : Params} {L : Launch} {g pc pc' : Nat} {v : V} {t t' : TState}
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

private theorem sc4_fr_bias {p : Params} {L : Launch} {g pc pc' : Nat} {v : V} {t t' : TState}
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

private theorem sc4_fr_plain {p : Params} {L : Launch} {g pc pc' : Nat} {v : V} {t t' : TState}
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

private theorem sc4_fr_end {L : Launch} {g : Nat} {v : V} {t t' : TState}
    (h : t.regs (dstAt 5022) = some (w32 v.ppar) ∧ t.regs (dstAt 7737) = some (sbSi L g 192))
    (heq : ∀ r ∈ [7258, 5864], t'.regs r = t.regs r) :
    t'.regs (dstAt 5022) = some (w32 v.ppar) ∧ t'.regs (dstAt 7737) = some (sbSi L g 192) := by
  rcases h with ⟨h1, h2⟩
  simp only [rS4c_eq, rS5_eq] at h1 h2 ⊢
  exact ⟨(heq _ (by simp)).trans h1, (heq _ (by simp)).trans h2⟩

private theorem sc4_bias_upd {p : Params} {L : Launch} {g pc : Nat} {v : V} {t t' : TState}
    (h : t.regs (dstAt 3104) = some (w32 (laneW L g)) ∧
      t.regs (dstAt 3117) = some (.pred (skipFirst p L g)) ∧
      t.regs (dstAt 3282) = some (w32 (nbW L g)) ∧
      t.regs (dstAt 3398) = some (w32 (r166 p L g v)) ∧
      t.regs (dstAt 3423) = some (w32 (r169 p L g v)) ∧ BiasRegs p L g v pc t)
    (hgap : ∀ d ∈ [5180, 5270, 5277, 5535, 5681, 6307, 6531, 6551, 6557], d < 5189 → d < pc)
    (heq : ∀ r ∈ kBiasAll, r ≠ 4170 → t'.regs r = t.regs r)
    (h4170 : t'.regs 4170 = some (w32 (bAddr0 L g))) :
    t'.regs (dstAt 3104) = some (w32 (laneW L g)) ∧
      t'.regs (dstAt 3117) = some (.pred (skipFirst p L g)) ∧
      t'.regs (dstAt 3282) = some (w32 (nbW L g)) ∧
      t'.regs (dstAt 3398) = some (w32 (r166 p L g v)) ∧
      t'.regs (dstAt 3423) = some (w32 (r169 p L g v)) ∧ BiasRegs p L g v 5189 t' := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  rcases h6 with ⟨h0, h1', h2', h3', h4', h5', h6', h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, -, h22, h23, h24, h25, h26, h27, h28, h29⟩
  have hg := fun d hd hlt => hgap d hd hlt
  simp only [BiasRegs, rS4_eq, rS4b_eq, rS4c_eq, rS5_eq] at *
  have e : ∀ r ∈ kBiasAll, r ≠ 4170 → t'.regs r = t.regs r := heq
  refine ⟨(e _ (by simp [kBiasAll]) (by decide)).trans h1,
    (e _ (by simp [kBiasAll]) (by decide)).trans h2,
    (e _ (by simp [kBiasAll]) (by decide)).trans h3,
    (e _ (by simp [kBiasAll]) (by decide)).trans h4,
    (e _ (by simp [kBiasAll]) (by decide)).trans h5,
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h0,
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h1',
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h2',
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h3',
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h4',
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h5',
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h6',
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h7,
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h8,
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h9,
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h10,
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h11,
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h12,
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h13,
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h14,
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h15,
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h16,
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h17,
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h18, fun i => ?_,
    fun hlt => (e _ (by simp [kBiasAll, kBias]) (by decide)).trans (h20 (hg 5180 (by simp) hlt)),
    fun _ => h4170,
    fun hlt => absurd hlt (by decide), fun hlt => absurd hlt (by decide),
    fun hlt => absurd hlt (by decide), fun hlt => absurd hlt (by decide),
    fun hlt => absurd hlt (by decide), fun hlt => absurd hlt (by decide),
    fun hlt => absurd hlt (by decide), fun hlt => absurd hlt (by decide)⟩
  have hi := h19 i
  rw [rBiasAddr2_eq] at hi ⊢
  have hm : 3982 + 4 * i.val ∈ kBiasAll := by
    simp [kBiasAll, kBias, List.mem_map, List.mem_range]
  exact (e _ hm (by omega)).trans hi

private theorem stepAt_ws {p : Params} {L : Launch} {g : Nat} (r : Rd) (v : V) :
    StepAtL (code p L g) (D.mk' (.ws r) v) := by
  cases r
  · refine stepAt_of_tau Shard4.code_mbarWait_34 rfl rfl fun {t e u} hat _ hf => ?_
    obtain ⟨_, _, ok, _, _, rfl, rfl⟩ := fires_mbarWait_cont hf
    rcases t with ⟨pc0, regs, cf, sub0, acc0, f0⟩
    rcases hat with ⟨rfl, rfl, rfl, rfl, hst, hsr⟩
    have heq := sc4_upd (l := kFirstAll) (x := 9751) (regs := regs) (val := some (.pred ok))
      (by decide)
    refine stepTo rfl ?_
    cases ok
    · refine run_then Paths4.path_entry_714_ok
        (by pcc_sm [Paths4.path_entry_714, execLocalA_core]) ?_
      refine run_good Paths4.path_entry_715_ok ⟨_, by pcc_sm [Paths4.path_entry_715,
        execLocalA_core], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      exact ⟨rfl, rfl, rfl, rfl,
        startRegs_frame hst (fun r hr => heq r (by simp [kFirstAll, hr])),
        sc4_fr_first hsr (fun _ _ h => h) heq⟩
    · refine run_good Paths4.path_entry_714_ok ⟨_, by pcc_sm [Paths4.path_entry_714,
        execLocalA_core], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      show AtD p L g (D.mk' (.sld .first 0) v) _
      exact ⟨rfl, rfl, rfl, rfl,
        startRegs_frame hst (fun r hr => heq r (by simp [kFirstAll, hr])),
        sc4_fr_first hsr (by dsimp only [D.mk']; decide) heq⟩
  · refine stepAt_of_tau Shard4.code_mbarWait_37 rfl rfl fun {t e u} hat _ hf => ?_
    obtain ⟨_, _, ok, _, _, rfl, rfl⟩ := fires_mbarWait_cont hf
    rcases t with ⟨pc0, regs, cf, sub0, acc0, f0⟩
    rcases hat with ⟨rfl, rfl, rfl, rfl, hst, hsr⟩
    have heq := sc4_upd (l := kBiasAll) (x := 9754) (regs := regs) (val := some (.pred ok))
      (by decide)
    refine stepTo rfl ?_
    cases ok
    · refine run_then Paths4.path_entry_755_ok
        (by pcc_sm [Paths4.path_entry_755, execLocalA_core]) ?_
      refine run_good Paths4.path_entry_756_ok ⟨_, by pcc_sm [Paths4.path_entry_756,
        execLocalA_core], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      exact ⟨rfl, rfl, rfl, rfl,
        startRegs_frame hst (fun r hr => heq r (by simp [kBiasAll, hr])),
        sc4_fr_bias hsr (fun _ _ h => h) heq⟩
    · refine run_good Paths4.path_entry_755_ok ⟨_, by pcc_sm [Paths4.path_entry_755,
        execLocalA_core], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      show AtD p L g (D.mk' (.sld .bias 0) v) _
      exact ⟨rfl, rfl, rfl, rfl,
        startRegs_frame hst (fun r hr => heq r (by simp [kBiasAll, hr])),
        sc4_fr_bias hsr (by dsimp only [D.mk']; decide) heq⟩
  · refine stepAt_of_tau Shard5.code_mbarWait_40 rfl rfl fun {t e u} hat _ hf => ?_
    obtain ⟨_, _, ok, _, _, rfl, rfl⟩ := fires_mbarWait_cont hf
    rcases t with ⟨pc0, regs, cf, sub0, acc0, f0⟩
    rcases hat with ⟨rfl, rfl, rfl, rfl, hst, hsr⟩
    have heq := sc4_upd (l := kPlainAll) (x := 9821) (regs := regs) (val := some (.pred ok))
      (by decide)
    refine stepTo rfl ?_
    cases ok
    · refine run_then Paths5.path_entry_801_ok
        (by pcc_sm [Paths5.path_entry_801, execLocalA_core]) ?_
      refine run_good Paths5.path_entry_802_ok ⟨_, by pcc_sm [Paths5.path_entry_802,
        execLocalA_core], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      exact ⟨rfl, rfl, rfl, rfl,
        startRegs_frame hst (fun r hr => heq r (by simp [kPlainAll, hr])),
        sc4_fr_plain hsr (fun _ _ h => h) heq⟩
    · refine run_good Paths5.path_entry_801_ok ⟨_, by pcc_sm [Paths5.path_entry_801,
        execLocalA_core], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      show AtD p L g (D.mk' (.sld .plain 0) v) _
      exact ⟨rfl, rfl, rfl, rfl,
        startRegs_frame hst (fun r hr => heq r (by simp [kPlainAll, hr])),
        sc4_fr_plain hsr (by dsimp only [D.mk']; decide) heq⟩

private theorem stepAt_wb {p : Params} {L : Launch} {g : Nat} (b : Bool) (v : V) :
    StepAtL (code p L g) (D.mk' (.wb b) v) := by
  cases b
  · refine stepAt_of_tau Shard4.code_mbarWait_35 rfl rfl fun {t e u} hat _ hf => ?_
    obtain ⟨_, _, ok, _, _, rfl, rfl⟩ := fires_mbarWait_cont hf
    rcases t with ⟨pc0, regs, cf, sub0, acc0, f0⟩
    rcases hat with ⟨rfl, rfl, rfl, rfl, hst, hsr⟩
    have heq := sc4_upd (l := kFirstAll) (x := 9752) (regs := regs) (val := some (.pred ok))
      (by decide)
    refine stepTo rfl ?_
    cases ok
    · refine run_then Paths4.path_entry_720_ok
        (by pcc_sm [Paths4.path_entry_720, execLocalA_core]) ?_
      refine run_good Paths4.path_entry_721_ok ⟨_, by pcc_sm [Paths4.path_entry_721,
        execLocalA_core], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      exact ⟨rfl, rfl, rfl, rfl,
        startRegs_frame hst (fun r hr => heq r (by simp [kFirstAll, hr])),
        sc4_fr_first hsr (fun _ _ h => h) heq⟩
    · refine run_good Paths4.path_entry_720_ok ⟨_, by pcc_sm [Paths4.path_entry_720,
        execLocalA_core], ?_, inv_mk _ rfl⟩
      show AtD p L g (D.mk' (.bld false 0) v) _
      exact ⟨rfl, rfl, rfl, rfl,
        startRegs_frame hst (fun r hr => heq r (by simp [kFirstAll, hr])),
        sc4_fr_first hsr (by dsimp only [D.mk']; decide) heq⟩
  · refine stepAt_of_tau Shard4.code_mbarWait_38 rfl rfl fun {t e u} hat _ hf => ?_
    obtain ⟨_, _, ok, _, _, rfl, rfl⟩ := fires_mbarWait_cont hf
    rcases t with ⟨pc0, regs, cf, sub0, acc0, f0⟩
    rcases hat with ⟨rfl, rfl, rfl, rfl, hst, hsr⟩
    refine stepTo rfl ?_
    cases ok
    · have heq := sc4_upd (l := kBiasAll) (x := 9755) (regs := regs)
        (val := some (.pred false)) (by decide)
      refine run_then Paths4.path_entry_761_ok
        (by pcc_sm [Paths4.path_entry_761, execLocalA_core]) ?_
      refine run_good Paths4.path_entry_762_ok ⟨_, by pcc_sm [Paths4.path_entry_762,
        execLocalA_core], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      exact ⟨rfl, rfl, rfl, rfl,
        startRegs_frame hst (fun r hr => heq r (by simp [kBiasAll, hr])),
        sc4_fr_bias hsr (fun _ _ h => h) heq⟩
    · have hbi := hsr.2.2.2.2.2
      have h3976 : regs 3976 = some (w32 (rowSb L g)) := by
        simpa [rS4c_eq] using hbi.2.2.2.2.2.2.2.2.2.1
      have h3977 : regs 3977 = some (w32 (bOff L g)) := by
        simpa [rS4c_eq] using hbi.2.2.2.2.2.2.2.2.2.2.1
      refine run_then Paths4.path_entry_761_ok
        (by pcc_sm [Paths4.path_entry_761, execLocalA_core]) ?_
      refine run_good Paths4.path_entry_763_ok ⟨_, by pcc_sm [Paths4.path_entry_763,
        execLocalA_core, h3976, h3977], ?_, inv_mk _ rfl⟩
      show AtD p L g (D.mk' (.bld true 0) v) _
      have hk : ∀ r ∈ kBiasAll, r ≠ 4170 → r ≠ 9755 ∧ r ≠ 4166 ∧ r ≠ 4167 ∧ r ≠ 4168 ∧
          r ≠ 4169 := by decide
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (fun r hr => by
          have := hk r (by simp [kBiasAll, hr]) (by simp [kStart] at hr; omega)
          simp [Function.update, this, show r ≠ 4170 by simp [kStart] at hr; omega]), ?_⟩
      refine sc4_bias_upd hsr (by dsimp only [D.mk']; decide) (fun r hr hne => by
          have := hk r hr hne
          simp [Function.update, this, hne]) ?_
      simp only [Function.update_self, bAddr0, swz, addi, add32, xor32, andi, shru, rowSb, r32,
        i32, w32, truncBits_idem]

private theorem stepAt_wend {p : Params} {L : Launch} {g : Nat} (l : Bool) (v : V) :
    StepAtL (code p L g) (D.mk' (.wend l) v) := by
  refine stepAt_of_tau Shard5.code_mbarWait_42 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨_, _, ok, _, _, rfl, rfl⟩ := fires_mbarWait_cont hf
  rcases t with ⟨pc0, regs, cf, sub0, acc0, f0⟩
  rcases hat with ⟨rfl, rfl, rfl, rfl, hst, hsr⟩
  have heq := sc4_upd (l := kStart ++ [7258, 5864]) (x := 9887) (regs := regs)
    (val := some (.pred ok)) (by decide)
  refine stepTo rfl ?_
  cases ok
  · refine run_then Paths5.path_entry_850_ok
      (by pcc_sm [Paths5.path_entry_850, execLocalA_core]) ?_
    refine run_good Paths5.path_entry_851_ok ⟨_, by pcc_sm [Paths5.path_entry_851,
      execLocalA_core], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
    exact ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (fun r hr => heq r (by simp [hr])),
      sc4_fr_end hsr (fun r hr => heq r (by simp at hr ⊢; omega))⟩
  · refine run_good Paths5.path_entry_850_ok ⟨_, by pcc_sm [Paths5.path_entry_850,
      execLocalA_core], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
    exact ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (fun r hr => heq r (by simp [hr])),
      sc4_fr_end hsr (fun r hr => heq r (by simp at hr ⊢; omega))⟩

private theorem stepAt_wq {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' .wq v) := by
  refine stepAt_of_tau Shard4.code_mbarWait_33 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨_, _, ok, _, _, rfl, rfl⟩ := fires_mbarWait_cont hf
  rcases t with ⟨pc0, regs, cf, sub0, acc0, f0⟩
  rcases hat with ⟨rfl, rfl, rfl, rfl, hst, hsr⟩
  cases ok
  · refine stepTo rfl ?_
    refine run_then Paths4.path_entry_711_ok
      (by pcc_sm [Paths4.path_entry_711, execLocalA_core]) ?_
    refine run_good Paths4.path_entry_712_ok ⟨_, by pcc_sm [Paths4.path_entry_712,
      execLocalA_core], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
    have heq := sc4_upd (l := kFirstAll) (x := 9750) (regs := regs) (val := some (.pred false))
      (by decide)
    exact ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (fun r hr => heq r (by simp [kFirstAll, hr])),
      sc4_fr_first hsr (fun _ _ h => h) heq⟩
  · refine stepTo rfl ?_
    have h1226 := hsr.2.2.2.2.2.2.1
    simp only [rS4b_eq] at h1226
    refine run_then Paths4.path_entry_711_ok
      (by pcc_sm [Paths4.path_entry_711, execLocalA_core]) ?_
    refine run_good Paths4.path_entry_713_ok ⟨_, by pcc_sm [Paths4.path_entry_713,
      execLocalA_core, h1226], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
    have hne : ∀ r, r ≠ 9750 → r ≠ 1229 → r ≠ 2770 →
        Function.update (Function.update (Function.update regs 9750 (some (Value.pred true))) 1229
          (some (Value.bits 32 (truncBits 32 (truncBits 32 (r166 p L g v) +
            truncBits 32 (BitVec.ofInt 64 (-1))))))) 2770
          (some (Value.bits 32 (truncBits 32 (BitVec.ofInt 64 0)))) r = regs r := by
      intro r h0 h1 h2
      simp only [Function.update, h0, h1, h2, dite_false]
    have hk : ∀ r ∈ kStart ++ kStage, r ≠ 9750 ∧ r ≠ 1229 ∧ r ≠ 2770 := by decide
    show AtD p L g (D.mk' (.ws .first) v) _
    rcases hsr with ⟨h1, h2, hstg, hti⟩
    rcases hti with ⟨h0, h1', h2', h3, h4, h5, h6, h7, -, h9, h10, h11, h12, h13⟩
    refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (fun r hr => by
      have := hk r (by simp [hr]); exact hne r this.1 this.2.1 this.2.2), ?_⟩
    simp only [rS4_eq, rS4b_eq] at h1 h2 h0 h1' h2' h3 h4 h5 h6 h7
    refine ⟨by rw [rS4_eq.1]; exact (hne _ (by decide) (by decide) (by decide)).trans h1,
      by rw [rS4_eq.2.1]; exact (hne _ (by decide) (by decide) (by decide)).trans h2,
      stageRegs_frame hstg (fun r hr => by
        have := hk r (by simp [hr]); exact hne r this.1 this.2.1 this.2.2), ?_⟩
    simp only [TileRegs, rS4b_eq] at *
    refine ⟨(hne _ (by decide) (by decide) (by decide)).trans h0,
      (hne _ (by decide) (by decide) (by decide)).trans h1',
      (hne _ (by decide) (by decide) (by decide)).trans h2',
      (hne _ (by decide) (by decide) (by decide)).trans h3,
      (hne _ (by decide) (by decide) (by decide)).trans h4,
      (hne _ (by decide) (by decide) (by decide)).trans h5,
      (hne _ (by decide) (by decide) (by decide)).trans h6,
      (hne _ (by decide) (by decide) (by decide)).trans h7,
      fun _ => ⟨by simp [Function.update]; rfl, by simp [Function.update]; rfl⟩,
      fun hlt => absurd hlt (by decide), fun hlt => absurd hlt (by decide),
      fun hlt => absurd hlt (by decide), fun hlt => absurd hlt (by decide),
      fun hlt => absurd hlt (by decide)⟩

private theorem stepAt_barEnd {p : Params} {L : Launch} {g : Nat} (hw : g % L.block / 32 < 8)
    (l : Bool) (v : V) : StepAtL (code p L g) (D.mk' (.barEnd l) v) := by
  refine stepAt_of_tau Shard5.code_bar_13 rfl rfl fun {t e u} hat _ hf => ?_
  obtain rfl := fires_barArrive_cont hf
  rcases t with ⟨pc0, regs, cf, sub0, acc0, f0⟩
  rcases hat with ⟨rfl, rfl, rfl, rfl, hst, hsr⟩
  refine stepTo rfl ?_
  have h1062 : regs 1062 = some (b32 (g % L.block / 32)) := by simpa [rStart_eq] using hst.1
  have hk : ∀ r ∈ kStart ++ [7258, 5864], r ≠ 5867 ∧ r ≠ 681 := by decide
  generalize g % L.block / 32 = w at hw h1062
  interval_cases w <;>
  exact run_good Paths5.path_entry_852_ok ⟨_,
    by pcc_sm [Paths5.path_entry_852, execLocalA_core, h1062],
    ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (fun r hr => by
        have := hk r (by simp [hr]); simp [Function.update, this]),
      sc4_fr_end hsr (fun r hr => by
        have := hk r (by simp at hr ⊢; omega); simp [Function.update, this])⟩,
    .inl ⟨rfl, rfl, rfl⟩⟩


/-! ### `pwend`: round-end paths -/

/-- A local run of `path` from `u` to a clean state at `pc`, registers outside `W` unchanged. -/
private def sc4_Ex (L : Launch) (g : Nat) (path : List (Nat × Instr)) (u : TState) (pc : Nat)
    (W : List Nat) (P : TState → Prop) : Prop :=
  ∃ t', execPath Assumptions.all L g path u = some t' ∧ t'.pc = pc ∧ t'.fault = none ∧
    t'.sub = 0 ∧ t'.acc = [] ∧ (∀ r, r ∉ W → t'.regs r = u.regs r) ∧ P t'

set_option hygiene false in
local macro "sc4_frame" : tactic => `(tactic| (
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Function.update, hr]))

private theorem sc4_trunc32_idem (x : BitVec 64) :
    truncBits 32 (truncBits 32 x) = truncBits 32 x := by
  simp [truncBits]

local macro "sc4_val" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
  try simp only [sel, w32, sub32, add32, shrs, shru, andi, scmpi, scmp, r32, i32,
    sc4_trunc32_idem, PTX.compare, gt_iff_lt, ge_iff_le, Bool.false_eq_true, ↓reduceIte,
    Int.ofNat_lt, Nat.cast_inj, BitVec.natCast_eq_ofNat, $ts,*]))

private theorem sc4_u_beq_s : (some IType.u == some IType.s) = false := rfl
private theorem sc4_tr16_8 : (truncBits 16 (BitVec.ofInt 64 8)).toNat = 8 := by decide
private theorem sc4_min_beq : (IntOp.min false == IntOp.max false) = false := rfl

private theorem sc4_b1 {L : Launch} {g : Nat} {u : TState}
    (hpc : u.pc = 5032) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1062 : u.regs 1062 = some (b32 (g % L.block / 32)))
    (h2535 : u.regs 2535 = some (b32 L.sharedBase)) :
    sc4_Ex L g (Paths4.path_entry_754.take 14) u 5046
      [631, 3966, 3967, 3968, 3969, 3970, 3971, 3972, 3973, 3974, 3975, 3976, 3977, 3978]
      fun t => t.regs 631 = some (.pred (stg L g)) ∧ t.regs 3967 = some (w32 (tidW L g)) ∧
        t.regs 3970 = some (w32 (tmS L g)) ∧ t.regs 3971 = some (w32 (ori (tmS L g) 96)) ∧
        t.regs 3972 = some (w32 (ori (tmS L g) 32)) ∧
        t.regs 3973 = some (w32 (ori (tmS L g) 64)) ∧
        t.regs 3976 = some (w32 (rowSb L g)) ∧ t.regs 3977 = some (w32 (bOff L g)) ∧
        t.regs 3978 = some (w32 (add32 (rowSb L g) (bOff L g))) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1062 h2535; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_754, execLocalA_core, h1062, h2535], rfl, rfl, rfl,
    rfl, by sc4_frame, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals sc4_val [tmS, ori, or32, shl, rowSb, bOff, tidW, stg, warpW]

private theorem sc4_b2 {L : Launch} {g : Nat} {u : TState}
    (hpc : u.pc = 5046) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h3978 : u.regs 3978 = some (w32 (add32 (rowSb L g) (bOff L g)))) :
    sc4_Ex L g ((Paths4.path_entry_754.drop 14).take 16) u 5062
      [3979, 3980, 3981, 3982, 3983, 3984, 3985, 3986,
        3987, 3988, 3989, 3990, 3991, 3992, 3993, 3994]
      fun t => t.regs 3982 = some (w32 (bAddr L g 183408)) ∧
        t.regs 3986 = some (w32 (bAddr L g 183392)) ∧
        t.regs 3990 = some (w32 (bAddr L g 183376)) ∧
        t.regs 3994 = some (w32 (bAddr L g 183360)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h3978; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_754, execLocalA_core, h3978], rfl, rfl, rfl,
    rfl, by sc4_frame, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals sc4_val [bAddr, swz, xor32, addi]

private theorem sc4_b3 {L : Launch} {g : Nat} {u : TState}
    (hpc : u.pc = 5062) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h3978 : u.regs 3978 = some (w32 (add32 (rowSb L g) (bOff L g)))) :
    sc4_Ex L g ((Paths4.path_entry_754.drop 30).take 16) u 5078
      [3995, 3996, 3997, 3998, 3999, 4000, 4001, 4002,
        4003, 4004, 4005, 4006, 4007, 4008, 4009, 4010]
      fun t => t.regs 3998 = some (w32 (bAddr L g 183344)) ∧
        t.regs 4002 = some (w32 (bAddr L g 183328)) ∧
        t.regs 4006 = some (w32 (bAddr L g 183312)) ∧
        t.regs 4010 = some (w32 (bAddr L g 167024)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h3978; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_754, execLocalA_core, h3978], rfl, rfl, rfl,
    rfl, by sc4_frame, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals sc4_val [bAddr, swz, xor32, addi]

private theorem sc4_b4 {L : Launch} {g : Nat} {u : TState}
    (hpc : u.pc = 5078) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h3978 : u.regs 3978 = some (w32 (add32 (rowSb L g) (bOff L g)))) :
    sc4_Ex L g ((Paths4.path_entry_754.drop 46).take 16) u 5094
      [4011, 4012, 4013, 4014, 4015, 4016, 4017, 4018,
        4019, 4020, 4021, 4022, 4023, 4024, 4025, 4026]
      fun t => t.regs 4014 = some (w32 (bAddr L g 167008)) ∧
        t.regs 4018 = some (w32 (bAddr L g 166992)) ∧
        t.regs 4022 = some (w32 (bAddr L g 166976)) ∧
        t.regs 4026 = some (w32 (bAddr L g 166960)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h3978; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_754, execLocalA_core, h3978], rfl, rfl, rfl,
    rfl, by sc4_frame, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals sc4_val [bAddr, swz, xor32, addi]

private theorem sc4_b5 {L : Launch} {g : Nat} {u : TState}
    (hpc : u.pc = 5094) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h3978 : u.regs 3978 = some (w32 (add32 (rowSb L g) (bOff L g)))) :
    sc4_Ex L g ((Paths4.path_entry_754.drop 62).take 8) u 5102
      [4027, 4028, 4029, 4030, 4031, 4032, 4033, 4034]
      fun t => t.regs 4030 = some (w32 (bAddr L g 166944)) ∧
        t.regs 4034 = some (w32 (bAddr L g 166928)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h3978; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_754, execLocalA_core, h3978], rfl, rfl, rfl,
    rfl, by sc4_frame, ?_⟩
  refine ⟨?_, ?_⟩
  all_goals sc4_val [bAddr, swz, xor32, addi]

private theorem sc4_b6 {L : Launch} {g : Nat} {u : TState} {b : BitVec 64}
    (hpc : u.pc = 5102) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h3967 : u.regs 3967 = some (w32 (tidW L g))) (h631 : u.regs 631 = some (.pred (stg L g)))
    (h2535 : u.regs 2535 = some (b32 L.sharedBase)) (h7249 : u.regs 7249 = some (w32 b)) :
    sc4_Ex L g (Paths4.path_entry_754.drop 70) u 5109 [4035, 632, 7249, 1050, 4036, 4037, 3964]
      fun t => t.regs 632 = some (.pred (scmpi .ne .b (andi (tidW L g) 31) 0)) ∧
        t.regs 7249 = some (w32 (addi b (-1))) ∧ t.regs 4037 = some (w32 (sbS L g)) ∧
        t.regs 3964 = some (sbSi L g 80) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h3967 h631 h2535 h7249; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_754, execLocalA_core, h3967, h631, h2535, h7249], rfl,
    rfl, rfl, rfl, by sc4_frame, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals sc4_val [sbS, sbSi, sel16, addi]
  all_goals rfl

private theorem sc4_sub {l1 l2 : List Nat} (h : l1.all (fun r => l2.contains r) = true) :
    l1 ⊆ l2 := fun r hr => by
  have := List.all_eq_true.mp h r hr
  simpa using this

private theorem sc4_b_split : Paths4.path_entry_754 =
    Paths4.path_entry_754.take 14 ++ ((Paths4.path_entry_754.drop 14).take 16 ++
      ((Paths4.path_entry_754.drop 30).take 16 ++ ((Paths4.path_entry_754.drop 46).take 16 ++
        ((Paths4.path_entry_754.drop 62).take 8 ++ Paths4.path_entry_754.drop 70)))) := by
  rfl

/-- The registers written on the bias-round setup path 5032..5108. -/
private def sc4_bW : List Nat :=
  [631, 3966, 3967, 3968, 3969, 3970, 3971, 3972, 3973, 3974, 3975, 3976, 3977, 3978] ++
    (List.range 56).map (3979 + ·) ++ [4035, 632, 7249, 1050, 4036, 4037, 3964]

/-- The bias-round setup path 5032..5108 (to `ws .bias` at 5109). -/
private theorem sc4_bias_run {L : Launch} {g : Nat} {u : TState} {b : BitVec 64}
    (hpc : u.pc = 5032) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1062 : u.regs 1062 = some (b32 (g % L.block / 32)))
    (h2535 : u.regs 2535 = some (b32 L.sharedBase)) (h7249 : u.regs 7249 = some (w32 b)) :
    sc4_Ex L g Paths4.path_entry_754 u 5109 sc4_bW
      fun t => t.regs 631 = some (.pred (stg L g)) ∧
        t.regs 632 = some (.pred (scmpi .ne .b (andi (tidW L g) 31) 0)) ∧
        t.regs 3964 = some (sbSi L g 80) ∧
        t.regs 3970 = some (w32 (tmS L g)) ∧ t.regs 3971 = some (w32 (ori (tmS L g) 96)) ∧
        t.regs 3972 = some (w32 (ori (tmS L g) 32)) ∧
        t.regs 3973 = some (w32 (ori (tmS L g) 64)) ∧
        t.regs 3976 = some (w32 (rowSb L g)) ∧ t.regs 3977 = some (w32 (bOff L g)) ∧
        t.regs 4037 = some (w32 (sbS L g)) ∧ t.regs 7249 = some (w32 (addi b (-1))) ∧
        ∀ i : Fin 14,
          t.regs (3982 + 4 * i.val) = some (w32 (bAddr L g (bOffs.getD i.val 0))) := by
  obtain ⟨t1, e1, p1, f1, s1, a1, fr1, q1⟩ := sc4_b1 hpc hf hs ha h1062 h2535
  obtain ⟨c631, c3967, c3970, c3971, c3972, c3973, c3976, c3977, c3978⟩ := q1
  obtain ⟨t2, e2, p2, f2, s2, a2, fr2, q2⟩ := sc4_b2 p1 f1 s1 a1 c3978
  obtain ⟨t3, e3, p3, f3, s3, a3, fr3, q3⟩ := sc4_b3 p2 f2 s2 a2
    ((fr2 _ (by decide)).trans c3978)
  obtain ⟨t4, e4, p4, f4, s4, a4, fr4, q4⟩ := sc4_b4 p3 f3 s3 a3
    ((fr3 _ (by decide)).trans ((fr2 _ (by decide)).trans c3978))
  obtain ⟨t5, e5, p5, f5, s5, a5, fr5, q5⟩ := sc4_b5 p4 f4 s4 a4
    ((fr4 _ (by decide)).trans ((fr3 _ (by decide)).trans ((fr2 _ (by decide)).trans c3978)))
  have k5 : ∀ r, r ∈ [3967, 631, 2535, 7249, 3970, 3971, 3972, 3973, 3976, 3977] →
      t5.regs r = t1.regs r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [fr5 r (by rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide),
      fr4 r (by rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide),
      fr3 r (by rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide),
      fr2 r (by rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide)]
  obtain ⟨t6, e6, p6, f6, s6, a6, fr6, q6⟩ := sc4_b6 p5 f5 s5 a5
    ((k5 3967 (by simp)).trans c3967) ((k5 631 (by simp)).trans c631)
    ((k5 2535 (by simp)).trans ((fr1 _ (by decide)).trans h2535))
    ((k5 7249 (by simp)).trans ((fr1 _ (by decide)).trans h7249))
  obtain ⟨d632, d7249, d4037, d3964⟩ := q6
  refine ⟨t6, ?_, p6, f6, s6, a6, ?_, ?_⟩
  · rw [sc4_b_split]
    exact execPath_append e1 (execPath_append e2 (execPath_append e3 (execPath_append e4
      (execPath_append e5 e6))))
  · intro r hr
    have hn : ∀ l, l ⊆ sc4_bW → r ∉ l := fun l hl h => hr (hl h)
    rw [fr6 r (hn _ (sc4_sub (by decide +kernel))), fr5 r (hn _ (sc4_sub (by decide +kernel))),
      fr4 r (hn _ (sc4_sub (by decide +kernel))), fr3 r (hn _ (sc4_sub (by decide +kernel))),
      fr2 r (hn _ (sc4_sub (by decide +kernel))), fr1 r (hn _ (sc4_sub (by decide +kernel)))]
  · have k6 : ∀ r, r ∉ [4035, 632, 7249, 1050, 4036, 4037, 3964] → t6.regs r = t5.regs r :=
      fr6
    refine ⟨(k6 _ (by decide)).trans ((k5 631 (by simp)).trans c631), d632, d3964,
      (k6 _ (by decide)).trans ((k5 3970 (by simp)).trans c3970),
      (k6 _ (by decide)).trans ((k5 3971 (by simp)).trans c3971),
      (k6 _ (by decide)).trans ((k5 3972 (by simp)).trans c3972),
      (k6 _ (by decide)).trans ((k5 3973 (by simp)).trans c3973),
      (k6 _ (by decide)).trans ((k5 3976 (by simp)).trans c3976),
      (k6 _ (by decide)).trans ((k5 3977 (by simp)).trans c3977), d4037, d7249, fun i => ?_⟩
    obtain ⟨b0, b1, b2, b3⟩ := q2
    obtain ⟨b4, b5, b6, b7⟩ := q3
    obtain ⟨b8, b9, b10, b11⟩ := q4
    obtain ⟨b12, b13⟩ := q5
    fin_cases i <;> simp only [bOffs, List.getD_cons_succ,
      List.getD_cons_zero] <;> rw [k6 _ (by decide)]
    · rw [fr5 _ (by decide), fr4 _ (by decide), fr3 _ (by decide)]; exact b0
    · rw [fr5 _ (by decide), fr4 _ (by decide), fr3 _ (by decide)]; exact b1
    · rw [fr5 _ (by decide), fr4 _ (by decide), fr3 _ (by decide)]; exact b2
    · rw [fr5 _ (by decide), fr4 _ (by decide), fr3 _ (by decide)]; exact b3
    · rw [fr5 _ (by decide), fr4 _ (by decide)]; exact b4
    · rw [fr5 _ (by decide), fr4 _ (by decide)]; exact b5
    · rw [fr5 _ (by decide), fr4 _ (by decide)]; exact b6
    · rw [fr5 _ (by decide), fr4 _ (by decide)]; exact b7
    · rw [fr5 _ (by decide)]; exact b8
    · rw [fr5 _ (by decide)]; exact b9
    · rw [fr5 _ (by decide)]; exact b10
    · rw [fr5 _ (by decide)]; exact b11
    · exact b12
    · exact b13

private theorem sc4_p800 {L : Launch} {g : Nat} {u : TState}
    (hpc : u.pc = 6661) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1062 : u.regs 1062 = some (b32 (g % L.block / 32)))
    (h2535 : u.regs 2535 = some (b32 L.sharedBase)) :
    sc4_Ex L g Paths5.path_entry_800 u 6676
      [644, 5176, 5177, 5178, 5179, 5180, 5181, 5182, 5183, 5184, 5185, 1055, 5186, 5187, 5126]
      fun t => t.regs 5126 = some (sbSi L g 80) ∧
        t.regs 5176 = some (w32 (sel (stg L g) (i32 128) (i32 0))) ∧
        t.regs 5177 = some (w32 (tidW L g)) ∧ t.regs 5180 = some (w32 (tmS L g)) ∧
        t.regs 5181 = some (w32 (ori (tmS L g) 96)) ∧
        t.regs 5182 = some (w32 (ori (tmS L g) 32)) ∧
        t.regs 5183 = some (w32 (ori (tmS L g) 64)) ∧
        t.regs 5184 = some (w32 (ori (tmS L g) 112)) ∧
        t.regs 5185 = some (w32 (ori (tmS L g) 80)) ∧ t.regs 5187 = some (w32 (sbS L g)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1062 h2535; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths5.path_entry_800, execLocalA_core, h1062, h2535], rfl, rfl, rfl,
    rfl, by sc4_frame, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals sc4_val [tmS, ori, or32, shl, tidW, stg, warpW, sbS, sbSi, sel16, addi,
    sc4_u_beq_s, sc4_tr16_8]

private theorem sc4_p818 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState}
    (hpc : u.pc = 7605) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1062 : u.regs 1062 = some (b32 (g % L.block / 32)))
    (h2535 : u.regs 2535 = some (b32 L.sharedBase))
    (h1215 : u.regs 1215 = some (w32 (laneW L g))) :
    sc4_Ex L g Paths5.path_entry_818 u 7614
      [7151, 652, 653, 5809, 5810, 5811, 5812, 5813, 5814]
      fun t => t.regs 7151 = some (w32 (paramW p.batch)) ∧
        t.regs 652 = some (.pred (scmp .gt .s (laneW L g) (paramW p.batch))) ∧
        t.regs 5814 = some (w32 (statA L g)) := by
  have hp19 := param19_eq hp
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1062 h2535 h1215; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths5.path_entry_818, execLocalA_core, h1062, h2535, h1215, hp19],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  all_goals sc4_val [statA, paramW, or32, shl, tidW, stg, warpW]

private theorem sc4_p798a {L : Launch} {g : Nat} {u : TState} {a b : BitVec 64}
    (hpc : u.pc = 6654) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1229 : u.regs 1229 = some (w32 a)) (h1359 : u.regs 1359 = some (w32 b)) :
    sc4_Ex L g (Paths5.path_entry_798.take 1) u 6655 [1491]
      fun t => t.regs 1491 = some (w32 (min32 a b)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1229 h1359; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths5.path_entry_798, execLocalA_core, h1229, h1359],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  sc4_val [min32, sc4_min_beq]
  rfl

private theorem sc4_p798c {L : Launch} {g : Nat} {u : TState} {a : BitVec 64}
    (hpc : u.pc = 6655) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1491 : u.regs 1491 = some (w32 a)) :
    sc4_Ex L g ((Paths5.path_entry_798.drop 1).take 1) u 6656 [643]
      fun t => t.regs 643 = some (.pred (scmpi .lt .s a 1)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1491; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths5.path_entry_798, execLocalA_core, h1491],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  sc4_val []
  rfl

private theorem sc4_p798b {L : Launch} {g : Nat} {u : TState} {c : Bool}
    (hpc : u.pc = 6656) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h643 : u.regs 643 = some (.pred c)) :
    sc4_Ex L g (Paths5.path_entry_798.drop 2) u (if c then 7605 else 6657) [] fun _ => True := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h643; subst hpc hf hs ha
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨_, by pcc_sm [Paths5.path_entry_798, execLocalA_core, h643], rfl, rfl, rfl, rfl,
      by intro _ _; rfl, trivial⟩

private theorem sc4_p799 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} {a : BitVec 64}
    (hpc : u.pc = 6657) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1491 : u.regs 1491 = some (w32 a)) :
    sc4_Ex L g (Paths5.path_entry_799.take 3) u 6660 [7254, 7133, 8692]
      fun t => t.regs 7254 = some (w32 (neg32z a)) ∧
        t.regs 7133 = some (w32 (paramW p.scaleLog2Bits)) ∧
        t.regs 8692 = some (joinValue (w32 (paramW p.scaleLog2Bits))
          (w32 (paramW p.scaleLog2Bits))) := by
  have hp12 := param12_eq hp
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1491; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths5.path_entry_799, execLocalA_core, h1491, hp12], rfl, rfl,
    rfl, rfl, by sc4_frame, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  all_goals sc4_val [neg32z, paramW, _root_.zero_sub]

private theorem sc4_f1a {L : Launch} {g : Nat} {u : TState} {a b : BitVec 64}
    (hpc : u.pc = 5006) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1228 : u.regs 1228 = some (w32 a))
    (h1226 : u.regs 1226 = some (w32 b)) :
    sc4_Ex L g ((Paths4.path_entry_752.drop 129).take 1) u 5007 [3954]
      fun t => t.regs 3954 = some (w32 (min32 a b)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1228 h1226; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_752, execLocalA_core, h1228, h1226],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  all_goals sc4_val [min32, sc4_min_beq]
  all_goals rfl

private theorem sc4_f1b {L : Launch} {g : Nat} {u : TState} {b m : BitVec 64}
    (hpc : u.pc = 5007) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1226 : u.regs 1226 = some (w32 b))
    (h3954 : u.regs 3954 = some (w32 m)) :
    sc4_Ex L g ((Paths4.path_entry_752.drop 130).take 1) u 5008 [3955]
      fun t => t.regs 3955 = some (w32 (sub32 b m)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1226 h3954; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_752, execLocalA_core, h1226, h3954],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  all_goals sc4_val []

private theorem sc4_f1c {L : Launch} {g : Nat} {u : TState} {s : BitVec 64}
    (hpc : u.pc = 5008) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h3955 : u.regs 3955 = some (w32 s)) :
    sc4_Ex L g ((Paths4.path_entry_752.drop 131).take 1) u 5009 [1359]
      fun t => t.regs 1359 = some (w32 (maxi s 0)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h3955; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_752, execLocalA_core, h3955],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  all_goals sc4_val [maxi, max32]

private theorem sc4_f2a0 {L : Launch} {g : Nat} {u : TState} {a : BitVec 64}
    (hpc : u.pc = 5009) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1225 : u.regs 1225 = some (w32 a)) :
    sc4_Ex L g ((Paths4.path_entry_752.drop 132).take 1) u 5010 [3956]
      fun t => t.regs 3956 = some (w32 (addi a (-256))) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1225; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_752, execLocalA_core, h1225],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  all_goals sc4_val [addi]

private theorem sc4_f2a1 {L : Launch} {g : Nat} {u : TState} {x : BitVec 64}
    (hpc : u.pc = 5010) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h3956 : u.regs 3956 = some (w32 x)) :
    sc4_Ex L g ((Paths4.path_entry_752.drop 133).take 1) u 5011 [3957]
      fun t => t.regs 3957 = some (w32 (shrs x 31)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h3956; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_752, execLocalA_core, h3956],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  all_goals sc4_val []

private theorem sc4_f2a2 {L : Launch} {g : Nat} {u : TState} {y : BitVec 64}
    (hpc : u.pc = 5011) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h3957 : u.regs 3957 = some (w32 y)) :
    sc4_Ex L g ((Paths4.path_entry_752.drop 134).take 1) u 5012 [3958]
      fun t => t.regs 3958 = some (w32 (shru y 25)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h3957; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_752, execLocalA_core, h3957],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  all_goals sc4_val []

private theorem sc4_f2a3 {L : Launch} {g : Nat} {u : TState} {x z : BitVec 64}
    (hpc : u.pc = 5012) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h3956 : u.regs 3956 = some (w32 x))
    (h3958 : u.regs 3958 = some (w32 z)) :
    sc4_Ex L g ((Paths4.path_entry_752.drop 135).take 1) u 5013 [3959]
      fun t => t.regs 3959 = some (w32 (add32 x z)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h3956 h3958; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_752, execLocalA_core, h3956, h3958],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  all_goals sc4_val []

private theorem sc4_f2a4 {L : Launch} {g : Nat} {u : TState} {s : BitVec 64}
    (hpc : u.pc = 5013) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h3959 : u.regs 3959 = some (w32 s)) :
    sc4_Ex L g ((Paths4.path_entry_752.drop 136).take 1) u 5014 [3960]
      fun t => t.regs 3960 = some (w32 (shrs s 7)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h3959; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_752, execLocalA_core, h3959],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  all_goals sc4_val []

private theorem sc4_f2a5 {L : Launch} {g : Nat} {u : TState} {s : BitVec 64}
    (hpc : u.pc = 5014) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h3959 : u.regs 3959 = some (w32 s)) :
    sc4_Ex L g ((Paths4.path_entry_752.drop 137).take 1) u 5015 [3961]
      fun t => t.regs 3961 = some (w32 (andi s (-128))) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h3959; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_752, execLocalA_core, h3959],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  all_goals sc4_val []

private theorem sc4_f2b {L : Launch} {g : Nat} {u : TState} {r x : BitVec 64}
    (hpc : u.pc = 5015) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h3956 : u.regs 3956 = some (w32 x))
    (h3961 : u.regs 3961 = some (w32 r)) :
    sc4_Ex L g ((Paths4.path_entry_752.drop 138).take 1) u 5016 [627]
      fun t => t.regs 627 = some (.pred (scmp .ne .b x r)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h3956 h3961; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_752, execLocalA_core, h3956, h3961],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  all_goals sc4_val []
  all_goals rfl

private theorem sc4_f2d {L : Launch} {g : Nat} {u : TState} {x : BitVec 64}
    (hpc : u.pc = 5016) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h3956 : u.regs 3956 = some (w32 x)) :
    sc4_Ex L g ((Paths4.path_entry_752.drop 139).take 1) u 5017 [628]
      fun t => t.regs 628 = some (.pred (scmpi .lt .s x 0)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h3956; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_752, execLocalA_core, h3956],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  all_goals sc4_val []
  all_goals rfl

private theorem sc4_f2e {L : Launch} {g : Nat} {u : TState} {c1 c2 : Bool}
    (hpc : u.pc = 5017) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h628 : u.regs 628 = some (.pred c1))
    (h627 : u.regs 627 = some (.pred c2)) :
    sc4_Ex L g ((Paths4.path_entry_752.drop 140).take 1) u 5018 [629]
      fun t => t.regs 629 = some (.pred (c1 && c2)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h628 h627; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_752, execLocalA_core, h628, h627],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  all_goals sc4_val []

private theorem sc4_f2c {L : Launch} {g : Nat} {u : TState} {q : BitVec 64} {c : Bool}
    (hpc : u.pc = 5018) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h3960 : u.regs 3960 = some (w32 q))
    (h629 : u.regs 629 = some (.pred c)) :
    sc4_Ex L g ((Paths4.path_entry_752.drop 141).take 2) u 5020 [3962, 1360]
      fun t => t.regs 1360 = some (w32 (add32 q (sel c (i32 (-1)) (i32 0)))) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h3960 h629; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_752, execLocalA_core, h3960, h629],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  all_goals sc4_val []

private theorem sc4_f3a {L : Launch} {g : Nat} {u : TState} {a b : BitVec 64}
    (hpc : u.pc = 5020) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1229 : u.regs 1229 = some (w32 a))
    (h1359 : u.regs 1359 = some (w32 b)) :
    sc4_Ex L g ((Paths4.path_entry_752.drop 143).take 1) u 5021 [3963]
      fun t => t.regs 3963 = some (w32 (sub32 a b)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1229 h1359; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_752, execLocalA_core, h1229, h1359],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  all_goals sc4_val []

private theorem sc4_f3b {L : Launch} {g : Nat} {u : TState} {d : BitVec 64}
    (hpc : u.pc = 5021) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h3963 : u.regs 3963 = some (w32 d)) :
    sc4_Ex L g ((Paths4.path_entry_752.drop 144).take 1) u 5022 [630]
      fun t => t.regs 630 = some (.pred (scmpi .lt .s d 1)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h3963; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_752, execLocalA_core, h3963],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  all_goals sc4_val []
  all_goals rfl

private theorem sc4_f3c {L : Launch} {g : Nat} {u : TState}
    (hpc : u.pc = 5022) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = []) :
    sc4_Ex L g ((Paths4.path_entry_752.drop 145).take 2) u 5024 [7258, 7253]
      fun t => t.regs 7258 = some (w32 (i32 1)) ∧
        t.regs 7253 = some (w32 (i32 1)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha ; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_752, execLocalA_core],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  refine ⟨?_, ?_⟩
  all_goals sc4_val []

private theorem sc4_f4 {L : Launch} {g : Nat} {u : TState} {c : Bool}
    (hpc : u.pc = 5024) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h630 : u.regs 630 = some (.pred c)) :
    sc4_Ex L g (Paths4.path_entry_752.drop 147) u (if c then 6654 else 5025) [] fun _ => True := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h630; subst hpc hf hs ha
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨_, by pcc_sm [Paths4.path_entry_752, execLocalA_core, h630], rfl, rfl, rfl, rfl,
      by intro _ _; rfl, trivial⟩

private theorem sc4_f5 {L : Launch} {g : Nat} {u : TState} {a b c y : BitVec 64}
    (hpc : u.pc = 5025) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1359 : u.regs 1359 = some (w32 a)) (h1226 : u.regs 1226 = some (w32 b))
    (h1360 : u.regs 1360 = some (w32 y)) (h1229 : u.regs 1229 = some (w32 c)) :
    sc4_Ex L g (Paths4.path_entry_753.take 6) u 5031 [7248, 1361, 7253, 7249, 7250, 7258]
      fun t => t.regs 7248 = some (w32 (sub32 a b)) ∧ t.regs 1361 = some (w32 (maxi y 0)) ∧
        t.regs 7253 = some (w32 (i32 1)) ∧ t.regs 7249 = some (w32 c) ∧
        t.regs 7250 = some (w32 (i32 1)) ∧ t.regs 7258 = some (w32 (i32 1)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1359 h1226 h1360 h1229; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_753, execLocalA_core, h1359, h1226, h1360, h1229],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals sc4_val [maxi, max32]

private theorem sc4_h1 {L : Launch} {g : Nat} {u : TState} {pp bp sp nb : BitVec 64}
    (hpc : u.pc = 6647) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7258 : u.regs 7258 = some (w32 pp)) (h7250 : u.regs 7250 = some (w32 bp))
    (h7253 : u.regs 7253 = some (w32 sp)) (h7248 : u.regs 7248 = some (w32 nb)) :
    sc4_Ex L g ((Paths5.path_entry_797.drop 86).take 4) u 6651 [7258, 7250, 7253, 7248]
      fun t => t.regs 7258 = some (w32 (xor32 pp (i32 1))) ∧
        t.regs 7250 = some (w32 (xor32 bp (i32 1))) ∧
        t.regs 7253 = some (w32 (xor32 sp (i32 1))) ∧ t.regs 7248 = some (w32 (addi nb 1)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7258 h7250 h7253 h7248; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths5.path_entry_797, execLocalA_core, h7258, h7250, h7253, h7248],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals sc4_val [xor32, addi]

private theorem sc4_h2 {L : Launch} {g : Nat} {u : TState} {n : BitVec 64}
    (hpc : u.pc = 6651) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7248 : u.regs 7248 = some (w32 n)) :
    sc4_Ex L g ((Paths5.path_entry_797.drop 90).take 1) u 6652 [642]
      fun t => t.regs 642 = some (.pred (scmpi .ne .b n (-1))) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7248; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths5.path_entry_797, execLocalA_core, h7248],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  sc4_val []
  rfl

private theorem sc4_h3 {L : Launch} {g : Nat} {u : TState} {c : Bool}
    (hpc : u.pc = 6653) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h642 : u.regs 642 = some (.pred c)) :
    sc4_Ex L g (Paths5.path_entry_797.drop 92) u (if c then 5032 else 6654) [] fun _ => True := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h642; subst hpc hf hs ha
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨_, by pcc_sm [Paths5.path_entry_797, execLocalA_core, h642], rfl, rfl, rfl, rfl,
      by intro _ _; rfl, trivial⟩

private theorem sc4_k1 {L : Launch} {g : Nat} {u : TState} {sp pp pl : BitVec 64}
    (hpc : u.pc = 7599) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7253 : u.regs 7253 = some (w32 sp)) (h7258 : u.regs 7258 = some (w32 pp))
    (h7254 : u.regs 7254 = some (w32 pl)) :
    sc4_Ex L g ((Paths5.path_entry_817.drop 133).take 3) u 7602 [7253, 7258, 7254]
      fun t => t.regs 7253 = some (w32 (xor32 sp (i32 1))) ∧
        t.regs 7258 = some (w32 (xor32 pp (i32 1))) ∧ t.regs 7254 = some (w32 (addi pl 1)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7253 h7258 h7254; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths5.path_entry_817, execLocalA_core, h7253, h7258, h7254],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  all_goals sc4_val [xor32, addi]

private theorem sc4_k2 {L : Launch} {g : Nat} {u : TState} {n : BitVec 64}
    (hpc : u.pc = 7602) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7254 : u.regs 7254 = some (w32 n)) :
    sc4_Ex L g ((Paths5.path_entry_817.drop 136).take 1) u 7603 [651]
      fun t => t.regs 651 = some (.pred (scmpi .ne .b n 0)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7254; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths5.path_entry_817, execLocalA_core, h7254],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  sc4_val []
  rfl

private theorem sc4_k3 {L : Launch} {g : Nat} {u : TState} {c : Bool}
    (hpc : u.pc = 7604) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h651 : u.regs 651 = some (.pred c)) :
    sc4_Ex L g (Paths5.path_entry_817.drop 138) u (if c then 6661 else 7605) [] fun _ => True := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h651; subst hpc hf hs ha
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨_, by pcc_sm [Paths5.path_entry_817, execLocalA_core, h651], rfl, rfl, rfl, rfl,
      by intro _ _; rfl, trivial⟩

private theorem sc4_ck_drop {path : List (Nat × Instr)} (k : Nat)
    (h : checkCodeTable kernel path) : checkCodeTable kernel (path.drop k) := by
  have := checkCodeTable_drop_take k path.length h
  rwa [List.take_of_length_le (by simp)] at this

/-- Continue after a local run. -/
private theorem sc4_then {L : Launch} {g : Nat} {path : List (Nat × Instr)} {u : TState}
    {pc : Nat} {W : List Nat} {P Q : TState → Prop} (hck : checkCodeTable kernel path)
    (hex : sc4_Ex L g path u pc W P)
    (k : ∀ t, t.pc = pc → t.fault = none → t.sub = 0 → t.acc = [] →
      (∀ r, r ∉ W → t.regs r = u.regs r) → P t →
      ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧ Q t') :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧ Q t' := by
  obtain ⟨t1, e1, p1, f1, s1, a1, fr1, q1⟩ := hex
  exact run_then hck e1 (k t1 p1 f1 s1 a1 fr1 q1)

/-- Move a register fact across a frame. -/
local macro "sc4_mv" fr:term:max h:term:max : term => `((($fr _ (by decide)).trans $h))

private theorem sc4_good_wsPlain {p : Params} {L : Launch} {g : Nat} {v : V} {u : TState}
    (hpc : u.pc = 6661) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (hst : StartRegs p L g u) (h1215 : u.regs 1215 = some (w32 (laneW L g)))
    (h441 : u.regs 441 = some (.pred (skipFirst p L g)))
    (h5127 : u.regs 5127 = some (w32 (nbW L g)))
    (h7133 : u.regs 7133 = some (w32 (paramW p.scaleLog2Bits)))
    (h8692 : u.regs 8692 = some (joinValue (w32 (paramW p.scaleLog2Bits))
      (w32 (paramW p.scaleLog2Bits))))
    (h7253 : u.regs 7253 = some (w32 v.spar)) (h7254 : u.regs 7254 = some (w32 v.pl))
    (h7258 : u.regs 7258 = some (w32 v.ppar)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧
      GoodF (code p L g) (D.mk' (.ws .plain) v) t' := by
  have h1062 : u.regs 1062 = some (b32 (g % L.block / 32)) := by
    simpa only [rStart_eq] using hst.1
  have h2535 : u.regs 2535 = some (b32 L.sharedBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.1
  obtain ⟨t1, e1, p1, f1, s1, a1, fr1, q1⟩ :=
    sc4_p800 (L := L) (g := g) hpc hf hs ha h1062 h2535
  obtain ⟨c5126, c5176, c5177, c5180, c5181, c5182, c5183, c5184, c5185, c5187⟩ := q1
  refine ⟨t1, run_rtg (runPath_generic Paths5.path_entry_800_ok e1),
    .inl ⟨⟨p1, f1, s1, a1, startRegs_frame hst (fun r hr => fr1 r (by
      revert r; decide)), ?_⟩, inv_mk (s := .ws .plain) _ rfl⟩⟩
  simp only [SiteRegs, PlainRegs, rS4_eq, rS5_eq, rS4c_eq]
  refine ⟨sc4_mv fr1 h1215, sc4_mv fr1 h441, sc4_mv fr1 h5127, c5126, c5176, c5177, c5180,
    c5181, c5182, c5183, c5184, c5185, c5187, sc4_mv fr1 h7133, sc4_mv fr1 h8692,
    sc4_mv fr1 h7253, sc4_mv fr1 h7254, sc4_mv fr1 h7258, ?_, ?_, ?_, ?_⟩ <;>
    intro h <;> simp [Site.pc, Rd.pc] at h

private theorem sc4_good_fin {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) {v : V} {u : TState}
    (hpc : u.pc = 7605) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (hst : StartRegs p L g u) (h1215 : u.regs 1215 = some (w32 (laneW L g)))
    (h441 : u.regs 441 = some (.pred (skipFirst p L g)))
    (h5127 : u.regs 5127 = some (w32 (nbW L g)))
    (h7258 : u.regs 7258 = some (w32 v.ppar)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧
      GoodF (code p L g) (D.mk' (.fin 0) v) t' := by
  have h1062 : u.regs 1062 = some (b32 (g % L.block / 32)) := by
    simpa only [rStart_eq] using hst.1
  have h2535 : u.regs 2535 = some (b32 L.sharedBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.1
  obtain ⟨t1, e1, p1, f1, s1, a1, fr1, q1⟩ := sc4_p818 hp hpc hf hs ha h1062 h2535 h1215
  obtain ⟨c7151, c652, c5814⟩ := q1
  refine ⟨t1, run_rtg (runPath_generic Paths5.path_entry_818_ok e1),
    .inl ⟨⟨p1, f1, s1, a1, startRegs_frame hst (fun r hr => fr1 r (by
      revert r; decide)), ?_⟩, inv_mk (s := .fin 0) _ rfl⟩⟩
  simp only [SiteRegs, rS4_eq, rS5_eq, rS4c_eq]
  exact ⟨sc4_mv fr1 h1215, sc4_mv fr1 h441, sc4_mv fr1 h5127, c652, c5814, c7151,
    sc4_mv fr1 h7258⟩

/-- Keep-list across the fallible move at 6660. -/
private def sc4_k6660 : List Nat := [1215, 441, 5127, 7133, 8692, 7253, 7254, 7258] ++ kStart

private theorem sc4_good_6657 {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) {v : V} {a : BitVec 64} {u : TState}
    (hpc : u.pc = 6657) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (hst : StartRegs p L g u) (h1215 : u.regs 1215 = some (w32 (laneW L g)))
    (h441 : u.regs 441 = some (.pred (skipFirst p L g)))
    (h5127 : u.regs 5127 = some (w32 (nbW L g))) (h1491 : u.regs 1491 = some (w32 a))
    (h7253 : u.regs 7253 = some (w32 v.spar)) (h7258 : u.regs 7258 = some (w32 v.ppar)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧
      GoodF (code p L g) (D.mk' (.ws .plain) { v with pl := neg32z a }) t' := by
  refine sc4_then (checkCodeTable_drop_take 0 3 Paths5.path_entry_799_ok)
    (sc4_p799 hp hpc hf hs ha h1491) fun t1 p1 f1 s1 a1 fr1 q1 => ?_
  obtain ⟨c7254, c7133, c8692⟩ := q1
  have hst1 := startRegs_frame hst (fun r hr => fr1 r (by revert r; decide))
  refine ctlSkip_good (keep := sc4_k6660) (hi := 6661) Shard5.shardCode_ok (by decide)
    (by decide +kernel)
    p1 f1 s1 a1 fun t2 p2 f2 s2 a2 fr2 => ?_
  have k : ∀ r ∈ sc4_k6660, ∀ x, t1.regs r = x → t2.regs r = x := fun r hr x h =>
    (fr2 r hr).trans h
  exact sc4_good_wsPlain p2 f2 s2 a2 (startRegs_frame hst1 (fun r hr => fr2 r (by
      simp [sc4_k6660, hr])))
    (k _ (by simp [sc4_k6660]) _ (sc4_mv fr1 h1215))
    (k _ (by simp [sc4_k6660]) _ (sc4_mv fr1 h441))
    (k _ (by simp [sc4_k6660]) _ (sc4_mv fr1 h5127))
    (k _ (by simp [sc4_k6660]) _ c7133) (k _ (by simp [sc4_k6660]) _ c8692)
    (k _ (by simp [sc4_k6660]) _ (sc4_mv fr1 h7253)) (k _ (by simp [sc4_k6660]) _ c7254)
    (k _ (by simp [sc4_k6660]) _ (sc4_mv fr1 h7258))

/-- The request-length values depend on the scan and `ukw` only. -/
private theorem sc4_rc {p : Params} {L : Launch} {g : Nat} {v v0 : V} (h1 : v.sc = v0.sc)
    (h2 : v.ukw = v0.ukw) :
    r166 p L g v = r166 p L g v0 ∧ r169 p L g v = r169 p L g v0 ∧
      r299 p L g v = r299 p L g v0 ∧ r301 p L g v = r301 p L g v0 := by
  obtain ⟨sc, ukw, _, _, _, _, _, _⟩ := v
  obtain ⟨sc0, ukw0, _, _, _, _, _, _⟩ := v0
  simp only at h1 h2; subst h1 h2
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem sc4_good_pe {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) {v v0 : V} (hsc : v.sc = v0.sc) (huk : v.ukw = v0.ukw) {u : TState}
    (hpc : u.pc = 6654) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (hst : StartRegs p L g u) (h1215 : u.regs 1215 = some (w32 (laneW L g)))
    (h441 : u.regs 441 = some (.pred (skipFirst p L g)))
    (h5127 : u.regs 5127 = some (w32 (nbW L g)))
    (h1229 : u.regs 1229 = some (w32 (r169 p L g v0)))
    (h1359 : u.regs 1359 = some (w32 (r299 p L g v0)))
    (h7253 : u.regs 7253 = some (w32 v.spar)) (h7258 : u.regs 7258 = some (w32 v.ppar)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧
      GoodF (code p L g) (plainEntry p L g v) t' := by
  rw [← (sc4_rc hsc huk).2.1] at h1229
  rw [← (sc4_rc hsc huk).2.2.1] at h1359
  refine sc4_then (checkCodeTable_drop_take 0 1 Paths5.path_entry_798_ok)
    (sc4_p798a hpc hf hs ha h1229 h1359) fun t1 p1 f1 s1 a1 fr1 q1 => ?_
  refine sc4_then (checkCodeTable_drop_take 1 1 Paths5.path_entry_798_ok)
    (sc4_p798c p1 f1 s1 a1 q1) fun t2 p2 f2 s2 a2 fr2 q2 => ?_
  have hr431 : min32 (r169 p L g v) (r299 p L g v) = r431 p L g v := rfl
  rw [hr431] at q2
  refine sc4_then (sc4_ck_drop 2 Paths5.path_entry_798_ok)
    (sc4_p798b p2 f2 s2 a2 q2) fun t3 p3 f3 s3 a3 fr3 _ => ?_
  have hst3 := startRegs_frame hst (fun r hr => (fr3 r (by simp)).trans ((fr2 r (by
    revert r; decide)).trans (fr1 r (by revert r; decide))))
  have mv : ∀ r, r ∉ [1491, 643] → ∀ x, u.regs r = x → t3.regs r = x := fun r hr x h =>
    (fr3 r (by simp)).trans ((fr2 r (fun h' => hr (by simp_all))).trans
      ((fr1 r (fun h' => hr (by simp_all))).trans h))
  cases hc : scmpi .lt .s (r431 p L g v) 1
  · rw [hc] at p3
    simp only [plainEntry, hc, D.ite, Bool.false_eq_true, ↓reduceIte] at p3 ⊢
    refine sc4_good_6657 hp p3 f3 s3 a3 hst3 (mv _ (by decide) _ h1215)
      (mv _ (by decide) _ h441) (mv _ (by decide) _ h5127) ?_ (mv _ (by decide) _ h7253)
      (mv _ (by decide) _ h7258)
    exact (fr3 _ (by simp)).trans ((fr2 _ (by decide)).trans (q1.trans (by rw [hr431])))
  · rw [hc] at p3
    simp only [plainEntry, hc, D.ite, ↓reduceIte] at p3 ⊢
    exact sc4_good_fin hp p3 f3 s3 a3 hst3 (mv _ (by decide) _ h1215)
      (mv _ (by decide) _ h441) (mv _ (by decide) _ h5127) (mv _ (by decide) _ h7258)

private theorem sc4_good_bias {p : Params} {L : Launch} {g : Nat} {v v0 : V} {b : BitVec 64}
    {u : TState} (hsc : v.sc = v0.sc) (huk : v.ukw = v0.ukw) (hb : v.bt = addi b (-1))
    (hpc : u.pc = 5032) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (hst : StartRegs p L g u) (h1215 : u.regs 1215 = some (w32 (laneW L g)))
    (h441 : u.regs 441 = some (.pred (skipFirst p L g)))
    (h5127 : u.regs 5127 = some (w32 (nbW L g)))
    (h1226 : u.regs 1226 = some (w32 (r166 p L g v0)))
    (h1229 : u.regs 1229 = some (w32 (r169 p L g v0)))
    (h1359 : u.regs 1359 = some (w32 (r299 p L g v0)))
    (h1361 : u.regs 1361 = some (w32 (r301 p L g v0)))
    (h7248 : u.regs 7248 = some (w32 v.nb)) (h7249 : u.regs 7249 = some (w32 b))
    (h7250 : u.regs 7250 = some (w32 v.bpar)) (h7253 : u.regs 7253 = some (w32 v.spar))
    (h7258 : u.regs 7258 = some (w32 v.ppar))
    (h7132 : u.regs 7132 = some (w32 (paramW p.scaleLog2Bits)))
    (h7896 : u.regs 7896 =
      some (joinValue (w32 (paramW p.invScaleBits)) (w32 (paramW p.invScaleBits)))) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧
      GoodF (code p L g) (D.mk' (.ws .bias) v) t' := by
  obtain ⟨e1, e2, e3, e4⟩ := sc4_rc (p := p) (L := L) (g := g) hsc huk
  rw [← e1] at h1226
  rw [← e2] at h1229
  rw [← e3] at h1359
  rw [← e4] at h1361
  have h1062 : u.regs 1062 = some (b32 (g % L.block / 32)) := by
    simpa only [rStart_eq] using hst.1
  have h2535 : u.regs 2535 = some (b32 L.sharedBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.1
  obtain ⟨t1, e1, p1, f1, s1, a1, fr1, q1⟩ := sc4_bias_run hpc hf hs ha h1062 h2535 h7249
  obtain ⟨c631, c632, c3964, c3970, c3971, c3972, c3973, c3976, c3977, c4037, c7249, cba⟩ := q1
  have mv : ∀ r, r ∉ sc4_bW → ∀ x, u.regs r = x → t1.regs r = x := fun r hr x h =>
    (fr1 r hr).trans h
  refine ⟨t1, run_rtg (runPath_generic Paths4.path_entry_754_ok e1),
    .inl ⟨⟨p1, f1, s1, a1, startRegs_frame hst (fun r hr => fr1 r (by
      revert r; decide +kernel)), ?_⟩, inv_mk (s := .ws .bias) _ rfl⟩⟩
  simp only [SiteRegs, BiasRegs, rS4_eq, rS4b_eq, rS4c_eq, rS5_eq, rBiasAddr2_eq]
  refine ⟨mv _ (by decide +kernel) _ h1215, mv _ (by decide +kernel) _ h441,
    mv _ (by decide +kernel) _ h5127, mv _ (by decide +kernel) _ h1226,
    mv _ (by decide +kernel) _ h1229, c631, c632, mv _ (by decide +kernel) _ h1359,
    mv _ (by decide +kernel) _ h1361, c3964, c3970, c3971, c3972, c3973, c3976, c3977, c4037,
    mv _ (by decide +kernel) _ h7248, by rw [hb]; exact c7249,
    mv _ (by decide +kernel) _ h7250, mv _ (by decide +kernel) _ h7253,
    mv _ (by decide +kernel) _ h7258, mv _ (by decide +kernel) _ h7132,
    mv _ (by decide +kernel) _ h7896, cba, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro h <;> simp [Site.pc, Rd.pc] at h

/-- Keep-lists across the first round's skipped stretches. -/
private def sc4_kF : List Nat := [1215, 441, 5127, 1225, 1226, 1228, 1229, 7132, 7896] ++ kStart

private def sc4_kF2 : List Nat :=
  [1215, 441, 5127, 1226, 1229, 1359, 1361, 7248, 7249, 7250, 7253, 7258, 7132, 7896] ++ kStart

private theorem sc4_pwend_first {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) : StepAtL (code p L g) (D.mk' (.pwend .first) v) := by
  refine stepAt_of_tau Shard4.code_mbarWait_36 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨_, _, ok, _, _, rfl, rfl⟩ := fires_mbarWait_cont hf
  rcases t with ⟨pc0, regs, cf, sub0, acc0, f0⟩
  rcases hat with ⟨rfl, rfl, rfl, rfl, hst, hsr⟩
  have heq := sc4_upd (l := kFirstAll) (x := 9753) (regs := regs) (val := some (.pred ok))
    (by decide)
  refine stepTo rfl ?_
  rcases hsr with ⟨h1, h2, hstg, hti, hp1⟩
  cases ok
  · refine run_then Paths4.path_entry_750_ok
      (by pcc_sm [Paths4.path_entry_750, execLocalA_core]) ?_
    refine run_good Paths4.path_entry_751_ok ⟨_, by pcc_sm [Paths4.path_entry_751,
      execLocalA_core], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
    have hfr := sc4_fr_first (pc' := 4874) (t := ⟨4874, regs, cf, 0, [], none⟩)
      (t' := ⟨4874, Function.update regs 9753 (some (.pred false)), cf, 0, [], none⟩)
      ⟨h1, h2, hstg, hti⟩ (fun _ _ h => h) heq
    exact ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (fun r hr => heq r (by simp [kFirstAll, hr])),
      hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2, p1Regs_frame hp1 (fun _ _ h => h)
        (fun r hr => heq r (by simp [kFirstAll, hr]))⟩
  · simp only [↓reduceIte, afterRound]
    have hst : StartRegs p L g ⟨4877, Function.update regs 9753 (some (.pred true)), cf, 0, [],
        none⟩ := startRegs_frame hst (fun r hr => heq r (by simp [kFirstAll, hr]))
    have x1215 := (heq 1215 (by simp [kFirstAll])).trans (by simpa only [rS4_eq] using h1)
    have x441 := (heq 441 (by simp [kFirstAll])).trans (by simpa only [rS4_eq] using h2)
    have x5127 := (heq 5127 (by simp [kFirstAll, kStage])).trans
      (by simpa only [rS4_eq] using hstg.2.2.2.2.2.2.2.2.2.1)
    obtain ⟨-, -, t1225, t1226, t1228, -, -, -, t1229, -, -, -, -, t7132⟩ := hti
    have x1225 := (heq 1225 (by simp [kFirstAll, kTile])).trans
      (by simpa only [rS4b_eq] using t1225)
    have x1226 := (heq 1226 (by simp [kFirstAll, kTile])).trans
      (by simpa only [rS4b_eq] using t1226)
    have x1228 := (heq 1228 (by simp [kFirstAll, kTile])).trans
      (by simpa only [rS4b_eq] using t1228)
    have x1229 := (heq 1229 (by simp [kFirstAll, kTile])).trans
      (by simpa only [rS4b_eq] using (t1229 (by simp [Site.pc, Rd.pc])).1)
    have x7132 := (heq 7132 (by simp [kFirstAll, kTile])).trans
      (by simpa only [rS4b_eq] using t7132 (by simp [Site.pc, Rd.pc]))
    have x7896 := (heq 7896 (by simp [kFirstAll, kP1])).trans
      (by simpa only [rS4b_eq] using hp1.1)
    refine run_then Paths4.path_entry_750_ok
      (by pcc_sm [Paths4.path_entry_750, execLocalA_core]) ?_
    simp only [afterFirst, D.ite]
    refine ctlSkip_good (keep := sc4_kF) (lo := 4877) (hi := 5006) Shard4.shardCode_ok
      (by decide) (by decide +kernel) rfl rfl rfl rfl fun t1 p1 f1 s1 a1 fr1 => ?_
    have hst := startRegs_frame hst (fun r hr => fr1 r (by revert r; decide +kernel))
    have x441 := (fr1 441 (by decide)).trans x441
    have x1215 := (fr1 1215 (by decide)).trans x1215
    have x1225 := (fr1 1225 (by decide)).trans x1225
    have x1226 := (fr1 1226 (by decide)).trans x1226
    have x1228 := (fr1 1228 (by decide)).trans x1228
    have x1229 := (fr1 1229 (by decide)).trans x1229
    have x5127 := (fr1 5127 (by decide)).trans x5127
    have x7132 := (fr1 7132 (by decide)).trans x7132
    have x7896 := (fr1 7896 (by decide)).trans x7896
    refine sc4_then (checkCodeTable_drop_take 129 1 Paths4.path_entry_752_ok)
      (sc4_f1a p1 f1 s1 a1 x1228 x1226) fun t2 p2 f2 s2 a2 fr2 q2 => ?_
    have hst := startRegs_frame hst (fun r hr => fr2 r (by revert r; decide +kernel))
    have x441 := (fr2 441 (by decide)).trans x441
    have x1215 := (fr2 1215 (by decide)).trans x1215
    have x1225 := (fr2 1225 (by decide)).trans x1225
    have x1226 := (fr2 1226 (by decide)).trans x1226
    have x1229 := (fr2 1229 (by decide)).trans x1229
    have x5127 := (fr2 5127 (by decide)).trans x5127
    have x7132 := (fr2 7132 (by decide)).trans x7132
    have x7896 := (fr2 7896 (by decide)).trans x7896
    have x3954 := q2
    refine sc4_then (checkCodeTable_drop_take 130 1 Paths4.path_entry_752_ok)
      (sc4_f1b p2 f2 s2 a2 x1226 x3954) fun t3 p3 f3 s3 a3 fr3 q3 => ?_
    have hst := startRegs_frame hst (fun r hr => fr3 r (by revert r; decide +kernel))
    have x441 := (fr3 441 (by decide)).trans x441
    have x1215 := (fr3 1215 (by decide)).trans x1215
    have x1225 := (fr3 1225 (by decide)).trans x1225
    have x1226 := (fr3 1226 (by decide)).trans x1226
    have x1229 := (fr3 1229 (by decide)).trans x1229
    have x5127 := (fr3 5127 (by decide)).trans x5127
    have x7132 := (fr3 7132 (by decide)).trans x7132
    have x7896 := (fr3 7896 (by decide)).trans x7896
    have x3955 := q3
    refine sc4_then (checkCodeTable_drop_take 131 1 Paths4.path_entry_752_ok)
      (sc4_f1c p3 f3 s3 a3 x3955) fun t4 p4 f4 s4 a4 fr4 q4 => ?_
    have hst := startRegs_frame hst (fun r hr => fr4 r (by revert r; decide +kernel))
    have x441 := (fr4 441 (by decide)).trans x441
    have x1215 := (fr4 1215 (by decide)).trans x1215
    have x1225 := (fr4 1225 (by decide)).trans x1225
    have x1226 := (fr4 1226 (by decide)).trans x1226
    have x1229 := (fr4 1229 (by decide)).trans x1229
    have x5127 := (fr4 5127 (by decide)).trans x5127
    have x7132 := (fr4 7132 (by decide)).trans x7132
    have x7896 := (fr4 7896 (by decide)).trans x7896
    have x1359 := q4
    have x1359 : t4.regs 1359 = some (w32 (r299 p L g v)) := x1359
    refine sc4_then (checkCodeTable_drop_take 132 1 Paths4.path_entry_752_ok)
      (sc4_f2a0 p4 f4 s4 a4 x1225) fun t5 p5 f5 s5 a5 fr5 q5 => ?_
    have hst := startRegs_frame hst (fun r hr => fr5 r (by revert r; decide +kernel))
    have x441 := (fr5 441 (by decide)).trans x441
    have x1215 := (fr5 1215 (by decide)).trans x1215
    have x1226 := (fr5 1226 (by decide)).trans x1226
    have x1229 := (fr5 1229 (by decide)).trans x1229
    have x1359 := (fr5 1359 (by decide)).trans x1359
    have x5127 := (fr5 5127 (by decide)).trans x5127
    have x7132 := (fr5 7132 (by decide)).trans x7132
    have x7896 := (fr5 7896 (by decide)).trans x7896
    have x3956 := q5
    refine sc4_then (checkCodeTable_drop_take 133 1 Paths4.path_entry_752_ok)
      (sc4_f2a1 p5 f5 s5 a5 x3956) fun t6 p6 f6 s6 a6 fr6 q6 => ?_
    have hst := startRegs_frame hst (fun r hr => fr6 r (by revert r; decide +kernel))
    have x441 := (fr6 441 (by decide)).trans x441
    have x1215 := (fr6 1215 (by decide)).trans x1215
    have x1226 := (fr6 1226 (by decide)).trans x1226
    have x1229 := (fr6 1229 (by decide)).trans x1229
    have x1359 := (fr6 1359 (by decide)).trans x1359
    have x3956 := (fr6 3956 (by decide)).trans x3956
    have x5127 := (fr6 5127 (by decide)).trans x5127
    have x7132 := (fr6 7132 (by decide)).trans x7132
    have x7896 := (fr6 7896 (by decide)).trans x7896
    have x3957 := q6
    refine sc4_then (checkCodeTable_drop_take 134 1 Paths4.path_entry_752_ok)
      (sc4_f2a2 p6 f6 s6 a6 x3957) fun t7 p7 f7 s7 a7 fr7 q7 => ?_
    have hst := startRegs_frame hst (fun r hr => fr7 r (by revert r; decide +kernel))
    have x441 := (fr7 441 (by decide)).trans x441
    have x1215 := (fr7 1215 (by decide)).trans x1215
    have x1226 := (fr7 1226 (by decide)).trans x1226
    have x1229 := (fr7 1229 (by decide)).trans x1229
    have x1359 := (fr7 1359 (by decide)).trans x1359
    have x3956 := (fr7 3956 (by decide)).trans x3956
    have x5127 := (fr7 5127 (by decide)).trans x5127
    have x7132 := (fr7 7132 (by decide)).trans x7132
    have x7896 := (fr7 7896 (by decide)).trans x7896
    have x3958 := q7
    refine sc4_then (checkCodeTable_drop_take 135 1 Paths4.path_entry_752_ok)
      (sc4_f2a3 p7 f7 s7 a7 x3956 x3958) fun t8 p8 f8 s8 a8 fr8 q8 => ?_
    have hst := startRegs_frame hst (fun r hr => fr8 r (by revert r; decide +kernel))
    have x441 := (fr8 441 (by decide)).trans x441
    have x1215 := (fr8 1215 (by decide)).trans x1215
    have x1226 := (fr8 1226 (by decide)).trans x1226
    have x1229 := (fr8 1229 (by decide)).trans x1229
    have x1359 := (fr8 1359 (by decide)).trans x1359
    have x3956 := (fr8 3956 (by decide)).trans x3956
    have x5127 := (fr8 5127 (by decide)).trans x5127
    have x7132 := (fr8 7132 (by decide)).trans x7132
    have x7896 := (fr8 7896 (by decide)).trans x7896
    have x3959 := q8
    refine sc4_then (checkCodeTable_drop_take 136 1 Paths4.path_entry_752_ok)
      (sc4_f2a4 p8 f8 s8 a8 x3959) fun t9 p9 f9 s9 a9 fr9 q9 => ?_
    have hst := startRegs_frame hst (fun r hr => fr9 r (by revert r; decide +kernel))
    have x441 := (fr9 441 (by decide)).trans x441
    have x1215 := (fr9 1215 (by decide)).trans x1215
    have x1226 := (fr9 1226 (by decide)).trans x1226
    have x1229 := (fr9 1229 (by decide)).trans x1229
    have x1359 := (fr9 1359 (by decide)).trans x1359
    have x3956 := (fr9 3956 (by decide)).trans x3956
    have x3959 := (fr9 3959 (by decide)).trans x3959
    have x5127 := (fr9 5127 (by decide)).trans x5127
    have x7132 := (fr9 7132 (by decide)).trans x7132
    have x7896 := (fr9 7896 (by decide)).trans x7896
    have x3960 := q9
    refine sc4_then (checkCodeTable_drop_take 137 1 Paths4.path_entry_752_ok)
      (sc4_f2a5 p9 f9 s9 a9 x3959) fun t10 p10 f10 s10 a10 fr10 q10 => ?_
    have hst := startRegs_frame hst (fun r hr => fr10 r (by revert r; decide +kernel))
    have x441 := (fr10 441 (by decide)).trans x441
    have x1215 := (fr10 1215 (by decide)).trans x1215
    have x1226 := (fr10 1226 (by decide)).trans x1226
    have x1229 := (fr10 1229 (by decide)).trans x1229
    have x1359 := (fr10 1359 (by decide)).trans x1359
    have x3956 := (fr10 3956 (by decide)).trans x3956
    have x3960 := (fr10 3960 (by decide)).trans x3960
    have x5127 := (fr10 5127 (by decide)).trans x5127
    have x7132 := (fr10 7132 (by decide)).trans x7132
    have x7896 := (fr10 7896 (by decide)).trans x7896
    have x3961 := q10
    refine sc4_then (checkCodeTable_drop_take 138 1 Paths4.path_entry_752_ok)
      (sc4_f2b p10 f10 s10 a10 x3956 x3961) fun t11 p11 f11 s11 a11 fr11 q11 => ?_
    have hst := startRegs_frame hst (fun r hr => fr11 r (by revert r; decide +kernel))
    have x441 := (fr11 441 (by decide)).trans x441
    have x1215 := (fr11 1215 (by decide)).trans x1215
    have x1226 := (fr11 1226 (by decide)).trans x1226
    have x1229 := (fr11 1229 (by decide)).trans x1229
    have x1359 := (fr11 1359 (by decide)).trans x1359
    have x3956 := (fr11 3956 (by decide)).trans x3956
    have x3960 := (fr11 3960 (by decide)).trans x3960
    have x5127 := (fr11 5127 (by decide)).trans x5127
    have x7132 := (fr11 7132 (by decide)).trans x7132
    have x7896 := (fr11 7896 (by decide)).trans x7896
    have x627 := q11
    refine sc4_then (checkCodeTable_drop_take 139 1 Paths4.path_entry_752_ok)
      (sc4_f2d p11 f11 s11 a11 x3956) fun t12 p12 f12 s12 a12 fr12 q12 => ?_
    have hst := startRegs_frame hst (fun r hr => fr12 r (by revert r; decide +kernel))
    have x441 := (fr12 441 (by decide)).trans x441
    have x627 := (fr12 627 (by decide)).trans x627
    have x1215 := (fr12 1215 (by decide)).trans x1215
    have x1226 := (fr12 1226 (by decide)).trans x1226
    have x1229 := (fr12 1229 (by decide)).trans x1229
    have x1359 := (fr12 1359 (by decide)).trans x1359
    have x3960 := (fr12 3960 (by decide)).trans x3960
    have x5127 := (fr12 5127 (by decide)).trans x5127
    have x7132 := (fr12 7132 (by decide)).trans x7132
    have x7896 := (fr12 7896 (by decide)).trans x7896
    have x628 := q12
    refine sc4_then (checkCodeTable_drop_take 140 1 Paths4.path_entry_752_ok)
      (sc4_f2e p12 f12 s12 a12 x628 x627) fun t13 p13 f13 s13 a13 fr13 q13 => ?_
    have hst := startRegs_frame hst (fun r hr => fr13 r (by revert r; decide +kernel))
    have x441 := (fr13 441 (by decide)).trans x441
    have x1215 := (fr13 1215 (by decide)).trans x1215
    have x1226 := (fr13 1226 (by decide)).trans x1226
    have x1229 := (fr13 1229 (by decide)).trans x1229
    have x1359 := (fr13 1359 (by decide)).trans x1359
    have x3960 := (fr13 3960 (by decide)).trans x3960
    have x5127 := (fr13 5127 (by decide)).trans x5127
    have x7132 := (fr13 7132 (by decide)).trans x7132
    have x7896 := (fr13 7896 (by decide)).trans x7896
    have x629 := q13
    refine sc4_then (checkCodeTable_drop_take 141 2 Paths4.path_entry_752_ok)
      (sc4_f2c p13 f13 s13 a13 x3960 x629) fun t14 p14 f14 s14 a14 fr14 q14 => ?_
    have hst := startRegs_frame hst (fun r hr => fr14 r (by revert r; decide +kernel))
    have x441 := (fr14 441 (by decide)).trans x441
    have x1215 := (fr14 1215 (by decide)).trans x1215
    have x1226 := (fr14 1226 (by decide)).trans x1226
    have x1229 := (fr14 1229 (by decide)).trans x1229
    have x1359 := (fr14 1359 (by decide)).trans x1359
    have x5127 := (fr14 5127 (by decide)).trans x5127
    have x7132 := (fr14 7132 (by decide)).trans x7132
    have x7896 := (fr14 7896 (by decide)).trans x7896
    have x1360 := q14
    refine sc4_then (checkCodeTable_drop_take 143 1 Paths4.path_entry_752_ok)
      (sc4_f3a p14 f14 s14 a14 x1229 x1359) fun t15 p15 f15 s15 a15 fr15 q15 => ?_
    have hst := startRegs_frame hst (fun r hr => fr15 r (by revert r; decide +kernel))
    have x441 := (fr15 441 (by decide)).trans x441
    have x1215 := (fr15 1215 (by decide)).trans x1215
    have x1226 := (fr15 1226 (by decide)).trans x1226
    have x1229 := (fr15 1229 (by decide)).trans x1229
    have x1359 := (fr15 1359 (by decide)).trans x1359
    have x1360 := (fr15 1360 (by decide)).trans x1360
    have x5127 := (fr15 5127 (by decide)).trans x5127
    have x7132 := (fr15 7132 (by decide)).trans x7132
    have x7896 := (fr15 7896 (by decide)).trans x7896
    have x3963 := q15
    refine sc4_then (checkCodeTable_drop_take 144 1 Paths4.path_entry_752_ok)
      (sc4_f3b p15 f15 s15 a15 x3963) fun t16 p16 f16 s16 a16 fr16 q16 => ?_
    have hst := startRegs_frame hst (fun r hr => fr16 r (by revert r; decide +kernel))
    have x441 := (fr16 441 (by decide)).trans x441
    have x1215 := (fr16 1215 (by decide)).trans x1215
    have x1226 := (fr16 1226 (by decide)).trans x1226
    have x1229 := (fr16 1229 (by decide)).trans x1229
    have x1359 := (fr16 1359 (by decide)).trans x1359
    have x1360 := (fr16 1360 (by decide)).trans x1360
    have x5127 := (fr16 5127 (by decide)).trans x5127
    have x7132 := (fr16 7132 (by decide)).trans x7132
    have x7896 := (fr16 7896 (by decide)).trans x7896
    have x630 := q16
    refine sc4_then (checkCodeTable_drop_take 145 2 Paths4.path_entry_752_ok)
      (sc4_f3c p16 f16 s16 a16 ) fun t17 p17 f17 s17 a17 fr17 q17 => ?_
    have hst := startRegs_frame hst (fun r hr => fr17 r (by revert r; decide +kernel))
    have x441 := (fr17 441 (by decide)).trans x441
    have x630 := (fr17 630 (by decide)).trans x630
    have x1215 := (fr17 1215 (by decide)).trans x1215
    have x1226 := (fr17 1226 (by decide)).trans x1226
    have x1229 := (fr17 1229 (by decide)).trans x1229
    have x1359 := (fr17 1359 (by decide)).trans x1359
    have x1360 := (fr17 1360 (by decide)).trans x1360
    have x5127 := (fr17 5127 (by decide)).trans x5127
    have x7132 := (fr17 7132 (by decide)).trans x7132
    have x7896 := (fr17 7896 (by decide)).trans x7896
    obtain ⟨x7258, x7253⟩ := q17
    refine sc4_then (sc4_ck_drop 147 Paths4.path_entry_752_ok)
      (sc4_f4 p17 f17 s17 a17 x630) fun t18 p18 f18 s18 a18 fr18 q18 => ?_
    have hst := startRegs_frame hst (fun r hr => fr18 r (by revert r; decide +kernel))
    have x441 := (fr18 441 (by decide)).trans x441
    have x1215 := (fr18 1215 (by decide)).trans x1215
    have x1226 := (fr18 1226 (by decide)).trans x1226
    have x1229 := (fr18 1229 (by decide)).trans x1229
    have x1359 := (fr18 1359 (by decide)).trans x1359
    have x1360 := (fr18 1360 (by decide)).trans x1360
    have x5127 := (fr18 5127 (by decide)).trans x5127
    have x7132 := (fr18 7132 (by decide)).trans x7132
    have x7253 := (fr18 7253 (by decide)).trans x7253
    have x7258 := (fr18 7258 (by decide)).trans x7258
    have x7896 := (fr18 7896 (by decide)).trans x7896
    cases hc : scmpi .lt .s (sub32 (r169 p L g v) (r299 p L g v)) 1
    · rw [hc] at p18
      simp only [Bool.false_eq_true, ↓reduceIte] at p18 ⊢
      refine sc4_then (checkCodeTable_drop_take 0 6 Paths4.path_entry_753_ok)
        (sc4_f5 p18 f18 s18 a18 x1359 x1226 x1360 x1229) fun t19 p19 f19 s19 a19 fr19 q19 => ?_
      have hst := startRegs_frame hst (fun r hr => fr19 r (by revert r; decide +kernel))
      have x441 := (fr19 441 (by decide)).trans x441
      have x1215 := (fr19 1215 (by decide)).trans x1215
      have x1226 := (fr19 1226 (by decide)).trans x1226
      have x1229 := (fr19 1229 (by decide)).trans x1229
      have x1359 := (fr19 1359 (by decide)).trans x1359
      have x5127 := (fr19 5127 (by decide)).trans x5127
      have x7132 := (fr19 7132 (by decide)).trans x7132
      have x7896 := (fr19 7896 (by decide)).trans x7896
      obtain ⟨x7248, x1361, x7253, x7249, x7250, x7258⟩ := q19
      refine ctlSkip_good (keep := sc4_kF2) (lo := 5031) (hi := 5032) Shard4.shardCode_ok
        (by decide) (by decide +kernel) p19 f19 s19 a19 fun t20 p20 f20 s20 a20 fr20 => ?_
      have hst := startRegs_frame hst (fun r hr => fr20 r (by revert r; decide +kernel))
      have x441 := (fr20 441 (by decide)).trans x441
      have x1215 := (fr20 1215 (by decide)).trans x1215
      have x1226 := (fr20 1226 (by decide)).trans x1226
      have x1229 := (fr20 1229 (by decide)).trans x1229
      have x1359 := (fr20 1359 (by decide)).trans x1359
      have x1361 := (fr20 1361 (by decide)).trans x1361
      have x5127 := (fr20 5127 (by decide)).trans x5127
      have x7132 := (fr20 7132 (by decide)).trans x7132
      have x7248 := (fr20 7248 (by decide)).trans x7248
      have x7249 := (fr20 7249 (by decide)).trans x7249
      have x7250 := (fr20 7250 (by decide)).trans x7250
      have x7253 := (fr20 7253 (by decide)).trans x7253
      have x7258 := (fr20 7258 (by decide)).trans x7258
      have x7896 := (fr20 7896 (by decide)).trans x7896
      exact sc4_good_bias (v0 := v) (b := r169 p L g v) rfl rfl rfl p20 f20 s20 a20 hst x1215
        x441 x5127 x1226 x1229 x1359 x1361 x7248 x7249 x7250 x7253 x7258 x7132 x7896
    · rw [hc] at p18
      simp only [↓reduceIte] at p18 ⊢
      refine sc4_good_pe hp (v0 := v) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      exacts [rfl, rfl, p18, f18, s18, a18, hst, x1215, x441, x5127, x1229, x1359,
        x7253, x7258]

/-- Keep-lists across the fallible moves at 6652 and 7603. -/
private def sc4_kB2 : List Nat := 642 :: sc4_kF2

private def sc4_kP2 : List Nat := 651 :: sc4_k6660

private theorem sc4_pwend_bias {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) : StepAtL (code p L g) (D.mk' (.pwend .bias) v) := by
  refine stepAt_of_tau Shard5.code_mbarWait_39 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨_, _, ok, _, _, rfl, rfl⟩ := fires_mbarWait_cont hf
  rcases t with ⟨pc0, regs, cf, sub0, acc0, f0⟩
  rcases hat with ⟨rfl, rfl, rfl, rfl, hst, hsr⟩
  have heq := sc4_upd (l := kBiasAll) (x := 9820) (regs := regs) (val := some (.pred ok))
    (by decide)
  refine stepTo rfl ?_
  cases ok
  · refine run_then Paths5.path_entry_795_ok
      (by pcc_sm [Paths5.path_entry_795, execLocalA_core]) ?_
    refine run_good Paths5.path_entry_796_ok ⟨_, by pcc_sm [Paths5.path_entry_796,
      execLocalA_core], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
    exact ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (fun r hr => heq r (by simp [kBiasAll, hr])),
      sc4_fr_bias (pc' := 6558) (t := ⟨6558, regs, cf, 0, [], none⟩)
        (t' := ⟨6558, Function.update regs 9820 (some (.pred false)), cf, 0, [], none⟩)
        hsr (fun _ _ h => h) heq⟩
  · simp only [↓reduceIte, afterRound, afterBias, D.ite]
    have hst : StartRegs p L g ⟨6561, Function.update regs 9820 (some (.pred true)), cf, 0, [],
        none⟩ := startRegs_frame hst (fun r hr => heq r (by simp [kBiasAll, hr]))
    obtain ⟨h1, h2, h3, h4, h5, hb⟩ := hsr
    obtain ⟨-, -, b1359, b1361, -, -, -, -, -, -, -, -, b7248, b7249, b7250, b7253, b7258, b7132,
      b7896, -⟩ := hb
    have mv : ∀ r ∈ kBiasAll, ∀ x, regs r = x →
        Function.update regs 9820 (some (.pred true)) r = x := fun r hr x h => (heq r hr).trans h
    have x1215 := mv 1215 (by simp [kBiasAll]) _ (by simpa only [rS4_eq] using h1)
    have x441 := mv 441 (by simp [kBiasAll]) _ (by simpa only [rS4_eq] using h2)
    have x5127 := mv 5127 (by simp [kBiasAll]) _ (by simpa only [rS4_eq] using h3)
    have x1226 := mv 1226 (by simp [kBiasAll]) _ (by simpa only [rS4b_eq] using h4)
    have x1229 := mv 1229 (by simp [kBiasAll]) _ (by simpa only [rS4b_eq] using h5)
    have x1359 := mv 1359 (by simp [kBiasAll, kBias]) _ (by simpa only [rS4c_eq] using b1359)
    have x1361 := mv 1361 (by simp [kBiasAll, kBias]) _ (by simpa only [rS4c_eq] using b1361)
    have x7248 := mv 7248 (by simp [kBiasAll, kBias]) _ (by simpa only [rS4c_eq] using b7248)
    have x7249 := mv 7249 (by simp [kBiasAll, kBias]) _ (by simpa only [rS4c_eq] using b7249)
    have x7250 := mv 7250 (by simp [kBiasAll, kBias]) _ (by simpa only [rS4c_eq] using b7250)
    have x7253 := mv 7253 (by simp [kBiasAll, kBias]) _ (by simpa only [rS4c_eq] using b7253)
    have x7258 := mv 7258 (by simp [kBiasAll, kBias]) _ (by simpa only [rS4c_eq] using b7258)
    have x7132 := mv 7132 (by simp [kBiasAll, kBias]) _ (by simpa only [rS4b_eq] using b7132)
    have x7896 := mv 7896 (by simp [kBiasAll, kBias]) _ (by simpa only [rS4b_eq] using b7896)
    refine run_then Paths5.path_entry_795_ok
      (by pcc_sm [Paths5.path_entry_795, execLocalA_core]) ?_
    refine ctlSkip_good (keep := sc4_kF2) (lo := 6561) (hi := 6647) Shard5.shardCode_ok
      (by decide) (by decide +kernel) rfl rfl rfl rfl fun t1 p1 f1 s1 a1 fr1 => ?_
    have hst := startRegs_frame hst (fun r hr => fr1 r (by revert r; decide +kernel))
    have x441 := (fr1 441 (by decide)).trans x441
    have x1215 := (fr1 1215 (by decide)).trans x1215
    have x1226 := (fr1 1226 (by decide)).trans x1226
    have x1229 := (fr1 1229 (by decide)).trans x1229
    have x1359 := (fr1 1359 (by decide)).trans x1359
    have x1361 := (fr1 1361 (by decide)).trans x1361
    have x5127 := (fr1 5127 (by decide)).trans x5127
    have x7132 := (fr1 7132 (by decide)).trans x7132
    have x7248 := (fr1 7248 (by decide)).trans x7248
    have x7249 := (fr1 7249 (by decide)).trans x7249
    have x7250 := (fr1 7250 (by decide)).trans x7250
    have x7253 := (fr1 7253 (by decide)).trans x7253
    have x7258 := (fr1 7258 (by decide)).trans x7258
    have x7896 := (fr1 7896 (by decide)).trans x7896
    refine sc4_then (checkCodeTable_drop_take 86 4 Paths5.path_entry_797_ok)
      (sc4_h1 p1 f1 s1 a1 x7258 x7250 x7253 x7248) fun t2 p2 f2 s2 a2 fr2 q2 => ?_
    have hst := startRegs_frame hst (fun r hr => fr2 r (by revert r; decide +kernel))
    have x441 := (fr2 441 (by decide)).trans x441
    have x1215 := (fr2 1215 (by decide)).trans x1215
    have x1226 := (fr2 1226 (by decide)).trans x1226
    have x1229 := (fr2 1229 (by decide)).trans x1229
    have x1359 := (fr2 1359 (by decide)).trans x1359
    have x1361 := (fr2 1361 (by decide)).trans x1361
    have x5127 := (fr2 5127 (by decide)).trans x5127
    have x7132 := (fr2 7132 (by decide)).trans x7132
    have x7249 := (fr2 7249 (by decide)).trans x7249
    have x7896 := (fr2 7896 (by decide)).trans x7896
    obtain ⟨x7258, x7250, x7253, x7248⟩ := q2
    refine sc4_then (checkCodeTable_drop_take 90 1 Paths5.path_entry_797_ok)
      (sc4_h2 p2 f2 s2 a2 x7248) fun t3 p3 f3 s3 a3 fr3 q3 => ?_
    have hst := startRegs_frame hst (fun r hr => fr3 r (by revert r; decide +kernel))
    have x441 := (fr3 441 (by decide)).trans x441
    have x1215 := (fr3 1215 (by decide)).trans x1215
    have x1226 := (fr3 1226 (by decide)).trans x1226
    have x1229 := (fr3 1229 (by decide)).trans x1229
    have x1359 := (fr3 1359 (by decide)).trans x1359
    have x1361 := (fr3 1361 (by decide)).trans x1361
    have x5127 := (fr3 5127 (by decide)).trans x5127
    have x7132 := (fr3 7132 (by decide)).trans x7132
    have x7248 := (fr3 7248 (by decide)).trans x7248
    have x7249 := (fr3 7249 (by decide)).trans x7249
    have x7250 := (fr3 7250 (by decide)).trans x7250
    have x7253 := (fr3 7253 (by decide)).trans x7253
    have x7258 := (fr3 7258 (by decide)).trans x7258
    have x7896 := (fr3 7896 (by decide)).trans x7896
    have x642 := q3
    refine ctlSkip_good (keep := sc4_kB2) (lo := 6652) (hi := 6653) Shard5.shardCode_ok
      (by decide) (by decide +kernel) p3 f3 s3 a3 fun t4 p4 f4 s4 a4 fr4 => ?_
    have hst := startRegs_frame hst (fun r hr => fr4 r (by revert r; decide +kernel))
    have x441 := (fr4 441 (by decide)).trans x441
    have x642 := (fr4 642 (by decide)).trans x642
    have x1215 := (fr4 1215 (by decide)).trans x1215
    have x1226 := (fr4 1226 (by decide)).trans x1226
    have x1229 := (fr4 1229 (by decide)).trans x1229
    have x1359 := (fr4 1359 (by decide)).trans x1359
    have x1361 := (fr4 1361 (by decide)).trans x1361
    have x5127 := (fr4 5127 (by decide)).trans x5127
    have x7132 := (fr4 7132 (by decide)).trans x7132
    have x7248 := (fr4 7248 (by decide)).trans x7248
    have x7249 := (fr4 7249 (by decide)).trans x7249
    have x7250 := (fr4 7250 (by decide)).trans x7250
    have x7253 := (fr4 7253 (by decide)).trans x7253
    have x7258 := (fr4 7258 (by decide)).trans x7258
    have x7896 := (fr4 7896 (by decide)).trans x7896
    refine sc4_then (sc4_ck_drop 92 Paths5.path_entry_797_ok)
      (sc4_h3 p4 f4 s4 a4 x642) fun t5 p5 f5 s5 a5 fr5 q5 => ?_
    have hst := startRegs_frame hst (fun r hr => fr5 r (by revert r; decide +kernel))
    have x441 := (fr5 441 (by decide)).trans x441
    have x1215 := (fr5 1215 (by decide)).trans x1215
    have x1226 := (fr5 1226 (by decide)).trans x1226
    have x1229 := (fr5 1229 (by decide)).trans x1229
    have x1359 := (fr5 1359 (by decide)).trans x1359
    have x1361 := (fr5 1361 (by decide)).trans x1361
    have x5127 := (fr5 5127 (by decide)).trans x5127
    have x7132 := (fr5 7132 (by decide)).trans x7132
    have x7248 := (fr5 7248 (by decide)).trans x7248
    have x7249 := (fr5 7249 (by decide)).trans x7249
    have x7250 := (fr5 7250 (by decide)).trans x7250
    have x7253 := (fr5 7253 (by decide)).trans x7253
    have x7258 := (fr5 7258 (by decide)).trans x7258
    have x7896 := (fr5 7896 (by decide)).trans x7896
    cases hc : scmpi .ne .b (addi v.nb 1) (-1)
    · rw [hc] at p5
      simp only [Bool.false_eq_true, ↓reduceIte] at p5 ⊢
      refine sc4_good_pe hp (v0 := v) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      exacts [rfl, rfl, p5, f5, s5, a5, hst, x1215, x441, x5127, x1229, x1359,
        x7253, x7258]
    · rw [hc] at p5
      simp only [↓reduceIte] at p5 ⊢
      refine sc4_good_bias (v0 := v) (b := v.bt) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_
      exacts [rfl, rfl, rfl, p5, f5, s5, a5, hst, x1215, x441, x5127, x1226, x1229,
        x1359, x1361, x7248, x7249, x7250, x7253, x7258, x7132, x7896]

private theorem sc4_pwend_plain {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) : StepAtL (code p L g) (D.mk' (.pwend .plain) v) := by
  refine stepAt_of_tau Shard5.code_mbarWait_41 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨_, _, ok, _, _, rfl, rfl⟩ := fires_mbarWait_cont hf
  rcases t with ⟨pc0, regs, cf, sub0, acc0, f0⟩
  rcases hat with ⟨rfl, rfl, rfl, rfl, hst, hsr⟩
  have heq := sc4_upd (l := kPlainAll) (x := 9886) (regs := regs) (val := some (.pred ok))
    (by decide)
  refine stepTo rfl ?_
  cases ok
  · refine run_then Paths5.path_entry_815_ok
      (by pcc_sm [Paths5.path_entry_815, execLocalA_core]) ?_
    refine run_good Paths5.path_entry_816_ok ⟨_, by pcc_sm [Paths5.path_entry_816,
      execLocalA_core], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
    exact ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (fun r hr => heq r (by simp [kPlainAll, hr])),
      sc4_fr_plain (pc' := 7463) (t := ⟨7463, regs, cf, 0, [], none⟩)
        (t' := ⟨7463, Function.update regs 9886 (some (.pred false)), cf, 0, [], none⟩)
        hsr (fun _ _ h => h) heq⟩
  · simp only [↓reduceIte, afterRound, afterPlain, D.ite]
    have hst : StartRegs p L g ⟨7466, Function.update regs 9886 (some (.pred true)), cf, 0, [],
        none⟩ := startRegs_frame hst (fun r hr => heq r (by simp [kPlainAll, hr]))
    obtain ⟨h1, h2, h3, hq⟩ := hsr
    obtain ⟨-, -, -, -, -, -, -, -, -, -, q7133, q8692, q7253, q7254, q7258, -⟩ := hq
    have mv : ∀ r ∈ kPlainAll, ∀ x, regs r = x →
        Function.update regs 9886 (some (.pred true)) r = x := fun r hr x h => (heq r hr).trans h
    have x1215 := mv 1215 (by simp [kPlainAll]) _ (by simpa only [rS4_eq] using h1)
    have x441 := mv 441 (by simp [kPlainAll]) _ (by simpa only [rS4_eq] using h2)
    have x5127 := mv 5127 (by simp [kPlainAll]) _ (by simpa only [rS4_eq] using h3)
    have x7133 := mv 7133 (by simp [kPlainAll, kPlain]) _ (by simpa only [rS5_eq] using q7133)
    have x8692 := mv 8692 (by simp [kPlainAll, kPlain]) _ (by simpa only [rS5_eq] using q8692)
    have x7253 := mv 7253 (by simp [kPlainAll, kPlain]) _ (by simpa only [rS4c_eq] using q7253)
    have x7254 := mv 7254 (by simp [kPlainAll, kPlain]) _ (by simpa only [rS5_eq] using q7254)
    have x7258 := mv 7258 (by simp [kPlainAll, kPlain]) _ (by simpa only [rS4c_eq] using q7258)
    refine run_then Paths5.path_entry_815_ok
      (by pcc_sm [Paths5.path_entry_815, execLocalA_core]) ?_
    refine ctlSkip_good (keep := sc4_k6660) (lo := 7466) (hi := 7599) Shard5.shardCode_ok
      (by decide) (by decide +kernel) rfl rfl rfl rfl fun t1 p1 f1 s1 a1 fr1 => ?_
    have hst := startRegs_frame hst (fun r hr => fr1 r (by revert r; decide +kernel))
    have x441 := (fr1 441 (by decide)).trans x441
    have x1215 := (fr1 1215 (by decide)).trans x1215
    have x5127 := (fr1 5127 (by decide)).trans x5127
    have x7133 := (fr1 7133 (by decide)).trans x7133
    have x7253 := (fr1 7253 (by decide)).trans x7253
    have x7254 := (fr1 7254 (by decide)).trans x7254
    have x7258 := (fr1 7258 (by decide)).trans x7258
    have x8692 := (fr1 8692 (by decide)).trans x8692
    refine sc4_then (checkCodeTable_drop_take 133 3 Paths5.path_entry_817_ok)
      (sc4_k1 p1 f1 s1 a1 x7253 x7258 x7254) fun t2 p2 f2 s2 a2 fr2 q2 => ?_
    have hst := startRegs_frame hst (fun r hr => fr2 r (by revert r; decide +kernel))
    have x441 := (fr2 441 (by decide)).trans x441
    have x1215 := (fr2 1215 (by decide)).trans x1215
    have x5127 := (fr2 5127 (by decide)).trans x5127
    have x7133 := (fr2 7133 (by decide)).trans x7133
    have x8692 := (fr2 8692 (by decide)).trans x8692
    obtain ⟨x7253, x7258, x7254⟩ := q2
    refine sc4_then (checkCodeTable_drop_take 136 1 Paths5.path_entry_817_ok)
      (sc4_k2 p2 f2 s2 a2 x7254) fun t3 p3 f3 s3 a3 fr3 q3 => ?_
    have hst := startRegs_frame hst (fun r hr => fr3 r (by revert r; decide +kernel))
    have x441 := (fr3 441 (by decide)).trans x441
    have x1215 := (fr3 1215 (by decide)).trans x1215
    have x5127 := (fr3 5127 (by decide)).trans x5127
    have x7133 := (fr3 7133 (by decide)).trans x7133
    have x7253 := (fr3 7253 (by decide)).trans x7253
    have x7254 := (fr3 7254 (by decide)).trans x7254
    have x7258 := (fr3 7258 (by decide)).trans x7258
    have x8692 := (fr3 8692 (by decide)).trans x8692
    have x651 := q3
    refine ctlSkip_good (keep := sc4_kP2) (lo := 7603) (hi := 7604) Shard5.shardCode_ok
      (by decide) (by decide +kernel) p3 f3 s3 a3 fun t4 p4 f4 s4 a4 fr4 => ?_
    have hst := startRegs_frame hst (fun r hr => fr4 r (by revert r; decide +kernel))
    have x441 := (fr4 441 (by decide)).trans x441
    have x651 := (fr4 651 (by decide)).trans x651
    have x1215 := (fr4 1215 (by decide)).trans x1215
    have x5127 := (fr4 5127 (by decide)).trans x5127
    have x7133 := (fr4 7133 (by decide)).trans x7133
    have x7253 := (fr4 7253 (by decide)).trans x7253
    have x7254 := (fr4 7254 (by decide)).trans x7254
    have x7258 := (fr4 7258 (by decide)).trans x7258
    have x8692 := (fr4 8692 (by decide)).trans x8692
    refine sc4_then (sc4_ck_drop 138 Paths5.path_entry_817_ok)
      (sc4_k3 p4 f4 s4 a4 x651) fun t5 p5 f5 s5 a5 fr5 q5 => ?_
    have hst := startRegs_frame hst (fun r hr => fr5 r (by revert r; decide +kernel))
    have x441 := (fr5 441 (by decide)).trans x441
    have x1215 := (fr5 1215 (by decide)).trans x1215
    have x5127 := (fr5 5127 (by decide)).trans x5127
    have x7133 := (fr5 7133 (by decide)).trans x7133
    have x7253 := (fr5 7253 (by decide)).trans x7253
    have x7254 := (fr5 7254 (by decide)).trans x7254
    have x7258 := (fr5 7258 (by decide)).trans x7258
    have x8692 := (fr5 8692 (by decide)).trans x8692
    cases hc : scmpi .ne .b (addi v.pl 1) 0
    · rw [hc] at p5
      simp only [Bool.false_eq_true, ↓reduceIte] at p5 ⊢
      refine sc4_good_fin hp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      exacts [p5, f5, s5, a5, hst, x1215, x441, x5127, x7258]
    · rw [hc] at p5
      simp only [↓reduceIte] at p5 ⊢
      refine sc4_good_wsPlain ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      exacts [p5, f5, s5, a5, hst, x1215, x441, x5127, x7133, x8692, x7253, x7254,
        x7258]

private theorem stepAt_pwend {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (r : Rd) (v : V) : StepAtL (code p L g) (D.mk' (.pwend r) v) := by
  cases r
  · exact sc4_pwend_first hp v
  · exact sc4_pwend_bias hp v
  · exact sc4_pwend_plain hp v

/-! ### Family D (fd2): `fence`, `bsync`, `barr`, `narr` -/

private theorem fd2_keep {keep : List Nat} {f g : Nat → Option Value} {a : Nat}
    {x : Option Value} (ha : a ∉ keep) (h : ∀ r ∈ keep, f r = g r) :
    ∀ r ∈ keep, Function.update f a x r = g r := fun r hr => by
  rw [Function.update_of_ne (by rintro rfl; exact ha hr)]; exact h r hr

/-- Frame a keep-list through a chain of register updates at literal registers. -/
local macro "fd2_keep_tac" : tactic =>
  `(tactic| ((repeat (apply fd2_keep (by decide))); exact fun _ _ => rfl))

/-- Evaluate a chain of register updates at a register (literal or `base + 4 * i`). -/
local macro "fd2_upd" : tactic =>
  `(tactic| simp (disch := omega) only [Function.update_of_ne, Function.update_self])

private theorem fd2_tile {p : Params} {L : Launch} {g pc pc' : Nat} {v : V} {t t' : TState}
    (h : TileRegs p L g v pc t)
    (heq : ∀ r ∈ [1223, 1224, 1225, 1226, 1228, 2868, 2767, 2768], t'.regs r = t.regs r)
    (h8 : 3424 < pc' →
      (3424 < pc →
        t.regs 1229 = some (w32 (r169 p L g v)) ∧ t.regs 2770 = some (w32 (i32 0))) →
      t'.regs 1229 = some (w32 (r169 p L g v)) ∧ t'.regs 2770 = some (w32 (i32 0)))
    (h9 : 3445 < pc' → (3445 < pc → t.regs 2913 = some (w32 (ori (tmS L g) 32))) →
      t'.regs 2913 = some (w32 (ori (tmS L g) 32)))
    (h10 : 3480 < pc' → (3480 < pc → t.regs 2978 = some (w32 (ori (tmS L g) 96))) →
      t'.regs 2978 = some (w32 (ori (tmS L g) 96)))
    (h11 : 3582 < pc' →
      (3582 < pc → t.regs 3075 = some (w32 (sel (stg L g) (i32 12) (i32 11)))) →
      t'.regs 3075 = some (w32 (sel (stg L g) (i32 12) (i32 11))))
    (h12 : pc' = 3590 →
      (pc = 3590 → t.regs 3077 = some (w32 (sbS L g)) ∧ t.regs 3078 = some (w32 (i32 1))) →
      t'.regs 3077 = some (w32 (sbS L g)) ∧ t'.regs 3078 = some (w32 (i32 1)))
    (h13 : 3592 < pc' → (3592 < pc → t.regs 7132 = some (w32 (paramW p.scaleLog2Bits))) →
      t'.regs 7132 = some (w32 (paramW p.scaleLog2Bits))) :
    TileRegs p L g v pc' t' := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, g8, g9, g10, g11, g12, g13⟩
  simp only [TileRegs, rS4b_eq] at *
  exact ⟨(heq _ (by simp)).trans h0, (heq _ (by simp)).trans h1,
    (heq _ (by simp)).trans h2, (heq _ (by simp)).trans h3,
    (heq _ (by simp)).trans h4, (heq _ (by simp)).trans h5,
    (heq _ (by simp)).trans h6, (heq _ (by simp)).trans h7, fun x => h8 x g8,
    fun x => h9 x g9, fun x => h10 x g10, fun x => h11 x g11, fun x => h12 x g12,
    fun x => h13 x g13⟩

private theorem fd2_p1 {p : Params} {L : Launch} {g pc pc' : Nat} {t t' : TState}
    (h : P1Regs p L g pc t)
    (heq : ∀ r ∈ [7896, 3217, 3223, 3224, 3225, 3226], t'.regs r = t.regs r)
    (h6 : 4846 < pc' → (4846 < pc → t.regs 3927 = some (w32 (i32 1))) →
      t'.regs 3927 = some (w32 (i32 1)))
    (h7 : pc' = 4867 →
      (pc = 4867 → t.regs 3946 = some (w32 (sbS L g)) ∧ t.regs 3947 = some (w32 (i32 1))) →
      t'.regs 3946 = some (w32 (sbS L g)) ∧ t'.regs 3947 = some (w32 (i32 1)))
    (h8 : 4873 < pc' →
      (4873 < pc → t.regs 3948 = some (sbSi L g 192) ∧ t.regs 3949 = some (w32 (i32 0))) →
      t'.regs 3948 = some (sbSi L g 192) ∧ t'.regs 3949 = some (w32 (i32 0))) :
    P1Regs p L g pc' t' := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, g6, g7, g8⟩
  simp only [P1Regs, rS4b_eq] at *
  exact ⟨(heq _ (by simp)).trans h0, (heq _ (by simp)).trans h1,
    (heq _ (by simp)).trans h2, (heq _ (by simp)).trans h3,
    (heq _ (by simp)).trans h4, (heq _ (by simp)).trans h5, fun x => h6 x g6,
    fun x => h7 x g7, fun x => h8 x g8⟩

private theorem fd2_bias {p : Params} {L : Launch} {g pc pc' : Nat} {v : V} {t t' : TState}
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

private theorem fd2_plain {p : Params} {L : Launch} {g pc pc' : Nat} {v : V} {t t' : TState}
    (h : PlainRegs p L g v pc t)
    (heq : ∀ r ∈ [5126, 5176, 5177, 5180, 5181, 5182, 5183, 5184, 5185, 5187, 7133, 8692,
      7253, 7254, 7258], t'.regs r = t.regs r)
    (h15 : 6889 < pc' → (6889 < pc → t.regs 5518 = some (w32 (statA L g))) →
      t'.regs 5518 = some (w32 (statA L g)))
    (h16 : 7436 < pc' → (7436 < pc → t.regs 5781 = some (w32 (i32 1))) →
      t'.regs 5781 = some (w32 (i32 1)))
    (h17 : pc' = 7457 →
      (pc = 7457 → t.regs 5800 = some (w32 (sbS L g)) ∧ t.regs 5801 = some (w32 (i32 1))) →
      t'.regs 5800 = some (w32 (sbS L g)) ∧ t'.regs 5801 = some (w32 (i32 1)))
    (h18 : 7462 < pc' → (7462 < pc → t.regs 5802 = some (sbSi L g 192)) →
      t'.regs 5802 = some (sbSi L g 192)) :
    PlainRegs p L g v pc' t' := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, g15, g16,
    g17, g18⟩
  simp only [PlainRegs, rS4c_eq, rS5_eq] at *
  exact ⟨(heq _ (by simp)).trans h0, (heq _ (by simp)).trans h1,
    (heq _ (by simp)).trans h2, (heq _ (by simp)).trans h3,
    (heq _ (by simp)).trans h4, (heq _ (by simp)).trans h5,
    (heq _ (by simp)).trans h6, (heq _ (by simp)).trans h7,
    (heq _ (by simp)).trans h8, (heq _ (by simp)).trans h9,
    (heq _ (by simp)).trans h10, (heq _ (by simp)).trans h11,
    (heq _ (by simp)).trans h12, (heq _ (by simp)).trans h13,
    (heq _ (by simp)).trans h14, fun x => h15 x g15, fun x => h16 x g16, fun x => h17 x g17,
    fun x => h18 x g18⟩

/-- Discharge a guarded register fact preserved from the source site. -/
local macro "fd2_old" : tactic =>
  `(tactic| exact fun _ ho => by fd2_upd; exact ho (by dsimp only [D.mk']; decide))

/-- Discharge a guarded register fact whose guard is false at the target site. -/
local macro "fd2_no" : tactic =>
  `(tactic| exact fun h _ => absurd h (by dsimp only [D.mk']; decide))

/-- Transport an unguarded anchor-register fact through a chain of updates. -/
local macro "fd2_r " h:ident : tactic =>
  `(tactic| (simp only [rS4_eq, rS4b_eq] at $h:ident ⊢; fd2_upd; exact $h:ident))

private theorem fd2_mono {keep keep' : List Nat} {t t' : TState}
    (h : ∀ r ∈ keep, t'.regs r = t.regs r)
    (hs : ∀ r ∈ keep', r ∈ keep := by decide +kernel) :
    ∀ r ∈ keep', t'.regs r = t.regs r := fun r hr => h r (hs r hr)

private theorem fd2_mbar_keep {keep : List Nat} {t : TState} {d : Nat} (hd : d ∉ keep) :
    ∀ r ∈ keep, (PTX.next (mbarStateDest t (some d))).regs r = t.regs r := fun _ hr =>
  Function.update_of_ne (by rintro rfl; exact hd hr) _ _

/-- Frame a keep-list through a chain of updates on top of an existing frame `h`. -/
local macro "fd2_keep_from " h:term : tactic =>
  `(tactic| ((repeat (apply fd2_keep (by decide))); exact $h))


private theorem fd2_trans {K K' : List Nat} {t2 s : TState} {f : Nat → Option Value}
    (h1 : ∀ r ∈ K', t2.regs r = s.regs r) (h2 : ∀ r ∈ K, s.regs r = f r)
    (hs : ∀ r ∈ K, r ∈ K' := by decide +kernel) : ∀ r ∈ K, t2.regs r = f r :=
  fun r hr => (h1 r (hs r hr)).trans (h2 r hr)


private theorem fd2_monoF {keep keep' : List Nat} {f g : Nat → Option Value}
    (h : ∀ r ∈ keep, f r = g r)
    (hs : ∀ r ∈ keep', r ∈ keep := by decide +kernel) :
    ∀ r ∈ keep', f r = g r := fun r hr => h r (hs r hr)


private theorem fd2_fence_false {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.fence false) v) := by
  refine stepAt_of_tau Shard4.code_fence_1 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨-, hu⟩ := site_fence_proxy Shard4.code_fence_1 Shard4.code_fence_1 hf
  obtain rfl := Option.some.inj hu
  refine stepTo (d' := D.mk' (.bsync false) v) rfl ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, hstg, hti⟩ := hat
  have hstg' : t.regs 481 = some (.pred (stg L g)) := by simpa only [rS4_eq] using hstg.1
  cases t; dsimp only at hpc hf0 hs ha hstg'; subst hpc hf0 hs ha
  refine run_good Paths4.path_entry_738_ok
    ⟨_, by pcc_sm [Paths4.path_entry_738, hstg'], ?_, inv_mk _ rfl⟩
  refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by fd2_keep_tac), by fd2_r h1215,
    by fd2_r h441, stageRegs_frame hstg (by fd2_keep_tac),
    fd2_tile hti (by fd2_keep_tac) (by fd2_old) (by fd2_old) (by fd2_old)
      (fun _ _ => by fd2_upd) (by fd2_no) (by fd2_no)⟩

private theorem fd2_fence_true {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.fence true) v) := by
  refine stepAt_of_tau Shard4.code_fence_2 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨-, hu⟩ := site_fence_proxy Shard4.code_fence_2 Shard4.code_fence_2 hf
  obtain rfl := Option.some.inj hu
  refine stepTo (d' := D.mk' (.bsync true) v) rfl ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, h5127, h1226, h1229, hb⟩ := hat
  have hstg' : t.regs 631 = some (.pred (stg L g)) := by simpa only [rS4c_eq] using hb.1
  cases t; dsimp only at hpc hf0 hs ha hstg'; subst hpc hf0 hs ha
  refine run_good Paths4.path_entry_780_ok
    ⟨_, by pcc_sm [Paths4.path_entry_780, hstg'], ?_, inv_mk _ rfl⟩
  refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by fd2_keep_tac), by fd2_r h1215,
    by fd2_r h441, by fd2_r h5127, by fd2_r h1226, by fd2_r h1229,
    fd2_bias hb (by fd2_keep_tac) (fun _ => by fd2_upd) (by fd2_old) (by fd2_old)
      (fun _ _ => by fd2_upd) (by fd2_no) (by fd2_no) (by fd2_no)
      (by fd2_no) (by fd2_no) (by fd2_no) (by fd2_no)⟩

private theorem stepAt_fence {p : Params} {L : Launch} {g : Nat} (b : Bool) (v : V) :
    StepAtL (code p L g) (D.mk' (.fence b) v) := by
  cases b
  · exact fd2_fence_false v
  · exact fd2_fence_true v

/-- Registers of the first round preserved from `bsync false`/`barr false` to `narr .first`. -/
private def fd2_kF : List Nat :=
  [1215, 441] ++ kStart ++ [1223, 1224, 1225, 1226, 1228, 2868, 2767, 2768, 1229, 2770, 2913,
    2978, 3075, 3077, 3078] ++ kStage

private theorem fd2_skF1 :
    checkCtlSkip Shard4.shardCode Shard4.basePc 3593 3596 (kFirstAll ++ [7135]) = true := by
  decide +kernel
private theorem fd2_skF2 :
    checkCtlSkip Shard4.shardCode Shard4.basePc 3597 3850 kFirstAll = true := by decide +kernel
private theorem fd2_skF3 :
    checkCtlSkip Shard4.shardCode Shard4.basePc 3863 4397 kFirstAll = true := by decide +kernel

private theorem fd2_barrF_tail {p : Params} {L : Launch} {m : Mem0} {g : Nat} {v : V}
    {t0 : TState} (hp : Pre p L m) (hpc : t0.pc = 3591) (hf : t0.fault = none)
    (hs : t0.sub = 0) (ha : t0.acc = []) (hst : StartRegs p L g t0)
    (h1215 : t0.regs (dstAt 3104) = some (w32 (laneW L g)))
    (h441 : t0.regs (dstAt 3117) = some (.pred (skipFirst p L g)))
    (hstg : StageRegs L g t0) (hti : TileRegs p L g v 3583 t0) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0 t' ∧
      GoodF (code p L g) (D.mk' (.narr .first) v) t' := by
  have hp14 := param14_eq hp
  have hp12 := param12_eq hp
  have hcta : t0.regs 1062 = some (b32 (g % L.block / 32)) := by
    simpa only [rStart_eq] using hst.1
  have hsb : t0.regs 2535 = some (b32 L.sharedBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.1
  cases t0 with | mk pc0 regs0 cf0 sub0 acc0 fault0 =>
  dsimp only at hpc hf hs ha hcta hsb; subst hpc hf hs ha
  refine run_then (checkCodeTable_drop_take 0 2 Paths4.path_entry_741_ok)
    (by pcc_sm [Paths4.path_entry_741, hp14, hp12]) ?_
  refine ctlSkip_good Shard4.shardCode_ok (lo := 3593) (hi := 3596)
    (keep := kFirstAll ++ [7135]) (by decide) fd2_skF1 rfl rfl rfl rfl
    fun t2 hpc2 hf2 hs2 ha2 hreg2 => ?_
  have hK2 := fd2_trans (K := fd2_kF) (f := regs0) hreg2 (by fd2_keep_tac)
  have h7135 : t2.regs 7135 = some (w32 (paramW p.invScaleBits)) :=
    (hreg2 7135 (by decide)).trans (by fd2_upd; rfl)
  have h7132 : t2.regs 7132 = some (w32 (paramW p.scaleLog2Bits)) :=
    (hreg2 7132 (by decide)).trans (by fd2_upd; rfl)
  have hcta2 : t2.regs 1062 = some (b32 (g % L.block / 32)) :=
    (hreg2 1062 (by decide)).trans (by fd2_upd; exact hcta)
  have hsb2 : t2.regs 2535 = some (b32 L.sharedBase) :=
    (hreg2 2535 (by decide)).trans (by fd2_upd; exact hsb)
  cases t2 with | mk pc2 regs2 cf2 sub2 acc2 fault2 =>
  dsimp only at hpc2 hf2 hs2 ha2 h7135 h7132 hcta2 hsb2; subst hpc2 hf2 hs2 ha2
  refine run_then (checkCodeTable_drop_take 5 1 Paths4.path_entry_741_ok)
    (by pcc_sm [Paths4.path_entry_741, h7135]) ?_
  refine ctlSkip_good Shard4.shardCode_ok (lo := 3597) (hi := 3850)
    (keep := kFirstAll) (by decide) fd2_skF2 rfl rfl rfl rfl
    fun t3 hpc3 hf3 hs3 ha3 hreg3 => ?_
  have hK3 := fd2_trans (K := fd2_kF) (f := regs0) hreg3 (by fd2_keep_from hK2)
  have h7132_3 : t3.regs 7132 = some (w32 (paramW p.scaleLog2Bits)) :=
    (hreg3 7132 (by decide)).trans (by fd2_upd; exact h7132)
  have h7896 : t3.regs 7896 =
      some (joinValue (w32 (paramW p.invScaleBits)) (w32 (paramW p.invScaleBits))) :=
    (hreg3 7896 (by decide)).trans (by fd2_upd)
  have hcta3 : t3.regs 1062 = some (b32 (g % L.block / 32)) :=
    (hreg3 1062 (by decide)).trans (by fd2_upd; exact hcta2)
  have hsb3 : t3.regs 2535 = some (b32 L.sharedBase) :=
    (hreg3 2535 (by decide)).trans (by fd2_upd; exact hsb2)
  cases t3 with | mk pc3 regs3 cf3 sub3 acc3 fault3 =>
  dsimp only at hpc3 hf3 hs3 ha3 h7132_3 h7896 hcta3 hsb3; subst hpc3 hf3 hs3 ha3
  refine run_then (checkCodeTable_drop_take 259 13 Paths4.path_entry_741_ok)
    (by pcc_sm [Paths4.path_entry_741, hcta3, hsb3]) ?_
  refine ctlSkip_good Shard4.shardCode_ok (lo := 3863) (hi := 4397)
    (keep := kFirstAll) (by decide) fd2_skF3 rfl rfl rfl rfl
    fun t4 hpc4 hf4 hs4 ha4 hreg4 => ?_
  have hK4 := fd2_trans (K := fd2_kF) (f := regs0) hreg4 (by fd2_keep_from hK3)
  have h7132_4 : t4.regs 7132 = some (w32 (paramW p.scaleLog2Bits)) :=
    (hreg4 7132 (by decide)).trans (by fd2_upd; exact h7132_3)
  have h7896_4 : t4.regs 7896 =
      some (joinValue (w32 (paramW p.invScaleBits)) (w32 (paramW p.invScaleBits))) :=
    (hreg4 7896 (by decide)).trans (by fd2_upd; exact h7896)
  have h3217 : t4.regs 3217 = some (w32 (sbS L g)) :=
    (hreg4 3217 (by decide)).trans (by
      fd2_upd; simp [sbS, stg, add32, sel16, scmpi, compare, sbW, w32, r32, i32, truncBits])
  have h3223 : t4.regs 3223 = some (w32 (ori (tmS L g) 64)) :=
    (hreg4 3223 (by decide)).trans (by
      fd2_upd
      simp [ori, tmS, stg, or32, andi, shl, sel, scmpi, compare, tidW, w32, r32, i32, truncBits])
  have h3224 : t4.regs 3224 = some (w32 (ori (tmS L g) 112)) :=
    (hreg4 3224 (by decide)).trans (by
      fd2_upd
      simp [ori, tmS, stg, or32, andi, shl, sel, scmpi, compare, tidW, w32, r32, i32, truncBits])
  have h3225 : t4.regs 3225 = some (w32 (ori (tmS L g) 96)) :=
    (hreg4 3225 (by decide)).trans (by
      fd2_upd
      simp [ori, tmS, stg, or32, andi, shl, sel, scmpi, compare, tidW, w32, r32, i32, truncBits])
  have h3226 : t4.regs 3226 = some (w32 (ori (tmS L g) 80)) :=
    (hreg4 3226 (by decide)).trans (by
      fd2_upd
      simp [ori, tmS, stg, or32, andi, shl, sel, scmpi, compare, tidW, w32, r32, i32, truncBits])
  refine ⟨t4, .refl, .inl ⟨⟨hpc4, hf4, hs4, ha4, startRegs_frame hst (fd2_mono hK4), ?_, ?_,
    stageRegs_frame hstg (fd2_mono hK4), ?_, ?_⟩, .inl ⟨rfl, rfl, rfl⟩⟩⟩
  · simp only [rS4_eq] at h1215 ⊢; exact (hK4 1215 (by decide)).trans h1215
  · simp only [rS4_eq] at h441 ⊢; exact (hK4 441 (by decide)).trans h441
  · exact fd2_tile hti (fd2_mono hK4)
      (fun _ ho => ⟨(hK4 1229 (by decide)).trans (ho (by decide)).1,
        (hK4 2770 (by decide)).trans (ho (by decide)).2⟩)
      (fun _ ho => (hK4 2913 (by decide)).trans (ho (by decide)))
      (fun _ ho => (hK4 2978 (by decide)).trans (ho (by decide)))
      (fun _ ho => (hK4 3075 (by decide)).trans (ho (by decide)))
      (fun h _ => absurd h (by dsimp only [D.mk']; decide)) (fun _ _ => h7132_4)
  · simp only [P1Regs, rS4b_eq]
    exact ⟨h7896_4, h3217, h3223, h3224, h3225, h3226,
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩



/-- Bias-round registers kept from `bsync true`/`barr true` to `stat false`. -/
private def fd2_kB : List Nat :=
  [1215, 441, 5127, 1226, 1229] ++ kStart ++ [631, 632, 1359, 1361, 3964, 3965, 3970, 3971,
    3972, 3973, 3976, 3977, 4037, 4170, 4235, 4237, 4238, 7248, 7249, 7250, 7253, 7258, 7132,
    7896] ++ (List.range 14).map (fun i => 3982 + 4 * i)

private theorem fd2_skB1 :
    checkCtlSkip Shard4.shardCode Shard4.basePc 5279 5440 kBiasAll = true := by decide +kernel
private theorem fd2_skB2 :
    checkCtlSkip Shard5.shardCode Shard5.basePc 5440 5535 kBiasAll = true := by decide +kernel
private theorem fd2_skB3 :
    checkCtlSkip Shard5.shardCode Shard5.basePc 5536 5675 kBiasAll = true := by decide +kernel

private theorem fd2_step5535 {L : Launch} {g : Nat} {regs : Nat → Option Value}
    {cf : Option Bool} {B R : BitVec 64} (hb : regs 7249 = some (w32 B))
    (hr : regs 1361 = some (w32 R)) :
    execPath Assumptions.all L g ((Paths4.path_entry_783.drop 256).take 1)
        ⟨5535, regs, cf, 0, [], none⟩ =
      some ⟨5536, Function.update regs 634 (some (.pred (scmp .lt .u B R))), cf, 0, [],
        none⟩ := by
  pcc_sm [Paths4.path_entry_783, hb, hr]
  simp [execPath, scmp, compare]

private theorem fd2_barrT_tail {p : Params} {L : Launch} {g : Nat} {v : V}
    {t0 : TState} (hpc : t0.pc = 5279) (hf : t0.fault = none)
    (hs : t0.sub = 0) (ha : t0.acc = []) (hst : StartRegs p L g t0)
    (h1215 : t0.regs (dstAt 3104) = some (w32 (laneW L g)))
    (h441 : t0.regs (dstAt 3117) = some (.pred (skipFirst p L g)))
    (h5127 : t0.regs (dstAt 3282) = some (w32 (nbW L g)))
    (h1226 : t0.regs (dstAt 3398) = some (w32 (r166 p L g v)))
    (h1229 : t0.regs (dstAt 3423) = some (w32 (r169 p L g v)))
    (hbi : BiasRegs p L g v 5271 t0) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0 t' ∧
      GoodF (code p L g) (D.mk' (.stat false) v) t' := by
  cases t0 with | mk pc0 regs0 cf0 sub0 acc0 fault0 =>
  dsimp only at hpc hf hs ha; subst hpc hf hs ha
  refine ctlSkip_good Shard4.shardCode_ok (lo := 5279) (hi := 5440) (keep := kBiasAll)
    (by decide) fd2_skB1 rfl rfl rfl rfl fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
  refine ctlSkip_good Shard5.shardCode_ok (lo := 5440) (hi := 5535) (keep := kBiasAll)
    (by decide) fd2_skB2 hpc1 hf1 hs1 ha1 fun t2 hpc2 hf2 hs2 ha2 hreg2 => ?_
  have hK2 : ∀ r ∈ fd2_kB, t2.regs r = regs0 r := fd2_trans hreg2 (fd2_mono hreg1)
  have hbt : t2.regs 7249 = some (w32 v.bt) :=
    (hK2 7249 (by decide)).trans (by simpa only [rS4c_eq] using hbi.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hr301 : t2.regs 1361 = some (w32 (r301 p L g v)) :=
    (hK2 1361 (by decide)).trans (by simpa only [rS4c_eq] using hbi.2.2.2.1)
  cases t2 with | mk pc2 regs2 cf2 sub2 acc2 fault2 =>
  dsimp only at hpc2 hf2 hs2 ha2 hbt hr301 hK2; subst hpc2 hf2 hs2 ha2
  refine run_then (checkCodeTable_drop_take 256 1 Paths4.path_entry_783_ok)
    (fd2_step5535 hbt hr301) ?_
  refine ctlSkip_good Shard5.shardCode_ok (lo := 5536) (hi := 5675) (keep := kBiasAll)
    (by decide) fd2_skB3 rfl rfl rfl rfl fun t3 hpc3 hf3 hs3 ha3 hreg3 => ?_
  have h634 : t3.regs 634 = some (.pred (scmp .lt .u v.bt (r301 p L g v))) :=
    (hreg3 634 (by decide)).trans (by fd2_upd)
  have hK3 : ∀ r ∈ fd2_kB, t3.regs r = regs0 r := fd2_trans hreg3 (by fd2_keep_from hK2)
  have hcta3 : t3.regs 1062 = some (b32 (g % L.block / 32)) :=
    (hK3 1062 (by decide)).trans (by simpa only [rStart_eq] using hst.1)
  have hsb3 : t3.regs 2535 = some (b32 L.sharedBase) :=
    (hK3 2535 (by decide)).trans (by simpa only [rStart_eq] using hst.2.2.2.2.1)
  cases t3 with | mk pc3 regs3 cf3 sub3 acc3 fault3 =>
  dsimp only at hpc3 hf3 hs3 ha3 h634 hK3 hcta3 hsb3; subst hpc3 hf3 hs3 ha3
  refine run_good (checkCodeTable_drop_take 396 7 Paths4.path_entry_783_ok)
    ⟨_, by pcc_sm [Paths4.path_entry_783, hcta3, hsb3], ?_, inv_mk _ rfl⟩
  have hK : ∀ r ∈ fd2_kB, regs3 r = regs0 r := hK3
  refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by fd2_keep_from (fd2_monoF hK)), ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · simp only [rS4_eq] at h1215 ⊢; fd2_upd; exact (hK 1215 (by decide)).trans h1215
  · simp only [rS4_eq] at h441 ⊢; fd2_upd; exact (hK 441 (by decide)).trans h441
  · simp only [rS4_eq] at h5127 ⊢; fd2_upd; exact (hK 5127 (by decide)).trans h5127
  · simp only [rS4b_eq] at h1226 ⊢; fd2_upd; exact (hK 1226 (by decide)).trans h1226
  · simp only [rS4b_eq] at h1229 ⊢; fd2_upd; exact (hK 1229 (by decide)).trans h1229
  · refine fd2_bias hbi (by fd2_keep_from (fd2_monoF hK)) (fun i => ?_)
      (fun _ ho => by fd2_upd; exact (hK 3965 (by decide)).trans (ho (by decide)))
      (fun _ ho => by fd2_upd; exact (hK 4170 (by decide)).trans (ho (by decide)))
      (fun _ ho => by fd2_upd; exact (hK 4235 (by decide)).trans (ho (by decide)))
      (fun h _ => absurd h (by simp [Site.pc])) (fun _ _ => by fd2_upd; exact h634)
      (fun _ _ => ⟨by fd2_upd; simp [stg, scmpi, compare, r32, i32, truncBits],
        by fd2_upd; simp [statA, stg, add32, shl, or32, andi, sel, scmpi, compare, sbW, w32,
          r32, i32, truncBits]⟩)
      (fun h _ => absurd h (by simp [Site.pc])) (fun h _ => absurd h (by simp [Site.pc]))
      (fun h _ => absurd h (by simp [Site.pc])) (fun h _ => absurd h (by simp [Site.pc]))
    fd2_upd
    exact hK _ (by
      simp only [fd2_kB, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inr ⟨i.val, i.isLt, rfl⟩)


/-- Close a decidable side condition that may mention a canonical `D.mk'` site. -/
local macro "fd2_dec" : tactic =>
  `(tactic| first | decide | (dsimp only [D.mk']; decide) | simp [Site.pc])

private theorem fd2_bsync_false {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) : StepAtL (code p L g) (D.mk' (.bsync false) v) := by
  refine stepAt_of_tau Shard4.code_bar_4 rfl rfl fun {t e u} hat _ hf => ?_
  obtain rfl := fires_barSyncN_cont hf
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, hstg, hti⟩ := hat
  have h482 : t.regs 482 = some (.pred (scmpi .ne .b (andi (tidW L g) 31) 0)) := by
    simpa only [rS4_eq] using hstg.2.1
  have hcta : t.regs 1062 = some (b32 (g % L.block / 32)) := by
    simpa only [rStart_eq] using hst.1
  have hsb : t.regs 2535 = some (b32 L.sharedBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.1
  cases t; dsimp only at hpc hf0 hs ha h482 hcta hsb; subst hpc hf0 hs ha
  cases hc : scmpi .ne .b (andi (tidW L g) 31) 0
  · rw [hc] at h482
    refine stepTo (d' := D.mk' (.barr false) v) (by simp [succ, D.ite, hc]) ?_
    refine run_good (PTX.V5.Cert.checkCodeTable_append Paths4.path_entry_739_ok
      Paths4.path_entry_740_ok) ⟨_, by pcc_sm [Paths4.path_entry_739, Paths4.path_entry_740,
        h482, hcta, hsb], ?_, inv_mk _ rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by fd2_keep_tac), by fd2_r h1215,
      by fd2_r h441, stageRegs_frame hstg (by fd2_keep_tac),
      fd2_tile hti (by fd2_keep_tac) (by fd2_old) (by fd2_old) (by fd2_old) (by fd2_old)
        (fun _ _ => ⟨by fd2_upd; simp [sbS, stg, add32, sel16, scmpi, compare, sbW, w32, r32,
          i32, truncBits], by fd2_upd⟩) (by fd2_no)⟩
  · rw [hc] at h482
    refine stepTo (d' := D.mk' (.narr .first) v) (by simp [succ, D.ite, hc]) ?_
    refine run_then Paths4.path_entry_739_ok (by pcc_sm [Paths4.path_entry_739, h482]) ?_
    exact fd2_barrF_tail hp rfl rfl rfl rfl hst h1215 h441 hstg hti

private theorem fd2_bsync_true {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.bsync true) v) := by
  refine stepAt_of_tau Shard4.code_bar_7 rfl rfl fun {t e u} hat _ hf => ?_
  obtain rfl := fires_barSyncN_cont hf
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, h5127, h1226, h1229, hb⟩ := hat
  have h632 : t.regs 632 = some (.pred (scmpi .ne .b (andi (tidW L g) 31) 0)) := by
    simpa only [rS4c_eq] using hb.2.1
  have hcta : t.regs 1062 = some (b32 (g % L.block / 32)) := by
    simpa only [rStart_eq] using hst.1
  have hsb : t.regs 2535 = some (b32 L.sharedBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.1
  cases t; dsimp only at hpc hf0 hs ha h632 hcta hsb; subst hpc hf0 hs ha
  cases hc : scmpi .ne .b (andi (tidW L g) 31) 0
  · rw [hc] at h632
    refine stepTo (d' := D.mk' (.barr true) v) (by simp [succ, D.ite, hc]) ?_
    refine run_good (PTX.V5.Cert.checkCodeTable_append Paths4.path_entry_781_ok
      Paths4.path_entry_782_ok) ⟨_, by pcc_sm [Paths4.path_entry_781, Paths4.path_entry_782,
        h632, hcta, hsb], ?_, inv_mk _ rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by fd2_keep_tac), by fd2_r h1215,
      by fd2_r h441, by fd2_r h5127, by fd2_r h1226, by fd2_r h1229,
      fd2_bias hb (by fd2_keep_tac) (fun _ => by fd2_upd) (by fd2_old) (by fd2_old)
        (by fd2_old) (fun _ _ => ⟨by fd2_upd; simp [sbS, stg, add32, sel16, scmpi, compare,
          sbW, w32, r32, i32, truncBits], by fd2_upd⟩) (by fd2_no) (by fd2_no) (by fd2_no)
        (by fd2_no) (by fd2_no) (by fd2_no)⟩
  · rw [hc] at h632
    refine stepTo (d' := D.mk' (.stat false) v) (by simp [succ, D.ite, hc]) ?_
    refine run_then Paths4.path_entry_781_ok (by pcc_sm [Paths4.path_entry_781, h632]) ?_
    exact fd2_barrT_tail rfl rfl rfl rfl hst h1215 h441 h5127 h1226 h1229 hb

private theorem stepAt_bsync {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (b : Bool) (v : V) : StepAtL (code p L g) (D.mk' (.bsync b) v) := by
  cases b
  · exact fd2_bsync_false hp v
  · exact fd2_bsync_true v

private theorem fd2_barr_false {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) : StepAtL (code p L g) (D.mk' (.barr false) v) := by
  refine stepAt_of_tau Shard4.code_mbarArrive_10 rfl rfl fun {t e u} hat _ hf => ?_
  obtain rfl := fires_mbarArrive_cont hf
  refine stepTo (d' := D.mk' (.narr .first) v) rfl ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, hstg, hti⟩ := hat
  simp only [rS4_eq] at h1215 h441
  refine fd2_barrF_tail hp (by simp only [PTX.next, mbarStateDest]; rw [hpc]; rfl)
    (by simpa only [PTX.next, mbarStateDest] using hf0)
    (by simp only [PTX.next, mbarStateDest]; exact hs)
    (by simpa only [PTX.next, mbarStateDest] using ha)
    (startRegs_frame hst (fd2_mbar_keep (by decide))) ?_ ?_
    (stageRegs_frame hstg (fd2_mbar_keep (by decide)))
    (tileRegs_frame hti (pc' := 3583) (by fd2_dec) (fd2_mbar_keep (by decide)))
  · simp only [rS4_eq]
    exact (fd2_mbar_keep (keep := [1215]) (by decide) 1215 (by simp)).trans h1215
  · simp only [rS4_eq]
    exact (fd2_mbar_keep (keep := [441]) (by decide) 441 (by simp)).trans h441

private theorem fd2_barr_true {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.barr true) v) := by
  refine stepAt_of_tau Shard4.code_mbarArrive_13 rfl rfl fun {t e u} hat _ hf => ?_
  obtain rfl := fires_mbarArrive_cont hf
  refine stepTo (d' := D.mk' (.stat false) v) rfl ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, h5127, h1226, h1229, hb⟩ := hat
  simp only [rS4_eq, rS4b_eq] at h1215 h441 h5127 h1226 h1229
  refine fd2_barrT_tail (by simp only [PTX.next, mbarStateDest]; rw [hpc]; rfl)
    (by simpa only [PTX.next, mbarStateDest] using hf0)
    (by simp only [PTX.next, mbarStateDest]; exact hs)
    (by simpa only [PTX.next, mbarStateDest] using ha)
    (startRegs_frame hst (fd2_mbar_keep (by decide))) ?_ ?_ ?_ ?_ ?_
    (biasRegs_frame hb (pc' := 5271) (by fd2_dec) (fd2_mbar_keep (by decide)))
  · simp only [rS4_eq]
    exact (fd2_mbar_keep (keep := [1215]) (by decide) 1215 (by simp)).trans h1215
  · simp only [rS4_eq]
    exact (fd2_mbar_keep (keep := [441]) (by decide) 441 (by simp)).trans h441
  · simp only [rS4_eq]
    exact (fd2_mbar_keep (keep := [5127]) (by decide) 5127 (by simp)).trans h5127
  · simp only [rS4b_eq]
    exact (fd2_mbar_keep (keep := [1226]) (by decide) 1226 (by simp)).trans h1226
  · simp only [rS4b_eq]
    exact (fd2_mbar_keep (keep := [1229]) (by decide) 1229 (by simp)).trans h1229

private theorem stepAt_barr {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (b : Bool) (v : V) : StepAtL (code p L g) (D.mk' (.barr b) v) := by
  cases b
  · exact fd2_barr_false hp v
  · exact fd2_barr_true v

private theorem fd2_skAF1 :
    checkCtlSkip Shard4.shardCode Shard4.basePc 4398 4510 kFirstAll = true := by decide +kernel
private theorem fd2_skAF2 :
    checkCtlSkip Shard4.shardCode Shard4.basePc 4510 4620 kFirstAll = true := by decide +kernel
private theorem fd2_skAF3 :
    checkCtlSkip Shard4.shardCode Shard4.basePc 4620 4730 kFirstAll = true := by decide +kernel
private theorem fd2_skAF4 :
    checkCtlSkip Shard4.shardCode Shard4.basePc 4730 4826 kFirstAll = true := by decide +kernel

private theorem fd2_narr_first {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.narr .first) v) := by
  refine stepAt_of_tau Shard4.code_bar_5 rfl rfl fun {t e u} hat _ hf => ?_
  obtain rfl := fires_barArrive_cont hf
  refine stepTo rfl ?_
  have hsr := hat.2.2.2.2.2
  refine ctlSkip_good Shard4.shardCode_ok (lo := 4398) (hi := 4510) (keep := kFirstAll)
    (by decide) fd2_skAF1 (by simp [PTX.next, hat.1]; decide) hat.2.1 hat.2.2.1 hat.2.2.2.1
    fun ta hpca hfa hsa haa hrega => ?_
  refine ctlSkip_good Shard4.shardCode_ok (lo := 4510) (hi := 4620) (keep := kFirstAll)
    (by decide) fd2_skAF2 hpca hfa hsa haa fun tb hpcb hfb hsb hab hregb => ?_
  refine ctlSkip_good Shard4.shardCode_ok (lo := 4620) (hi := 4730) (keep := kFirstAll)
    (by decide) fd2_skAF3 hpcb hfb hsb hab fun tc hpcc hfc hsc hac hregc => ?_
  refine ctlSkip_good Shard4.shardCode_ok (lo := 4730) (hi := 4826) (keep := kFirstAll)
    (by decide) fd2_skAF4 hpcc hfc hsc hac fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
  have hkeep : ∀ r ∈ kFirstAll, t1.regs r = t.regs r := fun r hr =>
    (hreg1 r hr).trans ((hregc r hr).trans ((hregb r hr).trans (hrega r hr)))
  refine ⟨t1, .refl, .inl ⟨⟨hpc1, hf1, hs1, ha1,
    startRegs_frame hat.2.2.2.2.1 (fun r hr => hkeep r (by simp [kFirstAll, hr])),
    by rw [rS4_eq.1]
       exact (hkeep 1215 (by simp [kFirstAll])).trans (by simpa [rS4_eq] using hsr.1),
    by rw [rS4_eq.2.1]
       exact (hkeep 441 (by simp [kFirstAll])).trans (by simpa [rS4_eq] using hsr.2.1),
    stageRegs_frame hsr.2.2.1 (fun r hr => hkeep r (by simp [kFirstAll, hr])),
    tileRegs_frame hsr.2.2.2.1 (by dsimp only [D.mk']; decide)
      (fun r hr => hkeep r (by simp [kFirstAll, hr])),
    p1Regs_frame hsr.2.2.2.2 (by dsimp only [D.mk']; decide)
      (fun r hr => hkeep r (by simp [kFirstAll, hr]))⟩,
    .inl ⟨rfl, rfl, rfl⟩⟩⟩



private theorem fd2_skN1 :
    checkCtlSkip Shard5.shardCode Shard5.basePc 5684 5815 kBiasAll = true := by decide +kernel
private theorem fd2_skN2 :
    checkCtlSkip Shard5.shardCode Shard5.basePc 5816 5976 kBiasAll = true := by decide +kernel
private theorem fd2_skN3 :
    checkCtlSkip Shard5.shardCode Shard5.basePc 5977 6299 kBiasAll = true := by decide +kernel
private theorem fd2_skN4 :
    checkCtlSkip Shard5.shardCode Shard5.basePc 6308 6508 kBiasAll = true := by decide +kernel

private theorem fd2_narrB_merge {p : Params} {L : Launch} {g : Nat} {v : V} {t t2 : TState}
    (hst : StartRegs p L g t)
    (h1215 : t.regs (dstAt 3104) = some (w32 (laneW L g)))
    (h441 : t.regs (dstAt 3117) = some (.pred (skipFirst p L g)))
    (h5127 : t.regs (dstAt 3282) = some (w32 (nbW L g)))
    (h1226 : t.regs (dstAt 3398) = some (w32 (r166 p L g v)))
    (h1229 : t.regs (dstAt 3423) = some (w32 (r169 p L g v)))
    (hb : BiasRegs p L g v 5683 t)
    (hpc : t2.pc = 6299) (hf : t2.fault = none) (hs : t2.sub = 0) (ha : t2.acc = [])
    (hk : ∀ r ∈ kBiasAll, t2.regs r = t.regs r) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t2 t' ∧
      GoodF (code p L g) (D.mk' (.pst .bias 0) v) t' := by
  have h637 : t2.regs 637 = some (.pred (stg L g)) := by
    have := (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)).1
    simp only [rS5_eq] at this
    exact (hk 637 (by decide)).trans this
  cases t2 with | mk pc2 regs2 cf2 sub2 acc2 fault2 =>
  dsimp only at hpc hf hs ha h637; subst hpc hf hs ha
  refine run_then (checkCodeTable_drop_take 0 9 Paths5.path_entry_787_ok)
    (by pcc_sm [Paths5.path_entry_787, h637]) ?_
  refine ctlSkip_good Shard5.shardCode_ok (lo := 6308) (hi := 6508) (keep := kBiasAll)
    (by decide) fd2_skN4 rfl rfl rfl rfl fun t3 hpc3 hf3 hs3 ha3 hreg3 => ?_
  have hK : ∀ r ∈ fd2_kB, t3.regs r = t.regs r :=
    fd2_trans hreg3 (by fd2_keep_from (fd2_monoF hk))
  have hold : ∀ r ∈ [634, 637, 4571], t3.regs r = t.regs r :=
    fd2_trans hreg3 (by fd2_keep_from (fd2_monoF hk))
  refine ⟨t3, .refl, .inl ⟨⟨hpc3, hf3, hs3, ha3, startRegs_frame hst (fd2_monoF hK), ?_, ?_,
    ?_, ?_, ?_, ?_⟩, .inl ⟨rfl, rfl, rfl⟩⟩⟩
  · simp only [rS4_eq] at h1215 ⊢; exact (hK 1215 (by decide)).trans h1215
  · simp only [rS4_eq] at h441 ⊢; exact (hK 441 (by decide)).trans h441
  · simp only [rS4_eq] at h5127 ⊢; exact (hK 5127 (by decide)).trans h5127
  · simp only [rS4b_eq] at h1226 ⊢; exact (hK 1226 (by decide)).trans h1226
  · simp only [rS4b_eq] at h1229 ⊢; exact (hK 1229 (by decide)).trans h1229
  · refine fd2_bias hb (fd2_monoF hK) (fun i => hK _ (by
        simp only [fd2_kB, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inr ⟨i.val, i.isLt, rfl⟩))
      (fun _ ho => (hK 3965 (by decide)).trans (ho (by decide)))
      (fun _ ho => (hK 4170 (by decide)).trans (ho (by decide)))
      (fun _ ho => (hK 4235 (by decide)).trans (ho (by decide)))
      (fun h _ => absurd h (by simp [Site.pc, Rd.pc]))
      (fun _ ho => (hold 634 (by decide)).trans (ho (by decide)))
      (fun _ ho => ⟨(hold 637 (by decide)).trans (ho (by decide)).1,
        (hold 4571 (by decide)).trans (ho (by decide)).2⟩)
      (fun _ _ => ⟨?_, ?_, ?_, ?_⟩)
      (fun h _ => absurd h (by simp [Site.pc, Rd.pc]))
      (fun h _ => absurd h (by simp [Site.pc, Rd.pc]))
      (fun h _ => absurd h (by simp [Site.pc, Rd.pc]))
    all_goals
      refine (hreg3 _ (by decide)).trans ?_
      fd2_upd
      simp [ori, tmS, stg, or32, andi, shl, sel, scmpi, compare, tidW, w32, r32, i32, truncBits]

private theorem fd2_narr_bias {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.narr .bias) v) := by
  refine stepAt_of_tau Shard5.code_bar_8 rfl rfl fun {t e u} hat _ hf => ?_
  obtain rfl := fires_barArrive_cont hf
  refine stepTo (d' := D.mk' (.pst .bias 0) v) rfl ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, h5127, h1226, h1229, hb⟩ := hat
  refine ctlSkip_good Shard5.shardCode_ok (lo := 5684) (hi := 5815) (keep := kBiasAll)
    (by decide) fd2_skN1 (by simp only [PTX.next]; rw [hpc]; rfl) hf0 hs ha
    fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
  have h634 : t1.regs 634 = some (.pred (scmp .lt .u v.bt (r301 p L g v))) := by
    have := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by simp [Site.pc, Rd.pc])
    simp only [rS5_eq] at this
    exact (hreg1 634 (by decide)).trans this
  cases t1 with | mk pc1 regs1 cf1 sub1 acc1 fault1 =>
  dsimp only at hpc1 hf1 hs1 ha1 h634; subst hpc1 hf1 hs1 ha1
  cases hc : scmp .lt .u v.bt (r301 p L g v)
  · rw [hc] at h634
    refine run_then (checkCodeTable_drop_take 131 1 Paths5.path_entry_784_ok)
      (by pcc_sm [Paths5.path_entry_784, h634]) ?_
    refine ctlSkip_good Shard5.shardCode_ok (lo := 5816) (hi := 5976) (keep := kBiasAll)
      (by decide) fd2_skN2 rfl rfl rfl rfl fun t2 hpc2 hf2 hs2 ha2 hreg2 => ?_
    cases t2 with | mk pc2 regs2 cf2 sub2 acc2 fault2 =>
    dsimp only at hpc2 hf2 hs2 ha2; subst hpc2 hf2 hs2 ha2
    refine run_then (checkCodeTable_drop_take 160 1 Paths5.path_entry_785_ok)
      (by pcc_sm [Paths5.path_entry_785]) ?_
    exact fd2_narrB_merge hst h1215 h441 h5127 h1226 h1229 hb rfl rfl rfl rfl fun r hr =>
      (hreg2 r hr).trans (hreg1 r hr)
  · rw [hc] at h634
    refine run_then (checkCodeTable_drop_take 131 1 Paths5.path_entry_784_ok)
      (by pcc_sm [Paths5.path_entry_784, h634]) ?_
    refine ctlSkip_good Shard5.shardCode_ok (lo := 5977) (hi := 6299) (keep := kBiasAll)
      (by decide) fd2_skN3 rfl rfl rfl rfl fun t2 hpc2 hf2 hs2 ha2 hreg2 =>
        fd2_narrB_merge hst h1215 h441 h5127 h1226 h1229 hb hpc2 hf2 hs2 ha2 fun r hr =>
          (hreg2 r hr).trans (hreg1 r hr)

private theorem fd2_skP1 :
    checkCtlSkip Shard5.shardCode Shard5.basePc 6892 7020 kPlainAll = true := by decide +kernel
private theorem fd2_skP2 :
    checkCtlSkip Shard5.shardCode Shard5.basePc 7020 7150 kPlainAll = true := by decide +kernel
private theorem fd2_skP3 :
    checkCtlSkip Shard5.shardCode Shard5.basePc 7150 7280 kPlainAll = true := by decide +kernel
private theorem fd2_skP4 :
    checkCtlSkip Shard5.shardCode Shard5.basePc 7280 7416 kPlainAll = true := by decide +kernel

private theorem fd2_narr_plain {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.narr .plain) v) := by
  refine stepAt_of_tau Shard5.code_bar_10 rfl rfl fun {t e u} hat _ hf => ?_
  obtain rfl := fires_barArrive_cont hf
  refine stepTo rfl ?_
  have hsr := hat.2.2.2.2.2
  refine ctlSkip_good Shard5.shardCode_ok (lo := 6892) (hi := 7020) (keep := kPlainAll)
    (by decide) fd2_skP1 (by simp [PTX.next, hat.1]; decide) hat.2.1 hat.2.2.1 hat.2.2.2.1
    fun ta hpca hfa hsa haa hrega => ?_
  refine ctlSkip_good Shard5.shardCode_ok (lo := 7020) (hi := 7150) (keep := kPlainAll)
    (by decide) fd2_skP2 hpca hfa hsa haa fun tb hpcb hfb hsb hab hregb => ?_
  refine ctlSkip_good Shard5.shardCode_ok (lo := 7150) (hi := 7280) (keep := kPlainAll)
    (by decide) fd2_skP3 hpcb hfb hsb hab fun tc hpcc hfc hsc hac hregc => ?_
  refine ctlSkip_good Shard5.shardCode_ok (lo := 7280) (hi := 7416) (keep := kPlainAll)
    (by decide) fd2_skP4 hpcc hfc hsc hac fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
  have hkeep : ∀ r ∈ kPlainAll, t1.regs r = t.regs r := fun r hr =>
    (hreg1 r hr).trans ((hregc r hr).trans ((hregb r hr).trans (hrega r hr)))
  refine ⟨t1, .refl, .inl ⟨⟨hpc1, hf1, hs1, ha1,
    startRegs_frame hat.2.2.2.2.1 (fun r hr => hkeep r (by simp [kPlainAll, hr])),
    by rw [rS4_eq.1]
       exact (hkeep 1215 (by simp [kPlainAll])).trans (by simpa [rS4_eq] using hsr.1),
    by rw [rS4_eq.2.1]
       exact (hkeep 441 (by simp [kPlainAll])).trans (by simpa [rS4_eq] using hsr.2.1),
    by rw [rS4_eq.2.2.2.2.2.2.2.2.2.2.2.2.1]
       exact (hkeep 5127 (by simp [kPlainAll])).trans (by simpa [rS4_eq] using hsr.2.2.1),
    plainRegs_frame hsr.2.2.2 (by dsimp only [D.mk']; decide)
      (fun r hr => hkeep r (by simp [kPlainAll, hr]))⟩,
    .inl ⟨rfl, rfl, rfl⟩⟩⟩


private theorem stepAt_narr {p : Params} {L : Launch} {g : Nat} (r : Rd) (v : V) :
    StepAtL (code p L g) (D.mk' (.narr r) v) := by
  cases r
  · exact fd2_narr_first v
  · exact fd2_narr_bias v
  · exact fd2_narr_plain v

/-! ## SCT: `total .first` / `total .loop` -/

private theorem sct_trunc32_idem (x : BitVec 64) :
    truncBits 32 (truncBits 32 x) = truncBits 32 x := by
  simp [truncBits]

private theorem sct_rtg {L : Launch} {g : Nat} {path : List (Nat × Instr)} {u t1 : TState}
    (hc : checkCodeTable kernel path) (hx : execPath Assumptions.all L g path u = some t1) :
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t1 :=
  run_rtg (runPath_generic hc hx)

/-- A local run from `u` along a certified path to `pc`, writing only registers in `W`. -/
private def sct_Run (L : Launch) (g : Nat) (u : TState) (pc : Nat) (W : List Nat)
    (P : TState → Prop) : Prop :=
  ∃ path t', checkCodeTable kernel path ∧ execPath Assumptions.all L g path u = some t' ∧
    t'.pc = pc ∧ t'.fault = none ∧ t'.sub = 0 ∧ t'.acc = [] ∧
    (∀ r, r ∉ W → t'.regs r = u.regs r) ∧ P t'

set_option hygiene false in
local macro "sct_frame" : tactic => `(tactic| (
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Function.update, hr]))

private theorem sct_min_ne : (IntOp.min false == IntOp.max false) = false := rfl

local macro "sct_val" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
  try simp only [sel, w32, sub32, add32, mul32, mad32, min32, addi, scmpi, scmp, r32, i32,
    sct_trunc32_idem, PTX.compare, gt_iff_lt, ge_iff_le, Bool.false_eq_true, ↓reduceIte,
    sct_min_ne, ne_eq, not_true_eq_false, decide_false, $ts,*]))

/-- Path 684, `x * heads > cta`: branch to 3212. -/
private theorem sct_seg684T {L : Launch} {g : Nat} {u : TState} {x hd ct : BitVec 64}
    (hpc : u.pc = 3151) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7242 : u.regs 7242 = some (w32 x)) (h7140 : u.regs 7140 = some (w32 hd))
    (h1072 : u.regs 1072 = some (w32 ct)) (hc : scmp .gt .s (mul32 x hd) ct = true) :
    sct_Run L g u 3212 [7244, 450, 7243] fun t =>
      t.regs 7244 = some (w32 (mul32 x hd)) ∧ t.regs 7243 = some (w32 (i32 0)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7242 h7140 h1072; subst hpc hf hs ha
  simp only [scmp, mul32, r32, PTX.compare, sct_trunc32_idem, gt_iff_lt, decide_eq_true_eq] at hc
  refine ⟨_, _, Paths4.path_entry_684_ok, by pcc_sm [Paths4.path_entry_684,
    execLocalA_core, h7242, h7140, h1072, hc], rfl, rfl, rfl, rfl, by sct_frame, ?_⟩
  constructor <;> sct_val []

/-- Path 684, `x * heads ≤ cta`: fall through to 3155. -/
private theorem sct_seg684F {L : Launch} {g : Nat} {u : TState} {x hd ct : BitVec 64}
    (hpc : u.pc = 3151) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7242 : u.regs 7242 = some (w32 x)) (h7140 : u.regs 7140 = some (w32 hd))
    (h1072 : u.regs 1072 = some (w32 ct)) (hc : scmp .gt .s (mul32 x hd) ct = false) :
    sct_Run L g u 3155 [7244, 450, 7243] fun t =>
      t.regs 7244 = some (w32 (mul32 x hd)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7242 h7140 h1072; subst hpc hf hs ha
  simp only [scmp, mul32, r32, PTX.compare, sct_trunc32_idem, gt_iff_lt,
    decide_eq_false_iff_not] at hc
  refine ⟨_, _, Paths4.path_entry_684_ok, by pcc_sm [Paths4.path_entry_684,
    execLocalA_core, h7242, h7140, h1072, hc], rfl, rfl, rfl, rfl, by sct_frame, ?_⟩
  sct_val []

/-- Path 685: `cta + 1`, `grp = 0`, `acc = x * heads`. -/
private theorem sct_seg685 {L : Launch} {g : Nat} {u : TState} {s ct : BitVec 64}
    (hpc : u.pc = 3155) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7244 : u.regs 7244 = some (w32 s)) (h1072 : u.regs 1072 = some (w32 ct)) :
    sct_Run L g u 3158 [1217, 7243, 7238] fun t =>
      t.regs 1217 = some (w32 (addi ct 1)) ∧ t.regs 7243 = some (w32 (i32 0)) ∧
      t.regs 7238 = some (w32 s) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7244 h1072; subst hpc hf hs ha
  refine ⟨_, _, Paths4.path_entry_685_ok, by pcc_sm [Paths4.path_entry_685,
    execLocalA_core, h7244, h1072], rfl, rfl, rfl, rfl, by sct_frame, ?_⟩
  refine ⟨?_, ?_, ?_⟩ <;> sct_val []

/-- Path 686, `grp + 31 ≥ batch`: branch to 3209. -/
private theorem sct_seg686T {L : Launch} {g : Nat} {u : TState} {grp bt c1 : BitVec 64}
    (hpc : u.pc = 3158) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7243 : u.regs 7243 = some (w32 grp)) (h7247 : u.regs 7247 = some (w32 bt))
    (h1217 : u.regs 1217 = some (w32 c1)) (hc : scmp .ge .s (addi grp 31) bt = true) :
    sct_Run L g u 3209 [1218, 451, 7243, 7244] fun t =>
      t.regs 7243 = some (w32 (min32 (addi grp 31) bt)) ∧ t.regs 7244 = some (w32 c1) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7243 h7247 h1217; subst hpc hf hs ha
  simp only [scmp, addi, r32, i32, PTX.compare, sct_trunc32_idem, ge_iff_le,
    decide_eq_true_eq] at hc
  refine ⟨_, _, Paths4.path_entry_686_ok, by pcc_sm [Paths4.path_entry_686,
    execLocalA_core, h7243, h7247, h1217, hc], rfl, rfl, rfl, rfl, by sct_frame, ?_⟩
  refine ⟨?_, ?_⟩ <;> sct_val []

/-- Path 686, `grp + 31 < batch`: fall through to 3163. -/
private theorem sct_seg686F {L : Launch} {g : Nat} {u : TState} {grp bt c1 : BitVec 64}
    (hpc : u.pc = 3158) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7243 : u.regs 7243 = some (w32 grp)) (h7247 : u.regs 7247 = some (w32 bt))
    (h1217 : u.regs 1217 = some (w32 c1)) (hc : scmp .ge .s (addi grp 31) bt = false) :
    sct_Run L g u 3163 [1218, 451, 7243, 7244] fun t =>
      t.regs 1218 = some (w32 (addi grp 31)) ∧
      t.regs 7243 = some (w32 (min32 (addi grp 31) bt)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7243 h7247 h1217; subst hpc hf hs ha
  simp only [scmp, addi, r32, i32, PTX.compare, sct_trunc32_idem, ge_iff_le,
    decide_eq_false_iff_not] at hc
  refine ⟨_, _, Paths4.path_entry_686_ok, by pcc_sm [Paths4.path_entry_686,
    execLocalA_core, h7243, h7247, h1217, hc], rfl, rfl, rfl, rfl, by sct_frame, ?_⟩
  refine ⟨?_, ?_⟩ <;> sct_val []

/-- Path 687, request beyond the batch: branch to 3170. -/
private theorem sct_seg687T {L : Launch} {g : Nat} {u : TState} {a ln bt : BitVec 64}
    (hpc : u.pc = 3163) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1218 : u.regs 1218 = some (w32 a)) (h1215 : u.regs 1215 = some (w32 ln))
    (h7247 : u.regs 7247 = some (w32 bt)) (hc : scmp .gt .s (add32 a ln) bt = true) :
    sct_Run L g u 3170 [1219, 452, 7239] fun t =>
      t.regs 1219 = some (w32 (add32 a ln)) ∧ t.regs 7239 = some (w32 (i32 0)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1218 h1215 h7247; subst hpc hf hs ha
  simp only [scmp, add32, r32, PTX.compare, sct_trunc32_idem, gt_iff_lt,
    decide_eq_true_eq] at hc
  refine ⟨_, _, Paths4.path_entry_687_ok, by pcc_sm [Paths4.path_entry_687,
    execLocalA_core, h1218, h1215, h7247, hc], rfl, rfl, rfl, rfl, by sct_frame, ?_⟩
  refine ⟨?_, ?_⟩ <;> sct_val []

/-- Path 687, request inside the batch: fall through to 3167. -/
private theorem sct_seg687F {L : Launch} {g : Nat} {u : TState} {a ln bt : BitVec 64}
    (hpc : u.pc = 3163) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1218 : u.regs 1218 = some (w32 a)) (h1215 : u.regs 1215 = some (w32 ln))
    (h7247 : u.regs 7247 = some (w32 bt)) (hc : scmp .gt .s (add32 a ln) bt = false) :
    sct_Run L g u 3167 [1219, 452, 7239] fun t =>
      t.regs 1219 = some (w32 (add32 a ln)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1218 h1215 h7247; subst hpc hf hs ha
  simp only [scmp, add32, r32, PTX.compare, sct_trunc32_idem, gt_iff_lt,
    decide_eq_false_iff_not] at hc
  refine ⟨_, _, Paths4.path_entry_687_ok, by pcc_sm [Paths4.path_entry_687,
    execLocalA_core, h1218, h1215, h7247, hc], rfl, rfl, rfl, rfl, by sct_frame, ?_⟩
  sct_val []

/-- Path 688: the request's `cu_seqlens_q` address. -/
private theorem sct_seg688 {L : Launch} {g : Nat} {u : TState} {rq : BitVec 64} {cq : Nat}
    (hpc : u.pc = 3167) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1219 : u.regs 1219 = some (w32 rq)) (h7506 : u.regs 7506 = some (b64 cq)) :
    sct_Run L g u 3169 [7889, 7890] fun t => t.regs 7890 = some (addrS cq rq) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1219 h7506; subst hpc hf hs ha
  refine ⟨_, _, Paths4.path_entry_688_ok, by pcc_sm [Paths4.path_entry_688,
    execLocalA_core, h1219, h7506], rfl, rfl, rfl, rfl, by sct_frame, ?_⟩
  sct_val [b64]

/-- Path 689: the last-lane predicate. -/
private theorem sct_seg689 {L : Launch} {g : Nat} {u : TState} {ln : BitVec 64}
    (hpc : u.pc = 3170) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1215 : u.regs 1215 = some (w32 ln)) :
    sct_Run L g u 3171 [453] fun t => t.regs 453 = some (.pred (scmpi .eq .b ln 31)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1215; subst hpc hf hs ha
  refine ⟨_, _, Paths4.path_entry_689_ok, by pcc_sm [Paths4.path_entry_689,
    execLocalA_core, h1215], rfl, rfl, rfl, rfl, by sct_frame, ?_⟩
  simp only [Function.update_apply, ↓reduceIte]; rfl

/-- Path 698: `acc + x * heads`. -/
private theorem sct_seg698 {L : Launch} {g : Nat} {u : TState} {x hd a : BitVec 64}
    (hpc : u.pc = 3208) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7242 : u.regs 7242 = some (w32 x)) (h7140 : u.regs 7140 = some (w32 hd))
    (h7238 : u.regs 7238 = some (w32 a)) :
    sct_Run L g u 3209 [7244] fun t => t.regs 7244 = some (w32 (mad32 x hd a)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7242 h7140 h7238; subst hpc hf hs ha
  refine ⟨_, _, Paths4.path_entry_698_ok, by pcc_sm [Paths4.path_entry_698,
    execLocalA_core, h7242, h7140, h7238], rfl, rfl, rfl, rfl, by sct_frame, ?_⟩
  sct_val []

/-- Path 699, `s ≤ cta`: back to the loop head 3158. -/
private theorem sct_seg699T {L : Launch} {g : Nat} {u : TState} {s ct : BitVec 64}
    (hpc : u.pc = 3209) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7244 : u.regs 7244 = some (w32 s)) (h1072 : u.regs 1072 = some (w32 ct))
    (hc : scmp .le .s s ct = true) :
    sct_Run L g u 3158 [464, 7238] fun t => t.regs 7238 = some (w32 s) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7244 h1072; subst hpc hf hs ha
  simp only [scmp, r32, PTX.compare, decide_eq_true_eq] at hc
  refine ⟨_, _, Paths4.path_entry_699_ok, by pcc_sm [Paths4.path_entry_699,
    execLocalA_core, h7244, h1072, hc], rfl, rfl, rfl, rfl, by sct_frame, ?_⟩
  sct_val []

/-- Path 699, `s > cta`: fall through to 3212. -/
private theorem sct_seg699F {L : Launch} {g : Nat} {u : TState} {s ct : BitVec 64}
    (hpc : u.pc = 3209) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7244 : u.regs 7244 = some (w32 s)) (h1072 : u.regs 1072 = some (w32 ct))
    (hc : scmp .le .s s ct = false) :
    sct_Run L g u 3212 [464, 7238] fun t => t.regs 7238 = some (w32 s) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7244 h1072; subst hpc hf hs ha
  simp only [scmp, r32, PTX.compare, decide_eq_false_iff_not] at hc
  refine ⟨_, _, Paths4.path_entry_699_ok, by pcc_sm [Paths4.path_entry_699,
    execLocalA_core, h7244, h1072, hc], rfl, rfl, rfl, rfl, by sct_frame, ?_⟩
  sct_val []

/-- Path 700, `gx ≥ batch`: branch to 3274. -/
private theorem sct_seg700T {L : Launch} {g : Nat} {u : TState} {gx bt : BitVec 64}
    (hpc : u.pc = 3212) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7243 : u.regs 7243 = some (w32 gx)) (h7247 : u.regs 7247 = some (w32 bt))
    (hc : scmp .ge .s gx bt = true) :
    sct_Run L g u 3274 [465, 783, 7246] fun t => t.regs 783 = some (.pred false) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7243 h7247; subst hpc hf hs ha
  simp only [scmp, r32, PTX.compare, ge_iff_le, decide_eq_true_eq] at hc
  refine ⟨_, _, Paths4.path_entry_700_ok, by pcc_sm [Paths4.path_entry_700,
    execLocalA_core, h7243, h7247, hc], rfl, rfl, rfl, rfl, by sct_frame, ?_⟩
  sct_val []

/-- Path 700, `gx < batch`: fall through to 3216. -/
private theorem sct_seg700F {L : Launch} {g : Nat} {u : TState} {gx bt : BitVec 64}
    (hpc : u.pc = 3212) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7243 : u.regs 7243 = some (w32 gx)) (h7247 : u.regs 7247 = some (w32 bt))
    (hc : scmp .ge .s gx bt = false) :
    sct_Run L g u 3216 [465, 783, 7246] fun _ => True := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7243 h7247; subst hpc hf hs ha
  simp only [scmp, r32, PTX.compare, ge_iff_le, decide_eq_false_iff_not] at hc
  exact ⟨_, _, Paths4.path_entry_700_ok, by pcc_sm [Paths4.path_entry_700,
    execLocalA_core, h7243, h7247, hc], rfl, rfl, rfl, rfl, by sct_frame, trivial⟩

/-- Path 701: the vote predicate. -/
private theorem sct_seg701 {L : Launch} {g : Nat} {u : TState} {x hd cur pre ct : BitVec 64}
    (hpc : u.pc = 3216) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7242 : u.regs 7242 = some (w32 x)) (h7140 : u.regs 7140 = some (w32 hd))
    (h7244 : u.regs 7244 = some (w32 cur)) (h7241 : u.regs 7241 = some (w32 pre))
    (h1072 : u.regs 1072 = some (w32 ct)) :
    sct_Run L g u 3220 [2725, 1221, 2726, 466] fun t =>
      t.regs 1221 = some (w32 (sub32 cur (mul32 x hd))) ∧
      t.regs 466 = some (.pred (scmp .le .s (mad32 pre hd (sub32 cur (mul32 x hd))) ct)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7242 h7140 h7244 h7241 h1072; subst hpc hf hs ha
  refine ⟨_, _, Paths4.path_entry_701_ok, by pcc_sm [Paths4.path_entry_701,
    execLocalA_core, h7242, h7140, h7244, h7241, h1072], rfl, rfl, rfl, rfl, by sct_frame, ?_⟩
  refine ⟨?_, ?_⟩ <;> sct_val []

/-- Path 707: the first pass's exit to the end poll (7733). -/
private theorem sct_seg707 {L : Launch} {g : Nat} {u : TState} {w : Nat}
    (hpc : u.pc = 3274) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h783 : u.regs 783 = some (.pred false)) (h1062 : u.regs 1062 = some (b32 w)) :
    sct_Run L g u 7733 [479, 2760, 2761, 2762, 2763, 2764, 2765, 2766, 5127, 7258, 480]
      fun t => t.regs 7258 = some (w32 (i32 1)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h783 h1062; subst hpc hf hs ha
  refine ⟨_, _, Paths4.path_entry_707_ok, by pcc_sm [Paths4.path_entry_707,
    execLocalA_core, h783, h1062, b32], rfl, rfl, rfl, rfl, by sct_frame, ?_⟩
  sct_val []

private theorem sct_u_beq_s : (some IType.u == some IType.s) = false := rfl
private theorem sct_tr16_8 : (truncBits 16 (BitVec.ofInt 64 8)).toNat = 8 := by decide

/-- Path 849: the end poll's barrier address. -/
private theorem sct_seg849 {L : Launch} {g : Nat} {u : TState}
    (hpc : u.pc = 7733) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1062 : u.regs 1062 = some (b32 (g % L.block / 32)))
    (h2535 : u.regs 2535 = some (b32 L.sharedBase)) :
    sct_Run L g u 7738 [680, 1058, 5865, 5866, 5864] fun t =>
      t.regs 5864 = some (sbSi L g 192) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1062 h2535; subst hpc hf hs ha
  refine ⟨_, _, Paths5.path_entry_849_ok, by pcc_sm [Paths5.path_entry_849,
    execLocalA_core, h1062, h2535, b32], rfl, rfl, rfl, rfl, by sct_frame, ?_⟩
  simp only [Function.update_apply, ↓reduceIte]
  simp only [sbSi, sbS, addi, add32, sel16, stg, scmpi, PTX.compare, warpW, sbW, r32,
    i32, sct_u_beq_s, sct_tr16_8, sct_trunc32_idem, gt_iff_lt, Bool.false_eq_true, ↓reduceIte]

private theorem sct_trans {L : Launch} {g : Nat} {u : TState} {pc1 pc2 : Nat}
    {W1 W2 : List Nat} {P1 P2 : TState → Prop} (h1 : sct_Run L g u pc1 W1 P1)
    (h2 : ∀ t1 : TState, t1.pc = pc1 → t1.fault = none → t1.sub = 0 → t1.acc = [] →
      (∀ r, r ∉ W1 → t1.regs r = u.regs r) → P1 t1 → sct_Run L g t1 pc2 W2 P2) :
    sct_Run L g u pc2 (W2 ++ W1)
      (fun t => P2 t ∧ ∃ t1, P1 t1 ∧ ∀ r, r ∉ W2 → t.regs r = t1.regs r) := by
  obtain ⟨p1, t1, hc1, hx1, hpc1, hf1, hs1, ha1, hfr1, hP1⟩ := h1
  obtain ⟨p2, t2, hc2, hx2, hpc2, hf2, hs2, ha2, hfr2, hP2⟩ := h2 t1 hpc1 hf1 hs1 ha1 hfr1 hP1
  refine ⟨p1 ++ p2, t2, Step.checkCodeTable_append hc1 hc2, execPath_append hx1 hx2, hpc2, hf2,
    hs2, ha2, fun r hr => ?_, hP2, t1, hP1, hfr2⟩
  simp only [List.mem_append, not_or] at hr
  exact (hfr2 r hr.1).trans (hfr1 r hr.2)

private theorem sct_post_append {p : Params} {L : Launch} {g : Nat} {d : D} {e : Event}
    {u : TState} {pc : Nat} {W : List Nat} {P : TState → Prop} (h : sct_Run L g u pc W P)
    (hpost : ∀ t1 : TState, t1.pc = pc → t1.fault = none → t1.sub = 0 → t1.acc = [] →
      (∀ r, r ∉ W → t1.regs r = u.regs r) → P t1 → PostL (code p L g) d e t1) :
    PostL (code p L g) d e u := by
  obtain ⟨p1, t1, hc1, hx1, hpc1, hf1, hs1, ha1, hfr1, hP1⟩ := h
  rcases hpost t1 hpc1 hf1 hs1 ha1 hfr1 hP1 with hstop | ⟨d', p2, t2, hn, ht2, hx2, hg⟩ |
    ⟨hn, ⟨tf, f, hrt, hout⟩⟩
  · exact PostL.stop hstop
  · exact PostL.good (path := p1 ++ p2) hn (Step.checkCodeTable_append hc1 ht2)
      (execPath_append hx1 hx2) hg
  · exact PostL.dead hn ⟨tf, f, (sct_rtg hc1 hx1).trans hrt, hout⟩

private theorem sct_post {p : Params} {L : Launch} {g : Nat} {d d' : D} {e : Event} {u : TState}
    {pc : Nat} {W : List Nat} {P : TState → Prop}
    (hn : succ p L g d e = some (some d')) (h : sct_Run L g u pc W P) (hpc : d'.site.pc = pc)
    (hk : d'.k = 0) (hacc : d'.acc = []) (hst : StartRegs p L g u)
    (hW : (kStart.all fun r => !W.contains r) = true)
    (hsr : ∀ t' : TState, (∀ r, r ∉ W → t'.regs r = u.regs r) → P t' →
      SiteRegs p L g d' t')
    (hi : Inv d') : PostL (code p L g) d e u := by
  obtain ⟨path, t', hc, hx, hpc', hf, hs, ha, hfr, hP⟩ := h
  refine .lands hn hc ⟨t', hx, ⟨by rw [hpc', hpc], hf, by rw [hs, hk]; rfl, by rw [ha, hacc],
    startRegs_frame hst fun r hr => hfr r ?_, hsr t' hfr hP⟩, hi⟩
  have := List.all_eq_true.mp hW r hr
  simpa using this

private theorem sct_ctaOf {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (l : Bool) : ctaOf L g l = ctaW L g := by
  have := hp.cluster.2.2
  simp only [ctaOf, ctaW, Launch.oneDim_ctaidOf this, Dim3.get]
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat]
  have hdiv : g / L.block < 2 ^ 32 := by
    have hgr := hp.grid
    have hbl := hp.block
    have hth : g < L.grid * L.block := hg
    have : g / L.block < L.grid := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth)
    omega
  simp only [Nat.mod_eq_of_lt (by omega : g / L.block < 2 ^ 64), Nat.mod_eq_of_lt hdiv]

private theorem sct_cta_succ_le {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) :
    scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false := by
  have hb := hp.block
  have hgr := hp.grid
  have hc : g / L.block < 2 ^ 31 - 1 := by
    simp only [Launch.threads] at hg
    rw [hb] at hg ⊢
    have : g / 512 < L.grid := by omega
    omega
  simp only [scmp, addi, r32, i32, ctaW, truncBits, PTX.compare, toSigned, BitVec.toNat_ofNat,
    BitVec.toNat_add, BitVec.toNat_ofInt]
  generalize g / L.block = c at hc ⊢
  have h1 : (1 % ((2 ^ 64 : ℕ) : ℤ)).toNat = 1 := by norm_num
  rw [h1]
  have hc' : c < 2 ^ 31 := by omega
  simp only [Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show c < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show c + 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show c + 1 < 2 ^ 32 by omega),
    show (1 : Nat) % 2 ^ 32 = 1 from rfl, show (1 : Nat) % 2 ^ 64 = 1 from rfl,
    show 2 ^ (32 - 1) = 2 ^ 31 from rfl, show c < 2 ^ 31 from hc', show c + 1 < 2 ^ 31 by omega,
    ite_true]
  simp

/-- The scan exit at 3212: the end poll (`gx ≥ batch`) or the vote. -/
private theorem sct_exitTail {p : Params} {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {u : TState} {gx cur : BitVec 64}
    (hn : succ p L g d e = some (some (scanExit p false d' gx cur)))
    (hpc : u.pc = 3212) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (hst : StartRegs p L g u)
    (h1215 : u.regs 1215 = some (w32 (laneW L g)))
    (h441 : u.regs 441 = some (.pred (skipFirst p L g)))
    (h7140 : u.regs 7140 = some (w32 (headsW p)))
    (h7240 : u.regs 7240 = some (w32 d'.v.sc.tl))
    (h7241 : u.regs 7241 = some (w32 (prefixD L g d'.v.sc)))
    (h7242 : u.regs 7242 = some (w32 d'.v.sc.tot))
    (h7243 : u.regs 7243 = some (w32 gx)) (h7244 : u.regs 7244 = some (w32 cur))
    (h7247 : u.regs 7247 = some (w32 (batchOf p false))) :
    PostL (code p L g) d e u := by
  have h1062 : u.regs 1062 = some (b32 (g % L.block / 32)) := by
    simpa only [rStart_eq] using hst.1
  have h1072 : u.regs 1072 = some (w32 (ctaW L g)) := by
    simpa only [rStart_eq] using hst.2.2.1
  have h2535 : u.regs 2535 = some (b32 L.sharedBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.1
  by_cases hge : scmp .ge .s gx (batchOf p false) = true
  · refine sct_post (d' := D.mk' (.wend false) { d'.v with ppar := i32 1 })
      (by simpa [scanExit, D.ite, hge] using hn)
      (sct_trans (sct_trans (sct_seg700T hpc hf hs ha h7243 h7247 hge)
        fun t1 hpc1 hf1 hs1 ha1 hfr1 hP1 =>
          sct_seg707 hpc1 hf1 hs1 ha1 hP1 ((hfr1 1062 (by decide)).trans h1062))
        fun t2 hpc2 hf2 hs2 ha2 hfr2 _ =>
          sct_seg849 hpc2 hf2 hs2 ha2 ((hfr2 1062 (by decide)).trans h1062)
            ((hfr2 2535 (by decide)).trans h2535))
      rfl rfl rfl hst (by decide) ?_ (inv_mk _ rfl)
    rintro t' - ⟨h5864, t2, ⟨h7258, -⟩, hfr⟩
    simp only [SiteRegs, rS4c_eq, rS5_eq]
    exact ⟨(hfr 7258 (by decide)).trans h7258, h5864⟩
  · have hge' : scmp .ge .s gx (batchOf p false) = false := by simpa using hge
    refine sct_post (d' := scAt d' (.vote false) fun c => { c with gx := gx, cur := cur })
      (by simpa [scanExit, D.ite, hge'] using hn)
      (sct_trans (sct_seg700F hpc hf hs ha h7243 h7247 hge')
        fun t1 hpc1 hf1 hs1 ha1 hfr1 _ =>
          sct_seg701 hpc1 hf1 hs1 ha1 ((hfr1 7242 (by decide)).trans h7242)
            ((hfr1 7140 (by decide)).trans h7140) ((hfr1 7244 (by decide)).trans h7244)
            ((hfr1 7241 (by decide)).trans h7241) ((hfr1 1072 (by decide)).trans h1072))
      rfl rfl rfl hst (by decide) ?_ (inv_mk _ rfl)
    rintro t' hfr ⟨⟨h1221, h466⟩, -⟩
    simp only [SiteRegs, rS4_eq]
    exact ⟨(hfr 1215 (by decide)).trans h1215, (hfr 441 (by decide)).trans h441,
      (hfr 7140 (by decide)).trans h7140, (hfr 7243 (by decide)).trans h7243,
      (hfr 7240 (by decide)).trans h7240, (hfr 7241 (by decide)).trans h7241, h1221, h466⟩

/-- The loop head at 3158: the scan exit (`grp + 31 ≥ batch`), or the next round's `down`
(request beyond the batch) or `word`. -/
private theorem sct_loopTail {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) {d d' : D} {e : Event} {u : TState} {grp acc : BitVec 64}
    (hn : succ p L g d e = some (some (loopHead p L g false d' grp acc)))
    (hpc : u.pc = 3158) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (hst : StartRegs p L g u)
    (h1215 : u.regs 1215 = some (w32 (laneW L g)))
    (h441 : u.regs 441 = some (.pred (skipFirst p L g)))
    (h7140 : u.regs 7140 = some (w32 (headsW p)))
    (h7240 : u.regs 7240 = some (w32 d'.v.sc.tl))
    (h7241 : u.regs 7241 = some (w32 (prefixD L g d'.v.sc)))
    (h7242 : u.regs 7242 = some (w32 d'.v.sc.tot))
    (h7243 : u.regs 7243 = some (w32 grp)) (h7238 : u.regs 7238 = some (w32 acc))
    (h1217 : u.regs 1217 = some (w32 (addi (ctaW L g) 1)))
    (h7247 : u.regs 7247 = some (w32 (batchOf p false))) :
    PostL (code p L g) d e u := by
  have h1072 : u.regs 1072 = some (w32 (ctaW L g)) := by
    simpa only [rStart_eq] using hst.2.2.1
  have h7506 : u.regs 7506 = some (b64 p.cuQBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.2.2.2.2.2.2.2
  have hcta := sct_ctaOf hp hg false
  by_cases hge : scmp .ge .s (addi grp 31) (batchOf p false) = true
  · refine sct_post_append (sct_trans (sct_seg686T hpc hf hs ha h7243 h7247 h1217 hge)
      fun t1 hpc1 hf1 hs1 ha1 hfr1 hP1 =>
        sct_seg699F hpc1 hf1 hs1 ha1 hP1.2 ((hfr1 1072 (by decide)).trans h1072)
          (sct_cta_succ_le hp hg)) ?_
    rintro t2 hpc2 hf2 hs2 ha2 hfr ⟨-, t1, ⟨h7243', h7244'⟩, hfr12⟩
    refine sct_exitTail (d' := d') (by simpa [loopHead, D.ite, hge, hcta] using hn)
      hpc2 hf2 hs2 ha2 (startRegs_frame hst fun r hr => hfr r ?_) ?_ ?_ ?_ ?_ ?_ ?_
      ((hfr12 7243 (by decide)).trans h7243') ((hfr12 7244 (by decide)).trans h7244') ?_
    · revert hr; revert r; decide
    all_goals exact (hfr _ (by decide)).trans ‹_›
  · have hge' : scmp .ge .s (addi grp 31) (batchOf p false) = false := by simpa using hge
    have h686 := sct_seg686F (L := L) (g := g) hpc hf hs ha h7243 h7247 h1217 hge'
    by_cases hgt : scmp .gt .s (reqOf L g grp) (batchOf p false) = true
    · refine sct_post
        (d' := scAt d' (.down .loop) fun c => { c with grp := grp, acc := acc, w := i32 0 })
        (by simpa [loopHead, loopOf, D.ite, hge', hgt] using hn)
        (sct_trans (sct_trans h686
          fun t1 hpc1 hf1 hs1 ha1 hfr1 hP1 =>
            sct_seg687T hpc1 hf1 hs1 ha1 hP1.1 ((hfr1 1215 (by decide)).trans h1215)
              ((hfr1 7247 (by decide)).trans h7247) hgt)
          fun t2 hpc2 hf2 hs2 ha2 hfr2 _ =>
            sct_seg689 hpc2 hf2 hs2 ha2 ((hfr2 1215 (by decide)).trans h1215))
        rfl rfl rfl hst (by decide) ?_ (inv_mk _ rfl)
      rintro t' hfr ⟨h453, t2, ⟨⟨h1219, h7239⟩, t1, ⟨-, h7243m⟩, hfr12⟩, hfr23⟩
      simp only [SiteRegs, rS4_eq, rBatch0_eq]
      exact ⟨(hfr 1215 (by decide)).trans h1215, (hfr 7247 (by decide)).trans h7247,
        (hfr 441 (by decide)).trans h441, (hfr 7140 (by decide)).trans h7140,
        (hfr 1217 (by decide)).trans h1217, (hfr23 1219 (by decide)).trans h1219,
        (hfr 7238 (by decide)).trans h7238,
        (hfr23 7243 (by decide)).trans ((hfr12 7243 (by decide)).trans h7243m),
        (hfr23 7239 (by decide)).trans h7239, h453⟩
    · have hgt' : scmp .gt .s (reqOf L g grp) (batchOf p false) = false := by simpa using hgt
      refine sct_post
        (d' := scAt d' (.word .loop) fun c => { c with grp := grp, acc := acc })
        (by simpa [loopHead, loopOf, D.ite, hge', hgt'] using hn)
        (sct_trans (sct_trans h686
          fun t1 hpc1 hf1 hs1 ha1 hfr1 hP1 =>
            sct_seg687F hpc1 hf1 hs1 ha1 hP1.1 ((hfr1 1215 (by decide)).trans h1215)
              ((hfr1 7247 (by decide)).trans h7247) hgt')
          fun t2 hpc2 hf2 hs2 ha2 hfr2 hP2 =>
            sct_seg688 hpc2 hf2 hs2 ha2 hP2.1 ((hfr2 7506 (by decide)).trans h7506))
        rfl rfl rfl hst (by decide) ?_ (inv_mk _ rfl)
      rintro t' hfr ⟨h7890, t2, ⟨h1219, t1, ⟨-, h7243m⟩, hfr12⟩, hfr23⟩
      simp only [SiteRegs, rS4_eq, rBatch0_eq]
      exact ⟨(hfr 1215 (by decide)).trans h1215, (hfr 7247 (by decide)).trans h7247,
        (hfr 441 (by decide)).trans h441, (hfr 7140 (by decide)).trans h7140,
        (hfr 1217 (by decide)).trans h1217, (hfr23 1219 (by decide)).trans h1219,
        (hfr 7238 (by decide)).trans h7238,
        (hfr23 7243 (by decide)).trans ((hfr12 7243 (by decide)).trans h7243m), h7890⟩

private theorem sct_setReg_ne {t : TState} {d r : Nat} {v : Value} (h : r ≠ d) :
    (PTX.next (setReg t d v)).regs r = t.regs r := by
  simp [PTX.next, setReg, Function.update_of_ne h]

/-- `total .first` (pc 3150): the total of the first scan round, then the scan exit or the
loop head. -/
private theorem stepAt_total_first {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) (v : V) :
    StepAtL (code p L g) (D.mk' (.total .first) v) := by
  refine stepAtL_of_post Shard4.code_shfl_312 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, rv, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  simp only [SiteRegs, rBatch0_eq, rS4_eq] at hsr
  obtain ⟨h1215, h7247, h441, h7140, h7240, h7241⟩ := hsr
  have h1072 : t.regs 1072 = some (w32 (ctaW L g)) := by
    simpa only [rStart_eq] using hst.2.2.1
  have hcta := sct_ctaOf hp hg false
  cases rv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hn : succ p L g (D.mk' (.total .first) v) e =
          some (some (afterTotal p L g .first (D.mk' (.total .first) v) x)) := by
        simp [succ, he, word32]
      have hfr : ∀ r, r ≠ 7242 → (PTX.next (setReg t 7242 (.bits 32 x))).regs r = t.regs r :=
        fun r hr => sct_setReg_ne hr
      have hpc' : (PTX.next (setReg t 7242 (.bits 32 x))).pc = 3151 := by
        simp [PTX.next, setReg, hpc, Site.pc]
      have hf' : (PTX.next (setReg t 7242 (.bits 32 x))).fault = none := hflt
      have hs' : (PTX.next (setReg t 7242 (.bits 32 x))).sub = 0 := hsub
      have ha' : (PTX.next (setReg t 7242 (.bits 32 x))).acc = [] := hacc
      have h7242 : (PTX.next (setReg t 7242 (.bits 32 x))).regs 7242 = some (w32 x) := by
        simp [PTX.next, setReg]
      have hst' := startRegs_frame hst fun r hr => hfr r (by
        rintro rfl; exact absurd hr (by decide))
      have h1215' := (hfr 1215 (by decide)).trans h1215
      have h7247' := (hfr 7247 (by decide)).trans h7247
      have h441' := (hfr 441 (by decide)).trans h441
      have h7140' := (hfr 7140 (by decide)).trans h7140
      have h7240' := (hfr 7240 (by decide)).trans h7240
      have h7241' := (hfr 7241 (by decide)).trans h7241
      have h1072' := (hfr 1072 (by decide)).trans h1072
      generalize PTX.next (setReg t 7242 (.bits 32 x)) = u at *
      by_cases hgt : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true
      · refine sct_post_append (sct_seg684T hpc' hf' hs' ha' h7242 h7140' h1072' hgt) ?_
        rintro t1 hpc1 hf1 hs1 ha1 hfr1 ⟨h7244, h7243⟩
        exact sct_exitTail
          (d' := scAt (D.mk' (.total .first) v) (.total .first) fun c => { c with tot := x })
          (by simpa [afterTotal, D.ite, hcta, hgt] using hn) hpc1 hf1 hs1 ha1
          (startRegs_frame hst' fun r hr => hfr1 r (by revert hr; revert r; decide))
          ((hfr1 1215 (by decide)).trans h1215') ((hfr1 441 (by decide)).trans h441')
          ((hfr1 7140 (by decide)).trans h7140') ((hfr1 7240 (by decide)).trans h7240')
          ((hfr1 7241 (by decide)).trans h7241') ((hfr1 7242 (by decide)).trans h7242)
          h7243 h7244 ((hfr1 7247 (by decide)).trans h7247')
      · have hgt' : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = false := by simpa using hgt
        refine sct_post_append (sct_trans (sct_seg684F hpc' hf' hs' ha' h7242 h7140' h1072' hgt')
          fun t1 hpc1 hf1 hs1 ha1 hfr1 hP1 =>
            sct_seg685 hpc1 hf1 hs1 ha1 hP1 ((hfr1 1072 (by decide)).trans h1072')) ?_
        rintro t2 hpc2 hf2 hs2 ha2 hfr2 ⟨⟨h1217, h7243, h7238⟩, -⟩
        exact sct_loopTail hp hg
          (d' := scAt (D.mk' (.total .first) v) (.total .first) fun c => { c with tot := x })
          (by simpa [afterTotal, D.ite, hcta, hgt'] using hn) hpc2 hf2 hs2 ha2
          (startRegs_frame hst' fun r hr => hfr2 r (by revert hr; revert r; decide))
          ((hfr2 1215 (by decide)).trans h1215') ((hfr2 441 (by decide)).trans h441')
          ((hfr2 7140 (by decide)).trans h7140') ((hfr2 7240 (by decide)).trans h7240')
          ((hfr2 7241 (by decide)).trans h7241') ((hfr2 7242 (by decide)).trans h7242)
          h7243 h7238 h1217 ((hfr2 7247 (by decide)).trans h7247')
    · exact PostL.stop (by simp [code, succ, he, word32, hbw])
  | _ => exact PostL.stop (by simp [code, succ, he, word32])

/-- `total .loop` (pc 3207): the total of a later scan round, then the loop head or the scan
exit. -/
private theorem stepAt_total_loop {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) (v : V) :
    StepAtL (code p L g) (D.mk' (.total .loop) v) := by
  refine stepAtL_of_post Shard4.code_shfl_319 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, rv, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  simp only [SiteRegs, rBatch0_eq, rS4_eq] at hsr
  obtain ⟨h1215, h7247, h441, h7140, h1217, -, h7238, h7243, h7240, h7241⟩ := hsr
  have h1072 : t.regs 1072 = some (w32 (ctaW L g)) := by
    simpa only [rStart_eq] using hst.2.2.1
  have hcta := sct_ctaOf hp hg false
  cases rv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hn : succ p L g (D.mk' (.total .loop) v) e =
          some (some (afterTotal p L g .loop (D.mk' (.total .loop) v) x)) := by
        simp [succ, he, word32]
      have hfr : ∀ r, r ≠ 7242 → (PTX.next (setReg t 7242 (.bits 32 x))).regs r = t.regs r :=
        fun r hr => sct_setReg_ne hr
      have hpc' : (PTX.next (setReg t 7242 (.bits 32 x))).pc = 3208 := by
        simp [PTX.next, setReg, hpc, Site.pc]
      have hf' : (PTX.next (setReg t 7242 (.bits 32 x))).fault = none := hflt
      have hs' : (PTX.next (setReg t 7242 (.bits 32 x))).sub = 0 := hsub
      have ha' : (PTX.next (setReg t 7242 (.bits 32 x))).acc = [] := hacc
      have h7242 : (PTX.next (setReg t 7242 (.bits 32 x))).regs 7242 = some (w32 x) := by
        simp [PTX.next, setReg]
      have hst' := startRegs_frame hst fun r hr => hfr r (by
        rintro rfl; exact absurd hr (by decide))
      have h1215' := (hfr 1215 (by decide)).trans h1215
      have h7247' := (hfr 7247 (by decide)).trans h7247
      have h441' := (hfr 441 (by decide)).trans h441
      have h7140' := (hfr 7140 (by decide)).trans h7140
      have h1217' := (hfr 1217 (by decide)).trans h1217
      have h7238' := (hfr 7238 (by decide)).trans h7238
      have h7243' := (hfr 7243 (by decide)).trans h7243
      have h7240' := (hfr 7240 (by decide)).trans h7240
      have h7241' := (hfr 7241 (by decide)).trans h7241
      have h1072' := (hfr 1072 (by decide)).trans h1072
      generalize PTX.next (setReg t 7242 (.bits 32 x)) = u at *
      have h698 := sct_seg698 (L := L) (g := g) hpc' hf' hs' ha' h7242 h7140' h7238'
      by_cases hle : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true
      · refine sct_post_append (sct_trans h698
          fun t1 hpc1 hf1 hs1 ha1 hfr1 hP1 =>
            sct_seg699T hpc1 hf1 hs1 ha1 hP1 ((hfr1 1072 (by decide)).trans h1072') hle) ?_
        rintro t2 hpc2 hf2 hs2 ha2 hfr2 ⟨h7238n, -⟩
        exact sct_loopTail hp hg
          (d' := scAt (D.mk' (.total .loop) v) (.total .loop) fun c => { c with tot := x })
          (by simpa [afterTotal, D.ite, hcta, hle] using hn) hpc2 hf2 hs2 ha2
          (startRegs_frame hst' fun r hr => hfr2 r (by revert hr; revert r; decide))
          ((hfr2 1215 (by decide)).trans h1215') ((hfr2 441 (by decide)).trans h441')
          ((hfr2 7140 (by decide)).trans h7140') ((hfr2 7240 (by decide)).trans h7240')
          ((hfr2 7241 (by decide)).trans h7241') ((hfr2 7242 (by decide)).trans h7242)
          ((hfr2 7243 (by decide)).trans h7243') h7238n
          ((hfr2 1217 (by decide)).trans h1217') ((hfr2 7247 (by decide)).trans h7247')
      · have hle' : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = false := by
          simpa using hle
        refine sct_post_append (sct_trans h698
          fun t1 hpc1 hf1 hs1 ha1 hfr1 hP1 =>
            sct_seg699F hpc1 hf1 hs1 ha1 hP1 ((hfr1 1072 (by decide)).trans h1072') hle') ?_
        rintro t2 hpc2 hf2 hs2 ha2 hfr2 ⟨-, t1, h7244, hfr12⟩
        exact sct_exitTail
          (d' := scAt (D.mk' (.total .loop) v) (.total .loop) fun c => { c with tot := x })
          (by simpa [afterTotal, D.ite, hcta, hle'] using hn) hpc2 hf2 hs2 ha2
          (startRegs_frame hst' fun r hr => hfr2 r (by revert hr; revert r; decide))
          ((hfr2 1215 (by decide)).trans h1215') ((hfr2 441 (by decide)).trans h441')
          ((hfr2 7140 (by decide)).trans h7140') ((hfr2 7240 (by decide)).trans h7240')
          ((hfr2 7241 (by decide)).trans h7241') ((hfr2 7242 (by decide)).trans h7242)
          ((hfr2 7243 (by decide)).trans h7243') ((hfr12 7244 (by decide)).trans h7244)
          ((hfr2 7247 (by decide)).trans h7247')
    · exact PostL.stop (by simp [code, succ, he, word32, hbw])
  | _ => exact PostL.stop (by simp [code, succ, he, word32])

/-! ### Second-pass scan sites (`finarr`, `word/down/up` of `.second` and `.loop2`) -/

private theorem sc2a_fresh {m : List (Nat × Value)} {base : Nat → Option Value} {ks : List Nat}
    (h : ks.all (fun r => freshFrom (m.map Prod.fst) r) = true) :
    ∀ r ∈ ks, toRegsOver m base r = base r :=
  fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp h r hr)

private theorem sc2a_upd {f g : Nat → Option Value} {a : Nat} {b : Option Value} {ks : List Nat}
    (ha : ks.contains a = false) (hg : ∀ r ∈ ks, f r = g r) :
    ∀ r ∈ ks, Function.update f a b r = g r := by
  intro r hr
  rw [Function.update_of_ne (by rintro rfl; simp [hr] at ha)]
  exact hg r hr

local macro "sc2a_keep" : tactic => `(tactic| (
  try dsimp only
  first
  | exact sc2a_fresh (by simp only [List.map_cons, List.map_nil]; decide)
  | repeat (first | exact fun _ _ => rfl | refine sc2a_upd (by decide) ?_)))

private theorem sc2a_next_setReg {pc r : Nat} {regs : Nat → Option Value} {cf : Option Bool}
    {v : Value} : PTX.next (setReg ⟨pc, regs, cf, 0, [], none⟩ r v) =
      ⟨pc + 1, toRegsOver [(r, v)] regs, cf, 0, [], none⟩ := by
  simp only [PTX.next, setReg, TState.mk.injEq, true_and, and_true]
  funext k; by_cases hk : k = r
  · subst hk; simp [toRegsOver, Function.update]
  · simp [toRegsOver, Function.update, hk]

private theorem sc2a_afterLoad1 {pc r : Nat} {regs : Nat → Option Value} {cf : Option Bool}
    {ds : List Nat} {bs : List (Option Byte)} {v : Value} (hds : ds = [r])
    (h : rebuild 3 bs = .ok v) :
    afterLoad ⟨pc, regs, cf, 0, [], none⟩ ds bs =
      ⟨pc + 1, Function.update regs r (some v), cf, 0, [], none⟩ := by
  subst hds; simp [afterLoad, h, setRegs, setReg]

private theorem stepAt_finarr {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' .finarr v) := by
  refine stepAtL_of_post Shard5.code_bar_12 rfl rfl ?_
  intro t e u hat _ hf
  have hu := fires_barArrive_cont hf
  subst hu
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 7616 := hpc
  obtain rfl : sub = 0 := hsub
  dsimp only at hflt hacc; subst hflt hacc
  simp only [SiteRegs, rS4_eq, rS5_eq, rS4c_eq] at hsr
  obtain ⟨hl, hsk, -, hgt, -, hb, hpp⟩ := hsr
  have hq : regs 7506 = some (b64 p.cuQBase) := by
    have := hst.2.2.2.2.2.2.2.2.2.2.2; simpa only [rStart_eq] using this
  cases hc : scmp .gt .s (laneW L g) (paramW p.batch)
  · rw [hc] at hgt
    refine .lands (path := Paths5.path_entry_819 ++ Paths5.path_entry_820)
      (d' := D.mk' (.word .second) v) (by simp [succ, passStart, D.ite, hc])
      (Step.checkCodeTable_append Paths5.path_entry_819_ok Paths5.path_entry_820_ok) ?_
    refine ⟨_, by pcc_sm [hgt, hl, hq, Paths5.path_entry_819, Paths5.path_entry_820], ?_,
      show Inv (D.mk' (.word .second) _) from inv_mk _ rfl⟩
    refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
    · sc2a_keep
    · simp only [SiteRegs, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Function.update, hl, hsk, hb, hpp, r32, i32, laneW,
        truncBits_idem]
  · rw [hc] at hgt
    refine .lands (path := Paths5.path_entry_819)
      (d' := scAt (D.mk' .finarr v) (.down .second) fun c => { c with w := i32 0 })
      (by simp [succ, passStart, D.ite, hc]) Paths5.path_entry_819_ok ?_
    refine ⟨_, by pcc_sm [hgt, Paths5.path_entry_819], ?_,
      show Inv (D.mk' (.down .second) _) from inv_mk _ rfl⟩
    refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
    · sc2a_keep
    · simp only [SiteRegs, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Function.update, hl, hsk, hb, hpp, i32]

private theorem stepAt_word_second {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.word .second) v) := by
  refine stepAtL_of_post Shard5.code_load_85 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, bs, he, rfl⟩ := fires_mem_load_cont rfl rfl rfl rfl rfl rfl hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 7621 := hpc
  obtain rfl : sub = 0 := hsub
  dsimp only at hflt hacc; subst hflt hacc
  simp only [SiteRegs, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq] at hsr
  obtain ⟨hl, hsk, hb, hpp, -⟩ := hsr
  cases hrb : rebuild 3 bs with
  | error f => exact .fault (f := f) (by simp [succ, he, hrb]) (by simp [afterLoad, hrb])
  | ok x =>
    cases x with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .here
          (d' := scAt (D.mk' (.word .second) v) (.down .second) fun c => { c with w := x })
          (by simp [succ, he, hrb, word32]) ?_
          (show Inv (D.mk' (.down .second) _) from inv_mk _ rfl)
        simp only [MemAccess.regs, List.filterMap_cons, List.filterMap_nil, id]
        rw [sc2a_afterLoad1 rfl hrb]
        refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
        · sc2a_keep
        · simp only [SiteRegs, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Function.update, hl, hsk, hb, hpp]
      · exact .stop (by simp [succ, he, hrb, word32, hbw])
    | _ => exact .stop (by simp [succ, he, hrb, word32])

private theorem stepAt_word_loop2 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.word .loop2) v) := by
  refine stepAtL_of_post Shard5.code_load_86 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, bs, he, rfl⟩ := fires_mem_load_cont rfl rfl rfl rfl rfl rfl hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 7677 := hpc
  obtain rfl : sub = 0 := hsub
  dsimp only at hflt hacc; subst hflt hacc
  simp only [SiteRegs, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq] at hsr
  obtain ⟨hl, hh, hb, hpp, hc, hc1, hrq, hac, hgr, -⟩ := hsr
  cases hrb : rebuild 3 bs with
  | error f => exact .fault (f := f) (by simp [succ, he, hrb]) (by simp [afterLoad, hrb])
  | ok x =>
    cases x with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .lands (path := Paths5.path_entry_834) (by simp [succ, he, hrb, word32]; rfl)
          Paths5.path_entry_834_ok ?_
        simp only [MemAccess.regs, List.filterMap_cons, List.filterMap_nil, id]
        rw [sc2a_afterLoad1 rfl hrb]
        refine ⟨_, by pcc_sm [hl, Paths5.path_entry_834], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
        refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
        · sc2a_keep
        · simp only [SiteRegs, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [Function.update, hl, hh, hb, hpp, hc, hc1, hrq, hac, hgr, scmpi, PTX.compare,
              i32]
      · exact .stop (by simp [succ, he, hrb, word32, hbw])
    | _ => exact .stop (by simp [succ, he, hrb, word32])

private theorem sc2a_seg822 {L : Launch} {g : Nat} {regs : Nat → Option Value}
    {cf : Option Bool} {dn w : BitVec 64} (h : regs 1605 = some (w32 (sub32 dn w))) :
    ∃ regs', execPath Assumptions.all L g Paths5.path_entry_822
      ⟨7626, regs, cf, 0, [], none⟩ = some ⟨7636, regs', cf, 0, [], none⟩ ∧
      regs' 7262 = some (w32 (tilesOf dn w)) ∧
      ∀ k, k ∉ [5816, 5817, 5818, 5819, 5820, 654, 655, 656, 5821, 7262] →
        regs' k = regs k := by
  refine ⟨_, by pcc_sm [h, Paths5.path_entry_822], ?_, ?_⟩
  · simp only [Function.update_self]
    simp [tilesOf, sel, add32, sub32, shrs, shru, andi, scmpi, scmp, r32, i32, truncBits_idem,
      PTX.compare]
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    simp [Function.update, hk]

/-- The first-pass-style tile count of `.down .second` off the skip path (paths 821, 822). -/
private theorem sc2a_seg_d2 {L : Launch} {g : Nat} {regs : Nat → Option Value}
    {cf : Option Bool} {x w : BitVec 64} (hx : regs 5815 = some (.bits 32 x))
    (hw : regs 7259 = some (w32 w)) (hsk : regs 441 = some (.pred false)) :
    ∃ regs', execPath Assumptions.all L g (Paths5.path_entry_821 ++ Paths5.path_entry_822)
      ⟨7623, regs, cf, 0, [], none⟩ = some ⟨7636, regs', cf, 0, [], none⟩ ∧
      regs' 7262 = some (w32 (tilesOf x w)) ∧
      ∀ k, k ∉ [1605, 5816, 5817, 5818, 5819, 5820, 654, 655, 656, 5821, 7262] →
        regs' k = regs k := by
  have h1 : execPath Assumptions.all L g Paths5.path_entry_821 ⟨7623, regs, cf, 0, [], none⟩ =
      some ⟨7626, Function.update (Function.update regs 1605 (some (w32 (sub32 x w)))) 7262
        (some (w32 (i32 0))), cf, 0, [], none⟩ := by
    pcc_sm [hx, hw, hsk, Paths5.path_entry_821]
  obtain ⟨regs', h2, h7262, hk⟩ := sc2a_seg822 (L := L) (g := g) (cf := cf) (dn := x) (w := w)
    (regs := Function.update (Function.update regs 1605 (some (w32 (sub32 x w)))) 7262
        (some (w32 (i32 0)))) (by simp [Function.update])
  refine ⟨regs', execPath_append h1 h2, h7262, fun k hm => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
  rw [hk k (by simp [hm])]
  simp [Function.update, hm]

private theorem stepAt_down_second {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) : StepAtL (code p L g) (D.mk' (.down .second) v) := by
  refine stepAtL_of_post Shard5.code_shfl_322 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 7622 := hpc
  obtain rfl : sub = 0 := hsub
  dsimp only at hflt hacc; subst hflt hacc
  simp only [SiteRegs, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq] at hsr
  obtain ⟨hl, hsk, hb, hpp, hw⟩ := hsr
  have h17 := param17_eq hp
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc2a_next_setReg]
      cases hs : skipFirst p L g
      · rw [hs] at hsk
        obtain ⟨regs', hx12, h7262, hk⟩ := sc2a_seg_d2 (L := L) (g := g) (cf := cf)
          (regs := toRegsOver [(5815, .bits 32 x)] regs) (x := x) (w := v.sc.w)
          (by simp [toRegsOver]) (by simp [toRegsOver, hw]) (by simp [toRegsOver, hsk])
        have hl' : regs' 1215 = some (w32 (laneW L g)) := by
          rw [hk 1215 (by decide)]; simpa [toRegsOver] using hl
        have hsk' : regs' 441 = some (.pred false) := by
          rw [hk 441 (by decide)]; simpa [toRegsOver] using hsk
        have hb' : regs' 7151 = some (w32 (paramW p.batch)) := by
          rw [hk 7151 (by decide)]; simpa [toRegsOver] using hb
        have hpp' : regs' 7258 = some (w32 v.ppar) := by
          rw [hk 7258 (by decide)]; simpa [toRegsOver] using hpp
        refine .lands (path := Paths5.path_entry_821 ++ Paths5.path_entry_822 ++
            Paths5.path_entry_823) (by simp [succ, he, word32]; rfl)
          (Step.checkCodeTable_append (Step.checkCodeTable_append Paths5.path_entry_821_ok
            Paths5.path_entry_822_ok) Paths5.path_entry_823_ok) ?_
        refine ⟨_, execPath_append hx12 (by pcc_sm [hl', h17, Paths5.path_entry_823]), ?_,
          .inl ⟨rfl, rfl, rfl⟩⟩
        refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst fun r hr => ?_, ?_⟩
        · simp only [kStart, List.mem_cons, List.not_mem_nil, or_false] at hr
          have hr' := hk r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [Function.update, hr', toRegsOver]
        · simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
            simp [hl', hsk', hb', hpp', h7262, hs, tlOf, headsW, paramW, sel,
              scmpi, PTX.compare, i32, r32, truncBits_idem]
      · rw [hs] at hsk
        refine .lands (path := Paths5.path_entry_821 ++ Paths5.path_entry_823)
          (by simp [succ, he, word32]; rfl)
          (Step.checkCodeTable_append Paths5.path_entry_821_ok Paths5.path_entry_823_ok) ?_
        refine ⟨_, by pcc_sm [hl, hsk, hw, h17, Paths5.path_entry_821, Paths5.path_entry_823],
          ?_, .inl ⟨rfl, rfl, rfl⟩⟩
        refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
        · sc2a_keep
        · simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
            simp [toRegsOver, hl, hsk, hb, hpp, hs, tlOf, headsW, paramW, sel, scmpi,
              PTX.compare, i32, r32, truncBits_idem]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc2a_seg836 {L : Launch} {g : Nat} {regs : Nat → Option Value}
    {cf : Option Bool} {dn w : BitVec 64} (h : regs 1610 = some (w32 (sub32 dn w))) :
    ∃ regs', execPath Assumptions.all L g Paths5.path_entry_836
      ⟨7685, regs, cf, 0, [], none⟩ = some ⟨7695, regs', cf, 0, [], none⟩ ∧
      regs' 7262 = some (w32 (tilesOf dn w)) ∧
      ∀ k, k ∉ [5837, 5838, 5839, 5840, 5841, 668, 669, 670, 5842, 7262] →
        regs' k = regs k := by
  refine ⟨_, by pcc_sm [h, Paths5.path_entry_836], ?_, ?_⟩
  · simp only [Function.update_self]
    simp [tilesOf, sel, add32, sub32, shrs, shru, andi, scmpi, scmp, r32, i32, truncBits_idem,
      PTX.compare]
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    simp [Function.update, hk]

/-- `.down .loop2` off the skip path (paths 835, 836): the tile count. -/
private theorem sc2a_seg_dl2 {L : Launch} {g : Nat} {regs : Nat → Option Value}
    {cf : Option Bool} {x w q b : BitVec 64} {a : Bool} (hx : regs 5836 = some (.bits 32 x))
    (hw : regs 7261 = some (w32 w)) (ha : regs 665 = some (.pred a))
    (hq : regs 1609 = some (w32 q)) (hb : regs 7151 = some (w32 b))
    (hc : (a || scmp .ge .s q b) = false) :
    ∃ regs', execPath Assumptions.all L g (Paths5.path_entry_835 ++ Paths5.path_entry_836)
      ⟨7680, regs, cf, 0, [], none⟩ = some ⟨7695, regs', cf, 0, [], none⟩ ∧
      regs' 7262 = some (w32 (tilesOf x w)) ∧
      ∀ k, k ∉ [1610, 666, 667, 5837, 5838, 5839, 5840, 5841, 668, 669, 670, 5842, 7262] →
        regs' k = regs k := by
  have hc' : (a || decide (toSigned 32 (truncBits 32 b) ≤ toSigned 32 (truncBits 32 q))) =
      false := by simpa [scmp, PTX.compare, r32] using hc
  have h1 : ∃ r1, execPath Assumptions.all L g Paths5.path_entry_835
      ⟨7680, regs, cf, 0, [], none⟩ = some ⟨7685, r1, cf, 0, [], none⟩ ∧
      r1 1610 = some (w32 (sub32 x w)) ∧
      ∀ k, k ∉ [1610, 666, 667, 7262] → r1 k = regs k := by
    refine ⟨_, by pcc_sm [hx, hw, ha, hq, hb, hc', Paths5.path_entry_835], ?_, ?_⟩
    · simp [Function.update]
    · intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      simp [Function.update, hk]
  obtain ⟨r1, hx1, h1610, hk1⟩ := h1
  obtain ⟨regs', h2, h7262, hk⟩ := sc2a_seg836 (L := L) (g := g) (cf := cf) h1610
  refine ⟨regs', execPath_append hx1 h2, h7262, fun k hm => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
  rw [hk k (by simp [hm]), hk1 k (by simp [hm])]

/-- `.down .loop2` on the skip path (path 835): no tiles. -/
private theorem sc2a_seg_dl2s {L : Launch} {g : Nat} {regs : Nat → Option Value}
    {cf : Option Bool} {x w q b : BitVec 64} {a : Bool} (hx : regs 5836 = some (.bits 32 x))
    (hw : regs 7261 = some (w32 w)) (ha : regs 665 = some (.pred a))
    (hq : regs 1609 = some (w32 q)) (hb : regs 7151 = some (w32 b))
    (hc : (a || scmp .ge .s q b) = true) :
    ∃ regs', execPath Assumptions.all L g Paths5.path_entry_835
      ⟨7680, regs, cf, 0, [], none⟩ = some ⟨7695, regs', cf, 0, [], none⟩ ∧
      regs' 7262 = some (w32 (i32 0)) ∧
      ∀ k, k ∉ [1610, 666, 667, 7262] → regs' k = regs k := by
  have hc' : (a || decide (toSigned 32 (truncBits 32 b) ≤ toSigned 32 (truncBits 32 q))) =
      true := by simpa [scmp, PTX.compare, r32] using hc
  refine ⟨_, by pcc_sm [hx, hw, ha, hq, hb, hc', Paths5.path_entry_835], ?_, ?_⟩
  · simp [Function.update, i32]
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    simp [Function.update, hk]

private theorem stepAt_down_loop2 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.down .loop2) v) := by
  refine stepAtL_of_post Shard5.code_shfl_329 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 7679 := hpc
  obtain rfl : sub = 0 := hsub
  dsimp only at hflt hacc; subst hflt hacc
  simp only [SiteRegs, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq] at hsr
  obtain ⟨hl, hh, hb, hpp, hc, hc1, hrq, hac, hgr, hw, h665⟩ := hsr
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc2a_next_setReg]
      have hx0 : toRegsOver [(5836, .bits 32 x)] regs 5836 = some (.bits 32 x) := by
        simp [toRegsOver]
      have hw0 : toRegsOver [(5836, .bits 32 x)] regs 7261 = some (w32 v.sc.w) := by
        simpa [toRegsOver] using hw
      have ha0 : toRegsOver [(5836, .bits 32 x)] regs 665 =
          some (.pred (scmpi .eq .b (laneW L g) 31)) := by simpa [toRegsOver] using h665
      have hq0 : toRegsOver [(5836, .bits 32 x)] regs 1609 =
          some (w32 (reqOf L g v.sc.grp)) := by simpa [toRegsOver] using hrq
      have hb0 : toRegsOver [(5836, .bits 32 x)] regs 7151 = some (w32 (paramW p.batch)) := by
        simpa [toRegsOver] using hb
      obtain ⟨path, hck, regs', hx12, h7262, hk⟩ : ∃ path, checkCodeTable kernel path ∧
          ∃ regs', execPath Assumptions.all L g path
            ⟨7680, toRegsOver [(5836, .bits 32 x)] regs, cf, 0, [], none⟩ =
              some ⟨7695, regs', cf, 0, [], none⟩ ∧
            regs' 7262 = some (w32 (tlOf p L g .loop2 v.sc x)) ∧
            ∀ k, k ∉ [1610, 666, 667, 5837, 5838, 5839, 5840, 5841, 668, 669, 670, 5842,
              7262] → regs' k = toRegsOver [(5836, .bits 32 x)] regs k := by
        cases hs : skipLoop p L g true v.sc.grp
        · obtain ⟨regs', h1, h2, h3⟩ := sc2a_seg_dl2 (L := L) (g := g) (cf := cf) hx0 hw0 ha0
            hq0 hb0 hs
          exact ⟨_, Step.checkCodeTable_append Paths5.path_entry_835_ok
            Paths5.path_entry_836_ok, regs', h1, by simpa [tlOf, hs, sel] using h2, h3⟩
        · obtain ⟨regs', h1, h2, h3⟩ := sc2a_seg_dl2s (L := L) (g := g) (cf := cf) hx0 hw0 ha0
            hq0 hb0 hs
          refine ⟨_, Paths5.path_entry_835_ok, regs', h1, by simpa [tlOf, hs, sel] using h2,
            fun k hm => h3 k ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; omega
      have hkr : ∀ k, k ∉ [5836, 1610, 666, 667, 5837, 5838, 5839, 5840, 5841, 668, 669, 670,
          5842, 7262] → regs' k = regs k := by
        intro k hm
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
        rw [hk k (by simp [hm])]; simp [toRegsOver, hm]
      have hl' : regs' 1215 = some (w32 (laneW L g)) := by rw [hkr 1215 (by decide)]; exact hl
      refine .lands (path := path ++ Paths5.path_entry_837) (by simp [succ, he, word32]; rfl)
        (Step.checkCodeTable_append hck Paths5.path_entry_837_ok) ?_
      refine ⟨_, execPath_append hx12 (by pcc_sm [hl', Paths5.path_entry_837]), ?_,
        .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst fun r hr => ?_, ?_⟩
      · simp only [kStart, List.mem_cons, List.not_mem_nil, or_false] at hr
        have hr' := hkr r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [Function.update, hr']
      · simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
          ?_⟩ <;>
          simp [Function.update, hkr, hl, hh, hb, hpp, hc, hc1, hrq, hac, hgr, h7262,
            scmpi, PTX.compare, i32, r32, truncBits_idem]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc2a_up_second0 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .second 0) v) := by
  refine stepAtL_of_post Shard5.code_shfl_323 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 7642 := hpc
  obtain rfl : sub = 0 := hsub
  dsimp only at hflt hacc; subst hflt hacc
  simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq] at hsr
  obtain ⟨hl, hsk, hb, hpp, hh, htl, ⟨hq0, hq1, hq2, hq3, hq4⟩, -, -, -, -⟩ := hsr
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc2a_next_setReg]
      refine .lands (path := Paths5.path_entry_824) (by simp [succ, he, word32]; rfl)
        Paths5.path_entry_824_ok ?_
      refine ⟨_, by pcc_sm [hq4, htl, Paths5.path_entry_824], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc2a_keep
      · simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
          simp [toRegsOver, hl, hsk, hb, hpp, hh, htl, hq0, hq1, hq2, hq3, hq4, PTX.compare,
            truncBits_idem, ps1, psk, sel, add32, scmpi, r32, i32, laneW]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc2a_up_second1 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .second 1) v) := by
  refine stepAtL_of_post Shard5.code_shfl_324 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 7645 := hpc
  obtain rfl : sub = 0 := hsub
  dsimp only at hflt hacc; subst hflt hacc
  simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq] at hsr
  obtain ⟨hl, hsk, hb, hpp, hh, htl, ⟨hq0, hq1, hq2, hq3, hq4⟩, hg1, -, -, -⟩ := hsr
  have hg1 := hg1 (by decide)
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc2a_next_setReg]
      refine .lands (path := Paths5.path_entry_825) (by simp [succ, he, word32]; rfl)
        Paths5.path_entry_825_ok ?_
      refine ⟨_, by pcc_sm [hq3, hg1, Paths5.path_entry_825], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc2a_keep
      · simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
          simp [toRegsOver, hl, hsk, hb, hpp, hh, htl, hq0, hq1, hq2, hq3, hq4, hg1, PTX.compare,
            truncBits_idem, ps1, psk, sel, add32, scmpi, r32, i32, laneW]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc2a_up_second2 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .second 2) v) := by
  refine stepAtL_of_post Shard5.code_shfl_325 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 7648 := hpc
  obtain rfl : sub = 0 := hsub
  dsimp only at hflt hacc; subst hflt hacc
  simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq] at hsr
  obtain ⟨hl, hsk, hb, hpp, hh, htl, ⟨hq0, hq1, hq2, hq3, hq4⟩, hg1, hg2, -, -⟩ := hsr
  have hg1 := hg1 (by decide)
  have hg2 := hg2 (by decide)
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc2a_next_setReg]
      refine .lands (path := Paths5.path_entry_826) (by simp [succ, he, word32]; rfl)
        Paths5.path_entry_826_ok ?_
      refine ⟨_, by pcc_sm [hq2, hg2, Paths5.path_entry_826], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc2a_keep
      · simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
          simp [toRegsOver, hl, hsk, hb, hpp, hh, htl, hq0, hq1, hq2, hq3, hq4, hg1, hg2,
            PTX.compare, truncBits_idem, ps1, psk, sel, add32, scmpi, r32, i32, laneW]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc2a_up_second3 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .second 3) v) := by
  refine stepAtL_of_post Shard5.code_shfl_326 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 7651 := hpc
  obtain rfl : sub = 0 := hsub
  dsimp only at hflt hacc; subst hflt hacc
  simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq] at hsr
  obtain ⟨hl, hsk, hb, hpp, hh, htl, ⟨hq0, hq1, hq2, hq3, hq4⟩, hg1, hg2, hg3, -⟩ := hsr
  have hg1 := hg1 (by decide)
  have hg2 := hg2 (by decide)
  have hg3 := hg3 (by decide)
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc2a_next_setReg]
      refine .lands (path := Paths5.path_entry_827) (by simp [succ, he, word32]; rfl)
        Paths5.path_entry_827_ok ?_
      refine ⟨_, by pcc_sm [hq1, hg3, Paths5.path_entry_827], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc2a_keep
      · simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
          simp [toRegsOver, hl, hsk, hb, hpp, hh, htl, hq0, hq1, hq2, hq3, hq4, hg1, hg2, hg3,
            PTX.compare, truncBits_idem, ps1, psk, sel, add32, scmpi, r32, i32, laneW]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc2a_up_second4 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .second 4) v) := by
  refine stepAtL_of_post Shard5.code_shfl_327 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 7654 := hpc
  obtain rfl : sub = 0 := hsub
  dsimp only at hflt hacc; subst hflt hacc
  simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq] at hsr
  obtain ⟨hl, hsk, hb, hpp, hh, htl, ⟨hq0, hq1, hq2, hq3, hq4⟩, hg1, hg2, hg3, hg4⟩ := hsr
  have hg1 := hg1 (by decide)
  have hg2 := hg2 (by decide)
  have hg3 := hg3 (by decide)
  have hg4 := hg4 (by decide)
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc2a_next_setReg]
      refine .lands (path := Paths5.path_entry_828) (by simp [succ, he, word32]; rfl)
        Paths5.path_entry_828_ok ?_
      refine ⟨_, by pcc_sm [hq0, hg4, Paths5.path_entry_828], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc2a_keep
      · simp only [SiteRegs, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [toRegsOver, hl, hsk, hb, hpp, hh, htl, PTX.compare, truncBits_idem,
            prefixD, prefixOf, ps1, psk, sel, add32, scmpi, r32, i32, laneW]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc2a_up_loop20 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .loop2 0) v) := by
  refine stepAtL_of_post Shard5.code_shfl_330 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 7700 := hpc
  obtain rfl : sub = 0 := hsub
  dsimp only at hflt hacc; subst hflt hacc
  simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq] at hsr
  obtain ⟨hl, hh, hb, hpp, hc, hc1, hrq, hac, hgr, htl, ⟨hq0, hq1, hq2, hq3, hq4⟩,
    -, -, -, -⟩ := hsr
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc2a_next_setReg]
      refine .lands (path := Paths5.path_entry_838) (by simp [succ, he, word32]; rfl)
        Paths5.path_entry_838_ok ?_
      refine ⟨_, by pcc_sm [hq4, htl, Paths5.path_entry_838], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc2a_keep
      · simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
          ?_⟩ <;>
          simp [toRegsOver, hl, hh, hb, hpp, hc, hc1, hrq, hac, hgr, htl, hq0, hq1, hq2, hq3, hq4,
            PTX.compare,
            truncBits_idem, ps1, psk, sel, add32, scmpi, r32, i32, laneW]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc2a_up_loop21 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .loop2 1) v) := by
  refine stepAtL_of_post Shard5.code_shfl_331 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 7703 := hpc
  obtain rfl : sub = 0 := hsub
  dsimp only at hflt hacc; subst hflt hacc
  simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq] at hsr
  obtain ⟨hl, hh, hb, hpp, hc, hc1, hrq, hac, hgr, htl, ⟨hq0, hq1, hq2, hq3, hq4⟩,
    hg1, -, -, -⟩ := hsr
  have hg1 := hg1 (by decide)
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc2a_next_setReg]
      refine .lands (path := Paths5.path_entry_839) (by simp [succ, he, word32]; rfl)
        Paths5.path_entry_839_ok ?_
      refine ⟨_, by pcc_sm [hq3, hg1, Paths5.path_entry_839], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc2a_keep
      · simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
          ?_⟩ <;>
          simp [toRegsOver, hl, hh, hb, hpp, hc, hc1, hrq, hac, hgr, htl, hq0, hq1, hq2, hq3, hq4,
            hg1, PTX.compare,
            truncBits_idem, ps1, psk, sel, add32, scmpi, r32, i32, laneW]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc2a_up_loop22 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .loop2 2) v) := by
  refine stepAtL_of_post Shard5.code_shfl_332 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 7706 := hpc
  obtain rfl : sub = 0 := hsub
  dsimp only at hflt hacc; subst hflt hacc
  simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq] at hsr
  obtain ⟨hl, hh, hb, hpp, hc, hc1, hrq, hac, hgr, htl, ⟨hq0, hq1, hq2, hq3, hq4⟩,
    hg1, hg2, -, -⟩ := hsr
  have hg1 := hg1 (by decide)
  have hg2 := hg2 (by decide)
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc2a_next_setReg]
      refine .lands (path := Paths5.path_entry_840) (by simp [succ, he, word32]; rfl)
        Paths5.path_entry_840_ok ?_
      refine ⟨_, by pcc_sm [hq2, hg2, Paths5.path_entry_840], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc2a_keep
      · simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
          ?_⟩ <;>
          simp [toRegsOver, hl, hh, hb, hpp, hc, hc1, hrq, hac, hgr, htl, hq0, hq1, hq2, hq3, hq4,
            hg1, hg2,
            PTX.compare, truncBits_idem, ps1, psk, sel, add32, scmpi, r32, i32, laneW]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc2a_up_loop23 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .loop2 3) v) := by
  refine stepAtL_of_post Shard5.code_shfl_333 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 7709 := hpc
  obtain rfl : sub = 0 := hsub
  dsimp only at hflt hacc; subst hflt hacc
  simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq] at hsr
  obtain ⟨hl, hh, hb, hpp, hc, hc1, hrq, hac, hgr, htl, ⟨hq0, hq1, hq2, hq3, hq4⟩,
    hg1, hg2, hg3, -⟩ := hsr
  have hg1 := hg1 (by decide)
  have hg2 := hg2 (by decide)
  have hg3 := hg3 (by decide)
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc2a_next_setReg]
      refine .lands (path := Paths5.path_entry_841) (by simp [succ, he, word32]; rfl)
        Paths5.path_entry_841_ok ?_
      refine ⟨_, by pcc_sm [hq1, hg3, Paths5.path_entry_841], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc2a_keep
      · simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
          ?_⟩ <;>
          simp [toRegsOver, hl, hh, hb, hpp, hc, hc1, hrq, hac, hgr, htl, hq0, hq1, hq2, hq3, hq4,
            hg1, hg2, hg3,
            PTX.compare, truncBits_idem, ps1, psk, sel, add32, scmpi, r32, i32, laneW]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc2a_up_loop24 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .loop2 4) v) := by
  refine stepAtL_of_post Shard5.code_shfl_334 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 7712 := hpc
  obtain rfl : sub = 0 := hsub
  dsimp only at hflt hacc; subst hflt hacc
  simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq] at hsr
  obtain ⟨hl, hh, hb, hpp, hc, hc1, hrq, hac, hgr, htl, ⟨hq0, hq1, hq2, hq3, hq4⟩,
    hg1, hg2, hg3, hg4⟩ := hsr
  have hg1 := hg1 (by decide)
  have hg2 := hg2 (by decide)
  have hg3 := hg3 (by decide)
  have hg4 := hg4 (by decide)
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc2a_next_setReg]
      refine .lands (path := Paths5.path_entry_842) (by simp [succ, he, word32]; rfl)
        Paths5.path_entry_842_ok ?_
      refine ⟨_, by pcc_sm [hq0, hg4, Paths5.path_entry_842], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc2a_keep
      · simp only [SiteRegs, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [toRegsOver, hl, hh, hb, hpp, hc, hc1, hrq, hac, hgr, htl, PTX.compare,
            truncBits_idem,
            prefixD, prefixOf, ps1, psk, sel, add32, scmpi, r32, i32, laneW]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem stepAt_up_second {p : Params} {L : Launch} {g : Nat} (j : Fin 5) (v : V) :
    StepAtL (code p L g) (D.mk' (.up .second j) v) := by
  match j with
  | 0 => exact sc2a_up_second0 v
  | 1 => exact sc2a_up_second1 v
  | 2 => exact sc2a_up_second2 v
  | 3 => exact sc2a_up_second3 v
  | 4 => exact sc2a_up_second4 v

private theorem stepAt_up_loop2 {p : Params} {L : Launch} {g : Nat} (j : Fin 5) (v : V) :
    StepAtL (code p L g) (D.mk' (.up .loop2 j) v) := by
  match j with
  | 0 => exact sc2a_up_loop20 v
  | 1 => exact sc2a_up_loop21 v
  | 2 => exact sc2a_up_loop22 v
  | 3 => exact sc2a_up_loop23 v
  | 4 => exact sc2a_up_loop24 v

/-! ## SC3F: `tiles false` -/

private theorem sc3f_execInstr_selp {L : Launch} {g d p w : Nat} {ik : IType} {a b : Opnd}
    {t : TState} {c : Bool} {va vb : BitVec 64} (hf : t.fault = none)
    (hloc : (Op.int ⟨.selp, .int ik w, false, [some d], [a, b, .reg p]⟩).isLocal = true)
    (hp : readReg t p = .ok (.pred c))
    (ha : readValue L g t w a = .ok (.bits w va))
    (hb : readValue L g t w b = .ok (.bits w vb)) (hw : (Value.bits w va).bytes = w / 8)
    (hwb : (Value.bits w vb).bytes = w / 8) :
    execInstr [] L g ⟨none, .int ⟨.selp, .int ik w, false, [some d], [a, b, .reg p]⟩⟩ t =
      some (PTX.next (setReg t d (.bits w (if c = true then va else vb)))) := by
  apply execInstr_unguarded hf hloc
  rw [execLocalA_nil, execLocal_selp rfl]
  simp only [execMove, hp, bind, Except.bind]
  cases c <;> simp [DType.width, ha, hb, hw, hwb, pure, Except.pure]

private theorem sc3f_execPath_cons_selp {L : Launch} {g pc pc0 sub d p w : Nat} {ik : IType}
    {a b : Opnd} {rest : List (Nat × Instr)} {m : List (Nat × Value)}
    {regs : Nat → Option Value} {cf : Option Bool} {acc : List Value} {t' : TState} {c : Bool}
    {va vb : BitVec 64} (hpc : pc = pc0)
    (hloc : (Op.int ⟨.selp, .int ik w, false, [some d], [a, b, .reg p]⟩).isLocal = true)
    (hp : readReg ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ p = .ok (.pred c))
    (ha : readValue L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ w a = .ok (.bits w va))
    (hb : readValue L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ w b = .ok (.bits w vb))
    (hw : (Value.bits w va).bytes = w / 8) (hwb : (Value.bits w vb).bytes = w / 8)
    (hrest : execPath [] L g rest
      ⟨pc + 1, toRegsOver (insReg d (.bits w (if c = true then va else vb)) m) regs,
        cf, sub, acc, none⟩ = some t') :
    execPath [] L g
      ((pc0, ⟨none, .int ⟨.selp, .int ik w, false, [some d], [a, b, .reg p]⟩⟩) :: rest)
      ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ = some t' := by
  have hx := sc3f_execInstr_selp rfl hloc hp ha hb hw hwb
  simp only [PTX.next, setReg_mk_toRegsOver] at hx
  exact (execPath_cons_some hpc hx).trans hrest

private theorem sc3f_execInstr_div {L : Launch} {g d : Nat} {a b : Opnd} {t : TState}
    {va vb : BitVec 64} {q : Int} (hf : t.fault = none)
    (hloc : (Op.int ⟨.div, .int .s 32, false, [some d], [a, b]⟩).isLocal = true)
    (ha : readBits L g t 32 a = .ok va) (hb : readBits L g t 32 b = .ok vb)
    (hd : intDiv .s 32 va vb = .ok q) :
    execInstr [] L g ⟨none, .int ⟨.div, .int .s 32, false, [some d], [a, b]⟩⟩ t =
      some (PTX.next (setReg t d (.bits 32 (intBits 32 q)))) := by
  apply execInstr_unguarded hf hloc
  rw [execLocalA_nil]
  simp [execLocal, Op.rule, IntInstr.rule, execInt, DType.intLanes?, DType.width,
    ha, hb, hd, bind, Except.bind, pure, Except.pure, intResult]

private theorem sc3f_execPath_cons_div {L : Launch} {g pc pc0 sub d : Nat} {a b : Opnd}
    {rest : List (Nat × Instr)} {m : List (Nat × Value)} {regs : Nat → Option Value}
    {cf : Option Bool} {acc : List Value} {t' : TState} {va vb : BitVec 64} {q : Int}
    (hpc : pc = pc0)
    (hloc : (Op.int ⟨.div, .int .s 32, false, [some d], [a, b]⟩).isLocal = true)
    (ha : readBits L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 a = .ok va)
    (hb : readBits L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 b = .ok vb)
    (hd : intDiv .s 32 va vb = .ok q)
    (hrest : execPath [] L g rest
      ⟨pc + 1, toRegsOver (insReg d (.bits 32 (intBits 32 q)) m) regs,
        cf, sub, acc, none⟩ = some t') :
    execPath [] L g
      ((pc0, ⟨none, .int ⟨.div, .int .s 32, false, [some d], [a, b]⟩⟩) :: rest)
      ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ = some t' := by
  have hx := sc3f_execInstr_div rfl hloc ha hb hd
  simp only [PTX.next, setReg_mk_toRegsOver] at hx
  exact (execPath_cons_some hpc hx).trans hrest

private theorem sc3f_mod32_mod64 (n : Nat) :
    n % 4294967296 % 18446744073709551616 = n % 4294967296 := Nat.mod_eq_of_lt (by omega)

private theorem sc3f_mod64_mod32 (n : Nat) :
    n % 18446744073709551616 % 4294967296 = n % 4294967296 := Nat.mod_mod_of_dvd _ (by decide)

private theorem sc3f_trunc32_idem (x : BitVec 64) :
    truncBits 32 (truncBits 32 x) = truncBits 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, sc3f_mod32_mod64, Nat.mod_mod, Nat.reducePow]

private theorem sc3f_trunc64 (x : BitVec 64) : truncBits 64 x = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, Nat.mod_mod]
  exact Nat.mod_eq_of_lt x.isLt

private theorem sc3f_toSigned32_trunc (x : BitVec 64) :
    toSigned 32 (truncBits 32 x) = toSigned 32 x := by
  simp only [toSigned, truncBits, BitVec.toNat_ofNat, sc3f_mod32_mod64, Nat.mod_mod,
    Nat.reducePow]

private theorem sc3f_trunc32_ite (c : Prop) [Decidable c] (a b : BitVec 64) :
    truncBits 32 (if c then a else b) = if c then truncBits 32 a else truncBits 32 b := by
  split_ifs <;> rfl

private theorem sc3f_execPath_ite_true {A : List Assumption} {L : Launch} {g : Nat}
    {path : List (Nat × Instr)} {c : Prop} [Decidable c] {t1 t2 : TState} {r : Option TState}
    (hc : c) (h : execPath A L g path t1 = r) :
    execPath A L g path (if c then t1 else t2) = r := by
  simpa [hc] using h

private theorem sc3f_execPath_ite_false {A : List Assumption} {L : Launch} {g : Nat}
    {path : List (Nat × Instr)} {c : Prop} [Decidable c] {t1 t2 : TState} {r : Option TState}
    (hc : ¬ c) (h : execPath A L g path t2 = r) :
    execPath A L g path (if c then t1 else t2) = r := by
  simpa [hc] using h

local macro "sc3f_step" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    first
      | (pcc_unroll_step [Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
           Int.ofNat_eq_natCast, $ts,*]
         try simp only [Bool.bne_false, Bool.bne_true, Bool.false_eq_true, Bool.not_false,
           Bool.not_true, ↓reduceIte, Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow,
           Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]
         try (first
           | (apply sc3f_execPath_ite_true; on_goal 1 =>
               (simp_all [PTX.compare, sc3f_mod32_mod64, sc3f_mod64_mod32,
                  Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
                  sc3f_trunc32_idem, sc3f_toSigned32_trunc,
                  ge_iff_le, Int.ofNat_inj, Bool.not_eq_true', Bool.not_eq_false',
                  Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff,
                  Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
                  decide_eq_false_iff_not, Int.not_lt, $ts,*]
                (try grind)
                done))
           | (apply sc3f_execPath_ite_false; on_goal 1 =>
               (simp_all [PTX.compare, sc3f_mod32_mod64, sc3f_mod64_mod32,
                  Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
                  sc3f_trunc32_idem, sc3f_toSigned32_trunc,
                  ge_iff_le, Int.ofNat_inj, Bool.not_eq_true', Bool.not_eq_false',
                  Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff,
                  Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
                  decide_eq_false_iff_not, Int.not_lt, $ts,*]
                (try grind)
                done)))
         try simp only [PTX.skip])
      | (apply sc3f_execPath_cons_selp
         (on_goal 1 => first | rfl | omega)
         (on_goal 1 => rfl)
         (on_goal 1 =>
           simp only [PTX.readReg, PTX.V5.Tactics.reduceToRegsOver, PTX.V5.Cert.toRegsOver_nil,
             Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
             Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 =>
           simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 =>
           simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 => rfl)
         (on_goal 1 => rfl)
         (try simp only [PTX.V5.Tactics.reduceInsReg]))
      | (apply sc3f_execPath_cons_div
         (on_goal 1 => first | rfl | omega)
         (on_goal 1 => rfl)
         (on_goal 1 =>
           simp only [PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 =>
           simp only [PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 => first | assumption | (simp only [$ts,*]; done))
         (try simp only [PTX.V5.Tactics.reduceInsReg]))))

local macro "sc3f_pcc" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try rw [execPath_core_eq (by decide +kernel)]
    try dsimp only [HAppend.hAppend, Append.append, List.append, List.take, List.drop, $ts,*]
    try pcc_over_init
    (repeat sc3f_step [$ts,*])
    try rfl))

private theorem sc3f_setReg_ne {t : TState} {d r : Nat} {v : Value} (h : r ≠ d) :
    (setReg t d v).regs r = t.regs r := by
  simp [setReg, Function.update_of_ne h]

private theorem sc3f_afterLoad1 {t : TState} {ds : List Nat} {d : Nat} {bs : List (Option Byte)}
    {v : Value} (hd : ds = [d]) (hs : t.sub = 0) (ha : t.acc = []) (hr : rebuild 3 bs = .ok v) :
    afterLoad t ds bs = PTX.next (setReg t d v) := by
  subst hd; cases t; simp only at hs ha; subst hs ha
  simp [afterLoad, hr, setRegs, PTX.next, setReg]

private theorem sc3f_afterLoad1_err {t : TState} {ds : List Nat} {bs : List (Option Byte)}
    {f : Fault} (hr : rebuild 3 bs = .error f) : (afterLoad t ds bs).fault = some f := by
  simp [afterLoad, hr]

private theorem sc3f_sub {l1 l2 : List Nat} (h : l1.all (fun r => l2.contains r) = true) :
    ∀ r ∈ l1, r ∈ l2 := fun r hr => by
  have := List.all_eq_true.mp h r hr
  simpa using this

/-- Frame a keep-list through a `toRegsOver` overlay and a prior frame fact `hfr`. -/
local macro "sc3f_fr" hfr:term : tactic =>
  `(tactic| exact fun r hr => (toRegsOver_of_fresh (List.all_eq_true.mp
    (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
    ($hfr r (sc3f_sub (by decide +kernel) r hr)))

/-- Read one overlay register written on the path. -/
local macro "sc3f_rd" : tactic =>
  `(tactic| (simp only [PTX.V5.Tactics.reduceToRegsOver, PTX.V5.Cert.toRegsOver_nil]; try rfl))

private theorem sc3f_u_beq_s : (some IType.u == some IType.s) = false := rfl
private theorem sc3f_s_beq_s : (some IType.s == some IType.s) = true := rfl
private theorem sc3f_tr16_8 : (truncBits 16 (BitVec.ofInt 64 8)).toNat = 8 := by decide

private theorem sc3f_min_3 : min 3 32 = 3 := rfl
private theorem sc3f_min_4 : min 4 32 = 4 := rfl
private theorem sc3f_min_5 : min 5 32 = 5 := rfl
private theorem sc3f_min_6 : min 6 32 = 6 := rfl
private theorem sc3f_min_8 : min 8 32 = 8 := rfl

private theorem sc3f_divOk_true {x y : BitVec 64} (h : divOk x y = true) :
    ∃ q, intDiv .s 32 (r32 x) (r32 y) = .ok q ∧ intBits 32 q = sdiv x y := by
  unfold divOk divOkAux sdiv divQAux at *
  cases hd : intDiv .s 32 (r32 x) (r32 y) with
  | ok q => exact ⟨q, rfl, rfl⟩
  | error f => simp [hd] at h

private theorem sc3f_divOk_false {x y : BitVec 64} (h : divOk x y = false) :
    ∃ f, intDiv .s 32 (r32 x) (r32 y) = .error f := by
  unfold divOk divOkAux at h
  cases hd : intDiv .s 32 (r32 x) (r32 y) with
  | ok q => simp [hd] at h
  | error f => exact ⟨f, rfl⟩

private theorem sc3f_take_ok {path : List (Nat × Instr)} {n : Nat}
    (h : checkCodeTable kernel path) : checkCodeTable kernel (path.take n) := by
  simp only [checkCodeTable, List.map_take]
  exact congrArg (List.take n) h

private theorem sc3f_code_get {path : List (Nat × Instr)} {i : Nat}
    (ht : checkCodeTable kernel path) (hi : i < path.length) :
    kernel.code[path[i].1]? = some path[i].2 := by
  have h := congrArg (fun l => l[i]?) ht
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some] at h
  exact Option.some.inj h

private theorem sc3f_regs_wend {p : Params} {L : Launch} {g : Nat} {v : V} {l : Bool}
    {t : TState} (h7258 : t.regs 7258 = some (w32 v.ppar))
    (h5864 : t.regs 5864 = some (sbSi L g 192)) :
    SiteRegs p L g (D.mk' (.wend l) v) t := by
  simp only [SiteRegs, rS4c_eq, rS5_eq]
  exact ⟨h7258, h5864⟩

private def sc3f_r55 (x k h : BitVec 64) : BitVec 64 :=
  min32 (sel (scmp .gt .s (shrs (shl x 8) 3) k) (sel (scmp .gt .s (shrs (shl x 8) 4) k)
    (sel (scmp .gt .s (shrs (shl x 8) 5) k) (sel (scmp .gt .s (shrs (shl x 8) 6) k)
      (i32 1) (i32 2)) (i32 4)) (i32 8)) (i32 16)) h

private theorem sc3f_minmax : (IntOp.min false == IntOp.max false) = false := rfl

private theorem sc3f_n2 {p : Params} {L : Launch} {g : Nat} {c : ScanD} :
    (coords p L g c).n2 = sub32 (coords p L g c).n1
      (mul32 (fdiv (coords p L g c).n1 (coords p L g c).d1) (coords p L g c).d1) := rfl

private theorem sc3f_d2 {p : Params} {L : Launch} {g : Nat} {c : ScanD} :
    (coords p L g c).d2 =
      sel (scmp .gt .s (add32 (mul32 (fdiv (coords p L g c).n1 (coords p L g c).d1)
          (sc3f_r55 c.nt (paramW 800) (headsW p))) (sc3f_r55 c.nt (paramW 800) (headsW p)))
          (headsW p))
        (sub32 (headsW p) (mul32 (fdiv (coords p L g c).n1 (coords p L g c).d1)
          (sc3f_r55 c.nt (paramW 800) (headsW p))))
        (sc3f_r55 c.nt (paramW 800) (headsW p)) := by
  simp only [coords, sc3f_r55]

private theorem sc3f_row {p : Params} {L : Launch} {g : Nat} {c : ScanD} :
    rowOff p L g c = add32 (sub32 c.nt (sdiv (coords p L g c).n2 (coords p L g c).d2))
      (sel (scmp .eq .b (coords p L g c).n2
          (mul32 (coords p L g c).d2 (sdiv (coords p L g c).n2 (coords p L g c).d2)) ||
        scmpi .gt .s (xor32 (coords p L g c).d2 (coords p L g c).n2) (-1))
        (i32 (-1)) (i32 0)) := rfl

/-- Normalize a register value read off a run overlay against its abbreviation form. -/
local macro "sc3f_val" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [PTX.V5.Tactics.reduceToRegsOver, toRegsOver_nil, w32, min32, sel,
    scmp, scmpi, shl, shrs, shru, r32, i32, PTX.compare, sc3f_trunc32_idem, sc3f_trunc32_ite,
    paramW, headsW, gt_iff_lt, ge_iff_le, sc3f_minmax, Bool.false_eq_true, ↓reduceIte, add32,
    sub32, mul32, xor32, andi, addi, or32, fdiv, $ts,*]; try rfl))

private def sc3f_k1 : List Nat := kStart ++ [1215, 441, 7140, 7247, 7150, 2730]

private theorem sc3f_seg1 {p : Params} {L : Launch} {g : Nat} {t : TState} {c : ScanD}
    (hpc : t.pc = 3232) (hf : t.fault = none) (hs : t.sub = 0) (ha : t.acc = [])
    (h2730 : t.regs 2730 = some (w32 c.nt))
    (h1221 : t.regs 1221 = some (w32 (sub32 c.cur (mul32 c.tot (headsW p)))))
    (h7245 : t.regs 7245 = some (w32 c.pv)) (h1072 : t.regs 1072 = some (w32 (ctaW L g)))
    (h7157 : t.regs 7157 = some (w32 (paramW 800)))
    (h7140 : t.regs 7140 = some (w32 (headsW p))) :
    ∃ t1, execPath Assumptions.all L g (Paths4.path_entry_706.take 17) t = some t1 ∧
      t1.pc = 3249 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      t1.regs 2732 = some (w32 (coords p L g c).n1) ∧
      t1.regs 2742 = some (w32 (sc3f_r55 c.nt (paramW 800) (headsW p))) ∧
      t1.regs 2743 = some (w32 (coords p L g c).d1) ∧
      ∀ r ∈ sc3f_k1, t1.regs r = t.regs r := by
  apply Exists.intro; constructor
  · sc3f_pcc [Paths4.path_entry_706, hpc, hf, hs, ha, h2730, h1221, h7245, h1072, h7157, h7140,
      w32]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, fun r hr => toRegsOver_of_fresh
      (List.all_eq_true.mp (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)⟩
    · sc3f_val [coords]
    · sc3f_val [sc3f_r55]
    · sc3f_val [coords, sc3f_r55]

private theorem sc3f_seg2 {p : Params} {L : Launch} {g : Nat} {t : TState} {c : ScanD}
    {q : Int} (hpc : t.pc = 3249) (hf : t.fault = none) (hs : t.sub = 0) (ha : t.acc = [])
    (h2732 : t.regs 2732 = some (w32 (coords p L g c).n1))
    (h2742 : t.regs 2742 = some (w32 (sc3f_r55 c.nt (paramW 800) (headsW p))))
    (h2743 : t.regs 2743 = some (w32 (coords p L g c).d1))
    (h7140 : t.regs 7140 = some (w32 (headsW p)))
    (hq : intDiv .s 32 (r32 (coords p L g c).n1) (r32 (coords p L g c).d1) = .ok q)
    (hqb : intBits 32 q = sdiv (coords p L g c).n1 (coords p L g c).d1) :
    ∃ t1, execPath Assumptions.all L g ((Paths4.path_entry_706.drop 17).take 15) t = some t1 ∧
      t1.pc = 3264 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      t1.regs 2750 = some (w32 (coords p L g c).n2) ∧
      t1.regs 2754 = some (w32 (coords p L g c).d2) ∧
      ∀ r ∈ sc3f_k1, t1.regs r = t.regs r := by
  apply Exists.intro; constructor
  · sc3f_pcc [Paths4.path_entry_706, hpc, hf, hs, ha, h2732, h2742, h2743, h7140, hq, hqb, w32]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, fun r hr => toRegsOver_of_fresh
      (List.all_eq_true.mp (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)⟩
    · rw [sc3f_n2]; sc3f_val []
    · rw [sc3f_d2]; sc3f_val []

private theorem sc3f_seg3 {p : Params} {L : Launch} {g : Nat} {t : TState} {c : ScanD}
    {q : Int} (hpc : t.pc = 3264) (hf : t.fault = none) (hs : t.sub = 0) (ha : t.acc = [])
    (h2730 : t.regs 2730 = some (w32 c.nt))
    (h2750 : t.regs 2750 = some (w32 (coords p L g c).n2))
    (h2754 : t.regs 2754 = some (w32 (coords p L g c).d2))
    (h7247 : t.regs 7247 = some (w32 (chosen c)))
    (h7150 : t.regs 7150 = some (w32 (paramW p.batch)))
    (hq : intDiv .s 32 (r32 (coords p L g c).n2) (r32 (coords p L g c).d2) = .ok q)
    (hqb : intBits 32 q = sdiv (coords p L g c).n2 (coords p L g c).d2) :
    ∃ t1, execPath Assumptions.all L g (Paths4.path_entry_706.drop 32) t = some t1 ∧
      t1.pc = 3274 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      t1.regs 7246 = some (w32 (rowOff p L g c)) ∧
      t1.regs 783 = some (.pred (scmp .lt .s (chosen c) (paramW p.batch))) ∧
      ∀ r ∈ sc3f_k1, t1.regs r = t.regs r := by
  apply Exists.intro; constructor
  · sc3f_pcc [Paths4.path_entry_706, hpc, hf, hs, ha, h2730, h2750, h2754, h7247, h7150, hq,
      hqb, w32]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, fun r hr => toRegsOver_of_fresh
      (List.all_eq_true.mp (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)⟩
    · rw [sc3f_row]; sc3f_val []
    · sc3f_val []

private theorem sc3f_seg4 {L : Launch} {g : Nat} {t : TState} (b : Bool)
    (hpc : t.pc = 3274) (hf : t.fault = none) (hs : t.sub = 0) (ha : t.acc = [])
    (h1062 : t.regs 1062 = some (b32 (g % L.block / 32)))
    (h783 : t.regs 783 = some (.pred b)) :
    ∃ t1, execPath Assumptions.all L g Paths4.path_entry_707 t = some t1 ∧
      t1.pc = (if b then 3286 else 7733) ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      t1.regs 5127 = some (w32 (nbW L g)) ∧ t1.regs 7258 = some (w32 (i32 1)) ∧
      ∀ r ∈ sc3f_k1 ++ [7246], t1.regs r = t.regs r := by
  cases b
  · apply Exists.intro; constructor
    · sc3f_pcc [Paths4.path_entry_707, hpc, hf, hs, ha, h1062, h783, b32]
    · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, fun r hr => toRegsOver_of_fresh
        (List.all_eq_true.mp (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)⟩
      · sc3f_val [nbW, warpW, stg, b32]
      · sc3f_val []
  · apply Exists.intro; constructor
    · sc3f_pcc [Paths4.path_entry_707, hpc, hf, hs, ha, h1062, h783, b32]
    · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, fun r hr => toRegsOver_of_fresh
        (List.all_eq_true.mp (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)⟩
      · sc3f_val [nbW, warpW, stg, b32]
      · sc3f_val []

private theorem sc3f_seg5F {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 7733) (hf : t.fault = none) (hs : t.sub = 0) (ha : t.acc = [])
    (h1062 : t.regs 1062 = some (b32 (g % L.block / 32)))
    (h2535 : t.regs 2535 = some (b32 L.sharedBase)) :
    ∃ t1, execPath Assumptions.all L g Paths5.path_entry_849 t = some t1 ∧
      t1.pc = 7738 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      t1.regs 5864 = some (sbSi L g 192) ∧
      ∀ r ∈ sc3f_k1 ++ [5127, 7258], t1.regs r = t.regs r := by
  apply Exists.intro; constructor
  · sc3f_pcc [Paths5.path_entry_849, hpc, hf, hs, ha, h1062, h2535, b32]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, fun r hr => toRegsOver_of_fresh
      (List.all_eq_true.mp (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)⟩
    simp only [PTX.V5.Tactics.reduceToRegsOver, sbSi, sbS, addi, add32, sel16,
      stg, scmpi, PTX.compare, warpW, sbW, r32, i32, sc3f_u_beq_s, sc3f_tr16_8,
      sc3f_trunc32_idem, gt_iff_lt, Bool.false_eq_true, ↓reduceIte]

private def sc3f_k5 : List Nat := kStart ++ [1215, 441, 7246, 5127, 7258, 7247]

private def sc3f_kA : List Nat := [481, 2772, 2774, 2769, 2771, 2784, 2788, 2789]

private def sc3f_kB : List Nat := [2794, 2798, 2802, 2806, 2810, 2814, 2818]

private theorem sc3f_seg5a {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 3286) (hf : t.fault = none) (hs : t.sub = 0) (ha : t.acc = [])
    (h1062 : t.regs 1062 = some (b32 (g % L.block / 32)))
    (h2535 : t.regs 2535 = some (b32 L.sharedBase)) :
    ∃ t1, execPath Assumptions.all L g (Paths4.path_entry_708.take 22) t = some t1 ∧
      t1.pc = 3308 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      t1.regs 481 = some (.pred (stg L g)) ∧
      t1.regs 2772 = some (w32 (sel (stg L g) (i32 1) (i32 0))) ∧
      t1.regs 2774 = some (w32 (sbS L g)) ∧
      t1.regs 2769 = some (sbSi L g 80) ∧
      t1.regs 2771 = some (sbSi L g 320) ∧
      t1.regs 2784 = some (w32 (bAddr0 L g)) ∧
      t1.regs 2788 = some (w32 (tmS L g)) ∧
      t1.regs 2789 = some (w32 (ori (tmS L g) 64)) ∧
      t1.regs 2775 = some (w32 (tidW L g)) ∧
      t1.regs 2778 = some (w32 (rowSb L g)) ∧
      t1.regs 2783 = some (w32 (bOff L g)) ∧
      ∀ r ∈ sc3f_k5, t1.regs r = t.regs r := by
  apply Exists.intro; constructor
  · sc3f_pcc [Paths4.path_entry_708, hpc, hf, hs, ha, h1062, h2535, b32]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun r hr => toRegsOver_of_fresh
      (List.all_eq_true.mp (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)⟩
    · sc3f_val [stg, warpW, b32]
    · sc3f_val [stg, warpW, b32]
    · sc3f_val [sbS, sel16, stg, warpW, sbW, b32, sc3f_u_beq_s, sc3f_tr16_8]
    · sc3f_val [sbSi, sbS, sel16, stg, warpW, sbW, b32, sc3f_u_beq_s, sc3f_tr16_8]
    · sc3f_val [sbSi, sbS, sel16, stg, warpW, sbW, b32, sc3f_u_beq_s, sc3f_tr16_8]
    · sc3f_val [bAddr0, swz, rowSb, bOff, tidW, stg, warpW, sbW, b32]
    · sc3f_val [tmS, tidW, stg, warpW, b32]
    · sc3f_val [ori, tmS, tidW, stg, warpW, b32]
    · sc3f_val [tidW]
    · sc3f_val [rowSb, tidW, sbW, b32]
    · sc3f_val [bOff, stg, warpW, b32]

private theorem sc3f_seg5b {L : Launch} {g : Nat} {t : TState} {rs bo : BitVec 64}
    (hpc : t.pc = 3308) (hf : t.fault = none) (hs : t.sub = 0) (ha : t.acc = [])
    (h2778 : t.regs 2778 = some (w32 rs)) (h2783 : t.regs 2783 = some (w32 bo)) :
    ∃ t1, execPath Assumptions.all L g ((Paths4.path_entry_708.drop 22).take 29) t = some t1 ∧
      t1.pc = 3337 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      t1.regs 2790 = some (w32 (add32 rs bo)) ∧
      (∀ i : Fin 7, t1.regs (2794 + 4 * i.val) =
        some (w32 (swz (addi (add32 rs bo) (bOffs.getD i.val 0))))) ∧
      ∀ r ∈ sc3f_k5 ++ sc3f_kA ++ [2775], t1.regs r = t.regs r := by
  apply Exists.intro; constructor
  · sc3f_pcc [Paths4.path_entry_708, hpc, hf, hs, ha, h2778, h2783]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, fun r hr => toRegsOver_of_fresh
      (List.all_eq_true.mp (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)⟩
    · sc3f_val []
    · intro i; fin_cases i <;> sc3f_val [swz, bOffs, shru]

private theorem sc3f_seg5c {p : Params} {L : Launch} {g : Nat} {t : TState} {c : ScanD}
    {base : BitVec 64}
    (hpc : t.pc = 3337) (hf : t.fault = none) (hs : t.sub = 0) (ha : t.acc = [])
    (h2790 : t.regs 2790 = some (w32 base)) (h2775 : t.regs 2775 = some (w32 (tidW L g)))
    (h7247 : t.regs 7247 = some (w32 (chosen c)))
    (h7502 : t.regs 7502 = some (b64 p.cuQBase)) :
    ∃ t1, execPath Assumptions.all L g (Paths4.path_entry_708.drop 51) t = some t1 ∧
      t1.pc = 3369 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ i : Fin 7, t1.regs (2822 + 4 * i.val) =
        some (w32 (swz (addi base (bOffs.getD (i.val + 7) 0))))) ∧
      t1.regs 482 = some (.pred (scmpi .ne .b (andi (tidW L g) 31) 0)) ∧
      t1.regs 7891 = some (wideS (chosen c)) ∧
      t1.regs 7892 = some (addrS p.cuQBase (chosen c)) ∧
      ∀ r ∈ sc3f_k5 ++ sc3f_kA ++ sc3f_kB, t1.regs r = t.regs r := by
  apply Exists.intro; constructor
  · sc3f_pcc [Paths4.path_entry_708, hpc, hf, hs, ha, h2790, h2775, h7247, h7502, b64]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, fun r hr => toRegsOver_of_fresh
      (List.all_eq_true.mp (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)⟩
    · intro i; fin_cases i <;> sc3f_val [swz, bOffs, shru]
    · sc3f_val [tidW]
    · sc3f_val [wideS]
    · sc3f_val [addrS, wideS, b64, Nat.reduceMul, sc3f_trunc64]

private theorem sc3f_app {L : Launch} {g : Nat} {p1 p2 : List (Nat × Instr)} {t t1 t2 : TState}
    (h1 : execPath Assumptions.all L g p1 t = some t1)
    (h2 : execPath Assumptions.all L g p2 t1 = some t2) :
    execPath Assumptions.all L g (p1 ++ p2) t = some t2 := by
  rw [PTX.V5.Cert.execPath_append, h1]; exact h2

private theorem sc3f_split3 (l : List (Nat × Instr)) (a b : Nat) :
    l = l.take a ++ ((l.drop a).take b ++ l.drop (a + b)) := by
  rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]

private theorem sc3f_stage {L : Launch} {g : Nat} {t : TState}
    (h481 : t.regs 481 = some (.pred (stg L g)))
    (h482 : t.regs 482 = some (.pred (scmpi .ne .b (andi (tidW L g) 31) 0)))
    (h2772 : t.regs 2772 = some (w32 (sel (stg L g) (i32 1) (i32 0))))
    (h2774 : t.regs 2774 = some (w32 (sbS L g))) (h2769 : t.regs 2769 = some (sbSi L g 80))
    (h2771 : t.regs 2771 = some (sbSi L g 320)) (h2784 : t.regs 2784 = some (w32 (bAddr0 L g)))
    (h2788 : t.regs 2788 = some (w32 (tmS L g)))
    (h2789 : t.regs 2789 = some (w32 (ori (tmS L g) 64)))
    (h5127 : t.regs 5127 = some (w32 (nbW L g)))
    (hb : ∀ i : Fin 14, t.regs (2794 + 4 * i.val) = some (w32 (bAddr L g (bOffs.getD i.val 0)))) :
    StageRegs L g t := by
  simp only [StageRegs, rS4_eq]
  exact ⟨h481, h482, h2772, h2774, h2769, h2771, h2784, h2788, h2789, h5127,
    fun i => by rw [rBiasAddr1_eq]; exact hb i⟩

/-- The tail from `3274` to `q0` (the chosen request is in the batch). -/
private theorem sc3f_tail_q0 {p : Params} {L : Launch} {g : Nat} {t3 : TState} {v : V}
    (hpc3 : t3.pc = 3274) (hf3 : t3.fault = none) (hs3 : t3.sub = 0) (ha3 : t3.acc = [])
    (hst : StartRegs p L g t3) (h1215 : t3.regs 1215 = some (w32 (laneW L g)))
    (h441 : t3.regs 441 = some (.pred (skipFirst p L g)))
    (h7247 : t3.regs 7247 = some (w32 (chosen v.sc)))
    (h7246 : t3.regs 7246 = some (w32 (rowOff p L g v.sc)))
    (h783 : t3.regs 783 = some (.pred true)) :
    Step.Lands (code p L g) (Paths4.path_entry_707 ++ Paths4.path_entry_708) (D.mk' .q0 v) t3 := by
  have h1062 : t3.regs 1062 = some (b32 (g % L.block / 32)) := by
    simpa only [rStart_eq] using hst.1
  have h2535 : t3.regs 2535 = some (b32 L.sharedBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.1
  have h7502 : t3.regs 7502 = some (b64 p.cuQBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.2.2.2.2.2.1
  obtain ⟨t4, hx4, hpc4, hf4, hs4, ha4, h5127, -, hfr4⟩ :=
    sc3f_seg4 true hpc3 hf3 hs3 ha3 h1062 h783
  simp only [↓reduceIte] at hpc4
  have k4 : ∀ r ∈ kStart ++ [1215, 441, 7247, 7246, 7502], t4.regs r = t3.regs r :=
    fun r hr => hfr4 r (sc3f_sub (by decide +kernel) r hr)
  obtain ⟨ta, hxa, hpca, hfa, hsa, haa, h481, h2772, h2774, h2769, h2771, h2784, h2788, h2789,
    h2775, h2778, h2783, hfra⟩ := sc3f_seg5a hpc4 hf4 hs4 ha4
      ((k4 1062 (by decide)).trans h1062) ((k4 2535 (by decide)).trans h2535)
  obtain ⟨tb, hxb, hpcb, hfb, hsb, hab, h2790, hb1, hfrb⟩ :=
    sc3f_seg5b hpca hfa hsa haa h2778 h2783
  obtain ⟨tc, hxc, hpcc, hfc, hsc, hac, hb2, h482, h7891, h7892, hfrc⟩ :=
    sc3f_seg5c (c := v.sc) (p := p) hpcb hfb hsb hab h2790 ((hfrb 2775 (by decide)).trans h2775)
      ((hfrb 7247 (by decide)).trans ((hfra 7247 (by decide)).trans
        ((k4 7247 (by decide)).trans h7247)))
      ((hfrb 7502 (by decide)).trans ((hfra 7502 (by decide)).trans
        ((k4 7502 (by decide)).trans h7502)))
  have kc : ∀ r ∈ kStart ++ [1215, 441, 7246], tc.regs r = t3.regs r := fun r hr =>
    (hfrc r (sc3f_sub (by decide +kernel) r hr)).trans
      ((hfrb r (sc3f_sub (by decide +kernel) r hr)).trans
      ((hfra r (sc3f_sub (by decide +kernel) r hr)).trans
        (k4 r (sc3f_sub (by decide +kernel) r hr))))
  have hx : execPath Assumptions.all L g (Paths4.path_entry_707 ++ Paths4.path_entry_708) t3 =
      some tc := by
    refine sc3f_app hx4 ?_
    rw [sc3f_split3 Paths4.path_entry_708 22 29]
    exact sc3f_app hxa (sc3f_app hxb hxc)
  refine ⟨tc, hx, ⟨hpcc, hfc, hsc, hac, startRegs_frame hst fun r hr => kc r
    (by simp [hr]), ?_⟩, inv_mk (s := .q0) _ rfl⟩
  have hA : ∀ r ∈ sc3f_kA, tc.regs r = ta.regs r := fun r hr =>
    (hfrc r (sc3f_sub (by decide +kernel) r hr)).trans (hfrb r (sc3f_sub (by decide +kernel) r hr))
  simp only [SiteRegs, rS4_eq, rS4b_eq]
  refine ⟨(kc 1215 (by decide)).trans h1215, (kc 441 (by decide)).trans h441, ?_,
    (kc 7246 (by decide)).trans h7246, h7891, h7892, fun h => absurd rfl h, fun h => by cases h⟩
  refine sc3f_stage ((hA 481 (by decide)).trans h481) h482 ((hA 2772 (by decide)).trans h2772)
    ((hA 2774 (by decide)).trans h2774) ((hA 2769 (by decide)).trans h2769)
    ((hA 2771 (by decide)).trans h2771) ((hA 2784 (by decide)).trans h2784)
    ((hA 2788 (by decide)).trans h2788) ((hA 2789 (by decide)).trans h2789)
    ((hfrc 5127 (by decide)).trans ((hfrb 5127 (by decide)).trans
      ((hfra 5127 (by decide)).trans h5127))) ?_
  intro i
  fin_cases i
  · exact (hfrc 2794 (by decide)).trans (hb1 0)
  · exact (hfrc 2798 (by decide)).trans (hb1 1)
  · exact (hfrc 2802 (by decide)).trans (hb1 2)
  · exact (hfrc 2806 (by decide)).trans (hb1 3)
  · exact (hfrc 2810 (by decide)).trans (hb1 4)
  · exact (hfrc 2814 (by decide)).trans (hb1 5)
  · exact (hfrc 2818 (by decide)).trans (hb1 6)
  · exact hb2 0
  · exact hb2 1
  · exact hb2 2
  · exact hb2 3
  · exact hb2 4
  · exact hb2 5
  · exact hb2 6

/-- The tail from `3274` to `wend false` (the chosen request is past the batch). -/
private theorem sc3f_tail_wend {p : Params} {L : Launch} {g : Nat} {t3 : TState} {v : V}
    (hpc3 : t3.pc = 3274) (hf3 : t3.fault = none) (hs3 : t3.sub = 0) (ha3 : t3.acc = [])
    (hst : StartRegs p L g t3) (h783 : t3.regs 783 = some (.pred false)) :
    Step.Lands (code p L g) (Paths4.path_entry_707 ++ Paths5.path_entry_849)
      (D.mk' (.wend false) { v with ppar := i32 1 }) t3 := by
  have h1062 : t3.regs 1062 = some (b32 (g % L.block / 32)) := by
    simpa only [rStart_eq] using hst.1
  have h2535 : t3.regs 2535 = some (b32 L.sharedBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.1
  obtain ⟨t4, hx4, hpc4, hf4, hs4, ha4, -, h7258, hfr4⟩ :=
    sc3f_seg4 false hpc3 hf3 hs3 ha3 h1062 h783
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc4
  obtain ⟨t5, hx5, hpc5, hf5, hs5, ha5, h5864, hfr5⟩ := sc3f_seg5F hpc4 hf4 hs4 ha4
    ((hfr4 1062 (by decide)).trans h1062) ((hfr4 2535 (by decide)).trans h2535)
  refine ⟨t5, sc3f_app hx4 hx5, ⟨hpc5, hf5, hs5, ha5, startRegs_frame hst fun r hr =>
    (hfr5 r (sc3f_sub (by decide +kernel) r hr)).trans
      (hfr4 r (sc3f_sub (by decide +kernel) r hr)), ?_⟩,
    inv_mk (s := .wend false) _ rfl⟩
  exact sc3f_regs_wend ((hfr5 7258 (by decide)).trans h7258) h5864

private theorem sc3f_dead_div {p : Params} {L : Launch} {g pc dd ra rb : Nat} {d0 : D}
    {e : Event} {u t1 : TState} {path : List (Nat × Instr)} {va vb : BitVec 64} {f : Fault}
    (hn : (code p L g).next d0 e = none) (ht : checkCodeTable kernel path)
    (hx : execPath Assumptions.all L g path u = some t1)
    (hcode : kernel.code[pc]? =
      some ⟨none, .int ⟨.div, .int .s 32, false, [some dd], [.reg ra, .reg rb]⟩⟩)
    (hpc : t1.pc = pc) (hflt : t1.fault = none) (hns : pc ∉ Assumptions.swExp2Sites)
    (ha : readBits L g t1 32 (.reg ra) = .ok va) (hb : readBits L g t1 32 (.reg rb) = .ok vb)
    (hd : intDiv .s 32 va vb = .error f) : PostL (code p L g) d0 e u := by
  refine PostL.dead hn ⟨t1, f, run_rtg (runPath_generic ht hx), ?_⟩
  apply out_of_execInstrOutcome_ub hcode hpc
  simp only [execInstrOutcome, hflt, guardHolds, pure, Except.pure]
  have hloc :
      (Op.int ⟨.div, .int .s 32, false, [some dd], [.reg ra, .reg rb]⟩).isLocal = true := rfl
  simp only [hloc, ↓reduceIte]
  rw [execLocalA_core (by rw [hpc]; exact hns) rfl]
  simp [execLocal, Op.rule, IntInstr.rule, execInt, intResult, DType.intLanes?, DType.width,
    ha, hb, hd, bind, Except.bind]

private theorem stepAt_tiles_false {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.tiles false) v) := by
  refine stepAtL_of_post Shard4.code_shfl_321 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain ⟨h1215, h441, h7140, -, -, -, h1221, -, h7247, h7245, h7150, h7157⟩ := hsr
  simp only [rS4_eq, rBatch0_eq] at h1215 h441 h7140 h1221 h7247 h7245 h7150 h7157
  have h1072 : t.regs 1072 = some (w32 (ctaW L g)) := by
    simpa only [rStart_eq] using hst.2.2.1
  obtain ⟨_, _, _, _, rv, _, rfl, rfl⟩ := fires_shfl_cont hf
  cases rv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hpc0 : (PTX.next (setReg t 2730 (.bits 32 x))).pc = 3232 := by
        simp [PTX.next, setReg, hpc, Site.pc]
      have hf0 : (PTX.next (setReg t 2730 (.bits 32 x))).fault = none := hflt
      have hs0 : (PTX.next (setReg t 2730 (.bits 32 x))).sub = 0 := hsub
      have ha0 : (PTX.next (setReg t 2730 (.bits 32 x))).acc = [] := hacc
      have h2730 : (PTX.next (setReg t 2730 (.bits 32 x))).regs 2730 = some (w32 x) := by
        simp [PTX.next, setReg]
      have hfr0 : ∀ r ∈ kStart ++ [1215, 441, 7140, 7247, 7150, 1221, 7245, 7157],
          (PTX.next (setReg t 2730 (.bits 32 x))).regs r = t.regs r :=
        fun r hr => sc3f_setReg_ne (by rintro rfl; exact absurd hr (by decide))
      have hst0 := startRegs_frame hst fun r hr => hfr0 r (by simp [hr])
      generalize PTX.next (setReg t 2730 (.bits 32 x)) = t0 at *
      obtain ⟨t1, hx1, hpc1, hf1, hs1, ha1, hn1, h55, hd1r, hfr1⟩ :=
        sc3f_seg1 (c := { v.sc with nt := x }) (p := p) hpc0 hf0 hs0 ha0 h2730
          ((hfr0 1221 (by decide)).trans h1221) ((hfr0 7245 (by decide)).trans h7245)
          ((hfr0 1072 (by decide)).trans h1072) ((hfr0 7157 (by decide)).trans h7157)
          ((hfr0 7140 (by decide)).trans h7140)
      by_cases hd1 : divOk (coords p L g { v.sc with nt := x }).n1
          (coords p L g { v.sc with nt := x }).d1 = true
      · obtain ⟨q1, hq1, hqb1⟩ := sc3f_divOk_true hd1
        obtain ⟨t2, hx2, hpc2, hf2, hs2, ha2, hn2, hd2r, hfr2⟩ :=
          sc3f_seg2 hpc1 hf1 hs1 ha1 hn1 h55 hd1r
            ((hfr1 7140 (by decide)).trans ((hfr0 7140 (by decide)).trans h7140)) hq1 hqb1
        by_cases hd2 : divOk (coords p L g { v.sc with nt := x }).n2
            (coords p L g { v.sc with nt := x }).d2 = true
        · obtain ⟨q2, hq2, hqb2⟩ := sc3f_divOk_true hd2
          obtain ⟨t3, hx3, hpc3, hf3, hs3, ha3, h7246, h783, hfr3⟩ :=
            sc3f_seg3 (c := { v.sc with nt := x }) hpc2 hf2 hs2 ha2
              ((hfr2 2730 (by decide)).trans ((hfr1 2730 (by decide)).trans h2730)) hn2 hd2r
              ((hfr2 7247 (by decide)).trans ((hfr1 7247 (by decide)).trans
                ((hfr0 7247 (by decide)).trans h7247)))
              ((hfr2 7150 (by decide)).trans ((hfr1 7150 (by decide)).trans
                ((hfr0 7150 (by decide)).trans h7150))) hq2 hqb2
          have k3 : ∀ r ∈ sc3f_k1, t3.regs r = t0.regs r := fun r hr =>
            (hfr3 r hr).trans ((hfr2 r hr).trans (hfr1 r hr))
          have hx706 : execPath Assumptions.all L g Paths4.path_entry_706 t0 = some t3 := by
            rw [sc3f_split3 Paths4.path_entry_706 17 15]
            exact sc3f_app hx1 (sc3f_app hx2 hx3)
          have hst3 := startRegs_frame hst0 fun r hr => k3 r (by simp [sc3f_k1, hr])
          by_cases hlt : scmp .lt .s (chosen v.sc) (paramW p.batch) = true
          · refine PostL.lands (d' := D.mk' .q0 { v with sc := { v.sc with nt := x } })
              (path := Paths4.path_entry_706 ++ (Paths4.path_entry_707 ++ Paths4.path_entry_708))
              (by simp [code, succ, afterTiles, hd1, hd2, hlt, D.ite])
              (Step.checkCodeTable_append Paths4.path_entry_706_ok
                (Step.checkCodeTable_append Paths4.path_entry_707_ok Paths4.path_entry_708_ok)) ?_
            obtain ⟨t', hx', hat', hi'⟩ :=
              sc3f_tail_q0 (v := { v with sc := { v.sc with nt := x } })
              hpc3 hf3 hs3 ha3 hst3
              ((k3 1215 (by decide)).trans ((hfr0 1215 (by decide)).trans h1215))
              ((k3 441 (by decide)).trans ((hfr0 441 (by decide)).trans h441))
              ((k3 7247 (by decide)).trans ((hfr0 7247 (by decide)).trans h7247)) h7246
              (by rw [h783, hlt])
            exact ⟨t', sc3f_app hx706 hx', hat', hi'⟩
          · have hlt' : scmp .lt .s (chosen v.sc) (paramW p.batch) = false := by
              simpa using hlt
            refine PostL.lands
              (d' := D.mk' (.wend false) { v with sc := { v.sc with nt := x }, ppar := i32 1 })
              (path := Paths4.path_entry_706 ++ (Paths4.path_entry_707 ++ Paths5.path_entry_849))
              (by simp [code, succ, afterTiles, hd1, hd2, hlt', D.ite])
              (Step.checkCodeTable_append Paths4.path_entry_706_ok
                (Step.checkCodeTable_append Paths4.path_entry_707_ok Paths5.path_entry_849_ok)) ?_
            obtain ⟨t', hx', hat', hi'⟩ :=
              sc3f_tail_wend (v := { v with sc := { v.sc with nt := x } })
                hpc3 hf3 hs3 ha3 hst3 (by rw [h783, hlt'])
            exact ⟨t', sc3f_app hx706 hx', hat', hi'⟩
        · have hd2' : divOk (coords p L g { v.sc with nt := x }).n2
              (coords p L g { v.sc with nt := x }).d2 = false := by simpa using hd2
          obtain ⟨f, hdivErr⟩ := sc3f_divOk_false hd2'
          have hx12 :
              execPath Assumptions.all L g (Paths4.path_entry_706.take 32) t0 = some t2 := by
            rw [show Paths4.path_entry_706.take 32 =
                Paths4.path_entry_706.take 17 ++ (Paths4.path_entry_706.drop 17).take 15 by
              rw [show (32 : Nat) = 17 + 15 from rfl, List.take_add]]
            exact sc3f_app hx1 hx2
          exact sc3f_dead_div (by simp [code, succ, afterTiles, hd1, hd2'])
            (sc3f_take_ok Paths4.path_entry_706_ok) hx12
            (sc3f_code_get Paths4.path_entry_706_ok (i := 32) (by decide)) hpc2 hf2 (by decide)
            (by simp [readBits, readReg, hn2, w32, r32, bind, Except.bind, pure, Except.pure])
            (by simp [readBits, readReg, hd2r, w32, r32, bind, Except.bind, pure, Except.pure])
            hdivErr
      · have hd1' : divOk (coords p L g { v.sc with nt := x }).n1
            (coords p L g { v.sc with nt := x }).d1 = false := by simpa using hd1
        obtain ⟨f, hdivErr⟩ := sc3f_divOk_false hd1'
        exact sc3f_dead_div (by simp [code, succ, afterTiles, hd1'])
          (sc3f_take_ok Paths4.path_entry_706_ok) hx1
          (sc3f_code_get Paths4.path_entry_706_ok (i := 17) (by decide)) hpc1 hf1 (by decide)
          (by simp [readBits, readReg, hn1, w32, r32, bind, Except.bind, pure, Except.pure])
          (by simp [readBits, readReg, hd1r, w32, r32, bind, Except.bind, pure, Except.pure])
          hdivErr
    · exact PostL.stop (by simp [code, succ, hbw])
  | _ => exact PostL.stop (by simp [code, succ])


/-! ## 7. Top-level `Control.stepAt` and `Control.warpCode_stepAt` -/

private theorem stepAt_gen {p : Params} {L : Launch} {g : Nat} {s : Site} {v : V} {k : Fin 4}
    {acc : List Value} (hf : s.first = true) (hb : ∀ b c, s ≠ .bld b c)
    (hm : ∀ k acc, ¬ midOk s k acc) (h : StepAtL (code p L g) (D.mk' s v)) :
    StepAtL (code p L g) ⟨s, v, k, acc⟩ :=
  stepAt_canon (d := ⟨s, v, k, acc⟩) (canon_of_first hf hb hm) h

private theorem stepAt_sldw_gen {p : Params} {L : Launch} {g : Nat} (c : Fin 4) (v : V)
    (k : Fin 4) (acc : List Value) : StepAtL (code p L g) ⟨.sldw c, v, k, acc⟩ := by
  by_cases hi : Inv (⟨.sldw c, v, k, acc⟩ : D)
  · have h : k = 1 ∧ acc = [] := by
      simp only [Inv, Site.first, midOk] at hi
      rcases hi with ⟨-, -, h⟩ | h
      · exact absurd h (by decide)
      · exact h
    obtain ⟨rfl, rfl⟩ := h
    exact stepAt_sldw c v
  · exact ⟨fun h' => absurd h' hi, fun _ _ h' => absurd h' hi⟩

local macro "sm_gen" : tactic =>
  `(tactic| refine stepAt_gen rfl (fun _ _ h => by cases h) (fun _ _ h => by
    simp only [midOk] at h) ?_)

/-- Every control site obeys its step obligation with local-fault landings (`hw`: the softmax
warp bound, needed only at the closing `barEnd`, whose code falls through to another role on warps
8 to 11). -/
theorem stepAtL {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (hw : g % L.block / 32 < 8) (d : D) : StepAtL (code p L g) d := by
  rcases d with ⟨site, v, k, acc⟩
  cases site with
  | bld b c => exact stepAt_bld b c v k acc
  | pst r q => exact stepAt_pst r q v k acc
  | sldw c => exact stepAt_sldw_gen c v k acc
  | setmax => sm_gen; exact stepAt_setmax
  | bar1 => sm_gen; exact stepAt_bar1 v
  | word sc =>
    sm_gen
    cases sc
    · exact stepAt_word_first v
    · exact stepAt_word_loop v
    · exact stepAt_word_second v
    · exact stepAt_word_loop2 v
  | down sc =>
    sm_gen
    cases sc
    · exact stepAt_down_first hp v
    · exact stepAt_down_loop v
    · exact stepAt_down_second hp v
    · exact stepAt_down_loop2 v
  | up sc j =>
    sm_gen
    cases sc
    · exact stepAt_up_first j v
    · exact stepAt_up_loop j v
    · exact stepAt_up_second j v
    · exact stepAt_up_loop2 j v
  | total sc =>
    sm_gen
    cases sc
    · exact stepAt_total_first hp hg v
    · exact stepAt_total_loop hp hg v
    · exact stepAt_total_second hp hg v
    · exact stepAt_total_loop2 hp hg v
  | vote l => sm_gen; exact stepAt_vote hp l v
  | pre l => sm_gen; exact stepAt_pre hp l v
  | tiles l =>
    sm_gen
    cases l
    · exact stepAt_tiles_false v
    · exact stepAt_tiles_true v
  | q0 => sm_gen; exact stepAt_q0 v
  | q1 => sm_gen; exact stepAt_q1 v
  | uk => sm_gen; exact stepAt_uk v
  | wq => sm_gen; exact stepAt_wq v
  | ws r => sm_gen; exact stepAt_ws r v
  | sld r c =>
    sm_gen
    cases r
    · exact stepAt_sld_first c v
    · exact stepAt_sld_bias c v
    · exact stepAt_sld_plain c v
  | wb b => sm_gen; exact stepAt_wb b v
  | fence b => sm_gen; exact stepAt_fence b v
  | bsync b => sm_gen; exact stepAt_bsync hp b v
  | barr b => sm_gen; exact stepAt_barr hp b v
  | stat pl => sm_gen; exact stepAt_stat pl v
  | narr r => sm_gen; exact stepAt_narr r v
  | pwst r j => sm_gen; exact stepAt_pwst r j v
  | parr r => sm_gen; exact stepAt_parr r v
  | pws r => sm_gen; exact stepAt_pws r v
  | pel r => sm_gen; exact stepAt_pel r v
  | parr2 r => sm_gen; exact stepAt_parr2 r v
  | pwend r => sm_gen; exact stepAt_pwend hp r v
  | fin j => sm_gen; exact stepAt_fin j v
  | finarr => sm_gen; exact stepAt_finarr v
  | wend l => sm_gen; exact stepAt_wend l v
  | barEnd l => sm_gen; exact stepAt_barEnd hw l v
  | exit l => sm_gen; exact stepAt_exit

/-- Every control site obeys its step obligation (`hw`: the softmax warp bound, needed only at
the closing `barEnd`). -/
theorem stepAt {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (hw : g % L.block / 32 < 8) (d : D) : (code p L g).StepAt d :=
  (stepAtL hp hg hw d).stepAt

/-- The warp-bounded control machine obeys every step obligation (its invariant carries `hw`). -/
theorem warpCode_stepAt {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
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
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Control

namespace PTX.V5.SiteMachine
open PTX PTX.V5.Core PTX.V5.Step

variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

/-- **A strict value step from a `StepAtL` control step**: the control machine lands on its
successor (its local-fault landings are excluded by the unfaulted run to a site, `hl`), and the
value machine's data step holds there unless the thread dies, which the site obligation at the
control landing (`hsite`: no undefined behaviour at a concrete state of the successor satisfying
`Q`) excludes. -/
theorem Over.stepForQ_of_ctlL {C' C : SiteMachine .deferred K A L g} {er : C'.D → C.D}
    {DataAt : C'.D → TState → Prop} (hO : Over C' C er DataAt) (hS : ∀ c, C.StepAt c)
    {d : C'.D} (hL : StepAtL C (er d)) (hD : Over.DataStepC C' C er DataAt d) {e : Event}
    {d0 : C'.D} (hn : C'.next d e = some (some d0)) {Q : TState → Prop}
    (hl : ∀ {t u : TState} (ins : Instr), C'.AtD d t → C'.inv d → K.code[C'.pc d]? = some ins →
      Q t → Fires (C'.pc d) (eventTmpl A L g t ins.op) e (some u) →
      ∃ t' ins', Relation.ReflTransGen (Tau K A L g) u t' ∧ t'.fault = none ∧
        K.code[t'.pc]? = some ins' ∧ ins'.op.isLocal = false ∧
        guardHolds t' ins'.guard = .ok true ∧ Q t')
    (hsite : ∀ t', C.AtD (er d0) t' → C.inv (er d0) → Q t' → ∀ f,
      out K A L g t' ≠ .ev (.ub f)) :
    C'.StepForQ Q (fun _ => True) d e := by
  intro t u ins ha hi hc hq _ hf
  obtain ⟨t2, ins', hr2, hf2, hc2, hl2, hg2, hq2⟩ := hl ins ha hi hc hq hf
  have htc : C.AtD (er d) t := ((hO.atD d t).mp ha).1
  have hic := (hO.inv d).mp hi
  have hcc : K.code[C.pc (er d)]? = some ins := by rw [← hO.pc]; exact hc
  have hfc : Fires (C.pc (er d)) (eventTmpl A L g t ins.op) e (some u) := by
    rw [← hO.pc]; exact hf
  have hs2 : Stops K A L g t2 := ⟨_, out_event hf2 hc2 hg2 hl2⟩
  have hx := hO.next hn
  rcases hL.step ins htc hic hcc hfc with (h1 | ⟨c', t', hc', hr, hg⟩) | ⟨h4, -⟩
  · rw [hx] at h1; cases h1
  · rw [hx] at hc'
    cases hc'
    rcases hg with ⟨ha', hi'⟩ | hfa
    · have hs1 := stops_of_atD hS ha' hi'
      obtain rfl := stop_unique hr hr2 hs1 hs2
      rcases hD ins ha hi hc hf hn with hF | hdead
      · exact .inl ⟨d0, t', hn, hr, (hO.atD d0 t').mpr ⟨ha', hF t' hr hs1 ha'⟩,
          (hO.inv d0).mpr hi', hq2⟩
      · obtain ⟨f, ho⟩ := hdead.all hr hs1
        exact absurd ho (hsite t' ha' hi' hq2 f)
    · exact absurd ⟨t', hr, hfa⟩ (not_faultEnd hr2 hf2 hc2 hl2 hg2)
  · rw [hx] at h4; cases h4

end PTX.V5.SiteMachine

-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Softmax.Control.Machine
import Lemmas.Flow.Havoc
import Kernels.TmlFa4Fwd.Proof.Common.LdWait
import Lemmas.Flow.LoadFrameU
import Kernels.TmlFa4Fwd.Proof.Cert.Code6
import Kernels.TmlFa4Fwd.Proof.Cert.Code7
import Kernels.TmlFa4Fwd.Proof.Cert.Code8
import Kernels.TmlFa4Fwd.Proof.Cert.Code9
import Kernels.TmlFa4Fwd.Proof.Cert.Code10
import Kernels.TmlFa4Fwd.Proof.Cert.Code11
import Kernels.TmlFa4Fwd.Proof.Cert.Code12
import Kernels.TmlFa4Fwd.Proof.Cert.Code13
import Kernels.TmlFa4Fwd.Proof.Cert.Code14
import Kernels.TmlFa4Fwd.Proof.Cert.Code15
import Kernels.TmlFa4Fwd.Proof.Cert.Code17
import Kernels.TmlFa4Fwd.Proof.Ref.StepSoftmax
import Kernels.TmlFa4Fwd.Proof.Common.Havoc
import Lemmas.Flow.SegCtl
import Lemmas.Flow.LandsU
import Lemmas.Flow.Vector
import Kernels.TmlFa4Fwd.Proof.Softmax.StepsNarrBA
import Kernels.TmlFa4Fwd.Proof.Epilogue.Base
import Lemmas.Flow.WaitU
import Lemmas.Flow.BranchU
import Lemmas.Flow.SegJump

public section
namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Control

set_option maxRecDepth 100000

section ScoreLoad
open PTX.Proof PTX.Flow
noncomputable section

private def scoreNext (r : Rd) (c : Fin 4) := if c.val = 3 then afterLoads r else Site.sld r (c+1)

private def row (b : Bool) (c : Fin 4) : Bool :=
  let pc := (Site.sld (rdOf b) c).pc
  !Assumptions.tcLdDataflowSites.contains pc &&
    match kernel.code[pc]? with
    | some ⟨none,.tcLd ds _ .s32x32b none⟩ => (ctlLive pc).all fun r => !ds.contains r
    | _ => false

set_option maxRecDepth 100000 in
private theorem rows : ∀ b c, row b c = true := by decide +kernel

private abbrev ScoreSpan (p : Params) (L : Launch) (g : Nat) (r : Rd) (c : Fin 4) (v : V) :=
  SegU kernel Assumptions.all L g ((Site.sld r c).pc+1)
    (Softmax.facts p L g (Softmax.D.mk' (.sld r c) v.scheduler)) (scoreNext r c).pc
    (Softmax.facts p L g (Softmax.D.mk' (scoreNext r c) v.scheduler))

private theorem stepAt_score_of_span {p L g} (b : Bool) (c : Fin 4) (v : V)
    (hs : ScoreSpan p L g (rdOf b) c v) : (code p L g).StepAtU ⟨.sld (rdOf b) c,v,0,[]⟩ := by
  let dst : D := ⟨scoreNext (rdOf b) c, v, 0, []⟩
  have h := rows b c
  simp only [row,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨hw,hdec⟩ := h
  split at hdec
  · rename_i ds ta hc
    refine ⟨fun _ => ⟨_,hc,rfl,trivial⟩, ?_⟩
    intro t e u ins hat _ hlookup hf
    obtain rfl := Option.some.inj (hlookup.symm.trans hc)
    obtain ⟨hpc,hsub,hacc,hfault,hr⟩ := hat
    obtain ⟨a,vs,_,rfl,rfl⟩ := fires_tcLd (fun s h => by cases h) hf
      (hpc ▸ (Assumptions.tcLdWait_iff _).trans hw)
    obtain ⟨hp',hs',ha',hf'⟩ := setRegs_skel (PTX.next t) ds vs
    obtain ⟨u,ht,hu⟩ := Code.landsU (C := code p L g) (d := dst)
      (u := setRegs (PTX.next t) ds vs) (by
        refine ⟨hp'.trans (congrArg (·+1) hpc),hs'.trans hsub,ha'.trans hacc,hf'.trans hfault,?_⟩
        apply holds_setRegs_frame (t := PTX.next t) hr
        intro r hmem
        exact ⟨by simpa using List.all_eq_true.mp hdec r hmem, hmem, rfl⟩)
      hs (by unfold dst scoreNext; cases b <;> split <;> exact .inl ⟨rfl,rfl,rfl⟩) rfl rfl
    exact .inl (.inr ⟨dst,u,by cases b <;> rfl,ht,hu⟩)
  · cases hdec

end
end ScoreLoad

section ScoreFirst
open PTX.Flow KernelHavoc
set_option maxRecDepth 100000

private theorem sf_span0 {p L g} (v : V) : ScoreSpan p L g .first 0 v := by
  unfold ScoreSpan Softmax.facts
  seg_ctl rules_frame, hooks_ok

private theorem sf_span1 {p L g} (v : V) : ScoreSpan p L g .first 1 v := by
  unfold ScoreSpan Softmax.facts
  seg_ctl rules_frame, hooks_ok

private theorem sf_span2 {p L g} (v : V) : ScoreSpan p L g .first 2 v := by
  unfold ScoreSpan Softmax.facts
  seg_ctl rules_frame, hooks_ok

private theorem sf_span3 {p L g} (v : V) : ScoreSpan p L g .first 3 v := by
  unfold ScoreSpan Softmax.facts
  seg_ctl rules_frame, hooks_ok

theorem stepAt_sld_firstU {p L g} (c : Fin 4) (v : V) :
    (code p L g).StepAtU ⟨.sld .first c,v,0,[]⟩ := by
  apply stepAt_score_of_span false
  fin_cases c
  · exact sf_span0 v
  · exact sf_span1 v
  · exact sf_span2 v
  · exact sf_span3 v
end ScoreFirst

section ScoreBias
open PTX.Flow KernelHavoc
set_option maxRecDepth 100000

private theorem sb_span0 {p L g} (v : V) : ScoreSpan p L g .bias 0 v := by
  unfold ScoreSpan Softmax.facts
  seg_ctl rules_frame, hooks_ok

private theorem sb_span1 {p L g} (v : V) : ScoreSpan p L g .bias 1 v := by
  unfold ScoreSpan Softmax.facts
  seg_ctl rules_frame, hooks_ok

private theorem sb_span2 {p L g} (v : V) : ScoreSpan p L g .bias 2 v := by
  unfold ScoreSpan Softmax.facts
  seg_ctl rules_frame, hooks_ok

private theorem sb_span3 {p L g} (v : V) : ScoreSpan p L g .bias 3 v := by
  unfold ScoreSpan Softmax.facts
  seg_ctl rules_frame, hooks_ok

theorem stepAt_sld_biasU {p L g} (c : Fin 4) (v : V) :
    (code p L g).StepAtU ⟨.sld .bias c,v,0,[]⟩ := by
  apply stepAt_score_of_span true
  fin_cases c
  · exact sb_span0 v
  · exact sb_span1 v
  · exact sb_span2 v
  · exact sb_span3 v
end ScoreBias

section ScorePlain
open PTX.Proof PTX.Flow
noncomputable section

private def sp_row (c : Fin 4) : Bool :=
  let pc := (Site.sld .plain c).pc
  Assumptions.tcLdDataflowSites.contains pc &&
    match kernel.code[pc]? with
    | some ⟨none,.tcLd ds _ .s32x32b none⟩ =>
      (ctlLive (pc+1)).all (fun r => !ds.contains r && (ctlLive pc).contains r)
    | _ => false

set_option maxRecDepth 100000 in
private theorem sp_rows : ∀ c, sp_row c = true := by decide +kernel

/-- Each plain score load accepts arbitrary lane payloads and reaches the implicit wait. -/
theorem stepAt_sld_plainU {p L g} (c : Fin 4) (v : V) :
    (code p L g).StepAtU ⟨.sld .plain c,v,0,[]⟩ := by
  have h := sp_rows c
  simp only [sp_row,Bool.and_eq_true] at h
  obtain ⟨hw,hd⟩ := h
  split at hd
  · rename_i ds ta hc
    refine ⟨fun _ => ⟨_,hc,rfl,trivial⟩, ?_⟩
    intro t e u ins hat _ hlookup hf
    obtain rfl := Option.some.inj (hlookup.symm.trans hc)
    obtain ⟨hpc,hsub,hacc,hfault,hregs⟩ := hat
    obtain ⟨a,vs,rfl,rfl⟩ := fires_tcLd_loadU (fun s h => by cases h)
      (hpc ▸ (Assumptions.tcLdWait_iff _).trans hw) hsub hf
    obtain ⟨_,_,hacc',hfault'⟩ := setRegs_skel (PTX.next t) ds vs
    refine .inl (.inr ⟨⟨.sldw c,v,1,[]⟩,_,rfl,.refl,.inl ⟨?_,.inr ⟨rfl,rfl⟩⟩⟩)
    exact ⟨hpc,rfl,hacc'.trans hacc,hfault'.trans hfault,holds_after_tcLd hregs hd⟩
  · cases hd

end
end ScorePlain

section ScoreWait
open PTX.Flow PTX.Proof KernelHavoc
set_option maxRecDepth 100000
variable {p : Params} {L : Launch} {g : Nat}

private theorem waitStep {c : Fin 4} {v : V} {s : Site} {ds ta sh}
    (hc : kernel.code[(Site.sldw c).pc]? = some ⟨none,.tcLd ds ta sh none⟩)
    (hw : Assumptions.tcLdDataflowSites.contains (Site.sldw c).pc = true)
    (hn : ∀ e, succ p L g ⟨.sldw c,v,1,[]⟩ e = some (some ⟨s,v,0,[]⟩))
    (hi : Inv ⟨s,v,0,[]⟩)
    (seg : SegU kernel Assumptions.all L g ((Site.sldw c).pc+1)
      (Softmax.facts p L g ⟨.sldw c,v.scheduler,1,[]⟩) s.pc
      (Softmax.facts p L g ⟨s,v.scheduler,0,[]⟩)) : (code p L g).StepAtU ⟨.sldw c,v,1,[]⟩ := by
  refine ⟨fun _ => ⟨_,hc,rfl,trivial⟩, ?_⟩
  intro t e u ins hat _ hins hf
  obtain rfl := Option.some.inj (hins.symm.trans hc)
  obtain ⟨hpc,hsub,hacc,hfault,hr⟩ := hat
  obtain ⟨rfl,rfl⟩ := fires_tcLd_wait (hpc ▸ (Assumptions.tcLdWait_iff _).trans hw)
    (hsub ▸ Nat.one_ne_zero) hf
  obtain ⟨u,ht,hu⟩ := Code.landsU (C := code p L g) (d := ⟨s,v,0,[]⟩)
    (u := { PTX.next t with sub := 0 }) ⟨congrArg (·+1) hpc,rfl,hacc,hfault,hr⟩ seg hi rfl rfl
  exact .inl (.inr ⟨_,u,hn ⟨(Site.sldw c).pc,.tc .waitLd⟩,ht,hu⟩)

theorem stepAt_sldw0U (v : V) : (code p L g).StepAtU ⟨.sldw 0,v,1,[]⟩ := by
  refine waitStep (s := .sld .plain 1) Flow.code_6679 rfl (fun _ => rfl)
    (.inl ⟨rfl,rfl,rfl⟩) ?_
  unfold Softmax.facts
  seg_ctl rules_frame, hooks_ok

theorem stepAt_sldw1U (v : V) : (code p L g).StepAtU ⟨.sldw 1,v,1,[]⟩ := by
  refine waitStep (s := .sld .plain 2) Flow.code_6696 rfl (fun _ => rfl)
    (.inl ⟨rfl,rfl,rfl⟩) ?_
  unfold Softmax.facts
  seg_ctl rules_frame, hooks_ok

theorem stepAt_sldw2U (v : V) : (code p L g).StepAtU ⟨.sldw 2,v,1,[]⟩ := by
  refine waitStep (s := .sld .plain 3) Flow.code_6713 rfl (fun _ => rfl)
    (.inl ⟨rfl,rfl,rfl⟩) ?_
  unfold Softmax.facts
  seg_ctl rules_frame, hooks_ok

theorem stepAt_sldw3U (v : V) : (code p L g).StepAtU ⟨.sldw 3,v,1,[]⟩ := by
  refine waitStep (s := .stat true) Flow.code_6730 rfl (fun _ => rfl)
    (.inl ⟨rfl,rfl,rfl⟩) ?_
  unfold Softmax.facts
  seg_ctl rules_frame, hooks_ok
end ScoreWait

section BiasLoad
open PTX.Flow PTX.Proof
noncomputable section

private theorem decode (b : Bool) (c : Fin 16) :
    ∃ a, kernel.code[(Site.bld b c).pc]? = some ⟨none, .mem a⟩ ∧
      a.kind = .load ∧ a.nc = false ∧ a.ext = .same ∧ a.regs.length = 4 ∧
      (Op.mem a).isLocal = false := by
  cases b <;> fin_cases c <;> exact ⟨_, by code_lookup, rfl, rfl, rfl, rfl, rfl⟩

/-- Every nonfinal bias word advances the vector load, with arbitrary accumulated values.
Failure to rebuild the returned bytes reaches a concrete UB at this substep. -/
theorem stepAt_bld_midU {p L g} (b : Bool) (c : Fin 16) (v : V) (k : Fin 4)
    (acc : List Value) (hk : k.val < 3) : (code p L g).StepAtU ⟨.bld b c,v,k,acc⟩ := by
  obtain ⟨a,hc,hl,hn,hx,h4,hnl⟩ := decode b c
  refine ⟨fun _ => ⟨_,hc,hnl,trivial⟩, ?_⟩
  intro t e u ins hat hi hdec hf
  obtain rfl := Option.some.inj (hdec.symm.trans hc)
  obtain ⟨addr,bs,rfl,rfl⟩ := fires_load hl hn hf hx
  obtain ⟨hpc,hsub,hacc,hfault,hr⟩ := hat
  change acc.length = k.val at hi
  change t.sub = k.val at hsub
  let d' : D := ⟨.bld b c,v,k+1,acc ++ [(rebuild 3 bs).toOption.getD (.bits 32 0)]⟩
  have hnext : succ p L g ⟨.bld b c,v,k,acc⟩ ⟨(Site.bld b c).pc,.rd addr bs⟩ = some (some d') := by
    simp only [succ,hk,↓reduceIte,d']
  suffices h : ∃ s, Relation.ReflTransGen (Tau kernel Assumptions.all L g)
      (afterLoad t a.regs bs) s ∧ (code p L g).GoodU (some d') s by
    obtain ⟨s,h⟩ := h
    exact .inl (.inr ⟨d',s,hnext,h⟩)
  cases hv : rebuild 3 bs with
  | error f =>
    exact Code.goodU_of_dead (C := code p L g) d' (Machine.dead_of_fault (afterLoad_fault hv))
  | ok w =>
    have hvk : (k+1 : Fin 4).val = k.val + 1 := by omega
    rw [afterLoad_mid hv (by omega)]
    refine ⟨_, .refl, .inl ⟨⟨hpc, hsub ▸ hvk.symm, ?_, hfault, hr⟩, ?_⟩⟩
    · simp only [d',hacc,hv]; rfl
    · change (acc ++ [_]).length = (k+1 : Fin 4).val
      simp only [List.length_append,List.length_singleton,hi,hvk]

end
end BiasLoad

section BiasLast
open PTX.Flow PTX.Proof KernelHavoc
noncomputable section

private def biasNext (b : Bool) (c : Fin 16) : Site :=
  if c.val = 15 then .fence b else .bld b (c+1)

private def bl_row (b : Bool) (c : Fin 16) : Bool :=
  let s := (Site.bld b c).pc
  let dst := (biasNext b c).pc
  let regs := ctlLive dst
  s+1 ≤ dst && dst ≤ 9206 &&
    Havoc.check hooks regs (s+1) dst ((kernel.code.drop (s+1)).take (dst-(s+1))) &&
    match kernel.code[s]? with
    | some ⟨none,.mem a⟩ =>
      a.kind == .load && !a.nc && a.ext == .same && a.regs.length == 4 &&
        !(Op.mem a).isLocal && regs.all (fun r => !(a.regs.contains r) && (ctlLive s).contains r)
    | _ => false

set_option maxRecDepth 100000 in
private theorem bl_rows : ∀ (b : Bool) (c : Fin 16), bl_row b c = true := by decide +kernel

private theorem bl_keys {rg : List Nat} {v : Nat → Value} :
    (factsFrom rg v).map Prod.fst = rg := by
  simp only [factsFrom,List.map_map,Function.comp_def]
  exact List.map_id _

theorem stepAt_bld_lastU {p L g} (b : Bool) (c : Fin 16) (v : V) (acc : List Value) :
    (code p L g).StepAtU ⟨.bld b c,v,3,acc⟩ := by
  let dst : D := ⟨biasNext b c,v,0,[]⟩
  have facts_dst : (code p L g).facts dst =
      factsFrom (ctlLive dst.site.pc) (valueOf p L g (⟨.bld b c,v,3,acc⟩ : D).scheduler) := by
    unfold dst biasNext
    split <;> cases b <;> rfl
  have h := bl_rows b c
  simp only [bl_row,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hle,hbound⟩,hspan⟩,hdec⟩ := h
  split at hdec
  · rename_i a hc
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hdec
    obtain ⟨⟨⟨⟨⟨hk,hn⟩,he⟩,h4⟩,hl⟩,hr⟩ := hdec
    refine ⟨fun _ => ⟨_,hc,hl,trivial⟩, ?_⟩
    intro t e u ins hat _ hlookup hf
    obtain rfl := Option.some.inj (hlookup.symm.trans hc)
    obtain ⟨addr,bs,rfl,rfl⟩ := fires_load hk hn hf he
    have hnext : succ p L g ⟨.bld b c,v,3,acc⟩ ⟨(Site.bld b c).pc,.rd addr bs⟩ =
        some (some dst) := rfl
    suffices h : ∃ s, Relation.ReflTransGen (Tau kernel Assumptions.all L g)
        (afterLoad t a.regs bs) s ∧ (code p L g).GoodU (some dst) s by
      obtain ⟨s,hs⟩ := h
      exact .inl (.inr ⟨dst,s,hnext,hs⟩)
    cases hv : rebuild 3 bs with
    | error f =>
      exact Code.goodU_of_dead (C := code p L g) dst
        (Machine.dead_of_fault (afterLoad_fault hv))
    | ok w =>
      obtain ⟨hpc,hsub,_,hfault,hregs⟩ := hat
      change t.sub = 3 at hsub
      rw [afterLoad_last hv (by omega)]
      obtain ⟨_,_,_,hkeep⟩ := setRegs_skel t a.regs (t.acc ++ [w])
      apply Code.landsU (C := code p L g) (d := dst) (a := (Site.bld b c).pc + 1)
        (F := (code p L g).facts dst)
      · refine ⟨congrArg (·+1) hpc,rfl,rfl,hkeep.trans hfault,?_⟩
        rw [facts_dst]
        apply holds_setRegs_frame hregs
        intro r hmem
        have h := List.all_eq_true.mp hr r hmem
        simp only [Bool.and_eq_true,Bool.not_eq_true',List.contains_iff_mem] at h
        exact ⟨by simpa using h.1, h.2, rfl⟩
      · apply SegU.of_havoc rules_frame hooks_ok hle
          (hbound.trans (show 9206 ≤ kernel.code.length by decide +kernel)) _ (fun _ h => h)
        rw [facts_dst, bl_keys]
        exact hspan
      · change Inv dst
        unfold dst biasNext
        split
        · exact .inl ⟨rfl,rfl,rfl⟩
        · rfl
      · rfl
      · rfl
  · cases hdec

end
end BiasLast

section Poll
open PTX.Flow PTX.Proof KernelHavoc

set_option maxRecDepth 100000

private theorem poll_keys {v : Nat → Value} {rs : List Nat} :
    (factsFrom rs v).map Prod.fst = rs := by
  simp only [factsFrom, List.map_map, Function.comp_def]
  exact List.map_id _

set_option hygiene false in
local macro "poll_at " s:term:max " to " doneSite:term:max " via " mem:term:max ","
    branch:term:max "," jump:term:max : tactic =>
  `(tactic| (
    refine Code.waitU (C := code p L g) (dst := fun ok => ⟨if ok then $doneSite else $s,v,0,[]⟩)
      $mem ?_ (fun m q ok s => by cases ok <;> rfl) rfl rfl (fun _ => rfl) (fun _ => rfl)
      (fun ok => by cases ok <;> first | exact .inl ⟨rfl,rfl,rfl⟩ | rfl) ?_
    · change _ ∉ (factsFrom _ _).map Prod.fst
      rw [poll_keys]
      dsimp only [Softmax.facts, D.scheduler, livePc]
      decide +kernel
    · intro ok
      refine SegU.comp (SegU.branch (pc := Site.pc $s + 1) ok $branch
        (fun t => braFree t.pc _ _ t rfl)
        (Epilogue.segFree (by decide))) ?_
      cases ok
      · exact SegU.of_seg (seg_jmp (pc := Site.pc $s + 2) $jump (braFree _ _ _)
          (Epilogue.segFree (by decide)))
      · dsimp only [code, Softmax.facts, ↓reduceIte]
        seg_ctl rules_frame, hooks_ok))

theorem stepAt_wqU {p L g} (v : V) : (code p L g).StepAtU ⟨.wq,v,0,[]⟩ := by
  poll_at (.wq) to (.ws .first) via Flow.code_3420, Flow.code_3421, Flow.code_3422

theorem stepAt_ws_firstU {p L g} (v : V) : (code p L g).StepAtU ⟨.ws .first,v,0,[]⟩ := by
  poll_at (.ws .first) to (.sld .first 0) via Flow.code_3425, Flow.code_3426, Flow.code_3427

theorem stepAt_ws_biasU {p L g} (v : V) : (code p L g).StepAtU ⟨.ws .bias,v,0,[]⟩ := by
  poll_at (.ws .bias) to (.sld .bias 0) via Flow.code_5109, Flow.code_5110, Flow.code_5111

theorem stepAt_ws_plainU {p L g} (v : V) : (code p L g).StepAtU ⟨.ws .plain,v,0,[]⟩ := by
  poll_at (.ws .plain) to (.sld .plain 0) via Flow.code_6676, Flow.code_6677, Flow.code_6678

theorem stepAt_wb_firstU {p L g} (v : V) : (code p L g).StepAtU ⟨.wb false,v,0,[]⟩ := by
  poll_at (.wb false) to (.bld false 0) via Flow.code_3498, Flow.code_3499, Flow.code_3500

theorem stepAt_wb_biasU {p L g} (v : V) : (code p L g).StepAtU ⟨.wb true,v,0,[]⟩ := by
  poll_at (.wb true) to (.bld true 0) via Flow.code_5181, Flow.code_5182, Flow.code_5183
end Poll

end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Control

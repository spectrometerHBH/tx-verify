-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Softmax.Control.Machine
import Kernels.TmlFa4Fwd.Proof.Softmax.Data
import Lemmas.Flow.Havoc
import Lemmas.Flow.ProjectU
import Kernels.TmlFa4Fwd.Proof.Softmax.Base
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
import Kernels.TmlFa4Fwd.Proof.Softmax.StepsFirstCtl
import Kernels.TmlFa4Fwd.Proof.Softmax.StepsBiasPCtl
import Kernels.TmlFa4Fwd.Proof.Softmax.StepsPlainCtl
import Kernels.TmlFa4Fwd.Proof.Softmax.Steps
import Kernels.TmlFa4Fwd.Proof.Softmax.StepsBarr1
import Lemmas.Flow.ArriveU
import Kernels.TmlFa4Fwd.Proof.Common.Havoc
import Lemmas.Flow.SegCtl
import Lemmas.Flow.AdvanceU

public section
namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Control
set_option maxRecDepth 100000

section Projection
open PTX.Flow
noncomputable section

variable {p : Params} {L : Launch} {g : Nat}

private theorem facts_erase (a : Softmax.D) :
    (code p L g).facts (erase a) = (Softmax.code p L g).facts a := by
  obtain ⟨s,v,k,acc⟩ := a
  cases s <;> rfl

private theorem good_erase {a : Softmax.D} {t : TState} (h : (Softmax.code p L g).Good (some a) t) :
    (code p L g).Good (some (erase a)) t := by
  obtain ⟨⟨hpc, hsub, hacc, hfault, hr⟩, hi⟩ := h
  refine ⟨⟨hpc,hsub,hacc,hfault, by
    change Proof.Holds t.regs ((code p L g).facts (erase a))
    rw [facts_erase a]; exact hr⟩, ?_⟩
  obtain ⟨s,v,k,acc⟩ := a
  cases s with
  | bld b c =>
    rcases hi with ⟨rfl,rfl,_⟩ | ⟨hlen,_⟩
    · rfl
    · exact hlen
  | _ => exact hi

private def readsData : Site → Bool
  | .sld .. | .bld .. => true
  | _ => false

private theorem inv_of_control {d : D} (hs : readsData d.site = false) :
    Inv d → (Softmax.code p L g).inv d.scheduler := by
  obtain ⟨s,v,k,acc⟩ := d
  cases s <;> first | exact id | cases hs

private theorem next_of_control {d : D} (hs : readsData d.site = false) (e : Event) :
    succ p L g d e = (Softmax.succ p L g d.scheduler e).map (Option.map erase) := by
  obtain ⟨s,v,k,acc⟩ := d
  cases s <;> first | rfl | cases hs

private theorem project {d : D} (hs : readsData d.site = false)
    (h : (Softmax.code p L g).StepAt d.scheduler) : (code p L g).StepAtU d :=
  h.projectU erase rfl rfl rfl rfl (inv_of_control hs) (next_of_control hs)
    (fun _ _ _ _ hg => good_erase hg)

private theorem project_data {d : D} (hs : readsData d.site = false)
    (hF : (code p L g).facts d = (codeD p L g).facts d.scheduler)
    (h : (codeD p L g).StepAt d.scheduler) : (code p L g).StepAtU d := by
  refine h.projectU (C := code p L g) (q := d) erase rfl hF rfl rfl
    (inv_of_control (p := p) (L := L) (g := g) hs) (next_of_control hs) ?_
  intro e a t _ hg
  exact good_erase ⟨atD_mono hg.1, hg.2⟩

/-- The data machine has exactly the incoming control facts when all live registers
at the site are control registers. -/
private theorem facts_eq_data {d : D}
    (hl : liveD (livePc d.scheduler) = ctlLive (livePc d.scheduler)) :
    (code p L g).facts d = (codeD p L g).facts d.scheduler := by
  change factsFrom _ _ = factsFrom _ _
  rw [hl]
  apply List.map_congr_left
  intro r hr
  rw [valueOfD_ctl _ (List.mem_filter.mp hr).2]

end
end Projection

section Fence
open PTX.Proof PTX.Flow
set_option maxRecDepth 100000

theorem stepAt_fence_firstU {p L m g} (hp : Pre p L m) (v : V) :
    (code p L g).StepAtU ⟨.fence false,v,0,[]⟩ := by
  apply project rfl
  have hparams := params hp
  refine Code.StepAt.of (fun _ => ⟨_, Flow.code_3581, rfl, trivial⟩) ?_
  apply Code.step_issue (dn := Softmax.D.mk' (.bsync false) v.scheduler)
    (hc0 := Flow.code_3581)
  all_goals first | rfl | advances | exact fun _ => rfl | lands_auto (soft_seg) (soft_inv)

theorem stepAt_fence_biasU {p L m g} (hp : Pre p L m) (v : V) :
    (code p L g).StepAtU ⟨.fence true,v,0,[]⟩ := by
  apply project rfl
  have hparams := params hp
  refine Code.StepAt.of (fun _ => ⟨_, Flow.code_5269, rfl, trivial⟩) ?_
  apply Code.step_issue (dn := Softmax.D.mk' (.bsync true) v.scheduler)
    (hc0 := Flow.code_5269)
  all_goals first | rfl | advances | exact fun _ => rfl | lands_auto (soft_seg) (soft_inv)
end Fence

section Probability
/-- The stores, waits, election and elected arrival common to the three probability rounds. -/
theorem stepAt_probabilityU {p L m g} (hp : Pre p L m) (hg : g < L.threads) (s : Site) (r : Rd)
    (v : V) (hs : s = .pst r 2 ∨ s = .pwst r 0 ∨ s = .pst r 3 ∨ s = .pwst r 1 ∨
      s = .pws r ∨ s = .pel r ∨ s = .parr2 r) : (code p L g).StepAtU ⟨s,v,0,[]⟩ := by
  have hr : readsData s = false := by rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  apply project hr
  cases r with
  | first => exact stepAt_first_pctl hp hg _ rfl rfl hs
  | bias => exact stepAt_bias_pctl hp hg _ rfl rfl hs
  | plain => exact stepAt_plain_pctl hp hg _ rfl rfl hs
end Probability

section Scheduler
open PTX.Flow
noncomputable section

@[expose] def schedulerSite : Site → Bool
  | .setmax | .bar1 | .word .. | .down .. | .up .. | .total .. | .vote .. | .pre ..
  | .tiles .. | .q0 | .q1 | .uk | .finarr | .wend .. | .barEnd .. | .exit .. => true
  | _ => false

private def pcs := [3102,3103,3110,3111,3130,3134,3138,3142,3146,3150,3169,3171,3192,
  3195,3198,3201,3204,3207,3220,3227,3231,3369,3370,3373,7616,7621,7622,7642,7645,7648,
  7651,7654,7657,7677,7679,7700,7703,7706,7709,7712,7715,7726,7731,7732,7738,7741,9205]

set_option maxRecDepth 100000 in
private theorem table : pcs.all (fun pc => liveD pc == ctlLive pc) = true := by decide +kernel

private theorem pc_mem (s : Site) (hs : schedulerSite s = true) : s.pc ∈ pcs := by
  cases s with
  | word sk | down sk | total sk => cases sk <;> decide
  | up sk j => cases sk <;> fin_cases j <;> decide
  | vote l | pre l | tiles l | wend l | barEnd l | exit l => cases l <;> decide
  | setmax | bar1 | q0 | q1 | uk | finarr => decide
  | _ => cases hs

theorem stepAt_schedulerU {p L m g} (hp : Pre p L m) (hg : g < L.threads)
    (hw : g % L.block / 32 < 8) (d : D) (hs : schedulerSite d.site = true) :
    (code p L g).StepAtU d := by
  have heq : livePc d.scheduler = d.site.pc := by
    obtain ⟨s,v,k,acc⟩ := d
    cases s <;> first | rfl | cases hs
  have hr : readsData d.site = false := by
    obtain ⟨s,v,k,acc⟩ := d
    cases s <;> first | rfl | cases hs
  have hl := beq_iff_eq.mp (List.all_eq_true.mp table _ (pc_mem _ hs))
  apply project_data hr (facts_eq_data (heq ▸ hl))
  apply stepAt_ctl hp hg hw
  obtain ⟨s,v,k,acc⟩ := d
  cases s <;> first | rfl | cases hs

end
end Scheduler

section BarrierFirst
open PTX.Flow PTX.Proof KernelHavoc
set_option maxRecDepth 100000
variable {p : Params} {L : Launch} {g : Nat}

private theorem bf_keys {v : Nat → Value} {rs : List Nat} :
    (factsFrom rs v).map Prod.fst = rs := by
  simp only [factsFrom, List.map_map, Function.comp_def]
  exact List.map_id _

private theorem barrFirstSpan_mid (v : V) :
    SegU kernel Assumptions.all L g 3593
      (factsFrom (ctlLive 3593) (vProd1 p L g v.scheduler)) 3850
      (factsFrom (ctlLive 3850) (valueOfD p L g ⟨.narr .first, v.scheduler, 0, []⟩)) := by
  seg_ctl rules_frame, hooks_ok

private theorem barrFirstSpan_tail (v : V) :
    SegU kernel Assumptions.all L g 3872
      (factsFrom (ctlLive 3872) (vMc p L g v.scheduler))
      (Site.pc (.narr .first)) (Softmax.facts p L g ⟨.narr .first, v.scheduler, 0, []⟩) := by
  dsimp only [Softmax.facts]
  seg_ctl rules_frame, hooks_ok

private theorem barrFirstSpan {m} (hp : Pre p L m) (v : V) :
    SegU kernel Assumptions.all L g 3591
      (factsFrom (ctlLive 3591) (valueOf p L g ⟨.barr false,v.scheduler,0,[]⟩))
      (Site.pc (.narr .first)) (Softmax.facts p L g ⟨.narr .first,v.scheduler,0,[]⟩) := by
  have eqC (d : Softmax.D) (pc : Nat) : factsFrom (ctlLive pc) (valueOfD p L g d) =
      factsFrom (ctlLive pc) (valueOf p L g d) := by
    apply List.map_congr_left
    intro r hr
    rw [valueOfD_ctl _ (List.mem_filter.mp hr).2]
  obtain ⟨_,ld⟩ := ldp1 (g := g) hp v.scheduler
  rw [eqC] at ld
  obtain ⟨_,mc⟩ := mcnt1 (g := g) hp v.scheduler
  exact (SegU.of_seg ld).comp
    ((barrFirstSpan_mid v).comp ((SegU.of_seg mc).comp (barrFirstSpan_tail v)))

theorem stepAt_barrFirstU {m} (hp : Pre p L m) (v : V) :
    (code p L g).StepAtU ⟨.barr false,v,0,[]⟩ := by
  refine Code.arriveU (dn := ⟨.narr .first,v,0,[]⟩) Flow.code_3590 ?_
    (fun _ => rfl) rfl rfl rfl rfl (.inl ⟨rfl,rfl,rfl⟩) ?_
  · change _ ∉ (factsFrom _ _).map Prod.fst
    rw [bf_keys]
    dsimp only [D.scheduler,livePc]
    decide +kernel
  · refine SegU.comp (b := 3591) ?_ (barrFirstSpan hp v)
    dsimp only [code,Softmax.facts]
    seg_ctl rules_frame, hooks_ok
end BarrierFirst

section BarrierBias
open PTX.Flow PTX.Proof KernelHavoc
set_option maxRecDepth 100000
variable {p : Params} {L : Launch} {g : Nat}

private theorem bb_keys {v : Nat → Value} {rs : List Nat} :
    (factsFrom rs v).map Prod.fst = rs := by
  simp only [factsFrom, List.map_map, Function.comp_def]
  exact List.map_id _

private theorem barrBiasSpan_1 (v : V) :
    SegU kernel Assumptions.all L g 5279
      (factsFrom (ctlLive 5279) (valueOf p L g ⟨.barr true,v.scheduler,0,[]⟩)) 5675
      (factsFrom (ctlLive 5675) (valueOf p L g ⟨.barr true,v.scheduler,0,[]⟩)) := by
  seg_ctl rules_frame, hooks_ok

private theorem barrBiasSpan_2 {m} (hp : Pre p L m) (v : V) :
    SegU kernel Assumptions.all L g 5675
      (factsFrom (ctlLive 5675) (valueOf p L g ⟨.barr true,v.scheduler,0,[]⟩))
      (Site.pc (.stat false)) (Softmax.facts p L g ⟨.stat false,v.scheduler,0,[]⟩) := by
  have hparams := params hp
  suffices h : ∃ n, Seg kernel Assumptions.all L g n 5675
      (factsFrom (ctlLive 5675) (valueOf p L g ⟨.barr true,v.scheduler,0,[]⟩)) 5682
      (Softmax.facts p L g ⟨.stat false,v.scheduler,0,[]⟩) from
    h.elim fun _ hs => SegU.of_seg hs
  seg_sym using (soft_seg)

private theorem barrBiasSpan {m} (hp : Pre p L m) (v : V) :
    SegU kernel Assumptions.all L g 5279
      (factsFrom (ctlLive 5279) (valueOf p L g ⟨.barr true,v.scheduler,0,[]⟩))
      (Site.pc (.stat false)) (Softmax.facts p L g ⟨.stat false,v.scheduler,0,[]⟩) :=
  (barrBiasSpan_1 v).comp (barrBiasSpan_2 hp v)

theorem stepAt_barrBiasU {m} (hp : Pre p L m) (v : V) :
    (code p L g).StepAtU ⟨.barr true,v,0,[]⟩ := by
  refine Code.arriveU (dn := ⟨.stat false,v,0,[]⟩) Flow.code_5278 ?_
    (fun _ => rfl) rfl rfl rfl rfl (.inl ⟨rfl,rfl,rfl⟩) ?_
  · change _ ∉ (factsFrom _ _).map Prod.fst
    rw [bb_keys]
    dsimp only [D.scheduler,livePc]
    decide +kernel
  · refine SegU.comp (b := 5279) ?_ (barrBiasSpan hp v)
    dsimp only [code,Softmax.facts]
    seg_ctl rules_frame, hooks_ok
end BarrierBias

section SyncFirst
open PTX.Flow PTX.Proof KernelHavoc
set_option maxRecDepth 100000
variable {p : Params} {L : Launch} {g : Nat}

open Epilogue (andi scmpi)

private theorem bsyncFirstOfSpan {m} (hp : Pre p L m) (v : V)
    (tail : SegU kernel Assumptions.all L g 3591
      (factsFrom (ctlLive 3591) (valueOf p L g ⟨.barr false,v.scheduler,0,[]⟩))
      (Site.pc (.narr .first)) (Softmax.facts p L g ⟨.narr .first,v.scheduler,0,[]⟩)) :
    (code p L g).StepAtU ⟨.bsync false,v,0,[]⟩ := by
  have hparams := params hp
  let cond := scmpi .ne .b (andi (tidW L g) 31) 0
  let F := Softmax.facts p L g (Softmax.D.mk' (.bsync false) v.scheduler)
  have hpred : (482,Value.pred cond) ∈ F :=
    mem_factsFrom (List.contains_iff_mem.mp
      (by decide +kernel : (ctlLive 3583).contains 482 = true))
  have key (e : Event) : (code p L g).next ⟨.bsync false,v,0,[]⟩ e =
      some (some (if cond then ⟨.narr .first,v,0,[]⟩ else ⟨.barr false,v,0,[]⟩)) := by
    unfold cond
    simp only [succ,D.scheduler,Softmax.succ,Softmax.D.ite]
    split <;> rfl
  cases hc : cond with
  | false =>
    refine Code.advanceU (dn := ⟨.barr false,v,0,[]⟩) Flow.code_3583 rfl
      (fun hf => fires_barSyncN_next hf) (fun e => by rw [key e,hc]; rfl)
      rfl rfl rfl rfl (.inl ⟨rfl,rfl,rfl⟩) ?_
    suffices run : ∃ n, Seg kernel Assumptions.all L g n 3584 F 3590
        (Softmax.facts p L g ⟨.barr false,v.scheduler,0,[]⟩) from
      run.elim fun _ h => SegU.of_seg h
    apply Seg.pred_ex hpred hc
    unfold F
    seg_sym using (soft_seg)
  | true =>
    refine Code.advanceU (dn := ⟨.narr .first,v,0,[]⟩) Flow.code_3583 rfl
      (fun hf => fires_barSyncN_next hf) (fun e => by rw [key e,hc]; rfl)
      rfl rfl rfl rfl (.inl ⟨rfl,rfl,rfl⟩) ?_
    refine SegU.comp ?_ tail
    suffices run : ∃ n, Seg kernel Assumptions.all L g n 3584 F 3591
        (factsFrom (ctlLive 3591) (valueOf p L g ⟨.barr false,v.scheduler,0,[]⟩)) from
      run.elim fun _ h => SegU.of_seg h
    apply Seg.pred_ex hpred hc
    unfold F
    seg_sym using (soft_seg)
end SyncFirst

section SyncBias
open PTX.Flow PTX.Proof KernelHavoc
set_option maxRecDepth 100000
variable {p : Params} {L : Launch} {g : Nat}

open Epilogue (andi scmpi)

private theorem bsyncBiasOfSpan {m} (hp : Pre p L m) (v : V)
    (tail : SegU kernel Assumptions.all L g 5279
      (factsFrom (ctlLive 5279) (valueOf p L g ⟨.barr true,v.scheduler,0,[]⟩))
      (Site.pc (.stat false)) (Softmax.facts p L g ⟨.stat false,v.scheduler,0,[]⟩)) :
    (code p L g).StepAtU ⟨.bsync true,v,0,[]⟩ := by
  have hparams := params hp
  let cond := scmpi .ne .b (andi (tidW L g) 31) 0
  let F := Softmax.facts p L g (Softmax.D.mk' (.bsync true) v.scheduler)
  have hpred : (632,Value.pred cond) ∈ F :=
    mem_factsFrom (List.contains_iff_mem.mp
      (by decide +kernel : (ctlLive 5271).contains 632 = true))
  have key (e : Event) : (code p L g).next ⟨.bsync true,v,0,[]⟩ e =
      some (some (if cond then ⟨.stat false,v,0,[]⟩ else ⟨.barr true,v,0,[]⟩)) := by
    unfold cond
    simp only [succ,D.scheduler,Softmax.succ,Softmax.D.ite]
    split <;> rfl
  cases hc : cond with
  | false =>
    refine Code.advanceU (dn := ⟨.barr true,v,0,[]⟩) Flow.code_5271 rfl
      (fun hf => fires_barSyncN_next hf) (fun e => by rw [key e,hc]; rfl)
      rfl rfl rfl rfl (.inl ⟨rfl,rfl,rfl⟩) ?_
    suffices run : ∃ n, Seg kernel Assumptions.all L g n 5272 F 5278
        (Softmax.facts p L g ⟨.barr true,v.scheduler,0,[]⟩) from
      run.elim fun _ h => SegU.of_seg h
    apply Seg.pred_ex hpred hc
    unfold F
    seg_sym using (soft_seg)
  | true =>
    refine Code.advanceU (dn := ⟨.stat false,v,0,[]⟩) Flow.code_5271 rfl
      (fun hf => fires_barSyncN_next hf) (fun e => by rw [key e,hc]; rfl)
      rfl rfl rfl rfl (.inl ⟨rfl,rfl,rfl⟩) ?_
    refine SegU.comp ?_ tail
    suffices run : ∃ n, Seg kernel Assumptions.all L g n 5272 F 5279
        (factsFrom (ctlLive 5279) (valueOf p L g ⟨.barr true,v.scheduler,0,[]⟩)) from
      run.elim fun _ h => SegU.of_seg h
    apply Seg.pred_ex hpred hc
    unfold F
    seg_sym using (soft_seg)
end SyncBias

theorem stepAt_bsync_firstU {p L m g} (hp : Pre p L m) (v : V) :
    (code p L g).StepAtU ⟨.bsync false, v, 0, []⟩ :=
  bsyncFirstOfSpan hp v (barrFirstSpan hp v)

theorem stepAt_bsync_biasU {p L m g} (hp : Pre p L m) (v : V) :
    (code p L g).StepAtU ⟨.bsync true, v, 0, []⟩ :=
  bsyncBiasOfSpan hp v (barrBiasSpan hp v)

end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Control

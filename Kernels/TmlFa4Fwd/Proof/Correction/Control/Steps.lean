-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Correction.Control.Machine
import Kernels.TmlFa4Fwd.Proof.Correction.Control.SchedulerProjection
import Kernels.TmlFa4Fwd.Proof.Correction.Control.Span
import Kernels.TmlFa4Fwd.Proof.Correction.Control.Tensor
import Kernels.TmlFa4Fwd.Proof.Correction.Base
import Kernels.TmlFa4Fwd.Proof.Correction.Havoc
import Kernels.TmlFa4Fwd.Proof.Correction.Steps
import Kernels.TmlFa4Fwd.Proof.Epilogue.Base
import Kernels.TmlFa4Fwd.Gen.StepCorrection
import Kernels.TmlFa4Fwd.Flow.Code.Part124
import Kernels.TmlFa4Fwd.Flow.Code.Part125
import Kernels.TmlFa4Fwd.Flow.Code.Part128
import Kernels.TmlFa4Fwd.Flow.Code.Part131
import Kernels.TmlFa4Fwd.Flow.Code.Part132
import Kernels.TmlFa4Fwd.Flow.Code.Part136
import Kernels.TmlFa4Fwd.Flow.Code.Part137
import Kernels.TmlFa4Fwd.Flow.Code.Part141
import Lemmas.Flow.AdvanceU
import Lemmas.Flow.ArriveU
import Lemmas.Flow.BallotU
import Lemmas.Flow.BranchU
import Lemmas.Flow.Havoc
import Lemmas.Flow.IssueNext
import Lemmas.Flow.LandsU
import Lemmas.Flow.RoleTemplates
import Lemmas.Flow.SegCtl
import Lemmas.Flow.SegJump
import Lemmas.Flow.Step.TcSteps
import Lemmas.Flow.StoreU
import Lemmas.Flow.WaitU

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Correction.Control
open PTX.Flow PTX.Proof
open Epilogue (scmp scmpi sub32 shl addi)

noncomputable section
set_option maxRecDepth 100000

private theorem facts_keys {v : Nat → Value} {rs : List Nat} :
    (factsFrom rs v).map Prod.fst = rs := by
  simp only [factsFrom, List.map_map, Function.comp_def]
  exact List.map_id _

private theorem code_keys {p L g} (d : D) :
    ((code p L g).facts d).map Prod.fst = liveAt d.site :=
  facts_keys

private theorem bra_rule {L g target uni} (t : TState) (a : Assumption)
    (ha : a ∈ Assumptions.all) : a.localRule L g t (.bra target uni) = none := by
  simp only [Assumptions.all, Assumptions.numeric, Assumptions.synchronization, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

set_option hygiene false in
local macro "ballot_at " st:term:max " via " lookup:term:max " branch " branch:term:max
    " at " pc:num " on " pred:num : tactic =>
  `(tactic| (
    refine Code.ballotU (C := code p L g)
      (dst := fun b => erase (afterVote $st ⟨.rvote $st, v.scheduler, 0⟩ (BitVec.ofNat 64 b.toNat)))
      $lookup ?_ (fun _ _ => rfl) rfl rfl ?_ (fun _ => rfl) ?_ ?_
    · change _ ∉ (factsFrom _ _).map Prod.fst
      rw [facts_keys]
      dsimp only [live, D.site]
      decide +kernel
    · intro b
      dsimp only [afterVote, Correction.D.ite]
      split <;> rfl
    · intro b
      dsimp only [afterVote, Correction.D.ite]
      split <;> exact Or.inl rfl
    · intro b
      let q := Epilogue.scmpi .eq .b (BitVec.ofNat 64 b.toNat) 0
      refine SegU.comp (b := $pc) (G := (($pred, .pred q) :: facts p L g ⟨.rvote $st, v, 0⟩)) ?_ ?_
      · dsimp only [code, facts]
        apply SegU.of_seg (n := 1)
        intro t ht
        seg_fp ht using rfl
      · refine SegU.comp (SegU.branch q $branch bra_rule (Epilogue.segFree (by decide))) ?_
        dsimp only [code, facts, afterVote, Correction.D.ite, erase]
        cases hq : q
        · simp only [show Epilogue.scmpi .eq .b (BitVec.ofNat 64 b.toNat) 0 = q from rfl,
            hq, Bool.false_eq_true, ↓reduceIte]
          seg_ctl rules_frame, hooks_ok
        · simp only [show Epilogue.scmpi .eq .b (BitVec.ofNat 64 b.toNat) 0 = q from rfl,
            hq, ↓reduceIte]
          seg_ctl rules_frame, hooks_ok))

private theorem stepAt_rvoteU {p L g} (st : Fin 2) (v : V) :
    (code p L g).StepAtU ⟨.rvote st, v, 0⟩ := by
  fin_cases st
  · ballot_at 0 via Flow.code_8009 branch Flow.code_8011 at 8011 on 732
  · ballot_at 1 via Flow.code_8228 branch Flow.code_8230 at 8230 on 734

set_option hygiene false in
local macro "poll_at " s:term:max " to " doneSite:term:max " via " mem:term:max ","
    br:term:max "," jump:term:max : tactic =>
  `(tactic| (
    refine Code.waitU (C := code p L g) (dst := fun ok => ⟨if ok then $doneSite else $s, v, 0⟩)
      $mem ?_ (fun m q ok s => by cases ok <;> rfl) rfl rfl (fun _ => rfl) (fun _ => rfl)
      (fun _ => .inl rfl) ?_
    · change _ ∉ (factsFrom _ _).map Prod.fst
      rw [facts_keys]
      dsimp only [live, D.site]
      decide +kernel
    · intro ok
      refine SegU.comp (SegU.branch (pc := Site.pc $s + 1) ok $br bra_rule
        (Epilogue.segFree (by decide))) ?_
      cases ok
      · exact SegU.of_seg (seg_jmp (pc := Site.pc $s + 2) $jump (fun t _ => bra_rule t)
          (Epilogue.segFree (by decide)))
      · dsimp only [code, facts, ↓reduceIte]
        seg_ctl rules_frame, hooks_ok))

private theorem stepAt_fwU {p L g} (st k : Fin 2) (v : V) :
    (code p L g).StepAtU ⟨.fw st k, v, 0⟩ := by
  fin_cases st <;> fin_cases k
  · poll_at (.fw 0 0) to (.fw 0 1) via Flow.code_8473, Flow.code_8474, Flow.code_8475
  · poll_at (.fw 0 1) to (.fld 0 0) via Flow.code_8476, Flow.code_8477, Flow.code_8478
  · poll_at (.fw 1 0) to (.fw 1 1) via Flow.code_8769, Flow.code_8770, Flow.code_8771
  · poll_at (.fw 1 1) to (.fld 1 0) via Flow.code_8772, Flow.code_8773, Flow.code_8774

set_option hygiene false in
local macro "stat_load " dst:term " at " reg:term " via " lookup:term : tactic =>
  `(tactic| (
    refine Code.step_loadU (C := code p L g) (d' := $dst) (r := $reg) $lookup rfl rfl rfl rfl rfl
      rfl rfl rfl rfl (fun _ _ => rfl) (Or.inl rfl) ?_ ?_
    · change _ ∉ (factsFrom _ _).map Prod.fst
      rw [facts_keys]
      dsimp only [live, D.site]
      decide +kernel
    · dsimp only [code, facts]
      seg_ctl rules_frame, hooks_ok))

private theorem stepAt_rscaleU {p L g} (st : Fin 2) (v : V) :
    (code p L g).StepAtU ⟨.rscale st, v, 0⟩ := by
  fin_cases st
  · stat_load ⟨.rvote 0, v, 0⟩ at 1651 via Flow.code_8007
  · stat_load ⟨.rvote 1, v, 0⟩ at 1652 via Flow.code_8226

private theorem stepAt_fsumU {p L g} (st : Fin 2) (v : V) :
    (code p L g).StepAtU ⟨.fsum st, v, 0⟩ := by
  fin_cases st
  · stat_load ⟨.fmax 0, v, 0⟩ at 6512 via Flow.code_8466
  · stat_load ⟨.fmax 1, v, 0⟩ at 1653 via Flow.code_8762

private theorem stepAt_fmaxU {p L g} (st : Fin 2) (v : V) :
    (code p L g).StepAtU ⟨.fmax st, v, 0⟩ := by
  fin_cases st
  · stat_load ⟨.farr 0, v, 0⟩ at 6513 via Flow.code_8467
  · stat_load ⟨.farr 1, v, 0⟩ at 1654 via Flow.code_8763

set_option hygiene false in
local macro "advance " dst:term " at " lookup:term " by " event:tactic : tactic =>
  `(tactic| refine Code.advanceU (dn := ⟨$dst, v, 0⟩) $lookup rfl
    (by intro t u e hf; $event) (fun _ => rfl) rfl rfl rfl rfl (.inl rfl) ?_)

set_option hygiene false in
local macro "arrive " dst:term " at " lookup:term : tactic =>
  `(tactic| refine Code.arriveU (dn := ⟨$dst, v, 0⟩) $lookup
    (by rw [code_keys]; dsimp only [D.site]; decide +kernel) (fun _ => rfl)
    rfl rfl rfl rfl (.inl rfl) ?_)

set_option hygiene false in
local macro "copy_regs " src:term:max " to " dst:term:max : tactic =>
  `(tactic| exact copy_span (p := p) (L := L) (g := g) (v := v) (k := 0)
    (s := $src) (dst := $dst) (by decide +kernel) (by decide +kernel) (fun _ _ => rfl))

private theorem stepAt_rbarU {p L g} (st : Fin 2) (v : V) :
    (code p L g).StepAtU ⟨.rbar st, v, 0⟩ := by
  fin_cases st
  · advance (.rscale 0) at Flow.code_8006 by exact fires_barSyncN_next hf
    copy_regs (.rbar 0) to (.rscale 0)
  · advance (.rscale 1) at Flow.code_8225 by exact fires_barSyncN_next hf
    copy_regs (.rbar 1) to (.rscale 1)

private theorem stepAt_rwaitU {p L g} (st : Fin 2) (v : V) :
    (code p L g).StepAtU ⟨.rwait st, v, 0⟩ := by
  fin_cases st
  · advance (.rarr 0 0) at Flow.code_8221 by exact fires_tcWaitSt_next hf
    dsimp only [code, facts]
    seg_ctl rules_frame, hooks_ok
  · advance (.rarr 1 0) at Flow.code_8440 by exact fires_tcWaitSt_next hf
    dsimp only [code, facts]
    seg_ctl rules_frame, hooks_ok

private theorem stepAt_rarr_firstU {p L g} (st : Fin 2) (v : V) :
    (code p L g).StepAtU ⟨.rarr st 0, v, 0⟩ := by
  fin_cases st
  · arrive (.rarr 0 1) at Flow.code_8223
    copy_regs (.rarr 0 0) to (.rarr 0 1)
  · arrive (.rarr 1 1) at Flow.code_8442
    copy_regs (.rarr 1 0) to (.rarr 1 1)

private theorem stepAt_rarr_switchU {p L g} (v : V) :
    (code p L g).StepAtU ⟨.rarr 0 1, v, 0⟩ := by
  arrive (.rbar 1) at Flow.code_8224
  copy_regs (.rarr 0 1) to (.rbar 1)

private theorem stepAt_farr0U {p L g} (v : V) : (code p L g).StepAtU ⟨.farr0, v, 0⟩ := by
  arrive (.fbar 0) at Flow.code_8464
  copy_regs (.farr0) to (.fbar 0)

private theorem stepAt_fbarU {p L g} (st : Fin 2) (v : V) :
    (code p L g).StepAtU ⟨.fbar st, v, 0⟩ := by
  fin_cases st
  · advance (.fsum 0) at Flow.code_8465 by exact fires_barSyncN_next hf
    copy_regs (.fbar 0) to (.fsum 0)
  · advance (.fsum 1) at Flow.code_8761 by exact fires_barSyncN_next hf
    copy_regs (.fbar 1) to (.fsum 1)

private theorem stepAt_farrU {p L g} (st : Fin 2) (v : V) :
    (code p L g).StepAtU ⟨.farr st, v, 0⟩ := by
  fin_cases st
  · arrive (.fw 0 0) at Flow.code_8468
    dsimp only [code, facts]
    seg_ctl rules_frame, hooks_ok
  · arrive (.fw 1 0) at Flow.code_8764
    dsimp only [code, facts]
    seg_ctl rules_frame, hooks_ok

private theorem stepAt_fenceU {p L g} (st : Fin 2) (v : V) :
    (code p L g).StepAtU ⟨.fence st, v, 0⟩ := by
  fin_cases st
  · advance (.fdone 0 0) at Flow.code_8758 by exact Option.some.inj (fires_fence_proxy hf).2
    copy_regs (.fence 0) to (.fdone 0 0)
  · advance (.fdone 1 0) at Flow.code_9054 by exact Option.some.inj (fires_fence_proxy hf).2
    copy_regs (.fence 1) to (.fdone 1 0)

private theorem stepAt_fdone_firstU {p L g} (st : Fin 2) (v : V) :
    (code p L g).StepAtU ⟨.fdone st 0, v, 0⟩ := by
  fin_cases st
  · arrive (.fdone 0 1) at Flow.code_8759
    copy_regs (.fdone 0 0) to (.fdone 0 1)
  · arrive (.fdone 1 1) at Flow.code_9055
    copy_regs (.fdone 1 0) to (.fdone 1 1)

private theorem stepAt_fdone_switchU {p L g} (v : V) :
    (code p L g).StepAtU ⟨.fdone 0 1, v, 0⟩ := by
  arrive (.fbar 1) at Flow.code_8760
  copy_regs (.fdone 0 1) to (.fbar 1)

private def skipRow (p : Params) (L : Launch) (g : Nat) (v : V) (second : Bool) : Bool :=
  let lim := sub32 (sub32 v.sc.c1 v.sc.c0) (shl (rowOff p L g v.sc) 8)
  scmp .ge .s (rowW L g) (if second then addi lim (-128) else lim)

private def lateD (p : Params) (L : Launch) (g : Nat) (v : V) : D :=
  erase (passStart p L g true ⟨.lse 1, v.scheduler, 0⟩)

private def secondD (p : Params) (L : Launch) (g : Nat) (v : V) : D :=
  if skipRow p L g v true then lateD p L g v else ⟨.lse 1, v, 0⟩

private def firstD (p : Params) (L : Launch) (g : Nat) (v : V) : D :=
  if skipRow p L g v false then secondD p L g v else ⟨.lse 0, v, 0⟩

private theorem first_compare {p L g} (v : V) : SegU kernel Assumptions.all L g 9057
    (facts p L g ⟨.fdone 1 1, v, 0⟩) 9072
    ((741, .pred (skipRow p L g v false)) :: facts p L g ⟨.lse 0, v, 0⟩) := by
  seg_ctl rules_frame, hooks_ok using sym_close

private theorem second_compare {p L g} (v : V) : SegU kernel Assumptions.all L g 9074
    (facts p L g ⟨.lse 0, v, 0⟩) 9081
    ((743, .pred (skipRow p L g v true)) :: facts p L g ⟨.lse 1, v, 0⟩) := by
  seg_ctl rules_frame, hooks_ok using sym_close

private theorem late_entry {p L m g} (hp : Pre p L m) (v : V) : SegU kernel Assumptions.all L g 9083
    (facts p L g ⟨.lse 1, v, 0⟩) (lateD p L g v).site.pc (facts p L g (lateD p L g v)) := by
  suffices h : ∃ n, Seg kernel Assumptions.all L g n 9083 (facts p L g ⟨.lse 1, v, 0⟩)
      (lateD p L g v).site.pc (facts p L g (lateD p L g v)) by
    obtain ⟨_, h⟩ := h
    exact SegU.of_seg h
  have hparams := params hp
  dsimp only [lateD, passStart, Correction.D.ite, erase, facts, live, liveAt]
  by_cases h : scmp .gt .s (Epilogue.laneW L g) (Epilogue.paramW p.batch) = true
  · simp only [h, ↓reduceIte]
    change ∃ n, Seg _ _ _ _ n _ _ 9090 (factsFrom (Flow.live 9090) _)
    seg_sym using corr_seg
  · simp only [h, ↓reduceIte]
    change ∃ n, Seg _ _ _ _ n _ _ 9089 (factsFrom (Flow.live 9089) _)
    seg_sym using corr_seg

private theorem second_span {p L m g} (hp : Pre p L m) (v : V) :
    SegU kernel Assumptions.all L g 9074
    (facts p L g ⟨.lse 0, v, 0⟩) (secondD p L g v).site.pc (facts p L g (secondD p L g v)) := by
  refine SegU.comp (second_compare v) (SegU.comp (SegU.branch _ Flow.code_9081 bra_rule
    (Epilogue.segFree (by decide))) ?_)
  unfold secondD
  cases skipRow p L g v true with
  | true => exact late_entry hp v
  | false => exact fun t ht => .inl ⟨t, .refl, ht⟩

private theorem first_span {p L m g} (hp : Pre p L m) (v : V) : SegU kernel Assumptions.all L g 9057
    (facts p L g ⟨.fdone 1 1, v, 0⟩) (firstD p L g v).site.pc (facts p L g (firstD p L g v)) := by
  refine SegU.comp (first_compare v) (SegU.comp (SegU.branch _ Flow.code_9072 bra_rule
    (Epilogue.segFree (by decide))) ?_)
  unfold firstD
  cases skipRow p L g v false with
  | true => exact second_span hp v
  | false => exact fun t ht => .inl ⟨t, .refl, ht⟩

private theorem erase_ite (q : Bool) (x y : Correction.D) :
    erase (Correction.D.ite q x y) = if q then erase x else erase y := by cases q <;> rfl

private theorem late_zero {p L g v} : (lateD p L g v).k = 0 := by
  unfold lateD passStart
  simp only [↓reduceIte]
  rw [erase_ite]
  split <;> rfl

private theorem second_zero {p L g v} : (secondD p L g v).k = 0 := by
  unfold secondD; split <;> [exact late_zero; rfl]

private theorem first_zero {p L g v} : (firstD p L g v).k = 0 := by
  unfold firstD; split <;> [exact second_zero; rfl]

private theorem stepAt_lseU {p L m g} (hp : Pre p L m) (i : Fin 2) (v : V) :
    (code p L g).StepAtU ⟨.lse i, v, 0⟩ := by
  fin_cases i
  · refine Code.scalarStoreU (dn := secondD p L g v) Flow.code_9073 rfl rfl rfl ?_
      rfl rfl (congrArg Fin.val second_zero) rfl (.inl second_zero) (second_span hp v)
    intro e
    change some (some (erase (afterLse p L g _ 0))) = _
    simp only [afterLse, erase_ite]
    rfl
  · exact Code.scalarStoreU (dn := lateD p L g v) Flow.code_9082 rfl rfl rfl (fun _ => rfl)
      rfl rfl (congrArg Fin.val late_zero) rfl (.inl late_zero) (late_entry hp v)

private theorem stepAt_fdone_lseU {p L m g} (hp : Pre p L m) (v : V) :
    (code p L g).StepAtU ⟨.fdone 1 1, v, 0⟩ := by
  refine Code.arriveU (dn := firstD p L g v) Flow.code_9056 ?_ ?_ rfl rfl
    (congrArg Fin.val first_zero) rfl (.inl first_zero) (first_span hp v)
  · change 9521 ∉ (factsFrom (liveAt (.fdone 1 1)) _).map Prod.fst
    rw [facts_keys]
    decide +kernel
  · intro e
    change some (some (erase (afterFinal p L g _))) = _
    simp only [afterFinal, erase_ite]
    rfl

private def roundLive (pc : Nat) : List Nat :=
  if pc = 8006 ∨ pc = 8464 then (Flow.live pc).filter controlReg else Flow.live pc

private theorem lift_seg {K A L g a F b G} (h : ∃ n, Seg K A L g n a F b G) :
    SegU K A L g a F b G := by
  obtain ⟨_, h⟩ := h
  exact SegU.of_seg h

private theorem stepAt_nb_enterU {p L m g} (hp : Pre p L m) (v : V) :
    (code p L g).StepAtU ⟨.nb 1, v, 0⟩ := by
  let dn := erase (enterRounds p L g ⟨.nb 1, v.scheduler, 0⟩)
  have hk : dn.k = 0 := by
    dsimp only [dn, enterRounds, Correction.D.ite]
    split <;> rfl
  refine Code.advanceU (dn := dn) Flow.code_7988 rfl (fun hf => fires_barSyncN_next hf)
    (fun _ => rfl) rfl rfl (congrArg Fin.val hk) rfl (.inl hk) (lift_seg ?_)
  have hparams := params hp
  dsimp only [dn, code, facts, enterRounds, Correction.D.ite, erase]
  by_cases h : scmpi .lt .s (blocks p L g v.scheduler) 2 = true
  · simp only [h, ↓reduceIte]
    change ∃ n, Seg _ _ _ _ n _ _ 8464 (factsFrom (roundLive 8464) _)
    seg_sym using corr_seg
  · simp only [h]
    change ∃ n, Seg _ _ _ _ n _ _ 8006 (factsFrom (roundLive 8006) _)
    seg_sym using corr_seg

private theorem stepAt_round_endU {p L m g} (hp : Pre p L m) (v : V) :
    (code p L g).StepAtU ⟨.rarr 1 1, v, 0⟩ := by
  let dn := erase (roundEnd ⟨.rarr 1 1, v.scheduler, 0⟩)
  have hk : dn.k = 0 := by
    dsimp only [dn, roundEnd, Correction.D.ite]
    split <;> rfl
  refine Code.arriveU (dn := dn) Flow.code_8443 ?_ (fun _ => rfl) rfl rfl
    (congrArg Fin.val hk) rfl (.inl hk) (lift_seg ?_)
  · change 9256 ∉ (factsFrom (liveAt (.rarr 1 1)) _).map Prod.fst
    rw [facts_keys]
    decide +kernel
  · have hparams := params hp
    dsimp only [dn, code, facts, roundEnd, Correction.D.ite, erase]
    by_cases h : scmpi .ne .b (addi v.trip 1) (-1) = true
    · simp only [h, ↓reduceIte, V.scheduler]
      change ∃ n, Seg _ _ _ _ n _ _ 8006 (factsFrom (roundLive 8006) _)
      seg_sym using corr_seg
    · simp only [h, V.scheduler]
      change ∃ n, Seg _ _ _ _ n _ _ 8464 (factsFrom (roundLive 8464) _)
      seg_sym using corr_seg

private theorem invalid {p L g d} (h : ¬ (code p L g).inv d) : (code p L g).StepAtU d :=
  ⟨fun hi => (h hi).elim, fun _ _ hi => (h hi).elim⟩

private theorem implicit_zero {p L g} (st : Fin 2) (c : Fin 8) (v : V) :
    (code p L g).StepAtU ⟨.rldw st c, v, 0⟩ := by
  have ht : loadOk (.rld st c) (.rldw st c) true = true := by
    fin_cases st
    · exact rld_table0 c
    · exact rld_table1 c
  obtain ⟨_, _, hc, _, _⟩ := load_of_ok ht
  exact ⟨fun _ => ⟨_, hc, rfl, trivial⟩, fun _ _ _ _ _ => .inl (.inl rfl)⟩

/-- Every state of the correction control machine satisfies its relaxed step obligation. -/
theorem stepAtU {p L m g} (hp : Pre p L m) (hg : g < L.threads) (d : D) :
    (code p L g).StepAtU d := by
  by_cases hsched : schedulerSite d.site = true
  · by_cases hx : d.site = .nb 1
    · obtain ⟨s, v, k⟩ := d
      cases hx
      by_cases h0 : k = 0
      · subst k
        exact stepAt_nb_enterU hp v
      · exact invalid (fun hi => hi.elim h0 id)
    · exact project_scheduler d (Correction.stepAt hp hg d.scheduler) hsched hx
  obtain ⟨s, v, k⟩ := d
  by_cases hv : k = 0 ∨ s.midOk k
  swap
  · exact invalid hv
  cases s with
  | fst st j h => exact stepAt_fstU st j h k v
  | rldw st c =>
    rcases hv with rfl | h1
    · exact implicit_zero st c v
    · change k = 1 at h1
      subst k
      exact stepAt_rldwU st c v
  | rbar st => exact (hv.elim id False.elim) ▸ stepAt_rbarU st v
  | rscale st => exact (hv.elim id False.elim) ▸ stepAt_rscaleU st v
  | rvote st => exact (hv.elim id False.elim) ▸ stepAt_rvoteU st v
  | rld st c => exact (hv.elim id False.elim) ▸ stepAt_rldU st c v
  | rst st c => exact (hv.elim id False.elim) ▸ stepAt_rstU st c v
  | rwait st => exact (hv.elim id False.elim) ▸ stepAt_rwaitU st v
  | rarr st i =>
    obtain rfl := hv.elim id False.elim
    fin_cases i
    · exact stepAt_rarr_firstU st v
    · fin_cases st
      · exact stepAt_rarr_switchU v
      · exact stepAt_round_endU hp v
  | farr0 => exact (hv.elim id False.elim) ▸ stepAt_farr0U v
  | fbar st => exact (hv.elim id False.elim) ▸ stepAt_fbarU st v
  | fsum st => exact (hv.elim id False.elim) ▸ stepAt_fsumU st v
  | fmax st => exact (hv.elim id False.elim) ▸ stepAt_fmaxU st v
  | farr st => exact (hv.elim id False.elim) ▸ stepAt_farrU st v
  | fw st i => exact (hv.elim id False.elim) ▸ stepAt_fwU st i v
  | fld st j => exact (hv.elim id False.elim) ▸ stepAt_fldU st j v
  | fwl st j => exact (hv.elim id False.elim) ▸ stepAt_fwlU st j v
  | fence st => exact (hv.elim id False.elim) ▸ stepAt_fenceU st v
  | fdone st i =>
    obtain rfl := hv.elim id False.elim
    fin_cases i
    · exact stepAt_fdone_firstU st v
    · fin_cases st
      · exact stepAt_fdone_switchU v
      · exact stepAt_fdone_lseU hp v
  | lse i => exact (hv.elim id False.elim) ▸ stepAt_lseU hp i v
  | _ => exact (hsched rfl).elim

end
end PTX.Kernels.TmlFa4Fwd.Proof.Correction.Control

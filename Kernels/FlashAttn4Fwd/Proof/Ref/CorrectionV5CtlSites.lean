-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionV5Ops
public import Lemmas.V5.Step.Combinators
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Cert.Paths7
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard8
import Kernels.FlashAttn4Fwd.Proof.Cert.Paths8
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9
import Kernels.FlashAttn4Fwd.Proof.Cert.Paths9
import Lemmas.V5.Arith
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tma
import Tactics.PccClose
import Mathlib.Tactic.FinCases
public import Kernels.FlashAttn4Fwd.Proof.Ref.ValueOpsRun

public import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionV5CtlCommon

public section

/-! # Correction warp control sites -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step

noncomputable section
set_option maxRecDepth 8192





variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-- Close a guard whose predicate is a comparison of words: compare the numbers. -/
macro "pred_close" : tactic => `(tactic| (
  simp only [Option.some.injEq, Value.pred.injEq]
  simp only [PTX.V5.Arith.truncBits_toNat, BitVec.toNat_add, BitVec.toNat_ofNat,
    BitVec.toNat_ofInt, Int.reducePow, Int.reduceMod, Int.reduceToNat, Nat.reducePow,
    Nat.reduceMod, Nat.cast_ofNat, neg32, Int.ofNat_eq_natCast]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, ne_eq, not_not, Bool.not_eq_true]
  omega))

/-- Evaluate a certified path under `asms` away from the segment sites. -/
macro "fa_run" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    (try pcc_over_init)
    repeat
      apply execPath_step
      · first | rfl | (simp only [PTX.next, setReg, PTX.skip, $ts,*]; done)
      · first
        | apply execInstr_unguarded rfl rfl
          rw [local_core (notSeg (by dsimp only; omega)) (by rfl) (by rfl)]
          pcc_local_eval_sym [$ts,*]
          done
        | apply execInstr_guarded_skip_mk
          pcc_read_eval [$ts,*]
          first | done | pred_close
        | apply execInstr_guarded_take rfl
          · pcc_read_eval [$ts,*]
            first | done | pred_close
          · rfl
          · rw [local_core (notSeg (by dsimp only; omega)) (by rfl) (by rfl)]
            pcc_local_eval_sym [$ts,*]
            done
    try rfl))

theorem land_mask (x k : Nat) : x &&& (2 ^ k - 1) = x % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod x k

/-- Close a register value the code computed: compare the bits as numbers. -/
macro "vnorm" hpre:term : tactic => `(tactic| (
  simp only [Option.some.injEq, Value.bits.injEq, b32, true_and]
  try launch_norm $hpre
  apply BitVec.eq_of_toNat_eq
  have hblk := ($hpre).block
  simp only [PTX.V5.Arith.truncBits_toNat, BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_xor,
    BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt, BitVec.toNat_ushiftRight,
    BitVec.toNat_shiftLeft, Int.reducePow, Int.reduceMod, Int.reduceToNat, Nat.reducePow,
    Nat.reduceMod, hblk, kOf, tidOf, rowOf, lnOf, warpOf, sb, neg32]
  try simp only [Nat.cast_ofNat, Int.reduceMod, Int.reduceToNat]
  try simp (disch := omega) only [Nat.mod_eq_of_lt]
  try simp only [show (3 : Nat) = 2 ^ 2 - 1 from rfl, show (127 : Nat) = 2 ^ 7 - 1 from rfl,
    land_mask]
  try omega))

/-- A firing that continues at `u` from which a certified path reaches the successor. -/
theorem lands_run {d d' : D} {e : Event} {u t' : TState} {path : List (Nat × Instr)}
    (hn : next L g d e = some (some d')) (hc : checkCodeTable kernel path)
    (hx : execPath asms L g path u = some t') (ha : AtD L g d' t') (hi : Inv L g d') :
    Step.Post (machine L g) d e u :=
  Step.Post.lands hn hc ⟨t', hx, ha, hi⟩

/-- Close the registers of a successor: every listed register by evaluation, then its value. -/
macro "regs_close" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  simp only [regsOf, entryRegs, headRegs, setupRegs, itemRegs, tripRegs, innerRegs,
    List.cons_append, List.nil_append, Fin.isValue, $ts,*]
  and_intros
  all_goals first | trivial | pcc_read_eval [sb, Function.update_apply, rWarp, rSb, rLead, rB240,
    rSk, rB256, rB192, rB272, rTot, rWork, rK, rTid, rRow, rLead144, rLead152, rPh0, rPh1, rBar0,
    rBar1, rStat, rB248, rB264, rB200, rB280, rNegN, rNclus, rNm1, rFirst, rOne0, rCtr, rOneF,
    Nat.reduceEqDiff, $ts,*]))

theorem step_setMaxReg (d : D) (hs : d.site = .setMaxReg) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard7.instr_setMaxReg_5) Cert.Shard7.code_setMaxReg_5 rfl
    (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  rw [tmpl_set_max_reg (A := asms) (L := L) (g := g) (t := t) Cert.Shard7.code_setMaxReg_5
    Cert.Shard7.code_setMaxReg_5 (by decide)] at hf
  obtain ⟨-, -, hu⟩ := hf
  cases hu
  rw [atD_over hat]
  refine Step.Post.here (d' := (⟨.bar0, i, tt, aw, a, o⟩ : D)) rfl ?_ (by inv_tac hi)
  regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.setMaxReg_5, Ref.Sites.bar_3]

theorem step_bar0 (hpre : Pre P L mem0) (hg : g < L.threads) (d : D) (hs : d.site = .bar0) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard7.instr_bar_11) Cert.Shard7.code_bar_11 rfl
    (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_async_next (by unfold Cert.Shard7.instr_bar_11; trivial) hf
  obtain rfl : i = 0 := hi.start (.inr (.inl rfl))
  rw [atD_over hat]
  refine .lands (d' := (⟨.free 0, 0, tt, aw, a, o⟩ : D)) rfl
    Cert.Paths7.path_bar_11_to_mbarArrive_14_ok ?_
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · simp only [PTX.next, regsOf, entryRegs, Site.pc, Site.sub, Ref.Sites.bar_3, Nat.reduceAdd]
    dsimp only [Cert.Paths7.path_bar_11_to_mbarArrive_14, Cert.Paths7.path_entry_321]
    have hsb : L.sharedBase < 2 ^ 18 := by
      have := hpre.sharedRange; unfold sharedBytes at this; omega
    fa_run [sb, sb_addk hsb, Int.reduceLE, Int.reduceLT, Int.reducePow, Int.reduceToNat]
    apply execPath_step rfl
    · apply execInstr_unguarded rfl rfl
      exact exec_mapa_lead (off := 144) hpre hg (notSeg (by dsimp only; omega))
        (by pcc_read_eval []) (by decide) (by pcc_read_eval [])
    fa_run []
  · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simp only [regsOf, entryRegs, headRegs]
    and_intros
    all_goals first | trivial | pcc_read_eval [sb]
    all_goals vnorm hpre
  · inv_tac hi

theorem step_sync00 (d : D) (hs : d.site = (.sync 0 .first)) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard7.instr_bar_12) Cert.Shard7.code_bar_12 rfl (fun _ _ =>
      rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_async_next (by unfold Cert.Shard7.instr_bar_12; trivial) hf
  rw [atD_over hat]
  refine lands_run (t' := ?t2) (d' := (⟨.credit 0, i, tt, aw, a, o⟩ : D)) rfl
      Cert.Paths7.path_bar_12_to_mbarArrive_16_ok ?run ?atd (by inv_tac hi)
  case run =>
    simp only [PTX.next, Site.pc, Site.sub, Ref.Sites.bar_4, Nat.reduceAdd]
    dsimp only [Cert.Paths7.path_bar_12_to_mbarArrive_16, Cert.Paths7.path_entry_326]
    fa_run []
  case atd =>
    regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.bar_4, mbarStateDest_some]

theorem step_credit0 (d : D) (hs : d.site = (.credit 0)) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard7.instr_mbarArrive_16) Cert.Shard7.code_mbarArrive_16 rfl
      (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  simp only [Cert.Shard7.instr_mbarArrive_16] at hf
  obtain rfl := fires_arrive_cont hf
  rw [atD_over hat]
  refine Step.Post.here (d' := (⟨.sync 1 .first, i, tt, aw, a, o⟩ : D)) rfl ?_ (by inv_tac hi)
  regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.mbarArrive_16, mbarStateDest_some]

theorem step_sync01 (d : D) (hs : d.site = (.sync 0 .loop)) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard7.instr_bar_14) Cert.Shard7.code_bar_14 rfl (fun _ _ =>
      rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_async_next (by unfold Cert.Shard7.instr_bar_14; trivial) hf
  rw [atD_over hat]
  refine Step.Post.here (d' := (⟨.ldA 0, i, tt, aw, a, o⟩ : D)) rfl ?_ (by inv_tac hi)
  regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.bar_6, mbarStateDest_some]

theorem step_sync11 (d : D) (hs : d.site = (.sync 1 .loop)) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard7.instr_bar_15) Cert.Shard7.code_bar_15 rfl (fun _ _ =>
      rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_async_next (by unfold Cert.Shard7.instr_bar_15; trivial) hf
  rw [atD_over hat]
  refine Step.Post.here (d' := (⟨.ldA 1, i, tt, aw, a, o⟩ : D)) rfl ?_ (by inv_tac hi)
  regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.bar_7, mbarStateDest_some]

theorem step_rwait0 (d : D) (hs : d.site = (.rwait 0)) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard7.instr_tc_51) Cert.Shard7.code_tc_51 rfl (fun _ _ =>
      rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_async_next (by unfold Cert.Shard7.instr_tc_51; trivial) hf
  rw [atD_over hat]
  refine lands_run (t' := ?t2) (d' := (⟨.oFree 0 false, i, tt, aw, a, o⟩ : D)) rfl
      Cert.Paths7.path_entry_339_ok ?run ?atd (by inv_tac hi)
  case run =>
    simp only [PTX.next, Site.pc, Site.sub, Ref.Sites.tmemWait_4, Nat.reduceAdd]
    dsimp only [Cert.Paths7.path_entry_339]
    fa_run []
  case atd =>
    regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.tmemWait_4, mbarStateDest_some]

theorem step_rwait1 (d : D) (hs : d.site = (.rwait 1)) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard8.instr_tc_68) Cert.Shard8.code_tc_68 rfl (fun _ _ =>
      rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_async_next (by unfold Cert.Shard8.instr_tc_68; trivial) hf
  rw [atD_over hat]
  refine lands_run (t' := ?t2) (d' := (⟨.oFree 1 false, i, tt, aw, a, o⟩ : D)) rfl
      Cert.Paths8.path_entry_350_ok ?run ?atd (by inv_tac hi)
  case run =>
    simp only [PTX.next, Site.pc, Site.sub, Ref.Sites.tmemWait_5, Nat.reduceAdd]
    dsimp only [Cert.Paths8.path_entry_350]
    fa_run []
  case atd =>
    regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.tmemWait_5, mbarStateDest_some]

theorem step_oFree0 (d : D) (hs : d.site = (.oFree 0 false)) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard7.instr_mbarArrive_17) Cert.Shard7.code_mbarArrive_17 rfl
      (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  simp only [Cert.Shard7.instr_mbarArrive_17] at hf
  obtain rfl := fires_arrive_cont hf
  rw [atD_over hat]
  refine Step.Post.here (d' := (⟨.credit 1, i, tt, aw, a, o⟩ : D)) rfl ?_ (by inv_tac hi)
  regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.mbarArrive_17, mbarStateDest_some]

theorem step_credit1 (d : D) (hs : d.site = (.credit 1)) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard7.instr_mbarArrive_18) Cert.Shard7.code_mbarArrive_18 rfl
      (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  simp only [Cert.Shard7.instr_mbarArrive_18] at hf
  obtain rfl := fires_arrive_cont hf
  rw [atD_over hat]
  refine Step.Post.here (d' := (⟨.sync 1 .loop, i, tt, aw, a, o⟩ : D)) rfl ?_ (by inv_tac hi)
  regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.mbarArrive_18, mbarStateDest_some]

theorem step_oFree1 (d : D) (hs : d.site = (.oFree 1 false)) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard8.instr_mbarArrive_19) Cert.Shard8.code_mbarArrive_19 rfl
      (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  simp only [Cert.Shard8.instr_mbarArrive_19] at hf
  obtain rfl := fires_arrive_cont hf
  rw [atD_over hat]
  refine Step.Post.here (d' := (⟨.credit 2, i, tt, aw, a, o⟩ : D)) rfl ?_ (by inv_tac hi)
  regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.mbarArrive_19, mbarStateDest_some]

theorem step_credit3 (d : D) (hs : d.site = (.credit 3)) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard8.instr_mbarArrive_21) Cert.Shard8.code_mbarArrive_21 rfl
      (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  simp only [Cert.Shard8.instr_mbarArrive_21] at hf
  obtain rfl := fires_arrive_cont hf
  rw [atD_over hat]
  refine Step.Post.here (d' := (⟨.sync 0 .last, i, tt, aw, a, o⟩ : D)) rfl ?_ (by inv_tac hi)
  regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.mbarArrive_21, mbarStateDest_some]

theorem step_sync02 (d : D) (hs : d.site = (.sync 0 .last)) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard8.instr_bar_16) Cert.Shard8.code_bar_16 rfl (fun _ _ =>
      rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_async_next (by unfold Cert.Shard8.instr_bar_16; trivial) hf
  rw [atD_over hat]
  refine Step.Post.here (d' := (⟨.ldL 0, i, tt, aw, a, o⟩ : D)) rfl ?_ (by inv_tac hi)
  regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.bar_8, mbarStateDest_some]

theorem step_sync12 (d : D) (hs : d.site = (.sync 1 .last)) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard8.instr_bar_17) Cert.Shard8.code_bar_17 rfl (fun _ _ =>
      rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_async_next (by unfold Cert.Shard8.instr_bar_17; trivial) hf
  rw [atD_over hat]
  refine Step.Post.here (d' := (⟨.ldL 1, i, tt, aw, a, o⟩ : D)) rfl ?_ (by inv_tac hi)
  regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.bar_9, mbarStateDest_some]

theorem step_fence0 (d : D) (hs : d.site = (.fence 0)) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard8.instr_fence_2) Cert.Shard8.code_fence_2 rfl (fun _ _ =>
      rfl) ?_
  intro t e u hat hi hf
  simp only [Cert.Shard8.instr_fence_2, fenceProxy_tmpl, Fires] at hf
  obtain ⟨-, hu⟩ := hf
  cases hu
  rw [atD_over hat]
  refine Step.Post.here (d' := (⟨.oFree 0 true, i, tt, aw, a, o⟩ : D)) rfl ?_ (by inv_tac hi)
  regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.fenceProxy_0, mbarStateDest_some]

theorem step_oFreeF0 (d : D) (hs : d.site = (.oFree 0 true)) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard8.instr_mbarArrive_23) Cert.Shard8.code_mbarArrive_23 rfl
      (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  simp only [Cert.Shard8.instr_mbarArrive_23] at hf
  obtain rfl := fires_arrive_cont hf
  rw [atD_over hat]
  refine Step.Post.here (d' := (⟨.staged 0, i, tt, aw, a, o⟩ : D)) rfl ?_ (by inv_tac hi)
  regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.mbarArrive_23, mbarStateDest_some]

theorem step_staged0 (d : D) (hs : d.site = (.staged 0)) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard8.instr_mbarArrive_24) Cert.Shard8.code_mbarArrive_24 rfl
      (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  simp only [Cert.Shard8.instr_mbarArrive_24] at hf
  obtain rfl := fires_arrive_cont hf
  rw [atD_over hat]
  refine Step.Post.here (d' := (⟨.sync 1 .last, i, tt, aw, a, o⟩ : D)) rfl ?_ (by inv_tac hi)
  regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.mbarArrive_24, mbarStateDest_some]

theorem step_fence1 (d : D) (hs : d.site = (.fence 1)) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard9.instr_fence_3) Cert.Shard9.code_fence_3 rfl (fun _ _ =>
      rfl) ?_
  intro t e u hat hi hf
  simp only [Cert.Shard9.instr_fence_3, fenceProxy_tmpl, Fires] at hf
  obtain ⟨-, hu⟩ := hf
  cases hu
  rw [atD_over hat]
  refine Step.Post.here (d' := (⟨.oFree 1 true, i, tt, aw, a, o⟩ : D)) rfl ?_ (by inv_tac hi)
  regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.fenceProxy_1, mbarStateDest_some]

theorem step_oFreeF1 (d : D) (hs : d.site = (.oFree 1 true)) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard9.instr_mbarArrive_26) Cert.Shard9.code_mbarArrive_26 rfl
      (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  simp only [Cert.Shard9.instr_mbarArrive_26] at hf
  obtain rfl := fires_arrive_cont hf
  rw [atD_over hat]
  refine Step.Post.here (d' := (⟨.staged 1, i, tt, aw, a, o⟩ : D)) rfl ?_ (by inv_tac hi)
  regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.mbarArrive_26, mbarStateDest_some]

theorem step_barEnd (d : D) (hs : d.site = (.barEnd)) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard9.instr_bar_18) Cert.Shard9.code_bar_18 rfl (fun _ _ =>
      rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_async_next (by unfold Cert.Shard9.instr_bar_18; trivial) hf
  rw [atD_over hat]
  refine Step.Post.here (d' := (⟨.exit, i, tt, aw, a, o⟩ : D)) rfl ?_ (by inv_tac hi)
  regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.barArrive_4, mbarStateDest_some]

theorem step_oWait0 (d : D) (hs : d.site = (.oWait 0)) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard8.instr_mbarWait_36) Cert.Shard8.code_mbarWait_36 rfl
      (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  simp only [Cert.Shard8.instr_mbarWait_36] at hf
  obtain ⟨m, q, ok, acq, sc, rfl, rfl⟩ := fires_wait_cont hf
  rw [atD_over hat]
  cases ok
  · refine lands_run (t' := ?tf) (d' := (⟨.oWait 0, i, tt, aw, a, o⟩ : D)) rfl
      (Step.checkCodeTable_append Cert.Paths8.path_entry_354_ok Cert.Paths8.path_entry_355_ok)
      ?runf ?atdf
      (by inv_tac hi)
    case runf =>
      simp only [PTX.next, PTX.setReg, Site.pc, Site.sub, Ref.Sites.mbarWait_36, Nat.reduceAdd]
      dsimp only [Cert.Paths8.path_entry_354, Cert.Paths8.path_entry_355, List.cons_append,
          List.nil_append]
      fa_run []
    case atdf =>
      regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.mbarWait_36]
  · refine lands_run (t' := ?t2) (d' := (⟨.fWait 0, i, tt, aw, a, o⟩ : D)) rfl
      Cert.Paths8.path_entry_354_ok ?run ?atd
      (by inv_tac hi)
    case run =>
      simp only [PTX.next, PTX.setReg, Site.pc, Site.sub, Ref.Sites.mbarWait_36, Nat.reduceAdd]
      dsimp only [Cert.Paths8.path_entry_354, Cert.Paths8.path_entry_355, List.cons_append,
          List.nil_append]
      fa_run []
    case atd =>
      regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.mbarWait_36]

theorem step_oWait1 (d : D) (hs : d.site = (.oWait 1)) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard8.instr_mbarWait_38) Cert.Shard8.code_mbarWait_38 rfl
      (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  simp only [Cert.Shard8.instr_mbarWait_38] at hf
  obtain ⟨m, q, ok, acq, sc, rfl, rfl⟩ := fires_wait_cont hf
  rw [atD_over hat]
  cases ok
  · refine lands_run (t' := ?tf) (d' := (⟨.oWait 1, i, tt, aw, a, o⟩ : D)) rfl
      (Step.checkCodeTable_append Cert.Paths8.path_entry_368_ok Cert.Paths8.path_entry_369_ok)
      ?runf ?atdf
      (by inv_tac hi)
    case runf =>
      simp only [PTX.next, PTX.setReg, Site.pc, Site.sub, Ref.Sites.mbarWait_38, Nat.reduceAdd]
      dsimp only [Cert.Paths8.path_entry_369, Cert.Paths8.path_entry_368, List.cons_append,
          List.nil_append]
      fa_run []
    case atdf =>
      regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.mbarWait_38]
  · refine lands_run (t' := ?t2) (d' := (⟨.fWait 1, i, tt, aw, a, o⟩ : D)) rfl
      Cert.Paths8.path_entry_368_ok ?run ?atd
      (by inv_tac hi)
    case run =>
      simp only [PTX.next, PTX.setReg, Site.pc, Site.sub, Ref.Sites.mbarWait_38, Nat.reduceAdd]
      dsimp only [Cert.Paths8.path_entry_369, Cert.Paths8.path_entry_368, List.cons_append,
          List.nil_append]
      fa_run []
    case atd =>
      regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.mbarWait_38]

theorem step_tailWait (d : D) (hs : d.site = (.tailWait)) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard9.instr_mbarWait_40) Cert.Shard9.code_mbarWait_40 rfl
      (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  simp only [Cert.Shard9.instr_mbarWait_40] at hf
  obtain ⟨m, q, ok, acq, sc, rfl, rfl⟩ := fires_wait_cont hf
  rw [atD_over hat]
  cases ok
  · refine lands_run (t' := ?tf) (d' := (⟨.tailWait, i, tt, aw, a, o⟩ : D)) rfl
      (Step.checkCodeTable_append Cert.Paths9.path_entry_382_ok Cert.Paths9.path_entry_383_ok)
      ?runf ?atdf
      (by inv_tac hi)
    case runf =>
      simp only [PTX.next, PTX.setReg, Site.pc, Site.sub, Ref.Sites.mbarWait_40, Nat.reduceAdd]
      dsimp only [Cert.Paths9.path_entry_382, Cert.Paths9.path_entry_383, List.cons_append,
          List.nil_append]
      fa_run []
    case atdf =>
      regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.mbarWait_40]
  · refine lands_run (t' := ?t2) (d' := (⟨.barEnd, i, tt, aw, a, o⟩ : D)) rfl
      Cert.Paths9.path_entry_382_ok ?run ?atd
      (by inv_tac hi)
    case run =>
      simp only [PTX.next, PTX.setReg, Site.pc, Site.sub, Ref.Sites.mbarWait_40, Nat.reduceAdd]
      dsimp only [Cert.Paths9.path_entry_382, Cert.Paths9.path_entry_383, List.cons_append,
          List.nil_append]
      fa_run []
    case atd =>
      regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.mbarWait_40]

theorem step_exit (d : D) (hs : d.site = .exit) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  exact stepAt_exit (ins := Cert.Shard9.instr_exit_0) Cert.Shard9.code_exit_0 (.inl rfl)
    (fun _ _ => rfl)

theorem step_free0 (hpre : Pre P L mem0) (hg : g < L.threads) (d : D) (hs : d.site = .free 0) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard7.instr_mbarArrive_14) Cert.Shard7.code_mbarArrive_14
    rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  simp only [Cert.Shard7.instr_mbarArrive_14] at hf
  obtain rfl := fires_arrive_cont hf
  obtain rfl : i = 0 := hi.start (.inr (.inr ⟨0, rfl⟩))
  rw [atD_over hat]
  have hsb : L.sharedBase < 2 ^ 18 := by
    have := hpre.sharedRange; unfold sharedBytes at this; omega
  refine lands_run (t' := ?t2) (d' := (⟨.free 1, 0, tt, aw, a, o⟩ : D)) rfl
    Cert.Paths7.path_mbarArrive_14_to_mbarArrive_15_ok ?run ?atd (by inv_tac hi)
  case run =>
    simp only [PTX.next, Site.pc, Site.sub, Ref.Sites.mbarArrive_14, mbarStateDest_none,
      Nat.reduceAdd]
    dsimp only [Cert.Paths7.path_mbarArrive_14_to_mbarArrive_15, Cert.Paths7.path_entry_322]
    fa_run [sb, sb_addk hsb, Int.reduceLE, Int.reduceLT, Int.reducePow, Int.reduceToNat]
    apply execPath_step rfl
    · apply execInstr_unguarded rfl rfl
      exact exec_mapa_lead (off := 152) hpre hg (notSeg (by dsimp only; omega))
        (by pcc_read_eval [sb, sb_addk hsb, Int.reduceLE, Int.reduceLT, Int.reducePow,
          Int.reduceToNat]) (by decide) (by pcc_read_eval [])
    fa_run []
  case atd =>
    regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.mbarArrive_14]

theorem step_sync10 (hpre : Pre P L mem0) (d : D) (hs : d.site = .sync 1 .first) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard7.instr_bar_13) Cert.Shard7.code_bar_13 rfl
    (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_async_next (by unfold Cert.Shard7.instr_bar_13; trivial) hf
  rw [atD_over hat]
  by_cases hn : trips L ≤ 1
  · refine lands_run (t' := ?t2) (d' := (⟨.credit 3, i, tt, aw, a, o⟩ : D))
      (by simp [next, hn]) (Step.checkCodeTable_append Cert.Paths7.path_entry_327_ok
        Cert.Paths8.path_entry_352_ok) ?run ?atd (by inv_tac hi)
    case run =>
      simp only [PTX.next, Site.pc, Site.sub, Ref.Sites.bar_5, Nat.reduceAdd]
      dsimp only [Cert.Paths7.path_entry_327, Cert.Paths8.path_entry_352, List.cons_append,
        List.nil_append]
      fa_run [regsOf, setupRegs, itemRegs, innerRegs, List.cons_append, List.nil_append, hn]
    case atd =>
      regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.bar_5]
  · refine lands_run (t' := ?tf) (d' := (⟨.sync 0 .loop, i, 0, aw, a, o⟩ : D))
      (by simp [next, hn]) (Step.checkCodeTable_append Cert.Paths7.path_entry_327_ok
        Cert.Paths7.path_entry_328_ok) ?runf ?atdf ?invf
    case runf =>
      simp only [PTX.next, Site.pc, Site.sub, Ref.Sites.bar_5, Nat.reduceAdd]
      dsimp only [Cert.Paths7.path_entry_327, Cert.Paths7.path_entry_328, List.cons_append,
        List.nil_append]
      fa_run [regsOf, setupRegs, itemRegs, innerRegs, List.cons_append, List.nil_append, hn]
    case atdf =>
      regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.bar_5]
      all_goals vnorm hpre
    case invf =>
      obtain ⟨h1, -, -, -, -⟩ := hi
      exact ⟨h1, by simp [Site.inItem], by simp, fun _ => show 0 + 1 < trips L by omega,
        by simp [Site.rescale]⟩

theorem trips_lt (hpre : Pre P L mem0) : trips L ≤ 16777216 := by
  have h : P.sk < 2147483648 := hpre.skRange
  rw [trips, skOf_eq hpre]
  omega

theorem trips_pos (hpre : Pre P L mem0) : 0 < trips L := by
  have h := hpre.skPos
  rw [trips, skOf_eq hpre]
  omega

/-- The loop test after a trip: the incremented counter is `-1` exactly after the last trip. -/
theorem ctr_pred {n t : Nat} (h1 : t + 1 < n) (hn : n ≤ 16777216) :
    decide (((truncBits 32 (truncBits 32 (BitVec.ofNat 64 ((neg32 n + t) % 2 ^ 32)) +
        truncBits 32 (BitVec.ofInt 64 1))).toNat : Int) ≠
      ((truncBits 32 (BitVec.ofInt 64 (-1))).toNat : Int)) = decide (t + 2 < n) := by
  have hm : (truncBits 32 (BitVec.ofInt 64 (-1))).toNat = 4294967295 := by decide
  rw [hm]
  simp only [PTX.V5.Arith.truncBits_toNat, BitVec.toNat_add, BitVec.toNat_ofNat, neg32]
  have : (truncBits 32 (BitVec.ofInt 64 1)).toNat = 1 := by decide
  rw [PTX.V5.Arith.truncBits_toNat] at this
  rw [this]
  apply decide_eq_decide.mpr
  constructor
  · intro h; omega
  · intro h; omega

theorem step_credit2 (hpre : Pre P L mem0) (d : D) (hs : d.site = .credit 2) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard8.instr_mbarArrive_20) Cert.Shard8.code_mbarArrive_20
    rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  simp only [Cert.Shard8.instr_mbarArrive_20] at hf
  obtain rfl := fires_arrive_cont hf
  rw [atD_over hat]
  have htr : tt + 1 < trips L := hi.trip rfl
  have hn := trips_lt hpre
  by_cases hlt : tt + 2 < trips L
  · refine lands_run (t' := ?t2) (d' := (⟨.sync 0 .loop, i, tt + 1, aw, a, o⟩ : D))
      (by simp [next, afterTrip, hlt]) Cert.Paths8.path_entry_351_ok ?run ?atd ?inv
    case run =>
      simp only [PTX.next, Site.pc, Site.sub, Ref.Sites.mbarArrive_20, Nat.reduceAdd,
        mbarStateDest_some]
      dsimp only [Cert.Paths8.path_entry_351]
      fa_run [regsOf, setupRegs, itemRegs, innerRegs, tripRegs, List.cons_append,
        List.nil_append, Function.update_apply, Int.ofNat_eq_natCast, hlt]
    case atd =>
      regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.mbarArrive_20]
      all_goals vnorm hpre
    case inv =>
      obtain ⟨h1, -, -, -, -⟩ := hi
      exact ⟨h1, by simp [Site.inItem], by simp, fun _ => show tt + 1 + 1 < trips L by omega,
        by simp [Site.rescale]⟩
  · refine lands_run (t' := ?tf) (d' := (⟨.credit 3, i, tt, aw, a, o⟩ : D))
      (by simp [next, afterTrip, hlt]) (Step.checkCodeTable_append Cert.Paths8.path_entry_351_ok
        Cert.Paths8.path_entry_352_ok) ?runf ?atdf (by inv_tac hi)
    case runf =>
      simp only [PTX.next, Site.pc, Site.sub, Ref.Sites.mbarArrive_20, Nat.reduceAdd,
        mbarStateDest_some]
      dsimp only [Cert.Paths8.path_entry_351, Cert.Paths8.path_entry_352, List.cons_append,
        List.nil_append]
      fa_run [regsOf, setupRegs, itemRegs, innerRegs, tripRegs, List.cons_append,
        List.nil_append, Function.update_apply, Int.ofNat_eq_natCast, hlt]
    case atdf =>
      regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.mbarArrive_20]

end

end PTX.Kernels.FlashAttn4Fwd.Proof.Correction

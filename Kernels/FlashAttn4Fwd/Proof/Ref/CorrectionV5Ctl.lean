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

public section

/-! # The correction warps' steps: the control sites, the rescale and the final chunks -/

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

/-- The invariant of a successor whose item, trip and word are the state's or follow from it. -/
macro "inv_tac" hi:term : tactic => `(tactic| (
  obtain ⟨_, _, _, _, _⟩ := $hi
  constructor <;> simp_all [Site.inItem, Site.inTrip, Site.rescale]))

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
/-! ## The rescale chunks -/

section
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-! ### Register files -/

theorem rs_holds_iff {R : Nat → Option Value} {l : List (Nat × Value)} :
    Holds R l ↔ ∀ p ∈ l, R p.1 = some p.2 := by
  induction l with
  | nil => simp [Holds]
  | cons p l ih =>
    obtain ⟨r, v⟩ := p
    simp [Holds, ih]

theorem rs_setRegs_skel (t : TState) : ∀ (ds : List Nat) (vs : List Value),
    (setRegs t ds vs).pc = t.pc ∧ (setRegs t ds vs).sub = t.sub ∧
      (setRegs t ds vs).acc = t.acc ∧ (setRegs t ds vs).fault = t.fault
  | [], _ => ⟨rfl, rfl, rfl, rfl⟩
  | _ :: _, [] => ⟨rfl, rfl, rfl, rfl⟩
  | d :: ds, v :: vs => rs_setRegs_skel (setReg t d v) ds vs

theorem rs_setRegs_other (t : TState) {r : Nat} : ∀ (ds : List Nat) (vs : List Value),
    r ∉ ds → (setRegs t ds vs).regs r = t.regs r
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | d :: ds, v :: vs, h => by
    simp only [List.mem_cons, not_or] at h
    rw [setRegs, rs_setRegs_other _ ds vs h.2]
    simp [setReg, Function.update, h.1]

theorem rs_setRegs_get (t : TState) : ∀ (ds : List Nat) (vs : List Value), ds.Nodup →
    ∀ i (h : i < ds.length) (h' : i < vs.length), (setRegs t ds vs).regs ds[i] = some vs[i]
  | [], _, _, i, h, _ => absurd h (by simp)
  | _ :: _, [], _, _, _, h' => absurd h' (by simp)
  | d :: ds, v :: vs, hn, i, h, h' => by
    simp only [List.nodup_cons] at hn
    rw [setRegs]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      rw [rs_setRegs_other _ ds vs hn.1]
      simp [setReg]
    | succ i =>
      simp only [List.getElem_cons_succ]
      exact rs_setRegs_get _ ds vs hn.2 i (by simp at h; omega) (by simp at h'; omega)

/-! ### The chunks of the code -/

/-- The first pack destination of chunk `j` of stage `st`. -/
@[expose] def rs_P (st : Fin 2) (j : Fin 8) : Nat :=
  [4806, 4823, 4839, 4855, 4871, 4887, 4903, 4919, 4936, 4953, 4969, 4985, 5001, 5017, 5033,
    5049].getD (8 * st.val + j.val) 0

/-- The first destination of the load of chunk `j` of stage `st`. -/
@[expose] def rs_base (st : Fin 2) (j : Fin 8) : Nat :=
  [2735, 2767, 2799, 2831, 2863, 2895, 2927, 2959, 2993, 3025, 3057, 3089, 3121, 3153, 3185,
    3217].getD (8 * st.val + j.val) 0

/-! ### The code of the chunks -/

/-- A register operand of a load is its destination or its address. -/
theorem rs_regAt_tcLd {pc ta p : Nat} {ds : List Nat} {sh : TcShape} {red : Option TcLdRed}
    (h : kernel.code[pc]? = some ⟨none, .tcLd ds ta sh red⟩) :
    regAt pc p = (ds ++ [ta]).getD p 0 := by
  unfold regAt
  rw [h]
  rfl

/-- The registers of a rescale load's state (`regsOf`). -/
@[expose] def rs_keys (st : Fin 2) (j : Fin 8) : List Nat :=
  [rB240, rB256, rB192, rB272, rTot, rLead144, rLead152, rBar0, rBar1, rStat, rB248, rB264,
    rB200, rB280, rNegN, rNclus, rNm1, rTm 0 0, rTm 0 1, rTm 0 2, rTm 0 3, rTm 0 4, rTm 0 5,
    rTm 0 6, rTm 0 7, rTm 1 0, rTm 1 1, rTm 1 2, rTm 1 3, rTm 1 4, rTm 1 5, rTm 1 6, rTm 1 7,
    rStg 0 0, rStg 0 1, rStg 0 2, rStg 0 3, rStg 0 4, rStg 0 5, rStg 0 6, rStg 0 7, rStg 1 0,
    rStg 1 1, rStg 1 2, rStg 1 3, rStg 1 4, rStg 1 5, rStg 1 6, rStg 1 7, rWork, rPh0, rPh1,
    rCtr, rAl st] ++ (if j.val = 0 then [] else [rCp st])

theorem rs_keys_eq (st : Fin 2) (j : Fin 8) (i tt : Nat) (aw : Value) (a : ℝ)
    (o : List Value) : (regsOf L g ⟨.rld st j, i, tt, aw, a, o⟩).map Prod.fst = rs_keys st j := by
  simp only [regsOf, setupRegs, itemRegs, innerRegs, tripRegs, rs_keys,
    List.map_cons, List.cons_append, List.nil_append]
  split <;> rfl

theorem rs_code_rld (st : Fin 2) (j : Fin 8) : ∃ ds : List Nat, ds.length = 16 ∧ ds.Nodup ∧
    (∀ r ∈ rs_keys st j, r ∉ ds) ∧ (∀ p : Fin 16, ds.getD p.val 0 = rs_base st j + p.val) ∧
    kernel.code[(Site.rld st j).pc]? = some ⟨none, .tcLd ds (rTm st j) .s32x32b none⟩ := by
  fin_cases st <;> fin_cases j
  · exact ⟨_, rfl, by decide, by decide, by decide, Cert.Shard7.code_tc_35⟩
  · exact ⟨_, rfl, by decide, by decide, by decide, Cert.Shard7.code_tc_37⟩
  · exact ⟨_, rfl, by decide, by decide, by decide, Cert.Shard7.code_tc_39⟩
  · exact ⟨_, rfl, by decide, by decide, by decide, Cert.Shard7.code_tc_41⟩
  · exact ⟨_, rfl, by decide, by decide, by decide, Cert.Shard7.code_tc_43⟩
  · exact ⟨_, rfl, by decide, by decide, by decide, Cert.Shard7.code_tc_45⟩
  · exact ⟨_, rfl, by decide, by decide, by decide, Cert.Shard7.code_tc_47⟩
  · exact ⟨_, rfl, by decide, by decide, by decide, Cert.Shard7.code_tc_49⟩
  · exact ⟨_, rfl, by decide, by decide, by decide, Cert.Shard7.code_tc_52⟩
  · exact ⟨_, rfl, by decide, by decide, by decide, Cert.Shard8.code_tc_54⟩
  · exact ⟨_, rfl, by decide, by decide, by decide, Cert.Shard8.code_tc_56⟩
  · exact ⟨_, rfl, by decide, by decide, by decide, Cert.Shard8.code_tc_58⟩
  · exact ⟨_, rfl, by decide, by decide, by decide, Cert.Shard8.code_tc_60⟩
  · exact ⟨_, rfl, by decide, by decide, by decide, Cert.Shard8.code_tc_62⟩
  · exact ⟨_, rfl, by decide, by decide, by decide, Cert.Shard8.code_tc_64⟩
  · exact ⟨_, rfl, by decide, by decide, by decide, Cert.Shard8.code_tc_66⟩

theorem rs_code_rst (st : Fin 2) (j : Fin 8) : ∃ ss, (∀ q : Fin 8, ∀ h : Fin 2,
      (opndRegs ss).getD (2 * q.val + h.val) 0 = rs_base st j + 16 + 2 * (7 - q.val) + h.val) ∧
    kernel.code[(Site.rst st j).pc]? = some ⟨none, .tcSt (rTm st j) ss .s32x32b⟩ := by
  fin_cases st <;> fin_cases j
  · exact ⟨_, by decide, Cert.Shard7.code_tc_36⟩
  · exact ⟨_, by decide, Cert.Shard7.code_tc_38⟩
  · exact ⟨_, by decide, Cert.Shard7.code_tc_40⟩
  · exact ⟨_, by decide, Cert.Shard7.code_tc_42⟩
  · exact ⟨_, by decide, Cert.Shard7.code_tc_44⟩
  · exact ⟨_, by decide, Cert.Shard7.code_tc_46⟩
  · exact ⟨_, by decide, Cert.Shard7.code_tc_48⟩
  · exact ⟨_, by decide, Cert.Shard7.code_tc_50⟩
  · exact ⟨_, by decide, Cert.Shard8.code_tc_53⟩
  · exact ⟨_, by decide, Cert.Shard8.code_tc_55⟩
  · exact ⟨_, by decide, Cert.Shard8.code_tc_57⟩
  · exact ⟨_, by decide, Cert.Shard8.code_tc_59⟩
  · exact ⟨_, by decide, Cert.Shard8.code_tc_61⟩
  · exact ⟨_, by decide, Cert.Shard8.code_tc_63⟩
  · exact ⟨_, by decide, Cert.Shard8.code_tc_65⟩
  · exact ⟨_, by decide, Cert.Shard8.code_tc_67⟩

set_option maxRecDepth 100000 in
theorem rs_tcLdWait (st : Fin 2) (j : Fin 8) :
    asms.any (·.tcLdWait (Site.rld st j).pc) = true := by
  apply List.any_eq_true.mpr ⟨Assumptions.tcLd, by simp [asms, Assumptions.all], ?_⟩
  fin_cases st <;> fin_cases j <;> decide +kernel

theorem rs_tcStWaitLd (pc : Nat) : asms.any (·.tcStWaitLd pc) = false := by
  simp [asms, Assumptions.all, Assumptions.idealArith, Assumptions.clusterMbar,
    Assumptions.approx, Assumptions.swExp2, Assumptions.peerBit, Assumptions.tcLd,
    Assumptions.commitOrder, Assumptions.pollAgree, Assumption.idealReal,
    Assumption.clusterScopeMbarAt, Assumption.approxExact, Assumption.segmentExact,
    Assumption.pairEvenAt, Assumption.tcLdDataflowAt, Assumption.commitOrderAt,
    Assumption.pollAgreeAt]

theorem rs_tm_mem (st : Fin 2) (j : Fin 8) (i tt : Nat) (aw : Value) (a : ℝ) (o : List Value) :
    (rTm st j, b32 (tmem L g (256 + 128 * st.val + 16 * j.val))) ∈
      regsOf L g ⟨.rld st j, i, tt, aw, a, o⟩ := by
  simp only [regsOf, setupRegs, List.cons_append, List.mem_cons]
  fin_cases st <;> fin_cases j <;> simp

theorem rs_tmem_lt (st : Fin 2) (j : Fin 8) :
    tmem L g (256 + 128 * st.val + 16 * j.val) < 2 ^ 32 := by
  have : kOf L g < 4 := Nat.mod_lt _ (by decide)
  have := st.isLt
  have := j.isLt
  simp only [tmem]
  omega

/-- **A rescale load**: the sixteen words of the chunk, then its implicit wait. -/
theorem step_rld (st : Fin 2) (j : Fin 8) (d : D) (hs : d.site = .rld st j) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  obtain ⟨ds, hlen, hnd, hdis, -, hcode⟩ := rs_code_rld st j
  refine stepAt_tcLdLoad hcode (fun _ _ => rfl) (fun _ h => by cases h) ?_ ?_
  · intro t hat _
    refine ⟨by rw [atD_pc hat]; exact rs_tcLdWait st j, atD_sub hat, _,
      (rs_holds_iff.mp hat.2.2.2.2 _ (rs_tm_mem st j i tt aw a o)), rs_tmem_lt st j⟩
  · intro t a' vals hat hi _ hl
    refine Post.here (d' := (⟨.rldW st j, i, tt, aw, a, vals⟩ : D)) rfl ?_ (by inv_tac hi)
    obtain ⟨hpc, -, hacc, hfl, hR⟩ := hat
    obtain ⟨-, -, hacc', hfl'⟩ := rs_setRegs_skel (PTX.next t) ds vals
    refine ⟨hpc, rfl, hacc'.trans hacc, hfl'.trans hfl, rs_holds_iff.mpr ?_⟩
    intro p hp
    simp only [regsOf, innerRegs, List.mem_append, List.append_assoc] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals first
      | (obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp
         have hq := q.isLt
         have hr : rLd st j q = ds[q.val]'(by omega) := by
           rw [rLd, rs_regAt_tcLd hcode, List.getD_eq_getElem?_getD,
             List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
           rfl
         show (setRegs (PTX.next t) ds vals).regs (rLd st j q) = _
         rw [hr, rs_setRegs_get _ ds vals hnd _ _ (by omega), List.getD_eq_getElem?_getD,
           List.getElem?_eq_getElem (by omega)]
         rfl)
      | (have hm : p ∈ regsOf L g ⟨.rld st j, i, tt, aw, a, o⟩ := by
           simp only [regsOf, innerRegs, List.mem_append, List.append_assoc]
           tauto
         have hk : p.1 ∉ ds := hdis _ (by
           rw [← rs_keys_eq (L := L) (g := g) st j i tt aw a o]
           exact List.mem_map_of_mem hm)
         show (setRegs (PTX.next t) ds vals).regs p.1 = _
         rw [rs_setRegs_other _ ds vals hk]
         exact rs_holds_iff.mp hR _ hm)

theorem rs_pc_rst_rld (st : Fin 2) (j : Fin 8) (h : j.val + 1 < 8) :
    (Site.rst st j).pc + 1 = (Site.rld st ⟨j.val + 1, h⟩).pc := by
  fin_cases st <;> fin_cases j <;> first | rfl | (simp at h)

theorem rs_pc_rst_rwait (st : Fin 2) : (Site.rst st 7).pc + 1 = (Site.rwait st).pc := by
  fin_cases st <;> rfl

/-- **A rescale store**: the products to the chunk's columns, then the next chunk's load or
the wait for the stores. -/
theorem step_rst (st : Fin 2) (j : Fin 8) (d : D) (hs : d.site = .rst st j) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  obtain ⟨ss, -, hcode⟩ := rs_code_rst st j
  by_cases hj : j.val + 1 < 8
  · refine stepAt_tcSt (d' := (⟨.rld st ⟨j.val + 1, hj⟩, i, tt, aw, a, o⟩ : D)) hcode
      (fun _ _ => rfl) checkCodeTable_nil (fun _ _ => rs_tcStWaitLd _) ?_
    intro t e hat hi _
    refine ⟨by simp [machine, next, hj], PTX.next t, rfl, ?_, by inv_tac hi⟩
    obtain ⟨hpc, hsub, hacc, hfl, hR⟩ := hat
    refine ⟨by simp only [PTX.next]; rw [hpc]; exact rs_pc_rst_rld st j hj, hsub, hacc, hfl,
      rs_holds_iff.mpr fun p hp => rs_holds_iff.mp hR p ?_⟩
    simp only [regsOf, innerRegs, List.mem_append, List.append_assoc, List.cons_append,
      List.mem_cons, Nat.add_one_ne_zero, ↓reduceIte, List.nil_append] at hp ⊢
    tauto
  · obtain rfl : j = 7 := Fin.ext (by have := j.isLt; show j.val = 7; omega)
    refine stepAt_tcSt (d' := (⟨.rwait st, i, tt, aw, a, o⟩ : D)) hcode
      (fun _ _ => rfl) checkCodeTable_nil (fun _ _ => rs_tcStWaitLd _) ?_
    intro t e hat hi _
    refine ⟨by simp [machine, next], PTX.next t, rfl, ?_, by inv_tac hi⟩
    obtain ⟨hpc, hsub, hacc, hfl, hR⟩ := hat
    refine ⟨by simp only [PTX.next]; rw [hpc]; exact rs_pc_rst_rwait st, hsub, hacc, hfl,
      rs_holds_iff.mpr fun p hp => rs_holds_iff.mp hR p ?_⟩
    simp only [regsOf, innerRegs, List.mem_append, List.append_assoc] at hp ⊢
    tauto

/-! ### The products of a chunk -/

/-- `mul.rn.f32x2 d, a, b`. -/
abbrev rs_mulOp (d a b : Nat) : Op :=
  .float { mul2I with dsts := [some d], srcs := [.reg a, .reg b] }

/-- The packed product as an item of a run. -/
@[expose] def rs_mul (d a b : Nat) : XItem :=
  .fn (rs_mulOp d a b) d [a, b] fun vs => mulE (vs.getD 0 (b32 0)) (vs.getD 1 (b32 0))

macro "rs_core_float" : tactic => `(tactic|
  simp [execLocal, Op.rule, FloatInstr.rule, execFloat, boolCombine, coreFloat,
    FloatFmt.bytes, floatLane, readValue, readReg, bind, Except.bind, Except.map, pure,
    Except.pure, throw, throwThe, MonadExceptOf.throw, *])

theorem rs_execLocal_mul2 {t : TState} {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    execLocal L g t (rs_mulOp d a b) =
      (coreFloat mul2I [va, vb]).map fun v => PTX.next (setReg t d v) := by
  have hl : FloatInstr.lane { mul2I with dsts := [some d], srcs := [.reg a, .reg b] } =
      FloatInstr.lane mul2I := rfl
  have h2 : List.range 2 = [0, 1] := rfl
  cases hxa : classify .f32 (splitValue 64 va).1 with
  | error e => rs_core_float
  | ok xa =>
  cases hxb : classify .f32 (splitValue 64 vb).1 with
  | error e => rs_core_float
  | ok xb =>
  cases hl0 : FloatInstr.lane mul2I [xa, xb] with
  | none => rs_core_float
  | some o =>
  cases hya : classify .f32 (splitValue 64 va).2 with
  | error e => rs_core_float
  | ok ya =>
  cases hyb : classify .f32 (splitValue 64 vb).2 with
  | error e => rs_core_float
  | ok yb =>
  cases hl1 : FloatInstr.lane mul2I [ya, yb] with
  | none => rs_core_float
  | some o' => cases o <;> cases o' <;> rs_core_float

theorem rs_segFree {pc : Nat} (h : 3700 ≤ pc) : SegFreePc asms pc :=
  fun a ha L g t hpc => asms_plain.noSeg a ha L g t (hpc ▸ notSeg h)

/-- **The local step of `mul.rn.f32x2`** writes `mulE` of its sources' values. -/
theorem rs_mul_rule {t : TState} (hpc : 3700 ≤ t.pc) (d a b : Nat) :
    (rs_mul d a b).Rule asms L g t := by
  intro W hW
  have ha := hW a (by simp)
  have hb := hW b (by simp)
  have hf : Assumption.FloatForm.ofOp (rs_mulOp d a b) = some .mulF32x2 := by
    simp [Assumption.FloatForm.ofOp]
  rw [local_ideal (notSeg hpc) hf (by simp) (by simp [Assumption.ApproxForm.ofOp]),
    execIdeal_mul2 rfl rfl rfl rfl ha hb, rs_execLocal_mul2 ha hb]
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, mulE,
    PTX.V5.Step.idealOr]
  cases idealPair Assumption.mulEReal (W a) (W b) <;> rfl

theorem rs_plain_rule {t : TState} {op : Op} (h : PlainOp op) :
    ∀ a ∈ asms, a.localRule L g t op = none :=
  fun a ha => asms_plain.noPlainLocal a ha L g t op h

/-- The items of a chunk's run: the packs, the multiplications and the unpacks. -/
inductive RsKind : XItem → Prop
  | pack (d a b : Nat) : RsKind (.base (.pack d a b))
  | unpack (lo hi a : Nat) : RsKind (.base (.unpack lo hi a))
  | mul (d a b : Nat) : RsKind (rs_mul d a b)

theorem rs_xrules : ∀ (pc : Nat) (items : List XItem), 3700 ≤ pc → (∀ it ∈ items, RsKind it) →
    XRules asms L g pc items
  | _, [], _, _ => trivial
  | pc, it :: its, hpc, hk => by
    refine ⟨⟨rs_segFree hpc, fun s hs => ?_⟩, rs_xrules (pc + 1) its (by omega)
      fun it h => hk it (List.mem_cons_of_mem _ h)⟩
    rcases hk it List.mem_cons_self with ⟨d, a, b⟩ | ⟨lo, hi, a⟩ | ⟨d, a, b⟩
    · exact rs_plain_rule ⟨rfl, rfl⟩
    · exact rs_plain_rule ⟨rfl, rfl⟩
    · exact rs_mul_rule (hs ▸ hpc) d a b

/-! ### Runs of independent items -/

theorem rs_xFinal_append : ∀ (l₁ l₂ : List XItem) (V : Nat → Value),
    xFinal V (l₁ ++ l₂) = xFinal (xFinal V l₁) l₂
  | [], _, _ => rfl
  | it :: l₁, l₂, V => rs_xFinal_append l₁ l₂ (it.upd V)

theorem rs_xCond_append : ∀ (l₁ l₂ : List XItem) (V : Nat → Value),
    xCond V (l₁ ++ l₂) ↔ xCond V l₁ ∧ xCond (xFinal V l₁) l₂
  | [], _, _ => by simp [xCond, xFinal]
  | it :: l₁, l₂, V => by
    simp only [List.cons_append, xCond, xFinal, rs_xCond_append l₁ l₂ (it.upd V), and_assoc]

theorem rs_xWrites_append (l₁ l₂ : List XItem) : xWrites (l₁ ++ l₂) = xWrites l₁ ++ xWrites l₂ :=
  List.flatMap_append

theorem rs_dep {it : XItem} (hk : RsKind it) {V V' : Nat → Value}
    (h : ∀ r ∈ it.reads, V r = V' r) : (it.cond V ↔ it.cond V') ∧ it.vals V = it.vals V' := by
  cases hk <;> simp_all [XItem.cond, XItem.vals, OItem.cond, OItem.vals, XItem.reads,
    OItem.reads, rs_mul]

theorem rs_upd_other {it : XItem} (hk : RsKind it) {V : Nat → Value} {r : Nat}
    (hr : r ∉ it.writes) : it.upd V r = V r := by
  cases hk <;> simp_all [XItem.upd, XItem.vals, OItem.vals, XItem.writes, OItem.writes, rs_mul]

theorem rs_upd_mem {it : XItem} (hk : RsKind it) {V : Nat → Value} (hnd : it.writes.Nodup)
    {p : Nat × Value} (hp : p ∈ it.vals V) : it.upd V p.1 = p.2 := by
  cases hk with
  | pack d a b => simp_all [XItem.upd, XItem.vals, OItem.vals]
  | mul d a b => simp_all [XItem.upd, XItem.vals, rs_mul]
  | unpack lo hi a =>
    simp only [XItem.writes, OItem.writes, List.nodup_cons, List.mem_singleton,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true] at hnd
    simp only [XItem.vals, OItem.vals, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp [XItem.upd, XItem.vals, OItem.vals, hnd]
    · simp [XItem.upd, XItem.vals, OItem.vals]

/-- **A run of independent items** (no item reads what an item writes, every register written
once): its condition is each item's on the values before the run, and every written register
holds its item's value. -/
theorem rs_par : ∀ (items : List XItem) (V : Nat → Value), (∀ it ∈ items, RsKind it) →
    (∀ it ∈ items, ∀ r ∈ it.reads, r ∉ xWrites items) → (xWrites items).Nodup →
    (xCond V items ↔ ∀ it ∈ items, it.cond V) ∧
    (∀ r, r ∉ xWrites items → xFinal V items r = V r) ∧
    (∀ it ∈ items, ∀ p ∈ it.vals V, xFinal V items p.1 = p.2)
  | [], V, _, _, _ => ⟨by simp [xCond], fun _ _ => rfl, by simp⟩
  | it :: its, V, hk, hR, hW => by
    simp only [xWrites, List.flatMap_cons] at hR hW
    have hW' := List.nodup_append.mp hW
    have hk0 := hk it List.mem_cons_self
    have hagree : ∀ it' ∈ its, ∀ r ∈ it'.reads, it.upd V r = V r := fun it' h r hr =>
      rs_upd_other hk0 fun hm => hR it' (List.mem_cons_of_mem _ h) r hr (List.mem_append_left _ hm)
    have ih := rs_par its (it.upd V) (fun it' h => hk it' (List.mem_cons_of_mem _ h))
      (fun it' h r hr hm => hR it' (List.mem_cons_of_mem _ h) r hr
        (List.mem_append_right _ hm)) hW'.2.1
    refine ⟨?_, fun r hr => ?_, fun it' h p hp => ?_⟩
    · show (it.cond V ∧ xCond (it.upd V) its) ↔ _
      rw [ih.1, List.forall_mem_cons]
      refine and_congr Iff.rfl (forall_congr' fun it' => forall_congr' fun h => ?_)
      exact (rs_dep (hk it' (List.mem_cons_of_mem _ h)) fun r hr => hagree it' h r hr).1
    · replace hr : r ∉ it.writes ∧ r ∉ xWrites its := by
        simpa [xWrites, List.flatMap_cons] using hr
      show xFinal (it.upd V) its r = V r
      rw [ih.2.1 r hr.2, rs_upd_other hk0 hr.1]
    · show xFinal (it.upd V) its p.1 = p.2
      rcases List.mem_cons.mp h with rfl | h
      · have hp1 : p.1 ∈ it'.writes := by
          rw [← XItem.vals_keys V it']
          exact List.mem_map_of_mem hp
        rw [ih.2.1 p.1 fun hm => hW'.2.2 _ hp1 _ hm rfl, rs_upd_mem hk0 hW'.1 hp]
      · have hv := (rs_dep (hk it' (List.mem_cons_of_mem _ h))
          fun r hr => hagree it' h r hr).2
        rw [← hv] at hp
        exact ih.2.2 it' h p hp

/-! ### The values of a product -/

theorem rs_mapM2 {F : Nat → Exec FOut} {outs : List FOut} (h : List.mapM F [0, 1] = .ok outs) :
    ∃ a b, outs = [a, b] := by
  simp only [List.mapM_cons, List.mapM_nil, bind, Except.bind, pure, Except.pure] at h
  cases h0 : F 0 <;> cases h1 : F 1 <;> simp_all
  exact ⟨_, _, h.symm⟩

theorem rs_core_pair {w c v : Value} (hv : coreFloat mul2I [w, c] = .ok v) :
    ∃ x y, v = .pair x y ∧ x.bytes = 4 ∧ y.bytes = 4 := by
  unfold coreFloat at hv
  rw [show List.range mul2I.ty.lanes = [0, 1] from rfl] at hv
  generalize hm : (List.mapM (m := Exec) _ [0, 1] : Exec (List FOut)) = M at hv
  rcases M with e | outs
  · cases hv
  obtain ⟨a, b, rfl⟩ := rs_mapM2 hm
  rcases a with a | a <;> rcases b with b | b <;>
    simp [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hv
  subst hv; exact ⟨_, _, rfl, toValue_f32_bytes _, toValue_f32_bytes _⟩

/-- Every product is a pair of four-byte values. -/
theorem rs_mulE_pair {w c v : Value} (hv : mulE w c = .ok v) :
    ∃ x y, v = .pair x y ∧ x.bytes = 4 ∧ y.bytes = 4 := by
  unfold mulE PTX.V5.Step.idealOr at hv
  cases hr : PTX.V5.Step.idealPair Assumption.mulEReal w c with
  | none => rw [hr] at hv; exact rs_core_pair hv
  | some r =>
    rw [hr] at hv
    simp only [Option.getD_some] at hv
    subst hv
    unfold PTX.V5.Step.idealPair at hr
    obtain ⟨⟨x0, x1⟩, -, hr⟩ := bindRead_ok hr
    obtain ⟨⟨y0, y1⟩, -, hr⟩ := bindRead_ok hr
    simp only at hr
    split at hr
    · simp only [Option.some.injEq, Except.ok.injEq] at hr
      exact ⟨_, _, hr.symm, erealValue_f32_bytes _, erealValue_f32_bytes _⟩
    · cases hr

theorem rs_toBool {E : Exec Value} : E.toBool = true ↔ ∃ v, E = .ok v := by
  rcases E with e | v <;> simp [Except.toBool]

/-! ### The word `α` the vote read -/

theorem rs_classify_bytes {v : Value} {x : FVal} (h : classify .f32 v = .ok x) :
    v.bytes = 4 := by
  cases v with
  | nan f =>
    by_cases hf : f = .f32
    · subst hf; rfl
    · simp [classify, hf, throw, throwThe, MonadExceptOf.throw] at h
  | _ =>
    simp only [classify] at h
    split at h
    · split_ifs at h with hb
      exact hb
    · cases h

theorem rs_readEReal_bytes {v : Value} {x : EReal}
    (h : Assumption.readEReal .f32 v = some (.ok x)) : v.bytes = 4 := by
  have hd : ∀ {e : Exec FVal}, Assumption.readEReal.ofDatum e = some (.ok x) →
      ∃ y, e = .ok y := by
    intro e he
    rcases e with e | y
    · simp [Assumption.readEReal.ofDatum] at he
    · exact ⟨y, rfl⟩
  cases v with
  | float f y =>
    by_cases hf : f = .f32
    · subst hf; rfl
    · simp only [Assumption.readEReal, hf, ↓reduceIte] at h
      obtain ⟨y, hy⟩ := hd h
      exact rs_classify_bytes hy
  | _ =>
    simp only [Assumption.readEReal] at h
    obtain ⟨y, hy⟩ := hd h
    exact rs_classify_bytes hy

/-- The word the vote's comparison read has four bytes. -/
theorem rs_ltOne_bytes {v : Value} {b : Bool} (h : ltOneE v = .ok b) : v.bytes = 4 := by
  unfold ltOneE setpE at h
  split at h
  · rename_i r hr
    subst h
    unfold idealSetp at hr
    obtain ⟨x, hx, -⟩ := bindRead_ok hr
    exact rs_readEReal_bytes hx
  · unfold coreSetp at h
    cases hx : classify (setpI (.ord .lt)).ty.fmt v with
    | error e => rw [hx] at h; cases h
    | ok x => exact rs_classify_bytes hx

/-! ### The run of a chunk -/

/-- The packs of the loaded words: pair `7 - k` into `P + k`. -/
@[expose] def rs_packs (P base : Nat) : List XItem :=
  (List.range 8).map fun k => .base (.pack (P + k) (base + 14 - 2 * k) (base + 15 - 2 * k))

/-- The pack of `(α, α)` of the first chunk. -/
@[expose] def rs_ex (C al : Nat) (cp : Bool) : List XItem :=
  if cp then [.base (.pack C al al)] else []

/-- The products: pack `7 - k` times the pair in `C` into `M + k`. -/
@[expose] def rs_muls (M P C : Nat) : List XItem :=
  (List.range 8).map fun k => rs_mul (M + k) (P + 7 - k) C

/-- The unpacks: product `7 - k` into `U + 2 k`, `U + 2 k + 1`. -/
@[expose] def rs_unps (U M : Nat) : List XItem :=
  (List.range 8).map fun k => .base (.unpack (U + 2 * k) (U + 2 * k + 1) (M + 7 - k))

theorem rs_kind_packs {P base : Nat} : ∀ it ∈ rs_packs P base, RsKind it := by
  intro it h
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp h
  exact .pack _ _ _

theorem rs_kind_ex {C al : Nat} {cp : Bool} : ∀ it ∈ rs_ex C al cp, RsKind it := by
  intro it h
  cases cp <;> simp only [rs_ex, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil,
    List.mem_singleton] at h
  subst h
  exact .pack _ _ _

theorem rs_kind_muls {M P C : Nat} : ∀ it ∈ rs_muls M P C, RsKind it := by
  intro it h
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp h
  exact .mul _ _ _

theorem rs_kind_unps {U M : Nat} : ∀ it ∈ rs_unps U M, RsKind it := by
  intro it h
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp h
  exact .unpack _ _ _

/-- The packs: their condition, and the pairs they write. -/
theorem rs_ph1 {P base C al : Nat} {cp : Bool} {V : Nat → Value}
    (hR : ∀ it ∈ rs_packs P base ++ rs_ex C al cp, ∀ r ∈ it.reads,
      r ∉ xWrites (rs_packs P base ++ rs_ex C al cp))
    (hW : (xWrites (rs_packs P base ++ rs_ex C al cp)).Nodup) :
    (xCond V (rs_packs P base ++ rs_ex C al cp) ↔
      (∀ i < 16, (V (base + i)).bytes = 4) ∧ (cp = true → (V al).bytes = 4)) ∧
    (∀ q < 8, xFinal V (rs_packs P base ++ rs_ex C al cp) (P + (7 - q)) =
      joinValue (V (base + 2 * q)) (V (base + 2 * q + 1))) ∧
    (cp = true → xFinal V (rs_packs P base ++ rs_ex C al cp) C = joinValue (V al) (V al)) ∧
    (∀ r, r ∉ xWrites (rs_packs P base ++ rs_ex C al cp) →
      xFinal V (rs_packs P base ++ rs_ex C al cp) r = V r) := by
  have h := rs_par _ V (fun it hi => (List.mem_append.mp hi).elim (rs_kind_packs it)
    (rs_kind_ex it)) hR hW
  have hmem : ∀ k < 8, XItem.base (.pack (P + k) (base + 14 - 2 * k) (base + 15 - 2 * k)) ∈
      rs_packs P base ++ rs_ex C al cp := fun k hk =>
    List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
  refine ⟨h.1.trans ⟨fun H => ⟨fun i hi => ?_, fun hc => ?_⟩, fun ⟨H1, H2⟩ it hit => ?_⟩,
    fun q hq => ?_, fun hc => ?_, h.2.1⟩
  · have := H _ (hmem (7 - i / 2) (by omega))
    simp only [XItem.cond, OItem.cond] at this
    rcases Nat.mod_two_eq_zero_or_one i with h2 | h2
    · rw [show base + i = base + 14 - 2 * (7 - i / 2) by omega]; exact this.1
    · rw [show base + i = base + 15 - 2 * (7 - i / 2) by omega]; exact this.2
  · subst hc
    have := H _ (List.mem_append_right (rs_packs P base)
      (show XItem.base (.pack C al al) ∈ rs_ex C al true by simp [rs_ex]))
    simp only [XItem.cond, OItem.cond] at this
    exact this.1
  · rcases List.mem_append.mp hit with hit | hit
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hit
      have hk := List.mem_range.mp hk
      simp only [XItem.cond, OItem.cond]
      rw [show base + 14 - 2 * k = base + (14 - 2 * k) by omega,
        show base + 15 - 2 * k = base + (15 - 2 * k) by omega]
      exact ⟨H1 _ (by omega), H1 _ (by omega)⟩
    · cases cp <;> simp only [rs_ex, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil,
        List.mem_singleton] at hit
      subst hit
      have := H2 rfl
      exact ⟨this, this⟩
  · have := h.2.2 _ (hmem (7 - q) (by omega)) _ List.mem_cons_self
    rw [show base + 14 - 2 * (7 - q) = base + 2 * q by omega,
      show base + 15 - 2 * (7 - q) = base + 2 * q + 1 by omega] at this
    exact this
  · subst hc
    exact h.2.2 _ (List.mem_append_right (rs_packs P base)
      (show XItem.base (.pack C al al) ∈ rs_ex C al true by simp [rs_ex])) _ List.mem_cons_self

/-- The products: their condition, and the products they write. -/
theorem rs_ph2 {M P C : Nat} {V : Nat → Value}
    (hR : ∀ it ∈ rs_muls M P C, ∀ r ∈ it.reads, r ∉ xWrites (rs_muls M P C))
    (hW : (xWrites (rs_muls M P C)).Nodup) :
    (xCond V (rs_muls M P C) ↔ ∀ q < 8, ∃ v, mulE (V (P + (7 - q))) (V C) = .ok v) ∧
    (∀ q < 8, xFinal V (rs_muls M P C) (M + q) =
      okVal (.bits 32 0) (mulE (V (P + (7 - q))) (V C))) ∧
    (∀ r, r ∉ xWrites (rs_muls M P C) → xFinal V (rs_muls M P C) r = V r) := by
  have h := rs_par _ V rs_kind_muls hR hW
  have hmem : ∀ k < 8, rs_mul (M + k) (P + 7 - k) C ∈ rs_muls M P C := fun k hk =>
    List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
  refine ⟨h.1.trans ⟨fun H q hq => ?_, fun H it hit => ?_⟩, fun q hq => ?_, h.2.1⟩
  · have := H _ (hmem q hq)
    simp only [XItem.cond, rs_mul, List.map_cons, List.map_nil, List.getD_cons_zero,
      List.getD_cons_succ] at this
    rwa [show P + 7 - q = P + (7 - q) by omega] at this
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hit
    have hk := List.mem_range.mp hk
    simp only [XItem.cond, rs_mul, List.map_cons, List.map_nil, List.getD_cons_zero,
      List.getD_cons_succ]
    rw [show P + 7 - k = P + (7 - k) by omega]
    exact H k hk
  · have := h.2.2 _ (hmem q hq) _ List.mem_cons_self
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at this
    rwa [show P + 7 - q = P + (7 - q) by omega] at this

/-- The unpacks: their condition, and the halves they write. -/
theorem rs_ph3 {U M : Nat} {V : Nat → Value}
    (hR : ∀ it ∈ rs_unps U M, ∀ r ∈ it.reads, r ∉ xWrites (rs_unps U M))
    (hW : (xWrites (rs_unps U M)).Nodup) :
    (xCond V (rs_unps U M) ↔ ∀ q < 8, (V (M + q)).bytes = 8 ∧
      (splitValue 64 (V (M + q))).1.bytes = 4 ∧ (splitValue 64 (V (M + q))).2.bytes = 4) ∧
    (∀ q < 8, xFinal V (rs_unps U M) (U + 2 * (7 - q)) = (splitValue 64 (V (M + q))).1 ∧
      xFinal V (rs_unps U M) (U + 2 * (7 - q) + 1) = (splitValue 64 (V (M + q))).2) := by
  have h := rs_par _ V rs_kind_unps hR hW
  have hmem : ∀ k < 8, XItem.base (.unpack (U + 2 * k) (U + 2 * k + 1) (M + 7 - k)) ∈
      rs_unps U M := fun k hk => List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
  refine ⟨h.1.trans ⟨fun H q hq => ?_, fun H it hit => ?_⟩, fun q hq => ?_⟩
  · have := H _ (hmem (7 - q) (by omega))
    simp only [XItem.cond, OItem.cond] at this
    rwa [show M + 7 - (7 - q) = M + q by omega] at this
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hit
    have hk := List.mem_range.mp hk
    simp only [XItem.cond, OItem.cond]
    rw [show M + 7 - k = M + (7 - k) by omega]
    exact H (7 - k) (by omega)
  · have h1 := h.2.2 _ (hmem (7 - q) (by omega)) _ List.mem_cons_self
    have h2 := h.2.2 _ (hmem (7 - q) (by omega)) _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [show M + 7 - (7 - q) = M + q by omega] at h1 h2
    exact ⟨h1, h2⟩

/-- The first product destination. -/
@[expose] def rs_M (st : Fin 2) (j : Fin 8) : Nat :=
  rs_P st j + 8 + (if j.val = 0 then 1 else 0)

/-- The packs of a chunk (with the pack of `(α, α)` in the first). -/
@[expose] def rs_ph1L (st : Fin 2) (j : Fin 8) : List XItem :=
  rs_packs (rs_P st j) (rs_base st j) ++ rs_ex (rCp st) (rAl st) (decide (j.val = 0))

/-- The run of a chunk after its load's wait. -/
@[expose] def rs_items (st : Fin 2) (j : Fin 8) : List XItem :=
  rs_ph1L st j ++ (rs_muls (rs_M st j) (rs_P st j) (rCp st) ++
    rs_unps (rs_base st j + 16) (rs_M st j))

/-- The registers the run reads that it does not write. -/
@[expose] def rs_dom (st : Fin 2) (j : Fin 8) : List Nat :=
  (List.range 16).map (rs_base st j + ·) ++ [if j.val = 0 then rAl st else rCp st]

set_option maxRecDepth 100000 in
theorem rs_facts (st : Fin 2) (j : Fin 8) :
    (∀ it ∈ rs_ph1L st j, ∀ r ∈ it.reads, r ∉ xWrites (rs_ph1L st j)) ∧
    (xWrites (rs_ph1L st j)).Nodup ∧
    (∀ it ∈ rs_muls (rs_M st j) (rs_P st j) (rCp st), ∀ r ∈ it.reads,
      r ∉ xWrites (rs_muls (rs_M st j) (rs_P st j) (rCp st))) ∧
    (xWrites (rs_muls (rs_M st j) (rs_P st j) (rCp st))).Nodup ∧
    (∀ it ∈ rs_unps (rs_base st j + 16) (rs_M st j), ∀ r ∈ it.reads,
      r ∉ xWrites (rs_unps (rs_base st j + 16) (rs_M st j))) ∧
    (xWrites (rs_unps (rs_base st j + 16) (rs_M st j))).Nodup ∧
    xReadsB (rs_dom st j) (rs_items st j) = true ∧ xLocalB (rs_items st j) = true ∧
    (∀ r ∈ rs_keys st j, r ∉ xWrites (rs_items st j)) ∧
    rCp st ∉ xWrites (rs_muls (rs_M st j) (rs_P st j) (rCp st) ++
      rs_unps (rs_base st j + 16) (rs_M st j)) ∧
    (j.val ≠ 0 → rCp st ∉ xWrites (rs_ph1L st j)) ∧
    (∀ q : Fin 8, ∀ h : Fin 2, rs_base st j + 16 + 2 * (7 - q.val) + h.val ∈
      xWrites (rs_items st j)) ∧
    rCp st ∈ xWrites (rs_items st j) ++ rs_dom st j := by
  fin_cases st <;> fin_cases j <;> decide +kernel

/-- The items' instructions follow each other from `pc` in a code table. -/
@[expose] def rs_codeP (path : List (Nat × Instr)) : Nat → List XItem → Bool
  | _, [] => true
  | pc, it :: its => OItem.instrB (path.lookup pc) it.op && rs_codeP path (pc + 1) its

theorem rs_mem_lookup {a : Nat} {b : Instr} : ∀ {l : List (Nat × Instr)}, l.lookup a = some b →
    (a, b) ∈ l
  | [], h => by simp at h
  | (k, v) :: l, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hk
      obtain rfl := beq_iff_eq.mp hk
      obtain rfl := Option.some.inj h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (rs_mem_lookup h)

theorem rs_xCodeB {path : List (Nat × Instr)} (hp : checkCodeTable kernel path) :
    ∀ (pc : Nat) (items : List XItem), rs_codeP path pc items = true →
      xCodeB kernel pc items = true
  | _, [], _ => rfl
  | pc, it :: its, h => by
    simp only [rs_codeP, Bool.and_eq_true] at h
    simp only [xCodeB, Bool.and_eq_true]
    refine ⟨?_, rs_xCodeB hp (pc + 1) its h.2⟩
    have h1 := h.1
    cases hl : path.lookup pc with
    | none => rw [hl] at h1; simp [OItem.instrB] at h1
    | some ins =>
      rw [hl] at h1
      have hm : (pc, ins) ∈ path := rs_mem_lookup hl
      unfold XItem.codeB
      rw [codeTable_getElem? hp hm]
      exact h1

set_option maxRecDepth 100000 in
theorem rs_code_run (st : Fin 2) (j : Fin 8) : ∃ path, checkCodeTable kernel path ∧
    rs_codeP path ((Site.rld st j).pc + 1) (rs_items st j) = true := by
  fin_cases st <;> fin_cases j
  · exact ⟨_, Cert.Paths7.path_tc_35_to_tc_36_ok, by decide +kernel⟩
  · exact ⟨_, Cert.Paths7.path_tc_37_to_tc_38_ok, by decide +kernel⟩
  · exact ⟨_, Cert.Paths7.path_tc_39_to_tc_40_ok, by decide +kernel⟩
  · exact ⟨_, Cert.Paths7.path_tc_41_to_tc_42_ok, by decide +kernel⟩
  · exact ⟨_, Cert.Paths7.path_tc_43_to_tc_44_ok, by decide +kernel⟩
  · exact ⟨_, Cert.Paths7.path_tc_45_to_tc_46_ok, by decide +kernel⟩
  · exact ⟨_, Cert.Paths7.path_tc_47_to_tc_48_ok, by decide +kernel⟩
  · exact ⟨_, Cert.Paths7.path_tc_49_to_tc_50_ok, by decide +kernel⟩
  · exact ⟨_, Cert.Paths7.path_tc_52_to_tc_53_ok, by decide +kernel⟩
  · exact ⟨_, Cert.Paths8.path_tc_54_to_tc_55_ok, by decide +kernel⟩
  · exact ⟨_, Cert.Paths8.path_tc_56_to_tc_57_ok, by decide +kernel⟩
  · exact ⟨_, Cert.Paths8.path_tc_58_to_tc_59_ok, by decide +kernel⟩
  · exact ⟨_, Cert.Paths8.path_tc_60_to_tc_61_ok, by decide +kernel⟩
  · exact ⟨_, Cert.Paths8.path_tc_62_to_tc_63_ok, by decide +kernel⟩
  · exact ⟨_, Cert.Paths8.path_tc_64_to_tc_65_ok, by decide +kernel⟩
  · exact ⟨_, Cert.Paths8.path_tc_66_to_tc_67_ok, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem rs_pc_rst (st : Fin 2) (j : Fin 8) :
    (Site.rld st j).pc + 1 + (rs_items st j).length = (Site.rst st j).pc := by
  fin_cases st <;> fin_cases j <;> decide

theorem rs_rLd {st : Fin 2} {j : Fin 8} {ds : List Nat} (hlen : ds.length = 16)
    (hv : ∀ p : Fin 16, ds.getD p.val 0 = rs_base st j + p.val)
    (hcode : kernel.code[(Site.rld st j).pc]? = some ⟨none, .tcLd ds (rTm st j) .s32x32b none⟩)
    (p : Fin 16) : rLd st j p = rs_base st j + p.val := by
  rw [rLd, rs_regAt_tcLd hcode, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD, hv]

theorem rs_rRs {st : Fin 2} {j : Fin 8} {ss : List Opnd}
    (hv : ∀ q : Fin 8, ∀ h : Fin 2,
      (opndRegs ss).getD (2 * q.val + h.val) 0 = rs_base st j + 16 + 2 * (7 - q.val) + h.val)
    (hcode : kernel.code[(Site.rst st j).pc]? = some ⟨none, .tcSt (rTm st j) ss .s32x32b⟩)
    (q : Fin 8) (h : Fin 2) : rRs st j q h = rs_base st j + 16 + 2 * (7 - q.val) + h.val := by
  unfold rRs regAt
  rw [hcode]
  show (rTm st j :: opndRegs ss).getD (1 + 2 * q.val + h.val) 0 = _
  rw [show 1 + 2 * q.val + h.val = (2 * q.val + h.val) + 1 by omega, List.getD_cons_succ, hv]

/-! ### The registers around a chunk's run -/

theorem rs_regs_rldW (st : Fin 2) (j : Fin 8) (i tt : Nat) (aw : Value) (a : ℝ)
    (o : List Value) : regsOf L g ⟨.rldW st j, i, tt, aw, a, o⟩ =
      regsOf L g ⟨.rld st j, i, tt, aw, a, o⟩ ++
        (List.finRange 16).map fun p => (rLd st j p, o.getD p.val (b32 0)) := by
  simp [regsOf, innerRegs, rcPair]

theorem rs_al_mem (st : Fin 2) (j : Fin 8) (i tt : Nat) (aw : Value) (a : ℝ) (o : List Value) :
    (rAl st, aw) ∈ regsOf L g ⟨.rld st j, i, tt, aw, a, o⟩ := by
  simp [regsOf, innerRegs]

theorem rs_cp_mem (st : Fin 2) (j : Fin 8) (i tt : Nat) (aw : Value) (a : ℝ) (o : List Value)
    (hj : j.val ≠ 0) : (rCp st, joinValue aw aw) ∈ regsOf L g ⟨.rld st j, i, tt, aw, a, o⟩ := by
  simp [regsOf, innerRegs, hj, rcPair]

theorem rs_regs_rst (st : Fin 2) (j : Fin 8) (i tt : Nat) (aw : Value) (a : ℝ) (o : List Value)
    {p : Nat × Value} (hp : p ∈ regsOf L g ⟨.rst st j, i, tt, aw, a, o⟩) :
    p ∈ regsOf L g ⟨.rld st j, i, tt, aw, a, o⟩ ∨ p = (rCp st, joinValue aw aw) ∨
      ∃ q h, p = (rRs st j q h, rs ⟨.rst st j, i, tt, aw, a, o⟩ q.val h.val) := by
  simp only [regsOf, innerRegs, List.mem_append, List.mem_cons, List.mem_flatMap,
    List.mem_map, List.mem_finRange, true_and, List.not_mem_nil, or_false, rcPair] at hp ⊢
  rcases hp with (hp | hp) | (hp | hp | hp) | ⟨q, h, rfl⟩
  · exact .inl (.inl (.inl hp))
  · exact .inl (.inl (.inr hp))
  · exact .inl (.inr (.inl (.inl hp)))
  · exact .inl (.inr (.inl (.inr hp)))
  · exact .inr (.inl hp)
  · exact .inr (.inr ⟨q, h, rfl⟩)

theorem rs_xReq (V : Nat → Value) : ∀ items : List XItem, (∀ it ∈ items, RsKind it) →
    xReq V items = true
  | [], _ => rfl
  | it :: its, hk => by
    simp only [xReq, Bool.and_eq_true]
    refine ⟨?_, rs_xReq _ its fun it' h => hk it' (List.mem_cons_of_mem _ h)⟩
    rcases hk it List.mem_cons_self with ⟨⟩ | ⟨⟩ | ⟨⟩ <;> rfl

theorem rs_xFinal_other {r : Nat} : ∀ (items : List XItem) (V : Nat → Value),
    (∀ it ∈ items, RsKind it) → r ∉ xWrites items → xFinal V items r = V r
  | [], _, _, _ => rfl
  | it :: its, V, hk, hr => by
    have hr' : r ∉ it.writes ∧ r ∉ xWrites its := by
      simpa [xWrites, List.flatMap_cons] using hr
    show xFinal (it.upd V) its r = V r
    rw [rs_xFinal_other its _ (fun it' h => hk it' (List.mem_cons_of_mem _ h)) hr'.2,
      rs_upd_other (hk it List.mem_cons_self) hr'.1]

theorem rs_pc_ge (st : Fin 2) (j : Fin 8) : 3700 ≤ (Site.rld st j).pc := by
  fin_cases st <;> fin_cases j <;> decide

theorem rs_kind_items (st : Fin 2) (j : Fin 8) : ∀ it ∈ rs_items st j, RsKind it := by
  intro it h
  simp only [rs_items, rs_ph1L, List.mem_append] at h
  rcases h with (h | h) | h | h
  · exact rs_kind_packs it h
  · exact rs_kind_ex it h
  · exact rs_kind_muls it h
  · exact rs_kind_unps it h

/-- **The wait of a rescale load and the products of its chunk**: the products reach the
chunk's store when the chunk is accepted, and the thread is dead otherwise. -/
theorem step_rldW (st : Fin 2) (j : Fin 8) (d : D) (hs : d.site = .rldW st j) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  obtain ⟨ds, hlen, -, -, hdv, hcode⟩ := rs_code_rld st j
  obtain ⟨ss, hsv, hscode⟩ := rs_code_rst st j
  obtain ⟨path, hpath, hcp⟩ := rs_code_run st j
  obtain ⟨f1R, f1W, f2R, f2W, f3R, f3W, fRd, fLoc, fKeys, fC23, fC1, fRs, fCd⟩ := rs_facts st j
  refine ⟨fun _ => ⟨_, hcode, rfl, fun _ _ => rfl⟩, ?_⟩
  intro t e u ins hat hi hc hf
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  obtain ⟨rfl, rfl⟩ := fires_tcLd_wait (A := asms) (by rw [atD_pc hat]; exact rs_tcLdWait st j)
    (by rw [atD_sub hat]; simp [Site.sub]) hf
  have hb : aw.bytes = 4 := by
    obtain ⟨b, hb⟩ := hi.alpha rfl
    exact rs_ltOne_bytes hb
  obtain ⟨hpc, hsub, hacc, hfl, hR⟩ := hat
  have hreg := rs_holds_iff.mp hR
  have hregd : ∀ p ∈ regsOf L g ⟨.rld st j, i, tt, aw, a, o⟩, t.regs p.1 = some p.2 :=
    fun p hp => hreg p (by rw [rs_regs_rldW]; exact List.mem_append_left _ hp)
  set V : Nat → Value := fun r => (t.regs r).getD (b32 0) with hV
  have hVof : ∀ {r v}, t.regs r = some v → V r = v := fun h => by simp [hV, h]
  have hload : ∀ k < 16, t.regs (rs_base st j + k) = some (o.getD k (b32 0)) := by
    intro k hk
    have := hreg (rLd st j ⟨k, hk⟩, o.getD k (b32 0)) (by
      rw [rs_regs_rldW]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩))
    rwa [rs_rLd hlen hdv hcode] at this
  have hd : ∀ r ∈ rs_dom st j, (PTX.next t).regs r = some (V r) := by
    intro r hr
    simp only [rs_dom, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hr
    show t.regs r = some (V r)
    rcases hr with ⟨k, hk, rfl⟩ | rfl
    · rw [hload k hk, hVof (hload k hk)]
    · split
      · have := hregd _ (rs_al_mem st j i tt aw a o); rw [this, hVof this]
      · rename_i hj
        have := hregd _ (rs_cp_mem st j i tt aw a o hj); rw [this, hVof this]
  have hu0 : ({ PTX.next t with sub := 0 } : TState).pc = (Site.rld st j).pc + 1 := by
    simp only [PTX.next]; rw [hpc]; rfl
  have hrun := xRun (K := kernel) (A := asms) (L := L) (g := g) (rs_items st j) V (rs_dom st j)
    { PTX.next t with sub := 0 } (by rw [hu0]; exact rs_xCodeB hpath _ _ hcp) hfl hd fRd
    (rs_xReq V _ (rs_kind_items st j)) fLoc
    (rs_xrules _ _ (by rw [hu0]; have := rs_pc_ge st j; omega) (rs_kind_items st j))
  -- the three phases
  have p1 := rs_ph1 (V := V) f1R f1W
  rw [show rs_packs (rs_P st j) (rs_base st j) ++ rs_ex (rCp st) (rAl st) (decide (j.val = 0)) =
    rs_ph1L st j from rfl] at p1
  have p2 := rs_ph2 (V := xFinal V (rs_ph1L st j)) f2R f2W
  have p3 := rs_ph3 (V := xFinal (xFinal V (rs_ph1L st j))
    (rs_muls (rs_M st j) (rs_P st j) (rCp st))) f3R f3W
  have hfin : ∀ r, xFinal V (rs_items st j) r = xFinal (xFinal (xFinal V (rs_ph1L st j))
      (rs_muls (rs_M st j) (rs_P st j) (rCp st))) (rs_unps (rs_base st j + 16) (rs_M st j)) r :=
    fun r => by rw [rs_items, rs_xFinal_append, rs_xFinal_append]
  have hV1C : xFinal V (rs_ph1L st j) (rCp st) = joinValue aw aw := by
    by_cases hj : j.val = 0
    · rw [p1.2.2.1 (by simp [hj])]
      have := hregd _ (rs_al_mem st j i tt aw a o); rw [hVof this]
    · rw [p1.2.2.2 _ (fC1 hj)]
      exact hVof (hregd _ (rs_cp_mem st j i tt aw a o hj))
  have hV1P : ∀ q < 8, xFinal V (rs_ph1L st j) (rs_P st j + (7 - q)) =
      joinValue (o.getD (2 * q) (b32 0)) (o.getD (2 * q + 1) (b32 0)) := by
    intro q hq
    rw [p1.2.1 q hq, hVof (hload (2 * q) (by omega)),
      show rs_base st j + 2 * q + 1 = rs_base st j + (2 * q + 1) by omega,
      hVof (hload (2 * q + 1) (by omega))]
  have hcond : xCond V (rs_items st j) ↔ chunkOk o (joinValue aw aw) = true := by
    rw [rs_items, rs_xCond_append, rs_xCond_append, p1.1, p2.1, p3.1]
    simp only [chunkOk, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
      rs_toBool, hV1C]
    constructor
    · rintro ⟨⟨hL, -⟩, hM, -⟩ q hq
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [← hVof (hload _ (by omega))]; exact hL _ (by omega)
      · rw [← hVof (hload _ (by omega))]; exact hL _ (by omega)
      · rw [← hV1P q hq]; exact hM q hq
    · intro H
      refine ⟨⟨fun k hk => ?_, fun _ => ?_⟩, fun q hq => ?_, fun q hq => ?_⟩
      · rw [hVof (hload k hk)]
        rcases Nat.mod_two_eq_zero_or_one k with h2 | h2
        · have := (H (k / 2) (by omega)).1.1
          rwa [show 2 * (k / 2) = k by omega] at this
        · have := (H (k / 2) (by omega)).1.2
          rwa [show 2 * (k / 2) + 1 = k by omega] at this
      · have := hregd _ (rs_al_mem st j i tt aw a o); rw [hVof this]; exact hb
      · rw [hV1P q hq]; exact (H q hq).2
      · rw [p2.2.1 q hq, hV1P q hq, hV1C]
        obtain ⟨v, hv⟩ := (H q hq).2
        obtain ⟨x, y, rfl, hx, hy⟩ := rs_mulE_pair hv
        rw [hv]
        exact ⟨by simp [okVal, Value.bytes, hx, hy], hx, hy⟩
  by_cases hok : chunkOk o (joinValue aw aw) = true
  · have hn : (machine L g).next ⟨.rldW st j, i, tt, aw, a, o⟩
        ⟨(machine L g).pc ⟨.rldW st j, i, tt, aw, a, o⟩, .tc .waitLd⟩ =
        some (some ⟨.rst st j, i, tt, aw, a, o⟩) := by
      simp [machine, next, rcPair, hb, hok]
    obtain ⟨t', hrun', hpc', hsub', hacc', hfl', hfr', hw'⟩ := hrun.1 (hcond.mpr hok)
    refine .inl (.inr ⟨_, t', hn, run_rtg hrun', SiteMachine.good_of_atD ?_ (by inv_tac hi)⟩)
    refine ⟨by rw [hpc', hu0, ← rs_pc_rst st j], by rw [hsub']; rfl, by rw [hacc']; exact hacc,
      by rw [hfl']; exact hfl, rs_holds_iff.mpr fun p hp => ?_⟩
    rcases rs_regs_rst st j i tt aw a o hp with hp | rfl | ⟨q, h, rfl⟩
    · have hk : p.1 ∈ rs_keys st j := by
        rw [← rs_keys_eq (L := L) (g := g) st j i tt aw a o]
        exact List.mem_map_of_mem hp
      rw [hfr' _ (fKeys _ hk)]
      exact hregd p hp
    · show t'.regs (rCp st) = some (joinValue aw aw)
      rw [hw' _ fCd, hfin, rs_xFinal_other _ _ rs_kind_unps
        (fun hm => fC23 (by rw [rs_xWrites_append]; exact List.mem_append_right _ hm)),
        rs_xFinal_other _ _ rs_kind_muls
        (fun hm => fC23 (by rw [rs_xWrites_append]; exact List.mem_append_left _ hm)), hV1C]
    · show t'.regs (rRs st j q h) = some (rs ⟨.rst st j, i, tt, aw, a, o⟩ q.val h.val)
      rw [rs_rRs hsv hscode, hw' _ (List.mem_append_left _ (fRs q h)), hfin]
      have hq := q.isLt
      have e3 := p3.2 q hq
      rw [p2.2.1 q hq, hV1P q hq, hV1C] at e3
      simp only [rs, rcPair, prodV]
      rcases Fin.exists_fin_two.mp ⟨h, rfl⟩ with rfl | rfl
      · simp only [Fin.val_zero, add_zero, ↓reduceIte]
        rw [e3.1]; rfl
      · simp only [Fin.val_one, one_ne_zero, ↓reduceIte]
        rw [e3.2]; rfl
  · have hn : (machine L g).next ⟨.rldW st j, i, tt, aw, a, o⟩
        ⟨(machine L g).pc ⟨.rldW st j, i, tt, aw, a, o⟩, .tc .waitLd⟩ = none := by
      simp [machine, next, rcPair, hok]
    exact .inr ⟨hn, hrun.2 fun hc => hok (hcond.mp hc)⟩

end

end

/-! ## The final chunks and the staging stores -/

section
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-- The steps of the Core rule of a floating instruction. -/
macro "fin_core" : tactic => `(tactic|
  simp [execLocal, Op.rule, FloatInstr.rule, execFloat, boolCombine, Correction.coreFloat,
    FloatFmt.bytes, floatLane, readValue, readReg, bind, Except.bind, Except.map, pure,
    Except.pure, throw, throwThe, MonadExceptOf.throw, *])

/-! ### The run of a final chunk -/

/-- `mul.rn.f32x2 d, a, b`. -/
abbrev fin_mulOp (d a b : Nat) : Op :=
  .float { mul2I with dsts := [some d], srcs := [.reg a, .reg b] }

/-- The outcome of `mul.rn.f32x2` on the values of its two sources. -/
@[expose] def fin_mulF (vs : List Value) : Exec Value :=
  mulE (vs.getD 0 (b32 0)) (vs.getD 1 (b32 0))

/-- The straight-line run of a final chunk: eight packs, eight products with the pair in `fp`,
eight unpacks each followed by its conversion to halves. -/
@[expose] def fin_items (base P Vb fp : Nat) : List XItem :=
  (List.range 8).map (fun k => .base (.pack (P + k) (base + 14 - 2 * k) (base + 15 - 2 * k))) ++
  (List.range 8).map (fun k =>
    .fn (fin_mulOp (P + 8 + k) (P + 7 - k) fp) (P + 8 + k) [P + 7 - k, fp] fin_mulF) ++
  (List.range 8).flatMap (fun k =>
    [.base (.unpack (Vb + 3 * k) (Vb + 3 * k + 1) (P + 15 - k)),
     .base (.cvt (Vb + 3 * k + 2) (Vb + 3 * k + 1) (Vb + 3 * k))])

/-- The register values a final chunk starts from: the pair in `fp`, the loaded words above
`base`. -/
@[expose] def fin_V (base fp : Nat) (o : List Value) (c : Value) (r : Nat) : Value :=
  if r = fp then c else o.getD (r - base) (b32 0)

/-- The half-precision word of pair `q` of the normalized chunk `o` by the pair `c`. -/
@[expose] def fin_fw (o : List Value) (c : Value) (q : Nat) : Value :=
  PTX.V5.Domain.cvtPairV (splitValue 64 (prodV o c q)).2 (splitValue 64 (prodV o c q)).1

theorem fin_okVal_eq (e : Exec Value) :
    Correction.okVal (b32 0) e = Proof.okVal (.bits 32 0) e := by
  cases e <;> rfl

theorem fin_toBool (e : Exec Value) : e.toBool = true ↔ ∃ v, e = .ok v := by
  cases e <;> simp [Except.toBool]

theorem fin_mapM2 {F : Nat → Exec FOut} {G : List FOut → Exec Value} {v : Value}
    (h : ((List.range 2).mapM F >>= G) = .ok v) :
    ∃ a b, F 0 = .ok a ∧ F 1 = .ok b ∧ G [a, b] = .ok v := by
  simp only [show List.range 2 = [0, 1] from rfl, List.mapM_cons, List.mapM_nil, bind,
    Except.bind, pure, Except.pure] at h
  cases h0 : F 0 with
  | error e => rw [h0] at h; cases h
  | ok a =>
    cases h1 : F 1 with
    | error e => rw [h0, h1] at h; cases h
    | ok b => rw [h0, h1] at h; exact ⟨a, b, rfl, rfl, h⟩

/-- The Core packed product is a pair of four-byte words where it succeeds. -/
theorem fin_coreMul_pair {w c v : Value} (h : Correction.coreFloat mul2I [w, c] = .ok v) :
    ∃ x y, v = .pair x y ∧ x.bytes = 4 ∧ y.bytes = 4 := by
  obtain ⟨a, b, -, -, hG⟩ := fin_mapM2 h
  rcases a with a | a <;> rcases b with b | b <;>
    simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at hG
  subst hG
  exact ⟨_, _, rfl, toValue_f32_bytes _, toValue_f32_bytes _⟩

/-- The packed product is a pair of four-byte words where it succeeds. -/
theorem fin_mulE_pair {w c v : Value} (h : mulE w c = .ok v) :
    ∃ x y, v = .pair x y ∧ x.bytes = 4 ∧ y.bytes = 4 := by
  unfold mulE PTX.V5.Step.idealOr at h
  cases hi : PTX.V5.Step.idealPair Assumption.mulEReal w c with
  | some r =>
    rw [hi, Option.getD_some] at h
    subst h
    unfold PTX.V5.Step.idealPair Assumption.bindRead at hi
    split at hi
    · cases hi
    · cases hi
    · split at hi
      · cases hi
      · cases hi
      · rename_i _ pa _ _ pb _
        obtain ⟨x0, x1⟩ := pa
        obtain ⟨y0, y1⟩ := pb
        dsimp only at hi
        split at hi
        · simp only [Option.some.injEq, Except.ok.injEq] at hi
          subst hi
          exact ⟨_, _, rfl, erealValue_f32_bytes _, erealValue_f32_bytes _⟩
        · cases hi
  | none =>
    rw [hi, Option.getD_none] at h
    exact fin_coreMul_pair h

/-- The unpack of a packed product is accepted exactly when the product succeeds. -/
theorem fin_unpack_iff (w c : Value) :
    ((Proof.okVal (.bits 32 0) (mulE w c)).bytes = 8 ∧
      (splitValue 64 (Proof.okVal (.bits 32 0) (mulE w c))).1.bytes = 4 ∧
      (splitValue 64 (Proof.okVal (.bits 32 0) (mulE w c))).2.bytes = 4) ↔
      ∃ v, mulE w c = .ok v := by
  constructor
  · intro h
    cases he : mulE w c with
    | ok v => exact ⟨v, rfl⟩
    | error e => rw [he] at h; simp [Proof.okVal, Value.bytes] at h
  · rintro ⟨v, hv⟩
    obtain ⟨x, y, rfl, hx, hy⟩ := fin_mulE_pair hv
    simp [hv, Proof.okVal, Value.bytes, splitValue, hx, hy]

/-! ### Holding registers -/

theorem fin_holds_iff {R : Nat → Option Value} :
    ∀ {l : List (Nat × Value)}, Holds R l ↔ ∀ p ∈ l, R p.1 = some p.2
  | [] => by simp [Holds]
  | (r, v) :: l => by simp [Holds, fin_holds_iff]

theorem fin_holds_append {R : Nat → Option Value} {l₁ l₂ : List (Nat × Value)} :
    Holds R (l₁ ++ l₂) ↔ Holds R l₁ ∧ Holds R l₂ := by
  simp only [fin_holds_iff, List.mem_append]
  constructor
  · intro h; exact ⟨fun p hp => h p (.inl hp), fun p hp => h p (.inr hp)⟩
  · rintro ⟨h₁, h₂⟩ p (hp | hp)
    · exact h₁ p hp
    · exact h₂ p hp

/-- The registers of a list keep their values. -/
theorem fin_holds_frame {R R' : Nat → Option Value} {l : List (Nat × Value)} (h : Holds R l)
    (hk : ∀ r ∈ l.map Prod.fst, R' r = R r) : Holds R' l := by
  rw [fin_holds_iff] at h ⊢
  intro p hp
  rw [hk p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)]
  exact h p hp

/-! ### Writing a list of registers -/

theorem fin_setRegs_skel (t : TState) :
    ∀ (ds : List Nat) (vs : List Value), (setRegs t ds vs).pc = t.pc ∧
      (setRegs t ds vs).sub = t.sub ∧ (setRegs t ds vs).acc = t.acc ∧
      (setRegs t ds vs).fault = t.fault
  | [], _ => ⟨rfl, rfl, rfl, rfl⟩
  | _ :: _, [] => ⟨rfl, rfl, rfl, rfl⟩
  | d :: ds, v :: vs => fin_setRegs_skel (setReg t d v) ds vs

theorem fin_setRegs_other (t : TState) {r : Nat} :
    ∀ (ds : List Nat) (vs : List Value), r ∉ ds → (setRegs t ds vs).regs r = t.regs r
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | d :: ds, v :: vs, h => by
    simp only [List.mem_cons, not_or] at h
    rw [setRegs, fin_setRegs_other (setReg t d v) ds vs h.2]
    simp [setReg, Function.update_of_ne h.1]

theorem fin_setRegs_get (t : TState) :
    ∀ (ds : List Nat) (vs : List Value), ds.Nodup → vs.length = ds.length →
      ∀ i (h : i < ds.length), (setRegs t ds vs).regs ds[i] = some (vs.getD i (b32 0))
  | [], _, _, _, i, h => absurd h (by simp)
  | _ :: _, [], _, hl, _, _ => by simp at hl
  | d :: ds, v :: vs, hn, hl, i, h => by
    simp only [List.nodup_cons] at hn
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    rw [setRegs]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.getD_cons_zero]
      rw [fin_setRegs_other _ ds vs hn.1]
      simp [setReg]
    | succ i =>
      simp only [List.getElem_cons_succ, List.getD_cons_succ]
      exact fin_setRegs_get _ ds vs hn.2 hl i (by simp at h; omega)

/-! ### The assumptions at the correction code -/

theorem fin_floatNone_of_approx {op : Op} {f : Assumption.ApproxForm}
    (h : Assumption.ApproxForm.ofOp op = some f) : Assumption.FloatForm.ofOp op = none := by
  cases op with
  | float fi =>
    simp only [Assumption.ApproxForm.ofOp] at h
    split_ifs at h
    rcases hop : fi.op <;> simp [hop] at h <;> simp [Assumption.FloatForm.ofOp, hop]
  | _ => simp [Assumption.ApproxForm.ofOp] at h

theorem fin_approxNone {op : Op} {f : Assumption.FloatForm}
    (h : Assumption.FloatForm.ofOp op = some f) : Assumption.ApproxForm.ofOp op = none := by
  cases hA : Assumption.ApproxForm.ofOp op with
  | none => rfl
  | some f' => rw [fin_floatNone_of_approx hA] at h; cases h

theorem fin_segFree {pc : Nat} (hpc : 3700 ≤ pc) : SegFreePc asms pc :=
  fun a ha L g t ht => asms_plain.noSeg a ha L g t (by rw [ht]; exact notSeg hpc)

/-- A form the ideal-real assumption names reads ideally, and declines to the Core rule. -/
theorem fin_ideal {f : Assumption.FloatForm}
    (hs : f ∈ [.add .f32, .mul .f32, .subRn .f32, .addRnF32x2, .subRnF32x2, .fmaRnF32x2,
        .mulF32x2, .max .f32, .setp .f32, .setpInf .f32, .cvtRnF16x2F32])
    {s : TState} (hpc : 3700 ≤ s.pc) :
    Assumption.IdealAt asms f L g s ∧ DeclineAt asms f L g s :=
  ⟨fun _ hf _ he => by rw [local_ideal (notSeg hpc) hf hs (fin_approxNone hf), he]; rfl,
   fun _ hf he => by rw [local_ideal (notSeg hpc) hf hs (fin_approxNone hf), he]; rfl⟩

theorem fin_core_mul2 {t : TState} {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    execLocal L g t (fin_mulOp d a b) =
      (Correction.coreFloat mul2I [va, vb]).map fun v => PTX.next (setReg t d v) := by
  have hl : FloatInstr.lane { mul2I with dsts := [some d], srcs := [.reg a, .reg b] } =
      FloatInstr.lane mul2I := rfl
  have h2 : List.range 2 = [0, 1] := rfl
  cases hxa : classify .f32 (splitValue 64 va).1 with
  | error e => fin_core
  | ok xa =>
  cases hxb : classify .f32 (splitValue 64 vb).1 with
  | error e => fin_core
  | ok xb =>
  cases hl0 : FloatInstr.lane mul2I [xa, xb] with
  | none => fin_core
  | some o =>
  cases hya : classify .f32 (splitValue 64 va).2 with
  | error e => fin_core
  | ok ya =>
  cases hyb : classify .f32 (splitValue 64 vb).2 with
  | error e => fin_core
  | ok yb =>
  cases hl1 : FloatInstr.lane mul2I [ya, yb] with
  | none => fin_core
  | some o' => cases o <;> cases o' <;> fin_core

/-- **`mul.rn.f32x2`** in the correction code writes `mulE` or faults. -/
theorem fin_exec_mul2 {t : TState} (hpc : 3700 ≤ t.pc) {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    execLocalA asms L g t (fin_mulOp d a b) =
      (mulE va vb).map fun v => PTX.next (setReg t d v) := by
  have hf : Assumption.FloatForm.ofOp (fin_mulOp d a b) = some .mulF32x2 := by
    simp [Assumption.FloatForm.ofOp]
  obtain ⟨hI, hD⟩ := fin_ideal (L := L) (g := g) (f := .mulF32x2) (by simp) hpc
  exact execLocalA_idealOr hf hI hD (execIdeal_mul2 rfl rfl rfl rfl ha hb) (fin_core_mul2 ha hb)

/-- The rule of every item of a final chunk. -/
theorem fin_rule {base P Vb fp : Nat} {it : XItem} (hit : it ∈ fin_items base P Vb fp)
    {s : TState} (hpc : 3700 ≤ s.pc) : it.Rule asms L g s := by
  simp only [fin_items, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at hit
  rcases hit with (⟨k, -, rfl⟩ | ⟨k, -, rfl⟩) | ⟨k, -, rfl | rfl⟩
  · exact asms_localRule_none (by simp [OItem.op, Assumption.FloatForm.ofOp])
      (by simp [OItem.op, Assumption.ApproxForm.ofOp])
  · exact fun W hW => fin_exec_mul2 hpc (hW _ (by simp)) (hW _ (by simp))
  · exact asms_localRule_none (by simp [OItem.op, Assumption.FloatForm.ofOp])
      (by simp [OItem.op, Assumption.ApproxForm.ofOp])
  · exact fin_ideal (by simp) hpc

theorem fin_xrules (L : Launch) (g : Nat) (base P Vb fp : Nat) :
    ∀ (pc : Nat) (items : List XItem), 3700 ≤ pc →
      (∀ it ∈ items, it ∈ fin_items base P Vb fp) → XRules asms L g pc items
  | _, [], _, _ => trivial
  | pc, it :: its, hpc, h =>
    ⟨⟨fin_segFree hpc, fun s hs => fin_rule (h it (by simp)) (by omega)⟩,
      fin_xrules L g base P Vb fp (pc + 1) its (by omega) fun it' hit' => h it' (by simp [hit'])⟩

theorem fin_xReq (V : Nat → Value) (base P Vb fp : Nat) :
    xReq V (fin_items base P Vb fp) = true := rfl

/-! ### The registers of the chunks -/

/-- The first register a final load of chunk `j` of stage `st` writes. -/
@[expose] def fin_base (st : Fin 2) (j : Fin 8) : Nat :=
  (if st.val = 0 then 3257 else 3580) + 40 * j.val

/-- The first pack destination of the chunk. -/
@[expose] def fin_P (st : Fin 2) (j : Fin 8) : Nat :=
  (if st.val = 0 then 5069 else 5200) + 16 * j.val

/-- The run of chunk `j` of stage `st`. -/
@[expose] def fin_its (st : Fin 2) (j : Fin 8) : List XItem :=
  fin_items (fin_base st j) (fin_P st j) (fin_base st j + 16) (rFp st)

/-- The destinations of the chunk's load. -/
@[expose] def fin_lds (st : Fin 2) (j : Fin 8) : List Nat :=
  (List.range 16).map (fin_base st j + ·)

/-- The sources of store `h` of the chunk: the half-precision words of pairs `4 h … 4 h + 3`. -/
@[expose] def fin_fsrcs (st : Fin 2) (j : Fin 8) (h : Fin 2) : List Opnd :=
  (List.range 4).map fun i => .reg (fin_base st j + 16 + 3 * (7 - (4 * h.val + i)) + 2)

/-- `st.shared.v4.b32 [b + off], srcs`. -/
@[expose] def fin_stm (b w : Nat) (off : Int) (srcs : List Opnd) : MemAccess :=
  { kind := .store, space := some (.shared .cta), sem := .weak, scope := none,
    elem := .int .b 32, vec := 4, ext := .same, nc := false, noftz := false,
    hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
    addr := { base := .reg b w, off := off }, dsts := [], srcs := srcs, mmio := false }

/-- The instruction at `pc` is the load of `ds` from the address in `ta`. -/
@[expose] def fin_ldAt (pc : Nat) (ds : List Nat) (ta : Nat) : Bool :=
  match kernel.code[pc]? with
  | some ⟨none, .tcLd ds' ta' .s32x32b none⟩ => ds' == ds && ta' == ta
  | _ => false

theorem fin_ldAt_spec {pc ta : Nat} {ds : List Nat} (h : fin_ldAt pc ds ta = true) :
    kernel.code[pc]? = some ⟨none, .tcLd ds ta .s32x32b none⟩ := by
  unfold fin_ldAt at h
  split at h
  · rename_i ds' ta' hc
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [hc, h.1, h.2]
  · cases h

/-- The instruction at `pc` is a `st.shared.v4.b32` of `srcs`. -/
@[expose] def fin_stAt (pc : Nat) (srcs : List Opnd) : Bool :=
  match kernel.code[pc]? with
  | some ⟨none, .mem m⟩ =>
    match m.addr.base with
    | .reg b w => decide (m = fin_stm b w m.addr.off srcs)
    | _ => false
  | _ => false

theorem fin_stAt_spec {pc : Nat} {srcs : List Opnd} (h : fin_stAt pc srcs = true) :
    ∃ b w off, kernel.code[pc]? = some ⟨none, .mem (fin_stm b w off srcs)⟩ := by
  unfold fin_stAt at h
  split at h
  · rename_i m hc
    split at h
    · rename_i b w _
      refine ⟨b, w, m.addr.off, ?_⟩
      rw [hc]
      exact congrArg (fun m => some (⟨none, .mem m⟩ : Instr)) (of_decide_eq_true h)
    · cases h
  · cases h

/-- The registers of a site of the final part beyond the chunk's own. -/
@[expose] def fin_P1 (L : Launch) (g i : Nat) (aw : Value) (st : Fin 2) : List (Nat × Value) :=
  setupRegs L g ++ itemRegs L g i ++
    [(rOneF, b32 1), (rRcp st, recipV aw), (rFp st, joinValue (recipV aw) (recipV aw))]

/-- Some launch, to name the registers of `fin_P1`. -/
@[expose] def fin_L0 : Launch := { grid := 0, block := 0, params := fun _ => none }

/-- The registers of `fin_P1`. -/
@[expose] def fin_keys (st : Fin 2) : List Nat :=
  (fin_P1 fin_L0 0 0 (b32 0) st).map Prod.fst

set_option maxRecDepth 8192 in
theorem fin_keys_eq (L : Launch) (g i : Nat) (aw : Value) (st : Fin 2) :
    (fin_P1 L g i aw st).map Prod.fst = fin_keys st := rfl

/-- The decidable facts of chunk `j` of stage `st`: its load, its run, its stores. -/
@[expose] def fin_check (st : Fin 2) (j : Fin 8) : Bool :=
  fin_ldAt (Site.fld st j).pc (fin_lds st j) (rTm st j) &&
  xCodeB kernel ((Site.fld st j).pc + 1) (fin_its st j) &&
  xLocalB (fin_its st j) &&
  xReadsB (rFp st :: fin_lds st j) (fin_its st j) &&
  fin_stAt ((Site.fld st j).pc + 33) (fin_fsrcs st j 0) &&
  fin_stAt ((Site.fld st j).pc + 34) (fin_fsrcs st j 1) &&
  decide ((Site.fst st j 0 0).pc = (Site.fld st j).pc + 33) &&
  decide ((Site.fst st j 1 0).pc = (Site.fld st j).pc + 34) &&
  Assumptions.tcLd.tcLdWait (Site.fld st j).pc &&
  (fin_keys st).all (fun r =>
    !(xWrites (fin_its st j)).contains r && !(fin_lds st j).contains r) &&
  (List.range 8).all (fun q =>
    (xWrites (fin_its st j)).contains (fin_base st j + 16 + 3 * (7 - q) + 2)) &&
  (fin_lds st j).all (· != rFp st)

/-- The facts of chunk `j` of stage `st`: the decidable ones, the run's condition is the
machine's (`finOk`), and the run leaves the half-precision words of the pairs. -/
@[expose] def fin_ChunkOk (st : Fin 2) (j : Fin 8) : Prop :=
  fin_check st j = true ∧ ∀ (o : List Value) (c : Value),
    (xCond (fin_V (fin_base st j) (rFp st) o c) (fin_its st j) ↔ finOk o c = true) ∧
    ∀ q : Fin 8, xFinal (fin_V (fin_base st j) (rFp st) o c) (fin_its st j)
      (fin_base st j + 16 + 3 * (7 - q.val) + 2) = fin_fw o c q.val

/-- Prove `fin_ChunkOk` of a chunk by evaluation. -/
macro "fin_chunk_tac" : tactic => `(tactic| (
  refine ⟨by decide +kernel, fun o c => ⟨?_, fun q => by fin_cases q <;> rfl⟩⟩
  simp only [fin_its, fin_base, fin_P, rFp, fin_items, List.range, List.range.loop,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.cons_append,
    List.nil_append, List.append_nil, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    Fin.reduceFinMk, Fin.coe_ofNat_eq_mod, Nat.reduceMod, ↓reduceIte, Nat.reduceAdd,
    Nat.reduceMul,
    Nat.reduceSub, Nat.reduceEqDiff]
  simp only [xCond, XItem.cond, OItem.cond, XItem.upd, XItem.vals, OItem.vals, List.foldl, fin_V,
    Function.update_apply, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, Nat.reduceEqDiff,
    ite_false, ite_true, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
    fin_mulF, fin_unpack_iff, finOk, chunkOk, prodV, fin_okVal_eq, List.range, List.range.loop,
    List.all_cons, List.all_nil, Bool.and_eq_true, beq_iff_eq, fin_toBool, Bool.and_true]
  constructor <;> intro h <;> simp only [h, and_self]))

theorem fin_chunk_0_0 : fin_ChunkOk 0 0 := by fin_chunk_tac
theorem fin_chunk_0_1 : fin_ChunkOk 0 1 := by fin_chunk_tac
theorem fin_chunk_0_2 : fin_ChunkOk 0 2 := by fin_chunk_tac
theorem fin_chunk_0_3 : fin_ChunkOk 0 3 := by fin_chunk_tac
theorem fin_chunk_0_4 : fin_ChunkOk 0 4 := by fin_chunk_tac
theorem fin_chunk_0_5 : fin_ChunkOk 0 5 := by fin_chunk_tac
theorem fin_chunk_0_6 : fin_ChunkOk 0 6 := by fin_chunk_tac
theorem fin_chunk_0_7 : fin_ChunkOk 0 7 := by fin_chunk_tac
theorem fin_chunk_1_0 : fin_ChunkOk 1 0 := by fin_chunk_tac
theorem fin_chunk_1_1 : fin_ChunkOk 1 1 := by fin_chunk_tac
theorem fin_chunk_1_2 : fin_ChunkOk 1 2 := by fin_chunk_tac
theorem fin_chunk_1_3 : fin_ChunkOk 1 3 := by fin_chunk_tac
theorem fin_chunk_1_4 : fin_ChunkOk 1 4 := by fin_chunk_tac
theorem fin_chunk_1_5 : fin_ChunkOk 1 5 := by fin_chunk_tac
theorem fin_chunk_1_6 : fin_ChunkOk 1 6 := by fin_chunk_tac
theorem fin_chunk_1_7 : fin_ChunkOk 1 7 := by fin_chunk_tac

theorem fin_chunk (st : Fin 2) (j : Fin 8) : fin_ChunkOk st j := by
  fin_cases st <;> fin_cases j
  exacts [fin_chunk_0_0, fin_chunk_0_1, fin_chunk_0_2, fin_chunk_0_3, fin_chunk_0_4,
    fin_chunk_0_5, fin_chunk_0_6, fin_chunk_0_7, fin_chunk_1_0, fin_chunk_1_1, fin_chunk_1_2,
    fin_chunk_1_3, fin_chunk_1_4, fin_chunk_1_5, fin_chunk_1_6, fin_chunk_1_7]

/-- The decidable facts of a chunk, one by one. -/
theorem fin_parts (st : Fin 2) (j : Fin 8) :
    fin_ldAt (Site.fld st j).pc (fin_lds st j) (rTm st j) = true ∧
    xCodeB kernel ((Site.fld st j).pc + 1) (fin_its st j) = true ∧
    xLocalB (fin_its st j) = true ∧
    xReadsB (rFp st :: fin_lds st j) (fin_its st j) = true ∧
    fin_stAt ((Site.fld st j).pc + 33) (fin_fsrcs st j 0) = true ∧
    fin_stAt ((Site.fld st j).pc + 34) (fin_fsrcs st j 1) = true ∧
    (Site.fst st j 0 0).pc = (Site.fld st j).pc + 33 ∧
    (Site.fst st j 1 0).pc = (Site.fld st j).pc + 34 ∧
    Assumptions.tcLd.tcLdWait (Site.fld st j).pc = true ∧
    (∀ r ∈ fin_keys st, r ∉ xWrites (fin_its st j) ∧ r ∉ fin_lds st j) ∧
    (∀ q < 8, fin_base st j + 16 + 3 * (7 - q) + 2 ∈ xWrites (fin_its st j)) ∧
    ∀ r ∈ fin_lds st j, r ≠ rFp st := by
  have h := (fin_chunk st j).1
  simp only [fin_check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_range,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ :=
    h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

theorem fin_code_fld (st : Fin 2) (j : Fin 8) :
    kernel.code[(Site.fld st j).pc]? =
      some ⟨none, .tcLd (fin_lds st j) (rTm st j) .s32x32b none⟩ :=
  fin_ldAt_spec (fin_parts st j).1

theorem fin_code_fldW (st : Fin 2) (j : Fin 8) :
    kernel.code[(Site.fldW st j).pc]? =
      some ⟨none, .tcLd (fin_lds st j) (rTm st j) .s32x32b none⟩ :=
  fin_code_fld st j

theorem fin_wait (st : Fin 2) (j : Fin 8) : asms.any (·.tcLdWait (Site.fld st j).pc) = true :=
  List.any_eq_true.mpr ⟨_, by simp [asms, Assumptions.all], (fin_parts st j).2.2.2.2.2.2.2.2.1⟩

theorem fin_pc_fst (st : Fin 2) (j : Fin 8) (h : Fin 2) (el : Fin 4) :
    (Site.fst st j h el).pc = (Site.fld st j).pc + 33 + h.val := by
  have hp := fin_parts st j
  have e : (Site.fst st j h el).pc = (Site.fst st j h 0).pc := rfl
  rw [e]
  rcases (by omega : h.val = 0 ∨ h.val = 1) with hh | hh
  · obtain rfl : h = 0 := Fin.ext hh
    rw [hp.2.2.2.2.2.2.1]; rfl
  · obtain rfl : h = 1 := Fin.ext hh
    rw [hp.2.2.2.2.2.2.2.1]; rfl

theorem fin_code_fst (st : Fin 2) (j : Fin 8) (h : Fin 2) (el : Fin 4) :
    ∃ b w off, kernel.code[(Site.fst st j h el).pc]? =
      some ⟨none, .mem (fin_stm b w off (fin_fsrcs st j h))⟩ := by
  have hp := fin_parts st j
  rw [fin_pc_fst]
  rcases (by omega : h.val = 0 ∨ h.val = 1) with hh | hh
  · obtain rfl : h = 0 := Fin.ext hh
    exact fin_stAt_spec hp.2.2.2.2.1
  · obtain rfl : h = 1 := Fin.ext hh
    exact fin_stAt_spec hp.2.2.2.2.2.1

theorem fin_rFld (st : Fin 2) (j : Fin 8) (p : Fin 16) : rFld st j p = fin_base st j + p.val := by
  unfold rFld regAt
  rw [fin_code_fld]
  have hp := p.isLt
  simp [opRegs, fin_lds, List.getD_eq_getElem?_getD, List.getElem?_append_left, hp]

theorem fin_rFw (st : Fin 2) (j : Fin 8) (q : Fin 8) :
    rFw st j q = fin_base st j + 16 + 3 * (7 - q.val) + 2 := by
  unfold rFw regAt
  obtain ⟨b, w, off, hc⟩ := fin_code_fst st j ⟨q.val / 4, by omega⟩ 0
  rw [hc]
  fin_cases q <;> simp [opRegs, fin_stm, fin_fsrcs, opndRegs]

theorem fin_pc_ge (st : Fin 2) (j : Fin 8) : 3700 ≤ (Site.fld st j).pc := by
  fin_cases st <;> fin_cases j <;> decide

theorem fin_pc_next (st : Fin 2) (j : Fin 8) (hj : j.val + 1 < 8) :
    (Site.fld st ⟨j.val + 1, hj⟩).pc = (Site.fld st j).pc + 35 := by
  have h : ∀ st : Fin 2, ∀ j : Fin 8, j.val + 1 < 8 →
      Ref.Sites.tmemLoad.getD (24 + 8 * st.val + (j.val + 1)) 0 =
        Ref.Sites.tmemLoad.getD (24 + 8 * st.val + j.val) 0 + 35 := by decide
  exact h st j hj

theorem fin_pc_fence (st : Fin 2) : (Site.fence st).pc = (Site.fld st 7).pc + 35 := by
  fin_cases st <;> decide

theorem fin_lds_nodup (st : Fin 2) (j : Fin 8) : (fin_lds st j).Nodup :=
  List.Nodup.map (fun _ _ h => Nat.add_left_cancel h) List.nodup_range

theorem fin_its_length (st : Fin 2) (j : Fin 8) : (fin_its st j).length = 32 := rfl

theorem fin_rTm_mem (L : Launch) (g : Nat) (st : Fin 2) (j : Fin 8) :
    (rTm st j, b32 (tmem L g (256 + 128 * st.val + 16 * j.val))) ∈ setupRegs L g := by
  fin_cases st <;> fin_cases j <;> simp [setupRegs]

/-! ### The registers of the final sites -/

section Regs
variable (L : Launch) (g i tt : Nat) (aw : Value) (a : ℝ) (o : List Value) (st : Fin 2)
  (j : Fin 8)

set_option maxRecDepth 8192

theorem fin_regs_fld : regsOf L g ⟨.fld st j, i, tt, aw, a, o⟩ = fin_P1 L g i aw st := by
  simp only [regsOf, innerRegs, fin_P1, fcPair, List.append_assoc]

theorem fin_regs_fldW : regsOf L g ⟨.fldW st j, i, tt, aw, a, o⟩ =
    fin_P1 L g i aw st ++ (List.finRange 16).map fun p => (rFld st j p, o.getD p.val (b32 0)) := by
  simp only [regsOf, innerRegs, fin_P1, fcPair, List.append_assoc, List.cons_append,
    List.nil_append]

theorem fin_regs_fst (h : Fin 2) (el : Fin 4) : regsOf L g ⟨.fst st j h el, i, tt, aw, a, o⟩ =
    fin_P1 L g i aw st ++ (List.finRange 8).map fun q =>
      (rFw st j q, fin_fw o (joinValue (recipV aw) (recipV aw)) q.val) := by
  simp only [regsOf, innerRegs, fin_P1, fcPair, fw, fin_fw, List.append_assoc, List.cons_append,
    List.nil_append]

theorem fin_regs_fence : regsOf L g ⟨.fence st, i, tt, aw, a, o⟩ =
    setupRegs L g ++ itemRegs L g i ++ [(rOneF, b32 1)] := by
  simp only [regsOf, innerRegs, List.append_assoc]

end Regs

/-! ### The steps -/

/-- The wait of a hooked load whose successor a run of local steps reaches, or whose thread is
dead. -/
theorem fin_stepAt_wait {d : D} {ds : List Nat} {ta : Nat}
    (hcode : kernel.code[d.site.pc]? = some ⟨none, .tcLd ds ta .s32x32b none⟩)
    (hwait : ∀ {t}, AtD L g d t → Inv L g d →
      asms.any (·.tcLdWait t.pc) = true ∧ t.sub ≠ 0)
    (hstep : ∀ {t}, AtD L g d t → Inv L g d →
      (∃ d' n t', next L g d ⟨d.site.pc, .tc .waitLd⟩ = some (some d') ∧
        run kernel asms L g n { PTX.next t with sub := 0 } = some t' ∧ AtD L g d' t' ∧
        Inv L g d') ∨
      (next L g d ⟨d.site.pc, .tc .waitLd⟩ = none ∧
        Core.Machine.Dead (K := kernel) (A := asms) (L := L) (g := g)
          { PTX.next t with sub := 0 })) :
    (machine L g).StepAt d where
  site := fun _ => ⟨_, hcode, rfl, fun _ _ => rfl⟩
  step := by
    intro t e u ins ha hi hc hf
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    obtain ⟨hw, hsub⟩ := hwait ha hi
    obtain ⟨rfl, rfl⟩ := fires_tcLd_wait hw hsub hf
    rcases hstep ha hi with ⟨d', n, t', hn, hr, ha', hi'⟩ | ⟨hn, hd⟩
    · exact .inl (.inr ⟨d', t', hn, run_rtg hr,
        SiteMachine.good_of_atD (C := machine L g) ha' hi'⟩)
    · exact .inr ⟨hn, hd⟩

/-- **A final load**: it loads the stage's columns `256 + 128 st + 16 j …` and stays at the
instruction for its implicit wait, with the loaded words as the chunk. -/
theorem step_fld (st : Fin 2) (j : Fin 8) (d : D) (hs : d.site = .fld st j) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_tcLdLoad (fin_code_fld st j) (fun _ _ => rfl) (fun _ h => by cases h) ?_ ?_
  · intro t hat _
    have hreg := hat.2.2.2.2
    rw [fin_regs_fld, fin_holds_iff] at hreg
    refine ⟨by rw [atD_pc hat]; exact fin_wait st j, atD_sub hat,
      tmem L g (256 + 128 * st.val + 16 * j.val),
      hreg _ (List.mem_append_left _ (List.mem_append_left _ (fin_rTm_mem L g st j))), ?_⟩
    have hk : kOf L g < 4 := Nat.mod_lt _ (by decide)
    have := st.isLt
    have := j.isLt
    simp only [tmem]
    omega
  · intro t ad vals hat hi _ hlen
    have hreg := hat.2.2.2.2
    rw [fin_regs_fld] at hreg
    have hP := fin_parts st j
    obtain ⟨-, -, hacc, hfl⟩ := fin_setRegs_skel (PTX.next t) (fin_lds st j) vals
    have hpc0 : t.pc = (Site.fldW st j).pc := atD_pc hat
    refine Step.Post.here (d' := (⟨.fldW st j, i, tt, aw, a, vals⟩ : D)) rfl
      ⟨hpc0, rfl, hacc.trans (atD_acc (t := t) hat), hfl.trans (atD_fault (t := t) hat),
        ?_⟩ (by inv_tac hi)
    show Holds (setRegs (PTX.next t) (fin_lds st j) vals).regs _
    rw [fin_regs_fldW, fin_holds_append]
    refine ⟨fin_holds_frame hreg fun r hr => ?_, ?_⟩
    · rw [fin_keys_eq] at hr
      exact fin_setRegs_other _ _ _ (hP.2.2.2.2.2.2.2.2.2.1 r hr).2
    · rw [fin_holds_iff]
      intro p hp
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp
      have hq := fin_setRegs_get (PTX.next t) (fin_lds st j) vals (fin_lds_nodup st j) hlen q
        (by simp [fin_lds])
      simp only [fin_lds, List.getElem_map, List.getElem_range] at hq
      rw [fin_rFld]
      exact hq

/-- **The wait of a final load**: the packs, products, unpacks and conversions of the chunk
reach its first store when they succeed (`finOk`); otherwise the thread is dead. -/
theorem step_fldW (st : Fin 2) (j : Fin 8) (d : D) (hs : d.site = .fldW st j) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine fin_stepAt_wait (fin_code_fldW st j)
    (fun hat _ => ⟨by rw [atD_pc hat]; exact fin_wait st j,
      by rw [atD_sub hat]; simp [Site.sub]⟩) ?_
  intro t hat hi
  have hP := fin_parts st j
  have hC := (fin_chunk st j).2 o (joinValue (recipV aw) (recipV aw))
  have hreg := hat.2.2.2.2
  rw [fin_regs_fldW, fin_holds_append] at hreg
  have hpc : ({ PTX.next t with sub := 0 } : TState).pc = (Site.fld st j).pc + 1 := by
    simp only [PTX.next, atD_pc hat]; rfl
  have hd : ∀ r ∈ rFp st :: fin_lds st j, ({ PTX.next t with sub := 0 } : TState).regs r =
      some (fin_V (fin_base st j) (rFp st) o (joinValue (recipV aw) (recipV aw)) r) := by
    intro r hr
    simp only [PTX.next]
    simp only [fin_holds_iff] at hreg
    rcases List.mem_cons.mp hr with rfl | hr
    · rw [hreg.1 (rFp st, joinValue (recipV aw) (recipV aw))
        (List.mem_append_right _ (by simp))]
      simp [fin_V]
    · have hne := hP.2.2.2.2.2.2.2.2.2.2.2 r hr
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      have hp16 := List.mem_range.mp hp
      have h2 := hreg.2 (rFld st j ⟨p, hp16⟩, o.getD p (b32 0))
        (List.mem_map.mpr ⟨⟨p, hp16⟩, List.mem_finRange _, rfl⟩)
      rw [fin_rFld] at h2
      rw [h2]
      simp [fin_V, hne]
  have hx := xRun (K := kernel) (A := asms) (L := L) (g := g) (fin_its st j)
    (fin_V (fin_base st j) (rFp st) o (joinValue (recipV aw) (recipV aw)))
    (rFp st :: fin_lds st j) { PTX.next t with sub := 0 } (by rw [hpc]; exact hP.2.1)
    (atD_fault (t := t) hat) hd hP.2.2.2.1 (fin_xReq _ _ _ _ _) hP.2.2.1
    (fin_xrules L g _ _ _ _ _ _ (by rw [hpc]; have := fin_pc_ge st j; omega)
      fun _ h => h)
  by_cases hok : finOk o (joinValue (recipV aw) (recipV aw)) = true
  · obtain ⟨t', hrun, hpc', hsub', hacc', hf', hfr, hw⟩ := hx.1 (hC.1.2 hok)
    refine .inl ⟨(⟨.fst st j 0 0, i, tt, aw, a, o⟩ : D), _, t', ?_, hrun,
      ⟨?_, ?_, ?_, ?_, ?_⟩,
      by inv_tac hi⟩
    · simp [next, fcPair, hok]
    · rw [hpc', hpc, fin_its_length, fin_pc_fst]; rfl
    · rw [hsub']; rfl
    · rw [hacc']; exact atD_acc (t := t) hat
    · rw [hf']; exact atD_fault (t := t) hat
    · rw [fin_regs_fst, fin_holds_append]
      refine ⟨fin_holds_frame hreg.1 fun r hr => ?_, ?_⟩
      · rw [fin_keys_eq] at hr
        rw [hfr r (hP.2.2.2.2.2.2.2.2.2.1 r hr).1]
        rfl
      · rw [fin_holds_iff]
        intro p hp
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp
        rw [fin_rFw, hw _ (List.mem_append_left _ (hP.2.2.2.2.2.2.2.2.2.2.1 q.val q.isLt)),
          hC.2 q]
  · refine .inr ⟨by simp [next, fcPair, hok], hx.2 fun h => hok (hC.1.1 h)⟩

theorem fin_fsrcs_length (st : Fin 2) (j : Fin 8) (h : Fin 2) : (fin_fsrcs st j h).length = 4 :=
  rfl

/-- The registers of the next chunk's load or of the fence are among a store's. -/
theorem fin_holds_P1 {R : Nat → Option Value} {L : Launch} {g i : Nat} {aw : Value}
    {st : Fin 2} {l : List (Nat × Value)} (h : Holds R (fin_P1 L g i aw st ++ l)) :
    Holds R (fin_P1 L g i aw st) ∧
      Holds R (setupRegs L g ++ itemRegs L g i ++ [(rOneF, b32 1)]) := by
  rw [fin_holds_append] at h
  refine ⟨h.1, ?_⟩
  have h1 := h.1
  rw [fin_holds_iff] at h1 ⊢
  intro p hp
  apply h1
  simp only [fin_P1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
  tauto

/-- **An element of a final store**: the next element, the chunk's second store, the next
chunk's load or the proxy fence follows. -/
theorem step_fst (st : Fin 2) (j : Fin 8) (h : Fin 2) (el : Fin 4) (d : D)
    (hs : d.site = .fst st j h el) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  obtain ⟨b, w, off, hc⟩ := fin_code_fst st j h el
  by_cases hel : el.val + 1 < 4
  · refine stepAt_vecStore (dMid := (⟨.fst st j h ⟨el.val + 1, hel⟩, i, tt, aw, a, o⟩ : D))
      (d' := (⟨.fst st j h el, i, tt, aw, a, o⟩ : D)) (path := []) hc rfl rfl (fun _ _ => rfl)
      checkCodeTable_nil ?_ ?_
    · intro t e hat hi _ _
      have hsub : t.sub = el.val := atD_sub hat
      refine ⟨by simp [machine, next, hel], ⟨by rw [atD_pc hat]; rfl, by simp [hsub, Site.sub],
        atD_acc (t := t) hat, atD_fault (t := t) hat, ?_⟩, by inv_tac hi⟩
      have hreg := hat.2.2.2.2
      rw [fin_regs_fst] at hreg ⊢
      exact hreg
    · intro t e hat _ hn _
      have hsub : t.sub = el.val := atD_sub hat
      simp only [fin_stm, fin_fsrcs_length, hsub] at hn
      omega
  · obtain rfl : el = 3 := Fin.ext (by omega)
    have hpc := fin_pc_fst st j h 3
    have hrs := fin_regs_fst L g i tt aw a o st j h 3
    rcases (by omega : h.val = 0 ∨ h.val = 1) with hh | hh
    · obtain rfl : h = 0 := Fin.ext hh
      refine stepAt_vecStore (dMid := (⟨.fst st j 0 3, i, tt, aw, a, o⟩ : D))
        (d' := (⟨.fst st j 1 0, i, tt, aw, a, o⟩ : D)) (path := []) hc rfl rfl
        (fun _ _ => rfl) checkCodeTable_nil ?_ ?_
      · intro t e hat _ hn _
        have hsub : t.sub = 3 := atD_sub hat
        simp only [fin_stm, fin_fsrcs_length, hsub] at hn
        omega
      · intro t e hat hi _ _
        have hreg := hat.2.2.2.2
        rw [hrs] at hreg
        refine ⟨by simp [machine, next], _, rfl, ⟨?_, rfl, atD_acc (t := t) hat,
          atD_fault (t := t) hat, ?_⟩, by inv_tac hi⟩
        · show t.pc + 1 = _
          rw [atD_pc hat, hpc, fin_pc_fst]; rfl
        · show Holds t.regs _
          rw [fin_regs_fst]
          exact hreg
    · obtain rfl : h = 1 := Fin.ext hh
      by_cases hj : j.val + 1 < 8
      · refine stepAt_vecStore (dMid := (⟨.fst st j 1 3, i, tt, aw, a, o⟩ : D))
          (d' := (⟨.fld st ⟨j.val + 1, hj⟩, i, tt, aw, a, o⟩ : D)) (path := []) hc rfl rfl
          (fun _ _ => rfl) checkCodeTable_nil ?_ ?_
        · intro t e hat _ hn _
          have hsub : t.sub = 3 := atD_sub hat
          simp only [fin_stm, fin_fsrcs_length, hsub] at hn
          omega
        · intro t e hat hi _ _
          have hreg := hat.2.2.2.2
          rw [hrs] at hreg
          refine ⟨by simp [machine, next, hj], _, rfl, ⟨?_, rfl, atD_acc (t := t) hat,
            atD_fault (t := t) hat, ?_⟩, by inv_tac hi⟩
          · show t.pc + 1 = _
            rw [atD_pc hat, hpc, fin_pc_next st j hj]; rfl
          · show Holds t.regs _
            rw [fin_regs_fld]
            exact (fin_holds_P1 hreg).1
      · obtain rfl : j = 7 := Fin.ext (by omega)
        refine stepAt_vecStore (dMid := (⟨.fst st 7 1 3, i, tt, aw, a, o⟩ : D))
          (d' := (⟨.fence st, i, tt, aw, a, o⟩ : D)) (path := []) hc rfl rfl
          (fun _ _ => rfl) checkCodeTable_nil ?_ ?_
        · intro t e hat _ hn _
          have hsub : t.sub = 3 := atD_sub hat
          simp only [fin_stm, fin_fsrcs_length, hsub] at hn
          omega
        · intro t e hat hi _ _
          have hreg := hat.2.2.2.2
          rw [hrs] at hreg
          refine ⟨by simp [machine, next], _, rfl, ⟨?_, rfl, atD_acc (t := t) hat,
            atD_fault (t := t) hat, ?_⟩, by inv_tac hi⟩
          · show t.pc + 1 = _
            rw [atD_pc hat, hpc, fin_pc_fence]; rfl
          · show Holds t.regs _
            rw [fin_regs_fence]
            exact (fin_holds_P1 hreg).2

end

end

end PTX.Kernels.FlashAttn4Fwd.Proof.Correction

-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Correction
public import Kernels.TmlFa4Fwd.Assumptions.Transparency
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
public import Kernels.TmlFa4Fwd.Data.Shard6Code
import Kernels.TmlFa4Fwd.Proof.Cert.Paths6
public import Kernels.TmlFa4Fwd.Data.Paths6Code
import Kernels.TmlFa4Fwd.Proof.Cert.Regs
public import Lemmas.Hw.Register.RegisterFrame
public import Lemmas.V5.Cert.ShardLookup
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.V5.SiteStep.Tc
public import Lemmas.V5.SiteStep.Tma
public import Lemmas.V5.Step.Combinators
public import Lemmas.V5.Step.OutRun
import Tactics.PccClose
import Mathlib.Tactic.FinCases
public import Lemmas.V5.Cert.SymExec
public import Lemmas.V5.Cert.UnrollCheck
public import Kernels.TmlFa4Fwd.Proof.Ref.CorrectionControlV5Base

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Correction.Control
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Arith PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Correction
open Cert Cert.Shard6 Cert.Paths6
noncomputable section
set_option maxRecDepth 4096
local macro "pcc_corr_step" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    first
      | (pcc_unroll_step [Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
           Int.ofNat_eq_natCast, $ts,*]
         try simp only [Bool.bne_false, Bool.bne_true, Bool.false_eq_true, Bool.not_false,
           Bool.not_true, ↓reduceIte, Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow,
           Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]
         try (first
           | (apply execPath_ite_true; on_goal 1 =>
               (simp_all [PTX.compare, corr_mod32_mod64, corr_mod64_mod32_lit, corr_mod32_mod64_lit,
                  Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
                  corr_trunc32_idem, corr_toSigned32_trunc,
                  ge_iff_le, Int.ofNat_inj, Bool.not_eq_true', Bool.not_eq_false',
                  Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff,
                  Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
                  decide_eq_false_iff_not, Int.not_lt, $ts,*]
                (try grind)
                done))
           | (apply execPath_ite_false; on_goal 1 =>
               (simp_all [PTX.compare, corr_mod32_mod64, corr_mod64_mod32_lit, corr_mod32_mod64_lit,
                  Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
                  corr_trunc32_idem, corr_toSigned32_trunc,
                  ge_iff_le, Int.ofNat_inj, Bool.not_eq_true', Bool.not_eq_false',
                  Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff,
                  Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
                  decide_eq_false_iff_not, Int.not_lt, $ts,*]
                (try grind)
                done))
           | (apply option_some_ite_true; on_goal 1 =>
               (simp_all [PTX.compare, corr_mod32_mod64, corr_mod64_mod32_lit, corr_mod32_mod64_lit,
                  Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
                  corr_trunc32_idem, corr_toSigned32_trunc,
                  ge_iff_le, Int.ofNat_inj, Bool.not_eq_true', Bool.not_eq_false',
                  Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff,
                  Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
                  decide_eq_false_iff_not, Int.not_lt, $ts,*]
                (try grind)
                done))
           | (apply option_some_ite_false; on_goal 1 =>
               (simp_all [PTX.compare, corr_mod32_mod64, corr_mod64_mod32_lit, corr_mod32_mod64_lit,
                  Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
                  corr_trunc32_idem, corr_toSigned32_trunc,
                  ge_iff_le, Int.ofNat_inj, Bool.not_eq_true', Bool.not_eq_false',
                  Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff,
                  Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
                  decide_eq_false_iff_not, Int.not_lt, $ts,*]
                (try grind)
                done)))
         try simp only [PTX.skip])
      | (apply execPath_cons_selp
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
         (try simp only [PTX.V5.Tactics.reduceInsReg]))
      | (apply execPath_cons_div_s32_ok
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
         (on_goal 1 =>
           (simp only [r32, i32, w32, b32, ctaW, headsW, paramW, laneW,
              scmp, scmpi, shl, shrs, sel, min32, mul32, add32, sub32, xor32, not32, sdiv, fdiv,
              corr_mod32_mod64, corr_trunc32_idem, corr_toSigned32_trunc, corr_trunc32_ite,
              Bool.false_eq_true, ↓reduceIte, Nat.mod_mod, BitVec.toNat_ofNat,
              Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; first | rfl | assumption))
         (try simp only [PTX.V5.Tactics.reduceInsReg]))))
local macro "pcc_corr" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try rw [execPath_all_eq_nil (by decide)]
    try dsimp only [HAppend.hAppend, Append.append, List.append, List.take, List.drop, $ts,*]
    try pcc_over_init
    (repeat pcc_corr_step [$ts,*])
    try rfl))
local macro "over_fresh" : tactic =>
  `(tactic| exact fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp
    (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr))
/-! ### Group A: Start sites (`setmax`, `bar1`, `arr 0`, `arr 1`) -/

theorem stepAt_setmax {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.setmax, v, k⟩ := by
  refine ⟨fun _ => ⟨_, Shard6.code_setMaxReg_4, rfl, rfl⟩, ?_⟩
  intro t e u ins hat hi hc hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨inst, he, ho⟩ := site_set_max_reg hc Shard6.code_setMaxReg_4 (by decide) hf
  obtain rfl := Option.some.inj ho.symm
  refine .inl (.inr ⟨⟨.bar1, v, 0⟩, PTX.next t, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
  exact ⟨by simp [PTX.next, hat.1, Site.pc], hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1,
    hat.2.2.2.2.2⟩

theorem stepAt_bar1 {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.bar1, v, k⟩ := by
  refine stepAtL_of_post Shard6.code_bar_14 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  have hu := fires_barSyncN_cont hf
  subst hu
  refine PostL.lands (path := Paths6.path_entry_854) rfl Paths6.path_entry_854_ok ?_
  have hpc : (PTX.next t).pc = 7748 := by simp [PTX.next, hat.1, Site.pc]
  have hflt : (PTX.next t).fault = none := hat.2.2.2.1
  have hsb : (PTX.next t).regs 2535 = some (b32 L.sharedBase) :=
    rStart_eq.2.2.2.1 ▸ hat.2.2.2.2.1.2.2.2.1
  have hbatch : (PTX.next t).regs 7277 = some (b32 p.batch) :=
    reg_of_dst hat.2.2.2.2.2
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · pcc_corr [Paths6.path_entry_854, hpc, hflt, hsb, b32, w32, sbW, tidW, rowW, sbi,
      truncBits, addi, andi, r32, i32]
  · refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, ?_, ?_, ?_, ?_⟩
    · exact startRegs_frame hat.2.2.2.2.1 (by over_fresh)
    · refine ⟨?_, ?_, ?_⟩
      · rw [dstRegAt_mem (r := 1612) (by decide)]
        simp [w32, tidW, corr_trunc32_ofNat]
      · rw [dstRegAt_mem (r := 1613) (by decide)]
        simp [w32, rowW, tidW, andi, r32, i32, corr_trunc32_ofNat]
      · rw [dstRegAt_mem (r := 1614) (by decide)]
        simp [sbi, sbW, addi, r32, i32]
        simpa [Nat.reducePow] using (corr_trunc32_add_ofNat L.sharedBase 96).symm
    · rw [dstRegAt_mem (r := 7277) (by decide)]
      simpa [PTX.V5.Tactics.reduceToRegsOver, toRegsOver_nil] using hbatch
    · rw [dstRegAt_mem (r := 5868) (by decide)]
      simp [w32, i32, corr_trunc32_ofNat]

theorem stepAt_arr {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (j : Fin 2) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.arr j, v, k⟩ := by
  fin_cases j
  · refine stepAtL_of_post Shard6.code_mbarArrive_18 rfl rfl ?_
    intro t e u hat hi hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    have hu := fires_mbarArrive_cont hf; subst hu
    refine PostL.lands (path := Paths6.path_entry_855) rfl Paths6.path_entry_855_ok ?_
    have hpc : (PTX.next (mbarStateDest t (some 8985))).pc = 7753 := by
      simp [PTX.next, hat.1, Site.pc]
    have hflt : (PTX.next (mbarStateDest t (some 8985))).fault = none := hat.2.2.2.1
    have hsb : (PTX.next (mbarStateDest t (some 8985))).regs 2535 = some (b32 L.sharedBase) := by
      rw [PTX.next, mbarStateDest_regs_ne (some 8985) (fun d hd => by cases hd; decide)]
      exact rStart_eq.2.2.2.1 ▸ hat.2.2.2.2.1.2.2.2.1
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · pcc_corr [Paths6.path_entry_855, hpc, hflt, hsb, b32, sbi, w32, sbW, addi, r32, i32]
    · refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · exact startRegs_frame hat.2.2.2.2.1 (fun r hr =>
          (toRegsOver_of_fresh (List.all_eq_true.mp
            (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
            (mbarStateDest_regs_ne (some 8985) (fun d hd => by cases hd; fin_cases hr <;> decide)))
      · exact rowBase_frame hat.2.2.2.2.2.1 (fun r hr =>
          (toRegsOver_of_fresh (List.all_eq_true.mp
            (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
            (mbarStateDest_regs_ne (some 8985) (fun d hd => by cases hd; fin_cases hr <;> decide)))
      · rw [dstRegAt_mem (r := 1615) (by decide)]
        simp only [PTX.V5.Tactics.reduceToRegsOver, sbi, sbW, addi, r32, i32
          ]
      · exact reg_frame (pc := 7745) (r := 7277) hat.2.2.2.2.2.2.1 (by
          simp only [PTX.V5.Tactics.reduceToRegsOver]
          exact mbarStateDest_regs_ne (r := 7277) (some 8985) (fun d hd => by cases hd; decide))
      · exact reg_frame (pc := 7751) (r := 5868) hat.2.2.2.2.2.2.2 (by
          simp only [PTX.V5.Tactics.reduceToRegsOver]
          exact mbarStateDest_regs_ne (r := 5868) (some 8985) (fun d hd => by cases hd; decide))
  · refine stepAtL_of_post Shard6.code_mbarArrive_19 rfl rfl ?_
    intro t e u hat hi hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    have hu := fires_mbarArrive_cont hf; subst hu
    have hpc : (PTX.next (mbarStateDest t (some 8986))).pc = 7755 := by
      simp [PTX.next, hat.1, Site.pc]
    have hflt : (PTX.next (mbarStateDest t (some 8986))).fault = none := hat.2.2.2.1
    have hbatch : (PTX.next (mbarStateDest t (some 8986))).regs 7277 = some (b32 p.batch) := by
      rw [PTX.next, mbarStateDest_regs_ne (some 8986) (fun d hd => by cases hd; decide)]
      exact reg_of_dst hat.2.2.2.2.2.2.2.1
    have hcuq : (PTX.next (mbarStateDest t (some 8986))).regs 7506 = some (b64 p.cuQBase) := by
      rw [PTX.next, mbarStateDest_regs_ne (some 8986) (fun d hd => by cases hd; decide)]
      exact rStart_eq.2.2.2.2.2.2.2.2.2.2 ▸ hat.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2
    by_cases hgt : scmp .gt .s (laneW L g) (BitVec.ofNat 64 p.batch) = true
    · refine PostL.lands (path := Paths6.path_entry_856)
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, passStart, D.ite, scAt, hgt, D.mk', Control.erase]; rfl)
        Paths6.path_entry_856_ok ?_
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · pcc_corr [Paths6.path_entry_856, hpc, hflt, hbatch,
          b32, w32, laneW, paramW, scmp, r32, i32, truncBits, hgt]
      · refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, ?_, ?_, ?_, ?_⟩
        · exact startRegs_frame hat.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
              (mbarStateDest_regs_ne (some 8986)
                (fun d hd => by cases hd; fin_cases hr <;> decide)))
        · refine ⟨rowBase_frame hat.2.2.2.2.2.1 (fun r hr =>
              (toRegsOver_of_fresh (List.all_eq_true.mp
                (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
                (mbarStateDest_regs_ne (some 8986)
                  (fun d hd => by cases hd; fin_cases hr <;> decide))),
            reg_frame (pc := 7753) (r := 1615) hat.2.2.2.2.2.2.1 (by
              simp only [PTX.V5.Tactics.reduceToRegsOver, PTX.next]
              exact mbarStateDest_regs_ne (r := 1615) (some 8986)
                (fun d hd => by cases hd; decide)),
            by rw [dstRegAt_mem (r := 1616) (by decide)]
               simp [w32, laneW, corr_trunc32_ofNat]⟩
        · exact reg_frame (pc := 7745) (r := 7277) hat.2.2.2.2.2.2.2.1 (by
            simp only [PTX.V5.Tactics.reduceToRegsOver, PTX.next]
            exact mbarStateDest_regs_ne (r := 7277) (some 8986) (fun d hd => by cases hd; decide))
        · rw [dstRegAt_mem (r := 7267) (by decide)]
          simp [w32, i32, corr_trunc32_ofNat]
    · have hgt' : scmp .gt .s (laneW L g) (BitVec.ofNat 64 p.batch) = false := by
        cases h : scmp .gt .s (laneW L g) (BitVec.ofNat 64 p.batch) <;> simp_all
      refine PostL.lands (path := Paths6.path_entry_856 ++ Paths6.path_entry_857)
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, passStart, D.ite, hgt', D.mk', Control.erase]; rfl)
        (Step.checkCodeTable_append Paths6.path_entry_856_ok Paths6.path_entry_857_ok) ?_
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · pcc_corr [Paths6.path_entry_856, Paths6.path_entry_857, hpc, hflt, hbatch, hcuq,
          b32, b64, w32, laneW, paramW, scmp, addrU, r32, i32, truncBits, hgt']
      · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
        · exact startRegs_frame hat.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
              (mbarStateDest_regs_ne (some 8986)
                (fun d hd => by cases hd; fin_cases hr <;> decide)))
        · refine ⟨rowBase_frame hat.2.2.2.2.2.1 (fun r hr =>
              (toRegsOver_of_fresh (List.all_eq_true.mp
                (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
                (mbarStateDest_regs_ne (some 8986)
                  (fun d hd => by cases hd; fin_cases hr <;> decide))),
            reg_frame (pc := 7753) (r := 1615) hat.2.2.2.2.2.2.1 (by
              simp only [PTX.V5.Tactics.reduceToRegsOver, PTX.next]
              exact mbarStateDest_regs_ne (r := 1615) (some 8986)
                (fun d hd => by cases hd; decide)),
            by rw [dstRegAt_mem (r := 1616) (by decide)]
               simp [w32, laneW,
                 corr_trunc32_ofNat]⟩
        · exact reg_frame (pc := 7745) (r := 7277) hat.2.2.2.2.2.2.2.1 (by
            simp only [PTX.V5.Tactics.reduceToRegsOver, PTX.next]
            exact mbarStateDest_regs_ne (r := 7277) (some 8986) (fun d hd => by cases hd; decide))
        · rw [dstRegAt_mem (r := 8988) (by decide)]
          simp [addrU, laneW, r32, i32,
            truncBits]

/-! ### Group B: Rescale loop (`rbar`, `rscale`, `rvote`, `rld`, `rldw`, `rst`, `rwait`, `rarr`) -/

private def rldDstDisjoint (st : Fin 2) (c : Fin 8) : Bool :=
  match sAt (Site.rld st c).pc with
  | some ⟨none, .tcLd ds _ .s32x32b none⟩ => kRescaleAll.all (!ds.contains ·)
  | _ => false

private theorem rldDstDisjoint_all : ∀ (st : Fin 2) (c : Fin 8), rldDstDisjoint st c = true := by
  decide +kernel

private def rldwSpanCheck (st : Fin 2) (c : Fin 8) : Bool :=
  let a := rldPc st c + 1
  let b := rstPc st c
  ((Shard6.shardCode.drop (a - 7744)).take (b - a)).all (safeLocal kRescaleAll)

private theorem rldwSpanCheck_all : ∀ (st : Fin 2) (c : Fin 8), rldwSpanCheck st c = true := by
  decide +kernel

theorem stepAt_rbar {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (st : Fin 2) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.rbar st, v, k⟩ := by
  fin_cases st
  · refine ⟨fun _ => ⟨_, Shard6.code_bar_17, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_bar_17)
    have hu := fires_barSyncN_cont hf; subst hu
    refine .inl (.inr ⟨⟨.rscale 0, v, 0⟩, PTX.next t, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
    exact ⟨by simp [PTX.next, hat.1, Site.pc], hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1,
      hat.2.2.2.2.2⟩
  · refine ⟨fun _ => ⟨_, Shard6.code_bar_18, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_bar_18)
    have hu := fires_barSyncN_cont hf; subst hu
    refine .inl (.inr ⟨⟨.rscale 1, v, 0⟩, PTX.next t, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
    exact ⟨by simp [PTX.next, hat.1, Site.pc], hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1,
      hat.2.2.2.2.2⟩

private theorem rescaleSiteRegs_frame {p : Params} {L : Launch} {g : Nat} {v : V} {t t' : TState}
    (hst : StartRegs p L g t)
    (hsr : RoleLaneRegs L g t ∧ TileRegs p L g v t ∧ RoundRegs L g v.trip t ∧
      t.regs (dstRegAt 7955) = some (w32 v.sc.c0) ∧
      t.regs (dstRegAt 7957) = some (w32 (sub32 v.sc.c1 v.sc.c0)) ∧
      t.regs (dstRegAt 7970) = some (w32 (shl (rowOff p L g v.sc) 8)))
    (heq : ∀ r ∈ kRescaleAll, t'.regs r = t.regs r) :
    StartRegs p L g t' ∧
    RoleLaneRegs L g t' ∧ TileRegs p L g v t' ∧ RoundRegs L g v.trip t' ∧
    t'.regs (dstRegAt 7955) = some (w32 v.sc.c0) ∧
    t'.regs (dstRegAt 7957) = some (w32 (sub32 v.sc.c1 v.sc.c0)) ∧
    t'.regs (dstRegAt 7970) = some (w32 (shl (rowOff p L g v.sc) 8)) := by
  refine ⟨startRegs_frame hst (fun r hr => heq r (by fin_cases hr <;> decide)),
    roleLane_frame hsr.1 (fun r hr => heq r (by fin_cases hr <;> decide)),
    tileRegs_frame hsr.2.1 (fun r hr => heq r (by fin_cases hr <;> decide)),
    roundRegs_frame hsr.2.2.1 (fun r hr => heq r (by fin_cases hr <;> decide)),
    reg_frame hsr.2.2.2.1 (heq 1634 (by decide)),
    reg_frame hsr.2.2.2.2.1 (heq 1635 (by decide)),
    reg_frame hsr.2.2.2.2.2 (heq 5967 (by decide))⟩

theorem stepAt_rscale {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (st : Fin 2) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.rscale st, v, k⟩ := by
  fin_cases st
  · refine ⟨fun _ => ⟨_, Shard6.code_load_92, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_92)
    obtain ⟨acc, bs, rfl, rfl⟩ := fires_load32_cont rfl rfl rfl rfl rfl rfl rfl hf
    cases hrb : rebuild 3 bs with
    | error f =>
      exact .inl (.inr ⟨⟨.rvote 0, v, 0⟩, _, rfl, .refl,
        .inr (faultAt_of_fault (afterLoad_err hat.2.1 hat.2.2.1 hrb))⟩)
    | ok val =>
      rw [afterLoad_ok hat.2.1 hat.2.2.1 hrb]
      refine step_of_span (a := 8008) (b := 8009) (keep := kRescaleAll) rfl
        (by decide) (by decide) (by decide) (by decide +kernel)
        (by simp [PTX.next, setReg, hat.1, Site.pc]) hat.2.2.2.1 (.inl rfl)
        (fun t' hpc' hsub' hacc' hf' hregs => ?_)
      have hfr := rescaleSiteRegs_frame hat.2.2.2.2.1 hat.2.2.2.2.2 (fun r hr =>
        (hregs r hr).trans (setReg_regs_ne (by fin_cases hr <;> decide)))
      exact ⟨hpc', hsub'.trans hat.2.1, hacc'.trans hat.2.2.1, hf', hfr.1, hfr.2⟩
  · refine ⟨fun _ => ⟨_, Shard6.code_load_93, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_93)
    obtain ⟨acc, bs, rfl, rfl⟩ := fires_load32_cont rfl rfl rfl rfl rfl rfl rfl hf
    cases hrb : rebuild 3 bs with
    | error f =>
      exact .inl (.inr ⟨⟨.rvote 1, v, 0⟩, _, rfl, .refl,
        .inr (faultAt_of_fault (afterLoad_err hat.2.1 hat.2.2.1 hrb))⟩)
    | ok val =>
      rw [afterLoad_ok hat.2.1 hat.2.2.1 hrb]
      refine step_of_span (a := 8227) (b := 8228) (keep := kRescaleAll) rfl
        (by decide) (by decide) (by decide) (by decide +kernel)
        (by simp [PTX.next, setReg, hat.1, Site.pc]) hat.2.2.2.1 (.inl rfl)
        (fun t' hpc' hsub' hacc' hf' hregs => ?_)
      have hfr := rescaleSiteRegs_frame hat.2.2.2.2.1 hat.2.2.2.2.2 (fun r hr =>
        (hregs r hr).trans (setReg_regs_ne (by fin_cases hr <;> decide)))
      exact ⟨hpc', hsub'.trans hat.2.1, hacc'.trans hat.2.2.1, hf', hfr.1, hfr.2⟩

theorem stepAt_rld {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (st : Fin 2) (c : Fin 8) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.rld st c, v, k⟩ := by
  obtain ⟨ds, ta, hcode, hw⟩ := rld_code st c
  refine ⟨fun _ => ⟨_, hcode, rfl, rfl⟩, ?_⟩
  intro t e u ins hat hi hc hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  obtain ⟨a, vals, _, rfl, rfl⟩ := fires_tcLd_wait0_cont (hat.1 ▸ hw) hat.2.1 hf
  have hdisj : ∀ r ∈ kRescaleAll, r ∉ ds := by
    have hck := rldDstDisjoint_all st c
    unfold rldDstDisjoint at hck
    cases hs : sAt (Site.rld st c).pc with
    | none => simp [hs] at hck
    | some ins' =>
      have heq := Option.some.inj ((sAt_kernel hs).symm.trans hcode)
      subst heq
      simp only [hs, List.all_eq_true, Bool.not_eq_true'] at hck
      intro r hr hmem
      have h1 := hck r hr
      simp [hmem] at h1
  have hfr := rescaleSiteRegs_frame hat.2.2.2.2.1 hat.2.2.2.2.2 (fun r hr =>
    setRegs_regs_notMem (t := PTX.next t) (vals := vals) (hdisj r hr))
  refine .inl (.inr ⟨⟨.rldw st c, v, 1⟩, _, rfl, .refl, .inl ⟨?_, .inr rfl⟩⟩)
  exact ⟨hat.1, rfl, (setRegs_skel (PTX.next t) ds vals).2.2.1.trans hat.2.2.1,
    (setRegs_skel (PTX.next t) ds vals).2.2.2.trans hat.2.2.2.1, hfr.1, hfr.2⟩

theorem stepAt_rldw {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (st : Fin 2) (c : Fin 8) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.rldw st c, v, k⟩ := by
  obtain ⟨ds, ta, hcode, hw⟩ := rld_code st c
  refine ⟨fun _ => ⟨_, hcode, rfl, rfl⟩, ?_⟩
  intro t e u ins hat hi hc hf
  rcases hi with rfl | rfl
  · exact .inl (.inl rfl)
  · obtain rfl := Option.some.inj (hc.symm.trans hcode)
    obtain ⟨rfl, rfl⟩ := fires_tcLd_wait1_cont (hat.1 ▸ hw) hat.2.1 hf
    have ha : 7746 ≤ rldPc st c + 1 := by simp only [rldPc]; split <;> omega
    have hab : rldPc st c + 1 ≤ rstPc st c := by simp only [rstPc]; split <;> omega
    have hb : rstPc st c ≤ 9206 := by simp only [rstPc, rldPc]; split <;> omega
    refine step_of_span (a := rldPc st c + 1) (b := rstPc st c) (keep := kRescaleAll) rfl
      ha hab hb (rldwSpanCheck_all st c) (by simp [PTX.next, hat.1, Site.pc])
      hat.2.2.2.1 (.inl rfl) (fun t' hpc' hsub' hacc' hf' hregs => ?_)
    have hfr := rescaleSiteRegs_frame hat.2.2.2.2.1 hat.2.2.2.2.2 hregs
    exact ⟨hpc', hsub', hacc'.trans hat.2.2.1, hf', hfr.1, hfr.2⟩

theorem stepAt_rst {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (st : Fin 2) (c : Fin 8) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.rst st c, v, k⟩ := by
  obtain ⟨ta, ss, hcode, hw⟩ := rst_code st c
  refine ⟨fun _ => ⟨_, hcode, rfl, rfl⟩, ?_⟩
  intro t e u ins hat hi hc hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  obtain ⟨a, vs, rfl, rfl⟩ := fires_tcSt_noWait_cont (hat.1 ▸ hw) hf
  by_cases h7 : c.val = 7
  · have hpc : (PTX.next t).pc = (Site.rwait st).pc := by
      fin_cases st <;> simp [PTX.next, hat.1, Site.pc, rstPc, rldPc, h7]
    refine .inl (.inr ⟨⟨.rwait st, v, 0⟩, PTX.next t, ?_, .refl, .inl ⟨?_, .inl rfl⟩⟩)
    · simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
        Control.V.scheduler, h7, D.mk', Control.erase]
    · exact ⟨hpc, hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1, hat.2.2.2.2.2⟩
  · have hpc : (PTX.next t).pc = (Site.rld st (c + 1)).pc := by
      fin_cases st <;> fin_cases c <;> simp_all [PTX.next, hat.1, Site.pc, rstPc, rldPc]
    refine .inl (.inr ⟨⟨.rld st (c + 1), v, 0⟩, PTX.next t, ?_, .refl, .inl ⟨?_, .inl rfl⟩⟩)
    · simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
        Control.V.scheduler, h7, D.mk', Control.erase]
    · exact ⟨hpc, hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1, hat.2.2.2.2.2⟩

theorem stepAt_rwait {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (st : Fin 2) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.rwait st, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  fin_cases st
  · refine stepAtL_of_post (rwait_code 0) rfl rfl ?_
    intro t e u hat hi hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    simp only [eventTmpl, tcTmpl, hb32, ↓reduceIte, pure, Except.pure, ofExec, Fires] at hf
    obtain ⟨rfl, hu⟩ := hf; obtain rfl := Option.some.inj hu.symm
    refine PostL.lands (path := Paths6.path_entry_906) rfl Paths6.path_entry_906_ok ?_
    have hpc : (PTX.next t).pc = 8222 := by simp [PTX.next, hat.1, Site.pc]
    have hflt : (PTX.next t).fault = none := hat.2.2.2.1
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · pcc_corr [Paths6.path_entry_906, hpc, hflt, w32, i32]
    · refine ⟨rfl, hat.2.1, hat.2.2.1, rfl,
        startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hat.2.2.2.2.2.1 (by over_fresh),
        tileRegs_frame hat.2.2.2.2.2.2.1 (by over_fresh),
        roundRegs_frame hat.2.2.2.2.2.2.2.1 (by over_fresh),
        reg_frame (pc := 7955) (r := 1634) hat.2.2.2.2.2.2.2.2.1 (by
          simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl),
        reg_frame (pc := 7957) (r := 1635) hat.2.2.2.2.2.2.2.2.2.1 (by
          simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl),
        reg_frame (pc := 7970) (r := 5967) hat.2.2.2.2.2.2.2.2.2.2 (by
          simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl), ?_⟩
      simp only [↓reduceIte]; rw [dstRegAt_mem (r := 6236) (by decide)]
      simp [w32, i32, corr_trunc32_ofNat]
  · refine stepAtL_of_post (rwait_code 1) rfl rfl ?_
    intro t e u hat hi hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    simp only [eventTmpl, tcTmpl, hb32, ↓reduceIte, pure, Except.pure, ofExec, Fires] at hf
    obtain ⟨rfl, hu⟩ := hf; obtain rfl := Option.some.inj hu.symm
    refine PostL.lands (path := Paths6.path_entry_917) rfl Paths6.path_entry_917_ok ?_
    have hpc : (PTX.next t).pc = 8441 := by simp [PTX.next, hat.1, Site.pc]
    have hflt : (PTX.next t).fault = none := hat.2.2.2.1
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · pcc_corr [Paths6.path_entry_917, hpc, hflt, w32, i32]
    · refine ⟨rfl, hat.2.1, hat.2.2.1, rfl,
        startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hat.2.2.2.2.2.1 (by over_fresh),
        tileRegs_frame hat.2.2.2.2.2.2.1 (by over_fresh),
        roundRegs_frame hat.2.2.2.2.2.2.2.1 (by over_fresh),
        reg_frame (pc := 7955) (r := 1634) hat.2.2.2.2.2.2.2.2.1 (by
          simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl),
        reg_frame (pc := 7957) (r := 1635) hat.2.2.2.2.2.2.2.2.2.1 (by
          simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl),
        reg_frame (pc := 7970) (r := 5967) hat.2.2.2.2.2.2.2.2.2.2 (by
          simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl), ?_⟩
      simp only [Nat.one_ne_zero, ↓reduceIte]
      rw [dstRegAt_mem (r := 6494) (by decide)]
      simp [w32, i32, corr_trunc32_ofNat]

/-! ### Group D (tail): `wend`, `barEnd`, `exit` -/

theorem stepAt_wend {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (late : Bool) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.wend late, v, k⟩ := by
  refine stepAtL_of_post Shard6.code_mbarWait_47 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨l, pv, ok, rfl, rfl⟩ := fires_mbarWait_cont hf
  cases ok
  · refine PostL.lands (path := Paths6.path_entry_1090 ++ Paths6.path_entry_1091)
      (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
        Control.V.scheduler, Control.erase]; rfl)
      (Step.checkCodeTable_append Paths6.path_entry_1090_ok Paths6.path_entry_1091_ok) ?_
    have hpc : (PTX.next (setReg t 9892 (.pred false))).pc = 9202 := by
      simp [PTX.next, setReg, hat.1, Site.pc]
    have hflt : (PTX.next (setReg t 9892 (.pred false))).fault = none := hat.2.2.2.1
    have h9892 : (PTX.next (setReg t 9892 (.pred false))).regs 9892 = some (.pred false) := by
      simp [PTX.next, setReg]
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · pcc_corr [Paths6.path_entry_1090, Paths6.path_entry_1091, hpc, hflt, h9892]
    · refine ⟨rfl, rfl, rfl, rfl,
        startRegs_frame hat.2.2.2.2.1 (fun r hr =>
          (toRegsOver_of_fresh (List.all_eq_true.mp
            (by simp only [List.map_nil]; decide +kernel) r hr)).trans
            (setReg_regs_ne (by fin_cases hr <;> decide))),
        reg_frame (pc := 7948) (r := 7131) hat.2.2.2.2.2.1 (by
          simp [toRegsOver_nil]),
        reg_frame (pc := 7950) (r := 7287) hat.2.2.2.2.2.2 (by
          simp [toRegsOver_nil])⟩
  · refine PostL.lands (path := Paths6.path_entry_1090)
      (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
        Control.V.scheduler, D.mk', Control.erase]; rfl)
      Paths6.path_entry_1090_ok ?_
    have hpc : (PTX.next (setReg t 9892 (.pred true))).pc = 9202 := by
      simp [PTX.next, setReg, hat.1, Site.pc]
    have hflt : (PTX.next (setReg t 9892 (.pred true))).fault = none := hat.2.2.2.1
    have h9892 : (PTX.next (setReg t 9892 (.pred true))).regs 9892 = some (.pred true) := by
      simp [PTX.next, setReg]
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · pcc_corr [Paths6.path_entry_1090, hpc, hflt, h9892]
    · refine ⟨rfl, hat.2.1, hat.2.2.1, rfl,
        startRegs_frame hat.2.2.2.2.1 (fun r hr =>
          (toRegsOver_of_fresh (List.all_eq_true.mp
            (by simp only [List.map_nil]; decide +kernel) r hr)).trans
            (setReg_regs_ne (by fin_cases hr <;> decide))),
        reg_frame (pc := 7948) (r := 7131) hat.2.2.2.2.2.1 (by
          simp [toRegsOver_nil]),
        reg_frame (pc := 7950) (r := 7287) hat.2.2.2.2.2.2 (by
          simp [toRegsOver_nil])⟩

theorem stepAt_barEnd {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (late : Bool) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.barEnd late, v, k⟩ := by
  refine ⟨fun _ => ⟨_, Shard6.code_bar_21, rfl, rfl⟩, ?_⟩
  intro t e u ins hat hi hc hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  have hid : readBits L g t 32 (.imm 2) = .ok (BitVec.ofNat 64 2) := readBits_imm (by decide)
  have hn : readBits L g t 32 (.imm 416) = .ok (BitVec.ofNat 64 416) := readBits_imm (by decide)
  obtain ⟨_, ho⟩ := site_bar_arrive hc Shard6.code_bar_21 hid (by decide) hn (by decide)
    (by decide) hf
  obtain rfl := Option.some.inj ho.symm
  refine .inl (.inr ⟨⟨.exit late, v, 0⟩, PTX.next t, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
  exact ⟨by simp [PTX.next, hat.1, Site.pc], hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1,
    hat.2.2.2.2.2⟩

theorem stepAt_exit {p : Params} {L : Launch} {g : Nat}
    (late : Bool) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.exit late, v, k⟩ := by
  refine ⟨fun _ => ⟨_, Shard6.code_exit_0, rfl, rfl⟩, ?_⟩
  intro t e u ins _ _ hc hf
  obtain ⟨_, ho⟩ := site_ret hc Shard6.code_exit_0 hf
  cases ho

/-! ### Group B (rest): `rvote`, `rarr` -/

private theorem w1_scmpi_bal (bal : BitVec 32) :
    scmpi .eq .b (BitVec.setWidth 64 bal) 0 = decide (bal.toNat = 0) := by
  have := bal.isLt
  simp [scmpi, PTX.compare, r32, i32, truncBits, BitVec.toNat_setWidth]
  omega

private theorem w1_and7 {a b c d e f g h : Prop} (h1 : a ∧ b ∧ c ∧ d ∧ e ∧ f ∧ g)
    (h2 : h) : a ∧ b ∧ c ∧ d ∧ e ∧ f ∧ g ∧ h :=
  ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2, h2⟩

theorem stepAt_rvote {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (st : Fin 2) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.rvote st, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  fin_cases st
  · refine stepAtL_of_post Shard6.code_vote_9 rfl rfl ?_
    intro t e u hat hi hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain ⟨pred, bal, rfl, rfl⟩ := fires_ballot_cont hb32 hf
    have htpc : t.pc = 8009 := hat.1
    have hpc : (PTX.next (setReg t 5979 (.bits 32 (BitVec.ofNat 64 bal.toNat)))).pc = 8010 := by
      simp [PTX.next, setReg, hat.1, Site.pc]
    have hflt : (PTX.next (setReg t 5979 (.bits 32 (BitVec.ofNat 64 bal.toNat)))).fault = none :=
      hat.2.2.2.1
    have hbal : (PTX.next (setReg t 5979 (.bits 32 (BitVec.ofNat 64 bal.toNat)))).regs 5979 =
        some (.bits 32 (BitVec.ofNat 64 bal.toNat)) := by simp [PTX.next, setReg]
    have hm :
        bal.toNat % 18446744073709551616 % 4294967296 % 18446744073709551616 = bal.toNat := by
      have := bal.isLt; omega
    have hi0 : (BitVec.ofInt 64 0).toNat = 0 := by decide
    have ht0 : truncBits 32 (0#64) = 0#64 := by decide
    have hd : ((bal.toNat : ℤ) = ((0 : ℕ) : ℤ)) ↔ bal.toNat = 0 := by omega
    by_cases hz : bal.toNat = 0
    · have h0 : scmpi .eq .b (BitVec.setWidth 64 bal) 0 = true := by simp [w1_scmpi_bal, hz]
      refine PostL.lands (path := Paths6.path_entry_897 ++ Paths6.path_entry_906)
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, Control.erase, afterVote, D.mk', D.ite, h0]; rfl)
        (Step.checkCodeTable_append Paths6.path_entry_897_ok Paths6.path_entry_906_ok) ?_
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · pcc_corr [Paths6.path_entry_897, Paths6.path_entry_906, hpc, hflt, hbal, htpc, hm, hz, hi0,
          ht0, hd, decide_true, truncBits, w32, i32]
      · refine ⟨rfl, hat.2.1.trans rfl, hat.2.2.1, rfl, w1_and7 ?_ ?_⟩
        · exact rescaleSiteRegs_frame hat.2.2.2.2.1 hat.2.2.2.2.2 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide)))
        rw [dstRegAt_mem (pc := 8222) (r := 6236) (by decide)]
        simp [w32, i32, corr_trunc32_ofNat]
    · have h0' : scmpi .eq .b (BitVec.setWidth 64 bal) 0 = false := by simp [w1_scmpi_bal, hz]
      refine PostL.lands (path := Paths6.path_entry_897)
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, Control.erase, afterVote, D.mk', D.ite, h0']; rfl)
        Paths6.path_entry_897_ok ?_
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · pcc_corr [Paths6.path_entry_897, hpc, hflt, hbal, htpc, hm, hz, hi0, ht0, hd,
          decide_true, truncBits]
      · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        exact rescaleSiteRegs_frame hat.2.2.2.2.1 hat.2.2.2.2.2 (fun r hr =>
          (toRegsOver_of_fresh (List.all_eq_true.mp
            (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
            (setReg_regs_ne (by fin_cases hr <;> decide)))
  · refine stepAtL_of_post Shard6.code_vote_10 rfl rfl ?_
    intro t e u hat hi hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain ⟨pred, bal, rfl, rfl⟩ := fires_ballot_cont hb32 hf
    have htpc : t.pc = 8228 := hat.1
    have hpc : (PTX.next (setReg t 6237 (.bits 32 (BitVec.ofNat 64 bal.toNat)))).pc = 8229 := by
      simp [PTX.next, setReg, hat.1, Site.pc]
    have hflt : (PTX.next (setReg t 6237 (.bits 32 (BitVec.ofNat 64 bal.toNat)))).fault = none :=
      hat.2.2.2.1
    have hbal : (PTX.next (setReg t 6237 (.bits 32 (BitVec.ofNat 64 bal.toNat)))).regs 6237 =
        some (.bits 32 (BitVec.ofNat 64 bal.toNat)) := by simp [PTX.next, setReg]
    have hm :
        bal.toNat % 18446744073709551616 % 4294967296 % 18446744073709551616 = bal.toNat := by
      have := bal.isLt; omega
    have hi0 : (BitVec.ofInt 64 0).toNat = 0 := by decide
    have ht0 : truncBits 32 (0#64) = 0#64 := by decide
    have hd : ((bal.toNat : ℤ) = ((0 : ℕ) : ℤ)) ↔ bal.toNat = 0 := by omega
    by_cases hz : bal.toNat = 0
    · have h0 : scmpi .eq .b (BitVec.setWidth 64 bal) 0 = true := by simp [w1_scmpi_bal, hz]
      refine PostL.lands (path := Paths6.path_entry_908 ++ Paths6.path_entry_917)
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, Control.erase, afterVote, D.mk', D.ite, h0]; rfl)
        (Step.checkCodeTable_append Paths6.path_entry_908_ok Paths6.path_entry_917_ok) ?_
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · pcc_corr [Paths6.path_entry_908, Paths6.path_entry_917, hpc, hflt, hbal, htpc, hm, hz, hi0,
          ht0, hd, decide_true, truncBits, w32, i32]
      · refine ⟨rfl, hat.2.1.trans rfl, hat.2.2.1, rfl, w1_and7 ?_ ?_⟩
        · exact rescaleSiteRegs_frame hat.2.2.2.2.1 hat.2.2.2.2.2 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide)))
        rw [dstRegAt_mem (pc := 8441) (r := 6494) (by decide)]
        simp [w32, i32, corr_trunc32_ofNat]
    · have h0' : scmpi .eq .b (BitVec.setWidth 64 bal) 0 = false := by simp [w1_scmpi_bal, hz]
      refine PostL.lands (path := Paths6.path_entry_908)
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, Control.erase, afterVote, D.mk', D.ite, h0']; rfl)
        Paths6.path_entry_908_ok ?_
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · pcc_corr [Paths6.path_entry_908, hpc, hflt, hbal, htpc, hm, hz, hi0, ht0, hd,
          decide_true, truncBits]
      · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        exact rescaleSiteRegs_frame hat.2.2.2.2.1 hat.2.2.2.2.2 (fun r hr =>
          (toRegsOver_of_fresh (List.all_eq_true.mp
            (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
            (setReg_regs_ne (by fin_cases hr <;> decide)))


theorem stepAt_rarr {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (st j : Fin 2) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.rarr st j, v, k⟩ := by
  fin_cases st <;> fin_cases j
  · refine ⟨fun _ => ⟨_, Shard6.code_mbarArrive_21, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_21)
    have hu := fires_mbarArrive_cont hf; subst hu
    have hfr := rescaleSiteRegs_frame (t' := PTX.next (mbarStateDest t (some 9124))) hat.2.2.2.2.1
      ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
       hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
      (fun r hr => mbarStateDest_regs_ne (some 9124) (fun d hd => by
        cases hd; fin_cases hr <;> decide))
    refine .inl (.inr ⟨⟨.rarr 0 1, v, 0⟩, _, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
    refine ⟨by simp [PTX.next, mbarStateDest, hat.1, Site.pc],
      hat.2.1, hat.2.2.1, hat.2.2.2.1, hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2.1,
      hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2, ?_⟩
    have h6236 := hat.2.2.2.2.2.2.2.2.2.2.2
    simp only [Fin.val_zero, ↓reduceIte] at h6236 ⊢
    exact reg_frame (pc := 8222) (r := 6236) h6236
      (mbarStateDest_regs_ne (r := 6236) (some 9124) (fun d hd => by cases hd; decide))
  · refine ⟨fun _ => ⟨_, Shard6.code_mbarArrive_22, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_22)
    have hu := fires_mbarArrive_cont hf; subst hu
    have hfr := rescaleSiteRegs_frame (t' := PTX.next (mbarStateDest t (some 9125))) hat.2.2.2.2.1
      ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
       hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
      (fun r hr => mbarStateDest_regs_ne (some 9125) (fun d hd => by
        cases hd; fin_cases hr <;> decide))
    refine .inl (.inr ⟨⟨.rbar 1, v, 0⟩, _, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
    exact ⟨by simp [PTX.next, mbarStateDest, hat.1, Site.pc],
      hat.2.1, hat.2.2.1, hat.2.2.2.1, hfr.1, hfr.2⟩
  · refine ⟨fun _ => ⟨_, Shard6.code_mbarArrive_23, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_23)
    have hu := fires_mbarArrive_cont hf; subst hu
    have hfr := rescaleSiteRegs_frame (t' := PTX.next (mbarStateDest t (some 9255))) hat.2.2.2.2.1
      ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
       hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
      (fun r hr => mbarStateDest_regs_ne (some 9255) (fun d hd => by
        cases hd; fin_cases hr <;> decide))
    refine .inl (.inr ⟨⟨.rarr 1 1, v, 0⟩, _, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
    refine ⟨by simp [PTX.next, mbarStateDest, hat.1, Site.pc],
      hat.2.1, hat.2.2.1, hat.2.2.2.1, hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2.1,
      hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2, ?_⟩
    have h6494 := hat.2.2.2.2.2.2.2.2.2.2.2
    simp only [Fin.val_one, one_ne_zero, ↓reduceIte] at h6494 ⊢
    exact reg_frame (pc := 8441) (r := 6494) h6494
      (mbarStateDest_regs_ne (r := 6494) (some 9255) (fun d hd => by cases hd; decide))
  · refine stepAtL_of_post Shard6.code_mbarArrive_24 rfl rfl ?_
    intro t e u hat hi hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    have hu := fires_mbarArrive_cont hf; subst hu
    have hpc : (PTX.next (mbarStateDest t (some 9256))).pc = 8444 := by
      simp [PTX.next, hat.1, Site.pc]
    have hflt : (PTX.next (mbarStateDest t (some 9256))).fault = none := hat.2.2.2.1
    have htrip : (PTX.next (mbarStateDest t (some 9256))).regs 7278 = some (w32 v.trip) := by
      rw [PTX.next, mbarStateDest_regs_ne (some 9256) (fun d hd => by cases hd; decide)]
      exact reg_of_dst hat.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    by_cases hne : scmpi .ne .b (addi v.trip 1) (-1) = true
    · refine PostL.lands (path := Paths6.path_entry_918)
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, roundEnd, D.ite, hne, D.mk', Control.erase, V.scheduler]; rfl)
        Paths6.path_entry_918_ok ?_
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · pcc_corr [Paths6.path_entry_918, hpc, hflt, htrip,
          w32, addi, scmpi, r32, i32, truncBits, hne]
      · have hrd := hat.2.2.2.2.2.2.2.1
        refine ⟨rfl, hat.2.1, hat.2.2.1, rfl,
          startRegs_frame hat.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
              (mbarStateDest_regs_ne (some 9256)
                (fun d hd => by cases hd; fin_cases hr <;> decide))),
          roleLane_frame hat.2.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
              (mbarStateDest_regs_ne (some 9256)
                (fun d hd => by cases hd; fin_cases hr <;> decide))),
          tileRegs_frame hat.2.2.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
              (mbarStateDest_regs_ne (some 9256)
                (fun d hd => by cases hd; fin_cases hr <;> decide))),
          ⟨reg_frame (pc := 7991) (r := 1637) hrd.1 (by
             simp [toRegsOver_nil, PTX.next, mbarStateDest]),
           reg_frame (pc := 7992) (r := 1638) hrd.2.1 (by
             simp [toRegsOver_nil, PTX.next, mbarStateDest]),
           reg_frame (pc := 7993) (r := 1639) hrd.2.2.1 (by
             simp [toRegsOver_nil, PTX.next, mbarStateDest]),
           reg_frame (pc := 7994) (r := 1640) hrd.2.2.2.1 (by
             simp [toRegsOver_nil, PTX.next, mbarStateDest]),
           reg_frame (pc := 7995) (r := 1641) hrd.2.2.2.2.1 (by
             simp [toRegsOver_nil, PTX.next, mbarStateDest]),
           reg_frame (pc := 7996) (r := 1642) hrd.2.2.2.2.2.1 (by
             simp [toRegsOver_nil, PTX.next, mbarStateDest]),
           reg_frame (pc := 7997) (r := 1643) hrd.2.2.2.2.2.2.1 (by
             simp [toRegsOver_nil, PTX.next, mbarStateDest]),
           reg_frame (pc := 7998) (r := 1644) hrd.2.2.2.2.2.2.2.1 (by
             simp [toRegsOver_nil, PTX.next, mbarStateDest]),
           reg_frame (pc := 7999) (r := 1645) hrd.2.2.2.2.2.2.2.2.1 (by
             simp [toRegsOver_nil, PTX.next, mbarStateDest]),
           reg_frame (pc := 8000) (r := 1646) hrd.2.2.2.2.2.2.2.2.2.1 (by
             simp [toRegsOver_nil, PTX.next, mbarStateDest]),
           reg_frame (pc := 8001) (r := 1647) hrd.2.2.2.2.2.2.2.2.2.2.1 (by
             simp [toRegsOver_nil, PTX.next, mbarStateDest]),
           reg_frame (pc := 8002) (r := 1648) hrd.2.2.2.2.2.2.2.2.2.2.2.1 (by
             simp [toRegsOver_nil, PTX.next, mbarStateDest]),
           reg_frame (pc := 8003) (r := 1649) hrd.2.2.2.2.2.2.2.2.2.2.2.2.1 (by
             simp [toRegsOver_nil, PTX.next, mbarStateDest]),
           reg_frame (pc := 8004) (r := 1650) hrd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by
             simp [toRegsOver_nil, PTX.next, mbarStateDest]),
           by rw [dstRegAt_mem (r := 7278) (by decide)]
              simp [w32, addi, r32, i32, truncBits]⟩,
          reg_frame (pc := 7955) (r := 1634) hat.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil, PTX.next, mbarStateDest]),
          reg_frame (pc := 7957) (r := 1635) hat.2.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil, PTX.next, mbarStateDest]),
          reg_frame (pc := 7970) (r := 5967) hat.2.2.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil, PTX.next, mbarStateDest])⟩
    · have hne' : scmpi .ne .b (addi v.trip 1) (-1) = false := by
        cases h : scmpi .ne .b (addi v.trip 1) (-1) <;> simp_all
      obtain ⟨u1, h918, hpc1, hsub1, hacc1, hflt1, hu1_eq⟩ :
          ∃ u1, execPath Assumptions.all L g Paths6.path_entry_918
            (PTX.next (mbarStateDest t (some 9256))) = some u1 ∧
            u1.pc = 8447 ∧ u1.sub = 0 ∧ u1.acc = [] ∧ u1.fault = none ∧
            ∀ r ∈ kStart ++ kRoleLane ++ kTile ++ [1634, 1635, 5967], u1.regs r = t.regs r := by
        apply Exists.intro
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · pcc_corr [Paths6.path_entry_918, hpc, hflt, htrip,
            w32, addi, scmpi, r32, i32, truncBits, hne']
        iterate 4 rfl
        · exact fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
              (mbarStateDest_regs_ne (some 9256) (fun d hd => by cases hd; fin_cases hr <;> decide))
      obtain ⟨t', h919, hpc', hsub', hacc', hflt', hfc, hfr'⟩ := exec_path919 (g := g) (t := u1) hp
        hpc1 hflt1
        (by rw [hu1_eq 1612 (by decide)]; exact reg_of_dst hat.2.2.2.2.2.1.1.1)
        (by rw [hu1_eq 1630 (by decide)]; exact reg_of_dst hat.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
        (by rw [hu1_eq 1631 (by decide)]; exact reg_of_dst hat.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
        (by rw [hu1_eq 1632 (by decide)]
            exact reg_of_dst hat.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
      refine PostL.lands (path := Paths6.path_entry_918 ++ Paths6.path_entry_919)
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, roundEnd, D.ite, hne', D.mk', Control.erase, V.scheduler]; rfl)
        (Step.checkCodeTable_append Paths6.path_entry_918_ok Paths6.path_entry_919_ok) ?_
      refine ⟨t', ?_, ?_, .inl rfl⟩
      · rw [execPath_append, h918, Option.bind_some]; exact h919
      · have heq : ∀ r ∈ kStart ++ kRoleLane ++ kTile ++ [1634, 1635, 5967],
            t'.regs r = t.regs r := fun r hr => (hfr' r hr).trans (hu1_eq r hr)
        refine ⟨hpc', hsub'.trans hsub1, hacc'.trans hacc1, hflt',
          startRegs_frame hat.2.2.2.2.1 (fun r hr => heq r (by fin_cases hr <;> decide)),
          roleLane_frame hat.2.2.2.2.2.1 (fun r hr => heq r (by fin_cases hr <;> decide)),
          tileRegs_frame hat.2.2.2.2.2.2.1 (fun r hr => heq r (by fin_cases hr <;> decide)),
          hfc, reg_frame hat.2.2.2.2.2.2.2.2.1 (heq 1634 (by decide)),
          reg_frame hat.2.2.2.2.2.2.2.2.2.1 (heq 1635 (by decide)),
          reg_frame hat.2.2.2.2.2.2.2.2.2.2.1 (heq 5967 (by decide)), by simp⟩

/-! ### Group C: Final loop (`farr0`, `fbar`, `fsum`, `fmax`, `farr`, `fw`, `fld`, `fwl`, `fst`,
`fence`, `fdone`) and LSE (`lse`) -/

private theorem finalBase_frame {p : Params} {L : Launch} {g : Nat} {v : V} {t t' : TState}
    (hst : StartRegs p L g t)
    (hsr : RoleLaneRegs L g t ∧ TileRegs p L g v t ∧ FinalControlRegs p L g t ∧
      t.regs (dstRegAt 7955) = some (w32 v.sc.c0) ∧
      t.regs (dstRegAt 7957) = some (w32 (sub32 v.sc.c1 v.sc.c0)) ∧
      t.regs (dstRegAt 7970) = some (w32 (shl (rowOff p L g v.sc) 8)))
    (heq : ∀ r ∈ kFinalAll, t'.regs r = t.regs r) :
    StartRegs p L g t' ∧
    RoleLaneRegs L g t' ∧ TileRegs p L g v t' ∧ FinalControlRegs p L g t' ∧
    t'.regs (dstRegAt 7955) = some (w32 v.sc.c0) ∧
    t'.regs (dstRegAt 7957) = some (w32 (sub32 v.sc.c1 v.sc.c0)) ∧
    t'.regs (dstRegAt 7970) = some (w32 (shl (rowOff p L g v.sc) 8)) :=
  ⟨startRegs_frame hst (fun r hr => heq r (by fin_cases hr <;> decide)),
   roleLane_frame hsr.1 (fun r hr => heq r (by fin_cases hr <;> decide)),
   tileRegs_frame hsr.2.1 (fun r hr => heq r (by fin_cases hr <;> decide)),
   finalCtrl_frame hsr.2.2.1 (fun r hr => heq r (by fin_cases hr <;> decide)),
   reg_frame hsr.2.2.2.1 (heq 1634 (by decide)),
   reg_frame hsr.2.2.2.2.1 (heq 1635 (by decide)),
   reg_frame hsr.2.2.2.2.2 (heq 5967 (by decide))⟩

private theorem tcAddrRegAt_fld_mem (st : Fin 2) (j : Fin 16) :
    tcAddrRegAt (fldPc st j) ∈ fldTcRegs st := by
  fin_cases st <;> fin_cases j <;> decide +kernel

private theorem memAddrRegAt_fst_mem (st : Fin 2) (j : Fin 4) (h : Fin 2) :
    memAddrRegAt (Site.pc (.fst st ⟨j.val, by omega⟩ h)) ∈ fstMemRegs st := by
  fin_cases st <;> fin_cases j <;> fin_cases h <;> decide +kernel

private theorem finalChunkAddrs_frame {L : Launch} {g : Nat} {st : Fin 2} {j : Fin 16}
    {afterSt0 : Bool} {t t' : TState}
    (h : FinalChunkAddrs L g st j afterSt0 t)
    (heq : ∀ r ∈ kFinalChunk st, t'.regs r = t.regs r) :
    FinalChunkAddrs L g st j afterSt0 t' := by
  have htc : ∀ k : Fin 16, t'.regs (tcAddrRegAt (fldPc st k)) = t.regs (tcAddrRegAt (fldPc st k)) :=
    fun k => heq _ (List.mem_append_left _ (List.mem_append_right _ (tcAddrRegAt_fld_mem st k)))
  have hmem : ∀ (k : Fin 16) (hk : k.val < 4) (h' : Fin 2),
      t'.regs (memAddrRegAt (Site.pc (.fst st k h'))) =
      t.regs (memAddrRegAt (Site.pc (.fst st k h'))) :=
    fun k hk h' => heq _ (List.mem_append_right _ (memAddrRegAt_fst_mem st ⟨k.val, hk⟩ h'))
  refine ⟨fun hj => by rw [htc j]; exact h.1 hj,
    fun hj => by rw [hmem 1 (by decide) 0]; exact h.2.1 hj,
    fun hj => by rw [hmem 2 (by decide) 0]; exact h.2.2.1 hj,
    fun hj => by rw [hmem 3 (by decide) 0]; exact h.2.2.2.1 hj,
    fun hj => by rw [hmem 0 (by decide) 1]; exact h.2.2.2.2.1 hj,
    fun hj => by rw [hmem 1 (by decide) 1]; exact h.2.2.2.2.2.1 hj,
    fun hj => by rw [hmem 2 (by decide) 1]; exact h.2.2.2.2.2.2.1 hj,
    fun hj => by rw [hmem 3 (by decide) 1]; exact h.2.2.2.2.2.2.2 hj⟩

private theorem tau_add32_imm {L : Launch} {g dst src : Nat} {imm : Int} {x : BitVec 64}
    {t : TState} (hge : 7746 ≤ t.pc)
    (hcode : kernel.code[t.pc]? = some ⟨none, .int ⟨.add, .int .s 32, false,
      [some dst], [.reg src, .imm imm]⟩⟩)
    (hflt : t.fault = none) (hsrc : t.regs src = some (w32 x)) :
    Tau kernel Assumptions.all L g t (PTX.next (setReg t dst (w32 (addi x imm)))) := by
  have hstep := localStep_or_dead (A := Assumptions.all) (L := L) (g := g) hcode rfl hflt rfl
  have he : execLocalA Assumptions.all L g t (.int ⟨.add, .int .s 32, false,
      [some dst], [.reg src, .imm imm]⟩) =
      .ok (PTX.next (setReg t dst (w32 (addi x imm)))) := by
    rw [execLocalA_corr_core hge rfl]
    simp [execLocal, Op.rule, IntInstr.rule, execInt, DType.width,
      readValue, readReg, hsrc, readBits, readReg, w32, addi, r32, i32, truncBits, bind,
      Except.bind, pure, Except.pure, setReg, PTX.next,
      BitVec.toNat_ofNat, Nat.reducePow]
  rwa [he] at hstep

private theorem tau_add32_reg {L : Launch} {g dst s1 s2 : Nat} {x y : BitVec 64}
    {t : TState} (hge : 7746 ≤ t.pc)
    (hcode : kernel.code[t.pc]? = some ⟨none, .int ⟨.add, .int .s 32, false,
      [some dst], [.reg s1, .reg s2]⟩⟩)
    (hflt : t.fault = none) (hs1 : t.regs s1 = some (w32 x)) (hs2 : t.regs s2 = some (w32 y)) :
    Tau kernel Assumptions.all L g t (PTX.next (setReg t dst (w32 (add32 x y)))) := by
  have hstep := localStep_or_dead (A := Assumptions.all) (L := L) (g := g) hcode rfl hflt rfl
  have he : execLocalA Assumptions.all L g t (.int ⟨.add, .int .s 32, false,
      [some dst], [.reg s1, .reg s2]⟩) =
      .ok (PTX.next (setReg t dst (w32 (add32 x y)))) := by
    rw [execLocalA_corr_core hge rfl]
    simp [execLocal, Op.rule, IntInstr.rule, execInt, DType.width,
      readValue, readReg, hs1, hs2, readBits, readReg, w32, add32, r32, truncBits, bind,
      Except.bind, pure, Except.pure, setReg, PTX.next,
      BitVec.toNat_ofNat, Nat.reducePow]
  rwa [he] at hstep

private def w2_kBase : List Nat := kStart ++ kRoleLane ++ kTile ++ kFinalCtrl ++ kReq

private theorem w2_finalBase_frame {p : Params} {L : Launch} {g : Nat} {v : V} {t t' : TState}
    (hst : StartRegs p L g t)
    (hsr : RoleLaneRegs L g t ∧ TileRegs p L g v t ∧ FinalControlRegs p L g t ∧
      t.regs (dstRegAt 7955) = some (w32 v.sc.c0) ∧
      t.regs (dstRegAt 7957) = some (w32 (sub32 v.sc.c1 v.sc.c0)) ∧
      t.regs (dstRegAt 7970) = some (w32 (shl (rowOff p L g v.sc) 8)))
    (heq : ∀ r ∈ w2_kBase, t'.regs r = t.regs r) :
    StartRegs p L g t' ∧
    RoleLaneRegs L g t' ∧ TileRegs p L g v t' ∧ FinalControlRegs p L g t' ∧
    t'.regs (dstRegAt 7955) = some (w32 v.sc.c0) ∧
    t'.regs (dstRegAt 7957) = some (w32 (sub32 v.sc.c1 v.sc.c0)) ∧
    t'.regs (dstRegAt 7970) = some (w32 (shl (rowOff p L g v.sc) 8)) :=
  ⟨startRegs_frame hst (fun r hr => heq r (by fin_cases hr <;> decide)),
   roleLane_frame hsr.1 (fun r hr => heq r (by fin_cases hr <;> decide)),
   tileRegs_frame hsr.2.1 (fun r hr => heq r (by fin_cases hr <;> decide)),
   finalCtrl_frame hsr.2.2.1 (fun r hr => heq r (by fin_cases hr <;> decide)),
   reg_frame hsr.2.2.2.1 (heq 1634 (by decide)),
   reg_frame hsr.2.2.2.2.1 (heq 1635 (by decide)),
   reg_frame hsr.2.2.2.2.2 (heq 5967 (by decide))⟩

theorem stepAt_farr0 {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.farr0, v, k⟩ := by
  refine ⟨fun _ => ⟨_, Shard6.code_mbarArrive_25, rfl, rfl⟩, ?_⟩
  intro t e u ins hat hi hc hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_25)
  have hu := fires_mbarArrive_cont hf; subst hu
  have hfr := finalBase_frame (t' := PTX.next (mbarStateDest t (some 9257))) hat.2.2.2.2.1
    ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
     hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
    (fun r hr => mbarStateDest_regs_ne (some 9257)
      (fun d hd => by cases hd; fin_cases hr <;> decide))
  refine .inl (.inr ⟨⟨.fbar 0, v, 0⟩, _, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
  exact ⟨by simp [PTX.next, mbarStateDest, hat.1, Site.pc],
    hat.2.1, hat.2.2.1, hat.2.2.2.1, hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2.1,
    hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2, by simp⟩

theorem stepAt_fbar {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (st : Fin 2) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.fbar st, v, k⟩ := by
  fin_cases st
  · refine ⟨fun _ => ⟨_, Shard6.code_bar_19, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_bar_19)
    have hu := fires_barSyncN_cont hf; subst hu
    refine .inl (.inr ⟨⟨.fsum 0, v, 0⟩, _, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
    exact ⟨by simp [PTX.next, hat.1, Site.pc], hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1,
      hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
      hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1, by simp⟩
  · refine ⟨fun _ => ⟨_, Shard6.code_bar_20, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_bar_20)
    have hu := fires_barSyncN_cont hf; subst hu
    refine .inl (.inr ⟨⟨.fsum 1, v, 0⟩, _, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
    exact ⟨by simp [PTX.next, hat.1, Site.pc], hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1,
      hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
      hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1,
      fun _ => hat.2.2.2.2.2.2.2.2.2.2.2 (.inr (.inr (.inr (.inl rfl))))⟩

theorem stepAt_fsum {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (st : Fin 2) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.fsum st, v, k⟩ := by
  fin_cases st
  · refine ⟨fun _ => ⟨_, Shard6.code_load_94, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_94)
    obtain ⟨acc, bs, rfl, rfl⟩ := fires_load32_cont rfl rfl rfl rfl rfl rfl rfl hf
    cases hrb : rebuild 3 bs with
    | error f =>
      exact .inl (.inr ⟨⟨.fmax 0, v, 0⟩, _, rfl, .refl,
        .inr (faultAt_of_fault (afterLoad_err hat.2.1 hat.2.2.1 hrb))⟩)
    | ok val =>
      rw [afterLoad_ok hat.2.1 hat.2.2.1 hrb]
      have hfr := finalBase_frame (t' := PTX.next (setReg t 6512 val)) hat.2.2.2.2.1
        ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
         hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
        (fun r hr => setReg_regs_ne (d := 6512) (by fin_cases hr <;> decide))
      refine .inl (.inr ⟨⟨.fmax 0, v, 0⟩, _, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
      exact ⟨by simp [PTX.next, setReg, hat.1, Site.pc], hat.2.1, hat.2.2.1, hat.2.2.2.1, hfr.1,
        hfr.2.1, hfr.2.2.1, hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2, by simp⟩
  · refine ⟨fun _ => ⟨_, Shard6.code_load_96, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_96)
    obtain ⟨acc, bs, rfl, rfl⟩ := fires_load32_cont rfl rfl rfl rfl rfl rfl rfl hf
    cases hrb : rebuild 3 bs with
    | error f =>
      exact .inl (.inr ⟨⟨.fmax 1, v, 0⟩, _, rfl, .refl,
        .inr (faultAt_of_fault (afterLoad_err hat.2.1 hat.2.2.1 hrb))⟩)
    | ok val =>
      rw [afterLoad_ok hat.2.1 hat.2.2.1 hrb]
      have hfr := finalBase_frame (t' := PTX.next (setReg t 1653 val)) hat.2.2.2.2.1
        ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
         hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
        (fun r hr => setReg_regs_ne (d := 1653) (by fin_cases hr <;> decide))
      refine .inl (.inr ⟨⟨.fmax 1, v, 0⟩, _, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
      exact ⟨by simp [PTX.next, setReg, hat.1, Site.pc], hat.2.1, hat.2.2.1, hat.2.2.2.1, hfr.1,
        hfr.2.1, hfr.2.2.1, hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2,
        fun _ => reg_frame (pc := 8472) (r := 6496)
          (hat.2.2.2.2.2.2.2.2.2.2.2 (.inr (.inr (.inr (.inr (.inl rfl))))))
          (setReg_regs_ne (t := t) (v := val) (r := 6496) (d := 1653) (by decide))⟩

theorem stepAt_fmax {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (st : Fin 2) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.fmax st, v, k⟩ := by
  fin_cases st
  · refine ⟨fun _ => ⟨_, Shard6.code_load_95, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_95)
    obtain ⟨acc, bs, rfl, rfl⟩ := fires_load32_cont rfl rfl rfl rfl rfl rfl rfl hf
    cases hrb : rebuild 3 bs with
    | error f =>
      exact .inl (.inr ⟨⟨.farr 0, v, 0⟩, _, rfl, .refl,
        .inr (faultAt_of_fault (afterLoad_err hat.2.1 hat.2.2.1 hrb))⟩)
    | ok val =>
      rw [afterLoad_ok hat.2.1 hat.2.2.1 hrb]
      have hfr := finalBase_frame (t' := PTX.next (setReg t 6513 val)) hat.2.2.2.2.1
        ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
         hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
        (fun r hr => setReg_regs_ne (d := 6513) (by fin_cases hr <;> decide))
      refine .inl (.inr ⟨⟨.farr 0, v, 0⟩, _, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
      exact ⟨by simp [PTX.next, setReg, hat.1, Site.pc], hat.2.1, hat.2.2.1, hat.2.2.2.1, hfr.1,
        hfr.2.1, hfr.2.2.1, hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2, by simp⟩
  · refine ⟨fun _ => ⟨_, Shard6.code_load_97, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_97)
    obtain ⟨acc, bs, rfl, rfl⟩ := fires_load32_cont rfl rfl rfl rfl rfl rfl rfl hf
    cases hrb : rebuild 3 bs with
    | error f =>
      exact .inl (.inr ⟨⟨.farr 1, v, 0⟩, _, rfl, .refl,
        .inr (faultAt_of_fault (afterLoad_err hat.2.1 hat.2.2.1 hrb))⟩)
    | ok val =>
      rw [afterLoad_ok hat.2.1 hat.2.2.1 hrb]
      have hfr := finalBase_frame (t' := PTX.next (setReg t 1654 val)) hat.2.2.2.2.1
        ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
         hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
        (fun r hr => setReg_regs_ne (d := 1654) (by fin_cases hr <;> decide))
      refine .inl (.inr ⟨⟨.farr 1, v, 0⟩, _, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
      exact ⟨by simp [PTX.next, setReg, hat.1, Site.pc], hat.2.1, hat.2.2.1, hat.2.2.2.1, hfr.1,
        hfr.2.1, hfr.2.2.1, hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2,
        fun _ => reg_frame (pc := 8472) (r := 6496)
          (hat.2.2.2.2.2.2.2.2.2.2.2 (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
          (setReg_regs_ne (t := t) (v := val) (r := 6496) (d := 1654) (by decide))⟩

theorem stepAt_farr {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (st : Fin 2) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.farr st, v, k⟩ := by
  fin_cases st
  · refine ⟨fun _ => ⟨_, Shard6.code_mbarArrive_26, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_26)
    have hu := fires_mbarArrive_cont hf; subst hu
    have hpc0 : (PTX.next (mbarStateDest t (some 9258))).pc = 8469 := by
      simp [PTX.next, mbarStateDest, hat.1, Site.pc]
    rcases spanCross (L := L) (g := g) (a := 8469) (b := 8472) (keep := w2_kBase)
      (by decide) (by decide) (by decide) (by decide +kernel) hpc0 hat.2.2.2.1 with
      ⟨t1, htau1, hpc1, hsub1, hacc1, hf1, hregs1⟩ | ⟨t1, htau1, hout1⟩
    · obtain ⟨t2, hpath, hpc2, hsub2, hacc2, hf2, h6496, hfr2⟩ :
          ∃ t2, execPath Assumptions.all L g (Paths6.path_entry_920.drop 3) t1 = some t2 ∧
            t2.pc = 8473 ∧ t2.sub = t1.sub ∧ t2.acc = t1.acc ∧ t2.fault = none ∧
            t2.regs (dstRegAt 8472) = some (w32 (i32 0)) ∧
            ∀ r ∈ w2_kBase, t2.regs r = t1.regs r := by
        apply Exists.intro
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [tstate_eta_none hf1]
          pcc_corr [Paths6.path_entry_920, hpc1, hf1, w32, i32]
        · exact rfl
        · exact rfl
        · exact rfl
        · exact rfl
        · rw [dstRegAt_mem (r := 6496) (by decide)]
          simp [w32, i32, corr_trunc32_ofNat]
        · over_fresh
      have htau2 := execPath_tau (checkCodeTable_drop Paths6.path_entry_920_ok 3) hpath
      refine .inl (.inr ⟨⟨.fw 0 0, v, 0⟩, t2, rfl, htau1.trans htau2, .inl ⟨?_, .inl rfl⟩⟩)
      have hfr := w2_finalBase_frame hat.2.2.2.2.1
        ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
         hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
        (fun r hr => (hfr2 r hr).trans ((hregs1 r hr).trans
          (mbarStateDest_regs_ne (some 9258) (fun d hd => by cases hd; fin_cases hr <;> decide))))
      exact ⟨hpc2, hsub2.trans (hsub1.trans hat.2.1),
        hacc2.trans (hacc1.trans hat.2.2.1), hf2,
        hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.1,
        hfr.2.2.2.2.2.2, h6496, by simp⟩
    · exact .inl (.inr ⟨⟨.fw 0 0, v, 0⟩, t1, rfl, htau1, .inr hout1⟩)
  · refine ⟨fun _ => ⟨_, Shard6.code_mbarArrive_29, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_29)
    have hu := fires_mbarArrive_cont hf; subst hu
    have hpc0 : (PTX.next (mbarStateDest t (some 9390))).pc = 8765 := by
      simp [PTX.next, mbarStateDest, hat.1, Site.pc]
    rcases spanCross (L := L) (g := g) (a := 8765) (b := 8768) (keep := 6496 :: kFinalAll)
      (by decide) (by decide) (by decide) (by decide +kernel) hpc0 hat.2.2.2.1 with
      ⟨t1, htau1, hpc1, hsub1, hacc1, hf1, hregs1⟩ | ⟨t1, htau1, hout1⟩
    · have hsb : t1.regs 2535 = some (b32 L.sharedBase) := by
        rw [hregs1 2535 (by decide), PTX.next,
          mbarStateDest_regs_ne (r := 2535) (some 9390) (fun d hd => by cases hd; decide)]
        exact rStart_eq.2.2.2.1 ▸ hat.2.2.2.2.1.2.2.2.1
      obtain ⟨t2, hpath, hpc2, hsub2, hacc2, hf2, h6499, hfr2⟩ :
          ∃ t2, execPath Assumptions.all L g (Paths6.path_entry_989.drop 3) t1 = some t2 ∧
            t2.pc = 8769 ∧ t2.sub = t1.sub ∧ t2.acc = t1.acc ∧ t2.fault = none ∧
            t2.regs (dstRegAt 8768) = some (sbi L 152) ∧
            ∀ r ∈ 6496 :: kFinalAll, t2.regs r = t1.regs r := by
        apply Exists.intro
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [tstate_eta_none hf1]
          pcc_corr [Paths6.path_entry_989, hpc1, hf1, hsb, b32, sbi, w32, sbW, addi, r32, i32,
            truncBits]
        · exact rfl
        · exact rfl
        · exact rfl
        · exact rfl
        · rw [dstRegAt_mem (r := 6499) (by decide)]
          simp only [PTX.V5.Tactics.reduceToRegsOver, sbi, sbW, addi, r32,
            i32]
          congr 2
        · over_fresh
      have htau2 := execPath_tau (checkCodeTable_drop Paths6.path_entry_989_ok 3) hpath
      refine .inl (.inr ⟨⟨.fw 1 0, v, 0⟩, t2, rfl, htau1.trans htau2, .inl ⟨?_, .inl rfl⟩⟩)
      have hfr := finalBase_frame hat.2.2.2.2.1
        ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
         hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
        (fun r hr => (hfr2 r (.tail _ hr)).trans ((hregs1 r (.tail _ hr)).trans
          (mbarStateDest_regs_ne (some 9390) (fun d hd => by cases hd; fin_cases hr <;> decide))))
      exact ⟨hpc2, hsub2.trans (hsub1.trans hat.2.1),
        hacc2.trans (hacc1.trans hat.2.2.1), hf2,
        hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.1,
        hfr.2.2.2.2.2.2,
        reg_frame (pc := 8472) (r := 6496)
          (hat.2.2.2.2.2.2.2.2.2.2.2 (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))
          ((hfr2 6496 (.head _)).trans ((hregs1 6496 (.head _)).trans
            (mbarStateDest_regs_ne (r := 6496) (some 9390) (fun d hd => by cases hd; decide)))),
        fun _ => h6499⟩
    · exact .inl (.inr ⟨⟨.fw 1 0, v, 0⟩, t1, rfl, htau1, .inr hout1⟩)

theorem stepAt_fw {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (st w : Fin 2) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.fw st w, v, k⟩ := by
  fin_cases st <;> fin_cases w
  · refine stepAtL_of_post Shard6.code_mbarWait_43 rfl rfl ?_
    intro t e u hat hi hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain ⟨l, pv, ok, rfl, rfl⟩ := fires_mbarWait_cont hf
    cases ok
    · refine PostL.lands (path := Paths6.path_entry_921 ++ Paths6.path_entry_922)
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, Control.erase]; rfl)
        (Step.checkCodeTable_append Paths6.path_entry_921_ok Paths6.path_entry_922_ok) ?_
      have hpc : (PTX.next (setReg t 9888 (.pred false))).pc = 8474 := by
        simp [PTX.next, setReg, hat.1, Site.pc]
      have hflt : (PTX.next (setReg t 9888 (.pred false))).fault = none := hat.2.2.2.1
      have hpr : (PTX.next (setReg t 9888 (.pred false))).regs 9888 = some (.pred false) := by
        simp [PTX.next, setReg]
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · pcc_corr [Paths6.path_entry_921, Paths6.path_entry_922, hpc, hflt, hpr]
      · refine ⟨rfl, rfl, rfl, rfl,
          startRegs_frame hat.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))),
          roleLane_frame hat.2.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))),
          tileRegs_frame hat.2.2.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))),
          finalCtrl_frame hat.2.2.2.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))),
          reg_frame (pc := 7955) (r := 1634) hat.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil]),
          reg_frame (pc := 7957) (r := 1635) hat.2.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil]),
          reg_frame (pc := 7970) (r := 5967) hat.2.2.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil]),
          reg_frame (pc := 8472) (r := 6496) hat.2.2.2.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil]), by simp⟩
    · refine PostL.lands (path := Paths6.path_entry_921)
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, D.mk', Control.erase]; rfl)
        Paths6.path_entry_921_ok ?_
      have hpc : (PTX.next (setReg t 9888 (.pred true))).pc = 8474 := by
        simp [PTX.next, setReg, hat.1, Site.pc]
      have hflt : (PTX.next (setReg t 9888 (.pred true))).fault = none := hat.2.2.2.1
      have hpr : (PTX.next (setReg t 9888 (.pred true))).regs 9888 = some (.pred true) := by
        simp [PTX.next, setReg]
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · pcc_corr [Paths6.path_entry_921, hpc, hflt, hpr]
      · refine ⟨rfl, hat.2.1, hat.2.2.1, rfl,
          startRegs_frame hat.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))),
          roleLane_frame hat.2.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))),
          tileRegs_frame hat.2.2.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))),
          finalCtrl_frame hat.2.2.2.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))),
          reg_frame (pc := 7955) (r := 1634) hat.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil]),
          reg_frame (pc := 7957) (r := 1635) hat.2.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil]),
          reg_frame (pc := 7970) (r := 5967) hat.2.2.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil]),
          reg_frame (pc := 8472) (r := 6496) hat.2.2.2.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil]), by simp⟩
  · refine ⟨fun _ => ⟨_, Shard6.code_mbarWait_44, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarWait_44)
    obtain ⟨l, pv, ok, rfl, rfl⟩ := fires_mbarWait_cont hf
    cases ok
    · have hpc : (PTX.next (setReg t 9889 (.pred false))).pc = 8477 := by
        simp [PTX.next, setReg, hat.1, Site.pc]
      have hflt : (PTX.next (setReg t 9889 (.pred false))).fault = none := hat.2.2.2.1
      have hpr : (PTX.next (setReg t 9889 (.pred false))).regs 9889 = some (.pred false) := by
        simp [PTX.next, setReg]
      obtain ⟨t1, hpath, hpc1, hsub1, hacc1, hf1, hfr1⟩ :
          ∃ t1, execPath Assumptions.all L g (Paths6.path_entry_923 ++ Paths6.path_entry_924)
            (PTX.next (setReg t 9889 (.pred false))) = some t1 ∧
            t1.pc = 8476 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
            ∀ r ∈ 6496 :: kFinalAll, t1.regs r = t.regs r := by
        apply Exists.intro
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · pcc_corr [Paths6.path_entry_923, Paths6.path_entry_924, hpc, hflt, hpr]
        · exact rfl
        · exact rfl
        · exact rfl
        · exact rfl
        · exact fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))
      have htau := execPath_tau
        (Step.checkCodeTable_append Paths6.path_entry_923_ok Paths6.path_entry_924_ok) hpath
      refine .inl (.inr ⟨⟨.fw 0 1, v, 0⟩, t1, by
          simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
            Control.V.scheduler, Control.erase], htau,
        .inl ⟨?_, .inl rfl⟩⟩)
      have hfr := finalBase_frame hat.2.2.2.2.1
        ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
         hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
        (fun r hr => hfr1 r (.tail _ hr))
      exact ⟨hpc1, hsub1, hacc1, hf1, hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2.1,
        hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2,
        reg_frame hat.2.2.2.2.2.2.2.2.2.2.2.1 (hfr1 6496 (.head _)), by simp⟩
    · have hpc : (PTX.next (setReg t 9889 (.pred true))).pc = 8477 := by
        simp [PTX.next, setReg, hat.1, Site.pc]
      have hflt : (PTX.next (setReg t 9889 (.pred true))).fault = none := hat.2.2.2.1
      have hpr : (PTX.next (setReg t 9889 (.pred true))).regs 9889 = some (.pred true) := by
        simp [PTX.next, setReg]
      obtain ⟨t1, hpath, hpc1, hsub1, hacc1, hf1, hfr1⟩ :
          ∃ t1, execPath Assumptions.all L g Paths6.path_entry_923
            (PTX.next (setReg t 9889 (.pred true))) = some t1 ∧
            t1.pc = 8479 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
            ∀ r ∈ 6496 :: kFinalAll, t1.regs r = t.regs r := by
        apply Exists.intro
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · pcc_corr [Paths6.path_entry_923, hpc, hflt, hpr]
        · exact rfl
        · exact hat.2.1
        · exact hat.2.2.1
        · exact rfl
        · exact fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))
      have htau1 := execPath_tau Paths6.path_entry_923_ok hpath
      rcases spanCross (L := L) (g := g) (a := 8479) (b := 8480) (keep := 6496 :: kFinalAll)
        (by decide) (by decide) (by decide) (by decide +kernel) hpc1 hf1 with
        ⟨t', htau2, hpc', hsub', hacc', hf', hregs'⟩ | ⟨t', htau2, hout⟩
      · refine .inl (.inr ⟨⟨.fld 0 0, v, 0⟩, t', by
            simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
              Control.V.scheduler, D.mk', Control.erase],
          htau1.trans htau2, .inl ⟨?_, .inl rfl⟩⟩)
        have hfr := finalBase_frame hat.2.2.2.2.1
          ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
           hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
          (fun r hr => (hregs' r (.tail _ hr)).trans (hfr1 r (.tail _ hr)))
        refine ⟨hpc', hsub'.trans hsub1, hacc'.trans hacc1, hf', hfr.1, hfr.2.1, hfr.2.2.1,
          hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2,
          reg_frame hat.2.2.2.2.2.2.2.2.2.2.2.1
            ((hregs' 6496 (.head _)).trans (hfr1 6496 (.head _))), ?_⟩
        refine ⟨by omega, by omega, by omega, by omega, by simp, by simp, by simp, by simp⟩
      · exact .inl (.inr ⟨⟨.fld 0 0, v, 0⟩, t', by
            simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
              Control.V.scheduler, D.mk', Control.erase],
          htau1.trans htau2, .inr hout⟩)
  · refine stepAtL_of_post Shard6.code_mbarWait_45 rfl rfl ?_
    intro t e u hat hi hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain ⟨l, pv, ok, rfl, rfl⟩ := fires_mbarWait_cont hf
    cases ok
    · refine PostL.lands (path := Paths6.path_entry_990 ++ Paths6.path_entry_991)
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, Control.erase]; rfl)
        (Step.checkCodeTable_append Paths6.path_entry_990_ok Paths6.path_entry_991_ok) ?_
      have hpc : (PTX.next (setReg t 9890 (.pred false))).pc = 8770 := by
        simp [PTX.next, setReg, hat.1, Site.pc]
      have hflt : (PTX.next (setReg t 9890 (.pred false))).fault = none := hat.2.2.2.1
      have hpr : (PTX.next (setReg t 9890 (.pred false))).regs 9890 = some (.pred false) := by
        simp [PTX.next, setReg]
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · pcc_corr [Paths6.path_entry_990, Paths6.path_entry_991, hpc, hflt, hpr]
      · refine ⟨rfl, rfl, rfl, rfl,
          startRegs_frame hat.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))),
          roleLane_frame hat.2.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))),
          tileRegs_frame hat.2.2.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))),
          finalCtrl_frame hat.2.2.2.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))),
          reg_frame (pc := 7955) (r := 1634) hat.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil]),
          reg_frame (pc := 7957) (r := 1635) hat.2.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil]),
          reg_frame (pc := 7970) (r := 5967) hat.2.2.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil]),
          reg_frame (pc := 8472) (r := 6496) hat.2.2.2.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil]),
          fun _ => reg_frame (pc := 8768) (r := 6499) (hat.2.2.2.2.2.2.2.2.2.2.2.2 rfl) (by
            simp [toRegsOver_nil])⟩
    · refine PostL.lands (path := Paths6.path_entry_990)
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, D.mk', Control.erase]; rfl)
        Paths6.path_entry_990_ok ?_
      have hpc : (PTX.next (setReg t 9890 (.pred true))).pc = 8770 := by
        simp [PTX.next, setReg, hat.1, Site.pc]
      have hflt : (PTX.next (setReg t 9890 (.pred true))).fault = none := hat.2.2.2.1
      have hpr : (PTX.next (setReg t 9890 (.pred true))).regs 9890 = some (.pred true) := by
        simp [PTX.next, setReg]
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · pcc_corr [Paths6.path_entry_990, hpc, hflt, hpr]
      · refine ⟨rfl, hat.2.1, hat.2.2.1, rfl,
          startRegs_frame hat.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))),
          roleLane_frame hat.2.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))),
          tileRegs_frame hat.2.2.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))),
          finalCtrl_frame hat.2.2.2.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))),
          reg_frame (pc := 7955) (r := 1634) hat.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil]),
          reg_frame (pc := 7957) (r := 1635) hat.2.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil]),
          reg_frame (pc := 7970) (r := 5967) hat.2.2.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil]),
          reg_frame (pc := 8472) (r := 6496) hat.2.2.2.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil]),
          fun _ => reg_frame (pc := 8768) (r := 6499) (hat.2.2.2.2.2.2.2.2.2.2.2.2 rfl) (by
            simp [toRegsOver_nil])⟩
  · refine ⟨fun _ => ⟨_, Shard6.code_mbarWait_46, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarWait_46)
    obtain ⟨l, pv, ok, rfl, rfl⟩ := fires_mbarWait_cont hf
    cases ok
    · have hpc : (PTX.next (setReg t 9891 (.pred false))).pc = 8773 := by
        simp [PTX.next, setReg, hat.1, Site.pc]
      have hflt : (PTX.next (setReg t 9891 (.pred false))).fault = none := hat.2.2.2.1
      have hpr : (PTX.next (setReg t 9891 (.pred false))).regs 9891 = some (.pred false) := by
        simp [PTX.next, setReg]
      obtain ⟨t1, hpath, hpc1, hsub1, hacc1, hf1, hfr1⟩ :
          ∃ t1, execPath Assumptions.all L g (Paths6.path_entry_992 ++ Paths6.path_entry_993)
            (PTX.next (setReg t 9891 (.pred false))) = some t1 ∧
            t1.pc = 8772 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
            ∀ r ∈ 6496 :: 6499 :: kFinalAll, t1.regs r = t.regs r := by
        apply Exists.intro
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · pcc_corr [Paths6.path_entry_992, Paths6.path_entry_993, hpc, hflt, hpr]
        · exact rfl
        · exact rfl
        · exact rfl
        · exact rfl
        · exact fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))
      have htau := execPath_tau
        (Step.checkCodeTable_append Paths6.path_entry_992_ok Paths6.path_entry_993_ok) hpath
      refine .inl (.inr ⟨⟨.fw 1 1, v, 0⟩, t1, by
          simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
            Control.V.scheduler, Control.erase], htau,
        .inl ⟨?_, .inl rfl⟩⟩)
      have hfr := finalBase_frame hat.2.2.2.2.1
        ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
         hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
        (fun r hr => hfr1 r (.tail _ (.tail _ hr)))
      exact ⟨hpc1, hsub1, hacc1, hf1, hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2.1,
        hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2,
        reg_frame hat.2.2.2.2.2.2.2.2.2.2.2.1 (hfr1 6496 (.head _)),
        fun _ => reg_frame (hat.2.2.2.2.2.2.2.2.2.2.2.2 rfl) (hfr1 6499 (.tail _ (.head _)))⟩
    · have hpc : (PTX.next (setReg t 9891 (.pred true))).pc = 8773 := by
        simp [PTX.next, setReg, hat.1, Site.pc]
      have hflt : (PTX.next (setReg t 9891 (.pred true))).fault = none := hat.2.2.2.1
      have hpr : (PTX.next (setReg t 9891 (.pred true))).regs 9891 = some (.pred true) := by
        simp [PTX.next, setReg]
      obtain ⟨t1, hpath, hpc1, hsub1, hacc1, hf1, hfr1⟩ :
          ∃ t1, execPath Assumptions.all L g Paths6.path_entry_992
            (PTX.next (setReg t 9891 (.pred true))) = some t1 ∧
            t1.pc = 8775 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
            ∀ r ∈ 6496 :: kFinalAll, t1.regs r = t.regs r := by
        apply Exists.intro
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · pcc_corr [Paths6.path_entry_992, hpc, hflt, hpr]
        · exact rfl
        · exact hat.2.1
        · exact hat.2.2.1
        · exact rfl
        · exact fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))
      have htau1 := execPath_tau Paths6.path_entry_992_ok hpath
      rcases spanCross (L := L) (g := g) (a := 8775) (b := 8776) (keep := 6496 :: kFinalAll)
        (by decide) (by decide) (by decide) (by decide +kernel) hpc1 hf1 with
        ⟨t', htau2, hpc', hsub', hacc', hf', hregs'⟩ | ⟨t', htau2, hout⟩
      · refine .inl (.inr ⟨⟨.fld 1 0, v, 0⟩, t', by
            simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
              Control.V.scheduler, D.mk', Control.erase],
          htau1.trans htau2, .inl ⟨?_, .inl rfl⟩⟩)
        have hfr := finalBase_frame hat.2.2.2.2.1
          ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
           hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
          (fun r hr => (hregs' r (.tail _ hr)).trans (hfr1 r (.tail _ hr)))
        refine ⟨hpc', hsub'.trans hsub1, hacc'.trans hacc1, hf', hfr.1, hfr.2.1, hfr.2.2.1,
          hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2,
          reg_frame hat.2.2.2.2.2.2.2.2.2.2.2.1
            ((hregs' 6496 (.head _)).trans (hfr1 6496 (.head _))), ?_⟩
        refine ⟨by omega, by omega, by omega, by omega, by simp, by simp, by simp, by simp⟩
      · exact .inl (.inr ⟨⟨.fld 1 0, v, 0⟩, t', by
            simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
              Control.V.scheduler, D.mk', Control.erase],
          htau1.trans htau2, .inr hout⟩)

private abbrev w3_fwlPc (st : Fin 2) (j : Fin 16) : Nat := (Site.fwl st j).pc

private abbrev w3_fstPc (st : Fin 2) (j : Fin 16) (h : Fin 2) : Nat := (Site.fst st j h).pc

private def fldDstDisjoint (st : Fin 2) (j : Fin 16) : Bool :=
  match sAt (fldPc st j) with
  | some ⟨none, .tcLd ds _ .s32x32b none⟩ =>
    (kFinalChunk st).all (fun r => !ds.contains r)
  | _ => false

private theorem fldDstDisjoint_all : ∀ (st : Fin 2) (j : Fin 16), fldDstDisjoint st j = true := by
  decide +kernel

private def fldSpanCheck (st : Fin 2) (j : Fin 16) : Bool :=
  let a := fldPc st j + 1
  let b := w3_fwlPc st j
  ((Shard6.shardCode.drop (a - 7744)).take (b - a)).all (safeLocal (kFinalChunk st))

private theorem fldSpanCheck_all : ∀ (st : Fin 2) (j : Fin 16), fldSpanCheck st j = true := by
  decide +kernel

private def fwlSpanCheck (st : Fin 2) (j : Fin 16) : Bool :=
  let a := w3_fwlPc st j + 1
  let b := w3_fstPc st j 0
  ((Shard6.shardCode.drop (a - 7744)).take (b - a)).all (safeLocal (kFinalChunk st))

private theorem fwlSpanCheck_all : ∀ (st : Fin 2) (j : Fin 16), fwlSpanCheck st j = true := by
  decide +kernel

theorem stepAt_fld {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (st : Fin 2) (j : Fin 16) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.fld st j, v, k⟩ := by
  obtain ⟨ds, ta, hcode, hw⟩ := fld_code st j
  refine ⟨fun _ => ⟨_, hcode, rfl, rfl⟩, ?_⟩
  intro t e u ins hat hi hc hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  obtain ⟨a, vals, _, rfl, rfl⟩ := fires_tcLd_noWait_cont (hat.1 ▸ hw) hf
  have hdisj : ∀ r ∈ kFinalChunk st, r ∉ ds := by
    have hck := fldDstDisjoint_all st j
    unfold fldDstDisjoint at hck
    cases hs : sAt (fldPc st j) with
    | none => simp [hs] at hck
    | some ins' =>
      have heq := Option.some.inj ((sAt_kernel hs).symm.trans hcode)
      subst heq
      simp only [hs, List.all_eq_true, Bool.not_eq_true'] at hck
      intro r hr hmem; have h1 := hck r hr; simp [hmem] at h1
  have ha : 7746 ≤ fldPc st j + 1 := by fin_cases st <;> fin_cases j <;> decide
  have hab : fldPc st j + 1 ≤ w3_fwlPc st j := by fin_cases st <;> fin_cases j <;> decide
  have hb : w3_fwlPc st j ≤ 9206 := by fin_cases st <;> fin_cases j <;> decide
  have hpc0 : (setRegs (PTX.next t) ds vals).pc = fldPc st j + 1 := by
    rw [(setRegs_skel (PTX.next t) ds vals).1]; simp [PTX.next, hat.1, Site.pc]
  have hf0 : (setRegs (PTX.next t) ds vals).fault = none :=
    (setRegs_skel (PTX.next t) ds vals).2.2.2.trans hat.2.2.2.1
  refine step_of_span (a := fldPc st j + 1) (b := w3_fwlPc st j) (keep := kFinalChunk st) rfl
    ha hab hb (fldSpanCheck_all st j) hpc0 hf0 (.inl rfl)
    (fun t' hpc' hsub' hacc' hf' hregs => ?_)
  have heq : ∀ r ∈ kFinalChunk st, t'.regs r = t.regs r := fun r hr =>
    (hregs r hr).trans (setRegs_regs_notMem (t := PTX.next t) (vals := vals) (hdisj r hr))
  have hfr := finalBase_frame hat.2.2.2.2.1
    ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
     hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
    (fun r hr => heq r (List.mem_append_left _ (List.mem_append_left _ hr)))
  exact ⟨hpc', hsub'.trans ((setRegs_skel _ _ _).2.1.trans hat.2.1),
    hacc'.trans ((setRegs_skel _ _ _).2.2.1.trans hat.2.2.1), hf', hfr.1,
    hfr.2.1, hfr.2.2.1, hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2,
    reg_frame hat.2.2.2.2.2.2.2.2.2.2.2.1
      (heq 6496 (List.mem_append_left _ (List.mem_append_left _ (by decide)))),
    finalChunkAddrs_frame hat.2.2.2.2.2.2.2.2.2.2.2.2 heq⟩

theorem stepAt_fwl {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (st : Fin 2) (j : Fin 16) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.fwl st j, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hcode := fwl_code st j
  refine ⟨fun _ => ⟨_, hcode, rfl, rfl⟩, ?_⟩
  intro t e u ins hat hi hc hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl, tcTmpl, hb32, ↓reduceIte, pure, Except.pure, ofExec, Fires] at hf
  obtain ⟨rfl, hu⟩ := hf; obtain rfl := Option.some.inj hu.symm
  have ha : 7746 ≤ w3_fwlPc st j + 1 := by fin_cases st <;> fin_cases j <;> decide
  have hab : w3_fwlPc st j + 1 ≤ w3_fstPc st j 0 := by fin_cases st <;> fin_cases j <;> decide
  have hb : w3_fstPc st j 0 ≤ 9206 := by fin_cases st <;> fin_cases j <;> decide
  refine step_of_span (a := w3_fwlPc st j + 1) (b := w3_fstPc st j 0) (keep := kFinalChunk st) rfl
    ha hab hb (fwlSpanCheck_all st j) (by simp [PTX.next, hat.1, Site.pc])
    hat.2.2.2.1 (.inl rfl) (fun t' hpc' hsub' hacc' hf' hregs => ?_)
  have hfr := finalBase_frame hat.2.2.2.2.1
    ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
     hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
    (fun r hr => hregs r (List.mem_append_left _ (List.mem_append_left _ hr)))
  exact ⟨hpc', hsub'.trans hat.2.1, hacc'.trans hat.2.2.1, hf', hfr.1,
    hfr.2.1, hfr.2.2.1, hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2,
    reg_frame hat.2.2.2.2.2.2.2.2.2.2.2.1
      (hregs 6496 (List.mem_append_left _ (List.mem_append_left _ (by decide)))),
    finalChunkAddrs_frame hat.2.2.2.2.2.2.2.2.2.2.2.2 hregs⟩

private def fstH0SpanCheck (st : Fin 2) (j : Fin 16) : Bool :=
  let a := if j.val < 4 then w3_fstPc st j 0 + 2 else w3_fstPc st j 0 + 1
  let b := w3_fstPc st j 1
  ((Shard6.shardCode.drop (a - 7744)).take (b - a)).all (safeLocal (kFinalChunk st))

private theorem fstH0SpanCheck_all : ∀ (st : Fin 2) (j : Fin 16), fstH0SpanCheck st j = true := by
  decide +kernel

private def w3_addRR (pc dst s1 s2 : Nat) : Bool :=
  match sAt pc with
  | some ⟨none, .int ⟨.add, .int .s 32, false, [some d], [.reg a, .reg b]⟩⟩ =>
    d == dst && a == s1 && b == s2
  | _ => false

private theorem w3_addRR_code {pc dst s1 s2 : Nat} (h : w3_addRR pc dst s1 s2 = true) :
    kernel.code[pc]? = some ⟨none, .int ⟨.add, .int .s 32, false, [some dst],
      [.reg s1, .reg s2]⟩⟩ := by
  unfold w3_addRR at h
  split at h
  · rename_i d a b heq
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact sAt_kernel heq
  · simp at h

private def w3_addRI (pc dst s1 : Nat) (imm : Int) : Bool :=
  match sAt pc with
  | some ⟨none, .int ⟨.add, .int .s 32, false, [some d], [.reg a, .imm i]⟩⟩ =>
    d == dst && a == s1 && i == imm
  | _ => false

private theorem w3_addRI_code {pc dst s1 : Nat} {imm : Int} (h : w3_addRI pc dst s1 imm = true) :
    kernel.code[pc]? = some ⟨none, .int ⟨.add, .int .s 32, false, [some dst],
      [.reg s1, .imm imm]⟩⟩ := by
  unfold w3_addRI at h
  split at h
  · rename_i d a i heq
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact sAt_kernel heq
  · simp at h

private theorem w3_pcs : ∀ (st : Fin 2) (j : Fin 16),
    7746 ≤ w3_fstPc st j 0 ∧ w3_fstPc st j 0 + 2 ≤ w3_fstPc st j 1 ∧
    w3_fstPc st j 1 + 3 ≤ 9206 := by
  decide +kernel

private theorem fstH0AddCheck_all : ∀ (st : Fin 2) (j : Fin 16), j.val < 4 →
    w3_addRR (w3_fstPc st j 0 + 1) (memAddrRegAt (Site.pc (.fst st j 1)))
      (memAddrRegAt (Site.pc (.fst st j 0))) 6500 = true := by
  decide +kernel

private theorem fstH1TmCheck_all : ∀ (st : Fin 2) (j : Fin 16), j.val < 15 →
    w3_addRI (w3_fstPc st j 1 + 1) (tcAddrRegAt (fldPc st (j + 1))) 1629
      ((st.val * 128 + 8 * (j.val + 1) : Nat) : Int) = true ∧
    (Site.fld st (j + 1)).pc = w3_fstPc st j 1 + (if j.val < 3 then 3 else 2) := by
  decide +kernel

private theorem fstH1MemCheck_all : ∀ (st : Fin 2) (j : Fin 16), j.val < 3 →
    w3_addRR (w3_fstPc st j 1 + 2) (memAddrRegAt (Site.pc (.fst st (j + 1) 0)))
      (memAddrRegAt (Site.pc (.fst st (if j.val = 2 then 2 else 0) 0)))
      (if j.val = 1 then 6504 else 6502) = true := by
  decide +kernel

private theorem memAddrRegAt_fst00 (st : Fin 2) :
    memAddrRegAt (Site.pc (.fst st 0 0)) = if st.val = 0 then 6511 else 6508 := by
  fin_cases st <;> decide +kernel

private theorem fst_h0_dst_ne : ∀ (st : Fin 2) (j : Fin 16), j.val < 4 →
    (∀ r ∈ kFinalAll, r ≠ memAddrRegAt (Site.pc (.fst st j 1))) ∧
    (∀ k : Fin 16, tcAddrRegAt (fldPc st k) ≠ memAddrRegAt (Site.pc (.fst st j 1))) ∧
    (∀ (k : Fin 16) (h' : Fin 2), k.val < 4 → (k.val ≠ j.val ∨ h' ≠ 1) →
      memAddrRegAt (Site.pc (.fst st k h')) ≠ memAddrRegAt (Site.pc (.fst st j 1))) := by
  decide +kernel

private theorem fst_h1_tm_dst_ne : ∀ (st : Fin 2) (j : Fin 16), j.val < 15 →
    (∀ r ∈ kFinalAll, r ≠ tcAddrRegAt (fldPc st (j + 1))) ∧
    (∀ (k : Fin 16) (h' : Fin 2), k.val < 4 →
      memAddrRegAt (Site.pc (.fst st k h')) ≠ tcAddrRegAt (fldPc st (j + 1))) := by
  decide +kernel

private theorem fst_h1_mem_dst_ne : ∀ (st : Fin 2) (j : Fin 16), j.val < 3 →
    (∀ r ∈ kFinalAll, r ≠ memAddrRegAt (Site.pc (.fst st (j + 1) 0))) ∧
    tcAddrRegAt (fldPc st (j + 1)) ≠ memAddrRegAt (Site.pc (.fst st (j + 1) 0)) ∧
    (∀ (k : Fin 16) (h' : Fin 2), k.val < 4 → (k.val ≠ j.val + 1 ∨ h' ≠ 0) →
      memAddrRegAt (Site.pc (.fst st k h')) ≠ memAddrRegAt (Site.pc (.fst st (j + 1) 0))) := by
  decide +kernel

private def w3_fstLen (st : Fin 2) (j : Fin 16) (h : Fin 2) : Bool :=
  match sAt (Site.fst st j h).pc with
  | some ⟨none, .mem a⟩ => a.srcs.length == 4
  | _ => false

private theorem w3_fstLen_all : ∀ st j h, w3_fstLen st j h = true := by decide +kernel

private theorem w3_fst_len {st : Fin 2} {j : Fin 16} {h : Fin 2} {a : MemAccess}
    (hc : kernel.code[(Site.fst st j h).pc]? = some ⟨none, .mem a⟩) : a.srcs.length = 4 := by
  have hck := w3_fstLen_all st j h
  unfold w3_fstLen at hck
  cases hs : sAt (Site.fst st j h).pc with
  | none => simp [hs] at hck
  | some ins =>
    rw [hs] at hck
    obtain rfl := Option.some.inj ((sAt_kernel hs).symm.trans hc)
    simpa using hck

private abbrev W3Res (p : Params) (L : Launch) (g : Nat) (d : Control.D) (e : Event)
    (u : TState) : Prop :=
  ((Control.code p L g).next d e = some none ∨
      ∃ d' t', (Control.code p L g).next d e = some (some d') ∧
        Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧
        GoodF (Control.code p L g) d' t') ∨
    ((Control.code p L g).next d e = none ∧
      Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u)

private theorem w3_h0_src {p : Params} {L : Launch} {g : Nat} {st : Fin 2} {j : Fin 16}
    {v : V} {k : Fin 4} {t : TState} (hj4 : j.val < 4)
    (hat : Control.AtD p L g ⟨.fst st j 0, v, k⟩ t) :
    ∃ xv, t.regs (memAddrRegAt (Site.pc (.fst st j 0))) = some (w32 xv) ∧
      (j.val = 0 → xv = FinalStageBase L g st) ∧
      (j.val = 1 → xv = add32 (FinalStageBase L g st)
        (sel (scmpi .eq .b (andi (tidW L g) 2) 0) (i32 32) (i32 (-32)))) ∧
      (j.val = 2 → xv = add32 (FinalStageBase L g st)
        (sel (scmpi .eq .b (andi (tidW L g) 4) 0) (i32 64) (i32 (-64)))) ∧
      (j.val = 3 → xv = add32 (add32 (FinalStageBase L g st)
        (sel (scmpi .eq .b (andi (tidW L g) 4) 0) (i32 64) (i32 (-64))))
        (sel (scmpi .eq .b (andi (tidW L g) 2) 0) (i32 32) (i32 (-32)))) := by
  have hca := hat.2.2.2.2.2.2.2.2.2.2.2.2
  rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3) with hj | hj | hj | hj
  · obtain rfl : j = 0 := Fin.ext hj
    refine ⟨FinalStageBase L g st, ?_, fun _ => rfl, by omega, by omega, by omega⟩
    rw [memAddrRegAt_fst00]
    fin_cases st
    · exact reg_of_dst hat.2.2.2.2.2.2.2.1.2.2.2.2.2.1
    · exact reg_of_dst hat.2.2.2.2.2.2.2.1.2.2.2.2.1
  · obtain rfl : j = 1 := Fin.ext hj
    exact ⟨_, hca.2.1 (by decide), by omega, fun _ => rfl, by omega, by omega⟩
  · obtain rfl : j = 2 := Fin.ext hj
    exact ⟨_, hca.2.2.1 (by decide), by omega, by omega, fun _ => rfl, by omega⟩
  · obtain rfl : j = 3 := Fin.ext hj
    exact ⟨_, hca.2.2.2.1 (by decide), by omega, by omega, by omega, fun _ => rfl⟩

private theorem w3_fca_h0 {L : Launch} {g : Nat} {st : Fin 2} {j : Fin 16} {t t' : TState}
    {xv : BitVec 64} (hj4 : j.val < 4) (hca : FinalChunkAddrs L g st j false t)
    (hkeep : ∀ r ∈ kFinalChunk st, r ≠ memAddrRegAt (Site.pc (.fst st j 1)) →
      t'.regs r = t.regs r)
    (hdst : t'.regs (memAddrRegAt (Site.pc (.fst st j 1))) = some (w32 (add32 xv
      (sel (scmpi .eq .b (andi (tidW L g) 1) 0) (i32 16) (i32 (-16))))))
    (hx0 : j.val = 0 → xv = FinalStageBase L g st)
    (hx1 : j.val = 1 → xv = add32 (FinalStageBase L g st)
      (sel (scmpi .eq .b (andi (tidW L g) 2) 0) (i32 32) (i32 (-32))))
    (hx2 : j.val = 2 → xv = add32 (FinalStageBase L g st)
      (sel (scmpi .eq .b (andi (tidW L g) 4) 0) (i32 64) (i32 (-64))))
    (hx3 : j.val = 3 → xv = add32 (add32 (FinalStageBase L g st)
      (sel (scmpi .eq .b (andi (tidW L g) 4) 0) (i32 64) (i32 (-64))))
      (sel (scmpi .eq .b (andi (tidW L g) 2) 0) (i32 32) (i32 (-32)))) :
    FinalChunkAddrs L g st j true t' := by
  obtain ⟨_, hne2, hne3⟩ := fst_h0_dst_ne st j hj4
  have htc : ∀ k' : Fin 16, t'.regs (tcAddrRegAt (fldPc st k')) =
      t.regs (tcAddrRegAt (fldPc st k')) := fun k' =>
    hkeep _ (List.mem_append_left _ (List.mem_append_right _ (tcAddrRegAt_fld_mem st k')))
      (hne2 k')
  have hm : ∀ (k' : Fin 16) (h' : Fin 2), k'.val < 4 → (k'.val ≠ j.val ∨ h' ≠ 1) →
      t'.regs (memAddrRegAt (Site.pc (.fst st k' h'))) =
      t.regs (memAddrRegAt (Site.pc (.fst st k' h'))) := fun k' h' hk hn =>
    hkeep _ (List.mem_append_right _ (memAddrRegAt_fst_mem st ⟨k'.val, hk⟩ h'))
      (hne3 k' h' hk hn)
  refine ⟨fun hj => by rw [htc j]; exact hca.1 hj,
    fun hj => by rw [hm 1 0 (by decide) (.inr (by decide))]; exact hca.2.1 hj,
    fun hj => by rw [hm 2 0 (by decide) (.inr (by decide))]; exact hca.2.2.1 hj,
    fun hj => by rw [hm 3 0 (by decide) (.inr (by decide))]; exact hca.2.2.2.1 hj,
    fun hj => ?_, fun hj => ?_, fun hj => ?_, fun hj => ?_⟩
  · by_cases h : j.val = 0
    · obtain rfl : j = 0 := Fin.ext h
      rw [hdst, hx0 rfl]
    · rw [hm 0 1 (by decide) (.inl (by simp only [Fin.val_zero]; omega))]
      exact hca.2.2.2.2.1 (.inr (by rcases hj with ⟨h1, _⟩ | h1 <;> omega))
  · by_cases h : j.val = 1
    · obtain rfl : j = 1 := Fin.ext h
      rw [hdst, hx1 rfl]
    · rw [hm 1 1 (by decide) (.inl (fun he => h (he.symm.trans rfl)))]
      exact hca.2.2.2.2.2.1 (.inr (by rcases hj with ⟨h1, _⟩ | h1 <;> omega))
  · by_cases h : j.val = 2
    · obtain rfl : j = 2 := Fin.ext h
      rw [hdst, hx2 rfl]
    · rw [hm 2 1 (by decide) (.inl (fun he => h (he.symm.trans rfl)))]
      exact hca.2.2.2.2.2.2.1 (.inr (by rcases hj with ⟨h1, _⟩ | h1 <;> omega))
  · by_cases h : j.val = 3
    · obtain rfl : j = 3 := Fin.ext h
      rw [hdst, hx3 rfl]
    · rw [hm 3 1 (by decide) (.inl (fun he => h (he.symm.trans rfl)))]
      exact hca.2.2.2.2.2.2.2 (.inr (by rcases hj with ⟨h1, _⟩ | h1 <;> omega))

private theorem w3_fst_h0_lt4 {p : Params} {L : Launch} {g : Nat} {st : Fin 2} {j : Fin 16}
    {v : V} {k : Fin 4} {e : Event} {t : TState} (hlt : ¬ k.val < 3) (hj4 : j.val < 4)
    (hat : Control.AtD p L g ⟨.fst st j 0, v, k⟩ t) :
    W3Res p L g ⟨.fst st j 0, v, k⟩ e { PTX.next t with sub := 0 } := by
  obtain ⟨hne1, -, -⟩ := fst_h0_dst_ne st j hj4
  obtain ⟨hp0, hp1, hp2⟩ := w3_pcs st j
  have hadd := w3_addRR_code (fstH0AddCheck_all st j hj4)
  have hpc1 : ({ PTX.next t with sub := 0 } : TState).pc = w3_fstPc st j 0 + 1 :=
    congrArg (· + 1) hat.1
  have hd1 : t.regs 6500 =
      some (w32 (sel (scmpi .eq .b (andi (tidW L g) 1) 0) (i32 16) (i32 (-16)))) :=
    reg_of_dst hat.2.2.2.2.2.2.2.1.2.1
  obtain ⟨xv, hxv, hx0, hx1, hx2, hx3⟩ := w3_h0_src hj4 hat
  have htau1 := tau_add32_reg (L := L) (g := g) (t := { PTX.next t with sub := 0 })
    (by rw [hpc1]; omega) (by rw [hpc1]; exact hadd) hat.2.2.2.1 hxv hd1
  have hchk := fstH0SpanCheck_all st j
  simp only [fstH0SpanCheck, hj4, ↓reduceIte] at hchk
  have hnext : (Control.code p L g).next ⟨.fst st j 0, v, k⟩ e =
      some (some ⟨.fst st j 1, v, 0⟩) := by
    simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
      Control.V.scheduler, hlt, D.mk', Control.erase]
  rcases spanCross (L := L) (g := g) (a := w3_fstPc st j 0 + 2) (b := w3_fstPc st j 1)
    (keep := kFinalChunk st) (by omega) hp1 (by omega) hchk
    (t := PTX.next (setReg { PTX.next t with sub := 0 } (memAddrRegAt (Site.pc (.fst st j 1)))
      (w32 (add32 xv (sel (scmpi .eq .b (andi (tidW L g) 1) 0) (i32 16) (i32 (-16)))))))
    (by show ({ PTX.next t with sub := 0 } : TState).pc + 1 = _; omega)
    hat.2.2.2.1 with ⟨t', htau2, hpc', hsub', hacc', hf', hregs'⟩ | ⟨t', htau2, hout⟩
  · refine .inl (.inr ⟨⟨.fst st j 1, v, 0⟩, t', hnext, .head htau1 htau2,
      .inl ⟨?_, .inl rfl⟩⟩)
    have hkeep : ∀ r ∈ kFinalChunk st, r ≠ memAddrRegAt (Site.pc (.fst st j 1)) →
        t'.regs r = t.regs r := fun r hr hne =>
      (hregs' r hr).trans (setReg_regs_ne (t := { PTX.next t with sub := 0 }) hne)
    have hfA : ∀ r ∈ kFinalAll, t'.regs r = t.regs r := fun r hr =>
      hkeep r (List.mem_append_left _ (List.mem_append_left _ hr)) (hne1 r hr)
    have hfr := finalBase_frame hat.2.2.2.2.1
      ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
       hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩ hfA
    have hdst : t'.regs (memAddrRegAt (Site.pc (.fst st j 1))) = some (w32 (add32 xv
        (sel (scmpi .eq .b (andi (tidW L g) 1) 0) (i32 16) (i32 (-16))))) := by
      rw [hregs' _ (List.mem_append_right _ (memAddrRegAt_fst_mem st ⟨j.val, hj4⟩ 1))]
      simp [PTX.next, setReg]
    exact ⟨hpc', hsub', hacc'.trans hat.2.2.1, hf', hfr.1, hfr.2.1, hfr.2.2.1,
      hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2,
      reg_frame hat.2.2.2.2.2.2.2.2.2.2.2.1 (hfA 6496 (by decide)),
      w3_fca_h0 hj4 hat.2.2.2.2.2.2.2.2.2.2.2.2 hkeep hdst hx0 hx1 hx2 hx3⟩
  · exact .inl (.inr ⟨⟨.fst st j 1, v, 0⟩, t', hnext, .head htau1 htau2, .inr hout⟩)

private theorem w3_fst_h0_ge4 {p : Params} {L : Launch} {g : Nat} {st : Fin 2} {j : Fin 16}
    {v : V} {k : Fin 4} {e : Event} {t : TState} (hlt : ¬ k.val < 3) (hj4 : ¬ j.val < 4)
    (hat : Control.AtD p L g ⟨.fst st j 0, v, k⟩ t) :
    W3Res p L g ⟨.fst st j 0, v, k⟩ e { PTX.next t with sub := 0 } := by
  obtain ⟨hp0, hp1, hp2⟩ := w3_pcs st j
  have hchk := fstH0SpanCheck_all st j
  simp only [fstH0SpanCheck, hj4, ↓reduceIte] at hchk
  have hnext : (Control.code p L g).next ⟨.fst st j 0, v, k⟩ e =
      some (some ⟨.fst st j 1, v, 0⟩) := by
    simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
      Control.V.scheduler, hlt, D.mk', Control.erase]
  refine step_of_span (a := w3_fstPc st j 0 + 1) (b := w3_fstPc st j 1)
    (keep := kFinalChunk st) hnext (by omega) (by omega) (by omega) hchk
    (congrArg (· + 1) hat.1) hat.2.2.2.1 (.inl rfl)
    (fun t' hpc' hsub' hacc' hf' hregs => ?_)
  have hfr := finalBase_frame hat.2.2.2.2.1
    ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
     hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
    (fun r hr => hregs r (List.mem_append_left _ (List.mem_append_left _ hr)))
  have hca := finalChunkAddrs_frame hat.2.2.2.2.2.2.2.2.2.2.2.2 hregs
  refine ⟨hpc', hsub', hacc'.trans hat.2.2.1, hf', hfr.1, hfr.2.1, hfr.2.2.1,
    hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2,
    reg_frame hat.2.2.2.2.2.2.2.2.2.2.2.1
      (hregs 6496 (List.mem_append_left _ (List.mem_append_left _ (by decide)))), ?_⟩
  exact ⟨hca.1, hca.2.1, hca.2.2.1, hca.2.2.2.1,
    fun _ => hca.2.2.2.2.1 (.inr (by omega)),
    fun _ => hca.2.2.2.2.2.1 (.inr (by omega)),
    fun _ => hca.2.2.2.2.2.2.1 (.inr (by omega)),
    fun _ => hca.2.2.2.2.2.2.2 (.inr (by omega))⟩

private theorem w3_val_succ {j : Fin 16} (hj : j.val < 15) : (j + 1).val = j.val + 1 := by
  rw [Fin.val_add]; simp only [Fin.val_one]; omega

private theorem w3_cond {a n : Nat} (h : (a + 1 = n ∧ false = true) ∨ a + 1 ≥ n + 1) :
    (a = n ∧ true = true) ∨ a ≥ n + 1 := by
  rcases h with ⟨_, h⟩ | h
  · cases h
  · by_cases h' : a = n
    · exact .inl ⟨h', rfl⟩
    · exact .inr (by omega)

private theorem w3_fca_h1 {L : Launch} {g : Nat} {st : Fin 2} {j : Fin 16} {t t' : TState}
    (hj : j.val < 15) (hca : FinalChunkAddrs L g st j true t)
    (htm : t'.regs (tcAddrRegAt (fldPc st (j + 1))) =
      some (w32 (addi (tm0 L g) ((st.val * 128 + 8 * (j.val + 1) : Nat) : Int))))
    (hm : ∀ (k' : Fin 16) (h' : Fin 2), k'.val < 4 → (k'.val ≠ j.val + 1 ∨ h' ≠ 0) →
      t'.regs (memAddrRegAt (Site.pc (.fst st k' h'))) =
      t.regs (memAddrRegAt (Site.pc (.fst st k' h'))))
    (hnew : j.val < 3 → t'.regs (memAddrRegAt (Site.pc (.fst st (j + 1) 0))) =
      some (w32 (if j.val = 0 then add32 (FinalStageBase L g st)
          (sel (scmpi .eq .b (andi (tidW L g) 2) 0) (i32 32) (i32 (-32)))
        else if j.val = 1 then add32 (FinalStageBase L g st)
          (sel (scmpi .eq .b (andi (tidW L g) 4) 0) (i32 64) (i32 (-64)))
        else add32 (add32 (FinalStageBase L g st)
          (sel (scmpi .eq .b (andi (tidW L g) 4) 0) (i32 64) (i32 (-64))))
          (sel (scmpi .eq .b (andi (tidW L g) 2) 0) (i32 32) (i32 (-32)))))) :
    FinalChunkAddrs L g st (j + 1) false t' := by
  have hJ := w3_val_succ hj
  refine ⟨fun _ => ?_, fun hj' => ?_, fun hj' => ?_, fun hj' => ?_,
    fun hj' => ?_, fun hj' => ?_, fun hj' => ?_, fun hj' => ?_⟩
  · rw [htm, hJ]
    fin_cases st
    · simp
    · congr 3
  · by_cases h : j.val = 0
    · rw [show (1 : Fin 16) = j + 1 from Fin.ext (by rw [hJ, h]; rfl), hnew (by omega)]
      simp [h]
    · rw [hm 1 0 (by decide) (.inl (by simp only [Fin.val_one]; omega))]
      exact hca.2.1 (by omega)
  · by_cases h : j.val = 1
    · rw [show (2 : Fin 16) = j + 1 from Fin.ext (by rw [hJ, h]; rfl), hnew (by omega)]
      simp [h]
    · rw [hm 2 0 (by decide) (.inl (fun he => h (by have := he.symm; simp at this; omega)))]
      exact hca.2.2.1 (by omega)
  · by_cases h : j.val = 2
    · rw [show (3 : Fin 16) = j + 1 from Fin.ext (by rw [hJ, h]; rfl), hnew (by omega)]
      simp [h]
    · rw [hm 3 0 (by decide) (.inl (fun he => h (by have := he.symm; simp at this; omega)))]
      exact hca.2.2.2.1 (by omega)
  · rw [hm 0 1 (by decide) (.inr (by decide))]
    rw [hJ] at hj'; exact hca.2.2.2.2.1 (w3_cond hj')
  · rw [hm 1 1 (by decide) (.inr (by decide))]
    rw [hJ] at hj'; exact hca.2.2.2.2.2.1 (w3_cond hj')
  · rw [hm 2 1 (by decide) (.inr (by decide))]
    rw [hJ] at hj'; exact hca.2.2.2.2.2.2.1 (w3_cond hj')
  · rw [hm 3 1 (by decide) (.inr (by decide))]
    rw [hJ] at hj'; exact hca.2.2.2.2.2.2.2 (w3_cond hj')

private theorem w3_regs1 {t : TState} {a r : Nat} {va : Value} (h : r ≠ a) :
    (PTX.next (setReg t a va)).regs r = t.regs r := by
  simp [PTX.next, setReg, Function.update_of_ne h]

private theorem w3_regs1_self {t : TState} {a : Nat} {va : Value} :
    (PTX.next (setReg t a va)).regs a = some va := by
  simp [PTX.next, setReg]

private theorem w3_regs2 {t : TState} {a b r : Nat} {va vb : Value} (ha : r ≠ a) (hb : r ≠ b) :
    (PTX.next (setReg (PTX.next (setReg t a va)) b vb)).regs r = t.regs r := by
  simp [PTX.next, setReg, Function.update_of_ne ha, Function.update_of_ne hb]

private theorem w3_h1_core {p : Params} {L : Launch} {g : Nat} {st : Fin 2} {j : Fin 16}
    {v : V} {k : Fin 4} {e : Event} {t u : TState} (hlt : ¬ k.val < 3) (hj : j.val < 15)
    (hat : Control.AtD p L g ⟨.fst st j 1, v, k⟩ t)
    (hrun : Relation.ReflTransGen (Tau kernel Assumptions.all L g)
      { PTX.next t with sub := 0 } u)
    (hpc : u.pc = (Site.fld st (j + 1)).pc) (hsub : u.sub = 0) (hacc : u.acc = t.acc)
    (hf : u.fault = none) (hA : ∀ r ∈ kFinalAll, u.regs r = t.regs r)
    (htm : u.regs (tcAddrRegAt (fldPc st (j + 1))) =
      some (w32 (addi (tm0 L g) ((st.val * 128 + 8 * (j.val + 1) : Nat) : Int))))
    (hm : ∀ (k' : Fin 16) (h' : Fin 2), k'.val < 4 → (k'.val ≠ j.val + 1 ∨ h' ≠ 0) →
      u.regs (memAddrRegAt (Site.pc (.fst st k' h'))) =
      t.regs (memAddrRegAt (Site.pc (.fst st k' h'))))
    (hnew : j.val < 3 → u.regs (memAddrRegAt (Site.pc (.fst st (j + 1) 0))) =
      some (w32 (if j.val = 0 then add32 (FinalStageBase L g st)
          (sel (scmpi .eq .b (andi (tidW L g) 2) 0) (i32 32) (i32 (-32)))
        else if j.val = 1 then add32 (FinalStageBase L g st)
          (sel (scmpi .eq .b (andi (tidW L g) 4) 0) (i32 64) (i32 (-64)))
        else add32 (add32 (FinalStageBase L g st)
          (sel (scmpi .eq .b (andi (tidW L g) 4) 0) (i32 64) (i32 (-64))))
          (sel (scmpi .eq .b (andi (tidW L g) 2) 0) (i32 32) (i32 (-32)))))) :
    W3Res p L g ⟨.fst st j 1, v, k⟩ e { PTX.next t with sub := 0 } := by
  have h15 : ¬ j.val = 15 := by omega
  refine .inl (.inr ⟨⟨.fld st (j + 1), v, 0⟩, u, ?_, hrun, .inl ⟨?_, .inl rfl⟩⟩)
  · simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
      Control.V.scheduler, hlt, h15, D.mk', Control.erase]
  · have hfr := finalBase_frame hat.2.2.2.2.1
      ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
       hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩ hA
    exact ⟨hpc, hsub, hacc.trans hat.2.2.1, hf, hfr.1, hfr.2.1, hfr.2.2.1,
      hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2,
      reg_frame hat.2.2.2.2.2.2.2.2.2.2.2.1 (hA 6496 (by decide)),
      w3_fca_h1 hj hat.2.2.2.2.2.2.2.2.2.2.2.2 htm hm hnew⟩

private theorem w3_fst_h1_last {p : Params} {L : Launch} {g : Nat} {st : Fin 2} {j : Fin 16}
    {v : V} {k : Fin 4} {e : Event} {t : TState} (hlt : ¬ k.val < 3) (h15 : j.val = 15)
    (hat : Control.AtD p L g ⟨.fst st j 1, v, k⟩ t) :
    W3Res p L g ⟨.fst st j 1, v, k⟩ e { PTX.next t with sub := 0 } := by
  have hpc : ({ PTX.next t with sub := 0 } : TState).pc = (Site.fence st).pc := by
    show t.pc + 1 = _
    rw [hat.1]
    obtain rfl : j = 15 := Fin.ext h15
    fin_cases st <;> rfl
  refine .inl (.inr ⟨⟨.fence st, v, 0⟩, { PTX.next t with sub := 0 }, ?_, .refl,
    .inl ⟨?_, .inl rfl⟩⟩)
  · simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
      Control.V.scheduler, hlt, h15, D.mk', Control.erase]
  · exact ⟨hpc, rfl, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1, hat.2.2.2.2.2.1,
      hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
      hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1,
      fun _ => hat.2.2.2.2.2.2.2.2.2.2.2.1⟩

private theorem w3_h1_lt3_gen {p : Params} {L : Launch} {g : Nat} {st : Fin 2} {j : Fin 16}
    {v : V} {k : Fin 4} {e : Event} {t : TState} {X Y : BitVec 64} (hlt : ¬ k.val < 3)
    (hj3 : j.val < 3) (hat : Control.AtD p L g ⟨.fst st j 1, v, k⟩ t)
    (hX : t.regs (memAddrRegAt (Site.pc (.fst st (if j.val = 2 then 2 else 0) 0))) =
      some (w32 X))
    (hY : t.regs (if j.val = 1 then 6504 else 6502) = some (w32 Y))
    (hXY : add32 X Y = if j.val = 0 then add32 (FinalStageBase L g st)
          (sel (scmpi .eq .b (andi (tidW L g) 2) 0) (i32 32) (i32 (-32)))
        else if j.val = 1 then add32 (FinalStageBase L g st)
          (sel (scmpi .eq .b (andi (tidW L g) 4) 0) (i32 64) (i32 (-64)))
        else add32 (add32 (FinalStageBase L g st)
          (sel (scmpi .eq .b (andi (tidW L g) 4) 0) (i32 64) (i32 (-64))))
          (sel (scmpi .eq .b (andi (tidW L g) 2) 0) (i32 32) (i32 (-32)))) :
    W3Res p L g ⟨.fst st j 1, v, k⟩ e { PTX.next t with sub := 0 } := by
  have hj : j.val < 15 := by omega
  obtain ⟨hcodeTm, hfpc⟩ := fstH1TmCheck_all st j hj
  obtain ⟨hA1, hM1⟩ := fst_h1_tm_dst_ne st j hj
  obtain ⟨hA2, hT2, hM2⟩ := fst_h1_mem_dst_ne st j hj3
  have hmc := w3_addRR_code (fstH1MemCheck_all st j hj3)
  obtain ⟨hp0, hp1, hp2⟩ := w3_pcs st j
  have hpc1 : ({ PTX.next t with sub := 0 } : TState).pc = w3_fstPc st j 1 + 1 :=
    congrArg (· + 1) hat.1
  have htm0 : t.regs 1629 = some (w32 (tm0 L g)) :=
    reg_of_dst hat.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1
  have htau1 := tau_add32_imm (L := L) (g := g) (t := { PTX.next t with sub := 0 })
    (by rw [hpc1]; omega) (by rw [hpc1]; exact w3_addRI_code hcodeTm) hat.2.2.2.1 htm0
  have hs1k : (if j.val = 2 then (2 : Fin 16) else 0).val < 4 := by split <;> decide
  have hs2A : (if j.val = 1 then 6504 else 6502) ∈ kFinalAll := by split <;> decide
  have hpc2 : (PTX.next (setReg { PTX.next t with sub := 0 } (tcAddrRegAt (fldPc st (j + 1)))
      (w32 (addi (tm0 L g) ((st.val * 128 + 8 * (j.val + 1) : Nat) : Int))))).pc =
      w3_fstPc st j 1 + 2 := by
    show ({ PTX.next t with sub := 0 } : TState).pc + 1 = _
    omega
  have htau2 := tau_add32_reg (L := L) (g := g)
    (t := PTX.next (setReg { PTX.next t with sub := 0 } (tcAddrRegAt (fldPc st (j + 1)))
      (w32 (addi (tm0 L g) ((st.val * 128 + 8 * (j.val + 1) : Nat) : Int)))))
    (by rw [hpc2]; omega) (by rw [hpc2]; exact hmc)
    hat.2.2.2.1 ((w3_regs1 (hM1 _ 0 hs1k)).trans hX) ((w3_regs1 (hA1 _ hs2A)).trans hY)
  refine w3_h1_core hlt hj hat (.head htau1 (.head htau2 .refl)) ?_ rfl rfl hat.2.2.2.1
    (fun r hr => w3_regs2 (hA1 r hr) (hA2 r hr)) ?_
    (fun k' h' hk hn => w3_regs2 (hM1 k' h' hk) (hM2 k' h' hk hn))
    (fun _ => w3_regs1_self.trans (by rw [hXY]))
  · rw [hfpc]; simp only [hj3, ↓reduceIte]
    show ({ PTX.next t with sub := 0 } : TState).pc + 1 + 1 = _
    omega
  · exact (w3_regs1 hT2).trans w3_regs1_self

private theorem w3_fst_h1_lt3 {p : Params} {L : Launch} {g : Nat} {st : Fin 2} {j : Fin 16}
    {v : V} {k : Fin 4} {e : Event} {t : TState} (hlt : ¬ k.val < 3) (hj3 : j.val < 3)
    (hat : Control.AtD p L g ⟨.fst st j 1, v, k⟩ t) :
    W3Res p L g ⟨.fst st j 1, v, k⟩ e { PTX.next t with sub := 0 } := by
  have h00 : t.regs (memAddrRegAt (Site.pc (.fst st 0 0))) =
      some (w32 (FinalStageBase L g st)) := by
    rw [memAddrRegAt_fst00]
    fin_cases st
    · exact reg_of_dst hat.2.2.2.2.2.2.2.1.2.2.2.2.2.1
    · exact reg_of_dst hat.2.2.2.2.2.2.2.1.2.2.2.2.1
  have hd2 : t.regs 6502 =
      some (w32 (sel (scmpi .eq .b (andi (tidW L g) 2) 0) (i32 32) (i32 (-32)))) :=
    reg_of_dst hat.2.2.2.2.2.2.2.1.2.2.1
  have hd4 : t.regs 6504 =
      some (w32 (sel (scmpi .eq .b (andi (tidW L g) 4) 0) (i32 64) (i32 (-64)))) :=
    reg_of_dst hat.2.2.2.2.2.2.2.1.2.2.2.1
  rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2) with hj | hj | hj
  · obtain rfl : j = 0 := Fin.ext hj
    exact w3_h1_lt3_gen hlt hj3 hat h00 hd2 rfl
  · obtain rfl : j = 1 := Fin.ext hj
    exact w3_h1_lt3_gen hlt hj3 hat h00 hd4 rfl
  · obtain rfl : j = 2 := Fin.ext hj
    exact w3_h1_lt3_gen hlt hj3 hat (hat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)) hd2 rfl

private theorem w3_fst_h1_ge3 {p : Params} {L : Launch} {g : Nat} {st : Fin 2} {j : Fin 16}
    {v : V} {k : Fin 4} {e : Event} {t : TState} (hlt : ¬ k.val < 3) (h15 : ¬ j.val = 15)
    (hj3 : ¬ j.val < 3) (hat : Control.AtD p L g ⟨.fst st j 1, v, k⟩ t) :
    W3Res p L g ⟨.fst st j 1, v, k⟩ e { PTX.next t with sub := 0 } := by
  have hj : j.val < 15 := by omega
  obtain ⟨hcodeTm, hfpc⟩ := fstH1TmCheck_all st j hj
  obtain ⟨hA1, hM1⟩ := fst_h1_tm_dst_ne st j hj
  obtain ⟨hp0, hp1, hp2⟩ := w3_pcs st j
  have hpc1 : ({ PTX.next t with sub := 0 } : TState).pc = w3_fstPc st j 1 + 1 :=
    congrArg (· + 1) hat.1
  have htm0 : t.regs 1629 = some (w32 (tm0 L g)) :=
    reg_of_dst hat.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1
  have htau1 := tau_add32_imm (L := L) (g := g) (t := { PTX.next t with sub := 0 })
    (by rw [hpc1]; omega) (by rw [hpc1]; exact w3_addRI_code hcodeTm) hat.2.2.2.1 htm0
  refine w3_h1_core hlt hj hat (.head htau1 .refl) ?_ rfl rfl hat.2.2.2.1
    (fun r hr => w3_regs1 (hA1 r hr)) w3_regs1_self
    (fun k' h' hk _ => w3_regs1 (hM1 k' h' hk)) (fun h => absurd h hj3)
  rw [hfpc]; simp only [hj3, ↓reduceIte]
  show ({ PTX.next t with sub := 0 } : TState).pc + 1 = _
  omega

theorem stepAt_fst {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (st : Fin 2) (j : Fin 16) (h : Fin 2) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.fst st j h, v, k⟩ := by
  obtain ⟨a, b, bw, hcode, hru, hsp, hb, hk', hsem⟩ := fst_code st j h
  have hlen := w3_fst_len hcode
  refine ⟨fun _ => ⟨_, hcode, by simp [Op.isLocal, hk'], rfl⟩, ?_⟩
  intro t e u ins hat _ hc hf
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  have hu := fires_store_cont hru hsp hb hk' hsem hf; subst hu
  by_cases hlt : k.val < 3
  · have hst := afterStore_eq hlen (hat.2.1.symm ▸ hlt)
    refine .inl (.inr ⟨⟨.fst st j h, v, ⟨k.val + 1, by omega⟩⟩, afterStore t a.srcs, ?_,
      .refl, .inl ⟨?_, .inr (by simp [Site.midOk])⟩⟩)
    · simp only [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
        Control.V.scheduler, hlt, ↓reduceIte, Control.erase, Option.map_some, Option.some.injEq]
      congr 2
      exact Fin.ext (by simp [Fin.val_add]; omega)
    · rw [hst]
      exact ⟨hat.1, by simp [hat.2.1], hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1, hat.2.2.2.2.2⟩
  · have hk3 : k.val = 3 := by omega
    have hst := afterStore_last hlen (hat.2.1.trans hk3)
    rw [hst]
    fin_cases h
    · by_cases hj4 : j.val < 4
      · exact w3_fst_h0_lt4 hlt hj4 hat
      · exact w3_fst_h0_ge4 hlt hj4 hat
    · by_cases h15 : j.val = 15
      · exact w3_fst_h1_last hlt h15 hat
      · by_cases hj3 : j.val < 3
        · exact w3_fst_h1_lt3 hlt hj3 hat
        · exact w3_fst_h1_ge3 hlt h15 hj3 hat

theorem stepAt_fence {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (st : Fin 2) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.fence st, v, k⟩ := by
  fin_cases st
  · refine ⟨fun _ => ⟨_, Shard6.code_fence_3, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_fence_3)
    simp only [eventTmpl, Fires] at hf
    obtain ⟨_, hu⟩ := hf; obtain rfl := Option.some.inj hu.symm
    refine .inl (.inr ⟨⟨.fdone 0 0, v, 0⟩, PTX.next t, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
    exact ⟨by simp [PTX.next, hat.1, Site.pc], hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1,
      hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
      hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1,
      fun _ => hat.2.2.2.2.2.2.2.2.2.2.2 (.inl rfl)⟩
  · refine ⟨fun _ => ⟨_, Shard6.code_fence_4, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_fence_4)
    simp only [eventTmpl, Fires] at hf
    obtain ⟨_, hu⟩ := hf; obtain rfl := Option.some.inj hu.symm
    refine .inl (.inr ⟨⟨.fdone 1 0, v, 0⟩, PTX.next t, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
    exact ⟨by simp [PTX.next, hat.1, Site.pc], hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1,
      hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
      hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1, by simp⟩

private theorem exec_lateEntry {p : Params} {L : Launch} {m : Mem0} {g : Nat} {d : D}
    {t : TState}
    (hp : Pre p L m) (hpc : t.pc = 9083) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hflt : t.fault = none) (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (htl : TileRegs p L g d.v t) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      GoodF (Control.code p L g) (Control.erase (passStart p L g true d.scheduler)) t' := by
  have hp19 := param19_eq hp
  have hlane : t.regs 1616 = some (w32 (laneW L g)) := reg_of_dst hrl.2.2
  have hcuq : t.regs 7506 = some (b64 p.cuQBase) :=
    rStart_eq.2.2.2.2.2.2.2.2.2.2 ▸ hst.2.2.2.2.2.2.2.2.2.2
  by_cases hgt : scmp .gt .s (laneW L g) (paramW p.batch) = true
  · obtain ⟨t', hpath, hpc', hsub', hacc', hf', h7153, h7279, hfr⟩ :
        ∃ t', execPath Assumptions.all L g Paths6.path_entry_1060 t = some t' ∧
          t'.pc = 9090 ∧ t'.sub = t.sub ∧ t'.acc = t.acc ∧ t'.fault = none ∧
          t'.regs (dstRegAt 9083) = some (w32 (paramW p.batch)) ∧
          t'.regs (dstRegAt 9085) = some (w32 (i32 0)) ∧
          ∀ r ∈ kStart ++ kRoleLane ++ kTile, t'.regs r = t.regs r := by
      apply Exists.intro
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [tstate_eta_none hflt]
        pcc_corr [Paths6.path_entry_1060, hpc, hflt, hp19, hlane, w32, paramW, i32, r32,
          scmp, truncBits, hgt]
      · rfl
      · rfl
      · rfl
      · rfl
      · rw [dstRegAt_mem (r := 7153) (by decide)]
        simp [w32, paramW, truncBits]
      · rw [dstRegAt_mem (r := 7279) (by decide)]
        simp [w32, i32]; rfl
      · over_fresh
    refine ⟨t', execPath_tau Paths6.path_entry_1060_ok hpath, .inl ?_⟩
    simp only [passStart, ↓reduceIte, D.ite, scAt, hgt, D.mk', Control.erase]
    refine ⟨?_, .inl trivial⟩
    exact ⟨hpc', hsub'.trans hsub, hacc'.trans hacc, hf',
      startRegs_frame hst (fun r hr => hfr r (by fin_cases hr <;> decide)),
      roleLane_frame hrl (fun r hr => hfr r (by fin_cases hr <;> decide)),
      reg_frame htl.1 (hfr 685 (by decide)),
      reg_frame htl.2.1 (hfr 1618 (by decide)),
      reg_frame htl.2.2.1 (hfr 7131 (by decide)), h7153, h7279⟩
  · have hgt' : scmp .gt .s (laneW L g) (paramW p.batch) = false := by
      cases h : scmp .gt .s (laneW L g) (paramW p.batch) <;> simp_all
    obtain ⟨t', hpath, hpc', hsub', hacc', hf', h7153, h9531, hfr⟩ :
        ∃ t', execPath Assumptions.all L g
            (Paths6.path_entry_1060 ++ Paths6.path_entry_1061) t = some t' ∧
          t'.pc = 9089 ∧ t'.sub = t.sub ∧ t'.acc = t.acc ∧ t'.fault = none ∧
          t'.regs (dstRegAt 9083) = some (w32 (paramW p.batch)) ∧
          t'.regs (dstRegAt 9088) = some (addrU p.cuQBase (laneW L g)) ∧
          ∀ r ∈ kStart ++ kRoleLane ++ kTile, t'.regs r = t.regs r := by
      apply Exists.intro
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [tstate_eta_none hflt]
        pcc_corr [Paths6.path_entry_1060, Paths6.path_entry_1061, hpc, hflt, hp19, hlane, hcuq,
          w32, b64, paramW, i32, r32, scmp, addrU, truncBits, hgt']
      · rfl
      · simp [hsub]
      · simp [hacc]
      · rfl
      · rw [dstRegAt_mem (r := 7153) (by decide)]
        simp [w32, paramW, truncBits]
      · rw [dstRegAt_mem (r := 9531) (by decide)]
        simp [addrU, laneW, r32,
          i32, truncBits]
      · over_fresh
    refine ⟨t', execPath_tau (Step.checkCodeTable_append Paths6.path_entry_1060_ok
      Paths6.path_entry_1061_ok) hpath, .inl ?_⟩
    simp only [passStart, ↓reduceIte, D.ite, hgt', Bool.false_eq_true, D.mk',
      Control.erase]
    refine ⟨?_, .inl trivial⟩
    exact ⟨hpc', hsub'.trans hsub, hacc'.trans hacc, hf',
      startRegs_frame hst (fun r hr => hfr r (by fin_cases hr <;> decide)),
      roleLane_frame hrl (fun r hr => hfr r (by fin_cases hr <;> decide)),
      reg_frame htl.1 (hfr 685 (by decide)),
      reg_frame htl.2.1 (hfr 1618 (by decide)),
      reg_frame htl.2.2.1 (hfr 7131 (by decide)), h7153, h9531⟩

private theorem w4_ge_addi (R X : BitVec 64) (n : Int) :
    decide (toSigned 32 (BitVec.ofNat 64 ((BitVec.ofNat 64 (X.toNat % 4294967296) +
      BitVec.ofNat 64 ((BitVec.ofInt 64 n).toNat % 4294967296)).toNat % 4294967296 %
        18446744073709551616 % 4294967296)) ≤
      toSigned 32 (BitVec.ofNat 64 (R.toNat % 4294967296))) =
    scmp .ge .s R (addi X n) := by
  simp only [scmp, addi, r32, i32, truncBits, PTX.compare, BitVec.toNat_ofNat, Nat.reducePow,
    ge_iff_le]

private theorem w4_path1059_fall {L : Launch} {g : Nat} {t1 : TState} {R X : BitVec 64}
    (hpc1 : t1.pc = 9079) (hf1 : t1.fault = none)
    (hrow : t1.regs 1613 = some (w32 R)) (hrem1 : t1.regs 7077 = some (w32 X))
    (hsk' : scmp .ge .s R (addi X (-128)) = false) :
    ∃ t2, execPath Assumptions.all L g (Paths6.path_entry_1059.drop 5) t1 = some t2 ∧
      t2.pc = 9082 ∧ t2.sub = 0 ∧ t2.acc = [] ∧ t2.fault = none ∧
      ∀ r ∈ 7077 :: 7491 :: kFinalAll, t2.regs r = t1.regs r := by
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tstate_eta_none hf1]
    pcc_corr [Paths6.path_entry_1059, hpc1, hf1, hrow, hrem1, w32, w4_ge_addi, hsk']
  · rfl
  · rfl
  · rfl
  · rfl
  · over_fresh

private theorem w4_path1059_take {L : Launch} {g : Nat} {t1 : TState} {R X : BitVec 64}
    (hpc1 : t1.pc = 9079) (hf1 : t1.fault = none)
    (hrow : t1.regs 1613 = some (w32 R)) (hrem1 : t1.regs 7077 = some (w32 X))
    (hsk : scmp .ge .s R (addi X (-128)) = true) :
    ∃ t2, execPath Assumptions.all L g (Paths6.path_entry_1059.drop 5) t1 = some t2 ∧
      t2.pc = 9083 ∧ t2.sub = t1.sub ∧ t2.acc = t1.acc ∧ t2.fault = none ∧
      ∀ r ∈ kStart ++ kRoleLane ++ kTile, t2.regs r = t1.regs r := by
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tstate_eta_none hf1]
    pcc_corr [Paths6.path_entry_1059, hpc1, hf1, hrow, hrem1, w32, w4_ge_addi, hsk]
  · rfl
  · rfl
  · rfl
  · rfl
  · over_fresh

private theorem exec_secondSpan {p : Params} {L : Launch} {m : Mem0} {g : Nat} {d : D}
    {t : TState}
    (hp : Pre p L m) (hpc : t.pc = 9074) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hflt : t.fault = none) (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (htl : TileRegs p L g d.v t) (hfc : FinalControlRegs p L g t)
    (hlse : t.regs (dstRegAt 9071) = some (.bits 64 (lseAddr p L g d.v.scheduler)))
    (hrem : t.regs (dstRegAt 9065) =
      some (w32 (sub32 (sub32 d.v.sc.c1 d.v.sc.c0) (shl (rowOff p L g d.v.sc) 8)))) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      GoodF (Control.code p L g) (Control.erase (afterLse p L g d.scheduler 0)) t' := by
  rcases spanCross (L := L) (g := g) (a := 9074) (b := 9079)
    (keep := 7077 :: 7491 :: kFinalAll) (by decide) (by decide) (by decide) (by decide +kernel)
    hpc hflt with ⟨t1, htau1, hpc1, hsub1, hacc1, hf1, hregs1⟩ | ⟨t1, htau1, hout⟩
  · have hrow : t1.regs 1613 = some (w32 (rowW L g)) := by
      rw [hregs1 1613 (by decide)]; exact reg_of_dst hrl.1.2.1
    have hrem1 : t1.regs 7077 =
        some (w32 (sub32 (sub32 d.v.sc.c1 d.v.sc.c0) (shl (rowOff p L g d.v.sc) 8))) := by
      rw [hregs1 7077 (.head _)]; exact reg_of_dst hrem
    by_cases hsk : scmp .ge .s (rowW L g)
        (addi (sub32 (sub32 d.v.sc.c1 d.v.sc.c0) (shl (rowOff p L g d.v.sc) 8)) (-128)) = true
    · obtain ⟨t2, hpath, hpc2, hsub2, hacc2, hf2, hfr2⟩ :=
        w4_path1059_take (L := L) (g := g) hpc1 hf1 hrow hrem1 hsk
      have htau2 := execPath_tau (checkCodeTable_drop Paths6.path_entry_1059_ok 5) hpath
      have hfr : ∀ r ∈ kStart ++ kRoleLane ++ kTile, t2.regs r = t.regs r := fun r hr =>
        (hfr2 r hr).trans (hregs1 r (by fin_cases hr <;> decide))
      obtain ⟨t3, htau3, hgood⟩ := exec_lateEntry (d := d) hp hpc2
        (hsub2.trans (hsub1.trans hsub)) (hacc2.trans (hacc1.trans hacc)) hf2
        (startRegs_frame hst (fun r hr => hfr r (by fin_cases hr <;> decide)))
        (roleLane_frame hrl (fun r hr => hfr r (by fin_cases hr <;> decide)))
        (tileRegs_frame htl (fun r hr => hfr r (by fin_cases hr <;> decide)))
      refine ⟨t3, (htau1.trans htau2).trans htau3, ?_⟩
      have he : afterLse p L g d.scheduler 0 = passStart p L g true d.scheduler := by
        simp only [afterLse, D.ite, D.scheduler, Control.V.scheduler]
        exact ite_eq_left_iff.mpr (fun h => absurd hsk h)
      rw [he]; exact hgood
    · have hsk' : scmp .ge .s (rowW L g)
          (addi (sub32 (sub32 d.v.sc.c1 d.v.sc.c0) (shl (rowOff p L g d.v.sc) 8)) (-128)) =
          false := by
        cases h : scmp .ge .s (rowW L g)
          (addi (sub32 (sub32 d.v.sc.c1 d.v.sc.c0) (shl (rowOff p L g d.v.sc) 8)) (-128)) <;>
          simp_all
      obtain ⟨t2, hpath, hpc2, hsub2, hacc2, hf2, hfr2⟩ :=
        w4_path1059_fall (L := L) (g := g) hpc1 hf1 hrow hrem1 hsk'
      have htau2 := execPath_tau (checkCodeTable_drop Paths6.path_entry_1059_ok 5) hpath
      refine ⟨t2, htau1.trans htau2, .inl ?_⟩
      have hfr : ∀ r ∈ 7077 :: 7491 :: kFinalAll, t2.regs r = t.regs r := fun r hr =>
        (hfr2 r hr).trans (hregs1 r hr)
      have he : afterLse p L g d.scheduler 0 = D.mk' (.lse 1) d.scheduler.v := by
        simp only [afterLse, D.ite, D.scheduler, Control.V.scheduler]
        simp [hsk']
      rw [he]
      refine ⟨⟨hpc2, hsub2, hacc2, hf2,
        startRegs_frame hst (fun r hr => hfr r (by fin_cases hr <;> decide)),
        roleLane_frame hrl (fun r hr => hfr r (by fin_cases hr <;> decide)),
        tileRegs_frame htl (fun r hr => hfr r (by fin_cases hr <;> decide)),
        finalCtrl_frame hfc (fun r hr => hfr r (by fin_cases hr <;> decide)),
        reg_frame hlse (hfr 7491 (by decide)), reg_frame hrem (hfr 7077 (by decide))⟩,
        .inl rfl⟩
  · exact ⟨t1, htau1, .inr hout⟩

private theorem w4_i2 : (truncBits 32 (BitVec.ofInt 64 2)).toNat = 2 := by decide

private theorem w4_path1058_head {p : Params} {L : Launch} {g : Nat} {t0 : TState}
    {c0 hd : BitVec 64}
    (hpc0 : t0.pc = 9057) (hf0 : t0.fault = none)
    (hc0 : t0.regs 1634 = some (w32 c0)) (hhd : t0.regs 9605 = some (.bits 64 hd))
    (hstr : t0.regs 7501 = some (b64 p.lseStride)) (hbase : t0.regs 7500 = some (b64 p.lseBase)) :
    ∃ t1, execPath Assumptions.all L g (Paths6.path_entry_1058.take 4) t0 = some t1 ∧
      t1.pc = 9061 ∧ t1.sub = t0.sub ∧ t1.acc = t0.acc ∧ t1.fault = none ∧
      t1.regs 9525 = some (.bits 64 (truncBits 64 (truncBits 64 (BitVec.ofNat 64 p.lseBase) +
          truncBits 64 (if 2 ≥ 64 then 0 else
            truncBits 64 (truncBits 64 (truncBits 64 (truncBits 64 hd *
              truncBits 64 (BitVec.ofNat 64 p.lseStride) +
              truncBits 64 (truncBits 64
                (cvtIntBits false IType.s 64 IType.s 32 (truncBits 32 c0))))) <<< 2))))) ∧
      ∀ r ∈ kFinalAll, t1.regs r = t0.regs r := by
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tstate_eta_none hf0]
    pcc_corr [Paths6.path_entry_1058, hpc0, hf0, hc0, hhd, hstr, hbase, w32, b64]
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [w4_i2]
    simp [PTX.V5.Core.truncBits_idem]
  · over_fresh

private theorem w4_path1058_tail {L : Launch} {g : Nat} {t2 : TState}
    {base lim0 ro8 row : BitVec 64} {b : Bool}
    (hpc2 : t2.pc = 9065) (hf2 : t2.fault = none) (hs2 : t2.sub = 0) (ha2 : t2.acc = [])
    (hc10 : t2.regs 1635 = some (w32 lim0)) (hro : t2.regs 5967 = some (w32 ro8))
    (hrow : t2.regs 1613 = some (w32 row)) (h9525 : t2.regs 9525 = some (.bits 64 base))
    (hsk : scmp .ge .s row (sub32 lim0 ro8) = b) :
    ∃ t3, execPath Assumptions.all L g (Paths6.path_entry_1058.drop 8) t2 = some t3 ∧
      t3.pc = (if b then 9074 else 9073) ∧ t3.sub = 0 ∧ t3.acc = [] ∧
      t3.fault = none ∧
      t3.regs 7491 = some (.bits 64 (truncBits 64 (truncBits 64 base +
        truncBits 64 (if 2 ≥ 64 then 0
        else truncBits 64 (truncBits 64 (truncBits 64 (truncBits 64
          (cvtIntBits false IType.s 64 IType.s 32 (truncBits 32 ro8))) |||
            truncBits 64 (truncBits 64 (truncBits 32 row))) <<< 2))))) ∧
      t3.regs 7077 = some (w32 (sub32 lim0 ro8)) ∧
      ∀ r ∈ kFinalAll, t3.regs r = t2.regs r := by
  cases b
  all_goals
    apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [tstate_eta_none hf2]
      pcc_corr [Paths6.path_entry_1058, hpc2, hf2, hc10, hro, hrow, h9525, w32]
    · rfl
    · first | rfl | exact hs2
    · first | rfl | exact ha2
    · rfl
    · simp only [w4_i2]
      simp [PTX.V5.Core.truncBits_idem]
    · simp
    · over_fresh

private theorem w4_mbar_frame {t : TState} {d : Nat} {keep : List Nat}
    (h : keep.all (fun r => r != d) = true) :
    ∀ r ∈ keep, (PTX.next (mbarStateDest t (some d))).regs r = t.regs r := by
  intro r hr
  exact mbarStateDest_regs_ne (some d) (fun d' hd => by
    cases hd; have := List.all_eq_true.mp h r hr; simpa using this)

private theorem w4_lseAddr_eq {p : Params} {L : Launch} {g : Nat} {v : V} :
    truncBits 64 (truncBits 64 (truncBits 64 (truncBits 64 (BitVec.ofNat 64 p.lseBase) +
          truncBits 64 (if 2 ≥ 64 then 0 else
            truncBits 64 (truncBits 64 (truncBits 64 (truncBits 64 (headW p L g v.sc) *
              truncBits 64 (BitVec.ofNat 64 p.lseStride) +
              truncBits 64 (truncBits 64
                (cvtIntBits false IType.s 64 IType.s 32 (truncBits 32 v.sc.c0))))) <<< 2)))) +
      truncBits 64 (if 2 ≥ 64 then 0
        else truncBits 64 (truncBits 64 (truncBits 64 (truncBits 64
          (cvtIntBits false IType.s 64 IType.s 32 (truncBits 32 (shl (rowOff p L g v.sc) 8)))) |||
            truncBits 64 (truncBits 64 (truncBits 32 (rowW L g)))) <<< 2))) =
    lseAddr p L g v.scheduler := by
  simp [lseAddr, V.scheduler, PTX.V5.Core.truncBits_idem]

private theorem w4_fdone11 {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.fdone 1 1, v, k⟩ := by
  refine ⟨fun _ => ⟨_, Shard6.code_mbarArrive_31, rfl, rfl⟩, ?_⟩
  intro t e u ins hat hi hc hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_31)
  have hu := fires_mbarArrive_cont hf; subst hu
  have hm := w4_mbar_frame (t := t) (d := 9521) (keep := kFinalAll) (by decide)
  have hpc0 : (PTX.next (mbarStateDest t (some 9521))).pc = 9057 := by
    simp [PTX.next, mbarStateDest, hat.1, Site.pc]
  have hsub0 : (PTX.next (mbarStateDest t (some 9521))).sub = 0 := by
    simp [PTX.next, hat.2.1]
  have hacc0 : (PTX.next (mbarStateDest t (some 9521))).acc = [] := by
    simp [PTX.next, hat.2.2.1]
  have hflt0 : (PTX.next (mbarStateDest t (some 9521))).fault = none := by
    simp [PTX.next, hat.2.2.2.1]
  obtain ⟨t1, hpath1, hpc1, hsub1, hacc1, hf1, h9525, hfr1⟩ :=
    w4_path1058_head (L := L) (g := g) (p := p) hpc0 hflt0
      ((hm 1634 (by decide)).trans (reg_of_dst hat.2.2.2.2.2.2.2.2.1))
      ((hm 9605 (by decide)).trans (reg_of_dst hat.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2))
      ((hm 7501 (by decide)).trans (rStart_eq.2.2.2.2.2.2.2.1 ▸ hat.2.2.2.2.1.2.2.2.2.2.2.2.1))
      ((hm 7500 (by decide)).trans (rStart_eq.2.2.2.2.2.2.1 ▸ hat.2.2.2.2.1.2.2.2.2.2.2.1))
  have htau1 := execPath_tau (checkCodeTable_take Paths6.path_entry_1058_ok 4) hpath1
  rcases spanCross (L := L) (g := g) (a := 9061) (b := 9065) (keep := 9525 :: kFinalAll)
    (by decide) (by decide) (by decide) (by decide +kernel) hpc1 hf1 with
    ⟨t2, htau2, hpc2, hsub2, hacc2, hf2, hregs2⟩ | ⟨t2, htau2, hout⟩
  · have hfr2 : ∀ r ∈ kFinalAll, t2.regs r = t.regs r := fun r hr =>
      (hregs2 r (.tail _ hr)).trans ((hfr1 r hr).trans (hm r hr))
    have hc10 : t2.regs 1635 = some (w32 (sub32 v.sc.c1 v.sc.c0)) :=
      (hfr2 1635 (by decide)).trans (reg_of_dst hat.2.2.2.2.2.2.2.2.2.1)
    have hro : t2.regs 5967 = some (w32 (shl (rowOff p L g v.sc) 8)) :=
      (hfr2 5967 (by decide)).trans (reg_of_dst hat.2.2.2.2.2.2.2.2.2.2.1)
    have hrow : t2.regs 1613 = some (w32 (rowW L g)) :=
      (hfr2 1613 (by decide)).trans (reg_of_dst hat.2.2.2.2.2.1.1.2.1)
    obtain ⟨t3, hpath3, hpc3, hsub3, hacc3, hf3, h7491, h7077, hfr3⟩ :=
      w4_path1058_tail (L := L) (g := g) hpc2 hf2 (hsub2.trans (hsub1.trans hsub0))
        (hacc2.trans (hacc1.trans hacc0)) hc10 hro hrow
        ((hregs2 9525 (.head _)).trans h9525) rfl
    have htau3 := execPath_tau (checkCodeTable_drop Paths6.path_entry_1058_ok 8) hpath3
    have hfb3 := finalBase_frame hat.2.2.2.2.1
      ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
       hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
      (fun r hr => (hfr3 r hr).trans (hfr2 r hr))
    have h7491' : t3.regs (dstRegAt 9071) = some (.bits 64 (lseAddr p L g v.scheduler)) := by
      rw [dstRegAt_mem (r := 7491) (by decide), h7491, ← w4_lseAddr_eq]
    have h7077' : t3.regs (dstRegAt 9065) =
        some (w32 (sub32 (sub32 v.sc.c1 v.sc.c0) (shl (rowOff p L g v.sc) 8))) := by
      rw [dstRegAt_mem (r := 7077) (by decide), h7077]
    cases hsk : scmp .ge .s (rowW L g) (sub32 (sub32 v.sc.c1 v.sc.c0) (shl (rowOff p L g v.sc) 8))
    · rw [hsk] at hpc3
      have he : erase (afterFinal p L g (D.scheduler ⟨.fdone 1 1, v, 0⟩)) =
          ⟨.lse 0, v, 0⟩ := by
        simp only [afterFinal, D.ite, D.scheduler, V.scheduler, hsk, Bool.false_eq_true,
          ↓reduceIte, D.mk', Control.erase]
      refine .inl (.inr ⟨_, t3, rfl, (htau1.trans htau2).trans htau3, ?_⟩)
      rw [he]
      exact .inl ⟨⟨hpc3, hsub3, hacc3, hf3, hfb3.1, hfb3.2.1, hfb3.2.2.1, hfb3.2.2.2.1, h7491',
        h7077'⟩, .inl rfl⟩
    · rw [hsk] at hpc3
      obtain ⟨t4, htau4, hgood⟩ := exec_secondSpan (d := ⟨.fdone 1 1, v, 0⟩) hp hpc3
        hsub3 hacc3 hf3 hfb3.1 hfb3.2.1 hfb3.2.2.1 hfb3.2.2.2.1 h7491' h7077'
      refine .inl (.inr ⟨_, t4, rfl, ((htau1.trans htau2).trans htau3).trans htau4, ?_⟩)
      have he : afterFinal p L g (D.scheduler ⟨.fdone 1 1, v, 0⟩) =
          afterLse p L g (D.scheduler ⟨.fdone 1 1, v, 0⟩) 0 := by
        simp only [afterFinal, afterLse, D.ite, D.scheduler, V.scheduler, hsk, ↓reduceIte]
      rw [he]; exact hgood
  · exact .inl (.inr ⟨_, t2, rfl, htau1.trans htau2, .inr hout⟩)

theorem stepAt_fdone {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (st j : Fin 2) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.fdone st j, v, k⟩ := by
  fin_cases st <;> fin_cases j
  · refine ⟨fun _ => ⟨_, Shard6.code_mbarArrive_27, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_27)
    have hu := fires_mbarArrive_cont hf; subst hu
    have hm := w4_mbar_frame (t := t) (d := 9388) (keep := kFinalAll) (by decide)
    have hfr := finalBase_frame hat.2.2.2.2.1
      ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
       hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩ hm
    refine .inl (.inr ⟨⟨.fdone 0 1, v, 0⟩, _, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
    exact ⟨by simp [PTX.next, mbarStateDest, hat.1, Site.pc],
      hat.2.1, hat.2.2.1, hat.2.2.2.1, hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2.1,
      hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2,
      fun _ => reg_frame (pc := 8472) (r := 6496)
        (hat.2.2.2.2.2.2.2.2.2.2.2 (.inr (.inl rfl))) (hm 6496 (by decide))⟩
  · refine ⟨fun _ => ⟨_, Shard6.code_mbarArrive_28, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_28)
    have hu := fires_mbarArrive_cont hf; subst hu
    have hm := w4_mbar_frame (t := t) (d := 9389) (keep := kFinalAll) (by decide)
    have hfr := finalBase_frame hat.2.2.2.2.1
      ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
       hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩ hm
    refine .inl (.inr ⟨⟨.fbar 1, v, 0⟩, _, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
    exact ⟨by simp [PTX.next, mbarStateDest, hat.1, Site.pc],
      hat.2.1, hat.2.2.1, hat.2.2.2.1, hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2.1,
      hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2,
      fun _ => reg_frame (pc := 8472) (r := 6496)
        (hat.2.2.2.2.2.2.2.2.2.2.2 (.inr (.inr (.inl rfl)))) (hm 6496 (by decide))⟩
  · refine ⟨fun _ => ⟨_, Shard6.code_mbarArrive_30, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_30)
    have hu := fires_mbarArrive_cont hf; subst hu
    have hm := w4_mbar_frame (t := t) (d := 9520) (keep := kFinalAll) (by decide)
    have hfr := finalBase_frame hat.2.2.2.2.1
      ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
       hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩ hm
    refine .inl (.inr ⟨⟨.fdone 1 1, v, 0⟩, _, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
    exact ⟨by simp [PTX.next, mbarStateDest, hat.1, Site.pc],
      hat.2.1, hat.2.2.1, hat.2.2.2.1, hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2.1,
      hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2, by simp⟩
  · exact w4_fdone11 hp v k

theorem stepAt_lse {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (i : Fin 2) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.lse i, v, k⟩ := by
  fin_cases i
  · refine ⟨fun _ => ⟨_, Shard6.code_store_80, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_store_80)
    have hu := fires_store_cont rfl rfl rfl rfl rfl hf; subst hu
    rw [afterStore_one hat.2.1]
    obtain ⟨t', htau, hgood⟩ := exec_secondSpan (d := ⟨.lse 0, v, 0⟩)
      (t := { PTX.next t with sub := 0 }) hp (by simp [PTX.next, hat.1, Site.pc]) rfl
      hat.2.2.1 hat.2.2.2.1
      hat.2.2.2.2.1 hat.2.2.2.2.2.1 hat.2.2.2.2.2.2.1 hat.2.2.2.2.2.2.2.1
      hat.2.2.2.2.2.2.2.2.1 hat.2.2.2.2.2.2.2.2.2
    exact .inl (.inr ⟨_, t', rfl, htau, hgood⟩)
  · refine ⟨fun _ => ⟨_, Shard6.code_store_81, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_store_81)
    have hu := fires_store_cont rfl rfl rfl rfl rfl hf; subst hu
    rw [afterStore_one hat.2.1]
    obtain ⟨t', htau, hgood⟩ := exec_lateEntry (d := ⟨.lse 1, v, 0⟩)
      (t := { PTX.next t with sub := 0 }) hp (by simp [PTX.next, hat.1, Site.pc]) rfl
      hat.2.2.1 hat.2.2.2.1
      hat.2.2.2.2.1 hat.2.2.2.2.2.1 hat.2.2.2.2.2.2.1
    exact .inl (.inr ⟨_, t', rfl, htau, hgood⟩)

end
end PTX.Kernels.TmlFa4Fwd.Proof.Correction.Control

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
private theorem w8_execPath_next_setReg {L : Launch} {g r : Nat} {v : Value}
    {path : List (Nat × Instr)} {t : TState} (hf : t.fault = none) :
    execPath Assumptions.all L g path (PTX.next (setReg t r v)) =
      execPath Assumptions.all L g path
        ⟨t.pc + 1, toRegsOver [(r, v)] t.regs, t.cf, t.sub, t.acc, none⟩ := by
  congr 1; cases t; cases hf
  simp only [PTX.next, setReg, TState.mk.injEq, true_and, and_true]
  funext k; by_cases hk : k = r
  · subst hk; simp [toRegsOver_cons, Function.update]
  · simp [toRegsOver_cons, toRegsOver_nil, Function.update, hk, beq_false_of_ne hk]

private theorem w8_mask {L : Launch} {g : Nat} {t : TState} :
    readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := rfl

private theorem w8_readValue {L : Launch} {g r : Nat} {t : TState} {x : BitVec 64}
    (h : t.regs r = some (w32 x)) : readValue L g t 32 (.reg r) = .ok (w32 x) := by
  simp [readValue, readReg, h, pure, Except.pure]

local macro "w8_fresh" : term =>
  `(toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide))

set_option hygiene false in
/-- One `up` shuffle site: fire the shuffle, run the `selp`/`add` path, land at the successor. -/
local macro "w8_up " code:term ", " path:term ", " pok:term ", " pcv:num ", " dl:num ", "
    hs:term ", " hq:term " => " atd:tacticSeq : tactic => `(tactic| (
  refine stepAtL_of_post $code rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim
  subst hk
  have hsr := hat.2.2.2.2.2
  have hsrc := $hs
  have hpr := $hq
  obtain ⟨recv, ok, he, hu⟩ := site_shfl (p := none) $code $code w8_mask (by decide) hb32
    (w8_readValue hsrc) rfl (readBits_imm (n := $dl) (by decide))
    (readBits_imm (n := 0) (by decide)) hf
  obtain rfl := Option.some.inj hu
  subst he
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      refine PostL.lands (path := $path)
        (by simp [Control.code, Control.succ, Correction.succ, word32, Control.D.scheduler,
          Control.V.scheduler, Control.erase]; rfl) $pok ?_
      dsimp only [Step.Lands]
      rw [w8_execPath_next_setReg hat.2.2.2.1]
      have hpc : t.pc = $pcv := hat.1
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · pcc_corr [$path:term, hpc, hsrc, hpr, w32]
      · $atd
    · exact PostL.stop (by
        simp [Control.code, Control.succ, Correction.succ, word32, hbw, Control.D.scheduler])
  | _ => exact PostL.stop (by
      simp [Control.code, Control.succ, Correction.succ, word32, Control.D.scheduler])))

private theorem stepAt_up_loop {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (j : Fin 5) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.up .loop j, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  fin_cases j
  · w8_up Shard6.code_shfl_346, Paths6.path_entry_875,
      Paths6.path_entry_875_ok, 7844, 1,
      (reg_of_dst (r := 7270) hsr.2.2.2.2.2.2.2.2.1),
      (reg_of_dst (r := 707) hsr.2.2.2.2.2.2.2.2.2.1.2.2.2.2) =>
      refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hsr.1 (by over_fresh), reg_frame (r := 7277) hsr.2.1 w8_fresh,
        reg_frame (r := 685) hsr.2.2.1 w8_fresh, reg_frame (r := 7142) hsr.2.2.2.1 w8_fresh,
        reg_frame (r := 1618) hsr.2.2.2.2.1 w8_fresh,
        reg_frame (r := 1619) hsr.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7268) hsr.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7273) hsr.2.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7270) hsr.2.2.2.2.2.2.2.2.1 w8_fresh,
        lanePred_frame (r0 := 703) (r1 := 704) (r2 := 705) (r3 := 706) (r4 := 707)
          hsr.2.2.2.2.2.2.2.2.2.1 (heq := fun r hr => by fin_cases hr <;> exact w8_fresh),
        ?_⟩
      simp only [PartialRegs, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
      rw [dstRegAt_mem (pc := 7846) (r := 5899) (by decide)]
      simp [partialAt, ps1, add32, sel, scmpi, PTX.compare, r32, i32, laneW,
        corr_trunc32_idem]
  · w8_up Shard6.code_shfl_347, Paths6.path_entry_876,
      Paths6.path_entry_876_ok, 7847, 2,
      (reg_of_dst (r := 5899) hsr.2.2.2.2.2.2.2.2.2.2),
      (reg_of_dst (r := 706) hsr.2.2.2.2.2.2.2.2.2.1.2.2.2.1) =>
      refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hsr.1 (by over_fresh), reg_frame (r := 7277) hsr.2.1 w8_fresh,
        reg_frame (r := 685) hsr.2.2.1 w8_fresh, reg_frame (r := 7142) hsr.2.2.2.1 w8_fresh,
        reg_frame (r := 1618) hsr.2.2.2.2.1 w8_fresh,
        reg_frame (r := 1619) hsr.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7268) hsr.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7273) hsr.2.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7270) hsr.2.2.2.2.2.2.2.2.1 w8_fresh,
        lanePred_frame (r0 := 703) (r1 := 704) (r2 := 705) (r3 := 706) (r4 := 707)
          hsr.2.2.2.2.2.2.2.2.2.1 (heq := fun r hr => by fin_cases hr <;> exact w8_fresh),
        ?_⟩
      simp only [PartialRegs, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
      rw [dstRegAt_mem (pc := 7849) (r := 5902) (by decide)]
      simp [partialAt, ps1, psk, add32, sel, scmpi, PTX.compare, r32, i32, laneW,
        corr_trunc32_idem]
  · w8_up Shard6.code_shfl_348, Paths6.path_entry_877,
      Paths6.path_entry_877_ok, 7850, 4,
      (reg_of_dst (r := 5902) hsr.2.2.2.2.2.2.2.2.2.2),
      (reg_of_dst (r := 705) hsr.2.2.2.2.2.2.2.2.2.1.2.2.1) =>
      refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hsr.1 (by over_fresh), reg_frame (r := 7277) hsr.2.1 w8_fresh,
        reg_frame (r := 685) hsr.2.2.1 w8_fresh, reg_frame (r := 7142) hsr.2.2.2.1 w8_fresh,
        reg_frame (r := 1618) hsr.2.2.2.2.1 w8_fresh,
        reg_frame (r := 1619) hsr.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7268) hsr.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7273) hsr.2.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7270) hsr.2.2.2.2.2.2.2.2.1 w8_fresh,
        lanePred_frame (r0 := 703) (r1 := 704) (r2 := 705) (r3 := 706) (r4 := 707)
          hsr.2.2.2.2.2.2.2.2.2.1 (heq := fun r hr => by fin_cases hr <;> exact w8_fresh),
        ?_⟩
      simp only [PartialRegs, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
      rw [dstRegAt_mem (pc := 7852) (r := 5905) (by decide)]
      simp [partialAt, ps1, psk, add32, sel, scmpi, PTX.compare, r32, i32, laneW,
        corr_trunc32_idem]
  · w8_up Shard6.code_shfl_349, Paths6.path_entry_878,
      Paths6.path_entry_878_ok, 7853, 8,
      (reg_of_dst (r := 5905) hsr.2.2.2.2.2.2.2.2.2.2),
      (reg_of_dst (r := 704) hsr.2.2.2.2.2.2.2.2.2.1.2.1) =>
      refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hsr.1 (by over_fresh), reg_frame (r := 7277) hsr.2.1 w8_fresh,
        reg_frame (r := 685) hsr.2.2.1 w8_fresh, reg_frame (r := 7142) hsr.2.2.2.1 w8_fresh,
        reg_frame (r := 1618) hsr.2.2.2.2.1 w8_fresh,
        reg_frame (r := 1619) hsr.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7268) hsr.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7273) hsr.2.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7270) hsr.2.2.2.2.2.2.2.2.1 w8_fresh,
        lanePred_frame (r0 := 703) (r1 := 704) (r2 := 705) (r3 := 706) (r4 := 707)
          hsr.2.2.2.2.2.2.2.2.2.1 (heq := fun r hr => by fin_cases hr <;> exact w8_fresh),
        ?_⟩
      simp only [PartialRegs, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
      rw [dstRegAt_mem (pc := 7855) (r := 5908) (by decide)]
      simp [partialAt, ps1, psk, add32, sel, scmpi, PTX.compare, r32, i32, laneW,
        corr_trunc32_idem]
  · w8_up Shard6.code_shfl_350, Paths6.path_entry_879,
      Paths6.path_entry_879_ok, 7856, 16,
      (reg_of_dst (r := 5908) hsr.2.2.2.2.2.2.2.2.2.2),
      (reg_of_dst (r := 703) hsr.2.2.2.2.2.2.2.2.2.1.1) =>
      refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hsr.1 (by over_fresh), reg_frame (r := 7277) hsr.2.1 w8_fresh,
        reg_frame (r := 685) hsr.2.2.1 w8_fresh, reg_frame (r := 7142) hsr.2.2.2.1 w8_fresh,
        reg_frame (r := 1618) hsr.2.2.2.2.1 w8_fresh,
        reg_frame (r := 1619) hsr.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7268) hsr.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7273) hsr.2.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7270) hsr.2.2.2.2.2.2.2.2.1 w8_fresh, ?_⟩
      rw [dstRegAt_mem (pc := 7800) (r := 7271) (by decide)]
      simp [prefixD, prefixOf, partialAt, ps1, psk, add32, sel, scmpi, PTX.compare, r32, i32, laneW,
        corr_trunc32_idem]

private theorem stepAt_up_second {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (j : Fin 5) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.up .second j, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  fin_cases j
  · w8_up Shard6.code_shfl_355, Paths6.path_entry_1065,
      Paths6.path_entry_1065_ok, 9110, 1,
      (reg_of_dst (r := 7282) hsr.2.2.2.2.2.1),
      (reg_of_dst (r := 752) hsr.2.2.2.2.2.2.1.2.2.2.2) =>
      refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hsr.1 (by over_fresh), reg_frame (r := 1618) hsr.2.1 w8_fresh,
        reg_frame (r := 7131) hsr.2.2.1 w8_fresh, reg_frame (r := 7153) hsr.2.2.2.1 w8_fresh,
        reg_frame (r := 7143) hsr.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7282) hsr.2.2.2.2.2.1 w8_fresh,
        lanePred_frame (r0 := 748) (r1 := 749) (r2 := 750) (r3 := 751) (r4 := 752)
          hsr.2.2.2.2.2.2.1 (heq := fun r hr => by fin_cases hr <;> exact w8_fresh),
        ?_⟩
      simp only [PartialRegs, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
      rw [dstRegAt_mem (pc := 9112) (r := 7091) (by decide)]
      simp [partialAt, ps1, add32, sel, scmpi, PTX.compare, r32, i32, laneW,
        corr_trunc32_idem]
  · w8_up Shard6.code_shfl_356, Paths6.path_entry_1066,
      Paths6.path_entry_1066_ok, 9113, 2,
      (reg_of_dst (r := 7091) hsr.2.2.2.2.2.2.2),
      (reg_of_dst (r := 751) hsr.2.2.2.2.2.2.1.2.2.2.1) =>
      refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hsr.1 (by over_fresh), reg_frame (r := 1618) hsr.2.1 w8_fresh,
        reg_frame (r := 7131) hsr.2.2.1 w8_fresh, reg_frame (r := 7153) hsr.2.2.2.1 w8_fresh,
        reg_frame (r := 7143) hsr.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7282) hsr.2.2.2.2.2.1 w8_fresh,
        lanePred_frame (r0 := 748) (r1 := 749) (r2 := 750) (r3 := 751) (r4 := 752)
          hsr.2.2.2.2.2.2.1 (heq := fun r hr => by fin_cases hr <;> exact w8_fresh),
        ?_⟩
      simp only [PartialRegs, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
      rw [dstRegAt_mem (pc := 9115) (r := 7094) (by decide)]
      simp [partialAt, ps1, psk, add32, sel, scmpi, PTX.compare, r32, i32, laneW,
        corr_trunc32_idem]
  · w8_up Shard6.code_shfl_357, Paths6.path_entry_1067,
      Paths6.path_entry_1067_ok, 9116, 4,
      (reg_of_dst (r := 7094) hsr.2.2.2.2.2.2.2),
      (reg_of_dst (r := 750) hsr.2.2.2.2.2.2.1.2.2.1) =>
      refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hsr.1 (by over_fresh), reg_frame (r := 1618) hsr.2.1 w8_fresh,
        reg_frame (r := 7131) hsr.2.2.1 w8_fresh, reg_frame (r := 7153) hsr.2.2.2.1 w8_fresh,
        reg_frame (r := 7143) hsr.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7282) hsr.2.2.2.2.2.1 w8_fresh,
        lanePred_frame (r0 := 748) (r1 := 749) (r2 := 750) (r3 := 751) (r4 := 752)
          hsr.2.2.2.2.2.2.1 (heq := fun r hr => by fin_cases hr <;> exact w8_fresh),
        ?_⟩
      simp only [PartialRegs, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
      rw [dstRegAt_mem (pc := 9118) (r := 7097) (by decide)]
      simp [partialAt, ps1, psk, add32, sel, scmpi, PTX.compare, r32, i32, laneW,
        corr_trunc32_idem]
  · w8_up Shard6.code_shfl_358, Paths6.path_entry_1068,
      Paths6.path_entry_1068_ok, 9119, 8,
      (reg_of_dst (r := 7097) hsr.2.2.2.2.2.2.2),
      (reg_of_dst (r := 749) hsr.2.2.2.2.2.2.1.2.1) =>
      refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hsr.1 (by over_fresh), reg_frame (r := 1618) hsr.2.1 w8_fresh,
        reg_frame (r := 7131) hsr.2.2.1 w8_fresh, reg_frame (r := 7153) hsr.2.2.2.1 w8_fresh,
        reg_frame (r := 7143) hsr.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7282) hsr.2.2.2.2.2.1 w8_fresh,
        lanePred_frame (r0 := 748) (r1 := 749) (r2 := 750) (r3 := 751) (r4 := 752)
          hsr.2.2.2.2.2.2.1 (heq := fun r hr => by fin_cases hr <;> exact w8_fresh),
        ?_⟩
      simp only [PartialRegs, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
      rw [dstRegAt_mem (pc := 9121) (r := 7100) (by decide)]
      simp [partialAt, ps1, psk, add32, sel, scmpi, PTX.compare, r32, i32, laneW,
        corr_trunc32_idem]
  · w8_up Shard6.code_shfl_359, Paths6.path_entry_1069,
      Paths6.path_entry_1069_ok, 9122, 16,
      (reg_of_dst (r := 7100) hsr.2.2.2.2.2.2.2),
      (reg_of_dst (r := 748) hsr.2.2.2.2.2.2.1.1) =>
      refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hsr.1 (by over_fresh), reg_frame (r := 1618) hsr.2.1 w8_fresh,
        reg_frame (r := 7131) hsr.2.2.1 w8_fresh, reg_frame (r := 7153) hsr.2.2.2.1 w8_fresh,
        reg_frame (r := 7143) hsr.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7282) hsr.2.2.2.2.2.1 w8_fresh, ?_⟩
      rw [dstRegAt_mem (pc := 9124) (r := 7283) (by decide)]
      simp [prefixD, prefixOf, partialAt, ps1, psk, add32, sel, scmpi, PTX.compare, r32, i32, laneW,
        corr_trunc32_idem]

private theorem stepAt_up_loop2 {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (j : Fin 5) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.up .loop2 j, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  fin_cases j
  · w8_up Shard6.code_shfl_362, Paths6.path_entry_1079,
      Paths6.path_entry_1079_ok, 9167, 1,
      (reg_of_dst (r := 7282) hsr.2.2.2.2.2.2.2.2.1),
      (reg_of_dst (r := 766) hsr.2.2.2.2.2.2.2.2.2.1.2.2.2.2) =>
      refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hsr.1 (by over_fresh), reg_frame (r := 1618) hsr.2.1 w8_fresh,
        reg_frame (r := 7131) hsr.2.2.1 w8_fresh, reg_frame (r := 7153) hsr.2.2.2.1 w8_fresh,
        reg_frame (r := 7143) hsr.2.2.2.2.1 w8_fresh,
        reg_frame (r := 1658) hsr.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7280) hsr.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7285) hsr.2.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7282) hsr.2.2.2.2.2.2.2.2.1 w8_fresh,
        lanePred_frame (r0 := 762) (r1 := 763) (r2 := 764) (r3 := 765) (r4 := 766)
          hsr.2.2.2.2.2.2.2.2.2.1 (heq := fun r hr => by fin_cases hr <;> exact w8_fresh),
        ?_⟩
      simp only [PartialRegs, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
      rw [dstRegAt_mem (pc := 9169) (r := 7112) (by decide)]
      simp [partialAt, ps1, add32, sel, scmpi, PTX.compare, r32, i32, laneW,
        corr_trunc32_idem]
  · w8_up Shard6.code_shfl_363, Paths6.path_entry_1080,
      Paths6.path_entry_1080_ok, 9170, 2,
      (reg_of_dst (r := 7112) hsr.2.2.2.2.2.2.2.2.2.2),
      (reg_of_dst (r := 765) hsr.2.2.2.2.2.2.2.2.2.1.2.2.2.1) =>
      refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hsr.1 (by over_fresh), reg_frame (r := 1618) hsr.2.1 w8_fresh,
        reg_frame (r := 7131) hsr.2.2.1 w8_fresh, reg_frame (r := 7153) hsr.2.2.2.1 w8_fresh,
        reg_frame (r := 7143) hsr.2.2.2.2.1 w8_fresh,
        reg_frame (r := 1658) hsr.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7280) hsr.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7285) hsr.2.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7282) hsr.2.2.2.2.2.2.2.2.1 w8_fresh,
        lanePred_frame (r0 := 762) (r1 := 763) (r2 := 764) (r3 := 765) (r4 := 766)
          hsr.2.2.2.2.2.2.2.2.2.1 (heq := fun r hr => by fin_cases hr <;> exact w8_fresh),
        ?_⟩
      simp only [PartialRegs, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
      rw [dstRegAt_mem (pc := 9172) (r := 7115) (by decide)]
      simp [partialAt, ps1, psk, add32, sel, scmpi, PTX.compare, r32, i32, laneW,
        corr_trunc32_idem]
  · w8_up Shard6.code_shfl_364, Paths6.path_entry_1081,
      Paths6.path_entry_1081_ok, 9173, 4,
      (reg_of_dst (r := 7115) hsr.2.2.2.2.2.2.2.2.2.2),
      (reg_of_dst (r := 764) hsr.2.2.2.2.2.2.2.2.2.1.2.2.1) =>
      refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hsr.1 (by over_fresh), reg_frame (r := 1618) hsr.2.1 w8_fresh,
        reg_frame (r := 7131) hsr.2.2.1 w8_fresh, reg_frame (r := 7153) hsr.2.2.2.1 w8_fresh,
        reg_frame (r := 7143) hsr.2.2.2.2.1 w8_fresh,
        reg_frame (r := 1658) hsr.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7280) hsr.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7285) hsr.2.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7282) hsr.2.2.2.2.2.2.2.2.1 w8_fresh,
        lanePred_frame (r0 := 762) (r1 := 763) (r2 := 764) (r3 := 765) (r4 := 766)
          hsr.2.2.2.2.2.2.2.2.2.1 (heq := fun r hr => by fin_cases hr <;> exact w8_fresh),
        ?_⟩
      simp only [PartialRegs, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
      rw [dstRegAt_mem (pc := 9175) (r := 7118) (by decide)]
      simp [partialAt, ps1, psk, add32, sel, scmpi, PTX.compare, r32, i32, laneW,
        corr_trunc32_idem]
  · w8_up Shard6.code_shfl_365, Paths6.path_entry_1082,
      Paths6.path_entry_1082_ok, 9176, 8,
      (reg_of_dst (r := 7118) hsr.2.2.2.2.2.2.2.2.2.2),
      (reg_of_dst (r := 763) hsr.2.2.2.2.2.2.2.2.2.1.2.1) =>
      refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hsr.1 (by over_fresh), reg_frame (r := 1618) hsr.2.1 w8_fresh,
        reg_frame (r := 7131) hsr.2.2.1 w8_fresh, reg_frame (r := 7153) hsr.2.2.2.1 w8_fresh,
        reg_frame (r := 7143) hsr.2.2.2.2.1 w8_fresh,
        reg_frame (r := 1658) hsr.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7280) hsr.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7285) hsr.2.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7282) hsr.2.2.2.2.2.2.2.2.1 w8_fresh,
        lanePred_frame (r0 := 762) (r1 := 763) (r2 := 764) (r3 := 765) (r4 := 766)
          hsr.2.2.2.2.2.2.2.2.2.1 (heq := fun r hr => by fin_cases hr <;> exact w8_fresh),
        ?_⟩
      simp only [PartialRegs, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
      rw [dstRegAt_mem (pc := 9178) (r := 7121) (by decide)]
      simp [partialAt, ps1, psk, add32, sel, scmpi, PTX.compare, r32, i32, laneW,
        corr_trunc32_idem]
  · w8_up Shard6.code_shfl_366, Paths6.path_entry_1083,
      Paths6.path_entry_1083_ok, 9179, 16,
      (reg_of_dst (r := 7121) hsr.2.2.2.2.2.2.2.2.2.2),
      (reg_of_dst (r := 762) hsr.2.2.2.2.2.2.2.2.2.1.1) =>
      refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hsr.1 (by over_fresh), reg_frame (r := 1618) hsr.2.1 w8_fresh,
        reg_frame (r := 7131) hsr.2.2.1 w8_fresh, reg_frame (r := 7153) hsr.2.2.2.1 w8_fresh,
        reg_frame (r := 7143) hsr.2.2.2.2.1 w8_fresh,
        reg_frame (r := 1658) hsr.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7280) hsr.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7285) hsr.2.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7282) hsr.2.2.2.2.2.2.2.2.1 w8_fresh, ?_⟩
      rw [dstRegAt_mem (pc := 9124) (r := 7283) (by decide)]
      simp [prefixD, prefixOf, partialAt, ps1, psk, add32, sel, scmpi, PTX.compare, r32, i32, laneW,
        corr_trunc32_idem]

theorem stepAt_up {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (sc : Epilogue.Scan) (j : Fin 5) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.up sc j, v, k⟩ := by
  cases sc with
  | first => exact stepAt_up_first hp j v k
  | loop => exact stepAt_up_loop hp j v k
  | second => exact stepAt_up_second hp j v k
  | loop2 => exact stepAt_up_loop2 hp j v k

private theorem w9_lt_cast (n : Nat) :
    ((1 : Int) < (n : Int) % 4294967296 ↔ 1 < n % 4294967296) ∧
    ((3 : Int) < (n : Int) % 4294967296 ↔ 3 < n % 4294967296) ∧
    ((7 : Int) < (n : Int) % 4294967296 ↔ 7 < n % 4294967296) ∧
    ((15 : Int) < (n : Int) % 4294967296 ↔ 15 < n % 4294967296) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

private theorem w9_eq_cast (n : Nat) :
    ((n : Int) % 4294967296 = 31 ↔ n % 4294967296 = 31) := by omega

private theorem w9_sef_ge {p : Params} {L : Launch} {g : Nat} {v : V}
    {gx : BitVec 64} {t : TState}
    (hpc : t.pc = 7864) (hsub : t.sub = 0) (hacc : t.acc = []) (hflt : t.fault = none)
    (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (hba : t.regs 7277 = some (b32 p.batch))
    (h7273 : t.regs 7273 = some (w32 gx))
    (hge : scmp .ge .s gx (batchOf p false) = true) :
    ∃ t', execPath Assumptions.all L g (Paths6.path_entry_882 ++ Paths6.path_entry_889) t =
      some t' ∧ Control.AtD p L g ⟨.wend false, v, 0⟩ t' := by
  have hsb : t.regs 2535 = some (b32 L.sharedBase) := rStart_eq.2.2.2.1 ▸ hst.2.2.2.1
  have htid : t.regs 1612 = some (w32 (tidW L g)) := reg_of_dst hrl.1.1
  have hrow : t.regs 1613 = some (w32 (rowW L g)) := reg_of_dst hrl.1.2.1
  have hwarp : t.regs 1062 = some (b32 (g % L.block / 32)) := rStart_eq.1 ▸ hst.1
  apply Exists.intro; constructor
  · pcc_corr [Paths6.path_entry_882, Paths6.path_entry_889, hpc, hflt, hba, h7273, hsb,
      htid, hrow, hwarp, hge, batchOf, scmp, b32, w32, r32, i32, truncBits]
  · refine ⟨rfl, hsub, hacc, rfl, startRegs_frame hst (by over_fresh), ?_, ?_⟩
    · rw [dstRegAt_mem (r := 7131) (by decide)]
      simp [sbi, sbW, addi, r32, i32, corr_trunc32_add_ofNat]
    · rw [dstRegAt_mem (r := 7287) (by decide)]
      simp [w32, i32, corr_trunc32_ofNat]

private theorem w9_sef_lt {p : Params} {L : Launch} {g : Nat} {v : V}
    {gx cur : BitVec 64} {t : TState}
    (hpc : t.pc = 7864) (hflt : t.fault = none)
    (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (hba : t.regs 7277 = some (b32 p.batch))
    (h685 : t.regs 685 = some (.pred (skipFirst p L g)))
    (h7142 : t.regs 7142 = some (w32 (headsW p)))
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7270 : t.regs 7270 = some (w32 v.sc.tl))
    (h7271 : t.regs 7271 = some (w32 (prefixD L g v.sc)))
    (h7272 : t.regs 7272 = some (w32 v.sc.tot))
    (h7273 : t.regs 7273 = some (w32 gx))
    (h7274 : t.regs 7274 = some (w32 cur))
    (hge' : scmp .ge .s gx (batchOf p false) = false) :
    ∃ t', execPath Assumptions.all L g (Paths6.path_entry_882 ++ Paths6.path_entry_883) t =
      some t' ∧ Control.AtD p L g
        ⟨.vote false, { v with sc := { v.sc with gx := gx, cur := cur } }, 0⟩ t' := by
  apply Exists.intro; constructor
  · pcc_corr [Paths6.path_entry_882, Paths6.path_entry_883, hpc, hflt, hba, h7142, h1618,
      h7271, h7272, h7273, h7274, hge', batchOf, scmp, b32, w32, r32, i32, truncBits]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by over_fresh),
      roleLane_frame hrl (by over_fresh), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [dstRegAt_mem (r := 685) (by decide)]
      simpa [PTX.V5.Tactics.reduceToRegsOver] using h685
    · rw [dstRegAt_mem (r := 7142) (by decide)]
      simpa [PTX.V5.Tactics.reduceToRegsOver] using h7142
    · rw [dstRegAt_mem (r := 1618) (by decide)]
      simpa [PTX.V5.Tactics.reduceToRegsOver] using h1618
    · rw [dstRegAt_mem (r := 710) (by decide)]
      simp [mad32, sub32, mul32, scmp, scmpi, r32, truncBits, PTX.compare,
        corr_mod32_mod64_lit, (w9_lt_cast _).1,
        (w9_lt_cast _).2.1, (w9_lt_cast _).2.2.1, (w9_lt_cast _).2.2.2]
    · rw [dstRegAt_mem (r := 1623) (by decide)]
      simp [sub32, mul32, w32, r32, truncBits]
    · rw [dstRegAt_mem (r := 7273) (by decide)]
      simpa [PTX.V5.Tactics.reduceToRegsOver] using h7273
    · rw [dstRegAt_mem (r := 7270) (by decide)]
      simpa [PTX.V5.Tactics.reduceToRegsOver] using h7270
    · rw [dstRegAt_mem (r := 7271) (by decide)]
      simpa [PTX.V5.Tactics.reduceToRegsOver] using h7271

private theorem exec_scanExit_false {p : Params} {L : Launch} {g : Nat} {s0 : Site} {v : V}
    {gx cur : BitVec 64} {t : TState}
    (hpc : t.pc = 7864) (hsub : t.sub = 0) (hacc : t.acc = []) (hflt : t.fault = none)
    (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (hba : t.regs 7277 = some (b32 p.batch))
    (h685 : t.regs 685 = some (.pred (skipFirst p L g)))
    (h7142 : t.regs 7142 = some (w32 (headsW p)))
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7270 : t.regs 7270 = some (w32 v.sc.tl))
    (h7271 : t.regs 7271 = some (w32 (prefixD L g v.sc)))
    (h7272 : t.regs 7272 = some (w32 v.sc.tot))
    (h7273 : t.regs 7273 = some (w32 gx))
    (h7274 : t.regs 7274 = some (w32 cur)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      Control.AtD p L g (Control.erase (scanExit p false (D.mk' s0 v.scheduler) gx cur)) t' ∧
      (Control.code p L g).inv
        (Control.erase (scanExit p false (D.mk' s0 v.scheduler) gx cur)) := by
  by_cases hge : scmp .ge .s gx (batchOf p false) = true
  · obtain ⟨t', hx, hat'⟩ := w9_sef_ge (v := v) hpc hsub hacc hflt hst hrl hba
      h7273 hge
    have hd : Control.erase (scanExit p false (D.mk' s0 v.scheduler) gx cur) =
        ⟨.wend false, v, 0⟩ := by
      simp [scanExit, D.ite, hge, D.mk', Control.erase, Control.V.scheduler]
    rw [hd]
    exact ⟨t', execPath_tau
      (Step.checkCodeTable_append Paths6.path_entry_882_ok Paths6.path_entry_889_ok) hx,
      hat', .inl rfl⟩
  · have hge' : scmp .ge .s gx (batchOf p false) = false := by
      cases h : scmp .ge .s gx (batchOf p false) <;> simp_all
    obtain ⟨t', hx, hat'⟩ := w9_sef_lt (v := v) hpc hflt hst hrl hba h685 h7142
      h1618 h7270 h7271 h7272 h7273 h7274 hge'
    have hd : Control.erase (scanExit p false (D.mk' s0 v.scheduler) gx cur) =
        ⟨.vote false, { v with sc := { v.sc with gx := gx, cur := cur } }, 0⟩ := by
      simp [scanExit, D.ite, hge', D.mk', Control.erase, Control.V.scheduler]
    rw [hd]
    exact ⟨t', execPath_tau
      (Step.checkCodeTable_append Paths6.path_entry_882_ok Paths6.path_entry_883_ok) hx,
      hat', .inl rfl⟩

private theorem w9_cta_succ_le {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) :
    scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false := by
  have hb := hp.block
  have hgr := hp.grid
  have hc : g / L.block < 2 ^ 31 - 1 := by
    have hth : g < L.grid * L.block := hg
    have : g / L.block < L.grid := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth)
    omega
  simp only [scmp, addi, r32, i32, ctaW, truncBits, PTX.compare, toSigned, BitVec.toNat_ofNat,
    BitVec.toNat_add, BitVec.toNat_ofInt, Launch.oneDim_ctaidOf hp.cluster.2.2, Dim3.get]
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

private theorem w9_lhf_ge {p : Params} {L : Launch} {g : Nat} {s0 : Site} {v : V}
    {grp : BitVec 64} {t : TState}
    (hcl : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (hpc : t.pc = 7810) (hflt : t.fault = none)
    (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (hba : t.regs 7277 = some (b32 p.batch))
    (h685 : t.regs 685 = some (.pred (skipFirst p L g)))
    (h7142 : t.regs 7142 = some (w32 (headsW p)))
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h1619 : t.regs 1619 = some (w32 (addi (ctaW L g) 1)))
    (h7270 : t.regs 7270 = some (w32 v.sc.tl))
    (h7271 : t.regs 7271 = some (w32 (prefixD L g v.sc)))
    (h7272 : t.regs 7272 = some (w32 v.sc.tot))
    (h7273 : t.regs 7273 = some (w32 grp))
    (hge : scmp .ge .s (addi grp 31) (batchOf p false) = true) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      Control.AtD p L g (Control.erase (scanExit p false (D.mk' s0 v.scheduler)
        (min32 (addi grp 31) (batchOf p false)) (addi (ctaW L g) 1))) t' ∧
      (Control.code p L g).inv (Control.erase (scanExit p false (D.mk' s0 v.scheduler)
        (min32 (addi grp 31) (batchOf p false)) (addi (ctaW L g) 1))) := by
  obtain ⟨t1, hx1, hpc1, hsub1, hacc1, hf1, hfr1, h7273_1, h7274_1⟩ :
      ∃ t1, execPath Assumptions.all L g (Paths6.path_entry_868 ++ Paths6.path_entry_881) t =
        some t1 ∧ t1.pc = 7864 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
        (∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612, 1613,
          1614, 1615, 1616, 7277, 685, 7142, 1618, 7270, 7271, 7272] : List Nat),
          t1.regs r = t.regs r) ∧
        t1.regs 7273 = some (w32 (min32 (addi grp 31) (batchOf p false))) ∧
        t1.regs 7274 = some (w32 (addi (ctaW L g) 1)) := by
    apply Exists.intro; constructor
    · pcc_corr [Paths6.path_entry_868, Paths6.path_entry_881, hpc, hflt, hba, h1618, h1619,
        h7273, hge, hcl, batchOf, scmp, b32, w32, r32, i32, truncBits]
    · refine ⟨rfl, rfl, rfl, rfl, by over_fresh, ?_, ?_⟩
      · simp [min32, addi, batchOf, w32, r32,
          i32, truncBits, PTX.compare]
      · simp [addi, w32, r32, i32, truncBits]
  have hr : ∀ r, r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
      1613, 1614, 1615, 1616, 7277, 685, 7142, 1618, 7270, 7271, 7272] : List Nat) →
      t1.regs r = t.regs r := hfr1
  obtain ⟨t2, hrt2, hat2, hinv2⟩ := exec_scanExit_false (s0 := s0) (v := v) hpc1 hsub1 hacc1 hf1
    (startRegs_frame hst (fun r hr' => hr r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega)))
    (roleLane_frame hrl (fun r hr' => hr r (by
          simp only [kRoleLane, kRowBase, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at hr' ⊢; omega)))
    ((hr 7277 (by simp)).trans hba) ((hr 685 (by simp)).trans h685)
    ((hr 7142 (by simp)).trans h7142) ((hr 1618 (by simp)).trans h1618)
    ((hr 7270 (by simp)).trans h7270) ((hr 7271 (by simp)).trans h7271)
    ((hr 7272 (by simp)).trans h7272) h7273_1 h7274_1
  exact ⟨t2, (execPath_tau
    (Step.checkCodeTable_append Paths6.path_entry_868_ok Paths6.path_entry_881_ok) hx1).trans
    hrt2, hat2, hinv2⟩

private theorem w9_lhf_down {p : Params} {L : Launch} {g : Nat} {v : V}
    {grp acc : BitVec 64} {t : TState}
    (hpc : t.pc = 7810) (hflt : t.fault = none)
    (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (hba : t.regs 7277 = some (b32 p.batch))
    (h685 : t.regs 685 = some (.pred (skipFirst p L g)))
    (h7142 : t.regs 7142 = some (w32 (headsW p)))
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h1619 : t.regs 1619 = some (w32 (addi (ctaW L g) 1)))
    (h7268 : t.regs 7268 = some (w32 acc))
    (h7273 : t.regs 7273 = some (w32 grp))
    (hge' : scmp .ge .s (addi grp 31) (batchOf p false) = false)
    (hgt : scmp .gt .s (reqOf L g grp) (batchOf p false) = true) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      Control.AtD p L g ⟨.down .loop,
        { v with sc := { v.sc with grp := grp, acc := acc, w := i32 0 } }, 0⟩ t' := by
  have hlane : t.regs 1616 = some (w32 (laneW L g)) := reg_of_dst hrl.2.2
  obtain ⟨t', hx, hat'⟩ :
      ∃ t', execPath Assumptions.all L g (Paths6.path_entry_868 ++ Paths6.path_entry_869 ++
          Paths6.path_entry_871) t = some t' ∧
        Control.AtD p L g ⟨.down .loop,
          { v with sc := { v.sc with grp := grp, acc := acc, w := i32 0 } }, 0⟩ t' := by
    apply Exists.intro; constructor
    · pcc_corr [Paths6.path_entry_868, Paths6.path_entry_869, Paths6.path_entry_871,
        hpc, hflt, hba, h1618, h1619, h7268, h7273, hlane, hge', hgt,
        reqOf, batchOf, scmp, b32, w32, r32, i32, truncBits]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by over_fresh),
        roleLane_frame hrl (by over_fresh), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [dstRegAt_mem (r := 7277) (by decide)]
        simpa [PTX.V5.Tactics.reduceToRegsOver] using hba
      · rw [dstRegAt_mem (r := 685) (by decide)]
        simpa [PTX.V5.Tactics.reduceToRegsOver] using h685
      · rw [dstRegAt_mem (r := 7142) (by decide)]
        simpa [PTX.V5.Tactics.reduceToRegsOver] using h7142
      · rw [dstRegAt_mem (r := 1618) (by decide)]
        simpa [PTX.V5.Tactics.reduceToRegsOver] using h1618
      · rw [dstRegAt_mem (r := 1619) (by decide)]
        simpa [PTX.V5.Tactics.reduceToRegsOver] using h1619
      · rw [dstRegAt_mem (r := 1621) (by decide)]
        simp [reqOf, add32, w32, r32, truncBits]
      · rw [dstRegAt_mem (r := 7268) (by decide)]
        simpa [PTX.V5.Tactics.reduceToRegsOver] using h7268
      · rw [dstRegAt_mem (r := 7273) (by decide)]
        simp [min32, addi, batchOf, w32, r32, i32, truncBits, PTX.compare]
      · rw [dstRegAt_mem (r := 697) (by decide)]
        simp [scmpi, laneW, r32, i32, truncBits, corr_mod32_mod64_lit, PTX.compare, w9_eq_cast]
      · rw [dstRegAt_mem (r := 7269) (by decide)]
        simp [w32, i32, corr_trunc32_ofNat]
  exact ⟨t', execPath_tau (Step.checkCodeTable_append (Step.checkCodeTable_append
    Paths6.path_entry_868_ok Paths6.path_entry_869_ok) Paths6.path_entry_871_ok) hx, hat'⟩

private theorem w9_lhf_word {p : Params} {L : Launch} {g : Nat} {v : V}
    {grp acc : BitVec 64} {t : TState}
    (hpc : t.pc = 7810) (hflt : t.fault = none)
    (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (hba : t.regs 7277 = some (b32 p.batch))
    (h685 : t.regs 685 = some (.pred (skipFirst p L g)))
    (h7142 : t.regs 7142 = some (w32 (headsW p)))
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h1619 : t.regs 1619 = some (w32 (addi (ctaW L g) 1)))
    (h7268 : t.regs 7268 = some (w32 acc))
    (h7273 : t.regs 7273 = some (w32 grp))
    (hge' : scmp .ge .s (addi grp 31) (batchOf p false) = false)
    (hgt' : scmp .gt .s (reqOf L g grp) (batchOf p false) = false) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      Control.AtD p L g ⟨.word .loop,
        { v with sc := { v.sc with grp := grp, acc := acc } }, 0⟩ t' := by
  have hlane : t.regs 1616 = some (w32 (laneW L g)) := reg_of_dst hrl.2.2
  have hcuq : t.regs 7506 = some (b64 p.cuQBase) :=
    rStart_eq.2.2.2.2.2.2.2.2.2.2 ▸ hst.2.2.2.2.2.2.2.2.2.2
  have hex :
      ∃ t', execPath Assumptions.all L g (Paths6.path_entry_868 ++ Paths6.path_entry_869 ++
          Paths6.path_entry_870) t = some t' ∧ t'.pc = 7821 ∧
        (∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612, 1613,
          1614, 1615, 1616, 7277, 685, 7142, 1618, 1619, 7268] : List Nat),
          t'.regs r = t.regs r) ∧
        t'.regs 1621 = some (w32 (reqOf L g grp)) ∧
        t'.regs 7273 = some (w32 (min32 (addi grp 31) (batchOf p false))) ∧
        t'.regs 8990 = some (addrS p.cuQBase (reqOf L g grp)) ∧ t'.sub = 0 ∧ t'.acc = [] ∧
        t'.fault = none := by
    clear hst hrl h685 h7142
    apply Exists.intro; constructor
    · pcc_corr [Paths6.path_entry_868, Paths6.path_entry_869, Paths6.path_entry_870,
        hpc, hflt, hba, h1618, h1619, h7268, h7273, hlane, hcuq, hge', hgt',
        reqOf, batchOf, scmp, b32, b64, w32, r32, i32, truncBits]
    · refine ⟨rfl, by over_fresh, ?_, ?_, ?_, rfl, rfl, rfl⟩
      · simp [reqOf, add32, w32, r32, truncBits]
      · simp [min32, addi, batchOf, w32, r32, i32, truncBits,
          PTX.compare]
      · simp [addrS, reqOf, add32, r32, truncBits]
  obtain ⟨t', hx, hpc', hfr, h1621, h7273', h8990, hsub', hacc', hf'⟩ := hex
  have hr : ∀ r, r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506,
      1612, 1613, 1614, 1615, 1616, 7277, 685, 7142, 1618, 1619, 7268] : List Nat) →
      t'.regs r = t.regs r := hfr
  have hat' : Control.AtD p L g ⟨.word .loop,
      { v with sc := { v.sc with grp := grp, acc := acc } }, 0⟩ t' := by
    have hmem : ∀ r, r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506,
        1612, 1613, 1614, 1615, 1616] : List Nat) → t'.regs r = t.regs r := fun r hr' =>
      hr r (List.mem_append_left _ hr' : r ∈ _ ++ [7277, 685, 7142, 1618, 1619, 7268])
    refine ⟨hpc', hsub', hacc', hf', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact startRegs_frame hst (fun r hr' => hmem r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega))
    · exact roleLane_frame hrl (fun r hr' => hmem r (by
        simp only [kRoleLane, kRowBase, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hr' ⊢; omega))
    · rw [dstRegAt_mem (r := 7277) (by decide)]; exact (hr 7277 (by simp)).trans hba
    · rw [dstRegAt_mem (r := 685) (by decide)]; exact (hr 685 (by simp)).trans h685
    · rw [dstRegAt_mem (r := 7142) (by decide)]; exact (hr 7142 (by simp)).trans h7142
    · rw [dstRegAt_mem (r := 1618) (by decide)]; exact (hr 1618 (by simp)).trans h1618
    · rw [dstRegAt_mem (r := 1619) (by decide)]; exact (hr 1619 (by simp)).trans h1619
    · rw [dstRegAt_mem (r := 1621) (by decide)]; exact h1621
    · rw [dstRegAt_mem (r := 7268) (by decide)]; exact (hr 7268 (by simp)).trans h7268
    · rw [dstRegAt_mem (r := 7273) (by decide)]; exact h7273'
    · rw [dstRegAt_mem (r := 8990) (by decide)]; exact h8990
  exact ⟨t', execPath_tau (Step.checkCodeTable_append (Step.checkCodeTable_append
    Paths6.path_entry_868_ok Paths6.path_entry_869_ok) Paths6.path_entry_870_ok) hx, hat'⟩

private theorem exec_loopHead_false {p : Params} {L : Launch} {g : Nat} {s0 : Site} {v : V}
    {grp acc : BitVec 64} {t : TState}
    (hcl : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (hpc : t.pc = 7810) (hflt : t.fault = none)
    (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (hba : t.regs 7277 = some (b32 p.batch))
    (h685 : t.regs 685 = some (.pred (skipFirst p L g)))
    (h7142 : t.regs 7142 = some (w32 (headsW p)))
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h1619 : t.regs 1619 = some (w32 (addi (ctaW L g) 1)))
    (h7268 : t.regs 7268 = some (w32 acc))
    (h7270 : t.regs 7270 = some (w32 v.sc.tl))
    (h7271 : t.regs 7271 = some (w32 (prefixD L g v.sc)))
    (h7272 : t.regs 7272 = some (w32 v.sc.tot))
    (h7273 : t.regs 7273 = some (w32 grp)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      Control.AtD p L g (Control.erase (loopHead p L g false (D.mk' s0 v.scheduler) grp acc)) t' ∧
      (Control.code p L g).inv
        (Control.erase (loopHead p L g false (D.mk' s0 v.scheduler) grp acc)) := by
  by_cases hge : scmp .ge .s (addi grp 31) (batchOf p false) = true
  · have hd : loopHead p L g false (D.mk' s0 v.scheduler) grp acc =
        scanExit p false (D.mk' s0 v.scheduler) (min32 (addi grp 31) (batchOf p false))
          (addi (ctaW L g) 1) := by
      simp only [loopHead, D.ite, hge, ↓reduceIte]
    rw [hd]
    exact w9_lhf_ge hcl hpc hflt hst hrl hba h685 h7142 h1618 h1619 h7270 h7271 h7272 h7273 hge
  · have hge' : scmp .ge .s (addi grp 31) (batchOf p false) = false := by
      cases h : scmp .ge .s (addi grp 31) (batchOf p false) <;> simp_all
    by_cases hgt : scmp .gt .s (reqOf L g grp) (batchOf p false) = true
    · have hd : Control.erase (loopHead p L g false (D.mk' s0 v.scheduler) grp acc) =
          ⟨.down .loop, { v with sc := { v.sc with grp := grp, acc := acc, w := i32 0 } }, 0⟩ := by
        simp only [loopHead, D.ite, hge', hgt, Bool.false_eq_true, ↓reduceIte, loopOf]; rfl
      rw [hd]
      obtain ⟨t', h1, h2⟩ := w9_lhf_down (v := v) (acc := acc) hpc hflt hst hrl hba h685 h7142
        h1618 h1619 h7268 h7273 hge' hgt
      exact ⟨t', h1, h2, .inl rfl⟩
    · have hgt' : scmp .gt .s (reqOf L g grp) (batchOf p false) = false := by
        cases h : scmp .gt .s (reqOf L g grp) (batchOf p false) <;> simp_all
      have hd : Control.erase (loopHead p L g false (D.mk' s0 v.scheduler) grp acc) =
          ⟨.word .loop, { v with sc := { v.sc with grp := grp, acc := acc } }, 0⟩ := by
        simp only [loopHead, D.ite, hge', hgt', Bool.false_eq_true, ↓reduceIte, loopOf]; rfl
      rw [hd]
      obtain ⟨t', h1, h2⟩ := w9_lhf_word (v := v) (acc := acc) hpc hflt hst hrl hba h685 h7142
        h1618 h1619 h7268 h7273 hge' hgt'
      exact ⟨t', h1, h2, .inl rfl⟩

private theorem exec_scanExit_true {p : Params} {L : Launch} {g : Nat} {s0 : Site} {v : V}
    {gx cur : BitVec 64} {t : TState}
    (hpc : t.pc = 9187) (hsub : t.sub = 0) (hacc : t.acc = []) (hflt : t.fault = none)
    (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7131 : t.regs 7131 = some (sbi L 232))
    (h7153 : t.regs 7153 = some (w32 (paramW p.batch)))
    (h7143 : t.regs 7143 = some (w32 (headsW p)))
    (h7282 : t.regs 7282 = some (w32 v.sc.tl))
    (h7283 : t.regs 7283 = some (w32 (prefixD L g v.sc)))
    (h7284 : t.regs 7284 = some (w32 v.sc.tot))
    (h7285 : t.regs 7285 = some (w32 gx))
    (h7286 : t.regs 7286 = some (w32 cur)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      Control.AtD p L g (Control.erase (scanExit p true (D.mk' s0 v.scheduler) gx cur)) t' ∧
      (Control.code p L g).inv
        (Control.erase (scanExit p true (D.mk' s0 v.scheduler) gx cur)) := by
  by_cases hge : scmp .ge .s gx (batchOf p true) = true
  · obtain ⟨t', hx, hat'⟩ :
        ∃ t', execPath Assumptions.all L g Paths6.path_entry_1086 t = some t' ∧
          Control.AtD p L g ⟨.wend true, v, 0⟩ t' := by
      apply Exists.intro; constructor
      · pcc_corr [Paths6.path_entry_1086, hpc, hflt, h7153, h7285, hge, batchOf, paramW, scmp,
          w32, r32, i32, truncBits]
      · refine ⟨rfl, hsub, hacc, rfl, startRegs_frame hst (by over_fresh), ?_, ?_⟩
        · rw [dstRegAt_mem (r := 7131) (by decide)]
          simpa [PTX.V5.Tactics.reduceToRegsOver] using h7131
        · rw [dstRegAt_mem (r := 7287) (by decide)]
          simp [w32, i32, corr_trunc32_ofNat]
    have hd : Control.erase (scanExit p true (D.mk' s0 v.scheduler) gx cur) =
        ⟨.wend true, v, 0⟩ := by
      simp [scanExit, D.ite, hge, D.mk', Control.erase, Control.V.scheduler]
    rw [hd]
    exact ⟨t', execPath_tau Paths6.path_entry_1086_ok hx, hat', .inl rfl⟩
  · have hge' : scmp .ge .s gx (batchOf p true) = false := by
      cases h : scmp .ge .s gx (batchOf p true) <;> simp_all
    obtain ⟨t', hx, hat'⟩ :
        ∃ t', execPath Assumptions.all L g (Paths6.path_entry_1086 ++ Paths6.path_entry_1087) t =
          some t' ∧ Control.AtD p L g
            ⟨.vote true, { v with sc := { v.sc with gx := gx, cur := cur } }, 0⟩ t' := by
      apply Exists.intro; constructor
      · pcc_corr [Paths6.path_entry_1086, Paths6.path_entry_1087, hpc, hflt, h1618, h7153,
          h7143, h7283, h7284, h7285, h7286, hge', batchOf, paramW, scmp, w32, r32, i32,
          truncBits]
      · refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by over_fresh),
          roleLane_frame hrl (by over_fresh), ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [dstRegAt_mem (r := 1618) (by decide)]
          simpa [PTX.V5.Tactics.reduceToRegsOver] using h1618
        · rw [dstRegAt_mem (r := 7131) (by decide)]
          simpa [PTX.V5.Tactics.reduceToRegsOver] using h7131
        · rw [dstRegAt_mem (r := 769) (by decide)]
          simp [mad32, sub32, mul32, scmp, scmpi, r32, truncBits, PTX.compare,
            corr_mod32_mod64_lit, (w9_lt_cast _).1,
            (w9_lt_cast _).2.1, (w9_lt_cast _).2.2.1, (w9_lt_cast _).2.2.2]
        · rw [dstRegAt_mem (r := 7282) (by decide)]
          simpa [PTX.V5.Tactics.reduceToRegsOver] using h7282
        · rw [dstRegAt_mem (r := 7283) (by decide)]
          simpa [PTX.V5.Tactics.reduceToRegsOver] using h7283
        · rw [dstRegAt_mem (r := 7287) (by decide)]
          simp [w32, i32, corr_trunc32_ofNat]
    have hd : Control.erase (scanExit p true (D.mk' s0 v.scheduler) gx cur) =
        ⟨.vote true, { v with sc := { v.sc with gx := gx, cur := cur } }, 0⟩ := by
      simp [scanExit, D.ite, hge', D.mk', Control.erase, Control.V.scheduler]
    rw [hd]
    exact ⟨t', execPath_tau
      (Step.checkCodeTable_append Paths6.path_entry_1086_ok Paths6.path_entry_1087_ok) hx,
      hat', .inl rfl⟩

private theorem w11_lht_ge {p : Params} {L : Launch} {g : Nat} {s0 : Site} {v : V}
    {grp : BitVec 64} {t : TState}
    (hcl : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (hpc : t.pc = 9133) (hflt : t.fault = none)
    (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7131 : t.regs 7131 = some (sbi L 232))
    (h7153 : t.regs 7153 = some (w32 (paramW p.batch)))
    (h7143 : t.regs 7143 = some (w32 (headsW p)))
    (h1658 : t.regs 1658 = some (w32 (addi (ctaW L g) 1)))
    (h7282 : t.regs 7282 = some (w32 v.sc.tl))
    (h7283 : t.regs 7283 = some (w32 (prefixD L g v.sc)))
    (h7284 : t.regs 7284 = some (w32 v.sc.tot))
    (h7285 : t.regs 7285 = some (w32 grp))
    (hge : scmp .ge .s (addi grp 31) (batchOf p true) = true) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      Control.AtD p L g (Control.erase (scanExit p true (D.mk' s0 v.scheduler)
        (min32 (addi grp 31) (batchOf p true)) (addi (ctaW L g) 1))) t' ∧
      (Control.code p L g).inv (Control.erase (scanExit p true (D.mk' s0 v.scheduler)
        (min32 (addi grp 31) (batchOf p true)) (addi (ctaW L g) 1))) := by
  obtain ⟨t1, hx1, hpc1, hsub1, hacc1, hf1, hfr1, h7285_1, h7286_1⟩ :
      ∃ t1, execPath Assumptions.all L g (Paths6.path_entry_1072 ++ Paths6.path_entry_1085) t =
        some t1 ∧ t1.pc = 9187 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
        (∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612, 1613,
          1614, 1615, 1616, 1618, 7131, 7153, 7143, 7282, 7283, 7284] : List Nat),
          t1.regs r = t.regs r) ∧
        t1.regs 7285 = some (w32 (min32 (addi grp 31) (batchOf p true))) ∧
        t1.regs 7286 = some (w32 (addi (ctaW L g) 1)) := by
    apply Exists.intro; constructor
    · pcc_corr [Paths6.path_entry_1072, Paths6.path_entry_1085, hpc, hflt, h1618, h7153, h1658,
        h7285, hge, hcl, batchOf, paramW, scmp, w32, r32, i32, truncBits]
    · refine ⟨rfl, rfl, rfl, rfl, by over_fresh, ?_, ?_⟩
      · simp [min32, addi, batchOf, paramW, w32, r32, i32, truncBits, PTX.compare]
      · simp [addi, w32, r32, i32, truncBits]
  have hr : ∀ r, r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
      1613, 1614, 1615, 1616, 1618, 7131, 7153, 7143, 7282, 7283, 7284] : List Nat) →
      t1.regs r = t.regs r := hfr1
  obtain ⟨t2, hrt2, hat2, hinv2⟩ := exec_scanExit_true (s0 := s0) (v := v) hpc1 hsub1 hacc1 hf1
    (startRegs_frame hst (fun r hr' => hr r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega)))
    (roleLane_frame hrl (fun r hr' => hr r (by
          simp only [kRoleLane, kRowBase, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at hr' ⊢; omega)))
    ((hr 1618 (by simp)).trans h1618) ((hr 7131 (by simp)).trans h7131)
    ((hr 7153 (by simp)).trans h7153) ((hr 7143 (by simp)).trans h7143)
    ((hr 7282 (by simp)).trans h7282) ((hr 7283 (by simp)).trans h7283)
    ((hr 7284 (by simp)).trans h7284) h7285_1 h7286_1
  exact ⟨t2, (execPath_tau
    (Step.checkCodeTable_append Paths6.path_entry_1072_ok Paths6.path_entry_1085_ok) hx1).trans
    hrt2, hat2, hinv2⟩

private theorem w11_lht_down {p : Params} {L : Launch} {g : Nat} {v : V}
    {grp acc : BitVec 64} {t : TState}
    (hpc : t.pc = 9133) (hflt : t.fault = none)
    (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7131 : t.regs 7131 = some (sbi L 232))
    (h7153 : t.regs 7153 = some (w32 (paramW p.batch)))
    (h7143 : t.regs 7143 = some (w32 (headsW p)))
    (h1658 : t.regs 1658 = some (w32 (addi (ctaW L g) 1)))
    (h7280 : t.regs 7280 = some (w32 acc))
    (h7285 : t.regs 7285 = some (w32 grp))
    (hge' : scmp .ge .s (addi grp 31) (batchOf p true) = false)
    (hgt : scmp .gt .s (reqOf L g grp) (batchOf p true) = true) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      Control.AtD p L g ⟨.down .loop2,
        { v with sc := { v.sc with grp := grp, acc := acc, w := i32 0 } }, 0⟩ t' := by
  have hlane : t.regs 1616 = some (w32 (laneW L g)) := reg_of_dst hrl.2.2
  obtain ⟨t', hx, hat'⟩ :
      ∃ t', execPath Assumptions.all L g (Paths6.path_entry_1072 ++ Paths6.path_entry_1073 ++
          Paths6.path_entry_1075) t = some t' ∧
        Control.AtD p L g ⟨.down .loop2,
          { v with sc := { v.sc with grp := grp, acc := acc, w := i32 0 } }, 0⟩ t' := by
    apply Exists.intro; constructor
    · pcc_corr [Paths6.path_entry_1072, Paths6.path_entry_1073, Paths6.path_entry_1075,
        hpc, hflt, h1618, h7153, h1658, h7280, h7285, hlane, hge', hgt,
        reqOf, batchOf, paramW, scmp, w32, r32, i32, truncBits]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by over_fresh),
        roleLane_frame hrl (by over_fresh), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [dstRegAt_mem (r := 1618) (by decide)]
        simpa [PTX.V5.Tactics.reduceToRegsOver] using h1618
      · rw [dstRegAt_mem (r := 7131) (by decide)]
        simpa [PTX.V5.Tactics.reduceToRegsOver] using h7131
      · rw [dstRegAt_mem (r := 7153) (by decide)]
        simpa [PTX.V5.Tactics.reduceToRegsOver] using h7153
      · rw [dstRegAt_mem (r := 7143) (by decide)]
        simpa [PTX.V5.Tactics.reduceToRegsOver] using h7143
      · rw [dstRegAt_mem (r := 1658) (by decide)]
        simpa [PTX.V5.Tactics.reduceToRegsOver] using h1658
      · rw [dstRegAt_mem (r := 1660) (by decide)]
        simp [reqOf, add32, w32, r32, truncBits]
      · rw [dstRegAt_mem (r := 7280) (by decide)]
        simpa [PTX.V5.Tactics.reduceToRegsOver] using h7280
      · rw [dstRegAt_mem (r := 7285) (by decide)]
        simp [min32, addi, batchOf, paramW, w32, r32, i32, truncBits, PTX.compare]
      · rw [dstRegAt_mem (r := 756) (by decide)]
        simp [scmpi, laneW, r32, i32, truncBits, corr_mod32_mod64_lit, PTX.compare, w9_eq_cast]
      · rw [dstRegAt_mem (r := 7281) (by decide)]
        simp [w32, i32, corr_trunc32_ofNat]
  exact ⟨t', execPath_tau (Step.checkCodeTable_append (Step.checkCodeTable_append
    Paths6.path_entry_1072_ok Paths6.path_entry_1073_ok) Paths6.path_entry_1075_ok) hx, hat'⟩

private theorem w11_lht_word {p : Params} {L : Launch} {g : Nat} {v : V}
    {grp acc : BitVec 64} {t : TState}
    (hpc : t.pc = 9133) (hflt : t.fault = none)
    (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7131 : t.regs 7131 = some (sbi L 232))
    (h7153 : t.regs 7153 = some (w32 (paramW p.batch)))
    (h7143 : t.regs 7143 = some (w32 (headsW p)))
    (h1658 : t.regs 1658 = some (w32 (addi (ctaW L g) 1)))
    (h7280 : t.regs 7280 = some (w32 acc))
    (h7285 : t.regs 7285 = some (w32 grp))
    (hge' : scmp .ge .s (addi grp 31) (batchOf p true) = false)
    (hgt' : scmp .gt .s (reqOf L g grp) (batchOf p true) = false) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      Control.AtD p L g ⟨.word .loop2,
        { v with sc := { v.sc with grp := grp, acc := acc } }, 0⟩ t' := by
  have hlane : t.regs 1616 = some (w32 (laneW L g)) := reg_of_dst hrl.2.2
  have hcuq : t.regs 7506 = some (b64 p.cuQBase) :=
    rStart_eq.2.2.2.2.2.2.2.2.2.2 ▸ hst.2.2.2.2.2.2.2.2.2.2
  have hex :
      ∃ t', execPath Assumptions.all L g (Paths6.path_entry_1072 ++ Paths6.path_entry_1073 ++
          Paths6.path_entry_1074) t = some t' ∧ t'.pc = 9144 ∧
        (∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612, 1613,
          1614, 1615, 1616, 1618, 7131, 7153, 7143, 1658, 7280] : List Nat),
          t'.regs r = t.regs r) ∧
        t'.regs 1660 = some (w32 (reqOf L g grp)) ∧
        t'.regs 7285 = some (w32 (min32 (addi grp 31) (batchOf p true))) ∧
        t'.regs 9533 = some (addrS p.cuQBase (reqOf L g grp)) ∧ t'.sub = 0 ∧ t'.acc = [] ∧
        t'.fault = none := by
    clear hst hrl h7131 h7143
    apply Exists.intro; constructor
    · pcc_corr [Paths6.path_entry_1072, Paths6.path_entry_1073, Paths6.path_entry_1074,
        hpc, hflt, h1618, h7153, h1658, h7280, h7285, hlane, hcuq, hge', hgt',
        reqOf, batchOf, paramW, scmp, b64, w32, r32, i32, truncBits]
    · refine ⟨rfl, by over_fresh, ?_, ?_, ?_, rfl, rfl, rfl⟩
      · simp [reqOf, add32, w32, r32, truncBits]
      · simp [min32, addi, batchOf, paramW, w32, r32, i32, truncBits, PTX.compare]
      · simp [addrS, reqOf, add32, r32, truncBits]
  obtain ⟨t', hx, hpc', hfr, h1660, h7285', h9533, hsub', hacc', hf'⟩ := hex
  have hr : ∀ r, r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506,
      1612, 1613, 1614, 1615, 1616, 1618, 7131, 7153, 7143, 1658, 7280] : List Nat) →
      t'.regs r = t.regs r := hfr
  have hat' : Control.AtD p L g ⟨.word .loop2,
      { v with sc := { v.sc with grp := grp, acc := acc } }, 0⟩ t' := by
    have hmem : ∀ r, r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506,
        1612, 1613, 1614, 1615, 1616] : List Nat) → t'.regs r = t.regs r := fun r hr' =>
      hr r (List.mem_append_left _ hr' : r ∈ _ ++ [1618, 7131, 7153, 7143, 1658, 7280])
    refine ⟨hpc', hsub', hacc', hf', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact startRegs_frame hst (fun r hr' => hmem r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega))
    · exact roleLane_frame hrl (fun r hr' => hmem r (by
        simp only [kRoleLane, kRowBase, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hr' ⊢; omega))
    · rw [dstRegAt_mem (r := 1618) (by decide)]; exact (hr 1618 (by simp)).trans h1618
    · rw [dstRegAt_mem (r := 7131) (by decide)]; exact (hr 7131 (by simp)).trans h7131
    · rw [dstRegAt_mem (r := 7153) (by decide)]; exact (hr 7153 (by simp)).trans h7153
    · rw [dstRegAt_mem (r := 7143) (by decide)]; exact (hr 7143 (by simp)).trans h7143
    · rw [dstRegAt_mem (r := 1658) (by decide)]; exact (hr 1658 (by simp)).trans h1658
    · rw [dstRegAt_mem (r := 1660) (by decide)]; exact h1660
    · rw [dstRegAt_mem (r := 7280) (by decide)]; exact (hr 7280 (by simp)).trans h7280
    · rw [dstRegAt_mem (r := 7285) (by decide)]; exact h7285'
    · rw [dstRegAt_mem (r := 9533) (by decide)]; exact h9533
  exact ⟨t', execPath_tau (Step.checkCodeTable_append (Step.checkCodeTable_append
    Paths6.path_entry_1072_ok Paths6.path_entry_1073_ok) Paths6.path_entry_1074_ok) hx, hat'⟩

private theorem exec_loopHead_true {p : Params} {L : Launch} {g : Nat} {s0 : Site} {v : V}
    {grp acc : BitVec 64} {t : TState}
    (hcl : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (hpc : t.pc = 9133) (hflt : t.fault = none)
    (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7131 : t.regs 7131 = some (sbi L 232))
    (h7153 : t.regs 7153 = some (w32 (paramW p.batch)))
    (h7143 : t.regs 7143 = some (w32 (headsW p)))
    (h1658 : t.regs 1658 = some (w32 (addi (ctaW L g) 1)))
    (h7280 : t.regs 7280 = some (w32 acc))
    (h7282 : t.regs 7282 = some (w32 v.sc.tl))
    (h7283 : t.regs 7283 = some (w32 (prefixD L g v.sc)))
    (h7284 : t.regs 7284 = some (w32 v.sc.tot))
    (h7285 : t.regs 7285 = some (w32 grp)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      Control.AtD p L g (Control.erase (loopHead p L g true (D.mk' s0 v.scheduler) grp acc)) t' ∧
      (Control.code p L g).inv
        (Control.erase (loopHead p L g true (D.mk' s0 v.scheduler) grp acc)) := by
  by_cases hge : scmp .ge .s (addi grp 31) (batchOf p true) = true
  · have hd : loopHead p L g true (D.mk' s0 v.scheduler) grp acc =
        scanExit p true (D.mk' s0 v.scheduler) (min32 (addi grp 31) (batchOf p true))
          (addi (ctaW L g) 1) := by
      simp only [loopHead, D.ite, hge, ↓reduceIte]
    rw [hd]
    exact w11_lht_ge hcl hpc hflt hst hrl h1618 h7131 h7153 h7143 h1658 h7282 h7283 h7284 h7285
      hge
  · have hge' : scmp .ge .s (addi grp 31) (batchOf p true) = false := by
      cases h : scmp .ge .s (addi grp 31) (batchOf p true) <;> simp_all
    by_cases hgt : scmp .gt .s (reqOf L g grp) (batchOf p true) = true
    · have hd : Control.erase (loopHead p L g true (D.mk' s0 v.scheduler) grp acc) =
          ⟨.down .loop2, { v with sc := { v.sc with grp := grp, acc := acc, w := i32 0 } },
            0⟩ := by
        simp only [loopHead, D.ite, hge', hgt, Bool.false_eq_true, ↓reduceIte, loopOf]; rfl
      rw [hd]
      obtain ⟨t', h1, h2⟩ := w11_lht_down (v := v) (acc := acc) hpc hflt hst hrl h1618 h7131
        h7153 h7143 h1658 h7280 h7285 hge' hgt
      exact ⟨t', h1, h2, .inl rfl⟩
    · have hgt' : scmp .gt .s (reqOf L g grp) (batchOf p true) = false := by
        cases h : scmp .gt .s (reqOf L g grp) (batchOf p true) <;> simp_all
      have hd : Control.erase (loopHead p L g true (D.mk' s0 v.scheduler) grp acc) =
          ⟨.word .loop2, { v with sc := { v.sc with grp := grp, acc := acc } }, 0⟩ := by
        simp only [loopHead, D.ite, hge', hgt', Bool.false_eq_true, ↓reduceIte, loopOf]; rfl
      rw [hd]
      obtain ⟨t', h1, h2⟩ := w11_lht_word (v := v) (acc := acc) hpc hflt hst hrl h1618 h7131
        h7153 h7143 h1658 h7280 h7285 hge' hgt'
      exact ⟨t', h1, h2, .inl rfl⟩

private theorem w11_stepAt_rtg {C : SiteMachine .deferred kernel Assumptions.all L g} {d : C.D}
    {ins : Instr} (hcode : kernel.code[C.pc d]? = some ins) (hloc : ins.op.isLocal = false)
    (hguard : C.guardOk d ins.guard)
    (hpost : ∀ {t e u}, C.AtD d t → C.inv d →
      Fires (C.pc d) (eventTmpl Assumptions.all L g t ins.op) e (some u) →
      C.next d e = some none ∨ ∃ d' t', C.next d e = some (some d') ∧
        Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧ C.AtD d' t' ∧ C.inv d') :
    StepAtL C d where
  site := fun _ => ⟨ins, hcode, hloc, hguard⟩
  step := by
    intro t e u ins' ha hi hc hf
    obtain rfl : ins' = ins := Option.some.inj (hc.symm.trans hcode)
    rcases hpost ha hi hf with hn | ⟨d', t', hn, hr, had, hid⟩
    · exact .inl (.inl hn)
    · exact .inl (.inr ⟨d', t', hn, hr, .inl ⟨had, hid⟩⟩)

private theorem w11_mask {L : Launch} {g : Nat} {t : TState} :
    readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := rfl

private theorem w11_tf_a {p : Params} {L : Launch} {g : Nat} {x : BitVec 64} {t : TState}
    (hpc : t.pc = 7802) (hflt : t.fault = none)
    (h7142 : t.regs 7142 = some (w32 (headsW p)))
    (h7272 : t.regs 7272 = some (w32 x)) :
    ∃ t1, execPath Assumptions.all L g (Paths6.path_entry_866.take 2) t = some t1 ∧
      t1.pc = 7804 ∧ t1.fault = none ∧ t1.sub = t.sub ∧ t1.acc = t.acc ∧
      (∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
            1613, 1614, 1615, 1616, 7277, 685, 7142, 7270, 7271, 7272] : List Nat),
            t1.regs r = t.regs r) ∧
      t1.regs 1618 = some (w32 (ctaW L g)) ∧
      t1.regs 7274 = some (w32 (mul32 x (headsW p))) := by
  apply Exists.intro; constructor
  · pcc_corr [Paths6.path_entry_866, hpc, hflt, h7142, h7272, ctaW, mul32, w32, r32, i32,
      truncBits]
  · refine ⟨rfl, rfl, rfl, rfl, by over_fresh, ?_, ?_⟩
    · simp [ctaW, w32, corr_trunc32_ofNat]
    · simp [mul32, w32, r32, truncBits]

private theorem w11_tf_b {p : Params} {L : Launch} {g : Nat} {x : BitVec 64} {t : TState}
    (hpc : t.pc = 7804) (hflt : t.fault = none)
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7274 : t.regs 7274 = some (w32 (mul32 x (headsW p))))
    (hgt : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true) :
    ∃ t1, execPath Assumptions.all L g (Paths6.path_entry_866.drop 2) t = some t1 ∧
      t1.pc = 7864 ∧ t1.fault = none ∧ t1.sub = t.sub ∧ t1.acc = t.acc ∧
      (∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
            1613, 1614, 1615, 1616, 7277, 685, 7142, 7270, 7271, 7272, 1618, 7274] : List Nat),
            t1.regs r = t.regs r) ∧
      t1.regs 7273 = some (w32 (i32 0)) := by
  apply Exists.intro; constructor
  · pcc_corr [Paths6.path_entry_866, hpc, hflt, h1618, h7274, hgt, scmp, w32, r32, i32,
      truncBits]
  · refine ⟨rfl, rfl, rfl, rfl, by over_fresh, ?_⟩
    simp [w32, i32, corr_trunc32_ofNat]

private theorem w11_tf_c {p : Params} {L : Launch} {g : Nat} {x : BitVec 64} {t : TState}
    (hpc : t.pc = 7804) (hflt : t.fault = none)
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7274 : t.regs 7274 = some (w32 (mul32 x (headsW p))))
    (hgt' : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = false) :
    ∃ t1, execPath Assumptions.all L g (Paths6.path_entry_866.drop 2 ++ Paths6.path_entry_867)
        t = some t1 ∧
      t1.pc = 7810 ∧ t1.fault = none ∧
      (∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
            1613, 1614, 1615, 1616, 7277, 685, 7142, 7270, 7271, 7272, 1618] : List Nat),
            t1.regs r = t.regs r) ∧
      t1.regs 1619 = some (w32 (addi (ctaW L g) 1)) ∧
      t1.regs 7268 = some (w32 (mul32 x (headsW p))) ∧
      t1.regs 7273 = some (w32 (i32 0)) := by
  apply Exists.intro; constructor
  · pcc_corr [Paths6.path_entry_866, Paths6.path_entry_867, hpc, hflt, h1618, h7274, hgt',
      scmp, w32, r32, i32, truncBits]
  · refine ⟨rfl, rfl, by over_fresh, ?_, ?_, ?_⟩
    · simp [ctaW, addi, w32, r32, i32, truncBits]
    · simp [mul32, w32, r32, truncBits]
    · simp [w32, i32, corr_trunc32_ofNat]

private theorem w11_tot_first {p : Params} {L : Launch} {g : Nat} {v : V} {x : BitVec 64}
    {t : TState}
    (hcl : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (hpc : t.pc = 7802) (hsub : t.sub = 0) (hacc : t.acc = []) (hflt : t.fault = none)
    (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (hba : t.regs 7277 = some (b32 p.batch))
    (h685 : t.regs 685 = some (.pred (skipFirst p L g)))
    (h7142 : t.regs 7142 = some (w32 (headsW p)))
    (h7270 : t.regs 7270 = some (w32 v.sc.tl))
    (h7271 : t.regs 7271 = some (w32 (prefixD L g v.sc)))
    (h7272 : t.regs 7272 = some (w32 x)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      Control.AtD p L g
        (Control.erase (afterTotal p L g .first (D.mk' (.total .first) v.scheduler) x)) t' ∧
      (Control.code p L g).inv
        (Control.erase (afterTotal p L g .first (D.mk' (.total .first) v.scheduler) x)) := by
  let v1 : V := { v with sc := { v.sc with tot := x } }
  obtain ⟨t0, hx0, hpc0, hf0, hsub0, hacc0, hfr0, h1618, h7274⟩ := w11_tf_a hpc hflt h7142 h7272
  have hr0 : ∀ r, r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
      1613, 1614, 1615, 1616, 7277, 685, 7142, 7270, 7271, 7272] : List Nat) →
      t0.regs r = t.regs r := hfr0
  have hrt0 := execPath_tau (checkCodeTable_take Paths6.path_entry_866_ok 2) hx0
  by_cases hgt : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true
  · obtain ⟨t1, hx1, hpc1, hf1, hsub1, hacc1, hfr1, h7273⟩ := w11_tf_b hpc0 hf0 h1618 h7274 hgt
    have hr : ∀ r, r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
        1613, 1614, 1615, 1616, 7277, 685, 7142, 7270, 7271, 7272] : List Nat) →
        t1.regs r = t.regs r := fun r hr' =>
      (hfr1 r (List.mem_append_left [1618, 7274] hr')).trans (hr0 r hr')
    obtain ⟨t2, hrt2, hat2, hinv2⟩ := exec_scanExit_false (s0 := .total .first) (v := v1)
      (gx := i32 0) (cur := mul32 x (headsW p))
      hpc1 (hsub1.trans (hsub0.trans hsub)) (hacc1.trans (hacc0.trans hacc)) hf1
      (startRegs_frame hst (fun r hr' => hr r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega)))
      (roleLane_frame hrl (fun r hr' => hr r (by
        simp only [kRoleLane, kRowBase, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hr' ⊢; omega)))
      ((hr 7277 (by simp)).trans hba) ((hr 685 (by simp)).trans h685)
      ((hr 7142 (by simp)).trans h7142) ((hfr1 1618 (by simp)).trans h1618)
      ((hr 7270 (by simp)).trans h7270) ((hr 7271 (by simp)).trans h7271)
      ((hr 7272 (by simp)).trans h7272) h7273 ((hfr1 7274 (by simp)).trans h7274)
    have hd : afterTotal p L g .first (D.mk' (.total .first) v.scheduler) x =
        scanExit p false (D.mk' (.total .first) v1.scheduler) (i32 0) (mul32 x (headsW p)) := by
      simp only [afterTotal, D.ite, hgt, ↓reduceIte, scanLate]; rfl
    rw [hd]
    exact ⟨t2, hrt0.trans ((execPath_tau (checkCodeTable_drop Paths6.path_entry_866_ok 2)
      hx1).trans hrt2), hat2, hinv2⟩
  · have hgt' : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = false := by
      cases h : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) <;> simp_all
    obtain ⟨t1, hx1, hpc1, hf1, hfr1, h1619, h7268, h7273⟩ :=
      w11_tf_c hpc0 hf0 h1618 h7274 hgt'
    have hr : ∀ r, r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
        1613, 1614, 1615, 1616, 7277, 685, 7142, 7270, 7271, 7272] : List Nat) →
        t1.regs r = t.regs r := fun r hr' =>
      (hfr1 r (List.mem_append_left [1618] hr')).trans (hr0 r hr')
    obtain ⟨t2, hrt2, hat2, hinv2⟩ := exec_loopHead_false (s0 := .total .first) (v := v1)
      (acc := mul32 x (headsW p)) hcl hpc1 hf1
      (startRegs_frame hst (fun r hr' => hr r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega)))
      (roleLane_frame hrl (fun r hr' => hr r (by
        simp only [kRoleLane, kRowBase, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hr' ⊢; omega)))
      ((hr 7277 (by simp)).trans hba) ((hr 685 (by simp)).trans h685)
      ((hr 7142 (by simp)).trans h7142) ((hfr1 1618 (by simp)).trans h1618) h1619 h7268
      ((hr 7270 (by simp)).trans h7270) ((hr 7271 (by simp)).trans h7271)
      ((hr 7272 (by simp)).trans h7272) h7273
    have hd : afterTotal p L g .first (D.mk' (.total .first) v.scheduler) x =
        loopHead p L g false (D.mk' (.total .first) v1.scheduler) (i32 0)
          (mul32 x (headsW p)) := by
      simp only [afterTotal, D.ite, hgt', Bool.false_eq_true, ↓reduceIte, scanLate]; rfl
    rw [hd]
    exact ⟨t2, hrt0.trans ((execPath_tau (Step.checkCodeTable_append
      (checkCodeTable_drop Paths6.path_entry_866_ok 2) Paths6.path_entry_867_ok) hx1).trans
      hrt2), hat2, hinv2⟩

private theorem w11_total_first {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.total .first, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hcl := w9_cta_succ_le hp hg
  refine w11_stepAt_rtg Shard6.code_shfl_344 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim
  subst hk
  obtain ⟨hpc0, hsub0, hacc0, hflt0, hst, hrl, hba, h685, h7142, h7270, h7271⟩ := hat
  rw [dstRegAt_mem (r := 7277) (by decide)] at hba
  rw [dstRegAt_mem (r := 685) (by decide)] at h685
  rw [dstRegAt_mem (r := 7142) (by decide)] at h7142
  rw [dstRegAt_mem (r := 7270) (by decide)] at h7270
  rw [dstRegAt_mem (r := 7271) (by decide)] at h7271
  have hva : readValue L g t 32 (.reg 7271) = .ok (w32 (prefixD L g v.sc)) := by
    simp [readValue, readReg, h7271, pure, Except.pure]
  obtain ⟨recv, ok, rfl, hu⟩ := site_shfl_idx (p := none) Shard6.code_shfl_344
    Shard6.code_shfl_344 w11_mask (by decide) hb32 hva rfl (readBits_imm (n := 31) (by decide))
    (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hne : ∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
          1613, 1614, 1615, 1616, 7277, 685, 7142, 7270, 7271] : List Nat),
          (PTX.next (setReg t 7272 (w32 x))).regs r = t.regs r := fun r hr =>
        setReg_regs_ne (by rintro rfl; revert hr; decide)
      obtain ⟨t', h1, h2, h3⟩ := w11_tot_first (v := v) (x := x)
        (t := PTX.next (setReg t 7272 (w32 x))) hcl
        (by simp [PTX.next, setReg, hpc0, Site.pc]) (by simpa [PTX.next, setReg] using hsub0)
        (by simpa [PTX.next, setReg] using hacc0) (by simpa [PTX.next, setReg] using hflt0)
        (startRegs_frame hst (fun r hr' => hne r (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega)))
        (roleLane_frame hrl (fun r hr' => hne r (by
          simp only [kRoleLane, kRowBase, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at hr' ⊢; omega)))
        ((hne 7277 (by simp)).trans hba) ((hne 685 (by simp)).trans h685)
        ((hne 7142 (by simp)).trans h7142) ((hne 7270 (by simp)).trans h7270)
        ((hne 7271 (by simp)).trans h7271) (by simp [PTX.next, setReg])
      exact .inr ⟨Control.erase (afterTotal p L g .first (D.mk' (.total .first) v.scheduler) x),
        t', rfl, h1, h2, h3⟩
    · exact .inl (by
        simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler, word32, hbw])
  | _ => exact .inl (by
      simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler, word32])

private theorem w11_tl_a {p : Params} {L : Launch} {g : Nat} {x acc : BitVec 64} {t : TState}
    (hpc : t.pc = 7860) (hflt : t.fault = none)
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7142 : t.regs 7142 = some (w32 (headsW p)))
    (h7268 : t.regs 7268 = some (w32 acc))
    (h7272 : t.regs 7272 = some (w32 x))
    (hle : scmp .le .s (mad32 x (headsW p) acc) (ctaW L g) = true) :
    ∃ t1, execPath Assumptions.all L g (Paths6.path_entry_880 ++ Paths6.path_entry_881) t =
        some t1 ∧
      t1.pc = 7810 ∧ t1.fault = none ∧
      (∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
            1613, 1614, 1615, 1616, 7277, 685, 7142, 1618, 1619, 7273, 7270, 7271,
            7272] : List Nat), t1.regs r = t.regs r) ∧
      t1.regs 7268 = some (w32 (mad32 x (headsW p) acc)) := by
  apply Exists.intro; constructor
  · pcc_corr [Paths6.path_entry_880, Paths6.path_entry_881, hpc, hflt, h1618, h7142, h7268,
      h7272, hle, mad32, scmp, w32, r32, i32, truncBits]
  · refine ⟨rfl, rfl, by over_fresh, ?_⟩
    simp [mad32, w32, r32, truncBits]

private theorem w11_tl_b {p : Params} {L : Launch} {g : Nat} {x acc : BitVec 64} {t : TState}
    (hpc : t.pc = 7860) (hflt : t.fault = none)
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7142 : t.regs 7142 = some (w32 (headsW p)))
    (h7268 : t.regs 7268 = some (w32 acc))
    (h7272 : t.regs 7272 = some (w32 x))
    (hle' : scmp .le .s (mad32 x (headsW p) acc) (ctaW L g) = false) :
    ∃ t1, execPath Assumptions.all L g (Paths6.path_entry_880 ++ Paths6.path_entry_881) t =
        some t1 ∧
      t1.pc = 7864 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
      (∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
            1613, 1614, 1615, 1616, 7277, 685, 7142, 1618, 7273, 7270, 7271,
            7272] : List Nat), t1.regs r = t.regs r) ∧
      t1.regs 7274 = some (w32 (mad32 x (headsW p) acc)) := by
  apply Exists.intro; constructor
  · pcc_corr [Paths6.path_entry_880, Paths6.path_entry_881, hpc, hflt, h1618, h7142, h7268,
      h7272, hle', mad32, scmp, w32, r32, i32, truncBits]
  · refine ⟨rfl, rfl, rfl, rfl, by over_fresh, ?_⟩
    simp [mad32, w32, r32, truncBits]

private theorem w11_tot_loop {p : Params} {L : Launch} {g : Nat} {v : V} {x : BitVec 64}
    {t : TState}
    (hcl : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (hpc : t.pc = 7860) (hflt : t.fault = none)
    (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (hba : t.regs 7277 = some (b32 p.batch))
    (h685 : t.regs 685 = some (.pred (skipFirst p L g)))
    (h7142 : t.regs 7142 = some (w32 (headsW p)))
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h1619 : t.regs 1619 = some (w32 (addi (ctaW L g) 1)))
    (h7268 : t.regs 7268 = some (w32 v.sc.acc))
    (h7273 : t.regs 7273 = some (w32 (min32 (addi v.sc.grp 31) (batchOf p false))))
    (h7270 : t.regs 7270 = some (w32 v.sc.tl))
    (h7271 : t.regs 7271 = some (w32 (prefixD L g v.sc)))
    (h7272 : t.regs 7272 = some (w32 x)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      Control.AtD p L g
        (Control.erase (afterTotal p L g .loop (D.mk' (.total .loop) v.scheduler) x)) t' ∧
      (Control.code p L g).inv
        (Control.erase (afterTotal p L g .loop (D.mk' (.total .loop) v.scheduler) x)) := by
  let v1 : V := { v with sc := { v.sc with tot := x } }
  have hok := Step.checkCodeTable_append Paths6.path_entry_880_ok Paths6.path_entry_881_ok
  by_cases hle : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true
  · obtain ⟨t1, hx1, hpc1, hf1, hfr1, h7268'⟩ := w11_tl_a hpc hflt h1618 h7142 h7268 h7272 hle
    have hr : ∀ r, r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
        1613, 1614, 1615, 1616, 7277, 685, 7142, 1618, 1619, 7273, 7270, 7271,
        7272] : List Nat) → t1.regs r = t.regs r := hfr1
    obtain ⟨t2, hrt2, hat2, hinv2⟩ := exec_loopHead_false (s0 := .total .loop) (v := v1)
      (grp := min32 (addi v.sc.grp 31) (batchOf p false))
      (acc := mad32 x (headsW p) v.sc.acc) hcl hpc1 hf1
      (startRegs_frame hst (fun r hr' => hr r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega)))
      (roleLane_frame hrl (fun r hr' => hr r (by
        simp only [kRoleLane, kRowBase, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hr' ⊢; omega)))
      ((hr 7277 (by simp)).trans hba) ((hr 685 (by simp)).trans h685)
      ((hr 7142 (by simp)).trans h7142) ((hr 1618 (by simp)).trans h1618)
      ((hr 1619 (by simp)).trans h1619) h7268'
      ((hr 7270 (by simp)).trans h7270) ((hr 7271 (by simp)).trans h7271)
      ((hr 7272 (by simp)).trans h7272) ((hr 7273 (by simp)).trans h7273)
    have hd : afterTotal p L g .loop (D.mk' (.total .loop) v.scheduler) x =
        loopHead p L g false (D.mk' (.total .loop) v1.scheduler)
          (min32 (addi v.sc.grp 31) (batchOf p false)) (mad32 x (headsW p) v.sc.acc) := by
      simp only [afterTotal, D.ite, scAt, Control.V.scheduler, hle, ↓reduceIte, scanLate]; rfl
    rw [hd]
    exact ⟨t2, (execPath_tau hok hx1).trans hrt2, hat2, hinv2⟩
  · have hle' : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = false := by
      cases h : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) <;> simp_all
    obtain ⟨t1, hx1, hpc1, hsub1, hacc1, hf1, hfr1, h7274⟩ :=
      w11_tl_b hpc hflt h1618 h7142 h7268 h7272 hle'
    have hr : ∀ r, r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
        1613, 1614, 1615, 1616, 7277, 685, 7142, 1618, 7273, 7270, 7271,
        7272] : List Nat) → t1.regs r = t.regs r := hfr1
    obtain ⟨t2, hrt2, hat2, hinv2⟩ := exec_scanExit_false (s0 := .total .loop) (v := v1)
      (gx := min32 (addi v.sc.grp 31) (batchOf p false))
      (cur := mad32 x (headsW p) v.sc.acc) hpc1 hsub1 hacc1 hf1
      (startRegs_frame hst (fun r hr' => hr r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega)))
      (roleLane_frame hrl (fun r hr' => hr r (by
        simp only [kRoleLane, kRowBase, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hr' ⊢; omega)))
      ((hr 7277 (by simp)).trans hba) ((hr 685 (by simp)).trans h685)
      ((hr 7142 (by simp)).trans h7142) ((hr 1618 (by simp)).trans h1618)
      ((hr 7270 (by simp)).trans h7270) ((hr 7271 (by simp)).trans h7271)
      ((hr 7272 (by simp)).trans h7272) ((hr 7273 (by simp)).trans h7273) h7274
    have hd : afterTotal p L g .loop (D.mk' (.total .loop) v.scheduler) x =
        scanExit p false (D.mk' (.total .loop) v1.scheduler)
          (min32 (addi v.sc.grp 31) (batchOf p false)) (mad32 x (headsW p) v.sc.acc) := by
      simp only [afterTotal, D.ite, scAt, Control.V.scheduler, hle', Bool.false_eq_true,
        ↓reduceIte, scanLate]; rfl
    rw [hd]
    exact ⟨t2, (execPath_tau hok hx1).trans hrt2, hat2, hinv2⟩

private theorem w11_total_loop {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.total .loop, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hcl := w9_cta_succ_le hp hg
  refine w11_stepAt_rtg Shard6.code_shfl_351 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim
  subst hk
  obtain ⟨hpc0, -, -, hflt0, hst, hrl, hba, h685, h7142, h1618, h1619, h7268, h7273, h7270,
    h7271⟩ := hat
  rw [dstRegAt_mem (r := 7277) (by decide)] at hba
  rw [dstRegAt_mem (r := 685) (by decide)] at h685
  rw [dstRegAt_mem (r := 7142) (by decide)] at h7142
  rw [dstRegAt_mem (r := 1618) (by decide)] at h1618
  rw [dstRegAt_mem (r := 1619) (by decide)] at h1619
  rw [dstRegAt_mem (r := 7268) (by decide)] at h7268
  rw [dstRegAt_mem (r := 7273) (by decide)] at h7273
  rw [dstRegAt_mem (r := 7270) (by decide)] at h7270
  rw [dstRegAt_mem (r := 7271) (by decide)] at h7271
  have hva : readValue L g t 32 (.reg 7271) = .ok (w32 (prefixD L g v.sc)) := by
    simp [readValue, readReg, h7271, pure, Except.pure]
  obtain ⟨recv, ok, rfl, hu⟩ := site_shfl_idx (p := none) Shard6.code_shfl_351
    Shard6.code_shfl_351 w11_mask (by decide) hb32 hva rfl (readBits_imm (n := 31) (by decide))
    (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hne : ∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
          1613, 1614, 1615, 1616, 7277, 685, 7142, 1618, 1619, 7268, 7273, 7270,
          7271] : List Nat),
          (PTX.next (setReg t 7272 (w32 x))).regs r = t.regs r := fun r hr =>
        setReg_regs_ne (by rintro rfl; revert hr; decide)
      obtain ⟨t', h1, h2, h3⟩ := w11_tot_loop (v := v) (x := x)
        (t := PTX.next (setReg t 7272 (w32 x))) hcl
        (by simp [PTX.next, setReg, hpc0, Site.pc]) (by simpa [PTX.next, setReg] using hflt0)
        (startRegs_frame hst (fun r hr' => hne r (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega)))
        (roleLane_frame hrl (fun r hr' => hne r (by
          simp only [kRoleLane, kRowBase, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at hr' ⊢; omega)))
        ((hne 7277 (by simp)).trans hba) ((hne 685 (by simp)).trans h685)
        ((hne 7142 (by simp)).trans h7142) ((hne 1618 (by simp)).trans h1618)
        ((hne 1619 (by simp)).trans h1619) ((hne 7268 (by simp)).trans h7268)
        ((hne 7273 (by simp)).trans h7273) ((hne 7270 (by simp)).trans h7270)
        ((hne 7271 (by simp)).trans h7271) (by simp [PTX.next, setReg])
      exact .inr ⟨Control.erase (afterTotal p L g .loop (D.mk' (.total .loop) v.scheduler) x),
        t', rfl, h1, h2, h3⟩
    · exact .inl (by
        simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler, word32, hbw])
  | _ => exact .inl (by
      simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler, word32])

private theorem w11_ts_b {p : Params} {L : Launch} {g : Nat} {x : BitVec 64} {t : TState}
    (hpc : t.pc = 9126) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7143 : t.regs 7143 = some (w32 (headsW p)))
    (h7284 : t.regs 7284 = some (w32 x))
    (hgt : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true) :
    ∃ t1, execPath Assumptions.all L g Paths6.path_entry_1070 t = some t1 ∧
      t1.pc = 9187 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
      (∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
            1613, 1614, 1615, 1616, 1618, 7131, 7153, 7143, 7282, 7283, 7284] : List Nat),
            t1.regs r = t.regs r) ∧
      t1.regs 7285 = some (w32 (i32 0)) ∧
      t1.regs 7286 = some (w32 (mul32 x (headsW p))) := by
  apply Exists.intro; constructor
  · pcc_corr [Paths6.path_entry_1070, hpc, hflt, h1618, h7143, h7284, hgt, scmp, mul32, w32,
      r32, i32, truncBits]
  · refine ⟨rfl, hsub, hacc, rfl, by over_fresh, ?_, ?_⟩
    · simp [w32, i32, corr_trunc32_ofNat]
    · simp [mul32, w32, r32, truncBits]

private theorem w11_ts_c {p : Params} {L : Launch} {g : Nat} {x : BitVec 64} {t : TState}
    (hpc : t.pc = 9126) (hflt : t.fault = none)
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7143 : t.regs 7143 = some (w32 (headsW p)))
    (h7284 : t.regs 7284 = some (w32 x))
    (hgt' : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = false) :
    ∃ t1, execPath Assumptions.all L g (Paths6.path_entry_1070 ++ Paths6.path_entry_1071) t =
        some t1 ∧
      t1.pc = 9133 ∧ t1.fault = none ∧
      (∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
            1613, 1614, 1615, 1616, 1618, 7131, 7153, 7143, 7282, 7283, 7284] : List Nat),
            t1.regs r = t.regs r) ∧
      t1.regs 1658 = some (w32 (addi (ctaW L g) 1)) ∧
      t1.regs 7280 = some (w32 (mul32 x (headsW p))) ∧
      t1.regs 7285 = some (w32 (i32 0)) := by
  apply Exists.intro; constructor
  · pcc_corr [Paths6.path_entry_1070, Paths6.path_entry_1071, hpc, hflt, h1618, h7143, h7284,
      hgt', scmp, mul32, w32, r32, i32, truncBits]
  · refine ⟨rfl, rfl, by over_fresh, ?_, ?_, ?_⟩
    · simp [ctaW, addi, w32, r32, i32, truncBits]
    · simp [mul32, w32, r32, truncBits]
    · simp [w32, i32, corr_trunc32_ofNat]

private theorem w11_tot_second {p : Params} {L : Launch} {g : Nat} {v : V} {x : BitVec 64}
    {t : TState}
    (hcl : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (hpc : t.pc = 9126) (hsub : t.sub = 0) (hacc : t.acc = []) (hflt : t.fault = none)
    (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7131 : t.regs 7131 = some (sbi L 232))
    (h7153 : t.regs 7153 = some (w32 (paramW p.batch)))
    (h7143 : t.regs 7143 = some (w32 (headsW p)))
    (h7282 : t.regs 7282 = some (w32 v.sc.tl))
    (h7283 : t.regs 7283 = some (w32 (prefixD L g v.sc)))
    (h7284 : t.regs 7284 = some (w32 x)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      Control.AtD p L g
        (Control.erase (afterTotal p L g .second (D.mk' (.total .second) v.scheduler) x)) t' ∧
      (Control.code p L g).inv
        (Control.erase (afterTotal p L g .second (D.mk' (.total .second) v.scheduler) x)) := by
  let v1 : V := { v with sc := { v.sc with tot := x } }
  by_cases hgt : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true
  · obtain ⟨t1, hx1, hpc1, hsub1, hacc1, hf1, hfr1, h7285, h7286⟩ :=
      w11_ts_b hpc hflt hsub hacc h1618 h7143 h7284 hgt
    have hr : ∀ r, r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
        1613, 1614, 1615, 1616, 1618, 7131, 7153, 7143, 7282, 7283, 7284] : List Nat) →
        t1.regs r = t.regs r := hfr1
    obtain ⟨t2, hrt2, hat2, hinv2⟩ := exec_scanExit_true (s0 := .total .second) (v := v1)
      (gx := i32 0) (cur := mul32 x (headsW p)) hpc1 hsub1 hacc1 hf1
      (startRegs_frame hst (fun r hr' => hr r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega)))
      (roleLane_frame hrl (fun r hr' => hr r (by
        simp only [kRoleLane, kRowBase, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hr' ⊢; omega)))
      ((hr 1618 (by simp)).trans h1618) ((hr 7131 (by simp)).trans h7131)
      ((hr 7153 (by simp)).trans h7153) ((hr 7143 (by simp)).trans h7143)
      ((hr 7282 (by simp)).trans h7282) ((hr 7283 (by simp)).trans h7283)
      ((hr 7284 (by simp)).trans h7284) h7285 h7286
    have hd : afterTotal p L g .second (D.mk' (.total .second) v.scheduler) x =
        scanExit p true (D.mk' (.total .second) v1.scheduler) (i32 0) (mul32 x (headsW p)) := by
      simp only [afterTotal, D.ite, hgt, ↓reduceIte, scanLate]; rfl
    rw [hd]
    exact ⟨t2, (execPath_tau Paths6.path_entry_1070_ok hx1).trans hrt2, hat2, hinv2⟩
  · have hgt' : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = false := by
      cases h : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) <;> simp_all
    obtain ⟨t1, hx1, hpc1, hf1, hfr1, h1658, h7280, h7285⟩ :=
      w11_ts_c hpc hflt h1618 h7143 h7284 hgt'
    have hr : ∀ r, r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
        1613, 1614, 1615, 1616, 1618, 7131, 7153, 7143, 7282, 7283, 7284] : List Nat) →
        t1.regs r = t.regs r := hfr1
    obtain ⟨t2, hrt2, hat2, hinv2⟩ := exec_loopHead_true (s0 := .total .second) (v := v1)
      (grp := i32 0) (acc := mul32 x (headsW p)) hcl hpc1 hf1
      (startRegs_frame hst (fun r hr' => hr r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega)))
      (roleLane_frame hrl (fun r hr' => hr r (by
        simp only [kRoleLane, kRowBase, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hr' ⊢; omega)))
      ((hr 1618 (by simp)).trans h1618) ((hr 7131 (by simp)).trans h7131)
      ((hr 7153 (by simp)).trans h7153) ((hr 7143 (by simp)).trans h7143) h1658 h7280
      ((hr 7282 (by simp)).trans h7282) ((hr 7283 (by simp)).trans h7283)
      ((hr 7284 (by simp)).trans h7284) h7285
    have hd : afterTotal p L g .second (D.mk' (.total .second) v.scheduler) x =
        loopHead p L g true (D.mk' (.total .second) v1.scheduler) (i32 0)
          (mul32 x (headsW p)) := by
      simp only [afterTotal, D.ite, hgt', Bool.false_eq_true, ↓reduceIte, scanLate]; rfl
    rw [hd]
    exact ⟨t2, (execPath_tau (Step.checkCodeTable_append Paths6.path_entry_1070_ok
      Paths6.path_entry_1071_ok) hx1).trans hrt2, hat2, hinv2⟩

private theorem w11_total_second {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.total .second, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hcl := w9_cta_succ_le hp hg
  refine w11_stepAt_rtg Shard6.code_shfl_360 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim
  subst hk
  obtain ⟨hpc0, hsub0, hacc0, hflt0, hst, hrl, h1618, h7131, h7153, h7143, h7282, h7283⟩ := hat
  rw [dstRegAt_mem (r := 1618) (by decide)] at h1618
  rw [dstRegAt_mem (r := 7131) (by decide)] at h7131
  rw [dstRegAt_mem (r := 7153) (by decide)] at h7153
  rw [dstRegAt_mem (r := 7143) (by decide)] at h7143
  rw [dstRegAt_mem (r := 7282) (by decide)] at h7282
  rw [dstRegAt_mem (r := 7283) (by decide)] at h7283
  have hva : readValue L g t 32 (.reg 7283) = .ok (w32 (prefixD L g v.sc)) := by
    simp [readValue, readReg, h7283, pure, Except.pure]
  obtain ⟨recv, ok, rfl, hu⟩ := site_shfl_idx (p := none) Shard6.code_shfl_360
    Shard6.code_shfl_360 w11_mask (by decide) hb32 hva rfl (readBits_imm (n := 31) (by decide))
    (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hne : ∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
          1613, 1614, 1615, 1616, 1618, 7131, 7153, 7143, 7282, 7283] : List Nat),
          (PTX.next (setReg t 7284 (w32 x))).regs r = t.regs r := fun r hr =>
        setReg_regs_ne (by rintro rfl; revert hr; decide)
      obtain ⟨t', h1, h2, h3⟩ := w11_tot_second (v := v) (x := x)
        (t := PTX.next (setReg t 7284 (w32 x))) hcl
        (by simp [PTX.next, setReg, hpc0, Site.pc]) (by simpa [PTX.next, setReg] using hsub0)
        (by simpa [PTX.next, setReg] using hacc0) (by simpa [PTX.next, setReg] using hflt0)
        (startRegs_frame hst (fun r hr' => hne r (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega)))
        (roleLane_frame hrl (fun r hr' => hne r (by
          simp only [kRoleLane, kRowBase, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at hr' ⊢; omega)))
        ((hne 1618 (by simp)).trans h1618) ((hne 7131 (by simp)).trans h7131)
        ((hne 7153 (by simp)).trans h7153) ((hne 7143 (by simp)).trans h7143)
        ((hne 7282 (by simp)).trans h7282) ((hne 7283 (by simp)).trans h7283)
        (by simp [PTX.next, setReg])
      exact .inr ⟨Control.erase (afterTotal p L g .second (D.mk' (.total .second) v.scheduler)
        x), t', rfl, h1, h2, h3⟩
    · exact .inl (by
        simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler, word32, hbw])
  | _ => exact .inl (by
      simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler, word32])

private theorem w11_tl2_a {p : Params} {L : Launch} {g : Nat} {x acc : BitVec 64} {t : TState}
    (hpc : t.pc = 9183) (hflt : t.fault = none)
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7143 : t.regs 7143 = some (w32 (headsW p)))
    (h7280 : t.regs 7280 = some (w32 acc))
    (h7284 : t.regs 7284 = some (w32 x))
    (hle : scmp .le .s (mad32 x (headsW p) acc) (ctaW L g) = true) :
    ∃ t1, execPath Assumptions.all L g (Paths6.path_entry_1084 ++ Paths6.path_entry_1085) t =
        some t1 ∧
      t1.pc = 9133 ∧ t1.fault = none ∧
      (∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
            1613, 1614, 1615, 1616, 1618, 7131, 7153, 7143, 1658, 7285, 7282, 7283,
            7284] : List Nat), t1.regs r = t.regs r) ∧
      t1.regs 7280 = some (w32 (mad32 x (headsW p) acc)) := by
  apply Exists.intro; constructor
  · pcc_corr [Paths6.path_entry_1084, Paths6.path_entry_1085, hpc, hflt, h1618, h7143, h7280,
      h7284, hle, mad32, scmp, w32, r32, i32, truncBits]
  · refine ⟨rfl, rfl, by over_fresh, ?_⟩
    simp [mad32, w32, r32, truncBits]

private theorem w11_tl2_b {p : Params} {L : Launch} {g : Nat} {x acc : BitVec 64} {t : TState}
    (hpc : t.pc = 9183) (hflt : t.fault = none)
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7143 : t.regs 7143 = some (w32 (headsW p)))
    (h7280 : t.regs 7280 = some (w32 acc))
    (h7284 : t.regs 7284 = some (w32 x))
    (hle' : scmp .le .s (mad32 x (headsW p) acc) (ctaW L g) = false) :
    ∃ t1, execPath Assumptions.all L g (Paths6.path_entry_1084 ++ Paths6.path_entry_1085) t =
        some t1 ∧
      t1.pc = 9187 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
      (∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
            1613, 1614, 1615, 1616, 1618, 7131, 7153, 7143, 7285, 7282, 7283,
            7284] : List Nat), t1.regs r = t.regs r) ∧
      t1.regs 7286 = some (w32 (mad32 x (headsW p) acc)) := by
  apply Exists.intro; constructor
  · pcc_corr [Paths6.path_entry_1084, Paths6.path_entry_1085, hpc, hflt, h1618, h7143, h7280,
      h7284, hle', mad32, scmp, w32, r32, i32, truncBits]
  · refine ⟨rfl, rfl, rfl, rfl, by over_fresh, ?_⟩
    simp [mad32, w32, r32, truncBits]

private theorem w11_tot_loop2 {p : Params} {L : Launch} {g : Nat} {v : V} {x : BitVec 64}
    {t : TState}
    (hcl : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (hpc : t.pc = 9183) (hflt : t.fault = none)
    (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7131 : t.regs 7131 = some (sbi L 232))
    (h7153 : t.regs 7153 = some (w32 (paramW p.batch)))
    (h7143 : t.regs 7143 = some (w32 (headsW p)))
    (h1658 : t.regs 1658 = some (w32 (addi (ctaW L g) 1)))
    (h7280 : t.regs 7280 = some (w32 v.sc.acc))
    (h7285 : t.regs 7285 = some (w32 (min32 (addi v.sc.grp 31) (batchOf p true))))
    (h7282 : t.regs 7282 = some (w32 v.sc.tl))
    (h7283 : t.regs 7283 = some (w32 (prefixD L g v.sc)))
    (h7284 : t.regs 7284 = some (w32 x)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      Control.AtD p L g
        (Control.erase (afterTotal p L g .loop2 (D.mk' (.total .loop2) v.scheduler) x)) t' ∧
      (Control.code p L g).inv
        (Control.erase (afterTotal p L g .loop2 (D.mk' (.total .loop2) v.scheduler) x)) := by
  let v1 : V := { v with sc := { v.sc with tot := x } }
  have hok := Step.checkCodeTable_append Paths6.path_entry_1084_ok Paths6.path_entry_1085_ok
  by_cases hle : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true
  · obtain ⟨t1, hx1, hpc1, hf1, hfr1, h7280'⟩ := w11_tl2_a hpc hflt h1618 h7143 h7280 h7284 hle
    have hr : ∀ r, r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
        1613, 1614, 1615, 1616, 1618, 7131, 7153, 7143, 1658, 7285, 7282, 7283,
        7284] : List Nat) → t1.regs r = t.regs r := hfr1
    obtain ⟨t2, hrt2, hat2, hinv2⟩ := exec_loopHead_true (s0 := .total .loop2) (v := v1)
      (grp := min32 (addi v.sc.grp 31) (batchOf p true))
      (acc := mad32 x (headsW p) v.sc.acc) hcl hpc1 hf1
      (startRegs_frame hst (fun r hr' => hr r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega)))
      (roleLane_frame hrl (fun r hr' => hr r (by
        simp only [kRoleLane, kRowBase, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hr' ⊢; omega)))
      ((hr 1618 (by simp)).trans h1618) ((hr 7131 (by simp)).trans h7131)
      ((hr 7153 (by simp)).trans h7153) ((hr 7143 (by simp)).trans h7143)
      ((hr 1658 (by simp)).trans h1658) h7280'
      ((hr 7282 (by simp)).trans h7282) ((hr 7283 (by simp)).trans h7283)
      ((hr 7284 (by simp)).trans h7284) ((hr 7285 (by simp)).trans h7285)
    have hd : afterTotal p L g .loop2 (D.mk' (.total .loop2) v.scheduler) x =
        loopHead p L g true (D.mk' (.total .loop2) v1.scheduler)
          (min32 (addi v.sc.grp 31) (batchOf p true)) (mad32 x (headsW p) v.sc.acc) := by
      simp only [afterTotal, D.ite, scAt, Control.V.scheduler, hle, ↓reduceIte, scanLate]; rfl
    rw [hd]
    exact ⟨t2, (execPath_tau hok hx1).trans hrt2, hat2, hinv2⟩
  · have hle' : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = false := by
      cases h : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) <;> simp_all
    obtain ⟨t1, hx1, hpc1, hsub1, hacc1, hf1, hfr1, h7286⟩ :=
      w11_tl2_b hpc hflt h1618 h7143 h7280 h7284 hle'
    have hr : ∀ r, r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
        1613, 1614, 1615, 1616, 1618, 7131, 7153, 7143, 7285, 7282, 7283,
        7284] : List Nat) → t1.regs r = t.regs r := hfr1
    obtain ⟨t2, hrt2, hat2, hinv2⟩ := exec_scanExit_true (s0 := .total .loop2) (v := v1)
      (gx := min32 (addi v.sc.grp 31) (batchOf p true))
      (cur := mad32 x (headsW p) v.sc.acc) hpc1 hsub1 hacc1 hf1
      (startRegs_frame hst (fun r hr' => hr r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega)))
      (roleLane_frame hrl (fun r hr' => hr r (by
        simp only [kRoleLane, kRowBase, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hr' ⊢; omega)))
      ((hr 1618 (by simp)).trans h1618) ((hr 7131 (by simp)).trans h7131)
      ((hr 7153 (by simp)).trans h7153) ((hr 7143 (by simp)).trans h7143)
      ((hr 7282 (by simp)).trans h7282) ((hr 7283 (by simp)).trans h7283)
      ((hr 7284 (by simp)).trans h7284) ((hr 7285 (by simp)).trans h7285) h7286
    have hd : afterTotal p L g .loop2 (D.mk' (.total .loop2) v.scheduler) x =
        scanExit p true (D.mk' (.total .loop2) v1.scheduler)
          (min32 (addi v.sc.grp 31) (batchOf p true)) (mad32 x (headsW p) v.sc.acc) := by
      simp only [afterTotal, D.ite, scAt, Control.V.scheduler, hle', Bool.false_eq_true,
        ↓reduceIte, scanLate]; rfl
    rw [hd]
    exact ⟨t2, (execPath_tau hok hx1).trans hrt2, hat2, hinv2⟩

private theorem w11_total_loop2 {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.total .loop2, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hcl := w9_cta_succ_le hp hg
  refine w11_stepAt_rtg Shard6.code_shfl_367 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim
  subst hk
  obtain ⟨hpc0, -, -, hflt0, hst, hrl, h1618, h7131, h7153, h7143, h1658, h7280, h7285, h7282,
    h7283⟩ := hat
  rw [dstRegAt_mem (r := 1618) (by decide)] at h1618
  rw [dstRegAt_mem (r := 7131) (by decide)] at h7131
  rw [dstRegAt_mem (r := 7153) (by decide)] at h7153
  rw [dstRegAt_mem (r := 7143) (by decide)] at h7143
  rw [dstRegAt_mem (r := 1658) (by decide)] at h1658
  rw [dstRegAt_mem (r := 7280) (by decide)] at h7280
  rw [dstRegAt_mem (r := 7285) (by decide)] at h7285
  rw [dstRegAt_mem (r := 7282) (by decide)] at h7282
  rw [dstRegAt_mem (r := 7283) (by decide)] at h7283
  have hva : readValue L g t 32 (.reg 7283) = .ok (w32 (prefixD L g v.sc)) := by
    simp [readValue, readReg, h7283, pure, Except.pure]
  obtain ⟨recv, ok, rfl, hu⟩ := site_shfl_idx (p := none) Shard6.code_shfl_367
    Shard6.code_shfl_367 w11_mask (by decide) hb32 hva rfl (readBits_imm (n := 31) (by decide))
    (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hne : ∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
          1613, 1614, 1615, 1616, 1618, 7131, 7153, 7143, 1658, 7280, 7285, 7282,
          7283] : List Nat),
          (PTX.next (setReg t 7284 (w32 x))).regs r = t.regs r := fun r hr =>
        setReg_regs_ne (by rintro rfl; revert hr; decide)
      obtain ⟨t', h1, h2, h3⟩ := w11_tot_loop2 (v := v) (x := x)
        (t := PTX.next (setReg t 7284 (w32 x))) hcl
        (by simp [PTX.next, setReg, hpc0, Site.pc]) (by simpa [PTX.next, setReg] using hflt0)
        (startRegs_frame hst (fun r hr' => hne r (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega)))
        (roleLane_frame hrl (fun r hr' => hne r (by
          simp only [kRoleLane, kRowBase, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at hr' ⊢; omega)))
        ((hne 1618 (by simp)).trans h1618) ((hne 7131 (by simp)).trans h7131)
        ((hne 7153 (by simp)).trans h7153) ((hne 7143 (by simp)).trans h7143)
        ((hne 1658 (by simp)).trans h1658) ((hne 7280 (by simp)).trans h7280)
        ((hne 7285 (by simp)).trans h7285) ((hne 7282 (by simp)).trans h7282)
        ((hne 7283 (by simp)).trans h7283) (by simp [PTX.next, setReg])
      exact .inr ⟨Control.erase (afterTotal p L g .loop2 (D.mk' (.total .loop2) v.scheduler)
        x), t', rfl, h1, h2, h3⟩
    · exact .inl (by
        simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler, word32, hbw])
  | _ => exact .inl (by
      simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler, word32])

theorem stepAt_total {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) (sc : Epilogue.Scan) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.total sc, v, k⟩ := by
  cases sc with
  | first => exact w11_total_first hp hg v k
  | loop => exact w11_total_loop hp hg v k
  | second => exact w11_total_second hp hg v k
  | loop2 => exact w11_total_loop2 hp hg v k

end
end PTX.Kernels.TmlFa4Fwd.Proof.Correction.Control

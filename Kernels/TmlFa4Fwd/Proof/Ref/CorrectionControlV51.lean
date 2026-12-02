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
/-! ### Group D (request & round entry): `q0`, `q1`, `uk`, `nb`, `free` -/

theorem stepAt_q0 {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.q0, v, k⟩ := by
  refine stepAtL_of_post Shard6.code_load_89 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨acc, bs, rfl, rfl⟩ := fires_load32_cont rfl rfl rfl rfl rfl rfl rfl hf
  cases hrb : rebuild 3 bs with
  | error f =>
    exact PostL.fault (by simp [Control.code, Control.succ, Correction.succ,
      Control.D.scheduler, Control.V.scheduler, hrb])
      (afterLoad_err hat.2.1 hat.2.2.1 hrb)
  | ok val =>
    rw [afterLoad_ok hat.2.1 hat.2.2.1 hrb]
    cases val with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine PostL.here
          (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
            Control.V.scheduler, hrb, word32, Control.erase]; rfl) ?_ (.inl rfl)
        have hfr : ∀ r ∈ kStart ++ kRoleLane ++ kTile ++ [8991, 8992],
            (PTX.next (setReg t 1634 (w32 x))).regs r = t.regs r := fun r hr =>
          setReg_regs_ne (by fin_cases hr <;> decide)
        refine ⟨by simp [PTX.next, setReg, hat.1, Site.pc], hat.2.1, hat.2.2.1, hat.2.2.2.1,
          startRegs_frame hat.2.2.2.2.1 (fun r hr => hfr r (by fin_cases hr <;> decide)),
          roleLane_frame hat.2.2.2.2.2.1 (fun r hr => hfr r (by fin_cases hr <;> decide)),
          tileRegs_frame hat.2.2.2.2.2.2.1 (fun r hr => hfr r (by fin_cases hr <;> decide)),
          reg_frame (pc := 7953) (r := 8991) hat.2.2.2.2.2.2.2.1 (hfr 8991 (by decide)),
          reg_frame (pc := 7954) (r := 8992) hat.2.2.2.2.2.2.2.2 (hfr 8992 (by decide)),
          by rw [dstRegAt_mem (r := 1634) (by decide)]; simp [PTX.next, setReg, w32]⟩
      · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
          Control.D.scheduler, Control.V.scheduler, hrb, word32, hbw])
    | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, hrb, word32])

theorem stepAt_q1 {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.q1, v, k⟩ := by
  refine stepAtL_of_post Shard6.code_load_90 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨acc, bs, rfl, rfl⟩ := fires_load32_cont rfl rfl rfl rfl rfl rfl rfl hf
  cases hrb : rebuild 3 bs with
  | error f =>
    exact PostL.fault (by simp [Control.code, Control.succ, Correction.succ,
      Control.D.scheduler, Control.V.scheduler, hrb])
      (afterLoad_err hat.2.1 hat.2.2.1 hrb)
  | ok val =>
    rw [afterLoad_ok hat.2.1 hat.2.2.1 hrb]
    cases val with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        have hfr0 : ∀ r, r ≠ 5958 → (PTX.next (setReg t 5958 (.bits 32 x))).regs r = t.regs r :=
          fun r hr => setReg_regs_ne hr
        have hpc : (PTX.next (setReg t 5958 (.bits 32 x))).pc = 7957 := by
          simp [PTX.next, setReg, hat.1, Site.pc]
        have hsub : (PTX.next (setReg t 5958 (.bits 32 x))).sub = 0 := hat.2.1
        have hacc : (PTX.next (setReg t 5958 (.bits 32 x))).acc = [] := hat.2.2.1
        have hflt : (PTX.next (setReg t 5958 (.bits 32 x))).fault = none := hat.2.2.2.1
        have h5958 : (PTX.next (setReg t 5958 (.bits 32 x))).regs 5958 = some (w32 x) := by
          simp [PTX.next, setReg]
        generalize PTX.next (setReg t 5958 (.bits 32 x)) = t1 at hfr0 hpc hsub hacc hflt h5958 ⊢
        have h1634 : t1.regs 1634 = some (w32 v.sc.c0) :=
          (hfr0 _ (by decide)).trans (reg_of_dst hat.2.2.2.2.2.2.2.2.2)
        have h7503 : t1.regs 7503 = some (b64 p.usedKBase) := (hfr0 _ (by decide)).trans
          (rStart_eq.2.2.2.2.2.2.2.2.2.1 ▸ hat.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
        have h8991 : t1.regs 8991 = some (wideS (chosen v.sc)) :=
          (hfr0 _ (by decide)).trans (reg_of_dst hat.2.2.2.2.2.2.2.1)
        refine PostL.lands (path := Paths6.path_entry_891)
          (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
            Control.V.scheduler, hrb, word32, Control.erase]; rfl)
          Paths6.path_entry_891_ok ?_
        apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
        · pcc_corr [Paths6.path_entry_891, hpc, hflt, h5958, h1634, h7503, h8991, b64, w32]
        · refine ⟨rfl, hsub, hacc, rfl,
            startRegs_frame hat.2.2.2.2.1 (fun r hr =>
              (toRegsOver_of_fresh (List.all_eq_true.mp
                (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
                (hfr0 r (by fin_cases hr <;> decide))),
            roleLane_frame hat.2.2.2.2.2.1 (fun r hr =>
              (toRegsOver_of_fresh (List.all_eq_true.mp
                (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
                (hfr0 r (by fin_cases hr <;> decide))),
            tileRegs_frame hat.2.2.2.2.2.2.1 (fun r hr =>
              (toRegsOver_of_fresh (List.all_eq_true.mp
                (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
                (hfr0 r (by fin_cases hr <;> decide))),
            reg_frame (pc := 7955) (r := 1634) hat.2.2.2.2.2.2.2.2.2 (by
              simp only [PTX.V5.Tactics.reduceToRegsOver]
              exact hfr0 1634 (by decide)),
            by rw [dstRegAt_mem (r := 1635) (by decide)]
               simp [w32, sub32, r32, truncBits],
            by rw [dstRegAt_mem (r := 8993) (by decide)]
               simp only [PTX.V5.Tactics.reduceToRegsOver, addrS,
                 PTX.V5.Core.truncBits_idem, Nat.reduceMul]⟩
      · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
          Control.D.scheduler, Control.V.scheduler, hrb, word32, hbw])
    | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, hrb, word32])

private def w5_ukK : List Nat := kStart ++ kRoleLane ++ kTile ++ [1634, 1635, 5959]

private theorem w5_uk_p1 {L : Launch} {g : Nat} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hx : regs 5959 = some (w32 x)) :
    ∃ m1, execPath Assumptions.all L g (Paths6.path_entry_892.take 10)
      ⟨7960, regs, cf, 0, [], none⟩ = some ⟨7970, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
      toRegsOver m1 regs 5966 = some (w32 (ceil128 x)) ∧
      (∀ r ∈ w5_ukK, toRegsOver m1 regs r = regs r) := by
  have hregs : (⟨7960, regs, cf, 0, [], none⟩ : TState) =
      ⟨7960, toRegsOver [] regs, cf, 0, [], none⟩ := rfl
  rw [hregs]
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · dsimp only [Paths6.path_entry_892, List.take]
    pcc_corr [hx]
  · simp only [toRegsOver_cons,
      Nat.reduceBEq, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
      PTX.V5.Core.truncBits_idem, PTX.compare, BitVec.ofInt_ofNat,
      ge_iff_le, gt_iff_lt,
      ceil128, add32, shru, shrs, sel, scmpi, scmp, andi, r32, i32, w32]
  · exact fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp
      (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)

private theorem w5_uk_p2 {L : Launch} {g : Nat} {x r c : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hx : regs 5959 = some (w32 x)) (hr : regs 7276 = some (w32 r))
    (hc : regs 1635 = some (w32 c)) :
    ∃ m2, execPath Assumptions.all L g ((Paths6.path_entry_892.drop 10).take 4)
      ⟨7970, regs, cf, 0, [], none⟩ = some ⟨7974, toRegsOver m2 regs, cf, 0, [], none⟩ ∧
      toRegsOver m2 regs 5967 = some (w32 (shl r 8)) ∧
      toRegsOver m2 regs 5970 = some (w32 (addi (sub32 (add32 (shl r 8) x) c) 256)) ∧
      (∀ r ∈ w5_ukK ++ [5966], toRegsOver m2 regs r = regs r) := by
  have hregs : (⟨7970, regs, cf, 0, [], none⟩ : TState) =
      ⟨7970, toRegsOver [] regs, cf, 0, [], none⟩ := rfl
  rw [hregs]
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [Paths6.path_entry_892, List.drop, List.take]
    pcc_corr [hx, hr, hc]
  · simp only [toRegsOver_cons,
      beq_self_eq_true, ↓reduceIte,
      BitVec.ofInt_ofNat,
      ge_iff_le,
      shl, r32,
      i32, w32]
  · simp only [toRegsOver_cons,
      Nat.reduceBEq, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
      PTX.V5.Core.truncBits_idem, BitVec.ofInt_ofNat,
      ge_iff_le,
      add32, sub32, addi, shl, r32,
      i32, w32]
  · exact fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp
      (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)

private theorem w5_uk_p4 {L : Launch} {g : Nat} {a b : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (ha : regs 5966 = some (w32 a)) (hb : regs 5977 = some (w32 b)) :
    ∃ m4, execPath Assumptions.all L g (Paths6.path_entry_892.drop 24)
      ⟨7984, regs, cf, 0, [], none⟩ = some ⟨7985, toRegsOver m4 regs, cf, 0, [], none⟩ ∧
      toRegsOver m4 regs 1636 = some (w32 (min32 a b)) ∧
      (∀ r ∈ w5_ukK ++ [5967], toRegsOver m4 regs r = regs r) := by
  have hregs : (⟨7984, regs, cf, 0, [], none⟩ : TState) =
      ⟨7984, toRegsOver [] regs, cf, 0, [], none⟩ := rfl
  rw [hregs]
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · dsimp only [Paths6.path_entry_892, List.drop]
    pcc_corr [ha, hb]
  · simp only [toRegsOver_cons,
      beq_self_eq_true, ↓reduceIte,
      PTX.compare,


      min32, r32,
      w32]
    try rfl
  · exact fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp
      (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)

private theorem w5_uk_p3 {L : Launch} {g : Nat} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hx : regs 5970 = some (w32 x)) :
    ∃ m1, execPath Assumptions.all L g ((Paths6.path_entry_892.drop 14).take 10)
      ⟨7974, regs, cf, 0, [], none⟩ = some ⟨7984, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
      toRegsOver m1 regs 5977 = some (w32 (ceil128 x)) ∧
      (∀ r ∈ w5_ukK ++ [5966, 5967], toRegsOver m1 regs r = regs r) := by
  have hregs : (⟨7974, regs, cf, 0, [], none⟩ : TState) =
      ⟨7974, toRegsOver [] regs, cf, 0, [], none⟩ := rfl
  rw [hregs]
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · dsimp only [Paths6.path_entry_892, List.drop, List.take]
    pcc_corr [hx]
  · simp only [toRegsOver_cons,
      Nat.reduceBEq, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
      PTX.V5.Core.truncBits_idem, PTX.compare, BitVec.ofInt_ofNat,
      ge_iff_le, gt_iff_lt,
      ceil128, add32, shru, shrs, sel, scmpi, scmp, andi, r32, i32, w32]
  · exact fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp
      (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)

theorem stepAt_uk {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.uk, v, k⟩ := by
  refine stepAtL_of_post Shard6.code_load_91 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨acc, bs, rfl, rfl⟩ := fires_load32_cont rfl rfl rfl rfl rfl rfl rfl hf
  cases hrb : rebuild 3 bs with
  | error f =>
    exact PostL.fault (by simp [Control.code, Control.succ, Correction.succ,
      Control.D.scheduler, Control.V.scheduler, hrb])
      (afterLoad_err hat.2.1 hat.2.2.1 hrb)
  | ok val =>
    rw [afterLoad_ok hat.2.1 hat.2.2.1 hrb]
    cases val with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        have hfr : ∀ r, r ≠ 5959 → (PTX.next (setReg t 5959 (.bits 32 x))).regs r = t.regs r :=
          fun r hr => setReg_regs_ne hr
        have hpc : (PTX.next (setReg t 5959 (.bits 32 x))).pc = 7960 := by
          simp [PTX.next, setReg, hat.1, Site.pc]
        have hsub : (PTX.next (setReg t 5959 (.bits 32 x))).sub = 0 := hat.2.1
        have hacc : (PTX.next (setReg t 5959 (.bits 32 x))).acc = [] := hat.2.2.1
        have hflt : (PTX.next (setReg t 5959 (.bits 32 x))).fault = none := hat.2.2.2.1
        have h5959 : (PTX.next (setReg t 5959 (.bits 32 x))).regs 5959 = some (w32 x) := by
          simp [PTX.next, setReg]
        generalize PTX.next (setReg t 5959 (.bits 32 x)) = t1 at hfr hpc hsub hacc hflt h5959 ⊢
        obtain ⟨pc1, regs, cf, sub1, acc1, fault1⟩ := t1
        simp only at hpc hsub hacc hflt h5959 hfr; subst hpc hsub hacc hflt
        have h7276 : regs 7276 = some (w32 (rowOff p L g v.sc)) := (hfr _ (by decide)).trans
          (reg_of_dst (pc := 7929) hat.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)
        have h1635 : regs 1635 = some (w32 (sub32 v.sc.c1 v.sc.c0)) :=
          (hfr _ (by decide)).trans (reg_of_dst hat.2.2.2.2.2.2.2.2.1)
        obtain ⟨m1, hx1, hc1, hf1⟩ := w5_uk_p1 (L := L) (g := g) (cf := cf) h5959
        obtain ⟨m2, hx2, h5967, h5970, hf2⟩ := w5_uk_p2 (L := L) (g := g) (cf := cf)
          ((hf1 5959 (by decide)).trans h5959) ((hf1 7276 (by decide)).trans h7276)
          ((hf1 1635 (by decide)).trans h1635)
        obtain ⟨m3, hx3, hc3, hf3⟩ := w5_uk_p3 (L := L) (g := g) (cf := cf) h5970
        obtain ⟨m4, hx4, hmin, hf4⟩ := w5_uk_p4 (L := L) (g := g) (cf := cf)
          ((hf3 5966 (by decide)).trans ((hf2 5966 (by decide)).trans hc1)) hc3
        have hsplit : Paths6.path_entry_892 = Paths6.path_entry_892.take 10 ++
            ((Paths6.path_entry_892.drop 10).take 4 ++
              ((Paths6.path_entry_892.drop 14).take 10 ++ Paths6.path_entry_892.drop 24)) := by
          rfl
        have hK : ∀ r ∈ w5_ukK,
            toRegsOver m4 (toRegsOver m3 (toRegsOver m2 (toRegsOver m1 regs))) r = regs r :=
          fun r hr => (hf4 r (List.mem_append_left _ hr)).trans
            ((hf3 r (List.mem_append_left _ hr)).trans
              ((hf2 r (List.mem_append_left _ hr)).trans (hf1 r hr)))
        refine PostL.lands (path := Paths6.path_entry_892)
          (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
            Control.V.scheduler, hrb, word32, D.mk', Control.erase]; rfl)
          Paths6.path_entry_892_ok ?_
        refine ⟨_, by rw [hsplit, execPath_append, hx1, Option.bind_some, execPath_append, hx2,
          Option.bind_some, execPath_append, hx3, Option.bind_some, hx4], ?_, .inl rfl⟩
        refine ⟨rfl, rfl, rfl, rfl,
            startRegs_frame hat.2.2.2.2.1 (fun r hr =>
              (hK r (by fin_cases hr <;> decide)).trans (hfr r (by fin_cases hr <;> decide))),
            roleLane_frame hat.2.2.2.2.2.1 (fun r hr =>
              (hK r (by fin_cases hr <;> decide)).trans (hfr r (by fin_cases hr <;> decide))),
            tileRegs_frame hat.2.2.2.2.2.2.1 (fun r hr =>
              (hK r (by fin_cases hr <;> decide)).trans (hfr r (by fin_cases hr <;> decide))),
            reg_frame (pc := 7955) (r := 1634) hat.2.2.2.2.2.2.2.1
              ((hK 1634 (by decide)).trans (hfr 1634 (by decide))),
            reg_frame (pc := 7957) (r := 1635) hat.2.2.2.2.2.2.2.2.1
              ((hK 1635 (by decide)).trans (hfr 1635 (by decide))),
            by rw [dstRegAt_mem (r := 1636) (by decide)]; exact hmin,
            by rw [dstRegAt_mem (r := 5967) (by decide)]
               exact (hf4 5967 (by decide)).trans ((hf3 5967 (by decide)).trans h5967)⟩
      · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
          Control.D.scheduler, Control.V.scheduler, hrb, word32, hbw])
    | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, hrb, word32])

theorem stepAt_free {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.free, v, k⟩ := by
  refine stepAtL_of_post Shard6.code_mbarArrive_20 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  have hu := fires_mbarArrive_cont hf; subst hu
  refine PostL.here (d' := (⟨.nb 1, v, 0⟩ : Control.D)) rfl ?_ (.inl rfl)
  have hfr : ∀ r ∈ kStart ++ kRoleLane ++ kTile ++ [1634, 1635, 1636, 5967],
      (PTX.next (mbarStateDest t (some 8994))).regs r = t.regs r := fun r hr =>
    mbarStateDest_regs_ne (some 8994) (fun d hd => by cases hd; fin_cases hr <;> decide)
  exact ⟨by simp [PTX.next, mbarStateDest, hat.1, Site.pc],
    hat.2.1, hat.2.2.1, hat.2.2.2.1,
    startRegs_frame hat.2.2.2.2.1 (fun r hr => hfr r (by fin_cases hr <;> decide)),
    roleLane_frame hat.2.2.2.2.2.1 (fun r hr => hfr r (by fin_cases hr <;> decide)),
    tileRegs_frame hat.2.2.2.2.2.2.1 (fun r hr => hfr r (by fin_cases hr <;> decide)),
    reg_frame (pc := 7955) (r := 1634) hat.2.2.2.2.2.2.2.1 (hfr 1634 (by decide)),
    reg_frame (pc := 7957) (r := 1635) hat.2.2.2.2.2.2.2.2.1 (hfr 1635 (by decide)),
    reg_frame (pc := 7984) (r := 1636) hat.2.2.2.2.2.2.2.2.2.1 (hfr 1636 (by decide)),
    reg_frame (pc := 7970) (r := 5967) hat.2.2.2.2.2.2.2.2.2.2.1 (hfr 5967 (by decide))⟩

private theorem w5_exec895 {L : Launch} {g : Nat} {t : TState} {b : BitVec 64}
    (hpc : t.pc = 7991) (hflt : t.fault = none)
    (h1629 : t.regs 1629 = some (w32 (tm0 L g))) (h1636 : t.regs 1636 = some (w32 b)) :
    ∃ t', execPath Assumptions.all L g Paths6.path_entry_895 t = some t' ∧
      t'.pc = 8006 ∧ t'.sub = t.sub ∧ t'.acc = t.acc ∧ t'.fault = none ∧
      RoundRegs L g (neg32 b) t' ∧
      ∀ r ∈ kStart ++ kRoleLane ++ kTile ++ [1634, 1635, 1636, 5967],
        t'.regs r = t.regs r := by
  obtain ⟨x, hx⟩ : ∃ x, tm0 L g = x := ⟨_, rfl⟩
  rw [hx] at h1629
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tstate_eta_none hflt]
    pcc_corr [Paths6.path_entry_895, hpc, hflt, h1629, h1636, w32, i32, r32, addi, neg32,
      truncBits]
  · rfl
  · rfl
  · rfl
  · rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [dstRegAt_mem (r := 1637) (by decide), hx]; simp [w32, addi, i32, r32, truncBits]
    · rw [dstRegAt_mem (r := 1638) (by decide), hx]; simp [w32, addi, i32, r32, truncBits]
    · rw [dstRegAt_mem (r := 1639) (by decide), hx]; simp [w32, addi, i32, r32, truncBits]
    · rw [dstRegAt_mem (r := 1640) (by decide), hx]; simp [w32, addi, i32, r32, truncBits]
    · rw [dstRegAt_mem (r := 1641) (by decide), hx]; simp [w32, addi, i32, r32, truncBits]
    · rw [dstRegAt_mem (r := 1642) (by decide), hx]; simp [w32, addi, i32, r32, truncBits]
    · rw [dstRegAt_mem (r := 1643) (by decide), hx]; simp [w32, addi, i32, r32, truncBits]
    · rw [dstRegAt_mem (r := 1644) (by decide), hx]; simp [w32, addi, i32, r32, truncBits]
    · rw [dstRegAt_mem (r := 1645) (by decide), hx]; simp [w32, addi, i32, r32, truncBits]
    · rw [dstRegAt_mem (r := 1646) (by decide), hx]; simp [w32, addi, i32, r32, truncBits]
    · rw [dstRegAt_mem (r := 1647) (by decide), hx]; simp [w32, addi, i32, r32, truncBits]
    · rw [dstRegAt_mem (r := 1648) (by decide), hx]; simp [w32, addi, i32, r32, truncBits]
    · rw [dstRegAt_mem (r := 1649) (by decide), hx]; simp [w32, addi, i32, r32, truncBits]
    · rw [dstRegAt_mem (r := 1650) (by decide), hx]; simp [w32, addi, i32, r32, truncBits]
    · rw [dstRegAt_mem (r := 7278) (by decide)]; simp [w32, neg32, r32, truncBits]
  · over_fresh

theorem stepAt_nb {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (i : Fin 2) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.nb i, v, k⟩ := by
  fin_cases i
  · refine stepAtL_of_post Shard6.code_bar_15 rfl rfl ?_
    intro t e u hat hi hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    have hu := fires_barSyncN_cont hf; subst hu
    refine PostL.lands (path := Paths6.path_entry_893) rfl Paths6.path_entry_893_ok ?_
    have hpc : (PTX.next t).pc = 7986 := by simp [PTX.next, hat.1, Site.pc]
    have hflt : (PTX.next t).fault = none := hat.2.2.2.1
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · pcc_corr [Paths6.path_entry_893, hpc, hflt, w32, i32]
    · exact ⟨rfl, hat.2.1, hat.2.2.1, rfl,
        startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hat.2.2.2.2.2.1 (by over_fresh),
        tileRegs_frame hat.2.2.2.2.2.2.1 (by over_fresh),
        reg_frame (pc := 7955) (r := 1634) hat.2.2.2.2.2.2.2.1 (by
          simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl),
        reg_frame (pc := 7957) (r := 1635) hat.2.2.2.2.2.2.2.2.1 (by
          simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl),
        reg_frame (pc := 7984) (r := 1636) hat.2.2.2.2.2.2.2.2.2.1 (by
          simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl),
        reg_frame (pc := 7970) (r := 5967) hat.2.2.2.2.2.2.2.2.2.2 (by
          simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl),
        by rw [dstRegAt_mem (r := 5978) (by decide)]
           simp [w32, i32, corr_trunc32_ofNat]⟩
  · refine stepAtL_of_post Shard6.code_bar_16 rfl rfl ?_
    intro t e u hat hi hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    have hu := fires_barSyncN_cont hf; subst hu
    have hpc : (PTX.next t).pc = 7989 := by simp [PTX.next, hat.1, Site.pc]
    have hflt : (PTX.next t).fault = none := hat.2.2.2.1
    have hblk : (PTX.next t).regs 1636 = some (w32 (blocks p L g v.scheduler)) :=
      reg_of_dst hat.2.2.2.2.2.2.2.2.2.1
    by_cases hlt : scmpi .lt .s (blocks p L g v.scheduler) 2 = true
    · refine PostL.lands (path := Paths6.path_entry_894 ++ Paths6.path_entry_919)
        (d' := (⟨.farr0, v, 0⟩ : Control.D))
        (by simp only [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          enterRounds, D.ite, hlt]; rfl)
        (Step.checkCodeTable_append Paths6.path_entry_894_ok Paths6.path_entry_919_ok) ?_
      have h894 : ∃ t1, execPath Assumptions.all L g Paths6.path_entry_894 (PTX.next t) = some t1 ∧
          t1.pc = 8447 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
          ∀ r ∈ kStart ++ kRoleLane ++ kTile ++ [1634, 1635, 5967], t1.regs r = t.regs r := by
        apply Exists.intro
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · pcc_corr [Paths6.path_entry_894, hpc, hflt, hblk, scmpi, w32, r32, i32, truncBits, hlt]
        · rfl
        · exact hat.2.1
        · exact hat.2.2.1
        · rfl
        · exact fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp
            (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)
      obtain ⟨t1, hx1, hpc1, hsub1, hacc1, hf1, hfr1⟩ := h894
      have htid1 : t1.regs 1612 = some (w32 (tidW L g)) := by
        rw [hfr1 1612 (by decide)]; exact reg_of_dst hat.2.2.2.2.2.1.1.1
      have hst01 : t1.regs 1630 = some (w32 (stg0 L g)) := by
        rw [hfr1 1630 (by decide)]
        exact reg_of_dst (pc := 7945) hat.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1
      have hst11 : t1.regs 1631 = some (w32 (stg1 L g)) := by
        rw [hfr1 1631 (by decide)]
        exact reg_of_dst (pc := 7946) hat.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1
      have hod1 : t1.regs 1632 = some (w32 (andi (tidW L g) 1)) := by
        rw [hfr1 1632 (by decide)]
        exact reg_of_dst (pc := 7947) hat.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1
      obtain ⟨t2, hx2, hpc2, hsub2, hacc2, hf2, hfc2, hfr2⟩ :=
        exec_path919 hp hpc1 hf1 htid1 hst01 hst11 hod1
      refine ⟨t2, by rw [execPath_append, hx1, Option.bind_some, hx2], ?_, .inl rfl⟩
      have hfr12 : ∀ r ∈ kStart ++ kRoleLane ++ kTile ++ [1634, 1635, 5967],
          t2.regs r = t.regs r := fun r hr => (hfr2 r hr).trans (hfr1 r hr)
      exact ⟨hpc2, hsub2.trans hsub1, hacc2.trans hacc1, hf2,
        startRegs_frame hat.2.2.2.2.1 (fun r hr => hfr12 r (by fin_cases hr <;> decide)),
        roleLane_frame hat.2.2.2.2.2.1 (fun r hr => hfr12 r (by fin_cases hr <;> decide)),
        tileRegs_frame hat.2.2.2.2.2.2.1 (fun r hr => hfr12 r (by fin_cases hr <;> decide)),
        hfc2,
        reg_frame (pc := 7955) (r := 1634) hat.2.2.2.2.2.2.2.1 (hfr12 1634 (by decide)),
        reg_frame (pc := 7957) (r := 1635) hat.2.2.2.2.2.2.2.2.1 (hfr12 1635 (by decide)),
        reg_frame (pc := 7970) (r := 5967) hat.2.2.2.2.2.2.2.2.2.2 (hfr12 5967 (by decide)),
        fun h => by rcases h with h | h | h | h | h | h | h <;> cases h⟩
    · have hlt' : scmpi .lt .s (blocks p L g v.scheduler) 2 = false := by
        cases h : scmpi .lt .s (blocks p L g v.scheduler) 2 <;> simp_all
      refine PostL.lands (path := Paths6.path_entry_894 ++ Paths6.path_entry_895)
        (d' := (⟨.rbar 0, { v with trip := neg32 (blocks p L g v.scheduler) }, 0⟩ : Control.D))
        (by simp only [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          enterRounds, D.ite, hlt']; rfl)
        (Step.checkCodeTable_append Paths6.path_entry_894_ok Paths6.path_entry_895_ok) ?_
      have h894 : ∃ t1, execPath Assumptions.all L g Paths6.path_entry_894 (PTX.next t) = some t1 ∧
          t1.pc = 7991 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
          ∀ r ∈ kStart ++ kRoleLane ++ kTile ++ [1634, 1635, 1636, 5967],
            t1.regs r = t.regs r := by
        apply Exists.intro
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · pcc_corr [Paths6.path_entry_894, hpc, hflt, hblk, scmpi, w32, r32, i32, truncBits,
            hlt']
        · rfl
        · simp
        · simp
        · rfl
        · exact fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp
            (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)
      obtain ⟨t1, hx1, hpc1, hsub1, hacc1, hf1, hfr1⟩ := h894
      have h1629 : t1.regs 1629 = some (w32 (tm0 L g)) := (hfr1 1629 (by decide)).trans
        (reg_of_dst (pc := 7940) hat.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
      have h1636 : t1.regs 1636 = some (w32 (blocks p L g v.scheduler)) :=
        (hfr1 1636 (by decide)).trans (reg_of_dst hat.2.2.2.2.2.2.2.2.2.1)
      obtain ⟨t2, hx2, hpc2, hsub2, hacc2, hf2, hrr2, hfr2⟩ := w5_exec895 hpc1 hf1 h1629 h1636
      refine ⟨t2, by rw [execPath_append, hx1, Option.bind_some, hx2], ?_, .inl rfl⟩
      have hfr12 : ∀ r ∈ kStart ++ kRoleLane ++ kTile ++ [1634, 1635, 1636, 5967],
          t2.regs r = t.regs r := fun r hr => (hfr2 r hr).trans (hfr1 r hr)
      exact ⟨hpc2, hsub2.trans hsub1, hacc2.trans hacc1, hf2,
        startRegs_frame hat.2.2.2.2.1 (fun r hr => hfr12 r (by fin_cases hr <;> decide)),
        roleLane_frame hat.2.2.2.2.2.1 (fun r hr => hfr12 r (by fin_cases hr <;> decide)),
        tileRegs_frame hat.2.2.2.2.2.2.1 (fun r hr => hfr12 r (by fin_cases hr <;> decide)),
        hrr2,
        reg_frame (pc := 7955) (r := 1634) hat.2.2.2.2.2.2.2.1 (hfr12 1634 (by decide)),
        reg_frame (pc := 7957) (r := 1635) hat.2.2.2.2.2.2.2.2.1 (hfr12 1635 (by decide)),
        reg_frame (pc := 7970) (r := 5967) hat.2.2.2.2.2.2.2.2.2.2 (hfr12 5967 (by decide))⟩

/-! ### Group D (scheduler scan): `word`, `vote`, `pre`, `tiles` -/

private theorem w6_if_pos {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by split_ifs; rfl

private theorem w6_if_neg {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by split_ifs; rfl

private theorem w6_fires_load32_cont {L : Launch} {g pc d r bw : Nat} {off : Int}
    {a : MemAccess} {t u : TState} {e : Event} {bv : BitVec 64}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e (some u))
    (hsub : t.sub = 0) (hacc : t.acc = []) (hr : t.regs r = some (.bits 64 bv))
    (hrule : a.rule = some .threadAccess := by rfl)
    (hsp : a.locSpace? = some .global := by rfl)
    (hbase : a.addr.base = .reg r bw := by rfl)
    (hkind : a.kind = .load := by rfl)
    (hsem : a.sem = .weak := by rfl)
    (hnc : a.nc = false := by rfl)
    (hoff : a.addr.off = off := by rfl)
    (hd : a.regs = [d] := by rfl)
    (hw : a.elem.width = 32 := by rfl) :
    ∃ acc bs, e.kind = .rd acc bs ∧
      (match rebuild 3 bs with
       | .ok v => u = PTX.next (setReg t d v)
       | .error f => u = { t with fault := some f }) := by
  simp only [eventTmpl] at hf
  rw [memTmpl_direct_weakLoad hrule hsp hbase hkind hsem, hnc, hoff, hd] at hf
  simp only [loadTmpl, hsub, bind, Except.bind, pure, Except.pure,
    effAddr, elemAcc, readBits, readReg, hr, hw, Nat.reduceDiv, List.length_singleton,
    Nat.mul_zero, Nat.mul_one, Bool.false_eq_true, ↓reduceIte,
    show ¬((4 : Nat) = 0) by decide, false_or] at hf
  by_cases hal : (truncBits 64 bv + BitVec.ofInt 64 off).toNat % 4 ≠ 0
  · rw [w6_if_pos hal] at hf
    simp only [Fires] at hf
    cases hf.2
  · rw [w6_if_neg hal] at hf
    simp only [Fires] at hf
    obtain ⟨bs, -, he, hu⟩ := hf
    refine ⟨_, bs, by rw [he], ?_⟩
    cases hrb : rebuild 3 bs with
    | ok v =>
      simp only [afterLoad, hrb, hsub, hacc, List.nil_append, List.length_singleton,
        Nat.zero_add, Nat.lt_irrefl, ↓reduceIte, setRegs, setReg, Option.some.injEq] at hu
      rcases t with ⟨tpc, tregs, tcf, tsub, tacc, tflt⟩
      simp only at hsub hacc hu ⊢; subst hsub; subst hacc; exact hu
    | error f =>
      simp only [afterLoad, hrb, Option.some.injEq] at hu
      exact hu

private theorem w6_nsr {t : TState} {d r : Nat} {v : Value} (h : r ≠ d) :
    (PTX.next (setReg t d v)).regs r = t.regs r := setReg_regs_ne h

private theorem w6_execPath_next_setReg {L : Launch} {g r : Nat} {v : Value}
    {path : List (Nat × Instr)} {t : TState} (hf : t.fault = none) :
    execPath Assumptions.all L g path (PTX.next (setReg t r v)) =
      execPath Assumptions.all L g path
        ⟨t.pc + 1, toRegsOver [(r, v)] t.regs, t.cf, t.sub, t.acc, none⟩ := by
  congr 1; cases t; cases hf
  simp only [PTX.next, setReg, TState.mk.injEq, true_and, and_true]
  funext k; by_cases hk : k = r
  · subst hk; simp [toRegsOver_cons, Function.update]
  · simp [toRegsOver_cons, toRegsOver_nil, Function.update, hk, beq_false_of_ne hk]

theorem stepAt_word {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (sc : Epilogue.Scan) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.word sc, v, k⟩ := by
  cases sc with
  | first =>
    refine stepAtL_of_post Shard6.code_load_87 rfl rfl ?_
    intro t e u hat hi hf
    dsimp only [Shard6.instr_load_87] at hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    have haddr : t.regs 8988 = some (addrU p.cuQBase (laneW L g)) :=
      reg_of_dst hat.2.2.2.2.2.2.2
    obtain ⟨_, bs, he, hcont⟩ := w6_fires_load32_cont hf hat.2.1 hat.2.2.1 haddr
    cases hrb : rebuild 3 bs with
    | error f =>
      rw [hrb] at hcont
      exact PostL.fault (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, he, hrb]) (by rw [hcont])
    | ok val =>
      rw [hrb] at hcont; subst hcont
      cases val with
      | bits bw x =>
        by_cases hbw : bw = 32
        · subst hbw
          refine PostL.here
            (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
              Control.V.scheduler, he, hrb, word32, Control.erase]; rfl) ?_ (.inl rfl)
          refine ⟨by simp [PTX.next, setReg, hat.1, Site.pc],
            hat.2.1, hat.2.2.1, hat.2.2.2.1,
            startRegs_frame hat.2.2.2.2.1
              (fun r hr => setReg_regs_ne (by fin_cases hr <;> decide)),
            roleLane_frame hat.2.2.2.2.2.1
              (fun r hr => setReg_regs_ne (by fin_cases hr <;> decide)),
            reg_frame (pc := 7745) (r := 7277) hat.2.2.2.2.2.2.1 (w6_nsr (by decide)),
            by rw [dstRegAt_mem (r := 7267) (by decide)]; simp [PTX.next, setReg, w32]⟩
        · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
            Control.D.scheduler, Control.V.scheduler, he, hrb, word32, hbw])
      | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
          Control.D.scheduler, Control.V.scheduler, he, hrb, word32])
  | loop =>
    refine stepAtL_of_post Shard6.code_load_88 rfl rfl ?_
    intro t e u hat hi hf
    dsimp only [Shard6.instr_load_88] at hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    have haddr : t.regs 8990 = some (addrS p.cuQBase (reqOf L g v.sc.grp)) :=
      reg_of_dst hat.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨_, bs, he, hcont⟩ := w6_fires_load32_cont hf hat.2.1 hat.2.2.1 haddr
    cases hrb : rebuild 3 bs with
    | error f =>
      rw [hrb] at hcont
      exact PostL.fault (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, he, hrb]) (by rw [hcont])
    | ok val =>
      rw [hrb] at hcont; subst hcont
      cases val with
      | bits bw x =>
        by_cases hbw : bw = 32
        · subst hbw
          refine PostL.lands (path := Paths6.path_entry_871)
            (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
              Control.V.scheduler, he, hrb, word32, Control.erase]; rfl)
            Paths6.path_entry_871_ok ?_
          have hpc : (PTX.next (setReg t 7269 (w32 x))).pc = 7822 := by
            simp [PTX.next, setReg, hat.1, Site.pc]
          have hflt : (PTX.next (setReg t 7269 (w32 x))).fault = none := hat.2.2.2.1
          have hlane : (PTX.next (setReg t 7269 (w32 x))).regs 1616 = some (w32 (laneW L g)) := by
            rw [PTX.next, setReg_regs_ne (by decide)]; exact reg_of_dst hat.2.2.2.2.2.1.2.2
          apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
          · have htpc : t.pc = 7821 := hat.1
            have hl : t.regs 1616 = some (w32 (laneW L g)) := reg_of_dst hat.2.2.2.2.2.1.2.2
            rw [w6_execPath_next_setReg hat.2.2.2.1]
            pcc_corr [Paths6.path_entry_871, htpc, hl, w32, r32, i32, truncBits]
          · have hsr := hat.2.2.2.2.2.2
            refine ⟨rfl, hat.2.1, hat.2.2.1, rfl,
          startRegs_frame hat.2.2.2.2.1 (by over_fresh),
              roleLane_frame hat.2.2.2.2.2.1 (by over_fresh),
              reg_frame (pc := 7745) (r := 7277) hsr.1 (toRegsOver_of_fresh rfl),
              reg_frame (pc := 7768) (r := 685) hsr.2.1 (toRegsOver_of_fresh rfl),
              reg_frame (pc := 7780) (r := 7142) hsr.2.2.1 (toRegsOver_of_fresh rfl),
              reg_frame (pc := 7803) (r := 1618) hsr.2.2.2.1 (toRegsOver_of_fresh rfl),
              reg_frame (pc := 7807) (r := 1619) hsr.2.2.2.2.1 (toRegsOver_of_fresh rfl),
              reg_frame (pc := 7815) (r := 1621) hsr.2.2.2.2.2.1 (toRegsOver_of_fresh rfl),
              reg_frame (pc := 7809) (r := 7268) hsr.2.2.2.2.2.2.1 (toRegsOver_of_fresh rfl),
              reg_frame (pc := 7812) (r := 7273) hsr.2.2.2.2.2.2.2.1
                (toRegsOver_of_fresh rfl), ?_, ?_⟩
            · rw [dstRegAt_mem (r := 697) (by decide)]
              simp [scmpi, laneW, r32, i32,
                truncBits, corr_mod32_mod64_lit, PTX.compare]
            · rw [dstRegAt_mem (r := 7269) (by decide)]
              simp [w32]
        · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
            Control.D.scheduler, Control.V.scheduler, he, hrb, word32, hbw])
      | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
          Control.D.scheduler, Control.V.scheduler, he, hrb, word32])
  | second =>
    refine stepAtL_of_post Shard6.code_load_98 rfl rfl ?_
    intro t e u hat hi hf
    dsimp only [Shard6.instr_load_98] at hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    have haddr : t.regs 9531 = some (addrU p.cuQBase (laneW L g)) :=
      reg_of_dst hat.2.2.2.2.2.2.2.2.2.2
    obtain ⟨_, bs, he, hcont⟩ := w6_fires_load32_cont hf hat.2.1 hat.2.2.1 haddr
    cases hrb : rebuild 3 bs with
    | error f =>
      rw [hrb] at hcont
      exact PostL.fault (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, he, hrb]) (by rw [hcont])
    | ok val =>
      rw [hrb] at hcont; subst hcont
      cases val with
      | bits bw x =>
        by_cases hbw : bw = 32
        · subst hbw
          refine PostL.here
            (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
              Control.V.scheduler, he, hrb, word32, Control.erase]; rfl) ?_ (.inl rfl)
          have hsr := hat.2.2.2.2.2.2
          refine ⟨by simp [PTX.next, setReg, hat.1, Site.pc],
            hat.2.1, hat.2.2.1, hat.2.2.2.1,
            startRegs_frame hat.2.2.2.2.1
              (fun r hr => setReg_regs_ne (by fin_cases hr <;> decide)),
            roleLane_frame hat.2.2.2.2.2.1
              (fun r hr => setReg_regs_ne (by fin_cases hr <;> decide)),
            reg_frame (pc := 7768) (r := 685) hsr.1 (w6_nsr (by decide)),
            reg_frame (pc := 7803) (r := 1618) hsr.2.1 (w6_nsr (by decide)),
            reg_frame (pc := 7948) (r := 7131) hsr.2.2.1 (w6_nsr (by decide)),
            reg_frame (pc := 9083) (r := 7153) hsr.2.2.2.1 (w6_nsr (by decide)),
            by rw [dstRegAt_mem (r := 7279) (by decide)]; simp [PTX.next, setReg, w32]⟩
        · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
            Control.D.scheduler, Control.V.scheduler, he, hrb, word32, hbw])
      | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
          Control.D.scheduler, Control.V.scheduler, he, hrb, word32])
  | loop2 =>
    refine stepAtL_of_post Shard6.code_load_99 rfl rfl ?_
    intro t e u hat hi hf
    dsimp only [Shard6.instr_load_99] at hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    have haddr : t.regs 9533 = some (addrS p.cuQBase (reqOf L g v.sc.grp)) :=
      reg_of_dst hat.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨_, bs, he, hcont⟩ := w6_fires_load32_cont hf hat.2.1 hat.2.2.1 haddr
    cases hrb : rebuild 3 bs with
    | error f =>
      rw [hrb] at hcont
      exact PostL.fault (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, he, hrb]) (by rw [hcont])
    | ok val =>
      rw [hrb] at hcont; subst hcont
      cases val with
      | bits bw x =>
        by_cases hbw : bw = 32
        · subst hbw
          refine PostL.lands (path := Paths6.path_entry_1075)
            (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
              Control.V.scheduler, he, hrb, word32, Control.erase]; rfl)
            Paths6.path_entry_1075_ok ?_
          apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
          · have htpc : t.pc = 9144 := hat.1
            have hl : t.regs 1616 = some (w32 (laneW L g)) := reg_of_dst hat.2.2.2.2.2.1.2.2
            rw [w6_execPath_next_setReg hat.2.2.2.1]
            pcc_corr [Paths6.path_entry_1075, htpc, hl, w32, r32, i32, truncBits]
          · have hsr := hat.2.2.2.2.2.2
            refine ⟨rfl, hat.2.1, hat.2.2.1, rfl,
          startRegs_frame hat.2.2.2.2.1 (by over_fresh),
              roleLane_frame hat.2.2.2.2.2.1 (by over_fresh),
              reg_frame (pc := 7803) (r := 1618) hsr.1 (toRegsOver_of_fresh rfl),
              reg_frame (pc := 7948) (r := 7131) hsr.2.1 (toRegsOver_of_fresh rfl),
              reg_frame (pc := 9083) (r := 7153) hsr.2.2.1 (toRegsOver_of_fresh rfl),
              reg_frame (pc := 9104) (r := 7143) hsr.2.2.2.1 (toRegsOver_of_fresh rfl),
              reg_frame (pc := 9130) (r := 1658) hsr.2.2.2.2.1 (toRegsOver_of_fresh rfl),
              reg_frame (pc := 9138) (r := 1660) hsr.2.2.2.2.2.1 (toRegsOver_of_fresh rfl),
              reg_frame (pc := 9132) (r := 7280) hsr.2.2.2.2.2.2.1 (toRegsOver_of_fresh rfl),
              reg_frame (pc := 9135) (r := 7285) hsr.2.2.2.2.2.2.2.1
                (toRegsOver_of_fresh rfl), ?_, ?_⟩
            · rw [dstRegAt_mem (r := 756) (by decide)]
              simp [scmpi, laneW, r32, i32,
                truncBits, corr_mod32_mod64_lit, PTX.compare]
            · rw [dstRegAt_mem (r := 7281) (by decide)]
              simp [w32]
        · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
            Control.D.scheduler, Control.V.scheduler, he, hrb, word32, hbw])
      | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
          Control.D.scheduler, Control.V.scheduler, he, hrb, word32])

private theorem w6_mod (x : BitVec 64) :
    x.toNat % 4294967296 % 18446744073709551616 = (truncBits 32 x).toNat := by
  rw [truncBits_toNat]
  exact Nat.mod_eq_of_lt (by have := Nat.mod_lt x.toNat (show 4294967296 > 0 by decide); omega)

local macro "w6_look" : tactic => `(tactic| (
  dsimp only
  simp only [toRegsOver_cons_self, toRegsOver_cons_of_ne, Nat.reduceBEq, w6_mod]))

private theorem w6_vote_false {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.vote false, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  refine stepAtL_of_post Shard6.code_vote_8 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨pred, bal, rfl, rfl⟩ := fires_ballot_cont hb32 hf
  have htpc : t.pc = 7873 := hat.1
  have hsr := hat.2.2.2.2.2.2
  have hgx : t.regs 7273 = some (w32 v.sc.gx) := reg_of_dst hsr.2.2.2.2.2.1
  have hp19 := param19_eq hp
  have hp22 := param22_eq hp
  by_cases h0 : scmpi .eq .b (BitVec.setWidth 64 bal) 0 = true
  · refine PostL.lands (path := Paths6.path_entry_884 ++ Paths6.path_entry_887)
      (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
        Control.V.scheduler, D.ite, h0, Control.erase]; rfl)
      (Step.checkCodeTable_append Paths6.path_entry_884_ok Paths6.path_entry_887_ok) ?_
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · rw [w6_execPath_next_setReg hat.2.2.2.1]
      pcc_corr [Paths6.path_entry_884, Paths6.path_entry_887, htpc, hgx, hp19, hp22,
        popc, scmpi, w32, r32, i32, truncBits, h0, BitVec.ofNat_toNat]
    · refine ⟨rfl, hat.2.1, hat.2.2.1, rfl,
        startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hat.2.2.2.2.2.1 (by over_fresh),
        reg_frame (pc := 7768) (r := 685) hsr.1 (toRegsOver_of_fresh rfl),
        reg_frame (pc := 7780) (r := 7142) hsr.2.1 (toRegsOver_of_fresh rfl),
        reg_frame (pc := 7803) (r := 1618) hsr.2.2.1 (toRegsOver_of_fresh rfl),
        reg_frame (pc := 7870) (r := 1623) hsr.2.2.2.2.1 (toRegsOver_of_fresh rfl),
        reg_frame (pc := 7767) (r := 7270) hsr.2.2.2.2.2.2.1 (toRegsOver_of_fresh rfl),
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [dstRegAt_mem (r := 1624) (by decide)]
        w6_look
      · rw [dstRegAt_mem (r := 7277) (by decide)]
        w6_look
        refine (congrArg (fun z : BitVec 64 => some (Value.bits 32
          (BitVec.ofNat 64 (z.toNat % 4294967296)))) (BitVec.add_comm _ _)).trans ?_
        rfl
      · rw [dstRegAt_mem (r := 7275) (by decide)]
        simp [w32, i32, truncBits]
      · rw [dstRegAt_mem (r := 7152) (by decide)]
        simp [paramW, w32, truncBits]
      · rw [dstRegAt_mem (r := 7158) (by decide)]
        simp [paramW, w32, truncBits]
  · have h0' : scmpi .eq .b (BitVec.setWidth 64 bal) 0 = false := by
      cases h : scmpi .eq .b (BitVec.setWidth 64 bal) 0 <;> simp_all
    refine PostL.lands (path := Paths6.path_entry_884 ++ Paths6.path_entry_885)
      (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
        Control.V.scheduler, D.ite, h0', D.mk', Control.erase]; rfl)
      (Step.checkCodeTable_append Paths6.path_entry_884_ok Paths6.path_entry_885_ok) ?_
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · rw [w6_execPath_next_setReg hat.2.2.2.1]
      pcc_corr [Paths6.path_entry_884, Paths6.path_entry_885, htpc, hgx,
        popc, scmpi, w32, r32, i32, truncBits, h0', BitVec.ofNat_toNat]
    · refine ⟨rfl, rfl, rfl, rfl,
        startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hat.2.2.2.2.2.1 (by over_fresh),
        reg_frame (pc := 7768) (r := 685) hsr.1 (toRegsOver_of_fresh rfl),
        reg_frame (pc := 7780) (r := 7142) hsr.2.1 (toRegsOver_of_fresh rfl),
        reg_frame (pc := 7803) (r := 1618) hsr.2.2.1 (toRegsOver_of_fresh rfl),
        reg_frame (pc := 7870) (r := 1623) hsr.2.2.2.2.1 (toRegsOver_of_fresh rfl),
        reg_frame (pc := 7767) (r := 7270) hsr.2.2.2.2.2.2.1 (toRegsOver_of_fresh rfl),
        reg_frame (pc := 7800) (r := 7271) hsr.2.2.2.2.2.2.2 (toRegsOver_of_fresh rfl),
        ?_, ?_, ?_⟩
      · rw [dstRegAt_mem (r := 1624) (by decide)]
        w6_look
      · rw [dstRegAt_mem (r := 5914) (by decide)]
        w6_look
        rfl
      · rw [dstRegAt_mem (r := 7277) (by decide)]
        w6_look
        refine (congrArg (fun z : BitVec 64 => some (Value.bits 32
          (BitVec.ofNat 64 (z.toNat % 4294967296)))) (BitVec.add_comm _ _)).trans ?_
        rfl

private theorem w6_vote_true {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.vote true, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  refine stepAtL_of_post Shard6.code_vote_11 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨pred, bal, rfl, rfl⟩ := fires_ballot_cont hb32 hf
  have htpc : t.pc = 9194 := hat.1
  have hsr := hat.2.2.2.2.2.2
  by_cases h0 : scmpi .eq .b (BitVec.setWidth 64 bal) 0 = true
  · refine PostL.lands (path := Paths6.path_entry_1088)
      (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
        Control.V.scheduler, D.ite, h0, Control.erase]; rfl)
      Paths6.path_entry_1088_ok ?_
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · rw [w6_execPath_next_setReg hat.2.2.2.1]
      pcc_corr [Paths6.path_entry_1088, htpc, popc, scmpi, w32, r32, i32, truncBits, h0,
        BitVec.ofNat_toNat]
    · refine ⟨rfl, hat.2.1, hat.2.2.1, rfl,
        startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hat.2.2.2.2.2.1 (by over_fresh),
        reg_frame (pc := 7948) (r := 7131) hsr.2.1 (toRegsOver_of_fresh rfl),
        reg_frame (pc := 9092) (r := 7282) hsr.2.2.2.1 (toRegsOver_of_fresh rfl), ?_,
        reg_frame (pc := 9188) (r := 7287) hsr.2.2.2.2.2 (toRegsOver_of_fresh rfl)⟩
      rw [dstRegAt_mem (r := 1662) (by decide)]
      w6_look
  · have h0' : scmpi .eq .b (BitVec.setWidth 64 bal) 0 = false := by
      cases h : scmpi .eq .b (BitVec.setWidth 64 bal) 0 <;> simp_all
    refine PostL.lands (path := Paths6.path_entry_1088 ++ Paths6.path_entry_1089)
      (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
        Control.V.scheduler, D.ite, h0', D.mk', Control.erase]; rfl)
      (Step.checkCodeTable_append Paths6.path_entry_1088_ok Paths6.path_entry_1089_ok) ?_
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · rw [w6_execPath_next_setReg hat.2.2.2.1]
      pcc_corr [Paths6.path_entry_1088, Paths6.path_entry_1089, htpc,
        popc, scmpi, w32, r32, i32, truncBits, h0', BitVec.ofNat_toNat]
    · refine ⟨rfl, rfl, rfl, rfl,
        startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hat.2.2.2.2.2.1 (by over_fresh),
        reg_frame (pc := 7948) (r := 7131) hsr.2.1 (toRegsOver_of_fresh rfl),
        reg_frame (pc := 9092) (r := 7282) hsr.2.2.2.1 (toRegsOver_of_fresh rfl),
        reg_frame (pc := 9124) (r := 7283) hsr.2.2.2.2.1 (toRegsOver_of_fresh rfl), ?_, ?_,
        reg_frame (pc := 9188) (r := 7287) hsr.2.2.2.2.2 (toRegsOver_of_fresh rfl)⟩
      · rw [dstRegAt_mem (r := 1662) (by decide)]
        w6_look
      · rw [dstRegAt_mem (r := 7128) (by decide)]
        w6_look
        rfl

theorem stepAt_vote {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (late : Bool) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.vote late, v, k⟩ := by
  cases late
  · exact w6_vote_false hp v k
  · exact w6_vote_true hp v k

private theorem w10_nsr {t : TState} {d r : Nat} {v : Value} (h : r ≠ d) :
    (PTX.next (setReg t d v)).regs r = t.regs r := setReg_regs_ne h

private theorem w10_mask {L : Launch} {g : Nat} {t : TState} :
    readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := rfl

private theorem w10_execPath_next_setReg {L : Launch} {g r : Nat} {v : Value}
    {path : List (Nat × Instr)} {t : TState} (hf : t.fault = none) :
    execPath Assumptions.all L g path (PTX.next (setReg t r v)) =
      execPath Assumptions.all L g path
        ⟨t.pc + 1, toRegsOver [(r, v)] t.regs, t.cf, t.sub, t.acc, none⟩ := by
  congr 1; cases t; cases hf
  simp only [PTX.next, setReg, TState.mk.injEq, true_and, and_true]
  funext k; by_cases hk : k = r
  · subst hk; simp [toRegsOver_cons, Function.update]
  · simp [toRegsOver_cons, toRegsOver_nil, Function.update, hk, beq_false_of_ne hk]

private theorem w10_readBits_reg {L : Launch} {g r : Nat} {t : TState} {x : BitVec 64}
    (h : t.regs r = some (w32 x)) : ∃ bv, readBits L g t 32 (.reg r) = .ok bv :=
  ⟨_, by simp [readBits, readReg, h, bind, Except.bind, pure, Except.pure]; rfl⟩

private theorem w10_readValue {L : Launch} {g r : Nat} {t : TState} {x : BitVec 64}
    (h : t.regs r = some (w32 x)) : readValue L g t 32 (.reg r) = .ok (w32 x) := by
  simp [readValue, readReg, h, pure, Except.pure]

local macro "w10_fresh" : term =>
  `(toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide))

private theorem w10_pre_false {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.pre false, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hp19 := param19_eq hp
  have hp22 := param22_eq hp
  refine stepAtL_of_post Shard6.code_shfl_352 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨hpc0, hsub0, hacc0, hflt0, hst, hrl, h685, h7142, h1618, h1623, h7270, h7271,
    h1624, h5914, h7277⟩ := hat
  rw [dstRegAt_mem (r := 7142) (by decide)] at h7142
  rw [dstRegAt_mem (r := 7271) (by decide)] at h7271
  rw [dstRegAt_mem (r := 5914) (by decide)] at h5914
  obtain ⟨bv, hvb⟩ := w10_readBits_reg (L := L) (g := g) h5914
  obtain ⟨recv, ok, rfl, hu⟩ := site_shfl_idx (p := none) Shard6.code_shfl_352
    Shard6.code_shfl_352 w10_mask (by decide) hb32 (w10_readValue h7271) rfl hvb
    (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hpc : t.pc = 7880 := by simpa [Site.pc] using hpc0
      have hsub : t.sub = 0 := by simpa using hsub0
      refine PostL.lands (path := Paths6.path_entry_886 ++ Paths6.path_entry_887)
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, word32, Control.erase]; rfl)
        (Step.checkCodeTable_append Paths6.path_entry_886_ok Paths6.path_entry_887_ok) ?_
      dsimp only [Lands]
      rw [w10_execPath_next_setReg hflt0]
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · pcc_corr [Paths6.path_entry_886, Paths6.path_entry_887, hpc, hsub, hacc0, h7142,
          hp19, hp22, w32, r32, i32, truncBits]
      · refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by over_fresh),
          roleLane_frame hrl (by over_fresh), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact reg_frame (r := 685) h685 w10_fresh
        · rw [dstRegAt_mem (r := 7142) (by decide)]
          simpa [PTX.V5.Tactics.reduceToRegsOver] using h7142
        · exact reg_frame (r := 1618) h1618 w10_fresh
        · exact reg_frame (r := 1623) h1623 w10_fresh
        · exact reg_frame (r := 7270) h7270 w10_fresh
        · exact reg_frame (r := 1624) h1624 w10_fresh
        · exact reg_frame (r := 7277) h7277 w10_fresh
        · rw [dstRegAt_mem (r := 7275) (by decide)]
          simp [mul32, headsW, w32, r32, truncBits]
        · rw [dstRegAt_mem (r := 7152) (by decide)]
          simp [paramW, w32, truncBits]
        · rw [dstRegAt_mem (r := 7158) (by decide)]
          simp [paramW, w32, truncBits]
    · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, word32, hbw])
  | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
      Control.D.scheduler, Control.V.scheduler, word32])

private theorem w10_tiles_true {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.tiles true, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  refine stepAtL_of_post Shard6.code_shfl_369 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨hpc0, hsub0, hacc0, hflt0, hst, hrl, h7131, h7282, h1662, h7287⟩ := hat
  rw [dstRegAt_mem (r := 7282) (by decide)] at h7282
  rw [dstRegAt_mem (r := 1662) (by decide)] at h1662
  obtain ⟨bv, hvb⟩ := w10_readBits_reg (L := L) (g := g) h1662
  obtain ⟨recv, ok, rfl, hu⟩ := site_shfl_idx (p := none) Shard6.code_shfl_369
    Shard6.code_shfl_369 w10_mask (by decide) hb32 (w10_readValue h7282) rfl hvb
    (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      refine PostL.here
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, Control.erase]; rfl) ?_ (.inl rfl)
      exact ⟨by simp [PTX.next, setReg, hpc0, Site.pc], hsub0, hacc0, hflt0,
        startRegs_frame hst (fun r hr => setReg_regs_ne (by fin_cases hr <;> decide)),
        reg_frame (r := 7131) h7131 (w10_nsr (by decide)),
        (by rw [dstRegAt_mem (r := 7287) (by decide +kernel)] at h7287 ⊢
            rw [w10_nsr (by decide)]; exact h7287)⟩
    · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, hbw])
  | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
      Control.D.scheduler, Control.V.scheduler])

private abbrev w10_r27 (x : BitVec 64) : BitVec 64 :=
  let r19 := shl x 8
  let k := paramW 800
  sel (scmp .gt .s (shrs r19 3) k) (sel (scmp .gt .s (shrs r19 4) k)
    (sel (scmp .gt .s (shrs r19 5) k) (sel (scmp .gt .s (shrs r19 6) k) (i32 1) (i32 2))
      (i32 4)) (i32 8)) (i32 16)

private def w10_keep : List Nat :=
  kStart ++ kRoleLane ++ [685, 7142, 1618, 7277, 7152, 5916]

private theorem w10_st1 {L : Launch} {g : Nat} {t : TState} {x cta r126 pv heads : BitVec 64}
    (hpc : t.pc = 7885) (hsub : t.sub = 0) (hacc : t.acc = []) (hflt : t.fault = none)
    (h5916 : t.regs 5916 = some (w32 x)) (h1618 : t.regs 1618 = some (w32 cta))
    (h1623 : t.regs 1623 = some (w32 r126)) (h7275 : t.regs 7275 = some (w32 pv))
    (h7158 : t.regs 7158 = some (w32 (paramW 800)))
    (h7142 : t.regs 7142 = some (w32 heads)) :
    ∃ t1, execPath Assumptions.all L g (Paths6.path_entry_888.take 17) t = some t1 ∧
      t1.pc = 7902 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
      t1.regs 5918 = some (w32 (sub32 cta (add32 r126 pv))) ∧
      t1.regs 5928 = some (w32 (min32 (w10_r27 x) heads)) ∧
      t1.regs 5929 = some (w32 (mul32 (min32 (w10_r27 x) heads) x)) ∧
      ∀ r ∈ w10_keep, t1.regs r = t.regs r := by
  apply Exists.intro; constructor
  · rw [tstate_eta_none hflt]
    pcc_corr [Paths6.path_entry_888, hpc, hsub, hacc, h5916, h1618, h1623, h7275, h7158, h7142,
      w32, r32, i32, truncBits]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, by over_fresh⟩
    · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
    · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
    · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl

private abbrev w10_fd (n d q : BitVec 64) : BitVec 64 :=
  add32 q (sel (scmp .ne .b n (mul32 d q) && scmpi .lt .s (xor32 d n) 0) (i32 (-1)) (i32 0))

private theorem w10_st2 {L : Launch} {g : Nat} {t : TState} {n1 d1 r28 q heads : BitVec 64}
    (hpc : t.pc = 7903) (hsub : t.sub = 0) (hacc : t.acc = []) (hflt : t.fault = none)
    (h5918 : t.regs 5918 = some (w32 n1)) (h5929 : t.regs 5929 = some (w32 d1))
    (h5928 : t.regs 5928 = some (w32 r28)) (h5930 : t.regs 5930 = some (w32 q))
    (h7142 : t.regs 7142 = some (w32 heads)) :
    ∃ t1, execPath Assumptions.all L g ((Paths6.path_entry_888.drop 18).take 14) t = some t1 ∧
      t1.pc = 7917 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
      t1.regs 5936 = some (w32 (sub32 n1 (mul32 (w10_fd n1 d1 q) d1))) ∧
      t1.regs 5937 = some (w32 (mul32 (w10_fd n1 d1 q) r28)) ∧
      t1.regs 5940 = some (w32 (sel (scmp .gt .s (add32 (mul32 (w10_fd n1 d1 q) r28) r28) heads)
        (sub32 heads (mul32 (w10_fd n1 d1 q) r28)) r28)) ∧
      ∀ r ∈ w10_keep, t1.regs r = t.regs r := by
  apply Exists.intro; constructor
  · rw [tstate_eta_none hflt]
    pcc_corr [Paths6.path_entry_888, hpc, hsub, hacc, h5918, h5929, h5928, h5930, h7142,
      w32, r32, i32, truncBits]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, by over_fresh⟩
    · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
    · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
    · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl

private theorem w10_st3 {L : Launch} {g : Nat} {t : TState}
    {x n2 d2 r37 q ch ba : BitVec 64}
    (hpc : t.pc = 7918) (hsub : t.sub = 0) (hacc : t.acc = []) (hflt : t.fault = none)
    (h5916 : t.regs 5916 = some (w32 x))
    (h5936 : t.regs 5936 = some (w32 n2)) (h5940 : t.regs 5940 = some (w32 d2))
    (h5937 : t.regs 5937 = some (w32 r37)) (h5941 : t.regs 5941 = some (w32 q))
    (h7277 : t.regs 7277 = some (w32 ch)) (h7152 : t.regs 7152 = some (w32 ba)) :
    ∃ t1, execPath Assumptions.all L g (Paths6.path_entry_888.drop 33) t = some t1 ∧
      t1.pc = 7932 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
      t1.regs 7276 = some (w32 (add32 x (not32 (w10_fd n2 d2 q)))) ∧
      t1.regs 9605 = some (.bits 64 (truncBits 64 (cvtIntBits false .s 64 .s 32
        (truncBits 32 (sub32 (add32 n2 r37) (mul32 (w10_fd n2 d2 q) d2)))))) ∧
      t1.regs 784 = some (.pred (scmp .lt .s ch ba)) ∧
      ∀ r ∈ w10_keep, t1.regs r = t.regs r := by
  apply Exists.intro; constructor
  · rw [tstate_eta_none hflt]
    pcc_corr [Paths6.path_entry_888, hpc, hsub, hacc, h5916, h5936, h5940, h5937, h5941,
      h7277, h7152, w32, r32, i32, truncBits]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, by over_fresh⟩
    · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
    · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
    · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl

private def w10_keep2 : List Nat := kStart ++ kRoleLane ++ [685, 1618, 7276, 9605]

private theorem w10_st4_lt {p : Params} {L : Launch} {g : Nat} {t : TState} {ch ba : BitVec 64}
    (hpc : t.pc = 7932) (hsub : t.sub = 0) (hacc : t.acc = []) (hflt : t.fault = none)
    (h1062 : t.regs 1062 = some (b32 (g % L.block / 32)))
    (h2535 : t.regs 2535 = some (b32 L.sharedBase))
    (h7502 : t.regs 7502 = some (b64 p.cuQBase))
    (h1612 : t.regs 1612 = some (w32 (tidW L g))) (h1613 : t.regs 1613 = some (w32 (rowW L g)))
    (h7277 : t.regs 7277 = some (w32 ch))
    (h784 : t.regs 784 = some (.pred (scmp .lt .s ch ba))) (hlt : scmp .lt .s ch ba = true) :
    ∃ t1, execPath Assumptions.all L g (Paths6.path_entry_889 ++ Paths6.path_entry_890) t =
        some t1 ∧
      t1.pc = 7955 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
      t1.regs 7131 = some (sbi L 232) ∧ t1.regs 1625 = some (w32 (nb0W L g)) ∧
      t1.regs 1626 = some (w32 (nb1W L g)) ∧ t1.regs 1627 = some (w32 (statW L g)) ∧
      t1.regs 1628 = some (sbi L 200) ∧ t1.regs 1629 = some (w32 (tm0 L g)) ∧
      t1.regs 1630 = some (w32 (stg0 L g)) ∧ t1.regs 1631 = some (w32 (stg1 L g)) ∧
      t1.regs 1632 = some (w32 (andi (tidW L g) 1)) ∧ t1.regs 1633 = some (w32 (tm1 L g)) ∧
      t1.regs 8991 = some (wideS ch) ∧ t1.regs 8992 = some (addrS p.cuQBase ch) ∧
      ∀ r ∈ w10_keep2, t1.regs r = t.regs r := by
  apply Exists.intro; constructor
  · rw [tstate_eta_none hflt]
    pcc_corr [Paths6.path_entry_889, Paths6.path_entry_890, hpc, hsub, hacc, h1062, h2535,
      h7502, h1612, h1613, h7277, h784, hlt, b32, b64, w32, r32, i32, truncBits]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by over_fresh⟩
    on_goal 12 => simp [addrS, truncBits]
    all_goals simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl

private theorem w10_st4_ge {L : Launch} {g : Nat} {t : TState} {ch ba : BitVec 64}
    (hpc : t.pc = 7932) (hsub : t.sub = 0) (hacc : t.acc = []) (hflt : t.fault = none)
    (h1062 : t.regs 1062 = some (b32 (g % L.block / 32)))
    (h2535 : t.regs 2535 = some (b32 L.sharedBase))
    (h1612 : t.regs 1612 = some (w32 (tidW L g))) (h1613 : t.regs 1613 = some (w32 (rowW L g)))
    (h784 : t.regs 784 = some (.pred (scmp .lt .s ch ba))) (hlt : scmp .lt .s ch ba = false) :
    ∃ t1, execPath Assumptions.all L g Paths6.path_entry_889 t = some t1 ∧
      t1.pc = 9201 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
      t1.regs 7131 = some (sbi L 232) ∧ t1.regs 7287 = some (w32 (i32 1)) ∧
      ∀ r ∈ kStart, t1.regs r = t.regs r := by
  apply Exists.intro; constructor
  · rw [tstate_eta_none hflt]
    pcc_corr [Paths6.path_entry_889, hpc, hsub, hacc, h1062, h2535, h1612, h1613, h784, hlt,
      b32, w32, r32, i32, truncBits]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, by over_fresh⟩
    all_goals simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl

private theorem w10_dst {t : TState} {pc r : Nat} {v : Value} (h : t.regs r = some v)
    (hr : (pc, r) ∈ dstTable := by decide) : t.regs (dstRegAt pc) = some v :=
  (dstRegAt_mem hr).symm ▸ h

private theorem w10_mem : ∀ r ∈ kStart ++ kRoleLane ++ [685, 1618, 7277, 7152],
    r ∈ w10_keep ∧ r ≠ 5916 ∧ r ≠ 5930 ∧ r ≠ 5941 := by decide

private theorem w10_mem2 : ∀ r ∈ kStart ++ kRoleLane ++ [685, 1618],
    r ∈ w10_keep2 ∧ r ∈ kStart ++ kRoleLane ++ [685, 1618, 7277, 7152] := by decide

private theorem w10_rb {L : Launch} {g r : Nat} {t : TState} {x : BitVec 64}
    (h : t.regs r = some (w32 x)) : readBits L g t 32 (.reg r) = .ok (r32 x) := by
  simp [readBits, readReg, h, w32, r32, bind, Except.bind, pure, Except.pure]

private theorem w10_tiles_false {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.tiles false, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  refine stepAtL_of_post Shard6.code_shfl_353 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨hpc0, hsub0, hacc0, hflt0, hst, hrl, h685, h7142, h1618, h1623, h7270, h1624,
    h7277, h7275, h7152, h7158⟩ := hat
  rw [dstRegAt_mem (r := 7142) (by decide)] at h7142
  rw [dstRegAt_mem (r := 1618) (by decide)] at h1618
  rw [dstRegAt_mem (r := 1623) (by decide)] at h1623
  rw [dstRegAt_mem (r := 7270) (by decide)] at h7270
  rw [dstRegAt_mem (r := 1624) (by decide)] at h1624
  rw [dstRegAt_mem (r := 7277) (by decide)] at h7277
  rw [dstRegAt_mem (r := 7275) (by decide)] at h7275
  rw [dstRegAt_mem (r := 7152) (by decide)] at h7152
  rw [dstRegAt_mem (r := 7158) (by decide)] at h7158
  obtain ⟨bv, hvb⟩ := w10_readBits_reg (L := L) (g := g) h1624
  obtain ⟨recv, ok, rfl, hu⟩ := site_shfl_idx (p := none) Shard6.code_shfl_353
    Shard6.code_shfl_353 w10_mask (by decide) hb32 (w10_readValue h7270) rfl hvb
    (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hpcu : (PTX.next (setReg t 5916 (w32 x))).pc = 7885 := by
        simp [PTX.next, setReg, hpc0, Site.pc]
      obtain ⟨t1, hx1, hpc1, hsub1, hacc1, hf1, h18_1, h28_1, h29_1, hfr1⟩ :=
        w10_st1 (L := L) (g := g) (x := x) hpcu hsub0 hacc0 hflt0 (by simp [PTX.next, setReg])
          ((w10_nsr (by decide)).trans h1618) ((w10_nsr (by decide)).trans h1623)
          ((w10_nsr (by decide)).trans h7275) ((w10_nsr (by decide)).trans h7158)
          ((w10_nsr (by decide)).trans h7142)
      cases hd1 : divOk (coords p L g { v.sc with nt := x }).n1
          (coords p L g { v.sc with nt := x }).d1 with
      | false =>
        obtain ⟨f1, hf1'⟩ := intDiv_of_divOk_false hd1
        exact post_dead_div (by simp [Control.code, Control.succ, Correction.succ,
            Control.D.scheduler, Control.V.scheduler, afterTiles, hd1])
          (execPath_take_ok Paths6.path_entry_888_ok) hx1
          (code_of_checkCodeTable_getElem Paths6.path_entry_888_ok (i := 17) (by decide))
          hpc1 hf1 (by decide) (w10_rb h18_1) (w10_rb h29_1) hf1'
      | true =>
        obtain ⟨q1, hq1, hq1'⟩ := intDiv_of_divOk_true hd1
        have hdiv1 : execPath Assumptions.all L g [Paths6.path_entry_888[17]] t1 =
            some (PTX.next (setReg t1 5930 (w32 (sdiv (coords p L g { v.sc with nt := x }).n1
              (coords p L g { v.sc with nt := x }).d1)))) := by
          have h17 : Paths6.path_entry_888[17] = (7902, ⟨none, .int ⟨.div, .int .s 32, false,
              [some 5930], [.reg 5918, .reg 5929]⟩⟩) := rfl
          rw [h17, execPath_all_eq_nil (by decide)]
          simp only [execPath, hpc1, ↓reduceIte]
          rw [execInstr_div_s32_ok hf1 rfl (w10_rb h18_1) (w10_rb h29_1) hq1, hq1']
          rfl
        have hpcu1 : (PTX.next (setReg t1 5930 (w32 (sdiv (coords p L g
            { v.sc with nt := x }).n1 (coords p L g { v.sc with nt := x }).d1)))).pc = 7903 := by
          simp [PTX.next, setReg, hpc1]
        obtain ⟨t2, hx2, hpc2, hsub2, hacc2, hf2, h36_2, h37_2, h40_2, hfr2⟩ :=
          w10_st2 (L := L) (g := g) hpcu1 hsub1 hacc1 hf1 ((w10_nsr (by decide)).trans h18_1)
            ((w10_nsr (by decide)).trans h29_1) ((w10_nsr (by decide)).trans h28_1)
            (by simp only [PTX.next, setReg, Function.update_self]; rfl)
            ((w10_nsr (by decide)).trans ((hfr1 7142 (by decide)).trans
              ((w10_nsr (by decide)).trans h7142)))
        have hx12 : execPath Assumptions.all L g (Paths6.path_entry_888.take 32)
            (PTX.next (setReg t 5916 (w32 x))) = some t2 := by
          have hsp : Paths6.path_entry_888.take 32 = Paths6.path_entry_888.take 17 ++
              [Paths6.path_entry_888[17]] ++ (Paths6.path_entry_888.drop 18).take 14 := by rfl
          rw [hsp, execPath_append, execPath_append, hx1, Option.bind_some, hdiv1,
            Option.bind_some, hx2]
        cases hd2 : divOk (coords p L g { v.sc with nt := x }).n2
            (coords p L g { v.sc with nt := x }).d2 with
        | false =>
          obtain ⟨f2, hf2'⟩ := intDiv_of_divOk_false hd2
          exact post_dead_div (by simp [Control.code, Control.succ, Correction.succ,
              Control.D.scheduler, Control.V.scheduler, afterTiles, hd1, hd2])
            (execPath_take_ok Paths6.path_entry_888_ok) hx12
            (code_of_checkCodeTable_getElem Paths6.path_entry_888_ok (i := 32) (by decide))
            hpc2 hf2 (by decide) (w10_rb h36_2) (w10_rb h40_2) hf2'
        | true =>
          obtain ⟨q2, hq2, hq2'⟩ := intDiv_of_divOk_true hd2
          have hdiv2 : execPath Assumptions.all L g [Paths6.path_entry_888[32]] t2 =
              some (PTX.next (setReg t2 5941 (w32 (sdiv (coords p L g { v.sc with nt := x }).n2
                (coords p L g { v.sc with nt := x }).d2)))) := by
            have h32 : Paths6.path_entry_888[32] = (7917, ⟨none, .int ⟨.div, .int .s 32, false,
                [some 5941], [.reg 5936, .reg 5940]⟩⟩) := rfl
            rw [h32, execPath_all_eq_nil (by decide)]
            simp only [execPath, hpc2, ↓reduceIte]
            rw [execInstr_div_s32_ok hf2 rfl (w10_rb h36_2) (w10_rb h40_2) hq2, hq2']
            rfl
          have hpcu2 : (PTX.next (setReg t2 5941 (w32 (sdiv (coords p L g
              { v.sc with nt := x }).n2 (coords p L g { v.sc with nt := x }).d2)))).pc =
                7918 := by
            simp [PTX.next, setReg, hpc2]
          have hk2 : ∀ r ∈ w10_keep, r ≠ 5930 → r ≠ 5941 →
              (PTX.next (setReg t2 5941 (w32 (sdiv (coords p L g { v.sc with nt := x }).n2
                (coords p L g { v.sc with nt := x }).d2)))).regs r =
              (PTX.next (setReg t 5916 (w32 x))).regs r := fun r hr h1 h2 =>
            (w10_nsr h2).trans ((hfr2 r hr).trans ((w10_nsr h1).trans (hfr1 r hr)))
          obtain ⟨t3, hx3, hpc3, hsub3, hacc3, hf3, h7276_3, h9605_3, h784_3, hfr3⟩ :=
            w10_st3 (L := L) (g := g) (x := x) hpcu2 hsub2 hacc2 hf2
              ((hk2 5916 (by decide) (by decide) (by decide)).trans
                (by simp only [PTX.next, setReg, Function.update_self]))
              ((w10_nsr (by decide)).trans h36_2) ((w10_nsr (by decide)).trans h40_2)
              ((w10_nsr (by decide)).trans h37_2)
              (by simp only [PTX.next, setReg, Function.update_self]; rfl)
              ((hk2 7277 (by decide) (by decide) (by decide)).trans
                ((w10_nsr (by decide)).trans h7277))
              ((hk2 7152 (by decide) (by decide) (by decide)).trans
                ((w10_nsr (by decide)).trans h7152))
          have hT : ∀ r ∈ kStart ++ kRoleLane ++ [685, 1618, 7277, 7152],
              t3.regs r = t.regs r := fun r hr =>
            have ⟨hk, h1, h2, h3⟩ := w10_mem r hr
            (hfr3 r hk).trans ((hk2 r hk h2 h3).trans (w10_nsr h1))
          have hx888 : execPath Assumptions.all L g Paths6.path_entry_888
              (PTX.next (setReg t 5916 (w32 x))) = some t3 := by
            have hsp : Paths6.path_entry_888 = Paths6.path_entry_888.take 32 ++
                [Paths6.path_entry_888[32]] ++ Paths6.path_entry_888.drop 33 := by rfl
            rw [hsp, execPath_append, execPath_append, hx12, Option.bind_some, hdiv2,
              Option.bind_some, hx3]
          have h1062 : t3.regs 1062 = some (b32 (g % L.block / 32)) :=
            (hT 1062 (by decide)).trans (rStart_eq.1 ▸ hst.1)
          have h2535 : t3.regs 2535 = some (b32 L.sharedBase) :=
            (hT 2535 (by decide)).trans (rStart_eq.2.2.2.1 ▸ hst.2.2.2.1)
          have h1612 : t3.regs 1612 = some (w32 (tidW L g)) :=
            (hT 1612 (by decide)).trans (reg_of_dst hrl.1.1)
          have h1613 : t3.regs 1613 = some (w32 (rowW L g)) :=
            (hT 1613 (by decide)).trans (reg_of_dst hrl.1.2.1)
          cases hlt : scmp .lt .s (chosen v.sc) (paramW p.batch) with
          | true =>
            have h7502 : t3.regs 7502 = some (b64 p.cuQBase) :=
              (hT 7502 (by decide)).trans
                (rStart_eq.2.2.2.2.2.2.2.2.1 ▸ hst.2.2.2.2.2.2.2.2.1)
            obtain ⟨t4, hx4, hpc4, hsub4, hacc4, hf4, h7131, h1625, h1626, h1627, h1628, h1629,
              h1630, h1631, h1632, h1633, h8991, h8992, hfr4⟩ :=
              w10_st4_lt (p := p) hpc3 hsub3 hacc3 hf3 h1062 h2535 h7502 h1612 h1613
                ((hT 7277 (by decide)).trans h7277) h784_3 hlt
            have hT4 : ∀ r ∈ kStart ++ kRoleLane ++ [685, 1618], t4.regs r = t.regs r :=
              fun r hr => have ⟨h1, h2⟩ := w10_mem2 r hr; (hfr4 r h1).trans (hT r h2)
            refine PostL.lands (path := Paths6.path_entry_888 ++ Paths6.path_entry_889 ++
                Paths6.path_entry_890)
              (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
                Control.V.scheduler, afterTiles, hd1, hd2, hlt, D.ite, Control.erase]; rfl)
              (Step.checkCodeTable_append (Step.checkCodeTable_append
                Paths6.path_entry_888_ok Paths6.path_entry_889_ok) Paths6.path_entry_890_ok)
              ⟨t4, ?_, ?_, .inl rfl⟩
            · rw [execPath_append, execPath_append, hx888, Option.bind_some, ← execPath_append]
              exact hx4
            · exact ⟨hpc4, hsub4, hacc4, hf4,
                startRegs_frame hst (fun r hr => hT4 r (List.mem_append_left _
                  (List.mem_append_left _ hr))),
                roleLane_frame hrl (fun r hr => hT4 r (List.mem_append_left _
                  (List.mem_append_right _ hr))),
                ⟨reg_frame (r := 685) h685 (hT4 685 (by decide)),
                 w10_dst ((hT4 1618 (by decide)).trans h1618),
                 w10_dst h7131, w10_dst h1625, w10_dst h1626, w10_dst h1627, w10_dst h1628,
                 w10_dst h1629, w10_dst h1630, w10_dst h1631, w10_dst h1632, w10_dst h1633,
                 w10_dst ((hfr4 7276 (by decide)).trans h7276_3),
                 w10_dst ((hfr4 9605 (by decide)).trans h9605_3)⟩,
                w10_dst h8991, w10_dst h8992⟩
          | false =>
            obtain ⟨t4, hx4, hpc4, hsub4, hacc4, hf4, h7131, h7287, hfr4⟩ :=
              w10_st4_ge hpc3 hsub3 hacc3 hf3 h1062 h2535 h1612 h1613 h784_3 hlt
            refine PostL.lands (path := Paths6.path_entry_888 ++ Paths6.path_entry_889)
              (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
                Control.V.scheduler, afterTiles, hd1, hd2, hlt, D.ite, Control.erase]; rfl)
              (Step.checkCodeTable_append Paths6.path_entry_888_ok Paths6.path_entry_889_ok)
              ⟨t4, ?_, ?_, .inl rfl⟩
            · rw [execPath_append, hx888, Option.bind_some]
              exact hx4
            · exact ⟨hpc4, hsub4, hacc4, hf4,
                startRegs_frame hst (fun r hr => (hfr4 r hr).trans (hT r (List.mem_append_left _
                  (List.mem_append_left _ hr)))),
                w10_dst h7131, w10_dst h7287⟩
    · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, hbw])
  | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
      Control.D.scheduler, Control.V.scheduler])

private theorem w10_pre_true_post {p : Params} {L : Launch} {g : Nat} {v : V} {t u : TState}
    {e : Event} (hb32 : L.block % 32 = 0)
    (hpc0 : t.pc = Site.pc (.pre true)) (hsub0 : t.sub = 0) (hacc0 : t.acc = [])
    (hflt0 : t.fault = none) (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (h7131 : t.regs (dstRegAt 7948) = some (sbi L 232))
    (h7282 : t.regs (dstRegAt 9092) = some (w32 v.sc.tl))
    (h7283 : t.regs (dstRegAt 9124) = some (w32 (prefixD L g v.sc)))
    (h1662 : t.regs (dstRegAt 9195) = some (w32 (popc v.sc.bal)))
    (h7128 : t.regs (dstRegAt 9198) = some (w32 (addi (popc v.sc.bal) (-1))))
    (h7287 : t.regs (dstRegAt 9188) = some (w32 (i32 0)))
    (hf : Fires (Site.pc (.pre true)) (eventTmpl Assumptions.all L g t Shard6.instr_shfl_368.op)
      e (some u)) :
    PostL (Control.code p L g) ⟨.pre true, v, 0⟩ e u := by
  rw [dstRegAt_mem (r := 7283) (by decide)] at h7283
  rw [dstRegAt_mem (r := 7128) (by decide +kernel)] at h7128
  obtain ⟨bv, hvb⟩ := w10_readBits_reg (L := L) (g := g) h7128
  obtain ⟨recv, ok, rfl, hu⟩ := site_shfl_idx (p := none) Shard6.code_shfl_368
    Shard6.code_shfl_368 w10_mask (by decide) hb32 (w10_readValue h7283) rfl hvb
    (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      refine PostL.here
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, word32, Control.erase]; rfl) ?_ (.inl rfl)
      exact ⟨by simp [PTX.next, setReg, hpc0, Site.pc], hsub0, hacc0, hflt0,
        startRegs_frame hst (fun r hr => setReg_regs_ne (by fin_cases hr <;> decide)),
        roleLane_frame hrl (fun r hr => setReg_regs_ne (by fin_cases hr <;> decide)),
        reg_frame (r := 7131) h7131 (w10_nsr (by decide)),
        reg_frame (r := 7282) h7282 (w10_nsr (by decide)),
        reg_frame (r := 1662) h1662 (w10_nsr (by decide)) (by decide +kernel),
        reg_frame (r := 7287) h7287 (w10_nsr (by decide)) (by decide +kernel)⟩
    · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, word32, hbw])
  | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
      Control.D.scheduler, Control.V.scheduler, word32])

theorem stepAt_pre {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (late : Bool) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.pre late, v, k⟩ := by
  cases late with
  | false => exact w10_pre_false hp v k
  | true =>
    have hb32 : L.block % 32 = 0 := by rw [hp.block]
    refine stepAtL_of_post Shard6.code_shfl_368 rfl rfl ?_
    intro t e u hat hi hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain ⟨hpc0, hsub0, hacc0, hflt0, hst, hrl, h7131, h7282, h7283, h1662, h7128, h7287⟩ := hat
    exact w10_pre_true_post hb32 hpc0 hsub0 hacc0 hflt0 hst hrl h7131 h7282 h7283 h1662 h7128
      h7287 hf

private theorem corr_min_3_32 : min 3 32 = 3 := rfl
private theorem corr_min_4_32 : min 4 32 = 4 := rfl
private theorem corr_min_5_32 : min 5 32 = 5 := rfl
private theorem corr_min_6_32 : min 6 32 = 6 := rfl

theorem stepAt_tiles {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (late : Bool) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.tiles late, v, k⟩ := by
  cases late with
  | false => exact w10_tiles_false hp v k
  | true => exact w10_tiles_true hp v k

private theorem lParam17 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorp\
      trbf16gmemalign16o1i64div8_0_param_17" = some (BitVec.ofNat 64 p.heads) :=
  param17_eq hp

private theorem corr_min_31_32 : min 31 32 = 31 := rfl
private theorem corr_not_le_32_24 : ¬ (32 ≤ 24) := by decide
private theorem corr_not_ge_24_32 : ¬ (24 ≥ 32) := by decide


private theorem w7_down_first {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.down .first, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hp17 := param17_eq hp
  refine stepAtL_of_post Shard6.code_shfl_338 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨hpc0, hsub0, hacc0, hflt0, hst, hrl, hbatch0, hw0⟩ := hat
  rw [dstRegAt_mem (r := 7277) (by decide)] at hbatch0
  rw [dstRegAt_mem (r := 7267) (by decide)] at hw0
  have hlane0 : t.regs 1616 = some (w32 (laneW L g)) := reg_of_dst hrl.2.2
  have hva : readValue L g t 32 (.reg 7267) = .ok (w32 v.sc.w) := by
    simp [readValue, readReg, hw0, pure, Except.pure]
  obtain ⟨recv, ok, rfl, hu⟩ := site_shfl (p := none) Shard6.code_shfl_338 Shard6.code_shfl_338
    w7_readBits_mask32 (by decide) hb32 hva rfl (readBits_imm (n := 1) (by decide))
    (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hpc : t.pc = 7762 := by simpa [Site.pc] using hpc0
      have hsub : t.sub = 0 := by simpa using hsub0
      by_cases hsk : skipFirst p L g = true
      · refine PostL.lands (path := Paths6.path_entry_858 ++ Paths6.path_entry_860)
          (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
            Control.V.scheduler, word32, Control.erase]; rfl)
          (Step.checkCodeTable_append Paths6.path_entry_858_ok Paths6.path_entry_860_ok) ?_
        dsimp only [Lands]
        rw [w7_execPath_next_setReg hflt0]
        apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
        · pcc_corr [Paths6.path_entry_858, Paths6.path_entry_860, hpc, hsub, hacc0, hw0,
            hbatch0, hlane0, hp17, hsk, skipFirst, scmp, scmpi, laneW, b32, w32, r32, i32,
            truncBits]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by over_fresh),
            roleLane_frame hrl (by over_fresh), ?_, ?_, ?_, ?_, ?_⟩
          · rw [dstRegAt_mem (r := 7277) (by decide)]
            simpa [PTX.V5.Tactics.reduceToRegsOver] using hbatch0
          · rw [dstRegAt_mem (r := 685) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver, Option.some.injEq, Value.pred.injEq]
            simp_all [skipFirst, scmp, scmpi, PTX.compare, laneW, r32, i32, truncBits,
              BitVec.toNat_ofNat, Nat.reducePow,
              decide_eq_true_eq]
          · rw [dstRegAt_mem (r := 7142) (by decide)]
            simp [headsW, paramW, truncBits]
          · rw [dstRegAt_mem (r := 7270) (by decide)]
            simp [tlOf, hsk, sel, i32, truncBits]
          · simp only [PartialRegs, partialAt]
            rw [dstRegAt_mem (r := 7270) (by decide)]
            simp [tlOf, hsk, sel, i32, truncBits]
      · have hsk' : skipFirst p L g = false := by cases h : skipFirst p L g <;> simp_all
        let r := sub32 x v.sc.w
        let s0 := add32 r (shru (shrs r 31) 24)
        have h1 : ∃ t1, execPath Assumptions.all L g
            (Paths6.path_entry_858 ++ Paths6.path_entry_859.take 3)
            ⟨t.pc + 1, toRegsOver [(5869, w32 x)] t.regs, t.cf, t.sub, t.acc, none⟩ = some t1 ∧
            t1.pc = 7773 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
            (∀ r ∈ kStart ++ kRoleLane ++ [7277], t1.regs r = t.regs r) ∧
            t1.regs 685 = some (.pred false) ∧
            t1.regs 1617 = some (w32 r) ∧ t1.regs 5872 = some (w32 s0) := by
          apply Exists.intro; constructor
          · pcc_corr [Paths6.path_entry_858, Paths6.path_entry_859, hpc, hsub, hacc0, hw0,
              hbatch0, hlane0, hsk', skipFirst, scmp, scmpi, laneW, b32, w32, r32, i32,
              truncBits]
          · refine ⟨rfl, rfl, rfl, rfl, by over_fresh, ?_, ?_, ?_⟩
            · simp only [PTX.V5.Tactics.reduceToRegsOver, Option.some.injEq, Value.pred.injEq]
              simp_all [skipFirst, scmp, scmpi, PTX.compare, laneW, r32, i32, truncBits,
                BitVec.toNat_ofNat, Nat.reducePow, decide_eq_true_eq]
            · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
            · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
        obtain ⟨t1, hx1, hpc1, hflt1, hsub1, hacc1, hfr1, h685, hr1, hs1⟩ := h1
        refine PostL.lands (path := Paths6.path_entry_858 ++ Paths6.path_entry_859 ++
            Paths6.path_entry_860)
          (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
            Control.V.scheduler, word32]; rfl)
          (Step.checkCodeTable_append (Step.checkCodeTable_append Paths6.path_entry_858_ok
            Paths6.path_entry_859_ok) Paths6.path_entry_860_ok) ?_
        dsimp only [Lands]
        rw [w7_execPath_next_setReg hflt0]
        have hsp : Paths6.path_entry_858 ++ Paths6.path_entry_859 ++ Paths6.path_entry_860 =
            Paths6.path_entry_858 ++ Paths6.path_entry_859.take 3 ++
            (Paths6.path_entry_859.drop 3 ++ Paths6.path_entry_860) := by rfl
        rw [hsp, execPath_append, hx1, Option.bind_some]
        have hlane1 : t1.regs 1616 = some (w32 (laneW L g)) := (hfr1 1616 (by decide)).trans hlane0
        apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
        · pcc_corr [Paths6.path_entry_859, Paths6.path_entry_860, hpc1, hflt1, hsub1, hacc1,
            hr1, hs1, hp17, w32, r32, i32, truncBits]
        · refine ⟨rfl, rfl, rfl, rfl,
            startRegs_frame hst (fun r hr => (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
              (hfr1 r (by fin_cases hr <;> decide))),
            roleLane_frame hrl (fun r hr => (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
              (hfr1 r (by fin_cases hr <;> decide))), ?_, ?_, ?_, ?_, ?_⟩
          · rw [dstRegAt_mem (r := 7277) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            exact (hfr1 7277 (by decide)).trans hbatch0
          · rw [dstRegAt_mem (r := 685) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            rw [h685, hsk']
          · rw [dstRegAt_mem (r := 7142) (by decide)]
            simp [headsW, paramW, truncBits]
          · rw [dstRegAt_mem (r := 7270) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver, tlOf, hsk', sel]
            rfl
          · simp only [PartialRegs, partialAt]
            rw [dstRegAt_mem (r := 7270) (by decide)]
            show _ = some (w32 (tlOf p L g .first v.sc x))
            simp only [PTX.V5.Tactics.reduceToRegsOver, tlOf, hsk', sel]
            rfl
    · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, word32, hbw])
  | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
      Control.D.scheduler, Control.V.scheduler, word32])

private theorem w7_down_loop {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.down .loop, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  refine stepAtL_of_post Shard6.code_shfl_345 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨hpc0, hsub0, hacc0, hflt0, hst, hrl, hb, h685, hh, hcta, hcta1, hreq, hac, hmin, h697,
    hw⟩ := hat
  rw [dstRegAt_mem (r := 7277) (by decide)] at hb
  rw [dstRegAt_mem (r := 685) (by decide)] at h685
  rw [dstRegAt_mem (r := 7142) (by decide)] at hh
  rw [dstRegAt_mem (r := 1618) (by decide)] at hcta
  rw [dstRegAt_mem (r := 1619) (by decide)] at hcta1
  rw [dstRegAt_mem (r := 1621) (by decide)] at hreq
  rw [dstRegAt_mem (r := 7268) (by decide)] at hac
  rw [dstRegAt_mem (r := 7273) (by decide)] at hmin
  rw [dstRegAt_mem (r := 697) (by decide)] at h697
  rw [dstRegAt_mem (r := 7269) (by decide)] at hw
  have hlane0 : t.regs 1616 = some (w32 (laneW L g)) := reg_of_dst hrl.2.2
  have hva : readValue L g t 32 (.reg 7269) = .ok (w32 v.sc.w) := by
    simp [readValue, readReg, hw, pure, Except.pure]
  obtain ⟨recv, ok, rfl, hu⟩ := site_shfl (p := none) Shard6.code_shfl_345 Shard6.code_shfl_345
    w7_readBits_mask32 (by decide) hb32 hva rfl (readBits_imm (n := 1) (by decide))
    (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hpc : t.pc = 7823 := by simpa [Site.pc] using hpc0
      have hsub : t.sub = 0 := by simpa using hsub0
      by_cases hsk : skipLoop p L g false v.sc.grp = true
      · refine PostL.lands (path := Paths6.path_entry_872 ++ Paths6.path_entry_874)
          (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
            Control.V.scheduler, word32]; rfl)
          (Step.checkCodeTable_append Paths6.path_entry_872_ok Paths6.path_entry_874_ok) ?_
        dsimp only [Lands]
        rw [w7_execPath_next_setReg hflt0]
        apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
        · pcc_corr [Paths6.path_entry_872, Paths6.path_entry_874, hpc, hsub, hacc0, hw,
            hb, hlane0, h697, hreq, hsk, skipLoop, reqOf, batchOf, scmp, scmpi, laneW, b32, w32,
            r32, i32, addi, add32, truncBits]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by over_fresh),
            roleLane_frame hrl (by over_fresh), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [dstRegAt_mem (r := 7277) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hb
          · rw [dstRegAt_mem (r := 685) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact h685
          · rw [dstRegAt_mem (r := 7142) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hh
          · rw [dstRegAt_mem (r := 1618) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hcta
          · rw [dstRegAt_mem (r := 1619) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hcta1
          · rw [dstRegAt_mem (r := 7268) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hac
          · rw [dstRegAt_mem (r := 7273) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hmin
          · rw [dstRegAt_mem (r := 7270) (by decide)]
            show _ = some (w32 (tlOf p L g .loop v.sc x))
            simp only [PTX.V5.Tactics.reduceToRegsOver, tlOf, hsk, sel]
            rfl
          · simp only [LanePredRegs, Nat.reduceAdd]
            rw [dstRegAt_mem (r := 703) (by decide), dstRegAt_mem (r := 704) (by decide),
              dstRegAt_mem (r := 705) (by decide), dstRegAt_mem (r := 706) (by decide),
              dstRegAt_mem (r := 707) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
              (simp [scmpi, PTX.compare, laneW, i32, r32, truncBits]; try omega)
          · simp only [PartialRegs, partialAt]
            rw [dstRegAt_mem (r := 7270) (by decide)]
            show _ = some (w32 (tlOf p L g .loop v.sc x))
            simp only [PTX.V5.Tactics.reduceToRegsOver, tlOf, hsk, sel]
            rfl
      · have hsk' : skipLoop p L g false v.sc.grp = false := by
          cases h : skipLoop p L g false v.sc.grp <;> simp_all
        let r := sub32 x v.sc.w
        let s0 := add32 r (shru (shrs r 31) 24)
        have h1 : ∃ t1, execPath Assumptions.all L g
            (Paths6.path_entry_872 ++ Paths6.path_entry_873.take 3)
            ⟨t.pc + 1, toRegsOver [(5890, w32 x)] t.regs, t.cf, t.sub, t.acc, none⟩ = some t1 ∧
            t1.pc = 7832 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
            (∀ r ∈ kStart ++ kRoleLane ++ [7277, 685, 7142, 1618, 1619, 7268, 7273],
              t1.regs r = t.regs r) ∧
            t1.regs 1622 = some (w32 r) ∧ t1.regs 5893 = some (w32 s0) := by
          apply Exists.intro; constructor
          · pcc_corr [Paths6.path_entry_872, Paths6.path_entry_873, hpc, hsub, hacc0, hw,
              hb, hlane0, h697, hreq, hsk', skipLoop, reqOf, batchOf, scmp, scmpi, laneW, b32,
              w32, r32, i32, addi, add32, truncBits]
          · refine ⟨rfl, rfl, rfl, rfl, by over_fresh, ?_, ?_⟩
            · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
            · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
        obtain ⟨t1, hx1, hpc1, hflt1, hsub1, hacc1, hfr1, hr1, hs1⟩ := h1
        refine PostL.lands (path := Paths6.path_entry_872 ++ Paths6.path_entry_873 ++
            Paths6.path_entry_874)
          (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
            Control.V.scheduler, word32]; rfl)
          (Step.checkCodeTable_append (Step.checkCodeTable_append Paths6.path_entry_872_ok
            Paths6.path_entry_873_ok) Paths6.path_entry_874_ok) ?_
        dsimp only [Lands]
        rw [w7_execPath_next_setReg hflt0]
        have hsp : Paths6.path_entry_872 ++ Paths6.path_entry_873 ++ Paths6.path_entry_874 =
            Paths6.path_entry_872 ++ Paths6.path_entry_873.take 3 ++
            (Paths6.path_entry_873.drop 3 ++ Paths6.path_entry_874) := by rfl
        rw [hsp, execPath_append, hx1, Option.bind_some]
        have hlane1 : t1.regs 1616 = some (w32 (laneW L g)) :=
          (hfr1 1616 (by decide)).trans hlane0
        apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
        · pcc_corr [Paths6.path_entry_873, Paths6.path_entry_874, hpc1, hflt1, hsub1, hacc1,
            hr1, hs1, hlane1, w32, r32, i32, truncBits]
        · refine ⟨rfl, rfl, rfl, rfl,
            startRegs_frame hst (fun r hr => (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
              (hfr1 r (by fin_cases hr <;> decide))),
            roleLane_frame hrl (fun r hr => (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
              (hfr1 r (by fin_cases hr <;> decide))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [dstRegAt_mem (r := 7277) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact (hfr1 7277 (by decide)).trans hb
          · rw [dstRegAt_mem (r := 685) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact (hfr1 685 (by decide)).trans h685
          · rw [dstRegAt_mem (r := 7142) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact (hfr1 7142 (by decide)).trans hh
          · rw [dstRegAt_mem (r := 1618) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact (hfr1 1618 (by decide)).trans hcta
          · rw [dstRegAt_mem (r := 1619) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            exact (hfr1 1619 (by decide)).trans hcta1
          · rw [dstRegAt_mem (r := 7268) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact (hfr1 7268 (by decide)).trans hac
          · rw [dstRegAt_mem (r := 7273) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact (hfr1 7273 (by decide)).trans hmin
          · rw [dstRegAt_mem (r := 7270) (by decide)]
            show _ = some (w32 (tlOf p L g .loop v.sc x))
            simp only [PTX.V5.Tactics.reduceToRegsOver, tlOf, hsk', sel]
            rfl
          · simp only [LanePredRegs, Nat.reduceAdd]
            rw [dstRegAt_mem (r := 703) (by decide), dstRegAt_mem (r := 704) (by decide),
              dstRegAt_mem (r := 705) (by decide), dstRegAt_mem (r := 706) (by decide),
              dstRegAt_mem (r := 707) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
              (simp [scmpi, PTX.compare, laneW, i32, r32, truncBits]; try omega)
          · simp only [PartialRegs, partialAt]
            rw [dstRegAt_mem (r := 7270) (by decide)]
            show _ = some (w32 (tlOf p L g .loop v.sc x))
            simp only [PTX.V5.Tactics.reduceToRegsOver, tlOf, hsk', sel]
            rfl
    · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, word32, hbw])
  | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
      Control.D.scheduler, Control.V.scheduler, word32])

private theorem w7_down_second {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.down .second, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hp17 := param17_eq hp
  refine stepAtL_of_post Shard6.code_shfl_354 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨hpc0, hsub0, hacc0, hflt0, hst, hrl, h685, hcta, hsb, hbp, hw⟩ := hat
  rw [dstRegAt_mem (r := 685) (by decide)] at h685
  rw [dstRegAt_mem (r := 1618) (by decide)] at hcta
  rw [dstRegAt_mem (r := 7131) (by decide)] at hsb
  rw [dstRegAt_mem (r := 7153) (by decide)] at hbp
  rw [dstRegAt_mem (r := 7279) (by decide)] at hw
  have hlane0 : t.regs 1616 = some (w32 (laneW L g)) := reg_of_dst hrl.2.2
  have hva : readValue L g t 32 (.reg 7279) = .ok (w32 v.sc.w) := by
    simp [readValue, readReg, hw, pure, Except.pure]
  obtain ⟨recv, ok, rfl, hu⟩ := site_shfl (p := none) Shard6.code_shfl_354
    Shard6.code_shfl_354 w7_readBits_mask32 (by decide) hb32 hva rfl
    (readBits_imm (n := 1) (by decide)) (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hpc : t.pc = 9090 := by simpa [Site.pc] using hpc0
      have hsub : t.sub = 0 := by simpa using hsub0
      by_cases hsk : skipFirst p L g = true
      · refine PostL.lands (path := Paths6.path_entry_1062 ++ Paths6.path_entry_1064)
          (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
            Control.V.scheduler, word32]; rfl)
          (Step.checkCodeTable_append Paths6.path_entry_1062_ok Paths6.path_entry_1064_ok) ?_
        dsimp only [Lands]
        rw [w7_execPath_next_setReg hflt0]
        apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
        · pcc_corr [Paths6.path_entry_1062, Paths6.path_entry_1064, hpc, hsub, hacc0, hw,
            hlane0, h685, hsk, hp17, skipFirst, scmp, scmpi, laneW, b32, w32,
            r32, i32, addi, add32, truncBits]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by over_fresh),
            roleLane_frame hrl (by over_fresh), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [dstRegAt_mem (r := 1618) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hcta
          · rw [dstRegAt_mem (r := 7131) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hsb
          · rw [dstRegAt_mem (r := 7153) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hbp
          · rw [dstRegAt_mem (r := 7143) (by decide)]
            simp [headsW, paramW, truncBits]
          · rw [dstRegAt_mem (r := 7282) (by decide)]
            show _ = some (w32 (tlOf p L g .second v.sc x))
            simp only [PTX.V5.Tactics.reduceToRegsOver, tlOf, hsk, sel]
            rfl
          · simp only [LanePredRegs, Nat.reduceAdd]
            rw [dstRegAt_mem (r := 748) (by decide), dstRegAt_mem (r := 749) (by decide),
              dstRegAt_mem (r := 750) (by decide), dstRegAt_mem (r := 751) (by decide),
              dstRegAt_mem (r := 752) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
              (simp [scmpi, PTX.compare, laneW, i32, r32, truncBits]; try omega)
          · simp only [PartialRegs, partialAt]
            rw [dstRegAt_mem (r := 7282) (by decide)]
            show _ = some (w32 (tlOf p L g .second v.sc x))
            simp only [PTX.V5.Tactics.reduceToRegsOver, tlOf, hsk, sel]
            rfl
      · have hsk' : skipFirst p L g = false := by
          cases h : skipFirst p L g <;> simp_all
        let r := sub32 x v.sc.w
        let s0 := add32 r (shru (shrs r 31) 24)
        have h1 : ∃ t1, execPath Assumptions.all L g
            (Paths6.path_entry_1062 ++ Paths6.path_entry_1063.take 3)
            ⟨t.pc + 1, toRegsOver [(7082, w32 x)] t.regs, t.cf, t.sub, t.acc, none⟩ = some t1 ∧
            t1.pc = 9097 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
            (∀ r ∈ kStart ++ kRoleLane ++ [685, 1618, 7131, 7153],
              t1.regs r = t.regs r) ∧
            t1.regs 1657 = some (w32 r) ∧ t1.regs 7085 = some (w32 s0) := by
          apply Exists.intro; constructor
          · pcc_corr [Paths6.path_entry_1062, Paths6.path_entry_1063, hpc, hsub, hacc0, hw,
              hlane0, h685, hsk', skipFirst, scmp, scmpi, laneW, b32,
              w32, r32, i32, addi, add32, truncBits]
          · refine ⟨rfl, rfl, rfl, rfl, by over_fresh, ?_, ?_⟩
            · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
            · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
        obtain ⟨t1, hx1, hpc1, hflt1, hsub1, hacc1, hfr1, hr1, hs1⟩ := h1
        refine PostL.lands (path := Paths6.path_entry_1062 ++ Paths6.path_entry_1063 ++
            Paths6.path_entry_1064)
          (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
            Control.V.scheduler, word32]; rfl)
          (Step.checkCodeTable_append (Step.checkCodeTable_append Paths6.path_entry_1062_ok
            Paths6.path_entry_1063_ok) Paths6.path_entry_1064_ok) ?_
        dsimp only [Lands]
        rw [w7_execPath_next_setReg hflt0]
        have hsp : Paths6.path_entry_1062 ++ Paths6.path_entry_1063 ++ Paths6.path_entry_1064 =
            Paths6.path_entry_1062 ++ Paths6.path_entry_1063.take 3 ++
            (Paths6.path_entry_1063.drop 3 ++ Paths6.path_entry_1064) := by rfl
        rw [hsp, execPath_append, hx1, Option.bind_some]
        have hlane1 : t1.regs 1616 = some (w32 (laneW L g)) :=
          (hfr1 1616 (by decide)).trans hlane0
        apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
        · pcc_corr [Paths6.path_entry_1063, Paths6.path_entry_1064, hpc1, hflt1, hsub1, hacc1,
            hr1, hs1, hlane1, hp17, w32, r32, i32, truncBits]
        · refine ⟨rfl, rfl, rfl, rfl,
            startRegs_frame hst (fun r hr => (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
              (hfr1 r (by fin_cases hr <;> decide))),
            roleLane_frame hrl (fun r hr => (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
              (hfr1 r (by fin_cases hr <;> decide))), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [dstRegAt_mem (r := 1618) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            exact (hfr1 1618 (by decide)).trans hcta
          · rw [dstRegAt_mem (r := 7131) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            exact (hfr1 7131 (by decide)).trans hsb
          · rw [dstRegAt_mem (r := 7153) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            exact (hfr1 7153 (by decide)).trans hbp
          · rw [dstRegAt_mem (r := 7143) (by decide)]
            simp [headsW, paramW, truncBits]
          · rw [dstRegAt_mem (r := 7282) (by decide)]
            show _ = some (w32 (tlOf p L g .second v.sc x))
            simp only [PTX.V5.Tactics.reduceToRegsOver, tlOf, hsk', sel]
            rfl
          · simp only [LanePredRegs, Nat.reduceAdd]
            rw [dstRegAt_mem (r := 748) (by decide), dstRegAt_mem (r := 749) (by decide),
              dstRegAt_mem (r := 750) (by decide), dstRegAt_mem (r := 751) (by decide),
              dstRegAt_mem (r := 752) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
              (simp [scmpi, PTX.compare, laneW, i32, r32, truncBits]; try omega)
          · simp only [PartialRegs, partialAt]
            rw [dstRegAt_mem (r := 7282) (by decide)]
            show _ = some (w32 (tlOf p L g .second v.sc x))
            simp only [PTX.V5.Tactics.reduceToRegsOver, tlOf, hsk', sel]
            rfl
    · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, word32, hbw])
  | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
      Control.D.scheduler, Control.V.scheduler, word32])

private theorem w7_down_loop2 {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.down .loop2, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  refine stepAtL_of_post Shard6.code_shfl_361 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨hpc0, hsub0, hacc0, hflt0, hst, hrl, hcta, hsb, hbp, hh, hcta1, hreq, hac, hmin,
    h756, hw⟩ := hat
  rw [dstRegAt_mem (r := 1618) (by decide)] at hcta
  rw [dstRegAt_mem (r := 7131) (by decide)] at hsb
  rw [dstRegAt_mem (r := 7153) (by decide)] at hbp
  rw [dstRegAt_mem (r := 7143) (by decide)] at hh
  rw [dstRegAt_mem (r := 1658) (by decide)] at hcta1
  rw [dstRegAt_mem (r := 1660) (by decide)] at hreq
  rw [dstRegAt_mem (r := 7280) (by decide)] at hac
  rw [dstRegAt_mem (r := 7285) (by decide)] at hmin
  rw [dstRegAt_mem (r := 756) (by decide)] at h756
  rw [dstRegAt_mem (r := 7281) (by decide)] at hw
  have hlane0 : t.regs 1616 = some (w32 (laneW L g)) := reg_of_dst hrl.2.2
  have hva : readValue L g t 32 (.reg 7281) = .ok (w32 v.sc.w) := by
    simp [readValue, readReg, hw, pure, Except.pure]
  obtain ⟨recv, ok, rfl, hu⟩ := site_shfl (p := none) Shard6.code_shfl_361
    Shard6.code_shfl_361 w7_readBits_mask32 (by decide) hb32 hva rfl
    (readBits_imm (n := 1) (by decide)) (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hpc : t.pc = 9146 := by simpa [Site.pc] using hpc0
      have hsub : t.sub = 0 := by simpa using hsub0
      by_cases hsk : skipLoop p L g true v.sc.grp = true
      · refine PostL.lands (path := Paths6.path_entry_1076 ++ Paths6.path_entry_1078)
          (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
            Control.V.scheduler, word32]; rfl)
          (Step.checkCodeTable_append Paths6.path_entry_1076_ok Paths6.path_entry_1078_ok) ?_
        dsimp only [Lands]
        rw [w7_execPath_next_setReg hflt0]
        apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
        · pcc_corr [Paths6.path_entry_1076, Paths6.path_entry_1078, hpc, hsub, hacc0, hw,
            hlane0, hbp, hreq, h756, hsk, skipLoop, reqOf, batchOf, scmp, scmpi, laneW, b32, w32,
            r32, i32, addi, add32, truncBits]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by over_fresh),
            roleLane_frame hrl (by over_fresh), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [dstRegAt_mem (r := 1618) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hcta
          · rw [dstRegAt_mem (r := 7131) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hsb
          · rw [dstRegAt_mem (r := 7153) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hbp
          · rw [dstRegAt_mem (r := 7143) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hh
          · rw [dstRegAt_mem (r := 1658) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hcta1
          · rw [dstRegAt_mem (r := 7280) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hac
          · rw [dstRegAt_mem (r := 7285) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hmin
          · rw [dstRegAt_mem (r := 7282) (by decide)]
            show _ = some (w32 (tlOf p L g .loop2 v.sc x))
            simp only [PTX.V5.Tactics.reduceToRegsOver, tlOf, hsk, sel]
            rfl
          · simp only [LanePredRegs, Nat.reduceAdd]
            rw [dstRegAt_mem (r := 762) (by decide), dstRegAt_mem (r := 763) (by decide),
              dstRegAt_mem (r := 764) (by decide), dstRegAt_mem (r := 765) (by decide),
              dstRegAt_mem (r := 766) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
              (simp [scmpi, PTX.compare, laneW, i32, r32, truncBits]; try omega)
          · simp only [PartialRegs, partialAt]
            rw [dstRegAt_mem (r := 7282) (by decide)]
            show _ = some (w32 (tlOf p L g .loop2 v.sc x))
            simp only [PTX.V5.Tactics.reduceToRegsOver, tlOf, hsk, sel]
            rfl
      · have hsk' : skipLoop p L g true v.sc.grp = false := by
          cases h : skipLoop p L g true v.sc.grp <;> simp_all
        let r := sub32 x v.sc.w
        let s0 := add32 r (shru (shrs r 31) 24)
        have h1 : ∃ t1, execPath Assumptions.all L g
            (Paths6.path_entry_1076 ++ Paths6.path_entry_1077.take 3)
            ⟨t.pc + 1, toRegsOver [(7103, w32 x)] t.regs, t.cf, t.sub, t.acc, none⟩ = some t1 ∧
            t1.pc = 9155 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
            (∀ r ∈ kStart ++ kRoleLane ++ [1618, 7131, 7153, 7143, 1658, 7280, 7285],
              t1.regs r = t.regs r) ∧
            t1.regs 1661 = some (w32 r) ∧ t1.regs 7106 = some (w32 s0) := by
          apply Exists.intro; constructor
          · pcc_corr [Paths6.path_entry_1076, Paths6.path_entry_1077, hpc, hsub, hacc0, hw,
              hlane0, hbp, hreq, h756, hsk', skipLoop, reqOf, batchOf, scmp, scmpi, laneW, b32,
              w32, r32, i32, addi, add32, truncBits]
          · refine ⟨rfl, rfl, rfl, rfl, by over_fresh, ?_, ?_⟩
            · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
            · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
        obtain ⟨t1, hx1, hpc1, hflt1, hsub1, hacc1, hfr1, hr1, hs1⟩ := h1
        refine PostL.lands (path := Paths6.path_entry_1076 ++ Paths6.path_entry_1077 ++
            Paths6.path_entry_1078)
          (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
            Control.V.scheduler, word32]; rfl)
          (Step.checkCodeTable_append (Step.checkCodeTable_append Paths6.path_entry_1076_ok
            Paths6.path_entry_1077_ok) Paths6.path_entry_1078_ok) ?_
        dsimp only [Lands]
        rw [w7_execPath_next_setReg hflt0]
        have hsp : Paths6.path_entry_1076 ++ Paths6.path_entry_1077 ++ Paths6.path_entry_1078 =
            Paths6.path_entry_1076 ++ Paths6.path_entry_1077.take 3 ++
            (Paths6.path_entry_1077.drop 3 ++ Paths6.path_entry_1078) := by rfl
        rw [hsp, execPath_append, hx1, Option.bind_some]
        have hlane1 : t1.regs 1616 = some (w32 (laneW L g)) :=
          (hfr1 1616 (by decide)).trans hlane0
        apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
        · pcc_corr [Paths6.path_entry_1077, Paths6.path_entry_1078, hpc1, hflt1, hsub1, hacc1,
            hr1, hs1, hlane1, w32, r32, i32, truncBits]
        · refine ⟨rfl, rfl, rfl, rfl,
            startRegs_frame hst (fun r hr => (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
              (hfr1 r (by fin_cases hr <;> decide))),
            roleLane_frame hrl (fun r hr => (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
              (hfr1 r (by fin_cases hr <;> decide))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [dstRegAt_mem (r := 1618) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            exact (hfr1 1618 (by decide)).trans hcta
          · rw [dstRegAt_mem (r := 7131) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            exact (hfr1 7131 (by decide)).trans hsb
          · rw [dstRegAt_mem (r := 7153) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            exact (hfr1 7153 (by decide)).trans hbp
          · rw [dstRegAt_mem (r := 7143) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            exact (hfr1 7143 (by decide)).trans hh
          · rw [dstRegAt_mem (r := 1658) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            exact (hfr1 1658 (by decide)).trans hcta1
          · rw [dstRegAt_mem (r := 7280) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            exact (hfr1 7280 (by decide)).trans hac
          · rw [dstRegAt_mem (r := 7285) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            exact (hfr1 7285 (by decide)).trans hmin
          · rw [dstRegAt_mem (r := 7282) (by decide)]
            show _ = some (w32 (tlOf p L g .loop2 v.sc x))
            simp only [PTX.V5.Tactics.reduceToRegsOver, tlOf, hsk', sel]
            rfl
          · simp only [LanePredRegs, Nat.reduceAdd]
            rw [dstRegAt_mem (r := 762) (by decide), dstRegAt_mem (r := 763) (by decide),
              dstRegAt_mem (r := 764) (by decide), dstRegAt_mem (r := 765) (by decide),
              dstRegAt_mem (r := 766) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
              (simp [scmpi, PTX.compare, laneW, i32, r32, truncBits]; try omega)
          · simp only [PartialRegs, partialAt]
            rw [dstRegAt_mem (r := 7282) (by decide)]
            show _ = some (w32 (tlOf p L g .loop2 v.sc x))
            simp only [PTX.V5.Tactics.reduceToRegsOver, tlOf, hsk', sel]
            rfl
    · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, word32, hbw])
  | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
      Control.D.scheduler, Control.V.scheduler, word32])

theorem stepAt_down {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (sc : Epilogue.Scan) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.down sc, v, k⟩ := by
  cases sc with
  | first => exact w7_down_first hp v k
  | loop => exact w7_down_loop hp v k
  | second => exact w7_down_second hp v k
  | loop2 => exact w7_down_loop2 hp v k


end
end PTX.Kernels.TmlFa4Fwd.Proof.Correction.Control

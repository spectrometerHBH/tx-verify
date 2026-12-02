-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
public import Kernels.TmlFa4Fwd.Proof.Ref.Epilogue
import Kernels.TmlFa4Fwd.Assumptions.Transparency
import Kernels.TmlFa4Fwd.Proof.Cert.Shard2
import Kernels.TmlFa4Fwd.Proof.Cert.Paths2
import Kernels.TmlFa4Fwd.Proof.Cert.Shard3
import Kernels.TmlFa4Fwd.Proof.Cert.Paths3
import Kernels.TmlFa4Fwd.Proof.Cert.Paths5
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
import Kernels.TmlFa4Fwd.Proof.Cert.Regs
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.SiteStep.Mem
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tma
import Lemmas.V5.Step.Combinators
import Tactics.PccClose
import Mathlib.Tactic.FinCases

public section

/-! # Pure-PCC v5.3 epilogue thread refinement (`Ref/EpilogueV5.lean`)

Proves `shape` (`Ev` event shapes) and `stepAt` (all Epilogue sites) over `Cert.Shard2`,
`Cert.Paths2`, `Cert.Shard3`, `Cert.Paths3`, `Cert.Paths5`, `Cert.Shard6`, and `Cert.Regs`,
with zero `Lemmas/Flow` imports. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Epilogue
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Arith PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open Cert

noncomputable section
set_option maxRecDepth 32768

/-! ## 1. Assumption transparency and local path stepping -/

private theorem execLocalA_all_eq_nil {L : Launch} {g : Nat} {op : Op} {t : TState}
    (hpc : t.pc < 6059 ∨ 7307 < t.pc) (hop : Assumptions.coreOp op = true) :
    execLocalA Assumptions.all L g t op = execLocalA [] L g t op := by
  have hnot : t.pc ∉ Assumptions.swExp2Sites := by
    intro hmem
    have hbd : ∀ pc ∈ Assumptions.swExp2Sites, 6059 ≤ pc ∧ pc ≤ 7307 := by decide
    have := hbd t.pc hmem
    omega
  rw [Assumptions.execLocalA_all_eq_numeric, Assumptions.execLocalA_eq_nil hnot hop]

private theorem execInstr_all_eq_nil {L : Launch} {g : Nat} {ins : Instr} {t : TState}
    (hpc : t.pc < 6059 ∨ 7307 < t.pc) (hop : Assumptions.coreOp ins.op = true) :
    execInstr Assumptions.all L g ins t = execInstr [] L g ins t := by
  have hloc := execLocalA_all_eq_nil (L := L) (g := g) hpc hop
  cases ins with
  | mk gd op =>
    simp only [execInstr]
    cases t.fault <;> simp only []
    cases gd <;> simp only [hloc]

private theorem execPath_all_eq_nil {L : Launch} {g : Nat} :
    ∀ {path : List (Nat × Instr)} {t : TState},
    path.all (fun e => (e.1 < 6059 || 7307 < e.1) && Assumptions.coreOp e.2.op) = true →
    execPath Assumptions.all L g path t = execPath [] L g path t
  | [], _, _ => rfl
  | (pc, ins) :: rest, t, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hpc, hop⟩, hrest⟩ := h
    simp only [execPath]
    split_ifs with heq
    · rw [execInstr_all_eq_nil (heq ▸ hpc) hop]
      cases execInstr [] L g ins t with
      | none => rfl
      | some t' => exact execPath_all_eq_nil hrest
    · rfl

private theorem execInstr_selp_b32 {L : Launch} {g d p : Nat} {a b : Opnd} {t : TState}
    {c : Bool} {va vb : BitVec 64}
    (hf : t.fault = none)
    (hloc : (Op.int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩).isLocal = true)
    (hp : readReg t p = .ok (.pred c))
    (ha : readValue L g t 32 a = .ok (.bits 32 va))
    (hb : readValue L g t 32 b = .ok (.bits 32 vb)) :
    execInstr [] L g ⟨none, .int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩⟩ t =
      some (PTX.next (setReg t d (.bits 32 (if c = true then va else vb)))) := by
  apply execInstr_unguarded hf hloc
  rw [execLocalA_nil, execLocal_selp (by rfl)]
  simp only [execMove, hp, bind, Except.bind]
  cases c <;> simp [DType.width, ha, hb, Value.bytes, pure, Except.pure]

private theorem execInstr_selp_b32_mk {L : Launch} {g pc sub d p : Nat} {a b : Opnd}
    {m : List (Nat × Value)} {regs : Nat → Option Value} {cf : Option Bool} {acc : List Value}
    {c : Bool} {va vb : BitVec 64}
    (hloc : (Op.int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩).isLocal = true)
    (hp : readReg ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ p = .ok (.pred c))
    (ha : readValue L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 a = .ok (.bits 32 va))
    (hb : readValue L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 b = .ok (.bits 32 vb)) :
    execInstr [] L g ⟨none, .int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩⟩
      ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ =
      some ⟨pc + 1, toRegsOver (insReg d (.bits 32 (if c = true then va else vb)) m) regs,
        cf, sub, acc, none⟩ := by
  rw [execInstr_selp_b32 rfl hloc hp ha hb]
  simp only [PTX.next, setReg_mk_toRegsOver]

private theorem execPath_cons_selp {L : Launch} {g pc pc0 sub d p : Nat} {a b : Opnd}
    {rest : List (Nat × Instr)} {m : List (Nat × Value)} {regs : Nat → Option Value}
    {cf : Option Bool} {acc : List Value} {t' : TState} {c : Bool} {va vb : BitVec 64}
    (hpc : pc = pc0)
    (hloc : (Op.int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩).isLocal = true)
    (hp : readReg ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ p = .ok (.pred c))
    (ha : readValue L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 a = .ok (.bits 32 va))
    (hb : readValue L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 b = .ok (.bits 32 vb))
    (hrest : execPath [] L g rest
      ⟨pc + 1, toRegsOver (insReg d (.bits 32 (if c = true then va else vb)) m) regs,
        cf, sub, acc, none⟩ = some t') :
    execPath [] L g
      ((pc0, ⟨none, .int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩⟩) :: rest)
      ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ = some t' :=
  (execPath_cons_some hpc (execInstr_selp_b32_mk hloc hp ha hb)).trans hrest

private theorem ep_if_pos {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by split_ifs; rfl

private theorem ep_if_neg {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by split_ifs; rfl

private theorem ep_natCast_ne (a b : Nat) : ((a : Int) ≠ (b : Int)) ↔ (a ≠ b) :=
  not_congr Int.ofNat_inj

private theorem ep_mod32_mod64 (n : Nat) :
    n % 4294967296 % 18446744073709551616 = n % 4294967296 :=
  Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))

private theorem ep_trunc32_idem (x : BitVec 64) :
    truncBits 32 (truncBits 32 x) = truncBits 32 x := by
  simp [truncBits]

private theorem execPath_ite_true {A : List Assumption} {L : Launch} {g : Nat}
    {path : List (Nat × Instr)} {c : Prop} [Decidable c] {t1 t2 : TState} {r : Option TState}
    (hc : c) (h : execPath A L g path t1 = r) :
    execPath A L g path (if c then t1 else t2) = r := by
  rw [ep_if_pos hc]; exact h

private theorem execPath_ite_false {A : List Assumption} {L : Launch} {g : Nat}
    {path : List (Nat × Instr)} {c : Prop} [Decidable c] {t1 t2 : TState} {r : Option TState}
    (hc : ¬c) (h : execPath A L g path t2 = r) :
    execPath A L g path (if c then t1 else t2) = r := by
  rw [ep_if_neg hc]; exact h

private theorem ep_toSigned32_mod (n : Nat) :
    toSigned 32 (BitVec.ofNat 64 (n % 4294967296)) = toSigned 32 (BitVec.ofNat 64 n) := by
  simp only [toSigned, BitVec.toNat_ofNat, Nat.reducePow, ep_mod32_mod64]
  have h : n % 18446744073709551616 % 4294967296 = n % 4294967296 := by
    rw [Nat.mod_mod_of_dvd _ (by decide)]
  simp only [Nat.mod_mod, h]

private theorem ep_toSigned32_trunc (x : BitVec 64) :
    toSigned 32 (truncBits 32 x) = toSigned 32 x := by
  simp only [toSigned, truncBits, BitVec.toNat_ofNat, Nat.reducePow, ep_mod32_mod64, Nat.mod_mod]

private theorem execInstr_div_s32_ok {L : Launch} {g d : Nat} {a b : Opnd} {t : TState}
    {va vb : BitVec 64} {q : Int}
    (hf : t.fault = none)
    (hloc : (Op.int ⟨.div, .int .s 32, false, [some d], [a, b]⟩).isLocal = true)
    (ha : readBits L g t 32 a = .ok va) (hb : readBits L g t 32 b = .ok vb)
    (hd : intDiv .s 32 va vb = .ok q) :
    execInstr [] L g ⟨none, .int ⟨.div, .int .s 32, false, [some d], [a, b]⟩⟩ t =
      some (PTX.next (setReg t d (.bits 32 (intBits 32 q)))) := by
  apply execInstr_unguarded hf hloc
  rw [execLocalA_nil]
  simp [execLocal, Op.rule, IntInstr.rule, execInt, DType.intLanes?, DType.width,
    ha, hb, hd, bind, Except.bind, pure, Except.pure, intResult]

private theorem execPath_cons_div_s32_ok {L : Launch} {g pc pc0 sub d : Nat} {a b : Opnd}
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
  have hx := execInstr_div_s32_ok rfl hloc ha hb hd
  simp only [PTX.next, setReg_mk_toRegsOver] at hx
  exact (execPath_cons_some hpc hx).trans hrest

private theorem ep_not_le_32_24 : ¬(32 ≤ 24) := by decide
private theorem ep_not_ge_24_32 : ¬(24 ≥ 32) := by decide
private theorem ep_min_3_32 : min 3 32 = 3 := rfl
private theorem ep_min_4_32 : min 4 32 = 4 := rfl
private theorem ep_min_5_32 : min 5 32 = 5 := rfl
private theorem ep_min_6_32 : min 6 32 = 6 := rfl
private theorem ep_min_31_32 : min 31 32 = 31 := rfl
private theorem ep_min_8_32 : min 8 32 = 8 := rfl
private theorem ep_min_beq_max : (IntOp.min false == IntOp.max false) = false := rfl
private theorem ep_trunc32_ite (c : Prop) [Decidable c] (a b : BitVec 64) :
    truncBits 32 (if c then a else b) = if c then truncBits 32 a else truncBits 32 b := by
  split_ifs <;> rfl

local macro "pcc_ep_step" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    first
      | (pcc_unroll_step [Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
           Int.ofNat_eq_natCast, $ts,*]
         try simp only [Bool.bne_false, Bool.bne_true, Bool.false_eq_true, Bool.not_false,
           Bool.not_true, ↓reduceIte, Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow,
           Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]
         try (first
           | (apply execPath_ite_true; on_goal 1 =>
               (simp_all [ep_mod32_mod64, ep_trunc32_idem, ep_toSigned32_mod, ep_toSigned32_trunc,
                  ge_iff_le, ep_natCast_ne, Int.ofNat_inj, Bool.not_eq_true', Bool.not_eq_false',
                  Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff,
                  Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
                  decide_eq_false_iff_not, Int.not_lt, Int.not_le]
                (try grind)
                done))
           | (apply execPath_ite_false; on_goal 1 =>
               (simp_all [ep_mod32_mod64, ep_trunc32_idem, ep_toSigned32_mod, ep_toSigned32_trunc,
                  ge_iff_le, ep_natCast_ne, Int.ofNat_inj, Bool.not_eq_true', Bool.not_eq_false',
                  Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff,
                  Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
                  decide_eq_false_iff_not, Int.not_lt, Int.not_le]
                (try grind)
                done))))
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
           (simp only [pcc_arith, r32, i32, w32, b32, ctaW, headsW, paramW, laneW,
              scmp, scmpi, shl, shrs, sel, min32, mul32, add32, sub32, xor32, not32, sdiv, fdiv,
              ep_mod32_mod64, ep_trunc32_idem, ep_toSigned32_mod, ep_toSigned32_trunc,
              ep_min_beq_max, ep_trunc32_ite, ep_min_31_32, ep_min_8_32,
              Bool.false_eq_true, ↓reduceIte, Nat.mod_mod, BitVec.toNat_ofNat,
              Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; first | rfl | assumption))
         (try simp only [PTX.V5.Tactics.reduceInsReg]))))

local macro "pcc_ep" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try simp only [Site.pc, Scan.word, Scan.down, Scan.up, Scan.total,
      Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMul] at *
    try simp only [skipFirst, skipLoop, reqOf, batchOf, scmp, scmpi, PTX.compare, addi, add32,
      laneW, paramW, ctaW, headsW, r32, i32, b32, w32, pcc_arith, BitVec.toNat_ofNat,
      Nat.mod_mod, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast] at *
    try rw [execPath_all_eq_nil (by decide)]
    try rw [PTX.V5.Cert.init_tstate_toRegs]
    try pcc_over_init
    (repeat pcc_ep_step [$ts,*])
    try rfl))

private theorem execPath_next_over {L : Launch} {g : Nat} {path : List (Nat × Instr)} {t : TState}
    (hf : t.fault = none) :
    execPath Assumptions.all L g path (PTX.next t) =
      execPath Assumptions.all L g path ⟨t.pc + 1, toRegsOver [] t.regs, t.cf, t.sub, t.acc, none⟩
    := by
  congr 1; cases t; cases hf; rfl

private theorem execPath_next_mbarStateDest {L : Launch} {g r : Nat}
    {path : List (Nat × Instr)} {t : TState} (hf : t.fault = none) :
    execPath Assumptions.all L g path (PTX.next (mbarStateDest t (some r))) =
      execPath Assumptions.all L g path
        ⟨t.pc + 1, toRegsOver [] (Function.update t.regs r none), t.cf, t.sub, t.acc, none⟩ := by
  congr 1; cases t; cases hf; rfl

private theorem execPath_next_setReg {L : Launch} {g r : Nat} {v : Value}
    {path : List (Nat × Instr)} {t : TState} (hf : t.fault = none) :
    execPath Assumptions.all L g path (PTX.next (setReg t r v)) =
      execPath Assumptions.all L g path
        ⟨t.pc + 1, toRegsOver [(r, v)] t.regs, t.cf, t.sub, t.acc, none⟩ := by
  congr 1; cases t; cases hf
  simp only [PTX.next, setReg, TState.mk.injEq, true_and, and_true]
  funext k; by_cases hk : k = r
  · subst hk; simp [toRegsOver_cons, Function.update]
  · simp [toRegsOver_cons, toRegsOver_nil, Function.update, hk, beq_false_of_ne hk]

/-! ## 2. Semantic register anchor equalities -/

private theorem rBase_eq :
    dstRegAt 35 = 1062 ∧ dstRegAt 174 = 1072 ∧ dstRegAt 1901 = 1178 ∧
    dstRegAt 131 = 2390 ∧ dstRegAt 25 = 2535 ∧ dstRegAt 149 = 6497 ∧
    dstRegAt 17 = 7290 ∧ dstRegAt 12 = 7502 ∧ dstRegAt 19 = 7506 := by
  (repeat' apply And.intro) <;> kernel_rfl

private theorem rPostFirst_eq :
    dstRegAt 2770 = 1201 ∧ dstRegAt 2783 = 268 ∧ dstRegAt 2795 = 7138 := by
  (repeat' apply And.intro) <;> kernel_rfl

private theorem rFirst_eq :
    dstRegAt 2768 = 7228 ∧ dstRegAt 2775 = 7863 ∧ dstRegAt 2772 = 7217 ∧
    dstRegAt 2782 = 7220 ∧ dstRegAt 2799 = 2317 ∧ dstRegAt 2803 = 2320 ∧
    dstRegAt 2807 = 2323 ∧ dstRegAt 2811 = 2326 ∧ dstRegAt 2815 = 7221 := by
  (repeat' apply And.intro) <;> kernel_rfl

private theorem rLoop_eq :
    dstRegAt 2821 = 1203 ∧ dstRegAt 2829 = 1205 ∧ dstRegAt 2823 = 7218 ∧
    dstRegAt 2826 = 7223 ∧ dstRegAt 2834 = 7865 ∧ dstRegAt 2836 = 280 ∧
    dstRegAt 2831 = 7219 ∧ dstRegAt 2853 = 286 ∧ dstRegAt 2854 = 287 ∧
    dstRegAt 2855 = 288 ∧ dstRegAt 2856 = 289 ∧ dstRegAt 2857 = 290 ∧
    dstRegAt 2860 = 2338 ∧ dstRegAt 2863 = 2341 ∧ dstRegAt 2866 = 2344 ∧
    dstRegAt 2869 = 2347 := by
  (repeat' apply And.intro) <;> kernel_rfl

private theorem rSelect_eq :
    dstRegAt 2886 = 293 ∧ dstRegAt 2884 = 1207 ∧ dstRegAt 2819 = 7223 ∧
    dstRegAt 2888 = 1208 ∧ dstRegAt 2893 = 2353 ∧ dstRegAt 2889 = 7228 ∧
    dstRegAt 2891 = 7225 ∧ dstRegAt 2897 = 7146 ∧ dstRegAt 2896 = 7155 := by
  (repeat' apply And.intro) <;> kernel_rfl

private theorem rWrite_eq :
    dstRegAt 2950 = 307 ∧ dstRegAt 2949 = 7147 ∧ dstRegAt 2946 = 7226 ∧
    dstRegAt 2941 = 7227 ∧ dstRegAt 2952 = 7867 ∧ dstRegAt 2953 = 2392 ∧
    dstRegAt 2954 = 2393 ∧ dstRegAt 2956 = 2395 ∧ dstRegAt 2957 = 7229 ∧
    dstRegAt 2961 = 7868 ∧ dstRegAt 2962 = 7869 ∧ dstRegAt 2964 = 2396 ∧
    dstRegAt 2966 = 2397 ∧ dstRegAt 2968 = 2398 ∧ dstRegAt 2971 = 2391 ∧
    dstRegAt 2975 = 2399 ∧ dstRegAt 2982 = 2400 := by
  (repeat' apply And.intro) <;> kernel_rfl

private theorem rSecond_eq :
    dstRegAt 2988 = 7873 ∧ dstRegAt 2992 = 7232 ∧ dstRegAt 3004 = 311 ∧
    dstRegAt 3005 = 312 ∧ dstRegAt 3006 = 313 ∧ dstRegAt 3007 = 314 ∧
    dstRegAt 3008 = 315 ∧ dstRegAt 3011 = 2410 ∧ dstRegAt 3014 = 2413 ∧
    dstRegAt 3017 = 2416 ∧ dstRegAt 3020 = 2419 ∧ dstRegAt 3023 = 7233 := by
  (repeat' apply And.intro) <;> kernel_rfl

private theorem rLoop2_eq :
    dstRegAt 3029 = 1210 ∧ dstRegAt 3037 = 1212 ∧ dstRegAt 3031 = 7230 ∧
    dstRegAt 3034 = 7235 ∧ dstRegAt 3042 = 7875 ∧ dstRegAt 3044 = 319 ∧
    dstRegAt 3039 = 7231 ∧ dstRegAt 3061 = 325 ∧ dstRegAt 3062 = 326 ∧
    dstRegAt 3063 = 327 ∧ dstRegAt 3064 = 328 ∧ dstRegAt 3065 = 329 ∧
    dstRegAt 3068 = 2431 ∧ dstRegAt 3071 = 2434 ∧ dstRegAt 3074 = 2437 ∧
    dstRegAt 3077 = 2440 ∧ dstRegAt 3091 = 332 ∧ dstRegAt 3093 = 1214 ∧
    dstRegAt 3096 = 2447 := by
  (repeat' apply And.intro) <;> kernel_rfl

/-! ## 3. Parameter, arithmetic, and framing helpers -/

private theorem param17 : param 17 =
    "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
    ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
    ptrbf16gmemalign16o1i64div8_0_param_17" := by
  have h : toString (17 : Nat) = "17" := by
    rw [Nat.toString_eq_repr, Nat.repr_eq_repr_append_repr (by decide)]
    simp only [show (17 / 10 : Nat) = 1 by decide, show (17 % 10 : Nat) = 7 by decide,
      Nat.repr_of_lt (n := 1) (by decide), Nat.repr_of_lt (n := 7) (by decide),
      Nat.digitChar_eq_one.mpr rfl, Nat.digitChar_eq_seven.mpr rfl]
    rfl
  unfold param; rw [h]; rfl

private theorem param19 : param 19 =
    "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
    ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
    ptrbf16gmemalign16o1i64div8_0_param_19" := by
  have h : toString (19 : Nat) = "19" := by
    rw [Nat.toString_eq_repr, Nat.repr_eq_repr_append_repr (by decide)]
    simp only [show (19 / 10 : Nat) = 1 by decide, show (19 % 10 : Nat) = 9 by decide,
      Nat.repr_of_lt (n := 1) (by decide), Nat.repr_of_lt (n := 9) (by decide),
      Nat.digitChar_eq_one.mpr rfl, Nat.digitChar_eq_nine.mpr rfl]
    rfl
  unfold param; rw [h]; rfl

private theorem param22 : param 22 =
    "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
    ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
    ptrbf16gmemalign16o1i64div8_0_param_22" := by
  have h : toString (22 : Nat) = "22" := by
    rw [Nat.toString_eq_repr, Nat.repr_eq_repr_append_repr (by decide)]
    simp only [show (22 / 10 : Nat) = 2 by decide, show (22 % 10 : Nat) = 2 by decide,
      Nat.repr_of_lt (n := 2) (by decide), Nat.digitChar_eq_two.mpr rfl]
    rfl
  unfold param; rw [h]; rfl

private theorem lParam17 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
      ptrbf16gmemalign16o1i64div8_0_param_17" = some (BitVec.ofNat 64 p.heads) := by
  rw [← param17]; exact (hp.values (17, p.heads) (by simp [Params.scalarWords])).2

private theorem lParam19 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
      ptrbf16gmemalign16o1i64div8_0_param_19" = some (BitVec.ofNat 64 p.batch) := by
  rw [← param19]; exact (hp.values (19, p.batch) (by simp [Params.scalarWords])).2

private theorem lParam22 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
      ptrbf16gmemalign16o1i64div8_0_param_22" = some (BitVec.ofNat 64 800) := by
  rw [← param22]; exact (hp.values (22, 800) (by simp [Params.scalarWords])).2

private theorem cta_succ_le {p : Params} {L : Launch} {m : Mem0} {g : Nat}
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

private theorem sb_add {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m)
    {k : Nat} (hk : k < 1024) :
    addi (BitVec.ofNat 64 L.sharedBase) k = BitVec.ofNat 64 (L.sharedBase + k) := by
  have hs := hp.shared.2.1
  apply BitVec.eq_of_toNat_eq
  simp only [addi, r32, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
  have h1 : ((k : Int) % ((2 ^ 64 : Nat) : Int)).toNat = k := by omega
  rw [h1]
  have : L.sharedBase + k < 2 ^ 32 := by omega
  simp only [Nat.mod_eq_of_lt (show L.sharedBase < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show L.sharedBase < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show k < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show L.sharedBase + k < 2 ^ 64 by omega), Nat.mod_eq_of_lt this]

private theorem sb_addi {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m)
    {k : Int} (h0 : 0 ≤ k) (hk : k < 1024) :
    addi (BitVec.ofNat 64 L.sharedBase) k = BitVec.ofNat 64 (L.sharedBase + k.toNat) := by
  have := sb_add hp (k := k.toNat) (by omega)
  rwa [Int.toNat_of_nonneg h0] at this

private theorem mbarLoc_off {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {t : TState} {r k : Nat} {off : Int} (h0 : 0 ≤ off) (hk : k + off.toNat < 1024)
    (h8 : (L.sharedBase + (k + off.toNat)) % 8 = 0)
    (hr : t.regs r = some (b32 (L.sharedBase + k))) :
    mbarLoc L g t r off = .ok ⟨.shared, g / L.block, L.sharedBase + (k + off.toNat)⟩ := by
  have hs := hp.shared.2.1
  have hv : (truncBits 32 (truncBits 32 (BitVec.ofNat 64 (L.sharedBase + k)) +
      BitVec.ofInt 64 off)).toNat = L.sharedBase + (k + off.toNat) := by
    simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
    omega
  simp only [mbarLoc, effAddr, sharedEffAddr, readReg, hr, b32, readBits, hv, h8,
    bind, Except.bind, pure, Except.pure, ↓reduceIte]

private theorem intDiv_of_divOk_true {x y : BitVec 64} (h : divOk x y = true) :
    ∃ q, intDiv .s 32 (r32 x) (r32 y) = .ok q ∧ intBits 32 q = sdiv x y := by
  unfold divOk divOkAux sdiv divQAux at *
  cases hd : intDiv .s 32 (r32 x) (r32 y) with
  | ok q => exact ⟨q, rfl, rfl⟩
  | error f => simp [hd] at h

private theorem intDiv_of_divOk_false {x y : BitVec 64} (h : divOk x y = false) :
    ∃ f, intDiv .s 32 (r32 x) (r32 y) = .error f := by
  unfold divOk divOkAux at h
  cases hd : intDiv .s 32 (r32 x) (r32 y) with
  | ok q => simp [hd] at h
  | error f => exact ⟨f, rfl⟩

private theorem baseRegs_over {p : Params} {L : Launch} {g pc' sub : Nat}
    {t : TState} {cf : Option Bool} {acc : List Value} {m : List (Nat × Value)}
    (h : BaseRegs p L g t)
    (hf : ([1062, 1072, 1178, 2390, 2535, 6497, 7290, 7502, 7506] : List Nat).all
      (freshFrom (m.map Prod.fst)) = true := by
      simp only [List.map_cons, List.map_nil]; decide +kernel) :
    BaseRegs p L g ⟨pc', toRegsOver m t.regs, cf, sub, acc, none⟩ := by
  have heq : ∀ r ∈ ([1062, 1072, 1178, 2390, 2535, 6497, 7290, 7502, 7506] : List Nat),
      toRegsOver m t.regs r = t.regs r :=
    fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp hf r hr)
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  simp only [BaseRegs, rBase_eq] at *
  exact ⟨(heq _ (by simp)).trans h0, (heq _ (by simp)).trans h1,
    (heq _ (by simp)).trans h2, (heq _ (by simp)).trans h3,
    (heq _ (by simp)).trans h4, (heq _ (by simp)).trans h5,
    (heq _ (by simp)).trans h6, (heq _ (by simp)).trans h7,
    (heq _ (by simp)).trans h8⟩

private theorem postFirstRegs_over {p : Params} {L : Launch} {g pc' sub : Nat}
    {t : TState} {cf : Option Bool} {acc : List Value} {m : List (Nat × Value)}
    (h : PostFirstRegs p L g t)
    (hf : ([1201, 268, 7138] : List Nat).all (freshFrom (m.map Prod.fst)) = true := by
      simp only [List.map_cons, List.map_nil]; decide +kernel) :
    PostFirstRegs p L g ⟨pc', toRegsOver m t.regs, cf, sub, acc, none⟩ := by
  have heq : ∀ r ∈ ([1201, 268, 7138] : List Nat), toRegsOver m t.regs r = t.regs r :=
    fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp hf r hr)
  obtain ⟨h0, h1, h2⟩ := h
  simp only [PostFirstRegs, rPostFirst_eq] at *
  exact ⟨(heq _ (by simp)).trans h0, (heq _ (by simp)).trans h1, (heq _ (by simp)).trans h2⟩

private theorem writeBaseRegs_over {p : Params} {L : Launch} {g pc pc' sub : Nat}
    {regs : Nat → Option Value} {cf : Option Bool} {acc : List Value} {m : List (Nat × Value)}
    (h : WriteBaseRegs p L g ⟨pc, regs, cf, sub, acc, none⟩)
    (hf : ([1062, 1072, 1178, 2390, 2535, 6497, 7290, 7502, 7506, 1201, 268, 7138, 307, 7147] :
      List Nat).all (freshFrom (m.map Prod.fst)) = true := by
      simp only [List.map_cons, List.map_nil]; decide +kernel) :
    WriteBaseRegs p L g ⟨pc', toRegsOver m regs, cf, sub, acc, none⟩ := by
  have heq : ∀ r ∈ ([1062, 1072, 1178, 2390, 2535, 6497, 7290, 7502, 7506, 1201, 268, 7138,
      307, 7147] : List Nat), toRegsOver m regs r = regs r :=
    fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp hf r hr)
  obtain ⟨hb, hp, h307, h7147⟩ := h
  refine ⟨baseRegs_over hb (by
    rw [List.all_eq_true]; intro r hr
    refine List.all_eq_true.mp hf r ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto),
    postFirstRegs_over hp (by
    rw [List.all_eq_true]; intro r hr
    refine List.all_eq_true.mp hf r ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto),
    ?_, ?_⟩
  · simp only [rWrite_eq] at h307 ⊢; exact (heq _ (by simp)).trans h307
  · simp only [rWrite_eq] at h7147 ⊢; exact (heq _ (by simp)).trans h7147

/-! ## 4. Event-site firing helpers for global loads and tensor stores -/

private theorem fires_load32_ev {L : Launch} {g pc d r bw : Nat} {off : Int} {a : MemAccess}
    {t : TState} {e : Event} {o : Option TState} {bv : BitVec 64}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e o)
    (hsub : t.sub = 0) (hr : t.regs r = some (.bits 64 bv))
    (hrule : a.rule = some .threadAccess := by rfl)
    (hsp : a.locSpace? = some .global := by rfl)
    (hbase : a.addr.base = .reg r bw := by rfl)
    (hkind : a.kind = .load := by rfl)
    (hsem : a.sem = .weak := by rfl)
    (hnc : a.nc = false := by rfl)
    (hoff : a.addr.off = off := by rfl)
    (hd : a.regs = [d] := by rfl)
    (hw : a.elem.width = 32 := by rfl) :
    (∃ bs, e.kind = .rd (wordAcc (truncBits 64 bv + BitVec.ofInt 64 off).toNat) bs) ∨
      ∃ f, e.kind = .ub f := by
  simp only [eventTmpl] at hf
  rw [memTmpl_direct_weakLoad hrule hsp hbase hkind hsem, hnc, hoff, hd] at hf
  simp only [loadTmpl, hsub, bind, Except.bind, pure, Except.pure,
    effAddr, elemAcc, readBits, readReg, hr, hw, Nat.reduceDiv, List.length_singleton,
    Nat.mul_zero, Nat.mul_one, Bool.false_eq_true, ↓reduceIte,
    show ¬((4 : Nat) = 0) by decide, false_or] at hf
  by_cases hal : (truncBits 64 bv + BitVec.ofInt 64 off).toNat % 4 ≠ 0
  · rw [ep_if_pos hal] at hf
    simp only [Fires] at hf
    exact .inr ⟨_, by rw [hf.1]⟩
  · rw [ep_if_neg hal] at hf
    simp only [Fires] at hf
    obtain ⟨bs, -, he, -⟩ := hf
    exact .inl ⟨bs, by rw [he]; rfl⟩

private theorem fires_load32_cont {L : Launch} {g pc d r bw : Nat} {off : Int} {a : MemAccess}
    {t u : TState} {e : Event} {bv : BitVec 64}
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
    ∃ bs, e.kind = .rd (wordAcc (truncBits 64 bv + BitVec.ofInt 64 off).toNat) bs ∧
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
  · rw [ep_if_pos hal] at hf
    simp only [Fires] at hf
    cases hf.2
  · rw [ep_if_neg hal] at hf
    simp only [Fires] at hf
    obtain ⟨bs, -, he, hu⟩ := hf
    refine ⟨bs, by rw [he]; rfl, ?_⟩
    cases hrb : rebuild 3 bs with
    | ok v =>
      simp only [afterLoad, hrb, hsub, hacc, List.nil_append, List.length_singleton,
        Nat.zero_add, Nat.lt_irrefl, ↓reduceIte, setRegs, setReg, Option.some.injEq] at hu
      rcases t with ⟨tpc, tregs, tcf, tsub, tacc, tflt⟩
      simp only at hsub hacc hu ⊢; subst hsub; subst hacc; exact hu
    | error f =>
      simp only [afterLoad, hrb, Option.some.injEq] at hu
      exact hu

private theorem fires_cpTensorStore_ev {L : Launch} {g pc sreg : Nat} {off : Int}
    {map : Opnd} {cs : List Opnd} {policy : Option Opnd} {mode : TensorMode}
    {reduce : Option AtomOp} {t : TState} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.cpTensorStore map cs sreg off policy mode reduce)) e o) :
    isStore e = true := by
  simp only [eventTmpl, tensorStoreTmpl, ofExec, bind, Except.bind, pure, Except.pure] at hf
  cases h : tensorStoreSpec L g t map cs sreg off policy mode reduce with
  | error f => simp [h, Fires] at hf; rw [hf.1]; rfl
  | ok p =>
    simp only [h, Fires] at hf
    rw [hf.1]; rfl

private theorem fires_cpTensorStore_cont {L : Launch} {g pc sreg : Nat} {off : Int}
    {map : Opnd} {cs : List Opnd} {policy : Option Opnd} {mode : TensorMode}
    {reduce : Option AtomOp} {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.cpTensorStore map cs sreg off policy mode reduce)) e (some u)) :
    u = PTX.next t := by
  simp only [eventTmpl, tensorStoreTmpl, ofExec, bind, Except.bind, pure, Except.pure] at hf
  cases h : tensorStoreSpec L g t map cs sreg off policy mode reduce with
  | error f => simp [h, Fires] at hf
  | ok p =>
    simp only [h, Fires, Option.some.injEq] at hf
    exact hf.2

/-! ## 5. Event shape theorem (`Ev`) -/

private theorem readBits_mask32 {L : Launch} {g : Nat} {t : TState} :
    readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
  pcc_close [readBits, truncBits, pure, Except.pure]

private theorem widenMbarScope_all_cta (pc : Nat) (m : Tmpl) :
    widenMbarScope Assumptions.all pc m = m := by
  have h : Assumptions.all.any (·.clusterScopeMbar pc) = false := by
    unfold Assumptions.all Assumptions.numeric Assumptions.synchronization
    simp only [List.cons_append, List.nil_append, List.any_cons, List.any_nil, Bool.or_false]
    rfl
  simp only [widenMbarScope, h, Bool.false_eq_true, ↓reduceIte]

theorem shape {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : AtD p L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev p L g d e := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hm := readBits_mask32 (L := L) (g := g) (t := t)
  have hsr := hat.2.2.2.2
  cases hs : d.site with
  | start =>
    simp only [Ev, hs]; rw [hs] at hc hf
    obtain ⟨inst, he, -⟩ := site_set_max_reg hc Shard2.code_setMaxReg_2 (by decide) hf
    exact ⟨false, 80, inst, by rw [he]⟩
  | word k =>
    simp only [Ev, rdAddr, vbits, hs]
    cases k with
    | first =>
      rw [hs] at hc hf; simp only [SiteRegs, hs, rFirst_eq] at hsr
      obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_load_42)
      dsimp only [Shard2.instr_load_42] at hf
      exact fires_load32_ev hf hat.2.2.1 hsr.2.2.2
    | loop =>
      rw [hs] at hc hf; simp only [SiteRegs, hs, rLoop_eq] at hsr
      obtain rfl := Option.some.inj (hc.symm.trans Shard3.code_load_43)
      dsimp only [Shard3.instr_load_43] at hf
      exact fires_load32_ev hf hat.2.2.1 hsr.2.2.2.2
    | second =>
      rw [hs] at hc hf; simp only [SiteRegs, hs, rSecond_eq] at hsr
      obtain rfl := Option.some.inj (hc.symm.trans Shard3.code_load_46)
      dsimp only [Shard3.instr_load_46] at hf
      exact fires_load32_ev hf hat.2.2.1 hsr.2.2.2
    | loop2 =>
      rw [hs] at hc hf; simp only [SiteRegs, hs, rLoop2_eq] at hsr
      obtain rfl := Option.some.inj (hc.symm.trans Shard3.code_load_47)
      dsimp only [Shard3.instr_load_47] at hf
      exact fires_load32_ev hf hat.2.2.1 hsr.2.2.2.2
  | down k =>
    simp only [Ev, hs]
    cases k with
    | first =>
      rw [hs] at hc hf; simp only [SiteRegs, hs, rFirst_eq] at hsr
      have hva : readValue L g t 32 (.reg 7217) = .ok (w32 d.w) := by
        simp [readValue, readReg, hsr.2.2.2, pure, Except.pure]
      obtain ⟨r, ok, he, -⟩ := site_shfl (p := none) hc Shard2.code_shfl_274 hm (by decide) hb32
        hva rfl (readBits_imm (n := 1) (by decide)) (readBits_imm (n := 31) (by decide)) hf
      exact ⟨r, ok, by rw [he]; rfl⟩
    | loop =>
      rw [hs] at hc hf; simp only [SiteRegs, hs, rLoop_eq] at hsr
      have hva : readValue L g t 32 (.reg 7219) = .ok (w32 d.w) := by
        simp [readValue, readReg, hsr.2.2.2.2.2, pure, Except.pure]
      obtain ⟨r, ok, he, -⟩ := site_shfl (p := none) hc Shard3.code_shfl_281 hm (by decide) hb32
        hva rfl (readBits_imm (n := 1) (by decide)) (readBits_imm (n := 31) (by decide)) hf
      exact ⟨r, ok, by rw [he]; rfl⟩
    | second =>
      rw [hs] at hc hf; simp only [SiteRegs, hs, rWrite_eq] at hsr
      have hva : readValue L g t 32 (.reg 7229) = .ok (w32 d.w) := by
        simp [readValue, readReg, hsr.2.2.2, pure, Except.pure]
      obtain ⟨r, ok, he, -⟩ := site_shfl (p := none) hc Shard3.code_shfl_290 hm (by decide) hb32
        hva rfl (readBits_imm (n := 1) (by decide)) (readBits_imm (n := 31) (by decide)) hf
      exact ⟨r, ok, by rw [he]; rfl⟩
    | loop2 =>
      rw [hs] at hc hf; simp only [SiteRegs, hs, rLoop2_eq] at hsr
      have hva : readValue L g t 32 (.reg 7231) = .ok (w32 d.w) := by
        simp [readValue, readReg, hsr.2.2.2.2.2, pure, Except.pure]
      obtain ⟨r, ok, he, -⟩ := site_shfl (p := none) hc Shard3.code_shfl_297 hm (by decide) hb32
        hva rfl (readBits_imm (n := 1) (by decide)) (readBits_imm (n := 31) (by decide)) hf
      exact ⟨r, ok, by rw [he]; rfl⟩
  | up k j =>
    simp only [Ev, hs]
    cases k with
    | first =>
      fin_cases j <;> (
        dsimp only at hc hf hsr ⊢
        rw [hs] at hc hf
        simp only [SiteRegs, PartialUpAt, hs, rFirst_eq] at hsr
        first
        | (have hva : readValue L g t 32 (.reg 7220) = .ok (w32 (partialAt L g d 0)) := by
            simp [readValue, readReg, hsr.2.2.2.1, partialAt, pure, Except.pure]
           obtain ⟨r, ok, he, -⟩ :=
             site_shfl (p := none) hc Shard3.code_shfl_275 hm (by decide) hb32
            hva rfl (readBits_imm (n := 1) (by decide)) (readBits_imm (n := 0) (by decide)) hf
           exact ⟨r, ok, by rw [he]; rfl⟩)
        | (have hva : readValue L g t 32 (.reg 2317) = .ok (w32 (partialAt L g d 1)) := by
            simp [readValue, readReg, hsr.2.2.2.2, pure, Except.pure]
           obtain ⟨r, ok, he, -⟩ :=
             site_shfl (p := none) hc Shard3.code_shfl_276 hm (by decide) hb32
            hva rfl (readBits_imm (n := 2) (by decide)) (readBits_imm (n := 0) (by decide)) hf
           exact ⟨r, ok, by rw [he]; rfl⟩)
        | (have hva : readValue L g t 32 (.reg 2320) = .ok (w32 (partialAt L g d 2)) := by
            simp [readValue, readReg, hsr.2.2.2.2, pure, Except.pure]
           obtain ⟨r, ok, he, -⟩ :=
             site_shfl (p := none) hc Shard3.code_shfl_277 hm (by decide) hb32
            hva rfl (readBits_imm (n := 4) (by decide)) (readBits_imm (n := 0) (by decide)) hf
           exact ⟨r, ok, by rw [he]; rfl⟩)
        | (have hva : readValue L g t 32 (.reg 2323) = .ok (w32 (partialAt L g d 3)) := by
            simp [readValue, readReg, hsr.2.2.2.2, pure, Except.pure]
           obtain ⟨r, ok, he, -⟩ :=
             site_shfl (p := none) hc Shard3.code_shfl_278 hm (by decide) hb32
            hva rfl (readBits_imm (n := 8) (by decide)) (readBits_imm (n := 0) (by decide)) hf
           exact ⟨r, ok, by rw [he]; rfl⟩)
        | (have hva : readValue L g t 32 (.reg 2326) = .ok (w32 (partialAt L g d 4)) := by
            simp [readValue, readReg, hsr.2.2.2.2, pure, Except.pure]
           obtain ⟨r, ok, he, -⟩ :=
             site_shfl (p := none) hc Shard3.code_shfl_279 hm (by decide) hb32
            hva rfl (readBits_imm (n := 16) (by decide)) (readBits_imm (n := 0) (by decide)) hf
           exact ⟨r, ok, by rw [he]; rfl⟩))
    | loop =>
      fin_cases j <;> (
        dsimp only at hc hf hsr ⊢
        rw [hs] at hc hf
        simp only [SiteRegs, PartialUpAt, hs, rFirst_eq, rLoop_eq] at hsr
        first
        | (have hva : readValue L g t 32 (.reg 7220) = .ok (w32 (partialAt L g d 0)) := by
            simp [readValue, readReg, hsr.2.2.2.2.2.1, partialAt, pure, Except.pure]
           obtain ⟨r, ok, he, -⟩ :=
             site_shfl (p := none) hc Shard3.code_shfl_282 hm (by decide) hb32
            hva rfl (readBits_imm (n := 1) (by decide)) (readBits_imm (n := 0) (by decide)) hf
           exact ⟨r, ok, by rw [he]; rfl⟩)
        | (have hva : readValue L g t 32 (.reg 2338) = .ok (w32 (partialAt L g d 1)) := by
            simp [readValue, readReg, hsr.2.2.2.2.2.2, pure, Except.pure]
           obtain ⟨r, ok, he, -⟩ :=
             site_shfl (p := none) hc Shard3.code_shfl_283 hm (by decide) hb32
            hva rfl (readBits_imm (n := 2) (by decide)) (readBits_imm (n := 0) (by decide)) hf
           exact ⟨r, ok, by rw [he]; rfl⟩)
        | (have hva : readValue L g t 32 (.reg 2341) = .ok (w32 (partialAt L g d 2)) := by
            simp [readValue, readReg, hsr.2.2.2.2.2.2, pure, Except.pure]
           obtain ⟨r, ok, he, -⟩ :=
             site_shfl (p := none) hc Shard3.code_shfl_284 hm (by decide) hb32
            hva rfl (readBits_imm (n := 4) (by decide)) (readBits_imm (n := 0) (by decide)) hf
           exact ⟨r, ok, by rw [he]; rfl⟩)
        | (have hva : readValue L g t 32 (.reg 2344) = .ok (w32 (partialAt L g d 3)) := by
            simp [readValue, readReg, hsr.2.2.2.2.2.2, pure, Except.pure]
           obtain ⟨r, ok, he, -⟩ :=
             site_shfl (p := none) hc Shard3.code_shfl_285 hm (by decide) hb32
            hva rfl (readBits_imm (n := 8) (by decide)) (readBits_imm (n := 0) (by decide)) hf
           exact ⟨r, ok, by rw [he]; rfl⟩)
        | (have hva : readValue L g t 32 (.reg 2347) = .ok (w32 (partialAt L g d 4)) := by
            simp [readValue, readReg, hsr.2.2.2.2.2.2, pure, Except.pure]
           obtain ⟨r, ok, he, -⟩ :=
             site_shfl (p := none) hc Shard3.code_shfl_286 hm (by decide) hb32
            hva rfl (readBits_imm (n := 16) (by decide)) (readBits_imm (n := 0) (by decide)) hf
           exact ⟨r, ok, by rw [he]; rfl⟩))
    | second =>
      fin_cases j <;> (
        dsimp only at hc hf hsr ⊢
        rw [hs] at hc hf
        simp only [SiteRegs, PartialUpAt, hs, rSecond_eq] at hsr
        first
        | (have hva : readValue L g t 32 (.reg 7232) = .ok (w32 (partialAt L g d 0)) := by
            simp [readValue, readReg, hsr.2.2.2.2.1, partialAt, pure, Except.pure]
           obtain ⟨r, ok, he, -⟩ :=
             site_shfl (p := none) hc Shard3.code_shfl_291 hm (by decide) hb32
            hva rfl (readBits_imm (n := 1) (by decide)) (readBits_imm (n := 0) (by decide)) hf
           exact ⟨r, ok, by rw [he]; rfl⟩)
        | (have hva : readValue L g t 32 (.reg 2410) = .ok (w32 (partialAt L g d 1)) := by
            simp [readValue, readReg, hsr.2.2.2.2.2, pure, Except.pure]
           obtain ⟨r, ok, he, -⟩ :=
             site_shfl (p := none) hc Shard3.code_shfl_292 hm (by decide) hb32
            hva rfl (readBits_imm (n := 2) (by decide)) (readBits_imm (n := 0) (by decide)) hf
           exact ⟨r, ok, by rw [he]; rfl⟩)
        | (have hva : readValue L g t 32 (.reg 2413) = .ok (w32 (partialAt L g d 2)) := by
            simp [readValue, readReg, hsr.2.2.2.2.2, pure, Except.pure]
           obtain ⟨r, ok, he, -⟩ :=
             site_shfl (p := none) hc Shard3.code_shfl_293 hm (by decide) hb32
            hva rfl (readBits_imm (n := 4) (by decide)) (readBits_imm (n := 0) (by decide)) hf
           exact ⟨r, ok, by rw [he]; rfl⟩)
        | (have hva : readValue L g t 32 (.reg 2416) = .ok (w32 (partialAt L g d 3)) := by
            simp [readValue, readReg, hsr.2.2.2.2.2, pure, Except.pure]
           obtain ⟨r, ok, he, -⟩ :=
             site_shfl (p := none) hc Shard3.code_shfl_294 hm (by decide) hb32
            hva rfl (readBits_imm (n := 8) (by decide)) (readBits_imm (n := 0) (by decide)) hf
           exact ⟨r, ok, by rw [he]; rfl⟩)
        | (have hva : readValue L g t 32 (.reg 2419) = .ok (w32 (partialAt L g d 4)) := by
            simp [readValue, readReg, hsr.2.2.2.2.2, pure, Except.pure]
           obtain ⟨r, ok, he, -⟩ :=
             site_shfl (p := none) hc Shard3.code_shfl_295 hm (by decide) hb32
            hva rfl (readBits_imm (n := 16) (by decide)) (readBits_imm (n := 0) (by decide)) hf
           exact ⟨r, ok, by rw [he]; rfl⟩))
    | loop2 =>
      fin_cases j <;> (
        dsimp only at hc hf hsr ⊢
        rw [hs] at hc hf
        simp only [SiteRegs, PartialUpAt, hs, rSecond_eq, rLoop2_eq] at hsr
        first
        | (have hva : readValue L g t 32 (.reg 7232) = .ok (w32 (partialAt L g d 0)) := by
            simp [readValue, readReg, hsr.2.2.2.2.2.1, partialAt, pure, Except.pure]
           obtain ⟨r, ok, he, -⟩ :=
             site_shfl (p := none) hc Shard3.code_shfl_298 hm (by decide) hb32
            hva rfl (readBits_imm (n := 1) (by decide)) (readBits_imm (n := 0) (by decide)) hf
           exact ⟨r, ok, by rw [he]; rfl⟩)
        | (have hva : readValue L g t 32 (.reg 2431) = .ok (w32 (partialAt L g d 1)) := by
            simp [readValue, readReg, hsr.2.2.2.2.2.2, pure, Except.pure]
           obtain ⟨r, ok, he, -⟩ :=
             site_shfl (p := none) hc Shard3.code_shfl_299 hm (by decide) hb32
            hva rfl (readBits_imm (n := 2) (by decide)) (readBits_imm (n := 0) (by decide)) hf
           exact ⟨r, ok, by rw [he]; rfl⟩)
        | (have hva : readValue L g t 32 (.reg 2434) = .ok (w32 (partialAt L g d 2)) := by
            simp [readValue, readReg, hsr.2.2.2.2.2.2, pure, Except.pure]
           obtain ⟨r, ok, he, -⟩ :=
             site_shfl (p := none) hc Shard3.code_shfl_300 hm (by decide) hb32
            hva rfl (readBits_imm (n := 4) (by decide)) (readBits_imm (n := 0) (by decide)) hf
           exact ⟨r, ok, by rw [he]; rfl⟩)
        | (have hva : readValue L g t 32 (.reg 2437) = .ok (w32 (partialAt L g d 3)) := by
            simp [readValue, readReg, hsr.2.2.2.2.2.2, pure, Except.pure]
           obtain ⟨r, ok, he, -⟩ :=
             site_shfl (p := none) hc Shard3.code_shfl_301 hm (by decide) hb32
            hva rfl (readBits_imm (n := 8) (by decide)) (readBits_imm (n := 0) (by decide)) hf
           exact ⟨r, ok, by rw [he]; rfl⟩)
        | (have hva : readValue L g t 32 (.reg 2440) = .ok (w32 (partialAt L g d 4)) := by
            simp [readValue, readReg, hsr.2.2.2.2.2.2, pure, Except.pure]
           obtain ⟨r, ok, he, -⟩ :=
             site_shfl (p := none) hc Shard3.code_shfl_302 hm (by decide) hb32
            hva rfl (readBits_imm (n := 16) (by decide)) (readBits_imm (n := 0) (by decide)) hf
           exact ⟨r, ok, by rw [he]; rfl⟩))
  | total k =>
    simp only [Ev, hs]
    cases k with
    | first =>
      rw [hs] at hc hf; simp only [SiteRegs, hs, rFirst_eq] at hsr
      have hva : readValue L g t 32 (.reg 7221) = .ok (w32 (prefixD L g d)) := by
        simp [readValue, readReg, hsr.2.2.2.2, pure, Except.pure]
      obtain ⟨r, ok, he, -⟩ := site_shfl_idx (p := none) hc Shard3.code_shfl_280 hm (by decide) hb32
        hva rfl (readBits_imm (n := 31) (by decide)) (readBits_imm (n := 31) (by decide)) hf
      exact ⟨r, ok, by rw [he]; rfl⟩
    | loop =>
      rw [hs] at hc hf; simp only [SiteRegs, hs, rFirst_eq] at hsr
      have hva : readValue L g t 32 (.reg 7221) = .ok (w32 (prefixD L g d)) := by
        simp [readValue, readReg, hsr.2.2.2.2.2, pure, Except.pure]
      obtain ⟨r, ok, he, -⟩ := site_shfl_idx (p := none) hc Shard3.code_shfl_287 hm (by decide) hb32
        hva rfl (readBits_imm (n := 31) (by decide)) (readBits_imm (n := 31) (by decide)) hf
      exact ⟨r, ok, by rw [he]; rfl⟩
    | second =>
      rw [hs] at hc hf; simp only [SiteRegs, hs, rSecond_eq] at hsr
      have hva : readValue L g t 32 (.reg 7233) = .ok (w32 (prefixD L g d)) := by
        simp [readValue, readReg, hsr.2.2.2.2, pure, Except.pure]
      obtain ⟨r, ok, he, -⟩ := site_shfl_idx (p := none) hc Shard3.code_shfl_296 hm (by decide) hb32
        hva rfl (readBits_imm (n := 31) (by decide)) (readBits_imm (n := 31) (by decide)) hf
      exact ⟨r, ok, by rw [he]; rfl⟩
    | loop2 =>
      rw [hs] at hc hf; simp only [SiteRegs, hs, rSecond_eq] at hsr
      have hva : readValue L g t 32 (.reg 7233) = .ok (w32 (prefixD L g d)) := by
        simp [readValue, readReg, hsr.2.2.2.2.2, pure, Except.pure]
      obtain ⟨r, ok, he, -⟩ := site_shfl_idx (p := none) hc Shard3.code_shfl_303 hm (by decide) hb32
        hva rfl (readBits_imm (n := 31) (by decide)) (readBits_imm (n := 31) (by decide)) hf
      exact ⟨r, ok, by rw [he]; rfl⟩
  | vote late =>
    simp only [Ev, hs]
    cases late with
    | false =>
      rw [hs] at hc hf; simp only [SiteRegs, hs, rSelect_eq] at hsr
      obtain ⟨b, he, -⟩ := site_vote hc Shard3.code_vote_4 hm (by decide) hb32 hsr.2.2.1 hf
      exact ⟨b, by rw [he]; simp⟩
    | true =>
      rw [hs] at hc hf; simp only [SiteRegs, hs, rLoop2_eq] at hsr
      obtain ⟨b, he, -⟩ := site_vote hc Shard3.code_vote_5 hm (by decide) hb32 hsr.2.2.1 hf
      exact ⟨b, by rw [he]; simp⟩
  | pre late =>
    simp only [Ev, hs]
    cases late with
    | false =>
      rw [hs] at hc hf; simp only [SiteRegs, hs, rFirst_eq, rSelect_eq] at hsr
      have hva : readValue L g t 32 (.reg 7221) = .ok (w32 (prefixD L g d)) := by
        simp only [readValue, readReg, hsr.2.2.2.2.1, pure, Except.pure]
      have hvb : readBits L g t 32 (.reg 2353) = .ok (truncBits 32 (addi (popc d.bal) (-1))) := by
        simp only [readBits, readReg, hsr.2.2.2.2.2.2.1, w32, bind, Except.bind, pure, Except.pure]
      obtain ⟨r, ok, he, -⟩ := site_shfl_idx (p := none) hc Shard3.code_shfl_288 hm (by decide) hb32
        hva rfl hvb (readBits_imm (n := 31) (by decide)) hf
      exact ⟨r, ok, by rw [he]; rfl⟩
    | true =>
      rw [hs] at hc hf; simp only [SiteRegs, hs, rSecond_eq, rLoop2_eq] at hsr
      have hva : readValue L g t 32 (.reg 7233) = .ok (w32 (prefixD L g d)) := by
        simp only [readValue, readReg, hsr.2.2.2.1, pure, Except.pure]
      have hvb : readBits L g t 32 (.reg 2447) = .ok (truncBits 32 (addi (popc d.bal) (-1))) := by
        simp only [readBits, readReg, hsr.2.2.2.2.2, w32, bind, Except.bind, pure, Except.pure]
      obtain ⟨r, ok, he, -⟩ := site_shfl_idx (p := none) hc Shard3.code_shfl_304 hm (by decide) hb32
        hva rfl hvb (readBits_imm (n := 31) (by decide)) hf
      exact ⟨r, ok, by rw [he]; rfl⟩
  | tiles late =>
    simp only [Ev, hs]
    cases late with
    | false =>
      rw [hs] at hc hf; simp only [SiteRegs, hs, rFirst_eq, rSelect_eq] at hsr
      have hva : readValue L g t 32 (.reg 7220) = .ok (w32 d.tl) := by
        simp only [readValue, readReg, hsr.2.2.2.1, pure, Except.pure]
      have hvb : readBits L g t 32 (.reg 1208) = .ok (truncBits 32 (popc d.bal)) := by
        simp only [readBits, readReg, hsr.2.2.2.2.1, w32, bind, Except.bind, pure, Except.pure]
      obtain ⟨r, ok, he, -⟩ := site_shfl_idx (p := none) hc Shard3.code_shfl_289 hm (by decide) hb32
        hva rfl hvb (readBits_imm (n := 31) (by decide)) hf
      exact ⟨r, ok, by rw [he]; rfl⟩
    | true =>
      rw [hs] at hc hf; simp only [SiteRegs, hs, rSecond_eq, rLoop2_eq] at hsr
      have hva : readValue L g t 32 (.reg 7232) = .ok (w32 d.tl) := by
        simp only [readValue, readReg, hsr.2.2.1, pure, Except.pure]
      have hvb : readBits L g t 32 (.reg 1214) = .ok (truncBits 32 (popc d.bal)) := by
        simp only [readBits, readReg, hsr.2.2.2, w32, bind, Except.bind, pure, Except.pure]
      obtain ⟨r, ok, he, -⟩ := site_shfl_idx (p := none) hc Shard3.code_shfl_305 hm (by decide) hb32
        hva rfl hvb (readBits_imm (n := 31) (by decide)) hf
      exact ⟨r, ok, by rw [he]; rfl⟩
  | q0 =>
    simp only [Ev, rdAddr, vbits, hs]
    rw [hs] at hc hf; simp only [SiteRegs, hs, rWrite_eq] at hsr
    obtain rfl := Option.some.inj (hc.symm.trans Shard3.code_load_44)
    dsimp only [Shard3.instr_load_44] at hf
    exact fires_load32_ev hf hat.2.2.1 hsr.2.2.2
  | q1 =>
    simp only [Ev, rdAddr, vbits, hs]
    rw [hs] at hc hf; simp only [SiteRegs, hs, rWrite_eq] at hsr
    obtain rfl := Option.some.inj (hc.symm.trans Shard3.code_load_45)
    dsimp only [Shard3.instr_load_45] at hf
    exact fires_load32_ev hf hat.2.2.1 hsr.2.2.2.1
  | ready st =>
    simp only [Ev, hs]
    fin_cases st
    · rw [hs] at hc hf
      simp only [SiteRegs, WriteBaseRegs, BaseRegs, hs, rBase_eq, rWrite_eq] at hsr
      have hloc := mbarLoc_off (g := g) hp (k := 208) (off := 0) (by decide) (by decide)
        (by have := hp.shared; omega) hsr.1.1.2.2.2.1
      have hpar : readBits L g t 32 (.reg 7229) = .ok (BitVec.ofNat 64 0) := by
        simp only [readBits, readReg, hsr.2.2.2, w32, i32, truncBits, bind, Except.bind, pure,
          Except.pure]; rfl
      obtain rfl := Option.some.inj (hc.symm.trans Shard3.code_mbarWait_31)
      dsimp only [Shard3.instr_mbarWait_31] at hf
      simp only [eventTmpl, tmaTmpl, widenMbarScope_all_cta,
        ofExec, bind, Except.bind, pure, Except.pure, hloc, hpar, Fires] at hf
      obtain ⟨ok, he, -⟩ := hf
      exact ⟨ok, by rw [he]; rfl⟩
    · rw [hs] at hc hf
      simp only [SiteRegs, StoreRegs, hs, rWrite_eq] at hsr
      have h2391 : t.regs 2391 = some (b32 (L.sharedBase + 216)) := by
        have h' := hsr.2.2.2.2.2
        rw [sb_addi hp (k := 216) (by decide) (by decide)] at h'
        exact h'
      have hloc := mbarLoc_off (g := g) hp (k := 216) (off := 0) (by decide) (by decide)
        (by have := hp.shared; omega) h2391
      have hpar : readBits L g t 32 (.reg 7229) = .ok (BitVec.ofNat 64 0) := by
        simp only [readBits, readReg, hsr.2.1.2.2.2.1, w32, i32, truncBits, bind, Except.bind,
          pure, Except.pure]; rfl
      obtain rfl := Option.some.inj (hc.symm.trans Shard3.code_mbarWait_32)
      dsimp only [Shard3.instr_mbarWait_32] at hf
      simp only [eventTmpl, tmaTmpl, widenMbarScope_all_cta,
        ofExec, bind, Except.bind, pure, Except.pure, hloc, hpar, Fires] at hf
      obtain ⟨ok, he, -⟩ := hf
      exact ⟨ok, by rw [he]; rfl⟩
  | store st b =>
    simp only [Ev, hs]
    fin_cases st
    · fin_cases b
      · rw [hs] at hc hf
        obtain rfl := Option.some.inj (hc.symm.trans Shard3.code_bulkCopy_218)
        exact fires_cpTensorStore_ev hf
      · rw [hs] at hc hf
        obtain rfl := Option.some.inj (hc.symm.trans Shard3.code_bulkCopy_219)
        exact fires_cpTensorStore_ev hf
      · rw [hs] at hc hf
        obtain rfl := Option.some.inj (hc.symm.trans Shard3.code_bulkCopy_220)
        exact fires_cpTensorStore_ev hf
      · rw [hs] at hc hf
        obtain rfl := Option.some.inj (hc.symm.trans Shard3.code_bulkCopy_221)
        exact fires_cpTensorStore_ev hf
    · fin_cases b
      · rw [hs] at hc hf
        obtain rfl := Option.some.inj (hc.symm.trans Shard3.code_bulkCopy_223)
        exact fires_cpTensorStore_ev hf
      · rw [hs] at hc hf
        obtain rfl := Option.some.inj (hc.symm.trans Shard3.code_bulkCopy_224)
        exact fires_cpTensorStore_ev hf
      · rw [hs] at hc hf
        obtain rfl := Option.some.inj (hc.symm.trans Shard3.code_bulkCopy_225)
        exact fires_cpTensorStore_ev hf
      · rw [hs] at hc hf
        obtain rfl := Option.some.inj (hc.symm.trans Shard3.code_bulkCopy_226)
        exact fires_cpTensorStore_ev hf
  | commit st =>
    fin_cases st
    · rw [hs] at hc hf
      obtain ⟨he, -⟩ := site_bulk_commit hc Shard3.code_bulkCopy_222 hf
      simp [Ev, hs, he]
    · rw [hs] at hc hf
      obtain ⟨he, -⟩ := site_bulk_commit hc Shard3.code_bulkCopy_227 hf
      simp [Ev, hs, he]
  | drain st =>
    fin_cases st
    · rw [hs] at hc hf
      obtain ⟨he, -⟩ := site_bulk_wait hc Shard3.code_bulkCopy_228 hf
      simp [Ev, hs, he]
    · rw [hs] at hc hf
      obtain ⟨he, -⟩ := site_bulk_wait hc Shard3.code_bulkCopy_229 hf
      simp [Ev, hs, he]
  | free st =>
    simp only [Ev, hs]
    fin_cases st
    · rw [hs] at hc hf
      simp only [SiteRegs, WriteBaseRegs, BaseRegs, hs, rBase_eq, rWrite_eq] at hsr
      have hloc := mbarLoc_off (g := g) hp (k := 224) (off := 0) (by decide) (by decide)
        (by have := hp.shared; omega) hsr.1.1.2.2.2.2.2.1
      have hcnt : readBits L g t 32 (.reg 2400) = .ok (BitVec.ofNat 64 1) := by
        simp only [readBits, readReg, hsr.2.2, w32, i32, truncBits, bind, Except.bind, pure,
          Except.pure]; rfl
      have h0 : readBits L g t 32 (.imm 0) = .ok (BitVec.ofNat 64 0) :=
        readBits_imm (n := 0) (by decide)
      obtain rfl := Option.some.inj (hc.symm.trans Shard3.code_mbarArrive_8)
      dsimp only [Shard3.instr_mbarArrive_8] at hf
      simp only [eventTmpl, tmaTmpl, widenMbarScope_all_cta,
        ofExec, bind, Except.bind, pure, Except.pure, hloc, hcnt,
        Bool.false_eq_true, ↓reduceIte, h0, Fires] at hf
      rw [hf.1]; rfl
    · rw [hs] at hc hf
      simp only [SiteRegs, WriteBaseRegs, BaseRegs, hs, rBase_eq, rWrite_eq] at hsr
      have h2535 : t.regs 2535 = some (b32 (L.sharedBase + 0)) := hsr.1.1.2.2.2.2.1
      have hloc := mbarLoc_off (g := g) hp (k := 0) (off := 232) (by decide) (by decide)
        (by have := hp.shared; omega) h2535
      have hcnt : readBits L g t 32 (.reg 2400) = .ok (BitVec.ofNat 64 1) := by
        simp only [readBits, readReg, hsr.2.2, w32, i32, truncBits, bind, Except.bind, pure,
          Except.pure]; rfl
      have h0 : readBits L g t 32 (.imm 0) = .ok (BitVec.ofNat 64 0) :=
        readBits_imm (n := 0) (by decide)
      obtain rfl := Option.some.inj (hc.symm.trans Shard3.code_mbarArrive_9)
      dsimp only [Shard3.instr_mbarArrive_9] at hf
      simp only [eventTmpl, tmaTmpl, widenMbarScope_all_cta,
        ofExec, bind, Except.bind, pure, Except.pure, hloc, hcnt,
        Bool.false_eq_true, ↓reduceIte, h0, Fires] at hf
      rw [hf.1]; rfl
  | exit _ =>
    rw [hs] at hc hf
    obtain ⟨he, -⟩ := site_ret hc Shard6.code_exit_0 hf
    simp [Ev, hs, he]

/-! ## 6. Site step obligations (`stepAt`) -/

private theorem lands_append {p : Params} {L : Launch} {g : Nat} {d : D} {e : Event}
    {u t1 : TState} {p1 p2 : List (Nat × Instr)} {d' : D}
    (hn : (code p L g).next d e = some (some d'))
    (ht1 : checkCodeTable kernel p1) (ht2 : checkCodeTable kernel p2)
    (hx1 : execPath Assumptions.all L g p1 u = some t1)
    (hl2 : Lands (code p L g) p2 d' t1) :
    Step.Post (code p L g).toInline d e u := by
  obtain ⟨t2, hx2, ha, hi⟩ := hl2
  refine Post.lands (path := p1 ++ p2) hn (Step.checkCodeTable_append ht1 ht2) ⟨t2, ?_, ha, hi⟩
  rw [execPath_append, hx1, Option.bind_some, hx2]

private theorem post_lands_append {p : Params} {L : Launch} {g : Nat} {d : D} {e : Event}
    {u t1 : TState} {p1 : List (Nat × Instr)}
    (ht1 : checkCodeTable kernel p1)
    (hx1 : execPath Assumptions.all L g p1 u = some t1)
    (hpost : Step.Post (code p L g).toInline d e t1) :
    Step.Post (code p L g).toInline d e u := by
  rcases hpost with hstop | ⟨d', p2, t2, hn, ht2, hx2, hg⟩ | ⟨hn, ⟨tf, f, hrt, hout⟩⟩
  · exact Post.stop hstop
  · refine Post.good (path := p1 ++ p2) hn (Step.checkCodeTable_append ht1 ht2) ?_ hg
    rw [execPath_append, hx1, Option.bind_some, hx2]
  · exact Post.dead hn ⟨tf, f, (run_rtg (runPath_generic ht1 hx1)).trans hrt, hout⟩

private theorem execPath_take_ok {path : List (Nat × Instr)} {n : Nat}
    (h : checkCodeTable kernel path) : checkCodeTable kernel (path.take n) := by
  simp only [checkCodeTable, List.map_take]
  exact congrArg (List.take n) h

private theorem post_dead_div {p : Params} {L : Launch} {g pc d ra rb : Nat} {d0 : D} {e : Event}
    {u t1 : TState} {path : List (Nat × Instr)} {va vb : BitVec 64} {f : Fault}
    (hn : (code p L g).next d0 e = none)
    (ht : checkCodeTable kernel path)
    (hx : execPath Assumptions.all L g path u = some t1)
    (hcode : kernel.code[pc]? =
      some ⟨none, .int ⟨.div, .int .s 32, false, [some d], [.reg ra, .reg rb]⟩⟩)
    (hpc : t1.pc = pc) (hflt : t1.fault = none)
    (hcore : pc < 6059 ∨ 7307 < pc)
    (ha : readBits L g t1 32 (.reg ra) = .ok va)
    (hb : readBits L g t1 32 (.reg rb) = .ok vb)
    (hd : intDiv .s 32 va vb = .error f) :
    Step.Post (code p L g).toInline d0 e u := by
  refine Post.dead hn ⟨t1, f, run_rtg (runPath_generic ht hx), ?_⟩
  apply out_of_execInstrOutcome_ub hcode hpc
  simp only [execInstrOutcome, hflt, guardHolds, pure, Except.pure]
  have hloc : (Op.int ⟨.div, .int .s 32, false, [some d], [.reg ra, .reg rb]⟩).isLocal = true := rfl
  simp only [hloc, ↓reduceIte]
  rw [execLocalA_all_eq_nil (hpc ▸ hcore) rfl, execLocalA_nil]
  simp [execLocal, Op.rule, IntInstr.rule, execInt, intResult, DType.intLanes?, DType.width,
    ha, hb, hd, bind, Except.bind]

private theorem code_of_checkCodeTable_getElem {path : List (Nat × Instr)} {i : Nat}
    (ht : checkCodeTable kernel path) (hi : i < path.length) :
    kernel.code[path[i].1]? = some path[i].2 := by
  have h := congrArg (fun l => l[i]?) ht
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some] at h
  exact Option.some.inj h

/-- All `dstRegAt` equalities in one simp list. -/
local macro "ep_regs" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [rBase_eq, rPostFirst_eq, rFirst_eq, rLoop_eq, rSelect_eq,
    rWrite_eq, rSecond_eq, rLoop2_eq] $[$loc]?)

private theorem itype_u_beq_s : (some IType.u == some IType.s) = false := rfl
private theorem itype_s_beq_s : (some IType.s == some IType.s) = true := rfl
private theorem natCast_ne (a b : Nat) : ((a : Int) ≠ (b : Int)) ↔ (a ≠ b) :=
  not_congr Int.ofNat_inj

/-- Close a `SiteRegs` postcondition after `pcc_ep`. -/
local macro "ep_atD" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simp only [SiteRegs, BaseRegs, PostFirstRegs, WriteBaseRegs, StoreRegs,
      LoopRegsAt, LanePredsAt, PartialUpAt, b32, b64, w32] at *
    ep_regs at *
    pcc_post [pcc_arith, Nat.mod_mod, Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Int.reduceSub,
      ep_not_le_32_24, ep_not_ge_24_32, ep_min_31_32, ep_min_8_32, ep_min_beq_max,
      ep_trunc32_idem,
      Nat.cast_inj, Int.ofNat_inj, natCast_ne, Int.ofNat_lt,
      Int.ofNat_le, itype_u_beq_s, itype_s_beq_s, Bool.false_eq_true, ↓reduceIte,
      b32, b64, w32, ctaW, laneW, paramW, headsW, addrU, addrS,
      r32, i32, add32, addi, sub32, mul32, mad32, min32, shrs, shru, shl, andi, xor32,
      not32, popc, scmp, scmpi, sel, sdiv, fdiv, ps1, psk, prefixOf, prefixD, partialAt,
      tilesOf, skipFirst, reqOf, skipLoop, tlOf, batchOf, chosen, votePred,
      param, $ts,*]
    all_goals (first
      | rfl
      | (simp_all [Option.some.injEq, Value.pred.injEq, skipFirst, skipLoop, scmp, scmpi,
           PTX.compare, laneW, paramW, ctaW, headsW, addi, reqOf, batchOf, r32, i32, pcc_arith,
           BitVec.toNat_ofNat, Nat.mod_mod, ep_mod32_mod64, ep_trunc32_idem, ep_toSigned32_mod,
           ep_toSigned32_trunc, ge_iff_le, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast,
           ep_natCast_ne, Int.ofNat_inj, Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_true,
           Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff, Bool.false_eq_true,
           ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not, Int.not_lt]
         (try grind)
         done))))

/-! ### 6.1 `start` (pc 2769) -/

private theorem stepAt_start {p : Params} {L : Launch} {g : Nat} {d : D}
    (hs : d.site = .start) : (code p L g).toInline.StepAt d := by
  rcases d with ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩
  simp only at hs; subst hs
  refine stepAt_of_post Shard2.code_setMaxReg_2 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hflt, hsub, hacc, hbase, hbatch⟩ := hat
  obtain ⟨inst, -, hu⟩ := site_set_max_reg Shard2.code_setMaxReg_2 Shard2.code_setMaxReg_2
    (by decide) hf
  obtain rfl := Option.some.inj hu
  ep_regs at hbatch
  have h595 : ∃ t1, execPath Assumptions.all L g Paths2.path_entry_595 (PTX.next t) = some t1 ∧
      t1.pc = (if scmp .gt .s (laneW L g) (BitVec.ofNat 64 p.batch) then 2777 else 2774) ∧
      t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      BaseRegs p L g t1 ∧ t1.regs 7228 = some (b32 p.batch) ∧
      t1.regs 1201 = some (w32 (laneW L g)) ∧ t1.regs 7217 = some (w32 (i32 0)) := by
    rw [execPath_next_over hflt]
    by_cases hgt : scmp .gt .s (laneW L g) (BitVec.ofNat 64 p.batch) = true
    · apply Exists.intro; constructor
      · dsimp only [Paths2.path_entry_595]
        pcc_ep [hpc, hsub, hacc, hbatch, hgt, pcc_arith, b32, w32, laneW, r32, i32, scmp,
          sregValue]
      · refine ⟨by simp [hgt], rfl, rfl, rfl, baseRegs_over hbase, ?_, ?_, ?_⟩ <;>
          pcc_post [hbatch, pcc_arith, b32, w32, laneW, i32]
    · have hgt' : scmp .gt .s (laneW L g) (BitVec.ofNat 64 p.batch) = false := by
        cases h : scmp .gt .s (laneW L g) (BitVec.ofNat 64 p.batch) <;> simp_all
      apply Exists.intro; constructor
      · dsimp only [Paths2.path_entry_595]
        pcc_ep [hpc, hsub, hacc, hbatch, hgt', pcc_arith, b32, w32, laneW, r32, i32, scmp,
          sregValue]
      · refine ⟨by simp [hgt'], rfl, rfl, rfl, baseRegs_over hbase, ?_, ?_, ?_⟩ <;>
          pcc_post [hbatch, pcc_arith, b32, w32, laneW, i32]
  obtain ⟨t1, hx1, hpc1, hflt1, hsub1, hacc1, hbase1, hbatch1, h1201, h7217⟩ := h595
  by_cases hgt : scmp .gt .s (laneW L g) (BitVec.ofNat 64 p.batch) = true
  · simp only [hgt, ↓reduceIte] at hpc1
    refine .lands (path := Paths2.path_entry_595)
      (by simp [code, succ, hgt]; rfl) Paths2.path_entry_595_ok ⟨t1, hx1, ?_, trivial⟩
    refine ⟨hpc1, hflt1, hsub1, hacc1, hbase1, ?_, ?_, ?_⟩ <;> ep_regs <;> assumption
  · simp only [hgt] at hpc1
    have h7506 : t1.regs 7506 = some (b64 p.cuQBase) := by
      have := hbase1.2.2.2.2.2.2.2.2; ep_regs at this; exact this
    refine lands_append (d := ⟨.start, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur,
      bal, pv, nt, c0, c1⟩) (by simp [code, succ, hgt]; rfl) Paths2.path_entry_595_ok
      Paths2.path_entry_596_ok hx1 ?_
    apply Exists.intro; refine ⟨?_, ?_, trivial⟩
    · dsimp only [Paths2.path_entry_596]
      pcc_ep [hpc1, hflt1, hsub1, hacc1, h1201, h7506, pcc_arith, b64, w32, laneW, r32, i32]
    · ep_atD [hbatch1, h1201, hbase1]

/-! ### 6.2 `word` (pcs 2776, 2835, 2989, 3043) -/

private theorem stepAt_word {p : Params} {L : Launch} {g : Nat} {d : D} {k : Scan}
    (hs : d.site = .word k) : (code p L g).toInline.StepAt d := by
  rcases d with ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩
  simp only at hs; subst hs
  cases k with
  | first =>
    refine stepAt_of_post Shard2.code_load_42 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hbase, hbatch, hlane, haddr⟩ := hat
    ep_regs at hbatch hlane haddr
    dsimp only [Shard2.instr_load_42] at hf
    obtain ⟨bs, he, hcont⟩ := fires_load32_cont hf hsub hacc haddr
    cases hrb : rebuild 3 bs with
    | error f =>
      rw [hrb] at hcont
      exact .fault (by simp [code, succ, he, hrb]) (by rw [hcont])
    | ok v =>
      rw [hrb] at hcont; subst hcont
      cases v with
      | bits bw x =>
        by_cases hbw : bw = 32
        · subst hbw
          refine .here (by simp [code, succ, he, hrb, word32]; rfl) ?_ trivial
          refine ⟨by simp only [PTX.next, setReg, hpc, Site.pc, Scan.word, Scan.down],
            by simp [PTX.next, setReg, hflt],
            by simp [PTX.next, setReg, hsub], by simp [PTX.next, setReg, hacc], ?_⟩
          simp only [SiteRegs, BaseRegs]; ep_regs
          simp only [BaseRegs] at hbase; ep_regs at hbase
          pcc_post [hbase, hbatch, hlane, PTX.next, setReg, Function.update]
        · exact .stop (by simp [code, succ, he, hrb, word32, hbw])
      | _ => exact .stop (by simp [code, succ, he, hrb, word32])
  | loop =>
    refine stepAt_of_post Shard3.code_load_43 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, hbatch, hloop, haddr⟩ := hat
    ep_regs at hbatch haddr
    dsimp only [Shard3.instr_load_43] at hf
    obtain ⟨bs, he, hcont⟩ := fires_load32_cont hf hsub hacc haddr
    cases hrb : rebuild 3 bs with
    | error f =>
      rw [hrb] at hcont
      exact .fault (by simp [code, succ, he, hrb]) (by rw [hcont])
    | ok v =>
      rw [hrb] at hcont; subst hcont
      cases v with
      | bits bw x =>
        by_cases hbw : bw = 32
        · subst hbw
          have hlane : t.regs 1201 = some (w32 (laneW L g)) := by
            have := hpf.1; ep_regs at this; exact this
          refine .lands (path := Paths3.path_entry_610)
            (by simp [code, succ, he, hrb, word32]; rfl) Paths3.path_entry_610_ok ?_
          dsimp only [Lands]
          rw [execPath_next_setReg hflt]
          apply Exists.intro; refine ⟨?_, ?_, trivial⟩
          · dsimp only [Paths3.path_entry_610]
            pcc_ep [hpc, hsub, hacc, hlane, pcc_arith, w32, laneW, r32, i32]
          · ep_atD [hbase, hpf, hbatch, hloop]
        · exact .stop (by simp [code, succ, he, hrb, word32, hbw])
      | _ => exact .stop (by simp [code, succ, he, hrb, word32])
  | second =>
    refine stepAt_of_post Shard3.code_load_46 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, hbatch, haddr⟩ := hat
    ep_regs at hbatch haddr
    dsimp only [Shard3.instr_load_46] at hf
    obtain ⟨bs, he, hcont⟩ := fires_load32_cont hf hsub hacc haddr
    cases hrb : rebuild 3 bs with
    | error f =>
      rw [hrb] at hcont
      exact .fault (by simp [code, succ, he, hrb]) (by rw [hcont])
    | ok v =>
      rw [hrb] at hcont; subst hcont
      cases v with
      | bits bw x =>
        by_cases hbw : bw = 32
        · subst hbw
          refine .here (by simp [code, succ, he, hrb, word32]; rfl) ?_ trivial
          refine ⟨by simp only [PTX.next, setReg, hpc, Site.pc, Scan.word, Scan.down],
            by simp [PTX.next, setReg, hflt],
            by simp [PTX.next, setReg, hsub], by simp [PTX.next, setReg, hacc], ?_⟩
          simp only [SiteRegs, BaseRegs, PostFirstRegs]; ep_regs
          simp only [BaseRegs] at hbase; simp only [PostFirstRegs] at hpf; ep_regs at hbase hpf
          pcc_post [hbase, hpf, hbatch, PTX.next, setReg, Function.update]
        · exact .stop (by simp [code, succ, he, hrb, word32, hbw])
      | _ => exact .stop (by simp [code, succ, he, hrb, word32])
  | loop2 =>
    refine stepAt_of_post Shard3.code_load_47 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, hbatch, hloop, haddr⟩ := hat
    ep_regs at hbatch haddr
    dsimp only [Shard3.instr_load_47] at hf
    obtain ⟨bs, he, hcont⟩ := fires_load32_cont hf hsub hacc haddr
    cases hrb : rebuild 3 bs with
    | error f =>
      rw [hrb] at hcont
      exact .fault (by simp [code, succ, he, hrb]) (by rw [hcont])
    | ok v =>
      rw [hrb] at hcont; subst hcont
      cases v with
      | bits bw x =>
        by_cases hbw : bw = 32
        · subst hbw
          have hlane : t.regs 1201 = some (w32 (laneW L g)) := by
            have := hpf.1; ep_regs at this; exact this
          refine .lands (path := Paths3.path_entry_657)
            (by simp [code, succ, he, hrb, word32]; rfl) Paths3.path_entry_657_ok ?_
          dsimp only [Lands]
          rw [execPath_next_setReg hflt]
          apply Exists.intro; refine ⟨?_, ?_, trivial⟩
          · dsimp only [Paths3.path_entry_657]
            pcc_ep [hpc, hsub, hacc, hlane, pcc_arith, w32, laneW, r32, i32]
          · ep_atD [hbase, hpf, hbatch, hloop]
        · exact .stop (by simp [code, succ, he, hrb, word32, hbw])
      | _ => exact .stop (by simp [code, succ, he, hrb, word32])

/-! ### 6.3 `down` (pcs 2777, 2837, 2990, 3045) -/

private theorem run_down_first {p : Params} {L : Launch} {g : Nat} {t : TState}
    {x w : BitVec 64}
    (hpc : t.pc = 2777) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hbase : BaseRegs p L g t)
    (hbatch : t.regs 7228 = some (b32 p.batch))
    (hlane : t.regs 1201 = some (w32 (laneW L g)))
    (hw : t.regs 7217 = some (w32 w))
    (hsk' : skipFirst p L g = false) :
    let r := sub32 x w
    let s0 := add32 r (shru (shrs r 31) 24)
    ∃ t1,
      execPath Assumptions.all L g (Paths2.path_entry_597 ++ Paths3.path_entry_598.take 3)
        (PTX.next (setReg t 2308 (w32 x))) = some t1 ∧
      t1.pc = 2788 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      BaseRegs p L g t1 ∧ t1.regs 7228 = some (b32 p.batch) ∧
      t1.regs 1201 = some (w32 (laneW L g)) ∧ t1.regs 268 = some (.pred false) ∧
      t1.regs 1202 = some (w32 r) ∧ t1.regs 2311 = some (w32 s0) := by
  dsimp only
  rw [execPath_next_setReg hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths2.path_entry_597, Paths3.path_entry_598, List.take, List.append]
    pcc_ep [hpc, hsub, hacc, hbatch, hlane, hw, hsk', pcc_arith, b32, w32,
      laneW, r32, i32, scmp, scmpi, skipFirst]
  · refine ⟨rfl, rfl, rfl, rfl, baseRegs_over hbase, ?_, ?_, ?_, ?_, ?_⟩
    · pcc_post [hbatch]
    · pcc_post [hlane]
    · simp only [PTX.V5.Tactics.reduceToRegsOver, Option.some.injEq, Value.pred.injEq]
      simp_all [skipFirst, scmp, scmpi, PTX.compare, laneW, r32, i32, pcc_arith,
        BitVec.toNat_ofNat, ep_mod32_mod64, ep_toSigned32_mod, Nat.reducePow,
        decide_eq_true_eq]
    · pcc_post [sub32, w32, r32, pcc_arith]
    · pcc_post [add32, sub32, shru, shrs, w32, r32, pcc_arith,
        ep_not_le_32_24, ep_not_ge_24_32, ep_min_31_32, Nat.reducePow, Nat.reduceMod,
        Bool.false_eq_true, ↓reduceIte]

private theorem run_down_first_skip {p : Params} {m : Mem0} {L : Launch} {g : Nat} {t : TState}
    {e : Event} {d : D} {x : BitVec 64}
    (hp : Pre p L m) (hpc : t.pc = 2777) (hflt : t.fault = none) (hsub : t.sub = 0)
    (hacc : t.acc = [])
    (hbase : BaseRegs p L g t)
    (hbatch : t.regs 7228 = some (b32 p.batch))
    (hlane : t.regs 1201 = some (w32 (laneW L g)))
    (hw : t.regs 7217 = some (w32 d.w))
    (hsk : skipFirst p L g = true)
    (hn : (code p L g).next d e = some (some
      { d with site := .up .first 0, dn := x, tl := tlOf p L g .first d x })) :
    Step.Post (code p L g).toInline d e (PTX.next (setReg t 2308 (w32 x))) := by
  have hp17 := lParam17 hp
  refine .lands (path := Paths2.path_entry_597 ++ Paths3.path_entry_599)
    hn
    (Step.checkCodeTable_append Paths2.path_entry_597_ok Paths3.path_entry_599_ok) ?_
  dsimp only [Lands]
  rw [execPath_next_setReg hflt]
  apply Exists.intro; refine ⟨?_, ?_, trivial⟩
  · dsimp only [Paths2.path_entry_597, Paths3.path_entry_599, List.append]
    pcc_ep [hpc, hsub, hacc, hbatch, hlane, hw, hsk, hp17, pcc_arith, b32, w32,
      laneW, r32, i32, scmp, scmpi, skipFirst]
  · ep_atD [hbase, hbatch, hlane, hsk]

private theorem run_down_first_continue {p : Params} {m : Mem0} {L : Launch} {g : Nat} {t : TState}
    {e : Event} {d : D} {x : BitVec 64}
    (hp : Pre p L m) (hpc : t.pc = 2777) (hflt : t.fault = none) (hsub : t.sub = 0)
    (hacc : t.acc = [])
    (hbase : BaseRegs p L g t)
    (hbatch : t.regs 7228 = some (b32 p.batch))
    (hlane : t.regs 1201 = some (w32 (laneW L g)))
    (hw : t.regs 7217 = some (w32 d.w))
    (hsk' : skipFirst p L g = false)
    (hn : (code p L g).next d e = some (some
      { d with site := .up .first 0, dn := x, tl := tlOf p L g .first d x })) :
    Step.Post (code p L g).toInline d e (PTX.next (setReg t 2308 (w32 x))) := by
  have hp17 := lParam17 hp
  let r := sub32 x d.w
  let s0 := add32 r (shru (shrs r 31) 24)
  have h1 := run_down_first (x := x) hpc hflt hsub hacc hbase hbatch hlane hw hsk'
  obtain ⟨t1, hx1, hpc1, hflt1, hsub1, hacc1, hb1, hba1, hla1, h268_1, hr1, hs1⟩ := h1
  refine .lands
    (path := Paths2.path_entry_597 ++ Paths3.path_entry_598 ++ Paths3.path_entry_599)
    hn
    (Step.checkCodeTable_append
      (Step.checkCodeTable_append Paths2.path_entry_597_ok Paths3.path_entry_598_ok)
      Paths3.path_entry_599_ok) ?_
  dsimp only [Lands]
  have hsp : Paths2.path_entry_597 ++ Paths3.path_entry_598 ++ Paths3.path_entry_599 =
      Paths2.path_entry_597 ++ Paths3.path_entry_598.take 3 ++
      (Paths3.path_entry_598.drop 3 ++ Paths3.path_entry_599) := by rfl
  rw [hsp, execPath_append, hx1, Option.bind_some]
  apply Exists.intro; refine ⟨?_, ?_, trivial⟩
  · dsimp only [Paths3.path_entry_598, Paths3.path_entry_599, List.drop, List.append]
    pcc_ep [hpc1, hflt1, hsub1, hacc1, hr1, hs1, hp17, pcc_arith, b32, w32, r32, i32]
  · ep_atD [hb1, hba1, hla1, h268_1, hsk', s0, r]

private theorem stepAt_down_first {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : D} (hs : d.site = .down .first) : (code p L g).toInline.StepAt d := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  rcases d with ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩
  simp only at hs; subst hs
  refine stepAt_of_post Shard2.code_shfl_274 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hflt, hsub, hacc, hbase, hbatch, hlane, hw⟩ := hat
  ep_regs at hbatch hlane hw
  have hva : readValue L g t 32 (.reg 7217) = .ok (w32 w) := by
    simp [readValue, readReg, hw, pure, Except.pure]
  obtain ⟨recv, ok, he, hu⟩ := site_shfl (p := none) Shard2.code_shfl_274 Shard2.code_shfl_274
    readBits_mask32 (by decide) hb32 hva rfl (readBits_imm (n := 1) (by decide))
    (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      by_cases hsk : skipFirst p L g = true
      · refine run_down_first_skip (x := x) hp hpc hflt hsub hacc hbase hbatch hlane hw hsk ?_
        rw [he]
        rfl
      · refine run_down_first_continue (x := x) hp hpc hflt hsub hacc hbase
          hbatch hlane hw (Bool.eq_false_iff.mpr hsk) ?_
        rw [he]
        rfl
    · exact .stop (by simp [code, succ, he, word32, hbw])
  | _ => exact .stop (by simp [code, succ, he, word32])

private theorem run_down_loop {p : Params} {L : Launch} {g : Nat} {t : TState}
    {d : D} {x : BitVec 64}
    (hpc : t.pc = 2837) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hbase : BaseRegs p L g t)
    (hpf : PostFirstRegs p L g t)
    (hbatch : t.regs 7228 = some (b32 p.batch))
    (hlane : t.regs 1201 = some (w32 (laneW L g)))
    (hw : t.regs 7219 = some (w32 d.w))
    (hloop : LoopRegsAt p L g false d 2821 2829 2823 2826 t)
    (hreq : t.regs 1205 = some (w32 (reqOf L g d.grp)))
    (h31 : t.regs 280 = some (.pred (scmpi .eq .b (laneW L g) 31)))
    (hsk' : skipLoop p L g false d.grp = false) :
    let r := sub32 x d.w
    let s0 := add32 r (shru (shrs r 31) 24)
    ∃ t1,
      execPath Assumptions.all L g (Paths3.path_entry_611 ++ Paths3.path_entry_612.take 3)
        (PTX.next (setReg t 2329 (w32 x))) = some t1 ∧
      t1.pc = 2846 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      BaseRegs p L g t1 ∧ PostFirstRegs p L g t1 ∧
      t1.regs 7228 = some (b32 p.batch) ∧
      LoopRegsAt p L g false d 2821 2829 2823 2826 t1 ∧
      t1.regs 1201 = some (w32 (laneW L g)) ∧
      t1.regs 1206 = some (w32 r) ∧ t1.regs 2332 = some (w32 s0) := by
  dsimp only
  rw [execPath_next_setReg hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths3.path_entry_611, Paths3.path_entry_612, List.take, List.append]
    pcc_ep [hpc, hsub, hacc, hbatch, hlane, hreq, h31, hw, hsk', pcc_arith, b32, w32,
      laneW, r32, i32, scmp, scmpi, skipLoop, batchOf]
  · refine ⟨rfl, rfl, rfl, rfl, baseRegs_over hbase, postFirstRegs_over hpf,
      ?_, ?_, ?_, ?_, ?_⟩
    · pcc_post [hbatch]
    · simp only [LoopRegsAt] at hloop ⊢; ep_regs at hloop ⊢; pcc_post [hloop]
    · pcc_post [hlane]
    · pcc_post [sub32, w32, r32, pcc_arith]
    · pcc_post [add32, sub32, shru, shrs, w32, r32, pcc_arith,
        ep_not_le_32_24, ep_not_ge_24_32, ep_min_31_32, Nat.reducePow, Nat.reduceMod,
        Bool.false_eq_true, ↓reduceIte]

private theorem run_down_loop_skip {p : Params} {L : Launch} {g : Nat} {t : TState}
    {e : Event} {d : D} {x : BitVec 64}
    (hpc : t.pc = 2837) (hflt : t.fault = none) (hsub : t.sub = 0)
    (hacc : t.acc = [])
    (hbase : BaseRegs p L g t)
    (hpf : PostFirstRegs p L g t)
    (hbatch : t.regs 7228 = some (b32 p.batch))
    (hlane : t.regs 1201 = some (w32 (laneW L g)))
    (hw : t.regs 7219 = some (w32 d.w))
    (hloop : LoopRegsAt p L g false d 2821 2829 2823 2826 t)
    (hreq : t.regs 1205 = some (w32 (reqOf L g d.grp)))
    (h31 : t.regs 280 = some (.pred (scmpi .eq .b (laneW L g) 31)))
    (hsk : skipLoop p L g false d.grp = true)
    (hn : (code p L g).next d e = some (some
      { d with site := .up .loop 0, dn := x, tl := tlOf p L g .loop d x })) :
    Step.Post (code p L g).toInline d e (PTX.next (setReg t 2329 (w32 x))) := by
  refine .lands (path := Paths3.path_entry_611 ++ Paths3.path_entry_613)
    hn
    (Step.checkCodeTable_append Paths3.path_entry_611_ok Paths3.path_entry_613_ok) ?_
  dsimp only [Lands]
  rw [execPath_next_setReg hflt]
  apply Exists.intro; refine ⟨?_, ?_, trivial⟩
  · dsimp only [Paths3.path_entry_611, Paths3.path_entry_613, List.append]
    pcc_ep [hpc, hsub, hacc, hbatch, hlane, hreq, h31, hw, hsk, pcc_arith, b32, w32,
      laneW, r32, i32, scmp, scmpi, skipLoop, batchOf]
  · ep_atD [hbase, hpf, hbatch, hloop, hsk]

private theorem run_down_loop_continue {p : Params} {L : Launch} {g : Nat} {t : TState}
    {e : Event} {d : D} {x : BitVec 64}
    (hpc : t.pc = 2837) (hflt : t.fault = none) (hsub : t.sub = 0)
    (hacc : t.acc = [])
    (hbase : BaseRegs p L g t)
    (hpf : PostFirstRegs p L g t)
    (hbatch : t.regs 7228 = some (b32 p.batch))
    (hlane : t.regs 1201 = some (w32 (laneW L g)))
    (hw : t.regs 7219 = some (w32 d.w))
    (hloop : LoopRegsAt p L g false d 2821 2829 2823 2826 t)
    (hreq : t.regs 1205 = some (w32 (reqOf L g d.grp)))
    (h31 : t.regs 280 = some (.pred (scmpi .eq .b (laneW L g) 31)))
    (hsk' : skipLoop p L g false d.grp = false)
    (hn : (code p L g).next d e = some (some
      { d with site := .up .loop 0, dn := x, tl := tlOf p L g .loop d x })) :
    Step.Post (code p L g).toInline d e (PTX.next (setReg t 2329 (w32 x))) := by
  let r := sub32 x d.w
  let s0 := add32 r (shru (shrs r 31) 24)
  have h1 := run_down_loop (x := x) hpc hflt hsub hacc hbase hpf hbatch
    hlane hw hloop hreq h31 hsk'
  obtain ⟨t1, hx1, hpc1, hflt1, hsub1, hacc1, hb1, hpf1, hba1, hlo1, hla1, hr1, hs1⟩ := h1
  refine .lands
    (path := Paths3.path_entry_611 ++ Paths3.path_entry_612 ++ Paths3.path_entry_613)
    hn
    (Step.checkCodeTable_append
      (Step.checkCodeTable_append Paths3.path_entry_611_ok Paths3.path_entry_612_ok)
      Paths3.path_entry_613_ok) ?_
  dsimp only [Lands]
  have hsp : Paths3.path_entry_611 ++ Paths3.path_entry_612 ++ Paths3.path_entry_613 =
      Paths3.path_entry_611 ++ Paths3.path_entry_612.take 3 ++
      (Paths3.path_entry_612.drop 3 ++ Paths3.path_entry_613) := by rfl
  rw [hsp, execPath_append, hx1, Option.bind_some]
  apply Exists.intro; refine ⟨?_, ?_, trivial⟩
  · dsimp only [Paths3.path_entry_612, Paths3.path_entry_613, List.drop, List.append]
    pcc_ep [hpc1, hflt1, hsub1, hacc1, hla1, hr1, hs1, pcc_arith, w32, laneW, r32, i32]
  · ep_atD [hb1, hpf1, hba1, hlo1, hsk', s0, r]

private theorem stepAt_down_loop {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : D} (hs : d.site = .down .loop) : (code p L g).toInline.StepAt d := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  rcases d with ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩
  simp only at hs; subst hs
  refine stepAt_of_post Shard3.code_shfl_281 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, hbatch, hloop, h31, hw⟩ := hat
  ep_regs at hbatch h31 hw
  have hlane : t.regs 1201 = some (w32 (laneW L g)) := by
    have := hpf.1; ep_regs at this; exact this
  have hreq : t.regs 1205 = some (w32 (reqOf L g grp)) := by
    have := hloop.2.1; ep_regs at this; exact this
  have hva : readValue L g t 32 (.reg 7219) = .ok (w32 w) := by
    simp [readValue, readReg, hw, pure, Except.pure]
  obtain ⟨recv, ok, he, hu⟩ := site_shfl (p := none) Shard3.code_shfl_281 Shard3.code_shfl_281
    readBits_mask32 (by decide) hb32 hva rfl (readBits_imm (n := 1) (by decide))
    (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      by_cases hsk : skipLoop p L g false grp = true
      · refine run_down_loop_skip (x := x) hpc hflt hsub hacc hbase hpf
          hbatch hlane hw hloop hreq h31 hsk ?_
        rw [he]
        rfl
      · refine run_down_loop_continue (x := x) hpc hflt hsub hacc hbase hpf
          hbatch hlane hw hloop hreq h31 (Bool.eq_false_iff.mpr hsk) ?_
        rw [he]
        rfl
    · exact .stop (by simp [code, succ, he, word32, hbw])
  | _ => exact .stop (by simp [code, succ, he, word32])

private theorem run_down_second {p : Params} {L : Launch} {g : Nat} {t : TState}
    {x w : BitVec 64}
    (hpc : t.pc = 2990) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hbase : BaseRegs p L g t)
    (hpf : PostFirstRegs p L g t)
    (hbatch : t.regs 7147 = some (w32 (paramW p.batch)))
    (hlane : t.regs 1201 = some (w32 (laneW L g)))
    (hw : t.regs 7229 = some (w32 w))
    (h268 : t.regs 268 = some (.pred (skipFirst p L g)))
    (hsk' : skipFirst p L g = false) :
    let r := sub32 x w
    let s0 := add32 r (shru (shrs r 31) 24)
    ∃ t1,
      execPath Assumptions.all L g (Paths3.path_entry_644 ++ Paths3.path_entry_645.take 3)
        (PTX.next (setReg t 2401 (w32 x))) = some t1 ∧
      t1.pc = 2997 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      BaseRegs p L g t1 ∧ PostFirstRegs p L g t1 ∧
      t1.regs 7147 = some (w32 (paramW p.batch)) ∧
      t1.regs 1201 = some (w32 (laneW L g)) ∧
      t1.regs 1209 = some (w32 r) ∧ t1.regs 2404 = some (w32 s0) := by
  dsimp only
  rw [execPath_next_setReg hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths3.path_entry_644, Paths3.path_entry_645, List.take, List.append]
    pcc_ep [hpc, hsub, hacc, hlane, h268, hw, hsk', pcc_arith, w32, laneW, r32, i32]
  · refine ⟨rfl, rfl, rfl, rfl, baseRegs_over hbase, postFirstRegs_over hpf,
      ?_, ?_, ?_, ?_⟩
    · pcc_post [hbatch]
    · pcc_post [hlane]
    · pcc_post [sub32, w32, r32, pcc_arith]
    · pcc_post [add32, sub32, shru, shrs, w32, r32, pcc_arith,
        ep_not_le_32_24, ep_not_ge_24_32, ep_min_31_32, Nat.reducePow, Nat.reduceMod,
        Bool.false_eq_true, ↓reduceIte]

private theorem run_down_second_skip {p : Params} {L : Launch} {g : Nat} {t : TState}
    {e : Event} {d : D} {x : BitVec 64}
    (hpc : t.pc = 2990) (hflt : t.fault = none) (hsub : t.sub = 0)
    (hacc : t.acc = [])
    (hbase : BaseRegs p L g t)
    (hpf : PostFirstRegs p L g t)
    (hbatch : t.regs 7147 = some (w32 (paramW p.batch)))
    (hlane : t.regs 1201 = some (w32 (laneW L g)))
    (hw : t.regs 7229 = some (w32 d.w))
    (h268 : t.regs 268 = some (.pred (skipFirst p L g)))
    (hsk : skipFirst p L g = true)
    (hn : (code p L g).next d e = some (some
      { d with site := .up .second 0, dn := x, tl := tlOf p L g .second d x })) :
    Step.Post (code p L g).toInline d e (PTX.next (setReg t 2401 (w32 x))) := by
  refine .lands (path := Paths3.path_entry_644 ++ Paths3.path_entry_646)
    hn
    (Step.checkCodeTable_append Paths3.path_entry_644_ok Paths3.path_entry_646_ok) ?_
  dsimp only [Lands]
  rw [execPath_next_setReg hflt]
  apply Exists.intro; refine ⟨?_, ?_, trivial⟩
  · dsimp only [Paths3.path_entry_644, Paths3.path_entry_646, List.append]
    pcc_ep [hpc, hsub, hacc, hlane, h268, hw, hsk, pcc_arith, w32, laneW, r32, i32]
  · ep_atD [hbase, hpf, hbatch, hsk]

private theorem run_down_second_continue {p : Params} {L : Launch} {g : Nat} {t : TState}
    {e : Event} {d : D} {x : BitVec 64}
    (hpc : t.pc = 2990) (hflt : t.fault = none) (hsub : t.sub = 0)
    (hacc : t.acc = [])
    (hbase : BaseRegs p L g t)
    (hpf : PostFirstRegs p L g t)
    (hbatch : t.regs 7147 = some (w32 (paramW p.batch)))
    (hlane : t.regs 1201 = some (w32 (laneW L g)))
    (hw : t.regs 7229 = some (w32 d.w))
    (h268 : t.regs 268 = some (.pred (skipFirst p L g)))
    (hsk' : skipFirst p L g = false)
    (hn : (code p L g).next d e = some (some
      { d with site := .up .second 0, dn := x, tl := tlOf p L g .second d x })) :
    Step.Post (code p L g).toInline d e (PTX.next (setReg t 2401 (w32 x))) := by
  let r := sub32 x d.w
  let s0 := add32 r (shru (shrs r 31) 24)
  have h1 := run_down_second (x := x) hpc hflt hsub hacc hbase hpf hbatch hlane hw h268 hsk'
  obtain ⟨t1, hx1, hpc1, hflt1, hsub1, hacc1, hb1, hpf1, hba1, hla1, hr1, hs1⟩ := h1
  refine .lands
    (path := Paths3.path_entry_644 ++ Paths3.path_entry_645 ++ Paths3.path_entry_646)
    hn
    (Step.checkCodeTable_append
      (Step.checkCodeTable_append Paths3.path_entry_644_ok Paths3.path_entry_645_ok)
      Paths3.path_entry_646_ok) ?_
  dsimp only [Lands]
  have hsp : Paths3.path_entry_644 ++ Paths3.path_entry_645 ++ Paths3.path_entry_646 =
      Paths3.path_entry_644 ++ Paths3.path_entry_645.take 3 ++
      (Paths3.path_entry_645.drop 3 ++ Paths3.path_entry_646) := by rfl
  rw [hsp, execPath_append, hx1, Option.bind_some]
  apply Exists.intro; refine ⟨?_, ?_, trivial⟩
  · dsimp only [Paths3.path_entry_645, Paths3.path_entry_646, List.drop, List.append]
    pcc_ep [hpc1, hflt1, hsub1, hacc1, hla1, hr1, hs1, pcc_arith, w32, laneW, r32, i32]
  · ep_atD [hb1, hpf1, hba1, hsk', s0, r]

private theorem stepAt_down_second {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : D} (hs : d.site = .down .second) : (code p L g).toInline.StepAt d := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  rcases d with ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩
  simp only at hs; subst hs
  refine stepAt_of_post Shard3.code_shfl_290 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, hbatch, hw⟩ := hat
  ep_regs at hbatch hw
  have hlane : t.regs 1201 = some (w32 (laneW L g)) := by
    have := hpf.1; ep_regs at this; exact this
  have h268 : t.regs 268 = some (.pred (skipFirst p L g)) := by
    have := hpf.2.1; ep_regs at this; exact this
  have hva : readValue L g t 32 (.reg 7229) = .ok (w32 w) := by
    simp [readValue, readReg, hw, pure, Except.pure]
  obtain ⟨recv, ok, he, hu⟩ := site_shfl (p := none) Shard3.code_shfl_290 Shard3.code_shfl_290
    readBits_mask32 (by decide) hb32 hva rfl (readBits_imm (n := 1) (by decide))
    (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      by_cases hsk : skipFirst p L g = true
      · refine run_down_second_skip (x := x) hpc hflt hsub hacc hbase hpf
          hbatch hlane hw h268 hsk ?_
        rw [he]
        rfl
      · refine run_down_second_continue (x := x) hpc hflt hsub hacc hbase hpf
          hbatch hlane hw h268 (Bool.eq_false_iff.mpr hsk) ?_
        rw [he]
        rfl
    · exact .stop (by simp [code, succ, he, word32, hbw])
  | _ => exact .stop (by simp [code, succ, he, word32])

private theorem run_down_loop2 {p : Params} {L : Launch} {g : Nat} {t : TState}
    {d : D} {x : BitVec 64}
    (hpc : t.pc = 3045) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hbase : BaseRegs p L g t)
    (hpf : PostFirstRegs p L g t)
    (hbatch : t.regs 7147 = some (w32 (paramW p.batch)))
    (hlane : t.regs 1201 = some (w32 (laneW L g)))
    (hw : t.regs 7231 = some (w32 d.w))
    (hloop : LoopRegsAt p L g true d 3029 3037 3031 3034 t)
    (hreq : t.regs 1212 = some (w32 (reqOf L g d.grp)))
    (h31 : t.regs 319 = some (.pred (scmpi .eq .b (laneW L g) 31)))
    (hsk' : skipLoop p L g true d.grp = false) :
    let r := sub32 x d.w
    let s0 := add32 r (shru (shrs r 31) 24)
    ∃ t1,
      execPath Assumptions.all L g (Paths3.path_entry_658 ++ Paths3.path_entry_659.take 3)
        (PTX.next (setReg t 2422 (w32 x))) = some t1 ∧
      t1.pc = 3054 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      BaseRegs p L g t1 ∧ PostFirstRegs p L g t1 ∧
      t1.regs 7147 = some (w32 (paramW p.batch)) ∧
      LoopRegsAt p L g true d 3029 3037 3031 3034 t1 ∧
      t1.regs 1201 = some (w32 (laneW L g)) ∧
      t1.regs 1213 = some (w32 r) ∧ t1.regs 2425 = some (w32 s0) := by
  dsimp only
  rw [execPath_next_setReg hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths3.path_entry_658, Paths3.path_entry_659, List.take, List.append]
    pcc_ep [hpc, hsub, hacc, hbatch, hlane, hreq, h31, hw, hsk', pcc_arith, w32,
      laneW, r32, i32, scmp, scmpi, skipLoop, batchOf]
  · refine ⟨rfl, rfl, rfl, rfl, baseRegs_over hbase, postFirstRegs_over hpf,
      ?_, ?_, ?_, ?_, ?_⟩
    · pcc_post [hbatch]
    · simp only [LoopRegsAt] at hloop ⊢; ep_regs at hloop ⊢; pcc_post [hloop]
    · pcc_post [hlane]
    · pcc_post [sub32, w32, r32, pcc_arith]
    · pcc_post [add32, sub32, shru, shrs, w32, r32, pcc_arith,
        ep_not_le_32_24, ep_not_ge_24_32, ep_min_31_32, Nat.reducePow, Nat.reduceMod,
        Bool.false_eq_true, ↓reduceIte]

private theorem run_down_loop2_skip {p : Params} {L : Launch} {g : Nat} {t : TState}
    {e : Event} {d : D} {x : BitVec 64}
    (hpc : t.pc = 3045) (hflt : t.fault = none) (hsub : t.sub = 0)
    (hacc : t.acc = [])
    (hbase : BaseRegs p L g t)
    (hpf : PostFirstRegs p L g t)
    (hbatch : t.regs 7147 = some (w32 (paramW p.batch)))
    (hlane : t.regs 1201 = some (w32 (laneW L g)))
    (hw : t.regs 7231 = some (w32 d.w))
    (hloop : LoopRegsAt p L g true d 3029 3037 3031 3034 t)
    (hreq : t.regs 1212 = some (w32 (reqOf L g d.grp)))
    (h31 : t.regs 319 = some (.pred (scmpi .eq .b (laneW L g) 31)))
    (hsk : skipLoop p L g true d.grp = true)
    (hn : (code p L g).next d e = some (some
      { d with site := .up .loop2 0, dn := x, tl := tlOf p L g .loop2 d x })) :
    Step.Post (code p L g).toInline d e (PTX.next (setReg t 2422 (w32 x))) := by
  refine .lands (path := Paths3.path_entry_658 ++ Paths3.path_entry_660)
    hn
    (Step.checkCodeTable_append Paths3.path_entry_658_ok Paths3.path_entry_660_ok) ?_
  dsimp only [Lands]
  rw [execPath_next_setReg hflt]
  apply Exists.intro; refine ⟨?_, ?_, trivial⟩
  · dsimp only [Paths3.path_entry_658, Paths3.path_entry_660, List.append]
    pcc_ep [hpc, hsub, hacc, hbatch, hlane, hreq, h31, hw, hsk, pcc_arith, w32,
      laneW, r32, i32, scmp, scmpi, skipLoop, batchOf]
  · ep_atD [hbase, hpf, hbatch, hloop, hsk]

private theorem run_down_loop2_continue {p : Params} {L : Launch} {g : Nat} {t : TState}
    {e : Event} {d : D} {x : BitVec 64}
    (hpc : t.pc = 3045) (hflt : t.fault = none) (hsub : t.sub = 0)
    (hacc : t.acc = [])
    (hbase : BaseRegs p L g t)
    (hpf : PostFirstRegs p L g t)
    (hbatch : t.regs 7147 = some (w32 (paramW p.batch)))
    (hlane : t.regs 1201 = some (w32 (laneW L g)))
    (hw : t.regs 7231 = some (w32 d.w))
    (hloop : LoopRegsAt p L g true d 3029 3037 3031 3034 t)
    (hreq : t.regs 1212 = some (w32 (reqOf L g d.grp)))
    (h31 : t.regs 319 = some (.pred (scmpi .eq .b (laneW L g) 31)))
    (hsk' : skipLoop p L g true d.grp = false)
    (hn : (code p L g).next d e = some (some
      { d with site := .up .loop2 0, dn := x, tl := tlOf p L g .loop2 d x })) :
    Step.Post (code p L g).toInline d e (PTX.next (setReg t 2422 (w32 x))) := by
  let r := sub32 x d.w
  let s0 := add32 r (shru (shrs r 31) 24)
  have h1 := run_down_loop2 (x := x) hpc hflt hsub hacc hbase hpf hbatch
    hlane hw hloop hreq h31 hsk'
  obtain ⟨t1, hx1, hpc1, hflt1, hsub1, hacc1, hb1, hpf1, hba1, hlo1, hla1, hr1, hs1⟩ := h1
  refine .lands
    (path := Paths3.path_entry_658 ++ Paths3.path_entry_659 ++ Paths3.path_entry_660)
    hn
    (Step.checkCodeTable_append
      (Step.checkCodeTable_append Paths3.path_entry_658_ok Paths3.path_entry_659_ok)
      Paths3.path_entry_660_ok) ?_
  dsimp only [Lands]
  have hsp : Paths3.path_entry_658 ++ Paths3.path_entry_659 ++ Paths3.path_entry_660 =
      Paths3.path_entry_658 ++ Paths3.path_entry_659.take 3 ++
      (Paths3.path_entry_659.drop 3 ++ Paths3.path_entry_660) := by rfl
  rw [hsp, execPath_append, hx1, Option.bind_some]
  apply Exists.intro; refine ⟨?_, ?_, trivial⟩
  · dsimp only [Paths3.path_entry_659, Paths3.path_entry_660, List.drop, List.append]
    pcc_ep [hpc1, hflt1, hsub1, hacc1, hla1, hr1, hs1, pcc_arith, w32, laneW, r32, i32]
  · ep_atD [hb1, hpf1, hba1, hlo1, hsk', s0, r]

private theorem stepAt_down_loop2 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : D} (hs : d.site = .down .loop2) : (code p L g).toInline.StepAt d := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  rcases d with ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩
  simp only at hs; subst hs
  refine stepAt_of_post Shard3.code_shfl_297 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, hbatch, hloop, h31, hw⟩ := hat
  ep_regs at hbatch h31 hw
  have hlane : t.regs 1201 = some (w32 (laneW L g)) := by
    have := hpf.1; ep_regs at this; exact this
  have hreq : t.regs 1212 = some (w32 (reqOf L g grp)) := by
    have := hloop.2.1; ep_regs at this; exact this
  have hva : readValue L g t 32 (.reg 7231) = .ok (w32 w) := by
    simp [readValue, readReg, hw, pure, Except.pure]
  obtain ⟨recv, ok, he, hu⟩ := site_shfl (p := none) Shard3.code_shfl_297 Shard3.code_shfl_297
    readBits_mask32 (by decide) hb32 hva rfl (readBits_imm (n := 1) (by decide))
    (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      by_cases hsk : skipLoop p L g true grp = true
      · refine run_down_loop2_skip (x := x) hpc hflt hsub hacc hbase hpf
          hbatch hlane hw hloop hreq h31 hsk ?_
        rw [he]
        rfl
      · refine run_down_loop2_continue (x := x) hpc hflt hsub hacc hbase hpf
          hbatch hlane hw hloop hreq h31 (Bool.eq_false_iff.mpr hsk) ?_
        rw [he]
        rfl
    · exact .stop (by simp [code, succ, he, word32, hbw])
  | _ => exact .stop (by simp [code, succ, he, word32])

private theorem stepAt_down {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : D} {k : Scan} (hs : d.site = .down k) : (code p L g).toInline.StepAt d := by
  cases k with
  | first => exact stepAt_down_first hp hs
  | loop => exact stepAt_down_loop hp hs
  | second => exact stepAt_down_second hp hs
  | loop2 => exact stepAt_down_loop2 hp hs

/-! ### 6.4 `up` (20 straight-line shuffle sites across 4 scans × 5 steps) -/

private theorem stepAt_up_first {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : D} {j : Fin 5} (hs : d.site = .up .first j) : (code p L g).toInline.StepAt d := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  rcases d with ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩
  simp only at hs; subst hs
  fin_cases j
  · refine stepAt_of_post Shard3.code_shfl_275 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, hbatch, htl, -⟩ := hat
    ep_regs at hbatch htl
    have hlane : t.regs 1201 = some (w32 (laneW L g)) := by
      have := hpf.1; ep_regs at this; exact this
    have hva : readValue L g t 32 (.reg 7220) = .ok (w32 tl) := by
      simp [readValue, readReg, htl, pure, Except.pure]
    obtain ⟨recv, ok, he, hu⟩ := site_shfl (p := none) Shard3.code_shfl_275 Shard3.code_shfl_275
      readBits_mask32 (by decide) hb32 hva rfl (readBits_imm (n := 1) (by decide))
      (readBits_imm (n := 0) (by decide)) hf
    obtain rfl := Option.some.inj hu
    cases recv with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .lands (path := Paths3.path_entry_600)
          (by simp [code, succ, he, word32]; rfl) Paths3.path_entry_600_ok ?_
        dsimp only [Lands]
        rw [execPath_next_setReg hflt]
        apply Exists.intro; refine ⟨?_, ?_, trivial⟩
        · dsimp only [Paths3.path_entry_600]
          pcc_ep [hpc, hsub, hacc, hlane, htl, pcc_arith, w32, laneW, r32, i32]
        · ep_atD [hbase, hpf, hbatch, htl]
      · exact .stop (by simp [code, succ, he, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, word32])
  · refine stepAt_of_post Shard3.code_shfl_276 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, hbatch, htl, hpart⟩ := hat
    simp only [PartialUpAt] at hpart; ep_regs at hbatch htl hpart
    have hlane : t.regs 1201 = some (w32 (laneW L g)) := by
      have := hpf.1; ep_regs at this; exact this
    have hva : readValue L g t 32 (.reg 2317) = .ok (w32 (partialAt L g ⟨.up .first 1, w, dn, tl,
        u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ 1)) := by
      simp [readValue, readReg, hpart, pure, Except.pure]
    obtain ⟨recv, ok, he, hu⟩ := site_shfl (p := none) Shard3.code_shfl_276 Shard3.code_shfl_276
      readBits_mask32 (by decide) hb32 hva rfl (readBits_imm (n := 2) (by decide))
      (readBits_imm (n := 0) (by decide)) hf
    obtain rfl := Option.some.inj hu
    cases recv with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .lands (path := Paths3.path_entry_601)
          (by simp [code, succ, he, word32]; rfl) Paths3.path_entry_601_ok ?_
        dsimp only [Lands]
        rw [execPath_next_setReg hflt]
        apply Exists.intro; refine ⟨?_, ?_, trivial⟩
        · dsimp only [Paths3.path_entry_601]
          pcc_ep [hpc, hsub, hacc, hlane, hpart, pcc_arith, w32, laneW, r32, i32]
        · ep_atD [hbase, hpf, hbatch, htl]
      · exact .stop (by simp [code, succ, he, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, word32])
  · refine stepAt_of_post Shard3.code_shfl_277 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, hbatch, htl, hpart⟩ := hat
    simp only [PartialUpAt] at hpart; ep_regs at hbatch htl hpart
    have hlane : t.regs 1201 = some (w32 (laneW L g)) := by
      have := hpf.1; ep_regs at this; exact this
    have hva : readValue L g t 32 (.reg 2320) = .ok (w32 (partialAt L g ⟨.up .first 2, w, dn, tl,
        u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ 2)) := by
      simp [readValue, readReg, hpart, pure, Except.pure]
    obtain ⟨recv, ok, he, hu⟩ := site_shfl (p := none) Shard3.code_shfl_277 Shard3.code_shfl_277
      readBits_mask32 (by decide) hb32 hva rfl (readBits_imm (n := 4) (by decide))
      (readBits_imm (n := 0) (by decide)) hf
    obtain rfl := Option.some.inj hu
    cases recv with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .lands (path := Paths3.path_entry_602)
          (by simp [code, succ, he, word32]; rfl) Paths3.path_entry_602_ok ?_
        dsimp only [Lands]
        rw [execPath_next_setReg hflt]
        apply Exists.intro; refine ⟨?_, ?_, trivial⟩
        · dsimp only [Paths3.path_entry_602]
          pcc_ep [hpc, hsub, hacc, hlane, hpart, pcc_arith, w32, laneW, r32, i32]
        · ep_atD [hbase, hpf, hbatch, htl]
      · exact .stop (by simp [code, succ, he, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, word32])
  · refine stepAt_of_post Shard3.code_shfl_278 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, hbatch, htl, hpart⟩ := hat
    simp only [PartialUpAt] at hpart; ep_regs at hbatch htl hpart
    have hlane : t.regs 1201 = some (w32 (laneW L g)) := by
      have := hpf.1; ep_regs at this; exact this
    have hva : readValue L g t 32 (.reg 2323) = .ok (w32 (partialAt L g ⟨.up .first 3, w, dn, tl,
        u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ 3)) := by
      simp [readValue, readReg, hpart, pure, Except.pure]
    obtain ⟨recv, ok, he, hu⟩ := site_shfl (p := none) Shard3.code_shfl_278 Shard3.code_shfl_278
      readBits_mask32 (by decide) hb32 hva rfl (readBits_imm (n := 8) (by decide))
      (readBits_imm (n := 0) (by decide)) hf
    obtain rfl := Option.some.inj hu
    cases recv with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .lands (path := Paths3.path_entry_603)
          (by simp [code, succ, he, word32]; rfl) Paths3.path_entry_603_ok ?_
        dsimp only [Lands]
        rw [execPath_next_setReg hflt]
        apply Exists.intro; refine ⟨?_, ?_, trivial⟩
        · dsimp only [Paths3.path_entry_603]
          pcc_ep [hpc, hsub, hacc, hlane, hpart, pcc_arith, w32, laneW, r32, i32]
        · ep_atD [hbase, hpf, hbatch, htl]
      · exact .stop (by simp [code, succ, he, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, word32])
  · refine stepAt_of_post Shard3.code_shfl_279 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, hbatch, htl, hpart⟩ := hat
    simp only [PartialUpAt] at hpart; ep_regs at hbatch htl hpart
    have hlane : t.regs 1201 = some (w32 (laneW L g)) := by
      have := hpf.1; ep_regs at this; exact this
    have hva : readValue L g t 32 (.reg 2326) = .ok (w32 (partialAt L g ⟨.up .first 4, w, dn, tl,
        u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ 4)) := by
      simp [readValue, readReg, hpart, pure, Except.pure]
    obtain ⟨recv, ok, he, hu⟩ := site_shfl (p := none) Shard3.code_shfl_279 Shard3.code_shfl_279
      readBits_mask32 (by decide) hb32 hva rfl (readBits_imm (n := 16) (by decide))
      (readBits_imm (n := 0) (by decide)) hf
    obtain rfl := Option.some.inj hu
    cases recv with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .lands (path := Paths3.path_entry_604)
          (by simp [code, succ, he, word32]; rfl) Paths3.path_entry_604_ok ?_
        dsimp only [Lands]
        rw [execPath_next_setReg hflt]
        apply Exists.intro; refine ⟨?_, ?_, trivial⟩
        · dsimp only [Paths3.path_entry_604]
          pcc_ep [hpc, hsub, hacc, hlane, hpart, pcc_arith, w32, laneW, r32, i32]
        · ep_atD [hbase, hpf, hbatch, htl]
      · exact .stop (by simp [code, succ, he, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, word32])

private theorem stepAt_up_loop {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : D} {j : Fin 5} (hs : d.site = .up .loop j) : (code p L g).toInline.StepAt d := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  rcases d with ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩
  simp only at hs; subst hs
  fin_cases j
  · refine stepAt_of_post Shard3.code_shfl_282 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, hbatch, hloop, hlp, htl, -⟩ := hat
    ep_regs at hbatch htl
    have hp4 : t.regs 290 = some (.pred (scmpi .eq .b (laneW L g) 0)) := by
      have := hlp.2.2.2.2; ep_regs at this; exact this
    have hva : readValue L g t 32 (.reg 7220) = .ok (w32 tl) := by
      simp [readValue, readReg, htl, pure, Except.pure]
    obtain ⟨recv, ok, he, hu⟩ := site_shfl (p := none) Shard3.code_shfl_282 Shard3.code_shfl_282
      readBits_mask32 (by decide) hb32 hva rfl (readBits_imm (n := 1) (by decide))
      (readBits_imm (n := 0) (by decide)) hf
    obtain rfl := Option.some.inj hu
    cases recv with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .lands (path := Paths3.path_entry_614)
          (by simp [code, succ, he, word32]; rfl) Paths3.path_entry_614_ok ?_
        dsimp only [Lands]
        rw [execPath_next_setReg hflt]
        apply Exists.intro; refine ⟨?_, ?_, trivial⟩
        · dsimp only [Paths3.path_entry_614]
          pcc_ep [hpc, hsub, hacc, hp4, htl, pcc_arith, w32, laneW, r32, i32]
        · ep_atD [hbase, hpf, hbatch, hloop, hlp, htl]
      · exact .stop (by simp [code, succ, he, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, word32])
  · refine stepAt_of_post Shard3.code_shfl_283 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, hbatch, hloop, hlp, htl, hpart⟩ := hat
    simp only [PartialUpAt] at hpart; ep_regs at hbatch htl hpart
    have hp3 : t.regs 289 = some (.pred (scmpi .gt .u (laneW L g) 1)) := by
      have := hlp.2.2.2.1; ep_regs at this; exact this
    have hva : readValue L g t 32 (.reg 2338) = .ok (w32 (partialAt L g ⟨.up .loop 1, w, dn, tl,
        u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ 1)) := by
      simp [readValue, readReg, hpart, pure, Except.pure]
    obtain ⟨recv, ok, he, hu⟩ := site_shfl (p := none) Shard3.code_shfl_283 Shard3.code_shfl_283
      readBits_mask32 (by decide) hb32 hva rfl (readBits_imm (n := 2) (by decide))
      (readBits_imm (n := 0) (by decide)) hf
    obtain rfl := Option.some.inj hu
    cases recv with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .lands (path := Paths3.path_entry_615)
          (by simp [code, succ, he, word32]; rfl) Paths3.path_entry_615_ok ?_
        dsimp only [Lands]
        rw [execPath_next_setReg hflt]
        apply Exists.intro; refine ⟨?_, ?_, trivial⟩
        · dsimp only [Paths3.path_entry_615]
          pcc_ep [hpc, hsub, hacc, hp3, hpart, pcc_arith, w32, laneW, r32, i32]
        · ep_atD [hbase, hpf, hbatch, hloop, hlp, htl]
      · exact .stop (by simp [code, succ, he, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, word32])
  · refine stepAt_of_post Shard3.code_shfl_284 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, hbatch, hloop, hlp, htl, hpart⟩ := hat
    simp only [PartialUpAt] at hpart; ep_regs at hbatch htl hpart
    have hp2 : t.regs 288 = some (.pred (scmpi .gt .u (laneW L g) 3)) := by
      have := hlp.2.2.1; ep_regs at this; exact this
    have hva : readValue L g t 32 (.reg 2341) = .ok (w32 (partialAt L g ⟨.up .loop 2, w, dn, tl,
        u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ 2)) := by
      simp [readValue, readReg, hpart, pure, Except.pure]
    obtain ⟨recv, ok, he, hu⟩ := site_shfl (p := none) Shard3.code_shfl_284 Shard3.code_shfl_284
      readBits_mask32 (by decide) hb32 hva rfl (readBits_imm (n := 4) (by decide))
      (readBits_imm (n := 0) (by decide)) hf
    obtain rfl := Option.some.inj hu
    cases recv with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .lands (path := Paths3.path_entry_616)
          (by simp [code, succ, he, word32]; rfl) Paths3.path_entry_616_ok ?_
        dsimp only [Lands]
        rw [execPath_next_setReg hflt]
        apply Exists.intro; refine ⟨?_, ?_, trivial⟩
        · dsimp only [Paths3.path_entry_616]
          pcc_ep [hpc, hsub, hacc, hp2, hpart, pcc_arith, w32, laneW, r32, i32]
        · ep_atD [hbase, hpf, hbatch, hloop, hlp, htl]
      · exact .stop (by simp [code, succ, he, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, word32])
  · refine stepAt_of_post Shard3.code_shfl_285 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, hbatch, hloop, hlp, htl, hpart⟩ := hat
    simp only [PartialUpAt] at hpart; ep_regs at hbatch htl hpart
    have hp1 : t.regs 287 = some (.pred (scmpi .gt .u (laneW L g) 7)) := by
      have := hlp.2.1; ep_regs at this; exact this
    have hva : readValue L g t 32 (.reg 2344) = .ok (w32 (partialAt L g ⟨.up .loop 3, w, dn, tl,
        u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ 3)) := by
      simp [readValue, readReg, hpart, pure, Except.pure]
    obtain ⟨recv, ok, he, hu⟩ := site_shfl (p := none) Shard3.code_shfl_285 Shard3.code_shfl_285
      readBits_mask32 (by decide) hb32 hva rfl (readBits_imm (n := 8) (by decide))
      (readBits_imm (n := 0) (by decide)) hf
    obtain rfl := Option.some.inj hu
    cases recv with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .lands (path := Paths3.path_entry_617)
          (by simp [code, succ, he, word32]; rfl) Paths3.path_entry_617_ok ?_
        dsimp only [Lands]
        rw [execPath_next_setReg hflt]
        apply Exists.intro; refine ⟨?_, ?_, trivial⟩
        · dsimp only [Paths3.path_entry_617]
          pcc_ep [hpc, hsub, hacc, hp1, hpart, pcc_arith, w32, laneW, r32, i32]
        · ep_atD [hbase, hpf, hbatch, hloop, hlp, htl]
      · exact .stop (by simp [code, succ, he, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, word32])
  · refine stepAt_of_post Shard3.code_shfl_286 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, hbatch, hloop, hlp, htl, hpart⟩ := hat
    simp only [PartialUpAt] at hpart; ep_regs at hbatch htl hpart
    have hp0 : t.regs 286 = some (.pred (scmpi .gt .u (laneW L g) 15)) := by
      have := hlp.1; ep_regs at this; exact this
    have hva : readValue L g t 32 (.reg 2347) = .ok (w32 (partialAt L g ⟨.up .loop 4, w, dn, tl,
        u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ 4)) := by
      simp [readValue, readReg, hpart, pure, Except.pure]
    obtain ⟨recv, ok, he, hu⟩ := site_shfl (p := none) Shard3.code_shfl_286 Shard3.code_shfl_286
      readBits_mask32 (by decide) hb32 hva rfl (readBits_imm (n := 16) (by decide))
      (readBits_imm (n := 0) (by decide)) hf
    obtain rfl := Option.some.inj hu
    cases recv with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .lands (path := Paths3.path_entry_618)
          (by simp [code, succ, he, word32]; rfl) Paths3.path_entry_618_ok ?_
        dsimp only [Lands]
        rw [execPath_next_setReg hflt]
        apply Exists.intro; refine ⟨?_, ?_, trivial⟩
        · dsimp only [Paths3.path_entry_618]
          pcc_ep [hpc, hsub, hacc, hp0, hpart, pcc_arith, w32, laneW, r32, i32]
        · ep_atD [hbase, hpf, hbatch, hloop, htl]
      · exact .stop (by simp [code, succ, he, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, word32])

private theorem stepAt_up_second {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : D} {j : Fin 5} (hs : d.site = .up .second j) : (code p L g).toInline.StepAt d := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  rcases d with ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩
  simp only at hs; subst hs
  fin_cases j
  · refine stepAt_of_post Shard3.code_shfl_291 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, hbatch, hlp, htl, -⟩ := hat
    ep_regs at hbatch htl
    have hp4 : t.regs 315 = some (.pred (scmpi .eq .b (laneW L g) 0)) := by
      have := hlp.2.2.2.2; ep_regs at this; exact this
    have hva : readValue L g t 32 (.reg 7232) = .ok (w32 tl) := by
      simp [readValue, readReg, htl, pure, Except.pure]
    obtain ⟨recv, ok, he, hu⟩ := site_shfl (p := none) Shard3.code_shfl_291 Shard3.code_shfl_291
      readBits_mask32 (by decide) hb32 hva rfl (readBits_imm (n := 1) (by decide))
      (readBits_imm (n := 0) (by decide)) hf
    obtain rfl := Option.some.inj hu
    cases recv with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .lands (path := Paths3.path_entry_647)
          (by simp [code, succ, he, word32]; rfl) Paths3.path_entry_647_ok ?_
        dsimp only [Lands]
        rw [execPath_next_setReg hflt]
        apply Exists.intro; refine ⟨?_, ?_, trivial⟩
        · dsimp only [Paths3.path_entry_647]
          pcc_ep [hpc, hsub, hacc, hp4, htl, pcc_arith, w32, laneW, r32, i32]
        · ep_atD [hbase, hpf, hbatch, hlp, htl]
      · exact .stop (by simp [code, succ, he, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, word32])
  · refine stepAt_of_post Shard3.code_shfl_292 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, hbatch, hlp, htl, hpart⟩ := hat
    simp only [PartialUpAt] at hpart; ep_regs at hbatch htl hpart
    have hp3 : t.regs 314 = some (.pred (scmpi .gt .u (laneW L g) 1)) := by
      have := hlp.2.2.2.1; ep_regs at this; exact this
    have hva : readValue L g t 32 (.reg 2410) = .ok (w32 (partialAt L g ⟨.up .second 1, w, dn, tl,
        u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ 1)) := by
      simp [readValue, readReg, hpart, pure, Except.pure]
    obtain ⟨recv, ok, he, hu⟩ := site_shfl (p := none) Shard3.code_shfl_292 Shard3.code_shfl_292
      readBits_mask32 (by decide) hb32 hva rfl (readBits_imm (n := 2) (by decide))
      (readBits_imm (n := 0) (by decide)) hf
    obtain rfl := Option.some.inj hu
    cases recv with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .lands (path := Paths3.path_entry_648)
          (by simp [code, succ, he, word32]; rfl) Paths3.path_entry_648_ok ?_
        dsimp only [Lands]
        rw [execPath_next_setReg hflt]
        apply Exists.intro; refine ⟨?_, ?_, trivial⟩
        · dsimp only [Paths3.path_entry_648]
          pcc_ep [hpc, hsub, hacc, hp3, hpart, pcc_arith, w32, laneW, r32, i32]
        · ep_atD [hbase, hpf, hbatch, hlp, htl]
      · exact .stop (by simp [code, succ, he, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, word32])
  · refine stepAt_of_post Shard3.code_shfl_293 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, hbatch, hlp, htl, hpart⟩ := hat
    simp only [PartialUpAt] at hpart; ep_regs at hbatch htl hpart
    have hp2 : t.regs 313 = some (.pred (scmpi .gt .u (laneW L g) 3)) := by
      have := hlp.2.2.1; ep_regs at this; exact this
    have hva : readValue L g t 32 (.reg 2413) = .ok (w32 (partialAt L g ⟨.up .second 2, w, dn, tl,
        u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ 2)) := by
      simp [readValue, readReg, hpart, pure, Except.pure]
    obtain ⟨recv, ok, he, hu⟩ := site_shfl (p := none) Shard3.code_shfl_293 Shard3.code_shfl_293
      readBits_mask32 (by decide) hb32 hva rfl (readBits_imm (n := 4) (by decide))
      (readBits_imm (n := 0) (by decide)) hf
    obtain rfl := Option.some.inj hu
    cases recv with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .lands (path := Paths3.path_entry_649)
          (by simp [code, succ, he, word32]; rfl) Paths3.path_entry_649_ok ?_
        dsimp only [Lands]
        rw [execPath_next_setReg hflt]
        apply Exists.intro; refine ⟨?_, ?_, trivial⟩
        · dsimp only [Paths3.path_entry_649]
          pcc_ep [hpc, hsub, hacc, hp2, hpart, pcc_arith, w32, laneW, r32, i32]
        · ep_atD [hbase, hpf, hbatch, hlp, htl]
      · exact .stop (by simp [code, succ, he, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, word32])
  · refine stepAt_of_post Shard3.code_shfl_294 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, hbatch, hlp, htl, hpart⟩ := hat
    simp only [PartialUpAt] at hpart; ep_regs at hbatch htl hpart
    have hp1 : t.regs 312 = some (.pred (scmpi .gt .u (laneW L g) 7)) := by
      have := hlp.2.1; ep_regs at this; exact this
    have hva : readValue L g t 32 (.reg 2416) = .ok (w32 (partialAt L g ⟨.up .second 3, w, dn, tl,
        u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ 3)) := by
      simp [readValue, readReg, hpart, pure, Except.pure]
    obtain ⟨recv, ok, he, hu⟩ := site_shfl (p := none) Shard3.code_shfl_294 Shard3.code_shfl_294
      readBits_mask32 (by decide) hb32 hva rfl (readBits_imm (n := 8) (by decide))
      (readBits_imm (n := 0) (by decide)) hf
    obtain rfl := Option.some.inj hu
    cases recv with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .lands (path := Paths3.path_entry_650)
          (by simp [code, succ, he, word32]; rfl) Paths3.path_entry_650_ok ?_
        dsimp only [Lands]
        rw [execPath_next_setReg hflt]
        apply Exists.intro; refine ⟨?_, ?_, trivial⟩
        · dsimp only [Paths3.path_entry_650]
          pcc_ep [hpc, hsub, hacc, hp1, hpart, pcc_arith, w32, laneW, r32, i32]
        · ep_atD [hbase, hpf, hbatch, hlp, htl]
      · exact .stop (by simp [code, succ, he, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, word32])
  · refine stepAt_of_post Shard3.code_shfl_295 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, hbatch, hlp, htl, hpart⟩ := hat
    simp only [PartialUpAt] at hpart; ep_regs at hbatch htl hpart
    have hp0 : t.regs 311 = some (.pred (scmpi .gt .u (laneW L g) 15)) := by
      have := hlp.1; ep_regs at this; exact this
    have hva : readValue L g t 32 (.reg 2419) = .ok (w32 (partialAt L g ⟨.up .second 4, w, dn, tl,
        u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ 4)) := by
      simp [readValue, readReg, hpart, pure, Except.pure]
    obtain ⟨recv, ok, he, hu⟩ := site_shfl (p := none) Shard3.code_shfl_295 Shard3.code_shfl_295
      readBits_mask32 (by decide) hb32 hva rfl (readBits_imm (n := 16) (by decide))
      (readBits_imm (n := 0) (by decide)) hf
    obtain rfl := Option.some.inj hu
    cases recv with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .lands (path := Paths3.path_entry_651)
          (by simp [code, succ, he, word32]; rfl) Paths3.path_entry_651_ok ?_
        dsimp only [Lands]
        rw [execPath_next_setReg hflt]
        apply Exists.intro; refine ⟨?_, ?_, trivial⟩
        · dsimp only [Paths3.path_entry_651]
          pcc_ep [hpc, hsub, hacc, hp0, hpart, pcc_arith, w32, laneW, r32, i32]
        · ep_atD [hbase, hpf, hbatch, htl]
      · exact .stop (by simp [code, succ, he, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, word32])

private theorem stepAt_up_loop2 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : D} {j : Fin 5} (hs : d.site = .up .loop2 j) : (code p L g).toInline.StepAt d := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  rcases d with ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩
  simp only at hs; subst hs
  fin_cases j
  · refine stepAt_of_post Shard3.code_shfl_298 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, hbatch, hloop, hlp, htl, -⟩ := hat
    ep_regs at hbatch htl
    have hp4 : t.regs 329 = some (.pred (scmpi .eq .b (laneW L g) 0)) := by
      have := hlp.2.2.2.2; ep_regs at this; exact this
    have hva : readValue L g t 32 (.reg 7232) = .ok (w32 tl) := by
      simp [readValue, readReg, htl, pure, Except.pure]
    obtain ⟨recv, ok, he, hu⟩ := site_shfl (p := none) Shard3.code_shfl_298 Shard3.code_shfl_298
      readBits_mask32 (by decide) hb32 hva rfl (readBits_imm (n := 1) (by decide))
      (readBits_imm (n := 0) (by decide)) hf
    obtain rfl := Option.some.inj hu
    cases recv with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .lands (path := Paths3.path_entry_661)
          (by simp [code, succ, he, word32]; rfl) Paths3.path_entry_661_ok ?_
        dsimp only [Lands]
        rw [execPath_next_setReg hflt]
        apply Exists.intro; refine ⟨?_, ?_, trivial⟩
        · dsimp only [Paths3.path_entry_661]
          pcc_ep [hpc, hsub, hacc, hp4, htl, pcc_arith, w32, laneW, r32, i32]
        · ep_atD [hbase, hpf, hbatch, hloop, hlp, htl]
      · exact .stop (by simp [code, succ, he, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, word32])
  · refine stepAt_of_post Shard3.code_shfl_299 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, hbatch, hloop, hlp, htl, hpart⟩ := hat
    simp only [PartialUpAt] at hpart; ep_regs at hbatch htl hpart
    have hp3 : t.regs 328 = some (.pred (scmpi .gt .u (laneW L g) 1)) := by
      have := hlp.2.2.2.1; ep_regs at this; exact this
    have hva : readValue L g t 32 (.reg 2431) = .ok (w32 (partialAt L g ⟨.up .loop2 1, w, dn, tl,
        u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ 1)) := by
      simp [readValue, readReg, hpart, pure, Except.pure]
    obtain ⟨recv, ok, he, hu⟩ := site_shfl (p := none) Shard3.code_shfl_299 Shard3.code_shfl_299
      readBits_mask32 (by decide) hb32 hva rfl (readBits_imm (n := 2) (by decide))
      (readBits_imm (n := 0) (by decide)) hf
    obtain rfl := Option.some.inj hu
    cases recv with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .lands (path := Paths3.path_entry_662)
          (by simp [code, succ, he, word32]; rfl) Paths3.path_entry_662_ok ?_
        dsimp only [Lands]
        rw [execPath_next_setReg hflt]
        apply Exists.intro; refine ⟨?_, ?_, trivial⟩
        · dsimp only [Paths3.path_entry_662]
          pcc_ep [hpc, hsub, hacc, hp3, hpart, pcc_arith, w32, laneW, r32, i32]
        · ep_atD [hbase, hpf, hbatch, hloop, hlp, htl]
      · exact .stop (by simp [code, succ, he, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, word32])
  · refine stepAt_of_post Shard3.code_shfl_300 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, hbatch, hloop, hlp, htl, hpart⟩ := hat
    simp only [PartialUpAt] at hpart; ep_regs at hbatch htl hpart
    have hp2 : t.regs 327 = some (.pred (scmpi .gt .u (laneW L g) 3)) := by
      have := hlp.2.2.1; ep_regs at this; exact this
    have hva : readValue L g t 32 (.reg 2434) = .ok (w32 (partialAt L g ⟨.up .loop2 2, w, dn, tl,
        u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ 2)) := by
      simp [readValue, readReg, hpart, pure, Except.pure]
    obtain ⟨recv, ok, he, hu⟩ := site_shfl (p := none) Shard3.code_shfl_300 Shard3.code_shfl_300
      readBits_mask32 (by decide) hb32 hva rfl (readBits_imm (n := 4) (by decide))
      (readBits_imm (n := 0) (by decide)) hf
    obtain rfl := Option.some.inj hu
    cases recv with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .lands (path := Paths3.path_entry_663)
          (by simp [code, succ, he, word32]; rfl) Paths3.path_entry_663_ok ?_
        dsimp only [Lands]
        rw [execPath_next_setReg hflt]
        apply Exists.intro; refine ⟨?_, ?_, trivial⟩
        · dsimp only [Paths3.path_entry_663]
          pcc_ep [hpc, hsub, hacc, hp2, hpart, pcc_arith, w32, laneW, r32, i32]
        · ep_atD [hbase, hpf, hbatch, hloop, hlp, htl]
      · exact .stop (by simp [code, succ, he, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, word32])
  · refine stepAt_of_post Shard3.code_shfl_301 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, hbatch, hloop, hlp, htl, hpart⟩ := hat
    simp only [PartialUpAt] at hpart; ep_regs at hbatch htl hpart
    have hp1 : t.regs 326 = some (.pred (scmpi .gt .u (laneW L g) 7)) := by
      have := hlp.2.1; ep_regs at this; exact this
    have hva : readValue L g t 32 (.reg 2437) = .ok (w32 (partialAt L g ⟨.up .loop2 3, w, dn, tl,
        u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ 3)) := by
      simp [readValue, readReg, hpart, pure, Except.pure]
    obtain ⟨recv, ok, he, hu⟩ := site_shfl (p := none) Shard3.code_shfl_301 Shard3.code_shfl_301
      readBits_mask32 (by decide) hb32 hva rfl (readBits_imm (n := 8) (by decide))
      (readBits_imm (n := 0) (by decide)) hf
    obtain rfl := Option.some.inj hu
    cases recv with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .lands (path := Paths3.path_entry_664)
          (by simp [code, succ, he, word32]; rfl) Paths3.path_entry_664_ok ?_
        dsimp only [Lands]
        rw [execPath_next_setReg hflt]
        apply Exists.intro; refine ⟨?_, ?_, trivial⟩
        · dsimp only [Paths3.path_entry_664]
          pcc_ep [hpc, hsub, hacc, hp1, hpart, pcc_arith, w32, laneW, r32, i32]
        · ep_atD [hbase, hpf, hbatch, hloop, hlp, htl]
      · exact .stop (by simp [code, succ, he, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, word32])
  · refine stepAt_of_post Shard3.code_shfl_302 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, hbatch, hloop, hlp, htl, hpart⟩ := hat
    simp only [PartialUpAt] at hpart; ep_regs at hbatch htl hpart
    have hp0 : t.regs 325 = some (.pred (scmpi .gt .u (laneW L g) 15)) := by
      have := hlp.1; ep_regs at this; exact this
    have hva : readValue L g t 32 (.reg 2440) = .ok (w32 (partialAt L g ⟨.up .loop2 4, w, dn, tl,
        u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ 4)) := by
      simp [readValue, readReg, hpart, pure, Except.pure]
    obtain ⟨recv, ok, he, hu⟩ := site_shfl (p := none) Shard3.code_shfl_302 Shard3.code_shfl_302
      readBits_mask32 (by decide) hb32 hva rfl (readBits_imm (n := 16) (by decide))
      (readBits_imm (n := 0) (by decide)) hf
    obtain rfl := Option.some.inj hu
    cases recv with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .lands (path := Paths3.path_entry_665)
          (by simp [code, succ, he, word32]; rfl) Paths3.path_entry_665_ok ?_
        dsimp only [Lands]
        rw [execPath_next_setReg hflt]
        apply Exists.intro; refine ⟨?_, ?_, trivial⟩
        · dsimp only [Paths3.path_entry_665]
          pcc_ep [hpc, hsub, hacc, hp0, hpart, pcc_arith, w32, laneW, r32, i32]
        · ep_atD [hbase, hpf, hbatch, hloop, htl]
      · exact .stop (by simp [code, succ, he, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, word32])

/-! ### 6.5 `total` (pcs 2816, 2873, 3024, 3081) -/

private theorem run_scanExit1 {p : Params} {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {t : TState} {gx cur : BitVec 64}
    (hn : (code p L g).next d e = some (some (scanExit p false d' gx cur)))
    (hpc : t.pc = 2878) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hbase : BaseRegs p L g t) (hpf : PostFirstRegs p L g t)
    (hbatch : t.regs 7228 = some (b32 p.batch))
    (htl : t.regs 7220 = some (w32 d'.tl))
    (hpre : t.regs 7221 = some (w32 (prefixD L g d')))
    (htot : t.regs 7222 = some (w32 d'.tot))
    (hgx : t.regs 7223 = some (w32 gx))
    (hcur : t.regs 7224 = some (w32 cur)) :
    Step.Post (code p L g).toInline d e t := by
  have hwarp : t.regs 1062 = some (b32 13) := by have := hbase.1; ep_regs at this; exact this
  have hcta : t.regs 1072 = some (w32 (ctaW L g)) := by
    have := hbase.2.1; ep_regs at this; exact this
  have hheads : t.regs 7138 = some (w32 (headsW p)) := by
    have := hpf.2.2; ep_regs at this; exact this
  by_cases hge : scmp .ge .s gx (BitVec.ofNat 64 p.batch) = true
  · refine .lands
      (path := Paths3.path_entry_621 ++ Paths3.path_entry_628 ++ Paths3.path_entry_672 ++
        Paths5.path_entry_852)
      (by simpa [scanExit, batchOf, hge] using hn)
      (Step.checkCodeTable_append
        (Step.checkCodeTable_append
          (Step.checkCodeTable_append Paths3.path_entry_621_ok Paths3.path_entry_628_ok)
          Paths3.path_entry_672_ok)
        Paths5.path_entry_852_ok) ?_
    apply Exists.intro; refine ⟨?_, ?_, trivial⟩
    · dsimp only [Paths3.path_entry_621, Paths3.path_entry_628, Paths3.path_entry_672,
        Paths5.path_entry_852, List.append]
      pcc_ep [hpc, hflt, hsub, hacc, hwarp, hbatch, hgx, hge, pcc_arith, b32, w32, r32, i32, scmp]
    · exact ⟨rfl, rfl, rfl, rfl, trivial⟩
  · have hge' : scmp .ge .s gx (BitVec.ofNat 64 p.batch) = false := by
      cases h : scmp .ge .s gx (BitVec.ofNat 64 p.batch) <;> simp_all
    refine .lands (path := Paths3.path_entry_621 ++ Paths3.path_entry_622)
      (by simpa [scanExit, batchOf, hge'] using hn)
      (Step.checkCodeTable_append Paths3.path_entry_621_ok Paths3.path_entry_622_ok) ?_
    apply Exists.intro; refine ⟨?_, ?_, trivial⟩
    · dsimp only [Paths3.path_entry_621, Paths3.path_entry_622, List.append]
      pcc_ep [hpc, hflt, hsub, hacc, hcta, hheads, hbatch, hpre, htot, hgx, hcur, hge',
        pcc_arith, b32, w32, r32, i32, scmp]
    · ep_atD [hbase, hpf, htl, hpre, hgx]

private theorem run_loopHead1_end {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) {d d' : D} {e : Event} {t : TState} {grp acc : BitVec 64}
    (hn : (code p L g).next d e = some (some (loopHead p L g false d' grp acc)))
    (hpc : t.pc = 2824) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hbase : BaseRegs p L g t) (hpf : PostFirstRegs p L g t)
    (hbatch : t.regs 7228 = some (b32 p.batch))
    (htl : t.regs 7220 = some (w32 d'.tl))
    (hpre : t.regs 7221 = some (w32 (prefixD L g d')))
    (htot : t.regs 7222 = some (w32 d'.tot))
    (hcta1 : t.regs 1203 = some (w32 (addi (ctaW L g) 1)))
    (hgrp : t.regs 7223 = some (w32 grp))
    (hge : scmp .ge .s (addi grp 31) (BitVec.ofNat 64 p.batch) = true) :
    Step.Post (code p L g).toInline d e t := by
  have hcta : t.regs 1072 = some (w32 (ctaW L g)) := by
    have := hbase.2.1; ep_regs at this; exact this
  have hle := cta_succ_le hp hg
  have hstep : ∃ t1,
      execPath Assumptions.all L g (Paths3.path_entry_607 ++ Paths3.path_entry_620) t = some t1 ∧
      t1.pc = 2878 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      BaseRegs p L g t1 ∧ PostFirstRegs p L g t1 ∧
      t1.regs 7228 = some (b32 p.batch) ∧ t1.regs 7220 = some (w32 d'.tl) ∧
      t1.regs 7221 = some (w32 (prefixD L g d')) ∧ t1.regs 7222 = some (w32 d'.tot) ∧
      t1.regs 7223 = some (w32 (min32 (addi grp 31) (BitVec.ofNat 64 p.batch))) ∧
      t1.regs 7224 = some (w32 (addi (ctaW L g) 1)) := by
    apply Exists.intro; constructor
    · dsimp only [Paths3.path_entry_607, Paths3.path_entry_620, List.append]
      pcc_ep [hpc, hflt, hsub, hacc, hcta, hbatch, hcta1, hgrp, hge, hle,
        pcc_arith, b32, w32, r32, i32, scmp, addi, min32]
    · refine ⟨rfl, rfl, rfl, rfl, baseRegs_over hbase, postFirstRegs_over hpf,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · pcc_post [hbatch]
      · pcc_post [htl]
      · pcc_post [hpre]
      · pcc_post [htot]
      · pcc_post [hgrp, pcc_arith, b32, w32, r32, i32, addi, min32, ep_min_beq_max,
          ep_trunc32_ite, ep_toSigned32_mod, Bool.false_eq_true, ↓reduceIte]
      · pcc_post [hcta1, w32, addi, ctaW, i32, pcc_arith]
  obtain ⟨t1, hx1, hpc1, hflt1, hsub1, hacc1, hb1, hpf1, hba1, htl1, hpr1, hto1,
    hgx1, hcu1⟩ := hstep
  exact post_lands_append
    (Step.checkCodeTable_append Paths3.path_entry_607_ok Paths3.path_entry_620_ok) hx1
    (run_scanExit1 (by simpa [loopHead, batchOf, hge] using hn)
      hpc1 hflt1 hsub1 hacc1 hb1 hpf1 hba1 htl1 hpr1 hto1 hgx1 hcu1)

private theorem run_loopHead1_skip {p : Params} {L : Launch} {g : Nat}
    {d d' : D} {e : Event} {t : TState} {grp acc : BitVec 64}
    (hn : (code p L g).next d e = some (some (loopHead p L g false d' grp acc)))
    (hpc : t.pc = 2824) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hbase : BaseRegs p L g t) (hpf : PostFirstRegs p L g t)
    (hbatch : t.regs 7228 = some (b32 p.batch))
    (hcta1 : t.regs 1203 = some (w32 (addi (ctaW L g) 1)))
    (haccR : t.regs 7218 = some (w32 acc))
    (hgrp : t.regs 7223 = some (w32 grp))
    (hge' : scmp .ge .s (addi grp 31) (BitVec.ofNat 64 p.batch) = false)
    (hgt : scmp .gt .s (reqOf L g grp) (BitVec.ofNat 64 p.batch) = true) :
    Step.Post (code p L g).toInline d e t := by
  have hlane : t.regs 1201 = some (w32 (laneW L g)) := by have := hpf.1; ep_regs at this; exact this
  refine .lands
    (path := Paths3.path_entry_607 ++ Paths3.path_entry_608 ++ Paths3.path_entry_610)
    (by simpa [loopHead, loopOf, batchOf, hge', hgt] using hn)
    (Step.checkCodeTable_append
      (Step.checkCodeTable_append Paths3.path_entry_607_ok Paths3.path_entry_608_ok)
      Paths3.path_entry_610_ok) ?_
  apply Exists.intro; refine ⟨?_, ?_, trivial⟩
  · dsimp only [Paths3.path_entry_607, Paths3.path_entry_608, Paths3.path_entry_610,
      List.append]
    pcc_ep [hpc, hflt, hsub, hacc, hbatch, hlane, hcta1, hgrp, hge', hgt,
      pcc_arith, b32, w32, laneW, r32, i32, scmp, addi, reqOf]
  · ep_atD [hbase, hpf, hbatch, hcta1, haccR, hge', ep_trunc32_ite, ep_toSigned32_mod]

private theorem run_loopHead1_read {p : Params} {L : Launch} {g : Nat}
    {d d' : D} {e : Event} {t : TState} {grp acc : BitVec 64}
    (hn : (code p L g).next d e = some (some (loopHead p L g false d' grp acc)))
    (hpc : t.pc = 2824) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hbase : BaseRegs p L g t) (hpf : PostFirstRegs p L g t)
    (hbatch : t.regs 7228 = some (b32 p.batch))
    (hcta1 : t.regs 1203 = some (w32 (addi (ctaW L g) 1)))
    (haccR : t.regs 7218 = some (w32 acc))
    (hgrp : t.regs 7223 = some (w32 grp))
    (hge' : scmp .ge .s (addi grp 31) (BitVec.ofNat 64 p.batch) = false)
    (hgt' : scmp .gt .s (reqOf L g grp) (BitVec.ofNat 64 p.batch) = false) :
    Step.Post (code p L g).toInline d e t := by
  have hlane : t.regs 1201 = some (w32 (laneW L g)) := by have := hpf.1; ep_regs at this; exact this
  have hcuq : t.regs 7506 = some (b64 p.cuQBase) := by
    have := hbase.2.2.2.2.2.2.2.2; ep_regs at this; exact this
  refine .lands
    (path := Paths3.path_entry_607 ++ Paths3.path_entry_608 ++ Paths3.path_entry_609)
    (by simpa [loopHead, loopOf, batchOf, hge', hgt'] using hn)
    (Step.checkCodeTable_append
      (Step.checkCodeTable_append Paths3.path_entry_607_ok Paths3.path_entry_608_ok)
      Paths3.path_entry_609_ok) ?_
  apply Exists.intro; refine ⟨?_, ?_, trivial⟩
  · dsimp only [Paths3.path_entry_607, Paths3.path_entry_608, Paths3.path_entry_609,
      List.append]
    pcc_ep [hpc, hflt, hsub, hacc, hbatch, hlane, hcuq, hcta1, hgrp, hge', hgt',
      pcc_arith, b32, b64, w32, laneW, r32, i32, scmp, addi, reqOf]
  · ep_atD [hbase, hpf, hbatch, hcta1, haccR, hge', ep_trunc32_ite, ep_toSigned32_mod]

private theorem run_loopHead1 {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) {d d' : D} {e : Event} {t : TState} {grp acc : BitVec 64}
    (hn : (code p L g).next d e = some (some (loopHead p L g false d' grp acc)))
    (hpc : t.pc = 2824) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hbase : BaseRegs p L g t) (hpf : PostFirstRegs p L g t)
    (hbatch : t.regs 7228 = some (b32 p.batch))
    (htl : t.regs 7220 = some (w32 d'.tl))
    (hpre : t.regs 7221 = some (w32 (prefixD L g d')))
    (htot : t.regs 7222 = some (w32 d'.tot))
    (hcta1 : t.regs 1203 = some (w32 (addi (ctaW L g) 1)))
    (haccR : t.regs 7218 = some (w32 acc))
    (hgrp : t.regs 7223 = some (w32 grp)) :
    Step.Post (code p L g).toInline d e t := by
  by_cases hge : scmp .ge .s (addi grp 31) (BitVec.ofNat 64 p.batch) = true
  · exact run_loopHead1_end hp hg hn hpc hflt hsub hacc hbase hpf
      hbatch htl hpre htot hcta1 hgrp hge
  · have hge' := Bool.eq_false_iff.mpr hge
    by_cases hgt : scmp .gt .s (reqOf L g grp) (BitVec.ofNat 64 p.batch) = true
    · exact run_loopHead1_skip hn hpc hflt hsub hacc hbase hpf
        hbatch hcta1 haccR hgrp hge' hgt
    · exact run_loopHead1_read hn hpc hflt hsub hacc hbase hpf
        hbatch hcta1 haccR hgrp hge' (Bool.eq_false_iff.mpr hgt)

private theorem run_scanExit2 {p : Params} {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {t : TState} {gx cur : BitVec 64}
    (hn : (code p L g).next d e = some (some (scanExit p true d' gx cur)))
    (hpc : t.pc = 3086) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hbase : BaseRegs p L g t) (hpf : PostFirstRegs p L g t)
    (hbatch : t.regs 7147 = some (w32 (paramW p.batch)))
    (htl : t.regs 7232 = some (w32 d'.tl))
    (hpre : t.regs 7233 = some (w32 (prefixD L g d')))
    (htot : t.regs 7234 = some (w32 d'.tot))
    (hgx : t.regs 7235 = some (w32 gx))
    (hcur : t.regs 7236 = some (w32 cur)) :
    Step.Post (code p L g).toInline d e t := by
  have hwarp : t.regs 1062 = some (b32 13) := by have := hbase.1; ep_regs at this; exact this
  have hcta : t.regs 1072 = some (w32 (ctaW L g)) := by
    have := hbase.2.1; ep_regs at this; exact this
  have hheads : t.regs 7138 = some (w32 (headsW p)) := by
    have := hpf.2.2; ep_regs at this; exact this
  by_cases hge : scmp .ge .s gx (paramW p.batch) = true
  · refine .lands
      (path := Paths3.path_entry_668 ++ Paths3.path_entry_672 ++ Paths5.path_entry_852)
      (by simpa [scanExit, batchOf, hge] using hn)
      (Step.checkCodeTable_append
        (Step.checkCodeTable_append Paths3.path_entry_668_ok Paths3.path_entry_672_ok)
        Paths5.path_entry_852_ok) ?_
    apply Exists.intro; refine ⟨?_, ?_, trivial⟩
    · dsimp only [Paths3.path_entry_668, Paths3.path_entry_672, Paths5.path_entry_852, List.append]
      pcc_ep [hpc, hflt, hsub, hacc, hwarp, hbatch, hgx, hge, pcc_arith, b32, w32, r32, i32, scmp]
    · exact ⟨rfl, rfl, rfl, rfl, trivial⟩
  · have hge' : scmp .ge .s gx (paramW p.batch) = false := by
      cases h : scmp .ge .s gx (paramW p.batch) <;> simp_all
    refine .lands (path := Paths3.path_entry_668 ++ Paths3.path_entry_669)
      (by simpa [scanExit, batchOf, hge'] using hn)
      (Step.checkCodeTable_append Paths3.path_entry_668_ok Paths3.path_entry_669_ok) ?_
    apply Exists.intro; refine ⟨?_, ?_, trivial⟩
    · dsimp only [Paths3.path_entry_668, Paths3.path_entry_669, List.append]
      pcc_ep [hpc, hflt, hsub, hacc, hcta, hheads, hbatch, hpre, htot, hgx, hcur, hge',
        pcc_arith, w32, r32, i32, scmp]
    · ep_atD [hbase, hpf, htl, hpre]

private theorem run_loopHead2_end {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) {d d' : D} {e : Event} {t : TState} {grp acc : BitVec 64}
    (hn : (code p L g).next d e = some (some (loopHead p L g true d' grp acc)))
    (hpc : t.pc = 3032) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hbase : BaseRegs p L g t) (hpf : PostFirstRegs p L g t)
    (hbatch : t.regs 7147 = some (w32 (paramW p.batch)))
    (htl : t.regs 7232 = some (w32 d'.tl))
    (hpre : t.regs 7233 = some (w32 (prefixD L g d')))
    (htot : t.regs 7234 = some (w32 d'.tot))
    (hcta1 : t.regs 1210 = some (w32 (addi (ctaW L g) 1)))
    (hgrp : t.regs 7235 = some (w32 grp))
    (hge : scmp .ge .s (addi grp 31) (paramW p.batch) = true) :
    Step.Post (code p L g).toInline d e t := by
  have hcta : t.regs 1072 = some (w32 (ctaW L g)) := by
    have := hbase.2.1; ep_regs at this; exact this
  have hle := cta_succ_le hp hg
  have hstep : ∃ t1,
      execPath Assumptions.all L g (Paths3.path_entry_654 ++ Paths3.path_entry_667) t = some t1 ∧
      t1.pc = 3086 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      BaseRegs p L g t1 ∧ PostFirstRegs p L g t1 ∧
      t1.regs 7147 = some (w32 (paramW p.batch)) ∧ t1.regs 7232 = some (w32 d'.tl) ∧
      t1.regs 7233 = some (w32 (prefixD L g d')) ∧ t1.regs 7234 = some (w32 d'.tot) ∧
      t1.regs 7235 = some (w32 (min32 (addi grp 31) (paramW p.batch))) ∧
      t1.regs 7236 = some (w32 (addi (ctaW L g) 1)) := by
    apply Exists.intro; constructor
    · dsimp only [Paths3.path_entry_654, Paths3.path_entry_667, List.append]
      pcc_ep [hpc, hflt, hsub, hacc, hcta, hbatch, hcta1, hgrp, hge, hle,
        pcc_arith, w32, r32, i32, scmp, addi, min32]
    · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact baseRegs_over hbase
      · exact postFirstRegs_over hpf
      all_goals pcc_post [hbatch, htl, hpre, htot, hcta1, hgrp, pcc_arith, w32, paramW,
        r32, i32, addi, min32, ep_min_beq_max, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨t1, hx1, hpc1, hflt1, hsub1, hacc1, hb1, hpf1, hba1, htl1, hpr1, hto1,
    hgx1, hcu1⟩ := hstep
  exact post_lands_append
    (Step.checkCodeTable_append Paths3.path_entry_654_ok Paths3.path_entry_667_ok) hx1
    (run_scanExit2 (by simpa [loopHead, batchOf, hge] using hn)
      hpc1 hflt1 hsub1 hacc1 hb1 hpf1 hba1 htl1 hpr1 hto1 hgx1 hcu1)

private theorem run_loopHead2_skip {p : Params} {L : Launch} {g : Nat}
    {d d' : D} {e : Event} {t : TState} {grp acc : BitVec 64}
    (hn : (code p L g).next d e = some (some (loopHead p L g true d' grp acc)))
    (hpc : t.pc = 3032) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hbase : BaseRegs p L g t) (hpf : PostFirstRegs p L g t)
    (hbatch : t.regs 7147 = some (w32 (paramW p.batch)))
    (hcta1 : t.regs 1210 = some (w32 (addi (ctaW L g) 1)))
    (haccR : t.regs 7230 = some (w32 acc))
    (hgrp : t.regs 7235 = some (w32 grp))
    (hge' : scmp .ge .s (addi grp 31) (paramW p.batch) = false)
    (hgt : scmp .gt .s (reqOf L g grp) (paramW p.batch) = true) :
    Step.Post (code p L g).toInline d e t := by
  have hlane : t.regs 1201 = some (w32 (laneW L g)) := by have := hpf.1; ep_regs at this; exact this
  refine .lands
    (path := Paths3.path_entry_654 ++ Paths3.path_entry_655 ++ Paths3.path_entry_657)
    (by simpa [loopHead, loopOf, batchOf, hge', hgt] using hn)
    (Step.checkCodeTable_append
      (Step.checkCodeTable_append Paths3.path_entry_654_ok Paths3.path_entry_655_ok)
      Paths3.path_entry_657_ok) ?_
  apply Exists.intro; refine ⟨?_, ?_, trivial⟩
  · dsimp only [Paths3.path_entry_654, Paths3.path_entry_655, Paths3.path_entry_657,
      List.append]
    pcc_ep [hpc, hflt, hsub, hacc, hbatch, hlane, hcta1, hgrp, hge', hgt,
      pcc_arith, w32, laneW, r32, i32, scmp, addi, reqOf]
  · ep_atD [hbase, hpf, hbatch, hcta1, haccR, hge', ep_trunc32_ite, ep_toSigned32_mod]

private theorem run_loopHead2_read {p : Params} {L : Launch} {g : Nat}
    {d d' : D} {e : Event} {t : TState} {grp acc : BitVec 64}
    (hn : (code p L g).next d e = some (some (loopHead p L g true d' grp acc)))
    (hpc : t.pc = 3032) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hbase : BaseRegs p L g t) (hpf : PostFirstRegs p L g t)
    (hbatch : t.regs 7147 = some (w32 (paramW p.batch)))
    (hcta1 : t.regs 1210 = some (w32 (addi (ctaW L g) 1)))
    (haccR : t.regs 7230 = some (w32 acc))
    (hgrp : t.regs 7235 = some (w32 grp))
    (hge' : scmp .ge .s (addi grp 31) (paramW p.batch) = false)
    (hgt' : scmp .gt .s (reqOf L g grp) (paramW p.batch) = false) :
    Step.Post (code p L g).toInline d e t := by
  have hlane : t.regs 1201 = some (w32 (laneW L g)) := by have := hpf.1; ep_regs at this; exact this
  have hcuq : t.regs 7506 = some (b64 p.cuQBase) := by
    have := hbase.2.2.2.2.2.2.2.2; ep_regs at this; exact this
  refine .lands
    (path := Paths3.path_entry_654 ++ Paths3.path_entry_655 ++ Paths3.path_entry_656)
    (by simpa [loopHead, loopOf, batchOf, hge', hgt'] using hn)
    (Step.checkCodeTable_append
      (Step.checkCodeTable_append Paths3.path_entry_654_ok Paths3.path_entry_655_ok)
      Paths3.path_entry_656_ok) ?_
  apply Exists.intro; refine ⟨?_, ?_, trivial⟩
  · dsimp only [Paths3.path_entry_654, Paths3.path_entry_655, Paths3.path_entry_656,
      List.append]
    pcc_ep [hpc, hflt, hsub, hacc, hbatch, hlane, hcuq, hcta1, hgrp, hge', hgt',
      pcc_arith, b64, w32, laneW, r32, i32, scmp, addi, reqOf]
  · ep_atD [hbase, hpf, hbatch, hcta1, haccR, hge', ep_trunc32_ite, ep_toSigned32_mod]

private theorem run_loopHead2 {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) {d d' : D} {e : Event} {t : TState} {grp acc : BitVec 64}
    (hn : (code p L g).next d e = some (some (loopHead p L g true d' grp acc)))
    (hpc : t.pc = 3032) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hbase : BaseRegs p L g t) (hpf : PostFirstRegs p L g t)
    (hbatch : t.regs 7147 = some (w32 (paramW p.batch)))
    (htl : t.regs 7232 = some (w32 d'.tl))
    (hpre : t.regs 7233 = some (w32 (prefixD L g d')))
    (htot : t.regs 7234 = some (w32 d'.tot))
    (hcta1 : t.regs 1210 = some (w32 (addi (ctaW L g) 1)))
    (haccR : t.regs 7230 = some (w32 acc))
    (hgrp : t.regs 7235 = some (w32 grp)) :
    Step.Post (code p L g).toInline d e t := by
  by_cases hge : scmp .ge .s (addi grp 31) (paramW p.batch) = true
  · exact run_loopHead2_end hp hg hn hpc hflt hsub hacc hbase hpf
      hbatch htl hpre htot hcta1 hgrp hge
  · have hge' := Bool.eq_false_iff.mpr hge
    by_cases hgt : scmp .gt .s (reqOf L g grp) (paramW p.batch) = true
    · exact run_loopHead2_skip hn hpc hflt hsub hacc hbase hpf
        hbatch hcta1 haccR hgrp hge' hgt
    · exact run_loopHead2_read hn hpc hflt hsub hacc hbase hpf
        hbatch hcta1 haccR hgrp hge' (Bool.eq_false_iff.mpr hgt)

private theorem stepAt_total_first {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) {d : D} (hs : d.site = .total .first) :
    (code p L g).toInline.StepAt d := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  rcases d with ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩
  simp only at hs; subst hs
  refine stepAt_of_post Shard3.code_shfl_280 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, hbatch, htl, hpre⟩ := hat
  ep_regs at hbatch htl hpre
  have hcta : t.regs 1072 = some (w32 (ctaW L g)) := by
    have := hbase.2.1; ep_regs at this; exact this
  have hheads : t.regs 7138 = some (w32 (headsW p)) := by
    have := hpf.2.2; ep_regs at this; exact this
  have hva : readValue L g t 32 (.reg 7221) = .ok (w32 (prefixD L g ⟨.total .first, w, dn, tl,
      u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩)) := by
    simp [readValue, readReg, hpre, pure, Except.pure]
  obtain ⟨recv, ok, he, hu⟩ := site_shfl_idx (p := none) Shard3.code_shfl_280 Shard3.code_shfl_280
    readBits_mask32 (by decide) hb32 hva rfl (readBits_imm (n := 31) (by decide))
    (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      by_cases hgt : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true
      · have hstep : ∃ t1,
            execPath Assumptions.all L g Paths3.path_entry_605 (PTX.next (setReg t 7222 (w32 x)))
              = some t1 ∧
            t1.pc = 2878 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
            BaseRegs p L g t1 ∧ PostFirstRegs p L g t1 ∧
            t1.regs 7228 = some (b32 p.batch) ∧ t1.regs 7220 = some (w32 tl) ∧
            t1.regs 7221 = some (w32 (prefixD L g ⟨.total .first, w, dn, tl, u1, u2, u4, u8, u16,
              x, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩)) ∧
            t1.regs 7222 = some (w32 x) ∧ t1.regs 7223 = some (w32 (i32 0)) ∧
            t1.regs 7224 = some (w32 (mul32 x (headsW p))) := by
          rw [execPath_next_setReg hflt]
          apply Exists.intro; constructor
          · dsimp only [Paths3.path_entry_605]
            pcc_ep [hpc, hsub, hacc, hcta, hheads, hgt, pcc_arith, w32, r32, i32, scmp, mul32]
          · refine ⟨rfl, rfl, rfl, rfl, baseRegs_over hbase, postFirstRegs_over hpf,
              ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              pcc_post [hbatch, htl, hpre, pcc_arith, b32, w32, r32, i32, mul32]
        obtain ⟨t1, hx1, hpc1, hflt1, hsub1, hacc1, hb1, hpf1, hba1, htl1, hpr1, hto1, hgx1,
          hcu1⟩ := hstep
        exact post_lands_append Paths3.path_entry_605_ok hx1
          (run_scanExit1 (by simp [code, succ, he, word32, afterTotal, Scan.late, hgt])
            hpc1 hflt1 hsub1 hacc1 hb1 hpf1 hba1 htl1 hpr1 hto1 hgx1 hcu1)
      · have hgt' : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = false := by
          cases h : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) <;> simp_all
        have hstep : ∃ t1,
            execPath Assumptions.all L g (Paths3.path_entry_605 ++ Paths3.path_entry_606)
              (PTX.next (setReg t 7222 (w32 x))) = some t1 ∧
            t1.pc = 2824 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
            BaseRegs p L g t1 ∧ PostFirstRegs p L g t1 ∧
            t1.regs 7228 = some (b32 p.batch) ∧ t1.regs 7220 = some (w32 tl) ∧
            t1.regs 7221 = some (w32 (prefixD L g ⟨.total .first, w, dn, tl, u1, u2, u4, u8, u16,
              x, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩)) ∧
            t1.regs 7222 = some (w32 x) ∧
            t1.regs 1203 = some (w32 (addi (ctaW L g) 1)) ∧
            t1.regs 7218 = some (w32 (mul32 x (headsW p))) ∧
            t1.regs 7223 = some (w32 (i32 0)) := by
          rw [execPath_next_setReg hflt]
          apply Exists.intro; constructor
          · dsimp only [Paths3.path_entry_605, Paths3.path_entry_606, List.append]
            pcc_ep [hpc, hsub, hacc, hcta, hheads, hgt', pcc_arith, w32, r32, i32, scmp, mul32]
          · refine ⟨rfl, rfl, rfl, rfl, baseRegs_over hbase, postFirstRegs_over hpf,
              ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              pcc_post [hbatch, htl, hpre, pcc_arith, b32, w32, r32, i32, mul32, addi]
        obtain ⟨t1, hx1, hpc1, hflt1, hsub1, hacc1, hb1, hpf1, hba1, htl1, hpr1, hto1, hc1,
          hac1, hgr1⟩ := hstep
        exact post_lands_append
          (Step.checkCodeTable_append Paths3.path_entry_605_ok Paths3.path_entry_606_ok) hx1
          (run_loopHead1 hp hg (by simp [code, succ, he, word32, afterTotal, Scan.late, hgt'])
            hpc1 hflt1 hsub1 hacc1 hb1 hpf1 hba1 htl1 hpr1 hto1 hc1 hac1 hgr1)
    · exact .stop (by simp [code, succ, he, word32, hbw])
  | _ => exact .stop (by simp [code, succ, he, word32])

private theorem stepAt_total_loop {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) {d : D} (hs : d.site = .total .loop) : (code p L g).toInline.StepAt d := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  rcases d with ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩
  simp only at hs; subst hs
  refine stepAt_of_post Shard3.code_shfl_287 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, hbatch, hloop, htl, hpre⟩ := hat
  ep_regs at hbatch htl hpre
  have hcta : t.regs 1072 = some (w32 (ctaW L g)) := by
    have := hbase.2.1; ep_regs at this; exact this
  have hheads : t.regs 7138 = some (w32 (headsW p)) := by
    have := hpf.2.2; ep_regs at this; exact this
  have hcta1 : t.regs 1203 = some (w32 (addi (ctaW L g) 1)) := by
    have := hloop.1; ep_regs at this; exact this
  have haccR : t.regs 7218 = some (w32 acc) := by have := hloop.2.2.1; ep_regs at this; exact this
  have hgrp : t.regs 7223 = some (w32 (min32 (addi grp 31) (BitVec.ofNat 64 p.batch))) := by
    have := hloop.2.2.2; ep_regs at this; exact this
  have hva : readValue L g t 32 (.reg 7221) = .ok (w32 (prefixD L g ⟨.total .loop, w, dn, tl,
      u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩)) := by
    simp [readValue, readReg, hpre, pure, Except.pure]
  obtain ⟨recv, ok, he, hu⟩ := site_shfl_idx (p := none) Shard3.code_shfl_287 Shard3.code_shfl_287
    readBits_mask32 (by decide) hb32 hva rfl (readBits_imm (n := 31) (by decide))
    (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      by_cases hle : scmp .le .s (mad32 x (headsW p) acc) (ctaW L g) = true
      · have hstep : ∃ t1,
            execPath Assumptions.all L g (Paths3.path_entry_619 ++ Paths3.path_entry_620)
              (PTX.next (setReg t 7222 (w32 x))) = some t1 ∧
            t1.pc = 2824 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
            BaseRegs p L g t1 ∧ PostFirstRegs p L g t1 ∧
            t1.regs 7228 = some (b32 p.batch) ∧ t1.regs 7220 = some (w32 tl) ∧
            t1.regs 7221 = some (w32 (prefixD L g ⟨.total .loop, w, dn, tl, u1, u2, u4, u8, u16,
              x, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩)) ∧
            t1.regs 7222 = some (w32 x) ∧
            t1.regs 1203 = some (w32 (addi (ctaW L g) 1)) ∧
            t1.regs 7218 = some (w32 (mad32 x (headsW p) acc)) ∧
            t1.regs 7223 = some (w32 (min32 (addi grp 31) (BitVec.ofNat 64 p.batch))) := by
          rw [execPath_next_setReg hflt]
          apply Exists.intro; constructor
          · dsimp only [Paths3.path_entry_619, Paths3.path_entry_620, List.append]
            pcc_ep [hpc, hsub, hacc, hcta, hheads, haccR, hle, pcc_arith, w32, r32, i32,
              scmp, mad32]
          · refine ⟨rfl, rfl, rfl, rfl, baseRegs_over hbase, postFirstRegs_over hpf,
              ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              pcc_post [hbatch, htl, hpre, hcta1, hgrp, pcc_arith, b32, w32, r32, i32, mad32]
        obtain ⟨t1, hx1, hpc1, hflt1, hsub1, hacc1, hb1, hpf1, hba1, htl1, hpr1, hto1, hc1,
          hac1, hgr1⟩ := hstep
        exact post_lands_append
          (Step.checkCodeTable_append Paths3.path_entry_619_ok Paths3.path_entry_620_ok) hx1
          (run_loopHead1 hp hg
            (by simp [code, succ, he, word32, afterTotal, Scan.late, batchOf, hle])
            hpc1 hflt1 hsub1 hacc1 hb1 hpf1 hba1 htl1 hpr1 hto1 hc1 hac1 hgr1)
      · have hle' : scmp .le .s (mad32 x (headsW p) acc) (ctaW L g) = false := by
          cases h : scmp .le .s (mad32 x (headsW p) acc) (ctaW L g) <;> simp_all
        have hstep : ∃ t1,
            execPath Assumptions.all L g (Paths3.path_entry_619 ++ Paths3.path_entry_620)
              (PTX.next (setReg t 7222 (w32 x))) = some t1 ∧
            t1.pc = 2878 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
            BaseRegs p L g t1 ∧ PostFirstRegs p L g t1 ∧
            t1.regs 7228 = some (b32 p.batch) ∧ t1.regs 7220 = some (w32 tl) ∧
            t1.regs 7221 = some (w32 (prefixD L g ⟨.total .loop, w, dn, tl, u1, u2, u4, u8, u16,
              x, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩)) ∧
            t1.regs 7222 = some (w32 x) ∧
            t1.regs 7223 = some (w32 (min32 (addi grp 31) (BitVec.ofNat 64 p.batch))) ∧
            t1.regs 7224 = some (w32 (mad32 x (headsW p) acc)) := by
          rw [execPath_next_setReg hflt]
          apply Exists.intro; constructor
          · dsimp only [Paths3.path_entry_619, Paths3.path_entry_620, List.append]
            pcc_ep [hpc, hsub, hacc, hcta, hheads, haccR, hle', pcc_arith, w32, r32, i32,
              scmp, mad32]
          · refine ⟨rfl, rfl, rfl, rfl, baseRegs_over hbase, postFirstRegs_over hpf,
              ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              pcc_post [hbatch, htl, hpre, hgrp, pcc_arith, b32, w32, r32, i32, mad32]
        obtain ⟨t1, hx1, hpc1, hflt1, hsub1, hacc1, hb1, hpf1, hba1, htl1, hpr1, hto1, hgx1,
          hcu1⟩ := hstep
        exact post_lands_append
          (Step.checkCodeTable_append Paths3.path_entry_619_ok Paths3.path_entry_620_ok) hx1
          (run_scanExit1
            (by simp [code, succ, he, word32, afterTotal, Scan.late, batchOf, hle'])
            hpc1 hflt1 hsub1 hacc1 hb1 hpf1 hba1 htl1 hpr1 hto1 hgx1 hcu1)
    · exact .stop (by simp [code, succ, he, word32, hbw])
  | _ => exact .stop (by simp [code, succ, he, word32])

private theorem stepAt_total_second {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) {d : D} (hs : d.site = .total .second) :
    (code p L g).toInline.StepAt d := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  rcases d with ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩
  simp only at hs; subst hs
  refine stepAt_of_post Shard3.code_shfl_296 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, hbatch, htl, hpre⟩ := hat
  ep_regs at hbatch htl hpre
  have hcta : t.regs 1072 = some (w32 (ctaW L g)) := by
    have := hbase.2.1; ep_regs at this; exact this
  have hheads : t.regs 7138 = some (w32 (headsW p)) := by
    have := hpf.2.2; ep_regs at this; exact this
  have hva : readValue L g t 32 (.reg 7233) = .ok (w32 (prefixD L g ⟨.total .second, w, dn, tl,
      u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩)) := by
    simp [readValue, readReg, hpre, pure, Except.pure]
  obtain ⟨recv, ok, he, hu⟩ := site_shfl_idx (p := none) Shard3.code_shfl_296 Shard3.code_shfl_296
    readBits_mask32 (by decide) hb32 hva rfl (readBits_imm (n := 31) (by decide))
    (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      by_cases hgt : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true
      · have hstep : ∃ t1,
            execPath Assumptions.all L g Paths3.path_entry_652 (PTX.next (setReg t 7234 (w32 x)))
              = some t1 ∧
            t1.pc = 3086 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
            BaseRegs p L g t1 ∧ PostFirstRegs p L g t1 ∧
            t1.regs 7147 = some (w32 (paramW p.batch)) ∧ t1.regs 7232 = some (w32 tl) ∧
            t1.regs 7233 = some (w32 (prefixD L g ⟨.total .second, w, dn, tl, u1, u2, u4, u8, u16,
              x, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩)) ∧
            t1.regs 7234 = some (w32 x) ∧ t1.regs 7235 = some (w32 (i32 0)) ∧
            t1.regs 7236 = some (w32 (mul32 x (headsW p))) := by
          rw [execPath_next_setReg hflt]
          apply Exists.intro; constructor
          · dsimp only [Paths3.path_entry_652]
            pcc_ep [hpc, hsub, hacc, hcta, hheads, hgt, pcc_arith, w32, r32, i32, scmp, mul32]
          · refine ⟨rfl, rfl, rfl, rfl, baseRegs_over hbase, postFirstRegs_over hpf,
              ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              pcc_post [hbatch, htl, hpre, pcc_arith, w32, r32, i32, mul32]
        obtain ⟨t1, hx1, hpc1, hflt1, hsub1, hacc1, hb1, hpf1, hba1, htl1, hpr1, hto1, hgx1,
          hcu1⟩ := hstep
        exact post_lands_append Paths3.path_entry_652_ok hx1
          (run_scanExit2 (by simp [code, succ, he, word32, afterTotal, Scan.late, hgt])
            hpc1 hflt1 hsub1 hacc1 hb1 hpf1 hba1 htl1 hpr1 hto1 hgx1 hcu1)
      · have hgt' : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = false := by
          cases h : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) <;> simp_all
        have hstep : ∃ t1,
            execPath Assumptions.all L g (Paths3.path_entry_652 ++ Paths3.path_entry_653)
              (PTX.next (setReg t 7234 (w32 x))) = some t1 ∧
            t1.pc = 3032 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
            BaseRegs p L g t1 ∧ PostFirstRegs p L g t1 ∧
            t1.regs 7147 = some (w32 (paramW p.batch)) ∧ t1.regs 7232 = some (w32 tl) ∧
            t1.regs 7233 = some (w32 (prefixD L g ⟨.total .second, w, dn, tl, u1, u2, u4, u8, u16,
              x, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩)) ∧
            t1.regs 7234 = some (w32 x) ∧
            t1.regs 1210 = some (w32 (addi (ctaW L g) 1)) ∧
            t1.regs 7230 = some (w32 (mul32 x (headsW p))) ∧
            t1.regs 7235 = some (w32 (i32 0)) := by
          rw [execPath_next_setReg hflt]
          apply Exists.intro; constructor
          · dsimp only [Paths3.path_entry_652, Paths3.path_entry_653, List.append]
            pcc_ep [hpc, hsub, hacc, hcta, hheads, hgt', pcc_arith, w32, r32, i32, scmp, mul32]
          · refine ⟨rfl, rfl, rfl, rfl, baseRegs_over hbase, postFirstRegs_over hpf,
              ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              pcc_post [hbatch, htl, hpre, pcc_arith, w32, r32, i32, mul32, addi]
        obtain ⟨t1, hx1, hpc1, hflt1, hsub1, hacc1, hb1, hpf1, hba1, htl1, hpr1, hto1, hc1,
          hac1, hgr1⟩ := hstep
        exact post_lands_append
          (Step.checkCodeTable_append Paths3.path_entry_652_ok Paths3.path_entry_653_ok) hx1
          (run_loopHead2 hp hg (by simp [code, succ, he, word32, afterTotal, Scan.late, hgt'])
            hpc1 hflt1 hsub1 hacc1 hb1 hpf1 hba1 htl1 hpr1 hto1 hc1 hac1 hgr1)
    · exact .stop (by simp [code, succ, he, word32, hbw])
  | _ => exact .stop (by simp [code, succ, he, word32])

private theorem stepAt_total_loop2 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) {d : D} (hs : d.site = .total .loop2) :
    (code p L g).toInline.StepAt d := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  rcases d with ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩
  simp only at hs; subst hs
  refine stepAt_of_post Shard3.code_shfl_303 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, hbatch, hloop, htl, hpre⟩ := hat
  ep_regs at hbatch htl hpre
  have hcta : t.regs 1072 = some (w32 (ctaW L g)) := by
    have := hbase.2.1; ep_regs at this; exact this
  have hheads : t.regs 7138 = some (w32 (headsW p)) := by
    have := hpf.2.2; ep_regs at this; exact this
  have hcta1 : t.regs 1210 = some (w32 (addi (ctaW L g) 1)) := by
    have := hloop.1; ep_regs at this; exact this
  have haccR : t.regs 7230 = some (w32 acc) := by have := hloop.2.2.1; ep_regs at this; exact this
  have hgrp : t.regs 7235 = some (w32 (min32 (addi grp 31) (paramW p.batch))) := by
    have := hloop.2.2.2; ep_regs at this; exact this
  have hva : readValue L g t 32 (.reg 7233) = .ok (w32 (prefixD L g ⟨.total .loop2, w, dn, tl,
      u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩)) := by
    simp [readValue, readReg, hpre, pure, Except.pure]
  obtain ⟨recv, ok, he, hu⟩ := site_shfl_idx (p := none) Shard3.code_shfl_303 Shard3.code_shfl_303
    readBits_mask32 (by decide) hb32 hva rfl (readBits_imm (n := 31) (by decide))
    (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      by_cases hle : scmp .le .s (mad32 x (headsW p) acc) (ctaW L g) = true
      · have hstep : ∃ t1,
            execPath Assumptions.all L g (Paths3.path_entry_666 ++ Paths3.path_entry_667)
              (PTX.next (setReg t 7234 (w32 x))) = some t1 ∧
            t1.pc = 3032 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
            BaseRegs p L g t1 ∧ PostFirstRegs p L g t1 ∧
            t1.regs 7147 = some (w32 (paramW p.batch)) ∧ t1.regs 7232 = some (w32 tl) ∧
            t1.regs 7233 = some (w32 (prefixD L g ⟨.total .loop2, w, dn, tl, u1, u2, u4, u8, u16,
              x, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩)) ∧
            t1.regs 7234 = some (w32 x) ∧
            t1.regs 1210 = some (w32 (addi (ctaW L g) 1)) ∧
            t1.regs 7230 = some (w32 (mad32 x (headsW p) acc)) ∧
            t1.regs 7235 = some (w32 (min32 (addi grp 31) (paramW p.batch))) := by
          rw [execPath_next_setReg hflt]
          apply Exists.intro; constructor
          · dsimp only [Paths3.path_entry_666, Paths3.path_entry_667, List.append]
            pcc_ep [hpc, hsub, hacc, hcta, hheads, haccR, hle, pcc_arith, w32, r32, i32,
              scmp, mad32]
          · refine ⟨rfl, rfl, rfl, rfl, baseRegs_over hbase, postFirstRegs_over hpf,
              ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              pcc_post [hbatch, htl, hpre, hcta1, hgrp, pcc_arith, w32, r32, i32, mad32]
        obtain ⟨t1, hx1, hpc1, hflt1, hsub1, hacc1, hb1, hpf1, hba1, htl1, hpr1, hto1, hc1,
          hac1, hgr1⟩ := hstep
        exact post_lands_append
          (Step.checkCodeTable_append Paths3.path_entry_666_ok Paths3.path_entry_667_ok) hx1
          (run_loopHead2 hp hg
            (by simp [code, succ, he, word32, afterTotal, Scan.late, batchOf, hle])
            hpc1 hflt1 hsub1 hacc1 hb1 hpf1 hba1 htl1 hpr1 hto1 hc1 hac1 hgr1)
      · have hle' : scmp .le .s (mad32 x (headsW p) acc) (ctaW L g) = false := by
          cases h : scmp .le .s (mad32 x (headsW p) acc) (ctaW L g) <;> simp_all
        have hstep : ∃ t1,
            execPath Assumptions.all L g (Paths3.path_entry_666 ++ Paths3.path_entry_667)
              (PTX.next (setReg t 7234 (w32 x))) = some t1 ∧
            t1.pc = 3086 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
            BaseRegs p L g t1 ∧ PostFirstRegs p L g t1 ∧
            t1.regs 7147 = some (w32 (paramW p.batch)) ∧ t1.regs 7232 = some (w32 tl) ∧
            t1.regs 7233 = some (w32 (prefixD L g ⟨.total .loop2, w, dn, tl, u1, u2, u4, u8, u16,
              x, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩)) ∧
            t1.regs 7234 = some (w32 x) ∧
            t1.regs 7235 = some (w32 (min32 (addi grp 31) (paramW p.batch))) ∧
            t1.regs 7236 = some (w32 (mad32 x (headsW p) acc)) := by
          rw [execPath_next_setReg hflt]
          apply Exists.intro; constructor
          · dsimp only [Paths3.path_entry_666, Paths3.path_entry_667, List.append]
            pcc_ep [hpc, hsub, hacc, hcta, hheads, haccR, hle', pcc_arith, w32, r32, i32,
              scmp, mad32]
          · refine ⟨rfl, rfl, rfl, rfl, baseRegs_over hbase, postFirstRegs_over hpf,
              ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              pcc_post [hbatch, htl, hpre, hgrp, pcc_arith, w32, r32, i32, mad32]
        obtain ⟨t1, hx1, hpc1, hflt1, hsub1, hacc1, hb1, hpf1, hba1, htl1, hpr1, hto1, hgx1,
          hcu1⟩ := hstep
        exact post_lands_append
          (Step.checkCodeTable_append Paths3.path_entry_666_ok Paths3.path_entry_667_ok) hx1
          (run_scanExit2
            (by simp [code, succ, he, word32, afterTotal, Scan.late, batchOf, hle'])
            hpc1 hflt1 hsub1 hacc1 hb1 hpf1 hba1 htl1 hpr1 hto1 hgx1 hcu1)
    · exact .stop (by simp [code, succ, he, word32, hbw])
  | _ => exact .stop (by simp [code, succ, he, word32])

private theorem stepAt_total {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) {d : D} {k : Scan} (hs : d.site = .total k) :
    (code p L g).toInline.StepAt d := by
  cases k with
  | first => exact stepAt_total_first hp hg hs
  | loop => exact stepAt_total_loop hp hg hs
  | second => exact stepAt_total_second hp hg hs
  | loop2 => exact stepAt_total_loop2 hp hg hs

/-! ### 6.6 `vote`, `pre`, `tiles` (pcs 2887, 2894, 2898, 3092, 3097, 3098) -/

private theorem stepAt_vote {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : D} {late : Bool} (hs : d.site = .vote late) : (code p L g).toInline.StepAt d := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hp19 := lParam19 hp
  have hp22 := lParam22 hp
  rcases d with ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩
  simp only at hs; subst hs
  cases late with
  | false =>
    refine stepAt_of_post Shard3.code_vote_4 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, hvp, h1207, hgx, htl, hpre⟩ := hat
    ep_regs at hvp h1207 hgx htl hpre
    obtain ⟨b, he, hu⟩ := site_vote Shard3.code_vote_4 Shard3.code_vote_4 readBits_mask32
      (by decide) hb32 hvp hf
    obtain rfl := Option.some.inj hu
    by_cases h0 : scmpi .eq .b (BitVec.setWidth 64 b) 0 = true
    · refine .lands (path := Paths3.path_entry_623 ++ Paths3.path_entry_626)
        (by simp [code, succ, he, h0]; rfl)
        (Step.checkCodeTable_append Paths3.path_entry_623_ok Paths3.path_entry_626_ok) ?_
      dsimp only [Lands]
      rw [execPath_next_setReg hflt]
      apply Exists.intro; refine ⟨?_, ?_, trivial⟩
      · dsimp only [Paths3.path_entry_623, Paths3.path_entry_626, List.append]
        pcc_ep [hpc, hsub, hacc, hgx, h0, hp19, hp22, pcc_arith, w32, r32, i32, scmpi,
          BitVec.ofNat_toNat]
      · ep_atD [hbase, hpf, h1207, htl, BitVec.ofNat_toNat]
    · have h0' : scmpi .eq .b (BitVec.setWidth 64 b) 0 = false := by
        cases h : scmpi .eq .b (BitVec.setWidth 64 b) 0 <;> simp_all
      refine .lands (path := Paths3.path_entry_623 ++ Paths3.path_entry_624)
        (by simp [code, succ, he, h0']; rfl)
        (Step.checkCodeTable_append Paths3.path_entry_623_ok Paths3.path_entry_624_ok) ?_
      dsimp only [Lands]
      rw [execPath_next_setReg hflt]
      apply Exists.intro; refine ⟨?_, ?_, trivial⟩
      · dsimp only [Paths3.path_entry_623, Paths3.path_entry_624, List.append]
        pcc_ep [hpc, hsub, hacc, hgx, h0', pcc_arith, w32, r32, i32, scmpi, BitVec.ofNat_toNat]
      · ep_atD [hbase, hpf, h1207, htl, hpre, BitVec.ofNat_toNat]
  | true =>
    refine stepAt_of_post Shard3.code_vote_5 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, hvp, htl, hpre⟩ := hat
    ep_regs at hvp htl hpre
    obtain ⟨b, he, hu⟩ := site_vote Shard3.code_vote_5 Shard3.code_vote_5 readBits_mask32
      (by decide) hb32 hvp hf
    obtain rfl := Option.some.inj hu
    by_cases h0 : scmpi .eq .b (BitVec.setWidth 64 b) 0 = true
    · refine .lands (path := Paths3.path_entry_670)
        (by simp [code, succ, he, h0]; rfl) Paths3.path_entry_670_ok ?_
      dsimp only [Lands]
      rw [execPath_next_setReg hflt]
      apply Exists.intro; refine ⟨?_, ?_, trivial⟩
      · dsimp only [Paths3.path_entry_670]
        pcc_ep [hpc, hsub, hacc, h0, pcc_arith, w32, r32, i32, scmpi, BitVec.ofNat_toNat]
      · ep_atD [hbase, hpf, htl, BitVec.ofNat_toNat]
    · have h0' : scmpi .eq .b (BitVec.setWidth 64 b) 0 = false := by
        cases h : scmpi .eq .b (BitVec.setWidth 64 b) 0 <;> simp_all
      refine .lands (path := Paths3.path_entry_670 ++ Paths3.path_entry_671)
        (by simp [code, succ, he, h0']; rfl)
        (Step.checkCodeTable_append Paths3.path_entry_670_ok Paths3.path_entry_671_ok) ?_
      dsimp only [Lands]
      rw [execPath_next_setReg hflt]
      apply Exists.intro; refine ⟨?_, ?_, trivial⟩
      · dsimp only [Paths3.path_entry_670, Paths3.path_entry_671, List.append]
        pcc_ep [hpc, hsub, hacc, h0', pcc_arith, w32, r32, i32, scmpi, BitVec.ofNat_toNat]
      · ep_atD [hbase, hpf, htl, hpre, BitVec.ofNat_toNat]

private theorem stepAt_pre {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : D} {late : Bool} (hs : d.site = .pre late) : (code p L g).toInline.StepAt d := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hp19 := lParam19 hp
  have hp22 := lParam22 hp
  rcases d with ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩
  simp only at hs; subst hs
  cases late with
  | false =>
    refine stepAt_of_post Shard3.code_shfl_288 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, h1207, htl, hpre, hpop, hpop1, hch⟩ := hat
    ep_regs at h1207 htl hpre hpop hpop1 hch
    have hheads : t.regs 7138 = some (w32 (headsW p)) := by
      have := hpf.2.2; ep_regs at this; exact this
    have hva : readValue L g t 32 (.reg 7221) = .ok (w32 (prefixD L g ⟨.pre false, w, dn, tl,
        u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩)) := by
      simp [readValue, readReg, hpre, pure, Except.pure]
    have hvb : readBits L g t 32 (.reg 2353) = .ok (truncBits 32 (addi (popc bal) (-1))) := by
      simp [readBits, readReg, hpop1, w32, bind, Except.bind, pure, Except.pure]
    obtain ⟨recv, ok, he, hu⟩ := site_shfl_idx (p := none) Shard3.code_shfl_288 Shard3.code_shfl_288
      readBits_mask32 (by decide) hb32 hva rfl hvb (readBits_imm (n := 31) (by decide)) hf
    obtain rfl := Option.some.inj hu
    cases recv with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .lands (path := Paths3.path_entry_625 ++ Paths3.path_entry_626)
          (by simp [code, succ, he, word32]; rfl)
          (Step.checkCodeTable_append Paths3.path_entry_625_ok Paths3.path_entry_626_ok) ?_
        dsimp only [Lands]
        rw [execPath_next_setReg hflt]
        apply Exists.intro; refine ⟨?_, ?_, trivial⟩
        · dsimp only [Paths3.path_entry_625, Paths3.path_entry_626, List.append]
          pcc_ep [hpc, hsub, hacc, hheads, hp19, hp22, pcc_arith, w32, r32, i32]
        · ep_atD [hbase, hpf, h1207, htl, hpop, hch]
      · exact .stop (by simp [code, succ, he, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, word32])
  | true =>
    refine stepAt_of_post Shard3.code_shfl_304 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, htl, hpre, hpop, hpop1⟩ := hat
    ep_regs at htl hpre hpop hpop1
    have hva : readValue L g t 32 (.reg 7233) = .ok (w32 (prefixD L g ⟨.pre true, w, dn, tl,
        u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩)) := by
      simp [readValue, readReg, hpre, pure, Except.pure]
    have hvb : readBits L g t 32 (.reg 2447) = .ok (truncBits 32 (addi (popc bal) (-1))) := by
      simp [readBits, readReg, hpop1, w32, bind, Except.bind, pure, Except.pure]
    obtain ⟨recv, ok, he, hu⟩ := site_shfl_idx (p := none) Shard3.code_shfl_304 Shard3.code_shfl_304
      readBits_mask32 (by decide) hb32 hva rfl hvb (readBits_imm (n := 31) (by decide)) hf
    obtain rfl := Option.some.inj hu
    cases recv with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .here (by simp [code, succ, he, word32]; rfl) ?_ trivial
        refine ⟨by simp only [PTX.next, setReg, hpc, Site.pc]; try rfl,
          by simp [PTX.next, setReg, hflt],
          by simp [PTX.next, setReg, hsub], by simp [PTX.next, setReg, hacc], ?_⟩
        simp only [SiteRegs, BaseRegs, PostFirstRegs]; ep_regs
        simp only [BaseRegs] at hbase; simp only [PostFirstRegs] at hpf; ep_regs at hbase hpf
        pcc_post [hbase, hpf, htl, hpop, PTX.next, setReg, Function.update]
      · exact .stop (by simp [code, succ, he, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, word32])

private theorem run_tiles_stage3_lt {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d1 : D} {t2 : TState} {x v75 v76 v79 : BitVec 64}
    (hpc2 : t2.pc = 2931) (hflt2 : t2.fault = none) (hsub2 : t2.sub = 0) (hacc2 : t2.acc = [])
    (hb2 : BaseRegs p L g t2) (hpf2 : PostFirstRegs p L g t2)
    (hch2 : t2.regs 7228 = some (w32 (chosen d1)))
    (hba2 : t2.regs 7146 = some (w32 (paramW p.batch)))
    (hx_2 : t2.regs 2355 = some (w32 x))
    (h75_2 : t2.regs 2375 = some (w32 v75)) (h76_2 : t2.regs 2376 = some (w32 v76))
    (h79_2 : t2.regs 2379 = some (w32 v79))
    (hlt : scmp .lt .s (chosen d1) (paramW p.batch) = true)
    (hcRow : (coords p L g d1).row = addi (shl (add32 x (not32 (fdiv v75 v79))) 8) 1073741824)
    (hcHead : (coords p L g d1).head = sub32 (add32 v75 v76) (mul32 (fdiv v75 v79) v79)) :
    Lands (code p L g) (Paths3.path_entry_627.drop 33 ++ Paths3.path_entry_628 ++
      Paths3.path_entry_629) { d1 with site := .q0 }
      (PTX.next (setReg t2 2380 (w32 (sdiv v75 v79)))) := by
  have hp19 := lParam19 hp
  have hcuq2 : t2.regs 7502 = some (b64 p.cuQBase) := by
    have := hb2.2.2.2.2.2.2.2.1; ep_regs at this; exact this
  have hlane2 : t2.regs 1201 = some (w32 (laneW L g)) := by
    have := hpf2.1; ep_regs at this; exact this
  dsimp only [Lands]
  rw [execPath_next_setReg hflt2]
  apply Exists.intro; refine ⟨?_, ?_, trivial⟩
  · dsimp only [Paths3.path_entry_627, Paths3.path_entry_628, Paths3.path_entry_629,
      List.drop, List.append]
    simp only [chosen, popc, add32, r32, pcc_arith] at hlt
    pcc_ep [hpc2, hsub2, hacc2, hcuq2, hlane2, hch2, hba2, hx_2, h75_2, h76_2, h79_2,
      hlt, hp19, pcc_arith, b64, w32, r32, i32]
  · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simp only [SiteRegs, WriteBaseRegs]; ep_regs
    refine ⟨⟨baseRegs_over hb2, postFirstRegs_over hpf2, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [PTX.V5.Tactics.reduceToRegsOver, scmp, PTX.compare, laneW, paramW, r32,
        pcc_arith, Nat.reducePow, Nat.mod_mod]
    · simp only [PTX.V5.Tactics.reduceToRegsOver, w32, paramW, pcc_arith, Nat.reducePow]
    · change _ = some (w32 (coords p L g d1).row)
      rw [hcRow]
      simp only [PTX.V5.Tactics.reduceToRegsOver, fdiv, w32, r32, i32, pcc_arith, scmp, scmpi,
        sel, mul32, add32, addi, shl, not32, xor32, ep_trunc32_ite, ep_trunc32_idem,
        ep_toSigned32_trunc, ep_natCast_ne, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
        show ¬(32 ≤ 8) by decide, ↓reduceIte]
    · change _ = some (w32 (coords p L g d1).head)
      rw [hcHead]
      simp only [PTX.V5.Tactics.reduceToRegsOver, fdiv, w32, r32, i32, pcc_arith, scmp, scmpi,
        sel, mul32, add32, sub32, xor32, ep_trunc32_ite, ep_trunc32_idem,
        ep_toSigned32_trunc, ep_natCast_ne, Nat.reducePow, Nat.reduceMod]
    · simp only [PTX.V5.Tactics.reduceToRegsOver, addrS, chosen, popc, add32, r32, i32,
        pcc_arith, Nat.reduceMul, Nat.reducePow, ep_trunc32_idem]

private theorem run_tiles_stage3_ge {p : Params} {L : Launch} {g : Nat}
    {d1 : D} {t2 : TState} {x v75 v76 v79 : BitVec 64}
    (hpc2 : t2.pc = 2931) (hflt2 : t2.fault = none) (hsub2 : t2.sub = 0) (hacc2 : t2.acc = [])
    (hb2 : BaseRegs p L g t2)
    (hch2 : t2.regs 7228 = some (w32 (chosen d1)))
    (hba2 : t2.regs 7146 = some (w32 (paramW p.batch)))
    (hx_2 : t2.regs 2355 = some (w32 x))
    (h75_2 : t2.regs 2375 = some (w32 v75)) (h76_2 : t2.regs 2376 = some (w32 v76))
    (h79_2 : t2.regs 2379 = some (w32 v79))
    (hlt' : scmp .lt .s (chosen d1) (paramW p.batch) = false) :
    Lands (code p L g) (Paths3.path_entry_627.drop 33 ++ Paths3.path_entry_628 ++
      Paths3.path_entry_672 ++ Paths5.path_entry_852) { d1 with site := .exit false }
      (PTX.next (setReg t2 2380 (w32 (sdiv v75 v79)))) := by
  have hwarp2 : t2.regs 1062 = some (b32 13) := by
    have := hb2.1; ep_regs at this; exact this
  dsimp only [Lands]
  rw [execPath_next_setReg hflt2]
  apply Exists.intro; refine ⟨?_, ?_, trivial⟩
  · dsimp only [Paths3.path_entry_627, Paths3.path_entry_628, Paths3.path_entry_672,
      Paths5.path_entry_852, List.drop, List.append]
    simp only [chosen, popc, add32, r32, pcc_arith] at hlt'
    pcc_ep [hpc2, hsub2, hacc2, hwarp2, hch2, hba2, hx_2, h75_2, h76_2, h79_2,
      hlt', pcc_arith, b32, w32, r32, i32]
  · exact ⟨rfl, rfl, rfl, rfl, trivial⟩

private theorem run_tiles_prefix {p : Params} {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 2898) (hflt : t.fault = none)
    (hsub : t.sub = 0) (hacc : t.acc = [])
    (hbase : BaseRegs p L g t) (hpf : PostFirstRegs p L g t)
    {x cur tot pv ch : BitVec 64}
    (hcta : t.regs 1072 = some (w32 (ctaW L g)))
    (h1207 : t.regs 1207 = some (w32 (sub32 cur (mul32 tot (headsW p)))))
    (hpv : t.regs 7225 = some (w32 pv))
    (hk800 : t.regs 7155 = some (w32 (paramW 800)))
    (hch : t.regs 7228 = some (w32 ch))
    (hba : t.regs 7146 = some (w32 (paramW p.batch))) :
    let r2357 := sub32 (ctaW L g) (add32 (sub32 cur (mul32 tot (headsW p))) pv)
    let r2358 := shl x 8
    let k := paramW 800
    let r2366 := sel (scmp .gt .s (shrs r2358 3) k) (sel (scmp .gt .s (shrs r2358 4) k)
      (sel (scmp .gt .s (shrs r2358 5) k) (sel (scmp .gt .s (shrs r2358 6) k) (i32 1) (i32 2))
        (i32 4)) (i32 8)) (i32 16)
    ∃ t0,
      execPath Assumptions.all L g (Paths3.path_entry_627.take 15)
        (PTX.next (setReg t 2355 (w32 x))) = some t0 ∧
      t0.pc = 2914 ∧ t0.fault = none ∧ t0.sub = 0 ∧ t0.acc = [] ∧
      BaseRegs p L g t0 ∧ PostFirstRegs p L g t0 ∧
      t0.regs 7228 = some (w32 ch) ∧ t0.regs 7146 = some (w32 (paramW p.batch)) ∧
      t0.regs 2355 = some (w32 x) ∧ t0.regs 2357 = some (w32 r2357) ∧
      t0.regs 2366 = some (w32 r2366) := by
  dsimp only
  rw [execPath_next_setReg hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths3.path_entry_627, List.take]
    pcc_ep [hpc, hsub, hacc, hcta, h1207, hpv, hk800, pcc_arith, w32, r32, i32]
  · refine ⟨rfl, rfl, rfl, rfl, baseRegs_over hbase, postFirstRegs_over hpf,
      ?_, ?_, ?_, ?_, ?_⟩
    · pcc_post [hch]
    · pcc_post [hba]
    · pcc_post [w32]
    · pcc_post [pcc_arith, ctaW, headsW, w32, r32, i32,
        add32, sub32, mul32]
    · simp only [PTX.V5.Tactics.reduceToRegsOver,
        w32, r32, i32, pcc_arith, scmp, shl, shrs, sel,
        ep_trunc32_ite, ep_trunc32_idem, ep_toSigned32_trunc, ep_min_3_32, ep_min_4_32,
        ep_min_5_32, ep_min_6_32, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]

private theorem run_tiles_width {p : Params} {L : Launch} {g : Nat} {t0 : TState}
    (hpc0 : t0.pc = 2914) (hflt0 : t0.fault = none)
    (hsub0 : t0.sub = 0) (hacc0 : t0.acc = [])
    (hb0 : BaseRegs p L g t0) (hpf0 : PostFirstRegs p L g t0)
    {x ch r2357 r2366 : BitVec 64}
    (hheads0 : t0.regs 7138 = some (w32 (headsW p)))
    (hch0 : t0.regs 7228 = some (w32 ch))
    (hba0 : t0.regs 7146 = some (w32 (paramW p.batch)))
    (hx_0 : t0.regs 2355 = some (w32 x))
    (h57_0 : t0.regs 2357 = some (w32 r2357))
    (h66_0 : t0.regs 2366 = some (w32 r2366)) :
    let r2367 := min32 r2366 (headsW p)
    let r2368 := mul32 r2367 x
    ∃ t1,
      execPath Assumptions.all L g ((Paths3.path_entry_627.drop 15).take 2) t0 = some t1 ∧
      t1.pc = 2916 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      BaseRegs p L g t1 ∧ PostFirstRegs p L g t1 ∧
      t1.regs 7228 = some (w32 ch) ∧ t1.regs 7146 = some (w32 (paramW p.batch)) ∧
      t1.regs 2355 = some (w32 x) ∧ t1.regs 2357 = some (w32 r2357) ∧
      t1.regs 2367 = some (w32 r2367) ∧ t1.regs 2368 = some (w32 r2368) := by
  dsimp only
  apply Exists.intro; constructor
  · dsimp only [Paths3.path_entry_627, List.drop, List.take]
    pcc_ep [hpc0, hflt0, hsub0, hacc0, hheads0, hx_0, h66_0, pcc_arith, w32, r32, i32]
  · refine ⟨rfl, rfl, rfl, rfl, baseRegs_over hb0, postFirstRegs_over hpf0,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · pcc_post [hch0]
    · pcc_post [hba0]
    · pcc_post [hx_0]
    · pcc_post [h57_0]
    · simp only [PTX.V5.Tactics.reduceToRegsOver, headsW,
        w32, r32, pcc_arith, min32, ep_min_beq_max, ep_trunc32_ite,
        ep_trunc32_idem, ep_toSigned32_mod, ep_toSigned32_trunc,
        Nat.mod_mod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
    · simp only [PTX.V5.Tactics.reduceToRegsOver, headsW,
        w32, r32, pcc_arith, min32, mul32, ep_min_beq_max,
        ep_trunc32_ite, ep_trunc32_idem, ep_toSigned32_mod,
        ep_toSigned32_trunc, Nat.mod_mod, Nat.reducePow,
        Bool.false_eq_true, ↓reduceIte]

private theorem run_tiles_remainder {p : Params} {L : Launch} {g : Nat} {t1 : TState}
    (hpc1 : t1.pc = 2916) (hflt1 : t1.fault = none)
    (hsub1 : t1.sub = 0) (hacc1 : t1.acc = [])
    (hb1 : BaseRegs p L g t1) (hpf1 : PostFirstRegs p L g t1)
    {x ch r2357 r2367 r2368 : BitVec 64}
    (hheads1 : t1.regs 7138 = some (w32 (headsW p)))
    (hch1 : t1.regs 7228 = some (w32 ch))
    (hba1 : t1.regs 7146 = some (w32 (paramW p.batch)))
    (hx_1 : t1.regs 2355 = some (w32 x))
    (h57_1 : t1.regs 2357 = some (w32 r2357))
    (h67_1 : t1.regs 2367 = some (w32 r2367))
    (h68_1 : t1.regs 2368 = some (w32 r2368)) :
    let heads := headsW p
    let r2373 := fdiv r2357 r2368
    let r2375 := sub32 r2357 (mul32 r2373 r2368)
    let r2376 := mul32 r2373 r2367
    let r2379 := sel (scmp .gt .s (add32 r2376 r2367) heads) (sub32 heads r2376) r2367
    ∃ t2,
      execPath Assumptions.all L g ((Paths3.path_entry_627.drop 18).take 14)
        (PTX.next (setReg t1 2369 (w32 (sdiv r2357 r2368)))) = some t2 ∧
      t2.pc = 2931 ∧ t2.fault = none ∧ t2.sub = 0 ∧ t2.acc = [] ∧
      BaseRegs p L g t2 ∧ PostFirstRegs p L g t2 ∧
      t2.regs 7228 = some (w32 ch) ∧ t2.regs 7146 = some (w32 (paramW p.batch)) ∧
      t2.regs 2355 = some (w32 x) ∧ t2.regs 2375 = some (w32 r2375) ∧
      t2.regs 2376 = some (w32 r2376) ∧ t2.regs 2379 = some (w32 r2379) := by
  dsimp only
  rw [execPath_next_setReg hflt1]
  apply Exists.intro; constructor
  · dsimp only [Paths3.path_entry_627, List.drop, List.take]
    pcc_ep [hpc1, hsub1, hacc1, hheads1, h57_1, h67_1, h68_1, pcc_arith, w32, r32, i32]
  · refine ⟨rfl, rfl, rfl, rfl, baseRegs_over hb1, postFirstRegs_over hpf1,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · pcc_post [hch1]
    · pcc_post [hba1]
    · pcc_post [hx_1]
    · simp only [PTX.V5.Tactics.reduceToRegsOver, fdiv, w32,
        r32, i32, pcc_arith, scmp, scmpi, sel, mul32, add32, sub32, xor32,
        ep_trunc32_ite, ep_trunc32_idem, ep_toSigned32_trunc, ep_natCast_ne,
        Nat.reducePow, Nat.reduceMod]
    · simp only [PTX.V5.Tactics.reduceToRegsOver, fdiv, w32,
        r32, i32, pcc_arith, scmp, scmpi, sel, mul32, add32, xor32,
        ep_trunc32_ite, ep_trunc32_idem, ep_toSigned32_trunc, ep_natCast_ne,
        Nat.reducePow, Nat.reduceMod]
    · simp only [PTX.V5.Tactics.reduceToRegsOver,
        fdiv, w32, r32, i32, pcc_arith, scmp, scmpi, sel, mul32, add32, sub32,
        xor32, ep_trunc32_ite, ep_trunc32_idem, ep_toSigned32_trunc, ep_natCast_ne,
        Nat.mod_mod, Nat.reducePow, Nat.reduceMod]

private theorem run_tiles_second_div {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) {t t2 : TState} {d d1 : D} {e : Event} {x v76 : BitVec 64}
    (hx12 : execPath Assumptions.all L g (Paths3.path_entry_627.take 32)
      (PTX.next (setReg t 2355 (w32 x))) = some t2)
    (hpc2 : t2.pc = 2931) (hflt2 : t2.fault = none) (hsub2 : t2.sub = 0) (hacc2 : t2.acc = [])
    (hb2 : BaseRegs p L g t2) (hpf2 : PostFirstRegs p L g t2)
    (hch2 : t2.regs 7228 = some (w32 (chosen d1)))
    (hba2 : t2.regs 7146 = some (w32 (paramW p.batch)))
    (hx_2 : t2.regs 2355 = some (w32 x))
    (h75_2 : t2.regs 2375 = some (w32 (coords p L g d1).n2))
    (h76_2 : t2.regs 2376 = some (w32 v76))
    (h79_2 : t2.regs 2379 = some (w32 (coords p L g d1).d2))
    (hcRow : (coords p L g d1).row = addi
      (shl (add32 x (not32 (fdiv (coords p L g d1).n2 (coords p L g d1).d2))) 8) 1073741824)
    (hcHead : (coords p L g d1).head = sub32 (add32 (coords p L g d1).n2 v76)
      (mul32 (fdiv (coords p L g d1).n2 (coords p L g d1).d2) (coords p L g d1).d2))
    (hn : (code p L g).next d e =
      if divOk (coords p L g d1).n2 (coords p L g d1).d2 then
        some (some (if scmp .lt .s (chosen d1) (paramW p.batch) then { d1 with site := .q0 }
          else { d1 with site := .exit false }))
      else none) :
    Step.Post (code p L g).toInline d e (PTX.next (setReg t 2355 (w32 x))) := by
  have ha2 : readBits L g t2 32 (.reg 2375) = .ok (r32 (coords p L g d1).n2) := by
    simp [readBits, readReg, h75_2, w32, r32, bind, Except.bind, pure, Except.pure]
  have hb2' : readBits L g t2 32 (.reg 2379) = .ok (r32 (coords p L g d1).d2) := by
    simp [readBits, readReg, h79_2, w32, r32, bind, Except.bind, pure, Except.pure]
  cases hd2 : divOk (coords p L g d1).n2 (coords p L g d1).d2 with
  | false =>
    obtain ⟨f2, hf2⟩ := intDiv_of_divOk_false hd2
    exact post_dead_div (by
        rw [hn]
        simp [hd2])
      (execPath_take_ok Paths3.path_entry_627_ok) hx12
      (code_of_checkCodeTable_getElem Paths3.path_entry_627_ok (i := 32) (by decide))
      hpc2 hflt2 (by decide) ha2 hb2' hf2
  | true =>
    obtain ⟨q2, hq2, hq2'⟩ := intDiv_of_divOk_true hd2
    have hdiv2 : execPath Assumptions.all L g [Paths3.path_entry_627[32]] t2 =
        some (PTX.next (setReg t2 2380
            (w32 (sdiv (coords p L g d1).n2 (coords p L g d1).d2)))) := by
      have h32 : Paths3.path_entry_627[32] =
          (2931, ⟨none, .int ⟨.div, .int .s 32, false, [some 2380],
            [.reg 2375, .reg 2379]⟩⟩) := rfl
      rw [h32, execPath_all_eq_nil (by decide)]
      simp only [execPath, hpc2, ↓reduceIte]
      rw [execInstr_div_s32_ok hflt2 rfl ha2 hb2' hq2, hq2']
      rfl
    have hsplit : Paths3.path_entry_627 =
        Paths3.path_entry_627.take 32 ++ [Paths3.path_entry_627[32]] ++
        Paths3.path_entry_627.drop 33 := by rfl
    by_cases hlt : scmp .lt .s (chosen d1) (paramW p.batch) = true
    · refine .lands (d' := { d1 with site := .q0 })
        (path := Paths3.path_entry_627 ++ Paths3.path_entry_628 ++ Paths3.path_entry_629)
        (by
          rw [hn]
          simp [hd2, hlt])
        (Step.checkCodeTable_append
          (Step.checkCodeTable_append Paths3.path_entry_627_ok Paths3.path_entry_628_ok)
          Paths3.path_entry_629_ok) ?_
      obtain ⟨t3, hx3, hat3, hinv3⟩ :=
        run_tiles_stage3_lt hp hpc2 hflt2 hsub2 hacc2 hb2 hpf2 hch2 hba2 hx_2
          h75_2 h76_2 h79_2 hlt hcRow hcHead
      refine ⟨t3, ?_, hat3, hinv3⟩
      rw [hsplit, List.append_assoc, List.append_assoc, List.append_assoc,
        execPath_append, hx12, Option.bind_some, execPath_append, hdiv2, Option.bind_some]
      simpa [List.append_assoc] using hx3
    · have hlt' : scmp .lt .s (chosen d1) (paramW p.batch) = false :=
        Bool.eq_false_iff.mpr hlt
      refine .lands (d' := { d1 with site := .exit false })
        (path := Paths3.path_entry_627 ++ Paths3.path_entry_628 ++ Paths3.path_entry_672 ++
          Paths5.path_entry_852)
        (by
          rw [hn]
          simp [hd2, hlt'])
        (Step.checkCodeTable_append
          (Step.checkCodeTable_append
            (Step.checkCodeTable_append Paths3.path_entry_627_ok Paths3.path_entry_628_ok)
            Paths3.path_entry_672_ok)
          Paths5.path_entry_852_ok) ?_
      obtain ⟨t3, hx3, hat3, hinv3⟩ :=
        run_tiles_stage3_ge hpc2 hflt2 hsub2 hacc2 hb2 hch2 hba2 hx_2
          h75_2 h76_2 h79_2 hlt'
      refine ⟨t3, ?_, hat3, hinv3⟩
      rw [hsplit, List.append_assoc, List.append_assoc, List.append_assoc,
        List.append_assoc, execPath_append, hx12, Option.bind_some, execPath_append,
        hdiv2, Option.bind_some]
      simpa [List.append_assoc] using hx3

private theorem stepAt_tiles_late {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : D} (hs : d.site = .tiles true) : (code p L g).toInline.StepAt d := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  rcases d with ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩
  simp only at hs; subst hs
  refine stepAt_of_post Shard3.code_shfl_305 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, htl, hpop⟩ := hat
  ep_regs at htl hpop
  have hwarp : t.regs 1062 = some (b32 13) := by have := hbase.1; ep_regs at this; exact this
  have hva : readValue L g t 32 (.reg 7232) = .ok (w32 tl) := by
    simp [readValue, readReg, htl, pure, Except.pure]
  have hvb : readBits L g t 32 (.reg 1214) = .ok (truncBits 32 (popc bal)) := by
    simp [readBits, readReg, hpop, w32, bind, Except.bind, pure, Except.pure]
  obtain ⟨recv, ok, he, hu⟩ := site_shfl_idx (p := none) Shard3.code_shfl_305 Shard3.code_shfl_305
    readBits_mask32 (by decide) hb32 hva rfl hvb (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      refine .lands (path := Paths3.path_entry_672 ++ Paths5.path_entry_852)
        (by simp [code, succ, he]; rfl)
        (Step.checkCodeTable_append Paths3.path_entry_672_ok Paths5.path_entry_852_ok) ?_
      dsimp only [Lands]
      rw [execPath_next_setReg hflt]
      apply Exists.intro; refine ⟨?_, ?_, trivial⟩
      · dsimp only [Paths3.path_entry_672, Paths5.path_entry_852, List.append]
        pcc_ep [hpc, hsub, hacc, hwarp, pcc_arith, b32, w32, r32, i32]
      · exact ⟨rfl, rfl, rfl, rfl, trivial⟩
    · exact .stop (by simp [code, succ, he, hbw])
  | _ => exact .stop (by simp [code, succ, he])

private theorem stepAt_tiles_first {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : D} (hs : d.site = .tiles false) : (code p L g).toInline.StepAt d := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  rcases d with ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩
  simp only at hs; subst hs
  refine stepAt_of_post Shard3.code_shfl_289 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hflt, hsub, hacc, hbase, hpf, h1207, htl, hpop, hch, hpv, hba, hk800⟩ := hat
  ep_regs at h1207 htl hpop hch hpv hba hk800
  have hcta : t.regs 1072 = some (w32 (ctaW L g)) := by
    have := hbase.2.1; ep_regs at this; exact this
  have hva : readValue L g t 32 (.reg 7220) = .ok (w32 tl) := by
    simp [readValue, readReg, htl, pure, Except.pure]
  have hvb : readBits L g t 32 (.reg 1208) = .ok (truncBits 32 (popc bal)) := by
    simp [readBits, readReg, hpop, w32, bind, Except.bind, pure, Except.pure]
  obtain ⟨recv, ok, he, hu⟩ := site_shfl_idx (p := none) Shard3.code_shfl_289 Shard3.code_shfl_289
    readBits_mask32 (by decide) hb32 hva rfl hvb (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      let d1 : D := ⟨.tiles false, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur,
        bal, pv, x, c0, c1⟩
      let heads := headsW p
      let k := paramW 800
      let r1207 := sub32 cur (mul32 tot heads)
      let r2357 := sub32 (ctaW L g) (add32 r1207 pv)
      let r2358 := shl x 8
      let r2366 := sel (scmp .gt .s (shrs r2358 3) k) (sel (scmp .gt .s (shrs r2358 4) k)
        (sel (scmp .gt .s (shrs r2358 5) k) (sel (scmp .gt .s (shrs r2358 6) k) (i32 1) (i32 2))
          (i32 4)) (i32 8)) (i32 16)
      let r2367 := min32 r2366 heads
      let r2368 := mul32 r2367 x
      have hst1a := run_tiles_prefix (x := x) hpc hflt hsub hacc hbase hpf
        hcta h1207 hpv hk800 hch hba
      obtain ⟨t0, hx0, hpc0, hflt0, hsub0, hacc0, hb0, hpf0, hch0, hba0, hx_0, h57_0,
        h66_0⟩ := hst1a
      have hheads0 : t0.regs 7138 = some (w32 heads) := by
        have := hpf0.2.2; ep_regs at this; exact this
      have hst1b := run_tiles_width hpc0 hflt0 hsub0 hacc0 hb0 hpf0 hheads0
        hch0 hba0 hx_0 h57_0 h66_0
      obtain ⟨t1, hx1b, hpc1, hflt1, hsub1, hacc1, hb1, hpf1, hch1, hba1, hx_1, h57_1, h67_1,
        h68_1⟩ := hst1b
      have hx1 : execPath Assumptions.all L g (Paths3.path_entry_627.take 17)
          (PTX.next (setReg t 2355 (w32 x))) = some t1 := by
        have hsp : Paths3.path_entry_627.take 17 =
            Paths3.path_entry_627.take 15 ++ (Paths3.path_entry_627.drop 15).take 2 := by rfl
        rw [hsp, execPath_append, hx0, Option.bind_some, hx1b]
      have ha1 : readBits L g t1 32 (.reg 2357) = .ok (r32 r2357) := by
        simp [readBits, readReg, h57_1, w32, r32, bind, Except.bind, pure, Except.pure]
        rfl
      have hb1' : readBits L g t1 32 (.reg 2368) = .ok (r32 r2368) := by
        simp [readBits, readReg, h68_1, w32, r32, bind, Except.bind, pure, Except.pure]
        rfl
      cases hd1 : divOk (coords p L g d1).n1 (coords p L g d1).d1 with
      | false =>
        obtain ⟨f1, hf1⟩ := intDiv_of_divOk_false hd1
        exact post_dead_div (by simp [code, succ, he, afterTiles, d1, hd1])
          (execPath_take_ok Paths3.path_entry_627_ok) hx1
          (code_of_checkCodeTable_getElem Paths3.path_entry_627_ok (i := 17) (by decide))
          hpc1 hflt1 (by decide) ha1 hb1' hf1
      | true =>
        obtain ⟨q1, hq1, hq1'⟩ := intDiv_of_divOk_true hd1
        have hdiv1 : execPath Assumptions.all L g [Paths3.path_entry_627[17]] t1 =
            some (PTX.next (setReg t1 2369 (w32 (sdiv r2357 r2368)))) := by
          have h17 : Paths3.path_entry_627[17] =
              (2916, ⟨none, .int ⟨.div, .int .s 32, false, [some 2369],
                [.reg 2357, .reg 2368]⟩⟩) := rfl
          rw [h17, execPath_all_eq_nil (by decide)]
          simp only [execPath, hpc1, ↓reduceIte]
          rw [execInstr_div_s32_ok hflt1 rfl ha1 hb1' hq1, hq1']
          rfl
        have hheads1 : t1.regs 7138 = some (w32 heads) := by
          have := hpf1.2.2; ep_regs at this; exact this
        have hst2 := run_tiles_remainder hpc1 hflt1 hsub1 hacc1 hb1 hpf1 hheads1
          hch1 hba1 hx_1 h57_1 h67_1 h68_1
        obtain ⟨t2, hx2, hpc2, hflt2, hsub2, hacc2, hb2, hpf2, hch2, hba2, hx_2, h75_2, h76_2,
          h79_2⟩ := hst2
        have hx12 : execPath Assumptions.all L g (Paths3.path_entry_627.take 32)
            (PTX.next (setReg t 2355 (w32 x))) = some t2 := by
          have hsp : Paths3.path_entry_627.take 32 =
              Paths3.path_entry_627.take 17 ++ [Paths3.path_entry_627[17]] ++
              (Paths3.path_entry_627.drop 18).take 14 := by rfl
          rw [hsp, execPath_append, execPath_append, hx1, Option.bind_some, hdiv1,
            Option.bind_some, hx2]
        refine run_tiles_second_div hp (d1 := d1) hx12 hpc2 hflt2 hsub2 hacc2
          hb2 hpf2 hch2 hba2 hx_2 h75_2 h76_2 h79_2 rfl rfl ?_
        rw [he]
        simp only [code, succ, afterTiles, d1, hd1, Bool.false_eq_true, ↓reduceIte]
        split <;> rfl
    · exact .stop (by simp [code, succ, he, hbw])
  | _ => exact .stop (by simp [code, succ, he])

private theorem stepAt_tiles {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : D} {late : Bool} (hs : d.site = .tiles late) : (code p L g).toInline.StepAt d := by
  cases late with
  | false => exact stepAt_tiles_first hp hs
  | true => exact stepAt_tiles_late hp hs

/-! ### 6.7 Writeback (`q0`, `q1`, `ready`, `store`, `commit`, `drain`, `free`) and `exit` -/

private theorem stepAt_q0 {p : Params} {L : Launch} {g : Nat} {d : D}
    (hs : d.site = .q0) : (code p L g).toInline.StepAt d := by
  rcases d with ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩
  simp only at hs; subst hs
  refine stepAt_of_post Shard3.code_load_44 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hflt, hsub, hacc, hwb, hrow, hhead, haddr⟩ := hat
  ep_regs at hrow hhead haddr
  dsimp only [Shard3.instr_load_44] at hf
  obtain ⟨bs, he, hcont⟩ := fires_load32_cont hf hsub hacc haddr
  cases hrb : rebuild 3 bs with
  | error f =>
    rw [hrb] at hcont
    exact .fault (by simp [code, succ, he, hrb]) (by rw [hcont])
  | ok v =>
    rw [hrb] at hcont; subst hcont
    cases v with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .here (by simp [code, succ, he, hrb, word32]; rfl) ?_ trivial
        refine ⟨by simp only [PTX.next, setReg, hpc, Site.pc],
          by simp [PTX.next, setReg, hflt],
          by simp [PTX.next, setReg, hsub], by simp [PTX.next, setReg, hacc], ?_⟩
        simp only [SiteRegs, WriteBaseRegs, BaseRegs, PostFirstRegs]; ep_regs
        simp only [WriteBaseRegs, BaseRegs, PostFirstRegs] at hwb; ep_regs at hwb
        pcc_post [hwb, hrow, hhead, haddr, PTX.next, setReg, Function.update]
      · exact .stop (by simp [code, succ, he, hrb, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, hrb, word32])

private theorem stepAt_q1 {p : Params} {L : Launch} {g : Nat} {d : D}
    (hs : d.site = .q1) : (code p L g).toInline.StepAt d := by
  rcases d with ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩
  simp only at hs; subst hs
  refine stepAt_of_post Shard3.code_load_45 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hflt, hsub, hacc, hwb, hrow, hhead, haddr, hc0⟩ := hat
  ep_regs at hrow hhead haddr hc0
  dsimp only [Shard3.instr_load_45] at hf
  obtain ⟨bs, he, hcont⟩ := fires_load32_cont hf hsub hacc haddr
  cases hrb : rebuild 3 bs with
  | error f =>
    rw [hrb] at hcont
    exact .fault (by simp [code, succ, he, hrb]) (by rw [hcont])
  | ok v =>
    rw [hrb] at hcont; subst hcont
    cases v with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .lands (path := Paths3.path_entry_630)
          (by simp [code, succ, he, hrb, word32]; rfl) Paths3.path_entry_630_ok ?_
        dsimp only [Lands]
        rw [execPath_next_setReg hflt]
        apply Exists.intro; refine ⟨?_, ?_, trivial⟩
        · dsimp only [Paths3.path_entry_630]
          pcc_ep [hpc, hsub, hacc, hrow, hc0, pcc_arith, w32, r32, i32]
        · ep_atD [hwb, hhead]
      · exact .stop (by simp [code, succ, he, hrb, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, hrb, word32])

private theorem stepAt_ready {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : D} {st : Fin 2} (hs : d.site = .ready st) : (code p L g).toInline.StepAt d := by
  rcases d with ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩
  simp only at hs; subst hs
  fin_cases st
  · refine stepAt_of_post Shard3.code_mbarWait_31 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hwb, hhead, hc1, hrow, hzero⟩ := hat
    ep_regs at hhead hc1 hrow hzero
    have h2390 : t.regs 2390 = some (b32 (L.sharedBase + 208)) := by
      have := hwb.1.2.2.2.1; ep_regs at this; exact this
    have hp10 : t.regs 7290 = some (.ptr 64 false (.param (param 10)) 0) := by
      have := hwb.1.2.2.2.2.2.2.1; ep_regs at this; exact this
    have hloc := mbarLoc_off (g := g) hp (k := 208) (off := 0) (by decide) (by decide)
      (by have := hp.shared; omega) h2390
    have hpar : readBits L g t 32 (.reg 7229) = .ok (BitVec.ofNat 64 0) := by
      simp [readBits, readReg, hzero, w32, i32, truncBits, bind, Except.bind, pure, Except.pure]
    obtain ⟨ok, sc, he, hu⟩ := site_mbar_wait_at Shard3.code_mbarWait_31 Shard3.code_mbarWait_31
      hloc hpar hf
    obtain rfl := Option.some.inj hu
    cases ok with
    | true =>
      refine .lands (path := Paths3.path_entry_631 ++ Paths3.path_entry_633)
        (by simp [code, succ, he]; rfl)
        (Step.checkCodeTable_append Paths3.path_entry_631_ok Paths3.path_entry_633_ok) ?_
      dsimp only [Lands]
      rw [execPath_next_setReg hflt]
      apply Exists.intro; refine ⟨?_, ?_, trivial⟩
      · dsimp only [Paths3.path_entry_631, Paths3.path_entry_633, List.append]
        pcc_ep [hpc, hsub, hacc, hp10, pcc_arith, b64, w32, r32, i32]
      · ep_atD [hwb, hhead, hc1, hrow, hzero]
    | false =>
      refine .lands (path := Paths3.path_entry_631 ++ Paths3.path_entry_632)
        (by simp [code, succ, he]; rfl)
        (Step.checkCodeTable_append Paths3.path_entry_631_ok Paths3.path_entry_632_ok) ?_
      dsimp only [Lands]
      rw [execPath_next_setReg hflt]
      apply Exists.intro; refine ⟨?_, ?_, trivial⟩
      · dsimp only [Paths3.path_entry_631, Paths3.path_entry_632, List.append]
        pcc_ep [hpc, hsub, hacc, pcc_arith]
      · ep_atD [hwb, hhead, hc1, hrow, hzero]
  · refine stepAt_of_post Shard3.code_mbarWait_32 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hwb, hst, h32, h64, h96, h2391⟩ := hat
    ep_regs at h32 h64 h96 h2391
    have hrow : t.regs 2395 = some (w32 (sub32 (add32 (coords p L g ⟨.ready 1, w, dn, tl, u1, u2,
        u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩).row c0) c1)) := by
      have := hst.2.2.1; ep_regs at this; exact this
    have hzero : t.regs 7229 = some (w32 (i32 0)) := by
      have := hst.2.2.2.1; ep_regs at this; exact this
    have h2391' : t.regs 2391 = some (b32 (L.sharedBase + 216)) := by
      rw [sb_addi hp (k := 216) (by decide) (by decide)] at h2391; exact h2391
    have hloc := mbarLoc_off (g := g) hp (k := 216) (off := 0) (by decide) (by decide)
      (by have := hp.shared; omega) h2391'
    have hpar : readBits L g t 32 (.reg 7229) = .ok (BitVec.ofNat 64 0) := by
      simp [readBits, readReg, hzero, w32, i32, truncBits, bind, Except.bind, pure, Except.pure]
    obtain ⟨ok, sc, he, hu⟩ := site_mbar_wait_at Shard3.code_mbarWait_32 Shard3.code_mbarWait_32
      hloc hpar hf
    obtain rfl := Option.some.inj hu
    cases ok with
    | true =>
      refine .lands (path := Paths3.path_entry_638 ++ Paths3.path_entry_640)
        (by simp [code, succ, he]; rfl)
        (Step.checkCodeTable_append Paths3.path_entry_638_ok Paths3.path_entry_640_ok) ?_
      dsimp only [Lands]
      rw [execPath_next_setReg hflt]
      apply Exists.intro; refine ⟨?_, ?_, trivial⟩
      · dsimp only [Paths3.path_entry_638, Paths3.path_entry_640, List.append]
        pcc_ep [hpc, hsub, hacc, hrow, pcc_arith, w32, r32, i32]
      · ep_atD [hwb, hst, h32, h64, h96]
    | false =>
      refine .lands (path := Paths3.path_entry_638 ++ Paths3.path_entry_639)
        (by simp [code, succ, he]; rfl)
        (Step.checkCodeTable_append Paths3.path_entry_638_ok Paths3.path_entry_639_ok) ?_
      dsimp only [Lands]
      rw [execPath_next_setReg hflt]
      apply Exists.intro; refine ⟨?_, ?_, trivial⟩
      · dsimp only [Paths3.path_entry_638, Paths3.path_entry_639, List.append]
        pcc_ep [hpc, hsub, hacc, pcc_arith]
      · ep_atD [hwb, hst, h32, h64, h96, h2391]

private theorem stepAt_store {p : Params} {L : Launch} {g : Nat} {d : D} {st : Fin 2} {b : Fin 4}
    (hs : d.site = .store st b) : (code p L g).toInline.StepAt d := by
  rcases d with ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩
  simp only at hs; subst hs
  fin_cases st
  · fin_cases b
    · refine stepAt_of_post Shard3.code_bulkCopy_218 rfl rfl ?_
      intro t e u hat _ hf
      obtain ⟨hpc, hflt, hsub, hacc, hwb, hst, -, -, -⟩ := hat
      dsimp only [Shard3.instr_bulkCopy_218] at hf
      have hu := fires_cpTensorStore_cont hf; subst hu
      refine .lands (path := Paths3.path_entry_634)
        (by simp [code, succ, storeNext]; rfl) Paths3.path_entry_634_ok ?_
      dsimp only [Lands]
      rw [execPath_next_over hflt]
      apply Exists.intro; refine ⟨?_, ?_, trivial⟩
      · dsimp only [Paths3.path_entry_634]; pcc_ep [hpc, hsub, hacc, pcc_arith]
      · ep_atD [hwb, hst]
    · refine stepAt_of_post Shard3.code_bulkCopy_219 rfl rfl ?_
      intro t e u hat _ hf
      obtain ⟨hpc, hflt, hsub, hacc, hwb, hst, h32, -, -⟩ := hat
      have h32' := h32 (by decide); ep_regs at h32'
      dsimp only [Shard3.instr_bulkCopy_219] at hf
      have hu := fires_cpTensorStore_cont hf; subst hu
      refine .lands (path := Paths3.path_entry_635)
        (by simp [code, succ, storeNext]; rfl) Paths3.path_entry_635_ok ?_
      dsimp only [Lands]
      rw [execPath_next_over hflt]
      apply Exists.intro; refine ⟨?_, ?_, trivial⟩
      · dsimp only [Paths3.path_entry_635]; pcc_ep [hpc, hsub, hacc, pcc_arith]
      · ep_atD [hwb, hst, h32']
    · refine stepAt_of_post Shard3.code_bulkCopy_220 rfl rfl ?_
      intro t e u hat _ hf
      obtain ⟨hpc, hflt, hsub, hacc, hwb, hst, h32, h64, -⟩ := hat
      have h32' := h32 (by decide); have h64' := h64 (by decide); ep_regs at h32' h64'
      dsimp only [Shard3.instr_bulkCopy_220] at hf
      have hu := fires_cpTensorStore_cont hf; subst hu
      refine .lands (path := Paths3.path_entry_636)
        (by simp [code, succ, storeNext]; rfl) Paths3.path_entry_636_ok ?_
      dsimp only [Lands]
      rw [execPath_next_over hflt]
      apply Exists.intro; refine ⟨?_, ?_, trivial⟩
      · dsimp only [Paths3.path_entry_636]; pcc_ep [hpc, hsub, hacc, pcc_arith]
      · ep_atD [hwb, hst, h32', h64']
    · refine stepAt_of_post Shard3.code_bulkCopy_221 rfl rfl ?_
      intro t e u hat _ hf
      obtain ⟨hpc, hflt, hsub, hacc, hwb, hst, h32, h64, h96⟩ := hat
      dsimp only [Shard3.instr_bulkCopy_221] at hf
      have hu := fires_cpTensorStore_cont hf; subst hu
      refine .here (by simp [code, succ, storeNext]; rfl) ?_ trivial
      exact ⟨by simp only [PTX.next, hpc, Site.pc]; try rfl, hflt, hsub, hacc, hwb, hst,
        h32 (by decide), h64 (by decide), h96 (by decide)⟩
  · fin_cases b
    · refine stepAt_of_post Shard3.code_bulkCopy_223 rfl rfl ?_
      intro t e u hat _ hf
      obtain ⟨hpc, hflt, hsub, hacc, hsr⟩ := hat
      dsimp only [Shard3.instr_bulkCopy_223] at hf
      have hu := fires_cpTensorStore_cont hf; subst hu
      refine .here (by simp [code, succ, storeNext]; rfl) ?_ trivial
      exact ⟨by simp only [PTX.next, hpc, Site.pc]; try rfl, hflt, hsub, hacc, hsr⟩
    · refine stepAt_of_post Shard3.code_bulkCopy_224 rfl rfl ?_
      intro t e u hat _ hf
      obtain ⟨hpc, hflt, hsub, hacc, hsr⟩ := hat
      dsimp only [Shard3.instr_bulkCopy_224] at hf
      have hu := fires_cpTensorStore_cont hf; subst hu
      refine .here (by simp [code, succ, storeNext]; rfl) ?_ trivial
      exact ⟨by simp only [PTX.next, hpc, Site.pc]; try rfl, hflt, hsub, hacc, hsr⟩
    · refine stepAt_of_post Shard3.code_bulkCopy_225 rfl rfl ?_
      intro t e u hat _ hf
      obtain ⟨hpc, hflt, hsub, hacc, hsr⟩ := hat
      dsimp only [Shard3.instr_bulkCopy_225] at hf
      have hu := fires_cpTensorStore_cont hf; subst hu
      refine .here (by simp [code, succ, storeNext]; rfl) ?_ trivial
      exact ⟨by simp only [PTX.next, hpc, Site.pc]; try rfl, hflt, hsub, hacc, hsr⟩
    · refine stepAt_of_post Shard3.code_bulkCopy_226 rfl rfl ?_
      intro t e u hat _ hf
      obtain ⟨hpc, hflt, hsub, hacc, hwb, hst, -, -, -, -⟩ := hat
      dsimp only [Shard3.instr_bulkCopy_226] at hf
      have hu := fires_cpTensorStore_cont hf; subst hu
      refine .here (by simp [code, succ, storeNext]; rfl) ?_ trivial
      exact ⟨by simp only [PTX.next, hpc, Site.pc]; try rfl,
        hflt, hsub, hacc, hwb, hst.2.2.2.1⟩

private theorem stepAt_commit {p : Params} {L : Launch} {g : Nat} {d : D} {st : Fin 2}
    (hs : d.site = .commit st) : (code p L g).toInline.StepAt d := by
  rcases d with ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩
  simp only at hs; subst hs
  fin_cases st
  · refine stepAt_of_post Shard3.code_bulkCopy_222 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hwb, hst, h32, h64, h96⟩ := hat
    ep_regs at h32 h64 h96
    have hsb : t.regs 2535 = some (b32 L.sharedBase) := by
      have := hwb.1.2.2.2.2.1; ep_regs at this; exact this
    obtain ⟨-, hu⟩ := site_bulk_commit Shard3.code_bulkCopy_222 Shard3.code_bulkCopy_222 hf
    obtain rfl := Option.some.inj hu
    refine .lands (path := Paths3.path_entry_637)
      (by simp [code, succ]; rfl) Paths3.path_entry_637_ok ?_
    dsimp only [Lands]
    rw [execPath_next_over hflt]
    apply Exists.intro; refine ⟨?_, ?_, trivial⟩
    · dsimp only [Paths3.path_entry_637]
      pcc_ep [hpc, hsub, hacc, hsb, pcc_arith, b32, w32, r32, i32]
    · ep_atD [hwb, hst, h32, h64, h96]
  · refine stepAt_of_post Shard3.code_bulkCopy_227 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hsr⟩ := hat
    obtain ⟨-, hu⟩ := site_bulk_commit Shard3.code_bulkCopy_227 Shard3.code_bulkCopy_227 hf
    obtain rfl := Option.some.inj hu
    refine .here (by simp [code, succ]; rfl) ?_ trivial
    exact ⟨by simp only [PTX.next, hpc, Site.pc]; try rfl, hflt, hsub, hacc, hsr⟩

private theorem stepAt_drain {p : Params} {L : Launch} {g : Nat} {d : D} {st : Fin 2}
    (hs : d.site = .drain st) : (code p L g).toInline.StepAt d := by
  rcases d with ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩
  simp only at hs; subst hs
  fin_cases st
  · refine stepAt_of_post Shard3.code_bulkCopy_228 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hwb, hzero⟩ := hat
    ep_regs at hzero
    obtain ⟨-, hu⟩ := site_bulk_wait Shard3.code_bulkCopy_228 Shard3.code_bulkCopy_228 hf
    obtain rfl := Option.some.inj hu
    refine .lands (path := Paths3.path_entry_641)
      (by simp [code, succ]; rfl) Paths3.path_entry_641_ok ?_
    dsimp only [Lands]
    rw [execPath_next_over hflt]
    apply Exists.intro; refine ⟨?_, ?_, trivial⟩
    · dsimp only [Paths3.path_entry_641]; pcc_ep [hpc, hsub, hacc, pcc_arith]
    · ep_atD [hwb, hzero]
  · refine stepAt_of_post Shard3.code_bulkCopy_229 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hsr⟩ := hat
    obtain ⟨-, hu⟩ := site_bulk_wait Shard3.code_bulkCopy_229 Shard3.code_bulkCopy_229 hf
    obtain rfl := Option.some.inj hu
    refine .here (by simp [code, succ]; rfl) ?_ trivial
    exact ⟨by simp only [PTX.next, hpc, Site.pc]; try rfl, hflt, hsub, hacc, hsr⟩

private theorem stepAt_free {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : D} {st : Fin 2} (hs : d.site = .free st) : (code p L g).toInline.StepAt d := by
  rcases d with ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩
  simp only at hs; subst hs
  fin_cases st
  · refine stepAt_of_post Shard3.code_mbarArrive_8 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hwb, hzero, h2400⟩ := hat
    have h6497 : t.regs 6497 = some (b32 (L.sharedBase + 224)) := by
      have := hwb.1.2.2.2.2.2.1; ep_regs at this; exact this
    have h2400' : t.regs 2400 = some (w32 (i32 1)) := by ep_regs at h2400; exact h2400
    have hloc := mbarLoc_off (g := g) hp (k := 224) (off := 0) (by decide) (by decide)
      (by have := hp.shared; omega) h6497
    have hcnt : readBits L g t 32 (.reg 2400) = .ok (BitVec.ofNat 64 1) := by
      simp [readBits, readReg, h2400', w32, i32, truncBits, bind, Except.bind, pure, Except.pure]
    obtain ⟨sc, -, hu⟩ := site_mbar_arrive_at Shard3.code_mbarArrive_8 Shard3.code_mbarArrive_8
      hloc (readBits_imm (n := 0) (by decide)) hcnt hf
    obtain rfl := Option.some.inj hu
    refine .here (by simp [code, succ]; rfl) ?_ trivial
    refine ⟨by simp only [PTX.next, mbarStateDest, hpc, Site.pc]; decide,
      by simp [PTX.next, mbarStateDest, hflt],
      by simp [PTX.next, mbarStateDest, hsub],
      by simp [PTX.next, mbarStateDest, hacc], ?_⟩
    simp only [SiteRegs, WriteBaseRegs, BaseRegs, PostFirstRegs]; ep_regs
    simp only [WriteBaseRegs, BaseRegs, PostFirstRegs] at hwb; ep_regs at hwb hzero h2400
    pcc_post [hwb, hzero, h2400, PTX.next, mbarStateDest, setReg, Function.update]
  · refine stepAt_of_post Shard3.code_mbarArrive_9 rfl rfl ?_
    intro t e u hat _ hf
    obtain ⟨hpc, hflt, hsub, hacc, hwb, hzero, h2400⟩ := hat
    ep_regs at hzero h2400
    have h2535 : t.regs 2535 = some (b32 (L.sharedBase + 0)) := by
      have := hwb.1.2.2.2.2.1; ep_regs at this; exact this
    have hcuq : t.regs 7506 = some (b64 p.cuQBase) := by
      have := hwb.1.2.2.2.2.2.2.2.2; ep_regs at this; exact this
    have hlane : t.regs 1201 = some (w32 (laneW L g)) := by
      have := hwb.2.1.1; ep_regs at this; exact this
    have h307 : t.regs 307 = some (.pred (scmp .gt .s (laneW L g) (paramW p.batch))) := by
      have := hwb.2.2.1; ep_regs at this; exact this
    have hloc := mbarLoc_off (g := g) hp (k := 0) (off := 232) (by decide) (by decide)
      (by have := hp.shared; omega) h2535
    have hcnt : readBits L g t 32 (.reg 2400) = .ok (BitVec.ofNat 64 1) := by
      simp [readBits, readReg, h2400, w32, i32, truncBits, bind, Except.bind, pure, Except.pure]
    obtain ⟨sc, -, hu⟩ := site_mbar_arrive_at Shard3.code_mbarArrive_9 Shard3.code_mbarArrive_9
      hloc (readBits_imm (n := 0) (by decide)) hcnt hf
    obtain rfl := Option.some.inj hu
    by_cases hgt : scmp .gt .s (laneW L g) (paramW p.batch) = true
    · refine .lands (path := Paths3.path_entry_642)
        (by simp [code, succ, hgt]; rfl) Paths3.path_entry_642_ok ?_
      dsimp only [Lands]
      rw [execPath_next_mbarStateDest hflt]
      apply Exists.intro; refine ⟨?_, ?_, trivial⟩
      · dsimp only [Paths3.path_entry_642]
        pcc_ep [hpc, hsub, hacc, h307, hgt, pcc_arith, Function.update]
      · ep_atD [hwb, hzero, Function.update]
    · have hgt' : scmp .gt .s (laneW L g) (paramW p.batch) = false := by
        cases h : scmp .gt .s (laneW L g) (paramW p.batch) <;> simp_all
      refine .lands (path := Paths3.path_entry_642 ++ Paths3.path_entry_643)
        (by simp [code, succ, hgt']; rfl)
        (Step.checkCodeTable_append Paths3.path_entry_642_ok Paths3.path_entry_643_ok) ?_
      dsimp only [Lands]
      rw [execPath_next_mbarStateDest hflt]
      apply Exists.intro; refine ⟨?_, ?_, trivial⟩
      · dsimp only [Paths3.path_entry_642, Paths3.path_entry_643, List.append]
        pcc_ep [hpc, hsub, hacc, h307, hgt', hlane, hcuq, pcc_arith, b64, w32, laneW, r32, i32,
          Function.update]
      · ep_atD [hwb, Function.update]

private theorem stepAt_exit {p : Params} {L : Launch} {g : Nat} {d : D} {late : Bool}
    (hs : d.site = .exit late) : (code p L g).toInline.StepAt d := by
  rcases d with ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩
  simp only at hs; subst hs
  refine stepAt_of_post Shard6.code_exit_0 rfl rfl ?_
  intro t e u _ _ hf
  exact False.elim (site_ret_succ Shard6.code_exit_0 Shard6.code_exit_0 hf)

/-! ### 6.8 Top-level `stepAt` -/

/-- The strict step obligations (`.inline` mode). -/
private theorem stepAtI {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (d : D) : (code p L g).toInline.StepAt d := by
  cases hs : d.site with
  | start => exact stepAt_start hs
  | word k => exact stepAt_word hs
  | down k => exact stepAt_down hp hs
  | up k j =>
    cases k with
    | first => exact stepAt_up_first hp hs
    | loop => exact stepAt_up_loop hp hs
    | second => exact stepAt_up_second hp hs
    | loop2 => exact stepAt_up_loop2 hp hs
  | total k => exact stepAt_total hp hg hs
  | vote _ => exact stepAt_vote hp hs
  | pre _ => exact stepAt_pre hp hs
  | tiles _ => exact stepAt_tiles hp hs
  | q0 => exact stepAt_q0 hs
  | q1 => exact stepAt_q1 hs
  | ready _ => exact stepAt_ready hp hs
  | store _ _ => exact stepAt_store hs
  | commit _ => exact stepAt_commit hs
  | drain _ => exact stepAt_drain hs
  | free _ => exact stepAt_free hp hs
  | exit _ => exact stepAt_exit hs

/-- Every state of the output warp's site machine satisfies its V5 step obligation. -/
theorem stepAt {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (d : D) : (code p L g).StepAt d :=
  (stepAtI hp hg d).toDeferred

/-- **The output warp's steps are strict.** -/
theorem stepFor {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (d : D) (e : Event) : (code p L g).StepFor d e :=
  (stepAtI hp hg d).stepFor e

/-! ## 7. No undefined behaviour at the read and store sites -/

/-- A 32-bit global load whose address is 4-byte aligned is a read. -/
private theorem fires_load32_rd {L : Launch} {g pc d r bw : Nat} {off : Int} {a : MemAccess}
    {t : TState} {e : Event} {o : Option TState} {bv : BitVec 64}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e o)
    (hsub : t.sub = 0) (hr : t.regs r = some (.bits 64 bv))
    (hal : (truncBits 64 bv + BitVec.ofInt 64 off).toNat % 4 = 0)
    (hrule : a.rule = some .threadAccess := by rfl)
    (hsp : a.locSpace? = some .global := by rfl)
    (hbase : a.addr.base = .reg r bw := by rfl)
    (hkind : a.kind = .load := by rfl)
    (hsem : a.sem = .weak := by rfl)
    (hnc : a.nc = false := by rfl)
    (hoff : a.addr.off = off := by rfl)
    (hd : a.regs = [d] := by rfl)
    (hw : a.elem.width = 32 := by rfl) :
    ∃ bs, e.kind = .rd (wordAcc (truncBits 64 bv + BitVec.ofInt 64 off).toNat) bs := by
  simp only [eventTmpl] at hf
  rw [memTmpl_direct_weakLoad hrule hsp hbase hkind hsem, hnc, hoff, hd] at hf
  simp only [loadTmpl, hsub, bind, Except.bind, pure, Except.pure,
    effAddr, elemAcc, readBits, readReg, hr, hw, Nat.reduceDiv, List.length_singleton,
    Nat.mul_zero, Nat.mul_one, Bool.false_eq_true, ↓reduceIte,
    show ¬((4 : Nat) = 0) by decide, false_or] at hf
  rw [ep_if_neg (by omega)] at hf
  simp only [Fires] at hf
  obtain ⟨bs, -, he, -⟩ := hf
  exact ⟨bs, by rw [he]; rfl⟩

/-- **A read site loads its word** (no undefined behaviour) when the word's address is 4-byte
aligned. -/
theorem read_rd {p : Params} {L : Launch} {g : Nat} {d : D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hat : AtD p L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hs : (∃ k, d.site = .word k) ∨ d.site = .q0 ∨ d.site = .q1)
    (hal : (rdAddr p L g d).toNat % 4 = 0) :
    ∃ bs, e.kind = .rd (wordAcc (rdAddr p L g d).toNat) bs := by
  have hsr := hat.2.2.2.2
  rcases hs with ⟨k, hs⟩ | hs | hs
  · cases k with
    | first =>
      simp only [rdAddr, vbits, hs] at hal ⊢
      rw [hs] at hc hf; simp only [SiteRegs, hs, rFirst_eq] at hsr
      obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_load_42)
      dsimp only [Shard2.instr_load_42] at hf
      exact fires_load32_rd hf hat.2.2.1 hsr.2.2.2 hal
    | loop =>
      simp only [rdAddr, vbits, hs] at hal ⊢
      rw [hs] at hc hf; simp only [SiteRegs, hs, rLoop_eq] at hsr
      obtain rfl := Option.some.inj (hc.symm.trans Shard3.code_load_43)
      dsimp only [Shard3.instr_load_43] at hf
      exact fires_load32_rd hf hat.2.2.1 hsr.2.2.2.2 hal
    | second =>
      simp only [rdAddr, vbits, hs] at hal ⊢
      rw [hs] at hc hf; simp only [SiteRegs, hs, rSecond_eq] at hsr
      obtain rfl := Option.some.inj (hc.symm.trans Shard3.code_load_46)
      dsimp only [Shard3.instr_load_46] at hf
      exact fires_load32_rd hf hat.2.2.1 hsr.2.2.2 hal
    | loop2 =>
      simp only [rdAddr, vbits, hs] at hal ⊢
      rw [hs] at hc hf; simp only [SiteRegs, hs, rLoop2_eq] at hsr
      obtain rfl := Option.some.inj (hc.symm.trans Shard3.code_load_47)
      dsimp only [Shard3.instr_load_47] at hf
      exact fires_load32_rd hf hat.2.2.1 hsr.2.2.2.2 hal
  · simp only [rdAddr, vbits, hs] at hal ⊢
    rw [hs] at hc hf; simp only [SiteRegs, hs, rWrite_eq] at hsr
    obtain rfl := Option.some.inj (hc.symm.trans Shard3.code_load_44)
    dsimp only [Shard3.instr_load_44] at hf
    exact fires_load32_rd hf hat.2.2.1 hsr.2.2.2 hal
  · simp only [rdAddr, vbits, hs] at hal ⊢
    rw [hs] at hc hf; simp only [SiteRegs, hs, rWrite_eq] at hsr
    obtain rfl := Option.some.inj (hc.symm.trans Shard3.code_load_45)
    dsimp only [Shard3.instr_load_45] at hf
    exact fires_load32_rd hf hat.2.2.1 hsr.2.2.2.1 hal

private theorem store_toInt_W {n : Nat} (h : n < 2 ^ 31) :
    (BitVec.ofNat 32 (W n).toNat).toInt = n := by
  simp only [W, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), BitVec.toInt_eq_toNat_of_lt (by simp; omega)]
  simp; omega

private theorem store_addi128 {a : Nat} (h : a + 128 < 2 ^ 32) : addi (W a) 128 = W (a + 128) :=
  addi_W (n := 128) (by decide) h

/-- A tile-mode store through the O map, from a 128-byte aligned slot, with four coordinate
words below `2 ^ 31` whose first is a multiple of 32, is a tensor store. -/
private theorem store_tensor {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {t : TState} {pc : Nat} {ins : Instr} {e : Event} {o : Option TState}
    {r0 r1 r2 r3 src base off j y z w : Nat}
    (hcode : kernel.code[pc]? = some ⟨none, .cpTensorStore (.reg 7868)
      [.reg r0, .reg r1, .reg r2, .reg r3] src (off : Int) (some (.reg 7869)) .tile none⟩)
    (hc : kernel.code[pc]? = some ins)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hmap : t.regs 7868 = some (.ptr 64 true (.param (param 10)) 0))
    (hpol : t.regs 7869 = some (b64 0)) (hsrc : t.regs src = some (b32 base))
    (hb : base + off < 2 ^ 32) (h128 : (base + off) % 128 = 0)
    (h0 : t.regs r0 = some (b32 (32 * j))) (h1 : t.regs r1 = some (b32 y))
    (h2 : t.regs r2 = some (b32 z)) (h3 : t.regs r3 = some (b32 w))
    (hj : j < 4) (hy : y < 2 ^ 31) (hz : z < 2 ^ 31) (hw : w < 2 ^ 31) :
    ∀ f, e.kind ≠ .ub f := by
  obtain ⟨hm1, hm2, hm5, hm3, hm4, -⟩ := hp.maps 10 p.oMapAddress ⟨3, p.oMap⟩ (by simp)
  have ha : tensorMapAddress L g t (.reg 7868) = .ok p.oMapAddress :=
    tensorMapAddress_param_reg hmap hm1 (by simp [mapParam, ParamObjectDecl.bytes]; omega)
  have hm : tensorMap L g t (.reg 7868) [.reg r0, .reg r1, .reg r2, .reg r3] .tile =
      .ok (p.oMapAddress, ⟨3, p.oMap⟩) :=
    tensorMap_of_address ha hm2 hm3 rfl hm4 (.inl rfl)
  have hd := sharedEffAddr_b32_off (L := L) (g := g) (cluster := false) hsrc hb
  have hvs : [Opnd.reg r0, .reg r1, .reg r2, .reg r3].mapM (readBits L g t 32) =
      .ok [W (32 * j), W y, W z, W w] := by
    simp [List.mapM_cons, readBits_b32 h0 (by omega), readBits_b32 h1 (by omega),
      readBits_b32 h2 (by omega), readBits_b32 h3 (by omega)]
    rfl
  have hpolicy : cachePolicyRead L g t (some (.reg 7869)) = .ok () := by
    simp [cachePolicyRead, readBits_b64 hpol (by decide), bind, Except.bind, pure, Except.pure]
  have hOrigin : ∀ axis : Fin (3 + 1),
      0 ≤ (BitVec.ofNat 32 ([W (32 * j), W y, W z, W w].getD axis.val 0).toNat).toInt := by
    intro axis
    fin_cases axis <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;>
      rw [store_toInt_W (by omega)] <;> omega
  have hbox : TensorDescriptor.BoxAligned (TensorMode.transfer .tile p.oMap)
      (fun axis =>
        (BitVec.ofNat 32 ([W (32 * j), W y, W z, W w].getD axis.val 0).toNat).toInt) := by
    simp only [TensorDescriptor.BoxAligned, TensorMode.transfer, Fin.val_zero,
      List.getD_cons_zero]
    rw [store_toInt_W (by omega)]
    have h4 : p.oMap.format.bytes = 4 := rfl
    rw [h4]
    omega
  obtain ⟨he, -⟩ := site_cp_tensor_store_gen hc hcode hm rfl hd (by simpa using h128) hvs
    hpolicy hOrigin (.inl rfl) hbox hf
  intro f hk
  rw [he] at hk
  cases hk

/-- **A store site's tensor store is no undefined behaviour** when the state holds the chosen
request `batch` with row base `2 ^ 30 + 256 * tile` and head `head` (`TraceEpi.write_tile`). -/
theorem store_noUb {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) {d : D}
    {t : TState} {ins : Instr} {e : Event} {o : Option TState} (hat : AtD p L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) {st : Fin 2} {b : Fin 4}
    (hs : d.site = .store st b) {batch head tile : Nat}
    (hrow : (coords p L g d).row = W (2 ^ 30 + 256 * tile))
    (hhead : (coords p L g d).head = W head)
    (hc0 : d.c0 = W (p.qOffset batch)) (hc1 : d.c1 = W (p.qOffset (batch + 1)))
    (hb : batch < p.batch) (htile : 256 * tile < p.qLength batch) (hhd : head < 2 ^ 31)
    (hq1 : p.qOffset (batch + 1) ≤ p.totalQ) :
    ∀ f, e.kind ≠ .ub f := by
  have hq0 := (hp.lengths batch hb).1
  have htot := hp.shape.2.2.2.2.2
  have hql : p.qLength batch = p.qOffset (batch + 1) - p.qOffset batch := rfl
  have hsb := hp.shared
  have hsr := hat.2.2.2.2
  have hrv : sub32 (add32 (coords p L g d).row d.c0) d.c1 =
      W (2 ^ 30 + 256 * tile + p.qOffset batch - p.qOffset (batch + 1)) := by
    rw [hrow, hc0, hc1, add32_W (by omega), sub32_W (by omega) (by omega)]
  have hSR : StoreRegs p L g d t ∧ BaseRegs p L g t := by
    fin_cases st <;> fin_cases b <;> simp only [SiteRegs, hs] at hsr <;>
      exact ⟨hsr.2.1, hsr.1.1⟩
  obtain ⟨⟨h2941, h2954, h2956, h2957, h2961, h2962⟩, hbr⟩ := hSR
  simp only [rWrite_eq, hhead, hrv] at h2941 h2954 h2956 h2957 h2961 h2962
  rw [hc1] at h2954
  simp only [BaseRegs, rBase_eq] at hbr
  have h25 : t.regs 2535 = some (b32 L.sharedBase) := hbr.2.2.2.2.1
  have h1178 : t.regs 1178 = some (b32 (L.sharedBase + 68608)) := hbr.2.2.1
  have hhr : t.regs 7227 = some (b32 head) := h2941
  have hcr : t.regs 2393 = some (b32 (p.qOffset (batch + 1))) := h2954
  have hrw0 : t.regs 2395 =
      some (b32 (2 ^ 30 + 256 * tile + p.qOffset batch - p.qOffset (batch + 1))) := h2956
  have hx0 : t.regs 7229 = some (b32 (32 * 0)) := by rw [h2957]; decide
  fin_cases st <;> fin_cases b <;> rw [hs] at hc hf
  · exact store_tensor hp Shard3.code_bulkCopy_218 hc hf h2961 h2962 h25 (off := 3072)
      (by omega) (by omega) hx0 hrw0 hhr hcr (by decide) (by omega) hhd (by omega)
  · have hx1 : t.regs 2396 = some (b32 (32 * 1)) := by
      simp only [SiteRegs, hs, rWrite_eq] at hsr
      rw [hsr.2.2.1 (by decide)]; decide
    exact store_tensor hp Shard3.code_bulkCopy_219 hc hf h2961 h2962 h25 (off := 19456)
      (by omega) (by omega) hx1 hrw0 hhr hcr (by decide) (by omega) hhd (by omega)
  · have hx2 : t.regs 2397 = some (b32 (32 * 2)) := by
      simp only [SiteRegs, hs, rWrite_eq] at hsr
      rw [hsr.2.2.2.1 (by decide)]; decide
    exact store_tensor hp Shard3.code_bulkCopy_220 hc hf h2961 h2962 h25 (off := 35840)
      (by omega) (by omega) hx2 hrw0 hhr hcr (by decide) (by omega) hhd (by omega)
  · have hx3 : t.regs 2398 = some (b32 (32 * 3)) := by
      simp only [SiteRegs, hs, rWrite_eq] at hsr
      rw [hsr.2.2.2.2 (by decide)]; decide
    exact store_tensor hp Shard3.code_bulkCopy_221 hc hf h2961 h2962 h25 (off := 52224)
      (by omega) (by omega) hx3 hrw0 hhr hcr (by decide) (by omega) hhd (by omega)
  all_goals
    have hrw1 : t.regs 2399 = some (b32 (2 ^ 30 + 256 * tile + p.qOffset batch -
        p.qOffset (batch + 1) + 128)) := by
      simp only [SiteRegs, hs, rWrite_eq, hrv] at hsr
      rw [hsr.2.2.2.2.2, store_addi128 (by omega)]; rfl
  · exact store_tensor hp Shard3.code_bulkCopy_223 hc hf h2961 h2962 h1178 (off := 0)
      (by omega) (by omega) hx0 hrw1 hhr hcr (by decide) (by omega) hhd (by omega)
  · have hx1 : t.regs 2396 = some (b32 (32 * 1)) := by
      simp only [SiteRegs, hs, rWrite_eq] at hsr
      rw [hsr.2.2.1]; decide
    exact store_tensor hp Shard3.code_bulkCopy_224 hc hf h2961 h2962 h25 (off := 84992)
      (by omega) (by omega) hx1 hrw1 hhr hcr (by decide) (by omega) hhd (by omega)
  · have hx2 : t.regs 2397 = some (b32 (32 * 2)) := by
      simp only [SiteRegs, hs, rWrite_eq] at hsr
      rw [hsr.2.2.2.1]; decide
    exact store_tensor hp Shard3.code_bulkCopy_225 hc hf h2961 h2962 h25 (off := 101376)
      (by omega) (by omega) hx2 hrw1 hhr hcr (by decide) (by omega) hhd (by omega)
  · have hx3 : t.regs 2398 = some (b32 (32 * 3)) := by
      simp only [SiteRegs, hs, rWrite_eq] at hsr
      rw [hsr.2.2.2.2.1]; decide
    exact store_tensor hp Shard3.code_bulkCopy_226 hc hf h2961 h2962 h25 (off := 117760)
      (by omega) (by omega) hx3 hrw1 hhr hcr (by decide) (by omega) hhd (by omega)

end
end PTX.Kernels.TmlFa4Fwd.Proof.Epilogue

-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
public import Kernels.TmlFa4Fwd.Proof.Ref.Loader
public import Kernels.TmlFa4Fwd.Assumptions.Transparency
import Kernels.TmlFa4Fwd.Proof.Cert.Shard0
public import Kernels.TmlFa4Fwd.Data.Shard0Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard1
public import Kernels.TmlFa4Fwd.Data.Shard1Code
import Kernels.TmlFa4Fwd.Proof.Cert.Paths1
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
public import Kernels.TmlFa4Fwd.Data.Shard6Code
import Kernels.TmlFa4Fwd.Proof.Cert.Regs
public import Lemmas.V5.Cert.ShardLookup
public import Lemmas.V5.Domain.LocalMem
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Tma
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.V5.Step.Combinators
import Tactics.PccClose
import Mathlib.Tactic.FinCases
public import Lemmas.V5.Cert.SymExec
public import Lemmas.V5.Cert.UnrollCheck
public import Kernels.TmlFa4Fwd.Proof.Ref.LoaderV5Base

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain PTX.V5.Cert PTX.V5.Arith PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Epilogue (Scan)
open Cert
noncomputable section
set_option maxRecDepth 4096
local macro "pcc_loader" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try rw [execPath_core_eq (by decide +kernel)]
    pcc_unroll_run [w32, w64, decide_true, decide_false, $ts,*]))
/-! ### 7.x Scheduler selection & request reads (`vote`, `pre`, `tiles`, `q0`, `q1`, `uk`) -/

private theorem sS_if_pos {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by split_ifs; rfl

private theorem sS_if_neg {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by split_ifs; rfl

private theorem sS_natCast_ne (a b : Nat) : ((a : Int) ≠ (b : Int)) ↔ (a ≠ b) :=
  not_congr Int.ofNat_inj

private theorem sS_mod32_mod64 (n : Nat) :
    n % 4294967296 % 18446744073709551616 = n % 4294967296 :=
  Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))

private theorem sS_trunc32_idem (x : BitVec 64) :
    truncBits 32 (truncBits 32 x) = truncBits 32 x := by
  simp [truncBits]

private theorem sS_execPath_ite_true {A : List Assumption} {L : Launch} {g : Nat}
    {path : List (Nat × Instr)} {c : Prop} [Decidable c] {t1 t2 : TState} {r : Option TState}
    (hc : c) (h : execPath A L g path t1 = r) :
    execPath A L g path (if c then t1 else t2) = r := by
  rw [sS_if_pos hc]; exact h

private theorem sS_execPath_ite_false {A : List Assumption} {L : Launch} {g : Nat}
    {path : List (Nat × Instr)} {c : Prop} [Decidable c] {t1 t2 : TState} {r : Option TState}
    (hc : ¬c) (h : execPath A L g path t2 = r) :
    execPath A L g path (if c then t1 else t2) = r := by
  rw [sS_if_neg hc]; exact h

private theorem sS_toSigned32_mod (n : Nat) :
    toSigned 32 (BitVec.ofNat 64 (n % 4294967296)) = toSigned 32 (BitVec.ofNat 64 n) := by
  simp only [toSigned, BitVec.toNat_ofNat, Nat.reducePow, sS_mod32_mod64]
  have h : n % 18446744073709551616 % 4294967296 = n % 4294967296 := by
    rw [Nat.mod_mod_of_dvd _ (by decide)]
  simp only [Nat.mod_mod, h]

private theorem sS_toSigned32_trunc (x : BitVec 64) :
    toSigned 32 (truncBits 32 x) = toSigned 32 x := by
  simp only [toSigned, truncBits, BitVec.toNat_ofNat, Nat.reducePow, sS_mod32_mod64, Nat.mod_mod]

private theorem sS_execInstr_div_s32_ok {L : Launch} {g d : Nat} {a b : Opnd} {t : TState}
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

private theorem sS_execPath_cons_div_s32_ok {L : Launch} {g pc pc0 sub d : Nat} {a b : Opnd}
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
  have hx := sS_execInstr_div_s32_ok rfl hloc ha hb hd
  simp only [PTX.next, setReg_mk_toRegsOver] at hx
  exact (execPath_cons_some hpc hx).trans hrest

private theorem sS_execInstr_div_u32_ok {L : Launch} {g d : Nat} {a b : Opnd} {t : TState}
    {va vb : BitVec 64} {q : Int}
    (hf : t.fault = none)
    (hloc : (Op.int ⟨.div, .int .u 32, false, [some d], [a, b]⟩).isLocal = true)
    (ha : readBits L g t 32 a = .ok va) (hb : readBits L g t 32 b = .ok vb)
    (hd : intDiv .u 32 va vb = .ok q) :
    execInstr [] L g ⟨none, .int ⟨.div, .int .u 32, false, [some d], [a, b]⟩⟩ t =
      some (PTX.next (setReg t d (.bits 32 (intBits 32 q)))) := by
  apply execInstr_unguarded hf hloc
  rw [execLocalA_nil]
  simp [execLocal, Op.rule, IntInstr.rule, execInt, DType.intLanes?, DType.width,
    ha, hb, hd, bind, Except.bind, pure, Except.pure, intResult]

private theorem sS_execPath_cons_div_u32_ok {L : Launch} {g pc pc0 sub d : Nat} {a b : Opnd}
    {rest : List (Nat × Instr)} {m : List (Nat × Value)} {regs : Nat → Option Value}
    {cf : Option Bool} {acc : List Value} {t' : TState} {va vb : BitVec 64} {q : Int}
    (hpc : pc = pc0)
    (hloc : (Op.int ⟨.div, .int .u 32, false, [some d], [a, b]⟩).isLocal = true)
    (ha : readBits L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 a = .ok va)
    (hb : readBits L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 b = .ok vb)
    (hd : intDiv .u 32 va vb = .ok q)
    (hrest : execPath [] L g rest
      ⟨pc + 1, toRegsOver (insReg d (.bits 32 (intBits 32 q)) m) regs,
        cf, sub, acc, none⟩ = some t') :
    execPath [] L g
      ((pc0, ⟨none, .int ⟨.div, .int .u 32, false, [some d], [a, b]⟩⟩) :: rest)
      ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ = some t' := by
  have hx := sS_execInstr_div_u32_ok rfl hloc ha hb hd
  simp only [PTX.next, setReg_mk_toRegsOver] at hx
  exact (execPath_cons_some hpc hx).trans hrest

private theorem sS_execInstr_selp_b32 {L : Launch} {g d p : Nat} {a b : Opnd} {t : TState}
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

private theorem sS_execPath_cons_selp {L : Launch} {g pc pc0 sub d p : Nat} {a b : Opnd}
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
      ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ = some t' := by
  have hx := sS_execInstr_selp_b32 (L := L) (g := g) rfl hloc hp ha hb
  simp only [PTX.next, setReg_mk_toRegsOver] at hx
  exact (execPath_cons_some hpc hx).trans hrest

private theorem sS_min_3_32 : min 3 32 = 3 := rfl
private theorem sS_min_4_32 : min 4 32 = 4 := rfl
private theorem sS_min_5_32 : min 5 32 = 5 := rfl
private theorem sS_min_6_32 : min 6 32 = 6 := rfl
private theorem sS_min_31_32 : min 31 32 = 31 := rfl
private theorem sS_min_8_32 : min 8 32 = 8 := rfl
private theorem sS_min_beq_max : (IntOp.min false == IntOp.max false) = false := rfl
private theorem sS_trunc32_ite (c : Prop) [Decidable c] (a b : BitVec 64) :
    truncBits 32 (if c then a else b) = if c then truncBits 32 a else truncBits 32 b := by
  split_ifs <;> rfl

private theorem sS_execPath_next_setReg {L : Launch} {g r : Nat} {v : Value}
    {path : List (Nat × Instr)} {t : TState} (hf : t.fault = none) :
    execPath Assumptions.all L g path (PTX.next (setReg t r v)) =
      execPath Assumptions.all L g path
        ⟨t.pc + 1, toRegsOver [(r, v)] t.regs, t.cf, t.sub, t.acc, none⟩ := by
  congr 1; cases t; cases hf
  simp only [PTX.next, setReg, TState.mk.injEq, true_and, and_true]
  funext k; by_cases hk : k = r
  · subst hk; simp [toRegsOver_cons, Function.update]
  · simp [toRegsOver_cons, toRegsOver_nil, Function.update, hk, beq_false_of_ne hk]

private theorem sS_intDiv_of_divOk_true {x y : BitVec 64} (h : divOk x y = true) :
    ∃ q, intDiv .s 32 (r32 x) (r32 y) = .ok q ∧ intBits 32 q = sdiv x y := by
  unfold divOk divOkAux sdiv divQAux at *
  cases hd : intDiv .s 32 (r32 x) (r32 y) with
  | ok q => exact ⟨q, rfl, rfl⟩
  | error f => simp [hd] at h

private theorem sS_intDiv_of_divOk_false {x y : BitVec 64} (h : divOk x y = false) :
    ∃ f, intDiv .s 32 (r32 x) (r32 y) = .error f := by
  unfold divOk divOkAux at h
  cases hd : intDiv .s 32 (r32 x) (r32 y) with
  | ok q => simp [hd] at h
  | error f => exact ⟨f, rfl⟩

local macro "pcc_sel_step" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    first
      | (pcc_unroll_step [Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
           Int.ofNat_eq_natCast, $ts,*]
         try simp only [Bool.bne_false, Bool.bne_true, Bool.false_eq_true, Bool.not_false,
           Bool.not_true, ↓reduceIte, Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow,
           Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]
         try (first
           | (apply sS_execPath_ite_true; on_goal 1 =>
               (simp_all [sS_mod32_mod64, sS_trunc32_idem, sS_toSigned32_mod,
                  sS_toSigned32_trunc, ge_iff_le, sS_natCast_ne, Int.ofNat_inj,
                  Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_true, Bool.and_eq_false_iff,
                  Bool.or_eq_true, Bool.or_eq_false_iff, Bool.false_eq_true, ↓reduceIte,
                  decide_eq_true_eq, decide_eq_false_iff_not, Int.not_lt, Int.not_le]
                (try grind)
                done))
           | (apply sS_execPath_ite_false; on_goal 1 =>
               (simp_all [sS_mod32_mod64, sS_trunc32_idem, sS_toSigned32_mod,
                  sS_toSigned32_trunc, ge_iff_le, sS_natCast_ne, Int.ofNat_inj,
                  Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_true, Bool.and_eq_false_iff,
                  Bool.or_eq_true, Bool.or_eq_false_iff, Bool.false_eq_true, ↓reduceIte,
                  decide_eq_true_eq, decide_eq_false_iff_not, Int.not_lt, Int.not_le]
                (try grind)
                done))))
      | (apply sS_execPath_cons_selp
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
      | (apply sS_execPath_cons_div_s32_ok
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
         (on_goal 1 => (simp only [$ts,*]; first | rfl | assumption))
         (try simp only [PTX.V5.Tactics.reduceInsReg]))))

/-- Run a loader path from an overlay state (`execPath_core_eq` first). -/
local macro "pcc_sel" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try rw [execPath_core_eq (by decide +kernel)]
    try rw [PTX.V5.Cert.init_tstate_toRegs]
    try pcc_over_init
    (repeat pcc_sel_step [w32, w64, decide_true, decide_false, $ts,*])
    try rfl))


private theorem sS_param19 : param 19 =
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

private theorem sS_param22 : param 22 =
    "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
    ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
    ptrbf16gmemalign16o1i64div8_0_param_22" := by
  have h : toString (22 : Nat) = "22" := by
    rw [Nat.toString_eq_repr, Nat.repr_eq_repr_append_repr (by decide)]
    simp only [show (22 / 10 : Nat) = 2 by decide, show (22 % 10 : Nat) = 2 by decide,
      Nat.repr_of_lt (n := 2) (by decide), Nat.digitChar_eq_two.mpr rfl]
    rfl
  unfold param; rw [h]; rfl

private theorem sS_lParam19 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
      ptrbf16gmemalign16o1i64div8_0_param_19" = some (BitVec.ofNat 64 p.batch) := by
  rw [← sS_param19]; exact (hp.values (19, p.batch) (by simp [Params.scalarWords])).2

private theorem sS_lParam22 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
      ptrbf16gmemalign16o1i64div8_0_param_22" = some (BitVec.ofNat 64 800) := by
  rw [← sS_param22]; exact (hp.values (22, 800) (by simp [Params.scalarWords])).2

private theorem sS_start_over {p : Params} {L : Launch} {g w pc' sub : Nat} {t : TState}
    {cf : Option Bool} {acc : List Value} {m : List (Nat × Value)}
    (h : StartRegs p L g w t)
    (hf : startRegList.all (freshFrom (m.map Prod.fst)) = true := by
      simp only [List.map_cons, List.map_nil]; decide +kernel) :
    StartRegs p L g w ⟨pc', toRegsOver m t.regs, cf, sub, acc, none⟩ :=
  startRegs_frame h fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp hf r hr)

private theorem sS_mask32 {L : Launch} {g : Nat} {t : TState} :
    readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
  pcc_close [readBits, truncBits, pure, Except.pure]

private theorem sS_vote_regs :
    dstRegAt 180 = 1073 ∧ dstRegAt 205 = 7136 ∧ dstRegAt 296 = 89 ∧ dstRegAt 294 = 1079 ∧
    dstRegAt 229 = 7165 ∧ dstRegAt 192 = 7162 ∧ dstRegAt 225 = 7163 ∧ dstRegAt 298 = 1080 ∧
    dstRegAt 303 = 1752 ∧ dstRegAt 178 = 7170 ∧ dstRegAt 301 = 7167 ∧ dstRegAt 307 = 7144 ∧
    dstRegAt 306 = 7154 ∧ dstRegAt 1854 = 256 ∧ dstRegAt 1753 = 7187 ∧ dstRegAt 1785 = 7188 ∧
    dstRegAt 1856 = 1177 ∧ dstRegAt 1859 = 2285 ∧ dstRegAt 372 = 7192 ∧ dstRegAt 371 = 7179 ∧
    dstRegAt 374 = 7180 ∧ dstRegAt 1862 = 258 ∧ dstRegAt 193 = 64 := by
  decide +kernel

theorem stepAt_vote {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {l : Bool} {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.vote l, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hp19 := sS_lParam19 hp
  have hp22 := sS_lParam22 hp
  cases l with
  | false =>
    refine sAt_of_post Shard1.code_vote_0 rfl rfl ?_
    intro t e u hat hinv hf
    have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
    subst hk0
    obtain ⟨hpc, hflt, hsub, hacc, hst, hlane, hheads, hvp, h1079, hgx, htl, hpre, hsk⟩ := hat
    simp only [sS_vote_regs] at hlane hheads hvp h1079 hgx htl hpre hsk
    simp only [Site.pc, Bool.false_eq_true, ↓reduceIte] at hpc
    simp only [accOf] at hacc
    obtain ⟨b, he, hu⟩ := site_vote Shard1.code_vote_0 Shard1.code_vote_0 sS_mask32
      (by decide) hb32 hvp hf
    obtain rfl := Option.some.inj hu
    by_cases h0 : scmpi .eq .b (BitVec.setWidth 64 b) 0 = true
    · have h0n := h0
      simp only [scmpi, PTX.compare, r32, i32, pcc_arith, BitVec.toNat_ofNat, Nat.reducePow,
        Nat.reduceMod] at h0n
      refine .lands (path := Paths1.path_entry_75 ++ Paths1.path_entry_78)
        (C := code p L g w) (d' := D.mk' (.tiles false)
          { v with sc := { v.sc with bal := BitVec.setWidth 64 b, pv := i32 0 } })
        (by simp [code, succ, he, h0])
        (Step.checkCodeTable_append Paths1.path_entry_75_ok Paths1.path_entry_78_ok) ?_
      dsimp only [Lands]
      rw [sS_execPath_next_setReg hflt]
      apply Exists.intro; refine ⟨?_, ?_, ?_⟩
      · dsimp only [Paths1.path_entry_75, Paths1.path_entry_78, List.append]
        pcc_sel [hpc, hsub, hacc, hgx, h0n, hp19, hp22, pcc_arith, r32, i32, scmpi,
          BitVec.ofNat_toNat]
      · refine ⟨rfl, rfl, rfl, rfl, sS_start_over hst, ?_⟩
        simp only [SiteRegs, sS_vote_regs]
        pcc_post [hlane, hheads, h1079, htl, hsk, pcc_arith, BitVec.ofNat_toNat,
          popc, chosen, add32, r32, i32, paramW, w32, BitVec.toNat_ofNat]
      · exact .inl rfl
    · have h0' : scmpi .eq .b (BitVec.setWidth 64 b) 0 = false := by simpa using h0
      have h0n := h0'
      simp only [scmpi, PTX.compare, r32, i32, pcc_arith, BitVec.toNat_ofNat, Nat.reducePow,
        Nat.reduceMod] at h0n
      refine .lands (path := Paths1.path_entry_75 ++ Paths1.path_entry_76)
        (C := code p L g w) (d' := D.mk' (.pre false)
          { v with sc := { v.sc with bal := BitVec.setWidth 64 b } })
        (by simp [code, succ, he, h0'])
        (Step.checkCodeTable_append Paths1.path_entry_75_ok Paths1.path_entry_76_ok) ?_
      dsimp only [Lands]
      rw [sS_execPath_next_setReg hflt]
      apply Exists.intro; refine ⟨?_, ?_, ?_⟩
      · dsimp only [Paths1.path_entry_75, Paths1.path_entry_76, List.append]
        pcc_sel [hpc, hsub, hacc, hgx, h0n, pcc_arith, r32, i32, scmpi, BitVec.ofNat_toNat]
      · refine ⟨rfl, rfl, rfl, rfl, sS_start_over hst, ?_⟩
        simp only [SiteRegs, sS_vote_regs]
        pcc_post [hlane, hheads, h1079, htl, hpre, hsk, pcc_arith, BitVec.ofNat_toNat,
          popc, chosen, add32, addi, r32, i32, w32, BitVec.toNat_ofNat]
      · exact .inl rfl
  | true =>
    refine sAt_of_post Shard1.code_vote_1 rfl rfl ?_
    intro t e u hat hinv hf
    have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
    subst hk0
    obtain ⟨hpc, hflt, hsub, hacc, hst, ⟨hslot, hpar⟩, hqp, hvp, htl, hpre⟩ := hat
    simp only [sS_vote_regs] at hslot hpar hqp hvp htl hpre
    simp only [Site.pc, ↓reduceIte] at hpc
    simp only [accOf] at hacc
    obtain ⟨b, he, hu⟩ := site_vote Shard1.code_vote_1 Shard1.code_vote_1 sS_mask32
      (by decide) hb32 hvp hf
    obtain rfl := Option.some.inj hu
    by_cases h0 : scmpi .eq .b (BitVec.setWidth 64 b) 0 = true
    · have h0n := h0
      simp only [scmpi, PTX.compare, r32, i32, pcc_arith, BitVec.toNat_ofNat, Nat.reducePow,
        Nat.reduceMod] at h0n
      refine .lands (path := Paths1.path_entry_406)
        (C := code p L g w) (d' := D.mk' (.tiles true)
          { v with sc := { v.sc with bal := BitVec.setWidth 64 b, pv := i32 0 } })
        (by simp [code, succ, he, h0]) Paths1.path_entry_406_ok ?_
      dsimp only [Lands]
      rw [sS_execPath_next_setReg hflt]
      apply Exists.intro; refine ⟨?_, ?_, ?_⟩
      · dsimp only [Paths1.path_entry_406]
        pcc_sel [hpc, hsub, hacc, h0n, pcc_arith, r32, i32, scmpi, BitVec.ofNat_toNat]
      · refine ⟨rfl, rfl, rfl, rfl, sS_start_over hst, ?_⟩
        simp only [SiteRegs, RingRegs, sS_vote_regs]
        pcc_post [hslot, hpar, hqp, htl, pcc_arith, BitVec.ofNat_toNat,
          popc, r32, i32, w32, BitVec.toNat_ofNat]
      · exact .inl rfl
    · have h0' : scmpi .eq .b (BitVec.setWidth 64 b) 0 = false := by simpa using h0
      have h0n := h0'
      simp only [scmpi, PTX.compare, r32, i32, pcc_arith, BitVec.toNat_ofNat, Nat.reducePow,
        Nat.reduceMod] at h0n
      refine .lands (path := Paths1.path_entry_406 ++ Paths1.path_entry_407)
        (C := code p L g w) (d' := D.mk' (.pre true)
          { v with sc := { v.sc with bal := BitVec.setWidth 64 b } })
        (by simp [code, succ, he, h0'])
        (Step.checkCodeTable_append Paths1.path_entry_406_ok Paths1.path_entry_407_ok) ?_
      dsimp only [Lands]
      rw [sS_execPath_next_setReg hflt]
      apply Exists.intro; refine ⟨?_, ?_, ?_⟩
      · dsimp only [Paths1.path_entry_406, Paths1.path_entry_407, List.append]
        pcc_sel [hpc, hsub, hacc, h0n, pcc_arith, r32, i32, scmpi, BitVec.ofNat_toNat]
      · refine ⟨rfl, rfl, rfl, rfl, sS_start_over hst, ?_⟩
        simp only [SiteRegs, RingRegs, sS_vote_regs]
        pcc_post [hslot, hpar, hqp, htl, hpre, pcc_arith, BitVec.ofNat_toNat,
          popc, addi, r32, i32, w32, BitVec.toNat_ofNat]
      · exact .inl rfl


private theorem sS_start_w {p : Params} {L : Launch} {g w : Nat} {t : TState}
    (h : StartRegs p L g w t) : t.regs 1062 = some (b32 w) ∧ t.regs 2535 = some (b32 L.sharedBase) ∧
      t.regs 1061 = some (b32 (g % L.block)) ∧ t.regs 1072 = some (w32 (ctaW L g)) ∧
      t.regs 1663 = some (b32 16) ∧ t.regs 7502 = some (b64 p.cuQBase) ∧
      t.regs 7503 = some (b64 p.usedKBase) := by
  obtain ⟨h0, h1, h2, h3, h4, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h20, h21, -, -, -⟩ := h
  simp only [rStart_eq] at *
  exact ⟨h1, h4, h0, h2, h3, h20, h21⟩

private theorem sS_tilesT_post {p : Params} {L : Launch} {g w : Nat} {v : V} {t : TState}
    {x : BitVec 64}
    (hpc : t.pc = 1861) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hst : StartRegs p L g w t) (hslot : t.regs 7179 = some (w32 v.slot))
    (hpar : t.regs 7180 = some (w32 v.par)) (hqp : t.regs 7192 = some (w32 v.qp)) :
    Lands (code p L g w) Paths1.path_entry_408 (D.mk' (.dw 0) v)
      (PTX.next (setReg t 2287 (w32 x))) := by
  obtain ⟨hw, hsb, -⟩ := sS_start_w hst
  dsimp only [Lands]
  rw [sS_execPath_next_setReg hflt]
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · dsimp only [Paths1.path_entry_408]
    pcc_sel [hpc, hsub, hacc, hw, hsb, hslot, pcc_arith, b32, r32, i32]
  · refine ⟨rfl, rfl, rfl, rfl, sS_start_over hst, ?_⟩
    simp only [SiteRegs, RingRegs, sS_vote_regs, show mbarAddrAt 1866 = 2288 by decide +kernel]
    pcc_post [hslot, hpar, hqp, pcc_arith, emptyAt, not14, warpW, sbW, add32, addi, shl, scmpi,
      PTX.compare, r32, i32, w32, b32, BitVec.toNat_ofNat, ge_iff_le, show ¬(32 ≤ 3) by decide,
      ↓reduceIte]

private theorem sS_tilesF_regs :
    dstRegAt 290 = 7168 ∧ dstRegAt 291 = 7169 ∧ dstRegAt 379 = 7514 ∧ dstRegAt 380 = 7515 ∧
    dstRegAt 355 = 7296 ∧ dstRegAt 378 = 7297 ∧ dstRegAt 357 = 1081 ∧ dstRegAt 359 = 1082 ∧
    dstRegAt 366 = 1083 ∧ dstRegAt 370 = 1084 ∧ mbarAddrAt 1866 = 2288 := by
  decide +kernel


private theorem sS_execPath_take_ok {path : List (Nat × Instr)} {n : Nat}
    (h : checkCodeTable kernel path) : checkCodeTable kernel (path.take n) := by
  simp only [checkCodeTable, List.map_take]
  exact congrArg (List.take n) h

private theorem sS_code_of_getElem {path : List (Nat × Instr)} {i : Nat}
    (ht : checkCodeTable kernel path) (hi : i < path.length) :
    kernel.code[path[i].1]? = some path[i].2 := by
  have h := congrArg (fun l => l[i]?) ht
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some] at h
  exact Option.some.inj h

private theorem sS_post_dead_div {p : Params} {L : Launch} {g w pc d ra rb : Nat} {d0 : D}
    {e : Event} {u t1 : TState} {path : List (Nat × Instr)} {va vb : BitVec 64} {f : Fault}
    (hn : (code p L g w).next d0 e = none)
    (ht : checkCodeTable kernel path)
    (hx : execPath Assumptions.all L g path u = some t1)
    (hcode : kernel.code[pc]? =
      some ⟨none, .int ⟨.div, .int .s 32, false, [some d], [.reg ra, .reg rb]⟩⟩)
    (hpc : t1.pc = pc) (hflt : t1.fault = none) (hcore : pc < 1907)
    (ha : readBits L g t1 32 (.reg ra) = .ok va)
    (hb : readBits L g t1 32 (.reg rb) = .ok vb)
    (hd : intDiv .s 32 va vb = .error f) :
    PostS (code p L g w) d0 e u := by
  refine PostS.dead hn ⟨t1, f, run_rtg (runPath_generic ht hx), ?_⟩
  apply out_of_execInstrOutcome_ub hcode hpc
  simp only [execInstrOutcome, hflt, guardHolds, pure, Except.pure]
  have hloc : (Op.int ⟨.div, .int .s 32, false, [some d], [.reg ra, .reg rb]⟩).isLocal = true :=
    rfl
  simp only [hloc, ↓reduceIte]
  rw [execLocalA_loader (hpc ▸ hcore) rfl]
  simp [execLocal, Op.rule, IntInstr.rule, execInt, DType.intLanes?, DType.width,
    ha, hb, hd, bind, Except.bind, intResult]


private theorem sS_keep {m : List (Nat × Value)} {base : Nat → Option Value} {K : List Nat}
    (h : K.all (freshFrom (m.map Prod.fst)) = true) : ∀ r ∈ K, toRegsOver m base r = base r :=
  fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp h r hr)

private def sS_tFK : List Nat := startRegList ++ [7170, 7144, 7136, 1754, 1073, 64, 7154]
private def sS_tFK2 : List Nat := sS_tFK ++ [1756]

private theorem sS_tF_a1 {L : Launch} {g : Nat} {u : TState} {x cta r19 pv : BitVec 64}
    (hpc : u.pc = 309) (hflt : u.fault = none) (hsub : u.sub = 0) (hacc : u.acc = [])
    (hx : u.regs 1754 = some (w32 x)) (hcta : u.regs 1072 = some (w32 cta))
    (h19 : u.regs 1079 = some (w32 r19)) (hpv : u.regs 7167 = some (w32 pv)) :
    ∃ t0, execPath Assumptions.all L g (Paths1.path_entry_79.take 3) u = some t0 ∧
      t0.pc = 312 ∧ t0.fault = none ∧ t0.sub = 0 ∧ t0.acc = [] ∧
      (∀ r ∈ sS_tFK, t0.regs r = u.regs r) ∧
      t0.regs 1756 = some (w32 (sub32 cta (add32 r19 pv))) ∧
      t0.regs 1757 = some (w32 (shl x 8)) := by
  rw [execPath_over hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_79, List.take]
    pcc_sel [hpc, hsub, hacc, hcta, h19, hpv, hx, pcc_arith, r32, i32]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    · pcc_post [pcc_arith, w32, r32, i32, add32, sub32]
    · pcc_post [pcc_arith, w32, r32, i32, shl]

private theorem sS_tF_a2 {L : Launch} {g : Nat} {u : TState} {y kk : BitVec 64}
    (hpc : u.pc = 312) (hflt : u.fault = none) (hsub : u.sub = 0) (hacc : u.acc = [])
    (hy : u.regs 1757 = some (w32 y)) (hk : u.regs 7154 = some (w32 kk)) :
    ∃ t0, execPath Assumptions.all L g ((Paths1.path_entry_79.drop 3).take 8) u = some t0 ∧
      t0.pc = 320 ∧ t0.fault = none ∧ t0.sub = 0 ∧ t0.acc = [] ∧
      (∀ r ∈ sS_tFK2, t0.regs r = u.regs r) ∧
      t0.regs 91 = some (.pred (scmp .gt .s (shrs y 3) kk)) ∧
      t0.regs 92 = some (.pred (scmp .gt .s (shrs y 4) kk)) ∧
      t0.regs 93 = some (.pred (scmp .gt .s (shrs y 5) kk)) ∧
      t0.regs 94 = some (.pred (scmp .gt .s (shrs y 6) kk)) := by
  rw [execPath_over hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_79, List.take, List.drop]
    pcc_sel [hpc, hsub, hacc, hy, hk, pcc_arith, r32, i32]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    all_goals simp only [PTX.V5.Tactics.reduceToRegsOver, r32, i32, pcc_arith, scmp, shrs,
      sS_trunc32_idem, sS_toSigned32_trunc, sS_min_3_32, sS_min_4_32, sS_min_5_32, sS_min_6_32,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]

private theorem sS_tF_a3 {L : Launch} {g : Nat} {u : TState} {b1 b2 b3 b4 : Bool}
    (hpc : u.pc = 320) (hflt : u.fault = none) (hsub : u.sub = 0) (hacc : u.acc = [])
    (h91 : u.regs 91 = some (.pred b1)) (h92 : u.regs 92 = some (.pred b2))
    (h93 : u.regs 93 = some (.pred b3)) (h94 : u.regs 94 = some (.pred b4)) :
    ∃ t0, execPath Assumptions.all L g ((Paths1.path_entry_79.drop 11).take 4) u = some t0 ∧
      t0.pc = 324 ∧ t0.fault = none ∧ t0.sub = 0 ∧ t0.acc = [] ∧
      (∀ r ∈ sS_tFK2, t0.regs r = u.regs r) ∧
      t0.regs 1765 = some (w32 (sel b1 (sel b2 (sel b3 (sel b4 (i32 1) (i32 2)) (i32 4))
        (i32 8)) (i32 16))) := by
  rw [execPath_over hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_79, List.take, List.drop]
    pcc_sel [hpc, hsub, hacc, h91, h92, h93, h94, pcc_arith, r32, i32]
  · refine ⟨by simp [hpc], rfl, by simpa using hsub, by simpa using hacc, ?_, ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    · cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        simp only [PTX.V5.Tactics.reduceToRegsOver, w32, i32, sel, pcc_arith,
          Bool.false_eq_true, ↓reduceIte, Nat.reducePow,
          Nat.reduceMod]

private theorem sS_tF_st1a {p : Params} {L : Launch} {g w : Nat} {t : TState}
    {x heads cta r19 pv ch la : BitVec 64} {sk : Bool}
    (hla : t.regs 1073 = some (w32 la)) (hsk : t.regs 64 = some (.pred sk))
    (hpc : t.pc = 308) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hst : StartRegs p L g w t) (hch : t.regs 7170 = some (w32 ch))
    (hba : t.regs 7144 = some (w32 (paramW p.batch))) (hhe : t.regs 7136 = some (w32 heads))
    (hcta : t.regs 1072 = some (w32 cta)) (h19 : t.regs 1079 = some (w32 r19))
    (hpv : t.regs 7167 = some (w32 pv)) (hk : t.regs 7154 = some (w32 (paramW 800))) :
    let kk := paramW 800
    let r697 := shl x 8
    ∃ t0, execPath Assumptions.all L g (Paths1.path_entry_79.take 15)
        (PTX.next (setReg t 1754 (w32 x))) = some t0 ∧
      t0.pc = 324 ∧ t0.fault = none ∧ t0.sub = 0 ∧ t0.acc = [] ∧
      StartRegs p L g w t0 ∧ t0.regs 7170 = some (w32 ch) ∧
      t0.regs 7144 = some (w32 (paramW p.batch)) ∧ t0.regs 7136 = some (w32 heads) ∧
      t0.regs 1754 = some (w32 x) ∧ t0.regs 1756 = some (w32 (sub32 cta (add32 r19 pv))) ∧
      t0.regs 1765 = some (w32 (sel (scmp .gt .s (shrs r697 3) kk)
        (sel (scmp .gt .s (shrs r697 4) kk) (sel (scmp .gt .s (shrs r697 5) kk)
          (sel (scmp .gt .s (shrs r697 6) kk) (i32 1) (i32 2)) (i32 4)) (i32 8)) (i32 16))) ∧
      t0.regs 1073 = some (w32 la) ∧ t0.regs 64 = some (.pred sk) := by
  intro kk r697
  let u := PTX.next (setReg t 1754 (w32 x))
  have hu : ∀ r, r ≠ 1754 → u.regs r = t.regs r := fun r hr => by
    simp [u, PTX.next, setReg, hr]
  obtain ⟨t1, hx1, hpc1, hf1, hs1, ha1, hk1, h1756, h1757⟩ :=
    sS_tF_a1 (L := L) (g := g) (u := u) (x := x) (by simp [u, PTX.next, setReg, hpc])
      (by simp [u, PTX.next, setReg, hflt]) (by simp [u, PTX.next, setReg, hsub])
      (by simp [u, PTX.next, setReg, hacc]) (by simp [u, PTX.next, setReg])
      ((hu _ (by decide)).trans hcta) ((hu _ (by decide)).trans h19)
      ((hu _ (by decide)).trans hpv)
  obtain ⟨t2, hx2, hpc2, hf2, hs2, ha2, hk2, h91, h92, h93, h94⟩ :=
    sS_tF_a2 (L := L) (g := g) hpc1 hf1 hs1 ha1 h1757
      ((hk1 _ (by decide)).trans ((hu _ (by decide)).trans hk))
  obtain ⟨t3, hx3, hpc3, hf3, hs3, ha3, hk3, h1765⟩ :=
    sS_tF_a3 (L := L) (g := g) hpc2 hf2 hs2 ha2 h91 h92 h93 h94
  have F : ∀ r ∈ sS_tFK, t3.regs r = u.regs r := fun r hr =>
    (hk3 r (List.mem_append_left _ hr)).trans ((hk2 r (List.mem_append_left _ hr)).trans
      (hk1 r hr))
  refine ⟨t3, ?_, hpc3, hf3, hs3, ha3, startRegs_frame hst (fun r hr =>
    (F r (List.mem_append_left _ hr)).trans (hu r (by revert r; decide))),
    (F _ (by decide)).trans ((hu _ (by decide)).trans hch),
    (F _ (by decide)).trans ((hu _ (by decide)).trans hba),
    (F _ (by decide)).trans ((hu _ (by decide)).trans hhe),
    (F _ (by decide)).trans (by simp [u, PTX.next, setReg]),
    (hk3 _ (by decide)).trans ((hk2 _ (by decide)).trans h1756), h1765,
    (F _ (by decide)).trans ((hu _ (by decide)).trans hla),
    (F _ (by decide)).trans ((hu _ (by decide)).trans hsk)⟩
  have hsp : Paths1.path_entry_79.take 15 = Paths1.path_entry_79.take 3 ++
      (Paths1.path_entry_79.drop 3).take 8 ++ (Paths1.path_entry_79.drop 11).take 4 := by rfl
  rw [hsp, execPath_append, execPath_append, hx1, Option.bind_some, hx2, Option.bind_some, hx3]

private theorem sS_tF_st1b {p : Params} {L : Launch} {g w : Nat} {t0 : TState}
    {x heads ch a r705 la : BitVec 64} {sk : Bool}
    (hpc0 : t0.pc = 324) (hflt0 : t0.fault = none) (hsub0 : t0.sub = 0) (hacc0 : t0.acc = [])
    (hst0 : StartRegs p L g w t0) (hch0 : t0.regs 7170 = some (w32 ch))
    (hba0 : t0.regs 7144 = some (w32 (paramW p.batch)))
    (hhe0 : t0.regs 7136 = some (w32 heads)) (hx_0 : t0.regs 1754 = some (w32 x))
    (h56_0 : t0.regs 1756 = some (w32 a)) (h65_0 : t0.regs 1765 = some (w32 r705))
    (hla0 : t0.regs 1073 = some (w32 la)) (hsk0 : t0.regs 64 = some (.pred sk)) :
    ∃ t1, execPath Assumptions.all L g ((Paths1.path_entry_79.drop 15).take 2) t0 = some t1 ∧
      t1.pc = 326 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      StartRegs p L g w t1 ∧ t1.regs 7170 = some (w32 ch) ∧
      t1.regs 7144 = some (w32 (paramW p.batch)) ∧ t1.regs 7136 = some (w32 heads) ∧
      t1.regs 1754 = some (w32 x) ∧ t1.regs 1756 = some (w32 a) ∧
      t1.regs 1766 = some (w32 (min32 r705 heads)) ∧
      t1.regs 1767 = some (w32 (mul32 (min32 r705 heads) x)) ∧
      t1.regs 1073 = some (w32 la) ∧ t1.regs 64 = some (.pred sk) := by
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_79, List.drop, List.take]
    pcc_sel [hpc0, hflt0, hsub0, hacc0, hhe0, hx_0, h65_0, pcc_arith, r32, i32]
  · refine ⟨rfl, rfl, rfl, rfl, sS_start_over hst0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · pcc_post [hch0]
    · pcc_post [hba0]
    · pcc_post [hhe0]
    · pcc_post [hx_0]
    · pcc_post [h56_0]
    · simp only [PTX.V5.Tactics.reduceToRegsOver,
        w32, r32, pcc_arith, min32, sS_min_beq_max, sS_trunc32_ite,
        sS_trunc32_idem, sS_toSigned32_trunc,
        Bool.false_eq_true, ↓reduceIte]
    · simp only [PTX.V5.Tactics.reduceToRegsOver,
        w32, r32, pcc_arith, min32, mul32, sS_min_beq_max,
        sS_trunc32_ite, sS_trunc32_idem,
        sS_toSigned32_trunc,
        Bool.false_eq_true, ↓reduceIte]
    · pcc_post [hla0]
    · pcc_post [hsk0]

private theorem sS_tF_st1 {p : Params} {L : Launch} {g w : Nat} {t : TState}
    {x heads cta r19 pv ch A B C la : BitVec 64} {sk : Bool}
    (hla : t.regs 1073 = some (w32 la)) (hsk : t.regs 64 = some (.pred sk))
    (hA : A = sub32 cta (add32 r19 pv))
    (hC : C = min32 (sel (scmp .gt .s (shrs (shl x 8) 3) (paramW 800))
      (sel (scmp .gt .s (shrs (shl x 8) 4) (paramW 800))
        (sel (scmp .gt .s (shrs (shl x 8) 5) (paramW 800))
          (sel (scmp .gt .s (shrs (shl x 8) 6) (paramW 800)) (i32 1) (i32 2))
        (i32 4)) (i32 8)) (i32 16)) heads)
    (hB : B = mul32 C x)
    (hpc : t.pc = 308) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hst : StartRegs p L g w t) (hch : t.regs 7170 = some (w32 ch))
    (hba : t.regs 7144 = some (w32 (paramW p.batch))) (hhe : t.regs 7136 = some (w32 heads))
    (hcta : t.regs 1072 = some (w32 cta)) (h19 : t.regs 1079 = some (w32 r19))
    (hpv : t.regs 7167 = some (w32 pv)) (hk : t.regs 7154 = some (w32 (paramW 800))) :
    ∃ t1, execPath Assumptions.all L g (Paths1.path_entry_79.take 17)
        (PTX.next (setReg t 1754 (w32 x))) = some t1 ∧
      t1.pc = 326 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      StartRegs p L g w t1 ∧ t1.regs 7170 = some (w32 ch) ∧
      t1.regs 7144 = some (w32 (paramW p.batch)) ∧ t1.regs 7136 = some (w32 heads) ∧
      t1.regs 1754 = some (w32 x) ∧ t1.regs 1756 = some (w32 A) ∧
      t1.regs 1766 = some (w32 C) ∧ t1.regs 1767 = some (w32 B) ∧
      t1.regs 1073 = some (w32 la) ∧ t1.regs 64 = some (.pred sk) := by
  subst hA hB hC
  obtain ⟨t0, hx0, hpc0, hflt0, hsub0, hacc0, hst0, hch0, hba0, hhe0, hx_0, h56_0,
    h65_0, hla0, hsk0⟩ := sS_tF_st1a (x := x) hla hsk hpc hflt hsub hacc hst hch hba hhe hcta
      h19 hpv hk
  obtain ⟨t1, hx1b, hrest⟩ := sS_tF_st1b hpc0 hflt0 hsub0 hacc0 hst0 hch0 hba0 hhe0 hx_0 h56_0
    h65_0 hla0 hsk0
  refine ⟨t1, ?_, hrest⟩
  have hsp : Paths1.path_entry_79.take 17 =
      Paths1.path_entry_79.take 15 ++ (Paths1.path_entry_79.drop 15).take 2 := by rfl
  rw [hsp, execPath_append, hx0, Option.bind_some, hx1b]

private theorem sS_tF_st2 {p : Params} {L : Launch} {g w : Nat} {t1 : TState}
    {x heads ch a b c N2 R D2 la : BitVec 64} {sk : Bool}
    (hN2 : N2 = sub32 a (mul32 (fdiv a b) b)) (hR : R = mul32 (fdiv a b) c)
    (hD2 : D2 = sel (scmp .gt .s (add32 R c) heads) (sub32 heads R) c)
    (hpc1 : t1.pc = 326) (hflt1 : t1.fault = none) (hsub1 : t1.sub = 0) (hacc1 : t1.acc = [])
    (hst1 : StartRegs p L g w t1) (hch1 : t1.regs 7170 = some (w32 ch))
    (hba1 : t1.regs 7144 = some (w32 (paramW p.batch))) (hhe1 : t1.regs 7136 = some (w32 heads))
    (hx_1 : t1.regs 1754 = some (w32 x)) (h56_1 : t1.regs 1756 = some (w32 a))
    (h66_1 : t1.regs 1766 = some (w32 c)) (h67_1 : t1.regs 1767 = some (w32 b))
    (hla1 : t1.regs 1073 = some (w32 la)) (hsk1 : t1.regs 64 = some (.pred sk)) :
    ∃ t2, execPath Assumptions.all L g ((Paths1.path_entry_79.drop 18).take 14)
          (PTX.next (setReg t1 1768 (w32 (sdiv a b)))) = some t2 ∧
        t2.pc = 341 ∧ t2.fault = none ∧ t2.sub = 0 ∧ t2.acc = [] ∧
        StartRegs p L g w t2 ∧ t2.regs 7170 = some (w32 ch) ∧
        t2.regs 7144 = some (w32 (paramW p.batch)) ∧
        t2.regs 1754 = some (w32 x) ∧ t2.regs 1774 = some (w32 N2) ∧
        t2.regs 1775 = some (w32 R) ∧ t2.regs 1778 = some (w32 D2) ∧
        t2.regs 1073 = some (w32 la) ∧ t2.regs 64 = some (.pred sk) := by
  subst hN2 hR hD2
  let r712 := fdiv a b
  let r714 := sub32 a (mul32 r712 b)
  let r715 := mul32 r712 c
  let r718 := sel (scmp .gt .s (add32 r715 c) heads) (sub32 heads r715) c
  rw [sS_execPath_next_setReg hflt1]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_79, List.drop, List.take]
    pcc_sel [hpc1, hsub1, hacc1, hhe1, h56_1, h66_1, h67_1, pcc_arith, r32, i32]
  · refine ⟨rfl, rfl, rfl, rfl, sS_start_over hst1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · pcc_post [hch1]
    · pcc_post [hba1]
    · pcc_post [hx_1]
    · simp only [PTX.V5.Tactics.reduceToRegsOver, fdiv, w32,
        r32, i32, pcc_arith, scmp, scmpi, sel, mul32, add32, sub32, xor32,
        sS_trunc32_ite, sS_trunc32_idem, sS_toSigned32_trunc, sS_natCast_ne,
        Nat.reducePow, Nat.reduceMod]
    · simp only [PTX.V5.Tactics.reduceToRegsOver, fdiv, w32,
        r32, i32, pcc_arith, scmp, scmpi, sel, mul32, add32, xor32,
        sS_trunc32_ite, sS_trunc32_idem, sS_toSigned32_trunc, sS_natCast_ne,
        Nat.reducePow, Nat.reduceMod]
    · simp only [PTX.V5.Tactics.reduceToRegsOver,
        fdiv, w32, r32, i32, pcc_arith, scmp, scmpi, sel, mul32, add32, sub32,
        xor32, sS_trunc32_ite, sS_trunc32_idem, sS_toSigned32_trunc, sS_natCast_ne,
        Nat.reducePow, Nat.reduceMod]
    · pcc_post [hla1]
    · pcc_post [hsk1]


private theorem sS_tF_mid {p : Params} {L : Launch} {g w : Nat} {t2 : TState}
    {x v714 v715 v718 ch : BitVec 64}
    (hpc2 : t2.pc = 341) (hflt2 : t2.fault = none) (hsub2 : t2.sub = 0) (hacc2 : t2.acc = [])
    (hst2 : StartRegs p L g w t2)
    (hch2 : t2.regs 7170 = some (w32 ch))
    (hba2 : t2.regs 7144 = some (w32 (paramW p.batch)))
    (hx_2 : t2.regs 1754 = some (w32 x))
    (h74_2 : t2.regs 1774 = some (w32 v714)) (h75_2 : t2.regs 1775 = some (w32 v715))
    (h78_2 : t2.regs 1778 = some (w32 v718)) :
    ∃ t3, execPath Assumptions.all L g (Paths1.path_entry_79.drop 33 ++
        Paths1.path_entry_80.take 20) (PTX.next (setReg t2 1779 (w32 (sdiv v714 v718)))) =
        some t3 ∧ t3.pc = 375 ∧ t3.fault = none ∧ t3.sub = 0 ∧ t3.acc = [] ∧
      StartRegs p L g w t3 ∧ (∀ r ∈ [7170, 1073, 64], t3.regs r = t2.regs r) ∧
      t3.regs 7168 = some (w32 (add32 x (not32 (fdiv v714 v718)))) ∧
      t3.regs 7169 = some (w32 (sub32 (add32 v714 v715) (mul32 (fdiv v714 v718) v718))) ∧
      t3.regs 102 = some (.pred (!scmp .lt .s ch (paramW p.batch))) ∧
      t3.regs 7296 = some (b64 16) ∧
      t3.regs 1081 = some (w32 (andi (shru (tidW L g) 3) 7)) ∧
      t3.regs 1082 = some (w32 (andi (shl (tidW L g) 3) 56)) ∧
      t3.regs 1083 = some (w32 (swz (addi (rowBase L g) 68608))) ∧
      t3.regs 1084 = some (w32 (swz (addi (rowBase L g) 69632))) ∧
      t3.regs 7179 = some (w32 (i32 0)) ∧ t3.regs 7192 = some (w32 (i32 1)) ∧
      t3.regs 7180 = some (w32 (i32 1)) := by
  obtain ⟨-, hsb, htid, -, h16, -⟩ := sS_start_w hst2
  rw [sS_execPath_next_setReg hflt2]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_79, Paths1.path_entry_80, List.drop, List.take, List.append]
    pcc_sel [hpc2, hsub2, hacc2, hsb, htid, h16, hch2, hba2, hx_2, h74_2, h75_2, h78_2,
      pcc_arith, b64, b32, r32, i32]
  · refine ⟨rfl, rfl, rfl, rfl, sS_start_over hst2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    · simp only [PTX.V5.Tactics.reduceToRegsOver, fdiv, w32, r32, i32, pcc_arith, scmp, scmpi,
        sel, mul32, add32, not32, xor32, sS_trunc32_ite, sS_trunc32_idem,
        sS_toSigned32_trunc, sS_natCast_ne, Nat.reducePow, Nat.reduceMod]
    · simp only [PTX.V5.Tactics.reduceToRegsOver, fdiv, w32, r32, i32, pcc_arith, scmp, scmpi,
        sel, mul32, add32, sub32, xor32, sS_trunc32_ite, sS_trunc32_idem,
        sS_toSigned32_trunc, sS_natCast_ne, Nat.reducePow, Nat.reduceMod]
    · simp [scmp, PTX.compare, paramW, r32, truncBits]
      exact decide_eq_decide.mpr Iff.rfl
    · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
    · simp only [PTX.V5.Tactics.reduceToRegsOver, andi, shru, tidW, r32,
        i32, w32, pcc_arith, show ¬(32 ≤ 3) by decide, ↓reduceIte,
        Nat.reducePow, Nat.reduceMod, BitVec.toNat_ofNat]
    · simp only [PTX.V5.Tactics.reduceToRegsOver, andi, shl, tidW, r32,
        i32, w32, pcc_arith, show ¬(32 ≤ 3) by decide, ↓reduceIte,
        Nat.reducePow, Nat.reduceMod, BitVec.toNat_ofNat, Nat.mod_mod]
    · simp only [PTX.V5.Tactics.reduceToRegsOver, andi, shru, shl, tidW, swz, rowBase, sbW,
        xor32, addi, add32, r32, i32, w32, pcc_arith, show ¬(32 ≤ 3) by decide,
        show ¬(32 ≤ 4) by decide, ↓reduceIte, Nat.reducePow, Nat.reduceMod, BitVec.toNat_ofNat,
        Nat.mod_mod]
    · simp only [PTX.V5.Tactics.reduceToRegsOver, andi, shru, shl, tidW, swz, rowBase, sbW,
        xor32, addi, add32, r32, i32, w32, pcc_arith, show ¬(32 ≤ 3) by decide,
        show ¬(32 ≤ 4) by decide, ↓reduceIte, Nat.reducePow, Nat.reduceMod, BitVec.toNat_ofNat,
        Nat.mod_mod]
    · pcc_post [w32, i32]
    · pcc_post [w32, i32]
    · pcc_post [w32, i32]

private theorem sS_tF_split (P : List (Nat × Instr)) : Paths1.path_entry_79.drop 33 ++
    Paths1.path_entry_80 ++ P = (Paths1.path_entry_79.drop 33 ++ Paths1.path_entry_80.take 20) ++
    (Paths1.path_entry_80.drop 20 ++ P) := by
  simp only [List.append_assoc]
  rw [← List.append_assoc (List.take 20 _), List.take_append_drop]

private theorem sS_tilesF_lt {p : Params} {L : Launch} {g w : Nat}
    {c1 : SchedD} {v : V} {t2 : TState} {x v714 v715 v718 : BitVec 64}
    (hpc2 : t2.pc = 341) (hflt2 : t2.fault = none) (hsub2 : t2.sub = 0) (hacc2 : t2.acc = [])
    (hst2 : StartRegs p L g w t2)
    (hch2 : t2.regs 7170 = some (w32 (chosen c1)))
    (hba2 : t2.regs 7144 = some (w32 (paramW p.batch)))
    (hx_2 : t2.regs 1754 = some (w32 x))
    (h74_2 : t2.regs 1774 = some (w32 v714)) (h75_2 : t2.regs 1775 = some (w32 v715))
    (h78_2 : t2.regs 1778 = some (w32 v718))
    (hla2 : t2.regs 1073 = some (w32 (laneW L g)))
    (hsk2 : t2.regs 64 = some (.pred (skipFirst p L g)))
    (hlt : scmp .lt .s (chosen c1) (paramW p.batch) = true)
    (hcRow : (coords p L g c1).row = add32 x (not32 (fdiv v714 v718)))
    (hcHead : (coords p L g c1).head = sub32 (add32 v714 v715) (mul32 (fdiv v714 v718) v718)) :
    Lands (code p L g w) (Paths1.path_entry_79.drop 33 ++ Paths1.path_entry_80 ++
      Paths1.path_entry_81) (D.mk' .q0 (drain0 { v with sc := c1, co := coords p L g c1 }))
      (PTX.next (setReg t2 1779 (w32 (sdiv v714 v718)))) := by
  obtain ⟨t3, hx3, hpc3, hf3, hs3, ha3, hst3, hk3, hrow, hhead, h102, h16, h1081, h1082, h1083,
    h1084, -, -, -⟩ := sS_tF_mid hpc2 hflt2 hsub2 hacc2 hst2 hch2 hba2 hx_2 h74_2 h75_2 h78_2
  have hch3 := (hk3 7170 (by decide)).trans hch2
  have hla3 := (hk3 1073 (by decide)).trans hla2
  have hsk3 := (hk3 64 (by decide)).trans hsk2
  rw [hlt] at h102
  obtain ⟨-, -, -, -, -, hcuq, -⟩ := sS_start_w hst3
  dsimp only [Lands]
  rw [sS_tF_split, execPath_append, hx3, Option.bind_some, execPath_over hf3]
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · dsimp only [Paths1.path_entry_80, Paths1.path_entry_81, List.drop]
    simp only [List.cons_append, List.nil_append]
    pcc_sel [hpc3, hs3, ha3, hcuq, hch3, h16, h102, pcc_arith, b64, b32, r32, i32]
  · refine ⟨rfl, rfl, rfl, rfl, sS_start_over hst3, ?_⟩
    simp only [SiteRegs, sS_tilesF_regs, sS_vote_regs, show dstRegAt 376 = 1798 by decide +kernel,
      show dstRegAt 377 = 103 by decide +kernel]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (try simp only [PTX.V5.Tactics.reduceToRegsOver])
    · rw [hcRow]; exact hrow
    · rw [hcHead]; exact hhead
    · exact hch3
    · simp only [wideS, chosen, popc, add32, r32, i32, pcc_arith, Nat.reducePow, Nat.reduceMul,
        Nat.reduceMod, sS_trunc32_idem, Core.truncBits_64]
    · simp only [addrS, chosen, popc, add32, r32, i32, pcc_arith, Nat.reducePow, Nat.reduceMul,
        Nat.reduceMod, sS_trunc32_idem, Core.truncBits_64]
    · exact h16
    · simp only [MemExt.extendBits, chosen, popc, add32, r32, pcc_arith, Nat.reducePow,
        sS_trunc32_idem]
    · exact h1081
    · exact h1082
    · exact h1083
    · exact h1084
    · exact hla3
    · exact hsk3
    · pcc_post [b32, b64]
    · decide

private theorem sS_tilesF_ge {p : Params} {L : Launch} {g w : Nat}
    {c1 : SchedD} {v : V} {t2 : TState} {x v714 v715 v718 : BitVec 64}
    (hpc2 : t2.pc = 341) (hflt2 : t2.fault = none) (hsub2 : t2.sub = 0) (hacc2 : t2.acc = [])
    (hst2 : StartRegs p L g w t2)
    (hch2 : t2.regs 7170 = some (w32 (chosen c1)))
    (hba2 : t2.regs 7144 = some (w32 (paramW p.batch)))
    (hx_2 : t2.regs 1754 = some (w32 x))
    (h74_2 : t2.regs 1774 = some (w32 v714)) (h75_2 : t2.regs 1775 = some (w32 v715))
    (h78_2 : t2.regs 1778 = some (w32 v718))
    (hlt : scmp .lt .s (chosen c1) (paramW p.batch) = false) :
    Lands (code p L g w) (Paths1.path_entry_79.drop 33 ++ Paths1.path_entry_80 ++
      Paths1.path_entry_408) (D.mk' (.dw 0) (drain0 { v with sc := c1, co := coords p L g c1 }))
      (PTX.next (setReg t2 1779 (w32 (sdiv v714 v718)))) := by
  obtain ⟨t3, hx3, hpc3, hf3, hs3, ha3, hst3, -, -, -, h102, -, -, -, -, -, h7179, h7192,
    h7180⟩ := sS_tF_mid hpc2 hflt2 hsub2 hacc2 hst2 hch2 hba2 hx_2 h74_2 h75_2 h78_2
  rw [hlt] at h102
  obtain ⟨hw, hsb, -⟩ := sS_start_w hst3
  dsimp only [Lands]
  rw [sS_tF_split, execPath_append, hx3, Option.bind_some, execPath_over hf3]
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · dsimp only [Paths1.path_entry_80, Paths1.path_entry_408, List.drop]
    simp only [List.cons_append, List.nil_append]
    pcc_sel [hpc3, hs3, ha3, hw, hsb, h102, h7179, pcc_arith, b64, b32, r32, i32]
  · refine ⟨rfl, rfl, rfl, rfl, sS_start_over hst3, ?_⟩
    simp only [SiteRegs, RingRegs, sS_tilesF_regs, sS_vote_regs]
    pcc_post [h7179, h7192, h7180, pcc_arith, emptyAt, not14, warpW, sbW, add32, addi, shl,
      scmpi, PTX.compare, r32, i32, w32, b32, BitVec.toNat_ofNat, ge_iff_le,
      show ¬(32 ≤ 3) by decide, ↓reduceIte]

private theorem sS_tF_next {p : Params} {L : Launch} {g w : Nat} {v : V} {e : Event} {a : Value}
    {bb cc : Nat} {x : BitVec 64} {ok : Bool}
    (he : e = ⟨Shard1.pc_shfl_18, .shfl .idx a bb cc (.bits 32 x) ok⟩) :
    (code p L g w).next ⟨.tiles false, v, 0⟩ e =
      (afterTiles p L g ⟨.tiles false, v, 0⟩ x).map some := by
  subst he; rfl

private theorem sS_tF_after {p : Params} {L : Launch} {g : Nat} {v : V} {x : BitVec 64}
    {c1 : SchedD}
    (hc1 : c1 = { v.sc with nt := x }) :
    afterTiles p L g ⟨.tiles false, v, 0⟩ x =
       if divOk (coords p L g c1).n1 (coords p L g c1).d1 then
         if divOk (coords p L g c1).n2 (coords p L g c1).d2 then
           some (D.ite (scmp .lt .s (chosen c1) (paramW p.batch))
             (D.mk' .q0 (drain0 { v with sc := c1, co := coords p L g c1 }))
             (D.mk' (.dw 0) (drain0 { v with sc := c1, co := coords p L g c1 })))
         else none
       else none := by
  subst hc1; rfl

private theorem sS_tilesF {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.tiles false, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  refine sAt_of_post Shard1.code_shfl_18 rfl rfl ?_
  intro t e u hat hinv hf
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  obtain ⟨hpc, hflt, hsub, hacc, hst, hlane, hheads, h1079, htl, hpop, hch, hpv, hba, hk800,
    hsk⟩ := hat
  simp only [sS_vote_regs] at hlane hheads h1079 htl hpop hch hpv hba hk800 hsk
  simp only [Site.pc, Bool.false_eq_true, ↓reduceIte] at hpc
  simp only [accOf] at hacc
  obtain ⟨-, -, -, hcta, -⟩ := sS_start_w hst
  have hva : readValue L g t 32 (.reg 7162) = .ok (w32 v.sc.tl) := by
    simp [readValue, readReg, htl, pure, Except.pure]
  have hvb : readBits L g t 32 (.reg 1080) = .ok (truncBits 32 (popc v.sc.bal)) := by
    simp [readBits, readReg, hpop, w32, bind, Except.bind, pure, Except.pure]
  obtain ⟨recv, ok, he, hu⟩ := site_shfl_idx (p := none) Shard1.code_shfl_18
    Shard1.code_shfl_18 sS_mask32 (by decide) hb32 hva rfl hvb
    (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hn := sS_tF_next (p := p) (L := L) (g := g) (w := w) (v := v) he
      obtain ⟨c1, hc1⟩ : ∃ c1 : SchedD, c1 = { v.sc with nt := x } := ⟨_, rfl⟩
      rw [sS_tF_after hc1] at hn
      obtain ⟨C, hC⟩ : ∃ C, C = min32 (sel (scmp .gt .s (shrs (shl x 8) 3) (paramW 800))
          (sel (scmp .gt .s (shrs (shl x 8) 4) (paramW 800))
            (sel (scmp .gt .s (shrs (shl x 8) 5) (paramW 800))
              (sel (scmp .gt .s (shrs (shl x 8) 6) (paramW 800)) (i32 1) (i32 2))
            (i32 4)) (i32 8)) (i32 16)) (headsW p) := ⟨_, rfl⟩
      have hR : ∃ R, R = mul32 (fdiv (coords p L g c1).n1 (coords p L g c1).d1) C :=
        ⟨_, rfl⟩
      obtain ⟨R, hR⟩ := hR
      obtain ⟨t1, hx1, hpc1, hflt1, hsub1, hacc1, hst1, hch1, hba1, hhe1, hx_1, h56_1, h66_1,
        h67_1, hla1, hsk1⟩ := sS_tF_st1 hlane hsk (x := x) (A := (coords p L g c1).n1)
          (B := (coords p L g c1).d1)
          (C := C) (by rw [hc1]; rfl) hC (by rw [hc1, hC]; rfl) hpc hflt (by simpa using hsub)
          hacc hst hch hba hheads hcta h1079 hpv hk800
      have hch' : chosen c1 = chosen v.sc := by rw [hc1]
      have ha1 : readBits L g t1 32 (.reg 1756) = .ok (r32 (coords p L g c1).n1) := by
        simp [readBits, readReg, h56_1, w32, r32, bind, Except.bind, pure, Except.pure]
      have hb1' : readBits L g t1 32 (.reg 1767) = .ok (r32 (coords p L g c1).d1) := by
        simp [readBits, readReg, h67_1, w32, r32, bind, Except.bind, pure, Except.pure]
      cases hd1 : divOk (coords p L g c1).n1
          (coords p L g c1).d1 with
      | false =>
        obtain ⟨f1, hf1⟩ := sS_intDiv_of_divOk_false hd1
        rw [hd1] at hn
        exact sS_post_dead_div hn
          (sS_execPath_take_ok Paths1.path_entry_79_ok) hx1
          (sS_code_of_getElem Paths1.path_entry_79_ok (i := 17) (by decide))
          hpc1 hflt1 (by decide) ha1 hb1' hf1
      | true =>
        obtain ⟨q1, hq1, hq1'⟩ := sS_intDiv_of_divOk_true hd1
        rw [hd1] at hn
        have hdiv1 : execPath Assumptions.all L g [Paths1.path_entry_79[17]] t1 =
            some (PTX.next (setReg t1 1768
              (w32 (sdiv (coords p L g c1).n1
                (coords p L g c1).d1)))) := by
          have h17 : Paths1.path_entry_79[17] =
              (326, ⟨none, .int ⟨.div, .int .s 32, false, [some 1768],
                [.reg 1756, .reg 1767]⟩⟩) := rfl
          rw [h17, execPath_core_eq (by decide)]
          simp only [execPath, hpc1, ↓reduceIte]
          rw [sS_execInstr_div_s32_ok hflt1 rfl ha1 hb1' hq1, hq1']
          rfl
        obtain ⟨t2, hx2, hpc2, hflt2, hsub2, hacc2, hst2, hch2, hba2, hx_2, h74_2, h75_2,
          h78_2, hla2, hsk2⟩ := sS_tF_st2 (N2 := (coords p L g c1).n2)
            (D2 := (coords p L g c1).d2) (R := R)
            (by rw [hc1]; rfl) hR (by rw [hR, hC, hc1]; rfl) hpc1 hflt1 hsub1 hacc1 hst1 hch1
            hba1 hhe1 hx_1 h56_1 h66_1 h67_1 hla1 hsk1
        have hx12 : execPath Assumptions.all L g (Paths1.path_entry_79.take 32)
            (PTX.next (setReg t 1754 (w32 x))) = some t2 := by
          have hsp : Paths1.path_entry_79.take 32 =
              Paths1.path_entry_79.take 17 ++ [Paths1.path_entry_79[17]] ++
              (Paths1.path_entry_79.drop 18).take 14 := by rfl
          rw [hsp, execPath_append, execPath_append, hx1, Option.bind_some, hdiv1,
            Option.bind_some]
          exact hx2
        have ha2 : readBits L g t2 32 (.reg 1774) =
            .ok (r32 (coords p L g c1).n2) := by
          simp [readBits, readReg, h74_2, w32, r32, bind, Except.bind, pure, Except.pure]
        have hb2' : readBits L g t2 32 (.reg 1778) =
            .ok (r32 (coords p L g c1).d2) := by
          simp [readBits, readReg, h78_2, w32, r32, bind, Except.bind, pure, Except.pure]
        cases hd2 : divOk (coords p L g c1).n2
            (coords p L g c1).d2 with
        | false =>
          obtain ⟨f2, hf2⟩ := sS_intDiv_of_divOk_false hd2
          rw [hd2] at hn
          exact sS_post_dead_div hn
            (sS_execPath_take_ok Paths1.path_entry_79_ok) hx12
            (sS_code_of_getElem Paths1.path_entry_79_ok (i := 32) (by decide))
            hpc2 hflt2 (by decide) ha2 hb2' hf2
        | true =>
          obtain ⟨q2, hq2, hq2'⟩ := sS_intDiv_of_divOk_true hd2
          rw [hd2] at hn
          have hdiv2 : execPath Assumptions.all L g [Paths1.path_entry_79[32]] t2 =
              some (PTX.next (setReg t2 1779
                (w32 (sdiv (coords p L g c1).n2
                  (coords p L g c1).d2)))) := by
            have h32 : Paths1.path_entry_79[32] =
                (341, ⟨none, .int ⟨.div, .int .s 32, false, [some 1779],
                  [.reg 1774, .reg 1778]⟩⟩) := rfl
            rw [h32, execPath_core_eq (by decide)]
            simp only [execPath, hpc2, ↓reduceIte]
            rw [sS_execInstr_div_s32_ok hflt2 rfl ha2 hb2' hq2, hq2']
            rfl
          have hsplit : Paths1.path_entry_79 =
              Paths1.path_entry_79.take 32 ++ [Paths1.path_entry_79[32]] ++
              Paths1.path_entry_79.drop 33 := by rfl
          by_cases hlt : scmp .lt .s (chosen c1) (paramW p.batch) = true
          · rw [hlt] at hn
            refine .lands (path := Paths1.path_entry_79 ++ Paths1.path_entry_80 ++
                Paths1.path_entry_81) hn
              (Step.checkCodeTable_append
                (Step.checkCodeTable_append Paths1.path_entry_79_ok Paths1.path_entry_80_ok)
                Paths1.path_entry_81_ok) ?_
            obtain ⟨t3, hx3, hat3, hinv3⟩ :=
              sS_tilesF_lt (v := v) hpc2 hflt2 hsub2 hacc2 hst2 (hch' ▸ hch2) hba2 hx_2
                h74_2 h75_2 h78_2 hla2 hsk2 hlt (by rw [hc1]; rfl) (by rw [hR, hC, hc1]; rfl)
            refine ⟨t3, ?_, hat3, hinv3⟩
            rw [hsplit, List.append_assoc, List.append_assoc, List.append_assoc,
              execPath_append, hx12, Option.bind_some, execPath_append, hdiv2, Option.bind_some]
            simpa [List.append_assoc] using hx3
          · have hlt' : scmp .lt .s (chosen c1) (paramW p.batch) = false :=
              Bool.eq_false_iff.mpr hlt
            rw [hlt'] at hn
            refine .lands (path := Paths1.path_entry_79 ++ Paths1.path_entry_80 ++
                Paths1.path_entry_408) hn
              (Step.checkCodeTable_append
                (Step.checkCodeTable_append Paths1.path_entry_79_ok Paths1.path_entry_80_ok)
                Paths1.path_entry_408_ok) ?_
            obtain ⟨t3, hx3, hat3, hinv3⟩ :=
              sS_tilesF_ge (v := v) hpc2 hflt2 hsub2 hacc2 hst2 (hch' ▸ hch2) hba2 hx_2
                h74_2 h75_2 h78_2 hlt'
            refine ⟨t3, ?_, hat3, hinv3⟩
            rw [hsplit, List.append_assoc, List.append_assoc, List.append_assoc,
              execPath_append, hx12, Option.bind_some, execPath_append, hdiv2, Option.bind_some]
            simpa [List.append_assoc] using hx3
    · exact .stop (by simp [code, succ, he, hbw])
  | _ => exact .stop (by simp [code, succ, he])


theorem stepAt_tiles {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {l : Bool} {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.tiles l, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hp19 := sS_lParam19 hp
  cases l with
  | true =>
    refine sAt_of_post Shard1.code_shfl_226 rfl rfl ?_
    intro t e u hat hinv hf
    have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
    subst hk0
    obtain ⟨hpc, hflt, hsub, hacc, hst, ⟨hslot, hpar⟩, hqp, htl, hpop⟩ := hat
    simp only [sS_vote_regs] at hslot hpar hqp htl hpop
    simp only [accOf] at hacc
    have hva : readValue L g t 32 (.reg 7187) = .ok (w32 v.sc.tl) := by
      simp [readValue, readReg, htl, pure, Except.pure]
    have hvb : readBits L g t 32 (.reg 1177) = .ok (truncBits 32 (popc v.sc.bal)) := by
      simp [readBits, readReg, hpop, w32, bind, Except.bind, pure, Except.pure]
    obtain ⟨recv, ok, he, hu⟩ := site_shfl_idx (p := none) Shard1.code_shfl_226
      Shard1.code_shfl_226 sS_mask32 (by decide) hb32 hva rfl hvb
      (readBits_imm (n := 31) (by decide)) hf
    obtain rfl := Option.some.inj hu
    cases recv with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        exact .lands (C := code p L g w) (d' := D.mk' (.dw 0) v)
          (by simp [code, succ, he]) Paths1.path_entry_408_ok
          (sS_tilesT_post (by simpa [Site.pc] using hpc) hflt (by simpa using hsub) hacc hst
            hslot hpar hqp)
      · exact .stop (by simp [code, succ, he, hbw])
    | _ => exact .stop (by simp [code, succ, he])
  | false => exact sS_tilesF hp


theorem stepAt_pre {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {l : Bool} {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.pre l, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hp19 := sS_lParam19 hp
  have hp22 := sS_lParam22 hp
  cases l with
  | false =>
    refine sAt_of_post Shard1.code_shfl_17 rfl rfl ?_
    intro t e u hat hinv hf
    have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
    subst hk0
    obtain ⟨hpc, hflt, hsub, hacc, hst, hlane, hheads, h1079, htl, hpre, hpop, hpop1, hch,
      hsk⟩ := hat
    simp only [sS_vote_regs] at hlane hheads h1079 htl hpre hpop hpop1 hch hsk
    simp only [Site.pc, Bool.false_eq_true, ↓reduceIte] at hpc
    simp only [accOf] at hacc
    have hva : readValue L g t 32 (.reg 7163) = .ok (w32 (prefixD L g v.sc)) := by
      simp [readValue, readReg, hpre, pure, Except.pure]
    have hvb : readBits L g t 32 (.reg 1752) = .ok (truncBits 32 (addi (popc v.sc.bal) (-1))) := by
      simp [readBits, readReg, hpop1, w32, bind, Except.bind, pure, Except.pure]
    obtain ⟨recv, ok, he, hu⟩ := site_shfl_idx (p := none) Shard1.code_shfl_17
      Shard1.code_shfl_17 sS_mask32 (by decide) hb32 hva rfl hvb
      (readBits_imm (n := 31) (by decide)) hf
    obtain rfl := Option.some.inj hu
    cases recv with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .lands (path := Paths1.path_entry_77 ++ Paths1.path_entry_78)
          (C := code p L g w) (d' := D.mk' (.tiles false)
            { v with sc := { v.sc with pv := mul32 x (headsW p) } })
          (by simp [code, succ, he, word32])
          (Step.checkCodeTable_append Paths1.path_entry_77_ok Paths1.path_entry_78_ok) ?_
        dsimp only [Lands]
        rw [sS_execPath_next_setReg hflt]
        apply Exists.intro; refine ⟨?_, ?_, ?_⟩
        · dsimp only [Paths1.path_entry_77, Paths1.path_entry_78, List.append]
          pcc_sel [hpc, hsub, hacc, hheads, hp19, hp22, pcc_arith, r32, i32]
        · refine ⟨rfl, rfl, rfl, rfl, sS_start_over hst, ?_⟩
          simp only [SiteRegs, sS_vote_regs]
          pcc_post [hlane, hheads, h1079, htl, hpop, hch, hsk, pcc_arith, mul32, headsW, paramW,
            r32, i32, w32, BitVec.toNat_ofNat]
        · exact .inl rfl
      · exact .stop (by simp [code, succ, he, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, word32])
  | true =>
    refine sAt_of_post Shard1.code_shfl_225 rfl rfl ?_
    intro t e u hat hinv hf
    have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
    subst hk0
    obtain ⟨hpc, hflt, hsub, hacc, hst, ⟨hslot, hpar⟩, hqp, htl, hpre, hpop, hpop1⟩ := hat
    simp only [sS_vote_regs] at hslot hpar hqp htl hpre hpop hpop1
    simp only [accOf] at hacc
    have hva : readValue L g t 32 (.reg 7188) = .ok (w32 (prefixD L g v.sc)) := by
      simp [readValue, readReg, hpre, pure, Except.pure]
    have hvb : readBits L g t 32 (.reg 2285) = .ok (truncBits 32 (addi (popc v.sc.bal) (-1))) := by
      simp [readBits, readReg, hpop1, w32, bind, Except.bind, pure, Except.pure]
    obtain ⟨recv, ok, he, hu⟩ := site_shfl_idx (p := none) Shard1.code_shfl_225
      Shard1.code_shfl_225 sS_mask32 (by decide) hb32 hva rfl hvb
      (readBits_imm (n := 31) (by decide)) hf
    obtain rfl := Option.some.inj hu
    cases recv with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .here (C := code p L g w) (d' := D.mk' (.tiles true) v)
          (by simp [code, succ, he, word32]) ?_ (.inl rfl)
        refine ⟨by simp only [PTX.next, setReg, hpc, Site.pc]; rfl,
          by simp [PTX.next, setReg, hflt], by simp [PTX.next, setReg, hsub],
          by simp [PTX.next, setReg, hacc, accOf],
          startRegs_frame hst (fun r hr => by
            simp only [PTX.next, setReg, Function.update]
            have : r ≠ 2286 := by revert hr r; decide +kernel
            simp [this]), ?_⟩
        simp only [SiteRegs, RingRegs, sS_vote_regs]
        pcc_post [hslot, hpar, hqp, htl, hpop, PTX.next, setReg, Function.update]
      · exact .stop (by simp [code, succ, he, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, word32])


private theorem sS_fires_load32_cont {L : Launch} {g pc d r bw : Nat} {off : Int} {a : MemAccess}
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
  · rw [sS_if_pos hal] at hf
    simp only [Fires] at hf
    cases hf.2
  · rw [sS_if_neg hal] at hf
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

private theorem sS_req_regs :
    dstRegAt 381 = 1799 ∧ dstRegAt 383 = 1085 ∧ dstRegAt 384 = 7516 ∧ dstRegAt 180 = 1073 ∧
    dstRegAt 193 = 64 ∧ dstRegAt 376 = 1798 ∧ dstRegAt 377 = 103 := by
  decide +kernel

theorem stepAt_q0 {p : Params} {L : Launch} {g w : Nat}
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.q0, v, k⟩ := by
  refine sAt_of_post Shard1.code_load_2 rfl rfl ?_
  intro t e u hat hinv hf
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  simp only [accOf] at hacc
  have haddr : t.regs 7515 = some (addrS p.cuQBase (chosen v.sc)) := by
    have := hsr.2.2.2.2.1; simp only [sS_tilesF_regs] at this; exact this
  dsimp only [Shard1.instr_load_2] at hf
  obtain ⟨bs, he, hcont⟩ := sS_fires_load32_cont hf (by simpa using hsub) hacc haddr
  cases hrb : rebuild 3 bs with
  | error f =>
    rw [hrb] at hcont
    exact .fault (by simp [code, succ, he, hrb]) (by rw [hcont])
  | ok val =>
    rw [hrb] at hcont; subst hcont
    cases val with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .here (C := code p L g w) (d' := D.mk' .q1 { v with sc := { v.sc with c0 := x } })
          (by simp [code, succ, he, hrb, word32]) ?_ (.inl rfl)
        refine ⟨by simp only [PTX.next, setReg, hpc, Site.pc],
          by simp [PTX.next, setReg, hflt], by simp [PTX.next, setReg, hsub],
          by simp [PTX.next, setReg, hacc, accOf],
          startRegs_frame hst (fun r hr => by
            simp only [PTX.next, setReg, Function.update]
            have : r ≠ 1799 := by revert hr r; decide +kernel
            simp [this]), ?_⟩
        simp only [SiteRegs, sS_tilesF_regs, sS_req_regs] at hsr ⊢
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hsr
        pcc_post [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, chosen,
          PTX.next, setReg, Function.update]
      · exact .stop (by simp [code, succ, he, hrb, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, hrb, word32])

theorem stepAt_q1 {p : Params} {L : Launch} {g w : Nat}
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.q1, v, k⟩ := by
  refine sAt_of_post Shard1.code_load_3 rfl rfl ?_
  intro t e u hat hinv hf
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  simp only [accOf] at hacc
  simp only [SiteRegs, sS_tilesF_regs, sS_req_regs] at hsr
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := hsr
  simp only [Site.pc] at hpc
  obtain ⟨-, -, -, -, -, -, hukb⟩ := sS_start_w hst
  dsimp only [Shard1.instr_load_3] at hf
  obtain ⟨bs, he, hcont⟩ := sS_fires_load32_cont hf (by simpa using hsub) hacc h5
  cases hrb : rebuild 3 bs with
  | error f =>
    rw [hrb] at hcont
    exact .fault (by simp [code, succ, he, hrb]) (by rw [hcont])
  | ok val =>
    rw [hrb] at hcont; subst hcont
    cases val with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .lands (C := code p L g w) (d' := D.mk' .uk { v with sc := { v.sc with c1 := x } })
          (by simp [code, succ, he, hrb, word32]) Paths1.path_entry_82_ok ?_
        dsimp only [Lands]
        rw [sS_execPath_next_setReg hflt]
        apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
        · dsimp only [Paths1.path_entry_82]
          pcc_sel [hpc, hsub, hacc, h6, h4, hukb, pcc_arith, r32, i32, b64]
        · refine ⟨rfl, rfl, rfl, rfl, sS_start_over hst, ?_⟩
          simp only [SiteRegs, sS_tilesF_regs, sS_req_regs]
          pcc_post [h1, h2, h3, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, pcc_arith,
            chosen,
            addrS, wideS,
            sub32, r32, i32, w32, b64, Nat.reduceMul, Core.truncBits_64]
      · exact .stop (by simp [code, succ, he, hrb, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, hrb, word32])


private theorem sS_ofNat64_mod (n : Nat) :
    BitVec.ofNat 64 (n % 18446744073709551616) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; simp

private def sS_ukK1 : List Nat := startRegList ++ [1086, 1801, 1085, 1081, 1082, 1083, 1084, 7168,
  7169, 7170, 7296,
  7297, 1799, 1087, 1798, 1073, 64, 7494, 7492, 7498, 7496, 7295, 7294]

private theorem sS_ukS1 {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 415) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    {head rd9 : BitVec 64} {ptb pts : Nat}
    (h7169 : t.regs 7169 = some (w32 head)) (h9534 : t.regs 9534 = some (b64 0))
    (h1059 : t.regs 1059 = some (.bits 16 4)) (h7505 : t.regs 7505 = some (b64 pts))
    (h7297 : t.regs 7297 = some (w64 rd9)) (h7504 : t.regs 7504 = some (b64 ptb)) :
    let r748 := add32 (mulhi head 715827883) (shru (mulhi head 715827883) 31)
    let p109 := scmpi .lt .s head 0 && scmp .ne .b head (mul32 r748 (i32 6))
    ∃ t1, execPath Assumptions.all L g (Paths1.path_entry_91.take 17) t = some t1 ∧
      t1.pc = 432 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ r ∈ sS_ukK1, t1.regs r = t.regs r) ∧
      t1.regs 1811 = some (w32 (add32 r748 (sel p109 (i32 (-1)) (i32 0)))) ∧
      t1.regs 7520 = some (w64 1) ∧ t1.regs 108 = some (.pred true) ∧
      t1.regs 1044 = some (.bits 16 3) ∧
      t1.regs 7299 = some (w64 (add64 (BitVec.ofNat 64 ptb)
        (shl64 (mul64 (BitVec.ofNat 64 pts) rd9) 2))) := by
  intro r748 p109
  rw [execPath_over hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_91, List.take]
    pcc_sel [hpc, hsub, hacc, h7169, h9534, h1059, h7505, h7297, h7504, pcc_arith, r32, i32,
      b32, b64]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    all_goals pcc_post [r748, p109, add32, mulhi, shru, mul32, scmpi, scmp, sel, i32, w32, w64,
      r32, add64, shl64, mul64, r64, b64, sS_ofNat64_mod, ge_iff_le, Nat.reduceLeDiff,
      ite_false, Nat.cast_inj, ne_eq]
private def sS_ukK2 : List Nat := sS_ukK1 ++ [7299, 7520, 108, 1044]
private def sS_ukK3 : List Nat := sS_ukK2 ++ [7300, 7301]
private def sS_ukK4 : List Nat := sS_ukK3 ++ [1818]
private def sS_ukK5 : List Nat := sS_ukK4 ++ [1820]
private def sS_ukK6 : List Nat := sS_ukK5 ++ [1088]
private def sS_ukK7 : List Nat := sS_ukK6 ++ [1089]
private def sS_ukK8 : List Nat := sS_ukK7 ++ [1090, 1091, 121]
private def sS_ukK9 : List Nat := sS_ukK8 ++ [1092]
private def sS_ukK10 : List Nat := sS_ukK9 ++ [1093, 1094, 1095, 7302, 7172]
private def sS_ukK11 : List Nat := sS_ukK10 ++ [4, 1096, 1097, 7173]

private theorem sS_ukS2 {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 432) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    {r751 : BitVec 64} {hsK kb hsV vb : Nat}
    (h1811 : t.regs 1811 = some (w32 r751)) (h7494 : t.regs 7494 = some (b64 hsK))
    (h7492 : t.regs 7492 = some (b64 kb)) (h7498 : t.regs 7498 = some (b64 hsV))
    (h7496 : t.regs 7496 = some (b64 vb)) :
    ∃ t1, execPath Assumptions.all L g ((Paths1.path_entry_91.drop 17).take 7) t = some t1 ∧
      t1.pc = 439 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ r ∈ sS_ukK2, t1.regs r = t.regs r) ∧
      t1.regs 7300 = some (w64 (add64 (BitVec.ofNat 64 kb)
        (shl64 (mul64 (BitVec.ofNat 64 hsK) (sext r751)) 1))) ∧
      t1.regs 7301 = some (w64 (add64 (BitVec.ofNat 64 vb)
        (shl64 (mul64 (BitVec.ofNat 64 hsV) (sext r751)) 1))) := by
  rw [execPath_over hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_91, List.take, List.drop]
    pcc_sel [hpc, hsub, hacc, h1811, h7494, h7492, h7498, h7496, pcc_arith, r32, i32, b32, b64]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    all_goals pcc_post [sext, cvtIntBits, add32, mul32, i32, w32, w64,
      r32, add64, shl64, mul64, r64, b64, sS_ofNat64_mod, ge_iff_le, Nat.reduceLeDiff,
      ite_false, Nat.cast_inj, ne_eq]

private theorem sS_ukS3 {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 439) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    {x : BitVec 64} (h1086 : t.regs 1086 = some (w32 x)) :
    ∃ t1, execPath Assumptions.all L g ((Paths1.path_entry_91.drop 24).take 10) t = some t1 ∧
      t1.pc = 449 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ r ∈ sS_ukK3, t1.regs r = t.regs r) ∧
      t1.regs 1818 = some (w32 (add32 (cdivS x) (sel (cdivP x) (i32 1) (i32 0)))) := by
  rw [execPath_over hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_91, List.take, List.drop]
    pcc_sel [hpc, hsub, hacc, h1086, pcc_arith, r32, i32, b32, b64]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    all_goals pcc_post [cdivS, cdivP, shrs, shru, andi, scmpi, scmp, sel, add32, i32, w32,
      r32, add64, shl64, mul64, r64, b64, sS_ofNat64_mod, ge_iff_le, Nat.reduceLeDiff,
      ite_false, Nat.cast_inj, ne_eq]

private theorem sS_ukS4a {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 449) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    {x r741 c01 : BitVec 64} (h1086 : t.regs 1086 = some (w32 x))
    (h1801 : t.regs 1801 = some (w32 r741)) (h1085 : t.regs 1085 = some (w32 c01)) :
    ∃ t1, execPath Assumptions.all L g ((Paths1.path_entry_91.drop 34).take 2) t = some t1 ∧
      t1.pc = 451 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ r ∈ sS_ukK4, t1.regs r = t.regs r) ∧
      t1.regs 1820 = some (w32 (add32 (add32 r741 x) c01)) := by
  rw [execPath_over hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_91, List.take, List.drop]
    pcc_sel [hpc, hsub, hacc, h1086, h1801, h1085, pcc_arith, r32, i32, b32, b64]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    all_goals pcc_post [add32, i32, w32,
      r32, add64, shl64, mul64, r64, b64, sS_ofNat64_mod, ge_iff_le, Nat.reduceLeDiff,
      ite_false, Nat.cast_inj, ne_eq]

private theorem sS_ukAddi {L : Launch} {g : Nat} {t : TState} {pc d s : Nat} {k : Int}
    {r : BitVec 64}
    (hpc : t.pc = pc) (hflt : t.fault = none) (hlt : pc < 1907)
    (hs : t.regs s = some (w32 r)) :
    execPath Assumptions.all L g
      [(pc, ⟨none, .int ⟨.add, .int .s 32, false, [some d], [.reg s, .imm k]⟩⟩)] t =
      some (PTX.next (setReg t d (w32 (addi r k)))) := by
  apply execPath_one_local hpc hflt rfl rfl hlt
  simp [execLocal, Op.rule, IntInstr.rule, execInt, DType.width,
    bind, Except.bind, pure, Except.pure, readBits, readValue, readReg, hs, addi, w32,
    r32, i32]

private theorem sS_ukCdiv {L : Launch} {g : Nat} {t : TState}
    {path : List (Nat × Instr)} (hpath : path = (Paths1.path_entry_91.drop 37).take 10)
    (hpc : t.pc = 452) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    {y : BitVec 64} (h1821 : t.regs 1821 = some (w32 y)) :
    ∃ t1, execPath Assumptions.all L g path t = some t1 ∧
      t1.pc = 462 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ r ∈ sS_ukK5, t1.regs r = t.regs r) ∧
      t1.regs 1828 = some (w32 (add32 (cdivS y) (sel (cdivP y) (i32 1) (i32 0)))) := by
  subst hpath
  rw [execPath_over hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_91, List.take, List.drop]
    pcc_sel [hpc, hsub, hacc, h1821, pcc_arith, r32, i32, b32, b64]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    all_goals pcc_post [cdivS, cdivP, shrs, shru, andi, scmpi, scmp, sel, add32, i32, w32,
      r32, add64, shl64, mul64, r64, b64, sS_ofNat64_mod, ge_iff_le, Nat.reduceLeDiff,
      ite_false, Nat.cast_inj, ne_eq]

private theorem sS_ukCdiv2 {L : Launch} {g : Nat} {t : TState}
    {path : List (Nat × Instr)} (hpath : path = (Paths1.path_entry_91.drop 49).take 10)
    (hpc : t.pc = 464) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    {y : BitVec 64} (h1829 : t.regs 1829 = some (w32 y)) :
    ∃ t1, execPath Assumptions.all L g path t = some t1 ∧
      t1.pc = 474 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ r ∈ sS_ukK6, t1.regs r = t.regs r) ∧
      t1.regs 1836 = some (w32 (add32 (cdivS y) (sel (cdivP y) (i32 1) (i32 0)))) := by
  subst hpath
  rw [execPath_over hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_91, List.take, List.drop]
    pcc_sel [hpc, hsub, hacc, h1829, pcc_arith, r32, i32, b32, b64]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    all_goals pcc_post [cdivS, cdivP, shrs, shru, andi, scmpi, scmp, sel, add32, i32, w32,
      r32, add64, shl64, mul64, r64, b64, sS_ofNat64_mod, ge_iff_le, Nat.reduceLeDiff,
      ite_false, Nat.cast_inj, ne_eq]


private theorem sS_ukS4c {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 462) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    {a b : BitVec 64} (h1818 : t.regs 1818 = some (w32 a)) (h1828 : t.regs 1828 = some (w32 b)) :
    ∃ t1, execPath Assumptions.all L g ((Paths1.path_entry_91.drop 47).take 1) t = some t1 ∧
      t1.pc = 463 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ r ∈ sS_ukK5, t1.regs r = t.regs r) ∧ t1.regs 1088 = some (w32 (min32 a b)) := by
  rw [execPath_over hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_91, List.take, List.drop]
    pcc_sel [hpc, hsub, hacc, h1818, h1828, pcc_arith, r32, i32, b32, b64]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    all_goals pcc_post [min32, sS_min_beq_max, sel, i32, w32,
      r32, add64, shl64, mul64, r64, b64, sS_ofNat64_mod, ge_iff_le, Nat.reduceLeDiff,
      ite_false, Nat.cast_inj, ne_eq]

private theorem sS_ukShl {L : Launch} {g : Nat} {t : TState} {pc d s : Nat} {k : Nat}
    {r : BitVec 64}
    (hpc : t.pc = pc) (hflt : t.fault = none) (hlt : pc < 1907)
    (hs : t.regs s = some (w32 r)) :
    execPath Assumptions.all L g
      [(pc, ⟨none, .int ⟨.shl, .int .b 32, false, [some d], [.reg s, .imm (k : Int)]⟩⟩)] t =
      some (PTX.next (setReg t d (w32 (shl r k)))) := by
  apply execPath_one_local hpc hflt rfl rfl hlt
  simp [execLocal, Op.rule, IntInstr.rule, execInt, DType.width,
    bind, Except.bind, pure, Except.pure, readBits, readReg, hs, shl, w32,
    r32, i32]

private theorem sS_ukS5b {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 474) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    {q r758 r28 : BitVec 64} (h1836 : t.regs 1836 = some (w32 q))
    (h1818 : t.regs 1818 = some (w32 r758)) (h1088 : t.regs 1088 = some (w32 r28)) :
    ∃ t1, execPath Assumptions.all L g ((Paths1.path_entry_91.drop 59).take 2) t = some t1 ∧
      t1.pc = 476 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ r ∈ sS_ukK6, t1.regs r = t.regs r) ∧
      t1.regs 1089 = some (w32 (sub32 (min32 r758 q) r28)) := by
  rw [execPath_over hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_91, List.take, List.drop]
    pcc_sel [hpc, hsub, hacc, h1836, h1818, h1088, sS_min_beq_max, pcc_arith, r32, i32, b32,
      b64]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    all_goals pcc_post [min32, sS_min_beq_max, sub32, sel, i32, w32,
      r32, add64, shl64, mul64, r64, b64, sS_ofNat64_mod, ge_iff_le, Nat.reduceLeDiff,
      ite_false, Nat.cast_inj, ne_eq]

private theorem sS_ukS5c {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 476) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    {z r28 : BitVec 64} (h1089 : t.regs 1089 = some (w32 z))
    (h1088 : t.regs 1088 = some (w32 r28)) :
    ∃ t1, execPath Assumptions.all L g ((Paths1.path_entry_91.drop 61).take 3) t = some t1 ∧
      t1.pc = 479 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ r ∈ sS_ukK7, t1.regs r = t.regs r) ∧
      t1.regs 1090 = some (w32 (max32 z (i32 0))) ∧
      t1.regs 121 = some (.pred (scmpi .gt .s r28 0)) ∧
      t1.regs 1091 = some (w32 (addi r28 (-1))) := by
  rw [execPath_over hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_91, List.take, List.drop]
    rw [execPath_core_eq (by decide +kernel)]
    iterate 3 pcc_unroll_step [hpc, hsub, hacc, h1089, h1088, w32, decide_true, decide_false]
    rfl
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    all_goals pcc_post [addi, max32, scmpi, scmp, sel, add32, i32, w32,
      r32, add64, shl64, mul64, r64, b64, sS_ofNat64_mod, ge_iff_le, Nat.reduceLeDiff,
      ite_false, Nat.cast_inj, ne_eq]

private theorem sS_ukS6 {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 480) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    {r32v a81 a82 : BitVec 64} {p119 : Bool} (h121 : t.regs 121 = some (.pred p119))
    (h1092 : t.regs 1092 = some (w32 r32v)) (h108 : t.regs 108 = some (.pred true))
    (h1044 : t.regs 1044 = some (.bits 16 3)) (h1081 : t.regs 1081 = some (w32 a81))
    (h1082 : t.regs 1082 = some (w32 a82)) (h7520 : t.regs 7520 = some (w64 1)) :
    ∃ t1, execPath Assumptions.all L g (Paths1.path_entry_91.drop 65) t = some t1 ∧
      t1.pc = 488 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ r ∈ sS_ukK9, t1.regs r = t.regs r) ∧
      t1.regs 1093 = some (w32 (i32 1)) ∧ t1.regs 1094 = some (w32 (i32 3)) ∧
      t1.regs 1095 = some (w32 (or32 (add32 a81 a82) (sel p119 r32v (i32 0)))) ∧
      t1.regs 7302 = some (b64 1) ∧ t1.regs 7172 = some (w32 (i32 0)) ∧
      t1.regs 772 = some (.pred true) := by
  rw [execPath_over hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_91, List.drop]
    pcc_sel [hpc, hsub, hacc, h121, h1092, h108, h1044, h1081, h1082, h7520, pcc_arith, r32,
      i32, b32, b64]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    all_goals pcc_post [or32, add32, sel, i32, w32,
      r32, add64, shl64, mul64, r64, b64, sS_ofNat64_mod, ge_iff_le, Nat.reduceLeDiff,
      ite_false, Nat.cast_inj, ne_eq]

private theorem sS_ukD1 {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 488) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    {r35 x : BitVec 64} (h772 : t.regs 772 = some (.pred true))
    (h7172 : t.regs 7172 = some (w32 (i32 0))) (h1095 : t.regs 1095 = some (w32 r35))
    (h7302 : t.regs 7302 = some (b64 1)) (h1093 : t.regs 1093 = some (w32 (i32 1)))
    (h1094 : t.regs 1094 = some (w32 (i32 3))) (h1086 : t.regs 1086 = some (w32 x)) :
    ∃ t1, execPath Assumptions.all L g (Paths1.path_entry_92.take 12) t = some t1 ∧
      t1.pc = 500 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ r ∈ sS_ukK10, t1.regs r = t.regs r) ∧
      t1.regs 4 = some (.pred true) ∧
      t1.regs 1096 = some (w32 (add32 r35 (shl (i32 0) 6))) ∧
      t1.regs 1097 = some (w32 (pgIdx (add32 r35 (shl (i32 0) 6)))) ∧
      t1.regs 122 = some (.pred (scmp .ge .s (add32 r35 (shl (i32 0) 6)) x)) ∧
      t1.regs 7173 = some (w32 (i32 0)) := by
  rw [execPath_over hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_92, List.take]
    pcc_sel [hpc, hsub, hacc, h772, h7172, h1095, h7302, h1093, h1094, h1086, setDst,
      PTX.next, pcc_arith, r32, i32, b32, b64]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    all_goals pcc_post [pgIdx, hiWord, shrur, zext, sub32, add32, shl, scmp, sel, i32, w32,
      r32, add64, shl64, mul64, r64, b64, sS_ofNat64_mod, ge_iff_le, Nat.reduceLeDiff,
      ite_false, Nat.cast_inj, ne_eq]

private theorem sS_ukD2St {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 500) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (h122 : t.regs 122 = some (.pred true)) (h7172 : t.regs 7172 = some (w32 (i32 0)))
    (h7295 : t.regs 7295 = some (b64 (L.localBase + 96))) :
    ∃ t1, execPath Assumptions.all L g (Paths1.path_entry_92.drop 12 ++ Paths1.path_entry_94)
        t = some t1 ∧
      t1.pc = 506 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ r ∈ sS_ukK11, t1.regs r = t.regs r) ∧
      t1.regs 7532 = some (w64 (wideU4 (i32 0))) ∧
      t1.regs 7533 = some (w64 (add64 (lb L 96) (wideU4 (i32 0)))) := by
  rw [execPath_over hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_92, Paths1.path_entry_94, List.drop]
    simp only [List.cons_append, List.nil_append]
    pcc_sel [hpc, hsub, hacc, h122, h7172, h7295, pcc_arith, r32, i32, b32, b64]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    all_goals pcc_post [wideU4, mulWide, lb, add64, i32, w32, w64,
      r32, add64, shl64, mul64, r64, b64, sS_ofNat64_mod, ge_iff_le, Nat.reduceLeDiff,
      ite_false, Nat.cast_inj, ne_eq]

private theorem sS_ukD2Ld {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 500) (hflt : t.fault = none) (_hsub : t.sub = 0) (_hacc : t.acc = [])
    {r1 rd11 : BitVec 64}
    (h122 : t.regs 122 = some (.pred false)) (h1097 : t.regs 1097 = some (w32 r1))
    (h7299 : t.regs 7299 = some (w64 rd11)) :
    ∃ t1, execPath Assumptions.all L g (Paths1.path_entry_92.drop 12 ++ Paths1.path_entry_93)
        t = some t1 ∧
      t1.pc = 503 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ r ∈ sS_ukK11, t1.regs r = t.regs r) ∧
      t1.regs 7531 = some (w64 (add64 rd11 (wide4 r1))) := by
  rw [execPath_over hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_92, Paths1.path_entry_93, List.drop]
    simp only [List.cons_append, List.nil_append]
    pcc_sel [hpc, h122, h1097, h7299, pcc_arith, r32, i32, b32, b64]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    all_goals pcc_post [wide4, mulWide, add64, i32, w32, w64,
      r32, add64, shl64, mul64, r64, b64, sS_ofNat64_mod, ge_iff_le, Nat.reduceLeDiff,
      ite_false, Nat.cast_inj, ne_eq]

private theorem sS_mem {K : List Nat} {t t' : TState} (h : ∀ r ∈ K, t'.regs r = t.regs r) {r : Nat}
    (hr : r ∈ K) : t'.regs r = t.regs r := h r hr

private theorem sS_path91_split : Paths1.path_entry_91 =
    Paths1.path_entry_91.take 17 ++ (Paths1.path_entry_91.drop 17).take 7 ++
    (Paths1.path_entry_91.drop 24).take 10 ++ (Paths1.path_entry_91.drop 34).take 2 ++
    (Paths1.path_entry_91.drop 36).take 1 ++ (Paths1.path_entry_91.drop 37).take 10 ++
    (Paths1.path_entry_91.drop 47).take 1 ++ (Paths1.path_entry_91.drop 48).take 1 ++
    (Paths1.path_entry_91.drop 49).take 10 ++ (Paths1.path_entry_91.drop 59).take 2 ++
    (Paths1.path_entry_91.drop 61).take 3 ++ (Paths1.path_entry_91.drop 64).take 1 ++
    Paths1.path_entry_91.drop 65 := by rfl

private theorem sS_p91_451 : (Paths1.path_entry_91.drop 36).take 1 =
    [(451, ⟨none, .int ⟨.add, .int .s 32, false, [some 1821], [.reg 1820, .imm 256]⟩⟩)] := rfl
private theorem sS_p91_463 : (Paths1.path_entry_91.drop 48).take 1 =
    [(463, ⟨none, .int ⟨.add, .int .s 32, false, [some 1829], [.reg 1820, .imm 128]⟩⟩)] := rfl
private theorem sS_p91_479 : (Paths1.path_entry_91.drop 64).take 1 =
    [(479, ⟨none, .int ⟨.shl, .int .b 32, false, [some 1092],
      [.reg 1091, .imm ((7 : Nat) : Int)]⟩⟩)] :=
  rfl

private theorem sS_uk_B {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 415) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    {head rd9 x r741 c01 a81 a82 : BitVec 64} {ptb pts hsK kb hsV vb : Nat}
    (h7169 : t.regs 7169 = some (w32 head)) (h9534 : t.regs 9534 = some (b64 0))
    (h1059 : t.regs 1059 = some (.bits 16 4)) (h7505 : t.regs 7505 = some (b64 pts))
    (h7297 : t.regs 7297 = some (w64 rd9)) (h7504 : t.regs 7504 = some (b64 ptb))
    (h7494 : t.regs 7494 = some (b64 hsK)) (h7492 : t.regs 7492 = some (b64 kb))
    (h7498 : t.regs 7498 = some (b64 hsV)) (h7496 : t.regs 7496 = some (b64 vb))
    (h1086 : t.regs 1086 = some (w32 x)) (h1801 : t.regs 1801 = some (w32 r741))
    (h1085 : t.regs 1085 = some (w32 c01)) (h1081 : t.regs 1081 = some (w32 a81))
    (h1082 : t.regs 1082 = some (w32 a82)) :
    let r748 := add32 (mulhi head 715827883) (shru (mulhi head 715827883) 31)
    let p109 := scmpi .lt .s head 0 && scmp .ne .b head (mul32 r748 (i32 6))
    let r751 := add32 r748 (sel p109 (i32 (-1)) (i32 0))
    let r758 := add32 (cdivS x) (sel (cdivP x) (i32 1) (i32 0))
    let r760 := add32 (add32 r741 x) c01
    let r761 := addi r760 256
    let r28 := min32 r758 (add32 (cdivS r761) (sel (cdivP r761) (i32 1) (i32 0)))
    let r769 := addi r760 128
    let r29 := sub32 (min32 r758 (add32 (cdivS r769) (sel (cdivP r769) (i32 1) (i32 0)))) r28
    let p119 := scmpi .gt .s r28 0
    let r31 := addi r28 (-1)
    let r32 := shl r31 7
    ∃ t1, execPath Assumptions.all L g Paths1.path_entry_91 t = some t1 ∧
      t1.pc = 488 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ r ∈ sS_ukK1, t1.regs r = t.regs r) ∧
      t1.regs 7299 = some (w64 (add64 (BitVec.ofNat 64 ptb)
        (shl64 (mul64 (BitVec.ofNat 64 pts) rd9) 2))) ∧
      t1.regs 7300 = some (w64 (add64 (BitVec.ofNat 64 kb)
        (shl64 (mul64 (BitVec.ofNat 64 hsK) (sext r751)) 1))) ∧
      t1.regs 7301 = some (w64 (add64 (BitVec.ofNat 64 vb)
        (shl64 (mul64 (BitVec.ofNat 64 hsV) (sext r751)) 1))) ∧
      t1.regs 1088 = some (w32 r28) ∧ t1.regs 1089 = some (w32 r29) ∧
      t1.regs 1090 = some (w32 (max32 r29 (i32 0))) ∧ t1.regs 121 = some (.pred p119) ∧
      t1.regs 1091 = some (w32 r31) ∧ t1.regs 1092 = some (w32 r32) ∧
      t1.regs 1093 = some (w32 (i32 1)) ∧ t1.regs 1094 = some (w32 (i32 3)) ∧
      t1.regs 1095 = some (w32 (or32 (add32 a81 a82) (sel p119 r32 (i32 0)))) ∧
      t1.regs 7302 = some (b64 1) ∧ t1.regs 7172 = some (w32 (i32 0)) ∧
      t1.regs 772 = some (.pred true) := by
  intro r748 p109 r751 r758 r760 r761 r28 r769 r29 p119 r31 r32
  obtain ⟨t1, hx1, hpc1, hf1, hs1, ha1, hk1, h1811, h7520, h108, h1044, h7299⟩ :=
    sS_ukS1 (L := L) (g := g) hpc hflt hsub hacc h7169 h9534 h1059 h7505 h7297 h7504
  obtain ⟨t2, hx2, hpc2, hf2, hs2, ha2, hk2, h7300, h7301⟩ :=
    sS_ukS2 (L := L) (g := g) (hsK := hsK) (kb := kb) (hsV := hsV) (vb := vb) hpc1 hf1 hs1 ha1
      h1811 ((sS_mem hk1 (by decide)).trans h7494) ((sS_mem hk1 (by decide)).trans h7492)
      ((sS_mem hk1 (by decide)).trans h7498) ((sS_mem hk1 (by decide)).trans h7496)
  have k12 : ∀ r ∈ sS_ukK1, t2.regs r = t.regs r := fun r hr =>
    (hk2 r (by simp [sS_ukK2, hr])).trans (hk1 r hr)
  obtain ⟨t3, hx3, hpc3, hf3, hs3, ha3, hk3, h1818⟩ :=
    sS_ukS3 (L := L) (g := g) hpc2 hf2 hs2 ha2 ((sS_mem k12 (by decide)).trans h1086)
  have k13 : ∀ r ∈ sS_ukK1, t3.regs r = t.regs r := fun r hr =>
    (hk3 r (by simp [sS_ukK3, sS_ukK2, hr])).trans (k12 r hr)
  obtain ⟨t4, hx4, hpc4, hf4, hs4, ha4, hk4, h1820⟩ :=
    sS_ukS4a (L := L) (g := g) hpc3 hf3 hs3 ha3 ((sS_mem k13 (by decide)).trans h1086)
      ((sS_mem k13 (by decide)).trans h1801) ((sS_mem k13 (by decide)).trans h1085)
  have hx5 := sS_ukAddi (L := L) (g := g) (d := 1821) (k := 256) hpc4 hf4 (by decide) h1820
  let t5 := PTX.next (setReg t4 1821 (w32 (addi r760 256)))
  have hpc5 : t5.pc = 452 := by simp [t5, PTX.next, setReg, hpc4]
  have hk5 : ∀ r ∈ sS_ukK5, t5.regs r = t4.regs r := fun r hr => by
    simp only [t5, PTX.next, setReg]
    rw [Function.update_of_ne (by revert r; decide)]
  obtain ⟨t6, hx6, hpc6, hf6, hs6, ha6, hk6, h1828⟩ :=
    sS_ukCdiv (L := L) (g := g) (y := addi r760 256) rfl hpc5 hf4 hs4 ha4
      (by simp [t5, PTX.next, setReg])
  have k16 : ∀ r ∈ sS_ukK5, t6.regs r = t4.regs r := fun r hr => (hk6 r hr).trans (hk5 r hr)
  have k14 : ∀ r ∈ sS_ukK1, t4.regs r = t.regs r := fun r hr =>
    (hk4 r (by simp [sS_ukK4, sS_ukK3, sS_ukK2, hr])).trans (k13 r hr)
  obtain ⟨t7, hx7, hpc7, hf7, hs7, ha7, hk7, h1088⟩ :=
    sS_ukS4c (L := L) (g := g) hpc6 hf6 hs6 ha6
      ((sS_mem k16 (by decide)).trans ((sS_mem hk4 (by decide)).trans h1818)) h1828
  have hx8 := sS_ukAddi (L := L) (g := g) (d := 1829) (k := 128) hpc7 hf7 (by decide)
    ((sS_mem hk7 (by decide)).trans ((sS_mem k16 (by decide)).trans h1820))
  let t8 := PTX.next (setReg t7 1829 (w32 (addi r760 128)))
  have hpc8 : t8.pc = 464 := by simp [t8, PTX.next, setReg, hpc7]
  have hk8 : ∀ r ∈ sS_ukK6, t8.regs r = t7.regs r := fun r hr => by
    simp only [t8, PTX.next, setReg]
    rw [Function.update_of_ne (by revert r; decide)]
  obtain ⟨t9, hx9, hpc9, hf9, hs9, ha9, hk9, h1836⟩ :=
    sS_ukCdiv2 (L := L) (g := g) (y := addi r760 128) rfl hpc8 hf7 hs7 ha7
      (by simp [t8, PTX.next, setReg])
  have k79 : ∀ r ∈ sS_ukK6, t9.regs r = t7.regs r := fun r hr => (hk9 r hr).trans (hk8 r hr)
  have h1818' : t7.regs 1818 = some (w32 r758) :=
    (sS_mem hk7 (by decide)).trans ((sS_mem k16 (by decide)).trans
      ((sS_mem hk4 (by decide)).trans h1818))
  obtain ⟨t10, hx10, hpc10, hf10, hs10, ha10, hk10, h1089⟩ :=
    sS_ukS5b (L := L) (g := g) hpc9 hf9 hs9 ha9 h1836
      ((sS_mem k79 (by decide)).trans h1818') ((sS_mem k79 (by decide)).trans h1088)
  obtain ⟨t11, hx11, hpc11, hf11, hs11, ha11, hk11, h1090, h121, h1091⟩ :=
    sS_ukS5c (L := L) (g := g) hpc10 hf10 hs10 ha10 h1089
      ((sS_mem hk10 (by decide)).trans ((sS_mem k79 (by decide)).trans h1088))
  have hx12 := sS_ukShl (L := L) (g := g) (d := 1092) (k := 7) hpc11 hf11 (by decide) h1091
  let t12 := PTX.next (setReg t11 1092 (w32 (shl r31 7)))
  have hpc12 : t12.pc = 480 := by simp [t12, PTX.next, setReg, hpc11]
  have hk12 : ∀ r ∈ sS_ukK8, t12.regs r = t11.regs r := fun r hr => by
    simp only [t12, PTX.next, setReg]
    rw [Function.update_of_ne (by revert r; decide)]
  have m23 : ∀ {r}, r ∈ sS_ukK2 → r ∈ sS_ukK3 := fun h => List.mem_append_left _ h
  have m34 : ∀ {r}, r ∈ sS_ukK3 → r ∈ sS_ukK4 := fun h => List.mem_append_left _ h
  have m45 : ∀ {r}, r ∈ sS_ukK4 → r ∈ sS_ukK5 := fun h => List.mem_append_left _ h
  have m56 : ∀ {r}, r ∈ sS_ukK5 → r ∈ sS_ukK6 := fun h => List.mem_append_left _ h
  have m67 : ∀ {r}, r ∈ sS_ukK6 → r ∈ sS_ukK7 := fun h => List.mem_append_left _ h
  have m78 : ∀ {r}, r ∈ sS_ukK7 → r ∈ sS_ukK8 := fun h => List.mem_append_left _ h
  have m12 : ∀ {r}, r ∈ sS_ukK1 → r ∈ sS_ukK2 := fun h => List.mem_append_left _ h
  -- frames back to t4 (for K4 regs), t3 (K3), t2 (K2), t1 (K1 via K2)
  have F4 : ∀ r ∈ sS_ukK4, t12.regs r = t4.regs r := fun r hr =>
    (hk12 r (m78 (m67 (m56 (m45 hr))))).trans ((hk11 r (m67 (m56 (m45 hr)))).trans
    ((hk10 r (m56 (m45 hr))).trans ((k79 r (m56 (m45 hr))).trans
    ((hk7 r (m45 hr)).trans (k16 r (m45 hr))))))
  have F3 : ∀ r ∈ sS_ukK3, t12.regs r = t3.regs r := fun r hr =>
    (F4 r (m34 hr)).trans (hk4 r (m34 hr))
  have F2 : ∀ r ∈ sS_ukK2, t12.regs r = t2.regs r := fun r hr =>
    (F3 r (m23 hr)).trans (hk3 r (m23 hr))
  have F1 : ∀ r ∈ sS_ukK2, t12.regs r = t1.regs r := fun r hr =>
    (F2 r hr).trans (hk2 r hr)
  have F0 : ∀ r ∈ sS_ukK1, t12.regs r = t.regs r := fun r hr =>
    (F1 r (m12 hr)).trans (hk1 r hr)
  obtain ⟨t13, hx13, hpc13, hf13, hs13, ha13, hk13, h1093, h1094, h1095, h7302, h7172,
    h772⟩ := sS_ukS6 (L := L) (g := g) (r32v := shl r31 7) hpc12 hf11 hs11 ha11
      ((sS_mem hk12 (by decide)).trans h121) (by simp [t12, PTX.next, setReg])
      ((sS_mem F1 (by decide)).trans h108) ((sS_mem F1 (by decide)).trans h1044)
      ((sS_mem F0 (by decide)).trans h1081) ((sS_mem F0 (by decide)).trans h1082)
      ((sS_mem F1 (by decide)).trans h7520)
  have m89 : ∀ {r}, r ∈ sS_ukK8 → r ∈ sS_ukK9 := fun h => List.mem_append_left _ h
  refine ⟨t13, ?_, hpc13, hf13, hs13, ha13, fun r hr => (hk13 r (m89 (m78 (m67 (m56 (m45 (m34
    (m23 (m12 hr))))))))).trans (F0 r hr), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h1093, h1094,
    h1095, h7302, h7172, h772⟩
  · rw [sS_path91_split, sS_p91_451, sS_p91_463, sS_p91_479]
    simp only [execPath_append, hx1, Option.bind_some, hx2, hx3, hx4, hx5]
    rw [hx6, Option.bind_some, hx7, Option.bind_some, hx8, Option.bind_some, hx9,
      Option.bind_some, hx10, Option.bind_some, hx11, Option.bind_some, hx12, Option.bind_some]
    exact hx13
  · exact (hk13 _ (by decide)).trans ((F1 _ (by decide)).trans h7299)
  · exact (hk13 _ (by decide)).trans ((F3 _ (by decide)).trans ((hk3 _ (by decide)).trans h7300))
  · exact (hk13 _ (by decide)).trans ((F3 _ (by decide)).trans ((hk3 _ (by decide)).trans h7301))
  · exact (hk13 _ (by decide)).trans ((hk12 _ (by decide)).trans ((hk11 _ (by decide)).trans
      ((hk10 _ (by decide)).trans ((k79 _ (by decide)).trans h1088))))
  · exact (hk13 _ (by decide)).trans ((hk12 _ (by decide)).trans ((hk11 _ (by decide)).trans
      h1089))
  · exact (hk13 _ (by decide)).trans ((hk12 _ (by decide)).trans h1090)
  · exact (hk13 _ (by decide)).trans ((hk12 _ (by decide)).trans h121)
  · exact (hk13 _ (by decide)).trans ((hk12 _ (by decide)).trans h1091)
  · exact (hk13 _ (by decide)).trans (by simp [t12, PTX.next, setReg, r32])

private def sS_ukKeep : List Nat :=
  startRegList ++ [7168, 7169, 7170, 7296, 7297, 1081, 1082, 1083, 1084, 1085, 1799, 1798,
    1073, 64]

private theorem sS_uk_u1 {L : Launch} {g : Nat} {t : TState} {x : BitVec 64}
    (hpc : t.pc = 385) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    {row c0 : BitVec 64}
    (hrow : t.regs 7168 = some (w32 row)) (hc0 : t.regs 1799 = some (w32 c0))
    (h1798 : t.regs 1798 = some (b32 16)) (h103 : t.regs 103 = some (.pred false)) :
    ∃ t1, execPath Assumptions.all L g (Paths1.path_entry_83 ++ Paths1.path_entry_84 ++
        Paths1.path_entry_85 ++ Paths1.path_entry_86 ++ Paths1.path_entry_87 ++
        Paths1.path_entry_87 ++ Paths1.path_entry_87) (PTX.next (setReg t 1086 (w32 x))) =
        some t1 ∧ t1.pc = 402 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ r ∈ sS_ukKeep, t1.regs r = t.regs r) ∧
      t1.regs 1086 = some (w32 x) ∧ t1.regs 1059 = some (.bits 16 4) ∧
      t1.regs 1801 = some (w32 (shl row 8)) ∧ t1.regs 1087 = some (w32 (add32 c0 (shl row 8)))
      := by
  rw [sS_execPath_next_setReg hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_83, Paths1.path_entry_84, Paths1.path_entry_85,
      Paths1.path_entry_86, Paths1.path_entry_87]
    simp only [List.cons_append, List.nil_append]
    pcc_sel [hpc, hsub, hacc, hrow, hc0, h1798, h103, pcc_arith, r32, i32, b32, b64]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [sS_ukKeep, startRegList, List.cons_append, List.nil_append,
        List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
        PTX.V5.Tactics.reduceToRegsOver]
    · pcc_post [w32]
    · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
    · pcc_post [w32, shl, r32, pcc_arith]
    · pcc_post [w32, shl, add32, r32, pcc_arith]

private def sS_ukKeep2 : List Nat := sS_ukKeep ++ [1086, 1087, 1801, 1059]


private theorem sS_intDiv_u_0_16 : intDiv .u 32 (truncBits 32 0#64)
    (truncBits 32 16#64) = .ok 0 := by
  rfl

private theorem sS_uk_u2 {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 402) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (h1059 : t.regs 1059 = some (.bits 16 4)) (h1798 : t.regs 1798 = some (b32 16))
    (h7296 : t.regs 7296 = some (b64 16)) :
    ∃ t1, execPath Assumptions.all L g (Paths1.path_entry_88 ++ Paths1.path_entry_89) t =
        some t1 ∧ t1.pc = 415 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ r ∈ sS_ukKeep2, t1.regs r = t.regs r) ∧ t1.regs 1059 = some (.bits 16 4) ∧
      t1.regs 9534 = some (b64 0) := by
  rw [execPath_over hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_88, Paths1.path_entry_89]
    simp only [List.cons_append, List.nil_append]
    rw [execPath_core_eq (by decide +kernel)]
    iterate 9 pcc_unroll_step [hpc, hsub, hacc, h1059, h1798, h7296, pcc_arith, r32, i32, b32,
      b64, w32, w64, decide_true, decide_false]
    simp only [truncBits, BitVec.reduceToNat, BitVec.reduceAnd, Nat.reducePow, Nat.reduceMod,
      BitVec.reduceSub, Nat.reduceLeDiff, BitVec.reduceHShiftLeft, ↓reduceIte, Nat.one_mul,
      BitVec.toNat_ofNat, decide_false, ne_eq, not_true_eq_false, Nat.cast_zero]
    apply sS_execPath_cons_div_u32_ok rfl rfl
    · simp only [PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver, bind, Except.bind,
        pure, Except.pure]; rfl
    · simp only [PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver, bind, Except.bind,
        pure, Except.pure, h1798, b32]; rfl
    · exact sS_intDiv_u_0_16
    · pcc_sel []
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    · pcc_post [h1059]
    · pcc_post [b64]

private theorem sS_uk_A {L : Launch} {g : Nat} {t : TState} {x : BitVec 64}
    (hpc : t.pc = 385) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    {row c0 : BitVec 64}
    (hrow : t.regs 7168 = some (w32 row)) (hc0 : t.regs 1799 = some (w32 c0))
    (h1798 : t.regs 1798 = some (b32 16)) (h103 : t.regs 103 = some (.pred false))
    (h7296 : t.regs 7296 = some (b64 16)) :
    ∃ t1, execPath Assumptions.all L g (Paths1.path_entry_83 ++ Paths1.path_entry_84 ++
        Paths1.path_entry_85 ++ Paths1.path_entry_86 ++ Paths1.path_entry_87 ++
        Paths1.path_entry_87 ++ Paths1.path_entry_87 ++
        (Paths1.path_entry_88 ++ Paths1.path_entry_89)) (PTX.next (setReg t 1086 (w32 x))) =
        some t1 ∧ t1.pc = 415 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ r ∈ sS_ukKeep, t1.regs r = t.regs r) ∧
      t1.regs 1086 = some (w32 x) ∧ t1.regs 1059 = some (.bits 16 4) ∧
      t1.regs 1801 = some (w32 (shl row 8)) ∧
      t1.regs 1087 = some (w32 (add32 c0 (shl row 8))) ∧ t1.regs 9534 = some (b64 0) := by
  obtain ⟨t1, hx1, hpc1, hf1, hs1, ha1, hk1, h1086, h1059, h1801, h1087⟩ :=
    sS_uk_u1 (L := L) (g := g) (x := x) hpc hflt hsub hacc hrow hc0 h1798 h103
  obtain ⟨t2, hx2, hpc2, hf2, hs2, ha2, hk2, h1059', h9534⟩ :=
    sS_uk_u2 (L := L) (g := g) hpc1 hf1 hs1 ha1 h1059
      ((hk1 _ (by decide)).trans h1798) ((hk1 _ (by decide)).trans h7296)
  refine ⟨t2, ?_, hpc2, hf2, hs2, ha2, fun r hr => (hk2 r (by
    simp only [sS_ukKeep2, List.mem_append]; exact .inl hr)).trans (hk1 r hr),
    (hk2 _ (by decide)).trans h1086, h1059',
    (hk2 _ (by decide)).trans h1801, (hk2 _ (by decide)).trans h1087, h9534⟩
  rw [execPath_append, hx1, Option.bind_some, hx2]

private theorem sS_uk_req_regs :
    dstRegAt 290 = 7168 ∧ dstRegAt 291 = 7169 ∧ dstRegAt 178 = 7170 ∧ dstRegAt 384 = 7516 ∧
    dstRegAt 381 = 1799 ∧ dstRegAt 383 = 1085 ∧ dstRegAt 355 = 7296 ∧ dstRegAt 378 = 7297 ∧
    dstRegAt 357 = 1081 ∧ dstRegAt 359 = 1082 ∧ dstRegAt 366 = 1083 ∧ dstRegAt 370 = 1084 ∧
    dstRegAt 180 = 1073 ∧ dstRegAt 193 = 64 ∧ dstRegAt 376 = 1798 ∧ dstRegAt 377 = 103 := by
  decide +kernel

private theorem sS_uk_setup {p : Params} {L : Launch} {g : Nat} {V' : V} {t : TState}
    (h1087 : t.regs 1087 = some (w32 (add32 V'.sc.c0 V'.su.r741)))
    (h1086 : t.regs 1086 = some (w32 V'.ukw)) (h7169 : t.regs 7169 = some (w32 V'.co.head))
    (h7170 : t.regs 7170 = some (w32 (chosen V'.sc))) (h7296 : t.regs 7296 = some (b64 16))
    (h7299 : t.regs 7299 = some (w64 V'.su.rd11)) (h7300 : t.regs 7300 = some (w64 V'.su.rd12))
    (h7301 : t.regs 7301 = some (w64 V'.su.rd13)) (h1088 : t.regs 1088 = some (w32 V'.su.r28))
    (h1089 : t.regs 1089 = some (w32 V'.su.r29))
    (h1090 : t.regs 1090 = some (w32 (max32 V'.su.r29 (i32 0))))
    (h121 : t.regs 121 = some (.pred V'.su.p119)) (h1091 : t.regs 1091 = some (w32 V'.su.r31))
    (h1092 : t.regs 1092 = some (w32 V'.su.r32)) (h1093 : t.regs 1093 = some (w32 (i32 1)))
    (h1094 : t.regs 1094 = some (w32 (i32 3))) (h1095 : t.regs 1095 = some (w32 V'.su.r35))
    (h7302 : t.regs 7302 = some (b64 1))
    (h1081 : t.regs 1081 = some (w32 (andi (shru (tidW L g) 3) 7)))
    (h1082 : t.regs 1082 = some (w32 (andi (shl (tidW L g) 3) 56)))
    (h1083 : t.regs 1083 = some (w32 (swz (addi (rowBase L g) 68608))))
    (h1084 : t.regs 1084 = some (w32 (swz (addi (rowBase L g) 69632))))
    (h1073 : t.regs 1073 = some (w32 (laneW L g)))
    (h64 : t.regs 64 = some (.pred (skipFirst p L g))) :
    SetupRegs p L g V' t := by
  simp only [SetupRegs, rSetup_eq]
  exact ⟨h1087, h1086, h7169, h7170, h7296, h7299, h7300, h7301, h1088, h1089, h1090, h121,
    h1091, h1092, h1093, h1094, h1095, h7302, h1081, h1082, h1083, h1084, h1073, h64⟩

private def sS_ukPA : List (Nat × Instr) := Paths1.path_entry_83 ++ Paths1.path_entry_84 ++
  Paths1.path_entry_85 ++ Paths1.path_entry_86 ++ Paths1.path_entry_87 ++
  Paths1.path_entry_87 ++ Paths1.path_entry_87 ++ (Paths1.path_entry_88 ++ Paths1.path_entry_89)

private theorem sS_uk_AB {p : Params} {L : Launch} {g w : Nat} {v : V} {t : TState} {x : BitVec 64}
    (hpc : t.pc = 385) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hst : StartRegs p L g w t) (h1798 : t.regs 1798 = some (b32 16))
    (h103 : t.regs 103 = some (.pred false)) (hrow : t.regs 7168 = some (w32 v.co.row))
    (hhead : t.regs 7169 = some (w32 v.co.head))
    (hch : t.regs 7170 = some (w32 (chosen v.sc)))
    (hc0 : t.regs 1799 = some (w32 v.sc.c0))
    (hc01 : t.regs 1085 = some (w32 (sub32 v.sc.c0 v.sc.c1)))
    (h16 : t.regs 7296 = some (b64 16))
    (hrd9 : t.regs 7297 = some (MemExt.same.extendBits 64
      (cvtIntBits false .s 64 .s 32 (r32 (chosen v.sc)))))
    (h1081 : t.regs 1081 = some (w32 (andi (shru (tidW L g) 3) 7)))
    (h1082 : t.regs 1082 = some (w32 (andi (shl (tidW L g) 3) 56)))
    (h1083 : t.regs 1083 = some (w32 (swz (addi (rowBase L g) 68608))))
    (h1084 : t.regs 1084 = some (w32 (swz (addi (rowBase L g) 69632))))
    (hlane : t.regs 1073 = some (w32 (laneW L g)))
    (hsk : t.regs 64 = some (.pred (skipFirst p L g))) :
    ∃ t1 t2, execPath Assumptions.all L g sS_ukPA (PTX.next (setReg t 1086 (Value.bits 32 x)))
        = some t1 ∧ execPath Assumptions.all L g Paths1.path_entry_91 t1 = some t2 ∧
      t2.pc = 488 ∧ t2.fault = none ∧ t2.sub = 0 ∧ t2.acc = [] ∧ StartRegs p L g w t2 ∧
      SetupRegs p L g (withSetup p L g { v with ukw := x }) t2 ∧
      t2.regs 772 = some (.pred true) ∧ t2.regs 7172 = some (w32 (i32 0)) := by
  obtain ⟨h7505, h7504, h7494, h7492, h7498, h7496⟩ :
      t.regs 7505 = some (b64 p.pageTableStride) ∧ t.regs 7504 = some (b64 p.pageTableBase) ∧
      t.regs 7494 = some (b64 p.kLayout.headStride) ∧
      t.regs 7492 = some (b64 p.kLayout.base) ∧
      t.regs 7498 = some (b64 p.vLayout.headStride) ∧
      t.regs 7496 = some (b64 p.vLayout.base) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h5, -, h2, -, h9, -, h7, -, -, -, h15, h14,
      -⟩ := hst
    simp only [rStart_eq] at *
    exact ⟨h14, h15, h2, h5, h7, h9⟩
  obtain ⟨t1, hxA, hpc1, hf1, hs1, ha1, hkA, h1086, h1059, h1801, h1087, h9534⟩ :=
    sS_uk_A (L := L) (g := g) (x := x) hpc hflt hsub hacc hrow hc0 h1798 h103 h16
  obtain ⟨t2, hxB, hpc2, hf2, hs2, ha2, hkB, h7299, h7300, h7301, h1088, h1089, h1090,
    h121, h1091, h1092, h1093, h1094, h1095, h7302, h7172, h772⟩ :=
    sS_uk_B (L := L) (g := g) (rd9 := sext (chosen v.sc)) hpc1 hf1 hs1 ha1
      ((hkA _ (by decide +kernel)).trans hhead) h9534 h1059
      ((hkA _ (by decide +kernel)).trans h7505)
      ((hkA _ (by decide +kernel)).trans hrd9) ((hkA _ (by decide +kernel)).trans h7504)
      ((hkA _ (by decide +kernel)).trans h7494) ((hkA _ (by decide +kernel)).trans h7492)
      ((hkA _ (by decide +kernel)).trans h7498) ((hkA _ (by decide +kernel)).trans h7496)
      h1086 h1801 ((hkA _ (by decide +kernel)).trans hc01)
      ((hkA _ (by decide +kernel)).trans h1081) ((hkA _ (by decide +kernel)).trans h1082)
  have FA : ∀ r ∈ sS_ukK1, r ∈ sS_ukKeep → t2.regs r = t.regs r := fun r hr hr' =>
    (hkB r hr).trans (hkA r hr')
  refine ⟨t1, t2, hxA, hxB, hpc2, hf2, hs2, ha2, startRegs_frame hst (fun r hr =>
    FA r (by simp [sS_ukK1, hr]) (by simp [sS_ukKeep, hr])), ?_, h772, h7172⟩
  exact sS_uk_setup ((hkB _ (by decide +kernel)).trans h1087)
    ((hkB _ (by decide +kernel)).trans h1086)
    (FA _ (by decide +kernel) (by decide +kernel) |>.trans hhead)
    (FA _ (by decide +kernel) (by decide +kernel) |>.trans hch)
    (FA _ (by decide +kernel) (by decide +kernel) |>.trans h16) h7299 h7300 h7301 h1088 h1089
    h1090 h121 h1091 h1092 h1093 h1094 h1095 h7302
    (FA _ (by decide +kernel) (by decide +kernel) |>.trans h1081)
    (FA _ (by decide +kernel) (by decide +kernel) |>.trans h1082)
    (FA _ (by decide +kernel) (by decide +kernel) |>.trans h1083)
    (FA _ (by decide +kernel) (by decide +kernel) |>.trans h1084)
    (FA _ (by decide +kernel) (by decide +kernel) |>.trans hlane)
    (FA _ (by decide +kernel) (by decide +kernel) |>.trans hsk)

private theorem sS_uk_setupK {p : Params} {L : Launch} {g : Nat} {V' : V} {t t' : TState}
    (h : SetupRegs p L g V' t) (hk : ∀ r ∈ sS_ukK11, t'.regs r = t.regs r) :
    SetupRegs p L g V' t' :=
  setupRegs_frame h (fun r hr => hk r (List.all_eq_true.mp
    (by decide +kernel : setupRegList.all (fun r => decide (r ∈ sS_ukK11))) r hr
    |> of_decide_eq_true))

private theorem sS_uk_startK {p : Params} {L : Launch} {g w : Nat} {t t' : TState}
    (h : StartRegs p L g w t) (hk : ∀ r ∈ sS_ukK11, t'.regs r = t.regs r) :
    StartRegs p L g w t' :=
  startRegs_frame h (fun r hr => hk r (List.all_eq_true.mp
    (by decide +kernel : startRegList.all (fun r => decide (r ∈ sS_ukK11))) r hr
    |> of_decide_eq_true))

private theorem sS_uk_brSt {p : Params} {L : Launch} {g w : Nat} {V' : V} {t3 : TState}
    (hpc3 : t3.pc = 500) (hf3 : t3.fault = none) (hs3 : t3.sub = 0) (ha3 : t3.acc = [])
    (hst3 : StartRegs p L g w t3) (hsu3 : SetupRegs p L g V' t3)
    (h122 : t3.regs 122 = some (.pred true)) (h7172 : t3.regs 7172 = some (w32 (i32 0)))
    (h4 : t3.regs 4 = some (.pred true))
    (h1096 : t3.regs 1096 = some (w32 (row0 p L g V' .prime 0)))
    (h1097 : t3.regs 1097 = some (w32 (pgIdx (row0 p L g V' .prime 0))))
    (h7173 : t3.regs 7173 = some (w32 (i32 0))) :
    ∃ t4, execPath Assumptions.all L g (Paths1.path_entry_92.drop 12 ++ Paths1.path_entry_94)
        t3 = some t4 ∧ AtD p L g w (D.mk' (.pgSt .prime 0) { V' with pw := i32 0 }) t4 := by
  have h7295 : t3.regs 7295 = some (b64 (L.localBase + 96)) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h23, -⟩ := hst3
    simpa only [rStart_eq] using h23
  obtain ⟨t4, hxD, hpc4, hf4, hs4, ha4, hkD, h7532, h7533⟩ :=
    sS_ukD2St (L := L) (g := g) hpc3 hf3 hs3 ha3 h122 h7172 h7295
  refine ⟨t4, hxD, by simpa [Site.pc] using hpc4, hf4, by simpa using hs4,
    by simpa [accOf] using ha4, sS_uk_startK hst3 hkD, sS_uk_setupK hsu3 hkD, nofun, nofun, ?_⟩
  unfold PgRegsAt
  dsimp only
  exact ⟨(hkD _ (by decide +kernel)).trans h7172, (hkD _ (by decide +kernel)).trans h4,
    (hkD _ (by decide +kernel)).trans h1096, (hkD _ (by decide +kernel)).trans h1097,
    fun h => absurd h (by decide),
    fun _ => ⟨(hkD _ (by decide +kernel)).trans h7173, h7532, h7533⟩,
    fun h => absurd h (by decide)⟩

private theorem sS_uk_brLd {p : Params} {L : Launch} {g w : Nat} {V' : V} {t3 : TState}
    (hpc3 : t3.pc = 500) (hf3 : t3.fault = none) (hs3 : t3.sub = 0) (ha3 : t3.acc = [])
    (hst3 : StartRegs p L g w t3) (hsu3 : SetupRegs p L g V' t3)
    (h122 : t3.regs 122 = some (.pred false)) (h7172 : t3.regs 7172 = some (w32 (i32 0)))
    (h4 : t3.regs 4 = some (.pred true))
    (h1096 : t3.regs 1096 = some (w32 (row0 p L g V' .prime 0)))
    (h1097 : t3.regs 1097 = some (w32 (pgIdx (row0 p L g V' .prime 0)))) :
    ∃ t4, execPath Assumptions.all L g (Paths1.path_entry_92.drop 12 ++ Paths1.path_entry_93)
        t3 = some t4 ∧ AtD p L g w (D.mk' (.pgLd .prime 0) V') t4 := by
  have h7299 : t3.regs 7299 = some (w64 V'.su.rd11) := by
    obtain ⟨-, -, -, -, -, h, -⟩ := hsu3
    simpa only [rSetup_eq] using h
  obtain ⟨t4, hxD, hpc4, hf4, hs4, ha4, hkD, h7531⟩ :=
    sS_ukD2Ld (L := L) (g := g) hpc3 hf3 hs3 ha3 h122 h1097 h7299
  refine ⟨t4, hxD, by simpa [Site.pc] using hpc4, hf4, by simpa using hs4,
    by simpa [accOf] using ha4, sS_uk_startK hst3 hkD, sS_uk_setupK hsu3 hkD, nofun, nofun, ?_⟩
  unfold PgRegsAt
  dsimp only
  exact ⟨(hkD _ (by decide +kernel)).trans h7172, (hkD _ (by decide +kernel)).trans h4,
    (hkD _ (by decide +kernel)).trans h1096, (hkD _ (by decide +kernel)).trans h1097,
    fun _ => h7531, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

private theorem sS_uk_pathA : checkCodeTable kernel (sS_ukPA ++ Paths1.path_entry_91 ++
    Paths1.path_entry_92) := by
  refine Step.checkCodeTable_append (Step.checkCodeTable_append ?_
    Paths1.path_entry_91_ok) Paths1.path_entry_92_ok
  dsimp only [sS_ukPA]
  exact Step.checkCodeTable_append (Step.checkCodeTable_append (Step.checkCodeTable_append
    (Step.checkCodeTable_append (Step.checkCodeTable_append (Step.checkCodeTable_append
    (Step.checkCodeTable_append Paths1.path_entry_83_ok Paths1.path_entry_84_ok)
    Paths1.path_entry_85_ok) Paths1.path_entry_86_ok) Paths1.path_entry_87_ok)
    Paths1.path_entry_87_ok) Paths1.path_entry_87_ok)
    (Step.checkCodeTable_append Paths1.path_entry_88_ok Paths1.path_entry_89_ok)

private theorem sS_uk_split (P : List (Nat × Instr)) : sS_ukPA ++ Paths1.path_entry_91 ++
    Paths1.path_entry_92 ++ P = sS_ukPA ++ Paths1.path_entry_91 ++
    Paths1.path_entry_92.take 12 ++ (Paths1.path_entry_92.drop 12 ++ P) := by
  simp only [List.append_assoc]
  rw [← List.append_assoc (List.take 12 _), List.take_append_drop]

private theorem sS_stepAt_uk_of {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2}
    (hx : ∀ t, AtD p L g w ⟨.uk, v, 0⟩ t →
      t.regs 1798 = some (b32 16) ∧ t.regs 103 = some (.pred false)) :
    SAt (code p L g w) ⟨.uk, v, k⟩ := by
  refine sAt_of_post Shard1.code_load_4 rfl rfl ?_
  intro t e u hat hinv hf
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  obtain ⟨h1798, h103⟩ := hx t hat
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  simp only [accOf] at hacc
  simp only [SiteRegs, sS_uk_req_regs] at hsr
  obtain ⟨hrow, hhead, hch, hadr, hc0, hc01, h16, hrd9, h1081, h1082, h1083, h1084, hlane,
    hsk, -, -⟩ := hsr
  simp only [Site.pc] at hpc
  dsimp only [Shard1.instr_load_4] at hf
  obtain ⟨bs, he, hcont⟩ := sS_fires_load32_cont hf (by simpa using hsub) hacc hadr
  cases hrb : rebuild 3 bs with
  | error f =>
    rw [hrb] at hcont
    exact .fault (by simp [code, succ, he, hrb]) (by rw [hcont])
  | ok val =>
    rw [hrb] at hcont; subst hcont
    cases val with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        obtain ⟨t1, t2, hxA, hxB, hpc2, hf2, hs2, ha2, hst2, hsu2, h772, h7172⟩ :=
          sS_uk_AB (v := v) (x := x) hpc hflt (by simpa using hsub) hacc hst h1798 h103 hrow
            hhead hch hc0 hc01 h16 hrd9 h1081 h1082 h1083 h1084 hlane hsk
        have hsu2' := hsu2
        simp only [SetupRegs, rSetup_eq] at hsu2'
        obtain ⟨-, h1086, -, -, -, -, -, -, -, -, -, -, -, -, h1093, h1094, h1095, h7302, -⟩ :=
          hsu2'
        obtain ⟨t3, hxC, hpc3, hf3, hs3, ha3, hkC, h4, h1096, h1097, h122, h7173⟩ :=
          sS_ukD1 (L := L) (g := g) hpc2 hf2 hs2 ha2 h772 h7172 h1095 h7302 h1093 h1094 h1086
        have hst3 := startRegs_frame hst2 (fun r hr => hkC r (List.all_eq_true.mp
          (by decide +kernel : startRegList.all (fun r => decide (r ∈ sS_ukK10))) r hr
          |> of_decide_eq_true))
        have hsu3 := setupRegs_frame hsu2 (fun r hr => hkC r (List.all_eq_true.mp
          (by decide +kernel : setupRegList.all (fun r => decide (r ∈ sS_ukK10))) r hr
          |> of_decide_eq_true))
        have h7172' := (hkC _ (by decide +kernel)).trans h7172
        have hn : (code p L g w).next ⟨.uk, v, 0⟩ e = some (some (pgEnter p L g
            (D.mk' .uk (withSetup p L g { v with ukw := x })) .prime 0)) := by
          simp [code, succ, he, hrb, word32]
        have h122' : t3.regs 122 = some (.pred (rowCond p L g
            (withSetup p L g { v with ukw := x }) .prime 0)) := h122
        have hx3 : execPath Assumptions.all L g (sS_ukPA ++ Paths1.path_entry_91 ++
            Paths1.path_entry_92.take 12) (PTX.next (setReg t 1086 (Value.bits 32 x))) =
            some t3 := by
          rw [execPath_append, execPath_append, hxA, Option.bind_some, hxB, Option.bind_some,
            hxC]
        cases hrc : rowCond p L g (withSetup p L g { v with ukw := x }) .prime 0 with
        | true =>
          rw [hrc] at h122'
          obtain ⟨t4, hxD, hat4⟩ := sS_uk_brSt hpc3 hf3 hs3 ha3 hst3 hsu3 h122' h7172' h4 h1096
            h1097 h7173
          refine .lands (path := sS_ukPA ++ Paths1.path_entry_91 ++ Paths1.path_entry_92 ++
            Paths1.path_entry_94) (C := code p L g w) (d' := D.mk' (.pgSt .prime 0)
              { withSetup p L g { v with ukw := x } with pw := i32 0 })
            (by rw [hn]; simp [pgEnter, hrc]) (Step.checkCodeTable_append sS_uk_pathA
              Paths1.path_entry_94_ok) ⟨t4, ?_, hat4, .inl rfl⟩
          rw [sS_uk_split, execPath_append, hx3, Option.bind_some, hxD]
        | false =>
          rw [hrc] at h122'
          obtain ⟨t4, hxD, hat4⟩ := sS_uk_brLd hpc3 hf3 hs3 ha3 hst3 hsu3 h122' h7172' h4 h1096
            h1097
          refine .lands (path := sS_ukPA ++ Paths1.path_entry_91 ++ Paths1.path_entry_92 ++
            Paths1.path_entry_93) (C := code p L g w) (d' := D.mk' (.pgLd .prime 0)
              (withSetup p L g { v with ukw := x }))
            (by rw [hn]; simp [pgEnter, hrc]) (Step.checkCodeTable_append sS_uk_pathA
              Paths1.path_entry_93_ok) ⟨t4, ?_, hat4, .inl rfl⟩
          rw [sS_uk_split, execPath_append, hx3, Option.bind_some, hxD]
      · exact .stop (by simp [code, succ, he, hrb, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, hrb, word32])

theorem stepAt_uk {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.uk, v, k⟩ :=
  sS_stepAt_uk_of fun t hat => by
    obtain ⟨-, -, -, -, -, hsr⟩ := hat
    simp only [SiteRegs, sS_uk_req_regs] at hsr
    exact ⟨hsr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩


private theorem sP_regs_eq :
    dstRegAt 486 = 7172 ∧ dstRegAt 488 = 4 ∧ dstRegAt 490 = 1096 ∧ dstRegAt 497 = 1097 ∧
    dstRegAt 502 = 7531 ∧ dstRegAt 499 = 7173 ∧ dstRegAt 504 = 7532 ∧ dstRegAt 505 = 7533 ∧
    dstRegAt 507 = 7534 ∧ dstRegAt 510 = 1847 ∧
    dstRegAt 921 = 8 ∧ dstRegAt 919 = 7175 ∧ dstRegAt 918 = 1118 ∧ dstRegAt 929 = 1120 ∧
    dstRegAt 936 = 1121 ∧ dstRegAt 945 = 7650 ∧ dstRegAt 938 = 7176 ∧ dstRegAt 947 = 7651 ∧
    dstRegAt 948 = 7652 ∧ dstRegAt 950 = 7653 ∧ dstRegAt 952 = 1975 ∧
    dstRegAt 1401 = 11 ∧ dstRegAt 1399 = 7182 ∧ dstRegAt 1398 = 1148 ∧ dstRegAt 1403 = 1149 ∧
    dstRegAt 1410 = 1150 ∧ dstRegAt 1415 = 7765 ∧ dstRegAt 1412 = 7183 ∧ dstRegAt 1417 = 7766 ∧
    dstRegAt 1418 = 7767 ∧ dstRegAt 1420 = 7768 ∧ dstRegAt 1422 = 2137 := by
  decide +kernel

private theorem sP_sub_mul16 (r0 r1 : BitVec 64) :
    truncBits 32 (truncBits 32 r0 -
      truncBits 32 (truncBits 32 r1 * truncBits 32 (truncBits 64 16#64))) =
      sub32 r0 (mul32 r1 (i32 16)) := by
  simp only [sub32, mul32, r32, truncBits_idem]; rfl

private theorem sP_sub_mul (r0 r1 c : BitVec 64) :
    truncBits 32 (truncBits 32 r0 - truncBits 32 (truncBits 32 r1 * truncBits 32 c)) =
      sub32 r0 (mul32 r1 c) := by
  simp only [sub32, mul32, r32, truncBits_idem]

private theorem sP_fixed_over {m : List (Nat × Value)} {base : Nat → Option Value}
    (h : packetFixedRegs.all (freshFrom (m.map Prod.fst)) = true := by
      simp only [List.map_cons, List.map_nil]; decide +kernel) :
    ∀ r ∈ packetFixedRegs, toRegsOver m base r = base r :=
  fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp h r hr)

private theorem sP_stepAt_pgSt_prime {p : Params} {L : Launch} {g w : Nat} {it : Fin 2} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.pgSt .prime it, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_store_0) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, -, -, hpg⟩ := hat
  simp only [PgRegsAt, sP_regs_eq] at hpg
  obtain ⟨h486, h488, h490, h497, -, h1, -⟩ := hpg
  obtain ⟨h499, h504, h505⟩ := h1 (by decide)
  have hsub0 : t.sub = 0 := by rw [hsub, hk0]; rfl
  dsimp only [Shard1.instr_store_0] at hf
  rcases fires_st_local_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl
    (.inl rfl) rfl rfl rfl hsub0 h505 h499 with ⟨v', -, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    have h7294 : t.regs 7294 = some (b64 (L.localBase + 64)) := by
      have := hst.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at this; exact this
    have h7296 : t.regs 7296 = some (b64 16) := by
      have := hsu.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
    refine PostS.lands (d' := D.mk' (.rwSt .prime it) v) (by simp [code, succ])
      Paths1.path_entry_95_ok ?_
    rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
    simp only [Site.pc] at hpc hft hsub0 hacc
    subst hpc hft hsub0
    dsimp only at h486 h488 h490 h497 h499 h504 h505 h7294 h7296 hst hsu
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · simp only [afterStore, List.length_singleton, Nat.zero_add, Nat.lt_irrefl, ↓reduceIte]
      rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_95]
      pcc_loader [h7294, h504, h7296, h497, h490]
    · refine ⟨rfl, rfl, rfl, by simp [hacc, hk0, accOf], startRegs_over hst, ?_⟩
      refine ⟨setupRegs_over hsu, ?_, ?_, ?_⟩
      · intro h; cases h
      · intro h; cases h
      simp only [PgRegsAt, sP_regs_eq]
      refine ⟨?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_⟩,
        fun _ => ⟨?_, ?_⟩⟩
      all_goals first
        | (pcc_post [h486, h488, h490, h497, h499, h504, h505]; done)
        | (pcc_read_eval []; simp only [w32, sP_sub_mul16])
  · cases hu

private theorem sP_stepAt_pgSt_warm {p : Params} {L : Launch} {g w : Nat} {it : Fin 2} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.pgSt .warm it, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_store_4) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, hwr, -, hpg⟩ := hat
  have hW := hwr rfl
  simp only [PgRegsAt, sP_regs_eq] at hpg
  obtain ⟨h921, h919, h918, h929, h936, -, h1, -⟩ := hpg
  obtain ⟨h938, h947, h948⟩ := h1 (by decide)
  have hsub0 : t.sub = 0 := by rw [hsub, hk0]; rfl
  dsimp only [Shard1.instr_store_4] at hf
  rcases fires_st_local_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl
    (.inl rfl) rfl rfl rfl hsub0 h948 h938 with ⟨v', -, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    have h7294 : t.regs 7294 = some (b64 (L.localBase + 64)) := by
      have := hst.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at this; exact this
    have h1663 : t.regs 1663 = some (b32 16) := by
      have := hst.2.2.2.1; simp only [rStart_eq] at this; exact this
    refine PostS.lands (d' := D.mk' (.rwSt .warm it) v) (by simp [code, succ])
      Paths1.path_entry_206_ok ?_
    rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
    simp only [Site.pc] at hpc hft hsub0 hacc
    subst hpc hft hsub0
    dsimp only at h921 h919 h918 h929 h936 h938 h947 h948 h7294 h1663 hst hsu hW
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · simp only [afterStore, List.length_singleton, Nat.zero_add, Nat.lt_irrefl, ↓reduceIte]
      rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_206]
      pcc_loader [h7294, h947, h1663, h936, h929]
    · refine ⟨rfl, rfl, rfl, by simp [hacc, hk0, accOf], startRegs_over hst, ?_⟩
      refine ⟨setupRegs_over hsu, fun _ => warmRegs_frame hW sP_fixed_over, ?_, ?_⟩
      · intro h; cases h
      simp only [PgRegsAt, sP_regs_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_⟩,
        fun _ => ⟨?_, ?_⟩⟩
      all_goals first
        | (pcc_post [h921, h919, h918, h929, h936, h938, h947, h948]; done)
        | (pcc_read_eval []; simp only [w32, sP_sub_mul])
  · cases hu

private theorem sP_stepAt_pgSt_steady {p : Params} {L : Launch} {g w : Nat} {it : Fin 2} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.pgSt .steady it, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_store_8) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, -, hsr, hpg⟩ := hat
  have hS := hsr rfl
  simp only [PgRegsAt, sP_regs_eq] at hpg
  obtain ⟨h1401, h1399, h1398, h1403, h1410, -, h1, -⟩ := hpg
  obtain ⟨h1412, h1417, h1418⟩ := h1 (by decide)
  have hsub0 : t.sub = 0 := by rw [hsub, hk0]; rfl
  dsimp only [Shard1.instr_store_8] at hf
  rcases fires_st_local_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl
    (.inl rfl) rfl rfl rfl hsub0 h1418 h1412 with ⟨v', -, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    have h7294 : t.regs 7294 = some (b64 (L.localBase + 64)) := by
      have := hst.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at this; exact this
    have h1663 : t.regs 1663 = some (b32 16) := by
      have := hst.2.2.2.1; simp only [rStart_eq] at this; exact this
    refine PostS.lands (d' := D.mk' (.rwSt .steady it) v) (by simp [code, succ])
      Paths1.path_entry_311_ok ?_
    rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
    simp only [Site.pc] at hpc hft hsub0 hacc
    subst hpc hft hsub0
    dsimp only at h1401 h1399 h1398 h1403 h1410 h1412 h1417 h1418 h7294 h1663 hst hsu hS
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · simp only [afterStore, List.length_singleton, Nat.zero_add, Nat.lt_irrefl, ↓reduceIte]
      rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_311]
      pcc_loader [h7294, h1417, h1663, h1410, h1403]
    · refine ⟨rfl, rfl, rfl, by simp [hacc, hk0, accOf], startRegs_over hst, ?_⟩
      refine ⟨setupRegs_over hsu, ?_, fun _ => steadyRegs_frame hS sP_fixed_over, ?_⟩
      · intro h; cases h
      simp only [PgRegsAt, sP_regs_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_⟩,
        fun _ => ⟨?_, ?_⟩⟩
      all_goals first
        | (pcc_post [h1401, h1399, h1398, h1403, h1410, h1412, h1417, h1418]; done)
        | (pcc_read_eval []; simp only [w32, sP_sub_mul])
  · cases hu


private theorem sP_update_over (regs : Nat → Option Value) (r : Nat) (x : Value) :
    Function.update regs r (some x) = toRegsOver [(r, x)] regs := by
  funext y; by_cases h : y = r <;> simp [Function.update, toRegsOver, h]

private theorem sP_stepAt_pgLd_prime {p : Params} {L : Launch} {g w : Nat} {it : Fin 2} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.pgLd .prime it, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_load_5) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, -, -, hpg⟩ := hat
  simp only [PgRegsAt, sP_regs_eq] at hpg
  obtain ⟨h486, h488, h490, h497, h0, -, -⟩ := hpg
  have h502 := h0 rfl
  have hsub0 : t.sub = 0 := by rw [hsub, hk0]; rfl
  dsimp only [Shard1.instr_load_5] at hf
  rcases fires_ld_global_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsub0
    h502 with ⟨bs, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    cases hrb : rebuild 3 bs with
    | error f =>
      exact PostS.fault (f := f) (by simp [code, succ, he, hrb]) (by simp [afterLoad, hrb])
    | ok val =>
      cases val with
      | bits bw x =>
        by_cases hbw : bw = 32
        · subst hbw
          have h7295 : t.regs 7295 = some (b64 (L.localBase + 96)) := by
            have := hst.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at this; exact this
          refine PostS.lands (d' := D.mk' (.pgSt .prime it) { v with pw := x })
            (by simp [code, succ, he, hrb, word32]) Paths1.path_entry_94_ok ?_
          rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
          simp only [Site.pc] at hpc hft hsub0 hacc
          have hacc0 : acc = [] := by simp [hacc, hk0, accOf]
          subst hpc hft hsub0 hacc0
          dsimp only at h486 h488 h490 h497 h7295 hst hsu
          apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
          · simp only [afterLoad, hrb, List.length_singleton, Nat.zero_add, Nat.lt_irrefl,
              ↓reduceIte, setRegs, setReg, List.nil_append, sP_update_over]
            dsimp only [Paths1.path_entry_94]
            pcc_loader [h7295, h486]
          · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
            refine ⟨setupRegs_over hsu, ?_, ?_, ?_⟩
            · intro h; cases h
            · intro h; cases h
            simp only [PgRegsAt, sP_regs_eq]
            refine ⟨?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_⟩,
              fun h => absurd h (by decide)⟩
            all_goals first
              | (pcc_post [h486, h488, h490, h497]; done)
              | (pcc_read_eval []
                 simp only [w64, add64, r64, lb, wideU4, mulWide, r32, i32, truncBits_idem,
                   Nat.reduceMul]
                 try rfl)
        · exact PostS.stop (by simp [code, succ, he, hrb, word32, hbw])
      | _ => exact PostS.stop (by simp [code, succ, he, hrb, word32])
  · cases hu

private theorem sP_stepAt_pgLd_warm {p : Params} {L : Launch} {g w : Nat} {it : Fin 2} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.pgLd .warm it, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_load_14) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, hwr, -, hpg⟩ := hat
  have hW := hwr rfl
  simp only [PgRegsAt, sP_regs_eq] at hpg
  obtain ⟨h921, h919, h918, h929, h936, h0, -, -⟩ := hpg
  have h945 := h0 rfl
  have hsub0 : t.sub = 0 := by rw [hsub, hk0]; rfl
  dsimp only [Shard1.instr_load_14] at hf
  rcases fires_ld_global_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsub0
    h945 with ⟨bs, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    cases hrb : rebuild 3 bs with
    | error f =>
      exact PostS.fault (f := f) (by simp [code, succ, he, hrb]) (by simp [afterLoad, hrb])
    | ok val =>
      cases val with
      | bits bw x =>
        by_cases hbw : bw = 32
        · subst hbw
          have h7295 : t.regs 7295 = some (b64 (L.localBase + 96)) := by
            have := hst.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at this; exact this
          refine PostS.lands (d' := D.mk' (.pgSt .warm it) { v with pw := x })
            (by simp [code, succ, he, hrb, word32]) Paths1.path_entry_205_ok ?_
          rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
          simp only [Site.pc] at hpc hft hsub0 hacc
          have hacc0 : acc = [] := by simp [hacc, hk0, accOf]
          subst hpc hft hsub0 hacc0
          dsimp only at h921 h919 h918 h929 h936 h7295 hst hsu hW
          apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
          · simp only [afterLoad, hrb, List.length_singleton, Nat.zero_add, Nat.lt_irrefl,
              ↓reduceIte, setRegs, setReg, List.nil_append, sP_update_over]
            dsimp only [Paths1.path_entry_205]
            pcc_loader [h7295, h919]
          · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
            refine ⟨setupRegs_over hsu, fun _ => warmRegs_frame hW sP_fixed_over, ?_, ?_⟩
            · intro h; cases h
            simp only [PgRegsAt, sP_regs_eq]
            refine ⟨?_, ?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_⟩,
              fun h => absurd h (by decide)⟩
            all_goals first
              | (pcc_post [h921, h919, h918, h929, h936]; done)
              | (pcc_read_eval []
                 simp only [w64, add64, r64, lb, wideU4, mulWide, r32, i32, truncBits_idem,
                   Nat.reduceMul]
                 try rfl)
        · exact PostS.stop (by simp [code, succ, he, hrb, word32, hbw])
      | _ => exact PostS.stop (by simp [code, succ, he, hrb, word32])
  · cases hu

private theorem sP_stepAt_pgLd_steady {p : Params} {L : Launch} {g w : Nat} {it : Fin 2} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.pgLd .steady it, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_load_23) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, -, hsr, hpg⟩ := hat
  have hS := hsr rfl
  simp only [PgRegsAt, sP_regs_eq] at hpg
  obtain ⟨h1401, h1399, h1398, h1403, h1410, h0, -, -⟩ := hpg
  have h1415 := h0 rfl
  have hsub0 : t.sub = 0 := by rw [hsub, hk0]; rfl
  dsimp only [Shard1.instr_load_23] at hf
  rcases fires_ld_global_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsub0
    h1415 with ⟨bs, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    cases hrb : rebuild 3 bs with
    | error f =>
      exact PostS.fault (f := f) (by simp [code, succ, he, hrb]) (by simp [afterLoad, hrb])
    | ok val =>
      cases val with
      | bits bw x =>
        by_cases hbw : bw = 32
        · subst hbw
          have h7295 : t.regs 7295 = some (b64 (L.localBase + 96)) := by
            have := hst.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at this; exact this
          refine PostS.lands (d' := D.mk' (.pgSt .steady it) { v with pw := x })
            (by simp [code, succ, he, hrb, word32]) Paths1.path_entry_310_ok ?_
          rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
          simp only [Site.pc] at hpc hft hsub0 hacc
          have hacc0 : acc = [] := by simp [hacc, hk0, accOf]
          subst hpc hft hsub0 hacc0
          dsimp only at h1401 h1399 h1398 h1403 h1410 h7295 hst hsu hS
          apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
          · simp only [afterLoad, hrb, List.length_singleton, Nat.zero_add, Nat.lt_irrefl,
              ↓reduceIte, setRegs, setReg, List.nil_append, sP_update_over]
            dsimp only [Paths1.path_entry_310]
            pcc_loader [h7295, h1399]
          · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
            refine ⟨setupRegs_over hsu, ?_, fun _ => steadyRegs_frame hS sP_fixed_over, ?_⟩
            · intro h; cases h
            simp only [PgRegsAt, sP_regs_eq]
            refine ⟨?_, ?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_⟩,
              fun h => absurd h (by decide)⟩
            all_goals first
              | (pcc_post [h1401, h1399, h1398, h1403, h1410]; done)
              | (pcc_read_eval []
                 simp only [w64, add64, r64, lb, wideU4, mulWide, r32, i32, truncBits_idem,
                   Nat.reduceMul]
                 try rfl)
        · exact PostS.stop (by simp [code, succ, he, hrb, word32, hbw])
      | _ => exact PostS.stop (by simp [code, succ, he, hrb, word32])
  · cases hu


private theorem sP_stepAt_rwSt_prime1 {p : Params} {L : Launch} {g w : Nat} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.rwSt .prime 1, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_store_1) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, -, -, hpg⟩ := hat
  simp only [PgRegsAt, sP_regs_eq] at hpg
  obtain ⟨-, h488, -, -, -, -, h2⟩ := hpg
  obtain ⟨h507, h510⟩ := h2 (by decide)
  have hsub0 : t.sub = 0 := by rw [hsub, hk0]; rfl
  dsimp only [Shard1.instr_store_1] at hf
  rcases fires_st_local_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl
    (.inl rfl) rfl rfl rfl hsub0 h507 h510 with ⟨v', -, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    have h2535 : t.regs 2535 = some (b32 L.sharedBase) := by
      have := hst.2.2.2.2.1; simp only [rStart_eq] at this; exact this
    refine PostS.lands (d' := D.mk' (.slot .prime false) v) (by simp [code, succ])
      (Step.checkCodeTable_append Paths1.path_entry_96_ok Paths1.path_entry_97_ok) ?_
    rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
    simp only [Site.pc] at hpc hft hsub0 hacc
    have hacc0 : acc = [] := by simp [hacc, hk0, accOf]
    subst hpc hft hsub0 hacc0
    dsimp only at h488 h2535 hst hsu
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · simp only [afterStore, List.length_singleton, Nat.zero_add, Nat.lt_irrefl, ↓reduceIte]
      rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_96, Paths1.path_entry_97, List.append]
      pcc_loader [h488, h2535]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨setupRegs_over hsu, ?_⟩
      simp only [slotPc]
      pcc_post []
  · cases hu


private theorem sP_over_over (m1 m2 : List (Nat × Value)) (base : Nat → Option Value) :
    toRegsOver m2 (toRegsOver m1 base) = toRegsOver (m2 ++ m1) base := by
  funext r
  induction m2 with
  | nil => rfl
  | cons hd tl ih => simp only [toRegsOver, List.cons_append, ih]

private theorem sP_s_beq : (some IType.s == some IType.s) = true := rfl

private theorem sP_row0_pw {p : Params} {L : Launch} {g : Nat} {v : V} {per : Per} {it : Fin 2}
    {x : BitVec 64} : row0 p L g { v with pw := x } per it = row0 p L g v per it := by
  cases per <;> rfl

private theorem sP_row0_trunc {p : Params} {L : Launch} {g : Nat} {v : V} {per : Per} {it : Fin 2} :
    truncBits 32 (row0 p L g v per it) = row0 p L g v per it := by
  cases per <;> simp only [row0, add32, truncBits_idem]

private theorem sP_row0_prime1 {p : Params} {L : Launch} {g : Nat} {v : V} :
    truncBits 32 (truncBits 32 v.su.r35 + truncBits 32
      (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 6)).toNat then 0 else
        truncBits 32 (truncBits 32 (BitVec.ofInt 64 1) <<<
          (truncBits 32 (BitVec.ofInt 64 6)).toNat)))
      = row0 p L g v .prime 1 := by
  simp only [row0, add32, shl, r32, i32, truncBits_idem, Fin.val_one, Nat.cast_one, ge_iff_le]

private theorem sP_p0T {p : Params} {L : Launch} {g w : Nat} {v : V} {t0 : TState}
    (hpc : t0.pc = 512) (hft : t0.fault = none) (hsub : t0.sub = 0) (hacc : t0.acc = [])
    (hst : StartRegs p L g w t0) (hsu : SetupRegs p L g v t0)
    (h488 : t0.regs 4 = some (.pred true)) (hrc : rowCond p L g v .prime 1 = true) :
    Lands (code p L g w) (Paths1.path_entry_96 ++ (Paths1.path_entry_92 ++
      Paths1.path_entry_94)) (D.mk' (.pgSt .prime 1) { v with pw := i32 0 }) t0 := by
  have h1095 : t0.regs 1095 = some (w32 v.su.r35) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h1086 : t0.regs 1086 = some (w32 v.ukw) := by
    have := hsu.2.1; simp only [rSetup_eq] at this; exact this
  have h1093 : t0.regs 1093 = some (w32 (i32 1)) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h1094 : t0.regs 1094 = some (w32 (i32 3)) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h7302 : t0.regs 7302 = some (b64 1) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h7295 : t0.regs 7295 = some (b64 (L.localBase + 96)) := by
    have := hst.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at this; exact this
  rcases t0 with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hft hsub hacc
  subst hpc hft hsub hacc
  dsimp only at h488 h1095 h1086 h1093 h1094 h7302 h7295 hst hsu
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_96, Paths1.path_entry_92, Paths1.path_entry_94,
      List.append]
    pcc_loader [h488, h1095, h1086, h1093, h1094, h7302, setDst]
    rw [sP_row0_prime1 (p := p) (L := L) (g := g)]
    simp only [rowCond, ↓reduceIte, scmp, PTX.compare, r32, sP_row0_trunc, ge_iff_le] at hrc
    simp only [hrc, Bool.bne_false, ↓reduceIte]
    pcc_loader [h7295]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    refine ⟨setupRegs_over hsu, ?_, ?_, ?_⟩
    · intro h; cases h
    · intro h; cases h
    simp only [PgRegsAt, sP_regs_eq]
    refine ⟨?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_⟩,
      fun h => absurd h (by decide)⟩
    all_goals first
      | (pcc_post []; done)
      | (pcc_read_eval []
         simp only [w32, pgIdx, hiWord, shrur, add32, sub32, r32, i32, zext, mul64, r64,
           truncBits_idem, sP_row0_trunc, Nat.reducePow, Core.truncBits_64, ge_iff_le,
           sP_row0_pw])

private theorem sP_p0F {p : Params} {L : Launch} {g w : Nat} {v : V} {t0 : TState}
    (hpc : t0.pc = 512) (hft : t0.fault = none) (hsub : t0.sub = 0) (hacc : t0.acc = [])
    (hst : StartRegs p L g w t0) (hsu : SetupRegs p L g v t0)
    (h488 : t0.regs 4 = some (.pred true)) (hrc : rowCond p L g v .prime 1 = false) :
    Lands (code p L g w) (Paths1.path_entry_96 ++ (Paths1.path_entry_92 ++
      Paths1.path_entry_93)) (D.mk' (.pgLd .prime 1) v) t0 := by
  have h1095 : t0.regs 1095 = some (w32 v.su.r35) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h1086 : t0.regs 1086 = some (w32 v.ukw) := by
    have := hsu.2.1; simp only [rSetup_eq] at this; exact this
  have h1093 : t0.regs 1093 = some (w32 (i32 1)) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h1094 : t0.regs 1094 = some (w32 (i32 3)) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h7302 : t0.regs 7302 = some (b64 1) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h7299 : t0.regs 7299 = some (w64 v.su.rd11) := by
    have := hsu.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  rcases t0 with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hft hsub hacc
  subst hpc hft hsub hacc
  dsimp only at h488 h1095 h1086 h1093 h1094 h7302 h7299 hst hsu
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_96, Paths1.path_entry_92, Paths1.path_entry_93,
      List.append]
    simp only [rowCond, ↓reduceIte, scmp, PTX.compare, r32, sP_row0_trunc, ge_iff_le] at hrc
    pcc_loader [h488, h1095, h1086, h1093, h1094, h7302, setDst]
    rw [sP_row0_prime1 (p := p) (L := L) (g := g)]
    simp only [hrc, Bool.bne_false, Bool.false_eq_true, ↓reduceIte]
    pcc_loader [h7299]
  · simp only [sP_over_over, List.cons_append, List.nil_append]
    refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    refine ⟨setupRegs_over hsu, ?_, ?_, ?_⟩
    · intro h; cases h
    · intro h; cases h
    simp only [PgRegsAt, sP_regs_eq]
    refine ⟨?_, ?_, ?_, ?_, fun _ => ?_, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
    all_goals first
      | (pcc_post []; done)
      | (pcc_read_eval []
         simp only [w32, w64, pgIdx, hiWord, shrur, add32, sub32, r32, i32, zext, mul64, r64,
           add64, wide4, mulWide, truncBits_idem, sP_row0_trunc, Nat.reduceMul,
           Nat.reducePow, Core.truncBits_64, ge_iff_le, sP_s_beq, ↓reduceIte])

private theorem sP_slotw_eq :
    mbarAddrAt 960 = 1976 ∧ dstRegAt 958 = 1122 ∧ dstRegAt 371 = 7179 ∧
    mbarAddrAt 1430 = 2138 ∧ dstRegAt 1428 = 1151 := by
  decide +kernel

private def sP_warmList : List Nat :=
    [913, 675, 916, 371, 374, 907, 912, 906, 538, 926].map dstRegAt

private theorem sP_warm_frame {L : Launch} {g w : Nat} {v : V} {t t' : TState}
    (h : WarmRegs L g w v t) (heq : ∀ r ∈ sP_warmList, t'.regs r = t.regs r) :
    WarmRegs L g w v t' := by
  obtain ⟨h1, h2, h3, ⟨hr1, hr2⟩, h4, h5, h6, h7, h8⟩ := h
  exact ⟨(heq _ (by simp [sP_warmList])).trans h1, (heq _ (by simp [sP_warmList])).trans h2,
    (heq _ (by simp [sP_warmList])).trans h3,
    ⟨(heq _ (by simp [sP_warmList])).trans hr1, (heq _ (by simp [sP_warmList])).trans hr2⟩,
    (heq _ (by simp [sP_warmList])).trans h4, (heq _ (by simp [sP_warmList])).trans h5,
    (heq _ (by simp [sP_warmList])).trans h6, (heq _ (by simp [sP_warmList])).trans h7,
    (heq _ (by simp [sP_warmList])).trans h8⟩

private theorem sP_warm_over {m : List (Nat × Value)} {base : Nat → Option Value}
    (h : sP_warmList.all (freshFrom (m.map Prod.fst)) = true := by
      simp only [List.map_cons, List.map_nil]; decide +kernel) :
    ∀ r ∈ sP_warmList, toRegsOver m base r = base r :=
  fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp h r hr)

private def sP_steadyList : List Nat :=
  [1354, 371, 374, 907, 1396, 1397, 1387, 1389, 1390, 1394, 1395].map dstRegAt

private theorem sP_steady_frame {p : Params} {L : Launch} {g : Nat} {v : V} {t t' : TState}
    (h : SteadyRegs p L g v t) (heq : ∀ r ∈ sP_steadyList, t'.regs r = t.regs r) :
    SteadyRegs p L g v t' := by
  obtain ⟨h1, ⟨hr1, hr2⟩, h2, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨(heq _ (by simp [sP_steadyList])).trans h1,
    ⟨(heq _ (by simp [sP_steadyList])).trans hr1, (heq _ (by simp [sP_steadyList])).trans hr2⟩,
    (heq _ (by simp [sP_steadyList])).trans h2,
    (heq _ (by simp [sP_steadyList])).trans h4, (heq _ (by simp [sP_steadyList])).trans h5,
    (heq _ (by simp [sP_steadyList])).trans h6, (heq _ (by simp [sP_steadyList])).trans h7,
    (heq _ (by simp [sP_steadyList])).trans h8, (heq _ (by simp [sP_steadyList])).trans h9,
    (heq _ (by simp [sP_steadyList])).trans h10⟩

private theorem sP_steady_over {m : List (Nat × Value)} {base : Nat → Option Value}
    (h : sP_steadyList.all (freshFrom (m.map Prod.fst)) = true := by
      simp only [List.map_cons, List.map_nil]; decide +kernel) :
    ∀ r ∈ sP_steadyList, toRegsOver m base r = base r :=
  fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp h r hr)

private theorem sP_stepAt_rwSt_warm1 {p : Params} {L : Launch} {g w : Nat} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.rwSt .warm 1, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_store_5) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, hwr, -, hpg⟩ := hat
  have hW := hwr rfl
  simp only [PgRegsAt, sP_regs_eq] at hpg
  obtain ⟨h921, -, -, -, -, -, -, h2⟩ := hpg
  obtain ⟨h950, h952⟩ := h2 (by decide)
  have hsub0 : t.sub = 0 := by rw [hsub, hk0]; rfl
  dsimp only [Shard1.instr_store_5] at hf
  rcases fires_st_local_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl
    (.inl rfl) rfl rfl rfl hsub0 h950 h952 with ⟨v', -, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    have h2535 : t.regs 2535 = some (b32 L.sharedBase) := by
      have := hst.2.2.2.2.1; simp only [rStart_eq] at this; exact this
    have h7179 : t.regs 7179 = some (w32 v.slot) := by
      have := hW.2.2.2.1.1; simp only [sP_slotw_eq] at this; exact this
    refine PostS.lands (d' := D.mk' (.slot .warm false) v) (by simp [code, succ])
      (Step.checkCodeTable_append Paths1.path_entry_207_ok Paths1.path_entry_208_ok) ?_
    rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
    simp only [Site.pc] at hpc hft hsub0 hacc
    have hacc0 : acc = [] := by simp [hacc, hk0, accOf]
    subst hpc hft hsub0 hacc0
    dsimp only at h921 h2535 h7179 hst hsu hW
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · simp only [afterStore, List.length_singleton, Nat.zero_add, Nat.lt_irrefl, ↓reduceIte]
      rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_207, Paths1.path_entry_208, List.append]
      pcc_loader [h921, h2535, h7179]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨setupRegs_over hsu, sP_warm_frame hW sP_warm_over, ?_⟩
      simp only [sP_slotw_eq, slotPc]
      refine ⟨?_, ?_⟩
      all_goals first
        | (pcc_post []; done)
        | (pcc_read_eval []
           simp only [w32, addi, add32, shl, r32, i32, sbW, truncBits_idem, ge_iff_le])
  · cases hu

private theorem sP_stepAt_rwSt_steady1 {p : Params} {L : Launch} {g w : Nat} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.rwSt .steady 1, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_store_9) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, -, hsr, hpg⟩ := hat
  have hW := hsr rfl
  simp only [PgRegsAt, sP_regs_eq] at hpg
  obtain ⟨h921, -, -, -, -, -, -, h2⟩ := hpg
  obtain ⟨h950, h952⟩ := h2 (by decide)
  have hsub0 : t.sub = 0 := by rw [hsub, hk0]; rfl
  dsimp only [Shard1.instr_store_9] at hf
  rcases fires_st_local_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl
    (.inl rfl) rfl rfl rfl hsub0 h950 h952 with ⟨v', -, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    have h2535 : t.regs 2535 = some (b32 L.sharedBase) := by
      have := hst.2.2.2.2.1; simp only [rStart_eq] at this; exact this
    have h7179 : t.regs 7179 = some (w32 v.slot) := by
      have := hW.2.1.1; simp only [sP_slotw_eq] at this; exact this
    refine PostS.lands (d' := D.mk' (.slot .steady false) v) (by simp [code, succ])
      (Step.checkCodeTable_append Paths1.path_entry_312_ok Paths1.path_entry_313_ok) ?_
    rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
    simp only [Site.pc] at hpc hft hsub0 hacc
    have hacc0 : acc = [] := by simp [hacc, hk0, accOf]
    subst hpc hft hsub0 hacc0
    dsimp only at h921 h2535 h7179 hst hsu hW
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · simp only [afterStore, List.length_singleton, Nat.zero_add, Nat.lt_irrefl, ↓reduceIte]
      rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_312, Paths1.path_entry_313, List.append]
      pcc_loader [h921, h2535, h7179]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨setupRegs_over hsu, sP_steady_frame hW sP_steady_over, ?_⟩
      simp only [sP_slotw_eq, slotPc]
      refine ⟨?_, ?_⟩
      all_goals first
        | (pcc_post []; done)
        | (pcc_read_eval []
           simp only [w32, addi, add32, shl, r32, i32, sbW, truncBits_idem, ge_iff_le])
  · cases hu


private theorem sP_execPath_append {L : Launch} {g : Nat} {p1 p2 : List (Nat × Instr)}
    {t t1 t2 : TState} (h1 : execPath Assumptions.all L g p1 t = some t1)
    (h2 : execPath Assumptions.all L g p2 t1 = some t2) :
    execPath Assumptions.all L g (p1 ++ p2) t = some t2 := by
  rw [execPath_append, h1, Option.bind_some, h2]

private def sP_warmList0 : List Nat := [913, 675, 916, 371, 374, 907, 912, 906, 538].map dstRegAt

private theorem sP_warm_frame0 {L : Launch} {g w : Nat} {v : V} {t t' : TState}
    (h : WarmRegs L g w v t) (heq : ∀ r ∈ sP_warmList0, t'.regs r = t.regs r)
    (h926 : t'.regs 1119 = some (w32 (andi (shl (tidW L g) 3) 56))) :
    WarmRegs L g w v t' := by
  obtain ⟨h1, h2, h3, ⟨hr1, hr2⟩, h4, h5, h6, h7, -⟩ := h
  exact ⟨(heq _ (by simp [sP_warmList0])).trans h1, (heq _ (by simp [sP_warmList0])).trans h2,
    (heq _ (by simp [sP_warmList0])).trans h3,
    ⟨(heq _ (by simp [sP_warmList0])).trans hr1, (heq _ (by simp [sP_warmList0])).trans hr2⟩,
    (heq _ (by simp [sP_warmList0])).trans h4, (heq _ (by simp [sP_warmList0])).trans h5,
    (heq _ (by simp [sP_warmList0])).trans h6, (heq _ (by simp [sP_warmList0])).trans h7,
    by rw [show dstRegAt 926 = 1119 by decide +kernel]; exact h926⟩

private theorem sP_warm_over0 {m : List (Nat × Value)} {base : Nat → Option Value}
    (h : sP_warmList0.all (freshFrom (m.map Prod.fst)) = true := by
      simp only [List.map_cons, List.map_nil]; decide +kernel) :
    ∀ r ∈ sP_warmList0, toRegsOver m base r = base r :=
  fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp h r hr)

private theorem sP_row0_warm1 {p : Params} {L : Launch} {g : Nat} {v : V} {x918 : BitVec 64}
    (hx : shl (sub32 v.r56 v.rnd) 7 = x918) :
    truncBits 32 (truncBits 32 (truncBits 32 (truncBits 32 (truncBits 32
      (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 3)).toNat then 0
        else truncBits 32 (BitVec.ofNat 64 (g % L.block)) >>>
          (truncBits 32 (BitVec.ofInt 64 3)).toNat) &&& truncBits 32 (BitVec.ofInt 64 7)) |||
      truncBits 32 (truncBits 32
        (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 3)).toNat then 0
          else truncBits 32 (truncBits 32 (BitVec.ofNat 64 (g % L.block)) <<<
            (truncBits 32 (BitVec.ofInt 64 3)).toNat)) &&& truncBits 32 (BitVec.ofInt 64 56))) +
      truncBits 32 x918) +
      truncBits 32 (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 6)).toNat then 0
        else truncBits 32 (truncBits 32 (BitVec.ofInt 64 1) <<<
          (truncBits 32 (BitVec.ofInt 64 6)).toNat))) = row0 p L g v .warm 1 := by
  subst hx
  simp only [row0, add32, or32, andi, shl, shru, sub32, r32, i32, tidW, truncBits_idem,
    ge_iff_le, Fin.val_one, Nat.cast_one]

private theorem sP_w0T {p : Params} {L : Launch} {g w : Nat} {v : V} {t0 : TState}
    (hpc : t0.pc = 954) (hft : t0.fault = none) (hsub : t0.sub = 0) (hacc : t0.acc = [])
    (hst : StartRegs p L g w t0) (hsu : SetupRegs p L g v t0) (hW : WarmRegs L g w v t0)
    (h921 : t0.regs 8 = some (.pred true))
    (h918 : t0.regs 1118 = some (w32 (shl (sub32 v.r56 v.rnd) 7)))
    (hrc : rowCond p L g v .warm 1 = true) :
    Lands (code p L g w) (Paths1.path_entry_207 ++ (Paths1.path_entry_203 ++
      Paths1.path_entry_205)) (D.mk' (.pgSt .warm 1) { v with pw := i32 0 }) t0 := by
  have h1061 : t0.regs 1061 = some (b32 (g % L.block)) := by
    have := hst.1; simp only [rStart_eq] at this; exact this
  have h1663 : t0.regs 1663 = some (b32 16) := by
    have := hst.2.2.2.1; simp only [rStart_eq] at this; exact this
  have h1086 : t0.regs 1086 = some (w32 v.ukw) := by
    have := hsu.2.1; simp only [rSetup_eq] at this; exact this
  have h1093 : t0.regs 1093 = some (w32 (i32 1)) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h1094 : t0.regs 1094 = some (w32 (i32 3)) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h7302 : t0.regs 7302 = some (b64 1) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h7295 : t0.regs 7295 = some (b64 (L.localBase + 96)) := by
    have := hst.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at this; exact this
  generalize hx : shl (sub32 v.r56 v.rnd) 7 = x918 at h918
  rcases t0 with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hft hsub hacc
  subst hpc hft hsub hacc
  dsimp only at h921 h918 h1061 h1663 h1086 h1093 h1094 h7302 h7295 hst hsu hW
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_207, Paths1.path_entry_203, Paths1.path_entry_205,
      List.append]
    pcc_loader [h921, h918, h1061, h1086, h1093, h1094, h7302, setDst]
    rw [sP_row0_warm1 (p := p) hx]
    simp only [rowCond, reduceCtorEq, ↓reduceIte, geW_eq, scmp, PTX.compare, r32,
      sP_row0_trunc, ge_iff_le] at hrc
    simp only [hrc, Bool.bne_false, ↓reduceIte]
    pcc_loader [h7295]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    refine ⟨setupRegs_over hsu, fun _ => sP_warm_frame0 hW sP_warm_over0 ?_, ?_, ?_⟩
    rotate_left
    · intro h; cases h
    simp only [PgRegsAt, sP_regs_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_⟩,
      fun h => absurd h (by decide)⟩
    all_goals first
      | (pcc_post []; done)
      | (pcc_read_eval []
         simp only [w32, pgIdx, hiWord, shrur, add32, sub32, r32, i32, zext, mul64, r64,
           truncBits_idem, sP_row0_trunc, Nat.reducePow, Core.truncBits_64, ge_iff_le,
           sP_row0_pw]
         done)
      | (pcc_read_eval []
         rw [← hx] at h918; simpa only [w32, sub32, r32] using h918)

private theorem sP_w0F {p : Params} {L : Launch} {g w : Nat} {v : V} {t0 : TState}
    (hpc : t0.pc = 954) (hft : t0.fault = none) (hsub : t0.sub = 0) (hacc : t0.acc = [])
    (hst : StartRegs p L g w t0) (hsu : SetupRegs p L g v t0) (hW : WarmRegs L g w v t0)
    (h921 : t0.regs 8 = some (.pred true))
    (h918 : t0.regs 1118 = some (w32 (shl (sub32 v.r56 v.rnd) 7)))
    (hrc : rowCond p L g v .warm 1 = false) :
    Lands (code p L g w) (Paths1.path_entry_207 ++ (Paths1.path_entry_203 ++
      Paths1.path_entry_204)) (D.mk' (.pgLd .warm 1) v) t0 := by
  have h1061 : t0.regs 1061 = some (b32 (g % L.block)) := by
    have := hst.1; simp only [rStart_eq] at this; exact this
  have h1663 : t0.regs 1663 = some (b32 16) := by
    have := hst.2.2.2.1; simp only [rStart_eq] at this; exact this
  have h1086 : t0.regs 1086 = some (w32 v.ukw) := by
    have := hsu.2.1; simp only [rSetup_eq] at this; exact this
  have h1093 : t0.regs 1093 = some (w32 (i32 1)) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h1094 : t0.regs 1094 = some (w32 (i32 3)) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h7302 : t0.regs 7302 = some (b64 1) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h7170 : t0.regs 7170 = some (w32 (chosen v.sc)) := by
    have := hsu.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h7504 : t0.regs 7504 = some (b64 p.pageTableBase) := by
    have := hst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [rStart_eq] at this; exact this
  have h7505 : t0.regs 7505 = some (b64 p.pageTableStride) := by
    have := hst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [rStart_eq] at this; exact this
  generalize hx : shl (sub32 v.r56 v.rnd) 7 = x918 at h918
  rcases t0 with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hft hsub hacc
  subst hpc hft hsub hacc
  dsimp only at h921 h918 h1061 h1663 h1086 h1093 h1094 h7302 h7170 h7504 h7505 hst hsu hW
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_207, Paths1.path_entry_203, Paths1.path_entry_204,
      List.append]
    pcc_loader [h921, h918, h1061, h1086, h1093, h1094, h7302, setDst]
    rw [sP_row0_warm1 (p := p) hx]
    simp only [rowCond, reduceCtorEq, ↓reduceIte, geW_eq, scmp, PTX.compare, r32,
      sP_row0_trunc, ge_iff_le] at hrc
    simp only [hrc, Bool.bne_false, Bool.false_eq_true, ↓reduceIte]
    pcc_loader [h7170, h7504, h7505]
  · simp only [sP_over_over, List.cons_append, List.nil_append]
    refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    refine ⟨setupRegs_over hsu, fun _ => sP_warm_frame0 hW sP_warm_over0 ?_, ?_, ?_⟩
    rotate_left
    · intro h; cases h
    simp only [PgRegsAt, sP_regs_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => ?_, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
    · pcc_post []
    · pcc_post []
    · pcc_read_eval []
      rw [← hx] at h918; simpa only [w32, sub32, r32] using h918
    · pcc_post []
    · pcc_read_eval []
      simp only [w32, pgIdx, hiWord, shrur, add32, sub32, r32, i32, zext, mul64, r64,
        truncBits_idem, sP_row0_trunc, Nat.reducePow, Core.truncBits_64]
    · pcc_read_eval []
      simp only [w64, pgIdx, hiWord, shrur, add32, sub32, r32, i32, zext, mul64, r64,
        add64, wide4, mulWide, sext, shl64, truncBits_idem, sP_row0_trunc, Nat.reduceMul,
        Nat.reducePow, Core.truncBits_64, sP_s_beq, ↓reduceIte]
    · pcc_post []

private theorem sP_afterStore1 (t : TState) (x : Opnd) (hsub : t.sub = 0) :
    afterStore t [x] = { t with pc := t.pc + 1, sub := 0 } := by
  simp [afterStore, hsub]

private theorem sP_stepAt_rwSt_prime0 {p : Params} {L : Launch} {g w : Nat} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.rwSt .prime 0, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_store_1) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, -, -, hpg⟩ := hat
  simp only [PgRegsAt, sP_regs_eq] at hpg
  obtain ⟨-, h488, -, -, -, -, h2⟩ := hpg
  obtain ⟨h507, h510⟩ := h2 (by decide)
  have hsub0 : t.sub = 0 := by rw [hsub, hk0]; rfl
  have hacc0 : t.acc = [] := by simp [hacc, hk0, accOf]
  dsimp only [Shard1.instr_store_1] at hf
  rcases fires_st_local_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl
    (.inl rfl) rfl rfl rfl hsub0 h507 h510 with ⟨v', -, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    have hpcs : t.pc = 511 := hpc
    have h488' : t.regs 4 = some (.pred true) := by simpa using h488
    by_cases hrc : rowCond p L g v .prime 1 = true
    · refine PostS.lands (by simp [code, succ, pgEnter, hrc])
        (Step.checkCodeTable_append Paths1.path_entry_96_ok
          (Step.checkCodeTable_append Paths1.path_entry_92_ok Paths1.path_entry_94_ok))
        (sP_p0T ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrc)
      all_goals simp only [sP_afterStore1 _ _ hsub0]
      exacts [by rw [hpcs], hft, hacc0, startRegs_frame hst fun _ _ => rfl,
        setupRegs_frame hsu fun _ _ => rfl, h488']
    · have hrc' : rowCond p L g v .prime 1 = false := by simpa using hrc
      refine PostS.lands (by simp [code, succ, pgEnter, hrc'])
        (Step.checkCodeTable_append Paths1.path_entry_96_ok
          (Step.checkCodeTable_append Paths1.path_entry_92_ok Paths1.path_entry_93_ok))
        (sP_p0F ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrc')
      all_goals simp only [sP_afterStore1 _ _ hsub0]
      exacts [by rw [hpcs], hft, hacc0, startRegs_frame hst fun _ _ => rfl,
        setupRegs_frame hsu fun _ _ => rfl, h488']
  · cases hu

private theorem sP_stepAt_rwSt_warm0 {p : Params} {L : Launch} {g w : Nat} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.rwSt .warm 0, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_store_5) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, hwr, -, hpg⟩ := hat
  have hW := hwr rfl
  simp only [PgRegsAt, sP_regs_eq] at hpg
  obtain ⟨h921, -, h918, -, -, -, -, h2⟩ := hpg
  obtain ⟨h950, h952⟩ := h2 (by decide)
  have hsub0 : t.sub = 0 := by rw [hsub, hk0]; rfl
  have hacc0 : t.acc = [] := by simp [hacc, hk0, accOf]
  dsimp only [Shard1.instr_store_5] at hf
  rcases fires_st_local_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl
    (.inl rfl) rfl rfl rfl hsub0 h950 h952 with ⟨v', -, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    have hpcs : t.pc = 953 := hpc
    have h921' : t.regs 8 = some (.pred true) := by simpa using h921
    by_cases hrc : rowCond p L g v .warm 1 = true
    · refine PostS.lands (by simp [code, succ, pgEnter, hrc])
        (Step.checkCodeTable_append Paths1.path_entry_207_ok
          (Step.checkCodeTable_append Paths1.path_entry_203_ok Paths1.path_entry_205_ok))
        (sP_w0T ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrc)
      all_goals simp only [sP_afterStore1 _ _ hsub0]
      exacts [by rw [hpcs], hft, hacc0, startRegs_frame hst fun _ _ => rfl,
        setupRegs_frame hsu fun _ _ => rfl, warmRegs_frame hW fun _ _ => rfl, h921', h918]
    · have hrc' : rowCond p L g v .warm 1 = false := by simpa using hrc
      refine PostS.lands (by simp [code, succ, pgEnter, hrc'])
        (Step.checkCodeTable_append Paths1.path_entry_207_ok
          (Step.checkCodeTable_append Paths1.path_entry_203_ok Paths1.path_entry_204_ok))
        (sP_w0F ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrc')
      all_goals simp only [sP_afterStore1 _ _ hsub0]
      exacts [by rw [hpcs], hft, hacc0, startRegs_frame hst fun _ _ => rfl,
        setupRegs_frame hsu fun _ _ => rfl, warmRegs_frame hW fun _ _ => rfl, h921', h918]
  · cases hu

private theorem sP_row0_steady1 {p : Params} {L : Launch} {g : Nat} {v : V} {x : BitVec 64}
    (hx : or32 (or32 (andi (shru (tidW L g) 3) 7) (andi (shl (tidW L g) 3) 56))
      (shl (sub32 v.r56 v.rnd) 7) = x) :
    truncBits 32 (truncBits 32 x +
      truncBits 32 (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 6)).toNat then 0
        else truncBits 32 (truncBits 32 (BitVec.ofInt 64 1) <<<
          (truncBits 32 (BitVec.ofInt 64 6)).toNat))) = row0 p L g v .steady 1 := by
  subst hx
  simp only [row0, add32, or32, andi, shl, shru, sub32, r32, i32, tidW, truncBits_idem,
    ge_iff_le, Fin.val_one, Nat.cast_one]

private theorem sP_s0T {p : Params} {L : Launch} {g w : Nat} {v : V} {t0 : TState}
    (hpc : t0.pc = 1424) (hft : t0.fault = none) (hsub : t0.sub = 0) (hacc : t0.acc = [])
    (hst : StartRegs p L g w t0) (hsu : SetupRegs p L g v t0) (hS : SteadyRegs p L g v t0)
    (h1401 : t0.regs 11 = some (.pred true))
    (h1398 : t0.regs 1148 = some (w32 (or32 (or32 (andi (shru (tidW L g) 3) 7)
      (andi (shl (tidW L g) 3) 56)) (shl (sub32 v.r56 v.rnd) 7))))
    (hrc : rowCond p L g v .steady 1 = true) :
    Lands (code p L g w) (Paths1.path_entry_312 ++ (Paths1.path_entry_308 ++
      Paths1.path_entry_310)) (D.mk' (.pgSt .steady 1) { v with pw := i32 0 }) t0 := by
  have h1061 : t0.regs 1061 = some (b32 (g % L.block)) := by
    have := hst.1; simp only [rStart_eq] at this; exact this
  have h1663 : t0.regs 1663 = some (b32 16) := by
    have := hst.2.2.2.1; simp only [rStart_eq] at this; exact this
  have h1086 : t0.regs 1086 = some (w32 v.ukw) := by
    have := hsu.2.1; simp only [rSetup_eq] at this; exact this
  have h1093 : t0.regs 1093 = some (w32 (i32 1)) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h1094 : t0.regs 1094 = some (w32 (i32 3)) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h7302 : t0.regs 7302 = some (b64 1) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h7295 : t0.regs 7295 = some (b64 (L.localBase + 96)) := by
    have := hst.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at this; exact this
  generalize hx : or32 (or32 (andi (shru (tidW L g) 3) 7) (andi (shl (tidW L g) 3) 56))
    (shl (sub32 v.r56 v.rnd) 7) = x1398 at h1398
  rcases t0 with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hft hsub hacc
  subst hpc hft hsub hacc
  dsimp only at h1401 h1398 h1061 h1663 h1086 h1093 h1094 h7302 h7295 hst hsu hS
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_312, Paths1.path_entry_308, Paths1.path_entry_310,
      List.append]
    pcc_loader [h1401, h1398, h1061, h1086, h1093, h1094, h7302, setDst]
    rw [sP_row0_steady1 (p := p) hx]
    simp only [rowCond, reduceCtorEq, ↓reduceIte, geW_eq, scmp, PTX.compare, r32,
      sP_row0_trunc, ge_iff_le] at hrc
    simp only [hrc, Bool.bne_false, ↓reduceIte]
    pcc_loader [h7295]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    refine ⟨setupRegs_over hsu, ?_, fun _ => steadyRegs_frame hS sP_fixed_over, ?_⟩
    · intro h; cases h
    simp only [PgRegsAt, sP_regs_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_⟩,
      fun h => absurd h (by decide)⟩
    all_goals first
      | (pcc_post []; done)
      | (pcc_read_eval []
         simp only [w32, pgIdx, hiWord, shrur, add32, sub32, r32, i32, zext, mul64, r64,
           truncBits_idem, sP_row0_trunc, Nat.reducePow, Core.truncBits_64, ge_iff_le,
           sP_row0_pw]
         done)
      | (pcc_read_eval []
         rw [← hx] at h1398; simpa only [w32, or32, andi, shru, shl, sub32, r32] using h1398)

private theorem sP_s0F {p : Params} {L : Launch} {g w : Nat} {v : V} {t0 : TState}
    (hpc : t0.pc = 1424) (hft : t0.fault = none) (hsub : t0.sub = 0) (hacc : t0.acc = [])
    (hst : StartRegs p L g w t0) (hsu : SetupRegs p L g v t0) (hS : SteadyRegs p L g v t0)
    (h1401 : t0.regs 11 = some (.pred true))
    (h1398 : t0.regs 1148 = some (w32 (or32 (or32 (andi (shru (tidW L g) 3) 7)
      (andi (shl (tidW L g) 3) 56)) (shl (sub32 v.r56 v.rnd) 7))))
    (hrc : rowCond p L g v .steady 1 = false) :
    Lands (code p L g w) (Paths1.path_entry_312 ++ (Paths1.path_entry_308 ++
      Paths1.path_entry_309)) (D.mk' (.pgLd .steady 1) v) t0 := by
  have h1061 : t0.regs 1061 = some (b32 (g % L.block)) := by
    have := hst.1; simp only [rStart_eq] at this; exact this
  have h1663 : t0.regs 1663 = some (b32 16) := by
    have := hst.2.2.2.1; simp only [rStart_eq] at this; exact this
  have h1086 : t0.regs 1086 = some (w32 v.ukw) := by
    have := hsu.2.1; simp only [rSetup_eq] at this; exact this
  have h1093 : t0.regs 1093 = some (w32 (i32 1)) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h1094 : t0.regs 1094 = some (w32 (i32 3)) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h7302 : t0.regs 7302 = some (b64 1) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h7763 : t0.regs 7763 = some (w64 (ptRow p v)) := by
    have := hS.2.2.2.2.2.2.2.2.1
    rwa [show dstRegAt 1394 = 7763 by decide +kernel] at this
  generalize hx : or32 (or32 (andi (shru (tidW L g) 3) 7) (andi (shl (tidW L g) 3) 56))
    (shl (sub32 v.r56 v.rnd) 7) = x1398 at h1398
  rcases t0 with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hft hsub hacc
  subst hpc hft hsub hacc
  dsimp only at h1401 h1398 h1061 h1663 h1086 h1093 h1094 h7302 h7763 hst hsu hS
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_312, Paths1.path_entry_308, Paths1.path_entry_309,
      List.append]
    pcc_loader [h1401, h1398, h1061, h1086, h1093, h1094, h7302, setDst]
    rw [sP_row0_steady1 (p := p) hx]
    simp only [rowCond, reduceCtorEq, ↓reduceIte, geW_eq, scmp, PTX.compare, r32,
      sP_row0_trunc, ge_iff_le] at hrc
    simp only [hrc, Bool.bne_false, Bool.false_eq_true, ↓reduceIte]
    pcc_loader [h7763]
  · simp only [sP_over_over, List.cons_append, List.nil_append]
    refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    refine ⟨setupRegs_over hsu, ?_, fun _ => steadyRegs_frame hS sP_fixed_over, ?_⟩
    · intro h; cases h
    simp only [PgRegsAt, sP_regs_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => ?_, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
    · pcc_post []
    · pcc_post []
    · pcc_read_eval []
      rw [← hx] at h1398; simpa only [w32, or32, andi, shru, shl, sub32, r32] using h1398
    · pcc_post []
    · pcc_read_eval []
      simp only [w32, pgIdx, hiWord, shrur, add32, sub32, r32, i32, zext, mul64, r64,
        truncBits_idem, sP_row0_trunc, Nat.reducePow, Core.truncBits_64]
    · pcc_read_eval []
      simp only [w64, pgIdx, hiWord, shrur, add32, sub32, r32, i32, zext, mul64, r64,
        add64, wide4, mulWide, sext, shl64, truncBits_idem, sP_row0_trunc, Nat.reduceMul,
        Nat.reducePow, Core.truncBits_64, sP_s_beq, ↓reduceIte]

private theorem sP_stepAt_rwSt_steady0 {p : Params} {L : Launch} {g w : Nat} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.rwSt .steady 0, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_store_9) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, -, hsr, hpg⟩ := hat
  have hS := hsr rfl
  simp only [PgRegsAt, sP_regs_eq] at hpg
  obtain ⟨h1401, -, h1398, -, -, -, -, h2⟩ := hpg
  obtain ⟨h1420, h1422⟩ := h2 (by decide)
  have hsub0 : t.sub = 0 := by rw [hsub, hk0]; rfl
  have hacc0 : t.acc = [] := by simp [hacc, hk0, accOf]
  dsimp only [Shard1.instr_store_9] at hf
  rcases fires_st_local_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl
    (.inl rfl) rfl rfl rfl hsub0 h1420 h1422 with ⟨v', -, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    have hpcs : t.pc = 1423 := hpc
    have h1401' : t.regs 11 = some (.pred true) := by simpa using h1401
    by_cases hrc : rowCond p L g v .steady 1 = true
    · refine PostS.lands (by simp [code, succ, pgEnter, hrc])
        (Step.checkCodeTable_append Paths1.path_entry_312_ok
          (Step.checkCodeTable_append Paths1.path_entry_308_ok Paths1.path_entry_310_ok))
        (sP_s0T ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrc)
      all_goals simp only [sP_afterStore1 _ _ hsub0]
      exacts [by rw [hpcs], hft, hacc0, startRegs_frame hst fun _ _ => rfl,
        setupRegs_frame hsu fun _ _ => rfl, steadyRegs_frame hS fun _ _ => rfl, h1401', h1398]
    · have hrc' : rowCond p L g v .steady 1 = false := by simpa using hrc
      refine PostS.lands (by simp [code, succ, pgEnter, hrc'])
        (Step.checkCodeTable_append Paths1.path_entry_312_ok
          (Step.checkCodeTable_append Paths1.path_entry_308_ok Paths1.path_entry_309_ok))
        (sP_s0F ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrc')
      all_goals simp only [sP_afterStore1 _ _ hsub0]
      exacts [by rw [hpcs], hft, hacc0, startRegs_frame hst fun _ _ => rfl,
        setupRegs_frame hsu fun _ _ => rfl, steadyRegs_frame hS fun _ _ => rfl, h1401', h1398]
  · cases hu

private theorem sP_ptA :
    dstRegAt 520 = 9535 ∧ dstRegAt 522 = 5 ∧ dstRegAt 523 = 7535 ∧ dstRegAt 524 = 7536 ∧
    dstRegAt 525 = 7537 ∧ dstRegAt 526 = 7538 ∧ dstRegAt 527 = 7539 ∧ dstRegAt 531 = 7543 ∧
    dstRegAt 533 = 7545 := by
  decide +kernel

private theorem sP_sz_over {K : Nat} {m : List (Nat × Value)} {base : Nat → Option Value}
    (j : Fin 16)
    (h : (List.finRange 16).all (fun j => freshFrom (m.map Prod.fst) (cpAsyncSzAt (cpPc K j)))
      = true := by simp only [List.map_cons, List.map_nil]; decide +kernel) :
    toRegsOver m base (cpAsyncSzAt (cpPc K j)) = base (cpAsyncSzAt (cpPc K j)) :=
  toRegsOver_of_fresh (List.all_eq_true.mp h j (List.mem_finRange j))

private theorem sP_toPtP {p : Params} {L : Launch} {g w : Nat} {v : V} {per : Per} {half : Bool}
    {it it' : Fin 2} {k0 k' : Fin 2} {t t' : TState}
    (hsr : SiteRegs p L g w ⟨.ptS per half it, v, k0⟩ t)
    (hfix : ∀ r ∈ packetFixedRegs, t'.regs r = t.regs r)
    (hsz : half → ∀ j : Fin 16,
      t'.regs (cpAsyncSzAt (cpPc (pk per false) j)) = t.regs (cpAsyncSzAt (cpPc (pk per false) j)))
    (hpt : PtRegsAt p L v (pk per half) it' 0 t') :
    SiteRegs p L g w ⟨.ptP per half it', v, k'⟩ t' := by
  have hx := ptAux_frame ⟨hsr.1, hsr.2.2⟩ hfix hsz
  exact ⟨hx.1, hpt, hx.2⟩

private theorem sP_ptS0_it0 {p : Params} {L : Launch} {g w : Nat} {v : V} {t : TState}
    (hat : AtD p L g w ⟨.ptS .prime false 0, v, 0⟩ t) :
    Lands (code p L g w) (Paths1.path_entry_104 ++ Paths1.path_entry_101)
      (D.mk' (.ptP .prime false 1) v) { t with pc := t.pc + 1, sub := 0 } := by
  obtain ⟨hpc, hft, hsub, hacc, hst, hsr⟩ := hat
  have hpt := hsr.2.1
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, Nat.reduceSub, Nat.reduceAdd,
    sP_ptA] at hpt
  obtain ⟨h520, h522, h523, h524, -, -⟩ := hpt
  have h7295 : t.regs 7295 = some (b64 (L.localBase + 96)) := by
    have := hst.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at this; exact this
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc, pk, ptPPc] at hpc hft hacc hsub
  subst hpc hft hsub
  dsimp only at h520 h522 h523 h524 h7295 hst hsr hacc
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_104, Paths1.path_entry_101, List.append]
    pcc_loader [h522, h7295]
  · refine ⟨rfl, rfl, rfl, hacc, startRegs_over hst,
      sP_toPtP hsr sP_fixed_over (fun h => absurd h (by decide)) ?_⟩
    simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, Nat.reduceSub, Nat.reduceAdd, sP_ptA]
    refine ⟨?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    all_goals pcc_post []

private theorem sP_lwA : srcRegAt 549 2 = 124 ∧ dstRegAt 541 = 1852 ∧ dstRegAt 538 = 123 := by
  decide +kernel

private theorem sP_execInstr_selp_b32 {L : Launch} {g d p : Nat} {a b : Opnd} {t : TState}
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

private theorem sP_execPath_cons_selp {L : Launch} {g pc pc0 sub d p : Nat} {a b : Opnd}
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
      ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ = some t' := by
  have hx := sP_execInstr_selp_b32 (L := L) (g := g) rfl hloc hp ha hb
  simp only [PTX.next, setReg_mk_toRegsOver] at hx
  exact (execPath_cons_some hpc hx).trans hrest

local macro "sP_selp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    apply sP_execPath_cons_selp
    (on_goal 1 => first | rfl | omega)
    (on_goal 1 => rfl)
    (on_goal 1 =>
      simp only [PTX.readReg, PTX.V5.Tactics.reduceToRegsOver, PTX.V5.Cert.toRegsOver_nil,
        $ts,*]; rfl)
    (on_goal 1 =>
      simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
        PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, $ts,*]; rfl)
    (on_goal 1 =>
      simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
        PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, $ts,*]; rfl)
    (try simp only [PTX.V5.Tactics.reduceInsReg])))

private theorem sP_ptS0_it1 {p : Params} {L : Launch} {g w : Nat} {v : V} {t : TState}
    (hat : AtD p L g w ⟨.ptS .prime false 1, v, 0⟩ t) :
    Lands (code p L g w) (Paths1.path_entry_104 ++ Paths1.path_entry_105)
      (D.mk' (.lw .prime false 0) v) { t with pc := t.pc + 1, sub := 0 } := by
  obtain ⟨hpc, hft, hsub, hacc, hst, hsr⟩ := hat
  have hpt := hsr.2.1
  have hsu := hsr.1
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, Nat.reduceSub, Nat.reduceAdd,
    sP_ptA] at hpt
  obtain ⟨-, h522, -, -, -, -⟩ := hpt
  have h1062 : t.regs 1062 = some (b32 w) := by
    have := hst.2.1; simp only [rStart_eq] at this; exact this
  have h1081 : t.regs 1081 = some (w32 (andi (shru (tidW L g) 3) 7)) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h1092 : t.regs 1092 = some (w32 v.su.r32) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h1086 : t.regs 1086 = some (w32 v.ukw) := by
    have := hsu.2.1; simp only [rSetup_eq] at this; exact this
  have h121 : t.regs 121 = some (.pred v.su.p119) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc, pk, ptPPc, List.getD_cons_zero, Nat.reduceAdd] at hpc hft hacc hsub
  have hacc' : acc = [] := by simpa [accOf] using hacc
  subst hpc hft hsub hacc'
  dsimp only at h522 h1062 h1081 h1092 h1086 h121 hst hsu
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_104, Paths1.path_entry_105, List.append]
    pcc_loader [h522, h1062, h1081, h1092, h1086]
    sP_selp [h121]
    pcc_loader []
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ⟨setupRegs_over hsu,
      fun j hj => absurd hj (Nat.not_lt_zero _), ?_, ?_⟩, ?_, fun h => absurd h (by decide)⟩
    all_goals simp only [sP_lwA, cpPc, pk, List.getD_cons_zero, Fin.val_zero, Nat.reduceSub,
      Nat.reduceMul]
    · pcc_read_eval []
      cases hc : v.su.p119 <;> simp [hc, lenPrime, sel, sub32, add32, r32, i32, w32,
        truncBits_idem]
    · simp only [not14, scmpi_eq_setp, compare, warpW]
      pcc_read_eval []
    · intro _
      pcc_read_eval []
      cases hc : v.su.p119 <;> simp [hc, lenPrime, sel, sub32, add32, r32, i32,
        truncBits_idem, scmpi_eq_setp, compare]

private theorem sP_stepAt_ptS0 {p : Params} {L : Launch} {g w : Nat} {it : Fin 2} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.ptS .prime false it, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_store_2) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  have hpt := hat.2.2.2.2.2.2.1
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, Nat.reduceSub, Nat.reduceAdd,
    sP_ptA] at hpt
  obtain ⟨h531, h533⟩ := (hpt.2.2.2.2.2 (by decide)).2
  have hsub0 : t.sub = 0 := hat.2.2.1
  dsimp only [Shard1.instr_store_2] at hf
  rcases fires_st_local_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl
    (.inr rfl) rfl rfl rfl hsub0 h533 h531 with ⟨v', -, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    rw [sP_afterStore1 _ _ hsub0]
    fin_cases it
    · exact PostS.lands (by simp [code, succ])
        (Step.checkCodeTable_append Paths1.path_entry_104_ok Paths1.path_entry_101_ok)
        (sP_ptS0_it0 hat)
    · exact PostS.lands (by simp [code, succ, pkStart])
        (Step.checkCodeTable_append Paths1.path_entry_104_ok Paths1.path_entry_105_ok)
        (sP_ptS0_it1 hat)
  · cases hu


private theorem sP_ptB :
    dstRegAt 785 = 9536 ∧ dstRegAt 787 = 6 ∧ dstRegAt 788 = 7599 ∧ dstRegAt 789 = 7600 ∧
    dstRegAt 790 = 7601 ∧ dstRegAt 791 = 7602 ∧ dstRegAt 792 = 7603 ∧ dstRegAt 796 = 7607 ∧
    dstRegAt 798 = 7609 ∧ dstRegAt 803 = 164 ∧ dstRegAt 538 = 123 ∧ dstRegAt 675 = 7177 := by
  decide +kernel

private theorem sP_ptS1_it0 {p : Params} {L : Launch} {g w : Nat} {v : V} {t : TState}
    (hat : AtD p L g w ⟨.ptS .prime true 0, v, 0⟩ t) :
    Lands (code p L g w) (Paths1.path_entry_182 ++ Paths1.path_entry_179)
      (D.mk' (.ptP .prime true 1) v) { t with pc := t.pc + 1, sub := 0 } := by
  obtain ⟨hpc, hft, hsub, hacc, hst, hsr⟩ := hat
  have hpt := hsr.2.1
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptB] at hpt
  obtain ⟨-, h522, -, -, -, -⟩ := hpt
  have h7295 : t.regs 7295 = some (b64 (L.localBase + 96)) := by
    have := hst.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at this; exact this
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
    at hpc hft hacc hsub
  subst hpc hft hsub
  dsimp only at h522 h7295 hst hsr hacc
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_182, Paths1.path_entry_179, List.append]
    pcc_loader [h522, h7295]
  · refine ⟨rfl, rfl, rfl, hacc, startRegs_over hst,
      sP_toPtP hsr sP_fixed_over (fun _ j => sP_sz_over j) ?_⟩
    simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
      Nat.reduceAdd, sP_ptB]
    refine ⟨?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    all_goals pcc_post []

private theorem sP_ptS1_it1 {p : Params} {L : Launch} {g w : Nat} {v : V} {t : TState}
    (hat : AtD p L g w ⟨.ptS .prime true 1, v, 0⟩ t) :
    Lands (code p L g w) (Paths1.path_entry_182 ++ Paths1.path_entry_183)
      (D.mk' (.lw .prime true 0) v) { t with pc := t.pc + 1, sub := 0 } := by
  obtain ⟨hpc, hft, hsub, hacc, hst, hsr⟩ := hat
  have hpt := hsr.2.1
  have hsu := hsr.1
  have hsz := hsr.2.2.1 rfl
  have h538 := (hsr.2.2.2.1 ⟨rfl, rfl⟩).1
  have h675 := (hsr.2.2.2.1 ⟨rfl, rfl⟩).2
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptB] at hpt
  obtain ⟨-, h522, -, -, -, -⟩ := hpt
  have h1089 : t.regs 1089 = some (w32 v.su.r29) := by
    have := hsu.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
    at hpc hft hacc hsub
  have hacc' : acc = [] := by simpa [accOf] using hacc
  subst hpc hft hsub hacc'
  simp only [sP_ptB] at h538 h675
  dsimp only at h522 h1089 hst hsu hsz h538 h675
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_182, Paths1.path_entry_183, List.append]
    pcc_loader [h522, h1089]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ⟨setupRegs_over hsu,
      szReady_frame hsz fun j _ => sP_sz_over j, ?_, ?_, ?_⟩, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
    all_goals simp only [sP_ptB]
    · pcc_post [h538]
    · pcc_post [h675]
    · pcc_read_eval []

private theorem sP_stepAt_ptS1 {p : Params} {L : Launch} {g w : Nat} {it : Fin 2} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.ptS .prime true it, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_store_3) rfl rfl
    fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  have hpt := hat.2.2.2.2.2.2.1
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptB] at hpt
  obtain ⟨h796, h798⟩ := (hpt.2.2.2.2.2 (by decide)).2
  have hsub0 : t.sub = 0 := hat.2.2.1
  dsimp only [Shard1.instr_store_3] at hf
  rcases fires_st_local_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl
    (.inr rfl) rfl rfl rfl hsub0 h798 h796 with ⟨v', -, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    rw [sP_afterStore1 _ _ hsub0]
    fin_cases it
    · exact PostS.lands (by simp [code, succ])
        (Step.checkCodeTable_append Paths1.path_entry_182_ok Paths1.path_entry_179_ok)
        (sP_ptS1_it0 hat)
    · exact PostS.lands (by simp [code, succ, pkStart])
        (Step.checkCodeTable_append Paths1.path_entry_182_ok Paths1.path_entry_183_ok)
        (sP_ptS1_it1 hat)
  · cases hu


private theorem sP_ptF :
    dstRegAt 1614 = 9540 ∧ dstRegAt 1616 = 13 ∧ dstRegAt 1617 = 7813 ∧ dstRegAt 1618 = 7814 ∧
    dstRegAt 1619 = 7815 ∧ dstRegAt 1620 = 7816 ∧ dstRegAt 1621 = 7817 ∧ dstRegAt 1625 = 7821 ∧
    dstRegAt 1627 = 7823 := by
  decide +kernel


private theorem sP_ptS5_it0 {p : Params} {L : Launch} {g w : Nat} {v : V} {t : TState}
    (hat : AtD p L g w ⟨.ptS .steady true 0, v, 0⟩ t) :
    Lands (code p L g w) (Paths1.path_entry_360 ++ Paths1.path_entry_357)
      (D.mk' (.ptP .steady true 1) v) { t with pc := t.pc + 1, sub := 0 } := by
  obtain ⟨hpc, hft, hsub, hacc, hst, hsr⟩ := hat
  have hpt := hsr.2.1
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptF] at hpt
  obtain ⟨-, h522, -, -, -, -⟩ := hpt
  have h7295 : t.regs 7295 = some (b64 (L.localBase + 96)) := by
    have := hst.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at this; exact this
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
    at hpc hft hacc hsub
  subst hpc hft hsub
  dsimp only at h522 h7295 hst hsr hacc
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_360, Paths1.path_entry_357, List.append]
    pcc_loader [h522, h7295]
  · refine ⟨rfl, rfl, rfl, hacc, startRegs_over hst,
      sP_toPtP hsr sP_fixed_over (fun _ j => sP_sz_over j) ?_⟩
    simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptF]
    refine ⟨?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    all_goals pcc_post []

private theorem sP_ptS5_it1 {p : Params} {L : Launch} {g w : Nat} {v : V} {t : TState}
    (hat : AtD p L g w ⟨.ptS .steady true 1, v, 0⟩ t) :
    Lands (code p L g w) Paths1.path_entry_360
      (D.mk' (.lw .steady true 0) v) { t with pc := t.pc + 1, sub := 0 } := by
  obtain ⟨hpc, hft, hsub, hacc, hst, hsr⟩ := hat
  have hpt := hsr.2.1
  have hsu := hsr.1
  have hsz := hsr.2.2.1 rfl
  have hS := hsr.2.2.2.2.2.2.2.1 rfl
  obtain ⟨h1605, h1609, h1607, hrow⟩ := hsr.2.2.2.2.2.2.2.2.2 ⟨rfl, rfl⟩
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptF] at hpt
  obtain ⟨-, h522, -, -, -, -⟩ := hpt
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
    at hpc hft hacc hsub
  have hacc' : acc = [] := by simpa [accOf] using hacc
  subst hpc hft hsub hacc'
  dsimp only at h522 hst hsu hsz hS h1605 h1609 h1607 hrow
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_360]
    pcc_loader [h522]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ⟨setupRegs_over hsu,
      szReady_frame hsz fun j _ => sP_sz_over j, steadyRegs_frame hS sP_fixed_over,
      ?_, ?_, ?_, steadyRowRegs_frame hrow sP_fixed_over⟩, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
    · pcc_post [h1605]
    · pcc_post [h1609]
    · pcc_post [h1607]

private theorem sP_stepAt_ptS5 {p : Params} {L : Launch} {g w : Nat} {it : Fin 2} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.ptS .steady true it, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_store_11) rfl rfl
    fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  have hpt := hat.2.2.2.2.2.2.1
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptF] at hpt
  obtain ⟨h1625, h1627⟩ := (hpt.2.2.2.2.2 (by decide)).2
  have hsub0 : t.sub = 0 := hat.2.2.1
  dsimp only [Shard1.instr_store_11] at hf
  rcases fires_st_local_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl
    (.inr rfl) rfl rfl rfl hsub0 h1627 h1625 with ⟨v', -, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    rw [sP_afterStore1 _ _ hsub0]
    fin_cases it
    · exact PostS.lands (by simp [code, succ])
        (Step.checkCodeTable_append Paths1.path_entry_360_ok
          Paths1.path_entry_357_ok)
        (sP_ptS5_it0 hat)
    · exact PostS.lands (by simp [code, succ, pkStart])
        Paths1.path_entry_360_ok
        (sP_ptS5_it1 hat)
  · cases hu


private theorem sP_ptD :
    dstRegAt 1209 = 9538 ∧ dstRegAt 1211 = 10 ∧ dstRegAt 1212 = 7708 ∧ dstRegAt 1213 = 7709 ∧
    dstRegAt 1214 = 7710 ∧ dstRegAt 1215 = 7711 ∧ dstRegAt 1216 = 7712 ∧ dstRegAt 1220 = 7716 ∧
    dstRegAt 1222 = 7718 := by
  decide +kernel

private theorem sP_ptD2 : dstRegAt 1227 = 2066 ∧ dstRegAt 1233 = 2072 ∧ dstRegAt 1237 = 2076 ∧
    dstRegAt 1140 = 1139 ∧ dstRegAt 1204 = 1141 ∧ dstRegAt 1142 = 2064 := by
  decide +kernel

private theorem sP_ptS3_it0 {p : Params} {L : Launch} {g w : Nat} {v : V} {t : TState}
    (hat : AtD p L g w ⟨.ptS .warm true 0, v, 0⟩ t) :
    Lands (code p L g w) (Paths1.path_entry_275 ++ Paths1.path_entry_272)
      (D.mk' (.ptP .warm true 1) v) { t with pc := t.pc + 1, sub := 0 } := by
  obtain ⟨hpc, hft, hsub, hacc, hst, hsr⟩ := hat
  have hpt := hsr.2.1
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptD] at hpt
  obtain ⟨-, h522, -, -, -, -⟩ := hpt
  have h7295 : t.regs 7295 = some (b64 (L.localBase + 96)) := by
    have := hst.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at this; exact this
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
    at hpc hft hacc hsub
  subst hpc hft hsub
  dsimp only at h522 h7295 hst hsr hacc
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_275, Paths1.path_entry_272, List.append]
    pcc_loader [h522, h7295]
  · refine ⟨rfl, rfl, rfl, hacc, startRegs_over hst,
      sP_toPtP hsr sP_fixed_over (fun _ j => sP_sz_over j) ?_⟩
    simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptD]
    refine ⟨?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    all_goals pcc_post []

private theorem sP_ptS3_it1 {p : Params} {L : Launch} {g w : Nat} {v : V} {t : TState}
    (hat : AtD p L g w ⟨.ptS .warm true 1, v, 0⟩ t) :
    Lands (code p L g w) (Paths1.path_entry_275 ++ Paths1.path_entry_276)
      (D.mk' (.lw .warm true 0) v) { t with pc := t.pc + 1, sub := 0 } := by
  obtain ⟨hpc, hft, hsub, hacc, hst, hsr⟩ := hat
  have hpt := hsr.2.1
  have hsu := hsr.1
  have hsz := hsr.2.2.1 rfl
  have hW := hsr.2.2.2.2.1 rfl
  obtain ⟨h1140, h1204, h1142⟩ := hsr.2.2.2.2.2.2.1 ⟨rfl, rfl⟩
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptD] at hpt
  obtain ⟨-, h522, -, -, -, -⟩ := hpt
  have h1061 : t.regs 1061 = some (b32 (g % L.block)) := by
    have := hst.1; simp only [rStart_eq] at this; exact this
  have h2535 : t.regs 2535 = some (b32 L.sharedBase) := by
    have := hst.2.2.2.2.1; simp only [rStart_eq] at this; exact this
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
    at hpc hft hacc hsub
  have hacc' : acc = [] := by simpa [accOf] using hacc
  subst hpc hft hsub hacc'
  simp only [sP_ptD2] at h1140 h1204 h1142
  dsimp only at h522 h1061 h2535 hst hsu hsz hW h1140 h1204 h1142
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_275, Paths1.path_entry_276, List.append]
    pcc_loader [h522, h1061, h2535]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ⟨setupRegs_over hsu,
      szReady_frame hsz fun j _ => sP_sz_over j, sP_warm_frame hW sP_warm_over,
      ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
    all_goals simp only [sP_ptD2]
    · pcc_post [h1140]
    · pcc_post [h1204]
    · pcc_read_eval []
    · simp only [PTX.V5.Tactics.reduceToRegsOver, swz, xor32, andi, shru, addi, add32, shl,
        r32, i32, sbW, tidW, truncBits_idem, w32]
    · simp only [PTX.V5.Tactics.reduceToRegsOver, swz, xor32, andi, shru, addi, add32, shl,
        r32, i32, sbW, tidW, truncBits_idem, w32]
    · pcc_post [h1142]

private theorem sP_stepAt_ptS3 {p : Params} {L : Launch} {g w : Nat} {it : Fin 2} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.ptS .warm true it, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_store_7) rfl rfl
    fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  have hpt := hat.2.2.2.2.2.2.1
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptD] at hpt
  obtain ⟨h1220, h1222⟩ := (hpt.2.2.2.2.2 (by decide)).2
  have hsub0 : t.sub = 0 := hat.2.2.1
  dsimp only [Shard1.instr_store_7] at hf
  rcases fires_st_local_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl
    (.inr rfl) rfl rfl rfl hsub0 h1222 h1220 with ⟨v', -, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    rw [sP_afterStore1 _ _ hsub0]
    fin_cases it
    · exact PostS.lands (by simp [code, succ])
        (Step.checkCodeTable_append Paths1.path_entry_275_ok Paths1.path_entry_272_ok)
        (sP_ptS3_it0 hat)
    · exact PostS.lands (by simp [code, succ, pkStart])
        (Step.checkCodeTable_append Paths1.path_entry_275_ok Paths1.path_entry_276_ok)
        (sP_ptS3_it1 hat)
  · cases hu


private theorem sP_ptC :
    dstRegAt 963 = 9537 ∧ dstRegAt 965 = 9 ∧ dstRegAt 966 = 7654 ∧ dstRegAt 967 = 7655 ∧
    dstRegAt 968 = 7656 ∧ dstRegAt 969 = 7657 ∧ dstRegAt 970 = 7658 ∧ dstRegAt 974 = 7662 ∧
    dstRegAt 976 = 7664 := by
  decide +kernel

private theorem sP_ptC2 : dstRegAt 991 = 1988 ∧ dstRegAt 995 = 1992 ∧ dstRegAt 1001 = 1997 ∧
    srcRegAt 1011 2 = 169 ∧ dstRegAt 958 = 1122 ∧ dstRegAt 926 = 1119 ∧ dstRegAt 907 = 1116 ∧
    dstRegAt 913 = 7174 := by
  decide +kernel

private theorem sP_ptS2_it0 {p : Params} {L : Launch} {g w : Nat} {v : V} {t : TState}
    (hat : AtD p L g w ⟨.ptS .warm false 0, v, 0⟩ t) :
    Lands (code p L g w) (Paths1.path_entry_215 ++ Paths1.path_entry_212)
      (D.mk' (.ptP .warm false 1) v) { t with pc := t.pc + 1, sub := 0 } := by
  obtain ⟨hpc, hft, hsub, hacc, hst, hsr⟩ := hat
  have hpt := hsr.2.1
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptC] at hpt
  obtain ⟨-, h522, -, -, -, -⟩ := hpt
  have h7295 : t.regs 7295 = some (b64 (L.localBase + 96)) := by
    have := hst.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at this; exact this
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
    at hpc hft hacc hsub
  subst hpc hft hsub
  dsimp only at h522 h7295 hst hsr hacc
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_215, Paths1.path_entry_212, List.append]
    pcc_loader [h522, h7295]
  · refine ⟨rfl, rfl, rfl, hacc, startRegs_over hst,
      sP_toPtP hsr sP_fixed_over (fun h => absurd h (by decide)) ?_⟩
    simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptC]
    refine ⟨?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    all_goals pcc_post []

private theorem sP_setp1000 {L : Launch} {g : Nat} {m : List (Nat × Value)}
    {regs : Nat → Option Value}
    {cf : Option Bool} {a : BitVec 64} {rest : List (Nat × Instr)} {t' : TState}
    (ha : toRegsOver m regs 1993 = some (w32 a))
    (hrest : execPath [] L g rest
      ⟨1001, toRegsOver ((dstRegAt 1000, .pred (scmpi .lt .s a 0)) :: m) regs,
        cf, 0, [], none⟩ = some t') :
    execPath [] L g ((1000, ⟨none, .int ⟨.setp .lt none, .int .s 32, false, [some 168],
      [.reg 1993, .imm 0]⟩⟩) :: rest) ⟨1000, toRegsOver m regs, cf, 0, [], none⟩ = some t' := by
  pcc_loader [ha]
  exact hrest

private theorem sP_setp1002 {L : Launch} {g : Nat} {m : List (Nat × Value)}
    {regs : Nat → Option Value}
    {cf : Option Bool} {a : BitVec 64} {t' : TState}
    (ha : toRegsOver m regs 1997 = some (w32 a))
    (hrest : some (⟨1003, toRegsOver ((dstRegAt 1002, .pred (scmpi .gt .s a 0)) :: m) regs,
      cf, 0, [], none⟩ : TState) = some t') :
    execPath [] L g [(1002, ⟨none, .int ⟨.setp .gt none, .int .s 32, false, [some 169],
      [.reg 1997, .imm 0]⟩⟩)] ⟨1002, toRegsOver m regs, cf, 0, [], none⟩ = some t' := by
  pcc_loader [ha]
  exact hrest

private theorem sP_ptS2_it1 {p : Params} {L : Launch} {g w : Nat} {v : V} {t : TState}
    (hat : AtD p L g w ⟨.ptS .warm false 1, v, 0⟩ t) :
    Lands (code p L g w) (Paths1.path_entry_215 ++ Paths1.path_entry_216)
      (D.mk' (.lw .warm false 0)
        { v with len := (sel (scmpi .lt .s (startWarm v) 0) (i32 0) (lenWarm L g v)) })
      { t with pc := t.pc + 1, sub := 0 } := by
  obtain ⟨hpc, hft, hsub, hacc, hst, hsr⟩ := hat
  have hpt := hsr.2.1
  have hsu := hsr.1
  have hW := hsr.2.2.2.2.1 rfl
  have h958 := hsr.2.2.2.2.2.1 ⟨rfl, Bool.false_ne_true⟩
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptC] at hpt
  obtain ⟨-, h522, -, -, -, -⟩ := hpt
  have h1061 : t.regs 1061 = some (b32 (g % L.block)) := by
    have := hst.1; simp only [rStart_eq] at this; exact this
  have h2535 : t.regs 2535 = some (b32 L.sharedBase) := by
    have := hst.2.2.2.2.1; simp only [rStart_eq] at this; exact this
  have h1086 : t.regs 1086 = some (w32 v.ukw) := by
    have := hsu.2.1; simp only [rSetup_eq] at this; exact this
  have h1119 := hW.2.2.2.2.2.2.2.2
  have h1116 := hW.2.2.2.2.1
  have h7174 := hW.1
  simp only [sP_ptC2] at h958 h1119 h1116 h7174
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
    at hpc hft hacc hsub
  have hacc' : acc = [] := by simpa [accOf] using hacc
  subst hpc hft hsub hacc'
  dsimp only at h522 h1061 h2535 h1086 h1119 h1116 h7174 h958 hst hsu hW
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl, execPath_core_eq (by decide +kernel),
      ← List.take_append_drop 19 Paths1.path_entry_216]
    generalize hT : List.drop 19 Paths1.path_entry_216 = T
    dsimp only [Paths1.path_entry_215, Paths1.path_entry_216, List.take, List.append]
    pcc_loader [h522, h1061, h2535, h1086, h1119, h1116, h7174]
    subst hT
    dsimp only [Paths1.path_entry_216, List.drop]
    apply sP_setp1000 (by simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl)
    sP_selp []
    apply sP_setp1002 (by simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl)
    rfl
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ⟨setupRegs_over hsu,
      fun j hj => absurd hj (Nat.not_lt_zero _), sP_warm_frame hW sP_warm_over,
      ?_, ?_, ?_, ?_⟩, ?_, fun h => absurd h (by decide)⟩
    all_goals simp only [sP_ptC2, cpPc, pk, List.getD_cons_zero, List.getD_cons_succ,
      Fin.val_zero, Nat.reduceSub, Nat.reduceMul]
    · pcc_post [h958]
    · simp only [PTX.V5.Tactics.reduceToRegsOver, swz, xor32, andi, shru, addi, add32, shl, or32,
        rowsAt, r32, i32, sbW, tidW, truncBits_idem, w32]
    · simp only [PTX.V5.Tactics.reduceToRegsOver, swz, xor32, andi, shru, addi, add32, shl, or32,
        rowsAt, r32, i32, sbW, tidW, truncBits_idem, w32]
    · simp only [PTX.V5.Tactics.reduceToRegsOver, sel, scmpi_eq_setp, compare, lenWarm,
        startWarm, sub32, or32, andi, shru, shl, r32, i32, tidW, truncBits_idem, w32]
    · intro _
      simp only [PTX.V5.Tactics.reduceToRegsOver, sel, scmpi_eq_setp, compare, lenWarm,
        startWarm, sub32, or32, andi, shru, shl, r32, i32, tidW, truncBits_idem,
        reduceCtorEq, ↓reduceIte, ge_iff_le, Nat.cast_zero, mul_zero]

private theorem sP_stepAt_ptS2 {p : Params} {L : Launch} {g w : Nat} {it : Fin 2} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.ptS .warm false it, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_store_6) rfl rfl
    fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  have hpt := hat.2.2.2.2.2.2.1
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptC] at hpt
  obtain ⟨h974, h976⟩ := (hpt.2.2.2.2.2 (by decide)).2
  have hsub0 : t.sub = 0 := hat.2.2.1
  dsimp only [Shard1.instr_store_6] at hf
  rcases fires_st_local_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl
    (.inr rfl) rfl rfl rfl hsub0 h976 h974 with ⟨v', -, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    rw [sP_afterStore1 _ _ hsub0]
    fin_cases it
    · exact PostS.lands (by simp [code, succ])
        (Step.checkCodeTable_append Paths1.path_entry_215_ok Paths1.path_entry_212_ok)
        (sP_ptS2_it0 hat)
    · exact PostS.lands (by simp [code, succ, pkStart])
        (Step.checkCodeTable_append Paths1.path_entry_215_ok Paths1.path_entry_216_ok)
        (sP_ptS2_it1 hat)
  · cases hu


private theorem sP_ptE :
    dstRegAt 1433 = 9539 ∧ dstRegAt 1435 = 12 ∧ dstRegAt 1436 = 7769 ∧ dstRegAt 1437 = 7770 ∧
    dstRegAt 1438 = 7771 ∧ dstRegAt 1439 = 7772 ∧ dstRegAt 1440 = 7773 ∧ dstRegAt 1444 = 7777 ∧
    dstRegAt 1446 = 7779 := by
  decide +kernel

private theorem sP_ptE2 : dstRegAt 1459 = 1152 ∧ dstRegAt 1463 = 1153 ∧ dstRegAt 1467 = 2155 ∧
    srcRegAt 1476 2 = 212 ∧ dstRegAt 1428 = 1151 ∧ dstRegAt 1396 = 1144 ∧ dstRegAt 1397 = 1145 ∧
    dstRegAt 1387 = 1146 ∧ dstRegAt 1389 = 1147 := by
  decide +kernel

private theorem sP_setp1468 {L : Launch} {g : Nat} {m : List (Nat × Value)}
    {regs : Nat → Option Value}
    {cf : Option Bool} {a : BitVec 64} {t' : TState}
    (ha : toRegsOver m regs 2155 = some (w32 a))
    (hrest : some (⟨1469, toRegsOver ((dstRegAt 1468, .pred (scmpi .gt .s a 0)) :: m) regs,
      cf, 0, [], none⟩ : TState) = some t') :
    execPath [] L g [(1468, ⟨none, .int ⟨.setp .gt none, .int .s 32, false, [some 212],
      [.reg 2155, .imm 0]⟩⟩)] ⟨1468, toRegsOver m regs, cf, 0, [], none⟩ = some t' := by
  pcc_loader [ha]
  exact hrest

private theorem sP_ptS4_it0 {p : Params} {L : Launch} {g w : Nat} {v : V} {t : TState}
    (hat : AtD p L g w ⟨.ptS .steady false 0, v, 0⟩ t) :
    Lands (code p L g w) (Paths1.path_entry_320 ++ Paths1.path_entry_317)
      (D.mk' (.ptP .steady false 1) v) { t with pc := t.pc + 1, sub := 0 } := by
  obtain ⟨hpc, hft, hsub, hacc, hst, hsr⟩ := hat
  have hpt := hsr.2.1
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptE] at hpt
  obtain ⟨-, h522, -, -, -, -⟩ := hpt
  have h7295 : t.regs 7295 = some (b64 (L.localBase + 96)) := by
    have := hst.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at this; exact this
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
    at hpc hft hacc hsub
  subst hpc hft hsub
  dsimp only at h522 h7295 hst hsr hacc
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_320, Paths1.path_entry_317, List.append]
    pcc_loader [h522, h7295]
  · refine ⟨rfl, rfl, rfl, hacc, startRegs_over hst,
      sP_toPtP hsr sP_fixed_over (fun h => absurd h (by decide)) ?_⟩
    simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptE]
    refine ⟨?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    all_goals pcc_post []

private theorem sP_ptS4_it1 {p : Params} {L : Launch} {g w : Nat} {v : V} {t : TState}
    (hat : AtD p L g w ⟨.ptS .steady false 1, v, 0⟩ t) :
    Lands (code p L g w) (Paths1.path_entry_320 ++ Paths1.path_entry_321)
      (D.mk' (.lw .steady false 0)
        { v with len := (sel (scmpi .lt .s (startWarm v) 0) (i32 0) (lenSteady L g v)) })
      { t with pc := t.pc + 1, sub := 0 } := by
  obtain ⟨hpc, hft, hsub, hacc, hst, hsr⟩ := hat
  have hpt := hsr.2.1
  have hsu := hsr.1
  have hS := hsr.2.2.2.2.2.2.2.1 rfl
  have h1428 := hsr.2.2.2.2.2.2.2.2.1 ⟨rfl, Bool.false_ne_true⟩
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptE] at hpt
  obtain ⟨-, h522, -, -, -, -⟩ := hpt
  have h1061 : t.regs 1061 = some (b32 (g % L.block)) := by
    have := hst.1; simp only [rStart_eq] at this; exact this
  have h2535 : t.regs 2535 = some (b32 L.sharedBase) := by
    have := hst.2.2.2.2.1; simp only [rStart_eq] at this; exact this
  have h1086 : t.regs 1086 = some (w32 v.ukw) := by
    have := hsu.2.1; simp only [rSetup_eq] at this; exact this
  have h1144 := hS.2.2.2.1
  have h1145 := hS.2.2.2.2.1
  have h1146 := hS.2.2.2.2.2.1
  have h1147 := hS.2.2.2.2.2.2.1
  simp only [sP_ptE2] at h1428 h1144 h1145 h1146 h1147
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
    at hpc hft hacc hsub
  have hacc' : acc = [] := by simpa [accOf] using hacc
  subst hpc hft hsub hacc'
  dsimp only at h522 h1061 h2535 h1086 h1144 h1145 h1146 h1147 h1428 hst hsu hS
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_320, Paths1.path_entry_321, List.append]
    pcc_loader [h522, h1061, h2535, h1086, h1144, h1145, h1146, h1147]
    sP_selp []
    apply sP_setp1468 (by simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl)
    rfl
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ⟨setupRegs_over hsu,
      fun j hj => absurd hj (Nat.not_lt_zero _), sP_steady_frame hS sP_steady_over,
      ?_, ?_, ?_, ?_⟩, ?_, fun h => absurd h (by decide)⟩
    all_goals simp only [sP_ptE2, cpPc, pk, List.getD_cons_zero,
      List.getD_cons_succ, Fin.val_zero, Nat.reduceSub, Nat.reduceMul]
    · pcc_post [h1428]
    · simp only [PTX.V5.Tactics.reduceToRegsOver, sel, scmpi_eq_setp, compare, lenSteady,
        startWarm, sub32, add32, andi, shru, shl, r32, i32, tidW, truncBits_idem, w32,
        ge_iff_le]
      rfl
    · simp only [PTX.V5.Tactics.reduceToRegsOver, swz, xor32, andi, shru, addi, add32, shl, or32,
        rowsAt, r32, i32, sbW, tidW, truncBits_idem, w32]
    · simp only [PTX.V5.Tactics.reduceToRegsOver, swz, xor32, andi, shru, addi, add32, shl, or32,
        rowsAt, r32, i32, sbW, tidW, truncBits_idem, w32]
    · intro _
      simp only [PTX.V5.Tactics.reduceToRegsOver, sel, scmpi_eq_setp, compare, lenSteady,
        startWarm, sub32, add32, andi, shru, shl, r32, i32, tidW, truncBits_idem,
        reduceCtorEq, ↓reduceIte, ge_iff_le, Nat.cast_zero, mul_zero]
      rfl

private theorem sP_stepAt_ptS4 {p : Params} {L : Launch} {g w : Nat} {it : Fin 2} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.ptS .steady false it, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_store_10) rfl rfl
    fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  have hpt := hat.2.2.2.2.2.2.1
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptE] at hpt
  obtain ⟨h1444, h1446⟩ := (hpt.2.2.2.2.2 (by decide)).2
  have hsub0 : t.sub = 0 := hat.2.2.1
  dsimp only [Shard1.instr_store_10] at hf
  rcases fires_st_local_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl
    (.inr rfl) rfl rfl rfl hsub0 h1446 h1444 with ⟨v', -, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    rw [sP_afterStore1 _ _ hsub0]
    fin_cases it
    · exact PostS.lands (by simp [code, succ])
        (Step.checkCodeTable_append Paths1.path_entry_320_ok Paths1.path_entry_317_ok)
        (sP_ptS4_it0 hat)
    · exact PostS.lands (by simp [code, succ, pkStart])
        (Step.checkCodeTable_append Paths1.path_entry_320_ok Paths1.path_entry_321_ok)
        (sP_ptS4_it1 hat)
  · cases hu


theorem stepAt_pgLd {p : Params} {L : Launch} {g w : Nat} {per : Per} {it : Fin 2} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.pgLd per it, v, k⟩ := by
  cases per
  · exact sP_stepAt_pgLd_prime
  · exact sP_stepAt_pgLd_warm
  · exact sP_stepAt_pgLd_steady

theorem stepAt_pgSt {p : Params} {L : Launch} {g w : Nat} {per : Per} {it : Fin 2} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.pgSt per it, v, k⟩ := by
  cases per
  · exact sP_stepAt_pgSt_prime
  · exact sP_stepAt_pgSt_warm
  · exact sP_stepAt_pgSt_steady

theorem stepAt_rwSt {p : Params} {L : Launch} {g w : Nat} {per : Per} {it : Fin 2} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.rwSt per it, v, k⟩ := by
  fin_cases it <;> cases per
  · exact sP_stepAt_rwSt_prime0
  · exact sP_stepAt_rwSt_warm0
  · exact sP_stepAt_rwSt_steady0
  · exact sP_stepAt_rwSt_prime1
  · exact sP_stepAt_rwSt_warm1
  · exact sP_stepAt_rwSt_steady1

theorem stepAt_ptS {p : Params} {L : Launch} {g w : Nat} {per : Per} {half : Bool}
    {it : Fin 2}
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.ptS per half it, v, k⟩ := by
  cases per <;> cases half
  · exact sP_stepAt_ptS0
  · exact sP_stepAt_ptS1
  · exact sP_stepAt_ptS2
  · exact sP_stepAt_ptS3
  · exact sP_stepAt_ptS4
  · exact sP_stepAt_ptS5


private theorem sR_if_pos {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by split_ifs; rfl

private theorem sR_if_neg {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by split_ifs; rfl

private theorem sR_natCast_ne (a b : Nat) : ((a : Int) ≠ (b : Int)) ↔ (a ≠ b) :=
  not_congr Int.ofNat_inj

private theorem sR_mod32_mod64 (n : Nat) :
    n % 4294967296 % 18446744073709551616 = n % 4294967296 :=
  Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))

private theorem sR_trunc32_idem (x : BitVec 64) :
    truncBits 32 (truncBits 32 x) = truncBits 32 x := by
  simp [truncBits]

private theorem sR_execPath_ite_true {A : List Assumption} {L : Launch} {g : Nat}
    {path : List (Nat × Instr)} {c : Prop} [Decidable c] {t1 t2 : TState} {r : Option TState}
    (hc : c) (h : execPath A L g path t1 = r) :
    execPath A L g path (if c then t1 else t2) = r := by
  rw [sR_if_pos hc]; exact h

private theorem sR_execPath_ite_false {A : List Assumption} {L : Launch} {g : Nat}
    {path : List (Nat × Instr)} {c : Prop} [Decidable c] {t1 t2 : TState} {r : Option TState}
    (hc : ¬c) (h : execPath A L g path t2 = r) :
    execPath A L g path (if c then t1 else t2) = r := by
  rw [sR_if_neg hc]; exact h

private theorem sR_toSigned32_mod (n : Nat) :
    toSigned 32 (BitVec.ofNat 64 (n % 4294967296)) = toSigned 32 (BitVec.ofNat 64 n) := by
  simp only [toSigned, BitVec.toNat_ofNat, Nat.reducePow, sR_mod32_mod64]
  have h : n % 18446744073709551616 % 4294967296 = n % 4294967296 := by
    rw [Nat.mod_mod_of_dvd _ (by decide)]
  simp only [Nat.mod_mod, h]

private theorem sR_toSigned32_trunc (x : BitVec 64) :
    toSigned 32 (truncBits 32 x) = toSigned 32 x := by
  simp only [toSigned, truncBits, BitVec.toNat_ofNat, Nat.reducePow, sR_mod32_mod64, Nat.mod_mod]

private theorem sR_execInstr_div_s32_ok {L : Launch} {g d : Nat} {a b : Opnd} {t : TState}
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

private theorem sR_execPath_cons_div_s32_ok {L : Launch} {g pc pc0 sub d : Nat} {a b : Opnd}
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
  have hx := sR_execInstr_div_s32_ok rfl hloc ha hb hd
  simp only [PTX.next, setReg_mk_toRegsOver] at hx
  exact (execPath_cons_some hpc hx).trans hrest

private theorem sR_execInstr_div_u32_ok {L : Launch} {g d : Nat} {a b : Opnd} {t : TState}
    {va vb : BitVec 64} {q : Int}
    (hf : t.fault = none)
    (hloc : (Op.int ⟨.div, .int .u 32, false, [some d], [a, b]⟩).isLocal = true)
    (ha : readBits L g t 32 a = .ok va) (hb : readBits L g t 32 b = .ok vb)
    (hd : intDiv .u 32 va vb = .ok q) :
    execInstr [] L g ⟨none, .int ⟨.div, .int .u 32, false, [some d], [a, b]⟩⟩ t =
      some (PTX.next (setReg t d (.bits 32 (intBits 32 q)))) := by
  apply execInstr_unguarded hf hloc
  rw [execLocalA_nil]
  simp [execLocal, Op.rule, IntInstr.rule, execInt, DType.intLanes?, DType.width,
    ha, hb, hd, bind, Except.bind, pure, Except.pure, intResult]

private theorem sR_execPath_cons_div_u32_ok {L : Launch} {g pc pc0 sub d : Nat} {a b : Opnd}
    {rest : List (Nat × Instr)} {m : List (Nat × Value)} {regs : Nat → Option Value}
    {cf : Option Bool} {acc : List Value} {t' : TState} {va vb : BitVec 64} {q : Int}
    (hpc : pc = pc0)
    (hloc : (Op.int ⟨.div, .int .u 32, false, [some d], [a, b]⟩).isLocal = true)
    (ha : readBits L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 a = .ok va)
    (hb : readBits L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 b = .ok vb)
    (hd : intDiv .u 32 va vb = .ok q)
    (hrest : execPath [] L g rest
      ⟨pc + 1, toRegsOver (insReg d (.bits 32 (intBits 32 q)) m) regs,
        cf, sub, acc, none⟩ = some t') :
    execPath [] L g
      ((pc0, ⟨none, .int ⟨.div, .int .u 32, false, [some d], [a, b]⟩⟩) :: rest)
      ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ = some t' := by
  have hx := sR_execInstr_div_u32_ok rfl hloc ha hb hd
  simp only [PTX.next, setReg_mk_toRegsOver] at hx
  exact (execPath_cons_some hpc hx).trans hrest

private theorem sR_execInstr_selp_b32 {L : Launch} {g d p : Nat} {a b : Opnd} {t : TState}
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

private theorem sR_execPath_cons_selp {L : Launch} {g pc pc0 sub d p : Nat} {a b : Opnd}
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
      ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ = some t' := by
  have hx := sR_execInstr_selp_b32 (L := L) (g := g) rfl hloc hp ha hb
  simp only [PTX.next, setReg_mk_toRegsOver] at hx
  exact (execPath_cons_some hpc hx).trans hrest

private theorem sR_min_beq_max : (IntOp.min false == IntOp.max false) = false := rfl
local macro "sR_pcc_step" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    first
      | (apply sR_execPath_cons_div_u32_ok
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
         (on_goal 1 => (simp only [$ts,*]; first | rfl | assumption))
         (try simp only [PTX.V5.Tactics.reduceInsReg]))
      | (pcc_unroll_step [Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
           Int.ofNat_eq_natCast, $ts,*]
         try simp only [Bool.bne_false, Bool.bne_true, Bool.false_eq_true, Bool.not_false,
           Bool.not_true, ↓reduceIte, Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow,
           Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]
         try (first
           | (apply sR_execPath_ite_true; on_goal 1 =>
               (simp_all [sR_mod32_mod64, sR_trunc32_idem, sR_toSigned32_mod,
                  sR_toSigned32_trunc, ge_iff_le, sR_natCast_ne, Int.ofNat_inj,
                  Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_true, Bool.and_eq_false_iff,
                  Bool.or_eq_true, Bool.or_eq_false_iff, Bool.false_eq_true, ↓reduceIte,
                  decide_eq_true_eq, decide_eq_false_iff_not, Int.not_lt, Int.not_le]
                (try grind)
                done))
           | (apply sR_execPath_ite_false; on_goal 1 =>
               (simp_all [sR_mod32_mod64, sR_trunc32_idem, sR_toSigned32_mod,
                  sR_toSigned32_trunc, ge_iff_le, sR_natCast_ne, Int.ofNat_inj,
                  Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_true, Bool.and_eq_false_iff,
                  Bool.or_eq_true, Bool.or_eq_false_iff, Bool.false_eq_true, ↓reduceIte,
                  decide_eq_true_eq, decide_eq_false_iff_not, Int.not_lt, Int.not_le]
                (try grind)
                done))))
      | (apply sR_execPath_cons_selp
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
      | (apply sR_execPath_cons_div_s32_ok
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
         (on_goal 1 => (simp only [$ts,*]; first | rfl | assumption))
         (try simp only [PTX.V5.Tactics.reduceInsReg]))))

local macro "sR_pcc0_step" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    first
      | (pcc_unroll_step [Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
           Int.ofNat_eq_natCast, $ts,*])
      | (apply sR_execPath_cons_selp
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
         (try simp only [PTX.V5.Tactics.reduceInsReg]))))

/-- `sR_pcc` without symbolic-branch resolution (stops at an unresolved guard). -/
local macro "sR_pcc0" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try rw [execPath_core_eq (by decide +kernel)]
    try rw [PTX.V5.Cert.init_tstate_toRegs]
    try pcc_over_init
    (repeat sR_pcc0_step [w32, w64, decide_true, decide_false, $ts,*])
    try rfl))

/-- Run a loader path from an overlay state (`execPath_core_eq` first). -/
local macro "sR_pcc" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try rw [execPath_core_eq (by decide +kernel)]
    try rw [PTX.V5.Cert.init_tstate_toRegs]
    try pcc_over_init
    (repeat sR_pcc_step [w32, w64, decide_true, decide_false, $ts,*])
    try rfl))

private theorem sR_param19 : param 19 =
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

private theorem sR_lParam19 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
      ptrbf16gmemalign16o1i64div8_0_param_19" = some (BitVec.ofNat 64 p.batch) := by
  rw [← sR_param19]; exact (hp.values (19, p.batch) (by simp [Params.scalarWords])).2

private theorem sR_sz_over {m : List (Nat × Value)} {base : Nat → Option Value} {k : Nat}
    (j : Fin 16)
    (h : (List.finRange 16).all (fun j => freshFrom (m.map Prod.fst) (cpAsyncSzAt (cpPc k j)))
      = true := by simp only [List.map_cons, List.map_nil]; decide +kernel) :
    toRegsOver m base (cpAsyncSzAt (cpPc k j)) = base (cpAsyncSzAt (cpPc k j)) :=
  toRegsOver_of_fresh (List.all_eq_true.mp h j (List.mem_finRange _))

private def sR_steadyList : List Nat :=
  [1354, 371, 374, 907, 1396, 1397, 1387, 1389, 1390, 1394, 1395].map dstRegAt

private theorem sR_steady_frame {p : Params} {L : Launch} {g : Nat} {v : V} {t t' : TState}
    (h : SteadyRegs p L g v t) (heq : ∀ r ∈ sR_steadyList, t'.regs r = t.regs r) :
    SteadyRegs p L g v t' := by
  obtain ⟨h1, ⟨hr1, hr2⟩, h2, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨(heq _ (by simp [sR_steadyList])).trans h1,
    ⟨(heq _ (by simp [sR_steadyList])).trans hr1, (heq _ (by simp [sR_steadyList])).trans hr2⟩,
    (heq _ (by simp [sR_steadyList])).trans h2, (heq _ (by simp [sR_steadyList])).trans h4,
    (heq _ (by simp [sR_steadyList])).trans h5, (heq _ (by simp [sR_steadyList])).trans h6,
    (heq _ (by simp [sR_steadyList])).trans h7, (heq _ (by simp [sR_steadyList])).trans h8,
    (heq _ (by simp [sR_steadyList])).trans h9, (heq _ (by simp [sR_steadyList])).trans h10⟩

private theorem sR_row_frame {L : Launch} {g : Nat} {t t' : TState} (h : SteadyRowRegs L g t)
    (heq : ∀ r ∈ [dstRegAt 1459, dstRegAt 1463], t'.regs r = t.regs r) :
    SteadyRowRegs L g t' :=
  ⟨(heq _ (by simp)).trans h.1, (heq _ (by simp)).trans h.2⟩

private theorem sR_list_over {l : List Nat} {m : List (Nat × Value)} {base : Nat → Option Value}
    (h : l.all (freshFrom (m.map Prod.fst)) = true) :
    ∀ r ∈ l, toRegsOver m base r = base r :=
  fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp h r hr)

private def sR_warmList : List Nat :=
    [913, 675, 916, 371, 374, 907, 912, 906, 538, 926].map dstRegAt

private theorem sR_warm_frame {L : Launch} {g w : Nat} {v : V} {t t' : TState}
    (h : WarmRegs L g w v t) (heq : ∀ r ∈ sR_warmList, t'.regs r = t.regs r) :
    WarmRegs L g w v t' := by
  obtain ⟨h1, h2, h3, ⟨hr1, hr2⟩, h4, h5, h6, h7, h8⟩ := h
  exact ⟨(heq _ (by simp [sR_warmList])).trans h1, (heq _ (by simp [sR_warmList])).trans h2,
    (heq _ (by simp [sR_warmList])).trans h3,
    ⟨(heq _ (by simp [sR_warmList])).trans hr1, (heq _ (by simp [sR_warmList])).trans hr2⟩,
    (heq _ (by simp [sR_warmList])).trans h4, (heq _ (by simp [sR_warmList])).trans h5,
    (heq _ (by simp [sR_warmList])).trans h6, (heq _ (by simp [sR_warmList])).trans h7,
    (heq _ (by simp [sR_warmList])).trans h8⟩

private theorem sR_wregs :
    dstRegAt 538 = 123 ∧ dstRegAt 1140 = 1139 ∧ dstRegAt 1142 = 2064 ∧ dstRegAt 1204 = 1141 ∧
    mbarAddrAt (slotPc 3) = 2063 ∧ mbarParAt (slotPc 3) = 2064 ∧
    cpTensorBarAt (tcPc 4 0) = 1140 ∧ mbarAddrAt (twPc 4) = 2039 ∧ dstRegAt 958 = 1122 := by
  decide +kernel

private theorem sR_u_beq : (some IType.u == some IType.s) = false := rfl

local macro "sR_val" : tactic => `(tactic| (
  simp only [PTX.skip, PTX.next, PTX.V5.Tactics.reduceToRegsOver]
  all_goals first
    | assumption
    | ((try simp only [w32, nslot, npar, sel, scmpi, compare, addi, add32, xor32, shl, r32, i32,
          truncBits_idem, ge_iff_le, sR_u_beq, Bool.false_eq_true, ↓reduceIte, addrU, laneW]);
        try rfl)))

private theorem sR_s_beq : (some IType.s == some IType.s) = true := rfl

local macro "sR_valx" : tactic => `(tactic| (
  simp only [PTX.skip, PTX.next, PTX.V5.Tactics.reduceToRegsOver]
  all_goals first
    | assumption
    | ((try simp only [w32, w64, row0, pgIdx, hiWord, shrur, zext, mul64, r64, add64, wide4,
          mulWide, or32, andi, shru, sub32, add32, shl, r32, i32, truncBits_idem, ge_iff_le,
          Fin.val_zero, Nat.cast_zero, sR_s_beq, sR_u_beq, Bool.false_eq_true, ↓reduceIte,
          Fin.isValue, Nat.reduceMul, Nat.reducePow, wideU4, lb, shl64, ptRow, sext, chosen]);
        try rfl)))

local macro "sR_fr" : term =>
  `(sR_list_over (by simp only [List.map_cons, List.map_nil]; decide +kernel))

private theorem sR_pregs :
    dstRegAt 675 = 7177 ∧ mbarAddrAt (slotPc 1) = 1925 ∧ mbarParAt (slotPc 1) = 1926 ∧
    mbarAddrAt (twPc 0) = 1889 ∧ mbarParAt (twPc 0) = 1890 := by
  decide +kernel

private theorem sR_regs :
    dstRegAt 371 = 7179 ∧ dstRegAt 374 = 7180 ∧ dstRegAt 25 = 2535 ∧ dstRegAt 1428 = 1151 ∧
    dstRegAt 1605 = 1170 ∧ dstRegAt 1607 = 2141 ∧ dstRegAt 1609 = 1171 ∧
    mbarAddrAt (slotPc 5) = 2140 ∧ mbarParAt (slotPc 5) = 2141 := by
  decide +kernel

private theorem sR_arr_sf {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.arrive .steady false, v, k⟩ := by
  have hsb := sbW_mod8 hp.shared.1
  have hcode : kernel.code[arrivePc 4]? = some ⟨none, .cpAsyncArrive true 1151 32 false⟩ :=
    s01_code (by kernel_rfl)
  refine sAt_of_post (hcode := hcode) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  have hreg : t.regs 1151 = some (w32 (add32 (sbW L) (shl v.slot 3))) := by
    have h := hat.2.2.2.2.2.2.2.2.1
    rwa [show dstRegAt 1428 = 1151 by decide +kernel] at h
  have hmb := mbarLoc_mod8 (L := L) (g := g) (off := 32) hreg
    (wrapAddr32_mod8 (add32_mod8 hsb (shl3_mod8 _)) (by decide))
  obtain ⟨-, hu⟩ := site_async_arrive (pc := arrivePc 4) hcode hcode (by simpa using hmb)
    (by intro h; cases h) hf
  obtain rfl := Option.some.inj hu
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, hsz, hs, h1428, -, hrow⟩ := hat
  have h2535 : t.regs 2535 = some (w32 (sbW L)) := by
    have h := hst.2.2.2.2.1; simp only [rStart_eq] at h; simpa [b32, w32, sbW] using h
  have h7179 : t.regs 7179 = some (w32 v.slot) := by
    have h := hs.2.1.1; simp only [sR_regs] at h; exact h
  have h7180 : t.regs 7180 = some (w32 v.par) := by
    have h := hs.2.1.2; simp only [sR_regs] at h; exact h
  refine PostS.lands (d' := D.mk' (.slot .steady true) v) (by simp [code, succ, afterArrive])
    Paths1.path_entry_353_ok ?_
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc] at hpc hft hsub hacc
  have hacc0 : acc = [] := by simp [hacc, hk0, accOf]
  have hsub0 : sub = 0 := by simp [hsub, hk0]
  subst hpc hft hsub0 hacc0
  dsimp only at h2535 h7179 h7180 hst hsu hsz hs hrow
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · simp only [PTX.next]
    rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_353]
    sR_pcc [h2535, h7179, h7180]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, setupRegs_over hsu, ?_⟩
    dsimp only
    refine ⟨sR_steady_frame hs (sR_list_over (by
        simp only [List.map_cons, List.map_nil]; decide +kernel)),
      szReady_frame hsz (fun j _ => sR_sz_over j),
      sR_row_frame hrow (sR_list_over (by
        simp only [List.map_cons, List.map_nil]; decide +kernel)), ?_⟩
    simp only [sR_regs]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [PTX.V5.Tactics.reduceToRegsOver] <;>
      simp only [w32, nslot, npar, sel, scmpi, compare, addi, add32, xor32, shl, r32, i32,
        truncBits_idem, ge_iff_le] <;> rfl

private theorem sR_post_comp {p : Params} {L : Launch} {g w : Nat} {d d' : D} {e : Event}
    {u t1 : TState}
    {pre : List (Nat × Instr)} (hn : (code p L g w).next d e = some (some d'))
    (hpre : checkCodeTable kernel pre)
    (hx : execPath Assumptions.all L g pre u = some t1)
    (hk : ∃ path, checkCodeTable kernel path ∧ Step.Lands (code p L g w) path d' t1) :
    PostS (code p L g w) d e u := by
  obtain ⟨path, hck, t', hx', ha, hi⟩ := hk
  refine PostS.lands hn (Step.checkCodeTable_append hpre hck) ⟨t', ?_, ha, hi⟩
  rw [execPath_append, hx, Option.bind_some, hx']

private theorem sR_wf_tw {p : Params} {L : Launch} {g w : Nat}
    {v : V} {regs : Nat → Option Value} {cf : Option Bool}
    (h2535 : regs 2535 = some (w32 (sbW L))) (h7179 : regs 7179 = some (w32 v.slot))
    (h7180 : regs 7180 = some (w32 v.par)) (h123 : regs 123 = some (.pred (not14 w)))
    (hst : StartRegs p L g w ⟨arrivePc 2, regs, cf, 0, [], none⟩)
    (hsu : SetupRegs p L g v ⟨arrivePc 2, regs, cf, 0, [], none⟩)
    (hsz : SzReady 2 v.len 16 ⟨arrivePc 2, regs, cf, 0, [], none⟩)
    (hW : WarmRegs L g w v ⟨arrivePc 2, regs, cf, 0, [], none⟩) (hw : not14 w = false) :
    ∃ path, checkCodeTable kernel path ∧ Step.Lands (code p L g w) path (D.mk' (.tw 4) v)
      (PTX.next ⟨arrivePc 2, regs, cf, 0, [], none⟩) := by
  refine ⟨_, Step.checkCodeTable_append Paths1.path_entry_248_ok Paths1.path_entry_249_ok, ?_⟩
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · simp only [PTX.next]
    rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_248, Paths1.path_entry_249, List.cons_append,
      List.nil_append]
    sR_pcc [h2535, h7179, h7180, h123, hw]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, setupRegs_over hsu, ?_⟩
    refine ⟨⟨sR_warm_frame hW sR_fr, ?_, ?_, szReady_frame hsz (fun j _ => sR_sz_over j)⟩,
      ?_, ?_⟩ <;> simp only [sR_wregs] <;> sR_val

private theorem sR_wf_slot {p : Params} {L : Launch} {g w : Nat}
    {v : V} {regs : Nat → Option Value} {cf : Option Bool}
    (h2535 : regs 2535 = some (w32 (sbW L))) (h7179 : regs 7179 = some (w32 v.slot))
    (h7180 : regs 7180 = some (w32 v.par)) (h123 : regs 123 = some (.pred (not14 w)))
    (hst : StartRegs p L g w ⟨arrivePc 2, regs, cf, 0, [], none⟩)
    (hsu : SetupRegs p L g v ⟨arrivePc 2, regs, cf, 0, [], none⟩)
    (hsz : SzReady 2 v.len 16 ⟨arrivePc 2, regs, cf, 0, [], none⟩)
    (hW : WarmRegs L g w v ⟨arrivePc 2, regs, cf, 0, [], none⟩) (hw : not14 w = true) :
    ∃ path, checkCodeTable kernel path ∧
      Step.Lands (code p L g w) path (D.mk' (.slot .warm true) v)
        (PTX.next ⟨arrivePc 2, regs, cf, 0, [], none⟩) := by
  refine ⟨_, Step.checkCodeTable_append Paths1.path_entry_248_ok Paths1.path_entry_268_ok, ?_⟩
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · simp only [PTX.next]
    rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_248, Paths1.path_entry_268, List.cons_append,
      List.nil_append]
    sR_pcc [h2535, h7179, h7180, h123, hw]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, setupRegs_over hsu, ?_⟩
    dsimp only
    refine ⟨sR_warm_frame hW sR_fr, szReady_frame hsz (fun j _ => sR_sz_over j),
      ?_, ?_, ?_, ?_⟩ <;> simp only [sR_wregs] <;> sR_val

private theorem sR_arr_wf {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.arrive .warm false, v, k⟩ := by
  have hsb := sbW_mod8 hp.shared.1
  have hcode : kernel.code[arrivePc 2]? = some ⟨none, .cpAsyncArrive true 1122 32 false⟩ :=
    s01_code (by kernel_rfl)
  refine sAt_of_post (hcode := hcode) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  have hreg : t.regs 1122 = some (w32 (add32 (sbW L) (shl v.slot 3))) := by
    have h := hat.2.2.2.2.2.2.2.2.1
    rwa [show dstRegAt 958 = 1122 by decide +kernel] at h
  have hmb := mbarLoc_mod8 (L := L) (g := g) (off := 32) hreg
    (wrapAddr32_mod8 (add32_mod8 hsb (shl3_mod8 _)) (by decide))
  obtain ⟨-, hu⟩ := site_async_arrive (pc := arrivePc 2) hcode hcode (by simpa using hmb)
    (by intro h; cases h) hf
  obtain rfl := Option.some.inj hu
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, hsz, hW, -⟩ := hat
  have h2535 : t.regs 2535 = some (w32 (sbW L)) := by
    have h := hst.2.2.2.2.1; simp only [rStart_eq] at h; simpa [b32, w32, sbW] using h
  have h7179 : t.regs 7179 = some (w32 v.slot) := by
    have h := hW.2.2.2.1.1; simp only [sR_regs] at h; exact h
  have h7180 : t.regs 7180 = some (w32 v.par) := by
    have h := hW.2.2.2.1.2; simp only [sR_regs] at h; exact h
  have h123 : t.regs 123 = some (.pred (not14 w)) := by
    have h := hW.2.2.2.2.2.2.2.1; simp only [sR_wregs] at h; exact h
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc] at hpc hft hsub hacc
  have hacc0 : acc = [] := by simp [hacc, hk0, accOf]
  have hsub0 : sub = 0 := by simp [hsub, hk0]
  subst hpc hft hsub0 hacc0
  dsimp only at h2535 h7179 h7180 h123 hst hsu hsz hW
  cases hw : not14 w
  · exact sR_post_comp (by simp [code, succ, afterArrive, hw]) Step.checkCodeTable_nil rfl
      (sR_wf_tw h2535 h7179 h7180 h123 hst hsu hsz hW hw)
  · exact sR_post_comp (by simp [code, succ, afterArrive, hw]) Step.checkCodeTable_nil rfl
      (sR_wf_slot h2535 h7179 h7180 h123 hst hsu hsz hW hw)

private theorem sR_arr_pf {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.arrive .prime false, v, k⟩ := by
  have hsb := sbW_mod8 hp.shared.1
  have hcode : kernel.code[arrivePc 0]? = some ⟨none, .cpAsyncArrive true 2535 32 false⟩ :=
    s01_code (by kernel_rfl)
  refine sAt_of_post (hcode := hcode) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  have h2535 : t.regs 2535 = some (w32 (sbW L)) := by
    have h := hat.2.2.2.2.1.2.2.2.2.1; simp only [rStart_eq] at h; simpa [b32, w32, sbW] using h
  have hmb := mbarLoc_mod8 (L := L) (g := g) (off := 32) h2535
    (wrapAddr32_mod8 hsb (by decide))
  obtain ⟨-, hu⟩ := site_async_arrive (pc := arrivePc 0) hcode hcode (by simpa using hmb)
    (by intro h; cases h) hf
  obtain rfl := Option.some.inj hu
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, hsz, -, h538⟩ := hat
  have h123 : t.regs 123 = some (.pred (not14 w)) := by
    simp only [sR_wregs] at h538; exact h538
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc] at hpc hft hsub hacc
  have hacc0 : acc = [] := by simp [hacc, hk0, accOf]
  have hsub0 : sub = 0 := by simp [hsub, hk0]
  subst hpc hft hsub0 hacc0
  dsimp only at h2535 h123 hst hsu hsz
  cases hw : not14 w
  · refine PostS.lands (d' := D.mk' (.tw 0) { v with bq0 := i32 1 })
      (by simp [code, succ, afterArrive, hw])
      (Step.checkCodeTable_append Paths1.path_entry_137_ok Paths1.path_entry_138_ok) ?_
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · simp only [PTX.next]
      rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_137, Paths1.path_entry_138, List.cons_append,
        List.nil_append]
      sR_pcc [h2535, h123, hw]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, setupRegs_over hsu, ?_⟩
      refine ⟨⟨?_, ?_, szReady_frame hsz (fun j _ => sR_sz_over j)⟩, ?_, ?_⟩ <;>
        simp only [sR_wregs, sR_pregs] <;> sR_val
  · refine PostS.lands (d' := D.mk' (.slot .prime true) { v with bq0 := i32 1 })
      (by simp [code, succ, afterArrive, hw])
      (Step.checkCodeTable_append Paths1.path_entry_137_ok Paths1.path_entry_175_ok) ?_
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · simp only [PTX.next]
      rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_137, Paths1.path_entry_175, List.cons_append,
        List.nil_append]
      sR_pcc [h2535, h123, hw]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, setupRegs_over hsu, ?_⟩
      dsimp only
      refine ⟨szReady_frame hsz (fun j _ => sR_sz_over j), ?_, ?_, ?_, ?_⟩ <;>
        simp only [sR_wregs, sR_pregs] <;> sR_val

private theorem sR_k4regs :
    dstRegAt 180 = 1073 ∧ dstRegAt 193 = 64 ∧ dstRegAt 1744 = 7145 ∧ dstRegAt 1746 = 7184 ∧
    dstRegAt 1749 = 7858 ∧ dstRegAt 19 = 7506 := by
  decide +kernel

/-- `passStart true` from pc 1744 (the second scheduler pass). -/
private theorem sR_k4 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m) {s : Site}
    {v : V} (t : TState) (hpc : t.pc = 1744) (hf : t.fault = none) (hsub : t.sub = 0)
    (hacc : t.acc = []) (hst : StartRegs p L g w t) (hsu : SetupRegs p L g v t)
    (hring : RingRegs v t) :
    ∃ path, checkCodeTable kernel path ∧
      Step.Lands (code p L g w) path (passStart p L g true (D.mk' s v)) t := by
  have hp19 := sR_lParam19 hp
  have h1073 : t.regs 1073 = some (w32 (laneW L g)) := by
    have h := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [sR_k4regs] at h
    exact h
  have h64 : t.regs 64 = some (.pred (skipFirst p L g)) := by
    have h := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; simp only [sR_k4regs] at h
    exact h
  have h7179 : t.regs 7179 = some (w32 v.slot) := by
    have h := hring.1; simp only [sR_regs] at h; exact h
  have h7180 : t.regs 7180 = some (w32 v.par) := by
    have h := hring.2; simp only [sR_regs] at h; exact h
  have h7506 : t.regs 7506 = some (b64 p.cuQBase) := by
    have h := hst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; simp only [rStart_eq] at h
    exact h
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hf hsub hacc
  subst hpc hf hsub hacc
  dsimp only at h1073 h7506 h64 h7179 h7180 hst hsu hring
  cases hc : scmp .gt .s (laneW L g) (paramW p.batch)
  · have hc' := hc
    simp only [scmp, PTX.compare, r32, paramW, laneW] at hc'
    have hd : passStart p L g true (D.mk' s v) = D.mk' (.word .second) v := by
      simp [passStart, hc]
    rw [hd]
    refine ⟨_, Step.checkCodeTable_append Paths1.path_entry_378_ok Paths1.path_entry_379_ok,
      ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_378, Paths1.path_entry_379, List.cons_append,
        List.nil_append]
      sR_pcc [h1073, h7506, hp19, hc']
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ⟨?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩, ?_⟩ <;>
        simp only [sR_k4regs, sR_regs, WordAddrRegs] <;> sR_val
  · have hc' := hc
    simp only [scmp, PTX.compare, r32, paramW, laneW] at hc'
    have hd : passStart p L g true (D.mk' s v) =
        D.mk' (.down .second) { v with sc := { v.sc with w := i32 0 } } := by
      simp [passStart, hc]
    rw [hd]
    refine ⟨_, Paths1.path_entry_378_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_378]
      sR_pcc [h1073, h7506, hp19, hc']
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ⟨?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩, ?_⟩ <;>
        simp only [sR_k4regs, sR_regs] <;> sR_val

private theorem sR_k3regs :
    dstRegAt 1354 = 7181 ∧ dstRegAt 907 = 1116 ∧ dstRegAt 1387 = 1146 ∧ dstRegAt 1389 = 1147 ∧
    dstRegAt 1390 = 2130 ∧ dstRegAt 1394 = 7763 ∧ dstRegAt 1395 = 7781 ∧
    dstRegAt 1396 = 1144 ∧ dstRegAt 1397 = 1145 ∧
    dstRegAt 385 = 1086 ∧ dstRegAt 485 = 7302 ∧ dstRegAt 481 = 1093 ∧ dstRegAt 482 = 1094 ∧
    dstRegAt 23 = 7295 ∧
    dstRegAt 1401 = 11 ∧ dstRegAt 1399 = 7182 ∧ dstRegAt 1398 = 1148 ∧ dstRegAt 1403 = 1149 ∧
    dstRegAt 1410 = 1150 ∧ dstRegAt 1415 = 7765 ∧ dstRegAt 1412 = 7183 ∧ dstRegAt 1417 = 7766 ∧
    dstRegAt 1418 = 7767 := by
  decide +kernel

/-- `pgEnter .steady 0` from pc 1396 (head of a steady round). -/
private theorem sR_k3 {p : Params} {L : Launch} {g w : Nat} {s : Site} {v : V} (t : TState)
    (hpc : t.pc = 1396) (hf : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hst : StartRegs p L g w t) (hsu : SetupRegs p L g v t) (hring : RingRegs v t)
    (h1354 : t.regs (dstRegAt 1354) = some (w32 v.rnd))
    (h907 : t.regs (dstRegAt 907) = some (w32 v.r56))
    (h1387 : t.regs (dstRegAt 1387) = some (w32 (andi (shru (tidW L g) 3) 7)))
    (h1389 : t.regs (dstRegAt 1389) = some (w32 (andi (shl (tidW L g) 3) 56)))
    (h1390 : t.regs (dstRegAt 1390) =
      some (w32 (or32 (andi (shru (tidW L g) 3) 7) (andi (shl (tidW L g) 3) 56))))
    (h1394 : t.regs (dstRegAt 1394) = some (w64 (ptRow p v)))
    (h1395 : t.regs (dstRegAt 1395) = some (w64 (wideU2 (andi (shl (tidW L g) 3) 56)))) :
    ∃ path, checkCodeTable kernel path ∧
      Step.Lands (code p L g w) path (pgEnter p L g (D.mk' s v) .steady 0) t := by
  simp only [sR_k3regs] at h1354 h907 h1387 h1389 h1390 h1394 h1395
  have h1086 : t.regs 1086 = some (w32 v.ukw) := by
    have h := hsu.2.1; simp only [sR_k3regs] at h; exact h
  have h7302 : t.regs 7302 = some (b64 1) := by
    have h := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [sR_k3regs] at h; exact h
  have h1093 : t.regs 1093 = some (w32 (i32 1)) := by
    have h := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [sR_k3regs] at h; exact h
  have h1094 : t.regs 1094 = some (w32 (i32 3)) := by
    have h := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [sR_k3regs] at h; exact h
  have h7295 : t.regs 7295 = some (b64 (L.localBase + 96)) := by
    have h := hst.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at h; exact h
  have h7179 : t.regs 7179 = some (w32 v.slot) := by
    have h := hring.1; simp only [sR_regs] at h; exact h
  have h7180 : t.regs 7180 = some (w32 v.par) := by
    have h := hring.2; simp only [sR_regs] at h; exact h
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hf hsub hacc
  subst hpc hf hsub hacc
  dsimp only at h1354 h907 h1387 h1389 h1390 h1394 h1395 h1086 h7302 h1093 h1094 h7295
  dsimp only at h7179 h7180
  cases hrc : geW (row0 p L g v .steady 0) v.ukw
  · have hrc' := hrc
    rw [geW_eq] at hrc'
    simp only [scmp, PTX.compare, r32, row0] at hrc'
    have hd : pgEnter p L g (D.mk' s v) .steady 0 = D.mk' (.pgLd .steady 0) v := by
      simp [pgEnter, rowCond, hrc]
    rw [hd]
    refine ⟨_, Step.checkCodeTable_append Paths1.path_entry_307_ok
      (Step.checkCodeTable_append Paths1.path_entry_308_ok Paths1.path_entry_309_ok), ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_307, Paths1.path_entry_308, Paths1.path_entry_309,
        List.cons_append, List.nil_append]
      pcc_loader [h1354, h907, h1390, h1394, h1086, h7302, h1093, h1094, setDst]
      refine sR_execPath_ite_false ?_ ?_
      · simp only [or32, andi, shru, shl, sub32, add32, r32, i32, truncBits_idem, ge_iff_le,
          Fin.val_zero, Nat.cast_zero] at hrc' ⊢
        rw [hrc']; decide
      · pcc_loader [h1394]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over (pc := 1396) hst,
        setupRegs_over (pc := 1396) hsu, fun h => absurd h (by decide), fun _ => ?_, ?_⟩
      · refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [sR_k3regs, sR_regs] <;> sR_valx
      · simp only [PgRegsAt]
        refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => ?_, fun h => absurd h (by decide),
          fun h => absurd h (by decide)⟩ <;> simp only [sR_k3regs] <;> sR_valx
  · have hrc' := hrc
    rw [geW_eq] at hrc'
    simp only [scmp, PTX.compare, r32, row0] at hrc'
    have hd : pgEnter p L g (D.mk' s v) .steady 0 =
        D.mk' (.pgSt .steady 0) { v with pw := i32 0 } := by
      simp [pgEnter, rowCond, hrc]
    rw [hd]
    refine ⟨_, Step.checkCodeTable_append Paths1.path_entry_307_ok
      (Step.checkCodeTable_append Paths1.path_entry_308_ok Paths1.path_entry_310_ok), ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_307, Paths1.path_entry_308, Paths1.path_entry_310,
        List.cons_append, List.nil_append]
      pcc_loader [h1354, h907, h1390, h1394, h1086, h7302, h1093, h1094, setDst]
      refine sR_execPath_ite_true ?_ ?_
      · simp only [or32, andi, shru, shl, sub32, add32, r32, i32, truncBits_idem, ge_iff_le,
          Fin.val_zero, Nat.cast_zero] at hrc' ⊢
        rw [hrc']; decide
      · pcc_loader [h7295]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over (pc := 1396) hst,
        setupRegs_over (pc := 1396) hsu, fun h => absurd h (by decide), fun _ => ?_, ?_⟩
      · refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [sR_k3regs, sR_regs] <;> sR_valx
      · simp only [PgRegsAt]
        refine ⟨?_, ?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_⟩,
          fun h => absurd h (by decide)⟩ <;> simp only [sR_k3regs] <;> sR_valx

private theorem sR_eta_ps {p : Params} {L : Launch} {g : Nat} {l : Bool} {d : D} :
    (⟨(passStart p L g l d).site, (passStart p L g l d).v, 0⟩ : D) = passStart p L g l d := by
  simp only [passStart, D.ite]; repeat' split
  all_goals rfl

private theorem sR_eta_pg {p : Params} {L : Launch} {g : Nat} {d : D} {per : Per} {it : Fin 2} :
    (⟨(pgEnter p L g d per it).site, (pgEnter p L g d per it).v, 0⟩ : D) =
      pgEnter p L g d per it := rfl

private theorem sR_fregs :
    dstRegAt 1605 = 1170 ∧ dstRegAt 1607 = 2141 ∧ dstRegAt 1609 = 1171 ∧ dstRegAt 478 = 1091 := by
  decide +kernel

private theorem sR_arr_st {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.arrive .steady true, v, k⟩ := by
  have hsb := sbW_mod8 hp.shared.1
  have hcode : kernel.code[arrivePc 5]? = some ⟨none, .cpAsyncArrive true 1171 32 false⟩ :=
    s01_code (by kernel_rfl)
  refine sAt_of_post (hcode := hcode) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, -, hS, h1605, h1609, h1607, -⟩ := hat
  simp only [sR_fregs] at h1605 h1609 h1607
  have hmb := mbarLoc_mod8 (L := L) (g := g) (off := 32) h1609
    (wrapAddr32_mod8 (add32_mod8 hsb (shl3_mod8 _)) (by decide))
  obtain ⟨-, hu⟩ := site_async_arrive (pc := arrivePc 5) hcode hcode (by simpa using hmb)
    (by intro h; cases h) hf
  obtain rfl := Option.some.inj hu
  have h1354 : t.regs 7181 = some (w32 v.rnd) := by
    have h := hS.1; simp only [sR_k3regs] at h; exact h
  have h1091 : t.regs 1091 = some (w32 v.su.r31) := by
    have h := hsu.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [sR_fregs] at h; exact h
  obtain ⟨-, -, h907, -, -, h1387, h1389, h1390, h1394, h1395⟩ := hS
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc] at hpc hft hsub hacc
  have hacc0 : acc = [] := by simp [hacc, hk0, accOf]
  have hsub0 : sub = 0 := by simp [hsub, hk0]
  subst hpc hft hsub0 hacc0
  dsimp only at h1605 h1607 h1354 h1091 h907 h1387 h1389 h1390 h1394 h1395
  cases hc : scmp .lt .s (addi v.rnd 1) v.su.r31
  · have hc' := hc
    simp only [scmp, PTX.compare, r32, addi, i32, truncBits_idem] at hc'
    apply sR_post_comp (d' := passStart p L g true (D.mk' (.arrive .steady true) (roundV v)))
      (by simp [code, succ, afterArrive, steadyEnd, hc, D.iteS, sR_eta_ps])
      Paths1.path_entry_377_ok
    case hx =>
      simp only [PTX.next]
      rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_377]
      sR_pcc0 [h1605, h1607, h1354, h1091, hc']
    case hk =>
      simp only [decide_eq_false_iff_not] at hc'
      split
      · rename_i hcc
        simp only [bne_iff_ne, ne_eq, Bool.not_eq_false] at hcc
        exact absurd (of_decide_eq_true hcc) hc'
      refine sR_k4 hp _ rfl rfl rfl rfl (startRegs_over (pc := arrivePc 5) hst)
        (setupRegs_over (pc := arrivePc 5) hsu) ?_
      refine ⟨?_, ?_⟩
      · rw [sR_regs.1]; sR_val
      · rw [sR_regs.2.1]; sR_val
  · have hc' := hc
    simp only [scmp, PTX.compare, r32, addi, i32, truncBits_idem] at hc'
    simp only [sR_k3regs] at h907 h1387 h1389 h1390 h1394 h1395
    apply sR_post_comp
      (d' := pgEnter p L g (D.mk' (.arrive .steady true) (roundV v)) .steady 0)
      (by simp [code, succ, afterArrive, steadyEnd, hc, D.iteS, sR_eta_pg])
      Paths1.path_entry_377_ok
    case hx =>
      simp only [PTX.next]
      rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_377]
      sR_pcc0 [h1605, h1607, h1354, h1091, hc']
    case hk =>
      split
      swap
      · rename_i hcc
        simp only [bne_iff_ne, ne_eq, Bool.not_eq_false, Bool.not_eq_true] at hcc
        exact absurd (of_decide_eq_true hc') (of_decide_eq_false hcc)
      refine sR_k3 _ rfl rfl rfl rfl (startRegs_over (pc := arrivePc 5) hst)
        (setupRegs_over (pc := arrivePc 5) hsu) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · refine ⟨?_, ?_⟩
        · rw [sR_regs.1]; sR_val
        · rw [sR_regs.2.1]; sR_val
      all_goals simp only [sR_k3regs]; sR_val

private theorem sR_execPath_append {L : Launch} {g : Nat} {p1 p2 : List (Nat × Instr)}
    {t t1 t2 : TState} (h1 : execPath Assumptions.all L g p1 t = some t1)
    (h2 : execPath Assumptions.all L g p2 t1 = some t2) :
    execPath Assumptions.all L g (p1 ++ p2) t = some t2 := by
  rw [execPath_append, h1, Option.bind_some, h2]

private theorem sR_k1regs :
    dstRegAt 913 = 7174 ∧ dstRegAt 675 = 7177 ∧ dstRegAt 916 = 7178 ∧ dstRegAt 907 = 1116 ∧
    dstRegAt 912 = 1117 ∧ dstRegAt 906 = 7 ∧ dstRegAt 538 = 123 ∧ dstRegAt 926 = 1119 ∧
    dstRegAt 26 = 1061 ∧ dstRegAt 178 = 7170 ∧ dstRegAt 14 = 7505 ∧ dstRegAt 15 = 7504 ∧
    dstRegAt 921 = 8 ∧ dstRegAt 919 = 7175 ∧ dstRegAt 918 = 1118 ∧ dstRegAt 929 = 1120 ∧
    dstRegAt 936 = 1121 ∧ dstRegAt 945 = 7650 ∧ dstRegAt 938 = 7176 ∧ dstRegAt 947 = 7651 ∧
    dstRegAt 948 = 7652 := by
  decide +kernel

private theorem sR_lands_comp {p : Params} {L : Launch} {g w : Nat} {d' : D} {t t1 : TState}
    {pre : List (Nat × Instr)} (hpre : checkCodeTable kernel pre)
    (hx : execPath Assumptions.all L g pre t = some t1)
    (hk : ∃ path, checkCodeTable kernel path ∧ Step.Lands (code p L g w) path d' t1) :
    ∃ path, checkCodeTable kernel path ∧ Step.Lands (code p L g w) path d' t := by
  obtain ⟨path, hck, t', hx', ha, hi⟩ := hk
  exact ⟨pre ++ path, Step.checkCodeTable_append hpre hck, t',
    by rw [execPath_append, hx, Option.bind_some, hx'], ha, hi⟩

private theorem sR_lands_ite_pos {p : Params} {L : Launch} {g w : Nat} {d' : D} {t t1 t2 : TState}
    {c : Prop} {dc : Decidable c} {pre : List (Nat × Instr)} (hpre : checkCodeTable kernel pre)
    (hx : execPath Assumptions.all L g pre t = some (if c then t1 else t2)) (hc : c)
    (hk : ∃ path, checkCodeTable kernel path ∧ Step.Lands (code p L g w) path d' t1) :
    ∃ path, checkCodeTable kernel path ∧ Step.Lands (code p L g w) path d' t :=
  sR_lands_comp hpre (by rw [hx, sR_if_pos hc]) hk

private theorem sR_lands_ite_neg {p : Params} {L : Launch} {g w : Nat} {d' : D} {t t1 t2 : TState}
    {c : Prop} {dc : Decidable c} {pre : List (Nat × Instr)} (hpre : checkCodeTable kernel pre)
    (hx : execPath Assumptions.all L g pre t = some (if c then t1 else t2)) (hc : ¬c)
    (hk : ∃ path, checkCodeTable kernel path ∧ Step.Lands (code p L g w) path d' t2) :
    ∃ path, checkCodeTable kernel path ∧ Step.Lands (code p L g w) path d' t :=
  sR_lands_comp hpre (by rw [hx, sR_if_neg hc]) hk

/-- Tail of `pgEnter .warm 0` into `pgLd` (pc 940). -/
private theorem sR_k1ld_tail {p : Params} {L : Launch} {g w : Nat} {v : V} (t : TState)
    (hpc : t.pc = 940) (hf : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hst : StartRegs p L g w t) (hsu : SetupRegs p L g v t)
    (h913 : t.regs 7174 = some (w32 v.rnd)) (h675 : t.regs 7177 = some (w32 v.bq0))
    (h916 : t.regs 7178 = some (w32 v.bq1)) (h7179 : t.regs 7179 = some (w32 v.slot))
    (h7180 : t.regs 7180 = some (w32 v.par)) (h907 : t.regs 1116 = some (w32 v.r56))
    (h912 : t.regs 1117 = some (w32 (shru v.su.r29 31)))
    (h906 : t.regs 7 = some (.pred (scmpi .gt .s v.su.r28 10 && scmpi .lt .s v.su.r29 0)))
    (h538 : t.regs 123 = some (.pred (not14 w)))
    (h926 : t.regs 1119 = some (w32 (andi (shl (tidW L g) 3) 56)))
    (h921 : t.regs 8 = some (.pred ((0 : Fin 2).val = 0)))
    (h919 : t.regs 7175 = some (w32 (i32 (0 : Fin 2).val)))
    (h918 : t.regs 1118 = some (w32 (shl (sub32 v.r56 v.rnd) 7)))
    (h929 : t.regs 1120 = some (w32 (row0 p L g v .warm 0)))
    (h936 : t.regs 1121 = some (w32 (pgIdx (row0 p L g v .warm 0)))) :
    ∃ path, checkCodeTable kernel path ∧
      Step.Lands (code p L g w) path (D.mk' (.pgLd .warm 0) v) t := by
  have h7170 : t.regs 7170 = some (w32 (chosen v.sc)) := by
    have h := hsu.2.2.2.1; simp only [sR_k1regs] at h; exact h
  have h7505 : t.regs 7505 = some (b64 p.pageTableStride) := by
    have h := hst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at h
    exact h
  have h7504 : t.regs 7504 = some (b64 p.pageTableBase) := by
    have h := hst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at h
    exact h
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hf hsub hacc
  subst hpc hf hsub hacc
  dsimp only at h921 h919 h918 h929 h936 h7170 h7505 h7504 h913 h675 h916 h7179 h7180 h907
  dsimp only at h912 h906 h538 h926
  refine ⟨_, Paths1.path_entry_204_ok, ?_⟩
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_204]
    pcc_loader [h936, h7170, h7505, h7504]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over (pc := 940) hst,
      setupRegs_over (pc := 940) hsu, fun _ => ?_, fun h => absurd h (by decide), ?_⟩
    · refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [sR_k1regs, sR_regs] <;> sR_valx
    simp only [PgRegsAt]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => ?_, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩ <;> simp only [sR_k1regs] <;> sR_valx

/-- Tail of `pgEnter .warm 0` into `pgSt` (pc 947). -/
private theorem sR_k1st_tail {p : Params} {L : Launch} {g w : Nat} {v : V} (t : TState)
    (hpc : t.pc = 947) (hf : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hst : StartRegs p L g w t) (hsu : SetupRegs p L g v t)
    (h913 : t.regs 7174 = some (w32 v.rnd)) (h675 : t.regs 7177 = some (w32 v.bq0))
    (h916 : t.regs 7178 = some (w32 v.bq1)) (h7179 : t.regs 7179 = some (w32 v.slot))
    (h7180 : t.regs 7180 = some (w32 v.par)) (h907 : t.regs 1116 = some (w32 v.r56))
    (h912 : t.regs 1117 = some (w32 (shru v.su.r29 31)))
    (h906 : t.regs 7 = some (.pred (scmpi .gt .s v.su.r28 10 && scmpi .lt .s v.su.r29 0)))
    (h538 : t.regs 123 = some (.pred (not14 w)))
    (h926 : t.regs 1119 = some (w32 (andi (shl (tidW L g) 3) 56)))
    (h921 : t.regs 8 = some (.pred ((0 : Fin 2).val = 0)))
    (h919 : t.regs 7175 = some (w32 (i32 (0 : Fin 2).val)))
    (h918 : t.regs 1118 = some (w32 (shl (sub32 v.r56 v.rnd) 7)))
    (h929 : t.regs 1120 = some (w32 (row0 p L g v .warm 0)))
    (h936 : t.regs 1121 = some (w32 (pgIdx (row0 p L g v .warm 0))))
    (h938 : t.regs 7176 = some (w32 (i32 0))) :
    ∃ path, checkCodeTable kernel path ∧
      Step.Lands (code p L g w) path (D.mk' (.pgSt .warm 0) { v with pw := i32 0 }) t := by
  have h7295 : t.regs 7295 = some (b64 (L.localBase + 96)) := by
    have h := hst.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at h; exact h
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hf hsub hacc
  subst hpc hf hsub hacc
  dsimp only at h921 h919 h918 h929 h936 h938 h7295 h913 h675 h916 h7179 h7180 h907
  dsimp only at h912 h906 h538 h926
  refine ⟨_, Paths1.path_entry_205_ok, ?_⟩
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_205]
    pcc_loader [h919, h7295]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over (pc := 947) hst,
      setupRegs_over (pc := 947) hsu, fun _ => ?_, fun h => absurd h (by decide), ?_⟩
    · refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [sR_k1regs, sR_regs] <;> sR_valx
    simp only [PgRegsAt]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_⟩,
      fun h => absurd h (by decide)⟩ <;> simp only [sR_k1regs] <;> sR_valx

private theorem sR_ck_take {l : List (Nat × Instr)} (n : Nat) (h : checkCodeTable kernel l) :
    checkCodeTable kernel (l.take n) := by
  unfold checkCodeTable at h ⊢; rw [List.map_take, List.map_take, h]

private theorem sR_ck_drop {l : List (Nat × Instr)} (n : Nat) (h : checkCodeTable kernel l) :
    checkCodeTable kernel (l.drop n) := by
  unfold checkCodeTable at h ⊢; rw [List.map_drop, List.map_drop, h]

/-- Stage B of `pgEnter .warm 0` (pc 928 through the row-bound branch). -/
private theorem sR_k1ld {p : Params} {L : Launch} {g w : Nat} {s : Site} {v : V} (t : TState)
    (hpc : t.pc = 928) (hf : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hst : StartRegs p L g w t) (hsu : SetupRegs p L g v t)
    (h913 : t.regs 7174 = some (w32 v.rnd)) (h675 : t.regs 7177 = some (w32 v.bq0))
    (h916 : t.regs 7178 = some (w32 v.bq1)) (h7179 : t.regs 7179 = some (w32 v.slot))
    (h7180 : t.regs 7180 = some (w32 v.par)) (h907 : t.regs 1116 = some (w32 v.r56))
    (h912 : t.regs 1117 = some (w32 (shru v.su.r29 31)))
    (h906 : t.regs 7 = some (.pred (scmpi .gt .s v.su.r28 10 && scmpi .lt .s v.su.r29 0)))
    (h538 : t.regs 123 = some (.pred (not14 w)))
    (h926 : t.regs 1119 = some (w32 (andi (shl (tidW L g) 3) 56)))
    (h921 : t.regs 8 = some (.pred ((0 : Fin 2).val = 0)))
    (h919 : t.regs 7175 = some (w32 (i32 (0 : Fin 2).val)))
    (h918 : t.regs 1118 = some (w32 (shl (sub32 v.r56 v.rnd) 7)))
    (h1968 : t.regs 1968 =
      some (w32 (or32 (andi (shru (tidW L g) 3) 7) (andi (shl (tidW L g) 3) 56))))
    (h1964 : t.regs 1964 = some (w32 (shl (i32 (0 : Fin 2).val) 6)))
    (hrc : geW (row0 p L g v .warm 0) v.ukw = false) :
    ∃ path, checkCodeTable kernel path ∧
      Step.Lands (code p L g w) path (pgEnter p L g (D.mk' s v) .warm 0) t := by
  have h1086 : t.regs 1086 = some (w32 v.ukw) := by
    have h := hsu.2.1; simp only [sR_k3regs] at h; exact h
  have h7302 : t.regs 7302 = some (b64 1) := by
    have h := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [sR_k3regs] at h; exact h
  have h1093 : t.regs 1093 = some (w32 (i32 1)) := by
    have h := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [sR_k3regs] at h; exact h
  have h1094 : t.regs 1094 = some (w32 (i32 3)) := by
    have h := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [sR_k3regs] at h; exact h
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hf hsub hacc
  subst hpc hf hsub hacc
  dsimp only at h913 h675 h916 h7179 h7180 h907 h912 h906 h538 h926 h921 h919 h918 h1968
  dsimp only at h1964 h1086 h7302 h1093 h1094
  have hrc' := hrc
  rw [geW_eq] at hrc'
  simp only [scmp, PTX.compare, r32, row0] at hrc'
  have hd : pgEnter p L g (D.mk' s v) .warm 0 = D.mk' (.pgLd .warm 0) v := by
    simp [pgEnter, rowCond, hrc]
  rw [hd]
  apply sR_lands_ite_neg (sR_ck_drop 7 Paths1.path_entry_203_ok)
  case hx =>
    rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_203, List.drop]
    pcc_loader [h1968, h918, h1964, h1086, h7302, h1093, h1094, setDst]
  case hc =>
    simp only [or32, andi, shru, shl, sub32, add32, r32, i32, truncBits_idem, ge_iff_le,
      Fin.val_zero, Nat.cast_zero] at hrc' ⊢
    rw [hrc']; decide
  case hk =>
    clear hrc' hrc hd
    refine sR_k1ld_tail _ rfl rfl rfl rfl (startRegs_over (pc := 928) hst)
      (setupRegs_over (pc := 928) hsu) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      sR_valx

/-- Stage B of `pgEnter .warm 0` (pc 928 through the row-bound branch). -/
private theorem sR_k1st {p : Params} {L : Launch} {g w : Nat} {s : Site} {v : V} (t : TState)
    (hpc : t.pc = 928) (hf : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hst : StartRegs p L g w t) (hsu : SetupRegs p L g v t)
    (h913 : t.regs 7174 = some (w32 v.rnd)) (h675 : t.regs 7177 = some (w32 v.bq0))
    (h916 : t.regs 7178 = some (w32 v.bq1)) (h7179 : t.regs 7179 = some (w32 v.slot))
    (h7180 : t.regs 7180 = some (w32 v.par)) (h907 : t.regs 1116 = some (w32 v.r56))
    (h912 : t.regs 1117 = some (w32 (shru v.su.r29 31)))
    (h906 : t.regs 7 = some (.pred (scmpi .gt .s v.su.r28 10 && scmpi .lt .s v.su.r29 0)))
    (h538 : t.regs 123 = some (.pred (not14 w)))
    (h926 : t.regs 1119 = some (w32 (andi (shl (tidW L g) 3) 56)))
    (h921 : t.regs 8 = some (.pred ((0 : Fin 2).val = 0)))
    (h919 : t.regs 7175 = some (w32 (i32 (0 : Fin 2).val)))
    (h918 : t.regs 1118 = some (w32 (shl (sub32 v.r56 v.rnd) 7)))
    (h1968 : t.regs 1968 =
      some (w32 (or32 (andi (shru (tidW L g) 3) 7) (andi (shl (tidW L g) 3) 56))))
    (h1964 : t.regs 1964 = some (w32 (shl (i32 (0 : Fin 2).val) 6)))
    (hrc : geW (row0 p L g v .warm 0) v.ukw = true) :
    ∃ path, checkCodeTable kernel path ∧
      Step.Lands (code p L g w) path (pgEnter p L g (D.mk' s v) .warm 0) t := by
  have h1086 : t.regs 1086 = some (w32 v.ukw) := by
    have h := hsu.2.1; simp only [sR_k3regs] at h; exact h
  have h7302 : t.regs 7302 = some (b64 1) := by
    have h := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [sR_k3regs] at h; exact h
  have h1093 : t.regs 1093 = some (w32 (i32 1)) := by
    have h := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [sR_k3regs] at h; exact h
  have h1094 : t.regs 1094 = some (w32 (i32 3)) := by
    have h := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [sR_k3regs] at h; exact h
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hf hsub hacc
  subst hpc hf hsub hacc
  dsimp only at h913 h675 h916 h7179 h7180 h907 h912 h906 h538 h926 h921 h919 h918 h1968
  dsimp only at h1964 h1086 h7302 h1093 h1094
  have hrc' := hrc
  rw [geW_eq] at hrc'
  simp only [scmp, PTX.compare, r32, row0] at hrc'
  have hd : pgEnter p L g (D.mk' s v) .warm 0 =
      D.mk' (.pgSt .warm 0) { v with pw := i32 0 } := by
    simp [pgEnter, rowCond, hrc]
  rw [hd]
  apply sR_lands_ite_pos (sR_ck_drop 7 Paths1.path_entry_203_ok)
  case hx =>
    rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_203, List.drop]
    pcc_loader [h1968, h918, h1964, h1086, h7302, h1093, h1094, setDst]
  case hc =>
    simp only [or32, andi, shru, shl, sub32, add32, r32, i32, truncBits_idem, ge_iff_le,
      Fin.val_zero, Nat.cast_zero] at hrc' ⊢
    rw [hrc']; decide
  case hk =>
    clear hrc' hrc hd
    refine sR_k1st_tail _ rfl rfl rfl rfl (startRegs_over (pc := 928) hst)
      (setupRegs_over (pc := 928) hsu) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      sR_valx

/-- `pgEnter .warm 0` from pc 917 (head of a warm round). -/
private theorem sR_k1 {p : Params} {L : Launch} {g w : Nat} {s : Site} {v : V} (t : TState)
    (hpc : t.pc = 917) (hf : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hst : StartRegs p L g w t) (hsu : SetupRegs p L g v t) (hring : RingRegs v t)
    (h913 : t.regs (dstRegAt 913) = some (w32 v.rnd))
    (h675 : t.regs (dstRegAt 675) = some (w32 v.bq0))
    (h916 : t.regs (dstRegAt 916) = some (w32 v.bq1))
    (h907 : t.regs (dstRegAt 907) = some (w32 v.r56))
    (h912 : t.regs (dstRegAt 912) = some (w32 (shru v.su.r29 31)))
    (h906 : t.regs (dstRegAt 906) =
      some (.pred (scmpi .gt .s v.su.r28 10 && scmpi .lt .s v.su.r29 0)))
    (h538 : t.regs (dstRegAt 538) = some (.pred (not14 w))) :
    ∃ path, checkCodeTable kernel path ∧
      Step.Lands (code p L g w) path (pgEnter p L g (D.mk' s v) .warm 0) t := by
  simp only [sR_k1regs] at h913 h675 h916 h907 h912 h906 h538
  have h1061 : t.regs 1061 = some (w32 (tidW L g)) := by
    have h := hst.1; simp only [rStart_eq] at h; exact h
  have h7179 : t.regs 7179 = some (w32 v.slot) := by
    have h := hring.1; simp only [sR_regs] at h; exact h
  have h7180 : t.regs 7180 = some (w32 v.par) := by
    have h := hring.2; simp only [sR_regs] at h; exact h
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hf hsub hacc
  subst hpc hf hsub hacc
  dsimp only at h913 h675 h916 h907 h912 h906 h538 h1061 h7179 h7180
  apply sR_lands_comp (Step.checkCodeTable_append Paths1.path_entry_202_ok
    (sR_ck_take 7 Paths1.path_entry_203_ok))
  case hx =>
    rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_202, Paths1.path_entry_203, List.take, List.cons_append,
      List.nil_append]
    pcc_loader [h913, h907, h1061, setDst]
  case hk =>
    cases hrc : geW (row0 p L g v .warm 0) v.ukw
    · refine sR_k1ld _ rfl rfl rfl rfl (startRegs_over (pc := 917) hst)
        (setupRegs_over (pc := 917) hsu) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrc <;>
        sR_valx
    · refine sR_k1st _ rfl rfl rfl rfl (startRegs_over (pc := 917) hst)
        (setupRegs_over (pc := 917) hsu) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrc <;>
        sR_valx

private theorem sR_k2regs :
    dstRegAt 35 = 1062 ∧ dstRegAt 906 = 7 ∧ dstRegAt 478 = 1091 ∧ dstRegAt 1354 = 7181 ∧
    cpTensorBarAt (tcPc 6 0) = 1142 ∧ mbarAddrAt (twPc 6) = 2121 ∧ dstRegAt 675 = 7177 ∧
    dstRegAt 907 = 1116 ∧ dstRegAt 912 = 1117 := by
  decide +kernel

/-- `afterWarm` from pc 1353, TMA group 6 branch (warp 14 with a long tail). -/
private theorem sR_k2c {p : Params} {L : Launch} {g w : Nat} {s : Site} {v : V} (t : TState)
    (hpc : t.pc = 1353) (hf : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hst : StartRegs p L g w t) (hsu : SetupRegs p L g v t) (hring : RingRegs v t)
    (h675 : t.regs (dstRegAt 675) = some (w32 v.bq0))
    (h907 : t.regs (dstRegAt 907) = some (w32 v.r56))
    (h906 : t.regs (dstRegAt 906) =
      some (.pred (scmpi .gt .s v.su.r28 10 && scmpi .lt .s v.su.r29 0)))
    (h912 : t.regs (dstRegAt 912) = some (w32 (shru v.su.r29 31)))
    (hc : (not14 w || !(scmpi .gt .s v.su.r28 10 && scmpi .lt .s v.su.r29 0)) = false) :
    ∃ path, checkCodeTable kernel path ∧
      Step.Lands (code p L g w) path (afterWarm p L g w (D.mk' s v)) t := by
  simp only [sR_k2regs] at h675 h907 h906 h912
  have h1062 : t.regs 1062 = some (b32 w) := by
    have h := hst.2.1; simp only [rStart_eq] at h; exact h
  have h1091 : t.regs 1091 = some (w32 v.su.r31) := by
    have h := hsu.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [sR_k2regs] at h; exact h
  have h2535 : t.regs 2535 = some (w32 (sbW L)) := by
    have h := hst.2.2.2.2.1; simp only [rStart_eq] at h; simpa [b32, w32, sbW] using h
  have h7179 : t.regs 7179 = some (w32 v.slot) := by
    have h := hring.1; simp only [sR_regs] at h; exact h
  have h7180 : t.regs 7180 = some (w32 v.par) := by
    have h := hring.2; simp only [sR_regs] at h; exact h
  have hd : afterWarm p L g w (D.mk' s v) = D.mk' (.tw 6) v := by
    simp only [afterWarm, blocks, D.iteS, hc]; rfl
  rw [hd]
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hf hsub hacc
  subst hpc hf hsub hacc
  dsimp only at h675 h907 h906 h912 h1062 h1091 h2535 h7179 h7180
  refine ⟨_, Step.checkCodeTable_append Paths1.path_entry_294_ok Paths1.path_entry_295_ok, ?_⟩
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · apply sR_execPath_append
    case h1 =>
      rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_294]
      pcc_loader [h1062, h906, h1091]
    refine sR_execPath_ite_false ?_ ?_
    · simp only [bne_iff_ne, ne_eq, Bool.not_eq_false]
      exact fun h => absurd (h.symm.trans hc) (by decide)
    · dsimp only [Paths1.path_entry_295]
      pcc_loader [h2535]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over (pc := 1353) hst,
      setupRegs_over (pc := 1353) hsu, ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
      simp only [sR_regs, sR_k2regs] <;> sR_valx

/-- `afterWarm` from pc 1353, tail branch into the second scheduler pass. -/
private theorem sR_k2a {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m) {s : Site}
    {v : V} (t : TState)
    (hpc : t.pc = 1353) (hf : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hst : StartRegs p L g w t) (hsu : SetupRegs p L g v t) (hring : RingRegs v t)
    (h906 : t.regs (dstRegAt 906) =
      some (.pred (scmpi .gt .s v.su.r28 10 && scmpi .lt .s v.su.r29 0)))
    (hc : (not14 w || !(scmpi .gt .s v.su.r28 10 && scmpi .lt .s v.su.r29 0)) = true)
    (hc2 : scmp .ge .s (warmRounds v) v.su.r31 = true) :
    ∃ path, checkCodeTable kernel path ∧
      Step.Lands (code p L g w) path (afterWarm p L g w (D.mk' s v)) t := by
  simp only [sR_k2regs] at h906
  have h1062 : t.regs 1062 = some (b32 w) := by
    have h := hst.2.1; simp only [rStart_eq] at h; exact h
  have h1091 : t.regs 1091 = some (w32 v.su.r31) := by
    have h := hsu.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [sR_k2regs] at h; exact h
  have h7179 : t.regs 7179 = some (w32 v.slot) := by
    have h := hring.1; simp only [sR_regs] at h; exact h
  have h7180 : t.regs 7180 = some (w32 v.par) := by
    have h := hring.2; simp only [sR_regs] at h; exact h
  have hd : afterWarm p L g w (D.mk' s v) =
      passStart p L g true (D.mk' s { v with rnd := warmRounds v }) := by
    simp only [afterWarm, afterTail, blocks, D.iteS, hc, hc2, ↓reduceIte, sR_eta_ps]
  rw [hd]
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hf hsub hacc
  subst hpc hf hsub hacc
  dsimp only at h906 h1062 h1091 h7179 h7180
  apply sR_lands_ite_pos (Step.checkCodeTable_append Paths1.path_entry_294_ok
    Paths1.path_entry_305_ok)
  case hx =>
    apply sR_execPath_append
    case h1 =>
      rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_294]
      pcc_loader [h1062, h906, h1091]
    refine sR_execPath_ite_true ?_ ?_
    · simp only [bne_iff_ne, ne_eq, Bool.not_eq_false]
      exact hc
    · dsimp only [Paths1.path_entry_305]
      pcc_loader [h1091]
  case hc =>
    simp only [bne_iff_ne, ne_eq, Bool.not_eq_false]
    exact hc2
  case hk =>
    refine sR_k4 hp _ rfl rfl rfl rfl (startRegs_over (pc := 1353) hst)
      (setupRegs_over (pc := 1353) hsu) ?_
    refine ⟨?_, ?_⟩
    · rw [sR_regs.1]; sR_val
    · rw [sR_regs.2.1]; sR_val

/-- `afterWarm` from pc 1353, tail branch into the steady loop. -/
private theorem sR_k2b {p : Params} {L : Launch} {g w : Nat} {s : Site}
    {v : V} (t : TState)
    (hpc : t.pc = 1353) (hf : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hst : StartRegs p L g w t) (hsu : SetupRegs p L g v t) (hring : RingRegs v t)
    (h907 : t.regs (dstRegAt 907) = some (w32 v.r56))
    (h906 : t.regs (dstRegAt 906) =
      some (.pred (scmpi .gt .s v.su.r28 10 && scmpi .lt .s v.su.r29 0)))
    (hc : (not14 w || !(scmpi .gt .s v.su.r28 10 && scmpi .lt .s v.su.r29 0)) = true)
    (hc2 : scmp .ge .s (warmRounds v) v.su.r31 = false) :
    ∃ path, checkCodeTable kernel path ∧
      Step.Lands (code p L g w) path (afterWarm p L g w (D.mk' s v)) t := by
  simp only [sR_k2regs] at h906 h907
  have h1062 : t.regs 1062 = some (b32 w) := by
    have h := hst.2.1; simp only [rStart_eq] at h; exact h
  have h1091 : t.regs 1091 = some (w32 v.su.r31) := by
    have h := hsu.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [sR_k2regs] at h; exact h
  have h7170 : t.regs 7170 = some (w32 (chosen v.sc)) := by
    have h := hsu.2.2.2.1; simp only [sR_k1regs] at h; exact h
  have h1061 : t.regs 1061 = some (w32 (tidW L g)) := by
    have h := hst.1; simp only [rStart_eq] at h; exact h
  have h7505 : t.regs 7505 = some (b64 p.pageTableStride) := by
    have h := hst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at h
    exact h
  have h7504 : t.regs 7504 = some (b64 p.pageTableBase) := by
    have h := hst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at h
    exact h
  have h7179 : t.regs 7179 = some (w32 v.slot) := by
    have h := hring.1; simp only [sR_regs] at h; exact h
  have h7180 : t.regs 7180 = some (w32 v.par) := by
    have h := hring.2; simp only [sR_regs] at h; exact h
  have hd : afterWarm p L g w (D.mk' s v) =
      pgEnter p L g (D.mk' s { v with rnd := warmRounds v }) .steady 0 := by
    simp only [afterWarm, afterTail, blocks, D.iteS, hc, hc2, ↓reduceIte, Bool.false_eq_true]
    rfl
  rw [hd]
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hf hsub hacc
  subst hpc hf hsub hacc
  dsimp only at h906 h907 h1062 h1091 h7170 h1061 h7505 h7504 h7179 h7180
  apply sR_lands_ite_neg (Step.checkCodeTable_append Paths1.path_entry_294_ok
    Paths1.path_entry_305_ok)
  case hx =>
    apply sR_execPath_append
    case h1 =>
      rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_294]
      pcc_loader [h1062, h906, h1091]
    refine sR_execPath_ite_true ?_ ?_
    · simp only [bne_iff_ne, ne_eq, Bool.not_eq_false]
      exact hc
    · dsimp only [Paths1.path_entry_305]
      pcc_loader [h1091]
  case hc =>
    simp only [bne_iff_ne, ne_eq, Bool.not_eq_false]
    exact fun h => absurd (h.symm.trans hc2) (by decide)
  case hk =>
    apply sR_lands_comp Paths1.path_entry_306_ok
    case hx =>
      dsimp only [Paths1.path_entry_306]
      pcc_loader [h1061, h7170, h7505, h7504]
    case hk =>
      refine sR_k3 _ rfl rfl rfl rfl (startRegs_over (pc := 1353) hst)
        (setupRegs_over (pc := 1353) hsu) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · refine ⟨?_, ?_⟩
        · rw [sR_regs.1]; sR_valx
        · rw [sR_regs.2.1]; sR_valx
      all_goals simp only [sR_k3regs]; sR_valx

private theorem sR_post_pos {p : Params} {L : Launch} {g w : Nat} {d d' : D} {e : Event}
    {u t1 t2 : TState} {c : Prop} {dc : Decidable c} {pre : List (Nat × Instr)}
    (hn : (code p L g w).next d e = some (some d')) (hpre : checkCodeTable kernel pre)
    (hx : execPath Assumptions.all L g pre u = some (if c then t1 else t2)) (hc : c)
    (hk : ∃ path, checkCodeTable kernel path ∧ Step.Lands (code p L g w) path d' t1) :
    PostS (code p L g w) d e u :=
  sR_post_comp hn hpre (by rw [hx, sR_if_pos hc]) hk

private theorem sR_post_neg {p : Params} {L : Launch} {g w : Nat} {d d' : D} {e : Event}
    {u t1 t2 : TState} {c : Prop} {dc : Decidable c} {pre : List (Nat × Instr)}
    (hn : (code p L g w).next d e = some (some d')) (hpre : checkCodeTable kernel pre)
    (hx : execPath Assumptions.all L g pre u = some (if c then t1 else t2)) (hc : ¬c)
    (hk : ∃ path, checkCodeTable kernel path ∧ Step.Lands (code p L g w) path d' t2) :
    PostS (code p L g w) d e u :=
  sR_post_comp hn hpre (by rw [hx, sR_if_neg hc]) hk

/-- `afterWarm` from pc 1353. -/
private theorem sR_k2 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m) {s : Site}
    {v : V} (t : TState)
    (hpc : t.pc = 1353) (hf : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hst : StartRegs p L g w t) (hsu : SetupRegs p L g v t) (hring : RingRegs v t)
    (h675 : t.regs (dstRegAt 675) = some (w32 v.bq0))
    (h907 : t.regs (dstRegAt 907) = some (w32 v.r56))
    (h906 : t.regs (dstRegAt 906) =
      some (.pred (scmpi .gt .s v.su.r28 10 && scmpi .lt .s v.su.r29 0)))
    (h912 : (not14 w || !(scmpi .gt .s v.su.r28 10 && scmpi .lt .s v.su.r29 0)) = false →
      t.regs (dstRegAt 912) = some (w32 (shru v.su.r29 31))) :
    ∃ path, checkCodeTable kernel path ∧
      Step.Lands (code p L g w) path (afterWarm p L g w (D.mk' s v)) t := by
  cases hc : (not14 w || !(scmpi .gt .s v.su.r28 10 && scmpi .lt .s v.su.r29 0))
  · exact sR_k2c t hpc hf hsub hacc hst hsu hring h675 h907 h906 (h912 hc) hc
  · cases hc2 : scmp .ge .s (warmRounds v) v.su.r31
    · exact sR_k2b t hpc hf hsub hacc hst hsu hring h907 h906 hc hc2
    · exact sR_k2a hp t hpc hf hsub hacc hst hsu hring h906 hc hc2

private theorem sR_dregs :
    dstRegAt 1140 = 1139 ∧ dstRegAt 1142 = 2064 ∧ dstRegAt 1204 = 1141 ∧ dstRegAt 913 = 7174 ∧
    dstRegAt 478 = 1091 := by
  decide +kernel

private theorem sR_arr_wt {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.arrive .warm true, v, k⟩ := by
  have hsb := sbW_mod8 hp.shared.1
  have hcode : kernel.code[arrivePc 3]? = some ⟨none, .cpAsyncArrive true 1141 32 false⟩ :=
    s01_code (by kernel_rfl)
  refine sAt_of_post (hcode := hcode) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, -, hW, h1140, h1204, -, -, -, h1142⟩ := hat
  simp only [sR_dregs] at h1140 h1204 h1142
  have hmb := mbarLoc_mod8 (L := L) (g := g) (off := 32) h1204
    (wrapAddr32_mod8 (add32_mod8 hsb (shl3_mod8 _)) (by decide))
  obtain ⟨-, hu⟩ := site_async_arrive (pc := arrivePc 3) hcode hcode (by simpa using hmb)
    (by intro h; cases h) hf
  obtain rfl := Option.some.inj hu
  obtain ⟨h913, h675, h916, -, h907, h912, h906, h538, -⟩ := hW
  have h7174 : t.regs 7174 = some (w32 v.rnd) := by simp only [sR_dregs] at h913; exact h913
  have h1091 : t.regs 1091 = some (w32 v.su.r31) := by
    have h := hsu.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [sR_dregs] at h; exact h
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc] at hpc hft hsub hacc
  have hacc0 : acc = [] := by simp [hacc, hk0, accOf]
  have hsub0 : sub = 0 := by simp [hsub, hk0]
  subst hpc hft hsub0 hacc0
  simp only [sR_k1regs] at h675 h907 h906 h912 h538 h916
  dsimp only at h1140 h1142 h7174 h1091 h675 h907 h906 h912 h538 h916
  cases hc : scmp .ne .b (addi v.rnd 1) (warmRounds v)
  · apply sR_post_neg (d' := afterWarm p L g w (D.mk' (.arrive .warm true) (roundV v)))
      (by simp [code, succ, afterArrive, warmEnd, hc, D.iteS]; rfl) Paths1.path_entry_293_ok
    case hx =>
      simp only [PTX.next]
      rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_293]
      sR_pcc0 [h1140, h1142, h7174, h1091]
    case hc =>
      simp only [bne_iff_ne, ne_eq, Bool.not_eq_false, decide_eq_true_eq, sR_min_beq_max,
        Bool.false_eq_true, ↓reduceIte, not_not]
      simp only [scmp, compare, min32, max32, addi, i32, r32, warmRounds, truncBits_idem,
        decide_eq_false_iff_not, not_not, ne_eq, decide_eq_true_eq, gt_iff_lt] at hc
      exact hc
    case hk =>
      refine sR_k2 hp _ rfl rfl rfl rfl (startRegs_over (pc := arrivePc 3) hst)
        (setupRegs_over (pc := arrivePc 3) hsu) ⟨?_, ?_⟩ ?_ ?_ ?_ (fun _ => ?_)
      · rw [sR_regs.1]; sR_val
      · rw [sR_regs.2.1]; sR_val
      · rw [sR_k1regs.2.1]; sR_val
      · rw [sR_k1regs.2.2.2.1]; sR_val
      · rw [sR_k1regs.2.2.2.2.2.1]; sR_val
      · rw [sR_k1regs.2.2.2.2.1]; sR_val
  · apply sR_post_pos (d' := pgEnter p L g (D.mk' (.arrive .warm true) (roundV v)) .warm 0)
      (by simp [code, succ, afterArrive, warmEnd, hc, D.iteS]; rfl) Paths1.path_entry_293_ok
    case hx =>
      simp only [PTX.next]
      rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_293]
      sR_pcc0 [h1140, h1142, h7174, h1091]
    case hc =>
      simp only [bne_iff_ne, ne_eq, Bool.not_eq_false, decide_eq_true_eq, sR_min_beq_max,
        Bool.false_eq_true, ↓reduceIte]
      simp only [scmp, compare, min32, max32, addi, i32, r32, warmRounds, truncBits_idem,
        ne_eq, decide_eq_true_eq, gt_iff_lt] at hc
      exact hc
    case hk =>
      refine sR_k1 _ rfl rfl rfl rfl (startRegs_over (pc := arrivePc 3) hst)
        (setupRegs_over (pc := arrivePc 3) hsu) ⟨?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [sR_regs.1]; sR_val
      · rw [sR_regs.2.1]; sR_val
      · rw [sR_k1regs.1]; sR_val
      · rw [sR_k1regs.2.1]; sR_val
      · rw [sR_k1regs.2.2.1]; sR_val
      · rw [sR_k1regs.2.2.2.1]; sR_val
      · rw [sR_k1regs.2.2.2.2.1]; sR_val
      · rw [sR_k1regs.2.2.2.2.2.1]; sR_val
      · rw [sR_k1regs.2.2.2.2.2.2.1]; sR_val

private theorem sR_bregs :
    dstRegAt 803 = 164 ∧ dstRegAt 462 = 1088 ∧ dstRegAt 475 = 1089 := by
  decide +kernel

private theorem sR_lt2_gt10 {x : BitVec 64} (h1 : scmpi .lt .s x 2 = true)
    (h2 : scmpi .gt .s x 10 = true) : False := by
  have e2 : toSigned 32 (i32 2) = 2 := by decide
  have e10 : toSigned 32 (i32 10) = 10 := by decide
  simp only [scmpi, compare, decide_eq_true_eq, e2, e10] at h1 h2
  omega

private theorem sR_arr_pt {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.arrive .prime true, v, k⟩ := by
  have hsb := sbW_mod8 hp.shared.1
  have hcode : kernel.code[arrivePc 1]? = some ⟨none, .cpAsyncArrive true 2535 40 false⟩ :=
    s01_code (by kernel_rfl)
  refine sAt_of_post (hcode := hcode) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  have h2535 : t.regs 2535 = some (w32 (sbW L)) := by
    have h := hat.2.2.2.2.1.2.2.2.2.1; simp only [rStart_eq] at h; simpa [b32, w32, sbW] using h
  have hmb := mbarLoc_mod8 (L := L) (g := g) (off := 40) h2535
    (wrapAddr32_mod8 hsb (by decide))
  obtain ⟨-, hu⟩ := site_async_arrive (pc := arrivePc 1) hcode hcode (by simpa using hmb)
    (by intro h; cases h) hf
  obtain rfl := Option.some.inj hu
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, -, h538, h675, h803⟩ := hat
  simp only [sR_bregs, sR_k1regs] at h538 h675 h803
  have h1088 : t.regs 1088 = some (w32 v.su.r28) := by
    have h := hsu.2.2.2.2.2.2.2.2.1; simp only [sR_bregs] at h; exact h
  have h1089 : t.regs 1089 = some (w32 v.su.r29) := by
    have h := hsu.2.2.2.2.2.2.2.2.2.1; simp only [sR_bregs] at h; exact h
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc] at hpc hft hsub hacc
  have hacc0 : acc = [] := by simp [hacc, hk0, accOf]
  have hsub0 : sub = 0 := by simp [hsub, hk0]
  subst hpc hft hsub0 hacc0
  dsimp only at h538 h675 h803 h1088 h1089
  cases hc : scmpi .lt .s v.su.r28 2
  · let v1 : V := { v with slot := i32 2, par := i32 1, r56 := addi (blocks p L g v) (-2) }
    apply sR_post_neg
      (d' := pgEnter p L g (D.mk' (.arrive .prime true) { v1 with rnd := i32 0, bq1 := v.bq0 })
        .warm 0)
      (by simp [code, succ, afterArrive, afterPrime, blocks, hc, D.iteS]; rfl)
      Paths1.path_entry_200_ok
    case hx =>
      simp only [PTX.next]
      rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_200]
      pcc_loader [h1088, h803]
    case hc =>
      simp only [bne_iff_ne, ne_eq, Bool.not_eq_false]
      exact fun h => absurd (h.symm.trans hc) (by decide)
    case hk =>
      apply sR_lands_comp Paths1.path_entry_201_ok
      case hx =>
        dsimp only [Paths1.path_entry_201]
        pcc_loader [h1089, h675]
      case hk =>
        refine sR_k1 _ rfl rfl rfl rfl (startRegs_over (pc := arrivePc 1) hst)
          (setupRegs_over (pc := arrivePc 1) hsu) ⟨?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · rw [sR_regs.1]; sR_val
        · rw [sR_regs.2.1]; sR_val
        · rw [sR_k1regs.1]; sR_val
        · rw [sR_k1regs.2.1]; sR_val
        · rw [sR_k1regs.2.2.1]; sR_val
        · rw [sR_k1regs.2.2.2.1]; sR_val
        · rw [sR_k1regs.2.2.2.2.1]; sR_val
        · rw [sR_k1regs.2.2.2.2.2.1]; sR_val
        · rw [sR_k1regs.2.2.2.2.2.2.1]; sR_val
  · let v1 : V := { v with slot := i32 2, par := i32 1, r56 := addi (blocks p L g v) (-2) }
    apply sR_post_pos (d' := afterWarm p L g w (D.mk' (.arrive .prime true) v1))
      (by simp [code, succ, afterArrive, afterPrime, blocks, hc, D.iteS]; rfl)
      Paths1.path_entry_200_ok
    case hx =>
      simp only [PTX.next]
      rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_200]
      pcc_loader [h1088, h803]
    case hc =>
      simp only [bne_iff_ne, ne_eq, Bool.not_eq_false]
      exact hc
    case hk =>
      refine sR_k2 hp _ rfl rfl rfl rfl (startRegs_over (pc := arrivePc 1) hst)
        (setupRegs_over (pc := arrivePc 1) hsu) ⟨?_, ?_⟩ ?_ ?_ ?_ ?_
      · rw [sR_regs.1]; sR_val
      · rw [sR_regs.2.1]; sR_val
      · rw [sR_k1regs.2.1]; sR_val
      · rw [sR_k1regs.2.2.2.1]; sR_val
      · rw [sR_k1regs.2.2.2.2.2.1]; sR_val
      · intro hcc
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true] at hcc
        exact (sR_lt2_gt10 hc hcc.2.1).elim

theorem stepAt_arrive {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {per : Per} {half : Bool} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.arrive per half, v, k⟩ := by
  cases per <;> cases half
  · exact sR_arr_pf hp
  · exact sR_arr_pt hp
  · exact sR_arr_wf hp
  · exact sR_arr_wt hp
  · exact sR_arr_sf hp
  · exact sR_arr_st hp


end
end PTX.Kernels.TmlFa4Fwd.Proof.Loader

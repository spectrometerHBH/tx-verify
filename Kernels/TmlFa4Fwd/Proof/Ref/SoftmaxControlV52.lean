-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Softmax
public import Kernels.TmlFa4Fwd.Proof.Ref.Correction
public import Kernels.TmlFa4Fwd.Assumptions.Transparency
import Kernels.TmlFa4Fwd.Proof.Cert.Shard0
public import Kernels.TmlFa4Fwd.Data.Shard0Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard3
public import Kernels.TmlFa4Fwd.Data.Shard3Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard4
public import Kernels.TmlFa4Fwd.Data.Shard4Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard5
public import Kernels.TmlFa4Fwd.Data.Shard5Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
public import Kernels.TmlFa4Fwd.Data.Shard6Code
import Kernels.TmlFa4Fwd.Proof.Cert.Paths4
import Kernels.TmlFa4Fwd.Proof.Cert.Paths5
import Kernels.TmlFa4Fwd.Proof.Cert.Regs
public import Lemmas.Hw.Register.RegisterFrame
public import Lemmas.V5.Cert.ShardLookup
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Tc
public import Lemmas.V5.SiteStep.Tma
public import Lemmas.V5.Step.Combinators
public import Lemmas.V5.Step.OutRun
import Tactics.PccClose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
public import Lemmas.V5.Cert.SymExec
public import Lemmas.V5.Cert.UnrollCheck
public import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxControlV5Base

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Control
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Arith PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open Cert
noncomputable section
set_option maxRecDepth 8192
set_option maxRecDepth 8192
local macro "pcc_sm_step" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    first
    | pcc_unroll_step [$ts,*]
    | (apply PTX.V5.Cert.execPath_step
       (on_goal 1 => first
         | rfl
         | (simp only [PTX.next, PTX.skip, PTX.setReg, $ts,*]; try rfl)
         | omega)
       (on_goal 1 =>
         apply execInstr_selp_bits rfl
         · pcc_read_eval [$ts,*]
         · simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Core.b32, PTX.V5.Core.b64,
             PTX.V5.Tactics.reduceToRegs, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Tactics.reduceToRegsSym, PTX.V5.Tactics.reduceToRegsOverSym,
             bind, Except.bind, pure, Except.pure, Function.update, $ts,*]; rfl
         · simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Core.b32, PTX.V5.Core.b64,
             PTX.V5.Tactics.reduceToRegs, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Tactics.reduceToRegsSym, PTX.V5.Tactics.reduceToRegsOverSym,
             bind, Except.bind, pure, Except.pure, Function.update, $ts,*]; rfl
         · rfl
         · rfl))))
local macro "pcc_sm" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try dsimp only at *
    try rw [execPath_core_eq (by decide +kernel)]
    try (conv_lhs => arg 4; simp only [List.drop, List.take, List.append, $ts,*])
    try (conv_lhs => arg 5; simp only [PTX.next, setReg, mbarStateDest, Site.pc, Rd.pc,
      Fin.val_zero, Fin.val_one, Fin.val_two, Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd])
    try rw [PTX.V5.Cert.init_tstate_toRegs]
    try pcc_over_init
    (repeat pcc_sm_step [PTX.next, setReg, w32, Function.update, $ts,*])
    try rfl))
/-! ## SC3: `vote`, `pre`, `tiles`, `q0`, `q1`, `uk` -/

private theorem sc3_execInstr_selp {L : Launch} {g d p w : Nat} {ik : IType} {a b : Opnd}
    {t : TState} {c : Bool} {va vb : BitVec 64} (hf : t.fault = none)
    (hloc : (Op.int ⟨.selp, .int ik w, false, [some d], [a, b, .reg p]⟩).isLocal = true)
    (hp : readReg t p = .ok (.pred c))
    (ha : readValue L g t w a = .ok (.bits w va))
    (hb : readValue L g t w b = .ok (.bits w vb)) (hw : (Value.bits w va).bytes = w / 8)
    (hwb : (Value.bits w vb).bytes = w / 8) :
    execInstr [] L g ⟨none, .int ⟨.selp, .int ik w, false, [some d], [a, b, .reg p]⟩⟩ t =
      some (PTX.next (setReg t d (.bits w (if c = true then va else vb)))) := by
  apply execInstr_unguarded hf hloc
  rw [execLocalA_nil, execLocal_selp rfl]
  simp only [execMove, hp, bind, Except.bind]
  cases c <;> simp [DType.width, ha, hb, hw, hwb, pure, Except.pure]

private theorem sc3_execPath_cons_selp {L : Launch} {g pc pc0 sub d p w : Nat} {ik : IType}
    {a b : Opnd} {rest : List (Nat × Instr)} {m : List (Nat × Value)}
    {regs : Nat → Option Value} {cf : Option Bool} {acc : List Value} {t' : TState} {c : Bool}
    {va vb : BitVec 64} (hpc : pc = pc0)
    (hloc : (Op.int ⟨.selp, .int ik w, false, [some d], [a, b, .reg p]⟩).isLocal = true)
    (hp : readReg ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ p = .ok (.pred c))
    (ha : readValue L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ w a = .ok (.bits w va))
    (hb : readValue L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ w b = .ok (.bits w vb))
    (hw : (Value.bits w va).bytes = w / 8) (hwb : (Value.bits w vb).bytes = w / 8)
    (hrest : execPath [] L g rest
      ⟨pc + 1, toRegsOver (insReg d (.bits w (if c = true then va else vb)) m) regs,
        cf, sub, acc, none⟩ = some t') :
    execPath [] L g
      ((pc0, ⟨none, .int ⟨.selp, .int ik w, false, [some d], [a, b, .reg p]⟩⟩) :: rest)
      ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ = some t' := by
  have hx := sc3_execInstr_selp rfl hloc hp ha hb hw hwb
  simp only [PTX.next, setReg_mk_toRegsOver] at hx
  exact (execPath_cons_some hpc hx).trans hrest

private theorem sc3_execInstr_div {L : Launch} {g d : Nat} {a b : Opnd} {t : TState}
    {va vb : BitVec 64} {q : Int} (hf : t.fault = none)
    (hloc : (Op.int ⟨.div, .int .s 32, false, [some d], [a, b]⟩).isLocal = true)
    (ha : readBits L g t 32 a = .ok va) (hb : readBits L g t 32 b = .ok vb)
    (hd : intDiv .s 32 va vb = .ok q) :
    execInstr [] L g ⟨none, .int ⟨.div, .int .s 32, false, [some d], [a, b]⟩⟩ t =
      some (PTX.next (setReg t d (.bits 32 (intBits 32 q)))) := by
  apply execInstr_unguarded hf hloc
  rw [execLocalA_nil]
  simp [execLocal, Op.rule, IntInstr.rule, execInt, DType.intLanes?, DType.width,
    ha, hb, hd, bind, Except.bind, pure, Except.pure, intResult]

private theorem sc3_execPath_cons_div {L : Launch} {g pc pc0 sub d : Nat} {a b : Opnd}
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
  have hx := sc3_execInstr_div rfl hloc ha hb hd
  simp only [PTX.next, setReg_mk_toRegsOver] at hx
  exact (execPath_cons_some hpc hx).trans hrest

private theorem sc3_mod32_mod64 (n : Nat) :
    n % 4294967296 % 18446744073709551616 = n % 4294967296 := Nat.mod_eq_of_lt (by omega)

private theorem sc3_mod64_mod32 (n : Nat) :
    n % 18446744073709551616 % 4294967296 = n % 4294967296 := Nat.mod_mod_of_dvd _ (by decide)

private theorem sc3_trunc32_idem (x : BitVec 64) :
    truncBits 32 (truncBits 32 x) = truncBits 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, sc3_mod32_mod64, Nat.mod_mod, Nat.reducePow]

private theorem sc3_trunc64 (x : BitVec 64) : truncBits 64 x = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, Nat.mod_mod]
  exact Nat.mod_eq_of_lt x.isLt

private theorem sc3_toSigned32_trunc (x : BitVec 64) :
    toSigned 32 (truncBits 32 x) = toSigned 32 x := by
  simp only [toSigned, truncBits, BitVec.toNat_ofNat, sc3_mod32_mod64, Nat.mod_mod,
    Nat.reducePow]

private theorem sc3_trunc32_ite (c : Prop) [Decidable c] (a b : BitVec 64) :
    truncBits 32 (if c then a else b) = if c then truncBits 32 a else truncBits 32 b := by
  split_ifs <;> rfl

private theorem sc3_execPath_ite_true {A : List Assumption} {L : Launch} {g : Nat}
    {path : List (Nat × Instr)} {c : Prop} [Decidable c] {t1 t2 : TState} {r : Option TState}
    (hc : c) (h : execPath A L g path t1 = r) :
    execPath A L g path (if c then t1 else t2) = r := by
  simpa [hc] using h

private theorem sc3_execPath_ite_false {A : List Assumption} {L : Launch} {g : Nat}
    {path : List (Nat × Instr)} {c : Prop} [Decidable c] {t1 t2 : TState} {r : Option TState}
    (hc : ¬ c) (h : execPath A L g path t2 = r) :
    execPath A L g path (if c then t1 else t2) = r := by
  simpa [hc] using h

local macro "sc3_step" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    first
      | (pcc_unroll_step [Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
           Int.ofNat_eq_natCast, $ts,*]
         try simp only [Bool.bne_false, Bool.bne_true, Bool.false_eq_true, Bool.not_false,
           Bool.not_true, ↓reduceIte, Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow,
           Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]
         try (first
           | (apply sc3_execPath_ite_true; on_goal 1 =>
               (simp_all [PTX.compare, sc3_mod32_mod64, sc3_mod64_mod32,
                  Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
                  sc3_trunc32_idem, sc3_toSigned32_trunc,
                  ge_iff_le, Int.ofNat_inj, Bool.not_eq_true', Bool.not_eq_false',
                  Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff,
                  Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
                  decide_eq_false_iff_not, Int.not_lt, $ts,*]
                (try grind)
                done))
           | (apply sc3_execPath_ite_false; on_goal 1 =>
               (simp_all [PTX.compare, sc3_mod32_mod64, sc3_mod64_mod32,
                  Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
                  sc3_trunc32_idem, sc3_toSigned32_trunc,
                  ge_iff_le, Int.ofNat_inj, Bool.not_eq_true', Bool.not_eq_false',
                  Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff,
                  Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
                  decide_eq_false_iff_not, Int.not_lt, $ts,*]
                (try grind)
                done)))
         try simp only [PTX.skip])
      | (apply sc3_execPath_cons_selp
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
         (on_goal 1 => rfl)
         (on_goal 1 => rfl)
         (try simp only [PTX.V5.Tactics.reduceInsReg]))
      | (apply sc3_execPath_cons_div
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
         (on_goal 1 => first | assumption | (simp only [$ts,*]; done))
         (try simp only [PTX.V5.Tactics.reduceInsReg]))))

local macro "sc3_pcc" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try rw [execPath_core_eq (by decide +kernel)]
    try dsimp only [HAppend.hAppend, Append.append, List.append, List.take, List.drop, $ts,*]
    try pcc_over_init
    (repeat sc3_step [$ts,*])
    try rfl))

private theorem sc3_setReg_ne {t : TState} {d r : Nat} {v : Value} (h : r ≠ d) :
    (setReg t d v).regs r = t.regs r := by
  simp [setReg, Function.update_of_ne h]

private theorem sc3_afterLoad1 {t : TState} {ds : List Nat} {d : Nat} {bs : List (Option Byte)}
    {v : Value} (hd : ds = [d]) (hs : t.sub = 0) (ha : t.acc = []) (hr : rebuild 3 bs = .ok v) :
    afterLoad t ds bs = PTX.next (setReg t d v) := by
  subst hd; cases t; simp only at hs ha; subst hs ha
  simp [afterLoad, hr, setRegs, PTX.next, setReg]

private theorem sc3_afterLoad1_err {t : TState} {ds : List Nat} {bs : List (Option Byte)}
    {f : Fault} (hr : rebuild 3 bs = .error f) : (afterLoad t ds bs).fault = some f := by
  simp [afterLoad, hr]

private theorem sc3_sub {l1 l2 : List Nat} (h : l1.all (fun r => l2.contains r) = true) :
    ∀ r ∈ l1, r ∈ l2 := fun r hr => by
  have := List.all_eq_true.mp h r hr
  simpa using this

/-- Frame a keep-list through a `toRegsOver` overlay and a prior frame fact `hfr`. -/
local macro "sc3_fr" hfr:term : tactic =>
  `(tactic| exact fun r hr => (toRegsOver_of_fresh (List.all_eq_true.mp
    (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
    ($hfr r (sc3_sub (by decide +kernel) r hr)))

/-- Read one overlay register written on the path. -/
local macro "sc3_rd" : tactic =>
  `(tactic| (simp only [PTX.V5.Tactics.reduceToRegsOver, PTX.V5.Cert.toRegsOver_nil]; try rfl))

private theorem sc3_u_beq_s : (some IType.u == some IType.s) = false := rfl
private theorem sc3_s_beq_s : (some IType.s == some IType.s) = true := rfl
private theorem sc3_tr16_8 : (truncBits 16 (BitVec.ofInt 64 8)).toNat = 8 := by decide

/-! ### Site-register builders from raw register facts -/

private theorem sc3_regs_tilesF {p : Params} {L : Launch} {g : Nat} {v : V} {t : TState}
    (h1215 : t.regs 1215 = some (w32 (laneW L g)))
    (h441 : t.regs 441 = some (.pred (skipFirst p L g)))
    (h7140 : t.regs 7140 = some (w32 (headsW p)))
    (h7243 : t.regs 7243 = some (w32 v.sc.gx))
    (h7240 : t.regs 7240 = some (w32 v.sc.tl))
    (h7241 : t.regs 7241 = some (w32 (prefixD L g v.sc)))
    (h1221 : t.regs 1221 = some (w32 (sub32 v.sc.cur (mul32 v.sc.tot (headsW p)))))
    (h1222 : t.regs 1222 = some (w32 (popc v.sc.bal)))
    (h7247 : t.regs 7247 = some (w32 (chosen v.sc)))
    (h7245 : t.regs 7245 = some (w32 v.sc.pv))
    (h7150 : t.regs 7150 = some (w32 (paramW p.batch)))
    (h7157 : t.regs 7157 = some (w32 (paramW 800))) :
    SiteRegs p L g (D.mk' (.tiles false) v) t := by
  simp only [SiteRegs, rS4_eq, rBatch0_eq]
  exact ⟨h1215, h441, h7140, h7243, h7240, h7241, h1221, h1222, h7247, h7245, h7150, h7157⟩

private theorem sc3_regs_preF {p : Params} {L : Launch} {g : Nat} {v : V} {t : TState}
    (h1215 : t.regs 1215 = some (w32 (laneW L g)))
    (h441 : t.regs 441 = some (.pred (skipFirst p L g)))
    (h7140 : t.regs 7140 = some (w32 (headsW p)))
    (h7243 : t.regs 7243 = some (w32 v.sc.gx))
    (h7240 : t.regs 7240 = some (w32 v.sc.tl))
    (h7241 : t.regs 7241 = some (w32 (prefixD L g v.sc)))
    (h1221 : t.regs 1221 = some (w32 (sub32 v.sc.cur (mul32 v.sc.tot (headsW p)))))
    (h1222 : t.regs 1222 = some (w32 (popc v.sc.bal)))
    (h2728 : t.regs 2728 = some (w32 (addi (popc v.sc.bal) (-1))))
    (h7247 : t.regs 7247 = some (w32 (chosen v.sc))) :
    SiteRegs p L g (D.mk' (.pre false) v) t := by
  simp only [SiteRegs, rS4_eq, rBatch0_eq]
  exact ⟨h1215, h441, h7140, h7243, h7240, h7241, h1221, h1222, h2728, h7247⟩

private theorem sc3_regs_tilesT {p : Params} {L : Launch} {g : Nat} {v : V} {t : TState}
    (h1215 : t.regs 1215 = some (w32 (laneW L g)))
    (h7141 : t.regs 7141 = some (w32 (headsW p)))
    (h7258 : t.regs 7258 = some (w32 v.ppar))
    (h7262 : t.regs 7262 = some (w32 v.sc.tl))
    (h7263 : t.regs 7263 = some (w32 (prefixD L g v.sc)))
    (h1611 : t.regs 1611 = some (w32 (popc v.sc.bal))) :
    SiteRegs p L g (D.mk' (.tiles true) v) t := by
  simp only [SiteRegs, rS4_eq, rS5_eq, rS4c_eq, rS5b_eq]
  exact ⟨h1215, h7141, h7258, h7262, h7263, h1611⟩

private theorem sc3_regs_preT {p : Params} {L : Launch} {g : Nat} {v : V} {t : TState}
    (h1215 : t.regs 1215 = some (w32 (laneW L g)))
    (h7141 : t.regs 7141 = some (w32 (headsW p)))
    (h7258 : t.regs 7258 = some (w32 v.ppar))
    (h7262 : t.regs 7262 = some (w32 v.sc.tl))
    (h7263 : t.regs 7263 = some (w32 (prefixD L g v.sc)))
    (h1611 : t.regs 1611 = some (w32 (popc v.sc.bal)))
    (h5861 : t.regs 5861 = some (w32 (addi (popc v.sc.bal) (-1)))) :
    SiteRegs p L g (D.mk' (.pre true) v) t := by
  simp only [SiteRegs, rS4_eq, rS5_eq, rS4c_eq, rS5b_eq]
  exact ⟨h1215, h7141, h7258, h7262, h7263, h1611, h5861⟩

private theorem sc3_regs_wend {p : Params} {L : Launch} {g : Nat} {v : V} {l : Bool}
    {t : TState} (h7258 : t.regs 7258 = some (w32 v.ppar))
    (h5864 : t.regs 5864 = some (sbSi L g 192)) :
    SiteRegs p L g (D.mk' (.wend l) v) t := by
  simp only [SiteRegs, rS4c_eq, rS5_eq]
  exact ⟨h7258, h5864⟩

private theorem sc3_vote_false {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (v : V) : StepAtL (code p L g) (D.mk' (.vote false) v) := by
  have hp19 := param19_eq hp
  have hp22 := param22_eq hp
  refine stepAtL_of_post Shard4.code_vote_6 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain ⟨h1215, h441, h7140, h7243, h7240, h7241, h1221, -⟩ := hsr
  simp only [rS4_eq] at h1215 h441 h7140 h7243 h7240 h7241 h1221
  obtain ⟨_, _, b, rfl, rfl⟩ := fires_vote_cont hf
  have hpc' : (PTX.next (setReg t 2727 (.bits 32 (BitVec.ofNat 64 b.toNat)))).pc = 3221 := by
    simp [PTX.next, setReg, hpc, Site.pc]
  have hflt' : (PTX.next (setReg t 2727 (.bits 32 (BitVec.ofNat 64 b.toNat)))).fault = none :=
    hflt
  have hsub' : (PTX.next (setReg t 2727 (.bits 32 (BitVec.ofNat 64 b.toNat)))).sub = 0 := hsub
  have hacc' : (PTX.next (setReg t 2727 (.bits 32 (BitVec.ofNat 64 b.toNat)))).acc = [] := hacc
  have hb : (PTX.next (setReg t 2727 (.bits 32 (BitVec.ofNat 64 b.toNat)))).regs 2727 =
      some (.bits 32 (BitVec.ofNat 64 b.toNat)) := by simp [PTX.next, setReg]
  have hfr : ∀ r ∈ kStart ++ [1215, 441, 7140, 7243, 7240, 7241, 1221],
      (PTX.next (setReg t 2727 (.bits 32 (BitVec.ofNat 64 b.toNat)))).regs r = t.regs r :=
    fun r hr => sc3_setReg_ne (by rintro rfl; exact absurd hr (by decide))
  have hgx : (PTX.next (setReg t 2727 (.bits 32 (BitVec.ofNat 64 b.toNat)))).regs 7243 =
      some (w32 v.sc.gx) := (hfr 7243 (by decide)).trans h7243
  generalize PTX.next (setReg t 2727 (.bits 32 (BitVec.ofNat 64 b.toNat))) = t1 at *
  by_cases h0 : scmpi .eq .b (BitVec.ofNat 64 b.toNat) 0 = true
  · have h0' : scmpi .eq .b (BitVec.setWidth 64 b) 0 = true := by simpa using h0
    refine PostL.lands (d' := D.mk' (.tiles false)
        { v with sc := { v.sc with bal := BitVec.ofNat 64 b.toNat, pv := i32 0 } })
      (path := Paths4.path_entry_702 ++ Paths4.path_entry_705)
      (by simp [code, succ, h0', D.ite])
      (Step.checkCodeTable_append Paths4.path_entry_702_ok Paths4.path_entry_705_ok) ?_
    apply Exists.intro; refine ⟨?_, ?_, inv_mk (s := .tiles false) _ rfl⟩
    · sc3_pcc [Paths4.path_entry_702, Paths4.path_entry_705, hpc', hflt', hb, hgx, h0, hp19,
        hp22, w32, intResult]
    · refine ⟨rfl, rfl, hsub', hacc', ?_, ?_⟩
      · exact startRegs_frame hst (by sc3_fr hfr)
      · refine sc3_regs_tilesF ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        all_goals sc3_rd
        all_goals rwa [hfr _ (by decide)]
  · have h0' : scmpi .eq .b (BitVec.setWidth 64 b) 0 = false := by simpa using h0
    have h0f : scmpi .eq .b (BitVec.ofNat 64 b.toNat) 0 = false := by simpa using h0
    refine PostL.lands (d' := D.mk' (.pre false)
        { v with sc := { v.sc with bal := BitVec.ofNat 64 b.toNat } })
      (path := Paths4.path_entry_702 ++ Paths4.path_entry_703)
      (by simp [code, succ, h0', D.ite])
      (Step.checkCodeTable_append Paths4.path_entry_702_ok Paths4.path_entry_703_ok) ?_
    apply Exists.intro; refine ⟨?_, ?_, inv_mk (s := .pre false) _ rfl⟩
    · sc3_pcc [Paths4.path_entry_702, Paths4.path_entry_703, hpc', hflt', hb, hgx, h0f, w32,
        intResult]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by sc3_fr hfr), ?_⟩
      refine sc3_regs_preF ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals sc3_rd
      all_goals rwa [hfr _ (by decide)]

private theorem sc3_vote_true {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.vote true) v) := by
  refine stepAtL_of_post Shard5.code_vote_7 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain ⟨h1215, h7141, h7258, h7262, h7263, -⟩ := hsr
  simp only [rS4_eq, rS5_eq, rS4c_eq, rS5b_eq] at h1215 h7141 h7258 h7262 h7263
  obtain ⟨_, _, b, rfl, rfl⟩ := fires_vote_cont hf
  have hpc' : (PTX.next (setReg t 5860 (.bits 32 (BitVec.ofNat 64 b.toNat)))).pc = 7727 := by
    simp [PTX.next, setReg, hpc, Site.pc]
  have hflt' : (PTX.next (setReg t 5860 (.bits 32 (BitVec.ofNat 64 b.toNat)))).fault = none :=
    hflt
  have hsub' : (PTX.next (setReg t 5860 (.bits 32 (BitVec.ofNat 64 b.toNat)))).sub = 0 := hsub
  have hacc' : (PTX.next (setReg t 5860 (.bits 32 (BitVec.ofNat 64 b.toNat)))).acc = [] := hacc
  have hb : (PTX.next (setReg t 5860 (.bits 32 (BitVec.ofNat 64 b.toNat)))).regs 5860 =
      some (.bits 32 (BitVec.ofNat 64 b.toNat)) := by simp [PTX.next, setReg]
  have hfr : ∀ r ∈ kStart ++ [1215, 7141, 7258, 7262, 7263],
      (PTX.next (setReg t 5860 (.bits 32 (BitVec.ofNat 64 b.toNat)))).regs r = t.regs r :=
    fun r hr => sc3_setReg_ne (by rintro rfl; exact absurd hr (by decide))
  generalize PTX.next (setReg t 5860 (.bits 32 (BitVec.ofNat 64 b.toNat))) = t1 at *
  by_cases h0 : scmpi .eq .b (BitVec.ofNat 64 b.toNat) 0 = true
  · have h0' : scmpi .eq .b (BitVec.setWidth 64 b) 0 = true := by simpa using h0
    refine PostL.lands (d' := D.mk' (.tiles true)
        { v with sc := { v.sc with bal := BitVec.ofNat 64 b.toNat, pv := i32 0 } })
      (path := Paths5.path_entry_847) (by simp [code, succ, h0', D.ite])
      Paths5.path_entry_847_ok ?_
    apply Exists.intro; refine ⟨?_, ?_, inv_mk (s := .tiles true) _ rfl⟩
    · sc3_pcc [Paths5.path_entry_847, hpc', hflt', hb, h0, w32, intResult]
    · refine ⟨rfl, rfl, hsub', hacc', startRegs_frame hst (by sc3_fr hfr), ?_⟩
      refine sc3_regs_tilesT ?_ ?_ ?_ ?_ ?_ ?_
      all_goals sc3_rd
      all_goals rwa [hfr _ (by decide)]
  · have h0' : scmpi .eq .b (BitVec.setWidth 64 b) 0 = false := by simpa using h0
    have h0f : scmpi .eq .b (BitVec.ofNat 64 b.toNat) 0 = false := by simpa using h0
    refine PostL.lands (d' := D.mk' (.pre true)
        { v with sc := { v.sc with bal := BitVec.ofNat 64 b.toNat } })
      (path := Paths5.path_entry_847 ++ Paths5.path_entry_848)
      (by simp [code, succ, h0', D.ite])
      (Step.checkCodeTable_append Paths5.path_entry_847_ok Paths5.path_entry_848_ok) ?_
    apply Exists.intro; refine ⟨?_, ?_, inv_mk (s := .pre true) _ rfl⟩
    · sc3_pcc [Paths5.path_entry_847, Paths5.path_entry_848, hpc', hflt', hb, h0f, w32,
        intResult]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by sc3_fr hfr), ?_⟩
      refine sc3_regs_preT ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals sc3_rd
      all_goals rwa [hfr _ (by decide)]

theorem stepAt_vote {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (l : Bool) (v : V) : StepAtL (code p L g) (D.mk' (.vote l) v) := by
  cases l
  · exact sc3_vote_false hp v
  · exact sc3_vote_true v

private theorem sc3_pre_false {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (v : V) : StepAtL (code p L g) (D.mk' (.pre false) v) := by
  have hp19 := param19_eq hp
  have hp22 := param22_eq hp
  refine stepAtL_of_post Shard4.code_shfl_320 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain ⟨h1215, h441, h7140, h7243, h7240, h7241, h1221, h1222, -, h7247⟩ := hsr
  simp only [rS4_eq, rBatch0_eq] at h1215 h441 h7140 h7243 h7240 h7241 h1221 h1222 h7247
  obtain ⟨_, _, _, _, rv, _, rfl, rfl⟩ := fires_shfl_cont hf
  cases rv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hpc' : (PTX.next (setReg t 2729 (.bits 32 x))).pc = 3228 := by
        simp [PTX.next, setReg, hpc, Site.pc]
      have hflt' : (PTX.next (setReg t 2729 (.bits 32 x))).fault = none := hflt
      have hsub' : (PTX.next (setReg t 2729 (.bits 32 x))).sub = 0 := hsub
      have hacc' : (PTX.next (setReg t 2729 (.bits 32 x))).acc = [] := hacc
      have hx : (PTX.next (setReg t 2729 (.bits 32 x))).regs 2729 = some (.bits 32 x) := by
        simp [PTX.next, setReg]
      have hfr : ∀ r ∈ kStart ++ [1215, 441, 7140, 7243, 7240, 7241, 1221, 1222, 7247],
          (PTX.next (setReg t 2729 (.bits 32 x))).regs r = t.regs r :=
        fun r hr => sc3_setReg_ne (by rintro rfl; exact absurd hr (by decide))
      have hh : (PTX.next (setReg t 2729 (.bits 32 x))).regs 7140 = some (w32 (headsW p)) :=
        (hfr 7140 (by decide)).trans h7140
      generalize PTX.next (setReg t 2729 (.bits 32 x)) = t1 at *
      refine PostL.lands (d' := D.mk' (.tiles false)
          { v with sc := { v.sc with pv := mul32 x (headsW p) } })
        (path := Paths4.path_entry_704 ++ Paths4.path_entry_705)
        (by simp [code, succ, word32])
        (Step.checkCodeTable_append Paths4.path_entry_704_ok Paths4.path_entry_705_ok) ?_
      apply Exists.intro; refine ⟨?_, ?_, inv_mk (s := .tiles false) _ rfl⟩
      · sc3_pcc [Paths4.path_entry_704, Paths4.path_entry_705, hpc', hflt', hx, hh, hp19, hp22,
          w32]
      · refine ⟨rfl, rfl, hsub', hacc', startRegs_frame hst (by sc3_fr hfr), ?_⟩
        refine sc3_regs_tilesF ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        all_goals sc3_rd
        all_goals first
          | rwa [hfr _ (by decide)]
          | simp only [w32, mul32, headsW, paramW, r32, sc3_trunc32_idem]
    · exact PostL.stop (by simp [code, succ, word32, hbw])
  | _ => exact PostL.stop (by simp [code, succ, word32])

private theorem sc3_pre_true {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.pre true) v) := by
  refine stepAtL_of_post Shard5.code_shfl_336 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain ⟨h1215, h7141, h7258, h7262, h7263, h1611, -⟩ := hsr
  simp only [rS4_eq, rS5_eq, rS4c_eq, rS5b_eq] at h1215 h7141 h7258 h7262 h7263 h1611
  obtain ⟨_, _, _, _, rv, _, rfl, rfl⟩ := fires_shfl_cont hf
  cases rv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      refine PostL.here (d' := D.mk' (.tiles true) v) (by simp [code, succ, word32]) ?_
        (inv_mk (s := .tiles true) _ rfl)
      have hfr : ∀ r ∈ kStart ++ [1215, 7141, 7258, 7262, 7263, 1611],
          (PTX.next (setReg t 5862 (.bits 32 x))).regs r = t.regs r :=
        fun r hr => sc3_setReg_ne (by rintro rfl; exact absurd hr (by decide))
      refine ⟨by simp [PTX.next, setReg, hpc, Site.pc], hflt, hsub, hacc,
        startRegs_frame hst (fun r hr => hfr r (sc3_sub (by decide +kernel) r hr)), ?_⟩
      exact sc3_regs_tilesT ((hfr 1215 (by decide)).trans h1215)
        ((hfr 7141 (by decide)).trans h7141) ((hfr 7258 (by decide)).trans h7258)
        ((hfr 7262 (by decide)).trans h7262) ((hfr 7263 (by decide)).trans h7263)
        ((hfr 1611 (by decide)).trans h1611)
    · exact PostL.stop (by simp [code, succ, word32, hbw])
  | _ => exact PostL.stop (by simp [code, succ, word32])

theorem stepAt_pre {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (l : Bool) (v : V) : StepAtL (code p L g) (D.mk' (.pre l) v) := by
  cases l
  · exact sc3_pre_false hp v
  · exact sc3_pre_true v

theorem stepAt_q0 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' .q0 v) := by
  refine stepAtL_of_post Shard4.code_load_50 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain ⟨_, bs, rfl, hu⟩ := fires_mem_load_cont rfl rfl rfl rfl rfl rfl hf
  cases hrb : rebuild 3 bs with
  | error f => exact PostL.fault (by simp [code, succ, hrb]) (hu ▸ sc3_afterLoad1_err hrb)
  | ok val =>
    obtain rfl : u = PTX.next (setReg t 2848 val) := hu.trans (sc3_afterLoad1 rfl hsub hacc hrb)
    cases val with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine PostL.here (d' := D.mk' .q1 { v with sc := { v.sc with c0 := x } })
          (by simp [code, succ, hrb, word32]) ?_ (inv_mk (s := .q1) _ rfl)
        obtain ⟨h1, h2, hstg, h3, h4, h5, -, -⟩ := hsr
        have hfr : ∀ r ∈ kStart ++ [1215, 441, 7246, 7891, 7892] ++ kStage,
            (PTX.next (setReg t 2848 (w32 x))).regs r = t.regs r := fun r hr =>
          sc3_setReg_ne (by rintro rfl; exact absurd hr (by decide))
        refine ⟨by simp [PTX.next, setReg, hpc, Site.pc], hflt, hsub, hacc,
          startRegs_frame hst (fun r hr => hfr r (by simp [hr])), ?_⟩
        refine ⟨?_, ?_, stageRegs_frame hstg (fun r hr => hfr r (by simp [hr])), ?_, ?_, ?_,
          fun _ => ?_, fun h => by simp at h⟩
        · rw [rS4_eq.1] at h1 ⊢; rw [hfr 1215 (by simp)]; exact h1
        · rw [rS4_eq.2.1] at h2 ⊢; rw [hfr 441 (by simp)]; exact h2
        · rw [rS4b_eq.1] at h3 ⊢; rw [hfr 7246 (by simp)]; exact h3
        · rw [rS4b_eq.2.1] at h4 ⊢; rw [hfr 7891 (by simp)]; exact h4
        · rw [rS4b_eq.2.2.1] at h5 ⊢; rw [hfr 7892 (by simp)]; exact h5
        · rw [rS4b_eq.2.2.2.1]; simp [PTX.next, setReg]
      · exact PostL.stop (by simp [code, succ, hrb, word32, hbw])
    | _ => exact PostL.stop (by simp [code, succ, hrb, word32])

theorem stepAt_q1 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' .q1 v) := by
  refine stepAtL_of_post Shard4.code_load_51 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain ⟨_, bs, rfl, hu⟩ := fires_mem_load_cont rfl rfl rfl rfl rfl rfl hf
  cases hrb : rebuild 3 bs with
  | error f => exact PostL.fault (by simp [code, succ, hrb]) (hu ▸ sc3_afterLoad1_err hrb)
  | ok val =>
    obtain rfl : u = PTX.next (setReg t 2849 val) := hu.trans (sc3_afterLoad1 rfl hsub hacc hrb)
    cases val with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine PostL.lands (d' := D.mk' .uk { v with sc := { v.sc with c1 := x } })
          (path := Paths4.path_entry_709) (by simp [code, succ, hrb, word32])
          Paths4.path_entry_709_ok ?_
        obtain ⟨h1, h2, hstg, h3, h4, h5, h6, -⟩ := hsr
        simp only [rS4_eq, rS4b_eq] at h1 h2 h3 h4 h5 h6
        have h7503 : t.regs 7503 = some (b64 p.usedKBase) := by
          have := hst.2.2.2.2.2.2.2.2.2.2.1; simpa only [rStart_eq] using this
        have hpc' : (PTX.next (setReg t 2849 (.bits 32 x))).pc = 3371 := by
          simp [PTX.next, setReg, hpc, Site.pc]
        have hflt' : (PTX.next (setReg t 2849 (.bits 32 x))).fault = none := hflt
        have h2849 : (PTX.next (setReg t 2849 (.bits 32 x))).regs 2849 = some (w32 x) := by
          simp [PTX.next, setReg]
        have h2848 : (PTX.next (setReg t 2849 (.bits 32 x))).regs 2848 = some (w32 v.sc.c0) := by
          rw [PTX.next, sc3_setReg_ne (by decide)]; exact h6 (by simp)
        have h7503' : (PTX.next (setReg t 2849 (.bits 32 x))).regs 7503 =
            some (b64 p.usedKBase) := by
          rw [PTX.next, sc3_setReg_ne (by decide)]; exact h7503
        have h7891 : (PTX.next (setReg t 2849 (.bits 32 x))).regs 7891 =
            some (wideS (chosen v.sc)) := by
          rw [PTX.next, sc3_setReg_ne (by decide)]; exact h4
        have hsub' : (PTX.next (setReg t 2849 (.bits 32 x))).sub = 0 := hsub
        have hacc' : (PTX.next (setReg t 2849 (.bits 32 x))).acc = [] := hacc
        have hfr : ∀ r ∈ kStart ++ [1215, 441, 7246, 7891, 7892, 2848] ++ kStage,
            (PTX.next (setReg t 2849 (.bits 32 x))).regs r = t.regs r := fun r hr =>
          sc3_setReg_ne (by rintro rfl; exact absurd hr (by decide))
        generalize PTX.next (setReg t 2849 (.bits 32 x)) = t1 at *
        apply Exists.intro; refine ⟨?_, ?_, inv_mk (s := .uk) _ rfl⟩
        · sc3_pcc [Paths4.path_entry_709, hpc', hflt', h2849, h2848, h7503', h7891,
            w32]
        · refine ⟨rfl, rfl, hsub', hacc', startRegs_frame hst (by sc3_fr hfr), ?_⟩
          have hk : ∀ r ∈ [1215, 441, 7246, 7891, 7892, 2848], toRegsOver
              [(1223, Value.bits 32 (truncBits 32 (truncBits 32 v.sc.c0 - truncBits 32 x))),
                (7893, Value.bits 64 (truncBits 64 (truncBits 64 (BitVec.ofNat 64 p.usedKBase) +
                  truncBits 64 (BitVec.ofInt 64 (toSigned 32 (truncBits 32
                    (r32 (popc v.sc.bal) + r32 v.sc.gx)) * toSigned 32 (i32 4))))))] t1.regs r =
              t.regs r := by sc3_fr hfr
          refine ⟨?_, ?_, stageRegs_frame hstg (by sc3_fr hfr), ?_, ?_, ?_, fun _ => ?_,
            fun _ => ⟨?_, ?_⟩⟩ <;> simp only [rS4_eq, rS4b_eq]
          · rw [hk 1215 (by simp)]; exact h1
          · rw [hk 441 (by simp)]; exact h2
          · rw [hk 7246 (by simp)]; exact h3
          · rw [hk 7891 (by simp)]; exact h4
          · rw [hk 7892 (by simp)]; exact h5
          · rw [hk 2848 (by simp)]; exact h6 (by simp)
          · sc3_rd
          · sc3_rd; simp only [addrS, chosen, add32, r32, sc3_trunc32_idem, sc3_trunc64,
              Nat.reduceMul]
      · exact PostL.stop (by simp [code, succ, hrb, word32, hbw])
    | _ => exact PostL.stop (by simp [code, succ, hrb, word32])

theorem stepAt_tiles_true {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.tiles true) v) := by
  refine stepAtL_of_post Shard5.code_shfl_337 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain ⟨-, -, h7258, -, -, -⟩ := hsr
  simp only [rS4c_eq] at h7258
  have h1062 : t.regs 1062 = some (b32 (g % L.block / 32)) := by
    simpa only [rStart_eq] using hst.1
  have h2535 : t.regs 2535 = some (b32 L.sharedBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.1
  obtain ⟨_, _, _, _, rv, _, rfl, rfl⟩ := fires_shfl_cont hf
  cases rv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hpc' : (PTX.next (setReg t 5863 (.bits 32 x))).pc = 7733 := by
        simp [PTX.next, setReg, hpc, Site.pc]
      have hflt' : (PTX.next (setReg t 5863 (.bits 32 x))).fault = none := hflt
      have hsub' : (PTX.next (setReg t 5863 (.bits 32 x))).sub = 0 := hsub
      have hacc' : (PTX.next (setReg t 5863 (.bits 32 x))).acc = [] := hacc
      have hfr : ∀ r ∈ kStart ++ [7258],
          (PTX.next (setReg t 5863 (.bits 32 x))).regs r = t.regs r :=
        fun r hr => sc3_setReg_ne (by rintro rfl; exact absurd hr (by decide))
      have h1062' := (hfr 1062 (by decide)).trans h1062
      have h2535' := (hfr 2535 (by decide)).trans h2535
      generalize PTX.next (setReg t 5863 (.bits 32 x)) = t1 at *
      refine PostL.lands (d' := D.mk' (.wend true) v) (path := Paths5.path_entry_849)
        (by simp [code, succ]) Paths5.path_entry_849_ok ?_
      apply Exists.intro; refine ⟨?_, ?_, inv_mk (s := .wend true) _ rfl⟩
      · sc3_pcc [Paths5.path_entry_849, hpc', hflt', h1062', h2535', b32]
      · refine ⟨rfl, rfl, hsub', hacc', startRegs_frame hst (by sc3_fr hfr), ?_⟩
        refine sc3_regs_wend ?_ ?_
        all_goals sc3_rd
        all_goals first
          | rwa [hfr _ (by decide)]
          | simp only [sbSi, sbS, addi, add32, sel16, stg, scmpi, PTX.compare, warpW, sbW, r32,
              i32, sc3_u_beq_s, sc3_tr16_8, sc3_trunc32_idem, gt_iff_lt, Bool.false_eq_true,
              ↓reduceIte]
    · exact PostL.stop (by simp [code, succ, hbw])
  | _ => exact PostL.stop (by simp [code, succ])

/-! ### `uk`: the request-length path 3374..3420 in six segments -/

/-- A local run of `path` from `u` to a clean state at `pc`, registers outside `W` unchanged. -/
private def sc3_Ex (L : Launch) (g : Nat) (path : List (Nat × Instr)) (u : TState) (pc : Nat)
    (W : List Nat) (P : TState → Prop) : Prop :=
  ∃ t', execPath Assumptions.all L g path u = some t' ∧ t'.pc = pc ∧ t'.fault = none ∧
    t'.sub = 0 ∧ t'.acc = [] ∧ (∀ r, r ∉ W → t'.regs r = u.regs r) ∧ P t'

set_option hygiene false in
local macro "sc3_frame" : tactic => `(tactic| (
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Function.update, hr]))

local macro "sc3_val" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
  try simp only [sel, w32, sub32, add32, shrs, shru, andi, scmpi, scmp, r32, i32,
    sc3_trunc32_idem, PTX.compare, gt_iff_lt, ge_iff_le, Bool.false_eq_true, ↓reduceIte,
    Int.ofNat_lt, Nat.cast_inj, BitVec.natCast_eq_ofNat, $ts,*]))

private theorem sc3_uk1 {L : Launch} {g : Nat} {u : TState} {x : BitVec 64}
    (hpc : u.pc = 3374) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1224 : u.regs 1224 = some (w32 x)) :
    sc3_Ex L g (Paths4.path_entry_710.take 10) u 3384
      [2850, 2851, 2852, 2853, 2854, 483, 484, 485, 2855, 2856]
      fun t => t.regs 2856 = some (w32 (ceil128 x)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1224; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_710, execLocalA_core, h1224], rfl, rfl, rfl, rfl,
    by sc3_frame, ?_⟩
  sc3_val [ceil128]
  rfl

private theorem sc3_uk2 {L : Launch} {g : Nat} {u : TState} {x a r : BitVec 64}
    (hpc : u.pc = 3384) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1224 : u.regs 1224 = some (w32 x)) (h1223 : u.regs 1223 = some (w32 a))
    (h7246 : u.regs 7246 = some (w32 r)) :
    sc3_Ex L g ((Paths4.path_entry_710.drop 10).take 4) u 3388 [2857, 2858, 2859, 1225]
      fun t => t.regs 1225 = some (w32 (addi (add32 (add32 (shl r 8) x) a) 256)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1224 h1223 h7246; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_710, execLocalA_core, h1224, h1223, h7246], rfl, rfl,
    rfl, rfl, by sc3_frame, ?_⟩
  sc3_val [addi, shl]

private theorem sc3_uk3 {L : Launch} {g : Nat} {u : TState} {y z : BitVec 64}
    (hpc : u.pc = 3388) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1225 : u.regs 1225 = some (w32 y)) (h2856 : u.regs 2856 = some (w32 z)) :
    sc3_Ex L g ((Paths4.path_entry_710.drop 14).take 11) u 3399
      [2860, 2861, 2862, 2863, 2864, 486, 487, 488, 2865, 2866, 1226]
      fun t => t.regs 1226 = some (w32 (min32 z (ceil128 y))) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1225 h2856; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_710, execLocalA_core, h1225, h2856], rfl, rfl,
    rfl, rfl, by sc3_frame, ?_⟩
  sc3_val [ceil128, min32]
  rfl

private theorem sc3_uk4 {L : Launch} {g : Nat} {u : TState} {x a r s : BitVec 64}
    (hpc : u.pc = 3399) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1224 : u.regs 1224 = some (w32 x)) (h1223 : u.regs 1223 = some (w32 a))
    (h7246 : u.regs 7246 = some (w32 r)) (h2772 : u.regs 2772 = some (w32 s)) :
    sc3_Ex L g ((Paths4.path_entry_710.drop 25).take 6) u 3405
      [2867, 1227, 2868, 2869, 2870, 2871]
      fun t => t.regs 2868 = some (w32 (shl (or32 (shl r 1) s) 7)) ∧
        t.regs 2871 = some (w32 (addi (add32 (add32 (shl (or32 (shl r 1) s) 7) x) a) 128)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1224 h1223 h7246 h2772; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_710, execLocalA_core, h1224, h1223, h7246, h2772],
    rfl, rfl, rfl, rfl, by sc3_frame, ?_⟩
  constructor
  · sc3_val [shl, or32]
  · sc3_val [addi, shl, or32]

private theorem sc3_uk5 {L : Launch} {g : Nat} {u : TState} {y z m : BitVec 64}
    (hpc : u.pc = 3405) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h2871 : u.regs 2871 = some (w32 y)) (h2856 : u.regs 2856 = some (w32 z))
    (h1226 : u.regs 1226 = some (w32 m)) :
    sc3_Ex L g ((Paths4.path_entry_710.drop 31).take 13) u 3418
      [2872, 2873, 2874, 2875, 2876, 489, 490, 491, 2877, 2878, 2879, 2880, 1228]
      fun t => t.regs 1228 = some (w32 (addi (sub32 m (min32 z (ceil128 y))) 10)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h2871 h2856 h1226; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_710, execLocalA_core, h2871, h2856, h1226], rfl, rfl,
    rfl, rfl, by sc3_frame, ?_⟩
  sc3_val [ceil128, min32, addi]
  rfl

private theorem sc3_uk6 {L : Launch} {g : Nat} {u : TState} {b : BitVec 64}
    (hpc : u.pc = 3418) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h2774 : u.regs 2774 = some (w32 b)) :
    sc3_Ex L g (Paths4.path_entry_710.drop 44) u 3420 [2767, 2768]
      fun t => t.regs 2767 = some (.bits 32 (addi b 192)) ∧ t.regs 2768 = some (w32 (i32 1)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h2774; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_710, execLocalA_core, h2774], rfl, rfl,
    rfl, rfl, by sc3_frame, ?_⟩
  constructor
  · sc3_val [addi]
  · sc3_val []

/-- The registers written on the `uk` path. -/
private def sc3_ukW : List Nat :=
  [2850, 2851, 2852, 2853, 2854, 483, 484, 485, 2855, 2856, 2857, 2858, 2859, 1225,
    2860, 2861, 2862, 2863, 2864, 486, 487, 488, 2865, 2866, 1226,
    2867, 1227, 2868, 2869, 2870, 2871,
    2872, 2873, 2874, 2875, 2876, 489, 490, 491, 2877, 2878, 2879, 2880, 1228, 2767, 2768]

private theorem sc3_uk_split : Paths4.path_entry_710 =
    Paths4.path_entry_710.take 10 ++ ((Paths4.path_entry_710.drop 10).take 4 ++
      ((Paths4.path_entry_710.drop 14).take 11 ++ ((Paths4.path_entry_710.drop 25).take 6 ++
        ((Paths4.path_entry_710.drop 31).take 13 ++ Paths4.path_entry_710.drop 44)))) := by
  rfl

/-- The whole `uk` path 3374..3420 from the loaded `ukw = x`. -/
private theorem sc3_uk_run {L : Launch} {g : Nat} {u : TState} {x a r s b : BitVec 64}
    (hpc : u.pc = 3374) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1224 : u.regs 1224 = some (w32 x)) (h1223 : u.regs 1223 = some (w32 a))
    (h7246 : u.regs 7246 = some (w32 r)) (h2772 : u.regs 2772 = some (w32 s))
    (h2774 : u.regs 2774 = some (w32 b)) :
    sc3_Ex L g Paths4.path_entry_710 u 3420 sc3_ukW
      fun t =>
        t.regs 1225 = some (w32 (addi (add32 (add32 (shl r 8) x) a) 256)) ∧
        t.regs 1226 = some (w32 (min32 (ceil128 x)
          (ceil128 (addi (add32 (add32 (shl r 8) x) a) 256)))) ∧
        t.regs 2868 = some (w32 (shl (or32 (shl r 1) s) 7)) ∧
        t.regs 1228 = some (w32 (addi (sub32 (min32 (ceil128 x)
          (ceil128 (addi (add32 (add32 (shl r 8) x) a) 256)))
          (min32 (ceil128 x)
            (ceil128 (addi (add32 (add32 (shl (or32 (shl r 1) s) 7) x) a) 128)))) 10)) ∧
        t.regs 2767 = some (.bits 32 (addi b 192)) ∧ t.regs 2768 = some (w32 (i32 1)) := by
  obtain ⟨t1, e1, p1, f1, s1, a1, fr1, q1⟩ := sc3_uk1 (L := L) (g := g) hpc hf hs ha h1224
  obtain ⟨t2, e2, p2, f2, s2, a2, fr2, q2⟩ := sc3_uk2 (L := L) (g := g) p1 f1 s1 a1
    ((fr1 _ (by decide)).trans h1224) ((fr1 _ (by decide)).trans h1223)
    ((fr1 _ (by decide)).trans h7246)
  obtain ⟨t3, e3, p3, f3, s3, a3, fr3, q3⟩ := sc3_uk3 (L := L) (g := g) p2 f2 s2 a2
    q2 ((fr2 _ (by decide)).trans q1)
  obtain ⟨t4, e4, p4, f4, s4, a4, fr4, q4, q4'⟩ := sc3_uk4 (L := L) (g := g) p3 f3 s3 a3
    ((fr3 _ (by decide)).trans ((fr2 _ (by decide)).trans ((fr1 _ (by decide)).trans h1224)))
    ((fr3 _ (by decide)).trans ((fr2 _ (by decide)).trans ((fr1 _ (by decide)).trans h1223)))
    ((fr3 _ (by decide)).trans ((fr2 _ (by decide)).trans ((fr1 _ (by decide)).trans h7246)))
    ((fr3 _ (by decide)).trans ((fr2 _ (by decide)).trans ((fr1 _ (by decide)).trans h2772)))
  obtain ⟨t5, e5, p5, f5, s5, a5, fr5, q5⟩ := sc3_uk5 (L := L) (g := g) p4 f4 s4 a4 q4'
    ((fr4 _ (by decide)).trans ((fr3 _ (by decide)).trans ((fr2 _ (by decide)).trans q1)))
    ((fr4 _ (by decide)).trans q3)
  obtain ⟨t6, e6, p6, f6, s6, a6, fr6, q6, q6'⟩ := sc3_uk6 (L := L) (g := g) p5 f5 s5 a5
    ((fr5 _ (by decide)).trans ((fr4 _ (by decide)).trans ((fr3 _ (by decide)).trans
      ((fr2 _ (by decide)).trans ((fr1 _ (by decide)).trans h2774)))))
  refine ⟨t6, ?_, p6, f6, s6, a6, ?_, ?_⟩
  · rw [sc3_uk_split]
    exact execPath_append e1 (execPath_append e2 (execPath_append e3 (execPath_append e4
      (execPath_append e5 e6))))
  · intro r hr
    simp only [sc3_ukW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [fr6 r (by simp [hr]), fr5 r (by simp [hr]), fr4 r (by simp [hr]),
      fr3 r (by simp [hr]), fr2 r (by simp [hr]), fr1 r (by simp [hr])]
  · refine ⟨?_, ?_, ?_, ?_, q6, q6'⟩
    · rw [fr6 _ (by decide), fr5 _ (by decide), fr4 _ (by decide), fr3 _ (by decide)]; exact q2
    · rw [fr6 _ (by decide), fr5 _ (by decide), fr4 _ (by decide)]; exact q3
    · rw [fr6 _ (by decide), fr5 _ (by decide)]; exact q4
    · rw [fr6 _ (by decide)]; exact q5

theorem stepAt_uk {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' .uk v) := by
  refine stepAtL_of_post Shard4.code_load_52 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain ⟨_, bs, rfl, hu⟩ := fires_mem_load_cont rfl rfl rfl rfl rfl rfl hf
  cases hrb : rebuild 3 bs with
  | error f => exact PostL.fault (by simp [code, succ, hrb]) (hu ▸ sc3_afterLoad1_err hrb)
  | ok val =>
    obtain rfl : u = PTX.next (setReg t 1224 val) := hu.trans (sc3_afterLoad1 rfl hsub hacc hrb)
    cases val with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine PostL.lands (d' := D.mk' .wq { v with ukw := x })
          (path := Paths4.path_entry_710) (by simp [code, succ, hrb, word32])
          Paths4.path_entry_710_ok ?_
        obtain ⟨h1, h2, hstg, h3, -, -, -, h7⟩ := hsr
        have h1223 := (h7 rfl).1
        simp only [rS4_eq, rS4b_eq] at h1 h2 h3 h1223
        obtain ⟨-, -, h2772, h2774, -⟩ := id hstg
        simp only [rS4_eq] at h2772 h2774
        have hfr : ∀ r ∈ kStart ++ [1215, 441, 7246, 1223] ++ kStage,
            (PTX.next (setReg t 1224 (.bits 32 x))).regs r = t.regs r := fun r hr =>
          sc3_setReg_ne (by rintro rfl; exact absurd hr (by decide))
        obtain ⟨t2, hex, hpc2, hf2, hs2, ha2, hfr2, q1, q2, q3, q4, q5, q6⟩ :=
          sc3_uk_run (L := L) (g := g) (u := PTX.next (setReg t 1224 (.bits 32 x)))
            (by simp [PTX.next, setReg, hpc, Site.pc]) hflt hsub hacc
            (x := x) (by simp [PTX.next, setReg]) ((hfr 1223 (by simp)).trans h1223)
            ((hfr 7246 (by simp)).trans h3) ((hfr 2772 (by simp [kStage])).trans h2772)
            ((hfr 2774 (by simp [kStage])).trans h2774)
        have hdis : ∀ r ∈ kStart ++ [1215, 441, 7246, 1223, 1224] ++ kStage, r ∉ sc3_ukW := by
          decide +kernel
        have hk : ∀ r ∈ kStart ++ [1215, 441, 7246, 1223] ++ kStage,
            t2.regs r = t.regs r := fun r hr =>
          (hfr2 r (hdis r (sc3_sub (by decide +kernel) r hr))).trans (hfr r hr)
        have h1224 : t2.regs 1224 = some (w32 x) :=
          (hfr2 1224 (hdis 1224 (by simp))).trans (by simp [PTX.next, setReg])
        refine ⟨t2, hex, ⟨hpc2, hf2, hs2, ha2, startRegs_frame hst (fun r hr => hk r
          (by simp [hr])), ?_⟩, inv_mk (s := .wq) _ rfl⟩
        refine ⟨?_, ?_, stageRegs_frame hstg (fun r hr => hk r (by simp [hr])), ?_⟩
        · simp only [rS4_eq]; rw [hk 1215 (by simp)]; exact h1
        · simp only [rS4_eq]; rw [hk 441 (by simp)]; exact h2
        unfold TileRegs
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => absurd h (by simp [Site.pc]),
          fun h => absurd h (by simp [Site.pc]), fun h => absurd h (by simp [Site.pc]),
          fun h => absurd h (by simp [Site.pc]), fun h => absurd h (by simp [Site.pc]),
          fun h => absurd h (by simp [Site.pc])⟩ <;> simp only [rS4b_eq]
        · rw [hk 1223 (by simp)]; exact h1223
        · exact h1224
        · exact q1
        · exact q2
        · exact q4
        · exact q3
        · exact q5
        · exact q6
      · exact PostL.stop (by simp [code, succ, hrb, word32, hbw])
    | _ => exact PostL.stop (by simp [code, succ, hrb, word32])


private theorem sc4_fr_end {L : Launch} {g : Nat} {v : V} {t t' : TState}
    (h : t.regs (dstAt 5022) = some (w32 v.ppar) ∧ t.regs (dstAt 7737) = some (sbSi L g 192))
    (heq : ∀ r ∈ [7258, 5864], t'.regs r = t.regs r) :
    t'.regs (dstAt 5022) = some (w32 v.ppar) ∧ t'.regs (dstAt 7737) = some (sbSi L g 192) := by
  rcases h with ⟨h1, h2⟩
  simp only [rS4c_eq, rS5_eq] at h1 h2 ⊢
  exact ⟨(heq _ (by simp)).trans h1, (heq _ (by simp)).trans h2⟩

private theorem sc4_bias_upd {p : Params} {L : Launch} {g pc : Nat} {v : V} {t t' : TState}
    (h : t.regs (dstAt 3104) = some (w32 (laneW L g)) ∧
      t.regs (dstAt 3117) = some (.pred (skipFirst p L g)) ∧
      t.regs (dstAt 3282) = some (w32 (nbW L g)) ∧
      t.regs (dstAt 3398) = some (w32 (r166 p L g v)) ∧
      t.regs (dstAt 3423) = some (w32 (r169 p L g v)) ∧ BiasRegs p L g v pc t)
    (hgap : ∀ d ∈ [5180, 5270, 5277, 5535, 5681, 6307, 6531, 6551, 6557], d < 5189 → d < pc)
    (heq : ∀ r ∈ kBiasAll, r ≠ 4170 → t'.regs r = t.regs r)
    (h4170 : t'.regs 4170 = some (w32 (bAddr0 L g))) :
    t'.regs (dstAt 3104) = some (w32 (laneW L g)) ∧
      t'.regs (dstAt 3117) = some (.pred (skipFirst p L g)) ∧
      t'.regs (dstAt 3282) = some (w32 (nbW L g)) ∧
      t'.regs (dstAt 3398) = some (w32 (r166 p L g v)) ∧
      t'.regs (dstAt 3423) = some (w32 (r169 p L g v)) ∧ BiasRegs p L g v 5189 t' := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  rcases h6 with ⟨h0, h1', h2', h3', h4', h5', h6', h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, -, h22, h23, h24, h25, h26, h27, h28, h29⟩
  have hg := fun d hd hlt => hgap d hd hlt
  simp only [BiasRegs, rS4_eq, rS4b_eq, rS4c_eq, rS5_eq] at *
  have e : ∀ r ∈ kBiasAll, r ≠ 4170 → t'.regs r = t.regs r := heq
  refine ⟨(e _ (by simp [kBiasAll]) (by decide)).trans h1,
    (e _ (by simp [kBiasAll]) (by decide)).trans h2,
    (e _ (by simp [kBiasAll]) (by decide)).trans h3,
    (e _ (by simp [kBiasAll]) (by decide)).trans h4,
    (e _ (by simp [kBiasAll]) (by decide)).trans h5,
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h0,
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h1',
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h2',
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h3',
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h4',
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h5',
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h6',
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h7,
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h8,
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h9,
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h10,
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h11,
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h12,
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h13,
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h14,
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h15,
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h16,
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h17,
    (e _ (by simp [kBiasAll, kBias]) (by decide)).trans h18, fun i => ?_,
    fun hlt => (e _ (by simp [kBiasAll, kBias]) (by decide)).trans (h20 (hg 5180 (by simp) hlt)),
    fun _ => h4170,
    fun hlt => absurd hlt (by decide), fun hlt => absurd hlt (by decide),
    fun hlt => absurd hlt (by decide), fun hlt => absurd hlt (by decide),
    fun hlt => absurd hlt (by decide), fun hlt => absurd hlt (by decide),
    fun hlt => absurd hlt (by decide), fun hlt => absurd hlt (by decide)⟩
  have hi := h19 i
  rw [rBiasAddr2_eq] at hi ⊢
  have hm : 3982 + 4 * i.val ∈ kBiasAll := by
    simp [kBiasAll, kBias, List.mem_map, List.mem_range]
  exact (e _ hm (by omega)).trans hi

theorem stepAt_ws {p : Params} {L : Launch} {g : Nat} (r : Rd) (v : V) :
    StepAtL (code p L g) (D.mk' (.ws r) v) := by
  cases r
  · refine stepAt_of_tau Shard4.code_mbarWait_34 rfl rfl fun {t e u} hat _ hf => ?_
    obtain ⟨_, _, ok, _, _, rfl, rfl⟩ := fires_mbarWait_cont hf
    rcases t with ⟨pc0, regs, cf, sub0, acc0, f0⟩
    rcases hat with ⟨rfl, rfl, rfl, rfl, hst, hsr⟩
    have heq := sc4_upd (l := kFirstAll) (x := 9751) (regs := regs) (val := some (.pred ok))
      (by decide)
    refine stepTo rfl ?_
    cases ok
    · refine run_then Paths4.path_entry_714_ok
        (by pcc_sm [Paths4.path_entry_714, execLocalA_core]) ?_
      refine run_good Paths4.path_entry_715_ok ⟨_, by pcc_sm [Paths4.path_entry_715,
        execLocalA_core], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      exact ⟨rfl, rfl, rfl, rfl,
        startRegs_frame hst (fun r hr => heq r (by simp [kFirstAll, hr])),
        sc4_fr_first hsr (fun _ _ h => h) heq⟩
    · refine run_good Paths4.path_entry_714_ok ⟨_, by pcc_sm [Paths4.path_entry_714,
        execLocalA_core], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      show AtD p L g (D.mk' (.sld .first 0) v) _
      exact ⟨rfl, rfl, rfl, rfl,
        startRegs_frame hst (fun r hr => heq r (by simp [kFirstAll, hr])),
        sc4_fr_first hsr (by dsimp only [D.mk']; decide) heq⟩
  · refine stepAt_of_tau Shard4.code_mbarWait_37 rfl rfl fun {t e u} hat _ hf => ?_
    obtain ⟨_, _, ok, _, _, rfl, rfl⟩ := fires_mbarWait_cont hf
    rcases t with ⟨pc0, regs, cf, sub0, acc0, f0⟩
    rcases hat with ⟨rfl, rfl, rfl, rfl, hst, hsr⟩
    have heq := sc4_upd (l := kBiasAll) (x := 9754) (regs := regs) (val := some (.pred ok))
      (by decide)
    refine stepTo rfl ?_
    cases ok
    · refine run_then Paths4.path_entry_755_ok
        (by pcc_sm [Paths4.path_entry_755, execLocalA_core]) ?_
      refine run_good Paths4.path_entry_756_ok ⟨_, by pcc_sm [Paths4.path_entry_756,
        execLocalA_core], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      exact ⟨rfl, rfl, rfl, rfl,
        startRegs_frame hst (fun r hr => heq r (by simp [kBiasAll, hr])),
        sc4_fr_bias hsr (fun _ _ h => h) heq⟩
    · refine run_good Paths4.path_entry_755_ok ⟨_, by pcc_sm [Paths4.path_entry_755,
        execLocalA_core], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      show AtD p L g (D.mk' (.sld .bias 0) v) _
      exact ⟨rfl, rfl, rfl, rfl,
        startRegs_frame hst (fun r hr => heq r (by simp [kBiasAll, hr])),
        sc4_fr_bias hsr (by dsimp only [D.mk']; decide) heq⟩
  · refine stepAt_of_tau Shard5.code_mbarWait_40 rfl rfl fun {t e u} hat _ hf => ?_
    obtain ⟨_, _, ok, _, _, rfl, rfl⟩ := fires_mbarWait_cont hf
    rcases t with ⟨pc0, regs, cf, sub0, acc0, f0⟩
    rcases hat with ⟨rfl, rfl, rfl, rfl, hst, hsr⟩
    have heq := sc4_upd (l := kPlainAll) (x := 9821) (regs := regs) (val := some (.pred ok))
      (by decide)
    refine stepTo rfl ?_
    cases ok
    · refine run_then Paths5.path_entry_801_ok
        (by pcc_sm [Paths5.path_entry_801, execLocalA_core]) ?_
      refine run_good Paths5.path_entry_802_ok ⟨_, by pcc_sm [Paths5.path_entry_802,
        execLocalA_core], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      exact ⟨rfl, rfl, rfl, rfl,
        startRegs_frame hst (fun r hr => heq r (by simp [kPlainAll, hr])),
        sc4_fr_plain hsr (fun _ _ h => h) heq⟩
    · refine run_good Paths5.path_entry_801_ok ⟨_, by pcc_sm [Paths5.path_entry_801,
        execLocalA_core], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      show AtD p L g (D.mk' (.sld .plain 0) v) _
      exact ⟨rfl, rfl, rfl, rfl,
        startRegs_frame hst (fun r hr => heq r (by simp [kPlainAll, hr])),
        sc4_fr_plain hsr (by dsimp only [D.mk']; decide) heq⟩

theorem stepAt_wb {p : Params} {L : Launch} {g : Nat} (b : Bool) (v : V) :
    StepAtL (code p L g) (D.mk' (.wb b) v) := by
  cases b
  · refine stepAt_of_tau Shard4.code_mbarWait_35 rfl rfl fun {t e u} hat _ hf => ?_
    obtain ⟨_, _, ok, _, _, rfl, rfl⟩ := fires_mbarWait_cont hf
    rcases t with ⟨pc0, regs, cf, sub0, acc0, f0⟩
    rcases hat with ⟨rfl, rfl, rfl, rfl, hst, hsr⟩
    have heq := sc4_upd (l := kFirstAll) (x := 9752) (regs := regs) (val := some (.pred ok))
      (by decide)
    refine stepTo rfl ?_
    cases ok
    · refine run_then Paths4.path_entry_720_ok
        (by pcc_sm [Paths4.path_entry_720, execLocalA_core]) ?_
      refine run_good Paths4.path_entry_721_ok ⟨_, by pcc_sm [Paths4.path_entry_721,
        execLocalA_core], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      exact ⟨rfl, rfl, rfl, rfl,
        startRegs_frame hst (fun r hr => heq r (by simp [kFirstAll, hr])),
        sc4_fr_first hsr (fun _ _ h => h) heq⟩
    · refine run_good Paths4.path_entry_720_ok ⟨_, by pcc_sm [Paths4.path_entry_720,
        execLocalA_core], ?_, inv_mk _ rfl⟩
      show AtD p L g (D.mk' (.bld false 0) v) _
      exact ⟨rfl, rfl, rfl, rfl,
        startRegs_frame hst (fun r hr => heq r (by simp [kFirstAll, hr])),
        sc4_fr_first hsr (by dsimp only [D.mk']; decide) heq⟩
  · refine stepAt_of_tau Shard4.code_mbarWait_38 rfl rfl fun {t e u} hat _ hf => ?_
    obtain ⟨_, _, ok, _, _, rfl, rfl⟩ := fires_mbarWait_cont hf
    rcases t with ⟨pc0, regs, cf, sub0, acc0, f0⟩
    rcases hat with ⟨rfl, rfl, rfl, rfl, hst, hsr⟩
    refine stepTo rfl ?_
    cases ok
    · have heq := sc4_upd (l := kBiasAll) (x := 9755) (regs := regs)
        (val := some (.pred false)) (by decide)
      refine run_then Paths4.path_entry_761_ok
        (by pcc_sm [Paths4.path_entry_761, execLocalA_core]) ?_
      refine run_good Paths4.path_entry_762_ok ⟨_, by pcc_sm [Paths4.path_entry_762,
        execLocalA_core], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      exact ⟨rfl, rfl, rfl, rfl,
        startRegs_frame hst (fun r hr => heq r (by simp [kBiasAll, hr])),
        sc4_fr_bias hsr (fun _ _ h => h) heq⟩
    · have hbi := hsr.2.2.2.2.2
      have h3976 : regs 3976 = some (w32 (rowSb L g)) := by
        simpa [rS4c_eq] using hbi.2.2.2.2.2.2.2.2.2.1
      have h3977 : regs 3977 = some (w32 (bOff L g)) := by
        simpa [rS4c_eq] using hbi.2.2.2.2.2.2.2.2.2.2.1
      refine run_then Paths4.path_entry_761_ok
        (by pcc_sm [Paths4.path_entry_761, execLocalA_core]) ?_
      refine run_good Paths4.path_entry_763_ok ⟨_, by pcc_sm [Paths4.path_entry_763,
        execLocalA_core, h3976, h3977], ?_, inv_mk _ rfl⟩
      show AtD p L g (D.mk' (.bld true 0) v) _
      have hk : ∀ r ∈ kBiasAll, r ≠ 4170 → r ≠ 9755 ∧ r ≠ 4166 ∧ r ≠ 4167 ∧ r ≠ 4168 ∧
          r ≠ 4169 := by decide
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (fun r hr => by
          have := hk r (by simp [kBiasAll, hr]) (by simp [kStart] at hr; omega)
          simp [Function.update, this, show r ≠ 4170 by simp [kStart] at hr; omega]), ?_⟩
      refine sc4_bias_upd hsr (by dsimp only [D.mk']; decide) (fun r hr hne => by
          have := hk r hr hne
          simp [Function.update, this, hne]) ?_
      simp only [Function.update_self, bAddr0, swz, addi, add32, xor32, andi, shru, rowSb, r32,
        i32, w32, truncBits_idem]

theorem stepAt_wend {p : Params} {L : Launch} {g : Nat} (l : Bool) (v : V) :
    StepAtL (code p L g) (D.mk' (.wend l) v) := by
  refine stepAt_of_tau Shard5.code_mbarWait_42 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨_, _, ok, _, _, rfl, rfl⟩ := fires_mbarWait_cont hf
  rcases t with ⟨pc0, regs, cf, sub0, acc0, f0⟩
  rcases hat with ⟨rfl, rfl, rfl, rfl, hst, hsr⟩
  have heq := sc4_upd (l := kStart ++ [7258, 5864]) (x := 9887) (regs := regs)
    (val := some (.pred ok)) (by decide)
  refine stepTo rfl ?_
  cases ok
  · refine run_then Paths5.path_entry_850_ok
      (by pcc_sm [Paths5.path_entry_850, execLocalA_core]) ?_
    refine run_good Paths5.path_entry_851_ok ⟨_, by pcc_sm [Paths5.path_entry_851,
      execLocalA_core], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
    exact ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (fun r hr => heq r (by simp [hr])),
      sc4_fr_end hsr (fun r hr => heq r (by simp at hr ⊢; omega))⟩
  · refine run_good Paths5.path_entry_850_ok ⟨_, by pcc_sm [Paths5.path_entry_850,
      execLocalA_core], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
    exact ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (fun r hr => heq r (by simp [hr])),
      sc4_fr_end hsr (fun r hr => heq r (by simp at hr ⊢; omega))⟩

theorem stepAt_wq {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' .wq v) := by
  refine stepAt_of_tau Shard4.code_mbarWait_33 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨_, _, ok, _, _, rfl, rfl⟩ := fires_mbarWait_cont hf
  rcases t with ⟨pc0, regs, cf, sub0, acc0, f0⟩
  rcases hat with ⟨rfl, rfl, rfl, rfl, hst, hsr⟩
  cases ok
  · refine stepTo rfl ?_
    refine run_then Paths4.path_entry_711_ok
      (by pcc_sm [Paths4.path_entry_711, execLocalA_core]) ?_
    refine run_good Paths4.path_entry_712_ok ⟨_, by pcc_sm [Paths4.path_entry_712,
      execLocalA_core], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
    have heq := sc4_upd (l := kFirstAll) (x := 9750) (regs := regs) (val := some (.pred false))
      (by decide)
    exact ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (fun r hr => heq r (by simp [kFirstAll, hr])),
      sc4_fr_first hsr (fun _ _ h => h) heq⟩
  · refine stepTo rfl ?_
    have h1226 := hsr.2.2.2.2.2.2.1
    simp only [rS4b_eq] at h1226
    refine run_then Paths4.path_entry_711_ok
      (by pcc_sm [Paths4.path_entry_711, execLocalA_core]) ?_
    refine run_good Paths4.path_entry_713_ok ⟨_, by pcc_sm [Paths4.path_entry_713,
      execLocalA_core, h1226], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
    have hne : ∀ r, r ≠ 9750 → r ≠ 1229 → r ≠ 2770 →
        Function.update (Function.update (Function.update regs 9750 (some (Value.pred true))) 1229
          (some (Value.bits 32 (truncBits 32 (truncBits 32 (r166 p L g v) +
            truncBits 32 (BitVec.ofInt 64 (-1))))))) 2770
          (some (Value.bits 32 (truncBits 32 (BitVec.ofInt 64 0)))) r = regs r := by
      intro r h0 h1 h2
      simp only [Function.update, h0, h1, h2, dite_false]
    have hk : ∀ r ∈ kStart ++ kStage, r ≠ 9750 ∧ r ≠ 1229 ∧ r ≠ 2770 := by decide
    show AtD p L g (D.mk' (.ws .first) v) _
    rcases hsr with ⟨h1, h2, hstg, hti⟩
    rcases hti with ⟨h0, h1', h2', h3, h4, h5, h6, h7, -, h9, h10, h11, h12, h13⟩
    refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (fun r hr => by
      have := hk r (by simp [hr]); exact hne r this.1 this.2.1 this.2.2), ?_⟩
    simp only [rS4_eq, rS4b_eq] at h1 h2 h0 h1' h2' h3 h4 h5 h6 h7
    refine ⟨by rw [rS4_eq.1]; exact (hne _ (by decide) (by decide) (by decide)).trans h1,
      by rw [rS4_eq.2.1]; exact (hne _ (by decide) (by decide) (by decide)).trans h2,
      stageRegs_frame hstg (fun r hr => by
        have := hk r (by simp [hr]); exact hne r this.1 this.2.1 this.2.2), ?_⟩
    simp only [TileRegs, rS4b_eq] at *
    refine ⟨(hne _ (by decide) (by decide) (by decide)).trans h0,
      (hne _ (by decide) (by decide) (by decide)).trans h1',
      (hne _ (by decide) (by decide) (by decide)).trans h2',
      (hne _ (by decide) (by decide) (by decide)).trans h3,
      (hne _ (by decide) (by decide) (by decide)).trans h4,
      (hne _ (by decide) (by decide) (by decide)).trans h5,
      (hne _ (by decide) (by decide) (by decide)).trans h6,
      (hne _ (by decide) (by decide) (by decide)).trans h7,
      fun _ => ⟨by simp [Function.update]; rfl, by simp [Function.update]; rfl⟩,
      fun hlt => absurd hlt (by decide), fun hlt => absurd hlt (by decide),
      fun hlt => absurd hlt (by decide), fun hlt => absurd hlt (by decide),
      fun hlt => absurd hlt (by decide)⟩

theorem stepAt_barEnd {p : Params} {L : Launch} {g : Nat} (hw : g % L.block / 32 < 8)
    (l : Bool) (v : V) : StepAtL (code p L g) (D.mk' (.barEnd l) v) := by
  refine stepAt_of_tau Shard5.code_bar_13 rfl rfl fun {t e u} hat _ hf => ?_
  obtain rfl := fires_barArrive_cont hf
  rcases t with ⟨pc0, regs, cf, sub0, acc0, f0⟩
  rcases hat with ⟨rfl, rfl, rfl, rfl, hst, hsr⟩
  refine stepTo rfl ?_
  have h1062 : regs 1062 = some (b32 (g % L.block / 32)) := by simpa [rStart_eq] using hst.1
  have hk : ∀ r ∈ kStart ++ [7258, 5864], r ≠ 5867 ∧ r ≠ 681 := by decide
  generalize g % L.block / 32 = w at hw h1062
  interval_cases w <;>
  exact run_good Paths5.path_entry_852_ok ⟨_,
    by pcc_sm [Paths5.path_entry_852, execLocalA_core, h1062],
    ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (fun r hr => by
        have := hk r (by simp [hr]); simp [Function.update, this]),
      sc4_fr_end hsr (fun r hr => by
        have := hk r (by simp at hr ⊢; omega); simp [Function.update, this])⟩,
    .inl ⟨rfl, rfl, rfl⟩⟩


/-! ## SC3F: `tiles false` -/

private theorem sc3f_execInstr_selp {L : Launch} {g d p w : Nat} {ik : IType} {a b : Opnd}
    {t : TState} {c : Bool} {va vb : BitVec 64} (hf : t.fault = none)
    (hloc : (Op.int ⟨.selp, .int ik w, false, [some d], [a, b, .reg p]⟩).isLocal = true)
    (hp : readReg t p = .ok (.pred c))
    (ha : readValue L g t w a = .ok (.bits w va))
    (hb : readValue L g t w b = .ok (.bits w vb)) (hw : (Value.bits w va).bytes = w / 8)
    (hwb : (Value.bits w vb).bytes = w / 8) :
    execInstr [] L g ⟨none, .int ⟨.selp, .int ik w, false, [some d], [a, b, .reg p]⟩⟩ t =
      some (PTX.next (setReg t d (.bits w (if c = true then va else vb)))) := by
  apply execInstr_unguarded hf hloc
  rw [execLocalA_nil, execLocal_selp rfl]
  simp only [execMove, hp, bind, Except.bind]
  cases c <;> simp [DType.width, ha, hb, hw, hwb, pure, Except.pure]

private theorem sc3f_execPath_cons_selp {L : Launch} {g pc pc0 sub d p w : Nat} {ik : IType}
    {a b : Opnd} {rest : List (Nat × Instr)} {m : List (Nat × Value)}
    {regs : Nat → Option Value} {cf : Option Bool} {acc : List Value} {t' : TState} {c : Bool}
    {va vb : BitVec 64} (hpc : pc = pc0)
    (hloc : (Op.int ⟨.selp, .int ik w, false, [some d], [a, b, .reg p]⟩).isLocal = true)
    (hp : readReg ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ p = .ok (.pred c))
    (ha : readValue L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ w a = .ok (.bits w va))
    (hb : readValue L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ w b = .ok (.bits w vb))
    (hw : (Value.bits w va).bytes = w / 8) (hwb : (Value.bits w vb).bytes = w / 8)
    (hrest : execPath [] L g rest
      ⟨pc + 1, toRegsOver (insReg d (.bits w (if c = true then va else vb)) m) regs,
        cf, sub, acc, none⟩ = some t') :
    execPath [] L g
      ((pc0, ⟨none, .int ⟨.selp, .int ik w, false, [some d], [a, b, .reg p]⟩⟩) :: rest)
      ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ = some t' := by
  have hx := sc3f_execInstr_selp rfl hloc hp ha hb hw hwb
  simp only [PTX.next, setReg_mk_toRegsOver] at hx
  exact (execPath_cons_some hpc hx).trans hrest

private theorem sc3f_execInstr_div {L : Launch} {g d : Nat} {a b : Opnd} {t : TState}
    {va vb : BitVec 64} {q : Int} (hf : t.fault = none)
    (hloc : (Op.int ⟨.div, .int .s 32, false, [some d], [a, b]⟩).isLocal = true)
    (ha : readBits L g t 32 a = .ok va) (hb : readBits L g t 32 b = .ok vb)
    (hd : intDiv .s 32 va vb = .ok q) :
    execInstr [] L g ⟨none, .int ⟨.div, .int .s 32, false, [some d], [a, b]⟩⟩ t =
      some (PTX.next (setReg t d (.bits 32 (intBits 32 q)))) := by
  apply execInstr_unguarded hf hloc
  rw [execLocalA_nil]
  simp [execLocal, Op.rule, IntInstr.rule, execInt, DType.intLanes?, DType.width,
    ha, hb, hd, bind, Except.bind, pure, Except.pure, intResult]

private theorem sc3f_execPath_cons_div {L : Launch} {g pc pc0 sub d : Nat} {a b : Opnd}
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
  have hx := sc3f_execInstr_div rfl hloc ha hb hd
  simp only [PTX.next, setReg_mk_toRegsOver] at hx
  exact (execPath_cons_some hpc hx).trans hrest

private theorem sc3f_mod32_mod64 (n : Nat) :
    n % 4294967296 % 18446744073709551616 = n % 4294967296 := Nat.mod_eq_of_lt (by omega)

private theorem sc3f_mod64_mod32 (n : Nat) :
    n % 18446744073709551616 % 4294967296 = n % 4294967296 := Nat.mod_mod_of_dvd _ (by decide)

private theorem sc3f_trunc32_idem (x : BitVec 64) :
    truncBits 32 (truncBits 32 x) = truncBits 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, sc3f_mod32_mod64, Nat.mod_mod, Nat.reducePow]

private theorem sc3f_trunc64 (x : BitVec 64) : truncBits 64 x = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, Nat.mod_mod]
  exact Nat.mod_eq_of_lt x.isLt

private theorem sc3f_toSigned32_trunc (x : BitVec 64) :
    toSigned 32 (truncBits 32 x) = toSigned 32 x := by
  simp only [toSigned, truncBits, BitVec.toNat_ofNat, sc3f_mod32_mod64, Nat.mod_mod,
    Nat.reducePow]

private theorem sc3f_trunc32_ite (c : Prop) [Decidable c] (a b : BitVec 64) :
    truncBits 32 (if c then a else b) = if c then truncBits 32 a else truncBits 32 b := by
  split_ifs <;> rfl

private theorem sc3f_execPath_ite_true {A : List Assumption} {L : Launch} {g : Nat}
    {path : List (Nat × Instr)} {c : Prop} [Decidable c] {t1 t2 : TState} {r : Option TState}
    (hc : c) (h : execPath A L g path t1 = r) :
    execPath A L g path (if c then t1 else t2) = r := by
  simpa [hc] using h

private theorem sc3f_execPath_ite_false {A : List Assumption} {L : Launch} {g : Nat}
    {path : List (Nat × Instr)} {c : Prop} [Decidable c] {t1 t2 : TState} {r : Option TState}
    (hc : ¬ c) (h : execPath A L g path t2 = r) :
    execPath A L g path (if c then t1 else t2) = r := by
  simpa [hc] using h

local macro "sc3f_step" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    first
      | (pcc_unroll_step [Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
           Int.ofNat_eq_natCast, $ts,*]
         try simp only [Bool.bne_false, Bool.bne_true, Bool.false_eq_true, Bool.not_false,
           Bool.not_true, ↓reduceIte, Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow,
           Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]
         try (first
           | (apply sc3f_execPath_ite_true; on_goal 1 =>
               (simp_all [PTX.compare, sc3f_mod32_mod64, sc3f_mod64_mod32,
                  Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
                  sc3f_trunc32_idem, sc3f_toSigned32_trunc,
                  ge_iff_le, Int.ofNat_inj, Bool.not_eq_true', Bool.not_eq_false',
                  Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff,
                  Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
                  decide_eq_false_iff_not, Int.not_lt, $ts,*]
                (try grind)
                done))
           | (apply sc3f_execPath_ite_false; on_goal 1 =>
               (simp_all [PTX.compare, sc3f_mod32_mod64, sc3f_mod64_mod32,
                  Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
                  sc3f_trunc32_idem, sc3f_toSigned32_trunc,
                  ge_iff_le, Int.ofNat_inj, Bool.not_eq_true', Bool.not_eq_false',
                  Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff,
                  Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
                  decide_eq_false_iff_not, Int.not_lt, $ts,*]
                (try grind)
                done)))
         try simp only [PTX.skip])
      | (apply sc3f_execPath_cons_selp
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
         (on_goal 1 => rfl)
         (on_goal 1 => rfl)
         (try simp only [PTX.V5.Tactics.reduceInsReg]))
      | (apply sc3f_execPath_cons_div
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
         (on_goal 1 => first | assumption | (simp only [$ts,*]; done))
         (try simp only [PTX.V5.Tactics.reduceInsReg]))))

local macro "sc3f_pcc" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try rw [execPath_core_eq (by decide +kernel)]
    try dsimp only [HAppend.hAppend, Append.append, List.append, List.take, List.drop, $ts,*]
    try pcc_over_init
    (repeat sc3f_step [$ts,*])
    try rfl))

private theorem sc3f_setReg_ne {t : TState} {d r : Nat} {v : Value} (h : r ≠ d) :
    (setReg t d v).regs r = t.regs r := by
  simp [setReg, Function.update_of_ne h]

private theorem sc3f_afterLoad1 {t : TState} {ds : List Nat} {d : Nat} {bs : List (Option Byte)}
    {v : Value} (hd : ds = [d]) (hs : t.sub = 0) (ha : t.acc = []) (hr : rebuild 3 bs = .ok v) :
    afterLoad t ds bs = PTX.next (setReg t d v) := by
  subst hd; cases t; simp only at hs ha; subst hs ha
  simp [afterLoad, hr, setRegs, PTX.next, setReg]

private theorem sc3f_afterLoad1_err {t : TState} {ds : List Nat} {bs : List (Option Byte)}
    {f : Fault} (hr : rebuild 3 bs = .error f) : (afterLoad t ds bs).fault = some f := by
  simp [afterLoad, hr]

private theorem sc3f_sub {l1 l2 : List Nat} (h : l1.all (fun r => l2.contains r) = true) :
    ∀ r ∈ l1, r ∈ l2 := fun r hr => by
  have := List.all_eq_true.mp h r hr
  simpa using this

private theorem sc3f_u_beq_s : (some IType.u == some IType.s) = false := rfl
private theorem sc3f_s_beq_s : (some IType.s == some IType.s) = true := rfl
private theorem sc3f_tr16_8 : (truncBits 16 (BitVec.ofInt 64 8)).toNat = 8 := by decide

private theorem sc3f_min_3 : min 3 32 = 3 := rfl
private theorem sc3f_min_4 : min 4 32 = 4 := rfl
private theorem sc3f_min_5 : min 5 32 = 5 := rfl
private theorem sc3f_min_6 : min 6 32 = 6 := rfl
private theorem sc3f_min_8 : min 8 32 = 8 := rfl

private theorem sc3f_divOk_true {x y : BitVec 64} (h : divOk x y = true) :
    ∃ q, intDiv .s 32 (r32 x) (r32 y) = .ok q ∧ intBits 32 q = sdiv x y := by
  unfold divOk divOkAux sdiv divQAux at *
  cases hd : intDiv .s 32 (r32 x) (r32 y) with
  | ok q => exact ⟨q, rfl, rfl⟩
  | error f => simp [hd] at h

private theorem sc3f_divOk_false {x y : BitVec 64} (h : divOk x y = false) :
    ∃ f, intDiv .s 32 (r32 x) (r32 y) = .error f := by
  unfold divOk divOkAux at h
  cases hd : intDiv .s 32 (r32 x) (r32 y) with
  | ok q => simp [hd] at h
  | error f => exact ⟨f, rfl⟩

private theorem sc3f_take_ok {path : List (Nat × Instr)} {n : Nat}
    (h : checkCodeTable kernel path) : checkCodeTable kernel (path.take n) := by
  simp only [checkCodeTable, List.map_take]
  exact congrArg (List.take n) h

private theorem sc3f_code_get {path : List (Nat × Instr)} {i : Nat}
    (ht : checkCodeTable kernel path) (hi : i < path.length) :
    kernel.code[path[i].1]? = some path[i].2 := by
  have h := congrArg (fun l => l[i]?) ht
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some] at h
  exact Option.some.inj h

private theorem sc3f_regs_wend {p : Params} {L : Launch} {g : Nat} {v : V} {l : Bool}
    {t : TState} (h7258 : t.regs 7258 = some (w32 v.ppar))
    (h5864 : t.regs 5864 = some (sbSi L g 192)) :
    SiteRegs p L g (D.mk' (.wend l) v) t := by
  simp only [SiteRegs, rS4c_eq, rS5_eq]
  exact ⟨h7258, h5864⟩

private def sc3f_r55 (x k h : BitVec 64) : BitVec 64 :=
  min32 (sel (scmp .gt .s (shrs (shl x 8) 3) k) (sel (scmp .gt .s (shrs (shl x 8) 4) k)
    (sel (scmp .gt .s (shrs (shl x 8) 5) k) (sel (scmp .gt .s (shrs (shl x 8) 6) k)
      (i32 1) (i32 2)) (i32 4)) (i32 8)) (i32 16)) h

private theorem sc3f_minmax : (IntOp.min false == IntOp.max false) = false := rfl

private theorem sc3f_n2 {p : Params} {L : Launch} {g : Nat} {c : ScanD} :
    (coords p L g c).n2 = sub32 (coords p L g c).n1
      (mul32 (fdiv (coords p L g c).n1 (coords p L g c).d1) (coords p L g c).d1) := rfl

private theorem sc3f_d2 {p : Params} {L : Launch} {g : Nat} {c : ScanD} :
    (coords p L g c).d2 =
      sel (scmp .gt .s (add32 (mul32 (fdiv (coords p L g c).n1 (coords p L g c).d1)
          (sc3f_r55 c.nt (paramW 800) (headsW p))) (sc3f_r55 c.nt (paramW 800) (headsW p)))
          (headsW p))
        (sub32 (headsW p) (mul32 (fdiv (coords p L g c).n1 (coords p L g c).d1)
          (sc3f_r55 c.nt (paramW 800) (headsW p))))
        (sc3f_r55 c.nt (paramW 800) (headsW p)) := by
  simp only [coords, sc3f_r55]

private theorem sc3f_row {p : Params} {L : Launch} {g : Nat} {c : ScanD} :
    rowOff p L g c = add32 (sub32 c.nt (sdiv (coords p L g c).n2 (coords p L g c).d2))
      (sel (scmp .eq .b (coords p L g c).n2
          (mul32 (coords p L g c).d2 (sdiv (coords p L g c).n2 (coords p L g c).d2)) ||
        scmpi .gt .s (xor32 (coords p L g c).d2 (coords p L g c).n2) (-1))
        (i32 (-1)) (i32 0)) := rfl

/-- Normalize a register value read off a run overlay against its abbreviation form. -/
local macro "sc3f_val" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [PTX.V5.Tactics.reduceToRegsOver, toRegsOver_nil, w32, min32, sel,
    scmp, scmpi, shl, shrs, shru, r32, i32, PTX.compare, sc3f_trunc32_idem, sc3f_trunc32_ite,
    paramW, headsW, gt_iff_lt, ge_iff_le, sc3f_minmax, Bool.false_eq_true, ↓reduceIte, add32,
    sub32, mul32, xor32, andi, addi, or32, fdiv, $ts,*]; try rfl))

private def sc3f_k1 : List Nat := kStart ++ [1215, 441, 7140, 7247, 7150, 2730]

private theorem sc3f_seg1 {p : Params} {L : Launch} {g : Nat} {t : TState} {c : ScanD}
    (hpc : t.pc = 3232) (hf : t.fault = none) (hs : t.sub = 0) (ha : t.acc = [])
    (h2730 : t.regs 2730 = some (w32 c.nt))
    (h1221 : t.regs 1221 = some (w32 (sub32 c.cur (mul32 c.tot (headsW p)))))
    (h7245 : t.regs 7245 = some (w32 c.pv)) (h1072 : t.regs 1072 = some (w32 (ctaW L g)))
    (h7157 : t.regs 7157 = some (w32 (paramW 800)))
    (h7140 : t.regs 7140 = some (w32 (headsW p))) :
    ∃ t1, execPath Assumptions.all L g (Paths4.path_entry_706.take 17) t = some t1 ∧
      t1.pc = 3249 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      t1.regs 2732 = some (w32 (coords p L g c).n1) ∧
      t1.regs 2742 = some (w32 (sc3f_r55 c.nt (paramW 800) (headsW p))) ∧
      t1.regs 2743 = some (w32 (coords p L g c).d1) ∧
      ∀ r ∈ sc3f_k1, t1.regs r = t.regs r := by
  apply Exists.intro; constructor
  · sc3f_pcc [Paths4.path_entry_706, hpc, hf, hs, ha, h2730, h1221, h7245, h1072, h7157, h7140,
      w32]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, fun r hr => toRegsOver_of_fresh
      (List.all_eq_true.mp (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)⟩
    · sc3f_val [coords]
    · sc3f_val [sc3f_r55]
    · sc3f_val [coords, sc3f_r55]

private theorem sc3f_seg2 {p : Params} {L : Launch} {g : Nat} {t : TState} {c : ScanD}
    {q : Int} (hpc : t.pc = 3249) (hf : t.fault = none) (hs : t.sub = 0) (ha : t.acc = [])
    (h2732 : t.regs 2732 = some (w32 (coords p L g c).n1))
    (h2742 : t.regs 2742 = some (w32 (sc3f_r55 c.nt (paramW 800) (headsW p))))
    (h2743 : t.regs 2743 = some (w32 (coords p L g c).d1))
    (h7140 : t.regs 7140 = some (w32 (headsW p)))
    (hq : intDiv .s 32 (r32 (coords p L g c).n1) (r32 (coords p L g c).d1) = .ok q)
    (hqb : intBits 32 q = sdiv (coords p L g c).n1 (coords p L g c).d1) :
    ∃ t1, execPath Assumptions.all L g ((Paths4.path_entry_706.drop 17).take 15) t = some t1 ∧
      t1.pc = 3264 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      t1.regs 2750 = some (w32 (coords p L g c).n2) ∧
      t1.regs 2754 = some (w32 (coords p L g c).d2) ∧
      ∀ r ∈ sc3f_k1, t1.regs r = t.regs r := by
  apply Exists.intro; constructor
  · sc3f_pcc [Paths4.path_entry_706, hpc, hf, hs, ha, h2732, h2742, h2743, h7140, hq, hqb, w32]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, fun r hr => toRegsOver_of_fresh
      (List.all_eq_true.mp (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)⟩
    · rw [sc3f_n2]; sc3f_val []
    · rw [sc3f_d2]; sc3f_val []

private theorem sc3f_seg3 {p : Params} {L : Launch} {g : Nat} {t : TState} {c : ScanD}
    {q : Int} (hpc : t.pc = 3264) (hf : t.fault = none) (hs : t.sub = 0) (ha : t.acc = [])
    (h2730 : t.regs 2730 = some (w32 c.nt))
    (h2750 : t.regs 2750 = some (w32 (coords p L g c).n2))
    (h2754 : t.regs 2754 = some (w32 (coords p L g c).d2))
    (h7247 : t.regs 7247 = some (w32 (chosen c)))
    (h7150 : t.regs 7150 = some (w32 (paramW p.batch)))
    (hq : intDiv .s 32 (r32 (coords p L g c).n2) (r32 (coords p L g c).d2) = .ok q)
    (hqb : intBits 32 q = sdiv (coords p L g c).n2 (coords p L g c).d2) :
    ∃ t1, execPath Assumptions.all L g (Paths4.path_entry_706.drop 32) t = some t1 ∧
      t1.pc = 3274 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      t1.regs 7246 = some (w32 (rowOff p L g c)) ∧
      t1.regs 783 = some (.pred (scmp .lt .s (chosen c) (paramW p.batch))) ∧
      ∀ r ∈ sc3f_k1, t1.regs r = t.regs r := by
  apply Exists.intro; constructor
  · sc3f_pcc [Paths4.path_entry_706, hpc, hf, hs, ha, h2730, h2750, h2754, h7247, h7150, hq,
      hqb, w32]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, fun r hr => toRegsOver_of_fresh
      (List.all_eq_true.mp (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)⟩
    · rw [sc3f_row]; sc3f_val []
    · sc3f_val []

private theorem sc3f_seg4 {L : Launch} {g : Nat} {t : TState} (b : Bool)
    (hpc : t.pc = 3274) (hf : t.fault = none) (hs : t.sub = 0) (ha : t.acc = [])
    (h1062 : t.regs 1062 = some (b32 (g % L.block / 32)))
    (h783 : t.regs 783 = some (.pred b)) :
    ∃ t1, execPath Assumptions.all L g Paths4.path_entry_707 t = some t1 ∧
      t1.pc = (if b then 3286 else 7733) ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      t1.regs 5127 = some (w32 (nbW L g)) ∧ t1.regs 7258 = some (w32 (i32 1)) ∧
      ∀ r ∈ sc3f_k1 ++ [7246], t1.regs r = t.regs r := by
  cases b
  · apply Exists.intro; constructor
    · sc3f_pcc [Paths4.path_entry_707, hpc, hf, hs, ha, h1062, h783, b32]
    · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, fun r hr => toRegsOver_of_fresh
        (List.all_eq_true.mp (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)⟩
      · sc3f_val [nbW, warpW, stg, b32]
      · sc3f_val []
  · apply Exists.intro; constructor
    · sc3f_pcc [Paths4.path_entry_707, hpc, hf, hs, ha, h1062, h783, b32]
    · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, fun r hr => toRegsOver_of_fresh
        (List.all_eq_true.mp (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)⟩
      · sc3f_val [nbW, warpW, stg, b32]
      · sc3f_val []

private theorem sc3f_seg5F {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 7733) (hf : t.fault = none) (hs : t.sub = 0) (ha : t.acc = [])
    (h1062 : t.regs 1062 = some (b32 (g % L.block / 32)))
    (h2535 : t.regs 2535 = some (b32 L.sharedBase)) :
    ∃ t1, execPath Assumptions.all L g Paths5.path_entry_849 t = some t1 ∧
      t1.pc = 7738 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      t1.regs 5864 = some (sbSi L g 192) ∧
      ∀ r ∈ sc3f_k1 ++ [5127, 7258], t1.regs r = t.regs r := by
  apply Exists.intro; constructor
  · sc3f_pcc [Paths5.path_entry_849, hpc, hf, hs, ha, h1062, h2535, b32]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, fun r hr => toRegsOver_of_fresh
      (List.all_eq_true.mp (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)⟩
    simp only [PTX.V5.Tactics.reduceToRegsOver, sbSi, sbS, addi, add32, sel16,
      stg, scmpi, PTX.compare, warpW, sbW, r32, i32, sc3f_u_beq_s, sc3f_tr16_8,
      sc3f_trunc32_idem, gt_iff_lt, Bool.false_eq_true, ↓reduceIte]

private def sc3f_k5 : List Nat := kStart ++ [1215, 441, 7246, 5127, 7258, 7247]

private def sc3f_kA : List Nat := [481, 2772, 2774, 2769, 2771, 2784, 2788, 2789]

private def sc3f_kB : List Nat := [2794, 2798, 2802, 2806, 2810, 2814, 2818]

private theorem sc3f_seg5a {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 3286) (hf : t.fault = none) (hs : t.sub = 0) (ha : t.acc = [])
    (h1062 : t.regs 1062 = some (b32 (g % L.block / 32)))
    (h2535 : t.regs 2535 = some (b32 L.sharedBase)) :
    ∃ t1, execPath Assumptions.all L g (Paths4.path_entry_708.take 22) t = some t1 ∧
      t1.pc = 3308 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      t1.regs 481 = some (.pred (stg L g)) ∧
      t1.regs 2772 = some (w32 (sel (stg L g) (i32 1) (i32 0))) ∧
      t1.regs 2774 = some (w32 (sbS L g)) ∧
      t1.regs 2769 = some (sbSi L g 80) ∧
      t1.regs 2771 = some (sbSi L g 320) ∧
      t1.regs 2784 = some (w32 (bAddr0 L g)) ∧
      t1.regs 2788 = some (w32 (tmS L g)) ∧
      t1.regs 2789 = some (w32 (ori (tmS L g) 64)) ∧
      t1.regs 2775 = some (w32 (tidW L g)) ∧
      t1.regs 2778 = some (w32 (rowSb L g)) ∧
      t1.regs 2783 = some (w32 (bOff L g)) ∧
      ∀ r ∈ sc3f_k5, t1.regs r = t.regs r := by
  apply Exists.intro; constructor
  · sc3f_pcc [Paths4.path_entry_708, hpc, hf, hs, ha, h1062, h2535, b32]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun r hr => toRegsOver_of_fresh
      (List.all_eq_true.mp (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)⟩
    · sc3f_val [stg, warpW, b32]
    · sc3f_val [stg, warpW, b32]
    · sc3f_val [sbS, sel16, stg, warpW, sbW, b32, sc3f_u_beq_s, sc3f_tr16_8]
    · sc3f_val [sbSi, sbS, sel16, stg, warpW, sbW, b32, sc3f_u_beq_s, sc3f_tr16_8]
    · sc3f_val [sbSi, sbS, sel16, stg, warpW, sbW, b32, sc3f_u_beq_s, sc3f_tr16_8]
    · sc3f_val [bAddr0, swz, rowSb, bOff, tidW, stg, warpW, sbW, b32]
    · sc3f_val [tmS, tidW, stg, warpW, b32]
    · sc3f_val [ori, tmS, tidW, stg, warpW, b32]
    · sc3f_val [tidW]
    · sc3f_val [rowSb, tidW, sbW, b32]
    · sc3f_val [bOff, stg, warpW, b32]

private theorem sc3f_seg5b {L : Launch} {g : Nat} {t : TState} {rs bo : BitVec 64}
    (hpc : t.pc = 3308) (hf : t.fault = none) (hs : t.sub = 0) (ha : t.acc = [])
    (h2778 : t.regs 2778 = some (w32 rs)) (h2783 : t.regs 2783 = some (w32 bo)) :
    ∃ t1, execPath Assumptions.all L g ((Paths4.path_entry_708.drop 22).take 29) t = some t1 ∧
      t1.pc = 3337 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      t1.regs 2790 = some (w32 (add32 rs bo)) ∧
      (∀ i : Fin 7, t1.regs (2794 + 4 * i.val) =
        some (w32 (swz (addi (add32 rs bo) (bOffs.getD i.val 0))))) ∧
      ∀ r ∈ sc3f_k5 ++ sc3f_kA ++ [2775], t1.regs r = t.regs r := by
  apply Exists.intro; constructor
  · sc3f_pcc [Paths4.path_entry_708, hpc, hf, hs, ha, h2778, h2783]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, fun r hr => toRegsOver_of_fresh
      (List.all_eq_true.mp (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)⟩
    · sc3f_val []
    · intro i; fin_cases i <;> sc3f_val [swz, bOffs, shru]

private theorem sc3f_seg5c {p : Params} {L : Launch} {g : Nat} {t : TState} {c : ScanD}
    {base : BitVec 64}
    (hpc : t.pc = 3337) (hf : t.fault = none) (hs : t.sub = 0) (ha : t.acc = [])
    (h2790 : t.regs 2790 = some (w32 base)) (h2775 : t.regs 2775 = some (w32 (tidW L g)))
    (h7247 : t.regs 7247 = some (w32 (chosen c)))
    (h7502 : t.regs 7502 = some (b64 p.cuQBase)) :
    ∃ t1, execPath Assumptions.all L g (Paths4.path_entry_708.drop 51) t = some t1 ∧
      t1.pc = 3369 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ i : Fin 7, t1.regs (2822 + 4 * i.val) =
        some (w32 (swz (addi base (bOffs.getD (i.val + 7) 0))))) ∧
      t1.regs 482 = some (.pred (scmpi .ne .b (andi (tidW L g) 31) 0)) ∧
      t1.regs 7891 = some (wideS (chosen c)) ∧
      t1.regs 7892 = some (addrS p.cuQBase (chosen c)) ∧
      ∀ r ∈ sc3f_k5 ++ sc3f_kA ++ sc3f_kB, t1.regs r = t.regs r := by
  apply Exists.intro; constructor
  · sc3f_pcc [Paths4.path_entry_708, hpc, hf, hs, ha, h2790, h2775, h7247, h7502, b64]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, fun r hr => toRegsOver_of_fresh
      (List.all_eq_true.mp (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)⟩
    · intro i; fin_cases i <;> sc3f_val [swz, bOffs, shru]
    · sc3f_val [tidW]
    · sc3f_val [wideS]
    · sc3f_val [addrS, wideS, b64, Nat.reduceMul, sc3f_trunc64]

private theorem sc3f_app {L : Launch} {g : Nat} {p1 p2 : List (Nat × Instr)} {t t1 t2 : TState}
    (h1 : execPath Assumptions.all L g p1 t = some t1)
    (h2 : execPath Assumptions.all L g p2 t1 = some t2) :
    execPath Assumptions.all L g (p1 ++ p2) t = some t2 := by
  rw [PTX.V5.Cert.execPath_append, h1]; exact h2

private theorem sc3f_split3 (l : List (Nat × Instr)) (a b : Nat) :
    l = l.take a ++ ((l.drop a).take b ++ l.drop (a + b)) := by
  rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]

private theorem sc3f_stage {L : Launch} {g : Nat} {t : TState}
    (h481 : t.regs 481 = some (.pred (stg L g)))
    (h482 : t.regs 482 = some (.pred (scmpi .ne .b (andi (tidW L g) 31) 0)))
    (h2772 : t.regs 2772 = some (w32 (sel (stg L g) (i32 1) (i32 0))))
    (h2774 : t.regs 2774 = some (w32 (sbS L g))) (h2769 : t.regs 2769 = some (sbSi L g 80))
    (h2771 : t.regs 2771 = some (sbSi L g 320)) (h2784 : t.regs 2784 = some (w32 (bAddr0 L g)))
    (h2788 : t.regs 2788 = some (w32 (tmS L g)))
    (h2789 : t.regs 2789 = some (w32 (ori (tmS L g) 64)))
    (h5127 : t.regs 5127 = some (w32 (nbW L g)))
    (hb : ∀ i : Fin 14, t.regs (2794 + 4 * i.val) = some (w32 (bAddr L g (bOffs.getD i.val 0)))) :
    StageRegs L g t := by
  simp only [StageRegs, rS4_eq]
  exact ⟨h481, h482, h2772, h2774, h2769, h2771, h2784, h2788, h2789, h5127,
    fun i => by rw [rBiasAddr1_eq]; exact hb i⟩

/-- The tail from `3274` to `q0` (the chosen request is in the batch). -/
private theorem sc3f_tail_q0 {p : Params} {L : Launch} {g : Nat} {t3 : TState} {v : V}
    (hpc3 : t3.pc = 3274) (hf3 : t3.fault = none) (hs3 : t3.sub = 0) (ha3 : t3.acc = [])
    (hst : StartRegs p L g t3) (h1215 : t3.regs 1215 = some (w32 (laneW L g)))
    (h441 : t3.regs 441 = some (.pred (skipFirst p L g)))
    (h7247 : t3.regs 7247 = some (w32 (chosen v.sc)))
    (h7246 : t3.regs 7246 = some (w32 (rowOff p L g v.sc)))
    (h783 : t3.regs 783 = some (.pred true)) :
    Step.Lands (code p L g) (Paths4.path_entry_707 ++ Paths4.path_entry_708) (D.mk' .q0 v) t3 := by
  have h1062 : t3.regs 1062 = some (b32 (g % L.block / 32)) := by
    simpa only [rStart_eq] using hst.1
  have h2535 : t3.regs 2535 = some (b32 L.sharedBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.1
  have h7502 : t3.regs 7502 = some (b64 p.cuQBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.2.2.2.2.2.1
  obtain ⟨t4, hx4, hpc4, hf4, hs4, ha4, h5127, -, hfr4⟩ :=
    sc3f_seg4 true hpc3 hf3 hs3 ha3 h1062 h783
  simp only [↓reduceIte] at hpc4
  have k4 : ∀ r ∈ kStart ++ [1215, 441, 7247, 7246, 7502], t4.regs r = t3.regs r :=
    fun r hr => hfr4 r (sc3f_sub (by decide +kernel) r hr)
  obtain ⟨ta, hxa, hpca, hfa, hsa, haa, h481, h2772, h2774, h2769, h2771, h2784, h2788, h2789,
    h2775, h2778, h2783, hfra⟩ := sc3f_seg5a hpc4 hf4 hs4 ha4
      ((k4 1062 (by decide)).trans h1062) ((k4 2535 (by decide)).trans h2535)
  obtain ⟨tb, hxb, hpcb, hfb, hsb, hab, h2790, hb1, hfrb⟩ :=
    sc3f_seg5b hpca hfa hsa haa h2778 h2783
  obtain ⟨tc, hxc, hpcc, hfc, hsc, hac, hb2, h482, h7891, h7892, hfrc⟩ :=
    sc3f_seg5c (c := v.sc) (p := p) hpcb hfb hsb hab h2790 ((hfrb 2775 (by decide)).trans h2775)
      ((hfrb 7247 (by decide)).trans ((hfra 7247 (by decide)).trans
        ((k4 7247 (by decide)).trans h7247)))
      ((hfrb 7502 (by decide)).trans ((hfra 7502 (by decide)).trans
        ((k4 7502 (by decide)).trans h7502)))
  have kc : ∀ r ∈ kStart ++ [1215, 441, 7246], tc.regs r = t3.regs r := fun r hr =>
    (hfrc r (sc3f_sub (by decide +kernel) r hr)).trans
      ((hfrb r (sc3f_sub (by decide +kernel) r hr)).trans
      ((hfra r (sc3f_sub (by decide +kernel) r hr)).trans
        (k4 r (sc3f_sub (by decide +kernel) r hr))))
  have hx : execPath Assumptions.all L g (Paths4.path_entry_707 ++ Paths4.path_entry_708) t3 =
      some tc := by
    refine sc3f_app hx4 ?_
    rw [sc3f_split3 Paths4.path_entry_708 22 29]
    exact sc3f_app hxa (sc3f_app hxb hxc)
  refine ⟨tc, hx, ⟨hpcc, hfc, hsc, hac, startRegs_frame hst fun r hr => kc r
    (by simp [hr]), ?_⟩, inv_mk (s := .q0) _ rfl⟩
  have hA : ∀ r ∈ sc3f_kA, tc.regs r = ta.regs r := fun r hr =>
    (hfrc r (sc3f_sub (by decide +kernel) r hr)).trans (hfrb r (sc3f_sub (by decide +kernel) r hr))
  simp only [SiteRegs, rS4_eq, rS4b_eq]
  refine ⟨(kc 1215 (by decide)).trans h1215, (kc 441 (by decide)).trans h441, ?_,
    (kc 7246 (by decide)).trans h7246, h7891, h7892, fun h => absurd rfl h, fun h => by cases h⟩
  refine sc3f_stage ((hA 481 (by decide)).trans h481) h482 ((hA 2772 (by decide)).trans h2772)
    ((hA 2774 (by decide)).trans h2774) ((hA 2769 (by decide)).trans h2769)
    ((hA 2771 (by decide)).trans h2771) ((hA 2784 (by decide)).trans h2784)
    ((hA 2788 (by decide)).trans h2788) ((hA 2789 (by decide)).trans h2789)
    ((hfrc 5127 (by decide)).trans ((hfrb 5127 (by decide)).trans
      ((hfra 5127 (by decide)).trans h5127))) ?_
  intro i
  fin_cases i
  · exact (hfrc 2794 (by decide)).trans (hb1 0)
  · exact (hfrc 2798 (by decide)).trans (hb1 1)
  · exact (hfrc 2802 (by decide)).trans (hb1 2)
  · exact (hfrc 2806 (by decide)).trans (hb1 3)
  · exact (hfrc 2810 (by decide)).trans (hb1 4)
  · exact (hfrc 2814 (by decide)).trans (hb1 5)
  · exact (hfrc 2818 (by decide)).trans (hb1 6)
  · exact hb2 0
  · exact hb2 1
  · exact hb2 2
  · exact hb2 3
  · exact hb2 4
  · exact hb2 5
  · exact hb2 6

/-- The tail from `3274` to `wend false` (the chosen request is past the batch). -/
private theorem sc3f_tail_wend {p : Params} {L : Launch} {g : Nat} {t3 : TState} {v : V}
    (hpc3 : t3.pc = 3274) (hf3 : t3.fault = none) (hs3 : t3.sub = 0) (ha3 : t3.acc = [])
    (hst : StartRegs p L g t3) (h783 : t3.regs 783 = some (.pred false)) :
    Step.Lands (code p L g) (Paths4.path_entry_707 ++ Paths5.path_entry_849)
      (D.mk' (.wend false) { v with ppar := i32 1 }) t3 := by
  have h1062 : t3.regs 1062 = some (b32 (g % L.block / 32)) := by
    simpa only [rStart_eq] using hst.1
  have h2535 : t3.regs 2535 = some (b32 L.sharedBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.1
  obtain ⟨t4, hx4, hpc4, hf4, hs4, ha4, -, h7258, hfr4⟩ :=
    sc3f_seg4 false hpc3 hf3 hs3 ha3 h1062 h783
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc4
  obtain ⟨t5, hx5, hpc5, hf5, hs5, ha5, h5864, hfr5⟩ := sc3f_seg5F hpc4 hf4 hs4 ha4
    ((hfr4 1062 (by decide)).trans h1062) ((hfr4 2535 (by decide)).trans h2535)
  refine ⟨t5, sc3f_app hx4 hx5, ⟨hpc5, hf5, hs5, ha5, startRegs_frame hst fun r hr =>
    (hfr5 r (sc3f_sub (by decide +kernel) r hr)).trans
      (hfr4 r (sc3f_sub (by decide +kernel) r hr)), ?_⟩,
    inv_mk (s := .wend false) _ rfl⟩
  exact sc3f_regs_wend ((hfr5 7258 (by decide)).trans h7258) h5864

private theorem sc3f_dead_div {p : Params} {L : Launch} {g pc dd ra rb : Nat} {d0 : D}
    {e : Event} {u t1 : TState} {path : List (Nat × Instr)} {va vb : BitVec 64} {f : Fault}
    (hn : (code p L g).next d0 e = none) (ht : checkCodeTable kernel path)
    (hx : execPath Assumptions.all L g path u = some t1)
    (hcode : kernel.code[pc]? =
      some ⟨none, .int ⟨.div, .int .s 32, false, [some dd], [.reg ra, .reg rb]⟩⟩)
    (hpc : t1.pc = pc) (hflt : t1.fault = none) (hns : pc ∉ Assumptions.swExp2Sites)
    (ha : readBits L g t1 32 (.reg ra) = .ok va) (hb : readBits L g t1 32 (.reg rb) = .ok vb)
    (hd : intDiv .s 32 va vb = .error f) : PostL (code p L g) d0 e u := by
  refine PostL.dead hn ⟨t1, f, run_rtg (runPath_generic ht hx), ?_⟩
  apply out_of_execInstrOutcome_ub hcode hpc
  simp only [execInstrOutcome, hflt, guardHolds, pure, Except.pure]
  have hloc :
      (Op.int ⟨.div, .int .s 32, false, [some dd], [.reg ra, .reg rb]⟩).isLocal = true := rfl
  simp only [hloc, ↓reduceIte]
  rw [execLocalA_core (by rw [hpc]; exact hns) rfl]
  simp [execLocal, Op.rule, IntInstr.rule, execInt, intResult, DType.intLanes?, DType.width,
    ha, hb, hd, bind, Except.bind]

theorem stepAt_tiles_false {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.tiles false) v) := by
  refine stepAtL_of_post Shard4.code_shfl_321 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain ⟨h1215, h441, h7140, -, -, -, h1221, -, h7247, h7245, h7150, h7157⟩ := hsr
  simp only [rS4_eq, rBatch0_eq] at h1215 h441 h7140 h1221 h7247 h7245 h7150 h7157
  have h1072 : t.regs 1072 = some (w32 (ctaW L g)) := by
    simpa only [rStart_eq] using hst.2.2.1
  obtain ⟨_, _, _, _, rv, _, rfl, rfl⟩ := fires_shfl_cont hf
  cases rv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hpc0 : (PTX.next (setReg t 2730 (.bits 32 x))).pc = 3232 := by
        simp [PTX.next, setReg, hpc, Site.pc]
      have hf0 : (PTX.next (setReg t 2730 (.bits 32 x))).fault = none := hflt
      have hs0 : (PTX.next (setReg t 2730 (.bits 32 x))).sub = 0 := hsub
      have ha0 : (PTX.next (setReg t 2730 (.bits 32 x))).acc = [] := hacc
      have h2730 : (PTX.next (setReg t 2730 (.bits 32 x))).regs 2730 = some (w32 x) := by
        simp [PTX.next, setReg]
      have hfr0 : ∀ r ∈ kStart ++ [1215, 441, 7140, 7247, 7150, 1221, 7245, 7157],
          (PTX.next (setReg t 2730 (.bits 32 x))).regs r = t.regs r :=
        fun r hr => sc3f_setReg_ne (by rintro rfl; exact absurd hr (by decide))
      have hst0 := startRegs_frame hst fun r hr => hfr0 r (by simp [hr])
      generalize PTX.next (setReg t 2730 (.bits 32 x)) = t0 at *
      obtain ⟨t1, hx1, hpc1, hf1, hs1, ha1, hn1, h55, hd1r, hfr1⟩ :=
        sc3f_seg1 (c := { v.sc with nt := x }) (p := p) hpc0 hf0 hs0 ha0 h2730
          ((hfr0 1221 (by decide)).trans h1221) ((hfr0 7245 (by decide)).trans h7245)
          ((hfr0 1072 (by decide)).trans h1072) ((hfr0 7157 (by decide)).trans h7157)
          ((hfr0 7140 (by decide)).trans h7140)
      by_cases hd1 : divOk (coords p L g { v.sc with nt := x }).n1
          (coords p L g { v.sc with nt := x }).d1 = true
      · obtain ⟨q1, hq1, hqb1⟩ := sc3f_divOk_true hd1
        obtain ⟨t2, hx2, hpc2, hf2, hs2, ha2, hn2, hd2r, hfr2⟩ :=
          sc3f_seg2 hpc1 hf1 hs1 ha1 hn1 h55 hd1r
            ((hfr1 7140 (by decide)).trans ((hfr0 7140 (by decide)).trans h7140)) hq1 hqb1
        by_cases hd2 : divOk (coords p L g { v.sc with nt := x }).n2
            (coords p L g { v.sc with nt := x }).d2 = true
        · obtain ⟨q2, hq2, hqb2⟩ := sc3f_divOk_true hd2
          obtain ⟨t3, hx3, hpc3, hf3, hs3, ha3, h7246, h783, hfr3⟩ :=
            sc3f_seg3 (c := { v.sc with nt := x }) hpc2 hf2 hs2 ha2
              ((hfr2 2730 (by decide)).trans ((hfr1 2730 (by decide)).trans h2730)) hn2 hd2r
              ((hfr2 7247 (by decide)).trans ((hfr1 7247 (by decide)).trans
                ((hfr0 7247 (by decide)).trans h7247)))
              ((hfr2 7150 (by decide)).trans ((hfr1 7150 (by decide)).trans
                ((hfr0 7150 (by decide)).trans h7150))) hq2 hqb2
          have k3 : ∀ r ∈ sc3f_k1, t3.regs r = t0.regs r := fun r hr =>
            (hfr3 r hr).trans ((hfr2 r hr).trans (hfr1 r hr))
          have hx706 : execPath Assumptions.all L g Paths4.path_entry_706 t0 = some t3 := by
            rw [sc3f_split3 Paths4.path_entry_706 17 15]
            exact sc3f_app hx1 (sc3f_app hx2 hx3)
          have hst3 := startRegs_frame hst0 fun r hr => k3 r (by simp [sc3f_k1, hr])
          by_cases hlt : scmp .lt .s (chosen v.sc) (paramW p.batch) = true
          · refine PostL.lands (d' := D.mk' .q0 { v with sc := { v.sc with nt := x } })
              (path := Paths4.path_entry_706 ++ (Paths4.path_entry_707 ++ Paths4.path_entry_708))
              (by simp [code, succ, afterTiles, hd1, hd2, hlt, D.ite])
              (Step.checkCodeTable_append Paths4.path_entry_706_ok
                (Step.checkCodeTable_append Paths4.path_entry_707_ok Paths4.path_entry_708_ok)) ?_
            obtain ⟨t', hx', hat', hi'⟩ :=
              sc3f_tail_q0 (v := { v with sc := { v.sc with nt := x } })
              hpc3 hf3 hs3 ha3 hst3
              ((k3 1215 (by decide)).trans ((hfr0 1215 (by decide)).trans h1215))
              ((k3 441 (by decide)).trans ((hfr0 441 (by decide)).trans h441))
              ((k3 7247 (by decide)).trans ((hfr0 7247 (by decide)).trans h7247)) h7246
              (by rw [h783, hlt])
            exact ⟨t', sc3f_app hx706 hx', hat', hi'⟩
          · have hlt' : scmp .lt .s (chosen v.sc) (paramW p.batch) = false := by
              simpa using hlt
            refine PostL.lands
              (d' := D.mk' (.wend false) { v with sc := { v.sc with nt := x }, ppar := i32 1 })
              (path := Paths4.path_entry_706 ++ (Paths4.path_entry_707 ++ Paths5.path_entry_849))
              (by simp [code, succ, afterTiles, hd1, hd2, hlt', D.ite])
              (Step.checkCodeTable_append Paths4.path_entry_706_ok
                (Step.checkCodeTable_append Paths4.path_entry_707_ok Paths5.path_entry_849_ok)) ?_
            obtain ⟨t', hx', hat', hi'⟩ :=
              sc3f_tail_wend (v := { v with sc := { v.sc with nt := x } })
                hpc3 hf3 hs3 ha3 hst3 (by rw [h783, hlt'])
            exact ⟨t', sc3f_app hx706 hx', hat', hi'⟩
        · have hd2' : divOk (coords p L g { v.sc with nt := x }).n2
              (coords p L g { v.sc with nt := x }).d2 = false := by simpa using hd2
          obtain ⟨f, hdivErr⟩ := sc3f_divOk_false hd2'
          have hx12 :
              execPath Assumptions.all L g (Paths4.path_entry_706.take 32) t0 = some t2 := by
            rw [show Paths4.path_entry_706.take 32 =
                Paths4.path_entry_706.take 17 ++ (Paths4.path_entry_706.drop 17).take 15 by
              rw [show (32 : Nat) = 17 + 15 from rfl, List.take_add]]
            exact sc3f_app hx1 hx2
          exact sc3f_dead_div (by simp [code, succ, afterTiles, hd1, hd2'])
            (sc3f_take_ok Paths4.path_entry_706_ok) hx12
            (sc3f_code_get Paths4.path_entry_706_ok (i := 32) (by decide)) hpc2 hf2 (by decide)
            (by simp [readBits, readReg, hn2, w32, r32, bind, Except.bind, pure, Except.pure])
            (by simp [readBits, readReg, hd2r, w32, r32, bind, Except.bind, pure, Except.pure])
            hdivErr
      · have hd1' : divOk (coords p L g { v.sc with nt := x }).n1
            (coords p L g { v.sc with nt := x }).d1 = false := by simpa using hd1
        obtain ⟨f, hdivErr⟩ := sc3f_divOk_false hd1'
        exact sc3f_dead_div (by simp [code, succ, afterTiles, hd1'])
          (sc3f_take_ok Paths4.path_entry_706_ok) hx1
          (sc3f_code_get Paths4.path_entry_706_ok (i := 17) (by decide)) hpc1 hf1 (by decide)
          (by simp [readBits, readReg, hn1, w32, r32, bind, Except.bind, pure, Except.pure])
          (by simp [readBits, readReg, hd1r, w32, r32, bind, Except.bind, pure, Except.pure])
          hdivErr
    · exact PostL.stop (by simp [code, succ, hbw])
  | _ => exact PostL.stop (by simp [code, succ])



/-! ### Named-barrier arrivals -/

local macro "pcc_sm_step" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    first
    | pcc_unroll_step [$ts,*]
    | (apply PTX.V5.Cert.execPath_step
       (on_goal 1 => first
         | rfl
         | (simp only [PTX.next, PTX.skip, PTX.setReg, $ts,*]; try rfl)
         | omega)
       (on_goal 1 =>
         apply execInstr_selp_bits rfl
         · pcc_read_eval [$ts,*]
         · simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Core.b32, PTX.V5.Core.b64,
             PTX.V5.Tactics.reduceToRegs, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Tactics.reduceToRegsSym, PTX.V5.Tactics.reduceToRegsOverSym,
             bind, Except.bind, pure, Except.pure, Function.update, $ts,*]; rfl
         · simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Core.b32, PTX.V5.Core.b64,
             PTX.V5.Tactics.reduceToRegs, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Tactics.reduceToRegsSym, PTX.V5.Tactics.reduceToRegsOverSym,
             bind, Except.bind, pure, Except.pure, Function.update, $ts,*]; rfl
         · rfl
         · rfl))))

local macro "pcc_sm" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try dsimp only at *
    try rw [execPath_core_eq (by decide +kernel)]
    try (conv_lhs => arg 4; simp only [List.drop, List.take, List.append, $ts,*])
    try (conv_lhs => arg 5; simp only [PTX.next, setReg, mbarStateDest, Site.pc, Rd.pc,
      Fin.val_zero, Fin.val_one, Fin.val_two, Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd])
    try rw [PTX.V5.Cert.init_tstate_toRegs]
    try pcc_over_init
    (repeat pcc_sm_step [PTX.next, setReg, w32, Function.update, $ts,*])
    try rfl))

/-- Evaluate a chain of register updates at a register (literal or `base + 4 * i`). -/
local macro "fd2_upd" : tactic =>
  `(tactic| simp (disch := omega) only [Function.update_of_ne, Function.update_self])

/-- Frame a keep-list through a chain of updates on top of an existing frame `h`. -/
local macro "fd2_keep_from " h:term : tactic =>
  `(tactic| ((repeat (apply fd2_keep (by decide))); exact $h))

private theorem fd2_skAF1 :
    checkCtlSkip Shard4.shardCode Shard4.basePc 4398 4510 kFirstAll = true := by decide +kernel
private theorem fd2_skAF2 :
    checkCtlSkip Shard4.shardCode Shard4.basePc 4510 4620 kFirstAll = true := by decide +kernel
private theorem fd2_skAF3 :
    checkCtlSkip Shard4.shardCode Shard4.basePc 4620 4730 kFirstAll = true := by decide +kernel
private theorem fd2_skAF4 :
    checkCtlSkip Shard4.shardCode Shard4.basePc 4730 4826 kFirstAll = true := by decide +kernel

private theorem fd2_narr_first {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.narr .first) v) := by
  refine stepAt_of_tau Shard4.code_bar_5 rfl rfl fun {t e u} hat _ hf => ?_
  obtain rfl := fires_barArrive_cont hf
  refine stepTo rfl ?_
  have hsr := hat.2.2.2.2.2
  refine ctlSkip_good Shard4.shardCode_ok (lo := 4398) (hi := 4510) (keep := kFirstAll)
    (by decide) fd2_skAF1 (by simp [PTX.next, hat.1]; decide) hat.2.1 hat.2.2.1 hat.2.2.2.1
    fun ta hpca hfa hsa haa hrega => ?_
  refine ctlSkip_good Shard4.shardCode_ok (lo := 4510) (hi := 4620) (keep := kFirstAll)
    (by decide) fd2_skAF2 hpca hfa hsa haa fun tb hpcb hfb hsb hab hregb => ?_
  refine ctlSkip_good Shard4.shardCode_ok (lo := 4620) (hi := 4730) (keep := kFirstAll)
    (by decide) fd2_skAF3 hpcb hfb hsb hab fun tc hpcc hfc hsc hac hregc => ?_
  refine ctlSkip_good Shard4.shardCode_ok (lo := 4730) (hi := 4826) (keep := kFirstAll)
    (by decide) fd2_skAF4 hpcc hfc hsc hac fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
  have hkeep : ∀ r ∈ kFirstAll, t1.regs r = t.regs r := fun r hr =>
    (hreg1 r hr).trans ((hregc r hr).trans ((hregb r hr).trans (hrega r hr)))
  refine ⟨t1, .refl, .inl ⟨⟨hpc1, hf1, hs1, ha1,
    startRegs_frame hat.2.2.2.2.1 (fun r hr => hkeep r (by simp [kFirstAll, hr])),
    by rw [rS4_eq.1]
       exact (hkeep 1215 (by simp [kFirstAll])).trans (by simpa [rS4_eq] using hsr.1),
    by rw [rS4_eq.2.1]
       exact (hkeep 441 (by simp [kFirstAll])).trans (by simpa [rS4_eq] using hsr.2.1),
    stageRegs_frame hsr.2.2.1 (fun r hr => hkeep r (by simp [kFirstAll, hr])),
    tileRegs_frame hsr.2.2.2.1 (by dsimp only [D.mk']; decide)
      (fun r hr => hkeep r (by simp [kFirstAll, hr])),
    p1Regs_frame hsr.2.2.2.2 (by dsimp only [D.mk']; decide)
      (fun r hr => hkeep r (by simp [kFirstAll, hr]))⟩,
    .inl ⟨rfl, rfl, rfl⟩⟩⟩


private theorem fd2_skN1 :
    checkCtlSkip Shard5.shardCode Shard5.basePc 5684 5815 kBiasAll = true := by decide +kernel
private theorem fd2_skN2 :
    checkCtlSkip Shard5.shardCode Shard5.basePc 5816 5976 kBiasAll = true := by decide +kernel
private theorem fd2_skN3 :
    checkCtlSkip Shard5.shardCode Shard5.basePc 5977 6299 kBiasAll = true := by decide +kernel
private theorem fd2_skN4 :
    checkCtlSkip Shard5.shardCode Shard5.basePc 6308 6508 kBiasAll = true := by decide +kernel

private theorem fd2_narrB_merge {p : Params} {L : Launch} {g : Nat} {v : V} {t t2 : TState}
    (hst : StartRegs p L g t)
    (h1215 : t.regs (dstAt 3104) = some (w32 (laneW L g)))
    (h441 : t.regs (dstAt 3117) = some (.pred (skipFirst p L g)))
    (h5127 : t.regs (dstAt 3282) = some (w32 (nbW L g)))
    (h1226 : t.regs (dstAt 3398) = some (w32 (r166 p L g v)))
    (h1229 : t.regs (dstAt 3423) = some (w32 (r169 p L g v)))
    (hb : BiasRegs p L g v 5683 t)
    (hpc : t2.pc = 6299) (hf : t2.fault = none) (hs : t2.sub = 0) (ha : t2.acc = [])
    (hk : ∀ r ∈ kBiasAll, t2.regs r = t.regs r) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t2 t' ∧
      GoodF (code p L g) (D.mk' (.pst .bias 0) v) t' := by
  have h637 : t2.regs 637 = some (.pred (stg L g)) := by
    have := (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)).1
    simp only [rS5_eq] at this
    exact (hk 637 (by decide)).trans this
  cases t2 with | mk pc2 regs2 cf2 sub2 acc2 fault2 =>
  dsimp only at hpc hf hs ha h637; subst hpc hf hs ha
  refine run_then (checkCodeTable_drop_take 0 9 Paths5.path_entry_787_ok)
    (by pcc_sm [Paths5.path_entry_787, h637]) ?_
  refine ctlSkip_good Shard5.shardCode_ok (lo := 6308) (hi := 6508) (keep := kBiasAll)
    (by decide) fd2_skN4 rfl rfl rfl rfl fun t3 hpc3 hf3 hs3 ha3 hreg3 => ?_
  have hK : ∀ r ∈ fd2_kB, t3.regs r = t.regs r :=
    fd2_trans hreg3 (by fd2_keep_from (fd2_monoF hk))
  have hold : ∀ r ∈ [634, 637, 4571], t3.regs r = t.regs r :=
    fd2_trans hreg3 (by fd2_keep_from (fd2_monoF hk))
  refine ⟨t3, .refl, .inl ⟨⟨hpc3, hf3, hs3, ha3, startRegs_frame hst (fd2_monoF hK), ?_, ?_,
    ?_, ?_, ?_, ?_⟩, .inl ⟨rfl, rfl, rfl⟩⟩⟩
  · simp only [rS4_eq] at h1215 ⊢; exact (hK 1215 (by decide)).trans h1215
  · simp only [rS4_eq] at h441 ⊢; exact (hK 441 (by decide)).trans h441
  · simp only [rS4_eq] at h5127 ⊢; exact (hK 5127 (by decide)).trans h5127
  · simp only [rS4b_eq] at h1226 ⊢; exact (hK 1226 (by decide)).trans h1226
  · simp only [rS4b_eq] at h1229 ⊢; exact (hK 1229 (by decide)).trans h1229
  · refine fd2_bias hb (fd2_monoF hK) (fun i => hK _ (by
        simp only [fd2_kB, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inr ⟨i.val, i.isLt, rfl⟩))
      (fun _ ho => (hK 3965 (by decide)).trans (ho (by decide)))
      (fun _ ho => (hK 4170 (by decide)).trans (ho (by decide)))
      (fun _ ho => (hK 4235 (by decide)).trans (ho (by decide)))
      (fun h _ => absurd h (by simp [Site.pc, Rd.pc]))
      (fun _ ho => (hold 634 (by decide)).trans (ho (by decide)))
      (fun _ ho => ⟨(hold 637 (by decide)).trans (ho (by decide)).1,
        (hold 4571 (by decide)).trans (ho (by decide)).2⟩)
      (fun _ _ => ⟨?_, ?_, ?_, ?_⟩)
      (fun h _ => absurd h (by simp [Site.pc, Rd.pc]))
      (fun h _ => absurd h (by simp [Site.pc, Rd.pc]))
      (fun h _ => absurd h (by simp [Site.pc, Rd.pc]))
    all_goals
      refine (hreg3 _ (by decide)).trans ?_
      fd2_upd
      simp [ori, tmS, stg, or32, andi, shl, sel, scmpi, compare, tidW, w32, r32, i32, truncBits]

private theorem fd2_narr_bias {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.narr .bias) v) := by
  refine stepAt_of_tau Shard5.code_bar_8 rfl rfl fun {t e u} hat _ hf => ?_
  obtain rfl := fires_barArrive_cont hf
  refine stepTo (d' := D.mk' (.pst .bias 0) v) rfl ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, h5127, h1226, h1229, hb⟩ := hat
  refine ctlSkip_good Shard5.shardCode_ok (lo := 5684) (hi := 5815) (keep := kBiasAll)
    (by decide) fd2_skN1 (by simp only [PTX.next]; rw [hpc]; rfl) hf0 hs ha
    fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
  have h634 : t1.regs 634 = some (.pred (scmp .lt .u v.bt (r301 p L g v))) := by
    have := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by simp [Site.pc, Rd.pc])
    simp only [rS5_eq] at this
    exact (hreg1 634 (by decide)).trans this
  cases t1 with | mk pc1 regs1 cf1 sub1 acc1 fault1 =>
  dsimp only at hpc1 hf1 hs1 ha1 h634; subst hpc1 hf1 hs1 ha1
  cases hc : scmp .lt .u v.bt (r301 p L g v)
  · rw [hc] at h634
    refine run_then (checkCodeTable_drop_take 131 1 Paths5.path_entry_784_ok)
      (by pcc_sm [Paths5.path_entry_784, h634]) ?_
    refine ctlSkip_good Shard5.shardCode_ok (lo := 5816) (hi := 5976) (keep := kBiasAll)
      (by decide) fd2_skN2 rfl rfl rfl rfl fun t2 hpc2 hf2 hs2 ha2 hreg2 => ?_
    cases t2 with | mk pc2 regs2 cf2 sub2 acc2 fault2 =>
    dsimp only at hpc2 hf2 hs2 ha2; subst hpc2 hf2 hs2 ha2
    refine run_then (checkCodeTable_drop_take 160 1 Paths5.path_entry_785_ok)
      (by pcc_sm [Paths5.path_entry_785]) ?_
    exact fd2_narrB_merge hst h1215 h441 h5127 h1226 h1229 hb rfl rfl rfl rfl fun r hr =>
      (hreg2 r hr).trans (hreg1 r hr)
  · rw [hc] at h634
    refine run_then (checkCodeTable_drop_take 131 1 Paths5.path_entry_784_ok)
      (by pcc_sm [Paths5.path_entry_784, h634]) ?_
    refine ctlSkip_good Shard5.shardCode_ok (lo := 5977) (hi := 6299) (keep := kBiasAll)
      (by decide) fd2_skN3 rfl rfl rfl rfl fun t2 hpc2 hf2 hs2 ha2 hreg2 =>
        fd2_narrB_merge hst h1215 h441 h5127 h1226 h1229 hb hpc2 hf2 hs2 ha2 fun r hr =>
          (hreg2 r hr).trans (hreg1 r hr)

private theorem fd2_skP1 :
    checkCtlSkip Shard5.shardCode Shard5.basePc 6892 7020 kPlainAll = true := by decide +kernel
private theorem fd2_skP2 :
    checkCtlSkip Shard5.shardCode Shard5.basePc 7020 7150 kPlainAll = true := by decide +kernel
private theorem fd2_skP3 :
    checkCtlSkip Shard5.shardCode Shard5.basePc 7150 7280 kPlainAll = true := by decide +kernel
private theorem fd2_skP4 :
    checkCtlSkip Shard5.shardCode Shard5.basePc 7280 7416 kPlainAll = true := by decide +kernel

private theorem fd2_narr_plain {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.narr .plain) v) := by
  refine stepAt_of_tau Shard5.code_bar_10 rfl rfl fun {t e u} hat _ hf => ?_
  obtain rfl := fires_barArrive_cont hf
  refine stepTo rfl ?_
  have hsr := hat.2.2.2.2.2
  refine ctlSkip_good Shard5.shardCode_ok (lo := 6892) (hi := 7020) (keep := kPlainAll)
    (by decide) fd2_skP1 (by simp [PTX.next, hat.1]; decide) hat.2.1 hat.2.2.1 hat.2.2.2.1
    fun ta hpca hfa hsa haa hrega => ?_
  refine ctlSkip_good Shard5.shardCode_ok (lo := 7020) (hi := 7150) (keep := kPlainAll)
    (by decide) fd2_skP2 hpca hfa hsa haa fun tb hpcb hfb hsb hab hregb => ?_
  refine ctlSkip_good Shard5.shardCode_ok (lo := 7150) (hi := 7280) (keep := kPlainAll)
    (by decide) fd2_skP3 hpcb hfb hsb hab fun tc hpcc hfc hsc hac hregc => ?_
  refine ctlSkip_good Shard5.shardCode_ok (lo := 7280) (hi := 7416) (keep := kPlainAll)
    (by decide) fd2_skP4 hpcc hfc hsc hac fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
  have hkeep : ∀ r ∈ kPlainAll, t1.regs r = t.regs r := fun r hr =>
    (hreg1 r hr).trans ((hregc r hr).trans ((hregb r hr).trans (hrega r hr)))
  refine ⟨t1, .refl, .inl ⟨⟨hpc1, hf1, hs1, ha1,
    startRegs_frame hat.2.2.2.2.1 (fun r hr => hkeep r (by simp [kPlainAll, hr])),
    by rw [rS4_eq.1]
       exact (hkeep 1215 (by simp [kPlainAll])).trans (by simpa [rS4_eq] using hsr.1),
    by rw [rS4_eq.2.1]
       exact (hkeep 441 (by simp [kPlainAll])).trans (by simpa [rS4_eq] using hsr.2.1),
    by rw [rS4_eq.2.2.2.2.2.2.2.2.2.2.2.2.1]
       exact (hkeep 5127 (by simp [kPlainAll])).trans (by simpa [rS4_eq] using hsr.2.2.1),
    plainRegs_frame hsr.2.2.2 (by dsimp only [D.mk']; decide)
      (fun r hr => hkeep r (by simp [kPlainAll, hr]))⟩,
    .inl ⟨rfl, rfl, rfl⟩⟩⟩


theorem stepAt_narr {p : Params} {L : Launch} {g : Nat} (r : Rd) (v : V) :
    StepAtL (code p L g) (D.mk' (.narr r) v) := by
  cases r
  · exact fd2_narr_first v
  · exact fd2_narr_bias v
  · exact fd2_narr_plain v

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Control

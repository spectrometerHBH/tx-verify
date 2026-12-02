-- SPDX-License-Identifier: Apache-2.0
module
import Tactics.KernelRfl
public import Kernels.Fp16Gemm8192.Proof.Ref.Prologue
import Kernels.Fp16Gemm8192.Proof.Ref.ClcExitV5
import Kernels.Fp16Gemm8192.Proof.Support
import Kernels.Fp16Gemm8192.Proof.Cert.Shard0
import Kernels.Fp16Gemm8192.Proof.Cert.Paths0
import Kernels.Fp16Gemm8192.Proof.Cert.Paths1
import Kernels.Fp16Gemm8192.Proof.Cert.Paths2
import Kernels.Fp16Gemm8192.Proof.Cert.Paths3
import Kernels.Fp16Gemm8192.Proof.Cert.Paths4
import Kernels.Fp16Gemm8192.Proof.Cert.Regs
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tma
import Lemmas.V5.SiteStep.Tc
import Tactics.PccClose
import Mathlib.Tactic.FinCases

public section
namespace PTX.Kernels.Fp16Gemm8192.Proof.Prologue
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open Cert Cert.Paths0
noncomputable section
set_option maxRecDepth 4096
private def initInstr (i : Fin 18) : Instr :=
  (Shard0.shardCode[Ref.refPcs.proPc (.init i) - Shard0.basePc]?).getD Shard0.instr_mbarInit_0
private theorem initInstr_code (i : Fin 18) :
    kernel.code[Ref.refPcs.proPc (.init i)]? = some (initInstr i) := by
  exact shard_code_fin Shard0.shardCode_ok (pc := fun j => Ref.refPcs.proPc (.init j))
    (ins := initInstr) (by kernel_rfl) i
private theorem initInstr_shape (i : Fin 18) :
    ∃ r n, initInstr i = ⟨none, .mbarInit r 0 (.reg n)⟩ := by
  have rows : (List.finRange 18).all (fun j =>
      match initInstr j with
      | ⟨none, .mbarInit _ 0 (.reg _)⟩ => true
      | _ => false) = true := by decide +kernel
  have h := fin_all_of_check rows i
  split at h
  · exact ⟨_, _, by assumption⟩
  · contradiction
theorem code_init (i : Fin 18) :
    kernel.code[Ref.refPcs.proPc (.init i)]? =
      some (Instr.mk none (.mbarInit (regInitAddr i) 0 (.reg (regInitCnt i)))) := by
  obtain ⟨r, n, hir⟩ := initInstr_shape i
  have hc := hir ▸ initInstr_code i
  simp only [regInitAddr, regInitCnt, mbarInitAddrAt, mbarInitCntAt,
    show Decoded.kernel = kernel from rfl, hc]
private theorem initOffCount_all : checkAll (fun k : Fin 18 => k) (fun k =>
    decide (initOff k ≤ 168 ∧ initOff k % 8 = 0 ∧ 0 < initCount k ∧ initCount k < 2 ^ 20)) =
    true := by decide +kernel
private theorem tid_range {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    (hp : Pre P L mem0) : g % L.block < 384 := by rw [hp.block]; omega
theorem start_atD {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0) :
    ∃ t, Relation.ReflTransGen (Tau kernel Prod L g) {} t ∧
      AtD L g ⟨.shfl, 0⟩ t ∧ Inv ⟨.shfl, 0⟩ := by
  have hx := tid_range (g := g) hpre
  have hdim := hpre.oneDimLaunch.1
  apply ClcExitV5.run_lands Paths0.path_entry_to_shfl_0_ok
  dsimp only [Paths0.path_entry_to_shfl_0, Paths0.path_entry_0]
  apply Exists.intro
  constructor
  · pcc_unroll_run [ClcExitV5.local_core, pcc_arith, hdim, Dim3.get]
  · constructor
    · unfold AtD
      and_intros
      all_goals first
        | rfl
        | (pcc_read_eval [Function.update]; pcc_norm [b32, DType.width, hdim,
             Nat.shiftRight_eq_div_pow, Launch.oneDim_tidOf, Dim3.get, ge_iff_le, ite_false])
    · exact ⟨by decide⟩
local notation "CodeAt" => fun s ins => kernel.code[Ref.refPcs.proPc s]? = some ins
local notation "FiresAt" => fun L g s t (ins : Instr) e o =>
  Fires (Ref.refPcs.proPc s) (eventTmpl Prod L g t (Instr.op ins)) e o

section Events
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
variable {ins : Instr} {e : Event} {o : Option TState}
theorem allocWrite_no_wr {L : Launch} {g : Nat} {p : D} {t : TState}
    {a : Acc} {bs : List Byte} {u : TState}
    (hs : p.site = .allocWrite) (hat : AtD L g p t) :
    out kernel Prod L g t ≠ .ev (.write a bs u) := by
  intro hout
  have hpc : t.pc = Shard0.pc_tc_0 := by rw [hat.1, hs]; rfl
  have hsub : t.sub ≠ 0 := by simp [hat.2.1, sub, hs]
  rw [PTX.V5.Core.out_event hat.2.2.2.1 (by rw [hpc]; exact Shard0.code_tc_0) rfl rfl] at hout
  have htmpl : (∃ f, eventTmpl Prod L g t Shard0.instr_tc_0.op = .ub f) ∨
      ∃ dst u', eventTmpl Prod L g t Shard0.instr_tc_0.op = .tcAllocStore dst u' := by
    simp only [Shard0.instr_tc_0, eventTmpl, tcTmpl, hsub, ↓reduceIte, ofExec, bind, Except.bind,
      pure, Except.pure]
    split_ifs
    · cases effAddr L g t .shared 90 0 with
      | error _ => exact .inl ⟨_, rfl⟩
      | ok dst =>
        cases readBits L g t 32 (.reg 91) with
        | error _ => exact .inl ⟨_, rfl⟩
        | ok n =>
          by_cases h1 : dst.addr % 4 = 0
          · by_cases h2 : Tmem.validColumns n.toNat = true
            · exact .inr ⟨dst, { t with pc := t.pc + 1, sub := 0 }, by simp [h1, h2]⟩
            · exact .inl ⟨.badValue, by simp [h1, h2, throw]; rfl⟩
          · exact .inl ⟨.misaligned, by simp [h1, throw]; rfl⟩
    · exact .inl ⟨_, rfl⟩
  rcases htmpl with ⟨f, hf⟩ | ⟨dst, u', hf⟩ <;> rw [hf] at hout <;> cases hout
theorem event_shfl (hpre : Pre P L mem0) (hs : d.site = .shfl) (hat : AtD L g d t)
    (hc : CodeAt d.site ins) (hf : FiresAt L g d.site t ins e o) :
    ∃ recv ok,
      e = ⟨Ref.refPcs.proPc .shfl, .shfl .idx (b32 (g % L.block / 32)) 0 31 recv ok⟩ ∧
      o = some (PTX.next (setReg (setReg t regWarp recv) regShflPred (.pred ok))) := by
  obtain ⟨s, w⟩ := d; simp only at hs hat hc hf; subst hs
  have hb32 : L.block % 32 = 0 := by rw [hpre.block]
  have hva : t.regs Regs.reg_shfl_0_val = some (b32 (g % L.block / 32)) := hat.2.2.2.2.2.2.2.2
  have hm : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
    pcc_close [readBits, truncBits, pure, Except.pure]
  have ha : readValue L g t 32 (.reg Regs.reg_shfl_0_val) = .ok (b32 (g % L.block / 32)) := by
    simp [readValue, readReg, hva, b32, pure, Except.pure]
  exact site_shfl_idx (p := some Regs.reg_shfl_0_dst1) hc Shard0.code_shfl_0 hm (by decide) hb32
    ha rfl (readBits_imm (n := 0) (by decide)) (readBits_imm (n := 31) (by decide)) hf
theorem event_elect (hs : d.site = .elect) (hat : AtD L g d t)
    (hc : CodeAt d.site ins) (hf : FiresAt L g d.site t ins e o) :
    ∃ inst leader,
      e = ⟨Ref.refPcs.proPc .elect, .elect (2 ^ 32 - 1) inst leader⟩ ∧
      o = some (PTX.next (setReg t regElectPred (.pred (laneOf L g == leader)))) := by
  obtain ⟨s, w⟩ := d; cases hs
  exact ClcExitV5.elect_full hat.2.2.2.2.2.2.2.2.2.2 hc Shard0.code_elect_0 hf
theorem event_init (hpre : Pre P L mem0) (i : Fin 18) (hs : d.site = .init i) (hat : AtD L g d t)
    (hc : CodeAt d.site ins) (hf : FiresAt L g d.site t ins e o) :
    e = ⟨Ref.refPcs.proPc (.init i), .mbInit (initLoc L g i) (initCount i)⟩ ∧
      o = some (PTX.next t) := by
  obtain ⟨s, w⟩ := d; simp only at hs hat hc hf; subst hs
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have ⟨hoffLe, hoff8, hcntPos, hcntLt⟩ := decide_eq_true_eq.mp (checkAll_sound initOffCount_all i)
  have haddr : t.regs (regInitAddr i) = some (b32 (L.sharedBase + initOff i)) :=
    hat.2.2.2.2.2.2.2.2.2.2.2.1
  have hcnt : t.regs (regInitCnt i) = some (b32 (initCount i)) := hat.2.2.2.2.2.2.2.2.2.2.2.2
  have hml := mbarLoc_b32 (L := L) (g := g) haddr (by omega)
    (by have := hpre.sharedAlignment; omega)
  have hrc : readBits L g t 32 (.reg (regInitCnt i)) = .ok (BitVec.ofNat 64 (initCount i)) :=
    readBits_b32 hcnt (by omega)
  have hcn := Arith.toNat_ofNat_of_lt (show initCount i < 2 ^ 64 by omega)
  obtain rfl := Option.some.inj (hc.symm.trans (code_init i))
  have htmpl : eventTmpl Prod L g t (.mbarInit (regInitAddr i) 0 (.reg (regInitCnt i))) =
      .mbInit (initLoc L g i) (initCount i) (PTX.next t) := by
    simp only [eventTmpl, tmaTmpl, hml, hrc, hcn,
      show 0 < initCount i ∧ initCount i < 2 ^ 20 from ⟨hcntPos, hcntLt⟩,
      bind, Except.bind, pure, Except.pure, ofExec, widenMbarScope, initLoc]
    split <;> rfl
  rw [htmpl] at hf; exact hf
theorem event_alloc (hpre : Pre P L mem0) (hs : d.site = .alloc) (hat : AtD L g d t)
    (hc : CodeAt d.site ins) (hf : FiresAt L g d.site t ins e o) :
    e = ⟨Ref.refPcs.proPc .alloc,
        .tc (.resource .two (some ⟨.shared, g / L.block, L.sharedBase⟩) (.alloc 512))⟩ ∧
      o = some (if laneOf L g = 0 then { t with sub := 1 } else PTX.next t) := by
  obtain ⟨s, w⟩ := d; simp only at hs hat hc hf; subst hs
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hsub : t.sub = 0 := by simpa [sub] using hat.2.1
  have haddr : t.regs Regs.reg_tc_0_addr = some (b32 L.sharedBase) := hat.2.2.2.2.2.2.2.2.2.2.1
  have hcols : t.regs Regs.reg_tc_0_val = some (b32 512) := hat.2.2.2.2.2.2.2.2.2.2.2
  have hd := effAddr_b32 (L := L) (g := g) haddr (by omega)
  have hn : readBits L g t 32 (.reg Regs.reg_tc_0_val) = .ok (BitVec.ofNat 64 512) :=
    readBits_b32 hcols (by decide)
  exact site_tc_alloc hc Shard0.code_tc_0 (by rw [hpre.block]) hd hn
    (by have := hpre.sharedAlignment; dsimp; omega) (by decide) hsub hf
theorem event_allocWrite (hpre : Pre P L mem0) (hs : d.site = .allocWrite) (hat : AtD L g d t)
    (hc : CodeAt d.site ins) (hf : FiresAt L g d.site t ins e o) :
    ∃ col, col < 2 ^ 16 ∧
      e = ⟨Ref.refPcs.proPc .allocWrite,
        .wr { loc := ⟨.shared, g / L.block, L.sharedBase⟩, size := 4 }
          (Value.bits 32 (BitVec.ofNat 64 col)).toBytes⟩ ∧
      o = some { t with pc := t.pc + 1, sub := 0 } := by
  obtain ⟨s, w⟩ := d; simp only at hs hat hc hf; subst hs
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hsub : t.sub ≠ 0 := by simp [hat.2.1, sub]
  have haddr : t.regs Regs.reg_tc_0_addr = some (b32 L.sharedBase) := hat.2.2.2.2.2.2.2.2.2.2.1
  have hcols : t.regs Regs.reg_tc_0_val = some (b32 512) := hat.2.2.2.2.2.2.2.2.2.2.2
  have hd := effAddr_b32 (L := L) (g := g) haddr (by omega)
  have hn : readBits L g t 32 (.reg Regs.reg_tc_0_val) = .ok (BitVec.ofNat 64 512) :=
    readBits_b32 hcols (by decide)
  exact site_tc_alloc_store hc Shard0.code_tc_0 (by rw [hpre.block]) hd hn
    (by have := hpre.sharedAlignment; dsimp; omega) (by decide) hsub hf
theorem event_warpBar (hs : d.site = .warpBar)
    (hc : CodeAt d.site ins) (hf : FiresAt L g d.site t ins e o) :
    ∃ inst, e = ⟨Ref.refPcs.proPc .warpBar, .warpBar (2 ^ 32 - 1) inst⟩ ∧
      o = some (PTX.next t) := by
  obtain ⟨s, w⟩ := d; simp only at hs hc hf; subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_bar_0)
  have hm : (truncBits 32 (BitVec.ofInt 64 (-1))).toNat = 2 ^ 32 - 1 := by decide
  have hmem : electMember (2 ^ 32 - 1) (laneOf L g) := by
    have hbit : ∀ k < 32, electMember (2 ^ 32 - 1) k := by decide +kernel
    exact hbit _ (Nat.mod_lt _ (by decide))
  have htmpl : eventTmpl Prod L g t Shard0.instr_bar_0.op =
      .warpBar (2 ^ 32 - 1) (PTX.next t) := by
    simp only [Shard0.instr_bar_0, eventTmpl, warpTmpl, WarpInstr.rule, warpBarTmpl, readBits,
      hm, hmem, ↓reduceIte, pure, Except.pure]
  rw [htmpl] at hf; exact hf
theorem event_fence (hs : d.site = .fence)
    (hc : CodeAt d.site ins) (hf : FiresAt L g d.site t ins e o) :
    e = ⟨Ref.refPcs.proPc .fence, .fenceProxy (.async (some (.shared .cta))) none⟩ ∧
      o = some (PTX.next t) := by
  obtain ⟨s, w⟩ := d; simp only at hs hc hf; subst hs
  exact site_fence_proxy hc Shard0.code_fence_0 hf
theorem event_fenceInit (hs : d.site = .fenceInit)
    (hc : CodeAt d.site ins) (hf : FiresAt L g d.site t ins e o) :
    e = ⟨Ref.refPcs.proPc .fenceInit, .fenceMbarInit⟩ ∧ o = some (PTX.next t) := by
  obtain ⟨s, w⟩ := d; simp only at hs hc hf; subst hs
  exact site_fence_mbar_init hc Shard0.code_fence_1 hf
theorem event_arrive (hs : d.site = .arrive)
    (hc : CodeAt d.site ins) (hf : FiresAt L g d.site t ins e o) :
    e = ⟨Ref.refPcs.proPc .arrive, .cluster (.arrive true true)⟩ ∧ o = some (PTX.next t) := by
  obtain ⟨s, w⟩ := d; simp only at hs hc hf; subst hs
  exact site_cluster hc Shard0.code_bar_1 hf
theorem event_wait (hs : d.site = .wait)
    (hc : CodeAt d.site ins) (hf : FiresAt L g d.site t ins e o) :
    e = ⟨Ref.refPcs.proPc .wait, .cluster (.wait true)⟩ ∧ o = some (PTX.next t) := by
  obtain ⟨s, w⟩ := d; simp only at hs hc hf; subst hs
  exact site_cluster hc Shard0.code_bar_2 hf
theorem event_setMaxReg (hs : d.site = .setMaxReg)
    (hc : CodeAt d.site ins) (hf : FiresAt L g d.site t ins e o) :
    ∃ inst, e = ⟨Ref.refPcs.proPc .setMaxReg, .setMaxReg false 56 inst⟩ ∧
      o = some (PTX.next t) := by
  obtain ⟨s, w⟩ := d; simp only at hs hc hf; subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_setMaxReg_0)
  exact hf
theorem event_roleElect (hs : d.site = .roleElect) (hat : AtD L g d t)
    (hc : CodeAt d.site ins) (hf : FiresAt L g d.site t ins e o) :
    ∃ inst leader,
      e = ⟨Ref.refPcs.proPc .roleElect, .elect (2 ^ 32 - 1) inst leader⟩ ∧
      o = some (PTX.next (setReg t regRoleElectPred (.pred (laneOf L g == leader)))) := by
  obtain ⟨s, w⟩ := d; cases hs
  exact ClcExitV5.elect_full hat.2.2.2.2.2.2.2.2.2.2.2 hc Shard0.code_elect_1 hf
theorem site_ok (s : Site) : ∃ ins, kernel.code[Ref.refPcs.proPc s]? = some ins ∧
      ins.op.isLocal = false ∧ ins.guard = none := by
  cases s with
  | init i => exact ⟨_, code_init i, rfl, rfl⟩
  | shfl => exact ⟨_, Shard0.code_shfl_0, rfl, rfl⟩
  | elect => exact ⟨_, Shard0.code_elect_0, rfl, rfl⟩
  | alloc => exact ⟨_, Shard0.code_tc_0, rfl, rfl⟩
  | allocWrite => exact ⟨_, Shard0.code_tc_0, rfl, rfl⟩
  | warpBar => exact ⟨_, Shard0.code_bar_0, rfl, rfl⟩
  | fence => exact ⟨_, Shard0.code_fence_0, rfl, rfl⟩
  | fenceInit => exact ⟨_, Shard0.code_fence_1, rfl, rfl⟩
  | arrive => exact ⟨_, Shard0.code_bar_1, rfl, rfl⟩
  | wait => exact ⟨_, Shard0.code_bar_2, rfl, rfl⟩
  | setMaxReg => exact ⟨_, Shard0.code_setMaxReg_0, rfl, rfl⟩
  | roleElect => exact ⟨_, Shard0.code_elect_1, rfl, rfl⟩
theorem no_ub (hpre : Pre P L mem0) (hat : AtD L g d t) :
    ∀ f, out kernel Prod L g t ≠ .ev (.ub f) := by
  intro f hout
  obtain ⟨ins, hc, hl, hg⟩ := site_ok d.site
  rw [Core.out_event hat.2.2.2.1 (hat.1.symm ▸ hc) (by rw [hg]; rfl) hl] at hout
  have hf : Fires (Ref.refPcs.proPc d.site) (eventTmpl Prod L g t ins.op)
      ⟨Ref.refPcs.proPc d.site, .ub f⟩ none := by
    rw [Out.ev.inj hout]
    exact ⟨rfl, rfl⟩
  obtain ⟨s, w⟩ := d
  cases s
  all_goals first
    | obtain ⟨_, _, he, _⟩ := event_shfl hpre rfl hat hc hf; cases he
    | obtain ⟨_, _, he, _⟩ := event_elect rfl hat hc hf; cases he
    | obtain ⟨he, _⟩ := event_init hpre _ rfl hat hc hf; cases he
    | obtain ⟨he, _⟩ := event_alloc hpre rfl hat hc hf; cases he
    | obtain ⟨_, _, he, _⟩ := event_allocWrite hpre rfl hat hc hf; cases he
    | obtain ⟨_, he, _⟩ := event_warpBar rfl hc hf; cases he
    | obtain ⟨he, _⟩ := event_fence rfl hc hf; cases he
    | obtain ⟨he, _⟩ := event_fenceInit rfl hc hf; cases he
    | obtain ⟨he, _⟩ := event_arrive rfl hc hf; cases he
    | obtain ⟨he, _⟩ := event_wait rfl hc hf; cases he
    | obtain ⟨_, he, _⟩ := event_setMaxReg rfl hc hf; cases he
    | obtain ⟨_, _, he, _⟩ := event_roleElect rfl hat hc hf; cases he
end Events

/-- The instructions between consecutive initializations, read from the certified shard. -/
private def initPath (i : Fin 18) : List (Nat × Instr) :=
  [path_entry_7, path_entry_8, path_entry_9, path_entry_10, path_entry_11, path_entry_12,
   path_entry_13, path_entry_14, path_entry_15, path_entry_16, path_entry_17, path_entry_18,
   path_entry_19, path_entry_20, path_entry_21, path_entry_22, path_entry_23, []][i.val]'(by
    simp)
private def initSpec : UnrollSpec (Fin 18) := ⟨initPath, List.finRange 18⟩
private theorem initSpec_ok : checkUnrollCode kernel initSpec :=
  shard_table Shard0.shardCode_ok (entries := initSpec.allEntries) (by kernel_rfl)
local macro "pro_run" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    (try simp only [List.cons_append, List.nil_append])
    apply Exists.intro
    constructor
    · pcc_prod_run [PTX.next, setReg, Function.update,
        b32, pcc_arith, Arith.cmpNat, Int.natCast_inj, ne_eq, decide_not,
        Bool.not_eq_true, ite_false, ge_iff_le,
        Nat.reducePow, Nat.mod_mod, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.zero_or,
        Int.reduceEq, Int.reduceLT, true_and, and_true, or_true, true_or, and_self,
        decide_false, decide_true, dite_eq_left, dite_eq_right, ite_true,
        Ref.refPcs, $ts,*]
      all_goals (try pcc_norm [PTX.next, PTX.skip, setReg, Function.update, DType.width,
        Int.natCast_inj, Int.reduceEq, Int.reduceLT, decide_false, decide_true,
        dite_eq_left, dite_eq_right,
        ite_true, Bool.not_false, Bool.not_true, Bool.bne_false, $ts,*])
      all_goals pcc_prod_run [PTX.next, setReg,
        Function.update, b32, pcc_arith, Ref.refPcs, Arith.cmpNat, Int.natCast_inj,
        Int.reduceEq, Int.reduceLT, Nat.reducePow, ne_eq,
        DType.width, decide_false, decide_true, dite_eq_left, dite_eq_right, ite_true,
        Bool.not_false,
        Bool.bne_false, true_and, and_true, or_true, true_or, and_self, $ts,*]
      done
    · (try unfold AtD)
      and_intros
      all_goals first
        | rfl
        | assumption
        | (pcc_frame [$ts,*]; done)
        | (try pcc_read_eval [Function.update, $ts,*])
          first | rfl | assumption | (try pcc_norm [b32, Ref.refPcs, Int.natCast_inj, $ts,*])
      all_goals first
        | rfl
        | assumption
        | exact ⟨by first | assumption | decide | omega⟩
        | omega
        | done))
private abbrev InitEdge (i : Fin 18) : Prop :=
  ∀ {P : Params} {L : Launch} {mem0 : Mem0} {g w : Nat} {t : TState}
    (_hp : Pre P L mem0) (hl : i.val + 1 < 18), AtD L g ⟨.init i, w⟩ t →
    ∃ u, execPath Prod L g (initPath i) (PTX.next t) = some u ∧
      AtD L g ⟨.init ⟨i.val + 1, hl⟩, w⟩ u
local macro "init_edge" : tactic =>
  `(tactic| (
    intro P L mem0 g w t hp hl h
    have hb := hp.sharedRange
    unfold sharedBytes at hb
    obtain ⟨pc, hs, ha, hf, hp0, hp1, hp2, ht, hw, hm, h1, _, hn⟩ := h
    change t.sub = 0 at hs
    change t.regs 87 = some (b32 L.sharedBase) at hm
    dsimp only [initPath, Fin.val_mk, List.getElem_cons_zero, List.getElem_cons_succ,
      path_entry_7, path_entry_8, path_entry_9, path_entry_10, path_entry_11, path_entry_12,
      path_entry_13, path_entry_14, path_entry_15, path_entry_16, path_entry_17, path_entry_18,
      path_entry_19, path_entry_20, path_entry_21, path_entry_22, path_entry_23]
    apply Exists.intro
    constructor
    · pcc_unroll_run [ClcExitV5.local_core, Assumptions.idealArith, Assumptions.clusterMbar,
        Assumptions.pollAgree, Assumption.clusterScopeMbarAt, Assumption.pollAgreeAt,
        Ref.refPcs, PTX.next, pc, hm, hs, ha, hf, pcc_arith, DType.width]
      done
    · unfold AtD
      and_intros
      all_goals first
        | rfl
        | (pcc_read_eval [Function.update, hp0, hp1, hp2, ht, hw, hm, h1, hn]; done)
        | (pcc_read_eval [Function.update, hp0, hp1, hp2, ht, hw, hm, h1, hn]
           try pcc_norm [b32, initOff, initCount, DType.width, hp0, hp1, hp2, ht, hw, hm, h1, hn]
           first | done | rfl | assumption)))
-- Elaborate each checked row independently under the normal heartbeat budget.
local macro "init_edges" : command => do
  let rows ← (List.range 17).toArray.mapM fun i =>
    `(command| private theorem $(Lean.mkIdent (Lean.Name.mkSimple s!"init_edge_{i}")) :
      InitEdge $(Lean.quote i) := by init_edge)
  pure ⟨Lean.mkNullNode rows⟩
init_edges
private theorem run_init_step {P : Params} {L : Launch} {mem0 : Mem0} {g w : Nat}
    {t : TState} (hp : Pre P L mem0) (i : Fin 18) (hl : i.val + 1 < 18)
    (h : AtD L g ⟨.init i, w⟩ t) :
    ∃ u, Relation.ReflTransGen (Tau kernel Prod L g) (PTX.next t) u ∧
      AtD L g ⟨.init ⟨i.val + 1, hl⟩, w⟩ u := by
  apply ClcExitV5.run_lands (Step.unroll_table initSpec_ok (List.mem_finRange i))
  have hr : InitEdge i := by
    fin_cases i
    all_goals first
      | exact init_edge_0 | exact init_edge_1 | exact init_edge_2 | exact init_edge_3
      | exact init_edge_4 | exact init_edge_5 | exact init_edge_6 | exact init_edge_7
      | exact init_edge_8 | exact init_edge_9 | exact init_edge_10 | exact init_edge_11
      | exact init_edge_12 | exact init_edge_13 | exact init_edge_14 | exact init_edge_15
      | exact init_edge_16
      | intro _ _ _ _ _ _ _ h
        exact False.elim ((by decide : ¬ 17 + 1 < 18) h)
  exact hr hp hl h
private abbrev EntryRegs (L : Launch) (g w : Nat) (t : TState) : Prop :=
  t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧
    t.regs regParam0 = some (.ptr 64 false (.param "gemm_kernel_param_0") 0) ∧
    t.regs regParam1 = some (.ptr 64 false (.param "gemm_kernel_param_1") 0) ∧
    t.regs regParam2 = some (.ptr 64 false (.param "gemm_kernel_param_2") 0) ∧
    t.regs regTid = some (b32 (g % L.block)) ∧ t.regs regWarp = some (b32 w)
private theorem from_pointer {P : Params} {L : Launch} {mem0 : Mem0} {g w : Nat}
    {t : TState} (hp : Pre P L mem0) (hg : g < L.threads) (hw12 : w < 12)
    (hpc : t.pc = 70) (h : EntryRegs L g w t) :
    ∃ u, Relation.ReflTransGen (Tau kernel Prod L g) t u ∧ AtD L g ⟨afterInits w, w⟩ u := by
  have hb := hp.sharedRange; unfold sharedBytes at hb
  have hc := cta_lt hp hg
  have hbase32 : L.sharedBase < 4294967296 := by omega
  have hwin : (SharedWindow.cta == .cluster) = false := rfl
  have hdelta : toSigned 64 8#64 = 8 := by decide
  have hadd32 : L.sharedBase + 8 < 4294967296 := by omega
  have hoff (i c : Nat) :
      offsetPointer 64 (.ptr 64 true (.shared i c) (BitVec.ofNat 64 L.sharedBase)) 8 =
        .ok (.ptr 64 true (.shared i c) (BitVec.ofNat 64 (L.sharedBase + 8))) :=
    Arith.offsetPointer_shared_add (n := 8) (by decide) hadd32
  have hbase64 : L.sharedBase < 18446744073709551616 := by omega
  have hadd64 : L.sharedBase + 8 < 18446744073709551616 := by omega
  obtain ⟨hs, ha, hf, hp0, hp1, hp2, ht, hw⟩ := h
  change t.regs 48 = some (b32 w) at hw
  by_cases h0 : w = 0 <;> simp only [afterInits, h0, ↓reduceIte]
  on_goal 1 =>
    apply ClcExitV5.run_lands (Step.checkCodeTable_append path_entry_24_ok path_entry_25_ok)
    dsimp only [path_entry_24, path_entry_25]
  on_goal 2 =>
    apply ClcExitV5.run_lands path_entry_24_ok
    dsimp only [path_entry_24]
  all_goals
    pro_run [hpc, hs, ha, hf, hp0, hp1, hp2, ht, hw, h0, sub, hg, hc,
      DType.width, readSharedAddress, map_zero hp hg, hoff, hdelta, hwin, hbase32, hadd32,
      Arith.toNat_ofNat_of_lt hbase64, Arith.toNat_ofNat_of_lt hadd64,
      Bool.false_and, Bool.not_false, Nat.reduceLeDiff, Int.reduceLE, Int.reduceLT,
      Nat.mod_eq_of_lt hbase32, Nat.mod_eq_of_lt hadd32, Nat.mod_eq_of_lt hbase64,
      Nat.mod_eq_of_lt hadd64, decide_true, decide_false, Bool.and_true]
private theorem from_tid {P : Params} {L : Launch} {mem0 : Mem0} {g w : Nat} {t : TState}
    (hp : Pre P L mem0) (hg : g < L.threads) (hw12 : w < 12)
    (hpc : t.pc = 20) (h : EntryRegs L g w t) :
    ∃ u, Relation.ReflTransGen (Tau kernel Prod L g) t u ∧ AtD L g ⟨afterElect L g w, w⟩ u := by
  have hb := hp.sharedRange; unfold sharedBytes at hb
  have hdim := hp.oneDimLaunch.1
  have ht32 := tid_range (g := g) hp
  have htword := Arith.trunc32_ofNat_lt (show g % L.block < 2 ^ 32 by omega)
  have htval := Arith.toNat_ofNat_of_lt (show g % L.block < 2 ^ 64 by omega)
  obtain ⟨hs, ha, hf, hp0, hp1, hp2, ht, hw⟩ := h
  change t.regs 47 = some (b32 (g % L.block)) at ht
  by_cases h0 : g % L.block = 0
  · simp only [afterElect, first, h0, decide_true, ↓reduceIte]
    apply ClcExitV5.run_lands (Step.checkCodeTable_append path_entry_5_ok path_entry_6_ok)
    dsimp only [path_entry_5, path_entry_6]
    pro_run [hpc, hs, ha, hf, hp0, hp1, hp2, ht, hw, h0, sub, hdim, sregValue,
      Launch.oneDim_tidOf, Dim3.get, htword, htval, DType.width, initOff, initCount]
  · have h : ∃ u, Relation.ReflTransGen (Tau kernel Prod L g) t u ∧
        u.pc = 70 ∧ EntryRegs L g w u := by
      apply ClcExitV5.run_lands path_entry_5_ok
      dsimp only [path_entry_5]
      pro_run [hpc, hs, ha, hf, hp0, hp1, hp2, ht, hw, h0, hdim, sregValue,
        Launch.oneDim_tidOf, Dim3.get, htword, htval, DType.width]
    obtain ⟨u, hu, up, hr⟩ := h
    obtain ⟨v, hv, hat⟩ := from_pointer hp hg hw12 up hr
    exact ⟨v, hu.trans hv, by simpa [afterElect, first, h0] using hat⟩
private theorem warp_mask : ∀ w < 12,
    (w &&& 4294967292) = w / 4 * 4 := by decide +kernel
theorem step_pro {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d p' : D}
    {t u : TState} {e : Event} {ins : Instr}
    (hpre : Pre P L mem0) (hg : g < L.threads) (hi : Inv d) (hat : AtD L g d t)
    (hc : CodeAt d.site ins) (hf : FiresAt L g d.site t ins e (some u))
    (hn : next L g d e = some (some (.inl p'))) :
    ∃ t', Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧ AtD L g p' t' ∧ Inv p' := by
  obtain ⟨s, w⟩ := d
  have hw12 : w < 12 := hi.w
  cases s with
  | shfl =>
    obtain ⟨recv, ok, rfl, hu⟩ := event_shfl hpre rfl hat hc hf; obtain rfl := Option.some.inj hu
    cases recv <;> try solve | simp [next] at hn
    rename_i width v
    by_cases hv : width = 32 ∧ v.toNat < 12
    · obtain ⟨rfl, hv12⟩ := hv
      have hv32 : Value.bits 32 v = b32 v.toNat := by simp [b32]
      rw [hv32]
      obtain ⟨pc, hs, ha, hf, hp0, hp1, hp2, ht, _⟩ := hat
      have h6 : t.pc = 5 := pc
      have hv64 : v.toNat < 2 ^ 64 := v.isLt
      have hv32lt : v.toNat < 2 ^ 32 := by omega
      change t.sub = 0 at hs
      by_cases hz : v.toNat = 0
      · simp [next, hz] at hn; subst p'
        refine ClcExitV5.run_lands (Step.checkCodeTable_append path_entry_1_ok path_entry_2_ok) ?_
        dsimp only [path_entry_1, path_entry_2]
        pro_run [h6, hs, ha, hf, hp0, hp1, hp2, ht, hz, sub, DType.width]
      · simp [next, hv12, hz] at hn; subst p'
        have h : ∃ u, Relation.ReflTransGen (Tau kernel Prod L g)
            (PTX.next (setReg (setReg t regWarp (b32 v.toNat)) regShflPred (.pred ok))) u ∧
            u.pc = 20 ∧ EntryRegs L g v.toNat u := by
          apply ClcExitV5.run_lands path_entry_1_ok
          dsimp only [path_entry_1]
          pro_run [h6, hs, ha, hf, hp0, hp1, hp2, ht, hz, DType.width,
            Arith.trunc32_ofNat_lt hv32lt, Arith.toNat_ofNat_of_lt hv64]
        obtain ⟨u, hu, up, hr⟩ := h
        obtain ⟨v', hv', hat'⟩ := from_tid hpre hg hv12 up hr
        exact ⟨v', hu.trans hv', hat', ⟨hv12⟩⟩
    · simp [next, hv] at hn
  | elect =>
    obtain ⟨inst, leader, rfl, hu⟩ := event_elect rfl hat hc hf; obtain rfl := Option.some.inj hu
    simp [next] at hn; subst p'
    obtain ⟨pc, hs, ha, hf, hp0, hp1, hp2, ht, hw, hflag, _⟩ := hat
    have h10 : t.pc = 10 := pc
    change t.sub = 0 at hs
    change t.regs 56 = some (b32 0) at hflag
    change t.regs 896 = _ at hp0
    change t.regs 895 = _ at hp1
    change t.regs 894 = _ at hp2
    have h : ∃ u, Relation.ReflTransGen (Tau kernel Prod L g)
        (PTX.next (setReg t regElectPred (.pred (laneOf L g == leader)))) u ∧
        u.pc = 20 ∧ EntryRegs L g w u := by
      by_cases he : laneOf L g = leader
      · apply ClcExitV5.run_lands (Step.checkCodeTable_append path_entry_3_ok path_entry_4_ok)
        dsimp only [path_entry_3, path_entry_4]
        obtain ⟨ha1, hb1, hd1⟩ := hpre.mapAlignment
        obtain ⟨ha2, hb2, hd2⟩ := hpre.mapRange
        change P.aMap + 128 ≤ 18446744073709551616 at ha2
        change P.bMap + 128 ≤ 18446744073709551616 at hb2
        change P.dMap + 128 ≤ 18446744073709551616 at hd2
        pro_run [h10, hs, ha, hf, hp0, hp1, hp2, ht, hw, hflag, he, beq_iff_eq,
          hpre.paramA, hpre.paramB, hpre.paramD, mapParam,
          ParamObjectDecl.bytes, ha1, hb1, hd1, ha2, hb2, hd2, DType.width]
      · have hno : (laneOf L g == leader) = false := beq_eq_false_iff_ne.mpr he
        apply ClcExitV5.run_lands path_entry_3_ok
        dsimp only [path_entry_3]
        pro_run [h10, hs, ha, hf, hp0, hp1, hp2, ht, hw, hflag, he, hno, DType.width]
    obtain ⟨v, hv, vp, hr⟩ := h
    obtain ⟨z, hz, hat'⟩ := from_tid hpre hg hw12 vp hr
    exact ⟨z, hv.trans hz, hat', ⟨hw12⟩⟩
  | init i =>
    obtain ⟨_, hu⟩ := event_init hpre i rfl hat hc hf; obtain rfl := Option.some.inj hu
    by_cases hl : i.val + 1 < 18
    · simp [next, hl] at hn; subst p'
      obtain ⟨v, hv, hat'⟩ := run_init_step hpre i hl hat
      exact ⟨v, hv, hat', ⟨hw12⟩⟩
    · simp [next, hl] at hn; subst p'
      have hi17 : i = 17 := Fin.ext (by omega)
      subst i
      obtain ⟨pc, hs, ha, hf, hp0, hp1, hp2, ht, hw, _⟩ := hat
      obtain ⟨v, hv, hat'⟩ := from_pointer hpre hg hw12 (t := PTX.next t)
        (by rw [PTX.next, pc]; rfl) ⟨hs, ha, hf, hp0, hp1, hp2, ht, hw⟩
      exact ⟨v, hv, hat', ⟨hw12⟩⟩
  | alloc =>
    obtain ⟨rfl, hu⟩ := event_alloc hpre rfl hat hc hf; obtain rfl := Option.some.inj hu
    obtain ⟨pc, hs, ha, hf, hp0, hp1, hp2, ht, hw, hcf, had, hcol⟩ := hat
    by_cases hl : laneOf L g = 0
    · simp [next, hl] at hn; subst p'
      simp only [hl, ↓reduceIte]
      exact ⟨_, .refl, ⟨pc, rfl, ha, hf, hp0, hp1, hp2, ht, hw, hcf, had, hcol⟩, ⟨hw12⟩⟩
    · simp [next, hl] at hn; subst p'
      simp only [hl, ↓reduceIte]
      exact ⟨_, .refl, ⟨by rw [PTX.next, pc]; rfl, hs, ha, hf, hp0, hp1, hp2, ht, hw, hcf⟩,
        ⟨hw12⟩⟩
  | allocWrite =>
    obtain ⟨_, _, _, hu⟩ := event_allocWrite hpre rfl hat hc hf; obtain rfl := Option.some.inj hu
    simp [next] at hn; subst p'
    obtain ⟨pc, _, ha, hf, hp0, hp1, hp2, ht, hw, hcf, _⟩ := hat
    exact ⟨_, .refl, ⟨by rw [pc]; rfl, rfl, ha, hf, hp0, hp1, hp2, ht, hw, hcf⟩, ⟨hw12⟩⟩
  | wait =>
    obtain ⟨_, hu⟩ := event_wait rfl hc hf; obtain rfl := Option.some.inj hu
    by_cases h4 : w / 4 = 2
    · simp [next, h4] at hn; subst p'
      obtain ⟨pc, hs, ha, hf, hp0, hp1, hp2, ht, hw, hcf⟩ := hat
      have h85 : t.pc = 85 := pc
      change t.regs 48 = some (b32 w) at hw
      apply ClcExitV5.run_lands path_entry_26_ok
      dsimp only [path_entry_26]
      have hw' : w = 8 ∨ w = 9 ∨ w = 10 ∨ w = 11 := by omega
      rcases hw' with rfl | rfl | rfl | rfl <;>
        pro_run [h85, hs, ha, hf, hp0, hp1, hp2, ht, hw, hcf, sub, DType.width]
    · simp only [next, h4, ↓reduceIte] at hn
      split_ifs at hn <;> simp at hn
  | setMaxReg =>
    obtain ⟨_, _, hu⟩ := event_setMaxReg rfl hc hf; obtain rfl := Option.some.inj hu
    by_cases h11 : w = 11
    · subst w
      simp [next] at hn; subst p'
      obtain ⟨pc, hs, ha, hf, hp0, hp1, hp2, ht, hw, hcf⟩ := hat
      have h89 : t.pc = 89 := pc
      change t.regs 48 = some (b32 11) at hw
      apply ClcExitV5.run_lands
        (Step.checkCodeTable_append path_entry_27_ok
          (Step.checkCodeTable_append path_entry_28_ok path_entry_29_ok))
      dsimp only [path_entry_27, path_entry_28, path_entry_29]
      pro_run [h89, hs, ha, hf, hp0, hp1, hp2, ht, hw, hcf, sub, DType.width]
    · simp only [next, h11, ↓reduceIte] at hn
      split_ifs at hn <;> simp at hn
  | roleElect =>
    obtain ⟨_, _, rfl, _⟩ := event_roleElect rfl hat hc hf
    simp only [next] at hn
    split_ifs at hn <;> simp at hn
  | warpBar | fence | fenceInit | arrive =>
    have hu : some u = some (PTX.next t) := by
      first
      | exact (event_warpBar rfl hc hf).choose_spec.2
      | exact (event_fence rfl hc hf).2
      | exact (event_fenceInit rfl hc hf).2
      | exact (event_arrive rfl hc hf).2
    obtain rfl := Option.some.inj hu
    simp [next] at hn; subst p'
    obtain ⟨pc, hs, ha, hf, hr⟩ := hat
    exact ⟨_, .refl, ⟨by rw [PTX.next, pc]; rfl, hs, ha, hf, hr⟩, ⟨hw12⟩⟩

theorem handoff_cons {L : Launch} {g w : Nat} {t u : TState} {e : Event} {ins : Instr}
    (hw8 : w < 8) (hwt : w = Consumer.tidOf L g / 32)
    (hat : AtD L g ⟨.wait, w⟩ t)
    (hc : CodeAt .wait ins) (hf : FiresAt L g .wait t ins e (some u)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧
      t'.pc = Ref.refPcs.consPc .setMaxReg ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧
      t'.regs regTid = some (b32 (g % L.block)) ∧
      t'.regs regWarp = some (b32 (Consumer.tidOf L g / 32)) ∧
      t'.regs regParam2 = some (.ptr 64 false (.param "gemm_kernel_param_2") 0) ∧
      t'.regs regParam0 = some (.ptr 64 false (.param "gemm_kernel_param_0") 0) ∧
      t'.regs regParam1 = some (.ptr 64 false (.param "gemm_kernel_param_1") 0) ∧
      t'.regs regClusterFull0 =
        some (.ptr 64 true (.shared (g / L.block) (2 * ((g / L.block) / 2)))
          (BitVec.ofNat 64 (L.sharedBase + 8))) := by
  obtain ⟨_, hu⟩ := event_wait (d := ⟨.wait, w⟩) rfl hc hf; obtain rfl := Option.some.inj hu
  obtain ⟨pc, hs, ha, hf, hp0, hp1, hp2, ht, hw, hcf⟩ := hat
  have h85 : t.pc = 85 := pc
  have h4' : w / 4 * 4 ≠ 8 := by omega
  have h7 : ¬ 7 < w := by omega
  have hmask : w &&& 4294967292 = w / 4 * 4 := warp_mask w (by omega)
  have hmask32 : w / 4 * 4 < 4294967296 := by omega
  have hmask64 : w / 4 * 4 < 18446744073709551616 := by omega
  change t.regs 48 = some (b32 w) at hw
  apply ClcExitV5.run_lands (Step.checkCodeTable_append path_entry_26_ok Paths4.path_entry_190_ok)
  dsimp only [path_entry_26, Paths4.path_entry_190]
  pro_run [h85, hs, ha, hf, hp0, hp1, hp2, ht, hw, hcf, hmask, h7,
    ← hwt, sub, DType.width, h4', Nat.mod_eq_of_lt hmask32, Nat.mod_eq_of_lt hmask64,
    Arith.trunc32_ofNat_lt (show w < 2 ^ 32 by omega),
    Arith.toNat_ofNat_of_lt (show w < 2 ^ 64 by omega)]
theorem handoff_sched {L : Launch} {g : Nat} {t u : TState} {e : Event} {ins : Instr}
    (hat : AtD L g ⟨.setMaxReg, 10⟩ t)
    (hc : CodeAt .setMaxReg ins) (hf : FiresAt L g .setMaxReg t ins e (some u)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧
      t'.pc = Ref.refPcs.schedPc .elect ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧
      t'.regs regSchedElectMask = some (b32 4294967295) ∧
      t'.regs regSchedElectFlag = some (b32 0) ∧
      t'.regs regWarp = some (b32 10) ∧
      t'.regs regClusterFull0 =
        some (.ptr 64 true (.shared (g / L.block) (2 * ((g / L.block) / 2)))
          (BitVec.ofNat 64 (L.sharedBase + 8))) := by
  obtain ⟨_, _, hu⟩ := event_setMaxReg (d := ⟨.setMaxReg, 10⟩) rfl hc hf
  obtain rfl := Option.some.inj hu
  obtain ⟨pc, hs, ha, hf, _, _, _, _, hw, hcf⟩ := hat
  have h89 : t.pc = 89 := pc
  change t.regs 48 = some (b32 10) at hw
  apply ClcExitV5.run_lands (Step.checkCodeTable_append path_entry_27_ok Paths2.path_entry_122_ok)
  dsimp only [path_entry_27, Paths2.path_entry_122]
  pro_run [h89, hs, ha, hf, hw, hcf, sub, DType.width]
theorem handoff_mma {P : Params} {L : Launch} {mem0 : Mem0} {g w : Nat} {t u : TState}
    {e : Event} {ins : Instr}
    (hpre : Pre P L mem0) (hw89 : w = 8 ∨ w = 9) (hat : AtD L g ⟨.setMaxReg, w⟩ t)
    (hc : CodeAt .setMaxReg ins) (hf : FiresAt L g .setMaxReg t ins e (some u)) :
    (Loader.leader L g = true →
      ∃ t', Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧
        t'.pc = Ref.refPcs.mmaPc .elect ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧
        t'.regs regMmaElectMask = some (b32 4294967295) ∧
        t'.regs regMmaElectFlag = some (b32 0) ∧
        t'.regs regWarp = some (b32 w) ∧
        t'.regs regClusterFull0 =
          some (.ptr 64 true (.shared (g / L.block) (2 * ((g / L.block) / 2)))
            (BitVec.ofNat 64 (L.sharedBase + 8)))) ∧
    (Loader.leader L g = false →
      ∃ t', Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧
        t'.pc = Ref.refPcs.mmaPc .exitArrive ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧
        t'.regs regExitNonZeroWarp = some (.pred true) ∧
        t'.regs regWarp = some (b32 w)) := by
  obtain ⟨_, _, hu⟩ := event_setMaxReg (d := ⟨.setMaxReg, w⟩) rfl hc hf
  obtain rfl := Option.some.inj hu
  obtain ⟨pc, hs, ha, hf, _, _, _, _, hw, hcf⟩ := hat
  have h89 : t.pc = 89 := pc
  change t.regs 48 = some (b32 w) at hw
  have hsreg : sregValue L g ⟨.clusterCtaid, some .x⟩ = some (g / L.block % 2) := by
    rw [Arith.sreg_clusterCtaid_x hpre.oneDimLaunch.1, hpre.cluster]
  have hstart := Step.checkCodeTable_append path_entry_27_ok
    (Step.checkCodeTable_append path_entry_28_ok Paths2.path_entry_140_ok)
  constructor
  · intro hl
    have h0 : g / L.block % 2 = 0 := by simpa [Loader.leader] using hl
    apply ClcExitV5.run_lands (Step.checkCodeTable_append hstart Paths3.path_entry_141_ok)
    dsimp only [path_entry_27, path_entry_28, Paths2.path_entry_140, Paths3.path_entry_141]
    rcases hw89 with rfl | rfl <;> pro_run [h89, hs, ha, hf, hw, hcf, hsreg, h0, sub, DType.width]
  · intro hl
    have h0 : g / L.block % 2 = 1 := by
      have hn : g / L.block % 2 ≠ 0 := by simpa [Loader.leader] using hl
      omega
    apply ClcExitV5.run_lands (Step.checkCodeTable_append hstart Paths4.path_entry_247_ok)
    dsimp only [path_entry_27, path_entry_28, Paths2.path_entry_140, Paths4.path_entry_247]
    rcases hw89 with rfl | rfl <;> pro_run [h89, hs, ha, hf, hw, hsreg, h0, sub, DType.width]
private theorem claimM_word : ∀ c < 1024,
    ((c / 64 &&& 33554424) ||| (c / 2 &&& 7)) = Loader.claimM c := by decide +kernel
private theorem claimN_word : ∀ c < 1024,
    c / 16 &&& 31 = Loader.claimN c := by decide +kernel
private theorem claim_row : ∀ m < 16, (512 * m ||| 128) = 512 * m + 128 := by decide +kernel
theorem handoff_loader {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t u : TState}
    {e : Event} {ins : Instr}
    (hpre : Pre P L mem0) (hg : g < L.threads) (hat : AtD L g ⟨.roleElect, 11⟩ t)
    (hc : CodeAt .roleElect ins) (hf : FiresAt L g .roleElect t ins e (some u)) :
    ∃ inst leader,
      e = ⟨Ref.refPcs.proPc .roleElect, .elect (2 ^ 32 - 1) inst leader⟩ ∧
      (laneOf L g = leader →
        ∃ t', Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧
          t'.pc = Ref.refPcs.loaderPc (.wait 0) ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧
          t'.regs regLoaderWait0Addr = some (b32 (L.sharedBase + 40)) ∧
          t'.regs regLoaderWait0Par = some (b32 1) ∧
          t'.regs regLoaderWait0Tim = some (b32 10000000) ∧
          t'.regs regLoaderFull0 =
            some (.ptr 32 false (.shared (g / L.block) (2 * ((g / L.block) / 2)))
              (BitVec.ofNat 64 (L.sharedBase + 8))) ∧
          t'.regs regLoaderM = some (b32 (Loader.claimM (g / L.block))) ∧
          t'.regs regLoaderN = some (b32 (Loader.claimN (g / L.block))) ∧
          t'.regs regLoaderRowA0 = some (b32 (512 * Loader.claimM (g / L.block))) ∧
          t'.regs regLoaderRowA1 = some (b32 (512 * Loader.claimM (g / L.block) + 128)) ∧
          t'.regs regLoaderColB = some (b32 (256 * Loader.claimN (g / L.block))) ∧
          t'.regs regLoaderQ = some (b32 0) ∧
          t'.regs regLoaderCp = some (b32 0) ∧
          t'.regs regLoaderSmem = some (b32 L.sharedBase) ∧
          t'.regs regParam0 = some (.ptr 64 false (.param "gemm_kernel_param_0") 0) ∧
          t'.regs regParam1 = some (.ptr 64 false (.param "gemm_kernel_param_1") 0) ∧
          t'.regs regParam2 = some (.ptr 64 false (.param "gemm_kernel_param_2") 0) ∧
          t'.regs regWarp = some (b32 11)) ∧
      (laneOf L g ≠ leader →
        ∃ t', Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧
          t'.pc = Ref.refPcs.loaderPc .exitArrive ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧
          t'.regs regExitNonZeroWarp = some (.pred true) ∧
          t'.regs regWarp = some (b32 11)) := by
  obtain ⟨inst, leader, rfl, hu⟩ := event_roleElect rfl hat hc hf
  rw [show regRoleElectPred = 977 from rfl] at hu
  obtain rfl := Option.some.inj hu
  obtain ⟨pc, hs, ha, hf, hp0, hp1, hp2, ht, hw, hcf, hflag, _⟩ := hat
  have h96 : t.pc = 96 := pc
  change t.regs 48 = some (b32 11) at hw
  change t.regs 648 = some (b32 0) at hflag
  change t.regs 926 = _ at hcf
  have hwin : (SharedWindow.cluster == .cluster) = true := rfl
  have hkeep : (926 : Nat) ≠ 977 := by decide
  have hb := hpre.sharedRange; unfold sharedBytes at hb
  have haddr : L.sharedBase + 8 < 4294967296 := by omega
  have hto := Arith.toNat_ofNat_of_lt (show L.sharedBase + 8 < 2 ^ 64 by omega)
  have hcta := cta_lt hpre hg
  have hc1024 : g / L.block < 1024 := hpre.grid ▸ hcta
  have hpeer : 2 * (g / L.block / 2) < L.grid := by omega
  have hcl : L.clusterOfCta (2 * (g / L.block / 2)) = L.clusterOfCta (g / L.block) := by
    simp only [clusterOfCta_eq hpre]; omega
  have hdim := hpre.oneDimLaunch.1
  refine ⟨inst, leader, rfl, ?_, ?_⟩
  · intro he
    have hmMul := Nat.mul_comm (Loader.claimM (g / L.block)) 512
    have hnMul := Nat.mul_comm (Loader.claimN (g / L.block)) 256
    have hM : Loader.claimM (g / L.block) < 16 := by unfold Loader.claimM; split <;> omega
    have hN : Loader.claimN (g / L.block) < 32 := by unfold Loader.claimN; split <;> omega
    have hn : Loader.claimN (g / L.block) < 4294967296 := by omega
    have hn' : 256 * Loader.claimN (g / L.block) < 4294967296 := by omega
    apply ClcExitV5.run_lands (Step.checkCodeTable_append path_entry_30_ok
      (Step.checkCodeTable_append Paths1.path_entry_31_ok
        (Step.checkCodeTable_append Paths1.path_entry_32_ok Paths1.path_entry_33_ok)))
    dsimp only [path_entry_30, Paths1.path_entry_31, Paths1.path_entry_32, Paths1.path_entry_33]
    pro_run [h96, hs, ha, hf, hp0, hp1, hp2, ht, hw, hcf, hflag, he, beq_iff_eq, sub,
      hdim, hpeer, hcl, hg, hwin, haddr, hto, hkeep, readSharedAddress, DType.width,
      Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_and, dite_false, ite_false,
      Nat.shiftRight_eq_div_pow, claimM_word _ hc1024, claimN_word _ hc1024,
      hmMul, hnMul, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hn', claim_row _ hM]
  · intro he
    apply ClcExitV5.run_lands
      (Step.checkCodeTable_append path_entry_30_ok Paths4.path_entry_247_ok)
    dsimp only [path_entry_30, Paths4.path_entry_247]
    have hno : (laneOf L g == leader) = false := beq_eq_false_iff_ne.mpr he
    pro_run [h96, hs, ha, hf, hw, hflag, hno, sub, DType.width]
end
end PTX.Kernels.Fp16Gemm8192.Proof.Prologue

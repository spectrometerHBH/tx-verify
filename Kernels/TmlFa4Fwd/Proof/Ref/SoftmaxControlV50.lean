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
theorem stepAt_canon {p : Params} {L : Launch} {g : Nat} {d : D}
    (hc : Inv d → d = D.mk' d.site d.v) (h : StepAtL (code p L g) (D.mk' d.site d.v)) :
    StepAtL (code p L g) d := by
  by_cases hi : Inv d
  · rw [hc hi]; exact h
  · exact ⟨fun h' => absurd h' hi, fun _ _ h' => absurd h' hi⟩

theorem canon_of_first {d : D} (hf : d.site.first = true) (hb : ∀ b c, d.site ≠ .bld b c)
    (hm : ∀ k acc, ¬ midOk d.site k acc) : Inv d → d = D.mk' d.site d.v := by
  rcases d with ⟨s, v, k, acc⟩
  intro hi
  unfold Inv at hi
  split at hi
  · rename_i b c heq; exact absurd heq (hb b c)
  · rcases hi with ⟨rfl, rfl, -⟩ | hmo
    · rfl
    · exact absurd hmo (hm k acc)
/-! ## 6. Control `stepAt` by site family -/

/-! ### Family A: `setmax`, `fin`, `exit`, `pws`, `stat`, `fence` -/

theorem stepAt_setmax {p : Params} {L : Launch} {g : Nat} {v : V} :
    StepAtL (code p L g) (D.mk' .setmax v) := by
  refine stepAt_of_tau Shard3.code_setMaxReg_3 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨_, _, ho⟩ := site_set_max_reg Shard3.code_setMaxReg_3 Shard3.code_setMaxReg_3
    (by decide) hf
  obtain rfl := Option.some.inj ho.symm
  refine .inl (.inr ⟨D.mk' .bar1 v, PTX.next t, rfl, .refl, .inl ⟨?_, .inl ⟨rfl, rfl, rfl⟩⟩⟩)
  exact ⟨by simp [PTX.next, hat.1]; decide, hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1,
    hat.2.2.2.2.2⟩

theorem stepAt_exit {p : Params} {L : Launch} {g : Nat} {l : Bool} {v : V} :
    StepAtL (code p L g) (D.mk' (.exit l) v) := by
  have hce : kernel.code[(Site.exit l).pc]? = some ⟨none, .ret⟩ := by
    cases l <;> simpa [Site.pc, Shard6.pc_exit_0, Shard6.instr_exit_0] using Shard6.code_exit_0
  refine stepAt_of_tau hce rfl rfl fun {t e u} _ _ hf => ?_
  obtain ⟨-, ho⟩ := site_ret hce hce hf
  cases ho

theorem stepAt_fin {p : Params} {L : Launch} {g : Nat} (k : Fin 2) (v : V) :
    StepAtL (code p L g) (D.mk' (.fin k) v) := by
  fin_cases k
  · refine stepAt_of_tau Shard5.code_store_14 rfl rfl fun {t e u} hat _ hf => ?_
    obtain ⟨-, rfl⟩ := fires_mem_store_cont rfl rfl rfl rfl rfl rfl hat.2.2.1 hf
    refine .inl (.inr ⟨D.mk' (.fin 1) v, PTX.next t, rfl, .refl, .inl ⟨?_, .inl ⟨rfl, rfl, rfl⟩⟩⟩)
    exact ⟨by simp [PTX.next, hat.1]; decide, hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1,
      hat.2.2.2.2.2⟩
  · refine stepAt_of_tau Shard5.code_store_15 rfl rfl fun {t e u} hat _ hf => ?_
    obtain ⟨-, rfl⟩ := fires_mem_store_cont rfl rfl rfl rfl rfl rfl hat.2.2.1 hf
    refine .inl (.inr ⟨D.mk' .finarr v, PTX.next t, rfl, .refl, .inl ⟨?_, .inl ⟨rfl, rfl, rfl⟩⟩⟩)
    exact ⟨by simp [PTX.next, hat.1]; decide, hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1,
      hat.2.2.2.2.2⟩

theorem stepAt_stat {p : Params} {L : Launch} {g : Nat} (pl : Bool) (v : V) :
    StepAtL (code p L g) (D.mk' (.stat pl) v) := by
  cases pl
  · refine stepAt_of_tau Shard5.code_store_12 rfl rfl fun {t e u} hat _ hf => ?_
    obtain ⟨-, rfl⟩ := fires_mem_store_cont rfl rfl rfl rfl rfl rfl hat.2.2.1 hf
    refine .inl (.inr ⟨D.mk' (.narr .bias) v, PTX.next t, rfl, .refl,
      .inl ⟨?_, .inl ⟨rfl, rfl, rfl⟩⟩⟩)
    have hsr := hat.2.2.2.2.2
    refine ⟨by simp [PTX.next, hat.1]; decide, hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1,
      hsr.1, hsr.2.1, hsr.2.2.1, hsr.2.2.2.1, hsr.2.2.2.2.1, ?_⟩
    exact biasRegs_frame hsr.2.2.2.2.2 (by dsimp only [D.mk']; decide) fun _ _ => rfl
  · refine stepAt_of_tau Shard5.code_store_13 rfl rfl fun {t e u} hat _ hf => ?_
    obtain ⟨-, rfl⟩ := fires_mem_store_cont rfl rfl rfl rfl rfl rfl hat.2.2.1 hf
    refine .inl (.inr ⟨D.mk' (.narr .plain) v, PTX.next t, rfl, .refl,
      .inl ⟨?_, .inl ⟨rfl, rfl, rfl⟩⟩⟩)
    have hsr := hat.2.2.2.2.2
    refine ⟨by simp [PTX.next, hat.1]; decide, hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1,
      hsr.1, hsr.2.1, hsr.2.2.1, ?_⟩
    exact plainRegs_frame hsr.2.2.2 (by dsimp only [D.mk']; decide) fun _ _ => rfl

theorem stepAt_pws {p : Params} {L : Launch} {g : Nat}
    (r : Rd) (v : V) : StepAtL (code p L g) (D.mk' (.pws r) v) := by
  have hm : ∀ t, readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := fun _ => by
    pcc_close [readBits, truncBits, pure, Except.pure]
  have hmem : electMember (BitVec.ofNat 64 (2 ^ 32 - 1)).toNat (laneOf L g) := by
    have hlt : laneOf L g < 32 := Nat.mod_lt _ (by decide)
    generalize laneOf L g = l at hlt ⊢
    interval_cases l <;> decide
  cases r
  · refine stepAt_of_tau Shard4.code_bar_6 rfl rfl fun {t e u} hat _ hf => ?_
    obtain ⟨_, _, ho⟩ := site_warp_bar Shard4.code_bar_6 Shard4.code_bar_6 (hm t) hmem hf
    obtain rfl := Option.some.inj ho.symm
    have hsr := hat.2.2.2.2.2
    refine .inl (.inr ⟨D.mk' (.pel .first) v, PTX.next t, rfl, .refl,
      .inl ⟨⟨by simp [PTX.next, hat.1]; decide, hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1,
        hsr.1, hsr.2.1, hsr.2.2.1,
        tileRegs_frame hsr.2.2.2.1 (by dsimp only [D.mk']; decide) (fun _ _ => rfl),
        p1Regs_frame hsr.2.2.2.2 (by dsimp only [D.mk']; decide) (fun _ _ => rfl)⟩,
        .inl ⟨rfl, rfl, rfl⟩⟩⟩)
  · refine stepAt_of_tau Shard5.code_bar_9 rfl rfl fun {t e u} hat _ hf => ?_
    obtain ⟨_, _, ho⟩ := site_warp_bar Shard5.code_bar_9 Shard5.code_bar_9 (hm t) hmem hf
    obtain rfl := Option.some.inj ho.symm
    have hsr := hat.2.2.2.2.2
    refine .inl (.inr ⟨D.mk' (.pel .bias) v, PTX.next t, rfl, .refl,
      .inl ⟨⟨by simp [PTX.next, hat.1]; decide, hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1,
        hsr.1, hsr.2.1, hsr.2.2.1, hsr.2.2.2.1, hsr.2.2.2.2.1,
        biasRegs_frame hsr.2.2.2.2.2 (by dsimp only [D.mk']; decide) (fun _ _ => rfl)⟩,
        .inl ⟨rfl, rfl, rfl⟩⟩⟩)
  · refine stepAt_of_tau Shard5.code_bar_11 rfl rfl fun {t e u} hat _ hf => ?_
    obtain ⟨_, _, ho⟩ := site_warp_bar Shard5.code_bar_11 Shard5.code_bar_11 (hm t) hmem hf
    obtain rfl := Option.some.inj ho.symm
    have hsr := hat.2.2.2.2.2
    refine .inl (.inr ⟨D.mk' (.pel .plain) v, PTX.next t, rfl, .refl,
      .inl ⟨⟨by simp [PTX.next, hat.1]; decide, hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1,
        hsr.1, hsr.2.1, hsr.2.2.1,
        plainRegs_frame hsr.2.2.2 (by dsimp only [D.mk']; decide) (fun _ _ => rfl)⟩,
        .inl ⟨rfl, rfl, rfl⟩⟩⟩)

/-! ### Family B: All 32 bias loads `.bld b c` (`b : Bool`, `c : Fin 16`) -/

private theorem bld_meta_ok :
    (List.finRange 16).all (fun c =>
      (match bldInstr false c with
       | ⟨none, .mem a⟩ =>
         (a.rule == some .threadAccess) && (a.locSpace? == some .shared) &&
         (match a.addr.base with | .reg _ _ => true | _ => false) &&
         (a.kind == .load) && (a.sem == .weak) && (a.regs.length == 4) &&
         a.regs.all (fun r => !kFirstAll.contains r) &&
         checkCtlSkip Shard4.shardCode Shard4.basePc ((Site.bld false c).pc + 1)
           ((if c.val = 15 then Site.fence false else Site.bld false (c + 1)).pc) kFirstAll
       | _ => false) &&
      (match bldInstr true c with
       | ⟨none, .mem a⟩ =>
         (a.rule == some .threadAccess) && (a.locSpace? == some .shared) &&
         (match a.addr.base with | .reg _ _ => true | _ => false) &&
         (a.kind == .load) && (a.sem == .weak) && (a.regs.length == 4) &&
         a.regs.all (fun r => !kBiasAll.contains r) &&
         checkCtlSkip Shard4.shardCode Shard4.basePc ((Site.bld true c).pc + 1)
           ((if c.val = 15 then Site.fence true else Site.bld true (c + 1)).pc) kBiasAll
       | _ => false)) = true := by decide +kernel

theorem stepAt_bld {p : Params} {L : Launch} {g : Nat} (b : Bool) (c : Fin 16)
    (v : V) (k : Fin 4) (acc : List Value) :
    StepAtL (code p L g) ⟨.bld b c, v, k, acc⟩ := by
  have hcode := bldInstr_code b c
  have hmeta := fin_all_of_check bld_meta_ok c
  simp only [Bool.and_eq_true] at hmeta
  have hmb : match bldInstr b c with
      | ⟨none, .mem a⟩ =>
        a.rule = some .threadAccess ∧ a.locSpace? = some .shared ∧
        (∃ br bw, a.addr.base = .reg br bw) ∧ a.kind = .load ∧ a.sem = .weak ∧
        a.regs.length = 4 ∧
        a.regs.all (fun r => !(if b then kBiasAll else kFirstAll).contains r) = true ∧
        checkCtlSkip Shard4.shardCode Shard4.basePc ((Site.bld b c).pc + 1)
          ((if c.val = 15 then Site.fence b else Site.bld b (c + 1)).pc)
          (if b then kBiasAll else kFirstAll) = true
      | _ => False := by
    cases b
    · have h := hmeta.1
      cases hbi : bldInstr false c with
      | mk gd op =>
        rw [hbi] at h; cases gd <;> try contradiction
        cases op <;> try contradiction
        rename_i a
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        refine ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, ?_, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
        cases hab : a.addr.base <;> simp [hab] at h
        exact ⟨_, _, rfl⟩
    · have h := hmeta.2
      cases hbi : bldInstr true c with
      | mk gd op =>
        rw [hbi] at h; cases gd <;> try contradiction
        cases op <;> try contradiction
        rename_i a
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        refine ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, ?_, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
        cases hab : a.addr.base <;> simp [hab] at h
        exact ⟨_, _, rfl⟩
  cases hbi : bldInstr b c with
  | mk gd op =>
    rw [hbi] at hmb hcode
    cases gd with
    | some _ => cases hmb
    | none =>
      cases op with
      | mem a =>
        obtain ⟨hrule, hsp, ⟨br, bw, hbase⟩, hkind, hsem, hlen, hdisj, hskip⟩ := hmb
        have hloc : (Op.mem a).isLocal = false := by
          have : a.space ≠ some .param := by
            intro hpar; simp [MemAccess.locSpace?, hpar] at hsp
          simp [Op.isLocal, this]
        have hnc := bldInstr_isLoad b c; rw [hbi] at hnc
        refine stepAt_of_tau hcode hloc rfl fun {t e u} hat hi hf => ?_
        obtain ⟨_, bs, he, hu⟩ := fires_mem_load_cont hrule hsp hbase hkind hsem hnc.2.1 hf
        subst hu
        simp only [afterLoad, hat.2.2.1, hat.2.2.2.1, hlen]
        cases hrb : rebuild 3 bs with
        | error f =>
          refine .inr ⟨by simp [succ, he, hrb], ⟨_, f, .refl, by simp [out]⟩⟩
        | ok x =>
          by_cases hk3 : k.val < 3
          · have hk1 : k.val + 1 < 4 := by omega
            have hkv : (k + 1).val = k.val + 1 := by
              rw [Fin.val_add]; simp only [Fin.val_one]; omega
            simp only [hk1, ↓reduceIte]
            refine .inl (.inr ⟨⟨.bld b c, v, k + 1, acc ++ [x]⟩,
              { t with sub := k.val + 1, acc := acc ++ [x] },
              by simp [succ, he, hrb, hk3], .refl, .inl ⟨?_, ?_⟩⟩)
            · exact ⟨hat.1, hat.2.1, hkv.symm, rfl, hat.2.2.2.2.1, hat.2.2.2.2.2⟩
            · simp only [Inv] at hi ⊢; simp [hi, hkv]
          · have hk1 : ¬ (k.val + 1 < 4) := by omega
            simp only [hk1, ↓reduceIte]
            have hbase_le : Shard4.basePc ≤ (Site.bld b c).pc + 1 := by
              cases b <;> fin_cases c <;> decide
            have hdisj' : ∀ r ∈ (if b then kBiasAll else kFirstAll), r ∉ a.regs := by
              intro r hr hmem
              have := List.all_eq_true.mp hdisj r hmem
              rw [List.contains_iff_mem.mpr hr] at this; cases this
            have hskel := setRegs_skel t a.regs (acc ++ [x])
            refine stepTo (d' := D.mk' (if c.val = 15 then .fence b else .bld b (c + 1)) v)
              (by simp [succ, he, hrb, hk3]) ?_
            refine ctlSkip_good Shard4.shardCode_ok hbase_le hskip
              (by simp [hat.1]) (hskel.2.1.trans hat.2.1) rfl rfl
              fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
            have hkeep : ∀ r ∈ (if b then kBiasAll else kFirstAll), t1.regs r = t.regs r := by
              intro r hr
              exact (hreg1 r hr).trans (setRegs_get_not_mem t a.regs _ r (hdisj' r hr))
            refine ⟨t1, .refl, .inl ⟨⟨hpc1, hf1, hs1, ha1, ?_, ?_⟩, ?_⟩⟩
            · exact startRegs_frame hat.2.2.2.2.1 fun r hr => hkeep r (by
                cases b <;> simp [kFirstAll, kBiasAll, hr])
            · have hsr := hat.2.2.2.2.2
              cases b
              · have hgap : ∀ d ∈ [3424, 3445, 3480, 3582, 3589, 3592],
                    d < (if c.val = 15 then Site.fence false else Site.bld false (c + 1)).pc →
                    d < (Site.bld false c).pc := by fin_cases c <;> decide
                have hst := stageRegs_frame hsr.2.2.1 fun r hr =>
                  hkeep r (by simp [kFirstAll, hr])
                have hti := tileRegs_frame hsr.2.2.2 hgap (fun r hr =>
                  hkeep r (by simp [kFirstAll, hr])) (by fin_cases c <;> simp [Site.pc])
                have h1215 : t1.regs (dstAt 3104) = some (w32 (laneW L g)) := by
                  rw [rS4_eq.1]; exact (hkeep 1215 (by simp [kFirstAll])).trans (by
                    simpa [rS4_eq] using hsr.1)
                have h441 : t1.regs (dstAt 3117) = some (.pred (skipFirst p L g)) := by
                  rw [rS4_eq.2.1]; exact (hkeep 441 (by simp [kFirstAll])).trans (by
                    simpa [rS4_eq] using hsr.2.1)
                split <;> rename_i hc <;> exact ⟨h1215, h441, hst, by simpa [hc] using hti⟩
              · have hgap : ∀ d ∈ [5180, 5188, 5270, 5277, 5535, 5681, 6307, 6531, 6551, 6557],
                    d < (if c.val = 15 then Site.fence true else Site.bld true (c + 1)).pc →
                    d < (Site.bld true c).pc := by fin_cases c <;> decide
                have hbi := biasRegs_frame hsr.2.2.2.2.2 hgap (fun r hr =>
                  hkeep r (by simp [kBiasAll, hr])) (by fin_cases c <;> simp [Site.pc])
                  (by fin_cases c <;> simp [Site.pc])
                have h1215 : t1.regs (dstAt 3104) = some (w32 (laneW L g)) := by
                  rw [rS4_eq.1]; exact (hkeep 1215 (by simp [kBiasAll])).trans (by
                    simpa [rS4_eq] using hsr.1)
                have h441 : t1.regs (dstAt 3117) = some (.pred (skipFirst p L g)) := by
                  rw [rS4_eq.2.1]; exact (hkeep 441 (by simp [kBiasAll])).trans (by
                    simpa [rS4_eq] using hsr.2.1)
                have h5127 : t1.regs (dstAt 3282) = some (w32 (nbW L g)) := by
                  rw [rS4_eq.2.2.2.2.2.2.2.2.2.2.2.2.1]
                  exact (hkeep 5127 (by simp [kBiasAll])).trans (by simpa [rS4_eq] using hsr.2.2.1)
                have h1226 : t1.regs (dstAt 3398) = some (w32 (r166 p L g v)) := by
                  rw [rS4b_eq.2.2.2.2.2.2.2.2.1]
                  exact (hkeep 1226 (by simp [kBiasAll])).trans (by
                    simpa [rS4b_eq] using hsr.2.2.2.1)
                have h1229 : t1.regs (dstAt 3423) = some (w32 (r169 p L g v)) := by
                  rw [rS4b_eq.2.2.2.2.2.2.2.2.2.2.1]
                  exact (hkeep 1229 (by simp [kBiasAll])).trans (by
                    simpa [rS4b_eq] using hsr.2.2.2.2.1)
                split <;> rename_i hc <;>
                  exact ⟨h1215, h441, h5127, h1226, h1229, by simpa [hc] using hbi⟩
            · exact inv_mk _ (by split <;> rfl)
      | _ => cases hmb

/-! ### Family C: All 12 `sld r c` and 4 `sldw c` -/

private theorem sld_plain_meta_ok :
    (List.finRange 4).all (fun c =>
      match sldInstr .plain c with
      | ⟨none, .tcLd ds _ .s32x32b none⟩ => ds.all (fun r => !kPlainAll.contains r)
      | _ => false) = true := by decide +kernel

theorem stepAt_sld_plain {p : Params} {L : Launch} {g : Nat} (c : Fin 4) (v : V) :
    StepAtL (code p L g) (D.mk' (.sld .plain c) v) := by
  have hcode := sldInstr_code .plain c
  have hmeta := fin_all_of_check sld_plain_meta_ok c
  cases hsi : sldInstr .plain c with
  | mk gd op =>
    rw [hsi] at hmeta hcode
    cases gd <;> try contradiction
    cases op <;> try contradiction
    rename_i ds ta sh red
    cases sh <;> try contradiction
    cases red <;> try contradiction
    refine stepAt_of_tau hcode rfl rfl fun {t e u} hat _ hf => ?_
    have hcont := fires_tcLd_cont (fun _ h => by cases h) hf
    have hwt : Assumptions.all.any (·.tcLdWait t.pc) = true := by
      rw [hat.1]; exact tcLdWait_plain c
    simp only [hwt, hat.2.2.1, ↓reduceIte] at hcont
    obtain ⟨_, vals, _, he, rfl⟩ := hcont
    have hdisj : ∀ r ∈ kPlainAll, r ∉ ds := fun r hr hm => by
      have := List.all_eq_true.mp hmeta r hm
      rw [List.contains_iff_mem.mpr hr] at this; cases this
    have hskel := setRegs_skel (PTX.next t) ds vals
    have hsr := hat.2.2.2.2.2
    refine .inl (.inr ⟨⟨.sldw c, v, 1, []⟩, _, by simp [succ, he], .refl,
      .inl ⟨⟨hat.1, hskel.2.1.trans hat.2.1, rfl, hskel.2.2.2.trans hat.2.2.2.1, ?_, ?_⟩,
        .inr ⟨rfl, rfl⟩⟩⟩)
    · exact startRegs_frame hat.2.2.2.2.1 fun r hr =>
        setRegs_get_not_mem (PTX.next t) ds _ r (hdisj r (by simp [kPlainAll, hr]))
    · refine ⟨?_, ?_, ?_, plainRegs_frame hsr.2.2.2 (fun _ _ h => h) fun r hr =>
        setRegs_get_not_mem (PTX.next t) ds _ r (hdisj r (by simp [kPlainAll, hr]))⟩
      · rw [rS4_eq.1]
        exact (setRegs_get_not_mem (PTX.next t) ds _ 1215 (hdisj 1215 (by simp [kPlainAll]))).trans
          (by simpa [PTX.next, rS4_eq] using hsr.1)
      · rw [rS4_eq.2.1]
        exact (setRegs_get_not_mem (PTX.next t) ds _ 441 (hdisj 441 (by simp [kPlainAll]))).trans
          (by simpa [PTX.next, rS4_eq] using hsr.2.1)
      · rw [rS4_eq.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact (setRegs_get_not_mem (PTX.next t) ds _ 5127 (hdisj 5127 (by simp [kPlainAll]))).trans
          (by simpa [PTX.next, rS4_eq] using hsr.2.2.1)

/-! ### Family D: All 12 `pst r q` and 6 `pwst r k` -/

private theorem pst_meta_ok :
    (List.finRange 4).all (fun q =>
      (match pstInstr .first q with
       | ⟨none, .tcSt _ _ _⟩ =>
         checkCtlSkip Shard4.shardCode Shard4.basePc ((Site.pst .first q).pc + 1)
           (pstNext .first q).pc kFirstAll
       | _ => false) &&
      (match pstInstr .bias q with
       | ⟨none, .tcSt _ _ _⟩ =>
         checkCtlSkip Shard5.shardCode Shard5.basePc ((Site.pst .bias q).pc + 1)
           (pstNext .bias q).pc kBiasAll
       | _ => false) &&
      (match pstInstr .plain q with
       | ⟨none, .tcSt _ _ _⟩ =>
         checkCtlSkip Shard5.shardCode Shard5.basePc ((Site.pst .plain q).pc + 1)
           (pstNext .plain q).pc kPlainAll
       | _ => false)) = true := by decide +kernel

theorem stepAt_pst {p : Params} {L : Launch} {g : Nat} (r : Rd) (q : Fin 4)
    (v : V) (k : Fin 4) (acc : List Value) :
    StepAtL (code p L g) ⟨.pst r q, v, k, acc⟩ := by
  have hcode := pstInstr_code r q
  have hmeta := fin_all_of_check pst_meta_ok q
  simp only [Bool.and_eq_true] at hmeta
  cases r
  · have hm := hmeta.1.1
    cases hpi : pstInstr .first q with
    | mk gd op =>
      rw [hpi] at hm hcode
      cases gd <;> try contradiction
      cases op <;> try contradiction
      refine stepAt_of_tau hcode rfl rfl fun {t e u} hat hi hf => ?_
      have hcont := fires_tcSt_cont hf
      have hwt : Assumptions.all.any (·.tcStWaitLd t.pc) = (Site.pst .first q).delayed := by
        rw [hat.1]; exact tcStWaitLd_pst .first q
      rw [hwt, hat.2.2.1] at hcont
      by_cases hd0 : (Site.pst .first q).delayed = true ∧ k = 0
      · obtain ⟨hdel, rfl⟩ := hd0
        have hq0 : q = 0 := by fin_cases q <;> simp [Site.delayed] at hdel ⊢
        subst hq0
        simp only [hdel, Fin.val_zero, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hcont
        obtain ⟨_, rfl⟩ := hcont
        have ha0 : acc = [] := by
          simp only [Inv, midOk] at hi
          rcases hi with ⟨_, ha0, _⟩ | ⟨hk1, _⟩
          · exact ha0
          · cases hk1
        exact .inl (.inr ⟨⟨.pst .first 0, v, 1, []⟩, { t with sub := 1 },
          by simp [succ, ha0], .refl,
          .inl ⟨⟨hat.1, hat.2.1, rfl, by rw [hat.2.2.2.1, ha0],
            hat.2.2.2.2.1, hat.2.2.2.2.2⟩, .inr ⟨rfl, rfl⟩⟩⟩)
      · have hcond : ((Site.pst .first q).delayed && (k.val == 0)) = false := by
          cases hdel : (Site.pst .first q).delayed
          · rfl
          · have hkn : k.val ≠ 0 := fun h0 => hd0 ⟨hdel, Fin.ext h0⟩
            simp [beq_false_of_ne hkn]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hcont
        obtain ⟨_, rfl⟩ := hcont
        have hnext : succ p L g ⟨.pst .first q, v, k, acc⟩ e =
            some (some (D.mk' (pstNext .first q) v)) := by
          fin_cases q
          · have hkn : k ≠ 0 := fun h0 => hd0 ⟨rfl, h0⟩
            simp [succ, hkn, pstNext]
          · rfl
          · rfl
          · rfl
        have hpc_u : (if (Site.pst .first q).delayed = true then { PTX.next t with sub := 0 }
            else PTX.next t).pc = (Site.pst .first q).pc + 1 := by
          split_ifs <;> simp [PTX.next, hat.1]
        have hf_u : (if (Site.pst .first q).delayed = true then { PTX.next t with sub := 0 }
            else PTX.next t).fault = none := by
          split_ifs <;> exact hat.2.1
        have hs_u : (if (Site.pst .first q).delayed = true then { PTX.next t with sub := 0 }
            else PTX.next t).sub = 0 := by
          split_ifs
          · rfl
          · rename_i hnw
            have hk0 : k = 0 := by
              simp only [Inv, midOk] at hi
              rcases hi with ⟨hk0, _, _⟩ | hm'
              · exact hk0
              · fin_cases q <;> simp [Site.delayed] at hnw hm'
            rw [PTX.next, hat.2.2.1, hk0]; rfl
        have ha_u : (if (Site.pst .first q).delayed = true then { PTX.next t with sub := 0 }
            else PTX.next t).acc = [] := by
          have ha0 : acc = [] := by
            simp only [Inv, midOk] at hi
            rcases hi with ⟨_, ha0, _⟩ | hm'
            · exact ha0
            · fin_cases q <;> simp at hm'; exact hm'.2
          split_ifs <;> simp [PTX.next, hat.2.2.2.1, ha0]
        have hreg_u : ∀ r, (if (Site.pst .first q).delayed = true then
            { PTX.next t with sub := 0 } else PTX.next t).regs r = t.regs r := fun r => by
          split_ifs <;> rfl
        refine stepTo hnext ?_
        refine ctlSkip_good Shard4.shardCode_ok (by fin_cases q <;> decide) hm
          hpc_u hf_u hs_u ha_u fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
        have hsr := hat.2.2.2.2.2
        have hreg_eq : ∀ r ∈ kFirstAll, t1.regs r = t.regs r := fun r hr =>
          (hreg1 r hr).trans (hreg_u r)
        have hgapT : ∀ d ∈ [3424, 3445, 3480, 3582, 3589, 3592],
            d < (pstNext .first q).pc → d < (Site.pst .first q).pc := by fin_cases q <;> decide
        have hgapP : ∀ d ∈ [4846, 4866, 4873],
            d < (pstNext .first q).pc → d < (Site.pst .first q).pc := by fin_cases q <;> decide
        refine ⟨t1, .refl, .inl ⟨⟨hpc1, hf1, hs1, ha1,
          startRegs_frame hat.2.2.2.2.1 (fun r' hr' => hreg_eq r' (by simp [kFirstAll, hr'])), ?_⟩,
          inv_mk _ (by fin_cases q <;> rfl)⟩⟩
        have h1215 : t1.regs (dstAt 3104) = some (w32 (laneW L g)) := by
          rw [rS4_eq.1]
          exact (hreg_eq 1215 (by simp [kFirstAll])).trans (by simpa [rS4_eq] using hsr.1)
        have h441 : t1.regs (dstAt 3117) = some (.pred (skipFirst p L g)) := by
          rw [rS4_eq.2.1]
          exact (hreg_eq 441 (by simp [kFirstAll])).trans (by simpa [rS4_eq] using hsr.2.1)
        have hst := stageRegs_frame hsr.2.2.1 fun r' hr' => hreg_eq r' (by simp [kFirstAll, hr'])
        have hti := tileRegs_frame hsr.2.2.2.1 hgapT (fun r' hr' =>
          hreg_eq r' (by simp [kFirstAll, hr'])) (by fin_cases q <;> simp [Site.pc, Rd.pc, pstNext])
        have hp1 := p1Regs_frame hsr.2.2.2.2 hgapP (fun r' hr' =>
          hreg_eq r' (by simp [kFirstAll, hr'])) (by fin_cases q <;> simp [Site.pc, Rd.pc, pstNext])
        fin_cases q <;> exact ⟨h1215, h441, hst, hti, hp1⟩
  · have hm := hmeta.1.2
    cases hpi : pstInstr .bias q with
    | mk gd op =>
      rw [hpi] at hm hcode
      cases gd <;> try contradiction
      cases op <;> try contradiction
      refine stepAt_of_tau hcode rfl rfl fun {t e u} hat hi hf => ?_
      have hcont := fires_tcSt_cont hf
      have hwt : Assumptions.all.any (·.tcStWaitLd t.pc) = (Site.pst .bias q).delayed := by
        rw [hat.1]; exact tcStWaitLd_pst .bias q
      rw [hwt, hat.2.2.1] at hcont
      by_cases hd0 : (Site.pst .bias q).delayed = true ∧ k = 0
      · obtain ⟨hdel, rfl⟩ := hd0
        have hq0 : q = 0 := by fin_cases q <;> simp [Site.delayed] at hdel ⊢
        subst hq0
        simp only [hdel, Fin.val_zero, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hcont
        obtain ⟨_, rfl⟩ := hcont
        have ha0 : acc = [] := by
          simp only [Inv, midOk] at hi
          rcases hi with ⟨_, ha0, _⟩ | ⟨hk1, _⟩
          · exact ha0
          · cases hk1
        exact .inl (.inr ⟨⟨.pst .bias 0, v, 1, []⟩, { t with sub := 1 },
          by simp [succ, ha0], .refl,
          .inl ⟨⟨hat.1, hat.2.1, rfl, by rw [hat.2.2.2.1, ha0],
            hat.2.2.2.2.1, hat.2.2.2.2.2⟩, .inr ⟨rfl, rfl⟩⟩⟩)
      · have hcond : ((Site.pst .bias q).delayed && (k.val == 0)) = false := by
          cases hdel : (Site.pst .bias q).delayed
          · rfl
          · have hkn : k.val ≠ 0 := fun h0 => hd0 ⟨hdel, Fin.ext h0⟩
            simp [beq_false_of_ne hkn]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hcont
        obtain ⟨_, rfl⟩ := hcont
        have hnext : succ p L g ⟨.pst .bias q, v, k, acc⟩ e =
            some (some (D.mk' (pstNext .bias q) v)) := by
          fin_cases q
          · have hkn : k ≠ 0 := fun h0 => hd0 ⟨rfl, h0⟩
            simp [succ, hkn, pstNext]
          · rfl
          · rfl
          · rfl
        have hpc_u : (if (Site.pst .bias q).delayed = true then { PTX.next t with sub := 0 }
            else PTX.next t).pc = (Site.pst .bias q).pc + 1 := by
          split_ifs <;> simp [PTX.next, hat.1]
        have hf_u : (if (Site.pst .bias q).delayed = true then { PTX.next t with sub := 0 }
            else PTX.next t).fault = none := by
          split_ifs <;> exact hat.2.1
        have hs_u : (if (Site.pst .bias q).delayed = true then { PTX.next t with sub := 0 }
            else PTX.next t).sub = 0 := by
          split_ifs
          · rfl
          · rename_i hnw
            have hk0 : k = 0 := by
              simp only [Inv, midOk] at hi
              rcases hi with ⟨hk0, _, _⟩ | hm'
              · exact hk0
              · fin_cases q <;> simp [Site.delayed] at hnw hm'
            rw [PTX.next, hat.2.2.1, hk0]; rfl
        have ha_u : (if (Site.pst .bias q).delayed = true then { PTX.next t with sub := 0 }
            else PTX.next t).acc = [] := by
          have ha0 : acc = [] := by
            simp only [Inv, midOk] at hi
            rcases hi with ⟨_, ha0, _⟩ | hm'
            · exact ha0
            · fin_cases q <;> simp at hm'; exact hm'.2
          split_ifs <;> simp [PTX.next, hat.2.2.2.1, ha0]
        have hreg_u : ∀ r, (if (Site.pst .bias q).delayed = true then
            { PTX.next t with sub := 0 } else PTX.next t).regs r = t.regs r := fun r => by
          split_ifs <;> rfl
        refine stepTo hnext ?_
        refine ctlSkip_good Shard5.shardCode_ok (by fin_cases q <;> decide) hm
          hpc_u hf_u hs_u ha_u fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
        have hsr := hat.2.2.2.2.2
        have hreg_eq : ∀ r ∈ kBiasAll, t1.regs r = t.regs r := fun r hr =>
          (hreg1 r hr).trans (hreg_u r)
        have hgap : ∀ d ∈ [5180, 5188, 5270, 5277, 5535, 5681, 6307, 6531, 6551, 6557],
            d < (pstNext .bias q).pc → d < (Site.pst .bias q).pc := by fin_cases q <;> decide
        refine ⟨t1, .refl, .inl ⟨⟨hpc1, hf1, hs1, ha1,
          startRegs_frame hat.2.2.2.2.1 (fun r' hr' => hreg_eq r' (by simp [kBiasAll, hr'])), ?_⟩,
          inv_mk _ (by fin_cases q <;> rfl)⟩⟩
        have h1215 : t1.regs (dstAt 3104) = some (w32 (laneW L g)) := by
          rw [rS4_eq.1]
          exact (hreg_eq 1215 (by simp [kBiasAll])).trans (by simpa [rS4_eq] using hsr.1)
        have h441 : t1.regs (dstAt 3117) = some (.pred (skipFirst p L g)) := by
          rw [rS4_eq.2.1]
          exact (hreg_eq 441 (by simp [kBiasAll])).trans (by simpa [rS4_eq] using hsr.2.1)
        have h5127 : t1.regs (dstAt 3282) = some (w32 (nbW L g)) := by
          rw [rS4_eq.2.2.2.2.2.2.2.2.2.2.2.2.1]
          exact (hreg_eq 5127 (by simp [kBiasAll])).trans (by simpa [rS4_eq] using hsr.2.2.1)
        have h1226 : t1.regs (dstAt 3398) = some (w32 (r166 p L g v)) := by
          rw [rS4b_eq.2.2.2.2.2.2.2.2.1]
          exact (hreg_eq 1226 (by simp [kBiasAll])).trans (by simpa [rS4b_eq] using hsr.2.2.2.1)
        have h1229 : t1.regs (dstAt 3423) = some (w32 (r169 p L g v)) := by
          rw [rS4b_eq.2.2.2.2.2.2.2.2.2.2.1]
          exact (hreg_eq 1229 (by simp [kBiasAll])).trans (by simpa [rS4b_eq] using hsr.2.2.2.2.1)
        have hbi := biasRegs_frame hsr.2.2.2.2.2 hgap (fun r' hr' =>
          hreg_eq r' (by simp [kBiasAll, hr'])) (by fin_cases q <;> simp [Site.pc, Rd.pc, pstNext])
          (by fin_cases q <;> simp [Site.pc, Rd.pc, pstNext])
        fin_cases q <;> exact ⟨h1215, h441, h5127, h1226, h1229, hbi⟩
  · have hm := hmeta.2
    cases hpi : pstInstr .plain q with
    | mk gd op =>
      rw [hpi] at hm hcode
      cases gd <;> try contradiction
      cases op <;> try contradiction
      refine stepAt_of_tau hcode rfl rfl fun {t e u} hat hi hf => ?_
      have hcont := fires_tcSt_cont hf
      have hwt : Assumptions.all.any (·.tcStWaitLd t.pc) = false := by
        rw [hat.1]; exact tcStWaitLd_pst .plain q
      simp only [hwt, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hcont
      obtain ⟨_, rfl⟩ := hcont
      have hk0 : k = 0 ∧ acc = [] := by
        simp only [Inv, midOk, or_false] at hi; exact ⟨hi.1, hi.2.1⟩
      refine stepTo rfl ?_
      refine ctlSkip_good Shard5.shardCode_ok (by fin_cases q <;> decide) hm
        (by simp [PTX.next, hat.1]) hat.2.1 (hat.2.2.1.trans (by rw [hk0.1]; rfl))
        (hat.2.2.2.1.trans hk0.2)
        fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
      have hsr := hat.2.2.2.2.2
      have hgap : ∀ d ∈ [6889, 7436, 7456, 7462],
          d < (pstNext .plain q).pc → d < (Site.pst .plain q).pc := by fin_cases q <;> decide
      refine ⟨t1, .refl, .inl ⟨⟨hpc1, hf1, hs1, ha1,
        startRegs_frame hat.2.2.2.2.1 (fun r' hr' => hreg1 r' (by simp [kPlainAll, hr'])), ?_⟩,
        inv_mk _ (by fin_cases q <;> rfl)⟩⟩
      have h1215 : t1.regs (dstAt 3104) = some (w32 (laneW L g)) := by
        rw [rS4_eq.1]
        exact (hreg1 1215 (by simp [kPlainAll])).trans (by simpa [PTX.next, rS4_eq] using hsr.1)
      have h441 : t1.regs (dstAt 3117) = some (.pred (skipFirst p L g)) := by
        rw [rS4_eq.2.1]
        exact (hreg1 441 (by simp [kPlainAll])).trans (by simpa [PTX.next, rS4_eq] using hsr.2.1)
      have h5127 : t1.regs (dstAt 3282) = some (w32 (nbW L g)) := by
        rw [rS4_eq.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact (hreg1 5127 (by simp [kPlainAll])).trans (by simpa [PTX.next, rS4_eq] using hsr.2.2.1)
      have hpl := plainRegs_frame hsr.2.2.2 hgap (fun r' hr' =>
        hreg1 r' (by simp [kPlainAll, hr'])) (by fin_cases q <;> simp [Site.pc, Rd.pc, pstNext])
      fin_cases q <;> exact ⟨h1215, h441, h5127, hpl⟩

/-! ### Remaining Family C: `sld .first`, `sld .bias`, `sldw` -/

private theorem sld_fb_meta_ok :
    (List.finRange 4).all (fun c =>
      (match sldInstr .first c with
       | ⟨none, .tcLd ds _ .s32x32b none⟩ => ds.all (fun r => !kFirstAll.contains r)
       | _ => false) &&
      (match sldInstr .bias c with
       | ⟨none, .tcLd ds _ .s32x32b none⟩ => ds.all (fun r => !kBiasAll.contains r)
       | _ => false)) = true := by decide +kernel

theorem stepAt_sld_first {p : Params} {L : Launch} {g : Nat} (c : Fin 4) (v : V) :
    StepAtL (code p L g) (D.mk' (.sld .first c) v) := by
  have hcode := sldInstr_code .first c
  have hmeta := (Bool.and_eq_true _ _).mp (fin_all_of_check sld_fb_meta_ok c) |>.1
  cases hsi : sldInstr .first c with
  | mk gd op =>
    rw [hsi] at hmeta hcode
    cases gd <;> try contradiction
    cases op <;> try contradiction
    rename_i ds ta sh red
    cases sh <;> try contradiction
    cases red <;> try contradiction
    refine stepAt_of_tau hcode rfl rfl fun {t e u} hat _ hf => ?_
    have hcont := fires_tcLd_cont (fun _ h => by cases h) hf
    have hwt : Assumptions.all.any (·.tcLdWait t.pc) = false := by
      rw [hat.1]; exact tcLdWait_first_bias .first c (by decide)
    simp only [hwt, Bool.false_eq_true, ↓reduceIte] at hcont
    obtain ⟨_, vals, _, he, rfl⟩ := hcont
    have hdisj : ∀ r ∈ kFirstAll, r ∉ ds := fun r hr hm => by
      have := List.all_eq_true.mp hmeta r hm
      rw [List.contains_iff_mem.mpr hr] at this; cases this
    have hskel := setRegs_skel (PTX.next t) ds vals
    have hsr := hat.2.2.2.2.2
    refine stepTo (d' := D.mk' (if c.val = 3 then .wb false else .sld .first (c + 1)) v)
      (by simp [succ, he, afterLoads]) ?_
    fin_cases c <;> dsimp only at hat hsr ⊢
    · -- c = 0: ctlSkip 3429..3445 then ori 3445 (r2913 = ori tmS 32)
      refine ctlSkip_good Shard4.shardCode_ok (lo := 3429) (hi := 3445) (keep := kFirstAll)
        (by decide) (by decide +kernel) (hskel.1.trans (by simp [PTX.next, hat.1]; decide))
        (hskel.2.1.trans hat.2.1) (hskel.2.2.1.trans hat.2.2.1) (hskel.2.2.2.trans hat.2.2.2.1)
        fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
      have hkeep : ∀ r ∈ kFirstAll, t1.regs r = t.regs r := fun r hr =>
        (hreg1 r hr).trans (setRegs_get_not_mem (PTX.next t) ds _ r (hdisj r hr))
      have htm : t1.regs 2788 = some (w32 (tmS L g)) := by
        exact (hkeep 2788 (by simp [kFirstAll, kStage])).trans
          (by simpa [rS4_eq] using hsr.2.2.1.2.2.2.2.2.2.2.1)
      cases t1; simp only at hpc1 hf1 hs1 ha1; subst hpc1 hf1 hs1 ha1
      refine run_good (checkCodeTable_drop_take 16 1 Paths4.path_entry_716_ok) ⟨_,
          by pcc_sm [Paths4.path_entry_716, execLocalA_core, htm, PTX.next, setReg,
              Function.update], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      · refine ⟨rfl, rfl, rfl, rfl,
          startRegs_frame hat.2.2.2.2.1 (fun r hr => by
            have := hkeep r (by simp [kFirstAll, hr]); simp [kStart] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simpa [Function.update] using this), ?_⟩
        refine ⟨by rw [rS4_eq.1]; simpa [Function.update] using
            (hkeep 1215 (by simp [kFirstAll])).trans (by simpa [rS4_eq] using hsr.1),
          by rw [rS4_eq.2.1]; simpa [Function.update] using
            (hkeep 441 (by simp [kFirstAll])).trans (by simpa [rS4_eq] using hsr.2.1),
          stageRegs_frame hsr.2.2.1 (fun r hr => by
            have hne : r ≠ 2913 := by
              simp [kStage, List.mem_map, List.mem_range] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                ⟨i, hi, rfl⟩ <;> omega
            simpa [Function.update, hne] using hkeep r (by simp [kFirstAll, hr])), ?_⟩
        have hti := tileRegs_frame hsr.2.2.2 (pc' := 3428)
            (by dsimp only [D.mk']; decide) fun r hr =>
          hkeep r (by simp [kFirstAll, hr])
        rcases hti with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, h10, h11, h12, h13⟩
        simp only [TileRegs, rS4b_eq] at *
        refine ⟨by simpa [Function.update] using h0, by simpa [Function.update] using h1,
          by simpa [Function.update] using h2, by simpa [Function.update] using h3,
          by simpa [Function.update] using h4, by simpa [Function.update] using h5,
          by simpa [Function.update] using h6, by simpa [Function.update] using h7,
          fun _ => ⟨by simpa [Function.update] using (h8 (by decide)).1,
            by simpa [Function.update] using (h8 (by decide)).2⟩,
          fun _ => by simp [Function.update, ori, w32, r32, i32, truncBits],
          fun hlt => absurd hlt (by decide), fun hlt => absurd hlt (by decide),
          fun hlt => absurd hlt (by decide), fun hlt => absurd hlt (by decide)⟩
    · -- c = 1: ctlSkip 3447..3463
      refine ctlSkip_good Shard4.shardCode_ok (lo := 3447) (hi := 3463) (keep := kFirstAll)
        (by decide) (by decide +kernel) (hskel.1.trans (by simp [PTX.next, hat.1]; decide))
        (hskel.2.1.trans hat.2.1) (hskel.2.2.1.trans hat.2.2.1) (hskel.2.2.2.trans hat.2.2.2.1)
        fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
      have hkeep : ∀ r ∈ kFirstAll, t1.regs r = t.regs r := fun r hr =>
        (hreg1 r hr).trans (setRegs_get_not_mem (PTX.next t) ds _ r (hdisj r hr))
      refine ⟨t1, .refl, .inl ⟨⟨hpc1, hf1, hs1, ha1,
        startRegs_frame hat.2.2.2.2.1 (fun r hr => hkeep r (by simp [kFirstAll, hr])),
        by rw [rS4_eq.1]; exact (hkeep 1215 (by simp [kFirstAll])).trans
            (by simpa [rS4_eq] using hsr.1),
        by rw [rS4_eq.2.1]; exact (hkeep 441 (by simp [kFirstAll])).trans
            (by simpa [rS4_eq] using hsr.2.1),
        stageRegs_frame hsr.2.2.1 (fun r hr => hkeep r (by simp [kFirstAll, hr])),
        tileRegs_frame hsr.2.2.2 (by dsimp only [D.mk']; decide)
            (fun r hr => hkeep r (by simp [kFirstAll, hr]))⟩,
        .inl ⟨rfl, rfl, rfl⟩⟩⟩
    · -- c = 2: ctlSkip 3464..3480 then ori 3480 (r2978 = ori tmS 96)
      refine ctlSkip_good Shard4.shardCode_ok (lo := 3464) (hi := 3480) (keep := kFirstAll)
        (by decide) (by decide +kernel) (hskel.1.trans (by simp [PTX.next, hat.1]; decide))
        (hskel.2.1.trans hat.2.1) (hskel.2.2.1.trans hat.2.2.1) (hskel.2.2.2.trans hat.2.2.2.1)
        fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
      have hkeep : ∀ r ∈ kFirstAll, t1.regs r = t.regs r := fun r hr =>
        (hreg1 r hr).trans (setRegs_get_not_mem (PTX.next t) ds _ r (hdisj r hr))
      have htm : t1.regs 2788 = some (w32 (tmS L g)) := by
        exact (hkeep 2788 (by simp [kFirstAll, kStage])).trans
          (by simpa [rS4_eq] using hsr.2.2.1.2.2.2.2.2.2.2.1)
      cases t1; simp only at hpc1 hf1 hs1 ha1; subst hpc1 hf1 hs1 ha1
      refine run_good (checkCodeTable_drop_take 16 1 Paths4.path_entry_718_ok) ⟨_,
          by pcc_sm [Paths4.path_entry_718, execLocalA_core, htm, PTX.next, setReg,
              Function.update], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      · refine ⟨rfl, rfl, rfl, rfl,
          startRegs_frame hat.2.2.2.2.1 (fun r hr => by
            have := hkeep r (by simp [kFirstAll, hr]); simp [kStart] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simpa [Function.update] using this), ?_⟩
        refine ⟨by rw [rS4_eq.1]; simpa [Function.update] using
            (hkeep 1215 (by simp [kFirstAll])).trans (by simpa [rS4_eq] using hsr.1),
          by rw [rS4_eq.2.1]; simpa [Function.update] using
            (hkeep 441 (by simp [kFirstAll])).trans (by simpa [rS4_eq] using hsr.2.1),
          stageRegs_frame hsr.2.2.1 (fun r hr => by
            have hne : r ≠ 2978 := by
              simp [kStage, List.mem_map, List.mem_range] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                ⟨i, hi, rfl⟩ <;> omega
            simpa [Function.update, hne] using hkeep r (by simp [kFirstAll, hr])), ?_⟩
        have hti := tileRegs_frame hsr.2.2.2 (pc' := 3463)
            (by dsimp only [D.mk']; decide) fun r hr =>
          hkeep r (by simp [kFirstAll, hr])
        rcases hti with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, _, h11, h12, h13⟩
        simp only [TileRegs, rS4b_eq] at *
        refine ⟨by simpa [Function.update] using h0, by simpa [Function.update] using h1,
          by simpa [Function.update] using h2, by simpa [Function.update] using h3,
          by simpa [Function.update] using h4, by simpa [Function.update] using h5,
          by simpa [Function.update] using h6, by simpa [Function.update] using h7,
          fun _ => ⟨by simpa [Function.update] using (h8 (by decide)).1,
            by simpa [Function.update] using (h8 (by decide)).2⟩,
          fun _ => by simpa [Function.update] using h9 (by decide),
          fun _ => by simp [Function.update, ori, w32, r32, i32, truncBits],
          fun hlt => absurd hlt (by decide), fun hlt => absurd hlt (by decide),
          fun hlt => absurd hlt (by decide)⟩
    · -- c = 3: ctlSkip 3482..3498
      refine ctlSkip_good Shard4.shardCode_ok (lo := 3482) (hi := 3498) (keep := kFirstAll)
        (by decide) (by decide +kernel) (hskel.1.trans (by simp [PTX.next, hat.1]; decide))
        (hskel.2.1.trans hat.2.1) (hskel.2.2.1.trans hat.2.2.1) (hskel.2.2.2.trans hat.2.2.2.1)
        fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
      have hkeep : ∀ r ∈ kFirstAll, t1.regs r = t.regs r := fun r hr =>
        (hreg1 r hr).trans (setRegs_get_not_mem (PTX.next t) ds _ r (hdisj r hr))
      refine ⟨t1, .refl, .inl ⟨⟨hpc1, hf1, hs1, ha1,
        startRegs_frame hat.2.2.2.2.1 (fun r hr => hkeep r (by simp [kFirstAll, hr])),
        by rw [rS4_eq.1]; exact (hkeep 1215 (by simp [kFirstAll])).trans
            (by simpa [rS4_eq] using hsr.1),
        by rw [rS4_eq.2.1]; exact (hkeep 441 (by simp [kFirstAll])).trans
            (by simpa [rS4_eq] using hsr.2.1),
        stageRegs_frame hsr.2.2.1 (fun r hr => hkeep r (by simp [kFirstAll, hr])),
        tileRegs_frame hsr.2.2.2 (by dsimp only [D.mk']; decide)
            (fun r hr => hkeep r (by simp [kFirstAll, hr]))⟩,
        .inl ⟨rfl, rfl, rfl⟩⟩⟩

theorem stepAt_sld_bias {p : Params} {L : Launch} {g : Nat} (c : Fin 4) (v : V) :
    StepAtL (code p L g) (D.mk' (.sld .bias c) v) := by
  have hcode := sldInstr_code .bias c
  have hmeta := (Bool.and_eq_true _ _).mp (fin_all_of_check sld_fb_meta_ok c) |>.2
  cases hsi : sldInstr .bias c with
  | mk gd op =>
    rw [hsi] at hmeta hcode
    cases gd <;> try contradiction
    cases op <;> try contradiction
    rename_i ds ta sh red
    cases sh <;> try contradiction
    cases red <;> try contradiction
    refine stepAt_of_tau hcode rfl rfl fun {t e u} hat _ hf => ?_
    have hcont := fires_tcLd_cont (fun _ h => by cases h) hf
    have hwt : Assumptions.all.any (·.tcLdWait t.pc) = false := by
      rw [hat.1]; exact tcLdWait_first_bias .bias c (by decide)
    simp only [hwt, Bool.false_eq_true, ↓reduceIte] at hcont
    obtain ⟨_, vals, _, he, rfl⟩ := hcont
    have hdisj : ∀ r ∈ kBiasAll, r ∉ ds := fun r hr hm => by
      have := List.all_eq_true.mp hmeta r hm
      rw [List.contains_iff_mem.mpr hr] at this; cases this
    have hskel := setRegs_skel (PTX.next t) ds vals
    have hsr := hat.2.2.2.2.2
    refine stepTo (d' := D.mk' (if c.val = 3 then .wb true else .sld .bias (c + 1)) v)
      (by simp [succ, he, afterLoads]) ?_
    by_cases hc3 : c.val < 3
    · have hskip : checkCtlSkip Shard4.shardCode Shard4.basePc ((Site.sld .bias c).pc + 1)
          ((Site.sld .bias (c + 1)).pc) kBiasAll = true := by
        fin_cases c <;> dsimp only at hc3 ⊢ <;> first | decide +kernel | omega
      have hne3 : c.val ≠ 3 := by omega
      simp only [hne3, ↓reduceIte]
      refine ctlSkip_good Shard4.shardCode_ok (by fin_cases c <;> decide) hskip
        (hskel.1.trans (by simp [PTX.next, hat.1])) (hskel.2.1.trans hat.2.1)
        (hskel.2.2.1.trans hat.2.2.1) (hskel.2.2.2.trans hat.2.2.2.1)
        fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
      have hkeep : ∀ r ∈ kBiasAll, t1.regs r = t.regs r := fun r hr =>
        (hreg1 r hr).trans (setRegs_get_not_mem (PTX.next t) ds _ r (hdisj r hr))
      have hgap : ∀ d ∈ [5180, 5188, 5270, 5277, 5535, 5681, 6307, 6531, 6551, 6557],
          d < (Site.sld .bias (c + 1)).pc → d < (Site.sld .bias c).pc := by
        fin_cases c <;> decide
      refine ⟨t1, .refl, .inl ⟨⟨hpc1, hf1, hs1, ha1,
        startRegs_frame hat.2.2.2.2.1 (fun r hr => hkeep r (by simp [kBiasAll, hr])),
        by rw [rS4_eq.1]; exact (hkeep 1215 (by simp [kBiasAll])).trans
            (by simpa [rS4_eq] using hsr.1),
        by rw [rS4_eq.2.1]; exact (hkeep 441 (by simp [kBiasAll])).trans
            (by simpa [rS4_eq] using hsr.2.1),
        by rw [rS4_eq.2.2.2.2.2.2.2.2.2.2.2.2.1]
           exact (hkeep 5127 (by simp [kBiasAll])).trans (by simpa [rS4_eq] using hsr.2.2.1),
        by rw [rS4b_eq.2.2.2.2.2.2.2.2.1]
           exact (hkeep 1226 (by simp [kBiasAll])).trans (by simpa [rS4b_eq] using hsr.2.2.2.1),
        by rw [rS4b_eq.2.2.2.2.2.2.2.2.2.2.1]
           exact (hkeep 1229 (by simp [kBiasAll])).trans (by simpa [rS4b_eq] using hsr.2.2.2.2.1),
        biasRegs_frame hsr.2.2.2.2.2 hgap (fun r hr => hkeep r (by simp [kBiasAll, hr]))
          (by fin_cases c <;> simp [Site.pc, Rd.pc]) (by fin_cases c <;> simp [Site.pc, Rd.pc])⟩,
        .inl ⟨rfl, rfl, rfl⟩⟩⟩
    · have hc_eq : c = 3 := Fin.ext (by omega)
      subst hc_eq
      refine ctlSkip_good Shard4.shardCode_ok (lo := 5164) (hi := 5180) (keep := kBiasAll)
        (by decide) (by decide +kernel) (hskel.1.trans (by simp [PTX.next, hat.1]; decide))
        (hskel.2.1.trans hat.2.1) (hskel.2.2.1.trans hat.2.2.1) (hskel.2.2.2.trans hat.2.2.2.1)
        fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
      have hkeep : ∀ r ∈ kBiasAll, t1.regs r = t.regs r := fun r hr =>
        (hreg1 r hr).trans (setRegs_get_not_mem (PTX.next t) ds _ r (hdisj r hr))
      have hsbs : t1.regs 4037 = some (w32 (sbS L g)) :=
        (hkeep 4037 (by simp [kBiasAll, kBias])).trans
          (by simpa [rS4c_eq] using hsr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      cases t1; simp only at hpc1 hf1 hs1 ha1; subst hpc1 hf1 hs1 ha1
      refine run_good (checkCodeTable_drop_take 16 1 Paths4.path_entry_760_ok) ⟨_,
          by pcc_sm [Paths4.path_entry_760, execLocalA_core, hsbs, PTX.next, setReg,
              Function.update], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      · refine ⟨rfl, rfl, rfl, rfl,
          startRegs_frame hat.2.2.2.2.1 (fun r hr => by
            have := hkeep r (by simp [kBiasAll, hr]); simp [kStart] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simpa [Function.update] using this),
          by rw [rS4_eq.1]; simpa [Function.update] using
            (hkeep 1215 (by simp [kBiasAll])).trans (by simpa [rS4_eq] using hsr.1),
          by rw [rS4_eq.2.1]; simpa [Function.update] using
            (hkeep 441 (by simp [kBiasAll])).trans (by simpa [rS4_eq] using hsr.2.1),
          by rw [rS4_eq.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa [Function.update] using
            (hkeep 5127 (by simp [kBiasAll])).trans (by simpa [rS4_eq] using hsr.2.2.1),
          by rw [rS4b_eq.2.2.2.2.2.2.2.2.1]; simpa [Function.update] using
            (hkeep 1226 (by simp [kBiasAll])).trans (by simpa [rS4b_eq] using hsr.2.2.2.1),
          by rw [rS4b_eq.2.2.2.2.2.2.2.2.2.2.1]; simpa [Function.update] using
            (hkeep 1229 (by simp [kBiasAll])).trans (by simpa [rS4b_eq] using hsr.2.2.2.2.1), ?_⟩
        have hbi := biasRegs_frame hsr.2.2.2.2.2 (pc' := 5163)
            (by dsimp only [D.mk']; decide) fun r hr =>
          hkeep r (by simp [kBiasAll, hr])
        rcases hbi with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
          h16, h17, h18, h19, _, _, _, _, _, _, _, _, _, _⟩
        simp only [BiasRegs, rS4b_eq, rS4c_eq, rS5_eq] at *
        refine ⟨by simpa [Function.update] using h0, by simpa [Function.update] using h1,
          by simpa [Function.update] using h2, by simpa [Function.update] using h3,
          by simpa [Function.update] using h4, by simpa [Function.update] using h5,
          by simpa [Function.update] using h6, by simpa [Function.update] using h7,
          by simpa [Function.update] using h8, by simpa [Function.update] using h9,
          by simpa [Function.update] using h10, by simpa [Function.update] using h11,
          by simpa [Function.update] using h12, by simpa [Function.update] using h13,
          by simpa [Function.update] using h14, by simpa [Function.update] using h15,
          by simpa [Function.update] using h16, by simpa [Function.update] using h17,
          by simpa [Function.update] using h18, fun i => by
            have hi := h19 i; rw [rBiasAddr2_eq] at hi ⊢
            have hne : 3982 + 4 * i.val ≠ 3965 := by omega
            simpa [Function.update, hne] using hi,
          fun _ => by simp [Function.update, sbSi, sbS, stg, scmpi, compare, addi, add32,
            sel16, sbW, r32, i32, truncBits],
          fun hlt => absurd hlt (by decide), fun hlt => absurd hlt (by decide),
          fun hlt => absurd hlt (by decide), fun hlt => absurd hlt (by decide),
          fun hlt => absurd hlt (by decide), fun hlt => absurd hlt (by decide),
          fun hlt => absurd hlt (by decide), fun hlt => absurd hlt (by decide),
          fun hlt => absurd hlt (by decide)⟩

theorem stepAt_sldw {p : Params} {L : Launch} {g : Nat} (c : Fin 4) (v : V) :
    StepAtL (code p L g) ⟨.sldw c, v, 1, []⟩ := by
  have hcode : kernel.code[(Site.sldw c).pc]? = some (sldInstr .plain c) := sldInstr_code .plain c
  have hmeta := fin_all_of_check sld_plain_meta_ok c
  cases hsi : sldInstr .plain c with
  | mk gd op =>
    rw [hsi] at hmeta hcode
    cases gd <;> try contradiction
    cases op <;> try contradiction
    rename_i ds ta sh red
    cases sh <;> try contradiction
    cases red <;> try contradiction
    refine stepAt_of_tau hcode rfl rfl fun {t e u} hat _ hf => ?_
    have hcont := fires_tcLd_cont (fun _ h => by cases h) hf
    have hwt : Assumptions.all.any (·.tcLdWait t.pc) = true := by
      rw [hat.1]; exact tcLdWait_plain c
    have hsub1 : t.sub = 1 := hat.2.2.1
    simp only [hwt, hsub1, one_ne_zero, ↓reduceIte] at hcont
    obtain ⟨_, rfl⟩ := hcont
    have hsr := hat.2.2.2.2.2
    refine stepTo rfl ?_
    by_cases hc3 : c.val < 3
    · have hskip : checkCtlSkip Shard5.shardCode Shard5.basePc ((Site.sldw c).pc + 1)
          ((Site.sld .plain (c + 1)).pc) kPlainAll = true := by
        fin_cases c <;> dsimp only at hc3 ⊢ <;> first | decide +kernel | omega
      have hne3 : c.val ≠ 3 := by omega
      simp only [hne3, ↓reduceIte]
      refine ctlSkip_good Shard5.shardCode_ok (by fin_cases c <;> decide) hskip
        (by simp [PTX.next, hat.1]) hat.2.1 rfl hat.2.2.2.1 fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
      have hgap : ∀ d ∈ [6889, 7436, 7456, 7462],
          d < (Site.sld .plain (c + 1)).pc → d < (Site.sldw c).pc := by
        fin_cases c <;> decide
      refine ⟨t1, .refl, .inl ⟨⟨hpc1, hf1, hs1, ha1,
        startRegs_frame hat.2.2.2.2.1 (fun r hr => hreg1 r (by simp [kPlainAll, hr])),
        by rw [rS4_eq.1]; exact (hreg1 1215 (by simp [kPlainAll])).trans (by simpa [PTX.next,
            rS4_eq] using hsr.1),
        by rw [rS4_eq.2.1]; exact (hreg1 441 (by simp [kPlainAll])).trans (by simpa [PTX.next,
            rS4_eq] using hsr.2.1),
        by rw [rS4_eq.2.2.2.2.2.2.2.2.2.2.2.2.1]
           exact (hreg1 5127 (by simp [kPlainAll])).trans (by simpa [PTX.next,
               rS4_eq] using hsr.2.2.1),
        plainRegs_frame hsr.2.2.2 hgap (fun r hr => (hreg1 r (by simp [kPlainAll, hr])).trans rfl)
          (by fin_cases c <;> simp [Site.pc, Rd.pc])⟩,
        .inl ⟨rfl, rfl, rfl⟩⟩⟩
    · have hc_eq : c = 3 := Fin.ext (by omega)
      subst hc_eq
      simp only
      refine ctlSkip_good Shard5.shardCode_ok (lo := 6731) (hi := 6886) (keep := kPlainAll)
        (by decide) (by decide +kernel) (by simp [PTX.next, hat.1]; decide) hat.2.1 rfl hat.2.2.2.1
        fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
      have hsb : t1.regs 2535 = some (b32 L.sharedBase) :=
        (hreg1 2535 (by simp [kPlainAll, kStart])).trans
          (by simpa [PTX.next, rStart_eq] using hat.2.2.2.2.1.2.2.2.2.1)
      have hst128 : t1.regs 5176 = some (w32 (sel (stg L g) (i32 128) (i32 0))) :=
        (hreg1 5176 (by simp [kPlainAll, kPlain])).trans
          (by simpa [PTX.next, rS5_eq] using hsr.2.2.2.2.1)
      have htid : t1.regs 5177 = some (w32 (tidW L g)) :=
        (hreg1 5177 (by simp [kPlainAll, kPlain])).trans
          (by simpa [PTX.next, rS5_eq] using hsr.2.2.2.2.2.1)
      cases t1; simp only at hpc1 hf1 hs1 ha1; subst hpc1 hf1 hs1 ha1
      refine run_good (checkCodeTable_drop_take 155 4 Paths5.path_entry_806_ok) ⟨_,
          by pcc_sm [Paths5.path_entry_806, execLocalA_core, hsb, hst128, htid, PTX.next, setReg,
              Function.update], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      · refine ⟨rfl, rfl, rfl, rfl,
          startRegs_frame hat.2.2.2.2.1 (fun r hr => by
            have := hreg1 r (by simp [kPlainAll, hr]); simp [kStart] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simpa [PTX.next, Function.update] using this),
          by rw [rS4_eq.1]; simpa [PTX.next, Function.update] using
            (hreg1 1215 (by simp [kPlainAll])).trans (by simpa [PTX.next, rS4_eq] using hsr.1),
          by rw [rS4_eq.2.1]; simpa [PTX.next, Function.update] using
            (hreg1 441 (by simp [kPlainAll])).trans (by simpa [PTX.next, rS4_eq] using hsr.2.1),
          by rw [rS4_eq.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa [PTX.next, Function.update] using
            (hreg1 5127 (by simp [kPlainAll])).trans (by simpa [PTX.next,
                rS4_eq] using hsr.2.2.1), ?_⟩
        have hpl := plainRegs_frame hsr.2.2.2 (pc' := 6730)
            (by dsimp only [D.mk']; decide) fun r hr =>
          hreg1 r (by simp [kPlainAll, hr])
        rcases hpl with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
          _, _, _, _⟩
        simp only [PlainRegs, rS4c_eq, rS5_eq] at *
        refine ⟨by simpa [Function.update] using h0, by simpa [Function.update] using h1,
          by simpa [Function.update] using h2, by simpa [Function.update] using h3,
          by simpa [Function.update] using h4, by simpa [Function.update] using h5,
          by simpa [Function.update] using h6, by simpa [Function.update] using h7,
          by simpa [Function.update] using h8, by simpa [Function.update] using h9,
          by simpa [Function.update] using h10, by simpa [Function.update] using h11,
          by simpa [Function.update] using h12, by simpa [Function.update] using h13,
          by simpa [Function.update] using h14,
          fun _ => by simp [Function.update, statA, sel, stg, scmpi, compare, tidW, add32,
            shl, or32, andi, sbW, w32, r32, i32, truncBits],
          fun hlt => absurd hlt (by decide), fun hlt => absurd hlt (by decide),
          fun hlt => absurd hlt (by decide)⟩

/-! ### Remaining sites (Family D tail, scan, request, polls) -/

/-! ### Family D: P-wait/arrive/elect, fence/bsync/barr, narr -/

private theorem sd_keep {keep : List Nat} {f g : Nat → Option Value} {a : Nat}
    {x : Option Value} (ha : a ∉ keep) (h : ∀ r ∈ keep, f r = g r) :
    ∀ r ∈ keep, Function.update f a x r = g r := fun r hr => by
  rw [Function.update_of_ne (by rintro rfl; exact ha hr)]; exact h r hr

/-- Frame a keep-list through a chain of register updates at literal registers. -/
local macro "sd_keep_tac" : tactic =>
  `(tactic| ((repeat (apply sd_keep (by decide))); exact fun _ _ => rfl))

/-- Evaluate a chain of register updates at a register (literal or `base + 4 * i`). -/
local macro "sd_upd" : tactic =>
  `(tactic| simp (disch := omega) only [Function.update_of_ne, Function.update_self])

private theorem sd_tile {p : Params} {L : Launch} {g pc pc' : Nat} {v : V} {t t' : TState}
    (h : TileRegs p L g v pc t)
    (heq : ∀ r ∈ [1223, 1224, 1225, 1226, 1228, 2868, 2767, 2768], t'.regs r = t.regs r)
    (h8 : 3424 < pc' →
      (3424 < pc →
        t.regs 1229 = some (w32 (r169 p L g v)) ∧ t.regs 2770 = some (w32 (i32 0))) →
      t'.regs 1229 = some (w32 (r169 p L g v)) ∧ t'.regs 2770 = some (w32 (i32 0)))
    (h9 : 3445 < pc' → (3445 < pc → t.regs 2913 = some (w32 (ori (tmS L g) 32))) →
      t'.regs 2913 = some (w32 (ori (tmS L g) 32)))
    (h10 : 3480 < pc' → (3480 < pc → t.regs 2978 = some (w32 (ori (tmS L g) 96))) →
      t'.regs 2978 = some (w32 (ori (tmS L g) 96)))
    (h11 : 3582 < pc' →
      (3582 < pc → t.regs 3075 = some (w32 (sel (stg L g) (i32 12) (i32 11)))) →
      t'.regs 3075 = some (w32 (sel (stg L g) (i32 12) (i32 11))))
    (h12 : pc' = 3590 →
      (pc = 3590 → t.regs 3077 = some (w32 (sbS L g)) ∧ t.regs 3078 = some (w32 (i32 1))) →
      t'.regs 3077 = some (w32 (sbS L g)) ∧ t'.regs 3078 = some (w32 (i32 1)))
    (h13 : 3592 < pc' → (3592 < pc → t.regs 7132 = some (w32 (paramW p.scaleLog2Bits))) →
      t'.regs 7132 = some (w32 (paramW p.scaleLog2Bits))) :
    TileRegs p L g v pc' t' := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, g8, g9, g10, g11, g12, g13⟩
  simp only [TileRegs, rS4b_eq] at *
  exact ⟨(heq _ (by simp)).trans h0, (heq _ (by simp)).trans h1,
    (heq _ (by simp)).trans h2, (heq _ (by simp)).trans h3,
    (heq _ (by simp)).trans h4, (heq _ (by simp)).trans h5,
    (heq _ (by simp)).trans h6, (heq _ (by simp)).trans h7, fun x => h8 x g8,
    fun x => h9 x g9, fun x => h10 x g10, fun x => h11 x g11, fun x => h12 x g12,
    fun x => h13 x g13⟩

private theorem sd_p1 {p : Params} {L : Launch} {g pc pc' : Nat} {t t' : TState}
    (h : P1Regs p L g pc t)
    (heq : ∀ r ∈ [7896, 3217, 3223, 3224, 3225, 3226], t'.regs r = t.regs r)
    (h6 : 4846 < pc' → (4846 < pc → t.regs 3927 = some (w32 (i32 1))) →
      t'.regs 3927 = some (w32 (i32 1)))
    (h7 : pc' = 4867 →
      (pc = 4867 → t.regs 3946 = some (w32 (sbS L g)) ∧ t.regs 3947 = some (w32 (i32 1))) →
      t'.regs 3946 = some (w32 (sbS L g)) ∧ t'.regs 3947 = some (w32 (i32 1)))
    (h8 : 4873 < pc' →
      (4873 < pc → t.regs 3948 = some (sbSi L g 192) ∧ t.regs 3949 = some (w32 (i32 0))) →
      t'.regs 3948 = some (sbSi L g 192) ∧ t'.regs 3949 = some (w32 (i32 0))) :
    P1Regs p L g pc' t' := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, g6, g7, g8⟩
  simp only [P1Regs, rS4b_eq] at *
  exact ⟨(heq _ (by simp)).trans h0, (heq _ (by simp)).trans h1,
    (heq _ (by simp)).trans h2, (heq _ (by simp)).trans h3,
    (heq _ (by simp)).trans h4, (heq _ (by simp)).trans h5, fun x => h6 x g6,
    fun x => h7 x g7, fun x => h8 x g8⟩

private theorem sd_bias {p : Params} {L : Launch} {g pc pc' : Nat} {v : V} {t t' : TState}
    (h : BiasRegs p L g v pc t)
    (heq : ∀ r ∈ [631, 632, 1359, 1361, 3964, 3970, 3971, 3972, 3973, 3976, 3977, 4037,
      7248, 7249, 7250, 7253, 7258, 7132, 7896], t'.regs r = t.regs r)
    (hb : ∀ i : Fin 14, t'.regs (3982 + 4 * i.val) = t.regs (3982 + 4 * i.val))
    (h20 : 5180 < pc' → (5180 < pc → t.regs 3965 = some (sbSi L g 320)) →
      t'.regs 3965 = some (sbSi L g 320))
    (h21 : 5188 < pc' → (5188 < pc → t.regs 4170 = some (w32 (bAddr0 L g))) →
      t'.regs 4170 = some (w32 (bAddr0 L g)))
    (h22 : 5270 < pc' →
      (5270 < pc → t.regs 4235 = some (w32 (sel (stg L g) (i32 12) (i32 11)))) →
      t'.regs 4235 = some (w32 (sel (stg L g) (i32 12) (i32 11))))
    (h23 : pc' = 5278 →
      (pc = 5278 → t.regs 4237 = some (w32 (sbS L g)) ∧ t.regs 4238 = some (w32 (i32 1))) →
      t'.regs 4237 = some (w32 (sbS L g)) ∧ t'.regs 4238 = some (w32 (i32 1)))
    (h24 : 5535 < pc' →
      (5535 < pc → t.regs 634 = some (.pred (scmp .lt .u v.bt (r301 p L g v)))) →
      t'.regs 634 = some (.pred (scmp .lt .u v.bt (r301 p L g v))))
    (h25 : 5681 < pc' →
      (5681 < pc →
        t.regs 637 = some (.pred (stg L g)) ∧ t.regs 4571 = some (w32 (statA L g))) →
      t'.regs 637 = some (.pred (stg L g)) ∧ t'.regs 4571 = some (w32 (statA L g)))
    (h26 : 6307 < pc' →
      (6307 < pc → t.regs 4821 = some (w32 (ori (tmS L g) 64)) ∧
        t.regs 4822 = some (w32 (ori (tmS L g) 112)) ∧
        t.regs 4823 = some (w32 (ori (tmS L g) 96)) ∧
        t.regs 4824 = some (w32 (ori (tmS L g) 80))) →
      t'.regs 4821 = some (w32 (ori (tmS L g) 64)) ∧
      t'.regs 4822 = some (w32 (ori (tmS L g) 112)) ∧
      t'.regs 4823 = some (w32 (ori (tmS L g) 96)) ∧
      t'.regs 4824 = some (w32 (ori (tmS L g) 80)))
    (h27 : 6531 < pc' →
      (6531 < pc → t.regs 5097 = some (w32 (sbS L g)) ∧ t.regs 5098 = some (w32 (i32 1))) →
      t'.regs 5097 = some (w32 (sbS L g)) ∧ t'.regs 5098 = some (w32 (i32 1)))
    (h28 : pc' = 6552 →
      (pc = 6552 → t.regs 5117 = some (w32 (sbS L g)) ∧ t.regs 5118 = some (w32 (i32 1))) →
      t'.regs 5117 = some (w32 (sbS L g)) ∧ t'.regs 5118 = some (w32 (i32 1)))
    (h29 : 6557 < pc' → (6557 < pc → t.regs 5119 = some (sbSi L g 192)) →
      t'.regs 5119 = some (sbSi L g 192)) :
    BiasRegs p L g v pc' t' := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29⟩
  simp only [BiasRegs, rS4b_eq, rS4c_eq, rS5_eq] at *
  refine ⟨(heq _ (by simp)).trans h0, (heq _ (by simp)).trans h1,
    (heq _ (by simp)).trans h2, (heq _ (by simp)).trans h3,
    (heq _ (by simp)).trans h4, (heq _ (by simp)).trans h5,
    (heq _ (by simp)).trans h6, (heq _ (by simp)).trans h7,
    (heq _ (by simp)).trans h8, (heq _ (by simp)).trans h9,
    (heq _ (by simp)).trans h10, (heq _ (by simp)).trans h11,
    (heq _ (by simp)).trans h12, (heq _ (by simp)).trans h13,
    (heq _ (by simp)).trans h14, (heq _ (by simp)).trans h15,
    (heq _ (by simp)).trans h16, (heq _ (by simp)).trans h17,
    (heq _ (by simp)).trans h18, fun i => ?_, fun x => h20 x g20, fun x => h21 x g21,
    fun x => h22 x g22, fun x => h23 x g23, fun x => h24 x g24, fun x => h25 x g25,
    fun x => h26 x g26, fun x => h27 x g27, fun x => h28 x g28, fun x => h29 x g29⟩
  have hi := h19 i
  rw [rBiasAddr2_eq] at hi ⊢
  exact (hb i).trans hi

private theorem sd_plain {p : Params} {L : Launch} {g pc pc' : Nat} {v : V} {t t' : TState}
    (h : PlainRegs p L g v pc t)
    (heq : ∀ r ∈ [5126, 5176, 5177, 5180, 5181, 5182, 5183, 5184, 5185, 5187, 7133, 8692,
      7253, 7254, 7258], t'.regs r = t.regs r)
    (h15 : 6889 < pc' → (6889 < pc → t.regs 5518 = some (w32 (statA L g))) →
      t'.regs 5518 = some (w32 (statA L g)))
    (h16 : 7436 < pc' → (7436 < pc → t.regs 5781 = some (w32 (i32 1))) →
      t'.regs 5781 = some (w32 (i32 1)))
    (h17 : pc' = 7457 →
      (pc = 7457 → t.regs 5800 = some (w32 (sbS L g)) ∧ t.regs 5801 = some (w32 (i32 1))) →
      t'.regs 5800 = some (w32 (sbS L g)) ∧ t'.regs 5801 = some (w32 (i32 1)))
    (h18 : 7462 < pc' → (7462 < pc → t.regs 5802 = some (sbSi L g 192)) →
      t'.regs 5802 = some (sbSi L g 192)) :
    PlainRegs p L g v pc' t' := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, g15, g16,
    g17, g18⟩
  simp only [PlainRegs, rS4c_eq, rS5_eq] at *
  exact ⟨(heq _ (by simp)).trans h0, (heq _ (by simp)).trans h1,
    (heq _ (by simp)).trans h2, (heq _ (by simp)).trans h3,
    (heq _ (by simp)).trans h4, (heq _ (by simp)).trans h5,
    (heq _ (by simp)).trans h6, (heq _ (by simp)).trans h7,
    (heq _ (by simp)).trans h8, (heq _ (by simp)).trans h9,
    (heq _ (by simp)).trans h10, (heq _ (by simp)).trans h11,
    (heq _ (by simp)).trans h12, (heq _ (by simp)).trans h13,
    (heq _ (by simp)).trans h14, fun x => h15 x g15, fun x => h16 x g16, fun x => h17 x g17,
    fun x => h18 x g18⟩

/-- Discharge a guarded register fact preserved from the source site. -/
local macro "sd_old" : tactic =>
  `(tactic| first
    | exact fun h _ => absurd h (by dsimp only [D.mk']; decide)
    | exact fun _ ho => by sd_upd; exact ho (by dsimp only [D.mk']; decide))

/-- Discharge a guarded register fact whose guard is false at the target site. -/
local macro "sd_no" : tactic =>
  `(tactic| exact fun h _ => absurd h (by dsimp only [D.mk']; decide))

/-- Transport an unguarded anchor-register fact through a chain of updates. -/
local macro "sd_r " h:ident : tactic =>
  `(tactic| (simp only [rS4_eq, rS4b_eq] at $h:ident ⊢; sd_upd; exact $h:ident))

private theorem sd_mono {keep keep' : List Nat} {t t' : TState}
    (h : ∀ r ∈ keep, t'.regs r = t.regs r)
    (hs : ∀ r ∈ keep', r ∈ keep := by decide +kernel) :
    ∀ r ∈ keep', t'.regs r = t.regs r := fun r hr => h r (hs r hr)

private theorem sd_mbar_keep {keep : List Nat} {t : TState} {d : Nat} (hd : d ∉ keep) :
    ∀ r ∈ keep, (PTX.next (mbarStateDest t (some d))).regs r = t.regs r := fun _ hr =>
  Function.update_of_ne (by rintro rfl; exact hd hr) _ _


/-- The `sbS` arrival address after a chain of updates. -/
local macro "sd_sb" : tactic => `(tactic| (sd_upd; simp [sbS, stg, add32, sel16, scmpi, compare,
  sbW, w32, r32, i32, truncBits]))

/-- The `sbS + 192` poll address after a chain of updates. -/
local macro "sd_sbi" : tactic => `(tactic| (sd_upd; simp [sbSi, sbS, stg, addi, add32, sel16,
  scmpi, compare, sbW, r32, i32, truncBits]))

private theorem sd_pwst_first0 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.pwst .first 0) v) := by
  refine stepAt_of_tau Shard4.code_tc_22 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨_, rfl⟩ := fires_tcWaitSt_cont hf
  refine stepTo (d' := D.mk' (.parr .first) v) rfl ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, hstg, hti, hp1⟩ := hat
  cases t; dsimp only at hpc hf0 hs ha; subst hpc hf0 hs ha
  refine run_good Paths4.path_entry_745_ok
    ⟨_, by pcc_sm [Paths4.path_entry_745], ?_, inv_mk _ rfl⟩
  refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by sd_keep_tac), by sd_r h1215,
    by sd_r h441, stageRegs_frame hstg (by sd_keep_tac),
    tileRegs_frame hti (by dsimp only [D.mk']; decide) (by sd_keep_tac),
    sd_p1 hp1 (by sd_keep_tac) (fun _ _ => by sd_upd) (by sd_no) (by sd_no)⟩

private theorem sd_pwst_first1 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.pwst .first 1) v) := by
  refine stepAt_of_tau Shard4.code_tc_24 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨_, rfl⟩ := fires_tcWaitSt_cont hf
  refine stepTo (d' := D.mk' (.pws .first) v) rfl ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, hstg, hti, hp1⟩ := hat
  exact ⟨PTX.next t, .refl, .inl ⟨⟨by simp [PTX.next, hpc]; decide, hf0, hs, ha, hst, h1215,
    h441, hstg, tileRegs_frame hti (by dsimp only [D.mk']; decide) (fun _ _ => rfl),
    p1Regs_frame hp1 (by dsimp only [D.mk']; decide) fun _ _ => rfl⟩,
    .inl ⟨rfl, rfl, rfl⟩⟩⟩

private theorem sd_pwst_bias0 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.pwst .bias 0) v) := by
  refine stepAt_of_tau Shard5.code_tc_32 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨_, rfl⟩ := fires_tcWaitSt_cont hf
  refine stepTo (d' := D.mk' (.parr .bias) v) rfl ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, h5127, h1226, h1229, hb⟩ := hat
  have h637 : t.regs 637 = some (.pred (stg L g)) := by
    simpa only [rS5_eq] using (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (by dsimp only [D.mk']; decide)).1
  have hsb : t.regs 2535 = some (b32 L.sharedBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.1
  cases t; dsimp only at hpc hf0 hs ha h637 hsb; subst hpc hf0 hs ha
  refine run_good Paths5.path_entry_790_ok
    ⟨_, by pcc_sm [Paths5.path_entry_790, h637, hsb], ?_, inv_mk _ rfl⟩
  refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by sd_keep_tac), by sd_r h1215,
    by sd_r h441, by sd_r h5127, by sd_r h1226, by sd_r h1229,
    sd_bias hb (by sd_keep_tac) (fun _ => by sd_upd) (by sd_old) (by sd_old) (by sd_old)
      (by sd_old) (by sd_old) (by sd_old) (by sd_old)
      (fun _ _ => ⟨by sd_upd; simp [sbS, stg, add32, sel16, scmpi, compare, sbW, w32, r32, i32,
        truncBits], by sd_upd⟩) (by sd_no) (by sd_no)⟩

private theorem sd_pwst_bias1 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.pwst .bias 1) v) := by
  refine stepAt_of_tau Shard5.code_tc_34 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨_, rfl⟩ := fires_tcWaitSt_cont hf
  refine stepTo (d' := D.mk' (.pws .bias) v) rfl ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, h5127, h1226, h1229, hb⟩ := hat
  exact ⟨PTX.next t, .refl, .inl ⟨⟨by simp [PTX.next, hpc]; decide, hf0, hs, ha, hst, h1215,
    h441, h5127, h1226, h1229,
    biasRegs_frame hb (by dsimp only [D.mk']; decide) fun _ _ => rfl⟩,
    .inl ⟨rfl, rfl, rfl⟩⟩⟩

private theorem sd_pwst_plain0 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.pwst .plain 0) v) := by
  refine stepAt_of_tau Shard5.code_tc_42 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨_, rfl⟩ := fires_tcWaitSt_cont hf
  refine stepTo (d' := D.mk' (.parr .plain) v) rfl ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, h5127, hpl⟩ := hat
  cases t; dsimp only at hpc hf0 hs ha; subst hpc hf0 hs ha
  refine run_good Paths5.path_entry_810_ok
    ⟨_, by pcc_sm [Paths5.path_entry_810], ?_, inv_mk _ rfl⟩
  refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by sd_keep_tac), by sd_r h1215,
    by sd_r h441, by sd_r h5127,
    sd_plain hpl (by sd_keep_tac) (by sd_old) (fun _ _ => by sd_upd) (by sd_no) (by sd_no)⟩

private theorem sd_pwst_plain1 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.pwst .plain 1) v) := by
  refine stepAt_of_tau Shard5.code_tc_44 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨_, rfl⟩ := fires_tcWaitSt_cont hf
  refine stepTo (d' := D.mk' (.pws .plain) v) rfl ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, h5127, hpl⟩ := hat
  exact ⟨PTX.next t, .refl, .inl ⟨⟨by simp [PTX.next, hpc]; decide, hf0, hs, ha, hst, h1215,
    h441, h5127, plainRegs_frame hpl (by dsimp only [D.mk']; decide) fun _ _ => rfl⟩,
    .inl ⟨rfl, rfl, rfl⟩⟩⟩

theorem stepAt_pwst {p : Params} {L : Launch} {g : Nat} (r : Rd) (k : Fin 2) (v : V) :
    StepAtL (code p L g) (D.mk' (.pwst r k) v) := by
  cases r <;> fin_cases k
  · exact sd_pwst_first0 v
  · exact sd_pwst_first1 v
  · exact sd_pwst_bias0 v
  · exact sd_pwst_bias1 v
  · exact sd_pwst_plain0 v
  · exact sd_pwst_plain1 v


private theorem sd_parr_first {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.parr .first) v) := by
  refine stepAt_of_tau Shard4.code_mbarArrive_11 rfl rfl fun {t e u} hat _ hf => ?_
  obtain rfl := fires_mbarArrive_cont hf
  refine stepTo (d' := D.mk' (.pst .first 3) v) rfl ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, hstg, hti, hp1⟩ := hat
  refine ctlSkip_good Shard4.shardCode_ok (lo := 4848) (hi := 4856) (keep := kFirstAll)
    (by decide) (by decide +kernel) (by simp [PTX.next, mbarStateDest, hpc]; decide)
    hf0 hs ha fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
  have hkeep : ∀ r ∈ kFirstAll, t1.regs r = t.regs r := fun r hr =>
    (hreg1 r hr).trans (sd_mbar_keep (by decide +kernel) r hr)
  exact ⟨t1, .refl, .inl ⟨⟨hpc1, hf1, hs1, ha1, startRegs_frame hst (sd_mono hkeep),
    (hkeep _ (by rw [rS4_eq.1]; decide)).trans h1215,
    (hkeep _ (by rw [rS4_eq.2.1]; decide)).trans h441,
    stageRegs_frame hstg (sd_mono hkeep),
    tileRegs_frame hti (by dsimp only [D.mk']; decide) (sd_mono hkeep),
    p1Regs_frame hp1 (by dsimp only [D.mk']; decide) (sd_mono hkeep)⟩,
    .inl ⟨rfl, rfl, rfl⟩⟩⟩

private theorem sd_parr_bias {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.parr .bias) v) := by
  refine stepAt_of_tau Shard5.code_mbarArrive_14 rfl rfl fun {t e u} hat _ hf => ?_
  obtain rfl := fires_mbarArrive_cont hf
  refine stepTo (d' := D.mk' (.pst .bias 3) v) rfl ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, h5127, h1226, h1229, hb⟩ := hat
  refine ctlSkip_good Shard5.shardCode_ok (lo := 6533) (hi := 6541) (keep := kBiasAll)
    (by decide) (by decide +kernel) (by simp [PTX.next, mbarStateDest, hpc]; decide)
    hf0 hs ha fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
  have hkeep : ∀ r ∈ kBiasAll, t1.regs r = t.regs r := fun r hr =>
    (hreg1 r hr).trans (sd_mbar_keep (by decide +kernel) r hr)
  exact ⟨t1, .refl, .inl ⟨⟨hpc1, hf1, hs1, ha1, startRegs_frame hst (sd_mono hkeep),
    (hkeep _ (by rw [rS4_eq.1]; decide)).trans h1215,
    (hkeep _ (by rw [rS4_eq.2.1]; decide)).trans h441,
    (hkeep _ (by simp only [rS4_eq]; decide)).trans h5127,
    (hkeep _ (by simp only [rS4b_eq]; decide)).trans h1226,
    (hkeep _ (by simp only [rS4b_eq]; decide)).trans h1229,
    biasRegs_frame hb (by dsimp only [D.mk']; decide) (sd_mono hkeep)⟩,
    .inl ⟨rfl, rfl, rfl⟩⟩⟩

private theorem sd_parr_plain {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.parr .plain) v) := by
  refine stepAt_of_tau Shard5.code_mbarArrive_16 rfl rfl fun {t e u} hat _ hf => ?_
  obtain rfl := fires_mbarArrive_cont hf
  refine stepTo (d' := D.mk' (.pst .plain 3) v) rfl ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, h5127, hpl⟩ := hat
  refine ctlSkip_good Shard5.shardCode_ok (lo := 7438) (hi := 7446) (keep := kPlainAll)
    (by decide) (by decide +kernel) (by simp [PTX.next, mbarStateDest, hpc]; decide)
    hf0 hs ha fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
  have hkeep : ∀ r ∈ kPlainAll, t1.regs r = t.regs r := fun r hr =>
    (hreg1 r hr).trans (sd_mbar_keep (by decide +kernel) r hr)
  exact ⟨t1, .refl, .inl ⟨⟨hpc1, hf1, hs1, ha1, startRegs_frame hst (sd_mono hkeep),
    (hkeep _ (by rw [rS4_eq.1]; decide)).trans h1215,
    (hkeep _ (by rw [rS4_eq.2.1]; decide)).trans h441,
    (hkeep _ (by simp only [rS4_eq]; decide)).trans h5127,
    plainRegs_frame hpl (by dsimp only [D.mk']; decide) (sd_mono hkeep)⟩,
    .inl ⟨rfl, rfl, rfl⟩⟩⟩

theorem stepAt_parr {p : Params} {L : Launch} {g : Nat} (r : Rd) (v : V) :
    StepAtL (code p L g) (D.mk' (.parr r) v) := by
  cases r
  · exact sd_parr_first v
  · exact sd_parr_bias v
  · exact sd_parr_plain v


private theorem sd_parr2_first {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.parr2 .first) v) := by
  refine stepAt_of_tau Shard4.code_mbarArrive_12 rfl rfl fun {t e u} hat _ hf => ?_
  obtain rfl := fires_mbarArrive_cont hf
  refine stepTo (d' := D.mk' (.pwend .first) v) rfl ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, hstg, hti, hp1⟩ := hat
  have hcta : t.regs 1062 = some (b32 (g % L.block / 32)) := by
    simpa only [rStart_eq] using hst.1
  have hsb : t.regs 2535 = some (b32 L.sharedBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.1
  cases t; dsimp only at hpc hf0 hs ha hcta hsb; subst hpc hf0 hs ha
  refine run_good Paths4.path_entry_749_ok
    ⟨_, by pcc_sm [Paths4.path_entry_749, hcta, hsb], ?_, inv_mk _ rfl⟩
  refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by sd_keep_tac), by sd_r h1215,
    by sd_r h441, stageRegs_frame hstg (by sd_keep_tac),
    tileRegs_frame hti (by dsimp only [D.mk']; decide) (by sd_keep_tac),
    sd_p1 hp1 (by sd_keep_tac) (by sd_old) (by sd_no) (fun _ _ => ⟨(by sd_sbi), by sd_upd⟩)⟩

private theorem sd_parr2_bias {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.parr2 .bias) v) := by
  refine stepAt_of_tau Shard5.code_mbarArrive_15 rfl rfl fun {t e u} hat _ hf => ?_
  obtain rfl := fires_mbarArrive_cont hf
  refine stepTo (d' := D.mk' (.pwend .bias) v) rfl ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, h5127, h1226, h1229, hb⟩ := hat
  have hcta : t.regs 1062 = some (b32 (g % L.block / 32)) := by
    simpa only [rStart_eq] using hst.1
  have hsb : t.regs 2535 = some (b32 L.sharedBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.1
  cases t; dsimp only at hpc hf0 hs ha hcta hsb; subst hpc hf0 hs ha
  refine run_good Paths5.path_entry_794_ok
    ⟨_, by pcc_sm [Paths5.path_entry_794, hcta, hsb], ?_, inv_mk _ rfl⟩
  refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by sd_keep_tac), by sd_r h1215,
    by sd_r h441, by sd_r h5127, by sd_r h1226, by sd_r h1229,
    sd_bias hb (by sd_keep_tac) (fun _ => by sd_upd) (by sd_old) (by sd_old) (by sd_old)
      (by sd_old) (by sd_old) (by sd_old) (by sd_old) (by sd_old) (by sd_no)
      (fun _ _ => (by sd_sbi))⟩

private theorem sd_parr2_plain {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.parr2 .plain) v) := by
  refine stepAt_of_tau Shard5.code_mbarArrive_17 rfl rfl fun {t e u} hat _ hf => ?_
  obtain rfl := fires_mbarArrive_cont hf
  refine stepTo (d' := D.mk' (.pwend .plain) v) rfl ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, h5127, hpl⟩ := hat
  have hcta : t.regs 1062 = some (b32 (g % L.block / 32)) := by
    simpa only [rStart_eq] using hst.1
  have hsb : t.regs 2535 = some (b32 L.sharedBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.1
  cases t; dsimp only at hpc hf0 hs ha hcta hsb; subst hpc hf0 hs ha
  refine run_good Paths5.path_entry_814_ok
    ⟨_, by pcc_sm [Paths5.path_entry_814, hcta, hsb], ?_, inv_mk _ rfl⟩
  refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by sd_keep_tac), by sd_r h1215,
    by sd_r h441, by sd_r h5127,
    sd_plain hpl (by sd_keep_tac) (by sd_old) (by sd_old) (by sd_no) (fun _ _ => (by sd_sbi))⟩

theorem stepAt_parr2 {p : Params} {L : Launch} {g : Nat} (r : Rd) (v : V) :
    StepAtL (code p L g) (D.mk' (.parr2 r) v) := by
  cases r
  · exact sd_parr2_first v
  · exact sd_parr2_bias v
  · exact sd_parr2_plain v


private theorem sd_pel_first {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.pel .first) v) := by
  refine stepAt_of_tau Shard4.code_elect_58 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨_, _, ld, he, rfl⟩ := fires_elect_cont hf
  refine stepTo (d' := D.mk' (if laneOf L g = ld then .parr2 .first else .pwend .first) v)
    (by simp [succ, he]) ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, hstg, hti, hp1⟩ := hat
  have hcta : t.regs 1062 = some (b32 (g % L.block / 32)) := by
    simpa only [rStart_eq] using hst.1
  have hsb : t.regs 2535 = some (b32 L.sharedBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.1
  cases t; dsimp only at hpc hf0 hs ha hcta hsb; subst hpc hf0 hs ha
  by_cases hld : laneOf L g = ld
  · subst hld
    simp only [↓reduceIte]
    refine run_good (PTX.V5.Cert.checkCodeTable_append
        Paths4.path_entry_747_ok Paths4.path_entry_748_ok)
      ⟨_, by pcc_sm [Paths4.path_entry_747,
        Paths4.path_entry_748, hcta, hsb, beq_self_eq_true], ?_,
        inv_mk _ rfl⟩
    refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by sd_keep_tac), by sd_r h1215,
      by sd_r h441, stageRegs_frame hstg (by sd_keep_tac),
      tileRegs_frame hti (by dsimp only [D.mk']; decide) (by sd_keep_tac),
      sd_p1 hp1 (by sd_keep_tac) (by sd_old) (fun _ _ => ⟨(by sd_sb), by sd_upd⟩) (by sd_no)⟩
  · simp only [hld, ↓reduceIte]
    have hbeq : (laneOf L g == ld) = false := beq_false_of_ne hld
    refine run_good (PTX.V5.Cert.checkCodeTable_append
        Paths4.path_entry_747_ok Paths4.path_entry_749_ok)
      ⟨_, by pcc_sm [Paths4.path_entry_747,
        Paths4.path_entry_749, hcta, hsb, hbeq], ?_, inv_mk _ rfl⟩
    refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by sd_keep_tac), by sd_r h1215,
      by sd_r h441, stageRegs_frame hstg (by sd_keep_tac),
      tileRegs_frame hti (by dsimp only [D.mk']; decide) (by sd_keep_tac),
      sd_p1 hp1 (by sd_keep_tac) (by sd_old) (by sd_no)
        (fun _ _ => ⟨(by sd_sbi), by sd_upd⟩)⟩

private theorem sd_pel_bias {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.pel .bias) v) := by
  refine stepAt_of_tau Shard5.code_elect_59 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨_, _, ld, he, rfl⟩ := fires_elect_cont hf
  refine stepTo (d' := D.mk' (if laneOf L g = ld then .parr2 .bias else .pwend .bias) v)
    (by simp [succ, he]) ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, h5127, h1226, h1229, hb⟩ := hat
  have hcta : t.regs 1062 = some (b32 (g % L.block / 32)) := by
    simpa only [rStart_eq] using hst.1
  have hsb : t.regs 2535 = some (b32 L.sharedBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.1
  cases t; dsimp only at hpc hf0 hs ha hcta hsb; subst hpc hf0 hs ha
  by_cases hld : laneOf L g = ld
  · subst hld
    simp only [↓reduceIte]
    refine run_good (PTX.V5.Cert.checkCodeTable_append
        Paths5.path_entry_792_ok Paths5.path_entry_793_ok)
      ⟨_, by pcc_sm [Paths5.path_entry_792,
        Paths5.path_entry_793, hcta, hsb, beq_self_eq_true], ?_,
        inv_mk _ rfl⟩
    refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by sd_keep_tac), by sd_r h1215,
      by sd_r h441, by sd_r h5127, by sd_r h1226, by sd_r h1229,
      sd_bias hb (by sd_keep_tac) (fun _ => by sd_upd) (by sd_old) (by sd_old) (by sd_old)
        (by sd_old) (by sd_old) (by sd_old) (by sd_old) (by sd_old)
        (fun _ _ => ⟨(by sd_sb), by sd_upd⟩) (by sd_no)⟩
  · simp only [hld, ↓reduceIte]
    have hbeq : (laneOf L g == ld) = false := beq_false_of_ne hld
    refine run_good (PTX.V5.Cert.checkCodeTable_append
        Paths5.path_entry_792_ok Paths5.path_entry_794_ok)
      ⟨_, by pcc_sm [Paths5.path_entry_792,
        Paths5.path_entry_794, hcta, hsb, hbeq], ?_, inv_mk _ rfl⟩
    refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by sd_keep_tac), by sd_r h1215,
      by sd_r h441, by sd_r h5127, by sd_r h1226, by sd_r h1229,
      sd_bias hb (by sd_keep_tac) (fun _ => by sd_upd) (by sd_old) (by sd_old) (by sd_old)
        (by sd_old) (by sd_old) (by sd_old) (by sd_old) (by sd_old)
        (by sd_no) (fun _ _ => (by sd_sbi))⟩

private theorem sd_pel_plain {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.pel .plain) v) := by
  refine stepAt_of_tau Shard5.code_elect_60 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨_, _, ld, he, rfl⟩ := fires_elect_cont hf
  refine stepTo (d' := D.mk' (if laneOf L g = ld then .parr2 .plain else .pwend .plain) v)
    (by simp [succ, he]) ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, h5127, hpl⟩ := hat
  have hcta : t.regs 1062 = some (b32 (g % L.block / 32)) := by
    simpa only [rStart_eq] using hst.1
  have hsb : t.regs 2535 = some (b32 L.sharedBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.1
  cases t; dsimp only at hpc hf0 hs ha hcta hsb; subst hpc hf0 hs ha
  by_cases hld : laneOf L g = ld
  · subst hld
    simp only [↓reduceIte]
    refine run_good (PTX.V5.Cert.checkCodeTable_append
        Paths5.path_entry_812_ok Paths5.path_entry_813_ok)
      ⟨_, by pcc_sm [Paths5.path_entry_812,
        Paths5.path_entry_813, hcta, hsb, beq_self_eq_true], ?_,
        inv_mk _ rfl⟩
    refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by sd_keep_tac), by sd_r h1215,
      by sd_r h441, by sd_r h5127,
      sd_plain hpl (by sd_keep_tac) (by sd_old) (by sd_old) (fun _ _ => ⟨(by sd_sb), by sd_upd⟩)
        (by sd_no)⟩
  · simp only [hld, ↓reduceIte]
    have hbeq : (laneOf L g == ld) = false := beq_false_of_ne hld
    refine run_good (PTX.V5.Cert.checkCodeTable_append
        Paths5.path_entry_812_ok Paths5.path_entry_814_ok)
      ⟨_, by pcc_sm [Paths5.path_entry_812,
        Paths5.path_entry_814, hcta, hsb, hbeq], ?_, inv_mk _ rfl⟩
    refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by sd_keep_tac), by sd_r h1215,
      by sd_r h441, by sd_r h5127,
      sd_plain hpl (by sd_keep_tac) (by sd_old) (by sd_old)
        (by sd_no) (fun _ _ => (by sd_sbi))⟩

theorem stepAt_pel {p : Params} {L : Launch} {g : Nat} (r : Rd) (v : V) :
    StepAtL (code p L g) (D.mk' (.pel r) v) := by
  cases r
  · exact sd_pel_first v
  · exact sd_pel_bias v
  · exact sd_pel_plain v


end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Control

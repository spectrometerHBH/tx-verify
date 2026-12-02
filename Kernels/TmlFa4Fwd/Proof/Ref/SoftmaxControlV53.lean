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

/-- **Event-shape theorem for the softmax control machine (`Control.Ev`).** -/
theorem shapeProof {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : AtD p L g d t) (hi : Inv d) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev p L g d e := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hm1 : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
    pcc_close [readBits, truncBits, pure, Except.pure]
  have hsr := hat.2.2.2.2.2
  cases hs : d.site with
  | setmax =>
    rw [hs] at hc hf; simp only [Ev, hs]
    obtain ⟨inst, he, -⟩ := site_set_max_reg hc Shard3.code_setMaxReg_3 (by decide) hf
    exact ⟨_, _, inst, by rw [he]⟩
  | bar1 =>
    rw [hs] at hc hf; simp only [Ev, hs]
    obtain ⟨he, -⟩ := site_bar_sync_n hc Shard3.code_bar_3
      (readBits_imm (n := 2) (by decide)) (by decide)
      (readBits_imm (n := 416) (by decide)) (by decide) hf
    rw [he]; simp [hp.block]
  | barEnd l =>
    rw [hs] at hc hf; simp only [Ev, hs]
    obtain ⟨he, -⟩ := site_bar_arrive hc Shard5.code_bar_13
      (readBits_imm (n := 2) (by decide)) (by decide)
      (readBits_imm (n := 416) (by decide)) (by decide) (by decide) hf
    exact .inl (by rw [he]; simp [hp.block])
  | bsync b =>
    rw [hs] at hc hf; simp only [Ev, hs]; simp only [SiteRegs, hs] at hsr
    cases b
    · rcases hsr.2.2.2 with ⟨_, _, _, _, _, _, _, _, _, _, _, hbar, _, _⟩
      have hr := hbar (by decide)
      simp only [rS4b_eq] at hr
      obtain ⟨he, -⟩ := site_bar_sync_n hc Shard4.code_bar_4 (readBits_w32 hr)
        (stg_bar_tlt L g) (readBits_imm (n := 128) (by decide)) (by decide) hf
      rw [he]; simp [stg_bar_tval, hp.block]
    · rcases hsr.2.2.2.2.2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, hbar, _, _, _, _, _, _, _⟩
      have hr := hbar (by decide)
      simp only [rS4c_eq] at hr
      obtain ⟨he, -⟩ := site_bar_sync_n hc Shard4.code_bar_7 (readBits_w32 hr)
        (stg_bar_tlt L g) (readBits_imm (n := 128) (by decide)) (by decide) hf
      rw [he]; simp [stg_bar_tval, hp.block]
  | narr r =>
    rw [hs] at hc hf; simp only [Ev, hs]; simp only [SiteRegs, hs] at hsr
    cases r
    · have hnb := hsr.2.2.1.2.2.2.2.2.2.2.2.2.1; simp only [rS4_eq] at hnb
      exact shape_barArrive_nb hp hc Shard4.code_bar_5 hnb hf
    · have hnb := hsr.2.2.1; simp only [rS4_eq] at hnb
      exact shape_barArrive_nb hp hc Shard5.code_bar_8 hnb hf
    · have hnb := hsr.2.2.1; simp only [rS4_eq] at hnb
      exact shape_barArrive_nb hp hc Shard5.code_bar_10 hnb hf
  | finarr =>
    rw [hs] at hc hf; simp only [Ev, hs]; simp only [SiteRegs, hs] at hsr
    have hnb := hsr.2.2.1; simp only [rS4_eq] at hnb
    exact shape_barArrive_nb hp hc Shard5.code_bar_12 hnb hf
  | wq =>
    rw [hs] at hc hf; simp only [Ev, hs, pollOff, pollW]; simp only [SiteRegs, hs] at hsr
    have h1 := hsr.2.2.2.2.2.2.2.2.2.1; have h2 := hsr.2.2.2.2.2.2.2.2.2.2.1
    simp only [rS4b_eq] at h1 h2
    exact shape_mbarWait hp (by decide) (by decide) hc Shard4.code_mbarWait_33 h1 h2 hf
  | ws r =>
    rw [hs] at hc hf; simp only [Ev, hs, pollOff, pollW]; simp only [SiteRegs, hs] at hsr
    cases r
    · have h1 := hsr.2.2.1.2.2.2.2.1; have h2 := (hsr.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)).2
      simp only [rS4_eq, rS4b_eq] at h1 h2
      exact shape_mbarWait hp (by decide) (by decide) hc Shard4.code_mbarWait_34 h1 h2 hf
    · have h1 := hsr.2.2.2.2.2.2.2.2.2.1; have h2 := hsr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [rS4c_eq] at h1 h2
      exact shape_mbarWait hp (by decide) (by decide) hc Shard4.code_mbarWait_37 h1 h2 hf
    · have h1 := hsr.2.2.2.1; have h2 := hsr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [rS5_eq, rS4c_eq] at h1 h2
      exact shape_mbarWait hp (by decide) (by decide) hc Shard5.code_mbarWait_40 h1 h2 hf
  | wb b =>
    rw [hs] at hc hf; simp only [Ev, hs, pollOff, pollW]; simp only [SiteRegs, hs] at hsr
    cases b
    · have h1 := hsr.2.2.1.2.2.2.2.2.1; have h2 := (hsr.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)).2
      simp only [rS4_eq, rS4b_eq] at h1 h2
      exact shape_mbarWait hp (by decide) (by decide) hc Shard4.code_mbarWait_35 h1 h2 hf
    · rcases hsr.2.2.2.2.2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hbp, _, _, _, _, _,
        hwb, _, _, _, _, _, _, _, _, _⟩
      have h1 := hwb (by decide)
      have h2 := hbp
      simp only [rS4c_eq] at h1 h2
      exact shape_mbarWait hp (by decide) (by decide) hc Shard4.code_mbarWait_38 h1 h2 hf
  | pwend r =>
    rw [hs] at hc hf; simp only [Ev, hs, pollOff, pollW]; simp only [SiteRegs, hs] at hsr
    cases r
    · rcases hsr with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hpw⟩
      have h1 := (hpw (by decide)).1; have h2 := (hpw (by decide)).2
      simp only [rS4b_eq] at h1 h2
      exact shape_mbarWait hp (by decide) (by decide) hc Shard4.code_mbarWait_36 h1 h2 hf
    · rcases hsr with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        hpp, _, _, _, _, _, _, _, _, _, _, _, _, hpw⟩
      have h1 := hpw (by decide); have h2 := hpp
      simp only [rS5_eq, rS4c_eq] at h1 h2
      exact shape_mbarWait hp (by decide) (by decide) hc Shard5.code_mbarWait_39 h1 h2 hf
    · rcases hsr with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpp, _, _, _, hpw⟩
      have h1 := hpw (by decide); have h2 := hpp
      simp only [rS5_eq, rS4c_eq] at h1 h2
      exact shape_mbarWait hp (by decide) (by decide) hc Shard5.code_mbarWait_41 h1 h2 hf
  | wend l =>
    rw [hs] at hc hf; simp only [Ev, hs, pollOff, pollW]; simp only [SiteRegs, hs] at hsr
    have h1 := hsr.2; have h2 := hsr.1
    simp only [rS5_eq, rS4c_eq] at h1 h2
    exact shape_mbarWait hp (by decide) (by decide) hc Shard5.code_mbarWait_42 h1 h2 hf
  | barr b =>
    rw [hs] at hc hf; simp only [Ev, hs, arrOff]; simp only [SiteRegs, hs] at hsr
    cases b
    · rcases hsr.2.2.2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hbar, _⟩
      have h1 := (hbar (by decide)).1; have h2 := (hbar (by decide)).2
      simp only [rS4b_eq] at h1 h2
      exact shape_mbarArrive hp (by decide) (by decide) (by decide) hc Shard4.code_mbarArrive_10
        h1 h2 hf
    · rcases hsr.2.2.2.2.2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, hbar, _, _, _, _, _, _⟩
      have h1 := (hbar (by decide)).1; have h2 := (hbar (by decide)).2
      simp only [rS4c_eq] at h1 h2
      exact shape_mbarArrive hp (by decide) (by decide) (by decide) hc Shard4.code_mbarArrive_13
        h1 h2 hf
  | parr r =>
    rw [hs] at hc hf; simp only [Ev, hs, arrOff]; simp only [SiteRegs, hs] at hsr
    cases r
    · rcases hsr with ⟨_, _, _, _, _, h1, _, _, _, _, h2f, _, _⟩
      have h2 := h2f (by decide)
      simp only [rS4b_eq] at h1 h2
      exact shape_mbarArrive hp (by decide) (by decide) (by decide) hc Shard4.code_mbarArrive_11
        h1 h2 hf
    · rcases hsr with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, hpa, _, _⟩
      have h1 := (hpa (by decide)).1; have h2 := (hpa (by decide)).2
      simp only [rS5_eq] at h1 h2
      exact shape_mbarArrive hp (by decide) (by decide) (by decide) hc Shard5.code_mbarArrive_14
        h1 h2 hf
    · rcases hsr with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, h2f, _, _⟩
      have h2 := h2f (by decide)
      simp only [rS5_eq] at h1 h2
      exact shape_mbarArrive hp (by decide) (by decide) (by decide) hc Shard5.code_mbarArrive_16
        h1 h2 hf
  | parr2 r =>
    rw [hs] at hc hf; simp only [Ev, hs, arrOff]; simp only [SiteRegs, hs] at hsr
    cases r
    · rcases hsr with ⟨_, _, _, _, _, _, _, _, _, _, _, hpa2, _⟩
      have h1 := (hpa2 (by decide)).1; have h2 := (hpa2 (by decide)).2
      simp only [rS4b_eq] at h1 h2
      exact shape_mbarArrive hp (by decide) (by decide) (by decide) hc Shard4.code_mbarArrive_12
        h1 h2 hf
    · rcases hsr with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, hpa2, _⟩
      have h1 := (hpa2 (by decide)).1; have h2 := (hpa2 (by decide)).2
      simp only [rS5_eq] at h1 h2
      exact shape_mbarArrive hp (by decide) (by decide) (by decide) hc Shard5.code_mbarArrive_15
        h1 h2 hf
    · rcases hsr with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpa2, _⟩
      have h1 := (hpa2 (by decide)).1; have h2 := (hpa2 (by decide)).2
      simp only [rS5_eq] at h1 h2
      exact shape_mbarArrive hp (by decide) (by decide) (by decide) hc Shard5.code_mbarArrive_17
        h1 h2 hf
  | word k =>
    rw [hs] at hc hf; simp only [Ev, hs]
    cases k
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_48)
      exact fires_mem_load_rdOrUb rfl rfl rfl rfl rfl rfl hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_49)
      exact fires_mem_load_rdOrUb rfl rfl rfl rfl rfl rfl hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_load_85)
      exact fires_mem_load_rdOrUb rfl rfl rfl rfl rfl rfl hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_load_86)
      exact fires_mem_load_rdOrUb rfl rfl rfl rfl rfl rfl hf
  | q0 =>
    rw [hs] at hc hf; simp only [Ev, hs]
    obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_50)
    exact fires_mem_load_rdOrUb rfl rfl rfl rfl rfl rfl hf
  | q1 =>
    rw [hs] at hc hf; simp only [Ev, hs]
    obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_51)
    exact fires_mem_load_rdOrUb rfl rfl rfl rfl rfl rfl hf
  | uk =>
    rw [hs] at hc hf; simp only [Ev, hs]
    obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_52)
    exact fires_mem_load_rdOrUb rfl rfl rfl rfl rfl rfl hf
  | bld b c =>
    rw [hs] at hc hf; simp only [Ev, hs]
    obtain rfl := Option.some.inj (hc.symm.trans (bldInstr_code b c))
    have hld := bldInstr_isLoad b c
    cases hbi : bldInstr b c with
    | mk gd op =>
      rw [hbi] at hld hf
      cases gd with
      | some _ => cases hld
      | none =>
        cases op with
        | mem a =>
          obtain ⟨hk, hnc, hr, hl, hsem, br, bw, hb⟩ := hld
          exact fires_mem_load_rdOrUb hr hl hb hk hsem hnc hf
        | _ => cases hld
  | vote l =>
    rw [hs] at hc hf; simp only [Ev, hs, votePredS]; simp only [SiteRegs, hs] at hsr
    cases l
    · have hpr := hsr.2.2.2.2.2.2.2; simp only [rS4_eq] at hpr
      have hcta : ctaOf L g false = ctaW L g := by
        have := hp.cluster.2.2
        simp only [ctaOf, ctaW, Launch.oneDim_ctaidOf this, Dim3.get]
        apply BitVec.eq_of_toNat_eq
        simp only [truncBits, BitVec.toNat_ofNat]
        have hdiv : g / L.block < 2 ^ 32 := by
          have hgr := hp.grid
          have hbl := hp.block
          have hth : g < L.grid * L.block := hg
          have : g / L.block < L.grid := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth)
          omega
        simp only [Nat.mod_eq_of_lt (by omega : g / L.block < 2 ^ 64),
          Nat.mod_eq_of_lt hdiv]
      obtain ⟨b, he, -⟩ := site_vote hc Shard4.code_vote_6 hm1 (by decide) hb32 hpr hf
      exact ⟨b, by rw [he, hcta]; simp⟩
    · have hpr := hsr.2.2.2.2.2; simp only [rS5b_eq] at hpr
      obtain ⟨b, he, -⟩ := site_vote hc Shard5.code_vote_7 hm1 (by decide) hb32 hpr hf
      exact ⟨b, by rw [he]; simp⟩
  | down k =>
    rw [hs] at hc hf; simp only [Ev, hs]; simp only [SiteRegs, hs] at hsr
    cases k
    · have hw := hsr.2.2; simp only [rS4_eq] at hw
      exact shape_shfl_site hp hc Shard4.code_shfl_306 hw
        (readBits_imm (n := 1) (by decide)) (readBits_imm (n := 31) (by decide)) hf
    · have hw := hsr.2.2.2.2.2.2.2.2.1; simp only [rS4_eq] at hw
      exact shape_shfl_site hp hc Shard4.code_shfl_313 hw
        (readBits_imm (n := 1) (by decide)) (readBits_imm (n := 31) (by decide)) hf
    · have hw := hsr.2.2.2.2; simp only [rS5b_eq] at hw
      exact shape_shfl_site hp hc Shard5.code_shfl_322 hw
        (readBits_imm (n := 1) (by decide)) (readBits_imm (n := 31) (by decide)) hf
    · have hw := hsr.2.2.2.2.2.2.2.2.2.1; simp only [rS5b_eq] at hw
      exact shape_shfl_site hp hc Shard5.code_shfl_329 hw
        (readBits_imm (n := 1) (by decide)) (readBits_imm (n := 31) (by decide)) hf
  | up k j =>
    rw [hs] at hc hf; simp only [Ev, hs, partialAt]; simp only [SiteRegs, hs] at hsr
    cases k <;> fin_cases j
    · have ha := hsr.2.2.2.2.1; simp only [rS4_eq] at ha
      exact shape_shfl_site hp hc Shard4.code_shfl_307 ha
        (readBits_imm (n := 1) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.1 (by decide); simp only [rS4_eq] at ha
      exact shape_shfl_site hp hc Shard4.code_shfl_308 ha
        (readBits_imm (n := 2) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.1 (by decide); simp only [rS4_eq] at ha
      exact shape_shfl_site hp hc Shard4.code_shfl_309 ha
        (readBits_imm (n := 4) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.1 (by decide); simp only [rS4_eq] at ha
      exact shape_shfl_site hp hc Shard4.code_shfl_310 ha
        (readBits_imm (n := 8) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.2 (by decide); simp only [rS4_eq] at ha
      exact shape_shfl_site hp hc Shard4.code_shfl_311 ha
        (readBits_imm (n := 16) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.2.1; simp only [rS4_eq] at ha
      exact shape_shfl_site hp hc Shard4.code_shfl_314 ha
        (readBits_imm (n := 1) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.2.2.2.1 (by decide); simp only [rS4_eq] at ha
      exact shape_shfl_site hp hc Shard4.code_shfl_315 ha
        (readBits_imm (n := 2) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.2.2.2.2.1 (by decide); simp only [rS4_eq] at ha
      exact shape_shfl_site hp hc Shard4.code_shfl_316 ha
        (readBits_imm (n := 4) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide); simp only [rS4_eq] at ha
      exact shape_shfl_site hp hc Shard4.code_shfl_317 ha
        (readBits_imm (n := 8) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide); simp only [rS4_eq] at ha
      exact shape_shfl_site hp hc Shard4.code_shfl_318 ha
        (readBits_imm (n := 16) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.1; simp only [rS5b_eq] at ha
      exact shape_shfl_site hp hc Shard5.code_shfl_323 ha
        (readBits_imm (n := 1) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.1 (by decide); simp only [rS5b_eq] at ha
      exact shape_shfl_site hp hc Shard5.code_shfl_324 ha
        (readBits_imm (n := 2) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.2.1 (by decide); simp only [rS5b_eq] at ha
      exact shape_shfl_site hp hc Shard5.code_shfl_325 ha
        (readBits_imm (n := 4) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.2.2.1 (by decide); simp only [rS5b_eq] at ha
      exact shape_shfl_site hp hc Shard5.code_shfl_326 ha
        (readBits_imm (n := 8) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.2.2.2 (by decide); simp only [rS5b_eq] at ha
      exact shape_shfl_site hp hc Shard5.code_shfl_327 ha
        (readBits_imm (n := 16) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.2.2.1; simp only [rS5b_eq] at ha
      exact shape_shfl_site hp hc Shard5.code_shfl_330 ha
        (readBits_imm (n := 1) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.2.2.2.2.1 (by decide); simp only [rS5b_eq] at ha
      exact shape_shfl_site hp hc Shard5.code_shfl_331 ha
        (readBits_imm (n := 2) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide); simp only [rS5b_eq] at ha
      exact shape_shfl_site hp hc Shard5.code_shfl_332 ha
        (readBits_imm (n := 4) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide); simp only [rS5b_eq] at ha
      exact shape_shfl_site hp hc Shard5.code_shfl_333 ha
        (readBits_imm (n := 8) (by decide)) (readBits_imm (n := 0) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide); simp only [rS5b_eq] at ha
      exact shape_shfl_site hp hc Shard5.code_shfl_334 ha
        (readBits_imm (n := 16) (by decide)) (readBits_imm (n := 0) (by decide)) hf
  | total k =>
    rw [hs] at hc hf; simp only [Ev, hs]; simp only [SiteRegs, hs] at hsr
    cases k
    · have ha := hsr.2.2.2.2.2; simp only [rS4_eq] at ha
      exact shape_shfl_site hp hc Shard4.code_shfl_312 ha
        (readBits_imm (n := 31) (by decide)) (readBits_imm (n := 31) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.2.2; simp only [rS4_eq] at ha
      exact shape_shfl_site hp hc Shard4.code_shfl_319 ha
        (readBits_imm (n := 31) (by decide)) (readBits_imm (n := 31) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2; simp only [rS5b_eq] at ha
      exact shape_shfl_site hp hc Shard5.code_shfl_328 ha
        (readBits_imm (n := 31) (by decide)) (readBits_imm (n := 31) (by decide)) hf
    · have ha := hsr.2.2.2.2.2.2.2.2.2.2; simp only [rS5b_eq] at ha
      exact shape_shfl_site hp hc Shard5.code_shfl_335 ha
        (readBits_imm (n := 31) (by decide)) (readBits_imm (n := 31) (by decide)) hf
  | pre l =>
    rw [hs] at hc hf; simp only [Ev, hs]; simp only [SiteRegs, hs] at hsr
    cases l
    · have ha := hsr.2.2.2.2.2.1; have hb := hsr.2.2.2.2.2.2.2.2.1
      simp only [rS4_eq] at ha hb
      exact shape_shfl_site hp hc Shard4.code_shfl_320 ha (readBits_w32 hb)
        (readBits_imm (n := 31) (by decide)) hf
    · have ha := hsr.2.2.2.2.1; have hb := hsr.2.2.2.2.2.2
      simp only [rS5b_eq] at ha hb
      exact shape_shfl_site hp hc Shard5.code_shfl_336 ha (readBits_w32 hb)
        (readBits_imm (n := 31) (by decide)) hf
  | tiles l =>
    rw [hs] at hc hf; simp only [Ev, hs]; simp only [SiteRegs, hs] at hsr
    cases l
    · have ha := hsr.2.2.2.2.1; have hb := hsr.2.2.2.2.2.2.2.1
      simp only [rS4_eq] at ha hb
      exact shape_shfl_site hp hc Shard4.code_shfl_321 ha (readBits_w32 hb)
        (readBits_imm (n := 31) (by decide)) hf
    · have ha := hsr.2.2.2.1; have hb := hsr.2.2.2.2.2
      simp only [rS5b_eq] at ha hb
      exact shape_shfl_site hp hc Shard5.code_shfl_337 ha (readBits_w32 hb)
        (readBits_imm (n := 31) (by decide)) hf
  | sld r c =>
    rw [hs] at hc hf; simp only [Ev, hs]
    obtain rfl := Option.some.inj (hc.symm.trans (sldInstr_code r c))
    have hsub0 : t.sub = 0 := by
      have h1 := hat.2.2.1
      simp only [Inv, hs, midOk, or_false] at hi
      rw [h1, hi.1]; rfl
    have hchk : (List.finRange 4).all (fun k =>
        (match sldInstr .first k with | ⟨none, .tcLd _ _ _ none⟩ => true | _ => false) &&
        (match sldInstr .bias k with | ⟨none, .tcLd _ _ _ none⟩ => true | _ => false) &&
        (match sldInstr .plain k with | ⟨none, .tcLd _ _ _ none⟩ => true | _ => false)) = true := by
      decide +kernel
    have hk := fin_all_of_check hchk c
    cases r <;> simp only [Bool.and_eq_true] at hk
    · have h := hk.1.1; cases hsi : sldInstr .first c with
      | mk gd op => rw [hsi] at h hf; cases gd <;> try contradiction
                    cases op <;> try contradiction
                    rename_i ds ta sh red; cases red <;> try contradiction
                    exact fires_tcLd_orUb (.inr hsub0) hf
    · have h := hk.1.2; cases hsi : sldInstr .bias c with
      | mk gd op => rw [hsi] at h hf; cases gd <;> try contradiction
                    cases op <;> try contradiction
                    rename_i ds ta sh red; cases red <;> try contradiction
                    exact fires_tcLd_orUb (.inr hsub0) hf
    · have h := hk.2; cases hsi : sldInstr .plain c with
      | mk gd op => rw [hsi] at h hf; cases gd <;> try contradiction
                    cases op <;> try contradiction
                    rename_i ds ta sh red; cases red <;> try contradiction
                    exact fires_tcLd_orUb (.inr hsub0) hf
  | sldw c =>
    rw [hs] at hc hf; simp only [Ev, hs]
    have hpc_eq : (Site.sldw c).pc = (Site.sld .plain c).pc := rfl
    rw [hpc_eq] at hc hf
    obtain rfl := Option.some.inj (hc.symm.trans (sldInstr_code .plain c))
    simp only [Inv, hs, Site.first, midOk, Bool.false_eq_true, and_false, false_or] at hi
    obtain ⟨hk1, -⟩ := hi
    have hsub1 : t.sub = 1 := by rw [hat.2.2.1, hk1]; rfl
    have hwt : Assumptions.all.any (·.tcLdWait t.pc) = true := by
      rw [hat.1, hs, hpc_eq]; exact tcLdWait_plain c
    simp only [hk1, Fin.val_one, beq_self_eq_true, ↓reduceIte]
    have hchk : (List.finRange 4).all (fun k =>
        match sldInstr .plain k with | ⟨none, .tcLd _ _ _ none⟩ => true | _ => false) = true := by
      decide +kernel
    have h := fin_all_of_check hchk c
    cases hsi : sldInstr .plain c with
    | mk gd op =>
      rw [hsi] at h; cases gd <;> try contradiction
      cases op <;> try contradiction
      rename_i ds ta sh red; cases red <;> try contradiction
      obtain ⟨he, -⟩ := site_tc_ld_wait1 (sldInstr_code .plain c)
        (by rw [sldInstr_code .plain c, hsi]) hwt hsub1 hf
      exact .inl (by rw [he])
  | pst r q =>
    rw [hs] at hc hf; simp only [Ev, hs]
    obtain rfl := Option.some.inj (hc.symm.trans (pstInstr_code r q))
    have hwt : Assumptions.all.any (·.tcStWaitLd t.pc) = (Site.pst r q).delayed := by
      rw [hat.1, hs]; exact tcStWaitLd_pst r q
    have hchk : (List.finRange 4).all (fun k =>
        (match pstInstr .first k with | ⟨none, .tcSt _ _ _⟩ => true | _ => false) &&
        (match pstInstr .bias k with | ⟨none, .tcSt _ _ _⟩ => true | _ => false) &&
        (match pstInstr .plain k with | ⟨none, .tcSt _ _ _⟩ => true | _ => false)) = true := by
      decide +kernel
    have hk := fin_all_of_check hchk q
    have hsub : t.sub = d.k.val := hat.2.2.1
    have hblk : L.block % 32 = 0 := by rw [hp.block]
    cases r <;> simp only [Bool.and_eq_true] at hk
    · have h := hk.1.1; cases hpi : pstInstr .first q with
      | mk gd op =>
        rw [hpi] at h hf; cases gd <;> try contradiction
        cases op <;> try contradiction
        have hres := fires_tcSt_orUb hblk hf
        rwa [hwt, hsub] at hres
    · have h := hk.1.2; cases hpi : pstInstr .bias q with
      | mk gd op =>
        rw [hpi] at h hf; cases gd <;> try contradiction
        cases op <;> try contradiction
        have hres := fires_tcSt_orUb hblk hf
        rwa [hwt, hsub] at hres
    · have h := hk.2; cases hpi : pstInstr .plain q with
      | mk gd op =>
        rw [hpi] at h hf; cases gd <;> try contradiction
        cases op <;> try contradiction
        have hres := fires_tcSt_orUb hblk hf
        rwa [hwt, hsub] at hres
  | pwst r k =>
    rw [hs] at hc hf; simp only [Ev, hs]
    cases r <;> fin_cases k
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_22)
      exact fires_tcWaitSt_orUb hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_24)
      exact fires_tcWaitSt_orUb hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_32)
      exact fires_tcWaitSt_orUb hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_34)
      exact fires_tcWaitSt_orUb hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_42)
      exact fires_tcWaitSt_orUb hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_44)
      exact fires_tcWaitSt_orUb hf
  | stat pl =>
    rw [hs] at hc hf; simp only [Ev, hs]
    cases pl
    · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_store_12)
      exact fires_mem_store_wrOrUb rfl hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_store_13)
      exact fires_mem_store_wrOrUb rfl hf
  | fin k =>
    rw [hs] at hc hf; simp only [Ev, hs]
    fin_cases k
    · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_store_14)
      exact fires_mem_store_wrOrUb rfl hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_store_15)
      exact fires_mem_store_wrOrUb rfl hf
  | fence b =>
    rw [hs] at hc hf; simp only [Ev, hs]
    cases b
    · obtain ⟨he, -⟩ := site_fence_proxy hc Shard4.code_fence_1 hf
      exact ⟨_, _, by rw [he]⟩
    · obtain ⟨he, -⟩ := site_fence_proxy hc Shard4.code_fence_2 hf
      exact ⟨_, _, by rw [he]⟩
  | pws r =>
    rw [hs] at hc hf; simp only [Ev, hs]
    cases r
    · exact shape_warpBar_site hp hc Shard4.code_bar_6 hf
    · exact shape_warpBar_site hp hc Shard5.code_bar_9 hf
    · exact shape_warpBar_site hp hc Shard5.code_bar_11 hf
  | pel r =>
    rw [hs] at hc hf; simp only [Ev, hs]
    cases r
    · exact shape_elect_site hp hc Shard4.code_elect_58 hf
    · exact shape_elect_site hp hc Shard5.code_elect_59 hf
    · exact shape_elect_site hp hc Shard5.code_elect_60 hf
  | exit l =>
    rw [hs] at hc hf; simp only [Ev, hs]
    have hce : kernel.code[(Site.exit l).pc]? = some ⟨none, .ret⟩ := by
      cases l <;> simpa [Site.pc, Shard6.pc_exit_0, Shard6.instr_exit_0] using Shard6.code_exit_0
    obtain ⟨he, -⟩ := site_ret hc hce hf
    rw [he]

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
/-! ### `pwend`: round-end paths -/

/-- A local run of `path` from `u` to a clean state at `pc`, registers outside `W` unchanged. -/
private def sc4_Ex (L : Launch) (g : Nat) (path : List (Nat × Instr)) (u : TState) (pc : Nat)
    (W : List Nat) (P : TState → Prop) : Prop :=
  ∃ t', execPath Assumptions.all L g path u = some t' ∧ t'.pc = pc ∧ t'.fault = none ∧
    t'.sub = 0 ∧ t'.acc = [] ∧ (∀ r, r ∉ W → t'.regs r = u.regs r) ∧ P t'

set_option hygiene false in
local macro "sc4_frame" : tactic => `(tactic| (
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Function.update, hr]))

private theorem sc4_trunc32_idem (x : BitVec 64) :
    truncBits 32 (truncBits 32 x) = truncBits 32 x := by
  simp [truncBits]

local macro "sc4_val" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
  try simp only [sel, w32, sub32, add32, shrs, shru, andi, scmpi, scmp, r32, i32,
    sc4_trunc32_idem, PTX.compare, gt_iff_lt, ge_iff_le, Bool.false_eq_true, ↓reduceIte,
    Int.ofNat_lt, Nat.cast_inj, BitVec.natCast_eq_ofNat, $ts,*]))

private theorem sc4_u_beq_s : (some IType.u == some IType.s) = false := rfl
private theorem sc4_tr16_8 : (truncBits 16 (BitVec.ofInt 64 8)).toNat = 8 := by decide
private theorem sc4_min_beq : (IntOp.min false == IntOp.max false) = false := rfl

private theorem sc4_b1 {L : Launch} {g : Nat} {u : TState}
    (hpc : u.pc = 5032) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1062 : u.regs 1062 = some (b32 (g % L.block / 32)))
    (h2535 : u.regs 2535 = some (b32 L.sharedBase)) :
    sc4_Ex L g (Paths4.path_entry_754.take 14) u 5046
      [631, 3966, 3967, 3968, 3969, 3970, 3971, 3972, 3973, 3974, 3975, 3976, 3977, 3978]
      fun t => t.regs 631 = some (.pred (stg L g)) ∧ t.regs 3967 = some (w32 (tidW L g)) ∧
        t.regs 3970 = some (w32 (tmS L g)) ∧ t.regs 3971 = some (w32 (ori (tmS L g) 96)) ∧
        t.regs 3972 = some (w32 (ori (tmS L g) 32)) ∧
        t.regs 3973 = some (w32 (ori (tmS L g) 64)) ∧
        t.regs 3976 = some (w32 (rowSb L g)) ∧ t.regs 3977 = some (w32 (bOff L g)) ∧
        t.regs 3978 = some (w32 (add32 (rowSb L g) (bOff L g))) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1062 h2535; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_754, execLocalA_core, h1062, h2535], rfl, rfl, rfl,
    rfl, by sc4_frame, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals sc4_val [tmS, ori, or32, shl, rowSb, bOff, tidW, stg, warpW]

private theorem sc4_b2 {L : Launch} {g : Nat} {u : TState}
    (hpc : u.pc = 5046) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h3978 : u.regs 3978 = some (w32 (add32 (rowSb L g) (bOff L g)))) :
    sc4_Ex L g ((Paths4.path_entry_754.drop 14).take 16) u 5062
      [3979, 3980, 3981, 3982, 3983, 3984, 3985, 3986,
        3987, 3988, 3989, 3990, 3991, 3992, 3993, 3994]
      fun t => t.regs 3982 = some (w32 (bAddr L g 183408)) ∧
        t.regs 3986 = some (w32 (bAddr L g 183392)) ∧
        t.regs 3990 = some (w32 (bAddr L g 183376)) ∧
        t.regs 3994 = some (w32 (bAddr L g 183360)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h3978; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_754, execLocalA_core, h3978], rfl, rfl, rfl,
    rfl, by sc4_frame, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals sc4_val [bAddr, swz, xor32, addi]

private theorem sc4_b3 {L : Launch} {g : Nat} {u : TState}
    (hpc : u.pc = 5062) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h3978 : u.regs 3978 = some (w32 (add32 (rowSb L g) (bOff L g)))) :
    sc4_Ex L g ((Paths4.path_entry_754.drop 30).take 16) u 5078
      [3995, 3996, 3997, 3998, 3999, 4000, 4001, 4002,
        4003, 4004, 4005, 4006, 4007, 4008, 4009, 4010]
      fun t => t.regs 3998 = some (w32 (bAddr L g 183344)) ∧
        t.regs 4002 = some (w32 (bAddr L g 183328)) ∧
        t.regs 4006 = some (w32 (bAddr L g 183312)) ∧
        t.regs 4010 = some (w32 (bAddr L g 167024)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h3978; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_754, execLocalA_core, h3978], rfl, rfl, rfl,
    rfl, by sc4_frame, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals sc4_val [bAddr, swz, xor32, addi]

private theorem sc4_b4 {L : Launch} {g : Nat} {u : TState}
    (hpc : u.pc = 5078) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h3978 : u.regs 3978 = some (w32 (add32 (rowSb L g) (bOff L g)))) :
    sc4_Ex L g ((Paths4.path_entry_754.drop 46).take 16) u 5094
      [4011, 4012, 4013, 4014, 4015, 4016, 4017, 4018,
        4019, 4020, 4021, 4022, 4023, 4024, 4025, 4026]
      fun t => t.regs 4014 = some (w32 (bAddr L g 167008)) ∧
        t.regs 4018 = some (w32 (bAddr L g 166992)) ∧
        t.regs 4022 = some (w32 (bAddr L g 166976)) ∧
        t.regs 4026 = some (w32 (bAddr L g 166960)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h3978; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_754, execLocalA_core, h3978], rfl, rfl, rfl,
    rfl, by sc4_frame, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals sc4_val [bAddr, swz, xor32, addi]

private theorem sc4_b5 {L : Launch} {g : Nat} {u : TState}
    (hpc : u.pc = 5094) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h3978 : u.regs 3978 = some (w32 (add32 (rowSb L g) (bOff L g)))) :
    sc4_Ex L g ((Paths4.path_entry_754.drop 62).take 8) u 5102
      [4027, 4028, 4029, 4030, 4031, 4032, 4033, 4034]
      fun t => t.regs 4030 = some (w32 (bAddr L g 166944)) ∧
        t.regs 4034 = some (w32 (bAddr L g 166928)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h3978; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_754, execLocalA_core, h3978], rfl, rfl, rfl,
    rfl, by sc4_frame, ?_⟩
  refine ⟨?_, ?_⟩
  all_goals sc4_val [bAddr, swz, xor32, addi]

private theorem sc4_b6 {L : Launch} {g : Nat} {u : TState} {b : BitVec 64}
    (hpc : u.pc = 5102) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h3967 : u.regs 3967 = some (w32 (tidW L g))) (h631 : u.regs 631 = some (.pred (stg L g)))
    (h2535 : u.regs 2535 = some (b32 L.sharedBase)) (h7249 : u.regs 7249 = some (w32 b)) :
    sc4_Ex L g (Paths4.path_entry_754.drop 70) u 5109 [4035, 632, 7249, 1050, 4036, 4037, 3964]
      fun t => t.regs 632 = some (.pred (scmpi .ne .b (andi (tidW L g) 31) 0)) ∧
        t.regs 7249 = some (w32 (addi b (-1))) ∧ t.regs 4037 = some (w32 (sbS L g)) ∧
        t.regs 3964 = some (sbSi L g 80) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h3967 h631 h2535 h7249; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_754, execLocalA_core, h3967, h631, h2535, h7249], rfl,
    rfl, rfl, rfl, by sc4_frame, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals sc4_val [sbS, sbSi, sel16, addi]
  all_goals rfl

private theorem sc4_sub {l1 l2 : List Nat} (h : l1.all (fun r => l2.contains r) = true) :
    l1 ⊆ l2 := fun r hr => by
  have := List.all_eq_true.mp h r hr
  simpa using this

private theorem sc4_b_split : Paths4.path_entry_754 =
    Paths4.path_entry_754.take 14 ++ ((Paths4.path_entry_754.drop 14).take 16 ++
      ((Paths4.path_entry_754.drop 30).take 16 ++ ((Paths4.path_entry_754.drop 46).take 16 ++
        ((Paths4.path_entry_754.drop 62).take 8 ++ Paths4.path_entry_754.drop 70)))) := by
  rfl

/-- The registers written on the bias-round setup path 5032..5108. -/
private def sc4_bW : List Nat :=
  [631, 3966, 3967, 3968, 3969, 3970, 3971, 3972, 3973, 3974, 3975, 3976, 3977, 3978] ++
    (List.range 56).map (3979 + ·) ++ [4035, 632, 7249, 1050, 4036, 4037, 3964]

/-- The bias-round setup path 5032..5108 (to `ws .bias` at 5109). -/
private theorem sc4_bias_run {L : Launch} {g : Nat} {u : TState} {b : BitVec 64}
    (hpc : u.pc = 5032) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1062 : u.regs 1062 = some (b32 (g % L.block / 32)))
    (h2535 : u.regs 2535 = some (b32 L.sharedBase)) (h7249 : u.regs 7249 = some (w32 b)) :
    sc4_Ex L g Paths4.path_entry_754 u 5109 sc4_bW
      fun t => t.regs 631 = some (.pred (stg L g)) ∧
        t.regs 632 = some (.pred (scmpi .ne .b (andi (tidW L g) 31) 0)) ∧
        t.regs 3964 = some (sbSi L g 80) ∧
        t.regs 3970 = some (w32 (tmS L g)) ∧ t.regs 3971 = some (w32 (ori (tmS L g) 96)) ∧
        t.regs 3972 = some (w32 (ori (tmS L g) 32)) ∧
        t.regs 3973 = some (w32 (ori (tmS L g) 64)) ∧
        t.regs 3976 = some (w32 (rowSb L g)) ∧ t.regs 3977 = some (w32 (bOff L g)) ∧
        t.regs 4037 = some (w32 (sbS L g)) ∧ t.regs 7249 = some (w32 (addi b (-1))) ∧
        ∀ i : Fin 14,
          t.regs (3982 + 4 * i.val) = some (w32 (bAddr L g (bOffs.getD i.val 0))) := by
  obtain ⟨t1, e1, p1, f1, s1, a1, fr1, q1⟩ := sc4_b1 hpc hf hs ha h1062 h2535
  obtain ⟨c631, c3967, c3970, c3971, c3972, c3973, c3976, c3977, c3978⟩ := q1
  obtain ⟨t2, e2, p2, f2, s2, a2, fr2, q2⟩ := sc4_b2 p1 f1 s1 a1 c3978
  obtain ⟨t3, e3, p3, f3, s3, a3, fr3, q3⟩ := sc4_b3 p2 f2 s2 a2
    ((fr2 _ (by decide)).trans c3978)
  obtain ⟨t4, e4, p4, f4, s4, a4, fr4, q4⟩ := sc4_b4 p3 f3 s3 a3
    ((fr3 _ (by decide)).trans ((fr2 _ (by decide)).trans c3978))
  obtain ⟨t5, e5, p5, f5, s5, a5, fr5, q5⟩ := sc4_b5 p4 f4 s4 a4
    ((fr4 _ (by decide)).trans ((fr3 _ (by decide)).trans ((fr2 _ (by decide)).trans c3978)))
  have k5 : ∀ r, r ∈ [3967, 631, 2535, 7249, 3970, 3971, 3972, 3973, 3976, 3977] →
      t5.regs r = t1.regs r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [fr5 r (by rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide),
      fr4 r (by rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide),
      fr3 r (by rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide),
      fr2 r (by rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide)]
  obtain ⟨t6, e6, p6, f6, s6, a6, fr6, q6⟩ := sc4_b6 p5 f5 s5 a5
    ((k5 3967 (by simp)).trans c3967) ((k5 631 (by simp)).trans c631)
    ((k5 2535 (by simp)).trans ((fr1 _ (by decide)).trans h2535))
    ((k5 7249 (by simp)).trans ((fr1 _ (by decide)).trans h7249))
  obtain ⟨d632, d7249, d4037, d3964⟩ := q6
  refine ⟨t6, ?_, p6, f6, s6, a6, ?_, ?_⟩
  · rw [sc4_b_split]
    exact execPath_append e1 (execPath_append e2 (execPath_append e3 (execPath_append e4
      (execPath_append e5 e6))))
  · intro r hr
    have hn : ∀ l, l ⊆ sc4_bW → r ∉ l := fun l hl h => hr (hl h)
    rw [fr6 r (hn _ (sc4_sub (by decide +kernel))), fr5 r (hn _ (sc4_sub (by decide +kernel))),
      fr4 r (hn _ (sc4_sub (by decide +kernel))), fr3 r (hn _ (sc4_sub (by decide +kernel))),
      fr2 r (hn _ (sc4_sub (by decide +kernel))), fr1 r (hn _ (sc4_sub (by decide +kernel)))]
  · have k6 : ∀ r, r ∉ [4035, 632, 7249, 1050, 4036, 4037, 3964] → t6.regs r = t5.regs r :=
      fr6
    refine ⟨(k6 _ (by decide)).trans ((k5 631 (by simp)).trans c631), d632, d3964,
      (k6 _ (by decide)).trans ((k5 3970 (by simp)).trans c3970),
      (k6 _ (by decide)).trans ((k5 3971 (by simp)).trans c3971),
      (k6 _ (by decide)).trans ((k5 3972 (by simp)).trans c3972),
      (k6 _ (by decide)).trans ((k5 3973 (by simp)).trans c3973),
      (k6 _ (by decide)).trans ((k5 3976 (by simp)).trans c3976),
      (k6 _ (by decide)).trans ((k5 3977 (by simp)).trans c3977), d4037, d7249, fun i => ?_⟩
    obtain ⟨b0, b1, b2, b3⟩ := q2
    obtain ⟨b4, b5, b6, b7⟩ := q3
    obtain ⟨b8, b9, b10, b11⟩ := q4
    obtain ⟨b12, b13⟩ := q5
    fin_cases i <;> simp only [bOffs, List.getD_cons_succ,
      List.getD_cons_zero] <;> rw [k6 _ (by decide)]
    · rw [fr5 _ (by decide), fr4 _ (by decide), fr3 _ (by decide)]; exact b0
    · rw [fr5 _ (by decide), fr4 _ (by decide), fr3 _ (by decide)]; exact b1
    · rw [fr5 _ (by decide), fr4 _ (by decide), fr3 _ (by decide)]; exact b2
    · rw [fr5 _ (by decide), fr4 _ (by decide), fr3 _ (by decide)]; exact b3
    · rw [fr5 _ (by decide), fr4 _ (by decide)]; exact b4
    · rw [fr5 _ (by decide), fr4 _ (by decide)]; exact b5
    · rw [fr5 _ (by decide), fr4 _ (by decide)]; exact b6
    · rw [fr5 _ (by decide), fr4 _ (by decide)]; exact b7
    · rw [fr5 _ (by decide)]; exact b8
    · rw [fr5 _ (by decide)]; exact b9
    · rw [fr5 _ (by decide)]; exact b10
    · rw [fr5 _ (by decide)]; exact b11
    · exact b12
    · exact b13

private theorem sc4_p800 {L : Launch} {g : Nat} {u : TState}
    (hpc : u.pc = 6661) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1062 : u.regs 1062 = some (b32 (g % L.block / 32)))
    (h2535 : u.regs 2535 = some (b32 L.sharedBase)) :
    sc4_Ex L g Paths5.path_entry_800 u 6676
      [644, 5176, 5177, 5178, 5179, 5180, 5181, 5182, 5183, 5184, 5185, 1055, 5186, 5187, 5126]
      fun t => t.regs 5126 = some (sbSi L g 80) ∧
        t.regs 5176 = some (w32 (sel (stg L g) (i32 128) (i32 0))) ∧
        t.regs 5177 = some (w32 (tidW L g)) ∧ t.regs 5180 = some (w32 (tmS L g)) ∧
        t.regs 5181 = some (w32 (ori (tmS L g) 96)) ∧
        t.regs 5182 = some (w32 (ori (tmS L g) 32)) ∧
        t.regs 5183 = some (w32 (ori (tmS L g) 64)) ∧
        t.regs 5184 = some (w32 (ori (tmS L g) 112)) ∧
        t.regs 5185 = some (w32 (ori (tmS L g) 80)) ∧ t.regs 5187 = some (w32 (sbS L g)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1062 h2535; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths5.path_entry_800, execLocalA_core, h1062, h2535], rfl, rfl, rfl,
    rfl, by sc4_frame, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals sc4_val [tmS, ori, or32, shl, tidW, stg, warpW, sbS, sbSi, sel16, addi,
    sc4_u_beq_s, sc4_tr16_8]

private theorem sc4_p818 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState}
    (hpc : u.pc = 7605) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1062 : u.regs 1062 = some (b32 (g % L.block / 32)))
    (h2535 : u.regs 2535 = some (b32 L.sharedBase))
    (h1215 : u.regs 1215 = some (w32 (laneW L g))) :
    sc4_Ex L g Paths5.path_entry_818 u 7614
      [7151, 652, 653, 5809, 5810, 5811, 5812, 5813, 5814]
      fun t => t.regs 7151 = some (w32 (paramW p.batch)) ∧
        t.regs 652 = some (.pred (scmp .gt .s (laneW L g) (paramW p.batch))) ∧
        t.regs 5814 = some (w32 (statA L g)) := by
  have hp19 := param19_eq hp
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1062 h2535 h1215; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths5.path_entry_818, execLocalA_core, h1062, h2535, h1215, hp19],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  all_goals sc4_val [statA, paramW, or32, shl, tidW, stg, warpW]

private theorem sc4_p798a {L : Launch} {g : Nat} {u : TState} {a b : BitVec 64}
    (hpc : u.pc = 6654) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1229 : u.regs 1229 = some (w32 a)) (h1359 : u.regs 1359 = some (w32 b)) :
    sc4_Ex L g (Paths5.path_entry_798.take 1) u 6655 [1491]
      fun t => t.regs 1491 = some (w32 (min32 a b)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1229 h1359; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths5.path_entry_798, execLocalA_core, h1229, h1359],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  sc4_val [min32, sc4_min_beq]
  rfl

private theorem sc4_p798c {L : Launch} {g : Nat} {u : TState} {a : BitVec 64}
    (hpc : u.pc = 6655) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1491 : u.regs 1491 = some (w32 a)) :
    sc4_Ex L g ((Paths5.path_entry_798.drop 1).take 1) u 6656 [643]
      fun t => t.regs 643 = some (.pred (scmpi .lt .s a 1)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1491; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths5.path_entry_798, execLocalA_core, h1491],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  sc4_val []
  rfl

private theorem sc4_p798b {L : Launch} {g : Nat} {u : TState} {c : Bool}
    (hpc : u.pc = 6656) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h643 : u.regs 643 = some (.pred c)) :
    sc4_Ex L g (Paths5.path_entry_798.drop 2) u (if c then 7605 else 6657) [] fun _ => True := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h643; subst hpc hf hs ha
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨_, by pcc_sm [Paths5.path_entry_798, execLocalA_core, h643], rfl, rfl, rfl, rfl,
      by intro _ _; rfl, trivial⟩

private theorem sc4_p799 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} {a : BitVec 64}
    (hpc : u.pc = 6657) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1491 : u.regs 1491 = some (w32 a)) :
    sc4_Ex L g (Paths5.path_entry_799.take 3) u 6660 [7254, 7133, 8692]
      fun t => t.regs 7254 = some (w32 (neg32z a)) ∧
        t.regs 7133 = some (w32 (paramW p.scaleLog2Bits)) ∧
        t.regs 8692 = some (joinValue (w32 (paramW p.scaleLog2Bits))
          (w32 (paramW p.scaleLog2Bits))) := by
  have hp12 := param12_eq hp
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1491; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths5.path_entry_799, execLocalA_core, h1491, hp12], rfl, rfl,
    rfl, rfl, by sc4_frame, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  all_goals sc4_val [neg32z, paramW, _root_.zero_sub]

private theorem sc4_f1a {L : Launch} {g : Nat} {u : TState} {a b : BitVec 64}
    (hpc : u.pc = 5006) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1228 : u.regs 1228 = some (w32 a))
    (h1226 : u.regs 1226 = some (w32 b)) :
    sc4_Ex L g ((Paths4.path_entry_752.drop 129).take 1) u 5007 [3954]
      fun t => t.regs 3954 = some (w32 (min32 a b)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1228 h1226; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_752, execLocalA_core, h1228, h1226],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  all_goals sc4_val [min32, sc4_min_beq]
  all_goals rfl

private theorem sc4_f1b {L : Launch} {g : Nat} {u : TState} {b m : BitVec 64}
    (hpc : u.pc = 5007) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1226 : u.regs 1226 = some (w32 b))
    (h3954 : u.regs 3954 = some (w32 m)) :
    sc4_Ex L g ((Paths4.path_entry_752.drop 130).take 1) u 5008 [3955]
      fun t => t.regs 3955 = some (w32 (sub32 b m)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1226 h3954; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_752, execLocalA_core, h1226, h3954],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  all_goals sc4_val []

private theorem sc4_f1c {L : Launch} {g : Nat} {u : TState} {s : BitVec 64}
    (hpc : u.pc = 5008) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h3955 : u.regs 3955 = some (w32 s)) :
    sc4_Ex L g ((Paths4.path_entry_752.drop 131).take 1) u 5009 [1359]
      fun t => t.regs 1359 = some (w32 (maxi s 0)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h3955; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_752, execLocalA_core, h3955],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  all_goals sc4_val [maxi, max32]

private theorem sc4_f2a0 {L : Launch} {g : Nat} {u : TState} {a : BitVec 64}
    (hpc : u.pc = 5009) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1225 : u.regs 1225 = some (w32 a)) :
    sc4_Ex L g ((Paths4.path_entry_752.drop 132).take 1) u 5010 [3956]
      fun t => t.regs 3956 = some (w32 (addi a (-256))) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1225; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_752, execLocalA_core, h1225],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  all_goals sc4_val [addi]

private theorem sc4_f2a1 {L : Launch} {g : Nat} {u : TState} {x : BitVec 64}
    (hpc : u.pc = 5010) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h3956 : u.regs 3956 = some (w32 x)) :
    sc4_Ex L g ((Paths4.path_entry_752.drop 133).take 1) u 5011 [3957]
      fun t => t.regs 3957 = some (w32 (shrs x 31)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h3956; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_752, execLocalA_core, h3956],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  all_goals sc4_val []

private theorem sc4_f2a2 {L : Launch} {g : Nat} {u : TState} {y : BitVec 64}
    (hpc : u.pc = 5011) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h3957 : u.regs 3957 = some (w32 y)) :
    sc4_Ex L g ((Paths4.path_entry_752.drop 134).take 1) u 5012 [3958]
      fun t => t.regs 3958 = some (w32 (shru y 25)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h3957; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_752, execLocalA_core, h3957],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  all_goals sc4_val []

private theorem sc4_f2a3 {L : Launch} {g : Nat} {u : TState} {x z : BitVec 64}
    (hpc : u.pc = 5012) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h3956 : u.regs 3956 = some (w32 x))
    (h3958 : u.regs 3958 = some (w32 z)) :
    sc4_Ex L g ((Paths4.path_entry_752.drop 135).take 1) u 5013 [3959]
      fun t => t.regs 3959 = some (w32 (add32 x z)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h3956 h3958; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_752, execLocalA_core, h3956, h3958],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  all_goals sc4_val []

private theorem sc4_f2a4 {L : Launch} {g : Nat} {u : TState} {s : BitVec 64}
    (hpc : u.pc = 5013) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h3959 : u.regs 3959 = some (w32 s)) :
    sc4_Ex L g ((Paths4.path_entry_752.drop 136).take 1) u 5014 [3960]
      fun t => t.regs 3960 = some (w32 (shrs s 7)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h3959; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_752, execLocalA_core, h3959],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  all_goals sc4_val []

private theorem sc4_f2a5 {L : Launch} {g : Nat} {u : TState} {s : BitVec 64}
    (hpc : u.pc = 5014) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h3959 : u.regs 3959 = some (w32 s)) :
    sc4_Ex L g ((Paths4.path_entry_752.drop 137).take 1) u 5015 [3961]
      fun t => t.regs 3961 = some (w32 (andi s (-128))) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h3959; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_752, execLocalA_core, h3959],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  all_goals sc4_val []

private theorem sc4_f2b {L : Launch} {g : Nat} {u : TState} {r x : BitVec 64}
    (hpc : u.pc = 5015) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h3956 : u.regs 3956 = some (w32 x))
    (h3961 : u.regs 3961 = some (w32 r)) :
    sc4_Ex L g ((Paths4.path_entry_752.drop 138).take 1) u 5016 [627]
      fun t => t.regs 627 = some (.pred (scmp .ne .b x r)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h3956 h3961; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_752, execLocalA_core, h3956, h3961],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  all_goals sc4_val []
  all_goals rfl

private theorem sc4_f2d {L : Launch} {g : Nat} {u : TState} {x : BitVec 64}
    (hpc : u.pc = 5016) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h3956 : u.regs 3956 = some (w32 x)) :
    sc4_Ex L g ((Paths4.path_entry_752.drop 139).take 1) u 5017 [628]
      fun t => t.regs 628 = some (.pred (scmpi .lt .s x 0)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h3956; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_752, execLocalA_core, h3956],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  all_goals sc4_val []
  all_goals rfl

private theorem sc4_f2e {L : Launch} {g : Nat} {u : TState} {c1 c2 : Bool}
    (hpc : u.pc = 5017) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h628 : u.regs 628 = some (.pred c1))
    (h627 : u.regs 627 = some (.pred c2)) :
    sc4_Ex L g ((Paths4.path_entry_752.drop 140).take 1) u 5018 [629]
      fun t => t.regs 629 = some (.pred (c1 && c2)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h628 h627; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_752, execLocalA_core, h628, h627],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  all_goals sc4_val []

private theorem sc4_f2c {L : Launch} {g : Nat} {u : TState} {q : BitVec 64} {c : Bool}
    (hpc : u.pc = 5018) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h3960 : u.regs 3960 = some (w32 q))
    (h629 : u.regs 629 = some (.pred c)) :
    sc4_Ex L g ((Paths4.path_entry_752.drop 141).take 2) u 5020 [3962, 1360]
      fun t => t.regs 1360 = some (w32 (add32 q (sel c (i32 (-1)) (i32 0)))) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h3960 h629; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_752, execLocalA_core, h3960, h629],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  all_goals sc4_val []

private theorem sc4_f3a {L : Launch} {g : Nat} {u : TState} {a b : BitVec 64}
    (hpc : u.pc = 5020) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1229 : u.regs 1229 = some (w32 a))
    (h1359 : u.regs 1359 = some (w32 b)) :
    sc4_Ex L g ((Paths4.path_entry_752.drop 143).take 1) u 5021 [3963]
      fun t => t.regs 3963 = some (w32 (sub32 a b)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1229 h1359; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_752, execLocalA_core, h1229, h1359],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  all_goals sc4_val []

private theorem sc4_f3b {L : Launch} {g : Nat} {u : TState} {d : BitVec 64}
    (hpc : u.pc = 5021) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h3963 : u.regs 3963 = some (w32 d)) :
    sc4_Ex L g ((Paths4.path_entry_752.drop 144).take 1) u 5022 [630]
      fun t => t.regs 630 = some (.pred (scmpi .lt .s d 1)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h3963; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_752, execLocalA_core, h3963],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  all_goals sc4_val []
  all_goals rfl

private theorem sc4_f3c {L : Launch} {g : Nat} {u : TState}
    (hpc : u.pc = 5022) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = []) :
    sc4_Ex L g ((Paths4.path_entry_752.drop 145).take 2) u 5024 [7258, 7253]
      fun t => t.regs 7258 = some (w32 (i32 1)) ∧
        t.regs 7253 = some (w32 (i32 1)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha ; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_752, execLocalA_core],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  refine ⟨?_, ?_⟩
  all_goals sc4_val []

private theorem sc4_f4 {L : Launch} {g : Nat} {u : TState} {c : Bool}
    (hpc : u.pc = 5024) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h630 : u.regs 630 = some (.pred c)) :
    sc4_Ex L g (Paths4.path_entry_752.drop 147) u (if c then 6654 else 5025) [] fun _ => True := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h630; subst hpc hf hs ha
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨_, by pcc_sm [Paths4.path_entry_752, execLocalA_core, h630], rfl, rfl, rfl, rfl,
      by intro _ _; rfl, trivial⟩

private theorem sc4_f5 {L : Launch} {g : Nat} {u : TState} {a b c y : BitVec 64}
    (hpc : u.pc = 5025) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1359 : u.regs 1359 = some (w32 a)) (h1226 : u.regs 1226 = some (w32 b))
    (h1360 : u.regs 1360 = some (w32 y)) (h1229 : u.regs 1229 = some (w32 c)) :
    sc4_Ex L g (Paths4.path_entry_753.take 6) u 5031 [7248, 1361, 7253, 7249, 7250, 7258]
      fun t => t.regs 7248 = some (w32 (sub32 a b)) ∧ t.regs 1361 = some (w32 (maxi y 0)) ∧
        t.regs 7253 = some (w32 (i32 1)) ∧ t.regs 7249 = some (w32 c) ∧
        t.regs 7250 = some (w32 (i32 1)) ∧ t.regs 7258 = some (w32 (i32 1)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1359 h1226 h1360 h1229; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths4.path_entry_753, execLocalA_core, h1359, h1226, h1360, h1229],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals sc4_val [maxi, max32]

private theorem sc4_h1 {L : Launch} {g : Nat} {u : TState} {pp bp sp nb : BitVec 64}
    (hpc : u.pc = 6647) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7258 : u.regs 7258 = some (w32 pp)) (h7250 : u.regs 7250 = some (w32 bp))
    (h7253 : u.regs 7253 = some (w32 sp)) (h7248 : u.regs 7248 = some (w32 nb)) :
    sc4_Ex L g ((Paths5.path_entry_797.drop 86).take 4) u 6651 [7258, 7250, 7253, 7248]
      fun t => t.regs 7258 = some (w32 (xor32 pp (i32 1))) ∧
        t.regs 7250 = some (w32 (xor32 bp (i32 1))) ∧
        t.regs 7253 = some (w32 (xor32 sp (i32 1))) ∧ t.regs 7248 = some (w32 (addi nb 1)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7258 h7250 h7253 h7248; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths5.path_entry_797, execLocalA_core, h7258, h7250, h7253, h7248],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals sc4_val [xor32, addi]

private theorem sc4_h2 {L : Launch} {g : Nat} {u : TState} {n : BitVec 64}
    (hpc : u.pc = 6651) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7248 : u.regs 7248 = some (w32 n)) :
    sc4_Ex L g ((Paths5.path_entry_797.drop 90).take 1) u 6652 [642]
      fun t => t.regs 642 = some (.pred (scmpi .ne .b n (-1))) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7248; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths5.path_entry_797, execLocalA_core, h7248],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  sc4_val []
  rfl

private theorem sc4_h3 {L : Launch} {g : Nat} {u : TState} {c : Bool}
    (hpc : u.pc = 6653) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h642 : u.regs 642 = some (.pred c)) :
    sc4_Ex L g (Paths5.path_entry_797.drop 92) u (if c then 5032 else 6654) [] fun _ => True := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h642; subst hpc hf hs ha
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨_, by pcc_sm [Paths5.path_entry_797, execLocalA_core, h642], rfl, rfl, rfl, rfl,
      by intro _ _; rfl, trivial⟩

private theorem sc4_k1 {L : Launch} {g : Nat} {u : TState} {sp pp pl : BitVec 64}
    (hpc : u.pc = 7599) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7253 : u.regs 7253 = some (w32 sp)) (h7258 : u.regs 7258 = some (w32 pp))
    (h7254 : u.regs 7254 = some (w32 pl)) :
    sc4_Ex L g ((Paths5.path_entry_817.drop 133).take 3) u 7602 [7253, 7258, 7254]
      fun t => t.regs 7253 = some (w32 (xor32 sp (i32 1))) ∧
        t.regs 7258 = some (w32 (xor32 pp (i32 1))) ∧ t.regs 7254 = some (w32 (addi pl 1)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7253 h7258 h7254; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths5.path_entry_817, execLocalA_core, h7253, h7258, h7254],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  all_goals sc4_val [xor32, addi]

private theorem sc4_k2 {L : Launch} {g : Nat} {u : TState} {n : BitVec 64}
    (hpc : u.pc = 7602) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7254 : u.regs 7254 = some (w32 n)) :
    sc4_Ex L g ((Paths5.path_entry_817.drop 136).take 1) u 7603 [651]
      fun t => t.regs 651 = some (.pred (scmpi .ne .b n 0)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7254; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [Paths5.path_entry_817, execLocalA_core, h7254],
    rfl, rfl, rfl, rfl, by sc4_frame, ?_⟩
  sc4_val []
  rfl

private theorem sc4_k3 {L : Launch} {g : Nat} {u : TState} {c : Bool}
    (hpc : u.pc = 7604) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h651 : u.regs 651 = some (.pred c)) :
    sc4_Ex L g (Paths5.path_entry_817.drop 138) u (if c then 6661 else 7605) [] fun _ => True := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h651; subst hpc hf hs ha
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨_, by pcc_sm [Paths5.path_entry_817, execLocalA_core, h651], rfl, rfl, rfl, rfl,
      by intro _ _; rfl, trivial⟩

private theorem sc4_ck_drop {path : List (Nat × Instr)} (k : Nat)
    (h : checkCodeTable kernel path) : checkCodeTable kernel (path.drop k) := by
  have := checkCodeTable_drop_take k path.length h
  rwa [List.take_of_length_le (by simp)] at this

/-- Continue after a local run. -/
private theorem sc4_then {L : Launch} {g : Nat} {path : List (Nat × Instr)} {u : TState}
    {pc : Nat} {W : List Nat} {P Q : TState → Prop} (hck : checkCodeTable kernel path)
    (hex : sc4_Ex L g path u pc W P)
    (k : ∀ t, t.pc = pc → t.fault = none → t.sub = 0 → t.acc = [] →
      (∀ r, r ∉ W → t.regs r = u.regs r) → P t →
      ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧ Q t') :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧ Q t' := by
  obtain ⟨t1, e1, p1, f1, s1, a1, fr1, q1⟩ := hex
  exact run_then hck e1 (k t1 p1 f1 s1 a1 fr1 q1)

/-- Move a register fact across a frame. -/
local macro "sc4_mv" fr:term:max h:term:max : term => `((($fr _ (by decide)).trans $h))

private theorem sc4_good_wsPlain {p : Params} {L : Launch} {g : Nat} {v : V} {u : TState}
    (hpc : u.pc = 6661) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (hst : StartRegs p L g u) (h1215 : u.regs 1215 = some (w32 (laneW L g)))
    (h441 : u.regs 441 = some (.pred (skipFirst p L g)))
    (h5127 : u.regs 5127 = some (w32 (nbW L g)))
    (h7133 : u.regs 7133 = some (w32 (paramW p.scaleLog2Bits)))
    (h8692 : u.regs 8692 = some (joinValue (w32 (paramW p.scaleLog2Bits))
      (w32 (paramW p.scaleLog2Bits))))
    (h7253 : u.regs 7253 = some (w32 v.spar)) (h7254 : u.regs 7254 = some (w32 v.pl))
    (h7258 : u.regs 7258 = some (w32 v.ppar)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧
      GoodF (code p L g) (D.mk' (.ws .plain) v) t' := by
  have h1062 : u.regs 1062 = some (b32 (g % L.block / 32)) := by
    simpa only [rStart_eq] using hst.1
  have h2535 : u.regs 2535 = some (b32 L.sharedBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.1
  obtain ⟨t1, e1, p1, f1, s1, a1, fr1, q1⟩ :=
    sc4_p800 (L := L) (g := g) hpc hf hs ha h1062 h2535
  obtain ⟨c5126, c5176, c5177, c5180, c5181, c5182, c5183, c5184, c5185, c5187⟩ := q1
  refine ⟨t1, run_rtg (runPath_generic Paths5.path_entry_800_ok e1),
    .inl ⟨⟨p1, f1, s1, a1, startRegs_frame hst (fun r hr => fr1 r (by
      revert r; decide)), ?_⟩, inv_mk (s := .ws .plain) _ rfl⟩⟩
  simp only [SiteRegs, PlainRegs, rS4_eq, rS5_eq, rS4c_eq]
  refine ⟨sc4_mv fr1 h1215, sc4_mv fr1 h441, sc4_mv fr1 h5127, c5126, c5176, c5177, c5180,
    c5181, c5182, c5183, c5184, c5185, c5187, sc4_mv fr1 h7133, sc4_mv fr1 h8692,
    sc4_mv fr1 h7253, sc4_mv fr1 h7254, sc4_mv fr1 h7258, ?_, ?_, ?_, ?_⟩ <;>
    intro h <;> simp [Site.pc, Rd.pc] at h

private theorem sc4_good_fin {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) {v : V} {u : TState}
    (hpc : u.pc = 7605) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (hst : StartRegs p L g u) (h1215 : u.regs 1215 = some (w32 (laneW L g)))
    (h441 : u.regs 441 = some (.pred (skipFirst p L g)))
    (h5127 : u.regs 5127 = some (w32 (nbW L g)))
    (h7258 : u.regs 7258 = some (w32 v.ppar)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧
      GoodF (code p L g) (D.mk' (.fin 0) v) t' := by
  have h1062 : u.regs 1062 = some (b32 (g % L.block / 32)) := by
    simpa only [rStart_eq] using hst.1
  have h2535 : u.regs 2535 = some (b32 L.sharedBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.1
  obtain ⟨t1, e1, p1, f1, s1, a1, fr1, q1⟩ := sc4_p818 hp hpc hf hs ha h1062 h2535 h1215
  obtain ⟨c7151, c652, c5814⟩ := q1
  refine ⟨t1, run_rtg (runPath_generic Paths5.path_entry_818_ok e1),
    .inl ⟨⟨p1, f1, s1, a1, startRegs_frame hst (fun r hr => fr1 r (by
      revert r; decide)), ?_⟩, inv_mk (s := .fin 0) _ rfl⟩⟩
  simp only [SiteRegs, rS4_eq, rS5_eq, rS4c_eq]
  exact ⟨sc4_mv fr1 h1215, sc4_mv fr1 h441, sc4_mv fr1 h5127, c652, c5814, c7151,
    sc4_mv fr1 h7258⟩

/-- Keep-list across the fallible move at 6660. -/
private def sc4_k6660 : List Nat := [1215, 441, 5127, 7133, 8692, 7253, 7254, 7258] ++ kStart

private theorem sc4_good_6657 {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) {v : V} {a : BitVec 64} {u : TState}
    (hpc : u.pc = 6657) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (hst : StartRegs p L g u) (h1215 : u.regs 1215 = some (w32 (laneW L g)))
    (h441 : u.regs 441 = some (.pred (skipFirst p L g)))
    (h5127 : u.regs 5127 = some (w32 (nbW L g))) (h1491 : u.regs 1491 = some (w32 a))
    (h7253 : u.regs 7253 = some (w32 v.spar)) (h7258 : u.regs 7258 = some (w32 v.ppar)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧
      GoodF (code p L g) (D.mk' (.ws .plain) { v with pl := neg32z a }) t' := by
  refine sc4_then (checkCodeTable_drop_take 0 3 Paths5.path_entry_799_ok)
    (sc4_p799 hp hpc hf hs ha h1491) fun t1 p1 f1 s1 a1 fr1 q1 => ?_
  obtain ⟨c7254, c7133, c8692⟩ := q1
  have hst1 := startRegs_frame hst (fun r hr => fr1 r (by revert r; decide))
  refine ctlSkip_good (keep := sc4_k6660) (hi := 6661) Shard5.shardCode_ok (by decide)
    (by decide +kernel)
    p1 f1 s1 a1 fun t2 p2 f2 s2 a2 fr2 => ?_
  have k : ∀ r ∈ sc4_k6660, ∀ x, t1.regs r = x → t2.regs r = x := fun r hr x h =>
    (fr2 r hr).trans h
  exact sc4_good_wsPlain p2 f2 s2 a2 (startRegs_frame hst1 (fun r hr => fr2 r (by
      simp [sc4_k6660, hr])))
    (k _ (by simp [sc4_k6660]) _ (sc4_mv fr1 h1215))
    (k _ (by simp [sc4_k6660]) _ (sc4_mv fr1 h441))
    (k _ (by simp [sc4_k6660]) _ (sc4_mv fr1 h5127))
    (k _ (by simp [sc4_k6660]) _ c7133) (k _ (by simp [sc4_k6660]) _ c8692)
    (k _ (by simp [sc4_k6660]) _ (sc4_mv fr1 h7253)) (k _ (by simp [sc4_k6660]) _ c7254)
    (k _ (by simp [sc4_k6660]) _ (sc4_mv fr1 h7258))

/-- The request-length values depend on the scan and `ukw` only. -/
private theorem sc4_rc {p : Params} {L : Launch} {g : Nat} {v v0 : V} (h1 : v.sc = v0.sc)
    (h2 : v.ukw = v0.ukw) :
    r166 p L g v = r166 p L g v0 ∧ r169 p L g v = r169 p L g v0 ∧
      r299 p L g v = r299 p L g v0 ∧ r301 p L g v = r301 p L g v0 := by
  obtain ⟨sc, ukw, _, _, _, _, _, _⟩ := v
  obtain ⟨sc0, ukw0, _, _, _, _, _, _⟩ := v0
  simp only at h1 h2; subst h1 h2
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem sc4_good_pe {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) {v v0 : V} (hsc : v.sc = v0.sc) (huk : v.ukw = v0.ukw) {u : TState}
    (hpc : u.pc = 6654) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (hst : StartRegs p L g u) (h1215 : u.regs 1215 = some (w32 (laneW L g)))
    (h441 : u.regs 441 = some (.pred (skipFirst p L g)))
    (h5127 : u.regs 5127 = some (w32 (nbW L g)))
    (h1229 : u.regs 1229 = some (w32 (r169 p L g v0)))
    (h1359 : u.regs 1359 = some (w32 (r299 p L g v0)))
    (h7253 : u.regs 7253 = some (w32 v.spar)) (h7258 : u.regs 7258 = some (w32 v.ppar)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧
      GoodF (code p L g) (plainEntry p L g v) t' := by
  rw [← (sc4_rc hsc huk).2.1] at h1229
  rw [← (sc4_rc hsc huk).2.2.1] at h1359
  refine sc4_then (checkCodeTable_drop_take 0 1 Paths5.path_entry_798_ok)
    (sc4_p798a hpc hf hs ha h1229 h1359) fun t1 p1 f1 s1 a1 fr1 q1 => ?_
  refine sc4_then (checkCodeTable_drop_take 1 1 Paths5.path_entry_798_ok)
    (sc4_p798c p1 f1 s1 a1 q1) fun t2 p2 f2 s2 a2 fr2 q2 => ?_
  have hr431 : min32 (r169 p L g v) (r299 p L g v) = r431 p L g v := rfl
  rw [hr431] at q2
  refine sc4_then (sc4_ck_drop 2 Paths5.path_entry_798_ok)
    (sc4_p798b p2 f2 s2 a2 q2) fun t3 p3 f3 s3 a3 fr3 _ => ?_
  have hst3 := startRegs_frame hst (fun r hr => (fr3 r (by simp)).trans ((fr2 r (by
    revert r; decide)).trans (fr1 r (by revert r; decide))))
  have mv : ∀ r, r ∉ [1491, 643] → ∀ x, u.regs r = x → t3.regs r = x := fun r hr x h =>
    (fr3 r (by simp)).trans ((fr2 r (fun h' => hr (by simp_all))).trans
      ((fr1 r (fun h' => hr (by simp_all))).trans h))
  cases hc : scmpi .lt .s (r431 p L g v) 1
  · rw [hc] at p3
    simp only [plainEntry, hc, D.ite, Bool.false_eq_true, ↓reduceIte] at p3 ⊢
    refine sc4_good_6657 hp p3 f3 s3 a3 hst3 (mv _ (by decide) _ h1215)
      (mv _ (by decide) _ h441) (mv _ (by decide) _ h5127) ?_ (mv _ (by decide) _ h7253)
      (mv _ (by decide) _ h7258)
    exact (fr3 _ (by simp)).trans ((fr2 _ (by decide)).trans (q1.trans (by rw [hr431])))
  · rw [hc] at p3
    simp only [plainEntry, hc, D.ite, ↓reduceIte] at p3 ⊢
    exact sc4_good_fin hp p3 f3 s3 a3 hst3 (mv _ (by decide) _ h1215)
      (mv _ (by decide) _ h441) (mv _ (by decide) _ h5127) (mv _ (by decide) _ h7258)

private theorem sc4_good_bias {p : Params} {L : Launch} {g : Nat} {v v0 : V} {b : BitVec 64}
    {u : TState} (hsc : v.sc = v0.sc) (huk : v.ukw = v0.ukw) (hb : v.bt = addi b (-1))
    (hpc : u.pc = 5032) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (hst : StartRegs p L g u) (h1215 : u.regs 1215 = some (w32 (laneW L g)))
    (h441 : u.regs 441 = some (.pred (skipFirst p L g)))
    (h5127 : u.regs 5127 = some (w32 (nbW L g)))
    (h1226 : u.regs 1226 = some (w32 (r166 p L g v0)))
    (h1229 : u.regs 1229 = some (w32 (r169 p L g v0)))
    (h1359 : u.regs 1359 = some (w32 (r299 p L g v0)))
    (h1361 : u.regs 1361 = some (w32 (r301 p L g v0)))
    (h7248 : u.regs 7248 = some (w32 v.nb)) (h7249 : u.regs 7249 = some (w32 b))
    (h7250 : u.regs 7250 = some (w32 v.bpar)) (h7253 : u.regs 7253 = some (w32 v.spar))
    (h7258 : u.regs 7258 = some (w32 v.ppar))
    (h7132 : u.regs 7132 = some (w32 (paramW p.scaleLog2Bits)))
    (h7896 : u.regs 7896 =
      some (joinValue (w32 (paramW p.invScaleBits)) (w32 (paramW p.invScaleBits)))) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧
      GoodF (code p L g) (D.mk' (.ws .bias) v) t' := by
  obtain ⟨e1, e2, e3, e4⟩ := sc4_rc (p := p) (L := L) (g := g) hsc huk
  rw [← e1] at h1226
  rw [← e2] at h1229
  rw [← e3] at h1359
  rw [← e4] at h1361
  have h1062 : u.regs 1062 = some (b32 (g % L.block / 32)) := by
    simpa only [rStart_eq] using hst.1
  have h2535 : u.regs 2535 = some (b32 L.sharedBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.1
  obtain ⟨t1, e1, p1, f1, s1, a1, fr1, q1⟩ := sc4_bias_run hpc hf hs ha h1062 h2535 h7249
  obtain ⟨c631, c632, c3964, c3970, c3971, c3972, c3973, c3976, c3977, c4037, c7249, cba⟩ := q1
  have mv : ∀ r, r ∉ sc4_bW → ∀ x, u.regs r = x → t1.regs r = x := fun r hr x h =>
    (fr1 r hr).trans h
  refine ⟨t1, run_rtg (runPath_generic Paths4.path_entry_754_ok e1),
    .inl ⟨⟨p1, f1, s1, a1, startRegs_frame hst (fun r hr => fr1 r (by
      revert r; decide +kernel)), ?_⟩, inv_mk (s := .ws .bias) _ rfl⟩⟩
  simp only [SiteRegs, BiasRegs, rS4_eq, rS4b_eq, rS4c_eq, rS5_eq, rBiasAddr2_eq]
  refine ⟨mv _ (by decide +kernel) _ h1215, mv _ (by decide +kernel) _ h441,
    mv _ (by decide +kernel) _ h5127, mv _ (by decide +kernel) _ h1226,
    mv _ (by decide +kernel) _ h1229, c631, c632, mv _ (by decide +kernel) _ h1359,
    mv _ (by decide +kernel) _ h1361, c3964, c3970, c3971, c3972, c3973, c3976, c3977, c4037,
    mv _ (by decide +kernel) _ h7248, by rw [hb]; exact c7249,
    mv _ (by decide +kernel) _ h7250, mv _ (by decide +kernel) _ h7253,
    mv _ (by decide +kernel) _ h7258, mv _ (by decide +kernel) _ h7132,
    mv _ (by decide +kernel) _ h7896, cba, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro h <;> simp [Site.pc, Rd.pc] at h

/-- Keep-lists across the first round's skipped stretches. -/
private def sc4_kF : List Nat := [1215, 441, 5127, 1225, 1226, 1228, 1229, 7132, 7896] ++ kStart

private def sc4_kF2 : List Nat :=
  [1215, 441, 5127, 1226, 1229, 1359, 1361, 7248, 7249, 7250, 7253, 7258, 7132, 7896] ++ kStart

private theorem sc4_pwend_first {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) : StepAtL (code p L g) (D.mk' (.pwend .first) v) := by
  refine stepAt_of_tau Shard4.code_mbarWait_36 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨_, _, ok, _, _, rfl, rfl⟩ := fires_mbarWait_cont hf
  rcases t with ⟨pc0, regs, cf, sub0, acc0, f0⟩
  rcases hat with ⟨rfl, rfl, rfl, rfl, hst, hsr⟩
  have heq := sc4_upd (l := kFirstAll) (x := 9753) (regs := regs) (val := some (.pred ok))
    (by decide)
  refine stepTo rfl ?_
  rcases hsr with ⟨h1, h2, hstg, hti, hp1⟩
  cases ok
  · refine run_then Paths4.path_entry_750_ok
      (by pcc_sm [Paths4.path_entry_750, execLocalA_core]) ?_
    refine run_good Paths4.path_entry_751_ok ⟨_, by pcc_sm [Paths4.path_entry_751,
      execLocalA_core], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
    have hfr := sc4_fr_first (pc' := 4874) (t := ⟨4874, regs, cf, 0, [], none⟩)
      (t' := ⟨4874, Function.update regs 9753 (some (.pred false)), cf, 0, [], none⟩)
      ⟨h1, h2, hstg, hti⟩ (fun _ _ h => h) heq
    exact ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (fun r hr => heq r (by simp [kFirstAll, hr])),
      hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2, p1Regs_frame hp1 (fun _ _ h => h)
        (fun r hr => heq r (by simp [kFirstAll, hr]))⟩
  · simp only [↓reduceIte, afterRound]
    have hst : StartRegs p L g ⟨4877, Function.update regs 9753 (some (.pred true)), cf, 0, [],
        none⟩ := startRegs_frame hst (fun r hr => heq r (by simp [kFirstAll, hr]))
    have x1215 := (heq 1215 (by simp [kFirstAll])).trans (by simpa only [rS4_eq] using h1)
    have x441 := (heq 441 (by simp [kFirstAll])).trans (by simpa only [rS4_eq] using h2)
    have x5127 := (heq 5127 (by simp [kFirstAll, kStage])).trans
      (by simpa only [rS4_eq] using hstg.2.2.2.2.2.2.2.2.2.1)
    obtain ⟨-, -, t1225, t1226, t1228, -, -, -, t1229, -, -, -, -, t7132⟩ := hti
    have x1225 := (heq 1225 (by simp [kFirstAll, kTile])).trans
      (by simpa only [rS4b_eq] using t1225)
    have x1226 := (heq 1226 (by simp [kFirstAll, kTile])).trans
      (by simpa only [rS4b_eq] using t1226)
    have x1228 := (heq 1228 (by simp [kFirstAll, kTile])).trans
      (by simpa only [rS4b_eq] using t1228)
    have x1229 := (heq 1229 (by simp [kFirstAll, kTile])).trans
      (by simpa only [rS4b_eq] using (t1229 (by simp [Site.pc, Rd.pc])).1)
    have x7132 := (heq 7132 (by simp [kFirstAll, kTile])).trans
      (by simpa only [rS4b_eq] using t7132 (by simp [Site.pc, Rd.pc]))
    have x7896 := (heq 7896 (by simp [kFirstAll, kP1])).trans
      (by simpa only [rS4b_eq] using hp1.1)
    refine run_then Paths4.path_entry_750_ok
      (by pcc_sm [Paths4.path_entry_750, execLocalA_core]) ?_
    simp only [afterFirst, D.ite]
    refine ctlSkip_good (keep := sc4_kF) (lo := 4877) (hi := 5006) Shard4.shardCode_ok
      (by decide) (by decide +kernel) rfl rfl rfl rfl fun t1 p1 f1 s1 a1 fr1 => ?_
    have hst := startRegs_frame hst (fun r hr => fr1 r (by revert r; decide +kernel))
    have x441 := (fr1 441 (by decide)).trans x441
    have x1215 := (fr1 1215 (by decide)).trans x1215
    have x1225 := (fr1 1225 (by decide)).trans x1225
    have x1226 := (fr1 1226 (by decide)).trans x1226
    have x1228 := (fr1 1228 (by decide)).trans x1228
    have x1229 := (fr1 1229 (by decide)).trans x1229
    have x5127 := (fr1 5127 (by decide)).trans x5127
    have x7132 := (fr1 7132 (by decide)).trans x7132
    have x7896 := (fr1 7896 (by decide)).trans x7896
    refine sc4_then (checkCodeTable_drop_take 129 1 Paths4.path_entry_752_ok)
      (sc4_f1a p1 f1 s1 a1 x1228 x1226) fun t2 p2 f2 s2 a2 fr2 q2 => ?_
    have hst := startRegs_frame hst (fun r hr => fr2 r (by revert r; decide +kernel))
    have x441 := (fr2 441 (by decide)).trans x441
    have x1215 := (fr2 1215 (by decide)).trans x1215
    have x1225 := (fr2 1225 (by decide)).trans x1225
    have x1226 := (fr2 1226 (by decide)).trans x1226
    have x1229 := (fr2 1229 (by decide)).trans x1229
    have x5127 := (fr2 5127 (by decide)).trans x5127
    have x7132 := (fr2 7132 (by decide)).trans x7132
    have x7896 := (fr2 7896 (by decide)).trans x7896
    have x3954 := q2
    refine sc4_then (checkCodeTable_drop_take 130 1 Paths4.path_entry_752_ok)
      (sc4_f1b p2 f2 s2 a2 x1226 x3954) fun t3 p3 f3 s3 a3 fr3 q3 => ?_
    have hst := startRegs_frame hst (fun r hr => fr3 r (by revert r; decide +kernel))
    have x441 := (fr3 441 (by decide)).trans x441
    have x1215 := (fr3 1215 (by decide)).trans x1215
    have x1225 := (fr3 1225 (by decide)).trans x1225
    have x1226 := (fr3 1226 (by decide)).trans x1226
    have x1229 := (fr3 1229 (by decide)).trans x1229
    have x5127 := (fr3 5127 (by decide)).trans x5127
    have x7132 := (fr3 7132 (by decide)).trans x7132
    have x7896 := (fr3 7896 (by decide)).trans x7896
    have x3955 := q3
    refine sc4_then (checkCodeTable_drop_take 131 1 Paths4.path_entry_752_ok)
      (sc4_f1c p3 f3 s3 a3 x3955) fun t4 p4 f4 s4 a4 fr4 q4 => ?_
    have hst := startRegs_frame hst (fun r hr => fr4 r (by revert r; decide +kernel))
    have x441 := (fr4 441 (by decide)).trans x441
    have x1215 := (fr4 1215 (by decide)).trans x1215
    have x1225 := (fr4 1225 (by decide)).trans x1225
    have x1226 := (fr4 1226 (by decide)).trans x1226
    have x1229 := (fr4 1229 (by decide)).trans x1229
    have x5127 := (fr4 5127 (by decide)).trans x5127
    have x7132 := (fr4 7132 (by decide)).trans x7132
    have x7896 := (fr4 7896 (by decide)).trans x7896
    have x1359 := q4
    have x1359 : t4.regs 1359 = some (w32 (r299 p L g v)) := x1359
    refine sc4_then (checkCodeTable_drop_take 132 1 Paths4.path_entry_752_ok)
      (sc4_f2a0 p4 f4 s4 a4 x1225) fun t5 p5 f5 s5 a5 fr5 q5 => ?_
    have hst := startRegs_frame hst (fun r hr => fr5 r (by revert r; decide +kernel))
    have x441 := (fr5 441 (by decide)).trans x441
    have x1215 := (fr5 1215 (by decide)).trans x1215
    have x1226 := (fr5 1226 (by decide)).trans x1226
    have x1229 := (fr5 1229 (by decide)).trans x1229
    have x1359 := (fr5 1359 (by decide)).trans x1359
    have x5127 := (fr5 5127 (by decide)).trans x5127
    have x7132 := (fr5 7132 (by decide)).trans x7132
    have x7896 := (fr5 7896 (by decide)).trans x7896
    have x3956 := q5
    refine sc4_then (checkCodeTable_drop_take 133 1 Paths4.path_entry_752_ok)
      (sc4_f2a1 p5 f5 s5 a5 x3956) fun t6 p6 f6 s6 a6 fr6 q6 => ?_
    have hst := startRegs_frame hst (fun r hr => fr6 r (by revert r; decide +kernel))
    have x441 := (fr6 441 (by decide)).trans x441
    have x1215 := (fr6 1215 (by decide)).trans x1215
    have x1226 := (fr6 1226 (by decide)).trans x1226
    have x1229 := (fr6 1229 (by decide)).trans x1229
    have x1359 := (fr6 1359 (by decide)).trans x1359
    have x3956 := (fr6 3956 (by decide)).trans x3956
    have x5127 := (fr6 5127 (by decide)).trans x5127
    have x7132 := (fr6 7132 (by decide)).trans x7132
    have x7896 := (fr6 7896 (by decide)).trans x7896
    have x3957 := q6
    refine sc4_then (checkCodeTable_drop_take 134 1 Paths4.path_entry_752_ok)
      (sc4_f2a2 p6 f6 s6 a6 x3957) fun t7 p7 f7 s7 a7 fr7 q7 => ?_
    have hst := startRegs_frame hst (fun r hr => fr7 r (by revert r; decide +kernel))
    have x441 := (fr7 441 (by decide)).trans x441
    have x1215 := (fr7 1215 (by decide)).trans x1215
    have x1226 := (fr7 1226 (by decide)).trans x1226
    have x1229 := (fr7 1229 (by decide)).trans x1229
    have x1359 := (fr7 1359 (by decide)).trans x1359
    have x3956 := (fr7 3956 (by decide)).trans x3956
    have x5127 := (fr7 5127 (by decide)).trans x5127
    have x7132 := (fr7 7132 (by decide)).trans x7132
    have x7896 := (fr7 7896 (by decide)).trans x7896
    have x3958 := q7
    refine sc4_then (checkCodeTable_drop_take 135 1 Paths4.path_entry_752_ok)
      (sc4_f2a3 p7 f7 s7 a7 x3956 x3958) fun t8 p8 f8 s8 a8 fr8 q8 => ?_
    have hst := startRegs_frame hst (fun r hr => fr8 r (by revert r; decide +kernel))
    have x441 := (fr8 441 (by decide)).trans x441
    have x1215 := (fr8 1215 (by decide)).trans x1215
    have x1226 := (fr8 1226 (by decide)).trans x1226
    have x1229 := (fr8 1229 (by decide)).trans x1229
    have x1359 := (fr8 1359 (by decide)).trans x1359
    have x3956 := (fr8 3956 (by decide)).trans x3956
    have x5127 := (fr8 5127 (by decide)).trans x5127
    have x7132 := (fr8 7132 (by decide)).trans x7132
    have x7896 := (fr8 7896 (by decide)).trans x7896
    have x3959 := q8
    refine sc4_then (checkCodeTable_drop_take 136 1 Paths4.path_entry_752_ok)
      (sc4_f2a4 p8 f8 s8 a8 x3959) fun t9 p9 f9 s9 a9 fr9 q9 => ?_
    have hst := startRegs_frame hst (fun r hr => fr9 r (by revert r; decide +kernel))
    have x441 := (fr9 441 (by decide)).trans x441
    have x1215 := (fr9 1215 (by decide)).trans x1215
    have x1226 := (fr9 1226 (by decide)).trans x1226
    have x1229 := (fr9 1229 (by decide)).trans x1229
    have x1359 := (fr9 1359 (by decide)).trans x1359
    have x3956 := (fr9 3956 (by decide)).trans x3956
    have x3959 := (fr9 3959 (by decide)).trans x3959
    have x5127 := (fr9 5127 (by decide)).trans x5127
    have x7132 := (fr9 7132 (by decide)).trans x7132
    have x7896 := (fr9 7896 (by decide)).trans x7896
    have x3960 := q9
    refine sc4_then (checkCodeTable_drop_take 137 1 Paths4.path_entry_752_ok)
      (sc4_f2a5 p9 f9 s9 a9 x3959) fun t10 p10 f10 s10 a10 fr10 q10 => ?_
    have hst := startRegs_frame hst (fun r hr => fr10 r (by revert r; decide +kernel))
    have x441 := (fr10 441 (by decide)).trans x441
    have x1215 := (fr10 1215 (by decide)).trans x1215
    have x1226 := (fr10 1226 (by decide)).trans x1226
    have x1229 := (fr10 1229 (by decide)).trans x1229
    have x1359 := (fr10 1359 (by decide)).trans x1359
    have x3956 := (fr10 3956 (by decide)).trans x3956
    have x3960 := (fr10 3960 (by decide)).trans x3960
    have x5127 := (fr10 5127 (by decide)).trans x5127
    have x7132 := (fr10 7132 (by decide)).trans x7132
    have x7896 := (fr10 7896 (by decide)).trans x7896
    have x3961 := q10
    refine sc4_then (checkCodeTable_drop_take 138 1 Paths4.path_entry_752_ok)
      (sc4_f2b p10 f10 s10 a10 x3956 x3961) fun t11 p11 f11 s11 a11 fr11 q11 => ?_
    have hst := startRegs_frame hst (fun r hr => fr11 r (by revert r; decide +kernel))
    have x441 := (fr11 441 (by decide)).trans x441
    have x1215 := (fr11 1215 (by decide)).trans x1215
    have x1226 := (fr11 1226 (by decide)).trans x1226
    have x1229 := (fr11 1229 (by decide)).trans x1229
    have x1359 := (fr11 1359 (by decide)).trans x1359
    have x3956 := (fr11 3956 (by decide)).trans x3956
    have x3960 := (fr11 3960 (by decide)).trans x3960
    have x5127 := (fr11 5127 (by decide)).trans x5127
    have x7132 := (fr11 7132 (by decide)).trans x7132
    have x7896 := (fr11 7896 (by decide)).trans x7896
    have x627 := q11
    refine sc4_then (checkCodeTable_drop_take 139 1 Paths4.path_entry_752_ok)
      (sc4_f2d p11 f11 s11 a11 x3956) fun t12 p12 f12 s12 a12 fr12 q12 => ?_
    have hst := startRegs_frame hst (fun r hr => fr12 r (by revert r; decide +kernel))
    have x441 := (fr12 441 (by decide)).trans x441
    have x627 := (fr12 627 (by decide)).trans x627
    have x1215 := (fr12 1215 (by decide)).trans x1215
    have x1226 := (fr12 1226 (by decide)).trans x1226
    have x1229 := (fr12 1229 (by decide)).trans x1229
    have x1359 := (fr12 1359 (by decide)).trans x1359
    have x3960 := (fr12 3960 (by decide)).trans x3960
    have x5127 := (fr12 5127 (by decide)).trans x5127
    have x7132 := (fr12 7132 (by decide)).trans x7132
    have x7896 := (fr12 7896 (by decide)).trans x7896
    have x628 := q12
    refine sc4_then (checkCodeTable_drop_take 140 1 Paths4.path_entry_752_ok)
      (sc4_f2e p12 f12 s12 a12 x628 x627) fun t13 p13 f13 s13 a13 fr13 q13 => ?_
    have hst := startRegs_frame hst (fun r hr => fr13 r (by revert r; decide +kernel))
    have x441 := (fr13 441 (by decide)).trans x441
    have x1215 := (fr13 1215 (by decide)).trans x1215
    have x1226 := (fr13 1226 (by decide)).trans x1226
    have x1229 := (fr13 1229 (by decide)).trans x1229
    have x1359 := (fr13 1359 (by decide)).trans x1359
    have x3960 := (fr13 3960 (by decide)).trans x3960
    have x5127 := (fr13 5127 (by decide)).trans x5127
    have x7132 := (fr13 7132 (by decide)).trans x7132
    have x7896 := (fr13 7896 (by decide)).trans x7896
    have x629 := q13
    refine sc4_then (checkCodeTable_drop_take 141 2 Paths4.path_entry_752_ok)
      (sc4_f2c p13 f13 s13 a13 x3960 x629) fun t14 p14 f14 s14 a14 fr14 q14 => ?_
    have hst := startRegs_frame hst (fun r hr => fr14 r (by revert r; decide +kernel))
    have x441 := (fr14 441 (by decide)).trans x441
    have x1215 := (fr14 1215 (by decide)).trans x1215
    have x1226 := (fr14 1226 (by decide)).trans x1226
    have x1229 := (fr14 1229 (by decide)).trans x1229
    have x1359 := (fr14 1359 (by decide)).trans x1359
    have x5127 := (fr14 5127 (by decide)).trans x5127
    have x7132 := (fr14 7132 (by decide)).trans x7132
    have x7896 := (fr14 7896 (by decide)).trans x7896
    have x1360 := q14
    refine sc4_then (checkCodeTable_drop_take 143 1 Paths4.path_entry_752_ok)
      (sc4_f3a p14 f14 s14 a14 x1229 x1359) fun t15 p15 f15 s15 a15 fr15 q15 => ?_
    have hst := startRegs_frame hst (fun r hr => fr15 r (by revert r; decide +kernel))
    have x441 := (fr15 441 (by decide)).trans x441
    have x1215 := (fr15 1215 (by decide)).trans x1215
    have x1226 := (fr15 1226 (by decide)).trans x1226
    have x1229 := (fr15 1229 (by decide)).trans x1229
    have x1359 := (fr15 1359 (by decide)).trans x1359
    have x1360 := (fr15 1360 (by decide)).trans x1360
    have x5127 := (fr15 5127 (by decide)).trans x5127
    have x7132 := (fr15 7132 (by decide)).trans x7132
    have x7896 := (fr15 7896 (by decide)).trans x7896
    have x3963 := q15
    refine sc4_then (checkCodeTable_drop_take 144 1 Paths4.path_entry_752_ok)
      (sc4_f3b p15 f15 s15 a15 x3963) fun t16 p16 f16 s16 a16 fr16 q16 => ?_
    have hst := startRegs_frame hst (fun r hr => fr16 r (by revert r; decide +kernel))
    have x441 := (fr16 441 (by decide)).trans x441
    have x1215 := (fr16 1215 (by decide)).trans x1215
    have x1226 := (fr16 1226 (by decide)).trans x1226
    have x1229 := (fr16 1229 (by decide)).trans x1229
    have x1359 := (fr16 1359 (by decide)).trans x1359
    have x1360 := (fr16 1360 (by decide)).trans x1360
    have x5127 := (fr16 5127 (by decide)).trans x5127
    have x7132 := (fr16 7132 (by decide)).trans x7132
    have x7896 := (fr16 7896 (by decide)).trans x7896
    have x630 := q16
    refine sc4_then (checkCodeTable_drop_take 145 2 Paths4.path_entry_752_ok)
      (sc4_f3c p16 f16 s16 a16 ) fun t17 p17 f17 s17 a17 fr17 q17 => ?_
    have hst := startRegs_frame hst (fun r hr => fr17 r (by revert r; decide +kernel))
    have x441 := (fr17 441 (by decide)).trans x441
    have x630 := (fr17 630 (by decide)).trans x630
    have x1215 := (fr17 1215 (by decide)).trans x1215
    have x1226 := (fr17 1226 (by decide)).trans x1226
    have x1229 := (fr17 1229 (by decide)).trans x1229
    have x1359 := (fr17 1359 (by decide)).trans x1359
    have x1360 := (fr17 1360 (by decide)).trans x1360
    have x5127 := (fr17 5127 (by decide)).trans x5127
    have x7132 := (fr17 7132 (by decide)).trans x7132
    have x7896 := (fr17 7896 (by decide)).trans x7896
    obtain ⟨x7258, x7253⟩ := q17
    refine sc4_then (sc4_ck_drop 147 Paths4.path_entry_752_ok)
      (sc4_f4 p17 f17 s17 a17 x630) fun t18 p18 f18 s18 a18 fr18 q18 => ?_
    have hst := startRegs_frame hst (fun r hr => fr18 r (by revert r; decide +kernel))
    have x441 := (fr18 441 (by decide)).trans x441
    have x1215 := (fr18 1215 (by decide)).trans x1215
    have x1226 := (fr18 1226 (by decide)).trans x1226
    have x1229 := (fr18 1229 (by decide)).trans x1229
    have x1359 := (fr18 1359 (by decide)).trans x1359
    have x1360 := (fr18 1360 (by decide)).trans x1360
    have x5127 := (fr18 5127 (by decide)).trans x5127
    have x7132 := (fr18 7132 (by decide)).trans x7132
    have x7253 := (fr18 7253 (by decide)).trans x7253
    have x7258 := (fr18 7258 (by decide)).trans x7258
    have x7896 := (fr18 7896 (by decide)).trans x7896
    cases hc : scmpi .lt .s (sub32 (r169 p L g v) (r299 p L g v)) 1
    · rw [hc] at p18
      simp only [Bool.false_eq_true, ↓reduceIte] at p18 ⊢
      refine sc4_then (checkCodeTable_drop_take 0 6 Paths4.path_entry_753_ok)
        (sc4_f5 p18 f18 s18 a18 x1359 x1226 x1360 x1229) fun t19 p19 f19 s19 a19 fr19 q19 => ?_
      have hst := startRegs_frame hst (fun r hr => fr19 r (by revert r; decide +kernel))
      have x441 := (fr19 441 (by decide)).trans x441
      have x1215 := (fr19 1215 (by decide)).trans x1215
      have x1226 := (fr19 1226 (by decide)).trans x1226
      have x1229 := (fr19 1229 (by decide)).trans x1229
      have x1359 := (fr19 1359 (by decide)).trans x1359
      have x5127 := (fr19 5127 (by decide)).trans x5127
      have x7132 := (fr19 7132 (by decide)).trans x7132
      have x7896 := (fr19 7896 (by decide)).trans x7896
      obtain ⟨x7248, x1361, x7253, x7249, x7250, x7258⟩ := q19
      refine ctlSkip_good (keep := sc4_kF2) (lo := 5031) (hi := 5032) Shard4.shardCode_ok
        (by decide) (by decide +kernel) p19 f19 s19 a19 fun t20 p20 f20 s20 a20 fr20 => ?_
      have hst := startRegs_frame hst (fun r hr => fr20 r (by revert r; decide +kernel))
      have x441 := (fr20 441 (by decide)).trans x441
      have x1215 := (fr20 1215 (by decide)).trans x1215
      have x1226 := (fr20 1226 (by decide)).trans x1226
      have x1229 := (fr20 1229 (by decide)).trans x1229
      have x1359 := (fr20 1359 (by decide)).trans x1359
      have x1361 := (fr20 1361 (by decide)).trans x1361
      have x5127 := (fr20 5127 (by decide)).trans x5127
      have x7132 := (fr20 7132 (by decide)).trans x7132
      have x7248 := (fr20 7248 (by decide)).trans x7248
      have x7249 := (fr20 7249 (by decide)).trans x7249
      have x7250 := (fr20 7250 (by decide)).trans x7250
      have x7253 := (fr20 7253 (by decide)).trans x7253
      have x7258 := (fr20 7258 (by decide)).trans x7258
      have x7896 := (fr20 7896 (by decide)).trans x7896
      exact sc4_good_bias (v0 := v) (b := r169 p L g v) rfl rfl rfl p20 f20 s20 a20 hst x1215
        x441 x5127 x1226 x1229 x1359 x1361 x7248 x7249 x7250 x7253 x7258 x7132 x7896
    · rw [hc] at p18
      simp only [↓reduceIte] at p18 ⊢
      refine sc4_good_pe hp (v0 := v) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      exacts [rfl, rfl, p18, f18, s18, a18, hst, x1215, x441, x5127, x1229, x1359,
        x7253, x7258]

/-- Keep-lists across the fallible moves at 6652 and 7603. -/
private def sc4_kB2 : List Nat := 642 :: sc4_kF2

private def sc4_kP2 : List Nat := 651 :: sc4_k6660

private theorem sc4_pwend_bias {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) : StepAtL (code p L g) (D.mk' (.pwend .bias) v) := by
  refine stepAt_of_tau Shard5.code_mbarWait_39 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨_, _, ok, _, _, rfl, rfl⟩ := fires_mbarWait_cont hf
  rcases t with ⟨pc0, regs, cf, sub0, acc0, f0⟩
  rcases hat with ⟨rfl, rfl, rfl, rfl, hst, hsr⟩
  have heq := sc4_upd (l := kBiasAll) (x := 9820) (regs := regs) (val := some (.pred ok))
    (by decide)
  refine stepTo rfl ?_
  cases ok
  · refine run_then Paths5.path_entry_795_ok
      (by pcc_sm [Paths5.path_entry_795, execLocalA_core]) ?_
    refine run_good Paths5.path_entry_796_ok ⟨_, by pcc_sm [Paths5.path_entry_796,
      execLocalA_core], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
    exact ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (fun r hr => heq r (by simp [kBiasAll, hr])),
      sc4_fr_bias (pc' := 6558) (t := ⟨6558, regs, cf, 0, [], none⟩)
        (t' := ⟨6558, Function.update regs 9820 (some (.pred false)), cf, 0, [], none⟩)
        hsr (fun _ _ h => h) heq⟩
  · simp only [↓reduceIte, afterRound, afterBias, D.ite]
    have hst : StartRegs p L g ⟨6561, Function.update regs 9820 (some (.pred true)), cf, 0, [],
        none⟩ := startRegs_frame hst (fun r hr => heq r (by simp [kBiasAll, hr]))
    obtain ⟨h1, h2, h3, h4, h5, hb⟩ := hsr
    obtain ⟨-, -, b1359, b1361, -, -, -, -, -, -, -, -, b7248, b7249, b7250, b7253, b7258, b7132,
      b7896, -⟩ := hb
    have mv : ∀ r ∈ kBiasAll, ∀ x, regs r = x →
        Function.update regs 9820 (some (.pred true)) r = x := fun r hr x h => (heq r hr).trans h
    have x1215 := mv 1215 (by simp [kBiasAll]) _ (by simpa only [rS4_eq] using h1)
    have x441 := mv 441 (by simp [kBiasAll]) _ (by simpa only [rS4_eq] using h2)
    have x5127 := mv 5127 (by simp [kBiasAll]) _ (by simpa only [rS4_eq] using h3)
    have x1226 := mv 1226 (by simp [kBiasAll]) _ (by simpa only [rS4b_eq] using h4)
    have x1229 := mv 1229 (by simp [kBiasAll]) _ (by simpa only [rS4b_eq] using h5)
    have x1359 := mv 1359 (by simp [kBiasAll, kBias]) _ (by simpa only [rS4c_eq] using b1359)
    have x1361 := mv 1361 (by simp [kBiasAll, kBias]) _ (by simpa only [rS4c_eq] using b1361)
    have x7248 := mv 7248 (by simp [kBiasAll, kBias]) _ (by simpa only [rS4c_eq] using b7248)
    have x7249 := mv 7249 (by simp [kBiasAll, kBias]) _ (by simpa only [rS4c_eq] using b7249)
    have x7250 := mv 7250 (by simp [kBiasAll, kBias]) _ (by simpa only [rS4c_eq] using b7250)
    have x7253 := mv 7253 (by simp [kBiasAll, kBias]) _ (by simpa only [rS4c_eq] using b7253)
    have x7258 := mv 7258 (by simp [kBiasAll, kBias]) _ (by simpa only [rS4c_eq] using b7258)
    have x7132 := mv 7132 (by simp [kBiasAll, kBias]) _ (by simpa only [rS4b_eq] using b7132)
    have x7896 := mv 7896 (by simp [kBiasAll, kBias]) _ (by simpa only [rS4b_eq] using b7896)
    refine run_then Paths5.path_entry_795_ok
      (by pcc_sm [Paths5.path_entry_795, execLocalA_core]) ?_
    refine ctlSkip_good (keep := sc4_kF2) (lo := 6561) (hi := 6647) Shard5.shardCode_ok
      (by decide) (by decide +kernel) rfl rfl rfl rfl fun t1 p1 f1 s1 a1 fr1 => ?_
    have hst := startRegs_frame hst (fun r hr => fr1 r (by revert r; decide +kernel))
    have x441 := (fr1 441 (by decide)).trans x441
    have x1215 := (fr1 1215 (by decide)).trans x1215
    have x1226 := (fr1 1226 (by decide)).trans x1226
    have x1229 := (fr1 1229 (by decide)).trans x1229
    have x1359 := (fr1 1359 (by decide)).trans x1359
    have x1361 := (fr1 1361 (by decide)).trans x1361
    have x5127 := (fr1 5127 (by decide)).trans x5127
    have x7132 := (fr1 7132 (by decide)).trans x7132
    have x7248 := (fr1 7248 (by decide)).trans x7248
    have x7249 := (fr1 7249 (by decide)).trans x7249
    have x7250 := (fr1 7250 (by decide)).trans x7250
    have x7253 := (fr1 7253 (by decide)).trans x7253
    have x7258 := (fr1 7258 (by decide)).trans x7258
    have x7896 := (fr1 7896 (by decide)).trans x7896
    refine sc4_then (checkCodeTable_drop_take 86 4 Paths5.path_entry_797_ok)
      (sc4_h1 p1 f1 s1 a1 x7258 x7250 x7253 x7248) fun t2 p2 f2 s2 a2 fr2 q2 => ?_
    have hst := startRegs_frame hst (fun r hr => fr2 r (by revert r; decide +kernel))
    have x441 := (fr2 441 (by decide)).trans x441
    have x1215 := (fr2 1215 (by decide)).trans x1215
    have x1226 := (fr2 1226 (by decide)).trans x1226
    have x1229 := (fr2 1229 (by decide)).trans x1229
    have x1359 := (fr2 1359 (by decide)).trans x1359
    have x1361 := (fr2 1361 (by decide)).trans x1361
    have x5127 := (fr2 5127 (by decide)).trans x5127
    have x7132 := (fr2 7132 (by decide)).trans x7132
    have x7249 := (fr2 7249 (by decide)).trans x7249
    have x7896 := (fr2 7896 (by decide)).trans x7896
    obtain ⟨x7258, x7250, x7253, x7248⟩ := q2
    refine sc4_then (checkCodeTable_drop_take 90 1 Paths5.path_entry_797_ok)
      (sc4_h2 p2 f2 s2 a2 x7248) fun t3 p3 f3 s3 a3 fr3 q3 => ?_
    have hst := startRegs_frame hst (fun r hr => fr3 r (by revert r; decide +kernel))
    have x441 := (fr3 441 (by decide)).trans x441
    have x1215 := (fr3 1215 (by decide)).trans x1215
    have x1226 := (fr3 1226 (by decide)).trans x1226
    have x1229 := (fr3 1229 (by decide)).trans x1229
    have x1359 := (fr3 1359 (by decide)).trans x1359
    have x1361 := (fr3 1361 (by decide)).trans x1361
    have x5127 := (fr3 5127 (by decide)).trans x5127
    have x7132 := (fr3 7132 (by decide)).trans x7132
    have x7248 := (fr3 7248 (by decide)).trans x7248
    have x7249 := (fr3 7249 (by decide)).trans x7249
    have x7250 := (fr3 7250 (by decide)).trans x7250
    have x7253 := (fr3 7253 (by decide)).trans x7253
    have x7258 := (fr3 7258 (by decide)).trans x7258
    have x7896 := (fr3 7896 (by decide)).trans x7896
    have x642 := q3
    refine ctlSkip_good (keep := sc4_kB2) (lo := 6652) (hi := 6653) Shard5.shardCode_ok
      (by decide) (by decide +kernel) p3 f3 s3 a3 fun t4 p4 f4 s4 a4 fr4 => ?_
    have hst := startRegs_frame hst (fun r hr => fr4 r (by revert r; decide +kernel))
    have x441 := (fr4 441 (by decide)).trans x441
    have x642 := (fr4 642 (by decide)).trans x642
    have x1215 := (fr4 1215 (by decide)).trans x1215
    have x1226 := (fr4 1226 (by decide)).trans x1226
    have x1229 := (fr4 1229 (by decide)).trans x1229
    have x1359 := (fr4 1359 (by decide)).trans x1359
    have x1361 := (fr4 1361 (by decide)).trans x1361
    have x5127 := (fr4 5127 (by decide)).trans x5127
    have x7132 := (fr4 7132 (by decide)).trans x7132
    have x7248 := (fr4 7248 (by decide)).trans x7248
    have x7249 := (fr4 7249 (by decide)).trans x7249
    have x7250 := (fr4 7250 (by decide)).trans x7250
    have x7253 := (fr4 7253 (by decide)).trans x7253
    have x7258 := (fr4 7258 (by decide)).trans x7258
    have x7896 := (fr4 7896 (by decide)).trans x7896
    refine sc4_then (sc4_ck_drop 92 Paths5.path_entry_797_ok)
      (sc4_h3 p4 f4 s4 a4 x642) fun t5 p5 f5 s5 a5 fr5 q5 => ?_
    have hst := startRegs_frame hst (fun r hr => fr5 r (by revert r; decide +kernel))
    have x441 := (fr5 441 (by decide)).trans x441
    have x1215 := (fr5 1215 (by decide)).trans x1215
    have x1226 := (fr5 1226 (by decide)).trans x1226
    have x1229 := (fr5 1229 (by decide)).trans x1229
    have x1359 := (fr5 1359 (by decide)).trans x1359
    have x1361 := (fr5 1361 (by decide)).trans x1361
    have x5127 := (fr5 5127 (by decide)).trans x5127
    have x7132 := (fr5 7132 (by decide)).trans x7132
    have x7248 := (fr5 7248 (by decide)).trans x7248
    have x7249 := (fr5 7249 (by decide)).trans x7249
    have x7250 := (fr5 7250 (by decide)).trans x7250
    have x7253 := (fr5 7253 (by decide)).trans x7253
    have x7258 := (fr5 7258 (by decide)).trans x7258
    have x7896 := (fr5 7896 (by decide)).trans x7896
    cases hc : scmpi .ne .b (addi v.nb 1) (-1)
    · rw [hc] at p5
      simp only [Bool.false_eq_true, ↓reduceIte] at p5 ⊢
      refine sc4_good_pe hp (v0 := v) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      exacts [rfl, rfl, p5, f5, s5, a5, hst, x1215, x441, x5127, x1229, x1359,
        x7253, x7258]
    · rw [hc] at p5
      simp only [↓reduceIte] at p5 ⊢
      refine sc4_good_bias (v0 := v) (b := v.bt) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_
      exacts [rfl, rfl, rfl, p5, f5, s5, a5, hst, x1215, x441, x5127, x1226, x1229,
        x1359, x1361, x7248, x7249, x7250, x7253, x7258, x7132, x7896]

private theorem sc4_pwend_plain {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) : StepAtL (code p L g) (D.mk' (.pwend .plain) v) := by
  refine stepAt_of_tau Shard5.code_mbarWait_41 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨_, _, ok, _, _, rfl, rfl⟩ := fires_mbarWait_cont hf
  rcases t with ⟨pc0, regs, cf, sub0, acc0, f0⟩
  rcases hat with ⟨rfl, rfl, rfl, rfl, hst, hsr⟩
  have heq := sc4_upd (l := kPlainAll) (x := 9886) (regs := regs) (val := some (.pred ok))
    (by decide)
  refine stepTo rfl ?_
  cases ok
  · refine run_then Paths5.path_entry_815_ok
      (by pcc_sm [Paths5.path_entry_815, execLocalA_core]) ?_
    refine run_good Paths5.path_entry_816_ok ⟨_, by pcc_sm [Paths5.path_entry_816,
      execLocalA_core], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
    exact ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (fun r hr => heq r (by simp [kPlainAll, hr])),
      sc4_fr_plain (pc' := 7463) (t := ⟨7463, regs, cf, 0, [], none⟩)
        (t' := ⟨7463, Function.update regs 9886 (some (.pred false)), cf, 0, [], none⟩)
        hsr (fun _ _ h => h) heq⟩
  · simp only [↓reduceIte, afterRound, afterPlain, D.ite]
    have hst : StartRegs p L g ⟨7466, Function.update regs 9886 (some (.pred true)), cf, 0, [],
        none⟩ := startRegs_frame hst (fun r hr => heq r (by simp [kPlainAll, hr]))
    obtain ⟨h1, h2, h3, hq⟩ := hsr
    obtain ⟨-, -, -, -, -, -, -, -, -, -, q7133, q8692, q7253, q7254, q7258, -⟩ := hq
    have mv : ∀ r ∈ kPlainAll, ∀ x, regs r = x →
        Function.update regs 9886 (some (.pred true)) r = x := fun r hr x h => (heq r hr).trans h
    have x1215 := mv 1215 (by simp [kPlainAll]) _ (by simpa only [rS4_eq] using h1)
    have x441 := mv 441 (by simp [kPlainAll]) _ (by simpa only [rS4_eq] using h2)
    have x5127 := mv 5127 (by simp [kPlainAll]) _ (by simpa only [rS4_eq] using h3)
    have x7133 := mv 7133 (by simp [kPlainAll, kPlain]) _ (by simpa only [rS5_eq] using q7133)
    have x8692 := mv 8692 (by simp [kPlainAll, kPlain]) _ (by simpa only [rS5_eq] using q8692)
    have x7253 := mv 7253 (by simp [kPlainAll, kPlain]) _ (by simpa only [rS4c_eq] using q7253)
    have x7254 := mv 7254 (by simp [kPlainAll, kPlain]) _ (by simpa only [rS5_eq] using q7254)
    have x7258 := mv 7258 (by simp [kPlainAll, kPlain]) _ (by simpa only [rS4c_eq] using q7258)
    refine run_then Paths5.path_entry_815_ok
      (by pcc_sm [Paths5.path_entry_815, execLocalA_core]) ?_
    refine ctlSkip_good (keep := sc4_k6660) (lo := 7466) (hi := 7599) Shard5.shardCode_ok
      (by decide) (by decide +kernel) rfl rfl rfl rfl fun t1 p1 f1 s1 a1 fr1 => ?_
    have hst := startRegs_frame hst (fun r hr => fr1 r (by revert r; decide +kernel))
    have x441 := (fr1 441 (by decide)).trans x441
    have x1215 := (fr1 1215 (by decide)).trans x1215
    have x5127 := (fr1 5127 (by decide)).trans x5127
    have x7133 := (fr1 7133 (by decide)).trans x7133
    have x7253 := (fr1 7253 (by decide)).trans x7253
    have x7254 := (fr1 7254 (by decide)).trans x7254
    have x7258 := (fr1 7258 (by decide)).trans x7258
    have x8692 := (fr1 8692 (by decide)).trans x8692
    refine sc4_then (checkCodeTable_drop_take 133 3 Paths5.path_entry_817_ok)
      (sc4_k1 p1 f1 s1 a1 x7253 x7258 x7254) fun t2 p2 f2 s2 a2 fr2 q2 => ?_
    have hst := startRegs_frame hst (fun r hr => fr2 r (by revert r; decide +kernel))
    have x441 := (fr2 441 (by decide)).trans x441
    have x1215 := (fr2 1215 (by decide)).trans x1215
    have x5127 := (fr2 5127 (by decide)).trans x5127
    have x7133 := (fr2 7133 (by decide)).trans x7133
    have x8692 := (fr2 8692 (by decide)).trans x8692
    obtain ⟨x7253, x7258, x7254⟩ := q2
    refine sc4_then (checkCodeTable_drop_take 136 1 Paths5.path_entry_817_ok)
      (sc4_k2 p2 f2 s2 a2 x7254) fun t3 p3 f3 s3 a3 fr3 q3 => ?_
    have hst := startRegs_frame hst (fun r hr => fr3 r (by revert r; decide +kernel))
    have x441 := (fr3 441 (by decide)).trans x441
    have x1215 := (fr3 1215 (by decide)).trans x1215
    have x5127 := (fr3 5127 (by decide)).trans x5127
    have x7133 := (fr3 7133 (by decide)).trans x7133
    have x7253 := (fr3 7253 (by decide)).trans x7253
    have x7254 := (fr3 7254 (by decide)).trans x7254
    have x7258 := (fr3 7258 (by decide)).trans x7258
    have x8692 := (fr3 8692 (by decide)).trans x8692
    have x651 := q3
    refine ctlSkip_good (keep := sc4_kP2) (lo := 7603) (hi := 7604) Shard5.shardCode_ok
      (by decide) (by decide +kernel) p3 f3 s3 a3 fun t4 p4 f4 s4 a4 fr4 => ?_
    have hst := startRegs_frame hst (fun r hr => fr4 r (by revert r; decide +kernel))
    have x441 := (fr4 441 (by decide)).trans x441
    have x651 := (fr4 651 (by decide)).trans x651
    have x1215 := (fr4 1215 (by decide)).trans x1215
    have x5127 := (fr4 5127 (by decide)).trans x5127
    have x7133 := (fr4 7133 (by decide)).trans x7133
    have x7253 := (fr4 7253 (by decide)).trans x7253
    have x7254 := (fr4 7254 (by decide)).trans x7254
    have x7258 := (fr4 7258 (by decide)).trans x7258
    have x8692 := (fr4 8692 (by decide)).trans x8692
    refine sc4_then (sc4_ck_drop 138 Paths5.path_entry_817_ok)
      (sc4_k3 p4 f4 s4 a4 x651) fun t5 p5 f5 s5 a5 fr5 q5 => ?_
    have hst := startRegs_frame hst (fun r hr => fr5 r (by revert r; decide +kernel))
    have x441 := (fr5 441 (by decide)).trans x441
    have x1215 := (fr5 1215 (by decide)).trans x1215
    have x5127 := (fr5 5127 (by decide)).trans x5127
    have x7133 := (fr5 7133 (by decide)).trans x7133
    have x7253 := (fr5 7253 (by decide)).trans x7253
    have x7254 := (fr5 7254 (by decide)).trans x7254
    have x7258 := (fr5 7258 (by decide)).trans x7258
    have x8692 := (fr5 8692 (by decide)).trans x8692
    cases hc : scmpi .ne .b (addi v.pl 1) 0
    · rw [hc] at p5
      simp only [Bool.false_eq_true, ↓reduceIte] at p5 ⊢
      refine sc4_good_fin hp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      exacts [p5, f5, s5, a5, hst, x1215, x441, x5127, x7258]
    · rw [hc] at p5
      simp only [↓reduceIte] at p5 ⊢
      refine sc4_good_wsPlain ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      exacts [p5, f5, s5, a5, hst, x1215, x441, x5127, x7133, x8692, x7253, x7254,
        x7258]

theorem stepAt_pwend {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (r : Rd) (v : V) : StepAtL (code p L g) (D.mk' (.pwend r) v) := by
  cases r
  · exact sc4_pwend_first hp v
  · exact sc4_pwend_bias hp v
  · exact sc4_pwend_plain hp v

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Control

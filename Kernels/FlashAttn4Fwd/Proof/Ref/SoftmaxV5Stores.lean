-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5Common
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard3
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard4
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard5
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard6
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tc
import Lemmas.V5.SiteStep.Tma
import Lemmas.V5.SiteStep.Mem
import Tactics.PccClose


public section

/-! # Probability and statistics publication by the softmax warps -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
theorem atD_next {d d' : D} {t : TState} (hat : AtD L g d t)
    (hpc : d'.site.pc = d.site.pc + 1) (hsub : d'.site.sub = 0) (hsub0 : d.site.sub = 0)
    (hR : ∀ x ∈ regTbl L g d', x ∈ regTbl L g d) (hF : FamRegs L d t → FamRegs L d' t) :
    AtD L g d' (PTX.next t) := by
  obtain ⟨hp, hs, ha, hf, hr, hfam⟩ := hat
  refine ⟨?_, hs.trans (hsub0.trans hsub.symm), ha, hf, ?_, hF hfam⟩
  · show t.pc + 1 = _
    rw [hp, hpc]
  · have h1 : Holds t.regs (regTbl L g d) := regsHold_iff.mp hr
    exact (regsHold_iff (t := PTX.next t)).mpr (holds_sub h1 hR)

/-- **A site followed by the next site**: its event continues at the next instruction. -/
theorem step_here {d d' : D} {ins : Instr} (hcode : kernel.code[d.site.pc]? = some ins)
    (hloc : ins.op.isLocal = false) (hg : ins.guard = none)
    (hcont : ∀ {t e u}, AtD L g d t → Inv L g d →
      Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u) → u = PTX.next t)
    (hn : ∀ e, next L g d e = some (some d')) (hpc : d'.site.pc = d.site.pc + 1)
    (hsub : d'.site.sub = 0) (hsub0 : d.site.sub = 0)
    (hR : ∀ x ∈ regTbl L g d', x ∈ regTbl L g d) (hF : ∀ t, FamRegs L d t → FamRegs L d' t)
    (hI : Inv L g d → Inv L g d') : (machine L g).StepAt d :=
  stepAt_of_post hcode hloc (fun _ _ => by rw [hg]; rfl) fun hat hi hf => by
    obtain rfl := hcont hat hi hf
    exact Post.here (hn _) (atD_next hat hpc hsub hsub0 hR (hF _)) (hI hi)

theorem step_pwait1_0 (hpre : Pre P L mem0) (d : D) (hs : d.site = .pwait false 1) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  have hb : L.block % 32 = 0 := by rw [hpre.block]
  exact step_here (d' := ⟨.warpBar false, i, tt, w, m, l⟩) Cert.Shard5.code_tc_24 rfl rfl
    (fun _ _ hf => Option.some.inj
      (site_tc_wait_st Cert.Shard5.code_tc_24 Cert.Shard5.code_tc_24 hb hf).2)
    (fun _ => rfl) rfl rfl rfl (by tbl_regs'; sub_ok) (fun _ h => h) (by intro hi; inv_tac hi)

theorem step_warpBar_0 (hpre : Pre P L mem0) (d : D) (hs : d.site = .warpBar false) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  exact step_here (d' := ⟨.el false, i, tt, w, m, l⟩) Cert.Shard5.code_bar_6 rfl rfl
    (fun _ hi hf => by
      obtain ⟨_, -, hu⟩ := site_warp_bar Cert.Shard5.code_bar_6 Cert.Shard5.code_bar_6 readBits_m1
        (electMember_full (by have := hi.warp; simp only [laneOf, hpre.block]; omega)) hf
      exact Option.some.inj hu)
    (fun _ => rfl) rfl rfl rfl (by tbl_regs'; sub_ok) (fun _ h => h) (by intro hi; inv_tac hi)

theorem step_pst3_0 (d : D) (hs : d.site = .pst false 3) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  exact step_here (d' := ⟨.pwait false 1, i, tt, w, m, l⟩) (code_pst false 3) rfl rfl
    (fun hat _ hf => by
      obtain ⟨-, -, -, hu⟩ := fires_tcSt hf (by rw [hat.1]; exact noWait_pst false 3)
      exact hu)
    (fun _ => rfl) rfl rfl rfl (by tbl_regs'; sub_ok)
    (fun _ h => (by simp only [FamRegs] at h ⊢; exact h.1 : _))
    (by intro hi; inv_tac hi)

theorem step_pst2_0 (d : D) (hs : d.site = .pst false 2) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  exact step_here (d' := ⟨.pwait false 0, i, tt, w, m, l⟩) (code_pst false 2) rfl rfl
    (fun hat _ hf => by
      obtain ⟨-, -, -, hu⟩ := fires_tcSt hf (by rw [hat.1]; exact noWait_pst false 2)
      exact hu)
    (fun _ => rfl) rfl rfl rfl (by tbl_regs'; sub_ok)
    (fun _ h => by simp only [FamRegs] at h ⊢; exact ⟨h.1, h.2.2⟩)
    (by intro hi; inv_tac hi)

theorem step_pwait1_1 (hpre : Pre P L mem0) (d : D) (hs : d.site = .pwait true 1) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  have hb : L.block % 32 = 0 := by rw [hpre.block]
  exact step_here (d' := ⟨.warpBar true, i, tt, w, m, l⟩) Cert.Shard6.code_tc_34 rfl rfl
    (fun _ _ hf => Option.some.inj
      (site_tc_wait_st Cert.Shard6.code_tc_34 Cert.Shard6.code_tc_34 hb hf).2)
    (fun _ => rfl) rfl rfl rfl (by tbl_regs'; sub_ok) (fun _ h => h) (by intro hi; inv_tac hi)

theorem step_warpBar_1 (hpre : Pre P L mem0) (d : D) (hs : d.site = .warpBar true) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  exact step_here (d' := ⟨.el true, i, tt, w, m, l⟩) Cert.Shard6.code_bar_8 rfl rfl
    (fun _ hi hf => by
      obtain ⟨_, -, hu⟩ := site_warp_bar Cert.Shard6.code_bar_8 Cert.Shard6.code_bar_8 readBits_m1
        (electMember_full (by have := hi.warp; simp only [laneOf, hpre.block]; omega)) hf
      exact Option.some.inj hu)
    (fun _ => rfl) rfl rfl rfl (by tbl_regs'; sub_ok) (fun _ h => h) (by intro hi; inv_tac hi)

theorem step_pst3_1 (d : D) (hs : d.site = .pst true 3) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  exact step_here (d' := ⟨.pwait true 1, i, tt, w, m, l⟩) (code_pst true 3) rfl rfl
    (fun hat _ hf => by
      obtain ⟨-, -, -, hu⟩ := fires_tcSt hf (by rw [hat.1]; exact noWait_pst true 3)
      exact hu)
    (fun _ => rfl) rfl rfl rfl (by tbl_regs'; sub_ok)
    (fun _ h => (by simp only [FamRegs] at h ⊢; exact h.1 : _))
    (by intro hi; inv_tac hi)

theorem step_pst2_1 (d : D) (hs : d.site = .pst true 2) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  exact step_here (d' := ⟨.pwait true 0, i, tt, w, m, l⟩) (code_pst true 2) rfl rfl
    (fun hat _ hf => by
      obtain ⟨-, -, -, hu⟩ := fires_tcSt hf (by rw [hat.1]; exact noWait_pst true 2)
      exact hu)
    (fun _ => rfl) rfl rfl rfl (by tbl_regs'; sub_ok)
    (fun _ h => by simp only [FamRegs] at h ⊢; exact ⟨h.1, h.2.2⟩)
    (by intro hi; inv_tac hi)

/-- A store of the statistics word continues at the next instruction. -/
theorem store_cont (hpre : Pre P L mem0) {pc r src : Nat} {v : Value} {a : MemAccess}
    {t u : TState} {e : Event} {ins : Instr}
    (hc : kernel.code[pc]? = some ins) (hcode : kernel.code[pc]? = some ⟨none, .mem a⟩)
    (hr0 : a.rule = some .threadAccess) (hs0 : a.locSpace? = some .shared)
    (hb : a.addr.base = .reg r 32) (hk : a.kind = .store) (hsem : a.sem = .weak)
    (hoff : a.addr.off = ((332 : Nat) : Int)) (hw : a.elem.width = 32) (hsrc : a.srcs = [.reg src])
    (hsub : t.sub = 0) (hr : t.regs r = some (Prologue.sb L (4 * tidOf L g)))
    (hv : t.regs src = some v) (hvb : v.bytes = 4)
    (hf : Fires pc (eventTmpl asms L g t ins.op) e (some u)) : u = PTX.next t := by
  have hbase := hpre.sharedRange
  have hal := hpre.sharedAlignment
  unfold sharedBytes at hbase
  have ht : tidOf L g < 512 := by simp only [tidOf, hpre.block]; exact Nat.mod_lt _ (by decide)
  have hd := effAddr_shared_off (L := L) (g := g) (k := 332) hr (by omega)
  rw [← hoff] at hd
  rw [tmpl_store_shared_1 (A := asms) (v := v) (sv := v) hc hcode hr0 hs0 hb hk hsem hd
    (by rw [hw]; decide) (by rw [hw]; dsimp only; omega) hsrc hsub
    (by simp [readValue, readReg, hv, pure, Except.pure])
    (storeValue_of_bytes (by rw [hvb, hw]))] at hf
  obtain ⟨-, hu⟩ := hf
  rw [Option.some.inj hu]
  obtain ⟨pc0, regs, cf, sub, acc, f⟩ := t
  simp only at hsub; subst hsub
  rfl

theorem step_alphaSt (hpre : Pre P L mem0) (d : D) (hs : d.site = .alphaSt) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  exact step_here (d' := ⟨.gen 1, i, tt, w, m, l⟩) Cert.Shard5.code_store_0 rfl rfl
    (fun hat _ hf => store_cont hpre (hc := Cert.Shard5.code_store_0) Cert.Shard5.code_store_0
      rfl rfl rfl rfl rfl rfl rfl rfl hat.2.1
      (regv hat rAlphaAddr (Prologue.sb L (4 * tidOf L g)))
      (regv hat rAlpha (alphaV L ⟨.alphaSt, i, tt, w, m, l⟩)) (alphaV_bytes L _) hf)
    (fun _ => rfl) rfl rfl rfl (by tbl_regs'; sub_ok) (fun _ h => h) (by intro hi; inv_tac hi)

theorem step_lSt (hpre : Pre P L mem0) (d : D) (hs : d.site = .lSt) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  exact step_here (d' := ⟨.gen 2, i, tt, w, m, l⟩) Cert.Shard7.code_store_1 rfl rfl
    (fun hat hi hf => store_cont hpre (hc := Cert.Shard7.code_store_1) Cert.Shard7.code_store_1
      rfl rfl rfl rfl rfl rfl rfl rfl hat.2.1
      (regv hat rLAddr (Prologue.sb L (4 * tidOf L g))) (regv hat rSum l) hi.lBytes hf)
    (fun _ => rfl) rfl rfl rfl (by tbl_regs'; sub_ok) (fun _ _ => trivial)
    (by intro hi; inv_tac hi)

theorem barEnd_A (hw : warpOf L g < 8) (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 3750 [3750, 3751] (regTbl L g ⟨.barEnd, i, tt, w, m, l⟩) 3752
      ((dstAt 3751, .pred true) :: regTbl L g ⟨.barEnd, i, tt, w, m, l⟩) := by
  have h3751 : dstAt 3751 = 290 := by decide +kernel
  rw [h3751]
  tbl_regs'
  seg_run [] []

theorem barEnd_B (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 3752 [3752] ((dstAt 3751, .pred true) :: regTbl L g ⟨.barEnd, i, tt, w, m, l⟩) 4896
      (regTbl L g ⟨.exit, i, tt, w, m, l⟩) := by
  have h3751 : dstAt 3751 = 290 := by decide +kernel
  rw [h3751]
  tbl_regs'
  seg_run [] []

theorem step_barEnd (d : D) (hs : d.site = .barEnd) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard7.instr_bar_10) Cert.Shard7.code_bar_10 rfl
    (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_async_next (by unfold Cert.Shard7.instr_bar_10; trivial) hf
  refine .lands (d' := (⟨.exit, i, tt, w, m, l⟩ : D)) (by simp [next])
    (spath_table (by decide +kernel)) (lands_seg hat rfl rfl
      ((barEnd_A hi.warp i tt w m l).comp (barEnd_B i tt w m l) (keysOk_spec (by kernel_rfl)))
      (regsHold_iff.mp (atD_regs hat)) ?_ (by inv_tac hi))
  intro t' h1 h2 h3 h4 _ _
  exact ⟨h1, h2, h3, h4, trivial, trivial⟩

theorem step_exit (d : D) (hs : d.site = .exit) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  exact stepAt_exit Cert.Shard9.code_exit_0 (.inl rfl) (fun _ _ => rfl)

theorem xr1 (a : Nat) : a % 2 ^^^ 1 = (a + 1) % 2 := by
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rw [h]
  · have : (0 : Nat) ^^^ 1 = 1 := rfl
    omega
  · have : (1 : Nat) ^^^ 1 = 0 := rfl
    omega

theorem xr1' (a : Nat) : a % 2 % 18446744073709551616 ^^^ 1 = (a + 1) % 2 := by
  rw [Nat.mod_eq_of_lt (a := a % 2) (by omega)]
  exact xr1 a

theorem xr1'' (a : Nat) : a % 2 % 4294967296 ^^^ 1 = (a + 1) % 2 := by
  rw [Nat.mod_eq_of_lt (a := a % 2) (by omega)]
  exact xr1 a

/-! ## The probability waits, the elections and the second arrivals -/

theorem pw0_seg0 (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 2549 [2549] (regTbl L g ⟨.pwait false 0, i, tt, w, m, l⟩) 2550
      (regTbl L g ⟨.pArr false, i, tt, w, m, l⟩) := by
  tbl_regs'
  seg_run [] []

theorem pw0_seg1 (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 3564 [3564] (regTbl L g ⟨.pwait true 0, i, tt, w, m, l⟩) 3565
      (regTbl L g ⟨.pArr true, i, tt, w, m, l⟩) := by
  tbl_regs'
  seg_run [] []

theorem step_pwait0_0 (hpre : Pre P L mem0) (d : D) (hs : d.site = .pwait false 0) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  have hb : L.block % 32 = 0 := by rw [hpre.block]
  refine stepAt_of_post (ins := Cert.Shard4.instr_tc_22) Cert.Shard4.code_tc_22 rfl
    (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := Option.some.inj
    (site_tc_wait_st Cert.Shard4.code_tc_22 Cert.Shard4.code_tc_22 hb hf).2
  have hfam : ProbRegs L false (⟨.pwait false 0, i, tt, w, m, l⟩ : D) t ∧
      CvtRegs L false 2 (⟨.pwait false 0, i, tt, w, m, l⟩ : D) t := atD_fam hat
  refine .lands (d' := (⟨.pArr false, i, tt, w, m, l⟩ : D)) (by simp [next])
    (spath_table (by decide +kernel))
    (lands_seg hat rfl rfl (pw0_seg0 i tt w m l) (regsHold_iff.mp (atD_regs hat)) ?_
      (by inv_tac hi))
  intro t' h1 h2 h3 h4 hG fr
  refine ⟨h1, h2, h3, h4, regsHold_iff.mpr hG, ?_⟩
  exact ⟨probRegs_frame (fun _ => rfl) hfam.1 (frame_of_ok (by kernel_rfl) fr),
    cvtRegs_frame (le_refl _) (fun _ => rfl) hfam.2 (frame_of_ok (by kernel_rfl) fr)⟩

theorem step_pwait0_1 (hpre : Pre P L mem0) (d : D) (hs : d.site = .pwait true 0) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  have hb : L.block % 32 = 0 := by rw [hpre.block]
  refine stepAt_of_post (ins := Cert.Shard6.instr_tc_32) Cert.Shard6.code_tc_32 rfl
    (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := Option.some.inj
    (site_tc_wait_st Cert.Shard6.code_tc_32 Cert.Shard6.code_tc_32 hb hf).2
  have hfam : ProbRegs L true (⟨.pwait true 0, i, tt, w, m, l⟩ : D) t ∧
      CvtRegs L true 2 (⟨.pwait true 0, i, tt, w, m, l⟩ : D) t := atD_fam hat
  refine .lands (d' := (⟨.pArr true, i, tt, w, m, l⟩ : D)) (by simp [next])
    (spath_table (by decide +kernel))
    (lands_seg hat rfl rfl (pw0_seg1 i tt w m l) (regsHold_iff.mp (atD_regs hat)) ?_
      (by inv_tac hi))
  intro t' h1 h2 h3 h4 hG fr
  refine ⟨h1, h2, h3, h4, regsHold_iff.mpr hG, ?_⟩
  exact ⟨probRegs_frame (fun _ => rfl) hfam.1 (frame_of_ok (by kernel_rfl) fr),
    cvtRegs_frame (le_refl _) (fun _ => rfl) hfam.2 (frame_of_ok (by kernel_rfl) fr)⟩

/-- From the end of a first tile's arrivals to its second statistics poll. -/
theorem tail0_seg (hpre : Pre P L mem0) (hw : warpOf L g < 8) (i tt : Nat) (w : Nat → Value)
    (m l : Value) :
    Seg L g 2567 (List.range' 2567 7) (regTbl L g ⟨.el false, i, tt, w, m, l⟩) 2574
      (regTbl L g ⟨.statsW 1, i, tt, w, m, l⟩) := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hs := setp_gt3 (w := warpOf L g) (by omega)
  have hsk := skOf_eq hpre
  have := hpre.skRange
  have h1 : decide (trips L ≤ 1) = decide (trips L - 1 < 1) := by
    simp only [decide_eq_decide]; omega
  have htr : trips L - 1 < 2 ^ 31 := by rw [trips_eq hpre]; omega
  tbl_regs'
  rw [h1]
  by_cases h3 : 3 < warpOf L g
  · seg_run [hs, h3, decide_true, decide_false] [stOf, h3, xr1, xr1',
      xr1'']
  · seg_run [hs, h3, decide_true, decide_false] [stOf, h3, xr1, xr1',
      xr1'']

theorem st23 : decide (Site.statsW 2 = Site.statsW 3) = false := by decide

/-- From the end of a loop tile's arrivals to its statistics poll. -/
theorem tail1_seg (hpre : Pre P L mem0) (hw : warpOf L g < 8) (i tt : Nat) (w : Nat → Value)
    (m l : Value) :
    Seg L g 3582 (List.range' 3582 5) (regTbl L g ⟨.el true, i, tt, w, m, l⟩) 3587
      (regTbl L g ⟨.statsW 2, i, tt, w, m, l⟩) := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hs := setp_gt3 (w := warpOf L g) (by omega)
  tbl_regs'
  simp only [st23, Bool.false_eq_true, ↓reduceIte]
  by_cases h3 : 3 < warpOf L g
  · seg_run [hs, h3, decide_true, decide_false] [stOf, h3]
  · seg_run [hs, h3, decide_true, decide_false] [stOf, h3]

/-- An election, then a piece of the path from its two results. -/
theorem lands_el {d d' : D} {t : TState} (hat : AtD L g d t) (hsub : d.site.sub = 0)
    {p q : Nat} {b : Bool} {v : Value} {pc stop : Nat} {pcs : List Nat}
    {F G : List (Nat × Value)} (hpc : d.site.pc + 1 = pc)
    (hseg : Seg L g pc pcs ((p, .pred b) :: (q, v) :: F) stop G)
    (hF : Holds t.regs F) (hp : p ∉ F.map Prod.fst) (hq : q ∉ F.map Prod.fst) (hpq : p ≠ q)
    (hd' : ∀ t' : TState, t'.pc = stop → t'.sub = 0 → t'.acc = [] → t'.fault = none →
      Holds t'.regs G → (∀ r, r ∉ pathW pcs → r ∉ ((p, Value.pred b) :: (q, v) :: F).map
        Prod.fst → t'.regs r = t.regs r) → AtD L g d' t') (hi : Inv L g d') :
    Lands (machine L g) (spath pcs) d' (PTX.next (setReg (setReg t q v) p (.pred b))) := by
  obtain ⟨pc0, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hp0, hs, ha, hf, -⟩ := hat
  simp only at hp0 hs ha hf hF; subst hp0 hs ha hf
  have hF' : Holds (Function.update (Function.update regs q (some v)) p (some (.pred b)))
      ((p, .pred b) :: (q, v) :: F) :=
    ⟨by simp, by rw [Function.update_of_ne hpq.symm]; simp,
      holds_frame hF fun r hr => by
        rw [Function.update_of_ne (by rintro rfl; exact hp hr),
          Function.update_of_ne (by rintro rfl; exact hq hr)]⟩
  obtain ⟨t', e, h1, h2, h3, h4, hG, fr⟩ := hseg _ cf hF'
  refine ⟨t', ?_, hd' t' h1 h2 h3 h4 hG fun r hr hrF => ?_, hi⟩
  · rw [← e, hsub, ← hpc]; rfl
  · rw [fr r hr hrF]
    simp only [List.map_cons, List.mem_cons, not_or] at hrF
    simp [Function.update_of_ne hrF.1, Function.update_of_ne hrF.2.1]

/-- The leader tests the elections of the first and of a loop tile write (`elect.sync`'s second
destination, `electPAt`), as literals for the pieces' runs (checked by `el_regs`). -/
abbrev nElLead0 : Nat := 276
abbrev nElLead1 : Nat := 283

/-- The leader-test register of the `elect.sync` at `pc`. -/
abbrev electPAt (pc : Nat) : Nat :=
  match (instrAt pc).op with
  | .warp w => (w.dsts.getD 1 none).getD 0
  | _ => 0

theorem el_regs : electPAt (Site.pc (.el false)) = nElLead0 ∧
    electPAt (Site.pc (.el true)) = nElLead1 := by
  decide +kernel

theorem el_l0 (v : Value) (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 2563 [2563, 2564, 2565] ((nElLead0, .pred true) :: (1972, v) ::
      regTbl L g ⟨.el false, i, tt, w, m, l⟩) 2566
      (regTbl L g ⟨.p2Arr false, i, tt, w, m, l⟩) := by
  tbl_regs'
  seg_run [] []

theorem el_n0 (v : Value) (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 2563 [2563, 2564] ((nElLead0, .pred false) :: (1972, v) ::
      regTbl L g ⟨.el false, i, tt, w, m, l⟩) 2567
      (regTbl L g ⟨.el false, i, tt, w, m, l⟩) := by
  tbl_regs'
  seg_run [] []

theorem el_l1 (v : Value) (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 3578 [3578, 3579, 3580] ((nElLead1, .pred true) :: (2685, v) ::
      regTbl L g ⟨.el true, i, tt, w, m, l⟩) 3581
      (regTbl L g ⟨.p2Arr true, i, tt, w, m, l⟩) := by
  tbl_regs'
  seg_run [] []

theorem el_n1 (v : Value) (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 3578 [3578, 3579] ((nElLead1, .pred false) :: (2685, v) ::
      regTbl L g ⟨.el true, i, tt, w, m, l⟩) 3582
      (regTbl L g ⟨.el true, i, tt, w, m, l⟩) := by
  tbl_regs'
  seg_run [] []

theorem step_el_0 (hpre : Pre P L mem0) (d : D) (hs : d.site = .el false) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard5.instr_elect_52) Cert.Shard5.code_elect_52 rfl
    (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  have hw8 := hi.warp
  have hl : laneOf L g < 32 := by simp only [laneOf, hpre.block]; omega
  obtain ⟨inst, ld, rfl, hu⟩ := site_elect Cert.Shard5.code_elect_52 Cert.Shard5.code_elect_52
    readBits_m1 (electMember_full hl) hf
  obtain rfl := Option.some.inj hu
  have hfam : ProbRegs L false (⟨.el false, i, tt, w, m, l⟩ : D) t := atD_fam hat
  have hF := regsHold_iff.mp (atD_regs hat)
  by_cases hld : laneOf L g = ld
  · have hb : (laneOf L g == ld) = true := by simp [hld]
    simp only [hb]
    refine .lands (d' := (⟨.p2Arr false, i, tt, w, m, l⟩ : D)) (by simp [next, hld])
      (spath_table (by decide +kernel))
      (lands_el hat rfl rfl (el_l0 _ i tt w m l) hF (by tbl_regs'; simp) (by tbl_regs'; simp)
        (by decide) ?_ (by inv_tac hi))
    intro t' h1 h2 h3 h4 hG fr
    exact ⟨h1, h2, h3, h4, regsHold_iff.mpr hG,
      probRegs_frame (fun _ => rfl) hfam (frame_of_ok (by kernel_rfl) fr)⟩
  · have hb : (laneOf L g == ld) = false := by simp [hld]
    simp only [hb]
    refine .lands (d' := (⟨.statsW 1, i, tt, w, m, l⟩ : D)) (by simp [next, hld])
      (spath_table (by decide +kernel))
      (lands_el hat rfl rfl ((el_n0 _ i tt w m l).comp (tail0_seg hpre hw8 i tt w m l)
          (keysOk_spec (by kernel_rfl))) hF (by tbl_regs'; simp) (by tbl_regs'; simp)
        (by decide) ?_ (by inv_tac hi))
    intro t' h1 h2 h3 h4 hG fr
    exact ⟨h1, h2, h3, h4, regsHold_iff.mpr hG,
      probRegs_frame (fun _ => rfl) hfam (frame_of_ok (by kernel_rfl) fr)⟩

theorem keys_el1 (i tt : Nat) (w : Nat → Value) (m l : Value) :
    (regTbl L g ⟨.el true, i, tt, w, m, l⟩).map Prod.fst = [336, 337, 342, 343, 665, 970, 3250,
      3251, 3936, 3906, 404, 405, 406, 407, 1017, 3901, 3930, 3934, 3935, 4109, 3931, 3933, 512,
      513] := by
  simp only [regTbl, baseTbl, totTbl, loopTbl, siteTbl, pTbl, tripTbl, List.map_cons,
    List.map_append, List.map_nil, List.cons_append, List.nil_append, ↓reduceIte]
  simp only [regs_base, regs_loop, regs_site]

/-- A loop tile's election, not the leader: to the statistics poll. -/
theorem el1_n (hpre : Pre P L mem0) {i tt : Nat} {w : Nat → Value} {m l : Value} {t : TState}
    (hat : AtD L g ⟨.el true, i, tt, w, m, l⟩ t) (hi : Inv L g ⟨.el true, i, tt, w, m, l⟩)
    (ld : Nat) :
    Lands (machine L g) (spath ([3578, 3579] ++ List.range' 3582 5))
      (⟨.statsW 2, i, tt, w, m, l⟩ : D)
      (PTX.next (setReg (setReg t 2685 (.bits 32 (BitVec.ofNat 64 ld))) 283 (.pred false))) := by
  have hfam : ProbRegs L true (⟨.el true, i, tt, w, m, l⟩ : D) t := atD_fam hat
  have hF := regsHold_iff.mp (atD_regs hat)
  refine lands_el hat rfl rfl ((el_n1 _ i tt w m l).comp (tail1_seg hpre hi.warp i tt w m l)
      (keysOk_spec (by kernel_rfl))) hF (by rw [keys_el1]; decide) (by rw [keys_el1]; decide)
    (by decide) ?_ (by inv_tac hi)
  intro t' h1 h2 h3 h4 hG fr
  refine ⟨h1, h2, h3, h4, regsHold_iff.mpr hG, ?_⟩
  have hk : ((283, Value.pred false) :: (2685, Value.bits 32 (BitVec.ofNat 64 ld)) ::
      regTbl L g ⟨.el true, i, tt, w, m, l⟩).map Prod.fst = [283, 2685, 336, 337, 342, 343,
        665, 970, 3250, 3251, 3936, 3906, 404, 405, 406, 407, 1017, 3901, 3930, 3934, 3935,
        4109, 3931, 3933, 512, 513] := by
    rw [List.map_cons, List.map_cons, keys_el1]
  have hok : famOk (probList true) (pathW ([3578, 3579] ++ List.range' 3582 5) ++
      ((283, Value.pred false) :: (2685, Value.bits 32 (BitVec.ofNat 64 ld)) ::
        regTbl L g ⟨.el true, i, tt, w, m, l⟩).map Prod.fst) = true := by
    rw [hk]
    decide +kernel
  exact probRegs_frame (fun _ => rfl) hfam (frame_of_ok hok fr)

theorem step_el_1 (hpre : Pre P L mem0) (d : D) (hs : d.site = .el true) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard6.instr_elect_53) Cert.Shard6.code_elect_53 rfl
    (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  have hw8 := hi.warp
  have hl : laneOf L g < 32 := by simp only [laneOf, hpre.block]; omega
  obtain ⟨inst, ld, rfl, hu⟩ := site_elect Cert.Shard6.code_elect_53 Cert.Shard6.code_elect_53
    readBits_m1 (electMember_full hl) hf
  obtain rfl := Option.some.inj hu
  have hfam : ProbRegs L true (⟨.el true, i, tt, w, m, l⟩ : D) t := atD_fam hat
  have hF := regsHold_iff.mp (atD_regs hat)
  by_cases hld : laneOf L g = ld
  · have hb : (laneOf L g == ld) = true := by simp [hld]
    simp only [hb]
    refine .lands (d' := (⟨.p2Arr true, i, tt, w, m, l⟩ : D)) (by simp [next, hld])
      (spath_table (by decide +kernel))
      (lands_el hat rfl rfl (el_l1 _ i tt w m l) hF (by rw [keys_el1]; decide)
        (by rw [keys_el1]; decide)
        (by decide) ?_ (by inv_tac hi))
    intro t' h1 h2 h3 h4 hG fr
    exact ⟨h1, h2, h3, h4, regsHold_iff.mpr hG,
      probRegs_frame (fun _ => rfl) hfam (frame_of_ok (by kernel_rfl) fr)⟩
  · have hb : (laneOf L g == ld) = false := by simp [hld]
    simp only [hb]
    exact .lands (d' := (⟨.statsW 2, i, tt, w, m, l⟩ : D)) (by simp [next, hld])
      (spath_table (by decide +kernel)) (el1_n hpre hat hi ld)

theorem step_p2Arr_0 (hpre : Pre P L mem0) (d : D) (hs : d.site = .p2Arr false) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard5.instr_mbarArrive_11) Cert.Shard5.code_mbarArrive_11
    rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  simp only [Cert.Shard5.instr_mbarArrive_11] at hf
  obtain rfl := Correction.fires_arrive_cont hf
  rw [mbarStateDest_none]
  have hfam : ProbRegs L false (⟨.p2Arr false, i, tt, w, m, l⟩ : D) t := atD_fam hat
  refine .lands (d' := (⟨.statsW 1, i, tt, w, m, l⟩ : D)) (by simp [next])
    (spath_table (by decide +kernel))
    (lands_seg hat rfl rfl ((tail0_seg hpre hi.warp i tt w m l).mono (by tbl_regs'; sub_ok)
      fun _ h => h) (regsHold_iff.mp (atD_regs hat)) ?_ (by inv_tac hi))
  intro t' h1 h2 h3 h4 hG fr
  refine ⟨h1, h2, h3, h4, regsHold_iff.mpr hG, ?_⟩
  exact probRegs_frame (fun _ => rfl) hfam (frame_of_ok (by kernel_rfl) fr)

theorem step_p2Arr_1 (hpre : Pre P L mem0) (d : D) (hs : d.site = .p2Arr true) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard6.instr_mbarArrive_13) Cert.Shard6.code_mbarArrive_13
    rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  simp only [Cert.Shard6.instr_mbarArrive_13] at hf
  obtain rfl := Correction.fires_arrive_cont hf
  rw [mbarStateDest_none]
  have hfam : ProbRegs L true (⟨.p2Arr true, i, tt, w, m, l⟩ : D) t := atD_fam hat
  refine .lands (d' := (⟨.statsW 2, i, tt, w, m, l⟩ : D)) (by simp [next])
    (spath_table (by decide +kernel))
    (lands_seg hat rfl rfl ((tail1_seg hpre hi.warp i tt w m l).mono (by tbl_regs'; sub_ok)
      fun _ h => h) (regsHold_iff.mp (atD_regs hat)) ?_ (by inv_tac hi))
  intro t' h1 h2 h3 h4 hG fr
  refine ⟨h1, h2, h3, h4, regsHold_iff.mpr hG, ?_⟩
  exact probRegs_frame (fun _ => rfl) hfam (frame_of_ok (by kernel_rfl) fr)

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

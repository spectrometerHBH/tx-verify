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

/-! # Entry, integer polls, and item exit of the softmax warps -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

/-! ## 4. The start -/

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

theorem step_setMaxReg (d : D) (hs : d.site = .setMaxReg) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard2.instr_setMaxReg_4) Cert.Shard2.code_setMaxReg_4 rfl
    (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  rw [tmpl_set_max_reg (A := asms) (L := L) (g := g) (t := t) Cert.Shard2.code_setMaxReg_4
    Cert.Shard2.code_setMaxReg_4 (by decide)] at hf
  obtain ⟨-, -, hu⟩ := hf
  cases hu
  rw [atD_over hat]
  refine Post.here (d' := (⟨.bar0, i, tt, w, m, l⟩ : D)) rfl ?_ ?_
  · refine ⟨rfl, rfl, rfl, rfl, ?_, trivial⟩
    simp only [regTbl, baseTbl, totTbl, List.cons_append, List.nil_append]
    sm_regs
    simp only [RegsHold]
    and_intros
    all_goals first | trivial | pcc_read_eval []
  · inv_tac hi

/-! ### The start's registers -/

/-- The start's intermediate registers: the stage test, the mask test, the warp's index in its
stage, `sk / 128`, the item test, the stage's barrier base. -/
abbrev rHiSt : Nat := dstAt 1208
abbrev rMaskP : Nat := dstAt 1221
abbrev rKIdx : Nat := dstAt 1213
abbrev rNT : Nat := dstAt 1217
abbrev rNoItem : Nat := dstAt 1231
abbrev rStB : Nat := dstAt 1225

theorem regs_start : rHiSt = 141 ∧ rMaskP = 144 ∧ rKIdx = 993 ∧ rNT = 997 ∧
    rNoItem = 145 ∧ rStB = 403 := by
  decide +kernel

/-- The hand-off registers with the item count. -/
abbrev startTbl (L : Launch) (g : Nat) : List (Nat × Value) := baseTbl L g ++ totTbl L

theorem bar0_A (hpre : Pre P L mem0) (hw : warpOf L g < 8) :
    Seg L g 1208 (List.range' 1208 14) (startTbl L g) 1222
      ([(rHiSt, .pred (decide (3 < warpOf L g))), (rMaskP, .pred false),
        (rKIdx, b32 (kOf L g)), (rNT, b32 (skOf L / 128))] ++ startTbl L g) := by
  have hsk := skOf_eq hpre
  have := hpre.skRange
  have := hpre.skDiv128
  simp only [startTbl, baseTbl, totTbl, List.cons_append, List.nil_append]
  simp only [regs_start, regs_base]
  seg_run [] [kOf]

abbrev rB144 : Nat := dstAt 1234
abbrev rB160 : Nat := dstAt 1236

theorem regs_start2 : rB144 = 1004 ∧ rB160 = 1005 := by decide +kernel

/-- Close the side condition of `Seg.comp` by the written registers. -/
macro "comp_ok" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  intro r hr hw
  simp only [$ts,*] at hr ⊢
  simp only [regs_start, regs_start2, regs_base, regs_loop, regs_site, regs_addr] at hr ⊢
  simp only [reducePathW, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false, List.cons_append, List.nil_append, List.append_nil, List.map_append,
    List.mem_append] at hr hw ⊢
  omega))

/-- The registers the start computes, in the order of the pieces. -/
abbrev b0A (L : Launch) (g : Nat) : List (Nat × Value) :=
  [(rHiSt, .pred (decide (3 < warpOf L g))), (rMaskP, .pred false), (rKIdx, b32 (kOf L g)),
    (rNT, b32 (skOf L / 128))]
abbrev b0B (L : Launch) (g : Nat) : List (Nat × Value) :=
  [(rNoItem, .pred (decide (totOf L ≤ clusterOf L g))), (rStB, Prologue.sb L (8 * stOf L g)),
    (rTripsM1, b32 (skOf L / 128 - 1)), (rNamed, b32 (kOf L g + 3 + 4 * stOf L g)),
    (rStatsPar, b32 1)]
abbrev b0C (L : Launch) (g : Nat) : List (Nat × Value) :=
  (rP2Lead, leadPtr L g (160 + 8 * stOf L g)) :: (rB160, Prologue.sb L (160 + 8 * stOf L g)) ::
    (rPLead, leadPtr L g (144 + 8 * stOf L g)) :: (rB144, Prologue.sb L (144 + 8 * stOf L g)) ::
    (b0B L g ++ startTbl L g)
abbrev b0E (L : Launch) (g : Nat) : List (Nat × Value) :=
  (rScale, scaleV L) ::
    ([(rStatsPar, b32 1), (rTilePar, b32 0), (rGrid, .bits 32 (Work.GW L))] ++ b0C L g)
abbrev b0F (L : Launch) (g : Nat) : List (Nat × Value) :=
  [(rScalePair, joinValue (scaleV L) (scaleV L)), (rWork, .bits 32 (Work.workW L g 0)),
    (rStats0Bar, Prologue.sb L (240 + 8 * stOf L g)), (rStage, Prologue.sb L (8 * stOf L g))] ++
    ldAddrTbl L g false 0 ++ stAddrTbl L g false 0

/-- Unfold the start's register lists to numbers. -/
macro "b0_regs" : tactic => `(tactic| (
  simp only [b0A, b0B, b0C, b0E, b0F, startTbl, baseTbl, totTbl, ldAddrTbl_0, stAddrTbl_0,
    List.cons_append, List.nil_append]
  simp only [regs_start, regs_start2, regs_base, regs_loop, regs_site, regs_addr]))

theorem bar0_B (hpre : Pre P L mem0) (hg : g < L.threads) (hw : warpOf L g < 8) :
    Seg L g 1222 (List.range' 1222 11) (b0A L g ++ startTbl L g) 1233
      (b0B L g ++ startTbl L g) := by
  have hsk := skOf_eq hpre
  have := hpre.skRange
  have := hpre.skDiv128
  have := hpre.skPos
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hcl := clusterOf_lt hpre hg
  have htot := totOf_lt hpre
  have hcs := clusters_le hpre
  b0_regs
  by_cases h3 : 3 < warpOf L g <;> simp only [h3, decide_true, decide_false]
  · seg_run [] [kOf, stOf, h3]
  · seg_run [] [kOf, stOf, h3]

theorem bar0_C (hpre : Pre P L mem0) (hw : warpOf L g < 8) (hT : clusterOf L g < totOf L) :
    Seg L g 1233 [1233, 1234] (b0B L g ++ startTbl L g) 1235
      ((rB144, Prologue.sb L (144 + 8 * stOf L g)) :: (b0B L g ++ startTbl L g)) := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hd : decide (totOf L ≤ clusterOf L g) = false := by simp; omega
  b0_regs
  simp only [hd]
  seg_run [] [stOf]

theorem bar0_D (hpre : Pre P L mem0) (hw : warpOf L g < 8) :
    Seg L g 1236 [1236] ((rPLead, leadPtr L g (144 + 8 * stOf L g)) ::
        (rB144, Prologue.sb L (144 + 8 * stOf L g)) :: (b0B L g ++ startTbl L g)) 1237
      ((rB160, Prologue.sb L (160 + 8 * stOf L g)) ::
        (rPLead, leadPtr L g (144 + 8 * stOf L g)) ::
        (rB144, Prologue.sb L (144 + 8 * stOf L g)) :: (b0B L g ++ startTbl L g)) := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  b0_regs
  seg_run [] [stOf]

theorem bar0_E (hpre : Pre P L mem0) :
    Seg L g 1238 [1238, 1239, 1240] (b0C L g) 1241
      ([(rStatsPar, b32 1), (rTilePar, b32 0), (rGrid, .bits 32 (Work.GW L))] ++ b0C L g) := by
  b0_regs
  seg_run [Launch.oneDim_nclusteridOf hpre.oneDimLaunch.1] [Work.GW, Work.G, Dim3.get]

theorem bar0_F1 (hpre : Pre P L mem0) (hw : warpOf L g < 8) (h3 : 3 < warpOf L g) :
    Seg L g 1242 (List.range' 1242 17)
      (b0E L g) 1259 (b0F L g ++ b0E L g) := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hb := hpre.block
  b0_regs
  have hs := setp_gt3 (w := warpOf L g) (by omega)
  have hwo : warpOf L g = g % 512 / 32 := by simp [warpOf, hb]
  seg_run [Launch.oneDim_tidOf hpre.oneDimLaunch.1, hpre.oneDimLaunch.1.1, Dim3.get, hs, h3,
    decide_true, decide_false] [stOf, kOf, tmem, h3, Work.workW, hb, ← hwo]

theorem bar0_F0 (hpre : Pre P L mem0) (hw : warpOf L g < 8) (h3 : ¬ 3 < warpOf L g) :
    Seg L g 1242 (List.range' 1242 17)
      (b0E L g) 1259 (b0F L g ++ b0E L g) := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hb := hpre.block
  b0_regs
  have hs := setp_gt3 (w := warpOf L g) (by omega)
  have hwo : warpOf L g = g % 512 / 32 := by simp [warpOf, hb]
  seg_run [Launch.oneDim_tidOf hpre.oneDimLaunch.1, hpre.oneDimLaunch.1.1, Dim3.get, hs, h3,
    decide_true, decide_false] [stOf, kOf, tmem, h3, Work.workW, hb, ← hwo]

theorem bar0_M1 (hpre : Pre P L mem0) (hg : g < L.threads) (hw : warpOf L g < 8) :
    Seg L g 1235 [1235] ((rB144, Prologue.sb L (144 + 8 * stOf L g)) ::
        (b0B L g ++ startTbl L g)) 1236
      ((rPLead, leadPtr L g (144 + 8 * stOf L g)) ::
        (rB144, Prologue.sb L (144 + 8 * stOf L g)) :: (b0B L g ++ startTbl L g)) :=
  seg_mapa hpre hg (pc := 1235) (dd := rPLead) (ra := rB144) (rb := rLead) (by kernel_rfl)
    (by decide) (List.mem_cons_self ..) (by b0_regs; simp)
    (by simp only [stOf]; omega) (by decide +kernel) (by b0_regs; simp)

theorem bar0_M2 (hpre : Pre P L mem0) (hg : g < L.threads) (hw : warpOf L g < 8) :
    Seg L g 1237 [1237] ((rB160, Prologue.sb L (160 + 8 * stOf L g)) ::
        (rPLead, leadPtr L g (144 + 8 * stOf L g)) ::
        (rB144, Prologue.sb L (144 + 8 * stOf L g)) :: (b0B L g ++ startTbl L g)) 1238 (b0C L g) :=
  seg_mapa hpre hg (pc := 1237) (dd := rP2Lead) (ra := rB160) (rb := rLead) (by kernel_rfl)
    (by decide) (List.mem_cons_self ..) (by b0_regs; simp)
    (by simp only [stOf]; omega) (by decide +kernel) (by b0_regs; simp)

theorem bar0_S (hpre : Pre P L mem0) :
    Seg L g 1241 [1241]
      ([(rStatsPar, b32 1), (rTilePar, b32 0), (rGrid, .bits 32 (Work.GW L))] ++ b0C L g) 1242
      (b0E L g) :=
  seg_scale hpre (pc := 1241) (dd := rScale) (a := scaleLd rScale) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by decide)
    (by decide +kernel) (by b0_regs; simp)

/-- The start with items: from the barrier to the first statistics poll. -/
theorem bar0_seg (hpre : Pre P L mem0) (hg : g < L.threads) (hw : warpOf L g < 8)
    (hT : clusterOf L g < totOf L) :
    Seg L g 1208 (List.range' 1208 14 ++ List.range' 1222 11 ++ [1233, 1234] ++ [1235] ++
      [1236] ++ [1237] ++ [1238, 1239, 1240] ++ [1241] ++ List.range' 1242 17)
      (startTbl L g) 1259 (b0F L g ++ b0E L g) := by
  refine ((((((((bar0_A hpre hw).comp (bar0_B hpre hg hw) ?_).comp (bar0_C hpre hw hT) ?_).comp
    (bar0_M1 hpre hg hw) ?_).comp (bar0_D hpre hw) ?_).comp (bar0_M2 hpre hg hw) ?_).comp
    (bar0_E hpre) ?_).comp (bar0_S hpre) ?_).comp
    (if h3 : 3 < warpOf L g then bar0_F1 hpre hw h3 else bar0_F0 hpre hw h3) ?_
  all_goals exact keysOk_spec (by kernel_rfl)

theorem bar0_T (hT : ¬ clusterOf L g < totOf L) :
    Seg L g 1233 [1233] (b0B L g ++ startTbl L g) 3741 (b0B L g ++ startTbl L g) := by
  have hd : decide (totOf L ≤ clusterOf L g) = true := by simp; omega
  b0_regs
  seg_run [hd] []

theorem bar0_T1 (hpre : Pre P L mem0) (hw : warpOf L g < 8)
    (hT : ¬ clusterOf L g < totOf L) (h3 : 3 < warpOf L g) :
    Seg L g 3741 (List.range' 3741 5) (b0B L g ++ startTbl L g) 3746
      ((rStats3Bar, Prologue.sb L (240 + 8 * stOf L g)) :: (b0B L g ++ startTbl L g)) := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hd : decide (totOf L ≤ clusterOf L g) = true := by simp; omega
  have hs := setp_gt3 (w := warpOf L g) (by omega)
  b0_regs
  seg_run [hd, hs, h3, decide_true, decide_false] [stOf, h3]

theorem bar0_T0 (hpre : Pre P L mem0) (hw : warpOf L g < 8)
    (hT : ¬ clusterOf L g < totOf L) (h3 : ¬ 3 < warpOf L g) :
    Seg L g 3741 (List.range' 3741 5) (b0B L g ++ startTbl L g) 3746
      ((rStats3Bar, Prologue.sb L (240 + 8 * stOf L g)) :: (b0B L g ++ startTbl L g)) := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hd : decide (totOf L ≤ clusterOf L g) = true := by simp; omega
  have hs := setp_gt3 (w := warpOf L g) (by omega)
  b0_regs
  seg_run [hd, hs, h3, decide_true, decide_false] [stOf, h3]

theorem step_bar0 (hpre : Pre P L mem0) (hg : g < L.threads) (d : D) (hs : d.site = .bar0) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard2.instr_bar_4) Cert.Shard2.code_bar_4 rfl
    (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_async_next (by unfold Cert.Shard2.instr_bar_4; trivial) hf
  obtain ⟨rfl, rfl⟩ := hi.start (.inr rfl)
  have hw8 := hi.warp
  have hF : Holds t.regs (startTbl L g) := regsHold_iff.mp (atD_regs hat)
  by_cases hT : clusterOf L g < totOf L
  · have hT' : 0 < items L g := (items_pos_iff hpre).mpr hT
    refine .lands (d' := (⟨.statsW 0, 0, 0, w, m, l⟩ : D)) (by simp [next, hT'])
      (spath_table (by decide +kernel)) (lands_seg hat rfl rfl (bar0_seg hpre hg hw8 hT) hF ?_
        (by inv_tac hi))
    intro t' h1 h2 h3 h4 hG _
    refine ⟨h1, h2, h3, h4, regsHold_iff.mpr (holds_sub hG ?_), trivial⟩
    simp only [regTbl, baseTbl, totTbl, loopTbl, siteTbl, statsIdx, tileIdx, trips_eq hpre,
      Site.tile0, b0F, b0E, b0C, b0B, startTbl, ldAddrTbl_0, stAddrTbl_0, List.cons_append,
      List.nil_append]
    simp only [regs_start, regs_start2, regs_base, regs_loop, regs_site, regs_addr]
    sub_ok
  · have hT' : items L g = 0 := by have := (items_pos_iff (g := g) hpre).not.mpr hT; omega
    refine .lands (d' := (⟨.statsW 3, 0, 0, w, m, l⟩ : D)) (by simp [next, hT'])
      (spath_table (by decide +kernel)) (lands_seg hat rfl rfl
        (((bar0_A hpre hw8).comp (bar0_B hpre hg hw8) (keysOk_spec (by kernel_rfl))).comp
          ((bar0_T hT).comp
          (if h3 : 3 < warpOf L g then bar0_T1 hpre hw8 hT h3 else bar0_T0 hpre hw8 hT h3)
          (keysOk_spec (by kernel_rfl))) (keysOk_spec (by kernel_rfl))) hF ?_
        ⟨hw8, by simp [Site.inItem], fun _ => ⟨hT'.symm, rfl⟩, by simp, by simp [Site.tile0],
          by simp [Site.inTrip], by simp, hi.lBytes⟩)
    intro t' h1 h2 h3 h4 hG _
    refine ⟨h1, h2, h3, h4, regsHold_iff.mpr (holds_sub hG ?_), trivial⟩
    simp only [regTbl, baseTbl, statsIdx, b0B, startTbl, baseTbl, totTbl, List.cons_append,
      List.nil_append]
    simp only [regs_start, regs_base, regs_loop, regs_site]
    sub_ok

/-! ## Polls that only run integer instructions -/

theorem lands_wait {d d' : D} {t : TState} (hat : AtD L g d t) (hsub : d.site.sub = 0)
    {p : Nat} {b : Bool} {pc stop : Nat} {pcs : List Nat} {F G : List (Nat × Value)}
    (hpc : d.site.pc + 1 = pc) (hseg : Seg L g pc pcs ((p, .pred b) :: F) stop G)
    (hF : Holds t.regs F) (hp : p ∉ F.map Prod.fst)
    (hd' : ∀ t' : TState, t'.pc = stop → t'.sub = 0 → t'.acc = [] → t'.fault = none →
      Holds t'.regs G → (∀ r, r ∉ pathW pcs → r ≠ p → r ∉ F.map Prod.fst →
        t'.regs r = t.regs r) → AtD L g d' t') (hi : Inv L g d') :
    Lands (machine L g) (spath pcs) d' (PTX.next (setReg t p (.pred b))) := by
  obtain ⟨pc0, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hp0, hs, ha, hf, -⟩ := hat
  simp only at hp0 hs ha hf hF; subst hp0 hs ha hf
  have hF' : Holds (Function.update regs p (some (.pred b))) ((p, .pred b) :: F) :=
    ⟨by simp, holds_frame hF fun r hr => Function.update_of_ne (by rintro rfl; exact hp hr) _ _⟩
  obtain ⟨t', e, h1, h2, h3, h4, hG, fr⟩ := hseg _ cf hF'
  refine ⟨t', ?_, hd' t' h1 h2 h3 h4 hG fun r hr hrp hrF => ?_, hi⟩
  · rw [← e, hsub, ← hpc]; rfl
  · rw [fr r hr (by simp [hrp, hrF])]
    exact Function.update_of_ne hrp _ _

/-- Unfold a state's register table to numbers. -/
macro "tbl_regs" : tactic => `(tactic| (
  simp only [regTbl, baseTbl, totTbl, loopTbl, siteTbl, tripLdTbl, tripTbl, pTbl,
    ldAddrTbl_0, stAddrTbl_0, List.cons_append, List.nil_append, List.append_assoc, statsIdx,
    tileIdx, Site.tile0, Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false, ↓reduceIte,
    Bool.false_eq_true, reduceCtorEq]
  simp only [regs_base, regs_loop, regs_site, regs_addr, regs_wait]))

theorem statsW0_fail (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 1260 [1260, 1261] ((waitP (Site.pc (.statsW 0)), .pred false) ::
      regTbl L g ⟨.statsW 0, i, tt, w, m, l⟩) 1259 (regTbl L g ⟨.statsW 0, i, tt, w, m, l⟩) := by
  tbl_regs
  seg_run [] []

theorem statsW0_ok (hpre : Pre P L mem0) (hw : warpOf L g < 8) (i tt : Nat) (w : Nat → Value)
    (m l : Value) :
    Seg L g 1260 ([1260] ++ [1262]) ((waitP (Site.pc (.statsW 0)), .pred true) ::
      regTbl L g ⟨.statsW 0, i, tt, w, m, l⟩) 1263 (regTbl L g ⟨.sW false, i, tt, w, m, l⟩) := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  refine Seg.comp (mid := 1262) (G := (waitP (Site.pc (.statsW 0)), .pred true) ::
    regTbl L g ⟨.statsW 0, i, tt, w, m, l⟩) ?_ ?_ (keysOk_spec (by kernel_rfl))
  · tbl_regs
    seg_run [] []
  · tbl_regs
    seg_run [] [stOf]

theorem step_statsW0 (hpre : Pre P L mem0) (d : D) (hs : d.site = .statsW 0) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard2.instr_mbarWait_30) Cert.Shard2.code_mbarWait_30 rfl
    (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m', q, ok, acq, sc, rfl, rfl⟩ := Correction.fires_wait_cont hf
  have hF : Holds t.regs (regTbl L g ⟨.statsW 0, i, tt, w, m, l⟩) :=
    regsHold_iff.mp (atD_regs hat)
  have hp : waitP (Site.pc (.statsW 0)) ∉
      (regTbl L g ⟨.statsW 0, i, tt, w, m, l⟩).map Prod.fst := by
    tbl_regs; simp
  rw [show (5470 : Nat) = waitP (Site.pc (.statsW 0)) from regs_wait.1.symm]
  cases ok
  · refine .lands (d' := (⟨.statsW 0, i, tt, w, m, l⟩ : D)) (by simp [next])
      (spath_table (by decide +kernel))
      (lands_wait hat rfl rfl (statsW0_fail i tt w m l) hF hp ?_ hi)
    intro t' h1 h2 h3 h4 hG _
    exact ⟨h1, h2, h3, h4, regsHold_iff.mpr hG, trivial⟩
  · refine .lands (d' := (⟨.sW false, i, tt, w, m, l⟩ : D))
      (by simp [next, statsOk_0, afterStats]) (spath_table (by decide +kernel))
      (lands_wait hat rfl rfl (statsW0_ok hpre hi.warp i tt w m l) hF hp ?_ (by inv_tac hi))
    intro t' h1 h2 h3 h4 hG _
    exact ⟨h1, h2, h3, h4, regsHold_iff.mpr hG, trivial⟩

theorem sW0_fail (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 1264 [1264, 1265] ((waitP (Site.pc (.sW false)), .pred false) ::
      regTbl L g ⟨.sW false, i, tt, w, m, l⟩) 1263 (regTbl L g ⟨.sW false, i, tt, w, m, l⟩) := by
  tbl_regs
  seg_run [] []

theorem sW0_ok (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 1264 [1264] ((waitP (Site.pc (.sW false)), .pred true) ::
      regTbl L g ⟨.sW false, i, tt, w, m, l⟩) 1266 (regTbl L g ⟨.ld false 0, i, tt, w, m, l⟩) := by
  tbl_regs
  seg_run [] []

theorem step_sW0 (d : D) (hs : d.site = .sW false) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard2.instr_mbarWait_31) Cert.Shard2.code_mbarWait_31 rfl
    (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m', q, ok, acq, sc, rfl, rfl⟩ := Correction.fires_wait_cont hf
  have hF : Holds t.regs (regTbl L g ⟨.sW false, i, tt, w, m, l⟩) :=
    regsHold_iff.mp (atD_regs hat)
  have hp : waitP (Site.pc (.sW false)) ∉
      (regTbl L g ⟨.sW false, i, tt, w, m, l⟩).map Prod.fst := by
    tbl_regs; simp
  rw [show (5471 : Nat) = waitP (Site.pc (.sW false)) from by simp only [regs_wait]]
  cases ok
  · refine .lands (d' := (⟨.sW false, i, tt, w, m, l⟩ : D)) (by simp [next])
      (spath_table (by decide +kernel))
      (lands_wait hat rfl rfl (sW0_fail i tt w m l) hF hp ?_ hi)
    intro t' h1 h2 h3 h4 hG _
    exact ⟨h1, h2, h3, h4, regsHold_iff.mpr hG, trivial⟩
  · refine .lands (d' := (⟨.ld false 0, i, tt, w, m, l⟩ : D))
      (by simp [next]) (spath_table (by decide +kernel))
      (lands_wait hat rfl rfl (sW0_ok i tt w m l) hF hp ?_ (by inv_tac hi))
    intro t' h1 h2 h3 h4 hG _
    exact ⟨h1, h2, h3, h4, regsHold_iff.mpr hG, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem sW1_fail (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 2726 [2726, 2727] ((waitP (Site.pc (.sW true)), .pred false) ::
      regTbl L g ⟨.sW true, i, tt, w, m, l⟩) 2725 (regTbl L g ⟨.sW true, i, tt, w, m, l⟩) := by
  tbl_regs
  seg_run [] []

theorem sW1_ok (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 2726 [2726] ((waitP (Site.pc (.sW true)), .pred true) ::
      regTbl L g ⟨.sW true, i, tt, w, m, l⟩) 2728 (regTbl L g ⟨.ld true 0, i, tt, w, m, l⟩) := by
  tbl_regs
  seg_run [] []

theorem step_sW1 (d : D) (hs : d.site = .sW true) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard5.instr_mbarWait_33) Cert.Shard5.code_mbarWait_33 rfl
    (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m', q, ok, acq, sc, rfl, rfl⟩ := Correction.fires_wait_cont hf
  have hF : Holds t.regs (regTbl L g ⟨.sW true, i, tt, w, m, l⟩) :=
    regsHold_iff.mp (atD_regs hat)
  have hp : waitP (Site.pc (.sW true)) ∉
      (regTbl L g ⟨.sW true, i, tt, w, m, l⟩).map Prod.fst := by
    tbl_regs; simp
  rw [show (5569 : Nat) = waitP (Site.pc (.sW true)) from by simp only [regs_wait]]
  cases ok
  · refine .lands (d' := (⟨.sW true, i, tt, w, m, l⟩ : D)) (by simp [next])
      (spath_table (by decide +kernel))
      (lands_wait hat rfl rfl (sW1_fail i tt w m l) hF hp ?_ hi)
    intro t' h1 h2 h3 h4 hG _
    exact ⟨h1, h2, h3, h4, regsHold_iff.mpr hG, trivial⟩
  · refine .lands (d' := (⟨.ld true 0, i, tt, w, m, l⟩ : D))
      (by simp [next]) (spath_table (by decide +kernel))
      (lands_wait hat rfl rfl (sW1_ok i tt w m l) hF hp ?_ (by inv_tac hi))
    intro t' h1 h2 h3 h4 hG _
    exact ⟨h1, h2, h3, h4, regsHold_iff.mpr hG, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem statsW3_fail (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 3747 [3747, 3748] ((waitP (Site.pc (.statsW 3)), .pred false) ::
      regTbl L g ⟨.statsW 3, i, tt, w, m, l⟩) 3746 (regTbl L g ⟨.statsW 3, i, tt, w, m, l⟩) := by
  tbl_regs
  seg_run [] []

theorem statsW3_ok (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 3747 [3747] ((waitP (Site.pc (.statsW 3)), .pred true) ::
      regTbl L g ⟨.statsW 3, i, tt, w, m, l⟩) 3749 (regTbl L g ⟨.barEnd, i, tt, w, m, l⟩) := by
  tbl_regs
  seg_run [] []

theorem step_statsW3 (d : D) (hs : d.site = .statsW 3) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard7.instr_mbarWait_35) Cert.Shard7.code_mbarWait_35 rfl
    (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m', q, ok, acq, sc, rfl, rfl⟩ := Correction.fires_wait_cont hf
  have hF : Holds t.regs (regTbl L g ⟨.statsW 3, i, tt, w, m, l⟩) :=
    regsHold_iff.mp (atD_regs hat)
  have hp : waitP (Site.pc (.statsW 3)) ∉
      (regTbl L g ⟨.statsW 3, i, tt, w, m, l⟩).map Prod.fst := by
    tbl_regs; simp
  rw [show (5667 : Nat) = waitP (Site.pc (.statsW 3)) from by simp only [regs_wait]]
  cases ok
  · refine .lands (d' := (⟨.statsW 3, i, tt, w, m, l⟩ : D)) (by simp [next])
      (spath_table (by decide +kernel))
      (lands_wait hat rfl rfl (statsW3_fail i tt w m l) hF hp ?_ hi)
    intro t' h1 h2 h3 h4 hG _
    exact ⟨h1, h2, h3, h4, regsHold_iff.mpr hG, trivial⟩
  · refine .lands (d' := (⟨.barEnd, i, tt, w, m, l⟩ : D))
      (by simp [next, statsOk_3, afterStats]) (spath_table (by decide +kernel))
      (lands_wait hat rfl rfl (statsW3_ok i tt w m l) hF hp ?_ (⟨hi.warp, by simp [Site.inItem],
        fun _ => hi.tail (.inl rfl), by simp, by simp [Site.tile0],
        by simp [Site.inTrip], by simp, hi.lBytes⟩))
    intro t' h1 h2 h3 h4 hG _
    exact ⟨h1, h2, h3, h4, regsHold_iff.mpr (holds_sub hG (by tbl_regs; sub_ok)), trivial⟩

/-! ## The end of an item -/

theorem workW_eq' {g : Nat} (hpre : Pre P L mem0) :
    ∀ i, clusterOf L g + i * Work.G L < 2 ^ 32 →
      Work.workW L g i = BitVec.ofNat 64 (clusterOf L g + i * Work.G L)
  | 0, _ => by simp [Work.workW, Work.cid]
  | i + 1, h => by
    have he : (i + 1) * Work.G L = i * Work.G L + Work.G L := Nat.succ_mul i (Work.G L)
    have hG : Work.G L < 2 ^ 32 := by omega
    have hi : clusterOf L g + i * Work.G L < 2 ^ 32 := by omega
    rw [Work.workW, workW_eq' hpre i hi, Work.GW, Work.addW,
      Work.rd, PTX.V5.Arith.truncBits_ofNat_of_lt (by decide) hi,
      PTX.V5.Arith.truncBits_ofNat_of_lt (by decide) hG, Work.rd,
      PTX.V5.Arith.truncBits_ofNat_of_lt (by decide) hG, ← BitVec.ofNat_add, he,
      ← Nat.add_assoc]
    exact PTX.V5.Arith.truncBits_ofNat_of_lt (by decide) (by omega)

theorem gen2_par (L : Launch) {i tt : Nat} (ht : tt + 1 = trips L) (w : Nat → Value)
    (m l : Value) :
    statsIdx L ⟨.gen 2, i, tt, w, m, l⟩ % 2 =
      statsIdx L ⟨.statsW 0, i + 1, 0, w, m, l⟩ % 2 ∧
    tileIdx L ⟨.gen 2, i, tt, w, m, l⟩ % 2 =
      tileIdx L ⟨.statsW 0, i + 1, 0, w, m, l⟩ % 2 ∧
    statsIdx L ⟨.statsW 3, i + 1, 0, w, m, l⟩ =
      statsIdx L ⟨.statsW 0, i + 1, 0, w, m, l⟩ := by
  refine ⟨?_, ?_, rfl⟩
  · simp only [statsIdx, Nat.mul_succ]
    omega
  · simp only [tileIdx, Site.tile0, Nat.mul_succ]
    simp
    omega

theorem regTbl_gen2 (i tt : Nat) (w : Nat → Value) (m l : Value) :
    regTbl L g ⟨.gen 2, i, tt, w, m, l⟩ =
      baseTbl L g ++ totTbl L ++ loopTbl L g ⟨.gen 2, i, tt, w, m, l⟩ ++ [] := rfl

/-- The loop test after an item. -/
theorem gen2_br {a b tot : Nat} (ha : a + b < 2 ^ 31) (ht : tot < 2 ^ 31) :
    compare Cmp.lt ((DType.int IType.s 32).kind?.getD IType.b) (DType.int IType.s 32).width
      (truncBits (DType.int IType.s 32).width (truncBits 32 (truncBits 32 (BitVec.ofNat 64 a) +
        truncBits 32 (BitVec.ofNat 64 b))))
      (truncBits (DType.int IType.s 32).width (BitVec.ofNat 64 tot)) = decide (a + b < tot) := by
  sm_nf []

/-- The item register and the loop test after item `i` with a next item. -/
theorem gen2_A (hpre : Pre P L mem0) {i tt : Nat} (ht : tt + 1 = trips L)
    (hT : i + 1 < items L g) (w : Nat → Value) (m l : Value) :
    Seg L g 3738 [3738, 3739, 3740] (regTbl L g ⟨.gen 2, i, tt, w, m, l⟩) 1244
      (baseTbl L g ++ totTbl L ++ loopTbl L g ⟨.statsW 0, i + 1, 0, w, m, l⟩) := by
  obtain ⟨hp1, hp2, -⟩ := gen2_par (i := i) L ht w m l
  have h1 := (lt_items_iff (g := g) (i := i + 1) hpre).mp hT
  have hit := items_lt hpre
  have hcl : P.items + P.clusters ≤ 2 ^ 31 := hpre.scheduleRange
  have htot := totOf_eq' hpre
  have hG := G_eq hpre
  rw [Nat.add_mul, Nat.one_mul] at h1
  have hw0 := workW_eq' (g := g) hpre i (by omega)
  have hw1 := workW_eq' (g := g) hpre (i + 1) (by rw [Nat.add_mul, Nat.one_mul]; omega)
  have hGW : Work.GW L = BitVec.ofNat 64 (Work.G L) :=
    PTX.V5.Arith.truncBits_ofNat_of_lt (by decide) (by omega)
  have hbr := gen2_br (a := clusterOf L g + i * Work.G L) (b := Work.G L) (tot := totOf L)
    (by omega) (by omega)
  have hd : decide (clusterOf L g + i * Work.G L + Work.G L < totOf L) = true := by
    simp only [decide_eq_true_eq]; omega
  rw [regTbl_gen2]
  simp only [loopTbl, hp1, hp2, hw0, hw1, hGW]
  tbl_regs'
  seg_run [hbr, hd] [Nat.add_mul, Nat.one_mul]

theorem gen2_B1 (hpre : Pre P L mem0) (hw : warpOf L g < 8) (h3 : 3 < warpOf L g) (i : Nat)
    (w : Nat → Value) (m l : Value) :
    Seg L g 1244 (List.range' 1244 15)
      (baseTbl L g ++ totTbl L ++ loopTbl L g ⟨.statsW 0, i, 0, w, m, l⟩) 1259
      (regTbl L g ⟨.statsW 0, i, 0, w, m, l⟩) := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hb := hpre.block
  have hs := setp_gt3 (w := warpOf L g) (by omega)
  have hwo : warpOf L g = g % 512 / 32 := by simp [warpOf, hb]
  tbl_regs'
  seg_run [Launch.oneDim_tidOf hpre.oneDimLaunch.1, hpre.oneDimLaunch.1.1, Dim3.get, hs, h3,
    decide_true, decide_false] [stOf, kOf, tmem, h3, hb, ← hwo]

theorem gen2_B0 (hpre : Pre P L mem0) (hw : warpOf L g < 8) (h3 : ¬ 3 < warpOf L g) (i : Nat)
    (w : Nat → Value) (m l : Value) :
    Seg L g 1244 (List.range' 1244 15)
      (baseTbl L g ++ totTbl L ++ loopTbl L g ⟨.statsW 0, i, 0, w, m, l⟩) 1259
      (regTbl L g ⟨.statsW 0, i, 0, w, m, l⟩) := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hb := hpre.block
  have hs := setp_gt3 (w := warpOf L g) (by omega)
  have hwo : warpOf L g = g % 512 / 32 := by simp [warpOf, hb]
  tbl_regs'
  seg_run [Launch.oneDim_tidOf hpre.oneDimLaunch.1, hpre.oneDimLaunch.1.1, Dim3.get, hs, h3,
    decide_true, decide_false] [stOf, kOf, tmem, h3, hb, ← hwo]

theorem gen2_B (hpre : Pre P L mem0) (hw : warpOf L g < 8) (i : Nat) (w : Nat → Value)
    (m l : Value) :
    Seg L g 1244 (List.range' 1244 15)
      (baseTbl L g ++ totTbl L ++ loopTbl L g ⟨.statsW 0, i, 0, w, m, l⟩) 1259
      (regTbl L g ⟨.statsW 0, i, 0, w, m, l⟩) :=
  if h3 : 3 < warpOf L g then gen2_B1 hpre hw h3 i w m l else gen2_B0 hpre hw h3 i w m l

/-- The item register and the loop test after the last item. -/
theorem gen2_C (hpre : Pre P L mem0) {i tt : Nat} (ht : tt + 1 = trips L)
    (hi : i < items L g) (hT : ¬ i + 1 < items L g) (w : Nat → Value) (m l : Value) :
    Seg L g 3738 [3738, 3739, 3740] (regTbl L g ⟨.gen 2, i, tt, w, m, l⟩) 3741
      (baseTbl L g ++ [(rStatsPar, b32 (statsIdx L ⟨.statsW 3, i + 1, 0, w, m, l⟩ % 2))]) := by
  obtain ⟨hp1, -, hp3⟩ := gen2_par (i := i) L ht w m l
  have h0 := (lt_items_iff (g := g) (i := i) hpre).mp hi
  have h1 := mt (lt_items_iff (g := g) (i := i + 1) hpre).mpr hT
  have hit := items_lt hpre
  have hcl : P.items + P.clusters ≤ 2 ^ 31 := hpre.scheduleRange
  have htot := totOf_eq' hpre
  have hG := G_eq hpre
  rw [Nat.add_mul, Nat.one_mul] at h1
  have hw0 := workW_eq' (g := g) hpre i (by omega)
  have hGW : Work.GW L = BitVec.ofNat 64 (Work.G L) :=
    PTX.V5.Arith.truncBits_ofNat_of_lt (by decide) (by omega)
  have hbr := gen2_br (a := clusterOf L g + i * Work.G L) (b := Work.G L) (tot := totOf L)
    (by omega) (by omega)
  have hd : decide (clusterOf L g + i * Work.G L + Work.G L < totOf L) = false := by
    simp only [decide_eq_false_iff_not]; omega
  rw [regTbl_gen2]
  simp only [loopTbl, hp1, hp3, hw0, hGW]
  tbl_regs'
  seg_run [hbr, hd] [Nat.add_mul, Nat.one_mul]
theorem gen2_D (hpre : Pre P L mem0) (hw : warpOf L g < 8) (i : Nat) (w : Nat → Value)
    (m l : Value) :
    Seg L g 3741 (List.range' 3741 5)
      (baseTbl L g ++ [(rStatsPar, b32 (statsIdx L ⟨.statsW 3, i, 0, w, m, l⟩ % 2))]) 3746
      (regTbl L g ⟨.statsW 3, i, 0, w, m, l⟩) := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hs := setp_gt3 (w := warpOf L g) (by omega)
  tbl_regs'
  by_cases h3 : 3 < warpOf L g
  · seg_run [hs, h3, decide_true, decide_false] [stOf, h3]
  · seg_run [hs, h3, decide_true, decide_false] [stOf, h3]

theorem step_gen2 (hpre : Pre P L mem0) (d : D) (hs : d.site = .gen 2) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard7.instr_bar_9) Cert.Shard7.code_bar_9 rfl
    (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  have hw8 := hi.warp
  have h16 : kOf L g + 3 + 4 * stOf L g < 16 := by simp only [kOf, stOf]; omega
  have hr := regv hat rNamed (b32 (kOf L g + 3 + 4 * stOf L g))
  obtain ⟨-, hu⟩ := site_bar_arrive Cert.Shard7.code_bar_9 Cert.Shard7.code_bar_9
    (ev_readBits_word hr (by omega)) (by simp only [BitVec.toNat_ofNat]; omega)
    (readBits_imm (by decide)) (by decide) (by decide) hf
  obtain rfl := Option.some.inj hu
  have ht : tt + 1 = trips L := hi.last (.inr rfl)
  have hii : i < items L g := hi.item rfl
  have hF := regsHold_iff.mp (atD_regs hat)
  by_cases hT : i + 1 < items L g
  · refine .lands (d' := (⟨.statsW 0, i + 1, 0, w, m, l⟩ : D)) (by simp [next, nextItem, hT])
      (spath_table (by decide +kernel))
      (lands_seg hat rfl rfl ((gen2_A hpre ht hT w m l).comp (gen2_B hpre hw8 (i + 1) w m l)
        (keysOk_spec (by kernel_rfl))) hF ?_
        ⟨hw8, fun _ => hT, by simp, by simp, fun _ => rfl, by simp [Site.inTrip], by simp,
          hi.lBytes⟩)
    intro t' h1 h2 h3 h4 hG _
    exact ⟨h1, h2, h3, h4, regsHold_iff.mpr hG, trivial⟩
  · refine .lands (d' := (⟨.statsW 3, i + 1, 0, w, m, l⟩ : D)) (by simp [next, nextItem, hT])
      (spath_table (by decide +kernel))
      (lands_seg hat rfl rfl ((gen2_C hpre ht hii hT w m l).comp (gen2_D hpre hw8 (i + 1) w m l)
        (keysOk_spec (by kernel_rfl))) hF ?_
        ⟨hw8, by simp [Site.inItem], fun _ => ⟨by simp only; omega, rfl⟩, by simp,
          by simp [Site.tile0],
          by simp [Site.inTrip], by simp, hi.lBytes⟩)
    intro t' h1 h2 h3 h4 hG _
    exact ⟨h1, h2, h3, h4, regsHold_iff.mpr hG, trivial⟩

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5Arith
import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5
import Lemmas.V5.SiteStep.Sync
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard3
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard4
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard5
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard6
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Lemmas.V5.Cert.ShardLookup
import Tactics.PccClose
import Tactics.KernelRfl

public section

/-! # The softmax warps' remaining steps and the role's obligations (V5)

The steps of the softmax site machine not proved in `SoftmaxV5` / `SoftmaxV5Arith`: the named
barriers before the exponentials (`gen 0`, `gen 1`), the statistics polls ending a tile
(`statsW 1`, `statsW 2`: the row sum, the loop test, the move of the new maximum) and the last
loads' implicit waits (`ldW _ 3`: the row maximum, for a loop tile the lazy rescale); then the
role's obligations: every state steps (`steps`) and the prologue's hand-off is a state of the
role's start (`entry`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step Arith

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-! ## Register names

The scalar registers the integer pieces below hold, named after the instructions that read or
write them (`SoftmaxDef`: `rStatsPar`, `rTilePar`, ...; checked by `nregs_eq`). -/

/-- The parities of the statistics and score polls, `n - 1`, the trip, the warp index. -/
private abbrev nStatsPar : Nat := 3934
private abbrev nTilePar : Nat := 3935
private abbrev nTripsM1 : Nat := 404
private abbrev nTrip : Nat := 3931
private abbrev nWarp : Nat := 336
/-- The stage's row base, the thread index, the sequence length. -/
private abbrev nRow0 : Nat := 2053
private abbrev nTid : Nat := 2054
private abbrev nSk : Nat := 665
/-- A loop trip's Tensor Memory addresses (loads `0 … 3`, stores `1`, `3`). -/
private abbrev nLd0 : Nat := 2057
private abbrev nLd1 : Nat := 2059
private abbrev nLd2 : Nat := 2060
private abbrev nLd3 : Nat := 2058
private abbrev nSt1 : Nat := 2062
private abbrev nSt3 : Nat := 2061
/-- The tests `n ≤ 1` (after the first tile) and `t + 2 < n` (after a loop tile). -/
private abbrev nNoLoop : Nat := 278
private abbrev nLoopT : Nat := 286

private theorem nregs_eq : rStatsPar = nStatsPar ∧ rTilePar = nTilePar ∧
    rTripsM1 = nTripsM1 ∧ rTrip = nTrip ∧ rWarp = nWarp ∧ rRow0 = nRow0 ∧ rTid = nTid ∧
    rSk = nSk ∧ rLdAddr true 0 = nLd0 ∧ rLdAddr true 1 = nLd1 ∧ rLdAddr true 2 = nLd2 ∧
    rLdAddr true 3 = nLd3 ∧ rStAddr true 1 = nSt1 ∧ rStAddr true 3 = nSt3 ∧
    rNoLoop = nNoLoop ∧ dstAt (Site.pc .lSt - 10) = nLoopT := by
  decide +kernel

private theorem sub_app {α : Type} {A B C D D' : List α} (h : ∀ x ∈ D', x ∈ D) :
    ∀ x ∈ A ++ B ++ C ++ D', x ∈ A ++ B ++ C ++ D := by
  intro x hx
  rw [List.mem_append] at hx ⊢
  rcases hx with h1 | h1
  · exact .inl h1
  · exact .inr (h x h1)

private theorem regTbl_gen0 (i tt : Nat) (w : Nat → Value) (m l : Value) :
    regTbl L g ⟨.gen 0, i, tt, w, m, l⟩ = baseTbl L g ++ totTbl L ++
      loopTbl L g ⟨.gen 0, i, tt, w, m, l⟩ ++ ([(rMax, m), (rMSel, mSel m)] ++
        stAddrTbl L g false 0) := rfl

private theorem regTbl_pst0 (i tt : Nat) (w : Nat → Value) (m l : Value) :
    regTbl L g ⟨.pst false 0, i, tt, w, m, l⟩ = baseTbl L g ++ totTbl L ++
      loopTbl L g ⟨.pst false 0, i, tt, w, m, l⟩ ++ ([(rMax, m)] ++
        stAddrTbl L g false 0) := rfl

private theorem loopTbl_pst0 (i tt : Nat) (w : Nat → Value) (m l : Value) :
    loopTbl L g ⟨.pst false 0, i, tt, w, m, l⟩ = loopTbl L g ⟨.gen 0, i, tt, w, m, l⟩ := by
  simp [loopTbl, tileIdx, statsIdx, Site.tile0]

/-- **The first tile's named barrier**: `bar.arrive`, then the exponentials to the first
probability store when they accept their arguments (`ExpOk0`); otherwise the thread is dead. -/
private theorem step_gen0 (d : D) (hs : d.site = .gen 0) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_postR (ins := Cert.Shard3.instr_bar_5) Cert.Shard3.code_bar_5 rfl rfl ?_
  intro t e u hat hi hf
  have hw8 := hi.warp
  have h16 : kOf L g + 3 + 4 * stOf L g < 16 := by simp only [kOf, stOf]; omega
  have hr := regv hat rNamed (b32 (kOf L g + 3 + 4 * stOf L g))
  obtain ⟨-, hu⟩ := site_bar_arrive Cert.Shard3.code_bar_5 Cert.Shard3.code_bar_5
    (ev_readBits_word hr (by omega)) (by simp only [BitVec.toNat_ofNat]; omega)
    (readBits_imm (by decide)) (by decide) (by decide) hf
  obtain rfl := Option.some.inj hu
  let d0 : D := ⟨.gen 0, i, tt, w, m, l⟩
  obtain ⟨hpc', hprob, hst, hcvt⟩ := exp0_end
  obtain ⟨hc1, hc2, hc3⟩ := cvt_sub hcvt
  obtain ⟨hhalf, hv1, hv2, hv3⟩ := exp0_in (L := L) (g := g) d0
  obtain ⟨hcv1, hcv2, hcv3⟩ := exp0_cvt (L := L) (g := g) d0
  have hfam := atD_fam hat
  simp only [FamRegs] at hfam
  refine postR_of_stepsTo (d' := ⟨.pst false 0, i, tt, w, m, l⟩)
    (pspec.chain_steps exp0Pieces 1863 exp0Dom (valueOf L g d0) (exp0_ok _))
    (by simp [PTX.next, atD_pc hat]; rfl) (by simpa [PTX.next, Site.sub] using atD_sub hat)
    (by simpa [PTX.next] using atD_acc hat) (by simpa [PTX.next] using atD_fault hat) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [exp0Dom, List.cons_append, List.nil_append, List.mem_cons] at hr
    simp only [PTX.next]
    rcases hr with rfl | rfl | rfl | hr
    · rw [hv1]; exact regv hat 3901 (scaleV L)
    · rw [hv2]; exact regv hat 1682 (mSel m)
    · rw [hv3]; exact regv hat 4109 (joinValue (scaleV L) (scaleV L))
    · exact fam_dom regs_fam.1 hhalf (fun j hj => hfam ⟨j, hj⟩) r hr
  · simp only [next]
    exact @if_congr _ _ _ (Classical.propDecidable _) (Classical.propDecidable _) _ _ _ _
      (expOk0_iff.trans (pspec_chainCond _ _).symm) rfl rfl
  · intro t' h1 h2 h3 h4 hfr hdom _
    rw [pspec_chainV] at hdom
    refine ⟨by rw [h1, hpc'], h2, h3, h4, ?_, ?_, ?_, ?_⟩
    · refine regsHold_frame (atD_regs hat) ?_ (keys_frame ?_ fun r hr => hfr r hr)
      · rw [regTbl_pst0, regTbl_gen0, loopTbl_pst0]
        exact sub_app fun x hx => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
          tauto
      · ar_keys [regTbl_pst0, pTbl, loopTbl]
    · exact fun j => fam_out regs_fam.2.1 (exp0_probs d0) hprob hdom j.val j.isLt
    · exact fun k => fam_out ((regs_fam.2.2.2.1 false 0)) (exp0_st d0) hst hdom k.val k.isLt
    · intro c hc k
      rcases fin4_cases c with rfl | rfl | rfl | rfl
      · exact absurd hc (by decide)
      · exact fam_out (regs_fam.2.2.2.2 false 1 (by decide)) hcv1 hc1 hdom k.val k.isLt
      · exact fam_out (regs_fam.2.2.2.2 false 2 (by decide)) hcv2 hc2 hdom k.val k.isLt
      · exact fam_out (regs_fam.2.2.2.2 false 3 (by decide)) hcv3 hc3 hdom k.val k.isLt
  · intro _
    exact inv_site hi rfl rfl rfl rfl rfl rfl (by simp) (by simp) (by simp)

private theorem packs_fst (lp : Bool) (c : Fin 4) :
    (List.range 16).map (rPack lp c) = (ldPacks lp c.val).map Prod.fst := by
  rw [← (regs_ld lp c).2, List.map_map]
  rfl

private theorem regTbl_gen1 (i tt : Nat) (w : Nat → Value) (m l : Value) :
    regTbl L g ⟨.gen 1, i, tt, w, m, l⟩ = baseTbl L g ++ totTbl L ++
      loopTbl L g ⟨.gen 1, i, tt, w, m, l⟩ ++ ([(rScaleT, scaleV L)] ++
        tripTbl L ⟨.gen 1, i, tt, w, m, l⟩ ++ [(rMExp, mExpV L ⟨.gen 1, i, tt, w, m, l⟩)] ++
        stAddrTbl L g true 0) := rfl

private theorem regTbl_pst1 (i tt : Nat) (w : Nat → Value) (m l : Value) :
    regTbl L g ⟨.pst true 0, i, tt, w, m, l⟩ = baseTbl L g ++ totTbl L ++
      loopTbl L g ⟨.pst true 0, i, tt, w, m, l⟩ ++ (tripTbl L ⟨.gen 1, i, tt, w, m, l⟩ ++
        stAddrTbl L g true 0) := rfl

private theorem loopTbl_pst1 (i tt : Nat) (w : Nat → Value) (m l : Value) :
    loopTbl L g ⟨.pst true 0, i, tt, w, m, l⟩ = loopTbl L g ⟨.gen 1, i, tt, w, m, l⟩ := by
  simp [loopTbl, tileIdx, statsIdx, Site.tile0]

/-- **A loop tile's named barrier**: `bar.arrive`, then the exponentials to the first
probability store when they accept their arguments (`ExpOk1`); otherwise the thread is dead. -/
private theorem step_gen1 (d : D) (hs : d.site = .gen 1) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_postR (ins := Cert.Shard5.instr_bar_7) Cert.Shard5.code_bar_7 rfl rfl ?_
  intro t e u hat hi hf
  have hw8 := hi.warp
  have h16 : kOf L g + 3 + 4 * stOf L g < 16 := by simp only [kOf, stOf]; omega
  have hr := regv hat rNamed (b32 (kOf L g + 3 + 4 * stOf L g))
  obtain ⟨-, hu⟩ := site_bar_arrive Cert.Shard5.code_bar_7 Cert.Shard5.code_bar_7
    (ev_readBits_word hr (by omega)) (by simp only [BitVec.toNat_ofNat]; omega)
    (readBits_imm (by decide)) (by decide) (by decide) hf
  obtain rfl := Option.some.inj hu
  let d0 : D := ⟨.gen 1, i, tt, w, m, l⟩
  obtain ⟨hpc', hprob, hst, hcvt⟩ := exp1_end
  obtain ⟨hc1, hc2, hc3⟩ := cvt_sub hcvt
  obtain ⟨hp0, hp1, hp2, hp3, hv1, hv2⟩ := exp1_in (L := L) (g := g) d0
  obtain ⟨hcv1, hcv2, hcv3⟩ := exp1_cvt (L := L) (g := g) d0
  have hfam := atD_fam hat
  simp only [FamRegs] at hfam
  refine postR_of_stepsTo (d' := ⟨.pst true 0, i, tt, w, m, l⟩)
    (pspec.chain_steps exp1Pieces 2941 exp1Dom (valueOf L g d0) (exp1_ok _))
    (by simp [PTX.next, atD_pc hat]; rfl) (by simpa [PTX.next, Site.sub] using atD_sub hat)
    (by simpa [PTX.next] using atD_acc hat) (by simpa [PTX.next] using atD_fault hat) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [exp1Dom, List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at hr
    simp only [PTX.next]
    rcases hr with rfl | rfl | (((hr | hr) | hr) | hr)
    · rw [hv1]; exact regv hat 3902 (scaleV L)
    · rw [hv2]; exact regv hat 2391 (mExpV L ⟨.gen 1, i, tt, w, m, l⟩)
    · exact fam_dom (packs_fst true 0) hp0 (fun j hj => hfam 0 (by decide) ⟨j, hj⟩) r hr
    · exact fam_dom (packs_fst true 1) hp1 (fun j hj => hfam 1 (by decide) ⟨j, hj⟩) r hr
    · exact fam_dom (packs_fst true 2) hp2 (fun j hj => hfam 2 (by decide) ⟨j, hj⟩) r hr
    · exact fam_dom (packs_fst true 3) hp3 (fun j hj => hfam 3 (by decide) ⟨j, hj⟩) r hr
  · simp only [next]
    exact @if_congr _ _ _ (Classical.propDecidable _) (Classical.propDecidable _) _ _ _ _
      (expOk1_iff.trans (pspec_chainCond _ _).symm) rfl rfl
  · intro t' h1 h2 h3 h4 hfr hdom _
    rw [pspec_chainV] at hdom
    refine ⟨by rw [h1, hpc'], h2, h3, h4, ?_, ?_, ?_, ?_⟩
    · refine regsHold_frame (atD_regs hat) ?_ (keys_frame ?_ fun r hr => hfr r hr)
      · rw [regTbl_pst1, regTbl_gen1, loopTbl_pst1]
        exact sub_app fun x hx => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
          tauto
      · ar_keys [regTbl_pst1, tripTbl, loopTbl]
    · exact fun j => fam_out regs_fam.2.2.1 (exp1_probs d0) hprob hdom j.val j.isLt
    · exact fun k => fam_out ((regs_fam.2.2.2.1 true 0)) (exp1_st d0) hst hdom k.val k.isLt
    · intro c hc k
      rcases fin4_cases c with rfl | rfl | rfl | rfl
      · exact absurd hc (by decide)
      · exact fam_out (regs_fam.2.2.2.2 true 1 (by decide)) hcv1 hc1 hdom k.val k.isLt
      · exact fam_out (regs_fam.2.2.2.2 true 2 (by decide)) hcv2 hc2 hdom k.val k.isLt
      · exact fam_out (regs_fam.2.2.2.2 true 3 (by decide)) hcv3 hc3 hdom k.val k.isLt
  · intro _
    exact inv_site hi rfl rfl rfl rfl rfl rfl (by simp) (by simp) (by simp)

private theorem runCheck_spec {pc : Nat} {dom : List Nat} {items : List OItem}
    (h : runCheck pc dom items = true) :
    oReadsB dom items = true ∧ oLocalB items = true ∧ items.all noReq = true ∧
      (List.range items.length).all (fun k => !Correction.segPcs.contains (pc + k)) = true := by
  simp only [runCheck, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private theorem regsHold_of {t t' : TState} {l l0 G : List (Nat × Value)} {W dom : List Nat}
    {V : Nat → Value} (h0 : RegsHold t l0) (hG : Holds t'.regs G)
    (hfr : ∀ r, r ∉ W → t'.regs r = t.regs r) (hD : ∀ r ∈ dom, t'.regs r = some (V r))
    (hl : ∀ x ∈ l, x ∈ G ∨ (x.1 ∈ dom ∧ V x.1 = x.2) ∨ (x.1 ∉ W ∧ x ∈ l0)) :
    RegsHold t' l := by
  refine regsHold_iff'.mpr fun x hx => ?_
  rcases hl x hx with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact holds_mem hG h
  · rw [hD _ h1, h2]
  · rw [hfr _ h1]; exact regsHold_iff'.mp h0 x h2

private theorem trips_pos (hpre : Pre P L mem0) : 1 ≤ trips L := by
  have := hpre.skDiv128
  have := hpre.skPos
  have := skOf_eq hpre
  rw [trips_eq hpre]
  omega

private theorem regTbl_sw1 (i tt : Nat) (w : Nat → Value) (m l : Value) :
    regTbl L g ⟨.statsW 1, i, tt, w, m, l⟩ = baseTbl L g ++ totTbl L ++
      loopTbl L g ⟨.statsW 1, i, tt, w, m, l⟩ ++
        [(rNoLoop, .pred (decide (trips L ≤ 1))),
          (rStats1Bar, Prologue.sb L (240 + 8 * stOf L g)),
          (rStats1Par, b32 ((statsIdx L ⟨.statsW 1, i, tt, w, m, l⟩ + 1) % 2)),
          (rMax, m)] := rfl

private theorem regTbl_lSt (i tt : Nat) (w : Nat → Value) (m l : Value) :
    regTbl L g ⟨.lSt, i, tt, w, m, l⟩ = baseTbl L g ++ totTbl L ++
      loopTbl L g ⟨.lSt, i, tt, w, m, l⟩ ++
        [(rLAddr, Prologue.sb L (4 * tidOf L g)), (rSum, l)] := rfl

private theorem regTbl_sWt (i tt : Nat) (w : Nat → Value) (m l : Value) :
    regTbl L g ⟨.sW true, i, tt, w, m, l⟩ = baseTbl L g ++ totTbl L ++
      loopTbl L g ⟨.sW true, i, tt, w, m, l⟩ ++
        ([(rScore1Bar, Prologue.sb L (128 + 8 * stOf L g))] ++
          tripLdTbl L g ⟨.sW true, i, tt, w, m, l⟩ ++ ldAddrTbl L g true 0 ++
          stAddrTbl L g true 0) := rfl

/-- Close the entries of a successor's table: from the last piece's registers, the stretch's
values, or the state's table by the frame. -/
local macro "reg_cases" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [$ts,*, baseTbl, totTbl, loopTbl, tripLdTbl, ldAddrTbl_0, stAddrTbl_0,
    List.cons_append, List.nil_append, List.append_assoc, List.forall_mem_cons,
    List.forall_mem_nil, and_true, regs_base, regs_loop, regs_site, regs_addr]
  repeat' apply And.intro
  all_goals first
    | exact fun _ h => absurd h List.not_mem_nil
    | (refine Or.inl ?_; simp; done)
    | (right; left; constructor! <;> simp <;> done)
    | (refine Or.inr (Or.inr ⟨?_, ?_⟩)
       · decide +kernel
       · simp [$ts,*, baseTbl, totTbl, loopTbl, tripLdTbl, regs_base, regs_loop, regs_site,
          regs_addr, statsIdx, tileIdx, Site.tile0])))

/-- The table of the row sum's store after the first tile, from the frame. -/
private theorem sw1_lst_regs {t t3 : TState} {i : Nat} {w : Nat → Value} {m l lv : Value}
    (h0 : RegsHold t (regTbl L g ⟨.statsW 1, i, 0, w, m, l⟩))
    (hG : Holds t3.regs ([(2699, Prologue.sb L (4 * tidOf L g)), (nWarp, b32 (warpOf L g)),
        (337, Prologue.sb L 0)] ++ [(nTilePar, b32 (tileIdx L ⟨.lSt, i, 0, w, m, lv⟩ % 2))]))
    (hfr : ∀ r, r ∉ [5568] ++ oWrites sum0Items ++
      [3935, 287, 2694, 2695, 2696, 2697, 2698, 2699] ++ [3935, 278, 336, 337] →
      t3.regs r = t.regs r) (h3933 : t3.regs 3933 = some lv) :
    RegsHold t3 (regTbl L g ⟨.lSt, i, 0, w, m, lv⟩) :=
  regsHold_of (dom := [3933]) (V := fun _ => lv) h0 hG hfr
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact h3933)
    (by reg_cases [regTbl_lSt, regTbl_sw1])

/-- The table of the first loop trip's score poll, from the frame. -/
private theorem sw1_loop_regs {t t3 : TState} {i : Nat} {w : Nat → Value} {m l lv : Value}
    (h0 : RegsHold t (regTbl L g ⟨.statsW 1, i, 0, w, m, l⟩))
    (hG : Holds t3.regs ([(1980, Prologue.sb L (128 + 8 * stOf L g)),
        (nRow0, b32 (128 * stOf L g)),
        (nTid, b32 (tidOf L g)), (nLd0, b32 (tmem L g 0)), (nLd3, b32 (tmem L g 96)),
        (nLd1, b32 (tmem L g 32)), (nLd2, b32 (tmem L g 64)), (nSt3, b32 (tmem L g 112)),
        (nSt1, b32 (tmem L g 80)), (nWarp, b32 (warpOf L g)), (337, Prologue.sb L 0)] ++
        [(nTilePar, b32 (tileIdx L ⟨.sW true, i, 0, w, m, lv⟩ % 2)), (nTrip, b32 0),
          (3902, scaleV L)]))
    (hfr : ∀ r, r ∉ [5568] ++ oWrites sum0Items ++
      [3935, 3931, 3902, 280, 2053, 2054, 2055, 2056, 2057, 2058, 2059, 2060, 2061, 2062,
        332, 2063, 2064, 1980] ++ [3935, 278, 336, 337] → t3.regs r = t.regs r)
    (h3933 : t3.regs 3933 = some lv) :
    RegsHold t3 (regTbl L g ⟨.sW true, i, 0, w, m, lv⟩) :=
  regsHold_of (dom := [3933]) (V := fun _ => lv) h0 hG hfr
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact h3933)
    (by reg_cases [regTbl_sWt, regTbl_sw1])

/-- After the first tile's row sum: the parity, the branch on `n ≤ 1`, the store of the row sum
or the first loop trip's score poll. -/
private theorem sw1_tail (hpre : Pre P L mem0) {i : Nat} {w : Nat → Value} {m l lv : Value}
    {t t2 : TState} (hat : AtD L g ⟨.statsW 1, i, 0, w, m, l⟩ t)
    (hi : Inv L g ⟨.statsW 1, i, 0, w, m, l⟩)
    (h2pc : t2.pc = 2706) (h2sub : t2.sub = 0) (h2acc : t2.acc = []) (h2f : t2.fault = none)
    (ht2 : ∀ r, r ∉ oWrites sum0Items → r ≠ 5568 → t2.regs r = t.regs r)
    (hl : t2.regs 3933 = some lv) :
    ∃ n t3, run kernel asms L g n t2 = some t3 ∧
      AtD L g (if trips L ≤ 1 then ⟨.lSt, i, 0, w, m, lv⟩ else ⟨.sW true, i, 0, w, m, lv⟩)
        t3 := by
  have hw8 := hi.warp
  obtain ⟨-, -, -, -, hpL, hpLp, -, -, -, -, -, -, -⟩ := paths_ok
  obtain ⟨hwL, hwLp, -, -, -⟩ := apathW_vals
  have hF2 : Holds t2.regs ([(nTilePar, b32 (tileIdx L ⟨.statsW 1, i, 0, w, m, l⟩ % 2)),
      (nNoLoop, .pred (decide (trips L ≤ 1)))] ++
      [(nWarp, b32 (warpOf L g)), (337, Prologue.sb L 0)]) := by
    simp only [Holds, List.cons_append, List.nil_append]
    refine ⟨?_, ?_, ?_, ?_, trivial⟩
    · rw [ht2 _ (by decide +kernel) (by decide)]
      exact regv hat 3935 (b32 (tileIdx L ⟨.statsW 1, i, 0, w, m, l⟩ % 2))
    · rw [ht2 _ (by decide +kernel) (by decide)]
      exact regv hat 278 (.pred (decide (trips L ≤ 1)))
    · rw [ht2 _ (by decide +kernel) (by decide)]; exact regv hat 336 (b32 (warpOf L g))
    · rw [ht2 _ (by decide +kernel) (by decide)]; exact regv hat 337 (Prologue.sb L 0)
  by_cases hT : trips L ≤ 1
  · obtain ⟨t3, hr3, h3pc, h3sub, h3acc, h3f, hG3, hfr3⟩ :=
      aseg_steps (sw1_lst hpre hw8 hT _) hpL h2pc h2sub h2acc h2f hF2
    have htile : tileIdx L ⟨.statsW 1, i, 0, w, m, l⟩ + 1 =
        tileIdx L ⟨.lSt, i, 0, w, m, lv⟩ := by
      simp [tileIdx, Site.tile0]
    rw [htile] at hG3
    refine ⟨_, t3, hr3, ?_⟩
    simp only [hT, ↓reduceIte]
    refine ⟨h3pc, h3sub, h3acc, h3f, sw1_lst_regs (atD_regs hat) hG3 ?_ ?_, trivial⟩
    · intro r hr
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [hfr3 r (by rw [hwL]; simp; omega) (by simp; omega), ht2 r (by tauto) (by tauto)]
    · rw [hfr3 3933 (by rw [hwL]; decide) (by simp)]; exact hl
  · obtain ⟨t3, hr3, h3pc, h3sub, h3acc, h3f, hG3, hfr3⟩ :=
      aseg_steps (sw1_loop hpre hw8 hT _) hpLp h2pc h2sub h2acc h2f hF2
    have htile : tileIdx L ⟨.statsW 1, i, 0, w, m, l⟩ + 1 =
        tileIdx L ⟨.sW true, i, 0, w, m, lv⟩ := by
      simp [tileIdx, Site.tile0]
    rw [htile] at hG3
    refine ⟨_, t3, hr3, ?_⟩
    simp only [hT, ↓reduceIte]
    refine ⟨h3pc, h3sub, h3acc, h3f, sw1_loop_regs (atD_regs hat) hG3 ?_ ?_, trivial⟩
    · intro r hr
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [hfr3 r (by rw [hwLp]; simp; omega) (by simp; omega), ht2 r (by tauto) (by tauto)]
    · rw [hfr3 3933 (by rw [hwLp]; decide) (by simp)]; exact hl

/-- **The second statistics poll of an item**: a failed poll polls again; a successful one runs
the first tile's row sum (`SumOk0`), then the store of the row sum (`n ≤ 1`) or the first loop
trip's score poll; otherwise the thread is dead. -/
private theorem step_statsW1 (hpre : Pre P L mem0) (d : D)
    (hs : d.site = .statsW 1) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_postR (ins := Cert.Shard5.instr_mbarWait_32) Cert.Shard5.code_mbarWait_32 rfl rfl ?_
  intro t e u hat hi hf
  simp only [Cert.Shard5.instr_mbarWait_32] at hf
  obtain ⟨m', q, ok, acq, sc, rfl, rfl⟩ := Correction.fires_wait_cont hf
  obtain rfl : tt = 0 := hi.tile0 rfl
  obtain ⟨hpA, hpF, -, -, -, -, -, -, -, hwA, hwF, -, -⟩ := paths_ok
  obtain ⟨hck0, -, -, hlen0, -, hdisj, -, -⟩ := sum_checks
  have hu : ∀ r, r ≠ 5568 → (PTX.next (setReg t 5568 (.pred ok))).regs r = t.regs r := by
    intro r hr; simp [PTX.next, setReg, hr]
  have hu5 : (PTX.next (setReg t 5568 (.pred ok))).regs 5568 = some (.pred ok) := by
    simp [PTX.next, setReg]
  have hupc : (PTX.next (setReg t 5568 (.pred ok))).pc = 2575 := by
    simp [PTX.next, setReg, atD_pc hat]; rfl
  have husub : (PTX.next (setReg t 5568 (.pred ok))).sub = 0 := by
    simp [PTX.next, setReg, atD_sub hat]; rfl
  have huacc : (PTX.next (setReg t 5568 (.pred ok))).acc = [] := by
    simp [PTX.next, setReg, atD_acc hat]
  have huf : (PTX.next (setReg t 5568 (.pred ok))).fault = none := by
    simp [PTX.next, setReg, atD_fault hat]
  have hprob : ∀ j : Fin 128,
      t.regs (rProb false j.val) = some (p0V L ⟨.statsW 1, i, 0, w, m, l⟩ j.val) := atD_fam hat
  have hpn : ∀ j : Fin 128, rProb false j.val ∈ probRegs false := fun j => by
    rw [← regs_fam.2.1]; exact List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩
  have hp5 : ∀ r ∈ probRegs false, r ≠ 5568 := by
    intro r hr h; subst h
    have := List.all_eq_true.mp hdisj 5568 (by simp)
    simp [hr] at this
  cases ok with
  | false =>
    obtain ⟨t1, hr1, h1pc, h1sub, h1acc, h1f, -, hfr1⟩ :=
      aseg_steps (L := L) (g := g) sw1_f hpF hupc husub huacc huf (by simp [Holds, hu5])
    have hfr : ∀ r, r ∉ [5568] → t1.regs r = t.regs r := fun r hr => by
      rw [hfr1 r (by rw [hwF]; simp) (by simpa using hr), hu r (by simpa using hr)]
    refine .inl ⟨⟨.statsW 1, i, 0, w, m, l⟩, t1, by simp [next], run_rtg hr1,
      ⟨by rw [h1pc]; rfl, h1sub, h1acc, h1f, ?_, ?_⟩, hi⟩
    · exact regsHold_frame (atD_regs hat) (fun _ h => h)
        (keys_frame (by ar_keys [regTbl_sw1, loopTbl]) hfr)
    · intro j
      rw [hfr _ (by simpa using hp5 _ (hpn j))]
      exact hprob j
  | true =>
    obtain ⟨t1, hr1, h1pc, h1sub, h1acc, h1f, -, hfr1⟩ :=
      aseg_steps (L := L) (g := g) sw1_a hpA hupc husub huacc huf (by simp [Holds, hu5])
    have ht1 : ∀ r, r ≠ 5568 → t1.regs r = t.regs r := fun r hr => by
      rw [hfr1 r (by rw [hwA]; simp) (by simpa using hr), hu r hr]
    obtain ⟨hc1, hc2, hc3, hc4⟩ := runCheck_spec hck0
    have hS := stepsTo_orun (K := kernel) (A := asms) (L := L) (g := g) (pc := 2577)
      (dom := probRegs false) (V := valueOf L g ⟨.statsW 1, i, 0, w, m, l⟩)
      (oCodeB_of sum0_code) hc1 (oReq_of_noReq _ hc3) hc2 (orules_asms _ _ hc4)
    have hdom1 : ∀ r ∈ probRegs false,
        t1.regs r = some (valueOf L g ⟨.statsW 1, i, 0, w, m, l⟩ r) :=
      fam_dom regs_fam.2.1 (sum0_vals _).1 fun j hj =>
        (ht1 _ (hp5 _ (hpn ⟨j, hj⟩))).trans (hprob ⟨j, hj⟩)
    obtain ⟨hS1, hS2⟩ := hS t1 (by rw [h1pc]) h1sub h1acc h1f hdom1
    by_cases hC : StatsOk L g 1 ⟨.statsW 1, i, 0, w, m, l⟩
    · obtain ⟨t2, hr2, h2pc, h2sub, h2acc, h2f, hfr2, hd2⟩ := hS1 (statsOk_1.mp hC)
      obtain ⟨n, t3, hr3, hat3⟩ := sw1_tail (lv := lsum0V L ⟨.statsW 1, i, 0, w, m, l⟩) hpre
        hat hi (by rw [h2pc, hlen0]) h2sub h2acc h2f
        (fun r h1 h2 => (hfr2 r h1).trans (ht1 r h2))
        (by rw [hd2 3933 (List.mem_append_left _ (by decide +kernel)), (sum0_vals _).2])
      have hn : next L g ⟨.statsW 1, i, 0, w, m, l⟩
          ⟨(Site.statsW 1).pc, .wait m' q true acq sc⟩ =
          some (some (if trips L ≤ 1
            then ⟨.lSt, i, 0, w, m, lsum0V L ⟨.statsW 1, i, 0, w, m, l⟩⟩
            else ⟨.sW true, i, 0, w, m, lsum0V L ⟨.statsW 1, i, 0, w, m, l⟩⟩)) := by
        simp only [next, hC, ↓reduceIte, afterStats]
      refine .inl ⟨_, t3, hn, run_rtg (run_comp hr1 (run_comp hr2 hr3)), hat3, ?_⟩
      have := trips_pos hpre
      split
      · exact ⟨hi.warp, fun _ => hi.item rfl, fun h => by simp at h, fun h => by simp at h,
          fun h => by simp [Site.tile0] at h, fun h => by simp [Site.inTrip] at h,
          fun _ => by simp only; omega, lsum0V_bytes L _⟩
      · exact ⟨hi.warp, fun _ => hi.item rfl, fun h => by simp at h, fun h => by simp at h,
          fun h => by simp [Site.tile0] at h, fun _ => by simp only; omega,
          fun h => by simp at h, lsum0V_bytes L _⟩
    · exact .inr ⟨by simp [next, hC], dead_of_run hr1 (hS2 (mt statsOk_1.mpr hC))⟩


private theorem regTbl_sw2 (i tt : Nat) (w : Nat → Value) (m l : Value) :
    regTbl L g ⟨.statsW 2, i, tt, w, m, l⟩ = baseTbl L g ++ totTbl L ++
      loopTbl L g ⟨.statsW 2, i, tt, w, m, l⟩ ++
        ([(rStats2Bar, Prologue.sb L (240 + 8 * stOf L g))] ++
          tripTbl L ⟨.statsW 2, i, tt, w, m, l⟩) := rfl

/-- The value a two-register table holds. -/
private def lmV (lv mv : Value) (r : Nat) : Value := if r = 3933 then lv else mv

/-- The table of the next trip's score poll after a loop tile, from the frame. -/
private theorem sw2_loop_regs {t t5 : TState} {i tt : Nat} {w : Nat → Value} {m l lv mv : Value}
    (h0 : RegsHold t (regTbl L g ⟨.statsW 2, i, tt, w, m, l⟩))
    (hG : Holds t5.regs ([(1980, Prologue.sb L (128 + 8 * stOf L g)),
        (nRow0, b32 (128 * stOf L g)),
        (nTid, b32 (tidOf L g)), (nLd0, b32 (tmem L g 0)), (nLd3, b32 (tmem L g 96)),
        (nLd1, b32 (tmem L g 32)), (nLd2, b32 (tmem L g 64)), (nSt3, b32 (tmem L g 112)),
        (nSt1, b32 (tmem L g 80)), (nWarp, b32 (warpOf L g)), (337, Prologue.sb L 0)] ++
        [(nStatsPar, b32 (statsIdx L ⟨.sW true, i, tt + 1, w, mv, lv⟩ % 2)), (nTrip, b32 (tt + 1)),
          (nTilePar, b32 (tileIdx L ⟨.sW true, i, tt + 1, w, mv, lv⟩ % 2)), (3902, scaleV L)] ++
        [(nTripsM1, b32 (trips L - 1))]))
    (hfr : ∀ r, r ∉ [5666] ++ oWrites sum1Items ++ [3934, 3931, 3935, 286] ++ [3932] ++
      [336, 337, 404, 512] ++ [3902, 280, 2053, 2054, 2055, 2056, 2057, 2058, 2059, 2060, 2061,
        2062, 332, 2063, 2064, 1980] → t5.regs r = t.regs r)
    (hD : ∀ r ∈ [3933, 3932], t5.regs r = some (lmV lv mv r)) :
    RegsHold t5 (regTbl L g ⟨.sW true, i, tt + 1, w, mv, lv⟩) :=
  regsHold_of (dom := [3933, 3932]) (V := lmV lv mv) h0 hG hfr hD
    (by reg_cases [regTbl_sWt, regTbl_sw2, lmV, tripTbl])

/-- The table of the row sum's store after the last loop tile, from the frame. -/
private theorem sw2_lst_regs {t t5 : TState} {i tt : Nat} {w : Nat → Value} {m l lv mv : Value}
    (h0 : RegsHold t (regTbl L g ⟨.statsW 2, i, tt, w, m, l⟩))
    (hG : Holds t5.regs ([(2699, Prologue.sb L (4 * tidOf L g)), (nWarp, b32 (warpOf L g)),
        (337, Prologue.sb L 0)] ++
        [(nStatsPar, b32 (statsIdx L ⟨.lSt, i, tt + 1, w, mv, lv⟩ % 2)), (nTrip, b32 (tt + 1)),
          (nTilePar, b32 (tileIdx L ⟨.lSt, i, tt + 1, w, mv, lv⟩ % 2))] ++
        [(nTripsM1, b32 (trips L - 1))]))
    (hfr : ∀ r, r ∉ [5666] ++ oWrites sum1Items ++ [3934, 3931, 3935, 286] ++ [3932] ++
      [336, 337, 404, 512] ++ [287, 2694, 2695, 2696, 2697, 2698, 2699] → t5.regs r = t.regs r)
    (hD : ∀ r ∈ [3933, 3932], t5.regs r = some (lmV lv mv r)) :
    RegsHold t5 (regTbl L g ⟨.lSt, i, tt + 1, w, mv, lv⟩) :=
  regsHold_of (dom := [3933, 3932]) (V := lmV lv mv) h0 hG hfr hD
    (by reg_cases [regTbl_lSt, regTbl_sw2, lmV, tripTbl])

private theorem idx_next {i t : Nat} {w : Nat → Value} {m l m' l' : Value} (s : Site)
    (hs : s = .sW true ∨ s = .lSt) :
    statsIdx L ⟨s, i, t + 1, w, m', l'⟩ = statsIdx L ⟨.statsW 2, i, t, w, m, l⟩ + 1 ∧
      tileIdx L ⟨s, i, t + 1, w, m', l'⟩ = tileIdx L ⟨.statsW 2, i, t, w, m, l⟩ + 1 := by
  rcases hs with rfl | rfl <;> simp [statsIdx, tileIdx, Site.tile0] <;> omega

/-- After a loop tile's row sum: the parities, the trip and the loop test. -/
private theorem sw2_pre (hpre : Pre P L mem0) {i tt : Nat} {w : Nat → Value} {m l : Value}
    {t t2 : TState} (hat : AtD L g ⟨.statsW 2, i, tt, w, m, l⟩ t)
    (hi : Inv L g ⟨.statsW 2, i, tt, w, m, l⟩)
    (h2pc : t2.pc = 3723) (h2sub : t2.sub = 0) (h2acc : t2.acc = []) (h2f : t2.fault = none)
    (ht2 : ∀ r, r ∉ oWrites sum1Items → r ≠ 5666 → t2.regs r = t.regs r) :
    ∃ n t3, run kernel asms L g n t2 = some t3 ∧ t3.pc = 3727 ∧ t3.sub = 0 ∧ t3.acc = [] ∧
      t3.fault = none ∧
      Holds t3.regs [(nStatsPar, b32 ((statsIdx L ⟨.statsW 2, i, tt, w, m, l⟩ + 1) % 2)),
        (nTrip, b32 (tt + 1)), (nTilePar, b32 ((tileIdx L ⟨.statsW 2, i, tt, w, m, l⟩ + 1) % 2)),
        (nLoopT, .pred (decide (tt + 2 < trips L))), (nTripsM1, b32 (trips L - 1))] ∧
      ∀ r, r ∉ [3934, 3931, 3935, 286, 404] → t3.regs r = t2.regs r := by
  have htr : tt + 1 < trips L := hi.trip rfl
  obtain ⟨-, -, -, -, -, -, hpB, -, -, -, -, -, -⟩ := paths_ok
  obtain ⟨-, -, hwB, -, -⟩ := apathW_vals
  have hnw : ∀ r ∈ [3934, 3931, 3935, 404], r ∉ oWrites sum1Items ∧ r ≠ 5666 := by
    decide +kernel
  have hF2 : Holds t2.regs [(nStatsPar, b32 (statsIdx L ⟨.statsW 2, i, tt, w, m, l⟩ % 2)),
      (nTrip, b32 tt), (nTilePar, b32 (tileIdx L ⟨.statsW 2, i, tt, w, m, l⟩ % 2)),
      (nTripsM1, b32 (trips L - 1))] := by
    simp only [Holds]
    refine ⟨?_, ?_, ?_, ?_, trivial⟩
    · rw [ht2 _ (hnw 3934 (by simp)).1 (hnw 3934 (by simp)).2]
      exact regv hat 3934 (b32 (statsIdx L ⟨.statsW 2, i, tt, w, m, l⟩ % 2))
    · rw [ht2 _ (hnw 3931 (by simp)).1 (hnw 3931 (by simp)).2]; exact regv hat 3931 (b32 tt)
    · rw [ht2 _ (hnw 3935 (by simp)).1 (hnw 3935 (by simp)).2]
      exact regv hat 3935 (b32 (tileIdx L ⟨.statsW 2, i, tt, w, m, l⟩ % 2))
    · rw [ht2 _ (hnw 404 (by simp)).1 (hnw 404 (by simp)).2]
      exact regv hat 404 (b32 (trips L - 1))
  obtain ⟨t3, hr3, h3pc, h3sub, h3acc, h3f, hG3, hfr3⟩ :=
    aseg_steps (sw2_b4 _ _ tt (trips L) htr (trips_lt hpre)) hpB h2pc h2sub h2acc h2f hF2
  refine ⟨_, t3, hr3, h3pc, h3sub, h3acc, h3f, hG3, fun r hr => hfr3 r ?_ ?_⟩
  · rw [hwB]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil] at hr ⊢
    omega

/-- The move of the new maximum faults where it has not four bytes. -/
private theorem sw2_dead {i tt : Nat} {w : Nat → Value} {m l : Value} {t t3 : TState}
    (hat : AtD L g ⟨.statsW 2, i, tt, w, m, l⟩ t)
    (hM : ¬ (mNV L ⟨.statsW 2, i, tt, w, m, l⟩).bytes = 4)
    (h3pc : t3.pc = 3727) (h3sub : t3.sub = 0) (h3acc : t3.acc = []) (h3f : t3.fault = none)
    (hfr3 : ∀ r, r ∉ [5666] ++ oWrites sum1Items ++ [3934, 3931, 3935, 286, 404] →
      t3.regs r = t.regs r) :
    Core.Machine.Dead (K := kernel) (A := asms) (L := L) (g := g) t3 := by
  obtain ⟨-, -, hckM, -, -, -, -, -⟩ := sum_checks
  obtain ⟨hcM1, hcM2, hcM3, hcM4⟩ := runCheck_spec hckM
  have hS := stepsTo_orun (K := kernel) (A := asms) (L := L) (g := g) (pc := 3727)
    (dom := [512]) (V := valueOf L g ⟨.statsW 2, i, tt, w, m, l⟩) (oCodeB_of movM_code) hcM1
    (oReq_of_noReq _ hcM3) hcM2 (orules_asms _ _ hcM4)
  have h3512 : t3.regs 512 = some (valueOf L g ⟨.statsW 2, i, tt, w, m, l⟩ 512) := by
    rw [(movM_vals _).2, hfr3 512 (by decide +kernel)]
    exact regv hat 512 (mNV L ⟨.statsW 2, i, tt, w, m, l⟩)
  exact (hS t3 h3pc h3sub h3acc h3f (fun r hr => by simp at hr; subst hr; exact h3512)).2
    (by simpa [movM, oCond, OItem.cond, (movM_vals _).2] using hM)

/-- After a loop tile's row sum and its loop test: the move of the new maximum, then the next
trip's score poll or the store of the row sum. -/
private theorem sw2_tail (hpre : Pre P L mem0) {i tt : Nat} {w : Nat → Value} {m l lv : Value}
    {t t3 : TState} (hat : AtD L g ⟨.statsW 2, i, tt, w, m, l⟩ t)
    (hi : Inv L g ⟨.statsW 2, i, tt, w, m, l⟩)
    (hM : (mNV L ⟨.statsW 2, i, tt, w, m, l⟩).bytes = 4)
    (h3pc : t3.pc = 3727) (h3sub : t3.sub = 0) (h3acc : t3.acc = []) (h3f : t3.fault = none)
    (hG3 : Holds t3.regs [(nStatsPar, b32 ((statsIdx L ⟨.statsW 2, i, tt, w, m, l⟩ + 1) % 2)),
        (nTrip, b32 (tt + 1)), (nTilePar, b32 ((tileIdx L ⟨.statsW 2, i, tt, w, m, l⟩ + 1) % 2)),
        (nLoopT, .pred (decide (tt + 2 < trips L))), (nTripsM1, b32 (trips L - 1))])
    (hfr3 : ∀ r, r ∉ [5666] ++ oWrites sum1Items ++ [3934, 3931, 3935, 286, 404] →
      t3.regs r = t.regs r)
    (hl : t3.regs 3933 = some lv) :
    ∃ n t5, run kernel asms L g n t3 = some t5 ∧
      AtD L g (if tt + 2 < trips L
        then ⟨.sW true, i, tt + 1, w, mNV L ⟨.statsW 2, i, tt, w, m, l⟩, lv⟩
        else ⟨.lSt, i, tt + 1, w, mNV L ⟨.statsW 2, i, tt, w, m, l⟩, lv⟩) t5 := by
  have hw8 := hi.warp
  obtain ⟨-, -, -, -, -, -, -, hpLp2, hpL2, -, -, -, -⟩ := paths_ok
  obtain ⟨-, -, -, hwL2, hwS2⟩ := apathW_vals
  obtain ⟨-, -, hckM, -, -, -, -, -⟩ := sum_checks
  obtain ⟨-, hwM, -⟩ := movM_checks
  obtain ⟨hcM1, hcM2, hcM3, hcM4⟩ := runCheck_spec hckM
  have hS := stepsTo_orun (K := kernel) (A := asms) (L := L) (g := g) (pc := 3727)
    (dom := [512]) (V := valueOf L g ⟨.statsW 2, i, tt, w, m, l⟩) (oCodeB_of movM_code) hcM1
    (oReq_of_noReq _ hcM3) hcM2 (orules_asms _ _ hcM4)
  have hfrt : ∀ r ∈ [336, 337, 512], t3.regs r = t.regs r := by
    intro r hr
    refine hfr3 r ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel
  have h3512 : t3.regs 512 = some (valueOf L g ⟨.statsW 2, i, tt, w, m, l⟩ 512) := by
    rw [(movM_vals _).2, hfrt 512 (by simp)]
    exact regv hat 512 (mNV L ⟨.statsW 2, i, tt, w, m, l⟩)
  obtain ⟨t4, hr4, h4pc, h4sub, h4acc, h4f, hfr4, hd4⟩ :=
    (hS t3 h3pc h3sub h3acc h3f (fun r hr => by simp at hr; subst hr; exact h3512)).1
      (by simpa [movM, oCond, OItem.cond, (movM_vals _).2] using hM)
  rw [hwM] at hfr4
  have h4m : t4.regs 3932 = some (mNV L ⟨.statsW 2, i, tt, w, m, l⟩) := by
    rw [hd4 3932 (by rw [hwM]; simp), (movM_vals _).1]
  have hfr43 : ∀ r, r ≠ 3932 → t4.regs r = t3.regs r := fun r hr => hfr4 r (by simpa using hr)
  have h4pc' : t4.pc = 3728 := by rw [h4pc]; rfl
  have hH4 : Holds t4.regs [(nWarp, b32 (warpOf L g)), (337, Prologue.sb L 0),
      (nStatsPar, b32 ((statsIdx L ⟨.statsW 2, i, tt, w, m, l⟩ + 1) % 2)), (nTrip, b32 (tt + 1)),
      (nTilePar, b32 ((tileIdx L ⟨.statsW 2, i, tt, w, m, l⟩ + 1) % 2)),
      (nLoopT, .pred (decide (tt + 2 < trips L))), (nTripsM1, b32 (trips L - 1))] := by
    simp only [Holds]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · rw [hfr43 _ (by decide), hfrt 336 (by simp)]; exact regv hat 336 (b32 (warpOf L g))
    · rw [hfr43 _ (by decide), hfrt 337 (by simp)]; exact regv hat 337 (Prologue.sb L 0)
    all_goals (rw [hfr43 _ (by decide)]; exact holds_mem hG3 (by simp))
  have hF4 : Holds t4.regs ([(nLoopT, .pred (decide (tt + 2 < trips L)))] ++
      [(nWarp, b32 (warpOf L g)), (337, Prologue.sb L 0),
        (nStatsPar, b32 ((statsIdx L ⟨.statsW 2, i, tt, w, m, l⟩ + 1) % 2)), (nTrip, b32 (tt + 1)),
        (nTilePar, b32 ((tileIdx L ⟨.statsW 2, i, tt, w, m, l⟩ + 1) % 2))]) :=
    holds_sub hH4 fun x hx => by
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hx ⊢
      tauto
  have h404 : t4.regs 404 = some (b32 (trips L - 1)) := holds_mem hH4 (by simp)
  have hl4 : t4.regs 3933 = some lv := by rw [hfr43 3933 (by decide)]; exact hl
  by_cases hT : tt + 2 < trips L
  · obtain ⟨t5, hr5, h5pc, h5sub, h5acc, h5f, hG5, hfr5⟩ :=
      aseg_steps (sw2_loop hpre hw8 hT _ _) hpLp2 h4pc' h4sub h4acc h4f hF4
    obtain ⟨hs1, hs2⟩ := idx_next (L := L) (i := i) (w := w) (m := m) (l := l)
      (m' := mNV L ⟨.statsW 2, i, tt, w, m, l⟩) (l' := lv) (t := tt) (.sW true) (.inl rfl)
    rw [← hs1, ← hs2] at hG5
    have h5404 : t5.regs 404 = some (b32 (trips L - 1)) := by
      rw [hfr5 404 (by rw [hwL2]; decide) (by simp)]; exact h404
    refine ⟨_, t5, run_comp hr4 hr5, ?_⟩
    simp only [hT, ↓reduceIte]
    refine ⟨by rw [h5pc]; rfl, h5sub, h5acc, h5f, sw2_loop_regs (atD_regs hat)
      (holds_append.mpr ⟨hG5, by simp [Holds, h5404]⟩) ?_ ?_, trivial⟩
    · intro r hr
      simp only [List.mem_append, not_or] at hr
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h1 h3 h4 h5
      rw [hfr5 r (by rw [hwL2]; exact h6) (by simp; omega), hfr43 r (by omega)]
      refine hfr3 r ?_
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨⟨by omega, h2⟩, by omega⟩
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [hfr5 3933 (by rw [hwL2]; decide) (by simp)]; simpa [lmV] using hl4
      · rw [hfr5 3932 (by rw [hwL2]; decide) (by simp)]; simpa [lmV] using h4m
  · obtain ⟨t5, hr5, h5pc, h5sub, h5acc, h5f, hG5, hfr5⟩ :=
      aseg_steps (sw2_lst hpre hw8 hT _ _) hpL2 h4pc' h4sub h4acc h4f hF4
    obtain ⟨hs1, hs2⟩ := idx_next (L := L) (i := i) (w := w) (m := m) (l := l)
      (m' := mNV L ⟨.statsW 2, i, tt, w, m, l⟩) (l' := lv) (t := tt) .lSt (.inr rfl)
    rw [← hs1, ← hs2] at hG5
    have h5404 : t5.regs 404 = some (b32 (trips L - 1)) := by
      rw [hfr5 404 (by rw [hwS2]; decide) (by simp)]; exact h404
    refine ⟨_, t5, run_comp hr4 hr5, ?_⟩
    simp only [hT, ↓reduceIte]
    refine ⟨by rw [h5pc]; rfl, h5sub, h5acc, h5f, sw2_lst_regs (atD_regs hat)
      (holds_append.mpr ⟨hG5, by simp [Holds, h5404]⟩) ?_ ?_, trivial⟩
    · intro r hr
      simp only [List.mem_append, not_or] at hr
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h1 h3 h4 h5
      rw [hfr5 r (by rw [hwS2]; exact h6) (by simp; omega), hfr43 r (by omega)]
      refine hfr3 r ?_
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨⟨by omega, h2⟩, by omega⟩
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [hfr5 3933 (by rw [hwS2]; decide) (by simp)]; simpa [lmV] using hl4
      · rw [hfr5 3932 (by rw [hwS2]; decide) (by simp)]; simpa [lmV] using h4m

/-- **A loop trip's statistics poll**: a failed poll polls again; a successful one runs the
loop tile's row sum and the move of the new maximum (`SumOk1`), then the next trip's score poll
or the store of the row sum; otherwise the thread is dead. -/
private theorem step_statsW2 (hpre : Pre P L mem0) (d : D) (hs : d.site = .statsW 2) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_postR (ins := Cert.Shard7.instr_mbarWait_34) Cert.Shard7.code_mbarWait_34 rfl rfl
    ?_
  intro t e u hat hi hf
  simp only [Cert.Shard7.instr_mbarWait_34] at hf
  obtain ⟨m', q, ok, acq, sc, rfl, rfl⟩ := Correction.fires_wait_cont hf
  have htr : tt + 1 < trips L := hi.trip rfl
  obtain ⟨-, -, hpA, hpF, -, -, -, -, -, -, -, hwA, hwF⟩ := paths_ok
  obtain ⟨-, hck1, -, -, hlen1, hdisj, -, -⟩ := sum_checks
  have hu : ∀ r, r ≠ 5666 → (PTX.next (setReg t 5666 (.pred ok))).regs r = t.regs r := by
    intro r hr; simp [PTX.next, setReg, hr]
  have hu5 : (PTX.next (setReg t 5666 (.pred ok))).regs 5666 = some (.pred ok) := by
    simp [PTX.next, setReg]
  have hupc : (PTX.next (setReg t 5666 (.pred ok))).pc = 3588 := by
    simp [PTX.next, setReg, atD_pc hat]; rfl
  have husub : (PTX.next (setReg t 5666 (.pred ok))).sub = 0 := by
    simp [PTX.next, setReg, atD_sub hat]; rfl
  have huacc : (PTX.next (setReg t 5666 (.pred ok))).acc = [] := by
    simp [PTX.next, setReg, atD_acc hat]
  have huf : (PTX.next (setReg t 5666 (.pred ok))).fault = none := by
    simp [PTX.next, setReg, atD_fault hat]
  have hprob : ∀ j : Fin 128,
      t.regs (rProb true j.val) = some (p1V L ⟨.statsW 2, i, tt, w, m, l⟩ j.val) := atD_fam hat
  have hpn : ∀ j : Fin 128, rProb true j.val ∈ probRegs true := fun j => by
    rw [← regs_fam.2.2.1]; exact List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩
  have hp5 : ∀ r ∈ probRegs true, r ≠ 5666 := by
    intro r hr h; subst h
    have := List.all_eq_true.mp hdisj 5666 (by simp)
    simp [hr] at this
  cases ok with
  | false =>
    obtain ⟨t1, hr1, h1pc, h1sub, h1acc, h1f, -, hfr1⟩ :=
      aseg_steps (L := L) (g := g) sw2_f hpF hupc husub huacc huf (by simp [Holds, hu5])
    have hfr : ∀ r, r ∉ [5666] → t1.regs r = t.regs r := fun r hr => by
      rw [hfr1 r (by rw [hwF]; simp) (by simpa using hr), hu r (by simpa using hr)]
    refine .inl ⟨⟨.statsW 2, i, tt, w, m, l⟩, t1, by simp [next], run_rtg hr1,
      ⟨by rw [h1pc]; rfl, h1sub, h1acc, h1f, ?_, ?_⟩, hi⟩
    · exact regsHold_frame (atD_regs hat) (fun _ h => h)
        (keys_frame (by ar_keys [regTbl_sw2, loopTbl, tripTbl]) hfr)
    · intro j
      rw [hfr _ (by simpa using hp5 _ (hpn j))]
      exact hprob j
  | true =>
    obtain ⟨t1, hr1, h1pc, h1sub, h1acc, h1f, -, hfr1⟩ :=
      aseg_steps (L := L) (g := g) sw2_a hpA hupc husub huacc huf (by simp [Holds, hu5])
    have ht1 : ∀ r, r ≠ 5666 → t1.regs r = t.regs r := fun r hr => by
      rw [hfr1 r (by rw [hwA]; simp) (by simpa using hr), hu r hr]
    obtain ⟨hc1, hc2, hc3, hc4⟩ := runCheck_spec hck1
    have hS := stepsTo_orun (K := kernel) (A := asms) (L := L) (g := g) (pc := 3590)
      (dom := [3933, 513] ++ probRegs true) (V := valueOf L g ⟨.statsW 2, i, tt, w, m, l⟩)
      (oCodeB_of sum1_code) hc1 (oReq_of_noReq _ hc3) hc2 (orules_asms _ _ hc4)
    obtain ⟨hv0, -, hv1, hv2, -⟩ := sum1_vals (L := L) (g := g) ⟨.statsW 2, i, tt, w, m, l⟩
    have hdom1 : ∀ r ∈ [3933, 513] ++ probRegs true,
        t1.regs r = some (valueOf L g ⟨.statsW 2, i, tt, w, m, l⟩ r) := by
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rw [ht1 _ (by decide), hv1]; exact regv hat 3933 l
        · rw [ht1 _ (by decide), hv2]
          exact regv hat 513 (alphaV L ⟨.statsW 2, i, tt, w, m, l⟩)
      · exact fam_dom regs_fam.2.2.1 hv0 (fun j hj =>
          (ht1 _ (hp5 _ (hpn ⟨j, hj⟩))).trans (hprob ⟨j, hj⟩)) r hr
    obtain ⟨hS1, hS2⟩ := hS t1 (by rw [h1pc]) h1sub h1acc h1f hdom1
    by_cases hC1 : oCond (valueOf L g ⟨.statsW 2, i, tt, w, m, l⟩) sum1Items
    · obtain ⟨t2, hr2, h2pc, h2sub, h2acc, h2f, hfr2, hd2⟩ := hS1 hC1
      obtain ⟨n3, t3, hr3, h3pc, h3sub, h3acc, h3f, hG3, hfr3'⟩ := sw2_pre hpre hat hi
        (by rw [h2pc, hlen1]) h2sub h2acc h2f (fun r h1 h2 => (hfr2 r h1).trans (ht1 r h2))
      have hfr3 : ∀ r, r ∉ [5666] ++ oWrites sum1Items ++ [3934, 3931, 3935, 286, 404] →
          t3.regs r = t.regs r := by
        intro r hr
        simp only [List.mem_append, not_or] at hr
        obtain ⟨⟨h1, h2⟩, h3⟩ := hr
        rw [hfr3' r h3, hfr2 r h2, ht1 r (by simpa using h1)]
      have hl3 : t3.regs 3933 = some (lsum1V L ⟨.statsW 2, i, tt, w, m, l⟩) := by
        rw [hfr3' 3933 (by decide), hd2 3933 (List.mem_append_left _ (by decide +kernel)),
          (sum1_vals (L := L) (g := g) _).2.1]
      by_cases hM : (mNV L ⟨.statsW 2, i, tt, w, m, l⟩).bytes = 4
      · have hC : StatsOk L g 2 ⟨.statsW 2, i, tt, w, m, l⟩ := statsOk_2.mpr ⟨hC1, hM⟩
        obtain ⟨n, t5, hr5, hat5⟩ := sw2_tail hpre hat hi hM h3pc h3sub h3acc h3f hG3 hfr3 hl3
        refine .inl ⟨_, t5, by simp only [next, hC, ↓reduceIte, afterStats]; rfl,
          run_rtg (run_comp hr1 (run_comp hr2 (run_comp hr3 hr5))), ?_, ?_⟩
        · simpa only [apply_ite] using hat5
        · split
          · exact ⟨hi.warp, fun _ => hi.item rfl, fun h => by simp at h, fun h => by simp at h,
              fun h => by simp [Site.tile0] at h, fun _ => by simp only; omega,
              fun h => by simp at h, lsum1V_bytes L _⟩
          · exact ⟨hi.warp, fun _ => hi.item rfl, fun h => by simp at h, fun h => by simp at h,
              fun h => by simp [Site.tile0] at h, fun h => by simp [Site.inTrip] at h,
              fun _ => by simp only; omega, lsum1V_bytes L _⟩
      · have hC : ¬ StatsOk L g 2 ⟨.statsW 2, i, tt, w, m, l⟩ :=
          fun h => hM (statsOk_2.mp h).2
        exact .inr ⟨by simp [next, hC], dead_of_run hr1 (dead_of_run hr2 (dead_of_run hr3
          (sw2_dead hat hM h3pc h3sub h3acc h3f hfr3)))⟩
    · have hC : ¬ StatsOk L g 2 ⟨.statsW 2, i, tt, w, m, l⟩ := fun h => hC1 (statsOk_2.mp h).1
      exact .inr ⟨by simp [next, hC], dead_of_run hr1 (hS2 hC1)⟩

/-! ## Code and integer pieces over the shards -/


/-- The instruction at `pc` in the shards the softmax arithmetic crosses. -/
private def mxlook (pc : Nat) : Option Instr :=
  if pc < 1536 then shardInstr Cert.Shard2.shardCode 1024 pc
  else if pc < 2048 then shardInstr Cert.Shard3.shardCode 1536 pc
  else if pc < 2560 then shardInstr Cert.Shard4.shardCode 2048 pc
  else if pc < 3072 then shardInstr Cert.Shard5.shardCode 2560 pc
  else if pc < 3584 then shardInstr Cert.Shard6.shardCode 3072 pc
  else shardInstr Cert.Shard7.shardCode 3584 pc

private theorem mxlook_code {pc : Nat} {ins : Instr} (h : mxlook pc = some ins) :
    kernel.code[pc]? = some ins := by
  unfold mxlook at h
  split at h
  · exact shard_code Cert.Shard2.shardCode_ok h
  split at h
  · exact shard_code Cert.Shard3.shardCode_ok h
  split at h
  · exact shard_code Cert.Shard4.shardCode_ok h
  split at h
  · exact shard_code Cert.Shard5.shardCode_ok h
  split at h
  · exact shard_code Cert.Shard6.shardCode_ok h
  · exact shard_code Cert.Shard7.shardCode_ok h

private theorem mx_instrB_op (it : OItem) : OItem.instrB (some ⟨none, it.op⟩) it.op = true := by
  cases it <;> simp [OItem.instrB, OItem.op]

/-- The code of an outcome run, read from the shards. -/
private theorem mx_oCodeB_of : ∀ {pc : Nat} {items : List OItem},
    (List.range items.length).map (fun k => mxlook (pc + k)) =
      items.map (fun it => some ⟨none, it.op⟩) → oCodeB kernel pc items = true
  | _, [], _ => rfl
  | pc, it :: its, h => by
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.cons.injEq, Nat.add_zero] at h
    have hc : kernel.code[pc]? = some ⟨none, it.op⟩ := mxlook_code h.1
    simp only [oCodeB, OItem.codeB, hc, mx_instrB_op, Bool.true_and]
    refine mx_oCodeB_of ?_
    rw [← h.2]
    simp only [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

/-- The path through the given PCs, from the shards. -/
private def mxpath (pcs : List Nat) : List (Nat × Instr) :=
  pcs.map fun pc => (pc, (mxlook pc).getD ⟨none, .ret⟩)

open Lean Meta in
dsimproc_decl reduceMxPath (mxpath _) := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  return .done (← withTransparency .all (reduce e))

private theorem mxpath_table {pcs : List Nat} (h : (pcs.all fun pc => (mxlook pc).isSome) = true) :
    checkCodeTable kernel (mxpath pcs) := by
  induction pcs with
  | nil => rfl
  | cons pc pcs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨ins, hi⟩ := Option.isSome_iff_exists.mp h.1
    simp only [mxpath, List.map_cons, checkCodeTable, List.cons.injEq, hi, Option.getD_some]
    exact ⟨mxlook_code hi, ih h.2⟩

/-- The registers the instructions at `pcs` write. -/
private def mxpathW (pcs : List Nat) : List Nat :=
  (mxpath pcs).flatMap fun p => instrWrites p.2

open Lean Meta in
dsimproc_decl reduceMxPathW (mxpathW _) := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  return .done (← withTransparency .all (reduce e))

/-- A piece of a path between register facts. -/
private def MSeg (L : Launch) (g : Nat) (pc : Nat) (pcs : List Nat) (F : List (Nat × Value))
    (stop : Nat) (G : List (Nat × Value)) : Prop :=
  ∀ (regs : Nat → Option Value) (cf : Option Bool), Holds regs F → ∃ t',
    execPath asms L g (mxpath pcs) ⟨pc, regs, cf, 0, [], none⟩ = some t' ∧ t'.pc = stop ∧
      t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧ Holds t'.regs G ∧
      ∀ r, r ∉ mxpathW pcs → r ∉ F.map Prod.fst → t'.regs r = regs r

/-- The normal form of the integer values, split until no `if` remains, then `omega`. -/
local macro "mx_nf" "[" ns:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [PTX.V5.Core.b32, Prologue.sb, Value.bits.injEq, Value.pred.injEq, Option.some.injEq,
        true_and,
        Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Int.reduceNegSucc,
        nf_toNat, nf_ofInt, nf_trunc,
        nf_add, nf_mul, nf_sub, nf_shl, nf_shr, nf_and, nf_or, nf_xor, nf_zero, nf_eq, land_m128,
        land_m4, land_127, land_3, land_lane, lane_field,
        nf_mod64_32, nf_mod32_64, nf_mod16_64, Nat.mod_mod,
        kind_s_beq_s, kind_u_beq_s, kind_b_beq_s, toSigned, PTX.compare, Nat.min_def,
        ← Bool.decide_and, ← Bool.decide_or, decide_eq_decide,
        decide_eq_true_eq, decide_eq_false_iff_not,
        ne_eq, Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub,
        Nat.reduceDiv, Nat.reduceLeDiff, Nat.reduceLT, Nat.reduceGT, Nat.reduceEqDiff,
        Int.reduceMod, Int.reduceToNat, Int.reduceNeg, Int.reducePow, ge_iff_le, ↓reduceIte,
        Bool.false_eq_true, PTX.DType.width, PTX.DType.kind?, Option.getD_some, $ns,*]
  all_goals (repeat' (split_ifs <;> (try simp only [PTX.V5.Core.b32, Prologue.sb,
    Value.bits.injEq, Value.pred.injEq, Option.some.injEq,
        true_and,
        Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Int.reduceNegSucc,
        nf_toNat, nf_ofInt, nf_trunc,
        nf_add, nf_mul, nf_sub, nf_shl, nf_shr, nf_and, nf_or, nf_xor, nf_zero, nf_eq, land_m128,
        land_m4, land_127, land_3, land_lane, lane_field,
        nf_mod64_32, nf_mod32_64, nf_mod16_64, Nat.mod_mod,
        kind_s_beq_s, kind_u_beq_s, kind_b_beq_s, toSigned, PTX.compare, Nat.min_def,
        ← Bool.decide_and, ← Bool.decide_or, decide_eq_decide,
        decide_eq_true_eq, decide_eq_false_iff_not,
        ne_eq, Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub,
        Nat.reduceDiv, Nat.reduceLeDiff, Nat.reduceLT, Nat.reduceGT, Nat.reduceEqDiff,
        Int.reduceMod, Int.reduceToNat, Int.reduceNeg, Int.reducePow, ge_iff_le, ↓reduceIte,
        Bool.false_eq_true, PTX.DType.width, PTX.DType.kind?, Option.getD_some, $ns,*] at *)))
  all_goals (try simp (disch := omega) only [or_lo7, or_hi8])
  all_goals (try simp (disch := omega) only [Nat.mod_eq_of_lt])
  all_goals omega))

/-- Prove a piece by evaluation (`seg_run` of the softmax steps, over the shards). -/
local macro "mx_seg_run" " [" ts:Lean.Parser.Tactic.simpLemma,* "]"
    " [" ns:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  intro regs cf hF
  rw [← toRegsOver_eq_of_holds hF]
  refine ⟨?tt, ?run, ?pc, ?sub, ?acc, ?flt, ?holds, ?frame⟩
  case run =>
    simp only [reduceMxPath]
    pcc_unroll_run [$ts,*]
  case pc => rfl
  case sub => rfl
  case acc => rfl
  case flt => rfl
  case holds =>
    simp only [Holds, and_true, List.cons_append, List.nil_append]
    try and_intros
    all_goals (try dsimp only [TState.regs])
    all_goals sm_read [$ts,*]
    all_goals first | with_reducible rfl | mx_nf [$ns,*]
  case frame =>
    intro r hr hrF
    simp only [reduceMxPathW, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at hr hrF
    try dsimp only [TState.regs]
    try simp only [PTX.next, PTX.V5.Cert.setReg_mk_toRegsOver, PTX.V5.Tactics.reduceInsReg,
      PTX.V5.Cert.next_mk, PTX.V5.Cert.skip_mk]
    all_goals simp only [PTX.V5.Cert.toRegsOver_cons, PTX.V5.Cert.toRegsOver_nil]
    all_goals simp (disch := omega) only [beq_eq_false_iff_ne.mpr, Bool.false_eq_true,
      ↓reduceIte]))

/-- A piece between constant facts, closed by evaluation. -/
local macro "mx_seg_cst" : tactic => `(tactic| (
  intro regs cf hF
  rw [← toRegsOver_eq_of_holds hF]
  refine ⟨?tt, ?run, ?pc, ?sub, ?acc, ?flt, ?holds, ?frame⟩
  case run =>
    simp only [reduceMxPath]
    pcc_unroll_run []
  case pc => rfl
  case sub => rfl
  case acc => rfl
  case flt => rfl
  case holds =>
    simp only [Holds, and_true, List.cons_append, List.nil_append]
    try and_intros
    all_goals (try dsimp only [TState.regs])
    all_goals sm_read []
    all_goals first | with_reducible rfl | decide
  case frame =>
    intro r hr hrF
    simp only [reduceMxPathW, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at hr hrF
    try dsimp only [TState.regs]
    try simp only [PTX.next, PTX.V5.Cert.setReg_mk_toRegsOver, PTX.V5.Tactics.reduceInsReg,
      PTX.V5.Cert.next_mk, PTX.V5.Cert.skip_mk]
    all_goals simp only [PTX.V5.Cert.toRegsOver_cons, PTX.V5.Cert.toRegsOver_nil]
    all_goals simp (disch := omega) only [beq_eq_false_iff_ne.mpr, Bool.false_eq_true,
      ↓reduceIte]))

/-- A piece from a concrete state, as local steps. -/
private theorem mseg_steps {pc stop : Nat} {pcs : List Nat} {F G : List (Nat × Value)}
    (h : MSeg L g pc pcs F stop G) (ht : (pcs.all fun pc => (mxlook pc).isSome) = true)
    {t : TState} (hpc : t.pc = pc) (hsub : t.sub = 0) (hacc : t.acc = []) (hf : t.fault = none)
    (hF : Holds t.regs F) : ∃ t', run kernel asms L g (mxpath pcs).length t = some t' ∧
      t'.pc = stop ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧ Holds t'.regs G ∧
      ∀ r, r ∉ mxpathW pcs → r ∉ F.map Prod.fst → t'.regs r = t.regs r := by
  obtain ⟨pc0, regs, cf, sub, acc, fault⟩ := t
  simp only at hpc hsub hacc hf hF
  subst hpc hsub hacc hf
  obtain ⟨t', e, h1⟩ := h regs cf hF
  exact ⟨t', runPath_generic (mxpath_table ht) e, h1⟩


private theorem mx_mem_of_lookup : ∀ {l : List (Nat × Value)} {r : Nat} {v : Value},
    l.lookup r = some v → (r, v) ∈ l
  | [], _, _, h => by simp at h
  | (k, w) :: l, r, v, h => by
    by_cases hk : r = k
    · subst hk
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h; exact List.mem_cons_self
    · simp only [List.lookup, beq_false_of_ne hk] at h
      exact List.mem_cons_of_mem _ (mx_mem_of_lookup h)

/-! ## Generic helpers -/

private theorem mx_cast {n n' pc stop stop' : Nat} {dom dom' W : List Nat} {V V' : Nat → Value}
    {C : Prop} (h : StepsTo kernel asms L g n pc stop dom V dom' W V' C) (hn : n = n')
    (hs : stop = stop') : StepsTo kernel asms L g n' pc stop' dom V dom' W V' C := by
  subst hn hs; exact h

private theorem mx_agree {D dom : List Nat} {f f' : Nat → Value}
    (h1 : D.all (dom.contains ·) = true)
    (h2 : D.map f = D.map f') : ∀ r ∈ D, r ∈ dom ∧ f r = f' r := by
  intro r hr
  refine ⟨by simpa using List.all_eq_true.mp h1 r hr, ?_⟩
  induction D with
  | nil => exact absurd hr List.not_mem_nil
  | cons a D ih =>
    simp only [List.map_cons, List.cons.injEq] at h2
    simp only [List.all_cons, Bool.and_eq_true] at h1
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h2.1
    · exact ih h1.2 h2.2 hr

private theorem mx_range {pc n : Nat}
    (h : (List.range n).all (fun k => !Correction.segPcs.contains (pc + k)) = true) :
    ∀ k < n, pc + k ∉ Correction.segPcs := by
  intro k hk
  simpa using List.all_eq_true.mp h k (List.mem_range.mpr hk)

private theorem mx_codeB_of {pc : Nat} (it : RItem)
    (h : kernel.code[pc]? = some ⟨none, it.op⟩) :
    it.codeB kernel pc = true := by
  cases it with
  | fmax d a b c => cases c <;> simp [RItem.codeB, h, RItem.op, maxOp]
  | _ => simp [RItem.codeB, h, RItem.op]

private theorem mx_rCodeB_of : ∀ {pc : Nat} {items : List RItem},
    (List.range items.length).map (fun k => mxlook (pc + k)) =
      items.map (fun it => some ⟨none, it.op⟩) → rCodeB kernel pc items = true
  | _, [], _ => rfl
  | pc, it :: its, h => by
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.cons.injEq, Nat.add_zero] at h
    simp only [rCodeB, mx_codeB_of it (mxlook_code h.1), Bool.true_and]
    refine mx_rCodeB_of ?_
    rw [← h.2]
    simp only [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

/-- A read run away from the segment sites as a stretch. -/
private theorem mx_rrun {pc : Nat} {dom : List Nat} {V : Nat → Value} {items : List RItem}
    (hc : (List.range items.length).map (fun k => mxlook (pc + k)) =
      items.map (fun it => some ⟨none, it.op⟩))
    (hrd : rReadsB dom items = true) (hq : rReq V items = true)
    (hvb : rVaryingB items = true)
    (hs : (List.range items.length).all (fun k => !Correction.segPcs.contains (pc + k)) = true) :
    StepsTo kernel asms L g items.length pc (pc + items.length) dom V (rWrites items ++ dom)
      (rWrites items) (rFinal V items) (rCond V items) :=
  stepsTo_rrun (mx_rCodeB_of hc) hrd hq hvb
    (fun it _ hm _ _ _ => asms_localRule_none (it.floatForm_none hm) it.approxForm_none)
    (fun k hk => segFreePc_of (mx_range hs k hk))
    (fun k hk s hs' => (ideal_decline (mx_range hs k hk) (by decide) s hs').1)
    (fun k hk s hs' => (ideal_decline (mx_range hs k hk) (by decide) s hs').2)

open Classical in
/-- A stretch, then local steps from its end to a state of the successor. -/
private theorem mx_postR {d d' : D} {e : Event} {u : TState} {n pc stop : Nat}
    {dom dom' W : List Nat} {V V' : Nat → Value} {C : Prop}
    (hs : StepsTo kernel asms L g n pc stop dom V dom' W V' C)
    (hpc : u.pc = pc) (hsub : u.sub = 0) (hacc : u.acc = []) (hf : u.fault = none)
    (hd : ∀ r ∈ dom, u.regs r = some (V r))
    (hnext : next L g d e = if C then some (some d') else none)
    (hat : ∀ t' : TState, t'.pc = stop → t'.sub = 0 → t'.acc = [] → t'.fault = none →
      (∀ r, r ∉ W → t'.regs r = u.regs r) → (∀ r ∈ dom', t'.regs r = some (V' r)) →
      C → ∃ t'', Relation.ReflTransGen (Tau kernel asms L g) t' t'' ∧ AtD L g d' t'')
    (hi : C → Inv L g d') : PostR L g d e u := by
  have h := hs u hpc hsub hacc hf hd
  by_cases hC : C
  · obtain ⟨t', hr, h1, h2, h3, h4, h5, h6⟩ := h.1 hC
    obtain ⟨t'', hr', hat'⟩ := hat t' h1 h2 h3 h4 h5 h6 hC
    exact .inl ⟨d', t'', by rw [hnext]; simp [hC], (run_rtg hr).trans hr', hat', hi hC⟩
  · exact .inr ⟨by rw [hnext]; simp [hC], h.2 hC⟩

private theorem mx_regsHold_of {t t' : TState} {l l0 G : List (Nat × Value)} {W : List Nat}
    (h0 : RegsHold t l0) (hG : Holds t'.regs G)
    (hfr : ∀ r, r ∉ W → t'.regs r = t.regs r)
    (hl : ∀ x ∈ l, x ∈ G ∨ (x.1 ∉ W ∧ x ∈ l0)) : RegsHold t' l := by
  refine regsHold_iff'.mpr fun x hx => ?_
  rcases hl x hx with h | ⟨h1, h2⟩
  · exact holds_mem hG h
  · rw [hfr _ h1]; exact regsHold_iff'.mp h0 x h2

private theorem mx_dom_frame {t t' : TState} {dom X Y : List Nat} {V : Nat → Value}
    (hd : ∀ r ∈ dom, t.regs r = some (V r))
    (hfr : ∀ r, r ∉ X → r ∉ Y → t'.regs r = t.regs r)
    (hx : dom.all (fun r => !X.contains r && !Y.contains r) = true) :
    ∀ r ∈ dom, t'.regs r = some (V r) := by
  intro r hr
  have := List.all_eq_true.mp hx r hr
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.contains_eq_mem,
    decide_eq_false_iff_not] at this
  rw [hfr r this.1 this.2, hd r hr]

private theorem mx_packs_fst (lp : Bool) (c : Fin 4) :
    (List.range 16).map (rPack lp c) = (ldPacks lp c.val).map Prod.fst := by
  rw [← (regs_ld lp c).2, List.map_map]
  rfl

/-! ## A loop tile's last wait (`ldW true 3`) -/

/-- The packs of a loop tile's four loads. -/
private def mx1Packs : List Nat :=
  (ldPacks true 0).map Prod.fst ++ (ldPacks true 1).map Prod.fst ++
    (ldPacks true 2).map Prod.fst ++ (ldPacks true 3).map Prod.fst

private def mx1D0 : List Nat :=
  ldRegs true 3 ++ [3932, 3902] ++ (ldPacks true 0).map Prod.fst ++
    (ldPacks true 1).map Prod.fst ++ (ldPacks true 2).map Prod.fst

private def mx1D1 : List Nat := [3932, 3902] ++ mx1Packs

private def mx1D2 : List Nat := [2386, 3932, 3902] ++ mx1Packs

private abbrev mx1V1 (L : Launch) (g : Nat) (d : D) : Nat → Value :=
  valueEx (valueOf L g d) (packVals (valueEx (valueOf L g d) []) (ldPacks true 3) ++ [])

private abbrev mx1V2 (L : Launch) (g : Nat) (d : D) : Nat → Value :=
  valueEx (valueOf L g d) (exMax1_2926 L d ++
    (packVals (valueEx (valueOf L g d) []) (ldPacks true 3) ++ []))

private theorem mx1_s1 (d : D) : StepsTo kernel asms L g 16 2780 2796 mx1D0 (valueOf L g d) mx1D1
    (oWrites (packItems (ldPacks true 3))) (mx1V1 L g d)
    (packsOk (valueOf L g d) (ldPacks true 3) = true) := by
  have h := stepsTo_orun (K := kernel) (A := asms) (L := L) (g := g) (pc := 2780)
    (dom := mx1D0) (V := valueOf L g d) (items := packItems (ldPacks true 3))
    (mx_oCodeB_of (by kernel_rfl)) (by decide +kernel) (oReq_packs _ _) (by decide +kernel)
    (orules_asms _ _ (by decide +kernel))
  exact mx_cast (h.weaken (mx_agree (by decide +kernel) (by kernel_rfl)) (fun _ h => h)
    (oCond_packs _ _ (by decide +kernel)).symm) (by decide +kernel) (by decide +kernel)

private theorem mx1_s2 (d : D) : StepsTo kernel asms L g 130 2796 2926 mx1D1 (mx1V1 L g d) mx1D2
    (rWrites readsMax1_2796) (mx1V2 L g d) (rCond (mx1V1 L g d) readsMax1_2796) := by
  have h := mx_rrun (L := L) (g := g) (pc := 2796) (dom := mx1D1) (V := mx1V1 L g d)
    (items := readsMax1_2796) (by kernel_rfl) (by decide +kernel) (by kernel_rfl)
    (by decide +kernel) (by decide +kernel)
  exact mx_cast (h.weaken (mx_agree (by decide +kernel) (by kernel_rfl)) (fun _ h => h)
    Iff.rfl) (by decide +kernel) (by decide +kernel)

private theorem mx1_s3 (d : D) : StepsTo kernel asms L g 9 2926 2935 mx1D2 (mx1V2 L g d)
    (oWrites max1T ++ mx1D2) (oWrites max1T) (oFinal (mx1V2 L g d) max1T)
    (oCond (mx1V2 L g d) max1T) :=
  mx_cast (stepsTo_orun (mx_oCodeB_of (by kernel_rfl)) (by decide +kernel) (by kernel_rfl)
    (by decide +kernel) (orules_asms _ _ (by decide +kernel))) (by decide +kernel)
    (by decide +kernel)

/-- A local integer stretch as a stretch of `StepsTo`, its written values on top of `V`. -/
private theorem mx_aseg {pc stop : Nat} {pcs : List Nat} {F G : List (Nat × Value)}
    (h : MSeg L g pc pcs F stop G) (ht : (pcs.all fun pc => (mxlook pc).isSome) = true)
    (hGF : ∀ x ∈ F, x ∈ G) {dom dom' : List Nat} {V : Nat → Value}
    (hF1 : (F.map Prod.fst).all (dom.contains ·) = true)
    (hF2 : (F.map Prod.fst).map V = F.map Prod.snd)
    (hD : dom'.all (fun r => (G.map Prod.fst).contains r ||
      (dom.contains r && !(mxpathW pcs).contains r)) = true) :
    StepsTo kernel asms L g (mxpath pcs).length pc stop dom V dom' (mxpathW pcs)
      (valueEx V G) True := by
  intro t hpc hsub hacc hf hd
  have hFv : ∀ x ∈ F, V x.1 = x.2 := by
    rw [List.map_map] at hF2
    exact List.map_inj_left.mp hF2
  have hFh : Holds t.regs F := by
    refine regsHold_iff.mp (regsHold_iff'.mpr fun x hx => ?_)
    have := List.all_eq_true.mp hF1 x.1 (List.mem_map.mpr ⟨x, hx, rfl⟩)
    rw [hd x.1 (by simpa using this), hFv x hx]
  obtain ⟨t', hr, h1, h2, h3, h4, hG, hfr⟩ := mseg_steps h ht hpc hsub hacc hf hFh
  have hfr' : ∀ r, r ∉ mxpathW pcs → t'.regs r = t.regs r := by
    intro r hr
    by_cases hk : r ∈ F.map Prod.fst
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
      rw [holds_mem hG (hGF x hx), holds_mem hFh hx]
    · exact hfr r hr hk
  refine ⟨fun _ => ⟨t', hr, h1, h2, h3, h4, hfr', fun r hr => ?_⟩,
    fun h => absurd trivial h⟩
  have := List.all_eq_true.mp hD r hr
  by_cases hk : r ∈ G.map Prod.fst
  · obtain ⟨v, hv⟩ := lookup_isSome_of_mem hk
    rw [valueEx, hv, Option.getD_some]
    exact holds_mem hG (mx_mem_of_lookup hv)
  · simp only [hk, List.contains_eq_mem, decide_false, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at this
    rw [valueEx, lookup_none_of_not_mem hk, Option.getD_none, hfr' r this.2]
    exact hd r this.1

/-! ### `ldW true 3`: the stretch -/

private theorem mx1_steps (d : D) : StepsTo kernel asms L g (16 + (130 + 9)) 2780 2935 mx1D0
    (valueOf L g d) (oWrites max1T ++ mx1D2)
    (oWrites (packItems (ldPacks true 3)) ++ (rWrites readsMax1_2796 ++ oWrites max1T))
    (oFinal (mx1V2 L g d) max1T) (Max1Ok L g d) :=
  ((mx1_s1 d).comp ((mx1_s2 d).comp (mx1_s3 d))).weaken (fun _ hr => ⟨hr, rfl⟩)
    (fun _ h => h) Iff.rfl

private theorem mx1_in (d : D) :
    (ldRegs true 3).map (valueOf L g d) = (List.range 32).map (fun j => d.w (32 * 3 + j)) ∧
    valueOf L g d 3932 = d.m ∧ valueOf L g d 3902 = scaleV L ∧
    ((ldPacks true 0).map Prod.fst).map (valueOf L g d) = (List.range 16).map (packV d.w 0) ∧
    ((ldPacks true 1).map Prod.fst).map (valueOf L g d) = (List.range 16).map (packV d.w 1) ∧
    ((ldPacks true 2).map Prod.fst).map (valueOf L g d) = (List.range 16).map (packV d.w 2) :=
  ⟨by kernel_rfl, rfl, rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

private theorem mx1_out (d : D) :
    [512, 513, 2391].map (oFinal (mx1V2 L g d) max1T) = [mNV L d, alphaV L d, mExpV L d] := by
  kernel_rfl

private theorem mx1_packs_out (d : D) :
    ((ldPacks true 0).map Prod.fst).map (oFinal (mx1V2 L g d) max1T) =
      (List.range 16).map (packV d.w 0) ∧
    ((ldPacks true 1).map Prod.fst).map (oFinal (mx1V2 L g d) max1T) =
      (List.range 16).map (packV d.w 1) ∧
    ((ldPacks true 2).map Prod.fst).map (oFinal (mx1V2 L g d) max1T) =
      (List.range 16).map (packV d.w 2) ∧
    ((ldPacks true 3).map Prod.fst).map (oFinal (mx1V2 L g d) max1T) =
      (List.range 16).map (packV d.w 3) :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

/-- The address of the thread's statistics word. -/
private theorem mx1_addr (hpre : Pre P L mem0) :
    MSeg L g 2935 (List.range' 2935 4) [(nRow0, b32 (128 * stOf L g)), (nTid, b32 (tidOf L g)),
      (337, Prologue.sb L 0)] 2939
      [(2395, Prologue.sb L (4 * tidOf L g)), (337, Prologue.sb L 0)] := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hb := hpre.block
  mx_seg_run [] [stOf, tidOf, warpOf, hb]

/-- Close the entries of a successor's table: from the facts of the last piece, or the state's
table by the frame. -/
local macro "mx_cases" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [$ts,*, baseTbl, totTbl, loopTbl, tripLdTbl, tripTbl, ldAddrTbl_0, stAddrTbl_0,
    List.cons_append, List.nil_append, List.append_assoc, List.forall_mem_cons,
    List.forall_mem_nil, and_true, regs_base, regs_loop, regs_site, regs_addr]
  repeat' apply And.intro
  all_goals first
    | exact fun _ h => absurd h List.not_mem_nil
    | (refine Or.inl ?_; simp; done)
    | (refine Or.inr ⟨?_, ?_⟩
       · decide +kernel
       · simp [$ts,*, baseTbl, totTbl, loopTbl, tripLdTbl, regs_base, regs_loop, regs_site,
          regs_addr, statsIdx, tileIdx, Site.tile0])))

private theorem regTbl_mx1 (i tt : Nat) (w : Nat → Value) (m l : Value) :
    regTbl L g ⟨.ldW true 3, i, tt, w, m, l⟩ = baseTbl L g ++ totTbl L ++
      loopTbl L g ⟨.ldW true 3, i, tt, w, m, l⟩ ++
        (tripLdTbl L g ⟨.ldW true 3, i, tt, w, m, l⟩ ++ ldAddrTbl L g true 3 ++
          stAddrTbl L g true 0) := rfl

private theorem regTbl_mxA (i tt : Nat) (w : Nat → Value) (m l : Value) :
    regTbl L g ⟨.alphaSt, i, tt, w, m, l⟩ = baseTbl L g ++ totTbl L ++
      loopTbl L g ⟨.alphaSt, i, tt, w, m, l⟩ ++
        ([(rAlphaAddr, Prologue.sb L (4 * tidOf L g)), (rScaleT, scaleV L)] ++
          tripTbl L ⟨.alphaSt, i, tt, w, m, l⟩ ++
          [(rMExp, mExpV L ⟨.alphaSt, i, tt, w, m, l⟩)] ++ stAddrTbl L g true 0) := rfl

/-- The registers the stretch of `ldW true 3` and the address writes. -/
private def mx1W : List Nat :=
  (oWrites (packItems (ldPacks true 3)) ++ (rWrites readsMax1_2796 ++ oWrites max1T)) ++
    (mxpathW (List.range' 2935 4) ++ [2053, 2054, 337])

/-- The table of `alphaSt`, from the frame. -/
private theorem mx1_regs {t t2 : TState} {i tt : Nat} {w : Nat → Value} {m l : Value}
    (h0 : RegsHold t (regTbl L g ⟨.ldW true 3, i, tt, w, m, l⟩))
    (hG : Holds t2.regs ([(2395, Prologue.sb L (4 * tidOf L g)), (337, Prologue.sb L 0)] ++
      [(512, mNV L ⟨.alphaSt, i, tt, w, m, l⟩), (513, alphaV L ⟨.alphaSt, i, tt, w, m, l⟩),
        (2391, mExpV L ⟨.alphaSt, i, tt, w, m, l⟩)]))
    (hfr : ∀ r, r ∉ mx1W → t2.regs r = t.regs r) :
    RegsHold t2 (regTbl L g ⟨.alphaSt, i, tt, w, m, l⟩) :=
  mx_regsHold_of h0 hG hfr (by mx_cases [regTbl_mxA, regTbl_mx1])

/-- **A loop tile's last wait**: the packs of the last load's words, the row maximum and the
lazy rescale, then the address of the statistics word, to the store of `α`, when the words are
accepted (`Max1Ok`); otherwise the thread is dead. -/
private theorem step_ldW3_1 (hpre : Pre P L mem0) (d : D) (hs : d.site = .ldW true 3) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_ldWait (code_ld true 3) (wait_ld true 3) (by simp [Site.sub]) ?_
  intro t hat hi
  have hw8 := hi.warp
  have hfam := atD_fam hat
  rw [FamRegs] at hfam
  obtain ⟨hpack, hword⟩ := hfam
  let d0 : D := ⟨.ldW true 3, i, tt, w, m, l⟩
  obtain ⟨hv1, hv2, hv3, hv4, hv5, hv6⟩ := mx1_in (L := L) (g := g) d0
  refine mx_postR (d' := ⟨.alphaSt, i, tt, w, m, l⟩) (mx1_steps d0)
    (by simp [PTX.next, atD_pc hat]; rfl) rfl (by simpa [PTX.next] using atD_acc hat)
    (by simpa [PTX.next] using atD_fault hat) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [mx1D0, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ((((hr | rfl | rfl) | hr) | hr) | hr)
    · exact fam_dom (regs_ld true 3).1 hv1 (fun j hj => hword ⟨j, hj⟩) r hr
    · rw [hv2]; exact regv hat 3932 m
    · rw [hv3]; exact regv hat 3902 (scaleV L)
    · exact fam_dom (mx_packs_fst true 0) hv4 (fun j hj => hpack 0 (by decide) ⟨j, hj⟩) r hr
    · exact fam_dom (mx_packs_fst true 1) hv5 (fun j hj => hpack 1 (by decide) ⟨j, hj⟩) r hr
    · exact fam_dom (mx_packs_fst true 2) hv6 (fun j hj => hpack 2 (by decide) ⟨j, hj⟩) r hr
  · simp only [next]
    exact @if_congr _ _ _ (Classical.propDecidable _) (Classical.propDecidable _) _ _ _ _
      waitOk_max1 rfl rfl
  · intro t' h1 h2 h3 h4 hfr hdom _
    have hF : Holds t'.regs [(nRow0, b32 (128 * stOf L g)), (nTid, b32 (tidOf L g)),
        (337, Prologue.sb L 0)] := by
      refine ⟨?_, ?_, ?_, trivial⟩
      · rw [hfr _ (by decide +kernel)]; exact regv hat 2053 (b32 (128 * stOf L g))
      · rw [hfr _ (by decide +kernel)]; exact regv hat 2054 (b32 (tidOf L g))
      · rw [hfr _ (by decide +kernel)]; exact regv hat 337 (Prologue.sb L 0)
    obtain ⟨t2, hr2, h2pc, h2sub, h2acc, h2f, hG, hfr2⟩ :=
      mseg_steps (mx1_addr hpre) (by decide +kernel) h1 h2 h3 h4 hF
    have hd2 := mx_dom_frame (X := mxpathW (List.range' 2935 4))
      (Y := [2053, 2054, 337]) hdom hfr2 (by decide +kernel)
    obtain ⟨o1, o2, o3, o4⟩ := mx1_packs_out (L := L) (g := g) d0
    have ho := mx1_out (L := L) (g := g) d0
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ho
    refine ⟨t2, run_rtg hr2, h2pc, h2sub, h2acc, h2f, mx1_regs (atD_regs hat) ?_ ?_, ?_⟩
    · refine holds_append.mpr ⟨hG, ?_, ?_, ?_, trivial⟩
      · exact (hd2 512 (by decide)).trans (congrArg some ho.1)
      · exact (hd2 513 (by decide)).trans (congrArg some ho.2.1)
      · exact (hd2 2391 (by decide)).trans (congrArg some ho.2.2)
    · intro r hr
      rw [mx1W, List.mem_append, not_or] at hr
      have h2 := hr.2
      rw [List.mem_append, not_or] at h2
      rw [hfr2 r h2.1 h2.2, hfr r hr.1]
      rfl
    · intro c _ k
      rcases fin4_cases c with rfl | rfl | rfl | rfl
      · exact fam_out (mx_packs_fst true 0) o1 (by decide +kernel) hd2 k.val k.isLt
      · exact fam_out (mx_packs_fst true 1) o2 (by decide +kernel) hd2 k.val k.isLt
      · exact fam_out (mx_packs_fst true 2) o3 (by decide +kernel) hd2 k.val k.isLt
      · exact fam_out (mx_packs_fst true 3) o4 (by decide +kernel) hd2 k.val k.isLt
  · intro _
    exact inv_site hi rfl rfl rfl rfl rfl rfl (by simp) (by simp) (by simp)

/-! ## The first tile's last wait (`ldW false 3`) -/

/-- The trip count and the sequence length the column mask reads. -/
private abbrev mx0S (L : Launch) : List (Nat × Value) :=
  [(nTripsM1, b32 (trips L - 1)), (nSk, b32 (skOf L))]

private def mx0Packs : List Nat :=
  (ldPacks false 0).map Prod.fst ++ (ldPacks false 1).map Prod.fst ++
    (ldPacks false 2).map Prod.fst ++ (ldPacks false 3).map Prod.fst

private def mx0D0 : List Nat :=
  ldRegs false 3 ++ [404, 665] ++ (ldPacks false 0).map Prod.fst ++
    (ldPacks false 1).map Prod.fst ++ (ldPacks false 2).map Prod.fst

private def mx0D1 : List Nat := [1008, 1009, 1232] ++ mx0Packs
private def mx0D2 : List Nat := [1009, 1011, 1232] ++ halfRegs.take 32 ++ mx0Packs
private def mx0D3 : List Nat := [1009, 1013, 1232] ++ halfRegs.take 64 ++ mx0Packs
private def mx0D4 : List Nat := [1015] ++ halfRegs.take 96 ++ mx0Packs
private def mx0D5 : List Nat := [3932] ++ halfRegs

/-- The column mask of the first tile: all ones. -/
private theorem mx0_i1g (n : Nat) (hn : n < 2 ^ 24) :
    MSeg L g 1334 (List.range' 1334 7) [(nTripsM1, b32 n), (nSk, b32 (128 * (n + 1)))] 1341
      [(1008, ones32), (1009, ones32), (1232, cols128), (nTripsM1, b32 n),
        (nSk, b32 (128 * (n + 1)))] := by
  mx_seg_run [] []

/-- The column mask of the first tile: all ones. -/
private theorem mx0_i1 (hpre : Pre P L mem0) :
    MSeg L g 1334 (List.range' 1334 7) (mx0S L) 1341
      ([(1008, ones32), (1009, ones32), (1232, cols128)] ++ mx0S L) := by
  have hy : skOf L = 128 * (trips L - 1 + 1) := by
    have := trips_eq hpre; have := hpre.skDiv128; have := hpre.skPos; have := skOf_eq hpre
    omega
  have hn : trips L - 1 < 2 ^ 24 := by have := skOf_eq hpre ▸ hpre.skRange; omega
  have h := mx0_i1g (L := L) (g := g) (trips L - 1) hn
  rw [← hy] at h
  exact h

private theorem mx0_i2 : MSeg L g 1452 (List.range' 1452 3) [(1232, cols128), (1009, ones32)] 1455
    [(1011, ones32), (1009, ones32), (1232, cols128)] := by
  mx_seg_cst

private theorem mx0_i3 : MSeg L g 1566 (List.range' 1566 3) [(1232, cols128), (1009, ones32)] 1569
    [(1013, ones32), (1009, ones32), (1232, cols128)] := by
  mx_seg_cst

private theorem mx0_i4 : MSeg L g 1680 (List.range' 1680 3) [(1232, cols128), (1009, ones32)] 1683
    [(1015, ones32), (1232, cols128), (1009, ones32)] := by
  mx_seg_cst

private abbrev mx0V (L : Launch) (g : Nat) (d : D) (ex : List (Nat × Value)) : Nat → Value :=
  valueEx (valueOf L g d) ex

private theorem mx0_pk (d : D) : packsOk (mx0V L g d (mx0S L)) (ldPacks false 3) =
    packsOk (valueOf L g d) (ldPacks false 3) := by
  kernel_rfl

/-- The packs of the last load and the column mask. -/
private theorem mx0_p1 (hpre : Pre P L mem0) (d : D) : StepsTo kernel asms L g (16 + 7) 1318 1341
    mx0D0 (mx0V L g d (mx0S L)) mx0D1 (oWrites (packItems (ldPacks false 3)) ++
      mxpathW (List.range' 1334 7)) (mx0V L g d (exMax0_1341 L d))
    (packsOk (valueOf L g d) (ldPacks false 3) = true) := by
  have h1 := stepsTo_orun (K := kernel) (A := asms) (L := L) (g := g) (pc := 1318)
    (dom := mx0D0) (V := mx0V L g d (mx0S L)) (items := packItems (ldPacks false 3))
    (mx_oCodeB_of (by kernel_rfl)) (by decide +kernel) (oReq_packs _ _) (by decide +kernel)
    (orules_asms _ _ (by decide +kernel))
  have h2 := mx_aseg (mx0_i1 (g := g) hpre) (by decide +kernel) (by simp)
    (dom := oWrites (packItems (ldPacks false 3)) ++ mx0D0) (dom' := mx0D1)
    (V := oFinal (mx0V L g d (mx0S L)) (packItems (ldPacks false 3)))
    (by simp only [mx0S, List.map_cons, List.map_nil]; decide +kernel) (by kernel_rfl)
    (by simp only [mx0S, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
        decide +kernel)
  have hc := oCond_packs (ldPacks false 3) (mx0V L g d (mx0S L)) (by decide +kernel)
  have hp := mx0_pk (L := L) (g := g) d
  exact mx_cast (((mx_cast h1 rfl (stop' := 1334) (by decide +kernel)).comp h2).weaken
    (mx_agree (by decide +kernel) (by kernel_rfl)) (fun _ h => h)
    ⟨fun h => ⟨hc.mpr (hp.trans h), trivial⟩, fun h => hp.symm.trans (hc.mp h.1)⟩)
    (by decide +kernel) rfl

private theorem mx0_p2 (d : D) : StepsTo kernel asms L g (111 + 3) 1341 1455 mx0D1
    (mx0V L g d (exMax0_1341 L d)) mx0D2
    (rWrites readsMax0_1341 ++ mxpathW (List.range' 1452 3)) (mx0V L g d (exMax0_1455 L d))
    (rCond (mx0V L g d (exMax0_1341 L d)) readsMax0_1341) := by
  have h1 := mx_rrun (L := L) (g := g) (pc := 1341) (dom := mx0D1)
    (V := mx0V L g d (exMax0_1341 L d)) (items := readsMax0_1341) (by kernel_rfl)
    (by decide +kernel) (by kernel_rfl) (by decide +kernel) (by decide +kernel)
  have h2 := mx_aseg (mx0_i2 (L := L) (g := g)) (by decide +kernel) (by simp)
    (dom := rWrites readsMax0_1341 ++ mx0D1) (dom' := mx0D2)
    (V := rFinal (mx0V L g d (exMax0_1341 L d)) readsMax0_1341)
    (by decide +kernel) (by kernel_rfl) (by decide +kernel)
  exact mx_cast (((mx_cast h1 rfl (stop' := 1452) (by decide +kernel)).comp h2).weaken
    (mx_agree (by decide +kernel) (by kernel_rfl)) (fun _ h => h)
    ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩) (by decide +kernel) rfl

private theorem mx0_p3 (d : D) : StepsTo kernel asms L g (111 + 3) 1455 1569 mx0D2
    (mx0V L g d (exMax0_1455 L d)) mx0D3
    (rWrites readsMax0_1455 ++ mxpathW (List.range' 1566 3)) (mx0V L g d (exMax0_1569 L d))
    (rCond (mx0V L g d (exMax0_1455 L d)) readsMax0_1455) := by
  have h1 := mx_rrun (L := L) (g := g) (pc := 1455) (dom := mx0D2)
    (V := mx0V L g d (exMax0_1455 L d)) (items := readsMax0_1455) (by kernel_rfl)
    (by decide +kernel) (by kernel_rfl) (by decide +kernel) (by decide +kernel)
  have h2 := mx_aseg (mx0_i3 (L := L) (g := g)) (by decide +kernel) (by simp)
    (dom := rWrites readsMax0_1455 ++ mx0D2) (dom' := mx0D3)
    (V := rFinal (mx0V L g d (exMax0_1455 L d)) readsMax0_1455)
    (by decide +kernel) (by kernel_rfl) (by decide +kernel)
  exact mx_cast (((mx_cast h1 rfl (stop' := 1566) (by decide +kernel)).comp h2).weaken
    (mx_agree (by decide +kernel) (by kernel_rfl)) (fun _ h => h)
    ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩) (by decide +kernel) rfl

private theorem mx0_p4 (d : D) : StepsTo kernel asms L g (111 + 3) 1569 1683 mx0D3
    (mx0V L g d (exMax0_1569 L d)) mx0D4
    (rWrites readsMax0_1569 ++ mxpathW (List.range' 1680 3)) (mx0V L g d (exMax0_1683 L d))
    (rCond (mx0V L g d (exMax0_1569 L d)) readsMax0_1569) := by
  have h1 := mx_rrun (L := L) (g := g) (pc := 1569) (dom := mx0D3)
    (V := mx0V L g d (exMax0_1569 L d)) (items := readsMax0_1569) (by kernel_rfl)
    (by decide +kernel) (by kernel_rfl) (by decide +kernel) (by decide +kernel)
  have h2 := mx_aseg (mx0_i4 (L := L) (g := g)) (by decide +kernel) (by simp)
    (dom := rWrites readsMax0_1569 ++ mx0D3) (dom' := mx0D4)
    (V := rFinal (mx0V L g d (exMax0_1569 L d)) readsMax0_1569)
    (by decide +kernel) (by kernel_rfl) (by decide +kernel)
  exact mx_cast (((mx_cast h1 rfl (stop' := 1680) (by decide +kernel)).comp h2).weaken
    (mx_agree (by decide +kernel) (by kernel_rfl)) (fun _ h => h)
    ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩) (by decide +kernel) rfl

private theorem mx0_p5 (d : D) : StepsTo kernel asms L g 177 1683 1860 mx0D4
    (mx0V L g d (exMax0_1683 L d)) mx0D5 (rWrites readsMax0_1683)
    (mx0V L g d (exMax0_1860 L d ++ exMax0_1683 L d))
    (rCond (mx0V L g d (exMax0_1683 L d)) readsMax0_1683) := by
  have h1 := mx_rrun (L := L) (g := g) (pc := 1683) (dom := mx0D4)
    (V := mx0V L g d (exMax0_1683 L d)) (items := readsMax0_1683) (by kernel_rfl)
    (by decide +kernel) (by kernel_rfl) (by decide +kernel) (by decide +kernel)
  exact mx_cast (h1.weaken (mx_agree (by decide +kernel) (by kernel_rfl)) (fun _ h => h)
    Iff.rfl) (by decide +kernel) (by decide +kernel)

private theorem mx0_p6 (d : D) : StepsTo kernel asms L g 2 1860 1862 mx0D5
    (mx0V L g d (exMax0_1860 L d ++ exMax0_1683 L d)) (oWrites max0T ++ mx0D5) (oWrites max0T)
    (oFinal (mx0V L g d (exMax0_1860 L d ++ exMax0_1683 L d)) max0T)
    (oCond (mx0V L g d (exMax0_1860 L d ++ exMax0_1683 L d)) max0T) :=
  mx_cast (stepsTo_orun (mx_oCodeB_of (by kernel_rfl)) (by decide +kernel) (by kernel_rfl)
    (by decide +kernel) (orules_asms _ _ (by decide +kernel))) (by decide +kernel)
    (by decide +kernel)

/-- The registers the stretch of `ldW false 3` writes. -/
private def mx0W : List Nat :=
  (oWrites (packItems (ldPacks false 3)) ++ mxpathW (List.range' 1334 7)) ++
    ((rWrites readsMax0_1341 ++ mxpathW (List.range' 1452 3)) ++
      ((rWrites readsMax0_1455 ++ mxpathW (List.range' 1566 3)) ++
        ((rWrites readsMax0_1569 ++ mxpathW (List.range' 1680 3)) ++
          (rWrites readsMax0_1683 ++ oWrites max0T))))

private theorem mx0_steps (hpre : Pre P L mem0) (d : D) :
    StepsTo kernel asms L g ((16 + 7) + ((111 + 3) + ((111 + 3) + ((111 + 3) + (177 + 2)))))
      1318 1862 mx0D0 (mx0V L g d (mx0S L)) (oWrites max0T ++ mx0D5) mx0W
      (oFinal (mx0V L g d (exMax0_1860 L d ++ exMax0_1683 L d)) max0T) (Max0Ok L g d) :=
  ((mx0_p1 hpre d).comp ((mx0_p2 d).comp ((mx0_p3 d).comp ((mx0_p4 d).comp
    ((mx0_p5 d).comp (mx0_p6 d)))))).weaken (fun _ hr => ⟨hr, rfl⟩) (fun _ h => h) Iff.rfl

private theorem mx0_in (d : D) :
    (ldRegs false 3).map (mx0V L g d (mx0S L)) =
      (List.range 32).map (fun j => d.w (32 * 3 + j)) ∧
    mx0V L g d (mx0S L) 404 = b32 (trips L - 1) ∧ mx0V L g d (mx0S L) 665 = b32 (skOf L) ∧
    ((ldPacks false 0).map Prod.fst).map (mx0V L g d (mx0S L)) =
      (List.range 16).map (packV d.w 0) ∧
    ((ldPacks false 1).map Prod.fst).map (mx0V L g d (mx0S L)) =
      (List.range 16).map (packV d.w 1) ∧
    ((ldPacks false 2).map Prod.fst).map (mx0V L g d (mx0S L)) =
      (List.range 16).map (packV d.w 2) :=
  ⟨by kernel_rfl, rfl, rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

private theorem mx0_out (d : D) :
    [3932, 1682].map (oFinal (mx0V L g d (exMax0_1860 L d ++ exMax0_1683 L d)) max0T) =
      [rmax0V d.w, mSel (rmax0V d.w)] := by
  kernel_rfl

private theorem mx0_half (d : D) :
    halfRegs.map (oFinal (mx0V L g d (exMax0_1860 L d ++ exMax0_1683 L d)) max0T) =
      (List.range 128).map (half d.w) := by
  kernel_rfl

private theorem regTbl_mx0 (i tt : Nat) (w : Nat → Value) (m l : Value) :
    regTbl L g ⟨.ldW false 3, i, tt, w, m, l⟩ = baseTbl L g ++ totTbl L ++
      loopTbl L g ⟨.ldW false 3, i, tt, w, m, l⟩ ++
        (ldAddrTbl L g false 3 ++ stAddrTbl L g false 0) := rfl

private theorem regTbl_mxG (i tt : Nat) (w : Nat → Value) (m l : Value) :
    regTbl L g ⟨.gen 0, i, tt, w, m, l⟩ = baseTbl L g ++ totTbl L ++
      loopTbl L g ⟨.gen 0, i, tt, w, m, l⟩ ++ ([(rMax, m), (rMSel, mSel m)] ++
        stAddrTbl L g false 0) := rfl

/-- The table of the named barrier `gen 0`, from the frame. -/
private theorem mx0_regs {t t2 : TState} {i tt : Nat} {w : Nat → Value} {m l : Value}
    (h0 : RegsHold t (regTbl L g ⟨.ldW false 3, i, tt, w, m, l⟩))
    (hG : Holds t2.regs [(3932, rmax0V w), (1682, mSel (rmax0V w))])
    (hfr : ∀ r, r ∉ mx0W → t2.regs r = t.regs r) :
    RegsHold t2 (regTbl L g ⟨.gen 0, i, tt, half w, rmax0V w, l⟩) :=
  mx_regsHold_of h0 hG hfr (by mx_cases [regTbl_mxG, regTbl_mx0])

/-- **The first tile's last wait**: the packs of the last load's words, the column mask, the
selected halves, the row maximum `rmax0V` and its test against `-∞`, to the named barrier
`gen 0`, when the words are accepted (`Max0Ok`); otherwise the thread is dead. -/
private theorem step_ldW3_0 (hpre : Pre P L mem0) (d : D) (hs : d.site = .ldW false 3) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_ldWait (code_ld false 3) (wait_ld false 3) (by simp [Site.sub]) ?_
  intro t hat hi
  have hfam := atD_fam hat
  rw [FamRegs] at hfam
  obtain ⟨hpack, hword⟩ := hfam
  let d0 : D := ⟨.ldW false 3, i, tt, w, m, l⟩
  obtain ⟨hv1, hv2, hv3, hv4, hv5, hv6⟩ := mx0_in (L := L) (g := g) d0
  refine postR_of_stepsTo (d' := ⟨.gen 0, i, tt, half w, rmax0V w, l⟩) (mx0_steps hpre d0)
    (by simp [PTX.next, atD_pc hat]; rfl) rfl (by simpa [PTX.next] using atD_acc hat)
    (by simpa [PTX.next] using atD_fault hat) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [mx0D0, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ((((hr | rfl | rfl) | hr) | hr) | hr)
    · exact fam_dom (regs_ld false 3).1 hv1 (fun j hj => hword ⟨j, hj⟩) r hr
    · rw [hv2]; exact regv hat 404 (b32 (trips L - 1))
    · rw [hv3]; exact regv hat 665 (b32 (skOf L))
    · exact fam_dom (mx_packs_fst false 0) hv4 (fun j hj => hpack 0 (by decide) ⟨j, hj⟩) r hr
    · exact fam_dom (mx_packs_fst false 1) hv5 (fun j hj => hpack 1 (by decide) ⟨j, hj⟩) r hr
    · exact fam_dom (mx_packs_fst false 2) hv6 (fun j hj => hpack 2 (by decide) ⟨j, hj⟩) r hr
  · simp only [next]
    exact @if_congr _ _ _ (Classical.propDecidable _) (Classical.propDecidable _) _ _ _ _
      waitOk_max0 rfl rfl
  · intro t' h1 h2 h3 h4 hfr hdom _
    have ho := mx0_out (L := L) (g := g) d0
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ho
    refine ⟨by rw [h1]; rfl, h2, h3, h4, mx0_regs (atD_regs hat) ?_ (fun r hr => hfr r hr), ?_⟩
    · exact ⟨(hdom 3932 (by decide)).trans (congrArg some ho.1),
        (hdom 1682 (by decide)).trans (congrArg some ho.2), trivial⟩
    · exact fun j => fam_out regs_fam.1 (mx0_half d0) (by decide +kernel) hdom j.val j.isLt
  · intro _
    exact inv_site hi rfl rfl rfl rfl rfl rfl (by simp) (by simp) (by simp)

/-! ## The steps and the entry -/

/-- **Every softmax state steps**: each site fires its event and runs to its successor, or the
thread is dead. -/
theorem steps (hpre : Pre P L mem0) (hg : g < L.threads) : ∀ d, (machine L g).StepAt d := by
  rintro ⟨s, i, tt, w, m, l⟩
  cases s with
  | setMaxReg => exact step_setMaxReg _ rfl
  | bar0 => exact step_bar0 hpre hg _ rfl
  | statsW k =>
    rcases fin4_cases k with rfl | rfl | rfl | rfl
    · exact step_statsW0 hpre _ rfl
    · exact step_statsW1 hpre _ rfl
    · exact step_statsW2 hpre _ rfl
    · exact step_statsW3 _ rfl
  | sW lp =>
    cases lp
    · exact step_sW0 _ rfl
    · exact step_sW1 _ rfl
  | ld lp c =>
    cases lp
    · exact step_ld0 c _ rfl
    · exact step_ld1 c _ rfl
  | ldW lp c =>
    rcases fin4_cases c with rfl | rfl | rfl | rfl
    · exact step_ldW_lt_all lp 0 (by decide) _ rfl
    · exact step_ldW_lt_all lp 1 (by decide) _ rfl
    · exact step_ldW_lt_all lp 2 (by decide) _ rfl
    · cases lp
      · exact step_ldW3_0 hpre _ rfl
      · exact step_ldW3_1 hpre _ rfl
  | alphaSt => exact step_alphaSt hpre _ rfl
  | gen j =>
    rcases fin3_cases j with rfl | rfl | rfl
    · exact step_gen0 _ rfl
    · exact step_gen1 _ rfl
    · exact step_gen2 hpre _ rfl
  | pst lp c =>
    cases lp <;> rcases fin4_cases c with rfl | rfl | rfl | rfl
    · exact step_pst0_0 _ rfl
    · exact step_pst1_0 _ rfl
    · exact step_pst2_0 _ rfl
    · exact step_pst3_0 _ rfl
    · exact step_pst0_1 _ rfl
    · exact step_pst1_1 _ rfl
    · exact step_pst2_1 _ rfl
    · exact step_pst3_1 _ rfl
  | pwait lp h =>
    cases lp <;> rcases fin2_cases h with rfl | rfl
    · exact step_pwait0_0 hpre _ rfl
    · exact step_pwait1_0 hpre _ rfl
    · exact step_pwait0_1 hpre _ rfl
    · exact step_pwait1_1 hpre _ rfl
  | pArr lp =>
    cases lp
    · exact step_pArr_0 _ rfl
    · exact step_pArr_1 _ rfl
  | warpBar lp =>
    cases lp
    · exact step_warpBar_0 hpre _ rfl
    · exact step_warpBar_1 hpre _ rfl
  | el lp =>
    cases lp
    · exact step_el_0 hpre _ rfl
    · exact step_el_1 hpre _ rfl
  | p2Arr lp =>
    cases lp
    · exact step_p2Arr_0 hpre _ rfl
    · exact step_p2Arr_1 hpre _ rfl
  | lSt => exact step_lSt hpre _ rfl
  | barEnd => exact step_barEnd _ rfl
  | exit => exact step_exit _ rfl

private theorem warp_softmax {w : Nat} (h : RoleKind.ofWarp w = .softmax) : w < 8 := by
  unfold RoleKind.ofWarp at h
  split_ifs at h
  simp_all

/-- **The softmax warps' entry**: the prologue's hand-off is a state of `start`. -/
theorem entry (_hpre : Pre P L mem0) (_hg : g < L.threads)
    (hw : RoleKind.ofWarp (warpOf L g) = .softmax) {t : TState} (he : Entry L g .softmax t) :
    (machine L g).AtD start t ∧ (machine L g).inv start := by
  have hb := he.base
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := regs_base
  refine ⟨⟨he.pc, he.sub, he.acc, he.fault, ?_, trivial⟩, ?_⟩
  · show RegsHold t (baseTbl L g ++ totTbl L)
    simp only [baseTbl, totTbl, List.cons_append, List.nil_append, RegsHold, h1, h2, h3, h4, h5,
      h6, h7, h8, h9, h10]
    exact ⟨hb.warp, hb.smem, hb.lead, hb.bar240, hb.sk, hb.bar256, hb.bar192, hb.bar272,
      hb.cluster, he.tot 3906 rfl, trivial⟩
  · refine ⟨warp_softmax hw, ?_, ?_, fun _ => ⟨rfl, rfl⟩, ?_, ?_, ?_, rfl⟩
    · intro h; simp [start, Site.inItem] at h
    · intro h; simp [start] at h
    · intro h; simp [start, Site.tile0] at h
    · intro h; simp [start, Site.inTrip] at h
    · intro h; simp [start] at h

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

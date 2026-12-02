-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxDef
import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5Common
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

import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5ArithLoadsExp

public section

/-! # Softmax named-barrier exponentiation steps -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step Arith

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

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
theorem step_gen0 (d : D) (hs : d.site = .gen 0) :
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
theorem step_gen1 (d : D) (hs : d.site = .gen 1) :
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

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Correction.Machine
import Kernels.TmlFa4Fwd.Proof.Cert.Code15
import Kernels.TmlFa4Fwd.Proof.Cert.Code16
import Kernels.TmlFa4Fwd.Proof.Cert.Code17
import Kernels.TmlFa4Fwd.Proof.Correction.Base
import Lemmas.Flow.Step.SiteIte
import Std.Tactic.BVDecide.Normalize.Prop
import Kernels.TmlFa4Fwd.Proof.Ref.StepCorrection

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

local macro "corr_step" : tactic => `(tactic|
  site_step
    trans [succ, word32, real32, max32, scAt, D.mk', D.ite, afterTotal, loopHead, scanExit,
      passStart, afterTiles, enterRounds, roundEnd, afterVote, afterFinal, afterLse,
      PTX.Kernels.TmlFa4Fwd.Proof.Epilogue.loopOf,
      PTX.Kernels.TmlFa4Fwd.Proof.Epilogue.Scan.late,
      PTX.Kernels.TmlFa4Fwd.Proof.Epilogue.tlOf]
    seg_by (corr_seg) inv_by (corr_inv) guard_by (trivial))

private theorem stepAt_word_loop2 (hp : Pre p L m) (_hg : g < L.threads) (v : V) :
    (code p L g).StepAt ⟨.word .loop2, v, 0⟩ := by
  have hparams := params hp; corr_step

private theorem stepAt_down_loop2 (hp : Pre p L m) (_hg : g < L.threads) (v : V) :
    (code p L g).StepAt ⟨.down .loop2, v, 0⟩ := by
  have hparams := params hp; corr_step

private theorem stepAt_up_loop20 (hp : Pre p L m) (_hg : g < L.threads) (v : V) :
    (code p L g).StepAt ⟨.up .loop2 0, v, 0⟩ := by
  have hparams := params hp; corr_step

private theorem stepAt_up_loop21 (hp : Pre p L m) (_hg : g < L.threads) (v : V) :
    (code p L g).StepAt ⟨.up .loop2 1, v, 0⟩ := by
  have hparams := params hp; corr_step

private theorem stepAt_up_loop22 (hp : Pre p L m) (_hg : g < L.threads) (v : V) :
    (code p L g).StepAt ⟨.up .loop2 2, v, 0⟩ := by
  have hparams := params hp; corr_step

private theorem stepAt_up_loop23 (hp : Pre p L m) (_hg : g < L.threads) (v : V) :
    (code p L g).StepAt ⟨.up .loop2 3, v, 0⟩ := by
  have hparams := params hp; corr_step

private theorem stepAt_up_loop24 (hp : Pre p L m) (_hg : g < L.threads) (v : V) :
    (code p L g).StepAt ⟨.up .loop2 4, v, 0⟩ := by
  have hparams := params hp; corr_step

private theorem lands_total_loop2_f (hp : Pre p L m) (_hg : g < L.threads) (v : V) (x : BitVec 64)
    (hb : Epilogue.scmp .le .s (Epilogue.mad32 x (Epilogue.headsW p) v.sc.acc) (ctaR p L g) =
      false) :
    (code p L g).Lands ⟨.total .loop2, v, 0⟩ 9183
      ((7284, .bits 32 x) :: (code p L g).facts ⟨.total .loop2, v, 0⟩)
      (afterTotal p L g .loop2 ⟨.total .loop2, v, 0⟩ x) := by
  have hparams := params hp
  simp only [afterTotal, Epilogue.Scan.late, scAt, D.mk', D.ite, scanExit,
    hb, Bool.false_eq_true, ite_false]
  lands_auto (corr_seg) (corr_inv)

private theorem lands_total_loop2_tff (hp : Pre p L m) (_hg : g < L.threads) (v : V)
    (x : BitVec 64)
    (hb : Epilogue.scmp .le .s (Epilogue.mad32 x (Epilogue.headsW p) v.sc.acc) (ctaR p L g) =
      true)
    (hb2 : Epilogue.scmp .ge .s
      (Epilogue.addi (Epilogue.min32 (Epilogue.addi v.sc.grp 31) (Epilogue.batchOf p true)) 31)
      (Epilogue.batchOf p true) = false)
    (hb3 : Epilogue.scmp .gt .s
      (Epilogue.reqOf L g (Epilogue.min32 (Epilogue.addi v.sc.grp 31) (Epilogue.batchOf p true)))
      (Epilogue.batchOf p true) = false) :
    (code p L g).Lands ⟨.total .loop2, v, 0⟩ 9183
      ((7284, .bits 32 x) :: (code p L g).facts ⟨.total .loop2, v, 0⟩)
      (afterTotal p L g .loop2 ⟨.total .loop2, v, 0⟩ x) := by
  have hparams := params hp
  simp only [afterTotal, Epilogue.Scan.late, scAt, D.mk', D.ite, loopHead,
    Epilogue.loopOf, hb, hb2, hb3, Bool.false_eq_true, ite_false, ite_true]
  lands_auto (corr_seg) (corr_inv)

private theorem lands_total_loop2_tft (hp : Pre p L m) (_hg : g < L.threads) (v : V)
    (x : BitVec 64)
    (hb : Epilogue.scmp .le .s (Epilogue.mad32 x (Epilogue.headsW p) v.sc.acc) (ctaR p L g) =
      true)
    (hb2 : Epilogue.scmp .ge .s
      (Epilogue.addi (Epilogue.min32 (Epilogue.addi v.sc.grp 31) (Epilogue.batchOf p true)) 31)
      (Epilogue.batchOf p true) = false)
    (hb3 : Epilogue.scmp .gt .s
      (Epilogue.reqOf L g (Epilogue.min32 (Epilogue.addi v.sc.grp 31) (Epilogue.batchOf p true)))
      (Epilogue.batchOf p true) = true) :
    (code p L g).Lands ⟨.total .loop2, v, 0⟩ 9183
      ((7284, .bits 32 x) :: (code p L g).facts ⟨.total .loop2, v, 0⟩)
      (afterTotal p L g .loop2 ⟨.total .loop2, v, 0⟩ x) := by
  have hparams := params hp
  simp only [afterTotal, Epilogue.Scan.late, scAt, D.mk', D.ite, loopHead,
    Epilogue.loopOf, hb, hb2, hb3, Bool.false_eq_true, ite_false, ite_true]
  lands_auto (corr_seg) (corr_inv)

private theorem lands_total_loop2_ttf (hp : Pre p L m) (_hg : g < L.threads) (v : V)
    (x : BitVec 64)
    (hb : Epilogue.scmp .le .s (Epilogue.mad32 x (Epilogue.headsW p) v.sc.acc) (ctaR p L g) =
      true)
    (hb2 : Epilogue.scmp .ge .s
      (Epilogue.addi (Epilogue.min32 (Epilogue.addi v.sc.grp 31) (Epilogue.batchOf p true)) 31)
      (Epilogue.batchOf p true) = true)
    (hb3 : Epilogue.scmp .ge .s
      (Epilogue.min32
        (Epilogue.addi (Epilogue.min32 (Epilogue.addi v.sc.grp 31) (Epilogue.batchOf p true)) 31)
        (Epilogue.batchOf p true))
      (Epilogue.batchOf p true) = false) :
    (code p L g).Lands ⟨.total .loop2, v, 0⟩ 9183
      ((7284, .bits 32 x) :: (code p L g).facts ⟨.total .loop2, v, 0⟩)
      (afterTotal p L g .loop2 ⟨.total .loop2, v, 0⟩ x) := by
  have hparams := params hp
  simp only [afterTotal, Epilogue.Scan.late, scAt, D.mk', D.ite, loopHead, scanExit,
    hb, hb2, hb3, Bool.false_eq_true, ite_false, ite_true]
  lands_auto (corr_seg) (corr_inv)

private theorem lands_total_loop2_ttt (hp : Pre p L m) (_hg : g < L.threads) (v : V)
    (x : BitVec 64)
    (hb : Epilogue.scmp .le .s (Epilogue.mad32 x (Epilogue.headsW p) v.sc.acc) (ctaR p L g) =
      true)
    (hb2 : Epilogue.scmp .ge .s
      (Epilogue.addi (Epilogue.min32 (Epilogue.addi v.sc.grp 31) (Epilogue.batchOf p true)) 31)
      (Epilogue.batchOf p true) = true)
    (hb3 : Epilogue.scmp .ge .s
      (Epilogue.min32
        (Epilogue.addi (Epilogue.min32 (Epilogue.addi v.sc.grp 31) (Epilogue.batchOf p true)) 31)
        (Epilogue.batchOf p true))
      (Epilogue.batchOf p true) = true) :
    (code p L g).Lands ⟨.total .loop2, v, 0⟩ 9183
      ((7284, .bits 32 x) :: (code p L g).facts ⟨.total .loop2, v, 0⟩)
      (afterTotal p L g .loop2 ⟨.total .loop2, v, 0⟩ x) := by
  have hparams := params hp
  simp only [afterTotal, Epilogue.Scan.late, scAt, D.mk', D.ite, loopHead, scanExit,
    hb, hb2, hb3, ite_true]
  lands_auto (corr_seg) (corr_inv)

private theorem stepAt_total_loop2 (hp : Pre p L m) (hg : g < L.threads) (v : V) :
    (code p L g).StepAt ⟨.total .loop2, v, 0⟩ := by
  refine PTX.Flow.Code.StepAt.of (by site_event (trivial)) ?_
  refine' PTX.Flow.Code.step_shfl_sel
    (nv := fun recv => word32 recv (afterTotal p L g .loop2 ⟨.total .loop2, v, 0⟩))
    ?hc ?hr ?hn rfl rfl ?hnn ?hl
  case hc => code_lookup
  case hr => fact_free
  case hn => intro _ _ _ _ _ _; rfl
  case hnn => intro rv; unfold word32; (repeat' split) <;> simp
  case hl =>
    intro rv d' hnv
    unfold word32 at hnv
    split at hnv
    · rename_i x
      have hd := Option.some.inj (Option.some.inj hnv)
      subst hd
      cases hb : Epilogue.scmp .le .s (Epilogue.mad32 x (Epilogue.headsW p) v.sc.acc) (ctaR p L g)
      · exact lands_total_loop2_f hp hg v x hb
      · cases hb2 : Epilogue.scmp .ge .s
            (Epilogue.addi (Epilogue.min32 (Epilogue.addi v.sc.grp 31)
              (Epilogue.batchOf p true)) 31)
            (Epilogue.batchOf p true)
        · cases hb3 : Epilogue.scmp .gt .s
              (Epilogue.reqOf L g
                (Epilogue.min32 (Epilogue.addi v.sc.grp 31) (Epilogue.batchOf p true)))
              (Epilogue.batchOf p true)
          · exact lands_total_loop2_tff hp hg v x hb hb2 hb3
          · exact lands_total_loop2_tft hp hg v x hb hb2 hb3
        · cases hb3 : Epilogue.scmp .ge .s
              (Epilogue.min32
                (Epilogue.addi (Epilogue.min32 (Epilogue.addi v.sc.grp 31)
                  (Epilogue.batchOf p true)) 31)
                (Epilogue.batchOf p true))
              (Epilogue.batchOf p true)
          · exact lands_total_loop2_ttf hp hg v x hb hb2 hb3
          · exact lands_total_loop2_ttt hp hg v x hb hb2 hb3
    · simp at hnv

theorem stepAt_scan_loop2 (hp : Pre p L m) (hg : g < L.threads) (d : D) (hk : d.k = 0)
    (hs : d.site = .word .loop2 ∨ d.site = .down .loop2 ∨
      (∃ j, d.site = .up .loop2 j) ∨ d.site = .total .loop2) :
    (code p L g).StepAt d := by
  obtain ⟨s, v, k⟩ := d
  cases hk
  rcases hs with rfl | rfl | ⟨j, rfl⟩ | rfl
  · exact stepAt_word_loop2 hp hg v
  · exact stepAt_down_loop2 hp hg v
  · fin_cases j
    · exact stepAt_up_loop20 hp hg v
    · exact stepAt_up_loop21 hp hg v
    · exact stepAt_up_loop22 hp hg v
    · exact stepAt_up_loop23 hp hg v
    · exact stepAt_up_loop24 hp hg v
  · exact stepAt_total_loop2 hp hg v

end
end PTX.Kernels.TmlFa4Fwd.Proof.Correction

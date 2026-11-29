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

private theorem stepAt_word_first (hp : Pre p L m) (_hg : g < L.threads) (v : V) :
    (code p L g).StepAt ⟨.word .first, v, 0⟩ := by
  have hparams := params hp; corr_step

private theorem stepAt_down_first (hp : Pre p L m) (_hg : g < L.threads) (v : V) :
    (code p L g).StepAt ⟨.down .first, v, 0⟩ := by
  have hparams := params hp; corr_step

private theorem stepAt_up_first0 (hp : Pre p L m) (_hg : g < L.threads) (v : V) :
    (code p L g).StepAt ⟨.up .first 0, v, 0⟩ := by
  have hparams := params hp; corr_step

private theorem stepAt_up_first1 (hp : Pre p L m) (_hg : g < L.threads) (v : V) :
    (code p L g).StepAt ⟨.up .first 1, v, 0⟩ := by
  have hparams := params hp; corr_step

private theorem stepAt_up_first2 (hp : Pre p L m) (_hg : g < L.threads) (v : V) :
    (code p L g).StepAt ⟨.up .first 2, v, 0⟩ := by
  have hparams := params hp; corr_step

private theorem stepAt_up_first3 (hp : Pre p L m) (_hg : g < L.threads) (v : V) :
    (code p L g).StepAt ⟨.up .first 3, v, 0⟩ := by
  have hparams := params hp; corr_step

private theorem stepAt_up_first4 (hp : Pre p L m) (_hg : g < L.threads) (v : V) :
    (code p L g).StepAt ⟨.up .first 4, v, 0⟩ := by
  have hparams := params hp; corr_step

private theorem lands_total_first_ff (hp : Pre p L m) (_hg : g < L.threads) (v : V) (x : BitVec 64)
    (hb : Epilogue.scmp .gt .s (Epilogue.mul32 x (Epilogue.headsW p)) (ctaR p L g) = false)
    (hb2 : Epilogue.scmp .ge .s (Epilogue.addi (Epilogue.i32 0) 31) (Epilogue.batchOf p false) =
      false) :
    (code p L g).Lands ⟨.total .first, v, 0⟩ 7802
      ((7272, .bits 32 x) :: (code p L g).facts ⟨.total .first, v, 0⟩)
      (afterTotal p L g .first ⟨.total .first, v, 0⟩ x) := by
  have hparams := params hp
  simp only [afterTotal, Epilogue.Scan.late, scAt, D.mk', D.ite, loopHead,
    Epilogue.loopOf, hb, hb2, Bool.false_eq_true, ite_false]
  lands_auto (corr_seg) (corr_inv)

private theorem lands_total_first_ft (hp : Pre p L m) (_hg : g < L.threads) (v : V) (x : BitVec 64)
    (hb : Epilogue.scmp .gt .s (Epilogue.mul32 x (Epilogue.headsW p)) (ctaR p L g) = false)
    (hb2 : Epilogue.scmp .ge .s (Epilogue.addi (Epilogue.i32 0) 31) (Epilogue.batchOf p false) =
      true) :
    (code p L g).Lands ⟨.total .first, v, 0⟩ 7802
      ((7272, .bits 32 x) :: (code p L g).facts ⟨.total .first, v, 0⟩)
      (afterTotal p L g .first ⟨.total .first, v, 0⟩ x) := by
  have hparams := params hp
  simp only [afterTotal, Epilogue.Scan.late, scAt, D.mk', D.ite, loopHead, scanExit,
    hb, hb2, Bool.false_eq_true, ite_false, ite_true]
  lands_auto (corr_seg) (corr_inv)

private theorem lands_total_first_t (hp : Pre p L m) (_hg : g < L.threads) (v : V) (x : BitVec 64)
    (hb : Epilogue.scmp .gt .s (Epilogue.mul32 x (Epilogue.headsW p)) (ctaR p L g) = true) :
    (code p L g).Lands ⟨.total .first, v, 0⟩ 7802
      ((7272, .bits 32 x) :: (code p L g).facts ⟨.total .first, v, 0⟩)
      (afterTotal p L g .first ⟨.total .first, v, 0⟩ x) := by
  have hparams := params hp
  simp only [afterTotal, Epilogue.Scan.late, scAt, D.mk', D.ite, scanExit, hb, ite_true]
  lands_auto (corr_seg) (corr_inv)

private theorem stepAt_total_first (hp : Pre p L m) (hg : g < L.threads) (v : V) :
    (code p L g).StepAt ⟨.total .first, v, 0⟩ := by
  refine PTX.Flow.Code.StepAt.of (by site_event (trivial)) ?_
  refine' PTX.Flow.Code.step_shfl_sel
    (nv := fun recv => word32 recv (afterTotal p L g .first ⟨.total .first, v, 0⟩))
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
      cases hb : Epilogue.scmp .gt .s (Epilogue.mul32 x (Epilogue.headsW p)) (ctaR p L g)
      · cases hb2 : Epilogue.scmp .ge .s (Epilogue.addi (Epilogue.i32 0) 31)
            (Epilogue.batchOf p false)
        · exact lands_total_first_ff hp hg v x hb hb2
        · exact lands_total_first_ft hp hg v x hb hb2
      · exact lands_total_first_t hp hg v x hb
    · simp at hnv

theorem stepAt_scan_first (hp : Pre p L m) (hg : g < L.threads) (d : D) (hk : d.k = 0)
    (hs : d.site = .word .first ∨ d.site = .down .first ∨
      (∃ j, d.site = .up .first j) ∨ d.site = .total .first) :
    (code p L g).StepAt d := by
  obtain ⟨s, v, k⟩ := d
  cases hk
  rcases hs with rfl | rfl | ⟨j, rfl⟩ | rfl
  · exact stepAt_word_first hp hg v
  · exact stepAt_down_first hp hg v
  · fin_cases j
    · exact stepAt_up_first0 hp hg v
    · exact stepAt_up_first1 hp hg v
    · exact stepAt_up_first2 hp hg v
    · exact stepAt_up_first3 hp hg v
    · exact stepAt_up_first4 hp hg v
  · exact stepAt_total_first hp hg v

end
end PTX.Kernels.TmlFa4Fwd.Proof.Correction

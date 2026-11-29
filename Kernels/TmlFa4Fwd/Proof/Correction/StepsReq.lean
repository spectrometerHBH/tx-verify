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

private theorem stepAt_q0 (hp : Pre p L m) (_hg : g < L.threads) (v : V) :
    (code p L g).StepAt ⟨.q0, v, 0⟩ := by
  have hparams := params hp
  corr_step

private theorem stepAt_q1 (hp : Pre p L m) (_hg : g < L.threads) (v : V) :
    (code p L g).StepAt ⟨.q1, v, 0⟩ := by
  have hparams := params hp
  corr_step

private theorem stepAt_uk (hp : Pre p L m) (_hg : g < L.threads) (v : V) :
    (code p L g).StepAt ⟨.uk, v, 0⟩ := by
  have hparams := params hp
  corr_step

private theorem stepAt_nb0 (hp : Pre p L m) (_hg : g < L.threads) (v : V) :
    (code p L g).StepAt ⟨.nb 0, v, 0⟩ := by
  have hparams := params hp
  corr_step

private theorem stepAt_nb1_f (hp : Pre p L m) (_hg : g < L.threads) (v : V)
    (hb : Epilogue.scmpi .lt .s (blocks p L g v) 2 = false) :
    (code p L g).StepAt ⟨.nb 1, v, 0⟩ := by
  have hparams := params hp
  site_step
    trans [succ, word32, real32, max32, scAt, D.mk', D.ite, afterTotal, loopHead, scanExit,
      passStart, afterTiles, enterRounds, roundEnd, afterVote, afterFinal, afterLse,
      PTX.Kernels.TmlFa4Fwd.Proof.Epilogue.loopOf,
      PTX.Kernels.TmlFa4Fwd.Proof.Epilogue.Scan.late,
      PTX.Kernels.TmlFa4Fwd.Proof.Epilogue.tlOf, hb, Bool.false_eq_true, ite_false]
    seg_by (corr_seg) inv_by (corr_inv) guard_by (trivial)

private theorem stepAt_nb1_t (hp : Pre p L m) (_hg : g < L.threads) (v : V)
    (hb : Epilogue.scmpi .lt .s (blocks p L g v) 2 = true) :
    (code p L g).StepAt ⟨.nb 1, v, 0⟩ := by
  have hparams := params hp
  site_step
    trans [succ, word32, real32, max32, scAt, D.mk', D.ite, afterTotal, loopHead, scanExit,
      passStart, afterTiles, enterRounds, roundEnd, afterVote, afterFinal, afterLse,
      PTX.Kernels.TmlFa4Fwd.Proof.Epilogue.loopOf,
      PTX.Kernels.TmlFa4Fwd.Proof.Epilogue.Scan.late,
      PTX.Kernels.TmlFa4Fwd.Proof.Epilogue.tlOf, hb, ite_true]
    seg_by (corr_seg) inv_by (corr_inv) guard_by (trivial)

private theorem stepAt_nb1 (hp : Pre p L m) (hg : g < L.threads) (v : V) :
    (code p L g).StepAt ⟨.nb 1, v, 0⟩ := by
  cases hb : Epilogue.scmpi .lt .s (blocks p L g v) 2
  · exact stepAt_nb1_f hp hg v hb
  · exact stepAt_nb1_t hp hg v hb

private theorem stepAt_free (hp : Pre p L m) (_hg : g < L.threads) (v : V) :
    (code p L g).StepAt ⟨.free, v, 0⟩ := by
  have hparams := params hp
  corr_step

theorem stepAt_req (hp : Pre p L m) (hg : g < L.threads) (d : D) (hk : d.k = 0)
    (hs : d.site = .q0 ∨ d.site = .q1 ∨ d.site = .uk ∨
      (∃ k, d.site = .nb k) ∨ d.site = .free) :
    (code p L g).StepAt d := by
  obtain ⟨s, v, k⟩ := d
  cases hk
  rcases hs with rfl | rfl | rfl | ⟨j, rfl⟩ | rfl
  · exact stepAt_q0 hp hg v
  · exact stepAt_q1 hp hg v
  · exact stepAt_uk hp hg v
  · fin_cases j
    · exact stepAt_nb0 hp hg v
    · exact stepAt_nb1 hp hg v
  · exact stepAt_free hp hg v

end
end PTX.Kernels.TmlFa4Fwd.Proof.Correction

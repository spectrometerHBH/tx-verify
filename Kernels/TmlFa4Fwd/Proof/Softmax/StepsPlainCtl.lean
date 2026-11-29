-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Softmax.Data
import Kernels.TmlFa4Fwd.Proof.Cert.Code6
import Kernels.TmlFa4Fwd.Proof.Cert.Code7
import Kernels.TmlFa4Fwd.Proof.Cert.Code8
import Kernels.TmlFa4Fwd.Proof.Cert.Code9
import Kernels.TmlFa4Fwd.Proof.Cert.Code10
import Kernels.TmlFa4Fwd.Proof.Cert.Code11
import Kernels.TmlFa4Fwd.Proof.Cert.Code12
import Kernels.TmlFa4Fwd.Proof.Cert.Code13
import Kernels.TmlFa4Fwd.Proof.Cert.Code14
import Kernels.TmlFa4Fwd.Proof.Cert.Code15
import Kernels.TmlFa4Fwd.Proof.Cert.Code17
import Kernels.TmlFa4Fwd.Assumptions.Transparency
import Kernels.TmlFa4Fwd.Proof.Softmax.Base
import Lemmas.Flow.Step.TcSteps
import Std.Tactic.BVDecide.Normalize.Prop
import Kernels.TmlFa4Fwd.Proof.Ref.StepSoftmax

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

theorem stepAt_plain_ctl (hp : Pre p L m) (_hg : g < L.threads) (d : D)
    (hk : d.k = 0) (ha : d.acc = [])
    (hs : d.site = .ws .plain ∨ d.site = .stat true) :
    (codeD p L g).StepAt d := by
  have hparams := params hp
  obtain ⟨s, ⟨sc, ukw, nb, bt, bpar, spar, ppar, pl, sv, bk, br, mf, mr, rs⟩, k, acc⟩ := d
  cases hk; cases ha
  -- the plain round's table states its values per kind of the maximum before the round
  cases mf
  · soft_sites s
  · soft_sites s

local macro "soft_step" : tactic => `(tactic|
  site_step trans [
    PTX.Kernels.TmlFa4Fwd.Proof.Softmax.succ, PTX.Kernels.TmlFa4Fwd.Proof.Softmax.word32,
    PTX.Kernels.TmlFa4Fwd.Proof.Softmax.scAt, PTX.Kernels.TmlFa4Fwd.Proof.Softmax.D.mk',
    PTX.Kernels.TmlFa4Fwd.Proof.Softmax.D.ite, PTX.Kernels.TmlFa4Fwd.Proof.Softmax.afterTotal,
    PTX.Kernels.TmlFa4Fwd.Proof.Softmax.loopHead, PTX.Kernels.TmlFa4Fwd.Proof.Softmax.scanExit,
    PTX.Kernels.TmlFa4Fwd.Proof.Softmax.passStart, PTX.Kernels.TmlFa4Fwd.Proof.Softmax.afterTiles,
    PTX.Kernels.TmlFa4Fwd.Proof.Softmax.afterFirst, PTX.Kernels.TmlFa4Fwd.Proof.Softmax.afterBias,
    PTX.Kernels.TmlFa4Fwd.Proof.Softmax.afterPlain, PTX.Kernels.TmlFa4Fwd.Proof.Softmax.plainEntry,
    PTX.Kernels.TmlFa4Fwd.Proof.Softmax.afterLoads, PTX.Kernels.TmlFa4Fwd.Proof.Softmax.afterRound,
    PTX.Kernels.TmlFa4Fwd.Proof.Softmax.pstNext, PTX.Kernels.TmlFa4Fwd.Proof.Softmax.ctaOf,
    PTX.Kernels.TmlFa4Fwd.Proof.Epilogue.loopOf, PTX.Kernels.TmlFa4Fwd.Proof.Epilogue.Scan.late,
    PTX.Kernels.TmlFa4Fwd.Proof.Epilogue.tlOf]
    seg_by (soft_seg) inv_by (soft_inv) guard_by (trivial))

private theorem stepAt_pst_plain_2 (hp : Pre p L m) (_hg : g < L.threads) (v : V) :
    (code p L g).StepAt ⟨.pst .plain 2, v, 0, []⟩ := by
  have hparams := params hp
  exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by soft_tst)

private theorem stepAt_pwst_plain_0 (hp : Pre p L m) (_hg : g < L.threads) (v : V) :
    (code p L g).StepAt ⟨.pwst .plain 0, v, 0, []⟩ := by
  have hparams := params hp
  soft_step

private theorem stepAt_pst_plain_3 (hp : Pre p L m) (_hg : g < L.threads) (v : V) :
    (code p L g).StepAt ⟨.pst .plain 3, v, 0, []⟩ := by
  have hparams := params hp
  exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by soft_tst)

private theorem stepAt_pwst_plain_1 (hp : Pre p L m) (_hg : g < L.threads) (v : V) :
    (code p L g).StepAt ⟨.pwst .plain 1, v, 0, []⟩ := by
  have hparams := params hp
  soft_step

private theorem stepAt_pws_plain (hp : Pre p L m) (_hg : g < L.threads) (v : V) :
    (code p L g).StepAt ⟨.pws .plain, v, 0, []⟩ := by
  have hparams := params hp
  soft_step

private theorem stepAt_pel_plain (hp : Pre p L m) (_hg : g < L.threads) (v : V) :
    (code p L g).StepAt ⟨.pel .plain, v, 0, []⟩ := by
  have hparams := params hp
  soft_step

private theorem stepAt_parr2_plain (hp : Pre p L m) (_hg : g < L.threads) (v : V) :
    (code p L g).StepAt ⟨.parr2 .plain, v, 0, []⟩ := by
  have hparams := params hp
  soft_step

/-- The control sites of a plain round's P part, on the control machine (`StepsPlainP.lean` lifts
them to the data machine). -/
theorem stepAt_plain_pctl (hp : Pre p L m) (_hg : g < L.threads) (d : D)
    (hk : d.k = 0) (ha : d.acc = [])
    (hs : d.site = .pst .plain 2 ∨ d.site = .pwst .plain 0 ∨ d.site = .pst .plain 3 ∨
      d.site = .pwst .plain 1 ∨ d.site = .pws .plain ∨ d.site = .pel .plain ∨
      d.site = .parr2 .plain) :
    (code p L g).StepAt d := by
  obtain ⟨s, v, k, acc⟩ := d
  cases hk; cases ha
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stepAt_pst_plain_2 hp _hg v
  · exact stepAt_pwst_plain_0 hp _hg v
  · exact stepAt_pst_plain_3 hp _hg v
  · exact stepAt_pwst_plain_1 hp _hg v
  · exact stepAt_pws_plain hp _hg v
  · exact stepAt_pel_plain hp _hg v
  · exact stepAt_parr2_plain hp _hg v

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax

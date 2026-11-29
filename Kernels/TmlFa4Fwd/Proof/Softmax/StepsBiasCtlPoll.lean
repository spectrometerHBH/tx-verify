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
import Kernels.TmlFa4Fwd.Proof.Softmax.Base
import Std.Tactic.BVDecide.Normalize.Prop
import Kernels.TmlFa4Fwd.Proof.Ref.StepSoftmax

public section

/-! # One half of the softmax warps' control sites

The biased rounds' polls (the score poll, the bias poll, the fence and the statistics
store) of `stepAt_bias_ctl`, its own file so that the control sites check in parallel.
-/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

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

private theorem stepAt_ws_bias (hp : Pre p L m) (_hg : g < L.threads) (v : V) :
    (codeD p L g).StepAt ⟨.ws .bias, v, 0, []⟩ := by
  have hparams := params hp
  soft_step

private theorem stepAt_wb_true (hp : Pre p L m) (_hg : g < L.threads) (v : V) :
    (codeD p L g).StepAt ⟨.wb true, v, 0, []⟩ := by
  have hparams := params hp
  soft_step

private theorem stepAt_fence_true (hp : Pre p L m) (_hg : g < L.threads) (v : V) :
    (codeD p L g).StepAt ⟨.fence true, v, 0, []⟩ := by
  have hparams := params hp
  soft_step

private theorem stepAt_stat_false (hp : Pre p L m) (_hg : g < L.threads) (v : V) :
    (codeD p L g).StepAt ⟨.stat false, v, 0, []⟩ := by
  have hparams := params hp
  soft_step

theorem stepAt_bias_ctl_poll (hp : Pre p L m) (_hg : g < L.threads) (d : D)
    (hk : d.k = 0) (ha : d.acc = [])
    (hs : d.site = .ws .bias
      ∨ d.site = .wb true
      ∨ d.site = .fence true
      ∨ d.site = .stat false) :
    (codeD p L g).StepAt d := by
  obtain ⟨s, v, k, acc⟩ := d
  cases hk; cases ha
  rcases hs with rfl | rfl | rfl | rfl
  · exact stepAt_ws_bias hp _hg v
  · exact stepAt_wb_true hp _hg v
  · exact stepAt_fence_true hp _hg v
  · exact stepAt_stat_false hp _hg v

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax

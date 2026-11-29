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
import Lemmas.Flow.Step.SiteIte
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

private theorem stepAt_vote_true (hp : Pre p L m) (_hg : g < L.threads)
    (_hw : g % L.block / 32 < 8) (v : V) :
    (codeD p L g).StepAt ⟨.vote true, v, 0, []⟩ := by
  have hparams := params hp
  soft_step

private theorem stepAt_pre_true (hp : Pre p L m) (_hg : g < L.threads)
    (_hw : g % L.block / 32 < 8) (v : V) :
    (codeD p L g).StepAt ⟨.pre true, v, 0, []⟩ := by
  have hparams := params hp
  soft_step

private theorem stepAt_tiles_true (hp : Pre p L m) (_hg : g < L.threads)
    (_hw : g % L.block / 32 < 8) (v : V) :
    (codeD p L g).StepAt ⟨.tiles true, v, 0, []⟩ := by
  have hparams := params hp
  soft_step

private theorem stepAt_wend_false (hp : Pre p L m) (_hg : g < L.threads)
    (_hw : g % L.block / 32 < 8) (v : V) :
    (codeD p L g).StepAt ⟨.wend false, v, 0, []⟩ := by
  have hparams := params hp
  soft_step

private theorem stepAt_wend_true (hp : Pre p L m) (_hg : g < L.threads)
    (_hw : g % L.block / 32 < 8) (v : V) :
    (codeD p L g).StepAt ⟨.wend true, v, 0, []⟩ := by
  have hparams := params hp
  soft_step

private theorem stepAt_barEnd_false (hp : Pre p L m) (_hg : g < L.threads)
    (_hw : g % L.block / 32 < 8) (v : V) :
    (codeD p L g).StepAt ⟨.barEnd false, v, 0, []⟩ := by
  have hparams := params hp
  soft_step

private theorem stepAt_barEnd_true (hp : Pre p L m) (_hg : g < L.threads)
    (_hw : g % L.block / 32 < 8) (v : V) :
    (codeD p L g).StepAt ⟨.barEnd true, v, 0, []⟩ := by
  have hparams := params hp
  soft_step

private theorem stepAt_exit_false (hp : Pre p L m) (_hg : g < L.threads)
    (_hw : g % L.block / 32 < 8) (v : V) :
    (codeD p L g).StepAt ⟨.exit false, v, 0, []⟩ := by
  have hparams := params hp
  soft_step

private theorem stepAt_exit_true (hp : Pre p L m) (_hg : g < L.threads)
    (_hw : g % L.block / 32 < 8) (v : V) :
    (codeD p L g).StepAt ⟨.exit true, v, 0, []⟩ := by
  have hparams := params hp
  soft_step

theorem stepAt_end (hp : Pre p L m) (_hg : g < L.threads) (_hw : g % L.block / 32 < 8) (d : D)
    (hk : d.k = 0) (ha : d.acc = [])
    (hs : d.site = .vote true ∨ d.site = .pre true ∨ d.site = .tiles true ∨
      (∃ l, d.site = .wend l) ∨ (∃ l, d.site = .barEnd l) ∨ (∃ l, d.site = .exit l)) :
    (codeD p L g).StepAt d := by
  obtain ⟨s, v, k, acc⟩ := d
  cases hk; cases ha
  rcases hs with rfl | rfl | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
  · exact stepAt_vote_true hp _hg _hw v
  · exact stepAt_pre_true hp _hg _hw v
  · exact stepAt_tiles_true hp _hg _hw v
  · cases l
    · exact stepAt_wend_false hp _hg _hw v
    · exact stepAt_wend_true hp _hg _hw v
  · cases l
    · exact stepAt_barEnd_false hp _hg _hw v
    · exact stepAt_barEnd_true hp _hg _hw v
  · cases l
    · exact stepAt_exit_false hp _hg _hw v
    · exact stepAt_exit_true hp _hg _hw v

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax

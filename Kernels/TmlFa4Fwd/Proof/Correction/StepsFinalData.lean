-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Correction.Machine
import Kernels.TmlFa4Fwd.Proof.Cert.Code15
import Kernels.TmlFa4Fwd.Proof.Cert.Code16
import Kernels.TmlFa4Fwd.Proof.Cert.Code17
import Kernels.TmlFa4Fwd.Proof.Correction.Base
import Kernels.TmlFa4Fwd.Proof.Correction.Loads
import Std.Tactic.BVDecide.Normalize.Prop
import Tactics.KernelRfl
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

private theorem stepAt_fld0_0 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fld 0 0, v, 0⟩ := by
  have hparams := params hp; exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_fld)
private theorem stepAt_fld0_1 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fld 0 1, v, 0⟩ := by
  have hparams := params hp; exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_fld)
private theorem stepAt_fld0_2 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fld 0 2, v, 0⟩ := by
  have hparams := params hp; exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_fld)
private theorem stepAt_fld0_3 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fld 0 3, v, 0⟩ := by
  have hparams := params hp; exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_fld)
private theorem stepAt_fld0_4 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fld 0 4, v, 0⟩ := by
  have hparams := params hp; exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_fld)
private theorem stepAt_fld0_5 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fld 0 5, v, 0⟩ := by
  have hparams := params hp; exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_fld)
private theorem stepAt_fld0_6 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fld 0 6, v, 0⟩ := by
  have hparams := params hp; exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_fld)
private theorem stepAt_fld0_7 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fld 0 7, v, 0⟩ := by
  have hparams := params hp; exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_fld)
private theorem stepAt_fld0_8 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fld 0 8, v, 0⟩ := by
  have hparams := params hp; exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_fld)
private theorem stepAt_fld0_9 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fld 0 9, v, 0⟩ := by
  have hparams := params hp; exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_fld)
private theorem stepAt_fld0_10 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fld 0 10, v, 0⟩ := by
  have hparams := params hp; exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_fld)
private theorem stepAt_fld0_11 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fld 0 11, v, 0⟩ := by
  have hparams := params hp; exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_fld)
private theorem stepAt_fld0_12 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fld 0 12, v, 0⟩ := by
  have hparams := params hp; exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_fld)
private theorem stepAt_fld0_13 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fld 0 13, v, 0⟩ := by
  have hparams := params hp; exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_fld)
private theorem stepAt_fld0_14 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fld 0 14, v, 0⟩ := by
  have hparams := params hp; exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_fld)
private theorem stepAt_fld0_15 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fld 0 15, v, 0⟩ := by
  have hparams := params hp; exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_fld)

private theorem stepAt_fld1_0 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fld 1 0, v, 0⟩ := by
  have hparams := params hp; exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_fld)
private theorem stepAt_fld1_1 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fld 1 1, v, 0⟩ := by
  have hparams := params hp; exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_fld)
private theorem stepAt_fld1_2 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fld 1 2, v, 0⟩ := by
  have hparams := params hp; exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_fld)
private theorem stepAt_fld1_3 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fld 1 3, v, 0⟩ := by
  have hparams := params hp; exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_fld)
private theorem stepAt_fld1_4 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fld 1 4, v, 0⟩ := by
  have hparams := params hp; exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_fld)
private theorem stepAt_fld1_5 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fld 1 5, v, 0⟩ := by
  have hparams := params hp; exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_fld)
private theorem stepAt_fld1_6 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fld 1 6, v, 0⟩ := by
  have hparams := params hp; exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_fld)
private theorem stepAt_fld1_7 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fld 1 7, v, 0⟩ := by
  have hparams := params hp; exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_fld)
private theorem stepAt_fld1_8 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fld 1 8, v, 0⟩ := by
  have hparams := params hp; exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_fld)
private theorem stepAt_fld1_9 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fld 1 9, v, 0⟩ := by
  have hparams := params hp; exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_fld)
private theorem stepAt_fld1_10 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fld 1 10, v, 0⟩ := by
  have hparams := params hp; exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_fld)
private theorem stepAt_fld1_11 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fld 1 11, v, 0⟩ := by
  have hparams := params hp; exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_fld)
private theorem stepAt_fld1_12 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fld 1 12, v, 0⟩ := by
  have hparams := params hp; exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_fld)
private theorem stepAt_fld1_13 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fld 1 13, v, 0⟩ := by
  have hparams := params hp; exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_fld)
private theorem stepAt_fld1_14 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fld 1 14, v, 0⟩ := by
  have hparams := params hp; exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_fld)
private theorem stepAt_fld1_15 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fld 1 15, v, 0⟩ := by
  have hparams := params hp; exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_fld)

private theorem stepAt_fwl0_0 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fwl 0 0, v, 0⟩ := by
  have hparams := params hp; corr_step
private theorem stepAt_fwl0_1 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fwl 0 1, v, 0⟩ := by
  have hparams := params hp; corr_step
private theorem stepAt_fwl0_2 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fwl 0 2, v, 0⟩ := by
  have hparams := params hp; corr_step
private theorem stepAt_fwl0_3 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fwl 0 3, v, 0⟩ := by
  have hparams := params hp; corr_step
private theorem stepAt_fwl0_4 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fwl 0 4, v, 0⟩ := by
  have hparams := params hp; corr_step
private theorem stepAt_fwl0_5 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fwl 0 5, v, 0⟩ := by
  have hparams := params hp; corr_step
private theorem stepAt_fwl0_6 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fwl 0 6, v, 0⟩ := by
  have hparams := params hp; corr_step
private theorem stepAt_fwl0_7 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fwl 0 7, v, 0⟩ := by
  have hparams := params hp; corr_step
private theorem stepAt_fwl0_8 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fwl 0 8, v, 0⟩ := by
  have hparams := params hp; corr_step
private theorem stepAt_fwl0_9 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fwl 0 9, v, 0⟩ := by
  have hparams := params hp; corr_step
private theorem stepAt_fwl0_10 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fwl 0 10, v, 0⟩ := by
  have hparams := params hp; corr_step
private theorem stepAt_fwl0_11 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fwl 0 11, v, 0⟩ := by
  have hparams := params hp; corr_step
private theorem stepAt_fwl0_12 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fwl 0 12, v, 0⟩ := by
  have hparams := params hp; corr_step
private theorem stepAt_fwl0_13 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fwl 0 13, v, 0⟩ := by
  have hparams := params hp; corr_step
private theorem stepAt_fwl0_14 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fwl 0 14, v, 0⟩ := by
  have hparams := params hp; corr_step
private theorem stepAt_fwl0_15 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fwl 0 15, v, 0⟩ := by
  have hparams := params hp; corr_step

private theorem stepAt_fwl1_0 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fwl 1 0, v, 0⟩ := by
  have hparams := params hp; corr_step
private theorem stepAt_fwl1_1 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fwl 1 1, v, 0⟩ := by
  have hparams := params hp; corr_step
private theorem stepAt_fwl1_2 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fwl 1 2, v, 0⟩ := by
  have hparams := params hp; corr_step
private theorem stepAt_fwl1_3 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fwl 1 3, v, 0⟩ := by
  have hparams := params hp; corr_step
private theorem stepAt_fwl1_4 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fwl 1 4, v, 0⟩ := by
  have hparams := params hp; corr_step
private theorem stepAt_fwl1_5 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fwl 1 5, v, 0⟩ := by
  have hparams := params hp; corr_step
private theorem stepAt_fwl1_6 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fwl 1 6, v, 0⟩ := by
  have hparams := params hp; corr_step
private theorem stepAt_fwl1_7 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fwl 1 7, v, 0⟩ := by
  have hparams := params hp; corr_step
private theorem stepAt_fwl1_8 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fwl 1 8, v, 0⟩ := by
  have hparams := params hp; corr_step
private theorem stepAt_fwl1_9 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fwl 1 9, v, 0⟩ := by
  have hparams := params hp; corr_step
private theorem stepAt_fwl1_10 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fwl 1 10, v, 0⟩ := by
  have hparams := params hp; corr_step
private theorem stepAt_fwl1_11 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fwl 1 11, v, 0⟩ := by
  have hparams := params hp; corr_step
private theorem stepAt_fwl1_12 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fwl 1 12, v, 0⟩ := by
  have hparams := params hp; corr_step
private theorem stepAt_fwl1_13 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fwl 1 13, v, 0⟩ := by
  have hparams := params hp; corr_step
private theorem stepAt_fwl1_14 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fwl 1 14, v, 0⟩ := by
  have hparams := params hp; corr_step
private theorem stepAt_fwl1_15 (hp : Pre p L m) (v : V) :
    (code p L g).StepAt ⟨.fwl 1 15, v, 0⟩ := by
  have hparams := params hp; corr_step

theorem stepAt_fld (hp : Pre p L m) (_hg : g < L.threads) (d : D) (hk : d.k = 0)
    (hs : (∃ st j, d.site = .fld st j) ∨ ∃ st j, d.site = .fwl st j) :
    (code p L g).StepAt d := by
  obtain ⟨s, v, k⟩ := d
  cases hk
  rcases hs with ⟨st, j, rfl⟩ | ⟨st, j, rfl⟩
  · fin_cases st <;> fin_cases j
    · exact stepAt_fld0_0 hp v
    · exact stepAt_fld0_1 hp v
    · exact stepAt_fld0_2 hp v
    · exact stepAt_fld0_3 hp v
    · exact stepAt_fld0_4 hp v
    · exact stepAt_fld0_5 hp v
    · exact stepAt_fld0_6 hp v
    · exact stepAt_fld0_7 hp v
    · exact stepAt_fld0_8 hp v
    · exact stepAt_fld0_9 hp v
    · exact stepAt_fld0_10 hp v
    · exact stepAt_fld0_11 hp v
    · exact stepAt_fld0_12 hp v
    · exact stepAt_fld0_13 hp v
    · exact stepAt_fld0_14 hp v
    · exact stepAt_fld0_15 hp v
    · exact stepAt_fld1_0 hp v
    · exact stepAt_fld1_1 hp v
    · exact stepAt_fld1_2 hp v
    · exact stepAt_fld1_3 hp v
    · exact stepAt_fld1_4 hp v
    · exact stepAt_fld1_5 hp v
    · exact stepAt_fld1_6 hp v
    · exact stepAt_fld1_7 hp v
    · exact stepAt_fld1_8 hp v
    · exact stepAt_fld1_9 hp v
    · exact stepAt_fld1_10 hp v
    · exact stepAt_fld1_11 hp v
    · exact stepAt_fld1_12 hp v
    · exact stepAt_fld1_13 hp v
    · exact stepAt_fld1_14 hp v
    · exact stepAt_fld1_15 hp v
  · fin_cases st <;> fin_cases j
    · exact stepAt_fwl0_0 hp v
    · exact stepAt_fwl0_1 hp v
    · exact stepAt_fwl0_2 hp v
    · exact stepAt_fwl0_3 hp v
    · exact stepAt_fwl0_4 hp v
    · exact stepAt_fwl0_5 hp v
    · exact stepAt_fwl0_6 hp v
    · exact stepAt_fwl0_7 hp v
    · exact stepAt_fwl0_8 hp v
    · exact stepAt_fwl0_9 hp v
    · exact stepAt_fwl0_10 hp v
    · exact stepAt_fwl0_11 hp v
    · exact stepAt_fwl0_12 hp v
    · exact stepAt_fwl0_13 hp v
    · exact stepAt_fwl0_14 hp v
    · exact stepAt_fwl0_15 hp v
    · exact stepAt_fwl1_0 hp v
    · exact stepAt_fwl1_1 hp v
    · exact stepAt_fwl1_2 hp v
    · exact stepAt_fwl1_3 hp v
    · exact stepAt_fwl1_4 hp v
    · exact stepAt_fwl1_5 hp v
    · exact stepAt_fwl1_6 hp v
    · exact stepAt_fwl1_7 hp v
    · exact stepAt_fwl1_8 hp v
    · exact stepAt_fwl1_9 hp v
    · exact stepAt_fwl1_10 hp v
    · exact stepAt_fwl1_11 hp v
    · exact stepAt_fwl1_12 hp v
    · exact stepAt_fwl1_13 hp v
    · exact stepAt_fwl1_14 hp v
    · exact stepAt_fwl1_15 hp v

end
end PTX.Kernels.TmlFa4Fwd.Proof.Correction

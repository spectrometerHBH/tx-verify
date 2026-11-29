-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Correction.Machine
import Kernels.TmlFa4Fwd.Proof.Cert.Code15
import Kernels.TmlFa4Fwd.Proof.Cert.Code16
import Kernels.TmlFa4Fwd.Proof.Cert.Code17
import Kernels.TmlFa4Fwd.Proof.Correction.Base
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

private theorem stepAt_fst00_0 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 0 0 0, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst00_1 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 0 1 0, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst00_2 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 0 2 0, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst00_3 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 0 3 0, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst00_4 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 0 4 0, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst00_5 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 0 5 0, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst00_6 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 0 6 0, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst00_7 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 0 7 0, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst00_8 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 0 8 0, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst00_9 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 0 9 0, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst00_10 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 0 10 0, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst00_11 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 0 11 0, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst00_12 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 0 12 0, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst00_13 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 0 13 0, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst00_14 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 0 14 0, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst00_15 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 0 15 0, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step

theorem stepAt_fst00 (hp : Pre p L m) (_hg : g < L.threads) (d : D)
    (hs : ∃ j, d.site = .fst 0 j 0) :
    (code p L g).StepAt d := by
  obtain ⟨s, v, k⟩ := d
  obtain ⟨j, rfl⟩ := hs
  fin_cases j
  · exact stepAt_fst00_0 hp v k
  · exact stepAt_fst00_1 hp v k
  · exact stepAt_fst00_2 hp v k
  · exact stepAt_fst00_3 hp v k
  · exact stepAt_fst00_4 hp v k
  · exact stepAt_fst00_5 hp v k
  · exact stepAt_fst00_6 hp v k
  · exact stepAt_fst00_7 hp v k
  · exact stepAt_fst00_8 hp v k
  · exact stepAt_fst00_9 hp v k
  · exact stepAt_fst00_10 hp v k
  · exact stepAt_fst00_11 hp v k
  · exact stepAt_fst00_12 hp v k
  · exact stepAt_fst00_13 hp v k
  · exact stepAt_fst00_14 hp v k
  · exact stepAt_fst00_15 hp v k

private theorem stepAt_fst01_0 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 0 0 1, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst01_1 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 0 1 1, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst01_2 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 0 2 1, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst01_3 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 0 3 1, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst01_4 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 0 4 1, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst01_5 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 0 5 1, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst01_6 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 0 6 1, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst01_7 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 0 7 1, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst01_8 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 0 8 1, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst01_9 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 0 9 1, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst01_10 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 0 10 1, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst01_11 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 0 11 1, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst01_12 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 0 12 1, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst01_13 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 0 13 1, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst01_14 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 0 14 1, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst01_15 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 0 15 1, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step

theorem stepAt_fst01 (hp : Pre p L m) (_hg : g < L.threads) (d : D)
    (hs : ∃ j, d.site = .fst 0 j 1) :
    (code p L g).StepAt d := by
  obtain ⟨s, v, k⟩ := d
  obtain ⟨j, rfl⟩ := hs
  fin_cases j
  · exact stepAt_fst01_0 hp v k
  · exact stepAt_fst01_1 hp v k
  · exact stepAt_fst01_2 hp v k
  · exact stepAt_fst01_3 hp v k
  · exact stepAt_fst01_4 hp v k
  · exact stepAt_fst01_5 hp v k
  · exact stepAt_fst01_6 hp v k
  · exact stepAt_fst01_7 hp v k
  · exact stepAt_fst01_8 hp v k
  · exact stepAt_fst01_9 hp v k
  · exact stepAt_fst01_10 hp v k
  · exact stepAt_fst01_11 hp v k
  · exact stepAt_fst01_12 hp v k
  · exact stepAt_fst01_13 hp v k
  · exact stepAt_fst01_14 hp v k
  · exact stepAt_fst01_15 hp v k

end
end PTX.Kernels.TmlFa4Fwd.Proof.Correction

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

private theorem stepAt_fst10_0 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 1 0 0, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst10_1 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 1 1 0, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst10_2 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 1 2 0, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst10_3 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 1 3 0, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst10_4 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 1 4 0, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst10_5 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 1 5 0, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst10_6 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 1 6 0, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst10_7 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 1 7 0, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst10_8 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 1 8 0, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst10_9 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 1 9 0, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst10_10 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 1 10 0, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst10_11 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 1 11 0, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst10_12 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 1 12 0, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst10_13 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 1 13 0, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst10_14 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 1 14 0, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst10_15 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 1 15 0, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step

theorem stepAt_fst10 (hp : Pre p L m) (_hg : g < L.threads) (d : D)
    (hs : ∃ j, d.site = .fst 1 j 0) :
    (code p L g).StepAt d := by
  obtain ⟨s, v, k⟩ := d
  obtain ⟨j, rfl⟩ := hs
  fin_cases j
  · exact stepAt_fst10_0 hp v k
  · exact stepAt_fst10_1 hp v k
  · exact stepAt_fst10_2 hp v k
  · exact stepAt_fst10_3 hp v k
  · exact stepAt_fst10_4 hp v k
  · exact stepAt_fst10_5 hp v k
  · exact stepAt_fst10_6 hp v k
  · exact stepAt_fst10_7 hp v k
  · exact stepAt_fst10_8 hp v k
  · exact stepAt_fst10_9 hp v k
  · exact stepAt_fst10_10 hp v k
  · exact stepAt_fst10_11 hp v k
  · exact stepAt_fst10_12 hp v k
  · exact stepAt_fst10_13 hp v k
  · exact stepAt_fst10_14 hp v k
  · exact stepAt_fst10_15 hp v k

private theorem stepAt_fst11_0 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 1 0 1, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst11_1 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 1 1 1, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst11_2 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 1 2 1, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst11_3 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 1 3 1, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst11_4 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 1 4 1, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst11_5 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 1 5 1, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst11_6 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 1 6 1, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst11_7 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 1 7 1, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst11_8 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 1 8 1, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst11_9 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 1 9 1, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst11_10 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 1 10 1, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst11_11 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 1 11 1, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst11_12 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 1 12 1, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst11_13 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 1 13 1, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst11_14 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 1 14 1, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step
private theorem stepAt_fst11_15 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).StepAt ⟨.fst 1 15 1, v, k⟩ := by
  have hparams := params hp; fin_cases k <;> corr_step

theorem stepAt_fst11 (hp : Pre p L m) (_hg : g < L.threads) (d : D)
    (hs : ∃ j, d.site = .fst 1 j 1) :
    (code p L g).StepAt d := by
  obtain ⟨s, v, k⟩ := d
  obtain ⟨j, rfl⟩ := hs
  fin_cases j
  · exact stepAt_fst11_0 hp v k
  · exact stepAt_fst11_1 hp v k
  · exact stepAt_fst11_2 hp v k
  · exact stepAt_fst11_3 hp v k
  · exact stepAt_fst11_4 hp v k
  · exact stepAt_fst11_5 hp v k
  · exact stepAt_fst11_6 hp v k
  · exact stepAt_fst11_7 hp v k
  · exact stepAt_fst11_8 hp v k
  · exact stepAt_fst11_9 hp v k
  · exact stepAt_fst11_10 hp v k
  · exact stepAt_fst11_11 hp v k
  · exact stepAt_fst11_12 hp v k
  · exact stepAt_fst11_13 hp v k
  · exact stepAt_fst11_14 hp v k
  · exact stepAt_fst11_15 hp v k

end
end PTX.Kernels.TmlFa4Fwd.Proof.Correction

-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashAttn4Fwd.Proof.Cert.Code1
import Kernels.FlashAttn4Fwd.Proof.Cert.Code2
public import Kernels.FlashAttn4Fwd.Proof.Ref.MmaStepBase

public section

/-! The MMA warp's QK blocks (0, 1, 3, 5): the elections and the MMAs, by `mma_cases`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Mma
open PTX PTX.Proof PTX.Flow
noncomputable section
set_option maxRecDepth 100000
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0)
  (hg : g < L.threads) (pro : Nat → Value) (i tr : Nat) (base : Value) (pr : Nat → Value)

include hpre hg

theorem stepAt_mma0 (j : Fin 8) :
    (code asms L g pro).StepAt ⟨.mma 0 j, i, tr, base, pr⟩ := by
  mma_cases hpre hg j

theorem stepAt_mma1 (j : Fin 8) :
    (code asms L g pro).StepAt ⟨.mma 1 j, i, tr, base, pr⟩ := by
  mma_cases hpre hg j

theorem stepAt_mma3 (j : Fin 8) :
    (code asms L g pro).StepAt ⟨.mma 3 j, i, tr, base, pr⟩ := by
  mma_cases hpre hg j

theorem stepAt_mma5 (j : Fin 8) :
    (code asms L g pro).StepAt ⟨.mma 5 j, i, tr, base, pr⟩ := by
  mma_cases hpre hg j

private theorem elM0_lead :
    (code asms L g pro).Lands ⟨.elM 0, i, tr, base, pr⟩ (613 + 1)
      ((5355, .pred true) :: facts L g ⟨.elM 0, i, tr, base, pr⟩)
      ⟨.mma 0 0, i, tr, base, pr⟩ :=
  ⟨fun _ => by site_norm; seg_auto using mma_close hpre hg, rfl, rfl, by mma_inv⟩

private theorem elM0_skip :
    (code asms L g pro).Lands ⟨.elM 0, i, tr, base, pr⟩ (613 + 1)
      ((5355, .pred false) :: facts L g ⟨.elM 0, i, tr, base, pr⟩)
      ⟨skipGrp 0, i, tr, base, pr⟩ :=
  ⟨fun _ => by site_norm; seg_auto using mma_close hpre hg, rfl, rfl, by mma_inv⟩

private theorem stepOk_elM0 : (code asms L g pro).StepOk ⟨.elM 0, i, tr, base, pr⟩ :=
  Code.step_elect (dl := ⟨.mma 0 0, i, tr, base, pr⟩) (ds := ⟨skipGrp 0, i, tr, base, pr⟩)
    Flow.code_613 (by fact_free) (fun _ h => by cases h)
    (fun _ _ _ h => by simp [code, next, h]) (fun _ _ _ h => by simp [code, next, h])
    rfl rfl (fun _ => elM0_lead hpre hg pro i tr base pr)
    (fun _ => elM0_skip hpre hg pro i tr base pr)

theorem stepAt_elM0 : (code asms L g pro).StepAt ⟨.elM 0, i, tr, base, pr⟩ :=
  ⟨fun _ => ⟨_, Flow.code_613, rfl, trivial⟩, (stepOk_elM0 hpre hg pro i tr base pr).1⟩

private theorem elM1_lead :
    (code asms L g pro).Lands ⟨.elM 1, i, tr, base, pr⟩ (676 + 1)
      ((5372, .pred true) :: facts L g ⟨.elM 1, i, tr, base, pr⟩)
      ⟨.mma 1 0, i, tr, base, pr⟩ :=
  ⟨fun _ => by site_norm; seg_auto using mma_close hpre hg, rfl, rfl, by mma_inv⟩

private theorem elM1_skip :
    (code asms L g pro).Lands ⟨.elM 1, i, tr, base, pr⟩ (676 + 1)
      ((5372, .pred false) :: facts L g ⟨.elM 1, i, tr, base, pr⟩)
      ⟨skipGrp 1, i, tr, base, pr⟩ :=
  ⟨fun _ => by site_norm; seg_auto using mma_close hpre hg, rfl, rfl, by mma_inv⟩

private theorem stepOk_elM1 : (code asms L g pro).StepOk ⟨.elM 1, i, tr, base, pr⟩ :=
  Code.step_elect (dl := ⟨.mma 1 0, i, tr, base, pr⟩) (ds := ⟨skipGrp 1, i, tr, base, pr⟩)
    Flow.code_676 (by fact_free) (fun _ h => by cases h)
    (fun _ _ _ h => by simp [code, next, h]) (fun _ _ _ h => by simp [code, next, h])
    rfl rfl (fun _ => elM1_lead hpre hg pro i tr base pr)
    (fun _ => elM1_skip hpre hg pro i tr base pr)

theorem stepAt_elM1 : (code asms L g pro).StepAt ⟨.elM 1, i, tr, base, pr⟩ :=
  ⟨fun _ => ⟨_, Flow.code_676, rfl, trivial⟩, (stepOk_elM1 hpre hg pro i tr base pr).1⟩

private theorem elM3_lead :
    (code asms L g pro).Lands ⟨.elM 3, i, tr, base, pr⟩ (819 + 1)
      ((5401, .pred true) :: facts L g ⟨.elM 3, i, tr, base, pr⟩)
      ⟨.mma 3 0, i, tr, base, pr⟩ :=
  ⟨fun _ => by site_norm; seg_auto using mma_close hpre hg, rfl, rfl, by mma_inv⟩

private theorem elM3_skip :
    (code asms L g pro).Lands ⟨.elM 3, i, tr, base, pr⟩ (819 + 1)
      ((5401, .pred false) :: facts L g ⟨.elM 3, i, tr, base, pr⟩)
      ⟨skipGrp 3, i, tr, base, pr⟩ :=
  ⟨fun _ => by site_norm; seg_auto using mma_close hpre hg, rfl, rfl, by mma_inv⟩

private theorem stepOk_elM3 : (code asms L g pro).StepOk ⟨.elM 3, i, tr, base, pr⟩ :=
  Code.step_elect (dl := ⟨.mma 3 0, i, tr, base, pr⟩) (ds := ⟨skipGrp 3, i, tr, base, pr⟩)
    Flow.code_819 (by fact_free) (fun _ h => by cases h)
    (fun _ _ _ h => by simp [code, next, h]) (fun _ _ _ h => by simp [code, next, h])
    rfl rfl (fun _ => elM3_lead hpre hg pro i tr base pr)
    (fun _ => elM3_skip hpre hg pro i tr base pr)

theorem stepAt_elM3 : (code asms L g pro).StepAt ⟨.elM 3, i, tr, base, pr⟩ :=
  ⟨fun _ => ⟨_, Flow.code_819, rfl, trivial⟩, (stepOk_elM3 hpre hg pro i tr base pr).1⟩

private theorem elM5_lead :
    (code asms L g pro).Lands ⟨.elM 5, i, tr, base, pr⟩ (921 + 1)
      ((5428, .pred true) :: facts L g ⟨.elM 5, i, tr, base, pr⟩)
      ⟨.mma 5 0, i, tr, base, pr⟩ :=
  ⟨fun _ => by site_norm; seg_auto using mma_close hpre hg, rfl, rfl, by mma_inv⟩

private theorem elM5_skip :
    (code asms L g pro).Lands ⟨.elM 5, i, tr, base, pr⟩ (921 + 1)
      ((5428, .pred false) :: facts L g ⟨.elM 5, i, tr, base, pr⟩)
      ⟨skipGrp 5, i, tr, base, pr⟩ :=
  ⟨fun _ => by site_norm; seg_auto using mma_close hpre hg, rfl, rfl, by mma_inv⟩

private theorem stepOk_elM5 : (code asms L g pro).StepOk ⟨.elM 5, i, tr, base, pr⟩ :=
  Code.step_elect (dl := ⟨.mma 5 0, i, tr, base, pr⟩) (ds := ⟨skipGrp 5, i, tr, base, pr⟩)
    Flow.code_921 (by fact_free) (fun _ h => by cases h)
    (fun _ _ _ h => by simp [code, next, h]) (fun _ _ _ h => by simp [code, next, h])
    rfl rfl (fun _ => elM5_lead hpre hg pro i tr base pr)
    (fun _ => elM5_skip hpre hg pro i tr base pr)

theorem stepAt_elM5 : (code asms L g pro).StepAt ⟨.elM 5, i, tr, base, pr⟩ :=
  ⟨fun _ => ⟨_, Flow.code_921, rfl, trivial⟩, (stepOk_elM5 hpre hg pro i tr base pr).1⟩

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Mma

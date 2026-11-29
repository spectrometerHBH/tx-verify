-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Correction.Machine
import Kernels.TmlFa4Fwd.Proof.Cert.Code15
import Kernels.TmlFa4Fwd.Proof.Cert.Code16
import Kernels.TmlFa4Fwd.Proof.Cert.Code17
import Kernels.TmlFa4Fwd.Assumptions.Transparency
import Kernels.TmlFa4Fwd.Proof.Correction.Base
import Kernels.TmlFa4Fwd.Proof.Correction.ScaleBase
import Kernels.TmlFa4Fwd.Proof.Correction.Loads
import Lemmas.Flow.Step.TcSteps
import Std.Tactic.BVDecide.Normalize.Prop
import Tactics.KernelRfl
import Kernels.TmlFa4Fwd.Proof.Ref.StepCorrection

public section

/-! # The implicit waits of the first four rescale loads of stage 1, at a factor that is a number

The wait's segment packs the stage's factor and multiplies the chunk by it. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

private theorem stepAt_rldwBNum0 (hp : Pre p L m) {v : V} {x : ℝ} (hv : v.s1 = .num x) :
    (code p L g).StepAt ⟨.rldw 1 0, v, 1⟩ := by
  have hparams := params hp
  rcases v with ⟨sc, ukw, trip, s0, s1, b0, b1, xs, rs0, rm0, rs1, rm1, ys⟩
  simp only at hv; subst hv
  exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_rldw)

private theorem stepAt_rldwBNum1 (hp : Pre p L m) {v : V} {x : ℝ} (hv : v.s1 = .num x) :
    (code p L g).StepAt ⟨.rldw 1 1, v, 1⟩ := by
  have hparams := params hp
  rcases v with ⟨sc, ukw, trip, s0, s1, b0, b1, xs, rs0, rm0, rs1, rm1, ys⟩
  simp only at hv; subst hv
  exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_rldw)

private theorem stepAt_rldwBNum2 (hp : Pre p L m) {v : V} {x : ℝ} (hv : v.s1 = .num x) :
    (code p L g).StepAt ⟨.rldw 1 2, v, 1⟩ := by
  have hparams := params hp
  rcases v with ⟨sc, ukw, trip, s0, s1, b0, b1, xs, rs0, rm0, rs1, rm1, ys⟩
  simp only at hv; subst hv
  exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_rldw)

private theorem stepAt_rldwBNum3 (hp : Pre p L m) {v : V} {x : ℝ} (hv : v.s1 = .num x) :
    (code p L g).StepAt ⟨.rldw 1 3, v, 1⟩ := by
  have hparams := params hp
  rcases v with ⟨sc, ukw, trip, s0, s1, b0, b1, xs, rs0, rm0, rs1, rm1, ys⟩
  simp only at hv; subst hv
  exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_rldw)

theorem stepAt_rldwBNumLo (hp : Pre p L m) {v : V} {x : ℝ} (hv : v.s1 = .num x) (s : Site)
    (hs : ∃ c : Fin 8, c.val < 4 ∧ s = .rldw 1 c) : (code p L g).StepAt ⟨s, v, 1⟩ := by
  obtain ⟨c, hc, rfl⟩ := hs
  fin_cases c
  · exact stepAt_rldwBNum0 hp hv
  · exact stepAt_rldwBNum1 hp hv
  · exact stepAt_rldwBNum2 hp hv
  · exact stepAt_rldwBNum3 hp hv
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc

end
end PTX.Kernels.TmlFa4Fwd.Proof.Correction

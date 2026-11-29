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

/-! # The implicit waits of the last four rescale loads of stage 0, at the pattern of one

The wait's segment packs the stage's factor and multiplies the chunk by it. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

private theorem stepAt_rldwAOne4 (hp : Pre p L m) {v : V} (hv : v.s0 = .one) :
    (code p L g).StepAt ⟨.rldw 0 4, v, 1⟩ := by
  have hparams := params hp
  rcases v with ⟨sc, ukw, trip, s0, s1, b0, b1, xs, rs0, rm0, rs1, rm1, ys⟩
  simp only at hv; subst hv
  exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_rldw)

private theorem stepAt_rldwAOne5 (hp : Pre p L m) {v : V} (hv : v.s0 = .one) :
    (code p L g).StepAt ⟨.rldw 0 5, v, 1⟩ := by
  have hparams := params hp
  rcases v with ⟨sc, ukw, trip, s0, s1, b0, b1, xs, rs0, rm0, rs1, rm1, ys⟩
  simp only at hv; subst hv
  exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_rldw)

private theorem stepAt_rldwAOne6 (hp : Pre p L m) {v : V} (hv : v.s0 = .one) :
    (code p L g).StepAt ⟨.rldw 0 6, v, 1⟩ := by
  have hparams := params hp
  rcases v with ⟨sc, ukw, trip, s0, s1, b0, b1, xs, rs0, rm0, rs1, rm1, ys⟩
  simp only at hv; subst hv
  exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_rldw)

private theorem stepAt_rldwAOne7 (hp : Pre p L m) {v : V} (hv : v.s0 = .one) :
    (code p L g).StepAt ⟨.rldw 0 7, v, 1⟩ := by
  have hparams := params hp
  rcases v with ⟨sc, ukw, trip, s0, s1, b0, b1, xs, rs0, rm0, rs1, rm1, ys⟩
  simp only at hv; subst hv
  exact PTX.Flow.Code.StepAt.of (by site_event (trivial)) (by corr_rldw)

theorem stepAt_rldwAOneHi (hp : Pre p L m) {v : V} (hv : v.s0 = .one) (s : Site)
    (hs : ∃ c : Fin 8, 4 ≤ c.val ∧ s = .rldw 0 c) : (code p L g).StepAt ⟨s, v, 1⟩ := by
  obtain ⟨c, hc, rfl⟩ := hs
  fin_cases c
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · exact stepAt_rldwAOne4 hp hv
  · exact stepAt_rldwAOne5 hp hv
  · exact stepAt_rldwAOne6 hp hv
  · exact stepAt_rldwAOne7 hp hv

end
end PTX.Kernels.TmlFa4Fwd.Proof.Correction

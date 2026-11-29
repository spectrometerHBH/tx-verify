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
import Tactics.KernelRfl
import Kernels.TmlFa4Fwd.Proof.Ref.StepSoftmax

public section

/-! # The softmax warps' sub-steps that stay at their instruction

The elements of a bias load before the last (sub-steps 0 to 2), the implicit wait of a round's
first P store and a plain round's score load, all at sub-step 0. Its own file so that the three
families of `StepsMid.lean` check in parallel.

-/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

theorem stepAt_mid0 (hp : Pre p L m) (_hg : g < L.threads) (d : D)
    (hk : d.k = 0) (ha : d.acc = [])
    (hs : (∃ b c, d.site = .bld b c) ∨ d.site = .pst .first 0 ∨ d.site = .pst .bias 0 ∨
      ∃ c, d.site = .sld .plain c) :
    (codeD p L g).StepAt d := by
  have hparams := params hp
  obtain ⟨s, v, k, acc⟩ := d
  cases hk; cases ha
  soft_sites s except [.pst _ _ => (by soft_tstw), .sld _ _ => (by soft_sldp)]

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax

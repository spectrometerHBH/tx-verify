-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Softmax.Shape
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
import Kernels.TmlFa4Fwd.Proof.Softmax.ShapeTcProof
import Tactics.KernelRfl

public section

/-! # Event shapes at probability-store instructions -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000
variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

theorem shapeAt_tc0_st (hp : Pre p L m) (d : D) (hk : d.k = 0)
    (hs : ∃ r q, d.site = .pst r q) :
    (code p L g).ShapeAt (Ev p L g) d := by
  obtain ⟨r, q, hs⟩ := hs
  obtain ⟨s, v, k, acc⟩ := d
  cases hk
  cases hs
  cases r <;> fin_cases q <;> soft_tc

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax

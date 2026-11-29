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
import Std.Tactic.BVDecide.Normalize.Prop

public section

/-! # Event shapes for scan `.second` -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000
variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

theorem shapeAt_scanSecond (hp : Pre p L m) (d : D) (hk : d.k = 0)
    (hs : d.site = .word .second ∨ d.site = .down .second ∨
      (∃ j, d.site = .up .second j) ∨ d.site = .total .second) :
    (code p L g).ShapeAt (Ev p L g) d := by
  obtain ⟨s, v, k', acc⟩ := d
  cases hk
  soft_shape

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax

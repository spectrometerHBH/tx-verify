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
import Kernels.TmlFa4Fwd.Proof.Softmax.ShapeTcLd
import Kernels.TmlFa4Fwd.Proof.Softmax.ShapeTcSt

public section

/-! # Event shapes at Tensor Memory sub-step zero -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

theorem shapeAt_tc0 (hp : Pre p L m) (d : D) (hk : d.k = 0)
    (hs : (∃ r c, d.site = .sld r c) ∨ (∃ c, d.site = .sldw c) ∨ ∃ r q, d.site = .pst r q) :
    (code p L g).ShapeAt (Ev p L g) d := by
  rcases hs with h | h | h
  · exact @shapeAt_tc0_ld p L m g hp d hk (.inl h)
  · exact @shapeAt_tc0_ld p L m g hp d hk (.inr h)
  · exact @shapeAt_tc0_st p L m g hp d hk h

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax

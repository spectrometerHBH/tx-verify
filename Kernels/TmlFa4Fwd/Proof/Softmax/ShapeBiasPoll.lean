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

public section

/-! # Event shapes at score and bias polls -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

private theorem shapeAt_ws_first (hp : Pre p L m) (s : Site) (v : V) (acc : List Value)
    (hs : s = .ws .first) : (code p L g).ShapeAt (Ev p L g) ⟨s, v, 0, acc⟩ := by
  soft_shape

private theorem shapeAt_ws_bias (hp : Pre p L m) (s : Site) (v : V) (acc : List Value)
    (hs : s = .ws .bias) : (code p L g).ShapeAt (Ev p L g) ⟨s, v, 0, acc⟩ := by
  soft_shape

private theorem shapeAt_ws_plain (hp : Pre p L m) (s : Site) (v : V) (acc : List Value)
    (hs : s = .ws .plain) : (code p L g).ShapeAt (Ev p L g) ⟨s, v, 0, acc⟩ := by
  soft_shape

private theorem shapeAt_wb_false (hp : Pre p L m) (s : Site) (v : V) (acc : List Value)
    (hs : s = .wb false) : (code p L g).ShapeAt (Ev p L g) ⟨s, v, 0, acc⟩ := by
  soft_shape

private theorem shapeAt_wb_true (hp : Pre p L m) (s : Site) (v : V) (acc : List Value)
    (hs : s = .wb true) : (code p L g).ShapeAt (Ev p L g) ⟨s, v, 0, acc⟩ := by
  soft_shape

theorem shapeAt_biasPoll (hp : Pre p L m) (d : D) (hk : d.k = 0)
    (hs : (∃ r, d.site = .ws r) ∨ ∃ b, d.site = .wb b) :
    (code p L g).ShapeAt (Ev p L g) d := by
  obtain ⟨s, v, k', acc⟩ := d
  cases hk
  rcases hs with ⟨r, rfl⟩ | ⟨b, rfl⟩
  · cases r
    · exact shapeAt_ws_first hp _ v acc rfl
    · exact shapeAt_ws_bias hp _ v acc rfl
    · exact shapeAt_ws_plain hp _ v acc rfl
  · cases b
    · exact shapeAt_wb_false hp _ v acc rfl
    · exact shapeAt_wb_true hp _ v acc rfl

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax

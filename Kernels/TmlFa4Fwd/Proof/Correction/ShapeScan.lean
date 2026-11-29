-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Correction.Shape
import Kernels.TmlFa4Fwd.Proof.Cert.Code15
import Kernels.TmlFa4Fwd.Proof.Cert.Code16
import Kernels.TmlFa4Fwd.Proof.Cert.Code17
import Std.Tactic.BVDecide.Normalize.Prop

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

private theorem shapeAt_scan_first (hp : Pre p L m) (s : Site) (v : V)
    (hs : s = .word .first ∨ s = .down .first ∨
      (∃ j, s = .up .first j) ∨ s = .total .first) :
    (code p L g).ShapeAt (Ev p L g) ⟨s, v, 0⟩ := by
  corr_shape

private theorem shapeAt_scan_second (hp : Pre p L m) (s : Site) (v : V)
    (hs : s = .word .second ∨ s = .down .second ∨
      (∃ j, s = .up .second j) ∨ s = .total .second) :
    (code p L g).ShapeAt (Ev p L g) ⟨s, v, 0⟩ := by
  corr_shape

private theorem shapeAt_scan_loop (hp : Pre p L m) (s : Site) (v : V)
    (hs : s = .word .loop ∨ s = .down .loop ∨
      (∃ j, s = .up .loop j) ∨ s = .total .loop) :
    (code p L g).ShapeAt (Ev p L g) ⟨s, v, 0⟩ := by
  corr_shape

private theorem shapeAt_scan_loop2 (hp : Pre p L m) (s : Site) (v : V)
    (hs : s = .word .loop2 ∨ s = .down .loop2 ∨
      (∃ j, s = .up .loop2 j) ∨ s = .total .loop2) :
    (code p L g).ShapeAt (Ev p L g) ⟨s, v, 0⟩ := by
  corr_shape

theorem shapeAt_scan (hp : Pre p L m) (d : D) (hk : d.k = 0) (k : Epilogue.Scan)
    (hs : d.site = .word k ∨ d.site = .down k ∨ (∃ j, d.site = .up k j) ∨ d.site = .total k) :
    (code p L g).ShapeAt (Ev p L g) d := by
  obtain ⟨s, v, k'⟩ := d
  cases hk
  cases k
  · exact shapeAt_scan_first hp s v hs
  · exact shapeAt_scan_loop hp s v hs
  · exact shapeAt_scan_second hp s v hs
  · exact shapeAt_scan_loop2 hp s v hs

end
end PTX.Kernels.TmlFa4Fwd.Proof.Correction

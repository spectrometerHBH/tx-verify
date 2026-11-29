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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

theorem shapeAt_Fst100 (_hp : Pre p L m) (d : D)
    (hs : d.site ∈ [Site.fst 1 0 0, Site.fst 1 1 0, Site.fst 1 2 0, Site.fst 1 3 0, Site.fst 1 4 0,
      Site.fst 1 5 0, Site.fst 1 6 0, Site.fst 1 7 0]) :
    (code p L g).ShapeAt (Ev p L g) d := by
  obtain ⟨s, v, k⟩ := d
  dsimp only at hs
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try dsimp only [Fin.reduceFinMk, Fin.isValue]
  · corr_sst
  · corr_sst
  · corr_sst
  · corr_sst
  · corr_sst
  · corr_sst
  · corr_sst
  · corr_sst

theorem shapeAt_Fst101 (_hp : Pre p L m) (d : D)
    (hs : d.site ∈ [Site.fst 1 0 1, Site.fst 1 1 1, Site.fst 1 2 1, Site.fst 1 3 1, Site.fst 1 4 1,
      Site.fst 1 5 1, Site.fst 1 6 1, Site.fst 1 7 1]) :
    (code p L g).ShapeAt (Ev p L g) d := by
  obtain ⟨s, v, k⟩ := d
  dsimp only at hs
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try dsimp only [Fin.reduceFinMk, Fin.isValue]
  · corr_sst
  · corr_sst
  · corr_sst
  · corr_sst
  · corr_sst
  · corr_sst
  · corr_sst
  · corr_sst

theorem shapeAt_Fst110 (_hp : Pre p L m) (d : D)
    (hs : d.site ∈ [Site.fst 1 8 0, Site.fst 1 9 0, Site.fst 1 10 0, Site.fst 1 11 0,
      Site.fst 1 12 0, Site.fst 1 13 0, Site.fst 1 14 0, Site.fst 1 15 0]) :
    (code p L g).ShapeAt (Ev p L g) d := by
  obtain ⟨s, v, k⟩ := d
  dsimp only at hs
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try dsimp only [Fin.reduceFinMk, Fin.isValue]
  · corr_sst
  · corr_sst
  · corr_sst
  · corr_sst
  · corr_sst
  · corr_sst
  · corr_sst
  · corr_sst

theorem shapeAt_Fst111 (_hp : Pre p L m) (d : D)
    (hs : d.site ∈ [Site.fst 1 8 1, Site.fst 1 9 1, Site.fst 1 10 1, Site.fst 1 11 1,
      Site.fst 1 12 1, Site.fst 1 13 1, Site.fst 1 14 1, Site.fst 1 15 1]) :
    (code p L g).ShapeAt (Ev p L g) d := by
  obtain ⟨s, v, k⟩ := d
  dsimp only at hs
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try dsimp only [Fin.reduceFinMk, Fin.isValue]
  · corr_sst
  · corr_sst
  · corr_sst
  · corr_sst
  · corr_sst
  · corr_sst
  · corr_sst
  · corr_sst

end
end PTX.Kernels.TmlFa4Fwd.Proof.Correction

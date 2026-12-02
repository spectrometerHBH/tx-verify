-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Softmax.ControlStep

/-! ## Softmax.Measure -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX Control

/-- Execution order within the block, including the backward jump into P publication. -/
@[expose] def Site.position : Site → Nat
  | .nxt j => j.val | .waitS => 64 | .shfl4 => 65 | .ldS => 66 | .waitLd => 67
  | .shfl5 => 68 | .shfl6 => 69 | .waitO => 70 | .bar22 => 71 | .shfl7 => 72
  | .shfl8 => 73 | .shfl9 => 74 | .shfl10 => 75 | .store10 => 76 | .bar23 => 77
  | .ldL => 78 | .shfl11 => 79 | .shfl12 => 80 | .ldO => 81 | .waitLdO => 82
  | .bar24 => 83 | .stO => 84 | .waitStO => 85 | .bar20 => 86 | .tmemSt => 87
  | .tmemWait => 88 | .bar21 => 89 | .arrive => 90 | _ => 0

@[expose] def measure (e : Entry) (d : D) :=
  91*(e.limit-d.i) + match d.site with
    | .setMaxReg => 156 | .bar0 => 155 | .pre j => 154-j.val | .epilogue => 0
    | s => 90-s.position

theorem position_bound (s : Site) : s.position ≤ 90 := by
  cases s <;> simp only [Site.position] <;> omega

theorem measure_bound {e t d} (h : Inv e t d) : measure e d ≤ 91*2^31+156 := by
  have lim := h.entry.limitEq
  have small : e.limit < 2^31 := by split at lim <;> omega
  unfold measure
  generalize d.site = s
  cases s <;> dsimp only <;> omega

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

/-! ## Softmax.Nc -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Control
open PTX

/-- No event payload stops an active Softmax fragment. -/
public theorem no_stop {ent L g d e} (live : d.site ≠ .epilogue) :
    next ent L g d e ≠ some none := by
  intro stop
  cases hs : d.site <;> simp only [next,hs] at stop
  all_goals repeat' first | (solve | cases stop) | (solve | simp [hs] at live) | split at stop

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

end

/-! ## Softmax.Publication -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX Control

/-- The prologue has already published the count pair on entry. The second
rendezvous at pc 575 lets the reduction reuse its bytes at pc 2250. -/
@[expose] def publicationPhase : Site → Nat
  | .setMaxReg | .bar0 => 1
  | _ => 2

private theorem site_hit_Publication (s : Site) : s.pc ∈ Lib.barOneSites ↔ s = .bar0 := by
  cases s <;> first | decide | (rename_i j; revert j; decide +kernel)

/-- A continuing softmax step increments the publication phase exactly once. -/
theorem publication_next {entry L g d ev dn}
    (hn : Control.next entry L g d ev = some (some dn)) :
    publicationPhase dn.site = publicationPhase d.site +
      (if d.site.pc ∈ Lib.barOneSites then 1 else 0) := by
  simp only [site_hit_Publication]
  obtain ⟨s,i,v⟩ := d
  cases s <;> simp only [Control.next,advance,loopSite] at hn
  all_goals repeat' split at hn
  all_goals cases hn
  all_goals rfl

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

/-! ## Softmax.Requests -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX Control

/-- Requests before a state: the prologue's, then this role's own at its entry. -/
@[expose] def requestPhase : Site → Nat
  | .setMaxReg => 1
  | _ => 2

private theorem site_hit_Requests (s : Site) : s.pc ∈ Lib.requestPcs ↔ s = .setMaxReg := by
  cases s <;> first | decide | (rename_i j; revert j; decide +kernel)

/-- A continuing softmax step counts the request of its entry. -/
theorem request_next {entry L g d ev dn}
    (hn : Control.next entry L g d ev = some (some dn)) :
    requestPhase dn.site = requestPhase d.site +
      (if d.site.pc ∈ Lib.requestPcs then 1 else 0) := by
  simp only [site_hit_Requests]
  obtain ⟨s,i,v⟩ := d
  cases s <;> simp only [Control.next,advance,loopSite] at hn
  all_goals repeat' split at hn
  all_goals cases hn
  all_goals rfl

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

/-! ## Softmax.ScratchIteration -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open _root_.PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

@[expose] def needsPrevious : Site → Bool
  | .waitO | .bar22 | .shfl7 | .shfl8 | .shfl9 | .shfl10 | .store10 | .bar23 | .ldL
  | .shfl11 | .shfl12 | .ldO | .waitLdO | .bar24 | .stO | .waitStO => true
  | _ => false

private theorem loop_early (e t i) : needsPrevious (loopSite e t i)=false := by
  unfold loopSite; split_ifs <;> rfl

theorem previous_next {ent L g d ev dn}
    (before : needsPrevious d.site=true → 0<d.i)
    (step : Control.next ent L g d ev=some (some dn)) : needsPrevious dn.site=true → 0<dn.i := by
  obtain ⟨s,i,v⟩ := d
  cases s <;> simp only [Control.next,advance] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals dsimp only
  all_goals first | exact before | exact fun _ => before rfl | (intro h; cases h; done) |
    (rw [loop_early]; simp) | (intro; omega)

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

/-! ## Softmax.Ref -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open _root_.PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

/-- The sites of the rescale of the accumulator: from the `o_done` poll to the wait for the
rescale store. -/
@[expose] def Site.late : Site → Bool
  | .waitO | .bar22 | .shfl7 | .shfl8 | .shfl9 | .shfl10 | .store10 | .bar23 | .ldL | .shfl11
  | .shfl12 | .ldO | .waitLdO | .bar24 | .stO | .waitStO => true
  | _ => false

/-- The first iteration goes directly from the reduction to P publication.
Consequently the O poll, and with it every site of the rescale (the load and the store of the
accumulator), can occur only on a later iteration. -/
structure Ref (t : Nat) (d : D) (c : Cnt) : Prop where
  ledger : c = counts t d
  late : d.site.late = true → 0 < d.i

theorem Ref.oWait {t d c} (r : Ref t d c) : d.site = .waitO → 0 < d.i :=
  fun h => r.late (by rw [h]; rfl)

theorem initial_ref (t : Nat) : Ref t {} ⟨0,0,0⟩ :=
  ⟨by simp [counts,Site.afterO,Site.afterS],nofun⟩

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

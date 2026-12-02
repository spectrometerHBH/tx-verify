-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.TmlFa4Fwd.Proof.Iface.Contract
public import Kernels.TmlFa4Fwd.Assumptions.WellFormed
public import Lemmas.V5.Progress.Bar

public section

/-! # Progress at a CTA barrier

A pending thread whose last event is a `bar.sync` that has not returned steps
(`bar_steps`, design section 3e), by `V5.Progress.bar_sync_steps`: the barrier's group is
`Iface.barGroup id` with the count `Iface.barCount id` (`SchedFacts.bar_group`, `bar_count`:
`shape`, `sources`), and the lag of a participant that has not made the waiter's arrival is the
time table's `Iface.BarLag`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Progress
open PTX PTX.V5 PTX.V5.Progress Iface

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The shape of each CTA barrier the kernel uses**: its group and its count. -/
theorem shape (hp : Pre p L m) {id : Nat} (hne : (barGroup id).Nonempty) :
    NamedBar.Shape L (barCount id) (barGroup id) id := by
  have hb := hp.block
  have hid : id < 13 := by
    by_contra h
    obtain ⟨w, hw⟩ := hne
    simp [barGroup, barStart, barTmem, barSoft, show ¬ id = 0 by omega,
      show ¬ id = 2 by omega, show ¬ id = 11 by omega, show ¬ id = 12 by omega,
      show ¬ (3 ≤ id ∧ id < 11) by omega] at hw
  have hid1 : id ≠ 1 := by
    rintro rfl
    obtain ⟨w, hw⟩ := hne
    simp [barGroup, barStart, barTmem, barSoft] at hw
  refine ⟨Finset.card_pos.mpr hne, ?_, ?_, by omega⟩
  · rw [hb]
    interval_cases id <;> first | exact absurd rfl hid1 |
      (simp [CtaBarrier.target, CtaBarrier.warps, barCount, barGroup, barStart, barTmem,
        barTmemCount, barSoft]; done) |
      (simp [CtaBarrier.target, barCount, barGroup, barStart, barTmem, barSoft]; decide)
  · intro w hw
    rw [hb]
    interval_cases id <;> first | exact absurd rfl hid1 |
      (simp [barGroup, barStart, barTmem, barSoft] at hw; omega)

/-- **The arrivals on a CTA barrier** are lanes of its group passing its count. -/
theorem sources (ht : ThreadFacts L X) (id : Nat) :
    NamedBar.Sources L X (barCount id) (barGroup id) id := by
  rintro ⟨h, i⟩ pc cnt ⟨md, he⟩ hh
  exact ⟨ht.sched.bar_group hh he, ht.sched.bar_count hh he rfl⟩

/-- The kernel's assumptions are kept by every in-order extension. -/
theorem wfStepAll : Assumption.WfStep (fun _ => true) L kernel m Assumptions.all :=
  fun X Y hX hle hord hr => Assumptions.wfStep X Y hX hle
    (fun e r h1 h2 j pc sp hj _ hlt hno => hord e r h1 h2 j pc sp hj rfl hlt hno) hr

/-- **A thread blocked at a `bar.sync` steps** (design section 3e). -/
theorem bar_steps (hp : Pre p L m) {T : TileMap} (hc : Iface.Contract p L m T) {M : Iface.Timed L}
    (hM : ∀ X, Consistent L kernel Assumptions.all m X → Iface.TimeFacts L M X)
    (hs : SafeGoal kernel Assumptions.all L m) (hmax : Maximal L kernel Assumptions.all m X)
    {g : Nat} (hpd : Frame.Pending L X g) (hnr : ¬ Step.Released L X g)
    (hlen : 0 < (X.tr g).length) {id pc : Nat} {cnt : Option Nat}
    (hlast : X.IsBarrier (g, (X.tr g).length - 1) id cnt pc) :
    V5.Progress.Steps M m X (.thread g) := by
  have hX := hmax.1
  have ht := hc.facts X hX
  have hg := hpd.1
  have hcnt : cnt = barCount id := ht.sched.bar_count hg hlast rfl
  subst hcnt
  have hne : (barGroup id).Nonempty := ⟨_, ht.sched.bar_group hg hlast⟩
  exact bar_sync_steps wfStepAll (fun Y hY h => hs.2 Y hY (by simp [Unsafe, h])) hmax hpd hnr
    hlen hlast (shape hp hne) (sources ht id)
    ((hM X hX).bar.lag (safe_noUb (hs.2 X hX)) hg hpd hnr hlen hlast)

end
end PTX.Kernels.TmlFa4Fwd.Proof.Progress

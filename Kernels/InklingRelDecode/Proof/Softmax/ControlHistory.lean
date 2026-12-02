-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Softmax.ControlTrace

/-! ## Softmax.Producer -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open _root_.PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

@[expose] def beforeArrival (r : Nat) (d : D) := d.i≤r ∧ d.site≠.epilogue

theorem arrival_clock {r d} (h : beforeArrival r d) : time d≤Lib.Slots.probArrival r ∧
    (time d=Lib.Slots.probArrival r → d.site=.arrive ∧ d.i=r) := by
  obtain ⟨s,i,v⟩ := d
  obtain ⟨le,live⟩ := h
  change i≤r at le
  change s≠.epilogue at live
  have last (s : Site) : s.position=90 → s=.arrive := by
    cases s <;> first | decide | (rename_i j; revert j; decide +kernel)
  have bound := position_bound s
  unfold time Lib.Slots.probArrival
  split
  · simp only [Lib.Slots.enter,Lib.Slots.softmax,Lib.Slots.frame]; omega
  · simp only [Lib.Slots.reuse,Lib.Slots.softmax,Lib.Slots.frame]; omega
  · rename_i j _
    have := j.isLt
    simp only [Lib.Slots.softmax,Lib.Slots.frame]; omega
  · contradiction
  · simp only [Lib.Slots.softmax,Lib.Slots.frame,Lib.Slots.stride]
    exact ⟨by omega,fun eq => ⟨last s (by omega),by omega⟩⟩

set_option maxRecDepth 4096 in
theorem before_arrival_step {r g d ev dn} {ent : Entry} {L : Launch}
    (lane : g%L.block=0) (hi : r<ent.limit)
    (h : beforeArrival r d) (absent : d.site=.arrive → d.i≠r)
    (step : Control.next ent L g d ev=some (some dn)) : beforeArrival r dn := by
  obtain ⟨s,i,v⟩ := d
  obtain ⟨le,live⟩ := h
  change i≤r at le
  change s=.arrive → i≠r at absent
  have loop (j : Nat) (small : j≤r) : loopSite ent 0 j ≠ .epilogue := by
    simp [loopSite,show j≠ent.limit by omega]
    split <;> decide
  cases s <;> simp only [Control.next,lane,Nat.zero_mod,ite_true] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals simp only [beforeArrival,advance]
  all_goals try solve | constructor <;> first | exact le | (intro eq; cases eq)
  all_goals try exact ⟨le,loop i le⟩
  have lt := absent rfl
  exact ⟨by omega,loop _ (by omega)⟩

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

/-! ## Softmax.RefNext -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX Control

set_option maxRecDepth 100000

private theorem other_pc (s : Site) (a : s ≠ .waitS) (b : s ≠ .waitO) (c : s ≠ .arrive) :
    s.pc ≠ 1257 ∧ s.pc ≠ 2239 ∧ s.pc ≠ 1013 := by
  cases s <;> first | contradiction | decide | exact bias_other true _ | exact bias_other false _

private theorem loop_not_late (e : Entry) (t i : Nat) : (loopSite e t i).late = false := by
  unfold loopSite; split_ifs <;> rfl

private theorem other {ent : Entry} {L : Launch} {g i : Nat} {s : Site} {v : Carry}
    {ev : Event} {dn : D} (ow : s.late = true → 0 < i)
    (pc : ev.pc = s.pc) (hs : s ≠ .waitS) (ho : s ≠ .waitO) (ha : s ≠ .arrive)
    (hn : Control.next ent L g ⟨s,i,v⟩ ev = some (some dn)) :
    Ref (g%L.block) dn ((counts (g%L.block) ⟨s,i,v⟩).bump ev) := by
  obtain ⟨a,b,c⟩ := other_pc s hs ho ha
  rw [bump_other _ _ (pc ▸ a) (pc ▸ b) (pc ▸ c)]
  cases s <;> try contradiction
  all_goals simp only [Control.next] at hn
  all_goals repeat' split at hn
  all_goals try contradiction
  all_goals cases hn
  all_goals try subst i
  all_goals constructor
  all_goals first
    | rfl | (intro h; cases h; done) | (intro h; change 0 < i; omega)
    | (intro eq; rw [loop_not_late] at eq; cases eq)
    | (intro _; exact ow rfl)
    | (simp only [advance,counts_loop]; rfl)
    | (simp only [advance,counts_loop]; simp_all [counts,Site.afterS,Site.afterO])

theorem ref_next {ent : Entry} {L : Launch} {g : Nat} {d dn : D} {ev : Event} {c : Cnt}
    (inv : Inv ent (g%L.block) d)
    (ref : Ref (g%L.block) d c) (pc : ev.pc = d.site.pc)
    (hn : Control.next ent L g d ev = some (some dn)) :
    Ref (g%L.block) dn (c.bump ev) := by
  obtain ⟨s,i,v⟩ := d
  obtain ⟨rfl,ow⟩ := ref
  by_cases hs : s = .waitS
  · subst s
    obtain ⟨p,k⟩ := ev
    cases pc
    simp only [Control.next] at hn
    split at hn <;> try contradiction
    rename_i _ _ _ ok _ _
    cases ok <;> cases hn <;> constructor <;> first | rfl | (intro h; cases h)
  by_cases ho : s = .waitO
  · subst s
    have positive : 0 < i := ow rfl
    obtain ⟨p,k⟩ := ev
    cases pc
    simp only [Control.next] at hn
    split at hn <;> try contradiction
    rename_i _ _ _ ok _ _
    cases ok <;> cases hn <;> constructor <;> first
      | rfl | (intro h; cases h; done) | exact fun _ => positive |
      (simp [counts,Cnt.bump,Site.afterS,Site.afterO,V5.okPollAt]; omega)
  by_cases ha : s = .arrive
  · subst s
    have lead := inv.lead rfl
    cases hn
    constructor
    · rw [show (advance ent (g%L.block) ⟨.arrive,i,v⟩) =
          ⟨loopSite ent (g%L.block) (i+1),i+1,v⟩ by rfl,counts_loop]
      have noPoll (p : Nat) (h : p ≠ 1013) : V5.okPollAt p ev = false := by
        obtain ⟨_,k⟩ := ev
        cases pc
        cases k <;> try rfl
        rename_i _ _ ok _ _
        cases ok <;> simp_all [V5.okPollAt]; omega
      simp [Cnt.bump,counts,Site.afterS,Site.afterO,noPoll _ (by decide : 1257 ≠ 1013),
        noPoll _ (by decide : 2239 ≠ 1013),lead,pc,Site.pc]
    · intro h
      change (loopSite ent (g%L.block) (i+1)).late = true at h
      rw [loop_not_late] at h
      cases h
  exact other ow pc hs ho ha hn

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

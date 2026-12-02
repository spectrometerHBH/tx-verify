-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Lib.LaneWords
public import Kernels.InklingRelDecode.Proof.Softmax.ControlFacts

/-! ## Softmax.MeasureNext -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX Control

set_option maxRecDepth 100000

private theorem loop_upper (e : Entry) (t i : Nat) (v : Carry) :
    measure e ⟨loopSite e t i,i,v⟩ ≤ 91*(e.limit-i)+90 := by
  unfold loopSite; split_ifs <;> simp only [measure,Site.position] <;> omega

theorem measure_next {e L g d dn ev} (hi : Inv e (g%L.block) d)
    (h : Control.next e L g d ev = some (some dn)) :
    measure e dn + ev.counts.toNat ≤ measure e d := by
  have cnt : ev.counts.toNat ≤ 1 := by cases ev.counts <;> decide
  obtain ⟨s,i,v⟩ := d
  cases s with
  | arrive | bar21 =>
    have lt := hi.loop nofun nofun nofun (fun _ => nofun)
    simp only [Control.next] at h
    repeat' split at h
    all_goals cases h
    all_goals first
      | (apply Nat.le_trans (Nat.add_le_add (loop_upper ..) cnt); simp only [measure,Site.position]
         change i<e.limit at lt; omega)
      | (simp only [measure,Site.position]; omega)
  | pre j =>
    cases h
    by_cases bound : j.val+1<64
    · simp only [dite_eq_left bound,measure]; omega
    · simp only [dite_eq_right bound]
      exact Nat.le_trans (Nat.add_le_add (loop_upper ..) cnt) (by
        change _ ≤ 91*(e.limit-i)+(154-j.val); omega)
  | bar0 =>
    cases h
    by_cases enabled : preEnabled e (g%L.block)
    · simp only [enabled,↓reduceIte,measure]; omega
    · simp only [Bool.not_eq_true] at enabled
      simp only [enabled,Bool.false_eq_true,↓reduceIte]
      exact Nat.le_trans (Nat.add_le_add (loop_upper ..) cnt) (by
        change _ ≤ 91*(e.limit-i)+155; omega)
  | waitS | waitO =>
    obtain ⟨p,k⟩ := ev
    cases k with
    | wait l q ok a sc =>
      cases ok <;> cases h <;> simp [measure,Site.position,Event.counts]
    | _ => cases h
  | epilogue => cases h
  | _ =>
    simp only [Control.next] at h
    repeat' split at h
    all_goals try contradiction
    all_goals cases h
    all_goals simp only [measure,Site.position]
    all_goals omega

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

/-! ## Softmax.Time -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX Control

@[expose] def time (d : D) : Nat :=
  match d.site with
  | .setMaxReg => Lib.Slots.enter | .bar0 => Lib.Slots.reuse | .pre j => 293+4*j.val
  | .epilogue => Lib.Slots.finish
  | s => Lib.Slots.softmax d.i+s.position

theorem time_floor (d : D) : 2 ≤ time d := by
  unfold time
  split
  · decide
  · decide
  · exact Nat.le_trans (by decide : 2 ≤ 293) (Nat.le_add_right ..)
  · decide
  · change 2 ≤ 1000 + 400*d.i + 200 + _
    omega

theorem arrive_time (i : Nat) (v : Carry) :
    time ⟨.arrive,i,v⟩ = Lib.Slots.probArrival i := rfl

theorem poll_times (i : Nat) (v : Carry) :
    time ⟨.waitS,i,v⟩ = Lib.Slots.scoreWait i ∧ time ⟨.waitO,i,v⟩ = Lib.Slots.doneWait i := by
  exact ⟨rfl,rfl⟩

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

/-! ## Softmax.RegLedger -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX Control

theorem reg_ledger (s : Site) :
    Lib.ledgerOk s.pc (publicationPhase s) (requestPhase s) = true := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

theorem request_group (s : Site) (h : s.pc ∈ Lib.requestPcs) : Lib.dataReq s.pc = true := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

/-! ## Softmax.ShuffleCount -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open _root_.PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

/-- The sites whose event is a warp shuffle. -/
@[expose] def Site.isShuffle : Site → Bool
  | .shfl4 | .shfl5 | .shfl6 | .shfl7 | .shfl8 | .shfl9 | .shfl10 | .shfl11 | .shfl12 => true
  | _ => false

/-- Shuffles of round `i` done before the site. -/
@[expose] def shflInRound (s : Site) (i : Nat) : Nat :=
  match s with
  | .shfl4 => 0
  | .ldS | .waitLd | .shfl5 => 1
  | .shfl6 => 2
  | .waitO | .bar22 | .shfl7 => 3
  | .shfl8 => 4
  | .shfl9 => 5
  | .shfl10 => 6
  | .store10 | .bar23 | .ldL | .shfl11 => 7
  | .shfl12 => 8
  | .ldO | .waitLdO | .bar24 | .stO | .waitStO | .bar20 | .tmemSt | .tmemWait | .bar21
  | .arrive => if i=0 then 3 else 9
  | _ => 0

/-- The shuffles done since the Softmax handoff. -/
@[expose] def shflCount (d : D) : Nat := Lib.shflBase d.i+shflInRound d.site d.i

private theorem loop_in (e t i) : shflInRound (loopSite e t i) i=0 := by
  unfold loopSite
  split <;> first | rfl | (split <;> rfl)

theorem shfl_next {ent L g d ev dn} (before : needsPrevious d.site=true → 0<d.i)
    (step : Control.next ent L g d ev=some (some dn)) :
    shflCount dn=shflCount d+d.site.isShuffle.toNat := by
  obtain ⟨s,i,v⟩ := d
  have pos : needsPrevious s=true → 0 < i := before
  cases s <;> simp only [Control.next,advance] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals simp only [shflCount,Site.isShuffle]
  all_goals try rw [loop_in]
  all_goals simp only [shflInRound,Lib.shflBase,Bool.toNat_true,Bool.toNat_false,Nat.add_zero,
    Nat.add_one_ne_zero,ite_false]
  all_goals first | omega | (split <;> omega) | (have := pos rfl; split <;> omega)

set_option maxRecDepth 10000 in
/-- The loop leaves for the epilogue only at its limit. -/
theorem epilogue_limit {ent L g d ev dn}
    (step : Control.next ent L g d ev=some (some dn)) (site : dn.site=.epilogue) :
    dn.i=ent.limit := by
  obtain ⟨s,i,v⟩ := d
  cases s <;> simp only [Control.next,advance,loopSite] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals first | assumption | (simp at site)

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

/-! ## Softmax.Ledger -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX Control

theorem counts_loop (e : Entry) (t i : Nat) (v : Carry) :
    counts t ⟨loopSite e t i,i,v⟩ = ⟨i,i-1,if t%128=0 then i else 0⟩ := by
  unfold loopSite
  split <;> first | rfl | (split <;> rfl)

/-- Away from the three object sites none of the three counts changes. -/
theorem bump_other (c : Cnt) (ev : Event) (hs : ev.pc ≠ 1257) (ho : ev.pc ≠ 2239)
    (hp : ev.pc ≠ 1013) : c.bump ev = c := by
  have ok (pc : Nat) (hne : ev.pc ≠ pc) : V5.okPollAt pc ev = false := by
    obtain ⟨p,k⟩ := ev
    cases k <;> try rfl
    rename_i _ _ success _ _
    cases success <;> simp_all [V5.okPollAt]
  simp [Cnt.bump,ok _ hs,ok _ ho,beq_eq_false_iff_ne.mpr hp]

theorem bias_other (b : Bool) (j : Fin 64) :
    let p := if b then (Site.pre j).pc else (Site.nxt j).pc
    p ≠ 1257 ∧ p ≠ 2239 ∧ p ≠ 1013 := by
  revert b j; decide +kernel

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

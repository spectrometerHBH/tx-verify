-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Epilogue.Control.Machine
public import Lemmas.Flow.PollRounds
public import Kernels.InklingRelDecode.Proof.Lib.Slots

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue
open PTX PTX.Flow PTX.Proof Control

/-- The number of successful final polls in this lane's prefix. -/
@[expose] def polls (d : D) : Nat := if d.site = .wait then 0 else 1

end PTX.Kernels.InklingRelDecode.Proof.Epilogue
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue
open PTX PTX.Flow PTX.Proof Control

@[expose] def Ref (d : D) (n : Nat) : Prop := n = polls d

theorem ref_init : Ref {} 0 := rfl

end PTX.Kernels.InklingRelDecode.Proof.Epilogue
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue
open PTX PTX.Flow PTX.Proof Control

theorem final_only (s : Site) (h : s ≠ .wait) : s.pc ≠ 2565 := by
  cases s <;> first | contradiction | decide | (rename_i j; revert j; decide +kernel)

theorem bump_away {ev : Event} (hp : ev.pc ≠ 2565) : okPollAt 2565 ev = false := by
  obtain ⟨p,k⟩ := ev
  cases k <;> try rfl
  rename_i _ _ ok _ _
  cases ok <;> simp_all [okPollAt]

end PTX.Kernels.InklingRelDecode.Proof.Epilogue
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue
open PTX PTX.Flow PTX.Proof Control

private theorem stores_past (n : Nat) : storeAt n ≠ .wait := by
  unfold storeAt; split <;> nofun

private theorem gate_past (a b : Bool) : firstStore a b ≠ .wait := by
  cases a <;> cases b <;> decide

theorem ref_next {ent L g d dn ev n} (ref : Ref d n) (pc : ev.pc = d.site.pc)
    (hn : Control.next ent L g d ev = some (some dn)) :
    Ref dn (n+(okPollAt 2565 ev).toNat) := by
  obtain ⟨s,v⟩ := d
  obtain rfl := ref
  by_cases h : s=.wait
  · subst s
    obtain ⟨p,k⟩ := ev
    cases pc
    simp only [Control.next] at hn
    split at hn <;> try contradiction
    rename_i _ _ _ ok _ _
    cases ok <;> cases hn
    · rfl
    · cases ent.skip <;> simp [Ref,polls,okPollAt,gate_past]
  · have off := bump_away (pc ▸ final_only s h)
    simp only [Ref,polls,off,Bool.toNat_false,Nat.add_zero,ite_eq_right h]
    cases s <;> try contradiction
    all_goals simp only [Control.next] at hn
    all_goals repeat' split at hn
    all_goals try contradiction
    all_goals cases hn
    all_goals simp [gate_past,stores_past]

end PTX.Kernels.InklingRelDecode.Proof.Epilogue
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue
open PTX PTX.Flow Control

/-- The output words occupy consecutive positions between the optional LSE store and the join. -/
@[expose] def Site.position : Site → Nat
  | .wait => 0 | .shfl => 1 | .load => 2 | .waitLd => 3 | .lse => 4
  | .store j => 5+j.val | .join => 69 | .setMax => 70 | .roleWord => 71
  | .sync1 => 72 | .sync0 => 73 | .dealloc => 74 | .exit => 75

@[expose] def measure (d : D) := 75-d.site.position

theorem position_bound (s : Site) : s.position ≤ 75 := by
  cases s <;> simp only [Site.position] <;> omega

theorem measure_bound (d : D) : measure d ≤ 75 := Nat.sub_le ..

end PTX.Kernels.InklingRelDecode.Proof.Epilogue
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue
open PTX PTX.Flow Control

@[expose] def startTime := Lib.Slots.finish
@[expose] def time (d : D) := startTime + 4*d.site.position

theorem time_floor (d : D) : 2 ≤ time d :=
  Nat.le_trans (by decide : 2 ≤ startTime) (Nat.le_add_right ..)

theorem final_wait_time (v : Value) : time ⟨.wait,v⟩ = Lib.Slots.finalWait :=
  Nat.add_zero Lib.Slots.finish

theorem final_bar_times (v : Value) :
    time ⟨.join,v⟩ = startTime+276 ∧ time ⟨.sync1,v⟩ = startTime+288 ∧
      time ⟨.sync0,v⟩ = startTime+292 := ⟨rfl,rfl,rfl⟩

end PTX.Kernels.InklingRelDecode.Proof.Epilogue
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue
open PTX PTX.Flow Control

private theorem store_after (j : Fin 64) : (Site.store j).position < (storeAt (j.val+1)).position :=
  (by decide +kernel : ∀ k : Fin 64, (Site.store k).position < (storeAt (k.val+1)).position) j

private theorem gate_after (a b : Bool) : 3 < (firstStore a b).position := by
  cases a <;> cases b <;> decide

theorem measure_next {e L g d dn ev} (h : Control.next e L g d ev = some (some dn)) :
    measure dn + ev.counts.toNat ≤ measure d := by
  have cnt : ev.counts.toNat ≤ 1 := by cases ev.counts <;> decide
  have bound := position_bound dn.site
  obtain ⟨s,v⟩ := d
  cases s with
  | wait =>
    obtain ⟨p,k⟩ := ev
    cases k with
    | wait l q ok a sc =>
      cases ok <;> cases h
      · exact Nat.le_refl _
      · change 75-(if e.skip then firstStore e.valid (lead (g%L.block)) else Site.shfl).position
            + 1 ≤ 75
        split
        · have lo := gate_after e.valid (lead (g%L.block)); omega
        · decide
    | _ => cases h
  | store j =>
    cases h
    have lt := store_after j
    change 75-(storeAt (j.val+1)).position+_ ≤ 75-(Site.store j).position
    have bd := position_bound (storeAt (j.val+1)); omega
  | waitLd =>
    cases h
    have lo := gate_after e.valid (lead (g%L.block))
    change 75-(firstStore e.valid (lead (g%L.block))).position+_ ≤ 72
    omega
  | sync0 =>
    cases h
    unfold measure
    split <;> simp only [Site.position] <;> omega
  | shfl =>
    simp only [Control.next] at h
    split at h <;> try contradiction
    cases h
    change 73+_ ≤ 74; omega
  | exit => cases h
  | _ =>
    cases h
    simp only [measure,Site.position]
    omega

end PTX.Kernels.InklingRelDecode.Proof.Epilogue
end

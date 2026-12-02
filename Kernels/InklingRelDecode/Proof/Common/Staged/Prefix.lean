-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Tactics.KernelRfl
public import Kernels.InklingRelDecode.Proof.Lib.Frame5

/-! ## Common.UbPrefix -/

section

public section

/-! # How producer lemmas state undefined behaviour

A producer lemma never takes the global no-undefined-behaviour hypothesis. It takes the lane prefix
`NoUbBefore X g k` (free from `noUbBefore_of_get` at a known event), the whole-lane form
`NoUbLane`, or
`NoUbOutside L X`: an undefined-behaviour event occurs only in a data lane
(`g % L.block < 128`)
at a pc from 574 on (the softmax, the epilogue and the shared exit; the prologue's pcs are
excluded by `Prologue.Export.noUb_prologue`). Every worker lane is then fault-free
(`NoUbOutside.worker`). -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX
variable {L : Launch}

/-- The pcs of the softmax and epilogue regions and the exit. -/
@[expose] def SoftEpiPc (pc : Nat) : Prop := 574 ≤ pc

/-- Undefined behaviour occurs only in a data lane at a pc from 574 on. -/
@[expose] def NoUbOutside (L : Launch) (X : Execution) : Prop :=
  ∀ g k pc f, X.get (g,k) = some ⟨pc,.ub f⟩ → g % L.block < 128 ∧ SoftEpiPc pc

/-- No event of the lane is undefined behaviour. -/
@[expose] def NoUbLane (X : Execution) (g : Nat) : Prop := Frame5.NoUbBefore X g (X.tr g).length

/-- A worker lane (index 128 or more in its block) never faults. -/
theorem NoUbOutside.worker {L : Launch} {X : Execution} (h : NoUbOutside L X) {g : Nat}
    (hw : 128 ≤ g % L.block) : NoUbLane X g := by
  rintro j _ ⟨pc,kd⟩ he f rfl
  have := (h g j pc f he).1
  omega

/-- A lane that exited has no undefined-behaviour event: both end the lane's thread. -/
theorem NoUbLane.of_exit {m : Mem0} {X : Execution} {g k pc : Nat}
    (hX : Consistent L kernel Assumptions.all m X) (exit : X.get (g, k) = some ⟨pc, .exit⟩) :
    NoUbLane X g := by
  intro j hj e he f hf
  obtain ⟨pj, kd⟩ := e
  change kd = .ub f at hf
  subst hf
  have last := Execution.exit_last hX (V5.Frame.lt_of_get hX exit) exit
  have le := Frame5.ub_last hX he exit
  have : j = k := by change j < (X.tr g).length at hj; omega
  subst this
  rw [he] at exit
  cases exit

theorem NoUbLane.before {X : Execution} {g : Nat} (h : NoUbLane X g) (k : Nat) :
    Frame5.NoUbBefore X g k := by
  intro j hj e he
  exact h j (by
    have := (List.getElem?_eq_some_iff.mp he).1
    exact this) e he

theorem NoUbLane.kind {X : Execution} {g k : Nat} {e : Event} (h : NoUbLane X g)
    (he : X.get (g,k) = some e) : ∀ f, e.kind ≠ .ub f :=
  h k (List.getElem?_eq_some_iff.mp he).1 e he

theorem NoUbBefore.mono {X : Execution} {g j k : Nat} (h : Frame5.NoUbBefore X g k) (le : j ≤ k) :
    Frame5.NoUbBefore X g j := fun u hu => h u (by omega)

/-- A known nonfaulting event extends the prefix of its own lane. -/
theorem NoUbBefore.succ {m : Mem0} {X : Execution} {g k : Nat} {e : Event}
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k) = some e)
    (hk : ∀ f, e.kind ≠ .ub f) : Frame5.NoUbBefore X g (k+1) := by
  intro u hu e' he'
  rcases Nat.lt_or_ge u k with h|h
  · exact Frame5.noUbBefore_of_get hX he u h e' he'
  · obtain rfl : u = k := by omega
    rw [he] at he'
    cases he'
    exact hk

theorem noUbUpto {m : Mem0} {X : Execution} {g k j : Nat} {e : Event}
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k) = some e)
    (hk : ∀ f, e.kind ≠ .ub f) (le : j ≤ k+1) : Frame5.NoUbBefore X g j :=
  NoUbBefore.mono (NoUbBefore.succ hX he hk) le

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.Occurs -/

section

public section

/-! # An event at a position of a lane's trace, or the lane's next event

`Occurs L X g k ev`: `ev` is the event at position `k` of lane `g`, or `k` is the end of the lane's
trace and the thread semantics fires `ev` from the lane's state there. A fact about the state
that fires an event (an event's address, its role) is proved for `Occurs`, so that it holds of the
event a pending lane is about to perform, which is in no execution yet. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof

/-- The local steps of lane `g` from `t` to `t1`. -/
abbrev TauTo (L : Launch) (g : Nat) (t t1 : TState) : Prop :=
  Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t1

@[expose] def Occurs (L : Launch) (X : Execution) (g k : Nat) (ev : Event) : Prop :=
  X.get (g, k) = some ev ∨ (g < L.threads ∧ k = (X.tr g).length ∧ Frame5.NoUbBefore X g k ∧
    ∃ t t1 mm u, Run kernel Assumptions.all L g {} (X.tr g) (some t) ∧
      TauTo L g t t1 ∧
      out kernel Assumptions.all L g t1 = .ev mm ∧ Fires t1.pc mm ev u)

variable {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {ev : Event}

theorem Occurs.lt (hX : Consistent L kernel Assumptions.all m X) (h : Occurs L X g k ev) :
    g < L.threads := by
  rcases h with h | ⟨hg, -⟩
  · exact V5.Frame.lt_of_get hX h
  · exact hg

theorem Occurs.le (h : Occurs L X g k ev) : k ≤ (X.tr g).length := by
  rcases h with h | ⟨-, rfl, -⟩
  · exact (List.getElem?_eq_some_iff.mp h).1.le
  · exact le_rfl

theorem Occurs.noUb (hX : Consistent L kernel Assumptions.all m X) (h : Occurs L X g k ev) :
    Frame5.NoUbBefore X g k := by
  rcases h with h | ⟨-, -, nu, -⟩
  · exact Frame5.noUbBefore_of_get hX h
  · exact nu

end PTX.Kernels.InklingRelDecode.Proof

end
end

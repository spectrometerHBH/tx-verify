-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Lemmas.Hw.Step.BarArrival
import Lemmas.Hw.Step.BulkWait
public import Kernels.InklingRelDecode.Proof.Common.ControlSound
import Kernels.InklingRelDecode.Proof.Ref.StartupV5

/-! ## Common.StartupEvents -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

theorem fcount {k : Nat} {σ : (thread Q L g).D}
    (h : V5.Frame.stateAt (thread Q L) X g k = some (some σ)) (c : Cls) :
    σ.2 c = ((X.tr g).take k).countP (cls c) :=
  (Frame5.count_closed (C := thread Q L) (cls c) (fun d => d.2 c) rfl
    (fun _ _ _ _ _ _ _ hn => congrFun (thread_counted_next hn).2 c) k σ h).symm

/-- A fault-free trace prefix has zero faults in the glued machine's ledger. -/
theorem prefix_ub_zero {k : Nat} {s : (thread Q L g).D}
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some s)) (hu : Frame5.NoUbBefore X g k) :
    s.2 .ub = 0 := by
  rw [fcount hs]
  apply List.countP_eq_zero.mpr
  intro e hm
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hm
  rw [List.length_take] at hj
  have hjk : j<k := by omega
  have get : X.get (g,j)=some (((X.tr g).take k)[j]) := by
    change (X.tr g)[j]?=_
    rw [← List.getElem?_take_of_lt hjk]
    exact List.getElem?_eq_getElem _
  have clear := hu j hjk _ get
  generalize ((X.tr g).take k)[j] = ev at *
  cases h : ev.kind <;> first | exact (clear _ h).elim | simp [cls,h]

theorem zero_before_bump {n : Cls → Nat} {ev : Event}
    (h : V5.SiteMachine.bump cls n ev .ub=0) : n .ub=0 := Nat.eq_zero_of_add_eq_zero_right h

theorem enterOf_init : Startup.enterOf (Startup.init L g) = none := by
  unfold Startup.init; split <;> rfl

theorem start_ev (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) {k : Nat}
    {e : Event} {s : Startup.D} {n : Cls → Nat} (he : X.get (g, k) = some e)
    (hσ : V5.Frame.stateAt (thread Q L) X g k = some (some (.inl s, n)))
    (hu : ∀ f, e.kind ≠ .ub f) : Startup.Ev L g s e := by
  obtain ⟨_, _, _, hat, _, hc, hf⟩ := Frame5.fired_siteU
    (fun g hg => thread_sound hp hg) hX he hσ hu
  exact Ref.Startup.shape hp hat hc hf

end PTX.Kernels.InklingRelDecode.Proof

end
end

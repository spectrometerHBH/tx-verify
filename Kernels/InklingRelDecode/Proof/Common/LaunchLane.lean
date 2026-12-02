-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Lemmas.Hw.CtaBarrier.CtaBarrierIdSourceCount
public import Lemmas.V5.Core.Exec
import Lemmas.V5.Domain.Ops
public import Lemmas.Hw.Tmem.Tmem1Protocol
import Lemmas.Protocol.CountNth
import Lemmas.Protocol.NamedBarEarlyMember
import Lemmas.V5.Arith
import Mathlib.Tactic.FinCases
public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Proof.Common.Publication
public import Kernels.InklingRelDecode.Proof.Common.Staged.FollowControl
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
public import Kernels.InklingRelDecode.Spec

/-! ## Common.LaunchLane -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof

noncomputable section
variable {Q : Params} {L : Launch} {g : Nat} {m : Mem0} {X : Execution}

@[expose] def side : (thread Q L g).D → Prop
  | (.inr ⟨.inl (.prologue _),_⟩,_) => g%L.block<128
  | (.inr ⟨.inl (.dispatch _ x),_⟩,_) => g%L.block≥128 ∧ x=BitVec.ofNat 64 (g%L.block/32)
  | (.inr ⟨.inr _,_⟩,_) => False
  | _ => True

theorem select_lane : ∀ tid : Fin 256, Startup.entryOf (BitVec.ofNat 64 (tid.val/32)) =
    if tid.val<128 then .dp else .worker := by decide +kernel

theorem ordinary {s dn : Startup.D} {ev : Event} (site : s.site≠.shfl)
    (step : Startup.succ L g s ev=some (some dn)) : Startup.enterOf dn=none := by
  obtain ⟨site',tm,x,w⟩ := s
  cases site' <;> simp only [Startup.succ] at step
  all_goals repeat' split at step
  all_goals first | contradiction | (cases step; rfl)

theorem side_step {k s sn ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g,k)=some ev) (hs : V5.Frame.stateAt (thread Q L) X g k=some (some s))
    (old : side s) (step : (thread Q L g).next s ev=some (some sn)) : side sn := by
  obtain ⟨s,n⟩ := s
  obtain ⟨sn,nn⟩ := sn
  obtain ⟨next,_⟩ := thread_counted_next step
  rcases s with s|⟨r,d⟩
  · obtain ⟨dn,move,rfl⟩ := thread_start_next next
    by_cases sh : s.site=.shfl
    · have active : Startup.enterOf s=none := by simp [Startup.enterOf,sh]
      obtain ⟨kd,tm,x,w⟩ := s
      cases sh
      change Startup.succ L g ⟨.shfl,tm,x,w⟩ ev = some (some dn) at move
      cases ev with | mk pc kind =>
        cases kind <;> simp only [Startup.succ] at move <;> try contradiction
        have shape := start_ev hp hX he hs (by simp)
        obtain ⟨v,b,eq⟩ := shape
        cases eq
        have ord := startup_ordinal hp hX (List.getElem?_eq_some_iff.mp he).1.le active hs
        have recv := startup_recv hp hX he ord
        subst recv
        cases move
        have small : g%L.block<256 := by rw [hp.block]; exact Nat.mod_lt _ (by decide)
        have test := select_lane ⟨_,small⟩
        change Startup.entryOf (BitVec.ofNat 64 (g%L.block/32)) = _ at test
        unfold V5.SiteMachine.enter T5.gatedExit Startup.enterOf
        dsimp only
        rw [test]
        by_cases low : g%L.block<128
        · simp only [low,↓reduceIte,Option.map_some,sel,side]
        · simpa only [low,↓reduceIte,Option.map_some,sel,side] using
            And.intro (Nat.le_of_not_gt low)
            (rfl : BitVec.ofNat 64 (g%L.block/32) = _)
    · have hx := ordinary sh move
      rw [V5.SiteMachine.enter_none (T5.gatedExit_none.mpr hx)]
      trivial
  · obtain ⟨_,_,rfl⟩ := thread_role_next next
    rcases r with (r|r)
    · cases r <;> exact old
    · exact old

theorem launch_lane {k s} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hk : k≤(X.tr g).length) (hs : V5.Frame.stateAt (thread Q L) X g k=some (some s)) : side s := by
  induction k generalizing s with
  | zero =>
    rw [V5.Frame.stateAt_zero] at hs
    cases hs
    rw [thread_init_eq]
    trivial
  | succ k ih =>
    have get := List.getElem?_eq_getElem (l := X.tr g) (i := k) (by omega)
    rw [V5.Frame.stateAt_succ get] at hs
    rcases prev : V5.Frame.stateAt (thread Q L) X g k with _|_|s' <;> rw [prev] at hs <;>
      try solve | cases hs
    exact side_step hp hX get prev (ih (by omega) prev) hs

theorem data_warp {k w d n} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hk : k≤(X.tr g).length) (hs : V5.Frame.stateAt (thread Q L) X g k =
      some (some (.inr ⟨.inl (.prologue w),d⟩,n))) : g%L.block<128 :=
  launch_lane hp hX hk hs

theorem no_stub {k r d n} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hk : k≤(X.tr g).length) (hs : V5.Frame.stateAt (thread Q L) X g k =
      some (some (.inr ⟨.inr r,d⟩,n))) : False := launch_lane hp hX hk hs
theorem worker_warp {k w x d n} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hk : k≤(X.tr g).length) (hs : V5.Frame.stateAt (thread Q L) X g k =
      some (some (.inr ⟨.inl (.dispatch w x),d⟩,n))) :
    128≤g%L.block ∧ x=BitVec.ofNat 64 (g%L.block/32) := launch_lane hp hX hk hs

/-- **A worker lane's states are the startup's and the dispatch warp's.** -/
theorem worker_lane {k s} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hw : 128 ≤ g % L.block) (hk : k ≤ (X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some s)) :
    (∃ d n, s = (.inl d, n)) ∨ ∃ w x d n, s = (.inr ⟨.inl (.dispatch w x), d⟩, n) := by
  have h := launch_lane hp hX hk hs
  obtain ⟨σ, n⟩ := s
  rcases σ with σ | ⟨r, d⟩
  · exact .inl ⟨σ, n, rfl⟩
  · rcases r with (r | r)
    · cases r with
      | prologue w => exact absurd h (by simp only [side]; omega)
      | dispatch w x => exact .inr ⟨w, x, d, n, rfl⟩
    · exact absurd h id

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.PublicationPrefix -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5
noncomputable section

@[expose] def publication {Q L g} : (thread Q L g).D → Nat
  | (.inr ⟨.inl (.dispatch _ _),s⟩,_) => workerPublication s
  | (.inr ⟨.inl (.prologue _),s⟩,_) => dataPublication s
  | _ => 0

private theorem startup_clear (s : Startup.Site) : s.pc ∉ Lib.barOneSites := by
  cases s <;> first | decide | (rename_i r; cases r <;> decide)

private theorem enter_phase {Q L g} (s : Startup.D) (n : Cls → Nat) :
    publication (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s,n) = 0 := by
  obtain ⟨s,t,x,w⟩ := s
  cases s <;> first | rfl | (rename_i r; cases r <;> rfl)

private theorem phase_next {Q L g} {s sn : (thread Q L g).D} {ev}
    (hn : (thread Q L g).next s ev = some (some sn)) :
    publication sn = publication s + if (thread Q L g).pc s ∈ Lib.barOneSites then 1 else 0 := by
  obtain ⟨s,n⟩ := s
  obtain ⟨sn,nn⟩ := sn
  obtain ⟨step,_⟩ := thread_counted_next hn
  rcases s with s | ⟨r,s⟩
  · obtain ⟨_,_,rfl⟩ := thread_start_next step
    rw [enter_phase]
    change 0 = 0 + if s.site.pc ∈ Lib.barOneSites then 1 else 0
    simp [startup_clear]
  · obtain ⟨_,sub,rfl⟩ := thread_role_next step
    rcases r with r | r
    · cases r with
      | dispatch w x => exact worker_publication_next sub
      | prologue w => exact data_publication_next sub
    · cases sub

private def phaseTable (Q L) : RoleTable (thread Q L) where
  J _ _ := True
  Ev g s e := Execution.isBarId 1 e = decide ((thread Q L g).pc s ∈ Lib.barOneSites)

/-- The phase is the exact count on the trace before this state. This induction
uses only tracking of the control machine, including at worker dispatch. -/
theorem publication_prefix {Q L m X g k s} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hg : g < L.threads)
    (nu : NoUbBefore X g k) (hs : V5.Frame.stateAt (thread Q L) X g k = some (some s)) :
    ((X.tr g).take k).countP (Execution.isBarId 1) = publication s := by
  apply RoleTable.countInvU (T := phaseTable Q L) (fun g hg => thread_sound hp hg) hX
    (S := fun g => g < L.threads) _ _ hg (Execution.isBarId 1)
    (P := fun d n => n = publication d) _ _ k _ nu hs
  · exact ⟨fun _ _ _ _ _ _ _ _ _ _ hc fire _ => Lib.barOne_fires hp.block hc fire⟩
  · exact fun g hg k => ⟨control_tracked hp hX g k hg,fun _ _ => trivial⟩
  · exact (enter_phase ..).symm
  · intro d e dn n _ _ hit prev step _
    rw [phase_next step,←prev]
    change Execution.isBarId 1 e = decide _ at hit
    simp [hit]

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

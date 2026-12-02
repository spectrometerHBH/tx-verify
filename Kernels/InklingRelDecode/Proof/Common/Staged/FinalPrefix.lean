-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.Staged.FollowControl

/-! ## Common.FinalPrefix -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5
noncomputable section

abbrev finalPos {Q L g} (s : (thread Q L g).D) := Lib.afterFinal ((thread Q L g).pc s)

private theorem startup_clear (s : Startup.Site) :
    Lib.afterFinal s.pc = 0 ∧ Lib.finalSync s.pc = false := by
  cases s <;> first | decide | (rename_i r; cases r <;> decide)

private theorem enter_phase {Q L g} (s : Startup.D) (n : Cls → Nat) :
    finalPos (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s,n) = 0 := by
  obtain ⟨s,t,x,w⟩ := s
  cases s <;> first | rfl | (rename_i r; cases r <;> rfl)

private theorem phase_next {Q L g} {s sn : (thread Q L g).D} {ev}
    (hn : (thread Q L g).next s ev = some (some sn)) :
    finalPos sn = finalPos s + (Lib.finalSync ((thread Q L g).pc s)).toNat := by
  obtain ⟨s,n⟩ := s
  obtain ⟨sn,nn⟩ := sn
  obtain ⟨step,_⟩ := thread_counted_next hn
  rcases s with s | ⟨r,s⟩
  · obtain ⟨_,_,rfl⟩ := thread_start_next step
    rw [enter_phase]
    change 0 = Lib.afterFinal s.site.pc + (Lib.finalSync s.site.pc).toNat
    simp [(startup_clear s.site).1,(startup_clear s.site).2]
  · obtain ⟨_,sub,rfl⟩ := thread_role_next step
    rcases r with r | r
    · cases r with
      | dispatch w x => exact worker_final_next sub
      | prologue w => exact data_final_next sub
    · cases sub

private def phaseTable (Q L) : RoleTable (thread Q L) where
  J _ _ := True
  Ev g s e := e.pc = (thread Q L g).pc s

/-- The phase is the exact count on the trace before this state. This induction
uses only tracking of the control machine, including at worker dispatch. -/
theorem final_prefix {Q L m X g k s} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hg : g < L.threads)
    (nu : NoUbBefore X g k) (hs : V5.Frame.stateAt (thread Q L) X g k = some (some s)) :
    ((X.tr g).take k).countP (fun e => Lib.finalSync e.pc) = finalPos s := by
  apply RoleTable.countInvU (T := phaseTable Q L) (fun g hg => thread_sound hp hg) hX
    (S := fun g => g < L.threads) _ _ hg (fun e => Lib.finalSync e.pc)
    (P := fun d n => n = finalPos d) _ _ k _ nu hs
  · exact ⟨fun _ _ _ _ _ _ _ _ _ _ hc fire _ => EventFrame.fires_source_pc fire⟩
  · exact fun g hg k => ⟨control_tracked hp hX g k hg,fun _ _ => trivial⟩
  · exact (enter_phase ..).symm
  · intro d e dn n _ _ hit prev step _
    rw [phase_next step,←prev]
    change e.pc = _ at hit
    simp only [hit]
    cases Lib.finalSync ((thread Q L g).pc d) <;> rfl

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

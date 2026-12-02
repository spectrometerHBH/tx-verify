-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.Staged.FollowStartup

/-! ## Common.FollowControl -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof

noncomputable section

private def active {Q L g} : (thread Q L g).D → Prop
  | (.inl _,_) => True
  | (.inr ⟨.inl (.dispatch ..),d⟩,_) => WorkerActive d
  | (.inr ⟨.inl (.prologue _),d⟩,_) => DataActive d
  | (.inr ⟨.inr _,_⟩,_) => False

private theorem enter_active {Q L g} (s : Startup.D) (n : Cls → Nat) : active
    (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s,n) := by
  obtain ⟨site,tm,x,w⟩ := s
  cases site <;> try trivial
  rename_i r
  cases r
  · exact nofun
  · exact ⟨nofun,nofun⟩

private theorem active_step {Q L m X g k} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) {s : (thread Q L g).D} {e}
    (he : X.get (g,k) = some e) (hs : V5.Frame.stateAt (thread Q L) X g k = some (some s))
    (h : active s) : AdvancesIn active ((thread Q L g).next s e) := by
  obtain ⟨s,n⟩ := s
  rcases s with s | ⟨r,d⟩
  · rw [next_start]
    exact advances_map (startup_no_stop hp hX he hs) (fun _ => enter_active ..)
  rcases r with r | r
  · cases r with
    | dispatch w x =>
      have next := worker_advances d e h
      change AdvancesIn active ((((workerCode5 Q L g w x).next d e).map
        (Option.map (fun t => Sum.inr ⟨.inl (.dispatch w x),t⟩))).map
          (Option.map fun t => (t,V5.SiteMachine.bump cls n e)))
      rcases hn : (workerCode5 Q L g w x).next d e with _ | _ | t <;> rw [hn] at next <;> exact next
    | prologue w =>
      have next := data_advances d e h
      change AdvancesIn active ((((dataCode5 Q L g w).next d e).map
        (Option.map (fun t => Sum.inr ⟨.inl (.prologue w),t⟩))).map
          (Option.map fun t => (t,V5.SiteMachine.bump cls n e)))
      rcases hn : (dataCode5 Q L g w).next d e with _ | _ | t <;> rw [hn] at next <;> exact next
  · exact h.elim

/-- The control machine follows all seven fragments, for every value of the shared
words. Establish this before interpreting any load across threads. -/
theorem control_tracked {Q L m X} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) :
    V5.Frame.Tracked (thread Q L) X := by
  apply Frame5.tracked_of_followed (J := fun _ => active) (Frame5.inductive_lex (fun _ => 0))
  · intro g _
    exact enter_active ..
  · intro g k d e he hs act _
    have good := active_step hp hX he hs act
    unfold Frame5.StepGood
    rcases hn : (thread Q L g).next d e with _ | _ | t <;> rw [hn] at good
    · exact ⟨nofun,fun _ => nofun⟩
    · exact good.elim
    · exact ⟨nofun,fun d eq => by cases eq; exact good⟩

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

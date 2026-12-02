-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.Staged.FollowControl

/-! ## Common.SoftSite -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof

/-- The role state at a nonfaulting event of the Softmax interior. -/
theorem at_site_inv {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ev)
    (clean : ∀ f, ev.kind≠.ub f) (lo : 574<ev.pc) (hi : ev.pc<2331) :
    ∃ w ent d n, V5.Frame.stateAt (thread Q L) X g k=some (some (softState w ent d n)) ∧
      Softmax.Control.Inv ent (g % L.block) d ∧ ev.pc=d.site.pc := by
  have nu : ∀ pc f, ev ≠ ⟨pc,.ub f⟩ := fun _ f eq => clean f (congrArg Event.kind eq)
  obtain ⟨s,hs,_⟩ := Frame5.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX he nu ⟨control_tracked hp hX g k (V5.Frame.lt_of_get hX he),fun _ _ => trivial⟩
  obtain ⟨_, _, _, _, hinv, _, hfire⟩ :=
    Frame5.fired_siteU (fun g hg => thread_sound hp hg) hX he hs clean
  have loc := EventFrame.fires_source_pc hfire
  obtain ⟨w,ent,d,n,rfl⟩ := (loc ▸ state_role s).softmax lo hi
  exact ⟨w, ent, d, n, hs, hinv.1, loc⟩

/-- The role state at a nonfaulting event of the Softmax interior. -/
theorem at_site {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ev)
    (clean : ∀ f, ev.kind≠.ub f) (lo : 574<ev.pc) (hi : ev.pc<2331) :
    ∃ w ent d n, V5.Frame.stateAt (thread Q L) X g k=some (some (softState w ent d n)) ∧
      ev.pc=d.site.pc := by
  obtain ⟨w, ent, d, n, hs, _, hpc⟩ := at_site_inv hp hX he clean lo hi
  exact ⟨w, ent, d, n, hs, hpc⟩

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.DataStart -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

structure LaunchCounts (n : Cls → Nat) (bars : Nat) : Prop where
  visit : ∀ p, 27≤p → n (.atPc p)=0
  arrival : ∀ l, n (.arrivalTo l)=0
  copy : ∀ l, n (.issueTo l)=0
  poll : ∀ p, 27≤p → n (.poll p)=0
  first : n (.bar 0)=bars
  second : n (.bar 1)=0

theorem launch_counts_init {L g} :
    LaunchCounts (fun _ => 0) (Startup.barriers (Startup.init L g).site) := by
  refine ⟨by simp,by simp,by simp,by simp,?_,rfl⟩
  unfold Startup.init
  split <;> rfl

theorem launch_counts_step {L g d dn n ev} (prev : LaunchCounts n (Startup.barriers d.site))
    (shape : Startup.Ev L g d ev) (move : Startup.succ L g d ev=some (some dn)) :
    LaunchCounts (V5.SiteMachine.bump cls n ev) (Startup.barriers dn.site) := by
  obtain ⟨⟨pc,arr,copy,one⟩,phase⟩ := Startup.startup_ledger shape move
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro p h
    simp [V5.SiteMachine.bump,cls,prev.visit p h,show ev.pc≠p by omega]
  · intro l
    simp [V5.SiteMachine.bump,cls,prev.arrival,arr]
  · intro l
    simp [V5.SiteMachine.bump,cls,prev.copy,copy]
  · intro p h
    have off : V5.okPollAt p ev=false := by
      have ne : ev.pc≠p := by omega
      cases ev with | mk pc kd =>
        cases kd <;> try rfl
        rename_i yes _ _
        cases yes <;> simp_all [V5.okPollAt]
    simp [V5.SiteMachine.bump,cls,prev.poll p h,off]
  · change n (.bar 0)+(if Execution.isBarId 0 ev then 1 else 0)=_
    rw [prev.first,phase]
    cases Execution.isBarId 0 ev <;> rfl
  · change n (.bar 1)+(if Execution.isBarId 1 ev then 1 else 0)=_
    simp [prev.second,one]

theorem pro_history_start {Q L g n} (start : LaunchCounts n 2) :
    Prologue.History Q L g {} (proCounts L g n) := by
  refine ⟨⟨?_,?_⟩,Prologue.known_init ..,?_,?_,?_,?_,?_⟩
  · intro p lo _; exact (start.visit p (by omega)).le.trans (by decide)
  · intro p lo _ _; exact start.visit p (by omega)
  · intro _ h; cases h
  · intro _ h; cases h
  · intro b; exact (start.arrival _).le.trans (Nat.zero_le _)
  · intro b; exact (start.copy _).le.trans (Nat.zero_le _)
  · exact fun _ => ⟨start.first,start.second⟩

theorem pro_count_bump {L g n ev} :
    proCounts L g (V5.SiteMachine.bump cls n ev) = (proCounts L g n).bump L g ev := by
  have bump (c) : V5.SiteMachine.bump cls n ev c=n c+(cls c ev).toNat := by
    unfold V5.SiteMachine.bump
    cases cls c ev <;> rfl
  simp only [proCounts,Prologue.Counts.bump,bump]
  rfl

end PTX.Kernels.InklingRelDecode.Proof

end
end

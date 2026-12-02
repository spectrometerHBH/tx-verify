-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Lemmas.Hw.Step.RegIssueAny
import Lemmas.Hw.Step.BarArrival
public import Kernels.InklingRelDecode.Proof.Common.DataInvNext
public import Kernels.InklingRelDecode.Proof.Common.WorkerRefStep

/-! ## Common.WorkerRefGlue -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.Proof

private theorem not_poll {p ev} (h : ev.pc≠p) : V5.okPollAt p ev=false := by
  obtain ⟨pc,kind⟩ := ev
  cases kind <;> try rfl
  rename_i yes _ _
  cases yes <;> simp_all [V5.okPollAt]

private theorem not_at {p : Nat} {ev : Event} (h : ev.pc≠p) : (ev.pc == p) = false := by
  simpa using h

theorem bump_no_polls {n ev} (old : noWorkerPolls n) (a : ev.pc≠2374) (b : ev.pc≠2462)
    (c : ev.pc≠2510) (d : ev.pc≠2550) (e : ev.pc≠2551)
      : noWorkerPolls (V5.SiteMachine.bump cls n ev) := by
  simpa only [noWorkerPolls,V5.SiteMachine.bump,cls,not_poll a,not_poll b,
    not_poll c,not_at d,not_at e,
    Bool.false_eq_true,↓reduceIte,Nat.add_zero] using old

private theorem keep_poll {n ev p} (h : ev.pc≠p) :
  V5.SiteMachine.bump cls n ev (.poll p)=n (.poll p) := by
  simp only [V5.SiteMachine.bump,cls,not_poll h,Bool.false_eq_true,↓reduceIte,Nat.add_zero]

private theorem keep_at {n ev p} (h : ev.pc≠p) :
  V5.SiteMachine.bump cls n ev (.atPc p)=n (.atPc p) := by
  simp only [V5.SiteMachine.bump,cls,not_at h,Bool.false_eq_true,↓reduceIte,Nat.add_zero]

private theorem on_entry {Q L g w x n} (d : Dispatch.D)
    (ref : DispatchRef (g%L.block/32) (Iface.preloadCount Q L (g/L.block))
      (iterCount Q L (g/L.block)) d n) (which : Dispatch.Called (g%L.block/32) d) :
    workerInv Q L g w x (V5.SiteMachine.enter (dispatchHead5 Q L g w x)
      (workerFrag5 Q L g w x) workerEntry d) n := by
  obtain ⟨s,r⟩ := d
  cases s <;> try exact ref
  · obtain ⟨warp,rr⟩ := which.1 rfl
    obtain ⟨p,_,_,_⟩ := ref.2.2.1 rr
    exact ⟨warp,Loader.ref_init ..,p,Loader.pageRef_init _,rr⟩
  · obtain ⟨warp,rr⟩ := which.2 rfl
    obtain ⟨_,p,q,f⟩ := ref.2.2.1 rr
    exact ⟨warp,Mma.initial_ref _,p,q,f,rr⟩

private theorem back_ref {Q L g w x n} {r : Nat} (hr : r = 0)
    (late : (g%L.block/32 = 6 → n (.poll 2374) = iterCount Q L (g/L.block) -
      Iface.preloadCount Q L (g/L.block)) ∧ (g%L.block/32 = 7 →
      n (.poll 2462) = Mma.runCount (iterCount Q L (g/L.block)) ∧
      n (.poll 2510) = Mma.runCount (iterCount Q L (g/L.block)) ∧
      n (.atPc 2550) + n (.atPc 2551) = 2)) :
    workerInv Q L g w x (V5.SiteMachine.enter (dispatchHead5 Q L g w x)
      (workerFrag5 Q L g w x) workerEntry ⟨.head,r+1⟩) n := by
  subst hr
  exact on_entry _ ⟨Dispatch.allowed_back,fun _ h => absurd h (by simp),
    fun h => absurd h (by simp),fun _ => late⟩ ⟨nofun,nofun⟩

private theorem on_return {Q L g w x n i} (s : (workerFrag5 Q L g w x i).D)
    (ok : workerInv Q L g w x (.inr ⟨i,s⟩) n) :
    workerInv Q L g w x (V5.SiteMachine.backEnter (dispatchHead5 Q L g w x)
      (workerFrag5 Q L g w x) workerEntry (workerBack5 Q L g w x) i s) n := by
  cases i with
  | loader r =>
    unfold V5.SiteMachine.backEnter workerBack5
    by_cases hs : s.site=.dispatch
    · simp only [hs,↓reduceIte]
      obtain ⟨warp,_,polls,_,r0⟩ := ok
      refine back_ref r0 ⟨fun _ => ?_,fun w7 => by omega⟩
      simp only [polls,Loader.polls,hs]
    · simpa only [hs,↓reduceIte] using ok
  | mma r =>
    unfold V5.SiteMachine.backEnter workerBack5
    by_cases hs : s.site=.dispatch
    · simp only [hs,↓reduceIte]
      obtain ⟨warp,ref,first,second,fin,r0⟩ := ok
      have lim := Mma.ref_count ref (by simp [hs,Mma.Site.hasCount])
      refine back_ref r0 ⟨fun w6 => by omega,fun _ => ⟨?_,?_,?_⟩⟩
      · simp only [first,Mma.polls,hs,lim]
      · simp only [second,Mma.polls,hs,lim]
      · simpa only [hs,Mma.Site.fin] using fin
    · simpa only [hs,↓reduceIte] using ok

theorem ref_worker_next {Q L m X g k w x d n ev dn} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (words : RoleBytes L X)
    (pair : CountBytes Q L X) (he : X.get (g,k)=some ev) (hu : ∀ f, ev.kind≠.ub f)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (.inr ⟨.inl (.dispatch w x),d⟩,n)))
    (old : workerInv Q L g w x d n) (move : (workerCode5 Q L g w x).next d ev=some (some dn)) :
    workerInv Q L g w x dn (V5.SiteMachine.bump cls n ev) := by
  have pc := event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
  rcases d with d|⟨i,s⟩
  · change (Dispatch.next L g d ev).map _ = _ at move
    obtain ⟨_,step,h⟩ := Option.map_eq_some_iff.mp move
    obtain ⟨sn,rfl,rfl⟩ := Option.map_eq_some_iff.mp h
    change ev.pc=d.site.pc at pc
    obtain ⟨al,bz,start,late⟩ := old
    obtain ⟨al',bz'⟩ := dispatch_ref hp hX words he hs al bz step
    have clear : ∀ s : Dispatch.Site, s.pc≠2374 ∧ s.pc≠2462 ∧ s.pc≠2510 ∧ s.pc≠2550 ∧
        s.pc≠2551 := by
      intro s; cases s <;> decide
    obtain ⟨a,b,c,e,f⟩ := clear d.site
    refine on_entry _ ⟨al',bz',fun z => ?_,fun nz => ?_⟩ (dispatch_called hp hX words he hs step)
    · have le := Dispatch.round_mono step
      exact bump_no_polls (start (by omega)) (pc ▸ a) (pc ▸ b) (pc ▸ c) (pc ▸ e) (pc ▸ f)
    · have keep : d.round ≠ 0 ∨ ¬(g%L.block/32 = 6 ∨ g%L.block/32 = 7) := by
        by_cases w : g%L.block/32 = 6 ∨ g%L.block/32 = 7
        · left
          intro z
          exact nz (Dispatch.busy_round bz w z step)
        · right; exact w
      rcases keep with k | k
      · obtain ⟨l6,l7⟩ := late k
        refine ⟨fun w => ?_,fun w => ?_⟩
        · rw [keep_poll (pc ▸ a)]; exact l6 w
        · obtain ⟨p,q,f'⟩ := l7 w
          rw [keep_poll (pc ▸ b),keep_poll (pc ▸ c),keep_at (pc ▸ e),keep_at (pc ▸ f)]
          exact ⟨p,q,f'⟩
      · exact ⟨fun w => absurd (Or.inl w) k,fun w => absurd (Or.inr w) k⟩
  · change ((workerFrag5 Q L g w x i).next s ev).map _ = _ at move
    obtain ⟨_,step,h⟩ := Option.map_eq_some_iff.mp move
    obtain ⟨sn,rfl,rfl⟩ := Option.map_eq_some_iff.mp h
    exact on_return _ (worker_ref_step hp hX pair he hu hs old step)

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.WorkerRef -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private def workerLocal {Q L g} : (thread Q L g).D → Prop
  | (.inl _,n) => noWorkerPolls n
  | (.inr ⟨.inl (.dispatch w x),s⟩,n) => workerInv Q L g w x s n
  | _ => True

private theorem entered_ref {Q L g n} (old : noWorkerPolls n) (s : Startup.D) :
    workerLocal (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s,n) := by
  obtain ⟨site,tm,x,w⟩ := s
  cases site <;> try exact old
  rename_i r
  cases r with
  | dp => trivial
  | worker => exact ⟨Dispatch.allowed_init,Dispatch.busy_init _,fun _ => old,fun h => absurd rfl h⟩

theorem worker_reference {Q L m X g k w x d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (words : RoleBytes L X)
    (bytes : CountBytes Q L X) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (.inr ⟨.inl (.dispatch w x),d⟩,n)))
    (zero : n .ub=0) : workerInv Q L g w x d n := by
  have old : workerLocal (Q := Q) (L := L) (g := g) (.inr ⟨.inl (.dispatch w x),d⟩,n) := by
    apply reference_induction workerLocal _ _ hk hs zero
    · apply entered_ref
      exact ⟨rfl,rfl,rfl,rfl⟩
    · rintro j ⟨s,c⟩ ev ⟨sn,cn⟩ get prev hu ih move
      obtain ⟨sub,count⟩ := thread_counted_next move
      change cn=V5.SiteMachine.bump cls c ev at count
      subst cn
      rcases s with s|⟨r,s⟩
      · have pc := event_pcU (fun g hg => thread_sound hp hg) hX get prev hu
        change ev.pc=s.site.pc at pc
        have quiet (s : Startup.Site) : s.pc≠2374 ∧ s.pc≠2462 ∧ s.pc≠2510 ∧ s.pc≠2550 ∧
            s.pc≠2551 := by
          cases s <;> first | decide | (rename_i r; cases r <;> decide)
        obtain ⟨a,b,c,e,f⟩ := quiet s.site
        obtain ⟨_,_,rfl⟩ := thread_start_next sub
        exact entered_ref (bump_no_polls ih (pc ▸ a) (pc ▸ b) (pc ▸ c) (pc ▸ e) (pc ▸ f)) _
      · obtain ⟨_,fired,rfl⟩ := thread_role_next sub
        rcases r with (r|r)
        · cases r with
          | dispatch => exact ref_worker_next hp hX words bytes get hu prev ih fired
          | prologue => trivial
        · trivial
  cases d <;> trivial

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.FollowProof -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem start_enter_inv {Q L g n} (d : Startup.D) (hi : Startup.Inv L g d) :
    (thread Q L g).inv (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred
      (fragV Q L g) (T5.gatedExit Startup.enterOf (sel L g))
      d,n) := by
  obtain ⟨site,tm,x,w⟩ := d
  cases site <;> try exact ⟨hi,rfl⟩
  rename_i r
  cases r with
  | dp => exact ⟨⟨⟨rfl,rfl,rfl⟩,⟨fun _ => rfl,fun _ => ⟨_,rfl⟩⟩⟩,rfl⟩
  | worker => exact ⟨nofun,rfl⟩

private theorem structural {Q L m X g k s} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (_hg : g<L.threads) (bound : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some s)) (zero : s.2 .ub=0) : (thread Q L
        g).inv s := by
  apply reference_induction (thread Q L g).inv _ _ bound hs zero
  · exact (thread_start (g := g) hp).choose_spec.2.2
  · rintro j ⟨s,n⟩ ev ⟨sn,nn⟩ get prev _ old move
    obtain ⟨step,_⟩ := thread_counted_next move
    rcases s with d|⟨r,s⟩
    · obtain ⟨_,sub,rfl⟩ := thread_start_next step
      exact start_enter_inv _ (Startup.inv_next old.1 sub)
    · obtain ⟨_,sub,rfl⟩ := thread_role_next step
      rcases r with (r|r)
      · cases r with
        | dispatch => exact worker_inv_next old sub
        | prologue => exact data_inv_next hp hX get prev old sub
      · cases sub

/-- All control and reference facts at every prefix, including the last state
when a silent segment may subsequently fault. -/
theorem follow_reads {Q L m X} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (words : RoleBytes L X) (pair : CountBytes Q L X) : Follow Q L X := by
  intro g hg k
  refine ⟨control_tracked hp hX g k hg,?_⟩
  intro s hs zero
  let j := min k (X.tr g).length
  have short : V5.Frame.stateAt (thread Q L) X g j=some (some s) := by
    simpa only [j,stateAt,←List.take_eq_take_min] using hs
  have bound : j≤(X.tr g).length := Nat.min_le_right ..
  refine ⟨structural hp hX hg bound short zero,?_⟩
  obtain ⟨s,n⟩ := s
  rcases s with startup|⟨role,s⟩
  · trivial
  · rcases role with (role|stub)
    · cases role with
      | dispatch => exact worker_reference hp hX words pair bound short zero
      | prologue =>
        have ref := data_reference hp hX bound short zero
        rcases s with d|⟨ent,s⟩
        · exact ⟨data_warp hp hX bound short,ref.1⟩
        · rcases s with d|⟨_,d⟩
          · exact ref.1
          · exact ref
    · trivial

end PTX.Kernels.InklingRelDecode.Proof

end
end

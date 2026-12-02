-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.Export.V5Ops
public import Kernels.InklingRelDecode.Proof.Common.Staged.Early
public import Kernels.InklingRelDecode.Proof.Common.Staged.Follow
public import Kernels.InklingRelDecode.Proof.Common.Staged.Prefix

/-! ## Common.NextState -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.V5.Progress

/-- Transfer the reference at the end of the current lane to its witnessing trace.
Only this lane prefix is required to agree. -/
theorem next_state {Q L m X g ev} (hp : Pre Q L m) (hf : Follow Q L X)
    (hn : NextEv L kernel Assumptions.all m X g ev) (hu : ∀ f, ev.kind≠.ub f) :
    ∃ s : (thread Q L g).D, V5.Frame.stateAt (thread Q L) X g (X.tr g).length = some (some s) ∧
      tableInv Q L g s ∧ ev.pc=(thread Q L g).pc s ∧
      ∃ t ins o, (thread Q L g).AtD s t ∧ kernel.code[ev.pc]?=some ins ∧
        Fires ev.pc (eventTmpl Assumptions.all L g t ins.op) ev o := by
  have hg := hn.lt
  obtain ⟨Y,hY,pre,get⟩ := hn
  have eq := stateAt_congr (C := thread Q L) (by simpa using pre :
    (Y.tr g).take (X.tr g).length = (X.tr g).take (X.tr g).length)
  have prev := hf g hg (X.tr g).length
  change FollowedAt _ _ X g _ at prev
  unfold FollowedAt at prev
  rw [←eq] at prev
  obtain ⟨s,hs,_⟩ := good_stateU (fun g h => thread_sound hp h) hY get
    (fun _ f h => hu f (congrArg Event.kind h)) prev
  have pc := event_pcU (fun g h => thread_sound hp h) hY get hs hu
  obtain ⟨t,ins,o,ht,_,hc,fire⟩ := fired_siteU (fun g h => thread_sound hp h) hY get hs hu
  exact ⟨s,eq ▸ hs,prev.2 s hs (prefix_ub_zero hs (noUbBefore_of_get hY get)),
    pc,t,ins,o,ht,pc ▸ hc,pc ▸ fire⟩

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.OccursSite -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {ev : Event}

private theorem occurs_site_of {C : ∀ g, V5.SiteMachine .deferred kernel Assumptions.all L g}
    (hC : ∀ g < L.threads, (C g).Sound) (hX : Consistent L kernel Assumptions.all m X)
    (hTrack : V5.Frame.Tracked C X) (h : Occurs L X g k ev) (hu : ∀ f, ev.kind ≠ .ub f) :
    ∃ s, V5.Frame.stateAt C X g k = some (some s) ∧ ev.pc = (C g).pc s ∧
      ∃ t ins o, (C g).AtD s t ∧ (C g).inv s ∧ kernel.code[(C g).pc s]? = some ins ∧
        Fires ((C g).pc s) (eventTmpl Assumptions.all L g t ins.op) ev o := by
  rcases h with he | ⟨hg, rfl, nu, t, t1, mm, u, hrun, hl, hout, hfire⟩
  · have hg := V5.Frame.lt_of_get hX he
    obtain ⟨s, hs, _⟩ := Frame5.good_stateU (J := fun _ _ => True) hC hX he
      (fun _ f h => hu f (congrArg Event.kind h)) ⟨hTrack g k hg, fun _ _ => trivial⟩
    obtain ⟨t, ins, u, ht, hI, hc, fire⟩ :=
      Frame5.fired_siteU hC hX he hs hu
    exact ⟨s, hs, Frame5.event_pcU hC hX he hs hu, t, ins, u, ht, hI,
      hc, fire⟩
  · have dead : V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t →
        False := by
      rintro ⟨t', f, hl', hout'⟩
      obtain rfl := V5.Core.stop_unique hl hl' ⟨_, hout⟩ ⟨_, hout'⟩
      obtain rfl := Out.ev.inj (hout.symm.trans hout')
      exact hu f (congrArg Event.kind hfire.1)
    cases hst : V5.Frame.stateAt C X g (X.tr g).length with
    | none => exact (dead (Frame5.end_deadU hC hg hrun hst)).elim
    | some o =>
      cases o with
      | none => exact absurd hst (hTrack g _ hg)
      | some σ =>
        rcases Frame5.end_atU hC hg hrun hst with
          ⟨s, ins, hl', hat, hi, hins, hout'⟩ | hd
        · obtain rfl := V5.Core.stop_unique hl hl' ⟨_, hout⟩ ⟨_, hout'⟩
          obtain rfl := Out.ev.inj (hout.symm.trans hout')
          have hpc : t1.pc = (C g).pc σ := (C g).atD_pc hat
          exact ⟨σ, rfl, hpc ▸ EventFrame.fires_source_pc hfire, _, ins, u, hat, hi, hins,
            hpc ▸ hfire⟩
        · exact (dead hd).elim

/-- **The state that fires an occurring event**, with its instruction and the firing. -/
theorem Occurs.site (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (h : Occurs L X g k ev) (hu : ∀ f, ev.kind ≠ .ub f) :
    ∃ s, V5.Frame.stateAt (thread Q L) X g k = some (some s) ∧ ev.pc = (thread Q L g).pc s ∧
      ∃ t ins o, (thread Q L g).AtD s t ∧ (thread Q L g).inv s ∧
        kernel.code[(thread Q L g).pc s]? = some ins ∧
        Fires ((thread Q L g).pc s) (eventTmpl Assumptions.all L g t ins.op) ev o :=
  occurs_site_of (fun _ hg => thread_sound hp hg) hX (fun g k hg => (hf g hg k).1) h hu

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.FollowHead -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX.V5.Core (b32)
open PTX PTX.Proof

noncomputable section

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat}

/-- Before the first shuffle a transition either ends the lane or stays in startup. -/
private theorem before_step (s : Startup.D) (e : Event) (hn : Execution.isShfl e = false) :
    Startup.succ L g s e = none ∨ ∃ t, Startup.succ L g s e = some (some t) ∧
      Startup.enterOf t = none := by
  obtain ⟨pc,kind⟩ := e
  obtain ⟨site,tm,x,w⟩ := s
  cases site <;> simp only [Startup.succ]
  all_goals repeat' split
  all_goals first | exact .inl rfl | exact .inr ⟨_,rfl,rfl⟩ |
    simp_all [Execution.isShfl]

/-- A prefix containing no shuffle has yet to cross the startup handoff. -/
private theorem before_first (hc : ((X.tr g).take k).countP Execution.isShfl = 0) :
    V5.Frame.stateAt (thread Q L) X g k = none ∨ ∃ s n,
      V5.Frame.stateAt (thread Q L) X g k = some (some (.inl s,n)) ∧ Startup.enterOf s = none := by
  induction k with
  | zero =>
    refine .inr ⟨Startup.init L g,fun _ => 0,?_,enterOf_init⟩
    rw [V5.Frame.stateAt_zero]
    change some (some (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) (Startup.init L g), _)) = _
    rw [enter_inl enterOf_init]
  | succ k ih =>
    by_cases hk : (X.tr g).length ≤ k
    · have hk' : (X.tr g).length ≤ k+1 := by omega
      rw [List.take_of_length_le hk'] at hc
      have ih' := ih (by rwa [List.take_of_length_le hk])
      rwa [V5.Frame.stateAt_of_le hk, ←V5.Frame.stateAt_of_le (k := k+1) hk'] at ih'
    have he := List.getElem?_eq_getElem (l := X.tr g) (i := k) (by omega)
    rw [List.take_add_one,he,Option.toList_some,List.countP_append,List.countP_singleton] at hc
    rcases ih (by omega) with dead | ⟨s,n,live,-⟩
    · left
      rw [V5.Frame.stateAt_succ he,dead]
      rfl
    have hn : Execution.isShfl ((X.tr g)[k]) = false := by split at hc <;> simp_all
    rcases before_step (L := L) (g := g) s _ hn with dead | ⟨t,ht,active⟩
    · left
      rw [V5.Frame.stateAt_succ he,live]
      change (thread Q L g).next _ _ = _
      rw [next_start,dead]
      rfl
    · refine .inr ⟨t,V5.SiteMachine.bump cls n ((X.tr g)[k]),?_,active⟩
      rw [V5.Frame.stateAt_succ he,live]
      exact to_state ht active

private theorem first_kind (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    {e : Event} (he : X.get (g,k) = some e) (hu : ∀ f, e.kind ≠ .ub f)
    (hc : ((X.tr g).take k).countP Execution.isShfl = 0) :
    e.kind ≠ .exit ∧ (Execution.isShfl e = true →
      ∃ recv ok, e = ⟨17,.shfl .idx (b32 (g%L.block/32)) 0 31 recv ok⟩) := by
  rcases before_first (Q := Q) hc with dead | ⟨s,n,live,active⟩
  · rcases Frame5.firedU (fun g hg => thread_sound hp hg) hX he with ⟨_,_,hs,-⟩ | ⟨-,pc,f,hf⟩
    · rw [dead] at hs
      cases hs
    · exact absurd (by rw [hf]) (hu f)
  have ev := start_ev hp hX he live hu
  obtain ⟨site,tm,x,w⟩ := s
  cases site <;> simp only [Startup.Ev] at ev
  · subst ev; exact ⟨by simp,by simp [Execution.isShfl]⟩
  · obtain ⟨_,_,rfl⟩ := ev; exact ⟨by simp,by simp [Execution.isShfl]⟩
  · subst ev; exact ⟨by simp,by simp [Execution.isShfl]⟩
  · obtain ⟨_,_,rfl,-⟩ := ev; exact ⟨by simp,by simp [Execution.isShfl]⟩
  · subst ev; exact ⟨by simp,by simp [Execution.isShfl]⟩
  · subst ev; exact ⟨by simp,by simp [Execution.isShfl]⟩
  · obtain ⟨recv,ok,rfl⟩ := ev; exact ⟨by simp,fun _ => ⟨recv,ok,rfl⟩⟩
  · cases active

/-- The first shuffle receives its own warp index. The source is still in startup
at ordinal zero, including when considering the alternative of an early exit. -/
theorem startup_recv (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    {recv : Value} {ok : Bool}
    (he : X.get (g,k) = some ⟨17,.shfl .idx (b32 (g%L.block/32)) 0 31 recv ok⟩)
    (hc : ((X.tr g).take k).countP Execution.isShfl = 0) : recv = b32 (g%L.block/32) := by
  have hb : L.block % 32 = 0 := by rw [hp.block]
  have sl := Step.shflSource_lt ShflMode.idx
    (show laneOf L g < 32 from Nat.mod_lt _ (by decide)) 0 31
  obtain ⟨-,warp,-⟩ := Proof.Export.V5Facts.lane_facts hb (V5.Frame.lt_of_get hX he) rfl sl
  obtain ⟨-,src | exited⟩ := hX.shfl _ _ 0 _ _ _ _ _ _ _ he ⟨⟨_,_,_,_,_,_,_,he⟩,hc⟩
  · obtain ⟨j,pc,b,c,r,o,ord,source⟩ := src
    obtain ⟨recv',ok',eq⟩ := (first_kind hp hX source (by simp) ord.2).2 rfl
    simp only [Event.mk.injEq,Kind.shfl.injEq] at eq
    obtain ⟨-, -, val,-⟩ := eq
    rw [val,warp]
  · obtain ⟨j,pc,ex,ord⟩ := exited
    exact ((first_kind hp hX ex (by simp) (by omega)).1 rfl).elim

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

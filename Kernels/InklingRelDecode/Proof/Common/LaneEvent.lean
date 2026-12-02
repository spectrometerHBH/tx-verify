-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.Staged.History
import Kernels.InklingRelDecode.Proof.Ref.StartupV5

/-! ## Common.ReadFacts -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof

/-- The actual dispatch read, at each of the two publications. -/
@[expose] def RoleBytes (L : Launch) (X : Execution) : Prop :=
  ∀ {g k a bs}, X.get (g,k)=some ⟨2340,.rd a bs⟩ →
    bs=[(V5.Core.b32 (if ((X.tr g).take k).countP (Execution.isBarId 1)=1 then
      16777730 else 50529027)).toBytes[g%L.block/32-4]?]

/-- Each observed worker count load reads the published word at its byte address. -/
@[expose] def CountBytes (Q : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g k p a bs}, X.get (g,k)=some ⟨p,.rd a bs⟩ → (p=2345 ∨ p=2423) →
    ∃ j : Fin 2, (p=2423 → j=1) ∧ a.loc=⟨.shared,g/L.block,L.sharedBase+212992+4*j.val⟩ ∧
      bs=(V5.Core.b32 (if j=0 then Iface.preloadCount Q L (g/L.block)
        else Lib.blocksOf Q L (g/L.block))).toBytes.map some

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.WorkerEvent -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

theorem reached_table (hf : Follow Q L X) (hg : g<L.threads) {s}
    (nu : Frame5.NoUbBefore X g k)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some s)) : tableInv Q L g s :=
  (hf g hg k).2 _ hs (prefix_ub_zero hs nu)

/-- The state supplying any observed event strictly inside either worker routine. The
disjoint PCs remove startup and dispatch; the warp reference selects the called role. -/
theorem worker_occ (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hF : Follow Q L X) (he : Occurs L X g k e) (hu : ∀ f, e.kind ≠ .ub f)
    (hlo : 2344 < e.pc) (hhi : e.pc < 2557) (hentry : e.pc ≠ 2422) :
    ∃ w x r d n, V5.Frame.stateAt (thread Q L) X g k = some (some (workerState w x r d n)) ∧
      workerInv Q L g w x (.inr ⟨r,d⟩) n := by
  have hg := he.lt hX
  obtain ⟨s,hs,hpc,-⟩ := he.site hp hX hF hu
  have hi := (hF g hg k).2 s hs (prefix_ub_zero hs (he.noUb hX))
  obtain ⟨w,x,r,d,n,rfl⟩ := (hpc ▸ state_role s).worker hlo hhi hentry
  exact ⟨w,x,r,d,n,hs,hi.2⟩

theorem worker_event (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hF : Follow Q L X) (he : X.get (g,k) = some e) (hu : ∀ f, e.kind ≠ .ub f)
    (hlo : 2344 < e.pc) (hhi : e.pc < 2557) (hentry : e.pc ≠ 2422) :
    ∃ w x r d n, V5.Frame.stateAt (thread Q L) X g k = some (some (workerState w x r d n)) ∧
      workerInv Q L g w x (.inr ⟨r,d⟩) n :=
  worker_occ hp hX hF (.inl he) hu hlo hhi hentry

theorem mma_occ (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hF : Follow Q L X) (hg : g % L.block / 32 = 7) (he : Occurs L X g k e)
    (hu : ∀ f, e.kind ≠ .ub f) (hl : 2422 < e.pc) (hh : e.pc < 2557) :
    ∃ w x d t ins o, Ref.Mma.AtD L (workerRegs5 Q L g w x) d t ∧
      Mma.Inv d ∧ e.pc = d.site.pc ∧ kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o ∧
      V5.pollRound 2462 ((X.tr g).take k) = (Mma.polls d).1 ∧
      V5.pollRound 2510 ((X.tr g).take k) = (Mma.polls d).2 := by
  obtain ⟨w,x,r,d,n,hs,hj⟩ := worker_occ hp hX hF he hu (by omega) hh (by omega)
  cases r with
  | loader =>
    have hw : g % L.block / 32 = 6 := hj.1
    omega
  | mma =>
    obtain ⟨_,_,hq,hp',-⟩ := hj
    obtain ⟨s',hs',-,t,ins,o,hat,hi,hc,hf⟩ := he.site hp hX hF hu
    obtain rfl : s' = workerState w x (.mma _) d n := Option.some.inj (Option.some.inj
      (hs'.symm.trans hs))
    exact ⟨w,x,d,t,ins,o,hat,hi.1,EventFrame.fires_source_pc hf,hc,hf,
      (fcount hs (.poll 2462)).symm.trans hq, (fcount hs (.poll 2510)).symm.trans hp'⟩

theorem mma_event (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hF : Follow Q L X) (hg : g % L.block / 32 = 7) (he : X.get (g,k) = some e)
    (hu : ∀ f, e.kind ≠ .ub f) (hl : 2422 < e.pc) (hh : e.pc < 2557) :
    ∃ w x d t ins o, Ref.Mma.AtD L (workerRegs5 Q L g w x) d t ∧
      Mma.Inv d ∧ e.pc = d.site.pc ∧ kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o ∧
      V5.pollRound 2462 ((X.tr g).take k) = (Mma.polls d).1 ∧
      V5.pollRound 2510 ((X.tr g).take k) = (Mma.polls d).2 :=
  mma_occ hp hX hF hg (.inl he) hu hl hh

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.EpiPrev -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof

private theorem child_prev {K A L g} {P : V5.SiteMachine .deferred K A L g} {ι}
    {R : ι → V5.SiteMachine .deferred K A L g}
    {exit : P.D → Option ι} {s e i d} (later : d≠(R i).init)
    (step : (V5.SiteMachine.branch P R exit).next s e=some (some (.inr ⟨i,d⟩))) :
    ∃ old, s=.inr ⟨i,old⟩ ∧ (R i).next old e=some (some d) := by
  rcases s with s|⟨j,s⟩
  · obtain ⟨_,_,eq⟩ := T5.branch_inl_some step
    unfold V5.SiteMachine.enter at eq
    split at eq <;> cases eq
    exact (later rfl).elim
  · obtain ⟨_,move,eq⟩ := T5.branch_inr_some step
    cases eq
    exact ⟨s,rfl,move⟩

private theorem thread_child_prev {Q L g} {s : (threadBody Q L g).D}
    {e : Event} {r : Role ⊕ Startup.Entry} {d : (fragV Q L g r).D}
    (later : d ≠ (fragV Q L g r).init)
    (step : (threadBody Q L g).next s e = some (some (.inr ⟨r, d⟩))) :
    ∃ old, s = .inr ⟨r, old⟩ ∧ (fragV Q L g r).next old e = some (some d) := by
  rcases s with s | ⟨j, s⟩
  · obtain ⟨_, _, eq⟩ := thread_start_next step
    unfold V5.SiteMachine.enter at eq
    split at eq <;> cases eq
    exact (later rfl).elim
  · obtain ⟨_, move, eq⟩ := thread_role_next step
    cases eq
    exact ⟨s, rfl, move⟩

private theorem epi_pred {Q L g w ent d n ev s} (later : d≠{})
    (step : (thread Q L g).next s ev=some (some (epiState w ent d n))) :
    ∃ old cnt, s=epiState w ent old cnt ∧
      Epilogue.Control.next (epiEntry5 ent (g%L.block)) L g old ev=some (some d) := by
  obtain ⟨s,cnt⟩ := s
  have outer := (thread_counted_next step).1
  obtain ⟨sub,rfl,hs⟩ := thread_child_prev (by intro bad; contradiction) outer
  change (dataCode5 Q L g w).next sub ev = some (some (.inr ⟨ent, .inr ⟨(), d⟩⟩)) at hs
  obtain ⟨soft,rfl,ht⟩ := child_prev (by intro bad; contradiction) hs
  obtain ⟨old,rfl,move⟩ := child_prev later ht
  exact ⟨old,cnt,rfl,move⟩

/-- Recover a local step into a noninitial Softmax state, before the epilogue handoff. -/
private theorem soft_pred {Q L g w ent d n ev s} (later : d≠{})
    (step : (thread Q L g).next s ev=some (some (softState w ent d n))) :
    ∃ old cnt, s=softState w ent old cnt ∧
      Softmax.Control.next ent L g old ev=some (some d) := by
  obtain ⟨s,cnt⟩ := s
  have outer := (thread_counted_next step).1
  obtain ⟨sub,rfl,hs⟩ := thread_child_prev (by intro bad; contradiction) outer
  change (dataCode5 Q L g w).next sub ev = some (some (.inr ⟨ent, .inl d⟩)) at hs
  obtain ⟨old,rfl,ht⟩ := child_prev (by intro bad; exact later (Sum.inl.inj bad)) hs
  rcases old with old|⟨_,old⟩
  · obtain ⟨dn,move,eq⟩ := T5.branch_inl_some ht
    unfold V5.SiteMachine.enter at eq
    split at eq <;> cases eq
    exact ⟨old,cnt,rfl,move⟩
  · obtain ⟨_,_,eq⟩ := T5.branch_inr_some ht
    cases eq

private theorem trace_pred {Q L g X k} {state : (thread Q L g).D}
    (hk : k≤(X.tr g).length) (later : state≠(thread Q L g).init)
    (live : V5.Frame.stateAt (thread Q L) X g k=some (some state)) :
    ∃ u s ev, u+1=k ∧ V5.Frame.stateAt (thread Q L) X g u=some (some s) ∧
      X.get (g,u)=some ev ∧ (thread Q L g).next s ev=some (some state) := by
  cases k with
  | zero =>
    rw [V5.Frame.stateAt_zero] at live
    exact (later (Option.some.inj (Option.some.inj live)).symm).elim
  | succ u =>
    have get := List.getElem?_eq_getElem (l := X.tr g) (i := u) (by omega)
    rw [V5.Frame.stateAt_succ get] at live
    rcases prev : V5.Frame.stateAt (thread Q L) X g u with _|_|s <;> rw [prev] at live <;>
      try solve | cases live
    exact ⟨u,s,_,rfl,prev,get,live⟩

private theorem start_fst {Q L g} : (thread Q L g).init.1=Sum.inl (Startup.init L g) :=
  enter_inl enterOf_init

/-- Inverting the nested handoffs preserves the actual event and trace index. -/
theorem epi_prev {Q L g X w ent k d n} (hk : k≤(X.tr g).length) (later : d≠{})
    (live : V5.Frame.stateAt (thread Q L) X g k=some (some (epiState w ent d n))) :
    ∃ u old cnt ev, u+1=k ∧ V5.Frame.stateAt (thread Q L) X g u=some (some (epiState w ent old cnt))
      ∧ X.get (g,u)=some ev ∧ Epilogue.Control.next (epiEntry5 ent (g%L.block)) L g old ev=
        some (some d) := by
  obtain ⟨u,s,ev,eq,prev,get,next⟩ := trace_pred hk (by
    intro h
    have bad := (congrArg Prod.fst h).trans start_fst
    cases bad) live
  obtain ⟨old,cnt,rfl,move⟩ := epi_pred later next
  exact ⟨u,old,cnt,ev,eq,prev,get,move⟩

/-- Inverting the nested handoffs preserves the actual event and trace index. -/
theorem soft_prev {Q L g X w ent k d n} (hk : k≤(X.tr g).length) (later : d≠{})
    (live : V5.Frame.stateAt (thread Q L) X g k=some (some (softState w ent d n))) :
    ∃ u old cnt ev, u+1=k ∧ V5.Frame.stateAt (thread Q L) X g u=some (some (softState w ent old
        cnt))
      ∧ X.get (g,u)=some ev ∧ Softmax.Control.next ent L g old ev=
        some (some d) := by
  obtain ⟨u,s,ev,eq,prev,get,next⟩ := trace_pred hk (by
    intro h
    have bad := (congrArg Prod.fst h).trans start_fst
    cases bad) live
  obtain ⟨old,cnt,rfl,move⟩ := soft_pred later next
  exact ⟨u,old,cnt,ev,eq,prev,get,move⟩

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.LaneNoUb -/

section

public section

/-! # No undefined behaviour in a lane whose states are the startup and a role's

The skeleton `Frame.noUb_strict_lane` on the native thread machine (`thread`), with the
startup's states handled here (strict by the startup's steps, safe by `Startup.safe_site`, live
by `Startup.live_site` and the base word's read) and the states of the rest of the lane's roles
supplied by the caller. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof

noncomputable section

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- **The first undefined-behaviour event of a lane is not one**: its states are the startup's
or satisfy `Rest`, whose steps are strict, whose templates are safe, and which die only on the
exit. -/
theorem lane_noUb (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : Iface.BaseRead L X) (hg : g < L.threads)
    (he : X.get (g, k) = some e) {Rest : (thread Q L g).D → Prop}
    (hR : ∀ j d, j < k → V5.Frame.stateAt (thread Q L) X g j = some (some d) →
      (∃ s n, d = (.inl s, n)) ∨ Rest d)
    (hRk : ∀ σ, V5.Frame.stateAt (thread Q L) X g k = some (some σ) → e.pc = (thread Q L g).pc σ →
      (∃ s n, σ = (.inl s, n)) ∨ Rest σ)
    (strict : ∀ j dj ej, Rest dj → X.get (g, j) = some ej →
      V5.Frame.stateAt (thread Q L) X g j = some (some dj) → Frame5.NoUbBefore X g (j + 1) →
      (thread Q L g).StepFor dj ej)
    (safe : ∀ σ t ins, Rest σ → V5.Frame.stateAt (thread Q L) X g k = some (some σ) →
      guardedTable Q L g σ → e.pc = (thread Q L g).pc σ →
      (thread Q L g).AtD σ t ∧ (thread Q L g).inv σ →
      kernel.code[(thread Q L g).pc σ]? = some ins →
      ∀ f, eventTmpl Assumptions.all L g t ins.op ≠ .ub f)
    (live : ∀ i d v, Rest d → X.get (g, i) = some v →
      V5.Frame.stateAt (thread Q L) X g i = some (some d) → guardedTable Q L g d →
      Frame5.NoUbBefore X g (i + 1) → (thread Q L g).next d v = none → v.kind = .exit)
    (f : Fault) : e.kind ≠ .ub f := by
  have hC : ∀ g < L.threads, (thread Q L g).Sound := fun g hg => thread_sound hp hg
  refine Frame5.noUb_strict_lane (C := thread Q L) (J := guardedTable Q L)
    (R := fun d => (∃ s n, d = (Sum.inl s, n)) ∨ Rest d) hC hX (thread_start hp) (hf g hg) he
    ?strict ?safe ?live hR f
  case strict =>
    rintro j dj ej (⟨s, n, rfl⟩ | hr) hej hd nuj
    · exact V5.SiteMachine.counted_stepFor (V5.SiteMachine.branch_inl_stepFor (fun hx =>
        (Ref.Startup.stepAt hp s (exit_of_enterOf (T5.gatedExit_none.mp hx))).stepFor ej)
        (thread_handoff5 hp)) n
    · exact strict j dj ej hr hej hd nuj
  case safe =>
    intro σ t ins hσ hJ hpc hgood hc f'
    rcases hRk σ hσ hpc with ⟨s, n, rfl⟩ | hr
    · obtain ⟨hat, hinv⟩ := hgood
      have hx : Startup.enterOf s = none := T5.gatedExit_none.mp hinv.2
      exact Ref.Startup.safe_site hp hat (fun r h => by simp [Startup.enterOf, h] at hx) hc f'
    · exact safe σ t ins hr hσ hJ hpc hgood hc f'
  case live =>
    rintro i d v (⟨s, n, rfl⟩ | hr) hv hd hJ nui hn
    · have hik : i < (X.tr g).length := (List.getElem?_eq_some_iff.mp hv).1
      have nui' : Frame5.NoUbBefore X g i := fun u hu => nui u (by omega)
      have hx : Startup.enterOf s = none :=
        T5.gatedExit_none.mp (reached_table hf hg nui' hd).1.2
      have hu : ∀ f, v.kind ≠ .ub f := fun f => nui i (by omega) v hv f
      obtain ⟨t, ins, o, hat, hi, hc, hfi⟩ := Frame5.fired_siteU hC hX hv hd hu
      have ev := Ref.Startup.shape hp hat hc hfi
      rw [next_start] at hn
      have hs : Startup.succ L g s v = none := by
        cases h : Startup.succ L g s v with
        | none => rfl
        | some _ => rw [h] at hn; cases hn
      refine absurd hs (Startup.live_site (fun r h => by simp [Startup.enterOf, h] at hx) ev ?_)
      intro hl ac bs hvv hloc hsz
      subst hvv
      exact base hv hloc hsz
    · exact live i d v hr hv hd hJ nui hn

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.FollowSub -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof

noncomputable section

/-- The first prologue state is entered from startup. Every other step into the
prologue comes from a preceding prologue state. -/
private theorem pro_pred {Q L g w d n e} {s : (thread Q L g).D}
    (hs : (thread Q L g).next s e = some (some (proState w d n))) :
    d = {} ∨ ∃ old cnt, s = proState w old cnt ∧
      Prologue.Control.next Q L g old e = some (some d) := by
  obtain ⟨a,b⟩ := thread_counted_next hs
  obtain ⟨s,cnt⟩ := s
  rcases s with start | ⟨r,old⟩
  · change (Startup.succ L g start e).map _ = _ at a
    rcases hn : Startup.succ L g start e with _ | _ | t <;> rw [hn] at a <;> try solve | cases a
    simp only [Option.map_some,Option.some.injEq] at a
    obtain ⟨site,tm,x,word⟩ := t
    cases site <;> try contradiction
    rename_i entry
    cases entry <;> cases a
    exact .inl rfl
  change ((fragV Q L g r).next old e).map _ = _ at a
  rcases hn : (fragV Q L g r).next old e with _ | _ | t <;>
    rw [hn] at a <;> try solve | cases a
  simp only [Option.map_some,Option.some.injEq] at a
  cases a
  rcases old with old | ⟨ent,old⟩
  · change (Prologue.Control.next Q L g old e).map _ = _ at hn
    rcases hv : Prologue.Control.next Q L g old e with _ | _ | dn <;> rw [hv] at hn <;>
      try solve | cases hn
    simp only [Option.map_some,Option.some.injEq] at hn
    unfold V5.SiteMachine.enter at hn
    split at hn <;> cases hn
    exact .inr ⟨old,cnt,rfl,hv⟩
  · change ((softCode5 ent L g).next old e).map _ = _ at hn
    rcases hv : (softCode5 ent L g).next old e with _ | _ | dn <;> rw [hv] at hn <;> cases hn

/-- A noninitial prologue state has an actual local predecessor in the trace. -/
theorem pro_prev {Q L g X w k d n} (hk : k≤(X.tr g).length) (later : d≠{})
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some (proState w d n))) :
    ∃ u old cnt ev, u+1=k ∧ V5.Frame.stateAt (thread Q L) X g u=some (some (proState w old cnt)) ∧
      X.get (g,u)=some ev ∧ Prologue.Control.next Q L g old ev=some (some d) := by
  cases k with
  | zero =>
    rw [V5.Frame.stateAt_zero] at hs
    rw [thread_init_eq] at hs
    have start := congrArg Prod.fst (Option.some.inj (Option.some.inj hs))
    cases start
  | succ k =>
    have get := List.getElem?_eq_getElem (l := X.tr g) (i := k) (by omega)
    rw [V5.Frame.stateAt_succ get] at hs
    rcases prev : V5.Frame.stateAt (thread Q L) X g k with _|_|s <;> rw [prev] at hs <;>
      try solve | cases hs
    obtain ⟨old,cnt,rfl,step⟩ := (pro_pred hs).resolve_left later
    exact ⟨k,old,cnt,_,rfl,prev,get,step⟩

theorem pro_known_step {Q L m X g k w old cnt dn ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ev)
    (hs' : V5.Frame.stateAt (thread Q L) X g k = some (some (proState w old cnt)))
    (known : Prologue.Known Q ((L.ctaidOf (g/L.block)).get .z) old)
    (hn : Prologue.Control.next Q L g old ev = some (some dn)) :
    Prologue.Known Q ((L.ctaidOf (g/L.block)).get .z) dn := by
  apply Prologue.known_next known hn
  intro j site a bs kind
  have hnub : ∀ f, ev.kind ≠ .ub f := by rw [kind]; simp
  obtain ⟨t,ins,o,ht,_,hc,fire⟩ := thread_fired hp hX he hs' hnub
  have pc := EventFrame.fires_source_pc fire
  have eq : ev = ⟨old.site.pc,.rd a bs⟩ := by
    change ev.pc = old.site.pc at pc
    rw [←pc,←kind]
  rw [eq] at he fire
  exact Prologue.request_value hp hX (V5.Frame.lt_of_get hX he) j site ht hc he fire

/-- The request words come from the three launch arrays regardless of the
other lanes' progress or the values previously observed in shared memory. -/
theorem pro_known {Q L m X g k w d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hk : k ≤ (X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some (proState w d n))) :
    Prologue.Known Q ((L.ctaidOf (g/L.block)).get .z) d := by
  induction k generalizing d n with
  | zero =>
    rw [V5.Frame.stateAt_zero] at hs
    rw [thread_init_eq] at hs
    have start := congrArg Prod.fst (Option.some.inj (Option.some.inj hs))
    cases start
  | succ k ih =>
    have he := List.getElem?_eq_getElem (l := X.tr g) (i := k) (by omega)
    rw [V5.Frame.stateAt_succ he] at hs
    rcases hs' : V5.Frame.stateAt (thread Q L) X g k with _ | _ | s <;> rw [hs'] at hs <;>
      try solve | cases hs
    rcases pro_pred (s := s) hs with rfl | ⟨old,cnt,rfl,hn⟩
    · exact Prologue.known_init ..
    · exact pro_known_step hp hX he hs' (ih (by omega) hs') hn


end
end PTX.Kernels.InklingRelDecode.Proof

end
end

-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Iface.Objects
public import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
public import Lemmas.CtaBarrier.CtaBarrierIdSourceCount
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Kernels.InklingRelDecode.Proof.Common.BarPhasedW
public import Kernels.InklingRelDecode.Proof.Common.Staged.Early
import Kernels.InklingRelDecode.Proof.Ref.StartupV5
public import Kernels.InklingRelDecode.Proof.Prologue.Sites
public import Kernels.InklingRelDecode.Proof.Softmax.Data.W1Inp
public import Lemmas.V5.Core.Exec
public import Kernels.InklingRelDecode.Proof.Lib.Word32
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
public import Kernels.InklingRelDecode.Proof.Lib.TcOperands
public import Kernels.InklingRelDecode.Proof.Epilogue.Sites
public import Kernels.InklingRelDecode.Proof.Startup.Machine
import Lemmas.V5.Domain.Ops
import Kernels.InklingRelDecode.Proof.Cert.Shard5
public import Kernels.InklingRelDecode.Proof.Dispatch.Meta
public import Kernels.InklingRelDecode.Proof.Loader.Ref
public import Kernels.InklingRelDecode.Proof.Mma.Machine
import Kernels.InklingRelDecode.Proof.Cert.Shard4
public import Kernels.InklingRelDecode.Proof.Softmax.Sites
import Kernels.InklingRelDecode.Proof.Softmax.RescaleChoice
public import Lemmas.Tmem.Tmem1Protocol
import Kernels.InklingRelDecode.Proof.Common.Export.V5Ops
import Kernels.InklingRelDecode.Proof.Ref.Epilogue
import Lemmas.Protocol.CountNth
import Lemmas.Protocol.NamedBarEarlyMember
import Kernels.InklingRelDecode.Proof.Loader.Machine
import Lemmas.V5.Arith
public import Kernels.InklingRelDecode.Spec
public import Kernels.InklingRelDecode.Assumptions
import Mathlib.Tactic.FinCases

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

/-! ## Common.DataInvNext -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem soft_inv_next {ent L g s dn ev} (hi : (softCode5 ent L g).inv s)
    (move : (softCode5 ent L g).next s ev=some (some dn)) : (softCode5 ent L g).inv dn := by
  rcases s with d|⟨_,d⟩
  · obtain ⟨sn,step,rfl⟩ := T5.branch_inl_some move
    have keep := Softmax.Control.inv_next hi.1 step
    by_cases ex : sn.site=.epilogue
    · simp only [V5.SiteMachine.enter,epiExit5,ex,↓reduceIte]
      trivial
    · simp only [V5.SiteMachine.enter,epiExit5,ex,↓reduceIte]
      exact ⟨keep,by simp⟩
  · obtain ⟨sn,step,rfl⟩ := T5.branch_inr_some move
    exact Epilogue.Control.inv_next hi step

theorem data_inv_next {Q L m X g k w d n sn ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ev)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (.inr ⟨.inl (.prologue w),d⟩,n)))
    (ok : (dataCode5 Q L g w).inv d) (move : (dataCode5 Q L g w).next d ev=some (some sn)) :
    (dataCode5 Q L g w).inv sn := by
  rcases d with d|⟨_,d⟩
  · obtain ⟨dn,step,rfl⟩ := T5.branch_inl_some move
    have hist := pro_known hp hX (List.getElem?_eq_some_iff.mp he).1.le hs
    have vals := pro_known_step hp hX he hs hist step
    have payload : Prologue.Control.Payload dn := by
      constructor
      · intro h
        rw [vals.first (by omega)]
        rfl
      · intro h
        rw [vals.first (by omega),vals.last (by omega)]
        exact ⟨_,rfl⟩
    have keep := Prologue.Control.inv_next ok.1.1 step
    by_cases ex : dn.site=.exit
    · have pc : dn.site.pc=574 := ex ▸ rfl
      have words := And.intro (payload.1 (by omega)) (payload.2 (by omega))
      simp only [V5.SiteMachine.enter,dataExit5,ex,↓reduceIte]
      exact ⟨soft_initial_inv hp (lt_of_get hX he) words,rfl⟩
    · simp only [V5.SiteMachine.enter,dataExit5,ex,↓reduceIte]
      exact ⟨⟨keep,payload⟩,by simp⟩
  · obtain ⟨_,step,rfl⟩ := T5.branch_inr_some move
    exact soft_inv_next ok step

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.LaunchRounds -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX.V5.Core (b32)
open PTX PTX.Proof Loader.Word32

noncomputable section
variable {Q : Params} {L : Launch} {g : Nat} {m : Mem0} {X : Execution}

/-- The sequence word used to initialize the Softmax loop is the one read from
the launch arrays. Its positive trip count equals the CTA's shared schedule count. -/
theorem handoff_limit {w d} (hp : Pre Q L m) (hg : g<L.threads)
    (known : Prologue.Known Q ((L.ctaidOf (g/L.block)).get .z) d) (site : d.site=.exit) :
    (dataEntry Q L g w d).limit = Lib.blocksOf Q L (g/L.block) := by
  have seq := known.seq (by rw [site]; decide)
  have v := Prologue.published_iters (w := w) hp hg seq
  have bound := Lib.blocksOf_lt hp hg
  have bits := Value.bits.inj v
  change (Prologue.Control.positive _).toNat = _
  rw [bits.2]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The epilogue skips its load exactly when the loop count is zero. -/
theorem skip_iff_limit (z : Int) :
    decide ((intBits 32 z).toNat = 0 ∨ 2^31 ≤ (intBits 32 z).toNat) =
      decide ((Prologue.Control.positive (intBits 32 z)).toNat = 0) := by
  have h : (intBits 32 z).toNat < 2^32 := by
    simp only [intBits, truncBits, BitVec.toNat_ofNat]; exact lt_of_le_of_lt (Nat.mod_le _ _)
      (Nat.mod_lt _ (by norm_num : 0 < 2^32))
  generalize intBits 32 z = b at h ⊢
  unfold Prologue.Control.positive
  simp only [scmpi, r32, truncBits, BitVec.toNat_ofNat, PTX.compare, toSigned, i32]
  have e0 : (BitVec.ofInt 64 0).toNat = 0 := by decide
  have m : b.toNat % 2^32 = b.toNat := Nat.mod_eq_of_lt h
  simp only [e0, m, Nat.zero_mod]
  split_ifs <;> simp_all <;> omega

/-- The numbers a Softmax entry carries are the launch's: the request's first token and length. -/
@[expose]
def EntryNumbers (Q : Params) (L : Launch) (g : Nat) (w : Value) (ent : Softmax.Control.Entry) :
    Prop :=
  (∃ d, ent = dataEntry Q L g w d) ∧
    ent.firstWord = b32 (Q.qStart ((L.ctaidOf (g/L.block)).get .z)) ∧
    ent.qlen = Q.qLen ((L.ctaidOf (g/L.block)).get .z)

/-- The request words the entry was built from are the launch's. -/
@[expose]
def EntryWords (Q : Params) (L : Launch) (g : Nat) (w : Value) (ent : Softmax.Control.Entry) :
    Prop :=
  ∃ d, ent = dataEntry Q L g w d ∧ d.seq = b32 (Q.seqK ((L.ctaidOf (g/L.block)).get .z)) ∧
    d.last = b32 (Q.qStart ((L.ctaidOf (g/L.block)).get .z + 1))

private def valid : (thread Q L g).D → Prop
  | (.inr ⟨.inl (.prologue w),.inr ⟨ent,_⟩⟩,_) => (ent.limit = Lib.blocksOf Q L (g/L.block) ∧
      decide (ent.blocks = 0 ∨ 2^31 ≤ ent.blocks) = decide (ent.limit = 0)) ∧
      EntryNumbers Q L g w ent ∧ EntryWords Q L g w ent
  | _ => True

/-- At the exit the entry's request words are the launch's. -/
private theorem handoff_numbers {w d} (hp : Pre Q L m) (hg : g<L.threads)
    (known : Prologue.Known Q ((L.ctaidOf (g/L.block)).get .z) d) (site : d.site=.exit) :
    EntryNumbers Q L g w (dataEntry Q L g w d) := by
  have f := known.first (by rw [site]; decide)
  have l := known.last (by rw [site]; decide)
  refine ⟨⟨d,rfl⟩,f,?_⟩
  have fine := Lib.qStart_mono hp (r := ((L.ctaidOf (g/L.block)).get .z)+1) (r' := Q.b)
    (by have := (Lib.coordinate_bounds hp hg).2.2; omega) le_rfl
  have mono := Lib.qStart_le hp (r := ((L.ctaidOf (g/L.block)).get .z))
    (by have := (Lib.coordinate_bounds hp hg).2.2; omega)
  have end_ := hp.cuEnd
  have nt := hp.nTokRange
  change (Prologue.Control.qlen d).toNat = _
  unfold Prologue.Control.qlen Prologue.Control.subValue
  rw [f,l]
  simp only [Params.qLen, Lib.word, Ref.Mma.wordBits, b32, sub32, truncBits, Option.getD_some,
    BitVec.toNat_ofNat, BitVec.toNat_sub,]
  omega

private theorem enter_valid (s : Startup.D) (n : Cls → Nat) :
    valid (Q := Q) (L := L) (g := g) (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred
      (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s,n) := by
  obtain ⟨site,tm,x,w⟩ := s
  cases site <;> first | trivial | (rename_i r; cases r <;> trivial)

private theorem next_valid {s sn : (thread Q L g).D} {ev k} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hg : g<L.threads) (hk : k≤(X.tr g).length)
    (he : X.get (g,k)=some ev)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some s)) (old : valid s)
    (hn : (thread Q L g).next s ev = some (some sn)) : valid sn := by
  obtain ⟨s,n⟩ := s
  obtain ⟨sn,nn⟩ := sn
  obtain ⟨step,_⟩ := thread_counted_next hn
  rcases s with init | ⟨r,d⟩
  · obtain ⟨_,_,rfl⟩ := thread_start_next step
    exact enter_valid ..
  obtain ⟨dn,sub,rfl⟩ := thread_role_next step
  rcases r with r|r
  · cases r with
    | dispatch => trivial
    | prologue w =>
      change (dataCode5 Q L g w).next _ _ = _ at sub
      rcases d with d|⟨ent,d⟩
      · obtain ⟨dt,localStep,rfl⟩ := T5.branch_inl_some sub
        unfold V5.SiteMachine.enter
        split
        · rename_i en eq
          change dataExit5 Q L g w dt = some en at eq
          unfold dataExit5 at eq
          split at eq <;> cases eq
          rename_i exit
          have known := pro_known_step hp hX he hs (pro_known hp hX hk hs) localStep
          refine ⟨⟨handoff_limit hp hg known exit,?_⟩,handoff_numbers hp hg known exit,
            ⟨dt,rfl,known.seq (by rw [exit]; decide),known.last (by rw [exit]; decide)⟩⟩
          exact skip_iff_limit _
        · trivial
      · obtain ⟨_,_,rfl⟩ := T5.branch_inr_some sub
        exact old
  · cases sub

/-- Every reached data-role state after the prologue carries the launch trip count,
including the states entered after the last Softmax poll, and the epilogue's skip of the load
is the zero trip count. -/
theorem reached_both {k w ent s n} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hg : g<L.threads) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some
      (.inr ⟨.inl (.prologue w),.inr ⟨ent,s⟩⟩,n))) : (ent.limit = Lib.blocksOf Q L (g/L.block) ∧
      decide (ent.blocks = 0 ∨ 2^31 ≤ ent.blocks) = decide (ent.limit = 0)) ∧
      EntryNumbers Q L g w ent ∧ EntryWords Q L g w ent := by
  suffices allValid : ∀ j ≤ (X.tr g).length, ∀ d, V5.Frame.stateAt (thread Q L) X g j =
      some (some d) → valid d by exact allValid k hk _ hs
  intro j
  induction j with
  | zero =>
    intro _ d reached
    rw [V5.Frame.stateAt_zero] at reached
    cases reached
    exact enter_valid ..
  | succ j ih =>
    intro len d reached
    have get := List.getElem?_eq_getElem (l := X.tr g) (i := j) (by omega)
    rw [V5.Frame.stateAt_succ get] at reached
    rcases prev : V5.Frame.stateAt (thread Q L) X g j with _|_|old <;> rw [prev] at reached <;>
      try solve | cases reached
    exact next_valid hp hX hg (by omega) get prev (ih (by omega) _ prev) reached

theorem reached_loop {k w ent s n} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hg : g<L.threads) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some
      (.inr ⟨.inl (.prologue w),.inr ⟨ent,s⟩⟩,n))) : ent.limit = Lib.blocksOf Q L (g/L.block) ∧
      decide (ent.blocks = 0 ∨ 2^31 ≤ ent.blocks) = decide (ent.limit = 0) :=
  (reached_both hp hX hg hk hs).1

theorem reached_numbers {k w ent s n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hg : g<L.threads) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some
      (.inr ⟨.inl (.prologue w),.inr ⟨ent,s⟩⟩,n))) : EntryNumbers Q L g w ent :=
  (reached_both hp hX hg hk hs).2.1

theorem reached_words {k w ent s n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hg : g<L.threads) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some
      (.inr ⟨.inl (.prologue w),.inr ⟨ent,s⟩⟩,n))) : EntryWords Q L g w ent :=
  (reached_both hp hX hg hk hs).2.2

theorem reached_limit {k w ent s n} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hg : g<L.threads) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some
      (.inr ⟨.inl (.prologue w),.inr ⟨ent,s⟩⟩,n))) : ent.limit = Lib.blocksOf Q L (g/L.block) :=
  (reached_loop hp hX hg hk hs).1

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.ResourceSites -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.Tmem.Pair

theorem tmem_op_pc {L m X g k ev} (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g,k)=some ev) (res : isTmemOp ev=true) : ev.pc ∈ Lib.resPcs := by
  obtain ⟨_,grp,dst,act,rfl⟩ := tmemOp_resource res
  obtain ⟨_,bad⟩|⟨_,_,_,_,hc,fire⟩ := V5.Core.get_source hX he
  · cases bad
  · exact Lib.res_pc' hc fire rfl

private theorem worker_sites {Q L g w x} (s : (workerCode5 Q L g w x).D)
    (hi : (workerCode5 Q L g w x).inv s) (high : 128≤g%L.block) :
    (workerCode5 Q L g w x).pc s ∉ Lib.resPcs := by
  rcases s with ⟨s,r⟩|⟨i,s⟩
  · change s.pc ∉ Lib.resPcs
    cases s <;> try decide
    have low := hi.1 rfl
    omega
  · cases i
    all_goals change s.site.pc ∉ Lib.resPcs
    all_goals generalize s.site=site
    all_goals cases site <;> repeat' first | decide +kernel | (rename_i j; revert j)

theorem worker_no_resource {Q L m X g k w x s n ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (he : X.get (g,k)=some ev)
    (hu : ∀ f, ev.kind≠.ub f) (hs : V5.Frame.stateAt (thread Q L) X g k =
      some (some (.inr ⟨.inl (.dispatch w x),s⟩,n))) : isTmemOp ev=false := by
  cases h : isTmemOp ev with
  | false => rfl
  | true =>
    have pc := event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
    have hi := (reached_table hf (lt_of_get hX he) (noUbBefore_of_get hX he) hs).1
    have high := (worker_warp hp hX (List.getElem?_eq_some_iff.mp he).1.le hs).1
    exact (worker_sites s hi high ((show ev.pc = (workerCode5 Q L g w x).pc s from pc) ▸ tmem_op_pc
        hX he h)).elim

private theorem data_sites {Q L g w} (s : (dataCode5 Q L g w).D) :
    (dataCode5 Q L g w).pc s ∈ Lib.resPcs → (dataCode5 Q L g w).pc s=2851 := by
  rcases s with s|⟨_,s|⟨_,s⟩⟩
  · have h := s.site.pc_range
    change s.site.pc ∈ Lib.resPcs → s.site.pc=2851
    simp only [Lib.resPcs,List.mem_cons,List.not_mem_nil,or_false]; omega
  · rcases s.site.pc_range with h|h
    · change s.site.pc ∈ Lib.resPcs → s.site.pc=2851
      simp only [Lib.resPcs,List.mem_cons,List.not_mem_nil,or_false]; omega
    · change s.site.pc ∈ Lib.resPcs → s.site.pc=2851
      rw [h]; decide
  · change s.site.pc ∈ Lib.resPcs → s.site.pc=2851
    generalize s.site=site
    cases site <;> repeat' first | decide +kernel | (rename_i j; revert j)

theorem data_resource {Q L m X g k w s n ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ev)
    (hu : ∀ f, ev.kind≠.ub f) (hs : V5.Frame.stateAt (thread Q L) X g k =
      some (some (.inr ⟨.inl (.prologue w),s⟩,n))) :
    isTmemOp ev = decide ((dataCode5 Q L g w).pc s=2851) := by
  have pc := event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
  change ev.pc=(dataCode5 Q L g w).pc s at pc
  by_cases hd : (dataCode5 Q L g w).pc s=2851
  · rw [decide_eq_true hd]
    obtain ⟨t,ins,o,ht,_,hc,fire⟩ := fired_siteU (fun g hg => thread_sound hp hg) hX he hs hu
    change kernel.code[(dataCode5 Q L g w).pc s]?=_ at hc
    change Fires ((dataCode5 Q L g w).pc s) _ ev o at fire
    rw [hd] at hc fire
    obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2851))
    obtain ⟨_,eq⟩|⟨_,_,eq⟩ := V5.Domain.fires_tmemTmpl V5.Domain.tmemTmpl_dealloc fire
    · cases eq; exact (hu _ rfl).elim
    · cases ev; cases eq; rfl
  · rw [decide_eq_false hd]
    cases e : isTmemOp ev with
    | false => rfl
    | true => exact (hd (data_sites s (pc ▸ tmem_op_pc hX he e))).elim

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.WorkerCall -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

noncomputable section

private def called {Q L g w x} : (workerCode5 Q L g w x).D → Prop
  | .inl _ => True
  | .inr ⟨.loader r,_⟩ => g%L.block/32=6 ∧ r=0
  | .inr ⟨.mma r,_⟩ => g%L.block/32=7 ∧ r=0

private def entered {Q L g} : (thread Q L g).D → Prop
  | (.inr ⟨.inl (.dispatch _ _),s⟩,_) => called s
  | _ => True

private theorem call_enter {Q L g w x} (d : Dispatch.D) (ok : Dispatch.Called (g%L.block/32) d) :
    called (V5.SiteMachine.enter (dispatchHead5 Q L g w x)
      (workerFrag5 Q L g w x) workerEntry d) := by
  obtain ⟨s,r⟩ := d
  cases s <;> first | trivial | exact ok.1 rfl | exact ok.2 rfl

private theorem call_back {Q L g w x i} (s : (workerFrag5 Q L g w x i).D)
    (ok : @called Q L g w x (.inr ⟨i,s⟩)) :
    called (V5.SiteMachine.backEnter (dispatchHead5 Q L g w x)
      (workerFrag5 Q L g w x) workerEntry (workerBack5 Q L g w x) i s) := by
  cases i <;> obtain ⟨site,rest⟩ := s <;> cases site <;> trivial

theorem dispatch_bytes {Q L m X g k w x s n ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (words : RoleBytes L X)
    (he : X.get (g,k)=some ev) (hs : V5.Frame.stateAt (thread Q L) X g k =
      some (some (.inr ⟨.inl (.dispatch w x),.inl s⟩,n)))
    (read : s.site=.read) {a bs} (kind : ev.kind=.rd a bs) :
    bs=[(V5.Core.b32 (if s.round=0 then 16777730 else 50529027)).toBytes[g%L.block/32-4]?] := by
  have hg := V5.Frame.lt_of_get hX he
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs (by rw [kind]; simp)
  change ev.pc=s.site.pc at pc
  rw [read] at pc
  have eq : ev=⟨2340,.rd a bs⟩ := by cases ev; congr
  have byte := words (eq ▸ he)
  have phase := publication_prefix hp hX hg (Frame5.noUbBefore_of_get hX he) hs
  change _=3*s.round+Dispatch.publicationOffset s.site at phase
  rw [read] at phase
  change _=3*s.round+1 at phase
  simpa only [show ((X.tr g).take k).countP (Execution.isBarId 1)=1 ↔ s.round=0 by omega]
    using byte

theorem dispatch_called {Q L m X g k w x s n ev sn} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (words : RoleBytes L X)
    (he : X.get (g,k)=some ev) (hs : V5.Frame.stateAt (thread Q L) X g k =
      some (some (.inr ⟨.inl (.dispatch w x),.inl s⟩,n)))
    (move : Dispatch.next L g s ev=some (some sn)) : Dispatch.Called (g%L.block/32) sn := by
  have ⟨low,_⟩ := worker_warp hp hX (List.getElem?_eq_some_iff.mp he).1.le hs
  change 128≤g%L.block at low
  have high : g%L.block<256 := by rw [hp.block]; omega
  exact Dispatch.called_next (by omega) (by omega)
    (fun _ _ read kind => dispatch_bytes hp hX words he hs read kind) move

/-- A dispatch step keeps the round's sites and the busy warps' calls. -/
theorem dispatch_ref {Q L m X g k w x s n ev sn} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (words : RoleBytes L X)
    (he : X.get (g,k)=some ev) (hs : V5.Frame.stateAt (thread Q L) X g k =
      some (some (.inr ⟨.inl (.dispatch w x),.inl s⟩,n)))
    (al : Dispatch.Allowed s) (bz : Dispatch.Busy (g%L.block/32) s)
    (move : Dispatch.next L g s ev=some (some sn)) :
    Dispatch.Allowed sn ∧ Dispatch.Busy (g%L.block/32) sn := by
  have ⟨low,_⟩ := worker_warp hp hX (List.getElem?_eq_some_iff.mp he).1.le hs
  change 128≤g%L.block at low
  have high : g%L.block<256 := by rw [hp.block]; omega
  have read : ∀ a bs, s.site=.read → ev.kind=.rd a bs →
      bs=[(V5.Core.b32 (if s.round=0 then 16777730 else 50529027)).toBytes[g%L.block/32-4]?] :=
    fun _ _ read kind => dispatch_bytes hp hX words he hs read kind
  exact ⟨Dispatch.allowed_next (by omega) (by omega) read al move,
    Dispatch.busy_next (by omega) (by omega) read bz move⟩

private theorem step_worker {Q L m X g k w x d n ev dn} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (words : RoleBytes L X)
    (he : X.get (g,k)=some ev) (hs : V5.Frame.stateAt (thread Q L) X g k =
      some (some (.inr ⟨.inl (.dispatch w x),d⟩,n))) (ok : called d)
    (step : (workerCode5 Q L g w x).next d ev=some (some dn)) : called dn := by
  rcases d with s|⟨i,s⟩
  · change (Dispatch.next L g s ev).map _ = _ at step
    obtain ⟨_,move,h⟩ := Option.map_eq_some_iff.mp step
    obtain ⟨sn,rfl,rfl⟩ := Option.map_eq_some_iff.mp h
    apply call_enter
    exact dispatch_called hp hX words he hs move
  · change ((workerFrag5 Q L g w x i).next s ev).map _ = _ at step
    obtain ⟨_,_,h⟩ := Option.map_eq_some_iff.mp step
    obtain ⟨sn,rfl,rfl⟩ := Option.map_eq_some_iff.mp h
    apply call_back
    cases i <;> exact ok

private theorem enter_start_WorkerCall {Q L g} (s : Startup.D) (n : Cls → Nat) :
    entered (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s,n) := by
  obtain ⟨s,t,x,w⟩ := s
  cases s <;> first | trivial | (rename_i r; cases r <;> trivial)

private theorem step_call {Q L m X g k s sn ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (words : RoleBytes L X)
    (he : X.get (g,k)=some ev) (hs : V5.Frame.stateAt (thread Q L) X g k=some (some s))
    (ok : entered s) (hn : (thread Q L g).next s ev=some (some sn)) : entered sn := by
  obtain ⟨s,n⟩ := s
  obtain ⟨sn,nn⟩ := sn
  obtain ⟨move,_⟩ := thread_counted_next hn
  rcases s with s|⟨r,s⟩
  · obtain ⟨_,_,rfl⟩ := thread_start_next move
    exact enter_start_WorkerCall ..
  · obtain ⟨_,step,rfl⟩ := thread_role_next move
    rcases r with (r|r)
    · cases r with
      | prologue => trivial
      | dispatch => exact step_worker hp hX words he hs ok step
    · trivial

theorem worker_called {Q L m X g k w x i s n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (words : RoleBytes L X)
    (hk : k≤(X.tr g).length) (hs : V5.Frame.stateAt (thread Q L) X g k =
      some (some (.inr ⟨.inl (.dispatch w x),.inr ⟨i,s⟩⟩,n))) :
    match i with
    | .loader r => g%L.block/32=6 ∧ r=0
    | .mma r => g%L.block/32=7 ∧ r=0 := by
  have reach {j st} (bound : j≤(X.tr g).length)
      (atSt : V5.Frame.stateAt (thread Q L) X g j=some (some st)) : entered st := by
    induction j generalizing st with
    | zero => rw [stateAt_zero] at atSt; cases atSt; exact enter_start_WorkerCall ..
    | succ j ih =>
      have ev := List.getElem?_eq_getElem (l := X.tr g) (i := j) (by omega)
      rw [stateAt_succ ev] at atSt
      rcases prev : V5.Frame.stateAt (thread Q L) X g j with _|_|old <;> rw [prev] at atSt <;>
        try solve | cases atSt
      exact step_call hp hX words ev prev (ih (by omega) prev) atSt
  have result := reach hk hs
  cases i <;> exact result

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.SoftFixed -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5
noncomputable section

private def fixedTotal (n : Cls → Nat) :=
  n (.atPc 2241)+n (.atPc 2251)+n (.atPc 999)+n (.atPc 1012)

private theorem fixed_bump (n : Cls → Nat) (ev : Event) :
    fixedTotal (V5.SiteMachine.bump cls n ev)=fixedTotal n+(Softmax.fixedSync ev.pc).toNat := by
  simp only [fixedTotal,V5.SiteMachine.bump,cls,Softmax.fixedSync]
  by_cases a : ev.pc=2241 <;> by_cases b : ev.pc=2251 <;> by_cases c : ev.pc=999 <;>
    by_cases d : ev.pc=1012 <;> simp_all <;> omega

private def onPath {Q L g} : (thread Q L g).D → Prop
  | (.inl _,n) | (.inr ⟨.inl (.prologue _),.inl _⟩,n) => fixedTotal n=0
  | (.inr ⟨.inl (.prologue _),.inr ⟨_,.inl d⟩⟩,n) => fixedTotal n+2=Softmax.fixedCount d
  | _ => True

private theorem enter_start_SoftFixed {Q L g} (s : Startup.D) (n : Cls → Nat) (z : fixedTotal n=0) :
    onPath (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s,n) := by
  obtain ⟨s,t,v,w⟩ := s
  cases s <;> try exact z
  rename_i r
  cases r <;> trivial

private theorem enter_pro {Q L g w} (s : Prologue.Control.D) (n : Cls → Nat)
    (z : fixedTotal n=0) :
    onPath (Q := Q) (L := L) (g := g) (.inr ⟨.inl (.prologue w),
      V5.SiteMachine.enter (Ref.Prologue.machine Q L g w) (fun e => softCode5 e L g)
        (dataExit5 Q L g w) s⟩,n) := by
  obtain ⟨s,a,b,c,d,e⟩ := s
  cases s <;> try exact z
  change fixedTotal n+2=2
  omega

private theorem enter_soft {Q L g w ent} (s : Softmax.Control.D) (n : Cls → Nat)
    (z : fixedTotal n+2=Softmax.fixedCount s) :
    onPath (Q := Q) (L := L) (g := g) (.inr ⟨.inl (.prologue w),.inr ⟨ent,
      V5.SiteMachine.enter (softEx ent L g) (fun _ : Unit =>
        Ref.Epilogue.machine (epiEntry5 ent (g%L.block)) L g) epiExit5 s⟩⟩,n) := by
  obtain ⟨s,i,v⟩ := s
  cases s <;> trivial

private theorem early_clear {pc : Nat} (lt : pc≤574) : Softmax.fixedSync pc=false := by
  simp only [Softmax.fixedSync,Bool.or_eq_false_iff,beq_eq_false_iff_ne]
  omega

private theorem start_clear (s : Startup.Site) : Softmax.fixedSync s.pc=false := by
  cases s <;> first | decide | (rename_i r; cases r <;> decide)

private theorem bump_early {n ev} (old : fixedTotal n=0) (clear : Softmax.fixedSync ev.pc=false) :
    fixedTotal (V5.SiteMachine.bump cls n ev)=0 := by
  rw [fixed_bump,old,clear]
  rfl

theorem soft_fixed_total {Q L m X g k w ent d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (softState w ent d n))) (nu : NoUbBefore
        X g k) :
    n (.atPc 2241)+n (.atPc 2251)+n (.atPc 999)+n (.atPc 1012)+2=Softmax.fixedCount d := by
  apply reference_induction (Q := Q) (L := L) (P := onPath) (enter_start_SoftFixed _ _ rfl) _ hk hs
    (prefix_ub_zero hs nu)
  rintro j ⟨old,n⟩ ev ⟨sn,nn⟩ get prev clean ih move
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX get prev clean
  obtain ⟨step, count⟩ := thread_counted_next move
  change nn = V5.SiteMachine.bump cls n ev at count
  subst nn
  rcases old with s|⟨r,d⟩
  · obtain ⟨_,_,rfl⟩ := thread_start_next step
    apply enter_start_SoftFixed _ _ (bump_early ih _)
    change ev.pc=s.site.pc at pc
    exact pc ▸ start_clear _
  obtain ⟨next,sub,rfl⟩ := thread_role_next step
  rcases r with r|r
  · cases r with
    | dispatch => trivial
    | prologue w =>
      change (dataCode5 Q L g w).next _ _ = _ at sub
      rcases d with s|⟨ent,s|⟨_,s⟩⟩
      · obtain ⟨_,_,rfl⟩ := T5.branch_inl_some sub
        exact enter_pro _ _ (bump_early ih (early_clear (pc ▸ s.site.pc_range.2)))
      · obtain ⟨_,go,rfl⟩ := T5.branch_inr_some sub
        obtain ⟨dn,localStep,rfl⟩ := T5.branch_inl_some go
        apply enter_soft
        change fixedTotal n+2=Softmax.fixedCount s at ih
        change ev.pc=s.site.pc at pc
        rw [fixed_bump,pc,Softmax.fixed_next localStep,←ih]
        omega
      · obtain ⟨_,go,rfl⟩ := T5.branch_inr_some sub
        obtain ⟨_,_,rfl⟩ := T5.branch_inr_some go
        trivial
  · cases sub

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.ResourceCount -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.Tmem.Pair
noncomputable section

@[expose] def softEnd {ent L g} : (softCode5 ent L g).D → Nat
  | .inl _ => 0
  | .inr ⟨_,d⟩ => (decide (d.site.pc=2855)).toNat

@[expose] def dataEnd {Q L g w} : (dataCode5 Q L g w).D → Nat
  | .inl _ => 0
  | .inr ⟨_,d⟩ => softEnd d

private theorem soft_enter_ResourceCount {ent L g} (s : Softmax.Control.D) :
    softEnd (V5.SiteMachine.enter (softEx ent L g) (fun _ : Unit =>
      Ref.Epilogue.machine (epiEntry5 ent (g%L.block)) L g) epiExit5 s)=0 := by
  obtain ⟨s,i,v⟩ := s
  cases s <;> rfl

private theorem data_enter {Q L g w} (s : Prologue.Control.D) :
    dataEnd (V5.SiteMachine.enter (Ref.Prologue.machine Q L g w)
      (fun e => softCode5 e L g) (dataExit5 Q L g w) s)=0 := by
  obtain ⟨s,a,b,c,v⟩ := s
  cases s <;> rfl

private theorem post_next {Q L g w d dn ev} (low : g%L.block<32)
    (move : (dataCode5 Q L g w).next d ev=some (some dn)) :
    dataEnd dn = dataEnd d + (decide ((dataCode5 Q L g w).pc d=2851)).toNat := by
  rcases d with d|⟨e,d⟩
  · obtain ⟨_,_,rfl⟩ := T5.branch_inl_some move
    rw [data_enter]
    have bound := d.site.pc_range
    change 0=0+(decide (d.site.pc=2851)).toNat
    rw [decide_eq_false (by omega)]; rfl
  · obtain ⟨sn,sub,rfl⟩ := T5.branch_inr_some move
    rcases d with d|⟨_,s⟩
    · obtain ⟨_,_,rfl⟩ := T5.branch_inl_some sub
      change softEnd _=0+(decide (d.site.pc=2851)).toNat
      rw [soft_enter_ResourceCount]
      have off : d.site.pc≠2851 := by
        rcases d.site.pc_range with h|h
        · omega
        · rw [h]; decide
      rw [decide_eq_false off]; rfl
    · obtain ⟨_,step,rfl⟩ := T5.branch_inr_some sub
      exact Epilogue.exit_count low step

@[expose] def resourcePhase {Q L g} : (thread Q L g).D → Nat
  | (.inl s,_) => Startup.resourceCount (g%L.block) s.site
  | (.inr ⟨.inl (.prologue _),s⟩,_) => 2+dataEnd s
  | _ => 2

private theorem enter_count {Q L g} (low : g%L.block<32) (s : Startup.D) (n : Cls → Nat) :
    resourcePhase (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s,n) =
      Startup.resourceCount (g%L.block) s.site := by
  obtain ⟨s,t,x,w⟩ := s
  cases s <;> try rfl
  rename_i r
  cases r <;> change 2=if 32≤g%L.block then 0 else 2 <;> simp [Nat.not_le_of_lt low]

/-- Exact paired-resource prefix count of warp zero through both data-role handoffs. -/
theorem resource_prefix {Q L m X g k s} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hg : g<L.threads)
    (low : g%L.block<32) (bound : k≤(X.tr g).length) (clean : NoUbBefore X g k)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some s)) :
    tmemOps ((X.tr g).take k)=resourcePhase s := by
  induction k generalizing s with
  | zero =>
    rw [stateAt_zero] at hs
    cases hs
    rw [show resourcePhase (thread Q L g).init=0 from
      (enter_count low ..).trans (Startup.resource_init ..)]
    rfl
  | succ j ih =>
    have he := List.getElem?_eq_getElem (l := X.tr g) (i := j) (by omega)
    rw [stateAt_succ he] at hs
    rcases prev : V5.Frame.stateAt (thread Q L) X g j with _|_|old <;> rw [prev] at hs <;>
      try solve | cases hs
    have hu := clean j (by omega) _ he
    have nu := noUbBefore_of_get hX he
    have oldCount := ih (by omega) nu prev
    have hi := (reached_table hf hg nu prev).1
    rw [List.take_succ_eq_append_getElem (by omega)]
    simp only [tmemOps,List.countP_append,List.countP_singleton]
    change tmemOps ((X.tr g).take j)+_=_
    rw [oldCount]
    obtain ⟨old,n⟩ := old
    obtain ⟨sn,nn⟩ := s
    obtain ⟨move,_⟩ := thread_counted_next hs
    rcases old with d|⟨r,d⟩
    · obtain ⟨dn,go,rfl⟩ := thread_start_next move
      rw [enter_count low]
      have step := Startup.resource_next hi.1 (start_ev hp hX he prev hu) go
      rw [step]; cases isTmemOp (X.tr g)[j] <;> rfl
    · obtain ⟨dn,step,rfl⟩ := thread_role_next move
      rcases r with (r|r)
      · cases r with
        | dispatch =>
          have high := (worker_warp hp hX (by omega) prev).1
          omega
        | prologue =>
          have kind := data_resource hp hX he hu prev
          change 2+dataEnd d+(if isTmemOp (X.tr g)[j] then 1 else 0)=2+dataEnd dn
          rw [post_next low step,kind]
          cases decide ((dataCode5 Q L g _).pc d=2851) <;> simp [Nat.add_assoc]
      · cases step

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.MmaHistory -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

/-- No MMA step has been issued: the ledger counts none at the QK and the PV pcs. -/
@[expose] def QkZero (n : Cls → Nat) : Prop :=
  ∀ j : Fin 8, n (.atPc (Mma.qkPc j)) = 0 ∧ n (.atPc (Mma.pvPc j)) = 0

private def mmaLocal {Q L g} (I : Mma.D → (Cls → Nat) → Prop) : (thread Q L g).D → Prop
  | (.inl _,n) => QkZero n
  | (.inr ⟨.inl (.dispatch _ _),.inl s⟩,n) => s.round = 0 → QkZero n
  | (.inr ⟨.inl (.dispatch _ _),.inr ⟨.mma _,d⟩⟩,n) => I d n
  | _ => True

private theorem enter_local {Q L g} (I : Mma.D → (Cls → Nat) → Prop) (s : Startup.D)
    (n : Cls → Nat) (hz : QkZero n) : mmaLocal (Q := Q) (L := L) (g := g) I
      (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
        (T5.gatedExit Startup.enterOf (sel L g)) s,n) := by
  obtain ⟨site,tm,x,w⟩ := s
  cases site <;> try exact hz
  rename_i r
  cases r with
  | dp => trivial
  | worker => exact fun _ => hz

private theorem entry_mma {v : Dispatch.D} {r : Nat} (h : workerEntry v = some (.mma r)) :
    v.site = .mmaEntry := by
  unfold workerEntry at h
  cases hs : v.site <;> simp [hs] at h ⊢

/-- The startup and the dispatch machine never fire at a QK or a PV pc. -/
private theorem keep_zero {Q L g} {d : (thread Q L g).D} {ev : Event} {n : Cls → Nat}
    (pc : ev.pc = (thread Q L g).pc d) (hd : ∀ w x r s n, d ≠ workerState w x r s n)
    (hz : QkZero n) : QkZero (V5.SiteMachine.bump cls n ev) := by
  have never : ∀ p : Nat, 2344 < p → p < 2557 → p ≠ 2422 → ev.pc ≠ p := by
    intro p h1 h2 h3 h
    obtain ⟨w,x,r,s,m,e⟩ := (state_role d).worker (pc ▸ h ▸ h1) (pc ▸ h ▸ h2) (pc ▸ h ▸ h3)
    exact hd _ _ _ _ _ e
  intro j
  have rq : 2344 < Mma.qkPc j ∧ Mma.qkPc j < 2557 ∧ Mma.qkPc j ≠ 2422 := by
    fin_cases j <;> decide
  have rp : 2344 < Mma.pvPc j ∧ Mma.pvPc j < 2557 ∧ Mma.pvPc j ≠ 2422 := by
    fin_cases j <;> decide
  have nq := never _ rq.1 rq.2.1 rq.2.2
  have np := never _ rp.1 rp.2.1 rp.2.2
  simp only [V5.SiteMachine.bump, cls, (hz j).1, (hz j).2]
  simp [nq, np, beq_false_of_ne]

/-- **A position-level invariant of the MMA lane**: the step sees the event at the position of
the state (its ledger counts `.all`). -/
theorem mma_history_at {Q L m X g w x round} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (I : Mma.D → (Cls → Nat) → Prop) (start : ∀ n, QkZero n → I {} n)
    (step : ∀ k d n e d', X.get (g,k) = some e → (∀ f, e.kind ≠ .ub f) → n .all = k →
      e.pc = d.site.pc → Mma.Inv d → V5.pollRound 2462 ((X.tr g).take k) = (Mma.polls d).1 →
      V5.pollRound 2510 ((X.tr g).take k) = (Mma.polls d).2 →
      (∃ t ins o, kernel.code[d.site.pc]? = some ins ∧
        Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) → I d n →
      Mma.next L g d e = some (some d') → I d' (V5.SiteMachine.bump cls n e))
    {k d n} (hk : k ≤ (X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some (workerState w x (.mma round) d n)))
    (zero : n .ub = 0) : I d n := by
  have old : mmaLocal (Q := Q) (L := L) (g := g) I (workerState w x (.mma round) d n) := by
    apply reference_induction (mmaLocal I) _ _ hk hs zero
    · exact enter_local I _ _ (fun _ => ⟨rfl, rfl⟩)
    · rintro j ⟨s,c⟩ ev ⟨sn,cn⟩ get prev hu ih move
      obtain ⟨sub,count⟩ := thread_counted_next move
      change cn=V5.SiteMachine.bump cls c ev at count
      subst cn
      rcases s with s|⟨r,s⟩
      · have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX get prev hu
        obtain ⟨_,_,rfl⟩ := thread_start_next sub
        exact enter_local I _ _ (keep_zero pc (fun _ _ _ _ _ => nofun) ih)
      · obtain ⟨_,fired,rfl⟩ := thread_role_next sub
        rcases r with (r|r)
        · cases r with
          | prologue => trivial
          | dispatch w' x' =>
            rcases s with d|⟨i,d⟩
            · obtain ⟨v', hz, rfl⟩ := T5.loop_inl_some fired
              have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX get prev hu
              have rm := Dispatch.round_mono hz
              have zb : v'.round = 0 → QkZero (V5.SiteMachine.bump cls c ev) := fun h =>
                keep_zero pc (fun _ _ _ _ _ => nofun) (ih (by omega))
              have called := dispatch_called hp hX words get prev hz
              unfold V5.SiteMachine.enter
              split <;> first | exact zb |
                (rename_i i hi; cases i <;> first |
                  exact start _ (zb (called.2 (entry_mma hi)).2) | trivial)
            · have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX get prev hu
              obtain ⟨s', hz, rfl⟩ := T5.loop_inr_some fired
              have back : ∀ (hh : mmaLocal (Q := Q) (L := L) (g := g) I
                  (Sum.inr ⟨Sum.inl (Role.dispatch w' x'), Sum.inr ⟨i, s'⟩⟩,
                    V5.SiteMachine.bump cls c ev)),
                  mmaLocal (Q := Q) (L := L) (g := g) I
                    (Sum.inr ⟨Sum.inl (Role.dispatch w' x'),
                      (dispatchHead5 Q L g w' x').backEnter
                        (workerFrag5 Q L g w' x') workerEntry (workerBack5 Q L g w' x') i s'⟩,
                      V5.SiteMachine.bump cls c ev) := by
                intro hh
                have bb : ∀ p, workerBack5 Q L g w' x' i s' = some p →
                    p.round ≠ 0 ∧ p.site = .head := by
                  intro p h
                  cases i <;> (unfold workerBack5 at h; split at h <;> simp at h <;>
                    (obtain ⟨-, rfl⟩ := h; simp))
                unfold V5.SiteMachine.backEnter
                split
                · rename_i p hb
                  obtain ⟨hr, hs0⟩ := bb p hb
                  unfold V5.SiteMachine.enter
                  simp only [workerEntry, hs0]
                  exact fun h => absurd h hr
                · exact hh
              apply back
              cases i with
              | loader _ => trivial
              | mma _ =>
                change ev.pc=d.site.pc at pc
                have hg := V5.Frame.lt_of_get hX get
                have nu := noUbBefore_of_get hX get
                obtain ⟨hi,_,_,hq,hp',-⟩ := reached_table hf hg nu prev
                obtain ⟨t,ins,o,_,_,hc,ff⟩ := Frame5.fired_siteU
                  (fun g hg => thread_sound hp hg) hX get prev hu
                change kernel.code[d.site.pc]? = some ins at hc
                change Fires d.site.pc _ ev o at ff
                exact step j d c ev s' get hu (by
                  have h := fcount prev .all
                  have len : j < (X.tr g).length := (List.getElem?_eq_some_iff.mp get).1
                  simp only [cls,List.countP_true,List.length_take] at h
                  omega) pc hi.1 ((fcount prev (.poll 2462)).symm.trans hq)
                  ((fcount prev (.poll 2510)).symm.trans hp')
                  ⟨t,ins,o,hc,ff⟩ ih hz
        · trivial
  exact old

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.WorkerIdle -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

noncomputable section

private def idleAt {Q L g} : (thread Q L g).D → Prop
  | (.inr ⟨.inl (.dispatch _ _),.inl s⟩,_) => Dispatch.IdleLow (g%L.block/32) s ∧
    s.site≠.loaderEntry ∧ s.site≠.mmaEntry
  | _ => True

private theorem idle_start {Q L g} (s : Startup.D) (n : Cls → Nat) :
    idleAt (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s,n) := by
  obtain ⟨s,t,x,w⟩ := s
  cases s <;> first | trivial |
    (rename_i r; cases r <;> first | trivial |
      exact ⟨(fun h => by rcases h with h|h|h|h <;> cases h),nofun,nofun⟩)

private theorem idle_enter {Q L g w x n} (d : (dispatchHead5 Q L g w x).D)
    (ok : Dispatch.IdleLow (g%L.block/32) d) :
    @idleAt Q L g (.inr ⟨.inl (.dispatch w x),V5.SiteMachine.enter (dispatchHead5 Q L g w x)
      (workerFrag5 Q L g w x) workerEntry d⟩,n) := by
  obtain ⟨s,r⟩ := d
  cases s <;> first | trivial | exact ⟨ok,nofun,nofun⟩

private theorem idle_step {Q L m X g k s sn ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (words : RoleBytes L X)
    (he : X.get (g,k)=some ev) (hs : V5.Frame.stateAt (thread Q L) X g k=some (some s))
    (ok : idleAt s) (hn : (thread Q L g).next s ev=some (some sn)) : idleAt sn := by
  obtain ⟨s,n⟩ := s
  obtain ⟨sn,nn⟩ := sn
  obtain ⟨mv,_⟩ := thread_counted_next hn
  rcases s with s|⟨r,s⟩
  · obtain ⟨_,_,rfl⟩ := thread_start_next mv
    exact idle_start ..
  · obtain ⟨_,step,rfl⟩ := thread_role_next mv
    rcases r with (r|r)
    · cases r with
      | prologue => trivial
      | dispatch w x =>
        rcases s with d|⟨i,d⟩
        · have ⟨low,_⟩ := worker_warp hp hX (List.getElem?_eq_some_iff.mp he).1.le hs
          change 128≤g%L.block at low
          change (Dispatch.next L g d ev).map _ = _ at step
          obtain ⟨_,move,h⟩ := Option.map_eq_some_iff.mp step
          obtain ⟨dn,rfl,rfl⟩ := Option.map_eq_some_iff.mp h
          apply idle_enter
          have lt := Nat.mod_lt g (show L.block>0 by rw [hp.block]; omega)
          rw [hp.block] at lt
          exact Dispatch.idle_next (by omega) (by rw [hp.block]; omega)
            (fun _ _ read kind => dispatch_bytes hp hX words he hs read kind) ok.1 move
        · change ((workerFrag5 Q L g w x i).next d ev).map _ = _ at step
          obtain ⟨_,_,h⟩ := Option.map_eq_some_iff.mp step
          obtain ⟨dn,rfl,rfl⟩ := Option.map_eq_some_iff.mp h
          cases i <;> obtain ⟨site,rest⟩ := dn <;> cases site <;>
            first | trivial | exact ⟨fun h => by simp at h,nofun,nofun⟩
    · trivial

/-- **A dispatch state at an idle site is a state of warp 4 or 5.** -/
theorem idle_warp {Q L m X g k w x s n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (words : RoleBytes L X)
    (hk : k≤(X.tr g).length) (hs : V5.Frame.stateAt (thread Q L) X g k =
      some (some (.inr ⟨.inl (.dispatch w x),.inl s⟩,n))) :
    Dispatch.IdleLow (g%L.block/32) s ∧ s.site≠.loaderEntry ∧ s.site≠.mmaEntry := by
  have reach {j st} (bound : j≤(X.tr g).length)
      (atSt : V5.Frame.stateAt (thread Q L) X g j=some (some st)) : idleAt st := by
    induction j generalizing st with
    | zero => rw [stateAt_zero] at atSt; cases atSt; exact idle_start ..
    | succ j ih =>
      have ev := List.getElem?_eq_getElem (l := X.tr g) (i := j) (by omega)
      rw [stateAt_succ ev] at atSt
      rcases prev : V5.Frame.stateAt (thread Q L) X g j with _|_|old <;> rw [prev] at atSt <;>
        try solve | cases atSt
      exact idle_step hp hX words ev prev (ih (by omega) prev) atSt
  exact reach hk hs

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.WorkerReads -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX.V5.Core (b32)
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.Proof

/-- A block-table load of the native loader returns the page of its slab. -/
private theorem page_read5 {Q L m X g k R0 a bs lo hi} {d : Loader.D} {t : TState} {ins o}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hg : g < L.threads)
    (he : X.get (g, k) = some ⟨d.site.pc, .rd a bs⟩) (hat : Ref.Loader.AtD Q L g R0 d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (fire : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) ⟨d.site.pc, .rd a bs⟩ o)
    (hh : hi = Lib.blocksOf Q L (g / L.block)) (hr : Loader.Ref lo hi d)
    (site : d.site.pc = 2382 ∨ d.site.pc = 2399) {v : Value} (hv : rebuild 3 bs = .ok v) :
    Lib.PageAt Q ((L.ctaidOf (g / L.block)).get .z) ((L.ctaidOf (g / L.block)).get .x)
      (if d.site.pc = 2382 then 0 else 1) d.counter v := by
  obtain ⟨j, s, hj, hj31, hse, hs, rfl⟩ := Loader.page_acc5 hp hg hat hc fire hh hr site
  have hz := (Lib.coordinate_bounds hp hg).2.2
  have ro := LaunchReads.of_forall (hX.asm _ (show Assumptions.inputReadOnly ∈
    Assumptions.all by simp [Assumptions.all]))
  have h1 := LaunchReads.value (v := b32 (Q.page ((L.ctaidOf (g / L.block)).get .z) s)) hX
    ro he (by rcases site with h | h <;> rw [h] <;> decide) rfl (fun _ _ => trivial)
    (fun j hj => by
      change m ⟨.global, 0, _ + j⟩ = _
      rw [Nat.mul_comm Q.strideBt]
      exact hp.btInput _ hz s hs j hj) (by decide : 0 < 4) rfl
  rw [hv] at h1
  cases Except.ok.inj h1
  exact ⟨j, hj, hj31, hse ▸ hs, by rw [hse]⟩

theorem loader_response {Q L m X g k w x r d n ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (pair : CountBytes Q L X)
    (he : X.get (g,k)=some ev) (hs : V5.Frame.stateAt (thread Q L) X g k =
      some (some (workerState w x (.loader r) d n))) :
    Loader.PairResponse (Iface.preloadCount Q L (g/L.block)) (iterCount Q L (g/L.block))
      d.site ev := by
  have atRead (site : d.site=.first ∨ d.site=.second) {a bs} (kind : ev.kind=.rd a bs) :
      bs=(b32 (if d.site=.second then iterCount Q L (g/L.block)
        else Iface.preloadCount Q L (g/L.block))).toBytes.map some := by
    obtain ⟨t,ins,o,⟨_,_,ht⟩,_,hc,fire⟩ := thread_fired hp hX he hs (by rw [kind]; simp)
    have pos : d.site.pc=2345 := by rcases site with h|h <;> rw [h] <;> rfl
    change kernel.code[d.site.pc]?=some ins at hc
    change Fires d.site.pc _ ev o at fire
    rw [pos] at hc fire
    obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2345))
    change Fires 2345 (eventTmpl Assumptions.all L g t (.mem (Lib.countLoad 2345))) ev o at fire
    have eq : ev=⟨2345,.rd a bs⟩ := by
      have pc := event_pcU (fun g hg => thread_sound hp hg) hX he hs (by rw [kind]; simp)
      change ev.pc=d.site.pc at pc
      rw [pos] at pc
      cases ev; congr
    obtain ⟨j,_,loc,val⟩ := pair (eq ▸ he) (.inl rfl)
    rw [eq] at fire
    generalize Assumptions.all = A at fire
    have read := @Lib.count_load_shape A L g t 2345 a bs o Q m hp (.inl rfl)
    generalize eventTmpl A L g t (.mem (Lib.countLoad 2345)) = tmpl at read fire
    obtain ⟨addr,_⟩ := read fire
    obtain ⟨_,sub,_,_,_⟩ := ht
    change t.sub=(if d.site=.second then 1 else 0) at sub
    have same := congrArg Loc.addr (addr.symm.trans loc)
    change L.sharedBase+212992+4*t.sub=L.sharedBase+212992+4*j.val at same
    by_cases second : d.site=.second
    · have nonzero : j≠0 := by simp [second] at sub; intro z; subst j; simp_all
      simpa [second,nonzero,iterCount, b32, V5.Core.b32] using val
    · have zero : j=0 := Fin.ext (by simp [second] at sub; omega)
      simpa [second,zero, b32, V5.Core.b32] using val
  unfold Loader.PairResponse
  split
  · rename_i ss kk
    simpa [ss, b32, V5.Core.b32] using atRead (.inl ss) kk
  · rename_i ss kk
    simpa [ss, b32, V5.Core.b32] using atRead (.inr ss) kk
  · trivial

/-- A block-table load of the loader returns the page of an existing slab. -/
theorem loader_page_response {Q L m X g k w x r d n ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ev)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some (workerState w x (.loader r) d n)))
    (ref : Loader.Ref (Iface.preloadCount Q L (g/L.block)) (iterCount Q L (g/L.block)) d) :
    Loader.PageResponse (Lib.PageAt Q ((L.ctaidOf (g/L.block)).get .z)
      ((L.ctaidOf (g/L.block)).get .x)) d ev := by
  unfold Loader.PageResponse
  split
  · rename_i u a bs ss kk
    intro v hv
    have pc := event_pcU (fun g hg => thread_sound hp hg) hX he hs (by rw [kk]; simp)
    obtain ⟨t,ins,o,⟨_,_,ht⟩,_,hc,fire⟩ := thread_fired hp hX he hs (by rw [kk]; simp)
    change ev.pc = d.site.pc at pc
    have eq : ev = ⟨d.site.pc, .rd a bs⟩ := by cases ev; congr
    rw [eq] at he fire
    have := page_read5 hp hX (lt_of_get hX he) he ht hc fire rfl ref
      (by rw [ss]; cases u <;> simp [Loader.Site.pc]) hv
    rw [ss] at this
    cases u <;> simpa [Loader.Site.pc] using this
  · trivial

theorem mma_response {Q L m X g k w x r d n ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (pair : CountBytes Q L X)
    (he : X.get (g,k)=some ev) (hs : V5.Frame.stateAt (thread Q L) X g k =
      some (some (workerState w x (.mma r) d n))) (site : d.site=.ldNum)
    {a bs v} (kind : ev.kind=.rd a bs) (rebuilds : rebuild 3 bs=.ok v) :
    Mma.readsCount v (iterCount Q L (g/L.block)) := by
  have pc := event_pcU (fun g hg => thread_sound hp hg) hX he hs (by rw [kind]; simp)
  change ev.pc=d.site.pc at pc
  rw [site] at pc
  have eq : ev=⟨2423,.rd a bs⟩ := by cases ev; congr
  obtain ⟨j,second,_,val⟩ := pair (eq ▸ he) (.inr rfl)
  obtain rfl := second rfl
  simp only [Fin.isValue,one_ne_zero,↓reduceIte] at val
  rw [val] at rebuilds
  change rebuild 3 ((V5.Core.b32 (iterCount Q L (g / L.block))).toBytes.map some) = _ at rebuilds
  rw [V5.Core.rebuild_b32] at rebuilds
  cases rebuilds
  have bound := Lib.blocksOf_lt hp (lt_of_get hX he)
  refine ⟨rfl,?_⟩
  simp [Mma.low, Ref.Mma.low, Ref.Mma.wordBits, V5.Core.b32, truncBits, iterCount]
  omega

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.DataRefStep -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

@[expose] def softRef {ent L g} (s : (softCode5 ent L g).D) (n : Cls → Nat) : Prop :=
  match s with
  | .inl d => Softmax.Ref (g%L.block) d (softCounts n) ∧ n (.poll 2565)=0
  | .inr ⟨_,d⟩ => Epilogue.Ref d (n (.poll 2565))

@[expose] def dataRef {Q L g w} (s : (dataCode5 Q L g w).D) (n : Cls → Nat) : Prop :=
  match s with
  | .inl d => Prologue.History Q L g d (proCounts L g n) ∧
    softCounts n=⟨0,0,0⟩ ∧ n (.poll 2565)=0
  | .inr ⟨_,s⟩ => softRef s n

private theorem soft_enter_DataRefStep {ent L g n} (d : Softmax.Control.D)
    (ref : Softmax.Ref (g%L.block) d (softCounts n)) (zero : n (.poll 2565)=0) :
    softRef (V5.SiteMachine.enter (softEx ent L g)
      (fun _ : Unit => Ref.Epilogue.machine (epiEntry5 ent (g%L.block)) L g) epiExit5 d) n := by
  by_cases ex : d.site=.epilogue
  · have h0 : Epilogue.Ref (Ref.Epilogue.machine (epiEntry5 ent (g%L.block)) L g).init 0 :=
      Epilogue.ref_init
    simpa [V5.SiteMachine.enter,epiExit5,ex,softRef,zero] using h0
  · simpa only [V5.SiteMachine.enter,epiExit5,ex,↓reduceIte,softRef] using And.intro ref zero

private theorem pro_enter_DataRefStep {Q L g w n} (d : Prologue.Control.D)
    (hist : Prologue.History Q L g d (proCounts L g n)) (clear : softCounts n=⟨0,0,0⟩)
    (final : n (.poll 2565)=0) :
    dataRef (V5.SiteMachine.enter (Ref.Prologue.machine Q L g w) (fun ent => softCode5 ent L g)
      (dataExit5 Q L g w) d) n := by
  by_cases ex : d.site=.exit
  · simp only [V5.SiteMachine.enter,dataExit5,ex,↓reduceIte,dataRef]
    change @softRef (dataEntry5 Q L g w d) L g (softCode5 (dataEntry5 Q L g w d) L g).init n

    exact ⟨clear ▸ Softmax.initial_ref _,final⟩
  · simpa only [V5.SiteMachine.enter,dataExit5,ex,↓reduceIte,dataRef] using
      And.intro hist ⟨clear,final⟩

private theorem poll_off {p ev} (ne : ev.pc≠p) : V5.okPollAt p ev=false := by
  cases ev with | mk pc kd =>
    cases kd <;> try rfl
    rename_i yes _ _
    cases yes <;> simp_all [V5.okPollAt]

theorem data_ref_next {Q L m X g k w s n ev sn} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g,k)=some ev) (hu : ∀ f, ev.kind≠.ub f)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (.inr ⟨.inl (.prologue w),s⟩,n)))
    (old : dataRef s n) (move : (dataCode5 Q L g w).next s ev=some (some sn)) :
    dataRef sn (V5.SiteMachine.bump cls n ev) := by
  obtain ⟨t,ins,o,ht,inv,hc,fire⟩ := thread_fired hp hX he hs hu
  have pc := event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
  rcases s with d|⟨ent,s⟩
  · obtain ⟨dn,step,rfl⟩ := T5.branch_inl_some move
    obtain ⟨hist,clear,final⟩ := old
    change ev.pc=d.site.pc at pc
    have small (s : Prologue.Site) (h : s≠.exit) : s.pc<574 := by
      revert h
      cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
    have live : d.site≠.exit := by
      intro ex
      have h : dataExit5 Q L g w d=none := inv.2
      simp [dataExit5,ex] at h
    have hi := pc ▸ small d.site live
    have stay (p : Nat) (big : 574≤p) : V5.SiteMachine.bump cls n ev (.poll p)=n (.poll p) := by
      simp [V5.SiteMachine.bump,cls,poll_off (show ev.pc≠p by omega)]
    apply pro_enter_DataRefStep
    · rw [pro_count_bump]
      exact Prologue.history_next hp hX he ht hc fire pc hi hist step
    · simpa only [softCounts,poll_off (show ev.pc≠1257 by omega),
        poll_off (show ev.pc≠2239 by omega),
        V5.SiteMachine.bump,cls,show (ev.pc==1013)=false from beq_eq_false_iff_ne.mpr (by omega),
        Bool.false_eq_true,↓reduceIte,Nat.add_zero] using clear
    · exact (stay 2565 (by decide)).trans final
  · obtain ⟨_,step,rfl⟩ := T5.branch_inr_some move
    rcases s with d|⟨_,d⟩
    · obtain ⟨dn,localStep,rfl⟩ := T5.branch_inl_some step
      obtain ⟨ref,final⟩ := old
      change ev.pc=d.site.pc at pc
      have clear (s : Softmax.Site) (h : s≠.epilogue) : s.pc≠2565 := by
        revert h
        cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
      have live : d.site≠.epilogue := by
        intro ex
        have h : epiExit5 d=none := inv.2
        simp [epiExit5,ex] at h
      have bump (c) : V5.SiteMachine.bump cls n ev c=n c+(cls c ev).toNat := by
        unfold V5.SiteMachine.bump
        cases cls c ev <;> rfl
      apply soft_enter_DataRefStep
      · simpa only [softCounts,Softmax.Cnt.bump,bump,cls] using
          Softmax.ref_next inv.1 ref pc localStep
      · simp [bump,cls,poll_off (pc ▸ clear d.site live),final]
    · obtain ⟨dn,localStep,rfl⟩ := T5.branch_inr_some step
      have next := Epilogue.ref_next old pc localStep
      change Epilogue.Ref dn (n (.poll 2565) + (if V5.okPollAt 2565 ev then 1 else 0))
      cases hh : V5.okPollAt 2565 ev <;> simpa [hh] using next

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.TcCount -/

section

public section

/-! # The counts of the `tcgen05` data positions of a data thread

At every reached state of a thread, the number of events at each position of `Lib.dataPcs` is a
function of the state: in the Softmax loop of the site, the round and the visits of the optional
rendezvous (`Softmax.softCount`), in the epilogue of the launch's loop count and the site
(`Epilogue.epiCount`), and zero elsewhere. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

/-- The positions the count invariant follows: the optional rendezvous and the data positions. -/
@[expose] def watchPcs : List Nat := 2326 :: Lib.dataPcs

/-- Outside the Softmax loop and the epilogue no watched position was visited. -/
@[expose] def Zero (n : Cls → Nat) : Prop := ∀ P ∈ watchPcs, n (.atPc P)=0

/-- The count invariant of a thread state. -/
@[expose] def TcInv {Q L g} : (thread Q L g).D → Prop
  | (.inr ⟨.inl (.prologue _),.inr ⟨_,.inl d⟩⟩,n) =>
    (∀ P ∈ Lib.dataPcs, n (.atPc P)=Softmax.softCount d.site d.i (n (.atPc 2326)) P) ∧
      (Softmax.visited d.site=true → 1≤n (.atPc 2326))
  | (.inr ⟨.inl (.prologue _),.inr ⟨ent,.inr ⟨_,e⟩⟩⟩,n) =>
    (∀ P ∈ Lib.dataPcs, n (.atPc P)=Softmax.softCount .epilogue ent.limit (n (.atPc 2326)) P+
      Epilogue.epiCount (epiEntry5 ent (g%L.block)).skip e.site P) ∧
      Epilogue.Live (epiEntry5 ent (g%L.block)) e.site
  | (_,n) => Zero n

private theorem enter_zero {Q L g n} (s : Startup.D) (z : Zero n) :
    TcInv (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s,n) := by
  obtain ⟨s,t,v,w⟩ := s
  cases s <;> try exact z
  rename_i r
  cases r <;> exact z

private theorem pro_enter_TcCount {Q L g w n} (s : Prologue.Control.D)
    (z : Zero n) :
    TcInv (Q := Q) (L := L) (g := g) (.inr ⟨.inl (.prologue w),
      V5.SiteMachine.enter (Ref.Prologue.machine Q L g w) (fun e => softCode5 e L g)
        (dataExit5 Q L g w) s⟩,n) := by
  obtain ⟨s,a,b,c,d,e⟩ := s
  cases s <;> try exact z
  have clear : n (.atPc 2326)=0 := z 2326 (by simp [watchPcs])
  refine ⟨fun P hP => ?_,fun h => ?_⟩
  · rw [z P (List.mem_cons_of_mem _ hP),clear]
    simp only [Softmax.softCount]
    split_ifs <;> simp [Softmax.afterLdS,Softmax.afterWaitLd,Softmax.afterTmemSt,
      Softmax.afterTmemWait]
  · cases h

private theorem soft_enter_TcCount {Q L g w ent n} (s : Softmax.Control.D)
    (z : (∀ P ∈ Lib.dataPcs, n (.atPc P)=Softmax.softCount s.site s.i (n (.atPc 2326)) P) ∧
      (Softmax.visited s.site=true → 1≤n (.atPc 2326)))
    (lim : s.site=.epilogue → s.i=ent.limit) :
    TcInv (Q := Q) (L := L) (g := g) (.inr ⟨.inl (.prologue w),.inr ⟨ent,
      V5.SiteMachine.enter (softEx ent L g) (fun _ : Unit =>
        Ref.Epilogue.machine (epiEntry5 ent (g%L.block)) L g) epiExit5 s⟩⟩,n) := by
  obtain ⟨s,i,v⟩ := s
  cases s <;> try exact z
  obtain ⟨cnt,-⟩ := z
  have hi : i=ent.limit := lim rfl
  subst hi
  refine ⟨fun P hP => ?_,?_⟩
  · rw [cnt P hP]
    simp [Epilogue.epiCount]
    split_ifs <;> simp [Epilogue.afterLoad,Epilogue.afterWaitLd]
  · rintro (h|h|h) <;> (change Epilogue.Site.wait=_ at h; cases h)

private theorem bump_pc (n : Cls → Nat) (ev : Event) (P : Nat) :
    V5.SiteMachine.bump cls n ev (.atPc P)=n (.atPc P)+(decide (ev.pc=P)).toNat := by
  change n _+(if cls (.atPc P) ev then 1 else 0)=_
  simp only [cls,beq_iff_eq]
  split_ifs <;> simp_all

private theorem bump_other (n : Cls → Nat) (ev : Event) (P : Nat) (h : ev.pc≠P) :
    V5.SiteMachine.bump cls n ev (.atPc P)=n (.atPc P) := by
  rw [bump_pc,decide_eq_false h]; rfl

theorem startup_data_pc (s : Startup.Site) {P : Nat} (h : P ∈ watchPcs) : s.pc≠P := by
  simp only [watchPcs,Lib.dataPcs,List.mem_cons,List.not_mem_nil,or_false] at h
  cases s <;> first | (rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) |
    (rename_i r; cases r <;> rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)

theorem prologue_data_pc (s : Prologue.Site) {P : Nat} (h : P ∈ watchPcs) : s.pc≠P := by
  have := s.pc_range
  simp only [watchPcs,Lib.dataPcs,List.mem_cons,List.not_mem_nil,or_false] at h
  omega

theorem worker_data_pc {Q L g w x s n P}
    (hi : (thread Q L g).inv (.inr ⟨.inl (.dispatch w x),s⟩,n)) (h : P ∈ watchPcs) :
    (thread Q L g).pc (.inr ⟨.inl (.dispatch w x),s⟩,n)≠P := by
  intro eq
  have pl := state_role (Q := Q) (L := L) (g := g) (.inr ⟨.inl (.dispatch w x),s⟩,n)
  rw [eq] at pl
  simp only [watchPcs,Lib.dataPcs,List.mem_cons,List.not_mem_nil,or_false] at h
  by_cases c : 574<P ∧ P<2331
  · obtain ⟨_,_,_,_,h⟩ := pl.softmax c.1 c.2
    cases h
  · obtain ⟨_,_,_,_,h⟩ := pl.epilogue (by omega) (by omega) hi
    cases h

theorem tc_inv {Q L m X g k s} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hg : g<L.threads)
    (hk : k≤(X.tr g).length) (hs : V5.Frame.stateAt (thread Q L) X g k=some (some s))
    (nu : NoUbBefore X g k) : TcInv s := by
  apply reference_induction (P := TcInv) (enter_zero _ (fun _ _ => rfl)) _ hk hs
    (prefix_ub_zero hs nu)
  rintro j ⟨old,n⟩ ev ⟨sn,nn⟩ get prev clean ih move
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX get prev clean
  have hi := (reached_table hf hg (Frame5.noUbBefore_of_get hX get) prev).1
  obtain ⟨step, count⟩ := thread_counted_next move
  change nn = V5.SiteMachine.bump cls n ev at count
  subst nn
  rcases old with s|⟨r,d⟩
  · obtain ⟨_,go,rfl⟩ := thread_start_next step
    change ev.pc=s.site.pc at pc
    change Zero n at ih
    exact enter_zero _ (fun P hP => by
      rw [bump_other _ _ _ (pc ▸ startup_data_pc s.site hP)]; exact ih P hP)
  obtain ⟨next,sub,rfl⟩ := thread_role_next step
  rcases r with r|r
  · cases r with
    | dispatch w x =>
      change Zero n at ih
      intro P hP
      rw [bump_other _ _ _ (pc ▸ worker_data_pc hi hP)]
      exact ih P hP
    | prologue w =>
      change (dataCode5 Q L g w).next d ev = some (some next) at sub
      rcases d with s|⟨ent,s|⟨_,s⟩⟩
      · obtain ⟨dn,go,rfl⟩ := T5.branch_inl_some sub
        change ev.pc=s.site.pc at pc
        change Zero n at ih
        exact pro_enter_TcCount _ (fun P hP => by
          rw [bump_other _ _ _ (pc ▸ prologue_data_pc s.site hP)]; exact ih P hP)
      · obtain ⟨_,go,rfl⟩ := T5.branch_inr_some sub
        obtain ⟨dn,localStep,rfl⟩ := T5.branch_inl_some go
        change ev.pc=s.site.pc at pc
        obtain ⟨cnt,vis⟩ := ih
        refine soft_enter_TcCount _ ⟨fun P hP => ?_,fun h => ?_⟩
          (fun h => Softmax.epilogue_limit localStep h)
        · have step := (Softmax.count_next (n (.atPc 2326)) P hP vis localStep).1
          simp only [beq_eq_decide] at step
          rw [bump_pc,bump_pc,pc,cnt P hP]
          exact step.symm
        · have step := (Softmax.count_next (n (.atPc 2326)) 1265 (by simp [Lib.dataPcs]) vis
            localStep).2 h
          rw [bump_pc,pc]
          simpa only [beq_eq_decide] using step
      · obtain ⟨_,go,rfl⟩ := T5.branch_inr_some sub
        obtain ⟨_,localStep,rfl⟩ := T5.branch_inr_some go
        change ev.pc=s.site.pc at pc
        obtain ⟨cnt,live⟩ := ih
        have range := s.site.pc_range
        refine ⟨fun P hP => ?_,(Epilogue.count_next 2607 (.inl rfl) live localStep).2⟩
        have same : V5.SiteMachine.bump cls n ev (.atPc 2326)=n (.atPc 2326) :=
          bump_other _ _ _ (by omega)
        change V5.SiteMachine.bump cls n ev (.atPc P)=Softmax.softCount .epilogue _
          (V5.SiteMachine.bump cls n ev (.atPc 2326)) P+_
        rw [same]
        by_cases e : P=2607 ∨ P=2608
        · have step := (Epilogue.count_next P e live localStep).1
          simp only [beq_eq_decide] at step
          rw [bump_pc,pc,cnt P hP]
          omega
        · have off : s.site.pc≠P := by
            simp only [Lib.dataPcs,List.mem_cons,List.not_mem_nil,or_false] at hP
            omega
          rw [bump_other _ _ _ (pc ▸ off),cnt P hP]
          simp only [Epilogue.epiCount]
          split_ifs <;> first | rfl | (exfalso; omega)
  · cases sub

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.SoftmaxEvent -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof

private theorem softmax_ref_at {Q L X g k w ent d n} (hf : Follow Q L X)
    (hg : g < L.threads) (nu : Frame5.NoUbBefore X g k)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some (softState w ent d n))) :
    Softmax.Ref (g % L.block) d ⟨V5.pollRound 1257 ((X.tr g).take k),
      V5.pollRound 2239 ((X.tr g).take k), ((X.tr g).take k).countP (fun a => a.pc == 1013)⟩ := by
  have ref := ((hf g hg k).2 _ hs (prefix_ub_zero hs nu)).2
  change Softmax.Ref _ d (softCounts n) at ref
  have cnt (c : Cls) : n c = ((X.tr g).take k).countP (cls c) := fcount hs c
  change Softmax.Ref _ d ⟨((X.tr g).take k).countP (cls (.poll 1257)),
    ((X.tr g).take k).countP (cls (.poll 2239)), ((X.tr g).take k).countP (cls (.atPc 1013))⟩
  rw [← cnt (.poll 1257), ← cnt (.poll 2239), ← cnt (.atPc 1013)]
  exact ref

/-- The control invariant and poll ledger at a Softmax event. -/
theorem softmax_event_ref {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some ev) (hu : ∀ f, ev.kind ≠ .ub f)
    (lo : 574 < ev.pc) (hi : ev.pc < 2331) :
    ∃ ent d, Softmax.Control.Inv ent (g % L.block) d ∧ ev.pc = d.site.pc ∧
      Softmax.Ref (g % L.block) d ⟨V5.pollRound 1257 ((X.tr g).take k),
        V5.pollRound 2239 ((X.tr g).take k), ((X.tr g).take k).countP (fun a => a.pc == 1013)⟩ := by
  obtain ⟨w, ent, d, n, hs, hinv, hpc⟩ := at_site_inv hp hX he hu lo hi
  exact ⟨ent, d, hinv, hpc,
    softmax_ref_at hf (V5.Frame.lt_of_get hX he) (Frame5.noUbBefore_of_get hX he) hs⟩

/-- **The native facts at a softmax state that fires an occurring event.** -/
theorem softmax_occ_state {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (he : Occurs L X g k ev)
    (hu : ∀ f, ev.kind ≠ .ub f) (lo : 574 < ev.pc) (hi : ev.pc < 2331) :
    ∃ (ent : Softmax.Control.Entry) (y : Softmax.Data.D) (t : TState) (ins : Instr)
      (u : Option TState), (∃ w n, V5.Frame.stateAt (thread Q L) X g k =
        some (some (softState w ent y.c n))) ∧ (softValEx ent L g).AtD y t ∧
      Softmax.Control.Inv ent (g%L.block) y.c ∧
      ev.pc = y.c.site.pc ∧ kernel.code[y.c.site.pc]? = some ins ∧
      Fires y.c.site.pc (eventTmpl Assumptions.all L g t ins.op) ev u ∧
      Softmax.Ref (g%L.block) y.c ⟨V5.pollRound 1257 ((X.tr g).take k),
        V5.pollRound 2239 ((X.tr g).take k), ((X.tr g).take k).countP (fun a => a.pc == 1013)⟩ := by
  have hg := he.lt hX
  obtain ⟨s,hs,pc,-,-,-,-,hI,-⟩ := he.site hp hX hf hu
  obtain ⟨w,ent,d,n,rfl⟩ := (pc ▸ state_role s).softmax lo hi
  have ref := softmax_ref_at hf hg (he.noUb hX) hs
  obtain ⟨y, rfl, hsL⟩ := lateSoft_of_control hs
  have hC : ∀ g < L.threads, (lateThread Q L g).Sound := fun _ h => lateThread_sound hp h
  rcases he with he | ⟨hg, rfl, -, t, t1, mm, u, hrun, hl, hout, hfire⟩
  · obtain ⟨t, ins, u, ht, -, hc, fire⟩ := Frame5.fired_siteU hC hX he hsL hu
    change kernel.code[Ref.Softmax.Site.pc y.c.site]? = some ins at hc
    change Fires (Ref.Softmax.Site.pc y.c.site) _ ev u at fire
    rw [Softmax.Data.site_pc_eq] at hc fire
    exact ⟨ent, y, t, ins, u, ⟨w, n, hs⟩, ht, hI.1, pc, hc, fire, ref⟩
  have dead : V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t →
      False := by
    rintro ⟨t', f, hl', hout'⟩
    obtain rfl := V5.Core.stop_unique hl hl' ⟨_, hout⟩ ⟨_, hout'⟩
    obtain rfl := Out.ev.inj (hout.symm.trans hout')
    exact hu f (congrArg Event.kind hfire.1)
  rcases Frame5.end_atU hC hg hrun hsL with ⟨_, ins, hl', hat, -, hins, hout'⟩ | hd
  · obtain rfl := V5.Core.stop_unique hl hl' ⟨_, hout⟩ ⟨_, hout'⟩
    obtain rfl := Out.ev.inj (hout.symm.trans hout')
    have hpc : t1.pc = y.c.site.pc :=
      ((lateThread Q L g).atD_pc hat).trans (Softmax.Data.site_pc_eq _)
    change kernel.code[Ref.Softmax.Site.pc y.c.site]? = some ins at hins
    rw [Softmax.Data.site_pc_eq] at hins
    exact ⟨ent, y, t1, ins, u, ⟨w, n, hs⟩, hat, hI.1, pc, hins, hpc ▸ hfire, ref⟩
  · exact (dead hd).elim

theorem softmax_occ {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (he : Occurs L X g k ev)
    (hu : ∀ f, ev.kind ≠ .ub f) (lo : 574 < ev.pc) (hi : ev.pc < 2331) :
    ∃ (ent : Softmax.Control.Entry) (y : Softmax.Data.D) (t : TState) (ins : Instr)
      (u : Option TState), (softValEx ent L g).AtD y t ∧
      Softmax.Control.Inv ent (g%L.block) y.c ∧
      ev.pc = y.c.site.pc ∧ kernel.code[y.c.site.pc]? = some ins ∧
      Fires y.c.site.pc (eventTmpl Assumptions.all L g t ins.op) ev u ∧
      Softmax.Ref (g%L.block) y.c ⟨V5.pollRound 1257 ((X.tr g).take k),
        V5.pollRound 2239 ((X.tr g).take k), ((X.tr g).take k).countP (fun a => a.pc == 1013)⟩ := by
  obtain ⟨ent, y, t, ins, u, -, h⟩ := softmax_occ_state hp hX hf he hu lo hi
  exact ⟨ent, y, t, ins, u, h⟩

theorem softmax_event {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (he : X.get (g,k) = some ev)
    (hu : ∀ f, ev.kind ≠ .ub f) (lo : 574 < ev.pc) (hi : ev.pc < 2331) :
    ∃ (ent : Softmax.Control.Entry) (y : Softmax.Data.D) (t : TState) (ins : Instr)
      (u : Option TState), (softValEx ent L g).AtD y t ∧
      Softmax.Control.Inv ent (g%L.block) y.c ∧
      ev.pc = y.c.site.pc ∧ kernel.code[y.c.site.pc]? = some ins ∧
      Fires y.c.site.pc (eventTmpl Assumptions.all L g t ins.op) ev u ∧
      Softmax.Ref (g%L.block) y.c ⟨V5.pollRound 1257 ((X.tr g).take k),
        V5.pollRound 2239 ((X.tr g).take k), ((X.tr g).take k).countP (fun a => a.pc == 1013)⟩ :=
  softmax_occ hp hX hf (.inl he) hu lo hi

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.Export.Tmem -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.Tmem.Pair PTX.Proof

private theorem initial {L g d p grp dst act}
    (inv : Startup.Inv L g d) (active : Startup.enterOf d=none)
    (ev : Startup.Ev L g d ⟨p,.tc (.resource grp dst act)⟩) :
    g%L.block<32 ∧ grp=.one ∧ TmemShape (Startup.resourceCount (g%L.block) d.site) act := by
  obtain ⟨s,t,x,w⟩ := d
  cases s
  case enter => cases active
  case allocWr => obtain ⟨_,_,h⟩ := ev; cases h
  case ld0 => obtain ⟨_,_,h,_⟩ := ev; cases h
  case shfl => obtain ⟨_,_,h⟩ := ev; cases h
  case bar0 => cases ev
  case bar1 => cases ev
  all_goals
    have low := inv (by simp)
    cases ev
    exact ⟨low,rfl,by simp [Startup.resourceCount,Nat.not_le_of_lt low,TmemShape]⟩

private theorem operation {Q L m X g k p grp dst act} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hg : g<L.threads)
    (he : X.get (g,k)=some ⟨p,.tc (.resource grp dst act)⟩) :
    g%L.block/32=0 ∧ grp=.one ∧ TmemShape (tmemOps ((X.tr g).take k)) act ∧
      (Iface.BaseRead L X → ∀ a n, act=.dealloc a n → a=0) := by
  obtain ⟨s,hs,_⟩ := good_stateU (fun g h => thread_sound hp h) hX he
    (fun _ _ h => by cases h) (hf g hg k)
  have hu := noUbBefore_of_get hX he
  have hk := (List.getElem?_eq_some_iff.mp he).1.le
  have hi := (reached_table hf hg hu hs).1
  have pc := event_pcU (fun g h => thread_sound hp h) hX he hs (by simp)
  change p=_ at pc
  obtain ⟨d,n⟩ := s
  rcases d with d|⟨r,d⟩
  · obtain ⟨low,rfl,sh⟩ := initial hi.1 (T5.gatedExit_none.mp hi.2)
      (start_ev hp hX he hs (by simp))
    rw [resource_prefix hp hX hf hg low hk hu hs]
    refine ⟨by omega,rfl,sh,?_⟩
    intro _ a n req
    subst act
    have ev := start_ev hp hX he hs (by simp)
    have active := T5.gatedExit_none.mp hi.2
    obtain ⟨site,t,x,w⟩ := d
    cases site <;> simp_all [Startup.resourceCount,TmemShape,Nat.not_le_of_lt low]
    · obtain ⟨_,_,eq⟩ := ev; cases eq
    · cases active
  · rcases r with (r|r)
    · cases r with
      | dispatch => cases worker_no_resource hp hX hf he (by simp) hs
      | prologue w =>
        have kind := data_resource hp hX he (by simp) hs
        have raw := of_decide_eq_true kind.symm
        have pos : p=2851 := pc.trans raw
        obtain ⟨_,e,s,_,eq⟩ := (pc ▸ state_role _).epilogue (by omega) (by omega) hi
        cases eq
        change p=s.site.pc at pc
        have site : s.site=.dealloc := by
          have h := pc.symm.trans pos
          revert h
          generalize s.site=st
          cases st <;> repeat' first | decide +kernel | (rename_i j; revert j)
        obtain ⟨st,v⟩ := s
        change st=.dealloc at site
        subst st
        have low : g%L.block<32 := hi
        obtain ⟨t,ins,o,ht,_,hc,fire⟩ := thread_fired hp hX he hs (by simp)
        obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2851))
        obtain ⟨a,rfl,rfl,rfl,addr⟩ := Epilogue.dealloc_kind fire rfl
        rw [resource_prefix hp hX hf hg low hk hu hs]
        refine ⟨by omega,rfl,⟨_,rfl⟩,?_⟩
        intro base _ _ req
        cases req
        have word : e.base=V5.Core.b32 0 := recorded_zero hp hX base hk hu hs
        obtain ⟨_,_,_,_,⟨-,reg⟩,-⟩ := ht
        change t.regs Ref.Epilogue.rBase=some e.base at reg
        rw [Ref.Epilogue.rBase_eq] at reg
        rw [word] at reg
        rw [V5Facts.readBits_b32' reg] at addr
        cases addr
        rfl
    · exact (launch_lane hp hX hk hs).elim

/-- Each warp-zero resource trace allocates, relinquishes and deallocates in order. -/
public theorem tmem_ops {Q L m X} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) : Tmem.One.Tmem1Ops L X 0 := by
  refine ⟨by rw [hp.block]; decide,?_⟩
  intro g k p grp dst act hg he
  obtain ⟨hw,hg,shape,_⟩ := operation hp hX hf hg he
  exact ⟨hw,hg,shape⟩

public theorem dealloc_zero {Q L m X g k p grp dst a n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (base : Iface.BaseRead L X)
    (hg : g<L.threads) (he : X.get (g,k)=some ⟨p,.tc (.resource grp dst (.dealloc a n))⟩) :
    a=0 := by
  obtain ⟨_,_,_,zero⟩ := operation hp hX hf hg he
  exact zero base a n rfl

/-- A return of a warp-zero lane has all three resource requests in its prefix. -/
public theorem exit_ops {Q L m X g k p} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hg : g<L.threads) (warp : g%L.block/32=0)
    (he : X.get (g,k)=some ⟨p,.exit⟩) : tmemOps ((X.tr g).take k)=3 := by
  obtain ⟨s,hs,_⟩ := good_stateU (fun g h => thread_sound hp h) hX he
    (fun _ _ h => by cases h) (hf g hg k)
  have hk := (List.getElem?_eq_some_iff.mp he).1.le
  have low : g%L.block<32 := by omega
  rw [resource_prefix hp hX hf hg low hk (noUbBefore_of_get hX he) hs]
  obtain ⟨_,_,_,_,_,hc,fire⟩ := fired_siteU (fun g h => thread_sound hp h) hX he hs (by simp)
  have ret := Lib.ret_pc' hc fire rfl
  simp only [Lib.retPcs,List.mem_singleton] at ret
  obtain ⟨d,n⟩ := s
  rcases d with d|⟨r,d⟩
  · change d.site.pc=2855 at ret
    exfalso
    revert ret
    generalize d.site=site
    cases site <;> first | decide | (rename_i r; cases r <;> decide)
  · rcases r with (r|r)
    · cases r with
      | dispatch =>
        have high := (worker_warp hp hX hk hs).1
        change 128≤g%L.block at high
        omega
      | prologue =>
        rcases d with d|⟨e,d|⟨_,d⟩⟩
        · change d.site.pc=2855 at ret
          have bound := d.site.pc_range
          omega
        · change d.site.pc=2855 at ret
          rcases d.site.pc_range with range|range
          · omega
          · rw [range] at ret; contradiction
        · change Epilogue.Control.D at d
          change d.site.pc=2855 at ret
          change 2+(decide (d.site.pc=2855)).toNat=3
          rw [decide_eq_true ret]
          rfl
    · exact (launch_lane hp hX hk hs).elim

public theorem tmem_facts {Q L m X} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : Iface.BaseRead L X) : Tmem.One.Tmem1Facts L X 0 :=
  ⟨tmem_ops hp hX hf,dealloc_zero hp hX hf base,exit_ops hp hX hf⟩

end PTX.Kernels.InklingRelDecode.Proof.Export

end

/-! ## Common.DataRef -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private def dataLocal {Q L g} : (thread Q L g).D → Prop
  | (.inl s,n) => LaunchCounts n (Startup.barriers s.site)
  | (.inr ⟨.inl (.prologue _),s⟩,n) => dataRef s n
  | _ => True

private theorem entered_data {Q L g n} (s : Startup.D)
    (h : LaunchCounts n (Startup.barriers s.site)) :
    dataLocal (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s,n) := by
  obtain ⟨site,tm,x,w⟩ := s
  cases site <;> try exact h
  rename_i r
  cases r with
  | worker => trivial
  | dp =>
    change LaunchCounts n 2 at h
    refine ⟨pro_history_start h,?_,h.poll _ (by decide)⟩
    simp [softCounts,h.poll _ (by decide : 27≤1257),h.poll _ (by decide : 27≤2239),
      h.visit _ (by decide : 27≤1013)]

theorem data_reference {Q L m X g k w d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (.inr ⟨.inl (.prologue w),d⟩,n)))
    (zero : n .ub=0) : dataRef d n := by
  apply reference_induction dataLocal _ _ hk hs zero
  · exact entered_data _ launch_counts_init
  · rintro j ⟨s,c⟩ ev ⟨sn,cn⟩ get prev hu ih move
    obtain ⟨sub,count⟩ := thread_counted_next move
    change cn=V5.SiteMachine.bump cls c ev at count
    subst cn
    rcases s with s|⟨r,s⟩
    · obtain ⟨_,step,rfl⟩ := thread_start_next sub
      exact entered_data _ (launch_counts_step ih (start_ev hp hX get prev hu) step)
    · obtain ⟨_,step,rfl⟩ := thread_role_next sub
      rcases r with (r|r)
      · cases r with
        | prologue => exact data_ref_next hp hX get hu prev ih step
        | dispatch => trivial
      · trivial

/-- The history of the prologue site a step is taken from. -/
theorem data_ref_get {Q L m X g j ev w d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (get : X.get (g,j)=some ev)
    (prev : V5.Frame.stateAt (thread Q L) X g j=some (some (.inr ⟨.inl (.prologue w),d⟩,n))) :
    dataRef d n :=
  data_reference hp hX (List.getElem?_eq_some_iff.mp get).1.le prev
    (prefix_ub_zero prev (Frame5.noUbBefore_of_get hX get))

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.Export.AllocBefore -/

section

public section

/-! # An event past the first barrier 0 follows its CTA's allocation

The first `bar.sync 0` is the CTA's, so lane 0 of warp 0 made its first arrival, and before it the
lane's allocation (its first paired operation, of 512 columns). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX PTX.Proof PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.Tmem.Pair

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem get_of_take {g n j : Nat} {x : Event} (h : ((X.tr g).take n)[j]? = some x) :
    j < n ∧ X.get (g, j) = some x := by
  have hj : j < n := by
    have := (List.getElem?_eq_some_iff.mp h).1
    simp only [List.length_take] at this
    omega
  refine ⟨hj, ?_⟩
  change (X.tr g)[j]? = _
  rw [← h, List.getElem?_take, ite_eq_left hj]

/-- **An MMA, load or store has crossed its thread's first barrier 0.** -/
public theorem tc_after_start {g j pc : Nat} {k : TcKind} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,j) = some ⟨pc,.tc k⟩)
    (hk : (∃ d s a mk, k = .mma d s a mk) ∨ (∃ a v s, k = .ld a v s) ∨ ∃ a v s, k = .st a v s) :
    1 ≤ ((X.tr g).take j).countP (Execution.isBarId 0) := by
  by_contra lt
  obtain ⟨s,n,-,hs,-,hE⟩ := early_at (Q := Q) hp hX he (by simp) (by unfold c0; omega)
  obtain ⟨site,tm,x,bw⟩ := s
  simp only at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl <;> simp only [Startup.Ev] at hE
  all_goals rcases hk with ⟨d,s,a,mk,rfl⟩|⟨a,v,s,rfl⟩|⟨a,v,s,rfl⟩
  all_goals simp at hE

public theorem alloc_before {h f : Nat} {ev : Event} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (h,f) = some ev) (late : 1 ≤ ((X.tr h).take f).countP (Execution.isBarId 0)) :
    ∃ j pc grp dst n, X.get ((h/L.block)*L.block + 0*32, j) =
        some ⟨pc,.tc (.resource grp dst (.alloc n))⟩ ∧
      j+1 < (X.tr ((h/L.block)*L.block + 0*32)).length ∧
      baseCausality L X ((h/L.block)*L.block + 0*32, j) (h,f) ∧
      ((X.tr ((h/L.block)*L.block + 0*32)).take (j+1)).countP (Execution.isBarId 0) ≤ 1 ∧
      ∃ i e', j < i ∧ X.get ((h/L.block)*L.block + 0*32, i) = some e' ∧ ∀ f, e'.kind ≠ .ub f := by
  have hb : L.block = 256 := hp.block
  have hg := V5.Frame.lt_of_get hX he
  have hflen : f < (X.tr h).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨b,evb,hbget,hbid,hbc⟩ :=
    MbarRing.Slot.exists_nth_countP (Execution.isBarId 0) (show 0 + 1 ≤ _ from late)
  obtain ⟨hbf,hgb⟩ := get_of_take hbget
  rw [List.take_take,Nat.min_eq_left hbf.le] at hbc
  obtain ⟨pcb,kb⟩ := evb
  obtain ⟨cntb,mb,rfl⟩ : ∃ cnt mode, kb = .bar 0 cnt mode := by
    cases kb <;> simp [Execution.isBarId] at hbid
    rename_i id c md
    cases id <;> simp at hbid
    exact ⟨c,md,rfl⟩
  obtain ⟨hw,hcnt⟩ := bar0_sources (Q := Q) hp hX (h,b) pcb cntb ⟨mb,hgb⟩ hg
    (by dsimp only; omega)
  subst hcnt
  have hfb : X.IsBarrier (h,b) 0 none pcb :=
    Consistent.isBarrier_of_arrival (Fact.out) hX ⟨mb,hgb⟩
  set z := (h/L.block)*L.block + 0*32 with hzdef
  have hcta : z/L.block = h/L.block := by rw [hzdef,hb]; omega
  have hz : z < L.threads := by
    show (h/L.block)*L.block + 0*32 < L.grid*L.block
    have hg' : h < L.grid*L.block := hg
    rw [hb] at hg' ⊢
    omega
  obtain ⟨i,pci,hzi,hci⟩ := NamedBar.early_member_arrival (f := (h,b)) hX
    (n := CtaBarrier.warps L.block) (by simp [CtaBarrier.warps,hb]) rfl (Finset.card_range _)
    (fun w hw => by simp only [Finset.mem_range,CtaBarrier.warps,hb] at hw ⊢; omega) (by decide)
    (bar0_sources (Q := Q) hp hX) hfb (by dsimp only; omega) (by dsimp only; omega) hcta
    (by simp only [Finset.mem_range,CtaBarrier.warps,hzdef,hb]; omega)
    (fun ⟨jx,pcx,hx⟩ => by
      have h1 := bar0_exit (Q := Q) hp hX hx
      obtain ⟨i,ev',hi,hbi,hci⟩ :=
        MbarRing.Slot.exists_nth_countP (Execution.isBarId 0)
          (show 0 + 1 ≤ ((X.tr z).take jx).countP (Execution.isBarId 0) by unfold c0 at h1; omega)
      obtain ⟨hij,hgi⟩ := get_of_take hi
      rw [List.take_take,Nat.min_eq_left hij.le] at hci
      obtain ⟨pc',k'⟩ := ev'
      obtain ⟨c',m',rfl⟩ : ∃ cnt mode, k' = .bar 0 cnt mode := by
        cases k' <;> simp [Execution.isBarId] at hbi
        rename_i id c md
        cases id <;> simp at hbi
        exact ⟨c,md,rfl⟩
      obtain ⟨-,rfl⟩ := bar0_sources (Q := Q) hp hX (z,i) pc' c' ⟨m',hgi⟩ hz
        (by dsimp only; omega)
      exact ⟨i,pc',Consistent.isBarrier_of_arrival (Fact.out) hX ⟨m',hgi⟩,hci.trans hbc.symm⟩)
  have hzlen : i < (X.tr z).length := (List.getElem?_eq_some_iff.mp hzi).1
  have hc0 : c0 X z i = 0 := hci.trans hbc
  have hzlow : z % L.block < 32 := by rw [hzdef,hb]; omega
  obtain ⟨s,n,hσ,hs,-,hE⟩ := early_at (Q := Q) hp hX hzi (by simp) (by omega)
  have ops : tmemOps ((X.tr z).take i) = 1 := by
    rw [resource_prefix hp hX hf hz hzlow hzlen.le (noUbBefore_of_get hX hzi) hσ]
    obtain ⟨site,tm,x,bw⟩ := s
    simp only at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl <;> simp only [Startup.Ev] at hE
    · cases hE
    · obtain ⟨_,_,h⟩ := hE
      cases h
    · simp [resourcePhase,Startup.resourceCount,Nat.not_le_of_lt hzlow]
    · obtain ⟨_,_,h,_⟩ := hE
      cases h
    · simp [resourcePhase,Startup.resourceCount,Nat.not_le_of_lt hzlow]
  obtain ⟨j,x,hxget,hxop,hxc⟩ := MbarRing.Slot.exists_nth_countP isTmemOp
    (show 0 + 1 ≤ ((X.tr z).take i).countP isTmemOp by
      have : tmemOps ((X.tr z).take i) = 1 := ops
      unfold tmemOps at this
      omega)
  obtain ⟨hji,hgj⟩ := get_of_take hxget
  rw [List.take_take,Nat.min_eq_left hji.le] at hxc
  obtain ⟨pcx,kx⟩ := x
  obtain ⟨grp,dst,act,rfl⟩ : ∃ grp dst act, kx = .tc (.resource grp dst act) := by
    cases kx <;> simp [isTmemOp] at hxop
    rename_i c
    cases c <;> simp at hxop
    exact ⟨_,_,_,rfl⟩
  obtain ⟨-,-,hsh⟩ := (tmem_ops hp hX hf).event hz hgj
  have h0 : tmemOps ((X.tr z).take j) = 0 := hxc
  rw [h0] at hsh
  simp only [TmemShape] at hsh
  subst hsh
  have hle : c0 X z (j+1) ≤ c0 X z i := c0_mono (by omega)
  exact ⟨j,pcx,grp,dst,512,hgj,by omega,
    bar0_before (Q := Q) hp hX ⟨hz,hg,hcta⟩ hflen (by unfold c0 at *; omega) (by omega),
    by unfold c0 at *; omega,i,_,hji,hzi,by simp⟩

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end

/-! ## Common.BiasEntry -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX.V5.Core (b32)
open PTX PTX.Proof Loader.Word32

private theorem add32_words {a b : Nat} (h : a + b < 2 ^ 32) :
    add32 (W a) (W b) = W (a + b) := by
  rw [add32, r32_W (by omega), r32_W (by omega), ← BitVec.ofNat_add]
  exact V5.Arith.trunc32_ofNat_lt h

private theorem sub32_words {a b : Nat} (hab : b ≤ a) (ha : a < 2 ^ 32) :
    sub32 (W a) (W b) = W (a - b) := by
  change truncBits 32 (r32 (W a) - r32 (W b)) = W (a - b)
  rw [r32_W ha, r32_W (by omega), V5.Arith.ofNat_sub_ofNat hab (by omega)]
  exact V5.Arith.trunc32_ofNat_lt (by omega)

private theorem shru_seven {a : Nat} (ha : a < 2 ^ 32) :
    shru (W a) 7 = W (a / 2 ^ 7) := by
  have hs : (i32 7).toNat = 7 := rfl
  simp only [shru, hs, show ¬ (7 : Nat) ≥ 32 by decide, ↓reduceIte, r32_W ha]
  apply BitVec.eq_of_toNat_eq
  simp only [W, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  have hb := Nat.div_le_self a (2 ^ 7)
  omega

private theorem and_clear_low {a k : Nat} (ha : a < 2 ^ 32) (hk : k ≤ 32) :
    a &&& (2 ^ 32 - 2 ^ k) = a - a % 2 ^ k := by
  have h1 : 2 ^ 32 - 2 ^ k = (2 ^ (32 - k) - 1) <<< k := by
    rw [Nat.shiftLeft_eq, Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel hk]
  have h2 : a - a % 2 ^ k = (a / 2 ^ k) <<< k := by
    rw [Nat.shiftLeft_eq]
    have := Nat.div_add_mod a (2 ^ k)
    rw [Nat.mul_comm] at this
    omega
  rw [h1, h2]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Nat.testBit_div_two_pow]
  by_cases hik : i ≥ k
  · rw [Nat.sub_add_cancel hik]
    by_cases hi : i < 32
    · simp [hik, show i - k < 32 - k by omega]
    · have : a.testBit i = false := by
        apply Nat.testBit_lt_two_pow
        exact lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega))
      simp [hik, this]
  · simp [hik]

private theorem andi_round_128 {a : Nat} (ha : a < 2 ^ 32) :
    andi (W a) (-128) = W (a - a % 128) := by
  have hm : (i32 (-128)).toNat = 2 ^ 32 - 128 := rfl
  apply BitVec.eq_of_toNat_eq
  simp only [andi, r32_W ha, BitVec.toNat_and, W, BitVec.toNat_ofNat, hm]
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)]
  have h : a &&& (2 ^ 32 - 128) = a - a % 128 := and_clear_low (k := 7) ha (by decide)
  rw [h, Nat.mod_eq_of_lt (show a - a % 128 < 2 ^ 64 by omega)]

private theorem addi_neg {a k : Nat} (ha : a < 2 ^ 32) (hk : k < 2 ^ 31) :
    addi (W a) (-(k : Int)) = W ((a + 2 ^ 32 - k) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [addi, i32, r32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_ofInt]
  omega

private theorem positive_W (n : Nat) (h : n < 2 ^ 31) :
    Prologue.Control.positive (W n) = W n := by
  have test : scmpi .gt .s (W n) 0 = decide (n > 0) := by
    simp only [scmpi, compare, r32_W (by omega : n < 2 ^ 32), toSigned_W h]
    have zero : toSigned 32 (i32 0) = 0 := rfl
    rw [zero]
    exact decide_eq_decide.mpr (by omega)
  simp only [Prologue.Control.positive, test, decide_eq_true_eq, r32_W (show n < 2 ^ 32 by omega)]
  split
  · rfl
  · have hn : n = 0 := by omega
    rw [hn]; rfl

private theorem scmp_neg_W {a : Nat} (h : 2 ^ 31 ≤ a) (h2 : a < 2 ^ 32) :
    scmpi .gt .s (W a) 0 = false := by
  simp only [scmpi, PTX.compare, r32_W h2]
  have hn : ¬ a < 2 ^ (32 - 1) := by norm_num; omega
  have s1 : toSigned 32 (W a) = (a : Int) - 2 ^ 32 := by
    simp only [toSigned, W, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt h2]
    simp only [hn, ↓reduceIte]
  have s2 : toSigned 32 (i32 0) = 0 := by decide
  rw [s1, s2]
  simp only [decide_eq_false_iff_not]
  omega

private theorem sub_word (a b : Nat) (hab : b ≤ a) (ha : a < 2 ^ 32) :
    Prologue.Control.subValue (b32 a) (b32 b) = b32 (a - b) := by
  change Value.bits 32 (sub32 (Lib.word (b32 a)) (Lib.word (b32 b))) = _
  have w1 : Lib.word (b32 a) = W a := r32_W ha
  have w2 : Lib.word (b32 b) = W b := r32_W (by omega)
  rw [w1, w2, sub32_words hab ha]
  rfl

/-- The bias block threshold of the entry: the first block with relative logits. -/
theorem entry_nbias {Q L m g w d} (hp : Pre Q L m) (hg : g < L.threads)
    (first : d.first = b32 (Q.qStart ((L.ctaidOf (g/L.block)).get .z)))
    (last : d.last = b32 (Q.qStart (((L.ctaidOf (g/L.block)).get .z) + 1)))
    (seq : d.seq = b32 (Q.seqK ((L.ctaidOf (g/L.block)).get .z))) :
    (dataEntry Q L g w d).nbias = Q.nBias ((L.ctaidOf (g/L.block)).get .z) ∧
    (dataEntry Q L g w d).biasOffset = Q.blocks ((L.ctaidOf (g/L.block)).get .z) * 128 := by
  obtain ⟨_, _, hr⟩ := Lib.coordinate_bounds hp hg
  generalize (L.ctaidOf (g/L.block)).get .z = r at *
  have bound := (Lib.qStart_mono hp (r := r + 1) (r' := Q.b) (by omega) le_rfl).trans hp.cuEnd
  have tok := hp.nTokRange
  have len := hp.qLenSeq r hr
  have seqBound := hp.seqRange r hr
  have mono := hp.cuMono r hr
  have prior : Prologue.Control.past d = W (Q.past r) := by
    unfold Prologue.Control.past
    rw [first, last, seq, sub_word _ _ mono (by omega)]
    change Lib.word (Prologue.Control.subValue (b32 (Q.seqK r)) (b32 (Q.qLen r))) = _
    rw [sub_word _ _ len (by omega)]
    exact r32_W (by omega)
  have pastLe : Q.past r ≤ Q.seqK r := Nat.sub_le _ _
  constructor
  · change (shru (Prologue.Control.positive (addi (Prologue.Control.past d) (-1023))) 7).toNat = _
    rw [prior]
    have h1 : addi (W (Q.past r)) (-1023) = W ((Q.past r + 2 ^ 32 - 1023) % 2 ^ 32) := by
      have := addi_neg (a := Q.past r) (k := 1023) (by omega) (by norm_num)
      simpa using this
    rw [h1]
    by_cases hc : 1023 ≤ Q.past r
    · rw [show (Q.past r + 2 ^ 32 - 1023) % 2 ^ 32 = Q.past r - 1023 by omega,
        positive_W _ (by omega), shru_seven (by omega)]
      have small : (Q.past r - 1023) / 2 ^ 7 < 2 ^ 64 := by
        have := Nat.div_le_self (Q.past r - 1023) (2 ^ 7)
        omega
      rw [V5.Arith.toNat_ofNat_of_lt small]
      rfl
    · rw [show (Q.past r + 2 ^ 32 - 1023) % 2 ^ 32 = Q.past r + 2 ^ 32 - 1023 by omega]
      have neg : scmpi .gt .s (W (Q.past r + 2 ^ 32 - 1023)) 0 = false :=
        scmp_neg_W (by omega) (by omega)
      simp only [Prologue.Control.positive, neg]
      have s0 : (shru 0 7).toNat = 0 := by decide
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [s0]
      have z : Q.nBias r = 0 := by
        have : Q.past r < 1023 := by omega
        unfold Params.nBias
        omega
      exact z.symm
  · change (andi (add32 (addi (Lib.word d.seq) 127)
      (shru (shrs (addi (Lib.word d.seq) 127) 31) 25)) (-128)).toNat = _
    have word : Lib.word (b32 (Q.seqK r)) = W (Q.seqK r) := r32_W (by omega)
    have a127 : addi (W (Q.seqK r)) 127 = W (Q.seqK r + 127) :=
      addi_W (n := 127) (by norm_num) (by omega)
    rw [seq, word, a127]
    have sh : shrs (W (Q.seqK r + 127)) 31 = W ((Q.seqK r + 127) / 2 ^ 31) :=
      toNat_shrs_W (by omega) (k := 31) (by norm_num)
    have q0 : (Q.seqK r + 127) / 2 ^ 31 = 0 := by omega
    rw [sh, q0]
    have sh2 : shru (W 0) 25 = W 0 := rfl
    rw [sh2, add32_words (by omega), Nat.add_zero]
    rw [andi_round_128 (by omega), V5.Arith.toNat_ofNat_of_lt (by omega)]
    unfold Params.blocks
    omega

private theorem block_late (s : Prologue.Site) (b : Fin 3) (h : s.block = some b) :
    41 < s.pc := by
  have h1 : ∀ b j, 41 < Prologue.pbPc b j := by decide
  have h2 : ∀ b, 41 < Prologue.arrPc b := by decide
  have h3 : ∀ b h, 41 < Prologue.lbPc b h := by decide
  have h4 : ∀ b, 41 < Prologue.pshPc b := by decide
  have h5 : ∀ b j, 41 < Prologue.pelPc b j := by decide
  have h6 : ∀ b j, 41 < Prologue.ptcPc b j := by decide
  cases s <;> simp only [Prologue.Site.block, reduceCtorEq] at h <;>
    simp only [Prologue.Site.pc] <;>
    first | exact h1 _ _ | exact h2 _ | exact h3 _ _ | exact h4 _ | exact h5 _ _ | exact h6 _ _

/-- **A prologue state at a site of a preload block is in a block the CTA preloads.** -/
theorem pro_gate {Q L m X g k w d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hg : g < L.threads) (hk : k ≤ (X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some (.inr ⟨.inl (.prologue w), .inl d⟩, n)))
    (nu : Frame5.NoUbBefore X g k) :
    ∀ b : Fin 3, d.site.block = some b → b.val < Iface.preloadCount Q L (g / L.block) := by
  intro b hb
  have late := block_late d.site b hb
  have hist := (data_reference hp hX hk hs (prefix_ub_zero hs nu)).1
  have cap := Prologue.preload_count hp hg (hist.known.first (by omega))
    (hist.known.last (by omega)) (hist.known.seq (by omega))
  rw [← cap]
  exact lt_min b.isLt (hist.block b hb)

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.DataOrdinal -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private def ordinalInv {Q L g} (p : Nat) : (thread Q L g).D → Prop
  | (.inl s,n) => LaunchCounts n (Startup.barriers s.site)
  | (.inr ⟨.inl (.prologue _),.inl d⟩,n) =>
    n (.bar 0)=Prologue.preloadPosition p d.site ∧ n (.atPc 2326)=0
  | (.inr ⟨.inl (.prologue _),.inr ⟨_,.inl d⟩⟩,n) =>
    n (.bar 0)+2=3+5*p+Softmax.fixedCount d+n (.atPc 2326)
  | (.inr ⟨.inl (.prologue _),.inr ⟨ent,.inr ⟨_,e⟩⟩⟩,n) =>
    n (.bar 0)+2=3+5*p+Softmax.fixedCount ⟨.epilogue,ent.limit,{}⟩+n (.atPc 2326)+
      Lib.afterFinal e.site.pc
  | _ => True

private theorem start_at_DataOrdinal {Q L g n p} (s : Startup.D)
    (h : LaunchCounts n (Startup.barriers s.site)) :
    ordinalInv p (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s,n) := by
  obtain ⟨s,t,v,w⟩ := s
  cases s <;> try exact h
  rename_i r
  cases r with
  | dp => exact ⟨h.first,h.visit _ (by decide)⟩
  | worker => trivial

private theorem pro_at_DataOrdinal {Q L g w n p} (s : Prologue.Control.D)
    (z : n (.bar 0)=Prologue.preloadPosition p s.site) (clear : n (.atPc 2326)=0) :
    ordinalInv (Q := Q) (L := L) (g := g) p (.inr ⟨.inl (.prologue w),
      V5.SiteMachine.enter (Ref.Prologue.machine Q L g w) (fun e => softCode5 e L g)
        (dataExit5 Q L g w) s⟩,n) := by
  obtain ⟨s,a,b,c,d,e⟩ := s
  cases s <;> try exact ⟨z,clear⟩
  change n (.bar 0)+2=3+5*p+2+n (.atPc 2326)
  change n (.bar 0)=3+5*p at z
  omega

private theorem soft_at_DataOrdinal {Q L g w ent n p} (s : Softmax.Control.D)
    (z : n (.bar 0)+2=3+5*p+Softmax.fixedCount s+n (.atPc 2326))
    (lim : s.site=.epilogue → s.i=ent.limit) :
    ordinalInv (Q := Q) (L := L) (g := g) p (.inr ⟨.inl (.prologue w),.inr ⟨ent,
      V5.SiteMachine.enter (softEx ent L g) (fun _ : Unit =>
        Ref.Epilogue.machine (epiEntry5 ent (g%L.block)) L g) epiExit5 s⟩⟩,n) := by
  obtain ⟨s,i,v⟩ := s
  cases s <;> try trivial
  have hi : i=ent.limit := lim rfl
  subst hi
  exact z

private theorem pro_sites (s : Prologue.Site) : Lib.zeroSite s.pc=Prologue.preloadSync s := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem soft_sites (s : Softmax.Site) : (Lib.zeroSite s.pc).toNat=
    (Softmax.fixedSync s.pc).toNat+(s.pc==2326).toNat := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem epi_sites (s : Epilogue.Site) : (Lib.zeroSite s.pc).toNat =
    (Lib.finalSync s.pc).toNat := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem bar_bump {Q L m X g k n ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (get : X.get (g,k)=some ev)
    (nu : ∀ f, ev.kind≠.ub f) :
    V5.SiteMachine.bump cls n ev (.bar 0)=n (.bar 0)+(Lib.zeroSite ev.pc).toNat := by
  have kind := Lib.zero_event hX hp.block get nu
  change n _+(if cls (.bar 0) ev then 1 else 0)=_
  rw [cls_bar0,kind]
  cases Lib.zeroSite ev.pc <;> rfl

private theorem ordinal_at {Q L m X g k s} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some s)) (nu : NoUbBefore X g k) :
    ordinalInv (Iface.preloadCount Q L (g/L.block)) s := by
  let p := Iface.preloadCount Q L (g/L.block)
  apply reference_induction (P := ordinalInv p) (start_at_DataOrdinal _ launch_counts_init) _ hk hs
    (prefix_ub_zero hs nu)
  rintro j ⟨old,n⟩ ev ⟨sn,nn⟩ get prev clean ih move
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX get prev clean
  obtain ⟨step, count⟩ := thread_counted_next move
  change nn = V5.SiteMachine.bump cls n ev at count
  subst nn
  rcases old with s|⟨r,d⟩
  · obtain ⟨_,go,rfl⟩ := thread_start_next step
    exact start_at_DataOrdinal _ (launch_counts_step ih (start_ev hp hX get prev clean) go)
  obtain ⟨next,sub,rfl⟩ := thread_role_next step
  rcases r with r|r
  · cases r with
    | dispatch => trivial
    | prologue w =>
      change (dataCode5 Q L g w).next _ _ = _ at sub
      rcases d with s|⟨ent,s|⟨_,s⟩⟩
      · obtain ⟨dn,go,rfl⟩ := T5.branch_inl_some sub
        have hg := V5.Frame.lt_of_get hX get
        have hist := (data_reference hp hX (List.getElem?_eq_some_iff.mp get).1.le prev
          (prefix_ub_zero prev (Frame5.noUbBefore_of_get hX get))).1
        change ev.pc=s.site.pc at pc
        obtain ⟨z,clear⟩ := ih
        apply pro_at_DataOrdinal
        · rw [bar_bump hp hX get clean,pc,pro_sites,z,Prologue.preload_sync_next go _ hist.block]
          intro large
          exact Prologue.preload_count hp hg (hist.known.first (by omega))
            (hist.known.last (by omega)) (hist.known.seq (by omega))
        · have small := s.site.pc_range.2
          simp [V5.SiteMachine.bump,cls,clear,show ev.pc≠2326 by omega]
      · obtain ⟨_,go,rfl⟩ := T5.branch_inr_some sub
        obtain ⟨dn,localStep,rfl⟩ := T5.branch_inl_some go
        refine soft_at_DataOrdinal _ ?_ (fun h => Softmax.epilogue_limit localStep h)
        change ev.pc=s.site.pc at pc
        change n (.bar 0)+2=3+5*p+Softmax.fixedCount s+n (.atPc 2326) at ih
        rw [bar_bump hp hX get clean,pc,soft_sites,Softmax.fixed_next localStep]
        change _=3+5*p+_+(n (.atPc 2326)+(if ev.pc==2326 then 1 else 0))
        rw [pc]
        cases s.site.pc==2326 <;> simp_all only [Bool.false_eq_true,ite_false,Bool.toNat_false,
          ite_true,Bool.toNat_true] <;> omega
      · obtain ⟨_,go,rfl⟩ := T5.branch_inr_some sub
        obtain ⟨_,localStep,rfl⟩ := T5.branch_inr_some go
        change ev.pc=s.site.pc at pc
        change n (.bar 0)+2=_ at ih
        change _=3+5*p+_+(n (.atPc 2326)+(if ev.pc==2326 then 1 else 0))+_
        rw [bar_bump hp hX get clean,pc,epi_sites,Epilogue.final_step localStep]
        have far : (s.site.pc==2326)=false := by
          have := s.site.pc_range.1
          simp only [beq_eq_false_iff_ne]
          omega
        simp only [far,Bool.false_eq_true,ite_false]
        omega
  · cases sub

/-- Actual physical barrier ordinal, including the CTA's launch-dependent
preload and exactly one extra barrier per observed O rescale. -/
theorem data_ordinal {Q L m X g k w ent d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (softState w ent d n))) (nu : NoUbBefore
        X g k) :
    n (.bar 0)+2=3+5*Iface.preloadCount Q L (g/L.block)+Softmax.fixedCount d+n (.atPc 2326) := by
  exact ordinal_at hp hX hk hs nu

/-- Barrier-zero ordinal of an epilogue state: the loop ran to its limit, and the final
rendezvous is counted once the site is past it. -/
theorem epilogue_ordinal {Q L m X g k w ent e n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (epiState w ent e n))) (nu : NoUbBefore X
        g k) :
    n (.bar 0)+2=3+5*Iface.preloadCount Q L (g/L.block)+
      Softmax.fixedCount ⟨.epilogue,ent.limit,{}⟩+n (.atPc 2326)+Lib.afterFinal e.site.pc :=
  ordinal_at hp hX hk hs nu

theorem preload_ordinal {Q L m X g k w d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (proState w d n))) (nu : NoUbBefore X g
        k) :
    n (.bar 0)=Prologue.preloadPosition (Iface.preloadCount Q L (g/L.block)) d.site :=
  (ordinal_at hp hX hk hs nu).1

/-- A preload thread has not met the optional rendezvous. -/
theorem preload_clear {Q L m X g k w d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (proState w d n))) (nu : NoUbBefore X g
        k) :
    n (.atPc 2326)=0 :=
  (ordinal_at hp hX hk hs nu).2

/-- A startup thread has counted only its own startup rendezvous. -/
theorem startup_counts {Q L m X g k s n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (.inl s,n))) (nu : NoUbBefore X g k) :
    LaunchCounts n (Startup.barriers s.site) :=
  ordinal_at hp hX hk hs nu

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.ShuffleOrdinal -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private def phase : Startup.Site → Nat
  | .enter _ => 1
  | _ => 0

private def shflInv {Q L g} (X : Execution) (p : Nat) : (thread Q L g).D → Prop
  | (.inl s,n) => n .shfl=phase s.site
  | (.inr ⟨.inl (.prologue _),.inl d⟩,n) => n .shfl=1+Prologue.shflPosition p d.site
  | (.inr ⟨.inl (.prologue _),.inr ⟨_,.inl d⟩⟩,n) =>
    n .shfl=1+p+Softmax.shflCount d ∧ (Softmax.needsPrevious d.site=true → 0 < d.i) ∧
      (Softmax.held d.site=true → Lib.ShflAt X g 1261 (1+p+Lib.shflBase d.i) d.held.base)
  | (.inr ⟨.inl (.prologue _),.inr ⟨ent,.inr ⟨_,e⟩⟩⟩,n) =>
    1+p+Lib.shflBase ent.limit ≤ n .shfl ∧
      ((e.site=.wait ∨ e.site=.shfl) → n .shfl=1+p+Lib.shflBase ent.limit) ∧
      (e.site=.load → Lib.ShflAt X g 2603 (1+p+Lib.shflBase ent.limit) e.received) ∧
      (Epilogue.pastShfl e.site=true → (epiEntry5 ent (g%L.block)).skip=false →
        2+p+Lib.shflBase ent.limit ≤ n .shfl)
  | _ => True

private theorem start_at_ShuffleOrdinal {Q L g n p X} (s : Startup.D) (h : n .shfl=phase s.site) :
    shflInv (Q := Q) (L := L) (g := g) X p
      (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s,n) := by
  obtain ⟨s,t,v,w⟩ := s
  cases s <;> try exact h
  rename_i r
  cases r with
  | dp => exact (h.trans rfl).trans (by simp [Prologue.shflPosition]; rfl)
  | worker => trivial

private theorem pro_at_ShuffleOrdinal {Q L g w n p X} (s : Prologue.Control.D)
    (z : n .shfl=1+Prologue.shflPosition p s.site) :
    shflInv (Q := Q) (L := L) (g := g) X p (.inr ⟨.inl (.prologue w),
      V5.SiteMachine.enter (Ref.Prologue.machine Q L g w) (fun e => softCode5 e L g)
        (dataExit5 Q L g w) s⟩,n) := by
  obtain ⟨s,a,b,c,d,e⟩ := s
  cases s <;> try exact z
  refine ⟨?_,fun h => ?_,fun h => ?_⟩
  · change n .shfl=1+p+0
    exact z
  · cases h
  · cases h

private theorem soft_at_ShuffleOrdinal {Q L g w ent n p X} (s : Softmax.Control.D)
    (z : n .shfl=1+p+Softmax.shflCount s ∧ (Softmax.needsPrevious s.site=true → 0 < s.i) ∧
      (Softmax.held s.site=true → Lib.ShflAt X g 1261 (1+p+Lib.shflBase s.i) s.held.base))
    (end_ : s.site=.epilogue → s.i=ent.limit) :
    shflInv (Q := Q) (L := L) (g := g) X p (.inr ⟨.inl (.prologue w),.inr ⟨ent,
      V5.SiteMachine.enter (softEx ent L g) (fun _ : Unit =>
        Ref.Epilogue.machine (epiEntry5 ent (g%L.block)) L g) epiExit5 s⟩⟩,n) := by
  obtain ⟨s,i,v⟩ := s
  cases s
  case epilogue =>
    obtain ⟨count,_⟩ := z
    have last := end_ rfl
    change i=ent.limit at last
    have total : n .shfl=1+p+Lib.shflBase ent.limit := by
      rw [count,←last]
      simp [Softmax.shflCount,Softmax.shflInRound]
    refine ⟨total.ge,fun _ => total,fun h => ?_,fun h => ?_⟩ <;> cases h
  all_goals exact z

private theorem bump_shfl {m X g k n ev} {L : Launch}
    (hX : Consistent L kernel Assumptions.all m X) (get : X.get (g,k)=some ev)
    (nu : ∀ f, ev.kind≠.ub f) :
    V5.SiteMachine.bump cls n ev .shfl=n .shfl+(decide (ev.pc ∈ Lib.shflPcs)).toNat := by
  have kind := Lib.shfl_event hX get nu
  change _+(if Execution.isShfl ev then 1 else 0)=_
  rw [kind]
  cases decide (ev.pc ∈ Lib.shflPcs) <;> rfl

private theorem startup_phase {L g d dn ev} (hn : Startup.succ L g d ev=some (some dn)) :
    phase dn.site=phase d.site+(decide (d.site.pc ∈ Lib.shflPcs)).toNat := by
  obtain ⟨s,t,x,w⟩ := d
  cases s <;> simp only [Startup.succ] at hn
  all_goals repeat' split at hn
  all_goals try contradiction
  all_goals cases hn
  all_goals rfl

private theorem pro_shuffle (s : Prologue.Site) :
    decide (s.pc ∈ Lib.shflPcs)=s.isShuffle := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem soft_shuffle (s : Softmax.Site) :
    decide (s.pc ∈ Lib.shflPcs)=s.isShuffle := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem epi_shuffle (s : Epilogue.Site) :
    decide (s.pc ∈ Lib.shflPcs)=decide (s=.shfl) := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem shfl_at {Q L m X g k s} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some s)) (nu : NoUbBefore X g k) :
    shflInv X (Iface.preloadCount Q L (g/L.block)) s := by
  let p := Iface.preloadCount Q L (g/L.block)
  apply reference_induction (P := shflInv X p)
    (start_at_ShuffleOrdinal _ (by
      change 0=phase (Startup.init L g).site
      unfold Startup.init
      split <;> rfl))
    _ hk hs (prefix_ub_zero hs nu)
  rintro j ⟨old,n⟩ ev ⟨sn,nn⟩ get prev clean ih move
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX get prev clean
  obtain ⟨step, count⟩ := thread_counted_next move
  change nn = V5.SiteMachine.bump cls n ev at count
  subst nn
  rcases old with s|⟨r,d⟩
  · obtain ⟨_,go,rfl⟩ := thread_start_next step
    apply start_at_ShuffleOrdinal
    change ev.pc=s.site.pc at pc
    rw [bump_shfl hX get clean,pc,startup_phase go]
    exact congrArg (· + _) ih
  obtain ⟨next,sub,rfl⟩ := thread_role_next step
  rcases r with r|r
  · cases r with
    | dispatch => trivial
    | prologue w =>
      change (dataCode5 Q L g w).next _ _ = _ at sub
      rcases d with s|⟨ent,s|⟨_,s⟩⟩
      · obtain ⟨dn,go,rfl⟩ := T5.branch_inl_some sub
        have hg := V5.Frame.lt_of_get hX get
        have hist := (data_ref_get hp hX get prev).1
        change ev.pc=s.site.pc at pc
        apply pro_at_ShuffleOrdinal
        rw [bump_shfl hX get clean,pc,pro_shuffle,
          Prologue.preload_shfl_next go _ hist.block]
        · have z : n .shfl=1+Prologue.shflPosition p s.site := ih
          omega
        · intro large
          exact Prologue.preload_count hp hg (hist.known.first (by omega))
            (hist.known.last (by omega)) (hist.known.seq (by omega))
      · obtain ⟨_,go,rfl⟩ := T5.branch_inr_some sub
        obtain ⟨dn,localStep,rfl⟩ := T5.branch_inl_some go
        obtain ⟨z,before,held⟩ := ih
        change ev.pc=s.site.pc at pc
        refine soft_at_ShuffleOrdinal _ ⟨?_,Softmax.previous_next before localStep,fun hd => ?_⟩
          (Softmax.epilogue_limit localStep)
        · rw [bump_shfl hX get clean,pc,soft_shuffle,Softmax.shfl_next before localStep]
          omega
        · rcases Softmax.held_next localStep hd with ⟨site,same,m,a,b,c,ok,kind⟩|⟨h,same,base⟩
          · obtain ⟨rfl,rfl,rfl⟩ := bcast_shape hp hX get prev
              (Or.inl (by change s.site.pc=1261; rw [site]; rfl)) kind
            have at1261 : ev=⟨1261,.shfl .idx a 0 31 dn.held.base ok⟩ := by
              obtain ⟨q,kd⟩ := ev
              change q=s.site.pc at pc
              rw [site] at pc
              change q=1261 at pc
              cases pc
              change kd=_ at kind
              cases kind
              rfl
            refine ⟨j,a,ok,at1261 ▸ get,?_⟩
            have count : n .shfl=((X.tr g).take j).countP Execution.isShfl := fcount prev _
            rw [←count,z,same]
            simp [Softmax.shflCount,site,Softmax.shflInRound]
          · rw [same,base]
            exact held h
      · obtain ⟨_,go,rfl⟩ := T5.branch_inr_some sub
        obtain ⟨dn,localStep,rfl⟩ := T5.branch_inr_some go
        obtain ⟨ge,wait,load,past⟩ := ih
        obtain ⟨toLoad,toWait,toPast⟩ := Epilogue.held_next localStep
        have bump := bump_shfl (n := n) hX get clean
        change ev.pc=s.site.pc at pc
        rw [pc,epi_shuffle] at bump
        have count : n .shfl=((X.tr g).take j).countP Execution.isShfl := fcount prev _
        refine ⟨?_,fun h => ?_,fun h => ?_,fun h skip => ?_⟩
        · omega
        · have site := toWait h
          rw [site] at bump
          have := wait (.inl site)
          simp at bump
          omega
        · obtain ⟨site,m,a,b,c,ok,kind⟩ := toLoad h
          obtain ⟨rfl,rfl,rfl⟩ := bcast_shape hp hX get prev
            (Or.inr (by change s.site.pc=2603; rw [site]; rfl)) kind
          have at2603 : ev=⟨2603,.shfl .idx a 0 31 dn.received ok⟩ := by
            obtain ⟨q,kd⟩ := ev
            change q=s.site.pc at pc
            rw [site] at pc
            change q=2603 at pc
            cases pc
            change kd=_ at kind
            cases kind
            rfl
          exact ⟨j,a,ok,at2603 ▸ get,(count.symm.trans (wait (.inr site)))⟩
        · rcases toPast h with old|site|⟨site,sk⟩
          · have := past old skip
            change 2+p+Lib.shflBase ent.limit≤_
            omega
          · have := wait (.inr site)
            rw [site] at bump
            simp at bump
            change 2+p+Lib.shflBase ent.limit≤_
            omega
          · rw [sk] at skip
            cases skip
  · cases sub

/-- The shuffles a Softmax thread has made before a state: one for the startup, one per
preloaded block, and the loop rounds. -/
theorem shfl_ordinal {Q L m X g k w ent d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (softState w ent d n))) (nu : NoUbBefore
        X g k) :
    n .shfl=1+Iface.preloadCount Q L (g/L.block)+Softmax.shflCount d :=
  (shfl_at hp hX hk hs nu).1

/-- A Softmax site that follows an earlier round has a positive round index. -/
theorem shfl_previous {Q L m X g k w ent d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (softState w ent d n))) (nu : NoUbBefore
        X g k) :
    Softmax.needsPrevious d.site=true → 0<d.i := by
  obtain ⟨_,before,_⟩ := shfl_at hp hX hk hs nu
  exact before

/-- A Softmax thread at a site that holds the round's broadcast word received it at the
round's first shuffle. -/
theorem shfl_held {Q L m X g k w ent d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (softState w ent d n))) (nu : NoUbBefore
        X g k) :
    Softmax.held d.site=true → Lib.ShflAt X g 1261
      (1+Iface.preloadCount Q L (g/L.block)+Lib.shflBase d.i) d.held.base := by
  obtain ⟨_,_,held⟩ := shfl_at hp hX hk hs nu
  exact held

/-- An epilogue thread has made every shuffle of the Softmax rounds. -/
theorem shfl_epilogue {Q L m X g k w ent d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (epiState w ent d n))) (nu : NoUbBefore X
        g k) :
    1+Iface.preloadCount Q L (g/L.block)+Lib.shflBase ent.limit≤n .shfl := by
  obtain ⟨bound,_⟩ := shfl_at hp hX hk hs nu
  exact bound

/-- An epilogue thread at the wait or the shuffle has made exactly the shuffles of the Softmax
rounds; one at the load holds the word its shuffle received; one past the shuffle that does not
skip it has made it. -/
theorem shfl_epi {Q L m X g k w ent d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (epiState w ent d n))) (nu : NoUbBefore X
        g k) :
    ((d.site=.wait ∨ d.site=.shfl) →
      n .shfl=1+Iface.preloadCount Q L (g/L.block)+Lib.shflBase ent.limit) ∧
    (d.site=.load → Lib.ShflAt X g 2603
      (1+Iface.preloadCount Q L (g/L.block)+Lib.shflBase ent.limit) d.received) ∧
    (Epilogue.pastShfl d.site=true → (epiEntry5 ent (g%L.block)).skip=false →
      2+Iface.preloadCount Q L (g/L.block)+Lib.shflBase ent.limit ≤ n .shfl) := by
  obtain ⟨_,exact,load,past⟩ := shfl_at hp hX hk hs nu
  exact ⟨exact,load,past⟩

/-- A thread in the startup has made at most one shuffle. -/
theorem shfl_startup {Q L m X g k s n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (.inl s,n))) (nu : NoUbBefore X g k) :
    n .shfl≤1 := by
  have h : n .shfl=phase s.site := shfl_at hp hX hk hs nu
  rw [h]
  obtain ⟨s,t,v,w⟩ := s
  cases s <;> simp [phase]

/-- A thread in the startup has made its shuffle exactly when it is past its site. -/
theorem shfl_startup_exact {Q L m X g k s n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (.inl s,n))) (nu : NoUbBefore X g k) :
    n .shfl=match s.site with | .enter _ => 1 | _ => 0 := by
  have h : n .shfl=phase s.site := shfl_at hp hX hk hs nu
  rw [h]
  cases s.site <;> rfl

/-- A preload thread has made one shuffle for the startup and one per preloaded block it left. -/
theorem shfl_prologue {Q L m X g k w d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (proState w d n))) (nu : NoUbBefore X g
        k) :
    n .shfl=1+Prologue.shflPosition (Iface.preloadCount Q L (g/L.block)) d.site :=
  shfl_at hp hX hk hs nu


end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.Export.BaseWord -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX PTX.Proof

/-- The startup's barrier-0 count at the event of a state, and that state's site. -/
private theorem startup_count {Q L m X g k pc ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨pc,ev⟩)
    (low : pc<27) (nu : ∀ f, ev≠.ub f) :
    ∃ s : Startup.D, pc=s.site.pc ∧
      ((X.tr g).take k).countP (Execution.isBarId 0)=Startup.barriers s.site := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨s,hs,_⟩ := Frame5.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX he (fun _ f eq => nu f (congrArg Event.kind eq))
      ⟨control_tracked hp hX g k hg,fun _ _ => trivial⟩
  have pos := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs
    (fun f => nu f)
  obtain ⟨⟨site,tm,x,w⟩,n,rfl⟩ := (pos ▸ state_role s).startup low
  have lc := startup_counts hp hX (List.getElem?_eq_some_iff.mp he).1.le hs
    (Frame5.noUbBefore_of_get hX he)
  have eq := fcount hs (.bar 0)
  rw [cls_bar0] at eq
  exact ⟨⟨site,tm,x,w⟩,pos,eq.symm.trans lc.first⟩

/-- **The allocation's store is thread zero's second event, before its first barrier 0.** -/
public theorem base_store {Q L m X g k a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨11,.wr a bs⟩) :
    k=1 ∧ g%L.block=0 ∧
      ((X.tr g).take (k+1)).countP (Execution.isBarId 0)=0 := by
  obtain ⟨⟨site,tm,x,w⟩,pc,count⟩ := startup_count hp hX he (by decide) (by simp)
  have zero : ((X.tr g).take k).countP (Execution.isBarId 0)=0 := by
    rw [count]
    change 11=site.pc at pc
    cases site <;> first | rfl | contradiction | (rename_i r; cases r <;> contradiction)
  have z0 : c0 X g k = 0 := zero
  obtain ⟨hk,h0,-,-⟩ := early_write hp hX he (by omega)
  refine ⟨hk,h0,?_⟩
  have := c0_succ (X := X) (g := g) (k := k) he
  simp only [Execution.isBarId] at this
  exact this.trans zero

/-- **The base word's load follows exactly one barrier-0 event of its thread.** -/
public theorem base_load {Q L m X g k a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨13,.rd a bs⟩) :
    ((X.tr g).take k).countP (Execution.isBarId 0)=1 ∧
      ((X.tr g).take (k+1)).countP (Execution.isBarId 0)=1 := by
  obtain ⟨⟨site,tm,x,w⟩,pc,count⟩ := startup_count hp hX he (by decide) (by simp)
  have one : ((X.tr g).take k).countP (Execution.isBarId 0)=1 := by
    rw [count]
    change 13=site.pc at pc
    cases site <;> first | rfl | contradiction | (rename_i r; cases r <;> contradiction)
  have := c0_succ (X := X) (g := g) (k := k) he
  simp only [Execution.isBarId] at this
  exact ⟨one,this.trans one⟩

/-- **A proxy fence is after two barrier-0 events of its thread.** -/
public theorem fence_late {Q L m X f jf pc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (f,jf)=some ⟨pc,.fenceProxy (.async (some (.shared .cta))) none⟩) :
    2≤((X.tr f).take jf).countP (Execution.isBarId 0) := by
  by_contra lt
  have lt' : c0 X f jf ≤ 1 := by unfold c0; omega
  obtain ⟨s,n,-,hs,-,hev⟩ := early_at hp hX he (by simp) lt'
  obtain ⟨site,tm,x,bw⟩ := s
  simp only at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl <;> simp only [Startup.Ev] at hev
  · cases hev
  · obtain ⟨_,_,h⟩ := hev; cases h
  · cases hev
  · obtain ⟨_,_,h,_⟩ := hev; cases h
  · cases hev

/-- **Barrier 0's first two instances order the CTA**: an event of `g` with at most one
barrier-0 event up to and including it happens before an event of `h` of the same CTA that
follows more of them. -/
public theorem startup_before {Q L m X g h e f} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hsame : SameCta L g h)
    (hf : f<(X.tr h).length)
    (hlt : ((X.tr g).take (e+1)).countP (Execution.isBarId 0) <
      ((X.tr h).take f).countP (Execution.isBarId 0))
    (hle : ((X.tr g).take (e+1)).countP (Execution.isBarId 0)≤1) :
    baseCausality L X (g,e) (h,f) :=
  bar0_before hp hX hsame hf hlt hle

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end

/-! ## Common.BarPc -/

section

public section

/-! # The pc of a data lane's rendezvous, by its ordinal

At a state of a data thread that stands at a rendezvous, the pc is the entry of the schedule
`Lib.dataBar` at the position `t` = (barrier-zero count) + (barrier-one count) - (visits of the
optional rescale rendezvous 2326). The rescale rendezvous itself stands where `dataBar` has the
round's fourth rendezvous (999). -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

noncomputable section

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- What a data state at a rendezvous says about its pc, given its counts. -/
@[expose] def DataBarAt (Q : Params) (L : Launch) (g : Nat) (d : (thread Q L g).D) : Prop :=
  let t := d.2 (.bar 0) + publication d - d.2 (.atPc 2326)
  (thread Q L g).pc d = Lib.dataBar (Iface.preloadCount Q L (g/L.block))
      (Lib.blocksOf Q L (g/L.block)) t ∨
    ((thread Q L g).pc d = 2326 ∧ Lib.dataBar (Iface.preloadCount Q L (g/L.block))
      (Lib.blocksOf Q L (g/L.block)) t = 999)

abbrev BarSitePc (pc : Nat) : Prop := pc ∈ Lib.barOneSites ∨ Lib.zeroSite pc = true

private theorem start_bar (s : Startup.Site) (h : BarSitePc s.pc) : s = .bar0 ∨ s = .bar1 := by
  cases s <;> first | (left; rfl) | (right; rfl) | (exfalso; revert h; decide) |
    (rename_i r; cases r <;> (exfalso; revert h; decide))

private theorem pro_bar (s : Prologue.Site) (h : BarSitePc s.pc) :
    s = .bar2 ∨ (∃ b j, s = .pb b j) ∨ s = .bar18 := by
  cases s <;> first | (left; rfl) | (right; right; rfl) | (right; left; exact ⟨_,_,rfl⟩) |
    (exfalso; revert h; repeat' first | decide +kernel | (rename_i j; revert j))

private theorem soft_bar (s : Softmax.Site) (h : BarSitePc s.pc) :
    s = .bar0 ∨ s = .bar20 ∨ s = .bar21 ∨ s = .bar22 ∨ s = .bar23 ∨ s = .bar24 := by
  cases s <;> first | (left; rfl) | (right; left; rfl) | (right; right; left; rfl) |
    (right; right; right; left; rfl) | (right; right; right; right; left; rfl) |
    (right; right; right; right; right; rfl) |
    (exfalso; revert h; repeat' first | decide +kernel | (rename_i j; revert j))

private theorem epi_bar (s : Epilogue.Site) (h : BarSitePc s.pc) :
    s = .join ∨ s = .sync1 ∨ s = .sync0 := by
  cases s <;> first | (left; rfl) | (right; left; rfl) | (right; right; rfl) |
    (exfalso; revert h; repeat' first | decide +kernel | (rename_i j; revert j))

private theorem pb_pc (p lim : Nat) (b : Fin 3) (j : Fin 5) (hb : b.val < p) :
    Lib.dataBar p lim (3+5*b.val+j.val) = Prologue.pbPc b j := by
  rw [Lib.dataBar_block p lim b.val j.val hb j.2]
  fin_cases b <;> fin_cases j <;> rfl

theorem data_bar_state {k s n} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hg : g < L.threads) (hk : k ≤ (X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some (s,n))) (nu : NoUbBefore X g k)
    (tab : tableInv Q L g (s,n)) (lg : g%L.block<128)
    (bar : BarSitePc ((thread Q L g).pc (s,n))) : DataBarAt Q L g (s,n) := by
  rcases s with st | ⟨r, d⟩
  · have lc := startup_counts hp hX hk hs nu
    have c : n (.atPc 2326) = 0 := lc.visit 2326 (by decide)
    have z := lc.first
    change BarSitePc st.site.pc at bar
    have e := Lib.dataBar_startup (Iface.preloadCount Q L (g/L.block))
      (Lib.blocksOf Q L (g/L.block))
    rcases start_bar _ bar with h | h <;> simp only [DataBarAt, publication, c, z, h]
    · exact .inl e.1.symm
    · exact .inl e.2.1.symm
  rcases r with r | r
  swap
  · change BarSitePc (Startup.Entry.pc r) at bar
    exfalso
    cases r <;> revert bar <;> decide
  cases r with
  | dispatch w x =>
    have := (worker_warp hp hX hk hs).1
    omega
  | prologue w =>
    rcases d with d | ⟨ent, d | ⟨u, d⟩⟩
    · obtain ⟨-, -, hist⟩ := tab
      have z := preload_ordinal hp hX hk hs nu
      have c := preload_clear hp hX hk hs nu
      change BarSitePc d.site.pc at bar
      simp only [DataBarAt, publication, dataPublication, c, z]
      rcases pro_bar _ bar with h | ⟨b, j, h⟩ | h <;> rw [h]
      · exact .inl (Lib.dataBar_startup _ _).2.2.symm
      · have large : 41 < d.site.pc := by rw [h]; fin_cases b <;> fin_cases j <;> decide
        have cap := Prologue.preload_count hp hg (hist.known.first (by omega))
          (hist.known.last (by omega)) (hist.known.seq large)
        have bl := hist.block b (by rw [h]; rfl)
        have : b.val < Iface.preloadCount Q L (g/L.block) := by
          rw [← cap]; have := b.2; omega
        refine .inl ?_
        have pos : Prologue.preloadPosition (Iface.preloadCount Q L (g/L.block)) (.pb b j) +
            Prologue.publicationPhase (.pb b j) - 0 = 3+5*b.val+j.val := by
          simp [Prologue.preloadPosition, Prologue.publicationPhase]
        rw [pos, pb_pc _ _ b j this]
        rfl
      · exact .inl (Lib.dataBar_publish _ _).1.symm
    · obtain ⟨⟨inv, -⟩, -⟩ := tab
      have z := data_ordinal hp hX hk hs nu
      have prev := shfl_previous hp hX hk hs nu
      have lim := reached_limit hp hX hg hk hs
      change BarSitePc d.site.pc at bar
      simp only [DataBarAt, publication, dataPublication, softPublication, ← lim]
      obtain ⟨site, i, v⟩ := d
      have round (r : Nat) (hr : r < 4) (hl : i < ent.limit) (h2 : 2 ≤ 4*i+r)
          (hT : n (.bar 0) + Softmax.publicationPhase site - n (.atPc 2326) =
            3+5*Iface.preloadCount Q L (g/L.block)+(4*i+r)) :
          Lib.dataBar (Iface.preloadCount Q L (g/L.block)) ent.limit
            (n (.bar 0) + Softmax.publicationPhase site - n (.atPc 2326)) = Lib.roundBar r := by
        rw [hT]
        exact Lib.dataBar_round _ _ i r hr hl h2
      rcases soft_bar _ bar with h | h | h | h | h | h <;> subst h
      · have i0 : i = 0 := inv.init (.inr rfl)
        subst i0
        have z' : n (.bar 0)+2 = 3+5*Iface.preloadCount Q L (g/L.block)+2+n (.atPc 2326) := by
          simpa [Softmax.fixedCount, Softmax.syncPosition] using z
        have hT : n (.bar 0) + Softmax.publicationPhase .bar0 - n (.atPc 2326) =
            3+5*Iface.preloadCount Q L (g/L.block)+1 := by
          simp only [Softmax.publicationPhase]
          omega
        rw [hT]
        exact .inl (Lib.dataBar_publish _ _).2.symm
      all_goals have loop : i < ent.limit := inv.loop nofun nofun nofun (fun _ => nofun)
      · have z' : n (.bar 0)+2 = 3+5*Iface.preloadCount Q L (g/L.block)+(4*i+2)+n (.atPc 2326) := by
          simpa [Softmax.fixedCount, Softmax.syncPosition] using z
        exact .inl ((round 2 (by omega) loop (by omega) (by
          simp only [Softmax.publicationPhase]; omega)).symm)
      · have z' : n (.bar 0)+2 = 3+5*Iface.preloadCount Q L (g/L.block)+(4*i+3)+n (.atPc 2326) := by
          simpa [Softmax.fixedCount, Softmax.syncPosition] using z
        exact .inl ((round 3 (by omega) loop (by omega) (by
          simp only [Softmax.publicationPhase]; omega)).symm)
      · have pos : 0 < i := prev rfl
        have z' : n (.bar 0)+2 = 3+5*Iface.preloadCount Q L (g/L.block)+(4*i+0)+n (.atPc 2326) := by
          simpa [Softmax.fixedCount, Softmax.syncPosition] using z
        exact .inl ((round 0 (by omega) loop (by omega) (by
          simp only [Softmax.publicationPhase]; omega)).symm)
      · have pos : 0 < i := prev rfl
        have z' : n (.bar 0)+2 = 3+5*Iface.preloadCount Q L (g/L.block)+(4*i+1)+n (.atPc 2326) := by
          simpa [Softmax.fixedCount, Softmax.syncPosition] using z
        exact .inl ((round 1 (by omega) loop (by omega) (by
          simp only [Softmax.publicationPhase]; omega)).symm)
      · have z' : n (.bar 0)+2 = 3+5*Iface.preloadCount Q L (g/L.block)+(4*i+2)+n (.atPc 2326) := by
          simpa [Softmax.fixedCount, Softmax.syncPosition] using z
        exact .inr ⟨rfl, round 2 (by omega) loop (by omega) (by
          simp only [Softmax.publicationPhase]; omega)⟩
    · cases u
      have z := epilogue_ordinal hp hX hk hs nu
      have lim := reached_limit hp hX hg hk hs
      change BarSitePc d.site.pc at bar
      simp only [DataBarAt, publication, dataPublication, softPublication, ← lim]
      obtain ⟨site, v⟩ := d
      have fc : Softmax.fixedCount ⟨.epilogue, ent.limit, {}⟩ = Lib.loopEnd ent.limit := by
        simp [Softmax.fixedCount, Softmax.syncPosition, Lib.loopEnd]
      rw [fc] at z
      have e := Lib.dataBar_epilogue (Iface.preloadCount Q L (g/L.block)) ent.limit
      rcases epi_bar _ bar with h | h | h <;> subst h <;> refine .inl ?_
      · have hT : n (.bar 0) + Epilogue.publicationPhase .join - n (.atPc 2326) =
            3+5*Iface.preloadCount Q L (g/L.block)+Lib.loopEnd ent.limit := by
          simp [Epilogue.publicationPhase, Epilogue.Site.pc, Lib.afterFinal] at z ⊢
          omega
        rw [hT]
        exact e.1.symm
      · have hT : n (.bar 0) + Epilogue.publicationPhase .sync1 - n (.atPc 2326) =
            3+5*Iface.preloadCount Q L (g/L.block)+Lib.loopEnd ent.limit+1 := by
          simp [Epilogue.publicationPhase, Epilogue.Site.pc, Lib.afterFinal] at z ⊢
          omega
        rw [hT]
        exact e.2.1.symm
      · have hT : n (.bar 0) + Epilogue.publicationPhase .sync0 - n (.atPc 2326) =
            3+5*Iface.preloadCount Q L (g/L.block)+Lib.loopEnd ent.limit+2 := by
          simp [Epilogue.publicationPhase, Epilogue.Site.pc, Lib.afterFinal] at z ⊢
          omega
        rw [hT]
        exact e.2.2.symm

/-- The state before a fault-free event, with the guarded table facts. -/
theorem event_table {k e} (hf : Follow Q L X) (hX : Consistent L kernel Assumptions.all m X)
    (hp : Pre Q L m) (he : X.get (g,k) = some e) (clean : ∀ f, e.kind ≠ .ub f) :
    ∃ d, V5.Frame.stateAt (thread Q L) X g k = some (some d) ∧ guardedTable Q L g d := by
  have hg := V5.Frame.lt_of_get hX he
  exact Frame5.good_stateU (J := guardedTable Q L) (fun g hg => thread_sound hp hg) hX he
    (fun _ f eq => clean f (congrArg Event.kind eq)) (hf g hg k)

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.Export.TcCount -/

section

public section

/-! # The `tcgen05` data events before a collective event, in closed form

Every collective `tcgen05` event is a data lane's (a thread of the first four warps). The numbers
of earlier events at the positions of `Lib.dataPcs` before such an event at `pc` are `Lib.tcVec`
of the round `i` and the visits `R` of the optional rendezvous. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.Tmem.Pair

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g j : Nat}

theorem no_ub {pc : Nat} {k : Kind} (tc : isTcColl ⟨pc,k⟩ = true) :
    ∀ f, (⟨pc,k⟩ : Event).kind ≠ .ub f := by
  intro f h
  change k = .ub f at h
  subst h
  simp [isTcColl] at tc

theorem soft_vec (s : Softmax.Site) (i R : Nat) (h : s.pc ∈ Lib.loopTcPcs) :
    Lib.dataPcs.map (Softmax.softCount s i R) = Lib.tcVec s.pc i R 0 := by
  simp only [Lib.loopTcPcs,List.mem_cons,List.not_mem_nil,or_false] at h
  cases s <;> first
    | (simp only [Softmax.Site.pc] at h; omega)
    | (simp (config := {decide := true}) [Lib.dataPcs,Softmax.softCount,Lib.tcVec,
        Softmax.afterLdS,Softmax.afterWaitLd,Softmax.afterTmemSt,
        Softmax.afterTmemWait])

theorem epi_vec (skip : Bool) (s : Epilogue.Site) (l R : Nat)
    (live : s = .waitLd → skip = false) (h : s.pc = 2607 ∨ s.pc = 2608 ∨ s.pc = 2851) :
    Lib.dataPcs.map (fun P => Softmax.softCount .epilogue l R P + Epilogue.epiCount skip s P) =
      Lib.tcVec s.pc l R (if skip then 0 else 1) := by
  cases s <;> first
    | (exfalso; simp only [Epilogue.Site.pc,Epilogue.storePc] at h; omega)
    | (simp (config := {decide := true}) [Lib.dataPcs,Softmax.softCount,Lib.tcVec,
        Epilogue.epiCount,Epilogue.afterLoad,Epilogue.afterWaitLd,
        Softmax.afterLdS,Softmax.afterWaitLd,Softmax.afterTmemSt,Softmax.afterTmemWait]
       try (cases skip <;> simp_all))

/-- The state before a collective `tcgen05` event and the event's position. -/
private theorem tc_state (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) {pc k} (he : X.get (g,j) = some ⟨pc,k⟩) (tc : isTcColl ⟨pc,k⟩ = true) :
    ∃ s, V5.Frame.stateAt (thread Q L) X g j = some (some s) ∧ pc = (thread Q L g).pc s ∧
      (thread Q L g).inv s ∧ TcInv s ∧ j ≤ (X.tr g).length ∧
      (isTmemOp ⟨pc,k⟩ = true ∨ pc ∈ Lib.dataPcs) := by
  have nu := no_ub tc
  have hg := lt_of_get hX he
  obtain ⟨s,hs,_⟩ := good_stateU (fun g h => thread_sound hp h) hX he
    (fun _ f h => nu f (congrArg Event.kind h)) (hf g hg j)
  have nub := noUbBefore_of_get hX he
  have hk := (List.getElem?_eq_some_iff.mp he).1.le
  refine ⟨s,hs,event_pcU (fun g hg => thread_sound hp hg) hX he hs nu,
    (reached_table hf hg nub hs).1,tc_inv hp hX hf hg hk hs nub,hk,?_⟩
  have res := Lib.tcColl_event hX he nu
  rw [tc] at res
  have := res.symm
  simpa only [Bool.or_eq_true,decide_eq_true_eq] using this

theorem startup_tc_pc (site : Startup.Site) : site.pc ∉ Lib.tcVecPcs := by
  simp only [Lib.tcVecPcs,Lib.dataPcs]
  cases site <;> first | decide | (rename_i r; cases r <;> decide)

/-- A paired Tensor Memory event is at one of the paired instructions' positions. -/
public theorem tmem_event_pc (hX : Consistent L kernel Assumptions.all m X) {i : EvId} {e : Event}
    (he : X.get i = some e) (res : isTmemOp e = true) : e.pc ∈ Lib.resPcs :=
  tmem_op_pc hX he res

/-- **A collective `tcgen05` event is a data lane's.** -/
public theorem tc_data_lane (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) {pc k} (he : X.get (g,j) = some ⟨pc,k⟩) (tc : isTcColl ⟨pc,k⟩ = true) :
    g%L.block < 128 := by
  obtain ⟨s,hs,hpc,hi,-,hk,ty⟩ := tc_state hp hX hf he tc
  rcases ty with res|dpc
  · obtain ⟨_,grp,dst,act,eq⟩ := tmemOp_resource res
    simp only [Event.mk.injEq] at eq
    obtain ⟨-,rfl⟩ := eq
    obtain ⟨_,ops⟩ := tmem_ops hp hX hf
    have := (ops (lt_of_get hX he) he).1
    omega
  · by_cases c : 574<pc ∧ pc<2331
    · have pl := state_role s
      rw [hpc] at c
      obtain ⟨w,e,d,n,rfl⟩ := pl.softmax c.1 c.2
      exact data_warp hp hX hk hs
    · have pl := state_role s
      simp only [Lib.dataPcs,List.mem_cons,List.not_mem_nil,or_false] at dpc
      obtain ⟨w,e,d,n,rfl⟩ := pl.epilogue (by omega) (by omega) hi
      exact data_warp hp hX hk hs

private theorem startup_site_ne (site : Startup.Site) : site.pc ≠ 2851 ∧ site.pc ≠ 2854 := by
  cases site <;> first
    | (constructor <;> decide)
    | (rename_i r; cases r <;> (constructor <;> decide))

/-- Where a collective `tcgen05` event is: a startup state, a Softmax state at one of the loop's
eight positions, or an epilogue state at the load, its wait or the deallocation. -/
theorem tc_where (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) {pc k} (he : X.get (g,j) = some ⟨pc,k⟩) (tc : isTcColl ⟨pc,k⟩ = true) :
    ∃ s : (thread Q L g).D, V5.Frame.stateAt (thread Q L) X g j = some (some s) ∧ TcInv s ∧
      (thread Q L g).inv s ∧ j ≤ (X.tr g).length ∧ NoUbBefore X g j ∧
      ((∃ st n, s = (.inl st,n) ∧ pc = st.site.pc ∧ (pc = 11 ∨ pc = 15)) ∨
       (∃ w ent d n, s = softState w ent d n ∧ pc = d.site.pc ∧ pc ∈ Lib.loopTcPcs) ∨
       (∃ w ent d n, s = epiState w ent d n ∧ pc = d.site.pc ∧
         (pc = 2607 ∨ pc = 2608 ∨ pc = 2851))) := by
  obtain ⟨⟨s,n⟩,hs,hpc,hi,inv,hk,ty⟩ := tc_state hp hX hf he tc
  have hu := no_ub tc
  refine ⟨_,hs,inv,hi,hk,noUbBefore_of_get hX he,?_⟩
  rcases s with st|⟨r,d⟩
  · refine .inl ⟨st,n,rfl,hpc,?_⟩
    change pc = st.site.pc at hpc
    rcases ty with res|dpc
    · have := tmem_op_pc hX he res
      change pc ∈ Lib.resPcs at this
      simp only [Lib.resPcs,List.mem_cons,List.not_mem_nil,or_false] at this
      have bound := startup_site_ne st.site
      omega
    · exact (startup_data_pc st.site (List.mem_cons_of_mem _ dpc) hpc.symm).elim
  rcases r with r|r
  swap
  · exfalso
    change pc = Startup.Entry.pc r at hpc
    rcases ty with res|dpc
    · have := tmem_op_pc hX he res
      change pc ∈ Lib.resPcs at this
      simp only [Lib.resPcs,List.mem_cons,List.not_mem_nil,or_false] at this
      cases r <;> simp only [Startup.Entry.pc] at hpc <;> omega
    · simp only [Lib.dataPcs,List.mem_cons,List.not_mem_nil,or_false] at dpc
      cases r <;> simp only [Startup.Entry.pc] at hpc <;> omega
  cases r with
  | dispatch w x =>
    exfalso
    rcases ty with res|dpc
    · have := worker_no_resource hp hX hf he hu hs
      rw [res] at this
      cases this
    · exact worker_data_pc hi (List.mem_cons_of_mem _ dpc) hpc.symm
  | prologue w =>
    have rsc := data_resource hp hX he hu hs
    rcases d with d|⟨ent,d|⟨_,d⟩⟩
    · exfalso
      change pc = d.site.pc at hpc
      have range := d.site.pc_range
      rcases ty with res|dpc
      · rw [res] at rsc
        have := of_decide_eq_true rsc.symm
        change d.site.pc = 2851 at this
        omega
      · simp only [Lib.dataPcs,List.mem_cons,List.not_mem_nil,or_false] at dpc
        omega
    · change pc = d.site.pc at hpc
      have range := d.site.pc_range
      refine .inr (.inl ⟨w,ent,d,n,rfl,hpc,?_⟩)
      rcases ty with res|dpc
      · rw [res] at rsc
        have := of_decide_eq_true rsc.symm
        change d.site.pc = 2851 at this
        exfalso
        rcases range with r|r
        · omega
        · rw [r] at this; change 2565 = 2851 at this; omega
      · simp only [Lib.dataPcs,Lib.loopTcPcs,List.mem_cons,List.not_mem_nil,or_false] at dpc ⊢
        rcases range with r|r
        · omega
        · rw [r] at hpc; change pc = 2565 at hpc; omega
    · change pc = d.site.pc at hpc
      have range := d.site.pc_range
      refine .inr (.inr ⟨w,ent,d,n,rfl,hpc,?_⟩)
      rcases ty with res|dpc
      · rw [res] at rsc
        have := of_decide_eq_true rsc.symm
        change d.site.pc = 2851 at this
        omega
      · simp only [Lib.dataPcs,List.mem_cons,List.not_mem_nil,or_false] at dpc
        omega

/-- **A collective `tcgen05` event is at one of the data lane's positions** (the startup's two
resource instructions, the Softmax loop's eight, the epilogue's load, wait and deallocation). -/
public theorem tc_pc_where (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) {pc k} (he : X.get (g,j) = some ⟨pc,k⟩) (tc : isTcColl ⟨pc,k⟩ = true) :
    pc = 11 ∨ pc = 15 ∨ pc ∈ Lib.loopTcPcs ∨ pc = 2607 ∨ pc = 2608 ∨ pc = 2851 := by
  obtain ⟨s,hs,inv,hi,hk,nub,wh⟩ := tc_where hp hX hf he tc
  rcases wh with ⟨st,n',eq,hpc,res⟩|⟨w,ent,d,n',eq,hpc,loop⟩|⟨w,ent,d,n',eq,hpc,where_⟩
  · exact res.elim .inl (fun h => .inr (.inl h))
  · exact .inr (.inr (.inl loop))
  · rcases where_ with h|h|h
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr h))))

private theorem epi_site_pc (s : Epilogue.Site) (h : s.pc = 2607 ∨ s.pc = 2608 ∨ s.pc = 2851) :
    (s.pc = 2607 → s = .load) ∧ (s.pc = 2608 → s = .waitLd) ∧ (s.pc = 2851 → s = .dealloc) := by
  cases s <;> first
    | (simp only [Epilogue.Site.pc,Epilogue.storePc] at h ⊢; omega)
    | (refine ⟨?_,?_,?_⟩ <;> intro h2 <;> first | rfl | (exfalso; revert h2; decide))

private theorem soft_site_pc (s : Softmax.Site) (h : s.pc ∈ Lib.loopTcPcs) :
    (s.pc = 2260 ∨ s.pc = 2261 ∨ s.pc = 2328 ∨ s.pc = 2329 → Softmax.needsPrevious s = true) ∧
    (s.pc = 2328 ∨ s.pc = 2329 → Softmax.visited s = true) ∧
    (s ≠ .epilogue ∧ s ≠ .setMaxReg ∧ s ≠ .bar0 ∧ ∀ j, s ≠ .pre j) ∧
    (s.pc = 2260 → s = .ldO) ∧ (s.pc = 1009 → s = .tmemSt) := by
  simp only [Lib.loopTcPcs,List.mem_cons,List.not_mem_nil,or_false] at h
  cases s <;> first
    | (simp only [Softmax.Site.pc] at h; omega)
    | (refine ⟨?_,?_,⟨?_,?_,?_,?_⟩,?_,?_⟩ <;>
        simp [Softmax.needsPrevious,Softmax.visited,Softmax.Site.pc])

/-- **The earlier data events before a collective `tcgen05` event** are counted by the position of
the event, the round `i` (the launch's loop count in the epilogue) and the visits `R` of the
optional rendezvous, which are the earlier events at pc 2326; `e'` is the number of the
epilogue's loads at the deallocation, which the launch's loop count fixes. -/
public theorem tc_counts (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) {pc k} (he : X.get (g,j) = some ⟨pc,k⟩) (tc : isTcColl ⟨pc,k⟩ = true) :
    ∃ i R e', Lib.dataPcs.map (fun P => ((X.tr g).take j).countP (fun x => x.pc == P)) =
      Lib.tcVec pc i R e' ∧ ((X.tr g).take j).countP (fun x => x.pc == 2326) = R ∧
      (pc = 11 ∨ pc = 15 ∨ pc ∈ Lib.tcVecPcs) ∧
      (pc ∈ Lib.loopTcPcs → i < Lib.blocksOf Q L (g/L.block)) ∧
      ((pc = 2260 ∨ pc = 2261 ∨ pc = 2328 ∨ pc = 2329) → 1 ≤ i) ∧
      ((pc = 2328 ∨ pc = 2329) → 1 ≤ R) ∧
      ((pc = 2607 ∨ pc = 2608 ∨ pc = 2851) → i = Lib.blocksOf Q L (g/L.block)) ∧
      ((pc = 2607 ∨ pc = 2608) → Lib.blocksOf Q L (g/L.block) ≠ 0) ∧
      (pc = 2851 → e' = if Lib.blocksOf Q L (g/L.block) = 0 then 0 else 1) ∧
      ((pc = 2260 ∨ pc = 1009) → ((X.tr g).take j).countP (Execution.isBarId 0) + 2 =
        3 + 5 * Iface.preloadCount Q L (g/L.block) + 4 * i + (if pc = 2260 then 2 else 3) + R) := by
  obtain ⟨⟨s,n⟩,hs,inv,hi,hk,nub,wh⟩ := tc_where hp hX hf he tc
  have hg := lt_of_get hX he
  have cnt (P : Nat) : ((X.tr g).take j).countP (fun x => x.pc == P) = n (.atPc P) :=
    (fcount hs (.atPc P)).symm
  rcases wh with ⟨st,n',eq,hpc,res⟩|⟨w,ent,d,n',eq,hpc,loop⟩|⟨w,ent,d,n',eq,hpc,where_⟩
  · cases eq
    change Zero n at inv
    refine ⟨0,0,0,?_,(cnt 2326).trans (inv 2326 (by simp [watchPcs])),by omega,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [Lib.tcVec_off (hpc ▸ startup_tc_pc st.site)]
      rw [List.map_congr_left (g := fun _ => 0) (fun P hP => by
        rw [cnt P]; exact inv P (List.mem_cons_of_mem _ hP))]
      simp [Lib.dataPcs]
    all_goals intro h
    all_goals first
      | omega
      | (simp only [Lib.loopTcPcs,List.mem_cons,List.not_mem_nil,or_false] at h; omega)
  · cases eq
    obtain ⟨cntInv,vis⟩ := inv
    have lim := reached_loop hp hX hg hk hs
    have prev := shfl_previous hp hX hk hs nub
    obtain ⟨sp,sv,⟨s1,s2,s3,s4⟩,sl,st⟩ := soft_site_pc d.site (hpc ▸ loop)
    have loop' := loop
    simp only [Lib.loopTcPcs,List.mem_cons,List.not_mem_nil,or_false] at loop'
    refine ⟨d.i,n (.atPc 2326),0,?_,cnt 2326,.inr (.inr ?_),fun _ => ?_,fun h => ?_,fun h => ?_,
      fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
    · rw [List.map_congr_left (g := Softmax.softCount d.site d.i (n (.atPc 2326)))
        (fun P hP => by rw [cnt P]; exact cntInv P hP),hpc]
      exact soft_vec d.site _ _ (hpc ▸ loop)
    · refine List.mem_append_left _ ?_
      simp only [Lib.loopTcPcs,Lib.dataPcs,List.mem_cons,List.not_mem_nil,or_false] at loop ⊢
      omega
    · rw [← lim.1]
      exact hi.1.loop s1 s2 s3 s4
    · exact prev (sp (hpc ▸ h))
    · exact vis (sv (hpc ▸ h))
    · omega
    · omega
    · omega
    · have ord := data_ordinal hp hX hk hs nub
      have c0 : n (.bar 0) = ((X.tr g).take j).countP (Execution.isBarId 0) := by
        have := fcount hs (.bar 0)
        rw [cls_bar0] at this
        exact this
      rcases h with h|h
      · simp only [sl (hpc ▸ h),Softmax.fixedCount,Softmax.syncPosition] at ord
        simp only [h,↓reduceIte]
        omega
      · simp only [st (hpc ▸ h),Softmax.fixedCount,Softmax.syncPosition] at ord
        simp only [h,show (1009:Nat)≠2260 by decide,↓reduceIte]
        omega
  · cases eq
    obtain ⟨cntInv,live⟩ := inv
    have lim := reached_loop hp hX hg hk hs
    have w := where_
    refine ⟨ent.limit,n (.atPc 2326),if (epiEntry ent (g%L.block)).skip then 0 else 1,?_,cnt 2326,
      .inr (.inr ?_),fun h => ?_,fun h => ?_,fun h => ?_,fun _ => lim.1,fun h => ?_,fun h => ?_,
      fun h => ?_⟩
    · rw [List.map_congr_left (g := fun P => Softmax.softCount .epilogue ent.limit
        (n (.atPc 2326)) P+Epilogue.epiCount (epiEntry ent (g%L.block)).skip d.site P)
        (fun P hP => by rw [cnt P]; exact cntInv P hP),hpc]
      exact epi_vec _ d.site _ _ (fun h => live (.inr (.inr h))) (hpc ▸ where_)
    · simp only [Lib.tcVecPcs,Lib.dataPcs,List.mem_append,List.mem_cons,List.not_mem_nil,
        or_false]
      omega
    all_goals try first
      | (simp only [Lib.loopTcPcs,List.mem_cons,List.not_mem_nil,or_false] at h; omega)
      | omega
    · have site := epi_site_pc d.site (hpc ▸ (by omega : pc = 2607 ∨ pc = 2608 ∨ pc = 2851))
      have off : (epiEntry ent (g%L.block)).skip = false := by
        rcases h with h|h
        · exact live (.inr (.inl (site.1 (hpc ▸ h))))
        · exact live (.inr (.inr (site.2.1 (hpc ▸ h))))
      have z : decide (ent.limit = 0) = false := lim.2.symm.trans off
      rw [← lim.1]
      simpa using z
    · have sk : (epiEntry ent (g%L.block)).skip = decide (ent.limit = 0) := lim.2
      rw [sk,← lim.1]
      by_cases z : ent.limit = 0 <;> simp [z]

private theorem tmem_off (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hg : g<L.threads) (w0 : g%L.block/32 ≠ 0) :
    tmemOps ((X.tr g).take j) = 0 := by
  obtain ⟨_,ops⟩ := tmem_ops hp hX hf
  apply List.countP_eq_zero.mpr
  intro ev mem
  obtain ⟨n,hn⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_take mem)
  intro r
  obtain ⟨_,grp,dst,act,rfl⟩ := tmemOp_resource r
  exact w0 (ops hg (show X.get (g,n) = _ from hn)).1

/-- **The paired Tensor Memory operations before a collective `tcgen05` event**: the allocation and
the relinquishment are warp zero's first two events, and warp zero has made both before every
other collective event. -/
public theorem tc_tmem (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) {pc k} (he : X.get (g,j) = some ⟨pc,k⟩) (tc : isTcColl ⟨pc,k⟩ = true) :
    ((pc = 11 ∨ pc = 15 ∨ pc = 2851) → g%L.block/32 = 0) ∧
    (pc = 11 → tmemOps ((X.tr g).take j) = 0) ∧ (pc = 15 → tmemOps ((X.tr g).take j) = 1) ∧
    (pc ≠ 11 → pc ≠ 15 → tmemOps ((X.tr g).take j) = if g%L.block/32 = 0 then 2 else 0) := by
  obtain ⟨s,hs,-,-,hk,nub,wh⟩ := tc_where hp hX hf he tc
  have hg := lt_of_get hX he
  have hu := no_ub tc
  obtain ⟨_,ops⟩ := tmem_ops hp hX hf
  have win : (pc = 11 ∨ pc = 15 ∨ pc = 2851) → g%L.block/32 = 0 := by
    intro h
    obtain ⟨-,-,-,-,-,-,ty⟩ := tc_state hp hX hf he tc
    rcases ty with res|dpc
    · obtain ⟨_,grp,dst,act,eq⟩ := tmemOp_resource res
      simp only [Event.mk.injEq] at eq
      obtain ⟨-,rfl⟩ := eq
      exact (ops hg he).1
    · simp only [Lib.dataPcs,List.mem_cons,List.not_mem_nil,or_false] at dpc
      omega
  by_cases w0 : g%L.block/32 = 0
  swap
  · have z : tmemOps ((X.tr g).take j) = 0 := tmem_off hp hX hf hg w0
    exact ⟨win,fun h => (w0 (win (.inl h))).elim,fun h => (w0 (win (.inr (.inl h)))).elim,
      fun _ _ => by simp [w0,z]⟩
  have low : g%L.block<32 := by omega
  rw [resource_prefix hp hX hf hg low hk nub hs]
  rcases wh with ⟨st,n,rfl,hpc,res⟩|⟨w,ent,d,n,rfl,hpc,loop⟩|⟨w,ent,d,n,rfl,hpc,wh2⟩
  · have ev := start_ev hp hX he hs hu
    obtain ⟨site,t,x,w'⟩ := st
    refine ⟨win,?_,?_,?_⟩
    all_goals intro h1
    all_goals try intro h2
    all_goals cases site
    all_goals first
      | (obtain ⟨col,-,eq⟩ := ev
         simp only [Event.mk.injEq] at eq
         obtain ⟨-,rfl⟩ := eq
         simp [isTcColl] at tc)
      | (exfalso; simp [Startup.Site.pc] at hpc; rename_i r; cases r <;>
          simp [Startup.Entry.pc] at hpc <;> omega)
      | simp_all [Startup.Ev,Startup.resourceCount,Startup.Site.pc,resourcePhase,
          Nat.not_le_of_lt low]
  · simp only [Lib.loopTcPcs,List.mem_cons,List.not_mem_nil,or_false] at loop
    refine ⟨win,fun h1 => ?_,fun h1 => ?_,fun _ _ => ?_⟩
    · omega
    · omega
    · simp [w0,resourcePhase,dataEnd,softEnd]
  · refine ⟨win,fun h1 => ?_,fun h1 => ?_,fun _ _ => ?_⟩
    · omega
    · omega
    · have : ¬ d.site.pc = 2855 := by omega
      simp [w0,resourcePhase,dataEnd,softEnd,this]

private theorem exit_vec (skip : Bool) (l R : Nat) :
    Lib.dataPcs.map (fun P => Softmax.softCount .epilogue l R P +
      Epilogue.epiCount skip .exit P) = Lib.tcVec 2851 l R (if skip then 0 else 1) := by
  cases skip <;> simp (config := {decide := true}) [Lib.dataPcs,Softmax.softCount,Lib.tcVec,
    Epilogue.epiCount,Epilogue.afterLoad,Epilogue.afterWaitLd,Softmax.afterLdS,
    Softmax.afterWaitLd,Softmax.afterTmemSt,Softmax.afterTmemWait]

/-- **A data lane's exit has made every data event of the loop and the epilogue**, and warp zero
has made its three paired Tensor Memory operations. -/
public theorem exit_counts (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) {pc} (he : X.get (g,j) = some ⟨pc,.exit⟩) (lg : g%L.block < 128) :
    ∃ R e', Lib.dataPcs.map (fun P => ((X.tr g).take j).countP (fun x => x.pc == P)) =
      Lib.tcVec 2851 (Lib.blocksOf Q L (g/L.block)) R e' ∧
      e' = (if Lib.blocksOf Q L (g/L.block) = 0 then 0 else 1) ∧
      tmemOps ((X.tr g).take j) = if g%L.block/32 = 0 then 3 else 0 := by
  have hg := lt_of_get hX he
  obtain ⟨s,hs,_⟩ := good_stateU (fun g h => thread_sound hp h) hX he
    (fun _ _ h => by cases h) (hf g hg j)
  have nub := noUbBefore_of_get hX he
  have hk := (List.getElem?_eq_some_iff.mp he).1.le
  have inv := tc_inv hp hX hf hg hk hs nub
  have hpc := event_pcU (fun g h => thread_sound hp h) hX he hs (by simp)
  obtain ⟨_,_,_,_,_,hc,fire⟩ := fired_siteU (fun g h => thread_sound hp h) hX he hs (by simp)
  have ret' := Lib.ret_pc' hc fire rfl
  simp only [Lib.retPcs,List.mem_singleton] at ret'
  have ret : pc = 2855 := hpc.trans ret'
  have cnt (P : Nat) : ((X.tr g).take j).countP (fun x => x.pc == P) = s.2 (.atPc P) :=
    (fcount hs (.atPc P)).symm
  obtain ⟨d,n⟩ := s
  rcases d with d|⟨r,d⟩
  · exfalso
    change pc = d.site.pc at hpc
    have h2 : d.site.pc ≠ 2855 := by
      generalize d.site=site
      cases site <;> first | decide | (rename_i r; cases r <;> decide)
    omega
  rcases r with r|r
  swap
  · exfalso
    change pc = Startup.Entry.pc r at hpc
    cases r <;> simp only [Startup.Entry.pc] at hpc <;> omega
  cases r with
  | dispatch w x =>
    exact absurd (worker_warp hp hX hk hs).1 (Nat.not_le.mpr lg)
  | prologue w =>
    rcases d with d|⟨ent,d|⟨_,d⟩⟩
    · exfalso
      change pc = d.site.pc at hpc
      have := d.site.pc_range
      omega
    · exfalso
      change pc = d.site.pc at hpc
      rcases d.site.pc_range with r|r
      · omega
      · rw [r] at hpc; change pc = 2565 at hpc; omega
    · change pc = d.site.pc at hpc
      have site : d.site = .exit := by
        have h : d.site.pc = 2855 := by omega
        generalize d.site = s at h ⊢
        cases s <;> first
          | rfl
          | (exfalso; simp only [Epilogue.Site.pc,Epilogue.storePc] at h; omega)
      obtain ⟨cntInv,-⟩ := inv
      have lim := reached_loop hp hX hg hk hs
      refine ⟨n (.atPc 2326),if (epiEntry ent (g%L.block)).skip then 0 else 1,?_,?_,?_⟩
      · rw [List.map_congr_left (g := fun P => Softmax.softCount .epilogue ent.limit
          (n (.atPc 2326)) P+Epilogue.epiCount (epiEntry ent (g%L.block)).skip .exit P)
          (fun P hP => by
            rw [cnt P]; simpa [site, epiEntry5_eq_legacy] using cntInv P hP),exit_vec,lim.1]
      · have sk : (epiEntry ent (g%L.block)).skip = decide (ent.limit = 0) := lim.2
        rw [sk,lim.1]
        by_cases z : Lib.blocksOf Q L (g/L.block) = 0 <;> simp [z]
      · by_cases w0 : g%L.block/32 = 0
        · simp only [w0,↓reduceIte]
          exact exit_ops hp hX hf hg w0 he
        · simp only [w0,↓reduceIte]
          exact tmem_off hp hX hf hg w0

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end

/-! ## Common.Export.BaseStored -/

section

public section

/-! # The allocation's store exists once a thread is past the first barrier 0

The CTA's lane 0 of warp 0 allocates as its first event; its second event is the store of the
result word, which is not an undefined behaviour: the thread's first barrier-0 event follows the
allocation, so the store is not the thread's last event. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX.V5.Core (b32)
open PTX PTX.Proof

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The allocation's store writes the word zero at the CTA's shared base.** -/
public theorem base_value {g k a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k) = some ⟨11,.wr a bs⟩) :
    a.loc = ⟨.shared,g/L.block,L.sharedBase⟩ ∧ a.size = 4 ∧ bs = (b32 0).toBytes := by
  obtain ⟨-,-,zero⟩ := base_store hp hX he
  have c1 : c0 X g k ≤ 1 := by
    have := c0_mono (X := X) (g := g) (Nat.le_add_right k 1)
    unfold c0 at this ⊢
    omega
  obtain ⟨-,-,rfl,rfl⟩ := early_write hp hX he c1
  exact ⟨rfl,rfl,rfl⟩

/-- **The allocation's store of the base word is the second event of the CTA's thread 0.** -/
public theorem base_stored {h f : Nat} {ev : Event} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (h,f) = some ev) (late : 1 ≤ ((X.tr h).take f).countP (Execution.isBarId 0)) :
    ∃ a bs, X.get ((h/L.block)*L.block + 0*32, 1) = some ⟨11,.wr a bs⟩ := by
  obtain ⟨j,pc,grp,dst,n,hget,hlen,-,hc1,i,e',hji,hie,hnu⟩ := alloc_before hp hX hf he late
  set z := (h/L.block)*L.block + 0*32 with hz
  have hb : L.block = 256 := hp.block
  obtain ⟨s0,n0,hσ0,hs0,-,hE0⟩ := early_at (Q := Q) hp hX hget (by simp)
    (le_trans (c0_mono (Nat.le_succ j)) hc1)
  have hsite : s0.site = .alloc := by
    obtain ⟨site,tm,xx,bw⟩ := s0
    simp only at hs0 ⊢
    rcases hs0 with rfl|rfl|rfl|rfl|rfl <;> simp only [Startup.Ev] at hE0
    · rfl
    all_goals first | (obtain ⟨_,_,h,_⟩ := hE0; cases h) | (obtain ⟨_,_,h⟩ := hE0; cases h) |
      cases hE0
  obtain ⟨rfl,-⟩ := alloc_at (by omega) hsite hσ0
  obtain ⟨e1,he1⟩ : ∃ e1, X.get (z,1) = some e1 :=
    ⟨_,List.getElem?_eq_getElem (show 1 < (X.tr z).length by omega)⟩
  have nu1 : ∀ f, e1.kind ≠ .ub f := by
    intro f hk
    obtain ⟨pc1,k1⟩ := e1
    simp only at hk
    subst hk
    have := V5Facts.ub_last hX he1 hie
    obtain rfl : i = 1 := by omega
    rw [he1] at hie
    cases hie
    exact hnu f rfl
  obtain ⟨s1,n1,hσ1,-,-,hE1⟩ := early_at (Q := Q) hp hX he1 nu1 hc1
  obtain ⟨s0',n0',e0,h0',-,hsu⟩ := prev_start (k := 0) (by omega) hσ1
  obtain ⟨rfl,rfl⟩ : s0' = s0 ∧ n0' = n0 := by
    have := Option.some.inj (Option.some.inj (hσ0.symm.trans h0'))
    simpa using this.symm
  have lane : PTX.laneOf L z = 0 := by
    simp only [PTX.laneOf, hz, hb]
    omega
  simp only [Startup.succ, hsite, lane, ↓reduceIte, Option.some.injEq] at hsu
  subst hsu
  simp only [Startup.Ev] at hE1
  obtain ⟨col,-,hE1⟩ := hE1
  rw [hE1] at he1
  exact ⟨_,_,he1⟩

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end

-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Lemmas.V5.Progress.Bar
public import Kernels.InklingRelDecode.Proof.Common.Staged.DataStart
public import Kernels.InklingRelDecode.Proof.Common.Staged.ReferenceInduction
public import Kernels.InklingRelDecode.Proof.Common.WorkerReads

/-! ## Common.WorkerLedger -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

/-- The instruction and its ordinary event, available in local count-preservation proofs. -/
@[expose] def SourceAt (L : Launch) (g pc : Nat) (e : Event) : Prop :=
  ∃ (t : TState) (ins : Instr) (o : Option TState), kernel.code[pc]? = some ins ∧
    Fires pc (eventTmpl Assumptions.all L g t ins.op) e o ∧ ∀ f, e.kind ≠ .ub f

private def sourceTable (Q : Params) (L : Launch) : RoleTable (thread Q L) where
  J := guardedTable Q L
  Ev g d e := SourceAt L g ((thread Q L g).pc d) e

private theorem sourceShape {Q L} : (sourceTable Q L).ShapeOkU (fun g => g < L.threads) :=
  ⟨fun _ _ _ t ins _ o _ _ _ hc fire hu => ⟨t,ins,o,hc,fire,hu⟩⟩

/-- A ledger rooted before startup. Its dispatch predicate sees the counts left by
the startup shuffle and the preceding calls, including on returns to dispatch. -/
structure WorkerLedger (Q : Params) (L : Launch) where
  startup : Nat → Startup.D → (Cls → Nat) → Prop
  worker : ∀ g w x, (workerCode5 Q L g w x).D → (Cls → Nat) → Prop
  init : ∀ g, startup g (Startup.init L g) (fun _ => 0)
  first : ∀ g d n e d', startup g d n → SourceAt L g d.site.pc e →
    Startup.succ L g d e = some (some d') → startup g d' (V5.SiteMachine.bump cls n e)
  entry : ∀ g d n, startup g d n → d.site = .enter .worker →
    worker g d.w d.x (workerCode5 Q L g d.w d.x).init n
  step : ∀ g w x d n e d', worker g w x d n → workerInv Q L g w x d n →
    SourceAt L g ((workerCode5 Q L g w x).pc d) e →
    (workerCode5 Q L g w x).next d e = some (some d') →
      workerInv Q L g w x d' (V5.SiteMachine.bump cls n e) →
    worker g w x d' (V5.SiteMachine.bump cls n e)

@[expose] def WorkerLedger.holds {Q L g} (H : WorkerLedger Q L) :
    (thread Q L g).D → Prop
  | (.inl s,n) => H.startup g s n
  | (.inr ⟨.inl (.dispatch w x),d⟩,n) => H.worker g w x d n
  | _ => True

private theorem WorkerLedger.enter {Q L g} (H : WorkerLedger Q L) {d n}
    (h : H.startup g d n) : H.holds (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred
      (fragV Q L g) (T5.gatedExit Startup.enterOf (sel L g))
      d,n) := by
  obtain ⟨site,tm,x,w⟩ := d
  cases site <;> try exact h
  rename_i r
  cases r with
  | dp => trivial
  | worker => exact H.entry g _ _ h rfl

theorem WorkerLedger.at_holds {Q L m X g} (H : WorkerLedger Q L) (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hg : g < L.threads)
    {σ k} (nu : NoUbBefore X g k) (hs : V5.Frame.stateAt (thread Q L) X g k = some (some σ)) :
    H.holds σ := by
  apply RoleTable.stateInvU (T := sourceTable Q L) (fun g hg => thread_sound hp hg) hX
    sourceShape (show (sourceTable Q L).Followed X _ from hf) (P := fun i s =>
      s.2 .ub=0 → @WorkerLedger.holds Q L i H s) hg _ _ k _ nu hs (prefix_ub_zero hs nu)
  · exact fun _ => H.enter (H.init g)
  · rintro ⟨s,n⟩ e ⟨s',n'⟩ hj _ src ih hn hj' zero
    obtain ⟨next,count⟩ := thread_counted_next hn
    change n' = V5.SiteMachine.bump cls n e at count
    subst n'
    have before := zero_before_bump zero
    have prev := ih before
    rcases s with d | ⟨r,d⟩
    · obtain ⟨d', hv, rfl⟩ := thread_start_next next
      exact H.enter (H.first g _ _ _ _ prev src hv)
    · obtain ⟨d', fired, rfl⟩ := thread_role_next next
      rcases r with r | r
      · cases r with
        | dispatch w x => exact H.step g _ _ _ _ _ _ prev (hj before).2 src fired (hj' zero).2
        | prologue => trivial
      · cases r <;> cases fired

theorem WorkerLedger.at_worker {Q L m X g} (H : WorkerLedger Q L) (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hg : g < L.threads)
    {w x d n k} (nu : NoUbBefore X g k)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some (.inr ⟨.inl (.dispatch w x),d⟩,n))) :
    H.worker g w x d n :=
  H.at_holds hp hX hf hg nu hs

theorem WorkerLedger.at_startup {Q L m X g} (H : WorkerLedger Q L) (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hg : g < L.threads)
    {d n k} (nu : NoUbBefore X g k)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some (.inl d,n))) : H.startup g d n :=
  H.at_holds hp hX hf hg nu hs

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.RequestPrefix -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.Proof
noncomputable section

/-- The number of register requests before a state. -/
@[expose] def requests {Q L g} : (thread Q L g).D → Nat
  | (.inr ⟨.inl (.dispatch _ _),s⟩,_) => workerRequests s
  | (.inr ⟨.inl (.prologue _),s⟩,_) => dataRequests s
  | _ => 0

/-- The states on which the count is exact: the dispatch loop never takes the retry path, and
no thread waits at the stub of an unselected role. -/
@[expose] def requestClean {Q L g} : (thread Q L g).D → Prop
  | (.inr ⟨.inl (.dispatch _ _),s⟩,_) => workerClean s
  | (.inr ⟨.inr _,_⟩,_) => False
  | _ => True

private theorem site_clear_RequestPrefix (s : Startup.Site) (h : ∀ r, s ≠ .enter r) :
    s.pc ∉ Lib.requestPcs := by
  cases s <;> first | decide | exact absurd rfl (h _)

private theorem startup_clear {L g} {s : Startup.D} {ev sn}
    (hn : Startup.succ L g s ev = some (some sn)) : s.site.pc ∉ Lib.requestPcs := by
  apply site_clear_RequestPrefix
  intro r h
  simp [Startup.succ, h] at hn

theorem enter_requests {Q L g} (s : Startup.D) (n : Cls → Nat) :
    requests (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s,n) = 0 := by
  obtain ⟨s,t,x,w⟩ := s
  cases s <;> first | rfl | (rename_i r; cases r <;> rfl)

theorem enter_requests5 {Q L g} (s : Startup.D) (n : Cls → Nat) :
    requests (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s, n) = 0 := by
  obtain ⟨s,t,x,w⟩ := s
  cases s <;> first | rfl | (rename_i r; cases r <;> rfl)

theorem request_step {Q L g} {s sn : (thread Q L g).D} {ev} (ok : requestClean s)
    (hn : (thread Q L g).next s ev = some (some sn)) :
    requests sn = requests s + if (thread Q L g).pc s ∈ Lib.requestPcs then 1 else 0 := by
  obtain ⟨s,n⟩ := s
  obtain ⟨sn,nn⟩ := sn
  obtain ⟨step,_⟩ := thread_counted_next hn
  rcases s with s | ⟨r,s⟩
  · obtain ⟨_,go,rfl⟩ := thread_start_next step
    rw [enter_requests]
    change 0 = 0 + if s.site.pc ∈ Lib.requestPcs then 1 else 0
    simp [startup_clear go]
  · obtain ⟨_,sub,rfl⟩ := thread_role_next step
    rcases r with r | r
    · cases r with
      | dispatch w x => exact worker_requests_next ok sub
      | prologue w => exact data_requests_next sub
    · cases sub

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.RequestCount -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.Proof
noncomputable section

private theorem read_good {i : Fin 4} {r : Nat} {d}
    (h : Dispatch.readTarget [(V5.Core.b32 (if r=0 then 16777730 else 50529027)).toBytes[i.val]?] =
      some d) : DispatchClean ⟨d,r⟩ := by
  have := Dispatch.role_target i (decide (r=0))
  simp only [decide_eq_true_eq] at this
  rw [this] at h
  by_cases r0 : r=0
  · simp only [r0,ite_true] at h
    cases h
    subst r0
    split <;> try split
    all_goals simp [DispatchClean]
  · simp only [r0,ite_false] at h
    cases h
    simp [DispatchClean]
    omega

private theorem dispatch_good {Q L m X g k w x s n ev sn} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (words : RoleBytes L X)
    (he : X.get (g,k)=some ev) (hs : V5.Frame.stateAt (thread Q L) X g k =
      some (some (.inr ⟨.inl (.dispatch w x),.inl s⟩,n)))
    (ok : DispatchClean s) (move : Dispatch.next L g s ev=some (some sn)) : DispatchClean sn := by
  obtain ⟨site,r⟩ := s
  cases site
  case read =>
    have ⟨low,_⟩ := worker_warp hp hX (List.getElem?_eq_some_iff.mp he).1.le hs
    change 128≤g%L.block at low
    have high : g%L.block<256 := by rw [hp.block]; omega
    simp only [Dispatch.next] at move
    split at move <;> try contradiction
    rename_i a bs kind
    have bytes := dispatch_bytes hp hX words he hs rfl kind
    let i : Fin 4 := ⟨g%L.block/32-4,by omega⟩
    rw [bytes] at move
    obtain ⟨dest,eq,h⟩ := Option.map_eq_some_iff.mp move
    cases h
    exact read_good (i := i) (r := r) eq
  all_goals simp only [Dispatch.next] at move
  all_goals repeat' split at move
  all_goals try contradiction
  all_goals cases move
  all_goals simp [DispatchClean] at ok ⊢
  all_goals omega

private theorem clean_start {Q L g} (s : Startup.D) (n : Cls → Nat) :
    requestClean (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s,n) := by
  obtain ⟨s,t,x,w⟩ := s
  cases s <;> first | trivial |
    (rename_i r; cases r <;> first | trivial | exact ⟨nofun,nofun,nofun,nofun⟩)

private theorem clean_back {Q L g w x i} (s : (workerFrag5 Q L g w x i).D)
    (ok : @workerClean Q L g w x (.inr ⟨i,s⟩)) :
    workerClean (Q := Q) (L := L) (g := g) (w := w) (x := x)
      (V5.SiteMachine.backEnter (dispatchHead5 Q L g w x) (workerFrag5 Q L g w x)
        workerEntry (workerBack5 Q L g w x) i s) := by
  cases i <;> obtain ⟨site,rest⟩ := s <;> cases site <;>
    first | exact ok | exact ⟨nofun,nofun,nofun,nofun⟩

private theorem clean_enter {Q L g w x} (d : Dispatch.D) (ok : DispatchClean d) :
    workerClean (Q := Q) (L := L) (g := g) (w := w) (x := x)
      (V5.SiteMachine.enter (dispatchHead5 Q L g w x) (workerFrag5 Q L g w x)
        workerEntry d) := by
  obtain ⟨s,r⟩ := d
  cases s <;> first | trivial | exact ok.2.2.1 (by simp)

theorem request_clean_step {Q L m X g k s sn ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (words : RoleBytes L X)
    (he : X.get (g,k)=some ev) (hs : V5.Frame.stateAt (thread Q L) X g k=some (some s))
    (ok : requestClean s) (hn : (thread Q L g).next s ev=some (some sn)) : requestClean sn := by
  obtain ⟨s,n⟩ := s
  obtain ⟨sn,nn⟩ := sn
  obtain ⟨move,_⟩ := thread_counted_next hn
  rcases s with s|⟨r,s⟩
  · obtain ⟨_,_,rfl⟩ := thread_start_next move
    exact clean_start ..
  · obtain ⟨_,step,rfl⟩ := thread_role_next move
    rcases r with (r|r)
    · cases r with
      | prologue => trivial
      | dispatch w x =>
        rcases s with s|⟨i,s⟩
        · change (Dispatch.next L g s ev).map _ = _ at step
          obtain ⟨_,mv,h⟩ := Option.map_eq_some_iff.mp step
          obtain ⟨sn,rfl,rfl⟩ := Option.map_eq_some_iff.mp h
          exact clean_enter _ (dispatch_good hp hX words he hs ok mv)
        · change ((workerFrag5 Q L g w x i).next s ev).map _ = _ at step
          obtain ⟨_,_,h⟩ := Option.map_eq_some_iff.mp step
          obtain ⟨sn,rfl,rfl⟩ := Option.map_eq_some_iff.mp h
          exact clean_back _ (by cases i <;> exact ok)
    · trivial

/-- **The count of register requests before an event is the state's.** -/
theorem request_prefix {Q L m X g k s} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (words : RoleBytes L X)
    (hk : k≤(X.tr g).length) (nu : NoUbBefore X g k)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some s)) :
    ((X.tr g).take k).countP SetMaxNReg.isRequest = requests s ∧ requestClean s := by
  induction k generalizing s with
  | zero =>
    rw [stateAt_zero] at hs
    cases hs
    exact ⟨by simpa using (enter_requests5 ..).symm,clean_start ..⟩
  | succ k ih =>
    have ev := List.getElem?_eq_getElem (l := X.tr g) (i := k) (by omega)
    have clear := nu k (Nat.lt_succ_self k) _ ev
    rw [stateAt_succ ev] at hs
    rcases prev : V5.Frame.stateAt (thread Q L) X g k with _|_|old <;> rw [prev] at hs <;>
      try solve | cases hs
    obtain ⟨count,ok⟩ := ih (by omega) (fun j hj => nu j (Nat.lt_succ_of_lt hj)) prev
    refine ⟨?_,request_clean_step hp hX words ev prev ok hs⟩
    obtain ⟨_,ins,_,_,_,hc,fire⟩ := fired_siteU (fun g hg => thread_sound hp hg) hX ev prev clear
    have hit := (Lib.request_fires hc fire).1
    rw [List.take_add_one,ev,List.countP_append,count,request_step ok hs]
    simp [hit]

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.WorkerBar -/

section

public section

/-! # The pc of a worker lane's rendezvous, by its ordinal

A worker thread runs the startup, then one or two dispatch rounds. Its rendezvous are
`Lib.workerBar`: the barrier-zero count of a worker state is two plus the final sync behind it,
and the barrier-one count is the publication phase, so their sum is the ordinal. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.Proof

noncomputable section

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

private def inv : (thread Q L g).D → Prop
  | (.inl s,n) => LaunchCounts n (Startup.barriers s.site)
  | (.inr ⟨.inl (.dispatch _ _),.inl s⟩,n) =>
    Dispatch.Allowed s ∧ n (.bar 0) = 2 + Dispatch.finalDone s
  | (.inr ⟨.inl (.dispatch _ _),.inr ⟨.loader r,_⟩⟩,n) => r = 0 ∧ n (.bar 0) = 2
  | (.inr ⟨.inl (.dispatch _ _),.inr ⟨.mma r,_⟩⟩,n) => r = 0 ∧ n (.bar 0) = 2
  | (.inr ⟨.inr _,_⟩,_) => False
  | _ => True

private theorem dispatch_zero (s : Dispatch.Site) :
    Lib.zeroSite s.pc = decide (s.pc = 2853) := by
  cases s <;> decide +kernel

private theorem loader_zero (s : Loader.Site) : Lib.zeroSite s.pc = false := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem mma_zero (s : Mma.Site) : Lib.zeroSite s.pc = false := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem bar_bump {k n ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (get : X.get (g,k)=some ev)
    (nu : ∀ f, ev.kind≠.ub f) :
    V5.SiteMachine.bump cls n ev (.bar 0)=n (.bar 0)+(Lib.zeroSite ev.pc).toNat := by
  have kind := Lib.zero_event hX hp.block get nu
  change n _+(if cls (.bar 0) ev then 1 else 0)=_
  rw [cls_bar0,kind]
  cases Lib.zeroSite ev.pc <;> rfl

private theorem start_inv (s : Startup.D) (n : Cls → Nat)
    (h : LaunchCounts n (Startup.barriers s.site)) :
    inv (Q := Q) (L := L) (g := g) (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred
      (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s,n) := by
  obtain ⟨s,t,x,w⟩ := s
  cases s <;> try exact h
  rename_i r
  cases r with
  | dp => trivial
  | worker => exact ⟨Dispatch.allowed_init,h.first⟩

private theorem step_inv {k s sn ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (words : RoleBytes L X)
    (he : X.get (g,k)=some ev) (hs : V5.Frame.stateAt (thread Q L) X g k=some (some s))
    (clean : ∀ f, ev.kind≠.ub f) (old : inv s) (hn : (thread Q L g).next s ev=some (some sn)) :
    inv sn := by
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs clean
  obtain ⟨s,n⟩ := s
  obtain ⟨sn,nn⟩ := sn
  obtain ⟨step, count⟩ := thread_counted_next hn
  change nn = V5.SiteMachine.bump cls n ev at count
  subst nn
  rcases s with s|⟨r,d⟩
  · obtain ⟨_,go,rfl⟩ := thread_start_next step
    exact start_inv _ _ (launch_counts_step old (start_ev hp hX he hs clean) go)
  obtain ⟨next,sub,rfl⟩ := thread_role_next step
  rcases r with r|r
  · cases r with
    | prologue => trivial
    | dispatch w x =>
      rcases d with d|⟨i,d⟩
      · change (Dispatch.next L g d ev).map _ = _ at sub
        obtain ⟨_,move,h⟩ := Option.map_eq_some_iff.mp sub
        obtain ⟨sn,rfl,rfl⟩ := Option.map_eq_some_iff.mp h
        have ⟨low,_⟩ := worker_warp hp hX (List.getElem?_eq_some_iff.mp he).1.le hs
        change 128≤g%L.block at low
        have lt : g%L.block<256 := by rw [hp.block]; omega
        have al := Dispatch.allowed_next (by omega) (by omega)
          (fun _ _ read kind => dispatch_bytes hp hX words he hs read kind) old.1 move
        change ev.pc=d.site.pc at pc
        have hz : (V5.SiteMachine.bump cls n ev) (.bar 0) = 2+Dispatch.finalDone sn := by
          rw [bar_bump hp hX he clean,pc,dispatch_zero,old.2,Dispatch.finalDone_next move]
          by_cases c : d.site.pc=2853
          · simp [c]; omega
          · simp [c]
        obtain ⟨st,rd⟩ := sn
        cases st <;> first
          | exact ⟨al,hz⟩
          | (rcases al with ⟨hr,hm⟩|⟨hr,hm⟩
             · exact ⟨hr,by simpa [Dispatch.finalDone] using hz⟩
             · simp [Dispatch.round1] at hm)
      · change ((workerFrag5 Q L g w x i).next d ev).map _ = _ at sub
        obtain ⟨_,_,h⟩ := Option.map_eq_some_iff.mp sub
        obtain ⟨sn,rfl,rfl⟩ := Option.map_eq_some_iff.mp h
        have hz : (V5.SiteMachine.bump cls n ev) (.bar 0) = 2 := by
          rw [bar_bump hp hX he clean]
          cases i <;> (change ev.pc=d.site.pc at pc; rw [pc]) <;> [rw [loader_zero]; rw [mma_zero]]
          all_goals simp [old.2]
        cases i <;> obtain ⟨site,rest⟩ := sn <;> cases site <;> first
          | exact ⟨old.1,hz⟩
          | (obtain rfl := old.1
             exact ⟨Dispatch.allowed_back,by simpa [Dispatch.finalDone] using hz⟩)
  · cases sub

private theorem inv_reach {j s} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (words : RoleBytes L X)
    (hj : j≤(X.tr g).length) (hs : V5.Frame.stateAt (thread Q L) X g j=some (some s))
    (nu : NoUbBefore X g j) : inv s :=
  reference_induction (P := inv) (start_inv _ _ launch_counts_init)
    (fun he hs clean ih hn => step_inv hp hX words he hs clean ih hn) hj hs (prefix_ub_zero hs nu)

private theorem start_bar (s : Startup.Site)
    (h : s.pc ∈ Lib.barOneSites ∨ Lib.zeroSite s.pc = true) : s = .bar0 ∨ s = .bar1 := by
  cases s <;> first | (left; rfl) | (right; rfl) | (exfalso; revert h; decide) |
    (rename_i r; cases r <;> (exfalso; revert h; decide))

private theorem dispatch_pc (d : Dispatch.D) (w : Nat) (al : Dispatch.Allowed d)
    (idle : (d.site=.idleDec ∨ d.site=.idleSync ∨ d.site=.idleSyncAgain ∨ d.site=.idleInc) → w<6)
    (bar : d.site.pc ∈ Lib.barOneSites ∨ Lib.zeroSite d.site.pc = true) :
    d.site.pc = Lib.workerBar w (2+Dispatch.finalDone d+Dispatch.publicationPhase d) := by
  obtain ⟨st,r⟩ := d
  rcases al with ⟨hr,hm⟩|⟨hr,hm⟩ <;> simp only at hr <;> subst hr <;>
    simp [Dispatch.round0,Dispatch.round1] at hm <;>
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp_all [Dispatch.finalDone,Dispatch.publicationPhase,Dispatch.publicationOffset,
      Lib.workerBar_fixed,Lib.workerBar_idle,Dispatch.Site.pc,Lib.barOneSites,Lib.zeroSite,
      BarRow.fullZeroSites,BarRow.halfZeroSites]

private theorem loader_pc (s : Loader.Site)
    (bar : s.pc ∈ Lib.barOneSites ∨ Lib.zeroSite s.pc = true) :
    s.pc = Lib.workerBar 6 (2+Loader.publicationPhase s) := by
  revert bar
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem mma_pc (s : Mma.Site)
    (bar : s.pc ∈ Lib.barOneSites ∨ Lib.zeroSite s.pc = true) :
    s.pc = Lib.workerBar 7 (2+Mma.publicationPhase s) := by
  revert bar
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- **A worker state at a rendezvous is at the pc the schedule gives its ordinal.** -/
theorem worker_bar_state {k s} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (words : RoleBytes L X) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some s)) (nu : NoUbBefore X g k)
    (lw : 128≤g%L.block)
    (bar : (thread Q L g).pc s ∈ Lib.barOneSites ∨ Lib.zeroSite ((thread Q L g).pc s)=true) :
    (thread Q L g).pc s=Lib.workerBar (g%L.block/32) (s.2 (.bar 0)+publication s) := by
  have iv := inv_reach hp hX words hk hs nu
  obtain ⟨s,n⟩ := s
  rcases s with st|⟨r,d⟩
  · change LaunchCounts n (Startup.barriers st.site) at iv
    change st.site.pc ∈ _ ∨ Lib.zeroSite st.site.pc=true at bar
    change st.site.pc=Lib.workerBar _ (n (.bar 0)+0)
    rw [iv.first]
    have fixed := Lib.workerBar_fixed (g%L.block/32)
    rcases start_bar st.site bar with h|h <;> rw [h] <;> simp [Startup.barriers,fixed] <;> rfl
  rcases r with r|r
  · cases r with
    | prologue w =>
      have := data_warp hp hX hk hs
      omega
    | dispatch w x =>
      rcases d with d|⟨i,d⟩
      · obtain ⟨idle,-,-⟩ := idle_warp hp hX words hk hs
        have h := dispatch_pc d (g%L.block/32) iv.1 (fun h => idle h) bar
        change d.site.pc=Lib.workerBar _ (n (.bar 0)+Dispatch.publicationPhase d)
        rw [iv.2]
        exact h
      · have called := worker_called hp hX words hk hs
        cases i with
        | loader r0 =>
          obtain ⟨hw,-⟩ := called
          rw [hw]
          change d.site.pc=Lib.workerBar 6 (n (.bar 0)+(3*r0+Loader.publicationPhase d.site))
          rw [iv.2,iv.1]
          simpa using loader_pc d.site bar
        | mma r0 =>
          obtain ⟨hw,-⟩ := called
          rw [hw]
          change d.site.pc=Lib.workerBar 7 (n (.bar 0)+(3*r0+Mma.publicationPhase d.site))
          rw [iv.2,iv.1]
          simpa using mma_pc d.site bar
  · exact iv.elim

private theorem start_final (s : Startup.Site) : Lib.finalSync s.pc = false := by
  cases s <;> first | decide | (rename_i r; cases r <;> decide)

private theorem dispatch_final_site (s : Dispatch.Site) (h : Lib.finalSync s.pc = true) :
    s = .exitSync := by
  cases s <;> first | rfl | (exfalso; revert h; decide)

/-- **A worker state at the final rendezvous has made only the two startup rendezvous of
barrier 0.** -/
theorem worker_final_count {k s} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (words : RoleBytes L X) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some s)) (nu : NoUbBefore X g k)
    (lw : 128≤g%L.block) (h : Lib.finalSync ((thread Q L g).pc s) = true) :
    s.2 (.bar 0) = 2 := by
  have iv := inv_reach hp hX words hk hs nu
  obtain ⟨s,n⟩ := s
  rcases s with st|⟨r,d⟩
  · exact absurd h (by simp [show Lib.finalSync st.site.pc = false from start_final st.site])
  rcases r with r|r
  · cases r with
    | prologue w =>
      have := data_warp hp hX hk hs
      omega
    | dispatch w x =>
      rcases d with d|⟨i,d⟩
      · have e := dispatch_final_site d.site h
        change n (.bar 0) = 2
        rw [iv.2]
        simp [Dispatch.finalDone, e]
      · cases i with
        | loader r0 => exact iv.2
        | mma r0 => exact iv.2
  · exact iv.elim

/-- **The rounds a worker state is in**: a dispatch state is an allowed one, a role state is the
first round's. -/
theorem worker_rounds {k s} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (words : RoleBytes L X) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some s)) (nu : NoUbBefore X g k) :
    (∀ w x d n, s = (.inr ⟨.inl (.dispatch w x), .inl d⟩, n) → Dispatch.Allowed d) ∧
    (∀ w x r d n, s = (.inr ⟨.inl (.dispatch w x), .inr ⟨.loader r, d⟩⟩, n) → r = 0) ∧
    (∀ w x r d n, s = (.inr ⟨.inl (.dispatch w x), .inr ⟨.mma r, d⟩⟩, n) → r = 0) := by
  have iv := inv_reach hp hX words hk hs nu
  refine ⟨fun w x d n h => ?_, fun w x r d n h => ?_, fun w x r d n h => ?_⟩ <;> subst h
  · exact iv.1
  · exact iv.1
  · exact iv.1

end

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.RequestLedger -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX
noncomputable section

private theorem startup_ledger (s : Startup.Site) : Lib.ledgerOk s.pc 0 0 = true := by
  cases s <;> first | decide | (rename_i r; cases r <;> decide)

/-- **The ledger of register requests and barrier-1 events holds at every clean state.** -/
theorem state_ledger {Q L g} (s : (thread Q L g).D) (ok : requestClean s) :
    Lib.ledgerOk ((thread Q L g).pc s) (publication s) (requests s) = true := by
  obtain ⟨s,n⟩ := s
  rcases s with s | ⟨r,s⟩
  · exact startup_ledger s.site
  · rcases r with r | r
    · cases r with
      | prologue w =>
        rcases s with s | ⟨ent,s | ⟨_,s⟩⟩
        · exact Prologue.reg_ledger s.site
        · exact Softmax.reg_ledger s.site
        · exact Epilogue.reg_ledger s.site
      | dispatch w x =>
        rcases s with s | ⟨r,s⟩
        · obtain ⟨g1,g2,early,late⟩ := ok
          exact Dispatch.reg_ledger s.site s.round (fun h => early h) (fun h => late h) ⟨g1,g2⟩
        · cases r with
          | loader k =>
            have z : k = 0 := ok
            subst z
            have h := Loader.reg_ledger s.site
            simp only [publication,requests,workerPublication,workerRequests,Nat.mul_zero,
              Nat.zero_add]
            exact h
          | mma k =>
            have z : k = 0 := ok
            subst z
            have h := Mma.reg_ledger s.site
            simp only [publication,requests,workerPublication,workerRequests,Nat.mul_zero,
              Nat.zero_add]
            exact h
    · change Lib.ledgerOk r.pc 0 0 = true
      cases r <;> decide

/-- The role a state belongs to, by the position of its thread. -/
@[expose] def DataRole {Q L g} : (thread Q L g).D → Prop
  | (.inr ⟨.inl (.prologue _),_⟩,_) => True
  | _ => False

@[expose] def WorkerRole {Q L g} : (thread Q L g).D → Prop
  | (.inr ⟨.inl (.dispatch _ _),_⟩,_) => True
  | _ => False

private theorem site_pc_clear (s : Startup.Site) (h : ∀ r, s ≠ .enter r) :
    s.pc ∉ Lib.requestPcs := by
  cases s <;> first | decide | exact absurd rfl (h _)

private theorem site_clear_RequestLedger (d : Startup.D) (h : Startup.enterOf d = none) :
    d.site.pc ∉ Lib.requestPcs := by
  apply site_pc_clear
  intro r hr
  simp [Startup.enterOf, hr] at h

/-- **A state at a request belongs to the default partition or to the workers, with the
position of that role.** -/
theorem state_group {Q L g} (s : (thread Q L g).D) (ok : requestClean s)
    (act : ∀ st n, s = (.inl st,n) → Startup.enterOf st = none)
    (h : (thread Q L g).pc s ∈ Lib.requestPcs) :
    (DataRole s ∧ Lib.dataReq ((thread Q L g).pc s) = true) ∨
      (WorkerRole s ∧ Lib.workerReq ((thread Q L g).pc s) = true) := by
  obtain ⟨s,n⟩ := s
  rcases s with s | ⟨r,s⟩
  · exact (site_clear_RequestLedger s (act s n rfl) h).elim
  · rcases r with r | r
    · cases r with
      | prologue w =>
        refine .inl ⟨trivial,?_⟩
        rcases s with s | ⟨ent,s | ⟨_,s⟩⟩
        · exact Prologue.request_group s.site h
        · exact Softmax.request_group s.site h
        · exact Epilogue.request_group s.site h
      | dispatch w x =>
        refine .inr ⟨trivial,?_⟩
        rcases s with s | ⟨r,s⟩
        · exact Dispatch.request_group s.site h
        · cases r with
          | loader k => exact Loader.request_group s.site h
          | mma k => exact Mma.request_group s.site h
    · exact ok.elim

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

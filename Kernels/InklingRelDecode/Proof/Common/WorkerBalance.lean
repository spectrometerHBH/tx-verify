-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Kernels.InklingRelDecode.Proof.Loader.Ref
public import Kernels.InklingRelDecode.Proof.Mma.Machine
public import Kernels.InklingRelDecode.Proof.Dispatch.Meta
public import Kernels.InklingRelDecode.Proof.Startup.Machine
public import Kernels.InklingRelDecode.Spec
public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
import Lemmas.V5.Kernel.Bound
public import Kernels.InklingRelDecode.Proof.Iface.Objects
public import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
public import Lemmas.Hw.CtaBarrier.CtaBarrierIdSourceCount
import Lemmas.V5.Domain.Trace
public import Lemmas.V5.Progress.Blocked
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
public import Lemmas.V5.Core.Exec
import Lemmas.Hw.Cluster.Unit
import Lemmas.V5.Core.Tmpl
import Tactics.KernelRfl
import Kernels.InklingRelDecode.Proof.Cert.Shard4
public import Kernels.InklingRelDecode.Proof.Common.BarPc
public import Kernels.InklingRelDecode.Proof.Common.DataState
public import Kernels.InklingRelDecode.Proof.Common.LaunchLane
public import Kernels.InklingRelDecode.Proof.Common.Staged.Early
public import Kernels.InklingRelDecode.Proof.Common.TcBarrierAfter
public import Kernels.InklingRelDecode.Proof.Common.Time
public import Kernels.InklingRelDecode.Proof.Lib.TcBlock

/-! ## Common.WorkerRank -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

@[expose] noncomputable def workerRank {Q L g w x} : (workerCode5 Q L g w x).D → Nat
  | .inl d => Dispatch.measure d
  | .inr ⟨.loader _,d⟩ => 8+Loader.measure d
  | .inr ⟨.mma _,d⟩ => 8+Mma.measure d

private theorem enter_le {Q L g w x} (d : Dispatch.D) :
    workerRank (V5.SiteMachine.enter (dispatchHead5 Q L g w x)
      (workerFrag5 Q L g w x) workerEntry d) ≤ Dispatch.measure d := by
  obtain ⟨s,r⟩ := d
  cases s <;> try exact Nat.le_refl _
  · change 8+(22*2^32+6)≤Dispatch.callBound+10
    decide +kernel
  · change 8+(30*(2^32+2)+2)≤Dispatch.callBound+10
    decide +kernel

private theorem return_le {Q L g w x i} (d : (workerFrag5 Q L g w x i).D) :
    workerRank (V5.SiteMachine.backEnter (dispatchHead5 Q L g w x)
      (workerFrag5 Q L g w x) workerEntry (workerBack5 Q L g w x) i d) ≤
      @workerRank Q L g w x (.inr ⟨i,d⟩) := by
  cases i <;> obtain ⟨s,rest⟩ := d <;> cases s <;> exact Nat.le_refl _

theorem worker_rank_next {Q L m X g k w x d dn n ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (he : X.get (g,k)=some ev) (hs : V5.Frame.stateAt (thread Q L) X g k =
      some (some (.inr ⟨.inl (.dispatch w x),d⟩,n))) (hi : (workerCode5 Q L g w x).inv d)
    (move : (workerCode5 Q L g w x).next d ev=some (some dn)) :
    workerRank dn+ev.counts.toNat≤workerRank d := by
  have hg := lt_of_get hX he
  rcases d with d|⟨i,s⟩
  · change (Dispatch.next L g d ev).map _ = _ at move
    obtain ⟨_,step,h⟩ := Option.map_eq_some_iff.mp move
    obtain ⟨sn,rfl,rfl⟩ := Option.map_eq_some_iff.mp h
    have rank := Dispatch.measure_next (L := L) (g := g) (d := d) ?_ step
    · have reach := enter_le (Q := Q) (L := L) (g := g) (w := w) (x := x) sn
      have cnt : ev.counts.toNat≤1 := by cases ev.counts <;> decide
      change _≤Dispatch.measure d
      omega
    · intro read later a bs kind
      rw [dispatch_bytes hp hX words he hs read kind,ite_eq_right later]
      have hi : g%L.block/32<8 := by rw [hp.block]; omega
      let j : Fin 4 := ⟨g%L.block/32-4,by omega⟩
      exact Dispatch.role_target j false
  · change ((workerFrag5 Q L g w x i).next s ev).map _ = _ at move
    obtain ⟨_,step,h⟩ := Option.map_eq_some_iff.mp move
    obtain ⟨sn,rfl,rfl⟩ := Option.map_eq_some_iff.mp h
    apply Nat.le_trans (Nat.add_le_add_right (return_le sn) _)
    cases i with
    | loader r =>
      have ref := (reached_table hf hg (noUbBefore_of_get hX he) hs).2.2.1
      have hh : iterCount Q L (g/L.block)<2^31 := Lib.blocksOf_lt hp hg
      have dec := Loader.measure_count hh ref step
      change 8+Loader.measure sn+ev.counts.toNat≤8+Loader.measure s
      cases e : ev.counts <;> simp_all
    | mma r =>
      have dec := Mma.measure_next hi.1 step
      change 8+Mma.measure sn+ev.counts.toNat≤8+Mma.measure s
      omega

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.Bound -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

@[expose] def launchRank := 75+softMaxRank+4*574

@[expose] noncomputable def threadRank {Q L g} : (thread Q L g).D → Nat
  | (.inl d,_) => launchRank+Startup.measure d.site
  | (.inr ⟨.inl (.prologue _),s⟩,_) => dataRank s
  | (.inr ⟨.inl (.dispatch ..),s⟩,_) => workerRank s
  | _ => 0

private theorem start_le {Q L g n} (s : Startup.D) :
    threadRank (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s,n) ≤ launchRank+Startup.measure s.site := by
  obtain ⟨s,t,x,w⟩ := s
  cases s <;> try exact Nat.le_refl _
  rename_i r
  cases r with
  | dp =>
    change 75+softMaxRank+(4*574-_)≤launchRank+0
    unfold launchRank
    omega
  | worker =>
    change Dispatch.callBound+12+2≤launchRank+0
    decide +kernel

theorem rank_next {Q L m X g k d dn ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (he : X.get (g,k)=some ev) (hs : V5.Frame.stateAt (thread Q L) X g k=some (some d))
    (hi : (thread Q L g).inv d) (move : (thread Q L g).next d ev=some (some dn)) :
    threadRank dn+ev.counts.toNat≤threadRank d := by
  obtain ⟨s,n⟩ := d
  obtain ⟨sn,nn⟩ := dn
  obtain ⟨sub,_⟩ := thread_counted_next move
  rcases s with d|⟨r,s⟩
  · obtain ⟨d',step,rfl⟩ := thread_start_next sub
    have le := Startup.measure_next step
    have land := start_le (Q := Q) (L := L) (g := g) (n := nn) d'
    have cnt : ev.counts.toNat≤1 := by cases ev.counts <;> decide
    change _≤launchRank+Startup.measure d.site
    omega
  · obtain ⟨_,step,rfl⟩ := thread_role_next sub
    rcases r with (r|r)
    · cases r with
      | dispatch => exact worker_rank_next hp hX hf words he hs hi step
      | prologue => exact data_rank_next hi step
    · cases step

theorem initial_rank {Q L g} : threadRank (thread Q L g).init≤launchRank+7 := by
  apply Nat.le_trans (start_le (Startup.init L g))
  unfold Startup.init
  split <;> decide +revert +kernel

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.Export.WorkerBarPc -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

/-- **The pc of a worker lane's rendezvous by its ordinal.** At a barrier event of a thread of
warps 4 to 7 the pc is the entry of `Lib.workerBar` at the number of earlier barrier events. -/
theorem worker_bar_pc {Q L m X g k pc id cnt md} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (words : RoleBytes L X)
    (he : X.get (g,k) = some ⟨pc,.bar id cnt md⟩) (lw : 128 ≤ g%L.block) :
    let es := (X.tr g).take k
    pc = Lib.workerBar (g%L.block/32) (es.countP (Execution.isBarId 0) +
      es.countP (Execution.isBarId 1)) := by
  have hg := V5.Frame.lt_of_get hX he
  have nu := Frame5.noUbBefore_of_get hX he
  have clean : ∀ f, (⟨pc,.bar id cnt md⟩ : Event).kind ≠ .ub f := by simp
  obtain ⟨s,hs,-⟩ := Frame5.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX he (fun _ f eq => clean f (congrArg Event.kind eq))
    ⟨control_tracked hp hX g k hg,fun _ _ => trivial⟩
  have hk := (List.getElem?_eq_some_iff.mp he).1.le
  have pcs := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs clean
  have c0 : s.2 (.bar 0) = ((X.tr g).take k).countP (Execution.isBarId 0) := by
    rw [fcount hs, cls_bar0]
  have c1 := publication_prefix hp hX hg nu hs
  have site : (thread Q L g).pc s ∈ Lib.barOneSites ∨
      Lib.zeroSite ((thread Q L g).pc s) = true := by
    change pc = _ at pcs
    rw [← pcs]
    obtain ⟨-, one | full | half⟩ := Lib.recorded_bar hX hp.block he
    · exact .inl one.2.2
    · exact .inr (decide_eq_true (List.mem_append_left _ full.2.2))
    · exact .inr (decide_eq_true (List.mem_append_right _ half.2.2))
  have key := worker_bar_state hp hX words hk hs nu lw site
  change pc = _ at pcs
  simp only
  rw [pcs, key, c0, c1]

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end

/-! ## Common.Export.Bound -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Export

public theorem thread_counts {Q L m} (hp : Pre Q L m) :
    ∃ N, ∀ X, Consistent L kernel Assumptions.all m X → Follow Q L X → RoleBytes L X →
      ∀ g<L.threads, (X.tr g).countP Event.counts≤N := by
  refine ⟨launchRank+9,fun X hX hf words g hg => ?_⟩
  have h := V5.Frame.count_le (fun g hg => thread_sound hp hg) hX hg (control_tracked hp hX)
    threadRank (fun _ => false) 0 fun _ _ _ ev he hs hi move => by
      have next := rank_next hp hX hf words he hs hi move
      cases e : ev.counts <;> simpa [e] using next
  have bound := initial_rank (Q := Q) (L := L) (g := g)
  omega

end PTX.Kernels.InklingRelDecode.Proof.Export

end

/-! ## Common.RankOrder -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

/-- A counted event strictly decreases the rank before every later live state.
This permits counting visits to a site without extending the thread ledger. -/
theorem later_rank {Q L m X g j k d s e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (he : X.get (g,j)=some e) (counts : e.counts=true)
    (first : V5.Frame.stateAt (thread Q L) X g j=some (some d)) (before : j<k)
    (len : k≤(X.tr g).length) (last : V5.Frame.stateAt (thread Q L) X g k=some (some s)) :
    threadRank s < threadRank d := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    have get := List.getElem?_eq_getElem (l := X.tr g) (i := k) (by omega)
    rw [stateAt_succ get] at last
    rcases hs : V5.Frame.stateAt (thread Q L) X g k with _|_|old <;> rw [hs] at last <;>
      try solve | cases last
    have inv := (reached_table hf (lt_of_get hX he) (noUbBefore_of_get hX get) hs).1
    have le := rank_next hp hX hf words get hs inv last
    by_cases eq : j=k
    · subst k
      rw [first] at hs
      cases hs
      have ev := Option.some.inj (get.symm.trans he)
      rw [ev,counts] at le
      exact le
    · have strict := ih (by omega) (by omega) hs
      omega

/-- At a site of fixed rank, any earlier counted event with that same rank is impossible. -/
theorem no_earlier_at_rank {Q L m X g k e d N} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (he : X.get (g,k)=some e) (live : V5.Frame.stateAt (thread Q L) X g k=some (some d))
    (rank : threadRank d=N) (p : Event → Bool)
    (prior : ∀ {j v}, X.get (g,j)=some v → p v → v.counts ∧
      ∃ s, V5.Frame.stateAt (thread Q L) X g j=some (some s) ∧ threadRank s=N) :
    ((X.tr g).take k).countP p=0 := by
  apply List.countP_eq_zero.mpr
  intro v hv yes
  obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp hv
  have before := (List.getElem?_eq_some_iff.mp get).1
  rw [List.length_take] at before
  have lt : j<k := by omega
  rw [List.getElem?_take_of_lt lt] at get
  obtain ⟨ct,s,ls,rs⟩ := prior get yes
  have strict := later_rank hp hX hf words get ct ls lt (List.getElem?_eq_some_iff.mp he).1.le live
  omega

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.Export.BarPc -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem cls_bar (i : Nat) : cls (.bar i) = Execution.isBarId i := by
  funext e
  obtain ⟨pc, k⟩ := e
  cases k <;> rfl

/-- **The pc of a data lane's rendezvous by its ordinal.** At a barrier event of a data thread
(a thread of the first four warps) the pc is the entry of `Lib.dataBar` at the number of earlier
barrier events that are not visits of the optional rescale rendezvous; the optional rendezvous
itself stands where the schedule has the round's fourth fixed one. -/
theorem data_bar_pc {Q L m X g k pc id cnt md} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k) = some ⟨pc,.bar id cnt md⟩) (lg : g%L.block < 128) :
    let es := (X.tr g).take k
    let t := es.countP (Execution.isBarId 0) + es.countP (Execution.isBarId 1) -
      es.countP (fun e => e.pc == 2326)
    pc = Lib.dataBar (Iface.preloadCount Q L (g/L.block)) (Lib.blocksOf Q L (g/L.block)) t ∨
      (pc = 2326 ∧ Lib.dataBar (Iface.preloadCount Q L (g/L.block))
        (Lib.blocksOf Q L (g/L.block)) t = 999) := by
  have hg := V5.Frame.lt_of_get hX he
  have nu := Frame5.noUbBefore_of_get hX he
  have clean : ∀ f, (⟨pc,.bar id cnt md⟩ : Event).kind ≠ .ub f := by simp
  obtain ⟨⟨s,n⟩,hs,guard⟩ := event_table hf hX hp he clean
  have hk := (List.getElem?_eq_some_iff.mp he).1.le
  have tab := guard (prefix_ub_zero hs nu)
  have pcs := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs clean
  have pub := publication_prefix hp hX hg nu hs
  have c0 := fcount hs (.bar 0)
  have c2 := fcount hs (.atPc 2326)
  rw [cls_bar] at c0
  change pc = _ at pcs
  have site : BarSitePc ((thread Q L g).pc (s,n)) := by
    rw [← pcs]
    obtain ⟨-, one | full | half⟩ := Lib.recorded_bar hX hp.block he
    · exact .inl one.2.2
    · exact .inr (decide_eq_true (List.mem_append_left _ full.2.2))
    · exact .inr (decide_eq_true (List.mem_append_right _ half.2.2))
  have key := data_bar_state hp hX hg hk hs nu tab lg site
  have c2' : n (.atPc 2326) = ((X.tr g).take k).countP (fun e => e.pc == 2326) := c2
  have eq : n (.bar 0) + publication (s,n) - n (.atPc 2326) =
      ((X.tr g).take k).countP (Execution.isBarId 0) +
        ((X.tr g).take k).countP (Execution.isBarId 1) -
      ((X.tr g).take k).countP (fun e => e.pc == 2326) := by
    rw [← pub, ← c0, c2']
  unfold DataBarAt at key
  simp only [eq] at key
  rcases key with h | ⟨h1, h2⟩
  · exact .inl (pcs.trans h)
  · exact .inr ⟨pcs.trans h1, h2⟩

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end

/-! ## Common.Export.WarpRel -/

section

public section

/-! # What a warp's class says about the release of its lanes -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- Of two lanes of a warp at a collective with as many collectives made, when one is released,
the other is, or an extension is counted. The clock of the state before the other's last event,
when it is at no collective, is below the first lane's. -/
@[expose]
def WarpRel (Q : Params) (L : Launch) (m : Mem0) (X : Execution) (P : Nat → Prop) : Prop :=
  ∀ {x y} {σ : ((scheduleV Q L).code x).D} {σ' : ((scheduleV Q L).code y).D},
    P x → P y → SameWarp L x y →
    V5.Frame.stateAt (scheduleV Q L).code X x (X.tr x).length = some (some σ) → CollAt Q L x σ →
    V5.Frame.stateAt (scheduleV Q L).code X y (X.tr y).length = some (some σ') →
    CollAt Q L y σ' →
    (X.tr y).countP V5.Progress.isWarpColl = (X.tr x).countP V5.Progress.isWarpColl →
    (∀ k {σ0 : ((scheduleV Q L).code y).D}, k + 1 = (X.tr y).length →
      V5.Frame.stateAt (scheduleV Q L).code X y k = some (some σ0) → ¬ CollAt Q L y σ0 →
      (scheduleV Q L).time y σ0 < (scheduleV Q L).time x σ) →
    Step.Released L X x → Step.Released L X y ∨ ∃ Y, Consistent L kernel Assumptions.all m Y ∧
      X.le Y ∧ X.size L < Y.size L

/-- A pending lane whose machine stopped is released. -/
@[expose] def WarpDead (Q : Params) (L : Launch) (X : Execution) (P : Nat → Prop) : Prop :=
  ∀ {y}, P y → V5.Frame.Pending L X y →
    V5.Frame.stateAt (scheduleV Q L).code X y (X.tr y).length = none → Step.Released L X y


end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.WorkerBalance -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

private theorem observed {L g p e} (h : SourceAt L g p e) : Lib.CollectiveAt p e := by
  obtain ⟨_,_,_,hc,fire,_⟩ := h
  exact Lib.collective_at hc fire

@[expose] def Balance (warp lane bonus loader mma cp cl ex sk : Nat) (n : Cls → Nat) : Prop :=
  (warp=6 → n .elect + loader = 4*n (.poll 2374)) ∧
  (warp=7 → n .shfl + mma = bonus + n (.poll 2462) + n (.poll 2510)) ∧
  (warp=6 → n .copy + cp = 2*n (.winner lane)) ∧
  (warp=6 → n .coll + cl = bonus + 9*n (.poll 2374)) ∧
  (warp=7 → n .coll + cl + n .skip = bonus + 4*(n (.poll 2462) + n (.poll 2510)) +
    n (.atPc 2550) + n (.atPc 2551) + ex ∧ sk ≤ n .skip) ∧
  (warp≠6 → warp≠7 → n .coll + cl = bonus)

private theorem bump_cls (n : Cls → Nat) (e : Event) (c : Cls) :
    V5.SiteMachine.bump cls n e c = n c + (cls c e).toNat := by
  change _ + (if cls c e then 1 else 0) = _; cases cls c e <;> rfl

private theorem bump_coll (n : Cls → Nat) (e : Event) :
    V5.SiteMachine.bump cls n e .coll = n .coll + (V5.Progress.isWarpColl e).toNat :=
    bump_cls n e .coll

private theorem bump_skip (n : Cls → Nat) (e : Event) :
    V5.SiteMachine.bump cls n e .skip = n .skip + (Mma.skipEv e).toNat := bump_cls n e .skip

private theorem bump_pc (n : Cls → Nat) (e : Event) (p : Nat) :
    V5.SiteMachine.bump cls n e (.atPc p) = n (.atPc p) + (e.pc == p).toNat :=
    bump_cls n e (.atPc p)

private theorem skip_off {e : Event} (h1 : e.pc ≠ 2464) (h2 : e.pc ≠ 2512) :
    Mma.skipEv e = false := by
  simp [Mma.skipEv, h1, h2]

private theorem pc_off {e : Event} {p : Nat} (h : e.pc ≠ p) : (e.pc == p).toNat = 0 := by
  simp [h]

/-- A fired event at a pc is a collective exactly when the pc's instruction is a warp one. -/
private theorem source_coll {L g pc e} (src : SourceAt L g pc e) :
    V5.Progress.isWarpColl e = isWarpAt pc := by
  obtain ⟨_, _, _, hc, fire, nu⟩ := src
  exact fired_coll hc fire nu

private theorem bump_elect (n : Cls → Nat) (e : Event) :
    V5.SiteMachine.bump cls n e .elect = n .elect + (isElectEv e).toNat := by
  change _ + (if isElectEv e then 1 else 0) = _; cases isElectEv e <;> rfl

private theorem bump_shfl (n : Cls → Nat) (e : Event) :
    V5.SiteMachine.bump cls n e .shfl = n .shfl + (Execution.isShfl e).toNat := by
  change _ + (if Execution.isShfl e then 1 else 0) = _; cases Execution.isShfl e <;> rfl

private theorem bump_poll (n : Cls → Nat) (e : Event) (p : Nat) :
    V5.SiteMachine.bump cls n e (.poll p) = n (.poll p) + (V5.okPollAt p e).toNat := by
  change _ + (if V5.okPollAt p e then 1 else 0) = _; cases V5.okPollAt p e <;> rfl

private theorem off {p : Nat} {e : Event} (h : e.pc ≠ p) : V5.okPollAt p e=false := by
  obtain ⟨q,k⟩ := e
  change q≠p at h
  cases k <;> try rfl
  rename_i b _ _
  cases b <;> simp_all [V5.okPollAt]

private theorem bump_copy (n : Cls → Nat) (e : Event) :
    V5.SiteMachine.bump cls n e .copy = n .copy + (Loader.tensorEv e).toNat := by
  change _ + (if Loader.tensorEv e then 1 else 0) = _; cases Loader.tensorEv e <;> rfl

private theorem bump_winner (n : Cls → Nat) (e : Event) (l : Nat) :
    V5.SiteMachine.bump cls n e (.winner l) = n (.winner l) + (Loader.winnerEv l e).toNat := by
  change _ + (if Loader.winnerEv l e then 1 else 0) = _; cases Loader.winnerEv l e <;> rfl

/-- The twelve preload sites and the eight loader sites are the only tensor copies. -/
private def tensorPcs : List Nat := [211,217,226,231,253,259,268,273,295,301,310,315,
  2389,2391,2394,2396,2404,2406,2410,2412]

private def tensorIssueOp (op : Op) : Bool := V5.opEventClass op == .tensorIssue

private theorem all_tensor : V5.Domain.OpPcsFast kernel.code tensorIssueOp tensorPcs = true := by
  decide +kernel

private theorem tensor_off {L g pc e} (src : SourceAt L g pc e) (h : pc ∉ tensorPcs) :
    Loader.tensorEv e = false := by
  obtain ⟨t,ins,o,hc,fire,_⟩ := src
  cases hq : Loader.tensorEv e
  · rfl
  · obtain ⟨q,k⟩ := e
    cases k with
    | tensorIssue a sp => ?_
    | _ => simp [Loader.tensorEv] at hq
    have cls := V5.fires_eventClass fire
    have op : tensorIssueOp ins.op = true := by
      unfold tensorIssueOp
      revert cls
      cases V5.opEventClass ins.op <;> intro cls <;> first | rfl | exact cls.elim
    exact (h (V5.Domain.OpPcsFast.mem all_tensor hc op)).elim

private theorem copy_on {L g p u e} (src : SourceAt L g (Loader.Site.copy p u).pc e) :
    Loader.tensorEv e = true := by
  obtain ⟨t,ins,o,hc,fire,nu⟩ := src
  obtain ⟨guard,dst,coords,code⟩ := Loader.copy_instr p u
  obtain rfl := Option.some.inj (hc.symm.trans code)
  cases o with
  | some v =>
    obtain ⟨addr,sp,ev,_,_⟩ := Lib.fires_tensor_issue fire
    rw [ev]; rfl
  | none =>
    rcases V5.fires_none_ends fire with ⟨f,h⟩|exit
    · exact (nu f h).elim
    · have ret := Lib.ret_pc' code fire exit
      have no : ∀ p b, (Loader.Site.copy p b).pc ∉ Lib.retPcs := by decide
      exact (no p u ret).elim

private theorem loader_off (s : Loader.Site) (h : s.isCopy = false) : s.pc ∉ tensorPcs := by
  cases s with
  | copy p u => simp [Loader.Site.isCopy] at h
  | _ => first | decide +kernel | (rename_i p; revert p; decide +kernel)

/-- The startup's collective is made once the site is the entry of a role. -/
@[expose] def startPhase : Startup.Site → Nat
  | .enter _ => 1
  | _ => 0

/-- The startup makes no poll, no final collective and no broadcast of the loop. -/
private def Quiet (n : Cls → Nat) : Prop :=
  n (.atPc 2550) + n (.atPc 2551) + n (.poll 2374) + n (.poll 2462) + n (.poll 2510) + n .skip = 0

private theorem first_WorkerBalance {L g d dn e n}
    (prev : Balance (g%L.block/32) (laneOf L g) (startPhase d.site) 0 0 0 0 0 0 n ∧ Quiet n)
    (src : SourceAt L g d.site.pc e) (hn : Startup.succ L g d e=some (some dn)) :
    Balance (g%L.block/32) (laneOf L g) (startPhase dn.site) 0 0 0 0 0 0
      (V5.SiteMachine.bump cls n e) ∧
      Quiet (V5.SiteMachine.bump cls n e) := by
  have atPc := observed src
  have pc := atPc.pc_eq
  obtain ⟨s,t,x,w⟩ := d
  have quiet (s : Startup.Site) : s.pc≠2374 ∧ s.pc≠2462 ∧ s.pc≠2510 ∧
      Lib.canElect s.pc=false ∧ s.pc ∉ tensorPcs ∧ s.pc≠2464 ∧ s.pc≠2512 ∧ s.pc≠2550 ∧
      s.pc≠2551 ∧ isWarpAt s.pc = decide (s=.shfl) := by
    cases s <;> first | decide +kernel | (rename_i b; cases b <;> decide +kernel)
  obtain ⟨h1,h2,h3,he,h4,h5,h6,h7,h8,wa⟩ := quiet s
  have noVote := atPc.election he
  have bonus : startPhase dn.site = startPhase s + (Execution.isShfl e).toNat := by
    by_cases hs : s=.shfl
    · subst s
      obtain ⟨p,k⟩ := e
      cases k with
      | shfl _ _ _ _ v _ =>
        simp only [Startup.succ] at hn
        split at hn <;> cases hn
        rfl
      | _ => cases hn
    have ns : Lib.canShuffle s.pc=false := by
      cases s <;> first | contradiction | decide +kernel
    rw [atPc.shuffle ns]
    cases s <;> simp only [Startup.succ] at hn
    all_goals repeat' split at hn
    all_goals try contradiction
    all_goals cases hn; rfl
  have coll : V5.Progress.isWarpColl e = Execution.isShfl e := by
    rw [source_coll src, wa]
    by_cases hs : s=.shfl
    · subst s
      obtain ⟨p,k⟩ := e
      cases k with
      | shfl _ _ _ _ _ _ => rfl
      | _ => cases hn
    · have ns : Lib.canShuffle s.pc=false := by
        cases s <;> first | contradiction | decide +kernel
      rw [atPc.shuffle ns]
      simp [hs]
  dsimp only at prev ⊢
  obtain ⟨⟨a,b,c,a2,b2,c2⟩,q⟩ := prev
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro hw
    rw [bump_elect,noVote,bump_poll,off (pc ▸ h1)]
    exact a hw
  · intro hw
    have z := b hw
    rw [bump_shfl,bump_poll,bump_poll,off (pc ▸ h2),off (pc ▸ h3)]
    change n .shfl+0=startPhase s+n (.poll 2462)+n (.poll 2510) at z
    simp only [Bool.toNat_false,Nat.add_zero]; omega
  · intro hw
    have z := c hw
    rw [bump_copy,bump_winner,tensor_off src (pc ▸ h4),Loader.winner_off _ _ noVote]
    simpa using z
  · intro hw
    have z := a2 hw
    rw [bump_coll,bump_poll,off (pc ▸ h1),coll]
    simp only [Bool.toNat_false,Nat.add_zero]; omega
  · intro hw
    have z := b2 hw
    rw [bump_coll,bump_skip,bump_poll,bump_poll,bump_pc,bump_pc,off (pc ▸ h2),off (pc ▸ h3),
      skip_off (pc ▸ h5) (pc ▸ h6),pc_off (pc ▸ h7),pc_off (pc ▸ h8),coll]
    simp only [Bool.toNat_false,Nat.add_zero]; omega
  · intro h6 h7
    have z := c2 h6 h7
    rw [bump_coll,coll]
    omega
  · unfold Quiet at q ⊢
    rw [bump_pc,bump_pc,bump_poll,bump_poll,bump_poll,bump_skip,pc_off (pc ▸ h7),pc_off (pc ▸ h8),
      off (pc ▸ h1),off (pc ▸ h2),off (pc ▸ h3),skip_off (pc ▸ h5) (pc ▸ h6)]
    simp only [Bool.toNat_false,Nat.add_zero]; omega

theorem mma_poll_receipt (s : Mma.Site) (e : Event) (h : e.pc=s.pc) :
    Mma.receipt s e = ((V5.okPollAt 2462 e).toNat,(V5.okPollAt 2510 e).toNat) := by
  have only (s : Mma.Site) : (s.pc=2462 ↔ s=.kvWait) ∧ (s.pc=2510 ↔ s=.pWait) := by
    cases s <;> first | decide | (rename_i j; revert j; decide +kernel)
  by_cases q : s=.kvWait
  · subst s; obtain ⟨_,k⟩ := e; cases h; cases k <;> try rfl
    rename_i b _ _; cases b <;> rfl
  by_cases p : s=.pWait
  · subst s; obtain ⟨_,k⟩ := e; cases h; cases k <;> try rfl
    rename_i b _ _; cases b <;> rfl
  rw [off (h ▸ fun eq => q ((only s).1.mp eq)),off (h ▸ fun eq => p ((only s).2.mp eq))]
  cases s <;> first | contradiction | rfl

private theorem dispatch_step_WorkerBalance {warp n L g d e}
    (h : Balance warp (laneOf L g) 1 0 0 0 0 0 0 n)
    (src : SourceAt L g (Dispatch.Site.pc d) e) :
    Balance warp (laneOf L g) 1 0 0 0 0 0 0 (V5.SiteMachine.bump cls n e) := by
  have atPc := observed src
  have facts (s : Dispatch.Site) : Lib.canElect s.pc=false ∧ Lib.canShuffle s.pc=false ∧
      s.pc≠2374 ∧ s.pc≠2462 ∧ s.pc≠2510 ∧ s.pc ∉ tensorPcs ∧ isWarpAt s.pc = false ∧
      s.pc≠2464 ∧ s.pc≠2512 ∧ s.pc≠2550 ∧ s.pc≠2551 := by cases s <;> decide +kernel
  obtain ⟨a,b,c,f,j,t,w,k1,k2,k3,k4⟩ := facts d
  have pc := atPc.pc_eq
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := h
  have coll : V5.Progress.isWarpColl e = false := (source_coll src).trans w
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro hw
    rw [bump_elect,bump_poll,atPc.election a,off (pc ▸ c)]
    exact ha hw
  · intro hw
    rw [bump_shfl,bump_poll,bump_poll,atPc.shuffle b,off (pc ▸ f),off (pc ▸ j)]
    exact hb hw
  · intro hw
    rw [bump_copy,bump_winner,tensor_off src (pc ▸ t),Loader.winner_off _ _ (atPc.election a)]
    simpa using hc hw
  · intro hw
    rw [bump_coll,bump_poll,coll,off (pc ▸ c)]
    simpa using hd hw
  · intro hw
    rw [bump_coll,bump_skip,bump_poll,bump_poll,bump_pc,bump_pc,coll,skip_off (pc ▸ k1) (pc ▸ k2),
      off (pc ▸ f),off (pc ▸ j),pc_off (pc ▸ k3),pc_off (pc ▸ k4)]
    simpa using he hw
  · intro h6 h7
    rw [bump_coll,coll]
    simpa using hf h6 h7

theorem loader_coll (s : Loader.Site) : isWarpAt s.pc = s.coll := by
  cases s <;> first | decide +kernel | (rename_i p; revert p; decide +kernel) |
    (rename_i p b; revert p b; decide +kernel)

theorem mma_coll (s : Mma.Site) : isWarpAt s.pc = s.coll := by
  cases s <;> first | decide +kernel | (rename_i j; revert j; decide +kernel)

private def ledgerAt {Q L g w x} :
    (workerCode5 Q L g w x).D → (Cls → Nat) → Prop
  | .inl _,n => Balance (g%L.block/32) (laneOf L g) 1 0 0 0 0 0 0 n
  | .inr ⟨.loader _,s⟩,n => Balance (g%L.block/32) (laneOf L g) 1 (Loader.owed s.site) 0
    s.site.pend (Loader.remain s.site) 0 0 n
  | .inr ⟨.mma _,s⟩,n => Balance (g%L.block/32) (laneOf L g) 1 0 (Mma.owed s.site) 0
    (Mma.remain s.site) s.site.waiting s.site.skipped n

private theorem entered_WorkerBalance {Q L g w x d n}
    (h : Balance (g%L.block/32) (laneOf L g) 1 0 0 0 0 0 0 n) :
    @ledgerAt Q L g w x (V5.SiteMachine.enter _ _ workerEntry d) n := by
  unfold V5.SiteMachine.enter
  split
  · rename_i i _
    cases i <;> exact h
  · exact h

private theorem returned {Q L g w x i s n} (h : @ledgerAt Q L g w x (.inr ⟨i,s⟩) n) :
    @ledgerAt Q L g w x
      (V5.SiteMachine.backEnter _ _ workerEntry (workerBack5 Q L g w x) i s) n := by
  cases i with
  | loader =>
    unfold V5.SiteMachine.backEnter workerBack5
    by_cases hs : s.site=.dispatch
    · simp only [hs,↓reduceIte]
      apply entered_WorkerBalance
      change Balance _ _ 1 (Loader.owed s.site) 0 s.site.pend (Loader.remain s.site) 0 0 n at h
      rwa [hs] at h
    · simpa only [hs,↓reduceIte] using h
  | mma =>
    unfold V5.SiteMachine.backEnter workerBack5
    by_cases hs : s.site=.dispatch
    · simp only [hs,↓reduceIte]
      apply entered_WorkerBalance
      change Balance _ _ 1 0 (Mma.owed s.site) 0 (Mma.remain s.site) s.site.waiting s.site.skipped n
        at h
      rwa [hs] at h
    · simpa only [hs,↓reduceIte] using h

private theorem step {Q L g w x d n e dn} (h : @ledgerAt Q L g w x d n)
    (hi : workerInv Q L g w x d n) (src : SourceAt L g ((workerCode5 Q L g w x).pc d) e)
    (hn : (workerCode5 Q L g w x).next d e=some (some dn)) :
    ledgerAt dn (V5.SiteMachine.bump cls n e) := by
  rcases d with d|⟨i,s⟩
  · change (Dispatch.next L g d e).map _ = _ at hn
    obtain ⟨o,_,hc⟩ := Option.map_eq_some_iff.mp hn
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hc
    exact entered_WorkerBalance (dispatch_step_WorkerBalance h src)
  · change (((workerFrag5 Q L g w x i).next s e).map _) = _ at hn
    obtain ⟨o,hfired,hc⟩ := Option.map_eq_some_iff.mp hn
    obtain ⟨s',rfl,rfl⟩ := Option.map_eq_some_iff.mp hc
    apply returned
    cases i with
    | loader =>
      obtain ⟨hw,_⟩ := hi
      obtain ⟨prev,_,cprev,lprev,_⟩ := h
      have bal := Loader.owed_next (observed src) hfired
      have coll := Loader.remain_next (observed src) ((source_coll src).trans (loader_coll s.site))
        hfired
      have pend := Loader.pend_next (L := L) (g := g) hfired
        (fun no => (observed src).election (Loader.canElect_off _ fun p h => no ⟨p,h⟩))
        (fun yes => by
          obtain ⟨p,u,hs⟩ : ∃ p u, s.site = .copy p u := by
            cases hs : s.site <;> first | exact ⟨_,_,rfl⟩ | (rw [hs] at yes; cases yes)
          have src' : SourceAt L g s.site.pc e := src
          rw [hs] at src'
          exact copy_on src')
        (fun no => tensor_off src (loader_off s.site no))
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      · intro _
        rw [bump_elect,bump_poll]
        have z := prev hw
        omega
      · omega
      · intro _
        rw [bump_copy,bump_winner]
        have z := cprev hw
        omega
      · intro _
        rw [bump_coll,bump_poll]
        have z := lprev hw
        omega
      · intro h7; omega
      · intro h6; omega
    | mma =>
      obtain ⟨hw,_⟩ := hi
      obtain ⟨_,prev,_,_,mprev,_⟩ := h
      have bal := Mma.owed_next (observed src) hfired
      have coll := Mma.remain_next (observed src) ((source_coll src).trans (mma_coll s.site))
        hfired
      rw [mma_poll_receipt _ _ (observed src).pc_eq] at bal coll
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      · omega
      · intro _
        rw [bump_shfl,bump_poll,bump_poll]
        have z := prev hw
        omega
      · intro h6; omega
      · intro h6; omega
      · intro _
        rw [bump_coll,bump_skip,bump_poll,bump_poll,bump_pc,bump_pc]
        have z := mprev hw
        omega
      · intro _ h7; omega

private def collectiveLedger (Q : Params) (L : Launch) : WorkerLedger Q L where
  startup g d n := Balance (g%L.block/32) (laneOf L g) (startPhase d.site) 0 0 0 0 0 0 n ∧ Quiet n
  worker _ _ _ := ledgerAt
  init g := by
    unfold Startup.init
    split <;> exact ⟨⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => ⟨rfl,le_rfl⟩,
      fun _ _ => rfl⟩,rfl⟩
  first _ _ _ _ _ := first_WorkerBalance
  entry _ d _ prev hs := by
    have prev := prev.1
    change Balance _ _ (startPhase d.site) _ _ _ _ _ _ _ at prev
    rw [hs] at prev
    exact prev
  step _ _ _ _ _ _ _ h hi src hn _ := step h hi src hn

theorem loader_balance {Q L m X g k w x r d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hg : g<L.threads)
    (hw : g%L.block/32=6) (nu : Frame5.NoUbBefore X g k)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (workerState w x (.loader r) d n))) :
    n .elect + Loader.owed d.site = 4*n (.poll 2374) :=
  ((collectiveLedger Q L).at_worker hp hX hf hg nu hs).1 hw

theorem mma_balance {Q L m X g k w x r d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hg : g<L.threads)
    (hw : g%L.block/32=7) (nu : Frame5.NoUbBefore X g k)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (workerState w x (.mma r) d n))) :
    n .shfl + Mma.owed d.site = 1+n (.poll 2462)+n (.poll 2510) := by
    obtain ⟨_,b2,_,_,_,_⟩ := ((collectiveLedger Q L).at_worker hp hX hf hg nu hs)
    exact b2 hw

/-- A loader thread has issued two copies for each election it won, less those still owed. -/
theorem loader_copies {Q L m X g k w x r d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hg : g<L.threads)
    (hw : g%L.block/32=6) (nu : Frame5.NoUbBefore X g k)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (workerState w x (.loader r) d n))) :
    n .copy + d.site.pend = 2*n (.winner (laneOf L g)) := by
    obtain ⟨_,_,b3,_,_,_⟩ := ((collectiveLedger Q L).at_worker hp hX hf hg nu hs)
    exact b3 hw

/-- A loader thread has made a collective for each step of its successful polls, less those still
owed, and the startup's. -/
theorem loader_coll_count {Q L m X g k w x r d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hg : g<L.threads)
    (hw : g%L.block/32=6) (nu : Frame5.NoUbBefore X g k)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (workerState w x (.loader r) d n))) :
    n .coll + Loader.remain d.site = 1 + 9*n (.poll 2374) := by
    obtain ⟨_,_,_,b4,_,_⟩ := ((collectiveLedger Q L).at_worker hp hX hf hg nu hs)
    exact b4 hw

/-- An MMA thread has made four collectives for each successful poll, the final two, and the
startup's, less those still owed; a broadcast of no 7 is counted. -/
theorem mma_coll_count {Q L m X g k w x r d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hg : g<L.threads)
    (hw : g%L.block/32=7) (nu : Frame5.NoUbBefore X g k)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (workerState w x (.mma r) d n))) :
    n .coll + Mma.remain d.site + n .skip = 1 + 4*(n (.poll 2462) + n (.poll 2510)) +
      n (.atPc 2550) + n (.atPc 2551) + d.site.waiting := by
    obtain ⟨_,_,_,_,b5,_⟩ := ((collectiveLedger Q L).at_worker hp hX hf hg nu hs)
    exact (b5 hw).1

/-- An MMA thread at a site entered after a broadcast that received no 7 has counted one. -/
theorem mma_skipped {Q L m X g k w x r d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hg : g<L.threads)
    (hw : g%L.block/32=7) (nu : Frame5.NoUbBefore X g k)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (workerState w x (.mma r) d n))) :
    d.site.skipped ≤ n .skip := by
  obtain ⟨_,_,_,_,b5,_⟩ := ((collectiveLedger Q L).at_worker hp hX hf hg nu hs)
  exact (b5 hw).2

/-- A dispatch thread of the loader's warp has made a collective for each step of its polls. -/
theorem loader_dispatch_count {Q L m X g k w x d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hg : g<L.threads)
    (hw : g%L.block/32=6) (nu : Frame5.NoUbBefore X g k)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (.inr ⟨.inl (.dispatch w x),.inl d⟩,n))) :
    n .coll = 1 + 9*n (.poll 2374) := by
    obtain ⟨_,_,_,b4,_,_⟩ := ((collectiveLedger Q L).at_worker hp hX hf hg nu hs)
    exact b4 hw

/-- A dispatch thread of the MMA's warp has made four collectives for each successful poll, the
final two and the startup's; a broadcast of no 7 is counted. -/
theorem mma_dispatch_count {Q L m X g k w x d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hg : g<L.threads)
    (hw : g%L.block/32=7) (nu : Frame5.NoUbBefore X g k)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (.inr ⟨.inl (.dispatch w x),.inl d⟩,n))) :
    n .coll + n .skip = 1 + 4*(n (.poll 2462) + n (.poll 2510)) + n (.atPc 2550) +
      n (.atPc 2551) := by
    obtain ⟨_,_,_,_,b5,_⟩ := ((collectiveLedger Q L).at_worker hp hX hf hg nu hs)
    have := (b5 hw).1
    omega

/-- A dispatch thread of another warp has made only the startup's collective. -/
theorem idle_coll_count {Q L m X g k w x d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hg : g<L.threads)
    (h6 : g%L.block/32≠6) (h7 : g%L.block/32≠7) (nu : Frame5.NoUbBefore X g k)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (.inr ⟨.inl (.dispatch w x),.inl d⟩,n))) :
    n .coll = 1 := by
    obtain ⟨_,_,_,_,_,b6⟩ := ((collectiveLedger Q L).at_worker hp hX hf hg nu hs)
    exact b6 h6 h7

/-- The startup has made its one collective once it is at the entry of a role. -/
theorem startup_coll_count {Q L m X g k d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hg : g<L.threads)
    (nu : Frame5.NoUbBefore X g k)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (.inl d,n))) :
    n .coll = startPhase d.site := by
  obtain ⟨⟨a,b,c,a2,b2,c2⟩,q⟩ := (collectiveLedger Q L).at_startup hp hX hf hg nu hs
  unfold Quiet at q
  by_cases h6 : g%L.block/32=6
  · have := a2 h6; omega
  by_cases h7 : g%L.block/32=7
  · have := b2 h7; omega
  have := c2 h6 h7; omega

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.Export.TcClock -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX PTX.Proof PTX.V5.Progress PTX.Tmem.Pair TcState
variable {Q : Params} {L : Launch} {g : Nat}
/-- **After a collective `tcgen05` event the lane's clock is later.** -/
public theorem tc_after {m X j pc k} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hg : g < L.threads)
    (he : X.get (g, j) = some ⟨pc, k⟩) (tc : isTcColl ⟨pc, k⟩ = true) :
    timeAt (scheduleV Q L) X g j < timeAt (scheduleV Q L) X g (j + 1) := by
  obtain ⟨s, hs, -⟩ := coll_state hp hX hf he tc
  have ne := tracked_ne hf hg (j + 1)
  rcases h1 : V5.Frame.stateAt (thread Q L) X g (j + 1) with _ | _ | d'
  · rw [time_at hs, time_dead hs h1]
    exact Nat.lt_succ_self _
  · exact absurd h1 ne
  · rw [time_at hs, time_at h1]
    exact (coll_after hp hX hf he tc hs h1).1
/-- **The clocks of a lane's collective events rise with their order.** -/
public theorem tc_time_lt {m X j j' pc pc' k k'} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hu : NoUbLane X g)
    (hg : g < L.threads) (he : X.get (g, j) = some ⟨pc, k⟩) (he' : X.get (g, j') = some ⟨pc', k'⟩)
    (tc : isTcColl ⟨pc, k⟩ = true) (tc' : isTcColl ⟨pc', k'⟩ = true) (hj : j < j') :
    timeAt (scheduleV Q L) X g j < timeAt (scheduleV Q L) X g j' := by
  obtain ⟨s, hs, -, -, nub, cls⟩ := coll_state hp hX hf he tc
  obtain ⟨s', hs', -, -, nub', cls'⟩ := coll_state hp hX hf he' tc'
  rw [time_at hs, time_at hs']
  have hlen : j' < (X.tr g).length := (List.getElem?_eq_some_iff.mp he').1
  have soft : SoftEpi s → siteTime s < siteTime s' := by
    intro se
    obtain ⟨s1, hs1, -⟩ := next_of hp hX hf hg hu hs (by omega)
    obtain ⟨lt, se1⟩ := coll_after hp hX hf he tc hs hs1
    obtain ⟨s2, hs2, -, le⟩ := chain hp hX hf hu hg hs1 (se1 se) (show j + 1 ≤ j' by omega) hlen
    rw [hs'] at hs2
    cases hs2
    omega
  rcases cls with ⟨st, n, rfl, hpc, hpc2⟩ | ⟨w, ent, d, n, rfl, hpc, hl⟩ |
      ⟨w, ent, d, n, rfl, hpc, hl⟩
  · have pcs := siteTime_startup_pc (Q := Q) (L := L) (g := g) st n
    rw [← hpc] at pcs
    have pc22 : siteTime (Q := Q) (L := L) (g := g) (.inl st, n) ≤ 22 := by
      rcases hpc2 with h | h <;> simp [h] at pcs <;> omega
    rcases cls' with ⟨st', n', rfl, hpc', hpc2'⟩ | ⟨w, ent, d, n', rfl, hpc', hl⟩ |
        ⟨w, ent, d, n', rfl, hpc', hl⟩
    · have pcs' := siteTime_startup_pc (Q := Q) (L := L) (g := g) st' n'
      rw [← hpc'] at pcs'
      have tm := Export.tc_tmem hp hX hf he tc
      have tm' := Export.tc_tmem hp hX hf he' tc'
      have nu : ∀ f, (⟨pc, k⟩ : Event).kind ≠ .ub f := by
        intro f h
        change k = .ub f at h
        subst h
        simp [isTcColl] at tc
      have isT : isTmemOp ⟨pc, k⟩ = true := by
        have := (Lib.tcColl_event hX he nu).symm.trans tc
        rcases hpc2 with h | h <;> (subst h; simpa [Lib.dataPcs] using this)
      have ge := BarOrder.Handoff.countP_take_succ_ge (P := isTmemOp) (es := X.tr g) (i := j)
        (e := j' - 1) he isT (by omega)
      rw [Nat.sub_add_cancel (by omega)] at ge
      change tmemOps ((X.tr g).take j) + 1 ≤ tmemOps ((X.tr g).take j') at ge
      rcases hpc2 with h | h <;> rcases hpc2' with h' | h' <;> simp [h, h'] at tm tm' pcs pcs' <;>
        omega
    · have := Softmax.Export.time_coll (hpc' ▸ hl)
      rw [siteTime_soft]
      omega
    · have := Epilogue.Export.time_fin d
      rw [siteTime_epi]
      omega
  · exact soft (.inl ⟨_, _, _, _, rfl⟩)
  · exact soft (.inr ⟨_, _, _, _, rfl⟩)
/-- **A lane waiting at a collective `tcgen05` event steps** when its warp-mates are no later. -/
public theorem tc_steps {m X g} (hp : Pre Q L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hmax : Maximal L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hlag : ∀ {g h j k}, g < L.threads → h < L.threads → SameWarp L g h → X.TcK (g, j) k →
      (X.tr h).countP isTcColl ≤ k →
        threadTime (scheduleV Q L) X h ≤ timeAt (scheduleV Q L) X g j)
    (hafter : ∀ {g j k}, g < L.threads → X.TcK (g, j) k →
      timeAt (scheduleV Q L) X g j < timeAt (scheduleV Q L) X g (j + 1))
    (hpd : V5.Frame.Pending L X g) (hrel : ¬ Step.Released L X g)
    (hw : V5.Progress.TcWait L X g) :
    V5.Progress.Steps (scheduleV Q L) m X (.thread g) :=
  tc_stepsV (M := scheduleV Q L) (fun _ hg => thread_sound hp hg) hs
    (fun h k hh => tracked_ne hf hh k)
    (fun {g h j k d} hg hh sw hk hd hle => by
      have := hlag hg hh sw hk hle
      rw [time_at hd] at this
      exact this)
    (fun {g j k d} hg hk hd => by
      rcases h1 : V5.Frame.stateAt (thread Q L) X g (j + 1) with _ | _ | d'
      · exact .inr h1
      · exact absurd h1 (tracked_ne hf hg _)
      · refine .inl ⟨d', h1, ?_⟩
        have := hafter hg hk
        rw [time_at hd, time_at h1] at this
        exact this)
    hmax hpd hrel hw
end PTX.Kernels.InklingRelDecode.Proof.Export

end
end

/-! ## Common.ScriptFacts -/

section

public section

/-! # The facts of a state against a warp's script

`ScriptFacts cn slot c pc clk`: a state with pc `pc` and clock `clk` at script position `c` is at a
collective exactly when the script has its pc at `c`, the time of a collective is its slot, and any
other state is earlier than every later slot. A worker's startup states have them for any script
that begins with the startup's shuffle. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

@[expose] def ScriptFacts (cn : Nat → Option Nat) (slot : Nat → Nat) (c pc clk : Nat) : Prop :=
  (isWarpAt pc = true ↔ cn c = some pc) ∧ (isWarpAt pc = true → clk = slot c) ∧
  (isWarpAt pc = false → ∀ n, (cn n).isSome = true → c ≤ n → clk < slot n)

/-- **The startup states** of a script that begins with the shuffle at slot 24 and whose later
slots are past the startup's clocks. -/
theorem start_script {cn : Nat → Option Nat} {slot : Nat → Nat} (h0 : cn 0 = some 17)
    (s0 : slot 0 = 24) (big : ∀ n, 1 ≤ n → 100 ≤ slot n)
    (h1 : ∀ r : Startup.Entry, cn 1 ≠ some r.pc) (s : Startup.Site) :
    ScriptFacts cn slot (startCount s) s.pc (startClock s) := by
  have wi : isWarpAt s.pc = true ↔ s = .shfl := by
    cases s <;> simp only [Startup.Site.pc, reduceCtorEq, iff_false, iff_true] <;>
      first | decide +kernel | (rename_i r; cases r <;> simp [Startup.Entry.pc] <;> decide +kernel)
  by_cases e : s = .shfl
  · subst e
    refine ⟨?_, fun _ => by simp [startCount, startClock, s0], fun h => ?_⟩
    · simp [startCount, h0, Startup.Site.pc]; decide +kernel
    · exact absurd (wi.mpr rfl) (by simp [h])
  · have hf : isWarpAt s.pc = false := by
      cases h : isWarpAt s.pc
      · rfl
      · exact absurd (wi.mp h) e
    refine ⟨?_, fun h => absurd (wi.mp h) e, fun _ n hn hle => ?_⟩
    · rw [hf]
      simp only [Bool.false_eq_true, false_iff]
      rcases s with _ | _ | _ | _ | _ | _ | _ | r
      · simp [startCount, h0, Startup.Site.pc]
      · simp [startCount, h0, Startup.Site.pc]
      · simp [startCount, h0, Startup.Site.pc]
      · simp [startCount, h0, Startup.Site.pc]
      · simp [startCount, h0, Startup.Site.pc]
      · simp [startCount, h0, Startup.Site.pc]
      · exact absurd rfl e
      · exact h1 r
    · have clk : startClock s < 24 ∨ ∃ r, s = .enter r := by
        cases s <;> first | exact absurd rfl e | exact .inr ⟨_, rfl⟩ | (left; simp [startClock])
      rcases clk with c | ⟨r, rfl⟩
      · have c0 : startCount s = 0 := by cases s <;> simp_all [startCount, startClock]
        by_cases n0 : n = 0
        · subst n0; omega
        · have := big n (by omega); omega
      · have := big n (by simpa [startCount] using hle)
        simp only [startClock]; omega

/-- No startup site is at the exit pc. -/
theorem start_pc_ne (s : Startup.Site) : s.pc ≠ 2855 := by
  rcases s with _ | _ | _ | _ | _ | _ | _ | r
  any_goals simp [Startup.Site.pc]
  cases r <;> simp [Startup.Entry.pc]

/-- A dispatch state at the exit pc is in a later round. -/
theorem dispatch_ret_round {dd : Dispatch.D} (al : Dispatch.Allowed dd)
    (h : dd.site.pc = 2855) : dd.round ≠ 0 := by
  obtain ⟨s, r⟩ := dd
  rintro rfl
  cases s <;> simp_all [Dispatch.Allowed, Dispatch.round0, Dispatch.round1, Dispatch.Site.pc]

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.PreElect -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

@[expose] def dispatchBefore (s : Dispatch.D) : Prop :=
  s.round=0 ∧ (s.site=.head ∨ s.site=.sync ∨ s.site=.read)

private def preWorker {Q L g w x} : (workerCode5 Q L g w x).D → Prop
  | .inl s => dispatchBefore s
  | .inr ⟨.loader _,_⟩ => True
  | .inr ⟨.mma _,_⟩ => False

private def beforeVote {Q L g} : (thread Q L g).D → Prop
  | (.inr ⟨.inl (.dispatch _ _),s⟩,n) => n .elect=0 → preWorker s
  | _ => True

private theorem on_start {Q L g} (s : Startup.D) (n : Cls → Nat) :
    beforeVote (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s,n) := by
  obtain ⟨site,t,x,w⟩ := s
  cases site <;> try trivial
  rename_i r
  cases r <;> first | trivial | exact fun _ => ⟨rfl,.inl rfl⟩

private theorem first_dispatch {Q L m X g k w x d n e dn} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (words : RoleBytes L X) (warp : g%L.block/32=6)
    (he : X.get (g,k)=some e) (hs : V5.Frame.stateAt (thread Q L) X g k =
      some (some (.inr ⟨.inl (.dispatch w x),.inl d⟩,n))) (early : dispatchBefore d)
    (step : Dispatch.next L g d e=some (some dn)) :
    preWorker (V5.SiteMachine.enter (dispatchHead5 Q L g w x)
      (workerFrag5 Q L g w x) workerEntry dn) := by
  obtain ⟨s,r⟩ := d
  obtain ⟨rfl,h|h|h⟩ := early
  · cases h; cases step; exact ⟨rfl,.inr (.inl rfl)⟩
  · cases h; cases step; exact ⟨rfl,.inr (.inr rfl)⟩
  · cases h
    simp only [Dispatch.next] at step
    split at step <;> try contradiction
    rename_i a bs kind
    have bytes := dispatch_bytes hp hX words he hs rfl kind
    rw [warp] at bytes
    have target : Dispatch.readTarget bs=some .loaderEntry :=
      bytes ▸ Dispatch.role_target (2 : Fin 4) true
    rw [target] at step
    cases step; trivial

theorem loader_before_vote {Q L m X g j w x d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (warp : g%L.block/32=6) (work : Iface.preloadCount Q L (g/L.block)<Lib.blocksOf Q L (g/L.block))
    (bound : j≤(X.tr g).length) (hs : V5.Frame.stateAt (thread Q L) X g j =
      some (some (.inr ⟨.inl (.dispatch w x),.inl d⟩,n))) (nu : NoUbBefore X g j)
    (noVote : n .elect=0) : dispatchBefore d := by
  have h : beforeVote (Q := Q) (L := L) (g := g) (.inr ⟨.inl (.dispatch w x),.inl d⟩,n) := by
    apply reference_induction beforeVote _ _ bound hs (prefix_ub_zero hs nu)
    · apply on_start
    · rintro k ⟨s,c⟩ ev ⟨sn,cn⟩ he prev hu ih move
      obtain ⟨sub,count⟩ := thread_counted_next move
      change cn=V5.SiteMachine.bump cls c ev at count
      subst cn
      rcases s with s|⟨r,s⟩
      · obtain ⟨_,_,rfl⟩ := thread_start_next sub
        apply on_start
      · obtain ⟨_,step,rfl⟩ := thread_role_next sub
        rcases r with (r|r)
        · cases r with
          | prologue => trivial
          | dispatch w x =>
            intro clear
            have vote : c .elect=0 := Nat.eq_zero_of_add_eq_zero_right clear
            have old := ih vote
            rcases s with s|⟨i,s⟩
            · change (Dispatch.next L g s ev).map _ = _ at step
              obtain ⟨_,go,h⟩ := Option.map_eq_some_iff.mp step
              obtain ⟨sn,rfl,rfl⟩ := Option.map_eq_some_iff.mp h
              exact first_dispatch hp hX words warp he prev old go
            · cases i with
              | mma => exact False.elim old
              | loader r =>
                change (Loader.next L g s ev).map _ = _ at step
                obtain ⟨_,go,h⟩ := Option.map_eq_some_iff.mp step
                obtain ⟨sn,rfl,rfl⟩ := Option.map_eq_some_iff.mp h
                have hg := lt_of_get hX he
                have clean := noUbBefore_of_get hX he
                obtain ⟨_,ref,ord,_⟩ := (reached_table hf hg clean prev).2
                have bal := loader_balance hp hX hf hg warp clean prev
                rw [vote,Nat.zero_add,ord] at bal
                have active := (Loader.pre_elect_time work (Lib.blocksOf_lt hp hg) ref bal).2
                have stay : sn.site≠.dispatch := fun back => active (Loader.before_dispatch go back)
                simp only [V5.SiteMachine.backEnter,workerBack5,stay,↓reduceIte]
                trivial
        · trivial
  exact h noVote

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.Export.BarAfter -/

section

public section

/-! # After a barrier-0 event the lane's clock is later -/

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.V5.Progress

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **After a barrier-0 event the lane's clock is later.** -/
public theorem bar0_after {j pc cnt md} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, j) = some ⟨pc, .bar 0 cnt md⟩) :
    timeAt (scheduleV Q L) X g j < timeAt (scheduleV Q L) X g (j + 1) := by
  have hg := V5.Frame.lt_of_get hX he
  have nub := Frame5.noUbBefore_of_get hX he
  have nu : ∀ f, (⟨pc, .bar 0 cnt md⟩ : Event).kind ≠ .ub f := by simp
  obtain ⟨s, hs, -⟩ := Frame5.good_stateU (fun g h => thread_sound hp h) hX he
    (fun _ f h => nu f (congrArg Event.kind h)) (hf g hg j)
  have hpc : pc = (thread Q L g).pc s :=
    Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs nu
  have site : (thread Q L g).pc s ∈ BarRow.fullZeroSites ++ BarRow.halfZeroSites := by
    obtain ⟨_, one | full | half⟩ := Lib.recorded_bar hX hp.block he
    · cases one.1
    · exact hpc ▸ List.mem_append_left _ full.2.2
    · exact hpc ▸ List.mem_append_right _ half.2.2
  have tab := reached_table hf hg nub hs
  rw [time_at hs]
  rcases h1 : V5.Frame.stateAt (thread Q L) X g (j + 1) with _ | _ | s1
  · rw [time_dead hs h1]; omega
  · exact absurd h1 ((hf g hg (j + 1)).1)
  · rw [time_at h1]
    exact TcState.zero_after tab (TcState.step_of he hs h1) site

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end

/-! ## Common.ClsBuild -/

section

public section

/-! # A warp's classification from the facts of its states

`warpCls_of` builds the `WarpCls` of a warp from a state-level fact `F x σ c` (the state `σ`
of lane `x` has made `c` collectives, as far as the role says), the three consequences of it for
the state (`state`), the script's rising slots, the exit and the two release facts. What is the
same for every warp is here: that a collective event is fired from a state at a collective and
that the exit is at pc 2855. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A blocking event leaves a state that is at no collective. -/
theorem Lib.not_coll {g} {e : Event} {σ0 : ((scheduleV Q L).code g).D}
    (hb : e.pc ∈ Lib.blockPcs) (hpc : e.pc = ((scheduleV Q L).code g).pc σ0) :
    ¬ CollAt Q L g σ0 := fun ⟨ins, hc, hk⟩ => by
  have := Lib.blockPcs_not_warp e.pc hb
  rw [hpc, hc] at this
  simp [hk] at this

/-- A state is read at a position no later than the lane's trace. -/
theorem clip_state {C : (g : Nat) → V5.SiteMachine .deferred kernel Assumptions.all L g}
    {x k : Nat} {σ : (C x).D} (hs : V5.Frame.stateAt C X x k = some (some σ)) :
    ∃ k' ≤ (X.tr x).length, V5.Frame.stateAt C X x k' = some (some σ) ∧
      collCount X x k' = collCount X x k := by
  by_cases h : k ≤ (X.tr x).length
  · exact ⟨k, h, hs, rfl⟩
  · have h' : (X.tr x).length ≤ k := by omega
    exact ⟨_, le_rfl, (V5.Frame.stateAt_of_le h').symm.trans hs, by
      simp only [collCount, List.take_of_length_le h', List.take_length]⟩

theorem collAt_iff_warp {x} {σ : ((scheduleV Q L).code x).D} :
    CollAt Q L x σ ↔ isWarpAt (((scheduleV Q L).code x).pc σ) = true := by
  unfold CollAt isWarpAt
  cases h : kernel.code[((scheduleV Q L).code x).pc σ]? <;> simp

/-- A warp collective event is fired from a state at a warp instruction. -/
theorem coll_isP {x k e} {σ : ((scheduleV Q L).code x).D} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (hs : V5.Frame.stateAt (scheduleV Q L).code X x k = some (some σ))
    (he : X.get (x, k) = some e) (hc : V5.Progress.isWarpColl e = true) : CollAt Q L x σ := by
  have hu : ∀ f, e.kind ≠ .ub f := fun f hf => by
    obtain ⟨pc, kd⟩ := e
    simp only at hf
    subst hf
    simp [V5.Progress.isWarpColl] at hc
  obtain ⟨t, ins, o, -, -, hins, hf⟩ :=
    Frame5.fired_siteU (C := thread Q L) (fun _ hg => thread_sound hp hg) hX he hs hu
  exact ⟨ins, hins, coll_warp_op hf hc⟩

/-- An exit event is fired from a state at pc 2855. -/
theorem exit_state_pc {x k pc} {σ : ((scheduleV Q L).code x).D} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (hs : V5.Frame.stateAt (scheduleV Q L).code X x k = some (some σ))
    (he : X.get (x, k) = some ⟨pc, .exit⟩) : ((scheduleV Q L).code x).pc σ = 2855 := by
  obtain ⟨t, ins, o, -, -, hins, hf⟩ :=
    Frame5.fired_siteU (C := thread Q L) (fun _ hg => thread_sound hp hg) hX he hs
        (fun _ => nofun)
  have := Lib.ret_pc' hins hf rfl
  simp only [Lib.retPcs, List.mem_singleton] at this
  exact this

/-- **The classification of a warp** from the facts of its states. -/
theorem warpCls_of {P : Nat → Prop} {F : ∀ x, ((scheduleV Q L).code x).D → Nat → Prop}
    {cn : Nat → Option Nat} {slot : Nat → Nat} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (state : ∀ {x σ c}, F x σ c →
      (CollAt Q L x σ ↔ cn c = some (((scheduleV Q L).code x).pc σ)) ∧
      (CollAt Q L x σ → (scheduleV Q L).time x σ = slot c) ∧
      (¬ CollAt Q L x σ → ∀ n, (cn n).isSome = true → c ≤ n →
        (scheduleV Q L).time x σ < slot n))
    (count : ∀ {x k σ}, P x → V5.Frame.stateAt (scheduleV Q L).code X x k = some (some σ) →
      F x σ (collCount X x k))
    (mono : ∀ {a b}, a < b → (cn b).isSome = true → slot a < slot b)
    (exit : ∀ {x σ c}, F x σ c → ((scheduleV Q L).code x).pc σ = 2855 →
      ∀ n, (cn n).isSome = true → n < c)
    (released : WarpRel Q L m X P) (dead : WarpDead Q L X P) :
    WarpCls (scheduleV Q L) m X P (CollAt Q L) cn slot where
  at_ hP hs := (state (count hP hs)).1
  isP _ hs he hc := coll_isP hp hX hs he hc
  slot_mono := mono
  time_at hP hs hat := (state (count hP hs)).2.1 hat
  time_lt hP hs hn := (state (count hP hs)).2.2 hn
  exit hP hs he := exit (count hP hs) (exit_state_pc hp hX hs he)
  released {x y σ σ'} hx hy hsw hσ hcx hσ' hcy hn hrel :=
    released hx hy hsw hσ hcx hσ' hcy hn (fun k {σ0} _ hs0 hnc => by
      have e : collCount X x (X.tr x).length = collCount X y (X.tr y).length := by
        simp only [collCount, List.take_length]
        exact hn.symm
      have hle : collCount X y k ≤ collCount X y (X.tr y).length :=
        (List.take_sublist _ _).countP_le.trans (by simp [collCount, List.take_length])
      rw [(state (count hx hσ)).2.1 hcx, e]
      exact (state (count hy hs0)).2.2 hnc _ (by rw [(state (count hy hσ')).1.mp hcy]; rfl) hle)
      hrel
  dead := dead

/-- **The classification of a warp** from the script facts of its states: at every state the lane
has the facts of `ScriptFacts` at the collectives it has made, and a state at the exit pc is past
the script. -/
theorem warpCls_script {P : Nat → Prop} {cn : Nat → Option Nat} {slot : Nat → Nat}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (count : ∀ {x k σ}, P x → k ≤ (X.tr x).length →
      V5.Frame.stateAt (scheduleV Q L).code X x k = some (some σ) →
      ScriptFacts cn slot (collCount X x k) (((scheduleV Q L).code x).pc σ)
        ((scheduleV Q L).time x σ) ∧
      (((scheduleV Q L).code x).pc σ = 2855 → ∀ n, (cn n).isSome = true →
        n < collCount X x k))
    (mono : ∀ {a b}, a < b → (cn b).isSome = true → slot a < slot b)
    (released : WarpRel Q L m X P) (dead : WarpDead Q L X P) :
    WarpCls (scheduleV Q L) m X P (CollAt Q L) cn slot := by
  refine warpCls_of (F := fun x σ c => ScriptFacts cn slot c (((scheduleV Q L).code x).pc σ)
    ((scheduleV Q L).time x σ) ∧ (((scheduleV Q L).code x).pc σ = 2855 → ∀ n, (cn n).isSome = true →
      n < c)) hp hX ?_ ?_ mono ?_ released dead
  · intro x σ c ⟨⟨a, b, c'⟩, _⟩
    have ca : CollAt Q L x σ ↔ isWarpAt (((scheduleV Q L).code x).pc σ) = true := collAt_iff_warp
    refine ⟨ca.trans a, fun w => b (ca.mp w), fun w n hn hle => c' ?_ n hn hle⟩
    cases e : isWarpAt (((scheduleV Q L).code x).pc σ)
    · rfl
    · exact absurd (ca.mpr e) w
  · intro x k σ hx hs
    obtain ⟨k', hk', hs', hc'⟩ := clip_state hs
    have := count hx hk' hs'
    rw [hc'] at this
    exact this
  · intro x σ c ⟨_, h⟩ hpc
    exact h hpc

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.LoaderScript -/

section

public section

/-! # The collectives of the loader warp

The startup's shuffle, then nine collectives for each block of the loop: the ring barrier and the
four elections each with the barrier before it. `loaderCn lo hi n` is the pc of the `n`-th,
`loaderSlot lo hi n` its time. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

/-- The loader's collective sites of a block in order. -/
@[expose] def loaderSites : List Loader.Site :=
  [.readyBar, .warpBar 0, .elect 0, .warpBar 1, .elect 1, .warpBar 2, .elect 2, .warpBar 3,
    .elect 3]

@[expose] def loaderCn (lo hi n : Nat) : Option Nat :=
  if n = 0 then some 17 else if (n - 1) / 9 < hi - lo then
    some ((loaderSites[(n - 1) % 9]?.getD .dec).pc) else none

@[expose] def loaderSlot (lo n : Nat) : Nat :=
  if n = 0 then 24 else
    Loader.slotTime (lo + (n - 1) / 9) + (loaderSites[(n - 1) % 9]?.getD .dec).position

theorem loaderCn_at {lo hi b q : Nat} (hq : q < 9) (hb : b < hi - lo) :
    loaderCn lo hi (1 + 9 * b + q) = some ((loaderSites[q]?.getD .dec).pc) := by
  have h1 : (1 + 9 * b + q - 1) / 9 = b := by omega
  have h2 : (1 + 9 * b + q - 1) % 9 = q := by omega
  simp [loaderCn, h1, h2, hb]

theorem loaderSlot_at {lo b q : Nat} (hq : q < 9) :
    loaderSlot lo (1 + 9 * b + q) =
      Loader.slotTime (lo + b) + (loaderSites[q]?.getD .dec).position := by
  have h1 : (1 + 9 * b + q - 1) / 9 = b := by omega
  have h2 : (1 + 9 * b + q - 1) % 9 = q := by omega
  simp [loaderSlot, h1, h2]

/-- The script position inside a block of a site of the loop. -/
@[expose] def loopIdx (s : Loader.Site) : Nat := if s = .poll then 0 else 9 - Loader.remain s

/-- The static facts of a site of the loop against the block's nine collectives. -/
@[expose] def loopCheck (s : Loader.Site) : Bool :=
  (!s.coll || (decide (loopIdx s < 9) && loaderSites[loopIdx s]? == some s)) &&
  (s.coll || ((loaderSites[loopIdx s % 9]?.getD .dec).pc != s.pc &&
    (List.range 9).all fun q => decide (q < loopIdx s) ||
      decide (s.position < (loaderSites[q]?.getD .dec).position))) && decide (loopIdx s ≤ 9)

theorem loopCheck_all (s : Loader.Site) : loopCheck s = true := by
  cases s <;> first | decide +kernel | (rename_i p; revert p; decide +kernel) |
    (rename_i p b; revert p b; decide +kernel)

private theorem cn_some {lo hi b q x : Nat} (hq : q ≤ 9) (hb : b < hi - lo)
    (h : loaderCn lo hi (1 + 9 * b + q) = some x) : x = (loaderSites[q % 9]?.getD .dec).pc := by
  by_cases q9 : q < 9
  · rw [loaderCn_at q9 hb] at h
    rw [Nat.mod_eq_of_lt q9]
    exact (Option.some.inj h).symm
  · obtain rfl : q = 9 := by omega
    have e1 : 1 + 9 * b + 9 = 1 + 9 * (b + 1) + 0 := by omega
    rw [e1] at h
    by_cases hb1 : b + 1 < hi - lo
    · rw [loaderCn_at (by omega) hb1] at h
      exact (Option.some.inj h).symm
    · simp [loaderCn, hb1] at h

/-- **A site of the loop** at block `b` is at the script position of its collectives done. -/
theorem loop_facts {lo hi b : Nat} (hb : b < hi - lo) (s : Loader.Site) :
    ScriptFacts (loaderCn lo hi) (loaderSlot lo) (1 + 9 * b + loopIdx s) s.pc
      (Loader.slotTime (lo + b) + s.position) := by
  have chk := loopCheck_all s
  have wc := loader_coll s
  have pb := Loader.position_bound s
  simp only [loopCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_range] at chk
  obtain ⟨⟨c1, c2⟩, c3⟩ := chk
  by_cases hc : s.coll = true
  · obtain ⟨hq, hsite⟩ := c1.resolve_left (by simp [hc])
    rw [hc] at wc
    have hsite' : loaderSites[loopIdx s]?.getD .dec = s := by simp [hsite]
    refine ⟨?_, fun _ => ?_, fun h => absurd h (by simp [wc])⟩
    · rw [loaderCn_at hq hb, hsite']
      simp [wc]
    · rw [loaderSlot_at hq, hsite']
  · have hf : s.coll = false := by simpa using hc
    rw [hf] at wc
    obtain ⟨hne, hlt⟩ := c2.resolve_left (by simp [hf])
    refine ⟨?_, fun h => absurd h (by simp [wc]), fun _ n hn hle => ?_⟩
    · simp only [wc, Bool.false_eq_true, false_iff]
      intro h
      exact hne (cn_some c3 hb h).symm
    · have hn' : loaderCn lo hi n ≠ none := Option.isSome_iff_ne_none.mp hn
      have n1 : 1 ≤ n := by
        by_contra n0
        obtain rfl : n = 0 := by omega
        omega
      have hlt' : (n - 1) / 9 < hi - lo := by
        by_contra hge
        apply hn'
        simp [loaderCn, show ¬ n = 0 by omega, hge]
      have e : loaderSlot lo n = Loader.slotTime (lo + (n - 1) / 9) +
          (loaderSites[(n - 1) % 9]?.getD .dec).position := by
        simp [loaderSlot, show ¬ n = 0 by omega]
      rw [e]
      simp only [Loader.slotTime, Lib.Slots.frame, Lib.Slots.stride] at pb ⊢
      by_cases hsame : (n - 1) / 9 = b
      · have hq' : (n - 1) % 9 < 9 := Nat.mod_lt _ (by omega)
        have := hlt ((n - 1) % 9) hq'
        rw [hsame] at e ⊢
        have h2 : loopIdx s ≤ (n - 1) % 9 := by omega
        have := (hlt _ hq').resolve_left (by omega)
        omega
      · have : b + 1 ≤ (n - 1) / 9 := by omega
        have : 400 * (lo + b + 1) ≤ 400 * (lo + (n - 1) / 9) := by omega
        omega

theorem loader_remain_le (s : Loader.Site) : Loader.remain s ≤ 9 := by
  cases s <;> first | decide +kernel | (rename_i p; revert p; decide +kernel) |
    (rename_i p b; revert p b; decide +kernel)

theorem loaderSlot_big (lo : Nat) {n : Nat} (h : 1 ≤ n) : 1000 ≤ loaderSlot lo n := by
  have := Loader.position_bound (loaderSites[(n - 1) % 9]?.getD .dec)
  simp only [loaderSlot, show ¬ n = 0 by omega, ↓reduceIte, Loader.slotTime, Lib.Slots.frame]
  omega

theorem loaderCn_lt {lo hi n : Nat} (h : (loaderCn lo hi n).isSome = true) (h0 : n ≠ 0) :
    (n - 1) / 9 < hi - lo := by
  by_contra hge
  simp [loaderCn, h0, hge] at h

theorem loaderCn_one (lo hi : Nat) : ∀ x, loaderCn lo hi 1 = some x → x = 2377 := by
  intro x h
  by_cases hh : 0 < hi - lo
  · simpa [loaderCn, loaderSites, Loader.Site.pc, hh] using h.symm
  · simp [loaderCn, hh] at h

private theorem loop_time (d : Loader.D) (h : d.site.inLoop = true) :
    Loader.time d = Loader.slotTime (Loader.bits d.counter).toNat + d.site.position := by
  obtain ⟨s, i, n, a, b⟩ := d
  cases s <;> first | rfl | cases h

/-- A state outside the loop is at no collective and early, or past the script's end. -/
private theorem off_loop {lo hi c pc clk : Nat} (hpc : isWarpAt pc = false)
    (hne : ∀ x, loaderCn lo hi c = some x → x ≠ pc)
    (hlt : ∀ n, (loaderCn lo hi n).isSome = true → c ≤ n → clk < loaderSlot lo n) :
    ScriptFacts (loaderCn lo hi) (loaderSlot lo) c pc clk := by
  refine ⟨by simp only [hpc, Bool.false_eq_true, false_iff]; intro h; exact hne _ h rfl,
    fun h => by simp [hpc] at h, fun _ => hlt⟩

private theorem early_facts {lo hi : Nat} {n : Cls → Nat} (pc clk : Nat)
    (hpc : isWarpAt pc = false) (ne : pc ≠ 2377) (hc : clk < 1000) (e1 : n .coll = 1) :
    ScriptFacts (loaderCn lo hi) (loaderSlot lo) (n .coll) pc clk := by
  rw [e1]
  exact off_loop hpc (fun x h => by rw [loaderCn_one lo hi x h]; exact fun h => ne h.symm)
    (fun m _ le => by have := loaderSlot_big lo le; omega)

private theorem late_facts {lo hi : Nat} {n : Cls → Nat} (pc clk : Nat)
    (hpc : isWarpAt pc = false) (e1 : n .coll = 1 + 9 * (hi - lo)) :
    ScriptFacts (loaderCn lo hi) (loaderSlot lo) (n .coll) pc clk := by
  rw [e1]
  refine off_loop hpc (fun x h => ?_) (fun m hm le => ?_)
  · have := loaderCn_lt (n := 1 + 9 * (hi - lo)) (by rw [h]; rfl) (by omega)
    omega
  · have := loaderCn_lt hm (by omega)
    omega

/-- **A state of the loader's loops** against its script: the polls and the ledger give the
position, the reference the block. -/
theorem loader_site_facts {lo hi : Nat} {d : Loader.D} {n : Cls → Nat} (hh : hi < 2 ^ 31)
    (ref : Loader.Ref lo hi d) (poll : n (.poll 2374) = Loader.polls lo hi d)
    (cnt : n .coll + Loader.remain d.site = 1 + 9 * n (.poll 2374)) :
    ScriptFacts (loaderCn lo hi) (loaderSlot lo) (n .coll) d.site.pc (Loader.time d) := by
  have rl := loader_remain_le d.site
  by_cases hl : d.site.inLoop = true
  · obtain ⟨j, hlo, hjh, hc, -⟩ := Loader.ref_loop ref hl
    have hb : (Loader.bits d.counter).toNat = j := by
      rw [hc, Loader.bits_b32 (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have := loop_facts (lo := lo) (hi := hi) (b := j - lo) (by omega) d.site
    rw [loop_time d hl, hb]
    have e : lo + (j - lo) = j := by omega
    rw [e] at this
    have hp : Loader.polls lo hi d = (if d.site = .poll then 0 else 1) + (j - lo) := by
      obtain ⟨s, i, nn, a, b⟩ := d
      cases s <;> first | (simp [Loader.polls, hb]; done) | (simp [Loader.polls, hb]; omega) |
        exact absurd hl (by simp [Loader.Site.inLoop])
    have c2 : n .coll = 1 + 9 * (j - lo) + loopIdx d.site := by
      rw [poll, hp] at cnt
      by_cases hs : d.site = .poll
      · simp only [loopIdx, hs, ite_true] at cnt ⊢
        simp [Loader.remain, Loader.owed] at cnt
        omega
      · simp only [loopIdx, hs, ite_false] at cnt ⊢
        omega
    rw [c2]
    exact this
  · have early := early_facts (lo := lo) (hi := hi) (n := n)
    have late := late_facts (lo := lo) (hi := hi) (n := n)
    have wf : isWarpAt d.site.pc = false := by
      rw [loader_coll]
      cases h : d.site <;> first | rfl |
        (rw [h] at hl; exact absurd hl (by simp [Loader.Site.inLoop]))
    obtain ⟨s, i, nn, a, b⟩ := d
    cases s <;> try simp only [Loader.polls, Loader.remain, Loader.owed] at poll cnt
    all_goals first
      | exact early _ _ wf (by simp [Loader.Site.pc])
          (by simp [Loader.time, Lib.Slots.enter, Lib.Slots.reuse])
          (by omega)
      | exact late _ _ wf (by omega)
      | exact absurd hl (by simp [Loader.Site.inLoop])

/-- **A dispatch state of the loader's warp** against its script. -/
theorem loader_dispatch_facts {lo hi : Nat} {dd : Dispatch.D} {n : Cls → Nat} {clk : Nat}
    (ref : DispatchRef 6 lo hi dd n) (cnt : n .coll = 1 + 9 * n (.poll 2374))
    (hclk : dd.round = 0 → clk < 300) :
    ScriptFacts (loaderCn lo hi) (loaderSlot lo) (n .coll) dd.site.pc clk ∧
      (dd.site.pc = 2855 → ∀ j, (loaderCn lo hi j).isSome = true → j < n .coll) := by
  have ok : ∀ s : Dispatch.Site, isWarpAt s.pc = false ∧ s.pc ≠ 2377 := fun s => by
    cases s <;> decide +kernel
  obtain ⟨al, -, r0, r1⟩ := ref
  refine ⟨?_, fun h j hj => ?_⟩
  · by_cases h : dd.round = 0
    · exact early_facts _ _ (ok _).1 (ok _).2 (by have := hclk h; omega)
        (by rw [cnt, (r0 h).1])
    · exact late_facts _ _ (ok _).1 (by rw [cnt, (r1 h).1 rfl])
  · rw [cnt, (r1 (dispatch_ret_round al h)).1 rfl]
    by_cases j0 : j = 0
    · omega
    · have := loaderCn_lt hj j0; omega

private theorem sites_mono : ∀ q < 9, ∀ q' < 9, q < q' →
    (loaderSites[q]?.getD .dec).position < (loaderSites[q']?.getD .dec).position := by
  decide +kernel

/-- The slots of the script rise. -/
theorem loaderSlot_mono (lo : Nat) {a b : Nat} (hab : a < b) :
    loaderSlot lo a < loaderSlot lo b := by
  have pb := Loader.position_bound (loaderSites[(b - 1) % 9]?.getD .dec)
  have pa := Loader.position_bound (loaderSites[(a - 1) % 9]?.getD .dec)
  by_cases a0 : a = 0
  · subst a0
    have := loaderSlot_big lo (show 1 ≤ b by omega)
    rw [show loaderSlot lo 0 = 24 by simp [loaderSlot]]
    omega
  · simp only [loaderSlot, a0, show ¬ b = 0 by omega, ↓reduceIte, Loader.slotTime,
      Lib.Slots.frame, Lib.Slots.stride]
    by_cases hs : (a - 1) / 9 = (b - 1) / 9
    · rw [hs]
      have := sites_mono ((a - 1) % 9) (Nat.mod_lt _ (by omega)) ((b - 1) % 9)
        (Nat.mod_lt _ (by omega)) (by omega)
      omega
    · have : (a - 1) / 9 + 1 ≤ (b - 1) / 9 := by omega
      have : 400 * (lo + ((a - 1) / 9 + 1)) ≤ 400 * (lo + (b - 1) / 9) := by omega
      omega

theorem loader_pc_ne (s : Loader.Site) : s.pc ≠ 2855 := by
  cases s <;> first | decide +kernel | (rename_i p; revert p; decide +kernel) |
    (rename_i p b; revert p b; decide +kernel)

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.Deadline -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.V5.Progress

/-- A last live state gives the deadline. An observed terminal event charges one more
tick to its preceding state, which therefore needs a strict bound. -/
theorem deadline_of_states {Q L m X g bound} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hg : g<L.threads)
    (atState : ∀ {k st}, k≤(X.tr g).length → V5.Frame.stateAt (scheduleV Q L).code X g k=some
        (some st) →
      (scheduleV Q L).time g st≤bound ∧ ((scheduleV Q L).code g).pc st≠2855 ∧
        (k<(X.tr g).length → (scheduleV Q L).time g st<bound)) :
    threadTime (scheduleV Q L) X g≤bound ∧ ∀ k pc, X.get (g,k)≠some ⟨pc,.exit⟩ := by
  constructor
  · unfold threadTime
    split
    · rename_i st hs; have := (atState (by omega) hs).1; omega
    · omega
    · split
      · rename_i st hs
        by_cases z : (X.tr g).length=0
        · simp only [z,Nat.zero_sub,V5.Frame.stateAt_zero] at *
          simp_all
        · have := (atState (by omega) hs).2.2 (by omega)
          omega
      · omega
  · intro k pc he
    obtain ⟨st,hs,_⟩ := good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
      hX he (by simp) ⟨control_tracked hp hX g k hg,fun _ _ => trivial⟩
    have pcEq := event_pcU (fun g hg => thread_sound hp hg) hX he hs (by simp)
    obtain ⟨_,bad⟩|⟨_,_,_,_,code,fire⟩ := get_source hX he
    · cases bad
    exact (atState (List.getElem?_eq_some_iff.mp he).1.le hs).2.1
      (pcEq.symm.trans (List.mem_singleton.mp (Lib.ret_pc' code fire rfl)))

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.FinalProducer -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX.V5.Core (b32)
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

@[expose] def beforeFinalWorker {Q L g w x} : (workerCode5 Q L g w x).D → Prop
  | .inl d => dispatchBefore d
  | .inr ⟨.mma _,s⟩ => s.site.beforeFinal
  | .inr ⟨.loader _,_⟩ => False

@[expose] def beforeFinalIssue {Q L g} : (thread Q L g).D → Prop
  | (.inr ⟨.inl (.dispatch _ _),s⟩,_) => beforeFinalWorker s
  | _ => True

open PTX.Proof in
/-- The final commit of a native MMA state commits on `o_final` (`Mma.commit_shape` from the
commit register alone). -/
private theorem final_commit {Q L g m i t ins e o} (hp : Pre Q L m) (hg : g < L.threads)
    (hr : t.regs 572 = some (b32 (L.sharedBase + Iface.oFinal)))
    (hc : kernel.code[2553]? = some ins)
    (hf : Fires 2553 (eventTmpl Assumptions.all L g t ins.op) e o) :
    e.kind = .tc (.commit (Mma.CommitSite.final.spec L g i)) := by
  obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2553))
  have hbase := hp.sharedRange
  have hal := hp.sharedAlignment
  have hgrid : g / L.block < L.grid :=
    Nat.div_lt_of_lt_mul (by simpa [Launch.threads, Nat.mul_comm] using hg)
  have hn : g / L.block < L.nclusters := hp.nclusters ▸ hgrid
  have hplaces : ∀ k, (L.clusterPlaces k).shape = ⟨1,1,1⟩ := by
    intro k
    rw [hp.clusterPlaces, hp.clusterNctaid]
    rfl
  have ht := V5.Core.tc_commit (group := .one) hr
    (by unfold sharedBytes at hbase; unfold Iface.oFinal; omega)
    (by unfold Iface.oFinal; omega) hg (s := Mma.CommitSite.final.spec L g i) (by
      simp [TcCommit.resolve, Mma.CommitSite.spec, Mma.CommitSite.offset,
        Launch.rankOfCta_unit hplaces hn, Launch.clusterOfCta_unit hplaces hn,
        Launch.clusterStart_unit hplaces, Launch.clusterSizeOf_unit hplaces,
        hp.launchValid.1, hgrid])
  change Fires 2553 (tcCommitTmpl L g t (.tcCommit .one 572 0 none)) e o at hf
  rw [ht] at hf
  exact congrArg Event.kind hf.1

private theorem entered_FinalProducer {Q L g} (s : Startup.D) (n : Cls → Nat) :
    beforeFinalIssue (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s,n) := by
  obtain ⟨site,t,x,w⟩ := s
  cases site <;> try trivial
  rename_i r
  cases r <;> first | trivial | exact ⟨rfl,.inl rfl⟩

private theorem dispatch_step_FinalProducer {Q L m X g k w x d n e dn} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (words : RoleBytes L X) (warp : g%L.block/32=7)
    (he : X.get (g,k)=some e) (hs : V5.Frame.stateAt (thread Q L) X g k =
      some (some (.inr ⟨.inl (.dispatch w x),.inl d⟩,n))) (early : dispatchBefore d)
    (step : Dispatch.next L g d e=some (some dn)) :
    beforeFinalWorker (V5.SiteMachine.enter (dispatchHead5 Q L g w x)
      (workerFrag5 Q L g w x) workerEntry dn) := by
  obtain ⟨s,r⟩ := d
  obtain ⟨rfl,h|h|h⟩ := early
  · cases h; cases step; exact ⟨rfl,.inr (.inl rfl)⟩
  · cases h; cases step; exact ⟨rfl,.inr (.inr rfl)⟩
  · cases h
    simp only [Dispatch.next] at step
    split at step <;> try contradiction
    rename_i a bs kind
    have bytes := dispatch_bytes hp hX words he hs rfl kind
    rw [warp] at bytes
    rw [show Dispatch.readTarget bs=some .mmaEntry from bytes ▸ Dispatch.role_target (3 : Fin 4)
      true] at step
    cases step; rfl

theorem before_final_issue {Q L m X g j st} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (words : RoleBytes L X)
    (warp : g%L.block/32=7) (wins : ElectLead L g (X.tr g))
    (missing : ∀ i sp, X.get (g,i)≠some ⟨2553,.tc (.commit sp)⟩)
    (bound : j≤(X.tr g).length) (hs : V5.Frame.stateAt (thread Q L) X g j=some (some st))
    (nu : NoUbBefore X g j) : beforeFinalIssue st := by
  apply reference_induction beforeFinalIssue _ _ bound hs (prefix_ub_zero hs nu)
  · apply entered_FinalProducer
  · rintro k ⟨s,c⟩ ev ⟨sn,cn⟩ he prev hu old move
    obtain ⟨sub,_⟩ := thread_counted_next move
    rcases s with s|⟨r,s⟩
    · obtain ⟨_,_,rfl⟩ := thread_start_next sub
      apply entered_FinalProducer
    · obtain ⟨_,step,rfl⟩ := thread_role_next sub
      rcases r with (r|r)
      · cases r with
        | prologue => trivial
        | dispatch w x =>
          rcases s with s|⟨i,s⟩
          · change (Dispatch.next L g s ev).map _ = _ at step
            obtain ⟨_,go,h⟩ := Option.map_eq_some_iff.mp step
            obtain ⟨sn,rfl,rfl⟩ := Option.map_eq_some_iff.mp h
            exact dispatch_step_FinalProducer hp hX words warp he prev old go
          · cases i with
            | loader => exact False.elim old
            | mma r =>
              change (Mma.next L g s ev).map _ = _ at step
              obtain ⟨_,go,h⟩ := Option.map_eq_some_iff.mp step
              obtain ⟨sn,rfl,rfl⟩ := Option.map_eq_some_iff.mp h
              have nf : s.site≠.finCommit := by
                obtain ⟨site,i,v⟩ := s
                rintro rfl
                have pc := event_pcU (fun g hg => thread_sound hp hg) hX he prev hu
                obtain ⟨_,_,_,hat,_,hc,fire⟩ := thread_fired hp hX he prev hu
                obtain ⟨-,-,-,-,-,-,hr,-⟩ := hat
                rw [show Ref.Mma.regOFinal = 572 by kernel_rfl] at hr
                have kind := final_commit (i := i) hp (lt_of_get hX he) hr hc fire
                have eq : ev=⟨2553,.tc (.commit (Mma.CommitSite.final.spec L g i))⟩ := by
                  cases ev; congr 1
                exact missing k _ (eq ▸ he)
              have live := Mma.stays_before go old nf (wins ev (List.mem_of_getElem? he))
              have stay : sn.site≠.dispatch := fun eq => by rw [eq] at live; cases live
              simp only [V5.SiteMachine.backEnter,workerBack5,stay,↓reduceIte]
              exact live
      · trivial

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.IdleCls -/

section

public section

/-! # The classification of the idle warps

Warps 4 and 5 make one collective, the startup's shuffle: their script is `[17]`. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat}

/-- The idle warps' script: the startup's shuffle. -/
@[expose] def idleCn (n : Nat) : Option Nat := if n = 0 then some 17 else none

@[expose] def idleSlot (n : Nat) : Nat := 24 + 100 * n

private theorem idle_script (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hg : g < L.threads) (h6 : g % L.block / 32 ≠ 6)
    (h7 : g % L.block / 32 ≠ 7) (hw : 128 ≤ g % L.block) (hk : k ≤ (X.tr g).length)
    (nu : Frame5.NoUbBefore X g k) {σ : (thread Q L g).D}
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some σ)) :
    ScriptFacts idleCn idleSlot (σ.2 .coll) ((thread Q L g).pc σ) ((scheduleV Q L).time g σ) ∧
      ((thread Q L g).pc σ = 2855 → ∀ n, (idleCn n).isSome = true → n < σ.2 .coll) := by
  have inv := (reached_table hf hg nu hs).2
  rcases worker_lane hp hX hw hk hs with ⟨d, n, rfl⟩ | ⟨w, x, d, n, rfl⟩
  · have c := startup_coll_count hp hX hf hg nu hs
    have e : n .coll = startCount d.site := by rw [c]; cases d.site <;> rfl
    have t : (scheduleV Q L).time g ((.inl d, n) : (thread Q L g).D) = startClock d.site := by
      cases h : d.site <;> simp [scheduleV, siteClock, startupClock, startClock, h]
    refine ⟨?_, fun h => absurd h ?_⟩
    · rw [show ((.inl d, n) : (thread Q L g).D).2 .coll = n .coll from rfl, e, t]
      exact start_script (by simp [idleCn]) (by simp [idleSlot])
        (fun _ h => by simp only [idleSlot]; omega) (fun r h => by simp [idleCn] at h) d.site
    · exact start_pc_ne d.site
  rcases d with dd | ⟨i, s⟩
  · have cnt := idle_coll_count hp hX hf hg h6 h7 nu hs
    have ok : ∀ s : Dispatch.Site, isWarpAt s.pc = false := fun s => by
      cases s <;> decide +kernel
    change ScriptFacts idleCn idleSlot (n .coll) dd.site.pc _ ∧
      (dd.site.pc = 2855 → ∀ j, (idleCn j).isSome = true → j < n .coll)
    refine ⟨⟨?_, fun h => absurd h (by rw [ok]; simp), fun _ j hn hle => ?_⟩, fun _ j hn => ?_⟩
    · rw [ok, cnt]
      simp [idleCn]
    · rw [cnt] at hle
      simp [idleCn, show j ≠ 0 by omega] at hn
    · rw [cnt]
      by_cases j0 : j = 0
      · omega
      · simp [idleCn, j0] at hn
  · rcases i with r | r <;> exact absurd inv.1 (by omega)

/-- **The classification of an idle warp** (4 or 5). -/
theorem idle_cls (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (h6 : g % L.block / 32 ≠ 6) (h7 : g % L.block / 32 ≠ 7)
    (hw : 128 ≤ g % L.block) (nu : ∀ x, SameWarp L g x → NoUbLane X x)
    (released : WarpRel Q L m X (SameWarp L g)) (dead : WarpDead Q L X (SameWarp L g)) :
    WarpCls (scheduleV Q L) m X (SameWarp L g) (CollAt Q L) idleCn idleSlot := by
  refine warpCls_script hp hX ?_ (fun {a b} hab hb => ?_) released dead
  · intro x k σ hx hk hs
    have hxw : x % L.block / 32 = g % L.block / 32 := hx.2.symm
    have c : σ.2 .coll = collCount X x k := fcount hs .coll
    have := idle_script hp hX hf hx.1.2.1 (by omega) (by omega) (by omega) hk
      ((nu x hx).before k) (σ := σ) hs
    have hpc : (thread Q L x).pc σ = ((scheduleV Q L).code x).pc σ := rfl
    exact hpc ▸ (c ▸ this)
  · have : b ≠ 0 := by omega
    simp [idleCn, this] at hb

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.LoaderState -/

section

public section

/-! # The states of the loader's warp against its script

`loader_script`: a lane of warp 6 at any state has the facts of `ScriptFacts` for the loader's
script, at the number of collectives it has made: from the startup's count, the dispatch states'
(`loader_dispatch_count`) and the ledger of the loop's sites. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat}

/-- **A lane of the loader's warp** has the script's facts at its state, and is past the script
at the exit pc. -/
private theorem loader_script (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hg : g < L.threads) (hw : g % L.block / 32 = 6)
    (hk : k ≤ (X.tr g).length) (nu : Frame5.NoUbBefore X g k) {σ : (thread Q L g).D}
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some σ)) :
    ScriptFacts (loaderCn (Iface.preloadCount Q L (g / L.block)) (iterCount Q L (g / L.block)))
      (loaderSlot (Iface.preloadCount Q L (g / L.block))) (σ.2 .coll) ((thread Q L g).pc σ)
      ((scheduleV Q L).time g σ) ∧ ((thread Q L g).pc σ = 2855 → ∀ c,
      (loaderCn (Iface.preloadCount Q L (g / L.block)) (iterCount Q L (g / L.block)) c).isSome
        = true → c < σ.2 .coll) := by
  have bound : iterCount Q L (g / L.block) < 2 ^ 31 := Lib.blocksOf_lt hp hg
  rcases worker_lane hp hX (by omega) hk hs with ⟨d, n, rfl⟩ | ⟨w, x, d, n, rfl⟩
  · have e : n .coll = startCount d.site := by
      rw [startup_coll_count hp hX hf hg nu hs]; cases d.site <;> rfl
    have t : (scheduleV Q L).time g ((.inl d, n) : (thread Q L g).D) = startClock d.site := by
      cases h : d.site <;> simp [scheduleV, siteClock, startupClock, startClock, h]
    refine ⟨?_, fun h => absurd h (start_pc_ne d.site)⟩
    rw [show ((.inl d, n) : (thread Q L g).D).2 .coll = n .coll from rfl, e, t]
    exact start_script (by simp [loaderCn]) (by simp [loaderSlot])
      (fun _ h => by have := loaderSlot_big (Iface.preloadCount Q L (g / L.block)) h; omega)
      (fun r h => by
        have := loaderCn_one _ _ _ h
        cases r <;> simp [Startup.Entry.pc] at this) d.site
  have inv := (reached_table hf hg nu hs).2
  rcases d with dd | ⟨i, s⟩
  · have cnt := loader_dispatch_count hp hX hf hg hw nu hs
    change DispatchRef _ _ _ dd n at inv
    rw [show (g % L.block / 32) = 6 from hw] at inv
    refine loader_dispatch_facts inv cnt fun h => ?_
    obtain ⟨s, r⟩ := dd
    have busy := inv.2.1 (.inl rfl) h
    subst h
    rcases busy with rfl | rfl | rfl | rfl | rfl <;> simp [scheduleV, siteClock, workerClock,
      dispatchClock, Lib.Slots.enter, Lib.Slots.publish]
  · rcases i with r | r
    · obtain ⟨-, ref, poll, -⟩ := inv
      exact ⟨loader_site_facts bound ref poll (loader_coll_count hp hX hf hg hw nu hs),
        fun h => absurd h (loader_pc_ne _)⟩
    · exact absurd hw (by have := inv.1; omega)

/-- **The classification of the loader's warp.** -/
theorem loader_cls (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hw : g % L.block / 32 = 6)
    (nu : ∀ x, SameWarp L g x → NoUbLane X x)
    (released : WarpRel Q L m X (SameWarp L g)) (dead : WarpDead Q L X (SameWarp L g)) :
    WarpCls (scheduleV Q L) m X (SameWarp L g) (CollAt Q L)
      (loaderCn (Iface.preloadCount Q L (g / L.block)) (iterCount Q L (g / L.block)))
      (loaderSlot (Iface.preloadCount Q L (g / L.block))) := by
  refine warpCls_script hp hX ?_ (fun hab _ => loaderSlot_mono _ hab) released dead
  intro x k σ hx hk hs
  have e : x / L.block = g / L.block := hx.1.2.2.symm
  have hxw : x % L.block / 32 = 6 := by have := hx.2; omega
  have a := loader_script hp hX hf hx.1.2.1 hxw hk ((nu x hx).before k) (σ := σ) hs
  have c : σ.2 .coll = collCount X x k := fcount hs .coll
  have hpc : (thread Q L x).pc σ = ((scheduleV Q L).code x).pc σ := rfl
  exact hpc ▸ (e ▸ c ▸ a)

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.DataDeadline -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.V5.Progress

private def pendingData {Q L g} (P : Softmax.Control.D → Prop) : (thread Q L g).D → Prop
  | (.inr ⟨.inl (.prologue _),.inr ⟨_,.inl s⟩⟩,_) => P s
  | (.inr ⟨.inl (.prologue _),.inr ⟨_,.inr _⟩⟩,_) => False
  | _ => True

private theorem initial {Q L g P} (s : Startup.D) (n : Cls → Nat) :
    pendingData P (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred
      (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s,n) := by
  obtain ⟨s,t,x,w⟩ := s
  cases s <;> first | trivial | (rename_i r; cases r <;> trivial)

/-- Prior to a missing Softmax production, a data lane may still be running the
prologue. It can enter the epilogue only after leaving the producer invariant. -/
theorem data_deadline {Q L m X g bound} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hu : NoUbLane X g)
    (hg : g<L.threads) (dataLane : g%L.block<128) (large : 600<bound)
    (P : Softmax.Control.D → Prop) (start : P {})
    (clock : ∀ d, P d → Softmax.time d≤bound)
    (seen : ∀ {w ent d n k e}, X.get (g,k)=some e →
      V5.Frame.stateAt (thread Q L) X g k=some (some (softState w ent d n)) →
      P d → Softmax.time d≠bound)
    (next : ∀ {w ent d n k e dn}, X.get (g,k)=some e →
      V5.Frame.stateAt (thread Q L) X g k=some (some (softState w ent d n)) →
      P d → Softmax.Control.next ent L g d e=some (some dn) →
      P dn ∧ dn.site≠.epilogue) :
    threadTime (scheduleV Q L) X g≤bound ∧ ∀ k pc, X.get (g,k)≠some ⟨pc,.exit⟩ := by
  apply deadline_of_states hp hX hg
  intro k st hk hs
  have clean : NoUbBefore X g k := hu.before k
  have inv : pendingData P st := by
    apply reference_induction (pendingData P) _ _ hk hs (prefix_ub_zero hs clean)
    · apply initial
    · rintro j ⟨s,n⟩ e ⟨sn,nn⟩ he prev _ old move
      obtain ⟨sub,_⟩ := thread_counted_next move
      rcases s with s|⟨r,s⟩
      · obtain ⟨_,_,rfl⟩ := thread_start_next sub; apply initial
      obtain ⟨sn, step, rfl⟩ := thread_role_next sub
      rcases r with r|r
      · cases r with
        | dispatch => trivial
        | prologue w =>
          change (dataCode5 Q L g w).next s e = some (some sn) at step
          rcases s with d|⟨ent,d⟩
          · obtain ⟨_,_,rfl⟩ := T5.branch_inl_some step
            unfold V5.SiteMachine.enter
            split <;> first | exact start | trivial
          · obtain ⟨_,localStep,rfl⟩ := T5.branch_inr_some step
            rcases d with d|d
            · obtain ⟨dn,go,rfl⟩ := T5.branch_inl_some localStep
              obtain ⟨p,stay⟩ := next he prev old go
              simp only [V5.SiteMachine.enter,epiExit5,stay,↓reduceIte]
              exact p
            · exact False.elim old
      · trivial
  obtain ⟨s,n⟩ := st
  rcases s with s|⟨r,d⟩
  · obtain ⟨s,t,x,w⟩ := s
    change startupClock _≤bound ∧ s.pc≠2855 ∧ (_ → startupClock _<bound)
    cases s
    case' enter r => cases r
    all_goals exact ⟨by dsimp only [startupClock]; omega,by decide,
      by dsimp only [startupClock]; omega⟩
  rcases r with r|r
  · cases r with
    | dispatch => have := (worker_warp hp hX hk hs).1; omega
    | prologue w =>
      rcases d with d|⟨ent,d|d⟩
      · have cap : Prologue.time d < 600 := by
          have card : Prologue.allSites.length<500 := by decide +kernel
          have idx := List.idxOf_le_length (a := d.site) (l := Prologue.allSites)
          unfold Prologue.time Lib.Slots.prologue; omega
        have range := d.site.pc_range
        exact ⟨Nat.le_trans cap.le large.le,by change d.site.pc≠2855; omega,
          fun _ => cap.trans large⟩
      · have pc : d.site.pc≠2855 := by
          generalize d.site=s
          cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
        exact ⟨clock d inv,pc,fun lt => Nat.lt_of_le_of_ne (clock d inv)
          (seen (List.getElem?_eq_getElem lt) hs inv)⟩
      · exact False.elim inv
  · exact (launch_lane hp hX hk hs).elim

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.WorkerDeadline -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.V5.Progress

/-- A worker awaiting its issue is in the first dispatch or in its producer role. -/
private def pendingWorker (ld : Loader.D → Prop) (ma : Mma.D → Prop) {Q L g w x} :
    (workerCode5 Q L g w x).D → Prop
  | .inl d => dispatchBefore d
  | .inr ⟨.loader _,d⟩ => ld d
  | .inr ⟨.mma _,d⟩ => ma d

private def pendingIssue (ld : Loader.D → Prop) (ma : Mma.D → Prop) {Q L g} :
    (thread Q L g).D → Prop
  | (.inr ⟨.inl (.dispatch _ _),d⟩,_) => pendingWorker ld ma d
  | _ => True

private theorem entered_WorkerDeadline {ld ma Q L g} (s : Startup.D) (n : Cls → Nat) :
    pendingIssue ld ma (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred
      (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s,n) := by
  obtain ⟨s,t,x,w⟩ := s
  cases s <;> try trivial
  rename_i r
  cases r <;> first | trivial | exact ⟨rfl,.inl rfl⟩

private theorem first_WorkerDeadline {Q L m X g k w x d n e dn ld ma} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (words : RoleBytes L X)
    (workers : g%L.block/32=6 ∨ g%L.block/32=7)
    (startL : g%L.block/32=6 → ld {}) (startM : g%L.block/32=7 → ma {})
    (he : X.get (g,k)=some e) (hs : V5.Frame.stateAt (thread Q L) X g k =
      some (some (.inr ⟨.inl (.dispatch w x),.inl d⟩,n))) (early : dispatchBefore d)
    (step : Dispatch.next L g d e=some (some dn)) :
    pendingWorker ld ma (V5.SiteMachine.enter (dispatchHead5 Q L g w x)
      (workerFrag5 Q L g w x) workerEntry dn) := by
  obtain ⟨s,r⟩ := d
  obtain ⟨rfl,h|h|h⟩ := early
  · cases h; cases step; exact ⟨rfl,.inr (.inl rfl)⟩
  · cases h; cases step; exact ⟨rfl,.inr (.inr rfl)⟩
  · cases h
    simp only [Dispatch.next] at step
    split at step <;> try contradiction
    rename_i a bs kind
    have bytes := dispatch_bytes hp hX words he hs rfl kind
    rcases workers with warp|warp <;> rw [warp] at bytes
    · rw [show Dispatch.readTarget bs=some .loaderEntry from bytes ▸
        Dispatch.role_target (2 : Fin 4) true] at step
      cases step; exact startL warp
    · rw [show Dispatch.readTarget bs=some .mmaEntry from bytes ▸
        Dispatch.role_target (3 : Fin 4) true] at step
      cases step; exact startM warp

/-- A role proves preservation only on its own transitions. The final-state argument
covers startup, dispatch, the live end of the trace and an observed exit. -/
theorem worker_deadline {Q L m X g bound} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (words : RoleBytes L X) (hu : NoUbLane X g)
    (hg : g<L.threads) (workers : g%L.block/32=6 ∨ g%L.block/32=7) (large : 284<bound)
    (ld : Loader.D → Prop) (ma : Mma.D → Prop)
    (startL : g%L.block/32=6 → ld {}) (startM : g%L.block/32=7 → ma {})
    (clockL : ∀ d, ld d → Loader.time d≤bound) (clockM : ∀ d, ma d → Mma.time d≤bound)
    (seenL : ∀ {w x r d n k e}, X.get (g,k)=some e →
      V5.Frame.stateAt (thread Q L) X g k=some (some (workerState w x (.loader r) d n)) →
      ld d → Loader.time d≠bound)
    (seenM : ∀ {w x r d n k e}, X.get (g,k)=some e →
      V5.Frame.stateAt (thread Q L) X g k=some (some (workerState w x (.mma r) d n)) →
      ma d → Mma.time d≠bound)
    (stepL : ∀ {w x r d n k e dn}, X.get (g,k)=some e →
      V5.Frame.stateAt (thread Q L) X g k=some (some (workerState w x (.loader r) d n)) →
      (∀ f, e.kind≠.ub f) → ld d → Loader.next L g d e=some (some dn) →
      ld dn ∧ dn.site≠.dispatch)
    (stepM : ∀ {w x r d n k e dn}, X.get (g,k)=some e →
      V5.Frame.stateAt (thread Q L) X g k=some (some (workerState w x (.mma r) d n)) →
      (∀ f, e.kind≠.ub f) → ma d → Mma.next L g d e=some (some dn) →
      ma dn ∧ dn.site≠.dispatch) :
    threadTime (scheduleV Q L) X g≤bound ∧ ∀ k pc, X.get (g,k)≠some ⟨pc,.exit⟩ := by
  have clean (j : Nat) : NoUbBefore X g j := hu.before j
  have atState {k st} (hk : k≤(X.tr g).length) (hs : V5.Frame.stateAt (thread Q L) X g k=some
      (some st)) :
      (scheduleV Q L).time g st≤bound ∧ (thread Q L g).pc st≠2855 ∧
        (k<(X.tr g).length → (scheduleV Q L).time g st<bound) := by
    have inv : pendingIssue ld ma st := by
      apply reference_induction (pendingIssue ld ma) _ _ hk hs (prefix_ub_zero hs (clean k))
      · apply entered_WorkerDeadline
      · rintro j ⟨s,n⟩ e ⟨sn,nn⟩ he prev nu old move
        obtain ⟨sub,_⟩ := thread_counted_next move
        rcases s with s|⟨r,s⟩
        · obtain ⟨_,_,rfl⟩ := thread_start_next sub; apply entered_WorkerDeadline
        · obtain ⟨_,step,rfl⟩ := thread_role_next sub
          rcases r with (r|r)
          · cases r with
            | prologue => trivial
            | dispatch w x =>
              rcases s with d|⟨i,d⟩
              · obtain ⟨_,go,h⟩ := Option.map_eq_some_iff.mp step
                obtain ⟨dn,rfl,rfl⟩ := Option.map_eq_some_iff.mp h
                exact first_WorkerDeadline hp hX words workers startL startM he prev old go
              · cases i <;> obtain ⟨_,go,h⟩ := Option.map_eq_some_iff.mp step
                all_goals obtain ⟨dn,rfl,rfl⟩ := Option.map_eq_some_iff.mp h
                case loader =>
                  obtain ⟨next,stay⟩ := stepL he prev nu old go
                  simp only [V5.SiteMachine.backEnter,workerBack5,stay,↓reduceIte]; exact next
                case mma =>
                  obtain ⟨next,stay⟩ := stepM he prev nu old go
                  simp only [V5.SiteMachine.backEnter,workerBack5,stay,↓reduceIte]; exact next
          · trivial
    obtain ⟨s,n⟩ := st
    rcases s with s|⟨r,d⟩
    · obtain ⟨s,t,x,w⟩ := s
      change startupClock _≤bound ∧ s.pc≠2855 ∧ (_ → startupClock _<bound)
      cases s
      case' enter r => cases r
      all_goals exact ⟨by dsimp only [startupClock]; omega,by decide,
        by dsimp only [startupClock]; omega⟩
    · rcases r with (r|r)
      · cases r with
        | prologue => have low := data_warp hp hX hk hs; omega
        | dispatch w x =>
          rcases d with s|⟨i,s⟩
          · obtain ⟨s,r⟩ := s
            obtain ⟨rfl,h|h|h⟩ := inv <;> cases h
            all_goals refine ⟨?_,?_,?_⟩
            all_goals first | (change (2337:Nat)≠2855; decide) | (change (2338:Nat)≠2855; decide) |
              (change (2340:Nat)≠2855; decide) |
              (simp only [scheduleV,siteClock,workerClock,dispatchClock,Lib.Slots.publish,
                ite_true]; omega)
          · cases i
            case loader =>
              refine ⟨clockL s inv,?_,fun len => ?_⟩
              · change s.site.pc≠2855
                generalize s.site=z
                cases z <;> repeat' first | decide +kernel | (rename_i j; revert j)
              · exact Nat.lt_of_le_of_ne (clockL s inv)
                  (seenL (List.getElem?_eq_getElem len) hs inv)
            case mma =>
              refine ⟨clockM s inv,?_,fun len => ?_⟩
              · change s.site.pc≠2855
                generalize s.site=z
                cases z <;> repeat' first | decide +kernel | (rename_i j; revert j)
              · exact Nat.lt_of_le_of_ne (clockM s inv)
                  (seenM (List.getElem?_eq_getElem len) hs inv)
      · exact (launch_lane hp hX hk hs).elim
  exact deadline_of_states hp hX hg (fun hk hs => by
    rename_i k d
    have hpc : (thread Q L g).pc d = ((scheduleV Q L).code g).pc d := rfl
    exact hpc ▸ atState hk hs)

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.Export.FinalProducer -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.V5.Progress

private theorem mma_before {s : Mma.D} (live : s.site.beforeFinal) (inv : Mma.Inv s) :
    Mma.time s ≤ Lib.Slots.finalCommit := by
  obtain ⟨site,i,v⟩ := s
  have limit := Mma.low_lt v
  cases site <;> try contradiction
  all_goals simp only [Mma.time,Mma.Inv,Mma.D.limit,Mma.Site.position,Mma.slotTime,
    Lib.Slots.finalCommit,Lib.Slots.finish,Lib.Slots.mma,Lib.Slots.frame,Lib.Slots.stride,
    Lib.Slots.enter,Lib.Slots.reuse] at inv ⊢
  all_goals omega

private theorem before {Q L m X g j st} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (hg : g<L.threads) (warp : g%L.block/32=7) (wins : ElectLead L g (X.tr g))
    (missing : ∀ i sp, X.get (g,i)≠some ⟨2553,.tc (.commit sp)⟩)
    (bound : j≤(X.tr g).length) (hs : V5.Frame.stateAt (thread Q L) X g j=some (some st))
    (nu : NoUbBefore X g j) :
    (scheduleV Q L).time g st ≤ Lib.Slots.finalCommit ∧ (thread Q L g).pc st≠2855 := by
  have past := before_final_issue hp hX words warp wins missing bound hs nu
  obtain ⟨s,n⟩ := st
  rcases s with s|⟨r,d⟩
  · obtain ⟨s,t,x,w⟩ := s
    change startupClock _≤_ ∧ s.pc≠2855
    cases s
    case' enter r => cases r
    all_goals dsimp only [startupClock,Startup.Site.pc]; decide
  · rcases r with (r|r)
    · cases r with
      | prologue =>
        have := data_warp hp hX bound hs
        omega
      | dispatch w x =>
        rcases d with s|⟨i,s⟩
        · obtain ⟨s,r⟩ := s
          obtain ⟨rfl,h|h|h⟩ := past <;> cases h
          all_goals constructor
          all_goals first | (change (2337:Nat)≠2855; decide) | (change (2338:Nat)≠2855; decide) |
            (change (2340:Nat)≠2855; decide) |
            (simp only [scheduleV,siteClock,workerClock,dispatchClock,ite_true]; decide)
        · cases i with
          | loader => exact False.elim past
          | mma =>
            have inv := (reached_table hf hg nu hs).1
            refine ⟨mma_before past inv.1,?_⟩
            change s.site.pc≠2855
            generalize s.site=site
            cases site <;> repeat' first | decide +kernel | (rename_i j; revert j)
    · exact (launch_lane hp hX bound hs).elim

/-- With no final notification yet issued, the elected producer is early and has
not exited. The election condition is vacuous before the warp's first election. -/
public theorem final_short {Q L m X g} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (hg : g<L.threads) (warp : g%L.block/32=7) (wins : ElectLead L g (X.tr g))
    (missing : ∀ i sp, X.get (g,i)≠some ⟨2553,.tc (.commit sp)⟩) (hu : NoUbOutside L X) :
    threadTime (scheduleV Q L) X g < Lib.Slots.finalWait ∧
      ∀ k pc, X.get (g,k)≠some ⟨pc,.exit⟩ := by
  have clean (j : Nat) : NoUbBefore X g j := (hu.worker (by omega)).before j
  have gap : Lib.Slots.finalCommit+1<Lib.Slots.finalWait := by decide
  constructor
  · unfold threadTime
    split
    · rename_i d state
      have := (before hp hX hf words hg warp wins missing (by omega) state (clean _)).1
      omega
    · omega
    · split
      · rename_i d state
        have := (before hp hX hf words hg warp wins missing (by omega) state (clean
            _)).1
        omega
      · omega
  · intro k pc he
    obtain ⟨d,state,_⟩ := good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
      hX he (by simp) ⟨control_tracked hp hX g k hg,fun _ _ => trivial⟩
    have off := (before hp hX hf words hg warp wins missing
      (List.getElem?_eq_some_iff.mp he).1.le state (clean k)).2
    have pcEq := event_pcU (fun g hg => thread_sound hp hg) hX he state (by simp)
    obtain ⟨_,bad⟩|⟨_,_,_,_,code,fire⟩ := V5.Core.get_source hX he
    · cases bad
    exact off (pcEq.symm.trans (List.mem_singleton.mp (Lib.ret_pc' code fire rfl)))

end PTX.Kernels.InklingRelDecode.Proof.Export

end

/-! ## Common.DataWarp -/

section

public section

/-! # The classification of a data warp

The collectives of the four data warps: the startup's shuffle, twelve elections, five collectives
for each preloaded block, the Softmax shuffles and the epilogue's (`dataCn`, `dataSlot`). -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

private theorem time_data {x} {σ : (thread Q L x).D} {p lim c : Nat} (h : DataCnt p lim σ c) :
    (scheduleV Q L).time x σ = stateClock σ := by
  obtain ⟨s, n⟩ := σ
  rcases s with st | ⟨r, d⟩
  · rfl
  rcases r with r | r
  · cases r with
    | dispatch => exact h.elim
    | prologue w =>
      rcases d with d | ⟨ent, d | ⟨u, d⟩⟩ <;> rfl
  · exact h.elim

/-- **The classification of the lanes of a data warp.** -/
theorem data_cls (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hg : g < L.threads) (lane : g % L.block < 128)
    (nu : ∀ x, SameWarp L g x → NoUbLane X x)
    (released : WarpRel Q L m X (SameWarp L g)) (dead : WarpDead Q L X (SameWarp L g)) :
    WarpCls (scheduleV Q L) m X (SameWarp L g) (CollAt Q L)
      (dataCn (Iface.preloadCount Q L (g / L.block)) (Lib.blocksOf Q L (g / L.block)))
      (dataSlot (Iface.preloadCount Q L (g / L.block)) (Lib.blocksOf Q L (g / L.block))) := by
  have hp3 := preload_le_three Q L (g / L.block)
  have hl := Lib.blocksOf_lt hp hg
  refine warpCls_of (F := fun x σ c => DataCnt (Iface.preloadCount Q L (g / L.block))
    (Lib.blocksOf Q L (g / L.block)) (σ : (thread Q L x).D) c) hp hX ?_ ?_ ?_ ?_ released dead
  · intro x σ c h
    obtain ⟨a, b, c'⟩ := data_state hp3 hl h
    have hpc : (thread Q L x).pc σ = ((scheduleV Q L).code x).pc σ := rfl
    have ca : CollAt Q L x σ ↔ isWarpAt ((thread Q L x).pc σ) = true :=
      hpc ▸ collAt_iff_warp
    rw [time_data h, ← hpc]
    refine ⟨ca.trans a, fun w => b (ca.mp w), fun w n hn hle => c' ?_ n hn hle⟩
    cases e : isWarpAt ((thread Q L x).pc σ)
    · rfl
    · exact absurd (ca.mpr e) w
  · intro x k σ hx hs
    obtain ⟨k', hk', hs', hc'⟩ := clip_state hs
    have hxt : x < L.threads := hx.1.2.1
    have hxl : x % L.block < 128 := by have := hx.2; omega
    have e : x / L.block = g / L.block := hx.1.2.2.symm
    have := data_cnt hp hX hf hxt hxl hk' (σ := σ) hs' ((nu x hx).before k')
    rw [e, hc'] at this
    exact this
  · intro a b hab hb
    exact data_slot_mono hp3 hl hab hb
  · intro x σ c h hpc
    exact data_exit h hpc

end PTX.Kernels.InklingRelDecode.Proof

end
end

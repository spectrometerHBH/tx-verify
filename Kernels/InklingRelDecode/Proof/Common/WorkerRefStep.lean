-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Kernels.InklingRelDecode.Proof.Common.Staged.Early
public import Kernels.InklingRelDecode.Proof.Common.LaunchLane
public import Kernels.InklingRelDecode.Proof.Common.BarPhasedW
import Kernels.InklingRelDecode.Proof.Epilogue.Sites
public import Kernels.InklingRelDecode.Proof.Iface.Objects
public import Kernels.InklingRelDecode.Proof.Common.Time
public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Spec
public import Lemmas.Protocol.NamedBarPhaseKeys
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
public import Lemmas.CtaBarrier.CtaBarrierIdSourceCount
public import Lemmas.V5.Core.Exec
import Kernels.InklingRelDecode.Proof.Lib.TcOperands
import Kernels.InklingRelDecode.Proof.Ref.Epilogue
public import Kernels.InklingRelDecode.Proof.Lib.Word32
public import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
import Kernels.InklingRelDecode.Proof.Cert.Shard5
import Kernels.InklingRelDecode.Proof.Cert.Shard1
import Kernels.InklingRelDecode.Proof.Cert.Shard2
import Kernels.InklingRelDecode.Proof.Cert.Shard4
import Lemmas.CtaBarrier.CtaBarrierRoundHistory
import Kernels.InklingRelDecode.Proof.Softmax.Export.BarPolls
public import Kernels.InklingRelDecode.Proof.Common.WorkerBalance
import Kernels.InklingRelDecode.Proof.Common.Export.V5Ops
public import Kernels.InklingRelDecode.Proof.Common.RoleView.Loader
import Kernels.InklingRelDecode.Proof.Softmax.Export.RescaleData
import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
import Kernels.InklingRelDecode.Proof.Startup.Machine
import Kernels.InklingRelDecode.Proof.Startup.Export.AllocSteps
import Lemmas.Step.RegIssueAny
import Lemmas.Step.BarArrival
import Lemmas.V5.Cert.StaticSafe
import Lemmas.V5.Kernel.Next
import Kernels.InklingRelDecode.Proof.Softmax.PollStep
import Kernels.InklingRelDecode.Proof.Loader.Export.BarCap
import Kernels.InklingRelDecode.Proof.Mma.CoverHist
import Kernels.InklingRelDecode.Proof.Epilogue.Export.BarCap
import Kernels.InklingRelDecode.Proof.Loader.Ref
import Lemmas.V5.Core.Values

/-! ## Common.Export.EpiPoll -/

section

public section

/-! # An epilogue lane past its first site has made the final poll

The epilogue's first site is the poll of `o_final` (pc 2565); the machine leaves it only by a
successful poll. So an event of a later site follows a successful poll of the lane. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

private theorem poll_step {ent L g d ev dn} (site : d.site = Epilogue.Site.wait)
    (step : Epilogue.Control.next ent L g d ev = some (some dn))
    (off : dn.site ≠ Epilogue.Site.wait) :
    ∃ l q ac sc, ev.kind = .wait l q true ac sc := by
  obtain ⟨s,r⟩ := d
  change s = Epilogue.Site.wait at site
  subst site
  obtain ⟨p,kd⟩ := ev
  cases kd with
  | wait l q ok ac sc =>
    simp only [Epilogue.Control.next] at step
    cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte] at step
      cases step
      exact absurd rfl off
    · exact ⟨l,q,ac,sc,rfl⟩
  | _ =>
    simp only [Epilogue.Control.next] at step
    cases step

private theorem epilogue_poll (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    {k w ent n} {d : Epilogue.Control.D} (hk : k ≤ (X.tr g).length)
    (nu : NoUbBefore X g k)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some (epiState w ent d n)))
    (off : d.site ≠ Epilogue.Site.wait) :
    ∃ u l q ac sc, u < k ∧ X.get (g,u) = some ⟨2565,.wait l q true ac sc⟩ := by
  induction k using Nat.strong_induction_on generalizing d n with
  | _ k ih =>
    have later : d ≠ ({} : Epilogue.Control.D) := fun h => off (by rw [h])
    obtain ⟨u,old,cnt,ev,eq,hs',get,mv⟩ := epi_prev hk later hs
    have clean : ∀ f, ev.kind ≠ .ub f := nu u (by omega) ev get
    by_cases w2 : old.site = Epilogue.Site.wait
    · obtain ⟨l,q,ac,sc,kind⟩ := poll_step w2 mv off
      have pc := event_pcU (fun g h => thread_sound hp h) hX get hs' clean
      change ev.pc = old.site.pc at pc
      obtain ⟨p,kd⟩ := ev
      change kd = _ at kind
      subst kind
      have p2565 : p = 2565 := (show p = old.site.pc from pc).trans (by rw [w2]; rfl)
      subst p2565
      exact ⟨u,l,q,ac,sc,by omega,get⟩
    · obtain ⟨u',l,q,ac,sc,lt,got⟩ := ih u (by omega) (by omega)
        (fun j hj => nu j (by omega)) hs' w2
      exact ⟨u',l,q,ac,sc,by omega,got⟩

/-- **An epilogue event after the poll site follows a successful poll of `o_final`.** -/
public theorem epilogue_event_poll {g k pc kd} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k) = some ⟨pc,kd⟩) (nu : ∀ f, kd ≠ .ub f) (lo : 2566 ≤ pc) (hi : pc < 2853) :
    ∃ u l q ac sc, u < k ∧ X.get (g,u) = some ⟨2565,.wait l q true ac sc⟩ := by
  obtain ⟨w,ent,d,n,t,ins,u2,hs,-,-,pcd,-⟩ := epilogue_event_entry hp hX hf he nu
    (by show 2565 ≤ pc; omega) hi
  refine epilogue_poll hp hX (List.getElem?_eq_some_iff.mp he).1.le (noUbBefore_of_get hX he) hs
    (fun hw => ?_)
  change pc = d.site.pc at pcd
  rw [hw] at pcd
  exact absurd pcd (by change pc ≠ 2565; omega)

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end

/-! ## Common.Export.Place -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX RowCert MbarRow

private def inRegion (p : Nat) :=
  decide (27 < p ∧ p < 574 ∨ 574 < p ∧ p < 2331 ∨ 2565 ≤ p ∧ p < 2853 ∨
    2344 < p ∧ p < 2557 ∧ p ≠ 2422)

private theorem regions : kernel.code.zipIdx.all (fun x => !objectOp x.1.op || inRegion x.2) =
    true := by decide +kernel

private theorem mma_range (s : Mma.Site) : 2422 ≤ s.pc ∧ s.pc < 2557 ∨ s.pc = 2337 := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem loader_range (s : Loader.Site) : 2344 ≤ s.pc ∧ s.pc < 2422 ∨ s.pc = 2337 := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- Every mbarrier event that occurs (in the trace, or the lane's next) is in the pc region and
warp set of its producer role. -/
public theorem place_occ {Q L m X g k e l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (he : Occurs L X g k e)
    (hm : RowCert.MbarOf e l) :
    StartupAt L g e.pc ∨ PrologueAt L g e.pc ∨ SoftmaxAt L g e.pc ∨ EpilogueAt L g e.pc ∨
    DispatchAt L g e.pc ∨ LoaderAt L g e.pc ∨ MmaAt L g e.pc := by
  have hg := he.lt hX
  have obj := objectKind hm
  have hu : ∀ f, e.kind ≠ .ub f := by intro f h; rw [h] at obj; exact obj.elim
  obtain ⟨s,hs,pc,t,ins,o,_,inv,hc,fire⟩ := he.site hp hX hf hu
  have nu := he.noUb hX
  have hop : objectOp ins.op = true := by
    cases h : objectOp ins.op
    · exact False.elim (RowCert.notObject_of_op h fire obj)
    · rfl
  have code : kernel.code[e.pc]? = some ins := pc ▸ hc
  have reg := List.all_eq_true.mp regions (ins,e.pc)
    (List.mem_zipIdx_iff_getElem?.mpr code)
  simp only [hop,Bool.not_true,Bool.false_or,inRegion,decide_eq_true_eq] at reg
  have atPc := pc ▸ state_role s
  rcases reg with h | h | h | h
  · obtain ⟨w,d,n,rfl⟩ := atPc.prologue h.1 h.2
    have lo : g%L.block < 128 := (reached_table hf hg nu hs).2.1
    exact .inr (.inl ⟨by omega,h.1.le,h.2⟩)
  · obtain ⟨w,ent,d,n,rfl⟩ := atPc.softmax h.1 h.2
    have lo := data_lane hp hX hf hg nu hs
    exact .inr (.inr (.inl ⟨by omega,.inl ⟨h.1.le,h.2⟩⟩))
  · obtain ⟨w,ent,d,n,rfl⟩ := atPc.epilogue h.1 h.2 inv
    have lo := data_lane hp hX hf hg nu hs
    exact .inr (.inr (.inr (.inl ⟨by omega,.inl h⟩)))
  · obtain ⟨w,x,r,d,n,rfl⟩ := atPc.worker h.1 h.2.1 h.2.2
    have hi := (reached_table hf hg nu hs).2
    right; right; right; right; right
    cases r with
    | loader =>
      have warp : g%L.block/32 = 6 := hi.1
      change e.pc = d.site.pc at pc
      have lim := loader_range d.site
      exact .inl ⟨warp,by omega,by omega⟩
    | mma =>
      have warp : g%L.block/32 = 7 := hi.1
      change e.pc = d.site.pc at pc
      have lim := mma_range d.site
      exact .inr ⟨warp,by omega,by omega⟩

/-- Every mbarrier event is in the pc region and warp set of its producer role. -/
public theorem mbar_place {Q L m X} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) : MbarRow.Place Q L X :=
  fun _ he hm => place_occ hp hX hf (.inl he) hm

end PTX.Kernels.InklingRelDecode.Proof.Export

end

/-! ## Common.Export.WorkerPoll -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX

public theorem worker_poll_pc {Q L m X g k p obj q ok a sc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hw : 6≤g%L.block/32) (he : X.get (g,k)=some ⟨p,.wait obj q ok a sc⟩) :
    (g%L.block/32=6 ∧ p=2374) ∨ (g%L.block/32=7 ∧ (p=2462 ∨ p=2510)) := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨s,hs,_⟩ := Frame5.good_stateU (fun g h => thread_sound hp h) hX he
    (fun _ _ h => by cases h) (hf g hg k)
  have eq := Frame5.event_pcU (fun g h => thread_sound hp h) hX he hs (fun _ => nofun)
  change p=_ at eq
  have place := eq ▸ state_role s
  have hist := Frame5.noUbBefore_of_get hX he
  have sites := (Lib.poll_site hX he).1
  simp only [Lib.pollSites,List.mem_cons,List.not_mem_nil,or_false] at sites
  by_cases sm : 574<p ∧ p<2331
  · obtain ⟨_,_,_,_,rfl⟩ := place.softmax sm.1 sm.2
    have low := data_lane hp hX hf hg hist hs
    omega
  by_cases ep : p=2565
  · obtain ⟨_,_,_,_,rfl⟩ := place.epilogue (by omega) (by omega) (reached_table hf hg hist hs).1
    have low := data_lane hp hX hf hg hist hs
    omega
  rcases (show p=2374 ∨ p=2462 ∨ p=2510 by omega) with rfl|rest
  · obtain ⟨_,_,_,_,_,st,_⟩ := loader_state hp hX hf he (fun _ => nofun)
      (by decide : 2344<2374) (by decide : 2374<2422)
    exact .inl ⟨(reached_table hf hg hist st).2.1,rfl⟩
  · obtain ⟨_,_,_,_,_,st,_⟩ := mma_state hp hX hf he (fun _ => nofun)
      (by change 2422<p; omega) (by change p<2557; omega)
    exact .inr ⟨(reached_table hf hg hist st).2.1,rest⟩

end PTX.Kernels.InklingRelDecode.Proof.Export

end

/-! ## Common.Export.BarZero -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX PTX.Proof

private theorem halfRange_BarZero : BarRow.halfZeroSites.all (fun p =>
    (27<p && p<574) || (574<p && p<2331)) = true := by decide

/-- Every counted arrival on barrier zero is from one of the four data warps,
after its two startup rendezvous. Uncounted arrivals can come from all warps. -/
theorem barZeroSources {Q L m X} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) :
    NamedBar.PhSources L X (Finset.range 4) (some 128) 2 0 := by
  rintro ⟨g,k⟩ pc cnt ⟨mode,event⟩ hg
  obtain ⟨_,one|full|half⟩ := Lib.recorded_bar hX hp.block event
  · cases one.1
  · exact .inl full.2.1
  obtain ⟨_,rfl,site⟩ := half
  have halfCnt : BarRow.recCnt L.block 128 = some 128 := by rw [hp.block]; decide
  rw [halfCnt] at event ⊢
  have hk : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp event).1.le
  have ord : 2 ≤ c0 X g k := by
    by_contra! early
    have clear (f : Fault) : (⟨pc,.bar 0 (some 128) mode⟩ : Event).kind ≠ .ub f := by simp
    obtain ⟨_,_,_,sites,_,shape⟩ := early_at hp hX event clear (by omega)
    obtain ⟨_,eq⟩ := (early_bar sites shape).1 rfl
    cases eq
  obtain ⟨s,hs,_⟩ := Frame5.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX event (by simp) ⟨control_tracked hp hX g k hg,fun _ _ => trivial⟩
  have p := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX event hs (by simp)
  change pc = _ at p
  have range := List.all_eq_true.mp halfRange_BarZero pc site
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at range
  have low : g%L.block<128 := by
    rcases range with pro|soft
    · obtain ⟨_,_,_,rfl⟩ := (p ▸ state_role s).prologue pro.1 pro.2
      exact data_warp hp hX hk hs
    · obtain ⟨_,_,_,_,rfl⟩ := (p ▸ state_role s).softmax soft.1 soft.2
      exact data_warp hp hX hk hs
  exact .inr ⟨rfl,Finset.mem_range.mpr (by dsimp; omega),ord⟩

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end

/-! ## Common.Export.BarHalf -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX PTX.Proof

private theorem halfRange_BarHalf : BarRow.halfZeroSites.all (fun p =>
    (27<p && p<574) || (574<p && p<2331)) = true := by decide

/-- A half-CTA rendezvous follows at most two barrier-1 events of its thread. -/
theorem half_publication {Q L m X g k pc md} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g,k) = some ⟨pc,.bar 0 (some 128) md⟩) :
    ((X.tr g).take k).countP (Execution.isBarId 1) ≤ 2 := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨-, r⟩ := Lib.recorded_bar hX hp.block he
  have site : pc ∈ BarRow.halfZeroSites := by
    rcases r with ⟨h, -⟩ | ⟨-, e, -⟩ | ⟨-, -, s⟩
    · exact absurd h (by decide)
    · cases e
    · exact s
  obtain ⟨s,hs,_⟩ := Frame5.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX he (by simp) ⟨control_tracked hp hX g k hg,fun _ _ => trivial⟩
  have p := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs (by simp)
  change pc = _ at p
  rw [publication_prefix hp hX hg (Frame5.noUbBefore_of_get hX he) hs]
  have range := List.all_eq_true.mp halfRange_BarHalf pc site
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at range
  rcases range with pro|soft
  · obtain ⟨_,_,_,rfl⟩ := (p ▸ state_role s).prologue pro.1 pro.2
    change Prologue.publicationPhase _ ≤ 2
    unfold Prologue.publicationPhase
    split <;> omega
  · obtain ⟨_,_,_,_,rfl⟩ := (p ▸ state_role s).softmax soft.1 soft.2
    change Softmax.publicationPhase _ ≤ 2
    unfold Softmax.publicationPhase
    split <;> omega

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end

/-! ## Common.Export.FirstBar -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX PTX.Proof

private theorem startup_clear (s : Startup.Site) : s.pc ∉ Lib.barOneSites := by
  cases s <;> first | decide | (rename_i r; cases r <;> decide)

private theorem prologue_hit (s : Prologue.Site) (hit : s.pc ∈ Lib.barOneSites) : s.pc=573 := by
  revert hit
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem soft_late (s : Softmax.Site) : 1 ≤ Softmax.publicationPhase s := by
  cases s <;> simp [Softmax.publicationPhase]

private theorem epilogue_late (s : Epilogue.Site) : 1 ≤ Epilogue.publicationPhase s := by
  unfold Epilogue.publicationPhase
  split <;> omega

/-- A default-partition lane's barrier-one rendezvous before any other is the prologue's
releasing barrier. -/
theorem first_barrier_pc {Q L m X g k pc cnt mode} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨pc,.bar 1 cnt mode⟩)
    (zero : ((X.tr g).take k).countP (Execution.isBarId 1)=0) (lane : g%L.block<128) : pc=573 := by
  have hg := V5.Frame.lt_of_get hX he
  have hk : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  obtain ⟨s,hs,_⟩ := Frame5.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX he (by simp) ⟨control_tracked hp hX g k hg,fun _ _ => trivial⟩
  have at_pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs (by simp)
  have phase := publication_prefix hp hX hg (Frame5.noUbBefore_of_get hX he) hs
  rw [zero] at phase
  obtain ⟨t,ins,o,_,code,fire⟩ : ∃ t ins o, _ ∧ kernel.code[pc]?=some ins ∧
      Fires pc (eventTmpl Assumptions.all L g t ins.op) ⟨pc,.bar 1 cnt mode⟩ o := by
    obtain ⟨_,bad⟩|⟨t,ins,o,ht,code,fire⟩ := V5.Core.get_source hX he
    · cases bad
    exact ⟨t,ins,o,ht,code,fire⟩
  have hit : pc ∈ Lib.barOneSites := of_decide_eq_true (Lib.barOne_fires hp.block code fire).symm
  have pcs : (thread Q L g).pc s=pc := at_pc.symm
  rw [←pcs] at hit
  rw [←pcs]
  obtain ⟨s,n⟩ := s
  rcases s with s | ⟨r,s⟩
  · exact (startup_clear _ hit).elim
  · rcases r with r | r
    · cases r with
      | dispatch w x =>
        obtain ⟨wide,_⟩ := worker_warp hp hX hk hs
        omega
      | prologue w =>
        rcases s with s | ⟨ent,s | ⟨_,s⟩⟩
        · have := prologue_hit s.site hit
          exact this
        · have := soft_late s.site
          change 0 = Softmax.publicationPhase s.site at phase
          omega
        · have := epilogue_late s.site
          change 0 = Epilogue.publicationPhase s.site at phase
          omega
    · have clear : Startup.Entry.pc r ∉ Lib.barOneSites := by cases r <;> decide
      exact absurd hit clear

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end

/-! ## Common.Export.Publication -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX

/-- Barrier-1 generations at stores into the query tile, the role word and the count pair. -/
@[expose] def publishedAt : Nat → Option Nat
  | 526 | 532 | 538 | 544 | 550 | 556 | 562 | 568 | 570 | 571 => some 0
  | 2250 => some 2
  | 2848 => some 3
  | _ => none

private def phaseOneModThree (p : Nat) :=
  p == 2340 || p == 2345 || p == 2423 || p == 2853 || p == 2855

/-- Mbarrier uses after the first two full-CTA rendezvous. -/
@[expose] def afterInit (p : Nat) :=
  999≤p && p≤2326 || 2374≤p && p≤2412 || 2462≤p && p≤2553 || p==2565 || p==2850

private def fits (p n : Nat) : Bool :=
  (publishedAt p).all (· == n) && ((!phaseOneModThree p || n%3 == 1) &&
    (!afterInit p || decide (2≤n)))

private theorem pro_sites (s : Prologue.Site) : fits s.pc (Prologue.publicationPhase s) = true := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem soft_sites (s : Softmax.Site) : fits s.pc (Softmax.publicationPhase s) = true := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem epi_sites (s : Epilogue.Site) : fits s.pc (Epilogue.publicationPhase s) = true := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem worker_round {p n} (r : Nat) (clear : publishedAt p = none)
    (valid : fits p n = true) : fits p (3*r+n) = true := by
  simp only [fits,clear,Option.all_none,Bool.true_and,Bool.and_eq_true] at valid ⊢
  refine ⟨by simpa [Nat.add_mod] using valid.1,?_⟩
  cases h : afterInit p <;> simp [h] at valid ⊢
  omega

private theorem loader_sites (s : Loader.Site) : publishedAt s.pc = none ∧
    fits s.pc (Loader.publicationPhase s) = true := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem mma_sites (s : Mma.Site) : publishedAt s.pc = none ∧
    fits s.pc (Mma.publicationPhase s) = true := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem dispatch_sites (s : Dispatch.Site) : publishedAt s.pc = none ∧
    fits s.pc (Dispatch.publicationOffset s) = true := by cases s <;> decide

private theorem state_fits {Q L g} (s : (thread Q L g).D) :
    fits ((thread Q L g).pc s) (publication s) = true := by
  obtain ⟨s,n⟩ := s
  rcases s with s | ⟨r,s⟩
  · change fits s.site.pc 0 = true
    generalize s.site = site
    cases site <;> first | decide | (rename_i r; cases r <;> decide)
  · rcases r with r | r
    · cases r with
      | prologue w =>
        rcases s with s | ⟨ent,s | ⟨_,s⟩⟩
        · exact pro_sites s.site
        · exact soft_sites s.site
        · exact epi_sites s.site
      | dispatch w x =>
        rcases s with s | ⟨r,s⟩
        · exact worker_round _ (dispatch_sites s.site).1 (dispatch_sites s.site).2
        · cases r with
          | loader => exact worker_round _ (loader_sites s.site).1 (loader_sites s.site).2
          | mma => exact worker_round _ (mma_sites s.site).1 (mma_sites s.site).2
    · change fits r.pc 0 = true
      cases r <;> decide

private theorem observed_at {Q L m X g k s} {e : Event} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hg : g < L.threads)
    (nu : Frame5.NoUbBefore X g k) (hs : V5.Frame.stateAt (thread Q L) X g k = some (some s))
    (pc : e.pc = (thread Q L g).pc s) :
    fits e.pc (((X.tr g).take k).countP (Execution.isBarId 1)) = true := by
  rw [pc, publication_prefix hp hX hg nu hs]
  exact state_fits s

private theorem observed {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k) = some e)
    (hu : ∀ f, e.kind ≠ .ub f) :
    fits e.pc (((X.tr g).take k).countP (Execution.isBarId 1)) = true := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨s,hs,_⟩ := Frame5.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX he (fun _ f eq => hu f (congrArg Event.kind eq))
      ⟨control_tracked hp hX g k hg,fun _ _ => trivial⟩
  exact observed_at hp hX hg (Frame5.noUbBefore_of_get hX he) hs
    (Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu)

theorem publication_store {Q L m X g k pc a bs phase} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k) = some ⟨pc,.wr a bs⟩)
    (site : publishedAt pc = some phase) :
    ((X.tr g).take k).countP (Execution.isBarId 1) = phase := by
  have both := observed hp hX he (by simp)
  simp only [fits,Bool.and_eq_true] at both
  have h := both.1
  change (publishedAt pc).all _ = true at h
  rw [site] at h
  exact (beq_iff_eq.mp h).symm

theorem publication_read {Q L m X g k pc a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k) = some ⟨pc,.rd a bs⟩)
    (site : pc = 2340 ∨ pc = 2345 ∨ pc = 2423) :
    ((X.tr g).take k).countP (Execution.isBarId 1) % 3 = 1 := by
  have both := observed hp hX he (by simp)
  simp only [fits,Bool.and_eq_true] at both
  have h := both.2.1
  rcases site with rfl | rfl | rfl <;> simpa [phaseOneModThree] using h

theorem after_initialization {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some e)
    (ordinary : ∀ f, e.kind≠.ub f) (site : afterInit e.pc) :
    2≤((X.tr g).take k).countP (Execution.isBarId 1) := by
  have h := observed hp hX he ordinary
  simp only [fits,Bool.and_eq_true] at h
  simpa [site] using h.2.2

/-- An event that occurs (in the trace, or the lane's next) after initialization has crossed the
first two publication barriers. -/
theorem after_initialization_occ {Q L m X g k} {e : Event} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (he : Occurs L X g k e)
    (ordinary : ∀ f, e.kind≠.ub f) (site : afterInit e.pc) :
    2≤((X.tr g).take k).countP (Execution.isBarId 1) := by
  obtain ⟨s,hs,pc,-⟩ := he.site hp hX hf ordinary
  have h := observed_at hp hX (he.lt hX) (he.noUb hX) hs pc
  simp only [fits,Bool.and_eq_true] at h
  simpa [site] using h.2.2

/-- The worker's final rendezvous follows a positive number of publication barriers. -/
theorem exit_sync_publication {Q L m X g k cnt} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨2853,.bar 0 cnt .sync⟩) :
    1≤((X.tr g).take k).countP (Execution.isBarId 1) := by
  have h := observed hp hX he (by simp)
  change (true && ((_ % 3 == 1) && true)) = true at h
  simp only [Bool.true_and,Bool.and_true,beq_iff_eq] at h
  omega

/-- Even a worker taking the earliest possible exit has crossed generation zero. -/
theorem publication_exit {Q L m X g k pc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k) = some ⟨pc,.exit⟩) :
    1 ≤ (X.tr g).countP (Execution.isBarId 1) := by
  obtain ⟨_,bad⟩ | ⟨_,_,_,_,code,fire⟩ := V5.Core.get_source hX he
  · cases bad
  have site := Lib.ret_pc' code fire rfl
  obtain rfl : pc=2855 := by simpa [Lib.retPcs] using site
  have pos := observed hp hX he (by simp)
  change (true && ((_ % 3 == 1) && true)) = true at pos
  simp only [Bool.true_and,Bool.and_true,beq_iff_eq] at pos
  have bound := (List.take_sublist k (X.tr g)).countP_le (p := Execution.isBarId 1)
  omega

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end

/-! ## Common.Export.Publisher -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

/-- Publication generations observed in data warps. The terminal arrival
at 2849 publishes the exit role word, and no fifth arrival is possible. -/
theorem data_sync {Q L m X g k pc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨pc,.bar 1 none .sync⟩)
    (low : g%L.block<128) :
    (pc,((X.tr g).take k).countP (Execution.isBarId 1)) ∈ [(573,0),(575,1),(2846,2),(2849,3)] := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨_,one|bad|bad⟩ := Lib.recorded_bar hX hp.block he
  all_goals try cases bad.1
  obtain ⟨s,hs,_⟩ := Frame5.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX he (by simp) ⟨control_tracked hp hX g k hg,fun _ _ => trivial⟩
  have p := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs (by simp)
  change pc=_ at p
  rw [publication_prefix hp hX hg (Frame5.noUbBefore_of_get hX he) hs]
  have hit := one.2.2
  rw [p] at hit ⊢
  obtain ⟨s,n⟩ := s
  rcases s with s|⟨r,d⟩
  · change s.site.pc ∈ Lib.barOneSites at hit
    have miss (s : Startup.Site) : s.pc ∉ Lib.barOneSites := by
      cases s <;> first | decide | (rename_i r; cases r <;> decide)
    exact (miss _ hit).elim
  · rcases r with r|r
    · cases r with
      | dispatch w x =>
        have upper := (worker_warp hp hX (List.getElem?_eq_some_iff.mp he).1.le hs).1
        change 128≤g%L.block at upper
        omega
      | prologue w =>
        rcases d with d|⟨_,d|⟨_,d⟩⟩
        · change d.site.pc ∈ Lib.barOneSites at hit
          change (d.site.pc,Prologue.publicationPhase d.site) ∈ _
          generalize d.site=s at hit ⊢
          revert hit
          cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
        · change d.site.pc ∈ Lib.barOneSites at hit
          change (d.site.pc,Softmax.publicationPhase d.site) ∈ _
          generalize d.site=s at hit ⊢
          revert hit
          cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
        · change d.site.pc ∈ Lib.barOneSites at hit
          change (d.site.pc,Epilogue.publicationPhase d.site) ∈ _
          generalize d.site=s at hit ⊢
          revert hit
          cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
    · change r.pc ∈ Lib.barOneSites at hit
      cases r <;> contradiction

theorem first_data_sync {Q L m X g k pc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨pc,.bar 1 none .sync⟩)
    (low : g%L.block<128) (ord : ((X.tr g).take k).countP (Execution.isBarId 1)=0) : pc=573 := by
  simpa [ord] using data_sync hp hX he low

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end

/-! ## Common.Export.TcForward -/

section

public section

/-! # What follows the P store's wait in the Softmax loop

After the wait for the rescale's store (pc 2329) a lane makes the mandatory rendezvous (pc 999)
and then the P store (pc 1009): the rescale's path is straight-line. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.Proof

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

theorem soft_forward {i w ent d n ev e1 s2} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (get : X.get (g,i)=some ev) (hs : V5.Frame.stateAt (thread Q L) X g i=some (some (softState w
        ent d n)))
    (get1 : X.get (g,i+1)=some e1) (clean1 : ∀ f, e1.kind≠.ub f)
    (det : ∀ dn, Softmax.Control.next ent L g d ev=some (some dn) → dn.site=s2)
    (ne : s2≠.epilogue) :
    ∃ dn n', V5.Frame.stateAt (thread Q L) X g (i+1)=some (some (softState w ent dn n')) ∧
        dn.site=s2 := by
  have hg := lt_of_get hX get1
  obtain ⟨⟨s1,n1⟩,hs1,_⟩ := good_stateU (fun g h => thread_sound hp h) hX get1
    (fun _ f h => clean1 f (congrArg Event.kind h)) (hf g hg (i+1))
  have get' : (X.tr g)[i]?=some ev := get
  have hs0 := hs1
  rw [stateAt_succ get',hs] at hs1
  have move : (thread Q L g).next (softState w ent d n) ev=some (some (s1,n1)) := hs1
  obtain ⟨step,rfl⟩ := thread_counted_next move
  obtain ⟨next, sub, rfl⟩ := thread_role_next step
  change (dataCode5 Q L g w).next (.inr ⟨ent, .inl d⟩) ev = some (some next) at sub
  obtain ⟨_,go,rfl⟩ := T5.branch_inr_some sub
  obtain ⟨dn,localStep,rfl⟩ := T5.branch_inl_some go
  have site := det dn localStep
  have off : dn.site≠.epilogue := by rw [site]; exact ne
  have none : epiExit5 dn=none := by simp [epiExit5,off]
  refine ⟨dn, V5.SiteMachine.bump cls n ev, ?_, site⟩
  rw [hs0]
  simp only [V5.SiteMachine.enter,none]

private theorem det_waitStO {ent L g d ev dn} (site : d.site=.waitStO)
    (step : Softmax.Control.next ent L g d ev=some (some dn)) : dn.site=.bar20 := by
  obtain ⟨s,i,v⟩ := d
  change s=.waitStO at site
  subst site
  simp only [Softmax.Control.next] at step
  cases step
  rfl

private theorem det_bar20 {ent L g d ev dn} (site : d.site=.bar20)
    (step : Softmax.Control.next ent L g d ev=some (some dn)) : dn.site=.tmemSt := by
  obtain ⟨s,i,v⟩ := d
  change s=.bar20 at site
  subst site
  simp only [Softmax.Control.next] at step
  cases step
  rfl

/-- **After the wait of the rescale's store come the mandatory rendezvous and the P store.** -/
public theorem after_waitStO (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) {i k e1} (get : X.get (g,i)=some ⟨2329,k⟩) (clean : ∀ f, k≠.ub f)
    (g1 : X.get (g,i+1)=some e1) (n1 : ∀ f, e1.kind≠.ub f) :
    e1.pc=999 ∧ ∀ e2, X.get (g,i+2)=some e2 → (∀ f, e2.kind≠.ub f) → e2.pc=1009 := by
  obtain ⟨w,ent,d,n,hs,pc⟩ := at_site hp hX get clean (by show 574<2329; decide)
    (by show 2329<2331; decide)
  have site : d.site=.waitStO := by
    have : (2329:Nat)=d.site.pc := pc
    revert this
    generalize d.site=s
    cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
  obtain ⟨d1,n',hs1,s1⟩ := soft_forward hp hX hf get hs g1 n1 (fun dn st => det_waitStO site st)
    (by decide)
  have p1 := event_pcU (fun g h => thread_sound hp h) hX g1 hs1 n1
  refine ⟨?_,fun e2 g2 n2 => ?_⟩
  · change e1.pc=d1.site.pc at p1
    rw [p1,s1]; rfl
  · obtain ⟨d2,n'',hs2,s2⟩ := soft_forward hp hX hf g1 hs1 g2 n2
      (fun dn st => det_bar20 s1 st) (by decide)
    have p2 := event_pcU (fun g h => thread_sound hp h) hX g2 hs2 n2
    change e2.pc=d2.site.pc at p2
    rw [p2,s2]; rfl

private theorem det_bar24 {ent L g d ev dn} (site : d.site=.bar24)
    (step : Softmax.Control.next ent L g d ev=some (some dn)) : dn.site=.stO := by
  obtain ⟨s,i,v⟩ := d
  change s=.bar24 at site
  subst site
  simp only [Softmax.Control.next] at step
  cases step
  rfl

private theorem det_stO {ent L g d ev dn} (site : d.site=.stO)
    (step : Softmax.Control.next ent L g d ev=some (some dn)) : dn.site=.waitStO := by
  obtain ⟨s,i,v⟩ := d
  change s=.stO at site
  subst site
  simp only [Softmax.Control.next] at step
  cases step
  rfl

/-- **After the optional rendezvous of a rescale come the store, its wait and the mandatory
rendezvous**: the next barrier-0 event of the lane is at pc 999. -/
public theorem after_visit (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) {i k} (get : X.get (g,i)=some ⟨2326,k⟩) (clean : ∀ f, k≠.ub f)
    (n1 : ∀ e1, X.get (g,i+1)=some e1 → ∀ f, e1.kind≠.ub f)
    (n2 : ∀ e2, X.get (g,i+2)=some e2 → ∀ f, e2.kind≠.ub f)
    (n3 : ∀ e3, X.get (g,i+3)=some e3 → ∀ f, e3.kind≠.ub f) :
    (∀ e1, X.get (g,i+1)=some e1 → e1.pc=2328) ∧ (∀ e2, X.get (g,i+2)=some e2 → e2.pc=2329) ∧
      ∀ e3, X.get (g,i+3)=some e3 → e3.pc=999 := by
  obtain ⟨w,ent,d,n,hs,pc⟩ := at_site hp hX get clean (by show 574<2326; decide)
    (by show 2326<2331; decide)
  have site : d.site=.bar24 := by
    have : (2326:Nat)=d.site.pc := pc
    revert this
    generalize d.site=s
    cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
  have step1 (e1) (g1 : X.get (g,i+1)=some e1) : ∃ d1 n1', V5.Frame.stateAt (thread Q L) X g (i+1)=
      some (some (softState w ent d1 n1')) ∧ d1.site=.stO ∧ e1.pc=2328 := by
    obtain ⟨d1,n',hs1,s1⟩ := soft_forward hp hX hf get hs g1 (n1 e1 g1)
      (fun dn st => det_bar24 site st) (by decide)
    have p1 := event_pcU (fun g h => thread_sound hp h) hX g1 hs1 (n1 e1 g1)
    change e1.pc=d1.site.pc at p1
    exact ⟨d1,n',hs1,s1,by rw [p1,s1]; rfl⟩
  have step2 (e1 e2) (g1 : X.get (g,i+1)=some e1) (g2 : X.get (g,i+2)=some e2) :
      ∃ d2 n2', V5.Frame.stateAt (thread Q L) X g (i+2)=some (some (softState w ent d2 n2')) ∧
        d2.site=.waitStO ∧ e2.pc=2329 := by
    obtain ⟨d1,n1',hs1,s1,-⟩ := step1 e1 g1
    obtain ⟨d2,n',hs2,s2⟩ := soft_forward hp hX hf g1 hs1 g2 (n2 e2 g2)
      (fun dn st => det_stO s1 st) (by decide)
    have p2 := event_pcU (fun g h => thread_sound hp h) hX g2 hs2 (n2 e2 g2)
    change e2.pc=d2.site.pc at p2
    exact ⟨d2,n',hs2,s2,by rw [p2,s2]; rfl⟩
  have back (a b : Nat) (hab : a ≤ b) (e) (h : X.get (g,b)=some e) : ∃ e', X.get (g,a)=some e' := by
    have h' : (X.tr g)[b]?=some e := h
    obtain ⟨hl,-⟩ := List.getElem?_eq_some_iff.mp h'
    exact ⟨_,List.getElem?_eq_getElem (show a<(X.tr g).length by omega)⟩
  refine ⟨fun e1 g1 => (step1 e1 g1).choose_spec.choose_spec.2.2, fun e2 g2 => ?_,
    fun e3 g3 => ?_⟩
  · obtain ⟨e1,g1⟩ := back (i+1) (i+2) (by omega) e2 g2
    exact (step2 e1 e2 g1 g2).choose_spec.choose_spec.2.2
  · obtain ⟨e2,g2⟩ := back (i+2) (i+3) (by omega) e3 g3
    obtain ⟨e1,g1⟩ := back (i+1) (i+3) (by omega) e3 g3
    obtain ⟨d2,n2',hs2,s2,-⟩ := step2 e1 e2 g1 g2
    obtain ⟨d3,n',hs3,s3⟩ := soft_forward hp hX hf g2 hs2 g3 (n3 e3 g3)
      (fun dn st => det_waitStO s2 st) (by decide)
    have p3 := event_pcU (fun g h => thread_sound hp h) hX g3 hs3 (n3 e3 g3)
    change e3.pc=d3.site.pc at p3
    rw [p3,s3]; rfl

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end

/-! ## Common.Export.EpiWait -/

section

public section

/-! # The state after the epilogue's wait

A state of the lane at pc 2566 follows the epilogue's poll (pc 2565), whose state carries the
entry's skip flag in register 173 (the launch has no block) and the zero word in register 1760;
the poll writes neither. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX.V5.Core (b32)
open PTX PTX.Proof

private theorem pre_ok : Lib.predOk 2566 [] = true := by decide +kernel
private theorem ev_ok : Lib.evPre 2566 = true := by decide +kernel

private theorem keep2565 : (match kernel.code[2565]? with
    | some ins => [173, 1760].all (fun r => !(EventFrame.eventWrites ins.op).contains r)
    | none => true) = true := by decide +kernel

private theorem site_wait (s : Epilogue.Site) (h : s.pc = 2565) : s = .wait := by
  cases s <;> first | rfl | (exfalso; revert h; decide) |
    (simp only [Epilogue.Site.pc, Epilogue.storePc] at h; omega)

/-- **The registers 173 and 1760 after the poll** of the epilogue: the launch has no block, and
the zero word. -/
public theorem epi_wait {Q L m X g} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) {c : TState}
    (hc : Iface.LaneState L X g c) (hpc : c.pc = 2566) :
    c.regs 173 = some (.pred (decide (Lib.blocksOf Q L (g / L.block) = 0))) ∧
      c.regs 1760 = some (b32 0) := by
  obtain ⟨k, e, hk, hepc, hr⟩ := Lib.ev_before pre_ok ev_ok (by omega) hc hpc
  obtain ⟨s0, -, hes0⟩ := Lib.lane_pre hk hr
  obtain ⟨m0, -, hfire0⟩ := hes0
  have nu : ∀ f, e.kind ≠ .ub f := fun f h => by
    obtain ⟨p, kd⟩ := e
    subst h
    exact fires_some_not_ub hfire0 p f rfl
  have he : X.get (g, k) = some e := hk
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨w, ent, d, n, -, -, -, hs, -, -, pcd, -⟩ :=
    epilogue_event_entry hp hX hf he nu (by omega) (by omega)
  obtain ⟨s, ins, ht, -, -, hes⟩ :=
    Frame5.post_event (fun g hg => thread_sound hp hg) hX he hr hs
  have ht' : Ref.Epilogue.AtD (epiEntry ent (g % L.block)) L g d s := ht
  obtain ⟨_, -, -, -, regs⟩ := ht'
  have hsite : d.site = .wait := site_wait _ (by rw [← pcd]; omega)
  have hk' : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  obtain ⟨hlim, hskip⟩ := reached_loop hp hX hg hk' hs
  obtain ⟨d0, v⟩ := d
  change d0 = .wait at hsite
  subst hsite
  obtain ⟨-, r1, -, r2⟩ := regs
  rw [Ref.Epilogue.rSkip_eq] at r1
  rw [Ref.Epilogue.rZero_eq] at r2
  have hspc := EventFrame.estep_source_pc hes
  obtain ⟨ins', hci, -, -⟩ := EventFrame.estep_event_source hes
  have hs2565 : s.pc = 2565 := by omega
  rw [hs2565, (show kernel.code[2565]? = _ from (code_at% 2565))] at hci
  obtain rfl := (Option.some.inj hci).symm
  have kp := keep2565
  rw [(show kernel.code[2565]? = _ from (code_at% 2565))] at kp
  have kp1 := List.all_eq_true.mp kp 173 (by simp)
  have kp2 := List.all_eq_true.mp kp 1760 (by simp)
  refine ⟨?_, ?_⟩
  · rw [Lib.estep_keeps hes _ (by rw [hs2565,
    (show kernel.code[2565]? = _ from (code_at% 2565))]) 173 (by simpa using kp1), r1]
    change some (Value.pred (decide (ent.blocks = 0 ∨ 2 ^ 31 ≤ ent.blocks))) = _
    rw [hskip, hlim]
  · rw [Lib.estep_keeps hes _ (by rw [hs2565,
    (show kernel.code[2565]? = _ from (code_at% 2565))]) 1760 (by simpa using kp2), r2]

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end

/-! ## Common.Export.PairPhase -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX PTX.Proof PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem loader_phase (s : Loader.Site) (h : s.pc=2345 ∨ s.pc=2423) :
    Loader.publicationPhase s=1 := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem mma_phase (s : Mma.Site) (h : s.pc=2345 ∨ s.pc=2423) :
    Mma.publicationPhase s=1 := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- Both count loads precede the first scratch reuse. At the later dispatch
every worker reads the exit byte and reaches neither count load. -/
public theorem pair_phase {Q L m X g k p a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (words : RoleBytes L X)
    (he : X.get (g,k)=some ⟨p,.rd a bs⟩) (site : p=2345 ∨ p=2423) :
    ((X.tr g).take k).countP (Execution.isBarId 1)=1 := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨s,hs,_⟩ := Frame5.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX he (by simp) ⟨control_tracked hp hX g k hg,fun _ _ => trivial⟩
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs (by simp)
  change p=_ at pc
  obtain ⟨w,x,r,d,n,rfl⟩ := (pc ▸ state_role s).worker (by omega) (by omega) (by omega)
  have call := worker_called hp hX words (List.getElem?_eq_some_iff.mp he).1.le hs
  rw [publication_prefix hp hX hg (Frame5.noUbBefore_of_get hX he) hs]
  cases r with
  | loader round =>
    obtain ⟨_,rfl⟩ := call
    change p=d.site.pc at pc
    change 0+Loader.publicationPhase d.site=1
    rw [Nat.zero_add]
    exact loader_phase _ (pc ▸ site)
  | mma round =>
    obtain ⟨_,rfl⟩ := call
    change p=d.site.pc at pc
    change 0+Mma.publicationPhase d.site=1
    rw [Nat.zero_add]
    exact mma_phase _ (pc ▸ site)

end PTX.Kernels.InklingRelDecode.Proof.Export

end

/-! ## Common.Export.BarVisit -/

section

public section

/-! # A lane never visits the optional rendezvous twice in a row

After the optional rendezvous (pc 2326) come the store, its wait and the mandatory rendezvous
(pc 999): the next barrier-0 event of the lane is not at pc 2326. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **Two visits of the optional rendezvous are not at consecutive barrier-0 ordinals.** -/
public theorem no_two_visits (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (nu : NoUbLane X g) {i1 i2 k1 k2}
    (g1 : X.get (g, i1) = some ⟨2326, k1⟩) (g2 : X.get (g, i2) = some ⟨2326, k2⟩)
    (lt : i1 < i2) (cnt : ((X.tr g).take i2).countP (Execution.isBarId 0) =
      ((X.tr g).take i1).countP (Execution.isBarId 0) + 1) : False := by
  have clean (j) (e) (h : X.get (g, j) = some e) : ∀ f, e.kind ≠ .ub f := nu.kind h
  obtain ⟨a1, a2, a3⟩ := after_visit hp hX hf g1 (clean i1 _ g1)
    (fun e h => clean _ e h) (fun e h => clean _ e h) (fun e h => clean _ e h)
  have bz : ∀ j e, X.get (g, j) = some e → (e.pc = 999 ∨ e.pc = 2326) →
      Execution.isBarId 0 e = true := by
    intro j e h pc
    rw [Lib.zero_event hX hp.block h (clean j e h)]
    rcases pc with pc | pc <;> rw [pc] <;> decide +kernel
  have back (a b : Nat) (hab : a ≤ b) (e) (h : X.get (g, b) = some e) :
      ∃ e', X.get (g, a) = some e' := by
    have h' : (X.tr g)[b]? = some e := h
    obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.mp h'
    exact ⟨_, List.getElem?_eq_getElem (show a < (X.tr g).length by omega)⟩
  have one : c0 X g (i1 + 1) = c0 X g i1 + 1 := by
    have := c0_succ (X := X) (g := g) (k := i1) (e := ⟨2326, k1⟩) g1
    rw [bz i1 _ g1 (.inr rfl)] at this
    simpa using this
  change c0 X g i2 = c0 X g i1 + 1 at cnt
  rcases Nat.lt_or_ge (i1 + 3) i2 with far | near
  · obtain ⟨e3, g3⟩ := back (i1 + 3) i2 (by omega) _ g2
    have s3 := c0_succ (X := X) (g := g) (k := i1 + 3) (e := e3) g3
    rw [bz _ e3 g3 (.inl (a3 e3 g3))] at s3
    have m1 := c0_mono (X := X) (g := g) (show i1 + 1 ≤ i1 + 3 by omega)
    have m2 := c0_mono (X := X) (g := g) (show i1 + 4 ≤ i2 by omega)
    have m3 : c0 X g (i1 + 4) = c0 X g (i1 + 3 + 1) := rfl
    simp only [ite_true] at s3
    omega
  · have : i2 = i1 + 1 ∨ i2 = i1 + 2 ∨ i2 = i1 + 3 := by omega
    rcases this with rfl | rfl | rfl
    · exact absurd (a1 _ g2) (by simp)
    · exact absurd (a2 _ g2) (by simp)
    · exact absurd (a3 _ g2) (by simp)

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end

/-! ## Common.Export.LdWait -/

section

public section

/-! # A load or a store is followed by its wait

The kernel's Tensor Memory loads (pc 1265, 2260, 2607) and stores (pc 1009, 2328) are each followed
in the control flow by the wait for them (pc 1298, 2261, 2608; 1010, 2329); the next event of the
thread, when there is one, is that wait. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.Proof
open PTX.V5.Domain (fires_tcWaitLd)

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

private theorem epi_forward {i w ent d n ev e1} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hs : V5.Frame.stateAt (thread Q L) X g i=some (some (epiState w ent d n)))
    (get : X.get (g,i)=some ev) (get1 : X.get (g,i+1)=some e1) (clean1 : ∀ f, e1.kind≠.ub f) :
    ∃ dn n', V5.Frame.stateAt (thread Q L) X g (i+1)=some (some (epiState w ent dn n')) ∧
      Epilogue.Control.next (epiEntry5 ent (g%L.block)) L g d ev=some (some dn) := by
  have hg := lt_of_get hX get1
  obtain ⟨⟨s1,n1⟩,hs1,_⟩ := good_stateU (fun g h => thread_sound hp h) hX get1
    (fun _ f h => clean1 f (congrArg Event.kind h)) (hf g hg (i+1))
  have get' : (X.tr g)[i]?=some ev := get
  have hs0 := hs1
  rw [stateAt_succ get',hs] at hs1
  have move : (thread Q L g).next (epiState w ent d n) ev=some (some (s1,n1)) := hs1
  obtain ⟨step,rfl⟩ := thread_counted_next move
  obtain ⟨next, sub, rfl⟩ := thread_role_next step
  change (dataCode5 Q L g w).next (.inr ⟨ent, .inr ⟨(), d⟩⟩) ev = some (some next) at sub
  obtain ⟨_,go,rfl⟩ := T5.branch_inr_some sub
  obtain ⟨_,localStep,rfl⟩ := T5.branch_inr_some go
  refine ⟨_, V5.SiteMachine.bump cls n ev, ?_, localStep⟩
  rw [hs0]

private theorem next_event_not_ub {X : Execution} {i : Nat}
    (nu : Frame5.NoUbBefore X g (i+2)) {e : Event}
    (he : X.get (g,i+1)=some e) : ∀ f, e.kind≠.ub f := fun f => nu (i+1) (by omega) e he f

private theorem site_ld (s : Softmax.Site) (h : s.pc = 1265 ∨ s.pc = 2260 ∨ s.pc = 1009 ∨
    s.pc = 2328) : (s.pc = 1265 → s = .ldS) ∧ (s.pc = 2260 → s = .ldO) ∧
      (s.pc = 1009 → s = .tmemSt) ∧ (s.pc = 2328 → s = .stO) := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem wait_kind {e1 : Event} {j : Nat} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (g1 : X.get (g,j)=some e1)
    (clean : ∀ f, e1.kind≠.ub f) (w : e1.pc=1298 ∨ e1.pc=2261 ∨ e1.pc=2608 ∨ e1.pc=2329 ∨
      e1.pc=1010) :
    (e1.pc=1298 ∨ e1.pc=2261 ∨ e1.pc=2608) ∧ e1=⟨e1.pc,.tc .waitLd⟩ ∨
      (e1.pc=2329 ∨ e1.pc=1010) ∧ e1=⟨e1.pc,.tc .waitSt⟩ := by
  have hb : L.block % 32 = 0 := by simp [hp.block]
  obtain ⟨f,bad⟩|⟨_,_,_,_,code,fire⟩ := get_source hX g1
  · exact (clean f bad).elim
  rcases w with w|w|w|w|w <;> rw [w] at code fire
  · obtain rfl := Option.some.inj (code.symm.trans (code_at% 1298))
    exact .inl ⟨.inl w,(fires_tcWaitLd hb fire).trans (by rw [w])⟩
  · obtain rfl := Option.some.inj (code.symm.trans (code_at% 2261))
    exact .inl ⟨.inr (.inl w),(fires_tcWaitLd hb fire).trans (by rw [w])⟩
  · obtain rfl := Option.some.inj (code.symm.trans (code_at% 2608))
    exact .inl ⟨.inr (.inr w),(fires_tcWaitLd hb fire).trans (by rw [w])⟩
  · obtain rfl := Option.some.inj (code.symm.trans (code_at% 2329))
    exact .inr ⟨.inl w,(TcOperands.fires_tcWaitSt_kind hb fire).trans (by rw [w])⟩
  · obtain rfl := Option.some.inj (code.symm.trans (code_at% 1010))
    exact .inr ⟨.inr w,(TcOperands.fires_tcWaitSt_kind hb fire).trans (by rw [w])⟩

private theorem det_go {ent L g d ev dn} {a b : Softmax.Site} (site : d.site=a)
    (rule : a = .ldS ∧ b = .waitLd ∨ a = .ldO ∧ b = .waitLdO ∨ a = .tmemSt ∧ b = .tmemWait ∨
      a = .stO ∧ b = .waitStO)
    (step : Softmax.Control.next ent L g d ev=some (some dn)) : dn.site=b := by
  obtain ⟨s,i,v⟩ := d
  change s=a at site
  subst site
  rcases rule with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    (simp only [Softmax.Control.next] at step; cases step; rfl)

/-- **After a Softmax load or store comes its wait.** -/
private theorem soft_next {i k pc e1} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,i)=some ⟨pc,k⟩) (hk : ∀ f, k≠.ub f) (g1 : X.get (g,i+1)=some e1)
    (n1 : ∀ f, e1.kind≠.ub f) (hpc : pc = 1265 ∨ pc = 2260 ∨ pc = 1009 ∨ pc = 2328) :
    (pc = 1265 → e1.pc = 1298) ∧ (pc = 2260 → e1.pc = 2261) ∧ (pc = 1009 → e1.pc = 1010) ∧
      (pc = 2328 → e1.pc = 2329) := by
  have rng : 574 < pc ∧ pc < 2331 := by omega
  obtain ⟨w,ent,d,n,hs,pcd⟩ := at_site hp hX he hk rng.1 rng.2
  have sites := site_ld d.site (by rw [← pcd]; exact hpc)
  have key (a s2 : Softmax.Site) (site : d.site = a) (ne : s2 ≠ .epilogue)
      (rule : a = .ldS ∧ s2 = .waitLd ∨ a = .ldO ∧ s2 = .waitLdO ∨ a = .tmemSt ∧ s2 = .tmemWait ∨
        a = .stO ∧ s2 = .waitStO) : e1.pc = s2.pc := by
    obtain ⟨d1,n',hs1,s1⟩ := soft_forward hp hX hf he hs g1 n1 (fun dn st => det_go site rule st) ne
    have p1 := event_pcU (fun g h => thread_sound hp h) hX g1 hs1 n1
    change e1.pc = d1.site.pc at p1
    rw [p1, s1]
  obtain ⟨s1,s2,s3,s4⟩ := sites
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · exact key _ _ (s1 (by rw [← pcd]; exact h)) (by decide) (.inl ⟨rfl,rfl⟩)
  · exact key _ _ (s2 (by rw [← pcd]; exact h)) (by decide) (.inr (.inl ⟨rfl,rfl⟩))
  · exact key _ _ (s3 (by rw [← pcd]; exact h)) (by decide) (.inr (.inr (.inl ⟨rfl,rfl⟩)))
  · exact key _ _ (s4 (by rw [← pcd]; exact h)) (by decide) (.inr (.inr (.inr ⟨rfl,rfl⟩)))


private theorem epi_load (s : Epilogue.Site) (h : s.pc = 2607) : s = .load := by
  cases s <;> first | rfl | (exfalso; revert h; decide) |
    (simp only [Epilogue.Site.pc, Epilogue.storePc] at h; omega)

/-- **After the epilogue's load comes its wait.** -/
private theorem epi_next {i k e1} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,i)=some ⟨2607,k⟩) (hk : ∀ f, k≠.ub f) (g1 : X.get (g,i+1)=some e1)
    (n1 : ∀ f, e1.kind≠.ub f) : e1.pc = 2608 := by
  obtain ⟨w,ent,d,n,t,ins,u,hs,-,-,pcd,-⟩ := epilogue_event_entry hp hX hf he hk
    (by show 2565 ≤ 2607; decide)
    (by show 2607 < 2853; decide)
  have site : d.site = .load := epi_load _ pcd.symm
  obtain ⟨dn,n',hs1,step⟩ := epi_forward hp hX hf hs he g1 n1
  have p1 := event_pcU (fun g h => thread_sound hp h) hX g1 hs1 n1
  change e1.pc = dn.site.pc at p1
  obtain ⟨s,r⟩ := d
  change s = .load at site
  subst site
  simp only [Epilogue.Control.next] at step
  cases step
  exact p1

/-- **A Tensor Memory load is followed by its `wait::ld`.** -/
public theorem ld_wait {i pc a v sh e1} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (nu : Frame5.NoUbBefore X g (i+2))
    (hpc : pc = 1265 ∨ pc = 2260 ∨ pc = 2607) (he : X.get (g,i)=some ⟨pc,.tc (.ld a v sh)⟩)
    (g1 : X.get (g,i+1)=some e1) : ∃ pcw, e1 = ⟨pcw,.tc .waitLd⟩ := by
  have n1 := next_event_not_ub nu g1
  have hk : ∀ f, (Kind.tc (.ld a v sh)) ≠ .ub f := fun f => nofun
  have w : e1.pc = 1298 ∨ e1.pc = 2261 ∨ e1.pc = 2608 := by
    rcases hpc with h|h|h
    · obtain ⟨a1,-,-,-⟩ := soft_next hp hX hf he hk g1 n1 (by omega)
      exact .inl (a1 h)
    · obtain ⟨-,a2,-,-⟩ := soft_next hp hX hf he hk g1 n1 (by omega)
      exact .inr (.inl (a2 h))
    · subst h
      exact .inr (.inr (epi_next hp hX hf he hk g1 n1))
  rcases wait_kind hp hX g1 n1 (by omega) with ⟨-,eq⟩|⟨h,-⟩
  · exact ⟨_,eq⟩
  · omega

/-- **A Tensor Memory store is followed by its `wait::st`.** -/
public theorem st_wait {i pc a v sh e1} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (nu : Frame5.NoUbBefore X g (i+2))
    (hpc : pc = 1009 ∨ pc = 2328) (he : X.get (g,i)=some ⟨pc,.tc (.st a v sh)⟩)
    (g1 : X.get (g,i+1)=some e1) : ∃ pcw, e1 = ⟨pcw,.tc .waitSt⟩ := by
  have n1 := next_event_not_ub nu g1
  have hk : ∀ f, (Kind.tc (.st a v sh)) ≠ .ub f := fun f => nofun
  have w : e1.pc = 1010 ∨ e1.pc = 2329 := by
    obtain ⟨-,-,a3,a4⟩ := soft_next hp hX hf he hk g1 n1 (by omega)
    rcases hpc with h|h
    · exact .inl (a3 h)
    · exact .inr (a4 h)
  rcases wait_kind hp hX g1 n1 (by omega) with ⟨h,-⟩|⟨-,eq⟩
  · omega
  · exact ⟨_,eq⟩

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end

/-! ## Common.Export.RegLedger -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat}

/-- **The ledger of an event**: the position, the barrier-1 events and the register requests
before it satisfy `ledgerOk`. -/
theorem ledger_event {e} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (words : RoleBytes L X) (he : X.get (g,k)=some e) (hu : ∀ f, e.kind≠.ub f) :
    Lib.ledgerOk e.pc (((X.tr g).take k).countP (Execution.isBarId 1))
      (((X.tr g).take k).countP SetMaxNReg.isRequest) = true := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨s,hs,_⟩ := Frame5.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX he (fun _ f eq => hu f (congrArg Event.kind eq))
      ⟨control_tracked hp hX g k hg,fun _ _ => trivial⟩
  have nu := Frame5.noUbBefore_of_get hX he
  have len := (List.getElem?_eq_some_iff.mp he).1.le
  obtain ⟨count,ok⟩ := request_prefix hp hX words len nu hs
  rw [Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu,
    publication_prefix hp hX hg nu hs,count]
  exact state_ledger s ok

/-- The state before an event without undefined behaviour: clean, with its table invariant, at
the event's position, its request count that of the prefix. -/
private theorem event_state {e : Event} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (he : X.get (g,k)=some e) (hu : ∀ f, e.kind≠.ub f) :
    ∃ s, V5.Frame.stateAt (thread Q L) X g k=some (some s) ∧ tableInv Q L g s ∧ requestClean s ∧
      (thread Q L g).pc s=e.pc ∧ requests s=((X.tr g).take k).countP SetMaxNReg.isRequest := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨s,hs,_⟩ := Frame5.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX he (fun _ f eq => hu f (congrArg Event.kind eq))
      ⟨control_tracked hp hX g k hg,fun _ _ => trivial⟩
  have nu := Frame5.noUbBefore_of_get hX he
  have len := (List.getElem?_eq_some_iff.mp he).1.le
  obtain ⟨count,ok⟩ := request_prefix hp hX words len nu hs
  have pcs := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
  exact ⟨s,hs,reached_table hf hg nu hs,ok,pcs.symm,count.symm⟩

private theorem request_mem {pc inc n inst} (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g,k)=some ⟨pc,.setMaxReg inc n inst⟩) : pc ∈ Lib.requestPcs := by
  obtain ⟨_,bad⟩ | ⟨t,ins,o,_,code,fire⟩ := V5.Core.get_source hX he
  · cases bad
  have h := (Lib.request_fires code fire).1
  exact of_decide_eq_true (h.symm.trans rfl)

/-- The state before a request, with its role and position. -/
private theorem request_state {pc inc n inst} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (he : X.get (g,k)=some ⟨pc,.setMaxReg inc n inst⟩) :
    ∃ s, V5.Frame.stateAt (thread Q L) X g k=some (some s) ∧ tableInv Q L g s ∧
      (thread Q L g).pc s=pc ∧ requests s=((X.tr g).take k).countP SetMaxNReg.isRequest ∧
      ((DataRole s ∧ Lib.dataReq pc = true) ∨ (WorkerRole s ∧ Lib.workerReq pc = true)) := by
  obtain ⟨s,hs,tab,ok,pcs,count⟩ := event_state hp hX hf words he (fun _ => nofun)
  have hit : (thread Q L g).pc s ∈ Lib.requestPcs := pcs ▸ request_mem hX he
  have act : ∀ st nn, s = (.inl st,nn) → Startup.enterOf st = none := by
    rintro st nn rfl
    exact T5.gatedExit_none.mp tab.1.2
  refine ⟨s,hs,tab,pcs,count,?_⟩
  have grp := state_group s ok act hit
  rw [pcs] at grp
  exact grp

/-- **A request is made by the default partition at its positions, or by a worker at its.** -/
theorem request_group {pc inc n inst} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (he : X.get (g,k)=some ⟨pc,.setMaxReg inc n inst⟩) :
    (g%L.block<128 ∧ Lib.dataReq pc = true) ∨ (128≤g%L.block ∧ Lib.workerReq pc = true) := by
  have len := (List.getElem?_eq_some_iff.mp he).1.le
  obtain ⟨s,hs,_,_,_,grp⟩ := request_state hp hX hf words he
  obtain ⟨s0,n0⟩ := s
  rcases s0 with s0 | ⟨r,s0⟩
  · rcases grp with ⟨h,_⟩ | ⟨h,_⟩ <;> exact h.elim
  · rcases r with r | r
    · cases r with
      | prologue w =>
        rcases grp with ⟨_,dq⟩ | ⟨h,_⟩
        · exact .inl ⟨data_warp hp hX len hs,dq⟩
        · exact h.elim
      | dispatch w x =>
        rcases grp with ⟨h,_⟩ | ⟨_,wq⟩
        · exact h.elim
        · exact .inr ⟨(worker_warp hp hX len hs).1,wq⟩
    · rcases grp with ⟨h,_⟩ | ⟨h,_⟩ <;> exact h.elim

private theorem loader_pcs (s : Loader.Site) (h : s.pc ∈ Lib.requestPcs) :
    s.pc=2344 ∨ s.pc=2420 ∨ s.pc=2337 := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem mma_pcs (s : Mma.Site) (h : s.pc ∈ Lib.requestPcs) :
    s.pc=2422 ∨ s.pc=2555 ∨ s.pc=2337 := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem dispatch_pcs (s : Dispatch.Site) (h : s.pc ∈ Lib.requestPcs)
    (a : s≠.loaderEntry) (b : s≠.mmaEntry) :
    s.pc=2337 ∨ (s.pc=2333 ∧ s=.idleDec) ∨ (s.pc=2336 ∧ s=.idleInc) := by
  revert h a b
  cases s <;> decide

/-- **The position of a worker's request is its warp's**: warps 4 and 5 take the idle sites, warp 6
the loader's and warp 7 the MMA's. -/
theorem worker_request_warp {pc inc n inst} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (he : X.get (g,k)=some ⟨pc,.setMaxReg inc n inst⟩) (hw : 128≤g%L.block) :
    pc=2337 ∨ ((pc=2333 ∨ pc=2336) ∧ g%L.block/32<6) ∨ ((pc=2344 ∨ pc=2420) ∧ g%L.block/32=6) ∨
      ((pc=2422 ∨ pc=2555) ∧ g%L.block/32=7) := by
  have len := (List.getElem?_eq_some_iff.mp he).1.le
  obtain ⟨⟨s0,n0⟩,hs,tab,pcs,_,grp⟩ := request_state hp hX hf words he
  have hit : pc ∈ Lib.requestPcs := request_mem hX he
  rcases s0 with s0 | ⟨r,s0⟩
  · rcases grp with ⟨h,_⟩ | ⟨h,_⟩ <;> exact h.elim
  rcases r with r | r
  · cases r with
    | prologue w =>
      have : g%L.block<128 := data_warp hp hX len hs
      omega
    | dispatch w x =>
      rcases s0 with d | ⟨i,d⟩
      · obtain ⟨idle,ne1,ne2⟩ := idle_warp hp hX words len hs
        change d.site.pc=pc at pcs
        rcases dispatch_pcs d.site (pcs ▸ hit) ne1 ne2 with h | ⟨h,i⟩ | ⟨h,i⟩
        · exact .inl (pcs ▸ h)
        · exact .inr (.inl ⟨.inl (pcs ▸ h),idle (.inl i)⟩)
        · exact .inr (.inl ⟨.inr (pcs ▸ h),idle (.inr (.inr (.inr i)))⟩)
      · cases i with
        | loader _ =>
          have w6 : g%L.block/32=6 := tab.2.1
          change d.site.pc=pc at pcs
          rcases loader_pcs d.site (pcs ▸ hit) with h | h | h
          · exact .inr (.inr (.inl ⟨.inl (pcs ▸ h),w6⟩))
          · exact .inr (.inr (.inl ⟨.inr (pcs ▸ h),w6⟩))
          · exact .inl (pcs ▸ h)
        | mma _ =>
          have w7 : g%L.block/32=7 := tab.2.1
          change d.site.pc=pc at pcs
          rcases mma_pcs d.site (pcs ▸ hit) with h | h | h
          · exact .inr (.inr (.inr ⟨.inl (pcs ▸ h),w7⟩))
          · exact .inr (.inr (.inr ⟨.inr (pcs ▸ h),w7⟩))
          · exact .inl (pcs ▸ h)
  · rcases grp with ⟨h,_⟩ | ⟨h,_⟩ <;> exact h.elim

/-- **The direction and count of a request are its instruction's.** -/
theorem request_value {pc inc n inst} (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g,k)=some ⟨pc,.setMaxReg inc n inst⟩) : Lib.requestAt pc = some (inc,n) := by
  obtain ⟨_,bad⟩ | ⟨t,ins,o,_,code,fire⟩ := V5.Core.get_source hX he
  · cases bad
  have := EventFrame.fires_source_pc fire
  exact (Lib.request_fires code fire).2 inc n inst rfl

/-- **An exit follows three barrier-1 events of its thread.** -/
theorem exit_barriers {pc} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (words : RoleBytes L X) (he : X.get (g,k)=some ⟨pc,.exit⟩) :
    3≤((X.tr g).take k).countP (Execution.isBarId 1) := by
  have led := ledger_event hp hX words he (fun _ => nofun)
  obtain ⟨_,bad⟩ | ⟨_,_,_,_,code,fire⟩ := V5.Core.get_source hX he
  · cases bad
  have site := Lib.ret_pc' code fire rfl
  obtain rfl : pc=2855 := by simpa [Lib.retPcs] using site
  have h : Lib.ledgerOk 2855 (((X.tr g).take k).countP (Execution.isBarId 1))
      (((X.tr g).take k).countP SetMaxNReg.isRequest) = true := led
  have last := (Bool.and_eq_true_iff.mp h).2
  simpa using last

/-- No request is the fifth of its thread: the ledger has no position for ordinal 4. -/
private theorem request_ne_four {pc inc n inst} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (words : RoleBytes L X)
    (he : X.get (g,k)=some ⟨pc,.setMaxReg inc n inst⟩) :
    ((X.tr g).take k).countP SetMaxNReg.isRequest ≠ 4 := by
  intro four
  have led := ledger_event hp hX words he (fun _ => nofun)
  have hit := request_mem hX he
  rw [four] at led
  simp only [Lib.requestPcs,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Lib.ledgerOk,Lib.requestPcs] at led

/-- **A thread makes at most four requests**: every request is one of the first four. -/
theorem request_le_three {pc inc n inst} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (words : RoleBytes L X)
    (he : X.get (g,k)=some ⟨pc,.setMaxReg inc n inst⟩) :
    ((X.tr g).take k).countP SetMaxNReg.isRequest ≤ 3 := by
  by_contra big
  have ne := request_ne_four hp hX words he
  obtain ⟨j,x,hj,hx,hcount⟩ := PTX.CtaBarrier.countP_index (xs := (X.tr g).take k)
    (p := SetMaxNReg.isRequest) (n := 4) (by omega)
  have jk : j<k := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    simp only [List.length_take] at this
    omega
  rw [List.getElem?_take_of_lt jk] at hj
  rw [List.take_take,Nat.min_eq_left jk.le] at hcount
  obtain ⟨px,kx⟩ := x
  obtain ⟨inc',n',inst',rfl⟩ : ∃ inc n inst, kx = .setMaxReg inc n inst := by
    cases kx <;> simp_all [SetMaxNReg.isRequest]
  exact request_ne_four hp hX words (show X.get (g,j)=some _ from hj) hcount

/-- **A request is at its warp's position for its ordinal**, the ordinal at most 2 in the default
partition and 3 in a worker. -/
theorem request_pc {pc inc n inst} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (he : X.get (g,k)=some ⟨pc,.setMaxReg inc n inst⟩) :
    pc=Lib.reqPcOf (g%L.block/32) (((X.tr g).take k).countP SetMaxNReg.isRequest) ∧
      (g%L.block<128 → ((X.tr g).take k).countP SetMaxNReg.isRequest ≤ 2) ∧
      (128≤g%L.block → ((X.tr g).take k).countP SetMaxNReg.isRequest ≤ 3) := by
  have hb : L.block=256 := hp.block
  have led := ledger_event hp hX words he (fun _ => nofun)
  have three := request_le_three hp hX words he
  generalize ((X.tr g).take k).countP SetMaxNReg.isRequest = r at led three ⊢
  rcases request_group hp hX hf words he with ⟨low,dq⟩ | ⟨high,wq⟩
  · have w4 : g%L.block/32<4 := by omega
    simp only [Lib.dataReq,Bool.or_eq_true,beq_iff_eq] at dq
    rcases dq with (rfl|rfl)|rfl <;>
      simp_all [Lib.ledgerOk,Lib.requestPcs,Lib.reqPcOf]
  · have w4 : ¬ g%L.block/32<4 := by omega
    have w8 : g%L.block/32<8 := by
      have := Nat.mod_lt g (show L.block>0 by omega)
      omega
    refine ⟨?_,fun h => by omega,fun _ => three⟩
    simp only [Lib.reqPcOf,w4,↓reduceIte]
    rcases worker_request_warp hp hX hf words he high with rfl | ⟨pcs,w⟩ | ⟨pcs,w⟩ | ⟨pcs,w⟩ <;>
      first
      | (rcases pcs with rfl | rfl <;>
          simp_all [Lib.ledgerOk,Lib.requestPcs] <;> split_ifs <;> omega)
      | (simp_all [Lib.ledgerOk,Lib.requestPcs])

private theorem startup_ne (s : Startup.Site) : s.pc≠2855 := by
  cases s <;> first | decide | (rename_i r; cases r <;> decide)

private theorem loader_ne (s : Loader.Site) : s.pc≠2855 := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem mma_ne (s : Mma.Site) : s.pc≠2855 := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem epilogue_exit (s : Epilogue.Site) (h : s.pc=2855) : Epilogue.requestPhase s=3 := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem dispatch_ret (s : Dispatch.Site) (h : s.pc=2855) : s=.ret := by
  revert h
  cases s <;> decide

/-- **An exiting thread has made its requests**: three in the default partition, four in a
worker. -/
theorem exit_requests {pc} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) (he : X.get (g,k)=some ⟨pc,.exit⟩) :
    (g%L.block<128 → 3≤((X.tr g).take k).countP SetMaxNReg.isRequest) ∧
      (128≤g%L.block → 4≤((X.tr g).take k).countP SetMaxNReg.isRequest) := by
  have len := (List.getElem?_eq_some_iff.mp he).1.le
  have site : pc=2855 := by
    obtain ⟨_,bad⟩ | ⟨_,_,_,_,code,fire⟩ := V5.Core.get_source hX he
    · cases bad
    simpa [Lib.retPcs] using Lib.ret_pc' code fire rfl
  obtain ⟨⟨s0,n0⟩,hs,tab,ok,pcs,count⟩ := event_state hp hX hf words he (fun _ => nofun)
  rw [← count]
  rcases s0 with s0 | ⟨r,s0⟩
  · exact absurd (pcs.trans site) (startup_ne _)
  rcases r with r | r
  · cases r with
    | prologue w =>
      have low : g%L.block<128 := data_warp hp hX len hs
      refine ⟨fun _ => ?_,fun h => by omega⟩
      rcases s0 with d | ⟨ent,d | ⟨u,d⟩⟩
      · have := d.site.pc_range
        change d.site.pc=pc at pcs
        omega
      · have := d.site.pc_range
        change d.site.pc=pc at pcs
        rcases this with h | h
        · omega
        · have e : (Softmax.Site.epilogue).pc=2565 := rfl
          rw [h] at pcs
          omega
      · change Epilogue.requestPhase d.site ≥ 3
        change d.site.pc=pc at pcs
        rw [epilogue_exit d.site (pcs.trans site)]
    | dispatch w x =>
      have high : 128≤g%L.block := (worker_warp hp hX len hs).1
      refine ⟨fun h => by omega,fun _ => ?_⟩
      rcases s0 with d | ⟨i,d⟩
      · change d.site.pc=pc at pcs
        obtain ⟨_,_,_,late⟩ := ok
        have := late (by rw [dispatch_ret d.site (pcs.trans site)]; exact .inr (.inr rfl))
        change 4 ≤ 3*d.round + Dispatch.requestOffset d.site
        rw [dispatch_ret d.site (pcs.trans site)]
        change 4 ≤ 3*d.round + 1
        omega
      · cases i with
        | loader _ => exact absurd (pcs.trans site) (loader_ne _)
        | mma _ => exact absurd (pcs.trans site) (mma_ne _)
  · exact ok.elim

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end

/-! ## Common.Export.BcastExit -/

section

public section

/-! # No lane of a warp has exited before a warp-index broadcast

A data lane that makes the broadcast of a Softmax round (pc 1261) is below the launch's trip
count, and a data lane exits only after every shuffle of the rounds. A data lane that makes the
epilogue's broadcast (pc 2603) has not skipped it, so no data lane of its CTA exits without having
made it either. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX

private theorem shfl4_site (s : Softmax.Site) (h : s.pc=1261) : s=.shfl4 := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem epi_shfl_site (s : Epilogue.Site) (h : s.pc=2603) : s=.shfl := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- **A lane that makes a warp-index broadcast has no data lane of its CTA gone before its
shuffle.** -/
public theorem bcast_not_exited {Q L m X g k h n pc mode a b c recv ok} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (site : pc=1261 ∨ pc=2603) (get : X.get (g,k)=some ⟨pc,.shfl mode a b c recv ok⟩)
    (count : ((X.tr g).take k).countP Execution.isShfl=n)
    (lh : h%L.block<128) (cta : h/L.block=g/L.block) : ¬ ShflExited X h n := by
  rintro ⟨v,pc',exit,low⟩
  have clean : ∀ f, (Event.mk pc (.shfl mode a b c recv ok)).kind≠.ub f := fun _ => nofun
  have hg := V5.Frame.lt_of_get hX get
  have len := (List.getElem?_eq_some_iff.mp get).1.le
  have nu := Frame5.noUbBefore_of_get hX get
  obtain ⟨total,after⟩ := Softmax.Export.exit_shuffles hp hX exit lh
  rw [cta] at total after
  rcases site with rfl|rfl
  · obtain ⟨w,ent,d,cnt,hs,at_pc⟩ := at_site hp hX get clean (by show 574<1261; omega)
      (by show 1261<2331; omega)
    have dsite : d.site=.shfl4 := shfl4_site _ at_pc.symm
    have ord := shfl_ordinal hp hX len hs nu
    have limit := reached_limit hp hX hg len hs
    have inv := reached_table hf hg nu hs
    have q : Softmax.Control.Inv ent (g%L.block) d := inv.1.1
    have below : d.i<ent.limit := by
      exact q.loop (by rw [dsite]; nofun) (by rw [dsite]; nofun) (by rw [dsite]; nofun)
        (fun _ => by rw [dsite]; nofun)
    have cnt_eq : cnt .shfl=((X.tr g).take k).countP Execution.isShfl := fcount hs _
    simp only [Softmax.shflCount,dsite,Softmax.shflInRound] at ord
    have lt := Lib.shflBase_lt below
    rw [limit] at lt
    omega
  · obtain ⟨s,hs,_⟩ := Frame5.good_stateU (J := fun _ _ => True)
      (fun g hg => thread_sound hp hg) hX get (fun _ f h => clean f (congrArg Event.kind h))
      ⟨control_tracked hp hX g k hg,fun _ _ => trivial⟩
    have loc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX get hs clean
    have hi := (reached_table hf hg nu hs).1
    have loc' : (2603:Nat)=(thread Q L g).pc s := loc
    have pl : Placement s 2603 := by rw [loc']; exact state_role s
    obtain ⟨w,ent,d,n',rfl⟩ := pl.epilogue (by omega) (by omega) hi
    have dsite : d.site=.shfl := epi_shfl_site _ loc.symm
    obtain ⟨exact,-,-⟩ := shfl_epi hp hX len hs nu
    have cnt_eq : n' .shfl=((X.tr g).take k).countP Execution.isShfl := fcount hs _
    obtain ⟨-,live⟩ := tc_inv hp hX hf hg len hs nu
    have skip := live (.inl dsite)
    have lim := reached_loop hp hX hg len hs
    have nz : Lib.blocksOf Q L (g/L.block)≠0 := by
      have : decide (ent.limit=0)=false := lim.2.symm.trans skip
      rw [←lim.1]
      simpa using this
    have := exact (.inr dsite)
    have bound := after nz
    rw [lim.1] at this
    dsimp only at this
    omega

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end

/-! ## Common.WorkerRefStep -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.Proof

/-- One step under a worker call. The poll counts are the outer, continuously
counted ledger, including on the last step before returning to dispatch. -/
theorem worker_ref_step {Q L m X g k w x i d dn n ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (bytes : CountBytes Q L X)
    (he : X.get (g,k)=some ev) (hu : ∀ f, ev.kind≠.ub f)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (workerState w x i d n)))
    (ok : workerInv Q L g w x (.inr ⟨i,d⟩) n)
    (move : (workerFrag5 Q L g w x i).next d ev=some (some dn)) :
    workerInv Q L g w x (.inr ⟨i,dn⟩) (V5.SiteMachine.bump cls n ev) := by
  have hg := lt_of_get hX he
  have bound := Lib.blocksOf_lt hp hg
  have pc := event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
  cases i with
  | loader r =>
    obtain ⟨warp,ref,polls,pages,r0⟩ := ok
    have range : Iface.preloadCount Q L (g/L.block) ≤ iterCount Q L (g/L.block) :=
      (Nat.min_le_right ..).trans (Nat.min_le_right ..)
    have val := loader_response hp hX bytes he hs
    change iterCount Q L (g/L.block)<2^31 at bound
    have update := Loader.polls_next bound range ref move pc
    refine ⟨warp,Loader.ref_next bound range ref val move,?_,
      Loader.pageRef_next pages (loader_page_response hp hX he hs ref) move,r0⟩
    rw [update,←polls]
    rfl
  | mma r =>
    obtain ⟨warp,ref,first,second,fin,r0⟩ := ok
    obtain ⟨_,_,_,_,inv,_,_⟩ := fired_siteU (fun g hg => thread_sound hp hg) hX he hs hu
    have val := fun site a bs v kind hw => mma_response hp hX bytes he hs site
      (a := a) (bs := bs) (v := v) kind hw
    have update := Mma.polls_next inv.1 move
    rw [mma_poll_receipt _ _ pc] at update
    refine ⟨warp,Mma.ref_next ref val move,?_,?_,?_,r0⟩
    · rw [update]
      change n (.poll 2462) + (if V5.okPollAt 2462 ev then 1 else 0) =
        (Mma.polls d).1 + (V5.okPollAt 2462 ev).toNat
      rw [first]
      cases V5.okPollAt 2462 ev <;> rfl
    · rw [update]
      change n (.poll 2510) + (if V5.okPollAt 2510 ev then 1 else 0) =
        (Mma.polls d).2 + (V5.okPollAt 2510 ev).toNat
      rw [second]
      cases V5.okPollAt 2510 ev <;> rfl
    · have step := Mma.fin_next (L := L) (g := g) move
      change n (.atPc 2550) + (if ev.pc == 2550 then 1 else 0) +
        (n (.atPc 2551) + (if ev.pc == 2551 then 1 else 0)) = _
      rw [step, pc]
      cases h1 : (d.site.pc == 2550) <;> cases h2 : (d.site.pc == 2551) <;> simp <;> omega

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.Export.BcastWord -/

section

/-! # The broadcast word names the warp

A data lane that received the warp-index broadcast of a Softmax round (pc 1261) or of the epilogue
(pc 2603) received the warp index of its warp (`bcast_names`): the source of the index shuffle is
lane zero of the warp, whose shuffle of the same ordinal is at the same pc (or is a prologue
broadcast, which sends the warp index too) and sends the register that holds the warp index. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX.V5.Core (b32)
open PTX PTX.Proof

/-- The softmax code never writes the warp-index register. -/
private theorem warp_kept : 464 ∉ Ref.Softmax.softmaxWrites := by
  decide +kernel

private theorem soft_operand {Q L m X g k mode a b c recv ok} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (get : X.get (g,k)=some ⟨1261,.shfl mode a b c recv ok⟩) : a=b32 (g%L.block/32) := by
  have clean : ∀ f, (Event.mk 1261 (.shfl mode a b c recv ok)).kind≠.ub f := fun _ => nofun
  obtain ⟨w,ent,d,n,hs,pc⟩ := at_site hp hX get clean (by show 574<1261; decide)
    (by show 1261<2331; decide)
  change 1261=d.site.pc at pc
  obtain ⟨t,ins,o,ht,-,hc,fire⟩ := thread_fired hp hX get hs (fun _ => nofun)
  obtain ⟨R0,⟨-,hK⟩,-,-,-,-,hF,-⟩ := ht
  change kernel.code[d.site.pc]?=some ins at hc
  rw [←pc] at hc
  obtain rfl := Option.some.inj (hc.symm.trans (code_at% 1261))
  change Fires d.site.pc _ _ o at fire
  rw [←pc] at fire
  obtain ⟨same,-,-,-⟩ := Lib.shfl_operand (n := 0) rfl rfl fire rfl
  have reg : t.regs 464=some (b32 (g%L.block/32)) := by
    rw [hF 464 warp_kept]
    have h := hK.warp
    rwa [Ref.Epilogue.rWarp_eq] at h
  exact Option.some.inj (same.symm.trans reg)

private theorem epi_at {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (get : X.get (g,k)=some ev) (clean : ∀ f, ev.kind≠.ub f) (pc : ev.pc=2603) :
    ∃ w ent d n, V5.Frame.stateAt (thread Q L) X g k=some (some (epiState w ent d n)) ∧
      d.site.pc=2603 := by
  have hg := V5.Frame.lt_of_get hX get
  have nu := Frame5.noUbBefore_of_get hX get
  obtain ⟨s,hs,_⟩ := Frame5.good_stateU (J := fun _ _ => True)
    (fun g hg => thread_sound hp hg) hX get (fun _ f h => clean f (congrArg Event.kind h))
    ⟨control_tracked hp hX g k hg,fun _ _ => trivial⟩
  have loc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX get hs clean
  have loc' : (2603:Nat)=(thread Q L g).pc s := pc ▸ loc
  have pl : Placement s 2603 := by rw [loc']; exact state_role s
  obtain ⟨w,ent,d,n,rfl⟩ := pl.epilogue (by omega) (by omega) (reached_table hf hg nu hs).1
  exact ⟨w,ent,d,n,hs,loc'.symm⟩

private theorem epi_site (s : Epilogue.Site) (h : s.pc=2603) : s=.shfl := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem epi_operand {Q L m X g k mode a b c recv ok} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (get : X.get (g,k)=some ⟨2603,.shfl mode a b c recv ok⟩) : a=b32 (g%L.block/32) := by
  obtain ⟨w,ent,d,n,hs,pc⟩ := epi_at hp hX hf get (fun _ => nofun) rfl
  obtain ⟨t,ins,o,ht,-,hc,fire⟩ := thread_fired hp hX get hs (fun _ => nofun)
  change kernel.code[d.site.pc]?=some ins at hc
  rw [pc] at hc
  obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2603))
  change Fires d.site.pc _ _ o at fire
  rw [pc] at fire
  obtain ⟨same,-,-,-⟩ := Lib.shfl_operand (n := 0) rfl rfl fire rfl
  obtain ⟨s,v⟩ := d
  obtain rfl := epi_site s pc
  obtain ⟨-,-,-,-,⟨-,-,-,-,reg,-⟩⟩ := ht
  rw [Ref.Epilogue.rWarp_eq] at reg
  exact Option.some.inj (same.symm.trans reg)

private theorem psh_word {Q L m X q j pc' a' b' c' r' o'} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (get : X.get (q,j)=some ⟨pc',.shfl .idx a' b' c' r' o'⟩) (psh : pc'∈[202,244,286]) :
    a'=b32 (q%L.block/32) := by
  obtain ⟨_,_,e⟩ := psh_event hp hX get (fun _ => nofun) psh
  simpa using congrArg (fun ev => match ev.kind with | .shfl _ a _ _ _ _ => a | _ => a') e

private theorem epi_pc (s : Epilogue.Site) (h : s.pc∈Lib.shflPcs) : s.pc=2603 := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem round_lt (s : Softmax.Site) (i : Nat) (shuf : s.isShuffle=true)
    (prev : Softmax.needsPrevious s = true → 0 < i) :
    Lib.shflBase i + Softmax.shflInRound s i < Lib.shflBase (i+1) := by
  cases s <;> simp only [Softmax.Site.isShuffle] at shuf <;> try contradiction
  all_goals simp only [Softmax.needsPrevious] at prev
  all_goals simp only [Softmax.shflInRound,Lib.shflBase]
  all_goals split <;> split <;> first | omega | (have := prev trivial; omega)

private theorem shuffle_of (s : Softmax.Site) (h : s.pc∈Lib.shflPcs) : s.isShuffle=true := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem loop_below {ent : Softmax.Control.Entry} {t : Nat} {d : Softmax.Control.D}
    (inv : Softmax.Control.Inv ent t d) (shuf : d.site.isShuffle=true) : d.i<ent.limit := by
  have key : ∀ s : Softmax.Site, s.isShuffle=true →
      s≠.epilogue ∧ s≠.setMaxReg ∧ s≠.bar0 ∧ ∀ j, s≠.pre j := by
    intro s h
    cases s <;> simp_all [Softmax.Site.isShuffle]
  obtain ⟨h1,h2,h3,h4⟩ := key _ shuf
  exact inv.loop h1 h2 h3 h4

set_option maxRecDepth 10000 in
/-- The partner of the epilogue's broadcast sends the warp index of its own warp. -/
private theorem epi_partner {Q L m X g k q j pc' mode a b c recv ok a' b' c' r' o'}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (get : X.get (g,k)=some ⟨2603,.shfl mode a b c recv ok⟩)
    (low : q%L.block<128) (cta : q/L.block=g/L.block)
    (get' : X.get (q,j)=some ⟨pc',.shfl .idx a' b' c' r' o'⟩)
    (count : ((X.tr q).take j).countP Execution.isShfl=
      ((X.tr g).take k).countP Execution.isShfl) : a'=b32 (q%L.block/32) := by
  have cleanj : ∀ f, (Event.mk pc' (.shfl .idx a' b' c' r' o')).kind≠.ub f := fun _ => nofun
  obtain ⟨w,ent,d,n,hs,dpc⟩ := epi_at hp hX hf get (fun _ => nofun) rfl
  have hg := V5.Frame.lt_of_get hX get
  have len := (List.getElem?_eq_some_iff.mp get).1.le
  have nu := Frame5.noUbBefore_of_get hX get
  have exact := (shfl_epi hp hX len hs nu).1 (Or.inr (epi_site _ dpc))
  have cnt : n .shfl=((X.tr g).take k).countP Execution.isShfl := fcount hs _
  have lim := reached_limit hp hX hg len hs
  have hq := V5.Frame.lt_of_get hX get'
  have lenj := (List.getElem?_eq_some_iff.mp get').1.le
  have nuj := Frame5.noUbBefore_of_get hX get'
  have listed : pc'∈Lib.shflPcs := by
    have := Lib.shfl_event hX get' (fun _ => nofun)
    simpa [Execution.isShfl] using this
  obtain ⟨sj,hsj,_⟩ := Frame5.good_stateU (J := fun _ _ => True)
    (fun g hg => thread_sound hp hg) hX get' (fun _ f h => cleanj f (congrArg Event.kind h))
    ⟨control_tracked hp hX q j hq,fun _ _ => trivial⟩
  have locj := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX get' hsj cleanj
  have cj : ((X.tr q).take j).countP Execution.isShfl=
      1+Iface.preloadCount Q L (g/L.block)+Lib.shflBase ent.limit := by
    rw [count,←cnt,exact]
  have cls : pc'∈[202,244,286] ∨ pc'<27 ∨ (574<pc' ∧ pc'<2331) ∨ (pc'=2464 ∨ pc'=2512) ∨
      pc'=2603 := by
    simp only [Lib.shflPcs,List.mem_cons,List.not_mem_nil,or_false] at listed ⊢
    omega
  rcases cls with psh|st|soft|work|epi
  · exact psh_word hp hX get' psh
  · exfalso
    obtain ⟨t,n2,rfl⟩ := (locj ▸ state_role sj).startup (by change pc'<27; omega)
    have one := shfl_startup_exact hp hX lenj hsj nuj
    have c2 : n2 .shfl=((X.tr q).take j).countP Execution.isShfl := fcount hsj _
    obtain ⟨st,tt,xx,ww⟩ := t
    cases st with
    | enter r =>
      change pc'=Startup.Entry.pc r at locj
      subst locj
      cases r <;> revert listed <;> decide
    | _ => dsimp only at one; omega
  · exfalso
    obtain ⟨w2,ent2,d2,n2,hs2,pc2⟩ := at_site hp hX get' cleanj soft.1 soft.2
    have o := shfl_ordinal hp hX lenj hs2 nuj
    have c2 : n2 .shfl=((X.tr q).take j).countP Execution.isShfl := fcount hs2 _
    have lim2 := reached_limit hp hX hq lenj hs2
    have inv := (reached_table hf hq nuj hs2).1.1
    have shuf := shuffle_of d2.site (pc2 ▸ listed)
    have below := loop_below inv shuf
    have lt := round_lt d2.site d2.i shuf (shfl_previous hp hX lenj hs2 nuj)
    have mono : Lib.shflBase (d2.i+1)≤Lib.shflBase ent2.limit := by
      unfold Lib.shflBase
      split <;> split <;> omega
    have pre : Iface.preloadCount Q L (q/L.block)=Iface.preloadCount Q L (g/L.block) := by
      rw [cta]
    have lims : ent2.limit=ent.limit := by rw [lim2,lim,cta]
    simp only [Softmax.shflCount] at o
    have e1 := c2.trans cj
    rw [lims] at mono
    omega
  · exfalso
    obtain ⟨w2,x2,r2,d2,n2,hs2,-⟩ := worker_event hp hX hf get' cleanj
      (by change 2344<pc'; omega) (by change pc'<2557; omega) (by change pc'≠2422; omega)
    have := worker_warp hp hX lenj hs2
    dsimp only at this
    omega
  · subst epi
    exact epi_operand hp hX hf get'

/-- **The word a warp-index broadcast delivered names the warp**: a data lane that made the
Softmax round's broadcast (pc 1261) or the epilogue's (pc 2603) as its `n`-th shuffle received the
warp index of its warp. -/
public theorem bcast_names {Q L m X g n P w} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (site : P=1261 ∨ P=2603) (at_ : Lib.ShflAt X g P n w) (lane : g%L.block<128) :
    w=b32 (g%L.block/32) := by
  obtain ⟨j,a,ok,get,cnt⟩ := at_
  have hb32 : L.block%32=0 := by rw [hp.block]
  have hg := V5.Frame.lt_of_get hX get
  have hz : (shflSource .idx (laneOf L g) 0 31).1=0 := by simp [shflSource]
  have srcl := Step.shflSource_lt ShflMode.idx
    (show laneOf L g<32 from Nat.mod_lt _ (by decide)) 0 31
  obtain ⟨hh,hw,hcta,hlane,_⟩ := Proof.Export.V5Facts.lane_facts hb32 hg rfl srcl
  rw [hz] at hh hw hcta hlane
  have lowh : (g-laneOf L g+0)%L.block<128 := by rw [hp.block] at hw lane ⊢; omega
  obtain ⟨-,src|ex⟩ := hX.shfl g j n P .idx a 0 31 w ok get ⟨⟨_,_,_,_,_,_,_,get⟩,cnt⟩
  swap
  · rw [hz] at ex
    exact (bcast_not_exited hp hX hf site get cnt lowh hcta ex).elim
  obtain ⟨j1,p',b',c',r',o',rank,got⟩ := src
  rw [hz] at got rank
  have count := rank.2.trans cnt.symm
  rw [←hw]
  rcases site with rfl|rfl
  · rcases Softmax.Export.partner_site hp hX hf get (Or.inl rfl) lowh hcta got count with h|h
    · subst h
      exact soft_operand hp hX got
    · exact psh_word hp hX got h
  · exact epi_partner hp hX hf get lowh hcta got count

end PTX.Kernels.InklingRelDecode.Proof.Export

end

/-! ## Common.MmaScript -/

section

public section

/-! # The collectives of the MMA warp

The startup's shuffle, then the halves of the loop (the QK half of iteration 0, then for each
later iteration its QK half while there are blocks left and its PV half), each with four
collectives (the barrier, the broadcast, the second barrier and the election), then the two final
collectives. `mmaCn lim n` is the pc of the `n`-th, `mmaSlot lim n` its time. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

/-- The four collective sites of a half (`true`: QK, `false`: PV). -/
@[expose] def mmaFam (k : Bool) (q : Nat) : Mma.Site :=
  ((if k then [Mma.Site.qkBar, .qkShfl, .qkBar2, .qkElect]
    else [.pvBar, .pvShfl, .pvBar2, .pvElect])[q]?).getD .dispatch

/-- Half `H` of the loop is a QK half. -/
@[expose] def mmaKind (lim H : Nat) : Bool := decide (H = 0 ∨ (H % 2 = 1 ∧ (H + 1) / 2 < lim))

/-- The site of the `n`-th collective of the loop. -/
@[expose] def mmaHalf (lim n : Nat) : Mma.Site := mmaFam (mmaKind lim ((n - 1) / 4)) ((n - 1) % 4)

@[expose] def mmaCn (lim n : Nat) : Option Nat :=
  if n = 0 then some 17 else if n ≤ 8 * lim then some (mmaHalf lim n).pc
  else if n = 8 * lim + 1 then some 2550 else if n = 8 * lim + 2 then some 2551 else none

@[expose] def mmaSlot (lim n : Nat) : Nat :=
  if n = 0 then 24 else if n ≤ 8 * lim then
    Mma.slotTime (((n - 1) / 4 + 1) / 2) + (mmaHalf lim n).position
  else if n = 8 * lim + 1 then Lib.Slots.finish - 100 else Lib.Slots.finish - 96

/-- The half (`true`: QK) of a loop site and the collectives it has made of it. -/
@[expose] def Mma.Site.fam : Mma.Site → Option (Bool × Nat)
  | .qkBar => some (true, 0) | .kvWait | .qkShfl => some (true, 1) | .qkBar2 => some (true, 2)
  | .qkElect => some (true, 3) | .qk _ | .qkCommit => some (true, 4)
  | .pvBar => some (false, 0) | .pWait | .pvShfl => some (false, 1) | .pvBar2 => some (false, 2)
  | .pvElect => some (false, 3) | .pv _ | .pvCommit1 | .pvCommit2 => some (false, 4)
  | _ => none

/-- The index of the half a loop site of iteration `i` is in. -/
@[expose] def mmaHalfIdx (k : Bool) (i lim : Nat) : Nat :=
  if k then 2 * i - 1 else min (2 * i) (2 * lim - 1)

/-- The static facts of a loop site against its half's four collectives. -/
@[expose] def famCheck (s : Mma.Site) : Bool :=
  match s.fam with
  | none => true
  | some (k, q) =>
    (!s.coll || (decide (q < 4) && mmaFam k q == s)) &&
    (s.coll || (List.range 4).all fun q' => decide (q' < q) ||
      decide (s.position < (mmaFam k q').position)) && (!k || decide (s.position < 14))

theorem famCheck_all (s : Mma.Site) : famCheck s = true := by
  cases s <;> first | decide +kernel | (rename_i j; revert j; decide +kernel)

theorem mma_pos_le (s : Mma.Site) : s.position ≤ 28 := by
  cases s <;> first | decide +kernel | (rename_i j; revert j; decide +kernel)

private theorem fam_coll : ∀ k q, q < 4 → (mmaFam k q).coll = true := by decide +kernel

theorem mmaCn_warp {lim n x : Nat} (h : mmaCn lim n = some x) : isWarpAt x = true := by
  unfold mmaCn at h
  split_ifs at h with h0 h1 h2 h3
  · cases h; decide +kernel
  · cases h; rw [mma_coll]; exact fam_coll _ _ (Nat.mod_lt _ (by omega))
  · cases h; decide +kernel
  · cases h; decide +kernel

private theorem kind_iff {lim H : Nat} : mmaKind lim H = true ↔
    (H = 0 ∨ (H % 2 = 1 ∧ (H + 1) / 2 < lim)) := by simp [mmaKind]

/-- **A site of the loop** of iteration `i` is at the script position of its half. -/
theorem mma_loop_facts {lim i : Nat} {s : Mma.Site} {k : Bool} {q : Nat}
    (hf : s.fam = some (k, q)) (hb : lim ≤ 2147483646)
    (hk : k = true → i < lim) (hv : k = false → 0 < i ∧ i ≤ lim) :
    ScriptFacts (mmaCn lim) (mmaSlot lim) (1 + 4 * mmaHalfIdx k i lim + q) s.pc
      (Mma.slotTime i + s.position) := by
  have chk := famCheck_all s
  have pb := mma_pos_le s
  simp only [famCheck, hf, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at chk
  obtain ⟨⟨c1, c2⟩, c3⟩ := chk
  have hH : mmaHalfIdx k i lim < 2 * lim ∧ mmaKind lim (mmaHalfIdx k i lim) = k ∧
      (mmaHalfIdx k i lim + 1) / 2 = i := by
    cases k
    · obtain ⟨h1, h2⟩ := hv rfl
      simp only [mmaHalfIdx, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by omega, ?_, by omega⟩
      simp only [mmaKind, decide_eq_false_iff_not]
      omega
    · have := hk rfl
      simp only [mmaHalfIdx, ↓reduceIte]
      refine ⟨by omega, ?_, by omega⟩
      simp only [mmaKind, decide_eq_true_eq]
      omega
  obtain ⟨hlt, hkind, hit⟩ := hH
  generalize mmaHalfIdx k i lim = H at *
  by_cases hc : s.coll = true
  · obtain ⟨hq, hsite⟩ := c1.resolve_left (by simp [hc])
    have n1 : 1 ≤ 1 + 4 * H + q := by omega
    have n2 : 1 + 4 * H + q ≤ 8 * lim := by omega
    have e1 : (1 + 4 * H + q - 1) / 4 = H := by omega
    have e2 : (1 + 4 * H + q - 1) % 4 = q := by omega
    have hh : mmaHalf lim (1 + 4 * H + q) = s := by
      simp only [mmaHalf, e1, e2, hkind, hsite]
    refine ⟨?_, fun _ => ?_, fun h => absurd h (by rw [mma_coll, hc]; simp)⟩
    · rw [mma_coll, hc]
      simp only [mmaCn, show ¬ 1 + 4 * H + q = 0 by omega, n2, hh, ↓reduceIte]
    · simp only [mmaSlot, show ¬ 1 + 4 * H + q = 0 by omega, n2, hh, e1, hit, ↓reduceIte]
  · have hf' : s.coll = false := by simpa using hc
    have wf : isWarpAt s.pc = false := by rw [mma_coll, hf']
    obtain ⟨hl⟩ : Nonempty (∀ q' < 4, q' < q ∨ s.position < (mmaFam k q').position) :=
      ⟨fun q' h => by simpa using c2.resolve_left (by simp [hf']) q' h⟩
    refine ⟨?_, fun h => absurd h (by simp [wf]), fun _ n hn hle => ?_⟩
    · simp only [wf, Bool.false_eq_true, false_iff]
      intro h
      have := mmaCn_warp h
      simp [wf] at this
    · have n0 : n ≠ 0 := by omega
      have st : ∀ x, Mma.slotTime x = 1100 + 400 * x := fun x => by
        simp [Mma.slotTime, Lib.Slots.mma, Lib.Slots.frame, Lib.Slots.stride]; omega
      have fin : Lib.Slots.finish = 1000 + 400 * 8589934596 := by
        simp [Lib.Slots.finish, Lib.Slots.frame, Lib.Slots.stride]
      by_cases hin : n ≤ 8 * lim
      · simp only [mmaSlot, n0, hin, ↓reduceIte, mmaHalf, st]
        generalize hH' : (n - 1) / 4 = H'
        generalize hq' : (n - 1) % 4 = q'
        have hq4 : q' < 4 := by omega
        have hHH : H ≤ H' := by omega
        have hH2 : H' < 2 * lim := by omega
        by_cases hsame : H' = H
        · subst hsame
          rw [hkind]
          have := (hl q' hq4).resolve_left (by omega)
          rw [← hit] at *
          omega
        · by_cases hi' : (H' + 1) / 2 = i
          · have kT : k = true := by
              cases k
              · simp only [mmaKind, decide_eq_false_iff_not] at hkind
                omega
              · rfl
            subst kT
            simp only [mmaKind, decide_eq_true_eq] at hkind
            have k' : mmaKind lim H' = false := by
              simp only [mmaKind, decide_eq_false_iff_not]; omega
            rw [k']
            have := c3.resolve_left (by simp)
            have : 14 ≤ (mmaFam false q').position := by
              have : ∀ q, q < 4 → 14 ≤ (mmaFam false q).position := by decide +kernel
              exact this q' hq4
            omega
          · omega
      · have hn12 : n = 8 * lim + 1 ∨ n = 8 * lim + 2 := by
          by_contra hne
          apply Option.isSome_iff_ne_none.mp hn
          simp [mmaCn, n0, hin, show n ≠ 8 * lim + 1 by omega, show n ≠ 8 * lim + 2 by omega]
        have hfin : Mma.slotTime i + s.position < Lib.Slots.finish - 100 := by
          rw [st, fin]; omega
        unfold mmaSlot
        split_ifs <;> omega

/-- The ledger's count at a site of the loop. -/
theorem mma_loop_count {d : Mma.D} {n : Cls → Nat} {k : Bool} {q : Nat}
    (hf : d.site.fam = some (k, q)) (hs : d.site.skipped = 0) (inv : Mma.Inv d)
    (p1 : n (.poll 2462) = (Mma.polls d).1) (p2 : n (.poll 2510) = (Mma.polls d).2)
    (fin : n (.atPc 2550) + n (.atPc 2551) = d.site.fin)
    (cnt : n .coll + Mma.remain d.site + n .skip = 1 + 4 * (n (.poll 2462) + n (.poll 2510)) +
      n (.atPc 2550) + n (.atPc 2551) + d.site.waiting) (sk : n .skip = 0) :
    n .coll = 1 + 4 * mmaHalfIdx k d.i d.limit + q := by
  obtain ⟨s, i, w⟩ := d
  cases s <;> simp only [Mma.Site.fam, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hf <;>
    simp only [Mma.Inv, Mma.Site.fin, Mma.Site.waiting, Mma.remain, Mma.Site.skipped] at * <;>
    simp only [Mma.polls, mmaHalfIdx, Mma.D.limit] at * <;>
    obtain ⟨rfl, rfl⟩ := hf <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem mmaCn_fin1 (lim : Nat) : mmaCn lim (8 * lim + 1) = some 2550 := by
  simp [mmaCn]

private theorem mmaCn_fin2 (lim : Nat) : mmaCn lim (8 * lim + 2) = some 2551 := by
  simp [mmaCn]

private theorem mmaSlot_fin1 (lim : Nat) : mmaSlot lim (8 * lim + 1) = Lib.Slots.finish - 100 := by
  simp [mmaSlot]

private theorem mmaSlot_fin2 (lim : Nat) : mmaSlot lim (8 * lim + 2) = Lib.Slots.finish - 96 := by
  simp [mmaSlot]

/-- What the ledger and the references say of the MMA lane's counts at a state. -/
@[expose] def MmaCounts (d : Mma.D) (n : Cls → Nat) : Prop :=
  n (.poll 2462) = (Mma.polls d).1 ∧ n (.poll 2510) = (Mma.polls d).2 ∧
  n (.atPc 2550) + n (.atPc 2551) = d.site.fin ∧
  n .coll + Mma.remain d.site + n .skip = 1 + 4 * (n (.poll 2462) + n (.poll 2510)) +
    n (.atPc 2550) + n (.atPc 2551) + d.site.waiting ∧ n .skip = 0 ∧ d.site.skipped = 0

private theorem mma_off {lim c pc clk : Nat} (hpc : isWarpAt pc = false)
    (hlt : ∀ n, (mmaCn lim n).isSome = true → c ≤ n → clk < mmaSlot lim n) :
    ScriptFacts (mmaCn lim) (mmaSlot lim) c pc clk := by
  refine ⟨?_, fun h => by simp [hpc] at h, fun _ => hlt⟩
  simp only [hpc, Bool.false_eq_true, false_iff]
  intro e
  have := mmaCn_warp e
  simp [hpc] at this

theorem mmaSlot_big (lim : Nat) {n : Nat} (h : 1 ≤ n) : 1100 ≤ mmaSlot lim n := by
  simp only [mmaSlot, show ¬ n = 0 by omega, ↓reduceIte, Mma.slotTime, Lib.Slots.mma,
    Lib.Slots.frame, Lib.Slots.finish, Lib.Slots.stride]
  split_ifs <;> omega

private theorem fam_bounds {d : Mma.D} {k : Bool} {q : Nat} (hf : d.site.fam = some (k, q))
    (inv : Mma.Inv d) : (k = true → d.i < d.limit) ∧ (k = false → 0 < d.i ∧ d.i ≤ d.limit) ∧
      d.limit ≤ 2147483646 ∧ d.site.hasCount = true := by
  obtain ⟨s, i, w⟩ := d
  cases s <;> simp_all [Mma.Site.fam, Mma.Inv, Mma.D.limit, Mma.Site.hasCount]

private theorem mma_late {lim : Nat} {n : Cls → Nat} (pc clk : Nat) (hpc : isWarpAt pc = false)
    (e : n .coll = 3 + 8 * lim) :
    ScriptFacts (mmaCn lim) (mmaSlot lim) (n .coll) pc clk := by
  refine mma_off hpc fun m hm le => ?_
  simp [mmaCn, show m ≠ 0 by omega, show ¬ m ≤ 8 * lim by omega,
    show m ≠ 8 * lim + 1 by omega, show m ≠ 8 * lim + 2 by omega] at hm

private theorem mma_early {lim : Nat} {n : Cls → Nat} (pc clk : Nat) (hpc : isWarpAt pc = false)
    (hc : clk < 1100) (e : n .coll = 1) :
    ScriptFacts (mmaCn lim) (mmaSlot lim) (n .coll) pc clk :=
  mma_off hpc fun m _ le => by have := mmaSlot_big lim (n := m); omega

theorem mmaCn_lt {lim n : Nat} (h : (mmaCn lim n).isSome = true) : n < 3 + 8 * lim := by
  by_contra hn
  have : mmaCn lim n = none := by
    simp [mmaCn, show n ≠ 0 by omega, show ¬ n ≤ 8 * lim by omega,
      show n ≠ 8 * lim + 1 by omega, show n ≠ 8 * lim + 2 by omega]
  simp [this] at h

/-- **A dispatch state of the MMA's warp** against its script. -/
theorem mma_dispatch_facts {lo hi : Nat} {dd : Dispatch.D} {n : Cls → Nat} {clk : Nat}
    (ref : DispatchRef 7 lo hi dd n) (sk : n .skip = 0)
    (cnt : n .coll + n .skip = 1 + 4 * (n (.poll 2462) + n (.poll 2510)) + n (.atPc 2550) +
      n (.atPc 2551)) (hclk : dd.round = 0 → clk < 300) :
    ScriptFacts (mmaCn (Mma.runCount hi)) (mmaSlot (Mma.runCount hi)) (n .coll) dd.site.pc clk ∧
      (dd.site.pc = 2855 → ∀ j, (mmaCn (Mma.runCount hi) j).isSome = true → j < n .coll) := by
  have ok : ∀ s : Dispatch.Site, isWarpAt s.pc = false := fun s => by
    cases s <;> decide +kernel
  obtain ⟨al, -, r0, r1⟩ := ref
  refine ⟨?_, fun h j hj => ?_⟩
  · by_cases h : dd.round = 0
    · obtain ⟨a, b, c, d⟩ := r0 h
      exact mma_early _ _ (ok _) (by have := hclk h; omega) (by omega)
    · obtain ⟨a, b, c⟩ := (r1 h).2 rfl
      exact mma_late _ _ (ok _) (by omega)
  · obtain ⟨a, b, c⟩ := (r1 (dispatch_ret_round al h)).2 rfl
    have := mmaCn_lt hj
    omega

/-- **A state of the MMA loop's machine** against its script. -/
theorem mma_site_facts {hi : Nat} {d : Mma.D} {n : Cls → Nat} (ref : Mma.Ref hi d)
    (inv : Mma.Inv d) (cnt : MmaCounts d n) :
    ScriptFacts (mmaCn (Mma.runCount hi)) (mmaSlot (Mma.runCount hi)) (n .coll) d.site.pc
      (Mma.time d) := by
  obtain ⟨p1, p2, fin, led, sk, hs⟩ := cnt
  by_cases hf : d.site.fam.isSome = true
  · obtain ⟨⟨k, q⟩, hfam⟩ := Option.isSome_iff_exists.mp hf
    obtain ⟨hk, hv, hb, hc⟩ := fam_bounds hfam inv
    have hlim : d.limit = hi := Mma.ref_count ref hc
    have e : Mma.runCount hi = d.limit := by simp [Mma.runCount, hlim] at hb ⊢; omega
    have tm : Mma.time d = Mma.slotTime d.i + d.site.position := by
      obtain ⟨s, i, w⟩ := d
      cases s <;> first | rfl | simp [Mma.Site.fam] at hfam
    rw [e, tm, mma_loop_count hfam hs inv p1 p2 fin led sk]
    exact mma_loop_facts hfam hb hk hv
  · have hnone : d.site.fam = none := by simpa using hf
    obtain ⟨s, i, w⟩ := d
    have early := mma_early (n := n) (lim := Mma.runCount hi)
    have late := mma_late (n := n) (lim := Mma.runCount hi)
    have ok : ∀ s : Mma.Site, isWarpAt s.pc = s.coll := mma_coll
    cases s <;> try first | (simp [Mma.Site.fam] at hnone; done) |
      (simp [Mma.Site.skipped] at hs; done)
    all_goals simp only [Mma.polls, Mma.Site.fin, Mma.Site.waiting, Mma.remain, Mma.D.limit]
      at p1 p2 fin led
    · exact early _ _ (by rw [ok]; rfl) (by simp [Mma.time, Lib.Slots.enter]) (by omega)
    · exact early _ _ (by rw [ok]; rfl) (by simp [Mma.time]) (by omega)
    · exact early _ _ (by rw [ok]; rfl) (by simp [Mma.time, Lib.Slots.reuse]) (by omega)
    all_goals have hlim := Mma.ref_count ref (by simp [Mma.Site.hasCount])
    all_goals simp only [Mma.D.limit] at hlim
    all_goals rw [hlim] at p1 p2
    · rw [show n .coll = 8 * Mma.runCount hi + 1 by omega]
      refine ⟨?_, fun _ => ?_, fun h => absurd h (by rw [ok]; simp [Mma.Site.coll])⟩
      · rw [mmaCn_fin1]
        exact ⟨fun _ => rfl, fun _ => by rw [ok]; rfl⟩
      · rw [mmaSlot_fin1]; rfl
    · rw [show n .coll = 8 * Mma.runCount hi + 2 by omega]
      refine ⟨?_, fun _ => ?_, fun h => absurd h (by rw [ok]; simp [Mma.Site.coll])⟩
      · rw [mmaCn_fin2]
        exact ⟨fun _ => rfl, fun _ => by rw [ok]; rfl⟩
      · rw [mmaSlot_fin2]; rfl
    all_goals exact late _ _ (by rw [ok]; rfl) (by omega)

private theorem fam_pos : (∀ k, ∀ q < 4, ∀ q' < 4, q < q' →
      (mmaFam k q).position < (mmaFam k q').position) ∧
    (∀ q < 4, ∀ q' < 4, (mmaFam true q).position < (mmaFam false q').position) := by
  decide +kernel

private theorem slot_loop_le {lim n : Nat} (h : n ≤ 8 * lim) (n1 : 1 ≤ n) :
    mmaSlot lim n ≤ Mma.slotTime lim + 28 := by
  have := mma_pos_le (mmaHalf lim n)
  simp only [mmaSlot, show ¬ n = 0 by omega, h, ↓reduceIte, Mma.slotTime, Lib.Slots.mma,
    Lib.Slots.frame, Lib.Slots.stride]
  have : ((n - 1) / 4 + 1) / 2 ≤ lim := by omega
  omega

/-- **The slots of the script rise.** -/
theorem mmaSlot_mono (lim : Nat) (hlim : lim ≤ 2147483646) {a b : Nat} (hab : a < b)
    (hb : (mmaCn lim b).isSome = true) :
    mmaSlot lim a < mmaSlot lim b := by
  have hbl := mmaCn_lt hb
  by_cases a0 : a = 0
  · subst a0
    have := mmaSlot_big lim (n := b) (by omega)
    rw [show mmaSlot lim 0 = 24 by simp [mmaSlot]]
    omega
  have fin : Lib.Slots.finish = 1000 + 400 * 8589934596 := by
    simp [Lib.Slots.finish, Lib.Slots.frame, Lib.Slots.stride]
  have st : ∀ x, Mma.slotTime x = 1100 + 400 * x := fun x => by
    simp [Mma.slotTime, Lib.Slots.mma, Lib.Slots.frame, Lib.Slots.stride]; omega
  by_cases bl : b ≤ 8 * lim
  · have pa := mma_pos_le (mmaHalf lim a)
    have pb := mma_pos_le (mmaHalf lim b)
    simp only [mmaSlot, a0, show ¬ b = 0 by omega, bl, show a ≤ 8 * lim by omega, ↓reduceIte, st]
    unfold mmaHalf at pa pb ⊢
    generalize hHa : (a - 1) / 4 = Ha at *
    generalize hHb : (b - 1) / 4 = Hb at *
    have qa : (a - 1) % 4 < 4 := by omega
    have qb : (b - 1) % 4 < 4 := by omega
    by_cases hs : Ha = Hb
    · subst hs
      have := fam_pos.1 (mmaKind lim Ha) _ qa _ qb (by omega)
      omega
    · by_cases hi : (Ha + 1) / 2 = (Hb + 1) / 2
      · have kt : mmaKind lim Ha = true := by
          simp only [mmaKind, decide_eq_true_eq]; omega
        have kf : mmaKind lim Hb = false := by
          simp only [mmaKind, decide_eq_false_iff_not]; omega
        rw [kt, kf] at *
        have := fam_pos.2 _ qa _ qb
        omega
      · omega
  · have hb12 : b = 8 * lim + 1 ∨ b = 8 * lim + 2 := by omega
    by_cases al : a ≤ 8 * lim
    · have h1 := slot_loop_le al (by omega)
      rw [st] at h1
      have h2 : mmaSlot lim b = Lib.Slots.finish - 100 ∨ mmaSlot lim b = Lib.Slots.finish - 96 := by
        rcases hb12 with h | h <;> subst h
        · exact .inl (mmaSlot_fin1 lim)
        · exact .inr (mmaSlot_fin2 lim)
      rw [fin] at h2
      rcases h2 with h2 | h2 <;> rw [h2] <;> omega
    · have : a = 8 * lim + 1 ∧ b = 8 * lim + 2 := by omega
      obtain ⟨rfl, rfl⟩ := this
      rw [mmaSlot_fin1, mmaSlot_fin2, fin]
      omega

theorem mma_pc_ne (s : Mma.Site) : s.pc ≠ 2855 := by
  cases s <;> first | decide +kernel | (rename_i j; revert j; decide +kernel)

end PTX.Kernels.InklingRelDecode.Proof

end
end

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

/-! ## Common.PendStep -/

section

public section

/-! # A pending released lane steps by the class of its next instruction

The lane's state is taken privately from `Follow`. A plain read, a poll and a warp collective
are the caller's (`hread`, `hpoll`, `hwarp`), stated of the lane's run; every other class is the
library's step. A first event of a launched lane is the allocation or the first barrier. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX ReleasedEvents V5.Core

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- The next instruction of a pending lane: its run, the local steps, the instruction there. -/
structure PendAt (L : Launch) (X : Execution) (g : Nat) (t1 : TState) (ins : Instr) : Prop where
  run : ∃ t, Run kernel Assumptions.all L g {} (X.tr g) (some t) ∧ TauTo L g t t1
  code : kernel.code[t1.pc]? = some ins
  out : out kernel Assumptions.all L g t1 = .ev (eventTmpl Assumptions.all L g t1 ins.op)

private def allocOp : Op → Bool
  | .tcAlloc .. => true
  | _ => false

/-- A Tensor Memory store or a store wait. -/
private def tcStoreOp : Op → Bool
  | .tcSt .. | .tcWaitSt => true
  | _ => false

/-- The template of such an operation: undefined behaviour, or a warp-collective event that is
neither a load nor an MMA. -/
private def TcStTmpl (m : Tmpl) : Prop :=
  (∃ f, m = .ub f) ∨
    ∃ k u, m = .tc k u ∧ (k = .waitLd ∨ k = .waitSt ∨ ∃ a v s, k = .st a v s)

private theorem ofExec_tcSt {r : Exec Tmpl} (h : ∀ m, r = .ok m → TcStTmpl m) :
    TcStTmpl (ofExec r) := by
  cases r with
  | error f => exact .inl ⟨f, rfl⟩
  | ok m => exact h m rfl

private theorem tcSt_core {L : Launch} {g : Nat} {t : TState} {ta : Nat}
    {ss : List Opnd} {sh : TcShape} :
    TcStTmpl (tcTmpl L g t (.tcSt ta ss sh)) := by
  cases sh <;> simp only [tcTmpl] <;> refine ofExec_tcSt fun m hm => ?_
  all_goals
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hm
    repeat' split at hm
    all_goals first
      | (cases hm; done)
      | (cases hm; exact .inr ⟨_, _, rfl, .inr (.inr ⟨_, _, _, rfl⟩)⟩)

private theorem tcStore_tmpl {A : List Assumption} {L : Launch} {g : Nat}
    {t : TState} {op : Op} (h : tcStoreOp op = true) :
    TcStTmpl (eventTmpl A L g t op) := by
  cases op <;> simp only [tcStoreOp, Bool.false_eq_true] at h
  case tcSt ta ss sh =>
    simp only [eventTmpl, tcStTmpl]
    split
    · split
      · split
        · exact .inr ⟨_, _, rfl, .inl rfl⟩
        · exact .inl ⟨_, rfl⟩
      · exact tcSt_core
    · exact tcSt_core
  case tcWaitSt =>
    simp only [eventTmpl, tcTmpl]
    refine ofExec_tcSt fun m hm => ?_
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hm
    repeat' split at hm
    all_goals first
      | (cases hm; done)
      | (cases hm; exact .inr ⟨_, _, rfl, .inr (.inl rfl)⟩)

private def restOk (ins : Instr) : Bool :=
  (opKind ins.op != .reg || V5.Cert.Scan.setMaxRegOp ins.op) &&
  (opKind ins.op != .alloc || allocOp ins.op) &&
  (opKind ins.op != .other || ins.op.isLocal || tcStoreOp ins.op)

private theorem restOk_all : kernel.code.all restOk = true := by decide +kernel

private theorem restOk_at {pc : Nat} {ins : Instr} (h : kernel.code[pc]? = some ins) :
    restOk ins = true :=
  List.all_eq_true.mp restOk_all _ (List.mem_of_getElem? h)

private theorem code_11 : ∀ ins, kernel.code[11]? = some ins → allocOp ins.op = true := by
  decide +kernel

private theorem code_11' : ∀ ins, kernel.code[11]? = some ins → opKind ins.op ≠ .store := by
  decide +kernel

private theorem code_12 : ∀ ins, kernel.code[12]? = some ins → opKind ins.op = .bar := by
  decide +kernel

variable (hc : ReleasedEvents.Env L kernel Assumptions.all m X) (hpd : V5.Frame.Pending L X g)
  (hrel : Step.Released L X g)

include hc hpd hrel in
theorem pend_fault_step {t t1 : TState} {f : Fault} (hl : TauTo L g t t1)
    (hrun : Run kernel Assumptions.all L g {} (X.tr g) (some t))
    (hne : X.tr g ≠ [] ∨ Step.Launched L X g)
    (hout : out kernel Assumptions.all L g t1 = .ev (.ub f)) :
    V5.Progress.Steps (scheduleV Q L) m X (.thread g) :=
  .inl (Step.plain_counted_extension hc.max.1 hpd.1 hne hrel hrun hl (o := none)
    ⟨_, hout, rfl, rfl⟩ trivial rfl nofun nofun nofun rfl
    (hc.max.1.tmemPairResult.snoc_not_wr nofun) (hc.snoc_wf rfl))

include hc hpd hrel in
/-- A register request (`setmaxnreg`). -/
private theorem reg_at {t t1 : TState} (hne : X.tr g ≠ [])
    (hrun : Run kernel Assumptions.all L g {} (X.tr g) (some t)) (hl : TauTo L g t t1)
    {ins : Instr} (hop : V5.Cert.Scan.setMaxRegOp ins.op = true)
    (hout : out kernel Assumptions.all L g t1 = .ev (eventTmpl Assumptions.all L g t1 ins.op)) :
    V5.Progress.Steps (scheduleV Q L) m X (.thread g) := by
  rcases V5.Domain.eventTmpl_opTmpl (A := Assumptions.all) (L := L) (g := g) (t := t1) ins.op with
    ⟨f, hf⟩ | hm
  · rw [hf] at hout
    exact pend_fault_step hc hpd hrel hl hrun (.inl hne) hout
  · generalize ins.op = op at hop hm hout
    cases op <;> simp [V5.Cert.Scan.setMaxRegOp] at hop
    obtain ⟨inc, n, u, hm⟩ := hm
    rw [hm] at hout
    exact .inl (Step.reg_issue_extension_any (inst := 0) hc.max.1 hpd.1 hne hrel.ready hrun hl
      (o := some u) ⟨_, hout, 0, rfl, rfl⟩
      (hc.wf.quiet hc.max.1 le_snoc rfl (Execution.quietExt_snoc rfl)))

include hc hpd hrel in
/-- A Tensor Memory allocation: the request, or lane 0's store of the allocation's column, when
every recorded allocation is at column 0. -/
private theorem alloc_pending_step {t t1 : TState} (hne : X.tr g ≠ [] ∨ Step.Launched L X g)
    (hrun : Run kernel Assumptions.all L g {} (X.tr g) (some t)) (hl : TauTo L g t t1)
    {ins : Instr} (hop : allocOp ins.op = true)
    (hout : out kernel Assumptions.all L g t1 = .ev (eventTmpl Assumptions.all L g t1 ins.op))
    (hzero : ∀ {cta : Nat} {r : Tmem.Pair.Requests}, r ∈ X.tmemHistory cta →
      ∀ n col, r.action = .alloc n col → col = 0) :
    V5.Progress.Steps (scheduleV Q L) m X (.thread g) := by
  have hX := hc.max.1
  rcases V5.Domain.eventTmpl_opTmpl (A := Assumptions.all) (L := L) (g := g) (t := t1) ins.op with
    ⟨f, hf⟩ | hm
  · rw [hf] at hout
    exact pend_fault_step hc hpd hrel hl hrun hne hout
  · generalize ins.op = op at hop hm hout
    cases op <;> simp [allocOp] at hop
    rcases hm with ⟨grp, dst, n, u, hm⟩ | ⟨dst, u, hm⟩
    · rw [hm] at hout
      exact .inl (Step.tccoll_counted_extension hX hpd.1 hne hrel hrun hl (o := some u)
        ⟨_, hout, rfl, rfl⟩ rfl (hX.tmemPairResult.snoc_not_wr nofun)
        (hX.tcRead_snoc_tc fun _ _ _ h => by cases h)
        (hc.wf.quiet hX le_snoc rfl (Execution.quietExt_snoc rfl)))
    · rw [hm] at hout
      let e : Event := ⟨t1.pc, .wr { loc := dst, size := 4 }
        (Value.bits 32 (BitVec.ofNat 64 0)).toBytes⟩
      have hres : Tmem.Pair.ResultOk L (X.snoc g e (fun _ => none)) := by
        apply hX.tmemPairResult.snoc
        intro pc a bs he _ pc' grp dst' n hget key x base hx hwi hwa
        simp only [e, Event.mk.injEq, Kind.wr.injEq] at he
        obtain ⟨-, -, rfl⟩ := he
        rw [hzero hx n base hwa]
      exact .inl (Step.plain_counted_extension hX hpd.1 hne hrel hrun hl (o := some u)
        (e := e) ⟨_, hout, 0, by decide, rfl, rfl⟩ rfl (by simp [e, Kind.isTma])
        (fun _ _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
        rfl hres (hc.wf.quiet hX le_snoc rfl (Execution.quietExt_snoc rfl)))

include hc hpd hrel in
/-- A Tensor Memory store or a store wait. -/
private theorem tcStore_at {t t1 : TState} (hne : X.tr g ≠ [])
    (hrun : Run kernel Assumptions.all L g {} (X.tr g) (some t)) (hl : TauTo L g t t1)
    {ins : Instr} (hop : tcStoreOp ins.op = true)
    (hout : out kernel Assumptions.all L g t1 = .ev (eventTmpl Assumptions.all L g t1 ins.op)) :
    V5.Progress.Steps (scheduleV Q L) m X (.thread g) := by
  have hX := hc.max.1
  rcases tcStore_tmpl (A := Assumptions.all) (L := L) (g := g) (t := t1) hop with
    ⟨f, hf⟩ | ⟨k, u, hf, hkk⟩
  · rw [hf] at hout
    exact pend_fault_step hc hpd hrel hl hrun (.inl hne) hout
  · rw [hf] at hout
    have hcoll : isTcColl ⟨t1.pc, .tc k⟩ = true := by
      rcases hkk with rfl | rfl | ⟨_, _, _, rfl⟩ <;> rfl
    refine .inl (Step.tccoll_counted_extension hX hpd.1 (.inl hne) hrel hrun hl (o := some u)
      ⟨_, hout, rfl, rfl⟩ hcoll (hX.tmemPairResult.snoc_not_wr ?_) (hX.tcRead_snoc_tc ?_)
      (hc.wf.quiet hX le_snoc rfl (Execution.quietExt_snoc rfl)))
    · rcases hkk with rfl | rfl | ⟨_, _, _, rfl⟩ <;> nofun
    · rcases hkk with rfl | rfl | ⟨_, _, _, rfl⟩ <;> nofun

include hc hpd hrel in
/-- The lane's first event (empty trace): the allocation (pc 11) or the first barrier (pc 12). -/
private theorem first_step (hlaunch : Step.Launched L X g)
    (hzero : ∀ {cta : Nat} {r : Tmem.Pair.Requests}, r ∈ X.tmemHistory cta →
      ∀ n col, r.action = .alloc n col → col = 0)
    {d : (thread Q L g).D}
    (hσ : V5.Frame.stateAt (thread Q L) X g (X.tr g).length = some (some d))
    (hnil : X.tr g = []) {t t1 : TState} {ins : Instr}
    (hrun : Run kernel Assumptions.all L g {} (X.tr g) (some t)) (hl : TauTo L g t t1)
    (hins : kernel.code[(thread Q L g).pc d]? = some ins)
    (hout : out kernel Assumptions.all L g t1 = .ev (eventTmpl Assumptions.all L g t1 ins.op)) :
    V5.Progress.Steps (scheduleV Q L) m X (.thread g) := by
  have hd : d = (thread Q L g).init := by
    rw [hnil, List.length_nil, V5.Frame.stateAt_zero] at hσ
    exact (Option.some.inj (Option.some.inj hσ)).symm
  have hpc : (thread Q L g).pc d = 11 ∨ (thread Q L g).pc d = 12 := hd ▸ init_pc
  rcases hpc with hpc | hpc
  · rw [hpc] at hins
    exact alloc_pending_step hc hpd hrel (.inr hlaunch) hrun hl (code_11 ins hins) hout hzero
  · rw [hpc] at hins
    rcases tmpl_kind (A := Assumptions.all) (L := L) (g := g) (t := t1) ins.op with ⟨f, hf⟩ | hk
    · rw [hf] at hout
      exact pend_fault_step hc hpd hrel hl hrun (.inr hlaunch) hout
    rw [code_12 ins hins] at hk
    obtain ⟨id, u, c, md, hm⟩ := hk
    rw [hm] at hout
    exact .inl (Step.barArrival_counted_extension hc.max.1 hpd.1 (.inr hlaunch) hrel
      (hc.snoc_wf rfl) hrun hl (o := some u) ⟨_, hout, rfl, rfl⟩)

include hc hpd in
/-- The event a pending store is about to perform, when the lane's last event is the request of
an allocation by lane 0, is the allocation's own (pc 11): no store follows the request. -/
private theorem last_not_store (hp : Pre Q L m) (hf : Follow Q L X) {t t1 : TState}
    (hrun : Run kernel Assumptions.all L g {} (X.tr g) (some t)) (hl : TauTo L g t t1)
    {a : Acc} {bs : List Byte} {u : TState}
    (hout : out kernel Assumptions.all L g t1 = .ev (.write a bs u)) {ins : Instr}
    (hins : kernel.code[t1.pc]? = some ins) (hk : opKind ins.op = .store) {pc n : Nat} {grp dst}
    (hget : X.get (g, (X.tr g).length - 1) = some ⟨pc, .tc (.resource grp dst (.alloc n))⟩) :
    laneOf L g ≠ 0 := by
  intro h0
  have hX := hc.max.1
  have hlen : 0 < (X.tr g).length := (List.getElem?_eq_some_iff.mp hget).1.pos
  have hub := hc.noUb
  have nu : Frame5.NoUbBefore X g (X.tr g).length := fun j _ e he f hf' =>
    hub ⟨(g, j), e.pc, f, by obtain ⟨pc, kd⟩ := e; simp only at hf'; subst hf'; exact he⟩
  have hn : Occurs L X g ((X.tr g).length - 1 + 1) ⟨t1.pc, .wr a bs⟩ :=
    .inr ⟨hpd.1, by omega, by rwa [Nat.sub_add_cancel hlen], t, t1, _, u, hrun, hl, hout,
      rfl, rfl⟩
  have h11 : t1.pc = 11 := Startup.Export.alloc_next_pc hp hX hf hget h0 hn (fun _ => nofun)
  exact code_11' ins (by rwa [h11] at hins) hk

include hc hpd hrel in
private theorem next_at (hp : Pre Q L m) (hf : Follow Q L X)
    (hread : ∀ {t t1 : TState} {a k}, X.tr g ≠ [] →
      Run kernel Assumptions.all L g {} (X.tr g) (some t) → TauTo L g t t1 →
      out kernel Assumptions.all L g t1 = .ev (.read a k) →
      V5.Progress.Steps (scheduleV Q L) m X (.thread g))
    (hpoll : ∀ {t1 ins}, PendAt L X g t1 ins → opKind ins.op = .wait →
      V5.Progress.Steps (scheduleV Q L) m X (.thread g) ∨ ∃ pc, FailsAt L m X g pc)
    (hwarp : ∀ {d : (thread Q L g).D},
      V5.Frame.stateAt (thread Q L) X g (X.tr g).length = some (some d) → CollAt Q L g d →
      V5.Progress.Steps (scheduleV Q L) m X (.thread g))
    {d : (thread Q L g).D}
    (hσ : V5.Frame.stateAt (thread Q L) X g (X.tr g).length = some (some d)) :
    V5.Progress.Steps (scheduleV Q L) m X (.thread g) ∨ ∃ pc, FailsAt L m X g pc := by
  have hX := hc.max.1
  have hlaunch : Step.Launched L X g := fun ⟨_, _, _, ⟨_, hi⟩⟩ => (Lib.no_clc hX hi).elim
  have hzero : ∀ {cta : Nat} {r : Tmem.Pair.Requests}, r ∈ X.tmemHistory cta →
      ∀ n col, r.action = .alloc n col → col = 0 := fun hr n col h =>
    (Tmem.One.alloc_zero hX (Export.tmem_ops hp hX hf) hr n col h).2
  obtain ⟨t, hrun⟩ := V5.Frame.run_some hX hc.noUb hpd
  rcases V5.Frame.end_at_or_dead (fun _ hg => thread_sound hp hg) hpd.1 hrun hσ with
    ⟨t1, ins, hl, hat, hi, hins, hout⟩ | ⟨u, f, hl, hout⟩
  case inr =>
    exact .inl (pend_fault_step hc hpd hrel hl hrun (.inr hlaunch) hout)
  have hpc : t1.pc = (thread Q L g).pc d := (thread Q L g).atD_pc hat
  have hins' : kernel.code[t1.pc]? = some ins := by rwa [hpc]
  by_cases hnil : X.tr g = []
  · exact .inl (first_step hc hpd hrel hlaunch hzero hσ hnil hrun hl hins hout)
  have hne : X.tr g ≠ [] := hnil
  rcases tmpl_kind (A := Assumptions.all) (L := L) (g := g) (t := t1) ins.op with ⟨f, hf⟩ | hkt
  · rw [hf] at hout
    exact .inl (pend_fault_step hc hpd hrel hl hrun (.inl hne) hout)
  have hrs := restOk_at hins
  have hat' : PendAt L X g t1 ins := ⟨⟨t, hrun, hl⟩, hins', hout⟩
  have hloc : ins.op.isLocal = false := by
    obtain ⟨i2, h2, hl2, -⟩ := ((thread_sound hp hpd.1).steps d).site hi
    rw [hins] at h2
    cases h2
    exact hl2
  cases hkd : opKind ins.op
  case wait => exact hpoll hat' hkd
  case warp =>
    have hwarpOp : isWarpInstruction ins.op = true := by
      cases hop : ins.op <;> simp [isWarpInstruction, opKind, hop] at hkd ⊢
      all_goals repeat' (split at hkd <;> simp_all)
    exact .inl (hwarp hσ ⟨ins, hins, hwarpOp⟩)
  case read =>
    rw [hkd] at hkt
    obtain ⟨a, k, hm⟩ := hkt
    rw [hm] at hout
    exact .inl (hread hne hrun hl hout)
  case reg =>
    exact .inl (reg_at hc hpd hrel hne hrun hl (by simpa [restOk, hkd] using hrs) hout)
  case alloc =>
    exact .inl (alloc_pending_step hc hpd hrel (.inl hne) hrun hl
      (by simpa [restOk, hkd] using hrs) hout hzero)
  case other =>
    exact .inl (tcStore_at hc hpd hrel hne hrun hl (by simpa [restOk, hkd, hloc] using hrs) hout)
  case store =>
    rw [hkd] at hkt
    refine .inl (ReleasedEvents.store_steps hc hpd hne hrel hrun hl hout hkt ?_)
    intro pc grp dst n hget
    obtain ⟨a, bs, u, hm, -⟩ := hkt
    rw [hm] at hout
    exact last_not_store hc hpd hp hf hrun hl hout hins' hkd hget
  case exit =>
    rw [hkd] at hkt
    exact .inl (ReleasedEvents.exit_steps hc hpd hne hrel hrun hl hout (fun _ _ a ha =>
      Lib.assumptions_step _ _ hX le_snoc (Execution.notifiedInOrder_of_eq rfl)
        (Execution.noNewRead_snoc (e := ⟨_, .exit⟩) rfl) a ha) hkt)
  all_goals rw [hkd] at hkt
  case quiet =>
    exact .inl (ReleasedEvents.quiet_steps hc hpd hne hrel hrun hl hout hkt)
  case init =>
    exact .inl (ReleasedEvents.init_steps hc hpd hne hrel hrun hl hout hkt)
  case arrive =>
    exact .inl (ReleasedEvents.arrive_steps hc hpd hne hrel hrun hl hout hkt)
  case bulkWait =>
    exact .inl (ReleasedEvents.bulkWait_steps hc hpd hne hrel hrun hl hout hkt)
  case tensorLoad =>
    exact .inl (ReleasedEvents.tensorLoad_steps hc hpd hne hrel hrun hl hout hkt)
  case tensorStore =>
    exact .inl (ReleasedEvents.tensorStore_steps hc hpd hne hrel hrun hl hout hkt)
  case commit =>
    exact .inl (ReleasedEvents.commit_steps hc hpd hne hrel hrun hl hout hkt)
  case mma =>
    exact .inl (ReleasedEvents.mma_steps hc hpd hne hrel hrun hl hout hkt)
  case tcLoad =>
    exact .inl (ReleasedEvents.tcLoad_steps hc hpd hne hrel hrun hl hout hkt)
  case tmem =>
    exact .inl (ReleasedEvents.tmem_steps hc hpd hne hrel hrun hl hout hkt)
  case cluster =>
    exact .inl (ReleasedEvents.cluster_steps hc hpd hne hrel hrun hl hout hkt)
  case bar =>
    exact .inl (ReleasedEvents.bar_steps hc hpd hne hrel hrun hl hout hkt)

include hc hpd hrel in
/-- **A pending released lane of a maximal execution steps, or its next event is a failed
poll.** A plain read, a poll and a warp collective are the caller's. -/
theorem pend_step (hp : Pre Q L m) (hf : Follow Q L X)
    (hread : ∀ {t t1 : TState} {a k}, X.tr g ≠ [] →
      Run kernel Assumptions.all L g {} (X.tr g) (some t) → TauTo L g t t1 →
      out kernel Assumptions.all L g t1 = .ev (.read a k) →
      V5.Progress.Steps (scheduleV Q L) m X (.thread g))
    (hpoll : ∀ {t1 ins}, PendAt L X g t1 ins → opKind ins.op = .wait →
      V5.Progress.Steps (scheduleV Q L) m X (.thread g) ∨ ∃ pc, FailsAt L m X g pc)
    (hwarp : ∀ {d : (thread Q L g).D},
      V5.Frame.stateAt (thread Q L) X g (X.tr g).length = some (some d) → CollAt Q L g d →
      V5.Progress.Steps (scheduleV Q L) m X (.thread g)) :
    V5.Progress.Steps (scheduleV Q L) m X (.thread g) ∨ ∃ pc, FailsAt L m X g pc := by
  have hG := hf g hpd.1 (X.tr g).length
  cases hs : V5.Frame.stateAt (thread Q L) X g (X.tr g).length with
  | none =>
    exact .inl (V5.Descent.dead_steps_q hc.wf hc.max hc.noUb
      (fun _ hg => thread_sound hp hg) hpd hs hrel)
  | some o =>
    cases o with
    | none => exact absurd hs hG.1
    | some d => exact next_at hc hpd hrel hp hf hread hpoll hwarp hs

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.Export.Followed -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Export

/-- The glued machine follows all lanes when the worker loads read the
published bytes. The shared-memory protocol proves both trace facts. -/
public theorem followed {Q L m X} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (roles : RoleBytes L X)
    (counts : CountBytes Q L X) : Follow Q L X := follow_reads hp hX roles counts

end PTX.Kernels.InklingRelDecode.Proof.Export

end

/-! ## Common.Export.PollSite -/

section

public section

/-! # The object of a poll at one of the code's six poll sites

A lane at a poll (the Softmax S-ready and O-done polls, the loader's empty poll, the MMA's
K-ready and P-ready polls, the epilogue's final poll), whether the poll is in its trace or is its
next event, polls one of the twelve objects its CTA's prologue initializes, and has passed the two
publication barriers. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX MbarRow

/-- The pcs of the polls. -/
@[expose] def pollSite (pc : Nat) : Prop :=
  pc = 1257 ∨ pc = 2239 ∨ pc = 2374 ∨ pc = 2462 ∨ pc = 2510 ∨ pc = 2565

private theorem init_of (off : Nat)
    (h : (∃ s : Fin 3, off = Iface.kvReady s) ∨ (∃ s : Fin 3, off = Iface.kvEmpty s) ∨
      (∃ s : Fin 2, off = Iface.sReady s) ∨ (∃ s : Fin 2, off = Iface.pReady s) ∨
      off = Iface.oDone ∨ off = Iface.oFinal) : ∃ j : Fin 12, initOffset j = off := by
  rcases h with ⟨s,rfl⟩ | ⟨s,rfl⟩ | ⟨s,rfl⟩ | ⟨s,rfl⟩ | rfl | rfl
  · fin_cases s <;> decide
  · fin_cases s <;> decide
  · fin_cases s <;> decide
  · fin_cases s <;> decide
  · exact ⟨10, by decide⟩
  · exact ⟨11, by decide⟩

/-- **The poll that occurs is of an initialized object**, after the publication barriers. -/
public theorem poll_site {Q L m X g k pc l q ok acq sc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : Occurs L X g k ⟨pc, .wait l q ok acq sc⟩) (site : pollSite pc) :
    (∃ j : Fin 12, l = loc L g (initOffset j)) ∧ afterInit pc := by
  have nu : ∀ f, (Event.mk pc (.wait l q ok acq sc)).kind ≠ .ub f := fun _ => nofun
  have hm : RowCert.MbarOf ⟨pc, .wait l q ok acq sc⟩ l := rfl
  have place := place_occ hp hX hf he hm
  refine ⟨?_, by rcases site with rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩
  simp only [StartupAt, PrologueAt, SoftmaxAt, EpilogueAt, DispatchAt, LoaderAt, MmaAt] at place
  unfold pollSite at site
  have fin : ∀ off, ((∃ s : Fin 3, off = Iface.kvReady s) ∨ (∃ s : Fin 3, off = Iface.kvEmpty s) ∨
      (∃ s : Fin 2, off = Iface.sReady s) ∨ (∃ s : Fin 2, off = Iface.pReady s) ∨
      off = Iface.oDone ∨ off = Iface.oFinal) → l = loc L g off →
      ∃ j : Fin 12, l = loc L g (initOffset j) := fun off h hl => by
    obtain ⟨j,hj⟩ := init_of off h
    exact ⟨j, by rw [hj]; exact hl⟩
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases Softmax.Export.wait_occ hp hX hf he nu (.inl rfl) with ⟨-,ok',hk⟩ | ⟨h',-⟩
    · obtain ⟨rfl,-⟩ := Kind.wait.inj (show Kind.wait l q ok acq sc = _ from hk)
      exact fin _ (.inr (.inr (.inl ⟨_,rfl⟩))) rfl
    · exact absurd (show (1257:Nat) = 2239 from h') (by decide)
  · rcases Softmax.Export.wait_occ hp hX hf he nu (.inr rfl) with ⟨h',-⟩ | ⟨-,ok',hk⟩
    · exact absurd (show (2239:Nat) = 1257 from h') (by decide)
    · obtain ⟨rfl,-⟩ := Kind.wait.inj (show Kind.wait l q ok acq sc = _ from hk)
      exact fin _ (.inr (.inr (.inr (.inr (.inl rfl))))) rfl
  · have hw : g % L.block / 32 = 6 := by
      rcases place with h | h | h | h | h | h | h <;> omega
    obtain ⟨rfl,rfl,rfl,rfl⟩ := Loader.Export.poll hp hX hf hw he
    exact fin _ (.inr (.inl ⟨_,rfl⟩)) rfl
  · have hw : g % L.block / 32 = 7 := by
      rcases place with h | h | h | h | h | h | h <;> omega
    obtain ⟨-,-,⟨-,rfl,rfl⟩ | ⟨h',-⟩⟩ := Mma.Export.poll hp hX hf hw (.inl rfl) he
    · exact fin _ (.inl ⟨_,rfl⟩) rfl
    · omega
  · have hw : g % L.block / 32 = 7 := by
      rcases place with h | h | h | h | h | h | h <;> omega
    obtain ⟨-,-,⟨h',-⟩ | ⟨-,rfl,rfl⟩⟩ := Mma.Export.poll hp hX hf hw (.inr rfl) he
    · omega
    · exact fin _ (.inr (.inr (.inr (.inl ⟨_,rfl⟩)))) rfl
  · obtain ⟨ok',hk⟩ := Epilogue.Export.wait_occ hp hX hf he nu rfl
    obtain ⟨rfl,-⟩ := Kind.wait.inj (show Kind.wait l q ok acq sc = _ from hk)
    exact fin _ (.inr (.inr (.inr (.inr (.inr rfl))))) rfl

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end

/-! ## Common.WorkerNoUb -/

section

public section

/-! # No undefined behaviour in a worker lane

A worker lane's states are the startup's and the dispatch warp's (`worker_lane`); on the native
thread machine (`lane_noUb`) the dispatch warp's steps are strict, its templates are not undefined
behaviour and it dies only on the exit (`worker_stepFor5`, `worker_safe`, `worker_live`), given
the table's reference at the state, the zero base word, the page words of the loader, and the
broadcast word `7`. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX.V5.Core (b32)
open PTX PTX.Proof

noncomputable section

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- A block-table read of the native loader returns bytes that rebuild to a value. -/
private theorem page_rebuild5 {R0 : Nat → Option Value} {a bs}
    {lo hi : Nat} {d : Loader.D} {t : TState} {ins : Instr} {o : Option TState}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hg : g < L.threads)
    (he : X.get (g, k) = some ⟨d.site.pc, .rd a bs⟩) (hat : Ref.Loader.AtD Q L g R0 d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (fire : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) ⟨d.site.pc, .rd a bs⟩ o)
    (hh : hi = Lib.blocksOf Q L (g / L.block)) (hr : Loader.Ref lo hi d)
    (site : d.site.pc = 2382 ∨ d.site.pc = 2399) : ∃ v, rebuild 3 bs = .ok v := by
  obtain ⟨j, s, hj, hj31, hse, hs, rfl⟩ := Loader.page_acc5 hp hg hat hc fire hh hr site
  have hz := (Lib.coordinate_bounds hp hg).2.2
  have ro := LaunchReads.of_forall (hX.asm _ (show Assumptions.inputReadOnly ∈
    Assumptions.all by simp [Assumptions.all]))
  exact ⟨_, LaunchReads.value (v := b32 (Q.page ((L.ctaidOf (g / L.block)).get .z) s)) hX
    ro he (by rcases site with h | h <;> rw [h] <;> decide) rfl (fun _ _ => trivial)
    (fun j hj => by
      change m ⟨.global, 0, _ + j⟩ = _
      rw [Nat.mul_comm Q.strideBt]
      exact hp.btInput _ hz s hs j hj) (by decide : 0 < 4) rfl⟩

private theorem wordBits_eq (v : Value) : Ref.Mma.wordBits v = (Ref.Mma.wordBits v) := by
  cases v <;> rfl

/-- What a worker state at an event's index has: the table's reference, the zero base word, the
warp's range. -/
private theorem context (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : Iface.BaseRead L X) (hg : g < L.threads) {j w x d n}
    (hj : j ≤ (X.tr g).length) (nu : Frame5.NoUbBefore X g j)
    (hd : V5.Frame.stateAt (thread Q L) X g j = some (some (.inr ⟨.inl (.dispatch w x), d⟩, n))) :
    workerInv Q L g w x d n ∧ w = b32 0 ∧ 128 ≤ g % L.block ∧ x.toNat < 8 := by
  obtain ⟨low, eq⟩ := worker_warp hp hX hj hd
  refine ⟨(reached_table hf hg nu hd).2, recorded_zero hp hX base hj nu hd, low, ?_⟩
  have blk : g % L.block < 256 := by rw [hp.block]; exact Nat.mod_lt _ (by decide)
  rw [eq, BitVec.toNat_ofNat]
  omega

/-- **A worker lane has no undefined behaviour.** -/
theorem worker_noUb (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : Iface.BaseRead L X) (words : RoleBytes L X)
    (pair : CountBytes Q L X) (hg : g < L.threads) (hw : 128 ≤ g % L.block)
    (he : X.get (g, k) = some e) (f : Fault) : e.kind ≠ .ub f := by
  have hC : ∀ g < L.threads, (thread Q L g).Sound := fun g hg => thread_sound hp hg
  have hk : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  refine lane_noUb hp hX hf base hg he
    (Rest := fun d => ∃ w x d' n, d = (.inr ⟨.inl (.dispatch w x), d'⟩, n)) ?_ ?_ ?_ ?_ ?_ f
  case refine_1 =>
    intro j d hj hd
    rcases worker_lane hp hX hw (by omega) hd with ⟨s, n, rfl⟩ | h
    exacts [.inl ⟨s, n, rfl⟩, .inr h]
  case refine_2 =>
    intro σ hσ _
    rcases worker_lane hp hX hw hk hσ with ⟨s, n, rfl⟩ | h
    exacts [.inl ⟨s, n, rfl⟩, .inr h]
  case refine_3 =>
    rintro j dj ej ⟨w, x, d', n, rfl⟩ hej hd nuj
    have hj : j ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp hej).1.le
    have nu : Frame5.NoUbBefore X g j := fun u hu => nuj u (by omega)
    obtain ⟨inv, hw0, -, -⟩ := context hp hX hf base hg hj nu hd
    have hu : ∀ f, ej.kind ≠ .ub f := fun f => nuj j (by omega) ej hej f
    have pc := Frame5.event_pcU hC hX hej hd hu
    have sf : (workerCode5 Q L g w x).StepFor d' ej := by
      refine worker_stepFor5 hp ⟨0, by rw [workerRegs5_463, hw0]⟩ d' ej ?_ ?_
      · rintro r s rfl
        refine ⟨fun hs => ?_, fun ⟨u, hu'⟩ => ?_⟩
        · have href := inv.2.1
          simp only [Loader.Ref, hs] at href
          rw [href.1, href.2]
          exact ⟨rfl, rfl⟩
        · intro a bs v hk hv
          have resp := loader_page_response hp hX hej hd inv.2.1
          unfold Loader.PageResponse at resp
          rw [hu', hk] at resp
          obtain ⟨_, _, _, _, rfl⟩ := resp v hv
          exact ⟨_, rfl⟩
      · rintro r s rfl
        refine ⟨fun hs => ?_, fun hs => ?_⟩
        · have hc := (inv.2.1 (by rw [hs]; rfl)).1
          rwa [wordBits_eq]
        · intro a b c y ok hk
          have site : ej.pc = 2464 ∨ ej.pc = 2512 := by
            rw [pc]
            rcases hs with h | h <;> simp [h, Mma.Site.pc]
          have he' : X.get (g, j) = some ⟨ej.pc, .shfl .idx a b c y ok⟩ := by
            rw [hej]
            obtain ⟨epc, ek⟩ := ej
            change ek = _ at hk
            rw [hk]
          rw [Mma.Export.broadcast_seven hp hX hf words inv.1 he' site]
          rfl
    have hfrag : (fragV Q L g (.inl (.dispatch w x))).StepFor d' ej :=
      fun ins hat hinv hc hfire => sf ins hat hinv hc hfire
    intro t u ins hat hinv hc hfire
    exact V5.SiteMachine.counted_stepFor
      (C := V5.SiteMachine.branch (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
        (T5.gatedExit Startup.enterOf (sel L g)))
      (cls := cls) (V5.SiteMachine.branch_inr_stepFor hfrag) n ins hat hinv hc hfire
  case refine_4 =>
    intro σ t ins ⟨w, x, d', n, hσ'⟩ hσ hJ hpc hgood hc f'
    subst hσ'
    obtain ⟨inv, hw0, -, hx⟩ := context hp hX hf base hg hk (Frame5.noUbBefore_of_get hX he) hσ
    exact worker_safe hp hg hw0 hx d' inv hgood.1 hc f'
  case refine_5 =>
    rintro i d v ⟨w, x, d', n, rfl⟩ hv hd hJ nui hn
    have hik : i < (X.tr g).length := (List.getElem?_eq_some_iff.mp hv).1
    have nu : Frame5.NoUbBefore X g i := fun u hu => nui u (by omega)
    obtain ⟨inv, hw0, hw', hx⟩ := context hp hX hf base hg hik.le nu hd
    have hu : ∀ f, v.kind ≠ .ub f := fun f => nui i (by omega) v hv f
    obtain ⟨t, ins, o, hat, hi, hc, hfi⟩ := Frame5.fired_siteU hC hX hv hd hu
    have pc := Frame5.event_pcU hC hX hv hd hu
    have hn' : (workerCode5 Q L g w x).next d' v = none := by
      change (((workerCode5 Q L g w x).next d' v).map _).map _ = none at hn
      exact Option.map_eq_none_iff.mp (Option.map_eq_none_iff.mp hn)
    have blk : g % L.block < 256 := by rw [hp.block]; exact Nat.mod_lt _ (by decide)
    refine worker_live hp hg ⟨by omega, by omega⟩
      (decide (((X.tr g).take i).countP (Execution.isBarId 1) = 1)) d' inv hat hc hfi hu
      ?_ ?_ ?_ hn'
    · rintro r rfl hr ac bs hkd
      obtain ⟨pv, kv⟩ := v
      change kv = _ at hkd
      subst hkd
      change pv = r.site.pc at pc
      rw [hr] at pc
      have hv' : X.get (g, i) = some ⟨2340, .rd ac bs⟩ := by rw [← show pv = 2340 from pc]; exact hv
      simpa only [decide_eq_true_eq, b32, V5.Core.b32] using words hv'
    · rintro r s rfl hs ac bs hkd
      obtain ⟨pv, kv⟩ := v
      change kv = _ at hkd
      subst hkd
      have resp := loader_response hp hX pair hv hd
      rcases hs with hs | hs | ⟨u, hs⟩
      · simp only [Loader.PairResponse, hs] at resp
        rw [resp]
        exact ⟨_, V5.Core.rebuild_b32 _⟩
      · simp only [Loader.PairResponse, hs] at resp
        rw [resp]
        exact ⟨_, V5.Core.rebuild_b32 _⟩
      · change pv = s.site.pc at pc
        subst pc
        have site : s.site.pc = 2382 ∨ s.site.pc = 2399 := by
          rw [hs]; cases u <;> simp [Loader.Site.pc]
        obtain ⟨R, -, hat'⟩ := hat
        exact page_rebuild5 hp hX hg hv hat' hc hfi rfl inv.2.1 site
    · rintro r s rfl hs ac bs hkd
      obtain ⟨pv, kv⟩ := v
      change kv = _ at hkd
      subst hkd
      change pv = s.site.pc at pc
      rw [hs] at pc
      have hv' : X.get (g, i) = some ⟨2423, .rd ac bs⟩ := by rw [← show pv = 2423 from pc]; exact hv
      obtain ⟨j, -, -, val⟩ := pair hv' (.inr rfl)
      rw [val]
      exact ⟨_, V5.Core.rebuild_b32 _⟩

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.Export.NoUb -/

section

public section

/-! # An undefined-behaviour event is in a data lane past the startup

Every worker lane is free of undefined behaviour (`worker_noUb`), and so is a lane all of whose
events up to the one at hand are at pcs of the startup (`Startup.Export.noUb_early`). So an
undefined-behaviour event of a consistent execution is in a data lane (index below 128 in its
block) that has executed an instruction at pc 27 or above. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

theorem ub_past_startup (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : Iface.BaseRead L X) (words : RoleBytes L X)
    (pair : CountBytes Q L X) {g k pc : Nat} {f : Fault}
    (he : X.get (g, k) = some ⟨pc, .ub f⟩) :
    g % L.block < 128 ∧ ∃ j ≤ k, ∃ e, X.get (g, j) = some e ∧ 27 ≤ e.pc := by
  have hg := V5.Frame.lt_of_get hX he
  refine ⟨?_, ?_⟩
  · by_contra hw
    exact worker_noUb hp hX hf base words pair hg (by omega) he f rfl
  · by_contra left
    refine Startup.Export.noUb_early hp hX hf base hg he (fun j hj e' hj' => ?_) f rfl
    by_contra big
    exact left ⟨j, hj, e', hj', by omega⟩

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end

/-! ## Common.MmaState -/

section

public section

/-! # The states of the MMA warp against its script

`mma_cls`: the classification of warp 7. A lane's states are the startup's, the dispatch warp's
and the MMA loop's; the counts come from the ledger, the references and the facts that no
broadcast of the loop is skipped. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat}

/-- **A lane of the MMA warp** has the script's facts at its state, and is past the script at
the exit pc. -/
private theorem mma_script (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) (hg : g < L.threads)
    (hw : g % L.block / 32 = 7) (hk : k ≤ (X.tr g).length) (nu : Frame5.NoUbBefore X g k)
    {σ : (thread Q L g).D} (hs : V5.Frame.stateAt (thread Q L) X g k = some (some σ)) :
    ScriptFacts (mmaCn (Mma.runCount (iterCount Q L (g / L.block))))
      (mmaSlot (Mma.runCount (iterCount Q L (g / L.block)))) (σ.2 .coll) ((thread Q L g).pc σ)
      ((scheduleV Q L).time g σ) ∧ ((thread Q L g).pc σ = 2855 → ∀ c,
      (mmaCn (Mma.runCount (iterCount Q L (g / L.block))) c).isSome = true → c < σ.2 .coll) := by
  have sk : σ.2 .skip = 0 := by
    rw [fcount hs .skip]; exact skip_zero hp hX hf words hw k
  rcases worker_lane hp hX (by omega) hk hs with ⟨d, n, rfl⟩ | ⟨w, x, d, n, rfl⟩
  · have e : n .coll = startCount d.site := by
      rw [startup_coll_count hp hX hf hg nu hs]; cases d.site <;> rfl
    have t : (scheduleV Q L).time g ((.inl d, n) : (thread Q L g).D) = startClock d.site := by
      cases h : d.site <;> simp [scheduleV, siteClock, startupClock, startClock, h]
    refine ⟨?_, fun h => absurd h (start_pc_ne d.site)⟩
    rw [show ((.inl d, n) : (thread Q L g).D).2 .coll = n .coll from rfl, e, t]
    exact start_script (by simp [mmaCn]) (by simp [mmaSlot])
      (fun _ h => by have := mmaSlot_big (Mma.runCount (iterCount Q L (g / L.block))) h; omega)
      (fun r h => by
        have := mmaCn_warp h
        cases r <;> simp [Startup.Entry.pc] at this <;>
          exact absurd this (by decide +kernel)) d.site
  have inv := (reached_table hf hg nu hs).2
  rcases d with dd | ⟨i, s⟩
  · have cnt := mma_dispatch_count hp hX hf hg hw nu hs
    change DispatchRef _ _ _ dd n at inv
    rw [show (g % L.block / 32) = 7 from hw] at inv
    refine mma_dispatch_facts inv sk cnt fun h => ?_
    obtain ⟨s, r⟩ := dd
    have busy := inv.2.1 (.inr rfl) h
    subst h
    rcases busy with rfl | rfl | rfl | rfl | rfl <;> simp [scheduleV, siteClock, workerClock,
      dispatchClock, Lib.Slots.enter, Lib.Slots.publish]
  · rcases i with r | r
    · exact absurd hw (by have := inv.1; omega)
    · obtain ⟨-, ref, p1, p2, fin, -⟩ := inv
      have led := mma_coll_count hp hX hf hg hw nu hs
      have skd := mma_skipped hp hX hf hg hw nu hs
      have sk' : n .skip = 0 := sk
      exact ⟨mma_site_facts ref (reached_table hf hg nu hs).1.1 ⟨p1, p2, fin, led, sk', by omega⟩,
        fun h => absurd h (mma_pc_ne _)⟩

/-- **The classification of the MMA warp.** -/
theorem mma_cls (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) (hw : g % L.block / 32 = 7)
    (nu : ∀ x, SameWarp L g x → NoUbLane X x)
    (released : WarpRel Q L m X (SameWarp L g)) (dead : WarpDead Q L X (SameWarp L g)) :
    WarpCls (scheduleV Q L) m X (SameWarp L g) (CollAt Q L)
      (mmaCn (Mma.runCount (iterCount Q L (g / L.block))))
      (mmaSlot (Mma.runCount (iterCount Q L (g / L.block)))) := by
  refine warpCls_script hp hX ?_ (fun hab hb => mmaSlot_mono _ ?_ hab hb) released dead
  · intro x k σ hx hk hs
    have e : x / L.block = g / L.block := hx.1.2.2.symm
    have hxw : x % L.block / 32 = 7 := by have := hx.2; omega
    have a := mma_script hp hX hf words hx.1.2.1 hxw hk ((nu x hx).before k) (σ := σ) hs
    have c : σ.2 .coll = collCount X x k := fcount hs .coll
    have hpc : (thread Q L x).pc σ = ((scheduleV Q L).code x).pc σ := rfl
    exact hpc ▸ (e ▸ c ▸ a)
  · unfold Mma.runCount; split_ifs <;> omega

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.Export.WarpPairs -/

section

public section

/-! # The facts of two lanes of a warp, from the release facts of each warp's class -/

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The warp collectives of two lanes of any warp**, given that a released lane at a collective
releases its mates and that a stopped pending lane is released. -/
public theorem warp_pairs (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) (nu : ∀ x, NoUbLane X x)
    (released : ∀ g, WarpRel Q L m X (SameWarp L g)) (dead : ∀ g, WarpDead Q L X (SameWarp L g))
    {g h : Nat} (hs : SameWarp L g h) :
    WarpPair m (scheduleV Q L) X (CollAt Q L) (collS Q L) g h := by
  have hg := hs.1.1
  have hS : ∀ {x y} {σ : ((scheduleV Q L).code x).D} {σ' : ((scheduleV Q L).code y).D},
      ((scheduleV Q L).code x).pc σ = ((scheduleV Q L).code y).pc σ' →
        collS Q L x σ = collS Q L y σ' :=
    fun e => by unfold collS; rw [e]
  have ht : V5.Frame.Tracked (scheduleV Q L).code X := fun h k hh => (hf h hh k).1
  have hAg : SameWarp L g g := ⟨⟨hg, hg, rfl⟩, rfl⟩
  have hb : g % L.block < 256 := hp.block ▸ Nat.mod_lt _ (by rw [hp.block]; decide)
  by_cases hd : g % L.block < 128
  · exact warpPair_of_cls (data_cls hp hX hf hg hd (fun x _ => nu x) (released g) (dead g))
      hS ht hs hAg hs
  by_cases h6 : g % L.block / 32 = 6
  · exact warpPair_of_cls (loader_cls hp hX hf h6 (fun x _ => nu x) (released g) (dead g))
      hS ht hs hAg hs
  by_cases h7 : g % L.block / 32 = 7
  · exact warpPair_of_cls (mma_cls hp hX hf words h7 (fun x _ => nu x) (released g) (dead g))
      hS ht hs hAg hs
  exact warpPair_of_cls (idle_cls hp hX hf h6 h7 (by omega) (fun x _ => nu x) (released g)
    (dead g)) hS ht hs hAg hs

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end

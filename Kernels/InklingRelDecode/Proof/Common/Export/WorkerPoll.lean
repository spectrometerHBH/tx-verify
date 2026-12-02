-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Lemmas.Hw.Step.RegIssueAny
import Lemmas.Hw.Step.BarArrival
public import Kernels.InklingRelDecode.Proof.Common.Staged.EpilogueEvent
public import Kernels.InklingRelDecode.Proof.Common.TimeHistory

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

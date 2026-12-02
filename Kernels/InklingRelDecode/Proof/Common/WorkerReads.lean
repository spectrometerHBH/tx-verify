-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.WorkerCall
public import Kernels.InklingRelDecode.Proof.Lib.LeafMiscB
import Kernels.InklingRelDecode.Proof.Cert.Shard4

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

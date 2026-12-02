-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.DataOrdinal
public import Kernels.InklingRelDecode.Proof.Common.LaneEvent
public import Kernels.InklingRelDecode.Proof.Common.ShuffleOrdinal
public import Kernels.InklingRelDecode.Proof.Common.SoftFixed
public import Kernels.InklingRelDecode.Proof.Common.SoftmaxEvent

/-! ## Softmax.Export.RoundBar -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX

@[expose] def mandatory (es : List Event) :=
  es.countP (fun e => e.pc==2241)+es.countP (fun e => e.pc==2251)+
  es.countP (fun e => e.pc==999)+es.countP (fun e => e.pc==1012)

/-- Two plus the number of mandatory loop barriers before the site. A score
wait counts prior rounds. The other rows include the current score receipt. -/
@[expose] def mandatoryAt (p score : Nat) : Option Nat :=
  let start := 4*(score-1)
  if p=1257 then some (4*score+(if score=0 then 2 else 0))
  else if p=2239 ∨ p=2241 then some start
  else if p=2250 ∨ p=2251 then some (start+1)
  else if p=2252 ∨ p=2255 ∨ p=2326 ∨ p=999 then some (start+2)
  else if p=1012 then some (start+3)
  else if p=1013 then some (start+4)
  else none

private theorem position (s : Site) (i n : Nat)
    (pos : mandatoryAt s.pc (i+s.afterS.toNat)=some n) :
    n=4*i+syncPosition s i := by
  have pre (p : Fin 64) :
      mandatoryAt (Site.pre p).pc i=none ∧ mandatoryAt (Site.nxt p).pc i=none := by
    have outside : ∀ p : Fin 64, ∀ b : Bool,
        let pc := (if b then Site.pre p else Site.nxt p).pc
        pc∉[1257,2239,2241,2250,2251,2252,2255,2326,999,1012,1013] := by decide
    have a := outside p true
    have b := outside p false
    simp only [Bool.false_eq_true,ite_true,ite_false,List.mem_cons,List.not_mem_nil,
      or_false,not_or] at a b
    simp_all [mandatoryAt]
  cases s
  case pre p =>
    change mandatoryAt (Site.pre p).pc i=some n at pos; rw [(pre _).1] at pos; cases pos
  case nxt p =>
    change mandatoryAt (Site.nxt p).pc i=some n at pos; rw [(pre _).2] at pos; cases pos
  all_goals simp [mandatoryAt,Site.pc,Site.afterS,syncPosition] at pos ⊢
  all_goals omega

/-- The round of any listed barrier, poll, store, load or branch shuffle
is recovered solely from prefix counts of trace events. -/
theorem round_barriers {Q L m X g k ev n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (get : X.get (g,k)=some ev) (clean : ∀ f, ev.kind≠.ub f)
    (lo : 574<ev.pc) (hi : ev.pc<2331)
    (site : mandatoryAt ev.pc (V5.pollRound 1257 ((X.tr g).take k))=some n) :
    mandatory ((X.tr g).take k)+2=n := by
  have hg := V5.Frame.lt_of_get hX get
  obtain ⟨s,hs,_⟩ := Frame5.good_stateU (J := fun _ _ => True)
    (fun g hg => thread_sound hp hg) hX get
    (fun _ f eq => clean f (congrArg Event.kind eq))
    ⟨control_tracked hp hX g k hg,fun _ _ => trivial⟩
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX get hs clean
  obtain ⟨w,ent,d,c,rfl⟩ := (pc ▸ state_role s).softmax lo hi
  have nu := Frame5.noUbBefore_of_get hX get
  have ref := (reached_table hf hg nu hs).2
  change Ref _ d (softCounts c) at ref
  have total := soft_fixed_total hp hX (List.getElem?_eq_some_iff.mp get).1.le hs nu
  have score := congrArg Cnt.s ref.ledger
  change c (.poll 1257)=d.i+d.site.afterS.toNat at score
  have count (key : Cls) : c key=((X.tr g).take k).countP (cls key) := fcount hs key
  change ev.pc=d.site.pc at pc
  rw [pc] at site
  rw [count] at score
  change V5.pollRound 1257 ((X.tr g).take k)=_ at score
  rw [score] at site
  have found := position _ _ _ site
  rw [count,count,count,count] at total
  exact total.trans found.symm

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end
end

/-! ## Softmax.Export.BarRounds -/

section

public section

/-! # The round of a mandatory rendezvous

A mandatory rendezvous of the softmax loop (pc 2241, 2251, 999, 1012) of round `i` follows `i + 1`
successful polls of `s_ready` and `i` of `o_done`, and has `4 i + p - 2` mandatory rendezvous
before it, `p` its position `0 .. 3` in the round. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat}

/-- The position of a mandatory rendezvous in its round. -/
@[expose] def barPos (pc : Nat) : Nat :=
  if pc = 2241 then 0 else if pc = 2251 then 1 else if pc = 999 then 2 else 3

private theorem bar_site (s : Softmax.Site)
    (h : s.pc = 2241 ∨ s.pc = 2251 ∨ s.pc = 999 ∨ s.pc = 1012) :
    s.afterS = true ∧ s.afterO = true ∧ ∀ i, Softmax.syncPosition s i = barPos s.pc := by
  cases s <;> first
    | exact ⟨rfl,rfl,fun _ => rfl⟩
    | (exfalso; revert h; decide +kernel)
    | (rename_i j; exfalso; revert h; revert j; decide +kernel)

/-- **The round of a mandatory rendezvous.** -/
public theorem bar_round_facts (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) {pc c} (get : X.get (g,k) = some ⟨pc,.bar 0 c .sync⟩)
    (hpc : pc = 2241 ∨ pc = 2251 ∨ pc = 999 ∨ pc = 1012) :
    ∃ i, V5.pollRound 1257 ((X.tr g).take k) = i+1 ∧ V5.pollRound 2239 ((X.tr g).take k) = i ∧
      Softmax.Export.mandatory ((X.tr g).take k) + 2 = 4*i + barPos pc := by
  have clean : ∀ f, (Event.mk pc (.bar 0 c .sync)).kind ≠ .ub f := fun _ => nofun
  have lo : 574 < pc := by omega
  have hi : pc < 2331 := by omega
  obtain ⟨w,ent,d,n,hs,pce⟩ := at_site hp hX get clean lo hi
  have hg := lt_of_get hX get
  have nu := noUbBefore_of_get hX get
  have ref := (reached_table hf hg nu hs).2
  change Softmax.Ref _ d (softCounts n) at ref
  have cnt (key : Cls) : n key = ((X.tr g).take k).countP (cls key) := fcount hs key
  have sc := congrArg Softmax.Cnt.s ref.ledger
  have oc := congrArg Softmax.Cnt.o ref.ledger
  change n (.poll 1257) = d.i + d.site.afterS.toNat at sc
  change n (.poll 2239) = (if d.site.afterO then d.i else d.i-1) at oc
  have pcd : d.site.pc = 2241 ∨ d.site.pc = 2251 ∨ d.site.pc = 999 ∨ d.site.pc = 1012 := by
    rw [← pce]; exact hpc
  obtain ⟨aS,aO,pos⟩ := bar_site d.site pcd
  have fixed := soft_fixed_total hp hX (List.getElem?_eq_some_iff.mp get).1.le hs nu
  simp only [cnt] at fixed
  have posi : Softmax.syncPosition d.site d.i = barPos pc := by
    rw [pos]
    exact congrArg barPos pce.symm
  rw [aS,cnt] at sc
  rw [aO,cnt] at oc
  refine ⟨d.i,?_,?_,?_⟩
  · change V5.pollRound 1257 _ = _ at sc
    simpa using sc
  · simp only [ite_true] at oc
    exact oc
  · simp only [Softmax.fixedCount, posi] at fixed
    exact fixed

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end
end

/-! ## Softmax.Export.ArrivalCredit -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX

/-- Before publishing P for block r, lane zero has consumed r outputs and r+1 scores. -/
public theorem arrival_polls {Q L m X g k l tx cnt rel sc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (get : X.get (g,k)=some ⟨1013,.arrive l tx cnt rel sc⟩) :
    let es := (X.tr g).take k
    let n := es.countP (fun e : Event => e.pc==1013)
    V5.pollRound 2239 es=n ∧ V5.pollRound 1257 es=n+1 := by
  obtain ⟨_, ⟨s, i, v⟩, inv, pc, ref⟩ := softmax_event_ref hp hX hf get (fun _ => nofun)
    (by decide : 574<1013) (by decide : 1013<2331)
  have only (s : Site) : 1013=s.pc → s=.arrive := by
    cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
  obtain rfl := only s pc
  have lead := inv.lead rfl
  have p := congrArg Cnt.p ref.ledger
  have o := congrArg Cnt.o ref.ledger
  have score := congrArg Cnt.s ref.ledger
  change _ = (if g%L.block%128=0 then i else 0) at p
  simp only [lead,ite_true] at p
  dsimp only
  rw [p]
  exact ⟨o,score⟩

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.PhysicalBar -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5
open PTX.V5.Core (countP_take_mono)

@[expose] def entryOrdinal (Q L c) := 3+5*Iface.preloadCount Q L c

private theorem previous_round {Q L X g k w ent d n}
    (len : k≤(X.tr g).length) (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (softState w
        ent d n))) :
    needsPrevious d.site=true → 0<d.i := by
  induction k using Nat.strong_induction_on generalizing d n with
  | h k ih =>
    by_cases initial : d={}
    · subst d; nofun
    obtain ⟨u,old,c,ev,eq,prev,_,move⟩ := soft_prev len initial hs
    exact previous_next (ih u (by omega) (by omega) prev) move

/-- Actual ordinal before any nonfaulting event in the Softmax interior:
setup, preloads, the fixed loop positions, and recorded visits to pc 2326. -/
theorem physical_bar {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (get : X.get (g,k)=some e)
    (clean : ∀ f, e.kind≠.ub f) (lo : 574<e.pc) (hi : e.pc<2331) :
    let es := (X.tr g).take k
    es.countP (Execution.isBarId 0)=entryOrdinal Q L (g/L.block)+mandatory es+
      es.countP (fun x => x.pc==2326) := by
  have hg := lt_of_get hX get
  obtain ⟨s,hs,_⟩ := good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX get (fun _ f h => clean f (congrArg Event.kind h))
    ⟨control_tracked hp hX g k hg,fun _ _ => trivial⟩
  have pc := event_pcU (fun g hg => thread_sound hp hg) hX get hs clean
  obtain ⟨w,ent,d,n,rfl⟩ := (pc ▸ state_role s).softmax lo hi
  have len := (List.getElem?_eq_some_iff.mp get).1.le
  have nu := noUbBefore_of_get hX get
  have fixed := soft_fixed_total hp hX len hs nu
  have physical := data_ordinal hp hX len hs nu
  have count (key : Cls) : n key=((X.tr g).take k).countP (cls key) := fcount hs key
  rw [←fixed] at physical
  simp only [count,cls_bar0] at physical
  change ((X.tr g).take k).countP (Execution.isBarId 0)+2=entryOrdinal Q L (g/L.block)+
    (mandatory ((X.tr g).take k)+2)+((X.tr g).take k).countP (fun e => e.pc==2326) at physical
  dsimp only
  omega

/-- The optional rendezvous can be reached only after the first score round
and after the current round's scratch publication. -/
theorem rescale_mandatory {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (get : X.get (g,k)=some e)
    (atPc : e.pc=2326) (clean : ∀ f, e.kind≠.ub f) : 4≤mandatory ((X.tr g).take k) := by
  have hg := lt_of_get hX get
  obtain ⟨s,hs,_⟩ := good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX get (fun _ f h => clean f (congrArg Event.kind h))
    ⟨control_tracked hp hX g k hg,fun _ _ => trivial⟩
  have pc := event_pcU (fun g hg => thread_sound hp hg) hX get hs clean
  rw [atPc] at pc
  obtain ⟨w,ent,d,n,rfl⟩ := (pc ▸ state_role s).softmax (by decide : 574<2326)
    (by decide : 2326<2331)
  have only (s : Site) : 2326=s.pc → s=.bar24 := by
    cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
  have tag := only d.site pc
  have len := (List.getElem?_eq_some_iff.mp get).1.le
  have pos := previous_round len hs (tag ▸ rfl)
  have fixed := soft_fixed_total hp hX len hs (noUbBefore_of_get hX get)
  have count (key : Cls) : n key=((X.tr g).take k).countP (cls key) := fcount hs key
  simp only [count,fixedCount,tag] at fixed
  change mandatory ((X.tr g).take k)+2=4*d.i+2 at fixed
  omega

theorem rescale_floor {Q L m X g k c} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (get : X.IsBarrier (g,k) 0 c 2326) : entryOrdinal Q L (g/L.block)+4≤
      ((X.tr g).take k).countP (Execution.isBarId 0) := by
  change X.get (g,k)=some ⟨2326,.bar 0 c .sync⟩ at get
  have low := rescale_mandatory hp hX get rfl (by simp)
  have phys := physical_bar hp hX get (by simp) (by dsimp; decide) (by dsimp; decide)
  dsimp only at phys
  omega

private theorem mandatory_mono (es : List Event) {j k : Nat} (le : j≤k) :
    mandatory (es.take j)≤mandatory (es.take k) := by
  unfold mandatory
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (countP_take_mono _ es le)
    (countP_take_mono _ es le)) (countP_take_mono _ es le)) (countP_take_mono _ es le)

/-- No optional rescale has yet occurred at the first scratch publication. -/
theorem before_rescale {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (get : X.get (g,k)=some e)
    (early : mandatory ((X.tr g).take k)<4) : ((X.tr g).take k).countP (fun x => x.pc==2326)=0 := by
  apply List.countP_eq_zero.mpr
  intro x mem hit
  obtain ⟨j,jlt,atJ⟩ := List.mem_iff_getElem.mp mem
  have jk : j<k := by simp only [List.length_take] at jlt; omega
  have full : X.get (g,j)=some x := by
    change (X.tr g)[j]?=some x
    rw [←List.getElem?_take_of_lt jk]
    exact List.getElem?_eq_some_iff.mpr ⟨jlt,atJ⟩
  have late := rescale_mandatory hp hX full (beq_iff_eq.mp hit)
    (noUbBefore_of_get hX get j jk x full)
  exact (Nat.not_le_of_lt early) (late.trans (mandatory_mono _ jk.le))

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end
end

/-! ## Softmax.Export.ButterflyRound -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX

private theorem store_site (s : Site) (h : s.pc=2250) : s=.store10 := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- **The round of the scratch store.** The mandatory rendezvous before it and the shuffles of
the lane before it are fixed by the round `r`. -/
public theorem store_round {Q L m X g u dst ys} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (get : X.get (g,u)=some ⟨2250,.wr dst ys⟩) :
    ∃ r, mandatory ((X.tr g).take u)+2=4*r+1 ∧
      ((X.tr g).take u).countP Execution.isShfl=
        1+Iface.preloadCount Q L (g/L.block)+Lib.shflBase r+7 := by
  have clean : ∀ f, (Event.mk 2250 (.wr dst ys)).kind≠.ub f := fun _ => nofun
  obtain ⟨w,ent,d,n,hs,pce⟩ := at_site hp hX get clean (by show 574<2250; decide)
    (by show 2250<2331; decide)
  have site : d.site=.store10 := store_site _ pce.symm
  have len := (List.getElem?_eq_some_iff.mp get).1.le
  have nu := Frame5.noUbBefore_of_get hX get
  have fixed := soft_fixed_total hp hX len hs nu
  have ord := shfl_ordinal hp hX len hs nu
  have cnt (key : Cls) : n key=((X.tr g).take u).countP (cls key) := fcount hs key
  have shf : n Cls.shfl=((X.tr g).take u).countP Execution.isShfl := fcount hs _
  simp only [cnt] at fixed
  refine ⟨d.i,?_,?_⟩
  · simp only [Softmax.fixedCount,site,Softmax.syncPosition] at fixed
    exact fixed
  · rw [←shf,ord]
    simp [Softmax.shflCount,site,Softmax.shflInRound]
    omega

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end
end

/-! ## Softmax.Export.ReadRound -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX

private theorem load_site (s : Site) (h : s.pc=2252) : s=.ldL := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- At a scratch read the round, the score polls made and the shuffles made are tied. -/
private theorem read_facts {Q L m X g k a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (get : X.get (g,k)=some ⟨2252,.rd a bs⟩) :
    ∃ i, 0 < i ∧ V5.pollRound 1257 ((X.tr g).take k)=i+1 ∧
      ((X.tr g).take k).countP Execution.isShfl=
        1+Iface.preloadCount Q L (g/L.block)+Lib.shflBase i+7 := by
  have clean : ∀ f, (Event.mk 2252 (.rd a bs)).kind≠.ub f := fun _ => nofun
  have hg := V5.Frame.lt_of_get hX get
  obtain ⟨w,ent,d,c,hs,pc⟩ := at_site hp hX get clean (by show 574<2252; decide)
    (by show 2252<2331; decide)
  have len := (List.getElem?_eq_some_iff.mp get).1.le
  have nu := Frame5.noUbBefore_of_get hX get
  have ref := (reached_table hf hg nu hs).2
  change Ref _ d (softCounts c) at ref
  have total := shfl_ordinal hp hX len hs nu
  have score := congrArg Cnt.s ref.ledger
  change c (.poll 1257)=d.i+d.site.afterS.toNat at score
  have count (key : Cls) : c key=((X.tr g).take k).countP (cls key) := fcount hs key
  have site : d.site=.ldL := load_site _ pc.symm
  have prev : 0<d.i := shfl_previous hp hX len hs nu (by rw [site]; rfl)
  rw [count] at score total
  have after : d.site.afterS.toNat=1 := by rw [site]; rfl
  rw [after] at score
  have inRound : shflInRound d.site d.i=7 := by rw [site]; rfl
  simp only [shflCount,inRound] at total
  change ((X.tr g).take k).countP Execution.isShfl=_ at total
  exact ⟨d.i,prev,score,by omega⟩

/-- Two scratch reads of data lanes of one CTA with the same number of earlier shuffles are in
the same round of the loop. -/
public theorem read_round {Q L m X g k h j a bs a' bs'} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (one : X.get (g,k)=some ⟨2252,.rd a bs⟩) (two : X.get (h,j)=some ⟨2252,.rd a' bs'⟩)
    (cta : g/L.block=h/L.block)
    (count : ((X.tr g).take k).countP Execution.isShfl=((X.tr h).take j).countP Execution.isShfl) :
    V5.pollRound 1257 ((X.tr g).take k)=V5.pollRound 1257 ((X.tr h).take j) := by
  obtain ⟨i,pos,round,shfl⟩ := read_facts hp hX hf one
  obtain ⟨i',pos',round',shfl'⟩ := read_facts hp hX hf two
  rw [cta] at shfl
  have : Lib.shflBase i=Lib.shflBase i' := by omega
  have : i=i' := by
    unfold Lib.shflBase at this
    split at this <;> split at this <;> omega
  rw [round,round',this]

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end
end

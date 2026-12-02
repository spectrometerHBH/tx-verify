-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Kernels.InklingRelDecode.Proof.Common.Staged.Early
public import Lemmas.V5.Machine
import Kernels.InklingRelDecode.Proof.Common.LaunchLane
public import Kernels.InklingRelDecode.Proof.Common.BarPhasedW
public import Kernels.InklingRelDecode.Proof.Softmax.Sites
public import Kernels.InklingRelDecode.Proof.Softmax.Data.W1Inp
public import Kernels.InklingRelDecode.Proof.Iface.Objects
public import Kernels.InklingRelDecode.Proof.Lib.Word32
import Kernels.InklingRelDecode.Proof.Softmax.PollStep
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
public import Kernels.InklingRelDecode.Proof.Softmax.RescaleChoice
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5ShFacts
public import Lemmas.V5.Core.Exec
public import Lemmas.V5.Cert.SymExec
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5Blk
import Kernels.InklingRelDecode.Proof.Cert.Shard4
import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
public import Kernels.InklingRelDecode.Proof.Lib.FloatKinds
public import Kernels.InklingRelDecode.Proof.Softmax.Soft.RescaleState
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5
public import Lemmas.V5.Core.Tmpl
import Kernels.InklingRelDecode.Proof.Ref.Softmax
public import Lemmas.V5.Step.OutRun
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
import Lemmas.V5.Domain.Ops
import Kernels.InklingRelDecode.Proof.Cert.Shard0
import Kernels.InklingRelDecode.Proof.Cert.Shard1
import Kernels.InklingRelDecode.Proof.Cert.Shard2
import Kernels.InklingRelDecode.Proof.Cert.Shard3
import Kernels.InklingRelDecode.Proof.Cert.Shard5
import Lemmas.Execution.TraceProjection
public import Kernels.InklingRelDecode.Proof.Lib.TcOperands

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

/-! ## Softmax.Export.BiasAddress -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.Proof

/-- **A bias load of the Softmax region reads the two bytes of an element of `Rel`.** -/
public theorem bias_read {Q L m X g k pc a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : Occurs L X g k ⟨pc,.rd a bs⟩)
    (site : (∃ j : Fin 64, pc = 680 + 2 * j.val) ∨ ∃ j : Fin 64, pc = 1124 + 2 * j.val) :
    ∃ r < Q.b, ∃ tok < Q.qLen r, ∃ head < heads, ∃ c < relPad,
      a.loc = ⟨.global, 0, Q.relBase + 2 * ((Q.qStart r + tok) * Q.strideRel + head * relPad + c)⟩ ∧
      a.size = 2 := by
  obtain ⟨z, x, y, j, B, -, -, -, hz, -, -, -, ht, hh, hc, -, loc, size⟩ := bias_at hp hX hf he site
  exact ⟨z, hz, _, ht, _, hh, _, hc, loc, size⟩

/-- A bias load of the Softmax region reads input bytes. -/
public theorem bias_address {Q L m X g k pc a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : Occurs L X g k ⟨pc,.rd a bs⟩)
    (site : (∃ j : Fin 64, pc = 680 + 2 * j.val) ∨ ∃ j : Fin 64, pc = 1124 + 2 * j.val) :
    Iface.InputAcc Q a := by
  obtain ⟨r, hr, tok, ht, head, hh, c, hc, loc, size⟩ := bias_read hp hX hf he site
  refine ⟨by rw [loc], by rw [loc], fun jj hjj => ?_⟩
  rw [loc]
  exact .inr (.inl ⟨r, hr, tok, ht, head, hh, c, hc, jj, by omega, rfl⟩)

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Data.ExpFam -/

section

public section

/-! # Exponent window facts across round events

The exponent inputs depend on the recorded round words and index. The facts at a site
describe the results of the exponent window or the probability packs. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open RegisterFacts (factsFrom)
open PTX PTX.Proof PTX.EventFrame Control

set_option maxRecDepth 100000
noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

theorem xV_congr {d d' : D} (hm : m0 d = m0 d') (hx : d.v.mx = d'.v.mx) (hi : d.c.i = d'.c.i)
    (hc : d.v.cur = d'.v.cur) (hl : d.v.ld = d'.v.ld) (hs : d.v.s = d'.v.s) :
    xV e L g d = xV e L g d' := by
  funext r
  simp only [xV, w1V, canon, hm, hx, hi, hc, hl, hs]

/-- The sites whose events change none of the words that the exponent window's inputs are made
of: the exponentials' sites, the barrier and the store. -/
@[expose] def plainX : Site → Bool
  | .waitO | .bar22 | .shfl7 | .shfl8 | .shfl9 | .shfl10 | .store10 | .bar23 | .ldL | .shfl11
  | .ldO | .waitLdO | .bar24 | .stO | .bar20 | .tmemSt => true
  | _ => false

/-- The sites of the round that keep the exponentials. -/
@[expose] def keepX : Site → Bool
  | .waitO | .bar22 | .shfl7 | .shfl8 | .shfl9 | .shfl10 | .store10 | .bar23 | .ldL | .shfl11
  | .ldO | .waitLdO | .bar24 | .stO => true
  | _ => false

theorem record_x {d : D} (ev : Event) (z : Site) (h : plainX d.c.site = true) :
    (record L d ev z).m = d.v.m ∧ (record L d ev z).mx = d.v.mx ∧ (record L d ev z).mp = d.v.mp ∧
    (record L d ev z).cur = d.v.cur ∧ (record L d ev z).ld = d.v.ld ∧
    (record L d ev z).s = d.v.s := by
  unfold record
  split <;> simp_all [plainX]

theorem next_i {d : D} {ev : Event} {c' : Control.D}
    (hn : Control.next e L g d.c ev = some (some c')) (h1 : d.c.site ≠ .bar21)
    (h2 : d.c.site ≠ .arrive) : c'.i = d.c.i := by
  cases hs : d.c.site <;> simp only [Control.next, hs] at hn h1 h2 <;> (try split at hn) <;>
    (try split at hn) <;> simp only [Option.some.injEq, reduceCtorEq] at hn <;>
    (try subst hn) <;> simp_all

theorem keep_inRound {s : Site} (h : keepX s = true) : inRound s = true := by
  cases s <;> simp_all [keepX, inRound]

theorem keep_plain {s : Site} (h : keepX s = true) : plainX s = true := by
  cases s <;> simp_all [keepX, plainX]

theorem keep_succ {s z : Site} (h : keepX s = true) (hz : z ∈ succs s) :
    inRound z = true ∧ plainX s = true ∧ z ≠ .bar20 ∧ z ≠ .tmemSt := by
  refine ⟨?_, keep_plain h, ?_, ?_⟩ <;> cases s <;> simp_all [keepX, succs, inRound] <;>
    rcases hz with rfl | rfl <;> simp_all

/-- **The words the exponent window's inputs are made of do not change** at a site that keeps
the exponentials. -/
theorem xV_keep {d d' : D} {ev : Event} (hk : keepX d.c.site = true)
    (hn : succ e L g d ev = some (some d')) : xV e L g d = xV e L g d' := by
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  obtain ⟨hr, hp, h20, htm⟩ := keep_succ hk (next_mem (e := e) (L := L) (g := g) hnc)
  obtain ⟨r1, r2, -, r4, r5, r6⟩ := record_x (L := L) (d := d) ev c'.site hp
  have hb : d.c.site ≠ .bar21 ∧ d.c.site ≠ .arrive := by cases s : d.c.site <;> simp_all [keepX]
  refine xV_congr ?_ r2.symm (next_i hnc hb.1 hb.2).symm r4.symm r5.symm r6.symm
  have h1 : d.c.site ≠ .bar20 ∧ d.c.site ≠ .tmemSt := by cases s : d.c.site <;> simp_all [keepX]
  simp only [m0, h1.1, h1.2, h20, htm, or_self, ite_false]
  exact r1.symm

theorem xF_keep {d d' : D} {ev : Event} (hk : keepX d.c.site = true)
    (hn : succ e L g d ev = some (some d')) : xF e L g d' = xF e L g d := by
  have hx := xV_keep hk hn
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  obtain ⟨hr, -, -, -⟩ := keep_succ hk (next_mem (e := e) (L := L) (g := g) hnc)
  unfold xF xF0 xE
  rw [← hx]
  simp [hr, keep_inRound hk]

theorem xF_round {d : D} (hr : inRound d.c.site = true) (hE : ExpIn (xV e L g d)) :
    xF e L g d = factsFrom xKeys (xE e L g d) := by
  simp only [xF, xF0, hr, hE, ite_true]

theorem xF_bar20 {d : D} (hs : d.c.site = .bar20) (hE : ExpIn (xV e L g d)) :
    xF e L g d = factsFrom kB20 (vP1 (xE e L g d)) := by
  simp [xF, xF0, hs, hE, inRound]

theorem xF_tmemSt {d : D} (hs : d.c.site = .tmemSt) (hE : ExpIn (xV e L g d)) :
    xF e L g d = factsFrom kTm (vP2 (vP1 (xE e L g d))) := by
  simp [xF, xF0, hs, hE, inRound]

theorem xF_no {d : D} (hE : ¬ExpIn (xV e L g d)) : xF e L g d = [] := by simp [xF, hE]

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.ExpEst -/

section

public section

/-! # The exponent window from the shuffle of pc 1838

After the shuffle of pc 1838 the rescale run (pcs 1839 to 1846) and the exponent window (pcs 1847
to 2233) run to the shuffle of pc 2234. The registers the window reads are the rescale run's, the
negated scale and the first window's (`kXin`): their values are `xV` of the state, which the
window turns into the exponentials of `xF`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof Control

set_option maxRecDepth 100000
noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

/-- The registers that the exponent window reads and the rescale run does not write. -/
@[expose] def kHx : List Nat := scoreRegs ++ [179, 180, 499]

theorem kE0_cls : ∀ r ∈ kE0, r = 168 ∨ r = 498 ∨ r = 1914 ∨ r = 1523 ∨ r ∈ kHx := by
  decide +kernel

theorem kHx_not : ∀ r ∈ [168, 498, 1914, 1523, 1520, 1521, 507, 1522], r ∉ kHx := by
  decide +kernel

theorem kHx_cls : ∀ r ∈ kHx, r = 499 ∨ r ∈ kXin := by decide +kernel

/-- The registers the window reads that the first window leaves (and the negated scale). -/
@[expose] def vHs (e : Entry) (L : Launch) (g : Nat) (d : D) : Nat → Value :=
  fun r => if r = 499 then derV e L g 499 else vFin (w1V e L g d) r

/-- **The successor of the shuffle's state** is at the next site with the window's registers
`xV` those of the rescale run on the words of the shuffle. -/
theorem xV_shfl5 {d d' : D} (hs : d.c.site = .shfl5) {mode : ShflMode}
    {sent recv : Value} {bv cv : Nat} {ok : Bool}
    (hn : succ e L g d ⟨1838, .shfl mode sent bv cv recv ok⟩ = some (some d')) :
    d'.c.site = .shfl6 ∧ m0 d' = d.v.m ∧ d'.v.mx = Lib.mxWord d.v.m sent recv ∧
      ∀ r ∈ kE0, xV e L g d' r = if r = 168 ∨ r = 498 ∨ r = 1914 ∨ r = 1523 then
        Lib.alphaVal (scaleW L) d.v.m (Lib.mxWord d.v.m sent recv) r else vHs e L g d r := by
  obtain ⟨c', hnc, hd'⟩ := succ_inv hn
  simp only [Control.next, hs, Option.some.injEq] at hnc
  subst hnc
  have hm0 : m0 d' = d.v.m := by rw [hd']; simp [m0, record, hs]
  have hmx : d'.v.mx = Lib.mxWord d.v.m sent recv := by rw [hd']; simp [record, hs]
  have hw1 : w1V e L g d' = w1V e L g d := by rw [hd']; simp [w1V, canon, m0, record, hs]
  exact ⟨by rw [hd'], hm0, hmx, fun r _ => by simp only [xV, hm0, hmx, hw1, vHs]⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.ExpTab -/

section

public section

/-! # The exponent window's facts across the update

From the shuffles of pcs 2234 and 2255 and the wait of pc 2329 the thread runs to the next event of
the round or, through the update of pc 949, to the barrier of pc 999. The exponentials' facts
hold by position (the table `xtKeys`); the pack of pcs 951 to 998 is a jump of the table whose
facts at the barrier are the pack's words and the singles. After the barrier the second pack
(pcs 1000 to 1007) is a jump to the store. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open RegisterFacts (holds_factsFrom_mono)
open PhaseFacts (TabAt TabGood evAtB inIvs phi tabScan)
open PTX PTX.Proof PTX.EventFrame Control

set_option maxRecDepth 100000
noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

/-- The registers of the facts by position: the exponentials, at the barrier the pack's words. -/
@[expose] def xtKeys (pc : Nat) : List Nat := if pc = 999 then kB20 else xKeys
@[expose] def xtPost (pc : Nat) : Bool := decide (pc = 999)
@[expose] def xtSpec (pc : Nat) : Bool := decide (pc = 951)

/-- The tables' facts after the barrier: the singles, at the store the 32 words. -/
@[expose] def ytKeys (pc : Nat) : List Nat := if 1008 ≤ pc then kTm else kB20
@[expose] def ytPost (pc : Nat) : Bool := decide (1008 ≤ pc)
@[expose] def ytSpec (pc : Nat) : Bool := decide (pc = 1000)

theorem ev_999 : evAtB kernel 999 = true := by decide +kernel

theorem xt_jump {ivs : List (Nat × Nat)} (W : Nat → Value) :
    ∀ pc, xtSpec pc = true → inIvs ivs pc = true → ∀ t : TState, t.pc = pc → t.fault = none →
      TabAt xtKeys xtPost W (vP1 W) t →
      (∃ w, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t w ∧ t ≠ w ∧
        TabGood kernel ivs xtKeys xtPost W (vP1 W) w) ∨
        V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t := by
  intro pc hsp hin t hpc hf hT
  have h : pc = 951 := by simpa [xtSpec] using hsp
  subst h
  refine jump_segU (pk1_seg (K := xKeys) (by decide +kernel) W) (by decide) (by simp [ev_999])
    (fun R hR => ?_) (fun R hR => ?_) t hpc hf hT
  · simpa [phi, xtKeys, xtPost] using hR
  · exact holds_factsFrom_mono hR (by decide +kernel)

theorem yt_jump {ivs : List (Nat × Nat)} (h8 : inIvs ivs 1008 = true) (W : Nat → Value) :
    ∀ pc, ytSpec pc = true → inIvs ivs pc = true → ∀ t : TState, t.pc = pc → t.fault = none →
      TabAt ytKeys ytPost (vP1 W) (vP2 (vP1 W)) t →
      (∃ w, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t w ∧ t ≠ w ∧
        TabGood kernel ivs ytKeys ytPost (vP1 W) (vP2 (vP1 W)) w) ∨
        V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t := by
  intro pc hsp hin t hpc hf hT
  have h : pc = 1000 := by simpa [ytSpec] using hsp
  subst h
  refine jump_segU (pk2_seg (K := kB20) (by decide +kernel) (vP1 W)) (by decide) (by simp [h8])
    (fun R hR => ?_) (fun R hR => ?_) t hpc hf hT
  · simpa [phi, ytKeys, ytPost] using hR
  · exact holds_factsFrom_mono hR (by decide +kernel)

theorem xt_scan1 : tabScan kernel [(949, 3), (2235, 4)] xtKeys xtPost xtSpec = true := by
  decide +kernel
theorem xt_scan2 : tabScan kernel [(949, 3), (2256, 4)] xtKeys xtPost xtSpec = true := by
  decide +kernel
theorem xt_scan3 : tabScan kernel [(949, 3), (2330, 3)] xtKeys xtPost xtSpec = true := by
  decide +kernel
theorem yt_scan : tabScan kernel [(1000, 1), (1008, 2)] ytKeys ytPost ytSpec = true := by
  decide +kernel

theorem xV_cross {d : D} {ev : Event} {c' : Control.D}
    (hs : d.c.site = .shfl6 ∨ d.c.site = .shfl12 ∨ d.c.site = .waitStO)
    (hnc : Control.next e L g d.c ev = some (some c'))
    (hz : c'.site = .bar20 ∨ c'.site = .waitO ∨ c'.site = .ldO) :
    xV e L g ⟨c', record L d ev c'.site⟩ = xV e L g d := by
  have hb : d.c.site ≠ .bar21 ∧ d.c.site ≠ .arrive := by rcases hs with h | h | h <;> simp [h]
  refine (xV_congr ?_ ?_ (next_i hnc hb.1 hb.2).symm ?_ ?_ ?_).symm
  all_goals rcases hs with h | h | h <;> rcases hz with hz | hz | hz <;>
    simp [m0, record, h, hz]

theorem xKeys_ne : ∀ r ∈ xKeys, r ≠ 1530 ∧ r ≠ 1545 := by decide +kernel

theorem xV_bar20 {d : D} {ev : Event} {c' : Control.D} (hs : d.c.site = .bar20)
    (hnc : Control.next e L g d.c ev = some (some c')) (hz : c'.site = .tmemSt) :
    xV e L g ⟨c', record L d ev c'.site⟩ = xV e L g d := by
  have hp : plainX d.c.site = true := by rw [hs]; rfl
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := record_x (L := L) (d := d) ev c'.site hp
  refine (xV_congr ?_ r2.symm (next_i hnc (by simp [hs]) (by simp [hs])).symm r4.symm r5.symm
    r6.symm).symm
  simp only [m0, hs, hz, true_or, or_true, ite_true]
  rw [hz] at r3
  exact r3.symm

theorem shfl_keep {t u : TState} {pc rr : Nat} {ty : Option DType} {a b c mask : Opnd}
    {ev : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.warp ⟨.shfl .bfly, ty, [some rr], [a, b, c], some mask⟩)) ev (some u))
    (hr : ∀ r ∈ xKeys, r ≠ rr) :
    u.pc = t.pc + 1 ∧ u.sub = t.sub ∧ u.acc = t.acc ∧ ∀ r ∈ xKeys, u.regs r = t.regs r := by
  change Fires pc (warpTmpl L g t ⟨.shfl .bfly, ty, [some rr], [a, b, c], some mask⟩)
    ev (some u) at hf
  obtain ⟨-, -, -, -, -, -, recv, -, -, hu⟩ := Ref.SoftmaxStrict.fires_shflD (d := rr) rfl hf
  subst hu
  exact ⟨rfl, rfl, rfl, fun r h => by
    simp only [PTX.next, setReg]
    rw [Function.update_of_ne (hr r h)]⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.ExpPath -/

section

public section

/-! # The exponent window's local checkpoints

The certified rescale prefix, first exponent run and software exponent assumptions give
the registers at each software exponent entry and at the second exponent run's entry. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Core (run)
open RegisterFacts (factsFrom holds_append holds_mem holds_of_mem holds_of_pointwise lookup_some)
open RegisterFacts (mem_factsFrom valueEx)
open PTX PTX.Proof

set_option maxRecDepth 100000

noncomputable section
variable {L : Launch} {g : Nat}

private theorem exponent_forward : Lib.fwdWin 1839 2234 = true := by decide +kernel

private theorem keep_to_exit {a n b : Nat} {keep : List Nat} {t u : TState}
    (hC : Ref.SoftmaxVals.ClosedX [(a, n)] [] [b] keep = true)
    (hSpan : a + n = b) (hN : 0 < n) (h1 : 1839 ≤ b) (h2 : b ≤ 2234)
    (ht : t.pc = a) (hp : Ref.SoftmaxVals.PlainS t)
    (hu : u.pc = b) (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t u) :
    ∀ r ∈ keep, u.regs r = t.regs r := by
  have ini : (Ref.SoftmaxVals.inIvs [(a, n)] t.pc || ([] : List Nat).contains t.pc) =
      true := by simp [Ref.SoftmaxVals.inIvs, ht, hN]
  rcases Ref.SoftmaxVals.closedX_run hC ini hp hr with ⟨hi, _⟩ | ⟨v, hv, hpcv, -, hk⟩
  · simp [Ref.SoftmaxVals.inIvs, hu, hSpan] at hi
  · have hpc : v.pc = b := by simpa using hpcv
    have e := Lib.rtg_fwd_unique exponent_forward hv (by omega) (by omega) (hu.trans hpc.symm)
    simpa [e] using hk

private theorem alpha_keeps : Ref.SoftmaxVals.ClosedX [(1839, 8)] [] [1847] kHx = true := by
  decide +kernel

private theorem exp1_keeps :
    Ref.SoftmaxVals.ClosedX [(1847, 66)] [] [1913] (keep runE1.ins kE0) = true := by
  decide +kernel

private theorem rescale_end {t t' : TState} {m sent recv : Value} {vH V : Nat → Value}
    (ht : V5.Cert.At t 1839
      ([(1520, sent), (1521, recv), (1914, m), (498, scaleW L)] ++ factsFrom kHx vH))
    (hV : ∀ r ∈ kE0, V r = if r = 168 ∨ r = 498 ∨ r = 1914 ∨ r = 1523 then
      Lib.alphaVal (scaleW L) m (Lib.mxWord m sent recv) r else vH r)
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t')
    (hlo : 1847 ≤ t'.pc) (hhi : t'.pc ≤ 2234) :
    ∃ u, V5.Cert.At u 1847 (factsFrom kE0 V) ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' := by
  obtain ⟨hpc, hsub, hacc, hft, hF⟩ := ht
  have input : Ref.SoftmaxVals.AlphaIn L m sent recv t.regs :=
    ⟨RegisterFacts.holds_mem hF (by simp), RegisterFacts.holds_mem hF (by simp),
      RegisterFacts.holds_mem hF (by simp), RegisterFacts.holds_mem hF (by simp)⟩
  have initialRun := (Ref.SoftmaxVals.alpha_prefixes (L := L) (g := g) m sent recv).2.2
  obtain ⟨u, htau, hq | ⟨before, f, stop⟩⟩ := initialRun t hpc hsub hacc hft input
  swap
  · rcases V5.Core.rtg_tau_total hr htau with hv | hv
    · have hf := (Lib.rtg_fwd exponent_forward hv (by omega) hhi).1
      omega
    · rcases Relation.ReflTransGen.cases_head hv with rfl | ⟨w, hw, _⟩
      · omega
      · exact (V5.Core.not_tau_of_stops ⟨_, stop⟩ hw).elim
  obtain ⟨hu, hs, ha, hf, hmu, facts⟩ := hq
  have kept := keep_to_exit alpha_keeps rfl (by decide) (by decide) (by decide) hpc
    ⟨hsub, hacc, hft⟩ hu htau
  have htgt : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' := by
    rcases V5.Core.rtg_tau_total htau hr with h | h
    · exact h
    · have hh := (Lib.rtg_fwd exponent_forward h (by omega) hhi).1
      have e : u = t' := Lib.rtg_fwd_unique exponent_forward h (by omega) hhi (by omega)
      rw [e]
  let alpha := Lib.alphaVal (scaleW L) m (Lib.mxWord m sent recv)
  have outFacts : ∀ p ∈ [(498, scaleW L), (1914, m), (1522, Lib.mxWord m sent recv),
      (168, alpha 168), (507, alpha 507)], u.regs p.1 = some p.2 := facts
  refine ⟨u, ⟨hu, hs, ha, hf, RegisterFacts.holds_of_pointwise fun r hk => ?_⟩, htgt⟩
  rw [hV r hk]
  rcases kE0_cls r hk with rfl | rfl | rfl | rfl | hk
  · simp only [true_or, ↓reduceIte]
    change u.regs 168 = some (alpha 168)
    exact outFacts (168, alpha 168) (by simp)
  · simp only [true_or, or_true, ↓reduceIte]
    rw [alphaVal_c]
    exact outFacts (498, scaleW L) (by simp)
  · simp only [true_or, or_true, ↓reduceIte]
    rw [alphaVal_m]
    exact outFacts (1914, m) (by simp)
  · simpa using hmu
  · have hn := kHx_not
    have hd : ¬(r = 168 ∨ r = 498 ∨ r = 1914 ∨ r = 1523) := by
      rintro (rfl | rfl | rfl | rfl)
      all_goals exact (hn _ (by simp)) hk
    rw [ite_eq_right hd, kept r hk]
    exact RegisterFacts.holds_mem hF (List.mem_append_right _ (mem_factsFrom hk))

private theorem first_exponent_end {t t' : TState} {V : Nat → Value}
    (ht : V5.Cert.At t 1847 (factsFrom kE0 V))
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t')
    (hb : 1913 ≤ t'.pc) :
    ∃ u, V5.Cert.At u 1913 (factsFrom kE1 (vE1 V)) ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' := by
  obtain ⟨k0, -, -, -, -, -⟩ := kE_ok
  have init : V5.Cert.Holds t.regs (Gen.ex1_facts0 V) := by
    change V5.Cert.Holds t.regs (runE1.fs0 V)
    rw [runE1_ok.h0]
    exact RegisterFacts.holds_of_pointwise fun r hr => RegisterFacts.holds_mem ht.2.2.2.2
      (mem_factsFrom (List.contains_iff_mem.mp (List.all_eq_true.mp k0 r hr)))
  obtain ⟨-, u, hrun, hu, hrest⟩ :=
    Gen.ex1_path L g V t ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, init⟩ t' hr hb
  have kept := keep_to_exit exp1_keeps rfl (by decide) (by decide) (by decide) ht.1
    ⟨ht.2.1, ht.2.2.1, ht.2.2.2.1⟩ hu.1 (V5.Core.run_rtg hrun)
  have hs : V5.Cert.Holds u.regs (Gen.ex1_facts3 V ++ factsFrom (keep runE1.ins kE0) V) :=
    (holds_append _ _ _).mpr ⟨hu.2.2.2.2, holds_of_pointwise fun r hr' => by
      rw [kept r hr']
      exact RegisterFacts.holds_mem ht.2.2.2.2 (mem_factsFrom (List.mem_filter.mp hr').1)⟩
  have hf := holds_ex hs
  change V5.Cert.Holds u.regs (factsFrom kE1 (vE1 V)) at hf
  exact ⟨u, ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hf⟩, hrest⟩

private theorem software_end {K : List Nat} {V : Nat → Value} {n : Nat} (hn : n ≤ 16)
    (hx : ∀ i < n, swX (swPc i) ∈ K) (hnum : ∀ i < n, SK.ni.Has (V (swX (swPc i)))) :
    ∀ {t t'}, V5.Cert.At t (swPc 0) (factsFrom K V) →
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' → swPc n ≤ t'.pc →
      ∃ u, V5.Cert.At u (swPc n) (factsFrom (swKs K n) (swVs V n)) ∧
        Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' := by
  induction n with
  | zero => exact fun ht hr _ => ⟨_, ht, hr⟩
  | succ n ih =>
    intro t t' ht hr hb
    have order : swPc n < swPc (n + 1) := by simp only [swPc]; omega
    obtain ⟨u, hu, hre⟩ := ih (by omega) (fun i hi => hx i (by omega))
      (fun i hi => hnum i (by omega)) ht hr (order.le.trans hb)
    have hs := sw_seg (L := L) (g := g) (swPc_site (i := n) (by omega)) (K := swKs K n)
      (V := swVs V n)
      (swKs_mem (fun j hj => swDis_xw (by omega) hj) (hx n (by omega)))
      (by rw [swVs_other fun j hj => swDis_xy (by omega) hj]; exact hnum n (by omega))
    obtain ⟨v, hv, hat⟩ := hs u hu
    have htau : Tau kernel Assumptions.all L g u v := by
      have h : V5.Core.run kernel Assumptions.all L g 1 u = some v := hv
      cases hh : V5.Core.tauStep kernel Assumptions.all L g u with
      | none => simp [V5.Core.run, hh] at h
      | some v' =>
        simp [V5.Core.run, hh] at h
        exact V5.Core.tauStep_iff.mp (h ▸ hh)
    have hpc : swPc n + 11 = swPc (n + 1) := by simp only [swPc]; omega
    rw [hpc] at hat
    rcases Relation.ReflTransGen.cases_head hre with rfl | ⟨w, hw, hrest⟩
    · exact (Nat.not_le_of_gt (hu.1 ▸ order) hb).elim
    · obtain rfl := V5.Core.tau_det htau hw
      exact ⟨v, hat, hrest⟩

/-- A reached state at or beyond an exponent entry comes from that certified checkpoint. -/
theorem exp_path (m sent recv : Value) (vH : Nat → Value) {V : Nat → Value} (hE : ExpIn V)
    (hV : ∀ r ∈ kE0, V r = if r = 168 ∨ r = 498 ∨ r = 1914 ∨ r = 1523 then
      Lib.alphaVal (scaleW L) m (Lib.mxWord m sent recv) r else vH r) {n : Nat} (hn : n ≤ 16)
    {t t' : TState}
    (ht : V5.Cert.At t 1839
      ([(1520, sent), (1521, recv), (1914, m), (498, scaleW L)] ++ factsFrom kHx vH))
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t')
    (hb : swPc n ≤ t'.pc) (ht' : t'.pc ≤ 2234) :
    ∃ u, V5.Cert.At u (swPc n) (factsFrom (swKs kE1 n) (swVs (vE1 V) n)) ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' := by
  have lo : 1913 ≤ t'.pc := by simp only [swPc] at hb; omega
  obtain ⟨u, hu, hrest⟩ := rescale_end ht hV hr (by omega) ht'
  obtain ⟨v, hv, endPath⟩ := first_exponent_end hu hrest lo
  obtain ⟨-, k1, -, k3, -, -⟩ := kE_ok
  exact software_end hn
    (fun i hi => by simpa using List.all_eq_true.mp k1 i (by simpa using lt_of_lt_of_le hi hn))
    (fun i hi => vE1_has hE (by
      simpa [xRegs] using List.all_eq_true.mp k3 i (by simpa using lt_of_lt_of_le hi hn)))
    hv endPath hb

private theorem exponent_closed :
    Ref.SoftmaxVals.ClosedX [(1839, 395)] [] [2234] [] = true := by
  decide +kernel

/-- A clean stop of the exponent window has the second run's certified outputs. -/
theorem exponent_stop (m sent recv : Value) (vH : Nat → Value) {V : Nat → Value}
    (hE : ExpIn V)
    (hV : ∀ r ∈ kE0, V r = if r = 168 ∨ r = 498 ∨ r = 1914 ∨ r = 1523 then
      Lib.alphaVal (scaleW L) m (Lib.mxWord m sent recv) r else vH r)
    {t u : TState}
    (ht : V5.Cert.At t 1839
      ([(1520, sent), (1521, recv), (1914, m), (498, scaleW L)] ++ factsFrom kHx vH))
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t u)
    (hu : V5.Core.Stops kernel Assumptions.all L g u)
    (hclean : ∀ f, out kernel Assumptions.all L g u ≠ .ev (.ub f)) :
    V5.Cert.Holds u.regs (factsFrom xKeys (vE3 V)) := by
  have atExit : u.pc = 2234 := by
    have start : (Ref.SoftmaxVals.inIvs [(1839, 395)] t.pc || ([] : List Nat).contains t.pc) =
        true := by rw [ht.1]; decide
    rcases Ref.SoftmaxVals.closedX_run exponent_closed start
      ⟨ht.2.1, ht.2.2.1, ht.2.2.2.1⟩ hr with ⟨hi, _⟩ | ⟨w, hw, hpc, hp, _⟩
    · have hIn : Ref.SoftmaxVals.inIvs [(1839, 395)] u.pc = true := by simpa using hi
      obtain ⟨f, hf⟩ := Ref.SoftmaxVals.closedX_stop exponent_closed hIn hu
      exact (hclean f hf).elim
    · have he : w.pc = 2234 := by simpa using hpc
      have hc := (code_at% 2234)
      rw [← he] at hc
      have ho := V5.Core.out_event (A := Assumptions.all) (L := L) (g := g) hp.2.2 hc rfl rfl
      exact (congrArg TState.pc (V5.Core.stop_unique hw .refl hu ⟨_, ho⟩)).trans he
  obtain ⟨w, hw, hwu⟩ := exp_path m sent recv vH hE hV (n := 16) le_rfl ht hr
    (by rw [atExit]; decide) atExit.le
  obtain ⟨-, -, reads, -, -, -⟩ := kE_ok
  have hIn : V5.Cert.Holds w.regs (Gen.ex2_facts0 (vE2 V)) := by
    change V5.Cert.Holds w.regs (runE2.fs0 (vE2 V))
    rw [runE2_ok.h0]
    exact RegisterFacts.holds_of_pointwise fun r hk => RegisterFacts.holds_mem hw.2.2.2.2
      (mem_factsFrom (List.contains_iff_mem.mp (List.all_eq_true.mp reads r hk)))
  have hwpc : w.pc = 2089 := hw.1
  have hRun := Gen.ex2_run L g (vE2 V) w
    ⟨hwpc, hw.2.1, hw.2.2.1, hw.2.2.2.1, hIn⟩
  by_cases hcond : Gen.ex2_cond (vE2 V)
  · obtain ⟨q, hq, ha⟩ := hRun.1 hcond
    have hc := (code_at% 2234)
    rw [← ha.1] at hc
    have ho := V5.Core.out_event (A := Assumptions.all) (L := L) (g := g)
      ha.2.2.2.1 hc rfl rfl
    have same := V5.Core.stop_unique hwu (V5.Core.run_rtg hq) hu ⟨_, ho⟩
    subst u
    have hf : V5.Cert.Holds q.regs (runE2.fs1 (vE2 V)) :=
      ha.2.2.2.2
    refine holds_of_pointwise fun r hk => ?_
    obtain ⟨v, hv⟩ := lookup_some (F := runE2.fs1 (vE2 V)) (r := r)
      (by rw [runE2_ok.h1]; exact hk)
    change q.regs r = some (valueEx (vE2 V) (runE2.fs1 (vE2 V)) r)
    rw [valueEx, hv]
    exact holds_mem hf (mem_of_lookupK hv)
  · obtain ⟨q, f, hq, hf⟩ := hRun.2 hcond
    have same := V5.Core.stop_unique hwu hq hu ⟨_, hf⟩
    exact (hclean f (same ▸ hf)).elim

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Soft.Typed -/

section

/-! # The words of the value state are typed along the trace

The bias words a thread's loads return are `bf16` numbers (`bias_half`), so the words its value
state holds are bias words; given that the scores its score load returns are numbers, the state is
typed (`VTyp`) at every softmax state. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft
open PTX.V5.Core (b32)
open PTX PTX.Proof Control Data PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

variable {Q : Params} {L : Launch} {g : Nat}

/-- **The step keeps the value state typed**, when the score loads return numbers. -/
public theorem vtyp_succ {m : Mem0} {X : Execution} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    {k : Nat} {ent : Control.Entry} {old y : Data.D} {e : Event} (he : X.get (g, k) = some e)
    (pc : e.pc = old.c.site.pc) (hn : succ ent L g old e = some (some y)) (hv : VTyp old.v) :
    VTyp y.v := by
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  obtain ⟨pc0, kind⟩ := e
  refine vtyp_step hv (fun ⟨j, hj⟩ a bs hk => ?_) (fun hs a vals sh hk => ?_)
  · have site : (∃ j : Fin 64, pc0 = 680 + 2 * j.val) ∨ ∃ j : Fin 64, pc0 = 1124 + 2 * j.val := by
      rcases hj with h | h <;> rw [h] at pc
      · exact .inl ⟨j, pc⟩
      · exact .inr ⟨j, pc⟩
    cases hk
    obtain ⟨x, hx⟩ := bias_half hp hX hf he site
    show Bw ((rebuild 3 bs).toOption.getD (b32 0))
    rw [hx]
    exact Or.inl ⟨x, rfl⟩
  · cases hk
    have h0 : pc0 = 1265 := pc.trans (by rw [hs]; rfl)
    subst h0
    exact hS k a vals sh he

/-- **The value state is typed at every softmax state**, when the score loads return numbers. -/
public theorem soft_vtyp {m : Mem0} {X : Execution} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x) :
    ∀ k, k ≤ (X.tr g).length → ∀ s, V5.Frame.stateAt (lateThread Q L) X g k = some (some s) →
      Frame5.NoUbBefore X g k → ∀ w ent y n, s = softVState w ent y n → VTyp y.v := by
  refine soft_induct hp hX (fun _ y => VTyp y.v) (fun _ => ⟨fun _ => bw_dflt, fun _ => bw_dflt,
    fun x hx => by simp at hx⟩) ?_
  intro k ent old y e he hu pc hn hv
  exact vtyp_succ hp hX hf hS he pc hn hv

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft

end

/-! ## Softmax.Soft.Ni -/

section

/-! # The maxima of the value state are typed along the trace

Given that the score loads return numbers and that the shuffles of pc 1838 send and bring numbers
or `-inf`, the value state is typed and its running maxima are numbers or `-inf` at every softmax
state. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft
open PTX PTX.Proof Control Data

variable {Q : Params} {L : Launch} {g : Nat}

/-- **A step of the value machine keeps the typing and the maxima.** -/
public theorem soft_ni_step {m : Mem0} {X : Execution} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (h5 : ∀ k mode sent b c recv ok, X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ →
      SK.ni.Has sent ∧ SK.ni.Has recv) {k : Nat} {ent : Control.Entry} {old y : Data.D}
    {e : Event} (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f)
    (pc : e.pc = old.c.site.pc) (hn : succ ent L g old e = some (some y))
    (hv : VTyp old.v ∧ NiVals old.v) : VTyp y.v ∧ NiVals y.v := by
  refine ⟨vtyp_succ hp hX hf hS he pc hn hv.1, ?_⟩
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  refine ni_step hv.2 fun hs mode a b c r ok hk => ?_
  have e1 : e.pc = 1838 := by rw [pc, hs]; rfl
  obtain ⟨pc0, kind⟩ := e
  change pc0 = 1838 at e1
  subst e1
  change kind = _ at hk
  subst hk
  exact h5 k mode a b c r ok he

/-- **The value state is typed and its maxima are numbers or `-inf`** at every softmax state. -/
public theorem soft_ni {m : Mem0} {X : Execution} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (h5 : ∀ k mode sent b c recv ok, X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ →
      SK.ni.Has sent ∧ SK.ni.Has recv) :
    ∀ k, k ≤ (X.tr g).length → ∀ s, V5.Frame.stateAt (lateThread Q L) X g k = some (some s) →
      Frame5.NoUbBefore X g k → ∀ w ent y n, s = softVState w ent y n →
        VTyp y.v ∧ NiVals y.v := by
  refine soft_induct hp hX (fun _ y => VTyp y.v ∧ NiVals y.v) (fun _ => ⟨⟨fun _ => bw_dflt,
    fun _ => bw_dflt, fun x hx => by simp at hx⟩, ni_init⟩) ?_
  intro k ent old y e he hu pc hn hv
  exact soft_ni_step hp hX hf hS h5 he hu pc hn hv

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft

end

/-! ## Softmax.Data.LaneStopV -/

section

/-! # The native machine state before the last event of a lane

`lane_stop5` is `lane_stop` on the native value thread `lateThread`: the softmax value state `y`
before an event of a data lane, its native facts (`softValEx`) at the state where the event
fired, and the typing of its words. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Assumption Control Soft

variable {Q : Params} {L : Launch} {g : Nat}

/-- **The stop before an event** on the native value thread, with the induction of the value
machine. -/
public theorem lane_stop_core5 {m : Mem0} {X : Execution} {k : Nat} {e : Event} {t0 : TState}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (get : X.get (g, k) = some e)
    (hr1 : Run kernel Assumptions.all L g {} ((X.tr g).take (k + 1)) (some t0))
    (lo : 574 < e.pc) (hi : e.pc < 2331) :
    ∃ ent y sp, y.c.site.pc = e.pc ∧ (softValEx ent L g).AtD y sp ∧
      EStep kernel Assumptions.all L g sp e (some t0) ∧
      ∀ J : Nat → Data.D → Prop, (∀ k, J k {}) →
        (∀ k ent old y e, X.get (g, k) = some e → (∀ f, e.kind ≠ .ub f) →
          e.pc = old.c.site.pc → succ ent L g old e = some (some y) → J k old → J (k + 1) y) →
        J k y := by
  have hk : (X.tr g)[k]? = some e := get
  have len : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp hk).1.le
  obtain ⟨u, s, -, -, hes⟩ := Frame5.run_unsnoc _ e (by
    rw [List.take_add_one, hk, Option.toList_some] at hr1
    exact hr1)
  have clean : ∀ f, e.kind ≠ .ub f := fun f h => by
    obtain ⟨ins1, hc1, -, hf1⟩ := EventFrame.estep_event_source hes
    exact fires_some_not_ub hf1 e.pc f (by cases e; simp_all)
  obtain ⟨w, ent, d, n, hsc, atpc⟩ := at_site hp hX get clean lo hi
  obtain ⟨y, hy, hs0⟩ := lateSoft_of_control hsc
  have nub := Frame5.noUbBefore_of_get hX get
  obtain ⟨sp, ins0, hat, -, -, hes'⟩ := Frame5.post_event (C := lateThread Q L)
    (fun g h => lateThread_sound hp h) hX get hr1 hs0
  change (softValEx ent L g).AtD y sp at hat
  exact ⟨ent, y, sp, by rw [hy]; exact atpc.symm, hat, hes', fun J init step =>
    soft_induct hp hX J init step k len _ hs0 nub w ent y n rfl⟩

/-- **The stop before an event** on the native value thread, with the typing of `y`'s words. -/
public theorem lane_stop5 {m : Mem0} {X : Execution} {k : Nat} {e : Event} {t0 : TState}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (h5 : g % L.block < 128 → ∀ k mode sent b c recv ok,
      X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ → SK.ni.Has sent ∧ SK.ni.Has recv)
    (lane : g % L.block < 128) (get : X.get (g, k) = some e)
    (hr1 : Run kernel Assumptions.all L g {} ((X.tr g).take (k + 1)) (some t0))
    (lo : 574 < e.pc) (hi : e.pc < 2331) :
    ∃ ent y sp, y.c.site.pc = e.pc ∧ (softValEx ent L g).AtD y sp ∧
      EStep kernel Assumptions.all L g sp e (some t0) ∧ VTyp y.v ∧ NiVals y.v := by
  obtain ⟨ent, y, sp, h1, h2, h3, ind⟩ := lane_stop_core5 hp hX get hr1 lo hi
  exact ⟨ent, y, sp, h1, h2, h3, ind (fun _ y => VTyp y.v ∧ NiVals y.v)
    (fun _ => ⟨⟨fun _ => bw_dflt, fun _ => bw_dflt, fun x hx => by simp at hx⟩, ni_init⟩)
    fun k ent old y e he hu pc hn hv => soft_ni_step hp hX hf hS (h5 lane) he hu pc hn hv⟩

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end

/-! ## Softmax.Data.LaneStopO -/

section

public section

/-! # The accumulator words of the value state are numbers

The words the accumulator load of pc 2260 returned (`Vals.ov`) are numbers when the loads of the
lane are: `lane_stop_o` is `lane_stop5` with that fact about the machine state `y`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Assumption Control Soft

variable {Q : Params} {L : Launch} {g : Nat}

/-- The accumulator words of the value state are numbers. -/
@[expose] def OTyp (v : Vals) : Prop := ∀ x ∈ v.ov, SK.fl.Has x

/-- **The step keeps the accumulator words numbers**, given the words of the load of pc 2260. -/
theorem otyp_step {d : D} {ev : Event} {s : Site} (hv : OTyp d.v)
    (ho : d.c.site = .ldO → ∀ a vals sh, ev.kind = .tc (.ld a vals sh) → ∀ x ∈ vals,
      SK.fl.Has x) : OTyp (record L d ev s) := by
  unfold record
  split <;> (try dsimp only) <;> (try split) <;> first | exact hv | exact ho ‹_› _ _ _ ‹_›

/-- **The stop before an event**, with the typing of the value state and of its accumulator
words: the loads of pc 2260 of the lane return numbers (`hO`). -/
public theorem lane_stop_o {m : Mem0} {X : Execution} {k : Nat} {e : Event} {t0 : TState}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (h5 : g % L.block < 128 → ∀ k mode sent b c recv ok,
      X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ → SK.ni.Has sent ∧ SK.ni.Has recv)
    (hO : ∀ k a vals sh, X.get (g, k) = some ⟨2260, .tc (.ld a vals sh)⟩ → ∀ x ∈ vals,
      SK.fl.Has x)
    (lane : g % L.block < 128) (get : X.get (g, k) = some e)
    (hr1 : Run kernel Assumptions.all L g {} ((X.tr g).take (k + 1)) (some t0))
    (lo : 574 < e.pc) (hi : e.pc < 2331) :
    ∃ ent y sp, y.c.site.pc = e.pc ∧ (softValEx ent L g).AtD y sp ∧
      EStep kernel Assumptions.all L g sp e (some t0) ∧ NiVals y.v ∧ OTyp y.v := by
  obtain ⟨ent, y, sp, h1, h2, h3, ind⟩ := lane_stop_core5 hp hX get hr1 lo hi
  obtain ⟨⟨-, ni⟩, ot⟩ := ind (fun _ y => (VTyp y.v ∧ NiVals y.v) ∧ OTyp y.v)
    (fun _ => ⟨⟨⟨fun _ => bw_dflt, fun _ => bw_dflt, fun x hx => by simp at hx⟩, ni_init⟩,
      fun x hx => by simp at hx⟩)
    fun k ent old y e he hu pc hn hv => by
      refine ⟨soft_ni_step hp hX hf hS (h5 lane) he hu pc hn hv.1, ?_⟩
      obtain ⟨c', -, rfl⟩ := succ_inv hn
      refine otyp_step hv.2 fun hs a vals sh hk x hx => ?_
      have e1 : e.pc = 2260 := by rw [pc, hs]; rfl
      obtain ⟨pc0, kind⟩ := e
      change pc0 = 2260 at e1
      subst e1
      change kind = _ at hk
      subst hk
      exact hO k a vals sh he x hx
  exact ⟨ent, y, sp, h1, h2, h3, ni, ot⟩

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Export.HalfAB -/

section

/-! # The registers of the bias packs hold halves

A state of a lane at a pack of the bias words (pcs 816 to 847 for the preloads', 1014 to 1045 for
the loop's) comes from the state after the barrier of pc 575, a preload or the arrival of pc 1013;
the types of the table's registers hold there (the preloads return bf16 numbers, `bias_half`) and
the local steps keep them (`ty_reach`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX.V5.Core (afterLoad_ok)
open PTX.V5.Cert (Holds)
open RegisterFacts (holds_mem holds_of_mem)
open PhaseFacts (evAtB inIvs)
open PTX PTX.Proof PTX.Assumption Control Data Lib
open Iface (Half16 Word32)

variable {Q : Params} {L : Launch} {g : Nat}

set_option maxRecDepth 100000

private theorem keysA_ld (j : Nat) (hj : j < 64) : ∀ r ∈ wKeys .a (681 + 2 * j),
    r = 199 ∨ ∃ i, i ≤ j ∧ r = 263 + i := by
  intro r hr
  have h1 : ¬ 2560 ≤ 681 + 2 * j := by omega
  have h2 : (681 + 2 * j - 678) / 2 = j + 1 := by omega
  have h3 : 681 + 2 * j < 848 := by omega
  have h4 : ¬ 1123 ≤ 681 + 2 * j := by omega
  have h5 : 681 + 2 * j - 816 = 0 := by omega
  simp [wKeys, h1, h3, h4, h5, preCnt, h2, pkCnt, preReg] at hr
  rcases hr with rfl | ⟨i, hi, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨i, by omega, rfl⟩

private theorem keysA_pk (pc : Nat) (h1 : 816 ≤ pc) (h2 : pc < 848) (r : Nat) (h3 : 263 ≤ r)
    (h4 : r < 327) : r ∈ wKeys .a pc := by
  have e1 : ¬ 2560 ≤ pc := by omega
  have e2 : min 64 ((pc - 678) / 2) = 64 := by omega
  simp [wKeys, e1, h2, preCnt, e2, preReg]
  right; left
  exact ⟨r - 263, by omega, by omega⟩

private theorem keysB_pk (pc : Nat) (h1 : 1014 ≤ pc) (h2 : pc < 1046) (i : Nat) (h3 : i < 64) :
    nxtReg i ∈ wKeys .b pc := by
  have e1 : ¬ 2560 ≤ pc := by omega
  have e2 : ¬ 1123 ≤ pc := by omega
  simp [wKeys, e1, e2, h2, nwK]
  left
  exact ⟨i, h3, rfl⟩

private theorem keys_edge : wKeys .a 575 = [199] ∧ wKeys .a 576 = [199] ∧
    (∀ pc, 1012 ≤ pc → pc ≤ 1014 → wKeys .b pc = nwK) := by
  refine ⟨by decide +kernel, by decide +kernel, fun pc h1 h2 => ?_⟩
  rcases (by omega : pc = 1012 ∨ pc = 1013 ∨ pc = 1014) with rfl | rfl | rfl <;> decide +kernel

private theorem region_edge : ∀ pc, 575 ≤ pc → pc ≤ 576 → (inIvs (wIvs .a) pc || evAtB kernel pc) =
    true := by
  intro pc h1 h2
  rcases (by omega : pc = 575 ∨ pc = 576) with rfl | rfl <;> decide +kernel

private theorem region_arr : ∀ pc, 1012 ≤ pc → pc ≤ 1014 →
    (inIvs (wIvs .b) pc || evAtB kernel pc) = true := by
  intro pc h1 h2
  rcases (by omega : pc = 1012 ∨ pc = 1013 ∨ pc = 1014) with rfl | rfl | rfl <;> decide +kernel

private theorem keep575 : (match kernel.code[575]? with
    | some ins => !(EventFrame.eventWrites ins.op).contains 199 | none => true) = true := by
  decide +kernel

private theorem keepLd : ∀ j : Fin 64, (match kernel.code[680 + 2 * j.val]? with
    | some ins => (199 :: (List.range j.val).map (263 + ·)).all fun r =>
        !(EventFrame.eventWrites ins.op).contains r
    | none => true) = true := by
  decide +kernel

private theorem keepArr : ∀ q ∈ [1012, 1013], (match kernel.code[q]? with
    | some ins => nwK.all fun r => !(EventFrame.eventWrites ins.op).contains r
    | none => true) = true := by
  decide +kernel

/-- Instruction `pc` is a guarded load of one register `r`. -/
private def ldB (pc r : Nat) : Bool :=
  match kernel.code[pc]? with
  | some ⟨some (_, false), .mem a⟩ =>
    Ref.SoftmaxStrict.loadD a == some r
  | _ => false

private theorem ldB_spec {pc r : Nat} (h : ldB pc r = true) : ∃ p a,
    kernel.code[pc]? = some ⟨some (p, false), .mem a⟩ ∧
      Ref.SoftmaxStrict.loadD a = some r := by
  unfold ldB at h
  split at h
  · rename_i p a hc
    exact ⟨p, a, hc, beq_iff_eq.mp h⟩
  · cases h

private theorem ld64 : ∀ j : Fin 64, ldB (680 + 2 * j.val) (263 + j.val) = true := by
  decide +kernel

private theorem site_575 (s : Site) (h : s.pc = 575) : s = .bar0 := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem site_1013 (s : Site) (h : s.pc = 1012 ∨ s.pc = 1013) :
    s = .bar21 ∨ s = .arrive := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem site_pre (s : Site) (h1 : 680 ≤ s.pc) (h2 : s.pc ≤ 806) (h3 : s.pc % 2 = 0) :
    ∃ j : Fin 64, s = .pre j := by
  cases s with
  | pre j => exact ⟨j, rfl⟩
  | nxt j => simp only [Site.pc] at h2; omega
  | _ => exfalso; revert h1 h2 h3; decide +kernel

/-- **The state after a preload has the types of the table**, or is faulted at the preload. -/
private theorem start_ld {m : Mem0} {X : Execution} {t0 sp : TState} {e : Event} {k j : Nat}
    {ent : Entry} {y : Data.D} (hj : j < 64) (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hk : X.get (g, k) = some e) (hep : e.pc = 680 + 2 * j)
    (hat : (softValEx ent L g).AtD y sp) (hsite : y.c.site = .pre ⟨j, hj⟩) (typ : VTyp y.v)
    (hes : EStep kernel Assumptions.all L g sp e (some t0)) :
    (t0.fault = none ∧ TyGood .a t0) ∨ (t0.fault ≠ none ∧ t0.pc = 680 + 2 * j) := by
  have hspc : sp.pc = 680 + 2 * j := (EventFrame.estep_source_pc hes).symm.trans hep
  obtain ⟨ins, hci, -, hfi⟩ := EventFrame.estep_event_source hes
  obtain ⟨p, a, hc, hld⟩ := ldB_spec (ld64 ⟨j, hj⟩)
  rw [hspc] at hci
  obtain rfl : ins = ⟨some (p, false), .mem a⟩ := Option.some.inj (hci.symm.trans hc)
  obtain ⟨-, -, x, bs, rfl, ht0⟩ := Ref.SoftmaxStrict.fires_loadD hld hfi
  obtain ⟨hsub0, hacc0, hflt⟩ := softVal_plain hat
  have hsub : sp.sub = 0 := hsub0.trans rfl
  have hacc : sp.acc = [] := hacc0.trans rfl
  cases hv : rebuild 3 bs with
  | error f =>
    right
    have : t0 = { sp with fault := some f } := by rw [ht0]; simp [afterLoad, hv]
    subst this
    exact ⟨by simp, hspc⟩
  | ok v =>
    left
    obtain ⟨x', hx'⟩ := bias_half hp hX hf hk (.inl ⟨⟨j, hj⟩, hspc⟩)
    rw [hv] at hx'
    have hvv : v = .float .bf16 x' := Except.ok.inj hx'
    have e0 : t0 = { setReg sp (263 + j) v with pc := sp.pc + 1, sub := 0, acc := [] } := by
      rw [ht0]
      exact V5.Core.afterLoad_ok hsub hacc hv
    have hpc : t0.pc = 681 + 2 * j := by rw [e0]; simp [hspc]; omega
    have h199 : sp.regs 199 = some dflt :=
      (softVal_entryValues hat).zeroHalf
    have hwf : Holds sp.regs (wordF preReg y.v.ld j) := by
      have : Holds sp.regs (wF y) :=
        holds_of_mem fun q w hm => softVal_words hat (q, w) hm
      simpa [wF, hsite, wFS] using this
    refine ⟨by rw [e0]; simpa [setReg] using hflt, ?_, ?_⟩
    · have : inIvs (wIvs .a) (681 + 2 * j) = true := by simp [inIvs, wIvs]; omega
      rw [hpc]
      simp [this]
    · intro r hr
      rw [hpc] at hr
      rcases keysA_ld j hj r hr with rfl | ⟨i, hi, rfl⟩
      · refine ⟨dflt, ?_, tyk_half (by omega) (.inl ⟨0, rfl⟩)⟩
        rw [e0]
        simpa [setReg, show (199 : Nat) ≠ 263 + j by omega] using h199
      · rcases Nat.lt_or_ge i j with hij | hij
        · have hm : (preReg i, y.v.ld i) ∈ wordF preReg y.v.ld j :=
            List.mem_map.mpr ⟨i, List.mem_range.mpr hij, rfl⟩
          have := holds_mem hwf hm
          refine ⟨y.v.ld i, ?_, tyk_half (by omega) (bw_half (typ.ld i))⟩
          rw [e0]
          simp only [setReg]
          rw [Function.update_of_ne (by omega)]
          exact this
        · obtain rfl : i = j := by omega
          refine ⟨v, by rw [e0]; simp [setReg], tyk_half (by omega) ?_⟩
          rw [hvv]
          exact .inr ⟨x', rfl⟩

/-- **The state after the barrier of pc 575 has the types of the table.** -/
private theorem start_bar {t0 sp : TState} {e : Event} {ent : Entry} {y : Data.D}
    (hep : e.pc = 575) (hat : (softValEx ent L g).AtD y sp)
    (hes : EStep kernel Assumptions.all L g sp e (some t0)) : TyGood .a t0 := by
  have hspc : sp.pc = 575 := (EventFrame.estep_source_pc hes).symm.trans hep
  obtain ⟨ins, hci, -, -⟩ := EventFrame.estep_event_source hes
  have hnw : 199 ∉ EventFrame.eventWrites ins.op := by
    have := keep575
    rw [hspc] at hci
    rw [hci] at this
    simpa using this
  have h199 : sp.regs 199 = some dflt := (softVal_entryValues hat).zeroHalf
  have hp := post_pc hes
  rw [hspc] at hp
  have hk : wKeys .a t0.pc = [199] := by
    rcases (by omega : t0.pc = 575 ∨ t0.pc = 576) with h | h <;> rw [h]
    exacts [keys_edge.1, keys_edge.2.1]
  refine ⟨region_edge _ (by omega) (by omega), fun r hr => ?_⟩
  rw [hk] at hr
  obtain rfl := List.mem_singleton.mp hr
  refine ⟨dflt, ?_, tyk_half (by omega) (.inl ⟨0, rfl⟩)⟩
  rw [estep_keeps hes ins hci 199 hnw]
  exact h199

/-- **The state after the barrier of pc 1012 or the arrival of pc 1013 has the types of the
table.** -/
private theorem start_arr {t0 sp : TState} {e : Event} {ent : Entry} {y : Data.D}
    (hep : e.pc = 1012 ∨ e.pc = 1013) (hat : (softValEx ent L g).AtD y sp)
    (hsite : y.c.site = .bar21 ∨ y.c.site = .arrive)
    (typ : VTyp y.v) (hes : EStep kernel Assumptions.all L g sp e (some t0)) : TyGood .b t0 := by
  have hspc : sp.pc = e.pc := (EventFrame.estep_source_pc hes).symm
  obtain ⟨ins, hci, -, -⟩ := EventFrame.estep_event_source hes
  have hnw : ∀ r ∈ nwK, r ∉ EventFrame.eventWrites ins.op := by
    have := keepArr e.pc (by simpa using hep)
    rw [hspc] at hci
    rw [hci] at this
    intro r hr
    simpa using List.all_eq_true.mp this r hr
  have hwf : Holds sp.regs (wordF nxtReg y.v.ld 64) := by
    have : Holds sp.regs (wF y) :=
      holds_of_mem fun q w hm => softVal_words hat (q, w) hm
    rcases hsite with h | h <;> simpa [wF, h, wFS, wN, wP] using this
  have hp := post_pc hes
  have hk : wKeys .b t0.pc = nwK := keys_edge.2.2 _ (by omega) (by omega)
  refine ⟨region_arr _ (by omega) (by omega), fun r hr => ?_⟩
  rw [hk] at hr
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  have hi' := List.mem_range.mp hi
  have := holds_mem hwf (List.mem_map.mpr ⟨i, hi, rfl⟩)
  refine ⟨y.v.ld i, ?_, tyk_half ?_ (bw_half (typ.ld i))⟩
  · rw [estep_keeps hes ins hci _ (hnw _ hr)]
    exact this
  · simp only [nxtReg]
    split_ifs <;> omega

/-- **At a pack of the bias words the table's registers hold typed values.** -/
private theorem ab_typed {m : Mem0} {X : Execution} {t : TState}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (h5 : g % L.block < 128 → ∀ k mode sent b c recv ok,
      X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ → SK.ni.Has sent ∧ SK.ni.Has recv)
    (lane : g % L.block < 128) (hl : Iface.LaneState L X g t)
    (hpc : (816 ≤ t.pc ∧ t.pc < 848) ∨ (1014 ≤ t.pc ∧ t.pc < 1046)) :
    ((816 ≤ t.pc ∧ t.pc < 848) → TyAt .a t) ∧ ((1014 ≤ t.pc ∧ t.pc < 1046) → TyAt .b t) := by
  have hin : inS ceWin t.pc = true := by simp only [inS, ceWin]; simp; omega
  obtain ⟨k, e, t0, hk, hr1, ⟨s, hes⟩, hev, hin0, hrt, -⟩ :=
    lane_set ce_fwd ce_enter ce_zero hl hin
  have hpost := post_pc hes
  have hspc := EventFrame.estep_source_pc hes
  have hcls := ce_events e.pc hev
  simp only [inS, ceWin, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    decide_eq_true_eq] at hin0
  have keep_in : ∀ {S : List (Nat × Nat)}, fwdOk S [] = true → inS S t0.pc = true →
      inS S t.pc = true := fun hw h => (win_keep hw hrt h).1
  by_cases hA : 816 ≤ t.pc ∧ t.pc < 848
  · have hcA : e.pc = 575 ∨ (680 ≤ e.pc ∧ e.pc ≤ 806 ∧ e.pc % 2 = 0) := by
      rcases hcls with h | h | h | h | h
      · exact .inl h
      · exact .inr h
      all_goals
        exfalso
        have h1 : inS hiWin t0.pc = true := by simp only [inS, hiWin]; simp; omega
        have := keep_in hi_fwd h1
        simp only [inS, hiWin] at this; simp at this; omega
    refine ⟨fun _ => ?_, fun h => absurd h.1 (by omega)⟩
    obtain ⟨ent, y, sp, hsite, hat, hes', typ, ni⟩ :=
      lane_stop5 hp hX hf hS h5 lane hk hr1 (by omega) (by omega)
    rcases hcA with h | ⟨h1, h2, h3⟩
    · exact (ty_reach (start_bar h hat hes') hrt).2
    · obtain ⟨j, hj⟩ := site_pre y.c.site (by omega) (by omega) (by omega)
      have hep : e.pc = 680 + 2 * j.val := by rw [← hsite, hj]; rfl
      rcases start_ld j.isLt hp hX hf hk hep hat hj typ hes' with ⟨-, h0⟩ | ⟨hfa, hq⟩
      · exact (ty_reach h0 hrt).2
      · exfalso
        rcases Relation.ReflTransGen.cases_head hrt with rfl | ⟨c, hc, -⟩
        · omega
        · obtain ⟨-, -, hfa', -⟩ := win_cases hc
          exact hfa hfa'
  · have hB : 1014 ≤ t.pc ∧ t.pc < 1046 := hpc.resolve_left hA
    refine ⟨fun h => absurd h hA, fun _ => ?_⟩
    have h13 : e.pc = 1012 ∨ e.pc = 1013 := by
      rcases hcls with h | h | h | h | h
      all_goals try (first | exact .inl h | exact .inr h)
      all_goals exfalso
      · have h1 : inS loWin t0.pc = true := by simp only [inS, loWin]; simp; omega
        have := keep_in lo_fwd h1
        simp only [inS, loWin] at this; simp at this; omega
      · have h1 : inS loWin t0.pc = true := by simp only [inS, loWin]; simp; omega
        have := keep_in lo_fwd h1
        simp only [inS, loWin] at this; simp at this; omega
      · have h1 : inS hi2Win t0.pc = true := by simp only [inS, hi2Win]; simp; omega
        have := keep_in hi2_fwd h1
        simp only [inS, hi2Win] at this; simp at this; omega
    obtain ⟨ent, y, sp, hsite, hat, hes', typ, ni⟩ :=
      lane_stop5 hp hX hf hS h5 lane hk hr1 (by omega) (by omega)
    have hst := site_1013 y.c.site (by rw [hsite]; exact h13)
    exact (ty_reach (start_arr h13 hat hst typ hes') hrt).2

/-- The source registers of the packs, by range: the preloads' words (`a`) or the loop's. -/
private def srcOk (a : Bool) (op : Op) : Bool :=
  match Iface.halfSrcs op with
  | some srcs => srcs.all (fun o => match o with
      | .reg r => if a then decide (263 ≤ r ∧ r < 327) else decide (r = 332 ∨ (334 ≤ r ∧ r < 397))
      | _ => true) && (match op with | .move m => m.kind == .pack | _ => false)
  | none => false

private theorem src_scan : scanCode (fun pc ins =>
    decide (pc < 816 ∨ (848 ≤ pc ∧ pc < 1014) ∨ 1046 ≤ pc) || srcOk (decide (pc < 848)) ins.op)
    kernel.code 0 = true := by
  decide +kernel

private theorem nxt_of {r : Nat} (h : r = 332 ∨ (334 ≤ r ∧ r < 397)) :
    ∃ i, i < 64 ∧ r = nxtReg i := by
  rcases h with rfl | h
  · exact ⟨0, by omega, rfl⟩
  · exact ⟨r - 333, by omega, by simp only [nxtReg]; split_ifs <;> omega⟩

/-- **The registers a pack of the bias words reads hold halves** (pcs 816 to 847 and 1014 to
1045). -/
public theorem half_ab {m : Mem0} {X : Execution} {t : TState}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (h5 : g % L.block < 128 → ∀ k mode sent b c recv ok,
      X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ → SK.ni.Has sent ∧ SK.ni.Has recv)
    (lane : g % L.block < 128) (hl : Iface.LaneState L X g t)
    (hpc : (816 ≤ t.pc ∧ t.pc < 848) ∨ (1014 ≤ t.pc ∧ t.pc < 1046)) {i : Instr}
    (hc : kernel.code[t.pc]? = some i) {srcs : List Opnd} (hs : Iface.halfSrcs i.op = some srcs)
    {r : Nat} (hr : .reg r ∈ srcs) : ∃ v, t.regs r = some v ∧ Iface.halfSrcOk i.op v := by
  have hsc := scanCode_get src_scan hc
  rw [Nat.zero_add] at hsc
  obtain ⟨hA, hB⟩ := ab_typed hp hX hf hS h5 lane hl hpc
  have hs' : srcOk (decide (t.pc < 848)) i.op = true := by
    simpa [show ¬(t.pc < 816 ∨ (848 ≤ t.pc ∧ t.pc < 1014) ∨ 1046 ≤ t.pc) by omega] using hsc
  simp only [srcOk, hs, Bool.and_eq_true, List.all_eq_true] at hs'
  obtain ⟨hall, hpk⟩ := hs'
  have hop : ∀ v, Iface.halfSrcOk i.op v = Half16 v := by
    intro v
    cases hop : i.op with
    | move mv =>
      cases mv with
      | mk kind ty dsts ms =>
        simp only [hop, beq_iff_eq] at hpk
        subst hpk
        rfl
    | _ => simp [hop] at hpk
  have hr' := hall _ hr
  by_cases ha : t.pc < 848
  · have hA' := hA ⟨by omega, ha⟩
    simp only [ha, decide_true, ↓reduceIte, decide_eq_true_eq] at hr'
    obtain ⟨v, hv, hk⟩ := hA' r (keysA_pk _ (by omega) ha r hr'.1 hr'.2)
    refine ⟨v, hv, ?_⟩
    rw [hop]
    simpa [TyK, show ¬(1916 ≤ r ∧ r < 1948) by omega] using hk
  · have hB' := hB ⟨by omega, by omega⟩
    simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hr'
    obtain ⟨n, hn, rfl⟩ := nxt_of hr'
    obtain ⟨v, hv, hk⟩ := hB' _ (keysB_pk _ (by omega) (by omega) n hn)
    refine ⟨v, hv, ?_⟩
    rw [hop]
    have : ¬(1916 ≤ nxtReg n ∧ nxtReg n < 1948) := by simp only [nxtReg]; split_ifs <;> omega
    simpa [TyK, this] using hk

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.HalfC -/

section

/-! # The unpacks of the bias packs read words of two halves

The first window (pcs 1299 to 1838) is entered after the wait of the score load only, and writes
none of the 32 pack registers. At that wait the machine's facts hold the packs of the round's bias
words, which are words of two halves (`packV_word32`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PhaseFacts (no_tau_evAt)
open PTX PTX.Proof PTX.Assumption Control Data Lib
open Iface (Half16 Word32)

variable {Q : Params} {L : Launch} {g : Nat}

set_option maxRecDepth 100000

/-- The first window. -/
private def cWin : List (Nat × Nat) := [(1299, 1838)]
/-- The registers of the packs. -/
private def cRegs : List Nat := (List.range 32).map (1916 + ·)

private theorem cw_fwd : fwdOk cWin cRegs = true := by decide +kernel
private theorem cw_enter : enterOk cWin 0 = true := by decide +kernel
private theorem cw_zero : inS cWin 0 = false := by decide +kernel
private theorem cw_events : ∀ q ∈ entryEvents cWin, q = 1298 ∨ q = 1838 := by decide +kernel
private theorem keepWait : (match kernel.code[1298]? with
    | some ins => cRegs.all fun r => !(EventFrame.eventWrites ins.op).contains r
    | none => true) = true := by
  decide +kernel

private theorem site_1298 (s : Site) (h : s.pc = 1298) : s = .waitLd := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- **The packs hold words of two halves** at every state of the first window. -/
private theorem c_win {m : Mem0} {X : Execution} {t : TState}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (h5 : g % L.block < 128 → ∀ k mode sent b c recv ok,
      X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ → SK.ni.Has sent ∧ SK.ni.Has recv)
    (lane : g % L.block < 128) (hl : Iface.LaneState L X g t) (h1 : 1299 ≤ t.pc)
    (h2 : t.pc ≤ 1429) : ∀ r, 1916 ≤ r → r < 1948 → ∃ v, t.regs r = some v ∧ Word32 v := by
  intro r hr1 hr2
  have hin : inS cWin t.pc = true := by simp only [inS, cWin]; simp; omega
  obtain ⟨k, e, t0, hk, hr1', ⟨s, hes⟩, hev, hin0, hrt, hkeep⟩ :=
    lane_set cw_fwd cw_enter cw_zero hl hin
  have hpost := post_pc hes
  have hspc := EventFrame.estep_source_pc hes
  have h98 : e.pc = 1298 := by
    rcases cw_events e.pc hev with h | h
    · exact h
    · exfalso
      simp only [inS, cWin] at hin0; simp at hin0
      have h38 : t0.pc = 1838 := by omega
      rcases Relation.ReflTransGen.cases_head hrt with h0 | ⟨c, hc, -⟩
      · subst h0; omega
      · exact no_tau_evAt (by rw [h38]; decide +kernel) hc
  obtain ⟨ent, y, sp, hsite, hat, hes', typ, ni⟩ :=
    lane_stop5 hp hX hf hS h5 lane hk hr1' (by omega) (by omega)
  have hy : y.c.site = .waitLd := site_1298 _ (hsite.trans h98)
  obtain ⟨ins, hci, -, -⟩ := EventFrame.estep_event_source hes'
  have hsp : sp.pc = 1298 := by have := EventFrame.estep_source_pc hes'; omega
  have hnw : ∀ r ∈ cRegs, r ∉ EventFrame.eventWrites ins.op := by
    have := keepWait
    rw [hsp] at hci
    rw [hci] at this
    intro r hr
    simpa using List.all_eq_true.mp this r hr
  have hm : r - 1916 < 32 := by omega
  have hrm : r ∈ cRegs := by
    simp only [cRegs, List.mem_map, List.mem_range]
    exact ⟨r - 1916, hm, by omega⟩
  have hmem : (r, packV (y.v.cur (2 * (r - 1916))) (y.v.cur (2 * (r - 1916) + 1))) ∈ wF y := by
    simp only [wF, hy, wFS, wP, ↓reduceIte, List.mem_append, packF, List.mem_map, List.mem_range]
    exact .inl ⟨r - 1916, hm, by simp only [Prod.mk.injEq, and_true]; omega⟩
  have hv := softVal_words hat _ hmem
  refine ⟨packV (y.v.cur (2 * (r - 1916))) (y.v.cur (2 * (r - 1916) + 1)), ?_,
    packV_word32 (typ.cur _) (typ.cur _)⟩
  rw [hkeep r hrm, estep_keeps hes' ins hci r (hnw r hrm)]
  exact hv

/-- A state of the first window after its first position comes from a state of the lane by one
local step. -/
private theorem c_pred {X : Execution} {t : TState} (hl : Iface.LaneState L X g t)
    (h1 : 1300 ≤ t.pc) (h2 : t.pc ≤ 1429) :
    ∃ b, Iface.LaneState L X g b ∧ Tau kernel Assumptions.all L g b t := by
  have hin : inS cWin t.pc = true := by simp only [inS, cWin]; simp; omega
  obtain ⟨k, e, t0, hk, hr1, ⟨s, hes⟩, hev, hin0, hrt, -⟩ := lane_set cw_fwd cw_enter cw_zero hl hin
  have hpost := post_pc hes
  have hspc := EventFrame.estep_source_pc hes
  have h98 : e.pc = 1298 := by
    rcases cw_events e.pc hev with h | h
    · exact h
    · exfalso
      simp only [inS, cWin] at hin0; simp at hin0
      have h38 : t0.pc = 1838 := by omega
      rcases Relation.ReflTransGen.cases_head hrt with h0 | ⟨c, hc, -⟩
      · subst h0; omega
      · exact no_tau_evAt (by rw [h38]; decide +kernel) hc
  rcases Relation.ReflTransGen.cases_tail hrt with h | ⟨b, hb, hbt⟩
  · subst h; omega
  · exact ⟨b, ⟨k + 1, t0, hr1, hb⟩, hbt⟩

/-- The unpack, cvt, cvt triple of a pair of halves. -/
private def tripleOk (m : Nat) : Bool :=
  match kernel.code[1303 + 4 * m]?, kernel.code[1304 + 4 * m]?, kernel.code[1305 + 4 * m]? with
  | some ⟨none, .move ⟨.unpack, .int .b 32, [some lo, some hi], [.reg a]⟩⟩,
    some ⟨none, .cvt c1⟩, some ⟨none, .cvt c2⟩ =>
    lo == 397 + 2 * m && hi == 398 + 2 * m && a == 1947 - m && c1.srcs == [.reg hi] &&
      c2.srcs == [.reg lo] && !(writesRegs (.cvt c1)).contains lo &&
      !(writesRegs (.cvt c1)).contains hi && Iface.halfSrcs (.cvt c1) == some [.reg hi] &&
      Iface.halfSrcs (.cvt c2) == some [.reg lo]
  | _, _, _ => false

private theorem triple_all : (List.range 32).all tripleOk = true := by decide +kernel

private theorem pred_scan : scanCode (fun pc ins =>
    ((Lib.succs pc ins.op) ++ (if ins.guard.isSome then [pc + 1] else [])).all fun q =>
      !(decide (1304 ≤ q ∧ q ≤ 1429) && ((q - 1303) % 4 == 1 || (q - 1303) % 4 == 2)) ||
        (pc + 1 == q)) kernel.code 0 = true := by
  decide +kernel

private theorem pred_pc {b t : TState} (h : Tau kernel Assumptions.all L g b t)
    (hq : 1304 ≤ t.pc ∧ t.pc ≤ 1429) (hm : (t.pc - 1303) % 4 = 1 ∨ (t.pc - 1303) % 4 = 2) :
    b.pc + 1 = t.pc := by
  obtain ⟨ins, hc, -, hk⟩ := win_cases h
  have hsc := scanCode_get pred_scan hc
  rw [Nat.zero_add] at hsc
  rcases hk with ⟨-, hp, -⟩ | ⟨-, hp, -⟩
  · omega
  · have := List.all_eq_true.mp hsc t.pc (by simp [hp])
    simp at this
    omega

private theorem contains_false {l : List Nat} {a : Nat} (h : l.contains a = false) : a ∉ l :=
  fun hm => by
    have := List.contains_iff_mem.mpr hm
    rw [h] at this
    cases this

private theorem triple_spec {m : Nat} (hm : m < 32) : ∃ lo hi a c1 c2,
    kernel.code[1303 + 4 * m]? =
      some ⟨none, .move ⟨.unpack, .int .b 32, [some lo, some hi], [.reg a]⟩⟩ ∧
    kernel.code[1304 + 4 * m]? = some ⟨none, .cvt c1⟩ ∧
    kernel.code[1305 + 4 * m]? = some ⟨none, .cvt c2⟩ ∧ lo = 397 + 2 * m ∧ hi = 398 + 2 * m ∧
    a = 1947 - m ∧ lo ∉ writesRegs (.cvt c1) ∧ hi ∉ writesRegs (.cvt c1) ∧
    Iface.halfSrcs (.cvt c1) = some [.reg hi] ∧ Iface.halfSrcs (.cvt c2) = some [.reg lo] := by
  have h := List.all_eq_true.mp triple_all m (List.mem_range.mpr hm)
  unfold tripleOk at h
  split at h
  · rename_i lo hi a c1 c2 e0 e1 e2
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, -⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
    exact ⟨lo, hi, a, c1, c2, e0, e1, e2, h1, h2, h3,
      contains_false h6,
      contains_false h7, h8, h9⟩
  · cases h

private theorem split_half16 {v : Value} (h : Word32 v) :
    Half16 (splitValue 32 v).1 ∧ Half16 (splitValue 32 v).2 := by
  rcases h with ⟨x, rfl⟩ | ⟨lo, hi, rfl, h1, h2⟩
  · exact ⟨.inl ⟨_, rfl⟩, .inl ⟨_, rfl⟩⟩
  · exact ⟨h1, h2⟩

private theorem bytes_half {v : Value} (h : Half16 v) : v.bytes = 2 := by
  rcases h with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rfl

private theorem split_word {v : Value} (h : Word32 v) :
    v.bytes = 4 ∧ (splitValue 32 v).1.bytes = 2 ∧ (splitValue 32 v).2.bytes = 2 := by
  have hs := split_half16 h
  refine ⟨?_, bytes_half hs.1, bytes_half hs.2⟩
  rcases h with ⟨x, rfl⟩ | ⟨lo, hi, rfl, h1, h2⟩
  · rfl
  · simp [Value.bytes, bytes_half h1, bytes_half h2]

/-- **The local step of an unpack of a word of two halves** gives its two halves. -/
private theorem unpack_tau {b t : TState} {lo hi a : Nat} (hne : lo ≠ hi)
    (hc : kernel.code[b.pc]? = some ⟨none, unpackMove 32 lo hi a⟩)
    (hpc : b.pc < 1913) (hv : ∃ v, b.regs a = some v ∧ Word32 v)
    (h : Tau kernel Assumptions.all L g b t) :
    ∃ v, Word32 v ∧ t.regs lo = some (splitValue 32 v).1 ∧
      t.regs hi = some (splitValue 32 v).2 := by
  obtain ⟨v, hv, hw⟩ := hv
  obtain ⟨hb, h1, h2⟩ := split_word hw
  have hx : execLocalA Assumptions.all L g b (unpackMove 32 lo hi a) =
      .ok (next (setReg (setReg b lo (splitValue 32 v).1) hi (splitValue 32 v).2)) := by
    rw [Ref.Softmax.execLocalA_plain (emu_lt hpc) rfl, execLocal_unpack rfl hv]
    exact ite_eq_left ⟨hb, h1, h2⟩
  obtain rfl := tau_eq_of_execLocal hc rfl hx h
  refine ⟨v, hw, ?_, ?_⟩
  · simp [setReg, next, Function.update_of_ne hne]
  · simp [setReg, next]

private theorem emu_c : ((List.range' 1299 140).all fun pc =>
    !Assumptions.emuSites.contains pc) = true := by
  decide +kernel

private theorem mod3_scan : scanCode (fun pc ins =>
    decide (pc < 1303 ∨ 1429 < pc ∨ (pc - 1303) % 4 ≠ 3) || (Iface.halfSrcs ins.op).isNone)
    kernel.code 0 = true := by
  decide +kernel

/-- **The halves an unpack wrote are halves** (at the first cvt after it). -/
private theorem c_halves {m : Mem0} {X : Execution} {t : TState}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (h5 : g % L.block < 128 → ∀ k mode sent b c recv ok,
      X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ → SK.ni.Has sent ∧ SK.ni.Has recv)
    (lane : g % L.block < 128) (hl : Iface.LaneState L X g t) {n : Nat} (hn : n < 32)
    (hpc : t.pc = 1304 + 4 * n) :
    (∃ v, t.regs (397 + 2 * n) = some v ∧ Half16 v) ∧
      (∃ v, t.regs (398 + 2 * n) = some v ∧ Half16 v) := by
  obtain ⟨b, hb, htb⟩ := c_pred hl (by omega) (by omega)
  have hbpc : b.pc + 1 = t.pc := pred_pc htb ⟨by omega, by omega⟩ (Or.inl (by omega))
  obtain ⟨lo, hi, a, c1, c2, e0, e1, e2, hlo, hhi, ha, -, -, -, -⟩ := triple_spec hn
  have hbc : b.pc = 1303 + 4 * n := by omega
  have hcb : kernel.code[b.pc]? = some ⟨none, unpackMove 32 lo hi a⟩ := by
    rw [hbc]; exact e0
  have hwin := c_win hp hX hf hS h5 lane hb (by omega) (by omega) a (by omega) (by omega)
  obtain ⟨v, hw, hlo', hhi'⟩ := unpack_tau (by omega) hcb (by omega) hwin htb
  obtain ⟨s1, s2⟩ := split_half16 hw
  subst hlo hhi
  exact ⟨⟨_, hlo', s1⟩, ⟨_, hhi', s2⟩⟩

/-- **The registers an unpack of a bias pack and the two widenings after it read hold a word of
two halves, resp. halves** (pcs 1303 to 1429). -/
public theorem half_c {m : Mem0} {X : Execution} {t : TState}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (h5 : g % L.block < 128 → ∀ k mode sent b c recv ok,
      X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ → SK.ni.Has sent ∧ SK.ni.Has recv)
    (lane : g % L.block < 128) (hl : Iface.LaneState L X g t) (h1 : 1303 ≤ t.pc) (h2 : t.pc ≤ 1429)
    {i : Instr} (hc : kernel.code[t.pc]? = some i) {srcs : List Opnd}
    (hs : Iface.halfSrcs i.op = some srcs) {r : Nat} (hr : .reg r ∈ srcs) :
    ∃ v, t.regs r = some v ∧ Iface.halfSrcOk i.op v := by
  obtain ⟨n, d, hnd, hd⟩ : ∃ n d, t.pc = 1303 + 4 * n + d ∧ d < 4 :=
    ⟨(t.pc - 1303) / 4, (t.pc - 1303) % 4, by omega, by omega⟩
  have hn : n < 32 := by omega
  obtain ⟨lo, hi, a, c1, c2, e0, e1, e2, hlo, hhi, ha, hw1, hw2, hs1, hs2⟩ := triple_spec hn
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl
  · rw [show t.pc = 1303 + 4 * n by omega, e0] at hc
    obtain rfl := Option.some.inj hc
    have hsrc : Iface.halfSrcs (.move ⟨.unpack, .int .b 32, [some lo, some hi], [.reg a]⟩) =
        some [.reg a] := by simp [Iface.halfSrcs, DType.width]
    rw [hsrc] at hs
    obtain rfl := Option.some.inj hs
    have hra : r = a := by simpa using hr
    rw [hra]
    exact c_win hp hX hf hS h5 lane hl (by omega) (by omega) a (by omega) (by omega)
  · rw [show t.pc = 1304 + 4 * n by omega, e1] at hc
    obtain rfl := Option.some.inj hc
    rw [hs1] at hs
    obtain rfl := Option.some.inj hs
    have hra : r = hi := by simpa using hr
    rw [hra, hhi]
    exact (c_halves hp hX hf hS h5 lane hl hn (by omega)).2
  · rw [show t.pc = 1305 + 4 * n by omega, e2] at hc
    obtain rfl := Option.some.inj hc
    rw [hs2] at hs
    obtain rfl := Option.some.inj hs
    have hra : r = lo := by simpa using hr
    obtain ⟨b, hb, htb⟩ := c_pred hl (by omega) (by omega)
    have hbpc : b.pc + 1 = t.pc := pred_pc htb ⟨by omega, by omega⟩ (Or.inr (by omega))
    have hbh := c_halves hp hX hf hS h5 lane hb hn (by omega)
    obtain ⟨ins, hci, -, hk⟩ := win_cases htb
    have e1' : kernel.code[b.pc]? = some ⟨none, .cvt c1⟩ := by
      rw [show b.pc = 1304 + 4 * n by omega]; exact e1
    obtain rfl : ins = ⟨none, .cvt c1⟩ := Option.some.inj (hci.symm.trans e1')
    have hem : Assumptions.emuSites.contains b.pc = false := by
      have := List.all_eq_true.mp emu_c b.pc (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
      simpa using this
    rcases hk with ⟨hg, -, -⟩ | ⟨-, -, hk'⟩
    · simp at hg
    · obtain ⟨v, hv, hh⟩ := hbh.1
      refine ⟨v, ?_, hh⟩
      rw [hra, hk' lo hw1 (fun h => by rw [hem] at h; cases h), hlo]
      exact hv
  · exfalso
    have hsc := scanCode_get mod3_scan hc
    rw [Nat.zero_add] at hsc
    simp [hs] at hsc
    omega

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.HalfLate -/

section

/-! # The registers of the bias path hold halves

The three groups of the bias path (the packs of the preloads' and the loop's words, the unpacks
and widenings of the first window) read halves, resp. words of two halves. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.Proof Lib

variable {Q : Params} {L : Launch} {g : Nat}

private theorem halfPc_scan : scanCode (fun pc ins =>
    !(((decide (574 ≤ pc) && decide (pc < 2331)) || (decide (2560 ≤ pc) && decide (pc < 2853))) &&
      !Assumptions.emuSites.contains pc && (Iface.halfSrcs ins.op).isSome) ||
      decide ((816 ≤ pc ∧ pc < 848) ∨ (1014 ≤ pc ∧ pc < 1046) ∨ (1303 ≤ pc ∧ pc ≤ 1429)))
    kernel.code 0 = true := by
  decide +kernel

private theorem halfPc_range (pc : Nat) (h : Iface.halfPc pc = true) :
    (816 ≤ pc ∧ pc < 848) ∨ (1014 ≤ pc ∧ pc < 1046) ∨ (1303 ≤ pc ∧ pc ≤ 1429) := by
  cases hc : kernel.code[pc]? with
  | none => simp [Iface.halfPc, hc] at h
  | some ins =>
    have := scanCode_get halfPc_scan hc
    simp only [Iface.halfPc, hc] at h
    rw [Nat.zero_add] at this
    simp only [h, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
    exact this

/-- **The registers a pack, unpack or widening of the bias path reads hold halves**
(`Iface.LateValues.half`). -/
public theorem half_late {m : Mem0} {X : Execution} {t : TState}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (h5 : g % L.block < 128 → ∀ k mode sent b c recv ok,
      X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ → SK.ni.Has sent ∧ SK.ni.Has recv)
    (lane : g % L.block < 128) (hl : Iface.LaneState L X g t) (hpc : Iface.halfPc t.pc = true) :
    ∀ i, kernel.code[t.pc]? = some i → ∀ srcs, Iface.halfSrcs i.op = some srcs →
      ∀ r, .reg r ∈ srcs → ∃ v, t.regs r = some v ∧ Iface.halfSrcOk i.op v := by
  intro i hc srcs hs r hr
  rcases halfPc_range _ hpc with h | h | h
  · exact half_ab hp hX hf hS h5 lane hl (.inl h) hc hs hr
  · exact half_ab hp hX hf hS h5 lane hl (.inr h) hc hs hr
  · exact half_c hp hX hf hS h5 lane hl h.1 h.2 hc hs hr

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Soft.WinIn -/

section

-- domain: valid-rows
public section

/-! # The inputs of the first window read as the exact scores, biases and scale

With the score words of the value state the loads of the trace returned and the bias words the
loads left, the registers the first window reads are the pairs of those, as `BiasIn` says. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft
open PTX.V5.Step (erealValue_coe)
open PTX.V5.Core (b32)
open PTX PTX.Proof PTX.Assumption Control Data

variable {Q : Params} {L : Launch} {g : Nat} {e : Control.Entry}

theorem BW.bw {v : Value} {b : ℝ} (h : BW v b) : Bw v := by
  rcases h with h | ⟨h, -⟩
  · exact .inl ⟨b, h⟩
  · exact .inr h

theorem BW.read {v : Value} {b : ℝ} (h : BW v b) :
    readEReal .bf16 v = some (.ok (b : EReal)) := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · simp [readEReal, pure, Except.pure]
  · have hz := classify_bits (fmt := .bf16) (n := 0) (x := .zero false) (by decide) (by decide)
    change classify .bf16 (.bits 16 (BitVec.ofNat 64 0)) = .ok (.zero false) at hz
    change readEReal.ofDatum (classify .bf16 (.bits 16 (BitVec.ofNat 64 0))) = _
    rw [hz]; rfl

/-- **The first window's inputs are the exact scores, biases and reciprocal scale.** -/
theorem bias_in_w1 {m : Mem0} (hp : Pre Q L m) {d : Data.D} {S β : Nat → ℝ}
    (hs : ∀ j < 64, d.v.s[j]? = some (.float .f32 (S j)))
    (hc : ∀ j < 64, BW (d.v.cur j) (β j)) :
    BiasIn (w1V e L g d) S β (1 / Q.scale) := by
  have sget : ∀ j < 64, d.v.s.getD j (b32 0) = .float .f32 (S j) := fun j hj => by
    rw [List.getD_eq_getElem?_getD, hs j hj]; rfl
  have cev : ∀ x : ℝ, Ev (.float .f32 x) (x : EReal) := fun x => ⟨(erealValue_coe x).symm,
    EReal.coe_ne_top _⟩
  have pk : ∀ r, 1916 ≤ r → r < 1948 → w1V e L g d r =
      packV (d.v.cur (2 * (r - 1916))) (d.v.cur (2 * (r - 1916) + 1)) := fun r h1 h2 => by
    rw [w1V, lookupD_mem (base_once (canon d) (by simp; omega)) (pack_mem (canon d) h1 h2)]
    rfl
  refine ⟨fun r h1 h2 => ?_, fun r h1 h2 => ?_, fun r h1 h2 => ?_, ?_⟩
  · rw [w1V, lookupD_mem (base_once (canon d) (by simp; omega)) (score_mem (canon d) h1 h2)]
    change PE (joinValue (d.v.s.getD _ _) (d.v.s.getD _ _)) _ _
    rw [sget (2 * (r - 2447)) (by omega), sget (2 * (r - 2447) + 1) (by omega)]
    exact pe_join (cev _) (cev _)
  · have a1 : 2 * (r - 1916) < 64 := by omega
    have a2 : 2 * (r - 1916) + 1 < 64 := by omega
    rw [pk r h1 h2, packV_split (BW.bw (hc _ a1)) (BW.bw (hc _ a2))]
    exact BW.read (hc _ a1)
  · have a1 : 2 * (r - 1916) < 64 := by omega
    have a2 : 2 * (r - 1916) + 1 < 64 := by omega
    rw [pk r h1 h2, packV_split (BW.bw (hc _ a1)) (BW.bw (hc _ a2))]
    exact BW.read (hc _ a2)
  · have hs := scaleVal_float (L := L) hp
    have h0 : Q.scale ≠ 0 := hp.scalePos.ne'
    rw [w1V, lookupD_mem (base_once (canon d) (by simp)) (step_mem (canon d)), derV_1960 hs h0]
    exact pe_join (cev _) (cev _)

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft

end
end

/-! ## Softmax.Soft.EntGlue -/

section

public section

/-! # What the entry of a softmax state says about the launch

At a softmax state of a data lane the entry's split, number of splits and first block with relative
logits are the launch's, the words past the first token are the request's `past`, and the entry's
iteration count is the launch's. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft
open PTX.V5.Core (b32)
open PTX PTX.Proof Loader.Word32

theorem sub_b32 (a b : Nat) (hab : b ≤ a) (ha : a < 2 ^ 32) :
    Prologue.Control.subValue (b32 a) (b32 b) = b32 (a - b) := by
  have w1 : Lib.word (b32 a) = W a := r32_W ha
  have w2 : Lib.word (b32 b) = W b := r32_W (by omega)
  show Value.bits 32 (sub32 (Lib.word (b32 a)) (Lib.word (b32 b))) = _
  rw [w1, w2, sub32_W hab ha]
  rfl

/-- **The entry of a softmax state is the launch's.** -/
theorem ent_glue {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {w : Value}
    {ent : Control.Entry} {d : Control.D} {n}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hg : g < L.threads)
    (hk : k ≤ (X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some (softState w ent d n))) :
    EntSp Q L g ent ∧
      ent.prior = Data.w32 ((Q.past ((L.ctaidOf (g / L.block)).get .z) : Nat) : ℤ) ∧
      ent.limit = Q.numIters ((L.ctaidOf (g / L.block)).get .z)
        ((L.ctaidOf (g / L.block)).get .x) ∧
      ent.qlen = Q.qLen ((L.ctaidOf (g / L.block)).get .z) := by
  have nums := reached_numbers hp hX hg hk hs
  have words := reached_words hp hX hg hk hs
  obtain ⟨-, first, qlen⟩ := nums
  obtain ⟨d1, h1, seq, last⟩ := words
  have first' : d1.first = b32 (Q.qStart ((L.ctaidOf (g / L.block)).get .z)) := by
    rw [h1] at first; exact first
  obtain ⟨hnb, -⟩ := entry_nbias hp hg first' last seq
  obtain ⟨hx, hy, hz⟩ := Lib.coordinate_bounds hp hg
  have lim := reached_limit hp hX hg hk hs
  have mono := hp.cuMono _ hz
  have bound := (Lib.qStart_mono hp (r := (L.ctaidOf (g / L.block)).get .z + 1)
    (r' := Q.b) (by omega) le_rfl).trans hp.cuEnd
  have len := hp.qLenSeq _ hz
  have seqb := hp.seqRange _ hz
  have tok := hp.nTokRange
  refine ⟨⟨by rw [h1]; rfl, by rw [h1]; rfl, by rw [h1]; exact hnb⟩, ?_, lim, qlen⟩
  rw [h1]
  show Prologue.Control.subValue d1.seq (Prologue.Control.subValue d1.last d1.first) = _
  rw [first', last, seq, sub_b32 _ _ mono (by omega)]
  change Prologue.Control.subValue (b32 _) (b32 (Q.qLen _)) = _
  rw [sub_b32 _ _ len (by omega)]
  exact Data.b32_iw (by omega)

/-- **A row of the request loads** for the entry's control. -/
theorem valid_row {Q : Params} {L : Launch} {g : Nat} {ent : Control.Entry}
    (hq : ent.qlen = Q.qLen ((L.ctaidOf (g / L.block)).get .z))
    (hle : Q.qLen ((L.ctaidOf (g / L.block)).get .z) ≤ 10)
    (hv : Lib.QRowValid Q L (g / L.block) (Lib.softRow (g % L.block))) :
    Control.validRow ent (g % L.block) = true := by
  obtain ⟨h1, h2⟩ := hv
  have tk : ∀ r < 64, r * 43 / 256 = r / 6 := by decide
  have h3 : Control.token (g % L.block) = Lib.softRow (g % L.block) / 6 :=
    tk (Control.row (g % L.block)) (by unfold Control.row; omega)
  have h4 : Control.row (g % L.block) < 60 := h1
  simp only [Control.validRow, Control.tokenFits, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨h4, ?_, by omega⟩
  rw [hq, h3]
  exact h2

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft

end
end

/-! ## Softmax.Soft.WinMax -/

section

-- domain: valid-rows
public section

/-! # The first window's maximum is the lane's half maximum

From the score and bias words of the value state, the sent word (register 1520 at the shuffle
of pc 1838) is the exact maximum of the lane's 64 columns over the visible keys. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft
open PTX PTX.Proof Control Data

variable {Q : Params} {L : Launch} {g : Nat} {ent : Control.Entry}

theorem canon_canon (d : Data.D) : canon (canon d) = canon d := by
  simp [canon, m0]

theorem w1V_canon (d : Data.D) : w1V ent L g (canon d) = w1V ent L g d := by
  simp [w1V, canon_canon]

/-- **The first window's pairs are the exact scores**, on the words of the scores, biases and
mask: register `2447 + j` holds columns `2 j` and `2 j + 1` of the lane's half. -/
theorem w1_cols {m : Mem0} (hp : Pre Q L m) {y : Data.D} (E : EntSp Q L g ent)
    (hP : ent.prior = w32 ((Q.past ((L.ctaidOf (g / L.block)).get .z) : Nat) : ℤ))
    (ht : g % L.block < 256) (hn : Q.splits * y.c.i + (L.ctaidOf (g / L.block)).get .x <
      Q.blocks ((L.ctaidOf (g / L.block)).get .z))
    (hseq : Q.seqK ((L.ctaidOf (g / L.block)).get .z) + 511 < 2 ^ 31)
    (hs : ∀ j < 64, y.v.s[j]? = some (.float .f32 (Lib.laneScore Q L g y.c.i j)))
    (hc : ∀ j < 64, BW (y.v.cur j) (Lib.laneBias Q L g y.c.i j)) :
    ∃ W, vFin (w1V ent L g y) = runM.V' W ∧ PairsEv W (fun c => Lib.colX Q
      ((L.ctaidOf (g / L.block)).get .z) ((L.ctaidOf (g / L.block)).get .x)
      (Lib.softRow (g % L.block) / 6) (Lib.laneHead L g) y.c.i
      (64 * (g % L.block / 16 % 2) + c)) ∧
      (∃ q, vFin (w1V ent L g y) 179 = .pred q) ∧ ∃ q, vFin (w1V ent L g y) 180 = .pred q := by
  have bi := bias_in_w1 (e := ent) (g := g) hp hs hc
  obtain ⟨hsp, hsc⟩ : 0 < Q.splits ∧ 0 < Q.scale := ⟨hp.splitsPos, hp.scalePos⟩
  have hb1 := E.split
  have hb2 := E.splits
  have hb3 := E.nbias
  have tk : Control.token (g % L.block) = Lib.softRow (g % L.block) / 6 := by
    have : ∀ r < 64, r * 43 / 256 = r / 6 := by decide
    exact this (Control.row (g % L.block)) (by unfold Control.row; omega)
  have hnb : Q.nBias ((L.ctaidOf (g / L.block)).get .z) =
      (Q.past ((L.ctaidOf (g / L.block)).get .z) - 1023) / 128 := rfl
  have hbl : Q.blocks ((L.ctaidOf (g / L.block)).get .z) * 128 ≤
      Q.seqK ((L.ctaidOf (g / L.block)).get .z) + 127 := by
    unfold Params.blocks; omega
  have hpast : Q.past ((L.ctaidOf (g / L.block)).get .z) ≤
      Q.seqK ((L.ctaidOf (g / L.block)).get .z) := Nat.sub_le _ _
  have n1 : ent.split + y.c.i * ent.splits =
      Q.splits * y.c.i + (L.ctaidOf (g / L.block)).get .x := by
    rw [hb1, hb2]; ring
  have hb : (ent.split + (canon y).c.i * ent.splits) * 128 + 127 < 2 ^ 31 := by
    change (ent.split + y.c.i * ent.splits) * 128 + 127 < 2 ^ 31
    omega
  have p96 := pick96_iff (e := ent) (L := L) (g := g) (d := canon y) rfl
    (by change ((ent.split + y.c.i * ent.splits : Nat) : ℤ) < 2 ^ 31; omega) (by omega)
  have p97 := pick97_iff (e := ent) (L := L) (g := g) (d := canon y) rfl hP hb (by omega)
    (by omega)
  have mi := maskIn_w1 (e := ent) (L := L) (g := g) (d := canon y) rfl hP ht (by omega)
  rw [w1V_canon] at p96 p97 mi
  obtain ⟨W, hvf, hpe⟩ := w1_pairs bi mi
  have heq : ∀ c < 64, w1Score (w1V ent L g y) (Lib.laneScore Q L g y.c.i)
      (Lib.laneBias Q L g y.c.i) (1 / Q.scale) ((g % L.block / 16 % 2 * 64 : Nat) : ℤ)
      (((ent.split + (canon y).c.i * ent.splits) * 128 : Nat) : ℤ)
      ((Q.past ((L.ctaidOf (g / L.block)).get .z) : ℤ) + (token (g % L.block) : Nat)) c =
      Lib.colX Q ((L.ctaidOf (g / L.block)).get .z) ((L.ctaidOf (g / L.block)).get .x)
        (Lib.softRow (g % L.block) / 6) (Lib.laneHead L g) y.c.i
        (64 * (g % L.block / 16 % 2) + c) := by
    intro c hc64
    have ci : (canon y).c.i = y.c.i := rfl
    rw [ci, n1] at p96 p97 mi ⊢
    have key : Lib.laneKey Q L g y.c.i c = 128 * (Q.splits * y.c.i +
        (L.ctaidOf (g / L.block)).get .x) + (64 * (g % L.block / 16 % 2) + c) := by
      unfold Lib.laneKey; omega
    unfold w1Score Lib.colX Lib.keyX
    rw [← key]
    change _ = if _ ≤ _ then ((Lib.laneBias Q L g y.c.i c * (1 / Q.scale) +
      Lib.laneScore Q L g y.c.i c : ℝ) : EReal) else ⊥
    have hc2 : g % L.block / 16 % 2 * 64 + c < 128 := by omega
    by_cases h96 : pick96 (w1V ent L g y) = true
    · have hlt : Q.splits * y.c.i + (L.ctaidOf (g / L.block)).get .x <
          Q.nBias ((L.ctaidOf (g / L.block)).get .z) := by
        have := of_decide_eq_true (p96.symm.trans h96)
        rw [hb3] at this
        omega
      have hz0 := laneBias_zero hlt c hc64
      have vis : Lib.laneKey Q L g y.c.i c ≤ Q.past ((L.ctaidOf (g / L.block)).get .z) +
          Lib.softRow (g % L.block) / 6 := by
        unfold Lib.laneKey; omega
      simp [h96, hz0, vis]
    have h96f : pick96 (w1V ent L g y) = false := by simpa using h96
    have tkn : token (g % L.block) < 11 := by rw [tk]; unfold Lib.softRow; omega
    by_cases h97 : pick97 (w1V ent L g y) = true
    · have hle := of_decide_eq_true (p97.symm.trans h97)
      have hle' : (Q.splits * y.c.i + (L.ctaidOf (g / L.block)).get .x) * 128 + 127 ≤
          Q.past ((L.ctaidOf (g / L.block)).get .z) := by exact_mod_cast hle
      have vis : Lib.laneKey Q L g y.c.i c ≤ Q.past ((L.ctaidOf (g / L.block)).get .z) +
          Lib.softRow (g % L.block) / 6 := by
        unfold Lib.laneKey; omega
      simp [h96f, h97, vis, biased]
    · have h97f : pick97 (w1V ent L g y) = false := by simpa using h97
      have vi := vis_iff (cO := ((g % L.block / 16 % 2 * 64 : Nat) : ℤ))
        (b := (((Q.splits * y.c.i + (L.ctaidOf (g / L.block)).get .x) * 128 : Nat) : ℤ))
        (P := (Q.past ((L.ctaidOf (g / L.block)).get .z) : ℤ) + (token (g % L.block) : Nat))
        (by omega) (by omega) (by push_cast; omega) (by omega) (by push_cast; omega) hc64
      have vk : vis ((g % L.block / 16 % 2 * 64 : Nat) : ℤ)
          (((Q.splits * y.c.i + (L.ctaidOf (g / L.block)).get .x) * 128 : Nat) : ℤ)
          ((Q.past ((L.ctaidOf (g / L.block)).get .z) : ℤ) + (token (g % L.block) : Nat)) c =
          decide (Lib.laneKey Q L g y.c.i c ≤ Q.past ((L.ctaidOf (g / L.block)).get .z) +
            Lib.softRow (g % L.block) / 6) := by
        rw [vi]
        refine decide_eq_decide.mpr ?_
        rw [← tk]
        unfold Lib.laneKey
        push_cast
        omega
      simp only [h96f, h97f, Bool.false_eq_true, ite_false, vk, decide_eq_true_eq]
      by_cases hv : Lib.laneKey Q L g y.c.i c ≤ Q.past ((L.ctaidOf (g / L.block)).get .z) +
          Lib.softRow (g % L.block) / 6
      · simp [hv, biased]
      · simp [hv]

  have hq := fin_q (V := w1V ent L g y)
    (by rw [← w1V_canon, (w1V_12 (e := ent) (L := L) (g := g) (d := canon y) rfl).1]
        exact (derV_12 ht).1)
    (by rw [← w1V_canon, (w1V_12 (e := ent) (L := L) (g := g) (d := canon y) rfl).2]
        exact (derV_12 ht).2)
    (by obtain ⟨m1, -⟩ := mi; exact ⟨32, _, m1⟩)
    (by obtain ⟨-, m2, -⟩ := mi; exact ⟨32, _, m2⟩)
    (by
      have n484 : (484 : Nat) ∉ runA.outs := by decide +kernel
      have n484' : (484 : Nat) ∉ runP.outs := by decide +kernel
      rw [vA, V'_notin runA runA_ok _ n484, vP, V'_notin runP runP_ok _ n484',
        ← w1V_canon]
      exact w1V_484 (e := ent) (L := L) (g := g) (d := canon y) rfl)
  refine ⟨W, hvf, fun r h1 h2 => ?_, hq⟩
  obtain ⟨a, b, e, ha, hb⟩ := hpe r h1 h2
  exact ⟨a, b, e, by rwa [heq _ (by omega)] at ha, by rwa [heq _ (by omega)] at hb⟩

/-- **The first window's maximum is exact.** -/
theorem w1_half {m : Mem0} (hp : Pre Q L m) {y : Data.D} (E : EntSp Q L g ent)
    (hP : ent.prior = w32 ((Q.past ((L.ctaidOf (g / L.block)).get .z) : Nat) : ℤ))
    (ht : g % L.block < 256) (hn : Q.splits * y.c.i + (L.ctaidOf (g / L.block)).get .x <
      Q.blocks ((L.ctaidOf (g / L.block)).get .z))
    (hseq : Q.seqK ((L.ctaidOf (g / L.block)).get .z) + 511 < 2 ^ 31)
    (hs : ∀ j < 64, y.v.s[j]? = some (.float .f32 (Lib.laneScore Q L g y.c.i j)))
    (hc : ∀ j < 64, BW (y.v.cur j) (Lib.laneBias Q L g y.c.i j)) :
    Ev (vFin (w1V ent L g y) 1520) (Lib.halfMax Q ((L.ctaidOf (g / L.block)).get .z)
      ((L.ctaidOf (g / L.block)).get .x) (Lib.softRow (g % L.block) / 6) (Lib.laneHead L g)
      y.c.i (g % L.block / 16 % 2)) := by
  obtain ⟨W, hvf, hpe, -⟩ := w1_cols hp E hP ht hn hseq hs hc
  have mx := m_exact hpe
  rw [← congrFun hvf 1520] at mx
  exact mx

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft

end
end

/-! ## Softmax.Data.XSnap -/

section

public section

/-! # The exponent window's and the pack's facts from their native snapshots

The native value machine records, at the sites of the round, the shuffle of pc 1838 the window ran
from (`XRound`), at the barrier of pc 999 the state of the round the pack ran from (`XBar`), and at
the store of pc 1009 the barrier's state. The window's inputs at the shuffle are the canonical
values (`shfl5_at5`: the first window's result `w1_snapK`, the derived constants, the data facts),
the certified exponent window gives the exponentials (`xwin_facts`),
the tables of the update and the pack give the pack's words (`xbar_facts`, `xtm_facts`):
`x_facts` is the legacy `xF` at a native value state that stops cleanly. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Cert (At Holds)
open RegisterFacts (factsFrom holds_append holds_mem holds_of_pointwise mem_factsFrom)
open PhaseFacts (TabAt evAtB inIvs pcsOf phi tabScan)
open PTX PTX.Proof PTX.EventFrame Control

set_option maxRecDepth 100000
noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

theorem xKeys5_eq : xKeys5 = xKeys := by decide +kernel

theorem xV_key {d d' : D} (h : xKey d = xKey d') : xV e L g d = xV e L g d' := by
  simp only [xKey, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact xV_congr h1 h2 h3 h4 h5 h6

/-- A state that performs the event of the instruction at an event pc stops cleanly. -/
private theorem stop_at {pc : Nat} {t u : TState} {ev : Event} {ins : Instr}
    (he : Ref.SoftmaxVals.evAt pc = true) (hpc : t.pc = pc) (hft : t.fault = none)
    (hc : kernel.code[pc]? = some ins)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) ev (some u)) : RunStop L g t :=
  Ref.SoftmaxVals.fired_stop he hpc hft hc hf

theorem at0_pc {d : D} {t : TState} (h : SoftValAt0 e L g d t) :
    t.pc = Ref.Softmax.Site.pc d.c.site ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none := by
  obtain ⟨-, -, -, ⟨⟨hpc, hs, ha, hft, -⟩, -⟩, -⟩ := h
  exact ⟨hpc, hs, ha, hft⟩

/-- **The window's inputs at the shuffle of pc 1838**, from the native facts and snapshots. -/
theorem shfl5_regs {d : D} {s : TState} (h5 : d.c.site = .shfl5) (hat : SoftValAt0 e L g d s)
    (hw : W1At e L g d s) (hst : RunStop L g s) :
    s.regs 1914 = some d.v.m ∧ s.regs 498 = some (scaleW L) ∧
      Holds s.regs (factsFrom kHx (vHs e L g d)) := by
  have hK := w1_snapK h5 hw hst.1 hst.2
  obtain ⟨-, -, -, ⟨-, hD⟩, -, -, -, hDer, -⟩ := hat
  have h498 : s.regs 498 = some (scaleW L) := hD (498, scaleW L) (by simp [Ref.SoftmaxVals.dF,
    Ref.SoftmaxVals.dFS, h5, inRound])
  have h1914 : s.regs 1914 = some d.v.m := hD (1914, d.v.m) (by simp [Ref.SoftmaxVals.dF,
    Ref.SoftmaxVals.dFS, h5, inRound])
  have hDS : Holds s.regs (factsFrom keysC (derV e L g)) := by
    refine loopSnap_holds ?_
    simpa [Ref.SoftmaxVals.DerAt, h5] using hDer
  refine ⟨h1914, h498, holds_of_pointwise fun r hr' => ?_⟩
  rcases kHx_cls r hr' with rfl | hk
  · have := holds_mem hDS (mem_factsFrom (val := derV e L g) (show 499 ∈ keysC by decide))
    simpa [vHs] using this
  · have hn : r ≠ 499 := by rintro rfl; exact absurd hk (by decide +kernel)
    simpa [vHs, hn] using hK r hk

/-- **The state after the shuffle of pc 1838**: the window's start facts, from the native facts
and snapshots of the shuffle's state. -/
theorem shfl5_at5 {d : D} (h5 : d.c.site = .shfl5) {s u : TState} {ev : Event} {ins : Instr}
    (hat : SoftValAt0 e L g d s) (hw : W1At e L g d s) (hc' : kernel.code[1838]? = some ins)
    (hf : Fires 1838 (eventTmpl Assumptions.all L g s ins.op) ev (some u)) :
    ∃ mode sent bv cv recv ok, ev = ⟨1838, .shfl mode sent bv cv recv ok⟩ ∧
      At u 1839 ([(1520, sent), (1521, recv), (1914, d.v.m), (498, scaleW L)] ++
        factsFrom kHx (vHs e L g d)) := by
  obtain ⟨hpc, hsub, hacc, hft⟩ := at0_pc hat
  have hpc' : s.pc = 1838 := by rw [hpc, h5]; rfl
  have hst := stop_at (by decide +kernel) hpc' hft hc' hf
  obtain ⟨h1914, h498, hH⟩ := shfl5_regs h5 hat hw hst
  rw [(show kernel.code[1838]? = _ from (code_at% 1838))] at hc'
  obtain rfl := Option.some.inj hc'
  obtain ⟨sent, bv, cv, recv, ok, hr, rfl, rfl⟩ := fires_shfl_register hf
  refine ⟨_, sent, bv, cv, recv, ok, rfl, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [PTX.next, setReg, hpc']
  · simp [PTX.next, setReg, hsub]
  · simp [PTX.next, setReg, hacc]
  · simp [PTX.next, setReg, hft]
  · refine (holds_append _ _ _).mpr ⟨?_, ?_⟩
    · simp [PTX.next, setReg, Holds, Function.update_of_ne, h1914, h498, hr]
    · refine holds_of_pointwise fun r hr' => ?_
      have hne : r ≠ 1521 := by
        rintro rfl
        exact kHx_not 1521 (by simp) hr'
      have := holds_mem hH (mem_factsFrom (val := vHs e L g d) hr')
      simpa [PTX.next, setReg, Function.update_of_ne hne] using this

/-- **The exponentials at the window's snapshot**. -/
theorem xwin_facts {d1 : D} {t1 : TState} (hW : XWin e L g d1 t1) (hst : RunStop L g t1)
    (hE : ExpIn (xV e L g d1)) : Holds t1.regs (factsFrom xKeys (xE e L g d1)) := by
  obtain ⟨d0, s, ev, u, ins, h5, hat, hw, hc, hf, hn, hr⟩ := hW
  obtain ⟨mode, sent, bv, cv, recv, ok, rfl, hAt⟩ := shfl5_at5 h5 hat hw hc hf
  obtain ⟨-, -, -, hV⟩ := xV_shfl5 h5 hn
  exact exponent_stop d0.v.m sent recv (vHs e L g d0) hE hV hAt hr hst.1 hst.2

/-- **The exponentials at a state of the round**. -/
theorem xround_facts {d : D} {t : TState} (hX : XRound e L g d t) (hst : RunStop L g t)
    (hE : ExpIn (xV e L g d)) : Holds t.regs (factsFrom xKeys (xE e L g d)) := by
  obtain ⟨d1, t1, hW, hk, hfr, hs⟩ := hX
  have hV := xV_key (e := e) (L := L) (g := g) hk
  have hst1 : RunStop L g t1 := by
    rcases hs with ⟨-, rfl⟩ | h
    · exact hst
    · exact h
  have H := xwin_facts hW hst1 (hV ▸ hE)
  have hxe : xE e L g d = xE e L g d1 := by simp only [xE, hV]
  rw [hxe]
  refine holds_of_pointwise fun r hr => ?_
  rw [hfr r (xKeys5_eq ▸ hr)]
  exact holds_mem H (mem_factsFrom hr)

/-- **The pack's words at the barrier** from the exponentials at the state after a round's event:
the table of the update and the pack (`xt_jump`), with the stop unique. -/
theorem x_cross5 {V : Nat → Value} {u t : TState} {ivs : List (Nat × Nat)}
    (hscan : tabScan kernel ivs xtKeys xtPost xtSpec = true)
    (hemu : ((pcsOf ivs).all fun pc => !Assumptions.emuSites.contains pc) = true)
    (hu : (inIvs ivs u.pc || evAtB kernel u.pc) = true) (hsub : u.sub = 0) (hacc : u.acc = [])
    (hk : Holds u.regs (factsFrom xKeys V)) (hp : u.pc ≠ 999)
    (hrun : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t) (hpc : t.pc = 999)
    (hst : RunStop L g t) : Holds t.regs (factsFrom kB20 (vP1 V)) := by
  have hT : TabAt xtKeys xtPost V (vP1 V) u :=
    ⟨hsub, hacc, by simpa [phi, xtKeys, xtPost, hp] using hk⟩
  rcases goal_tabJ (q := 999) (F := factsFrom kB20 (vP1 V)) hscan (hseg_ivs hemu)
    (xt_jump (L := L) (g := g) (ivs := ivs) V) ⟨hu, hT⟩
    (.inl fun t'' hr hs => by rw [V5.Core.stop_unique hr hrun hs hst.1]; exact hpc)
    (fun R h => by simpa [phi, xtKeys, xtPost] using h) with h | hd
  · exact h t hrun hst.1
  · obtain ⟨f, hf'⟩ := V5.Core.Machine.Dead.all hd hrun hst.1
    exact (hst.2 f hf').elim

theorem keep_x {t u : TState} (hk : ∀ r ∈ xKeys, u.regs r = t.regs r) {V : Nat → Value}
    (h : Holds t.regs (factsFrom xKeys V)) : Holds u.regs (factsFrom xKeys V) :=
  holds_of_pointwise fun r hr => (hk r hr).trans (holds_mem h (mem_factsFrom hr))

/-- **The pack's words at the barrier of pc 999** from the native snapshot. -/
theorem xbar_facts {d : D} {t : TState} (hs : d.c.site = .bar20) (hB : XBar e L g d t)
    (hpc : t.pc = 999) (hst : RunStop L g t) (hE : ExpIn (xV e L g d)) :
    Holds t.regs (factsFrom kB20 (vP1 (xE e L g d))) := by
  obtain ⟨dr, tr, ev, u, ins, hr, hat, hX, hc, hf, hn, hrun⟩ := hB
  obtain ⟨c', hnc, hd⟩ := succ_inv hn
  have hz : c'.site = .bar20 := by rw [← hs, hd]
  have hm := next_mem (e := e) (L := L) (g := g) hnc
  rw [hz] at hm
  have h3 : dr.c.site = .shfl6 ∨ dr.c.site = .shfl12 ∨ dr.c.site = .waitStO := by
    revert hm hr
    cases dr.c.site <;> simp [succs, inRound]
  have hx : xV e L g d = xV e L g dr := by rw [hd]; exact xV_cross h3 hnc (.inl hz)
  have hxe : xE e L g d = xE e L g dr := by simp only [xE, hx]
  rw [hxe]
  obtain ⟨hpcr, hsubr, haccr, hftr⟩ := at0_pc hat
  have hstr : RunStop L g tr := by
    rcases h3 with h | h | h <;> rw [h] at hc hf hpcr <;>
      exact stop_at (by decide +kernel) hpcr hftr hc hf
  have HX := xround_facts hX hstr (hx ▸ hE)
  rcases h3 with h | h | h <;> rw [h] at hc hf hpcr
  · obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2234))
    obtain ⟨hup, hus, hua, hk⟩ := shfl_keep hf fun r h => (xKeys_ne r h).1
    refine x_cross5 (ivs := [(949, 3), (2235, 4)]) xt_scan1 (by decide +kernel)
      (by rw [hup, hpcr]; decide +kernel) (hus.trans hsubr) (hua.trans haccr) (keep_x hk HX)
      (by rw [hup, hpcr]; decide) hrun hpc hst
  · obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2255))
    obtain ⟨hup, hus, hua, hk⟩ := shfl_keep hf fun r h => (xKeys_ne r h).2
    refine x_cross5 (ivs := [(949, 3), (2256, 4)]) xt_scan2 (by decide +kernel)
      (by rw [hup, hpcr]; decide +kernel) (hus.trans hsubr) (hua.trans haccr) (keep_x hk HX)
      (by rw [hup, hpcr]; decide) hrun hpc hst
  · obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2329))
    obtain rfl := (V5.Domain.fires_tcWaitSt hf).1
    refine x_cross5 (u := PTX.next tr) (ivs := [(949, 3), (2330, 3)]) xt_scan3
      (by decide +kernel) (by simp only [PTX.next, hpcr]; decide +kernel) hsubr haccr HX
      (by simp only [PTX.next, hpcr]; decide) hrun hpc hst

/-- **The 32 words at the store of pc 1009** from the native snapshot. -/
theorem xtm_facts {d : D} {t : TState} (hs : d.c.site = .tmemSt) (hT : XAt e L g d t)
    (hpc : t.pc = 1009) (hst : RunStop L g t) (hE : ExpIn (xV e L g d)) :
    Holds t.regs (factsFrom kTm (vP2 (vP1 (xE e L g d)))) := by
  obtain ⟨d2, t2, ev, u, ins, h20, hat, hB, hc, hf, hn, hrun⟩ := hT.2.2.1 hs
  obtain ⟨c', hnc, hd⟩ := succ_inv hn
  have hz : c'.site = .tmemSt := by rw [← hs, hd]
  have hx : xV e L g d = xV e L g d2 := by rw [hd]; exact xV_bar20 h20 hnc hz
  have hxe : xE e L g d = xE e L g d2 := by simp only [xE, hx]
  rw [hxe]
  obtain ⟨hpc2, hsub2, hacc2, hft2⟩ := at0_pc hat
  have hpc2' : t2.pc = 999 := by rw [hpc2, h20]; rfl
  have hst2 := stop_at (by decide +kernel) hpc2' hft2 hc hf
  have HB := xbar_facts h20 hB hpc2' hst2 (hx ▸ hE)
  obtain rfl := Option.some.inj (hc.symm.trans (code_at% 999))
  obtain rfl := Option.some.inj hf.2
  have hpcu : (PTX.next t2).pc = 1000 := by simp only [PTX.next, hpc2']
  have e1 : phi ytKeys ytPost (vP1 (xE e L g d2)) (vP2 (vP1 (xE e L g d2))) 1000 =
      factsFrom kB20 (vP1 (xE e L g d2)) := by simp [phi, ytKeys, ytPost]
  rcases goal_tabJ (u := PTX.next t2) (ivs := [(1000, 1), (1008, 2)]) (q := 1009)
    (F := factsFrom kTm (vP2 (vP1 (xE e L g d2)))) yt_scan (hseg_ivs (by decide +kernel))
    (yt_jump (L := L) (g := g) (by decide +kernel) _)
    ⟨by rw [hpcu]; decide +kernel, hsub2, hacc2, by rw [hpcu, e1]; exact HB⟩
    (.inl fun t'' hr hs => by rw [V5.Core.stop_unique hr hrun hs hst.1]; exact hpc)
    (fun R h => by simpa [phi, ytKeys, ytPost] using h) with h | hd
  · exact h t hrun hst.1
  · obtain ⟨f, hf'⟩ := V5.Core.Machine.Dead.all hd hrun hst.1
    exact (hst.2 f hf').elim

/-- **The exponent window's and the pack's facts** (`xF`) at a native value state that stops
cleanly. -/
public theorem x_facts {y : D} {t : TState} (h : (softValEx e L g).AtD y t)
    (hst : RunStop L g t) : Holds t.regs (xF e L g y) := by
  by_cases hE : ExpIn (xV e L g y)
  swap
  · rw [xF_no hE]
    trivial
  have hx := softVal_x h
  obtain ⟨hpc, -, -, -⟩ := at0_pc (softVal_at0 h)
  by_cases hr : inRound y.c.site = true
  · rw [xF_round hr hE]
    exact xround_facts (hx.1 hr) hst hE
  by_cases h20 : y.c.site = .bar20
  · rw [xF_bar20 h20 hE]
    exact xbar_facts h20 (hx.2.1 h20) (by rw [hpc, h20]; rfl) hst hE
  by_cases htm : y.c.site = .tmemSt
  · rw [xF_tmemSt htm hE]
    exact xtm_facts htm hx (by rw [hpc, htm]; rfl) hst hE
  have : xF e L g y = [] := by simp [xF, xF0, hr, h20, htm, hE]
  rw [this]
  trivial

/-- A state whose event leads to a state stops cleanly. -/
public theorem estep_stop {t u : TState} {ev : Event}
    (h : EStep kernel Assumptions.all L g t ev (some u)) : RunStop L g t := by
  obtain ⟨m, hout, hf⟩ := h
  refine ⟨⟨_, hout⟩, fun f hf' => ?_⟩
  rw [hout] at hf'
  obtain rfl := Out.ev.inj hf'
  simp [Fires] at hf

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Soft.SentState -/

section

/-! # The state of a lane at its shuffle of pc 1838

The word a lane sends at pc 1838 is register 1520 of its value state at the site of the shuffle,
which is the first window's result on the registers of the state. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.Proof Control
open PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

variable {Q : Params} {L : Launch} {g : Nat}

/-- **The word a lane sends at pc 1838** is the first window's result on its value state's
registers; the state is a softmax state at the site of the shuffle. -/
public theorem sent_state {m : Mem0} {X : Execution} {k : Nat} {mode : ShflMode} {b c : Nat}
    {recv : Value} {ok : Bool} {sent : Value} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (_hf : Follow Q L X)
    (get : X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩) :
    ∃ (w : Value) (ent : Control.Entry) (d : Control.D) (y : Data.D) (n : Cls → Nat),
      V5.Frame.stateAt (thread Q L) X g k = some (some (softState w ent d n)) ∧
      Control.Inv ent (g % L.block) d ∧
      V5.Frame.stateAt (lateThread Q L) X g k =
        some (some (.inr ⟨.inl (.prologue w), .inr ⟨ent, .inl y⟩⟩, n)) ∧
      y.c = d ∧ y.c.site = .shfl5 ∧ sent = vFin (w1V ent L g y) 1520 := by
  have clean : ∀ f, (Event.mk 1838 (.shfl mode sent b c recv ok)).kind ≠ .ub f := fun _ => nofun
  obtain ⟨w, ent, d, n, hsc, hinv, atpc⟩ := at_site_inv hp hX get clean
    (by show 574 < 1838; omega) (by show 1838 < 2331; omega)
  obtain ⟨y, hy, hs⟩ := lateSoft_of_control hsc
  have site : y.c.site = .shfl5 := by
    have h7 : y.c.site.pc = 1838 := by
      have := atpc
      rw [← hy] at this
      exact this.symm
    revert h7
    cases y.c.site <;> repeat' first | decide +kernel | (rename_i i; revert i)
  refine ⟨w, ent, d, y, n, hsc, hinv, hs, hy, site, ?_⟩
  obtain ⟨t, ins, o, ht, -, hc, fire⟩ :=
    Frame5.fired_siteU (fun g h => lateThread_sound hp h) hX get hs (fun f h => by cases h)
  change (softValEx ent L g).AtD y t at ht
  change kernel.code[Ref.Softmax.Site.pc y.c.site]? = some ins at hc
  change Fires (Ref.Softmax.Site.pc y.c.site) (eventTmpl Assumptions.all L g t ins.op) _ o at fire
  have h7 : Ref.Softmax.Site.pc y.c.site = 1838 := by rw [site]; rfl
  rw [h7] at hc fire
  have hins := Option.some.inj (hc.symm.trans (code_at% 1838))
  obtain ⟨hpc, -, -, hft⟩ : t.pc = 1838 ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none := by
    obtain ⟨⟨-, -, -, ⟨⟨hpc, hsub, hacc, hft, -⟩, -⟩, -⟩, -⟩ := ht
    exact ⟨hpc.trans (by rw [show Ref.Softmax.Site.pc y.c.site = 1838 by rw [site]; rfl]),
      hsub, hacc, hft⟩
  have hc' : kernel.code[t.pc]? = some ins := by rw [hpc]; exact hc
  have hout : out kernel Assumptions.all L g t = .ev (eventTmpl Assumptions.all L g t ins.op) := by
    subst hins
    simp [out, hft, hc', guardHolds, pure, Except.pure, Op.isLocal]
  have reg : t.regs 1520 = some (vFin (w1V ent L g y) 1520) := by
    refine w1_snap site (softVal_w1 ht) ⟨_, hout⟩ fun f hf' => ?_
    rw [hout] at hf'
    rw [Out.ev.inj hf'] at fire
    simp [Fires] at fire
  subst hins
  obtain ⟨same, -, -, -⟩ := Lib.shfl_operand (n := 16) (m := (16 : Nat)) (bv := 16) rfl rfl fire rfl
  exact Option.some.inj (same.symm.trans reg)

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Soft.MxInv -/

section

-- domain: valid-rows
public section

/-! # The carried maximum and the round's new maximum are exact

Along the trace the value state's running maximum (register 1914), the maximum before the round's
update and the round's new maximum (register 1522) read as the fold's: the state after the rounds
before, and the maximum of that state's and the block's. The words the shuffles of pc 1838 send and
bring are the halves' maxima (trace-level hypothesis `hW`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft
open PTX.V5.Core (b32)
open PTX PTX.Proof Control Data

variable {Q : Params} {L : Launch} {g : Nat} {ent : Control.Entry}

@[expose] def afterW : Site → Bool
  | .setMaxReg | .bar0 | .pre _ | .nxt _ | .waitS | .shfl4 | .ldS | .waitLd | .shfl5
  | .epilogue => false
  | _ => true

@[expose] def updS : Site → Bool
  | .bar20 | .tmemSt | .tmemWait | .bar21 | .arrive => true
  | _ => false

theorem loop_flags (e : Control.Entry) (t i : Nat) :
    afterW (loopSite e t i) = false ∧ updS (loopSite e t i) = false := by
  unfold loopSite
  split <;> first | exact ⟨rfl, rfl⟩ | (split <;> exact ⟨rfl, rfl⟩)

/-- The control step either keeps the round's phase or is one of the two word-setting steps. -/
theorem next_mx {d dn : Control.D} {ev : Event}
    (step : Control.next ent L g d ev = some (some dn)) :
    (d.site = .shfl5 ∧ dn.site = .shfl6 ∧ dn.i = d.i) ∨
    ((d.site = .shfl6 ∨ d.site = .shfl12 ∨ d.site = .waitStO) ∧ dn.site = .bar20 ∧
      dn.i = d.i) ∨
    (d.site ≠ .shfl5 ∧ ¬((d.site = .shfl6 ∨ d.site = .shfl12 ∨ d.site = .waitStO) ∧
      dn.site = .bar20) ∧
      ((dn.i = d.i ∧ updS dn.site = updS d.site ∧ (afterW dn.site = true → afterW d.site = true)) ∨
      (updS d.site = true ∧ dn.i = d.i + 1 ∧ updS dn.site = false ∧
        afterW dn.site = false))) := by
  obtain ⟨s, i, v⟩ := d
  cases s <;> simp only [Control.next, advance] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals (try simp only [loop_flags])
  all_goals simp [afterW, updS]

theorem rec_keep_mm {d : Data.D} {e : Event} {s : Site} (h5 : d.c.site ≠ .shfl5)
    (h6 : ¬((d.c.site = .shfl6 ∨ d.c.site = .shfl12 ∨ d.c.site = .waitStO) ∧ s = .bar20))
    (h4 : ¬((d.c.site = .bar0 ∨ ∃ j, d.c.site = .pre j) ∧ loopB s)) :
    (record L d e s).m = d.v.m ∧ (record L d e s).mp = d.v.mp ∧ (record L d e s).mx = d.v.mx := by
  obtain ⟨⟨s0, i, hh⟩, v⟩ := d
  unfold record
  dsimp only at *
  split <;> (try split) <;> simp_all [loopB]

theorem rec_5 {d : Data.D} {e : Event} {s : Site} {mode sent b c recv ok}
    (h : d.c.site = .shfl5) (hk : e.kind = .shfl mode sent b c recv ok) :
    (record L d e s).m = d.v.m ∧ (record L d e s).mp = d.v.mp ∧
      (record L d e s).mx = Lib.mxWord d.v.m sent recv := by
  obtain ⟨⟨s0, i, hh⟩, v⟩ := d
  unfold record
  dsimp only at *
  subst h
  simp [hk]

theorem rec_6 {d : Data.D} {e : Event} {s : Site}
    (h : d.c.site = .shfl6 ∨ d.c.site = .shfl12 ∨ d.c.site = .waitStO) (hs : s = .bar20) :
    (record L d e s).m = Lib.mNext (scaleW L) d.v.m d.v.mx ∧ (record L d e s).mp = d.v.m ∧
      (record L d e s).mx = d.v.mx := by
  obtain ⟨⟨s0, i, hh⟩, v⟩ := d
  unfold record
  dsimp only at *
  subst hs
  rcases h with h | h | h <;> subst h <;> simp

theorem rec_4 {d : Data.D} {e : Event} {s : Site}
    (h : d.c.site = .bar0 ∨ ∃ j, d.c.site = .pre j) (hl : loopB s)
    (hk : ∀ j, d.c.site = .pre j → ∃ a bs, e.kind = .rd a bs) :
    (record L d e s).m = b32 4286578688 ∧ (record L d e s).mp = d.v.mp ∧
      (record L d e s).mx = d.v.mx := by
  obtain ⟨⟨s0, i, hh⟩, v⟩ := d
  unfold record
  dsimp only at *
  rcases h with h | ⟨j, h⟩
  · subst h; simp [hl, PTX.V5.Core.b32, V5.Core.b32]
  · subst h
    obtain ⟨a, bs, hk⟩ := hk j rfl
    simp [hk, hl, PTX.V5.Core.b32, V5.Core.b32]

/-- **The maxima of a state**: the carried maximum, the one before the round's update and the
round's new maximum. -/
structure MEx (Q : Params) (L : Launch) (g : Nat) (y : Data.D) : Prop where
  m : Ev y.v.m (Lib.laneSt Q L g (y.c.i + (updS y.c.site).toNat)).m
  mp : updS y.c.site = true → Ev y.v.mp (Lib.laneSt Q L g y.c.i).m
  mx : afterW y.c.site = true → Ev y.v.mx
    (max (Lib.laneSt Q L g y.c.i).m (Lib.SoftFold.blockMax (Lib.laneBlk Q L g y.c.i)))

/-- **The step keeps the maxima exact.** -/
theorem mex_step {m : Mem0} {X : Execution} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (hW : ∀ k mode sent b c recv ok, X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ →
      ∃ aE bE, Ev sent aE ∧ Ev recv bE ∧ max aE bE =
        Lib.SoftFold.blockMax (Lib.laneBlk Q L g (V5.pollRound 1257 ((X.tr g).take k) - 1)))
    {k : Nat} {old y : Data.D} {e : Event} (he : X.get (g, k) = some e)
    (hu : ∀ f, e.kind ≠ .ub f) (fd : Fired ent L g old e)
    (pc : e.pc = old.c.site.pc) (hn : succ ent L g old e = some (some y))
    (led : Led X g k old) (inv : Control.Inv ent (g % L.block) old.c) (J : MEx Q L g old) :
    MEx Q L g y := by
  have hc := scaleW_ev hp
  have hpos : 0 < Q.scale * log2eF32 := mul_pos hp.scalePos (by unfold log2eF32; norm_num)
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  rcases next_mx hnc with ⟨h5, hd, hi⟩ | ⟨h6, hd, hi⟩ | ⟨h5, h6, K⟩
  · -- the shuffle of pc 1838
    have p : e.pc = 1838 := by rw [pc, h5]; rfl
    have iss : Execution.isShfl e = true := by
      rw [Lib.shfl_event hX he hu, p]; decide
    obtain ⟨pc0, kind⟩ := e
    cases kind <;> simp [Execution.isShfl] at iss
    change pc0 = 1838 at p
    subst p
    rename_i mode sent b c recv ok
    obtain ⟨hm, hmp, hmx⟩ := rec_5 (L := L) (d := old) (e := ⟨1838, .shfl mode sent b c recv ok⟩)
      (s := c'.site) h5 rfl
    obtain ⟨aE, bE, ha, hb, hmax⟩ := hW k mode sent b c recv ok he
    have pr : V5.pollRound 1257 ((X.tr g).take k) - 1 = old.c.i := by
      have := led
      simp only [Led, h5, Site.afterS, Bool.toNat_true] at this
      omega
    rw [pr] at hmax
    have a0 : updS old.c.site = false := by rw [h5]; rfl
    have a1 := J.m
    simp only [a0, Bool.toNat_false, Nat.add_zero] at a1
    refine ⟨?_, (fun h => absurd h (by rw [hd]; decide)), fun _ => ?_⟩
    · rw [hm, hi, hd]
      simpa [updS] using a1
    · rw [hmx, hi]
      have := mxWord_ev a1 ha hb
      rwa [max_assoc, hmax] at this
  · -- the update of the maximum
    obtain ⟨hm, hmp, hmx⟩ := rec_6 (L := L) (d := old) (e := e) h6 hd
    have a0 : updS old.c.site = false := by rcases h6 with h | h | h <;> rw [h] <;> rfl
    have a1 : afterW old.c.site = true := by rcases h6 with h | h | h <;> rw [h] <;> rfl
    have jm := J.m
    simp only [a0, Bool.toNat_false, Nat.add_zero] at jm
    have jx := J.mx a1
    refine ⟨?_, fun _ => ?_, fun _ => ?_⟩
    · have e1 : (updS Site.bar20).toNat = 1 := rfl
      rw [hm, hi, hd, e1, Lib.laneSt_succ]
      exact mNext_ev hc hpos jm jx
    · rw [hmp, hi]; exact jm
    · rw [hmx, hi]; exact jx
  · -- the other steps keep the maxima
    by_cases c4 : (old.c.site = .bar0 ∨ ∃ j, old.c.site = .pre j) ∧ loopB c'.site
    · obtain ⟨hm, hmp, hmx⟩ := rec_4 (L := L) (d := old) (e := e) c4.1 c4.2
        (fun j hj => bias_kind fd hu (.inl ⟨j, hj⟩))
      have i0 : old.c.i = 0 := by
        rcases c4.1 with h | ⟨j, h⟩
        · exact inv.init (Or.inr h)
        · exact (inv.pre j h).1
      have a0 : updS old.c.site = false := by
        rcases c4.1 with h | ⟨j, h⟩ <;> rw [h] <;> rfl
      have a1 : afterW old.c.site = false := by
        rcases c4.1 with h | ⟨j, h⟩ <;> rw [h] <;> rfl
      rcases K with ⟨hi, hu', hw⟩ | ⟨hu', -⟩
      · refine ⟨?_, fun h => absurd (hu'.symm.trans h) (by rw [a0]; decide), fun h => ?_⟩
        · rw [hm, hi, hu', a0, i0]
          exact ev_bot
        · exact absurd (hw h) (by rw [a1]; decide)
      · rw [a0] at hu'; cases hu'
    · obtain ⟨hm, hmp, hmx⟩ := rec_keep_mm (L := L) (d := old) (e := e) (s := c'.site) h5 h6 c4
      rcases K with ⟨hi, hu', hw⟩ | ⟨hu', hi, hu2, hw⟩
      · refine ⟨?_, fun h => ?_, fun h => ?_⟩
        · rw [hm, hi, hu']; exact J.m
        · rw [hmp, hi]; exact J.mp (hu'.symm.trans h)
        · rw [hmx, hi]; exact J.mx (hw h)
      · refine ⟨?_, (fun h => by rw [hu2] at h; cases h), (fun h => by rw [hw] at h; cases h)⟩
        rw [hm, hi, hu2]
        have := J.m
        simpa [hu'] using this

/-- **The maxima of the value state along the trace.** -/
theorem soft_mex {m : Mem0} {X : Execution} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (hW : ∀ k mode sent b c recv ok, X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ →
      ∃ aE bE, Ev sent aE ∧ Ev recv bE ∧ max aE bE =
        Lib.SoftFold.blockMax (Lib.laneBlk Q L g (V5.pollRound 1257 ((X.tr g).take k) - 1))) :
    ∀ k, k ≤ (X.tr g).length → ∀ s, V5.Frame.stateAt (lateThread Q L) X g k = some (some s) →
      Frame5.NoUbBefore X g k → ∀ w ent y n, s = softVState w ent y n → ent.Ok →
        MEx Q L g y := by
  intro k hk s hs nub w ent y n hsd ok
  exact (soft_ind hp hX (fun _ _ y => MEx Q L g y)
    (fun _ _ _ _ => ⟨ev_bot, (fun h => by cases h), (fun h => by cases h)⟩)
    (fun k ent old y e ok he hu fd pc hn led inv J => mex_step hp hX hW he hu fd pc hn led inv J)
    k hk s hs nub).2 w ent y n hsd ok |>.2.2

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft

end
end

/-! ## Softmax.Data.ExpFront -/

section

/-! # The state after the shuffle of pc 1838

A state of the lane that the local steps reach from the state after the shuffle of pc 1838, below
the shuffle of pc 2234, comes from a state at pc 1839 that holds the shuffle's words and the
window's registers (`exp_front`): the carried maximum and the two halves are numbers or `-inf`,
and the window's inputs are typed (`ExpIn`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Cert (At)
open RegisterFacts (factsFrom)
open PTX PTX.Proof PTX.Assumption Control Soft

variable {Q : Params} {L : Launch} {g : Nat}

set_option maxRecDepth 100000

public theorem exp_entry_ok : Lib.entryOk 1839 2234 = true := by decide +kernel

private theorem site_1838 (s : Site) (h : s.pc = 1838) : s = .shfl5 := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- **The window from the shuffle of pc 1838**: a state of the lane between pcs 1839 and 2233
comes from the state after the shuffle, which holds its words and the window's inputs. -/
public theorem exp_front {m : Mem0} {X : Execution} {t : TState}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (h5 : g % L.block < 128 → ∀ k mode sent b c recv ok,
      X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ → SK.ni.Has sent ∧ SK.ni.Has recv)
    (hl : Iface.LaneState L X g t) (hp1 : 1839 ≤ t.pc) (hp2 : t.pc < 2234) :
    ∃ (m sent recv : Value) (vH V : Nat → Value) (t0 : TState),
      SK.ni.Has m ∧ SK.ni.Has sent ∧ SK.ni.Has recv ∧ ExpIn V ∧
      (∀ r ∈ kE0, V r = if r = 168 ∨ r = 498 ∨ r = 1914 ∨ r = 1523 then
        Lib.alphaVal (scaleW L) m (Lib.mxWord m sent recv) r else vH r) ∧
      At t0 1839 ([(1520, sent), (1521, recv), (1914, m), (498, scaleW L)] ++
        factsFrom kHx vH) ∧ Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0 t := by
  obtain ⟨k, t0, hr, ht⟩ := hl
  obtain ⟨k0, hk0, hr0⟩ : ∃ k0 ≤ (X.tr g).length,
      Run kernel Assumptions.all L g {} ((X.tr g).take k0) (some t0) := by
    by_cases h : k ≤ (X.tr g).length
    · exact ⟨k, h, hr⟩
    · refine ⟨_, le_rfl, ?_⟩
      rw [List.take_length]
      rwa [List.take_of_length_le (by omega)] at hr
  cases k0 with
  | zero =>
    rw [List.take_zero] at hr0
    cases hr0
    have := (Lib.rtg_pred (L := L) (g := g) (lo := 1839) (hi := 2234) exp_entry_ok ht hp1 hp2.le).1
    exact absurd this (by decide)
  | succ k' =>
    obtain ⟨e, he⟩ : ∃ e, (X.tr g)[k']? = some e :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have get : X.get (g, k') = some e := he
    have hr1 := hr0
    rw [List.take_add_one, he, Option.toList_some] at hr0
    obtain ⟨u, s, -, -, hes⟩ := Frame5.run_unsnoc _ e hr0
    obtain ⟨hs1, -⟩ := Lib.win_entry exp_entry_ok hes ht hp1 hp2
    have hpe : e.pc = 1838 := by
      have := EventFrame.estep_source_pc hes
      omega
    have clean : ∀ f, e.kind ≠ .ub f := fun f h => by
      obtain ⟨m', -, hf'⟩ := hes
      exact fires_some_not_ub hf' e.pc f (by cases e; simp_all)
    obtain ⟨w, ent, d, n, hsc, atpc⟩ := at_site hp hX get clean (by omega) (by omega)
    obtain ⟨y, rfl, hs0⟩ := lateSoft_of_control hsc
    have len : k' ≤ (X.tr g).length := by omega
    have nub := Frame5.noUbBefore_of_get hX get
    have lane : g % L.block < 128 := data_warp hp hX len hsc
    obtain ⟨typ, ni⟩ := soft_ni hp hX hf hS (h5 lane) k' len _ hs0 nub w ent y n rfl
    obtain ⟨sp, ins0, hat, -, -, hes'⟩ := Frame5.post_event (C := lateThread Q L)
      (fun g h => lateThread_sound hp h) hX get hr1 hs0
    obtain ⟨hs2, ht0⟩ := Lib.win_entry exp_entry_ok hes' ht hp1 hp2
    obtain ⟨ins1, hc1, -, hf1⟩ := EventFrame.estep_event_source hes'
    have hsite : y.c.site = .shfl5 := by
      refine site_1838 _ ?_
      omega
    change (softValEx ent L g).AtD y sp at hat
    have hpsp : sp.pc = 1838 := by omega
    rw [hpsp] at hc1 hf1
    obtain ⟨mode, sent, bv, cv, recv, ok, hev, hAt⟩ :=
      shfl5_at5 hsite (softVal_at0 hat) (softVal_w1 hat) hc1 hf1
    obtain ⟨c', hnc⟩ : ∃ c', Control.next ent L g y.c e = some (some c') := by
      subst hev
      exact ⟨{ y.c with site := .shfl6 }, by simp [Control.next, hsite]⟩
    have hn : succ ent L g y e = some (some ⟨c', record L y e c'.site⟩) := by simp [succ, hnc]
    obtain ⟨typ', ni'⟩ := soft_ni_step hp hX hf hS (h5 lane) get clean (by rw [hpe, hsite]; rfl)
      hn ⟨typ, ni⟩
    subst hev
    obtain ⟨-, hm0, -, hV⟩ := xV_shfl5 hsite hn
    have hE := xV_expIn (e := ent) (L := L) (g := g) hp typ' (by rw [hm0]; exact ni.m) ni'.mx
    exact ⟨y.v.m, sent, recv, vHs ent L g y, _, t0, ni.m, (h5 lane k' _ sent bv cv recv ok get).1,
      (h5 lane k' _ sent bv cv recv ok get).2, hE, hV, hAt, ht⟩
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end

/-! ## Softmax.Soft.LInv -/

section

-- domain: valid-rows
public section

/-! # The carried sum and the round's row sum are exact

Along the trace the value state's running sum (register 1915) reads as the fold's sum after the
rounds before, and the round's row sum (register 1531), from the shuffle of pc 2234 to the
update, is the exact sum of the round's block relative to the maximum the round uses. The words
the shuffle of pc 2234 sends and brings are the two halves' sums (trace-level hypothesis `hP`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Core (b32)
open PTX PTX.Proof Control

variable {L : Launch}

/-- The running sum and the shuffled sum after an event that leaves the round. -/
private theorem lrec_cross {d : D} {ev : Event} {z : Site} {q : Value}
    (hs : d.c.site = .shfl6 ∨ d.c.site = .shfl12 ∨ d.c.site = .waitStO)
    (hq : q = if d.c.site = .shfl6 then psOf ev.kind d.v.ps else d.v.ps) :
    (z = .bar20 →
      (record L d ev z).l = Lib.lStep d.v.l (Lib.alphaVal (scaleW L) d.v.m d.v.mx 507) q) ∧
      (z ≠ .bar20 → (record L d ev z).l = d.v.l ∧ (record L d ev z).ps = q) := by
  subst hq
  unfold record
  rcases hs with h | h | h <;> rw [h] <;> constructor <;> intro hz <;> simp [hz]

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft
open PTX.V5.Core (b32)
open PTX PTX.Proof Control Data

variable {Q : Params} {L : Launch} {g : Nat} {ent : Control.Entry}

/-- A word that reads as `x`, and is exactly the float of `x` once a round has added to it. -/
@[expose] def LV (v : Value) (n : Nat) (x : EReal) : Prop := Rd v x ∧ (0 < n → Ev v x)

/-- **The sum of a state**: the carried sum and the round's row sum. -/
structure LEx (Q : Params) (L : Launch) (g : Nat) (y : Data.D) : Prop where
  l : LV y.v.l (y.c.i + (updS y.c.site).toNat)
    ((Lib.laneSt Q L g (y.c.i + (updS y.c.site).toNat)).l : EReal)
  ps : psB y.c.site = true → Ev y.v.ps ((Lib.laneSum Q L g y.c.i : ℝ) : EReal)

theorem psB_chk (s : Site) :
    ((succs s).all fun z => !psB z || psB s || decide (s = .shfl6)) = true := by
  cases s with
  | pre j => revert j; decide +kernel
  | nxt j => revert j; decide +kernel
  | _ => decide +kernel

theorem psB_succ {s z : Site} (hz : z ∈ succs s) (hp : psB z = true) (hs : s ≠ .shfl6) :
    psB s = true := by
  have := psB_chk s
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
  rcases this z hz with (h | h) | h
  · simp [hp] at h
  · exact h
  · exact absurd h hs

theorem rec_l_keep {d : Data.D} {e : Event} {s : Site} (h6 : d.c.site ≠ .shfl6)
    (h12 : d.c.site ≠ .shfl12) (hw : d.c.site ≠ .waitStO)
    (h4 : ¬((d.c.site = .bar0 ∨ ∃ j, d.c.site = .pre j) ∧ loopB s)) :
    (record L d e s).l = d.v.l ∧ (record L d e s).ps = d.v.ps := by
  obtain ⟨⟨s0, i, hh⟩, v⟩ := d
  unfold record
  dsimp only at *
  split <;> (try split) <;> simp_all [loopB]

theorem rec_l_init {d : Data.D} {e : Event} {s : Site}
    (h : d.c.site = .bar0 ∨ ∃ j, d.c.site = .pre j) (hl : loopB s)
    (hk : ∀ j, d.c.site = .pre j → ∃ a bs, e.kind = .rd a bs) :
    (record L d e s).l = b32 0 := by
  obtain ⟨⟨s0, i, hh⟩, v⟩ := d
  unfold record
  dsimp only at *
  rcases h with h | ⟨j, h⟩
  · subst h; simp [hl]
  · subst h
    obtain ⟨a, bs, hk⟩ := hk j rfl
    simp [hk, hl]

/-- The row sum a round's update takes is the exact sum of the round's block. -/
theorem ps_q {m : Mem0} {X : Execution} (hX : Consistent L kernel Assumptions.all m X)
    (hP : ∀ k mode sent b c recv ok, X.get (g, k) = some ⟨2234, .shfl mode sent b c recv ok⟩ →
      ∃ u v : ℝ, Ev sent u ∧ Ev recv v ∧ u + v =
        Lib.laneSum Q L g (V5.pollRound 1257 ((X.tr g).take k) - 1))
    {k : Nat} {old : Data.D} {e : Event} (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f)
    (pc : e.pc = old.c.site.pc) (led : Led X g k old) (J : LEx Q L g old)
    (hs : old.c.site = .shfl6 ∨ old.c.site = .shfl12 ∨ old.c.site = .waitStO) :
    ∃ q, q = (if old.c.site = .shfl6 then psOf e.kind old.v.ps else old.v.ps) ∧
      Ev q ((Lib.laneSum Q L g old.c.i : ℝ) : EReal) := by
  rcases hs with h | h | h
  · have p : e.pc = 2234 := by rw [pc, h]; rfl
    have iss : Execution.isShfl e = true := by
      rw [Lib.shfl_event hX he hu, p]; decide
    obtain ⟨pc0, kind⟩ := e
    cases kind <;> simp [Execution.isShfl] at iss
    change pc0 = 2234 at p
    subst p
    rename_i mode sent b c recv ok
    obtain ⟨u, v, hs, hr, hsum⟩ := hP k mode sent b c recv ok he
    have pr : V5.pollRound 1257 ((X.tr g).take k) - 1 = old.c.i := by
      have := led
      simp only [Led, h, Site.afterS, Bool.toNat_true] at this
      omega
    refine ⟨Lib.psWord sent recv, by simp [h, psOf], ?_⟩
    have := ev_add (fz := false) (d := b32 0) hs hr
    rw [hsum, pr] at this
    rw [Lib.psWord_flow]
    exact this
  · exact ⟨old.v.ps, by simp [h], J.ps (by rw [h]; rfl)⟩
  · exact ⟨old.v.ps, by simp [h], J.ps (by rw [h]; rfl)⟩

/-- **The step keeps the sum exact.** -/
theorem lex_step {m : Mem0} {X : Execution} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (hP : ∀ k mode sent b c recv ok, X.get (g, k) = some ⟨2234, .shfl mode sent b c recv ok⟩ →
      ∃ u v : ℝ, Ev sent u ∧ Ev recv v ∧ u + v =
        Lib.laneSum Q L g (V5.pollRound 1257 ((X.tr g).take k) - 1))
    {k : Nat} {old y : Data.D} {e : Event} (he : X.get (g, k) = some e)
    (hu : ∀ f, e.kind ≠ .ub f) (fd : Fired ent L g old e) (pc : e.pc = old.c.site.pc)
    (hn : succ ent L g old e = some (some y)) (led : Led X g k old)
    (inv : Control.Inv ent (g % L.block) old.c) (M : MEx Q L g old) (J : LEx Q L g old) :
    LEx Q L g y := by
  have hc := scaleW_ev hp
  have hpos : 0 < Q.scale * log2eF32 := mul_pos hp.scalePos (by unfold log2eF32; norm_num)
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  rcases next_mx hnc with ⟨h5, hd, hi⟩ | ⟨h6, hd, hi⟩ | ⟨h5, h6, K⟩
  · -- the shuffle of pc 1838
    obtain ⟨hl, hps⟩ := rec_l_keep (L := L) (d := old) (e := e) (s := c'.site)
      (by rw [h5]; nofun) (by rw [h5]; nofun) (by rw [h5]; nofun) (by rw [h5]; simp [loopB])
    have a0 : updS old.c.site = false := by rw [h5]; rfl
    have a1 := J.l
    simp only [a0, Bool.toNat_false, Nat.add_zero] at a1
    refine ⟨?_, fun h => absurd h (by rw [hd]; decide)⟩
    show LV (record L old e c'.site).l _ _
    rw [hl, hi, hd]
    simpa [updS] using a1
  · -- the update of the sum
    obtain ⟨q, hq, hqe⟩ := ps_q hX hP he hu pc led J (by rcases h6 with h | h | h <;> simp [h])
    have a0 : updS old.c.site = false := by rcases h6 with h | h | h <;> rw [h] <;> rfl
    have a1 : afterW old.c.site = true := by rcases h6 with h | h | h <;> rw [h] <;> rfl
    have jm := M.m
    simp only [a0, Bool.toNat_false, Nat.add_zero] at jm
    have jx := M.mx a1
    have jl := J.l.1
    simp only [a0, Bool.toNat_false, Nat.add_zero] at jl
    obtain ⟨-, -, hal⟩ := alpha_exact hc hpos jm jx
    have hfe := ev_fma_rr (fz := false) (d := b32 0) jl hal hqe.read
    have hr := (lrec_cross (L := L) (d := old) (ev := e) (z := c'.site) h6 hq).1 hd
    refine ⟨?_, fun h => absurd h (by rw [hd]; decide)⟩
    show LV (record L old e c'.site).l _ _
    have e1 : (updS Site.bar20).toNat = 1 := rfl
    rw [hr, hi, hd, e1, Lib.laneSt_succ, Lib.step_l]
    rw [Lib.lStep_flow]
    exact ⟨hfe.read, fun _ => hfe⟩
  · -- the other steps
    by_cases hs3 : old.c.site = .shfl6 ∨ old.c.site = .shfl12 ∨ old.c.site = .waitStO
    · obtain ⟨q, hq, hqe⟩ := ps_q hX hP he hu pc led J hs3
      have nb : c'.site ≠ .bar20 := fun h => h6 ⟨hs3, h⟩
      obtain ⟨hl, hps⟩ := (lrec_cross (L := L) (d := old) (ev := e) (z := c'.site) hs3 hq).2 nb
      have a0 : updS old.c.site = false := by rcases hs3 with h | h | h <;> rw [h] <;> rfl
      rcases K with ⟨hi, hu', hw⟩ | ⟨hu', -⟩
      · have jl := J.l
        simp only [a0, Bool.toNat_false, Nat.add_zero] at jl
        refine ⟨?_, fun h => ?_⟩
        · show LV (record L old e c'.site).l _ _
          rw [hl, hi, hu', a0]
          simpa using jl
        · show Ev (record L old e c'.site).ps _
          rw [hps, hi]
          exact hqe
      · rw [a0] at hu'; cases hu'
    · by_cases c4 : (old.c.site = .bar0 ∨ ∃ j, old.c.site = .pre j) ∧ loopB c'.site
      · have hl := rec_l_init (L := L) (d := old) (e := e) c4.1 c4.2
          (fun j hj => bias_kind fd hu (.inl ⟨j, hj⟩))
        have i0 : old.c.i = 0 := by
          rcases c4.1 with h | ⟨j, h⟩
          · exact inv.init (Or.inr h)
          · exact (inv.pre j h).1
        have a0 : updS old.c.site = false := by
          rcases c4.1 with h | ⟨j, h⟩ <;> rw [h] <;> rfl
        have b0 : updS c'.site = false := by
          rcases c4.2 with h | h | h <;> rw [h] <;> rfl
        have b1 : psB c'.site = false := by
          rcases c4.2 with h | h | h <;> rw [h] <;> rfl
        rcases K with ⟨hi, hu', hw⟩ | ⟨hu', -⟩
        · refine ⟨?_, fun h => by rw [b1] at h; cases h⟩
          show LV (record L old e c'.site).l _ _
          rw [hl, hi, i0, b0]
          exact ⟨rd_zero, fun h => absurd h (by simp)⟩
        · rw [a0] at hu'; cases hu'
      · have h6' : old.c.site ≠ .shfl6 := fun h => hs3 (.inl h)
        have h12 : old.c.site ≠ .shfl12 := fun h => hs3 (.inr (.inl h))
        have hw : old.c.site ≠ .waitStO := fun h => hs3 (.inr (.inr h))
        obtain ⟨hl, hps⟩ := rec_l_keep (L := L) (d := old) (e := e) (s := c'.site) h6' h12 hw c4
        rcases K with ⟨hi, hu', hw'⟩ | ⟨hu', hi, hu2, hw'⟩
        · refine ⟨?_, fun h => ?_⟩
          · show LV (record L old e c'.site).l _ _
            rw [hl, hi, hu']
            exact J.l
          · show Ev (record L old e c'.site).ps _
            rw [hps, hi]
            exact J.ps (psB_succ (next_mem (e := ent) (L := L) (g := g) (ev := e) hnc) h h6')
        · refine ⟨?_, fun h => ?_⟩
          · show LV (record L old e c'.site).l _ _
            rw [hl, hu2]
            have := J.l
            simpa [hu', hi] using this
          · have : psB old.c.site = true :=
              psB_succ (next_mem (e := ent) (L := L) (g := g) (ev := e) hnc) h h6'
            have pb : psB old.c.site = false := by
              cases hs : old.c.site <;> simp_all [updS, psB]
            rw [pb] at this
            cases this

/-- **The maxima and the sums of the value state along the trace.** -/
theorem soft_lex {m : Mem0} {X : Execution} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (hW : ∀ k mode sent b c recv ok, X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ →
      ∃ aE bE, Ev sent aE ∧ Ev recv bE ∧ max aE bE =
        Lib.SoftFold.blockMax (Lib.laneBlk Q L g (V5.pollRound 1257 ((X.tr g).take k) - 1)))
    (hP : ∀ k mode sent b c recv ok, X.get (g, k) = some ⟨2234, .shfl mode sent b c recv ok⟩ →
      ∃ u v : ℝ, Ev sent u ∧ Ev recv v ∧ u + v =
        Lib.laneSum Q L g (V5.pollRound 1257 ((X.tr g).take k) - 1)) :
    ∀ k, k ≤ (X.tr g).length → ∀ s, V5.Frame.stateAt (lateThread Q L) X g k = some (some s) →
      Frame5.NoUbBefore X g k → ∀ w ent y n, s = softVState w ent y n → ent.Ok →
        MEx Q L g y ∧ LEx Q L g y := by
  intro k hk s hs nub w ent y n hsd ok
  exact (soft_ind hp hX (fun _ _ y => MEx Q L g y ∧ LEx Q L g y)
    (fun _ _ _ _ => ⟨⟨ev_bot, (fun h => by cases h), (fun h => by cases h)⟩,
      ⟨⟨rd_zero, fun h => absurd h (by decide)⟩, fun h => by cases h⟩⟩)
    (fun k ent old y e ok he hu fd pc hn led inv J =>
      ⟨mex_step hp hX hW he hu fd pc hn led inv J.1,
        lex_step hp hX hP he hu fd pc hn led inv J.1 J.2⟩)
    k hk s hs nub).2 w ent y n hsd ok |>.2.2

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft

end
end

/-! ## Softmax.Soft.PwEx -/

section

-- domain: valid-rows
public section

/-! # The words of the probability store are the exact probabilities

At the store of pc 1009 the exponent window's registers read exactly: the scores of the first
window (`w1_cols`) and the maxima of the round (`MEx`) give the window's inputs exactly
(`expInX_of`), so word `p` of the store is the pair of the probabilities of columns `2p` and
`2p + 1` of the lane's half. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft
open PTX.V5.Step (erealValue_coe)
open PTX PTX.Proof PTX.Assumption Control Data

variable {Q : Params} {L : Launch} {g : Nat} {ent : Control.Entry}

theorem colOfSrc_srcTab : ∀ i < 64, colOfSrc (srcTab i) = i := by decide +kernel

/-- The score of the register `r` of the first window's result, by the column it holds. -/
@[expose] noncomputable def regX (Q : Params) (L : Launch) (g i r : Nat) : EReal :=
  Lib.colX Q ((L.ctaidOf (g / L.block)).get .z) ((L.ctaidOf (g / L.block)).get .x)
    (Lib.softRow (g % L.block) / 6) (Lib.laneHead L g) i (64 * (g % L.block / 16 % 2) + colOfSrc r)

/-- **The exponent window's inputs are exact** at the store of the probabilities. -/
theorem exp_in_x {m : Mem0} (hp : Pre Q L m) {y : Data.D} (E : EntSp Q L g ent)
    (hP : ent.prior = w32 ((Q.past ((L.ctaidOf (g / L.block)).get .z) : Nat) : ℤ))
    (ht : g % L.block < 256) (hn : Q.splits * y.c.i + (L.ctaidOf (g / L.block)).get .x <
      Q.blocks ((L.ctaidOf (g / L.block)).get .z))
    (hseq : Q.seqK ((L.ctaidOf (g / L.block)).get .z) + 511 < 2 ^ 31)
    (hs : ∀ j < 64, y.v.s[j]? = some (.float .f32 (Lib.laneScore Q L g y.c.i j)))
    (hc : ∀ j < 64, BW (y.v.cur j) (Lib.laneBias Q L g y.c.i j))
    (hmp : Ev (m0 y) (Lib.laneSt Q L g y.c.i).m)
    (hmx : Ev y.v.mx (max (Lib.laneSt Q L g y.c.i).m
      (Lib.SoftFold.blockMax (Lib.laneBlk Q L g y.c.i)))) :
    ExpIn (xV ent L g y) ∧ ExpInX (xV ent L g y) (regX Q L g y.c.i) (Q.scale * log2eF32)
      (Lib.mUseOf (Q.scale * log2eF32) (Lib.laneBlk Q L g y.c.i) (Lib.laneSt Q L g y.c.i) *
        (-(Q.scale * log2eF32))) := by
  obtain ⟨W, hvf, hpe, q179, q180⟩ := w1_cols hp E hP ht hn hseq hs hc
  have hpos : 0 < Q.scale * log2eF32 := mul_pos hp.scalePos (by unfold log2eF32; norm_num)
  have hV : ∀ r, (r = 168 ∨ r = 498 ∨ r = 1914 ∨ r = 1523) →
      xV ent L g y r = Lib.alphaVal (scaleW L) (m0 y) y.v.mx r := fun r h => by simp [xV, h]
  have hsx : ∀ r ∈ scoreRegs, Ev (xV ent L g y r) (regX Q L g y.c.i r) := by
    intro r hr
    obtain ⟨h1, h2⟩ := scoreRegs_cls r hr
    simp only [xV, h1, h2, ite_false]
    rw [congrFun hvf r]
    exact scores_ev hpe r hr
  have h499 : Ev (xV ent L g y 499) ((-(Q.scale * log2eF32) : ℝ) : EReal) := by
    have e499 : xV ent L g y 499 = derV ent L g 499 := by simp [xV]
    rw [e499, derV_499 (scaleVal_float hp)]
    exact ⟨(erealValue_coe _).symm, EReal.coe_ne_top _⟩
  have X := expInX_of (scaleW_ev hp) hpos hmp hmx hV h499 hsx
    (by simpa [xV] using q179) (by simpa [xV] using q180)
  refine ⟨xV_expIn_s hp (fun r hr => ev_ni (hsx r hr)) (ev_ni hmp) (ev_ni hmx), ?_⟩
  exact X

/-- The shifted score of a column is the exponent of the lane's probability word. -/
theorem pw2_col (Q : Params) (L : Launch) (g i c : Nat) (hpos : 0 < Q.scale * log2eF32) :
    pw2 (Lib.colX Q ((L.ctaidOf (g / L.block)).get .z) ((L.ctaidOf (g / L.block)).get .x)
      (Lib.softRow (g % L.block) / 6) (Lib.laneHead L g) i (64 * (g % L.block / 16 % 2) + c) *
        ((Q.scale * log2eF32 : ℝ) : EReal) +
      ((Lib.mUseOf (Q.scale * log2eF32) (Lib.laneBlk Q L g i) (Lib.laneSt Q L g i) *
        (-(Q.scale * log2eF32)) : ℝ) : EReal)) = Lib.lanePw Q L g i c := by
  have key : 128 * (Q.splits * i + (L.ctaidOf (g / L.block)).get .x) +
      (64 * (g % L.block / 16 % 2) + c) = Lib.laneKey Q L g i c := by
    unfold Lib.laneKey; omega
  unfold Lib.colX Lib.keyX Lib.lanePw
  rw [key]
  split_ifs
  · rw [← EReal.coe_mul, ← EReal.coe_add]
    simp only [pw2, EReal.coe_ne_bot, ite_false, EReal.toReal_coe, Lib.pExp]
    congr 1
    unfold Lib.laneBias Lib.laneScore
    ring
  · rw [EReal.bot_mul_coe_of_pos hpos, EReal.bot_add]
    simp [pw2]

theorem idx_pair (p : Nat) : (1288 + 4 * p - 1288) / 2 = 2 * p ∧
    (1290 + 4 * p - 1288) / 2 = 2 * p + 1 := by omega

/-- **The 32 words of the probability store are the exact probabilities** of the lane's half. -/
theorem pw_words {m : Mem0} (hp : Pre Q L m) {y : Data.D} (site : y.c.site = .tmemSt)
    (E : EntSp Q L g ent)
    (hP : ent.prior = w32 ((Q.past ((L.ctaidOf (g / L.block)).get .z) : Nat) : ℤ))
    (ht : g % L.block < 256) (hn : Q.splits * y.c.i + (L.ctaidOf (g / L.block)).get .x <
      Q.blocks ((L.ctaidOf (g / L.block)).get .z))
    (hseq : Q.seqK ((L.ctaidOf (g / L.block)).get .z) + 511 < 2 ^ 31)
    (hs : ∀ j < 64, y.v.s[j]? = some (.float .f32 (Lib.laneScore Q L g y.c.i j)))
    (hc : ∀ j < 64, BW (y.v.cur j) (Lib.laneBias Q L g y.c.i j)) (M : MEx Q L g y) :
    ExpIn (xV ent L g y) ∧ ∀ p < 32, vP2 (vP1 (xE ent L g y)) (1677 + p) =
      .pair (.float .bf16 (Lib.lanePw Q L g y.c.i (2 * p)))
        (.float .bf16 (Lib.lanePw Q L g y.c.i (2 * p + 1))) := by
  have hm0 : m0 y = y.v.mp := by simp [m0, site]
  obtain ⟨hE, X⟩ := exp_in_x hp E hP ht hn hseq hs hc
    (hm0 ▸ M.mp (by rw [site]; rfl)) (M.mx (by rw [site]; rfl))
  have hpos : 0 < Q.scale * log2eF32 := mul_pos hp.scalePos (by unfold log2eF32; norm_num)
  refine ⟨hE, fun p hp' => ?_⟩
  have h := (exp_exact X).1 p hp'
  change vP2 (vP1 (vE3 (xV ent L g y))) (1677 + p) = _
  rw [h]
  obtain ⟨i1, i2⟩ := idx_pair p
  have e1 : regX Q L g y.c.i (srcTab (2 * p)) = Lib.colX Q ((L.ctaidOf (g / L.block)).get .z)
      ((L.ctaidOf (g / L.block)).get .x) (Lib.softRow (g % L.block) / 6) (Lib.laneHead L g)
      y.c.i (64 * (g % L.block / 16 % 2) + 2 * p) := by
    unfold regX; rw [colOfSrc_srcTab _ (by omega)]
  have e2 : regX Q L g y.c.i (srcTab (2 * p + 1)) = Lib.colX Q
      ((L.ctaidOf (g / L.block)).get .z) ((L.ctaidOf (g / L.block)).get .x)
      (Lib.softRow (g % L.block) / 6) (Lib.laneHead L g) y.c.i
      (64 * (g % L.block / 16 % 2) + (2 * p + 1)) := by
    unfold regX; rw [colOfSrc_srcTab _ (by omega)]
  unfold pWord shifted
  rw [i1, i2, e1, e2, pw2_col Q L g _ _ hpos, pw2_col Q L g _ _ hpos]

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft

end
end

/-! ## Softmax.Export.AlphaDecl -/

section

/-! # The rescale difference and products are not declined

Pcs 1842 (`m - mu`), 1843 (`scale * (m - mu)`) and 1848 (`1525 * -scale`) lie in the run from the
shuffle of pc 1838: the state is the one after a prefix of the run's items (the rescale run and
the first two items of the exponent window), whose registers are typed by the window's inputs. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open RegisterFacts (holds_mem mem_factsFrom)
open PTX PTX.Proof PTX.Assumption Data

variable {Q : Params} {L : Launch} {g : Nat}

set_option maxRecDepth 100000

private theorem alpha_forward {u v : TState}
    (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u v)
    (hu : 1839 ≤ u.pc) (hu' : u.pc ≤ 2234) :
    u.pc ≤ v.pc ∧ (v.pc = u.pc → v = u) := by
  have f := Lib.entryOk_fwd exp_entry_ok
  exact ⟨(Lib.rtg_fwd f h hu hu').1, Lib.rtg_fwd_unique f h hu hu'⟩

private theorem keep_neg_scale :
    Ref.SoftmaxVals.ClosedX [(1839, 9)] [] [1848] [499] = true := by decide +kernel

/-- **The difference and the products of the rescale and the first exponent items are not
declined.** -/
public theorem alpha_decl {m : Mem0} {X : Execution} {t : TState}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (h5 : g % L.block < 128 → ∀ k mode sent b c recv ok,
      X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ → SK.ni.Has sent ∧ SK.ni.Has recv)
    (hl : Iface.LaneState L X g t) (h1 : 1839 ≤ t.pc) (h2 : t.pc ≤ 1848)
    (hpc : t.pc = 1842 ∨ t.pc = 1843 ∨ t.pc = 1848) {i : Instr}
    (hc : kernel.code[t.pc]? = some i) : execIdealFloat L g t i.op ≠ none := by
  obtain ⟨m, sent, recv, vH, V, t0, hm, -, -, hE, hV, hAt, ht⟩ :=
    exp_front hp hX hf hS h5 hl h1 (by omega)
  obtain ⟨h0, hsub, hacc, hft, hF⟩ := hAt
  have hAlpha : Ref.SoftmaxVals.AlphaIn L m sent recv t0.regs :=
    ⟨holds_mem hF (by simp), holds_mem hF (by simp),
      holds_mem hF (by simp), holds_mem hF (by simp)⟩
  let A0 := Lib.alphaVal (scaleW L) m (Lib.mxWord m sent recv)
  have fromV {r : Nat} (hr : r ∈ kE0) (hd : r = 168 ∨ r = 498 ∨ r = 1914 ∨ r = 1523) :
      V r = A0 r := by simpa [A0, hd] using hV r hr
  have hV1523 : V 1523 = A0 1523 := fromV (by decide +kernel) (by simp)
  have hV168 : V 168 = A0 168 := fromV (by decide +kernel) (by simp)
  have hV1914 : V 1914 = m := (fromV (by decide +kernel) (by simp)).trans (alphaVal_m ..)
  have hV499 : V 499 = vH 499 := by simpa using hV 499 (by decide +kernel)
  obtain ⟨hpre2, hpre3, hpre7⟩ :=
    Ref.SoftmaxVals.alpha_prefixes (L := L) (g := g) m sent recv
  have hnext u (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t u) :
      t.pc ≤ u.pc ∧ (u.pc = t.pc → u = t) := alpha_forward hr h1 (by omega)
  have hprev u (hu : u.pc = t.pc)
      (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t) : u = t :=
    ((alpha_forward hr (by omega) (by omega)).2 hu.symm).symm
  rcases hpc with e | e | e
  · obtain ⟨-, -, -, hm', hmux⟩ := hpre2.at_of_forward h0 hsub hacc hft hAlpha e ht hnext
      (fun u hu hr => hprev u (hu.trans e.symm) hr)
    change t.regs 1523 = some (A0 1523) at hmux
    rw [← hV1523] at hmux
    rw [e, (show kernel.code[1842]? = _ from (code_at% 1842))] at hc
    cases hc
    exact decl_sub hm' hmux hm hE.mu
  · obtain ⟨-, -, -, hs', hd⟩ := hpre3.at_of_forward h0 hsub hacc hft hAlpha e ht hnext
      (fun u hu hr => hprev u (hu.trans e.symm) hr)
    have hdelta : A0 1524 =
        Ref.Vals.okVal (.bits 32 0) (Ref.Vals.subE false m (A0 1523)) := by
      simp [A0, Lib.alphaVal, Lib.alphaIn]
    change t.regs 1524 = some (A0 1524) at hd
    rw [hdelta, ← hV1523] at hd
    have hd' : SK.ni.Has (Ref.Vals.okVal (.bits 32 0) (Ref.Vals.subE false m (V 1523))) := by
      exact sub_has hm hE.mu
    rw [e, (show kernel.code[1843]? = _ from (code_at% 1843))] at hc
    cases hc
    exact decl_mul_pw hs' hd (scaleW_has hp) hd'
  · obtain ⟨u, h0u, hu | ⟨hbefore, f, huf⟩⟩ := hpre7 t0 h0 hsub hacc hft hAlpha
    swap
    · rcases V5.Core.rtg_tau_total ht h0u with htu | hut
      · have hp := (hnext u htu).1
        omega
      · rcases Relation.ReflTransGen.cases_head hut with rfl | ⟨w, huw, _⟩
        · omega
        · exact (V5.Core.not_tau_of_stops ⟨_, huf⟩ huw).elim
    obtain ⟨h7, -, -, huf, hmu, facts⟩ := hu
    have hut : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t := by
      rcases V5.Core.rtg_tau_total h0u ht with hut | htu
      · exact hut
      · have hp := (hnext u htu).1
        omega
    have hmax : u.regs 1914 = some (V 1914) := by
      rw [hV1914]
      exact facts (1914, m) (by simp [Ref.SoftmaxVals.dFS])
    have hkeep : u.regs 168 = some (V 168) := by
      rw [hV168]
      exact facts (168, A0 168) (by simp [Ref.SoftmaxVals.dFS, alphaFacts, inRound, A0])
    have hmux : u.regs 1523 = some (V 1523) := by rw [hV1523]; exact hmu
    have hs := Gen.exponentSelect_exec (L := L) (g := g) h7 hmax hmux hkeep
    have hsCode := (code_at% 1847)
    rw [← h7] at hsCode
    rcases Relation.ReflTransGen.cases_head hut with rfl | ⟨v, huv, hvt⟩
    · omega
    cases hw : Gen.selectFloat (V 1914) (V 1523) (V 168) with
    | error f =>
      have he := V5.Core.out_ub huf hsCode rfl rfl (by rw [hs, hw]; rfl)
      exact (V5.Core.not_tau_of_stops ⟨_, he⟩ huv).elim
    | ok w =>
      have ev := tau_eq_of_execLocal hsCode rfl (by rw [hs, hw]; rfl) huv
      have h8 : v.pc = 1848 := by simp [ev, PTX.next, setReg, h7]
      have eq : t = v := (alpha_forward hvt (by omega) (by omega)).2 (e.trans h8.symm)
      have wval : Gen.ex1_v1847 V = w := by rw [Gen.ex1_v1847, hw]; rfl
      have h1525 : t.regs 1525 = some (Gen.ex1_v1847 V) := by
        simp [eq, ev, wval, PTX.next, setReg]
      have start499 : t0.regs 499 = some (V 499) := by
        rw [hV499]
        exact holds_mem hF
          (List.mem_append_right _ (mem_factsFrom (show 499 ∈ kHx by decide +kernel)))
      have ini : (Ref.SoftmaxVals.inIvs [(1839, 9)] t0.pc || ([] : List Nat).contains t0.pc) =
          true := by rw [h0]; rfl
      have p499 := Ref.SoftmaxVals.closedX_run keep_neg_scale ini ⟨hsub, hacc, hft⟩ ht
      have h499 : t.regs 499 = some (V 499) := by
        rcases p499 with ⟨_, regs⟩ | ⟨x, hxt, hx, -, regs⟩
        · exact (regs 499 (by simp)).trans start499
        · have hxp : x.pc = 1848 := by simpa using hx
          have ex : t = x := (alpha_forward hxt (by omega) (by omega)).2 (e.trans hxp.symm)
          rw [ex]
          exact (regs 499 (by simp)).trans start499
      rw [e, (show kernel.code[1848]? = _ from (code_at% 1848))] at hc
      cases hc
      exact decl_mul_fl h1525 h499 (selectFloat_has hE.pm hE.mu) hE.ng

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Soft.SumEx -/

section

-- domain: valid-rows
public section

/-! # The row sum register is the sum of the lane's half of the probabilities

At the exponent window's result the row sum (register 1529) is the sum, over the 64 columns of the
lane's half of the round's block, of the exact probabilities. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft
open PTX PTX.Proof PTX.Assumption Control Data

variable {Q : Params} {L : Launch} {g : Nat} {ent : Control.Entry}

theorem xRegs_eq : xRegs = (List.range 64).map (fun u => 1288 + 2 * u) := by decide +kernel

theorem sum_range_map (f : Nat → ℝ) (n : Nat) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- **The row sum is the sum of the half's probabilities.** -/
theorem row_sum_word {y : Data.D} (hpos : 0 < Q.scale * log2eF32)
    (hE : ExpInX (xV ent L g y) (regX Q L g y.c.i) (Q.scale * log2eF32)
      (Lib.mUseOf (Q.scale * log2eF32) (Lib.laneBlk Q L g y.c.i) (Lib.laneSt Q L g y.c.i) *
        (-(Q.scale * log2eF32)))) :
    vE3 (xV ent L g y) 1529 =
      .float .f32 (∑ c ∈ Finset.range 64, Lib.lanePw Q L g y.c.i c) := by
  rw [(exp_exact hE).2, xRegs_eq, List.map_map]
  congr 1
  rw [Function.comp_def, sum_range_map]
  refine Finset.sum_congr rfl fun j hj => ?_
  have e1 : regX Q L g y.c.i (srcTab j) = Lib.colX Q ((L.ctaidOf (g / L.block)).get .z)
      ((L.ctaidOf (g / L.block)).get .x) (Lib.softRow (g % L.block) / 6) (Lib.laneHead L g)
      y.c.i (64 * (g % L.block / 16 % 2) + j) := by
    unfold regX; rw [colOfSrc_srcTab _ (Finset.mem_range.mp hj)]
  unfold shifted
  rw [show (1288 + 2 * j - 1288) / 2 = j by omega, e1, pw2_col Q L g _ _ hpos]

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft

end
end

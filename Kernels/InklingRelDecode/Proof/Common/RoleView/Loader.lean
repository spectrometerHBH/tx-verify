-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Lemmas.V5.Core.Exec
public import Kernels.InklingRelDecode.Proof.Common.Staged.Early
public import Kernels.InklingRelDecode.Proof.Iface.Objects
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
import Kernels.InklingRelDecode.Proof.Common.BarPhasedW
import Kernels.InklingRelDecode.Proof.Softmax.PollStep
public import Kernels.InklingRelDecode.Proof.Epilogue.Sites
public import Kernels.InklingRelDecode.Proof.Lib.TcOperands
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5Ev
import Kernels.InklingRelDecode.Proof.Common.Export.V5Ops
import Kernels.InklingRelDecode.Proof.Cert.Shard2
import Kernels.InklingRelDecode.Proof.Cert.Shard4
public import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
public import Kernels.InklingRelDecode.Proof.Common.Time
public import Kernels.InklingRelDecode.Proof.Common.LaunchLane
import Kernels.InklingRelDecode.Proof.Prologue.Export.RegBand
public import Kernels.InklingRelDecode.Proof.Prologue.Sites
import Kernels.InklingRelDecode.Proof.Softmax.Export.BarPolls
public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Spec
public import Kernels.InklingRelDecode.Proof.Dispatch.Machine
public import Kernels.InklingRelDecode.Proof.Common.WorkerBalance
import Tactics.KernelRfl
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
public import Lemmas.V5.Machine
import Kernels.InklingRelDecode.Proof.Ref.PrologueKit
import Kernels.InklingRelDecode.Proof.Cert.Shard1
import Mathlib.Tactic.FinCases
public import Kernels.InklingRelDecode.Proof.Startup.Machine
public import Kernels.InklingRelDecode.Proof.Loader.Machine
public import Kernels.InklingRelDecode.Proof.Loader.Ref
public import Lemmas.Order.ElectOrdinal
public import Kernels.InklingRelDecode.Proof.Mma.Machine

/-! ## Common.Export.DataNext -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX.V5.Core (b32)
open PTX PTX.V5.Progress PTX.Proof

private theorem next_pc {L m X g p l q ok a sc}
    (hn : NextEv L kernel Assumptions.all m X g ⟨p,.wait l q ok a sc⟩) : p ∈ Lib.pollSites := by
  obtain ⟨_,hy,_,he⟩ := hn
  exact (Lib.poll_site hy he).1

public theorem prologue_next {L m X g ev} (hn : NextEv L kernel Assumptions.all m X g ev)
    (lo : 27≤ev.pc) (hi : ev.pc<574) : ∀ l q ok a sc, ev.kind ≠ .wait l q ok a sc := by
  obtain ⟨p,k⟩ := ev
  rintro l q ok a sc rfl
  have hs := next_pc hn
  simp only [Lib.pollSites,List.mem_cons,List.not_mem_nil,or_false] at hs
  change 27≤p at lo; change p<574 at hi; omega

/-- The mbarrier at a shared offset that a register holds. -/
private theorem shared_loc {Q L m g t r a} (hp : Pre Q L m)
    (h : t.regs r = some (b32 ((L.sharedBase + a) % 2^32))) (bound : a < sharedBytes)
    (aligned : a % 8 = 0) : mbarLoc L g t r 0 = .ok (MbarRow.loc L g a) := by
  have range := hp.sharedRange
  have align := hp.sharedAlignment
  have ha : L.sharedBase + a < 2^32 := by omega
  rw [Nat.mod_eq_of_lt ha] at h
  exact V5.Core.mbarLoc_b32 h ha (by omega)

private theorem poll {L g t ev o pc dst base par a q} (loc : mbarLoc L g t base 0 =
    .ok (MbarRow.loc L g a)) (reg : t.regs par = some (b32 q)) (small : q < 2)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mbarWait dst base 0 (.reg par) true .cta))
      ev o) : RowCert.Wait ev (MbarRow.loc L g a) q := by
  obtain ⟨ok,h⟩ :=
    Export.V5Ops.fires_wait_exact (by rfl) loc (V5.Core.readBits_b32 reg (by omega)) hf
  refine ⟨ok,?_⟩
  simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show q < 2^64 by omega),
    Nat.mod_eq_of_lt small] using h

/-- The `s_ready` poll of round `i` from the native softmax state. -/
private theorem waitS_shape {Q L m g e R0 i v t ins ev o} (hp : Pre Q L m)
    (ht : Ref.Softmax.AtD e L g R0 ⟨.waitS,i,v⟩ t) (hc : kernel.code[1257]? = some ins)
    (hf : Fires 1257 (eventTmpl Assumptions.all L g t ins.op) ev o) :
    Softmax.ObjectEv L g i .waitS ev := by
  obtain ⟨-,-,-,-,-,⟨-,-,⟨-,h874,h875⟩,-⟩,-⟩ := ht
  obtain rfl := Option.some.inj (hc.symm.trans (code_at% 1257))
  apply poll (base := 874) (par := 875) _ h875 (by omega) hf
  apply shared_loc hp
  · rw [h874]
    rw [show L.sharedBase+i%2*8+213280 = L.sharedBase+(213280+8*(i%2)) by omega]
    rfl
  · change 213280 + 8*(i%2) < 213340; omega
  · change (213280 + 8*(i%2))%8=0; omega

/-- The `o_done` poll of round `i` from the native softmax state. -/
private theorem waitO_shape {Q L m g e R0 i v t ins ev o} (hp : Pre Q L m)
    (hK : EpiIn e L g R0) (ht : Ref.Softmax.AtD e L g R0 ⟨.waitO,i,v⟩ t)
    (hc : kernel.code[2239]? = some ins)
    (hf : Fires 2239 (eventTmpl Assumptions.all L g t ins.op) ev o) :
    Softmax.ObjectEv L g i .waitO ev := by
  obtain ⟨-,-,-,-,hF,⟨-,-,-,-,h1532⟩,-⟩ := ht
  obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2239))
  apply poll (base := 623) (par := 1532) _ h1532 (by omega) hf
  exact shared_loc hp ((hF 623 (Ref.Softmax.input_fresh (by simp))).trans hK.oDone)
    (by decide) (by decide)

public theorem softmax_next {Q L m X g pc l q ok a sc} (hp : Pre Q L m) (hf : Follow Q L X)
    (hn : NextEv L kernel Assumptions.all m X g ⟨pc,.wait l q ok a sc⟩)
    (reg : (574≤pc ∧ pc<2331) ∨ (2560≤pc ∧ pc<2565)) :
    a=true ∧ sc=.cta ∧
    ((pc=1257 ∧ l=MbarRow.loc L g (Iface.sReady ⟨V5.pollRound 1257 (X.tr g)%2,by omega⟩) ∧
      q=V5.pollRound 1257 (X.tr g)/2%2) ∨
     (pc=2239 ∧ l=MbarRow.loc L g Iface.oDone ∧ q=V5.pollRound 2239 (X.tr g)%2)) := by
  have sites := next_pc hn
  simp only [Lib.pollSites,List.mem_cons,List.not_mem_nil,or_false] at sites
  have pcs : pc=1257 ∨ pc=2239 := by omega
  obtain ⟨s,hs,inv,eq,t,ins,o,ht,hc,fire⟩ := next_state hp hf hn (fun _ => nofun)
  change pc=_ at eq
  obtain ⟨w,e,d,n,rfl⟩ := (eq ▸ state_role s).softmax (by omega) (by omega)
  change pc=d.site.pc at eq
  have ref : Softmax.Ref _ d (softCounts n) := inv.2
  have cnt (p) : n (.poll p) = V5.pollRound p (X.tr g) := by
    simpa only [List.take_length,cls,V5.pollRound] using fcount hs (.poll p)
  obtain ⟨s,i,v⟩ := d
  obtain ⟨R0,⟨-,hK⟩,hat⟩ := ht
  change pc=s.pc at eq
  have only (s : Softmax.Site) : (s.pc=1257 → s=.waitS) ∧ (s.pc=2239 → s=.waitO) := by
    cases s <;> first | decide | (rename_i j; revert j; decide +kernel)
  rcases pcs with rfl|rfl
  · obtain rfl := (only s).1 eq.symm
    have ord := (cnt 1257).symm.trans (congrArg Softmax.Cnt.s ref.ledger)
    change V5.pollRound 1257 (X.tr g)=i at ord
    obtain ⟨_,kind⟩ := waitS_shape hp hat hc fire
    obtain ⟨rfl,rfl,_,rfl,rfl⟩ := Kind.wait.inj kind
    exact ⟨rfl,rfl,.inl ⟨rfl,ord ▸ rfl,ord ▸ rfl⟩⟩
  · obtain rfl := (only s).2 eq.symm
    have ord := (cnt 2239).symm.trans (congrArg Softmax.Cnt.o ref.ledger)
    change V5.pollRound 2239 (X.tr g)=i-1 at ord
    have pos : 0 < i := ref.oWait rfl
    obtain ⟨_,kind⟩ := waitO_shape hp hK hat hc fire
    obtain ⟨rfl,rfl,_,rfl,rfl⟩ := Kind.wait.inj kind
    exact ⟨rfl,rfl,.inr ⟨rfl,rfl,by omega⟩⟩

public theorem epilogue_next {Q L m X g pc l q ok a sc} (hp : Pre Q L m) (hf : Follow Q L X)
    (hn : NextEv L kernel Assumptions.all m X g ⟨pc,.wait l q ok a sc⟩) (lo : 2565≤pc) :
    pc=2565 ∧ l=MbarRow.loc L g Iface.oFinal ∧ q=0 ∧ a=true ∧ sc=.cta := by
  have sites := next_pc hn
  simp only [Lib.pollSites,List.mem_cons,List.not_mem_nil,or_false] at sites
  have pc0 : pc=2565 := by omega
  obtain ⟨s,_,inv,eq,t,ins,o,ht,hc,fire⟩ := next_state hp hf hn (fun _ => nofun)
  change pc=_ at eq
  obtain ⟨w,e,d,n,rfl⟩ := (eq ▸ state_role s).epilogue lo (by omega) inv.1
  change pc=d.site.pc at eq
  subst pc0
  obtain ⟨_,kind⟩ := epilogue_wait_shape hp ht eq.symm hc fire
  obtain ⟨rfl,rfl,_,rfl,rfl⟩ := Kind.wait.inj kind
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Complete classification of a data role's witnessed next event. The ordinary
branch covers arithmetic segments' next observable instruction; the final ret
is exposed separately for progress assembly. -/
public theorem data_next {Q L m X g e} (hp : Pre Q L m) (hf : Follow Q L X)
    (hn : NextEv L kernel Assumptions.all m X g e)
    (region : (27≤e.pc ∧ e.pc<2331) ∨ (2560≤e.pc ∧ e.pc<2856)) :
    ((∀ l q ok a sc, e.kind ≠ .wait l q ok a sc) ∧ e.kind ≠ .exit) ∨
    (e.pc=2855 ∧ e.kind=.exit) ∨
    (∃ ok, e.pc=1257 ∧ e.kind=.wait
      (MbarRow.loc L g (Iface.sReady ⟨V5.pollRound 1257 (X.tr g)%2,by omega⟩))
      (V5.pollRound 1257 (X.tr g)/2%2) ok true .cta) ∨
    (∃ ok, e.pc=2239 ∧ e.kind=.wait (MbarRow.loc L g Iface.oDone)
      (V5.pollRound 2239 (X.tr g)%2) ok true .cta) ∨
    (∃ ok, e.pc=2565 ∧ e.kind=.wait (MbarRow.loc L g Iface.oFinal) 0 ok true .cta) := by
  obtain ⟨p,k⟩ := e
  change (27≤p ∧ p<2331) ∨ (2560≤p ∧ p<2856) at region
  cases k with
  | exit =>
    obtain ⟨_,hY,_,he⟩ := hn
    obtain ⟨_,bad⟩ | ⟨_,_,_,_,hc,fire⟩ := V5.Core.get_source hY he
    · cases bad
    exact .inr (.inl ⟨by simpa [Lib.retPcs] using Lib.ret_pc' hc fire rfl,rfl⟩)
  | wait l q ok a sc =>
    by_cases ep : 2565≤p
    · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := epilogue_next hp hf hn ep
      exact .inr (.inr (.inr (.inr ⟨_,rfl,rfl⟩)))
    by_cases pro : p<574
    · exact (prologue_next hn (by change 27≤p; omega) pro l q ok a sc rfl).elim
    obtain ⟨rfl,rfl,h⟩ := softmax_next hp hf hn (by omega)
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact .inr (.inr (.inl ⟨_,rfl,rfl⟩))
    · exact .inr (.inr (.inr (.inl ⟨_,rfl,rfl⟩)))
  | _ => exact .inl ⟨fun _ _ _ _ _ => nofun,nofun⟩

end PTX.Kernels.InklingRelDecode.Proof.Export

end

/-! ## Common.Export.Next -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Progress

@[expose] def FailsAt (L : Launch) (m : Mem0) (X : Execution) (g pc : Nat) : Prop :=
  ∃ l q sc, NextEv L kernel Assumptions.all m X g ⟨pc,.wait l q false true sc⟩

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.Export.PshRecv -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX.V5.Core (b32)
open PTX PTX.Proof

private theorem startup_shfl (s : Startup.Site) (h : s.pc=17) : s=.shfl := by
  revert h
  cases s <;> first | decide | (rename_i r; cases r <;> decide)

private theorem psh_site (s : Prologue.Site) (h : s.pc∈[202,244,286]) : ∃ b, s=.psh b := by
  revert h
  cases s <;> first | exact fun _ => ⟨_,rfl⟩ |
    (repeat' first | decide +kernel | (rename_i j; revert j))

/-- **A prologue broadcast sends the warp index**: the event at a broadcast site is an index
shuffle of lane zero of the operand `warp`. -/
public theorem psh_event {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (get : X.get (g,k)=some ev) (clean : ∀ f, ev.kind≠.ub f) (site : ev.pc ∈ [202,244,286]) :
    ∃ recv ok, ev=⟨ev.pc,.shfl .idx (b32 (g%L.block/32)) 0 31 recv ok⟩ :=
  Prologue.Export.psh_shape hp hX get clean site

/-- **A prologue broadcast delivers the warp index.** The source lane's shuffle of the same
ordinal is a prologue broadcast too (the startup shuffle has ordinal zero, every other shuffle
of the same ordinal belongs to a later role), and each sends its own warp index. -/
public theorem psh_recv {Q L m X g k pc a recv ok} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k)=some ⟨pc,.shfl .idx a 0 31 recv ok⟩) (site : pc∈[202,244,286]) :
    recv=b32 (g%L.block/32) := by
  have clean : ∀ f, (Event.mk pc (.shfl .idx a 0 31 recv ok)).kind≠.ub f := fun _ => nofun
  have hg := V5.Frame.lt_of_get hX he
  have len := (List.getElem?_eq_some_iff.mp he).1.le
  have nu := Frame5.noUbBefore_of_get hX he
  obtain ⟨s,hs,_⟩ := Frame5.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX he (fun _ f h => clean f (congrArg Event.kind h))
    ⟨control_tracked hp hX g k hg,fun _ _ => trivial⟩
  have pos := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs clean
  have region : 27<pc ∧ pc<574 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at site
    omega
  obtain ⟨w,d,n,rfl⟩ := (pos ▸ state_role s).prologue region.1 region.2
  change pc=d.site.pc at pos
  obtain ⟨b,hb⟩ := psh_site d.site (pos ▸ site)
  have ordinal := shfl_prologue hp hX len hs nu
  have count : n .shfl=((X.tr g).take k).countP Execution.isShfl := fcount hs _
  rw [hb] at ordinal
  have mine : ((X.tr g).take k).countP Execution.isShfl=1+b.val := by
    rw [←count, ordinal]; rfl
  obtain ⟨low,hist⟩ := (reached_table hf hg nu hs).2
  have cap : min 3 (Prologue.Control.preload Q.splits ((L.ctaidOf (g/L.block)).get .x) d) =
      Iface.preloadCount Q L (g/L.block) := by
    have lo : 180≤d.site.pc := by rw [hb]; fin_cases b <;> decide
    exact Prologue.preload_count hp hg (hist.known.first (by omega))
      (hist.known.last (by omega)) (hist.known.seq (by omega))
  have blk : b.val<Iface.preloadCount Q L (g/L.block) := by
    rw [←cap]
    exact lt_min b.isLt (hist.block b (by rw [hb]; rfl))
  have hbl : L.block=256 := hp.block
  have hb32 : L.block%32=0 := by rw [hbl]
  have hz : (shflSource .idx (laneOf L g) 0 31).1=0 := by simp [shflSource]
  have srcl := Step.shflSource_lt ShflMode.idx
    (show laneOf L g<32 from Nat.mod_lt _ (by decide)) 0 31
  obtain ⟨hh,hw,hcta,hlane,_⟩ := Proof.Export.V5Facts.lane_facts hb32 hg rfl srcl
  rw [hz] at hh hw hcta hlane
  obtain ⟨-,src|ex⟩ := hX.shfl g k _ pc .idx a 0 31 recv ok he ⟨⟨_,_,_,_,_,_,_,he⟩,rfl⟩
  swap
  · obtain ⟨v,pc',exit,small⟩ := ex
    rw [hz] at exit
    have lowh : (g-laneOf L g+0)%L.block<128 := by rw [hbl] at hw low ⊢; omega
    obtain ⟨total,-⟩ := Softmax.Export.exit_shuffles hp hX exit lowh
    rw [hcta] at total
    dsimp only at small
    rw [hz] at small
    exfalso
    omega
  obtain ⟨j,p',b',c',r',o',rank,get⟩ := src
  rw [hz] at get rank
  have lenj := (List.getElem?_eq_some_iff.mp get).1.le
  have nuj := Frame5.noUbBefore_of_get hX get
  have cleanj : ∀ f, (Event.mk p' (.shfl .idx recv b' c' r' o')).kind≠.ub f := fun _ => nofun
  have ordj : ((X.tr (g-laneOf L g+0)).take j).countP Execution.isShfl=1+b.val :=
    rank.2.trans mine
  have inpcs : p'∈Lib.shflPcs := by
    simpa [Execution.isShfl] using (Lib.shfl_event hX get cleanj).symm
  have cls : p'∈[202,244,286] ∨ p'=17 ∨ (574<p' ∧ p'<2331) ∨ p'=2464 ∨ p'=2512 ∨ p'=2603 := by
    simp only [Lib.shflPcs,List.mem_cons,List.not_mem_nil,or_false] at inpcs ⊢
    omega
  have lowh : (g-laneOf L g+0)%L.block<128 := by rw [hbl] at hw low ⊢; omega
  have stJ : ∃ sj, V5.Frame.stateAt (thread Q L) X (g-laneOf L g+0) j=some (some sj) ∧
      (Event.mk p' (.shfl .idx recv b' c' r' o')).pc=(thread Q L (g-laneOf L g+0)).pc sj := by
    obtain ⟨sj,hsj,_⟩ := Frame5.good_stateU (J := fun _ _ => True)
      (fun g hg => thread_sound hp hg) hX get (fun _ f h => cleanj f (congrArg Event.kind h))
      ⟨control_tracked hp hX (g-laneOf L g+0) j hh,fun _ _ => trivial⟩
    exact ⟨sj,hsj,Frame5.event_pcU (fun g hg => thread_sound hp hg) hX get hsj cleanj⟩
  obtain ⟨sj,hsj,locj⟩ := stJ
  rcases cls with psh|st|soft|m1|m2|epi
  · obtain ⟨r1,o1,hev⟩ := Prologue.Export.psh_shape hp hX get cleanj psh
    have kind := congrArg Event.kind hev
    simp only [Kind.shfl.injEq] at kind
    rw [kind.2.1,hw]
  · exfalso
    obtain ⟨t,n2,rfl⟩ := (locj ▸ state_role sj).startup (by change p'<27; omega)
    change p'=t.site.pc at locj
    have site := startup_shfl t.site (by omega)
    have z : ((X.tr (g-laneOf L g+0)).take j).countP Execution.isShfl=0 :=
      startup_ordinal hp hX lenj (by simp [Startup.enterOf,site]) hsj
    omega
  · exfalso
    obtain ⟨w2,ent,d2,n2,hs2,pc2⟩ := at_site hp hX get cleanj soft.1 soft.2
    have o := shfl_ordinal hp hX lenj hs2 nuj
    have c2 : n2 .shfl=((X.tr (g-laneOf L g+0)).take j).countP Execution.isShfl := fcount hs2 _
    rw [hcta] at o
    have e3 := c2.trans ordj
    rw [e3] at o
    have := Nat.zero_le (Softmax.shflCount d2)
    omega
  · exfalso
    obtain ⟨w2,x2,r2,d2,n2,hs2,-⟩ := worker_event hp hX hf get cleanj
      (by change 2344<p'; omega) (by change p'<2557; omega) (by change p'≠2422; omega)
    have := worker_warp hp hX lenj hs2
    dsimp only at this
    omega
  · exfalso
    obtain ⟨w2,x2,r2,d2,n2,hs2,-⟩ := worker_event hp hX hf get cleanj
      (by change 2344<p'; omega) (by change p'<2557; omega) (by change p'≠2422; omega)
    have := worker_warp hp hX lenj hs2
    dsimp only at this
    omega
  · exfalso
    have hi := (reached_table hf hh nuj hsj).1
    obtain ⟨w2,ent,d2,n2,rfl⟩ := (locj ▸ state_role sj).epilogue (by change 2565≤p'; omega)
      (by change p'<2853; omega) hi
    have o := shfl_epilogue hp hX lenj hsj nuj
    have c2 : n2 .shfl=((X.tr (g-laneOf L g+0)).take j).countP Execution.isShfl := fcount hsj _
    rw [hcta] at o
    omega

end PTX.Kernels.InklingRelDecode.Proof.Export

end

/-! ## Common.RoleView.Dispatch -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Common.RoleView
open PTX PTX.Proof PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem at_dispatch {Q L m X g k p} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) {σ : (thread Q L g).D}
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some σ)) (hk : k < (X.tr g).length)
    (inv : (thread Q L g).inv σ) (hpc : (thread Q L g).pc σ = p)
    (h : 2333 ≤ p ∧ p ≤ 2338 ∨ p = 2557 ∨ p = 2558 ∨ 2853 ≤ p ∧ p ≤ 2854) :
    ∃ (w : Value) (x : BitVec 64) (d : Dispatch.D) (n : Cls → Nat),
      σ = (.inr ⟨.inl (.dispatch w x), .inl d⟩, n) ∧ d.site ≠ .loaderEntry ∧
        d.site ≠ .mmaEntry := by
  obtain ⟨s0, n⟩ := σ
  rcases s0 with st | ⟨r, s⟩
  · exfalso
    simp [T5.gatedExit_none] at inv
    change st.site.pc = p at hpc
    subst hpc
    obtain ⟨site, tm, x, w⟩ := st
    cases site <;> simp [Startup.enterOf, Startup.Site.pc] at inv h
  · rcases r with r | r
    · cases r with
      | prologue w =>
        exfalso
        rcases s with d | ⟨e, d | ⟨u, d⟩⟩
        · have := d.site.pc_range
          change d.site.pc = p at hpc
          omega
        · have := d.site.pc_range
          change d.site.pc = p at hpc
          rcases this with h' | h'
          · omega
          · rw [h'] at hpc; change 2565 = p at hpc; omega
        · change d.site.pc = p at hpc
          subst hpc
          generalize d.site = z at h
          revert h; cases z <;> repeat' first | decide +kernel | (rename_i j; revert j)
      | dispatch w x =>
        rcases s with d | ⟨r, d⟩
        · refine ⟨w, x, d, n, rfl, fun hd => ?_, fun hd => ?_⟩
          all_goals simp [workerEntry, hd] at inv
        · exfalso
          cases r with
          | loader r =>
            have hd : d.site ≠ .dispatch := fun hd => by simp [workerBack5, hd] at inv
            change d.site.pc = p at hpc
            subst hpc
            generalize d.site = z at h hd
            revert h hd; cases z <;> repeat' first | decide +kernel | (rename_i j; revert j)
          | mma r =>
            have hd : d.site ≠ .dispatch := fun hd => by simp [workerBack5, hd] at inv
            change d.site.pc = p at hpc
            subst hpc
            generalize d.site = z at h hd
            revert h hd; cases z <;> repeat' first | decide +kernel | (rename_i j; revert j)
    · exact (no_stub hp hX hk.le hs).elim

public section

theorem dispatch_block {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) (nu : NoUbBefore X g k)
    (hr : 2333 ≤ e.pc ∧ e.pc ≤ 2338 ∨ e.pc = 2557 ∨ e.pc = 2558 ∨ 2853 ≤ e.pc ∧ e.pc ≤ 2854)
    (hb : e.pc ∈ Lib.blockPcs)
    (hstep : ∀ d : Dispatch.D, d.site ≠ .loaderEntry → d.site ≠ .mmaEntry →
      d.site.pc = e.pc →
      ∃ d', Dispatch.next L g d e = some (some d') ∧
        d'.site ≠ .loaderEntry ∧ d'.site ≠ .mmaEntry ∧
        (isWarpAt d'.site.pc = true → (d.site.pc, d'.site.pc) ∈ Lib.pairs)) :
    Lib.BlockFacts (thread Q L) (CollAt Q L) X g k e := by
  obtain ⟨σ, hs, -⟩ := event_table hf hX hp he hu
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have inv := (reached_table hf (V5.Frame.lt_of_get hX he) nu hs).1
  obtain ⟨w, x, d, n, rfl, h1, h2⟩ := at_dispatch hp hX hs hk inv pc.symm hr
  have step := V5.Frame.stateAt_succ (C := thread Q L) (X := X) he
  rw [hs] at step
  change e.pc = d.site.pc at pc
  obtain ⟨d', hd', hne1, hne2, hw'⟩ := hstep d h1 h2 pc.symm
  have hen : workerEntry d' = none := by
    unfold workerEntry
    cases hsite : d'.site <;> simp [hsite] at hne1 hne2 ⊢
  change _ = ((Dispatch.next L g d e).map _ |>.map _ |>.map _) at step
  rw [hd'] at step
  simp only [Option.map_some] at step
  have en : (dispatchHead5 Q L g w x).enter (workerFrag5 Q L g w x) workerEntry
      d' = .inl d' := V5.SiteMachine.enter_none hen
  rw [en] at step
  exact Lib.BlockFacts.of_step hs (Lib.not_coll hb pc) step
    (fun h2 => pc ▸ hw' (collAt_iff_warp.mp h2))

theorem dispatch_read_fired {Q L m X g k a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g, k) = some ⟨2340, .rd a bs⟩) :
    128 ≤ g % L.block ∧
    ∃ (t : TState) (ins : Instr) (o : Option TState),
      kernel.code[2340]? = some ins ∧
      Fires 2340 (eventTmpl Assumptions.all L g t ins.op) ⟨2340, .rd a bs⟩ o ∧
      t.sub = 0 ∧ t.regs 536 = some (V5.Core.b32 (L.sharedBase + g % L.block / 32)) := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨s, hs, _⟩ := Frame5.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX he (by simp) ⟨control_tracked hp hX g k hg, fun _ _ => trivial⟩
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs (by simp)
  obtain ⟨w, x, r, n, rfl⟩ := (state_role s).dispatchRead pc.symm
  obtain ⟨low, rfl⟩ := worker_warp hp hX (List.getElem?_eq_some_iff.mp he).1.le hs
  obtain ⟨t, ins, o, ht, _, hc, fire⟩ := thread_fired hp hX he hs (by simp)
  obtain ⟨_, sub, _, _, _, _, _, _, reg⟩ : Ref.Dispatch.AtD (workerKeep5 Q L g w _) L g
    (BitVec.ofNat 64 (g % L.block / 32)).toNat ⟨.read, r⟩ t := ht
  rw [show Ref.Dispatch.regRoleAddr = 536 by kernel_rfl] at reg
  have room := hp.sharedRange
  unfold sharedBytes at room
  have high : g % L.block < 256 := by rw [hp.block]; omega
  have hx : (BitVec.ofNat 64 (g % L.block / 32)).toNat = g % L.block / 32 := by
    simp only [BitVec.toNat_ofNat]; omega
  rw [hx, Nat.mod_eq_of_lt (by omega)] at reg
  exact ⟨low, t, ins, o, hc, fire, sub, reg⟩

end

end PTX.Kernels.InklingRelDecode.Proof.Common.RoleView

end

/-! ## Common.RoleView.Epilogue -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Common.RoleView
open PTX PTX.Proof PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem epi_exit_shape {Q L m X g k} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (lane : g % L.block < 128) (hk : k ≤ (X.tr g).length) {s : (thread Q L g).D}
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some s)) (hpc : (thread Q L g).pc s = 2855) :
    ∃ w ent d n, s = epiState w ent d n ∧ d.site = Epilogue.Site.exit := by
  obtain ⟨σ, n⟩ := s
  rcases σ with ⟨st, tm, x, w⟩ | ⟨r, sub⟩
  · exfalso
    change st.pc = 2855 at hpc
    revert hpc
    cases st <;> first | decide | (rename_i r; cases r <;> decide)
  · rcases r with r | r
    · cases r with
      | prologue w =>
        rcases sub with s | ⟨e, s | ⟨⟨⟩, s⟩⟩
        · exfalso
          have range := s.site.pc_range
          change s.site.pc = 2855 at hpc
          omega
        · exfalso
          have range := s.site.pc_range
          change s.site.pc = 2855 at hpc
          rcases range with h | h
          · omega
          · rw [h] at hpc
            exact absurd hpc (by decide)
        · refine ⟨w, e, s, n, rfl, ?_⟩
          obtain ⟨site, v⟩ := s
          change site.pc = 2855 at hpc
          change site = Epilogue.Site.exit
          cases site <;> first | rfl | (exfalso; revert hpc; decide) |
            (simp only [Epilogue.Site.pc, Epilogue.storePc] at hpc; omega)
      | dispatch w x =>
        exfalso
        have := (worker_warp hp hX hk hs).1
        omega
    · exact (no_stub hp hX hk hs).elim

public section

def AtEpilogue (Q : Params) (L : Launch) (X : Execution) (g k : Nat)
    (ent : Epilogue.Control.Entry) (d : Epilogue.Control.D) : Prop :=
  ∃ w e n, ent = epiEntry e (g % L.block) ∧
    V5.Frame.stateAt (thread Q L) X g k = some (some (epiState w e d n))

theorem epilogue_block {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) (nu : NoUbBefore X g k)
    (hr : 2565 ≤ e.pc ∧ e.pc < 2853) (hb : e.pc ∈ Lib.blockPcs)
    (hstep : ∀ (ent : Epilogue.Control.Entry) (d : Epilogue.Control.D), d.site.pc = e.pc →
      ∃ d', Epilogue.Control.next ent L g d e = some (some d') ∧
        (isWarpAt d'.site.pc = true → (d.site.pc, d'.site.pc) ∈ Lib.pairs)) :
    Lib.BlockFacts (thread Q L) (CollAt Q L) X g k e := by
  obtain ⟨σ, hs, -⟩ := event_table hf hX hp he hu
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
  have inv := (reached_table hf (V5.Frame.lt_of_get hX he) nu hs).1
  obtain ⟨w, ent, d, n, rfl⟩ := (state_role σ).epilogue (by omega) (by omega) inv
  have step := V5.Frame.stateAt_succ (C := thread Q L) (X := X) he
  rw [hs] at step
  change e.pc = d.site.pc at pc
  obtain ⟨d', hd', hw⟩ := hstep (epiEntry ent (g % L.block)) d pc.symm
  change _ = ((Epilogue.Control.next (epiEntry ent (g % L.block)) L g d e).map _
    |>.map _ |>.map _ |>.map _) at step
  rw [hd'] at step
  simp only [Option.map_some] at step
  exact Lib.BlockFacts.of_step hs (Lib.not_coll hb pc) step
    (fun h2 => pc ▸ hw (collAt_iff_warp.mp h2))

theorem epilogue_final_first {Q L m X g k obj p ok ac sc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (get : X.get (g, k) = some ⟨2565, .wait obj p ok ac sc⟩)
    (honly : ∀ s : Epilogue.Site, s ≠ .wait → s.pc ≠ 2565) :
    V5.pollRound 2565 ((X.tr g).take k) = 0 := by
  have wait_rank : ∀ {k' obj' p' ok' ac' sc'},
      X.get (g, k') = some ⟨2565, .wait obj' p' ok' ac' sc'⟩ →
      ∃ d, V5.Frame.stateAt (thread Q L) X g k' = some (some d) ∧ threadRank d = 75 := by
    intro k' obj' p' ok' ac' sc' get'
    have hg := lt_of_get hX get'
    obtain ⟨s, hs, _⟩ := good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
      hX get' (by simp) ⟨control_tracked hp hX g k' hg, fun _ _ => trivial⟩
    have pc := event_pcU (fun g hg => thread_sound hp hg) hX get' hs (by simp)
    have inv := (reached_table hf hg (noUbBefore_of_get hX get') hs).1
    obtain ⟨w, ent, d, n, rfl⟩ := (pc ▸ state_role s).epilogue (by decide : 2565 ≤ 2565)
      (by decide : 2565 < 2853) inv
    obtain ⟨site, v⟩ := d
    have eq : site = .wait := by
      by_contra ne
      exact honly _ ne pc.symm
    subst site
    exact ⟨_, hs, rfl⟩
  obtain ⟨d, hs, rank⟩ := wait_rank get
  apply no_earlier_at_rank hp hX hf words get hs rank
  rintro j ⟨pc, kd⟩ first use
  cases kd <;> simp [V5.okPollAt] at use
  rename_i l q ok' ac' sc'
  cases ok' <;> simp at use
  subst pc
  exact ⟨rfl, wait_rank first⟩

theorem epilogue_occ_view {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (he : Occurs L X g k ev)
    (nu : ∀ f, ev.kind ≠ .ub f) (lo : 2565 ≤ ev.pc) (hi : ev.pc < 2853) :
    ∃ (ent : Epilogue.Control.Entry) (d : Epilogue.Control.D) (t : TState) (ins : Instr)
      (u : Option TState),
      Ref.Epilogue.AtD ent L g d t ∧ ev.pc = d.site.pc ∧
      kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) ev u := by
  obtain ⟨ent, d, t, ins, u, ht, eq, hc, fire⟩ := epilogue_occ hp hX hf he nu lo hi
  exact ⟨ent, d, t, ins, u, ht, eq, hc, fire⟩

theorem atEpilogue_of_pc {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (get : X.get (g, k) = some ev)
    (clean : ∀ f, ev.kind ≠ .ub f) (lo : 2565 ≤ ev.pc) (hi : ev.pc < 2853) :
    ∃ ent d, AtEpilogue Q L X g k ent d ∧ ev.pc = d.site.pc := by
  obtain ⟨s, hs, _⟩ := Frame5.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX get (fun _ f h => clean f (congrArg Event.kind h))
    ⟨control_tracked hp hX g k (V5.Frame.lt_of_get hX get), fun _ _ => trivial⟩
  obtain ⟨_, _, _, _, inv, _, fire⟩ := Frame5.fired_siteU (fun g hg => thread_sound hp hg) hX get hs
    clean
  have pc := EventFrame.fires_source_pc fire
  obtain ⟨w, ent, d, n, rfl⟩ := (pc ▸ state_role s).epilogue lo hi inv
  exact ⟨epiEntry ent (g % L.block), d, ⟨w, ent, n, rfl, hs⟩, pc⟩

theorem atEpilogue_prev {Q L X g k ent d}
    (hk : k ≤ (X.tr g).length) (hd : d ≠ ({} : Epilogue.Control.D))
    (hat : AtEpilogue Q L X g k ent d) :
    ∃ u old ev, u + 1 = k ∧ AtEpilogue Q L X g u ent old ∧ X.get (g, u) = some ev ∧
      Epilogue.Control.next ent L g old ev = some (some d) := by
  obtain ⟨w, e, n, rfl, hs⟩ := hat
  obtain ⟨u, old, cnt, ev, eq, live, get, mv⟩ := epi_prev hk hd hs
  exact ⟨u, old, ev, eq, ⟨w, e, cnt, rfl, live⟩, get, mv⟩

theorem atEpilogue_fired {Q L m X g k ent d ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (hat : AtEpilogue Q L X g k ent d) (get : X.get (g, k) = some ev)
    (clean : ∀ f, ev.kind ≠ .ub f) :
    ev.pc = d.site.pc ∧
    ∃ (t : TState) (ins : Instr) (o : Option TState),
      t.sub = 0 ∧ kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) ev o := by
  obtain ⟨w, e, n, -, hs⟩ := hat
  have hpc := event_pcU (fun g h => thread_sound hp h) hX get hs clean
  obtain ⟨t, ins, o, ht, -, hc, hf⟩ :=
    Frame5.fired_siteU (fun g h => thread_sound hp h) hX get hs clean
  exact ⟨hpc, t, ins, o, ht.2.1, hc, hf⟩

theorem epilogue_next_wait_time {Q L m X g l q ok ac sc} (hp : Pre Q L m) (hf : Follow Q L X)
    (hn : NextEv L kernel Assumptions.all m X g ⟨2565, .wait l q ok ac sc⟩) :
    ∃ d : Epilogue.Control.D, 2565 = d.site.pc ∧
      V5.Progress.threadTime (scheduleV Q L) X g = Epilogue.time d := by
  obtain ⟨s, hs, inv, pc, _⟩ := next_state hp hf hn (fun _ => nofun)
  change 2565 = _ at pc
  obtain ⟨w, ent, d, n, rfl⟩ := (pc ▸ state_role s).epilogue (by decide : 2565 ≤ 2565)
    (by decide) inv.1
  exact ⟨d, pc, epilogue_end hs⟩

theorem atEpilogue_exit_valid {Q L m X g k pc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hg : g < L.threads)
    (lane : g % L.block < 128) (valid : Lib.QRowValid Q L (g / L.block) (Lib.rowM (g % L.block)))
    (he : X.get (g, k) = some ⟨pc, .exit⟩) :
    pc = 2855 ∧ ∃ ent d, AtEpilogue Q L X g k ent d ∧ d.site = .exit ∧ ent.valid = true := by
  obtain ⟨s, hs, -⟩ := Frame5.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX he (fun _ _ h => by cases h) ⟨control_tracked hp hX g k hg, fun _ _ => trivial⟩
  obtain ⟨t, ins, o, -, -, hins, hf⟩ := Frame5.fired_siteU (fun g hg => thread_sound hp hg) hX he hs
    (fun _ => nofun)
  have ret := Lib.ret_pc' hins hf rfl
  have hpc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs (fun _ => nofun)
  have p2855 : (thread Q L g).pc s = 2855 := by simpa [Lib.retPcs] using ret
  obtain rfl : pc = 2855 := hpc.trans p2855
  have hkx : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  obtain ⟨w, ent, d, n, rfl, hsite⟩ := epi_exit_shape hp hX lane hkx hs p2855
  have nums := reached_numbers hp hX hg hkx hs
  have hv : (epiEntry ent (g % L.block)).valid = true := by
    obtain ⟨-, -, hq⟩ := nums
    have h10 := hp.qLenLe _ (Lib.coordinate_bounds hp hg).2.2
    obtain ⟨h60, htok⟩ := valid
    have e1 : Softmax.Control.row (g % L.block) = Lib.rowM (g % L.block) := Lib.rowM_eq _
    have e2 : Softmax.Control.token (g % L.block) = Lib.tokM (g % L.block) := Lib.tokOf_eq _
    simp only [epiEntry, Softmax.Control.validRow, Softmax.Control.tokenFits, e1, e2, hq,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h60, htok, by omega⟩
  exact ⟨rfl, epiEntry ent (g % L.block), d, ⟨w, ent, n, rfl, hs⟩, hsite, hv⟩

end

end PTX.Kernels.InklingRelDecode.Proof.Common.RoleView

end

/-! ## Common.RoleView.Prologue -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Common.RoleView
open PTX.V5.Core (b32)
open PTX PTX.Proof PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem pro_role_at {Q L m X g k} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) {σ : (thread Q L g).D}
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some σ)) (hk : k < (X.tr g).length)
    (inv : (thread Q L g).inv σ) (hr : 27 ≤ ((thread Q L g).pc σ) ∧ (thread Q L g).pc σ < 574) :
    ∃ w s n, σ = proState w s n := by
  by_cases h27 : (thread Q L g).pc σ = 27
  · obtain ⟨s0, n⟩ := σ
    rcases s0 with st | ⟨r, s⟩
    · exfalso
      simp [T5.gatedExit_none] at inv
      change st.site.pc = 27 at h27
      obtain ⟨site, tm, x, w⟩ := st
      cases site <;> simp [Startup.enterOf, Startup.Site.pc] at inv h27
    · rcases r with r | r
      · cases r with
        | prologue w =>
          rcases s with d | ⟨e, d | ⟨u, d⟩⟩
          · exact ⟨w, d, n, rfl⟩
          · exfalso
            have := d.site.pc_range
            change d.site.pc = 27 at h27
            rcases this with h' | h'
            · omega
            · rw [h'] at h27; revert h27; decide
          · exfalso
            have := d.site.pc_range
            change d.site.pc = 27 at h27
            omega
        | dispatch w x =>
          exfalso
          rcases s with ⟨d, i⟩ | ⟨r, d⟩
          · change d.pc = 27 at h27
            revert h27; cases d <;> decide
          · cases r <;> change d.site.pc = 27 at h27 <;> generalize d.site = z at h27 <;>
              revert h27 <;> cases z <;> repeat' first | decide +kernel | (rename_i j; revert j)
      · exact (no_stub hp hX hk.le hs).elim
  · exact (state_role σ).prologue (by omega) hr.2

public section

def AtPrologue (Q : Params) (L : Launch) (X : Execution) (g k : Nat)
    (w : Value) (d : Prologue.Control.D) : Prop :=
  ∃ n, V5.Frame.stateAt (thread Q L) X g k = some (some (proState w d n))

@[expose] def proTraceCounts (L : Launch) (g : Nat) (es : List Event) : Prologue.Counts :=
  let l := fun b => MbarRow.loc L g (Iface.kvReady b)
  ⟨fun p => es.countP (fun e => e.pc == p),
   fun p => es.countP (fun e => e.pc == p && match e.kind with
     | .elect _ _ lead => lead == laneOf L g | _ => false),
   fun b => es.countP (V5.arrivesOn (l b)),
   fun b => es.countP (V5.Domain.issuesTo (l b)),
   fun i => es.countP (fun e => match e.kind with | .bar j _ _ => j == i | _ => false)⟩

private theorem proTraceCounts_eq (L : Launch) (g : Nat) (es : List Event) :
    proCounts L g (fun c => es.countP (cls c)) = proTraceCounts L g es := by
  unfold proCounts proTraceCounts
  congr 1

/-- The prologue state that fires an occurring event, with the history of its trace prefix:
the concrete state is `Ref.Prologue.AtD`. -/
theorem prologue_occ_view5 {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (he : Occurs L X g k ev)
    (hu : ∀ f, ev.kind ≠ .ub f) (lo : 27 < ev.pc) (hi : ev.pc < 574) :
    ∃ (w : Value) (d : Prologue.Control.D) (t : TState) (ins : Instr) (u : Option TState),
      Ref.Prologue.AtD Q L g w d t ∧
      Prologue.Control.Inv (g % L.block) d ∧ ev.pc = d.site.pc ∧
      kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) ev u ∧ g % L.block < 128 ∧
      Prologue.History Q L g d (proTraceCounts L g ((X.tr g).take k)) := by
  obtain ⟨w, d, t, ins, u, hat, inv, pc, hc, fire, lane, hist⟩ :=
    prologue_occ5 hp hX hf he hu lo hi
  rw [proTraceCounts_eq] at hist
  exact ⟨w, d, t, ins, u, hat, inv, pc, hc, fire, lane, hist⟩

/-- `prologue_occ_view5` for a recorded event. -/
theorem prologue_event_view5 {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (he : X.get (g, k) = some ev)
    (hu : ∀ f, ev.kind ≠ .ub f) (lo : 27 < ev.pc) (hi : ev.pc < 574) :
    ∃ (w : Value) (d : Prologue.Control.D) (t : TState) (ins : Instr) (u : Option TState),
      Ref.Prologue.AtD Q L g w d t ∧
      Prologue.Control.Inv (g % L.block) d ∧ ev.pc = d.site.pc ∧
      kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) ev u ∧ g % L.block < 128 ∧
      Prologue.History Q L g d (proTraceCounts L g ((X.tr g).take k)) :=
  prologue_occ_view5 hp hX hf (.inl he) hu lo hi

theorem atPrologue_of_pc {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g, k) = some ev)
    (hu : ∀ f, ev.kind ≠ .ub f) (lo : 27 < ev.pc) (hi : ev.pc < 574) :
    ∃ (w : Value) (d : Prologue.Control.D), AtPrologue Q L X g k w d ∧ ev.pc = d.site.pc := by
  have hg := lt_of_get hX he
  obtain ⟨st, hs, _⟩ := good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX he (fun _ f eq => hu f (congrArg Event.kind eq))
    ⟨control_tracked hp hX g k hg, fun _ _ => trivial⟩
  have pc := event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
  obtain ⟨w, d, n, rfl⟩ := (pc ▸ state_role st).prologue lo hi
  exact ⟨w, d, ⟨n, hs⟩, pc⟩

theorem atPrologue_prev {Q L g X w k d} (hk : k ≤ (X.tr g).length)
    (later : d ≠ ({} : Prologue.Control.D)) (hs : AtPrologue Q L X g k w d) :
    ∃ u old ev, u + 1 = k ∧ AtPrologue Q L X g u w old ∧ X.get (g, u) = some ev ∧
      Prologue.Control.next Q L g old ev = some (some d) := by
  obtain ⟨n, hst⟩ := hs
  obtain ⟨u, old, cnt, ev, eq, prev, get, step⟩ := pro_prev hk later hst
  exact ⟨u, old, ev, eq, ⟨cnt, prev⟩, get, step⟩

/-- The native concrete state at a prologue event: `Ref.Prologue.AtD` (entry contract, frame
and the registers of `Ref.Prologue.Regs`). -/
theorem atPrologue_fired5 {Q L m X g k w d ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (hs : AtPrologue Q L X g k w d) (he : X.get (g, k) = some ev) (hu : ∀ f, ev.kind ≠ .ub f) :
    ev.pc = d.site.pc ∧
    ∃ (t : TState) (ins : Instr) (o : Option TState),
      Ref.Prologue.AtD Q L g w d t ∧
      kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) ev o := by
  obtain ⟨n, hst⟩ := hs
  have pc := event_pcU (fun g hg => thread_sound hp hg) hX he hst hu
  obtain ⟨t, ins, o, hat, _, hc, fire⟩ := thread_fired hp hX he hst hu
  exact ⟨pc, t, ins, o, hat, hc, fire⟩

/-- **The published pair from the native concrete state**: at the two substeps of the shared
vector store (pc 571) the store writes the preload count (`%r493`) and the iteration count
(`%r487`), the registers `Ref.Prologue.Preload` and `Ref.Prologue.Request` name. -/
theorem pair_store5 {Q L g w d t u m e} (hp : Pre Q L m) (hg : g < L.threads)
    (j : Fin 2) (site : d.site = .st9 j) (ht : Ref.Prologue.AtD Q L g w d t)
    (known : Prologue.Known Q ((L.ctaidOf (g / L.block)).get .z) d)
    {ins : Instr} (hc : kernel.code[571]? = some ins)
    (hf : Fires 571 (eventTmpl Assumptions.all L g t ins.op) e (some u)) :
    e = ⟨571, .wr (Lib.wordAcc ⟨.shared, g / L.block, L.sharedBase + 212992 + 4 * j.val⟩ j.val)
      (b32 (Prologue.publishValue Q L (g / L.block) j)).toBytes⟩ := by
  obtain ⟨_, -, sub, -, -, -, -, hr⟩ := ht
  have sub : t.sub = j.val := by
    change t.sub = Prologue.Site.sub d.site at sub
    rw [site] at sub
    exact sub
  unfold Ref.Prologue.Regs at hr
  rw [site] at hr
  obtain ⟨-, req, -, pre, -⟩ := hr
  have r487 := req.2.2.2.2.2.2.2.2.1
  have r493 := pre.2.1
  rw [Ref.Prologue.rLimit] at r487
  rw [Ref.Prologue.rN3] at r493
  let reg := fun i : Fin 2 => if i = 0 then 493 else 487
  have read : t.regs (reg j) = some (Prologue.Control.valueOf Q L g w d (reg j)) := by
    fin_cases j
    · exact r493
    · exact r487
  have later : 41 < d.site.pc := by rw [site]; change 41 < 571; decide
  have val : Prologue.Control.valueOf Q L g w d (reg j) =
      b32 (Prologue.publishValue Q L (g / L.block) j) := by
    fin_cases j
    · apply congrArg b32
      exact Prologue.preload_count hp hg (known.first (by omega)) (known.last (by omega))
        (known.seq later)
    · exact Prologue.published_iters hp hg (known.seq later)
  have op : ([Opnd.reg 493, .reg 487] : List Opnd)[j.val]? = some (.reg (reg j)) := by
    fin_cases j <;> rfl
  let v := b32 (Prologue.publishValue Q L (g / L.block) j)
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard1.code_store_9)
  change Fires 571 (eventTmpl Assumptions.all L g t
    (.mem (Lib.symStore 2 212992 [.reg 493, .reg 487]))) e (some u) at hf
  generalize Assumptions.all = A at hf
  have get := Lib.fires_st_sym (A := A) (L := L) (g := g)
    (pc := 571) (e := e) (u := u) (op := .mem (Lib.symStore 2 212992 [.reg 493, .reg 487]))
    (vec := 2) (off := 212992) (srcs := [.reg 493, .reg 487]) (t := t) rfl (by decide) sub op
    (v := v) (by simp [readValue, readReg, read, val, v, pure, Except.pure]) rfl
    (Or.inr (Or.inl rfl))
  generalize eventTmpl A L g t (.mem (Lib.symStore 2 212992 [.reg 493, .reg 487])) = tpl
    at hf get
  obtain ⟨v', hv, eq⟩ := get (by assumption)
  rw [storeValue_of_bytes (by rfl)] at hv
  cases hv
  have bound := hp.sharedRange
  change L.sharedBase + 213340 ≤ 2^18 at bound
  change e = ⟨571, .wr (Lib.wordAcc ⟨.shared, g / L.block,
    (L.sharedBase + 212992) % 2^32 + 4 * j.val⟩ j.val) v.toBytes⟩ at eq
  rw [Nat.mod_eq_of_lt (show L.sharedBase + 212992 < 2^32 by omega)] at eq
  exact eq

theorem atPrologue_known {Q L m X g k w d} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hk : k ≤ (X.tr g).length)
    (hs : AtPrologue Q L X g k w d) :
    Prologue.Known Q ((L.ctaidOf (g / L.block)).get .z) d := by
  obtain ⟨n, hst⟩ := hs
  exact pro_known hp hX hk hst

theorem atPrologue_history {Q L m X g k w d} (_hp : Pre Q L m)
    (_hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hg : g < L.threads)
    (nu : NoUbBefore X g k) (hs : AtPrologue Q L X g k w d) :
    g % L.block < 128 ∧ Prologue.History Q L g d (proTraceCounts L g ((X.tr g).take k)) := by
  obtain ⟨n, hst⟩ := hs
  obtain ⟨warp, hist⟩ := (reached_table hf hg nu hst).2
  have eq : n = fun c => ((X.tr g).take k).countP (cls c) := funext (fcount hst)
  rw [eq, proTraceCounts_eq] at hist
  exact ⟨warp, hist⟩

theorem atPrologue_bar0_ge2 {Q L m X g k w d e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g, k) = some e) (clean : ∀ f, e.kind ≠ .ub f)
    (hs : AtPrologue Q L X g k w d) :
    2 ≤ ((X.tr g).take k).countP (Execution.isBarId 0) := by
  by_contra! lt
  have hlt : c0 X g k ≤ 1 := by change c0 X g k < 2 at lt; omega
  obtain ⟨_, _, earlyState, _⟩ := early_at hp hX he (fun f bad => clean f (by
    cases e; cases bad; rfl)) hlt
  obtain ⟨_, hst⟩ := hs
  rw [hst] at earlyState
  cases earlyState

theorem atPrologue_later_measure {Q L m X g j k e w1 w2 d1 d2} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (first : X.get (g, j) = some e) (ec : e.counts)
    (h1 : AtPrologue Q L X g j w1 d1) (h2 : AtPrologue Q L X g k w2 d2)
    (hlt : j < k) (hle : k ≤ (X.tr g).length) :
    Prologue.measure d2 < Prologue.measure d1 := by
  obtain ⟨n1, hs1⟩ := h1
  obtain ⟨n2, hs2⟩ := h2
  have lr := later_rank hp hX hf words first ec hs1 hlt hle hs2
  change 75 + softMaxRank + Prologue.measure d2 < 75 + softMaxRank + Prologue.measure d1 at lr
  omega

theorem prologue_block {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) (nu : NoUbBefore X g k)
    (hr : 27 ≤ e.pc ∧ e.pc < 574) (hb : e.pc ∈ Lib.blockPcs)
    (hstep : ∀ d : Prologue.Control.D, d.site ≠ .exit → d.site.pc = e.pc →
      ∃ d', Prologue.Control.next Q L g d e = some (some d') ∧
        (isWarpAt d'.site.pc = true → (d.site.pc, d'.site.pc) ∈ Lib.pairs)) :
    Lib.BlockFacts (thread Q L) (CollAt Q L) X g k e := by
  obtain ⟨σ, hs, -⟩ := event_table hf hX hp he hu
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have inv := (reached_table hf (V5.Frame.lt_of_get hX he) nu hs).1
  obtain ⟨w, d, n, rfl⟩ := pro_role_at hp hX hs hk inv (by rw [← pc]; exact hr)
  have hx : d.site ≠ .exit := fun h => by
    simp [dataExit5, h] at inv
  have step := V5.Frame.stateAt_succ (C := thread Q L) (X := X) he
  rw [hs] at step
  change e.pc = d.site.pc at pc
  obtain ⟨d', hd', hw⟩ := hstep d hx pc.symm
  change _ = ((Prologue.Control.next Q L g d e).map _ |>.map _ |>.map _) at step
  rw [hd'] at step
  simp only [Option.map_some] at step
  by_cases hxd : d'.site = .exit
  · have en := V5.SiteMachine.enter_some (P := Ref.Prologue.machine Q L g w)
      (R := fun e => softCode5 e L g) (exit := dataExit5 Q L g w) (d := d')
      (i := dataEntry5 Q L g w d') (by simp [dataExit5, hxd])
    rw [en] at step
    exact Lib.BlockFacts.of_step hs (Lib.not_coll hb pc) step
      (fun h2 => absurd (collAt_iff_warp.mp h2)
        (by show ¬ isWarpAt (Softmax.Site.pc (({} : Softmax.Control.D).site)) = true
            decide +kernel))
  · have en : (Ref.Prologue.machine Q L g w).enter (fun e => softCode5 e L g)
        (dataExit5 Q L g w) d' = .inl d' := V5.SiteMachine.enter_none (by simp [dataExit5, hxd])
    rw [en] at step
    exact Lib.BlockFacts.of_step hs (Lib.not_coll hb pc) step
      (fun h2 => pc ▸ hw (collAt_iff_warp.mp h2))

theorem prologue_preload_ordinal_bound {Q L m X g k pc cnt} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (get : X.IsBarrier (g, k) 0 cnt pc)
    (lo : 180 ≤ pc) (hi : pc < 574) :
    ((X.tr g).take k).countP (Execution.isBarId 0) ≤
      3 + 5 * Iface.preloadCount Q L (g / L.block) := by
  change X.get (g, k) = some ⟨pc, .bar 0 cnt .sync⟩ at get
  have hg := lt_of_get hX get
  obtain ⟨s, hs, _⟩ := good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX get (by simp) ⟨control_tracked hp hX g k hg, fun _ _ => trivial⟩
  have pos := event_pcU (fun g hg => thread_sound hp hg) hX get hs (by simp)
  change pc = _ at pos
  obtain ⟨w, d, n, rfl⟩ := (pos ▸ state_role s).prologue (by omega) hi
  change pc = d.site.pc at pos
  have len := (List.getElem?_eq_some_iff.mp get).1.le
  have nu := noUbBefore_of_get hX get
  have before := preload_ordinal hp hX len hs nu
  have hist := (data_reference hp hX len hs (prefix_ub_zero hs nu)).1
  have cap := Prologue.preload_count hp hg (hist.known.first (by omega))
    (hist.known.last (by omega)) (hist.known.seq (by omega))
  have upper (p : Nat) (st : Prologue.Site) (gate : ∀ b, st.block = some b → b.val < p) :
      Prologue.preloadPosition p st ≤ 3 + 5 * p := by
    cases st
    all_goals try exact Nat.le_refl _
    all_goals try exact (by change 2 ≤ _; omega)
    all_goals have lt := gate _ rfl
    all_goals first
      | (rename_i b j; fin_cases j <;> simp [Prologue.preloadPosition] <;> omega)
      | (simp [Prologue.preloadPosition]; omega)
  have le := upper (Iface.preloadCount Q L (g / L.block)) d.site (fun b block => by
    rw [← cap]
    exact lt_min b.isLt (hist.block b block))
  have count : n (.bar 0) = _ := (fcount hs (.bar 0)).trans (by rw [cls_bar0])
  exact count ▸ before ▸ le

end

end PTX.Kernels.InklingRelDecode.Proof.Common.RoleView

end

/-! ## Common.RoleView.Startup -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Common.RoleView
open PTX PTX.Proof PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem cls_bar (i : Nat) : cls (.bar i) = Execution.isBarId i := by
  funext e
  obtain ⟨pc, k⟩ := e
  cases k <;> rfl

public section

def AtStartup (Q : Params) (L : Launch) (X : Execution) (g k : Nat) (d : Startup.D) : Prop :=
  ∃ c, V5.Frame.stateAt (thread Q L) X g k = some (some (.inl d, c))

theorem startup_ev_of_lt27 {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g, k) = some e)
    (hu : ∀ f, e.kind ≠ .ub f) (hlt : e.pc < 27) :
    ∃ d : Startup.D, AtStartup Q L X g k d ∧ e.pc = d.site.pc ∧ Startup.Ev L g d e := by
  obtain ⟨s, hs, _⟩ := Frame5.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX he (fun _ f h => hu f (congrArg Event.kind h))
    ⟨control_tracked hp hX g k (V5.Frame.lt_of_get hX he), fun _ _ => trivial⟩
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
  obtain ⟨d, n, rfl⟩ := (pc ▸ state_role s).startup hlt
  exact ⟨d, ⟨n, hs⟩, pc, start_ev hp hX he hs hu⟩

theorem atStartup_active {Q L m X g k e d} (_hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hat : AtStartup Q L X g k d) :
    ∀ r, d.site ≠ .enter r := by
  obtain ⟨n, hs⟩ := hat
  have hi := (reached_table hf (V5.Frame.lt_of_get hX he) (Frame5.noUbBefore_of_get hX he) hs).1
  have hnone := T5.gatedExit_none.mp hi.2
  intro r hr
  simp [Startup.enterOf, hr] at hnone

theorem fired_site_of_get {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g, k) = some e)
    (hu : ∀ f, e.kind ≠ .ub f) :
    ∃ (t : TState) (ins : Instr) (o : Option TState), kernel.code[e.pc]? = some ins ∧
      Fires e.pc (eventTmpl Assumptions.all L g t ins.op) e o := by
  obtain ⟨s, hs, _⟩ := Frame5.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX he (fun _ f h => hu f (congrArg Event.kind h))
    ⟨control_tracked hp hX g k (V5.Frame.lt_of_get hX he), fun _ _ => trivial⟩
  have pcm := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
  obtain ⟨t, ins, o, _, _, hc, fire⟩ := Frame5.fired_siteU (fun g h => thread_sound hp h) hX he hs
      hu
  rw [← pcm] at hc fire
  exact ⟨t, ins, o, hc, fire⟩

theorem atStartup_succ {Q L X g k e d d'} (he : X.get (g, k) = some e)
    (hat : AtStartup Q L X g k d)
    (hstep : Startup.succ L g d e = some (some d'))
    (hne : ∀ r, d'.site ≠ .enter r) :
    AtStartup Q L X g (k + 1) d' := by
  obtain ⟨c, hs⟩ := hat
  have hnone : Startup.enterOf d' = none := by
    obtain ⟨site, tm, x, w⟩ := d'
    cases site <;> first | rfl | exact absurd rfl (hne _)
  have hsucc := V5.Frame.stateAt_succ (C := thread Q L) (X := X) (show (X.tr g)[k]? = some e from
      he)
  rw [hs] at hsucc
  exact ⟨_, hsucc.trans (to_state hstep hnone)⟩

theorem atStartup_ev {Q L m X g k e d} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g, k) = some e)
    (hat : AtStartup Q L X g k d) (hu : ∀ f, e.kind ≠ .ub f) :
    Startup.Ev L g d e := by
  obtain ⟨_, hs⟩ := hat
  exact start_ev hp hX he hs hu

theorem atStartup_occurs_pc {Q L m X g k ev d} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hat : AtStartup Q L X g k d) (hn : Occurs L X g k ev) (hu : ∀ f, ev.kind ≠ .ub f) :
    ev.pc = d.site.pc := by
  obtain ⟨_, hs⟩ := hat
  obtain ⟨s, hs', hpc, -⟩ := hn.site hp hX hf hu
  rw [hs] at hs'
  obtain rfl := Option.some.inj (Option.some.inj hs')
  exact hpc

theorem atStartup_time_allocWr {Q L X g d} (hat : AtStartup Q L X g (X.tr g).length d)
    (h : d.site = .allocWr) : V5.Progress.threadTime (scheduleV Q L) X g = 4 := by
  obtain ⟨c, hs⟩ := hat
  rw [end_time hs, (siteTime_startup d c).2.1 h]

theorem atStartup_time_bar0 {Q L X g d} (hat : AtStartup Q L X g (X.tr g).length d)
    (h : d.site = .bar0) : V5.Progress.threadTime (scheduleV Q L) X g = 10 := by
  obtain ⟨c, hs⟩ := hat
  rw [end_time hs, (siteTime_startup d c).2.2 h]

theorem startup_block {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) (nu : NoUbBefore X g k)
    (hr : e.pc < 27) (hb : e.pc ∈ Lib.blockPcs)
    (hstep : ∀ s : Startup.D, (∀ r, s.site ≠ .enter r) → s.site.pc = e.pc →
      ∃ s', Startup.succ L g s e = some (some s') ∧ (∀ r, s'.site ≠ .enter r) ∧
        (isWarpAt s'.site.pc = true → (s.site.pc, s'.site.pc) ∈ Lib.pairs)) :
    Lib.BlockFacts (thread Q L) (CollAt Q L) X g k e := by
  obtain ⟨σ, hs, -⟩ := event_table hf hX hp he hu
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
  obtain ⟨s, n, rfl⟩ := (state_role σ).startup (by omega)
  have inv := (reached_table hf (V5.Frame.lt_of_get hX he) nu hs).1
  have hne : ∀ r, s.site ≠ .enter r := fun r h => by
    have := inv
    simp [T5.gatedExit_none] at this
    simp [Startup.enterOf, h] at this
  have step := V5.Frame.stateAt_succ (C := thread Q L) (X := X) he
  rw [hs] at step
  change e.pc = s.site.pc at pc
  obtain ⟨s', hs', hne', hw⟩ := hstep s hne pc.symm
  have en0 : Startup.enterOf s' = none := by
    obtain ⟨site, tm', x', w'⟩ := s'
    cases site <;> first | rfl | exact absurd rfl (hne' _)
  have en : (Ref.Startup.machine Q L g).toDeferred.enter (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s' = .inl s' :=
    V5.SiteMachine.enter_none (T5.gatedExit_none.mpr en0)
  change _ = ((Startup.succ L g s e).map (Option.map _)).map _ at step
  rw [hs'] at step
  simp only [Option.map_some, en] at step
  exact Lib.BlockFacts.of_step hs (Lib.not_coll hb pc) step
    (fun h2 => pc ▸ hw (collAt_iff_warp.mp h2))

theorem startup_bars_shfl {Q L m X z} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (nu : NoUbBefore X z (X.tr z).length)
    (hat : Lib.StateAt (thread Q L) X z (X.tr z).length fun σ =>
      (thread Q L z).pc σ = 17) : (X.tr z).countP (Execution.isBarId 0) = 2 := by
  obtain ⟨σ, hs, h17⟩ := hat
  obtain ⟨s, n, rfl⟩ := (state_role σ).startup (by omega)
  have c := (startup_counts hp hX le_rfl hs nu).first
  have h := fcount hs (.bar 0)
  rw [List.take_length, cls_bar] at h
  have hsite : s.site = .shfl := by
    change s.site.pc = 17 at h17
    obtain ⟨site, tm, x, w⟩ := s
    cases site
    case shfl => rfl
    case enter r => cases r <;> simp [Startup.Site.pc, Startup.Entry.pc] at h17
    all_goals exact absurd h17 (by simp only [Startup.Site.pc]; decide)
  rw [hsite] at c
  exact h.symm.trans c

theorem startup_noUb_early {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (base : Iface.BaseRead L X)
    (hg : g < L.threads) (he : X.get (g, k) = some e)
    (early : ∀ j ≤ k, ∀ e', X.get (g, j) = some e' → e'.pc < 27) (f : Fault) :
    e.kind ≠ .ub f := by
  have nu := Frame5.noUbBefore_of_get hX he
  refine lane_noUb hp hX hf base hg he (Rest := fun _ => False) ?_ ?_ (fun _ _ _ h => h.elim)
    (fun _ _ _ h => h.elim) (fun _ _ _ h => h.elim) f
  case refine_2 =>
    intro σ _ hpc
    exact Or.inl ((state_role σ).startup (by rw [← hpc]; exact early k le_rfl e he))
  intro j d hj hd
  left
  have hk' : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hj' : j < (X.tr g).length := by omega
  obtain ⟨ej, hej⟩ : ∃ ej, X.get (g, j) = some ej := ⟨_, List.getElem?_eq_getElem hj'⟩
  have hu : ∀ f, ej.kind ≠ .ub f := fun f => nu j hj ej hej f
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX hej hd hu
  have lt := early j hj.le ej hej
  exact (state_role d).startup (by rw [← pc]; exact lt)

end

end PTX.Kernels.InklingRelDecode.Proof.Common.RoleView

end

/-! ## Common.RoleView.Loader -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Common.RoleView
open PTX PTX.Proof PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem mma_not_loader_pc (s : Mma.Site) : ¬ (2344 ≤ s.pc ∧ s.pc < 2422) := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem loader_at2344 {Q L m X g k} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) {σ : (thread Q L g).D}
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some σ)) (hk : k < (X.tr g).length)
    (inv : (thread Q L g).inv σ) (h : (thread Q L g).pc σ = 2344) :
    ∃ w x r d n, σ = workerState w x (.loader r) d n ∧ d.site ≠ .dispatch := by
  obtain ⟨s0, n⟩ := σ
  rcases s0 with st | ⟨r, s⟩
  · exfalso
    simp [T5.gatedExit_none] at inv
    change st.site.pc = 2344 at h
    obtain ⟨site, tm, x, w⟩ := st
    cases site <;> simp [Startup.enterOf, Startup.Site.pc] at inv h
  · rcases r with r | r
    · cases r with
      | prologue w =>
        exfalso
        rcases s with d | ⟨e, d | ⟨u, d⟩⟩
        · have := d.site.pc_range
          change d.site.pc = 2344 at h
          omega
        · have := d.site.pc_range
          change d.site.pc = 2344 at h
          rcases this with h' | h'
          · omega
          · rw [h'] at h; revert h; decide
        · have := d.site.pc_range
          change d.site.pc = 2344 at h
          omega
      | dispatch w x =>
        rcases s with ⟨d, i⟩ | ⟨r, d⟩
        · exfalso
          have := inv
          simp [workerEntry] at this
          change d.pc = 2344 at h
          cases d <;> simp [Dispatch.Site.pc] at h this
        · cases r with
          | loader r =>
            refine ⟨w, x, r, d, n, rfl, fun hd => ?_⟩
            have := inv
            simp [workerBack5, hd] at this
          | mma r =>
            exfalso
            change d.site.pc = 2344 at h
            generalize d.site = z at h
            revert h; cases z <;> repeat' first | decide +kernel | (rename_i j; revert j)
    · exact (no_stub hp hX hk.le hs).elim

public section

def AtLoader (Q : Params) (L : Launch) (X : Execution) (g k : Nat) (d : Loader.D) : Prop :=
  ∃ w x r n, V5.Frame.stateAt (thread Q L) X g k = some (some (workerState w x (.loader r) d n))

/-- The tensor-map register of the native loader holds the `kv_desc` parameter pointer. -/
private theorem loader_map {Q L g w x R} {t : TState} (hk : workerKeep5 Q L g w x R)
    (hF : Ref.Loader.Frame R t) :
    t.regs 1949 = some (Value.ptr 64 true (PtrTarget.param (param "1")) 0) := by
  rw [hF 1949 (by decide +kernel), hk 1949 (by decide +kernel)]
  rfl

theorem loader_occ_view {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hF : Follow Q L X)
    (hg : g % L.block / 32 = 6) (he : Occurs L X g k e)
    (hu : ∀ f, e.kind ≠ .ub f) (hl : 2344 < e.pc) (hh : e.pc < 2422) :
    ∃ (R : Nat → Option Value) (d : Loader.D) (t : TState) (ins : Instr) (o : Option TState),
      Ref.Loader.AtD Q L g R d t ∧
      e.pc = d.site.pc ∧ kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o ∧
      Loader.Ref (Iface.preloadCount Q L (g / L.block)) (Lib.blocksOf Q L (g / L.block)) d ∧
      V5.pollRound 2374 ((X.tr g).take k) =
        Loader.polls (Iface.preloadCount Q L (g / L.block)) (Lib.blocksOf Q L (g / L.block)) d ∧
      Loader.PageRef (Lib.PageAt Q ((L.ctaidOf (g / L.block)).get .z)
        ((L.ctaidOf (g / L.block)).get .x)) d ∧
      t.regs 1949 = some (Value.ptr 64 true (PtrTarget.param (param "1")) 0) := by
  obtain ⟨w, x, r, d, n, hs, hj⟩ := worker_occ hp hX hF he hu hl (by omega) (by omega)
  cases r with
  | mma =>
    have hw : g % L.block / 32 = 7 := hj.1
    omega
  | loader =>
    obtain ⟨_, hr, hq, pg, -⟩ := hj
    obtain ⟨s', hs', -, t, ins, o, hat, -, hc, hf⟩ := he.site hp hX hF hu
    obtain rfl : s' = workerState w x (.loader _) d n := Option.some.inj (Option.some.inj
      (hs'.symm.trans hs))
    obtain ⟨R, hk, ht⟩ := hat
    exact ⟨R, d, t, ins, o, ht, EventFrame.fires_source_pc hf, hc, hf, hr,
      (fcount hs (.poll 2374)).symm.trans hq, pg, loader_map hk (Ref.Loader.atD_frame ht)⟩

theorem loader_event_view {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hF : Follow Q L X)
    (hg : g % L.block / 32 = 6) (he : X.get (g, k) = some e)
    (hu : ∀ f, e.kind ≠ .ub f) (hl : 2344 < e.pc) (hh : e.pc < 2422) :
    ∃ (R : Nat → Option Value) (d : Loader.D) (t : TState) (ins : Instr) (o : Option TState),
      Ref.Loader.AtD Q L g R d t ∧
      e.pc = d.site.pc ∧ kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o ∧
      Loader.Ref (Iface.preloadCount Q L (g / L.block)) (Lib.blocksOf Q L (g / L.block)) d ∧
      V5.pollRound 2374 ((X.tr g).take k) =
        Loader.polls (Iface.preloadCount Q L (g / L.block)) (Lib.blocksOf Q L (g / L.block)) d ∧
      Loader.PageRef (Lib.PageAt Q ((L.ctaidOf (g / L.block)).get .z)
        ((L.ctaidOf (g / L.block)).get .x)) d ∧
      t.regs 1949 = some (Value.ptr 64 true (PtrTarget.param (param "1")) 0) :=
  loader_occ_view hp hX hF hg (.inl he) hu hl hh

theorem loader_warp_of_range {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f)
    (hl : 2344 < e.pc) (hh : e.pc < 2422) : g % L.block / 32 = 6 := by
  obtain ⟨w, x, r, d, n, hs, inv⟩ := worker_event hp hX hf he hu hl (by omega) (by omega)
  cases r with
  | loader => exact inv.1
  | mma =>
    have ep := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
    change e.pc = d.site.pc at ep
    exact (mma_not_loader_pc d.site (by rw [← ep]; omega)).elim

theorem loader_not_prologue {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (warp : g % L.block / 32 = 6) (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f)
    (hl : 27 < e.pc) (hh : e.pc < 574) : False := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hw, _⟩ := prologue_event5 hp hX hf he hu hl hh
  omega

theorem loader_fired_no_follow {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g, k) = some e)
    (hu : ∀ f, e.kind ≠ .ub f) (hl : 2344 < e.pc) (hh : e.pc < 2422) :
    ∃ (R : Nat → Option Value) (d : Loader.D) (t : TState) (ins : Instr) (o : Option TState),
      Ref.Loader.AtD Q L g R d t ∧
      e.pc = d.site.pc ∧ kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o ∧
      t.regs 1949 = some (Value.ptr 64 true (PtrTarget.param (param "1")) 0) := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨s, hs, _⟩ := Frame5.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX he (fun _ f h => hu f (congrArg Event.kind h))
    ⟨control_tracked hp hX g k hg, fun _ _ => trivial⟩
  have ep := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
  obtain ⟨w, v, r, d, n, rfl⟩ := (ep ▸ state_role s).worker hl (by omega) (by omega)
  cases r with
  | mma =>
    change e.pc = d.site.pc at ep
    exact (mma_not_loader_pc d.site (by rw [← ep]; omega)).elim
  | loader =>
    obtain ⟨t, ins, o, ⟨R, hk, ht⟩, _, hc, fire⟩ := thread_fired hp hX he hs hu
    exact ⟨R, d, t, ins, o, ht, ep, hc, fire, loader_map hk (Ref.Loader.atD_frame ht)⟩

@[expose] def isWinnerEv (L : Launch) (g : Nat) (ev : Event) : Bool :=
  match ev.kind with | .elect _ _ ld => ld == laneOf L g | _ => false

theorem loader_balance_view {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (warp : g % L.block / 32 = 6) (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f)
    (hl : 2344 < e.pc) (hh : e.pc < 2422) :
    ∃ d : Loader.D, e.pc = d.site.pc ∧
      ((X.tr g).take k).countP isElectEv + Loader.owed d.site =
        4 * V5.pollRound 2374 ((X.tr g).take k) ∧
      ((X.tr g).take k).countP Loader.tensorEv + d.site.pend =
        2 * ((X.tr g).take k).countP (isWinnerEv L g) := by
  obtain ⟨w, x, r, d, n, hs, hpc⟩ := loader_state hp hX hf he hu hl hh
  have hg := V5.Frame.lt_of_get hX he
  have nuB := Frame5.noUbBefore_of_get hX he
  have bal := loader_balance hp hX hf hg warp nuB hs
  have cop := loader_copies hp hX hf hg warp nuB hs
  have c1 : n .elect = ((X.tr g).take k).countP isElectEv := fcount hs _
  have c2 : n (.poll 2374) = V5.pollRound 2374 ((X.tr g).take k) := fcount hs _
  have c3 : n .copy = ((X.tr g).take k).countP Loader.tensorEv := fcount hs .copy
  have c4 : n (.winner (laneOf L g)) =
      ((X.tr g).take k).countP (isWinnerEv L g) :=
    (fcount hs (.winner (laneOf L g))).trans (List.countP_congr fun ev _ => by
      cases ev.kind <;> rfl)
  rw [c1, c2] at bal
  rw [c3, c4] at cop
  exact ⟨d, hpc, bal, cop⟩

theorem loader_elect_view {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (warp : g % L.block / 32 = 6) (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f)
    (hl : 2344 < e.pc) (hh : e.pc < 2557) (hne : e.pc ≠ 2422) :
    ∃ (d : Loader.D) (t : TState) (ins : Instr) (o : Option TState),
      kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o ∧
      Loader.Ref (Iface.preloadCount Q L (g / L.block)) (Lib.blocksOf Q L (g / L.block)) d ∧
      ((X.tr g).take k).countP isElectEv + Loader.owed d.site =
        4 * V5.pollRound 2374 ((X.tr g).take k) := by
  obtain ⟨w, x, r, d, n, hs, inv⟩ := worker_event hp hX hf he hu hl hh hne
  cases r with
  | mma =>
    have other : g % L.block / 32 = 7 := inv.1
    omega
  | loader =>
    obtain ⟨t, ins, o, _, _, hc, fire⟩ := Frame5.fired_siteU (fun g hg => thread_sound hp hg)
      hX he hs hu
    have bal := loader_balance hp hX hf (V5.Frame.lt_of_get hX he) warp
      (Frame5.noUbBefore_of_get hX he) hs
    have cn : n .elect = ((X.tr g).take k).countP isElectEv := fcount hs _
    have cr : n (.poll 2374) = V5.pollRound 2374 ((X.tr g).take k) := fcount hs _
    rw [cn, cr] at bal
    exact ⟨d, t, ins, o, hc, fire, inv.2.1, bal⟩

theorem loader_elected_view {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f)
    (hl : 2344 < e.pc) (hh : e.pc < 2422)
    (hwon : ∀ s : Loader.Site, s.pc = e.pc → s.won = true)
    (hpred : ∀ {s s' : Loader.D} {ev : Event},
      Loader.next L g s ev = some (some s') → s'.site.won = true →
      s.site.won = true ∨ ∃ mask inst, ev.kind = .elect mask inst (laneOf L g)) :
    Elected ((X.tr g).take k) (laneOf L g) := by
  obtain ⟨w, x, r, d, n, hs, hd⟩ := loader_state hp hX hf he hu hl hh
  let I := fun (s : Loader.D) (nm : Cls → Nat) =>
    s.site.won = true → 0 < nm (.winner (laneOf L g))
  have hh' := loader_history hp hX hf (V5.Frame.lt_of_get hX he) I
    (fun _ h => by cases h) (fun s n ev s' _ h hn hw => by
      rcases hpred hn hw with hold | ⟨mask, inst, hwin⟩
      · exact Nat.lt_of_lt_of_le (h hold) (Nat.le_add_right ..)
      · simp only [V5.SiteMachine.bump, cls, hwin, beq_self_eq_true, ↓reduceIte]
        omega) (Frame5.noUbBefore_of_get hX he) hs
  exact elected_of_count hs (hh' (hwon d.site hd.symm))

theorem loader_block {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) (nu : NoUbBefore X g k)
    (hr : 2344 ≤ e.pc ∧ e.pc < 2422) (hb : e.pc ∈ Lib.blockPcs)
    (hstep : ∀ d : Loader.D, d.site ≠ .dispatch → d.site.pc = e.pc →
      ∃ d', Loader.next L g d e = some (some d') ∧
        (isWarpAt d'.site.pc = true → (d.site.pc, d'.site.pc) ∈ Lib.pairs)) :
    Lib.BlockFacts (thread Q L) (CollAt Q L) X g k e := by
  obtain ⟨σ, hs, -⟩ := event_table hf hX hp he hu
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have inv := (reached_table hf (V5.Frame.lt_of_get hX he) nu hs).1
  have role : ∃ w x r d n, σ = workerState w x (.loader r) d n ∧ d.site ≠ .dispatch := by
    by_cases h : e.pc = 2344
    · exact loader_at2344 hp hX hs hk inv (pc ▸ h)
    · obtain ⟨w, x, r, d, n, hs', hj⟩ := worker_event hp hX hf he hu (by omega) (by omega)
        (by omega)
      obtain rfl : σ = workerState w x r d n :=
        Option.some.inj (Option.some.inj (hs.symm.trans hs'))
      cases r with
      | mma r =>
        exfalso
        change e.pc = d.site.pc at pc
        exact mma_not_loader_pc d.site (by rw [← pc]; exact ⟨hr.1, hr.2⟩)
      | loader r =>
        refine ⟨w, x, r, d, n, rfl, fun hd => ?_⟩
        have := inv
        simp [workerBack5, hd] at this
  obtain ⟨w, x, r, d, n, rfl, hx⟩ := role
  have step := V5.Frame.stateAt_succ (C := thread Q L) (X := X) he
  rw [hs] at step
  change e.pc = d.site.pc at pc
  obtain ⟨d', hd', hw'⟩ := hstep d hx pc.symm
  change _ = ((Loader.next L g d e).map _ |>.map _ |>.map _) at step
  rw [hd'] at step
  simp only [Option.map_some, workerBack5, V5.SiteMachine.backEnter] at step
  by_cases hd : d'.site = .dispatch
  · simp only [hd, ↓reduceIte] at step
    have en : (dispatchHead5 Q L g w x).enter (workerFrag5 Q L g w x)
        workerEntry ⟨.head, r + 1⟩ = .inl ⟨.head, r + 1⟩ := V5.SiteMachine.enter_none rfl
    rw [en] at step
    exact Lib.BlockFacts.of_step hs (Lib.not_coll hb pc) step
      (fun h2 => absurd (collAt_iff_warp.mp h2)
        (by show ¬ isWarpAt Dispatch.Site.head.pc = true; decide +kernel))
  · simp only [hd, ↓reduceIte] at step
    exact Lib.BlockFacts.of_step hs (Lib.not_coll hb pc) step
      (fun h2 => pc ▸ hw' (collAt_iff_warp.mp h2))

theorem loader_packet_visit {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (warp : g % L.block / 32 = 6) (he : X.get (g, k) = some e) (nu : ∀ f, e.kind ≠ .ub f)
    (hl : 2344 < e.pc) (hh : e.pc < 2422)
    (hinfo : ∀ s : Loader.Site, s.pc = e.pc →
      (s = .arrive ∨ ∃ p b, s = .copy p b)) :
    (e.pc = 2378 → laneOf L g = 0) ∧
    ∃ d : Loader.D, AtLoader Q L X g k d ∧ e.pc = d.site.pc ∧
      (d.site = .arrive ∨ ∃ p b, d.site = .copy p b) ∧
      d.counter = V5.Core.b32 (Iface.preloadCount Q L (g / L.block) +
        V5.pollRound 2374 ((X.tr g).take k) - 1) ∧
      d.limit = V5.Core.b32 (Lib.blocksOf Q L (g / L.block)) := by
  obtain ⟨w, x, r, d, n, hs, hi⟩ := worker_event hp hX hf he nu hl (by omega) (by omega)
  cases r with
  | mma =>
    have wrong : g % L.block / 32 = 7 := hi.1
    omega
  | loader call =>
    obtain ⟨_, hr, hct, _⟩ := hi
    have inv := (reached_table hf (lt_of_get hX he) (noUbBefore_of_get hX he) hs).1
    have good : d.site = .arrive → laneOf L g = 0 := inv.1
    have atpc := event_pcU (fun g hg => thread_sound hp hg) hX he hs nu
    change e.pc = d.site.pc at atpc
    have pack := hinfo d.site atpc.symm
    obtain ⟨s, i, v, a, b⟩ := d
    change s = .arrive ∨ ∃ p b, s = .copy p b at pack
    obtain ⟨j, lo, hi', rfl, rfl⟩ :=
      Loader.ref_loop hr (by rcases pack with rfl | ⟨_, _, rfl⟩ <;> rfl)
    have hn := Lib.iter_range hp (lt_of_get hX he)
    change iterCount Q L (g / L.block) < 2 ^ 31 at hn
    have bitsj : (Loader.bits (V5.Core.b32 j)).toNat = j := by
      rw [Loader.bits_b32 (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have count := (fcount hs (.poll 2374)).symm.trans hct
    change V5.pollRound 2374 _ = Loader.polls _ _ _ at count
    have num : V5.pollRound 2374 ((X.tr g).take k) =
      j - Iface.preloadCount Q L (g / L.block) + 1 := by
      rcases pack with rfl | ⟨_, _, rfl⟩ <;> simpa only [Loader.polls, bitsj] using count
    constructor
    · intro eq
      apply good
      rcases pack with rfl | ⟨p, b', rfl⟩
      · rfl
      · rw [eq] at atpc
        have neq : ∀ (u : Fin 4) (v : Bool), 2378 ≠ (Loader.Site.copy u v).pc := by decide
        exact False.elim (neq p b' atpc)
    · refine ⟨⟨s, V5.Core.b32 j, V5.Core.b32 (Lib.blocksOf Q L (g / L.block)), a, b⟩,
        ⟨w, x, call, n, hs⟩, atpc, pack, ?_, rfl⟩
      rw [show Iface.preloadCount Q L (g / L.block) + V5.pollRound 2374 ((X.tr g).take k) - 1 = j by
        omega]

theorem loader_unique_by_rank {Q L m X g j k e v d1 d2} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (first : X.get (g, j) = some e) (last : X.get (g, k) = some v)
    (ec : e.counts) (vc : v.counts)
    (h1 : AtLoader Q L X g j d1) (h2 : AtLoader Q L X g k d2)
    (hd1 : d1.site = .arrive ∨ ∃ p b, d1.site = .copy p b)
    (hd2 : d2.site = .arrive ∨ ∃ p b, d2.site = .copy p b)
    (heq : Loader.iterationsLeft d1.counter d1.limit = Loader.iterationsLeft d2.counter d2.limit)
    (hpos : d1.site.position = d2.site.position) : j = k := by
  obtain ⟨w1, x1, r1, n1, fst⟩ := h1
  obtain ⟨w2, x2, r2, n2, snd⟩ := h2
  have eq : threadRank (Q := Q) (L := L) (g := g) (workerState w1 x1 (.loader r1) d1 n1) =
      threadRank (Q := Q) (L := L) (g := g) (workerState w2 x2 (.loader r2) d2 n2) := by
    obtain ⟨s1, i1, l1, a1, b1⟩ := d1
    obtain ⟨s2, i2, l2, a2, b2⟩ := d2
    dsimp only at hd1 hd2 heq hpos
    have rk1 : threadRank (Q := Q) (L := L) (g := g)
        (workerState w1 x1 (.loader r1) ⟨s1, i1, l1, a1, b1⟩ n1) =
        8 + (22 * Loader.iterationsLeft i1 l1 + (21 - s1.position)) := by
      rcases hd1 with rfl | ⟨_, _, rfl⟩ <;> rfl
    have rk2 : threadRank (Q := Q) (L := L) (g := g)
        (workerState w2 x2 (.loader r2) ⟨s2, i2, l2, a2, b2⟩ n2) =
        8 + (22 * Loader.iterationsLeft i2 l2 + (21 - s2.position)) := by
      rcases hd2 with rfl | ⟨_, _, rfl⟩ <;> rfl
    rw [rk1, rk2, heq, hpos]
  rcases lt_trichotomy j k with lt | hjk | gt
  · exact (eq.not_gt (later_rank hp hX hf words first ec fst lt
      (List.getElem?_eq_some_iff.mp last).1.le snd)).elim
  · exact hjk
  · exact (eq.not_lt (later_rank hp hX hf words last vc snd gt
      (List.getElem?_eq_some_iff.mp first).1.le fst)).elim

theorem loader_deadline_view {Q L m X g} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (words : RoleBytes L X) (hu : NoUbOutside L X) (hg : g < L.threads)
    (warp : g % L.block / 32 = 6) {B : Nat} (hB : 284 < B)
    (P : Loader.D → Prop) (hPinit : P ({} : Loader.D))
    (hPtime : ∀ d, P d → Loader.time d ≤ B)
    (hstep : ∀ d k e, X.get (g, k) = some e → (∀ f, e.kind ≠ .ub f) →
      P d → AtLoader Q L X g k d →
      Loader.Ref (Iface.preloadCount Q L (g / L.block)) (Lib.blocksOf Q L (g / L.block)) d →
      (Loader.time d = B → False) ∧
      ∀ d', Loader.next L g d e = some (some d') → P d' ∧ d'.site ≠ .dispatch) :
    V5.Progress.threadTime (scheduleV Q L) X g ≤ B ∧ ∀ k p, X.get (g, k) ≠ some ⟨p, .exit⟩ := by
  apply worker_deadline hp hX words (hu.worker (by omega)) hg (.inl warp) hB
    P (fun _ => False) (fun _ => hPinit) (by omega) hPtime (fun _ => False.elim)
  · intro w x call d n k e he hs old eq
    have nu (f : Fault) : e.kind ≠ .ub f := by
      obtain ⟨pc, kd⟩ := e; rintro rfl; exact (hu.worker (by omega)).kind he _ rfl
    obtain ⟨_, ref, _, _⟩ := (reached_table hf hg (noUbBefore_of_get hX he) hs).2
    exact (hstep d k e he nu old ⟨w, x, call, n, hs⟩ ref).1 eq
  · intros; contradiction
  · intro w x call d n k e dn he hs nu old step
    obtain ⟨_, ref, _, _⟩ := (reached_table hf hg (noUbBefore_of_get hX he) hs).2
    exact (hstep d k e he nu old ⟨w, x, call, n, hs⟩ ref).2 dn step
  · intros; contradiction

theorem atLoader_fired_info {Q L m X g k e d} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hat : AtLoader Q L X g k d) (nu : ∀ f, e.kind ≠ .ub f) :
    e.pc = d.site.pc ∧
    Loader.Ref (Iface.preloadCount Q L (g / L.block)) (Lib.blocksOf Q L (g / L.block)) d ∧
    V5.pollRound 2374 ((X.tr g).take k) =
      Loader.polls (Iface.preloadCount Q L (g / L.block)) (Lib.blocksOf Q L (g / L.block)) d ∧
    ∃ (R : Nat → Option Value) (t : TState) (ins : Instr) (o : Option TState),
      Ref.Loader.AtD Q L g R d t ∧
      kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o ∧
      t.regs 1949 = some (Value.ptr 64 true (PtrTarget.param (param "1")) 0) := by
  obtain ⟨w, x, call, n, hs⟩ := hat
  have count := (reached_table hf (lt_of_get hX he) (noUbBefore_of_get hX he) hs).2
  obtain ⟨_, ref, ord, _⟩ := count
  have p := event_pcU (fun g hg => thread_sound hp hg) hX he hs nu
  obtain ⟨t, ins, o, ⟨R, hk, ht⟩, _, hc, fire⟩ := thread_fired hp hX he hs nu
  have hc' := (fcount hs (.poll 2374)).symm.trans ord
  exact ⟨p, ref, hc', R, t, ins, o, ht, hc, fire, loader_map hk (Ref.Loader.atD_frame ht)⟩

theorem loader_next_empty_wait {Q L m X g l q ok ac sc} (hp : Pre Q L m) (hf : Follow Q L X)
    (hn : NextEv L kernel Assumptions.all m X g ⟨2374, .wait l q ok ac sc⟩) :
    let block := Iface.preloadCount Q L (g / L.block) + V5.pollRound 2374 (X.tr g)
    block < Lib.blocksOf Q L (g / L.block) ∧
      V5.Progress.threadTime (scheduleV Q L) X g = Lib.Slots.emptyWait block := by
  obtain ⟨s, hs, inv, pc, _⟩ := next_state hp hf hn (fun _ => nofun)
  change 2374 = _ at pc
  obtain ⟨w, x, r, d, n, rfl⟩ := (pc ▸ state_role s).worker (by decide : 2344 < 2374)
    (by decide) (by decide)
  cases r with
  | mma =>
    change 2374 = d.site.pc at pc
    exact (mma_not_loader_pc d.site (by rw [← pc]; omega)).elim
  | loader =>
    obtain ⟨_, ref, ord, _⟩ := inv.2
    obtain ⟨site, i, limit, a, b⟩ := d
    have only (s : Loader.Site) : 2374 = s.pc → s = .poll := by
      cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
    obtain rfl := only site pc
    obtain ⟨j, low, high, word, _⟩ := Loader.ref_loop ref (by rfl)
    have hlim := Lib.blocksOf_lt hp hn.lt
    change j < Lib.blocksOf Q L (g / L.block) at high
    change i = _ at word
    subst i
    have bits : (Loader.bits (V5.Core.b32 j)).toNat = j := by
      rw [Loader.bits_b32 (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have counted := fcount hs (.poll 2374)
    change n (.poll 2374) = V5.pollRound 2374 ((X.tr g).take (X.tr g).length) at counted
    rw [List.take_length] at counted
    change n (.poll 2374) = (Loader.bits (V5.Core.b32 j)).toNat - _ at ord
    rw [bits, counted] at ord
    have index : Iface.preloadCount Q L (g / L.block) + V5.pollRound 2374 (X.tr g) = j := by omega
    dsimp only
    rw [index]
    refine ⟨high, ?_⟩
    rw [loader_end hs, Loader.poll_time, bits]
    rfl

end

end PTX.Kernels.InklingRelDecode.Proof.Common.RoleView

end

/-! ## Common.RoleView.Mma -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Common.RoleView
open PTX.V5.Core (b32)
open PTX PTX.Proof PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem loader_lt_2422 (s : Loader.Site) : s.pc < 2422 := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem mma_at2422 {Q L m X g k} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) {σ : (thread Q L g).D}
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some σ)) (hk : k < (X.tr g).length)
    (inv : (thread Q L g).inv σ) (h : (thread Q L g).pc σ = 2422) :
    ∃ w x r d n, σ = workerState w x (.mma r) d n ∧ d.site ≠ .dispatch := by
  obtain ⟨s0, cn⟩ := σ
  rcases s0 with ss | ⟨rr, ts⟩
  · exfalso
    simp [T5.gatedExit_none] at inv
    change ss.site.pc = 2422 at h
    obtain ⟨sit, tt, xx, ww⟩ := ss
    cases sit <;> simp [Startup.enterOf, Startup.Site.pc] at inv h
  · rcases rr with rr | rr
    · cases rr with
      | prologue ww =>
        exfalso
        rcases ts with dm | ⟨ev, dm | ⟨uu, dm⟩⟩
        · have := dm.site.pc_range
          change dm.site.pc = 2422 at h
          omega
        · have := dm.site.pc_range
          change dm.site.pc = 2422 at h
          rcases this with h' | h'
          · omega
          · rw [h'] at h; revert h; decide
        · have := dm.site.pc_range
          change dm.site.pc = 2422 at h
          omega
      | dispatch ww xx =>
        rcases ts with ⟨dm, ii⟩ | ⟨rr, dm⟩
        · exfalso
          have := inv
          simp [workerEntry] at this
          change dm.pc = 2422 at h
          cases dm <;> simp [Dispatch.Site.pc] at h this
        · cases rr with
          | loader =>
            exfalso
            change dm.site.pc = 2422 at h
            have := loader_lt_2422 dm.site
            omega
          | mma rr =>
            refine ⟨ww, xx, rr, dm, cn, rfl, fun hdm => ?_⟩
            have := inv
            simp [workerBack5, hdm] at this
    · exact (no_stub hp hX hk.le hs).elim

public section

def AtMma (Q : Params) (L : Launch) (X : Execution) (g k : Nat) (d : Mma.D) : Prop :=
  ∃ w x r n, V5.Frame.stateAt (thread Q L) X g k = some (some (workerState w x (.mma r) d n))

theorem mma_occ_view {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hF : Follow Q L X)
    (hg : g % L.block / 32 = 7) (he : Occurs L X g k e)
    (hu : ∀ f, e.kind ≠ .ub f) (hl : 2422 < e.pc) (hh : e.pc < 2557) :
    ∃ (R : Nat → Option Value) (d : Mma.D) (t : TState) (ins : Instr) (o : Option TState),
      Ref.Mma.AtD L R d t ∧ Mma.Inv d ∧ e.pc = d.site.pc ∧
      kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o ∧
      V5.pollRound 2462 ((X.tr g).take k) = (Mma.polls d).1 ∧
      V5.pollRound 2510 ((X.tr g).take k) = (Mma.polls d).2 := by
  obtain ⟨w, x, d, t, ins, o, hat, inv, hpc, hc, fire, hq, hp'⟩ :=
    mma_occ hp hX hF hg he hu hl hh
  exact ⟨workerRegs5 Q L g w x, d, t, ins, o, hat, inv, hpc, hc, fire, hq, hp'⟩

theorem mma_event_view {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hF : Follow Q L X)
    (hg : g % L.block / 32 = 7) (he : X.get (g, k) = some e)
    (hu : ∀ f, e.kind ≠ .ub f) (hl : 2422 < e.pc) (hh : e.pc < 2557) :
    ∃ (R : Nat → Option Value) (d : Mma.D) (t : TState) (ins : Instr) (o : Option TState),
      Ref.Mma.AtD L R d t ∧ Mma.Inv d ∧ e.pc = d.site.pc ∧
      kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o ∧
      V5.pollRound 2462 ((X.tr g).take k) = (Mma.polls d).1 ∧
      V5.pollRound 2510 ((X.tr g).take k) = (Mma.polls d).2 :=
  mma_occ_view hp hX hF hg (.inl he) hu hl hh

theorem mma_event_warp_reg {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hF : Follow Q L X)
    (hg : g % L.block / 32 = 7) (he : X.get (g, k) = some e)
    (hu : ∀ f, e.kind ≠ .ub f) (hl : 2422 < e.pc) (hh : e.pc < 2557) :
    ∃ (d : Mma.D) (t : TState) (ins : Instr) (o : Option TState),
      t.regs 464 = some (b32 (g % L.block / 32)) ∧
      e.pc = d.site.pc ∧ kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o := by
  obtain ⟨w, x, r, d, n, hs, inv⟩ := worker_event hp hX hF he hu (by omega) hh (by omega)
  cases r with
  | loader =>
    have hw : g % L.block / 32 = 6 := inv.1
    omega
  | mma =>
    have hpc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
    obtain ⟨t, ins, o, ⟨-, -, -, -, keep, -⟩, -, hc, fire⟩ := thread_fired hp hX he hs hu
    have reg : t.regs 464 = some (b32 (g % L.block / 32)) := keep 464 (by decide +kernel)
    exact ⟨d, t, ins, o, reg, hpc, hc, fire⟩

theorem mma_warp_of_range {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f)
    (hl : 2422 < e.pc) (hh : e.pc < 2557) : g % L.block / 32 = 7 := by
  obtain ⟨w, x, r, d, n, hs, inv⟩ := worker_event hp hX hf he hu (by omega) hh (by omega)
  cases r with
  | mma => exact inv.1
  | loader =>
    have eq := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
    change e.pc = d.site.pc at eq
    have := loader_lt_2422 d.site
    omega

theorem mma_state_view {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f)
    (hl : 2422 < e.pc) (hh : e.pc < 2557) :
    ∃ d : Mma.D, AtMma Q L X g k d ∧ e.pc = d.site.pc ∧ g % L.block / 32 = 7 ∧
      Mma.Inv d ∧ Mma.Ref (Lib.blocksOf Q L (g / L.block)) d ∧
      V5.pollRound 2462 ((X.tr g).take k) = (Mma.polls d).1 ∧
      V5.pollRound 2510 ((X.tr g).take k) = (Mma.polls d).2 ∧
      ((X.tr g).take k).countP Execution.isShfl + Mma.owed d.site =
        1 + V5.pollRound 2462 ((X.tr g).take k) + V5.pollRound 2510 ((X.tr g).take k) := by
  obtain ⟨w, x, r, d, n, hs, hpc⟩ := mma_state hp hX hf he hu hl hh
  have hg := lt_of_get hX he
  have nu := noUbBefore_of_get hX he
  have tab := reached_table hf hg nu hs
  obtain ⟨warp, ref, hq, hp', -⟩ := tab.2
  have bal := mma_balance hp hX hf hg warp nu hs
  have csh : n .shfl = ((X.tr g).take k).countP Execution.isShfl := fcount hs .shfl
  have cq : n (.poll 2462) = V5.pollRound 2462 ((X.tr g).take k) := fcount hs (.poll 2462)
  have cp : n (.poll 2510) = V5.pollRound 2510 ((X.tr g).take k) := fcount hs (.poll 2510)
  have cqr := cq.symm.trans hq
  have cpr := cp.symm.trans hp'
  rw [csh, cq, cp] at bal
  exact ⟨d, ⟨w, x, r, n, hs⟩, hpc, warp, tab.1.1, ref, cqr, cpr, bal⟩

theorem atMma_fired {Q L m X g k e d} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (hat : AtMma Q L X g k d) (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) :
    e.pc = d.site.pc ∧
    ∃ (R : Nat → Option Value) (t : TState) (ins : Instr) (o : Option TState),
      Ref.Mma.AtD L R d t ∧
      kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o := by
  obtain ⟨w, x, r, n, hs⟩ := hat
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
  obtain ⟨t, ins, o, ht, -, hc, ff⟩ := thread_fired hp hX he hs hu
  exact ⟨pc, workerRegs5 Q L g w x, t, ins, o, ht, hc, ff⟩

theorem atMma_fired_zero {Q L m X g k e d} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (b32 0).toBytes.map some)
    (hat : AtMma Q L X g k d) (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) :
    e.pc = d.site.pc ∧
    ∃ (R : Nat → Option Value) (t : TState) (ins : Instr) (o : Option TState),
      Ref.Mma.AtD L R d t ∧ t.regs 463 = some (b32 0) ∧
      kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o := by
  obtain ⟨w, x, r, n, hs⟩ := hat
  have hk : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  have zero : w = b32 0 := recorded_zero hp hX base hk (noUbBefore_of_get hX he) hs
  subst zero
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
  obtain ⟨t, ins, o, ht, -, hc, ff⟩ := thread_fired hp hX he hs hu
  have tmem : t.regs 463 = some (b32 0) := ht.2.2.2.2.1 463 (by decide +kernel)
  exact ⟨pc, workerRegs5 Q L g (b32 0) x, t, ins, o, ht, tmem, hc, ff⟩

theorem atMma_succ {Q L m X g k e ev d} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hat : AtMma Q L X g k d) (he : X.get (g, k) = some e)
    (hn : X.get (g, k + 1) = some ev) (hu : ∀ f, ev.kind ≠ .ub f) :
    ∃ d' : Mma.D, Mma.next L g d e = some (some d') ∧
      (d'.site ≠ .dispatch → AtMma Q L X g (k + 1) d') := by
  obtain ⟨w, x, r, n, hs⟩ := hat
  obtain ⟨d', hd, keep⟩ := mma_successor hp hX hf hs he hn hu
  exact ⟨d', hd, fun hne => ⟨w, x, r, _, keep hne⟩⟩

theorem atMma_later_measure {Q L m X g j k e d1 d2} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (first : X.get (g, j) = some e) (ec : e.counts)
    (h1 : AtMma Q L X g j d1) (h2 : AtMma Q L X g k d2)
    (hlt : j < k) (hle : k ≤ (X.tr g).length) :
    Mma.measure d2 < Mma.measure d1 := by
  obtain ⟨w1, x1, r1, n1, hs1⟩ := h1
  obtain ⟨w2, x2, r2, n2, hs2⟩ := h2
  have lr := later_rank hp hX hf words first ec hs1 hlt hle hs2
  change 8 + Mma.measure d2 < 8 + Mma.measure d1 at lr
  omega

theorem mma_elected_view {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f)
    (hl : 2422 < e.pc) (hh : e.pc < 2557)
    (hwon : ∀ s : Mma.Site, s.pc = e.pc → s.won = true)
    (hpred : ∀ {s s' : Mma.D} {ev : Event},
      Mma.next L g s ev = some (some s') → s'.site.won = true →
      s.site.won = true ∨ ∃ mask inst, ev.kind = .elect mask inst (laneOf L g)) :
    Elected ((X.tr g).take k) (laneOf L g) := by
  obtain ⟨w, x, r, d, n, hs, hd⟩ := mma_state hp hX hf he hu hl hh
  let I := fun (s : Mma.D) (nm : Cls → Nat) =>
    s.site.won = true → 0 < nm (.winner (laneOf L g))
  have hh' := mma_history hp hX hf (V5.Frame.lt_of_get hX he) I
    (fun _ h => by cases h) (fun s n ev s' _ h hn hw => by
      rcases hpred hn hw with hold | ⟨mask, inst, hwin⟩
      · exact Nat.lt_of_lt_of_le (h hold) (Nat.le_add_right ..)
      · simp only [V5.SiteMachine.bump, cls, hwin, beq_self_eq_true, ↓reduceIte]
        omega) (Frame5.noUbBefore_of_get hX he) hs
  exact elected_of_count hs (hh' (hwon d.site hd.symm))

theorem mma_block {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) (nu : NoUbBefore X g k)
    (hr : 2422 ≤ e.pc ∧ e.pc < 2557) (hb : e.pc ∈ Lib.blockPcs)
    (hstep : ∀ d : Mma.D, d.site ≠ .dispatch → d.site.pc = e.pc →
      ∃ d', Mma.next L g d e = some (some d') ∧
        (isWarpAt d'.site.pc = true → (d.site.pc, d'.site.pc) ∈ Lib.pairs)) :
    Lib.BlockFacts (thread Q L) (CollAt Q L) X g k e := by
  obtain ⟨σ, hs, -⟩ := event_table hf hX hp he hu
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have inv := (reached_table hf (V5.Frame.lt_of_get hX he) nu hs).1
  have role : ∃ w x r d n, σ = workerState w x (.mma r) d n ∧ d.site ≠ .dispatch := by
    by_cases h : e.pc = 2422
    · exact mma_at2422 hp hX hs hk inv (pc ▸ h)
    · obtain ⟨w, x, r, d, n, hs', hj⟩ := worker_event hp hX hf he hu (by omega) hr.2 h
      obtain rfl : σ = workerState w x r d n :=
        Option.some.inj (Option.some.inj (hs.symm.trans hs'))
      cases r with
      | loader r =>
        exfalso
        change e.pc = d.site.pc at pc
        have := loader_lt_2422 d.site
        omega
      | mma r =>
        refine ⟨w, x, r, d, n, rfl, fun hd => ?_⟩
        have := inv
        simp [workerBack5, hd] at this
  obtain ⟨w, x, r, d, n, rfl, hx⟩ := role
  have step := V5.Frame.stateAt_succ (C := thread Q L) (X := X) he
  rw [hs] at step
  change e.pc = d.site.pc at pc
  obtain ⟨d', hd', hw'⟩ := hstep d hx pc.symm
  change _ = ((Mma.next L g d e).map _ |>.map _ |>.map _) at step
  rw [hd'] at step
  simp only [Option.map_some, workerBack5, V5.SiteMachine.backEnter] at step
  by_cases hd : d'.site = .dispatch
  · simp only [hd, ↓reduceIte] at step
    have en : (dispatchHead5 Q L g w x).enter (workerFrag5 Q L g w x)
        workerEntry ⟨.head, r + 1⟩ = .inl ⟨.head, r + 1⟩ := V5.SiteMachine.enter_none rfl
    rw [en] at step
    exact Lib.BlockFacts.of_step hs (Lib.not_coll hb pc) step
      (fun h2 => absurd (collAt_iff_warp.mp h2)
        (by show ¬ isWarpAt Dispatch.Site.head.pc = true; decide +kernel))
  · simp only [hd, ↓reduceIte] at step
    exact Lib.BlockFacts.of_step hs (Lib.not_coll hb pc) step
      (fun h2 => pc ▸ hw' (collAt_iff_warp.mp h2))

theorem mma_shfl_region {Q L m X g k pc md a b c recv ok} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (warp : g % L.block / 32 = 7)
    (he : X.get (g, k) = some ⟨pc, .shfl md a b c recv ok⟩)
    (pos : 0 < ((X.tr g).take k).countP Execution.isShfl) : pc = 2464 ∨ pc = 2512 := by
  have static : kernel.code.zipIdx.all (fun (i, p) => !i.op.isShfl ||
      (p == 17 || (27 < p && p < 574) || (574 < p && p < 2331) || (2565 ≤ p && p < 2853) ||
        p == 2464 || p == 2512)) := by decide +kernel
  have hg := lt_of_get hX he
  obtain ⟨st, hs, _⟩ := good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg) hX he
    (by simp) ⟨control_tracked hp hX g k hg, fun _ _ => trivial⟩
  obtain ⟨_, ins, _, _, inv, hc, fire⟩ :=
    fired_siteU (fun g hg => thread_sound hp hg) hX he hs (by simp)
  have loc : pc = (thread Q L g).pc st := EventFrame.fires_source_pc fire
  have code := loc ▸ hc
  have sh := Lib.fires_shfl_op fire (by rfl)
  have allowed := List.all_eq_true.mp static (ins, pc) (List.mem_zipIdx_iff_getElem?.mpr code)
  simp only [sh, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at allowed
  have fits := loc ▸ state_role st
  have len : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  rcases allowed with ((((rfl | pro) | soft) | epi) | qk) | pv
  · obtain ⟨d, n, rfl⟩ := fits.startup (by decide)
    have atpc : 17 = d.site.pc := loc
    have only (s : Startup.Site) : 17 = s.pc → s = .shfl := by
      cases s <;> first | decide | (rename_i e; cases e <;> decide)
    have active : Startup.enterOf d = none := by simp [Startup.enterOf, only _ atpc]
    have zero := startup_ordinal hp hX len.le active hs
    omega
  · obtain ⟨_, _, _, rfl⟩ := fits.prologue pro.1 pro.2
    have low : g % L.block < 128 := (reached_table hf hg (noUbBefore_of_get hX he) hs).2.1
    omega
  · obtain ⟨_, _, _, _, rfl⟩ := fits.softmax soft.1 soft.2
    have low := data_lane hp hX hf hg (noUbBefore_of_get hX he) hs; omega
  · obtain ⟨_, _, _, _, rfl⟩ := fits.epilogue epi.1 epi.2 inv
    have low := data_lane hp hX hf hg (noUbBefore_of_get hX he) hs; omega
  · exact .inl qk
  · exact .inr pv

theorem mma_next_wait_time {Q L m X g p l q ok ac sc} (hp : Pre Q L m) (hf : Follow Q L X)
    (hn : NextEv L kernel Assumptions.all m X g ⟨p, .wait l q ok ac sc⟩)
    (pcs : p = 2462 ∨ p = 2510) :
    let r := V5.pollRound p (X.tr g)
    r < Lib.blocksOf Q L (g / L.block) ∧ V5.Progress.threadTime (scheduleV Q L) X g =
      (if p = 2462 then Lib.Slots.readyWait r else Lib.Slots.probWait r) := by
  obtain ⟨s, hs, inv, pc, _⟩ := next_state hp hf hn (fun _ => nofun)
  change p = _ at pc
  obtain ⟨w, x, r, d, n, rfl⟩ := (pc ▸ state_role s).worker (by omega) (by omega) (by omega)
  cases r with
  | loader =>
    change p = d.site.pc at pc
    have := loader_lt_2422 d.site
    omega
  | mma =>
    obtain ⟨_, ref, ready, prob, -⟩ := inv.2
    have mach : Mma.Inv d := inv.1.1
    obtain ⟨site, i, v⟩ := d
    have only (s : Mma.Site) : (2462 = s.pc → s = .kvWait) ∧ (2510 = s.pc → s = .pWait) := by
      cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
    have counted (p) : n (.poll p) = V5.pollRound p (X.tr g) := by
      simpa only [List.take_length, cls, V5.pollRound] using fcount hs (.poll p)
    rw [mma_end hs]
    rcases pcs with rfl | rfl
    · obtain rfl := (only site).1 pc
      have lim := Mma.ref_count ref (by rfl)
      change Mma.low v = Lib.blocksOf Q L (g / L.block) at lim
      change i < Mma.low v ∧ _ at mach
      change n (.poll 2462) = i at ready
      rw [counted] at ready
      simp only [ready, ↓reduceIte]
      exact ⟨lim ▸ mach.1, rfl⟩
    · obtain rfl := (only site).2 pc
      have lim := Mma.ref_count ref (by rfl)
      change Mma.low v = Lib.blocksOf Q L (g / L.block) at lim
      change 0 < i ∧ i ≤ Mma.low v ∧ _ at mach
      change n (.poll 2510) = i - 1 at prob
      rw [counted] at prob
      simp only [prob, show ¬ 2510 = 2462 by decide, ↓reduceIte]
      refine ⟨by omega, ?_⟩
      change Lib.Slots.mma i + 15 = Lib.Slots.mma (i - 1 + 1) + 15
      rw [show i - 1 + 1 = i by omega]

theorem mma_deadline_view {Q L m X g} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (words : RoleBytes L X) (hu : NoUbLane X g) (hg : g < L.threads)
    (warp : g % L.block / 32 = 7) {B : Nat} (hB : 284 < B)
    (P : Mma.D → Prop) (hPinit : P ({} : Mma.D))
    (hPtime : ∀ d, P d → Mma.time d ≤ B)
    (hstep : ∀ d k e, X.get (g, k) = some e → (∀ f, e.kind ≠ .ub f) →
      P d → AtMma Q L X g k d → Mma.Inv d →
      Mma.Ref (Lib.blocksOf Q L (g / L.block)) d →
      V5.pollRound 2462 ((X.tr g).take k) = (Mma.polls d).1 →
      V5.pollRound 2510 ((X.tr g).take k) = (Mma.polls d).2 →
      ((X.tr g).take k).countP Execution.isShfl + Mma.owed d.site =
        1 + V5.pollRound 2462 ((X.tr g).take k) + V5.pollRound 2510 ((X.tr g).take k) →
      (Mma.time d = B → False) ∧
      ∀ d', Mma.next L g d e = some (some d') → P d' ∧ d'.site ≠ .dispatch) :
    V5.Progress.threadTime (scheduleV Q L) X g ≤ B ∧ ∀ k p, X.get (g, k) ≠ some ⟨p, .exit⟩ := by
  apply worker_deadline hp hX words hu hg (.inr warp) hB
    (fun _ => False) P (by omega) (fun _ => hPinit) (fun _ => False.elim) hPtime
  · intros; contradiction
  · intro w x call d n k e he hs old eq
    have nu (f : Fault) : e.kind ≠ .ub f := by
      cases e with | mk p kd => rintro rfl; exact hu.kind he _ rfl
    have nuB := noUbBefore_of_get hX he
    obtain ⟨machine, _, ref, hq, hp', -⟩ := reached_table hf hg nuB hs
    have bal := mma_balance hp hX hf hg warp nuB hs
    have csh : n .shfl = ((X.tr g).take k).countP Execution.isShfl := fcount hs .shfl
    have cq : n (.poll 2462) = V5.pollRound 2462 ((X.tr g).take k) := fcount hs (.poll 2462)
    have cp : n (.poll 2510) = V5.pollRound 2510 ((X.tr g).take k) := fcount hs (.poll 2510)
    rw [csh, cq, cp] at bal
    exact (hstep d k e he nu old ⟨w, x, call, n, hs⟩ machine.1 ref
      (cq.symm.trans hq) (cp.symm.trans hp') bal).1 eq
  · intros; contradiction
  · intro w x call d n k e dn he hs nu old step
    have nuB := noUbBefore_of_get hX he
    obtain ⟨machine, _, ref, hq, hp', -⟩ := reached_table hf hg nuB hs
    have bal := mma_balance hp hX hf hg warp nuB hs
    have csh : n .shfl = ((X.tr g).take k).countP Execution.isShfl := fcount hs .shfl
    have cq : n (.poll 2462) = V5.pollRound 2462 ((X.tr g).take k) := fcount hs (.poll 2462)
    have cp : n (.poll 2510) = V5.pollRound 2510 ((X.tr g).take k) := fcount hs (.poll 2510)
    rw [csh, cq, cp] at bal
    exact (hstep d k e he nu old ⟨w, x, call, n, hs⟩ machine.1 ref
      (cq.symm.trans hq) (cp.symm.trans hp') bal).2 dn step

end

end PTX.Kernels.InklingRelDecode.Proof.Common.RoleView

end

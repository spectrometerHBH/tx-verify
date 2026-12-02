-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Lemmas.V5.Machine
public import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
public import Lemmas.V5.Core.Exec
public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Spec
import Kernels.InklingRelDecode.Proof.Common.Export.V5Ops
import Lemmas.V5.Domain.Ops
import Kernels.InklingRelDecode.Proof.Cert.Shard4
import Lemmas.Arith.Data.CountRank
import Kernels.InklingRelDecode.Proof.Softmax.Export.ExitShuffles
public import Lemmas.Hw.CtaBarrier.CtaBarrierIdSourceCount
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
import Lemmas.Hw.Step.WarpShfl
import Mathlib.Tactic.IntervalCases
import Lemmas.Hw.Isa.Tmpl
public import Kernels.InklingRelDecode.Proof.Iface.Objects
import Kernels.InklingRelDecode.Proof.Softmax.Soft.RescaleState
import Kernels.InklingRelDecode.Proof.Common.WorkerBalance
import Lemmas.Hw.Step.ExitLast
import Kernels.InklingRelDecode.Proof.Cert.Shard3
public import Kernels.InklingRelDecode.Proof.Lib.FloatKinds
import Kernels.InklingRelDecode.Proof.Ref.EpiFloatExecV5
public import Lemmas.V5.Step.OutRun
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5Havoc
import Kernels.InklingRelDecode.Proof.Cert.Shard1
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
public import Kernels.InklingRelDecode.Proof.Common.Export.EpiEntry
import Kernels.InklingRelDecode.Proof.Common.LaunchLane
public import Kernels.InklingRelDecode.Proof.Common.Staged.Early
public import Kernels.InklingRelDecode.Proof.Common.Time
public import Kernels.InklingRelDecode.Proof.Lib.ExitBack
public import Kernels.InklingRelDecode.Proof.Lib.TcOperands
public import Kernels.InklingRelDecode.Proof.Lib.WindowTrace
import Kernels.InklingRelDecode.Proof.Prologue.Export.ShuffleReceive
import Kernels.InklingRelDecode.Proof.Softmax.BarrierTrace
public import Kernels.InklingRelDecode.Proof.Softmax.Data.LaneStops
public import Kernels.InklingRelDecode.Proof.Softmax.Data.ScoreSnapshot
import Kernels.InklingRelDecode.Proof.Softmax.Data.W1Inp
public import Kernels.InklingRelDecode.Proof.Softmax.Export.RoundBarrier
public import Kernels.InklingRelDecode.Proof.Softmax.Export.SentState
import Kernels.InklingRelDecode.Proof.Softmax.PollStep
import Kernels.InklingRelDecode.Proof.Softmax.RescaleChoice
public import Kernels.InklingRelDecode.Proof.Softmax.Sites
public import Kernels.InklingRelDecode.Proof.Softmax.Soft.SumExit
public import Kernels.InklingRelDecode.Proof.Softmax.Soft.SumInvariant
public import Kernels.InklingRelDecode.Proof.Softmax.Soft.WinIn
import Kernels.InklingRelDecode.Proof.Softmax.WarpShape

/-! ## Softmax.Export.RegBand -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX

public theorem regBand {e t} {d} (inv : Softmax.Control.Inv e t d) :
    (Softmax.requestPhase d.site = 1 → Softmax.time d = 285) ∧
    (Softmax.requestPhase d.site = 2 → 285 < Softmax.time d ∧
      Softmax.time d ≤ Lib.Slots.finish) := by
  have lim : d.i < 2^32 := by
    have h1 := inv.bound
    have h2 := inv.entry.limitEq
    have h3 := inv.entry.blockWord
    split at h2 <;> omega
  have pos := Softmax.position_bound d.site
  obtain ⟨s,i,v⟩ := d
  refine ⟨fun h => ?_,fun h => ?_⟩
  · cases s <;> simp_all [Softmax.requestPhase, Softmax.time, Lib.Slots.enter]
  · cases s <;> simp_all [Softmax.requestPhase, Softmax.time, Lib.Slots.reuse,
      Lib.Slots.softmax, Lib.Slots.frame, Lib.Slots.stride, Lib.Slots.finish] <;> omega

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end
end

/-! ## Softmax.Export.RescaleBound -/

section

public section

/-! # The rescale store is in a round below the number of blocks

The store of pc 2328 is at the site `stO` of the loop, past the score poll of its round, and the
loop's counter is below the number of blocks there. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem site_2328_RescaleBound (s : Site) (h : s.pc = 2328) : s = .stO := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- **A rescale store follows at most as many score polls as there are blocks.** -/
public theorem rescale_round_le {Q L m X g k a vals sh} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some ⟨2328, .tc (.st a vals sh)⟩) :
    V5.pollRound 1257 ((X.tr g).take k) ≤ Lib.blocksOf Q L (g / L.block) := by
  have clean : ∀ f, (Event.mk 2328 (.tc (.st a vals sh))).kind ≠ .ub f := fun _ => nofun
  obtain ⟨w, ent, d, n, hs, pc⟩ := at_site hp hX he clean (by show 574 < 2328; omega)
    (by show 2328 < 2331; omega)
  have hg := lt_of_get hX he
  have hle := (List.getElem?_eq_some_iff.mp he).1.le
  have tbl := reached_table hf hg (noUbBefore_of_get hX he) hs
  have ref := tbl.2
  change Softmax.Ref _ d (softCounts n) at ref
  have sc := congrArg Softmax.Cnt.s ref.ledger
  change n (.poll 1257) = d.i + d.site.afterS.toNat at sc
  have cnt : n (.poll 1257) = ((X.tr g).take k).countP (cls (.poll 1257)) := fcount hs _
  rw [cnt] at sc
  have site : d.site = .stO := site_2328_RescaleBound _ pc.symm
  have lim := reached_loop hp hX hg hle hs
  have below : d.i < ent.limit := tbl.1.1.loop (by simp [site]) (by simp [site]) (by simp [site])
    (fun j => by simp [site])
  have a1 : d.site.afterS = true := by simp [site, Softmax.Site.afterS]
  have pr : V5.pollRound 1257 ((X.tr g).take k) = d.i + d.site.afterS.toNat := sc
  rw [pr, a1, ← lim.1]
  simp only [Bool.toNat_true]
  omega

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end
end

/-! ## Softmax.Export.Time -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.V5.Progress

/-- The score poll begins in block zero. The first output poll is in block one. -/
private theorem wait_info {Q L m X g p l q ok ac sc} (hp : Pre Q L m) (hf : Follow Q L X)
    (hn : NextEv L kernel Assumptions.all m X g ⟨p,.wait l q ok ac sc⟩)
    (pcs : p=1257 ∨ p=2239) :
    let r := V5.pollRound p (X.tr g)
    ((if p=1257 then r else r+1) < Lib.blocksOf Q L (g/L.block)) ∧
    threadTime (scheduleV Q L) X g =
      (if p=1257 then Lib.Slots.scoreWait r else Lib.Slots.doneWait (r+1)) := by
  obtain ⟨s,hs,inv,pc,_⟩ := next_state hp hf hn (fun _ => nofun)
  change p = _ at pc
  obtain ⟨w,ent,d,n,rfl⟩ := (pc ▸ state_role s).softmax (by omega) (by omega)
  have limit : ent.limit = Lib.blocksOf Q L (g/L.block) := by
    obtain ⟨Y,hY,pre,get⟩ := hn
    apply reached_limit hp hY (V5.Frame.lt_of_get hY get) (List.getElem?_eq_some_iff.mp get).1.le
    exact (Frame5.stateAt_congr (C := thread Q L) (X := X) (Y := Y) (by simpa using pre :
      (Y.tr g).take (X.tr g).length = (X.tr g).take (X.tr g).length)).trans hs
  have ctl : Control.Inv ent (g % L.block) d := inv.1.1
  have ref : Ref _ d (softCounts n) := inv.2
  have counted (p) : n (.poll p) = V5.pollRound p (X.tr g) := by
    simpa only [List.take_length,cls,V5.pollRound] using fcount hs (.poll p)
  obtain ⟨site,i,v⟩ := d
  have only (s : Site) : (1257=s.pc → s=.waitS) ∧ (2239=s.pc → s=.waitO) := by
    cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
  rw [softmax_end hs]
  rcases pcs with rfl | rfl
  · obtain rfl := (only site).1 pc
    have h := (counted 1257).symm.trans (congrArg Cnt.s ref.ledger)
    change V5.pollRound 1257 (X.tr g) = i at h
    simp only [h,↓reduceIte]
    exact ⟨limit ▸ ctl.loop nofun nofun nofun (fun _ => nofun),rfl⟩
  · obtain rfl := (only site).2 pc
    have h := (counted 2239).symm.trans (congrArg Cnt.o ref.ledger)
    change V5.pollRound 2239 (X.tr g) = i-1 at h
    have pos : 0 < i := ref.oWait rfl
    have eq : i-1+1=i := by omega
    simp only [h,eq,show ¬ 2239=1257 by decide,↓reduceIte]
    exact ⟨limit ▸ ctl.loop nofun nofun nofun (fun _ => nofun),rfl⟩

public theorem wait_time {Q L m X g p l q ok ac sc} (hp : Pre Q L m) (hf : Follow Q L X)
    (hn : NextEv L kernel Assumptions.all m X g ⟨p,.wait l q ok ac sc⟩)
    (pcs : p=1257 ∨ p=2239) :
    let r := V5.pollRound p (X.tr g)
    threadTime (scheduleV Q L) X g =
      (if p=1257 then Lib.Slots.scoreWait r else Lib.Slots.doneWait (r+1)) :=
  (wait_info hp hf hn pcs).2

/-- An output poll waits for the preceding block, so its use count starts one behind. -/
public theorem wait_bound {Q L m X g p l q ok ac sc} (hp : Pre Q L m) (hf : Follow Q L X)
    (hn : NextEv L kernel Assumptions.all m X g ⟨p,.wait l q ok ac sc⟩)
    (pcs : p=1257 ∨ p=2239) :
    let r := V5.pollRound p (X.tr g)
    (if p=1257 then r else r+1) < Lib.blocksOf Q L (g/L.block) :=
  (wait_info hp hf hn pcs).1

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.Mem -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX.V5.Core (b32)
open PTX PTX.Proof

/-- Every observed event in the interior of the Softmax code is issued
by one of the four data warps. -/
public theorem data_site {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some e)
    (nu : ∀ f, e.kind≠.ub f) (lo : 574<e.pc) (hi : e.pc<2331) : g%L.block<128 := by
  obtain ⟨s,hs,_⟩ := Frame5.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX he (fun _ f h => nu f (congrArg Event.kind h))
    ⟨control_tracked hp hX g k (V5.Frame.lt_of_get hX he),fun _ _ => trivial⟩
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs nu
  obtain ⟨_,_,_,_,rfl⟩ := (pc ▸ state_role s).softmax lo hi
  exact data_warp hp hX (List.getElem?_eq_some_iff.mp he).1.le hs

/-- The four warps publish their minima into consecutive shared words.
Warps 0 and 1 reuse the two words that the Prologue published at PC 571. -/
public theorem scratch_store {Q L m X g k a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k) = some ⟨2250,.wr a bs⟩) :
    a.loc = ⟨.shared,g/L.block,L.sharedBase+212992+(g%L.block/32%4)*4⟩ ∧ a.size=4 := by
  obtain ⟨-,ent,y,-,t,ins,o,-,-,-,pc,ht,hc,fire,-⟩ :=
    Data.soft_fired5 hp hX he (by simp) (show 574 < 2250 by decide) (show 2250 < 2331 by decide)
  obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2250))
  have reg := Data.adr_at (pc := 2250) ht pc .a1533 (by decide +kernel)
  have sub := (softVal_plain ht).1
  let addr := L.sharedBase+212992+(g%L.block/32%4)*4
  have bound := hp.sharedRange
  change L.sharedBase+213340≤2^18 at bound
  have small : addr<2^32 := by dsimp [addr]; omega
  change t.regs 1533 = some (b32 (addr%2^32)) at reg
  rw [Nat.mod_eq_of_lt small] at reg
  generalize Assumptions.all = A at fire
  have shape := V5.Domain.fires_stv32 (A := A) (g := g) (L := L) (e := ⟨2250,.wr a bs⟩)
    (pc := 2250) (srcs := [.reg 1534]) (ik := .b) (o := o) reg small (Or.inl rfl)
  generalize eventTmpl A L g t _ = tmpl at shape fire
  obtain ⟨loc,size⟩ := shape (by assumption) a bs rfl
  simpa [sub,addr] using And.intro loc size

/-- Each lane reads the four-byte word indexed by its lane number modulo four. -/
public theorem scratch_read {Q L m X g k a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k) = some ⟨2252,.rd a bs⟩) :
    a.loc = ⟨.shared,g/L.block,L.sharedBase+212992+(g%L.block%4)*4⟩ ∧ a.size=4 := by
  obtain ⟨-,ent,y,-,t,ins,o,-,-,-,pc,ht,hc,fire,-⟩ :=
    Data.soft_fired5 hp hX he (by simp) (show 574 < 2252 by decide) (show 2252 < 2331 by decide)
  obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2252))
  have reg := Data.adr_at (pc := 2252) ht pc .a500 (by decide +kernel)
  have sub := (softVal_plain ht).1
  let addr := L.sharedBase+(g%L.block%4)*4
  have bound := hp.sharedRange
  change L.sharedBase+213340≤2^18 at bound
  have small : addr+212992<2^32 := by dsimp [addr]; omega
  change t.regs 500 = some (b32 (addr%2^32)) at reg
  rw [Nat.mod_eq_of_lt (show addr<2^32 by omega)] at reg
  cases o with
  | none => rcases V5.fires_none_ends fire with ⟨_,bad⟩|bad <;> cases bad
  | some u =>
    generalize Assumptions.all = A at fire
    have loc := Export.V5Ops.fires_ld_shared (A := A) (L := L) (g := g) (ik := .b) (d := 1542)
      (pc := 2252) (e := ⟨2252,.rd a bs⟩) (u := u) reg small sub
    have size := Export.V5Ops.fires_ld_shared_size (A := A) (L := L) (g := g) (ik := .b) (d := 1542)
      (pc := 2252) (e := ⟨2252,.rd a bs⟩) (u := u) reg small sub
    generalize eventTmpl A L g t _ = tmpl at loc size fire
    obtain ⟨_,_,eq,addrEq,_⟩ := loc (by assumption)
    cases eq
    exact ⟨by simpa [addr,Nat.add_right_comm] using addrEq, size (by assumption) _ _ rfl⟩

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.StoreRank -/

section

public section

/-! # The probability stores before a rendezvous of a softmax lane, by round

At an event of the softmax loop at site `s` of round `i` the lane has polled `s_ready`
`i + 1` times once past the score load and made `i` probability stores, one more once past the
store. So the stores before the rendezvous at pc 1012 of round `i` are those of the rounds
`0 … i`, each exactly once (`store_of_round`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g j : Nat}

private theorem soft_ledger (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) {pc k} (he : X.get (g, j) = some ⟨pc, k⟩) (hk : ∀ f, k ≠ .ub f)
    (lo : 574 < pc) (hi : pc < 2331) :
    ∃ (s : Site) (i : Nat), pc = s.pc ∧
      V5.pollRound 1257 ((X.tr g).take j) = i + s.afterS.toNat ∧
      ((X.tr g).take j).countP (fun x => x.pc == 1009) = i + (afterTmemSt s).toNat := by
  obtain ⟨w, ent, d, n', hs, hpd⟩ := at_site hp hX he hk lo hi
  have hg := V5.Frame.lt_of_get hX he
  have tbl := reached_table hf hg (noUbBefore_of_get hX he) hs
  have cnt (key : Cls) : n' key = ((X.tr g).take j).countP (cls key) := fcount hs key
  have ref := tbl.2
  change Softmax.Ref _ d (softCounts n') at ref
  have sc := congrArg Softmax.Cnt.s ref.ledger
  change n' (.poll 1257) = d.i + d.site.afterS.toNat at sc
  rw [cnt] at sc
  have hle := (List.getElem?_eq_some_iff.mp he).1.le
  obtain ⟨cntInv, -⟩ := tc_inv hp hX hf hg hle hs (noUbBefore_of_get hX he)
  have c9 := cntInv 1009 (by simp [Lib.dataPcs])
  simp only [Softmax.softCount] at c9
  rw [cnt] at c9
  refine ⟨d.site, d.i, hpd, sc, ?_⟩
  simp only [cls] at c9
  exact c9

private theorem site_1012_StoreRank (s : Site) (h : s.pc = 1012) :
    s.afterS = true ∧ afterTmemSt s = true := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem site_1009_StoreRank (s : Site) (h : s.pc = 1009) :
    s.afterS = true ∧ afterTmemSt s = false := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- **Every round up to a rendezvous at pc 1012 has its probability store before it.** -/
theorem store_of_round (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) {c : Option Nat} (bar : X.get (g, j) = some ⟨1012, .bar 0 c .sync⟩)
    (nu : NoUbBefore X g j) {i r : Nat} (rd : V5.pollRound 1257 ((X.tr g).take j) = i + 1)
    (hr : r ≤ i) :
    ∃ k kd, k < j ∧ X.get (g, k) = some ⟨1009, kd⟩ ∧ (∀ f, kd ≠ .ub f) ∧
      V5.pollRound 1257 ((X.tr g).take k) = r + 1 := by
  obtain ⟨s, i0, hs, h1, h2⟩ := soft_ledger hp hX hf bar (fun f => nofun) (by omega) (by omega)
  obtain ⟨a1, a2⟩ := site_1012_StoreRank s hs.symm
  simp only [a1, a2, Bool.toNat_true] at h1 h2
  obtain ⟨k, hk, e, hget, hpe, hc⟩ := exists_rank (fun x : Event => x.pc == 1009) (X.tr g) j r
    (by omega)
  have he : X.get (g, k) = some e := hget
  have hpc : e.pc = 1009 := by simpa using hpe
  obtain ⟨pc, kd⟩ := e
  simp only at hpc
  subst hpc
  have clean := nu k hk _ he
  obtain ⟨s', i1, hs', h3, h4⟩ := soft_ledger hp hX hf he clean (by omega) (by omega)
  obtain ⟨b1, b2⟩ := site_1009_StoreRank s' hs'.symm
  simp only [b1, b2, Bool.toNat_true, Bool.toNat_false] at h3 h4
  exact ⟨k, kd, hk, he, clean, by omega⟩

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end
end

/-! ## Softmax.Export.RescaleData -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.Proof Control

private theorem site_2253 (s : Site) (h : s.pc=2253) : s=.shfl11 := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem site_2255 (s : Site) (h : s.pc=2255) : s=.shfl12 := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem site_2252 (s : Site) (h : s.pc=2252) : s=.ldL := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

set_option maxRecDepth 10000 in
private theorem pred_shfl12 {ent L g ev} {d dn : D}
    (step : Control.next ent L g d ev=some (some dn)) (site : dn.site=.shfl12) :
    d.site=.shfl11 ∧ ∃ m a b c ok, ev.kind=.shfl m a b c dn.held.peer ok ∧
      dn.held.word=d.held.word := by
  obtain ⟨s,i,v⟩ := d
  cases s <;> simp only [Control.next,advance,loopSite] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals first | (simp at site; done) | exact ⟨rfl,_,_,_,_,_,by assumption,rfl⟩

set_option maxRecDepth 10000 in
private theorem pred_shfl11 {ent L g ev} {d dn : D}
    (step : Control.next ent L g d ev=some (some dn)) (site : dn.site=.shfl11) :
    d.site=.ldL ∧ ∃ x bs, ev.kind=.rd x bs ∧ dn.held.word=Lib.loadWord bs := by
  obtain ⟨s,i,v⟩ := d
  cases s <;> simp only [Control.next,advance,loopSite] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals first | (simp at site; done) | exact ⟨rfl,_,_,by assumption,rfl⟩

private theorem word_of (ent : Entry) (L : Launch) (g : Nat) (d : D) :
    valueOf ent L g d 1544=Lib.minWord d.held.word d.held.peer := by simp [valueOf]

private theorem word_1542 (ent : Entry) (L : Launch) (g : Nat) (d : D) :
    valueOf ent L g d 1542=d.held.word := by simp [valueOf]

/-- The second decision shuffle is a butterfly with offset one. -/
public theorem shuffle_2255_shape {Q L m X g k mode a b c recv ok} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (get : X.get (g,k)=some ⟨2255,.shfl mode a b c recv ok⟩) : mode=.bfly ∧ b=1 ∧ c=31 := by
  have clean : ∀ f, (Event.mk 2255 (.shfl mode a b c recv ok)).kind≠.ub f := fun _ => nofun
  obtain ⟨w,ent,d,n,hs,pc⟩ := at_site hp hX get clean (by show 574<2255; decide)
    (by show 2255<2331; decide)
  have site : d.site=.shfl12 := site_2255 _ pc.symm
  obtain ⟨_,_,mode',bval,cval⟩ := operand hX hp get (ev := ⟨2255,.shfl mode a b c recv ok⟩) rfl
    (show d.site.pc=2255 from pc.symm) hs (code_at% 2255)
    (fun _ => ⟨_,rfl,rfl⟩)
  exact ⟨mode',bval,cval⟩

/-- The decision's two shuffles: the word read at pc 2252 is the first one's operand, and the
second one sends the minimum of that word and what the first received. -/
public theorem rescale_data {Q L m X g k a b c recv ok} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (get : X.get (g,k)=some ⟨2255,.shfl .bfly a b c recv ok⟩) :
    ∃ j ac bs p ok₁, k=j+2 ∧ X.get (g,j)=some ⟨2252,.rd ac bs⟩ ∧
      X.get (g,j+1)=some ⟨2253,.shfl .bfly (Lib.loadWord bs) 2 31 p ok₁⟩ ∧
      a=Lib.minWord (Lib.loadWord bs) p ∧ b=1 ∧ c=31 := by
  have clean : ∀ f, (Event.mk 2255 (.shfl .bfly a b c recv ok)).kind≠.ub f := fun _ => nofun
  obtain ⟨w,ent,d,n,hs,pc⟩ := at_site hp hX get clean (by show 574<2255; decide)
    (by show 2255<2331; decide)
  have site : d.site=.shfl12 := site_2255 _ pc.symm
  have later : d≠{} := by rintro rfl; exact absurd site (by decide)
  obtain ⟨val,-,-,bval,cval⟩ := operand hX hp get (ev := ⟨2255,.shfl .bfly a b c recv ok⟩) rfl
    (show d.site.pc=2255 from pc.symm) hs (code_at% 2255) (fun _ => ⟨_,rfl,rfl⟩)
  replace val := val (by rw [site]; simp) (by rw [site]; rfl)
  have len := (List.getElem?_eq_some_iff.mp get).1.le
  obtain ⟨u,old,cnt,ev1,eq1,st1,get1,step1⟩ := soft_prev len later hs
  obtain ⟨osite,m1,a1,b1,c1,ok1,kind1,word1⟩ := pred_shfl12 step1 site
  have clean1 := Frame5.noUbBefore_of_get hX get u (by omega) ev1 get1
  have pc1 := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX get1 st1 clean1
  have ev1_pc : ev1.pc=2253 := by
    change ev1.pc=old.site.pc at pc1
    rw [osite] at pc1
    exact pc1
  obtain ⟨-,val1,mode1,b1v,c1v⟩ := operand hX hp get1 kind1
    (show old.site.pc=2253 by rw [osite]; rfl) st1 (code_at% 2253) (fun _ => ⟨_,rfl,rfl⟩)
  replace val1 := val1 osite rfl
  have later1 : old≠{} := by rintro rfl; exact absurd osite (by decide)
  obtain ⟨u2,old2,cnt2,ev2,eq2,st2,get2,step2⟩ := soft_prev (by omega) later1 st1
  obtain ⟨osite2,x,bs,kind2,word2⟩ := pred_shfl11 step2 osite
  have clean2 := Frame5.noUbBefore_of_get hX get u2 (by omega) ev2 get2
  have pc2 := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX get2 st2 clean2
  have ev2_pc : ev2.pc=2252 := by
    change ev2.pc=old2.site.pc at pc2
    rw [osite2] at pc2
    exact pc2
  have e1 : ev1=⟨2253,.shfl .bfly a1 2 31 d.held.peer ok1⟩ := by
    obtain ⟨p1,k1⟩ := ev1
    cases ev1_pc
    cases kind1
    cases mode1
    cases b1v
    cases c1v
    rfl
  have e2 : ev2=⟨2252,.rd x bs⟩ := by
    obtain ⟨p2,k2⟩ := ev2
    cases ev2_pc
    cases kind2
    rfl
  have wd : a1=Lib.loadWord bs := val1.trans word2
  refine ⟨u2,x,bs,d.held.peer,ok1,by omega,e2 ▸ get2,?_,?_,bval,cval⟩
  · rw [wd] at e1
    have : u2+1=u := by omega
    rw [this]
    exact e1 ▸ get1
  · rw [val,word1,word2]

private theorem late_site (s : Site)
    (h : s.pc=1261 ∨ s.pc=1838 ∨ s.pc=2242 ∨ s.pc=2244 ∨ s.pc=2246 ∨ s.pc=2248 ∨ s.pc=2253 ∨
      s.pc=2255 ∨ s.pc=2234) :
    s=.shfl4 ∨ s=.shfl5 ∨ s=.shfl7 ∨ s=.shfl8 ∨ s=.shfl9 ∨ s=.shfl10 ∨ s=.shfl11 ∨
      s=.shfl12 ∨ s=.shfl6 := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- No data lane of the warp has exited before the rescale decision's shuffles of a lane that
has not: the decision runs in a loop round below the launch's trip count, and a lane exits only
after the last round. -/
public theorem decision_not_exited {Q L m X g k h n mode a b c recv ok pc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (get : X.get (g,k)=some ⟨pc,.shfl mode a b c recv ok⟩)
    (late : pc=1838 ∨ pc=2242 ∨ pc=2244 ∨ pc=2246 ∨ pc=2248 ∨ pc=2253 ∨ pc=2255 ∨ pc=2234)
    (count : ((X.tr g).take k).countP Execution.isShfl=n)
    (lh : h%L.block<128) (cta : h/L.block=g/L.block) : ¬ ShflExited X h n := by
  rintro ⟨v,pc',exit,low⟩
  obtain ⟨total,-⟩ := exit_shuffles hp hX exit lh
  rw [cta] at total
  have clean : ∀ f, (Event.mk pc (.shfl mode a b c recv ok)).kind≠.ub f := fun _ => nofun
  have hg := V5.Frame.lt_of_get hX get
  obtain ⟨w,ent,d,cnt,hs,at_pc⟩ := at_site hp hX get clean (by show 574<pc; omega)
    (by show pc<2331; omega)
  have len := (List.getElem?_eq_some_iff.mp get).1.le
  have nu := Frame5.noUbBefore_of_get hX get
  have ord := shfl_ordinal hp hX len hs nu
  have limit := reached_limit hp hX hg len hs
  have inv := reached_table hf hg nu hs
  have site := late_site d.site (by rw [←at_pc]; exact Or.inr late)
  have q : Control.Inv ent (g%L.block) d := inv.1.1
  have below : d.i<ent.limit := by
    rcases site with h|h|h|h|h|h|h|h|h <;> exact q.loop (by rw [h]; nofun) (by rw [h]; nofun)
      (by rw [h]; nofun) (fun _ => by rw [h]; nofun)
  have cnt_eq : cnt .shfl=((X.tr g).take k).countP Execution.isShfl := fcount hs _
  have prev := shfl_previous hp hX len hs nu
  simp only [shflCount] at ord
  rw [limit] at below
  have small : (1≤shflInRound d.site d.i ∧ shflInRound d.site d.i≤2) ∨
      (shflInRound d.site d.i≤8 ∧ 0<d.i) ∨ shflInRound d.site d.i=0 := by
    rcases site with h|h|h|h|h|h|h|h|h <;>
      first
      | (simp [h, shflInRound]; done)
      | exact .inr (.inl ⟨by simp [h, shflInRound], prev (by rw [h]; rfl)⟩)
  have step : Lib.shflBase d.i+shflInRound d.site d.i<Lib.shflBase (d.i+1) := by
    unfold Lib.shflBase
    split <;> split <;> omega
  have mono : Lib.shflBase (d.i+1)≤Lib.shflBase (Lib.blocksOf Q L (g/L.block)) := by
    unfold Lib.shflBase
    split <;> split <;> omega
  omega

private theorem shuffle_site (s : Site) (h : s.pc ∈ Lib.shflPcs) : s.isShuffle=true := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem prologue_shuffle (s : Prologue.Site) (h : s.pc ∈ Lib.shflPcs) :
    s.isShuffle=true := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem prologue_psh (s : Prologue.Site) (h : s.isShuffle=true) :
    s.pc ∈ [202,244,286] := by
  cases s <;> simp [Prologue.Site.isShuffle] at h
  rename_i b
  fin_cases b <;> decide +kernel

private theorem prologue_position (p : Nat) (s : Prologue.Site) (h : s.isShuffle=true) :
    Prologue.shflPosition p s≤2 := by
  cases s <;> simp [Prologue.Site.isShuffle] at h
  rename_i b
  have := b.isLt
  simp only [Prologue.shflPosition]
  omega

private theorem shuffle_unique {sx sq : Site} {i i' : Nat}
    (dec : sx=.shfl4 ∨ sx=.shfl5 ∨ sx=.shfl7 ∨ sx=.shfl8 ∨ sx=.shfl9 ∨ sx=.shfl10 ∨
      sx=.shfl11 ∨ sx=.shfl12 ∨ sx=.shfl6)
    (pos : needsPrevious sx=true → 0 < i) (pos' : needsPrevious sq=true → 0 < i')
    (shuffle : sq.isShuffle=true)
    (same : Lib.shflBase i' + shflInRound sq i' = Lib.shflBase i + shflInRound sx i) :
    sq = sx := by
  rcases dec with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases sq <;>
    simp [Site.isShuffle] at shuffle <;>
    simp only [shflInRound,Lib.shflBase] at same <;> split at same <;> split at same <;>
    first | rfl | (exfalso; omega) | (exfalso; have := pos' rfl; omega) |
      (exfalso; have := pos rfl; omega)

set_option maxRecDepth 10000 in
/-- The partner of a broadcast, butterfly or decision shuffle, with the same shuffle count, is a
shuffle of the same site or a prologue broadcast: a data lane's `n`-th shuffle is at a site fixed
by `n`. -/
public theorem partner_site {Q L m X g k q j pc pc' mode a b c recv ok mode' a' b' c' recv' ok'}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (get : X.get (g,k)=some ⟨pc,.shfl mode a b c recv ok⟩)
    (late : pc=1261 ∨ pc=1838 ∨ pc=2242 ∨ pc=2244 ∨ pc=2246 ∨ pc=2248 ∨ pc=2253 ∨ pc=2255 ∨
      pc=2234)
    (low : q%L.block<128) (cta : q/L.block=g/L.block)
    (get' : X.get (q,j)=some ⟨pc',.shfl mode' a' b' c' recv' ok'⟩)
    (count : ((X.tr q).take j).countP Execution.isShfl=
      ((X.tr g).take k).countP Execution.isShfl) : pc'=pc ∨ pc'∈[202,244,286] := by
  have clean : ∀ f, (Event.mk pc (.shfl mode a b c recv ok)).kind≠.ub f := fun _ => nofun
  have hg := V5.Frame.lt_of_get hX get
  obtain ⟨w,ent,d,cnt,hs,at_pc⟩ := at_site hp hX get clean (by show 574<pc; omega)
    (by show pc<2331; omega)
  have len := (List.getElem?_eq_some_iff.mp get).1.le
  have nu := Frame5.noUbBefore_of_get hX get
  have ord := shfl_ordinal hp hX len hs nu
  have limit := reached_limit hp hX hg len hs
  have inv := reached_table hf hg nu hs
  have site := late_site d.site (by rw [←at_pc]; exact late)
  have prev := shfl_previous hp hX len hs nu
  have inv0 : Control.Inv ent (g%L.block) d := inv.1.1
  have below : d.i<ent.limit := by
    rcases site with h|h|h|h|h|h|h|h|h <;> exact inv0.loop (by rw [h]; nofun) (by rw [h]; nofun)
      (by rw [h]; nofun) (fun _ => by rw [h]; nofun)
  have cnt_eq : cnt .shfl=((X.tr g).take k).countP Execution.isShfl := fcount hs _
  simp only [shflCount] at ord
  rw [limit] at below
  have dsite := site
  have big : 1+Iface.preloadCount Q L (g/L.block)+Lib.shflBase d.i≤
      ((X.tr g).take k).countP Execution.isShfl := by
    rw [←cnt_eq,ord]
    simp only [shflInRound]
    omega
  have up : ((X.tr g).take k).countP Execution.isShfl≤
      1+Iface.preloadCount Q L (g/L.block)+Lib.shflBase d.i+shflInRound d.site d.i := by
    rw [←cnt_eq,ord]
    omega
  have small : (1≤shflInRound d.site d.i ∧ shflInRound d.site d.i≤2) ∨
      (shflInRound d.site d.i≤8 ∧ 0<d.i) ∨ shflInRound d.site d.i=0 := by
    rcases site with h|h|h|h|h|h|h|h|h <;>
      first
      | (simp [h, shflInRound]; done)
      | exact .inr (.inl ⟨by simp [h, shflInRound], prev (by rw [h]; rfl)⟩)
  have step : Lib.shflBase d.i+shflInRound d.site d.i<Lib.shflBase (d.i+1) := by
    unfold Lib.shflBase
    split <;> split <;> omega
  have base : 0<d.i → 3≤Lib.shflBase d.i := by
    unfold Lib.shflBase
    split <;> omega
  have mono : Lib.shflBase (d.i+1)≤Lib.shflBase (Lib.blocksOf Q L (g/L.block)) := by
    unfold Lib.shflBase
    split <;> split <;> omega
  have hq := V5.Frame.lt_of_get hX get'
  have clean' : ∀ f, (Event.mk pc' (.shfl mode' a' b' c' recv' ok')).kind≠.ub f := fun _ => nofun
  have nu2 : ∀ pc f, (Event.mk pc' (.shfl mode' a' b' c' recv' ok'))≠⟨pc,.ub f⟩ :=
    fun _ f eq => clean' f (congrArg Event.kind eq)
  obtain ⟨s,hs',_⟩ := Frame5.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX get' nu2 ⟨control_tracked hp hX q j hq,fun _ _ => trivial⟩
  have loc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX get' hs' clean'
  have len' := (List.getElem?_eq_some_iff.mp get').1.le
  have nuq := Frame5.noUbBefore_of_get hX get'
  have listed : pc'∈Lib.shflPcs := by
    have := Lib.shfl_event hX get' (fun _ => nofun)
    simpa [Execution.isShfl] using this
  have pre : Iface.preloadCount Q L (q/L.block)=Iface.preloadCount Q L (g/L.block) := by
    rw [cta]
  obtain ⟨s,n⟩ := s
  rcases s with s|⟨r,d'⟩
  · have one := shfl_startup_exact hp hX len' hs' nuq
    have two : n .shfl=((X.tr g).take k).countP Execution.isShfl :=
      (fcount hs' Cls.shfl).trans count
    obtain ⟨st,tt,xx,ww⟩ := s
    cases st with
    | enter r =>
      exfalso
      change pc'=Startup.Entry.pc r at loc
      subst loc
      cases r <;> revert listed <;> decide
    | _ => (dsimp only at one; omega)
  rcases r with r|r
  swap
  · exfalso
    change pc'=Startup.Entry.pc r at loc
    subst loc
    cases r <;> revert listed <;> decide
  cases r with
  | dispatch =>
    obtain ⟨wide,_⟩ := worker_warp hp hX len' hs'
    change 128≤q%L.block at wide
    omega
  | prologue w' =>
    rcases d' with d'|⟨ent',d'|⟨⟨⟩,d'⟩⟩
    · have shuf : d'.site.isShuffle=true := prologue_shuffle _ (by
        change pc'=_ at loc; rw [loc] at listed; exact listed)
      have hpc' : pc'∈[202,244,286] := by
        change pc'=d'.site.pc at loc
        rw [loc]
        exact prologue_psh _ shuf
      exact Or.inr hpc'
    · have ordq : n .shfl=1+Iface.preloadCount Q L (q/L.block)+Softmax.shflCount d' :=
        shfl_ordinal hp hX len' hs' nuq
      have lim := reached_limit hp hX hq len' hs'
      have shuf : d'.site.isShuffle=true := shuffle_site _ (by
        change pc'=_ at loc; rw [loc] at listed; exact listed)
      have two : n .shfl=((X.tr g).take k).countP Execution.isShfl :=
        (fcount hs' Cls.shfl).trans count
      simp only [shflCount] at ordq
      rw [pre] at ordq
      change pc'=d'.site.pc at loc
      have same : Lib.shflBase d'.i+shflInRound d'.site d'.i=
          Lib.shflBase d.i+shflInRound d.site d.i := by omega
      have eq := shuffle_unique dsite prev (shfl_previous hp hX len' hs' nuq) shuf same
      exact Or.inl (by rw [loc,eq,←at_pc])
    · have bound : 1+Iface.preloadCount Q L (q/L.block)+Lib.shflBase ent'.limit≤n .shfl :=
        shfl_epilogue hp hX len' hs' nuq
      have lim := reached_limit hp hX hq len' hs'
      have two : n .shfl=((X.tr g).take k).countP Execution.isShfl :=
        (fcount hs' Cls.shfl).trans count
      rw [lim,cta] at bound
      omega

/-- The partner of a butterfly or decision shuffle is a shuffle of the same site. -/
public theorem partner_pc_late {Q L m X g k q j pc pc' mode a b c recv ok mode' a' b' c' recv' ok'}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (get : X.get (g,k)=some ⟨pc,.shfl mode a b c recv ok⟩)
    (late : pc=1838 ∨ pc=2242 ∨ pc=2244 ∨ pc=2246 ∨ pc=2248 ∨ pc=2253 ∨ pc=2255 ∨ pc=2234)
    (low : q%L.block<128) (cta : q/L.block=g/L.block)
    (get' : X.get (q,j)=some ⟨pc',.shfl mode' a' b' c' recv' ok'⟩) (bf : mode'=.bfly)
    (count : ((X.tr q).take j).countP Execution.isShfl=
      ((X.tr g).take k).countP Execution.isShfl) : pc'=pc := by
  rcases partner_site hp hX hf get (Or.inr late) low cta get' count with h|h
  · exact h
  · obtain ⟨_,_,e⟩ := Export.psh_event hp hX get' (fun _ => nofun) h
    have := congrArg Event.kind e
    simp only at this
    cases this
    cases bf

/-- The partner of a rescale-decision shuffle is a shuffle of the same site. -/
public theorem partner_pc {Q L m X g k q j pc pc' mode a b c recv ok mode' a' b' c' recv' ok'}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (get : X.get (g,k)=some ⟨pc,.shfl mode a b c recv ok⟩) (decision : pc=2253 ∨ pc=2255)
    (low : q%L.block<128) (cta : q/L.block=g/L.block)
    (get' : X.get (q,j)=some ⟨pc',.shfl mode' a' b' c' recv' ok'⟩) (bf : mode'=.bfly)
    (count : ((X.tr q).take j).countP Execution.isShfl=
      ((X.tr g).take k).countP Execution.isShfl) : pc'=pc :=
  partner_pc_late hp hX hf get (by omega) low cta get' bf count

/-- The first decision shuffle sends the word loaded just before it. -/
public theorem word_data {Q L m X g k mode a b c recv ok} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (get : X.get (g,k)=some ⟨2253,.shfl mode a b c recv ok⟩) :
    ∃ j ac bs, k=j+1 ∧ X.get (g,j)=some ⟨2252,.rd ac bs⟩ ∧ a=Lib.loadWord bs ∧
      mode=.bfly ∧ b=2 ∧ c=31 := by
  have clean : ∀ f, (Event.mk 2253 (.shfl mode a b c recv ok)).kind≠.ub f := fun _ => nofun
  obtain ⟨w,ent,d,n,hs,pc⟩ := at_site hp hX get clean (by show 574<2253; decide)
    (by show 2253<2331; decide)
  have site : d.site=.shfl11 := site_2253 _ pc.symm
  obtain ⟨-,val,mval,bval,cval⟩ := operand hX hp get (ev := ⟨2253,.shfl mode a b c recv ok⟩) rfl
    (show d.site.pc=2253 from pc.symm) hs (code_at% 2253) (fun _ => ⟨_,rfl,rfl⟩)
  replace val := val site rfl
  have later : d≠{} := by rintro rfl; exact absurd site (by decide)
  have len := (List.getElem?_eq_some_iff.mp get).1.le
  obtain ⟨u,old,cnt,ev,eq,st,got,step⟩ := soft_prev len later hs
  obtain ⟨osite,x,bs,kind,word⟩ := pred_shfl11 step site
  have clean2 := Frame5.noUbBefore_of_get hX get u (by omega) ev got
  have pc2 := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX got st clean2
  have ev_pc : ev.pc=2252 := by
    change ev.pc=old.site.pc at pc2
    rw [osite] at pc2
    exact pc2
  have e : ev=⟨2252,.rd x bs⟩ := by
    obtain ⟨p2,k2⟩ := ev
    cases ev_pc
    cases kind
    rfl
  exact ⟨u,x,bs,by omega,e ▸ got,val.trans word,mval,bval,cval⟩

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.RescaleChain -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX Control

set_option maxRecDepth 10000 in
private theorem pred_ldO {ent L g ev} {d dn : D}
    (step : Control.next ent L g d ev=some (some dn)) (site : dn.site=.ldO) :
    d.site=.shfl12 ∧ ∃ m sent b c recv ok, ev.kind=.shfl m sent b c recv ok ∧
      skipRescale L g sent recv=false := by
  obtain ⟨s,i,v⟩ := d
  cases s <;> simp only [Control.next,advance,loopSite] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals first | (simp at site; done) |
    exact ⟨rfl,_,_,_,_,_,_,by assumption,by simpa using ‹¬skipRescale _ _ _ _ = true›⟩

set_option maxRecDepth 10000 in
private theorem pred_bar24 {ent L g ev} {d dn : D}
    (step : Control.next ent L g d ev=some (some dn)) (site : dn.site=.bar24) :
    d.site=.waitLdO := by
  obtain ⟨s,i,v⟩ := d
  cases s <;> simp only [Control.next,advance,loopSite] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals first | (simp at site; done) | rfl

set_option maxRecDepth 10000 in
private theorem pred_waitLdO {ent L g ev} {d dn : D}
    (step : Control.next ent L g d ev=some (some dn)) (site : dn.site=.waitLdO) :
    d.site=.ldO := by
  obtain ⟨s,i,v⟩ := d
  cases s <;> simp only [Control.next,advance,loopSite] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals first | (simp at site; done) | rfl

private theorem site_2326 (s : Site) (h : s.pc=2326) : s=.bar24 := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem site_999_RescaleChain (s : Site) (h : s.pc=999) : s=.bar20 := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- The preceding event of an event of the Softmax interior, with its state. -/
private theorem step_back {Q L m X g i e k w ent d cnt} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (get : X.get (g,i)=some e) (hk : k ≤ i)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (softState w ent d cnt))) (later : d≠{}) :
    ∃ u old cnt' ev, u+1=k ∧
      V5.Frame.stateAt (thread Q L) X g u=some (some (softState w ent old cnt')) ∧
      X.get (g,u)=some ev ∧ Control.next ent L g old ev=some (some d) ∧ ev.pc=old.site.pc ∧
      (∀ f, ev.kind≠.ub f) := by
  have len : k≤(X.tr g).length := hk.trans (List.getElem?_eq_some_iff.mp get).1.le
  obtain ⟨u,old,cnt',ev,eq,st,got,step⟩ := soft_prev len later hs
  have clean := Frame5.noUbBefore_of_get hX get u (by omega) ev got
  exact ⟨u,old,cnt',ev,eq,st,got,step,Frame5.event_pcU (fun g hg => thread_sound hp hg) hX got st
    clean,clean⟩

private theorem flat {Q L m X g u ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (get : X.get (g,u)=some ev)
    (clean : ∀ f, ev.kind≠.ub f) (zero : Lib.zeroSite ev.pc=false) :
    ((X.tr g).take (u+1)).countP (Execution.isBarId 0)=
      ((X.tr g).take u).countP (Execution.isBarId 0) := by
  have e := Lib.zero_event hX hp.block get clean
  have : (X.tr g)[u]?=some ev := get
  rw [List.take_add_one,this,List.countP_append]
  simp [e,zero]

private theorem not_empty {s : Site} (h : s≠.setMaxReg) (d : D) (e : d.site=s) : d≠{} := by
  rintro rfl
  exact h e.symm

/-- The optional rendezvous is reached only from a rescale decision that did not skip: its
second shuffle is three events earlier, with no barrier zero in between. -/
public theorem rescale_source {Q L m X g i c} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (bar : X.get (g,i)=some ⟨2326,.bar 0 c .sync⟩) :
    ∃ k a b' c' recv ok, k+3=i ∧ X.get (g,k)=some ⟨2255,.shfl .bfly a b' c' recv ok⟩ ∧
      Lib.rescaleSkip L a recv=false ∧
      ((X.tr g).take i).countP (Execution.isBarId 0)=
        ((X.tr g).take k).countP (Execution.isBarId 0) := by
  have clean : ∀ f, (Event.mk 2326 (.bar 0 c .sync)).kind≠.ub f := fun _ => nofun
  obtain ⟨w,ent,d,n,hs,pc⟩ := at_site hp hX bar clean (by show 574<2326; decide)
    (by show 2326<2331; decide)
  have site : d.site=.bar24 := site_2326 _ pc.symm
  obtain ⟨u1,o1,c1,e1,eq1,s1,g1,n1,p1,k1⟩ := step_back hp hX bar le_rfl hs
    (not_empty (by decide) d site)
  have t1 := pred_bar24 n1 site
  obtain ⟨u2,o2,c2,e2,eq2,s2,g2,n2,p2,k2⟩ := step_back hp hX bar (by omega) s1
    (not_empty (by decide) o1 t1)
  have t2 := pred_waitLdO n2 t1
  obtain ⟨u3,o3,c3,e3,eq3,s3,g3,n3,p3,k3⟩ := step_back hp hX bar (by omega) s2
    (not_empty (by decide) o2 t2)
  obtain ⟨t3,m3,a3,b3,c3',r3,ok3,kind3,skip3⟩ := pred_ldO n3 t2
  have pc3 : e3.pc=2255 := by rw [p3,t3]; rfl
  obtain ⟨p,kd⟩ := e3
  change p=2255 at pc3
  subst pc3
  cases kind3
  obtain ⟨rfl,-,-⟩ := shuffle_2255_shape hp hX g3
  refine ⟨u3,a3,b3,c3',r3,ok3,by omega,g3,(Control.skip_free L g a3 r3).symm.trans skip3,?_⟩
  have z1 : Lib.zeroSite e2.pc=false := by rw [p2,t2]; decide +kernel
  have z0 : Lib.zeroSite e1.pc=false := by rw [p1,t1]; decide +kernel
  have f2 := flat hp hX g2 k2 z1
  have f1 := flat hp hX g1 k1 z0
  have f3 : ((X.tr g).take (u3+1)).countP (Execution.isBarId 0)=
      ((X.tr g).take u3).countP (Execution.isBarId 0) := by
    have : (X.tr g)[u3]?=some ⟨2255,.shfl .bfly a3 b3 c3' r3 ok3⟩ := g3
    rw [List.take_add_one,this,List.countP_append]
    simp [Execution.isBarId]
  rw [eq1] at f1
  rw [eq2] at f2
  rw [eq3] at f3
  exact f1.trans (f2.trans f3)

/-- The mandatory rendezvous that follows a round's decision is preceded either by a skipped
decision, by the optional rendezvous, or by the first round's setup. -/
public theorem bar20_source {Q L m X g i c} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (bar : X.get (g,i)=some ⟨999,.bar 0 c .sync⟩) :
    (∃ k a b' c' recv ok, k+1=i ∧ X.get (g,k)=some ⟨2255,.shfl .bfly a b' c' recv ok⟩ ∧
      Lib.rescaleSkip L a recv=true ∧
      ((X.tr g).take i).countP (Execution.isBarId 0)=
        ((X.tr g).take k).countP (Execution.isBarId 0)) ∨
    (∃ u e, u+3=i ∧ X.get (g,u)=some e ∧ Execution.isBarId 0 e=true ∧ e.pc=2326 ∧
      ((X.tr g).take i).countP (Execution.isBarId 0)=
        ((X.tr g).take u).countP (Execution.isBarId 0)+1 ∧
      ∃ e2 e1, X.get (g,u+1)=some e2 ∧ e2.pc=2328 ∧ (∀ f, e2.kind≠.ub f) ∧
        X.get (g,u+2)=some e1 ∧ e1.pc=2329 ∧ (∀ f, e1.kind≠.ub f)) ∨
    mandatory ((X.tr g).take i)=0 := by
  have clean : ∀ f, (Event.mk 999 (.bar 0 c .sync)).kind≠.ub f := fun _ => nofun
  obtain ⟨w,ent,d,n,hs,pc⟩ := at_site hp hX bar clean (by show 574<999; decide)
    (by show 999<2331; decide)
  have site : d.site=.bar20 := site_999_RescaleChain _ pc.symm
  obtain ⟨u1,o1,c1,e1,eq1,s1,g1,n1,p1,k1⟩ := step_back hp hX bar le_rfl hs
    (not_empty (by decide) d site)
  rcases pred_bar20 n1 site with ⟨t1,m1,a1,b1,cc1,r1,ok1,kind1,skip1⟩|t1|⟨t1,zero⟩
  · left
    have pc1 : e1.pc=2255 := by rw [p1,t1]; rfl
    obtain ⟨p,kd⟩ := e1
    change p=2255 at pc1
    subst pc1
    cases kind1
    obtain ⟨rfl,-,-⟩ := shuffle_2255_shape hp hX g1
    refine ⟨u1,a1,b1,cc1,r1,ok1,eq1,g1,(Control.skip_free L g a1 r1).symm.trans skip1,?_⟩
    rw [←eq1]
    have : (X.tr g)[u1]?=some ⟨2255,.shfl .bfly a1 b1 cc1 r1 ok1⟩ := g1
    rw [List.take_add_one,this,List.countP_append]
    simp [Execution.isBarId]
  · right; left
    obtain ⟨u2,o2,c2,e2,eq2,s2,g2,n2,p2,k2⟩ := step_back hp hX bar (by omega) s1
      (not_empty (by decide) o1 t1)
    have t2 := pred_waitStO n2 t1
    obtain ⟨u3,o3,c3,e3,eq3,s3,g3,n3,p3,k3⟩ := step_back hp hX bar (by omega) s2
      (not_empty (by decide) o2 t2)
    have t3 := pred_stO n3 t2
    have z1 : Lib.zeroSite e1.pc=false := by rw [p1,t1]; decide +kernel
    have z2 : Lib.zeroSite e2.pc=false := by rw [p2,t2]; decide +kernel
    have pc3 : e3.pc=2326 := by rw [p3,t3]; rfl
    have bar3 : Execution.isBarId 0 e3=true := by
      rw [Lib.zero_event hX hp.block g3 k3,pc3]; decide +kernel
    refine ⟨u3,e3,by omega,g3,bar3,pc3,?_,e2,e1,by rw [eq3]; exact g2,by rw [p2,t2]; rfl,k2,
      by rw [show u3+2=u1 by omega]; exact g1,by rw [p1,t1]; rfl,k1⟩
    have f1 := flat hp hX g1 k1 z1
    have f2 := flat hp hX g2 k2 z2
    have : (X.tr g)[u3]?=some e3 := g3
    have f3 : ((X.tr g).take (u3+1)).countP (Execution.isBarId 0)=
        ((X.tr g).take u3).countP (Execution.isBarId 0)+1 := by
      rw [List.take_add_one,this,List.countP_append]
      simp [bar3]
    rw [eq1] at f1
    rw [eq2] at f2
    rw [eq3] at f3
    omega
  · right; right
    have len := (List.getElem?_eq_some_iff.mp bar).1.le
    have fixed := soft_fixed_total hp hX len hs (Frame5.noUbBefore_of_get hX bar)
    have count (key : Cls) : n key=((X.tr g).take i).countP (cls key) := fcount hs key
    simp only [count,fixedCount,site] at fixed
    change mandatory ((X.tr g).take i)+2=4*d.i+2 at fixed
    have : d.i=0 := zero
    omega

private theorem site_2260_RescaleChain (s : Site) (h : s.pc=2260) : s=.ldO := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem site_1009_RescaleChain (s : Site) (h : s.pc=1009) : s=.tmemSt := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- The O load of a rescale is reached only from a rescale decision that did not skip: its second
shuffle is the event before, with no barrier zero in between. -/
public theorem ldO_source {Q L m X g i k} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (get : X.get (g,i)=some ⟨2260,k⟩)
    (clean : ∀ f, k≠.ub f) :
    ∃ u a b' c' recv ok, u+1=i ∧ X.get (g,u)=some ⟨2255,.shfl .bfly a b' c' recv ok⟩ ∧
      Lib.rescaleSkip L a recv=false ∧
      ((X.tr g).take i).countP (Execution.isBarId 0)=
        ((X.tr g).take u).countP (Execution.isBarId 0) := by
  obtain ⟨w,ent,d,n,hs,pc⟩ := at_site hp hX get clean (by show 574<2260; decide)
    (by show 2260<2331; decide)
  have site : d.site=.ldO := site_2260_RescaleChain _ pc.symm
  obtain ⟨u1,o1,c1,e1,eq1,s1,g1,n1,p1,k1⟩ := step_back hp hX get le_rfl hs
    (not_empty (by decide) d site)
  obtain ⟨t3,m3,a3,b3,c3',r3,ok3,kind3,skip3⟩ := pred_ldO n1 site
  have pc3 : e1.pc=2255 := by rw [p1,t3]; rfl
  obtain ⟨p,kd⟩ := e1
  change p=2255 at pc3
  subst pc3
  cases kind3
  obtain ⟨rfl,-,-⟩ := shuffle_2255_shape hp hX g1
  refine ⟨u1,a3,b3,c3',r3,ok3,eq1,g1,(Control.skip_free L g a3 r3).symm.trans skip3,?_⟩
  have f3 : ((X.tr g).take (u1+1)).countP (Execution.isBarId 0)=
      ((X.tr g).take u1).countP (Execution.isBarId 0) := by
    have : (X.tr g)[u1]?=some ⟨2255,.shfl .bfly a3 b3 c3' r3 ok3⟩ := g1
    rw [List.take_add_one,this,List.countP_append]
    simp [Execution.isBarId]
  rw [eq1] at f3
  exact f3

/-- The P store is reached only from the mandatory rendezvous before it. -/
public theorem tmemSt_source {Q L m X g i k} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (get : X.get (g,i)=some ⟨1009,k⟩)
    (clean : ∀ f, k≠.ub f) :
    ∃ u e, u+1=i ∧ X.get (g,u)=some e ∧ e.pc=999 ∧ Execution.isBarId 0 e=true := by
  obtain ⟨w,ent,d,n,hs,pc⟩ := at_site hp hX get clean (by show 574<1009; decide)
    (by show 1009<2331; decide)
  have site : d.site=.tmemSt := site_1009_RescaleChain _ pc.symm
  obtain ⟨u1,o1,c1,e1,eq1,s1,g1,n1,p1,k1⟩ := step_back hp hX get le_rfl hs
    (not_empty (by decide) d site)
  have t1 := (pred_tmemSt n1 site).1
  have pc1 : e1.pc=999 := by rw [p1,t1]; rfl
  refine ⟨u1,e1,eq1,g1,pc1,?_⟩
  rw [Lib.zero_event hX hp.block g1 k1,pc1]
  decide +kernel

set_option maxRecDepth 10000 in
private theorem pred_arrive {ent L g ev} {d dn : D}
    (step : Control.next ent L g d ev=some (some dn)) (site : dn.site=.arrive) :
    d.site=.bar21 := by
  obtain ⟨s,i,v⟩ := d
  cases s <;> simp only [Control.next,advance,loopSite] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals first | (simp at site; done) | rfl

private theorem site_1013 (s : Site) (h : s.pc=1013) : s=.arrive := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- A probability publication follows the last mandatory rendezvous of its round directly. -/
public theorem arrive_source {Q L m X g i l tx cnt rel sc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (get : X.get (g,i)=some ⟨1013,.arrive l tx cnt rel sc⟩) :
    ∃ u c, u+1=i ∧ X.get (g,u)=some ⟨1012,.bar 0 c .sync⟩ := by
  have clean : ∀ f, (Event.mk 1013 (.arrive l tx cnt rel sc)).kind≠.ub f := fun _ => nofun
  obtain ⟨w,ent,d,n,hs,pc⟩ := at_site hp hX get clean (by show 574<1013; decide)
    (by show 1013<2331; decide)
  have site : d.site=.arrive := site_1013 _ pc.symm
  obtain ⟨u,o,c1,e,eq,s1,g1,n1,p1,k1⟩ := step_back hp hX get le_rfl hs
    (not_empty (by decide) d site)
  have t1 := pred_arrive n1 site
  have pc1 : e.pc=1012 := by rw [p1,t1]; rfl
  have bar := Lib.zero_event hX hp.block g1 k1
  rw [pc1,show Lib.zeroSite 1012=true by decide +kernel] at bar
  obtain ⟨p,kd⟩ := e
  change p=1012 at pc1
  subst pc1
  cases kd <;> simp [Execution.isBarId] at bar
  rename_i id c md
  subst bar
  obtain ⟨rfl,_⟩ := Lib.recorded_bar hX hp.block g1
  exact ⟨u,c,eq,g1⟩

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end
end

/-! ## Softmax.Export.ShufflePartner -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX

public theorem bfly_source (l b : Nat) (hl : l<32) (hb : b<32) :
    shflSource .bfly l b 31 = (l ^^^ b, true) := by
  have : l ^^^ b < 32 := Nat.xor_lt_two_pow (n:=5) hl hb
  simp [shflSource, Nat.mod_eq_of_lt hb]
  omega

public theorem count_succ {X : Execution} {g i : Nat} {e : Event} (get : X.get (g,i)=some e) :
    ((X.tr g).take (i+1)).countP Execution.isShfl=
      ((X.tr g).take i).countP Execution.isShfl+(if Execution.isShfl e then 1 else 0) := by
  have : (X.tr g)[i]?=some e := get
  rw [List.take_add_one,this,List.countP_append]
  simp

/-- A data lane at a butterfly or rescale-decision shuffle has a partner event: the source lane's
shuffle of the same ordinal, whose operand is what this lane received. The source lane never
exited first. -/
theorem decision_partner {Q L m X g k pc mode a b c recv ok} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (get : X.get (g,k)=some ⟨pc,.shfl mode a b c recv ok⟩)
    (late : pc=1838 ∨ pc=2242 ∨ pc=2244 ∨ pc=2246 ∨ pc=2248 ∨ pc=2253 ∨ pc=2255 ∨ pc=2234)
    (lane : g%L.block<128) :
    ∃ j pc' b' c' r' o', X.get (g-laneOf L g+(shflSource mode (laneOf L g) b c).1,j)=
        some ⟨pc',.shfl mode recv b' c' r' o'⟩ ∧
      ((X.tr (g-laneOf L g+(shflSource mode (laneOf L g) b c).1)).take j).countP
        Execution.isShfl=((X.tr g).take k).countP Execution.isShfl := by
  have hb : L.block%32=0 := by rw [hp.block]
  have src := Step.shflSource_lt mode (show laneOf L g<32 from Nat.mod_lt _ (by decide)) b c
  obtain ⟨_,hw,cta,_,_⟩ := Export.V5Facts.lane_facts hb (V5.Frame.lt_of_get hX get) rfl src
  obtain ⟨_,hit|gone⟩ := hX.shfl _ _ ((X.tr g).take k |>.countP Execution.isShfl) _ _ _ _ _ _ _
    get ⟨⟨_,_,_,_,_,_,_,get⟩,rfl⟩
  · obtain ⟨j,pc',b',c',r',o',rank,got⟩ := hit
    exact ⟨j,pc',b',c',r',o',got,rank.2⟩
  · exact (decision_not_exited hp hX hf get late rfl (by omega) cta gone).elim

/-- **The partner of a butterfly shuffle at a site of the late code**: the lane `b` away has the
shuffle of the same pc at the same ordinal, which sent what this lane received. -/
public theorem late_partner {Q L m X g k pc a b recv ok} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (get : X.get (g,k)=some ⟨pc,.shfl .bfly a b 31 recv ok⟩)
    (late : pc=1838 ∨ pc=2242 ∨ pc=2244 ∨ pc=2246 ∨ pc=2248 ∨ pc=2253 ∨ pc=2255 ∨ pc=2234)
    (hb : b<32) (lane : g%L.block<128) :
    ∃ j b' c' r' o', X.get (g-g%32+(g%32 ^^^ b),j)=some ⟨pc,.shfl .bfly recv b' c' r' o'⟩ ∧
      (g-g%32+(g%32 ^^^ b))%L.block<128 ∧ (g-g%32+(g%32 ^^^ b))/L.block=g/L.block ∧
      ((X.tr (g-g%32+(g%32 ^^^ b))).take j).countP Execution.isShfl=
        ((X.tr g).take k).countP Execution.isShfl := by
  have hk : L.block=256 := hp.block
  obtain ⟨j,pc',b',c',r',o',got,count⟩ := decision_partner hp hX hf get late lane
  have lane32 : laneOf L g=g%32 := by unfold laneOf; rw [hk]; omega
  rw [lane32] at got count
  rw [bfly_source _ _ (by omega) hb] at got count
  dsimp only at got count
  have x : g%32 ^^^ b<32 := Nat.xor_lt_two_pow (n:=5) (by omega) hb
  have low : (g-g%32+(g%32 ^^^ b))%L.block<128 := by rw [hk] at lane ⊢; omega
  have cta : (g-g%32+(g%32 ^^^ b))/L.block=g/L.block := by rw [hk]; omega
  obtain rfl := partner_pc_late hp hX hf get late low cta got rfl count
  exact ⟨j,b',c',r',o',got,low,cta,count⟩
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end
end

/-! ## Softmax.Export.Bar21Run -/

section

/-! # What precedes the last rendezvous of a round after the first

The rendezvous of pc 1012 of a round after the first follows the P store and its wait, the P store
the mandatory rendezvous of pc 999, and that one a skipped decision or the rescale store of the
round, all within the round's polls. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX Control

set_option maxRecDepth 10000 in
private theorem pred_bar21 {ent L g ev} {d dn : D}
    (step : Control.next ent L g d ev=some (some dn)) (site : dn.site=.bar21) :
    d.site=.tmemWait := by
  obtain ⟨s,i,v⟩ := d
  cases s <;> simp only [Control.next,advance,loopSite] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals first | (simp at site; done) | rfl

set_option maxRecDepth 10000 in
private theorem pred_tmemWait {ent L g ev} {d dn : D}
    (step : Control.next ent L g d ev=some (some dn)) (site : dn.site=.tmemWait) :
    d.site=.tmemSt := by
  obtain ⟨s,i,v⟩ := d
  cases s <;> simp only [Control.next,advance,loopSite] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals first | (simp at site; done) | rfl

private theorem site_1012_Bar21Run (s : Site) (h : s.pc=1012) : s=.bar21 := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem back_Bar21Run {Q L m X g i e k w ent d cnt} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (get : X.get (g,i)=some e) (hk : k ≤ i)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (softState w ent d cnt))) (later : d≠{}) :
    ∃ u old cnt' ev, u+1=k ∧
      V5.Frame.stateAt (thread Q L) X g u=some (some (softState w ent old cnt')) ∧
      X.get (g,u)=some ev ∧ Control.next ent L g old ev=some (some d) ∧ ev.pc=old.site.pc ∧
      (∀ f, ev.kind≠.ub f) := by
  have len : k≤(X.tr g).length := hk.trans (List.getElem?_eq_some_iff.mp get).1.le
  obtain ⟨u,old,cnt',ev,eq,st,got,step⟩ := soft_prev len later hs
  have clean := Frame5.noUbBefore_of_get hX get u (by omega) ev got
  exact ⟨u,old,cnt',ev,eq,st,got,step,Frame5.event_pcU (fun g hg => thread_sound hp hg) hX got st
    clean,clean⟩

/-- **A late round's last rendezvous follows a skipped decision or the rescale store.** -/
public theorem bar21_run {Q L m X g i c} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (bar : X.get (g,i)=some ⟨1012,.bar 0 c .sync⟩)
    (late : 2 ≤ V5.pollRound 1257 ((X.tr g).take i)) :
    (∃ k a b' c' recv ok, X.get (g,k)=some ⟨2255,.shfl .bfly a b' c' recv ok⟩ ∧
      V5.pollRound 1257 ((X.tr g).take k)=V5.pollRound 1257 ((X.tr g).take i) ∧
      Lib.rescaleSkip L a recv=true) ∨
    ∃ k e, X.get (g,k)=some e ∧ e.pc=2328 ∧ (∀ f, e.kind≠.ub f) ∧
      V5.pollRound 1257 ((X.tr g).take k)=V5.pollRound 1257 ((X.tr g).take i) := by
  have clean : ∀ f, (Event.mk 1012 (.bar 0 c .sync)).kind≠.ub f := fun _ => nofun
  obtain ⟨w,ent,d,n,hs,pc⟩ := at_site hp hX bar clean (by show 574<1012; decide)
    (by show 1012<2331; decide)
  have site : d.site=.bar21 := site_1012_Bar21Run _ pc.symm
  obtain ⟨u1,o1,c1,e1,eq1,s1,g1,n1,p1,k1⟩ := back_Bar21Run hp hX bar le_rfl hs
    (by rintro rfl; exact absurd site (by decide))
  have t1 := pred_bar21 n1 site
  obtain ⟨u2,o2,c2,e2,eq2,s2,g2,n2,p2,k2⟩ := back_Bar21Run hp hX bar (by omega) s1
    (by rintro rfl; exact absurd t1 (by decide))
  have t2 := pred_tmemWait n2 t1
  obtain ⟨u3,o3,c3,e3,eq3,s3,g3,n3,p3,k3⟩ := back_Bar21Run hp hX bar (by omega) s2
    (by rintro rfl; exact absurd t2 (by decide))
  have t3 := (pred_tmemSt n3 t2).1
  have pc3 : e3.pc=999 := by rw [p3,t3]; rfl
  have b3 := Lib.zero_event hX hp.block g3 k3
  rw [pc3,show Lib.zeroSite 999=true by decide +kernel] at b3
  obtain ⟨p3',kd⟩ := e3
  change p3'=999 at pc3
  subst pc3
  cases kd <;> simp [Execution.isBarId] at b3
  rename_i id c3' md
  subst b3
  obtain ⟨rfl,_⟩ := Lib.recorded_bar hX hp.block g3
  have r2 : V5.pollRound 1257 ((X.tr g).take (u3+1))=V5.pollRound 1257 ((X.tr g).take u3) :=
    poll_same g3 (by show (999:Nat) ≠ 1257; omega)
  have r1 : V5.pollRound 1257 ((X.tr g).take (u2+1))=V5.pollRound 1257 ((X.tr g).take u2) :=
    poll_same g2 (by rw [p2,t2]; decide)
  have r0 : V5.pollRound 1257 ((X.tr g).take (u1+1))=V5.pollRound 1257 ((X.tr g).take u1) :=
    poll_same g1 (by rw [p1,t1]; decide)
  have rr : V5.pollRound 1257 ((X.tr g).take i)=V5.pollRound 1257 ((X.tr g).take u3) := by
    have a : u3+1=u2 := eq3
    have b : u2+1=u1 := eq2
    have c' : u1+1=i := eq1
    rw [← c', r0, ← b, r1, ← a, r2]
  rcases bar20_source hp hX g3 with ⟨k,a,b',c',recv,ok,hk,g4,sk,-⟩ |
      ⟨u,e,hu,ge,-,pce,-,e2',e1',h2,pc2,cl2,h1,pc1,cl1⟩ | zero
  · left
    refine ⟨k,a,b',c',recv,ok,g4,?_,sk⟩
    have : V5.pollRound 1257 ((X.tr g).take (k+1))=V5.pollRound 1257 ((X.tr g).take k) :=
      poll_same g4 (by show (2255:Nat) ≠ 1257; omega)
    rw [rr, ← this, hk]
  · right
    subst hu
    refine ⟨u+1,e2',h2,pc2,cl2,?_⟩
    have s2' := poll_same h2 (by rw [pc2]; omega)
    have s1' := poll_same h1 (by rw [pc1]; omega)
    have e3 : V5.pollRound 1257 ((X.tr g).take (u+3))=V5.pollRound 1257 ((X.tr g).take (u+1)) :=
      s1'.trans s2'
    rw [rr, e3]
  · exfalso
    have key := round_barriers hp hX hf g3 (fun _ => nofun) (by show 574<999; omega)
      (by show 999<2331; omega) (n := 4*(V5.pollRound 1257 ((X.tr g).take u3)-1)+2) (by
        simp [mandatoryAt])
    omega

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.Dissent -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.Tmem.Pair Control TcState
open PTX.V5.Core (countP_take_succ)

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g h : Nat}

/-- The lane is in the Softmax loop at trace index `t`, at the site of pc `pc` of round `i`,
after `R` rescales. -/
@[expose] def SoftAt (Q : Params) (L : Launch) (X : Execution) (g t pc i R : Nat) : Prop :=
  ∃ w ent d n, V5.Frame.stateAt (thread Q L) X g t = some (some (softState w ent d n)) ∧
    d.site.pc = pc ∧ d.i = i ∧ n (.atPc 2326) = R

private theorem site_999_Dissent (s : Site) (h : s.pc = 999) : s = .bar20 := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem site_1009_Dissent (s : Site) (h : s.pc = 1009) : s = .tmemSt := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem site_2260_Dissent (s : Site) (h : s.pc = 2260) : s = .ldO := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem flat_not_Dissent {u e} {p : Event → Bool} (get : X.get (h, u) = some e)
    (hp : p e = false) : ((X.tr h).take (u + 1)).countP p = ((X.tr h).take u).countP p := by
  have : (X.tr h)[u]? = some e := get
  rw [List.take_add_one, this, Option.toList_some, List.countP_append]
  simp [hp]

/-- From the round's rendezvous on: a lane at the mandatory rendezvous (pc 999) of a round has
decided not to rescale (its shuffle skips, at the barrier ordinal of the lane at the O load) or
it has made the store wait (pc 2329) as its last collective event. -/
private theorem from_bar20 {t b i R} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (sw : SameWarp L g h) (hu : NoUbLane X h) (hbt : b ≤ t) (ht : t ≤ (X.tr h).length)
    {j} (nug : Frame5.NoUbBefore X g j) (hj : j ≤ (X.tr g).length)
    (sg : SoftAt Q L X g j 2260 i R) (pos : 0 < i)
    (sb : SoftAt Q L X h b 999 i R)
    (hc : ((X.tr h).take b).countP isTcColl = ((X.tr h).take t).countP isTcColl) :
    Lib.Dissent L X g j h t := by
  obtain ⟨w, ent, d, n, hs, hpc, hi, hR⟩ := sb
  obtain ⟨wg, entg, dg, ng, hsg, hpcg, hig, hRg⟩ := sg
  have site : d.site = .bar20 := site_999_Dissent _ hpc
  have siteg : dg.site = .ldO := site_2260_Dissent _ hpcg
  have hb : b ≤ (X.tr h).length := hbt.trans ht
  obtain ⟨v, old, cnt, ev, rfl, hold, gev, nxt⟩ := soft_prev hb (by rintro rfl; cases site) hs
  have nu := hu.kind gev
  have pce : ev.pc = old.site.pc :=
    Frame5.event_pcU (fun g hg => thread_sound hp hg) hX gev hold nu
  rcases pred_bar20 nxt site with ⟨t1, m1, a1, b1, c1, r1, ok1, kind1, skip1⟩ | t1 | ⟨t1, zero⟩
  · left
    obtain ⟨p, kd⟩ := ev
    have pc2 : p = 2255 := by simpa [t1, Softmax.Site.pc] using pce
    subst pc2
    cases kind1
    obtain ⟨rfl, -, -⟩ := shuffle_2255_shape hp hX gev
    refine ⟨v, a1, b1, c1, r1, ok1, gev, (Control.skip_free L h a1 r1).symm.trans skip1, ?_⟩
    have o1 := data_ordinal hp hX hb hs (hu.before (v + 1))
    have o2 := data_ordinal hp hX hj hsg nug
    have f1 : n (.bar 0) = ((X.tr h).take (v + 1)).countP (Execution.isBarId 0) := by
      simpa [cls_bar0] using fcount hs (.bar 0)
    have f2 : ng (.bar 0) = ((X.tr g).take j).countP (Execution.isBarId 0) := by
      simpa [cls_bar0] using fcount hsg (.bar 0)
    have flat := flat_not_Dissent (p := Execution.isBarId 0) gev (by simp [Execution.isBarId])
    have cta : h / L.block = g / L.block := sw.1.2.2.symm
    rw [cta] at o1
    simp only [Softmax.fixedCount, Softmax.syncPosition, site, siteg, hi, hig] at o1 o2
    omega
  · right
    obtain ⟨p, kd⟩ := ev
    have pc2 : p = 2329 := by simpa [t1, Softmax.Site.pc] using pce
    subst pc2
    have tc : isTcColl ⟨2329, kd⟩ = true := by
      rw [Lib.tcColl_event hX gev nu]
      simp [Lib.dataPcs]
    have := countP_take_succ (p := isTcColl) gev tc
    exact ⟨v, kd, gev, by omega⟩
  · omega

/-- **A lane after the rescale decision of a round is not at the same events as a lane before
it**: the lane has skipped the rescale (its shuffle, at the barrier ordinal of the lane at the O
load), or it made the store wait as its last collective event. -/
public theorem soft_dissent {t i R pc j} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (sw : SameWarp L g h) (hu : NoUbLane X h) (ht : t ≤ (X.tr h).length)
    (nug : Frame5.NoUbBefore X g j) (hj : j ≤ (X.tr g).length)
    (hpc : pc = 999 ∨ pc = 1009) (sh : SoftAt Q L X h t pc i R)
    (sg : SoftAt Q L X g j 2260 i R) (pos : 0 < i) :
    Lib.Dissent L X g j h t := by
  rcases hpc with rfl | rfl
  · exact from_bar20 hp hX sw hu le_rfl ht nug hj sg pos sh rfl
  · obtain ⟨w, ent, d, n, hs, hpc, hi, hR⟩ := sh
    have site : d.site = .tmemSt := site_1009_Dissent _ hpc
    obtain ⟨u, old, cnt, ev, rfl, hold, gev, nxt⟩ := soft_prev ht (by rintro rfl; cases site) hs
    obtain ⟨t1, t2⟩ := pred_tmemSt nxt site
    have nu := hu.kind gev
    have pce : ev.pc = 999 := by
      rw [Frame5.event_pcU (fun g hg => thread_sound hp hg) hX gev hold nu]
      exact congrArg Softmax.Site.pc t1
    have bz : Execution.isBarId 0 ev = true := by
      rw [Lib.zero_event hX hp.block gev nu, pce]
      decide +kernel
    have tcf : isTcColl ev = false := by
      rw [Lib.tcColl_event hX gev nu]
      obtain ⟨pe, ke⟩ := ev
      cases ke <;> simp_all [Execution.isBarId, isTmemOp, Lib.dataPcs]
    have c1 := flat_not_Dissent (p := isTcColl) gev tcf
    have c2 := flat_not_Dissent (p := cls (.atPc 2326)) gev (by simp [cls, pce])
    have f1 : cnt (.atPc 2326) = ((X.tr h).take u).countP (cls (.atPc 2326)) := fcount hold _
    have f2 : n (.atPc 2326) = ((X.tr h).take (u + 1)).countP (cls (.atPc 2326)) := fcount hs _
    refine from_bar20 hp hX sw hu (b := u) (by omega) ht nug hj sg pos
      ⟨_, _, old, cnt, hold, congrArg Softmax.Site.pc t1, by omega, ?_⟩ (by omega)
    omega

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
end
end

/-! ## Softmax.Export.Butterfly -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX.V5.Core (b32)
open PTX PTX.Proof Control

/-- The shuffle of stage `k` of the minimum butterfly (offset `8 >> k`) of lane `g` at index `j`
sends `a` and receives `r`. -/
@[expose] def Stage (X : Execution) (k g j : Nat) (a r : Value) : Prop :=
  ∃ ok, X.get (g,j)=some ⟨2242+2*k,.shfl .bfly a (8>>>k) 31 r ok⟩

private theorem fold_site (s : Site)
    (h : s.pc=2244 ∨ s.pc=2246 ∨ s.pc=2248 ∨ s.pc=2250) :
    s=.shfl8 ∨ s=.shfl9 ∨ s=.shfl10 ∨ s=.store10 := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

set_option maxRecDepth 10000 in
private theorem pred_fold {ent L g ev} {d dn : D}
    (step : Control.next ent L g d ev=some (some dn))
    (site : dn.site=.shfl8 ∨ dn.site=.shfl9 ∨ dn.site=.shfl10 ∨ dn.site=.store10) :
    d.site.pc+2=dn.site.pc ∧ ∃ m a b c ok, ev.kind=.shfl m a b c dn.held.peer ok ∧
      dn.held.word=a := by
  obtain ⟨s,i,v⟩ := d
  cases s <;> simp only [Control.next,advance,loopSite] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals first | (simp at site; done) | exact ⟨rfl,_,_,_,_,_,by assumption,rfl⟩

private theorem fold_eq {s s' : Site} (hs : s=.shfl8 ∨ s=.shfl9 ∨ s=.shfl10 ∨ s=.store10)
    (hs' : s'=.shfl8 ∨ s'=.shfl9 ∨ s'=.shfl10 ∨ s'=.store10) (h : s.pc=s'.pc) : s=s' := by
  rcases hs with rfl|rfl|rfl|rfl <;> rcases hs' with rfl|rfl|rfl|rfl <;>
    first | rfl | (exfalso; revert h; decide)

/-- The event before a shuffle or store of the butterfly's later stages is the previous stage's
shuffle, whose operand and received value the machine has carried. -/
private theorem fold_prev {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (get : X.get (g,k)=some ev)
    (clean : ∀ f, ev.kind≠.ub f) {s : Site}
    (hs : s=.shfl8 ∨ s=.shfl9 ∨ s=.shfl10 ∨ s=.store10) (pc : ev.pc=s.pc) :
    ∃ u w ent d cnt a' r' mo b' c' ok', u+1=k ∧ d.site=s ∧ d.held.word=a' ∧ d.held.peer=r' ∧
      V5.Frame.stateAt (thread Q L) X g k=some (some (softState w ent d cnt)) ∧
      X.get (g,u)=some ⟨s.pc-2,.shfl mo a' b' c' r' ok'⟩ := by
  have range : 574<ev.pc ∧ ev.pc<2331 := by rw [pc]; rcases hs with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨w,ent,d,n,hs0,pcd⟩ := at_site hp hX get clean range.1 range.2
  have pcs : d.site.pc=s.pc := pcd.symm.trans pc
  have site : d.site=s := by
    refine fold_eq (fold_site d.site ?_) hs pcs
    rw [pcs]; rcases hs with rfl|rfl|rfl|rfl <;> decide
  have later : d≠{} := by
    rintro rfl
    rw [←site] at hs
    exact absurd hs (by decide)
  have len := (List.getElem?_eq_some_iff.mp get).1.le
  obtain ⟨u,old,cnt,ev1,eq,st1,get1,step⟩ := soft_prev len later hs0
  obtain ⟨gap,mo,a',b',c',ok',kind,word⟩ := pred_fold step (by rwa [site])
  have clean1 := Frame5.noUbBefore_of_get hX get u (by omega) ev1 get1
  have pc1 := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX get1 st1 clean1
  have e1 : ev1=⟨s.pc-2,.shfl mo a' b' c' d.held.peer ok'⟩ := by
    obtain ⟨p1,k1⟩ := ev1
    change p1=old.site.pc at pc1
    rw [site] at gap
    cases kind
    simp only [pc1]
    congr
    omega
  exact ⟨u,w,ent,d,n,a',d.held.peer,mo,b',c',ok',eq,site,word,rfl,hs0,e1 ▸ get1⟩

/-- The butterfly shuffles are `bfly` shuffles with offsets 8, 4, 2, 1 and clamp 31. -/
public theorem stage_shape {Q L m X g j k mode a b c r ok} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hk : k≤3)
    (get : X.get (g,j)=some ⟨2242+2*k,.shfl mode a b c r ok⟩) :
    mode=.bfly ∧ b=8>>>k ∧ c=31 := by
  have clean : ∀ f, (Event.mk (2242+2*k) (.shfl mode a b c r ok)).kind≠.ub f := fun _ => nofun
  obtain ⟨w,ent,d,n,hs,pc⟩ := at_site hp hX get clean (by show 574<2242+2*k; omega)
    (by show 2242+2*k<2331; omega)
  interval_cases k
  · obtain ⟨mode',bval,cval⟩ := operand_shape hX hp get (ev := ⟨2242,.shfl mode a b c r ok⟩) rfl
      (show d.site.pc=2242 from pc.symm) hs (code_at% 2242) (fun _ => ⟨_,rfl,rfl⟩)
    exact ⟨mode',bval,cval⟩
  · obtain ⟨mode',bval,cval⟩ := operand_shape hX hp get (ev := ⟨2244,.shfl mode a b c r ok⟩) rfl
      (show d.site.pc=2244 from pc.symm) hs (code_at% 2244) (fun _ => ⟨_,rfl,rfl⟩)
    exact ⟨mode',bval,cval⟩
  · obtain ⟨mode',bval,cval⟩ := operand_shape hX hp get (ev := ⟨2246,.shfl mode a b c r ok⟩) rfl
      (show d.site.pc=2246 from pc.symm) hs (code_at% 2246) (fun _ => ⟨_,rfl,rfl⟩)
    exact ⟨mode',bval,cval⟩
  · obtain ⟨mode',bval,cval⟩ := operand_shape hX hp get (ev := ⟨2248,.shfl mode a b c r ok⟩) rfl
      (show d.site.pc=2248 from pc.symm) hs (code_at% 2248) (fun _ => ⟨_,rfl,rfl⟩)
    exact ⟨mode',bval,cval⟩

private theorem back_core {Q L m X g j k a r ok} {s : Site} {src dst : Nat} {n : Int}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hs : s=.shfl8 ∨ s=.shfl9 ∨ s=.shfl10) (pc : s.pc=2242+2*(k+1))
    (code : kernel.code[s.pc]?=some ⟨none,.warp ⟨.shfl .bfly,some (.int .b 32),[some dst],
      [.reg src,.imm n,.imm 31],some (.imm (-1))⟩⟩)
    (hsrc : Data.minReg s = src)
    (one : ∀ t : TState, ∃ m, readBits L g t 32 (.imm n)=.ok m ∧ m.toNat=8>>>(k+1))
    (get : X.get (g,j)=some ⟨s.pc,.shfl .bfly a (8>>>(k+1)) 31 r ok⟩) (hk : k<3) :
    ∃ j' a' r', j=j'+1 ∧ Stage X k g j' a' r' ∧ a=Lib.minWord a' r' := by
  obtain ⟨u,w,ent,d,cnt,a',r',mo,b',c',ok',eq,site,wd,pd,hs0,getu⟩ :=
    fold_prev hp hX get (fun _ => nofun) (s := s) (by rcases hs with h|h|h <;> simp [h]) rfl
  obtain ⟨val,-,-,-⟩ := operand hX hp get (ev := ⟨s.pc,.shfl .bfly a (8>>>(k+1)) 31 r ok⟩) rfl
    (show d.site.pc=s.pc by rw [site]) hs0 code one
  have e : s.pc-2=2242+2*k := by omega
  rw [e] at getu
  obtain ⟨rfl,rfl,rfl⟩ := stage_shape hp hX (by omega) getu
  have hsite : d.site = .shfl8 ∨ d.site = .shfl9 ∨ d.site = .shfl10 ∨ d.site = .store10 ∨
      d.site = .shfl12 := by rw [site]; rcases hs with rfl|rfl|rfl <;> simp
  exact ⟨u,a',r',eq.symm,⟨ok',getu⟩,by rw [val hsite (by rw [site]; exact hsrc),wd,pd]⟩

/-- Each later stage sends the minimum of the previous stage's operand and received value. -/
public theorem stage_back {Q L m X g j k a r} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hk : k<3) (st : Stage X (k+1) g j a r) :
    ∃ j' a' r', j=j'+1 ∧ Stage X k g j' a' r' ∧ a=Lib.minWord a' r' := by
  obtain ⟨ok,get⟩ := st
  interval_cases k
  · exact back_core (s := .shfl8) (src := 1536) (dst := 1537) (n := 4) hp hX (by simp) rfl
      (code_at% 2244) rfl (fun _ => ⟨_,rfl,rfl⟩) get (by omega)
  · exact back_core (s := .shfl9) (src := 1538) (dst := 1539) (n := 2) hp hX (by simp) rfl
      (code_at% 2246) rfl (fun _ => ⟨_,rfl,rfl⟩) get (by omega)
  · exact back_core (s := .shfl10) (src := 1540) (dst := 1541) (n := 1) hp hX (by simp) rfl
      (code_at% 2248) rfl (fun _ => ⟨_,rfl,rfl⟩) get (by omega)

/-- The bytes `storeValue` makes of a 32-bit source, none when it faults. -/
@[expose] public noncomputable def storedBytes (v : Value) : List Byte :=
  ((storeValue 32 v).toOption.map Value.toBytes).getD []

private theorem fires_scalar_store_bytes {A : List Assumption} {L : Launch} {g : Nat}
    {t : TState} {base : Nat}
    {a src : Nat} {v : Value} {pc : Nat} {e : Event} {o : Option TState} {ik : IType}
    (hr : t.regs base = some (V5.Core.b32 a)) (ha : a < 2 ^ 32) (hv : t.regs src = some v)
    (sub : t.sub = 0)
    (hf : Fires pc (eventTmpl A L g t (.mem
      { kind := .store, space := some (.shared .cta), sem := .weak, elem := .int ik 32,
        vec := 1, addr := ⟨.reg base 32, 0⟩, srcs := [.reg src] })) e o) :
    ∀ acc bs, e.kind = .wr acc bs → bs = storedBytes v := by
  intro acc bs hk
  have hrule : MemAccess.rule { kind := .store, space := some (.shared .cta), sem := .weak,
                                elem := .int ik 32, vec := 1,
                                addr := ⟨.reg base 32, 0⟩, srcs := [.reg src] } =
      some .threadAccess := by
    cases ik <;> simp [MemAccess.rule, memTypeOk, DType.width]
  rw [eventTmpl, memTmpl_store (sp := .shared) (base := base) (w := 32) hrule rfl rfl rfl
    (by simp)] at hf
  simp only [DType.width, storeTmpl, V5.Core.effAddr_b32 hr ha, bind, Except.bind, sub,
    List.length_singleton] at hf
  cases hea : elemAcc ⟨.shared, g / L.block, a⟩ (32 / 8) 1 0 with
  | error f =>
    simp only [hea, Fires] at hf
    rw [hf.1] at hk
    cases hk
  | ok a' =>
    simp only [hea, List.getElem?_cons_zero, readValue, readReg, hv] at hf
    rcases hsv : storeValue 32 v with f | v'
    all_goals simp only [pure, Except.pure, hsv] at hf
    · simp only [Fires] at hf
      rw [hf.1] at hk
      cases hk
    simp only [Fires] at hf
    rw [hf.1] at hk
    cases hk
    simp only [storedBytes, hsv]
    rfl

/-- The scratch store writes the bytes of the last stage's minimum. -/
public theorem store_back {Q L m X g j dst ys} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (get : X.get (g,j)=some ⟨2250,.wr dst ys⟩) :
    ∃ j' a' r', j=j'+1 ∧ Stage X 3 g j' a' r' ∧ ys=storedBytes (Lib.minWord a' r') := by
  obtain ⟨u,w,ent,d,cnt,a',r',mo,b',c',ok',eq,site,wd,pd,hs0,getu⟩ :=
    fold_prev hp hX get (fun _ => nofun) (s := .store10) (by simp) rfl
  have e : Site.store10.pc-2=2242+2*3 := rfl
  rw [e] at getu
  obtain ⟨rfl,rfl,rfl⟩ := stage_shape hp hX (by omega) getu
  refine ⟨u,a',r',eq.symm,⟨ok',getu⟩,?_⟩
  obtain ⟨y,t,ins,o,rfl,ht,hc,fire⟩ := Data.softmax_fired5 hp hX get hs0 (fun _ => nofun)
  have pc : y.c.site.pc=2250 := site ▸ rfl
  rw [pc] at hc fire
  obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2250))
  have sub := (softVal_plain ht).1
  have r1 := Data.adr_at ht pc .a1533 (by decide +kernel)
  change t.regs 1533=some (b32 ((L.sharedBase+212992+(g%L.block/32%4)*4)%2^32)) at r1
  have tpc : t.pc = 2250 := by
    obtain ⟨⟨_, _, _, ⟨ha, _⟩, _⟩, -⟩ := ht
    exact (Ref.Softmax.atD_pc ha).trans ((Data.site_pc_eq _).trans pc)
  have hst := Data.run_stop_at tpc (softVal_plain ht).2.2 (code_at% 2250) rfl rfl fire
    (fun _ => nofun)
  have r2 := Data.held_min5 ht hst (.inr (.inr (.inr (.inl site))))
  rw [site] at r2
  change t.regs 1534 = some (Lib.minWord _ _) at r2
  rw [wd,pd] at r2
  exact fires_scalar_store_bytes r1 (Nat.mod_lt _ (by decide)) r2 sub fire dst ys rfl

/-- The partner of a butterfly shuffle: the lane of the same warp with the lane index flipped at
the stage's offset has the stage's shuffle at the same ordinal and sent what this lane received. -/
public theorem stage_partner {Q L m X g j k a r} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hk : k≤3)
    (lane : g%L.block<128) (st : Stage X k g j a r) :
    ∃ j' r', Stage X k (g-g%32+(g%32 ^^^ 8>>>k)) j' r r' ∧
      ((X.tr (g-g%32+(g%32 ^^^ 8>>>k))).take j').countP Execution.isShfl=
        ((X.tr g).take j).countP Execution.isShfl ∧
      (g-g%32+(g%32 ^^^ 8>>>k))%L.block<128 := by
  obtain ⟨ok,get⟩ := st
  have late : 2242+2*k=1838 ∨ 2242+2*k=2242 ∨ 2242+2*k=2244 ∨ 2242+2*k=2246 ∨
      2242+2*k=2248 ∨ 2242+2*k=2253 ∨ 2242+2*k=2255 ∨ 2242+2*k=2234 := by omega
  have small : 8>>>k<32 := by
    have : 8>>>k≤8 := Nat.shiftRight_le _ _
    omega
  obtain ⟨j',b',c',r',o',got,low,-,count⟩ := late_partner hp hX hf get late small lane
  obtain ⟨-,rfl,rfl⟩ := stage_shape hp hX hk got
  exact ⟨j',r',⟨o',got⟩,count,low⟩

/-- The minimum of two words does not depend on their order. -/
public theorem minWord_comm (x y : Value) : Lib.minWord x y=Lib.minWord y x := by
  unfold Lib.minWord
  rw [Lib.minV_swap]

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end
end

/-! ## Softmax.Export.DecisionFour -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX

private theorem xor4 (m j s : Nat) (hj : j<4) (hs : s<4) :
    (4*m+j) ^^^ s = 4*m + (j ^^^ s) := by
  have h1 : ((4*m+j) ^^^ s) % 4 = (j ^^^ s) := by
    have := @Nat.xor_mod_two_pow (4*m+j) s 2
    rw [show 2^2=4 from rfl] at this
    rw [this, Nat.mod_eq_of_lt hs]
    have : (4*m+j)%4 = j := by omega
    rw [this]
  have h2 : ((4*m+j) ^^^ s) / 4 = m := by
    have := @Nat.xor_div_two_pow (4*m+j) s 2
    rw [show 2^2=4 from rfl] at this
    rw [this]
    have : s/4=0 := by omega
    rw [this]; simp; omega
  omega

private theorem lane_xor {L : Launch} {g : Nat} (hb : L.block=256) {s : Nat} (hs : s<4) :
    g-laneOf L g+(laneOf L g ^^^ s)=g-g%4+(g%4 ^^^ s) := by
  have eq : laneOf L g=g%256%32 := by unfold laneOf; rw [hb]
  rw [eq]
  have split : g%256%32=4*(g%256%32/4)+g%256%32%4 := by omega
  rw [split,xor4 _ _ _ (by omega) hs]
  have : g%256%32%4=g%4 := by omega
  rw [this]
  omega

private theorem lane_of {L : Launch} {g z : Nat} (hb : L.block=256) (hz : z<32) :
    laneOf L (g-laneOf L g+z)=z := by
  have eq : laneOf L g=g%256%32 := by unfold laneOf; rw [hb]
  unfold laneOf
  rw [hb]
  omega

private theorem complete_quad : ∀ j<4, ∀ i<4, i≠j → i≠(j ^^^ 1) → i≠(j ^^^ 2) →
    i=((j ^^^ 1) ^^^ 2) := by decide

/-- The partner events of one decision shuffle: the lane `y` of the same warp with the
quad offset `s` holds an event of the same shuffle ordinal. -/
private theorem partner_quad {Q L m X g k a b c recv ok} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) {pc : Nat}
    (get : X.get (g,k)=some ⟨pc,.shfl .bfly a b c recv ok⟩) (decision : pc=2253 ∨ pc=2255)
    (lane : g%L.block<128) {s : Nat} (hs : s=1 ∨ s=2) (bs : b=s) (cs : c=31) :
    ∃ j b' c' r' o', X.get (g-g%4+(g%4 ^^^ s),j)=some ⟨pc,.shfl .bfly recv b' c' r' o'⟩ ∧
      ((X.tr (g-g%4+(g%4 ^^^ s))).take j).countP Execution.isShfl=
        ((X.tr g).take k).countP Execution.isShfl := by
  subst cs
  rw [bs] at get
  have hb : L.block=256 := hp.block
  rw [hb] at lane
  obtain ⟨j,pc',b',c',r',o',got,count⟩ :=
    decision_partner hp hX hf get (by omega) (by rw [hb]; exact lane)
  have src := bfly_source (laneOf L g) s (by unfold laneOf; rw [hb]; omega) (by omega)
  rw [src] at got count
  dsimp only at got count
  rw [lane_xor hb (by omega)] at got count
  have low : (g-g%4+(g%4 ^^^ s))%L.block<128 := by
    have : g%4 ^^^ s<4 := Nat.xor_lt_two_pow (n:=2) (by omega) (by omega)
    rw [hb]; omega
  have cta : (g-g%4+(g%4 ^^^ s))/L.block=g/L.block := by
    have : g%4 ^^^ s<4 := Nat.xor_lt_two_pow (n:=2) (by omega) (by omega)
    rw [hb]; omega
  obtain rfl := partner_pc hp hX hf get decision low cta got rfl count
  exact ⟨j,b',c',r',o',got,count⟩

private theorem quad_distinct : ∀ j<4, j ^^^ 1 ≠ j ∧ j ^^^ 2 ≠ j ∧ j ^^^ 2 ≠ j ^^^ 1 ∧
    (j ^^^ 1) ^^^ 2 ≠ j ∧ (j ^^^ 1) ^^^ 2 ≠ j ^^^ 1 ∧ (j ^^^ 1) ^^^ 2 ≠ j ^^^ 2 := by decide

private theorem lane_one {L : Launch} {g : Nat} (hb : L.block=256) (lane : g%L.block<128) :
    (g-g%4+(g%4 ^^^ 1))%L.block<128 ∧
    (g-g%4+(g%4 ^^^ 1))-(g-g%4+(g%4 ^^^ 1))%4+((g-g%4+(g%4 ^^^ 1))%4 ^^^ 2)=
      g-g%4+((g%4 ^^^ 1) ^^^ 2) ∧ (g-g%4+(g%4 ^^^ 1))%4=g%4 ^^^ 1 := by
  have small : g%4 ^^^ 1<4 := Nat.xor_lt_two_pow (n:=2) (by omega) (by omega)
  have mod : (g-g%4+(g%4 ^^^ 1))%4=g%4 ^^^ 1 := by omega
  rw [hb] at lane ⊢
  refine ⟨by omega,?_,mod⟩
  rw [mod]
  omega

/-- The four words of a quad: the decision at the second shuffle is the compare of the minima
of the four scratch words read by the lanes of the quad at the same shuffle ordinal. -/
public theorem decision_four {Q L m X g k a b c recv ok} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (get : X.get (g,k)=some ⟨2255,.shfl .bfly a b c recv ok⟩) (lane : g%L.block<128) :
    ∃ bsOf : Nat → List (Option Byte),
      (∀ i<4, ∃ j ac, X.get (g-g%4+i,j)=some ⟨2252,.rd ac (bsOf i)⟩ ∧
        ((X.tr (g-g%4+i)).take j).countP Execution.isShfl=
          ((X.tr g).take (k-2)).countP Execution.isShfl) ∧
      Lib.rescaleSkip L a recv=Lib.rescaleSkip L
        (Lib.minWord (Lib.loadWord (bsOf 0)) (Lib.loadWord (bsOf 2)))
        (Lib.minWord (Lib.loadWord (bsOf 1)) (Lib.loadWord (bsOf 3))) := by
  have hb : L.block=256 := hp.block
  obtain ⟨j,ac,bs,p,ok1,rfl,rd,sh1,ha,hb1,hc1⟩ := rescale_data hp hX get
  subst hb1 hc1
  obtain ⟨j1,b1,c1,r1,o1,got1,cnt1⟩ :=
    partner_quad hp hX hf get (Or.inr rfl) lane (s:=1) (Or.inl rfl) rfl rfl
  obtain ⟨jr,ac1,bs1,p1,ok2,rfl,rd1,sh1',ha1,-,-⟩ := rescale_data hp hX got1
  obtain ⟨j2,b2,c2,r2,o2,got2,cnt2⟩ :=
    partner_quad hp hX hf sh1 (Or.inl rfl) lane (s:=2) (Or.inr rfl) rfl rfl
  obtain ⟨jr2,ac2,bs2,rfl,rd2,hp2,-,-⟩ := word_data hp hX got2
  obtain ⟨low1,lane3,mod1⟩ := lane_one hb lane
  obtain ⟨j3,b3,c3,r3,o3,got3,cnt3⟩ :=
    partner_quad hp hX hf sh1' (Or.inl rfl) (by rw [hb] at low1 ⊢; omega) (s:=2) (Or.inr rfl)
      rfl rfl
  rw [lane3] at got3 cnt3
  obtain ⟨jr3,ac3,bs3,rfl,rd3,hp3,-,-⟩ := word_data hp hX got3
  have gj : ((X.tr g).take (j+1)).countP Execution.isShfl=
      ((X.tr g).take j).countP Execution.isShfl := by
    rw [count_succ rd]; simp [Execution.isShfl]
  have gj2 : ((X.tr g).take (j+2)).countP Execution.isShfl=
      ((X.tr g).take j).countP Execution.isShfl+1 := by
    have := count_succ sh1
    rw [gj] at this
    simpa [Execution.isShfl] using this
  have y1a : ((X.tr (g-g%4+(g%4 ^^^ 1))).take (jr+1)).countP Execution.isShfl=
      ((X.tr (g-g%4+(g%4 ^^^ 1))).take jr).countP Execution.isShfl := by
    rw [count_succ rd1]; simp [Execution.isShfl]
  have y1b : ((X.tr (g-g%4+(g%4 ^^^ 1))).take (jr+2)).countP Execution.isShfl=
      ((X.tr (g-g%4+(g%4 ^^^ 1))).take jr).countP Execution.isShfl+1 := by
    have := count_succ sh1'
    rw [y1a] at this
    simpa [Execution.isShfl] using this
  have y2a : ((X.tr (g-g%4+(g%4 ^^^ 2))).take (jr2+1)).countP Execution.isShfl=
      ((X.tr (g-g%4+(g%4 ^^^ 2))).take jr2).countP Execution.isShfl := by
    rw [count_succ rd2]; simp [Execution.isShfl]
  have y3a : ((X.tr (g-g%4+((g%4 ^^^ 1) ^^^ 2))).take (jr3+1)).countP Execution.isShfl=
      ((X.tr (g-g%4+((g%4 ^^^ 1) ^^^ 2))).take jr3).countP Execution.isShfl := by
    rw [count_succ rd3]; simp [Execution.isShfl]
  have c1 : ((X.tr (g-g%4+(g%4 ^^^ 1))).take jr).countP Execution.isShfl=
      ((X.tr g).take j).countP Execution.isShfl := by omega
  have c2 : ((X.tr (g-g%4+(g%4 ^^^ 2))).take jr2).countP Execution.isShfl=
      ((X.tr g).take j).countP Execution.isShfl := by omega
  have c3 : ((X.tr (g-g%4+((g%4 ^^^ 1) ^^^ 2))).take jr3).countP Execution.isShfl=
      ((X.tr g).take j).countP Execution.isShfl := by omega
  have small : g%4<4 := by omega
  obtain ⟨d1,d2,d3,d4,d5,d6⟩ := quad_distinct _ small
  set f : Nat → List (Option Byte) := fun i => if i=g%4 then bs else if i=(g%4 ^^^ 1) then bs1 else
    if i=(g%4 ^^^ 2) then bs2 else bs3 with hf
  have e0 : f (g%4)=bs := by simp [hf]
  have e1 : f (g%4 ^^^ 1)=bs1 := by simp [hf,d1]
  have e2 : f (g%4 ^^^ 2)=bs2 := by simp [hf,d2,d3]
  have e3 : f ((g%4 ^^^ 1) ^^^ 2)=bs3 := by simp [hf,d4,d5,d6]
  refine ⟨f,?_,?_⟩
  · intro i hi
    simp only [Nat.add_sub_cancel]
    by_cases h0 : i=g%4
    · have lane0 : g-g%4+i=g := by omega
      rw [lane0,h0,e0]
      exact ⟨j,ac,rd,rfl⟩
    by_cases h1 : i=(g%4 ^^^ 1)
    · rw [h1,e1]
      exact ⟨jr,ac1,rd1,c1⟩
    by_cases h2 : i=(g%4 ^^^ 2)
    · rw [h2,e2]
      exact ⟨jr2,ac2,rd2,c2⟩
    have h3 := complete_quad _ small i hi h0 h1 h2
    rw [h3,e3]
    exact ⟨jr3,ac3,rd3,c3⟩
  · have key := Control.rescale_four (L:=L) (g:=g) (g':=0) (fun i => Lib.loadWord (f i)) small
    simp only [e0,e1,e2,e3] at key
    rw [ha,hp2,ha1,hp3,←Control.skip_free L g,←Control.skip_free L 0]
    exact key

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end
end

/-! ## Softmax.Export.NoUbLane -/

section

public section

/-! # No undefined behaviour in the softmax of a data lane

A data lane's undefined-behaviour event at a pc from 574 to 2564, after its event at 573
(`Softmax.Soft.noUb_soft_core`), with the facts of the events its window reads supplied as
trace facts: the typed registers after the barrier (`hE`), the words the broadcasts deliver
(`hnames`) and the bytes the load of the row sum reads (`hld`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.Proof

noncomputable section

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **No data lane has undefined behaviour at a pc of the softmax before the epilogue.** -/
public theorem noUb_soft (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : Iface.BaseRead L X) (hv : Iface.LateValues L X)
    (lane : g % L.block < 128)
    (hnames : ∀ n P w, (P = 1261 ∨ P = 2603) → Lib.ShflAt X g P n w →
      w = V5.Core.b32 (g % L.block / 32))
    (hld : ∀ i a bs, X.get (g, i) = some ⟨2252, .rd a bs⟩ → ∃ v, rebuild 3 bs = .ok v)
    {j k pc : Nat} {e5 : Event} {f : Fault} (hjk : j < k) (he5 : X.get (g, j) = some e5)
    (he : X.get (g, k) = some ⟨pc, .ub f⟩) (hpc : pc < 2565)
    (hE : ∀ t0 t1 u, Run kernel Assumptions.all L g {} ((X.tr g).take j) (some t0) →
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0 t1 →
      EStep kernel Assumptions.all L g t1 e5 (some u) →
      u.pc = 574 ∧ u.fault = none ∧ V5.Cert.EnvTyped Iface.entryEnv u) : False :=
  Soft.noUb_soft_core hp hX hf base hv lane hnames hld hjk he5 he hpc hE

/-- **The lane enters the epilogue typed**: at the first event of a data lane from 2565 on. -/
public theorem epi_entry (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : Iface.BaseRead L X) (hv : Iface.LateValues L X)
    (lane : g % L.block < 128)
    (hnames : ∀ n P w, (P = 1261 ∨ P = 2603) → Lib.ShflAt X g P n w →
      w = V5.Core.b32 (g % L.block / 32))
    (hld : ∀ i a bs, X.get (g, i) = some ⟨2252, .rd a bs⟩ → ∃ v, rebuild 3 bs = .ok v)
    {j i : Nat} {e5 ei : Event} (hji : j < i) (he5 : X.get (g, j) = some e5)
    (hei : X.get (g, i) = some ei) (hge : 2565 ≤ ei.pc)
    (hpcw : ∀ i' ev, j < i' → i' < i → X.get (g, i') = some ev → ev.pc < 2565)
    (hE : ∀ t0 t1 u, Run kernel Assumptions.all L g {} ((X.tr g).take j) (some t0) →
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0 t1 →
      EStep kernel Assumptions.all L g t1 e5 (some u) →
      u.pc = 574 ∧ u.fault = none ∧ V5.Cert.EnvTyped Iface.entryEnv u) : EpiEntry Q L X g i :=
  Soft.epi_at hp hX hf base hv lane hnames hld hji he5 hei hge hpcw hE

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end
end

/-! ## Softmax.Export.PostVisit -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX Control TcState

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {h : Nat}

private theorem site_of (s : Site) (p : Nat) (hp : p = 2328 ∨ p = 2329 ∨ p = 999)
    (h : s.pc = p) : s = .stO ∨ s = .waitStO ∨ s = .bar20 := by
  subst h
  revert hp
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem flat_not_PostVisit {u e} {p : Event → Bool} (get : X.get (h, u) = some e)
    (hp : p e = false) : ((X.tr h).take (u + 1)).countP p = ((X.tr h).take u).countP p := by
  have : (X.tr h)[u]? = some e := get
  rw [List.take_add_one, this, Option.toList_some, List.countP_append]
  simp [hp]

private theorem flat_bar {u e} {p : Event → Bool} (get : X.get (h, u) = some e)
    (hp : p e = true) : ((X.tr h).take (u + 1)).countP p = ((X.tr h).take u).countP p + 1 := by
  have : (X.tr h)[u]? = some e := get
  rw [List.take_add_one, this, Option.toList_some, List.countP_append]
  simp [hp]

/-- One step back of a Softmax state at a site of the rescale's path after the visit. -/
private theorem back_PostVisit {t} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hu : NoUbLane X h) (ht : t ≤ (X.tr h).length) {s : Site} (hs : s ≠ .setMaxReg)
    (sh : ∃ w ent d n, V5.Frame.stateAt (thread Q L) X h t = some (some (softState w ent d n)) ∧
      d.site = s) :
    ∃ w ent old cnt u ev, u + 1 = t ∧
      V5.Frame.stateAt (thread Q L) X h u = some (some (softState w ent old cnt)) ∧
      X.get (h, u) = some ev ∧ ev.pc = old.site.pc ∧ (∀ f, ev.kind ≠ .ub f) ∧
      ∃ d n, V5.Frame.stateAt (thread Q L) X h t = some (some (softState w ent d n)) ∧
        d.site = s ∧ Control.next ent L h old ev = some (some d) := by
  obtain ⟨w, ent, d, n, hs0, site⟩ := sh
  obtain ⟨u, old, cnt, ev, rfl, hold, gev, nxt⟩ :=
    soft_prev ht (by rintro rfl; exact hs site.symm) hs0
  have nu := hu.kind gev
  exact ⟨w, ent, old, cnt, u, ev, rfl, hold, gev,
    Frame5.event_pcU (fun g hg => thread_sound hp hg) hX gev hold nu, nu, d, n, hs0, site, nxt⟩

/-- A state at the store (site `stO`) follows the optional rendezvous of its lane. -/
private theorem visit_stO {t} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hu : NoUbLane X h) (ht : t ≤ (X.tr h).length)
    (sh : ∃ w ent d n, V5.Frame.stateAt (thread Q L) X h t = some (some (softState w ent d n)) ∧
      d.site = .stO) :
    ∃ u kd, u + 1 = t ∧ X.get (h, u) = some ⟨2326, kd⟩ ∧
      ((X.tr h).take u).countP (Execution.isBarId 0) + 1 =
        ((X.tr h).take t).countP (Execution.isBarId 0) := by
  obtain ⟨w, ent, old, cnt, u, ev, rfl, hold, gev, pce, nu, d, n, hs, site, nxt⟩ :=
    back_PostVisit hp hX hu ht (by decide) sh
  have ob := pred_stO nxt site
  obtain ⟨pe, ke⟩ := ev
  have p2326 : pe = 2326 := by simpa [ob, Site.pc] using pce
  subst p2326
  refine ⟨u, ke, rfl, gev, ?_⟩
  have bz : Execution.isBarId 0 ⟨2326, ke⟩ = true := by
    rw [Lib.zero_event hX hp.block gev nu]
    show Lib.zeroSite 2326 = true
    decide +kernel
  rw [flat_bar gev bz]

/-- A state at the store's wait follows the optional rendezvous of its lane. -/
private theorem visit_waitStO {t} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hu : NoUbLane X h)
    (ht : t ≤ (X.tr h).length)
    (sh : ∃ w ent d n, V5.Frame.stateAt (thread Q L) X h t = some (some (softState w ent d n)) ∧
      d.site = .waitStO) :
    ∃ u kd, X.get (h, u) = some ⟨2326, kd⟩ ∧
      ((X.tr h).take u).countP (Execution.isBarId 0) + 1 =
        ((X.tr h).take t).countP (Execution.isBarId 0) := by
  obtain ⟨w, ent, old, cnt, u, ev, rfl, hold, gev, pce, nu, d, n, hs, site, nxt⟩ :=
    back_PostVisit hp hX hu ht (by decide) sh
  have ob := pred_waitStO nxt site
  obtain ⟨u2, kd, hu2, g2, c2⟩ := visit_stO hp hX hu (by omega) ⟨w, ent, old, cnt, hold, ob⟩
  refine ⟨u2, kd, g2, ?_⟩
  have nb : Execution.isBarId 0 ev = false := by
    have : ev.pc = 2328 := by rw [pce, ob]; rfl
    rw [Lib.zero_event hX hp.block gev nu, this]
    decide +kernel
  rw [flat_not_PostVisit gev nb]
  omega

/-- **A lane after the rescale decision of a round, in a round after the first, is past the
visit or has skipped.** -/
public theorem post_visit {t i R pc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hu : NoUbLane X h)
    (ht : t ≤ (X.tr h).length) (hpc : pc = 2328 ∨ pc = 2329 ∨ pc = 999)
    (sh : SoftAt Q L X h t pc i R) (pos : 0 < i) : Lib.PostVisit L X h t := by
  obtain ⟨w, ent, d, n, hs, hpcd, hi, hR⟩ := sh
  have site := site_of d.site pc hpc hpcd
  have st : ∃ w ent d' n, V5.Frame.stateAt (thread Q L) X h t =
      some (some (softState w ent d' n)) ∧ d'.site = d.site := ⟨w, ent, d, n, hs, rfl⟩
  rcases site with e | e | e
  · obtain ⟨u, kd, -, g2, c2⟩ := visit_stO hp hX hu ht ⟨w, ent, d, n, hs, e⟩
    exact .inl ⟨u, kd, g2, c2⟩
  · obtain ⟨u, kd, g2, c2⟩ := visit_waitStO hp hX hu ht ⟨w, ent, d, n, hs, e⟩
    exact .inl ⟨u, kd, g2, c2⟩
  · obtain ⟨w', ent', old, cnt, u, ev, rfl, hold, gev, pce, nu, d', n', hs', site', nxt⟩ :=
      back_PostVisit hp hX hu ht (by decide) ⟨w, ent, d, n, hs, e⟩
    rcases pred_bar20 nxt site' with ⟨t1, m1, a1, b1, c1, r1, ok1, kind1, skip1⟩ | t1 |
        ⟨t1, zero⟩
    · right
      obtain ⟨p, kd⟩ := ev
      have pc2 : p = 2255 := by simpa [t1, Site.pc] using pce
      subst pc2
      cases kind1
      obtain ⟨rfl, -, -⟩ := shuffle_2255_shape hp hX gev
      refine ⟨u, a1, b1, c1, r1, ok1, gev, (Control.skip_free L h a1 r1).symm.trans skip1, ?_⟩
      rw [flat_not_PostVisit gev (by simp [Execution.isBarId])]
    · obtain ⟨u2, kd, g2, c2⟩ := visit_waitStO hp hX hu (by omega) ⟨w', ent', old, cnt, hold, t1⟩
      refine .inl ⟨u2, kd, g2, ?_⟩
      have nb : Execution.isBarId 0 ev = false := by
        have : ev.pc = 2329 := by rw [pce, t1]; rfl
        rw [Lib.zero_event hX hp.block gev nu, this]
        decide +kernel
      rw [flat_not_PostVisit gev nb]
      exact c2
    · have hd : d' = d := by
        have h2 := Option.some.inj (Option.some.inj (hs.symm.trans hs'))
        simp [softState] at h2
        exact h2.1.2.2.symm
      subst hd
      omega

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end
end

/-! ## Softmax.Export.ExitPolls -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.V5.Progress
open PTX.V5.Core (countP_take_mono)

/-- **Softmax lane zero that exited polled every block's score slot.** -/
public theorem exited_polls {Q L m X g k pc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hu : NoUbLane X g)
    (hg : g<L.threads) (leader : g%L.block=0) (exit : X.get (g,k)=some ⟨pc,.exit⟩) :
    Lib.blocksOf Q L (g/L.block)≤V5.pollRound 1257 ((X.tr g).take k) := by
  by_contra! short
  have hi : Lib.blocksOf Q L (g/L.block)-1<Lib.blocksOf Q L (g/L.block) := by omega
  let r := Lib.blocksOf Q L (g/L.block)-1
  have issue {w ent d n j e} (get : X.get (g,j)=some e)
      (hs : V5.Frame.stateAt (thread Q L) X g j=some (some (softState w ent d n)))
      (site : d.site=.arrive) (iter : d.i=r) : False := by
    have ref : Ref _ d (softCounts n) := (reached_table hf hg (noUbBefore_of_get hX get) hs).2
    obtain ⟨s,i,v⟩ := d
    obtain rfl : s=.arrive := site
    change i=r at iter
    subst i
    have prev := (fcount hs (.poll 1257)).symm.trans (congrArg Cnt.s ref.ledger)
    change ((X.tr g).take j).countP (V5.okPollAt 1257)=r+1 at prev
    have len := (List.getElem?_eq_some_iff.mp get).1
    have done := Execution.exit_last hX hg exit
    change j<(X.tr g).length at len
    have mono := countP_take_mono (V5.okPollAt 1257) (X.tr g) (show j≤k by omega)
    change _ ≤ V5.pollRound 1257 ((X.tr g).take k) at mono
    omega
  have no : threadTime (scheduleV Q L) X g≤Lib.Slots.probArrival r ∧
      ∀ k pc, X.get (g,k)≠some ⟨pc,.exit⟩ := by
    apply data_deadline hp hX hu hg (by omega)
      (by unfold Lib.Slots.probArrival Lib.Slots.softmax Lib.Slots.frame; omega)
      (beforeArrival r) ⟨Nat.zero_le _,by decide⟩ (fun _ h => (arrival_clock h).1)
    · intro w ent d n j e get hs old eq
      obtain ⟨site,iter⟩ := (arrival_clock old).2 eq
      exact issue get hs site iter
    · intro w ent d n j e dn get hs old go
      have limit := reached_limit hp hX hg (List.getElem?_eq_some_iff.mp get).1.le hs
      have step := before_arrival_step leader (limit ▸ hi) old (issue get hs) go
      exact ⟨step,step.2⟩
  exact no.2 k pc exit

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.Producer -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.V5.Progress

/-- The arrival belongs to the CTA leader. Its per-lane ordinal distinguishes the
successive notifications even when their object addresses coincide. -/
@[expose] public def Published (L : Launch) (X : Execution) (g r : Nat) : Prop :=
  ∃ k, X.get (g,k)=some ⟨1013,.arrive (MbarRow.loc L g (Iface.pReady (MbarRow.slot2 r)))
    0 1 true .cta⟩ ∧ ((X.tr g).take k).countP (fun e => e.pc==1013)=r

public theorem prob_short {Q L m X g r} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hu : NoUbLane X g)
    (hg : g<L.threads) (leader : g%L.block=0) (hi : r<Lib.blocksOf Q L (g/L.block))
    (missing : ¬Published L X g r) :
    threadTime (scheduleV Q L) X g≤Lib.Slots.probArrival r ∧
      ∀ k pc, X.get (g,k)≠some ⟨pc,.exit⟩ := by
  have issue {w ent d n k e} (get : X.get (g,k)=some e)
      (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (softState w ent d n)))
      (site : d.site=.arrive) (iter : d.i=r) : False := by
    have nu (f : Fault) : e.kind≠.ub f := by
      cases e with | mk p kd => rintro rfl; exact hu.kind get f rfl
    obtain ⟨y,t,ins,o,rfl,ht,hc,fire⟩ := Data.softmax_fired5 hp hX get hs nu
    have pc := event_pcU (fun g h => thread_sound hp h) hX get hs nu
    have ref : Ref _ y.c (softCounts n) := (reached_table hf hg (noUbBefore_of_get hX get) hs).2
    obtain ⟨⟨s,i,v⟩,vv⟩ := y
    obtain rfl : s=.arrive := site
    change i=r at iter
    subst i
    have shape : ObjectEv L g r .arrive e := object_shape hp ht hc fire
    have eq : e=⟨1013,.arrive (MbarRow.loc L g (Iface.pReady (MbarRow.slot2 r)))
        0 1 true .cta⟩ := by
      cases e; congr 1
    have prev := (fcount hs (.atPc 1013)).symm.trans (congrArg Cnt.p ref.ledger)
    change _ = (if g%L.block%128=0 then r else 0) at prev
    exact missing ⟨k,eq ▸ get,by simpa only [cls,leader,Nat.zero_mod,ite_true] using prev⟩
  apply data_deadline hp hX hu hg (by omega)
    (by unfold Lib.Slots.probArrival Lib.Slots.softmax Lib.Slots.frame; omega)
    (beforeArrival r) ⟨Nat.zero_le _,by decide⟩ (fun _ h => (arrival_clock h).1)
  · intro w ent d n k e get hs old eq
    obtain ⟨site,iter⟩ := (arrival_clock old).2 eq
    exact issue get hs site iter
  · intro w ent d n k e dn get hs old go
    have limit := reached_limit hp hX hg (List.getElem?_eq_some_iff.mp get).1.le hs
    have step := before_arrival_step leader (limit ▸ hi) old (issue get hs) go
    exact ⟨step,step.2⟩

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.AlphaOperand -/

section

public section

/-! # The rescale factor a lane sends at pc 2242, from the words of its rounds

The value state of the softmax holds the running maximum and the round's new maximum, and the
rescale factor of the round follows from them (`Softmax.Data`). Along the trace these are functions
of the words the lane's shuffles of pc 1838 sent and received (`roundWords`): the value state
before the shuffle at pc 2242 carries `mRound` and `mxRound`, so the factor it sends is
`alphaWord` of them. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open Ref.Vals (mulE okVal)
open PTX.V5.Core (b32)
open PTX PTX.Proof Control Data PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft

variable {Q : Params} {L : Launch} {g : Nat}

private theorem word_nil {e : Event} (h : e.pc ≠ 1838) : wordOf e = [] := by
  obtain ⟨p, k⟩ := e
  cases k <;> simp_all [wordOf]

/-- The words of the accumulator load stay in the state from the load to the store. -/
private def OvInv (X : Execution) (g k : Nat) (y : Data.D) : Prop :=
  (y.c.site = .waitLdO ∨ y.c.site = .bar24 ∨ y.c.site = .stO) →
    ∃ j < k, ∃ a sh, X.get (g, j) = some ⟨2260, .tc (.ld a y.v.ov sh)⟩ ∧ y.v.ov.length = 64 ∧
      V5.pollRound 1257 ((X.tr g).take j) = V5.pollRound 1257 ((X.tr g).take k)

private theorem next_ov {e : Entry} {d dn : Control.D} {ev : Event}
    (step : Control.next e L g d ev = some (some dn)) :
    (dn.site = .waitLdO → d.site = .ldO) ∧ (dn.site = .bar24 → d.site = .waitLdO) ∧
      (dn.site = .stO → d.site = .bar24) := by
  obtain ⟨s, i, v⟩ := d
  have loop : ∀ t i, loopSite e t i ≠ .waitLdO ∧ loopSite e t i ≠ .bar24 ∧
      loopSite e t i ≠ .stO := by
    intro t i
    unfold loopSite
    split <;> first | decide | (split <;> decide)
  cases s <;> simp only [Control.next, advance] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals dsimp only
  all_goals first
    | exact ⟨fun h => absurd h (loop _ _).1, fun h => absurd h (loop _ _).2.1,
        fun h => absurd h (loop _ _).2.2⟩
    | simp_all

/-- One step keeps the words of the load, given the event of the load site. -/
private theorem ov_step {e : Entry} {X : Execution} {k : Nat} {old y : Data.D} {ev : Event}
    (he : X.get (g, k) = some ev) (inv : OvInv X g k old) (pc : ev.pc = old.c.site.pc)
    (hn : succ e L g old ev = some (some y))
    (ld : old.c.site = .ldO → ∃ a vals sh, ev = ⟨2260, .tc (.ld a vals sh)⟩ ∧
      vals.length = 64) : OvInv X g (k + 1) y := by
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  obtain ⟨n1, n2, n3⟩ := next_ov hnc
  intro hy
  rcases hy with h | h | h
  · obtain ⟨a, vals, sh, rfl, hl⟩ := ld (n1 h)
    refine ⟨k, by omega, a, sh, ?_, ?_, ?_⟩
    · simp [record, n1 h, he]
    · simp [record, n1 h, hl]
    · rw [poll_same he (by simp)]
  · have hs := n2 h
    obtain ⟨j, hj, a, sh, hg, hl, rd⟩ := inv (.inl hs)
    refine ⟨j, by omega, a, sh, ?_, ?_, ?_⟩
    · simp_all [record]
    · simp_all [record]
    · rw [poll_same he (by rw [pc, hs]; decide), rd]
  · have hs := n3 h
    obtain ⟨j, hj, a, sh, hg, hl, rd⟩ := inv (.inr (.inl hs))
    refine ⟨j, by omega, a, sh, ?_, ?_, ?_⟩
    · simp_all [record]
    · simp_all [record]
    · rw [poll_same he (by rw [pc, hs]; decide), rd]

private theorem round_inv {m : Mem0} {X : Execution} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) :
    ∀ k, k ≤ (X.tr g).length → ∀ s, V5.Frame.stateAt (lateThread Q L) X g k = some (some s) →
      Frame5.NoUbBefore X g k → (Early s → roundWords X g k = []) ∧
        ∀ w ent y n, s = softVState w ent y n →
          RoundInv L (roundWords X g k) y ∧ OvInv X g k y := by
  have key := Frame5.stateAt_inv (C := lateThread Q L) (X := X) (g := g)
    (fun k s => Frame5.NoUbBefore X g k → (Early s → roundWords X g k = []) ∧
      ∀ w ent y n, s = softVState w ent y n →
        RoundInv L (roundWords X g k) y ∧ OvInv X g k y)
    (by
      intro nub
      refine ⟨fun _ => by simp [roundWords], fun w ent y n h => ?_⟩
      rw [lateThread_init_eq] at h
      cases h)
    (by
      intro k e s s' he hs IH hn nub'
      have nub0 : Frame5.NoUbBefore X g k := fun j hj => nub' j (by omega)
      have he' : X.get (g, k) = some e := he
      have hu : ∀ f, e.kind ≠ .ub f := nub' k (by omega) e he'
      obtain ⟨E1, E2⟩ := IH nub0
      have words := roundWords_succ he'
      have pc := Frame5.event_pcU (fun g h => lateThread_sound hp h) hX he' hs hu
      refine ⟨fun hearly => ?_, fun w ent y n hsd => ?_⟩
      · have es := early_pred hn hearly
        rw [words, E1 es, word_nil (pc ▸ (early_pc es).2)]
        rfl
      · subst hsd
        rcases softV_pred hn with ⟨rfl, d, cnt, rfl⟩ | ⟨old, cnt, rfl, hv⟩
        · have es : Early (proVState (Q := Q) (L := L) (g := g) w d cnt) := .inr ⟨w, d, rfl⟩
          rw [words, E1 es, word_nil (pc ▸ (early_pc es).2)]
          exact ⟨round_init L, fun h => by rcases h with h | h | h <;> cases h⟩
        · rw [words]
          rw [softVState_pc] at pc
          refine ⟨round_step (E2 w ent old cnt rfl).1 hv pc fun h5 => ?_,
            ov_step he' (E2 w ent old cnt rfl).2 pc hv fun hld => ?_⟩
          · have p : e.pc = 1838 := by rw [pc, h5]; rfl
            have iss : Execution.isShfl e = true := by
              rw [Lib.shfl_event hX he' hu, p]
              decide
            obtain ⟨pc0, kind⟩ := e
            cases kind <;> simp [Execution.isShfl] at iss
            exact ⟨_, _, _, _, _, _, rfl⟩
          · obtain ⟨t, ins, o, ht, hc, fire⟩ := softVal_fired_at hp hX he' hs hu
            have pc2 : old.c.site.pc = 2260 := by rw [hld]; rfl
            rw [pc2] at hc fire
            obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_tc_6)
            have hw : Assumptions.all.any (·.tcLdWait t.pc) = false := by
              have hp0 : t.pc = Ref.Softmax.Site.pc old.c.site :=
                (softValEx ent L g).atD_pc ht
              rw [hp0, hld]
              decide +kernel
            obtain ⟨a, vals, hl, rfl⟩ :=
              Export.V5Ops.fires_tcLd_kind (sh := .s16x32bx2 64) (fun s h => nomatch h) fire hw hu
            exact ⟨a, vals, _, rfl, by rw [hl]; rfl⟩)
  exact fun k hk s hs nub => key k s hk hs nub

/-- **The rescale factor a lane sends at pc 2242** is the one the words of its rounds leave: the
running maximum before the round and the round's new maximum are functions of the words the
shuffles of pc 1838 before sent and received. -/
theorem alpha_operand {m : Mem0} {X : Execution} {j : Nat} {a r : Value}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (st : Stage X 0 g j a r) :
    a = alphaWord (scaleW L) (mRound L X g j) (mxRound L X g j) := by
  obtain ⟨ok, get⟩ := st
  have clean : ∀ f, (Event.mk (2242 + 2 * 0) (.shfl .bfly a (8 >>> 0) 31 r ok)).kind ≠ .ub f :=
    fun _ => nofun
  obtain ⟨w, ent, d, n, hsc, atpc⟩ := at_site hp hX get clean (by show 574 < 2242 + 2 * 0; omega)
    (by show 2242 + 2 * 0 < 2331; omega)
  obtain ⟨y, hy, hs⟩ := lateSoft_of_control hsc
  have len := (List.getElem?_eq_some_iff.mp get).1.le
  have nub := Frame5.noUbBefore_of_get hX get
  have inv := ((round_inv hp hX j len _ hs nub).2 w ent y n rfl).1
  have site : y.c.site = .shfl7 := by
    have h7 : y.c.site.pc = 2242 := by
      have := atpc
      rw [← hy] at this
      exact this.symm
    revert h7
    cases y.c.site <;> repeat' first | decide +kernel | (rename_i i; revert i)
  have round : inRound y.c.site = true := by rw [site]; rfl
  obtain ⟨ps0, p, hps, hm, hmx⟩ := inv.2.2 round
  obtain ⟨t, ins, o, ht, hc, fire⟩ := softVal_fired_at hp hX get hs clean
  have h7 : y.c.site.pc = 2242 := by rw [site]; rfl
  rw [h7] at hc fire
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_shfl_7)
  obtain ⟨same, -, -, -⟩ := Lib.shfl_operand (n := 8) (m := (8 : Nat)) (bv := 8) rfl rfl fire rfl
  have reg : t.regs 507 = some (alphaWord (scaleW L) y.v.m y.v.mx) := by
    refine softVal_dataAt ht (507, _) ?_
    change (507, alphaWord (scaleW L) y.v.m y.v.mx) ∈ Ref.SoftmaxVals.dFS L y.c.site y.v
    rw [← dFS_native]
    exact round_sub round y.v _ (by simp [alphaFacts, alphaWord])
  have eq : a = alphaWord (scaleW L) y.v.m y.v.mx := Option.some.inj (same.symm.trans reg)
  rw [eq, hm, hmx]
  have last : (roundWords X g j).getLast? = some p := by rw [hps]; simp
  have drop : (roundWords X g j).dropLast = ps0 := by rw [hps]; simp
  simp only [mRound, mxRound, last, drop]
  rw [hm]

/-- **The words a lane stores at pc 2328** are the rescale factor of its round times the words
the accumulator load of pc 2260 returned. -/
theorem rescale_store {m : Mem0} {X : Execution} {k a : Nat} {vals : List Value} {sh : TcShape}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (get : X.get (g, k) = some ⟨2328, .tc (.st a vals sh)⟩) :
    vals.length = 64 ∧ ∃ j < k, ∃ a' ov sh', X.get (g, j) = some ⟨2260, .tc (.ld a' ov sh')⟩ ∧
      ov.length = 64 ∧ ∀ i < 64, vals[i]? = some (okVal (.bits 32 0)
        (mulE false (alphaWord (scaleW L) (mRound L X g k) (mxRound L X g k))
          (ov.getD i (b32 0)))) := by
  have clean : ∀ f, (Event.mk 2328 (.tc (.st a vals sh))).kind ≠ .ub f := fun _ => nofun
  obtain ⟨w, ent, d, n, hsc, atpc⟩ := at_site hp hX get clean (by show 574 < 2328; omega)
    (by show 2328 < 2331; omega)
  obtain ⟨y, hy, hs⟩ := lateSoft_of_control hsc
  have len := (List.getElem?_eq_some_iff.mp get).1.le
  have nub := Frame5.noUbBefore_of_get hX get
  obtain ⟨rinv, oinv⟩ := (round_inv hp hX k len _ hs nub).2 w ent y n rfl
  have site : y.c.site = .stO := by
    have h7 : y.c.site.pc = 2328 := by
      have := atpc
      rw [← hy] at this
      exact this.symm
    revert h7
    cases y.c.site <;> repeat' first | decide +kernel | (rename_i i; revert i)
  have round : inRound y.c.site = true := by rw [site]; rfl
  obtain ⟨ps0, p, hps, hm, hmx⟩ := rinv.2.2 round
  obtain ⟨j, hj, a', sh', hg, hl, -⟩ := oinv (.inr (.inr site))
  obtain ⟨t, ins, o, ht, hc, fire⟩ := softVal_fired_at hp hX get hs clean
  obtain ⟨hl64, hwords⟩ :=
    rs_site_words (ent := ent) (a := a) (vals := vals) (sh := sh) ht hc fire site
  refine ⟨hl64, j, hj, a', y.v.ov, sh', hg, hl, ?_⟩
  intro i hi
  have last : (roundWords X g k).getLast? = some p := by rw [hps]; simp
  have drop : (roundWords X g k).dropLast = ps0 := by rw [hps]; simp
  rw [hwords i hi]
  simp only [mRound, mxRound, last, drop, hm, hmx]

/-- **A rescale store follows the accumulator load of its own round** in its thread. -/
theorem rescale_round {m : Mem0} {X : Execution} {k a : Nat} {vals : List Value} {sh : TcShape}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (get : X.get (g, k) = some ⟨2328, .tc (.st a vals sh)⟩) :
    ∃ j < k, ∃ a' ov sh', X.get (g, j) = some ⟨2260, .tc (.ld a' ov sh')⟩ ∧
      V5.pollRound 1257 ((X.tr g).take j) = V5.pollRound 1257 ((X.tr g).take k) := by
  have clean : ∀ f, (Event.mk 2328 (.tc (.st a vals sh))).kind ≠ .ub f := fun _ => nofun
  obtain ⟨w, ent, d, n, hsc, atpc⟩ := at_site hp hX get clean (by show 574 < 2328; omega)
    (by show 2328 < 2331; omega)
  obtain ⟨y, hy, hs⟩ := lateSoft_of_control hsc
  have len := (List.getElem?_eq_some_iff.mp get).1.le
  have nub := Frame5.noUbBefore_of_get hX get
  obtain ⟨-, oinv⟩ := (round_inv hp hX k len _ hs nub).2 w ent y n rfl
  have site : y.c.site = .stO := by
    have h7 : y.c.site.pc = 2328 := by
      have := atpc
      rw [← hy] at this
      exact this.symm
    revert h7
    cases y.c.site <;> repeat' first | decide +kernel | (rename_i i; revert i)
  obtain ⟨j, hj, a', sh', hg, -, rd⟩ := oinv (.inr (.inr site))
  exact ⟨j, hj, a', y.v.ov, sh', hg, rd⟩

/-- A shuffle of pc 1838 is a butterfly shuffle of the lane 16 away. -/
public theorem shfl5_shape {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat}
    {mode a b c recv ok} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (get : X.get (g, k) = some ⟨1838, .shfl mode a b c recv ok⟩) :
    mode = .bfly ∧ b = 16 ∧ c = 31 := by
  have clean : ∀ f, (Event.mk 1838 (.shfl mode a b c recv ok)).kind ≠ .ub f := fun _ => nofun
  obtain ⟨w, ent, d, n, hs, atpc⟩ := at_site hp hX get clean (by show 574 < 1838; omega)
    (by show 1838 < 2331; omega)
  obtain ⟨t, ins, o, _, _, hc, fire⟩ :=
    Frame5.fired_siteU (fun g hg => thread_sound hp hg) hX get hs clean
  change kernel.code[d.site.pc]? = some ins at hc
  change Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) _ o at fire
  rw [← atpc] at hc fire
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_shfl_5)
  obtain ⟨-, hm, hb, hc⟩ := Lib.shfl_operand (n := 16) (m := (16 : Nat)) (bv := 16)
    rfl rfl fire rfl
  exact ⟨hm, hb, hc⟩

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end
end

/-! ## Softmax.Export.BflyStages -/

section

/-! # The words of the minimum butterfly are `.f32` data

Stage `0` sends the rescale factor, a number (`alphaWord_has`); a later stage sends the minimum of
the previous stage's words (`stage_back`), which is a datum when both are (`Lib.minWord_dat`).
The word a lane receives is the partner's sent word (`stage_partner`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX Data

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A clean value that reads as an extended real is a datum of four bytes. -/
public theorem dat32_of_read {v : Value} (hc : V5.Core.Clean v) {x : EReal}
    (hr : Assumption.readEReal .f32 v = some (.ok x)) : Ref.Epilogue.D32 v := by
  obtain ⟨hb, hs, -⟩ := hc
  refine ⟨?_, hb, hs⟩
  by_cases hfl : ∃ x, v = .float .f32 x
  · obtain ⟨x, rfl⟩ := hfl
    exact (Ref.Epilogue.d32_float x).1
  rcases hc : classify .f32 v with e | c
  · exfalso
    cases v with
    | float f x =>
      have hf : f ≠ .f32 := fun h => hfl ⟨x, by rw [h]⟩
      simp [Assumption.readEReal, hf, hc, Assumption.readEReal.ofDatum] at hr
    | _ => simp [Assumption.readEReal, hc, Assumption.readEReal.ofDatum] at hr
  · exact ⟨c, rfl⟩

/-- A value that reads as a number is a datum of four bytes. -/
public theorem dat32_of_fl {v : Value} (h : SK.fl.Has v) : Ref.Epilogue.D32 v :=
  dat32_of_read h.1 h.2.choose_spec

/-- A number or `-inf` is a datum of four bytes. -/
public theorem dat32_of_ni {v : Value} (h : SK.ni.Has v) : Ref.Epilogue.D32 v := by
  rcases h with ⟨hc, r, hr⟩ | rfl
  · exact dat32_of_read hc hr
  · exact Ref.Epilogue.d32_bits _

/-- **The words of stage `k` of the butterfly are data**: the one a lane sends and the one it
receives. -/
public theorem stage_dat (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (hR : ∀ g j, g % L.block < 128 → ∀ p ∈ roundWords X g j, SK.ni.Has p.1 ∧ SK.ni.Has p.2) :
    ∀ k, k ≤ 3 → ∀ g j a r, g % L.block < 128 → Stage X k g j a r →
      Ref.Epilogue.D32 a ∧ Ref.Epilogue.D32 r := by
  have send : ∀ k, k ≤ 3 → ∀ g j a r, g % L.block < 128 → Stage X k g j a r →
      Ref.Epilogue.D32 a := by
    intro k
    induction k with
    | zero =>
      intro _ g j a r lane st
      rw [alpha_operand hp hX st]
      exact dat32_of_fl (alphaWord_has hp (hR g j lane))
    | succ k ih =>
      intro hk g j a r lane st
      obtain ⟨j', a', r', -, st', rfl⟩ := stage_back hp hX (by omega) st
      obtain ⟨j2, r2, st2, -, low⟩ := stage_partner hp hX hf (by omega) lane st'
      exact Lib.minWord_dat (ih (by omega) g j' a' r' lane st')
        (ih (by omega) _ j2 r' r2 low st2)
  intro k hk g j a r lane st
  obtain ⟨j2, r2, st2, -, low⟩ := stage_partner hp hX hf hk lane st
  exact ⟨send k hk g j a r lane st, send k hk _ j2 r r2 low st2⟩

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.RescaleOrder -/

section

/-! # The accumulator load and the rescale store of a round

In a thread, the accumulator load of pc 2260 of a round (the rounds are counted by the successful
polls of pc 1257) is the only one of its round, and it comes before the rescale store of pc 2328 of
the round, which exists only after a load of the round. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.Proof Control Data Soft

variable {Q : Params} {L : Launch} {g : Nat}

/-- The sites of a round strictly before the accumulator load. -/
private def beforeLd : Site → Bool
  | .shfl4 | .ldS | .waitLd | .shfl5 | .shfl6 | .waitO | .bar22 | .shfl7 | .shfl8 | .shfl9
  | .shfl10 | .store10 | .bar23 | .ldL | .shfl11 | .shfl12 => true
  | _ => false

private def upToLd (s : Site) : Bool := beforeLd s || decide (s = .ldO)

private theorem next_dom {e : Entry} {d dn : Control.D} {ev : Event}
    (step : Control.next e L g d ev = some (some dn)) (h : upToLd dn.site = true) :
    beforeLd d.site = true ∨ (d.site = .waitS ∧ ∃ a b c s, ev.kind = .wait a b true c s) := by
  obtain ⟨s, i, v⟩ := d
  have loop : ∀ t i, upToLd (loopSite e t i) = false := by
    intro t i
    unfold loopSite
    split <;> first | decide | (split <;> decide)
  cases s <;> simp only [Control.next, advance] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals dsimp only at h ⊢
  all_goals first
    | (rw [loop] at h; exact absurd h (by decide))
    | exact absurd h (by decide)
    | (left; decide)
    | (right; rename_i hk hok; subst hok; exact ⟨rfl, _, _, _, _, hk⟩)
    | exact absurd h (by simp [upToLd, beforeLd])

private theorem before_pc (s : Site) (h : beforeLd s = true) : s.pc ≠ 1257 ∧ s.pc ≠ 2260 := by
  cases s <;> simp_all [beforeLd, Site.pc]

private theorem site_2260_RescaleOrder (s : Site) (h : s.pc = 2260) : s = .ldO := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- No accumulator load of the round before the sites up to its own. -/
private def NoLd (X : Execution) (g k : Nat) (y : Data.D) : Prop :=
  upToLd y.c.site = true → ∀ kl < k, ∀ kd, X.get (g, kl) = some ⟨2260, kd⟩ →
    V5.pollRound 1257 ((X.tr g).take kl) < V5.pollRound 1257 ((X.tr g).take k)

private theorem no_ld {m : Mem0} {X : Execution} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) :
    ∀ k, k ≤ (X.tr g).length → ∀ s, V5.Frame.stateAt (lateThread Q L) X g k = some (some s) →
      Frame5.NoUbBefore X g k → ∀ w ent y n, s = softVState w ent y n → NoLd X g k y := by
  refine soft_induct hp hX (fun k y => NoLd X g k y) (fun _ h => ?_) ?_
  · exact absurd h (by decide)
  intro k ent old y e he hu pc hn IH
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  intro hy kl hkl kd hget
  rcases next_dom hnc hy with hb | ⟨hw, a, b, c, s, hk⟩
  · obtain ⟨n1, n2⟩ := before_pc _ hb
    have hold : upToLd old.c.site = true := by simp [upToLd, hb]
    rw [poll_same he (by rw [pc]; exact n1)]
    by_cases hlk : kl = k
    · subst hlk
      rw [he] at hget
      obtain rfl := Option.some.inj hget
      exact absurd pc (by simpa using n2.symm)
    · exact IH hold kl (by omega) kd hget
  · have p1257 : e.pc = 1257 := by rw [pc, hw]; rfl
    have step := poll_step he
    have ok : V5.okPollAt 1257 e = true := by
      obtain ⟨p, kk⟩ := e
      change p = 1257 at p1257
      change kk = _ at hk
      subst hk p1257
      simp [V5.okPollAt]
    simp only [ok, ite_true] at step
    rw [step]
    by_cases hlk : kl = k
    · subst hlk
      rw [he] at hget
      obtain rfl := Option.some.inj hget
      exact absurd p1257 (by simp)
    · have := poll_mono (X := X) (g := g) (show kl ≤ k by omega)
      omega

public theorem ld_rounds {m : Mem0} {X : Execution} {k a : Nat} {ov : List Value}
    {sh : TcShape} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (get : X.get (g, k) = some ⟨2260, .tc (.ld a ov sh)⟩) :
    ∀ kl < k, ∀ kd, X.get (g, kl) = some ⟨2260, kd⟩ →
      V5.pollRound 1257 ((X.tr g).take kl) < V5.pollRound 1257 ((X.tr g).take k) := by
  have clean : ∀ f, (Event.mk 2260 (.tc (.ld a ov sh))).kind ≠ .ub f := fun _ => nofun
  obtain ⟨w, ent, d, n, hsc, atpc⟩ := at_site hp hX get clean (by show 574 < 2260; omega)
    (by show 2260 < 2331; omega)
  obtain ⟨y, hy, hs⟩ := lateSoft_of_control hsc
  have len := (List.getElem?_eq_some_iff.mp get).1.le
  have nub := Frame5.noUbBefore_of_get hX get
  have site : y.c.site = .ldO := site_2260_RescaleOrder _ (by
    have := atpc
    rw [← hy] at this
    exact this.symm)
  exact no_ld hp hX k len _ hs nub w ent y n rfl (by rw [site]; decide)

/-- **Every rescale store has the accumulator load of its round before it.** -/
public theorem rescale_ld {m : Mem0} {X : Execution} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) :
    ∀ t k a vals sh, X.get (t, k) = some ⟨2328, .tc (.st a vals sh)⟩ →
      ∃ kl < k, ∃ a' ov sh', X.get (t, kl) = some ⟨2260, .tc (.ld a' ov sh')⟩ ∧
        V5.pollRound 1257 ((X.tr t).take kl) = V5.pollRound 1257 ((X.tr t).take k) :=
  fun _ _ _ _ _ get => rescale_round hp hX get

/-- **Every accumulator load of a round precedes every rescale store of the round.** -/
public theorem ld_before_st {m : Mem0} {X : Execution} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) :
    ∀ t kl k a' ov sh' a vals sh, X.get (t, kl) = some ⟨2260, .tc (.ld a' ov sh')⟩ →
      X.get (t, k) = some ⟨2328, .tc (.st a vals sh)⟩ →
      V5.pollRound 1257 ((X.tr t).take kl) = V5.pollRound 1257 ((X.tr t).take k) → kl < k := by
  intro t kl k a' ov sh' a vals sh hl hs eq
  obtain ⟨j, hj, a2, ov2, sh2, hjg, rj⟩ := rescale_round hp hX hs
  rcases Nat.lt_trichotomy kl j with h | h | h
  · have := ld_rounds hp hX hjg kl h _ hl
    omega
  · omega
  · have := ld_rounds hp hX hl j h _ hjg
    omega

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.RescaleWordsAt -/

section

/-! # The words of the rescale store are numbers

The store of pc 2328 writes the rescale factor times the words of the accumulator load
(`rescale_store`). The factor is a number (`alphaWord_has`, from the words of the rounds), so the
words are numbers when the loaded words are. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open Ref.Vals (okVal)
open PTX.V5.Step (erealValue_coe mulEReal_coe)
open PTX.V5.Core (b32)
open PTX PTX.Proof Control Data

variable {Q : Params} {L : Launch} {g : Nat}

/-- **Every word of the rescale store is a single-precision number**, when the words of the
accumulator loads before it are and the words of the rounds are numbers or `-inf`. -/
public theorem rescale_event {m : Mem0} {X : Execution} {k a : Nat} {vals : List Value}
    {sh : TcShape} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hR : g % L.block < 128 → ∀ p ∈ roundWords X g k, SK.ni.Has p.1 ∧ SK.ni.Has p.2)
    (hov : ∀ j < k, ∀ a' ov sh', X.get (g, j) = some ⟨2260, .tc (.ld a' ov sh')⟩ →
      ∀ x ∈ ov, ∃ r : ℝ, x = .float .f32 r)
    (get : X.get (g, k) = some ⟨2328, .tc (.st a vals sh)⟩) :
    ∀ v ∈ vals, ∃ r : ℝ, v = .float .f32 r := by
  have clean : ∀ f, (Event.mk 2328 (.tc (.st a vals sh))).kind ≠ .ub f := fun _ => nofun
  obtain ⟨w, ent, d, n, hsc, -⟩ := at_site hp hX get clean (by show 574 < 2328; omega)
    (by show 2328 < 2331; omega)
  have lane : g % L.block < 128 := data_warp hp hX (List.getElem?_eq_some_iff.mp get).1.le hsc
  obtain ⟨hl, j, hj, a', ov, sh', hg, hlen, hv⟩ := rescale_store hp hX get
  obtain ⟨-, x, hx⟩ := alphaWord_has hp (hR lane)
  intro v hvm
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvm
  have e := hv i (hl ▸ hi)
  rw [List.getElem?_eq_getElem hi] at e
  have hmem : ov.getD i (b32 0) ∈ ov := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _
  obtain ⟨r, hr⟩ := hov j hj a' ov sh' hg _ hmem
  rw [hr, Lib.mulE_reads (vb := .float .f32 r) hx (V5.Core.readEReal_float r)
    (mulEReal_coe x r), erealValue_coe] at e
  exact ⟨x * r, by simpa [okVal, V5.Core.f32] using Option.some.inj e⟩

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.StageCover -/

section

/-! # The minimum butterfly is below the factor of every lane it covers

The words of the stages of the minimum butterfly are numbers (the first stage sends the lane's
rescale factor); a stage `k` word of a lane is at most the first-stage word of every lane of its
warp that the stage covers: the lane itself, and the lanes whose index differs from it by a
subset of the offsets below `k`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX Lib

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The lane `h` of stage `k` covers the lane `y`: same warp, same half, and the lane indices differ
by none of the offsets from stage `k` on. -/
@[expose] public def Cover (k h y : Nat) : Prop :=
  h - h % 32 = y - y % 32 ∧ (h % 32 ^^^ y % 32) < 16 ∧ (h % 32 ^^^ y % 32) &&& (15 >>> k) = 0

private theorem cover_flip (k : Nat) (hk : k < 4) : ∀ a < 32, ∀ b < 32,
    ((a ^^^ b) < 16 ∧ (a ^^^ b) &&& (15 >>> (k + 1)) = 0) →
    (((a ^^^ b) < 16 ∧ (a ^^^ b) &&& (15 >>> k) = 0) ∨
      (((a ^^^ 8 >>> k) ^^^ b) < 16 ∧ ((a ^^^ 8 >>> k) ^^^ b) &&& (15 >>> k) = 0)) := by
  interval_cases k <;> decide +kernel

private theorem cover_step {k h y : Nat} (hk : k < 4) (c : Cover (k + 1) h y) :
    Cover k h y ∨ Cover k (h - h % 32 + (h % 32 ^^^ 8 >>> k)) y := by
  obtain ⟨w, x, z⟩ := c
  have a : h % 32 < 32 := Nat.mod_lt _ (by decide)
  have b : y % 32 < 32 := Nat.mod_lt _ (by decide)
  have f : h % 32 ^^^ 8 >>> k < 32 := Nat.xor_lt_two_pow (n := 5) a (by
    interval_cases k <;> decide)
  have e : (h - h % 32 + (h % 32 ^^^ 8 >>> k)) % 32 = h % 32 ^^^ 8 >>> k := by omega
  have e2 : h - h % 32 + (h % 32 ^^^ 8 >>> k) - (h - h % 32 + (h % 32 ^^^ 8 >>> k)) % 32 =
      h - h % 32 := by omega
  rcases cover_flip k hk _ a _ b ⟨x, z⟩ with ⟨x1, z1⟩ | ⟨x1, z1⟩
  · exact .inl ⟨w, x1, z1⟩
  · exact .inr ⟨by rw [e2, w], by rw [e]; exact x1, by rw [e]; exact z1⟩

private theorem cover_zero {h y : Nat} (c : Cover 0 h y) : h = y := by
  obtain ⟨w, x, z⟩ := c
  have a : h % 32 < 32 := Nat.mod_lt _ (by decide)
  have b : y % 32 < 32 := Nat.mod_lt _ (by decide)
  have : ∀ a < 32, ∀ b < 32, (a ^^^ b) < 16 → (a ^^^ b) &&& (15 >>> 0) = 0 → a = b := by
    decide +kernel
  have := this _ a _ b x z
  omega

private theorem coe_min' (x y : ℝ) : ((min x y : ℝ) : EReal) = min (x : EReal) (y : EReal) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (EReal.coe_le_coe_iff.2 h)]
  · rw [min_eq_right h, min_eq_right (EReal.coe_le_coe_iff.2 h)]

private theorem minE_rd {a b : Value} {x y : ℝ} (ha : Rd a x) (hb : Rd b y) :
    Ref.Softmax.minV a b = .ok (Assumption.erealValue .f32 ((min x y : ℝ) : EReal)) := by
  have ha' : Assumption.readEReal .f32 a = some (.ok (x : EReal)) := ha
  have hb' : Assumption.readEReal .f32 b = some (.ok (y : EReal)) := hb
  simp only [Ref.Softmax.minV, V5.Step.idealOr, V5.Step.idealBin, ha', hb',
    Assumption.bindRead, Option.map_some, Option.getD_some, coe_min']

/-- The minimum of two words that read as numbers reads as the minimum. -/
public theorem rd_min {a b : Value} {x y : ℝ} (ha : Rd a x) (hb : Rd b y) :
    Rd (minWord a b) ((min x y : ℝ) : EReal) := by
  unfold minWord
  rw [minE_rd ha hb]
  exact Proof.readEReal_erealValue_f32 _

/-- **A decision on two minima below one does not skip.** -/
public theorem skip_false {L : Launch} {a b : Value} {x y : ℝ} (ha : Rd a x) (hb : Rd b y)
    (h : min x y < 1) : Lib.rescaleSkip L a b = false := by
  rw [← Control.skip_free L 0 a b, Ref.Softmax.skipRescale_eq]
  have hm : Ref.Softmax.minV a b =
      .ok (Assumption.erealValue .f32 ((min x y : ℝ) : EReal)) := by
    simp only [Ref.Softmax.minV, V5.Step.idealOr, V5.Step.idealBin, show
      Assumption.readEReal .f32 a = some (.ok (x : EReal)) from ha, show
      Assumption.readEReal .f32 b = some (.ok (y : EReal)) from hb,
      Assumption.bindRead, Option.map_some, Option.getD_some, ← coe_min']
  have one : Assumption.readEReal .f32 (.bits 32 (BitVec.ofNat 64 1065353216)) =
      some (.ok ((1 : ℝ) : EReal)) := Data.rd_one
  have hmin := Proof.readEReal_erealValue_f32 ((min x y : ℝ) : EReal)
  rw [hm]
  change (Ref.Softmax.cmpB _).toOption.getD false = false
  unfold Ref.Softmax.cmpB Ref.Softmax.cmpIdeal
  rw [hmin, one]
  have hlt : ((min x y : ℝ) : EReal) < ((1 : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr h
  exact decide_eq_false (not_le.mpr hlt)

private theorem min_step {a b : Value} {x y : ℝ} {v0 : EReal} {P R : Prop} (ha : Rd a x)
    (hb : Rd b y) (f1 : P → (x : EReal) ≤ v0) (f2 : R → (y : EReal) ≤ v0) {z : ℝ}
    (hz : Rd (minWord a b) z) (c : P ∨ R) : (z : EReal) ≤ v0 := by
  have e : z = min x y := by
    have := (rd_min ha hb).symm.trans hz
    exact (Option.some.inj this |> Except.ok.inj |> EReal.coe_eq_coe_iff.1).symm
  subst e
  rw [coe_min']
  rcases c with c | c
  · exact (min_le_left _ _).trans (f1 c)
  · exact (min_le_right _ _).trans (f2 c)

/-- **Every stage word is a number, and at most the first-stage word of each lane covered.** The
first-stage word of the lane `y` at the shuffle count `C` is at most `v0`; the stage `k` events at
the count `C + k` read as numbers, below `v0` where they cover `y`. -/
public theorem stage_cover (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (hR : ∀ g j, g % L.block < 128 → ∀ p ∈ Data.roundWords X g j, SK.ni.Has p.1 ∧ SK.ni.Has p.2)
    {y C : Nat} {v0 : EReal}
    (H0 : ∀ j a r, Stage X 0 y j a r → ((X.tr y).take j).countP Execution.isShfl = C →
      ∀ x : ℝ, Rd a x → (x : EReal) ≤ v0) :
    ∀ k, k ≤ 3 → ∀ h j a r, h % L.block < 128 → Stage X k h j a r →
      ((X.tr h).take j).countP Execution.isShfl = C + k →
      (∃ x : ℝ, Rd a x) ∧ (Cover k h y → ∀ x : ℝ, Rd a x → (x : EReal) ≤ v0) := by
  intro k
  induction k with
  | zero =>
    intro _ h j a r lane st cnt
    have ea := alpha_operand hp hX st
    obtain ⟨-, x, hx⟩ := (show SK.fl.Has _ from Data.alphaWord_has hp (hR h j lane))
    rw [← ea] at hx
    refine ⟨⟨x, hx⟩, fun c z hz => ?_⟩
    obtain rfl := cover_zero c
    exact H0 j a r st cnt z hz
  | succ k ih =>
    intro hk h j a r lane st cnt
    obtain ⟨j', a', r', rfl, st', rfl⟩ := stage_back hp hX (by omega) st
    obtain ⟨j2, r2, st2, c2, low⟩ := stage_partner hp hX hf (by omega) lane st'
    obtain ⟨ok, get⟩ := st'
    have c1 : ((X.tr h).take j').countP Execution.isShfl = C + k := by
      have := count_succ get
      simp [Execution.isShfl] at this
      omega
    obtain ⟨⟨x1, d1⟩, f1⟩ := ih (by omega) h j' a' r' lane ⟨ok, get⟩ c1
    obtain ⟨⟨x2, d2⟩, f2⟩ := ih (by omega) _ j2 r' r2 low st2 (c2.trans c1)
    refine ⟨⟨min x1 x2, rd_min d1 d2⟩, fun c z hz => ?_⟩
    rcases cover_step (by omega) c with c' | c'
    · exact min_step d1 d2 (f1 · x1 d1) (f2 · x2 d2) hz (.inl c')
    · exact min_step d1 d2 (f1 · x1 d1) (f2 · x2 d2) hz (.inr c')

/-- **A stage word is the last of a chain of first-stage shuffles one position apart.** -/
public theorem stage_origin (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) :
    ∀ k, k ≤ 3 → ∀ h j a r, Stage X k h j a r → ∃ j0 a0 r0, Stage X 0 h j0 a0 r0 ∧ j = j0 + k ∧
      ((X.tr h).take j).countP Execution.isShfl =
        ((X.tr h).take j0).countP Execution.isShfl + k ∧
      V5.pollRound 1257 ((X.tr h).take (j + 1)) = V5.pollRound 1257 ((X.tr h).take j0) := by
  intro k
  induction k with
  | zero =>
    intro _ h j a r st
    obtain ⟨ok, get⟩ := st
    exact ⟨j, a, r, ⟨ok, get⟩, rfl, rfl, poll_keep get (by show 2242 + 2 * 0 ≠ 1257; omega)⟩
  | succ k ih =>
    intro hk h j a r st
    obtain ⟨j', a', r', rfl, st', -⟩ := stage_back hp hX (by omega) st
    obtain ⟨j0, a0, r0, s0, e1, c1, p1⟩ := ih (by omega) h j' a' r' st'
    obtain ⟨ok, get⟩ := st'
    obtain ⟨ok2, get2⟩ := st
    refine ⟨j0, a0, r0, s0, by omega, ?_, ?_⟩
    · have := count_succ get
      simp [Execution.isShfl] at this
      omega
    · rw [poll_keep get2 (by show 2242 + 2 * (k + 1) ≠ 1257; omega), p1]

/-- **The word a scratch store writes is a number, and at most the first-stage word of every lane
the last two stages cover.** -/
public theorem store_cover (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (hR : ∀ g j, g % L.block < 128 → ∀ p ∈ Data.roundWords X g j, SK.ni.Has p.1 ∧ SK.ni.Has p.2)
    {y C : Nat} {v0 : EReal}
    (H0 : ∀ j a r, Stage X 0 y j a r → ((X.tr y).take j).countP Execution.isShfl = C →
      ∀ x : ℝ, Rd a x → (x : EReal) ≤ v0)
    {h j : Nat} {a r : Value} (lane : h % L.block < 128) (st : Stage X 3 h j a r)
    (cnt : ((X.tr h).take j).countP Execution.isShfl = C + 3) :
    (∃ x : ℝ, Rd (minWord a r) x) ∧
      (Cover 4 h y → ∀ x : ℝ, Rd (minWord a r) x → (x : EReal) ≤ v0) := by
  obtain ⟨j2, r2, st2, c2, low⟩ := stage_partner hp hX hf le_rfl lane st
  obtain ⟨⟨x1, d1⟩, f1⟩ := stage_cover hp hX hf hR H0 3 le_rfl h j a r lane st cnt
  obtain ⟨⟨x2, d2⟩, f2⟩ := stage_cover hp hX hf hR H0 3 le_rfl _ j2 r r2 low st2 (c2.trans cnt)
  refine ⟨⟨min x1 x2, rd_min d1 d2⟩, fun c z hz => ?_⟩
  rcases cover_step (by omega) c with c' | c'
  · exact min_step d1 d2 (f1 · x1 d1) (f2 · x2 d2) hz (.inl c')
  · exact min_step d1 d2 (f1 · x1 d1) (f2 · x2 d2) hz (.inr c')

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.PackLate -/

section

/-! # The first pack reads numbers

A state of a lane at a pack of pcs 952 to 998 comes from the state after an event of the code
after the row sum; the exponentials' pairs it holds are numbers (`PkIn`), and the unpacked halves
the pack reads are numbers too. The second pack reads preserved scalar probabilities. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open RegisterFacts (holds_mem mem_factsFrom)
open PTX PTX.Proof PTX.Assumption Control Data Lib

variable {Q : Params} {L : Launch} {g : Nat}

set_option maxRecDepth 100000

private theorem round_site (s : Site) (h1 : 2234 ≤ s.pc) (h2 : s.pc ≤ 2329) :
    inRound s = true := by
  revert h1 h2
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem code_999 : (match kernel.code[999]? with
    | some ins => ins.guard.isNone && !ins.op.isLocal | none => false) = true := by
  decide +kernel

private abbrev unpackPair (lo hi src : Nat) : Instr :=
  ⟨none, .move ⟨.unpack, .int .b 64, [some lo, some hi], [.reg src]⟩⟩

private def pairedPack (i : Instr) (c : CvtInstr) : Bool :=
  match i, c.srcs with
  | ⟨none, .move ⟨.unpack, .int .b 64, [some lo, some hi], [.reg src]⟩⟩, [.reg a, .reg b] =>
      hi == a && lo == b && decide (1994 ≤ src ∧ src < 2018) && lo != hi
  | _, _ => false

private theorem pairedPack_spec {i : Instr} {c : CvtInstr} (h : pairedPack i c = true) :
    ∃ lo hi src, i = unpackPair lo hi src ∧ c.srcs = [.reg hi, .reg lo] ∧
      (1994 ≤ src ∧ src < 2018) ∧ lo ≠ hi := by
  unfold pairedPack at h
  split at h
  next _ _ lo hi src a b heq =>
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, hs⟩, hn⟩ := h
    exact ⟨lo, hi, src, rfl, heq, hs, hn⟩
  next => cases h

private def pairPackScan (pc : Nat) (i : Instr) : Bool :=
  !(951 ≤ pc && pc ≤ 998) ||
    (succs pc i.op == [pc + 1] && !Assumptions.emuSites.contains pc &&
      match kernel.code[pc + 1]? with
      | some ⟨none, .cvt c⟩ => !Iface.packOp (.cvt c) || pairedPack i c
      | _ => true)

private theorem pairPackScan_ok : scanCode pairPackScan kernel.code 0 = true := by
  decide +kernel

private theorem pack_pair_reads {t : TState} {c : CvtInstr} {lo hi src : Nat}
    (hS : Assumptions.emuSites.contains t.pc = false)
    (hc : kernel.code[t.pc]? = some (unpackPair lo hi src))
    (hf : t.fault = none) {u : TState} (ht : Tau kernel Assumptions.all L g t u)
    (hn : lo ≠ hi) {v : Value} (hv : t.regs src = some v)
    (hV : (Kd.pr .fl).Has v)
    (hargs : c.srcs = [.reg hi, .reg lo]) :
    ∀ r ∈ c.srcs, ∀ a, r = .reg a →
      ∃ v : EReal, readERealOpnd u .f32 r = some (.ok v) := by
  obtain ⟨hu, ⟨-, x, hx⟩, ⟨-, y, hy⟩⟩ := hV
  obtain rfl : u = next (setReg (setReg t lo (splitValue 64 v).1) hi (splitValue 64 v).2) :=
    PTX.V5.Core.tau_det ht (Gen.unpackProbability_tau hS hc hf hv hu)
  rw [hargs]
  intro r hr a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · refine ⟨(y : EReal), (PTX.V5.Step.readERealOpnd_reg ?_).trans hy⟩
    simp [next, setReg]
  · refine ⟨(x : EReal), (PTX.V5.Step.readERealOpnd_reg ?_).trans hx⟩
    simp [next, setReg, hn]

private def singPackScan (pc : Nat) (i : Instr) : Bool :=
  !(1000 ≤ pc && pc ≤ 1007) ||
    match i.op with
    | .cvt c => c.srcs.all fun
        | .reg r => decide (508 ≤ r ∧ r < 524)
        | _ => false
    | _ => true

private theorem singPackScan_ok : scanCode singPackScan kernel.code 0 = true := by
  decide +kernel

private theorem pack_a {m : Mem0} {X : Execution} {t : TState}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (h5 : g % L.block < 128 → ∀ k mode sent b c recv ok,
      X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ → SK.ni.Has sent ∧ SK.ni.Has recv)
    (lane : g % L.block < 128) (hl : Iface.LaneState L X g t) (h1 : 952 ≤ t.pc) (h2 : t.pc ≤ 998)
    {c : CvtInstr} (hc : kernel.code[t.pc]? = some ⟨none, .cvt c⟩)
    (hpk : Iface.packOp (.cvt c) = true) :
    ∀ r ∈ c.srcs, ∀ a, r = .reg a → ∃ x : EReal, readERealOpnd t .f32 r = some (.ok x) := by
  have hin : inS packWin t.pc = true := by simp only [inS, packWin]; simp; omega
  obtain ⟨k, e, t0, hk, hr1, ⟨s, hes⟩, hev, hin0, hrt, -⟩ :=
    lane_set packWin_fwd packWin_enter packWin_zero hl hin
  have hspc := EventFrame.estep_source_pc hes
  have hpost := post_pc hes
  rcases packWin_events e.pc (by simpa [entryEvents] using hev) with h999 | ⟨e1, e2⟩
  · exfalso
    have h0 : t0.pc = 999 := by
      have : t0.pc = 999 ∨ t0.pc = 1000 := by omega
      rcases this with h | h
      · exact h
      · rw [h] at hin0; simp [inS, packWin] at hin0
    rcases Relation.ReflTransGen.cases_head hrt with rfl | ⟨c1, hc1, -⟩
    · omega
    · obtain ⟨ins, hci, -, hk⟩ := win_cases hc1
      rw [h0] at hci
      have := code_999
      rw [hci] at this
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at this
      rcases hk with ⟨hs, -⟩ | ⟨hl', -⟩
      · simp [this.1] at hs
      · rw [this.2] at hl'; cases hl'
  obtain ⟨ent, y, sp, hsite, hat, hes', typ, ni⟩ := lane_stop5 hp hX hf hS h5 lane
    hk hr1 (by omega) (by omega)
  have hr : inRound y.c.site = true := round_site _ (by omega) (by omega)
  have hE : ExpIn (xV ent L g y) := by
    have hm : (Kd.s .ni).Has (m0 y) := by
      have : m0 y = y.v.m := by
        simp only [m0]
        have : y.c.site ≠ .bar20 ∧ y.c.site ≠ .tmemSt := by
          constructor <;> intro h <;> rw [h] at hr <;> simp [inRound] at hr
        simp [this.1, this.2]
      rw [this]; exact ni.m
    exact xV_expIn hp typ hm ni.mx
  have hF := x_facts hat (estep_stop hes')
  rw [xF_round hr hE] at hF
  have hsp : ∀ r ∈ pkDom, sp.regs r = some (xE ent L g y r) := fun r hr' =>
    holds_mem hF (mem_factsFrom (by simpa using pkDom_xKeys r hr'))
  have ht0 : ∀ r ∈ pkDom, t0.regs r = some (xE ent L g y r) := fun r hr' => by
    obtain ⟨ins, hci, -, -⟩ := EventFrame.estep_event_source hes'
    have spc := EventFrame.estep_source_pc hes'
    have hkp := (packWin_keep e.pc (by simpa [entryEvents] using hev)).resolve_left (by omega)
    rw [spc, hci] at hkp
    have hnw : r ∉ EventFrame.eventWrites ins.op := by
      have := List.all_eq_true.mp hkp r hr'
      simpa using this
    rw [estep_keeps hes' ins hci r hnw]
    exact hsp r hr'
  have hinP : inS [(951, 998)] t.pc = true := by simp only [inS]; simp; omega
  rcases Relation.ReflTransGen.cases_tail hrt with rfl | ⟨u, hru, hut⟩
  · omega
  have hpu : inS [(951, 998)] u.pc = true := by
    cases h : inS [(951, 998)] u.pc
    · have := win_back pk1_enter hut hinP h
      omega
    · rfl
  have hu := (win_keep packWin_fwd hru hin0).2
  obtain ⟨ins, hi, hfu, hs⟩ := win_cases hut
  have hp : 951 ≤ u.pc ∧ u.pc ≤ 998 := by simpa [inS] using hpu
  have hs' := scanCode_get pairPackScan_ok hi
  rw [Nat.zero_add] at hs'
  simp only [pairPackScan, hp.1, hp.2, decide_true, Bool.and_self, Bool.not_true,
    Bool.false_or, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hs'
  obtain ⟨⟨hnext, hplain⟩, hread⟩ := hs'
  have htpc : t.pc = u.pc + 1 := by
    rcases hs with ⟨-, h, -⟩ | ⟨-, h, -⟩
    · exact h
    · simpa only [hnext, List.mem_singleton] using h
  rw [← htpc, hc] at hread
  simp only [hpk, Bool.not_true, Bool.false_or] at hread
  obtain ⟨lo, hi', src, rfl, hargs, hsrc, hn⟩ := pairedPack_spec hread
  have hm : src ∈ pkDom := by
    simp only [pkDom, List.mem_map, List.mem_range]
    exact ⟨src - 1994, by omega, by omega⟩
  have hv := (pkIn_of hE).pr src hsrc.1 hsrc.2
  exact pack_pair_reads hplain hi hfu hut hn ((hu src hm).trans (ht0 src hm)) hv hargs

private theorem site_999_PackLate (s : Site) (h : s.pc = 999) : s = .bar20 := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem pack_b {m : Mem0} {X : Execution} {t : TState}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (h5 : g % L.block < 128 → ∀ k mode sent b c recv ok,
      X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ → SK.ni.Has sent ∧ SK.ni.Has recv)
    (lane : g % L.block < 128) (hl : Iface.LaneState L X g t) (h1 : 1000 ≤ t.pc)
    (h2 : t.pc ≤ 1007) {c : CvtInstr} (hc : kernel.code[t.pc]? = some ⟨none, .cvt c⟩) :
    ∀ r ∈ c.srcs, ∀ a, r = .reg a → ∃ x : EReal, readERealOpnd t .f32 r = some (.ok x) := by
  have hin : inS pack2Win t.pc = true := by simp only [inS, pack2Win]; simp; omega
  obtain ⟨k, e, t0, hk, hr1, ⟨s, hes⟩, hev, hin0, hrt, -⟩ :=
    lane_set pack2_fwd pack2_enter pack2_zero hl hin
  have hspc := EventFrame.estep_source_pc hes
  have hpost := post_pc hes
  have h999 : e.pc = 999 := by
    rcases pack2_events e.pc (by simpa [entryEvents] using hev) with h | h | h
    · exact h
    all_goals
      exfalso
      have hq : inS [(1009, 1010)] t0.pc = true := by
        simp only [inS]; simp; simp only [pack2Win, inS] at hin0; simp at hin0; omega
      have := (win_keep pk2_late hrt hq).1
      simp only [inS] at this; simp at this; omega
  obtain ⟨ent, y, sp, hsite, hat, hes', typ, ni⟩ := lane_stop5 hp hX hf hS h5 lane
    hk hr1 (by omega) (by omega)
  have hy := site_999_PackLate _ (hsite.trans h999)
  have hE : ExpIn (xV ent L g y) := by
    have hm : (Kd.s .ni).Has (m0 y) := by
      have : m0 y = y.v.mp := by simp [m0, hy]
      rw [this]; exact ni.mp
    exact xV_expIn hp typ hm ni.mx
  have hF := x_facts hat (estep_stop hes')
  rw [xF_bar20 hy hE] at hF
  have hsp : ∀ r ∈ pkS, sp.regs r = some (vP1 (xE ent L g y) r) := fun r hr' =>
    holds_mem hF (mem_factsFrom (pkS_kB20 r hr'))
  have ht0 : ∀ r ∈ pkS, t0.regs r = some (vP1 (xE ent L g y) r) := fun r hr' => by
    obtain ⟨ins, hci, -, -⟩ := EventFrame.estep_event_source hes'
    have spc := EventFrame.estep_source_pc hes'
    have hkp := pack2_keep
    rw [← h999, spc] at hkp
    rw [hci] at hkp
    have hnw : r ∉ EventFrame.eventWrites ins.op := by
      have := List.all_eq_true.mp hkp r hr'
      simpa using this
    rw [estep_keeps hes' ins hci r hnw]
    exact hsp r hr'
  have hr := (win_keep pack2_fwd hrt hin0).2
  have hs := scanCode_get singPackScan_ok hc
  rw [Nat.zero_add] at hs
  simp only [singPackScan, h1, h2, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
    List.all_eq_true] at hs
  intro r hmem a rfl
  have ha : 508 ≤ a ∧ a < 524 := by simpa using hs (.reg a) hmem
  have hm : a ∈ pkS := by
    simp only [pkS, List.mem_map, List.mem_range]
    exact ⟨a - 508, by omega, by omega⟩
  obtain ⟨-, x, hx⟩ := (pkIn_p1 (pkIn_of hE)).sg a ha.1 ha.2
  refine ⟨x, (PTX.V5.Step.readERealOpnd_reg ?_).trans hx⟩
  exact (hr a hm).trans (ht0 a hm)

private theorem packPc_scan : scanCode (fun pc ins =>
    !(((decide (574 ≤ pc) && decide (pc < 2331)) || (decide (2560 ≤ pc) && decide (pc < 2853))) &&
      !Assumptions.emuSites.contains pc && Iface.packOp ins.op) ||
      decide ((952 ≤ pc ∧ pc ≤ 998) ∨ (1000 ≤ pc ∧ pc ≤ 1007))) kernel.code 0 = true := by
  decide +kernel

private theorem packPc_range (pc : Nat) (h : Iface.packPc pc = true) :
    (952 ≤ pc ∧ pc ≤ 998) ∨ (1000 ≤ pc ∧ pc ≤ 1007) := by
  cases hc : kernel.code[pc]? with
  | none => simp [Iface.packPc, hc] at h
  | some ins =>
    have := scanCode_get packPc_scan hc
    simp only [Iface.packPc, hc] at h
    rw [Nat.zero_add] at this
    simp only [h, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
    exact this

/-- **Both sources of a pack `cvt.rn.bf16x2.f32` of the probabilities read as extended reals.** -/
public theorem pack_late {m : Mem0} {X : Execution}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (h5 : g % L.block < 128 → ∀ k mode sent b c recv ok,
      X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ → SK.ni.Has sent ∧ SK.ni.Has recv)
    (lane : g % L.block < 128) {t : TState} (hl : Iface.LaneState L X g t)
    (hpc : Iface.packPc t.pc = true) :
    ∀ c, kernel.code[t.pc]? = some ⟨none, .cvt c⟩ → ∀ r ∈ c.srcs, ∀ a, r = .reg a →
      ∃ x : EReal, readERealOpnd t .f32 r = some (.ok x) := by
  intro c hc
  have hpk : Iface.packOp (.cvt c) = true := by
    have h := hpc
    simp only [Iface.packPc, hc, Bool.and_eq_true] at h
    exact h.2
  rcases packPc_range _ hpc with ⟨a1, a2⟩ | ⟨a1, a2⟩
  · exact pack_a hp hX hf hS h5 lane hl a1 a2 hc hpk
  · exact pack_b hp hX hf hS h5 lane hl a1 a2 hc

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.SentHalf -/

section

-- domain: valid-rows
/-! # The word a lane sends at pc 1838 is its half's maximum

For a row that loads, the word the lane sends at the shuffle of pc 1838 is exactly the maximum, over
the 64 columns of its half of the round's block, of the visible keys' scores plus biases. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.Proof Control Data Soft

variable {Q : Params} {L : Launch} {g : Nat}

/-- **The sent word is the half's maximum.** -/
public theorem sent_half {m : Mem0} {X : Execution} {k : Nat} {mode : ShflMode} {b c : Nat}
    {recv : Value} {ok : Bool} {sent : Value} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hB : Lib.BiasEv Q L g X) (hS : Lib.ScoreEv Q L g X)
    (hv : Lib.QRowValid Q L (g / L.block) (Lib.softRow (g % L.block)))
    (get : X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩) :
    V5.pollRound 1257 ((X.tr g).take k) - 1 < Q.numIters ((L.ctaidOf (g / L.block)).get .z)
      ((L.ctaidOf (g / L.block)).get .x) ∧
    Lib.Ev sent (Lib.halfMax Q ((L.ctaidOf (g / L.block)).get .z)
      ((L.ctaidOf (g / L.block)).get .x) (Lib.softRow (g % L.block) / 6) (Lib.laneHead L g)
      (V5.pollRound 1257 ((X.tr g).take k) - 1) (g % L.block / 16 % 2)) := by
  obtain ⟨w, ent, d, y, n, hsc, inv, hs, -, site, rfl⟩ := sent_state hp hX hf get
  have hg := V5.Frame.lt_of_get hX get
  have len := (List.getElem?_eq_some_iff.mp get).1.le
  have nub := Frame5.noUbBefore_of_get hX get
  obtain ⟨E, hP, lim, hq⟩ := ent_glue hp hX hg len hsc
  obtain ⟨hx, hy, hz⟩ := Lib.coordinate_bounds hp hg
  have vr := valid_row hq (hp.qLenLe _ hz) hv
  obtain ⟨led, inv', cur, sc⟩ := soft_win hp hX hB k len _
    hs nub w ent y n rfl inv.entry E
  obtain ⟨k', a, sh, hk', hg', hpr⟩ := sc.ev (by rw [site]; rfl)
  have hs64 : ∀ j < 64, y.v.s[j]? = some (.float .f32 (Lib.laneScore Q L g y.c.i j)) := by
    intro j hj
    have := hS k' a y.v.s sh hg' hv j hj
    rwa [hpr, Nat.add_sub_cancel] at this
  have hc64 := (cur vr).cur (by rw [site]; rfl)
  have hlt : y.c.i < ent.limit := inv'.loop (by rw [site]; decide) (by rw [site]; decide)
    (by rw [site]; decide) (fun j => by rw [site]; nofun)
  rw [lim] at hlt
  have hn := Lib.blk_lt hp.splitsPos hlt
  have hseq := hp.seqRange _ hz
  have rd : V5.pollRound 1257 ((X.tr g).take k) - 1 = y.c.i := by
    have := led
    simp only [Led, site, Site.afterS, Bool.toNat_true] at this
    omega
  rw [rd]
  refine ⟨hlt, ?_⟩
  have hn' : Q.splits * y.c.i + (L.ctaidOf (g / L.block)).get .x <
      Q.blocks ((L.ctaidOf (g / L.block)).get .z) := by
    have := Nat.mul_comm Q.splits y.c.i
    omega
  exact w1_half hp E hP inv'.thread hn' hseq hs64 hc64

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.SentRound -/

section

/-! # The round of a shuffle of pc 1838, from the shuffles before it

The shuffles a lane made before its shuffle of pc 1838 are the startup's, the preloads', the
rounds' before, and the first of its round, so the count fixes the round, and the lane 16 away has
the same count at the same round. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.Proof Control

variable {Q : Params} {L : Launch} {g : Nat}

/-- **The shuffles before a shuffle of pc 1838** count its round. -/
public theorem shfl5_count {m : Mem0} {X : Execution} {k : Nat} {mode : ShflMode} {b c : Nat}
    {recv : Value} {ok : Bool} {sent : Value} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (get : X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩) :
    ((X.tr g).take k).countP Execution.isShfl = 1 + Iface.preloadCount Q L (g / L.block) +
      Lib.shflBase (V5.pollRound 1257 ((X.tr g).take k) - 1) + 1 ∧
    0 < V5.pollRound 1257 ((X.tr g).take k) := by
  obtain ⟨w, ent, d, y, n, hsc, -, -, hyd, site, -⟩ := sent_state hp hX hf get
  have hg := V5.Frame.lt_of_get hX get
  have len := (List.getElem?_eq_some_iff.mp get).1.le
  have nu := Frame5.noUbBefore_of_get hX get
  have ref := (reached_table hf hg nu hsc).2
  change Softmax.Ref _ d (softCounts n) at ref
  have total := shfl_ordinal hp hX len hsc nu
  have score := congrArg Cnt.s ref.ledger
  change n (.poll 1257) = d.i + d.site.afterS.toNat at score
  have count (key : Cls) : n key = ((X.tr g).take k).countP (cls key) := fcount hsc key
  have ds : d.site = .shfl5 := hyd ▸ site
  rw [count] at score total
  have as : d.site.afterS.toNat = 1 := by rw [ds]; rfl
  have ir : shflInRound d.site d.i = 1 := by rw [ds]; rfl
  simp only [shflCount, ir] at total
  change V5.pollRound 1257 ((X.tr g).take k) = d.i + d.site.afterS.toNat at score
  refine ⟨total.trans ?_, by omega⟩
  rw [score, as, Nat.add_sub_cancel]
  omega

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.SentWord -/

section

/-! # The word a lane sends at pc 1838 is a number or `-inf`

The first window's result (register 1520) is a number or `-inf` when the value state is typed
(`w1_ni`); the state is typed along the trace given that the score loads return numbers
(`soft_vtyp`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.Proof Control Data Soft

variable {Q : Params} {L : Launch} {g : Nat}

/-- **The word of the shuffle at pc 1838 is a number or `-inf`**, when the score loads of the lane
return numbers. -/
public theorem sent_ni {m : Mem0} {X : Execution} {k : Nat} {mode : ShflMode} {b c : Nat}
    {recv : Value} {ok : Bool} {sent : Value} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (get : X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩) : SK.ni.Has sent := by
  obtain ⟨w, ent, d, y, n, -, -, hs, -, -, rfl⟩ := sent_state hp hX hf get
  have len := (List.getElem?_eq_some_iff.mp get).1.le
  have nub := Frame5.noUbBefore_of_get hX get
  have typ := soft_vtyp hp hX hf hS k len _ hs nub w ent y n rfl
  exact w1_ni _ (w1_in hp typ)

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.RecvHalf -/

section

-- domain: valid-rows
/-! # The word a lane receives at pc 1838 is the other half's maximum

The lane 16 away works on the other half of the same row and block, and its shuffle of pc 1838 has
the same ordinal, so it is in the same round (the shuffles before a round are a strictly increasing
function of the round). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.Proof

variable {Q : Params} {L : Launch} {g : Nat}

private theorem xor16 : ∀ a < 32, (a ^^^ 16) < 32 ∧ (a ^^^ 16) % 16 = a % 16 ∧
    (a ^^^ 16) / 16 = 1 - a / 16 := by decide

/-- **The received word is the other half's maximum**, when the lanes' loads are exact. -/
public theorem recv_half {m : Mem0} {X : Execution} {k : Nat} {b c : Nat} {recv : Value}
    {ok : Bool} {sent : Value} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hB : ∀ g, Lib.BiasEv Q L g X) (hS : ∀ g, Lib.ScoreEv Q L g X)
    (lane : g % L.block < 128)
    (hv : Lib.QRowValid Q L (g / L.block) (Lib.softRow (g % L.block)))
    (get : X.get (g, k) = some ⟨1838, .shfl .bfly sent b c recv ok⟩) :
    Lib.Ev recv (Lib.halfMax Q ((L.ctaidOf (g / L.block)).get .z)
      ((L.ctaidOf (g / L.block)).get .x) (Lib.softRow (g % L.block) / 6) (Lib.laneHead L g)
      (V5.pollRound 1257 ((X.tr g).take k) - 1) (1 - g % L.block / 16 % 2)) := by
  obtain ⟨rfl, rfl⟩ : b = 16 ∧ c = 31 := by
    obtain ⟨-, h1, h2⟩ := shfl5_shape hp hX get
    exact ⟨h1, h2⟩
  obtain ⟨j, b', c', r', o', got, low, cta, cnt⟩ :=
    late_partner hp hX hf get (Or.inl rfl) (by decide) lane
  set gp := g - g % 32 + (g % 32 ^^^ 16) with hgp
  have hb : L.block = 256 := hp.block
  obtain ⟨x1, x2, x3⟩ := xor16 (g % 32) (Nat.mod_lt _ (by decide))
  have row : Lib.softRow (gp % L.block) = Lib.softRow (g % L.block) := by
    unfold Lib.softRow; rw [hgp, hb]; omega
  have half : gp % L.block / 16 % 2 = 1 - g % L.block / 16 % 2 := by
    rw [hgp, hb]; omega
  have hvp : Lib.QRowValid Q L (gp / L.block) (Lib.softRow (gp % L.block)) := by
    rw [cta, row]; exact hv
  obtain ⟨-, h1⟩ := sent_half hp hX hf (hB gp) (hS gp) hvp got
  obtain ⟨c1, p1⟩ := shfl5_count hp hX hf get
  obtain ⟨c2, p2⟩ := shfl5_count hp hX hf got
  rw [cnt, cta, c1] at c2
  have eq : V5.pollRound 1257 ((X.tr gp).take j) = V5.pollRound 1257 ((X.tr g).take k) := by
    have e : Lib.shflBase (V5.pollRound 1257 ((X.tr g).take k) - 1) =
        Lib.shflBase (V5.pollRound 1257 ((X.tr gp).take j) - 1) := by omega
    rcases lt_trichotomy (V5.pollRound 1257 ((X.tr g).take k) - 1)
      (V5.pollRound 1257 ((X.tr gp).take j) - 1) with h | h | h
    · have := Lib.shflBase_lt h; omega
    · omega
    · have := Lib.shflBase_lt h; omega
  rw [eq, cta, row, half] at h1
  have hd : Lib.laneHead L gp = Lib.laneHead L g := by
    unfold Lib.laneHead; rw [cta, row]
  rw [hd] at h1
  exact h1

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.WordsEv -/

section

-- domain: valid-rows
/-! # The words of a lane's rounds are exact

The words a valid lane sends and receives at pc 1838 are the maxima of the two halves of the
round's block, so they read as numbers whose maximum is the block's maximum. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.Proof

variable {Q : Params} {L : Launch} {g : Nat}

/-- **The words of a shuffle of pc 1838 are exact**: their maximum is the block's. -/
public theorem words_ev {m : Mem0} {X : Execution} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hB : ∀ g, Lib.BiasEv Q L g X) (hS : ∀ g, Lib.ScoreEv Q L g X) (lane : g % L.block < 128)
    (hv : Lib.QRowValid Q L (g / L.block) (Lib.softRow (g % L.block))) :
    ∀ k mode sent b c recv ok, X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ →
      ∃ aE bE, Lib.Ev sent aE ∧ Lib.Ev recv bE ∧ max aE bE =
        Lib.SoftFold.blockMax (Lib.laneBlk Q L g (V5.pollRound 1257 ((X.tr g).take k) - 1)) := by
  intro k mode sent b c recv ok get
  obtain ⟨rfl, rfl, rfl⟩ := shfl5_shape hp hX get
  obtain ⟨lt, h1⟩ := sent_half hp hX hf (hB g) (hS g) hv get
  have h2 := recv_half hp hX hf hB hS lane hv get
  have hb := Lib.blockMax_halves (d := 0) (h := Lib.laneHead L g)
    (tok := Lib.softRow (g % L.block) / 6) (hp.splitsPos) hp.scalePos lt
  refine ⟨_, _, h1, h2, ?_⟩
  unfold Lib.laneBlk
  rw [hb]
  rcases Nat.mod_two_eq_zero_or_one (g % L.block / 16) with h | h
  · rw [h]
  · rw [h]; exact max_comm _ _

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.PwordEv -/

section

-- domain: valid-rows
/-! # The words of the probability store of a valid row are the exact probabilities

Word `p` of the store of pc 1009 is the pair of the probabilities of columns `2 p` and `2 p + 1`
of the lane's half of the round's block (`Lib.lanePw`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open RegisterFacts (holds_mem mem_factsFrom)
open PTX PTX.Proof Control Data Soft

variable {Q : Params} {L : Launch} {g : Nat}

private theorem site_1009_PwordEv (s : Site) (h : s.pc = 1009) : s = .tmemSt := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- **The probability store writes the exact probabilities.** -/
public theorem pword_ev {m : Mem0} {X : Execution} {k a : Nat} {vals : List Value}
    {sh : TcShape} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hB : ∀ g, Lib.BiasEv Q L g X) (hS : ∀ g, Lib.ScoreEv Q L g X)
    (lane : g % L.block < 128) (hv : Lib.QRowValid Q L (g / L.block) (Lib.softRow (g % L.block)))
    (get : X.get (g, k) = some ⟨1009, .tc (.st a vals sh)⟩) :
    vals.length = 32 ∧ V5.pollRound 1257 ((X.tr g).take k) - 1 <
      Q.numIters ((L.ctaidOf (g / L.block)).get .z) ((L.ctaidOf (g / L.block)).get .x) ∧
    ∀ p < 32, vals[p]? = some (.pair
      (.float .bf16 (Lib.lanePw Q L g (V5.pollRound 1257 ((X.tr g).take k) - 1) (2 * p)))
      (.float .bf16 (Lib.lanePw Q L g (V5.pollRound 1257 ((X.tr g).take k) - 1) (2 * p + 1)))) := by
  have clean : ∀ f, (Event.mk 1009 (.tc (.st a vals sh))).kind ≠ .ub f := fun _ => nofun
  obtain ⟨w, ent, y, n, t', ins', o, hsc, inv, hsV, atpc, ht, hc, fire, hst⟩ :=
    soft_fired5 hp hX get clean (by show 574 < 1009; omega) (by show 1009 < 2331; omega)
  change kernel.code[1009]? = some ins' at hc
  have hg := V5.Frame.lt_of_get hX get
  have len := (List.getElem?_eq_some_iff.mp get).1.le
  have nub := Frame5.noUbBefore_of_get hX get
  obtain ⟨E, hP, lim, hq⟩ := ent_glue hp hX hg len hsc
  obtain ⟨hx, hy', hz⟩ := Lib.coordinate_bounds hp hg
  have vr := valid_row hq (hp.qLenLe _ hz) hv
  have site : y.c.site = .tmemSt := site_1009_PwordEv _ atpc
  obtain ⟨led, inv', cur, sc⟩ := soft_win hp hX (hB g) k len _ hsV nub w ent y n rfl inv.entry E
  have M := soft_mex hp hX (words_ev hp hX hf hB hS lane hv) k len _ hsV nub w ent y n rfl inv.entry
  obtain ⟨k', a', sh', hk', hg', hpr⟩ := sc.ev (by rw [site]; rfl)
  have hs64 : ∀ j < 64, y.v.s[j]? = some (.float .f32 (Lib.laneScore Q L g y.c.i j)) := by
    intro j hj
    have := hS g k' a' y.v.s sh' hg' hv j hj
    rwa [hpr, Nat.add_sub_cancel] at this
  have hc64 := (cur vr).cur (by rw [site]; rfl)
  have hlt : y.c.i < ent.limit := inv'.loop (by rw [site]; decide) (by rw [site]; decide)
    (by rw [site]; decide) (fun j => by rw [site]; nofun)
  rw [lim] at hlt
  have hn := Lib.blk_lt hp.splitsPos hlt
  have hn' : Q.splits * y.c.i + (L.ctaidOf (g / L.block)).get .x <
      Q.blocks ((L.ctaidOf (g / L.block)).get .z) := by
    have := Nat.mul_comm Q.splits y.c.i
    omega
  have rd : V5.pollRound 1257 ((X.tr g).take k) - 1 = y.c.i := by
    have := led
    simp only [Led, site, Site.afterS, Bool.toNat_true] at this
    omega
  obtain ⟨hE, hw⟩ := pw_words hp site E hP inv'.thread hn' (hp.seqRange _ hz) hs64 hc64 M
  obtain rfl := Option.some.inj (hc.symm.trans (code_at% 1009))
  have hF := x_facts ht hst
  rw [xF_tmemSt site hE] at hF
  obtain ⟨hl0, hvals⟩ := TcOperands.fires_tcSt_valsAny (sh := .s16x32bx2 32)
    (fun s h => nomatch h) fire rfl
  refine ⟨hl0, by rw [rd]; exact hlt, fun p hp32 => ?_⟩
  have hk : 1677 + p ∈ kTm := (by decide +kernel : ∀ p < 32, 1677 + p ∈ kTm) p hp32
  have hreg := holds_mem hF (mem_factsFrom (val := vP2 (vP1 (xE ent L g y))) hk)
  have hv' := hvals p (by rw [hl0]; exact hp32) (1677 + p) (by interval_cases p <;> rfl)
  rw [hreg, hw p hp32] at hv'
  rw [rd, List.getElem?_eq_getElem (by rw [hl0]; exact hp32)]
  exact hv'.symm

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.RescaleEv -/

section

-- domain: valid-rows
/-! # The rescale store of a valid row writes its factor times the loaded words

The words of the store of pc 2328 are the rescale factor of the round (`stepAlpha` of the fold's
state and block) times the words of the accumulator load of the round. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open Ref.Vals (okVal)
open PTX.V5.Step (erealValue_coe mulEReal_coe)
open PTX.V5.Core (b32)
open PTX PTX.Proof Control Data Soft

variable {Q : Params} {L : Launch} {g : Nat}

private theorem site_2328_RescaleEv (s : Site) (h : s.pc = 2328) : s = .stO := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- **The rescale store writes the fold's factor times the words of the load.** -/
public theorem rescale_ev {m : Mem0} {X : Execution} {k a : Nat} {vals : List Value}
    {sh : TcShape} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hB : ∀ g, Lib.BiasEv Q L g X) (hS : ∀ g, Lib.ScoreEv Q L g X)
    (lane : g % L.block < 128) (hv : Lib.QRowValid Q L (g / L.block) (Lib.softRow (g % L.block)))
    (hov : ∀ j a' ov sh', X.get (g, j) = some ⟨2260, .tc (.ld a' ov sh')⟩ →
      ∀ x ∈ ov, ∃ r : ℝ, x = .float .f32 r)
    (get : X.get (g, k) = some ⟨2328, .tc (.st a vals sh)⟩) {kl a' ov sh'}
    (hl : X.get (g, kl) = some ⟨2260, .tc (.ld a' ov sh')⟩)
    (hr : V5.pollRound 1257 ((X.tr g).take kl) = V5.pollRound 1257 ((X.tr g).take k)) {jj : Nat}
    (hj : jj < vals.length) :
    ∃ x : ℝ, ov[jj]? = some (.float .f32 x) ∧ vals[jj]? = some (.float .f32
      (Lib.SoftRow.stepAlpha (Q.scale * log2eF32)
        (Lib.laneBlk Q L g (V5.pollRound 1257 ((X.tr g).take k) - 1))
        (Lib.laneSt Q L g (V5.pollRound 1257 ((X.tr g).take k) - 1)) * x)) := by
  have clean : ∀ f, (Event.mk 2328 (.tc (.st a vals sh))).kind ≠ .ub f := fun _ => nofun
  obtain ⟨w, ent, d, n, hsc, inv, atpc⟩ := at_site_inv hp hX get
    clean (by show 574 < 2328; omega) (by show 2328 < 2331; omega)
  obtain ⟨y, hy, hs⟩ := lateSoft_of_control hsc
  have hg := V5.Frame.lt_of_get hX get
  have len := (List.getElem?_eq_some_iff.mp get).1.le
  have nub := Frame5.noUbBefore_of_get hX get
  have site : y.c.site = .stO := by
    refine site_2328_RescaleEv _ ?_
    have := atpc
    rw [← hy] at this
    exact this.symm
  obtain ⟨E, -, -, -⟩ := ent_glue hp hX hg len hsc
  obtain ⟨led, -, -, -⟩ := soft_win hp hX (hB g) k len _ hs nub w ent y n rfl inv.entry E
  have M := soft_mex hp hX (words_ev hp hX hf hB hS lane hv) k len _ hs nub w ent y n rfl inv.entry
  have O := soft_ov hp hX k len _ hs nub w ent y n rfl inv.entry
  obtain ⟨k', a2, sh2, hk', hg2, hpr⟩ := O.ev (by rw [site]; rfl)
  have led' : V5.pollRound 1257 ((X.tr g).take k) = y.c.i + 1 := by
    have := led
    simpa only [Led, site, Site.afterS, Bool.toNat_true] using this
  have hpr' : V5.pollRound 1257 ((X.tr g).take k') = y.c.i + 1 := hpr
  have kk : kl = k' := by
    have h1 : V5.pollRound 1257 ((X.tr g).take k') = V5.pollRound 1257 ((X.tr g).take kl) := by
      omega
    rcases lt_trichotomy kl k' with h | h | h
    · have := ld_rounds hp hX hg2 kl h _ hl
      try dsimp only at this
      omega
    · exact h
    · have := ld_rounds hp hX hl k' h _ hg2
      omega
  subst kk
  have hev := Option.some.inj (hl.symm.trans hg2)
  simp only [Event.mk.injEq, Kind.tc.injEq, TcKind.ld.injEq] at hev
  obtain ⟨-, -, hovy, -⟩ := hev
  subst hovy
  obtain ⟨t', ins', o, ht, hc, fire⟩ := softVal_fired_at hp hX get hs clean
  obtain ⟨hl64, hwords⟩ := rs_site_words ht hc fire site
  have hlen := O.len (by rw [site]; rfl)
  have jlt : jj < 64 := by omega
  have jm : jj < y.v.ov.length := by omega
  obtain ⟨r, hr'⟩ := hov kl a' y.v.ov sh' hl _ (List.getElem_mem jm)
  have e1 : y.v.ov.getD jj (b32 0) = .float .f32 r := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem jm]
    exact hr'
  have hpos : 0 < Q.scale * log2eF32 := mul_pos hp.scalePos (by unfold log2eF32; norm_num)
  have a0 : updS y.c.site = false := by rw [site]; rfl
  have a1 : afterW y.c.site = true := by rw [site]; rfl
  have jm0 := M.m
  simp only [a0, Bool.toNat_false, Nat.add_zero] at jm0
  obtain ⟨-, -, hal⟩ := alpha_exact (scaleW_ev hp) hpos jm0 (M.mx a1)
  refine ⟨r, by rw [List.getElem?_eq_getElem jm, hr'], ?_⟩
  rw [hwords jj jlt, e1]
  have hrd : Rd (alphaWord (scaleW L) y.v.m y.v.mx) _ := hal
  rw [Lib.mulE_reads (vb := .float .f32 r) hrd (V5.Core.readEReal_float r)
    (mulEReal_coe _ r), erealValue_coe]
  simp only [okVal, led', Nat.add_sub_cancel]
  rfl

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.StageAlpha -/

section

-- domain: valid-rows
/-! # The first stage of the minimum butterfly sends the rescale factor

The word the shuffle of pc 2242 sends is the rescale factor of its round (register 507): it reads
as the fold's factor `stepAlpha` of the round `R` the shuffle's poll count names, and the lane has
made `1 + preload + shflBase R + 3` shuffles before it. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.Proof Control Data Soft

variable {Q : Params} {L : Launch} {g : Nat}

private theorem site_2242 (s : Site) (h : s.pc = 2242) : s = .shfl7 := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- **The first stage sends the fold's factor.** -/
public theorem stage0_ev {m : Mem0} {X : Execution} {j : Nat} {a r : Value} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hB : ∀ g, Lib.BiasEv Q L g X) (hS : ∀ g, Lib.ScoreEv Q L g X) (lane : g % L.block < 128)
    (st : Stage X 0 g j a r) :
    ∃ R, V5.pollRound 1257 ((X.tr g).take j) = R + 1 ∧
      ((X.tr g).take j).countP Execution.isShfl =
        1 + Iface.preloadCount Q L (g / L.block) + Lib.shflBase R + 3 ∧
      (Lib.QRowValid Q L (g / L.block) (Lib.softRow (g % L.block)) →
        Lib.Rd a ((Lib.SoftRow.stepAlpha (Q.scale * log2eF32) (Lib.laneBlk Q L g R)
          (Lib.laneSt Q L g R) : ℝ) : EReal)) := by
  obtain ⟨ok, get⟩ := st
  have get' : X.get (g, j) = some ⟨2242, .shfl .bfly a 8 31 r ok⟩ := get
  have clean : ∀ f, (Event.mk 2242 (.shfl .bfly a 8 31 r ok)).kind ≠ .ub f := fun _ => nofun
  obtain ⟨w, ent, d, n, hsc, inv, atpc⟩ := at_site_inv hp hX
    get' clean (by show 574 < 2242; omega) (by show 2242 < 2331; omega)
  obtain ⟨y, hy, hs⟩ := lateSoft_of_control hsc
  have hg := V5.Frame.lt_of_get hX get'
  have len := (List.getElem?_eq_some_iff.mp get').1.le
  have nub := Frame5.noUbBefore_of_get hX get'
  have site : y.c.site = .shfl7 := by
    refine site_2242 _ ?_
    have := atpc
    rw [← hy] at this
    exact this.symm
  obtain ⟨E, -, -, -⟩ := ent_glue hp hX hg len hsc
  obtain ⟨led, -, -, -⟩ := soft_win hp hX (hB g) j len _ hs nub w ent y n rfl inv.entry E
  have led' : V5.pollRound 1257 ((X.tr g).take j) = y.c.i + 1 := by
    simpa only [Led, site, Site.afterS, Bool.toNat_true] using led
  have ord := shfl_ordinal hp hX len hsc nub
  have shf : n Cls.shfl = ((X.tr g).take j).countP Execution.isShfl := fcount hsc _
  have inr : shflInRound d.site d.i = 3 := by rw [← hy, site]; rfl
  simp only [shflCount, inr] at ord
  have hc7 : y.c.i = d.i := by rw [← hy]
  refine ⟨y.c.i, led', by rw [← shf, ord, ← hc7]; omega, fun hv => ?_⟩
  have M := soft_mex hp hX (words_ev hp hX hf hB hS lane hv) j len _ hs nub w ent y n rfl inv.entry
  obtain ⟨t', ins', o, ht, hc', fire'⟩ := softVal_fired_at hp hX get' hs clean
  have h7 : y.c.site.pc = 2242 := by rw [site]; rfl
  rw [h7] at hc' fire'
  obtain rfl := Option.some.inj (hc'.symm.trans Cert.Shard4.code_shfl_7)
  obtain ⟨same, -, -, -⟩ := Lib.shfl_operand (n := 8) (m := (8 : Nat)) (bv := 8) rfl rfl fire' rfl
  have round : inRound y.c.site = true := by rw [site]; rfl
  have reg : t'.regs 507 = some (alphaWord (scaleW L) y.v.m y.v.mx) := by
    refine softVal_dataAt ht (507, _) ?_
    change (507, alphaWord (scaleW L) y.v.m y.v.mx) ∈ Ref.SoftmaxVals.dFS L y.c.site y.v
    rw [← dFS_native]
    exact round_sub round y.v _ (by simp [alphaFacts, alphaWord])
  have eq : a = alphaWord (scaleW L) y.v.m y.v.mx := Option.some.inj (same.symm.trans reg)
  have hpos : 0 < Q.scale * log2eF32 := mul_pos hp.scalePos (by unfold log2eF32; norm_num)
  have a0 : updS y.c.site = false := by rw [site]; rfl
  have a1 : afterW y.c.site = true := by rw [site]; rfl
  have jm0 := M.m
  simp only [a0, Bool.toNat_false, Nat.add_zero] at jm0
  obtain ⟨-, -, hal⟩ := alpha_exact (scaleW_ev hp) hpos jm0 (M.mx a1)
  rw [eq]
  exact hal

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.SumEv -/

section

-- domain: valid-rows
/-! # The words of the shuffle of pc 2234 are the halves' sums

The word a lane sends at pc 2234 is register 1529 of its value state, the sum of the exact
probabilities of its half of the round's block; the lane 16 away sends the other half's, in the
same round. Together they add up to the block's sum (`Lib.laneSum`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX.V5.Step (erealValue_coe)
open RegisterFacts (holds_mem mem_factsFrom)
open PTX PTX.Proof Control Data Soft

variable {Q : Params} {L : Launch} {g : Nat}

private theorem site_2234' (s : Site) (h : s.pc = 2234) : s = .shfl6 := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- **The word sent at pc 2234 is the half's sum**, and the shuffles before it count its round. -/
public theorem sent_sumv {m : Mem0} {X : Execution} {k : Nat} {mode : ShflMode} {b c : Nat}
    {recv : Value} {ok : Bool} {sent : Value} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hB : ∀ g, Lib.BiasEv Q L g X) (hS : ∀ g, Lib.ScoreEv Q L g X) (lane : g % L.block < 128)
    (hv : Lib.QRowValid Q L (g / L.block) (Lib.softRow (g % L.block)))
    (get : X.get (g, k) = some ⟨2234, .shfl mode sent b c recv ok⟩) :
    (mode = .bfly ∧ b = 16 ∧ c = 31) ∧
    ((X.tr g).take k).countP Execution.isShfl = 1 + Iface.preloadCount Q L (g / L.block) +
      Lib.shflBase (V5.pollRound 1257 ((X.tr g).take k) - 1) + 2 ∧
    0 < V5.pollRound 1257 ((X.tr g).take k) ∧
    V5.pollRound 1257 ((X.tr g).take k) - 1 < Q.numIters ((L.ctaidOf (g / L.block)).get .z)
      ((L.ctaidOf (g / L.block)).get .x) ∧
    Lib.Ev sent ((∑ c ∈ Finset.range 64, Lib.lanePw Q L g
      (V5.pollRound 1257 ((X.tr g).take k) - 1) c : ℝ) : EReal) := by
  have clean : ∀ f, (Event.mk 2234 (.shfl mode sent b c recv ok)).kind ≠ .ub f := fun _ => nofun
  obtain ⟨w, ent, y, n, t', ins', o, hsc, inv, hsV, atpc, ht, hc, fire, hst⟩ :=
    soft_fired5 hp hX get clean (by show 574 < 2234; omega) (by show 2234 < 2331; omega)
  change kernel.code[2234]? = some ins' at hc
  have hg := V5.Frame.lt_of_get hX get
  have len := (List.getElem?_eq_some_iff.mp get).1.le
  have nub := Frame5.noUbBefore_of_get hX get
  have site : y.c.site = .shfl6 := site_2234' _ atpc
  obtain ⟨E, hP, lim, hq⟩ := ent_glue hp hX hg len hsc
  obtain ⟨hx, hy', hz⟩ := Lib.coordinate_bounds hp hg
  have vrow := valid_row hq (hp.qLenLe _ hz) hv
  obtain ⟨ledg, inv', cur, sc⟩ := soft_win hp hX (hB g) k len _ hsV nub w ent y n rfl inv.entry E
  have M := soft_mex hp hX (words_ev hp hX hf hB hS lane hv) k len _ hsV nub w ent y n rfl
    inv.entry
  obtain ⟨k', a', sh', hk', hg', hpr⟩ := sc.ev (by rw [site]; rfl)
  have hsx : ∀ j < 64, y.v.s[j]? = some (.float .f32 (Lib.laneScore Q L g y.c.i j)) := by
    intro j hj
    have := hS g k' a' y.v.s sh' hg' hv j hj
    rwa [hpr, Nat.add_sub_cancel] at this
  have hcx := (cur vrow).cur (by rw [site]; rfl)
  have hlim : y.c.i < ent.limit := inv'.loop (by rw [site]; decide) (by rw [site]; decide)
    (by rw [site]; decide) (fun j => by rw [site]; nofun)
  rw [lim] at hlim
  have hn := Lib.blk_lt hp.splitsPos hlim
  have hnb : Q.splits * y.c.i + (L.ctaidOf (g / L.block)).get .x <
      Q.blocks ((L.ctaidOf (g / L.block)).get .z) := by
    have := Nat.mul_comm Q.splits y.c.i
    omega
  have rd : V5.pollRound 1257 ((X.tr g).take k) - 1 = y.c.i := by
    have := ledg
    simp only [Led, site, Site.afterS, Bool.toNat_true] at this
    omega
  have hpos : 0 < Q.scale * log2eF32 := mul_pos hp.scalePos (by unfold log2eF32; norm_num)
  have hmp : Ev (m0 y) (Lib.laneSt Q L g y.c.i).m := by
    have := M.m
    simpa [m0, site, updS] using this
  obtain ⟨hE, X1⟩ := exp_in_x hp E hP inv'.thread hnb (hp.seqRange _ hz) hsx hcx hmp
    (M.mx (by rw [site]; rfl))
  obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2234))
  obtain ⟨same, hmd, hbb, hcc⟩ := Lib.shfl_operand (n := 16) (m := (16 : Nat)) (bv := 16) rfl rfl
    fire rfl
  have hF := x_facts ht hst
  rw [xF_round (by rw [site]; rfl) hE] at hF
  have k1 : 1529 ∈ xKeys := by decide +kernel
  have hreg := holds_mem hF (mem_factsFrom (val := xE ent L g y) k1)
  have hshapent : sent = .float .f32 (∑ c ∈ Finset.range 64, Lib.lanePw Q L g y.c.i c) := by
    rw [Option.some.inj (same.symm.trans hreg)]
    exact row_sum_word hpos X1
  have total := shfl_ordinal hp hX len hsc nub
  have ref := (reached_table hf hg nub hsc).2
  change Softmax.Ref _ y.c (softCounts n) at ref
  have score := congrArg Cnt.s ref.ledger
  change n (.poll 1257) = y.c.i + y.c.site.afterS.toNat at score
  have cnt (key : Cls) : n key = ((X.tr g).take k).countP (cls key) := fcount hsc key
  rw [cnt] at score total
  have as : y.c.site.afterS.toNat = 1 := by rw [site]; rfl
  have ir : shflInRound y.c.site y.c.i = 2 := by rw [site]; rfl
  simp only [shflCount, ir] at total
  change V5.pollRound 1257 ((X.tr g).take k) = y.c.i + y.c.site.afterS.toNat at score
  have hi : y.c.i = y.c.i := rfl
  refine ⟨⟨hmd, hbb, hcc⟩, ?_, by omega, by omega, ?_⟩
  · refine total.trans ?_
    rw [rd, ← hi]
    omega
  rw [rd, hshapent]
  exact ⟨erealValue_coe _ |>.symm, EReal.coe_ne_top _⟩

private theorem xor16' : ∀ a < 32, (a ^^^ 16) < 32 ∧ (a ^^^ 16) % 16 = a % 16 ∧
    (a ^^^ 16) / 16 = 1 - a / 16 := by decide

/-- **The words of a shuffle of pc 2234 are the halves' sums**: the lane's and its partner's add up
to the sum of the round's block. -/
public theorem sum_ev {m : Mem0} {X : Execution} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hB : ∀ g, Lib.BiasEv Q L g X) (hS : ∀ g, Lib.ScoreEv Q L g X) (lane : g % L.block < 128)
    (hv : Lib.QRowValid Q L (g / L.block) (Lib.softRow (g % L.block))) :
    ∀ k mode sent b c recv ok, X.get (g, k) = some ⟨2234, .shfl mode sent b c recv ok⟩ →
      ∃ u v : ℝ, Lib.Ev sent u ∧ Lib.Ev recv v ∧ u + v =
        Lib.laneSum Q L g (V5.pollRound 1257 ((X.tr g).take k) - 1) := by
  intro k mode sent b c recv ok get
  obtain ⟨⟨rfl, rfl, rfl⟩, c1, p1, hlim, h1⟩ := sent_sumv hp hX hf hB hS lane hv get
  obtain ⟨j, b', c', r', o', got, low, cta, cnt⟩ :=
    late_partner hp hX hf get (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
      (by decide) lane
  set gp := g - g % 32 + (g % 32 ^^^ 16) with hgp
  have hb : L.block = 256 := hp.block
  obtain ⟨x1, x2, x3⟩ := xor16' (g % 32) (Nat.mod_lt _ (by decide))
  have row : Lib.softRow (gp % L.block) = Lib.softRow (g % L.block) := by
    unfold Lib.softRow; rw [hgp, hb]; omega
  have half : gp % L.block / 16 % 2 = 1 - g % L.block / 16 % 2 := by
    rw [hgp, hb]; omega
  have hvp : Lib.QRowValid Q L (gp / L.block) (Lib.softRow (gp % L.block)) := by
    rw [cta, row]; exact hv
  obtain ⟨-, c2, p2, -, h2⟩ := sent_sumv hp hX hf hB hS low hvp got
  rw [cnt, cta, c1] at c2
  have eq : V5.pollRound 1257 ((X.tr gp).take j) = V5.pollRound 1257 ((X.tr g).take k) := by
    have e : Lib.shflBase (V5.pollRound 1257 ((X.tr g).take k) - 1) =
        Lib.shflBase (V5.pollRound 1257 ((X.tr gp).take j) - 1) := by omega
    rcases lt_trichotomy (V5.pollRound 1257 ((X.tr g).take k) - 1)
      (V5.pollRound 1257 ((X.tr gp).take j) - 1) with h | h | h
    · have := Lib.shflBase_lt h; omega
    · omega
    · have := Lib.shflBase_lt h; omega
  rw [eq] at h2
  refine ⟨_, _, h1, h2, ?_⟩
  exact Lib.laneSum_halves Q L _ hp.splitsPos hp.scalePos hlim cta row half

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.EpiEntry -/

section

-- domain: valid-rows
public section

/-! # The sum, the maximum and the scale at the epilogue's first local code

The last softmax event before a state at pc 2562 is the barrier of pc 1012 or the arrival of
pc 1013 of the last round. The registers 1915, 1914 and 498 stay to pc 2562 as the value machine
has them there: the row's `kState` sum, its finite maximum when the sum is positive, and the
scale. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX.V5.Step (erealValue_coe)
open PTX.V5.Core (b32)
open PTX PTX.Proof Control Data Soft

variable {Q : Params} {L : Launch} {g : Nat}

private theorem next_epi {ent : Entry} {L : Launch} {g : Nat} {d d' : Control.D} {ev : Event}
    (hn : Control.next ent L g d ev = some (some d')) (he : d'.site = .epilogue) :
    (d.i = ent.limit ∧ (d.site = .bar0 ∨ d.site = .pre 63)) ∨
      (d.i + 1 = ent.limit ∧ (d.site = .bar21 ∨ d.site = .arrive)) := by
  obtain ⟨site, i, held⟩ := d
  cases site <;> simp only [Control.next] at hn
  all_goals (try simp only [Control.loopSite, Control.advance] at hn)
  all_goals (try split at hn)
  all_goals (try split at hn)
  all_goals (try (simp only [Option.some.injEq] at hn; rw [← hn] at he))
  all_goals (try split_ifs at he)
  all_goals (simp_all; try (apply Fin.ext; simp; omega))

/-- The last event before the epilogue's wait is, in a launch with no block, the barrier or a
preload at the loop's end; with blocks, the barrier or arrival of the last round. -/
private theorem last_site_gen {m : Mem0} {X : Execution} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) {k : Nat} {e ev : Event}
    (he : X.get (g, k) = some e) (hnx : X.get (g, k + 1) = some ev) (hev : ev.pc = 2565)
    (hu : ∀ f, ev.kind ≠ .ub f) (hue : ∀ f, e.kind ≠ .ub f) (lo : 574 < e.pc) (hi : e.pc < 2331)
    : ∃ w ent d n, V5.Frame.stateAt (thread Q L) X g k = some (some (softState w ent d n)) ∧
      ((d.i = ent.limit ∧ (d.site = .bar0 ∨ d.site = .pre 63)) ∨
        (d.i + 1 = ent.limit ∧ (d.site = .bar21 ∨ d.site = .arrive))) ∧
      Control.Inv ent (g % L.block) d ∧ e.pc = d.site.pc ∧
      ent.limit = Q.numIters ((L.ctaidOf (g / L.block)).get .z)
        ((L.ctaidOf (g / L.block)).get .x) ∧
      ∃ d', Control.next ent L g d e = some (some d') ∧ d'.site = .epilogue := by
  obtain ⟨w, ent, d, n, hsc, inv, atpc⟩ :=
    at_site_inv hp hX he hue lo hi
  have hg := V5.Frame.lt_of_get hX he
  have len := (List.getElem?_eq_some_iff.mp he).1.le
  obtain ⟨-, -, lim, -⟩ := ent_glue hp hX hg len hsc
  obtain ⟨σ, hs, -⟩ := event_table hf hX hp hnx hu
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX hnx hs hu
  have step := V5.Frame.stateAt_succ (C := thread Q L) (X := X) (show (X.tr g)[k]? = some e from he)
  rw [hsc] at step
  simp only [softState, thread, V5.SiteMachine.toMachine, Option.bind_some] at step
  rcases hd : Control.next ent L g d e with _ | _ | d'
  · rw [hd] at step
    simp only [Option.map_none] at step
    rw [step] at hs
    cases hs
  · rw [hd] at step
    simp only [Option.map_some, Option.map_none] at step
    rw [step] at hs
    cases hs
  · have hx : d'.site = .epilogue := by
      by_contra hxd
      have en : (softEx ent L g).enter
          (fun _ : Unit => Ref.Epilogue.machine (epiEntry5 ent (g % L.block)) L g) epiExit5 d' =
          .inl d' := V5.SiteMachine.enter_none (by simp [epiExit5, hxd])
      rw [hd] at step
      simp only [Option.map_some, en] at step
      rw [step] at hs
      obtain rfl := Option.some.inj (Option.some.inj hs)
      change ev.pc = d'.site.pc at pc
      rcases d'.site.pc_range with h | h
      · omega
      · exact hxd h
    exact ⟨w, ent, d, n, hsc, next_epi hd hx, inv, atpc, by rw [← lim], d', hd, hx⟩

private theorem last_site {m : Mem0} {X : Execution} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) {k : Nat} {e ev : Event}
    (he : X.get (g, k) = some e) (hnx : X.get (g, k + 1) = some ev) (hev : ev.pc = 2565)
    (hu : ∀ f, ev.kind ≠ .ub f) (hue : ∀ f, e.kind ≠ .ub f) (lo : 574 < e.pc) (hi : e.pc < 2331)
    (hn : 0 < Q.numIters ((L.ctaidOf (g / L.block)).get .z) ((L.ctaidOf (g / L.block)).get .x)) :
    ∃ w ent d n, V5.Frame.stateAt (thread Q L) X g k = some (some (softState w ent d n)) ∧
      (d.site = .bar21 ∨ d.site = .arrive) ∧ d.i + 1 = ent.limit ∧
      Control.Inv ent (g % L.block) d ∧ e.pc = d.site.pc := by
  obtain ⟨w, ent, d, n, hsc, hs, inv, atpc, lim, -⟩ :=
    last_site_gen hp hX hf he hnx hev hu hue lo hi
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exfalso
    have : d.i = 0 := by
      rcases h2 with h | h
      · exact inv.init (Or.inr h)
      · exact (inv.pre 63 h).1
    omega
  · exact ⟨w, ent, d, n, hsc, h2, h1, inv, atpc⟩

private theorem at_pre {C : (g : Nat) → V5.SiteMachine .deferred kernel Assumptions.all L g}
    {X : Execution} {k : Nat} {u s t0 : TState} {e : Event} {sd : (C g).D}
    (hC : (C g).Sound)
    (hr : Run kernel Assumptions.all L g {} ((X.tr g).take k) (some u))
    (hus : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u s)
    (hes : EStep kernel Assumptions.all L g s e (some t0))
    (hs : V5.Frame.stateAt C X g k = some (some sd)) (hu : ∀ f, e.kind ≠ .ub f) :
    (C g).AtD sd s := by
  obtain ⟨s', hstep, hgood⟩ := V5.SiteMachine.end_good hC hr hs
  rcases hgood with ⟨hat, hinv⟩ | ⟨f, hf⟩
  · obtain ⟨_, _, hout⟩ := V5.SiteMachine.site_out hC hat hinv
    obtain rfl := V5.Core.stop_unique hus hstep (V5.Core.stops_of_estep hes) ⟨_, hout⟩
    exact hat
  · obtain rfl := V5.Core.stop_unique hus hstep (V5.Core.stops_of_estep hes) ⟨_, hf⟩
    obtain ⟨_, ho, hfire⟩ := hes
    obtain rfl := Out.ev.inj (ho.symm.trans hf)
    exact absurd (congrArg Event.kind hfire.1) (hu f)

/-- **The registers at pc 2562**: after the rounds of a row the sum (register 1915) is the row's
`kState` sum for every output dimension, the maximum (1914) its finite maximum when the sum is
positive, and register 498 holds the scale. A state of the lane at pc 2562 whose next event is
at pc 2565. -/
public theorem epi_sum_entry {m : Mem0} {X : Execution} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hB : ∀ g, Lib.BiasEv Q L g X) (hS : ∀ g, Lib.ScoreEv Q L g X) (lane : g % L.block < 128)
    (hv : Lib.QRowValid Q L (g / L.block) (Lib.softRow (g % L.block)))
    (hn : 0 < Q.numIters ((L.ctaidOf (g / L.block)).get .z) ((L.ctaidOf (g / L.block)).get .x))
    {k : Nat} {t0 t : TState} {ev : Event}
    (hr : Run kernel Assumptions.all L g {} ((X.tr g).take k) (some t0))
    (ht : Lib.TauPath L g t0 t) (hpc : t.pc = 2562) (nxt : X.get (g, k) = some ev)
    (hev : ev.pc = 2565) (hu : ∀ f, ev.kind ≠ .ub f) :
    ∃ l : ℝ, t.regs 1915 = some (.float .f32 l) ∧ 0 ≤ l ∧
      (∀ d, l = (Lib.SoftRow.kState Q ((L.ctaidOf (g / L.block)).get .z)
        ((L.ctaidOf (g / L.block)).get .x) (Lib.softRow (g % L.block) / 6)
        (Lib.laneHead L g) d).l) ∧
      (0 < l → ∃ mr : ℝ, t.regs 1914 = some (.float .f32 mr) ∧
        (∀ d, mr = (Lib.SoftRow.kState Q ((L.ctaidOf (g / L.block)).get .z)
          ((L.ctaidOf (g / L.block)).get .x) (Lib.softRow (g % L.block) / 6)
          (Lib.laneHead L g) d).m.toReal) ∧
        t.regs 498 = some (.float .f32 (Q.scale * log2eF32))) := by
  have hg := V5.Frame.lt_of_get hX nxt
  have hlen : _ < (X.tr g).length := (List.getElem?_eq_some_iff.mp nxt).1
  cases k with
  | zero =>
    rw [List.take_zero] at hr
    cases hr
    have := Lib.back_in Lib.ex_bwd ht (by rw [hpc]; decide)
    simp [Lib.ex_zero] at this
  | succ k' =>
    have hk' : k' < (X.tr g).length := by omega
    obtain ⟨e, he⟩ : ∃ e, X.get (g, k') = some e := ⟨_, List.getElem?_eq_getElem hk'⟩
    obtain ⟨u, s, hu', hus, hes⟩ := Lib.pre_idx he hr
    have hue : ∀ f, e.kind ≠ .ub f := Frame5.noUbBefore_of_get hX nxt k' (by omega) e he
    have pcs : e.pc = s.pc := EventFrame.estep_source_pc hes
    obtain ⟨lo, hi⟩ := Lib.exit_range hes ht hpc
    obtain ⟨w, ent, d, n, hsc, hsite, hlim, inv, atpc⟩ :=
      last_site hp hX hf he nxt hev hu hue (pcs ▸ lo) (pcs ▸ hi) hn
    have len : k' ≤ (X.tr g).length := by omega
    obtain ⟨y, hy, hs⟩ := lateSoft_of_control hsc
    obtain ⟨-, -, lim, -⟩ := ent_glue hp hX hg len hsc
    obtain ⟨Mx, J⟩ := soft_lex hp hX (words_ev hp hX hf hB hS lane hv)
      (sum_ev hp hX hf hB hS lane hv) k' len _ hs
      (Frame5.noUbBefore_of_get hX he) w ent y n rfl
      inv.entry
    have hat := at_pre (lateThread_sound hp hg) hu' hus hes hs hue
    change (softValEx ent L g).AtD y s at hat
    have hD := softVal_dataAt hat
    have hsum := softVal_sum hat
    have hys : y.c.site = .bar21 ∨ y.c.site = .arrive := by rw [hy]; exact hsite
    have hpcs : s.pc = 1012 ∨ s.pc = 1013 := by
      rw [← pcs, atpc]
      rcases hsite with h | h <;> rw [h] <;> simp [Site.pc]
    have kp := Lib.exit_regs hes hpcs ht
    have u1 : (updS y.c.site).toNat = 1 := by rcases hys with h | h <;> rw [h] <;> rfl
    have hN : y.c.i + (updS y.c.site).toNat = Q.numIters ((L.ctaidOf (g / L.block)).get .z)
        ((L.ctaidOf (g / L.block)).get .x) := by rw [u1, ← lim, ← hlim, hy]
    have r1 : s.regs 1915 = some y.v.l :=
      hsum (1915, y.v.l) (by rcases hys with h | h <;> simp [lF, lFS, h])
    have r3 : s.regs 498 = some (scaleW L) ∧ s.regs 1914 = some y.v.m := by
      refine ⟨hD (498, scaleW L) ?_, hD (1914, y.v.m) ?_⟩ <;>
        rcases hys with h | h <;> simp [Ref.SoftmaxVals.dF, Ref.SoftmaxVals.dFS, h]
    have jl := J.l
    have jm := Mx.m
    rw [hN] at jl jm
    have hlev := jl.2 hn
    have hs0 : 0 < Q.scale * log2eF32 := mul_pos hp.scalePos (by unfold log2eF32; norm_num)
    obtain ⟨hnn, hpos⟩ := Lib.SoftRow.kSt_l_pos Q hs0 ((L.ctaidOf (g / L.block)).get .z)
      ((L.ctaidOf (g / L.block)).get .x) (Lib.softRow (g % L.block) / 6) (Lib.laneHead L g) 0
      (Q.numIters ((L.ctaidOf (g / L.block)).get .z) ((L.ctaidOf (g / L.block)).get .x))
    refine ⟨_, ?_, hnn, fun d => ?_, fun hlp => ?_⟩
    · rw [kp 1915 (by simp [Lib.exR]), r1, hlev.1, erealValue_coe]
      rfl
    · rw [Lib.SoftRow.kState_eq]
      exact (Lib.SoftRow.kSt_ml_d Q _ _ _ _ 0 d _).2
    · obtain ⟨Mv, hM⟩ := hpos hlp
      refine ⟨Mv, ?_, fun d => ?_, ?_⟩
      · have : (Lib.laneSt Q L g (Q.numIters ((L.ctaidOf (g / L.block)).get .z)
            ((L.ctaidOf (g / L.block)).get .x))).m = (Mv : EReal) := hM
        rw [kp 1914 (by simp [Lib.exR]), r3.2, jm.1, this, erealValue_coe]
        rfl
      · rw [Lib.SoftRow.kState_eq, ← (Lib.SoftRow.kSt_ml_d Q _ _ _ _ 0 d _).1, hM]
        exact (EReal.toReal_coe Mv).symm
      · rw [kp 498 (by simp [Lib.exR]), r3.1, scaleW_eq hp]

/-- **The sum register at pc 2562 of a launch without a block**: the zero bits. -/
public theorem epi_empty_entry {m : Mem0} {X : Execution} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hn : Q.numIters ((L.ctaidOf (g / L.block)).get .z) ((L.ctaidOf (g / L.block)).get .x) = 0)
    {k : Nat} {t0 t : TState} {ev : Event}
    (hr : Run kernel Assumptions.all L g {} ((X.tr g).take k) (some t0))
    (ht : Lib.TauPath L g t0 t) (hpc : t.pc = 2562) (nxt : X.get (g, k) = some ev)
    (hev : ev.pc = 2565) (hu : ∀ f, ev.kind ≠ .ub f) :
    t.regs 1915 = some (b32 0) := by
  have hg := V5.Frame.lt_of_get hX nxt
  cases k with
  | zero =>
    rw [List.take_zero] at hr
    cases hr
    have := Lib.back_in Lib.ex_bwd ht (by rw [hpc]; decide)
    simp [Lib.ex_zero] at this
  | succ k' =>
    have hlen : k' + 1 < (X.tr g).length := (List.getElem?_eq_some_iff.mp nxt).1
    have hk' : k' < (X.tr g).length := by omega
    obtain ⟨e, he⟩ : ∃ e, X.get (g, k') = some e := ⟨_, List.getElem?_eq_getElem hk'⟩
    obtain ⟨u, s, hu', hus, hes⟩ := Lib.pre_idx he hr
    have hue : ∀ f, e.kind ≠ .ub f := Frame5.noUbBefore_of_get hX nxt k' (by omega) e he
    have pcs : e.pc = s.pc := EventFrame.estep_source_pc hes
    obtain ⟨lo, hi⟩ := Lib.exit_range hes ht hpc
    obtain ⟨w, ent, d, n, hsc, hs, inv, atpc, lim, -⟩ :=
      last_site_gen hp hX hf he nxt hev hu hue (pcs ▸ lo) (pcs ▸ hi)
    have hg' := V5.Frame.lt_of_get hX he
    obtain ⟨y, hy, hsV⟩ := lateSoft_of_control hsc
    have hat := at_pre (lateThread_sound hp hg') hu' hus hes hsV hue
    change (softValEx ent L g).AtD y s at hat
    obtain ⟨⟨_, _, _, ⟨hR, _⟩, _⟩, -⟩ := hat
    have hsrc : s.pc = 575 ∨ s.pc = 806 := by
      rw [← pcs, atpc]
      rcases hs with ⟨-, h | h⟩ | ⟨h, -⟩
      · exact .inl (h ▸ rfl)
      · exact .inr (h ▸ rfl)
      · omega
    obtain ⟨ins, hci, -, hfire⟩ := EventFrame.estep_event_source hes
    obtain ⟨s', o, hts, hes'⟩ := Lib.next_state hX hg hr nxt
    have hs'pc : s'.pc = 2565 := by rw [← EventFrame.estep_source_pc hes']; exact hev
    have hts' : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t s' := by
      rcases V5.Core.rtg_tau_total ht hts with h | h
      · exact h
      · rcases Relation.ReflTransGen.cases_head h with rfl | ⟨_, hTau, _⟩
        · rw [hpc] at hs'pc
        · exact (V5.Core.not_tau_of_stops (V5.Core.stops_of_estep hes') hTau).elim
    have htf : t.fault = none := by
      cases hx : t.fault with
      | none => rfl
      | some f =>
        rcases Relation.ReflTransGen.cases_head hts' with rfl | ⟨_, hTau, _⟩
        · omega
        · simp [Tau, out, hx] at hTau
    exact Ref.SoftmaxVals.sum_zero_on_empty_exit hsrc ⟨hR.2.1, hR.2.2.1, hR.2.2.2.1⟩
      hci hfire ht hpc htf

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end
end

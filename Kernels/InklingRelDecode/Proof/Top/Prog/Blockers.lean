-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Common.Follow
public import Kernels.InklingRelDecode.Proof.Common.ReadFacts
public import Kernels.InklingRelDecode.Proof.Common.Time
public import Kernels.InklingRelDecode.Proof.Iface.Contracts
public import Kernels.InklingRelDecode.Proof.Iface.MbarRows.Base
public import Kernels.InklingRelDecode.Proof.Lib.KvBox
public import Kernels.InklingRelDecode.Proof.Lib.TcDataEvent
public import Kernels.InklingRelDecode.Proof.Protocol.KV.Decl
public import Kernels.InklingRelDecode.Proof.Protocol.KV.PreloadDue
public import Kernels.InklingRelDecode.Proof.Protocol.KV.Wait
public import Kernels.InklingRelDecode.Proof.Protocol.Mbar.CreditDef
public import Kernels.InklingRelDecode.Proof.Protocol.Mbar.ScalarTime
public import Kernels.InklingRelDecode.Proof.Protocol.OFinal.Lag
public import Kernels.InklingRelDecode.Proof.Protocol.Shared.KvCopyRead
public import Kernels.InklingRelDecode.Proof.Protocol.Shared.PairRead
public import Kernels.InklingRelDecode.Proof.Protocol.Shared.TensorSource
public import Kernels.InklingRelDecode.Proof.Top.Inputs
public import Lemmas.Kernel.Progress.Blocked
public import Lemmas.Protocol.NotifyBlocker
public import Lemmas.Protocol.RegionByte
public import Lemmas.Protocol.SingleTmaRing.Faults
public import Lemmas.Protocol.UnitReachBlocker
public import Lemmas.Tensor.LoadBoxOnto
public import Lemmas.Tensor.LoadWritten
import Kernels.InklingRelDecode.Proof.Common.Export.DataNext
import Kernels.InklingRelDecode.Proof.Lib.LeafMiscB
import Kernels.InklingRelDecode.Proof.Lib.StaticPoll
import Kernels.InklingRelDecode.Proof.Lib.NoEvents
import Kernels.InklingRelDecode.Proof.Lib.LeafMiscA
import Kernels.InklingRelDecode.Proof.Lib.ReadKinds
import Kernels.InklingRelDecode.Proof.Mma.Export.Count
import Kernels.InklingRelDecode.Proof.Mma.Export.Producer
import Kernels.InklingRelDecode.Proof.Protocol.KV.Lag
import Kernels.InklingRelDecode.Proof.Protocol.KV.Ordinal
import Kernels.InklingRelDecode.Proof.Protocol.KV.Reuse
import Kernels.InklingRelDecode.Proof.Protocol.Mbar.Publication
import Kernels.InklingRelDecode.Proof.Protocol.Mbar.ScalarHistory
import Kernels.InklingRelDecode.Proof.Protocol.OFinal.Obj
import Kernels.InklingRelDecode.Proof.Protocol.OFinal.Observe
import Kernels.InklingRelDecode.Proof.Protocol.P.Phase
import Kernels.InklingRelDecode.Proof.Protocol.Values.KvByte
import Kernels.InklingRelDecode.Proof.Protocol.Values.KvRead
import Kernels.InklingRelDecode.Proof.Protocol.Warp.Leader
import Kernels.InklingRelDecode.Proof.Softmax.Export.Producer
import Kernels.InklingRelDecode.Proof.Top.Safe.UbWeaken
import Lemmas.Flow.NotBulk
import Lemmas.Flow.WriteBytes
import Lemmas.Tcgen05.MmaBytePair
import Lemmas.Tcgen05.MmaOperandObservations

public section

/-! # Consolidated Inkling `Top/Prog/Blockers` -/

-- === ScalarLag ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar
open PTX PTX.Flow PTX.Sched MbarRow

noncomputable def Object.producer (o : Object) (L : Launch) (X : Execution) (c : Nat) :=
  match o with | .prob _ => c*L.block | _ => KV.leader L X c 7

def Object.issue (o : Object) (l : Loc) := match o with | .prob _ => arrivesOn l | _ => commitsTo l

private def label (o : Object) (es : List Event) :=
  match o with
  | .prob _ => es.countP (fun e : Event => e.pc==1013)
  | .score _ => pollRound 2462 es-1
  | .done => pollRound 2510 es-1

/-- The block ordinal of an actual arrival or commit witnesses one distinct issue. -/
private theorem due {Q L m X c} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) (hu : ¬HasUb X) (hc : c<L.grid)
    (o : Object) (r : Nat) (hi : r<Lib.blocksOf Q L c) (slot : o=o.atRound r)
    (late : let y := o.producer L X c
      (∃ k pc, X.get (y,k)=some ⟨pc,.exit⟩) ∨ o.waitSlot r≤threadTime (schedule Q L) X y) :
    ∃ k e, X.get (o.producer L X c,k)=some e ∧ o.issue (o.loc L c) e ∧
      label o ((X.tr (o.producer L X c)).take k)=r := by
  obtain ⟨hy,cy,wy⟩ := KV.leader_warp (X := X) hp hc (by decide : 7<8)
  have wins := Warp.leader_wins hp hX hc (by decide : 7<8)
  cases o with
  | prob s =>
    have hg : c*L.block<L.threads := by simp only [Launch.threads,hp.block] at *; omega
    have cta : c*L.block/L.block=c := by simp [hp.block]
    have lead : c*L.block%L.block=0 := by simp
    obtain ⟨k,get,tag⟩ : Softmax.Export.Published L X (c*L.block) r := by
      by_contra miss
      obtain ⟨early,live⟩ := Softmax.Export.prob_short hp hX hf (.of_noUb hu _) hg lead
        (by simpa only [cta] using hi) miss
      rcases late with ⟨k,p,ex⟩|clock
      · exact live k p ex
      · exact (early.trans_lt (Lib.Slots.probs r)).not_ge clock
    have same : s=slot2 r := Object.prob.inj slot
    refine ⟨k,_,get,?_,tag⟩
    simp [Object.issue,arrivesOn,sourceArrive,Object.loc,Object.offset,MbarRow.loc,cta,same]
  | score s =>
    obtain ⟨k,sp,get,bar,tag⟩ : Mma.Export.Issued X (KV.leader L X c 7) 2499 2462 r
        ((Object.score (slot2 r)).loc L ((KV.leader L X c 7)/L.block)) := by
      by_contra miss
      obtain ⟨early,live⟩ := Mma.Export.score_short hp hX hf words (.of_noUb hu) hy wy wins
        (by simpa only [cy] using hi) miss
      rcases late with ⟨k,p,ex⟩|clock
      · exact live k p ex
      · exact (early.trans_lt (Lib.Slots.scores r)).not_ge clock
    refine ⟨k,_,get,?_,by simp only [label,Object.producer,tag,Nat.add_sub_cancel]⟩
    have same : s=slot2 r := Object.score.inj slot
    simp [Object.issue,commitsTo,bar,cy,same]
  | done =>
    obtain ⟨k,sp,get,bar,tag⟩ : Mma.Export.Issued X (KV.leader L X c 7) 2548 2510 r
        (Object.done.loc L ((KV.leader L X c 7)/L.block)) := by
      by_contra miss
      obtain ⟨early,live⟩ := Mma.Export.done_short hp hX hf words (.of_noUb hu) hy wy wins
        (by simpa only [cy] using hi) miss
      rcases late with ⟨k,p,ex⟩|clock
      · exact live k p ex
      · exact (early.trans_lt (Lib.Slots.done (r+1))).not_ge clock
    refine ⟨k,_,get,?_,by simp only [label,Object.producer,tag,Nat.add_sub_cancel]⟩
    simp [Object.issue,commitsTo,bar,cy]

/-- All three scalar channels have a schedule bound from their trace rows. An unissued
block forces a live producer even if its trace ends before its election or its first issue. -/
theorem lag {Q L m X c} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) (hu : ¬HasUb X) (hc : c<L.grid)
    (rows : ∀ Y, Consistent L kernel Assumptions.all m Y → MbarRows Q L Y) (o : Object) :
    ∃ τ, LagN (schedule Q L) X (o.loc L c) 0 (·=o.producer L X c) (Waiting L m X o c) τ
      (o.visits (Lib.blocksOf Q L c)) (o.issue (o.loc L c)) := by
  apply Lib.producer_lag _ _ _ _ _ _ (fun j => o.waitSlot (o.blockOf j))
    (mono := o.wait_mono.comp o.block_mono)
  · intro g hn
    obtain ⟨bound,clock⟩ := wait_clock hp hf rows hn
    exact ⟨bound,clock.le⟩
  · intro j bound late
    apply Lib.count_of_occurrences (fun k _ => label o ((X.tr (o.producer L X c)).take k)/o.width)
    intro i
    have ij : i.val≤j := by have := i.isLt; omega
    obtain ⟨k,e,he,prod,tag⟩ := due hp hX hf words hu hc o (o.blockOf i)
      (Object.last_block.mp (ij.trans_lt bound)) (o.at_block _) (late.imp_right
        ((o.wait_mono (o.block_mono ij)).trans ·))
    refine ⟨k,e,he,prod,?_⟩
    rw [tag]
    cases o <;> simp only [Object.blockOf,Object.width,Object.index] <;> omega

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar
end

-- === ScalarBlocker ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar
open PTX PTX.Flow PTX.Sched PTX.MbarRing MbarRow

private theorem init_slot (o : Object) :
    ∃ j : Fin 12, initOffset j=o.offset := by
  cases o with
  | score s => fin_cases s <;> first | exact ⟨6,rfl⟩ | exact ⟨8,rfl⟩
  | prob s => fin_cases s <;> first | exact ⟨7,rfl⟩ | exact ⟨9,rfl⟩
  | done => exact ⟨10,rfl⟩

/-- Once per-slot credit is known, a failed score or done poll is blocked by
the issuing lane or by an undelivered commit. No causal path premise is needed. -/
theorem notify_blocker {Q L m X c g q sc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : ¬HasUb X) (rows : ∀ Y, Consistent L kernel Assumptions.all m Y →
      MbarRows Q L Y) (init : Mbar.InitRows L X) (words : RoleBytes L X) (o : Object)
    (cm : (∃ s,o=.score s) ∨ o=.done) (credit : Credit L m X o)
    (free : ∀ r ∈ X.objects (o.loc L c), r.fault=none)
    (hn : NextEv L kernel Assumptions.all m X g ⟨o.pc,.wait (o.loc L c) q false true sc⟩) :
    WaitBlk (schedule Q L) X g (o.loc L c) q := by
  have hg := hn.lt
  obtain ⟨Y,hY,pre,get⟩ := id hn
  have cta := (wait_obj (rows Y hY) hg get).1
  have hc : c<L.grid := cta ▸ Nat.div_lt_of_lt_mul (by simpa [Launch.threads,Nat.mul_comm] using hg)
  have after : Export.afterInit o.pc := by
    rcases cm with ⟨s,rfl⟩|rfl <;> simp only [Object.pc] <;> decide
  obtain ⟨idx,off⟩ := init_slot o
  have live := Mbar.next_published hp hX hn after idx
  simp only [MbarRow.loc,cta,off] at live
  have obj := notification hp hX hf (rows X hX) init (c := c) cm
  obtain ⟨st,state⟩ := Unit.final_of_init hX obj.init obj.noInval live
  refine ⟨st,state,fun blocked => ?_⟩
  let y := KV.leader L X c 7
  let l := o.loc L c
  have wait : Waiting L m X o c g := ⟨q,sc,hn⟩
  have cap := credit c g wait
  have par := parity (rows Y hY) hg get
  rw [pre] at par
  have phases := obj.phase_le_commit_count hX state
  change st.phase≤(X.tr y).countP (commitsTo l) at phases
  change st.phase%2=q%2 at blocked
  change q=okPolls l (X.tr g)%2 at par
  change (X.tr y).countP (commitsTo l)≤okPolls l (X.tr g)+1 at cap
  have le : st.phase≤okPolls l (X.tr g) := by omega
  classical
  by_cases all : ∀ i s rank loc, X.Commit i s → TcCommit.target s rank=some loc →
      rank ∈ X.tcNotified i
  · have lower := Notify.Obj.phase_ge_of_records hX obj state le_rfl (fun _ ht =>
      Notify.Obj.notified_rec hX free (fun he a => ⟨0,OFinal.target_zero hp hX hf he a⟩) all ht)
    obtain ⟨τ,clock⟩ := lag hp hX hf words hu hc rows o
    obtain ⟨hy,cy,wy⟩ := KV.leader_warp (X := X) hp hc (by decide : 7<8)
    have who : y=o.producer L X c := by rcases cm with ⟨s,rfl⟩|rfl <;> rfl
    have early : 1199 < o.pc := by rcases cm with ⟨s,rfl⟩|rfl <;> simp only [Object.pc] <;> decide
    apply clock.blk hX hu hg wait (poll_floor hp hf (by omega) hn).1 who hy
      (congrArg L.clusterOfCta (cy.trans cta.symm))
    have equal : o.issue l=commitsTo l := by rcases cm with ⟨s,rfl⟩|rfl <;> rfl
    rw [equal]
    exact (Nat.add_zero _).le.trans (lower.trans le)
  · exact .inl ⟨.commit,.inl rfl,all⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar
end

-- === EmptyBlk ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.KV
open PTX PTX.Flow PTX.Sched PTX.MbarRing
open PTX.MBarrier hiding okPolls

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A nonzero phase requires a counted notification. Its reuse path implies a prior wait
even when the very first empty poll of a fresh slot has parity one. -/
private theorem first_empty {l y g δ} (hX : Consistent L kernel Assumptions.all m X)
    (o : Notify.Obj X l y l δ) {st : State} (hs : stateBefore (X.objects l)
      (X.objects l).length = some st) (hpos : 0 < st.phase)
    (reach : ∀ x ∈ Notify.S X l y l,
      Relation.TransGen (DepStep L kernel X) (.thread (g,Poll.nth X l g 0),true)
        (Notify.it X l y l x.2,false)) : 0 < okPolls l (X.tr g) := by
  have hc := o.units_eq_phase hX hs
  rw [o.units_eq_card] at hc
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (hc.symm ▸ hpos)
  obtain ⟨_,hk'⟩ := Finset.mem_filter.mp hk
  cases hr : (X.objects l)[k]? with
  | none => rw [hr] at hk'; cases hk'
  | some r =>
    rw [hr,Option.any_some] at hk'
    obtain ⟨hf,_,_,ha⟩ := countedArrive_iff.mp hk'
    obtain ⟨x,hx,_⟩ := o.rec_S hr hf ha
    exact Poll.nth_present.mp (Unit.present_of_path (reach x hx))

theorem empty_blk (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hu : ¬ HasUb X) (hf : Follow Q L X)
    (rows : ∀ Y, Consistent L kernel Assumptions.all m Y → MbarRows Q L Y)
    (hi : Mbar.InitRows L X) (_won : WonCommit L X)
    (words : RoleBytes L X) {g l q sc}
    (hn : NextEv L kernel Assumptions.all m X g ⟨2374,.wait l q false true sc⟩) :
    WaitBlk (schedule Q L) X g l q := by
  obtain ⟨s,rfl,hq⟩ := next_slot (r := .empty) rows hn
  let c := g / L.block
  let l := Ring.empty.obj L c s
  have hg := hn.lt
  have hc : c < L.grid := Nat.div_lt_of_lt_mul (by simpa [Launch.threads,Nat.mul_comm] using hg)
  have hw : Waiting L m X .empty c s g := ⟨rfl,q,sc,hn⟩
  have o := empty_obj hp hX hf (rows X hX) hi c s
  have ring := ready_slot hp hX hf (rows X hX) hi hc s
  obtain ⟨st,hst⟩ := Unit.final_of_init hX ring.empty_init ring.empty_noInval
    (wait_published hp hX hw)
  refine ⟨st,hst,fun hpar => ?_⟩
  have hδ := ring.δ_le
  change preload Q L c s ≤ 1 at hδ
  obtain ⟨Y,hY,_,next⟩ := id hn
  obtain ⟨_,_,_,warp,_,_⟩ := wait_info (r := .empty) (rows Y hY) hg next
  have path := empty_reuse hp hX hf (rows X hX) hc hg rfl warp ring slot_fits o
  change ∀ x ∈ Notify.S X l (leader L X c 7) l, ∀ j, j+preload Q L c s≤x.2 → _ at path
  have hy := leader_warp (X := X) hp hc (by decide : 7 < 8)
  have htgt : ∀ {k pc sp}, X.get (leader L X c 7,k) = some ⟨pc,.tc (.commit sp)⟩ →
      sp.mbar = l → ∃ rank, TcCommit.target sp rank = some l := by
    intro k pc sp he hl
    obtain ⟨off,rfl,_⟩ := Mma.Export.commit hp hX hf hy.2.2 he
    refine ⟨0,?_⟩
    rw [← hl]
    simp [TcCommit.target]
  change q%2 = (okPolls l (X.tr g) + (1-preload Q L c s))%2 at hq
  have hpar' := hpar.trans hq
  by_cases hle : 1 - preload Q L c s ≤ okPolls l (X.tr g)
  · have hreach : Notify.Reach L kernel Assumptions.all X l (leader L X c 7) l
        (1-preload Q L c s) g := by
      intro x hx j hj
      apply path x hx
      omega
    obtain ⟨hph,hshort | hmissing⟩ := o.blocker hX hreach
      (fun _ hr => SingleTmaRing.fault_free hX ring slot_fits (.inr rfl) hr) htgt hst hpar' hle
    · change st.phase ≤ okPolls l (X.tr g) - (1-preload Q L c s) at hph
      change (X.tr _).countP (commitsTo l) ≤ st.phase at hshort
      obtain ⟨_,_,lag⟩ := empty_lag hp hX hf words (.of_noUb hu) hc rows s
      exact lag.blk hX hu hg hw (poll_floor hp hf (by decide) hn).1 rfl hy.1
        (congrArg L.clusterOfCta hy.2.1) (by
          change (X.tr _).countP (commitsTo l) + _ ≤ okPolls l _; omega)
    · exact .inl ⟨.commit,.inl rfl,hmissing⟩
  · have hp0 : preload Q L c s = 0 := by omega
    have hpos : 0 < st.phase := by omega
    exact False.elim (by
      have := first_empty hX o hst hpos (g := g) fun x hx => path x hx 0 (by omega)
      change 0 < okPolls l (X.tr g) at this
      omega)

end PTX.Kernels.InklingRelDecode.Proof.Protocol.KV
end

-- === OFinalBlk ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.OFinal
open PTX PTX.Flow PTX.Sched PTX.MbarRing MbarRow

theorem wait_blk {Q L m X g l q sc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hu : ¬HasUb X)
    (followed : ∀ Y, Consistent L kernel Assumptions.all m Y → Follow Q L Y)
    (rows : ∀ Y, Consistent L kernel Assumptions.all m Y → MbarRows Q L Y)
    (init : Mbar.InitRows L X)
    (hn : NextEv L kernel Assumptions.all m X g ⟨2565,.wait l q false true sc⟩) :
    WaitBlk (schedule Q L) X g l q := by
  obtain ⟨Y,hY,pref,get⟩ := hn
  obtain ⟨rfl,rfl,-,-⟩ := final_wait (rows Y hY) (Frame.lt_of_get hY get) get
  have hn : NextEv L kernel Assumptions.all m X g _ := ⟨Y,hY,pref,get⟩
  let c := g/L.block
  have hg := hn.lt
  have hc : c<L.grid := Nat.div_lt_of_lt_mul (by simpa [Launch.threads,Nat.mul_comm] using hg)
  have hf := followed X hX
  have hz := wait_first hp hY (followed Y hY) (rows Y hY) get
  rw [pref] at hz
  change okPolls (obj L c) (X.tr g)=0 at hz
  have o := history (c := c) hp hX hf (rows X hX) init
  have live := Mbar.next_published hp hX hn (by decide) (11 : Fin 12)
  obtain ⟨st,hst⟩ := Unit.final_of_init hX o.init o.noInval live
  refine ⟨st,hst,fun parity => ?_⟩
  have reach := final_reach (c := c) (h := g) hp hX hf (rows X hX) init
  obtain ⟨phase,short | missing⟩ := o.blocker hX reach (fault_free hp hX hf (rows X hX) init)
    (fun he addr => ⟨0,target_zero hp hX hf he addr⟩) hst (by rw [hz]; exact parity)
    (Nat.zero_le _)
  · obtain ⟨_,clock⟩ := lag hp hX followed rows (.of_noUb hu) hc
    have hy := KV.leader_warp (X := X) hp hc (by decide : 7<8)
    exact clock.blk hX hu hg ⟨sc,hn⟩ (poll_floor hp hf (by decide) hn).1 rfl hy.1
      (congrArg L.clusterOfCta hy.2.1) (by omega)
  · exact .inl ⟨.commit,.inl rfl,missing⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.OFinal
end

-- === PObserve ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.P
open PTX PTX.Flow PTX.Sched PTX.MbarRing Scalar MbarRow

theorem wait_blk {Q L m X g l q sc} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hu : ¬HasUb X) (followed : ∀ Y, Consistent L kernel Assumptions.all m Y → Follow Q L Y)
    (rows : ∀ Y, Consistent L kernel Assumptions.all m Y → MbarRows Q L Y)
    (init : Mbar.InitRows L X) (words : RoleBytes L X) (free : ∀ r ∈ X.objects l, r.fault=none)
    (hn : NextEv L kernel Assumptions.all m X g ⟨2510,.wait l q false true sc⟩) :
    WaitBlk (schedule Q L) X g l q := by
  have hg := hn.lt
  obtain ⟨Y,hY,pref,get⟩ := id hn
  let c := g/L.block
  let r := pollRound 2510 (X.tr g)
  let s := slot2 r
  let o := Object.prob s
  have addr := wait_pc (rows Y hY) hg (.prob 0) get
  change l=(Object.prob (slot2 (pollRound 2510 ((Y.tr g).take _)))).loc L c at addr
  rw [pref] at addr
  subst l
  have wait : Waiting L m X o c g := ⟨q,sc,hn⟩
  have par := parity (rows Y hY) hg get
  rw [pref] at par
  have n := count (rows Y hY) hg o (X.tr g).length
  simp only [roundAt,pref] at n
  change okPolls (o.loc L c) (X.tr g)=o.visits r at n
  have hc : c<L.grid := Nat.div_lt_of_lt_mul (by simpa [Launch.threads,Nat.mul_comm] using hg)
  have obj := probability hX (rows X hX) init (c := c) s
  let idx : Fin 12 := ⟨7+2*s.val,by have := s.isLt; omega⟩
  have offset (u : Fin 2) : initOffset ⟨7+2*u.val,by have := u.isLt; omega⟩=Iface.pReady u := by
    fin_cases u <;> rfl
  have live := Mbar.next_published hp hX hn (by decide) idx
  rw [show initOffset idx=Iface.pReady s from offset s] at live
  obtain ⟨st,state⟩ := Unit.final_of_init hX obj.init obj.noInval live
  refine ⟨st,state,fun blocked => ?_⟩
  have upper := arrival_bound hp hX followed rows init words wait
  have one : o.visits (r+1)≤o.visits r+1 := by
    change (r+1+2-1-s.val)/2≤(r+2-1-s.val)/2+1
    omega
  have ceiling := Lib.unit_phase_le hX obj free state
  change arrivals (o.loc L c) _≤o.visits (r+1) at upper
  change st.phase≤arrivals (o.loc L c) (X.tr (c*L.block)) at ceiling
  change q=okPolls (o.loc L c) (X.tr g)%2 at par
  change st.phase%2=q%2 at blocked
  have phase : st.phase≤okPolls (o.loc L c) (X.tr g) := by omega
  obtain ⟨a,short⟩ := obj.blocked hX state
  have issued := Unit.arrivals_le_unitRec hX free (c*L.block)
  obtain ⟨_,clock⟩ := Scalar.lag hp hX (followed X hX) words hu hc rows o
  have hy : c*L.block<L.threads := by simp only [Launch.threads,hp.block] at *; omega
  apply clock.blk hX hu hg wait (poll_floor hp (followed X hX) (by decide) hn).1
    (y := c*L.block) rfl hy (by rw [Nat.mul_div_cancel _ (hp.block ▸ by decide : 0<L.block)])
  exact (issued.trans short).trans phase

end PTX.Kernels.InklingRelDecode.Proof.Protocol.P
end

-- === WaitStep ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX PTX.Sched

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g pc q : Nat}
  {l : Loc} {sc : MbarScope}

private theorem wait_steps (hp : Pre Q L m) (hm : Maximal L kernel Assumptions.all m X)
    (hu : ¬ HasUb X) (hF : Follow Q L X) (hg : Frame.Pending L X g) (hr : Step.Released L X g)
    (hpc : 20 ≤ pc) (he : NextEv L kernel Assumptions.all m X g ⟨pc, .wait l q false true sc⟩)
    (hb : WaitBlk (schedule Q L) X g l q) : Steps (schedule Q L) m X (.thread g) := by
  obtain ⟨hne, htime⟩ := poll_floor hp hF hpc he
  exact mbar_at_stepsQ Lib.assumptions_step.wfQuiet hu hm hg hr hne
    (mbarAt_of (Lib.next_poll_blocked he hb)) (by omega) htime

public theorem loader_wait_step (hp : Pre Q L m) (hm : Maximal L kernel Assumptions.all m X)
    (hu : ¬ HasUb X) (hF : Follow Q L X) (hg : Frame.Pending L X g) (hr : Step.Released L X g)
    (he : NextEv L kernel Assumptions.all m X g ⟨2374, .wait l q false true sc⟩)
    (hb : WaitBlk (schedule Q L) X g l q) : Steps (schedule Q L) m X (.thread g) :=
  wait_steps hp hm hu hF hg hr (by decide) he hb

public theorem mma_wait_step (hp : Pre Q L m) (hm : Maximal L kernel Assumptions.all m X)
    (hu : ¬ HasUb X) (hF : Follow Q L X) (hg : Frame.Pending L X g) (hr : Step.Released L X g)
    (hpc : pc = 2462 ∨ pc = 2510)
    (he : NextEv L kernel Assumptions.all m X g ⟨pc, .wait l q false true sc⟩)
    (hb : WaitBlk (schedule Q L) X g l q) : Steps (schedule Q L) m X (.thread g) :=
  wait_steps hp hm hu hF hg hr (by omega) he hb

public theorem softmax_wait_step (hp : Pre Q L m) (hm : Maximal L kernel Assumptions.all m X)
    (hu : ¬ HasUb X) (hf : Follow Q L X) (hg : Frame.Pending L X g) (hr : Step.Released L X g)
    (hpc : pc=1257 ∨ pc=2239) (he : NextEv L kernel Assumptions.all m X g
      ⟨pc,.wait l q false true sc⟩) (hb : WaitBlk (schedule Q L) X g l q) :
    Steps (schedule Q L) m X (.thread g) :=
  wait_steps hp hm hu hf hg hr (by omega) he hb

public theorem epilogue_wait_step (hp : Pre Q L m) (hm : Maximal L kernel Assumptions.all m X)
    (hu : ¬ HasUb X) (hf : Follow Q L X) (hg : Frame.Pending L X g) (hr : Step.Released L X g)
    (he : NextEv L kernel Assumptions.all m X g ⟨2565,.wait l q false true sc⟩)
    (hb : WaitBlk (schedule Q L) X g l q) : Steps (schedule Q L) m X (.thread g) :=
  wait_steps hp hm hu hf hg hr (by decide) he hb

public theorem prologue_wait_step (reg : 27≤pc ∧ pc<574)
    (he : NextEv L kernel Assumptions.all m X g ⟨pc,.wait l q false true sc⟩) :
    Steps (schedule Q L) m X (.thread g) :=
  (prologue_next he reg.1 reg.2 l q false true sc rfl).elim

end PTX.Kernels.InklingRelDecode.Proof.Export
end

-- === Classes ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX Protocol

@[expose] def Prog.Poll (Q : Params) (L : Launch) (m : Mem0) (pc : Nat) : Prop :=
  SafeGoal kernel Assumptions.all L m → ∀ X, Maximal L kernel Assumptions.all m X →
    Follow Q L X → ∀ {g}, Frame.Pending L X g → Step.Released L X g →
    FailsAt L m X g pc → Sched.Steps (schedule Q L) m X (.thread g)

@[expose] def Prog.Named (Q : Params) (L : Launch) (m : Mem0) : Prop :=
  SafeGoal kernel Assumptions.all L m → ∀ X, Maximal L kernel Assumptions.all m X →
    Follow Q L X → ∀ {g}, Frame.Pending L X g → ¬ Step.Released L X g →
    (Sched.RegWait L X g ∨ Sched.TmemWait L X g ∨ Sched.BarWait L X g ∨ Sched.TcWait L X g) →
    Sched.Steps (schedule Q L) m X (.thread g)

@[expose]
def Prog.Async (Q : Params) (L : Launch) (m : Mem0) (os : List Descent.Obligation) : Prop :=
  SafeGoal kernel Assumptions.all L m → ∀ X, Maximal L kernel Assumptions.all m X →
    Follow Q L X → ∀ o ∈ os, Descent.Obl L X o → Sched.Steps (schedule Q L) m X o

end PTX.Kernels.InklingRelDecode.Proof.Top
end

-- === TcKv ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX PTX.Flow Protocol Protocol.Values Protocol.Shared

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem sized_code :
    kernel.code.all (fun i => !writeOp i.op || sizedWrite i.op) = true := by
  decide +kernel

/-- **A write covering a byte has a byte there.** -/
theorem Prog.wbyte_of_write (hX : Consistent L kernel Assumptions.all m X) {w a bs loc}
    (hw : X.MemWrites w a bs) (hc : a.Covers loc) : ∃ v, wbyte a bs loc = some v := by
  have hlen : bs.length = a.size → ∃ v, wbyte a bs loc = some v := fun h => by
    obtain ⟨-, -, h1, h2⟩ := hc
    exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
  apply hlen
  rcases Lib.write_kinds hX hw with ⟨i, pc, rfl, he⟩ | ⟨i, x, y, z, addr, sp, rfl, -⟩
  · obtain ⟨_, bad⟩ | ⟨t, ins, o, -, hcode, hf⟩ := get_source hX he
    · cases bad
    have h := List.all_eq_true.mp sized_code ins (List.mem_of_getElem? hcode)
    rw [fires_write_op hf rfl] at h
    exact fires_write_length hf rfl (by simpa using h)
  · obtain ⟨o, addr, b, -, -, -, -, sz, rfl, -⟩ := hw
    simp [sz]

/-- **The B operand byte of an issued MMA that lies in a ring slot has a copy of its use before
the read**, once the slot's ready barrier completed the use (`Values.read_ctx`). -/
theorem Prog.kvVisible {Q L m X} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X)
    (words : RoleBytes L X) (hu : NoUbOutside L X) (nub : ¬ Assumptions.inputReadOnly.ub L m X)
    (form : Iface.KvCopyForm Q L X) {g k pc dst s acc mask idx l}
    (he : X.get (g, k) = some ⟨pc, .tc (.mma dst s acc mask)⟩) (hl : s.byteLoc .b idx = some l) :
    ∃ w a bs, X.MemWrites w a bs ∧ a.Covers l ∧
      ByteCausality L X l w (.async (g, k) (.mmaRead true idx)) := by
  obtain ⟨c, σ, hcg, hg, hbyte, hpoll⟩ := read_ctx hp hX hf rows words he
  obtain ⟨hc0, hs0⟩ := hbyte _ _ hl
  subst hg
  obtain ⟨gl, kl, pcl, a, sp, o, x, y, z, r, sl, kvh, isV, hh, dst', bar, hcp, ho, hos, hn, hwl,
    hu', -, hr, hsl, hkvh, hV, hH, hal, hspec⟩ := ring_copy_exists hp hX hf rows init words hu form
    hcg (TcMma.OperandSpec.byteLoc_shared hl) hc0 hs0 hpoll
  subst hspec
  have bnd := TensorCopy.writeLoc_bounds hwl
  simp [Lib.kvCopySpec, mapKv, TensorTile.count, TensorTile.step, TensorTile.rows,
    TensorTile.rowsOf, TensorDescriptor.Format.bytes] at bnd
  have hi : X.TensorIssue (gl, kl) a o.spec := ⟨pcl, by rw [hos]; exact hcp⟩
  have hz : z < 2 := by have := bnd.2.2; omega
  have hb := copy_write_byte hp hX nub hr hsl hkvh hV hH ho hi hos hn (x := x) (y := y) (z := z)
    bnd.1 bnd.2.1 hz
  have memw : X.MemWrites (.async (gl, kl) (.write (.load x y z))) { loc := l, size := 1 }
      [_] := ⟨o, a, _, ho, hos ▸ ⟨pcl, hcp⟩, hos ▸ hwl, hb, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have rintent : X.Intent (.async (KV.leader L X c 7, k) (.mmaRead true idx))
      { loc := l, size := 1 } false :=
    ⟨rfl, rfl, .inl ⟨dst, s, acc, mask, ⟨pc, he⟩, by simpa using hl⟩⟩
  have cov : ({ loc := l, size := 1 } : Acc).Covers l := by simp [Acc.Covers, Loc.InRange]
  have ring : InRing L l := by
    refine ⟨TcMma.OperandSpec.byteLoc_shared hl, ?_⟩
    have := hs0
    unfold Iface.InSlot at this
    have h3 : 32768 * (σ.val + 1) ≤ 32768 * 3 := Nat.mul_le_mul_left _ σ.isLt
    generalize 32768 * (σ.val + 1) = P at *
    omega
  rcases copy_read_side hp hX hf rows init words memw.intent rintent cov cov ring
    (fun _ _ => nofun) ⟨_, _, _, rfl⟩ hc0 hs0 with ⟨-, bc⟩ | ⟨hlt, -⟩
  · exact ⟨_, _, _, memw, cov, bc⟩
  · exact absurd hu' (by
      have : Lib.readUseOf X (ringSlot Q L X c σ)
          (.async (KV.leader L X c 7, k) (.mmaRead true idx)) <
          Lib.copyUseOf X (ringSlot Q L X c σ) (.async (gl, kl) (.write (.load x y z))) := hlt
      intro h
      change _ = SingleTmaRing.readUse X ((KV.decl Q L X c).slot σ) (KV.leader L X c 7, k) at h
      have h2 : SingleTmaRing.readUse X ((KV.decl Q L X c).slot σ) (KV.leader L X c 7, k) < _ :=
        this
      omega)

end PTX.Kernels.InklingRelDecode.Proof.Top
end

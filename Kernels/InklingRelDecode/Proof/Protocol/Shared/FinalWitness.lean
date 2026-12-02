-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Assumptions
public import Lemmas.Protocol.NamedBarPhaseKeys
public import Lemmas.Protocol.NamedBarExitCycle
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
import Lemmas.Protocol.NamedBarGenExit
import Lemmas.Protocol.NamedBarEarly
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
import Lemmas.Hw.Step.ExitLast
import Lemmas.Exec.Order.WaitOrderEnables
import Mathlib.Tactic.IntervalCases
import Kernels.InklingRelDecode.Proof.Prologue.ValueHist
public import Lemmas.V5.Core.Exec
import Lemmas.Hw.CtaBarrier.CtaBarrierRoundHistory
import Lemmas.Exec.Order.OrderBaseCausality
public import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
public import Kernels.InklingRelDecode.Proof.Iface.Objects
import Lemmas.Exec.Order.OrderWaits
public import Kernels.InklingRelDecode.Spec
import Kernels.InklingRelDecode.Proof.Softmax.Export.RescaleData
import Kernels.InklingRelDecode.Proof.Startup.Export.AllocSteps
import Lemmas.Exec.Order.ReadSame
import Kernels.InklingRelDecode.Proof.Dispatch.Export.Mbar
import Kernels.InklingRelDecode.Proof.Loader.Export.BarCap
import Kernels.InklingRelDecode.Proof.Epilogue.Export.BarCap
public import Lemmas.Protocol.RegionByte
public import Lemmas.Hw.Step.TensorDrain
import Lemmas.V5.Domain.Ops
import Lemmas.Protocol.Region
import Lemmas.V5.Domain.Trace
import Lemmas.Hw.Tensor.TensorCompleteConsistentRead
public import Lemmas.V5.Machine
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
import Lemmas.Exec.Order.Order
public import Kernels.InklingRelDecode.Proof.Common.Export.BaseWord
import Kernels.InklingRelDecode.Proof.Common.Export.EpiSupport
public import Kernels.InklingRelDecode.Proof.Common.Export.FirstBarrier
public import Kernels.InklingRelDecode.Proof.Common.Export.PairPhase
public import Kernels.InklingRelDecode.Proof.Common.Export.WorkerPublication
import Kernels.InklingRelDecode.Proof.Mma.Operands
import Kernels.InklingRelDecode.Proof.Softmax.Export.BiasAddress
import Kernels.InklingRelDecode.Proof.Softmax.ScratchStores

/-! ## Protocol.Shared.FinalWitness -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX
variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The generation of a passed last `bar.sync 0` counts every thread of the CTA.** -/
theorem final_witness (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    {g jW pcW : Nat} (hW : X.get (g, jW) = some ⟨pcW, .bar 0 none .sync⟩)
    (hpass : jW + 1 < (X.tr g).length)
    (h2 : 2 ≤ ((X.tr g).take jW).countP (Execution.isBarId 0))
    {h : Nat} (hcta : h / L.block = g / L.block) :
    ∃ Z : EvId, Z.1 = h ∧ Witness L X (.thread Z) (g, jW) ∧
      ((∃ pcx, X.get Z = some ⟨pcx, .exit⟩) ∨
        ∃ pcZ m', X.get Z = some ⟨pcZ, .bar 0 none m'⟩ ∧
          2 ≤ ((X.tr Z.1).take Z.2).countP (Execution.isBarId 0)) := by
  have hb : L.block = 256 := hp.block
  have group : Finset.range 4 ⊆ Finset.range (CtaBarrier.warps L.block) := by
    intro w mem
    simp only [Finset.mem_range,CtaBarrier.warps,hb] at mem ⊢
    omega
  have hWbar : X.IsBarrier (g, jW) 0 none pcW := hW
  obtain ⟨key, hk, hdone⟩ := ctaBarDone_of_returned hX hWbar hpass
  have hgth : g < L.threads := hk.1
  have hc : g / L.block < L.grid := NamedBar.cta_lt hgth
  have hkid : key % 16 = 0 := by
    obtain ⟨count', pc', he'⟩ := hk.2.1
    exact (Kind.bar.inj (Event.mk.inj (Option.some.inj (he'.symm.trans hW))).2).1
  have hgen : CtaBarrier.GenerationOf L.block (X.barriers (g / L.block)) (g, jW) 0 (key / 16) := by
    have := hk.2.2
    rwa [hkid] at this
  have hG2 : 2 ≤ key / 16 := le_trans h2 (NamedBar.ordinal_le_generation hX hc hgen)
  obtain ⟨ic, hic⟩ := hdone
  have hic0 : CtaBarrier.CompletesAt L.block (X.barriers (g / L.block)) ic 0 (key / 16) := by
    have := hic
    rwa [hkid] at this
  obtain ⟨-, -, last, hlast⟩ := hX.ctaBar.2 _ hc
  obtain ⟨jr, sW, warpW, cntW, lanesW, lW, hjr, hatW, hmW, hgW, tW, hpW⟩ := hgen
  have hcntW : cntW = none := by
    obtain ⟨-, -, pc'', mode, hbar''⟩ :=
      ((hX.ctaBar.2 _ hc).2.1 _ (List.mem_of_getElem? hjr)) (lW, (g, jW)) hmW
    have := hbar''.symm.trans hW
    simp only [Option.some.injEq, Event.mk.injEq, Kind.bar.injEq] at this
    exact this.2.2.1
  subst hcntW
  have hjric : jr ≤ ic := by
    by_contra hlt
    obtain ⟨r, s, t, hr, hs, htt, hg0, hg1⟩ := hic0
    have hat := NamedBar.GenLedger.at_succ hr hs htt
    have := NamedBar.GenLedger.at_gen_mono (id := 0) (show ic + 1 ≤ jr by omega) hat hatW
    omega
  have hl : h % L.block < L.block := Nat.mod_lt _ (by omega)
  have hthr : g / L.block * L.block + h % L.block = h := by
    rw [← hcta, Nat.mul_comm]
    exact Nat.div_add_mod h L.block
  rcases NamedBar.GenLedger.completes_counts hic0 hjr hatW hpW hgW
      (by simp [CtaBarrier.target]) hjric hl
    with ⟨i, y, hi, hy⟩ | ⟨i, cnt', lanes', Z, si, ti, hi, hri, hZm, hsi, hti, hgi, htg⟩
  · obtain ⟨-, hy1, pcx, hget⟩ := (hX.ctaBar.2 _ hc).2.1 _ (List.mem_of_getElem? hy)
    have hcnt : CtaBarCounted L X (g, jW) y :=
      ⟨key, ic, hk, hic, i, .exit (h % L.block) y, hy, by simp [CtaBarrier.Record.refs], hi,
        .inr ⟨h % L.block, rfl⟩⟩
    have hy' : y ∈ (X.barriers (g / L.block)).flatMap CtaBarrier.Record.refs :=
      List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? hy, by simp [CtaBarrier.Record.refs]⟩
    exact ⟨y, hy1.trans hthr, Witness.of_need L (ctaBarCounted_witnessed L X (g, jW) y hW hy' hcnt)
      ⟨_, hget⟩ rfl, .inl ⟨pcx, hget⟩⟩
  · obtain ⟨-, hZ1, pcZ, mZ, hZbar⟩ :=
      ((hX.ctaBar.2 _ hc).2.1 _ (List.mem_of_getElem? hri)) (h % L.block, Z) hZm
    have hZh : Z.1 = h := hZ1.trans hthr
    have hcnt' : cnt' = none := by
      obtain ⟨_,one|full|half⟩ := Lib.recorded_bar hX hb hZbar
      · cases one.1
      · exact full.2.1
      · rw [half.2.1] at htg
        simp [BarRow.recCnt,CtaBarrier.target,CtaBarrier.warps,hb] at htg
    subst hcnt'
    have hstart := NamedBar.GenLedger.start_le_ordinal group (Finset.card_range 4)
      (by simp [CtaBarrier.warps,hb]) (by simp [CtaBarrier.target])
      ((Export.barZeroSources hp hX).protocol hX hc) hsi hti
      (by omega)
    obtain ⟨-, -, -, -, hord, -⟩ := NamedBar.record_ordinal hX hc hlast hri hsi hZm
    have hcnt : CtaBarCounted L X (g, jW) Z :=
      ⟨key, ic, hk, hic, i, .arrival 0 (h % L.block / 32) none lanes', hri,
        List.mem_map.mpr ⟨(h % L.block, Z), hZm, rfl⟩, hi,
        .inl ⟨h % L.block / 32, none, lanes', si, by rw [hkid], hsi, by rw [hkid]; exact hgi⟩⟩
    have hy' : Z ∈ (X.barriers (g / L.block)).flatMap CtaBarrier.Record.refs :=
      List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? hri,
        List.mem_map.mpr ⟨(h % L.block, Z), hZm, rfl⟩⟩
    refine ⟨Z, hZh, Witness.of_need L (ctaBarCounted_witnessed L X (g, jW) Z hW hy' hcnt)
      ⟨_, hZbar⟩ rfl, .inr ⟨pcZ, mZ, hZbar, ?_⟩⟩
    simp only at hord
    omega

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.Publish -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

theorem participant {Q L m} (hp : Pre Q L m) (g : Nat) :
    (g%L.block)/32 ∈ Finset.range (CtaBarrier.warps L.block) := by
  simp only [Finset.mem_range,CtaBarrier.warps,hp.block]
  omega

theorem sources {Q L m X} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) :
    NamedBar.Sources L X none (Finset.range (CtaBarrier.warps L.block)) 1 :=
  fun _ _ _ ⟨_,he⟩ _ => ⟨participant hp _,(Lib.publication_kind hX hp.block he).1⟩

theorem shape {Q L m} (hp : Pre Q L m) :
    NamedBar.Shape L none (Finset.range (CtaBarrier.warps L.block)) 1 := by
  refine ⟨by simp [CtaBarrier.warps,hp.block],?_,?_,by decide⟩
  · rw [Finset.card_range]; rfl
  · intro w h
    simpa [CtaBarrier.warps,hp.block] using h

/-- Every write of either publication in the prologue happens before every
later worker read of the same CTA. Later writes to these addresses require a
separate reuse argument. -/
theorem publish_before_read {Q L m X g h j k p r a b bs data}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (store : X.get (g,j) = some ⟨p,.wr a bs⟩) (pub : p=570 ∨ p=571)
    (read : X.get (h,k) = some ⟨r,.rd b data⟩) (worker : r=2340 ∨ r=2345 ∨ r=2423)
    (cta : g/L.block = h/L.block) : baseCausality L X (g,j) (h,k) := by
  have hand := BarOrder.Handoff.of_bar_upTo hX (sources hp hX) (shape hp) (syncs := fun _ => True)
    (fun _ _ _ _ _ _ he => (Lib.publication_kind hX hp.block he).2) 1
    (fun _ _ _ ⟨_,_,he⟩ => Export.publication_exit hp hX he)
  have zero : Export.publishedAt p = some 0 := by rcases pub with rfl|rfl <;> rfl
  have writer := Export.publication_store hp hX store zero
  have reader := Export.publication_read hp hX read worker
  apply hand g h j k
    ⟨⟨V5.Frame.lt_of_get hX store,V5.Frame.lt_of_get hX read,cta⟩,participant hp g,trivial⟩
    (List.getElem?_eq_some_iff.mp read).1
  change ((X.tr g).take (j+1)).countP _ < min (((X.tr h).take k).countP _) 1
  rw [List.take_add_one,show (X.tr g)[j]? = _ from store,List.countP_append,writer]
  change 0 < min (((X.tr h).take k).countP (Execution.isBarId 1)) 1
  omega

/-- A first-round read precedes a reuse unless the reader's exit itself witnessed
the release of the reuser's second synchronization. The exceptional case exposes
the actual release and exit events for the final-barrier cycle argument. -/
theorem read_before_reuse_or_exit {Q L m X g h j k p r a b bs data}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (read : X.get (g,j) = some ⟨r,.rd a data⟩)
    (first : ((X.tr g).take j).countP (Execution.isBarId 1) = 1)
    (store : X.get (h,k) = some ⟨p,.wr b bs⟩) (reuse : p=2250 ∨ p=2848)
    (cta : g/L.block = h/L.block) :
    baseCausality L X (g,j) (h,k) ∨
      ∃ v u pc pc', u<k ∧ X.get (g,v)=some ⟨pc,.exit⟩ ∧
        X.get (h,u)=some ⟨pc',.bar 1 none .sync⟩ ∧
        ((X.tr h).take u).countP (Execution.isBarId 1)=1 ∧
        Witness L X (.thread (g,v)) (h,u) := by
  have phase : 2 ≤ ((X.tr h).take k).countP (Execution.isBarId 1) := by
    rcases reuse with rfl|rfl
    · exact (Export.publication_store hp hX store (phase := 2) rfl).ge
    · have := Export.publication_store hp hX store (phase := 3) rfl
      omega
  obtain ⟨u,pc,cnt,md,uk,sync,ord⟩ := BarOrder.nth_bar (q := 1) phase
  obtain ⟨rfl,rfl⟩ := Lib.publication_kind hX hp.block sync
  have len : k < (X.tr h).length := (List.getElem?_eq_some_iff.mp store).1
  have passed : u+1<(X.tr h).length := by omega
  have same : SameCta L g h := ⟨V5.Frame.lt_of_get hX read,V5.Frame.lt_of_get hX store,cta⟩
  rcases (sources hp hX).arrival_or_exit hX (shape hp) (f := (h,u)) sync passed cta
    (participant hp g) with ⟨i,pc',mode,arr,idx⟩ | ⟨⟨_,v⟩,pc',rfl,ex,wit⟩
  · left
    refine (sources hp hX).arrive_sync_baseCausality hX (shape hp) same arr sync
      passed idx ?_ uk len
    by_contra! le
    have bound := BarOrder.Handoff.countP_take_succ_ge (e := j) arr
      (by rfl : Execution.isBarId 1 ⟨pc',.bar 1 none mode⟩ = true) le
    rw [List.take_add_one,show (X.tr g)[j]? = _ from read,List.countP_append,first] at bound
    change ((X.tr g).take i).countP (Execution.isBarId 1) + 1 ≤ 1+0 at bound
    change ((X.tr g).take i).countP _ = ((X.tr h).take u).countP _ at idx
    omega
  · exact .inr ⟨v,u,pc',pc,uk,ex,sync,ord,wit⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.Reuse -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem exclude_exit {Q L m X g h v u pc pc'} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (exit : X.get (g,v)=some ⟨pc,.exit⟩)
    (bar : X.get (h,u)=some ⟨pc',.bar 1 none .sync⟩) (exitW : Witness L X (.thread (g,v)) (h,u))
    (cta : g/L.block=h/L.block) : False := by
  obtain ⟨w,pw,wv,last,ord⟩ := Export.exit_final_bar hp hX exit
  have vlen : v<(X.tr g).length := (List.getElem?_eq_some_iff.mp exit).1
  obtain ⟨⟨z,l⟩,eq,wit,ev⟩ := final_witness hp hX last (by omega) ord (h := h) cta.symm
  change z=h at eq
  subst z
  have before : TraceBefore X (h,u) (h,l) := by
    refine ⟨rfl,?_,?_⟩
    · rcases ev with ⟨lastpc,ex⟩|⟨lastpc,mode,sync,hord⟩
      · have length := Execution.exit_last hX (V5.Frame.lt_of_get hX ex) ex
        have lo : u<(X.tr h).length := (List.getElem?_eq_some_iff.mp bar).1
        have ne : u≠l := by rintro rfl; rw [ex] at bar; cases bar
        omega
      · obtain ⟨md,_⟩ := Lib.recorded_bar hX hp.block sync
        subst mode
        exact Export.final_after_b1 hp hX sync hord bar
    · rcases ev with ⟨_,ex⟩|⟨_,_,sync,_⟩
      · exact (List.getElem?_eq_some_iff.mp ex).1
      · exact (List.getElem?_eq_some_iff.mp sync).1
  exact hX.no_exit_cycle exitW ⟨_,false,bar,rfl⟩ before wit ⟨_,false,last,rfl⟩
    ⟨rfl,wv,vlen⟩

/-- Every passed publication barrier counts the corresponding arrival of every
lane in its CTA. An exit counted instead would cycle through the final rendezvous. -/
theorem member_sync {Q L m X g h j pc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (sync : X.get (h,j)=some ⟨pc,.bar 1 none .sync⟩)
    (pass : j+1<(X.tr h).length) (cta : g/L.block=h/L.block) :
    ∃ u p, X.get (g,u)=some ⟨p,.bar 1 none .sync⟩ ∧
      ((X.tr g).take u).countP (Execution.isBarId 1) =
        ((X.tr h).take j).countP (Execution.isBarId 1) := by
  rcases (sources hp hX).arrival_or_exit hX (shape hp) (f := (h,j)) sync pass cta
    (participant hp g) with ⟨u,p,md,ev,ord⟩|⟨⟨_,v⟩,_,rfl,ex,wit⟩
  · obtain ⟨_,rfl⟩ := Lib.publication_kind hX hp.block ev
    exact ⟨u,p,ev,ord⟩
  · exact (exclude_exit hp hX ex sync wit cta).elim

/-- Barrier 1 orders every publication generation, including the Epilogue's
exit word before the workers' second dispatch read. -/
theorem publication_handoff {Q L m X} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) :
    BarOrder.Handoff L X (SameCta L)
      (fun i => ((X.tr i.1).take (i.2+1)).countP (Execution.isBarId 1))
      (fun i => ((X.tr i.1).take i.2).countP (Execution.isBarId 1)) := by
  have hand := BarOrder.Handoff.of_bar_exits hX (sources hp hX) (shape hp) (syncs := fun _ => True)
    (fun _ _ _ _ _ _ ev => (Lib.publication_kind hX hp.block ev).2) (by
      rintro ⟨h,j⟩ pc cnt g sync pass cta _ _
      have eq := (Lib.publication_kind hX hp.block sync).1
      subst cnt
      obtain ⟨u,p,get,ord⟩ := member_sync hp hX sync pass cta
      exact ⟨u,p,.sync,get,ord⟩)
  exact fun g h u j same => hand g h u j ⟨same,participant hp g,trivial⟩

/-- A first-round worker read precedes both possible reuses in its CTA. -/
theorem first_read_before_reuse {Q L m X g h j k p r a b bs data}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (read : X.get (g,j)=some ⟨r,.rd a data⟩)
    (first : ((X.tr g).take j).countP (Execution.isBarId 1)=1)
    (store : X.get (h,k)=some ⟨p,.wr b bs⟩) (reuse : p=2250 ∨ p=2848)
    (cta : g/L.block=h/L.block) : baseCausality L X (g,j) (h,k) := by
  obtain done|⟨_,_,_,_,_,exit,bar,_,wit⟩ :=
    read_before_reuse_or_exit hp hX read first store reuse cta
  · exact done
  · exact (exclude_exit hp hX exit bar wit cta).elim

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.ReadRound -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX PTX.Proof PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

/-- The preceding barrier generation of a worker read must also have
arrived on lane zero. This bounds dispatch before interpreting the role byte. -/
theorem read_round {Q L m X g k pc a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨pc,.rd a bs⟩)
    (site : pc=2340 ∨ pc=2345 ∨ pc=2423) :
    let n := ((X.tr g).take k).countP (Execution.isBarId 1)
    n=1 ∨ (n=4 ∧ ∃ v, X.get (g/L.block*L.block,v)=some ⟨2849,.bar 1 none .sync⟩) := by
  let n := ((X.tr g).take k).countP (Execution.isBarId 1)
  have phase : n%3=1 := Export.publication_read hp hX he site
  have prev : n-1<n := by omega
  obtain ⟨j,p,cnt,md,jk,bar,ord⟩ := BarOrder.nth_bar (X := X) (id := 1) (g := g) (f := k) prev
  obtain ⟨rfl,rfl⟩ := Lib.publication_kind hX hp.block bar
  have len : k<(X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have cta : g/L.block*L.block/L.block=g/L.block := Nat.mul_div_cancel _ (by rw [hp.block]; decide)
  obtain ⟨v,r,sync,idx⟩ := member_sync hp hX bar (by omega) cta
  have sites := Export.data_sync hp hX sync (by rw [Nat.mul_mod_left]; decide)
  rw [idx,ord] at sites
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at sites
  change n=1 ∨ (n=4 ∧ _)
  rcases sites with ⟨_,a⟩|⟨_,a⟩|⟨_,a⟩|⟨rfl,a⟩
  · exact .inl (by omega)
  · omega
  · omega
  · exact .inr ⟨by omega,v,sync⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.QueryFence -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX PTX.Proof
open PTX.V5.Core (exists_nth eq_of_count_eq countP_take_mono countP_take_le_length nthEv
  countP_take_succ nthEv_unique exists_nthEv nthEv_spec nthEv_eq nthEv_lt_iff nthEv_spec_of_get
  nthEv_lt)

private abbrev phase_QueryFence (X : Execution) (g k : Nat)
    := ((X.tr g).take k).countP (Execution.isBarId 1)

private theorem phase_mono {X g i j} (h : i ≤ j)
    : phase_QueryFence X g i ≤ phase_QueryFence X g j :=
  (List.take_sublist_take_left h).countP_le

/-- A lane that passed a barrier-one rendezvous finds every lane of its CTA at the first
barrier-one rendezvous with the barrier-one count zero before it. -/
theorem first_arrival {Q L m X g h f} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (len : f<(X.tr h).length)
    (late : 1 ≤ ((X.tr h).take f).countP (Execution.isBarId 1))
    (cta : g/L.block=h/L.block) :
    ∃ u p, X.get (g,u)=some ⟨p,.bar 1 none .sync⟩ ∧
      ((X.tr g).take u).countP (Execution.isBarId 1)=0 := by
  obtain ⟨j,ev,get,hit,zero⟩ := CtaBarrier.countP_index (xs := (X.tr h).take f)
    (p := Execution.isBarId 1) (n := 0) late
  have jf : j<f := by
    by_contra bad
    have : ((X.tr h).take f).length ≤ j := by simp [List.length_take]; omega
    have := (List.getElem?_eq_some_iff.mp get).1
    omega
  have get' : X.get (h,j)=some ev := by
    change (X.tr h)[j]?=some ev
    rw [List.getElem?_take_of_lt jf] at get
    exact get
  obtain ⟨pc',kind⟩ := ev
  cases kind with
  | bar id cnt mode =>
    simp only [Execution.isBarId,beq_iff_eq] at hit
    subst hit
    obtain ⟨rfl,rfl⟩ := Lib.publication_kind hX hp.block get'
    have zero' : phase_QueryFence X h j=0 := by
      change ((X.tr h).take j).countP _=0
      rw [List.take_take,min_eq_left jf.le] at zero
      exact zero
    obtain ⟨u,p,get_g,order⟩ := member_sync hp hX get' (by omega) cta
    exact ⟨u,p,get_g,order.trans zero'⟩
  | _ => simp [Execution.isBarId] at hit

/-- **A query store precedes the issue of every MMA of its CTA** at every shared byte of the
CTA: its lane's proxy fence follows it before the releasing barrier, and the MMA lane has
crossed that barrier. -/
theorem query_proxy {Q L m X g k h f pc dst s acc mask a bs l} {i : Fin 8} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (store : X.get (g,k)=some ⟨526+6*i.val,.wr a bs⟩) (lane : g%L.block<128)
    (mma : X.get (h,f)=some ⟨pc,.tc (.mma dst s acc mask)⟩) (range : 2462≤pc ∧ pc≤2553)
    (cta : g/L.block=h/L.block) (space : l.space=.shared) (own : l.cta=g/L.block) :
    ProxyBefore L X (g,k) (h,f) l := by
  have hg := V5.Frame.lt_of_get hX store
  have hh := V5.Frame.lt_of_get hX mma
  have flen : f<(X.tr h).length := (List.getElem?_eq_some_iff.mp mma).1
  have late : 2 ≤ phase_QueryFence X h f :=
    Export.after_initialization hp hX mma (fun _ => nofun)
      (by simp only [Export.afterInit]; simp; omega)
  have zero : phase_QueryFence X g k=0 := Export.publication_store hp hX store (by
    obtain ⟨i,hi⟩ := i
    interval_cases i <;> rfl)
  obtain ⟨u,p,sync,pu⟩ := first_arrival (g := g) hp hX flen
      (by change 1 ≤ phase_QueryFence X h f; omega) cta
  have pu' : phase_QueryFence X g u=0 := pu
  have lo : p=573 := Export.first_barrier_pc hp hX sync pu lane
  subst lo
  obtain ⟨uf,four,fence,between⟩ := Prologue.Export.published_fence hp hX sync
  have ulen : u<(X.tr g).length := (List.getElem?_eq_some_iff.mp sync).1
  have ordered : k<u := by
    by_contra after
    have diff : k≠u := by
      rintro rfl
      have same := congrArg Event.pc (Option.some.inj (store.symm.trans sync))
      simp only at same
      have := i.isLt
      omega
    have mono : phase_QueryFence X g (u+1) ≤ phase_QueryFence X g k := phase_mono (by omega)
    have step : phase_QueryFence X g (u+1)=phase_QueryFence X g u+1 := by
      unfold phase_QueryFence
      rw [List.take_add_one,show (X.tr g)[u]?=_ from sync,List.countP_append]
      simp [Execution.isBarId]
    omega
  have before : k<uf := by
    by_contra inside
    have ne : k≠uf := by
      rintro rfl
      have same := congrArg Event.pc (Option.some.inj (store.symm.trans fence))
      simp only at same
      have := i.isLt
      omega
    obtain ⟨ev,gev,pcs⟩ := between k (by omega) ordered
    have same := congrArg Event.pc (Option.some.inj (store.symm.trans gev))
    simp only at same pcs
    have := i.isLt
    omega
  have flen' : uf<(X.tr g).length := (List.getElem?_eq_some_iff.mp fence).1
  have quiet : phase_QueryFence X g (uf+1)=0 := by
    have : phase_QueryFence X g (uf+1) ≤ phase_QueryFence X g u := phase_mono (by omega)
    omega
  refine ⟨(g,uf),_,_,⟨_,fence⟩,hg,⟨space,own⟩,⟨hg,hh,by simp only; rw [cta]⟩,?_,?_⟩
  · exact .single (.inl (po_of_not_access rfl before flen' (by rw [fence]; rfl)))
  · refine publication_handoff hp hX g h uf f ⟨hg,hh,cta⟩ flen ?_
    change phase_QueryFence X g (uf+1) < phase_QueryFence X h f
    omega

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.Visible -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX.V5.Core (b32)
open PTX PTX.Proof PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem publisher_arrived {Q L m X g k p a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨p,.rd a bs⟩)
    (site : p=2340 ∨ p=2345 ∨ p=2423) :
    ∃ v, X.get (g/L.block*L.block,v)=some ⟨573,.bar 1 none .sync⟩ := by
  have phase := Export.publication_read hp hX he site
  obtain ⟨j,q,cnt,md,jk,bar,ord⟩ := BarOrder.nth_bar (X := X) (id := 1) (g := g) (f := k) (q :=
      0) (by omega)
  obtain ⟨rfl,rfl⟩ := Lib.publication_kind hX hp.block bar
  have len : k<(X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have cta : g/L.block*L.block/L.block=g/L.block := Nat.mul_div_cancel _ (by rw [hp.block]; decide)
  obtain ⟨u,pc,ev,idx⟩ := member_sync hp hX bar (by omega) cta
  have actual := Export.first_data_sync hp hX ev (by rw [Nat.mul_mod_left]; decide) (idx.trans ord)
  exact ⟨u,actual ▸ ev⟩

/-- Each observed worker read has a same-CTA store for both count words, with
the complete launch-dependent payload and a causality edge into the read. -/
theorem visible_pair {Q L m X g k p a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨p,.rd a bs⟩)
    (site : p=2340 ∨ p=2345 ∨ p=2423) (j : Fin 2) :
    ∃ u, X.get (g/L.block*L.block,u)=some ⟨571,.wr
      (Lib.wordAcc ⟨.shared,g/L.block,L.sharedBase+212992+4*j.val⟩ j.val)
      (b32 (if j=0 then Iface.preloadCount Q L (g/L.block) else
        Lib.blocksOf Q L (g/L.block))).toBytes⟩ ∧
      baseCausality L X (g/L.block*L.block,u) (g,k) := by
  obtain ⟨v,sync⟩ := publisher_arrived hp hX he site
  obtain ⟨u,_,store⟩ := Prologue.Export.published_pair hp hX sync j
  have cta : g/L.block*L.block/L.block=g/L.block := Nat.mul_div_cancel _ (by rw [hp.block]; decide)
  have order := publish_before_read hp hX store (.inr rfl) he site cta
  rw [cta] at store
  exact ⟨u,store,order⟩

/-- The first role word is visible before every dispatch or count-pair read. -/
theorem visible_role {Q L m X g k p a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨p,.rd a bs⟩)
    (site : p=2340 ∨ p=2345 ∨ p=2423) :
    ∃ u, X.get (g/L.block*L.block,u)=some ⟨570,.wr
      (Lib.wordAcc ⟨.shared,g/L.block,L.sharedBase+213336⟩) (b32 16777730).toBytes⟩ ∧
      baseCausality L X (g/L.block*L.block,u) (g,k) := by
  obtain ⟨v,sync⟩ := publisher_arrived hp hX he site
  obtain ⟨u,acc,bytes,_,store⟩ := Prologue.Export.published_role hp hX sync
  have cta : g/L.block*L.block/L.block=g/L.block := Nat.mul_div_cancel _ (by rw [hp.block]; decide)
  have order := publish_before_read hp hX store (.inl rfl) he site cta
  obtain ⟨loc,val⟩ := Lib.role_word hp hX store (.inl ⟨rfl,rfl⟩)
  rw [loc,val,cta] at store
  exact ⟨u,store,order⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.BaseFence -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX PTX.Proof

/-- **A lane past the first release has a fence of its CTA before it**: the proxy fence of the
CTA's first thread (`pc 569`, after two barrier-zero events) reaches every event after a
barrier-one rendezvous through barrier one's first instance. -/
theorem fence_after_release {Q L m X h f} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hh : h<L.threads)
    (flen : f<(X.tr h).length)
    (late : 1 ≤ ((X.tr h).take f).countP (Execution.isBarId 1)) :
    ∃ g0 uf, g0/L.block=h/L.block ∧ g0<L.threads ∧
      X.get (g0,uf)=some ⟨569,.fenceProxy (.async (some (.shared .cta))) none⟩ ∧
      2 ≤ ((X.tr g0).take uf).countP (Execution.isBarId 0) ∧
      baseCausality L X (g0,uf) (h,f) := by
  have hb : 0<L.block := by have := hp.block; omega
  obtain ⟨g0,hg0⟩ : ∃ g0, g0=h/L.block*L.block := ⟨_,rfl⟩
  have cta : g0/L.block=h/L.block := by rw [hg0]; exact Nat.mul_div_cancel _ hb
  have hg : g0<L.threads := hg0 ▸ lt_of_le_of_lt (Nat.div_mul_le_self h L.block) hh
  obtain ⟨u,p,sync,pu⟩ := first_arrival (g := g0) hp hX flen late cta
  have lo : p=573 := Export.first_barrier_pc hp hX sync pu (by
    rw [hg0,Nat.mul_mod_left]; omega)
  subst lo
  obtain ⟨uf,four,fence,between⟩ := Prologue.Export.published_fence hp hX sync
  have quiet : ((X.tr g0).take (uf+1)).countP (Execution.isBarId 1)=0 := by
    have : ((X.tr g0).take (uf+1)).countP (Execution.isBarId 1) ≤
        ((X.tr g0).take u).countP (Execution.isBarId 1) :=
      (List.take_sublist_take_left (by omega)).countP_le
    omega
  refine ⟨g0,uf,cta,hg,fence,Export.fence_late hp hX fence,?_⟩
  exact publication_handoff hp hX g0 h uf f ⟨hg,hh,cta⟩ flen (by
    change ((X.tr g0).take (uf+1)).countP (Execution.isBarId 1) <
      ((X.tr h).take f).countP (Execution.isBarId 1)
    omega)

/-- **Every tensor-copy issue has a proxy fence of its CTA before it**, after two barrier-zero
events of the fence's thread: the preload's own fence, or the first thread's fence the loader
reaches through barrier one. -/
theorem copy_fence {Q L m X h j pc a sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (h,j)=some ⟨pc,.tensorIssue a sp⟩) :
    ∃ f jf, f/L.block=h/L.block ∧ f<L.threads ∧
      (∃ pcf, X.get (f,jf)=some ⟨pcf,.fenceProxy (.async (some (.shared .cta))) none⟩) ∧
      2 ≤ ((X.tr f).take jf).countP (Execution.isBarId 0) ∧ baseCausality L X (f,jf) (h,j) := by
  have hh := V5.Frame.lt_of_get hX he
  have jlen : j<(X.tr h).length := (List.getElem?_eq_some_iff.mp he).1
  rcases Lib.tensor_issue_site hX he with pre|wk
  · obtain ⟨uf,lt,fence⟩ := Prologue.Export.preload_fence hp hX he (by simp) (by
      change 180<pc
      simp only [Lib.preloadPcs,List.mem_cons,List.not_mem_nil,or_false] at pre
      omega) (by
      change pc<574
      simp only [Lib.preloadPcs,List.mem_cons,List.not_mem_nil,or_false] at pre
      omega)
    refine ⟨h,uf,rfl,hh,⟨_,fence⟩,Export.fence_late hp hX fence,?_⟩
    exact .single (.inl (po_of_source_not_access rfl lt jlen (by rw [fence]; rfl)))
  · have range : 2374 ≤ pc ∧ pc ≤ 2412 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at wk
      omega
    have late : 2 ≤ ((X.tr h).take j).countP (Execution.isBarId 1) :=
      Export.after_initialization hp hX he (by simp) (by
        simp only [Export.afterInit]
        simp
        omega)
    obtain ⟨g0,uf,cta,hg,fence,two,order⟩ := fence_after_release hp hX hh jlen (by omega)
    exact ⟨g0,uf,cta,hg,⟨_,fence⟩,two,order⟩

/-- **An early thread access precedes an event the CTA's fence reaches**: an access of a thread
with at most one barrier-zero event up to it, before the issue of a copy, at a shared byte of
its CTA. -/
theorem early_proxy {Q L m X g k h j l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hg : g<L.threads) (hh : h<L.threads)
    (cta : g/L.block=h/L.block) (early : ((X.tr g).take (k+1)).countP (Execution.isBarId 0) ≤ 1)
    {f jf} (fcta : f/L.block=h/L.block) (flt : f<L.threads)
    (fence : ∃ pcf, X.get (f,jf)=some ⟨pcf,.fenceProxy (.async (some (.shared .cta))) none⟩)
    (two : 2 ≤ ((X.tr f).take jf).countP (Execution.isBarId 0))
    (order : baseCausality L X (f,jf) (h,j))
    (space : l.space=.shared) (own : l.cta=g/L.block) (flen : jf<(X.tr f).length) :
    ProxyBefore L X (g,k) (h,j) l := by
  obtain ⟨pcf,get⟩ := fence
  refine ⟨(f,jf),_,_,⟨pcf,get⟩,flt,⟨space,?_⟩,⟨flt,hh,by simp only; rw [fcta]⟩,?_,order⟩
  · simp only
    rw [own,cta,fcta]
  · exact Export.startup_before hp hX ⟨hg,flt,cta.trans fcta.symm⟩ flen (by omega) early

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.Writers -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX PTX.Proof

private theorem site_cases {L m X g k pc a bs} (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g,k)=some ⟨pc,.wr a bs⟩) (space : a.loc.space=.shared) :
    pc=11 ∨ (∃ i : Fin 8, pc=526+6*i.val) ∨ pc=570 ∨ pc=571 ∨ pc=2250 ∨ pc=2848 := by
  have hit := Lib.shared_write_site hX he space
  revert hit
  unfold Lib.sharedStores
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  all_goals decide

/-- **Every thread write of the shared window is at one of six sites**, each in its own
region: the base word (the allocation store), the query tile, the count pair and scratch words,
the dispatch word. The byte `x` is a byte of the write in absolute address. -/
theorem writer_at {Q L m X g k pc a bs x} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨pc,.wr a bs⟩)
    (space : a.loc.space=.shared) (lo : a.loc.addr ≤ x) (hi : x < a.loc.addr+a.size) :
    L.sharedBase ≤ x ∧ ((x-L.sharedBase < 4 ∧ pc = 11) ∨
      (196608 ≤ x-L.sharedBase ∧ x-L.sharedBase < 212992 ∧ ∃ i : Fin 8, pc=526+6*i.val) ∨
      (212992 ≤ x-L.sharedBase ∧ x-L.sharedBase < 213008 ∧ (pc=571 ∨ pc=2250)) ∨
      (213336 ≤ x-L.sharedBase ∧ x-L.sharedBase < 213340 ∧ (pc=570 ∨ pc=2848))) := by
  rcases site_cases hX he space with rfl|⟨i,rfl⟩|rfl|rfl|rfl|rfl
  · obtain ⟨loc,size⟩ := Startup.Export.alloc_write hp hX he
    rw [loc] at lo
    rw [loc,size] at hi
    dsimp only at hi lo
    exact ⟨by omega,.inl ⟨by omega,rfl⟩⟩
  · obtain ⟨_,_,lowest,end'⟩ := Prologue.Export.query_store hp hX i he
    exact ⟨by omega,.inr (.inl ⟨by omega,by omega,i,rfl⟩)⟩
  · obtain ⟨acc,_⟩ := Lib.role_word hp hX he (.inl ⟨rfl,rfl⟩)
    rw [acc] at lo hi
    change L.sharedBase+213336 ≤ _ at lo
    change _ < L.sharedBase+213336+4 at hi
    exact ⟨by omega,.inr (.inr (.inr ⟨by omega,by omega,.inl rfl⟩))⟩
  · obtain ⟨j,_,size,loc,_⟩ := Prologue.Export.pair_bytes hp hX he
    rw [loc] at lo
    rw [loc,size] at hi
    dsimp only at hi lo
    have := j.isLt
    exact ⟨by omega,.inr (.inr (.inl ⟨by omega,by omega,.inl rfl⟩))⟩
  · obtain ⟨loc,size⟩ := Softmax.Export.scratch_store hp hX he
    rw [loc] at lo
    rw [loc,size] at hi
    dsimp only at hi lo
    have := Nat.mod_lt (g%L.block/32) (by omega : 0<4)
    exact ⟨by omega,.inr (.inr (.inl ⟨by omega,by omega,.inr rfl⟩))⟩
  · obtain ⟨acc,_⟩ := Lib.role_word hp hX he (.inr ⟨rfl,rfl⟩)
    rw [acc] at lo hi
    change L.sharedBase+213336 ≤ _ at lo
    change _ < L.sharedBase+213336+4 at hi
    exact ⟨by omega,.inr (.inr (.inr ⟨by omega,by omega,.inr rfl⟩))⟩

theorem writer_region {Q L m X g k pc a bs b} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨pc,.wr a bs⟩)
    (space : a.loc.space=.shared) (lo : a.loc.addr ≤ L.sharedBase+b)
    (hi : L.sharedBase+b < a.loc.addr+a.size) :
    (b < 4 ∧ pc = 11) ∨ (196608 ≤ b ∧ b < 212992 ∧ ∃ i : Fin 8, pc=526+6*i.val) ∨
      (212992 ≤ b ∧ b < 213008 ∧ (pc=571 ∨ pc=2250)) ∨
      (213008 ≤ b ∧ b < 213340 ∧ (pc=570 ∨ pc=2848)) := by
  obtain ⟨_,h⟩ := writer_at hp hX he space lo hi
  have e : L.sharedBase+b-L.sharedBase=b := by omega
  rw [e] at h
  rcases h with h|h|h|⟨h1,h2,h3⟩
  exacts [.inl h,.inr (.inl h),.inr (.inr (.inl h)),.inr (.inr (.inr ⟨by omega,h2,h3⟩))]

/-- Thread writes covering a byte of either publication are exhausted by four sites.
The count pair has a later scratch writer, whereas the dispatch word is republished
by the epilogue. Half-open ranges include every byte of a vector element. -/
theorem publication_writers {Q L m X g k pc a bs b} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨pc,.wr a bs⟩)
    (space : a.loc.space=.shared) (lo : a.loc.addr ≤ L.sharedBase+b)
    (hi : L.sharedBase+b < a.loc.addr+a.size) :
    (212992 ≤ b → b < 213008 → pc=571 ∨ pc=2250) ∧
    (213008 ≤ b → b < 213340 → pc=570 ∨ pc=2848) := by
  rcases writer_region hp hX he space lo hi with ⟨_,_⟩|⟨_,_,_⟩|⟨_,_,h⟩|⟨_,_,h⟩
  all_goals exact ⟨fun _ _ => by omega,fun _ _ => by omega⟩

/-- Thread writes covering a byte of the query tile are query stores. -/
theorem query_writers {Q L m X g k pc a bs b} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨pc,.wr a bs⟩)
    (space : a.loc.space=.shared) (lo : a.loc.addr ≤ L.sharedBase+b)
    (hi : L.sharedBase+b < a.loc.addr+a.size) (low : 196608 ≤ b) (high : b < 212992) :
    ∃ i : Fin 8, pc=526+6*i.val := by
  rcases writer_region hp hX he space lo hi with ⟨_,_⟩|⟨_,_,h⟩|⟨_,_,_⟩|⟨_,_,_⟩
  all_goals omega

/-- No thread writes a byte of the K and V rings. -/
theorem kv_no_thread_write {Q L m X g k pc a bs b} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨pc,.wr a bs⟩)
    (space : a.loc.space=.shared) (lo : a.loc.addr ≤ L.sharedBase+b)
    (hi : L.sharedBase+b < a.loc.addr+a.size) (low : 4 ≤ b) (high : b < 196608) : False := by
  rcases writer_region hp hX he space lo hi with ⟨_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩
  all_goals omega

/-- **A write of a base word byte is the allocation's store or asynchronous.** -/
theorem base_writer {Q L m X ref a l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (w : X.Intent ref a true)
    (cov : a.Covers l) (sp : l.space=.shared) (lo : L.sharedBase ≤ l.addr)
    (hi : l.addr<L.sharedBase+4) :
    (∃ g k bs, ref=.thread (g,k) ∧ X.get (g,k)=some ⟨11,.wr a bs⟩) ∨
      ∀ g k, ref ≠ .thread (g,k) := by
  rcases Lib.write_intents hX w with ⟨⟨g,k⟩,pc,bs,rfl,get⟩|⟨_,_,_,_,_,_,rfl,_⟩
  · obtain ⟨hs,_,alo,ahi⟩ := cov
    rcases writer_region hp hX get (hs.symm.trans sp) (b := l.addr-L.sharedBase)
      (by omega) (by omega) with ⟨_,rfl⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩
    · exact .inl ⟨g,k,bs,rfl,get⟩
    all_goals omega
  · exact .inr fun _ _ h => by cases h

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.PairRead -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX.V5.Core (b32)
open PTX PTX.Proof PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

/-- A destination byte computed by an actual tensor load in this execution. -/
@[expose] def TensorByte (X : Execution) (l : Loc) : Prop :=
  ∃ i addr sp, X.TensorIssue i addr sp ∧ ∃ x y z, TensorCopy.writeLoc sp x y z=some l

/-- Outside the tensor destinations, every covering write comes from a
thread store. The result includes read-modify-write and asynchronous references. -/
theorem thread_writer {L m X ref written bytes l}
    (hX : Consistent L kernel Assumptions.all m X)
    (write : X.MemWrites ref written bytes) (cover : written.Covers l) (miss : ¬TensorByte X l) :
    ∃ i pc, ref=.thread i ∧ X.get i=some ⟨pc,.wr written bytes⟩ := by
  rcases Lib.write_kinds hX write with ok|⟨_,x,y,z,_,_,_,issue,atByte,one⟩
  · exact ok
  · exfalso
    apply miss
    obtain ⟨sp,ct,lo,hi⟩ := cover
    have same : written.loc=l := by
      cases loc : written.loc with | mk ws wc wa =>
        cases l with | mk rs rc ra =>
          rw [loc] at sp ct lo hi
          dsimp only at sp ct lo hi
          rw [sp,ct,show wa=ra by omega]
    exact ⟨_,_,_,issue,x,y,z,same ▸ atByte⟩

/-- For the first-round count read the only remaining address obligation is the
destination of a tensor load. Every thread writer, its payload and its ordering
are discharged here. The byte obligation is independent of which thread read it. -/
theorem pair_read {Q L m X g k p a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨p,.rd a bs⟩)
    (site : p=2345 ∨ p=2423) (j : Fin 2)
    (loc : a.loc=⟨.shared,g/L.block,L.sharedBase+212992+4*j.val⟩) (size : a.size=4)
    (first : ((X.tr g).take k).countP (Execution.isBarId 1)=1)
    (tile : ∀ b<a.size, ¬TensorByte X (a.loc.at b)) :
    bs=(b32 (if j=0 then Iface.preloadCount Q L (g/L.block)
      else Lib.blocksOf Q L (g/L.block))).toBytes.map some := by
  let val := (b32 (if j=0 then Iface.preloadCount Q L (g/L.block)
    else Lib.blocksOf Q L (g/L.block))).toBytes
  let dst := Lib.wordAcc ⟨.shared,g/L.block,L.sharedBase+212992+4*j.val⟩ j.val
  have valLen : val.length=4 := by rfl
  obtain ⟨u,get,ord⟩ := visible_pair hp hX he (.inr site) j
  let W (w : AsyncCopy.Ref) := ∃ i acc, w=.thread i ∧
    X.get i=some ⟨571,.wr acc val⟩ ∧ acc.loc=dst.loc
  have addr (b) : a.loc.at b=⟨.shared,g/L.block,L.sharedBase+212992+4*j.val+b⟩ := by rw [loc]; rfl
  have mem : X.MemReads (.thread (g,k)) a bs := .inl ⟨p,he⟩
  refine read_of_writers hX mem W val (valLen.trans size.symm) ?_ ?_ ?_
  · intro b hb
    refine ⟨_,dst,val,⟨_,dst,rfl,get,rfl⟩,.inl ⟨_,get⟩,?_,.direct (.inl ord)⟩
    rw [addr]
    exact ⟨rfl,rfl,Nat.le_add_right ..,Nat.add_lt_add_left (show b<4 by omega) _⟩
  · rintro b _ _ written bytes ⟨i,acc,rfl,pub,wl⟩ write _
    rcases write with ⟨_,h⟩|⟨_,_,h⟩ <;> rw [pub] at h
    · obtain ⟨_,eq⟩ := Event.mk.inj (Option.some.inj h)
      obtain ⟨rfl,rfl⟩ := Kind.wr.inj eq
      rw [wbyte,addr,wl]
      simp [dst,Lib.wordAcc]
    · cases h
  · intro b hb ref written bytes write cover
    obtain ⟨⟨h,v⟩,q,rfl,store⟩ := thread_writer hX write cover (tile b hb)
    rw [addr] at cover
    obtain ⟨space,cta,lo,hi⟩ := cover
    dsimp only at space cta lo hi
    have off := j.isLt
    rw [size] at hb
    have sites := (publication_writers (b := 212992+4*j.val+b) hp hX store space.symm
      (by omega) (by omega)).1 (by omega) (by omega)
    rcases sites with rfl|rfl
    · obtain ⟨jj,tag,sz,wl,word⟩ := Prologue.Export.pair_bytes hp hX store
      rw [wl] at cta lo hi
      rw [sz] at hi
      dsimp only at cta lo hi
      have : jj=j := Fin.ext (by omega)
      subst jj
      left
      refine ⟨_,written,rfl,?_,?_⟩
      · rw [word,←cta] at store
        exact store
      · rw [wl,←cta]; rfl
    · right
      have wl := (Softmax.Export.scratch_store hp hX store).1
      rw [wl] at cta
      exact .direct (.inl (first_read_before_reuse hp hX he first store (.inl rfl) cta))

/-- The first-round count read obtains its launch word when tensor destinations
miss the eight published bytes. The MMA read always returns the block count. -/
theorem worker_pair {Q L m X g k p a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨p,.rd a bs⟩)
    (site : p=2345 ∨ p=2423) (first : ((X.tr g).take k).countP (Execution.isBarId 1)=1)
    (tiles : ∀ o<8, ¬TensorByte X ⟨.shared,g/L.block,L.sharedBase+212992+o⟩) :
    ∃ j : Fin 2, (p=2423 → j=1) ∧ a.loc=⟨.shared,g/L.block,L.sharedBase+212992+4*j.val⟩ ∧
      bs=(b32 (if j=0 then Iface.preloadCount Q L (g/L.block)
        else Lib.blocksOf Q L (g/L.block))).toBytes.map some := by
  obtain ⟨j,second,loc,size⟩ := Export.pair_address hp hX he site
  refine ⟨j,second,loc,pair_read hp hX he site j loc size first ?_⟩
  intro b hb
  have small : 4*j.val+b<8 := by have := j.isLt; omega
  simpa only [loc,Loc.at,Nat.add_assoc] using tiles _ small

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.RoleRead -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX.V5.Core (b32)
open PTX PTX.Proof

/-- The first dispatch reads its warp's byte from the initial role word.
All same-value publishers are allowed as reads-from sources. -/
theorem first_role_byte {Q L m X g k a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨2340,.rd a bs⟩)
    (first : ((X.tr g).take k).countP (Execution.isBarId 1)=1)
    (tile : ¬TensorByte X a.loc) :
    bs.length=1 ∧ bs[0]?=some ((b32 16777730).toBytes[g%L.block/32-4]?) := by
  obtain ⟨low,high,size,loc⟩ := Dispatch.Export.role_address hp hX he
  let j := g%L.block/32-4
  let l : Loc := ⟨.shared,g/L.block,L.sharedBase+213336+j⟩
  have at0 : a.loc.at 0=l := by rw [loc]; rfl
  have miss : ¬TensorByte X (a.loc.at 0) := by simpa [Loc.at] using tile
  have mem : X.MemReads (.thread (g,k)) a bs := .inl ⟨_,he⟩
  refine ⟨((hX.rf _ _ _ mem).1.trans size),?_⟩
  let W (w : AsyncCopy.Ref) := ∃ h v dst bytes, w=.thread (h,v) ∧
    X.get (h,v)=some ⟨570,.wr dst bytes⟩
  apply read_byte_of_writers hX mem (by omega : 0<a.size) W
  · obtain ⟨v,pub,ord⟩ := visible_role hp hX he (.inl rfl)
    refine ⟨_,_,_,⟨_,_,_,_,rfl,pub⟩,.inl ⟨_,pub⟩,?_,.direct (.inl ord)⟩
    rw [at0]
    exact ⟨rfl,rfl,Nat.le_add_right ..,Nat.add_lt_add_left (show j<4 by dsimp [j]; omega) _⟩
  · rintro _ dst bytes ⟨h,v,a',b',rfl,pub⟩ write cover
    rcases write with ⟨_,act⟩|⟨_,_,act⟩ <;> rw [pub] at act
    · obtain ⟨_,knd⟩ := Event.mk.inj (Option.some.inj act)
      obtain ⟨rfl,rfl⟩ := Kind.wr.inj knd
      obtain ⟨addr,data⟩ := Lib.role_word hp hX pub (.inl ⟨rfl,rfl⟩)
      rw [wbyte,addr,data,at0]
      simp [Lib.wordAcc,l,j]
    · cases act
  · intro w dst bytes write cover
    obtain ⟨⟨h,v⟩,pc,rfl,store⟩ := thread_writer hX write cover miss
    rw [at0] at cover
    obtain ⟨space,cta,lo,hi⟩ := cover
    change Space.shared=dst.loc.space at space
    change g/L.block=dst.loc.cta at cta
    dsimp only [l] at lo hi
    have sites := (publication_writers hp hX store space.symm (by omega :
      dst.loc.addr≤L.sharedBase+(213336+j)) (by omega)).2 (by omega) (by dsimp [j]; omega)
    rcases sites with rfl|rfl
    · exact .inl ⟨_,_,_,_,rfl,store⟩
    · obtain ⟨dstEq,_⟩ := Lib.role_word hp hX store (.inr ⟨rfl,rfl⟩)
      rw [dstEq] at cta
      exact .inr (.direct (.inl (first_read_before_reuse hp hX he first store (.inr rfl) cta)))

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.TileWriters -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX PTX.Kernels.InklingRelDecode.Proof.Lib

/-- All twenty tensor load sites select the launch's KV descriptor. -/
theorem tensor_map {Q L m X g k pc addr sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g,k)=some ⟨pc,.tensorIssue addr sp⟩) :
    (⟨sp.outer,sp.descriptor⟩ : (n : Nat) × TensorDescriptor.Descriptor n) =
      ⟨1,mapKv Q.kvBase Q.slotStride Q.rows Q.kvClass⟩ := by
  rcases tensor_issue_site hX he with preload|worker
  · exact (Prologue.Export.preload_map hp hX he preload).1
  · exact (Loader.Export.copy_map hp hX he worker).1

/-- A tensor byte in either publication region would have to originate
from one of the twelve preload sites. This includes all CTAs and map addresses. -/
theorem preload_writer {Q L m X l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (write : TensorByte X l)
    (lo : L.sharedBase+196608≤l.addr) (hi : l.addr<L.sharedBase+213340) :
    ∃ g k pc addr sp x y z, X.get (g,k)=some ⟨pc,.tensorIssue addr sp⟩ ∧ pc ∈ preloadPcs ∧
      TensorCopy.writeLoc sp x y z=some l := by
  obtain ⟨⟨g,k⟩,addr,sp,⟨pc,event⟩,x,y,z,byte⟩ := write
  rcases tensor_issue_site hX event with pro|worker
  · exact ⟨g,k,pc,addr,sp,x,y,z,event,pro,byte⟩
  · have miss := Loader.Export.copy_byte hp hX event worker byte
    omega

/-- Tensor-copy destinations of every CTA miss both shared publications. -/
theorem outside_tiles {Q L m X l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (lo : L.sharedBase+196608≤l.addr) (hi : l.addr<L.sharedBase+213340) : ¬TensorByte X l := by
  intro write
  obtain ⟨_,_,_,_,_,_,_,_,event,site,byte⟩ := preload_writer hp hX write lo hi
  have miss := (Prologue.Export.preload_byte hp hX event site byte).2
  omega

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.RoleVersions -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX.V5.Core (b32)
open PTX PTX.Proof

private theorem store_before {Q L m X g u p a bs h k ev n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (store : X.get (g,u)=some ⟨p,.wr a bs⟩)
    (get : X.get (h,k)=some ev) (stage : Export.publishedAt p=some n)
    (later : n<((X.tr h).take k).countP (Execution.isBarId 1)) (cta : g/L.block=h/L.block) :
    baseCausality L X (g,u) (h,k) := by
  apply publication_handoff hp hX g h u k
    ⟨V5.Frame.lt_of_get hX store,V5.Frame.lt_of_get hX get,cta⟩ (List.getElem?_eq_some_iff.mp get).1
  change ((X.tr g).take (u+1)).countP _ < _
  rw [List.take_add_one,show (X.tr g)[u]?=_ from store,List.countP_append,
    Export.publication_store hp hX store stage]
  exact later

/-- In the second dispatch all four warp bytes contain three. A candidate
source at 570 is hidden by the same-CTA exit store from lane zero. -/
theorem exit_role_byte {Q L m X g k a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨2340,.rd a bs⟩)
    (second : ((X.tr g).take k).countP (Execution.isBarId 1)=4) (tile : ¬TensorByte X a.loc) :
    bs.length=1 ∧ bs[0]?=some ((b32 50529027).toBytes[g%L.block/32-4]?) := by
  obtain ⟨low,high,size,loc⟩ := Dispatch.Export.role_address hp hX he
  obtain first|⟨_,v,sync⟩ := read_round hp hX he (.inl rfl)
  · omega
  obtain ⟨u,_,exitStore⟩ := Epilogue.Export.published_exit hp hX sync
  let lane := g/L.block*L.block
  have same : lane/L.block=g/L.block := Nat.mul_div_cancel _ (by rw [hp.block]; decide)
  have edge := store_before hp hX exitStore he (n := 3) rfl (by omega) same
  have mem : X.MemReads (.thread (g,k)) a bs := .inl ⟨_,he⟩
  let j := g%L.block/32-4
  have base : a.loc.at 0=⟨.shared,g/L.block,L.sharedBase+213336+j⟩ := by rw [loc]; rfl
  let W (w : AsyncCopy.Ref) := ∃ h v, w=.thread (h,v) ∧
    X.get (h,v)=some ⟨2848,.wr (Lib.wordAcc ⟨.shared,h/L.block,L.sharedBase+213336⟩)
      (b32 50529027).toBytes⟩
  refine ⟨(hX.rf _ _ _ mem).1.trans size,read_byte_of_writers_hidden hX mem (by omega)
    W _ (w0 := .thread (lane,u)) (.inl ⟨_,exitStore⟩) ?_ (.direct (.inl edge)) ?_ ?_⟩
  · rw [base]
    exact ⟨rfl,same.symm,Nat.le_add_right ..,Nat.add_lt_add_left (show j<4 by dsimp [j]; omega) _⟩
  · rintro _ dst bytes ⟨h,v,rfl,pub⟩ write _
    rcases write with ⟨_,act⟩|⟨_,_,act⟩ <;> rw [pub] at act
    · obtain ⟨_,kind⟩ := Event.mk.inj (Option.some.inj act)
      obtain ⟨rfl,rfl⟩ := Kind.wr.inj kind
      simp [wbyte,base,Lib.wordAcc,j]
    · cases act
  · intro w dst bytes write cover
    obtain ⟨⟨h,v⟩,pc,rfl,store⟩ := thread_writer hX write cover (by simpa [Loc.at] using tile)
    rw [base] at cover
    obtain ⟨space,cta,lo,hi⟩ := cover
    dsimp only at space cta lo hi
    have range : j<4 := by dsimp [j]; omega
    have sites := (publication_writers (b := 213336+j) hp hX store space.symm
      (by omega) (by omega)).2 (by omega) (by omega)
    rcases sites with rfl|rfl
    · obtain ⟨addr,_⟩ := Lib.role_word hp hX store (.inl ⟨rfl,rfl⟩)
      rw [addr] at cta
      have ord := Export.publication_store hp hX exitStore (phase := 3) rfl
      exact .inr (.inl (.direct (.inl (store_before hp hX store exitStore (n := 0) rfl
        (ord.symm ▸ (by decide : 0<3)) (cta.symm.trans same.symm)))))
    · obtain ⟨addr,data⟩ := Lib.role_word hp hX store (.inr ⟨rfl,rfl⟩)
      exact .inl ⟨h,v,rfl,addr ▸ data ▸ store⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.Ordered -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX PTX.Proof

/-- The padding and barrier arena are clear of ordinary and asynchronous write intents. -/
theorem no_arena_write {Q L m X ref a l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (write : X.Intent ref a true)
    (cover : a.Covers l) (space : l.space=.shared)
    (lo : L.sharedBase+213008≤l.addr) (hi : l.addr<L.sharedBase+213336) : False := by
  obtain ⟨sp,ct,left,right⟩ := cover
  rcases Lib.write_intents hX write with ⟨⟨g,k⟩,pc,bs,_,get⟩|⟨i,x,y,z,addr,s,_,issue,atByte,size⟩
  · have sites := (publication_writers (b := l.addr-L.sharedBase) hp hX get (sp ▸ space)
      (by omega) (by omega)).2 (by omega) (by omega)
    rcases sites with rfl|rfl
    · have loc := (Lib.role_word hp hX get (.inl ⟨rfl,rfl⟩)).1
      rw [loc] at left
      change L.sharedBase+213336≤l.addr at left
      omega
    · have loc := (Lib.role_word hp hX get (.inr ⟨rfl,rfl⟩)).1
      rw [loc] at left
      change L.sharedBase+213336≤l.addr at left
      omega
  · have miss := outside_tiles (l := a.loc) hp hX (by omega) (by omega)
    exact miss ⟨i,addr,s,issue,x,y,z,atByte⟩

/-- Since each conflict includes a writer, every byte in the mbarrier region
satisfies the common ordering criterion for race and mixed-size safety. -/
theorem mbar_ordered {Q L m X} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) : ByteOrdered L X (Iface.InMbar L) := by
  rintro e f a b l ⟨_,we,wf,he,hf,w,_⟩ ha hb ⟨sp,lo,hi⟩ _
  rcases w with rfl|rfl
  · exact (no_arena_write hp hX he ha sp (by omega) hi).elim
  · exact (no_arena_write hp hX hf hb sp (by omega) hi).elim

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.Scratch -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX PTX.Proof

/-- Every writer covering a byte of the scratch load belongs to the reader's CTA.
Words zero and one can also come from the prologue. Every other candidate writes
the same word from the warp selected by the reader's lane number. -/
theorem scratch_source {Q L m X g k a bs ref ac bytes b} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (read : X.get (g,k)=some ⟨2252,.rd a bs⟩)
    (byte : b<a.size) (write : X.MemWrites ref ac bytes) (cover : ac.Covers (a.loc.at b)) :
    ∃ h v, ref=.thread (h,v) ∧ h/L.block=g/L.block ∧ ac.loc=a.loc ∧ ac.size=4 ∧
      ((g%L.block%4<2 ∧ X.get (h,v)=some ⟨571,.wr ac bytes⟩) ∨
       (h%L.block/32%4=g%L.block%4 ∧ X.get (h,v)=some ⟨2250,.wr ac bytes⟩)) := by
  obtain ⟨rl,rs⟩ := Softmax.Export.scratch_read hp hX read
  rw [rs] at byte
  have dest := outside_tiles hp hX (l := a.loc.at b)
    (by rw [rl]; dsimp [Loc.at]; omega) (by rw [rl]; dsimp [Loc.at]; omega)
  obtain ⟨⟨h,v⟩,pc,rfl,store⟩ := thread_writer hX write cover dest
  rw [rl] at cover
  obtain ⟨space,cta,lo,hi⟩ := cover
  dsimp [Loc.at] at space cta lo hi
  have sites := (publication_writers (b := 212992+g%L.block%4*4+b) hp hX store space.symm
    (by omega) (by omega)).1 (by omega) (by omega)
  rcases sites with rfl|rfl
  · obtain ⟨j,_,sz,wl,_⟩ := Prologue.Export.pair_bytes hp hX store
    rw [wl] at cta lo hi
    rw [sz] at hi
    dsimp only at cta lo hi
    have := j.isLt
    have eq : j.val=g%L.block%4 := by omega
    exact ⟨h,v,rfl,cta.symm,by rw [wl,rl,eq,cta]; congr 1; omega,sz,.inl ⟨by omega,store⟩⟩
  · obtain ⟨wl,sz⟩ := Softmax.Export.scratch_store hp hX store
    rw [wl] at cta lo hi
    rw [sz] at hi
    dsimp only at cta lo hi
    have eq : h%L.block/32%4=g%L.block%4 := by omega
    exact ⟨h,v,rfl,cta.symm,by rw [wl,rl,eq,cta],sz,.inr ⟨eq,store⟩⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.TensorSource -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX
open PTX.V5.Domain (sharedEffAddr_local mbarLoc_local)

private def unicast : Op → Bool
  | .cpTensor false false _ _ _ _ _ _ none .tile _ => true
  | _ => false

private theorem routes :
    kernel.code.all (fun i => !V5.Cert.Scan.tensorOp i.op || unicast i.op)=true := by
  decide +kernel

/-- The issue itself fixes both endpoints inside its issuer's CTA. Its launch
descriptor has 8192 bytes, including slots whose source is a fill. -/
theorem tensor_box {Q L m X g k pc addr s} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g,k)=some ⟨pc,.tensorIssue addr s⟩) :
    TensorCopy.RoutingOk L (g/L.block) s ∧ TensorDescriptor.Valid s.descriptor ∧
      TensorTransfer.bytes s.descriptor=8192 := by
  have desc := tensor_map hp hX he
  have valid := Lib.mapKv_valid hp.kvAlign hp.slotStridePos hp.slotStrideAlign hp.slotStrideRange
    hp.rowsPos hp.rowsRange
  have transfer (d : (n : Nat) × TensorDescriptor.Descriptor n) :
      d=⟨1,mapKv Q.kvBase Q.slotStride Q.rows Q.kvClass⟩ →
      TensorDescriptor.Valid d.2 ∧ TensorTransfer.bytes d.2=8192 := by
    rintro rfl
    exact ⟨valid,by simp [TensorTransfer.bytes,mapKv,TensorTile.count,TensorTile.rows,
      TensorTile.rowsOf,TensorTile.step,TensorDescriptor.Format.bytes]⟩
  refine ⟨?_,transfer _ desc⟩
  obtain ⟨_,bad⟩|⟨t,ins,_,_,code,fire⟩ := V5.Core.get_source hX he
  · cases bad
  have top := Lib.fires_tensor_op fire rfl
  have localOp := List.all_eq_true.mp routes ins (List.mem_of_getElem? code)
  simp only [top,Bool.not_true,Bool.false_or] at localOp
  have shape : ∃ dst off map cs mb moff pol,
      ins.op=.cpTensor false false dst off map cs mb moff none .tile pol := by
    generalize ins.op=op at localOp ⊢
    cases op <;> try contradiction
    rename_i ca grp dst off map cs mb moff mask mode pol
    cases ca <;> cases grp <;> cases mask <;> cases mode <;> simp_all [unicast]
  obtain ⟨_,_,_,_,_,_,_,op⟩ := shape
  rw [op] at fire
  have load := Lib.fires_tensor_copy fire rfl
  obtain ⟨dest,ca,grp⟩ := Lib.tensor_copy_box load
  obtain ⟨_,mb,_⟩ := tensorLoadCopy_ok load
  obtain ⟨sp,cta⟩ := sharedEffAddr_local dest
  obtain ⟨sp',cta'⟩ := mbarLoc_local mb
  have hg := V5.Frame.lt_of_get hX he
  have cg : g/L.block<L.grid := Nat.div_lt_of_lt_mul (by
    simpa [Launch.threads,Nat.mul_comm] using hg)
  have member : CtaInCluster L (g/L.block) (g/L.block) := ⟨cg,cg,rfl⟩
  unfold TensorCopy.RoutingOk TensorRoute
  rw [ca,grp,cta,cta']
  exact ⟨hp.launchValid.1,sp,sp',member,member,fun _ => ⟨rfl,rfl⟩,
    (sameCtaGroup_iff ..).mpr ⟨member,rfl⟩⟩

theorem initialized {Q L m addr} (hp : Pre Q L m) (read : Q.reads addr) :
    ∃ b, m ⟨.global,0,addr⟩=some (some b) := by
  rcases read with ⟨r,hr,t,ht,h,hh,d,hd,b,hb,rfl⟩|⟨r,hr,t,ht,h,hh,c,hc,b,hb,rfl⟩|
    ⟨r,hr,s,hs,h,hh,i,hi,c,hc,b,hb,rfl⟩|⟨r,hr,b,hb,rfl⟩|⟨r,hr,b,hb,rfl⟩|⟨r,hr,s,hs,b,hb,rfl⟩
  · exact ⟨_,hp.qInput r hr t ht h hh d hd b hb⟩
  · exact ⟨_,hp.relInput r hr t ht h hh c hc b hb⟩
  · exact ⟨_,hp.kvInput r hr s hs h hh i hi c hc b hb⟩
  · exact ⟨_,hp.cuInput r hr b hb⟩
  · exact ⟨_,hp.seqInput r hr b hb⟩
  · exact ⟨_,hp.btInput r hr s hs b hb⟩

/-- The address row still owed by both copy issuers. Descriptor fill slots have
no source address. -/
@[expose] def TensorInputBytes (Q : Params) (X : Execution) : Prop :=
  ∀ i addr s, X.TensorIssue i addr s → ∀ slot a, TensorCopy.source s slot=.global a → Q.reads a

theorem tensor_sources {Q L m X} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hs : ¬ Unsafe L kernel Assumptions.all m X) (inputs : TensorInputBytes Q X) :
    TensorSources L m X := by
  rintro ⟨g,k⟩ addr s issue
  obtain ⟨pc,get⟩ := id issue
  obtain ⟨route,valid,size⟩ := tensor_box hp hX get
  refine ⟨route,valid,by omega,?_⟩
  intro slot a source
  have hit := inputs _ _ _ issue _ _ source
  obtain ⟨v,byte⟩ := initialized hp hit
  refine ⟨v,byte,?_⟩
  intro ref dst bytes write cover
  apply hs
  have bad : Assumptions.inputReadOnly.ub L m X :=
    ⟨Q,ref,dst,_,hp,write.intent,cover,rfl,rfl,hit⟩
  have use : ∃ a ∈ Assumptions.all, a.ub L m X := ⟨_,by simp [Assumptions.all],bad⟩
  simp [Unsafe,use]

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.ReadValues -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX.V5.Core (b32)
open PTX PTX.Proof

/-- At either dispatch, each worker reads the corresponding byte of the
most recently published role word. The phase is observable in its own trace. -/
theorem role_bytes {Q L m X g k a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨2340,.rd a bs⟩) :
    let n := ((X.tr g).take k).countP (Execution.isBarId 1)
    bs=[(b32 (if n=1 then 16777730 else 50529027)).toBytes[g%L.block/32-4]?] := by
  dsimp only
  obtain ⟨low,high,_,addr⟩ := Dispatch.Export.role_address hp hX he
  have miss : ¬TensorByte X a.loc := by
    apply outside_tiles hp hX <;> rw [addr] <;> dsimp <;> omega
  have single {v : Option Byte} (h : bs.length=1 ∧ bs[0]?=some v) : bs=[v] := by
    obtain ⟨len,hd⟩ := h
    cases bs with
    | nil => simp at len
    | cons x xs =>
      simp at len hd
      simp [len,hd]
  obtain first|⟨second,_⟩ := read_round hp hX he (.inl rfl)
  · rw [ite_eq_left first]
    exact single (first_role_byte hp hX he first miss)
  · rw [ite_eq_right (by omega)]
    exact single (exit_role_byte hp hX he second miss)

/-- Before scratch reuse, worker count loads return the launch's two counts. -/
theorem pair_bytes {Q L m X g k p a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨p,.rd a bs⟩)
    (site : p=2345 ∨ p=2423) (first : ((X.tr g).take k).countP (Execution.isBarId 1)=1) :
    ∃ j : Fin 2, (p=2423 → j=1) ∧ a.loc=⟨.shared,g/L.block,L.sharedBase+212992+4*j.val⟩ ∧
      bs=(b32 (if j=0 then Iface.preloadCount Q L (g/L.block)
        else Lib.blocksOf Q L (g/L.block))).toBytes.map some := by
  apply worker_pair hp hX he site first
  intro o bound
  apply outside_tiles hp hX <;> dsimp <;> omega

/-- Every worker count read consumes the publication at 571. Its address
selects the component even though the two components share an instruction PC. -/
theorem published_counts {Q L m X g k p a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨p,.rd a bs⟩)
    (site : p=2345 ∨ p=2423) :
    ∃ j : Fin 2, (p=2423 → j=1) ∧ a.loc=⟨.shared,g/L.block,L.sharedBase+212992+4*j.val⟩ ∧
      bs=(b32 (if j=0 then Iface.preloadCount Q L (g/L.block)
        else Lib.blocksOf Q L (g/L.block))).toBytes.map some := by
  apply pair_bytes hp hX he site
  exact Export.pair_phase hp hX (fun h => role_bytes hp hX h) he site

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.Readers -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX
open PTX.V5.Domain
open PTX.V5.Core (get_source)
open PTX.Kernels.InklingRelDecode.Proof.Lib (loadSpace readOp fires_read_loc fires_read_op)

private def sharedRead (op : Op) : Bool :=
  loadSpace op == some .shared || (dynamicAccess op && readOp op)

private theorem sites_Readers : OpPcsFast kernel.code sharedRead [13,2252,2340,2345,2423]=true := by
  decide +kernel

theorem shared_read_site {L m X g k pc a bs} (hX : Consistent L kernel Assumptions.all m X)
    (get : X.get (g,k)=some ⟨pc,.rd a bs⟩) (space : a.loc.space=.shared) :
    pc ∈ [13,2252,2340,2345,2423] := by
  obtain ⟨_,bad⟩|⟨_,_,_,_,code,fire⟩ := get_source hX get
  · cases bad
  apply OpPcsFast.mem sites_Readers code

  rcases fires_read_loc fire rfl with ⟨eq,_⟩|dyn
  · simp [sharedRead,eq,space]
  · simp [sharedRead,dyn,fires_read_op fire rfl]

/-- All five ordinary shared load sites use the base word, scratch, role word or count pair. -/
theorem read_outside_arena {Q L m X g k pc a bs l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (get : X.get (g,k)=some ⟨pc,.rd a bs⟩)
    (cover : a.Covers l) (sp : l.space=.shared) :
    l.addr<L.sharedBase+213008 ∨ (L.sharedBase+213336≤l.addr ∧ pc=2340) := by
  have site := shared_read_site hX get (cover.1.symm.trans sp)
  obtain ⟨_,_,lo,hi⟩ := cover
  simp only [List.mem_cons,List.not_mem_nil,or_false] at site
  rcases site with rfl|rfl|rfl|pair
  · obtain ⟨loc,size⟩ := Startup.Export.base_address hp hX get
    rw [loc,size] at hi
    change l.addr<L.sharedBase+4 at hi
    omega
  · obtain ⟨loc,size⟩ := Softmax.Export.scratch_read hp hX get
    rw [loc,size] at hi
    dsimp only at hi
    omega
  · obtain ⟨_,_,_,loc⟩ := Dispatch.Export.role_address hp hX get
    rw [loc] at lo
    dsimp only at lo
    exact .inr ⟨by omega,rfl⟩
  · obtain ⟨j,_,loc,size⟩ := Export.pair_address hp hX get pair
    rw [loc,size] at hi
    dsimp only at hi
    have := j.isLt
    omega

/-- Only a pending or performed MMA operand read can still overlap the initializer arena. -/
theorem arena_reader {Q L m X ref a l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (read : X.Intent ref a false)
    (cov : a.Covers l) (sp : l.space=.shared)
    (lo : L.sharedBase+213008≤l.addr) (hi : l.addr<L.sharedBase+213336) :
    ∃ i b j, ref=.async i (.mmaRead b j) := by
  rcases Execution.shared_intent read cov sp with
    ⟨i,rfl,acc⟩|mma|⟨i,x,y,z,rfl⟩|⟨i,x,y,z,rfl⟩|⟨_,_,_,_,_,⟨_,get⟩,_⟩|
      ⟨_,_,_,_,⟨_,get⟩⟩|⟨_,_,⟨_,get⟩⟩
  · rcases acc with ⟨bs,⟨pc,get⟩,_⟩|⟨_,_,bad⟩|rmw
    · have := read_outside_arena hp hX get cov sp
      omega
    · cases bad
    · exact (no_arena_write (ref := .thread i) hp hX (.inr (.inr rmw)) cov sp lo hi).elim
  · exact mma
  · obtain ⟨_,_,_,⟨_,get⟩,_⟩ := read
    exact (Lib.no_tensorStore hX get).elim
  · cases read.1
  · exact (Lib.no_clc hX get).elim
  · exact (Lib.no_copy hX get).elim
  · exact (Lib.no_bulkPrefetch hX get).elim

/-- The ordinary shared loads touch the base word (pc 13), the count pair, the scratch words or
the role word: below the base word's end or at the count pair and above. -/
theorem read_site_region {Q L m X g k pc a bs l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (get : X.get (g,k)=some ⟨pc,.rd a bs⟩)
    (cover : a.Covers l) (sp : l.space=.shared) :
    (pc=13 ∧ l.addr<L.sharedBase+4) ∨ L.sharedBase+212992≤l.addr := by
  have site := shared_read_site hX get (cover.1.symm.trans sp)
  obtain ⟨_,_,lo,hi⟩ := cover
  simp only [List.mem_cons,List.not_mem_nil,or_false] at site
  rcases site with rfl|rfl|rfl|pair
  · obtain ⟨loc,size⟩ := Startup.Export.base_address hp hX get
    rw [loc,size] at hi
    change l.addr<L.sharedBase+4 at hi
    exact .inl ⟨rfl,hi⟩
  · obtain ⟨loc,size⟩ := Softmax.Export.scratch_read hp hX get
    rw [loc] at lo
    dsimp only at lo
    omega
  · obtain ⟨_,_,_,loc⟩ := Dispatch.Export.role_address hp hX get
    rw [loc] at lo
    dsimp only at lo
    omega
  · obtain ⟨j,_,loc,size⟩ := Export.pair_address hp hX get pair
    rw [loc] at lo
    dsimp only at lo
    omega

theorem read_region {Q L m X g k pc a bs l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (get : X.get (g,k)=some ⟨pc,.rd a bs⟩)
    (cover : a.Covers l) (sp : l.space=.shared) :
    l.addr<L.sharedBase+4 ∨ L.sharedBase+212992≤l.addr := by
  rcases read_site_region hp hX get cover sp with ⟨_,h⟩|h
  · exact .inl h
  · exact .inr h

theorem read_off_query {Q L m X g k pc a bs l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (get : X.get (g,k)=some ⟨pc,.rd a bs⟩)
    (cover : a.Covers l) (sp : l.space=.shared) :
    l.addr<L.sharedBase+196608 ∨ L.sharedBase+212992≤l.addr := by
  have := read_region hp hX get cover sp
  omega

/-- A shared byte no ordinary load covers is read only by a pending or performed MMA. -/
theorem mma_reader {L m X ref a l} (hX : Consistent L kernel Assumptions.all m X)
    (read : X.Intent ref a false) (cov : a.Covers l) (sp : l.space=.shared)
    (off : ∀ g k pc a' bs, X.get (g,k)=some ⟨pc,.rd a' bs⟩ → a'.Covers l → False) :
    ∃ i b j, ref=.async i (.mmaRead b j) := by
  rcases Execution.shared_intent read cov sp with
    ⟨i,rfl,acc⟩|mma|⟨i,x,y,z,rfl⟩|⟨i,x,y,z,rfl⟩|⟨_,_,_,_,_,⟨_,get⟩,_⟩|
      ⟨_,_,_,_,⟨_,get⟩⟩|⟨_,_,⟨_,get⟩⟩
  · rcases acc with ⟨bs,⟨pc,get⟩,_⟩|⟨_,_,bad⟩|⟨old,new,pc,get⟩
    · exact (off _ _ _ _ _ get cov).elim
    · cases bad
    · have wr : X.Intent (.thread i) a true := .inr (.inr ⟨old,new,pc,get⟩)
      rcases Lib.write_intents hX wr with ⟨j,q,bs,eq,h⟩|⟨_,_,_,_,_,_,eq,_⟩
      · cases eq
        rw [get] at h
        cases h
      · cases eq
  · exact mma
  · obtain ⟨_,_,_,⟨_,get⟩,_⟩ := read
    exact (Lib.no_tensorStore hX get).elim
  · cases read.1
  · exact (Lib.no_clc hX get).elim
  · exact (Lib.no_copy hX get).elim
  · exact (Lib.no_bulkPrefetch hX get).elim

/-- Only a pending or performed MMA operand read can overlap the query tile. -/
theorem query_reader {Q L m X ref a l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (read : X.Intent ref a false)
    (cov : a.Covers l) (sp : l.space=.shared)
    (lo : L.sharedBase+196608≤l.addr) (hi : l.addr<L.sharedBase+212992) :
    ∃ i b j, ref=.async i (.mmaRead b j) :=
  mma_reader hX read cov sp fun _ _ _ _ _ get c => by
    have := read_off_query hp hX get c sp
    omega

/-- Only a pending or performed MMA operand read can overlap the K and V rings. -/
theorem kv_reader {Q L m X ref a l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (read : X.Intent ref a false)
    (cov : a.Covers l) (sp : l.space=.shared)
    (lo : L.sharedBase+4≤l.addr) (hi : l.addr<L.sharedBase+196608) :
    ∃ i b j, ref=.async i (.mmaRead b j) :=
  mma_reader hX read cov sp fun _ _ _ _ _ get c => by
    have := read_region hp hX get c sp
    omega

/-- **A read of a base word byte is the startup's load or a pending or performed MMA's.** -/
theorem base_reader {Q L m X ref a l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (read : X.Intent ref a false)
    (cov : a.Covers l) (sp : l.space=.shared) (hi : l.addr<L.sharedBase+4) :
    (∃ g k bs, ref=.thread (g,k) ∧ X.get (g,k)=some ⟨13,.rd a bs⟩) ∨
      ∃ i b j, ref=.async i (.mmaRead b j) := by
  rcases Execution.shared_intent read cov sp with
    ⟨i,rfl,acc⟩|mma|⟨i,x,y,z,rfl⟩|⟨i,x,y,z,rfl⟩|⟨_,_,_,_,_,⟨_,get⟩,_⟩|
      ⟨_,_,_,_,⟨_,get⟩⟩|⟨_,_,⟨_,get⟩⟩
  · rcases acc with ⟨bs,⟨pc,get⟩,_⟩|⟨_,_,bad⟩|⟨old,new,pc,get⟩
    · rcases read_site_region hp hX get cov sp with ⟨rfl,_⟩|far
      · exact .inl ⟨i.1,i.2,bs,rfl,get⟩
      · omega
    · cases bad
    · have wr : X.Intent (.thread i) a true := .inr (.inr ⟨old,new,pc,get⟩)
      rcases Lib.write_intents hX wr with ⟨j,q,bs,eq,h⟩|⟨_,_,_,_,_,_,eq,_⟩
      · cases eq
        rw [get] at h
        cases h
      · cases eq
  · exact .inr mma
  · obtain ⟨_,_,_,⟨_,get⟩,_⟩ := read
    exact (Lib.no_tensorStore hX get).elim
  · cases read.1
  · exact (Lib.no_clc hX get).elim
  · exact (Lib.no_copy hX get).elim
  · exact (Lib.no_bulkPrefetch hX get).elim

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.ScratchRound -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

/-- Every scratch writer follows the count-pair publication of its CTA, even in
prefixes in which other data lanes have yet to reach the scratch read. -/
theorem pair_before_scratch {Q L m X g h u v a b xs ys} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (pair : X.get (g,u)=some ⟨571,.wr a xs⟩) (scratch : X.get (h,v)=some ⟨2250,.wr b ys⟩)
    (cta : g/L.block=h/L.block) : baseCausality L X (g,u) (h,v) := by
  have early := Export.publication_store hp hX pair (phase := 0) rfl
  have late := Export.publication_store hp hX scratch (phase := 2) rfl
  apply publication_handoff hp hX g h u v ⟨lt_of_get hX pair,lt_of_get hX scratch,cta⟩
    (List.getElem?_eq_some_iff.mp scratch).1
  change ((X.tr g).take (u+1)).countP _ < ((X.tr h).take v).countP _
  rw [List.take_add_one,show (X.tr g)[u]? = _ from pair,List.countP_append,early,late]
  change 0 < 2
  decide

/-- Two observed arrivals at the same barrier-zero ordinal order events on their
respective sides. Only the four data warps participate in counted instances. -/
theorem scratch_handoff {Q L m X g h u v i j pc pc' cn cn'} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (a : X.get (g,i)=some ⟨pc,.bar 0 cn .sync⟩) (b : X.get (h,j)=some ⟨pc',.bar 0 cn' .sync⟩)
    (cta : g/L.block=h/L.block) (lg : g%L.block<128) (lh : h%L.block<128)
    (ord : ((X.tr g).take i).countP (Execution.isBarId 0)=
      ((X.tr h).take j).countP (Execution.isBarId 0))
    (left : u < i) (right : j < v) (present : v < (X.tr h).length) :
    baseCausality L X (g,u) (h,v) := by
  apply NamedBar.D_same_ordinal_baseCausality hX (Export.barZeroSources hp hX)
    (by simp [CtaBarrier.warps,hp.block]) (Finset.card_range _)
    (by simp [CtaBarrier.warps,hp.block]) (by simp [CtaBarrier.target])
    ⟨lt_of_get hX a,lt_of_get hX b,cta⟩ a b (by omega)
    (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) ord left right present

/-- Once the selected warp has published a matching word through barrier 2251,
every byte actually comes from a scratch store. Initialization, the count-pair
store, overwritten stores, and future stores are all excluded. -/
theorem scratch_byte {Q L m X g h k v i j ac dst bs ys cn cn' byte} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (read : X.get (g,k)=some ⟨2252,.rd ac bs⟩) (writer : X.get (h,v)=some ⟨2250,.wr dst ys⟩)
    (pub : X.get (h,i)=some ⟨2251,.bar 0 cn .sync⟩)
    (sync : X.get (g,j)=some ⟨2251,.bar 0 cn' .sync⟩)
    (lg : g%L.block<128) (lh : h%L.block<128) (cta : h/L.block=g/L.block)
    (ord : ((X.tr h).take i).countP (Execution.isBarId 0)=
      ((X.tr g).take j).countP (Execution.isBarId 0))
    (before : v < i) (after : j < k) (inWord : byte < ac.size)
    (covers : dst.Covers (ac.loc.at byte)) :
    ∃ t u acc data, X.rf (.thread (g,k)) byte=some (.thread (t,u)) ∧
      X.get (t,u)=some ⟨2250,.wr acc data⟩ ∧ t/L.block=g/L.block ∧
      t%L.block/32%4=g%L.block%4 ∧ bs[byte]?=some data[byte]? ∧
      ¬baseCausality L X (t,u) (h,v) ∧ ¬baseCausality L X (g,k) (t,u) := by
  have edge := scratch_handoff hp hX pub sync cta lh lg ord before after
    (List.getElem?_eq_some_iff.mp read).1
  have rd : X.MemReads (.thread (g,k)) ac bs := .inl ⟨_,read⟩
  have wr : X.MemWrites (.thread (h,v)) dst ys := .inl ⟨_,writer⟩
  have hide := hX.hidden _ _ _ byte (.thread (h,v)) dst ys rd inWord wr covers (.direct (.inl edge))
  have source := (hX.rf _ _ _ rd).2 byte inWord
  cases rf : X.rf (.thread (g,k)) byte with
  | none => simp [rf] at hide
  | some ref =>
    rw [rf] at source hide
    obtain ⟨acc,data,w,cov,val⟩ := source
    obtain ⟨t,u,rfl,ct,addr,_,origin⟩ := scratch_source hp hX read inWord w cov
    have old : ¬baseCausality L X (t,u) (h,v) := fun x => hide (.direct (.inl x))
    rcases origin with ⟨_,pair⟩|⟨lane,get⟩
    · exact (old (pair_before_scratch hp hX pair writer (ct.trans cta.symm))).elim
    · exact ⟨t,u,acc,data,rfl,get,ct,lane,by simpa [wbyte,addr,Loc.at] using val,old,
        fun x => hX.noFuture _ _ _ byte _ rd inWord rf (.direct (.inl x))⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.GlobalWrites -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX PTX.V5.Domain
open PTX.V5.Core (get_source)

/-- The one LSE store and the 64 columns of the epilogue output window. -/
@[expose] def outputSites := 2682 :: (List.range 64).map (fun j => 2751+j+j/2)

private def globalWrite (op : Op) : Bool :=
  storeSpace op == some .global || (dynamicAccess op && writeOp op)

private theorem sites_GlobalWrites
    : OpPcsFast kernel.code globalWrite (570::571::2848::outputSites)=true := by
  decide +kernel

/-- Classifies even an outstanding write intent. The tensor loads write only
their issuer's shared memory; all global writes are actual epilogue stores. -/
theorem global_writer {Q L m X ref a} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (intent : X.Intent ref a true)
    (sp : a.loc.space=.global) :
    ∃ i pc bs, ref=.thread i ∧ X.get i=some ⟨pc,.wr a bs⟩ ∧ pc ∈ outputSites := by
  rcases Lib.write_intents hX intent with ⟨i,pc,bs,rfl,get⟩|⟨⟨g,k⟩,x,y,z,addr,s,_,⟨pc,get⟩,byte,_⟩
  · refine ⟨_,_,_,rfl,get,?_⟩
    obtain ⟨_,bad⟩|⟨_,_,_,_,code,fire⟩ := get_source hX get
    · cases bad
    have hit := OpPcsFast.mem sites_GlobalWrites code (by
      rcases fires_write_space fire rfl with static|dynamic
      · simp [globalWrite,static,sp]
      · simp [globalWrite,dynamic,fires_write_op fire rfl])
    simp only [List.mem_cons] at hit
    rcases hit with rfl|rfl|rfl|known
    · obtain ⟨loc,_⟩ := Lib.role_word hp hX get (.inl ⟨rfl,rfl⟩)
      rw [loc] at sp
      cases sp
    · obtain ⟨_,_,_,loc,_⟩ := Prologue.Export.pair_bytes hp hX get
      rw [loc] at sp
      cases sp
    · obtain ⟨loc,_⟩ := Lib.role_word hp hX get (.inr ⟨rfl,rfl⟩)
      rw [loc] at sp
      cases sp
    · exact known
  · have ⟨_,shared,_⟩ := (tensor_box hp hX get).1
    simp only [TensorCopy.writeLoc,Option.map_eq_some_iff] at byte
    obtain ⟨slot,_,loc⟩ := byte
    rw [← loc] at sp
    have bad : Space.shared=.global := shared.symm.trans sp
    cases bad

/-- Placement owed by the epilogue for its two store families. It applies to
finite prefixes, including an issuing lane whose peers have not exited. -/
@[expose] def OutputPlaced (Q : Params) (X : Execution) : Prop :=
  ∀ i pc a bs, X.get i=some ⟨pc,.wr a bs⟩ → pc ∈ outputSites → ∀ l, a.Covers l →
    l.space=.global →
      (Q.oBase≤l.addr ∧ l.addr<Q.oBase+oBytes Q) ∨
      (Q.lseBase≤l.addr ∧ l.addr<Q.lseBase+lseBytes Q)

theorem output_intent {Q L m X ref a l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (row : OutputPlaced Q X)
    (intent : X.Intent ref a true) (cover : a.Covers l) (gl : l.space=.global) :
    (Q.oBase≤l.addr ∧ l.addr<Q.oBase+oBytes Q) ∨
    (Q.lseBase≤l.addr ∧ l.addr<Q.lseBase+lseBytes Q) := by
  obtain ⟨i,pc,bs,_,get,site⟩ := global_writer hp hX intent (cover.1.symm.trans gl)
  exact row i pc a bs get site l cover gl

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.KvCopyForm -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX

/-- **Every tensor load of the kernel is the copy of a box of a slab that exists**, into its own
CTA at a 1024-aligned destination: the 12 preloads of the prologue and the 8 copies of the
loader. -/
theorem kv_copy_form {Q L m X} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) : Iface.KvCopyForm Q L X := by
  intro g k pc a sp he
  have slab : Lib.KvSlab Q (g / L.block) sp := by
    rcases Lib.tensor_issue_site hX he with site | site
    · exact Prologue.Export.preload_slab hp hX hf he site
    · exact Loader.Export.copy_slab hp hX hf he site
  obtain ⟨dst, bar, r, s, kvh, isV, hh, hr, hs, hk, hV, hH, hD, rfl⟩ := slab
  exact ⟨r, s, kvh, isV, hh, dst, bar, hr, hs, hk, hV, hH, hD, rfl⟩

/-- **The source bytes of every tensor load are input bytes**: a source address of a slot of the
box is the address of an element of the slab's rows. -/
theorem tensor_input_bytes {Q L m X} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) : TensorInputBytes Q X := by
  rintro i addr s ⟨pc, he⟩ slot a hsrc
  obtain ⟨g, k⟩ := i
  obtain ⟨r, sl, kvh, isV, hh, dst, bar, hr, hs, hk, hV, hH, -, hsp⟩ := kv_copy_form hp hX hf he
  have hsp' : s = Lib.kvCopySpec Q (g / L.block) (kvh * Q.headCols + 128 * isV + 64 * hh)
    (Q.page r sl * Q.pageRows + kvh * Q.headRows) dst bar := hsp
  subst hsp'
  have loc : TensorCopy.readLoc (Lib.kvCopySpec Q (g / L.block)
      (kvh * Q.headCols + 128 * isV + 64 * hh)
      (Q.page r sl * Q.pageRows + kvh * Q.headRows) dst bar)
      slot.1.val slot.2.1.val slot.2.2.val = some ⟨.global, 0, a⟩ := by
    rw [TensorCopy.readLoc_source]
    rw [TensorCopy.slotAt_self slot]
    simp only [Option.bind_some]
    rw [hsrc]
  obtain ⟨-, -, h⟩ := Lib.kvCopy_readLoc_input hp hr hs hk hV hH loc
  exact h

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.KvAccess -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX PTX.Proof PTX.Kernels.InklingRelDecode.Proof.Lib

/-- A one-byte access covering `l` is at `l`. -/
private theorem loc_eq {a : Acc} {l : Loc} (cov : a.Covers l) (size : a.size = 1) : l = a.loc := by
  obtain ⟨hs,hc,lo,hi⟩ := cov
  rw [size] at hi
  rcases l with ⟨s1,c1,a1⟩
  rcases hac : a.loc with ⟨s2,c2,a2⟩
  rw [hac] at hs hc lo hi
  simp only at hs hc lo hi ⊢
  simp only [Loc.mk.injEq]
  exact ⟨hs,hc,by omega⟩

/-- A byte of the K and V rings or of the base word at their start. -/
@[expose] def InRing (L : Launch) (l : Loc) : Prop :=
  l.space=.shared ∧ L.sharedBase ≤ l.addr ∧ l.addr<L.sharedBase+196608

theorem InRing.of_kv {L l} (kv : Iface.InKv L l) : InRing L l :=
  ⟨kv.1,by have := kv.2.1; omega,kv.2.2⟩

theorem InRing.of_base {L l} (base : Iface.InBase L l) : InRing L l :=
  ⟨base.1,base.2.1,by have := base.2.2; omega⟩

/-- **An asynchronous write of a byte of the shared window is a tensor copy of a ring slot**:
the copy is on the ready barrier of the slot, in the byte's CTA, and the byte lies in that
slot's tiles. -/
theorem copy_write_facts {Q L m X ref a l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (w : X.Intent ref a true) (cov : a.Covers l)
    (async : ∀ g k, ref ≠ .thread (g,k)) :
    ∃ g k pc addr sp x y z, ∃ σ : Fin 3, ref = .async (g,k) (.write (.load x y z)) ∧
      X.get (g,k) = some ⟨pc,.tensorIssue addr sp⟩ ∧
      sp.mbar = Iface.kvReadyLoc L (g/L.block) σ ∧ l.cta = g/L.block ∧
      Iface.InSlot L σ.val l.addr ∧ TensorCopy.writeLoc sp x y z = some l := by
  rcases Lib.write_intents hX w with ⟨⟨g,k⟩,pc,bs,rfl,get⟩|
    ⟨⟨g,k⟩,x,y,z,addr,sp,rfl,⟨pc,issue⟩,byte,size⟩
  · exact (async g k rfl).elim
  · have hl := loc_eq cov size
    rw [← hl] at byte
    rcases tensor_issue_site hX issue with pre|wk
    · obtain ⟨σ,bar,dest⟩ := Prologue.Export.preload_dest hp hX issue pre
      obtain ⟨cta,slot⟩ := dest byte
      exact ⟨g,k,pc,addr,sp,x,y,z,σ,rfl,issue,bar,cta,slot,byte⟩
    · obtain ⟨σ,bar,dest⟩ := Loader.Export.copy_dest hp hX hf issue wk
      obtain ⟨cta,slot,_⟩ := dest byte
      exact ⟨g,k,pc,addr,sp,x,y,z,σ,rfl,issue,bar,cta,slot,byte⟩

/-- No thread writes a ring byte, so a write of one is asynchronous. -/
theorem kv_async_write {Q L m X ref a l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (w : X.Intent ref a true)
    (cov : a.Covers l) (kv : Iface.InKv L l) : ∀ g k, ref ≠ .thread (g,k) := by
  intro g k heq
  obtain ⟨space,lo,hi⟩ := kv
  rcases Lib.write_intents hX w with ⟨⟨g',k'⟩,pc,bs,rfl,get⟩|⟨_,_,_,_,_,_,rfl,_⟩
  · obtain ⟨hs,_,alo,ahi⟩ := cov
    exact kv_no_thread_write hp hX get (hs.symm.trans space) (b := l.addr-L.sharedBase)
      (by omega) (by omega) (by omega) (by omega)
  · cases heq

/-- **A write of a ring byte is a tensor copy of its slot.** -/
theorem kv_write_facts {Q L m X ref a l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (w : X.Intent ref a true) (cov : a.Covers l) (kv : Iface.InKv L l) :
    ∃ g k pc addr sp x y z, ∃ σ : Fin 3, ref = .async (g,k) (.write (.load x y z)) ∧
      X.get (g,k) = some ⟨pc,.tensorIssue addr sp⟩ ∧
      sp.mbar = Iface.kvReadyLoc L (g/L.block) σ ∧ l.cta = g/L.block ∧
      Iface.InSlot L σ.val l.addr ∧ TensorCopy.writeLoc sp x y z = some l :=
  copy_write_facts hp hX hf w cov (kv_async_write hp hX w cov kv)

/-- **A read of a byte of the rings or the base word that is an MMA's is its B operand read**
in one slot of the issuer's CTA, the issuer a winning lane of warp seven, with the ready polls
and empty commits of the slot. -/
theorem ring_read_facts {Q L m X ref a l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (r : X.Intent ref a false) (cov : a.Covers l) (ring : InRing L l)
    (mma : ∃ i b j, ref = .async i (.mmaRead b j)) :
    ∃ g k isB idx pc dst s acc mask, ∃ σ : Fin 3,
      ref = .async (g,k) (.mmaRead isB idx) ∧
      X.get (g,k) = some ⟨pc,.tc (.mma dst s acc mask)⟩ ∧ g%L.block/32 = 7 ∧
      Elected ((X.tr g).take k) (laneOf L g) ∧ l.cta = g/L.block ∧ Iface.InSlot L σ.val l.addr ∧
      ∃ T n, T ≤ n ∧ n < V5.pollRound 2462 ((X.tr g).take k) ∧ n%3 = σ.val ∧
        ∀ j, j<k → ∀ sp, X.get (g,j) = some ⟨2546,.tc (.commit sp)⟩ →
          V5.pollRound 2510 ((X.tr g).take j) ≤ T := by
  obtain ⟨space,lo,hi⟩ := ring
  obtain ⟨⟨g,k⟩,isB,idx,rfl⟩ := mma
  obtain ⟨_,size,foot⟩ := r
  rcases foot with ⟨dst,s,acc,mask,⟨pc,get⟩,byte⟩|⟨c,_,_,cp,_⟩
  · have hl := loc_eq cov size
    rw [← hl] at byte
    obtain ⟨warp,elected,σ,slot,credit⟩ := Mma.Export.read_slot hp hX hf words get
    obtain ⟨_,_,tile⟩ := Mma.Export.operands_all hp hX hf get
    cases isB
    · obtain ⟨_,_,range⟩ := tile .a idx l byte
      omega
    · obtain ⟨cta,inslot⟩ := slot idx l byte
      exact ⟨g,k,true,idx,pc,dst,s,acc,mask,σ,rfl,get,warp,elected,cta,inslot,credit⟩
  · exact (Lib.no_cp hX (g,k) c cp).elim

/-- **A read of a ring byte is an MMA's B operand read.** -/
theorem kv_read_facts {Q L m X ref a l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (r : X.Intent ref a false) (cov : a.Covers l) (kv : Iface.InKv L l) :
    ∃ g k isB idx pc dst s acc mask, ∃ σ : Fin 3,
      ref = .async (g,k) (.mmaRead isB idx) ∧
      X.get (g,k) = some ⟨pc,.tc (.mma dst s acc mask)⟩ ∧ g%L.block/32 = 7 ∧
      Elected ((X.tr g).take k) (laneOf L g) ∧ l.cta = g/L.block ∧ Iface.InSlot L σ.val l.addr ∧
      ∃ T n, T ≤ n ∧ n < V5.pollRound 2462 ((X.tr g).take k) ∧ n%3 = σ.val ∧
        ∀ j, j<k → ∀ sp, X.get (g,j) = some ⟨2546,.tc (.commit sp)⟩ →
          V5.pollRound 2510 ((X.tr g).take j) ≤ T := by
  obtain ⟨space,lo,hi⟩ := kv
  exact ring_read_facts hp hX hf words r cov (.of_kv ⟨space,lo,hi⟩)
    (kv_reader hp hX r cov space lo hi)

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.OperandRead -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX

/-- Each pending operand read already lies below the scratch words and
initializers. The descriptor fixes its address before an operand is observed. -/
theorem operand_byte {Q L m X i side j l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (foot : X.MmaFootprint i side j l) :
    l.space=.shared ∧ L.sharedBase≤l.addr ∧ l.addr<L.sharedBase+212992 := by
  rcases foot with ⟨dst,s,acc,mask,⟨pc,get⟩,byte⟩|⟨c,_,_,cp,_⟩
  · obtain ⟨g,k⟩ := i
    obtain ⟨_,tile⟩ := Mma.Export.operands hp hX hf get
    cases side
    · obtain ⟨sp,lo,hi⟩ := tile .a j l byte
      exact ⟨sp,by omega,hi⟩
    · obtain ⟨sp,lo,hi⟩ := tile .b j l byte
      exact ⟨sp,lo,by omega⟩
  · exact (Lib.no_cp hX i c cp).elim

/-- No memory intent, pending or performed, can overlap any of the initializer
bytes or the preceding alignment gap. -/
theorem arena_clear {Q L m X ref a w l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (intent : X.Intent ref a w) (cov : a.Covers l) (sp : l.space=.shared)
    (lo : L.sharedBase+213008≤l.addr) (hi : l.addr<L.sharedBase+213336) : False := by
  cases w with
  | true => exact no_arena_write hp hX intent cov sp lo hi
  | false =>
    obtain ⟨u,side,j,rfl⟩ := arena_reader hp hX intent cov sp lo hi
    obtain ⟨_,size,foot⟩ := intent
    have bounds := operand_byte hp hX hf foot
    obtain ⟨_,_,_,end'⟩ := cov
    omega

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.QueryOrder -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX PTX.Proof

/-- Every write intent at a byte of the query tile is a query store of a default-partition lane
at the address its lane and store number fix. -/
theorem query_store_facts {Q L m X ref a l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (intent : X.Intent ref a true) (cov : a.Covers l) (inq : Iface.InQ L l) :
    ∃ g k bs, ∃ i : Fin 8, ∃ j : Fin 4, ref=.thread (g,k) ∧
      X.get (g,k)=some ⟨526+6*i.val,.wr a bs⟩ ∧ g%L.block<128 ∧
      a.loc=⟨.shared,g/L.block,L.sharedBase+Lib.qSwz (g%L.block)+(196608+2048*Lib.qGroup i)+
        4*j.val⟩ ∧ a.size=4 := by
  obtain ⟨sp,ct,lo,hi⟩ := cov
  obtain ⟨space,qlo,qhi⟩ := inq
  rcases Lib.write_intents hX intent with ⟨⟨g,k⟩,pc,bs,rfl,get⟩|⟨i,x,y,z,addr,s,_,issue,atByte,size⟩
  · obtain ⟨i,rfl⟩ := query_writers hp hX get (b := l.addr-L.sharedBase) (sp.symm.trans space)
      (by omega) (by omega) (by omega) (by omega)
    obtain ⟨⟨j,loc⟩,size,_⟩ := Prologue.Export.query_store hp hX i get
    exact ⟨g,k,bs,i,j,rfl,get,Prologue.Export.query_lane hp hX hf get,loc,size⟩
  · have miss := outside_tiles (l := a.loc) hp hX (by omega) (by omega)
    exact (miss ⟨i,addr,s,issue,x,y,z,atByte⟩).elim

/-- Every read intent at a byte of the query tile is an operand read of an MMA issued in the
byte's CTA. -/
private theorem read_facts {Q L m X ref a l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (intent : X.Intent ref a false) (cov : a.Covers l) (inq : Iface.InQ L l) :
    ∃ h f pc dst s acc mask side j, ref=.async (h,f) (.mmaRead side j) ∧
      X.get (h,f)=some ⟨pc,.tc (.mma dst s acc mask)⟩ ∧ (2462≤pc ∧ pc≤2553) ∧
      l.cta=h/L.block := by
  obtain ⟨space,qlo,qhi⟩ := inq
  obtain ⟨i,side,j,rfl⟩ := query_reader hp hX intent cov space qlo qhi
  obtain ⟨h,f⟩ := i
  obtain ⟨_,size,foot⟩ := intent
  rcases foot with ⟨dst,s,acc,mask,⟨pc,get⟩,byte⟩|⟨c,_,_,cp,_⟩
  · obtain ⟨_,range,tile⟩ := Mma.Export.operands_all hp hX hf get
    obtain ⟨_,own,_⟩ := tile _ _ _ byte
    exact ⟨h,f,pc,dst,s,acc,mask,side,j,rfl,get,range,cov.2.1.trans own⟩
  · exact (Lib.no_cp hX (h,f) c cp).elim

/-- A query store is ordered before the operand read of an MMA at the same byte. -/
theorem query_write_read {Q L m X sref rref a b l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hw : X.Intent sref a true) (hr : X.Intent rref b false) (ha : a.Covers l)
    (hb : b.Covers l) (inq : Iface.InQ L l) : ByteCausality L X l sref rref := by
  obtain ⟨g,k,bs,i,j,rfl,get,lane,loc,_⟩ := query_store_facts hp hX hf hw ha inq
  obtain ⟨h,f,pc,dst,s,acc,mask,side,idx,rfl,mma,range,own⟩ := read_facts hp hX hf hr hb inq
  have cta : l.cta=g/L.block := by
    have := ha.2.1
    rw [loc] at this
    exact this
  have space : l.space=.shared := inq.1
  refine .direct ⟨⟨b,false,hr,hb⟩,.inl ?_⟩
  exact query_proxy hp hX get lane mma range (cta.symm.trans own) space cta

/-- **The conflicting accesses of the query tile are ordered**: two stores of one byte are one
lane's, in program order; a store precedes every MMA operand read of the byte through its lane's
proxy fence and barrier one. -/
theorem query_ordered {Q L m X} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) :
    ByteOrdered L X (Iface.InQ L) := by
  rintro e f a b l ⟨ne,we,wf,he,hf',w,ov⟩ ha hb inq _
  cases we <;> cases wf
  · simp only [Bool.false_eq_true,or_self] at w
  · exact .inr (query_write_read hp hX hf hf' he hb ha inq)
  · exact .inl (query_write_read hp hX hf he hf' ha hb inq)
  · have ha' := ha
    have hb' := hb
    obtain ⟨g,k,bs,i,j,rfl,get,lane,loc,sz⟩ := query_store_facts hp hX hf he ha inq
    obtain ⟨g',k',bs',i',j',rfl,get',lane',loc',sz'⟩ := query_store_facts hp hX hf hf' hb inq
    obtain ⟨_,cta,lo,hi⟩ := ha
    obtain ⟨_,cta',lo',hi'⟩ := hb
    rw [loc] at cta lo hi
    rw [loc'] at cta' lo' hi'
    rw [sz] at hi
    rw [sz'] at hi'
    simp only at cta cta' lo hi lo' hi'
    have key := Lib.qOff_inj (m := i.val) (m' := i'.val) (t := g%L.block) (t' := g'%L.block)
      (w := j.val) (w' := j'.val)
      (b := l.addr-(L.sharedBase+Lib.qSwz (g%L.block)+(196608+2048*Lib.qGroup i)+4*j.val))
      (b' := l.addr-(L.sharedBase+Lib.qSwz (g'%L.block)+(196608+2048*Lib.qGroup i')+
        4*j'.val)) i.isLt i'.isLt (by omega) (by omega) j.isLt j'.isLt (by omega) (by omega)
      (by omega)
    obtain ⟨rfl,-,-⟩ : g=g' ∧ True ∧ True := by
      refine ⟨?_,trivial,trivial⟩
      have h1 := Nat.div_add_mod g L.block
      have h2 := Nat.div_add_mod g' L.block
      have h3 : g/L.block=g'/L.block := cta.symm.trans cta'
      rw [←h1,←h2,h3,key.1]
    have distinct : k≠k' := by
      rintro rfl
      exact ne rfl
    have access : X.Access (g,k) a true := he
    have access' : X.Access (g,k') b true := hf'
    rcases Nat.lt_or_gt_of_ne distinct with lt|gt
    · exact .inl (.direct (.inl (.single (.inl (po_of_overlap access access' rfl lt
        ⟨l,ha',hb'⟩)))))
    · exact .inr (.direct (.inl (.single (.inl (po_of_overlap access' access rfl gt
        ⟨l,hb',ha'⟩)))))

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.ScratchPublish -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

/-- Ordinal of the next barrier zero, in the prefix before the event at k. -/
abbrev barOrdinal (X : Execution) (g k : Nat) :=
  ((X.tr g).take k).countP (Execution.isBarId 0)

/-- A counted barrier that a data lane has passed supplies an actual arrival by
each data peer that did not exit before this ordinal. -/
theorem data_arrival {Q L m X g h j pc cnt} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (sync : X.IsBarrier (g,j) 0 cnt pc)
    (passed : j+1<(X.tr g).length) (lg : g%L.block<128) (lh : h%L.block<128)
    (cta : h/L.block=g/L.block)
    (ex : ∀ k p, X.get (h,k)=some ⟨p,.exit⟩ → barOrdinal X g j < barOrdinal X h k) :
    ∃ i p c, X.IsBarrier (h,i) 0 c p ∧ barOrdinal X h i=barOrdinal X g j := by
  apply BarOrder.Phase.D_member_arrival (f := (g,j)) hX (Export.barZeroSources hp hX)
    (by simp [CtaBarrier.warps,hp.block]) (Finset.card_range _)
    (by simp [CtaBarrier.warps,hp.block]) (by simp [CtaBarrier.target]) sync passed
    (Finset.mem_range.mpr (by dsimp; omega)) cta (Finset.mem_range.mpr (by omega))
  rintro ⟨k,p,get⟩
  obtain ⟨i,p,c,mode,_,ev,ord⟩ := BarOrder.nth_bar (Nat.succ_le_of_lt (ex k p get))
  obtain ⟨rfl,_⟩ := Lib.recorded_bar hX hp.block ev
  exact ⟨i,p,c,ev,ord⟩

/-- Read one byte of the word exchanged at a given publishing generation. The
per-generation induction only has to identify the publishing pc in the selected
warp and place that warp's exits. The reads-from and causality witnesses follow. -/
theorem published_scratch_byte {Q L m X g h k ac bs byte} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (read : X.get (g,k)=some ⟨2252,.rd ac bs⟩)
    (within : byte < ac.size) (lg : g%L.block<128) (lh : h%L.block<128)
    (cta : h/L.block=g/L.block) (warp : h%L.block/32=g%L.block%4)
    (atGen : ∀ i p c, X.IsBarrier (h,i) 0 c p → barOrdinal X h i+1=barOrdinal X g k → p=2251)
    (ex : ∀ v p, X.get (h,v)=some ⟨p,.exit⟩ → barOrdinal X g k≤barOrdinal X h v) :
    ∃ v dst ys t u acc data, X.get (h,v)=some ⟨2250,.wr dst ys⟩ ∧
      X.rf (.thread (g,k)) byte=some (.thread (t,u)) ∧ X.get (t,u)=some ⟨2250,.wr acc data⟩ ∧
      t/L.block=g/L.block ∧ t%L.block/32%4=g%L.block%4 ∧ bs[byte]?=some data[byte]? ∧
      ¬baseCausality L X (t,u) (h,v) ∧ ¬baseCausality L X (g,k) (t,u) := by
  obtain ⟨j,rfl,sync⟩ := Softmax.Export.read_sync hp hX read
  have count : barOrdinal X g (j+1)=barOrdinal X g j+1 := by
    unfold barOrdinal
    rw [List.take_add_one,show (X.tr g)[j]? = _ from sync,List.countP_append]
    rfl
  obtain ⟨i,p,c,bar,ord⟩ := data_arrival hp hX sync (List.getElem?_eq_some_iff.mp read).1
    lg lh cta (fun v p get => by have := ex v p get; omega)
  obtain rfl := atGen i p c bar (by omega)
  obtain ⟨v,dst,ys,left,store⟩ := Softmax.Export.sync_store hp hX bar
  have ⟨addr,size⟩ := Softmax.Export.scratch_store hp hX store
  have ⟨whereRead,width⟩ := Softmax.Export.scratch_read hp hX read
  have cov : dst.Covers (ac.loc.at byte) := by
    unfold Acc.Covers
    rw [addr,whereRead,cta,warp,Nat.mod_mod,size]
    refine ⟨rfl,rfl,Nat.le_add_right ..,Nat.add_lt_add_left (by omega) _⟩
  obtain ⟨t,u,a,data,rf,get,ct,idx,val,old,later⟩ :=
    scratch_byte hp hX read store bar sync lg lh cta ord (by omega) (by omega) within cov
  exact ⟨v,dst,ys,t,u,a,data,store,rf,get,ct,idx,val,old,later⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.ScratchPlace -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX PTX.Proof PTX.V5.Domain
open PTX.V5.Core (get_source)

private def oddWrite (op : Op) : Bool :=
  storeSpace op == some .local || storeSpace op == some .const || (dynamicAccess op && writeOp op)

private theorem odd_sites : OpPcsFast kernel.code oddWrite [570,571,2848]=true := by
  decide +kernel

/-- No thread writes local or constant memory: the three dynamic stores write the shared window
and every static one names shared or global memory. -/
theorem write_space {Q L m X g k pc a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (get : X.get (g,k)=some ⟨pc,.wr a bs⟩) :
    a.loc.space=.shared ∨ a.loc.space=.global := by
  by_contra bad
  push Not at bad
  obtain ⟨_,none⟩|⟨_,_,_,_,code,fire⟩ := get_source hX get
  · cases none
  have hit := OpPcsFast.mem odd_sites code (by
    rcases fires_write_space fire rfl with static|dynamic
    · cases hs : a.loc.space <;> simp_all [oddWrite]
    · simp [oddWrite,dynamic,fires_write_op fire rfl])
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · obtain ⟨loc,_⟩ := Lib.role_word hp hX get (.inl ⟨rfl,rfl⟩)
    rw [loc] at bad
    exact bad.1 rfl
  · obtain ⟨_,_,_,loc,_⟩ := Prologue.Export.pair_bytes hp hX get
    rw [loc] at bad
    exact bad.1 rfl
  · obtain ⟨loc,_⟩ := Lib.role_word hp hX get (.inr ⟨rfl,rfl⟩)
    rw [loc] at bad
    exact bad.1 rfl

/-- **A write of a byte outside the global space, the role word, the mbarriers, the query tile and
the rings is a write of the count pair or the scratch words.** -/
theorem write_place {Q L m X ref a l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (w : X.Intent ref a true) (cov : a.Covers l) (ng : l.space≠.global)
    (off : ¬(Iface.InRole L l ∨ Iface.InQ L l ∨ Iface.InKv L l ∨ Iface.InBase L l)) :
    Iface.InCount L l ∨ Iface.InScratch L l := by
  simp only [Iface.InRole,Iface.InQ,Iface.InKv,Iface.InBase,Iface.InCount,Iface.InScratch,
    not_or] at off ⊢
  rcases Lib.write_intents hX w with ⟨⟨g,k⟩,pc,bs,rfl,get⟩|
      ⟨⟨g,k⟩,x,y,z,addr,sp,eq,⟨pc,issue⟩,byte,_⟩
  · have shared : l.space=.shared := by
      rcases write_space hp hX get with h|h
      · exact cov.1.trans h
      · exact (ng (cov.1.trans h)).elim
    have own : a.loc.space=.shared := cov.1.symm.trans shared
    obtain ⟨_,_,lo,hi⟩ := cov
    obtain ⟨base,h⟩ := writer_at hp hX get own lo hi
    simp only [shared,true_and] at off ⊢
    rcases h with ⟨h1,-⟩|⟨h1,h2,-⟩|⟨h1,h2,-⟩|⟨h1,h2,-⟩ <;> omega
  · have async : ∀ g' k', ref≠.thread (g',k') := by
      rintro g' k' h
      rw [eq] at h
      cases h
    obtain ⟨_,_,_,_,_,_,_,_,σ,_,_,_,_,slot,_⟩ := copy_write_facts hp hX hf w cov async
    have ⟨_,shared,_⟩ := (tensor_box hp hX issue).1
    simp only [TensorCopy.writeLoc,Option.map_eq_some_iff] at byte
    obtain ⟨_,_,loc⟩ := byte
    have own : l.space=.shared := cov.1.trans (by rw [← loc]; exact shared)
    have := Iface.inSlot_kv σ.isLt slot
    simp only [own,true_and] at off
    exfalso
    omega

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.GlobalReads -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX PTX.Proof
open PTX.V5.Domain
open PTX.V5.Core (get_source)
open PTX.Kernels.InklingRelDecode.Proof.Lib (loadSpace readOp fires_read_loc fires_read_op)

private def globalLoadOp (op : Op) : Bool := loadSpace op == some .global

private def dynamicRead (op : Op) : Bool := dynamicAccess op && readOp op

private theorem global_sites :
    OpPcsFast kernel.code globalLoadOp Assumptions.inputReadSites = true := by decide +kernel

private theorem dynamic_sites : OpPcsFast kernel.code dynamicRead [13,2340,2345,2423] = true := by
  decide +kernel

private def Site (p : Nat) : Bool :=
  p == 34 || p == 37 || p == 41 || p == 197 || p == 220 || p == 241 || p == 262 || p == 283 ||
    p == 304 || (388 ≤ p && p ≤ 514 && p % 2 == 0) || (680 ≤ p && p ≤ 806 && p % 2 == 0) ||
    (1124 ≤ p && p ≤ 1250 && p % 2 == 0) || p == 2382 || p == 2399

private theorem site_shape : Assumptions.inputReadSites.all Site = true := by decide +kernel

/-- **A read at one of the 203 sites reads input bytes**, whether it is in the trace or is the
read its lane is about to perform. -/
public theorem occurs_input {Q L m X g k pc a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : Occurs L X g k ⟨pc,.rd a bs⟩) (site : pc ∈ Assumptions.inputReadSites) :
    Iface.InputAcc Q a := by
  have shape := List.all_eq_true.mp site_shape pc site
  simp only [Site, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at shape
  have hu : ∀ f, (⟨pc,.rd a bs⟩ : Event).kind ≠ .ub f := fun _ => nofun
  rcases shape with ((((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|⟨⟨h1,h2⟩,h3⟩)|⟨⟨h1,h2⟩,h3⟩)|
    ⟨⟨h1,h2⟩,h3⟩)|h)|h
  · exact Prologue.Export.request_address hp hX hf he (by omega)
  · exact Prologue.Export.request_address hp hX hf he (by omega)
  · exact Prologue.Export.request_address hp hX hf he (by omega)
  · exact Prologue.Export.block_address hp hX hf he (by omega)
  · exact Prologue.Export.block_address hp hX hf he (by omega)
  · exact Prologue.Export.block_address hp hX hf he (by omega)
  · exact Prologue.Export.block_address hp hX hf he (by omega)
  · exact Prologue.Export.block_address hp hX hf he (by omega)
  · exact Prologue.Export.block_address hp hX hf he (by omega)
  · exact Prologue.Export.query_read_address hp hX hf he ⟨⟨(pc - 388) / 2, by omega⟩,
      by show pc = 388 + 2 * ((pc - 388) / 2); omega⟩
  · exact Softmax.Export.bias_address hp hX hf he (.inl ⟨⟨(pc - 680) / 2, by omega⟩,
    by show pc = 680 + 2 * ((pc - 680) / 2); omega⟩)
  · exact Softmax.Export.bias_address hp hX hf he (.inr ⟨⟨(pc - 1124) / 2, by omega⟩,
    by show pc = 1124 + 2 * ((pc - 1124) / 2); omega⟩)
  · exact Loader.Export.page_address hp hX hf
      (Export.loader_warp_occ hp hX hf he hu (by change 2344 < pc; omega)
        (by change pc < 2422; omega)) he (by omega)
  · exact Loader.Export.page_address hp hX hf
      (Export.loader_warp_occ hp hX hf he hu (by change 2344 < pc; omega)
        (by change pc < 2422; omega)) he (by omega)

private theorem thread_input {Q L m X g k pc a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k) = some ⟨pc,.rd a bs⟩) (sp : a.loc.space = .global) : Iface.InputAcc Q a := by
  obtain ⟨_,bad⟩|⟨t,ins,u,_,code,fire⟩ := get_source hX he
  · cases bad
  have listed : pc ∈ Assumptions.inputReadSites ∨ pc ∈ [13,2340,2345,2423] := by
    rcases fires_read_loc fire rfl with ⟨eq,_⟩|dyn
    · exact .inl (OpPcsFast.mem global_sites code (by simp [globalLoadOp, eq, sp]))
    · exact .inr (OpPcsFast.mem dynamic_sites code
        (by simp [dynamicRead, dyn, fires_read_op fire rfl]))
  rcases listed with sites | dyn
  · exact occurs_input hp hX hf (.inl he) sites
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at dyn
    rcases dyn with rfl|rfl|rfl|rfl
    · obtain ⟨loc,_⟩ := Startup.Export.base_address hp hX he
      rw [loc] at sp; cases sp
    · obtain ⟨_,_,_,loc⟩ := Dispatch.Export.role_address hp hX he
      rw [loc] at sp; cases sp
    · obtain ⟨j,_,loc,_⟩ := Export.pair_address hp hX he (by simp)
      rw [loc] at sp; cases sp
    · obtain ⟨j,_,loc,_⟩ := Export.pair_address hp hX he (by simp)
      rw [loc] at sp; cases sp

private theorem covered_input {Q : Params} {a : Acc} {l : Loc} (inp : Iface.InputAcc Q a)
    (cover : a.Covers l) (sp : l.space = .global) : Iface.InInput Q l := by
  obtain ⟨_,cta0,rd⟩ := inp
  obtain ⟨space,cta,lo,hi⟩ := cover
  refine ⟨sp, by omega, ?_⟩
  have := rd (l.addr - a.loc.addr) (by omega)
  have e : a.loc.addr + (l.addr - a.loc.addr) = l.addr := by omega
  rwa [e] at this

/-- **Every global byte an access reads is an input byte.** The thread loads are the 203
sites; the tensor loads' sources are the rows `TensorInputBytes` owes; the MMA operand reads
are shared. -/
public theorem global_reads {Q L m X} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (inputs : TensorInputBytes Q X) : Iface.GlobalReads Q X := by
  intro ref a l intent cover sp
  have hsp : a.loc.space = .global := cover.1.symm.trans sp
  rcases Lib.read_intents hX intent with ⟨i,pc,bs,rfl,get⟩|⟨i,isB,j,rfl,foot⟩|
    ⟨i,x,y,z,addr,s,rfl,issue,loc,size⟩
  · obtain ⟨g,k⟩ := i
    exact covered_input (thread_input hp hX hf get hsp) cover sp
  · have := operand_byte hp hX hf foot
    rw [this.1] at hsp
    cases hsp
  · rw [TensorCopy.readLoc_source] at loc
    obtain ⟨slot,_,hs⟩ := Option.bind_eq_some_iff.mp loc
    revert hs
    cases hsrc : TensorCopy.source s slot with
    | fill => simp
    | global address =>
      intro hs
      have eq : a.loc = ⟨.global, 0, address⟩ := (Option.some.inj hs).symm
      have hit := inputs i addr s issue slot address hsrc
      exact covered_input ⟨by rw [eq], by rw [eq], fun j hj => by
        obtain rfl : j = 0 := by omega
        rw [eq]
        exact hit⟩ cover sp

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.RoleOrder -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX.V5.Core (b32)
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.Proof

private abbrev phase_RoleOrder (X : Execution) (i : EvId) :=
  ((X.tr i.1).take i.2).countP (Execution.isBarId 1)

private def payload (n : Nat) := (b32 (if n=0 then 16777730 else 50529027)).toBytes

private structure Touch (L : Launch) (X : Execution) (i : EvId) (w : Bool) (a : Acc) (l : Loc) :
    Prop where
  launched : i.1<L.threads
  present : i.2<(X.tr i.1).length
  cta : i.1/L.block=l.cta
  same : phase_RoleOrder X (i.1,i.2+1)=phase_RoleOrder X i
  version : if w then phase_RoleOrder X i%3=0 else phase_RoleOrder X i%3=1
  value : w=true → a=Lib.wordAcc ⟨.shared,l.cta,L.sharedBase+213336⟩ ∧
    X.MemWrites (.thread i) a (payload (phase_RoleOrder X i))

private theorem phase_same {X g k e} (get : X.get (g,k)=some e)
    (quiet : Execution.isBarId 1 e=false) :
    phase_RoleOrder X (g,k+1)=phase_RoleOrder X (g,k) := by
  unfold phase_RoleOrder
  simp only
  rw [List.take_add_one,show (X.tr g)[k]?=_ from get,List.countP_append]
  simp [quiet]

private theorem touch {Q L m X ref a w l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (intent : X.Intent ref a w)
    (cov : a.Covers l) (loc : Iface.InRole L l) : ∃ i, ref=.thread i ∧ Touch L X i w a l := by
  obtain ⟨sp,lo,hi⟩ := loc
  rcases Execution.shared_intent intent cov sp with
    ⟨⟨g,k⟩,rfl,acc⟩|⟨i,b,j,rfl⟩|⟨i,x,y,z,rfl⟩|⟨i,x,y,z,rfl⟩|⟨_,_,_,_,_,⟨_,get⟩,_⟩|
      ⟨_,_,_,_,⟨_,get⟩⟩|⟨_,_,⟨_,get⟩⟩
  · refine ⟨_,rfl,?_⟩
    rcases acc with ⟨bs,⟨pc,get⟩,rfl⟩|⟨bs,⟨pc,get⟩,rfl⟩|⟨old,new,pc,get⟩
    · have tag := (read_outside_arena hp hX get cov sp).resolve_left (by omega)
      obtain rfl := tag.2
      obtain ⟨_,_,_,addr⟩ := Dispatch.Export.role_address hp hX get
      have ct := cov.2.1
      rw [addr] at ct
      exact ⟨V5.Frame.lt_of_get hX get,(List.getElem?_eq_some_iff.mp get).1,ct.symm,
        phase_same get rfl,Export.publication_read hp hX get (.inl rfl),nofun⟩
    · obtain ⟨sp',ct,first,last⟩ := cov
      have sites := (publication_writers (b := l.addr-L.sharedBase) hp hX get (sp' ▸ sp)
        (by omega) (by omega)).2 (by omega) (by omega)
      rcases sites with rfl|rfl
      all_goals
        first
          | obtain ⟨addr,bytes⟩ := Lib.role_word hp hX get (.inl ⟨rfl,rfl⟩)
          | obtain ⟨addr,bytes⟩ := Lib.role_word hp hX get (.inr ⟨rfl,rfl⟩)
        rw [addr] at ct
        change l.cta=g/L.block at ct
        refine ⟨V5.Frame.lt_of_get hX get,(List.getElem?_eq_some_iff.mp get).1,ct.symm,
          phase_same get rfl,?_,fun _ => ⟨ct ▸ addr,?_⟩⟩
      · have ph : phase_RoleOrder X (g,k)=0 := Export.publication_store hp hX get rfl
        rw [ph]
        decide
      · have ph : phase_RoleOrder X (g,k)=0 := Export.publication_store hp hX get rfl
        rw [ph]
        exact .inl ⟨_,bytes ▸ get⟩
      · have ph : phase_RoleOrder X (g,k)=3 := Export.publication_store hp hX get rfl
        rw [ph]
        decide
      · have ph : phase_RoleOrder X (g,k)=3 := Export.publication_store hp hX get rfl
        rw [ph]
        exact .inl ⟨_,bytes ▸ get⟩
    · have wr : X.Intent (.thread (g,k)) a true := .inr (.inr ⟨old,new,pc,get⟩)
      rcases Lib.write_intents hX wr with ⟨i,q,bs,eq,h⟩|⟨_,_,_,_,_,_,eq,_⟩
      · cases eq
        rw [get] at h
        cases h
      · cases eq
  · obtain ⟨_,size,foot⟩ := intent
    have lim := operand_byte hp hX hf foot
    obtain ⟨_,_,_,end'⟩ := cov
    omega
  · obtain ⟨_,_,_,⟨_,get⟩,_⟩ := intent
    exact (Lib.no_tensorStore hX get).elim
  · obtain ⟨_,sp',addr,issue,byte,size⟩ := intent
    have := cov.2.2
    exact (outside_tiles (l := a.loc) hp hX (by omega) (by omega)
      ⟨i,addr,sp',issue,x,y,z,byte⟩).elim
  · exact (Lib.no_clc hX get).elim
  · exact (Lib.no_copy hX get).elim
  · exact (Lib.no_bulkPrefetch hX get).elim

/-- The two role-word publications and both dispatch reads are ordered by barrier
one. Writers of one generation store the identical four bytes. -/
theorem role_ordered {Q L m X} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) : ByteOrdered L X (Iface.InRole L) := by
  rintro e f a b l ⟨_,we,wf,he,hf',write,_⟩ ha hb role diff
  obtain ⟨i,rfl,ti⟩ := touch hp hX hf he ha role
  obtain ⟨j,rfl,tj⟩ := touch hp hX hf hf' hb role
  have edge {i j a b w v} (x : Touch L X i w a l) (y : Touch L X j v b l)
      (lt : phase_RoleOrder X i < phase_RoleOrder X j)
          : ByteCausality L X l (.thread i) (.thread j) := by
    apply ByteCausality.direct
    apply Or.inl
    apply publication_handoff hp hX i.1 j.1 i.2 j.2
      ⟨x.launched,y.launched,x.cta.trans y.cta.symm⟩ y.present
    exact x.same.trans_lt lt
  rcases lt_trichotomy (phase_RoleOrder X i) (phase_RoleOrder X j) with lt|eq|gt
  · exact .inl (edge ti tj lt)
  · exfalso
    apply diff
    have vi := ti.version
    have vj := tj.version
    rw [eq] at vi
    have both : we=true ∧ wf=true := by
      cases we <;> cases wf <;> simp_all
    obtain ⟨rfl,rfl⟩ := both
    obtain ⟨ai,wi⟩ := ti.value rfl
    obtain ⟨aj,wj⟩ := tj.value rfl
    refine ⟨he,hf',by rw [ai,aj]; exact ⟨rfl,rfl⟩,?_⟩
    intro xs ys wx wy
    rw [(wx.unique wi).2,(wy.unique wj).2,eq]
  · exact .inr (edge tj ti gt)

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Shared.ScratchSize -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX

/-- **The accesses of a scratch or count byte** are thread accesses: the stores of the count pair
(pc 571) and of the softmax words (pc 2250), the loads of the softmax words (pc 2252) and of the
workers' count pair (pcs 2345, 2423), each of one aligned word. -/
theorem scratch_access {Q L m X ref a w l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hi : X.Intent ref a w)
    (hc : a.Covers l) (sp : l.space=.shared)
    (lo : L.sharedBase+212992≤l.addr) (end' : l.addr<L.sharedBase+213008) :
    ∃ g k j, ref=.thread (g,k) ∧ a.loc.addr=L.sharedBase+212992+4*j ∧ a.size=4 ∧
      a.loc.cta=g/L.block ∧
      ((w=true ∧ ∃ pc bs, X.get (g,k)=some ⟨pc,.wr a bs⟩ ∧ (pc=571 ∨ pc=2250)) ∨
       (w=false ∧ ∃ pc bs, X.get (g,k)=some ⟨pc,.rd a bs⟩ ∧ (pc=2252 ∨ pc=2345 ∨ pc=2423))) := by
  obtain ⟨space,ct,start,stop⟩ := hc
  cases w with
  | true =>
    rcases Lib.write_intents hX hi with ⟨⟨g,k⟩,pc,bs,rfl,get⟩|⟨i,x,y,z,addr,s,_,issue,byte,size⟩
    · have sites := (publication_writers (b := l.addr-L.sharedBase) hp hX get (space ▸ sp)
        (by omega) (by omega)).1 (by omega) (by omega)
      have place : ∃ j, a.loc.addr=L.sharedBase+212992+4*j ∧ a.size=4 ∧ a.loc.cta=g/L.block := by
        rcases sites with rfl|rfl
        · obtain ⟨j,_,sz,loc,_⟩ := Prologue.Export.pair_bytes hp hX get
          exact ⟨j.val,loc ▸ rfl,sz,by rw [loc]⟩
        · obtain ⟨loc,sz⟩ := Softmax.Export.scratch_store hp hX get
          exact ⟨_,by rw [loc,Nat.mul_comm (g%L.block/32%4)],sz,by rw [loc]⟩
      obtain ⟨j,al,sz,own⟩ := place
      exact ⟨g,k,j,rfl,al,sz,own,.inl ⟨rfl,pc,bs,get,sites⟩⟩
    · exact (outside_tiles (l := a.loc) hp hX (by omega) (by omega)
        ⟨i,addr,s,issue,x,y,z,byte⟩).elim
  | false =>
    rcases Execution.shared_intent hi ⟨space,ct,start,stop⟩ sp with
      ⟨⟨g,k⟩,rfl,acc⟩|⟨i,b,j,rfl⟩|⟨i,x,y,z,rfl⟩|⟨i,x,y,z,rfl⟩|⟨_,_,_,_,_,⟨_,get⟩,_⟩|
        ⟨_,_,_,_,⟨_,get⟩⟩|⟨_,_,⟨_,get⟩⟩
    · rcases acc with ⟨bs,⟨pc,get⟩,_⟩|⟨_,_,bad⟩|⟨old,new,pc,get⟩
      · have site := shared_read_site hX get (space ▸ sp)
        simp only [List.mem_cons,List.not_mem_nil,or_false] at site
        rcases site with rfl|rfl|rfl|pair
        · obtain ⟨loc,sz⟩ := Startup.Export.base_address hp hX get
          rw [loc,sz] at stop
          change l.addr<L.sharedBase+4 at stop
          omega
        · obtain ⟨loc,sz⟩ := Softmax.Export.scratch_read hp hX get
          exact ⟨g,k,_,rfl,by rw [loc,Nat.mul_comm (g%L.block%4)],sz,by rw [loc],
            .inr ⟨rfl,_,bs,get,.inl rfl⟩⟩
        · obtain ⟨_,_,_,loc⟩ := Dispatch.Export.role_address hp hX get
          rw [loc] at start
          dsimp only at start
          omega
        · obtain ⟨j,_,loc,sz⟩ := Export.pair_address hp hX get pair
          exact ⟨g,k,j.val,rfl,loc ▸ rfl,sz,by rw [loc],.inr ⟨rfl,_,bs,get,.inr pair⟩⟩
      · cases bad
      · have wr : X.Intent (.thread (g,k)) a true := .inr (.inr ⟨old,new,pc,get⟩)
        rcases Lib.write_intents hX wr with ⟨i,q,bs,eq,h⟩|⟨_,_,_,_,_,_,eq,_⟩
        · cases eq
          rw [get] at h
          cases h
        · cases eq
    · obtain ⟨_,size,foot⟩ := hi
      have := operand_byte hp hX hf foot
      omega
    · obtain ⟨_,_,_,⟨_,get⟩,_⟩ := hi
      exact (Lib.no_tensorStore hX get).elim
    · cases hi.1
    · exact (Lib.no_clc hX get).elim
    · exact (Lib.no_copy hX get).elim
    · exact (Lib.no_bulkPrefetch hX get).elim

/-- Reusing the two published counts as scratch can change their contents. Every
access still covers one aligned word; two intents covering a common byte have
the same footprint, even before outstanding asynchronous reads complete. -/
theorem scratch_footprint {Q L m X e f a b w v l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (ha : X.Intent e a w) (hb : X.Intent f b v) (ca : a.Covers l) (cb : b.Covers l)
    (reg : Iface.InCount L l ∨ Iface.InScratch L l) : a.SameFootprint b := by
  have ⟨sp,lo,hi⟩ : l.space=.shared ∧ L.sharedBase+212992≤l.addr ∧ l.addr<L.sharedBase+213008 := by
    rcases reg with ⟨sp,lo,hi⟩|⟨sp,lo,hi⟩ <;> exact ⟨sp,by omega,by omega⟩
  obtain ⟨_,_,i,_,ia,sa,_,_⟩ := scratch_access hp hX hf ha ca sp lo hi
  obtain ⟨_,_,j,_,jb,sb,_,_⟩ := scratch_access hp hX hf hb cb sp lo hi
  obtain ⟨as',ac,la,ua⟩ := ca
  obtain ⟨bs,bc,lb,ub⟩ := cb
  have eq : a.loc.addr=b.loc.addr := by omega
  exact ⟨Loc.mk.injEq .. |>.mpr ⟨as'.symm.trans bs,ac.symm.trans bc,eq⟩,sa.trans sb.symm⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

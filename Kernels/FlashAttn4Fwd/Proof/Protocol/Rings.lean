-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Bars
public import Kernels.FlashAttn4Fwd.Proof.Contracts
public import Kernels.FlashAttn4Fwd.Proof.Interface.Steps
public import Kernels.FlashAttn4Fwd.Proof.Interface.Thread
public import Kernels.FlashAttn4Fwd.Proof.Protocol.Handoffs
public import Kernels.FlashAttn4Fwd.Proof.Protocol.Lifetime
public import Kernels.FlashAttn4Fwd.Proof.Protocol.Sources
public import Kernels.FlashAttn4Fwd.Proof.Support
public import Kernels.FlashAttn4Fwd.Spec
public import Lemmas.Kernel.Goals
public import Lemmas.Exec.Order.Order
public import Lemmas.Protocol.NamedBarMember
public import Lemmas.Protocol.PairTmaRing.CopyExists
public import Lemmas.Protocol.RegionOrder
public import Lemmas.Protocol.RegionOrder
public import Lemmas.Arith.Real.Rescale
public import Lemmas.Arith.Real.Softmax
public import Lemmas.Hw.Tcgen05.MmaBytePair
public import Lemmas.Hw.Tcgen05.MmaOperandObservations
public import Lemmas.Hw.Tcgen05.MmaReadSources
public import Lemmas.Hw.Tcgen05.TcSharedAddress
public import Lemmas.Hw.Tensor.BoxWrite
public import Lemmas.Hw.Tensor.LoadWritten
public import Lemmas.Hw.Tensor.TensorAddress
public import Lemmas.Hw.Tensor.TensorCopy

public section

/-! # The gates of the P-ready, S-full and O-full objects

The reuse paths of `TmemReach` end at the counted arrivals and notifications of the P-ready,
second P-ready, S-full and O-full objects (those with a fault-free record), as the handoffs need.
Fault freedom needs them at every arrival and every recorded notification
(`Faults.PReadyGated`, `P2Gated`, `SFullGated`, `OFullGated`): an arrival that would fault is
not counted. The paths are the same: their construction (`stepP`, `stepP2`, `stepS`, `stepO`)
uses the arrival's event, its use and the notification's record, not that the record is
fault-free. Here they are restated at those events (`arriveP`, `arriveP2`, `notifyS`, `notifyO`),
with the induction hypothesis at every node (`ih_all`, from `reach_all`), and give the gates
through a poller of the object: lane 0 of the leader's MMA warp for the P-ready objects, the
first thread of the stage's softmax warps for an S-full object, the first correction thread for
an O-full object. So `Safety.OtherFaultFree` follows from the reuse context
(`Faults.otherFaultFree_of_route`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
open AsyncCopy

noncomputable section

namespace Score

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {K : Kernel}
  {A : List Assumption}

/-- The induction hypothesis holds at every node. -/
theorem ih_all (H : RouteCtx P L mem0 K A X) (n : Ref × Bool) : IH L K X n :=
  fun p hp _ => reach_all H p hp

set_option maxRecDepth 20000 in
/-- **The reuse paths of a P-ready arrival**: each MMA lane's polls for the uses before an
arrival's use precede it. -/
theorem arriveP (H : RouteCtx P L mem0 K A X) {c st p i pc : Nat} {sc : MbarScope}
    (hst : st < 2) (hga : X.get (p, i) = some ⟨pc, .arrive (pReadyBar L c st) 0 1 true sc⟩)
    {h0 : Nat} (hh0 : mmaIn L c h0) {j : Nat}
    (hj : j < arrivals (pReadyBar L c st) ((X.tr p).take i)) :
    Relation.TransGen (DepStep L K X)
      (.thread (h0, MbarRing.Poll.nth X (pReadyBar L c st) h0 j), true)
      (.thread (p, i), false) := by
  have hX := H.cons
  have ih := ih_all H (.thread (p, i), false)
  obtain ⟨s, harr⟩ : ∃ s, arrivals (pReadyBar L c st) ((X.tr p).take i) = s := ⟨_, rfl⟩
  rw [harr] at hj
  have hgp : p < L.threads := event_thread_lt hX hga
  have hlen : i < (X.tr p).length := len_of_get hga
  obtain ⟨hl, hrole, -⟩ := H.pf.p_arrive (g := p) (i := i) hgp hst hga
  rcases hrole with ⟨hw, hws⟩ | ⟨h8, h12⟩
  · -- a softmax arrival of tile `s`
    have hsp := H.rt.soft_p (g := p) (i := i) hgp hw (by rw [hl, hws]; exact hga)
    unfold pArr at hsp
    rw [hl, hws, harr] at hsp
    exact (soft_reach H ih hst hh0 hgp hw hws hl hlen (by omega) .refl).1
  · -- a correction arrival of credit `s`
    obtain ⟨-, hq⟩ := H.rt.corr_p (h := p) (i := i) hgp h8 h12 hst (arrive_lead hl hga)
    have hpa : pArr L X p st i = s := by unfold pArr; rw [hl]; exact harr
    rw [hpa] at hq
    rcases hq with hq | ⟨y, pcy, hyi, hyget, hG⟩ | ⟨jo, pco, po, acq, sco, hjo, hoget, hq⟩
    · omega
    · -- a rescale: the statistics partner's arrival follows `s + 1` S-full polls
      have hpass : y + 1 < (X.tr p).length := by omega
      obtain ⟨hgl, hgc, hgw, a, pc', cnt, md, ha, hord⟩ :=
        soft_partner H hgp h8 h12 hst hyget hpass
      have hren := stats_rendezvous H hgp h8 h12 hst hgl hgc hyget hpass ha hord
      have hw' : warpOf L (partnerLane L p st) < 8 := by omega
      obtain ⟨e, hea, hge⟩ := H.rt.soft_gen hgl hw' ha (by unfold statsId; omega)
      have hws : warpOf L (partnerLane L p st) / 4 = st := by omega
      rw [hord, hws] at hge
      have hmono := MbarRing.Poll.okPolls_mono
        (sFullBar L (ctaOf L (partnerLane L p st)) st) (X.tr (partnerLane L p st)) hea.le
      exact (soft_reach H ih hst hh0 hgl hw' hws (by rw [hgc, hl]) (len_of_get ha)
        (show j + 2 ≤ okPolls _ ((X.tr _).take a) by unfold sPolls at hge; omega)
        (rendezvous_path hyget hren hyi hlen).to_reflTransGen).1
    · -- a final pass: the O-full poll observes the commit of the item
      set I := okPolls (oFullBar L (ctaOf L p) st) ((X.tr p).take jo)
      have hI1 := MbarRing.Poll.okPoll_get hoget
      have hI : I + 1 ≤ okPolls (oFullBar L (ctaOf L p) st) ((X.tr p).take i) :=
        le_trans hI1.ge (MbarRing.Poll.okPolls_mono _ _ hjo)
      have hpath := Relation.TransGen.single (poll_guard H hlen hI)
      obtain ⟨y, pc, sp, rank, hy, hm, hcnt, hlead, hr, hobs⟩ :=
        contentO H ih hgp h8 h12 hst (poll_lt hlen.le hI) hpath
      obtain ⟨hY, hY12, hYl, k, pck, inst, l, hk, hel, -, hO⟩ :=
        H.rt.mma_commit ⟨pc, hy⟩ hst (.inr hm)
      have hO' := hO hm
      change kvTiles L * (OAcc.oCommits L X y.1 st y.2 + 1) ≤ _ at hO'
      rw [hcnt] at hO'
      obtain ⟨hh0', rfl, hh12⟩ := hh0
      obtain ⟨eh, hehl, hp1, -, hlane⟩ := lane_to_commit H hY hY12 hel hk (len_of_get hy) hh0'
        hh12 (by rw [← hYl, hlead, hl]) hst
      have htail := hlane.trans (((Relation.TransGen.single
        (commit_notify (K := K) hy hr)).tail (DepStep.of_witness L hobs)).trans hpath)
      exact .head (poll_guard H hehl
        (show j + 1 ≤ pPolls L X h0 st eh by omega)) htail

set_option maxRecDepth 20000 in
/-- **The reuse paths of a second P-ready arrival.** -/
theorem arriveP2 (H : RouteCtx P L mem0 K A X) {c st p i pc : Nat} {sc : MbarScope}
    (hst : st < 2) (hga : X.get (p, i) = some ⟨pc, .arrive (pReady2Bar L c st) 0 1 true sc⟩)
    {h0 : Nat} (hh0 : mmaIn L c h0) {j : Nat}
    (hj : j < arrivals (pReady2Bar L c st) ((X.tr p).take i)) :
    Relation.TransGen (DepStep L K X)
      (.thread (h0, MbarRing.Poll.nth X (pReady2Bar L c st) h0 j), true)
      (.thread (p, i), false) := by
  have hX := H.cons
  have hgp : p < L.threads := event_thread_lt hX hga
  have hlen : i < (X.tr p).length := len_of_get hga
  obtain ⟨hl, hw, hws, -, -, -, -, hcnt, -⟩ := H.p2.p2_arrive (g := p) (k := i) hgp hst hga
  exact (soft_reach H (ih_all H _) hst hh0 hgp hw hws hl hlen
    (show j + 2 ≤ sPolls L X p st i by omega) .refl).2

set_option maxRecDepth 20000 in
/-- **The reuse paths of an S-full notification**: each softmax thread's polls of its stage's
S-full object for the uses before a recorded notification's use precede it. -/
theorem notifyS (H : RouteCtx P L mem0 K A X) {h : Nat} (hh : h < L.threads)
    (hw : warpOf L h < 8) {y : EvId} {rank : Fin 16} {r : MBarrier.Record Ref}
    (hr : r ∈ X.objects (sFullBar L (ctaOf L h) (warpOf L h / 4)))
    (hid : r.id = .async y (.tcNotify rank)) {j : Nat}
    (hj : j < sCommits L X y.1 (warpOf L h / 4) y.2) :
    Relation.TransGen (DepStep L K X)
      (.thread (h, MbarRing.Poll.nth X (sFullBar L (ctaOf L h) (warpOf L h / 4)) h j), true)
      (.async y (.tcNotify rank), false) := by
  have hX := H.cons
  have ih := ih_all H (.async y (.tcNotify rank), false)
  have hst : warpOf L h / 4 < 2 := by omega
  obtain ⟨pc, sp, hy, ht, hrank⟩ := notify_rec hX hr hid
  have hm := (H.scom hst ⟨pc, hy⟩ ⟨pc, hy⟩ ht ht rfl).1
  have hlead := commit_lead H hy (.inl ht)
  obtain ⟨hY, hY12, hYl, k, -, -, -, hk, -, hS, -⟩ := H.rt.mma_commit ⟨pc, hy⟩ hst (.inl hm)
  have hP := (hS hm).1
  have hpy : j + 1 ≤ okPolls (pReadyBar L (ctaOf L y.1) (warpOf L h / 4))
      ((X.tr y.1).take y.2) :=
    le_trans (show j + 1 ≤ pPolls L X y.1 (warpOf L h / 4) k by omega)
      (MbarRing.Poll.okPolls_mono _ _ hk.le)
  have hpath := (Relation.TransGen.single (poll_guard H (len_of_get hy) hpy)).tail
    (commit_notify (K := K) hy hrank)
  have hcl : leadCta (ctaOf L h) = ctaOf L y.1 := hlead.symm.trans hYl
  obtain ⟨a, ha⟩ := pThread_of H.pre hYl ⟨hh, hcl, .inl ⟨hw, rfl⟩⟩
  obtain ⟨hS', hobs⟩ := contentP H ih hYl hst ⟨hY, rfl, hY12⟩ (poll_lt (len_of_get hy).le hpy)
    hpath a
  obtain ⟨-, ⟨pca, sca, hga⟩, harr⟩ := (pObj H.pre hX H.pf H.tm H.pinit hYl hst).S_rec hS'
  have e := unit_it_eq (X := X) (m := pReadyBar L (ctaOf L y.1) (warpOf L h / 4)) ha j
  change X.get (MbarRing.Unit.it _ _ _ a j) = _ at hga
  change arrivals _ ((X.tr (pThread _ _ _ a)).take (MbarRing.Unit.it _ _ _ a j).2) = j at harr
  rw [e] at hga harr hobs
  rw [← ha] at harr
  have hsp := H.rt.soft_p hh hw (arrive_lead hcl hga)
  unfold pArr at hsp
  rw [hcl, harr] at hsp
  have hg : j + 1 ≤ okPolls (sFullBar L (ctaOf L h) (warpOf L h / 4))
      ((X.tr h).take (nthEv X (arrivesOn (pReadyBar L (ctaOf L y.1) (warpOf L h / 4))) h j)) :=
    by unfold sPolls at hsp; omega
  exact .head (poll_guard H (len_of_get hga) hg)
    ((Relation.TransGen.single (DepStep.of_witness L hobs)).trans hpath)

set_option maxRecDepth 20000 in
/-- **The reuse paths of an O-full notification**: each correction thread's polls of stage `st`'s
O-full object for the uses before a recorded notification's use precede it. -/
theorem notifyO (H : RouteCtx P L mem0 K A X) {h st : Nat} (hh : h < L.threads)
    (h8 : 8 ≤ warpOf L h) (h12 : warpOf L h < 12) (hst : st < 2) {y : EvId} {rank : Fin 16}
    {r : MBarrier.Record Ref} (hr : r ∈ X.objects (oFullBar L (ctaOf L h) st))
    (hid : r.id = .async y (.tcNotify rank)) {j : Nat} (hj : j < OAcc.oCommits L X y.1 st y.2) :
    Relation.TransGen (DepStep L K X)
      (.thread (h, MbarRing.Poll.nth X (oFullBar L (ctaOf L h) st) h j), true)
      (.async y (.tcNotify rank), false) := by
  have hX := H.cons
  have ih := ih_all H (.async y (.tcNotify rank), false)
  obtain ⟨pc, sp, hy, ht, hrank⟩ := notify_rec hX hr hid
  have hm := (H.ocom hst ⟨pc, hy⟩ ⟨pc, hy⟩ ht ht rfl).1
  have hlead := commit_lead H hy (.inr ht)
  obtain ⟨hY, hY12, hYl, k, -, -, -, hk, -, -, hO⟩ := H.rt.mma_commit ⟨pc, hy⟩ hst (.inr hm)
  have hO' := hO hm
  have hn0 := kvTiles_pos H.pre
  have h1 : kvTiles L * (j + 1) ≤ kvTiles L * OAcc.oCommits L X y.1 st y.2 :=
    Nat.mul_le_mul_left _ hj
  change kvTiles L * (OAcc.oCommits L X y.1 st y.2 + 1) ≤ _ at hO'
  rw [Nat.mul_succ] at hO'
  have hpy : kvTiles L * (j + 1) + 1 ≤ okPolls (pReadyBar L (ctaOf L y.1) st)
      ((X.tr y.1).take y.2) :=
    le_trans (show kvTiles L * (j + 1) + 1 ≤ pPolls L X y.1 st k by omega)
      (MbarRing.Poll.okPolls_mono _ _ hk.le)
  have hpath := (Relation.TransGen.single (poll_guard H (len_of_get hy) hpy)).tail
    (commit_notify (K := K) hy hrank)
  have hcl : leadCta (ctaOf L h) = ctaOf L y.1 := hlead.symm.trans hYl
  obtain ⟨a, ha⟩ := pThread_of (st := st) H.pre hYl ⟨hh, hcl, .inr ⟨h8, h12⟩⟩
  obtain ⟨hS', hobs⟩ := contentP H ih hYl hst ⟨hY, rfl, hY12⟩ (poll_lt (len_of_get hy).le hpy)
    hpath a
  obtain ⟨-, ⟨pca, sca, hga⟩, harr⟩ := (pObj H.pre hX H.pf H.tm H.pinit hYl hst).S_rec hS'
  have e := unit_it_eq (X := X) (m := pReadyBar L (ctaOf L y.1) st) ha (kvTiles L * (j + 1))
  change X.get (MbarRing.Unit.it _ _ _ a _) = _ at hga
  change arrivals _ ((X.tr (pThread _ _ _ a)).take (MbarRing.Unit.it _ _ _ a _).2) = _ at harr
  rw [e] at hga harr hobs
  rw [← ha] at harr
  have hcp := (H.rt.corr_p hh h8 h12 hst (arrive_lead hcl hga)).1
  unfold pArr at hcp
  rw [hcl, harr] at hcp
  have hg : j + 1 ≤ okPolls (oFullBar L (ctaOf L h) st) ((X.tr h).take
      (nthEv X (arrivesOn (pReadyBar L (ctaOf L y.1) st)) h (kvTiles L * (j + 1)))) := by
    by_contra hlt
    have := Nat.mul_le_mul_left (kvTiles L)
      (show okPolls (oFullBar L (ctaOf L h) st) ((X.tr h).take
          (nthEv X (arrivesOn (pReadyBar L (ctaOf L y.1) st)) h (kvTiles L * (j + 1)))) + 1 ≤
        j + 1 by omega)
    omega
  exact .head (poll_guard H (len_of_get hga) hg)
    ((Relation.TransGen.single (DepStep.of_witness L hobs)).trans hpath)

/-- Lane 0 of the MMA warp of a launched CTA. -/
theorem mmaIn_lane0 (hpre : Pre P L mem0) {c : Nat} (hc : c < L.grid) :
    mmaIn L c (c * L.block + 384) := by
  have hb := hpre.block
  refine ⟨?_, ?_, ?_⟩ <;> simp only [ctaOf, warpOf, Launch.threads, hb] <;> [nlinarith; omega;
    omega]

/-- The leader of a launched thread's pair is launched. -/
theorem lead_lt {g : Nat} (hg : g < L.threads) :
    leadCta (ctaOf L g) < L.grid := by
  have := cta_lt hg
  unfold leadCta
  omega

/-- **`PReadyGated`**. -/
theorem pReadyGated (H : RouteCtx P L mem0 K A X) : Faults.PReadyGated L K A X := by
  intro c st hc hst
  refine MbarRing.Unit.gated_of_paths (A := A) fun {a i pc sc} he hpos => ?_
  have hg := event_thread_lt H.cons he
  obtain ⟨hl, -⟩ := H.pf.p_arrive hg hst he
  refine ⟨c * L.block + 384, ?_⟩
  rw [Nat.add_zero]
  exact arriveP H hst he (mmaIn_lane0 H.pre (by rw [← hl]; exact lead_lt hg)) (by omega)

/-- **`P2Gated`**. -/
theorem p2Gated (H : RouteCtx P L mem0 K A X) : Faults.P2Gated L K A X := by
  intro c st hc hst
  refine MbarRing.Unit.gated_of_paths (A := A) fun {a i pc sc} he hpos => ?_
  have hg := event_thread_lt H.cons he
  obtain ⟨hl, -⟩ := H.p2.p2_arrive hg hst he
  refine ⟨c * L.block + 384, ?_⟩
  rw [Nat.add_zero]
  exact arriveP2 H hst he (mmaIn_lane0 H.pre (by rw [← hl]; exact lead_lt hg)) (by omega)

/-- A target of a commit of a launched thread is a barrier of a launched CTA. -/
theorem target_lt (H : RouteCtx P L mem0 K A X) {g i pc c off : Nat} {sp : TcCommit.Spec}
    {rank : Fin 16} (he : X.get (g, i) = some ⟨pc, .tc (.commit sp)⟩)
    (ht : TcCommit.target sp rank = some ⟨.shared, c, L.sharedBase + off⟩) : c < L.grid := by
  have hg : g < L.threads := event_thread_lt H.cons he
  have hcl : c / 2 = ctaOf L g / 2 := H.ini.commit_cluster he ht
  have := cta_lt hg
  have hgr := H.pre.grid
  omega

/-- **`SFullGated`**. -/
theorem sFullGated (H : RouteCtx P L mem0 K A X) : Faults.SFullGated L K A X := by
  intro c st g hst
  refine MbarRing.Notify.gated_of_paths (A := A) fun {i pc sp rank} he hm ht ⟨r, hr, hid⟩ hpos => ?_
  have hc := target_lt H he ht
  have hb := H.pre.block
  obtain ⟨h, hdef⟩ : ∃ h, h = c * L.block + 128 * st := ⟨_, rfl⟩
  have hh : h < L.threads := by
    simp only [hdef, Launch.threads, hb]
    nlinarith
  have hcta : ctaOf L h = c := by simp only [hdef, ctaOf, hb]; omega
  have hw : warpOf L h = 4 * st := by simp only [hdef, warpOf, hb]; omega
  have hws : warpOf L h / 4 = st := by omega
  have hw8 : warpOf L h < 8 := by omega
  refine ⟨h, ?_⟩
  rw [Nat.add_zero]
  have hr' : r ∈ X.objects (sFullBar L (ctaOf L h) (warpOf L h / 4)) := by rw [hcta, hws]; exact hr
  have hpos' : 1 ≤ ((X.tr g).take i).countP (commitsTo (sFullBar L (ctaOf L g) st)) := hpos
  have := notifyS (y := (g, i)) H hh hw8 hr' hid
    (j := ((X.tr g).take i).countP (commitsTo (sFullBar L (ctaOf L g) st)) - 1)
    (by
      show _ < ((X.tr g).take i).countP (commitsTo (sFullBar L (ctaOf L g) (warpOf L h / 4)))
      rw [hws]
      omega)
  rwa [hcta, hws] at this

/-- **`OFullGated`**. -/
theorem oFullGated (H : RouteCtx P L mem0 K A X) : Faults.OFullGated L K A X := by
  intro c st g hst
  refine MbarRing.Notify.gated_of_paths (A := A) fun {i pc sp rank} he hm ht ⟨r, hr, hid⟩ hpos => ?_
  have hc := target_lt H he ht
  have hb := H.pre.block
  obtain ⟨h, hdef⟩ : ∃ h, h = c * L.block + 256 := ⟨_, rfl⟩
  have hh : h < L.threads := by
    simp only [hdef, Launch.threads, hb]
    nlinarith
  have hcta : ctaOf L h = c := by simp only [hdef, ctaOf, hb]; omega
  have hw : warpOf L h = 8 := by simp only [hdef, warpOf, hb]; omega
  have h8 : 8 ≤ warpOf L h := by omega
  have h12 : warpOf L h < 12 := by omega
  refine ⟨h, ?_⟩
  rw [Nat.add_zero]
  have hr' : r ∈ X.objects (oFullBar L (ctaOf L h) st) := by rw [hcta]; exact hr
  have hpos' : 1 ≤ ((X.tr g).take i).countP (commitsTo (oFullBar L (ctaOf L g) st)) := hpos
  have := notifyO (y := (g, i)) H hh h8 h12 hst hr' hid
    (j := ((X.tr g).take i).countP (commitsTo (oFullBar L (ctaOf L g) st)) - 1)
    (by
      show _ < ((X.tr g).take i).countP (commitsTo (oFullBar L (ctaOf L g) st))
      omega)
  rwa [hcta] at this

end Score

namespace Faults

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **The other barriers' records are fault-free**, with the gates from the reuse paths. -/
theorem otherFaultFree_of_route (H : Score.RouteCtx P L mem0 kernel asms X)
    (hc : ClusterFacts L X) (ha : AsyncFacts P L X) (hout : OutputFacts L X)
    (hspare : SpareUnused L X) : Safety.OtherFaultFree L X :=
  otherFaultFree H.pre H.cons hc H.tm H.ini ha H.sf H.ofa H.pf H.p2 H.stf hout H.soft H.spin
    (Score.sFullGated H) (Score.oFullGated H) (Score.pReadyGated H) (Score.p2Gated H) hspare

end Faults

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The Tensor Memory base word

Each CTA's base word (`+328`, four bytes) holds the Tensor Memory address its warp 12 allocated.
Only threads access it (`base_thread`: the other proxies' shared accesses are past the staging
buffers or tensor-store source reads of them, `async_shared`). Its one writer is lane 0 of warp
12, right after its allocation and before its first event on barrier 2 (`OlderFacts.base_write`);
its readers are threads of warp 12 after their `bar.sync 2` of ordinal 0
(`OlderFacts.base_read`). Every thread of warps 0-12 of the CTA, lane 0 included, has its event
of ordinal 0 on barrier 2 once a reader passed its `bar.sync` (`TmemLife.member`), so the write
happens before every read (`write_baseCausality_read`, `TmemLife.bar2_baseCausality`), and two
writes are one thread's, in program order. So the base word's conflicts are ordered (`baseOrdered`).

A read of the base word by warp 12 returns the bytes of lane 0's write (`baseRead`): the write
exists before lane 0's first event on barrier 2 (`OlderFacts.base_written`), it is visible to the
read, and it is the only write of the word (a thread allocates once, `TmemFacts.event`), so it is
the read's latest visible write at each byte (`ConflictsOrdered.read_byte`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC AsyncCopy PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace BaseWord

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A byte of a CTA's base word. -/
@[expose] def InBaseWord (L : Launch) (l : Loc) : Prop :=
  l.space = .shared ∧ L.sharedBase + 328 ≤ l.addr ∧ l.addr < L.sharedBase + 332

/-- Only threads access the base word. -/
theorem base_thread {K : Kernel} {A : List Assumption} (hX : Consistent L K A mem0 X)
    (hr : RingFacts L X) (hout : OutputFacts L X) (htm : TmemFacts L X)
    (hmma : MmaReadsRings L X) {ref : Ref} {a : Acc} {w : Bool} {l : Loc}
    (h : X.Intent ref a w) (hc : a.Covers l) (hl : InBaseWord L l) :
    ∃ e, ref = .thread e ∧ X.Access e a w := by
  rcases ref with e | ⟨i, p⟩
  · exact ⟨e, rfl, h⟩
  · exfalso
    obtain ⟨hs, -, h2⟩ := hl
    rcases async_shared hX hr hout htm hmma h hc hs with h3 | ⟨-, -, h3, -⟩ <;> omega

/-- The thread of a lane-0 index of a CTA is that CTA's lane 0 of warp 12. -/
theorem lane0_of {g : Nat} (h : g % L.block = 384) : g = TmemAlloc.lane0 L (ctaOf L g) := by
  have := Nat.div_add_mod g L.block
  unfold TmemAlloc.lane0 ctaOf
  rw [Nat.mul_comm]
  omega

/-- A byte covered by an access is in the access's CTA. -/
theorem cta_of_covers {a : Acc} {l : Loc} (h : a.Covers l) : l.cta = a.loc.cta := h.2.1

/-- **The base word's write happens before every read of it.** -/
theorem write_baseCausality_read (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hst : StatsFacts L X) (hl : TmemLifeFacts L X) (has : AsyncFacts P L X)
    (ho : OlderFacts P L X) {gw kw gr kr : Nat} {aw ar : Acc} {bw : List Byte}
    {br : List (Option Byte)} {l : Loc} (hw : X.Writes (gw, kw) aw bw) (hcw : aw.Covers l)
    (hr : X.Reads (gr, kr) ar br) (hcr : ar.Covers l) (hlb : InBaseWord L l) :
    baseCausality L X (gw, kw) (gr, kr) := by
  obtain ⟨hs, h1, h2⟩ := hlb
  obtain ⟨h384, hloc, -, -, hord, -⟩ := ho.base_write hw hcw h1 h2
  obtain ⟨-, b, hbk, hsync⟩ := ho.base_read hr hcr h1 h2
  have hcr' : ar.loc.cta = ctaOf L gr :=
    has.access_own (.inl ⟨br, hr, rfl⟩) (by rw [← hcr.1]; exact hs)
  have hcta : ctaOf L gw = ctaOf L gr := by
    rw [← hcr', ← cta_of_covers hcr, cta_of_covers hcw, hloc]
    rfl
  obtain ⟨pcr, hgr⟩ := hr
  obtain ⟨pcw, hgw⟩ := hw
  have hlen := len_of_get hgr
  have hww : warpOf L gw < 13 := by unfold warpOf; omega
  obtain ⟨i, pci, mi, hi, hio⟩ := TmemLife.member hpre hX hst hl hsync hbk hlen (by decide)
    hcta hww
  have hki : kw < i := by
    rcases Nat.lt_trichotomy kw i with hlt | rfl | hgt
    · exact hlt
    · rw [hgw] at hi
      cases hi
    · have := Stats.barOrd_lt hi hgt
      omega
  exact TmemLife.bar2_baseCausality hpre hX hst hl hi hio hsync hcta hki hbk hlen

/-- **The base word's conflicts are ordered.** -/
theorem baseOrdered (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hr : RingFacts L X) (hout : OutputFacts L X) (htm : TmemFacts L X)
    (hmma : MmaReadsRings L X) (hst : StatsFacts L X) (hl : TmemLifeFacts L X)
    (has : AsyncFacts P L X) (ho : OlderFacts P L X) : ConflictsOrdered L X (InBaseWord L) := by
  intro e f a b l hcon ha hb' hlb
  obtain ⟨hne, we, wf, he, hf, hw, hov⟩ := hcon
  obtain ⟨⟨g, k⟩, rfl, hae⟩ := base_thread hX hr hout htm hmma he ha hlb
  obtain ⟨⟨g', k'⟩, rfl, haf⟩ := base_thread hX hr hout htm hmma hf hb' hlb
  rcases hae with ⟨bs, hre, rfl⟩ | ⟨bs, hwe, rfl⟩ | ⟨o, n, pc, hge⟩ <;>
    rcases haf with ⟨bs', hrf, rfl⟩ | ⟨bs', hwf, rfl⟩ | ⟨o', n', pc', hgf⟩
  any_goals exact (htm.no_rmw hge).elim
  any_goals exact (htm.no_rmw hgf).elim
  · rcases hw with h | h <;> cases h
  · exact .inr (.inl (write_baseCausality_read hpre hX hst hl has ho hwf hb' hre ha hlb))
  · exact .inl (.inl (write_baseCausality_read hpre hX hst hl has ho hwe ha hrf hb' hlb))
  · obtain ⟨-, h1, h2⟩ := hlb
    obtain ⟨h384, hloc, -⟩ := ho.base_write hwe ha h1 h2
    obtain ⟨h384', hloc', -⟩ := ho.base_write hwf hb' h1 h2
    have hcta : ctaOf L g = ctaOf L g' := by
      have e1 := cta_of_covers ha
      have e2 := cta_of_covers hb'
      rw [hloc] at e1
      rw [hloc'] at e2
      exact e1.symm.trans e2
    have hg : g = g' := by rw [lane0_of h384, lane0_of h384', hcta]
    subst hg
    have hkk : k ≠ k' := fun h => hne (by rw [h])
    rcases Nat.lt_or_gt_of_ne hkk with hlt | hlt
    · exact .inl (.inl (.single (.inl (po_of_overlap (.inr (.inl ⟨bs, hwe, rfl⟩))
        (.inr (.inl ⟨bs', hwf, rfl⟩)) rfl hlt hov))))
    · exact .inr (.inl (.single (.inl (po_of_overlap (.inr (.inl ⟨bs', hwf, rfl⟩))
        (.inr (.inl ⟨bs, hwe, rfl⟩)) rfl hlt hov.symm))))

/-- An allocation is its thread's first resource operation. -/
theorem alloc_first (htm : TmemFacts L X) {g j pc n : Nat} {grp : CtaGroup} {dst : Option Loc}
    (hg : g < L.threads) (h : X.get (g, j) = some ⟨pc, .tc (.resource grp dst (.alloc n))⟩) :
    Tmem.Pair.tmemOps ((X.tr g).take j) = 0 := by
  obtain ⟨-, -, hs, -⟩ := htm.event hg h
  have := Tmem.Pair.actIdx_of_shape hs
  simp only [Tmem.Pair.actIdx] at this
  exact this.symm

/-- **A thread allocates once.** -/
theorem alloc_unique (htm : TmemFacts L X) {g j j' pc pc' n n' : Nat} {grp grp' : CtaGroup}
    {dst dst' : Option Loc} (hg : g < L.threads)
    (h : X.get (g, j) = some ⟨pc, .tc (.resource grp dst (.alloc n))⟩)
    (h' : X.get (g, j') = some ⟨pc', .tc (.resource grp' dst' (.alloc n'))⟩) : j = j' := by
  have step : ∀ {j j' pc pc' n n' : Nat} {grp grp' : CtaGroup} {dst dst' : Option Loc},
      X.get (g, j) = some ⟨pc, .tc (.resource grp dst (.alloc n))⟩ →
      X.get (g, j') = some ⟨pc', .tc (.resource grp' dst' (.alloc n'))⟩ → ¬ j < j' := by
    intro j j' pc pc' n n' grp grp' dst dst' h h' hlt
    have e1 := Stats.countP_take_succ (p := Tmem.Pair.isTmemOp) (show (X.tr g)[j]? = _ from h)
    have e2 := (List.take_sublist_take_left (l := X.tr g) (show j + 1 ≤ j' by omega)).countP_le
      (p := Tmem.Pair.isTmemOp)
    have z' := alloc_first htm hg h'
    simp only [Tmem.Pair.isTmemOp, ↓reduceIte] at e1
    unfold Tmem.Pair.tmemOps at z'
    omega
  rcases Nat.lt_trichotomy j j' with hlt | heq | hgt
  · exact (step h h' hlt).elim
  · exact heq
  · exact (step h' h hgt).elim

/-- **A read of the base word by warp 12 returns lane 0's write.** -/
theorem baseRead (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hst : StatsFacts L X) (htm : TmemFacts L X) (hl : TmemLifeFacts L X)
    (has : AsyncFacts P L X) (ho : OlderFacts P L X) (hr : RingFacts L X)
    (hout : OutputFacts L X) (hmma : MmaReadsRings L X)
    (hord : ConflictsOrdered L X (InBaseWord L)) : TmemAlloc.BaseRead L X := by
  intro g k pc a bs hg hget hloc hsz hw12
  have hrd : X.Reads (g, k) a bs := ⟨pc, hget⟩
  have hl0 : InBaseWord L (a.loc.at 0) := by
    rw [hloc]
    exact ⟨rfl, by simp [Loc.at, baseLoc], by simp [Loc.at, baseLoc]⟩
  have hc0 : a.Covers (a.loc.at 0) := Acc.covers_at (by omega)
  obtain ⟨-, b, hbk, hsync⟩ := ho.base_read hrd hc0 hl0.2.1 hl0.2.2
  -- lane 0's first event on barrier 2, and its write before it
  set z := TmemAlloc.lane0 L (ctaOf L g) with hz
  have hzm : z % L.block = 384 := by
    rw [hz]
    unfold TmemAlloc.lane0
    rw [hpre.block]
    omega
  have hzc : ctaOf L z = ctaOf L g := by
    rw [hz]
    unfold TmemAlloc.lane0 ctaOf
    rw [hpre.block]
    omega
  have hzw : warpOf L z < 13 := by unfold warpOf; omega
  obtain ⟨i, pci, mi, hi, -⟩ := TmemLife.member hpre hX hst hl hsync hbk (len_of_get hget)
    (by decide) hzc hzw
  have hzt : z < L.threads := V5.Frame.lt_of_get hX hi
  obtain ⟨kw, -, wa, wbs, hwr, hwloc, hwsz⟩ := ho.base_written hzt hzm hi
  have hsame : wa.loc = a.loc := by rw [hwloc, hloc, hzc]
  have hcov : ∀ q < 4, wa.Covers (a.loc.at q) := fun q hq => by
    have := Acc.covers_at (a := wa) (k := q) (by omega)
    rwa [hsame] at this
  obtain ⟨-, -, -, hwlen, -, j, pca, grp, dst, n, rfl, hal⟩ :=
    ho.base_write hwr (hcov 0 (by decide)) hl0.2.1 hl0.2.2
  obtain ⟨pcw, hwget⟩ := hwr
  have hwr : X.Writes (z, j + 1) wa wbs := ⟨pcw, hwget⟩
  refine ⟨j, pca, grp, dst, n, pcw, wa, wbs, hal, hwget, ?_⟩
  have hbl : bs.length = 4 := by
    have := (hX.rf (.thread (g, k)) a bs (show X.MemReads (.thread (g, k)) a bs from .inl hrd)).1
    omega
  apply List.ext_getElem?
  intro q
  by_cases hq : q < 4
  · have hlq : InBaseWord L (a.loc.at q) := by
      rw [hloc]
      exact ⟨rfl, by simp [Loc.at, baseLoc], by simp only [Loc.at, baseLoc]; omega⟩
    have hcq : a.Covers (a.loc.at q) := Acc.covers_at (by omega)
    have hlast : ∀ w' dst' bytes, X.MemWrites w' dst' bytes → dst'.Covers (a.loc.at q) →
        modelCausality L X (a.loc.at q) w' (.thread (g, k)) →
          w' = .thread (z, j + 1) ∨ modelCausality L X (a.loc.at q) w' (.thread (z, j + 1)) := by
      intro w' dst' bytes hm hc' _
      obtain ⟨⟨g', k'⟩, rfl, -⟩ := base_thread hX hr hout htm hmma hm.intent hc' hlq
      have hw' : X.Writes (g', k') dst' bytes :=
        (Execution.memWrites_thread_iff_of_not_rmw fun _ _ _ _ h => htm.no_rmw h).mp hm
      obtain ⟨h384, hloc', -, -, -, j', pc', grp', dst'', n', rfl, hal'⟩ :=
        ho.base_write hw' hc' hlq.2.1 hlq.2.2
      have hc1 := cta_of_covers hc'
      have hc2 : (a.loc.at q).cta = ctaOf L g := by rw [hloc]; rfl
      rw [hloc'] at hc1
      have hgz : g' = z := by
        rw [lane0_of h384, hz]
        exact congrArg _ (hc1.symm.trans hc2)
      subst hgz
      rw [alloc_unique htm hzt hal' hal]
      exact .inl rfl
    rw [hord.read_byte hX (e := .thread (g, k)) (w := .thread (z, j + 1))
      (show X.MemReads (.thread (g, k)) a bs from .inl hrd) (by omega)
      (fun _ _ _ _ ⟨_, _, h⟩ => htm.no_rmw h) hlq
      (show X.MemWrites (.thread (z, j + 1)) wa wbs from .inl hwr) (hcov q hq)
      (.inl (write_baseCausality_read hpre hX hst hl has ho hwr (hcov q hq) hrd hcq hlq)) hlast]
    simp only [wbyte, hsame, Loc.at, Nat.add_sub_cancel_left, List.getElem?_map,
      List.getElem?_eq_getElem (show q < wbs.length by omega), Option.map_some]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

end BaseWord

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # Where the ring copies write

The copies of a ring slot (`copySpec`) are boxes of 64 FP16 columns by `copyBytes / 128` rows
(128 for a Q half and a V block, 64 for a K half) with 128-byte swizzle, copy `j` at
`boxBase b j` (`copyBytes` apart from the region's start). So copy `j` writes element `(x, y)`,
byte `z` at `boxBase b j + offset .b128 (boxBase b j) (128 y + 2 x + z)` of its CTA
(`copy_writeLoc`); each byte of the slot's region is written by one slot of one box
(`region_box`), and a copy's bytes lie in its box (`copy_box`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof TensorDescriptor PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Rings

variable {P : Params} {L : Launch}

theorem encodeTiled_geom {base rows heads batch boxRows : Nat} {fill : Fill}
    {cls : AllocationClass} :
    TensorTile.count (FlashAttn4Fwd.encodeTiled base rows heads batch boxRows fill cls).box 0 =
        64 ∧
      TensorTile.rows (FlashAttn4Fwd.encodeTiled base rows heads batch boxRows fill cls).box =
        boxRows := by
  simp [FlashAttn4Fwd.encodeTiled, TensorTile.rows, TensorTile.rowsOf, TensorTile.count,
    TensorTile.step]

/-- The geometry of a ring copy's map: 64 columns, `copyBytes / 128` rows, FP16, 128-byte
swizzle. -/
theorem copyMap_geom {b : FBar} (hb : b.isFull) :
    TensorTile.count (copyMap P b).box 0 = 64 ∧
      TensorTile.rows (copyMap P b).box = b.copyBytes / 128 ∧ (copyMap P b).format = .f16 ∧
      (copyMap P b).swizzle = .b128 := by
  have hQ := encodeTiled_geom (base := P.qBase) (rows := P.sq) (heads := P.h) (batch := P.b)
    (fill := P.qFill) (cls := P.qClass) (boxRows := 128)
  have hK := encodeTiled_geom (base := P.kBase) (rows := P.sk) (heads := P.h) (batch := P.b)
    (fill := P.kFill) (cls := P.kClass) (boxRows := 64)
  have hV := encodeTiled_geom (base := P.vBase) (rows := P.sk) (heads := P.h) (batch := P.b)
    (fill := P.vFill) (cls := P.vClass) (boxRows := 128)
  cases b <;> simp only [FBar.isFull, Bool.false_eq_true] at hb
  · exact ⟨hQ.1, hQ.2.trans (by norm_num [FBar.copyBytes]), rfl, rfl⟩
  · simp only [copyMap, FBar.copyBytes]
    split_ifs
    · exact ⟨hK.1, hK.2.trans (by norm_num), rfl, rfl⟩
    · exact ⟨hV.1, hV.2.trans (by norm_num), rfl, rfl⟩

/-- **Where a ring copy writes.** -/
theorem copy_writeLoc {g : Nat} {b : FBar} (hb : b.isFull) (cnt : Nat) {x y z : Nat}
    (hx : x < 64) (hy : y < b.copyBytes / 128) (hz : z < 2) :
    TensorCopy.writeLoc (copySpec P L g b cnt) x y z = some ⟨.shared, ctaOf L g,
      boxBase L b (cnt % b.copies) + TensorSwizzle.offset .b128 (boxBase L b (cnt % b.copies))
        (128 * y + 2 * x + z)⟩ := by
  obtain ⟨h0, hR, hf, hsw⟩ := copyMap_geom (P := P) hb
  exact TensorCopy.box_writeLoc (s := copySpec P L g b cnt) h0 hR hf hsw hx hy hz

/-- **A ring copy's bytes lie in its box**, of its CTA. -/
theorem copy_box {g : Nat} {b : FBar} (hb : b.isFull) {cnt x y z : Nat} {l : Loc}
    (h : TensorCopy.writeLoc (copySpec P L g b cnt) x y z = some l) :
    x < 64 ∧ y < b.copyBytes / 128 ∧ z < 2 ∧ l = ⟨.shared, ctaOf L g,
      boxBase L b (cnt % b.copies) + TensorSwizzle.offset .b128 (boxBase L b (cnt % b.copies))
        (128 * y + 2 * x + z)⟩ := by
  obtain ⟨h0, hR, hf, -⟩ := copyMap_geom (P := P) hb
  obtain ⟨hx, hy, hz⟩ := TensorCopy.writeLoc_bounds h
  have hx' : x < 64 := by
    have : TensorTile.count (copySpec P L g b cnt).descriptor.box 0 = 64 := h0
    omega
  have hy' : y < b.copyBytes / 128 := by
    have : TensorTile.rows (copySpec P L g b cnt).descriptor.box = b.copyBytes / 128 := hR
    omega
  have hz' : z < 2 := by
    have : (copySpec P L g b cnt).descriptor.format.bytes = 2 := by
      change (copyMap P b).format.bytes = 2; rw [hf]; rfl
    omega
  refine ⟨hx', hy', hz', ?_⟩
  rw [copy_writeLoc hb cnt hx' hy' hz'] at h
  exact (Option.some.inj h).symm

/-- **Every byte of a ring region is written by one slot of one box.** -/
theorem region_box {b : FBar} (hb : b.isFull) {cta : Nat} {l : Loc} (hl : InRegion L cta b l) :
    ∃ j x y z, j < b.copies ∧ x < 64 ∧ y < b.copyBytes / 128 ∧ z < 2 ∧
      l = ⟨.shared, cta, boxBase L b j + TensorSwizzle.offset .b128 (boxBase L b j)
        (128 * y + 2 * x + z)⟩ := by
  obtain ⟨sp, ct, ad⟩ := l
  obtain ⟨hsp, hc, h1, h2⟩ := hl
  simp only at hsp hc h1 h2
  subst hsp hc
  rw [regionSize_eq hb] at h2
  obtain ⟨hm, hpos⟩ := copyBytes_mul hb
  have hcb : 0 < b.copyBytes := by omega
  obtain ⟨d, hd⟩ : ∃ d, ad = L.sharedBase + b.regionOff + d := ⟨ad - (L.sharedBase + b.regionOff),
    by omega⟩
  subst hd
  have hj : d / b.copyBytes < b.copies := by
    rw [Nat.div_lt_iff_lt_mul hcb]
    omega
  have hoff : d % b.copyBytes < 128 * (b.copyBytes / 128) := by
    have := Nat.mod_lt d hcb
    omega
  obtain ⟨x, y, z, hx, hy, hz, hof⟩ := TensorCopy.box_writeLoc_surj
    (base := boxBase L b (d / b.copyBytes)) hoff
  refine ⟨d / b.copyBytes, x, y, z, hj, hx, hy, hz, ?_⟩
  rw [hof]
  simp only [boxBase, Loc.mk.injEq, true_and]
  have := Nat.div_add_mod d b.copyBytes
  rw [Nat.mul_comm] at this
  omega

end Rings

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # Two copies of one ring byte are ordered

Two copies writing one byte of a ring slot's region in CTA `cta` are its loader's (the copies of
a CTA write only its own region, `RingFacts.write`), and when the first's use (`copyUse`) is
below the second's they are ordered through an MMA read of the byte in the first's use
(`copies_ordered`, by `PairTmaRing.copies_chain`):

* the second copy follows a successful poll of the CTA's empty barrier that found the
  consumer's commit of the first copy's use (`RingFacts.issue_use`: a copy is of the use of its
  loader's last successful empty poll);
* before that commit, an MMA of the use read every byte of the slot's region in both CTAs
  (`RingFacts.cover`), after the first copy and before the second. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof AsyncCopy MBarrier PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Rings

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **Two copies of one ring byte in distinct uses are ordered**: they are one loader's, and
the copy of the earlier use is before the other in the asynchronous chain order. -/
theorem copies_ordered (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : RingFacts L X) (htm : TmemFacts L X) (hinit : RingInit L X) {b : FBar}
    (hb : b.isFull) {cta g1 k1 g2 k2 x y z x' y' z' : Nat} {l : Loc} (hl : InRegion L cta b l)
    (hw1 : AsyncCovers X (g1, k1) (.write (.load x y z)) l)
    (hw2 : AsyncCovers X (g2, k2) (.write (.load x' y' z')) l)
    (hlt : copyUse L X (cta / 2) b (g1, k1) < copyUse L X (cta / 2) b (g2, k2)) :
    g1 = g2 ∧
      AsyncChain L X l ((g1, k1), .write (.load x y z)) ((g2, k2), .write (.load x' y' z')) := by
  have H := hyp hpre hX ht htm hinit hb (cta / 2)
  obtain ⟨pc1, al1, sp1, he1, hm1, hc1⟩ := write_slot ht hb hl hw1
  obtain ⟨pc2, al2, sp2, he2, hm2, hc2⟩ := write_slot ht hb hl hw2
  obtain ⟨a1, rfl, hca1, -, -⟩ := full_issue hX ht hb he1 hm1
  obtain ⟨a2, rfl, hca2, -, -⟩ := full_issue hX ht hb he2 hm2
  have ha : a1 = a2 := Fin.ext (by omega)
  subst ha
  refine ⟨rfl, ?_⟩
  set S := slot L X (cta / 2) b with hS
  have hg1 := V5.Frame.lt_of_get hX he1
  have hemp : b.partner.loc L (ctaOf L (S.prod a1)) = S.empty a1 := by
    rw [ctaOf_lead hpre a1]; rfl
  have hu1 := ht.issue_use hg1 he1 hm1 (isFull_ring hb)
  have hu2 := ht.issue_use (V5.Frame.lt_of_get hX he2) he2 hm2 (isFull_ring hb)
  rw [hemp] at hu1 hu2
  have hlt' : okPolls (S.empty a1) ((X.tr (S.prod a1)).take k1) <
      okPolls (S.empty a1) ((X.tr (S.prod a1)).take k2) := by
    simp only [copyUse] at hlt
    omega
  refine PairTmaRing.copies_chain hX H he1 hm1 he2 hlt' hu1 hw1 hw2 0 ?_
  intro jc pcc spc hec hmc hcjc
  have hg := V5.Frame.lt_of_get hX hec
  have hcc : ctaOf L (S.cons 0) = 2 * (cta / 2) := ctaOf_cons hpre 0
  have hmc' : spc.mbar = b.partner.loc L (ctaOf L (S.cons 0)) := by
    rw [hmc, hcc]; rfl
  obtain ⟨kR, isB, idx, -, hT, hcnt, hcov, hpres⟩ :=
    ht.cover hg hec hb hmc' hl (by rw [hcc]; omega)
  obtain ⟨-, -, hcR, -, hbud⟩ := ht.read hcov hb hl
  rw [hmc] at hcnt
  have hfull : b.loc L (ctaOf L (S.cons 0)) = S.full := by rw [hcc]; rfl
  have hemp0 : b.partner.loc L (ctaOf L (S.cons 0)) = S.empty 0 := by rw [hcc]; rfl
  rw [hfull, hemp0] at hbud
  exact ⟨kR, isB, idx, hT, hcnt.trans hcjc, hbud, hcov, hpres⟩

end Rings

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The bytes an MMA reads from a ring slot

An MMA read of a byte of a Q or KV slot's region in CTA `cta`, in use `r` of the slot (its
thread's earlier commits to the slot, `readUse`), reads the write of the copy of use `r` by the
loader of `cta` (`read_source`):

* **The copy exists.** The MMA lane's successful full poll for use `r` observed every copy of
  use `r` (`PairTmaRing.copy_exists`); the byte lies in box `j` of the region at element
  `(x, y)`, byte `z` (`region_box`), and copy `j` of use `r` is the copy with `copies · r + j`
  earlier ones. Its map and coordinates are `copySpec` of its count (`RingCopies.copy`): the Q
  half of the use's item, or the K or V block of the use's item and block (`useItem`,
  `useBlock`).
* **It precedes the read** (`bytes_ordered`, its use is the read's).
* **Every other write of the byte is ordered** around them: it is a copy of the same loader
  (`RingFacts.only_copies`, `RingFacts.write`); of an earlier use it precedes the copy
  (`copies_ordered`), of a later one it follows the read (`bytes_ordered`), and in the same use
  it is the same copy writing the same element (its box and element are those of the byte,
  `copy_box`, `TensorCopy.box_offset_inj`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof AsyncCopy MBarrier PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Rings

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- Two threads of the pair of a ring byte's CTA access it as a `cta_group::2` pair. -/
theorem pairAsync_ring (hpre : Pre P L mem0) {b : FBar} {cta g1 g2 : Nat} {l : Loc}
    (hl : InRegion L cta b l) (hg1 : g1 < L.threads) (hg2 : g2 < L.threads)
    (hc1 : ctaOf L g1 / 2 = cta / 2) (hc2 : ctaOf L g2 / 2 = cta / 2) : PairAsync L l g1 g2 := by
  have hgr := hpre.grid
  have hcg1 := cta_lt hg1
  have hcg2 := cta_lt hg2
  have hsc : ∀ {u v : Nat}, u < L.grid → v < L.grid → u / 2 = v / 2 →
      SameCtaGroup L .two u v := by
    intro u v hu hv huv
    rw [sameCtaGroup_iff]
    refine ⟨⟨hu, hv, ?_⟩, ?_⟩
    · simp [Launch.oneDim_clusterOfCta hpre.oneDimLaunch.1, hpre.cluster, huv]
    · simp only [Launch.oneDim_rankOfCta hpre.oneDimLaunch.1, hpre.cluster, CtaGroup.size]
      omega
  have hlc : l.cta < L.grid := by rw [hl.2.1]; omega
  exact ⟨hl.1, hsc hcg1 hcg2 (by simp only [ctaOf] at hc1 hc2; omega),
    hsc hcg1 hlc (by rw [hl.2.1]; simp only [ctaOf] at hc1; omega)⟩

/-- The written element of a copy covering a ring byte: its slot and the byte's box. -/
theorem copy_elem (hcp : RingCopies P L X) (ht : RingFacts L X)
    (hX : Consistent L kernel asms mem0 X) {b : FBar} (hb : b.isFull) {cta g k x y z : Nat}
    {l : Loc} (hl : InRegion L cta b l) (hw : AsyncCovers X (g, k) (.write (.load x y z)) l) :
    ∃ pc al, X.get (g, k) = some ⟨pc, .tensorIssue al
        (copySpec P L g b (((X.tr g).take k).countP (issuesTo (b.loc L (2 * (cta / 2))))))⟩ ∧
      ctaOf L g = cta ∧
      TensorCopy.writeLoc (copySpec P L g b
        (((X.tr g).take k).countP (issuesTo (b.loc L (2 * (cta / 2)))))) x y z = some l := by
  obtain ⟨pc, al, sp, he, hm, hc⟩ := write_slot ht hb hl hw
  have hsp := hcp.copy (V5.Frame.lt_of_get hX he) he hm hb
  obtain ⟨acc, wf, ⟨-, s, addr, ⟨pc2, hTI⟩, hwl, hsz⟩, hcov⟩ := hw
  rw [he] at hTI
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tensorIssue.injEq] at hTI
  obtain ⟨-, -, rfl⟩ := hTI
  rw [covers_one hcov hsz, hsp] at hwl
  rw [hsp] at he
  exact ⟨pc, al, he, hc, hwl⟩

/-- Two boxes of one region meeting at one byte are one box at one offset. -/
theorem box_eq {b : FBar} (hb : b.isFull) {j j' o o' : Nat} (hj : j < b.copies)
    (hj' : j' < b.copies) (ho : o < b.copyBytes) (ho' : o' < b.copyBytes)
    (h : boxBase L b j + o = boxBase L b j' + o') : j = j' ∧ o = o' := by
  have hc : b.copies ≤ 2 := by
    cases b <;> simp_all [FBar.isFull, FBar.copies]
    split_ifs <;> omega
  simp only [boxBase] at h
  have hj2 : j = 0 ∨ j = 1 := by omega
  have hj2' : j' = 0 ∨ j' = 1 := by omega
  rcases hj2 with rfl | rfl <;> rcases hj2' with rfl | rfl <;> simp at h ⊢ <;> omega

/-- **The source of a ring byte an MMA reads.** An MMA read of a byte of slot `b`'s region in
CTA `cta` reads the write of element `(x, y)`, byte `z`, of the copy of its use by `cta`'s
loader: the copy's map and coordinates are `copySpec` of its count, and every other write of
the byte is ordered before that write or after the read. -/
theorem read_source (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : RingFacts L X) (htm : TmemFacts L X) (hinit : RingInit L X)
    (hcp : RingCopies P L X) {b : FBar} (hb : b.isFull) {cta gm km idx : Nat} {isB : Bool}
    {l : Loc} (hl : InRegion L cta b l) (hr : AsyncCovers X (gm, km) (.mmaRead isB idx) l) :
    ∃ gl kl pc al x y z,
      X.get (gl, kl) = some ⟨pc, .tensorIssue al
        (copySpec P L gl b (((X.tr gl).take kl).countP (issuesTo (b.loc L (2 * (cta / 2))))))⟩ ∧
      ctaOf L gl = cta ∧ copyUse L X (cta / 2) b (gl, kl) = readUse L X (cta / 2) b (gm, km) ∧
      TensorCopy.writeLoc (copySpec P L gl b
        (((X.tr gl).take kl).countP (issuesTo (b.loc L (2 * (cta / 2)))))) x y z = some l ∧
      modelCausality L X l (.async (gl, kl) (.write (.load x y z)))
          (.async (gm, km) (.mmaRead isB idx)) ∧
      ∀ w a bs, X.MemWrites w a bs → a.Covers l →
        w = .async (gl, kl) (.write (.load x y z)) ∨
          modelCausality L X l w (.async (gl, kl) (.write (.load x y z))) ∨
          modelCausality L X l (.async (gm, km) (.mmaRead isB idx)) w := by
  have H := hyp hpre hX ht htm hinit hb (cta / 2)
  set S := slot L X (cta / 2) b with hS
  obtain ⟨hT, hgm, hpol⟩ := read_slot hX ht hb hl hr
  set r := readUse L X (cta / 2) b (gm, km) with hrdef
  have hr' : r < okPolls S.full (X.tr (S.cons 0)) := by
    have := PairTmaRing.okPolls_take_le S.full (X.tr (S.cons 0)) km
    rw [← hgm]
    exact lt_of_lt_of_le (by exact hpol) (by rw [hgm]; exact this)
  obtain ⟨j, x, y, z, hj, hx, hy, hz, hleq⟩ := region_box hb hl
  set a : Fin 2 := ⟨cta % 2, Nat.mod_lt _ (by decide)⟩ with ha
  obtain ⟨kl, pc, al, sp, he, hm, hcnt⟩ := PairTmaRing.copy_exists hX H (b := 0) hr' a
    (j := j) hj
  have hgl := V5.Frame.lt_of_get hX he
  have hcl : ctaOf L (S.prod a) = cta := by rw [ctaOf_lead hpre a]; simp only [ha]; omega
  have hsp := hcp.copy hgl he hm hb
  have hcnt' : ((X.tr (S.prod a)).take kl).countP (issuesTo (b.loc L (2 * (cta / 2)))) =
      b.copies * r + j := hcnt
  have hmod : (b.copies * r + j) % b.copies = j := by
    rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hj
  have hdiv : (b.copies * r + j) / b.copies = r := by
    have := copies_pos hb
    rw [Nat.mul_add_div this, Nat.div_eq_of_lt hj]; rfl
  have hwl : TensorCopy.writeLoc (copySpec P L (S.prod a) b (b.copies * r + j)) x y z = some l := by
    rw [copy_writeLoc hb _ hx hy hz, hmod, hleq, hcl]
  rw [hcnt'] at hsp
  rw [hsp] at he
  have hcw : AsyncCovers X (S.prod a, kl) (.write (.load x y z)) l :=
    ⟨{ loc := l, size := 1 }, true, ⟨rfl, _, al, ⟨pc, he⟩, hwl, rfl⟩,
      ⟨rfl, rfl, le_refl _, Nat.lt_succ_self _⟩⟩
  have huse : copyUse L X (cta / 2) b (S.prod a, kl) = r := by
    simp only [copyUse]
    rw [show 2 * (cta / 2) = 2 * (cta / 2) from rfl]
    exact hcnt'.symm ▸ hdiv
  have hgm' : gm < L.threads := lt_of_pairTc hX hT
  have hcm : ctaOf L gm = 2 * (cta / 2) := by rw [hgm]; exact ctaOf_cons hpre 0
  obtain ⟨hWR, -⟩ := bytes_ordered hpre hX ht htm hinit hb hl hcw hr
  refine ⟨S.prod a, kl, pc, al, x, y, z, by rw [hcnt']; exact he, hcl, huse,
    by rw [hcnt']; exact hwl,
    modelCausality_pair_direct
      (pairAsync_ring (g1 := S.prod a) (g2 := gm) hpre hl hgl hgm' (by omega) (by omega))
      (.inr hT) (hWR huse.le), ?_⟩
  intro w acc bs hwr hcov
  obtain ⟨i', x', y', z', rfl⟩ := ht.only_copies hwr hcov hb hl
  have hcw' : AsyncCovers X i' (.write (.load x' y' z')) l :=
    ⟨acc, true, Execution.MemWrites.intent hwr, hcov⟩
  obtain ⟨g', k'⟩ := i'
  obtain ⟨pc', al', he', hc', hwl'⟩ := copy_elem hcp ht hX hb hl hcw'
  obtain ⟨pc0, al0, sp0, he0, hm0, -⟩ := write_slot ht hb hl hcw'
  obtain ⟨a2, rfl, hca2, -, -⟩ := full_issue hX ht hb he0 hm0
  have ha2 : a2 = a := Fin.ext (by simp only [ha]; omega)
  subst ha2
  have hg' := V5.Frame.lt_of_get hX he'
  rcases Nat.lt_trichotomy (copyUse L X (cta / 2) b (S.prod a, k')) r with hlt | heq | hgt
  · obtain ⟨-, hch⟩ := copies_ordered hpre hX ht htm hinit hb hl hcw' hcw (by rw [huse]; exact hlt)
    exact .inr (.inl ⟨.inl ⟨hg', hgl, rfl⟩, hch⟩)
  · -- The same use: the same copy and element.
    set cnt' := ((X.tr (S.prod a)).take k').countP (issuesTo (b.loc L (2 * (cta / 2))))
      with hcnt'd
    obtain ⟨hx', hy', hz', hl'⟩ := copy_box hb hwl'
    rw [hc'] at hl'
    have hl0 : l = ⟨.shared, cta, boxBase L b j +
        TensorSwizzle.offset .b128 (boxBase L b j) (128 * y + 2 * x + z)⟩ := hleq
    rw [hl0] at hl'
    simp only [Loc.mk.injEq, true_and] at hl'
    obtain ⟨hjj, hoo⟩ := box_eq hb hj (Nat.mod_lt _ (copies_pos hb))
      (box_offset_lt' hb _ hx hy hz) (box_offset_lt' hb _ hx' hy' hz') hl'
    rw [← hjj] at hoo
    obtain ⟨rfl, rfl, rfl⟩ := TensorCopy.box_offset_inj (base := boxBase L b j) hx hz hx' hz' hoo
    have hu' : cnt' / b.copies = r := heq
    have hcc : cnt' = b.copies * r + j := by
      have := Nat.div_add_mod cnt' b.copies
      rw [hu', ← hjj] at this
      omega
    have hmb : ∀ c, (copySpec P L (S.prod a) b c).mbar = b.loc L (2 * (cta / 2)) := by
      intro c; simp only [copySpec, pairBase, hcl]
    have hkk : k' = kl := PairTmaRing.issue_index_unique he' (hmb _) he (hmb _) (by
      rw [← hcnt'd, hcc, hcnt'])
    subst hkk
    exact .inl rfl
  · have hrc : readUse L X (cta / 2) b (gm, km) < copyUse L X (cta / 2) b (S.prod a, k') := hgt
    obtain ⟨-, hRW⟩ := bytes_ordered hpre hX ht htm hinit hb hl hcw' hr
    exact .inr (.inr (modelCausality_pair_direct
      (pairAsync_ring (g1 := gm) (g2 := S.prod a) hpre hl hgm' hg' (by omega) (by omega))
      (.inl hT) (hRW hrc)))

end Rings

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The ring regions' conflicts are ordered

A byte of a Q stage or a KV slot (`InRings`: the region of a full barrier in some CTA) is
accessed only by the ring's copies and MMA reads (`ring_access`): a thread's accesses lie below
the ring regions (`OlderFacts.access_low`), a tensor store reads a staging buffer
(`OutputFacts.store_tma`), and the kernel has no cancellation request or bulk copy
(`TmemFacts`). Of two conflicting accesses of the byte (`ring_ordered`):

* a copy and an MMA read are ordered by their uses (`modelCausality_ordered`);
* two copies of distinct uses are one loader's, ordered through an MMA read of the earlier use
  (`copies_ordered`); two copies of the same use writing the byte are the same copy writing the
  same element (`same_use_copy`: the byte's box and offset fix the copy and the slot), so they
  are one access and no conflict;
* two MMA reads do not conflict. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof AsyncCopy MBarrier PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Rings

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A byte of the region of a full barrier of the rings, in some CTA. -/
@[expose] def InRings (L : Launch) (l : Loc) : Prop := ∃ c b, FBar.isFull b ∧ InRegion L c b l

/-- **An access of a ring byte** is a copy's write or an MMA read. -/
theorem ring_access (hX : Consistent L kernel asms mem0 X) (hout : OutputFacts L X)
    (htm : TmemFacts L X) (ho : OlderFacts P L X) {ref : Ref} {a : Acc} {w : Bool} {l : Loc}
    {c : Nat} {b : FBar} (h : X.Intent ref a w) (hc : a.Covers l) (hb : b.isFull)
    (hl : InRegion L c b l) :
    (∃ i x y z, ref = .async i (.write (.load x y z))) ∨
      ∃ i isB idx, ref = .async i (.mmaRead isB idx) := by
  have hpast := region_past hb hl
  rcases Execution.shared_intent h hc hl.1 with ⟨⟨g, k⟩, rfl, hae⟩ | ⟨i, isB, idx, rfl⟩ |
      ⟨i, x, y, k, rfl⟩ | ⟨i, x, y, z, rfl⟩ | ⟨i, c', s, tg, -, ⟨pc, hci⟩, -⟩ |
      ⟨i, q, s, -, ⟨pc, hbk⟩⟩ | ⟨i, -, ⟨pc, hbp⟩⟩
  · have := ho.access_low hae hc
    omega
  · exact .inr ⟨i, isB, idx, rfl⟩
  · exfalso
    obtain ⟨-, sp, addr, ⟨pc, hget⟩, hloc, hsz⟩ := h
    obtain ⟨-, st, hst, hsrc⟩ := hout.store_tma (event_thread_lt hX hget) hget
    have hl' := hsrc.2.1 x y k a.loc hloc
    rw [covers_one hc hsz] at hl'
    obtain ⟨-, -, -, h4⟩ := hl'
    omega
  · exact .inl ⟨i, x, y, z, rfl⟩
  · exact (htm.no_clc hci).elim
  · exact (htm.no_bulk hbk).elim
  · exact (htm.no_prefetch hbp).elim

/-- **Two copies of one ring byte in the same use are the same copy writing the same
element.** -/
theorem same_use_copy (hX : Consistent L kernel asms mem0 X) (ht : RingFacts L X)
    (hcp : RingCopies P L X) {b : FBar} (hb : b.isFull) {cta g1 k1 g2 k2 x y z x' y' z' : Nat}
    {l : Loc} (hl : InRegion L cta b l) (hw1 : AsyncCovers X (g1, k1) (.write (.load x y z)) l)
    (hw2 : AsyncCovers X (g2, k2) (.write (.load x' y' z')) l)
    (heq : copyUse L X (cta / 2) b (g1, k1) = copyUse L X (cta / 2) b (g2, k2)) :
    g1 = g2 ∧ k1 = k2 ∧ x = x' ∧ y = y' ∧ z = z' := by
  obtain ⟨pc0, al0, sp0, he0, hm0, -⟩ := write_slot ht hb hl hw1
  obtain ⟨pc0', al0', sp0', he0', hm0', -⟩ := write_slot ht hb hl hw2
  obtain ⟨a1, rfl, hca1, -, -⟩ := full_issue hX ht hb he0 hm0
  obtain ⟨a2, rfl, hca2, -, -⟩ := full_issue hX ht hb he0' hm0'
  obtain ⟨pc1, al1, he1, hc1, hwl1⟩ := copy_elem hcp ht hX hb hl hw1
  obtain ⟨pc2, al2, he2, hc2, hwl2⟩ := copy_elem hcp ht hX hb hl hw2
  have ha : a1 = a2 := Fin.ext (by omega)
  subst ha
  set S := slot L X (cta / 2) b
  set c1 := ((X.tr (S.prod a1)).take k1).countP (issuesTo (b.loc L (2 * (cta / 2)))) with hc1d
  set c2 := ((X.tr (S.prod a1)).take k2).countP (issuesTo (b.loc L (2 * (cta / 2)))) with hc2d
  obtain ⟨hx, hy, hz, hl1⟩ := copy_box hb hwl1
  obtain ⟨hx', hy', hz', hl2⟩ := copy_box hb hwl2
  rw [hl1] at hl2
  simp only [Loc.mk.injEq, true_and] at hl2
  obtain ⟨hjj, hoo⟩ := box_eq hb (Nat.mod_lt _ (copies_pos hb)) (Nat.mod_lt _ (copies_pos hb))
    (box_offset_lt' hb _ hx hy hz) (box_offset_lt' hb _ hx' hy' hz') hl2
  rw [← hjj] at hoo
  obtain ⟨rfl, rfl, rfl⟩ := TensorCopy.box_offset_inj (base := boxBase L b (c1 % b.copies)) hx hz
    hx' hz' hoo
  have hu : c1 / b.copies = c2 / b.copies := heq
  have hcc : c1 = c2 := by
    have e1 := Nat.div_add_mod c1 b.copies
    have e2 := Nat.div_add_mod c2 b.copies
    rw [hu, hjj] at e1
    omega
  have hmb : ∀ c, (copySpec P L (S.prod a1) b c).mbar = b.loc L (2 * (cta / 2)) := by
    intro c
    simp only [copySpec, pairBase, hc1]
  exact ⟨rfl, PairTmaRing.issue_index_unique he1 (hmb _) he2 (hmb _) hcc, rfl, rfl, rfl⟩

/-- **The ring regions' conflicts are ordered.** -/
theorem ring_ordered (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : RingFacts L X) (htm : TmemFacts L X) (hinit : RingInit L X) (hcp : RingCopies P L X)
    (hout : OutputFacts L X) (ho : OlderFacts P L X) : ConflictsOrdered L X (InRings L) := by
  intro e f a a' l hcon ha ha' ⟨c, b, hb, hl⟩
  obtain ⟨hne, we, wf, he, hf, hw, -⟩ := hcon
  rcases ring_access hX hout htm ho he ha hb hl with ⟨⟨g1, k1⟩, x, y, z, rfl⟩ |
      ⟨⟨g1, k1⟩, isB, idx, rfl⟩ <;>
    rcases ring_access hX hout htm ho hf ha' hb hl with ⟨⟨g2, k2⟩, x', y', z', rfl⟩ |
      ⟨⟨g2, k2⟩, isB', idx', rfl⟩
  · have hw1 : AsyncCovers X (g1, k1) (.write (.load x y z)) l := ⟨a, we, he, ha⟩
    have hw2 : AsyncCovers X (g2, k2) (.write (.load x' y' z')) l := ⟨a', wf, hf, ha'⟩
    obtain ⟨pc1, al1, sp1, he1, -, -⟩ := write_slot ht hb hl hw1
    have hg1 := V5.Frame.lt_of_get hX he1
    rcases Nat.lt_trichotomy (copyUse L X (c / 2) b (g1, k1)) (copyUse L X (c / 2) b (g2, k2))
      with hlt | heq | hgt
    · obtain ⟨rfl, hch⟩ := copies_ordered hpre hX ht htm hinit hb hl hw1 hw2 hlt
      exact .inl ⟨.inl ⟨hg1, hg1, rfl⟩, hch⟩
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same_use_copy hX ht hcp hb hl hw1 hw2 heq
      exact (hne rfl).elim
    · obtain ⟨rfl, hch⟩ := copies_ordered hpre hX ht htm hinit hb hl hw2 hw1 hgt
      exact .inr ⟨.inl ⟨hg1, hg1, rfl⟩, hch⟩
  · exact modelCausality_ordered hpre hX ht htm hinit hb hl ⟨a, we, he, ha⟩ ⟨a', wf, hf, ha'⟩
  · exact (modelCausality_ordered hpre hX ht htm hinit hb hl ⟨a', wf, hf, ha'⟩ ⟨a, we, he, ha⟩).symm
  · exfalso
    obtain ⟨rfl, -⟩ := he
    obtain ⟨rfl, -⟩ := hf
    rcases hw with h | h <;> cases h

end Rings

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # Which input element a ring copy loads

A ring copy (`copySpec`) loads a box of the Q, K or V map (`inputBase`, `inputRows`) at the
coordinates `{d, row, head, batch}` of its use and box (`copyOrigin`: `copyCol`, `copyRow`,
`copyHead`, `copyBatch`, `copyOrigin_eq`). Slot `(x, y)`, byte `z` of the box reads byte `z` of
the input's element `(copyBatch, copyHead, copyRow + y, copyCol + x)`,
which is inside the input when the copy's item exists (`copy_readLoc`): the coordinates of an
existing item are in range (`Schedule.coords_eq`, `Schedule.coords_lt`), `seqlen_q` is a multiple
of 512 and `seqlen_k` of 128. Byte `z` of that element at launch is byte `z` of its FP16 value
(`input_byte`, `Pre.inputQ`, `Pre.inputK`, `Pre.inputV`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof TensorDescriptor PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace SmemElements

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- The base address of the input a full barrier's copies load: Q for a Q stage, K for an even
KV slot, V for an odd one. -/
@[expose] def inputBase (P : Params) : FBar → Nat
  | .kvFull s => if s.val % 2 = 0 then P.kBase else P.vBase
  | _ => P.qBase

/-- The rows of the input a full barrier's copies load: `seqlen_q` for Q, `seqlen_k` for K and
V. -/
@[expose] def inputRows (P : Params) : FBar → Nat
  | .kvFull _ => P.sk
  | _ => P.sq

/-- The value of element `(batch, head, row, d)` of the input a full barrier's copies load. -/
@[expose] def inputValue (P : Params) (b : FBar) (batch head row d : Nat) : ℝ :=
  match b with
  | .kvFull s => if s.val % 2 = 0 then P.k batch head row d else P.v batch head row d
  | _ => P.q batch head row d

/-- The work item's coordinates of the use of the copy by thread `g` on full barrier `b` with
`cnt` earlier ones there: (batch, head, query block). -/
@[expose]
def copyCoords (P : Params) (L : Launch) (g : Nat) (b : FBar) (cnt : Nat) : Nat × Nat × Nat :=
  coordsOf L (workOf L g (useItem P b (cnt / b.copies)))

/-- The batch of that copy's box. -/
@[expose] def copyBatch (P : Params) (L : Launch) (g : Nat) (b : FBar) (cnt : Nat) : Nat :=
  (copyCoords P L g b cnt).1

/-- The head of that copy's box. -/
@[expose] def copyHead (P : Params) (L : Launch) (g : Nat) (b : FBar) (cnt : Nat) : Nat :=
  (copyCoords P L g b cnt).2.1

/-- The first row of that copy's box: Q rows `512 m + 256 st + 128 r`, K rows
`128 blk + 64 r`, V rows `128 blk` (`r` the CTA's rank in its pair). -/
@[expose] def copyRow (P : Params) (L : Launch) (g : Nat) (b : FBar) (cnt : Nat) : Nat :=
  match b with
  | .qFull st => 512 * (copyCoords P L g b cnt).2.2 + 256 * st.val + 128 * (ctaOf L g % 2)
  | .kvFull s =>
    if s.val % 2 = 0 then 128 * useBlock P b (cnt / b.copies) + 64 * (ctaOf L g % 2)
    else 128 * useBlock P b (cnt / b.copies)
  | _ => 0

/-- The first head-dimension column of that copy's box: `64 j` for copy `j` of a Q or K use,
`64 r` for a V use. -/
@[expose] def copyCol (L : Launch) (g : Nat) (b : FBar) (cnt : Nat) : Nat :=
  match b with
  | .kvFull s => if s.val % 2 = 0 then 64 * (cnt % b.copies) else 64 * (ctaOf L g % 2)
  | _ => 64 * (cnt % b.copies)

/-- The origin of a ring copy's box, coordinate by coordinate. -/
theorem copyOrigin_eq {g : Nat} {b : FBar} (hb : b.isFull) (cnt : Nat) :
    copyOrigin P L g b (cnt / b.copies) (cnt % b.copies) =
      ![((copyCol L g b cnt : Nat) : Int), ((copyRow P L g b cnt : Nat) : Int),
        ((copyHead P L g b cnt : Nat) : Int), ((copyBatch P L g b cnt : Nat) : Int)] := by
  cases b with
  | qFull st => rfl
  | kvFull s =>
    by_cases hs : s.val % 2 = 0
    · simp only [copyOrigin, copyCol, copyRow, hs, ↓reduceIte]
      rfl
    · simp only [copyOrigin, copyCol, copyRow, hs, ↓reduceIte]
      rfl
  | _ => cases hb

/-- **Two copies of one use and box by the same CTA load one box**: the same coordinates. -/
theorem copy_congr {g g' : Nat} {b : FBar} {cnt cnt' : Nat} (hc : ctaOf L g = ctaOf L g')
    (hu : cnt / b.copies = cnt' / b.copies) (hj : cnt % b.copies = cnt' % b.copies) :
    copyBatch P L g b cnt = copyBatch P L g' b cnt' ∧
      copyHead P L g b cnt = copyHead P L g' b cnt' ∧
      copyRow P L g b cnt = copyRow P L g' b cnt' ∧ copyCol L g b cnt = copyCol L g' b cnt' := by
  have hw : copyCoords P L g b cnt = copyCoords P L g' b cnt' := by
    simp only [copyCoords, workOf, clusterOf, hc, hu]
  refine ⟨by simp only [copyBatch, hw], by simp only [copyHead, hw], ?_, ?_⟩
  · cases b <;> simp only [copyRow, hw, hc, hu]
  · cases b <;> simp only [copyCol, hc, hj]

/-- The element indices of column `x` of row `y` of a kernel map's box. -/
theorem tiled_indexOf {base rows boxRows : Nat} {fill : Fill} {cls : AllocationClass} {x y : Nat}
    (hy : y < boxRows) :
    TensorTile.indexOf (FlashAttn4Fwd.encodeTiled base rows P.h P.b boxRows fill cls).box x y =
      ![x, y, 0, 0] := by
  funext a
  have : y / boxRows = 0 := Nat.div_eq_of_lt hy
  fin_cases a <;> simp [TensorTile.indexOf, TensorTile.unflatten, TensorTile.count,
    TensorTile.step, FlashAttn4Fwd.encodeTiled, Nat.mod_eq_of_lt hy, this] <;> rfl

/-- The kernel map's address of byte `z` of element `(bt, hd, row, d)` in range. -/
theorem tiled_lookup {base rows boxRows : Nat} {fill : Fill} {cls : AllocationClass}
    {bt hd row d z : Nat} (hb : bt < P.b) (hh : hd < P.h) (hr : row < rows) (hd' : d < 128)
    (hz : z < 2) :
    TensorAddress.lookup (geometry (FlashAttn4Fwd.encodeTiled base rows P.h P.b boxRows fill cls))
      ![((d : Nat) : Int), ((row : Nat) : Int), ((hd : Nat) : Int), ((bt : Nat) : Int)] z =
      some ((elementLoc P base rows bt hd row d).at z).addr := by
  apply (TensorAddress.lookup_some_iff _ _ _ _).mpr
  refine ⟨fun axis => ?_, by simpa [geometry, FlashAttn4Fwd.encodeTiled, Format.bytes] using hz,
    ?_⟩
  · fin_cases axis <;> simp [geometry, FlashAttn4Fwd.encodeTiled] <;> omega
  · unfold TensorAddress.byteAddress
    rw [Fin.sum_univ_four]
    show _ = base + ((d : Int).toNat * 2 + (row : Int).toNat * (256 * P.h) +
      (hd : Int).toNat * 256 + (bt : Int).toNat * (256 * P.h * rows)) + z
    simp only [Int.toNat_natCast, elementLoc, Loc.at]
    ring

/-- **The global byte a slot of a kernel map's box reads**: byte `z` of the element at the
box's origin plus `(x, y)`, when it is in range. -/
theorem tiled_readLoc {base rows boxRows : Nat} {fill : Fill} {cls : AllocationClass}
    {sb mb : Loc} {ca : Bool} {grp : CtaGroup} {d0 r0 hd bt x y z : Nat} (hx : x < 64)
    (hy : y < boxRows) (hz : z < 2) (hd' : d0 + x < 128) (hr : r0 + y < rows) (hh : hd < P.h)
    (hb : bt < P.b) :
    TensorCopy.readLoc ⟨⟨3, FlashAttn4Fwd.encodeTiled base rows P.h P.b boxRows fill cls,
        ![((d0 : Nat) : Int), ((r0 : Nat) : Int), ((hd : Nat) : Int), ((bt : Nat) : Int)], sb,
        none⟩, mb, ca, grp⟩ x y z =
      some ((elementLoc P base rows bt hd (r0 + y) (d0 + x)).at z) := by
  have hc : x < TensorTile.count
      (FlashAttn4Fwd.encodeTiled base rows P.h P.b boxRows fill cls).box 0 := by
    simpa [FlashAttn4Fwd.encodeTiled, TensorTile.count, TensorTile.step] using hx
  have hrw : y < TensorTile.rows
      (FlashAttn4Fwd.encodeTiled base rows P.h P.b boxRows fill cls).box := by
    simpa [FlashAttn4Fwd.encodeTiled, TensorTile.rows, TensorTile.rowsOf, TensorTile.count,
      TensorTile.step] using hy
  have hzb : z < (FlashAttn4Fwd.encodeTiled base rows P.h P.b boxRows fill cls).format.bytes := by
    simpa [FlashAttn4Fwd.encodeTiled, Format.bytes] using hz
  have hslot : TensorTransfer.slotAt (FlashAttn4Fwd.encodeTiled base rows P.h P.b boxRows fill cls)
      x y z = some ⟨⟨x, hc⟩, ⟨y, hrw⟩, ⟨z, hzb⟩⟩ := by
    unfold TensorTransfer.slotAt
    simp only [hc, hrw, hzb, dite_true]
  have hcoord : TensorTile.coord (FlashAttn4Fwd.encodeTiled base rows P.h P.b boxRows fill cls).box
      ![((d0 : Nat) : Int), ((r0 : Nat) : Int), ((hd : Nat) : Int), ((bt : Nat) : Int)]
      (TensorTile.indexOf (FlashAttn4Fwd.encodeTiled base rows P.h P.b boxRows fill cls).box x y) =
      ![((d0 + x : Nat) : Int), ((r0 + y : Nat) : Int), ((hd : Nat) : Int),
        ((bt : Nat) : Int)] := by
    rw [tiled_indexOf hy]
    funext a
    fin_cases a <;> simp [TensorTile.coord, TensorTile.step, FlashAttn4Fwd.encodeTiled]
  rw [TensorCopy.readLoc_source, hslot]
  simp only [Option.bind_some, TensorCopy.source, TensorBox.globalAddress,
    TensorTransfer.globalAddress, TensorTransfer.coord, TensorTransfer.index]
  erw [hcoord, tiled_lookup hb hh hr hd' hz]
  rfl

/-- The coordinates of an existing item are in range. -/
theorem coords_in (hpre : Pre P L mem0) {w : Nat} (hw : w < totOf L) :
    (coordsOf L w).1 < P.b ∧ (coordsOf L w).2.1 < P.h ∧ (coordsOf L w).2.2 < P.blocks := by
  have h1 := Schedule.totOf_items hpre
  have h2 := totOf_lt hpre
  rw [Schedule.coords_eq hpre (by omega)]
  exact Schedule.coords_lt hpre (by omega)

/-- **The input byte a ring copy's slot reads.** Slot `(x, y)`, byte `z` of a copy of an existing
item reads byte `z` of the input's element `(copyBatch, copyHead, copyRow + y, copyCol + x)`,
which is in range. -/
theorem copy_readLoc (hpre : Pre P L mem0) {g : Nat} {b : FBar} (hb : b.isFull) (cnt : Nat)
    (hw : workOf L g (useItem P b (cnt / b.copies)) < totOf L) {x y z : Nat} (hx : x < 64)
    (hy : y < b.copyBytes / 128) (hz : z < 2) :
    copyBatch P L g b cnt < P.b ∧ copyHead P L g b cnt < P.h ∧
      copyRow P L g b cnt + y < inputRows P b ∧ copyCol L g b cnt + x < 128 ∧
      TensorCopy.readLoc (copySpec P L g b cnt) x y z = some ((elementLoc P (inputBase P b)
        (inputRows P b) (copyBatch P L g b cnt) (copyHead P L g b cnt)
        (copyRow P L g b cnt + y) (copyCol L g b cnt + x)).at z) := by
  obtain ⟨h1, h2, h3⟩ := coords_in hpre hw
  have hr : ctaOf L g % 2 < 2 := Nat.mod_lt _ (by decide)
  have hsk : 128 * kvBlocks P = P.sk := by
    have := hpre.skDiv128
    unfold kvBlocks
    omega
  have hsq : 512 * P.blocks = P.sq := by
    have := hpre.sqDiv512
    unfold Params.blocks
    omega
  have hskp := hpre.skPos
  have hsp : copySpec P L g b cnt = ⟨⟨3, copyMap P b,
      ![((copyCol L g b cnt : Nat) : Int), ((copyRow P L g b cnt : Nat) : Int),
        ((copyHead P L g b cnt : Nat) : Int), ((copyBatch P L g b cnt : Nat) : Int)],
      ⟨.shared, ctaOf L g, L.sharedBase + b.regionOff + cnt % b.copies * b.copyBytes⟩, none⟩,
      b.loc L (pairBase L g), true, .two⟩ := by
    rw [← copyOrigin_eq hb]
    rfl
  rw [hsp]
  have hb1 : copyBatch P L g b cnt < P.b := h1
  have hh1 : copyHead P L g b cnt < P.h := h2
  cases b with
  | qFull st =>
    have hst := st.isLt
    have hy' : y < 128 := by simpa [FBar.copyBytes] using hy
    have hrow : copyRow P L g (.qFull st) cnt + y < P.sq := by
      simp only [copyRow, copyCoords]
      omega
    have hcol : copyCol L g (.qFull st) cnt + x < 128 := by
      simp only [copyCol, FBar.copies]
      omega
    exact ⟨hb1, hh1, hrow, hcol, tiled_readLoc hx hy' hz hcol hrow hh1 hb1⟩
  | kvFull s =>
    have hcp : cnt % (FBar.kvFull s).copies < 2 := by
      simp only [FBar.copies]
      split_ifs <;> omega
    have hblk : useBlock P (.kvFull s) (cnt / (FBar.kvFull s).copies) < kvBlocks P := by
      simp only [useBlock]
      omega
    by_cases hs : s.val % 2 = 0
    · have hy' : y < 64 := by simpa [FBar.copyBytes, hs] using hy
      have hrow : copyRow P L g (.kvFull s) cnt + y < P.sk := by
        simp only [copyRow, hs, ↓reduceIte]
        omega
      have hcol : copyCol L g (.kvFull s) cnt + x < 128 := by
        simp only [copyCol, hs, ↓reduceIte]
        omega
      have hm : copyMap P (.kvFull s) =
          FlashAttn4Fwd.encodeTiled P.kBase P.sk P.h P.b 64 P.kFill P.kClass := by
        simp only [copyMap, hs, ↓reduceIte]
        rfl
      simp only [inputBase, inputRows, hs, ↓reduceIte]
      rw [hm]
      exact ⟨hb1, hh1, hrow, hcol, tiled_readLoc hx hy' hz hcol hrow hh1 hb1⟩
    · have hy' : y < 128 := by simpa [FBar.copyBytes, hs] using hy
      have hrow : copyRow P L g (.kvFull s) cnt + y < P.sk := by
        simp only [copyRow, hs, ↓reduceIte]
        omega
      have hcol : copyCol L g (.kvFull s) cnt + x < 128 := by
        simp only [copyCol, hs, ↓reduceIte]
        omega
      have hm : copyMap P (.kvFull s) =
          FlashAttn4Fwd.encodeTiled P.vBase P.sk P.h P.b 128 P.vFill P.vClass := by
        simp only [copyMap, hs, ↓reduceIte]
        rfl
      simp only [inputBase, inputRows, hs, ↓reduceIte]
      rw [hm]
      exact ⟨hb1, hh1, hrow, hcol, tiled_readLoc hx hy' hz hcol hrow hh1 hb1⟩
  | _ => cases hb

/-- **An input byte at launch** is the byte of its element's FP16 value. -/
theorem input_byte (hpre : Pre P L mem0) {b : FBar} (hb : b.isFull) {bt hd row d z : Nat}
    (hbt : bt < P.b) (hhd : hd < P.h) (hr : row < inputRows P b) (hd' : d < 128) (hz : z < 2) :
    mem0 ((elementLoc P (inputBase P b) (inputRows P b) bt hd row d).at z) =
      some (some ((Value.float .f16 (inputValue P b bt hd row d)).byteAt z)) := by
  cases b with
  | qFull st => exact hpre.inputQ bt hbt hd hhd row hr d hd' z hz
  | kvFull s =>
    by_cases hs : s.val % 2 = 0
    · simp only [inputBase, inputRows, inputValue, hs, ↓reduceIte] at hr ⊢
      exact hpre.inputK bt hbt hd hhd row hr d hd' z hz
    · simp only [inputBase, inputRows, inputValue, hs, ↓reduceIte] at hr ⊢
      exact hpre.inputV bt hbt hd hhd row hr d hd' z hz
  | _ => cases hb

/-- An input byte is outside O. -/
theorem input_outside (hpre : Pre P L mem0) {b : FBar} (hb : b.isFull) {bt hd row d z : Nat}
    (hbt : bt < P.b) (hhd : hd < P.h) (hr : row < inputRows P b) (hd' : d < 128) (hz : z < 2) :
    ¬ (((elementLoc P (inputBase P b) (inputRows P b) bt hd row d).at z).cta = 0 ∧
      P.oBase ≤ ((elementLoc P (inputBase P b) (inputRows P b) bt hd row d).at z).addr ∧
      ((elementLoc P (inputBase P b) (inputRows P b) bt hd row d).at z).addr <
        P.oBase + tensorBytes P P.sq) := by
  have key : ∀ base rows, rows = inputRows P b →
      (base + tensorBytes P rows ≤ P.oBase ∨ P.oBase + tensorBytes P P.sq ≤ base) →
      ¬ (((elementLoc P base rows bt hd row d).at z).cta = 0 ∧
        P.oBase ≤ ((elementLoc P base rows bt hd row d).at z).addr ∧
        ((elementLoc P base rows bt hd row d).at z).addr < P.oBase + tensorBytes P P.sq) := by
    rintro base rows hrows hap ⟨-, h1, h2⟩
    rw [← hrows] at hr
    have hlt : ((bt * rows + row) * P.h + hd) * 128 + d < P.b * rows * P.h * 128 := by
      have e1 : bt * rows + row < P.b * rows := by
        calc bt * rows + row < bt * rows + rows := by omega
          _ = (bt + 1) * rows := by ring
          _ ≤ P.b * rows := Nat.mul_le_mul_right _ hbt
      have e2 : (bt * rows + row) * P.h + hd < P.b * rows * P.h := by
        calc (bt * rows + row) * P.h + hd < (bt * rows + row) * P.h + P.h := by omega
          _ = (bt * rows + row + 1) * P.h := by ring
          _ ≤ P.b * rows * P.h := Nat.mul_le_mul_right _ e1
      omega
    have e3 : tensorBytes P rows = P.b * rows * P.h * 128 * 2 := by
      simp only [tensorBytes]
      ring
    simp only [elementLoc, Loc.at] at h1 h2
    omega
  cases b with
  | qFull st => exact key _ _ rfl hpre.outputApartQ
  | kvFull s =>
    by_cases hs : s.val % 2 = 0
    · have := key P.kBase P.sk rfl hpre.outputApartK
      simpa only [inputBase, inputRows, hs, ↓reduceIte] using this
    · have := key P.vBase P.sk rfl hpre.outputApartV
      simpa only [inputBase, inputRows, hs, ↓reduceIte] using this
  | _ => cases hb

end SmemElements

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The shared operand elements of the MMAs: which input element each one is

An MMA reads its shared operands (B, and A when A is in shared memory) from the Q and KV rings
(`MmaReadsRings`, the region layer's premise). Each byte it reads there is the byte the copy of
the read's use wrote (`Rings.read_source`): copy `cnt` of the CTA's loader on the slot, at
element `(x, y)`, byte `z` of its box. That copy's write is visible to the read, so the copy was
notified and wrote the byte (`tensor_notified_of_modelCausality`, `writeByte_of_notified`); it
copied byte `z` of the input element `(copyBatch, copyHead, copyRow + y, copyCol + x)` of Q, K or V
(`copy_readLoc`), which no write reaches (`InputsUnwritten`, the result layer's
`writes_within_output` and `frame`: every global write is a store into O, `input_outside`), so the
byte is its launch byte, byte `z` of the element's FP16 value (`input_byte`). The read returns it
(`mma_read_of_tensor_write`; `ring_byte`).

The two bytes of an operand element are adjacent, the first at an even address
(`OperandSpec.byteLoc_pair`, `OperandSpec.byteLoc_even`), so they are bytes 0 and 1 of one slot
of one box (`Rings.box_eq`, `TensorCopy.box_offset_inj`), loaded by copies of one use, box and
CTA, which have one origin (`copy_congr`): **the element is the FP16 value of that input
element** (`smem_element`). So every element a completed MMA reads from shared memory is an
FP16 value (`smemElements`, the premise `TcMmaSources.SmemElements`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace SmemElements

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **No write reaches a global byte outside O**: the inputs Q, K, V are only read (the result
layer's `frame` of `writes_within_output`). -/
@[expose] def InputsUnwritten (P : Params) (X : Execution) : Prop :=
  ∀ l : Loc, l.space = .global →
    ¬ (l.cta = 0 ∧ P.oBase ≤ l.addr ∧ l.addr < P.oBase + tensorBytes P P.sq) →
      ∀ w a bs, X.MemWrites w a bs → ¬ a.Covers l

/-- **The byte an MMA reads from a ring slot.** An MMA read of a byte `l` of full barrier `b`'s
region in CTA `cta` returns byte `z` of the FP16 value of the input element
`(copyBatch, copyHead, copyRow + y, copyCol + x)` of copy `cnt` of `cta`'s loader on the slot, a
copy of the read's use that writes its slot `(x, y)`, byte `z` at `l`. -/
theorem ring_byte (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : RingFacts L X) (htm : TmemFacts L X) (hinit : Rings.RingInit L X)
    (hcp : RingCopies P L X) (ha : AsyncFacts P L X) (hun : InputsUnwritten P X) {b : FBar}
    (hb : b.isFull) {cta : Nat} {i : EvId} {isB : Bool} {idx : Nat} {l : Loc}
    {observed : Option Byte} (hl : InRegion L cta b l) (hrd : X.MmaRead i isB idx l observed) :
    ∃ g k cnt pc al x y z,
      cnt = ((X.tr g).take k).countP (issuesTo (b.loc L (2 * (cta / 2)))) ∧
      X.get (g, k) = some ⟨pc, .tensorIssue al (copySpec P L g b cnt)⟩ ∧ ctaOf L g = cta ∧
      cnt / b.copies = Rings.readUse L X (cta / 2) b i ∧
      x < 64 ∧ y < b.copyBytes / 128 ∧ z < 2 ∧
      l = ⟨.shared, cta, Rings.boxBase L b (cnt % b.copies) + TensorSwizzle.offset .b128
        (Rings.boxBase L b (cnt % b.copies)) (128 * y + 2 * x + z)⟩ ∧
      TensorCopy.writeLoc (copySpec P L g b cnt) x y z = some l ∧
      copyBatch P L g b cnt < P.b ∧ copyHead P L g b cnt < P.h ∧
      copyRow P L g b cnt + y < inputRows P b ∧ copyCol L g b cnt + x < 128 ∧
      observed = some ((Value.float .f16 (inputValue P b (copyBatch P L g b cnt)
        (copyHead P L g b cnt) (copyRow P L g b cnt + y) (copyCol L g b cnt + x))).byteAt z) := by
  obtain ⟨gm, km⟩ := i
  have hr : AsyncCovers X (gm, km) (.mmaRead isB idx) l :=
    ⟨{ loc := l, size := 1 }, false, ⟨rfl, rfl, hrd.1⟩, ⟨rfl, rfl, le_refl _, Nat.lt_succ_self _⟩⟩
  obtain ⟨g, k, pc, al, x, y, z, hget, hcta, huse, hwl, hvis, hord⟩ :=
    Rings.read_source hpre hX ht htm hinit hcp hb hl hr
  set cnt := ((X.tr g).take k).countP (issuesTo (b.loc L (2 * (cta / 2)))) with hcnt
  obtain ⟨hx, hy, hz, hleq⟩ := Rings.copy_box hb hwl
  rw [hcta] at hleq
  obtain ⟨o, hobs, hnot⟩ := tensor_notified_of_modelCausality hvis
  obtain ⟨addr, hTI⟩ := (hX.tensor _ o hobs).1
  have hspec : o.spec = copySpec P L g b cnt := by
    obtain ⟨pc', he'⟩ := hTI
    rw [hget] at he'
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tensorIssue.injEq] at he'
    exact he'.2.2.symm
  have hgl : g < L.threads := V5.Frame.lt_of_get hX hget
  have hpb : pairBase L g = 2 * (cta / 2) := by simp only [pairBase, hcta]
  have hw := ha.copy_started (c := 2 * (cta / 2)) hgl hget
    (by simp only [copySpec, hpb]) hb
  obtain ⟨hbt, hhd, hrow, hcol, hrl⟩ := copy_readLoc hpre hb cnt hw hx hy hz
  rw [← hspec] at hrl
  obtain ⟨v, hwb⟩ := writeByte_of_notified hX hobs hnot hrl
  have hv := tensor_writeByte_of_initial hX hobs hTI hrl hwb
    (input_byte hpre hb hbt hhd hrow hcol hz)
    (hun _ rfl (input_outside hpre hb hbt hhd hrow hcol hz))
  have hwl' : TensorCopy.writeLoc o.spec x y z = some l := by rw [hspec]; exact hwl
  have hobsv := mma_read_of_tensor_write hX hrd hobs hTI hwl' hwb hvis hord
  rw [hv] at hobsv
  exact ⟨g, k, cnt, pc, al, x, y, z, rfl, hget, hcta, huse, hx, hy, hz, hleq, hwl, hbt, hhd, hrow,
    hcol, hobsv⟩

/-- A boundary of a ring region is even. -/
theorem region_end_even (hpre : Pre P L mem0) {b : FBar} (hb : b.isFull) :
    (L.sharedBase + b.regionOff + b.regionSize) % 2 = 0 ∧
      ∀ j, Rings.boxBase L b j % 2 = 0 := by
  have := hpre.sharedAlignment
  cases b with
  | qFull st =>
    refine ⟨?_, fun j => ?_⟩ <;>
      simp only [Rings.boxBase, FBar.regionOff, FBar.regionSize, FBar.copyBytes] <;> omega
  | kvFull s =>
    refine ⟨?_, fun j => ?_⟩ <;>
      simp only [Rings.boxBase, FBar.regionOff, FBar.regionSize, FBar.copyBytes] <;>
      (try split_ifs) <;> omega
  | _ => cases hb

/-- **Which input element an MMA's shared operand element is.** The two bytes `2 m` and
`2 m + 1` of a shared operand of an MMA, the first at a byte `l` of full barrier `b`'s region in
CTA `cta`, are the bytes of the FP16 value of the input element
`(copyBatch, copyHead, copyRow + y, copyCol + x)` of copy `cnt` of `cta`'s loader on the slot, a
copy of the read's use whose slot `(x, y)` is at `l`. -/
theorem smem_element (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : RingFacts L X) (htm : TmemFacts L X) (hinit : Rings.RingInit L X)
    (hcp : RingCopies P L X) (ha : AsyncFacts P L X) (hun : InputsUnwritten P X)
    (htc : TcFacts L X) (htt : TcMmaThreadFacts L X) {i : EvId} {d : Nat} {s : OperandSpec}
    {acc : Bool} {mask : List Nat} {ops : AsyncCopy.MmaOperands} (hi : X.MmaIssue i d s acc mask)
    (hops : X.async.mmaOperands i = some ops) (isB : Bool) {m : Nat} {l : Loc}
    (hbl : s.byteLoc (if isB then .b else .a) (2 * m) = some l) {b : FBar} (hb : b.isFull)
    {cta : Nat} (hl : InRegion L cta b l) :
    ∃ g k cnt pc al x y,
      cnt = ((X.tr g).take k).countP (issuesTo (b.loc L (2 * (cta / 2)))) ∧
      X.get (g, k) = some ⟨pc, .tensorIssue al (copySpec P L g b cnt)⟩ ∧ ctaOf L g = cta ∧
      cnt / b.copies = Rings.readUse L X (cta / 2) b i ∧ x < 64 ∧ y < b.copyBytes / 128 ∧
      TensorCopy.writeLoc (copySpec P L g b cnt) x y 0 = some l ∧
      copyBatch P L g b cnt < P.b ∧ copyHead P L g b cnt < P.h ∧
      copyRow P L g b cnt + y < inputRows P b ∧ copyCol L g b cnt + x < 128 ∧
      ∀ z, z < 2 → (if isB then ops.b else ops.a)[2 * m + z]? =
        some (some ((Value.float .f16 (inputValue P b (copyBatch P L g b cnt)
          (copyHead P L g b cnt) (copyRow P L g b cnt + y) (copyCol L g b cnt + x))).byteAt
            z)) := by
  obtain ⟨hkd, -, -, -, -, -⟩ := TcMmaSources.mma_desc' htt hi
  have hw2 : s.descriptor.kind.width = 2 := by rw [hkd]; rfl
  obtain ⟨-, -, -, -, hea, heb, -⟩ := htc.mma_shape hi
  have hbl1 : s.byteLoc (if isB then .b else .a) (2 * m + 1) = some (nextLoc l) := by
    rw [OperandSpec.byteLoc_pair s _ m hw2 hea heb, hbl]
    rfl
  have hev : l.addr % 2 = 0 := OperandSpec.byteLoc_even s _ m hw2 hea heb hbl
  obtain ⟨hend, hbe⟩ := region_end_even hpre hb
  have hl1 : InRegion L cta b (nextLoc l) := by
    obtain ⟨h1, h2, h3, h4⟩ := hl
    exact ⟨h1, h2, by simp only [nextLoc]; omega, by simp only [nextLoc]; omega⟩
  obtain ⟨o0, hrd0, hg0⟩ := hX.mma_read_exists hi hops hbl
  obtain ⟨o1, hrd1, hg1⟩ := hX.mma_read_exists hi hops hbl1
  obtain ⟨g, k, cnt, pc, al, x, y, z, hcnt, hget, hcta, huse, hx, hy, hz, hleq, hwl, hbt, hhd, hrow,
    hcol, hv0⟩ := ring_byte hpre hX ht htm hinit hcp ha hun hb hl hrd0
  obtain ⟨g', k', cnt', pc', al', x', y', z', -, -, hcta', huse', hx', hy', hz', hleq', -, -, -, -,
    -, hv1⟩ := ring_byte hpre hX ht htm hinit hcp ha hun hb hl1 hrd1
  have hpos := Rings.copies_pos hb
  have hj : cnt % b.copies < b.copies := Nat.mod_lt _ hpos
  have hj' : cnt' % b.copies < b.copies := Nat.mod_lt _ hpos
  -- the byte offsets of the two bytes in their boxes
  set j := cnt % b.copies with hjdef
  set j' := cnt' % b.copies with hj'def
  have ha0 : l.addr = Rings.boxBase L b j + TensorSwizzle.offset .b128 (Rings.boxBase L b j)
      (128 * y + 2 * x + z) := by rw [hleq]
  have ha1 : l.addr + 1 = Rings.boxBase L b j' + TensorSwizzle.offset .b128
      (Rings.boxBase L b j') (128 * y' + 2 * x' + z') := by
    have := congrArg Loc.addr hleq'
    simpa only [nextLoc] using this
  have hp0 := TensorSwizzle.offset_byte .b128 (Rings.boxBase L b j) (128 * y + 2 * x + z)
  have hp1 := TensorSwizzle.offset_byte .b128 (Rings.boxBase L b j') (128 * y' + 2 * x' + z')
  have hb0 := hbe j
  have hb1 := hbe j'
  obtain rfl : z = 0 := by omega
  obtain rfl : z' = 1 := by omega
  have hsucc := TensorSwizzle.offset_succ .b128 (Rings.boxBase L b j) (128 * y + 2 * x + 0)
    (by omega)
  have hsum : Rings.boxBase L b j' + TensorSwizzle.offset .b128 (Rings.boxBase L b j')
      (128 * y' + 2 * x' + 1) = Rings.boxBase L b j + TensorSwizzle.offset .b128
      (Rings.boxBase L b j) (128 * y + 2 * x + 1) := by
    rw [← ha1, ha0, show 128 * y + 2 * x + 1 = 128 * y + 2 * x + 0 + 1 by omega, hsucc]
    omega
  obtain ⟨hjj, hoff⟩ := Rings.box_eq hb hj' hj (Rings.box_offset_lt' hb _ hx' hy' (by omega))
    (Rings.box_offset_lt' hb _ hx hy (by omega)) hsum
  rw [hjj] at hoff
  obtain ⟨rfl, rfl, -⟩ := TensorCopy.box_offset_inj (base := Rings.boxBase L b j) hx' (by omega)
    hx (by omega) hoff
  -- the two copies load one box
  obtain ⟨e1, e2, e3, e4⟩ := copy_congr (P := P) (b := b) (cnt := cnt') (cnt' := cnt)
    (hcta'.trans hcta.symm) (huse'.trans huse.symm) hjj
  refine ⟨g, k, cnt, pc, al, x', y', hcnt, hget, hcta, huse, hx, hy, hwl, hbt, hhd, hrow, hcol,
    fun zz hzz => ?_⟩
  rcases (by omega : zz = 0 ∨ zz = 1) with rfl | rfl
  · rw [Nat.add_zero, hg0, hv0]
  · rw [hg1, hv1, e1, e2, e3, e4]

/-- **SmemElements**: every element a completed MMA reads from shared memory is an FP16 value. -/
theorem smemElements (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : RingFacts L X) (htm : TmemFacts L X) (hinit : Rings.RingInit L X)
    (hcp : RingCopies P L X) (ha : AsyncFacts P L X) (hun : InputsUnwritten P X)
    (htc : TcFacts L X) (htt : TcMmaThreadFacts L X) (hmr : MmaReadsRings L X) :
    TcMmaSources.SmemElements X := by
  intro i d s acc mask ops row k hi _ hops hk
  obtain ⟨hkd, hm, hn, -, hws, -⟩ := TcMmaSources.mma_desc' htt hi
  have elem : ∀ isB : Bool, row < (if isB then s.descriptor.n else s.descriptor.m) →
      (isB = false → s.aTmem = none) →
      ∃ x, Assumption.idealMmaElement (.f16 .f16 .f32)
        (if isB then .b else .a) (if isB then ops.b else ops.a) row k =
        .ok x := by
    intro isB hrow haT
    have hbytes : 2 * (row * 16 + k) <
        Operand.bytes (if isB then .b else .a) s.descriptor := by
      cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrow <;>
        simp [Operand.bytes, Operand.rows, Operand.extent, hkd, hm, hn, hws, Kind.k,
          Kind.width] <;> omega
    obtain ⟨l, hbl⟩ : ∃ l, s.byteLoc (if isB then .b else .a) (2 * (row * 16 + k)) = some l := by
      rcases (htc.mma_shape hi).2.2.2.2.2.2.2.2.2 _ _ hbytes with h | ⟨hop, c, hc⟩
      · exact h
      · cases isB
        · simp [aCell, haT rfl] at hc
        · simp at hop
    have hcov : AsyncCovers X i (.mmaRead isB (2 * (row * 16 + k))) l :=
      ⟨{ loc := l, size := 1 }, false, ⟨rfl, rfl, .inl ⟨d, s, acc, mask, hi, hbl⟩⟩,
        ⟨rfl, rfl, le_refl _, Nat.lt_succ_self _⟩⟩
    obtain ⟨cta, b, hb, hreg⟩ := hmr i isB _ l hcov (OperandSpec.byteLoc_shared hbl)
    obtain ⟨g, -, cnt, -, -, x, y, -, -, -, -, -, -, -, -, -, -, -, hz⟩ :=
      smem_element hpre hX ht htm hinit hcp ha hun htc htt hi hops isB hbl hb hreg
    refine ⟨inputValue P b (copyBatch P L g b cnt) (copyHead P L g b cnt)
      (copyRow P L g b cnt + y) (copyCol L g b cnt + x), idealMmaElement_of_bytes ?_⟩
    have h0 := hz 0 (by decide)
    rw [Nat.add_zero] at h0
    rw [take_two h0 (hz 1 (by decide))]
    simp [Value.toBytes, Value.bytes, FloatFmt.bytes, List.range_succ]
  refine ⟨fun hrow => ?_, fun haT hrow => ?_⟩
  · simpa using elem true (by simpa using hrow) (fun h => by cases h)
  · simpa using elem false (by simpa using hrow) (fun _ => haT)

end SmemElements

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # Which ring byte an MMA reads for each operand element

With the MMA warp's descriptors (`MmaSmemFacts`): the instruction descriptors decode to `qkDesc`
and `pvDesc` (M = 256, N = 128 over the CTA pair, `kind::f16`; B transposed for PV), and

* QK MMA `j` reads A row `128 r + y` (B row `64 r + y`), contraction `k`, byte `z` from CTA `r`
  of the pair at element `(16 (j % 4) + k, y)` of box `j / 4` of the Q stage (of the K block of
  the KV slot): the K-major 128-byte-swizzled descriptor advanced by `16 (j % 4)` columns selects
  the TMA box's byte (`TcShared.k128_tma_byte`; `qk_a_byteLoc`, `qk_b_byteLoc`);
* PV MMA `j` reads B column `64 r + y`, contraction `k` from CTA `r` at element `(y, 16 j + k)`
  of the V box of the KV slot: the MN-major layout of 64 columns is the box's packed 128-byte
  rows (`pv_b_byteLoc`).

So every shared byte an MMA reads is in a ring region (`mmaReadsRings`, the premise
`MmaReadsRings`; `smemElements_of_descs`), and, with `smem_element`, element `(row, k)` of B of
a QK MMA is the FP16 value of K at row `copyRow + row % 64`, column `copyCol + 16 (j % 4) + k`
of the copy of its use (`qk_b_element`), of A the Q value at row `copyRow + row % 128`
(`qk_a_element`), and of B of a PV MMA the V value at row `copyRow + 16 j + k`, column
`copyCol + row % 64` (`pv_b_element`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace SmemElements

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **An operand element at a box byte** is the FP16 value of the input element of the copy of
the read's use that loads box `jb` at element `(x0, y0)`. -/
theorem element_at (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : RingFacts L X) (htm : TmemFacts L X) (hinit : Rings.RingInit L X)
    (hcp : RingCopies P L X) (ha : AsyncFacts P L X) (hun : InputsUnwritten P X)
    (htc : TcFacts L X) (htt : TcMmaThreadFacts L X) {i : EvId} {d : Nat} {s : OperandSpec}
    {acc : Bool} {mask : List Nat} {ops : AsyncCopy.MmaOperands} (hi : X.MmaIssue i d s acc mask)
    (hops : X.async.mmaOperands i = some ops) (isB : Bool) {m : Nat} {b : FBar} (hb : b.isFull)
    {cta jb x0 y0 : Nat} (hj : jb < b.copies) (hx : x0 < 64) (hy : y0 < b.copyBytes / 128)
    (hbl : s.byteLoc (if isB then .b else .a) (2 * m) = some ⟨.shared, cta,
      Rings.boxBase L b jb + TensorSwizzle.offset .b128 (Rings.boxBase L b jb)
        (128 * y0 + 2 * x0 + 0)⟩) :
    ∃ g k cnt pc al,
      cnt = ((X.tr g).take k).countP (issuesTo (b.loc L (2 * (cta / 2)))) ∧
      X.get (g, k) = some ⟨pc, .tensorIssue al (copySpec P L g b cnt)⟩ ∧ ctaOf L g = cta ∧
      cnt / b.copies = Rings.readUse L X (cta / 2) b i ∧ cnt % b.copies = jb ∧
      ∀ z, z < 2 → (if isB then ops.b else ops.a)[2 * m + z]? =
        some (some ((Value.float .f16 (inputValue P b (copyBatch P L g b cnt)
          (copyHead P L g b cnt) (copyRow P L g b cnt + y0) (copyCol L g b cnt + x0))).byteAt
            z)) := by
  obtain ⟨g, k, cnt, pc, al, x, y, hcnt, hget, hcta, huse, hx', hy', hwl, -, -, -, -, hz⟩ :=
    smem_element hpre hX ht htm hinit hcp ha hun htc htt hi hops isB hbl hb
      (box_inRegion hb hj hx hy (by decide))
  obtain ⟨-, -, -, hl⟩ := Rings.copy_box hb hwl
  simp only [Loc.mk.injEq, true_and] at hl
  obtain ⟨-, hl⟩ := hl
  obtain ⟨hjj, hoo⟩ := Rings.box_eq hb hj (Nat.mod_lt _ (Rings.copies_pos hb))
    (Rings.box_offset_lt' hb _ hx hy (by decide)) (Rings.box_offset_lt' hb _ hx' hy' (by decide))
    hl
  rw [← hjj] at hoo
  obtain ⟨rfl, rfl, -⟩ := TensorCopy.box_offset_inj (base := Rings.boxBase L b jb) hx
    (by decide) hx' (by decide) hoo
  exact ⟨g, k, cnt, pc, al, hcnt, hget, hcta, huse, hjj.symm, hz⟩

/-! ### The operand elements of the QK and PV MMAs -/

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X) (ht : RingFacts L X)
    (htm : TmemFacts L X) (hinit : Rings.RingInit L X) (hcp : RingCopies P L X)
    (ha : AsyncFacts P L X) (hun : InputsUnwritten P X) (htc : TcFacts L X)
    (htt : TcMmaThreadFacts L X) (hsm : MmaSmemFacts L X) {i : EvId} {d : Nat} {s : OperandSpec}
    {acc : Bool} {mask : List Nat} {ops : AsyncCopy.MmaOperands} (hi : X.MmaIssue i d s acc mask)
    (hops : X.async.mmaOperands i = some ops)
include hpre hX ht htm hinit hcp ha hun htc htt hsm hi hops

end

/-- **MmaReadsRings**: every shared byte an MMA reads is in a Q or KV ring region. -/
theorem mmaReadsRings (hpre : Pre P L mem0) (hsc : ScoreFacts L X)
    (htt : TcMmaThreadFacts L X) (hsm : MmaSmemFacts L X) : MmaReadsRings L X := by
  rintro i isB idx l ⟨a, w, ⟨-, hsz, hfp⟩, hcov⟩ -
  have hl := Rings.covers_one hcov hsz
  subst hl
  rcases hfp with ⟨d, s, acc, mask, hi, hbl⟩ | ⟨a', src, cta, hci, -⟩
  · have hlt := OperandSpec.byteLoc_index_lt hbl
    have hidx : idx = 32 * (idx / 32) + 2 * (idx / 2 % 16) + idx % 2 := by omega
    have hz : idx % 2 < 2 := Nat.mod_lt _ (by decide)
    have hk : idx / 2 % 16 < 16 := Nat.mod_lt _ (by decide)
    cases haT : s.aTmem with
    | none =>
      have hD : s.descriptor = qkDesc := qkDesc_eq ((htt.mma_desc hi).2.1 haT)
      obtain ⟨st, sl, j, hs, hsa, hsb⟩ := hsm.qk hi haT
      have hj := j.isLt
      cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte] at hbl hlt
        simp [Operand.rows, hD, qkDesc, Operand.extent, Kind.k, Kind.width] at hlt
        rw [qStepStart_eq] at hsa
        rw [hidx, show idx / 32 = 128 * (idx / 32 / 128) + idx / 32 % 128 by omega,
          qk_a_byteLoc hD haT hsa (boxBase_mod hpre (b := .qFull st) rfl _) (by omega)
            (by omega) hk hz] at hbl
        rw [← Option.some.inj hbl]
        exact ⟨_, _, rfl, box_inRegion rfl (by simp only [FBar.copies]; omega) (by omega)
          (by simp only [FBar.copyBytes]; omega) hz⟩
      · simp only [↓reduceIte] at hbl hlt
        simp [Operand.rows, hD, qkDesc, Operand.extent, Kind.k, Kind.width] at hlt
        rw [kStepStart_eq hs] at hsb
        rw [hidx, show idx / 32 = 64 * (idx / 32 / 64) + idx / 32 % 64 by omega,
          qk_b_byteLoc hD hsb (boxBase_mod hpre (b := .kvFull sl) rfl _) (by omega)
            (by omega) hk hz] at hbl
        rw [← Option.some.inj hbl]
        exact ⟨_, _, rfl, box_inRegion rfl (by simp only [FBar.copies, hs, ↓reduceIte]; omega)
          (by omega) (by simp only [FBar.copyBytes, hs, ↓reduceIte]; omega) hz⟩
    | some ad =>
      have haT' : s.aTmem.isSome = true := by simp [haT]
      cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte] at hbl
        rw [byteLoc_a_tmem haT'] at hbl
        cases hbl
      · have hD : s.descriptor = pvDesc := pvDesc_eq ((htt.mma_desc hi).2.2 haT')
        obtain ⟨sl, j, hs, hsb⟩ := hsm.pv hi haT'
        have hj := j.isLt
        have hs' : ¬ sl.val % 2 = 0 := by omega
        simp only [↓reduceIte] at hbl hlt
        simp [Operand.rows, hD, pvDesc, Operand.extent, Kind.k, Kind.width] at hlt
        rw [vStepStart_eq] at hsb
        rw [hidx, show idx / 32 = 64 * (idx / 32 / 64) + idx / 32 % 64 by omega,
          pv_b_byteLoc hD hsb (boxBase_mod hpre (b := .kvFull sl) rfl _) (by omega)
            (by omega) hk hz] at hbl
        rw [← Option.some.inj hbl]
        exact ⟨_, _, rfl, box_inRegion (jb := 0) rfl
          (by simp only [FBar.copies, hs', ↓reduceIte]; omega) (by omega)
          (by simp only [FBar.copyBytes, hs', ↓reduceIte]; omega) hz⟩
  · exact (hsc.no_cp _ _ hci).elim

/-- **SmemElements** from the MMA warp's descriptors (`MmaSmemFacts`) in place of the premise
`MmaReadsRings`. -/
theorem smemElements_of_descs (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : RingFacts L X) (htm : TmemFacts L X) (hinit : Rings.RingInit L X)
    (hcp : RingCopies P L X) (ha : AsyncFacts P L X) (hun : InputsUnwritten P X)
    (hsc : ScoreFacts L X) (htc : TcFacts L X) (htt : TcMmaThreadFacts L X)
    (hsm : MmaSmemFacts L X) : TcMmaSources.SmemElements X :=
  smemElements hpre hX ht htm hinit hcp ha hun htc htt (mmaReadsRings hpre hsc htt hsm)

end SmemElements

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The partner arrivals of the statistics barriers

`SoftArrives`, the premise of the statistics credit gate, holds (`softArrives`): a passed
`bar.sync` on statistics barrier `statsId st k` is a correction thread's (`Stats.stats_of_bar`),
and every lane of softmax warp `k + 4 st` of its CTA has its event on the barrier of the same
ordinal (`NamedBar.Sources.member_arrival_any`). A lane that exited made it before its exit: the
`bar.sync` is of an item that passed the loop test, with fewer earlier events on the barrier
than `kvBlocks + 1` per item up to it (`OlderFacts.corr_stats_sync`), and at its exit the lane
made that many (`OlderFacts.soft_stats_exit`); the items of two threads of one CTA are the
same. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Stats

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {K : Kernel}
  {A : List Assumption}

/-- **The partner arrivals**: a passed `bar.sync` of a statistics barrier has, for every lane of
the barrier's softmax warp, its event on the barrier of the same ordinal. -/
theorem softArrives (hpre : Pre P L mem0) (hX : Consistent L K A mem0 X) (ht : StatsFacts L X)
    (ho : OlderFacts P L X) : SoftArrives L X := by
  intro y j pc st k h hst hk hb hpassed hh hcta hw
  have hy : y < L.threads := V5.Frame.lt_of_get hX hb
  obtain ⟨-, st', k', -, hk', hid, hwy⟩ :=
    stats_of_bar ht hy hb (by unfold statsId; omega)
  obtain ⟨rfl, rfl⟩ := statsId_inj hk hk' hid
  have hwy' : warpOf L y = 8 + k := by
    rcases hwy with ⟨-, h⟩ | ⟨h, -⟩
    · cases h
    · exact h
  have hcta' : h / L.block = (y, j).1 / L.block := hcta
  have hmem : (h % L.block) / 32 ∈ pair st k := by
    simp only [pair, Finset.mem_insert, Finset.mem_singleton]
    exact .inl hw
  obtain ⟨i, pc', m, hi, hc⟩ := NamedBar.Sources.member_arrival_any hX (sources ht hk)
    (shape hpre hst hk) hb hpassed hcta' hmem (fun ⟨jx, pcx, hx⟩ => by
      obtain ⟨u, hu, hlt⟩ := ho.corr_stats_sync hy (by omega) (by omega) hb
        (by unfold statsId; omega)
      have hwork : workOf L h u = workOf L y u := by
        simp only [workOf, clusterOf, hcta]
      have hge := ho.soft_stats_exit hh (by omega) hx (hwork ▸ hu)
      rw [hw, show k + 4 * st + 3 = statsId st k by unfold statsId; omega] at hge
      obtain ⟨y', pcy, cnt, my, -, hy', hyo⟩ :=
        exists_bar (X := X) (g := h) (x := jx) (c := barOrd X y j (statsId st k))
          (id := statsId st k) (by omega)
      obtain ⟨hcnt, -⟩ := stats_of_bar ht hh hy' (by unfold statsId; omega)
      rw [hcnt] at hy'
      exact ⟨y', pcy, my, hy', hyo⟩)
  exact ⟨i, pc', some 64, m, hi, hc⟩

end Stats

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The staged values are an online softmax

A correction thread `g` writes the staging byte of slot `(x, y, k)` of half `hh` of stage `st` in
the final pass of item `j` (`CorrValues.final`): byte `k` of the half-precision product of the
value `o` its final load of column `d = 64 hh + x` returned and `1 / l'`, for the row sum `l` its
statistics load read. With `n = kvBlocks P`, visit `τ` of item `j` is tile `u = n j + τ` of the
row's softmax thread `h` (`SoftPartner`, unique, `Stats.soft_unique`), whose loads returned the
scores of the visit (`ScoreLoads`); `h` computed on them a reference exponent `c u` and a row sum
`l u` (`SoftValues`), and the PV MMAs left `R u d` at the row's accumulator (`PvChain`). The run
of item `j` (`run`) is `c (n j + τ)`, `l (n j + τ)` and `R (n j + τ) d`:

* the first visit and the row sums are the softmax's (`SoftValues.sumFirst`, `sumStep`);
* a loop visit `τ + 1` adds its probabilities times `V` to the correction's rescale store of the
  credit when there is one, which holds `R (u - 1) d · α` for the factor `α` of the trip
  (`CorrValues.rescale`, `StatsReads`, `SoftValues.alphaStore`), and to `R (u - 1) d` otherwise;
  then the factor is not below one (`CorrValues.trip`), and the reference does not decrease
  (`SoftValues.refStep`), so it is one (`Numeric.two_rpow_sub_eq_one`).

The final load returned `R (n j + n - 1) d` and the statistics load the row sum `l (n j + n - 1)`
(`SoftValues.sumStore`), which is positive (`Numeric.softmax_sum_pos`), so the byte is that of
the half-precision ratio of the run's final accumulator and row sum (`outputValues`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Values

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- Visit `τ` of item `J` is tile `n J + τ`. -/
theorem div_mod_eq {n J τ : Nat} (hn : 0 < n) (hτ : τ < n) :
    (n * J + τ) / n = J ∧ (n * J + τ) % n = τ := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hτ, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hτ]

/-- The tiles of item `j` depend on a thread only through its CTA. -/
theorem tile_eq {g h : Nat} (hc : ctaOf L h = ctaOf L g) (j st : Nat) :
    tileBatch L h j = tileBatch L g j ∧ tileHead L h j = tileHead L g j ∧
      tileRow L h j st = tileRow L g j st := by
  simp [tileRow, tileBlock, tileHead, tileBatch, workOf, clusterOf, rankOf, hc]

/-- The partner's scores of visit `τ` of item `J`. -/
theorem tileScore_eq {g st h u J τ : Nat} (hp : SoftPartner L g st h)
    (h1 : u / kvBlocks P = J) (h2 : u % kvBlocks P = τ) (k : Nat) :
    tileScore P L h u k = score P (tileBatch L g J) (tileHead L g J) (tileRow L g J st + rowOf L g)
      (visitKey P τ k) := by
  obtain ⟨-, -, hst, hc, hr⟩ := hp
  obtain ⟨t1, t2, t3⟩ := tile_eq (L := L) hc J st
  simp only [tileScore, h1, h2, hst, hr, t1, t2, t3]

/-- The PV sum of visit `τ` of item `J`. -/
theorem pvSum_eq {g u J τ d : Nat} (pv : Nat → Nat → ℝ) (h1 : u / kvBlocks P = J)
    (h2 : u % kvBlocks P = τ) :
    pvSum P L g pv u d = ∑ k ∈ Finset.range 128,
      pv u k * P.v (tileBatch L g J) (tileHead L g J) (visitKey P τ k) d := by
  simp only [pvSum, h1, h2]

/-- The credit arrivals grow along the trace. -/
theorem pArr_mono {g st i n : Nat} (h : i ≤ n) : pArr L X g st i ≤ pArr L X g st n := by
  unfold pArr arrivals
  exact countP_take_mono _ _ h

/-- **The staged values.** Every staging byte a correction thread writes in the final pass of an
item is byte `k` of the half-precision ratio of the final accumulator and row sum of an online
softmax of its row (`SoftmaxRun`), given that the Tensor Memory loads return single-precision
floats and the correction threads' statistics reads read finite words (`LoadFloats`,
`StatsFloats`). -/
theorem outputValues (hpre : Pre P L mem0) (hv : ValueFacts P L X) (hsc : ScoreLoads P L X)
    (hrd : StatsReads L X) (hpv : PvChain P L X)
    (hlf : ∀ {g k pc a : Nat} {vals : List Value}, g < L.threads →
      X.get (g, k) = some ⟨pc, .tc (.ld a vals .s32x32b)⟩ → F32s vals)
    (hsf : ∀ {g k pc : Nat} {a : Acc} {bs : List (Option Byte)}, g < L.threads →
      8 ≤ warpOf L g → warpOf L g < 12 → X.get (g, k) = some ⟨pc, .rd a bs⟩ →
        ∃ x, F32Read bs x) : OutputValues P L X := by
  constructor
  intro g n st hh x y k dst bs hg h8 h12 hw hst hhh hx hy hk hcov
  have hn : 0 < kvBlocks P := by
    have := hpre.skPos
    unfold kvBlocks
    omega
  have hcv := hv.corr hg h8 h12
  obtain ⟨rfl, i, a, p, r, vals, bl, hin, hld, hq, hp, hcol, hsr, hval⟩ :=
    hcv.final hw hst hhh hx hy hk hcov
  generalize arrivals (stagedBar L (ctaOf L g) st) ((X.tr g).take n) = J at hq hsr hval ⊢
  -- the row's softmax thread and its values
  obtain ⟨h, il, pcl, al, wsl, hpart, hgetl, hssl, hordl, hbl⟩ := hrd hg h8 h12 hst hsr
  obtain ⟨c, l, hs⟩ := hv.soft hpart.1 hpart.2.1 (hsc hpart.1 hpart.2.1)
  obtain ⟨R, hR0, hRs, hRn, hRl⟩ :=
    hpv (pv := fun u k => (2 : ℝ) ^ (P.scale * tileScore P L h u k - c u)) hg h8 h12 hst hpart
      hs.pStore
  have huniq : ∀ {h' : Nat}, SoftPartner L g st h' → h' = h := fun hp' =>
    Stats.soft_unique hpre (hp'.2.2.2.1.trans hpart.2.2.2.1.symm) hp'.2.1 hpart.2.1
      (hp'.2.2.1.trans hpart.2.2.1.symm) (hp'.2.2.2.2.trans hpart.2.2.2.2.symm)
  -- the factor of loop trip `τ` of item `J`
  have halpha : ∀ τ r' (bs' : List (Option Byte)), τ + 1 < kvBlocks P →
      StatRead L X g st ((kvBlocks P + 1) * J + 1 + τ) r' bs' →
      F32Read bs' ((2 : ℝ) ^ (c (kvBlocks P * J + τ) - c (kvBlocks P * J + τ + 1))) := by
    intro τ r' bs' hτ hr'
    obtain ⟨h', i', pc', a', ws', hp', hget', hss', hord', hbs'⟩ := hrd hg h8 h12 hst hr'
    obtain rfl := huniq hp'
    obtain ⟨v, -, hrb, hval⟩ := hs.alphaStore hget' hss' hτ hord'
    exact ⟨v, hbs' ▸ hrb, hval⟩
  -- the visits of item `J`
  have hvis : ∀ τ < kvBlocks P, (kvBlocks P * J + τ) / kvBlocks P = J ∧
      (kvBlocks P * J + τ) % kvBlocks P = τ := fun τ hτ => div_mod_eq hn hτ
  have hsum : ∀ τ < kvBlocks P, ∀ e : ℝ → ℝ,
      ∑ kk ∈ Finset.range 128, e (P.scale * tileScore P L h (kvBlocks P * J + τ) kk) =
        ∑ kk ∈ Finset.range 128, e (P.scale * score P (tileBatch L g J) (tileHead L g J)
          (tileRow L g J st + rowOf L g) (visitKey P τ kk)) := by
    intro τ hτ e
    refine Finset.sum_congr rfl fun kk _ => ?_
    rw [tileScore_eq hpart (hvis τ hτ).1 (hvis τ hτ).2]
  have hpvs : ∀ τ < kvBlocks P, ∀ d,
      pvSum P L g (fun u k => (2 : ℝ) ^ (P.scale * tileScore P L h u k - c u))
          (kvBlocks P * J + τ) d =
        ∑ kk ∈ Finset.range 128, (2 : ℝ) ^ (P.scale * score P (tileBatch L g J) (tileHead L g J)
          (tileRow L g J st + rowOf L g) (visitKey P τ kk) - c (kvBlocks P * J + τ)) *
          P.v (tileBatch L g J) (tileHead L g J) (visitKey P τ kk) d := by
    intro τ hτ d
    rw [pvSum_eq _ (hvis τ hτ).1 (hvis τ hτ).2]
    refine Finset.sum_congr rfl fun kk _ => ?_
    rw [tileScore_eq hpart (hvis τ hτ).1 (hvis τ hτ).2]
  have hpn : kvBlocks P * J + (kvBlocks P - 1) + 1 ≤ pArr L X g st n := by
    have h1 := pArr_mono (L := L) (X := X) (g := g) (st := st) hin.le
    rw [hq, Nat.mul_succ] at h1
    omega
  have hrun : SoftmaxRun P (tileBatch L g J) (tileHead L g J) (tileRow L g J st + rowOf L g)
      (fun τ => c (kvBlocks P * J + τ)) (fun τ => l (kvBlocks P * J + τ))
      (fun τ d => R (kvBlocks P * J + τ) d) := by
    refine ⟨fun d hd => ?_, fun τ hτ d hd => ?_, ?_, fun τ hτ => ?_⟩
    · show R (kvBlocks P * J + 0) d = _
      rw [hR0 _ d (hvis 0 hn).2 hd, hpvs 0 hn d]
    · have hu0 : (kvBlocks P * J + τ + 1) % kvBlocks P ≠ 0 := by
        have := (hvis (τ + 1) hτ).2
        rw [← Nat.add_assoc] at this
        omega
      have hu1 : kvBlocks P * J + τ + 1 - 1 = kvBlocks P * J + τ := rfl
      have hpvs1 : pvSum P L g (fun u k => (2 : ℝ) ^ (P.scale * tileScore P L h u k - c u))
          (kvBlocks P * J + τ + 1) d = ∑ kk ∈ Finset.range 128, (2 : ℝ) ^ (P.scale *
            score P (tileBatch L g J) (tileHead L g J) (tileRow L g J st + rowOf L g)
              (visitKey P (τ + 1) kk) - c (kvBlocks P * J + τ + 1)) *
            P.v (tileBatch L g J) (tileHead L g J) (visitKey P (τ + 1) kk) d :=
        hpvs (τ + 1) hτ d
      show R (kvBlocks P * J + τ + 1) d = R (kvBlocks P * J + τ) d *
          2 ^ (c (kvBlocks P * J + τ) - c (kvBlocks P * J + τ + 1)) + ∑ kk ∈ Finset.range 128,
            (2 : ℝ) ^ (P.scale * score P (tileBatch L g J) (tileHead L g J)
              (tileRow L g J st + rowOf L g) (visitKey P (τ + 1) kk) -
                c (kvBlocks P * J + τ + 1)) *
            P.v (tileBatch L g J) (tileHead L g J) (visitKey P (τ + 1) kk) d
      rw [← hpvs1]
      by_cases hex : ∃ yv, CorrStored L X g st (kvBlocks P * J + τ + 1) d yv
      · obtain ⟨yv, hyv⟩ := hex
        rw [hRs _ d yv hu0 hd hyv]
        obtain ⟨i1, a1, p1, vals1, hst1, hq1, hp1, hcol1, hv1⟩ := hyv
        have hO1 : InO st (tcDataCell32 L g a1 p1) := by
          unfold InO
          rw [hcol1]
          omega
        obtain ⟨i', a', p', r', vals', bs', -, hld', hq', hp', hcell', -, hsr', himp⟩ :=
          hcv.rescale hst1 hst hq1 hp1 hO1
        have hload := hRl hld' hq' hp' (by rw [hcell']; exact hO1)
        rw [hcell', hcol1, Nat.add_sub_cancel_left, hu1] at hload
        rw [hu1, (hvis τ (by omega)).1, (hvis τ (by omega)).2] at hsr'
        have hv2 := himp (hlf hg hld'.choose_spec) _ _ hload (halpha τ r' bs' hτ hsr')
        rw [hv1] at hv2
        have hy : yv = R (kvBlocks P * J + τ) d *
            2 ^ (c (kvBlocks P * J + τ) - c (kvBlocks P * J + τ + 1)) := by
          simpa using hv2
        rw [hy]
      · rw [hRn _ d hu0 hd hex, hu1]
        obtain ⟨r2, bs2, -, hsr2, himp2⟩ := hcv.trip (j := J) (t := τ) (e := n) hst hτ (by omega)
        have hnlt : ¬ (2 : ℝ) ^ (c (kvBlocks P * J + τ) - c (kvBlocks P * J + τ + 1)) < 1 :=
          fun hlt => hex (himp2 _ (halpha τ r2 bs2 hτ hsr2) hlt
            (fun _ _ _ _ _ h => hlf hg h) (fun _ _ _ _ _ h => hsf hg h8 h12 h) d hd)
        have hle := hs.refStep _ hu0
        rw [hu1] at hle
        rw [Numeric.two_rpow_sub_eq_one hle hnlt, mul_one]
    · show l (kvBlocks P * J + 0) = _
      rw [hs.sumFirst _ (hvis 0 hn).2]
      exact hsum 0 hn fun e => (2 : ℝ) ^ (e - c (kvBlocks P * J + 0))
    · have hu0 : (kvBlocks P * J + τ + 1) % kvBlocks P ≠ 0 := by
        have := (hvis (τ + 1) hτ).2
        rw [← Nat.add_assoc] at this
        omega
      show l (kvBlocks P * J + τ + 1) = l (kvBlocks P * J + τ) *
          2 ^ (c (kvBlocks P * J + τ) - c (kvBlocks P * J + τ + 1)) + _
      rw [hs.sumStep _ hu0]
      congr 1
      exact hsum (τ + 1) hτ fun e => (2 : ℝ) ^ (e - c (kvBlocks P * J + τ + 1))
  -- the final load and the row sum
  have hO : InO st (tcDataCell32 L g a p) := by
    unfold InO
    rw [hcol]
    omega
  have hfin := hRl hld hq hp hO
  rw [hcol, Nat.add_sub_cancel_left] at hfin
  have hlast : kvBlocks P * (J + 1) - 1 = kvBlocks P * J + (kvBlocks P - 1) := by
    rw [Nat.mul_succ]
    omega
  rw [hlast] at hfin
  have hlw := hs.sumStore hgetl hssl hordl
  have hl1 : kvBlocks P * J + kvBlocks P - 1 = kvBlocks P * J + (kvBlocks P - 1) := by omega
  rw [hl1] at hlw
  have hw' := hval (hlf hg hld.choose_spec) _ _ hfin (by
    obtain ⟨v, -, hrb, hval⟩ := hlw
    exact ⟨v, hbl ▸ hrb, hval⟩)
  have hpos : 0 < l (kvBlocks P * J + (kvBlocks P - 1)) :=
    Numeric.softmax_sum_pos (n := kvBlocks P) (b := 128)
      (x := fun τ kk => P.scale * score P (tileBatch L g J) (tileHead L g J)
        (tileRow L g J st + rowOf L g) (visitKey P τ kk))
      (c := fun τ => c (kvBlocks P * J + τ)) (l := fun τ => l (kvBlocks P * J + τ))
      (by norm_num) hrun.sum0 hrun.sumStep (kvBlocks P - 1) (by omega)
  refine ⟨_, _, _, hrun, ?_⟩
  rw [hw', Numeric.mul_recip_guard hpos]

end Values

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The shared operand elements of the MMAs are the tile's inputs

`SmemElements.element_at` gives each shared operand element of a completed MMA as the FP16 value
of the input element that the ring copy of the MMA's read use (`Rings.readUse`: its thread's
earlier commits to the slot's empty barrier) loaded at the descriptor's box and slot. With the
MMA thread's facts of the uses it reads (`MmaUseFacts`) the premise `SmemInputs` follows:

* the descriptor step is the K step: QK MMA `qkStep` (PV MMA `pvStep`) reads that K step of its
  Q stage and KV slot, box `j / 4` at head-dimension columns `16 (j % 4)` on (key rows `16 j` on
  for V);
* the read use is the tile's: before QK MMA of score tile `u` the thread committed `u / n` times
  to the Q stage's empty barrier, and `c` times to the KV slot's, with `6 c + sl = 2 u` (for PV
  of tile `u`, `2 u + 1`), so the copy's item is `u / n` and its KV block the visit's,
  `n - 1 - u % n` (`kv_use`);
* the copy's coordinates are the tile's: the copying thread's CTA is the half `r` of the MMA's
  pair that the operand row names (`pair_half`), so it walks the MMA thread's items, and its
  rank `r` places the rows `128 r` (Q) or `64 r` (K) and the V columns `64 r`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof TcMma SmemElements PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace ValuesInputs

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- An operand element whose two bytes are those of an FP16 value is that value. -/
theorem element_of_bytes {op : TcMma.Operand} {bs : List (Option Byte)} {row k : Nat} {x : ℝ}
    (hz : ∀ z, z < 2 →
      bs[2 * (row * 16 + k) + z]? = some (some ((Value.float .f16 x).byteAt z))) :
    Assumption.idealMmaElement (.f16 .f16 .f32) op bs row k = .ok x := by
  have ha : Assumption.idealMmaElement (.f16 .f16 .f32) .a bs row k = .ok x := by
    refine idealMmaElement_of_bytes ?_
    have h0 := hz 0 (by decide)
    rw [Nat.add_zero] at h0
    rw [take_two h0 (hz 1 (by decide))]
    simp [Value.toBytes, Value.bytes, FloatFmt.bytes, List.range_succ]
  -- an FP16 kind reads both operands alike
  cases op <;> exact ha

/-- **The half `r` of an MMA's pair**: a thread of CTA `lowCta` (`r = 0`) or `highCta` has the
MMA issuer's CTA as its pair's even CTA, rank `r` and the issuer's cluster; the issuer has
rank 0. -/
theorem pair_half (hpre : Pre P L mem0) (hsc : ScoreFacts L X) (htc : TcFacts L X)
    (htt : TcMmaThreadFacts L X) {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool}
    {mask : List Nat} (hi : X.MmaIssue i d s acc mask) {r g : Nat} (hr : r < 2)
    (hg : ctaOf L g = if r = 0 then s.lowCta else s.highCta) :
    2 * (ctaOf L g / 2) = ctaOf L i.1 ∧ ctaOf L g % 2 = r ∧ clusterOf L g = clusterOf L i.1 ∧
      rankOf L i.1 = 0 := by
  obtain ⟨hl, hh, he⟩ := ValuesOps.mma_ctas hpre hsc htc htt hi
  have hcl := hpre.cluster
  have hgc : ctaOf L g = ctaOf L i.1 + r := by
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> simp [hl, hh] at hg <;> omega
  unfold clusterOf rankOf
  have h1d := hpre.oneDimLaunch.1
  rw [Launch.oneDim_clusterOfCta h1d, Launch.oneDim_clusterOfCta h1d, Launch.oneDim_rankOfCta h1d,
    hcl, hgc]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- The read use of an MMA of the pair whose even CTA is `2 c`: its thread's commits to the
partner empty barrier of its CTA. -/
theorem readUse_eq {c : Nat} {b : FBar} {i : EvId} (h : 2 * c = ctaOf L i.1) :
    Rings.readUse L X c b i = ringCommits L X i.1 b.partner i.2 := by
  unfold Rings.readUse ringCommits
  rw [h]

/-- A copy of use `u` by a thread of cluster `clusterOf g'` loads for item `useItem u` of
`g'`. -/
theorem copyCoords_eq {g g' : Nat} {b : FBar} {cnt u : Nat} (hc : clusterOf L g = clusterOf L g')
    (hu : cnt / b.copies = u) :
    copyCoords P L g b cnt = coordsOf L (workOf L g' (useItem P b u)) := by
  simp only [copyCoords, hu, Schedule.work_of_cluster hc]

/-- **KV ring use `2 u` or `2 u + 1`** is of item `u / n` and of its visit `u % n`. -/
theorem kv_use {n t w : Nat} (hn : 0 < n) (h : w = 2 * t ∨ w = 2 * t + 1) :
    w / (2 * n) = t / n ∧ w % (2 * n) / 2 = t % n := by
  have hd := Nat.mod_add_div t n
  have hm := Nat.mod_lt t hn
  have hsum : w - 2 * t + 2 * (t % n) + 2 * n * (t / n) = w := by
    rw [Nat.mul_assoc]
    generalize n * (t / n) = p at hd ⊢
    generalize t % n = a at hd hm ⊢
    omega
  have hlt : w - 2 * t + 2 * (t % n) < 2 * n := by
    generalize t % n = a at hd hm ⊢
    omega
  obtain ⟨h1, h2⟩ := (Nat.div_mod_unique (a := w) (b := 2 * n) (d := t / n)
    (c := w - 2 * t + 2 * (t % n)) (by omega)).mpr ⟨hsum, hlt⟩
  refine ⟨h1, ?_⟩
  rw [h2]
  generalize t % n = a at hd hm ⊢
  omega

theorem kvBlocks_pos (hpre : Pre P L mem0) : 0 < kvBlocks P := by
  have := hpre.skPos
  unfold kvBlocks
  omega

section Inputs

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X) (ht : RingFacts L X)
  (htm : TmemFacts L X) (hinit : Rings.RingInit L X) (hcp : RingCopies P L X)
  (ha : AsyncFacts P L X) (hun : InputsUnwritten P X) (hsc : ScoreFacts L X) (htc : TcFacts L X)
  (htt : TcMmaThreadFacts L X) (hms : MmaStepFacts P L X) (hu : MmaUseFacts P L X)
include hpre hX ht htm hinit hcp ha hun hsc htc htt hms hu

/-- **Element `(row, kk)` of A of a QK MMA** of stage `st` is `Q` of its tile's row `row` at
head-dimension index `16 qkStep + kk`. -/
theorem qk_a {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat}
    {ops : AsyncCopy.MmaOperands} {cell : Cell} {st row kk : Nat} (hst : st < 2)
    (hi : X.MmaIssue i d s acc mask) (hops : X.async.mmaOperands i = some ops)
    (hc : X.MmaCell i cell) (hS : InS st cell) (hrow : row < 256) (hkk : kk < 16) :
    Assumption.idealMmaElement (.f16 .f16 .f32) .a ops.a row kk = .ok
      (P.q (tileBatch L i.1 (sCommits L X i.1 st i.2 / kvBlocks P))
        (tileHead L i.1 (sCommits L X i.1 st i.2 / kvBlocks P))
        (tileRow L i.1 (sCommits L X i.1 st i.2 / kvBlocks P) st + row)
        (16 * qkStep L X i.1 st i.2 + kk)) := by
  have haT := htc.qk_smem hst hi hc hS
  obtain ⟨-, -, hsa, -, hq, -⟩ := hu.qk hst hi hc hS
  have hj := (hms.qk_step hst hi hc hS).1
  have hD : s.descriptor = qkDesc := qkDesc_eq ((htt.mma_desc hi).2.1 haT)
  rw [qStepStart_eq] at hsa
  have hbl := qk_a_byteLoc hD haT hsa (boxBase_mod hpre (b := .qFull ⟨st, hst⟩) rfl _)
    (r := row / 128) (y := row % 128) (k := kk) (z := 0) (by omega) (by omega) hkk (by decide)
  rw [show 32 * (128 * (row / 128) + row % 128) + 2 * kk + 0 = 2 * (row * 16 + kk) by omega]
    at hbl
  obtain ⟨g, -, cnt, -, -, -, -, hcta, huse, hjb, hz⟩ :=
    element_at hpre hX ht htm hinit hcp ha hun htc htt hi hops false (b := .qFull ⟨st, hst⟩) rfl
      (jb := qkStep L X i.1 st i.2 / 4) (x0 := 16 * (qkStep L X i.1 st i.2 % 4) + kk)
      (y0 := row % 128) (by simp only [FBar.copies]; omega) (by omega)
      (by simp only [FBar.copyBytes]; omega) hbl
  obtain ⟨h2c, hr, hcl, hrk⟩ := pair_half hpre hsc htc htt hi (r := row / 128) (by omega) hcta
  rw [← hcta, readUse_eq h2c, show (FBar.qFull ⟨st, hst⟩).partner = .qEmpty ⟨st, hst⟩ from rfl,
    hq] at huse
  have hcc := copyCoords_eq (P := P) hcl huse
  simp only [FBar.copies] at huse hjb
  refine element_of_bytes fun z hz2 => ?_
  have h := hz z hz2
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [h]
  simp only [inputValue, copyBatch, copyHead, copyRow, copyCol, hcc, useItem, FBar.copies, hjb,
    hr, tileBatch, tileHead, tileRow, tileBlock, hrk]
  congr 5 <;> omega

/-- **Element `(col, kk)` of B of a QK MMA** of stage `st` is `K` of its visit's key `col` at
head-dimension index `16 qkStep + kk`. -/
theorem qk_b {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat}
    {ops : AsyncCopy.MmaOperands} {cell : Cell} {st col kk : Nat} (hst : st < 2)
    (hi : X.MmaIssue i d s acc mask) (hops : X.async.mmaOperands i = some ops)
    (hc : X.MmaCell i cell) (hS : InS st cell) (hcol : col < 128) (hkk : kk < 16) :
    Assumption.idealMmaElement (.f16 .f16 .f32) .b ops.b col kk = .ok
      (P.k (tileBatch L i.1 (sCommits L X i.1 st i.2 / kvBlocks P))
        (tileHead L i.1 (sCommits L X i.1 st i.2 / kvBlocks P))
        (visitKey P (sCommits L X i.1 st i.2 % kvBlocks P) col)
        (16 * qkStep L X i.1 st i.2 + kk)) := by
  have haT := htc.qk_smem hst hi hc hS
  obtain ⟨sl, hsl, -, hsb, -, hkv⟩ := hu.qk hst hi hc hS
  have hj := (hms.qk_step hst hi hc hS).1
  have hD : s.descriptor = qkDesc := qkDesc_eq ((htt.mma_desc hi).2.1 haT)
  rw [kStepStart_eq hsl] at hsb
  have hbl := qk_b_byteLoc hD hsb (boxBase_mod hpre (b := .kvFull sl) rfl _)
    (r := col / 64) (y := col % 64) (k := kk) (z := 0) (by omega) (by omega) hkk (by decide)
  rw [show 32 * (64 * (col / 64) + col % 64) + 2 * kk + 0 = 2 * (col * 16 + kk) by omega] at hbl
  have hcp2 : (FBar.kvFull sl).copies = 2 := by simp [FBar.copies, hsl]
  obtain ⟨g, -, cnt, -, -, -, -, hcta, huse, hjb, hz⟩ :=
    element_at hpre hX ht htm hinit hcp ha hun htc htt hi hops true (b := .kvFull sl) rfl
      (jb := qkStep L X i.1 st i.2 / 4) (x0 := 16 * (qkStep L X i.1 st i.2 % 4) + kk)
      (y0 := col % 64) (by rw [hcp2]; omega) (by omega)
      (by simp only [FBar.copyBytes, hsl, ↓reduceIte]; omega) hbl
  obtain ⟨h2c, hr, hcl, -⟩ := pair_half hpre hsc htc htt hi (r := col / 64) (by omega) hcta
  rw [← hcta, readUse_eq h2c, show (FBar.kvFull sl).partner = .kvEmpty sl from rfl] at huse
  have hcc := copyCoords_eq (P := P) hcl huse
  obtain ⟨hit, hvis⟩ := kv_use (kvBlocks_pos hpre) (.inl hkv)
  rw [hcp2] at huse hjb
  refine element_of_bytes fun z hz2 => ?_
  have h := hz z hz2
  simp only [↓reduceIte] at h
  rw [h]
  simp only [inputValue, copyBatch, copyHead, copyRow, copyCol, hcc, useItem, useBlock, hsl,
    ↓reduceIte, hcp2, huse, hjb, hr, hit, hvis, tileBatch, tileHead, visitKey]
  congr 5 <;> omega

/-- **Element `(col, kk)` of B of a PV MMA** of stage `st` is `V` of its visit's key
`16 pvStep + kk` at head-dimension index `col`. -/
theorem pv_b {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat}
    {ops : AsyncCopy.MmaOperands} {cell : Cell} {st col kk : Nat} (hst : st < 2)
    (hi : X.MmaIssue i d s acc mask) (hops : X.async.mmaOperands i = some ops)
    (hc : X.MmaCell i cell) (hO : InO st cell) (hcol : col < 128) (hkk : kk < 16) :
    Assumption.idealMmaElement (.f16 .f16 .f32) .b ops.b col kk = .ok
      (P.v (tileBatch L i.1 ((pPolls L X i.1 st i.2 - 1) / kvBlocks P))
        (tileHead L i.1 ((pPolls L X i.1 st i.2 - 1) / kvBlocks P))
        (visitKey P ((pPolls L X i.1 st i.2 - 1) % kvBlocks P)
          (16 * pvStep L X i.1 st i.2 + kk)) col) := by
  have haT : s.aTmem.isSome = true := (hsc.pv_polls hi hc hO).2.2.1
  obtain ⟨sl, hsl, hsb, hkv⟩ := hu.pv hst hi hc hO
  have hj := (hms.pv_step hst hi hc hO).1
  have hD : s.descriptor = pvDesc := pvDesc_eq ((htt.mma_desc hi).2.2 haT)
  rw [vStepStart_eq] at hsb
  have hbl := pv_b_byteLoc hD hsb (boxBase_mod hpre (b := .kvFull sl) rfl _)
    (r := col / 64) (y := col % 64) (k := kk) (z := 0) (by omega) (by omega) hkk (by decide)
  rw [show 32 * (64 * (col / 64) + col % 64) + 2 * kk + 0 = 2 * (col * 16 + kk) by omega] at hbl
  have hs' : ¬ sl.val % 2 = 0 := by omega
  have hcp1 : (FBar.kvFull sl).copies = 1 := by simp [FBar.copies, hs']
  obtain ⟨g, -, cnt, -, -, -, -, hcta, huse, -, hz⟩ :=
    element_at hpre hX ht htm hinit hcp ha hun htc htt hi hops true (b := .kvFull sl) rfl
      (jb := 0) (x0 := col % 64) (y0 := 16 * pvStep L X i.1 st i.2 + kk) (by rw [hcp1]; omega)
      (by omega) (by simp only [FBar.copyBytes, hs', ↓reduceIte]; omega) hbl
  obtain ⟨h2c, hr, hcl, -⟩ := pair_half hpre hsc htc htt hi (r := col / 64) (by omega) hcta
  rw [← hcta, readUse_eq h2c, show (FBar.kvFull sl).partner = .kvEmpty sl from rfl] at huse
  have hcc := copyCoords_eq (P := P) hcl huse
  obtain ⟨hit, hvis⟩ := kv_use (kvBlocks_pos hpre) (.inr hkv)
  refine element_of_bytes fun z hz2 => ?_
  have h := hz z hz2
  simp only [↓reduceIte] at h
  rw [h]
  simp only [inputValue, copyBatch, copyHead, copyRow, copyCol, hcc, useItem, useBlock, hs',
    ↓reduceIte, huse, hr, hit, hvis, tileBatch, tileHead, visitKey]
  congr 5
  omega

/-- **SmemInputs**: the shared operand elements of every completed MMA are the FP16 inputs of
its tile and K step. -/
theorem smemInputs : ValuesOps.SmemInputs P L X where
  qkA hst hi _ hops hc hS hrow hkk :=
    qk_a hpre hX ht htm hinit hcp ha hun hsc htc htt hms hu hst hi hops hc hS hrow hkk
  qkB hst hi _ hops hc hS hcol hkk :=
    qk_b hpre hX ht htm hinit hcp ha hun hsc htc htt hms hu hst hi hops hc hS hcol hkk
  pvB hst hi _ hops hc hO hcol hkk :=
    pv_b hpre hX ht htm hinit hcp ha hun hsc htc htt hms hu hst hi hops hc hO hcol hkk

end Inputs

end ValuesInputs

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The accumulator chain

`pvChain` proves `PvChain`. Fix a correction thread `g` of stage `st`, its row's softmax thread
`h` (`SoftPartner`) and the probabilities `pv` `h` stores (`SoftPStores`). With `n = kvBlocks P`,
the accumulator `accR u d` of tile `u` at column `d` is the sum `pvSum u d` of the tile's products
plus a base (`accBase`): zero for the first tile of an item, the correction's rescale store of
credit `u` at the cell when there is one (unique: `OAccFacts.corr_st_one`), `accR (u - 1) d`
otherwise.

By induction along the MMA thread (`pv_value`), a completed PV MMA of tile `u` (`pPolls = u + 1`)
and step `j` (`MmaStepFacts.pv_step`) leaves at a cell of `g`'s row and column `d` the base plus
the products of keys `t < 16 (j + 1)`. Its A elements are the probabilities `pv u (16 j + kk)`
(`pv_a_value`: the A cell of element `kk` is column `128 st + 64 + 8 j + kk / 2` of the row,
`MmaStepFacts.pv_a`, written by the softmax store of the tile, `TcMmaSources.pvAStores`, whose
word holds keys `16 j + 2 (kk / 2)` and `+ 1`, Core `AReadOk`), its B elements the V elements of
the keys (`SmemInputs.pvB`). Its accumulator source is the previous step of its block
(`TcMmaSources.pv_accSource_tile`), or for step 0 of a loop tile the rescale store of credit `u`
(`OAcc.o_accSource_store`) or else the last MMA of tile `u - 1`, its step 7
(`OAcc.o_accSource_skip`, `MmaStepFacts.pv_next`).

A correction load of credit `q` reads the last PV MMA of tile `q - 1` writing the cell
(`OAcc.o_readSource`), step 7 (`CorrCoverLast`), so it returns `accR (q - 1) d`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof TcMma ValuesOps PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace ValuesPv

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The product of key `k` of tile `u` at column `d`, for correction thread `g`. -/
@[expose] def pvTerm (P : Params) (L : Launch) (g : Nat) (pv : Nat → Nat → ℝ) (u k d : Nat) : ℝ :=
  pv u k * P.v (tileBatch L g (u / kvBlocks P)) (tileHead L g (u / kvBlocks P))
    (visitKey P (u % kvBlocks P) k) d

open Classical in
/-- The accumulator of tile `u` at column `d` of correction thread `g`'s row of stage `st`. -/
@[expose] def accR (P : Params) (L : Launch) (X : Execution) (g st : Nat) (pv : Nat → Nat → ℝ) :
    Nat → Nat → ℝ
  | 0, d => pvSum P L g pv 0 d
  | u + 1, d =>
    (if (u + 1) % kvBlocks P = 0 then 0
      else if hy : ∃ y, CorrStored L X g st (u + 1) d y then hy.choose
      else accR P L X g st pv u d) + pvSum P L g pv (u + 1) d

/-- The base the PV MMAs of tile `u` accumulate onto. -/
@[expose] def accBase (P : Params) (L : Launch) (X : Execution) (g st : Nat) (pv : Nat → Nat → ℝ)
    (u d : Nat) : ℝ :=
  accR P L X g st pv u d - pvSum P L g pv u d

theorem pvSum_eq (g : Nat) (pv : Nat → Nat → ℝ) (u d : Nat) :
    pvSum P L g pv u d = ∑ t ∈ Finset.range (16 * (7 + 1)), pvTerm P L g pv u t d := rfl

theorem accBase_first {g st : Nat} {pv : Nat → Nat → ℝ} {u d : Nat} (hu : u % kvBlocks P = 0) :
    accBase P L X g st pv u d = 0 := by
  unfold accBase
  cases u with
  | zero => simp [accR]
  | succ u => simp [accR, hu]

theorem accBase_store {g st : Nat} {pv : Nat → Nat → ℝ} {u d : Nat} {y : ℝ}
    (hu : u % kvBlocks P ≠ 0) (hy : CorrStored L X g st u d y)
    (huniq : ∀ y', CorrStored L X g st u d y' → y' = y) :
    accBase P L X g st pv u d = y := by
  unfold accBase
  cases u with
  | zero => simp at hu
  | succ u =>
    have he : ∃ y, CorrStored L X g st (u + 1) d y := ⟨y, hy⟩
    simp only [accR, hu, ↓reduceIte, he, ↓reduceDIte, add_sub_cancel_right]
    exact huniq _ he.choose_spec

theorem accBase_skip {g st : Nat} {pv : Nat → Nat → ℝ} {u d : Nat}
    (hu : u % kvBlocks P ≠ 0) (hy : ¬ ∃ y, CorrStored L X g st u d y) :
    accBase P L X g st pv u d = accR P L X g st pv (u - 1) d := by
  unfold accBase
  cases u with
  | zero => simp at hu
  | succ u => simp only [accR, hu, ↓reduceIte, hy, ↓reduceDIte, add_sub_cancel_right,
      Nat.add_sub_cancel]

/-- A correction thread's rescale store of a credit at a column holds one value. -/
theorem corrStored_unique (ho : OAccFacts L X) {g st u d : Nat} {y y' : ℝ} (hg : g < L.threads)
    (h8 : 8 ≤ warpOf L g) (h12 : warpOf L g < 12) (hd : d < 128)
    (hy : CorrStored L X g st u d y) (hy' : CorrStored L X g st u d y') : y' = y := by
  obtain ⟨i, a, p, vals, hs, hq, hp, hc, hv⟩ := hy
  obtain ⟨i', a', p', vals', hs', hq', hp', hc', hv'⟩ := hy'
  have hcell : tcDataCell32 L g a' p' = tcDataCell32 L g a p := by
    simp only [tcDataCell32, Cell.mk.injEq, true_and]
    simp only [tcDataCell32] at hc hc'
    omega
  have hO : InO st (tcDataCell32 L g a' p') := by
    unfold InO
    rw [hc']
    omega
  have hii := ho.corr_st_one hg h8 h12 hs' hs hp' hp hcell hO (hq'.trans hq.symm)
  subst hii
  obtain ⟨pc, he⟩ := hs
  obtain ⟨pc', he'⟩ := hs'
  have hk := Option.some.inj (he.symm.trans he')
  simp only [Event.mk.injEq, Kind.tc.injEq, TcKind.st.injEq] at hk
  obtain ⟨-, rfl, rfl, -⟩ := hk
  have hpp : p' = p := by
    simp only [tcDataCell32] at hc hc'
    omega
  subst hpp
  rw [hv] at hv'
  simpa using hv'.symm

/-- A thread's register lane is its row. -/
theorem lane_row (hpre : Pre P L mem0) (g : Nat) : laneBase L g + laneOf L g = rowOf L g := by
  have hb := hpre.block
  unfold laneBase laneOf rowOf
  rw [hb]
  omega

/-- **The A elements of a PV MMA** at a row of correction thread `g`: the probabilities of the
row's softmax thread for the keys of the MMA's step. -/
theorem pv_a_value (H : Ctx P L mem0 X) {g st h : Nat} {pv : Nat → Nat → ℝ}
    (hpart : SoftPartner L g st h) (hpv : SoftPStores L X h pv) {i : EvId} {d : Nat}
    {s : OperandSpec} {acc : Bool} {mask : List Nat} {ops : AsyncCopy.MmaOperands}
    {row col : Nat} {cell : Cell} (hst : st < 2) (hi : X.MmaIssue i d s acc mask)
    (hops : X.async.mmaOperands i = some ops) (hpos : writeCell s d mask row col = some cell)
    (hO : InO st cell) (hcta : cell.cta = ctaOf L g)
    (hlane : cell.lane = laneBase L g + laneOf L g) {kk : Nat} (hkk : kk < 16) :
    Assumption.idealMmaElement (.f16 .f16 .f32) .a ops.a row kk =
      .ok (pv (pPolls L X i.1 st i.2 - 1) (16 * pvStep L X i.1 st i.2 + kk)) := by
  have B := H.base
  have hpre := B.pre
  have hc : X.MmaCell i cell := ⟨_, _, _, _, _, _, hi, hpos⟩
  obtain ⟨hrow, -, hceq, -⟩ := mma_geom B.thread B.tc hi hpos
  obtain ⟨address, haT, hadd⟩ := H.steps.pv_a hst hi hc hO
  have haT' : s.aTmem.isSome = true := by simp [haT]
  obtain ⟨hkd, hm, -, hg, hws, -⟩ := TcMmaSources.pv_desc B.thread hi haT'
  -- the A cell of the element's first byte
  have hbytes : 2 * (row * 16 + kk) < Operand.bytes .a s.descriptor := by
    simp only [Operand.bytes, Operand.rows, Operand.extent, hkd, hm, hws, Kind.k, Kind.width]
    simp
    omega
  obtain ⟨⟨c, pos⟩, hac⟩ : ∃ c, aCell s (2 * (row * 16 + kk)) = some c := by
    rcases (B.tc.mma_shape hi).2.2.2.2.2.2.2.2.2 .a _ hbytes with ⟨loc, hl⟩ | ⟨-, hc⟩
    · rw [byteLoc_a_tmem haT'] at hl
      cases hl
    · exact hc
  obtain ⟨hcc, hpos2⟩ := aCell_pair_elem hm hg haT hkk hac
  obtain ⟨hac1, -, -⟩ := aCell_pair hac
  -- the softmax store of the A cell
  obtain ⟨h', k', a', j', vals', value, hh', hw', hs', hj', hceq', hu, hval, hwr, hl⟩ :=
    TcMmaSources.pvAStores hpre B.cons B.score B.tc B.thread B.p2 B.pReady B.p2Handoff B.live
      asms hi hac
  have hj8 := (H.steps.pv_step hst hi hc hO).1
  have hP' := (B.score.soft_st hh' hw' hs').1 j' hj'
  rw [← hceq', hcc] at hP'
  have hw4 : warpOf L h' / 4 = st := by
    unfold InP at hP'
    dsimp only at hP'
    omega
  have hcellO : cell = ⟨rowCta s row, row % 128, d % 2 ^ 16 + col⟩ := hceq
  have hpart' : SoftPartner L g st h' := by
    have hc2 : c = tcDataCell32 L h' a' j' := hceq'
    rw [hcc] at hc2
    simp only [tcDataCell32, Cell.mk.injEq] at hc2
    rw [hcellO] at hcta hlane
    dsimp only at hcta hlane
    refine ⟨hh', hw', hw4, ?_, ?_⟩
    · show h' / L.block = g / L.block
      rw [← hc2.1, hcta]
      rfl
    · rw [← lane_row hpre, ← lane_row hpre, ← hc2.2.1, hlane]
  have hhh : h' = h := Stats.soft_unique hpre (hpart'.2.2.2.1.trans hpart.2.2.2.1.symm)
    hpart'.2.1 hpart.2.1 (hpart'.2.2.1.trans hpart.2.2.1.symm)
    (hpart'.2.2.2.2.trans hpart.2.2.2.2.symm)
  subst hhh
  -- the stored word
  have hp1 := (B.score.pv_polls hi hc hO).1
  rw [hw4] at hu
  have hst' := hpv hs' (u := pPolls L X i.1 st i.2 - 1) (by rw [hw4, hu]; omega) hj'
  rw [hval] at hst'
  have hvv := Option.some.inj hst'
  subst hvv
  have hkey : pKey L h' a' j' = 16 * pvStep L X i.1 st i.2 + 2 * (kk / 2) := by
    unfold pKey
    rw [← hceq', hcc, hw4]
    dsimp only
    rw [hadd]
    omega
  rw [hkey] at hwr
  rw [hceq'] at hwr hl hac hac1
  -- the two bytes of the element
  have hsrc := fun {index pos : Nat} (ha : aCell s index = some (tcDataCell32 L h' a' j', pos)) =>
    Score.p_aReadSource hpre B.score B.oacc B.pReady B.p2Gate B.sFull hi hc hO ha hh'
      hw' hs' hj' (by rw [hw4]; exact hu) hl
  have hb0 := B.cons.tcRead.2 _ _ _ _ _ _ _ ⟨_, _, _, _, hi, hac⟩ (hsrc hac) hwr hops
    (by simp [Value.bytes, FloatFmt.bytes]; omega)
  have hb1 := B.cons.tcRead.2 _ _ _ _ _ _ _ ⟨_, _, _, _, hi, hac1⟩ (hsrc hac1) hwr hops
    (by simp [Value.bytes, FloatFmt.bytes]; omega)
  have hl2 := take_two hb0 hb1
  rcases Nat.even_or_odd kk with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hp0 : pos = 0 := by omega
    subst hp0
    have hk2 : 16 * pvStep L X i.1 st i.2 + 2 * (kk / 2) = 16 * pvStep L X i.1 st i.2 + kk := by
      omega
    rw [← hk2]
    exact idealMmaElement_of_bytes (by
      rw [hl2]
      simp [Value.toBytes, Value.byteAt, Value.bytes, FloatFmt.bytes, List.range_succ])
  · have hp0 : pos = 2 := by omega
    subst hp0
    have hk2 : 16 * pvStep L X i.1 st i.2 + 2 * (kk / 2) + 1 =
        16 * pvStep L X i.1 st i.2 + kk := by omega
    rw [← hk2]
    exact idealMmaElement_of_bytes (by
      rw [hl2]
      simp [Value.toBytes, Value.byteAt, Value.bytes, FloatFmt.bytes, List.range_succ])

/-- One K step more adds its sixteen products. -/
theorem pvTerm_step (g : Nat) (pv : Nat → Nat → ℝ) (u j d : Nat) (b : ℝ) :
    ∑ kk ∈ Finset.range 16, pv u (16 * j + kk) *
      P.v (tileBatch L g (u / kvBlocks P)) (tileHead L g (u / kvBlocks P))
        (visitKey P (u % kvBlocks P) (16 * j + kk)) d +
      (b + ∑ t ∈ Finset.range (16 * j), pvTerm P L g pv u t d) =
    b + ∑ t ∈ Finset.range (16 * (j + 1)), pvTerm P L g pv u t d := by
  rw [Nat.mul_succ, Finset.sum_range_add]
  unfold pvTerm
  ring

/-- **The value of a completed PV MMA** at a cell of correction thread `g`'s row: the base of its
tile plus the products of its K steps so far. -/
theorem pv_value (H : Ctx P L mem0 X) {g st h : Nat} {pv : Nat → Nat → ℝ} (hg : g < L.threads)
    (h8 : 8 ≤ warpOf L g) (h12 : warpOf L g < 12) (hst : st < 2) (hpart : SoftPartner L g st h)
    (hpv : SoftPStores L X h pv) :
    ∀ k g' d s acc mask row col cell, X.MmaIssue (g', k) d s acc mask →
      writeCell s d mask row col = some cell → X.async.mmaDone (g', k) = true → InO st cell →
      cell.cta = ctaOf L g → cell.lane = laneBase L g + laneOf L g →
      Result L asms X (g', k) cell (.float .f32
        (accBase P L X g st pv (pPolls L X g' st k - 1) col +
          ∑ t ∈ Finset.range (16 * (pvStep L X g' st k + 1)),
            pvTerm P L g pv (pPolls L X g' st k - 1) t col)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro g' d s acc mask row col cell hi hpos hd hO hcta hlane
  have B := H.base
  have hpre := B.pre
  have hc : X.MmaCell (g', k) cell := ⟨_, _, _, _, _, _, hi, hpos⟩
  obtain ⟨-, hcol, hceq, -⟩ := mma_geom B.thread B.tc hi hpos
  have h0 := (col0_pv B.score B.thread B.tc hi hpos hO).1
  obtain ⟨ops, hops⟩ := TcMmaSources.operands_of_done B.cons hd
  have hlead : leadCta (ctaOf L g) = ctaOf L g' := by
    rw [← hcta]
    exact (Score.mma_o B.score hi hc hO cell hc).2
  have ha := fun kk (hkk : kk < 16) => pv_a_value H hpart hpv hst hi hops hpos hO hcta hlane hkk
  have hb : ∀ kk, kk < 16 → Assumption.idealMmaElement (.f16 .f16 .f32) .b ops.b col kk = .ok
      (P.v (tileBatch L g ((pPolls L X g' st k - 1) / kvBlocks P))
        (tileHead L g ((pPolls L X g' st k - 1) / kvBlocks P))
        (visitKey P ((pPolls L X g' st k - 1) % kvBlocks P) (16 * pvStep L X g' st k + kk))
          col) := by
    intro kk hkk
    rw [H.inputs.pvB hst hi hd hops hc hO hcol hkk]
    obtain ⟨t1, t2, -⟩ := pair_tile hpre hlead ((pPolls L X g' st k - 1) / kvBlocks P) st
    rw [t1, t2]
  obtain ⟨hj8, hfirst⟩ := H.steps.pv_step hst hi hc hO
  -- the earlier MMAs of the region write the cell
  have hreg : ∀ k', PvAt X g' st k' → ∃ d' s' a' m', X.MmaIssue (g', k') d' s' a' m' ∧
      writeCell s' d' m' row col = some cell := by
    rintro k' ⟨⟨d', s', a', m', hi'⟩, c', hc', hO'⟩
    refine ⟨d', s', a', m', hi', ?_⟩
    rw [region_cell B.score B.tc B.thread hst hi' hi hc' hc rfl (.inr ⟨hO', hO⟩) row col]
    exact hpos
  cases acc
  · -- the first tile of an item overwrites
    obtain ⟨hj0, hu0⟩ := hfirst.mp rfl
    refine .overwrite hi hpos hops ?_
    rw [eval_mma B hi hops hpos ha hb (idealMmaAccumulator_none none), accBase_first hu0, hj0]
    have := pvTerm_step (P := P) (L := L) g pv (pPolls L X g' st k - 1) 0 col 0
    simp only [Nat.mul_zero, Finset.range_zero, Finset.sum_empty, add_zero,
      zero_add] at this ⊢
    rw [this]
  · classical
    have hne : ¬ (pvStep L X g' st k = 0 ∧ (pPolls L X g' st k - 1) % kvBlocks P = 0) :=
      fun h => by cases hfirst.mpr h
    obtain ⟨k0, hk0, hc0, hcnt0⟩ := B.thread.pv_acc hi hc hO
    let Q : Nat → Prop := fun k' => k' < k ∧ X.MmaCell (g', k') cell
    have hQ : Q (Nat.findGreatest Q k) := Nat.findGreatest_spec (m := k0) hk0.le ⟨hk0, hc0⟩
    have hmax : ∀ k', Q k' → k' ≤ Nat.findGreatest Q k := fun k' hk =>
      Nat.le_findGreatest hk.1.le hk
    set K := Nat.findGreatest Q k
    obtain ⟨hK, hcK⟩ := hQ
    have hm1 := TcMmaSources.pPolls_mono (L := L) (X := X) (g := g') (st := st)
      (hmax k0 ⟨hk0, hc0⟩)
    have hm2 := TcMmaSources.pPolls_mono (L := L) (X := X) (g := g') (st := st) hK.le
    simp only at hcnt0
    obtain ⟨dK, sK, aK, mK, rK, cK, hiK, hposK⟩ := id hcK
    have hposK' : writeCell sK dK mK row col = some cell := by
      rw [region_cell B.score B.tc B.thread hst hiK hi hcK hc rfl (.inr ⟨hO, hO⟩) row col]
      exact hpos
    have hdK := TcMmaSources.src_done B.cons B.score B.tc B.thread hi hc hK hcK hd
    have hPK : PvAt X g' st K := ⟨⟨_, _, _, _, hiK⟩, cell, hcK, hO⟩
    have hPk : PvAt X g' st k := ⟨⟨_, _, _, _, hi⟩, cell, hc, hO⟩
    have hIH := ih K hK g' dK sK aK mK row col cell hiK hposK' hdK hO hcta hlane
    by_cases htile : pPolls L X g' st K = pPolls L X g' st k
    · -- the previous step of the block
      have hsrc := TcMmaSources.pv_accSource_tile B.score B.oacc B.pReady B.oReady B.live hst hi
        hc hO hK hcK htile hmax
      have hstep : pvStep L X g' st k = pvStep L X g' st K + 1 := by
        unfold pvStep
        refine count_succ (A := PvAt X g' st) (f := pPolls L X g' st) hK hPK htile
          fun k' h1 h2 hq => ?_
        obtain ⟨d', s', a', m', hi', hp'⟩ := hreg k' hq
        have := hmax k' ⟨h2, ⟨_, _, _, _, _, _, hi', hp'⟩⟩
        omega
      rw [htile] at hIH
      refine .accumulate hi hpos hops hIH hsrc ?_
      rw [eval_mma B hi hops hpos ha hb (idealMmaAccumulator_f32 _), hstep]
      rw [hstep] at ha
      rw [pvTerm_step]
    · -- step 0 of a loop tile
      have hprev : pPolls L X g' st K + 1 = pPolls L X g' st k := by omega
      have hj0 : pvStep L X g' st k = 0 := by
        unfold pvStep
        refine count_zero fun k' hk' hq heq => ?_
        obtain ⟨d', s', a', m', hi', hp'⟩ := hreg k' hq
        have := hmax k' ⟨hk', ⟨_, _, _, _, _, _, hi', hp'⟩⟩
        have := TcMmaSources.pPolls_mono (L := L) (X := X) (g := g') (st := st) this
        omega
      have hun : (pPolls L X g' st k - 1) % kvBlocks P ≠ 0 := fun h => hne ⟨hj0, h⟩
      have hp1 := (B.score.pv_polls hiK hcK hO).1
      have hu : pPolls L X g' st k - 1 = pPolls L X g' st K := by omega
      have hfirstX : ∀ x, IsMma X x → X.MmaCell x cell →
          pPolls L X g' st K + 1 ≤ pPolls L X x.1 st x.2 → x = (g', k) ∨ (g', k).2 < x.2 := by
        intro x hx hcx hle
        have hx1 : x.1 = g' := Floats.mma_thread B.score hx ⟨_, _, _, _, hi⟩ hcx hc
        obtain ⟨xg, xk⟩ := x
        simp only at hx1 hle ⊢
        subst hx1
        rcases Nat.lt_trichotomy xk k with h1 | rfl | h1
        · have := hmax xk ⟨h1, hcx⟩
          have := TcMmaSources.pPolls_mono (L := L) (X := X) (g := xg) (st := st) this
          omega
        · exact .inl rfl
        · exact .inr h1
      have hlive := TcMmaSources.sourceLive (src := (0, 0)) B.live ⟨_, _, _, _, hi⟩ (.inl hc)
      by_cases hex : ∃ g2 k2 a2 j2, ∃ vals2 : List Value, X.TSt (g2, k2) a2 vals2 .s32x32b ∧
          j2 < vals2.length ∧ tcDataCell32 L g2 a2 j2 = cell ∧
          pArr L X g2 st k2 = pPolls L X g' st K
      · -- the rescale store of credit `u`
        obtain ⟨g2, k2, a2, j2, vals2, hs2, hj2, hc2, hpa⟩ := hex
        obtain ⟨hg2, hw2⟩ := B.score.tc_role (.inr hs2)
        have h82 : 8 ≤ warpOf L g2 := by
          by_contra hlt
          have hP' := (B.score.soft_st hg2 (by omega) hs2).1 j2 hj2
          rw [hc2] at hP'
          unfold InP at hP'
          unfold InO at hO
          omega
        have hgg : g2 = g := by
          refine cell_thread hpre (a := a2) (a' := 0) (j := j2) (j' := cell.column)
            (by omega) ?_
          rw [hc2, hceq]
          rw [hceq] at hcta hlane
          simp only [tcDataCell32, Cell.mk.injEq] at hcta hlane ⊢
          exact ⟨hcta, hlane, by simp⟩
        subst hgg
        subst hc2
        obtain ⟨y, hy⟩ :=
          TcMmaSources.corrStore_f32 B hg h8 h12 hs2 vals2[j2] (List.getElem_mem hj2)
        have hcolc : (tcDataCell32 L g2 a2 j2).column = 256 + 128 * st + col := by
          rw [hceq, h0]
        have hCS : CorrStored L X g2 st (pPolls L X g' st k - 1) col y :=
          ⟨k2, a2, j2, vals2, hs2, by rw [hpa, hu], hj2, hcolc,
            by rw [List.getElem?_eq_getElem hj2, hy]⟩
        have hsrc := OAcc.o_accSource_store hpre B.score B.oacc B.pReady B.oReady hg h8 h12 hs2
          hj2 hO ⟨_, _, _, _, hi⟩ hc (by show pPolls L X g' st k = _; rw [hpa]; omega)
          (fun x hx hcx hle => hfirstX x hx hcx (by rw [← hpa]; exact hle))
          (TcMmaSources.sourceLive B.live ⟨_, _, _, _, hi⟩ (.inl hc))
        refine .accumulateStored hi hpos hops (old := .float .f32 y)
          ⟨a2, vals2, _, j2, hs2, by rw [List.getElem?_eq_getElem hj2, hy],
            (tcDataCell_s32x32b _ _ _ _).symm⟩ hsrc ?_
        rw [eval_mma B hi hops hpos ha hb (idealMmaAccumulator_f32 _),
          accBase_store hun hCS (fun y' h' => corrStored_unique B.oacc hg h8 h12 hcol hCS h'),
          hj0]
        have := pvTerm_step (P := P) (L := L) g2 pv (pPolls L X g' st k - 1) 0 col y
        simp only [Nat.mul_zero, Nat.zero_add, Finset.range_zero, Finset.sum_empty,
          add_zero] at this ⊢
        rw [this]
      · -- no rescale: the last MMA of the tile before, its step 7
        have hskip : ∀ g2 k2 a2 j2 : Nat, ∀ vals2 : List Value, X.TSt (g2, k2) a2 vals2 .s32x32b →
            j2 < vals2.length → tcDataCell32 L g2 a2 j2 = cell →
            pArr L X g2 st k2 ≠ pPolls L X (g', K).1 st (g', K).2 :=
          fun g2 k2 a2 j2 vals2 hs2 hj2 hc2 hpa => hex ⟨g2, k2, a2, j2, vals2, hs2, hj2, hc2, hpa⟩
        have hlast : ∀ x, IsMma X x → X.MmaCell x cell →
            pPolls L X x.1 st x.2 ≤ pPolls L X (g', K).1 st (g', K).2 →
            x = (g', K) ∨ x.2 < (g', K).2 := by
          intro x hx hcx hle
          have hx1 : x.1 = g' := Floats.mma_thread B.score hx ⟨_, _, _, _, hi⟩ hcx hc
          obtain ⟨xg, xk⟩ := x
          simp only at hx1 hle ⊢
          subst hx1
          rcases Nat.lt_trichotomy xk K with h1 | rfl | h1
          · exact .inr h1
          · exact .inl rfl
          · exfalso
            by_cases hxk : xk < k
            · exact absurd (hmax xk ⟨hxk, hcx⟩) (by omega)
            · have := TcMmaSources.pPolls_mono (L := L) (X := X) (g := xg) (st := st)
                (show k ≤ xk by omega)
              omega
        have hsrc := OAcc.o_accSource_skip B.score B.oacc B.pReady B.oReady hO hst
          ⟨_, _, _, _, hiK⟩ hcK ⟨_, _, _, _, hi⟩ hc (by simp only; omega) hlast
          (fun x hx hcx hle => hfirstX x hx hcx hle) hskip
          (TcMmaSources.sourceLive B.live ⟨_, _, _, _, hi⟩ (.inl hc))
        have hK7 : pvStep L X g' st K = 7 := by
          have hK8 := (H.steps.pv_step hst hiK hcK hO).1
          by_contra hne7
          obtain ⟨k'', h1, h2, hq, -⟩ := H.steps.pv_next hst hPK (by simp only at hK8; omega)
            hPk hK (by omega)
          obtain ⟨d', s', a', m', hi', hp'⟩ := hreg k'' hq
          have := hmax k'' ⟨h2, ⟨_, _, _, _, _, _, hi', hp'⟩⟩
          omega
        have hnoCS : ¬ ∃ y, CorrStored L X g st (pPolls L X g' st k - 1) col y := by
          rintro ⟨y, i2, a2, p2, vals2, hs2, hpa, hp2, hcol2, -⟩
          refine hex ⟨g, i2, a2, p2, vals2, hs2, hp2, ?_, by rw [hpa, hu]⟩
          rw [hceq]
          rw [hceq] at hcta hlane
          simp only [tcDataCell32, Cell.mk.injEq] at hcta hlane hcol2 ⊢
          exact ⟨hcta.symm, hlane.symm, by rw [hcol2, h0]⟩
        rw [hK7, ← hu] at hIH
        refine .accumulate hi hpos hops hIH hsrc ?_
        rw [eval_mma B hi hops hpos ha hb (idealMmaAccumulator_f32 _), accBase_skip hun hnoCS,
          hj0]
        have hR : accR P L X g st pv (pPolls L X g' st k - 1 - 1) col =
            accBase P L X g st pv (pPolls L X g' st k - 1 - 1) col +
              ∑ t ∈ Finset.range (16 * (7 + 1)),
                pvTerm P L g pv (pPolls L X g' st k - 1 - 1) t col := by
          rw [← pvSum_eq]
          unfold accBase
          ring
        rw [← hR]
        have := pvTerm_step (P := P) (L := L) g pv (pPolls L X g' st k - 1) 0 col
          (accR P L X g st pv (pPolls L X g' st k - 1 - 1) col)
        simp only [Nat.mul_zero, Nat.zero_add, Finset.range_zero, Finset.sum_empty,
          add_zero] at this ⊢
        rw [this]

/-- **The accumulator** (`PvChain`). -/
theorem pvChain (H : Ctx P L mem0 X) : PvChain P L X := by
  intro g st h pv hg h8 h12 hst hpart hpv
  have B := H.base
  have hpre := B.pre
  refine ⟨accR P L X g st pv, fun u d hu hd => ?_, fun u d y hu hd hy => ?_,
    fun u d hu hd hy => ?_, fun {i a p q vals} hld hq hp hO => ?_⟩
  · have := accBase_first (L := L) (X := X) (g := g) (st := st) (pv := pv) (d := d) hu
    unfold accBase at this
    linarith
  · have := accBase_store (pv := pv) hu hy
      (fun y' h' => corrStored_unique B.oacc hg h8 h12 hd hy h')
    unfold accBase at this
    linarith
  · have := accBase_skip (pv := pv) hu hy
    unfold accBase at this
    linarith
  · -- a correction load of credit `q` reads step 7 of tile `q - 1`
    obtain ⟨x0, hx0, hxc0, hn0, h7⟩ := H.corrCover hg h8 h12 hld hp hO
    obtain ⟨src, hsrc, hsc, hF, hlast⟩ := Floats.last_mma B.score
      (fun x => pPolls L X x.1 st x.2) (fun g k k' hk => TcMmaSources.pPolls_mono hk) hx0 hxc0
    have hthr : x0.1 = src.1 := Floats.mma_thread B.score hx0 hsrc hxc0 hsc
    obtain ⟨g0, k0⟩ := x0
    obtain ⟨g1, k1⟩ := src
    simp only at hthr
    subst hthr
    dsimp only at hn0 h7 hxc0 hsc
    have hF' : pPolls L X g0 st k1 = pPolls L X g0 st k0 := hF
    obtain ⟨d, s, acc, mask, row, col, hsi, hpos⟩ := id hsc
    have hstep : pvStep L X g0 st k1 = 7 := by
      rcases hlast (g0, k0) hx0 hxc0 hF'.symm.le with he | hlt
      · simp only [Prod.mk.injEq] at he
        rw [← he.2]
        exact h7
      · exfalso
        have hlt8 : pvStep L X g0 st k1 < 8 := (H.steps.pv_step hst hsi hsc hO).1
        have hc : pvStep L X g0 st k0 < pvStep L X g0 st k1 :=
          pvStep_lt hlt ⟨hx0, _, hxc0, hO⟩ hF'.symm
        omega
    have hcnt : pPolls L X g0 st k1 = pArr L X g st i := by omega
    obtain ⟨st', -, hcells, -, -⟩ := B.oacc.corr_ld hg h8 h12 hld
    have hst' : st' = st := by
      have := hcells p hp
      unfold InO at this hO
      omega
    rw [hst'] at hcells
    have hcs : ctaOf L g0 = leadCta (tcDataCell32 L g a p).cta := OAcc.mma_cta B.score hsi hsc hO
    have hdone : DoneBefore L X (g0, k1) (g, i) :=
      B.oReady hg h8 h12 hld hcells hsrc ⟨_, hsc, hO⟩ hcs hcnt.le
    have hd := hdone.done B.cons.tcCommit
    have hres := pv_value H hg h8 h12 hst hpart hpv k1 g0 d s acc mask row col _ hsi hpos hd hO
      rfl rfl
    have hla : Tmem.Pair.Access L X (g, i) (tcDataCell32 L g a p) :=
      .inr (.inl ⟨p, loadCell32 hld hp⟩)
    have hrs := OAcc.o_readSource hpre B.score B.oacc B.pReady B.oReady hg h8 h12 hld hp hO hsrc
      hsc hcnt hlast
      (fun cta r hr hcov rel hrel => .inl (H.base.tmemLive hla cta r hr hcov rel hrel))
    rw [LoadReadOk.f32 B.cons.tcRead.1 hld (loadCell32 hld hp) hrs (.inl hres)]
    obtain ⟨-, -, hceq, -⟩ := mma_geom B.thread B.tc hsi hpos
    have h0 := (col0_pv B.score B.thread B.tc hsi hpos hO).1
    have hk : (tcDataCell32 L g a p).column - (256 + 128 * st) = col := by
      rw [hceq, h0]
      simp only
      omega
    rw [hk, hstep, hcnt, hq, ← pvSum_eq]
    unfold accBase
    simp

end ValuesPv

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The scores a softmax load returns

`scoreLoads` proves `ScoreLoads`. With `n = kvBlocks P`, the QK MMAs of stage `st` and score tile
`u` (`sCommits = u`) form one block of eight K steps (`MmaStepFacts.qk_step`). By induction along
the MMA thread (`qk_value`), a completed QK MMA of step `j` leaves at output `(row, col)` the sum
over the head-dimension indices `t < 16 (j + 1)` of `Q(row', t) · K(key, t)` (`qkPrefix`), with
`row'` its tile's query row `row` and `key` the visit's key `col` (`SmemInputs`): step 0
overwrites; a later step accumulates onto the last MMA of its thread before it writing the cell
(`TcMmaSources.qk_accSource_last`), which is the previous step of its block (`count_succ`). The
ideal MMA adds the sixteen products of its K step (`eval_mma`).

A softmax load of tile `u` reads the last QK MMA of the tile writing the cell
(`Score.s_readSource`, `Floats.last_mma`); it is step 7 (`SoftCoverLast`, `count_lt`), so the load
returns the full dot product, which is the score of the thread's row (`cell_row`, `pair_tile`)
with the visit's key of the cell's column (`col0_qk`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof TcMma ValuesOps PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace ValuesScore

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The sum over the first `m` head-dimension indices of `Q · K` of output `(row, col)` of score
tile `u` of stage `st`, for the MMA thread `g`. -/
@[expose] def qkPrefix (P : Params) (L : Launch) (g st u row col m : Nat) : ℝ :=
  ∑ t ∈ Finset.range m,
    P.q (tileBatch L g (u / kvBlocks P)) (tileHead L g (u / kvBlocks P))
      (tileRow L g (u / kvBlocks P) st + row) t *
    P.k (tileBatch L g (u / kvBlocks P)) (tileHead L g (u / kvBlocks P))
      (visitKey P (u % kvBlocks P) col) t

/-- One K step more adds its sixteen products. -/
theorem qkPrefix_step (g st u row col j : Nat) :
    ∑ kk ∈ Finset.range 16,
      P.q (tileBatch L g (u / kvBlocks P)) (tileHead L g (u / kvBlocks P))
        (tileRow L g (u / kvBlocks P) st + row) (16 * j + kk) *
      P.k (tileBatch L g (u / kvBlocks P)) (tileHead L g (u / kvBlocks P))
        (visitKey P (u % kvBlocks P) col) (16 * j + kk) + qkPrefix P L g st u row col (16 * j) =
      qkPrefix P L g st u row col (16 * (j + 1)) := by
  unfold qkPrefix
  rw [Nat.mul_succ, Finset.sum_range_add, add_comm]

/-- **The value of a completed QK MMA**: at output `(row, col)`, the prefix of the dot product
over its K steps so far. -/
theorem qk_value (H : Ctx P L mem0 X) :
    ∀ k g d s acc mask row col cell st, st < 2 → X.MmaIssue (g, k) d s acc mask →
      writeCell s d mask row col = some cell → X.async.mmaDone (g, k) = true → InS st cell →
      Result L asms X (g, k) cell (.float .f32
        (qkPrefix P L g st (sCommits L X g st k) row col (16 * (qkStep L X g st k + 1)))) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro g d s acc mask row col cell st hst hi hpos hd hS
  have B := H.base
  have hc : X.MmaCell (g, k) cell := ⟨_, _, _, _, _, _, hi, hpos⟩
  obtain ⟨hrow, hcol, -, -⟩ := mma_geom B.thread B.tc hi hpos
  obtain ⟨ops, hops⟩ := TcMmaSources.operands_of_done B.cons hd
  have ha := fun kk (hkk : kk < 16) => H.inputs.qkA hst hi hd hops hc hS hrow hkk
  have hb := fun kk (hkk : kk < 16) => H.inputs.qkB hst hi hd hops hc hS hcol hkk
  obtain ⟨-, hfirst⟩ := H.steps.qk_step hst hi hc hS
  cases acc
  · -- step 0 overwrites
    have h0 := hfirst rfl
    refine .overwrite hi hpos hops ?_
    rw [eval_mma B hi hops hpos ha hb (idealMmaAccumulator_none none), h0]
    have := qkPrefix_step (P := P) (L := L) g st (sCommits L X g st k) row col 0
    simp only [Nat.mul_zero, Nat.zero_add] at this ⊢
    rw [← this]
    simp [qkPrefix]
  · -- a later step accumulates onto the previous step
    classical
    obtain ⟨k0, hk0, hc0, hcnt0⟩ := B.thread.qk_acc hi hc hS
    let Q : Nat → Prop := fun k' => k' < k ∧ X.MmaCell (g, k') cell
    have hQ : Q (Nat.findGreatest Q k) := Nat.findGreatest_spec (m := k0) hk0.le ⟨hk0, hc0⟩
    have hmax : ∀ k', Q k' → k' ≤ Nat.findGreatest Q k := fun k' hk =>
      Nat.le_findGreatest hk.1.le hk
    set K := Nat.findGreatest Q k
    obtain ⟨hK, hcK⟩ := hQ
    have hm1 := TcMmaSources.sCommits_mono (L := L) (X := X) (g := g) (st := st)
      (hmax k0 ⟨hk0, hc0⟩)
    have hm2 := TcMmaSources.sCommits_mono (L := L) (X := X) (g := g) (st := st) hK.le
    have hcntK : sCommits L X g st K = sCommits L X g st k := by simp only at hcnt0; omega
    have hsrc := TcMmaSources.qk_accSource_last B.score B.oacc B.sFull B.pReady B.p2Gate B.live
      hst hi hc hS hK hcK hcntK hmax
    obtain ⟨dK, sK, aK, mK, rK, cK, hiK, hposK⟩ := id hcK
    have hposK' : writeCell sK dK mK row col = some cell := by
      rw [region_cell B.score B.tc B.thread hst hiK hi hcK hc rfl (.inl ⟨hS, hS⟩) row col]
      exact hpos
    have hdK := TcMmaSources.src_done B.cons B.score B.tc B.thread hi hc hK hcK hd
    have hIH := ih K hK g dK sK aK mK row col cell st hst hiK hposK' hdK hS
    -- the step of `k` is one more than `K`'s
    have hstep : qkStep L X g st k = qkStep L X g st K + 1 := by
      unfold qkStep
      refine count_succ (A := QkAt X g st) (f := sCommits L X g st) hK
        ⟨⟨_, _, _, _, hiK⟩, cell, hcK, hS⟩ hcntK fun k' h1 h2 hq => ?_
      obtain ⟨⟨d', s', a', m', hi'⟩, c', hc', hS''⟩ := hq
      obtain ⟨_, _, _, _, r', co', hi'', hp'⟩ := id hc'
      have hpos' : writeCell s' d' m' row col = some cell := by
        rw [region_cell B.score B.tc B.thread hst hi' hi hc' hc rfl (.inl ⟨hS'', hS⟩) row col]
        exact hpos
      have := hmax k' ⟨h2, ⟨_, _, _, _, _, _, hi', hpos'⟩⟩
      omega
    rw [hcntK] at hIH
    refine .accumulate hi hpos hops hIH hsrc ?_
    rw [eval_mma B hi hops hpos ha hb (idealMmaAccumulator_f32 _), hstep]
    rw [hstep] at ha
    have := qkPrefix_step (P := P) (L := L) g st (sCommits L X g st k) row col
      (qkStep L X g st K + 1)
    rw [this]

/-- **The scores** (`ScoreLoads`): every softmax load returns the scores of its tile. -/
theorem scoreLoads (H : Ctx P L mem0 X) : ScoreLoads P L X := by
  intro h hh hw i a p u vals hld hpoll hp
  have B := H.base
  have hpre := B.pre
  set st := warpOf L h / 4 with hstdef
  have hst : st < 2 := by omega
  have hS' := (B.score.soft_ld hh hw hld).1 p hp
  obtain ⟨x0, hx0, hxc0, hn0, h7⟩ := H.softCover hh hw hld hp
  obtain ⟨src, hsrc, hsc, hF, hlast⟩ := Floats.last_mma B.score
    (fun x => sCommits L X x.1 st x.2) (fun g k k' hk => countP_take_mono _ (X.tr g) hk) hx0 hxc0
  have hthr : x0.1 = src.1 := Floats.mma_thread B.score hx0 hsrc hxc0 hsc
  obtain ⟨g0, k0⟩ := x0
  obtain ⟨g1, k1⟩ := src
  simp only at hthr
  subst hthr
  dsimp only at hn0 h7 hxc0 hsc
  rw [← hstdef] at hn0 h7
  have hF' : sCommits L X g0 st k1 = sCommits L X g0 st k0 := hF
  obtain ⟨d, s, acc, mask, row, col, hsi, hpos⟩ := id hsc
  -- the source is step 7
  have hstep : qkStep L X g0 st k1 = 7 := by
    rcases hlast (g0, k0) hx0 hxc0 hF'.symm.le with he | hlt
    · simp only [Prod.mk.injEq] at he
      rw [← he.2]
      exact h7
    · exfalso
      have hlt8 : qkStep L X g0 st k1 < 8 := (H.steps.qk_step hst hsi hsc hS').1
      have hc : qkStep L X g0 st k0 < qkStep L X g0 st k1 :=
        qkStep_lt hlt ⟨hx0, _, hxc0, hS'⟩ hF'.symm
      have h7' : qkStep L X g0 st k0 = 7 := h7
      omega
  -- the source is done before the load
  have hcnt : sCommits L X g0 st k1 + 1 = sPolls L X h st i := by omega
  have hlead : leadCta (ctaOf L g0) = leadCta (ctaOf L h) := by
    rw [(Score.mma_in B.score hsrc).2, ← (Score.mma_s B.score hsi hsc hS' hst _ hsc).2]
    rfl
  have hdone := Score.s_doneBefore B.score B.sFull hh hw hsrc hlead hcnt.le (Score.TLd.lt hld)
  have hd := hdone.done B.cons.tcCommit
  have hres := qk_value H k1 g0 d s acc mask row col _ st hst hsi hpos hd hS'
  -- the read
  have hla : Tmem.Pair.Access L X (h, i) (tcDataCell32 L h a p) :=
    .inr (.inl ⟨p, loadCell32 hld hp⟩)
  have hrs := Score.s_readSource hpre B.score B.oacc B.pReady B.p2Gate B.sFull hh hw hld hp
    hsrc hsc hcnt hlast
    (fun cta r hr hcov rel hrel => .inl (H.base.tmemLive hla cta r hr hcov rel hrel))
  rw [LoadReadOk.f32 B.cons.tcRead.1 hld (loadCell32 hld hp) hrs (.inl hres)]
  -- the cell's row and key
  obtain ⟨hrow, hcol, hceq, -⟩ := mma_geom B.thread B.tc hsi hpos
  have h0 := col0_qk B.score B.thread B.tc hsi hpos hS' hst
  obtain ⟨hlo, hhi, hev⟩ := mma_ctas hpre B.score B.tc B.thread hsi
  obtain ⟨hr, hl⟩ := cell_row hpre hlo hhi hev hrow hceq
  have hu : sCommits L X g0 st k1 = u := by omega
  have hk : (tcDataCell32 L h a p).column - 128 * st = col := by
    rw [hceq, h0]
    simp only
    omega
  rw [hk, hstep, hu]
  obtain ⟨t1, t2, t3⟩ := pair_tile hpre hl (u / kvBlocks P) st
  unfold qkPrefix tileScore score
  rw [t1, t2, hr, ← Nat.add_assoc, t3]

end ValuesScore

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # A statistics load returns its partner's store of the generation

`StatsReads`: a correction load after its `bar.sync` number `G` returns the bytes of the store of
the row's softmax thread of generation `G`. The argument is the one of `Floats.stats_floats`: the
partner's store of generation `G` precedes the load (`Stats.stats_baseCausality`) and is the last
write of each byte of the word (`read_of_last_write`, `Stats.stats_war`,
`FloatFacts.soft_store_one`), so the load returns its bytes. Premises are those of `stats_floats`:
the launch precondition `Pre`, `Consistent`, `StatsFacts`, `FloatFacts`, `StatsCredit`,
`SoftArrives`, and that no asynchronous access reaches the statistics words. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Floats
open Stats

variable {P : Params} {L : Launch} {X : Execution} {K : Kernel} {A : List Assumption}
  {mem0 : Mem0}

/-- **A correction load of a statistics word returns the bytes the row's softmax thread stored
in generation `G`**, given that the softmax threads' loads return single-precision floats
(`hsl`). -/
theorem stats_reads (hpre : Pre P L mem0) (hX : Consistent L K A mem0 X) (ht : StatsFacts L X)
    (hf : FloatFacts L X) (htm : TmemFacts L X) (hU : StatsCredit L X)
    (hsoft : SoftArrives L X)
    (hasync : ∀ i p a w l, X.Intent (.async i p) a w → a.Covers l → InStatsArea L l → False)
    (hsl : ∀ {g k pc a'} {vals' : List Value}, g < L.threads → warpOf L g < 8 →
      X.get (g, k) = some ⟨pc, .tc (.ld a' vals' .s32x32b)⟩ → F32s vals') :
    StatsReads L X := by
  intro h st G j bs hh h8 h12 hst ⟨pc, a, he, hcl, hG⟩
  have hblk := hpre.block
  rw [show warpOf L h - 5 + 4 * st = statsId st (warpOf L h - 8) by unfold statsId; omega] at hG
  obtain ⟨-, hla, hsa, harr, J, t, htn, hJ⟩ := hcl
  have hk : warpOf L h - 8 < 4 := by omega
  have hid : warpOf L h - 5 + 4 * st = statsId st (warpOf L h - 8) := by unfold statsId; omega
  rw [hid] at harr hJ
  -- the correction's `bar.sync` number `G`
  obtain ⟨y, pcy, cnty, my, hyj, hyget, hyo⟩ := exists_bar (X := X) (g := h) (x := j)
    (id := statsId st (warpOf L h - 8))
    (c := barOrd X h j (statsId st (warpOf L h - 8)) - 1) (by omega)
  obtain ⟨hcy, st', k', hst', hk', -, hw'⟩ := stats_of_bar ht hh hyget (by unfold statsId; omega)
  have hmy : my = .sync := by
    rcases hw' with ⟨h1, -⟩ | ⟨-, h1⟩
    · omega
    · exact h1
  subst hmy hcy
  -- the partner softmax thread of the row
  obtain ⟨g, hgdef⟩ : ∃ g,
      g = 32 * (warpOf L h - 8 + 4 * st) + laneOf L h + ctaOf L h * L.block := ⟨_, rfl⟩
  have hlane : laneOf L h < 32 := Nat.mod_lt _ (by decide)
  have hr : 32 * (warpOf L h - 8 + 4 * st) + laneOf L h < L.block := by rw [hblk]; omega
  have hgm : g % L.block = 32 * (warpOf L h - 8 + 4 * st) + laneOf L h := by
    rw [hgdef, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have hcg : ctaOf L g = ctaOf L h := by
    unfold ctaOf
    rw [hgdef, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
    rfl
  have hwg : warpOf L g = warpOf L h - 8 + 4 * st := by
    rw [show warpOf L g = g % L.block / 32 from rfl, hgm]
    omega
  have hρ : rowOf L g = rowOf L h := by
    have hx : h % L.block = 32 * warpOf L h + laneOf L h := by unfold warpOf laneOf; omega
    unfold rowOf
    rw [hgm, hx]
    omega
  have hg : g < L.threads := thread_lt_of_cta hh hcg
  have hpassed : y + 1 < (X.tr h).length := by
    have := len_of_get he
    simp only at this
    omega
  obtain ⟨i0, pc0, cnt0, md0, hi0, ho0⟩ := hsoft hst hk hyget hpassed hg hcg hwg
  -- its store of the word of generation `G`
  obtain ⟨i, -, pcw, a', ws, hwget, hss, hio⟩ :=
    hf.soft_arrive_store hg (by omega) hi0 (by unfold statsId; omega)
      ⟨J, t, htn, by rw [ho0, hyo, hJ]; omega⟩
  obtain ⟨x, v, hx, -, hval⟩ := hf.soft_store_f32 hg (by omega) hwget hss
    (fun _ _ _ _ _ hld => hsl hg (by omega) hld)
  have hvb := hval.bytes_eq
  have hss0 := hss
  obtain ⟨-, hla', hsa', -⟩ := hss0
  have hloc : a'.loc = a.loc := by
    rw [hla', hla, hcg, hρ, show warpOf L g / 4 = st by omega]
  have hsize : a'.size = a.size := by rw [hsa', hsa]
  have hcov' : ∀ k < a.size, a'.Covers (a.loc.at k) := fun k hk' => by
    rw [← hloc]
    exact Acc.covers_at (by omega)
  have harea : ∀ k < a.size, InStatsArea L (a.loc.at k) := fun k hk' => by
    rw [hla]
    exact statsWord_area hst (rowOf_lt L h) (by omega)
  have hacc : X.Access (h, j) a false := .inl ⟨bs, ⟨pc, he⟩, rfl⟩
  have hacc' : X.Access (g, i) a' true := .inr (.inl ⟨_, ⟨pcw, hwget⟩, rfl⟩)
  have hcl : CorrLoad L X h j a false st :=
    ⟨rfl, hla, hsa, by rw [hid]; exact harr, J, t, htn, by rw [hid]; exact hJ⟩
  have hid3 : warpOf L g + 3 = statsId st (warpOf L h - 8) := by unfold statsId; omega
  have hov : a'.Overlap a := ⟨_, hcov' 0 (by omega), Acc.covers_at (by omega)⟩
  -- the store happens before the load
  have hhb : baseCausality L X (g, i) (h, j) :=
    stats_baseCausality hpre hX ht hg (by omega) hss hacc' hh h8 h12 hst hcl hacc hov
      (by rw [hid3, hid, hio, ho0, hyo]; omega)
  have hbar : barOrd X g i (warpOf L g + 3) = G := by
    rw [hid3, hio, ho0, hyo]; omega
  refine ⟨g, i, pcw, a', ws, ⟨hg, by omega, by omega, hcg, hρ⟩, hwget, hss, hbar,
    read_of_last_write hX (e := .thread (h, j)) (w := .thread (g, i)) (.inl ⟨pc, he⟩)
    (.inl ⟨pcw, hwget⟩) hloc hsize (by rw [hx]; simp [Value.toBytes, hvb, hsa])
    (fun _ _ => modelCausality.of_base L hhb) ?_⟩
  -- every write of a byte of the word is the store, before it or after the load
  intro k hk' w' dst' bytes hw hcov
  cases w' with
  | async i' p => exact (hasync i' p dst' true _ hw.intent hcov (harea k hk')).elim
  | thread e' =>
  obtain ⟨g', i'⟩ := e'
  have hacc'' : X.Access (g', i') dst' true :=
    hw.elim (fun h => .inr (.inl ⟨bytes, h, rfl⟩)) fun ⟨o, h⟩ => .inr (.inr ⟨o, _, h⟩)
  have hg' := access_thread_lt hX hacc''
  rcases ht.stats_access hg' hacc'' hcov (harea k hk') with ⟨hwg', hse⟩ | ⟨-, -, st'', -, hle⟩
  · have hse0 := hse
    obtain ⟨-, hla'', hsa'', -⟩ := hse0
    obtain ⟨hc, hst', hρ'⟩ := word_eq hla'' hsa'' hla' hsa' hcov (hcov' k hk')
      (rowOf_lt L g') (rowOf_lt L g)
    obtain rfl := soft_unique hpre hc hwg' (by omega) hst' hρ'
    have hov' : dst'.Overlap a' := ⟨_, hcov, hcov' k hk'⟩
    rcases Nat.lt_trichotomy i' i with hlt | rfl | hlt
    · exact .inr (.inl (modelCausality.of_base L
        (.single (.inl (po_of_overlap hacc'' hacc' rfl hlt hov')))))
    · exact .inl rfl
    · right; right
      obtain ⟨pcw', hwget'⟩ :=
        (Execution.memWrites_thread_iff_of_not_rmw fun _ _ _ _ h => htm.no_rmw h).mp hw
      have hmono := barOrd_mono (X := X) (g := g') (id := warpOf L g' + 3) hlt.le
      have hne : barOrd X g' i (warpOf L g' + 3) ≠ barOrd X g' i' (warpOf L g' + 3) := by
        intro heq
        have := hf.soft_store_one hg (by omega) hwget hwget' hss hse heq
        omega
      have hov'' : dst'.Overlap a := ⟨_, hcov, Acc.covers_at hk'⟩
      apply modelCausality.of_base L
      exact stats_war hpre hU (g := g') (h := h) hg' hwg' hse hacc'' hh h8 h12 hst hcl hov''
        (by rw [hid3, hid] at *; rw [hio, ho0, hyo] at hmono hne; omega)
  · exact absurd hle.1 (by simp)


end Floats

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # Who blocks an MMA lane at its deallocation handshake poll

The handshake barrier of a CTA is a one-phase barrier whose arrivals are the 32 lanes of the
other CTA's warp 12 (`TmemAlloc.table`). Its final state is phase 1 exactly when every one of these
arrivals is recorded, and phase 0 otherwise (`MbarOneShot.Hist.final_state`). An arrival
event on the barrier is its lane's first (`arriveIdx_eq`) and is recorded (OBJ-MBAR-STATE: every
object operation has its record). So when the final phase is even, it is phase 0, and some lane of
the other CTA's warp 12 has made no arrival on the barrier (`handshake_short`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.TmemAlloc
open PTX PTX.Proof AsyncCopy MBarrier PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **Some lane of the other CTA's warp 12 has not arrived on a handshake barrier in an even
phase.** -/
theorem handshake_short (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : TmemFacts L X) {cta : Nat} (hi : HsInit L X cta) {before : State}
    (hs : stateBefore (X.objects (hsLoc L cta)) (X.objects (hsLoc L cta)).length = some before)
    (h0 : before.phase % 2 = 0) :
    ∃ l < 32, V5.arrivals (hsLoc L cta) (X.tr (lane0 L (pairCta cta) + l)) = 0 := by
  have hne : X.objects (hsLoc L cta) ≠ [] := by
    intro he
    rw [he] at hs
    simp [stateBefore] at hs
  obtain ⟨s, hs', hle, hiff⟩ := (table hpre hX ht hi).final_state hX hne
  rw [hs] at hs'
  cases hs'
  by_contra hall
  push Not at hall
  have h1 : before.phase = 1 := by
    refine hiff.mpr ⟨fun a ha => ?_, fun c hc => by simp at hc⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
    have hcnt := hall l (List.mem_range.mp hl)
    generalize lane0 L (pairCta cta) + l = y at hcnt ⊢
    obtain ⟨e, hmem, hp⟩ := List.countP_pos_iff.mp (Nat.pos_of_ne_zero hcnt)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
    have hget : X.get (y, j) = some (X.tr y)[j] := List.getElem?_eq_getElem hj
    revert hp hget
    generalize (X.tr y)[j] = ev
    intro hp hget
    obtain ⟨pc, k⟩ := ev
    cases k with
    | arrive m' tx c rel sc =>
      simp only [V5.arrivesOn, sourceArrive, decide_eq_true_eq] at hp
      subst hp
      rw [arriveIdx_eq hX ht hget]
      obtain ⟨r, hr, hid⟩ := (hX.tma.2.2.1 (hsLoc L cta)).2.2 (.thread (y, j)) (.arrive c tx)
        (by simp [objectAction, hget])
      exact ⟨r, hr, hid⟩
    | _ => simp [V5.arrivesOn, sourceArrive] at hp
  omega

end

end PTX.Kernels.FlashAttn4Fwd.Proof.TmemAlloc

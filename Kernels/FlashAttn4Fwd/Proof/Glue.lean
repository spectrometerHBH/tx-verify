-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Bars
public import Kernels.FlashAttn4Fwd.Proof.Contracts
public import Kernels.FlashAttn4Fwd.Proof.Interface.Steps
public import Kernels.FlashAttn4Fwd.Proof.Interface.Thread
public import Kernels.FlashAttn4Fwd.Proof.Progress.Steps
public import Kernels.FlashAttn4Fwd.Proof.Protocol.Handoffs
public import Kernels.FlashAttn4Fwd.Proof.Protocol.Lifetime
public import Kernels.FlashAttn4Fwd.Proof.Protocol.Rings
public import Kernels.FlashAttn4Fwd.Proof.Protocol.Sources
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsBase
public import Kernels.FlashAttn4Fwd.Proof.Result.All
public import Kernels.FlashAttn4Fwd.Proof.Safety.Kernel
public import Kernels.FlashAttn4Fwd.Proof.Support
public import Kernels.FlashAttn4Fwd.Spec
public import Lemmas.Kernel.Goals
public import Lemmas.Tensor.BoxRead
import Lemmas.TensorStore.StoreWrite

public section

/-! # The memory-operation branches' protocol inputs

This file sits at the top of the proof tree, outside the layer order (as `SafeFacts.lean` does):
it supplies the safety layer's TMA, tensor, tensor-allocation and shared-lifetime branches with
the protocols' exports, in the statements those branches take:

* every table barrier's users are of its cluster (`tableUsers`), so it is initialized first
  (`tableInit`, `InitFirst.init_first`);
* the loader's tile coordinates are in range (`coordsInRange`, `Schedule.coords_lt`);
* the handshake barrier's initialization (`HsInitProof.hsInit`) and the rings'
  (`InitFirst.ringInit`) give the fault-free records;
* a tensor load's barrier is initialized and published to it (`tensorLoadInit`, the tensor-load
  case of `MbarUninit`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **Every table barrier's users are of its cluster.** -/
theorem tableUsers (hX : Consistent L kernel asms mem0 X) (hr : RingFacts L X)
    (ha : AsyncFacts P L X) (b : FBar) (cta : Nat) : InitFirst.Users L X (b.loc L cta) where
  arrive _ he := by
    obtain ⟨b', c', hm, hc'⟩ := ha.mbar_pair (.inl ⟨_, _, _, _, _, he⟩)
    rw [hm]; exact hc'.symm
  wait _ he := by
    obtain ⟨b', c', hm, hc'⟩ := ha.mbar_pair (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, he⟩)))))
    rw [hm]; exact hc'.symm
  tensor he hm := by
    obtain ⟨b', c', hring, hm'⟩ := ha.copy_ring he
    obtain ⟨-, hc', -⟩ := hr.issue (V5.Frame.lt_of_get hX he) he hm' hring
    rw [← hm, hm']
    show _ = c' / 2
    rw [hc', pairBase]
    omega

/-- **Every table barrier is initialized first.** -/
theorem tableInit (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hc : ClusterFacts L X) (htm : TmemFacts L X) (hi : InitFacts L X) (hr : RingFacts L X)
    (ha : AsyncFacts P L X) : Safety.TableInit L X :=
  fun b cta => InitFirst.init_first hpre hX hc htm hi b cta (tableUsers hX hr ha b cta)

/-- **The loader's tile coordinates are in range.** -/
theorem coordsInRange (hpre : Pre P L mem0) : Safety.CoordsInRange P L := by
  intro w hw
  have h1 := Schedule.totOf_items hpre
  have h2 := totOf_lt hpre
  rw [Schedule.coords_eq hpre (by omega)]
  exact Schedule.coords_lt hpre (by omega)

/-- **No TMA copy or barrier operation is unsafe.** -/
theorem tmaSafe (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hc : ClusterFacts L X) (hr : RingFacts L X) (htm : TmemFacts L X) (ha : AsyncFacts P L X)
    (hi : InitFacts L X) (hplaced : Safety.SharedPlaced L X)
    (hother : Safety.OtherFaultFree L X) : ¬ TmaUnsafe L mem0 X :=
  Safety.no_tmaUnsafe hpre hX hc hr htm ha (tableInit hpre hX hc htm hi hr ha)
    (ClusterStart.init_published hpre hX hc)
    (Rings.ring_fault_free hpre hX hr htm (InitFirst.ringInit hpre hX hc htm hi hr))
    (fun cta _ hrec => TmemAlloc.fault_free hpre hX htm (HsInitProof.hsInit hpre hX hc htm hi cta)
      hrec)
    hother hplaced

/-- **No tensor copy is unsafe.** -/
theorem tensorSafe (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hr : RingFacts L X) (ha : AsyncFacts P L X) (hcp : RingCopies P L X) : ¬ TensorUnsafe X :=
  Safety.no_tensorUnsafe hpre hX hr hcp ha (coordsInRange hpre)

/-- **A tensor load's mbarrier is initialized, and the initialization is published to the load**
(the tensor-load case of `MbarUninit`). -/
theorem tensorLoadInit (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hc : ClusterFacts L X) (hr : RingFacts L X) (ha : AsyncFacts P L X)
    (hcp : RingCopies P L X) (hi : InitFacts L X) {g k pc address : Nat}
    {s : TensorCopy.Spec} (he : X.get (g, k) = some ⟨pc, .tensorIssue address s⟩) :
    ∃ i count, X.MbInit i s.mbar count ∧ InitPublished L X i (g, k) s.mbar :=
  Safety.load_initPublished hpre hX hr hcp ha hc (InitFirst.init_exists hpre hX hc hi)
    (ClusterStart.init_published hpre hX hc) he

/-- **No tensor access is outside its allocation.** -/
theorem tensorAllocSafe (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hr : RingFacts L X) (hcp : RingCopies P L X) (ha : AsyncFacts P L X) :
    ¬ TensorAllocationUnsafe L mem0 X :=
  Safety.no_tensorAllocationUnsafe hpre hX hr hcp ha (coordsInRange hpre)

/-- **No shared byte is used outside its lifetime.** -/
theorem lifetimeSafe (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hr : RingFacts L X) (hcp : RingCopies P L X) (htm : TmemFacts L X) (hs : ScoreFacts L X)
    (ho : OutputFacts L X) (hc : ClusterFacts L X) (ha : AsyncFacts P L X)
    (hpeer : Safety.PeerThreadFinished L X) (hcopy : Safety.CopyFinished L X)
    (hmma : Safety.MmaFinished L X) (hcommit : Safety.CommitFinished L X) :
    ¬ SharedLifetimeUnsafe L kernel asms X :=
  Safety.no_sharedLifetimeUnsafe hpre hX hr hcp htm hs ho hc ha
    (ClusterStart.peer_started hpre hX hc) hpeer hcopy hmma hcommit

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The Tensor Core branches' protocol inputs

This file sits at the top of the proof tree, outside the layer order (as `SafeFacts.lean` does):
it supplies the safety layer's Tensor Core and undefined-behaviour branches with the protocols'
exports, in the statements those branches take:

* the Tensor Memory orders between MMAs and stores (`tcOrders`): `Score.s_doneBefore`,
  `Score.store_done`, `OAcc.store_done`, `OAcc.done_store`;
* the A operand sources of the PV MMAs (`aSources`), with their written values, from the stores
  of `Safety.PvAStores` and `Score.p_aReadSource`;
* the commit targets' initializations (`pairInit`), from the thread facts' initializations
  (`TcFacts.init_done`), the start cluster barrier (`InitFirst.reach`) and
  `ClusterStart.init_published`;
* the base word's value (`baseZero`), from `TmemAlloc.read_zero`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof

open PTX PTX.Proof TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **The Tensor Memory orders between MMAs and stores.** -/
theorem tcOrders (ht : ScoreFacts L X) (ho : OAccFacts L X) (hS : Score.SFullHandoff L X)
    (hP : Score.PReadyHandoff L X) (h2 : Score.P2Gate L X) (hR : OAcc.OReady L X) :
    Safety.TcOrders L X where
  s_done hh hw hi hc hu hf := Score.s_doneBefore ht hS hh hw hi hc hu hf
  p_done hh hw hs hf hc hlow hhigh := Score.store_done ht hP h2 hh hw hs hf hc hlow hhigh
  o_store_done hh h8 h12 hst hs hj hO hf hc hu :=
    OAcc.store_done ht ho hP hh h8 h12 hst hs hj hO hf hc hu
  o_done_store hh h8 h12 hs hj hO hx hxc hc hu :=
    OAcc.done_store ho hR hh h8 h12 hs hj hO hx hxc hc hu

/-- **Every A byte of a completed MMA has a source**, given the A operand's stores. -/
theorem aSources (hpre : Pre P L mem0) (ht : ScoreFacts L X) (ho : OAccFacts L X)
    (htc : TcFacts L X) (hP : Score.PReadyHandoff L X) (h2 : Score.P2Gate L X)
    (hS : Score.SFullHandoff L X) (hpa : Safety.PvAStores L X) : Safety.ASources L X := by
  intro i _ _ _ _ _ hdone cell ⟨d, s, acc, mask, index, pos, hi, hac⟩
  obtain ⟨c0, hc0⟩ := htc.mma_cell hi
  obtain ⟨-, -, -, st, hst, h | h⟩ := ht.mma_cells hi
  · have hnone := htc.qk_smem hst hi hc0 (h c0 hc0).1
    simp [aCell, hnone] at hac
  obtain ⟨hO, -⟩ := h c0 hc0
  obtain ⟨g, k, a, j, vals, value, hh, hw, hs, hj, rfl, htile, hwr, hlive⟩ := hpa hi hdone hac
  exact ⟨(g, k), value, Score.p_aReadSource hpre ht ho hP h2 hS hi hc0 hO hac hh hw hs hj htile
    hlive, hwr⟩

/-- **A barrier other than the handshake barrier of a CTA of the pair of an event after the
start is initialized.** -/
theorem init_exists (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : TcFacts L X) (hc : ClusterFacts L X) {b : FBar} (hb : b ≠ .dealloc) {cta g j : Nat}
    {ev : Event} (he : X.get (g, j) = some ev) (hk : ¬ PreKind ev.kind)
    (hub : ∀ f, ev.kind ≠ .ub f) (hcl : ctaOf L g / 2 = cta / 2) :
    ∃ e pc n, X.get e = some ⟨pc, .mbInit (b.loc L cta) n⟩ := by
  have hblk := hpre.block
  have hg := V5.Frame.lt_of_get hX he
  have hcg := cta_lt hg
  have hgr := hpre.grid
  have hcta : cta < L.grid := by omega
  have h0 : cta * L.block < L.threads := by
    simp only [Launch.threads]
    exact Nat.mul_lt_mul_of_pos_right hcta (by omega)
  have hc0 : ctaOf L (cta * L.block) = cta := by
    simp only [ctaOf]; exact Nat.mul_div_cancel _ (by omega)
  have hw0 : warpOf L (cta * L.block) = 0 := by
    simp only [warpOf, Nat.mul_mod_left]
  have hr0 := InitFirst.reach hpre hX hc he hk hub h0 (by rw [hc0]; omega)
  rcases ht.init_done h0 hw0 hr0 with hi | ⟨k, -, pc, inst, l, hel, -⟩
  · obtain ⟨k, -, pc, n, hk⟩ := hi b hb
    rw [hc0] at hk
    exact ⟨_, pc, n, hk⟩
  · -- the leader lane of the warp reached its cluster arrival too; a full-mask election of the
    -- warp returns the same leader in every lane, so the leader lane did not elect another lane
    have hl32 : l < 32 := (hX.elect.1 _ _ _ _ _ hel).2.2.1
    have hh : cta * L.block + l < L.threads := by
      simp only [Launch.threads]
      rw [hblk] at ⊢
      nlinarith
    have hch : ctaOf L (cta * L.block + l) = cta := by
      simp only [ctaOf, hblk]
      omega
    have hwh : warpOf L (cta * L.block + l) = 0 := by
      simp only [warpOf, hblk]
      omega
    have hrh := InitFirst.reach hpre hX hc he hk hub hh (by rw [hch]; omega)
    rcases ht.init_done hh hwh hrh with hi | ⟨k', -, pc', inst', l', hel', hl'⟩
    · obtain ⟨k, -, pc, n, hk⟩ := hi b hb
      rw [hch] at hk
      exact ⟨_, pc, n, hk⟩
    · have hsw : SameWarp L (cta * L.block) (cta * L.block + l) :=
        ⟨⟨h0, hh, by rw [hblk]; omega⟩, by rw [hblk]; omega⟩
      have hll := hX.elect.2.2 _ _ _ _ _ _ _ _ _ hel hel' hsw
      refine absurd ?_ hl'
      rw [← hll]
      simp only [laneOf, hblk]
      omega

/-- **Every barrier but the handshake barrier of each CTA of the pair of an event after the
start has an initialization published to the event.** -/
theorem pairInit (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : TcFacts L X) (hc : ClusterFacts L X) : Safety.PairInit L X := by
  intro g j cta ev b he hk hub hb hcl
  obtain ⟨e, pci, n, hinit⟩ := init_exists hpre hX ht hc hb he hk hub hcl
  have hge := V5.Frame.lt_of_get hX hinit
  obtain ⟨b', hm', -, -⟩ := hc.init_site hge hinit
  obtain ⟨-, hce⟩ := FBar.loc_inj hm'
  refine ⟨e, n, ⟨pci, hinit⟩, ClusterStart.init_published hpre hX hc hinit he hk hub ?_⟩
  rw [clusterOf_eq hpre, clusterOf_eq hpre, ← hce]
  omega

/-- **The base word's value.** -/
theorem baseZero (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (htm : TmemFacts L X) (hbr : TmemAlloc.BaseRead L X) : Safety.BaseZero L X :=
  fun _ hk hloc hsz hw => TmemAlloc.read_zero hpre hX htm hbr hk hloc hsz hw

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The value premises of the undefined-behaviour branch

`LoadFloats`, `StatsFloats` and `ShflUniform`, from the value protocols (`Floats.load_floats`,
`Floats.stats_floats`, `Floats.shfl_own`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Safety

open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **Every Tensor Memory load returns single-precision floats.** -/
theorem loadFloats (hX : Consistent L kernel asms mem0 X) (ht : ScoreFacts L X)
    (hf : FloatFacts L X) (hs : Floats.LoadSources L X) : LoadFloats L X :=
  fun hg he => Floats.load_floats hX ht hf hs hg he

/-- **Every correction `ld.shared` returns the bytes of a single-precision float**, when every
softmax thread's Tensor Memory load returns single-precision floats (`hsl`). -/
theorem statsFloats (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : StatsFacts L X) (hf : FloatFacts L X) (htm : TmemFacts L X) (hU : Stats.StatsCredit L X)
    (hsoft : Stats.SoftArrives L X)
    (hasync : ∀ i p a w l, X.Intent (.async i p) a w → a.Covers l → InStatsArea L l → False)
    (hsl : ∀ {g k pc a : Nat} {vals : List Value}, g < L.threads → warpOf L g < 8 →
      X.get (g, k) = some ⟨pc, .tc (.ld a vals .s32x32b)⟩ → F32s vals) :
    StatsFloats L X :=
  fun hg h8 h12 he => Floats.stats_floats hpre hX ht hf htm hU hsoft hasync hg h8 h12 he
    fun hg' hw _ _ _ _ _ _ _ _ hld => hsl hg' hw hld

/-- **Every shuffle returns its own source value.** -/
theorem shflUniform (hX : Consistent L kernel asms mem0 X) (hf : FloatFacts L X) :
    ShflUniform L X :=
  fun hg he => Floats.shfl_own hX hf hg he

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Safety

/-! # The score, Tensor Memory, value and lifetime branches' protocol inputs

This file sits at the top of the proof tree, outside the layer order (as `SafeFacts.lean` does):
it builds, from the thread layer's interface structures, the protocols' exports that the safety
branches take.

* **The routes** (`routeCtx`): the context of the reuse paths through the S-full, O-full, P-ready
  and statistics objects (`Score.RouteCtx`), from the thread facts, the barriers' first
  initializations (`InitFirst.*`), the commit premises (`Score.sFullCommit`, `OAcc.oFullCommit`)
  and the full election mask (`elect_full`).
* **The handoffs** (`handoffs`): the S-full, P-ready, second P-ready, O-full handoffs, the second
  P-ready gate and the accumulator's readiness, each from the reuse paths.
* **The Tensor Memory lifetime** (`tmemLifetime`, `tmemLive`, `mmaLive`): an access is allocated
  (`TmemLife.allocOwn`, and the paired allocation for the other CTA's cells,
  `PairAlloc.coversPeer`), and it completes before every release of a covering allocation
  (`mmaDoneDealloc`, `waitDealloc`), as `Safety.no_access_unsafe` reads them.
* **The values** (`valueCtx`): the context of the MMA values (`TcMmaSources.ValueCtx`).
* **The exits** (`lifetimeSafe'`): the four finished premises of the shared lifetimes
  (`Lifetime.peerThreadFinished`, `copyFinished`, `mmaFinished`, `commitFinished`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow TcMma Tmem.Pair PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **The context of the routes**, from the thread facts. -/
theorem routeCtx (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hr : RouteFacts L X) (hp : PReadyFacts L X) (h2 : P2Facts L X) (hs : SFullFacts L X)
    (ho : OFullFacts L X) (hst : StatsFacts L X) (htm : TmemFacts L X) (hi : InitFacts L X)
    (hc : ClusterFacts L X) (hsoft : Stats.SoftArrives L X)
    (hspin : ∀ w pc m q acq sc, X.get w = some ⟨pc, .wait m q true acq sc⟩ →
      ∃ exit, kernel.CanonicalSpin pc exit) : Score.RouteCtx P L mem0 kernel asms X where
  pre := hpre
  cons := hX
  rt := hr
  pf := hp
  p2 := h2
  sf := hs
  ofa := ho
  stf := hst
  tm := htm
  ini := hi
  pinit := InitFirst.pReadyInit hpre hX hc htm hi hp
  p2init := InitFirst.p2Init hpre hX hc htm hi h2
  sinit := InitFirst.sFullInit hpre hX hc htm hi hs
  oinit := InitFirst.oFullInit hpre hX hc htm hi ho
  scom := Score.sFullCommit hX hs
  ocom := OAcc.oFullCommit hX ho
  soft := hsoft
  spin := hspin
  efull := fun he => elect_full hX he

/-- **The handoffs of the Tensor Memory objects.** -/
structure Handoffs (L : Launch) (X : Execution) : Prop where
  sFull : Score.SFullHandoff L X
  pReady : Score.PReadyHandoff L X
  p2Handoff : Score.P2Handoff L X
  p2Gate : Score.P2Gate L X
  oFull : OAcc.OFullHandoff L X
  oReady : OAcc.OReady L X

/-- **Every handoff**, from the context of the routes. -/
theorem handoffs (H : Score.RouteCtx P L mem0 kernel asms X) (ht : ScoreFacts L X) :
    Handoffs L X := by
  have hS : Score.SFullHandoff L X := Score.sFullHandoff H.pre H.cons H.sf
    (Score.sFullUnits_of_facts H.cons H.sf H.tm H.ini H.sinit (Score.sFullReach H))
  have hO : OAcc.OFullHandoff L X :=
    OAcc.oFullHandoff_of_facts H.pre H.cons H.ofa H.tm H.ini H.oinit
    (Score.oFullReach H)
  have h2 : Score.P2Handoff L X := Score.p2Handoff H.pre H.cons H.p2 H.tm H.p2init (Score.p2Reach H)
  exact ⟨hS, Score.pReadyHandoff H.pre H.cons H.pf H.tm H.pinit (Score.pReadyReach H), h2,
    Score.p2Gate_of H.cons H.pre ht H.p2 h2, hO, OAcc.oready ht hS hO (OAcc.oRoute H)⟩

/-- **The other barriers' records are fault-free**, from the context of the routes. -/
theorem otherFaultFree (H : Score.RouteCtx P L mem0 kernel asms X) (hc : ClusterFacts L X)
    (ha : AsyncFacts P L X) (ho : OutputFacts L X) (hspare : Faults.SpareUnused L X) :
    Safety.OtherFaultFree L X :=
  Faults.otherFaultFree_of_route H hc ha ho hspare

/-- **The four lifetime premises of the Tensor Memory accesses.** -/
theorem tmemLifetime (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hst : StatsFacts L X) (ht : ScoreFacts L X) (ho : OAccFacts L X) (htc : TcFacts L X)
    (htm : TmemFacts L X) (hi : InitFacts L X) (hc : ClusterFacts L X) (hl : TmemLifeFacts L X)
    (hO : OAcc.OFullHandoff L X) :
    Safety.AllocBefore L X ∧ Safety.PeerCovers L X ∧ Safety.MmaDoneDealloc L X ∧
      Safety.WaitDealloc L X :=
  have hs := fun cta => HsInitProof.hsInit hpre hX hc htm hi cta
  ⟨fun hacc hcta => TmemLife.allocOwn hpre hX hst ht hl hacc hcta,
    fun hacc hne => by
      obtain ⟨-, hpair, hcol, -⟩ := Safety.access_info ht ho htc hacc
      obtain ⟨j, pc, grp, dst, n, hal, hlen, hhb⟩ := TmemLife.allocAt hpre hX hst ht hl hacc
      exact PairAlloc.coversPeer hpre hX htm hal hlen hhb hpair hne hcol,
    fun hi' hd hpair => TmemLife.mmaDoneDealloc hpre hX hst ht hO hl hi' hd hpair,
    fun hh h12 hk hd hpair => TmemLife.waitDealloc hpre hX hst htm hl hs hh h12 hk hd hpair⟩

/-- **Every MMA's access is live**: no release of a covering allocation precedes the MMA's
completion. -/
theorem mmaLive (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X) (ht : ScoreFacts L X)
    (ho : OAccFacts L X) (htc : TcFacts L X) (htm : TmemFacts L X)
    (hmd : Safety.MmaDoneDealloc L X) : TcMmaSources.MmaLive L X := by
  intro i cell hi hacc cta r hr hcov rel hrel
  obtain ⟨-, hcta, -, -⟩ := Safety.access_info ht ho htc (Or.inl hacc)
  obtain ⟨-, -, -, hown, -⟩ := hcov
  obtain ⟨hlc, -⟩ := record_info hX (Safety.tmemWarpOps hpre htm) hr
  obtain ⟨pc, grp, a, n, hd, hdc⟩ := Safety.release_cta hpre hX htm hr hrel
  exact hmd hi hd (by rw [hdc, ← hlc, ← hown, hcta])

/-- **Every Tensor Memory access completes before every release of a covering allocation.** -/
theorem tmemLive (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X) (ht : ScoreFacts L X)
    (ho : OAccFacts L X) (htc : TcFacts L X) (htm : TmemFacts L X)
    (hmd : Safety.MmaDoneDealloc L X) (hwd : Safety.WaitDealloc L X) : Floats.TmemLive L X := by
  intro e cell hacc cta r hr hcov d hrel
  obtain ⟨he, hcta, -, hk⟩ := Safety.access_info ht ho htc hacc
  have hown := Safety.covers_owner hcov
  obtain ⟨hlc, -⟩ := record_info hX (Safety.tmemWarpOps hpre htm) hr
  obtain ⟨pc, grp, a, n, hd, hdc⟩ := Safety.release_cta hpre hX htm hr hrel
  exact Safety.access_done ht ho hmd hwd he hk hd (by rw [hdc, ← hlc, ← hown, hcta])

/-- **The context of the MMA values.** -/
theorem valueCtx (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X) (ht : ScoreFacts L X)
    (ho : OAccFacts L X) (htc : TcFacts L X) (htt : TcMmaThreadFacts L X) (hF : P2Facts L X)
    (hh : Handoffs L X) (hlive : TcMmaSources.MmaLive L X) (hsm : TcMmaSources.SmemElements X)
    (hfl : FloatFacts L X) (hcc : Floats.CorrCover L X) (htl : Floats.TmemLive L X)
    (hsg : SyncGuarded L kernel X) (hsc : Floats.SoftCover L X)
    (hst : ∀ {h j pc : Nat} {a : Acc} {bs : List (Option Byte)}, h < L.threads →
      8 ≤ warpOf L h → warpOf L h < 12 → X.get (h, j) = some ⟨pc, .rd a bs⟩ →
      (∀ {g i : Nat}, g < L.threads → warpOf L g < 8 → ctaOf L g = ctaOf L h →
        i < (X.tr g).length → baseCausality L X (g, i) (h, j) → ∀ k < i,
          ∀ pc a' (vals' : List Value), X.get (g, k) = some ⟨pc, .tc (.ld a' vals' .s32x32b)⟩ →
            F32s vals') → ∃ x, F32Read bs x) :
    TcMmaSources.ValueCtx P L mem0 X where
  pre := hpre
  cons := hX
  score := ht
  oacc := ho
  tc := htc
  thread := htt
  p2 := hF
  sFull := hh.sFull
  pReady := hh.pReady
  p2Handoff := hh.p2Handoff
  p2Gate := hh.p2Gate
  oReady := hh.oReady
  live := hlive
  smem := hsm
  floats := hfl
  corrCover := hcc
  tmemLive := htl
  guard := hsg
  softCover := hsc
  stats := hst

/-- **The shared bytes' lifetimes**, from the exit facts. -/
theorem lifetimeSafe' (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hr : RingFacts L X) (hcp : RingCopies P L X) (htm : TmemFacts L X) (hs : ScoreFacts L X)
    (hst : StatsFacts L X) (ho : OutputFacts L X) (hc : ClusterFacts L X) (ha : AsyncFacts P L X)
    (hi : InitFacts L X) (hx : ExitFacts P L X) (hof : OFullFacts L X) (hsf : SFullFacts L X)
    (hh : Handoffs L X) (hsel : Lifetime.SelectedPerformed asms X)
    (hspin : ∀ w pc m q acq sc, X.get w = some ⟨pc, .wait m q true acq sc⟩ →
      ∃ exit, kernel.CanonicalSpin pc exit) : ¬ SharedLifetimeUnsafe L kernel asms X :=
  have hhs := fun cta => HsInitProof.hsInit hpre hX hc htm hi cta
  have hring := InitFirst.ringInit hpre hX hc htm hi hr
  lifetimeSafe hpre hX hr hcp htm hs ho hc ha
    (Lifetime.peerThreadFinished hpre hX htm hst hc ha hx hhs)
    (Lifetime.copyFinished hpre hX hr hcp htm ha hx hhs hring)
    (Lifetime.mmaFinished hpre hX hs ha hx hh.oFull hspin)
    (Lifetime.commitFinished hpre hX hr htm hof hsf hx hring hh.oFull hh.sFull hsel hspin)

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The memory regions' and the loads' protocol inputs

This file sits at the top of the proof tree, outside the layer order (as `SafeFacts.lean` does):
it builds, from the thread layer's interface structures and the protocols' exports, the inputs of
the memory and Tensor Memory load branches.

* **The base word** (`baseOrdered'`, `BaseWord.baseRead`): the base word's region is the one
  `BaseWord.baseOrdered` orders.
* **The rings** (`qOrdered`, `kvOrdered`): a Q stage's and a KV slot's bytes are bytes of a ring
  region (`Rings.ring_ordered`).
* **The output** (`outputOrdered`): every access of a byte of O is a tensor store's slot write
  (`o_access`): a thread accesses only shared memory (`OlderFacts.access_shared`), a ring copy
  reads its input (Q, K or V), outside O (`load_outside`: `SmemElements.copy_readLoc`,
  `input_outside`), a tensor store's source read is of a staging buffer and none reduces
  (`OutputFacts.store_tma`), and the MMAs and the ring copies' writes are of shared memory. Two
  slot writes of one byte of O are the same slot of two stores of one item with one specification,
  by two lanes of the store warp (`stores_same`, as `Result.output_writers`), so they write the
  same byte (`Output.item_bytes_eq`): writes of the same bytes with the same value, which
  ERR-DATA-RACE does not count as a race (`SameValueWrites`).
* **The loads' sources** (`softLoads`, `corrLoads`): each register of a softmax or correction
  load has a source with a written value, by `Floats.LoadSources`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow AsyncCopy Result PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-! ### The base word and the rings -/

/-- **The base word's conflicts are ordered.** -/
theorem baseOrdered' (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hr : RingFacts L X) (hout : OutputFacts L X) (htm : TmemFacts L X)
    (hmma : MmaReadsRings L X) (hst : StatsFacts L X) (hl : TmemLifeFacts L X)
    (has : AsyncFacts P L X) (ho : OlderFacts P L X) : ConflictsOrdered L X (Safety.InBase L) :=
  BaseWord.baseOrdered hpre hX hr hout htm hmma hst hl has ho

/-- A byte of a Q stage is a byte of a ring region. -/
theorem q_rings {l : Loc} (h : Safety.InQRing L l) : Rings.InRings L l := by
  obtain ⟨hs, h1, h2⟩ := h
  refine ⟨l.cta, .qFull ⟨(l.addr - (L.sharedBase + 68608)) / 32768, by omega⟩, rfl,
    hs, rfl, ?_, ?_⟩ <;> simp only [FBar.regionOff, FBar.regionSize] <;> omega

/-- A byte of a KV slot is a byte of a ring region. -/
theorem kv_rings {l : Loc} (h : Safety.InKvRing L l) : Rings.InRings L l := by
  obtain ⟨hs, h1, h2⟩ := h
  unfold sharedBytes at h2
  refine ⟨l.cta, .kvFull ⟨(l.addr - (L.sharedBase + 134144)) / 16384, by omega⟩, rfl,
    hs, rfl, ?_, ?_⟩ <;> simp only [FBar.regionOff, FBar.regionSize] <;> omega

/-! ### The output -/

/-- **A slot write of a tensor store**, from its footprint (as `Result.slot_write`). -/
theorem store_slot (hpre : Pre P L mem0) (hco : ItemCoords P L)
    (hX : Consistent L kernel asms mem0 X) (hs : StoreFacts P L X) {i : EvId} {x y k : Nat}
    {a : Acc} {w : Bool} (h : X.Intent (.async i (.write (.store x y k))) a w) :
    ∃ pc j, ∃ st hh : Fin 2, i.1 < L.threads ∧
      X.get i = some ⟨pc, .tensorStore P.oMap (oSpec P L i.1 j st hh)⟩ ∧ warpOf L i.1 = 13 ∧
      StoreSrc L X i.1 i.2 pc (oSpec P L i.1 j st hh) st ∧ pc = Store.Site.pc (.tma st hh) ∧
      arrivals (freeBar L (ctaOf L i.1) st) ((X.tr i.1).take i.2) = j ∧
      workOf L i.1 j < totOf L ∧ x < 64 ∧ y < 128 ∧ k < 2 ∧ a.size = 1 ∧
      a.loc = (elementLoc P P.oBase P.sq (tileBatch L i.1 j) (tileHead L i.1 j)
        (tileRow L i.1 j st + y) (64 * hh + x)).at k := by
  obtain ⟨-, s, addr, ⟨pc, hget⟩, hloc, hsz⟩ := h
  have hg := event_thread_lt hX hget
  obtain ⟨st, hh, h13, hsrc, hpc, rfl, hj, hspec⟩ := hs.spec hg hget
  rw [hspec] at hloc hget hsrc
  obtain ⟨hx, hy, hk⟩ := oSpec_slot hloc
  obtain ⟨hb, hhd, -⟩ := tile_lt hpre hco hj
  rw [oSpec_writeLoc hx hy hk hh.isLt (row_lt hpre hco hj st.isLt hy) hhd hb] at hloc
  exact ⟨pc, _, st, hh, hg, hget, h13, hsrc, hpc, rfl, hj, hx, hy, hk, hsz,
    (Option.some.inj hloc).symm⟩

/-- **Two slot writes of one byte are the same slot of two stores of one item**, with one
specification, by two lanes of the store warp of one CTA. -/
theorem stores_same (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hs : StoreFacts P L X) {i i' : EvId} {x y z x' y' z' : Nat} {a a' : Acc} {w w' : Bool}
    {l : Loc} (h : X.Intent (.async i (.write (.store x y z))) a w)
    (h' : X.Intent (.async i' (.write (.store x' y' z'))) a' w') (hc : a.Covers l)
    (hc' : a'.Covers l) :
    x = x' ∧ y = y' ∧ z = z' ∧ ∃ c st jj pc s, st < 2 ∧ Output.rd L X c st jj i (x, y, z) ∧
      Output.rd L X c st jj i' (x, y, z) ∧ X.get i = some ⟨pc, .tensorStore P.oMap s⟩ ∧
      X.get i' = some ⟨pc, .tensorStore P.oMap s⟩ := by
  have hco := itemCoords hpre
  obtain ⟨g, kk⟩ := i
  obtain ⟨g', kk'⟩ := i'
  obtain ⟨pc, j, st, hh, hgt, hget, hwarp, hsrc, rfl, harr, hj, hx, hy, hz, hsz, hloc⟩ :=
    store_slot hpre hco hX hs h
  obtain ⟨pc', j', st', hh', hgt', hget', hwarp', hsrc', hpc', harr', hj', hx', hy', hz', hsz',
    hloc'⟩ := store_slot hpre hco hX hs h'
  dsimp only at hgt hget hwarp hsrc harr hj hloc hgt' hget' hwarp' hsrc' harr' hj' hloc'
  rw [Rings.covers_one hc hsz] at hloc
  rw [Rings.covers_one hc' hsz', hloc] at hloc'
  obtain ⟨hb, hhd, -⟩ := tile_lt hpre hco hj
  obtain ⟨hb', hhd', -⟩ := tile_lt hpre hco hj'
  obtain ⟨e1, e2, e3, e4, rfl⟩ := element_inj hhd (row_lt hpre hco hj st.isLt hy) (by omega) hz
    hhd' (row_lt hpre hco hj' st'.isLt hy') (by omega) hz' hloc'
  obtain ⟨htot, hG, hcs⟩ := hco
  have hW := hcs _ (htot ▸ hj)
  have hW' := hcs _ (htot ▸ hj')
  simp only [tileBatch, tileHead, tileRow, tileBlock, hW, hW'] at e1 e2 e3
  have hr := rankOf_eq hpre g
  have hr' := rankOf_eq hpre g'
  have hrl : ctaOf L g % 2 < 2 := Nat.mod_lt _ (by decide)
  have hrl' : ctaOf L g' % 2 < 2 := Nat.mod_lt _ (by decide)
  rw [hr] at e3
  rw [hr'] at e3
  generalize hmw : workOf L g j % P.blocks = m at e3
  generalize hmw' : workOf L g' j' % P.blocks = m' at e3
  have hst : st = st' := Fin.ext (by omega)
  have hyy : y = y' := by omega
  have hrk : ctaOf L g % 2 = ctaOf L g' % 2 := by omega
  have hmm : m = m' := by omega
  have hhh : hh = hh' := Fin.ext (by omega)
  have hxx : x = x' := by omega
  subst hst hyy hhh hxx
  have hww : workOf L g j = workOf L g' j' := work_eq e1 e2 (by rw [hmw, hmw', hmm])
  have hcl := clusterOf_lt hpre hgt
  have hcl' := clusterOf_lt hpre hgt'
  simp only [workOf, hG] at hww
  obtain ⟨rfl, hcc⟩ := Nat.digits_of_eq hcl hcl' (by rw [Nat.add_comm, hww, Nat.add_comm])
  rw [clusterOf_eq hpre, clusterOf_eq hpre] at hcc
  have hcta : ctaOf L g = ctaOf L g' := by omega
  subst hpc'
  rw [oSpec_cta hcta.symm] at hget' hsrc'
  refine ⟨rfl, rfl, rfl, ctaOf L g, st, j, _, oSpec P L g j st hh, st.isLt,
    ⟨⟨hgt, rfl, hwarp⟩, ⟨_, _, _, hget, hsrc⟩, harr⟩,
    ⟨⟨hgt', hcta.symm, hwarp'⟩, ⟨_, _, _, hget', hsrc'⟩, hcta ▸ harr'⟩, hget, hget'⟩

/-- **A ring copy reads outside O**: its source byte is a byte of its input, Q, K or V. -/
theorem load_outside (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : RingFacts L X) (has : AsyncFacts P L X) (hcp : RingCopies P L X) {i : EvId}
    {x y z : Nat} {a : Acc} {w : Bool} {l : Loc} (h : X.Intent (.async i (.read (.load x y z))) a w)
    (hc : a.Covers l) : ¬ Safety.InTensor P P.oBase P.sq l := by
  obtain ⟨g, k⟩ := i
  obtain ⟨-, s, addr, ⟨pc, hget⟩, hloc, hsz⟩ := h
  obtain ⟨b, c, hring, hm⟩ := has.copy_ring hget
  have hg := event_thread_lt hX hget
  obtain ⟨hfull, -⟩ := ht.issue hg hget hm hring
  have hsp := hcp.copy hg hget hm hfull
  have hw := has.copy_started hg hget hm hfull
  dsimp only at hsp hw
  rw [hsp] at hloc
  obtain ⟨hx, hy, hz⟩ := TensorCopy.readLoc_bounds hloc
  obtain ⟨h0, hR, hf, -⟩ := Rings.copyMap_geom (P := P) hfull
  set cnt := ((X.tr g).take k).countP (issuesTo (b.loc L c))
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
  obtain ⟨hbt, hhd, hr, hd, hrl⟩ := SmemElements.copy_readLoc hpre hfull _ hw hx' hy' hz'
  rw [hrl, Option.some.injEq] at hloc
  rw [← Rings.covers_one hc hsz, ← hloc]
  rintro ⟨-, h1, h2, h3⟩
  exact SmemElements.input_outside hpre hfull hbt hhd hr hd hz' ⟨h1, h2, h3⟩

/-- **Every access of a byte of O is a tensor store's slot write.** -/
theorem o_access (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : RingFacts L X) (htm : TmemFacts L X) (has : AsyncFacts P L X)
    (hcp : RingCopies P L X) (hout : OutputFacts L X) (ho : OlderFacts P L X) {ref : Ref}
    {a : Acc} {w : Bool} {l : Loc} (h : X.Intent ref a w) (hc : a.Covers l)
    (hl : Safety.InTensor P P.oBase P.sq l) :
    ∃ i x y z, ref = .async i (.write (.store x y z)) := by
  have hg : l.space = .global := hl.1
  have hsh : a.loc.space = .shared → False := fun hs => by
    rw [hc.1, hs] at hg
    cases hg
  rcases ref with ⟨g, k⟩ | ⟨i, p⟩
  · exact (hsh (ho.access_shared h)).elim
  cases p with
  | writeStore x y z => exact ⟨i, x, y, z, rfl⟩
  | mmaRead isB idx => exact (hsh (Execution.mmaFootprint_shared h.2.2)).elim
  | readStore x y k =>
    obtain ⟨-, s, addr, ⟨pc, hget⟩, hloc, -⟩ := h
    obtain ⟨-, st, -, hsrc⟩ := hout.store_tma (event_thread_lt hX hget) hget
    exact (hsh (hsrc.2.1 x y k a.loc hloc).1).elim
  | oldStore x y k =>
    obtain ⟨-, s, addr, ⟨pc, hget⟩, hred, -⟩ := h
    obtain ⟨-, st, -, hsrc⟩ := hout.store_tma (event_thread_lt hX hget) hget
    rw [hsrc.1] at hred
    cases hred
  | readLoad x y z => exact (load_outside hpre hX ht has hcp h hc hl).elim
  | writeLoad x y z =>
    obtain ⟨-, -, -, b, -, -, -, hreg⟩ := ht.write (g := i.1) (k := i.2) ⟨a, w, h, hc⟩
    rw [hreg.1] at hg
    cases hg
  | readPrefetch x y z =>
    obtain ⟨-, s, addr, ⟨pc, hget⟩, -⟩ := h
    exact (has.no_prefetch hget).elim
  | writeCta c =>
    obtain ⟨-, s, tg, ⟨pc, hci⟩, -⟩ := h
    exact (htm.no_clc hci).elim
  | readCopy =>
    rcases h.2 with ⟨s, ⟨pc, hbk⟩, -⟩ | ⟨pc, hpf⟩
    · exact (htm.no_bulk hbk).elim
    · exact (htm.no_prefetch hpf).elim
  | writeCopy =>
    obtain ⟨s, ⟨pc, hbk⟩, -⟩ := h.2
    exact (htm.no_bulk hbk).elim
  | writeElem j =>
    obtain ⟨s, ⟨pc, hbk⟩, -⟩ := h.2
    exact (htm.no_bulk hbk).elim
  | oldElem j =>
    obtain ⟨s, r, ⟨pc, hbk⟩, -⟩ := h.2
    exact (htm.no_bulk hbk).elim
  | _ => exact h.2.elim

/-- **O's conflicts are ordered but for identical-value write pairs**: every conflict on O is a
pair of the store warp's slot writes of one element, which write the same byte. -/
theorem outputOrdered (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : RingFacts L X) (htm : TmemFacts L X) (has : AsyncFacts P L X)
    (hcp : RingCopies P L X) (hout : OutputFacts L X) (hs : StoreFacts P L X)
    (ho : OlderFacts P L X) (hH : Output.OutputHandoff L X)
    (hsa : ∀ i p a w l, X.Intent (.async i p) a w → a.Covers l → InStaging L l →
      ∃ x y k, p = .read (.store x y k)) :
    ConflictsOrderedExcept L X (Safety.InTensor P P.oBase P.sq) := by
  intro e f a b l hcon ha hb hl hE
  exfalso
  obtain ⟨-, we, wf, he, hf, -, -⟩ := hcon
  obtain ⟨i, x, y, z, rfl⟩ := o_access hpre hX ht htm has hcp hout ho he ha hl
  obtain ⟨i', x', y', z', rfl⟩ := o_access hpre hX ht htm has hcp hout ho hf hb hl
  obtain ⟨rfl, rfl, rfl, c, st, jj, pc, s, hst, hri, hri', hgi, hgi'⟩ :=
    stores_same hpre hX hs he hf ha hb
  obtain rfl : we = true := he.1
  obtain rfl : wf = true := hf.1
  have hsz : ∀ {i : EvId} {x y z : Nat} {c : Acc} {w : Bool},
      X.Intent (.async i (.write (.store x y z))) c w → c.size = 1 := by
    rintro i x y z c w ⟨-, -, -, -, -, h⟩
    exact h
  refine hE ⟨he, hf, ⟨(Acc.loc_of_one ha (hsz he)).trans (Acc.loc_of_one hb (hsz hf)).symm,
    (hsz he).trans (hsz hf).symm⟩, fun bs bs' hw hw' => ?_⟩
  obtain ⟨o, -, v, ho1, -, -, hv, -, rfl, -⟩ := hw
  obtain ⟨o', -, v', ho1', -, -, hv', -, rfl, -⟩ := hw'
  rw [Output.item_bytes_eq hpre hX hout hH hsa hst hri hri' hgi hgi' ho1 ho1' hv hv']

/-! ### The loads' sources -/

/-- Each register of a softmax load has a source of its cell, with a written value. -/
theorem softLoads (h : Floats.LoadSources L X) : Safety.SoftLoadSources L X :=
  fun _ _ _ _ _ hh _ hld hj =>
    let ⟨src, value, hr, hw, _⟩ := h hh hld hj
    ⟨src, value, hr, hw⟩

/-- Each register of a correction load has a source of its cell, with a written value. -/
theorem corrLoads (h : Floats.LoadSources L X) : Safety.CorrLoadSources L X :=
  fun _ _ _ _ _ hh _ _ hld hj =>
    let ⟨src, value, hr, hw, _⟩ := h hh hld hj
    ⟨src, value, hr, hw⟩

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # `ResultGoal` from the value facts

This file sits at the top of the proof tree, outside the layer order: it discharges the value
premise of `result_goal_of` (`OutputValues`) with `Values.outputValues`, from the threads'
computations (`ValueFacts`) and the value links between the roles (`ScoreLoads`, `StatsReads`,
`PvChain`), collected per consistent complete execution in `ValueInputs`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Flow PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The premises of the output values, for one execution. -/
structure ValueInputs (P : Params) (L : Launch) (X : Execution) : Prop where
  facts : ValueFacts P L X
  scores : ScoreLoads P L X
  stats : StatsReads L X
  pv : PvChain P L X
  /-- Every Tensor Memory load returns single-precision floats. -/
  loads : Safety.LoadFloats L X
  /-- Every correction `ld.shared` returns the bytes of a single-precision float. -/
  statsReads : Safety.StatsFloats L X

/-- **`ResultGoal`** from the thread layer's exports (`ResultRemaining`) and the value premises
(`ValueInputs`). -/
theorem result_goal_of_values {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0)
    (hR : ResultRemaining P L mem0)
    (hv : ∀ X, Consistent L kernel asms mem0 X → Complete L X → ValueInputs P L X) :
    ResultGoal kernel asms L mem0 (Post P mem0) :=
  result_goal_of hpre hR fun X hX hd =>
    have hi := hv X hX hd
    Values.outputValues hpre hi.facts hi.scores hi.stats hi.pv hi.loads hi.statsReads

end

end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # `SafeGoal`

The root of the safety layer: every branch of `Unsafe` is dispatched to its theorem, from the
thread facts and the protocols' exports. `SafeRemaining` holds, per consistent execution, the
facts not yet proved (`SafeInputs`): the thread layer's exports (`ThreadInputs`: its `Interface`
structures and the few facts the safety files state for it) and the protocol premises not yet
discharged (`ProtocolPremises`), each to be replaced by the proof of its protocol.

Discharged from the protocols, given those inputs: the cluster barrier (`ClusterStart`), the
named barriers (`Safety.no_barMismatch`, `Stats.not_ctaBarFault`),
  the assumptions' undefined case (`Safety.no_assumption_ub`: none declares one), the
register requests (`Safety.no_reg_unsafe`), the CLC branch, the
tensor stores, the Tensor Memory allocator (`TmemAlloc.resource_ok`), the loaded registers'
sources (`Safety.tc_supported`, with the cover of the loads' cells: `Cover.softCover`,
`Cover.corrCover`) and the memory branches (`Safety.no_unalloc`, `no_race`,
`no_mixed`; the statistics words by `Stats.stats_ordered`, the staging buffers by
`Output.staging_ordered`, the output by `outputOrdered`; the bytes outside O without exemption,
for the progress layer, by `outside_ordered`), the TMA, tensor, tensor-allocation and
shared-lifetime branches (`SafeGlue`, with the barriers' first initializations `InitFirst.*`),
and the Tensor Core, undefined-behaviour and warp-divergence branches (`TcFacts`, `Safety.no_ub`,
`Safety.no_warpDivergent`). The aligned-instruction branch is checked class by class
(`Safety.no_tcMismatch`, `Safety.no_barDivergent`, `Safety.no_barExited`,
`ClusterStart.no_cluster_mismatch`, `no_setMaxReg_divergent`, `no_setMaxReg_exited`, and
`no_matrix`: the kernel has no warp matrix instruction). Decided on the code: every poll is a
canonical spin (`poll_spins`). Every named mbarrier has an initialization published to its user
(`no_mbarUninit`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- **The thread layer's exports**: the interface structures of the roles, and the facts the
safety files state of the threads' events. Each is proved by the thread layer. -/
structure ThreadInputs (P : Params) (L : Launch) (X : Execution) : Prop where
  cluster : ClusterFacts L X
  tmem : TmemFacts L X
  stats : StatsFacts L X
  output : OutputFacts L X
  rings : RingFacts L X
  score : ScoreFacts L X
  reg : Safety.RegFacts L X
  async : AsyncFacts P L X
  ringCopies : RingCopies P L X
  init : InitFacts L X
  oacc : OAccFacts L X
  tc : TcFacts L X
  thread : ThreadFacts L X
  route : RouteFacts L X
  pready : PReadyFacts L X
  p2 : P2Facts L X
  sfull : SFullFacts L X
  ofull : OFullFacts L X
  floats : FloatFacts L X
  tmemLife : TmemLifeFacts L X
  tcmma : TcMmaThreadFacts L X
  warp : WarpSyncFacts L X
  exit : ExitFacts P L X
  older : OlderFacts P L X
  store : StoreFacts P L X
  cover : CoverFacts L X
  /-- No operation names a spare barrier. -/
  spare : Faults.SpareUnused L X
  /-- No thread's write releases. -/
  noRelease : ∀ {e : EvId} {pc : Nat} {a : Acc} {bs : List Byte},
    X.get e = some ⟨pc, .wr a bs⟩ → a.release = false
  /-- A successful wait is in a canonical spin (DEP-CANONICAL-SPIN). -/
  spin : ∀ w pc m q acq sc, X.get w = some ⟨pc, .wait m q true acq sc⟩ →
    ∃ exit, kernel.CanonicalSpin pc exit
  /-- Barrier 2's `bar.arrive` is its thread's last event on barrier 2. -/
  bar2ArriveLast : Stats.Bar2ArriveLast X
  /-- The tensor stores' boxes start aligned. -/
  storeBoxes : Safety.StoreBoxes X
  /-- Every touched shared byte is in a region of a launched CTA. -/
  sharedPlaced : Safety.SharedPlaced L X
  /-- Every touched global byte is in a tensor. -/
  globalPlaced : Safety.GlobalPlaced P X
  /-- Every global write is of O. -/
  globalWrites : Safety.GlobalWrites P X
  /-- Every MMA operand read is in a ring region. -/
  mmaReads : MmaReadsRings L X

/-- **The protocol premises not yet proved**: each is a statement of one protocol's layer, to
be replaced by that protocol's theorem. -/
structure ProtocolPremises (L : Launch) (X : Execution) : Prop where
  /-- An MMA's operands read from shared memory are FP16 values. -/
  smemElements : TcMmaSources.SmemElements X

/-- The safety facts of one execution not yet proved. -/
structure SafeInputs (P : Params) (L : Launch) (X : Execution) : Prop where
  thread : ThreadInputs P L X
  protocol : ProtocolPremises L X

/-- The safety facts not yet proved, for every consistent execution. -/
@[expose] def SafeRemaining (P : Params) (L : Launch) (mem0 : Mem0) : Prop :=
  ∀ X, Consistent L kernel asms mem0 X → SafeInputs P L X

/-! ### Branches decided on the code and the register facts -/

section Static

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **Every poll of the kernel is the poll of a canonical spin**, whether or not it succeeds: it
fires from a listed poll of the code, which heads a wait loop (as `kernel_spins`). -/
theorem poll_spins (hX : Consistent L kernel asms mem0 X) {e : EvId} {pc : Nat} {m : Loc}
    {p : Nat} {ok acq : Bool} {sc : MbarScope}
    (he : X.get e = some ⟨pc, .wait m p ok acq sc⟩) : ∃ exit, kernel.CanonicalSpin pc exit := by
  rcases V5.Core.get_source hX he with ⟨f, hf⟩ | ⟨t, ins, o, -, hc, hf⟩
  · cases hf
  · by_cases hw : ∃ q b off par a s, ins.op = .mbarWait q b off par a s
    · obtain ⟨q, b, off, par, a, s, hop⟩ := hw
      exact V5.Domain.canonicalSpin_of_waitLoopPcs kernel_poll_pcs kernel_wait_loops hc hop
    · push Not at hw
      exact absurd rfl (Flow.fires_notWait (Flow.eventTmpl_notWait hw) hf m p ok acq sc)

/-- **The lanes of a warp make their register request at one position**: the request's
position is its warp's (`RegFacts.request`). -/
theorem no_setMaxReg_divergent (hX : Consistent L kernel asms mem0 X)
    (hr : Safety.RegFacts L X) : ¬ AlignedClass.setMaxReg.Divergent L kernel X := by
  intro hd
  obtain ⟨⟨g, i⟩, ⟨h, j⟩, pc, pc', inc, inc', n, n', inst, inst', hw, he, hf, -, hne⟩ :=
    (AlignedClass.divergent_setMaxReg_iff L).mp hd
  obtain ⟨-, hpc, -⟩ := hr.request (V5.Frame.lt_of_get hX he) he
  obtain ⟨-, hpc', -⟩ := hr.request (V5.Frame.lt_of_get hX hf) hf
  have hwarp : warpOf L g = warpOf L h := hw.2
  rw [hpc, hpc', hwarp] at hne
  exact hne rfl

/-- **No thread exits short of its warpgroup's register request**: every request is its
thread's first, and a thread exits after its own. -/
theorem no_setMaxReg_exited (hX : Consistent L kernel asms mem0 X) (hr : Safety.RegFacts L X) :
    ¬ AlignedClass.setMaxReg.Exited L kernel X := by
  intro hx
  obtain ⟨⟨g, i⟩, pc, inc, n, inst, hreq, h, j, pc', hh, -, hex, hle⟩ :=
    AlignedClass.exited_setMaxReg_old L hx
  obtain ⟨h0, -⟩ := hr.request (V5.Frame.lt_of_get hX hreq) hreq
  have h1 := hr.exit hh hex
  omega

/-- **A named mbarrier is initialized, and the initialization is published to its user**: the
mbarrier is a table barrier of the user's pair (`AsyncFacts.mbar_pair`), initialized by the
prologue (`InitFirst.init_exists`) and published through the cluster start
(`ClusterStart.init_published`). -/
theorem mbar_published (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hc : ClusterFacts L X) (ha : AsyncFacts P L X) (hi : InitFacts L X) {g j : Nat}
    {ev : Event} {m : Loc} (he : X.get (g, j) = some ev) (hk : ¬ PreKind ev.kind)
    (hub : ∀ f, ev.kind ≠ .ub f) (hu : X.UsesMbar (g, j) m) :
    ∃ i count, X.MbInit i m count ∧ InitPublished L X i (g, j) m := by
  obtain ⟨b, c, rfl, hcl⟩ := ha.mbar_pair hu
  obtain ⟨⟨g0, a0⟩, pci, n, hinit⟩ := InitFirst.init_exists hpre hX hc hi b he hk hub hcl.symm
  refine ⟨_, _, ⟨pci, hinit⟩, ?_⟩
  have hc0 : ctaOf L g0 = c := by
    obtain ⟨b', hm', -⟩ := hc.init_site (V5.Frame.lt_of_get hX hinit) hinit
    exact (FBar.loc_inj hm').2.symm
  exact ClusterStart.init_published hpre hX hc hinit he hk hub (by
    rw [clusterOf_eq hpre, clusterOf_eq hpre, hc0]
    exact hcl)

/-- **Every named mbarrier has an initialization published to its user**: arrivals and polls by
`mbar_published`, commits by `Safety.commit_target_published`, tensor loads by
`tensorLoadInit`; the kernel has no linear copy, `cp.async.mbarrier.arrive`, invalidation or
cancellation request. -/
theorem no_mbarUninit (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hc : ClusterFacts L X) (hr : RingFacts L X) (htm : TmemFacts L X) (ha : AsyncFacts P L X)
    (hcp : RingCopies P L X) (hi : InitFacts L X) (ht : TcFacts L X) : ¬ MbarUninit L X := by
  rintro ⟨⟨g, j⟩, m, hu, hni, hn⟩
  apply hn
  rcases hu with ⟨tx, count, rel, sc, pc, he⟩ | ⟨s, ⟨pc, he⟩, -⟩ | ⟨noinc, pc, he⟩ |
    ⟨s, rank, hcm, htg⟩ | ⟨pc, q, ok, acq, sc, he⟩ | ⟨pc, he⟩ | ⟨address, s, ⟨pc, he⟩, rfl⟩ |
    ⟨s, targets, c, ⟨pc, he⟩, -⟩ | ⟨count, pc, he⟩
  · exact mbar_published hpre hX hc ha hi he (by simp [PreKind]) (by simp)
      (.inl ⟨_, _, _, _, pc, he⟩)
  · exact (htm.no_bulk he).elim
  · exact (TmemFacts_no_arriveOn hX he).elim
  · exact Safety.commit_target_published hX ht (pairInit hpre hX ht hc) hcm htg
  · exact mbar_published hpre hX hc ha hi he (by simp [PreKind]) (by simp)
      (.inr (.inr (.inr (.inr (.inl ⟨pc, q, ok, acq, sc, he⟩)))))
  · exact (htm.no_inval he).elim
  · exact tensorLoadInit hpre hX hc hr ha hcp hi he
  · exact (htm.no_clc he).elim
  · exact (hni count ⟨pc, he⟩).elim

export PTX.Flow (NotMatrix widen_notMatrix ofExec_notMatrix eventTmpl_notMatrix
  fires_matrix_op)

theorem kernel_noMatrix : kernel.code.all (fun ins => !matrixOp ins.op) = true := by
  decide +kernel

/-- **The kernel performs no warp matrix instruction.** -/
theorem no_matrix_ev (hX : Consistent L kernel asms mem0 X) {e : EvId} {ev : Event}
    (he : X.get e = some ev) : isMatrix ev = false := by
  exact Flow.no_matrix_of_code hX kernel_noMatrix he

/-- No event of the kernel is a warp matrix event. -/
theorem no_matrix (hX : Consistent L kernel asms mem0 X) {e : EvId} {pc : Nat} {op : MatrixOp}
    {own : List (Option Byte)} {recv : List (Option Byte)}
    (he : X.get e = some ⟨pc, .matrix op own recv⟩) : False := by
  simpa [isMatrix] using no_matrix_ev hX he

end Static

/-- **The context of the MMA values** of a consistent execution, from the thread layer's exports
and the protocol premises: the routes and handoffs, the Tensor Memory lifetimes, the covers of
the loads' cells, guarded synchronization (every mbarrier record is fault-free) and the
statistics reads' floats. -/
theorem valueCtx_of {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X) (hi : ThreadInputs P L X)
    (hp : ProtocolPremises L X) : TcMmaSources.ValueCtx P L mem0 X :=
  have hsoft : Stats.SoftArrives L X := Stats.softArrives hpre hX hi.stats hi.older
  have hin := InitFirst.statsInit hpre hX hi.cluster hi.tmem hi.init hi.stats
  have hU := Stats.statsCredit hpre hX hi.stats hi.tmem hin hsoft hi.spin
  have hrc := routeCtx hpre hX hi.route hi.pready hi.p2 hi.sfull hi.ofull hi.stats hi.tmem
    hi.init hi.cluster hsoft hi.spin
  have hh := handoffs hrc hi.score
  have hother := otherFaultFree hrc hi.cluster hi.async hi.output hi.spare
  have hlt := tmemLifetime hpre hX hi.stats hi.score hi.oacc hi.tc hi.tmem hi.init hi.cluster
    hi.tmemLife hh.oFull
  have hsg : SyncGuarded L kernel X :=
    Progress.syncGuarded_of hX hi.rings (fun _ _ _ _ he => hi.noRelease he) hi.tmem
      fun _ _ hrm => Safety.record_fault_free hpre hX hi.cluster hi.rings hi.tmem hi.async
        (tableInit hpre hX hi.cluster hi.tmem hi.init hi.rings hi.async)
        (Rings.ring_fault_free hpre hX hi.rings hi.tmem
          (InitFirst.ringInit hpre hX hi.cluster hi.tmem hi.init hi.rings))
        (fun cta _ hrec => TmemAlloc.fault_free hpre hX hi.tmem
          (HsInitProof.hsInit hpre hX hi.cluster hi.tmem hi.init cta) hrec)
        hother hrm
  valueCtx hpre hX hi.score hi.oacc hi.tc hi.tcmma hi.p2 hh
    (mmaLive hpre hX hi.score hi.oacc hi.tc hi.tmem hlt.2.2.1) hp.smemElements hi.floats
    (Cover.corrCover hrc hi.score hi.oacc hi.tc hi.tcmma hi.cover hh.sFull hh.oFull)
    (tmemLive hpre hX hi.score hi.oacc hi.tc hi.tmem hlt.2.2.1 hlt.2.2.2) hsg
    (Cover.softCover hpre hi.score hi.tc hi.tcmma hi.cover hh.sFull)
    fun hh h8 h12 he hsl => Floats.stats_floats hpre hX hi.stats hi.floats hi.tmem hU hsoft
      (statsAsync hX hi.rings hi.output hi.tmem hi.mmaReads) hh h8 h12 he hsl

/-- **Every Tensor Memory load returns single-precision floats**, from the context of the MMA
values. -/
theorem loadFloats_of {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X) (hi : ThreadInputs P L X)
    (hp : ProtocolPremises L X) : Safety.LoadFloats L X :=
  have hV := valueCtx_of hpre hX hi hp
  have hv : ∀ {i : EvId} {d : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat},
      X.MmaIssue i d s acc mask → TcMma.CompletedValues L asms X i := TcMmaSources.mmaValues hV
  Safety.loadFloats hX hi.score hi.floats (Floats.loadSources hpre hX hi.score hi.oacc hV.pReady
    hV.p2Gate hV.sFull hV.oReady hV.softCover hV.corrCover hv hV.tmemLive)

/-- **Every correction `ld.shared` returns the bytes of a single-precision float.** -/
theorem statsFloats_of {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X) (hi : ThreadInputs P L X)
    (hp : ProtocolPremises L X) : Safety.StatsFloats L X :=
  have hsoft : Stats.SoftArrives L X := Stats.softArrives hpre hX hi.stats hi.older
  have hin := InitFirst.statsInit hpre hX hi.cluster hi.tmem hi.init hi.stats
  Safety.statsFloats hpre hX hi.stats hi.floats hi.tmem
    (Stats.statsCredit hpre hX hi.stats hi.tmem hin hsoft hi.spin) hsoft
    (statsAsync hX hi.rings hi.output hi.tmem hi.mmaReads)
    fun hg hw hld => TcMmaSources.softLoads_f32 (valueCtx_of hpre hX hi hp) hg hw hld

/-- **No consistent execution is unsafe**, given the facts not yet proved. -/
theorem safe_goal {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0)
    (hR : SafeRemaining P L mem0) : SafeGoal kernel asms L mem0 := by
  refine ⟨Safety.tc_group_uniform, fun X hX hu => ?_⟩
  obtain ⟨hi, hp⟩ := hR X hX
  have hsoft : Stats.SoftArrives L X := Stats.softArrives hpre hX hi.stats hi.older
  have hbo := baseOrdered' hpre hX hi.rings hi.output hi.tmem hi.mmaReads hi.stats hi.tmemLife
    hi.async hi.older
  have hbr : TmemAlloc.BaseRead L X := BaseWord.baseRead hpre hX hi.stats hi.tmem hi.tmemLife
    hi.async hi.older hi.rings hi.output hi.mmaReads hbo
  have hring := Rings.ring_ordered hpre hX hi.rings hi.tmem
    (InitFirst.ringInit hpre hX hi.cluster hi.tmem hi.init hi.rings) hi.ringCopies hi.output
    hi.older
  have hin := InitFirst.statsInit hpre hX hi.cluster hi.tmem hi.init hi.stats
  have hout := InitFirst.outputInit hpre hX hi.cluster hi.tmem hi.init hi.output
  have hU := Stats.statsCredit hpre hX hi.stats hi.tmem hin hsoft hi.spin
  have hH := Output.outputHandoff hpre hX hi.output hi.tmem hout hi.spin
  have hsa := stagingAsync hX hi.rings hi.output hi.tmem hi.mmaReads
  have hoo := outputOrdered hpre hX hi.rings hi.tmem hi.async hi.ringCopies hi.output hi.store
    hi.older hH hsa
  have hstats := Stats.stats_ordered hpre hX hi.stats hU
    (statsAsync hX hi.rings hi.output hi.tmem hi.mmaReads)
  have hstage := Output.staging_ordered hpre hX hi.output hH hsa
  have hres := TmemAlloc.resource_ok hpre hX hi.tmem hbr
  have hrc := routeCtx hpre hX hi.route hi.pready hi.p2 hi.sfull hi.ofull hi.stats hi.tmem
    hi.init hi.cluster hsoft hi.spin
  have hh := handoffs hrc hi.score
  have hother := otherFaultFree hrc hi.cluster hi.async hi.output hi.spare
  obtain ⟨hab, hpc, hmd, hwd⟩ := tmemLifetime hpre hX hi.stats hi.score hi.oacc hi.tc hi.tmem
    hi.init hi.cluster hi.tmemLife hh.oFull
  have hlive : TcMmaSources.MmaLive L X := mmaLive hpre hX hi.score hi.oacc hi.tc hi.tmem hmd
  have hcc : Floats.CorrCover L X :=
    Cover.corrCover hrc hi.score hi.oacc hi.tc hi.tcmma hi.cover hh.sFull hh.oFull
  have htl : Floats.TmemLive L X := tmemLive hpre hX hi.score hi.oacc hi.tc hi.tmem hmd hwd
  have hV := valueCtx_of hpre hX hi hp
  have hstf : Safety.StatsFloats L X :=
    Safety.statsFloats hpre hX hi.stats hi.floats hi.tmem hU hsoft
      (statsAsync hX hi.rings hi.output hi.tmem hi.mmaReads)
      fun hg hw hld => TcMmaSources.softLoads_f32 hV hg hw hld
  have hT := tcOrders hi.score hi.oacc hh.sFull hh.pReady hh.p2Gate hh.oReady
  have hv : ∀ {i : EvId} {d : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat},
      X.MmaIssue i d s acc mask → TcMma.CompletedValues L asms X i := TcMmaSources.mmaValues hV
  have hload : Floats.LoadSources L X := Floats.loadSources hpre hX hi.score hi.oacc hh.pReady
    hh.p2Gate hh.sFull
    hh.oReady (Cover.softCover hpre hi.score hi.tc hi.tcmma hi.cover hh.sFull)
    hcc hv htl
  rcases hu with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h
  · exact Safety.no_ub hX hi.tc (baseZero hpre hX hi.tmem hbr)
      (Safety.loadFloats hX hi.score hi.floats hload)
      hstf
      (Safety.shflUniform hX hi.floats) h
  · exact Safety.no_unalloc hpre hi.sharedPlaced hi.globalPlaced
      (Safety.mbar_allocated hpre hX hi.async) h
  · exact Safety.no_race hi.sharedPlaced hbo hstats hstage (hring.mono fun _ => q_rings)
      (hring.mono fun _ => kv_rings) hi.globalWrites hoo h
  · exact Safety.no_mixed hi.sharedPlaced hbo hstats hstage (hring.mono fun _ => q_rings)
      (hring.mono fun _ => kv_rings) hi.globalWrites hoo h
  · exact Safety.no_barMismatch hi.stats h
  · exact tmaSafe hpre hX hi.cluster hi.rings hi.tmem hi.async hi.init hi.sharedPlaced
      hother h
  · refine h (TcMma.sourceSafe_iff.mpr
      ⟨Safety.tc_supported hi.score (softLoads hload) (corrLoads hload), ?_⟩)
    exact Safety.sources_acc_a (TcMmaSources.accSources hV)
      (aSources hpre hi.score hi.oacc hi.tc hh.pReady hh.p2Gate hh.sFull
        (TcMmaSources.pvAStoresAt hpre hX hi.score hi.tc hi.tcmma hi.p2 hh.pReady hh.p2Handoff
          hlive))
  · exact Safety.no_assumption_ub h
  · obtain ⟨htcd, htcx⟩ := Safety.no_tcMismatch hi.thread hX hi.warp
    obtain ⟨hcld, hclx⟩ := ClusterStart.no_cluster_mismatch hX hi.cluster
    rcases (alignedMismatch_iff L).mp h with (h | h) | (h | h) | (h | h) | (h | h) | (h | h)
    · exact htcd h
    · exact htcx h
    · exact Safety.no_barDivergent hi.stats h
    · exact Safety.no_barExited hX hi.stats h
    · exact hcld h
    · exact hclx h
    · exact no_setMaxReg_divergent hX hi.reg h
    · exact no_setMaxReg_exited hX hi.reg h
    · obtain ⟨g, i, pc, op, own, recv, n, hget, -⟩ := AlignedClass.divergent_matrix_old L h
      exact no_matrix hX hget
    · obtain ⟨g, i, pc, op, own, recv, n, hget, -⟩ := AlignedClass.exited_matrix_old L h
      exact no_matrix hX hget
  · exact lifetimeSafe' hpre hX hi.rings hi.ringCopies hi.tmem hi.score hi.stats hi.output
      hi.cluster hi.async hi.init hi.exit hi.ofull hi.sfull hh
      (Lifetime.selectedPerformed hX) hi.spin h
  · exact Safety.no_clcUnsafe hi.tmem h
  · exact tensorSafe hpre hX hi.rings hi.async hi.ringCopies h
  · exact Safety.no_tensorStoreUnsafe hX hi.output hi.tmem h
  · exact tensorAllocSafe hpre hX hi.rings hi.ringCopies hi.async h
  · exact hres.1 h
  · exact hres.2 h
  · obtain ⟨e, pc, m, q, ok, acq, sc, he, hns, -⟩ := h
    exact hns (poll_spins hX he)
  · exact Safety.no_access_unsafe hpre hX hi.score hi.oacc hi.tc hi.tmem hab hpc hmd hwd h
  · exact Safety.no_commit_unsafe hpre hX hi.tc h
  · exact Safety.no_writes_unsafe hpre hi.score hi.oacc hT h
  · exact Safety.no_instruction_unsafe hi.score hi.tc hi.tcmma hv h
  · exact Safety.no_reads_unsafe hi.score hi.oacc hi.tc hT
      (fun hw hx hthr hlt => TcMmaSources.scoreDonePv hpre hi.score hi.tc hi.route hh.sFull
        hh.pReady hw hx hthr hlt) h
  · exact Safety.no_reg_unsafe hpre hX hi.reg h.unsafe
  · exact Stats.not_ctaBarFault hpre hX hi.stats hU hi.bar2ArriveLast h
  · exact ClusterStart.no_cluster_fault hX hi.cluster h
  · exact Safety.no_warpDivergent (Safety.poll_synced hi.thread hX hi.warp) h
  · exact not_matrixUnsafe_of_none L (fun e ev he => no_matrix_ev hX he) h
  · exact no_mbarUninit hpre hX hi.cluster hi.rings hi.tmem hi.async hi.ringCopies hi.init
      hi.tc h

/-- **The conflicts outside O are ordered**, for every consistent execution, given the facts not
yet proved: each shared region by its protocol, and a global byte outside O has no writer. -/
theorem outside_ordered {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0)
    (hR : SafeRemaining P L mem0) :
    ∀ X, Consistent L kernel asms mem0 X →
      ConflictsOrdered L X fun l => ¬ Safety.InTensor P P.oBase P.sq l := by
  intro X hX
  obtain ⟨hi, -⟩ := hR X hX
  have hsoft : Stats.SoftArrives L X := Stats.softArrives hpre hX hi.stats hi.older
  have hbo := baseOrdered' hpre hX hi.rings hi.output hi.tmem hi.mmaReads hi.stats hi.tmemLife
    hi.async hi.older
  have hring := Rings.ring_ordered hpre hX hi.rings hi.tmem
    (InitFirst.ringInit hpre hX hi.cluster hi.tmem hi.init hi.rings) hi.ringCopies hi.output
    hi.older
  have hin := InitFirst.statsInit hpre hX hi.cluster hi.tmem hi.init hi.stats
  have hout := InitFirst.outputInit hpre hX hi.cluster hi.tmem hi.init hi.output
  have hU := Stats.statsCredit hpre hX hi.stats hi.tmem hin hsoft hi.spin
  have hH := Output.outputHandoff hpre hX hi.output hi.tmem hout hi.spin
  have hsa := stagingAsync hX hi.rings hi.output hi.tmem hi.mmaReads
  exact Safety.outside_ordered hi.sharedPlaced hbo
    (Stats.stats_ordered hpre hX hi.stats hU (statsAsync hX hi.rings hi.output hi.tmem hi.mmaReads))
    (Output.staging_ordered hpre hX hi.output hH hsa) (hring.mono fun _ => q_rings)
    (hring.mono fun _ => kv_rings) hi.globalWrites

end
end PTX.Kernels.FlashAttn4Fwd.Proof

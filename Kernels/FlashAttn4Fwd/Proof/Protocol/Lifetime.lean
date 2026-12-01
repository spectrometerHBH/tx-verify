-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Contracts
public import Kernels.FlashAttn4Fwd.Proof.Interface.Steps
public import Kernels.FlashAttn4Fwd.Proof.Interface.Thread
public import Kernels.FlashAttn4Fwd.Proof.Protocol.Handoffs
public import Kernels.FlashAttn4Fwd.Proof.Protocol.Sources
public import Kernels.FlashAttn4Fwd.Proof.Support
public import Kernels.FlashAttn4Fwd.Spec
public import Lemmas.Async.AsyncOrigins
public import Lemmas.Kernel.CommitNextExit
public import Lemmas.Kernel.ExitChain
public import Lemmas.Kernel.Goals
public import Lemmas.Order.GuardOrder
public import Lemmas.Protocol.GatedFaults
public import Lemmas.Protocol.MbarOneShot
public import Lemmas.Protocol.NamedBarMember
public import Lemmas.Protocol.NamedBarReleased
public import Lemmas.Protocol.ObjectSource
public import Lemmas.Protocol.PairTmaRing.Blocker
public import Lemmas.Protocol.PairTmaRing.CopyExists
public import Lemmas.Protocol.PairTmaRing.Decl
public import Lemmas.Protocol.PairTmaRing.Drain
public import Lemmas.Protocol.PairTmaRing.Faults
public import Lemmas.Protocol.PairTmaRing.Order
public import Lemmas.Protocol.PairTmaRing.Ordered
public import Lemmas.Protocol.PollIndex
public import Lemmas.Protocol.StagingHandoff
public import Lemmas.Protocol.UnitHandoff
public import Lemmas.Protocol.UnitItems
public import Lemmas.Tcgen05.TcExtend
public import Lemmas.V5.Frame

public section

/-! # The deallocation handshake

Before deallocating, each lane of warp 12 arrives once on the other CTA's handshake barrier
(`+320`, count 32) and waits at parity 0 on its own CTA's. The handshake barrier of CTA `cta` is
a one-phase barrier (`MbarOneShot.Hist`): its arrivals are the 32 lanes of warp 12 of the other
CTA of the pair (`hsArrivals`), one each, without transaction bytes; its polls are of parity 0
and nothing else operates on it (`TmemFacts`). So, with its initialization first (`HsInit`):

* no record of its history faults (`fault_free`);
* a successful wait of the CTA's warp 12 on it observes the arrival of every lane of the other
  CTA's warp 12 (`observes`): the hand-off that orders the other CTA's last events before this
  CTA's deallocation and exit.

`HsInit` is the barrier's initialization being its first record, without fault, and its only
one, with count 32 (`PairTmaRing.InitFirst`). The initialization does not happen before the
other CTA's arrivals: the start cluster barrier's arrival is relaxed and publishes it without
ordering it (`ClusterStart`). `InitFirst.deallocInit` proves `HsInit` from that publication
(`HsInitProof.hsInit`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.TmemAlloc
open PTX PTX.Proof AsyncCopy MBarrier PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The handshake barrier of CTA `cta`. -/
abbrev hsLoc (L : Launch) (cta : Nat) : Loc := FBar.loc L cta .dealloc

/-- Whether an event is an arrival on `m`. -/
@[expose] def arrivesOn (m : Loc) (e : Event) : Bool :=
  match e.kind with
  | .arrive m' .. => decide (m' = m)
  | _ => false

theorem arrivesOn_true {m : Loc} {e : Event} (h : arrivesOn m e = true) :
    ∃ pc tx c rel sc, e = ⟨pc, .arrive m tx c rel sc⟩ := by
  obtain ⟨pc, k⟩ := e
  cases k <;> simp only [arrivesOn, decide_eq_true_eq, Bool.false_eq_true] at h
  subst h
  exact ⟨pc, _, _, _, _, rfl⟩

/-- The index of thread `g`'s first arrival on `m` (its trace's length if none). -/
@[expose] def arriveIdx (X : Execution) (g : Nat) (m : Loc) : Nat := (X.tr g).findIdx (arrivesOn m)

/-- The arrivals the handshake barrier of CTA `cta` counts: lane `l` of warp 12 of the other CTA
of the pair, at its arrival, with no transaction bytes. -/
@[expose] def hsArrivals (L : Launch) (X : Execution) (cta : Nat) : List (Ref × Nat) :=
  (List.range 32).map fun l =>
    (.thread (lane0 L (pairCta cta) + l, arriveIdx X (lane0 L (pairCta cta) + l) (hsLoc L cta)),
      0)

/-- **The handshake barrier is initialized first**, once, with count 32. -/
abbrev HsInit (L : Launch) (X : Execution) (cta : Nat) : Prop :=
  PairTmaRing.InitFirst X (hsLoc L cta) 32

theorem pairCta_pairCta (c : Nat) : pairCta (pairCta c) = c := by
  unfold pairCta
  omega

theorem hsArrivals_length (cta : Nat) : (hsArrivals L X cta).length = 32 := by
  simp [hsArrivals]

theorem hsArrivals_bytes (cta : Nat) : ((hsArrivals L X cta).map Prod.snd).sum = 0 := by
  simp only [hsArrivals, List.map_map]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx
  rfl

/-- An arrival on a handshake barrier is its thread's first. -/
theorem arriveIdx_eq (hX : Consistent L kernel asms mem0 X) (ht : TmemFacts L X)
    {g j pc tx c cta : Nat} {rel : Bool} {sc : MbarScope}
    (he : X.get (g, j) = some ⟨pc, .arrive (hsLoc L cta) tx c rel sc⟩) :
    arriveIdx X g (hsLoc L cta) = j := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨-, -, -, -, huniq⟩ := ht.hs_arrive hg he rfl
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp he
  refine (List.findIdx_eq hlt).mpr ⟨?_, fun j' hj' => ?_⟩
  · rw [hget]
    simp [arrivesOn]
  · by_contra hp
    obtain ⟨pc', tx', c', rel', sc', hx⟩ := arrivesOn_true (Bool.not_eq_false _ ▸ hp)
    have h' : X.get (g, j') = some ⟨pc', .arrive (hsLoc L cta) tx' c' rel' sc'⟩ := by
      rw [← hx]
      exact List.getElem?_eq_getElem _
    have := huniq j' pc' tx' c' rel' sc' h'
    omega

/-- The event at a thread's handshake arrival index, if any, is an arrival on the barrier. -/
theorem get_arriveIdx {g : Nat} {m : Loc} {ev : Event}
    (he : X.get (g, arriveIdx X g m) = some ev) :
    ∃ pc tx c rel sc, ev = ⟨pc, .arrive m tx c rel sc⟩ := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp he
  have hp := List.findIdx_getElem (w := hlt)
  rw [← hget]
  exact arrivesOn_true hp

/-- A thread of warp 12 is a lane of its CTA's warp 12. -/
theorem lane_of_warp (hpre : Pre P L mem0) {g : Nat} (hw : warpOf L g = 12) :
    g = lane0 L (ctaOf L g) + g % 32 ∧ g % 32 < 32 := by
  unfold warpOf at hw
  unfold lane0 ctaOf
  rw [hpre.block] at hw ⊢
  have := Nat.div_add_mod g 512
  omega

/-- **The handshake barrier of CTA `cta` is a one-phase barrier** with the 32 arrivals of the
other CTA's warp 12. -/
theorem table (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X) (ht : TmemFacts L X)
    {cta : Nat} (hi : HsInit L X cta) :
    MbarOneShot.Hist X (hsLoc L cta) (hsArrivals L X cta) [] where
  count := by
    rw [hsArrivals_length]
    simp only [validCount, limit]
    decide
  bytes := by rw [hsArrivals_bytes]; exact Nat.zero_le _
  sizes := by simp [hsArrivals_bytes]
  nodup := by simp
  arrivals_nodup := by
    simp only [hsArrivals, List.map_map]
    refine List.nodup_range.map fun a b h => ?_
    simp only [Function.comp_apply, Ref.thread.injEq, Prod.mk.injEq] at h
    omega
  records r hr := by
    cases record_source hX.tma.2.2.1 hr with
    | init hid he ha =>
      left
      obtain ⟨r0, h0, ha0, -, hu⟩ := hi r hr
      have hr0 := hu r hr ⟨_, ha⟩
      subst hr0
      rw [ha0, hsArrivals_length]
    | inval _ he _ => exact (ht.no_inval he).elim
    | @arrive g j pc tx c rel sc hid he ha =>
      right; left
      have hg := V5.Frame.lt_of_get hX he
      obtain ⟨hw, hcta, rfl, rfl, -⟩ := ht.hs_arrive hg he rfl
      obtain ⟨hgl, hl⟩ := lane_of_warp hpre hw
      refine ⟨(.thread (g, j), 0), List.mem_map.mpr ⟨g % 32, List.mem_range.mpr hl, ?_⟩,
        hid, ha⟩
      have e1 : lane0 L (pairCta cta) + g % 32 = g := by
        rw [hcta, pairCta_pairCta]
        exact hgl.symm
      rw [e1, arriveIdx_eq hX ht he]
    | @wait g j pc p ok acq sc hid he ha =>
      right; right; right
      obtain ⟨-, -, rfl⟩ := ht.hs_wait (V5.Frame.lt_of_get hX he) he rfl
      exact ⟨_, ok, hid, ha⟩
    | tensor _ he hm _ => exact (ht.hs_tensor he hm).elim
    | increment _ he _ => exact (ht.no_arriveOn he).elim
    | arriveOn _ he _ _ _ => exact (ht.no_arriveOn he).elim
    | bulk _ he _ _ _ => exact (ht.no_bulk he).elim
    | commit _ he htg _ => exact (ht.hs_commit he htg).elim
    | clc _ he _ _ _ => exact (ht.no_clc he).elim
  arrive_record r hr a ha hid := by
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp ha
    cases record_source hX.tma.2.2.1 hr with
    | @arrive g j pc tx c rel sc hid' he ha' =>
      obtain ⟨-, -, rfl, rfl, -⟩ := ht.hs_arrive (V5.Frame.lt_of_get hX he) he rfl
      exact ha'
    | @init g j pc c hid' he _ | @inval g j pc hid' he _ | @wait g j pc _ _ _ _ hid' he _ =>
      rw [hid'] at hid
      simp only [Ref.thread.injEq, Prod.mk.injEq] at hid
      obtain ⟨rfl, rfl⟩ := hid
      obtain ⟨_, _, _, _, _, h⟩ := get_arriveIdx he
      cases h
    | tensor hid' _ _ _ => rw [hid'] at hid; cases hid
    | increment _ he _ => exact (ht.no_arriveOn he).elim
    | arriveOn _ he _ _ _ => exact (ht.no_arriveOn he).elim
    | bulk hid' _ _ _ _ => rw [hid'] at hid; cases hid
    | commit hid' _ _ _ => rw [hid'] at hid; cases hid
    | clc hid' _ _ _ _ => rw [hid'] at hid; cases hid
  init_first := by rw [hsArrivals_length]; exact hi
  copy_mbar c hc := by simp at hc
  no_inval v := fun ⟨_, he⟩ => ht.no_inval he

/-- No record of a handshake barrier's history faults. -/
theorem fault_free (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : TmemFacts L X) {cta : Nat} (hi : HsInit L X cta) {r : Record Ref}
    (hr : r ∈ X.objects (hsLoc L cta)) : r.fault = none :=
  (table hpre hX ht hi).fault_free hX hr

/-- **The handshake hands off**: a successful wait on CTA `cta`'s handshake barrier observes the
arrival of every lane `l` of the other CTA's warp 12. -/
theorem observes (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : TmemFacts L X) {cta : Nat} (hi : HsInit L X cta) {k : EvId}
    {pc : Nat} {acq : Bool} {ws : MbarScope}
    (he : X.get k = some ⟨pc, .wait (hsLoc L cta) 0 true acq ws⟩) {l : Nat} (hl : l < 32) :
    UpdateBeforeWait (X.objects (hsLoc L cta))
      (.thread (lane0 L (pairCta cta) + l,
        arriveIdx X (lane0 L (pairCta cta) + l) (hsLoc L cta))) (.thread k) :=
  (table hpre hX ht hi).observes_arrive hX
    (a := (.thread (lane0 L (pairCta cta) + l,
      arriveIdx X (lane0 L (pairCta cta) + l) (hsLoc L cta)), 0))
    (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩) he

end
end PTX.Kernels.FlashAttn4Fwd.Proof.TmemAlloc

/-! # The handshake barrier's initialization premise

`HsInit` (`TmemAlloc.HsInit`) is the handshake barrier's initialization being its first record,
without fault, and its only one, with count 32. It is `InitFirst.deallocInit`: the initialization
is published to every other record's issuer by the start cluster barrier
(OBJ-MBAR-INIT-PUBLICATION). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.HsInitProof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **The handshake barrier's initialization premise holds.** -/
theorem hsInit (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hc : ClusterFacts L X) (htm : TmemFacts L X) (hi : InitFacts L X) (cta : Nat) :
    TmemAlloc.HsInit L X cta :=
  InitFirst.deallocInit hpre hX hc htm hi cta

end
end PTX.Kernels.FlashAttn4Fwd.Proof.HsInitProof

/-! # A slot of the Q or KV ring as a pair TMA ring slot

The Q ring's stages and the KV ring's slots share one shape: a full barrier `b` (`FBar.isFull`)
of the pair's even CTA `2 c`, its partner empty barrier in each CTA `2 c + a`, the elected lane
of each CTA's loader as producer, the elected lane of the even CTA's MMA warp as the one
consumer, `b.copies` copies of `b.copyBytes` bytes per CTA and use. `slot L X c b` is that
`PairTmaRing.Slot` (this file serves both rings: `QRing` and `KvRing` instantiate it).

The producers and the consumer are the lead threads of their warps (`leadOf`): the thread of
the warp whose full-mask election returned its lane (`LeadAt`). Two such threads of one warp
are one (`leadOf_eq`, by the determinism of elections), so every arrival, copy and commit the
thread layer attributes to an elected lane is the slot's producer's or consumer's.

Both rings are declared as data (`decl`, `PairTmaRing.Decl`: the Q ring `qDecl` with two
stages, the KV ring `kvDecl` with six slots). Their thread-side events (`events`,
`PairTmaRing.Decl.Events`) follow from the ring facts (`RingFacts`), the absence of bulk copies,
cancellation requests and invalidations (`TmemFacts`) and one premise:

* **`RingInit`**: every ring barrier's history starts with its initialization (count 1), its
  only one. It follows from the initialization's publication by `fence.mbarrier_init` and the
  start cluster barrier (OBJ-MBAR-INIT-PUBLICATION); the table-wide proof is `InitFirst`'s.

The hypotheses of every slot follow from the declaration and its events by the library
(`PairTmaRing.Decl.hyp`, `hyp`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Flow PTX.Proof AsyncCopy MBarrier PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Rings

/-! ### The ring barriers -/

theorem isFull_ring {b : FBar} (h : b.isFull) : b.ring := by
  cases b <;> simp_all [FBar.isFull, FBar.ring]

theorem partner_ring {b : FBar} (h : b.isFull) : b.partner.ring := by
  cases b <;> simp_all [FBar.isFull, FBar.ring, FBar.partner]

theorem not_isEmpty {b : FBar} (h : b.isFull) : b.isEmpty = false := by
  cases b <;> simp_all [FBar.isFull, FBar.isEmpty]

theorem partner_not_isFull {b : FBar} (h : b.isFull) : b.partner.isFull = false := by
  cases b <;> simp_all [FBar.isFull, FBar.partner]

theorem partner_partner {b : FBar} (h : b.isFull) : b.partner.partner = b := by
  cases b <;> simp_all [FBar.isFull, FBar.partner]

theorem pollOffset_full {b : FBar} (h : b.isFull) : b.pollOffset = 0 := by
  cases b <;> simp_all [FBar.isFull, FBar.pollOffset]

theorem pollOffset_partner {b : FBar} (h : b.isFull) : b.partner.pollOffset = 1 := by
  cases b <;> simp_all [FBar.isFull, FBar.pollOffset, FBar.partner]

theorem copies_pos {b : FBar} (h : b.isFull) : 0 < b.copies := by
  cases b <;> simp_all [FBar.isFull, FBar.copies]
  split_ifs <;> omega

theorem copyBytes_pos {b : FBar} (h : b.isFull) : 0 < b.copyBytes := by
  cases b <;> simp_all [FBar.isFull, FBar.copyBytes]
  split_ifs <;> omega

theorem useBytes_le {b : FBar} (h : b.isFull) : 2 * b.useBytes ≤ MBarrier.limit := by
  cases b <;> simp_all [FBar.isFull, FBar.useBytes, FBar.copies, FBar.copyBytes,
    MBarrier.limit]

/-! ### The lead threads -/

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

open Classical in
/-- The lead thread of warp `w` of CTA `cta`: the thread of the warp an election returned the
lane of, when there is one (else its lane 0). -/
@[expose] def leadOf (L : Launch) (X : Execution) (cta w : Nat) : Nat :=
  if h : ∃ g, g < L.threads ∧ ctaOf L g = cta ∧ warpOf L g = w ∧ ∃ k, LeadAt L X g k then
    h.choose
  else cta * L.block + 32 * w

/-- Two elected threads of one warp are one thread. -/
theorem lead_unique (hX : Consistent L kernel asms mem0 X) {g h k k' : Nat}
    (hg : g < L.threads) (hh : h < L.threads) (hc : ctaOf L g = ctaOf L h)
    (hw : warpOf L g = warpOf L h) (hlg : LeadAt L X g k) (hlh : LeadAt L X h k') : g = h := by
  obtain ⟨j, -, pc, inst, he⟩ := hlg
  obtain ⟨j', -, pc', inst', he'⟩ := hlh
  exact selected_elect_thread_unique hX.elect he he' ⟨⟨hg, hh, hc⟩, hw⟩ rfl rfl

/-- **An elected thread is its warp's lead thread.** -/
theorem leadOf_eq (hX : Consistent L kernel asms mem0 X) {g k : Nat} (hg : g < L.threads)
    (hl : LeadAt L X g k) : leadOf L X (ctaOf L g) (warpOf L g) = g := by
  have hex : ∃ g', g' < L.threads ∧ ctaOf L g' = ctaOf L g ∧ warpOf L g' = warpOf L g ∧
      ∃ k, LeadAt L X g' k := ⟨g, hg, rfl, rfl, k, hl⟩
  simp only [leadOf, hex, dite_true]
  obtain ⟨h1, h2, h3, k', h4⟩ := hex.choose_spec
  exact lead_unique hX h1 hg h2 h3 h4 hl

/-- The lead thread of a warp of a CTA is in that CTA and warp. -/
theorem leadOf_place (hpre : Pre P L mem0) {cta w : Nat} (hw : w < 16) :
    ctaOf L (leadOf L X cta w) = cta ∧ warpOf L (leadOf L X cta w) = w := by
  unfold leadOf
  split
  · rename_i h
    obtain ⟨-, h2, h3, -⟩ := h.choose_spec
    exact ⟨h2, h3⟩
  · have hb := hpre.block
    unfold ctaOf warpOf
    rw [hb]
    constructor <;> omega

/-! ### The slot -/

/-- **Slot `b` of pair `c`** (`b` a full barrier of the Q or KV ring) as a pair TMA ring slot. -/
@[expose] def slot (L : Launch) (X : Execution) (c : Nat) (b : FBar) : PairTmaRing.Slot 1 where
  full := b.loc L (2 * c)
  empty a := b.partner.loc L (2 * c + a.val)
  prod a := leadOf L X (2 * c + a.val) 14
  cons _ := leadOf L X (2 * c) 12
  n := b.copies
  bytes := b.copyBytes

/-- **The initialization premise**: the history of each ring barrier starts with its only
initialization, without fault, with the barrier's count. -/
@[expose] def RingInit (L : Launch) (X : Execution) : Prop :=
  ∀ cta (b : FBar), b.ring → PairTmaRing.InitFirst X (b.loc L cta) 1

theorem ctaOf_lead (hpre : Pre P L mem0) {c : Nat} (a : Fin 2) :
    ctaOf L ((slot L X c b).prod a) = 2 * c + a.val :=
  (leadOf_place hpre (by decide)).1

theorem ctaOf_cons (hpre : Pre P L mem0) {c : Nat} (i : Fin 1) :
    ctaOf L ((slot L X c b).cons i) = 2 * c :=
  (leadOf_place hpre (by decide)).1

variable {b : FBar} {c : Nat}

/-- An arrival on the slot's full barrier is producer 0's, within its budget. -/
theorem full_arrive (hX : Consistent L kernel asms mem0 X)
    (ht : RingFacts L X) (hb : b.isFull) {g j pc tx cnt : Nat} {rel : Bool} {sc : MbarScope}
    (he : X.get (g, j) = some ⟨pc, .arrive (b.loc L (2 * c)) tx cnt rel sc⟩) :
    g = (slot L X c b).prod 0 ∧ tx = b.useBytes ∧ cnt = 1 ∧
      arrivals (b.loc L (2 * c)) ((X.tr g).take j) + 1 ≤
        okPolls (b.partner.loc L (2 * c)) ((X.tr g).take j) := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨-, hc, -, hw, hl, htx, hcnt, hbud⟩ := ht.arrive hg he (isFull_ring hb)
  have h := leadOf_eq hX hg hl
  rw [hw, ← hc] at h
  exact ⟨h.symm, htx, hcnt, hbud⟩

/-- A copy completing on the slot's full barrier is producer `a`'s, of the slot's copy bytes,
within its budget. -/
theorem full_issue (hX : Consistent L kernel asms mem0 X)
    (ht : RingFacts L X) (hb : b.isFull) {g k pc al : Nat} {sp : TensorCopy.Spec}
    (he : X.get (g, k) = some ⟨pc, .tensorIssue al sp⟩) (hm : sp.mbar = b.loc L (2 * c)) :
    ∃ a : Fin 2, g = (slot L X c b).prod a ∧ ctaOf L g = 2 * c + a.val ∧
      TensorTransfer.bytes sp.descriptor = b.copyBytes ∧
      ((X.tr g).take k).countP (issuesTo (b.loc L (2 * c))) + 1 ≤
        b.copies * okPolls (b.partner.loc L (ctaOf L g)) ((X.tr g).take k) := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨-, hc, hw, hl, hby, hbud⟩ := ht.issue hg he hm (isFull_ring hb)
  unfold pairBase at hc
  have h := leadOf_eq hX hg hl
  rw [hw] at h
  refine ⟨⟨ctaOf L g % 2, Nat.mod_lt _ (by decide)⟩, ?_, by simp only; omega, hby, hbud⟩
  simp only [slot]
  rw [show 2 * c + ctaOf L g % 2 = ctaOf L g by omega, h]

/-- A commit notifying the slot's empty barrier of CTA `2 c + a` is the consumer's, at rank `a`,
to the leader's empty barrier, within its budget. -/
theorem empty_commit (hX : Consistent L kernel asms mem0 X)
    (ht : RingFacts L X) (hb : b.isFull) {a : Fin 2} {g j pc : Nat} {sp : TcCommit.Spec}
    {r : Fin 16} (he : X.get (g, j) = some ⟨pc, .tc (.commit sp)⟩)
    (htg : TcCommit.target sp r = some (b.partner.loc L (2 * c + a.val))) :
    g = (slot L X c b).cons 0 ∧ r = PairTmaRing.rankOf a ∧ sp.mbar = b.partner.loc L (2 * c) ∧
      ((X.tr g).take j).countP (commitsTo sp.mbar) + 1 ≤
        okPolls (b.loc L (2 * c)) ((X.tr g).take j) := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨-, hw, hev, hl, hmb, hcb, hcs, hbud⟩ := ht.commit hg he htg (partner_ring hb)
  have ht' := htg
  simp only [TcCommit.target] at ht'
  split_ifs at ht' with hr
  simp only [Option.some.injEq, FBar.loc, Loc.mk.injEq, true_and] at ht'
  have hr1 := hr.1
  have hcta : ctaOf L g = 2 * c := by have := a.isLt; omega
  have hra : r = PairTmaRing.rankOf a := by
    apply Fin.ext; simp only [PairTmaRing.rankOf]; omega
  have h := leadOf_eq hX hg hl
  rw [hw, hcta] at h
  rw [partner_partner hb, hcta] at hbud
  rw [hcta] at hmb
  exact ⟨h.symm, hra, hmb, hbud⟩

/-! ### The rings as declared data -/

/-- **The ring of pair `c` whose slot `s` has full barrier `fullOf s`**, as a declared pair TMA
ring: the Q ring (`qDecl`, two stages) or the KV ring (`kvDecl`, six slots). Its slot `s` is
`slot L X c (fullOf s)`. -/
@[expose] def decl (L : Launch) (X : Execution) (c : Nat) {n : Nat} (fullOf : Fin n → FBar) :
    PairTmaRing.Decl 1 where
  depth := n
  full s := (fullOf s).loc L (2 * c)
  empty s a := (fullOf s).partner.loc L (2 * c + a.val)
  prod a := leadOf L X (2 * c + a.val) 14
  cons _ := leadOf L X (2 * c) 12
  copies s := (fullOf s).copies
  bytes s := (fullOf s).copyBytes

/-- The Q ring of pair `c`: stage `st` has full barrier `qFull st`. -/
abbrev qDecl (L : Launch) (X : Execution) (c : Nat) : PairTmaRing.Decl 1 := decl L X c FBar.qFull

/-- The KV ring of pair `c`: slot `s` has full barrier `kvFull s`. -/
abbrev kvDecl (L : Launch) (X : Execution) (c : Nat) : PairTmaRing.Decl 1 :=
  decl L X c FBar.kvFull

/-- **The thread-side events of a ring of pair `c`**, from the ring facts (`RingFacts`), the
absence of linear copies, cancellation requests and invalidations (`TmemFacts`) and the
initialization premise (`RingInit`). -/
theorem events (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X) (ht : RingFacts L X)
    (htm : TmemFacts L X) (hinit : RingInit L X) {n : Nat} {fullOf : Fin n → FBar}
    (hf : ∀ s, (fullOf s).isFull) (c : Nat) : (decl L X c fullOf).Events L kernel asms X where
  copies_pos s := copies_pos (hf s)
  bytes_pos s := copyBytes_pos (hf s)
  nc_pos := Nat.one_pos
  tx_le s := useBytes_le (hf s)
  prod_inj a a' h := by
    have h1 := ctaOf_lead (X := X) (b := .kvFull 0) (c := c) hpre a
    have h2 := ctaOf_lead (X := X) (b := .kvFull 0) (c := c) hpre a'
    change leadOf L X (2 * c + a.val) 14 = leadOf L X (2 * c + a'.val) 14 at h
    simp only [slot] at h1 h2
    rw [h] at h1
    exact Fin.ext (by omega)
  cons_inj a a' _ := Subsingleton.elim a a'
  arrive s _ _ _ _ _ _ _ he := by
    obtain ⟨rfl, htx, rfl, hbud⟩ := full_arrive hX ht (hf s) he
    exact ⟨rfl, htx, rfl, hbud⟩
  arrive_empty s a _ _ _ _ _ _ _ he := by
    have := (ht.arrive (V5.Frame.lt_of_get hX he) he (partner_ring (hf s))).1
    rw [partner_not_isFull (hf s)] at this
    cases this
  issue s _ _ _ _ _ he hm := by
    obtain ⟨a, rfl, hcta, hby, hbud⟩ := full_issue hX ht (hf s) he hm
    refine ⟨a, rfl, hby, ?_⟩
    rw [hcta] at hbud
    exact hbud
  issue_empty s a _ _ _ _ _ he hm := by
    have := (ht.issue (V5.Frame.lt_of_get hX he) he hm (partner_ring (hf s))).1
    rw [partner_not_isFull (hf s)] at this
    cases this
  commit s a _ _ _ _ _ he htg := by
    obtain ⟨rfl, hr, hmb, hbud⟩ := empty_commit hX ht (hf s) he htg
    exact ⟨0, rfl, hr, hmb, hbud⟩
  commit_full s _ _ _ _ _ he htg := by
    have := (ht.commit (V5.Frame.lt_of_get hX he) he htg (isFull_ring (hf s))).1
    rw [not_isEmpty (hf s)] at this
    cases this
  no_bulk := htm.no_bulk
  no_arriveOn := htm.no_arriveOn
  no_clc := htm.no_clc
  no_inval := htm.no_inval
  full_init s := hinit _ _ (isFull_ring (hf s))
  empty_init s a := hinit _ _ (partner_ring (hf s))
  full_parity s _ _ _ _ _ _ he := by
    have := (ht.poll (V5.Frame.lt_of_get hX he) he (isFull_ring (hf s))).2.2.2.1
    rw [pollOffset_full (hf s)] at this
    exact this
  empty_parity s _ _ _ _ _ _ _ he := by
    have := (ht.poll (V5.Frame.lt_of_get hX he) he (partner_ring (hf s))).2.2.2.1
    rw [pollOffset_partner (hf s)] at this
    exact this
  spins := by
    intro w pc m q acq sc he
    obtain ⟨g, k⟩ := w
    exact ht.spins (V5.Frame.lt_of_get hX he) he
  full_acq s _ _ _ _ _ _ he := (ht.poll (Frame.lt_of_get hX he) he (isFull_ring (hf s))).2.2.2.2 rfl
  empty_acq s _ _ _ _ _ _ _ he :=
    (ht.poll (V5.Frame.lt_of_get hX he) he (partner_ring (hf s))).2.2.2.2 rfl
  cluster a i := by
    have h1 := clusterOf_eq hpre ((slot L X c (.kvFull 0)).prod a)
    have h2 := clusterOf_eq hpre ((slot L X c (.kvFull 0)).cons i)
    rw [ctaOf_lead hpre a] at h1
    rw [ctaOf_cons hpre i] at h2
    simp only [clusterOf, ctaOf] at h1 h2
    change L.clusterOfCta (leadOf L X (2 * c + a.val) 14 / L.block) =
      L.clusterOfCta (leadOf L X (2 * c) 12 / L.block)
    simp only [slot] at h1 h2
    rw [h1, h2]
    omega

/-- **The hypotheses of slot `b` of pair `c`**: those of the slot of the Q or KV ring
declaration (`PairTmaRing.Decl.hyp`). -/
theorem hyp (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X) (ht : RingFacts L X)
    (htm : TmemFacts L X) (hinit : RingInit L X) (hb : b.isFull) (c : Nat) :
    PairTmaRing.Hyp L kernel asms X (slot L X c b) := by
  cases b with
  | qFull st => exact (qDecl L X c).hyp hX (events hpre hX ht htm hinit (fun _ => rfl) c) st
  | kvFull s => exact (kvDecl L X c).hyp hX (events hpre hX ht htm hinit (fun _ => rfl) c) s
  | _ => cases hb

end Rings

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The facts of a Q or KV ring slot

The generic facts of a slot of either ring (`Rings.slot L X c b`, `b` a full barrier), from the
pair TMA ring library under `hyp`; `QRing` and `KvRing` state them per stage and slot.

* **Fault freedom** (`ring_fault_free`): every record of every ring barrier of every CTA is
  fault-free, the drain's arrival on `qFull 1` without copies included. The even CTA's barriers
  are a slot's; the odd CTA's full barriers have no record but their initialization.
* **Bytes ordered** (`bytes_ordered`, `modelCausality_ordered`): a copy and an MMA read of one byte
  of a ring region are of one slot; numbering the copy by its use (`copyUse`: its thread's earlier
  copies on the slot over the copies per use) and the read by its use (`readUse`: its thread's
  earlier commits to the slot), the copy precedes the read when its use is at most the read's, and
  follows it otherwise.
* **Blockers** (`empty_blocked`, `full_blocked`): a producer whose empty barrier ends in the
  phase its next poll does not find has one use outstanding, and the consumer notified exactly
  that phase; the full barrier's last phase awaits the leader's arrival or a copy.
* **The drain** (`drain_unobserved`): after a producer's drain (`RingFacts.drain`) the consumer
  completed no poll of the full barrier for the use the drain released, so the drain's arrival
  on `qFull 1` without copies leaves an unobserved phase; so the producer's drain poll, its last
  successful poll of its empty barrier, has every notification of the barrier before its record
  (`drain_observes`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Flow PTX.Proof AsyncCopy MBarrier PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Rings

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-! ### Regions -/

/-- The regions of two full barriers of the rings meet only when they are one region. -/
theorem region_inj {b b' : FBar} {c c' : Nat} {l : Loc} (hb : b.isFull) (hb' : b'.isFull)
    (h : InRegion L c b l) (h' : InRegion L c' b' l) : b = b' ∧ c = c' := by
  obtain ⟨-, hc, h1, h2⟩ := h
  obtain ⟨-, hc', h1', h2'⟩ := h'
  refine ⟨?_, hc.symm.trans hc'⟩
  cases b <;> cases b' <;> simp_all [FBar.isFull, FBar.regionOff, FBar.regionSize] <;> omega

/-! ### Fault freedom -/

theorem isFull_or_isEmpty {b : FBar} (h : b.ring) : b.isFull ∨ b.isEmpty := by
  cases b <;> simp_all [FBar.ring, FBar.isFull, FBar.isEmpty]

theorem partner_isFull {b : FBar} (h : b.isEmpty) : b.partner.isFull := by
  cases b <;> simp_all [FBar.isEmpty, FBar.isFull, FBar.partner]

theorem partner_partner' {b : FBar} (h : b.isEmpty) : b.partner.partner = b := by
  cases b <;> simp_all [FBar.isEmpty, FBar.partner]

/-- The odd CTA's full barriers have no record but their initialization. -/
theorem odd_full_init (hX : Consistent L kernel asms mem0 X) (ht : RingFacts L X)
    (htm : TmemFacts L X) {b : FBar} (hb : b.isFull) {cta : Nat} (hodd : cta % 2 = 1)
    {r : Record Ref} (hr : r ∈ X.objects (b.loc L cta)) : ∃ n, r.action = .init n := by
  cases record_source hX.tma.2.2.1 hr with
  | init _ _ ha => exact ⟨_, ha⟩
  | inval _ he _ => exact absurd he htm.no_inval
  | wait _ he _ =>
    obtain ⟨hc, h1, -⟩ := ht.poll (V5.Frame.lt_of_get hX he) he (isFull_ring hb)
    have := (h1 hb).2
    omega
  | arrive _ he _ =>
    obtain ⟨-, hc, h0, -⟩ := ht.arrive (V5.Frame.lt_of_get hX he) he (isFull_ring hb)
    omega
  | tensor _ he hm _ =>
    obtain ⟨-, hc, -⟩ := ht.issue (V5.Frame.lt_of_get hX he) he hm (isFull_ring hb)
    unfold pairBase at hc
    omega
  | increment _ he _ => exact absurd he htm.no_arriveOn
  | arriveOn _ he _ _ _ => exact absurd he htm.no_arriveOn
  | bulk _ he _ _ _ => exact absurd he htm.no_bulk
  | commit _ he htg _ =>
    have := (ht.commit (V5.Frame.lt_of_get hX he) he htg (isFull_ring hb)).1
    rw [not_isEmpty hb] at this
    cases this
  | clc _ he _ _ _ => exact absurd he htm.no_clc

/-- **Every record of every ring barrier is fault-free.** -/
theorem ring_fault_free (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : RingFacts L X) (htm : TmemFacts L X) (hinit : RingInit L X) {b : FBar} (hb : b.ring)
    (cta : Nat) {r : Record Ref} (hr : r ∈ X.objects (b.loc L cta)) : r.fault = none := by
  rcases isFull_or_isEmpty hb with hf | he
  · by_cases hodd : cta % 2 = 1
    · obtain ⟨n, ha⟩ := odd_full_init hX ht htm hf hodd hr
      obtain ⟨r0, -, -, hf0, hu⟩ := hinit cta b hb r hr
      rw [hu r hr ⟨n, ha⟩]
      exact hf0
    · have hc : cta = 2 * (cta / 2) := by omega
      have H := hyp hpre hX ht htm hinit hf (cta / 2)
      rw [hc] at hr
      exact PairTmaRing.fault_free hX H (.inl rfl) hr
  · have H := hyp hpre hX ht htm hinit (partner_isFull he) (cta / 2)
    have hm : b.loc L cta = (slot L X (cta / 2) b.partner).empty
        ⟨cta % 2, Nat.mod_lt _ (by decide)⟩ := by
      simp only [slot, partner_partner' he]
      congr 1
      omega
    rw [hm] at hr
    exact PairTmaRing.fault_free hX H (.inr ⟨_, rfl⟩) hr

/-! ### Bytes ordered -/

/-- The use of copy `i` on slot `b` of pair `c`: its thread's earlier copies on the slot over the
copies per use. -/
@[expose] def copyUse (L : Launch) (X : Execution) (c : Nat) (b : FBar) (i : EvId) : Nat :=
  ((X.tr i.1).take i.2).countP (issuesTo (b.loc L (2 * c))) / b.copies

/-- The use of MMA `i` reading slot `b` of pair `c`: its thread's earlier commits to the slot. -/
@[expose] def readUse (L : Launch) (X : Execution) (c : Nat) (b : FBar) (i : EvId) : Nat :=
  ((X.tr i.1).take i.2).countP (commitsTo (b.partner.loc L (2 * c)))

/-- A `cta_group::2` MMA or copy is a Tensor Core asynchronous operation. -/
theorem tcAsync_of_pairTc {i : EvId} (h : PairTc X i) : X.TcAsync i :=
  h.elim (fun ⟨d, s, a, m, hm, _⟩ => .inl ⟨d, s, a, m, hm⟩) fun ⟨c, hc, _⟩ => .inr (.inl ⟨c, hc⟩)

theorem lt_of_pairTc (hX : Consistent L kernel asms mem0 X) {i : EvId} (h : PairTc X i) :
    i.1 < L.threads := by
  obtain ⟨g, k⟩ := i
  rcases h with ⟨d, sp, ac, mk, ⟨pc, he⟩, -⟩ | ⟨c, ⟨pc, he⟩, -⟩ <;>
    exact V5.Frame.lt_of_get hX he

/-- A copy writing a byte of slot `b`'s region in CTA `cta` is a producer's copy on the slot of
pair `cta / 2`. -/
theorem write_slot (ht : RingFacts L X) {b : FBar}
    (hb : b.isFull) {cta gl kl x y z : Nat} {l : Loc} (hl : InRegion L cta b l)
    (hw : AsyncCovers X (gl, kl) (.write (.load x y z)) l) :
    ∃ pc al sp, X.get (gl, kl) = some ⟨pc, .tensorIssue al sp⟩ ∧
      sp.mbar = b.loc L (2 * (cta / 2)) ∧ ctaOf L gl = cta := by
  obtain ⟨pc, al, sp, b', he, hb', hm, hl'⟩ := ht.write hw
  obtain ⟨rfl, hc⟩ := region_inj hb' hb hl' hl
  refine ⟨pc, al, sp, he, ?_, hc⟩
  rw [hm, pairBase, hc]

/-- An MMA reading a byte of slot `b`'s region in CTA `cta` is the consumer of the slot of pair
`cta / 2`. -/
theorem read_slot (hX : Consistent L kernel asms mem0 X) (ht : RingFacts L X) {b : FBar}
    (hb : b.isFull) {cta gm km idx : Nat} {isB : Bool} {l : Loc} (hl : InRegion L cta b l)
    (hr : AsyncCovers X (gm, km) (.mmaRead isB idx) l) :
    PairTc X (gm, km) ∧ gm = (slot L X (cta / 2) b).cons 0 ∧
      readUse L X (cta / 2) b (gm, km) + 1 ≤
        okPolls (b.loc L (2 * (cta / 2))) ((X.tr gm).take km) := by
  obtain ⟨hT, hw, hc, hlead, hbud⟩ := ht.read hr hb hl
  have hg := lt_of_pairTc hX hT
  have h := leadOf_eq hX hg hlead
  rw [hw, hc] at h
  rw [hc] at hbud
  exact ⟨hT, h.symm, hbud⟩

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X) (ht : RingFacts L X)
    (htm : TmemFacts L X) (hinit : RingInit L X) {b : FBar}
include hpre hX ht htm hinit

/-- **A copy and an MMA read of one ring byte are ordered by their uses**: the copy precedes
the read when its use is at most the read's, and follows it otherwise. -/
theorem bytes_ordered (hb : b.isFull) {cta gl kl gm km x y z idx : Nat} {isB : Bool} {l : Loc}
    (hl : InRegion L cta b l) (hw : AsyncCovers X (gl, kl) (.write (.load x y z)) l)
    (hr : AsyncCovers X (gm, km) (.mmaRead isB idx) l) :
    (copyUse L X (cta / 2) b (gl, kl) ≤ readUse L X (cta / 2) b (gm, km) →
      AsyncBefore L X l ((gl, kl), .write (.load x y z)) ((gm, km), .mmaRead isB idx)) ∧
    (readUse L X (cta / 2) b (gm, km) < copyUse L X (cta / 2) b (gl, kl) →
      AsyncBefore L X l ((gm, km), .mmaRead isB idx) ((gl, kl), .write (.load x y z))) := by
  have H := hyp hpre hX ht htm hinit hb (cta / 2)
  obtain ⟨pc, al, sp, he, hm, -⟩ := write_slot ht hb hl hw
  obtain ⟨hT, hgm, hpol⟩ := read_slot hX ht hb hl hr
  subst hgm
  refine ⟨fun hle => ?_, fun hlt => ?_⟩
  · exact PairTmaRing.copy_before_read hX H (PairTmaRing.tcAsync_lt (tcAsync_of_pairTc hT)) he hm
      ((Nat.add_le_add_right hle 1).trans hpol) hw hr
  · obtain ⟨a, rfl, -, -, hbud⟩ := full_issue hX ht hb he hm
    rw [ctaOf_lead hpre a] at hbud
    have hq : copyUse L X (cta / 2) b ((slot L X (cta / 2) b).prod a, kl) <
        okPolls (b.partner.loc L (2 * (cta / 2) + a.val))
          ((X.tr ((slot L X (cta / 2) b).prod a)).take kl) := by
      unfold copyUse
      dsimp only
      exact (Nat.div_lt_iff_lt_mul (copies_pos hb)).mpr (by rw [Nat.mul_comm _ b.copies]; omega)
    refine (PairTmaRing.read_before_copy hX H (tcAsync_of_pairTc hT) he ?_ hr hw).1
    rw [PairTmaRing.commits_tcAsync_succ (tcAsync_of_pairTc hT)]
    have h2 : readUse L X (cta / 2) b ((slot L X (cta / 2) b).cons 0, km) + 2 ≤
        okPolls (b.partner.loc L (2 * (cta / 2) + a.val))
          ((X.tr ((slot L X (cta / 2) b).prod a)).take kl) := by omega
    exact h2

/-- **The ordered pair as visibility**: a copy and an MMA read of one ring byte are ordered one
way or the other (`modelCausality`, the async-to-async order of a `cta_group::2` pair). -/
theorem modelCausality_ordered (hb : b.isFull) {cta gl kl gm km x y z idx : Nat} {isB : Bool}
    {l : Loc} (hl : InRegion L cta b l) (hw : AsyncCovers X (gl, kl) (.write (.load x y z)) l)
    (hr : AsyncCovers X (gm, km) (.mmaRead isB idx) l) :
    modelCausality L X l (.async (gl, kl) (.write (.load x y z)))
        (.async (gm, km) (.mmaRead isB idx)) ∨
      modelCausality L X l (.async (gm, km) (.mmaRead isB idx))
          (.async (gl, kl) (.write (.load x y z)))
      := by
  obtain ⟨h1, h2⟩ := bytes_ordered hpre hX ht htm hinit hb hl hw hr
  obtain ⟨pc, al, sp, he, -, hcl⟩ := write_slot ht hb hl hw
  obtain ⟨hT, hgm, -⟩ := read_slot hX ht hb hl hr
  have hgl := V5.Frame.lt_of_get hX he
  have hgm' := lt_of_pairTc hX hT
  have hcm : ctaOf L gm = 2 * (cta / 2) := by rw [hgm]; exact ctaOf_cons hpre 0
  have hgr := hpre.grid
  have hcg := cta_lt hgl
  have hcg' := cta_lt hgm'
  have hsc : ∀ {u v : Nat}, u < L.grid → v < L.grid → u / 2 = v / 2 →
      SameCtaGroup L .two u v := by
    intro u v hu hv huv
    rw [sameCtaGroup_iff]
    refine ⟨⟨hu, hv, ?_⟩, ?_⟩
    · simp [Launch.oneDim_clusterOfCta hpre.oneDimLaunch.1, hpre.cluster, huv]
    · simp only [Launch.oneDim_rankOfCta hpre.oneDimLaunch.1, hpre.cluster, CtaGroup.size]
      omega
  have hlc : l.cta < L.grid := by rw [hl.2.1, ← hcl]; exact hcg
  have hlg : l.cta / 2 = ctaOf L gl / 2 := by rw [hl.2.1, hcl]
  have hmg : ctaOf L gm / 2 = ctaOf L gl / 2 := by rw [hcm, hcl]; omega
  have hp1 : PairAsync L l gl gm :=
    ⟨hl.1, hsc hcg hcg' hmg.symm, hsc hcg hlc hlg.symm⟩
  have hp2 : PairAsync L l gm gl :=
    ⟨hl.1, hsc hcg' hcg hmg, hsc hcg' hlc (hlg.trans hmg.symm).symm⟩
  by_cases hle : copyUse L X (cta / 2) b (gl, kl) ≤ readUse L X (cta / 2) b (gm, km)
  · exact .inl (modelCausality_pair_direct hp1 (.inr hT) (h1 hle))
  · exact .inr (modelCausality_pair_direct hp2 (.inl hT) (h2 (by omega)))

/-! ### Blockers and the drain -/

/-- **A blocked full barrier awaits its arrival or a copy.** -/
theorem full_blocked (hb : b.isFull) (c : Nat) {before : State}
    (hstate : stateBefore (X.objects (b.loc L (2 * c))) (X.objects (b.loc L (2 * c))).length =
      some before) :
    arrivalUnits (X.objects (b.loc L (2 * c))) = before.phase ∨
      (arrivalUnits (X.objects (b.loc L (2 * c))) = before.phase + 1 ∧
        completedTxCount (X.objects (b.loc L (2 * c))) < 2 * b.copies * (before.phase + 1)) :=
  PairTmaRing.full_short hX (hyp hpre hX ht htm hinit hb c) hstate

end Rings

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # Every shuffle returns its own source value

Every shuffle of the kernel is a full-warp `shfl.sync.idx` from lane 0 (`FloatFacts.shfl_form`).
A lane's `n`-th shuffle receives the source value of lane 0's `n`-th shuffle (DEP-WARP-SHUFFLE,
`ShflOk`), since lane 0 does not exit before it (`FloatFacts.shfl_live`); the source values of the
`n`-th shuffles of a warp's lanes are equal (`FloatFacts.shfl_uniform`), so the lane receives its
own source value (`shfl_own`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Floats

variable {L : Launch} {X : Execution} {K : Kernel} {A : List Assumption} {mem0 : Mem0}

/-- **Every shuffle returns its own source value.** -/
theorem shfl_own (hX : Consistent L K A mem0 X) (hf : FloatFacts L X) {g k pc b c : Nat}
    {md : ShflMode} {a recv : Value} {ok : Bool} (hg : g < L.threads)
    (he : X.get (g, k) = some ⟨pc, .shfl md a b c recv ok⟩) : recv = a := by
  obtain ⟨rfl, rfl, rfl⟩ := hf.shfl_form hg he
  have hk : X.ShflK (g, k) (((X.tr g).take k).countP Execution.isShfl) :=
    ⟨⟨_, _, _, _, _, _, _, he⟩, rfl⟩
  obtain ⟨-, hsource⟩ := hX.shfl g k _ pc .idx a 0 31 recv ok he hk
  have hsrc : shflSource .idx (laneOf L g) 0 31 = (0, true) := by simp [shflSource]
  rw [hsrc] at hsource
  simp only [Nat.add_zero] at hsource
  obtain ⟨hw, -⟩ := V5.Domain.laneZero_sameWarp (NamedBar.block_pos_of_thread_lt hg) hg
  rcases hsource with ⟨j, pc', b', c', r', o', hpeer, hepeer⟩ | hx
  · exact (hf.shfl_uniform hw hk hpeer he hepeer).symm
  · exact absurd hx (hf.shfl_live hg hk)

end Floats

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # What reaches the exit of an exited CTA

The kernel has no exit cluster barrier. A CTA `c` that exited (`CtaExited`) has the exit of
lane 0 of its MMA warp (`lane0`), and the chain of the deallocation handshake orders the threads of
both CTAs of the pair before it, in `hb` (`ReachesExit`):

* **The handshake** (`hs_baseCausality`): lane 0 of `c`'s warp 12 exits after a successful acquire
  poll of `c`'s handshake barrier (`ExitFacts.mma_exit`, `hs_wait`), which observes the release
  arrival of every lane of the other CTA's warp 12 (`TmemAlloc.observes`, `ExitFacts.hs_arrive`).
* **The MMA warps** (`mma_reach`): lane 0 of warp 12 of either CTA of the pair passed its second
  `bar.sync 2` (generation 1) and then arrived on the other CTA's handshake barrier: for `c`
  itself before its exit, for the other CTA because `c`'s poll observed the arrival.
* **Barrier 2** (`reach_bar2`): generation 1 of barrier 2 of that CTA is then released, so every
  thread of warps 0–12 of the CTA made its second barrier-2 event (it is live there, or it exited
  after it, `ExitFacts.bar2_exit`; `NamedBar.Sources.arrival_of_released`); what it did before
  that event happens before what lane 0 of warp 12 does after its `bar.sync`
  (`NamedBar.Sources.arrive_sync_baseCausality`), so before the handshake arrival.

Barrier 2's group is warps 0–12 counting 416 (`bar2_shape`, `bar2_sources`: `StatsFacts.bar_form`
and `ExitFacts.bar2_warp`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Lifetime
open PTX PTX.Proof PTX.Flow AsyncCopy MBarrier TmemAlloc PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-! ### Barrier 2 -/

/-- Barrier 2's warps: the softmax, correction and MMA warps. -/
@[expose] def bar2Warps : Finset Nat := Finset.range 13

/-- **Barrier 2's group**: warps 0–12, counting 416. -/
theorem bar2_shape (hpre : Pre P L mem0) : NamedBar.Shape L (some 416) bar2Warps 2 where
  pos := by decide
  target := by
    simp only [bar2Warps, Finset.card_range]
    exact NamedBar.target_some_mul (n := 13) (by decide) (by decide)
  bound := by
    intro w hw
    rw [hpre.block]
    simp only [bar2Warps, Finset.mem_range] at hw
    omega
  id_lt := by decide

/-- **Barrier 2's sources**: only warps 0–12 arrive there, counting 416. -/
theorem bar2_sources (hs : StatsFacts L X) (hx : ExitFacts P L X) :
    NamedBar.Sources L X (some 416) bar2Warps 2 := by
  intro e pc cnt ⟨m, he⟩ hg
  have hw := hx.bar2_warp (i := e.2) hg he
  refine ⟨?_, ?_⟩
  · simp only [bar2Warps, Finset.mem_range]
    exact hw
  · rcases hs.bar_form (i := e.2) hg he with ⟨-, h⟩ | ⟨-, ⟨-, h, -⟩ | ⟨h8, -, h | h, -⟩⟩
    · exact h
    all_goals omega

/-! ### Lane 0 of the MMA warp -/

theorem lane0_lt (hpre : Pre P L mem0) {c : Nat} (hc : c < L.grid) : lane0 L c < L.threads := by
  unfold lane0 Launch.threads
  rw [hpre.block] at *
  nlinarith

theorem cta_lane0 (hpre : Pre P L mem0) (c : Nat) : ctaOf L (lane0 L c) = c := by
  unfold lane0 ctaOf
  rw [hpre.block]
  omega

theorem warp_lane0 (hpre : Pre P L mem0) (c : Nat) : warpOf L (lane0 L c) = 12 := by
  unfold lane0 warpOf
  rw [hpre.block]
  omega

theorem pairCta_lt (hpre : Pre P L mem0) {c : Nat} (hc : c < L.grid) : pairCta c < L.grid := by
  unfold pairCta
  rw [hpre.grid] at *
  omega

/-- A CTA of the pair of a launched CTA is launched. -/
theorem pair_lt (hpre : Pre P L mem0) {c c' : Nat} (hc : c' < L.grid) (h : c / 2 = c' / 2) :
    c < L.grid := by
  rw [hpre.grid] at *
  omega

/-- Two threads of one pair are of one cluster. -/
theorem sameCluster_pair (hpre : Pre P L mem0) {g h : Nat} (hg : g < L.threads)
    (hh : h < L.threads) (hc : ctaOf L g / 2 = ctaOf L h / 2) : SameCluster L g h := by
  refine ⟨hg, hh, ?_⟩
  simp only [Launch.oneDim_clusterOfCta hpre.oneDimLaunch.1, hpre.cluster]
  exact hc

/-- The last event of a thread of an exited CTA is its exit. -/
theorem exit_of_exited {c g : Nat} (hx : CtaExited L X c) (hg : g < L.threads)
    (hc : ctaOf L g = c) : ∃ k pc, X.get (g, k) = some ⟨pc, .exit⟩ := by
  obtain ⟨pc, hl⟩ := hx g hg hc
  rw [List.getLast?_eq_getElem?] at hl
  exact ⟨_, pc, hl⟩

/-- A thread instruction recorded in an mbarrier history is an event of the execution. -/
theorem get_of_record {L : Launch} {K : Kernel} {A : List Assumption}
    (hX : Consistent L K A mem0 X) {m : Loc} {r : Record Ref} (hr : r ∈ X.objects m)
    {e : EvId} (hid : r.id = .thread e) : ∃ ev, X.get e = some ev ∧ ∀ pc, ev ≠ ⟨pc, .exit⟩ := by
  have ha := ((hX.tma.2.2.1 m).2.1 r hr).1
  rw [hid] at ha
  exact objectAction_thread ha

/-! ### The handshake -/

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
include hpre hX

/-- **The handshake orders the other CTA's warp 12 before an exit**: once lane 0 of CTA `c`'s
warp 12 exits, lane `l` of the other CTA's warp 12 made its arrival on `c`'s handshake barrier,
and the arrival happens before that exit. -/
theorem hs_baseCausality (htm : TmemFacts L X) (hx : ExitFacts P L X) {c : Nat} (hi : HsInit L X c)
    {k0 pc0 : Nat} (hk0 : X.get (lane0 L c, k0) = some ⟨pc0, .exit⟩) {l : Nat} (hl : l < 32) :
    ∃ a pca tx cnt, X.get (lane0 L (pairCta c) + l, a) =
        some ⟨pca, .arrive (hsLoc L c) tx cnt true .cluster⟩ ∧
      baseCausality L X (lane0 L (pairCta c) + l, a) (lane0 L c, k0) := by
  have h0 := V5.Frame.lt_of_get hX hk0
  obtain ⟨-, w, -, hwk, -, pcw, acq, sc, hw⟩ := hx.mma_exit h0 (warp_lane0 hpre c) hk0
  rw [cta_lane0 hpre c] at hw
  obtain ⟨rfl, rfl⟩ := hx.hs_wait h0 hw
  have hub := observes hpre hX htm hi hw hl
  set h := lane0 L (pairCta c) + l
  set a := arriveIdx X h (hsLoc L c)
  obtain ⟨i, -, r, -, -, hri, hrid, -⟩ := hub
  obtain ⟨ev, hev, -⟩ := get_of_record hX (List.mem_of_getElem? hri) hrid
  obtain ⟨pca, tx, cnt, rel, sca, rfl⟩ := get_arriveIdx hev
  obtain ⟨rfl, rfl, -⟩ := hx.hs_arrive (V5.Frame.lt_of_get hX hev) hev
  refine ⟨a, pca, tx, cnt, hev, ?_⟩
  have hlen : k0 < (X.tr (lane0 L c)).length := len_of_get hk0
  exact Staging.baseCausality_of_handoff (x := (h, a)) (w := (lane0 L c, w)) (m := hsLoc L c)
    ⟨tx, cnt, pca, hev⟩ ⟨⟨pcw, 0, hw⟩, observes hpre hX htm hi hw hl⟩
    ⟨sameCluster_pair hpre (V5.Frame.lt_of_get hX hev) h0 (by
      rw [cta_lane0 hpre c]
      unfold h ctaOf lane0 pairCta at *
      rw [hpre.block] at *
      omega),
     sameCluster_pair hpre h0 (V5.Frame.lt_of_get hX hev) (by
      rw [cta_lane0 hpre c]
      unfold h ctaOf lane0 pairCta at *
      rw [hpre.block] at *
      omega)⟩
    ⟨rfl, le_rfl⟩ ⟨rfl, hwk, hlen⟩

/-- **A lane of warp 12 of either CTA of an exited CTA's pair** made its handshake arrival,
which reaches an exit of the CTA: before its own exit, or observed by the poll of lane 0 of the
other CTA's warp 12 before that lane's exit. -/
theorem lane_reach (htm : TmemFacts L X) (hx : ExitFacts P L X) (hi : ∀ c, HsInit L X c) {c h : Nat}
    (hex : CtaExited L X c) (hc : c < L.grid) (hh : h < L.threads) (hw : warpOf L h = 12)
    (hcc : ctaOf L h / 2 = c / 2) :
    ∃ a pca tx cnt, X.get (h, a) =
        some ⟨pca, .arrive (hsLoc L (pairCta (ctaOf L h))) tx cnt true .cluster⟩ ∧
      ReachesExit L X c (h, a) := by
  by_cases hce : ctaOf L h = c
  · obtain ⟨k, pck, hk⟩ := exit_of_exited hex hh hce
    obtain ⟨a, w, haw, hwk, ⟨pca, tx, cnt, rel, sc, ha⟩, -⟩ := hx.mma_exit hh hw hk
    obtain ⟨rfl, rfl, -⟩ := hx.hs_arrive hh ha
    exact ⟨a, pca, tx, cnt, ha, ReachesExit.of_po (finish := (h, k)) ⟨hh, hce, pck, hk⟩
      (po_of_source_not_access rfl (by simp only; omega) (len_of_get hk) (by rw [ha]; rfl))⟩
  · have hh0 := lane0_lt hpre hc
    obtain ⟨k0, pc0, hk0⟩ := exit_of_exited hex hh0 (cta_lane0 hpre c)
    obtain ⟨hgl, hl⟩ := lane_of_warp hpre hw
    obtain ⟨a, pca, tx, cnt, ha, hab⟩ := hs_baseCausality hpre hX htm hx (hi c) hk0 hl
    have hpc : ctaOf L h = pairCta c := by
      unfold pairCta
      omega
    have hpg : lane0 L (pairCta c) + h % 32 = h := by
      rw [← hpc]
      exact hgl.symm
    rw [hpg] at ha hab
    have hp2 : pairCta (ctaOf L h) = c := by rw [hpc, pairCta_pairCta]
    exact ⟨a, pca, tx, cnt, by rw [hp2]; exact ha,
      ⟨(lane0 L c, k0), ⟨hh0, cta_lane0 hpre c, pc0, hk0⟩, hab⟩⟩

/-- **Lane 0 of warp 12 of either CTA of an exited CTA's pair** passed its second `bar.sync 2`
and then made an arrival that reaches an exit of the CTA. -/
theorem mma_reach (htm : TmemFacts L X) (hx : ExitFacts P L X) (hi : ∀ c, HsInit L X c) {c c' : Nat}
    (hex : CtaExited L X c) (hc : c < L.grid) (hcc : c' / 2 = c / 2) :
    ∃ j pcj cntj a, X.IsBarrier (lane0 L c', j) 2 cntj pcj ∧ barOrd X (lane0 L c') j 2 = 1 ∧
      j < a ∧ a < (X.tr (lane0 L c')).length ∧ ReachesExit L X c (lane0 L c', a) := by
  have hh := lane0_lt hpre (pair_lt hpre hc hcc)
  obtain ⟨a, pca, tx, cnt, ha, hr⟩ := lane_reach hpre hX htm hx hi hex hc hh
    (warp_lane0 hpre c') (by rw [cta_lane0 hpre c']; exact hcc)
  obtain ⟨-, -, j, hja, pcj, cntj, hj, hord⟩ := hx.hs_arrive hh ha
  exact ⟨j, pcj, cntj, a, hj, hord, hja, len_of_get ha, hr⟩

/-- A thread of warps 0–12 that reached generation 1 of barrier 2 has its second event on
barrier 2: generation 1 is released, so the thread arrived there or exited after doing so. -/
theorem bar2_second (hs : StatsFacts L X) (hx : ExitFacts P L X) {h j pcj : Nat} {cntj : Option Nat}
    (hj : X.IsBarrier (h, j) 2 cntj pcj) (hord : barOrd X h j 2 = 1)
    (hpassed : j + 1 < (X.tr h).length) {g : Nat} (hg : g < L.threads) (hcg : ctaOf L g = ctaOf L h)
    (hw : warpOf L g < 13) :
    ∃ i pc cnt m, X.get (g, i) = some ⟨pc, .bar 2 cnt m⟩ ∧ barOrd X g i 2 = 1 := by
  have hS := bar2_sources hs hx
  have hG := bar2_shape hpre
  have hd := hS.sync_released hX hG hj hpassed
  change CtaBarrier.Released L.block (X.barriers (h / L.block)) 2 (barOrd X h j 2) at hd
  rw [hord] at hd
  rcases hS.arrival_of_released hX hG hd hg hcg
      (by simp only [bar2Warps, Finset.mem_range]; exact hw) with
    ⟨i, pc, cnt, m, he, hi⟩ | ⟨k, pc, hk⟩
  · exact ⟨i, pc, cnt, m, he, hi⟩
  · obtain ⟨y, pcy, cnty, my, -, hy, hyo⟩ :=
      Stats.exists_bar (c := 1) (hx.bar2_exit hg hw hk)
    exact ⟨y, pcy, cnty, my, hy, hyo⟩

/-- **What a thread of the pair does before its second barrier-2 event reaches an exit of an
exited CTA.** -/
theorem reach_bar2 (htm : TmemFacts L X) (hs : StatsFacts L X) (hx : ExitFacts P L X)
    (hi : ∀ c, HsInit L X c) {c : Nat} (hex : CtaExited L X c) (hc : c < L.grid) {g f : Nat}
    (hg : g < L.threads) (hcg : ctaOf L g / 2 = c / 2) (hw : warpOf L g < 13)
    (hord : barOrd X g (f + 1) 2 ≤ 1) : ReachesExit L X c (g, f) := by
  obtain ⟨j, pcj, cntj, a, hj, hjo, hja, hal, hr⟩ := mma_reach hpre hX htm hx hi hex hc hcg
  have hcta : ctaOf L g = ctaOf L (lane0 L (ctaOf L g)) := (cta_lane0 hpre _).symm
  obtain ⟨i, pc, cnt, m, he, hio⟩ :=
    bar2_second hpre hX hs hx hj hjo (by omega) hg hcta hw
  have hfi : f < i := by
    by_contra hn
    have := Stats.barOrd_lt he (j := f + 1) (by omega)
    omega
  have hhb : baseCausality L X (g, f) (lane0 L (ctaOf L g), a) :=
    (bar2_sources hs hx).arrive_sync_baseCausality hX (bar2_shape hpre)
      ⟨hg, lane0_lt hpre (cta_lt hg), hcta⟩ he hj (by omega)
      (by change barOrd X g i 2 = barOrd X _ j 2; rw [hio, hjo]) hfi hja hal
  exact hr.of_baseCausality hhb

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Lifetime

/-! # An MMA finishes before the CTAs of its operands exit

The premise `MmaFinished` of `Safety.no_sharedLifetimeUnsafe` (`mmaFinished`): an MMA's
completion precedes an exit of each CTA holding its operands, once that CTA exited.

An MMA of stage `st` comes before the stage's O-full commit of its item, an item that passed the
loop test (`ExitFacts.mma_ofull`). The operands are in a CTA `c` of the MMA thread's pair
(`AsyncFacts.mma_pair`); once `c` exited, so did its correction thread of warp 8, lane 0, which
polled the stage's O-full object of `c` for every such item (`ExitFacts.corr_exit`). Its poll for
the MMA's item observes the commit of that item (`OAcc.OFullHandoff`), which tracks the MMA (one
thread issues the pair's MMAs and commits, `ScoreFacts.tc_one`): the poll observes the MMA's
completion (`ofull_observes`). The poll is a canonical spin, so the thread's exit resumes from it
(`Resumes.of_spin`), and the completion precedes the exit in the dependency order (`DepStep`,
`CompletedBefore.of_observesMma`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Lifetime
open PTX PTX.Proof PTX.Flow AsyncCopy MBarrier TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **OFull.observes**: a correction poll of a stage's O-full object with `u` earlier successful
polls observes the completion of every MMA of its pair issued before `u + 1` commits to the
object. -/
theorem ofull_observes (ht : ScoreFacts L X) (hO : OAcc.OFullHandoff L X) {h j pc p st : Nat}
    {acq : Bool} {sc : MbarScope} (hh : h < L.threads) (h8 : 8 ≤ warpOf L h)
    (h12 : warpOf L h < 12) (hst : st < 2)
    (hget : X.get (h, j) = some ⟨pc, .wait (oFullBar L (ctaOf L h) st) p true acq sc⟩)
    {i : EvId} (hi : IsMma X i) (hc : leadCta (ctaOf L i.1) = leadCta (ctaOf L h))
    (hu : OAcc.oCommits L X i.1 st i.2 ≤ okPolls (oFullBar L (ctaOf L h) st) ((X.tr h).take j)) :
    ∃ ws, AsyncCopy.AsyncObserved X i .mmaDone (h, j) true ws := by
  obtain ⟨x, s, rank, ws, hcom, hcx, hmbar, hcnt, htgt, hrank, hobs, -⟩ :=
    hO hh h8 h12 hst hget
  have hthr : i.1 = x.1 := ht.tc_one hi (.inr ⟨s, hcom⟩) (hc.trans hcx.symm)
  obtain ⟨pcx, hx⟩ := hcom
  have hlt : i.2 < x.2 := by
    obtain ⟨_, _, _, _, _, hip⟩ := hi.get
    by_contra hle
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hle) with hlt | heq
    · have h1 := countP_take_succ (p := commitsTo (oFullBar L (ctaOf L x.1) st)) hx
        (by simp [commitsTo, hmbar])
      have h2 := countP_take_mono (commitsTo (oFullBar L (ctaOf L x.1) st))
        (X.tr x.1) (show x.2 + 1 ≤ i.2 by omega)
      unfold OAcc.oCommits at hcnt hu
      rw [hthr] at hu
      omega
    · have hxi : x = i := Prod.ext hthr.symm heq
      rw [hxi, hip] at hx
      cases hx
  exact ⟨ws, .async x (.tcNotify rank), oFullBar L (ctaOf L h) st,
    ⟨x, s, rank, rfl, ⟨hthr, hlt, .inl hi, s, pcx, hx⟩, ⟨pcx, hx⟩, htgt, hrank⟩, hobs⟩

/-- Thread `c · block + 32 w` is lane 0 of warp `w < 16` of CTA `c`. -/
theorem lane_place (hpre : Pre P L mem0) {c w : Nat} (hc : c < L.grid) (hw : w < 16) :
    c * L.block + 32 * w < L.threads ∧ ctaOf L (c * L.block + 32 * w) = c ∧
      warpOf L (c * L.block + 32 * w) = w := by
  unfold ctaOf warpOf Launch.threads
  rw [hpre.block] at *
  refine ⟨by nlinarith, by omega, by omega⟩

/-- Two threads of one pair handle the same work items. -/
theorem workOf_pair (hpre : Pre P L mem0) {g h : Nat} (hc : ctaOf L h / 2 = ctaOf L g / 2) :
    workOf L h = workOf L g := by
  funext i
  unfold workOf
  rw [clusterOf_eq hpre, clusterOf_eq hpre, hc]

/-- **MmaFinished**: an MMA's completion precedes an exit of each CTA holding its operands, once
that CTA exited. -/
theorem mmaFinished (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : ScoreFacts L X) (ha : AsyncFacts P L X) (hx : ExitFacts P L X)
    (hO : OAcc.OFullHandoff L X)
    (hspin : ∀ w pc m q acq sc, X.get w = some ⟨pc, .wait m q true acq sc⟩ →
      ∃ exit, kernel.CanonicalSpin pc exit) :
    ∀ i d (s : TcMma.OperandSpec) acc mask (c : Nat), X.MmaIssue i d s acc mask →
      (c = s.lowCta ∨ c = s.highCta) → CtaExited L X c →
        SharedFinished L kernel asms X (.async i .mmaDone) c := by
  rintro ⟨g, k⟩ d s acc mask c hmi hlh hex
  obtain ⟨hg, -, -, -⟩ := ht.mma_cells hmi
  obtain ⟨h1, h2⟩ := ha.mma_pair hmi
  have hcg : c / 2 = ctaOf L g / 2 := by rcases hlh with rfl | rfl <;> assumption
  have hc : c < L.grid := pair_lt hpre (cta_lt hg) hcg
  obtain ⟨hh, hch, hwh⟩ := lane_place hpre hc (w := 8) (by decide)
  set h := c * L.block + 32 * 8
  obtain ⟨kh, pch, hkh⟩ := exit_of_exited hex hh hch
  obtain ⟨st, hst, hwork⟩ := hx.mma_ofull hmi
  have hu := hx.corr_exit hh (by omega) (by omega) hkh hst
    (u := OAcc.oCommits L X g st k) (by
      rw [workOf_pair (g := g) hpre (by rw [hch]; exact hcg)]
      exact hwork)
  obtain ⟨j, pcj, pj, acq, sc, hjk, hget, hcnt⟩ :=
    MbarRing.UnitHandoff.exists_poll (m := oFullBar L (ctaOf L h) st) hu
  obtain ⟨ws, hobs⟩ := ofull_observes ht hO hh (by omega) (by omega) hst hget
    (i := (g, k)) ⟨d, s, acc, mask, hmi⟩ (by unfold leadCta; rw [hch]; omega) (by rw [hcnt])
  obtain ⟨ex, hsp⟩ := hspin _ _ _ _ _ _ hget
  have hres : Resumes kernel X (h, j) (h, kh) :=
    Resumes.of_spin hget hsp rfl hjk (len_of_get hkh)
  obtain ⟨hd, hcb⟩ := CompletedBefore.of_observesMma hX.tcCommit hobs
    (.single (DepStep.of_resumes L hres))
  exact SharedFinished.of_completedBefore (finish := (h, kh)) hd ⟨hh, hch, pch, hkh⟩ hcb

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Lifetime

/-! # A commit's arrive-ons finish before the target CTA exits

The premise `CommitFinished` of `Safety.no_sharedLifetimeUnsafe` (`commitFinished`): the
arrive-on of a commit at each target rank completes before an exit of the target barrier's CTA,
once that CTA exited. A commit notifies a ring empty barrier, an S-full or an O-full object
(`ExitFacts.commit_target`), multicast to both CTAs of the pair:

* **O-full** (`ofull_finished`): the commit of item `n` (its earlier commits there) is of an item
  that passed the loop test (`ExitFacts.ofull_commit`); the target CTA's correction thread of warp
  8, lane 0 polled the object for every such item before its exit (`ExitFacts.corr_exit`), and its
  poll for item `n` observes the notification of the commit with `n` earlier ones
  (`OAcc.OFullHandoff`), which is this commit (one elected MMA lane commits,
  `Rings.lead_unique`) at this rank (`target_rank`).
* **S-full** (`sfull_finished`): the same with the softmax thread of the stage's first warp, the
  score tiles (`ExitFacts.sfull_commit`, `soft_exit`) and `Score.SFullHandoff`.
* **A ring empty barrier but `qEmpty 0`** (`empty_finished`): the commit of use `n` follows the
  MMA lane's poll of the full barrier for use `n` (`RingFacts.commit`), which observed each
  loader's copies of use `n` (`PairTmaRing.copy_exists`); the target CTA's loader, which exited
  after its drain (`RingFacts.drain`), then polled the empty barrier at least `n + 2` times, and
  its poll for use `n + 1` observes the commit's notification (`PairTmaRing.producer_observes`).
* **`qEmpty 0`** (`empty_finished`, its second case): the loader does not drain stage 0. Its
  polls of `qEmpty 0` are at least `n + 1` for the commit of use `n` (`RingFacts.issue_use` of
  its copy of use `n`), so
  it polled `qEmpty 1` at least `n + 2` times (`ExitFacts.loader_q`): it observed the MMA lane's
  commit to `qEmpty 1` of use `n`, the thread's next commit (`ExitFacts.q_next`). The commit is at
  site 995, selected by the commit-order assumption (`Assumptions.commitOrder`), so its arrive-on
  is finished through the next one's (`SharedFinished.of_commitNext`), once it is performed: the
  premise `SelectedPerformed`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Lifetime
open PTX PTX.Proof PTX.Flow AsyncCopy PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **The premise of the commit-order assumption's use**: the arrive-on at a rank of a commit at a
site the assumptions select with `commitInOrder` is performed once the arrive-on at that rank of
its thread's next commit is. -/
@[expose] def SelectedPerformed (A : List Assumption) (X : Execution) : Prop :=
  ∀ (g j j' pc : Nat) (sp : TcCommit.Spec) (r : Fin 16),
    X.get (g, j) = some ⟨pc, .tc (.commit sp)⟩ → A.any (·.commitInOrder pc) = true →
    j < j' → (∃ s, X.Commit (g, j') s) → (∀ k, j < k → k < j' → ¬ ∃ s, X.Commit (g, k) s) →
    r ∈ X.tcNotified (g, j') → r ∈ X.tcNotified (g, j)

/-- **The commit-order assumption's constraint gives the premise** (`Assumptions.commitOrder`'s
`wf`, `Assumption.commitPerformedAt`). -/
theorem selectedPerformed (hX : Consistent L kernel asms mem0 X) : SelectedPerformed asms X := by
  intro g j j' pc sp r he hs hjj hc hk hr
  have hw := hX.asm Assumptions.commitOrder (by simp [asms, Assumptions.all])
  rw [show asms = Assumptions.all from rfl, Assumptions.all_commitInOrder] at hs
  exact hw g j j' pc sp r he hs hjj hc hk hr

/-- A commit's targets at two ranks agree only at one rank. -/
theorem target_rank {s : TcCommit.Spec} {r r' : Fin 16} {m : Loc}
    (h : TcCommit.target s r = some m) (h' : TcCommit.target s r' = some m) : r = r' := by
  unfold TcCommit.target at h h'
  split_ifs at h h'
  have := congrArg Loc.cta ((Option.some.inj h).trans (Option.some.inj h').symm)
  simp only at this
  exact Fin.ext (by omega)

/-- **An arrive-on observed by a spinning poll of a thread of CTA `c` before that thread's exit is
finished.** -/
theorem notify_finished (hX : Consistent L kernel asms mem0 X)
    (hspin : ∀ w pc m q acq sc, X.get w = some ⟨pc, .wait m q true acq sc⟩ →
      ∃ exit, kernel.CanonicalSpin pc exit)
    {i w : EvId} {r : Fin 16} {m : Loc} {acq : Bool} {ws : MbarScope} {c kx pcx : Nat}
    (hp : X.AsyncPresent i (.tcNotify r)) (hwo : WaitObserves X (.async i (.tcNotify r)) w m acq ws)
    (hw1 : w.1 < L.threads) (hwc : ctaOf L w.1 = c)
    (hk : X.get (w.1, kx) = some ⟨pcx, .exit⟩) (hwk : w.2 < kx) :
    SharedFinished L kernel asms X (.async i (.tcNotify r)) c := by
  obtain ⟨pc, p, hget⟩ := hwo.1
  have hobs : Witness L X (.async i (.tcNotify r)) w :=
    Witness.of_mbarObserved (mbarObserved_of_waitObserves hX.tma.2.2.1 hp hwo)
  obtain ⟨ex, hsp⟩ := hspin _ _ _ _ _ _ hget
  exact SharedFinished.of_observer_exit (finish := (w.1, kx)) hp hobs
    (Resumes.of_spin hget hsp rfl hwk (len_of_get hk))
    ⟨hw1, hwc, pcx, hk⟩

/-- Two commits of one elected MMA lane to one object with as many earlier commits there are one
commit. -/
theorem commit_eq (hX : Consistent L kernel asms mem0 X) {g g' j j' pc pc' : Nat}
    {sp sp' : TcCommit.Spec} {m : Loc} (hg : g < L.threads) (hg' : g' < L.threads)
    (hc : ctaOf L g = ctaOf L g') (hw : warpOf L g = warpOf L g') (hl : LeadAt L X g j)
    (hl' : LeadAt L X g' j') (he : X.get (g, j) = some ⟨pc, .tc (.commit sp)⟩)
    (he' : X.get (g', j') = some ⟨pc', .tc (.commit sp')⟩) (hm : sp.mbar = m)
    (hm' : sp'.mbar = m)
    (hn : ((X.tr g').take j').countP (commitsTo m) = ((X.tr g).take j).countP (commitsTo m)) :
    g' = g ∧ j' = j := by
  have hgg := Rings.lead_unique hX hg' hg hc.symm hw.symm hl' hl
  subst hgg
  exact ⟨rfl, nthEv_unique he' (by simp [commitsTo, hm']) he (by simp [commitsTo, hm]) hn⟩

/-! ### The S-full and O-full objects -/

/-- **An O-full commit's arrive-on** is observed by the target CTA's correction thread before its
exit. -/
theorem ofull_finished (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ho : OFullFacts L X) (hx : ExitFacts P L X) (hO : OAcc.OFullHandoff L X)
    (hspin : ∀ w pc m q acq sc, X.get w = some ⟨pc, .wait m q true acq sc⟩ →
      ∃ exit, kernel.CanonicalSpin pc exit)
    {g jc pc st c : Nat} {sp : TcCommit.Spec} {r : Fin 16} (hg : g < L.threads) (hst : st < 2)
    (he : X.get (g, jc) = some ⟨pc, .tc (.commit sp)⟩)
    (htg : TcCommit.target sp r = some (oFullBar L c st)) (hex : CtaExited L X c) :
    SharedFinished L kernel asms X (.async (g, jc) (.tcNotify r)) c := by
  obtain ⟨hw12, hlc, hlead, hmb⟩ := ho.o_commit hg hst he htg
  have hcg : c / 2 = ctaOf L g / 2 := by unfold leadCta at hlc; omega
  have hc : c < L.grid := pair_lt hpre (cta_lt hg) hcg
  obtain ⟨hh, hch, hwh⟩ := lane_place hpre hc (w := 8) (by decide)
  set h := c * L.block + 32 * 8
  obtain ⟨kh, pch, hkh⟩ := exit_of_exited hex hh hch
  have hu := hx.corr_exit hh (by omega) (by omega) hkh hst
    (u := ((X.tr g).take jc).countP (commitsTo sp.mbar)) (by
      rw [workOf_pair (g := g) hpre (by rw [hch]; exact hcg)]
      exact hx.ofull_commit hg hst he hmb)
  obtain ⟨j, pcj, pj, acq, sc, hjk, hget, hcnt⟩ :=
    MbarRing.UnitHandoff.exists_poll (m := oFullBar L (ctaOf L h) st) hu
  obtain ⟨⟨xg, xj⟩, s', rank', ws, ⟨pcx, hxget⟩, -, hmbx, hcntx, htgx, hrank, hwo, -⟩ :=
    hO hh (by omega) (by omega) hst hget
  have hxg := V5.Frame.lt_of_get hX hxget
  rw [hch] at htgx hwo
  obtain ⟨hwx, hlcx, hleadx, -⟩ := ho.o_commit hxg hst hxget htgx
  have e1 : ctaOf L xg = ctaOf L g := hlcx.symm.trans hlc
  obtain ⟨rfl, rfl⟩ := commit_eq hX hg hxg e1.symm (by rw [hw12, hwx]) hlead hleadx he hxget hmb
    (by rw [hmbx]; show oFullBar L (ctaOf L xg) st = _; rw [e1])
    (by
      unfold OAcc.oCommits at hcntx
      simp only at hcntx
      rw [e1] at hcntx
      rw [hcntx, hcnt, hmb])
  rw [hxget] at he
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.commit.injEq] at he
  obtain ⟨-, rfl⟩ := he
  obtain rfl := target_rank htgx htg
  exact notify_finished hX hspin hrank hwo hh hch hkh hjk

/-- **An S-full commit's arrive-on** is observed by the target CTA's softmax thread of the
stage's first warp before its exit. -/
theorem sfull_finished (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hsf : SFullFacts L X) (hx : ExitFacts P L X) (hS : Score.SFullHandoff L X)
    (hspin : ∀ w pc m q acq sc, X.get w = some ⟨pc, .wait m q true acq sc⟩ →
      ∃ exit, kernel.CanonicalSpin pc exit)
    {g jc pc st c : Nat} {sp : TcCommit.Spec} {r : Fin 16} (hg : g < L.threads) (hst : st < 2)
    (he : X.get (g, jc) = some ⟨pc, .tc (.commit sp)⟩)
    (htg : TcCommit.target sp r = some (sFullBar L c st)) (hex : CtaExited L X c) :
    SharedFinished L kernel asms X (.async (g, jc) (.tcNotify r)) c := by
  obtain ⟨hw12, hlc, hlead, hmb⟩ := hsf.s_commit hg hst he htg
  have hcg : c / 2 = ctaOf L g / 2 := by unfold leadCta at hlc; omega
  have hc : c < L.grid := pair_lt hpre (cta_lt hg) hcg
  obtain ⟨hh, hch, hwh⟩ := lane_place hpre hc (w := 4 * st) (by omega)
  set h := c * L.block + 32 * (4 * st)
  have hws : warpOf L h / 4 = st := by rw [hwh]; omega
  obtain ⟨kh, pch, hkh⟩ := exit_of_exited hex hh hch
  have hu := hx.soft_exit hh (by omega) hkh
    (u := ((X.tr g).take jc).countP (commitsTo sp.mbar)) (by
      rw [workOf_pair (g := g) hpre (by rw [hch]; exact hcg)]
      exact hx.sfull_commit hg hst he hmb)
  obtain ⟨j, pcj, pj, acq, sc, hjk, hget, hcnt⟩ :=
    MbarRing.UnitHandoff.exists_poll (m := sFullBar L (ctaOf L h) (warpOf L h / 4)) hu
  obtain ⟨⟨xg, xj⟩, s', rank', ws, ⟨pcx, hxget⟩, -, hmbx, hcntx, htgx, hrank, hwo, -⟩ :=
    hS hh (by omega) hget
  have hxg := V5.Frame.lt_of_get hX hxget
  rw [hch, hws] at htgx hwo
  rw [hws] at hmbx hcntx
  obtain ⟨hwx, hlcx, hleadx, -⟩ := hsf.s_commit hxg hst hxget htgx
  have e1 : ctaOf L xg = ctaOf L g := hlcx.symm.trans hlc
  obtain ⟨rfl, rfl⟩ := commit_eq hX hg hxg e1.symm (by rw [hw12, hwx]) hlead hleadx he hxget hmb
    (by rw [hmbx]; show sFullBar L (ctaOf L xg) st = _; rw [e1])
    (by
      unfold sCommits sPolls at hcntx
      simp only at hcntx
      rw [e1] at hcntx
      rw [hws] at hcnt
      rw [hcntx, hcnt, hmb])
  rw [hxget] at he
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.commit.injEq] at he
  obtain ⟨-, rfl⟩ := he
  obtain rfl := target_rank htgx htg
  exact notify_finished hX hspin hrank hwo hh hch hkh hjk

/-! ### The ring empty barriers -/

theorem isEmpty_ring {b : FBar} (h : b.isEmpty) : b.ring := by
  cases b <;> simp_all [FBar.ring, FBar.isEmpty]

/-- A commit's target at rank `r` is in CTA `clusterBase + r`, of the commit's cluster. -/
theorem target_cta {s : TcCommit.Spec} {r : Fin 16} {m : Loc} (h : TcCommit.target s r = some m) :
    m.cta = s.clusterBase + r.val ∧ r.val < s.clusterSize := by
  unfold TcCommit.target at h
  split_ifs at h with hr
  exact ⟨by rw [← Option.some.inj h], hr.1⟩

/-- The site-995 commit is selected by the commit-order assumption. -/
theorem commitOrder_995 : asms.any (·.commitInOrder 995) = true :=
  List.any_eq_true.mpr ⟨Assumptions.commitOrder, by simp [asms, Assumptions.all], rfl⟩

/-- A loader lane elected before an event is elected before every later one. -/
theorem leadAt_mono {g k k' : Nat} (h : LeadAt L X g k) (hk : k ≤ k') : LeadAt L X g k' := by
  obtain ⟨j, hj, rest⟩ := h
  exact ⟨j, by omega, rest⟩

/-- **A ring empty commit's arrive-on** is observed by the target CTA's elected loader lane before
its exit: through its drain on every barrier but `qEmpty 0`; through the next commit's arrive-on,
on `qEmpty 1`, for `qEmpty 0`. -/
theorem empty_finished (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hr : RingFacts L X) (htm : TmemFacts L X) (hx : ExitFacts P L X)
    (hinit : Rings.RingInit L X) (hsel : SelectedPerformed asms X)
    (hspin : ∀ w pc m q acq sc, X.get w = some ⟨pc, .wait m q true acq sc⟩ →
      ∃ exit, kernel.CanonicalSpin pc exit)
    {g jc pc c : Nat} {b : FBar} {sp : TcCommit.Spec} {r : Fin 16} (hg : g < L.threads)
    (hbE : b.isEmpty) (he : X.get (g, jc) = some ⟨pc, .tc (.commit sp)⟩)
    (htg : TcCommit.target sp r = some (b.loc L c)) (hex : CtaExited L X c) :
    SharedFinished L kernel asms X (.async (g, jc) (.tcNotify r)) c := by
  obtain ⟨-, hw12, heven, hlead, hmb, hbase, hsize, hcnt⟩ := hr.commit hg he htg (isEmpty_ring hbE)
  set bf := b.partner with hbfdef
  have hbf : bf.isFull := Rings.partner_isFull hbE
  have hbb : bf.partner = b := Rings.partner_partner' hbE
  set p := ctaOf L g / 2 with hp
  have hcg2 : ctaOf L g = 2 * p := by omega
  have H := Rings.hyp hpre hX hr htm hinit hbf p
  set S := Rings.slot L X p bf with hS
  obtain ⟨hcta, hrc⟩ := target_cta htg
  simp only [FBar.loc] at hcta
  rw [hbase, hsize] at *
  set a : Fin 2 := ⟨r.val, by omega⟩ with ha
  have hca : c = 2 * p + a.val := by rw [hcta, hcg2]
  have hcons : S.cons 0 = g := by
    show Rings.leadOf L X (2 * p) 12 = g
    rw [← hcg2, ← hw12]
    exact Rings.leadOf_eq hX hg hlead
  have hempty0 : S.empty 0 = sp.mbar := by
    show bf.partner.loc L (2 * p + 0) = _
    rw [hbb, hmb, hcg2]
    rfl
  have hemptya : S.empty a = b.loc L c := by
    show bf.partner.loc L (2 * p + a.val) = _
    rw [hbb, hca]
  set n := ((X.tr g).take jc).countP (commitsTo sp.mbar) with hn
  have hnf : n < okPolls S.full (X.tr (S.cons 0)) := by
    rw [hcons]
    have := PairTmaRing.okPolls_take_le (bf.loc L (ctaOf L g)) (X.tr g) jc
    have hfull : S.full = bf.loc L (ctaOf L g) := by
      show bf.loc L (2 * p) = _
      rw [hcg2]
    rw [hfull]
    omega
  have hnpos := H.n_pos
  obtain ⟨k, pck, al, spk, hk, hmk, hck⟩ :=
    PairTmaRing.copy_exists hX H (b := 0) hnf a (j := S.n - 1) (by omega)
  set prod := S.prod a with hprod
  have hpl := V5.Frame.lt_of_get hX hk
  obtain ⟨-, -, hw14, hleadk, -⟩ := hr.issue hpl hk hmk (Rings.isFull_ring hbf)
  have hcx : ctaOf L prod = c := by
    rw [hca]
    exact Rings.ctaOf_lead hpre a
  obtain ⟨kp, pcp, hkp⟩ := exit_of_exited hex hpl hcx
  have hlast := Execution.exit_last hX hpl hkp
  have hkk : k < kp := by
    have : k < (X.tr prod).length := len_of_get hk
    rcases Nat.lt_or_ge k kp with h | h
    · exact h
    · have hkq : k = kp := by omega
      rw [hkq, hkp] at hk
      cases hk
  have hleadkp := leadAt_mono hleadk hkk.le
  have hwait : ∀ (m : Loc) q, q < okPolls m (X.tr prod) →
      ∃ pcw pw acqw scw, X.get (prod, MbarRing.Poll.nth X m prod q) =
        some ⟨pcw, .wait m pw true acqw scw⟩ ∧ MbarRing.Poll.nth X m prod q < kp := by
    intro m q hq
    obtain ⟨pcw, pw, acqw, scw, hwget, -⟩ := MbarRing.Poll.nth_spec hq
    refine ⟨pcw, pw, acqw, scw, hwget, ?_⟩
    have : MbarRing.Poll.nth X m prod q < (X.tr prod).length := len_of_get hwget
    rcases Nat.lt_or_ge (MbarRing.Poll.nth X m prod q) kp with h | h
    · exact h
    · have hkq : MbarRing.Poll.nth X m prod q = kp := by omega
      rw [hkq, hkp] at hwget
      cases hwget
  by_cases hq0 : b = .qEmpty 0
  · have hbfq : bf = .qFull 0 := by rw [hbfdef, hq0]; rfl
    have hcop : S.n = 2 := by
      show bf.copies = 2
      rw [hbfq]
      rfl
    have huse := hr.issue_use hpl hk hmk (Rings.isFull_ring hbf)
    change ((X.tr prod).take k).countP (issuesTo S.full) / S.n + 1 =
      okPolls (bf.partner.loc L (ctaOf L prod)) ((X.tr prod).take k) at huse
    have hel : bf.partner.loc L (ctaOf L prod) = FBar.loc L (ctaOf L prod) (.qEmpty 0) := by
      rw [hbb, hq0]
    rw [hck, hcop, hel] at huse
    have hq0p : n + 1 ≤ okPolls (FBar.loc L (ctaOf L prod) (.qEmpty 0)) (X.tr prod) := by
      have := PairTmaRing.okPolls_take_le (FBar.loc L (ctaOf L prod) (.qEmpty 0)) (X.tr prod) k
      have h2 : (2 * n + (2 - 1)) / 2 = n := by omega
      rw [h2] at huse
      omega
    have hlq := hx.loader_q hpl hw14 hleadkp hkp
    have H1 := Rings.hyp hpre hX hr htm hinit (b := .qFull 1) rfl p
    set S1 := Rings.slot L X p (.qFull 1) with hS1
    have hp1 : S1.prod a = prod := rfl
    have he1a : S1.empty a = FBar.loc L (ctaOf L prod) (.qEmpty 1) := by
      show (FBar.qFull 1).partner.loc L (2 * p + a.val) = _
      rw [hcx, hca]
      rfl
    have hq1 : n + 1 < okPolls (S1.empty a) (X.tr (S1.prod a)) := by
      rw [he1a, hp1, hlq]
      omega
    obtain ⟨-, -, hub1⟩ := PairTmaRing.producer_observes hX H1 (a := a) (n := n) hq1 0
    have hcons1 : S1.cons 0 = g := hcons
    set j' := nthEv X (commitsTo (S1.empty 0)) g n with hj'
    have hnote1 : PairTmaRing.note X S1 0 a n = .async (g, j') (.tcNotify r) := by
      unfold PairTmaRing.note PairTmaRing.cm
      rw [hcons1]
      rfl
    rw [hnote1] at hub1
    have hub1' := hub1
    obtain ⟨i1, -, rec, -, -, hri, hrid, -⟩ := hub1'
    have hrec := List.mem_of_getElem? hri
    have hpres1 := object_record_present hX.tma hrec
    rw [hrid] at hpres1
    have hemp10 : S1.empty 0 = FBar.loc L (ctaOf L g) (.qEmpty 1) := by
      show (FBar.qFull 1).partner.loc L (2 * p + 0) = _
      rw [hcg2]
      rfl
    obtain ⟨pc1, sp1, he1⟩ : ∃ pc1 sp1, X.get (g, j') = some ⟨pc1, .tc (.commit sp1)⟩ := by
      cases record_source hX.tma.2.2.1 hrec with
      | commit hid he1 _ _ =>
        rw [hrid] at hid
        simp only [Ref.async.injEq] at hid
        obtain ⟨rfl, -⟩ := hid
        exact ⟨_, _, he1⟩
      | init hid _ _ | inval hid _ _ | arrive hid _ _ | wait hid _ _ | increment hid _ _ =>
        rw [hrid] at hid
        cases hid
      | tensor hid _ _ _ | arriveOn hid _ _ _ _ | bulk hid _ _ _ _ | clc hid _ _ _ _ =>
        rw [hrid] at hid
        simp only [Ref.async.injEq] at hid
        obtain ⟨-, h⟩ := hid
        cases h
    obtain ⟨hct1, hcn1⟩ := nthEv_spec_of_get he1
    have hmb1 : sp1.mbar = FBar.loc L (ctaOf L g) (.qEmpty 1) := by
      simp only [commitsTo, decide_eq_true_eq] at hct1
      rw [hct1, hemp10]
    have hmb0 : sp.mbar = FBar.loc L (ctaOf L g) (.qEmpty 0) := by rw [hmb, hq0]
    obtain ⟨h995, hnext⟩ := hx.q_next hg he hmb0
    obtain ⟨hlt, hnone⟩ := hnext he1 hmb1 (by rw [hmb1, ← hemp10, hcn1])
    have hnone' : ∀ k, jc < k → k < j' → ¬ ∃ s, X.Commit (g, k) s :=
      fun k h1 h2 ⟨s, pck, hck⟩ => hnone k h1 h2 pck s hck
    have hA : asms.any (·.commitInOrder pc) = true := by rw [h995]; exact commitOrder_995
    have hpres0 := hsel g jc j' pc sp r he hA hlt ⟨sp1, pc1, he1⟩ hnone' hpres1
    have hcn : CommitNext asms X (.async (g, jc) (.tcNotify r)) (.async (g, j') (.tcNotify r)) :=
      ⟨rfl, rfl, hlt, hpres0, hpres1, ⟨pc, sp, he, hA⟩, ⟨sp1, pc1, he1⟩, hnone'⟩
    obtain ⟨pcw, pw, acqw, scw, hwget, hwk⟩ := hwait (S1.empty a) (n + 1) hq1
    have hobs : Witness L X (.async (g, j') (.tcNotify r)) (prod, _) := Witness.of_mbarObserved
      (mbarObserved_of_waitObserves hX.tma.2.2.1 hpres1 ⟨⟨pcw, pw, hwget⟩, hub1⟩)
    obtain ⟨ex, hsp⟩ := hspin _ _ _ _ _ _ hwget
    exact SharedFinished.of_commitNext (finish := (prod, kp)) hpres0 hcn hobs
      (.single (DepStep.of_resumes L (Resumes.of_spin hwget hsp rfl hwk
        (len_of_get hkp))))
      ⟨hpl, hcx, pcp, hkp⟩
  · have hbf0 : bf ≠ .qFull 0 := by
      intro h
      apply hq0
      rw [← hbb, h]
      rfl
    have hdrain := hr.drain hpl hkp hw14 hleadkp hbf hbf0
    have htot : S.n * n + S.n ≤ (X.tr prod).countP (issuesTo S.full) := by
      have h1 := countP_take_succ (p := issuesTo S.full) hk (by simp [issuesTo, hmk])
      have h2 := countP_take_mono (issuesTo S.full) (X.tr prod)
        (show k + 1 ≤ (X.tr prod).length by omega)
      rw [List.take_length] at h2
      omega
    have hpe : okPolls (S.empty a) (X.tr prod) ≥ n + 2 := by
      have hpb : pairBase L prod = 2 * p := by
        unfold pairBase
        rw [hcx, hca]
        omega
      have hfl : bf.loc L (pairBase L prod) = S.full := by rw [hpb]; rfl
      have hel : bf.partner.loc L (ctaOf L prod) = S.empty a := by rw [hcx, hca]; rfl
      rw [hfl, hel] at hdrain
      change bf.copies * n + bf.copies ≤ _ at htot
      have : bf.copies * (n + 2) ≤ bf.copies * okPolls (S.empty a) (X.tr prod) := by
        rw [Nat.mul_add]
        omega
      exact Nat.le_of_mul_le_mul_left this hnpos
    obtain ⟨-, -, hub⟩ := PairTmaRing.producer_observes hX H (a := a) (n := n)
      (show n + 1 < okPolls (S.empty a) (X.tr prod) by omega) 0
    have hnote : PairTmaRing.note X S 0 a n = .async (g, jc) (.tcNotify r) := by
      unfold PairTmaRing.note PairTmaRing.cm
      rw [hcons, hempty0, hn, nthEv_eq he (by simp [commitsTo])]
      rfl
    rw [hnote] at hub
    obtain ⟨pcw, pw, acqw, scw, hwget, hwk⟩ := hwait (S.empty a) (n + 1) (by omega)
    have hpres : X.AsyncPresent (g, jc) (.tcNotify r) := by
      obtain ⟨i, -, rec, -, -, hri, hrid, -⟩ := hub
      have := object_record_present hX.tma (List.mem_of_getElem? hri)
      rw [hrid] at this
      exact this
    exact notify_finished hX hspin hpres ⟨⟨pcw, pw, hwget⟩, hub⟩ hpl hcx hkp hwk

/-! ### The table -/

/-- **CommitFinished**: a commit's arrive-on at each target rank completes before an exit of the
target barrier's CTA, once that CTA exited. -/
theorem commitFinished (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hr : RingFacts L X) (htm : TmemFacts L X) (ho : OFullFacts L X) (hsf : SFullFacts L X)
    (hx : ExitFacts P L X) (hinit : Rings.RingInit L X) (hO : OAcc.OFullHandoff L X)
    (hS : Score.SFullHandoff L X) (hsel : SelectedPerformed asms X)
    (hspin : ∀ w pc m q acq sc, X.get w = some ⟨pc, .wait m q true acq sc⟩ →
      ∃ exit, kernel.CanonicalSpin pc exit) :
    ∀ i (s : TcCommit.Spec) rank (m : Loc), X.Commit i s → TcCommit.target s rank = some m →
      CtaExited L X m.cta → SharedFinished L kernel asms X (.async i (.tcNotify rank)) m.cta := by
  rintro ⟨g, jc⟩ s rank m ⟨pc, he⟩ htg hex
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨b, c, rfl, hb⟩ := hx.commit_target hg he htg
  rcases hb with hbE | ⟨st, rfl | rfl⟩
  · exact empty_finished hpre hX hr htm hx hinit hsel hspin hg hbE he htg hex
  · exact sfull_finished hpre hX hsf hx hS hspin hg st.isLt he htg hex
  · exact ofull_finished hpre hX ho hx hO hspin hg st.isLt he htg hex

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Lifetime

/-! # A tensor load finishes before the CTAs it uses exit

The premise `CopyFinished` of `Safety.no_sharedLifetimeUnsafe` (`copyFinished`): a tensor load's
writes complete before an exit of its destination CTA (its loader's), and its completion before
an exit of its mbarrier's CTA (the pair's even CTA), once that CTA exited.

A copy on full barrier `b` of pair `p` (`RingFacts.issue`) is of a use whose item passed the
loop test (`AsyncFacts.copy_started`). Every lane of the even CTA's MMA warp, the ring's consumer
(`Rings.slot`) among them, made its handshake arrival before an exit of either CTA of the pair
once that CTA exited (`lane_reach`), and by then it had polled `b` for that use
(`ExitFacts.mma_full`). That poll observes the copy's release complete-tx
(`PairTmaRing.copy_observed`), an acquire at cluster scope (`RingFacts.poll`), so the completion
precedes the handshake arrival in base causality (`StageCausedBefore.of_copyRelease`), which reaches
the exit. The writes precede the completion (`AsyncWaits`), and a notified copy wrote every slot
of its box (`EffectValidity`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Lifetime
open PTX PTX.Proof PTX.Flow AsyncCopy MBarrier TmemAlloc PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

theorem thread_lt_of_cta (hpre : Pre P L mem0) {h : Nat} (hc : ctaOf L h < L.grid) :
    h < L.threads := by
  unfold ctaOf at hc
  unfold Launch.threads
  rw [hpre.block] at *
  omega

/-- **A copy's completion is caused before what reaches an exit of a CTA of its pair**: the
consumer's handshake arrival. -/
theorem notify_caused (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hr : RingFacts L X) (htm : TmemFacts L X) (ha : AsyncFacts P L X) (hx : ExitFacts P L X)
    (hi : ∀ c, HsInit L X c) (hinit : Rings.RingInit L X) {g k pc al : Nat}
    {s : TensorCopy.Spec} (he : X.get (g, k) = some ⟨pc, .tensorIssue al s⟩) {c : Nat}
    (hex : CtaExited L X c) (hc : c < L.grid) (hcg : c / 2 = ctaOf L g / 2) :
    ∃ o, X.tensor (g, k) = some o ∧ o.spec = s ∧ o.effects.notified = true ∧
      ∃ x ev, StageCausedBefore L X (.async (g, k) (.notify .load)) x ∧ X.get x = some ev ∧
        ReachesExit L X c x := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨b, c0, hbr, hm⟩ := ha.copy_ring he
  obtain ⟨hbf, hc0, -⟩ := hr.issue hg he hm hbr
  set p := ctaOf L g / 2 with hp
  have H := Rings.hyp hpre hX hr htm hinit hbf p
  have hmS : s.mbar = (Rings.slot L X p b).full := by
    rw [hm, hc0]
    rfl
  set h := (Rings.slot L X p b).cons 0 with hhdef
  obtain ⟨hch, hwh⟩ := Rings.leadOf_place (X := X) (cta := 2 * p) hpre (w := 12) (by decide)
  change ctaOf L h = 2 * p at hch
  change warpOf L h = 12 at hwh
  have h2p : 2 * p < L.grid := pair_lt hpre (cta_lt hg) (by omega)
  have hh : h < L.threads := thread_lt_of_cta hpre (by rw [hch]; exact h2p)
  obtain ⟨aa, pca, tx, cnt, haa, hreach⟩ :=
    lane_reach hpre hX htm hx hi hex hc hh hwh (by rw [hch]; omega)
  have hstart := ha.copy_started hg he hm hbf
  have hwork : workOf L h = workOf L g := by
    funext i
    unfold workOf
    rw [clusterOf_eq hpre, clusterOf_eq hpre, hch]
    omega
  have hpoll := hx.mma_full hh hwh (by rw [hch]; omega) haa hbf (by rw [hwork]; exact hstart)
  rw [hch] at hpoll
  obtain ⟨w, pcw, pw, acq, scw, hwa, hwget, hwcnt⟩ := MbarRing.UnitHandoff.exists_poll hpoll
  obtain ⟨-, -, -, -, hok⟩ := hr.poll hh hwget (Rings.isFull_ring hbf)
  obtain ⟨rfl, rfl⟩ := hok rfl
  have hfull : (Rings.slot L X p b).full = b.loc L (2 * p) := rfl
  have hc0p : c0 = 2 * p := by rw [hc0]; rfl
  have hobs := PairTmaRing.copy_observed hX H (b := 0) he hmS (j := w)
    (by rw [hfull]; exact hwget)
    (by rw [hfull, hwcnt, ← hfull, ← hmS, hm, hc0p]; rfl)
  have hsc : ScopesMeet L .cluster g .cluster h :=
    ⟨sameCluster_pair hpre hg hh (by rw [hch]; omega),
      sameCluster_pair hpre hh hg (by rw [hch]; omega)⟩
  have hpo : po X (h, w) (h, aa) :=
    po_of_source_not_access rfl hwa (len_of_get haa) (by rw [hwget]; rfl)
  have hcb := StageCausedBefore.of_copyRelease (Or.inr rfl) hobs hsc hpo
  obtain ⟨n, m, hn, -⟩ := hobs
  obtain ⟨-, o, al', hto, ⟨pco, hti⟩, -, hnot⟩ := hn
  have hspec : o.spec = s := by
    rw [hti] at he
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tensorIssue.injEq] at he
    exact he.2.2
  exact ⟨o, hto, hspec, hnot, (h, aa), _, hcb, haa, hreach⟩

/-- **CopyFinished**: a tensor load's writes complete before an exit of its destination CTA, and
its completion before an exit of its mbarrier's CTA, once that CTA exited. -/
theorem copyFinished (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hr : RingFacts L X) (hcp : RingCopies P L X) (htm : TmemFacts L X) (ha : AsyncFacts P L X)
    (hx : ExitFacts P L X) (hi : ∀ c, HsInit L X c) (hinit : Rings.RingInit L X) :
    ∀ i a (s : TensorCopy.Spec), X.TensorIssue i a s →
      (∀ x y k, (TensorTransfer.slotAt s.descriptor x y k).isSome →
        CtaExited L X s.sharedBase.cta →
        SharedFinished L kernel asms X (.async i (.write (.load x y k))) s.sharedBase.cta) ∧
      (CtaExited L X s.mbar.cta →
        SharedFinished L kernel asms X (.async i (.notify .load)) s.mbar.cta) := by
  rintro ⟨g, k⟩ al s ⟨pc, he⟩
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨b, c0, hbr, hm⟩ := ha.copy_ring he
  obtain ⟨hbf, hc0, -⟩ := hr.issue hg he hm hbr
  have hmc : s.mbar.cta = 2 * (ctaOf L g / 2) := by rw [hm, hc0]; rfl
  have hbase : s.sharedBase.cta = ctaOf L g := by
    rw [hcp.copy hg he hm hbf]
    rfl
  have notify : ∀ c, CtaExited L X c → c / 2 = ctaOf L g / 2 →
      ∃ o, X.tensor (g, k) = some o ∧ o.spec = s ∧ o.effects.notified = true ∧
        SharedFinished L kernel asms X (.async (g, k) (.notify .load)) c := by
    intro c hex hcg
    obtain ⟨o, hto, hspec, hnot, x, ev, hcb, hxe, hreach⟩ := notify_caused hpre hX hr htm ha hx hi
      hinit he hex (pair_lt hpre (cta_lt hg) hcg) hcg
    exact ⟨o, hto, hspec, hnot, SharedFinished.of_caused ⟨o, hto, hnot⟩ hcb hxe hreach⟩
  refine ⟨fun x y kk hsl hex => ?_, fun hex => ?_⟩
  · rw [hbase] at hex ⊢
    obtain ⟨o, hto, rfl, hnot, hfin⟩ := notify (ctaOf L g) hex rfl
    obtain ⟨slot, hslot⟩ := Option.isSome_iff_exists.mp hsl
    obtain ⟨v, hv⟩ := (hX.effectValidity.tensor (g, k) o hto).2.1.complete hnot slot
    have hwp : X.AsyncPresent (g, k) (.write (.load x y kk)) := ⟨o, slot, v, hto, hslot, hv⟩
    exact SharedFinished.of_stage (j := (g, k)) (q := .notify .load) hwp
      (.inr ⟨rfl, rfl, rfl, rfl, hwp, o, hto, hnot⟩) hfin
  · rw [hmc] at hex ⊢
    obtain ⟨-, -, -, -, hfin⟩ := notify _ hex (by omega)
    exact hfin

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Lifetime

/-! # A thread's uses of the other CTA of its pair finish before that CTA exits

The premise `PeerThreadFinished` of `Safety.no_sharedLifetimeUnsafe`
(`peerThreadFinished`): a thread instruction's use of a CTA other than its own (`SharedUse`)
completes before an exit of that CTA once it exited. A thread accesses only its own CTA's shared
memory (`AsyncFacts.access_own`), initializes and polls only its own CTA's barriers
(`ClusterFacts.init_site`, `ExitFacts.wait_own`), and its other uses are of the other CTA of its
pair (`AsyncFacts.mbar_pair`, the commit's CTA group):

* the handshake arrival of a lane of warp 12 on the other CTA's barrier happens before the exit of
  lane 0 of that CTA's warp 12 (`hs_baseCausality`);
* every other use (a remote arrival of a softmax, correction or MMA thread, the leader's commit
  issue) comes before its thread's second barrier-2 event (`ExitFacts.peer_bar2`), so it reaches
  an exit of the other CTA (`reach_bar2`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Lifetime
open PTX PTX.Proof PTX.Flow AsyncCopy MBarrier TmemAlloc PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- An event that is not on barrier 2 adds nothing to the count of barrier-2 events. -/
theorem barOrd_succ {g j : Nat} {ev : Event} (he : X.get (g, j) = some ev)
    (hn : Execution.isBarId 2 ev = false) : barOrd X g (j + 1) 2 = barOrd X g j 2 := by
  unfold barOrd
  rw [Stats.countP_take_succ (show (X.tr g)[j]? = some ev from he), hn]
  rfl

/-- **The use of another CTA by a thread instruction other than a handshake arrival** reaches an
exit of that CTA. -/
theorem peer_reach (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (htm : TmemFacts L X) (hs : StatsFacts L X) (hx : ExitFacts P L X)
    (hi : ∀ c, HsInit L X c) {c g j : Nat} {ev : Event} (hex : CtaExited L X c)
    (hcg : c / 2 = ctaOf L g / 2) (he : X.get (g, j) = some ev) (hp : PeerEvent L g ev) :
    ReachesExit L X c (g, j) := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨hw, hord⟩ := hx.peer_bar2 hg he hp
  have hnb : Execution.isBarId 2 ev = false := by
    rcases hp with ⟨m, tx, cnt, rel, sc, hk, -⟩ | ⟨sp, hk⟩ <;>
      · obtain ⟨pc, k⟩ := ev
        simp only at hk
        subst hk
        rfl
  exact reach_bar2 hpre hX htm hs hx hi hex (pair_lt hpre (cta_lt hg) hcg) hg hcg.symm hw
    (by rw [barOrd_succ he hnb]; exact hord)

/-- **The handshake arrival** of a lane of warp 12 on CTA `c`'s barrier happens before an exit of
`c` once `c` exited. -/
theorem hs_reach (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (htm : TmemFacts L X) (hx : ExitFacts P L X) (hi : ∀ c, HsInit L X c) {c g j pc tx cnt : Nat}
    {rel : Bool} {sc : MbarScope} (hex : CtaExited L X c)
    (he : X.get (g, j) = some ⟨pc, .arrive (hsLoc L c) tx cnt rel sc⟩) :
    ReachesExit L X c (g, j) := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨hw, hcta, -, -, huniq⟩ := htm.hs_arrive hg he rfl
  have hc : c < L.grid := by
    rw [hcta]
    exact pairCta_lt hpre (cta_lt hg)
  obtain ⟨k0, pc0, hk0⟩ := exit_of_exited hex (lane0_lt hpre hc) (cta_lane0 hpre c)
  obtain ⟨hgl, hl⟩ := lane_of_warp hpre hw
  obtain ⟨a, pca, tx', cnt', ha, hab⟩ := hs_baseCausality hpre hX htm hx (hi c) hk0 hl
  have hpg : lane0 L (pairCta c) + g % 32 = g := by
    rw [hcta, pairCta_pairCta]
    exact hgl.symm
  rw [hpg] at ha hab
  have := huniq a pca tx' cnt' true .cluster ha
  subst this
  exact ⟨(lane0 L c, k0), ⟨lane0_lt hpre hc, cta_lane0 hpre c, pc0, hk0⟩, hab⟩

/-- **PeerThreadFinished**: a thread instruction's use of another CTA completes before an exit of
that CTA once it exited. -/
theorem peerThreadFinished (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (htm : TmemFacts L X) (hs : StatsFacts L X) (hcf : ClusterFacts L X)
    (ha : AsyncFacts P L X) (hx : ExitFacts P L X) (hi : ∀ c, HsInit L X c) :
    ∀ (i : EvId) (c : Nat), SharedUse L X (.thread i) c → c ≠ ctaOf L i.1 → CtaExited L X c →
      SharedFinished L kernel asms X (.thread i) c := by
  intro i c huse hne hex
  obtain ⟨g, j⟩ := i
  rcases huse with ⟨-, ⟨a, w, hint, hsp, hcta⟩ | ⟨addr, act, hact⟩⟩ |
      ⟨i', s, hi', ⟨pc, he⟩, hgrp⟩ | ⟨_, _, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ |
      ⟨_, _, h, -⟩
  · exact absurd (hcta ▸ ha.access_own hint hsp) hne
  · have hsrc := objectAction_source
      (r := { id := .thread (g, j), action := act, reply := { state := none }, fault := none })
      hact
    cases hsrc with
    | @init g' j' pc n hid he _ =>
      simp only [Ref.thread.injEq, Prod.mk.injEq] at hid
      obtain ⟨rfl, rfl⟩ := hid
      obtain ⟨b, hm, -⟩ := hcf.init_site (V5.Frame.lt_of_get hX he) he
      exact absurd (congrArg Loc.cta hm) hne
    | inval _ he _ => exact (htm.no_inval he).elim
    | @arrive g' j' pc tx n rel sc hid he _ =>
      simp only [Ref.thread.injEq, Prod.mk.injEq] at hid
      obtain ⟨rfl, rfl⟩ := hid
      by_cases hhs : (⟨.shared, c, addr⟩ : Loc) = FBar.loc L c .dealloc
      · rw [hhs] at he
        exact SharedFinished.of_baseCausality he (hs_reach hpre hX htm hx hi hex he)
      · obtain ⟨b, c', hm, hcp⟩ := ha.mbar_pair (e := (g, j)) (.inl ⟨tx, n, rel, sc, pc, he⟩)
        have hcg : c / 2 = ctaOf L g / 2 := by
          have := congrArg Loc.cta hm
          simp only [FBar.loc] at this
          rw [this]
          exact hcp
        exact SharedFinished.of_baseCausality he (peer_reach hpre hX htm hs hx hi hex hcg he
          (.inl ⟨_, tx, n, rel, sc, rfl, hne, hhs⟩))
    | @wait g' j' pc q ok acq sc hid he _ =>
      simp only [Ref.thread.injEq, Prod.mk.injEq] at hid
      obtain ⟨rfl, rfl⟩ := hid
      exact absurd (hx.wait_own (V5.Frame.lt_of_get hX he) he) hne
    | tensor hid _ _ _ => cases hid
    | increment _ he _ => exact (htm.no_arriveOn he).elim
    | arriveOn hid _ _ _ _ => cases hid
    | bulk hid _ _ _ _ => cases hid
    | commit hid _ _ _ => cases hid
    | clc hid _ _ _ _ => cases hid
  · simp only [Ref.thread.injEq] at hi'
    subst hi'
    obtain ⟨⟨-, -, h3⟩, -⟩ := (sameCtaGroup_iff _ _ _ _).mp hgrp
    have hcg : c / 2 = ctaOf L g / 2 := by
      simp only [Launch.oneDim_clusterOfCta hpre.oneDimLaunch.1, hpre.cluster] at h3
      exact h3.symm
    exact SharedFinished.of_baseCausality he
        (peer_reach hpre hX htm hs hx hi hex hcg he (.inr ⟨s, rfl⟩))
  all_goals cases h

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Lifetime

/-! # The second P-ready objects are initialized first

`P2Init`: stage `st`'s second P-ready object of the pair led by `c` (count 8) is initialized
first, once, without fault. Its users are of its cluster (`InitFirst.Users`): the arrivals are
softmax threads of the pair led by `c`, the polls are the leader's, and no copy completes on it
(`P2Facts`). The generic `InitFirst.init_first` gives the rest, as for `InitFirst.pReadyInit`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.InitFirst
open PTX PTX.Flow PTX.Proof AsyncCopy MBarrier PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **`P2Init`**: every second P-ready object is initialized first, once, with count 8. -/
theorem p2Init (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hc : ClusterFacts L X) (htm : TmemFacts L X) (hi : InitFacts L X) (hp : P2Facts L X) :
    Score.P2Init L X := by
  intro c st _ hst
  refine init_first hpre hX hc htm hi (.pReady2 ⟨st, hst⟩) c ⟨fun hg he => ?_, fun hg he => ?_,
    fun he hm => absurd hm (hp.p2_tensor hst he)⟩
  · obtain ⟨hl, -⟩ := hp.p2_arrive hg hst he
    show _ = c / 2
    rw [← hl, leadCta]
    omega
  · obtain ⟨rfl, -⟩ := hp.p2_poll hg hst he
    rfl

end
end PTX.Kernels.FlashAttn4Fwd.Proof.InitFirst

/-! # The paired allocation covers the peer CTA's cells

The leader CTA's MMAs write and read cells of the odd CTA, whose allocation event nothing orders
before them. The reading EXT-PAIR-ALLOC-ORDER covers such an access by the odd CTA's allocation
through the paired allocation of the accessing thread's CTA (`Tmem.Pair.Covers.paired`):

* lane 0 of warp 12 of the accessing thread's CTA allocates before the access and goes on past
  the allocation (`TmemLife.allocAt`), so its allocation is covered (DEP-TMEM-ALLOC-WAIT): it
  is a request of a pairing, whose other request is recorded in the history of the other CTA of
  the pair (`HistoriesOk`), the cell's CTA;
* both requests are allocations (their requests are compatible); the recorded allocation is of
  all 512 columns at column 0 (`alloc_zero`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof Tmem.Pair PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace PairAlloc

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **The other request of a pairing covers its CTA's cells**: the record of request `s`, paired
with the allocation request `p` an event of which happens before `e`, covers every cell of the
first 512 columns of `s`'s CTA for `e` through the pairing. -/
theorem covers_of_pair (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (htm : TmemFacts L X) {q : WarpRequest × WarpRequest}
    (hq : q ∈ X.tmemPairing) {p s : WarpRequest} (hps : (q.1 = s ∧ q.2 = p) ∨ (q.2 = s ∧ q.1 = p))
    (hcomp : compatible p.request s.request = true) {n : Nat} (hpn : p.request = .alloc n)
    {r : Requests} (hr : r ∈ X.tmemHistory s.cta)
    (hrs : r.own = s) {e : EvId} {lane : Fin 32} (hhb : baseCausality L X (p.event L lane) e)
    {cell : TcMma.Cell} (hc : cell.cta = s.cta) (hcol : cell.column < 512) :
    Covers L X r cell.cta e cell.column := by
  have hto := TmemAlloc.warpOps hpre htm
  obtain ⟨m, hsn⟩ : ∃ m, s.request = .alloc m := by
    rw [hpn] at hcomp
    cases hs : s.request <;> simp_all [compatible]
  obtain ⟨-, -, -, hreq, -⟩ := record_info hX hto hr
  rw [hrs, hsn] at hreq
  obtain ⟨c, hac⟩ := Tmem.Action.request_eq_alloc hreq
  obtain ⟨rfl, rfl⟩ := alloc_zero hX hto hr _ _ hac
  refine Covers.paired ⟨512, 0, hac, by rw [hc, hrs], Nat.zero_le _, by omega, q, hq, p, ?_,
    lane, hhb⟩
  rw [hrs]
  exact hps

/-- **A peer cell is covered through the paired allocation**: if lane 0 of warp 12 of CTA `c`
allocates before `e` and goes on past the allocation, then every cell of the first 512 columns
of the other CTA of `c`'s pair is covered for `e` by that CTA's allocation, through the
pairing. -/
theorem coversPeer (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (htm : TmemFacts L X) {e : EvId} {c j pc n : Nat}
    {grp : CtaGroup} {dst : Option Loc}
    (hal : X.get (TmemAlloc.lane0 L c, j) = some ⟨pc, .tc (.resource grp dst (.alloc n))⟩)
    (hlen : j + 1 < (X.tr (TmemAlloc.lane0 L c)).length)
    (hhb : baseCausality L X (TmemAlloc.lane0 L c, j) e) {cell : TcMma.Cell}
    (hpair : cell.cta / 2 = c / 2) (hne : cell.cta ≠ c) (hcol : cell.column < 512) :
    ∃ cta r, r ∈ X.tmemHistory cta ∧ Covers L X r cell.cta e cell.column := by
  have hto := TmemAlloc.warpOps hpre htm
  have hblock := hpre.block
  obtain ⟨ws, hws, w, hw, lane, hl⟩ :=
    hX.tmemPairBlocking.covered ⟨pc, _, _, _, hal, trivial⟩ hlen
  rcases hws with ⟨k, x, hx, hg, rfl⟩ | ⟨q, hq, rfl⟩
  · rw [List.mem_singleton.mp hw] at hl
    obtain ⟨-, -, hg2, -⟩ := record_info hX hto hx
    rw [hg] at hg2
    cases hg2
  obtain ⟨hv, ⟨a, ha, ha1, -⟩, b, hbm, hb1, -⟩ := hX.tmemPair.2.1 q hq
  obtain ⟨-, hv1, hv2, ⟨⟨-, -, hcl⟩, -⟩, hne12, -, hcomp⟩ := hv
  have hq12 : q.1.cta / 2 = q.2.cta / 2 := by
    simpa only [Launch.oneDim_clusterOfCta hpre.oneDimLaunch.1, hpre.cluster] using hcl
  -- the participating request is of CTA `c`, its event that of `hal`
  have hwc : ∀ {v : WarpRequest}, v.Valid L X .two → v.event L lane = (TmemAlloc.lane0 L c, j) →
      v.cta = c ∧ v.request = .alloc n := by
    intro v hvv hvl
    have h1 := (WarpRequest.event_props hvv lane).1
    rw [hvl] at h1
    have he := hvv.2.2.1 lane
    rw [hvl, hal] at he
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.resource.injEq] at he
    refine ⟨?_, he.2.2.2.symm⟩
    rw [← h1]
    simp only [TmemAlloc.lane0]
    rw [hblock]
    omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · obtain ⟨hc1, hn1⟩ := hwc hv1 hl
    have hcs : cell.cta = q.2.cta := by omega
    have hcomp' : compatible q.1.request q.2.request = true := hcomp
    exact ⟨q.2.cta, b, hbm, covers_of_pair hpre hX htm hq (.inr ⟨rfl, rfl⟩) hcomp' hn1 hbm hb1
      (by rw [hl]; exact hhb) hcs hcol⟩
  · obtain ⟨hc2, hn2⟩ := hwc hv2 hl
    have hcs : cell.cta = q.1.cta := by omega
    have hcomp' : compatible q.2.request q.1.request = true := by
      rw [hn2] at hcomp ⊢
      cases h1 : q.1.request <;> simp_all [compatible]
    exact ⟨q.1.cta, a, ha, covers_of_pair hpre hX htm hq (.inl ⟨rfl, rfl⟩) hcomp' hn2 ha ha1
      (by rw [hl]; exact hhb) hcs hcol⟩

end PairAlloc

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # Barrier 2 and the deallocation handshake

Barrier 2 is a named barrier of the warps 0-12 of each CTA with the operand 416 (`shape`,
`sources`: `TmemLifeFacts.bar2_warp`, `StatsFacts.bar_form`). From it:

* **Every member arrives** (`member`): once a thread of a CTA has passed its `bar.sync 2` of
  ordinal `o < 2`, every thread of warps 0-12 of the CTA has its barrier-2 event of ordinal `o`
  (`NamedBar.Sources.member_arrival_any`; a thread that exits has two such events before its
  exit, `TmemLifeFacts.exit_bar2`).
* **Barrier 2 orders** (`bar2_baseCausality`): what a thread did before its barrier-2 event of
  ordinal `o` happens before what a thread of its CTA does after its `bar.sync 2` of ordinal `o`
  (`NamedBar.Sources.arrive_sync_baseCausality`).
* **The `tcgen05` events precede the second generation** (`wait_lt`): a softmax or correction
  `tcgen05` event (a load, a store, a `wait::ld` or a `wait::st`) comes before the thread's
  barrier-2 event of ordinal 1.
* **The handshake** (`peer_chain`): a deallocation of a thread of CTA `c` follows its successful
  poll of `c`'s handshake barrier, which observes the release arrival of lane 0 of warp 12 of the
  other CTA (`TmemAlloc.observes`); that arrival follows the lane's `bar.sync 2` of ordinal 1
  (`TmemLifeFacts.hs_release`), and the arrival and the poll synchronize (MEM-MBAR-SYNCHRONIZES, at
  the cluster scope of the assumption `clusterMbar`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace TmemLife

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- Barrier 2's group: the warps 0-12 of a CTA, with the operand 416. -/
theorem shape (hpre : Pre P L mem0) : NamedBar.Shape L (some 416) (Finset.range 13) 2 where
  pos := by simp
  target := by simp [CtaBarrier.target]
  bound w hw := by
    rw [hpre.block]
    have := Finset.mem_range.mp hw
    omega
  id_lt := by decide

/-- The operand of a barrier-2 event is 416. -/
theorem bar2_cnt (hst : StatsFacts L X) {g i pc : Nat} {cnt : Option Nat} {m : BarMode}
    (hg : g < L.threads) (he : X.get (g, i) = some ⟨pc, .bar 2 cnt m⟩) : cnt = some 416 := by
  rcases hst.bar_form hg he with ⟨-, h⟩ | ⟨-, ⟨-, h, -⟩ | ⟨h8, -, h | h, -⟩⟩
  · exact h
  all_goals omega

/-- Barrier 2's arrivals are its group's. -/
theorem sources (hst : StatsFacts L X) (hl : TmemLifeFacts L X) :
    NamedBar.Sources L X (some 416) (Finset.range 13) 2 := by
  rintro ⟨g, i⟩ pc cnt ⟨m, he⟩ hg
  exact ⟨Finset.mem_range.mpr (hl.bar2_warp hg he), bar2_cnt hst hg he⟩

/-- **Every member arrives**: once a thread has passed its `bar.sync 2` of ordinal `o < 2`, every
thread of warps 0-12 of its CTA has its barrier-2 event of ordinal `o`. -/
theorem member (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hst : StatsFacts L X) (hl : TmemLifeFacts L X) {g b o after : Nat} (hs : Bar2Sync X g b o)
    (hba : b < after) (hal : after < (X.tr g).length) (ho : o < 2) {h : Nat}
    (hcta : ctaOf L h = ctaOf L g) (hw : warpOf L h < 13) :
    ∃ i pc m, X.get (h, i) = some ⟨pc, .bar 2 (some 416) m⟩ ∧ barOrd X h i 2 = o := by
  obtain ⟨pc, hget, hord⟩ := hs
  obtain ⟨i, pc', m, hi, hc⟩ := NamedBar.Sources.member_arrival_any hX (sources hst hl)
    (shape hpre) (f := (g, b)) hget (by dsimp only; omega) (g := h) hcta
    (Finset.mem_range.mpr hw) (fun ⟨j, pcx, hx⟩ => by
      have hh := V5.Frame.lt_of_get hX hx
      have h2 := hl.exit_bar2 hh hw hx
      obtain ⟨y, pcy, cnt, my, -, hy, hyo⟩ :=
        Stats.exists_bar (X := X) (g := h) (x := j) (c := o) (id := 2) (by omega)
      rw [bar2_cnt hst hh hy] at hy
      exact ⟨y, pcy, my, hy, hyo.trans hord.symm⟩)
  exact ⟨i, pc', m, hi, hc.trans hord⟩

/-- **Barrier 2 orders**: what a thread did before its barrier-2 event of ordinal `o` happens
before what a thread of its CTA does after its `bar.sync 2` of ordinal `o`. -/
theorem bar2_baseCausality (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hst : StatsFacts L X) (hl : TmemLifeFacts L X) {h i pc g b o before after : Nat}
    {cnt : Option Nat} {m : BarMode} (hi : X.get (h, i) = some ⟨pc, .bar 2 cnt m⟩)
    (hio : barOrd X h i 2 = o) (hs : Bar2Sync X g b o) (hcta : ctaOf L h = ctaOf L g)
    (hbefore : before < i) (hba : b < after) (hal : after < (X.tr g).length) :
    baseCausality L X (h, before) (g, after) := by
  obtain ⟨pcb, hget, hord⟩ := hs
  exact NamedBar.Sources.arrive_sync_baseCausality hX (sources hst hl) (shape hpre)
    ⟨V5.Frame.lt_of_get hX hi, V5.Frame.lt_of_get hX hget, hcta⟩ hi hget (by omega)
    (hio.trans hord.symm) hbefore hba hal

/-- **The `tcgen05` events precede the second generation**: a softmax or correction `tcgen05`
event comes before the thread's barrier-2 event of ordinal 1. -/
theorem wait_lt (hl : TmemLifeFacts L X) {h k pc i pci : Nat} {wk : TcKind}
    {cnt : Option Nat} {m : BarMode} (hh : h < L.threads) (h12 : warpOf L h < 12)
    (hk : X.get (h, k) = some ⟨pc, .tc wk⟩)
    (hi : X.get (h, i) = some ⟨pci, .bar 2 cnt m⟩) (hio : barOrd X h i 2 = 1) : k < i := by
  have hw := hl.wait_bar2 hh h12 hk
  rcases Nat.lt_trichotomy k i with hlt | rfl | hgt
  · exact hlt
  · rw [hk] at hi
    cases hi
  · have := Stats.barOrd_lt hi hgt
    omega

/-- The CTA of lane 0 of warp 12 of CTA `c`. -/
theorem lane0_cta (hpre : Pre P L mem0) (c : Nat) : ctaOf L (TmemAlloc.lane0 L c) = c := by
  unfold ctaOf TmemAlloc.lane0
  rw [hpre.block]
  omega

/-- The warp of lane 0 of warp 12 of CTA `c`. -/
theorem lane0_warp (hpre : Pre P L mem0) (c : Nat) : warpOf L (TmemAlloc.lane0 L c) = 12 := by
  unfold warpOf TmemAlloc.lane0
  rw [hpre.block]
  omega

/-- **The handshake**: a deallocation of a thread of CTA `c` happens after an event, past its
`bar.sync 2` of ordinal 1, of lane 0 of warp 12 of the other CTA of the pair. -/
theorem peer_chain (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (htm : TmemFacts L X) (hl : TmemLifeFacts L X) {g k pc a n : Nat} {grp : CtaGroup}
    {dst : Option Loc} (hd : X.get (g, k) = some ⟨pc, .tc (.resource grp dst (.dealloc a n))⟩)
    (hi : TmemAlloc.HsInit L X (ctaOf L g)) :
    ∃ y b, Bar2Sync X (TmemAlloc.lane0 L (pairCta (ctaOf L g))) b 1 ∧ b < y ∧
      y < (X.tr (TmemAlloc.lane0 L (pairCta (ctaOf L g)))).length ∧
      baseCausality L X (TmemAlloc.lane0 L (pairCta (ctaOf L g)), y) (g, k) := by
  have hg := V5.Frame.lt_of_get hX hd
  obtain ⟨w, hwk, pcw, p, hw⟩ := hl.dealloc_wait hg hd
  obtain ⟨-, -, rfl⟩ := htm.hs_wait hg hw rfl
  have hu := TmemAlloc.observes hpre hX htm hi hw (l := 0) (by decide)
  simp only [Nat.add_zero] at hu
  have hxl := update_thread_old hX.tma.2.2.1 hu
  dsimp only at hxl
  have hev : X.get (_, _) = some _ := List.getElem?_eq_getElem hxl
  obtain ⟨pcx, tx, cx, rel, sc, hx⟩ := TmemAlloc.get_arriveIdx hev
  rw [hx] at hev
  have hxg := V5.Frame.lt_of_get hX hev
  obtain ⟨rfl, rfl, b, hby, hbs⟩ := hl.hs_release hxg hev
  have hlead : leadCta (ctaOf L (TmemAlloc.lane0 L (pairCta (ctaOf L g)))) =
      leadCta (ctaOf L g) := by
    rw [lane0_cta hpre]
    unfold leadCta pairCta
    omega
  refine ⟨_, b, hbs, hby, hxl, .single (.inr (.inr (.inl ⟨_, (g, w), _, .cluster, .cluster,
    ⟨tx, cx, pcx, hev⟩, ⟨⟨pcw, 0, hw⟩, hu⟩, ⟨Score.sameCluster_of_pair hpre hxg hg hlead,
      Score.sameCluster_of_pair hpre hg hxg hlead.symm⟩, rfl, hwk, len_of_get hd, rfl,
    le_refl _⟩)))⟩

end TmemLife

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The lifetime of the Tensor Memory allocation

The three protocol premises of the Tensor Memory access branch (`Safety/TcAccess`), stated here
by their bodies (`Safety.AllocBefore`, `Safety.MmaDoneDealloc`, `Safety.WaitDealloc`):

* **WaitDealloc** (`waitDealloc`): a softmax or correction `tcgen05` event comes before the
  thread's barrier-2 event of ordinal 1 (`wait_lt`), which every thread of warps 0-12 of the CTA
  makes once warp 12 of the CTA has passed its `bar.sync 2` of ordinal 1 (`member`), and what the
  thread did before that event happens before the deallocation. In the thread's own CTA the
  deallocation follows that `bar.sync`; in the other CTA it follows the handshake, whose arrival
  by lane 0 of warp 12 follows that lane's `bar.sync` (`peer_chain`).
* **MmaDoneDealloc** (`mmaDoneDealloc`): an MMA is in an item of its cluster
  (`TmemLifeFacts.mma_item`: the work item of its O-full commits of a stage); lane 0 of warp 8
  (a correction thread) of the deallocating CTA, at its barrier-2 event of ordinal 1, has polled
  that stage's O-full object once per item (`corr_items`), so one of its polls observes the
  commit after the MMA (`OAcc.OFullHandoff`, `oFull_done`) and comes before the barrier-2 event,
  which comes before the deallocation.
* **AllocBefore** (`allocOwn`): every access follows its thread's `bar.sync 2` of ordinal 0
  (`TmemLifeFacts.tc_sync`, `mma_sync`); lane 0 of warp 12 of the thread's CTA made its
  barrier-2 event of ordinal 0 (`member`) after its allocation (`bar2_alloc`) (`allocAt`). For an
  access of a cell of the thread's own CTA this is the cell's allocation. An MMA's access of a
  cell of the other CTA of the pair (the leader's MMAs write and read both CTAs' scores and
  accumulators) is covered through the paired allocation instead (`Protocol/PairAlloc`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow TcMma Tmem.Pair PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace TmemLife

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **WaitDealloc**: a deallocation of the pair of a softmax or correction thread comes after
the thread's barrier-2 event of ordinal 1, which follows each of its `tcgen05` events; what the
thread did before that event happens before the deallocation. -/
theorem waitDealloc (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hst : StatsFacts L X) (htm : TmemFacts L X) (hl : TmemLifeFacts L X)
    (hi : ∀ cta, TmemAlloc.HsInit L X cta) :
    ∀ {h k pc pc' a n : Nat} {wk : TcKind} {d : EvId} {grp : CtaGroup} {dst : Option Loc},
      h < L.threads → warpOf L h < 12 → X.get (h, k) = some ⟨pc, .tc wk⟩ →
      X.get d = some ⟨pc', .tc (.resource grp dst (.dealloc a n))⟩ →
      ctaOf L d.1 / 2 = ctaOf L h / 2 → ∃ b, NonTcAfter X h k b ∧ ∀ e < b, baseCausality L X (h,
          e) d := by
  intro h k pc pc' a n wk d grp dst hh h12 hk hd hpair
  obtain ⟨g, kd⟩ := d
  dsimp only at hpair
  have hg := V5.Frame.lt_of_get hX hd
  have hdl := len_of_get hd
  dsimp only at hdl
  by_cases hc : ctaOf L h = ctaOf L g
  · obtain ⟨b, hbk, hbs⟩ := hl.dealloc_sync hg hd
    obtain ⟨i, pci, m, hi', hio⟩ := member hpre hX hst hl hbs hbk hdl (by decide) hc (by omega)
    exact ⟨i, ⟨wait_lt hl hh h12 hk hi' hio, _, hi', fun _ h => (nomatch h),
      fun _ h => (nomatch h)⟩,
      fun e he => bar2_baseCausality hpre hX hst hl hi' hio hbs hc he hbk hdl⟩
  · have hpc : pairCta (ctaOf L g) = ctaOf L h := by
      unfold pairCta
      omega
    obtain ⟨y, b, hbs, hby, hyl, hyd⟩ := peer_chain hpre hX htm hl hd (hi _)
    rw [hpc] at hbs hyl hyd
    have hc' : ctaOf L h = ctaOf L (TmemAlloc.lane0 L (ctaOf L h)) := (lane0_cta hpre _).symm
    obtain ⟨i, pci, m, hi', hio⟩ := member hpre hX hst hl hbs hby hyl (by decide) hc' (by omega)
    exact ⟨i, ⟨wait_lt hl hh h12 hk hi' hio, _, hi', fun _ h => (nomatch h),
      fun _ h => (nomatch h)⟩,
      fun e he => (bar2_baseCausality hpre hX hst hl hi' hio hbs hc' he hby hyl).trans hyd⟩

/-- An MMA before the commit that a correction poll of the O-full object observes is done before
every event the poll happens before. -/
theorem oFull_done (ht : ScoreFacts L X) (hO : OAcc.OFullHandoff L X) {h j pc p st : Nat}
    {acq : Bool} {sc : MbarScope} (hh : h < L.threads) (h8 : 8 ≤ warpOf L h)
    (h12 : warpOf L h < 12) (hst : st < 2)
    (hget : X.get (h, j) = some ⟨pc, .wait (oFullBar L (ctaOf L h) st) p true acq sc⟩)
    {x : EvId} (hx : IsMma X x) (hc : leadCta (ctaOf L x.1) = leadCta (ctaOf L h))
    (hu : OAcc.oCommits L X x.1 st x.2 ≤ okPolls (oFullBar L (ctaOf L h) st) ((X.tr h).take j))
    {d : EvId} (hd : baseCausality L X (h, j) d) : DoneBefore L X x d := by
  obtain ⟨y, s, rank, ws, hcom, hcy, hmbar, hcnt, htgt, hrank, hobs, hsc⟩ :=
    hO hh h8 h12 hst hget
  have hthr : x.1 = y.1 := ht.tc_one hx (.inr ⟨s, hcom⟩) (hc.trans hcy.symm)
  obtain ⟨pcy, hy⟩ := hcom
  have hlt : x.2 < y.2 := by
    obtain ⟨_, _, _, _, _, hxp⟩ := hx.get
    by_contra hle
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hle) with hlt | heq
    · have h1 := V5.Core.countP_take_succ (p := commitsTo (oFullBar L (ctaOf L y.1) st)) hy
        (by simp [commitsTo, hmbar])
      have h2 := countP_take_mono (commitsTo (oFullBar L (ctaOf L y.1) st)) (X.tr y.1)
        (show y.2 + 1 ≤ x.2 by omega)
      unfold OAcc.oCommits at hcnt hu
      rw [hthr] at hu
      omega
    · have hxy : y = x := Prod.ext hthr.symm heq
      rw [hxy, hxp] at hy
      cases hy
  refine .inl ⟨(h, j), ws, ⟨.async y (.tcNotify rank), oFullBar L (ctaOf L h) st,
    ⟨y, s, rank, rfl, ⟨hthr, hlt, .inl hx, s, pcy, hy⟩, ⟨pcy, hy⟩, htgt, hrank⟩, hobs⟩, ?_, hd⟩
  rw [hthr]
  exact hsc

/-- **MmaDoneDealloc**: every MMA is done before every deallocation of its pair. -/
theorem mmaDoneDealloc (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hst : StatsFacts L X) (ht : ScoreFacts L X) (hO : OAcc.OFullHandoff L X)
    (hl : TmemLifeFacts L X) :
    ∀ {i d : EvId} {pc a n : Nat} {grp : CtaGroup} {dst : Option Loc}, IsMma X i →
      X.get d = some ⟨pc, .tc (.resource grp dst (.dealloc a n))⟩ →
      ctaOf L d.1 / 2 = ctaOf L i.1 / 2 → DoneBefore L X i d := by
  intro i d pc a n grp dst hi hd hpair
  obtain ⟨g, k⟩ := d
  dsimp only at hpair
  have hg := V5.Frame.lt_of_get hX hd
  have hdl := len_of_get hd
  dsimp only at hdl
  have hblock := hpre.block
  obtain ⟨b, hbk, hbs⟩ := hl.dealloc_sync hg hd
  -- lane 0 of warp 8, a correction thread of the deallocating CTA
  have hhc : ctaOf L (ctaOf L g * L.block + 256) = ctaOf L g := by
    unfold ctaOf
    rw [hblock]
    omega
  have hw8 : warpOf L (ctaOf L g * L.block + 256) = 8 := by
    unfold warpOf
    rw [hblock]
    omega
  have hhl : ctaOf L g * L.block + 256 < L.threads := by
    have h1 : g < L.grid * 512 := by rw [← hblock]; exact hg
    unfold ctaOf Launch.threads
    rw [hblock]
    omega
  obtain ⟨ib, pci, m, hib, hio⟩ := member hpre hX hst hl hbs hbk hdl (by decide) hhc
    (by omega)
  obtain ⟨st, hst2, hwork⟩ := hl.mma_item hi
  have hwork' : workOf L (ctaOf L g * L.block + 256) (oFullCommits L X i.1 st i.2) < totOf L := by
    have hcl : clusterOf L (ctaOf L g * L.block + 256) = clusterOf L i.1 := by
      unfold clusterOf
      simp only [Launch.oneDim_clusterOfCta hpre.oneDimLaunch.1, hpre.cluster, hhc]
      omega
    unfold workOf
    rw [hcl]
    exact hwork
  have hcnt := hl.corr_items hhl (by omega) (by omega) hib hio hst2 hwork'
  obtain ⟨j, pcj, p, acq, sc, hjb, hget, hokj⟩ := MbarRing.UnitHandoff.exists_poll hcnt
  have hlead : leadCta (ctaOf L i.1) = leadCta (ctaOf L (ctaOf L g * L.block + 256)) := by
    rw [hhc]
    unfold leadCta
    omega
  exact oFull_done ht hO hhl (by omega) (by omega) hst2 hget hi hlead (le_of_eq hokj.symm)
    (bar2_baseCausality hpre hX hst hl hib hio hbs hhc hjb hbk hdl)

/-- **The allocation of the accessing thread's CTA**: lane 0 of warp 12 of the CTA of the thread
of a Tensor Memory access allocates before the access, and goes on past the allocation. -/
theorem allocAt (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hst : StatsFacts L X) (ht : ScoreFacts L X) (hl : TmemLifeFacts L X) {e : EvId}
    {cell : Cell} (hacc : Access L X e cell) :
    ∃ j pc grp dst n, X.get (TmemAlloc.lane0 L (ctaOf L e.1), j) =
        some ⟨pc, .tc (.resource grp dst (.alloc n))⟩ ∧
      j + 1 < (X.tr (TmemAlloc.lane0 L (ctaOf L e.1))).length ∧
      baseCausality L X (TmemAlloc.lane0 L (ctaOf L e.1), j) e := by
  obtain ⟨g, k⟩ := e
  dsimp only
  have hk : ∃ b < k, Bar2Sync X g b 0 ∧ k < (X.tr g).length := by
    have hm : ∀ {d s acc mask}, X.MmaIssue (g, k) d s acc mask →
        ∃ b < k, Bar2Sync X g b 0 ∧ k < (X.tr g).length := fun hi => by
      obtain ⟨b, hb, hs⟩ := hl.mma_sync ⟨_, _, _, _, hi⟩
      exact ⟨b, hb, hs, IsMma.lt ⟨_, _, _, _, hi⟩⟩
    rcases hacc with (hc | ⟨d, s, mask, row, col, hi, -⟩ | ⟨d, s, acc, mask, index, b, hi, -⟩) |
        ⟨j, a, vals, sh, hld, -, -⟩ | ⟨a, vals, sh, j, hst', -, -⟩ | ⟨a, src, cta, idx, hcp, -⟩ |
        ⟨sp, hsh, -⟩ | ⟨sp, hsh, -⟩
    · obtain ⟨d, s, acc, mask, -, -, hi, -⟩ := id hc
      exact hm hi
    · exact hm hi
    · exact hm hi
    · obtain rfl := ht.tc_shape (.inl hld)
      obtain ⟨hh, h12⟩ := ht.tc_role (.inl hld)
      obtain ⟨b, hb, hs⟩ := hl.tc_sync hh h12 (.inl hld)
      exact ⟨b, hb, hs, Score.TLd.lt hld⟩
    · obtain rfl := ht.tc_shape (.inr hst')
      obtain ⟨hh, h12⟩ := ht.tc_role (.inr hst')
      obtain ⟨b, hb, hs⟩ := hl.tc_sync hh h12 (.inr hst')
      exact ⟨b, hb, hs, Score.TSt.lt hst'⟩
    · exact absurd hcp (ht.no_cp _ _)
    · exact absurd hsh (ht.no_shift _ _)
    · exact absurd hsh (ht.no_shift _ _)
  obtain ⟨b, hbk, hbs, hkl⟩ := hk
  have hc' : ctaOf L (TmemAlloc.lane0 L (ctaOf L g)) = ctaOf L g := lane0_cta hpre _
  obtain ⟨i, pci, m, hi, hio⟩ := member hpre hX hst hl hbs hbk hkl (by decide) hc'
    (by rw [lane0_warp hpre]; decide)
  obtain ⟨j, hji, pca, grp, dst, n, hj⟩ :=
    hl.bar2_alloc (V5.Frame.lt_of_get hX hi) (lane0_warp hpre _) hi
  have hil := len_of_get hi
  dsimp only at hil
  exact ⟨j, pca, grp, dst, n, hj, by omega, bar2_baseCausality hpre hX hst hl hi hio hbs hc' hji hbk
      hkl⟩

/-- **AllocBefore at the accessing thread's CTA**: lane 0 of warp 12 of the CTA of an access of a
cell of that CTA allocates before the access, and goes on past the allocation. -/
theorem allocOwn (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hst : StatsFacts L X) (ht : ScoreFacts L X) (hl : TmemLifeFacts L X) {e : EvId}
    {cell : Cell} (hacc : Access L X e cell) (hcta : cell.cta = ctaOf L e.1) :
    ∃ j pc grp dst n, X.get (TmemAlloc.lane0 L cell.cta, j) =
        some ⟨pc, .tc (.resource grp dst (.alloc n))⟩ ∧
      j + 1 < (X.tr (TmemAlloc.lane0 L cell.cta)).length ∧
      baseCausality L X (TmemAlloc.lane0 L cell.cta, j) e := by
  rw [hcta]
  exact allocAt hpre hX hst ht hl hacc

end TmemLife

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The content of the polls inside the joint induction

The joint induction over dependency paths (`TmemReach`, `DepStep`) proves at each node `n` the
reuse paths of the P-ready, second P-ready, S-full and O-full objects that end at `n` (`Reach4`),
knowing them at every node that precedes `n` (`IH`). Inside it, a poll that precedes `n`, with
the polls of its thread before it, observes the units of its use (`contentP`, `contentS`,
`contentO`): the units
those polls observe precede `n`, so their reuse paths are the induction hypothesis
(`MbarRing.Multi.Obs.content_of_reach`).

**From an MMA lane's poll to a softmax event** (`soft_reach`): an MMA lane's poll of phase `j` of
either P-ready object of a stage precedes every softmax event of the stage in the pair with more
than `j + 1` S-full polls before it: the softmax's S-full poll of tile `j + 1` observes the commit
of tile `j + 1` (`contentS`), which follows the committing lane's election where it had polled
phase `j` of both objects (`RouteFacts.mma_commit`), and the lane takes part in that election at
the same P-ready counts (`lane_to_commit`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Flow PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
open AsyncCopy

noncomputable section

namespace Score

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {K : Kernel}
  {A : List Assumption}

/-- The reuse paths of the P-ready objects that end at node `n`. -/
@[expose] def RPn (L : Launch) (K : Kernel) (X : Execution) (n : Ref × Bool) :
    Prop :=
  ∀ c st, leadCta c = c → st < 2 → ∀ x ∈ MbarRing.Unit.S X (pReadyBar L c st) (pThread L c st),
    n = (.thread (MbarRing.Unit.it X (pReadyBar L c st) (pThread L c st) x.1 x.2), false) →
    ∀ h, mmaIn L c h → ∀ j < x.2, Relation.TransGen (DepStep L K X)
      (.thread (h, MbarRing.Poll.nth X (pReadyBar L c st) h (j + 0)), true) n

/-- The reuse paths of the second P-ready objects that end at node `n`. -/
@[expose] def RP2n (L : Launch) (K : Kernel) (X : Execution) (n : Ref × Bool) :
    Prop :=
  ∀ c st, leadCta c = c → st < 2 →
    ∀ x ∈ MbarRing.Unit.S X (pReady2Bar L c st) (p2Prod L X c st),
    n = (.thread (MbarRing.Unit.it X (pReady2Bar L c st) (p2Prod L X c st) x.1 x.2), false) →
    ∀ h, mmaIn L c h → ∀ j < x.2, Relation.TransGen (DepStep L K X)
      (.thread (h, MbarRing.Poll.nth X (pReady2Bar L c st) h (j + 0)), true) n

/-- The reuse paths of the S-full objects that end at node `n`. -/
@[expose] def RSn (L : Launch) (K : Kernel) (X : Execution) (n : Ref × Bool) :
    Prop :=
  ∀ h, h < L.threads → warpOf L h < 8 → ∀ (y : EvId) (rank : Fin 16),
    (∃ r ∈ X.objects (sFullBar L (ctaOf L h) (warpOf L h / 4)),
      r.id = .async y (.tcNotify rank) ∧ r.fault = none) →
    n = (.async y (.tcNotify rank), false) →
    ∀ j < sCommits L X y.1 (warpOf L h / 4) y.2, Relation.TransGen (DepStep L K X)
      (.thread (h, MbarRing.Poll.nth X (sFullBar L (ctaOf L h) (warpOf L h / 4)) h j), true) n

/-- The reuse paths of the O-full objects that end at node `n`. -/
@[expose] def ROn (L : Launch) (K : Kernel) (X : Execution) (n : Ref × Bool) :
    Prop :=
  ∀ h st, h < L.threads → 8 ≤ warpOf L h → warpOf L h < 12 → st < 2 →
    ∀ (y : EvId) (rank : Fin 16), (∃ r ∈ X.objects (oFullBar L (ctaOf L h) st),
      r.id = .async y (.tcNotify rank) ∧ r.fault = none) →
    n = (.async y (.tcNotify rank), false) →
    ∀ j < OAcc.oCommits L X y.1 st y.2, Relation.TransGen (DepStep L K X)
      (.thread (h, MbarRing.Poll.nth X (oFullBar L (ctaOf L h) st) h j), true) n

/-- The reuse paths of the four objects that end at node `n`. -/
@[expose] def Reach4 (L : Launch) (K : Kernel) (X : Execution) (n : Ref × Bool) :
    Prop :=
  RPn L K X n ∧ RP2n L K X n ∧ RSn L K X n ∧ ROn L K X n

/-- The induction hypothesis at node `n`. -/
@[expose] def IH (L : Launch) (K : Kernel) (X : Execution) (n : Ref × Bool) :
    Prop :=
  ∀ p ∈ nodes L X, Relation.TransGen (DepStep L K X) p n → Reach4 L K X p

set_option maxRecDepth 20000 in
/-- **The content of an MMA lane's P-ready poll** that precedes `n`. -/
theorem contentP (H : RouteCtx P L mem0 K A X) {n : Ref × Bool} (ih : IH L K X n)
    {c st y J : Nat} (hc : leadCta c = c) (hst : st < 2) (hy : mmaIn L c y)
    (hJ : J < okPolls (pReadyBar L c st) (X.tr y))
    (hpath : Relation.TransGen (DepStep L K X)
      (.thread (y, MbarRing.Poll.nth X (pReadyBar L c st) y J), true) n) (a : Fin 512) :
    (a, J) ∈ MbarRing.Unit.S X (pReadyBar L c st) (pThread L c st) ∧
      Witness L X (.thread (MbarRing.Unit.it X (pReadyBar L c st) (pThread L c st) a J))
        (y, MbarRing.Poll.nth X (pReadyBar L c st) y J) := by
  have O := pObj H.pre H.cons H.pf H.tm H.pinit hc hst
  obtain ⟨t, hS, hu, hobs⟩ :=
    (O.obs H.cons y).content_of_reach (DepStepAcyclic.of_dependency H.cons.dependency)
    (J := J) (n := n) (MbarRing.Poll.nth_present.mpr hJ)
    (fun j hj => MbarRing.Poll.enables_earlier H.spin hj hJ hpath)
    (fun x hx hxn j hj => by
      change x ∈ MbarRing.Unit.S X (pReadyBar L c st) (pThread L c st) at hx
      obtain ⟨-, ⟨pc, sc, hget⟩, -⟩ := O.S_rec hx
      exact (ih _ (thread_mem H.cons hget) hxn).1 c st hc hst x hx rfl y hy j hj) a
  change t = J at hu
  subst hu
  change (a, t) ∈ MbarRing.Unit.S X (pReadyBar L c st) (pThread L c st) at hS
  exact ⟨hS, hobs⟩

/-- **The content of a softmax thread's S-full poll** that precedes `n`. -/
theorem contentS (H : RouteCtx P L mem0 K A X) {n : Ref × Bool} (ih : IH L K X n)
    {g J : Nat} (hg : g < L.threads) (hw : warpOf L g < 8)
    (hJ : J < okPolls (sFullBar L (ctaOf L g) (warpOf L g / 4)) (X.tr g))
    (hpath : Relation.TransGen (DepStep L K X)
      (.thread (g, MbarRing.Poll.nth X (sFullBar L (ctaOf L g) (warpOf L g / 4)) g J), true) n) :
    ∃ (y : EvId) (pc : Nat) (sp : TcCommit.Spec) (rank : Fin 16),
      X.get y = some ⟨pc, .tc (.commit sp)⟩ ∧
      sp.mbar = sFullBar L (ctaOf L y.1) (warpOf L g / 4) ∧
      sCommits L X y.1 (warpOf L g / 4) y.2 = J ∧
      leadCta (ctaOf L y.1) = leadCta (ctaOf L g) ∧ rank ∈ X.tcNotified y ∧
      Witness L X (.async y (.tcNotify rank))
        (g, MbarRing.Poll.nth X (sFullBar L (ctaOf L g) (warpOf L g / 4)) g J) := by
  have hst : warpOf L g / 4 < 2 := by omega
  have hX := H.cons
  obtain ⟨G, O⟩ := fullObj hX H.tm H.scom hst (H.sinit _ _ hst) (H.sf.s_arrive hst)
    (H.sf.s_tensor hst) (fun he => (H.sf.s_poll (event_thread_lt hX he) hst he).2.2.2.1)
  obtain ⟨t, hS, hu, hobs⟩ :=
    (O.obs hX g).content_of_reach (DepStepAcyclic.of_dependency hX.dependency)
    (J := J) (n := n) (MbarRing.Poll.nth_present.mpr hJ)
    (fun j hj => MbarRing.Poll.enables_earlier H.spin hj hJ hpath)
    (fun x hx hxn j hj => by
      obtain ⟨⟨k, r, hk, hid, hf, -⟩, pc, sp, hget, -, -, hcnt⟩ := O.S_rec hx
      exact (ih _ (notify_mem hX _ hget) hxn).2.2.1 g hg hw _ _
        ⟨r, List.mem_of_getElem? hk, hid, hf⟩ rfl j (lt_of_lt_of_eq hj hcnt.symm)) 0
  change t = J at hu
  subst hu
  obtain ⟨⟨k, r, hk, hid, -, -⟩, pc, sp, hget, hm, ht, hcnt⟩ := O.S_rec hS
  have hp := object_record_present hX.tma (List.mem_of_getElem? hk)
  rw [hid] at hp
  exact ⟨_, pc, sp, _, hget, hm, hcnt, commit_lead H hget (.inl ht), hp, hobs⟩

/-- **The content of a correction thread's O-full poll** that precedes `n`. -/
theorem contentO (H : RouteCtx P L mem0 K A X) {n : Ref × Bool} (ih : IH L K X n)
    {g st J : Nat} (hg : g < L.threads) (h8 : 8 ≤ warpOf L g) (h12 : warpOf L g < 12)
    (hst : st < 2) (hJ : J < okPolls (oFullBar L (ctaOf L g) st) (X.tr g))
    (hpath : Relation.TransGen (DepStep L K X)
      (.thread (g, MbarRing.Poll.nth X (oFullBar L (ctaOf L g) st) g J), true) n) :
    ∃ (y : EvId) (pc : Nat) (sp : TcCommit.Spec) (rank : Fin 16),
      X.get y = some ⟨pc, .tc (.commit sp)⟩ ∧ sp.mbar = oFullBar L (ctaOf L y.1) st ∧
      OAcc.oCommits L X y.1 st y.2 = J ∧
      leadCta (ctaOf L y.1) = leadCta (ctaOf L g) ∧ rank ∈ X.tcNotified y ∧
      Witness L X (.async y (.tcNotify rank))
        (g, MbarRing.Poll.nth X (oFullBar L (ctaOf L g) st) g J) := by
  have hX := H.cons
  obtain ⟨G, O⟩ := fullObj hX H.tm H.ocom hst (H.oinit _ _ hst) (H.ofa.o_arrive hst)
    (H.ofa.o_tensor hst) (fun he => (H.ofa.o_poll (event_thread_lt hX he) hst he).2.2.2.1)
  obtain ⟨t, hS, hu, hobs⟩ :=
    (O.obs hX g).content_of_reach (DepStepAcyclic.of_dependency hX.dependency)
    (J := J) (n := n) (MbarRing.Poll.nth_present.mpr hJ)
    (fun j hj => MbarRing.Poll.enables_earlier H.spin hj hJ hpath)
    (fun x hx hxn j hj => by
      obtain ⟨⟨k, r, hk, hid, hf, -⟩, pc, sp, hget, -, -, hcnt⟩ := O.S_rec hx
      exact (ih _ (notify_mem hX _ hget) hxn).2.2.2 g st hg h8 h12 hst _ _
        ⟨r, List.mem_of_getElem? hk, hid, hf⟩ rfl j (lt_of_lt_of_eq hj hcnt.symm)) 0
  change t = J at hu
  subst hu
  obtain ⟨⟨k, r, hk, hid, -, -⟩, pc, sp, hget, hm, ht, hcnt⟩ := O.S_rec hS
  have hp := object_record_present hX.tma (List.mem_of_getElem? hk)
  rw [hid] at hp
  exact ⟨_, pc, sp, _, hget, hm, hcnt, commit_lead H hget (.inr ht), hp, hobs⟩

/-- **From an MMA lane's poll to a softmax event**: the lane's poll of phase `j` of either P-ready
object of stage `st` precedes every softmax event of the stage in the pair with more than `j + 1`
S-full polls before it, and what that event precedes. -/
theorem soft_reach (H : RouteCtx P L mem0 K A X) {n : Ref × Bool} (ih : IH L K X n)
    {c st h0 j g e : Nat} (hst : st < 2) (h0c : mmaIn L c h0)
    (hg : g < L.threads) (hw : warpOf L g < 8) (hgs : warpOf L g / 4 = st)
    (hgc : leadCta (ctaOf L g) = c) (he : e < (X.tr g).length)
    (hs : j + 2 ≤ sPolls L X g st e)
    (hn : Relation.ReflTransGen (DepStep L K X) (.thread (g, e), false) n) :
    Relation.TransGen (DepStep L K X)
        (.thread (h0, MbarRing.Poll.nth X (pReadyBar L c st) h0 j), true) n ∧
      Relation.TransGen (DepStep L K X)
        (.thread (h0, MbarRing.Poll.nth X (pReady2Bar L c st) h0 j), true) n := by
  subst hgs
  obtain ⟨hh0, rfl, hh12⟩ := h0c
  have hs' : j + 1 + 1 ≤ okPolls (sFullBar L (ctaOf L g) (warpOf L g / 4)) ((X.tr g).take e) :=
    hs
  have hpoll := (Relation.TransGen.single (poll_guard H he hs')).trans_left hn
  obtain ⟨y, pc, sp, rank, hy, hm, hcnt, hlead, hr, hobs⟩ :=
    contentS H ih hg hw (poll_lt he.le hs') hpoll
  obtain ⟨hY, hY12, hYl, k, pck, inst, l, hk, hel, hS, -⟩ :=
    H.rt.mma_commit ⟨pc, hy⟩ hst (.inl hm)
  obtain ⟨hP, hP2⟩ := hS hm
  obtain ⟨eh, hehl, hp1, hp2, hpath⟩ := lane_to_commit H hY hY12 hel hk (len_of_get hy) hh0
    hh12 (by rw [← hYl, hlead, hgc]) hst
  have htail : Relation.TransGen (DepStep L K X) (.thread (h0, eh), false) n :=
    hpath.trans (((Relation.TransGen.single (commit_notify hy hr)).tail
      (DepStep.of_witness L hobs)).trans hpoll)
  refine ⟨.head (poll_guard H hehl ?_) htail, .head (poll_guard H hehl ?_) htail⟩
  · change j + 1 ≤ pPolls L X h0 (warpOf L g / 4) eh
    omega
  · change j + 1 ≤ p2Polls L X h0 (warpOf L g / 4) eh
    omega

end Score

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The reuse of the P-ready, S-full and O-full objects

The reuse paths of four object families are proved together, by well-founded induction along
the dependency order (`DepStep`, DEP-ORDER) over the issues of the thread events and their commit
notifications (`reach_all`, `induction_of_acyclic`): at each node, the paths ending there
(`Reach4`), knowing them at every node that precedes it.

* **S-full** (`stepS`): the notification of the commit of tile `t` follows each softmax
  poll for a tile `j < t`: the commit follows the committing lane's poll of phase `j` of the
  P-ready object (`mma_commit`), which observes the softmax's arrival of tile `j` (`contentP`),
  which follows its S-full poll of tile `j` (`soft_p`).
* **O-full** (`stepO`): the notification of the commit of item `I` follows each correction
  poll for an item `j < I`: the commit follows the poll of phase `n (j + 1)` of the P-ready object,
  which observes the correction's arrival of that credit, which follows its O-full poll of item
  `j` (`corr_p`).
* **P-ready** (`stepP`): a softmax arrival of tile `t` follows `t + 1` S-full polls
  (`soft_reach`). A correction arrival of credit `t ≥ 1` is a rescale's, after its statistics
  `bar.sync` of an ordinal whose softmax arrival follows `t + 1` S-full polls (`soft_gen`,
  `soft_partner`, `stats_rendezvous`: a witness of the `bar.sync`, then `soft_reach`), or a final
  pass's, after its O-full poll observing the commit of the item (`contentO`), which follows the
  committing lane's election at `n (I + 1) ≥ t` P-ready polls, where every lane of the MMA warp
  takes part (`lane_to_commit`).
* **second P-ready** (`stepP2`): a softmax arrival of tile `t` on it follows `t + 1` S-full
  polls (`P2Facts.p2_arrive`, then `soft_reach`).

Exports: `pReadyReach` (`PReadyReach`), `p2Reach` (`P2Reach`), `sFullReach` (`SFullReach`),
`oFullReach` (`OAcc.OFullReach`), under the premises `RouteCtx`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Flow PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
open AsyncCopy

noncomputable section

namespace Score

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {K : Kernel}
  {A : List Assumption}

/-- An arrival of a pair's producer on its leader's object, in the form the thread facts name. -/
theorem arrive_lead {g i pc c st : Nat} {sc : MbarScope} (hc : leadCta (ctaOf L g) = c)
    (h : X.get (g, i) = some ⟨pc, .arrive (pReadyBar L c st) 0 1 true sc⟩) :
    X.get (g, i) = some ⟨pc, .arrive (pReadyBar L (leadCta (ctaOf L g)) st) 0 1 true sc⟩ := by
  rw [hc]
  exact h

/-- A producer's arrival of use `t`, at its thread. -/
theorem unit_it_eq {m : Loc} {N : Nat} {prod : Fin N → Nat} {a : Fin N} {h : Nat}
    (ha : h = prod a) (t : Nat) :
    MbarRing.Unit.it X m prod a t = (h, nthEv X (arrivesOn m) h t) := by
  subst ha
  rfl

set_option maxRecDepth 20000 in
/-- **The S-full step.** -/
theorem stepS (H : RouteCtx P L mem0 K A X) {n : Ref × Bool} (ih : IH L K X n) :
    RSn L K X n := by
  intro h hh hw y rank ⟨r, hr, hid, hf⟩ hn j hj
  subst hn
  have hX := H.cons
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
/-- **The O-full step.** -/
theorem stepO (H : RouteCtx P L mem0 K A X) {n : Ref × Bool} (ih : IH L K X n) :
    ROn L K X n := by
  intro h st hh h8 h12 hst y rank ⟨r, hr, hid, hf⟩ hn j hj
  subst hn
  have hX := H.cons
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

set_option maxRecDepth 20000 in
/-- **The P-ready step.** -/
theorem stepP (H : RouteCtx P L mem0 K A X) {n : Ref × Bool} (ih : IH L K X n) :
    RPn L K X n := by
  intro c st hc hst x hx hn h0 hh0 j hj
  subst hn
  have hX := H.cons
  obtain ⟨-, ⟨pca, sca, hga⟩, harr⟩ := (pObj H.pre hX H.pf H.tm H.pinit hc hst).S_rec hx
  set p := pThread L c st x.1 with hpdef
  set i := nthEv X (arrivesOn (pReadyBar L c st)) p x.2 with hidef
  change X.get (p, i) = _ at hga
  change arrivals _ ((X.tr p).take i) = x.2 at harr
  have hgp : p < L.threads := event_thread_lt hX hga
  have hlen : i < (X.tr p).length := len_of_get hga
  obtain ⟨hl, hrole, -⟩ := H.pf.p_arrive (g := p) (i := i) hgp hst hga
  show Relation.TransGen (DepStep L K X) _ (.thread (p, i), false)
  rcases hrole with ⟨hw, hws⟩ | ⟨h8, h12⟩
  · -- a softmax arrival of tile `x.2`
    have hsp := H.rt.soft_p (g := p) (i := i) hgp hw (by rw [hl, hws]; exact hga)
    unfold pArr at hsp
    rw [hl, hws, harr] at hsp
    exact (soft_reach H ih hst hh0 hgp hw hws hl hlen (by omega) .refl).1
  · -- a correction arrival of credit `x.2`
    obtain ⟨-, hq⟩ := H.rt.corr_p (h := p) (i := i) hgp h8 h12 hst (arrive_lead hl hga)
    have hpa : pArr L X p st i = x.2 := by unfold pArr; rw [hl]; exact harr
    rw [hpa] at hq
    rcases hq with hq | ⟨y, pcy, hyi, hyget, hG⟩ | ⟨jo, pco, po, acq, sco, hjo, hoget, hq⟩
    · omega
    · -- a rescale: the statistics partner's arrival follows `x.2 + 1` S-full polls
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
/-- **The second P-ready step.** -/
theorem stepP2 (H : RouteCtx P L mem0 K A X) {n : Ref × Bool} (ih : IH L K X n) :
    RP2n L K X n := by
  intro c st hc hst x hx hn h0 hh0 j hj
  subst hn
  have hX := H.cons
  obtain ⟨-, ⟨pca, sca, hga⟩, harr⟩ := (p2Obj H.pre hX H.p2 H.tm H.p2init hc hst).S_rec hx
  set p := p2Prod L X c st x.1 with hpdef
  set i := nthEv X (arrivesOn (pReady2Bar L c st)) p x.2 with hidef
  change X.get (p, i) = _ at hga
  change arrivals _ ((X.tr p).take i) = x.2 at harr
  have hgp : p < L.threads := event_thread_lt hX hga
  have hlen : i < (X.tr p).length := len_of_get hga
  obtain ⟨hl, hw, hws, -, -, -, -, hcnt, -⟩ := H.p2.p2_arrive (g := p) (k := i) hgp hst hga
  rw [harr] at hcnt
  show Relation.TransGen (DepStep L K X) _ (.thread (p, i), false)
  exact (soft_reach H ih hst hh0 hgp hw hws hl hlen
    (show j + 2 ≤ sPolls L X p st i by omega) .refl).2

/-- **The reuse paths of the four objects at every node.** -/
theorem reach_all (H : RouteCtx P L mem0 K A X) : ∀ n ∈ nodes L X, Reach4 L K X n :=
  induction_of_acyclic (DepStepAcyclic.of_dependency H.cons.dependency) (nodes L X) _
    (fun _ _ ih => ⟨stepP H ih, stepP2 H ih, stepS H ih, stepO H ih⟩)

set_option maxRecDepth 20000 in
/-- **PReadyReach.** -/
theorem pReadyReach (H : RouteCtx P L mem0 K A X) : PReadyReach L K A X := by
  intro c st hc hst h hh x hx j hj
  obtain ⟨-, ⟨pc, sc, hget⟩, -⟩ := (pObj H.pre H.cons H.pf H.tm H.pinit hc hst).S_rec hx
  exact (reach_all H _ (thread_mem H.cons hget)).1 c st hc hst x hx rfl h hh j hj

set_option maxRecDepth 20000 in
/-- **P2Reach.** -/
theorem p2Reach (H : RouteCtx P L mem0 K A X) : P2Reach L K A X := by
  intro c st hc hst h hh x hx j hj
  obtain ⟨-, ⟨pc, sc, hget⟩, -⟩ := (p2Obj H.pre H.cons H.p2 H.tm H.p2init hc hst).S_rec hx
  exact (reach_all H _ (thread_mem H.cons hget)).2.1 c st hc hst x hx rfl h hh j hj

/-- **SFullReach.** -/
theorem sFullReach (H : RouteCtx P L mem0 K A X) : SFullReach L K X := by
  intro h hh hw y rank ⟨r, hr, hid, hf⟩ j hj
  obtain ⟨pc, sp, hy, -⟩ := notify_rec H.cons hr hid
  exact (reach_all H _ (notify_mem H.cons rank hy)).2.2.1 h hh hw y rank ⟨r, hr, hid, hf⟩ rfl j hj

/-- **OFullReach.** -/
theorem oFullReach (H : RouteCtx P L mem0 K A X) : OAcc.OFullReach L K X := by
  intro h st hh h8 h12 hst y rank ⟨r, hr, hid, hf⟩ j hj
  obtain ⟨pc, sp, hy, -⟩ := notify_rec H.cons hr hid
  exact (reach_all H _ (notify_mem H.cons rank hy)).2.2.2 h st hh h8 h12 hst y rank
    ⟨r, hr, hid, hf⟩ rfl j hj

end Score

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The other barriers' records are fault-free

`Safety.OtherFaultFree`: the records other than initializations of the table barriers that are
neither ring nor handshake barriers do not fault (`otherFaultFree`). Each barrier is initialized
first (`InitFirst`); by its protocol:

* **S-full and O-full** (count 1): a commit object of the pair's MMA thread
  (`Score.fullObj`); its notifications are gated (`SFullGated`, `OFullGated`: the notification of
  the commit with `t ≥ 1` earlier ones is enabled by a poll with `t - 1` earlier successful ones),
  so it is fault-free (`MbarRing.Notify.Obj.fault_free`).
* **P-ready and second P-ready** (counts 512 and 8) of a pair leader: unit objects
  (`Score.pObj`, `Score.p2Obj`) with gated arrivals (`PReadyGated`, `P2Gated`), so fault-free
  (`MbarRing.Unit.Obj.fault_free`). In the other CTA of the pair nothing arrives on them (the
  producers arrive on the leader's), so their records are polls (`MbarRing.fault_free_of_polls`).
* **Statistics credit** (count 128): a gated unit object (`Stats.gate`, its gate from
  `SoftArrives` and the spinning polls).
* **Output staged and free** (counts 128 and 32) of a launched CTA: the gated unit objects of the
  output ring (`Output.unitRing`, `MbarRing.Unit.Ring.fullGate`, `emptyGate`); in a CTA beyond
  the grid nothing arrives on them.
* **Spare** barriers: no operation but their initialization names them (`SpareUnused`), and no
  copy completes on them (a copy completes on a ring barrier, `AsyncFacts.copy_ring`), so they
  have no other record.

The gates are stated for every arrival event, not only the counted ones (those with a fault-free
record): an arrival that would fault is not counted, so the reuse premises `PReadyReach`,
`P2Reach`, `SFullReach` and `OAcc.OFullReach`, stated for counted arrivals, do not exclude it.
The gate paths are the ones `TmemReach` builds for the counted arrivals; that construction does
not use that the arrival is counted, and `TmemReachGates` restates it for every arrival
(`Faults.otherFaultFree_of_route`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Flow PTX.Proof AsyncCopy MBarrier PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Faults

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {K : Kernel}
  {A : List Assumption}

/-- **The gate premise of the P-ready objects**: a producer's arrival of use `s ≥ 1` on stage
`st`'s P-ready object of the pair led by `c` is enabled by a successful poll of the object with
`s - 1` earlier ones. -/
@[expose] def PReadyGated (L : Launch) (K : Kernel) (A : List Assumption) (X : Execution) : Prop :=
  ∀ c st, leadCta c = c → st < 2 →
    MbarRing.Unit.Gated L K A X (pReadyBar L c st) 512 (Score.pThread L c st) 0

/-- **The gate premise of the second P-ready objects**, as `PReadyGated`. -/
@[expose] def P2Gated (L : Launch) (K : Kernel) (A : List Assumption) (X : Execution) : Prop :=
  ∀ c st, leadCta c = c → st < 2 →
    MbarRing.Unit.Gated L K A X (pReady2Bar L c st) 8 (Score.p2Prod L X c st) 0

/-- **The gate premise of the S-full objects**: the recorded notification on stage `st`'s S-full
object of CTA `c` of a commit of thread `g` naming its own CTA's object, with `t ≥ 1` earlier
ones, is enabled by a successful poll of the object with `t - 1` earlier ones. -/
@[expose] def SFullGated (L : Launch) (K : Kernel) (A : List Assumption) (X : Execution) : Prop :=
  ∀ c st g, st < 2 →
    MbarRing.Notify.Gated L K A X (sFullBar L c st) g (sFullBar L (ctaOf L g) st) 0

/-- **The gate premise of the O-full objects**, as `SFullGated`. -/
@[expose] def OFullGated (L : Launch) (K : Kernel) (A : List Assumption) (X : Execution) : Prop :=
  ∀ c st g, st < 2 →
    MbarRing.Notify.Gated L K A X (oFullBar L c st) g (oFullBar L (ctaOf L g) st) 0

/-- **No operation but its initialization names a spare barrier** (arrival, poll, commit target,
bulk copy, invalidation): a fact of the threads' barrier sites, none of which but the prologue's
initializations names the offsets `+176`, `+184`, `+208`, `+216`, `+224`, `+232`. -/
@[expose] def SpareUnused (L : Launch) (X : Execution) : Prop :=
  ∀ {e : EvId} {m : Loc}, X.UsesMbar e m → (¬ ∃ count, X.MbInit e m count) →
    ∀ k st c, m ≠ (FBar.spare k st).loc L c

/-- **`PReadyInit` for every CTA**: the P-ready object of any CTA is initialized first. -/
theorem pReadyInit_all (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hc : ClusterFacts L X) (htm : TmemFacts L X) (hi : InitFacts L X) (hp : PReadyFacts L X)
    (c : Nat) {st : Nat} (hst : st < 2) : PairTmaRing.InitFirst X (pReadyBar L c st) 512 := by
  refine InitFirst.init_first hpre hX hc htm hi (.pReady ⟨st, hst⟩) c ⟨fun hg he => ?_,
    fun hg he => ?_, fun he hm => absurd hm (hp.p_tensor hst he)⟩
  · obtain ⟨hl, -⟩ := hp.p_arrive hg hst he
    show _ = c / 2
    rw [← hl, leadCta]
    omega
  · obtain ⟨rfl, -⟩ := hp.p_poll hg hst he
    rfl

/-- **`P2Init` for every CTA.** -/
theorem p2Init_all (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hc : ClusterFacts L X) (htm : TmemFacts L X) (hi : InitFacts L X) (hp : P2Facts L X)
    (c : Nat) {st : Nat} (hst : st < 2) : PairTmaRing.InitFirst X (pReady2Bar L c st) 8 := by
  refine InitFirst.init_first hpre hX hc htm hi (.pReady2 ⟨st, hst⟩) c ⟨fun hg he => ?_,
    fun hg he => ?_, fun he hm => absurd hm (hp.p2_tensor hst he)⟩
  · obtain ⟨hl, -⟩ := hp.p2_arrive hg hst he
    show _ = c / 2
    rw [← hl, leadCta]
    omega
  · obtain ⟨rfl, -⟩ := hp.p2_poll hg hst he
    rfl

theorem leadCta_leadCta (c : Nat) : leadCta (leadCta c) = leadCta c := by
  unfold leadCta
  omega

/-- **The other barriers' records are fault-free.** -/
theorem otherFaultFree (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hc : ClusterFacts L X) (htm : TmemFacts L X) (hi : InitFacts L X) (ha : AsyncFacts P L X)
    (hs : SFullFacts L X) (ho : OFullFacts L X) (hp : PReadyFacts L X) (hp2 : P2Facts L X)
    (hst : StatsFacts L X) (hout : OutputFacts L X) (hsoft : Stats.SoftArrives L X)
    (hspin : ∀ w pc m q acq sc, X.get w = some ⟨pc, .wait m q true acq sc⟩ →
      ∃ exit, kernel.CanonicalSpin pc exit)
    (hSG : SFullGated L kernel asms X) (hOG : OFullGated L kernel asms X)
    (hPG : PReadyGated L kernel asms X) (hP2G : P2Gated L kernel asms X)
    (hspare : SpareUnused L X) : Safety.OtherFaultFree L X := by
  have hni : ∀ m, NoInval (X.objects m) :=
    objects_noInval hX.tma.2.2.1 (fun _ _ ⟨_, he⟩ => htm.no_inval he)
  intro b hb hd cta r hr hn
  cases b with
  | qFull _ | qEmpty _ | kvFull _ | kvEmpty _ => simp [FBar.ring] at hb
  | dealloc => exact absurd rfl hd
  | sFull st =>
    change r ∈ X.objects (sFullBar L cta st) at hr
    obtain ⟨g, O⟩ := Score.fullObj hX htm (Score.sFullCommit hX hs) st.isLt
      (InitFirst.sFullInit hpre hX hc htm hi hs cta st st.isLt) (hs.s_arrive st.isLt)
      (hs.s_tensor st.isLt) (fun he => (hs.s_poll (event_thread_lt hX he) st.isLt he).2.2.2.1)
    exact O.fault_free hX (hSG cta st g st.isLt) r hr
  | oFull st =>
    change r ∈ X.objects (oFullBar L cta st) at hr
    obtain ⟨g, O⟩ := Score.fullObj hX htm (OAcc.oFullCommit hX ho) st.isLt
      (InitFirst.oFullInit hpre hX hc htm hi ho cta st st.isLt) (ho.o_arrive st.isLt)
      (ho.o_tensor st.isLt) (fun he => (ho.o_poll (event_thread_lt hX he) st.isLt he).2.2.2.1)
    exact O.fault_free hX (hOG cta st g st.isLt) r hr
  | pReady st =>
    change r ∈ X.objects (pReadyBar L cta st) at hr
    have hinit := pReadyInit_all hpre hX hc htm hi hp cta st.isLt
    by_cases hl : leadCta cta = cta
    · exact (Score.pObj hpre hX hp htm (fun c st _ hst => pReadyInit_all hpre hX hc htm hi hp c hst)
        hl st.isLt).fault_free hX (hPG cta st hl st.isLt) r hr
    · refine MbarRing.fault_free_of_polls hX hinit (hni _) (fun q hq hqn => ?_) r hr
      cases record_source hX.tma.2.2.1 hq with
      | init _ _ ha => exact absurd ha (hqn _)
      | inval _ he _ => exact (htm.no_inval he).elim
      | arrive _ he _ =>
        obtain ⟨hl', -⟩ := hp.p_arrive (event_thread_lt hX he) st.isLt he
        exact absurd (by rw [← hl', leadCta_leadCta]) hl
      | wait _ _ ha => exact ⟨_, _, ha⟩
      | tensor _ he hm _ => exact (hp.p_tensor st.isLt he hm).elim
      | increment _ he _ => exact (htm.no_arriveOn he).elim
      | arriveOn _ he _ _ _ => exact (htm.no_arriveOn he).elim
      | bulk _ he _ _ _ => exact (htm.no_bulk he).elim
      | commit _ he htg _ => exact (hp.p_commit st.isLt he htg).elim
      | clc _ he _ _ _ => exact (htm.no_clc he).elim
  | pReady2 st =>
    change r ∈ X.objects (pReady2Bar L cta st) at hr
    have hinit := p2Init_all hpre hX hc htm hi hp2 cta st.isLt
    by_cases hl : leadCta cta = cta
    · exact (Score.p2Obj hpre hX hp2 htm (fun c st _ hst => p2Init_all hpre hX hc htm hi hp2 c hst)
        hl st.isLt).fault_free hX (hP2G cta st hl st.isLt) r hr
    · refine MbarRing.fault_free_of_polls hX hinit (hni _) (fun q hq hqn => ?_) r hr
      cases record_source hX.tma.2.2.1 hq with
      | init _ _ ha => exact absurd ha (hqn _)
      | inval _ he _ => exact (htm.no_inval he).elim
      | arrive _ he _ =>
        obtain ⟨hl', -⟩ := hp2.p2_arrive (event_thread_lt hX he) st.isLt he
        exact absurd (by rw [← hl', leadCta_leadCta]) hl
      | wait _ _ ha => exact ⟨_, _, ha⟩
      | tensor _ he hm _ => exact (hp2.p2_tensor st.isLt he hm).elim
      | increment _ he _ => exact (htm.no_arriveOn he).elim
      | arriveOn _ he _ _ _ => exact (htm.no_arriveOn he).elim
      | bulk _ he _ _ _ => exact (htm.no_bulk he).elim
      | commit _ he htg _ => exact (hp2.p2_commit st.isLt he htg).elim
      | clc _ he _ _ _ => exact (htm.no_clc he).elim
  | stats st =>
    change r ∈ X.objects (statsBar L cta st) at hr
    have G := Stats.gate (c := cta) hpre hX hst htm (InitFirst.statsInit hpre hX hc htm hi hst)
      hsoft hspin st.isLt
    exact G.toObj.fault_free hX G.gated r hr
  | oStaged st =>
    change r ∈ X.objects (stagedBar L cta st) at hr
    have hinit := InitFirst.outputInit hpre hX hc htm hi hout
    by_cases hg : cta < L.grid
    · have G := (Output.unitRing hpre hX hout htm hinit hspin hg st.isLt).fullGate hX
      exact G.toObj.fault_free hX G.gated r hr
    · refine MbarRing.fault_free_of_polls hX (hinit cta st st.isLt).1 (hni _)
        (fun q hq hqn => ?_) r hr
      cases record_source hX.tma.2.2.1 hq with
      | init _ _ ha => exact absurd ha (hqn _)
      | inval _ he _ => exact (htm.no_inval he).elim
      | arrive _ he _ =>
        have hgl := event_thread_lt hX he
        obtain ⟨-, -, hcg, -⟩ := hout.staged_arrive hgl st.isLt he
        exact absurd (hcg ▸ cta_lt hgl) hg
      | wait _ _ ha => exact ⟨_, _, ha⟩
      | tensor _ he hm _ => exact ((hout.stage_tensor st.isLt he).1 hm).elim
      | increment _ he _ => exact (htm.no_arriveOn he).elim
      | arriveOn _ he _ _ _ => exact (htm.no_arriveOn he).elim
      | bulk _ he _ _ _ => exact (htm.no_bulk he).elim
      | commit _ he htg _ => exact ((hout.stage_commit st.isLt he).1 htg).elim
      | clc _ he _ _ _ => exact (htm.no_clc he).elim
  | oFree st =>
    change r ∈ X.objects (freeBar L cta st) at hr
    have hinit := InitFirst.outputInit hpre hX hc htm hi hout
    by_cases hg : cta < L.grid
    · have G := (Output.unitRing hpre hX hout htm hinit hspin hg st.isLt).emptyGate hX
      exact G.toObj.fault_free hX G.gated r hr
    · refine MbarRing.fault_free_of_polls hX (hinit cta st st.isLt).2 (hni _)
        (fun q hq hqn => ?_) r hr
      cases record_source hX.tma.2.2.1 hq with
      | init _ _ ha => exact absurd ha (hqn _)
      | inval _ he _ => exact (htm.no_inval he).elim
      | arrive _ he _ =>
        have hgl := event_thread_lt hX he
        obtain ⟨-, hcg, -⟩ := hout.free_arrive hgl st.isLt he
        exact absurd (hcg ▸ cta_lt hgl) hg
      | wait _ _ ha => exact ⟨_, _, ha⟩
      | tensor _ he hm _ => exact ((hout.stage_tensor st.isLt he).2 hm).elim
      | increment _ he _ => exact (htm.no_arriveOn he).elim
      | arriveOn _ he _ _ _ => exact (htm.no_arriveOn he).elim
      | bulk _ he _ _ _ => exact (htm.no_bulk he).elim
      | commit _ he htg _ => exact ((hout.stage_commit st.isLt he).2 htg).elim
      | clc _ he _ _ _ => exact (htm.no_clc he).elim
  | spare k st =>
    exfalso
    cases record_source hX.tma.2.2.1 hr with
    | init _ _ ha => exact hn _ ha
    | inval _ he _ => exact htm.no_inval he
    | wait _ he _ =>
      exact hspare (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, he⟩)))))
        (fun ⟨_, _, h⟩ => by rw [he] at h; cases h) k st cta rfl
    | arrive _ he _ =>
      exact hspare (.inl ⟨_, _, _, _, _, he⟩) (fun ⟨_, _, h⟩ => by rw [he] at h; cases h)
        k st cta rfl
    | tensor _ he hm _ =>
      obtain ⟨b', c', hring, hm'⟩ := ha.copy_ring he
      obtain ⟨rfl, -⟩ := FBar.loc_inj (hm.symm.trans hm')
      simp [FBar.ring] at hring
    | increment _ he _ => exact htm.no_arriveOn he
    | arriveOn _ he _ _ _ => exact htm.no_arriveOn he
    | bulk _ he _ _ _ => exact htm.no_bulk he
    | commit _ he htg _ =>
      exact hspare (.inr (.inr (.inr (.inl ⟨_, _, ⟨_, he⟩, htg⟩))))
        (fun ⟨_, _, h⟩ => by rw [he] at h; cases h) k st cta rfl
    | clc _ he _ _ _ => exact htm.no_clc he

end Faults

end
end PTX.Kernels.FlashAttn4Fwd.Proof

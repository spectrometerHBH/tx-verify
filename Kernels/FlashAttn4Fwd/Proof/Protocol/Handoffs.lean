-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Interface.Steps
public import Kernels.FlashAttn4Fwd.Proof.Interface.Thread
public import Kernels.FlashAttn4Fwd.Proof.Support
public import Lemmas.Exec.Assumption.Facts
public import Lemmas.Hw.Cluster.ClusterStartAny
public import Lemmas.Exec.Execution.ShapeExecution
public import Lemmas.Exec.Order.OrderNotAccess
public import Lemmas.Exec.Order.OrderWaits
public import Lemmas.Protocol.ClusterLaneCount
public import Lemmas.Protocol.MbarCommitObj
public import Lemmas.Protocol.ObjectSource
public import Lemmas.Protocol.ObservedSync
public import Lemmas.Protocol.Region
public import Lemmas.Protocol.UnitBlocker
public import Lemmas.Protocol.UnitHandoff
public import Lemmas.Protocol.UnitNotify
public import Lemmas.Protocol.UnitObjBlocker
public import Lemmas.Protocol.UnitRingGate
public import Lemmas.Hw.Step.BulkWaitReady
public import Lemmas.Hw.Tcgen05.AccumulateStored
public import Lemmas.Hw.Tcgen05.TmemWriters
public import Lemmas.Hw.TensorStore.SourceBytes
public import Lemmas.Hw.TensorStore.TensorStore
public import Lemmas.V5.Frame

public section

/-! # The statistics credit barriers

Stage `st`'s credit barrier (`statsBar`, count 128) of a CTA is arrived on by the CTA's 128
correction threads and polled by its 128 softmax threads of the stage, whose first poll passes on
the fresh barrier. Its phase `q` holds each correction thread's credit arrival with `q` earlier
ones, and the softmax poll with `q + 1` earlier successful polls observes it: the unit handoff
with offset 1 (`StatsCredit`). That is the content of the barrier's phases under the kernel's
credit chain (a correction thread's credit arrival `q + 1` follows its `bar.sync` of ordinal
`q + 1`, which needs the softmax arrival of ordinal `q + 1`, which follows that softmax thread's
poll observing phase `q`). Its proof, from the role counts and the barrier's history, is
`StatsCreditGate.statsCredit`; the statistics protocol states its lemmas from `StatsCredit`.

The roles are named by thread (`corrIn`, `softIn`), and the CTA's lane-0 correction thread of
warp `8 + k` (`corrLead`) is a producer of every credit barrier of the CTA. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Stats

/-- A correction thread of CTA `c`. -/
@[expose] def corrIn (L : Launch) (c g : Nat) : Prop :=
  g < L.threads ∧ ctaOf L g = c ∧ 8 ≤ warpOf L g ∧ warpOf L g < 12

/-- A softmax thread of stage `st` of CTA `c`. -/
@[expose] def softIn (L : Launch) (c st g : Nat) : Prop :=
  g < L.threads ∧ ctaOf L g = c ∧ warpOf L g < 8 ∧ warpOf L g / 4 = st

/-- **The statistics credit handoff** of every stage of every CTA. -/
@[expose] def StatsCredit (L : Launch) (X : Execution) : Prop :=
  ∀ c st, st < 2 →
    MbarRing.UnitHandoff L X (statsBar L c st) (corrIn L c) (softIn L c st) 1

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- Lane 0 of correction warp `8 + k` of CTA `c`. -/
@[expose] def corrLead (L : Launch) (c k : Nat) : Nat := c * L.block + 32 * (8 + k)

theorem corrLead_in (hpre : Pre P L mem0) {c k : Nat} (hc : c < L.grid) (hk : k < 4) :
    corrIn L c (corrLead L c k) ∧ warpOf L (corrLead L c k) = 8 + k := by
  have hb := hpre.block
  have hlt : corrLead L c k < L.threads := by
    unfold corrLead Launch.threads
    rw [hb] at *
    nlinarith
  have hmod : corrLead L c k % L.block = 32 * (8 + k) := by
    unfold corrLead
    rw [hb]
    omega
  have hdiv : ctaOf L (corrLead L c k) = c := by
    unfold ctaOf corrLead
    rw [hb]
    omega
  have hw : warpOf L (corrLead L c k) = 8 + k := by
    unfold warpOf
    rw [hmod]
    omega
  exact ⟨⟨hlt, hdiv, by omega, by omega⟩, hw⟩

end Stats

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The output staging ring is ordered

Stage `st`'s staging buffer of a CTA is a ring (`Staging.Ring`) of items: item `j` is the
correction's writes made after `j` staged arrivals of the stage (`gen`) and the store lanes'
tensor stores of the stage made after `j` free arrivals (`rd`). The handoffs are the unit handoffs
of the stage's two barriers (`OutputHandoff`): a store lane's poll with `j` earlier successful polls
of the staged barrier observes every correction thread's staged arrival with `j` earlier ones, and
a correction thread's poll with `j + 1` earlier successful polls of the free barrier observes every
store lane's free arrival with `j` earlier ones. That is the content of the two barriers' phases
(count 128 and 32: one arrival of every producer per phase), proved in `OutputHandoff`
(`Output.outputHandoff`).

* **Publication** (`publish_vis`): a correction write of item `j` is followed by its proxy fence
  and, at or after it, its staged arrival of item `j` or later; a store lane's poll for item
  `j' ≥ j` observes that arrival, and the lane's tensor store follows its poll. So the write is
  visible to the store's source reads (`Staging.Publish.modelCausality`, MEM-MODEL-CAUSALITY).
* **Release** (`release_vis`): a tensor store of item `j` is covered by the lane's later `.read`
  bulk-group wait, before the lane's free arrival of item `j`, which the correction's poll for its
  item `j' > j` observes before its writes. So the source reads are visible to those writes
  (`Staging.Release.modelCausality`, EXT-READ-WAIT-ORDER).
* Two correction writes of a common byte are one thread's (each row's thread writes only its own
  lines, `corr_unique`), in program order, and items grow along it.

So every conflict on a staging byte is ordered (`staging_ordered`, `Staging.Ring.ordered`). That
every access of another proxy to a staging byte is a tensor store's source read is the premise
`hasync`, proved in `OutputRegion` (`stagingAsync`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Output

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {K : Kernel}
  {A : List Assumption}

/-- A store lane of CTA `c`. -/
@[expose]
def storeIn (L : Launch) (c g : Nat) : Prop := g < L.threads ∧ ctaOf L g = c ∧ warpOf L g = 13

/-- **The output handoffs** of every stage of every CTA: staged (correction to store, offset 0) and
free (store to correction, offset 1). -/
@[expose] def OutputHandoff (L : Launch) (X : Execution) : Prop :=
  ∀ c st, st < 2 →
    MbarRing.UnitHandoff L X (stagedBar L c st) (Stats.corrIn L c) (storeIn L c) 0 ∧
      MbarRing.UnitHandoff L X (freeBar L c st) (storeIn L c) (Stats.corrIn L c) 1

/-- The correction writes of item `j` of stage `st` in CTA `c`. -/
@[expose] def gen (L : Launch) (X : Execution) (c st j : Nat) (e : EvId) : Prop :=
  Stats.corrIn L c e.1 ∧ (∃ a, X.Access e a true ∧ CorrStage L X e.1 e.2 a st) ∧
    arrivals (stagedBar L c st) ((X.tr e.1).take e.2) = j

/-- The tensor stores of item `j` of stage `st` in CTA `c` (any slot). -/
@[expose]
def rd (L : Launch) (X : Execution) (c st j : Nat) (i : EvId) (_ : Nat × Nat × Nat) : Prop :=
  storeIn L c i.1 ∧ (∃ pc addr s, X.get i = some ⟨pc, .tensorStore addr s⟩ ∧
    StoreSrc L X i.1 i.2 pc s st) ∧ arrivals (freeBar L c st) ((X.tr i.1).take i.2) = j

/-- Two correction threads of one CTA and row are one thread. -/
theorem corr_unique (hpre : Pre P L mem0) {g g' : Nat} (hc : ctaOf L g = ctaOf L g')
    (h8 : 8 ≤ warpOf L g) (h12 : warpOf L g < 12) (h8' : 8 ≤ warpOf L g')
    (h12' : warpOf L g' < 12) (hρ : rowOf L g = rowOf L g') : g = g' := by
  unfold ctaOf warpOf rowOf at *
  rw [hpre.block] at *
  omega

/-- A byte of a line is in the line's stage. -/
theorem line_stage {c st hh ρ : Nat} {a : Acc} {l : Loc} (hh2 : hh < 2) (hρ : ρ < 128)
    (ha : InLine L c st hh ρ a) (hl : a.Covers l) :
    InStage L c st l ∧ lineBase L st hh ρ ≤ l.addr ∧ l.addr < lineBase L st hh ρ + 128 := by
  obtain ⟨hs, hc, h1, h2⟩ := ha
  obtain ⟨hs', hc', h3, h4⟩ := hl
  unfold lineBase at *
  refine ⟨⟨hs'.trans hs, hc'.trans hc, by omega, by omega⟩, by omega, by omega⟩

/-- Two lines with a common byte are one line. -/
theorem line_eq {c c' st st' hh hh' ρ ρ' : Nat} {a b : Acc} {l : Loc} (hh2 : hh < 2)
    (hh2' : hh' < 2) (hρ : ρ < 128) (hρ' : ρ' < 128) (ha : InLine L c st hh ρ a)
    (hb : InLine L c' st' hh' ρ' b) (hla : a.Covers l) (hlb : b.Covers l) :
    c = c' ∧ st = st' ∧ ρ = ρ' := by
  obtain ⟨-, hc, h1, h2⟩ := ha
  obtain ⟨-, hc', h1', h2'⟩ := hb
  obtain ⟨-, hlc, h3, h4⟩ := hla
  obtain ⟨-, hlc', h3', h4'⟩ := hlb
  unfold lineBase at *
  refine ⟨hc.symm.trans (hlc.symm.trans (hlc'.trans hc')), by omega, by omega⟩

theorem acc_eq {e : EvId} {a b : Acc} {w w' : Bool} (ha : X.Access e a w) (hb : X.Access e b w') :
    a = b := by
  have h := ha.acc
  rw [hb.acc] at h
  exact (Option.some.inj h).symm

theorem arrivals_mono (m : Loc) (g : Nat) {i j : Nat} (hij : i ≤ j) :
    arrivals m ((X.tr g).take i) ≤ arrivals m ((X.tr g).take j) :=
  (List.take_sublist_take_left (l := X.tr g) hij).countP_le (p := arrivesOn m)

/-- Two correction writes of stage `st` in CTA `c` with a common byte are one thread's. -/
theorem gen_thread (hpre : Pre P L mem0) {c st j j' : Nat} {e f : EvId} {a b : Acc}
    {w w' : Bool} {l : Loc} (he : gen L X c st j e) (hf : gen L X c st j' f)
    (ha : X.Access e a w) (hb : X.Access f b w') (hla : a.Covers l) (hlb : b.Covers l) :
    e.1 = f.1 := by
  obtain ⟨⟨-, hce, h8, h12⟩, ⟨a0, ha0, ⟨hh, hh2, hline⟩, -⟩, -⟩ := he
  obtain ⟨⟨-, hcf, h8', h12'⟩, ⟨b0, hb0, ⟨hh', hh2', hline'⟩, -⟩, -⟩ := hf
  rw [acc_eq ha0 ha] at hline
  rw [acc_eq hb0 hb] at hline'
  obtain ⟨hc, -, hρ⟩ := line_eq hh2 hh2' (rowOf_lt L e.1) (rowOf_lt L f.1) hline
    hline' hla hlb
  exact corr_unique hpre hc h8 h12 h8' h12' hρ

/-- **A correction write is visible to the tensor stores of its item and later items.** -/
theorem publish_vis (hH : OutputHandoff L X) {c st j j' : Nat} {g i : EvId}
    {s : Nat × Nat × Nat} {l : Loc} (hst : st < 2) (hg : gen L X c st j g)
    (hr : rd L X c st j' i s) (hjj : j ≤ j')
    (hcov : AsyncCovers X i (.read (.store s.1 s.2.1 s.2.2)) l) (hl : InStage L c st l) :
    modelCausality L X l (.thread g) (.async i (.read (.store s.1 s.2.1 s.2.2))) := by
  obtain ⟨hcorr, ⟨a0, hacc0, -, -, hfence⟩, hj⟩ := hg
  obtain ⟨hstore, ⟨pc, addr, sp, higet, -, -, hpoll, -⟩, hj'⟩ := hr
  rw [hstore.2.1, hj'] at hpoll
  obtain ⟨w0, pcw, par, acq, sc, hw0, hwget, hwq⟩ :=
    MbarRing.UnitHandoff.exists_poll (X := X) (m := stagedBar L c st) (h := i.1) (f := i.2)
      (c := j') (by omega)
  obtain ⟨x, hx, hs⟩ := (hH c st hst).1 i.1 w0 pcw par acq sc j' hstore hwget hwq g.1 hcorr
  obtain ⟨ev, hev, harr⟩ := hs.arrives
  -- the arrival observed by the store lane's poll comes after the write
  have hgx : g.2 < x := by
    have hle := MbarRing.arrival_index_ge (e := g.2) hev harr hx (by omega)
    rcases Nat.lt_or_eq_of_le hle with h | h
    · exact h
    · rcases hacc0 with ⟨bs, ⟨pcg, hgg⟩, -⟩ | ⟨bs, ⟨pcg, hgg⟩, -⟩ | ⟨o, n, pcg, hgg⟩ <;>
      · rw [← h] at hev
        rw [hev] at hgg
        cases hgg
        simp [arrivesOn, sourceArrive] at harr
  obtain ⟨rs, ⟨tx, cnt, pcx, hxget⟩, -⟩ := id hs
  rw [← hcorr.2.1] at hxget
  obtain ⟨f, pcf, hgf, hfx, hfget, hfarr⟩ := hfence x pcx tx cnt true rs hgx hxget
  have hpub : Staging.Publish L X g (g.1, f) (g.1, x) (i.1, w0) i (stagedBar L c st) :=
    { isFence := ⟨pcf, hfget⟩
      fence_lt := hcorr.1
      before := .single (.inl (po_of_not_access rfl hgf (len_of_get hfget)
        (by rw [hfget]; rfl)))
      release := hs
      arrive := ⟨rfl, hfx.le⟩
      issue := ⟨rfl, hw0, len_of_get higet⟩
      cluster := ⟨hcorr.1, hstore.1, by
        have h1 := hcorr.2.1
        have h2 := hstore.2.1
        unfold ctaOf at h1 h2
        simp only [h1, h2]⟩ }
  exact hpub.modelCausality hl.1
      (by have := hcorr.2.1; unfold ctaOf at this; rw [this]; exact hl.2.1)
    hcov

/-- **A tensor store's source reads are visible to the correction writes of later items.** -/
theorem release_vis (hX : Consistent L K A mem0 X) (hH : OutputHandoff L X) {c st j j' : Nat}
    {g i : EvId} {s : Nat × Nat × Nat} {a : Acc} {l : Loc} (hst : st < 2)
    (hr : rd L X c st j i s) (hg : gen L X c st j' g) (hjj : j < j') (ha : X.Access g a true)
    (hcov : AsyncCovers X i (.read (.store s.1 s.2.1 s.2.2)) l) :
    modelCausality L X l (.async i (.read (.store s.1 s.2.1 s.2.2))) (.thread g) := by
  obtain ⟨hstore, ⟨pc, addr, sp, higet, -, -, -, -, hwaits⟩, hj⟩ := hr
  obtain ⟨hcorr, ⟨a0, -, -, hpolls, -⟩, hj'⟩ := hg
  rw [hcorr.2.1, hj'] at hpolls
  -- the store lane's free arrival that the correction's poll observes comes after the store
  obtain ⟨y, pcy, par, acq, sc, -, hyget, hyq⟩ :=
    MbarRing.UnitHandoff.exists_poll (X := X) (m := freeBar L c st) (h := g.1) (f := g.2)
      (c := j + 1) (by omega)
  obtain ⟨e, he, hs⟩ := (hH c st hst).2 g.1 y pcy par acq sc j hcorr hyget hyq i.1 hstore
  obtain ⟨ev, hev, harr⟩ := hs.arrives
  have hie : i.2 < e := by
    have hle := MbarRing.arrival_index_ge (e := i.2) hev harr he (by omega)
    rcases Nat.lt_or_eq_of_le hle with h | h
    · exact h
    · rw [← h, higet] at hev
      cases hev
      simp [arrivesOn, sourceArrive] at harr
  obtain ⟨rs, ⟨tx, cnt, pce, heget⟩, -⟩ := id hs
  rw [← hstore.2.1] at heget
  obtain ⟨w, -, hwe, hwait, hwarr⟩ := hwaits e pce hie (.inr ⟨tx, cnt, true, rs, heget⟩)
  rw [hstore.2.1] at hwarr
  have hrel : Staging.Release L X i (i.1, w) g :=
    { done := Step.BulkWait.stages_of_returned hX hwait
        (by have := len_of_get heget; simp only at this ⊢; omega)
      wait := hwait
      before := (hH c st hst).2.baseCausality_of_counts (h := g.1) (g := i.1) (e := w) (f := g.2)
        (q := j) hcorr hstore (by omega) (by omega) ha.lt }
  exact hrel.modelCausality hcov

/-- **The ring of stage `st`'s staging buffer of CTA `c`**, given that the other proxies only read
staging bytes as tensor-store sources. -/
theorem ring (hpre : Pre P L mem0) (hX : Consistent L K A mem0 X) (ht : OutputFacts L X)
    (hH : OutputHandoff L X)
    (hasync : ∀ i p a w l, X.Intent (.async i p) a w → a.Covers l → InStaging L l →
      ∃ x y k, p = .read (.store x y k))
    {c st : Nat} (hst : st < 2) :
    Staging.Ring L X (InStage L c st) (gen L X c st) (rd L X c st) where
  cover := by
    intro e a w l hint hcov hl
    have hstg : InStaging L l := by
      unfold InStage at hl
      unfold InStaging
      obtain ⟨h1, -, h3, h4⟩ := hl
      refine ⟨h1, ?_, ?_⟩ <;> omega
    cases e with
    | thread g =>
      have hg := access_thread_lt hX hint
      obtain ⟨h8, h12, rfl, st', hst', hcs⟩ := ht.staging_access hg hint hcov hstg
      obtain ⟨hh, hh2, hline⟩ := hcs.1
      obtain ⟨hl', -⟩ := line_stage hh2 (rowOf_lt L g.1) hline hcov
      have hcst : ctaOf L g.1 = c ∧ st' = st := by
        obtain ⟨-, hc1, h1, h2⟩ := hl
        obtain ⟨-, hc2, h3, h4⟩ := hl'
        exact ⟨hc2.symm.trans hc1, by omega⟩
      obtain ⟨hc, rfl⟩ := hcst
      exact .inl ⟨_, g, rfl, ⟨hg, hc, h8, h12⟩, ⟨a, hint, hcs⟩, rfl⟩
    | async i p =>
      obtain ⟨x, y, k, rfl⟩ := hasync i p a w l hint hcov hstg
      obtain ⟨-, sp, addr, ⟨pc, hget⟩, hloc, hsz⟩ := hint
      have hi := event_thread_lt hX hget
      obtain ⟨h13, st', hst', hsrc⟩ := ht.store_tma hi hget
      have hl' := hsrc.2.1 x y k a.loc hloc
      have hla : l = a.loc := by
        obtain ⟨h1, h2, h3, h4⟩ := hcov
        rw [hsz] at h4
        cases l
        cases ha : a.loc
        rw [ha] at h1 h2 h3 h4
        simp only at h1 h2 h3 h4
        rw [h1, h2, show _ = _ from Nat.le_antisymm (by omega) h3]
      rw [← hla] at hl'
      have hcst : ctaOf L i.1 = c ∧ st' = st := by
        obtain ⟨-, hc1, h1, h2⟩ := hl
        obtain ⟨-, hc2, h3, h4⟩ := hl'
        exact ⟨hc2.symm.trans hc1, by omega⟩
      obtain ⟨hc, rfl⟩ := hcst
      exact .inr ⟨_, i, (x, y, k), rfl, ⟨hi, hc, h13⟩, ⟨pc, addr, sp, hget, hsrc⟩, rfl⟩
  same := by
    intro j g g' a a' w w' l hg hg' hne ha ha' _ hla hla' _
    have hth := gen_thread hpre hg hg' ha ha' hla hla'
    have hij : g.2 ≠ g'.2 := fun h => hne (Prod.ext hth h)
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · exact .inl (.single (.inl (po_of_overlap ha ha' hth hlt ⟨l, hla, hla'⟩)))
    · exact .inr (.single (.inl (po_of_overlap ha' ha hth.symm hlt ⟨l, hla', hla⟩)))
  later := by
    intro j j' g g' a a' w w' l hg hg' hjj ha ha' _ hla hla' _
    have hth := gen_thread hpre hg hg' ha ha' hla hla'
    have hlt : g.2 < g'.2 := by
      by_contra hge
      have := arrivals_mono (X := X) (stagedBar L c st) g.1 (Nat.le_of_not_lt hge)
      have h1 := hg.2.2
      have h2 := hg'.2.2
      rw [← hth] at h2
      omega
    exact .single (.inl (po_of_overlap ha ha' hth hlt ⟨l, hla, hla'⟩))
  publish := by
    intro j j' g i s a l hg hr hjj _ _ hcov hl
    exact publish_vis hH hst hg hr hjj hcov hl
  release := by
    intro j j' i s g a l hr hg hjj ha _ hcov _
    exact release_vis hX hH hst hr hg hjj ha hcov

/-- **Every conflict on a staging byte is ordered.** -/
theorem staging_ordered (hpre : Pre P L mem0) (hX : Consistent L K A mem0 X)
    (ht : OutputFacts L X) (hH : OutputHandoff L X)
    (hasync : ∀ i p a w l, X.Intent (.async i p) a w → a.Covers l → InStaging L l →
      ∃ x y k, p = .read (.store x y k)) :
    ConflictsOrdered L X (InStaging L) := by
  intro e f a b l hc ha hb hl
  unfold InStaging at hl
  obtain ⟨hs, h1, h2⟩ := hl
  have hst : (l.addr - (L.sharedBase + 3072)) / 32768 < 2 := by omega
  refine (ring hpre hX ht hH hasync (c := l.cta) hst).ordered e f a b l hc ha hb ?_
  unfold InStage
  refine ⟨hs, rfl, ?_, ?_⟩ <;> omega

end Output

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The 32 store lanes write the same bytes

Every lane of the store warp issues the stage's tensor stores: the 32 stores of one instruction
execution have one specification, so they read each slot at one shared
byte `l` of the stage, of one item. That byte's source is one write (`item_source`): the last
write of `l`, in the item, of `l`'s row's correction thread (`rowThread`), which exists because at
its staged arrival of the item the thread has written its whole lines (`OutputFacts.corr_cover`),
and that arrival is what each lane's poll of the item observes (`OutputHandoff`). It is visible to
every store of the item (`publish_vis`), and every other write of `l` is that thread's: of an
earlier item or earlier in the item, before it in program order, or of a later item, after the
stores' reads (`release_vis`); the other proxies do not write staging bytes (`hasync`). So two
stores of one item with one specification read the same byte at a slot and write it
(`item_bytes_eq`): their writes of an element of O are writes of the same bytes with the same value,
which ERR-DATA-RACE does not count as a race (`SameValueWrites`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Output

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {K : Kernel}
  {A : List Assumption}

/-- The offset of a staging byte from the first staging byte. -/
@[expose] def stagingOff (L : Launch) (l : Loc) : Nat := l.addr - (L.sharedBase + 3072)

/-- The row of a staging byte. -/
@[expose] def rowAt (L : Launch) (l : Loc) : Nat := stagingOff L l % 16384 / 128

/-- The correction thread of row `rowAt l` in the CTA of `l`. -/
@[expose] def rowThread (L : Launch) (l : Loc) : Nat := l.cta * L.block + (256 + rowAt L l)

theorem rowThread_facts (hpre : Pre P L mem0) {c st : Nat} {l : Loc} (hc : c < L.grid)
    (hl : InStage L c st l) :
    Stats.corrIn L c (rowThread L l) ∧ rowOf L (rowThread L l) = rowAt L l ∧
      lineBase L st (stagingOff L l % 32768 / 16384) (rowAt L l) ≤ l.addr ∧
      l.addr < lineBase L st (stagingOff L l % 32768 / 16384) (rowAt L l) + 128 ∧
      stagingOff L l % 32768 / 16384 < 2 := by
  obtain ⟨-, hlc, h1, h2⟩ := hl
  have hb := hpre.block
  subst hlc
  have h3 : (l.cta + 1) * L.block ≤ L.grid * L.block := Nat.mul_le_mul_right _ hc
  unfold rowThread rowOf rowAt stagingOff lineBase Stats.corrIn ctaOf warpOf Launch.threads
  rw [hb] at *
  refine ⟨⟨by omega, by omega, by omega, by omega⟩, by omega, by omega, by omega, by omega⟩

variable (hpre : Pre P L mem0) (hX : Consistent L K A mem0 X) (ht : OutputFacts L X)
    (hH : OutputHandoff L X)
    (hasync : ∀ i p a w l, X.Intent (.async i p) a w → a.Covers l → InStaging L l →
      ∃ x y k, p = .read (.store x y k))
include hpre hX ht hH hasync

/-- **The ordered source of a staging byte of an item**: one write of the byte's row thread, the
same for every tensor store of the item that reads the byte. -/
theorem item_source {c st jj : Nat} {l : Loc} (hst : st < 2) (hl : InStage L c st l) {e0 : EvId}
    {s0 : Nat × Nat × Nat} (hr0 : rd L X c st jj e0 s0) :
    ∃ n dst bs, gen L X c st jj (rowThread L l, n) ∧
      X.MemWrites (.thread (rowThread L l, n)) dst bs ∧
      ∀ e x y k pc addr s, rd L X c st jj e (x, y, k) →
      X.get e = some ⟨pc, .tensorStore addr s⟩ → TensorStore.readLoc s x y k = some l →
      SourceOrdered L X (.async e (.read (.store x y k))) l (.thread (rowThread L l, n)) dst
        bs := by
  have hc : c < L.grid := by
    have := hr0.1
    exact this.2.1 ▸ cta_lt this.1
  obtain ⟨hcorr, hrow, hlb1, hlb2, hh2⟩ := rowThread_facts hpre hc hl
  set g := rowThread L l
  set hh := stagingOff L l % 32768 / 16384
  -- the row thread's staged arrival of item `jj`
  obtain ⟨hst0, ⟨pc0, addr0, sp0, hget0, -, -, hpoll0, -⟩, hj0⟩ := hr0
  rw [hst0.2.1, hj0] at hpoll0
  obtain ⟨w0, pcw, par, acq, sc, -, hwget, hwq⟩ :=
    MbarRing.UnitHandoff.exists_poll (X := X) (m := stagedBar L c st) (h := e0.1) (f := e0.2)
      (c := jj) (by omega)
  obtain ⟨x, hx, rs, ⟨tx, cnt, pcx, hxget⟩, -⟩ :=
    (hH c st hst).1 e0.1 w0 pcw par acq sc jj hst0 hwget hwq g hcorr
  -- the last write of `l` in the item
  have accOf : ∀ {e : EvId} {a : Acc} {bs : List Byte}, X.MemWrites (.thread e) a bs →
      X.Access e a true := fun h =>
    h.elim (fun hw => hw.access) (fun ⟨o, hr⟩ => .inr (.inr ⟨o, _, hr⟩))
  let Pw : Nat → Prop := fun i => ∃ a bs, X.MemWrites (.thread (g, i)) a bs ∧ a.Covers l ∧
    arrivals (stagedBar L c st) ((X.tr g).take i) = jj
  have := Classical.decPred Pw
  have hxl := len_of_get hxget
  have hex : ∃ i, i ≤ (X.tr g).length ∧ Pw i := by
    have hcg := hcorr.2.1
    rw [← hcg] at hxget
    obtain ⟨i, a, bs, hix, hw, hcov, harr⟩ :=
      ht.corr_cover hcorr.1 hcorr.2.2.1 hcorr.2.2.2 hst hxget hh hh2 l hl.1
        (by rw [hcg]; exact hl.2.1) (by rw [hrow]; exact hlb1) (by rw [hrow]; exact hlb2)
    rw [hcg, hx] at harr
    exact ⟨i, by simp only at hxl; omega, a, bs, .inl hw, hcov, harr⟩
  obtain ⟨i1, hi1, hpi1⟩ := hex
  set imax := Nat.findGreatest Pw (X.tr g).length
  have hspec : Pw imax := Nat.findGreatest_spec hi1 hpi1
  obtain ⟨dst, bs, hwmax, hcovmax, harrmax⟩ := hspec
  have hacc : X.Access (g, imax) dst true := accOf hwmax
  have hgen : gen L X c st jj (g, imax) := by
    refine ⟨hcorr, ⟨dst, hacc, ?_⟩, harrmax⟩
    obtain ⟨h8, h12, -, st', hst', hcs⟩ :=
      ht.staging_access hcorr.1 hacc hcovmax (by
        obtain ⟨h1, -, h3, h4⟩ := hl
        exact ⟨h1, by omega, by omega⟩)
    obtain ⟨hh', hh2', hline⟩ := hcs.1
    obtain ⟨hl', -⟩ := line_stage hh2' (rowOf_lt L g) hline hcovmax
    have : st' = st := by
      obtain ⟨-, -, h1, h2⟩ := hl
      obtain ⟨-, -, h3, h4⟩ := hl'
      omega
    rw [← this]
    exact hcs
  refine ⟨imax, dst, bs, hgen, hwmax, ?_⟩
  intro e x' y' k' pc addr s hr hget hloc
  have hcov : AsyncCovers X e (.read (.store x' y' k')) l :=
    ⟨⟨l, 1, false, false, .cta, 0, false⟩, false, ⟨rfl, s, addr, ⟨pc, hget⟩, hloc, rfl⟩,
      rfl, rfl, le_refl _, Nat.lt_succ_self _⟩
  refine ⟨hwmax, hcovmax, .direct (publish_vis hH hst hgen hr le_rfl hcov hl), ?_⟩
  intro other fp bs' hmw hfp
  have hstg : InStaging L l := by
    obtain ⟨h1, -, h3, h4⟩ := hl
    exact ⟨h1, by omega, by omega⟩
  cases other with
  | async ip p =>
    obtain ⟨x2, y2, k2, rfl⟩ := hasync ip p fp true l hmw.intent hfp hstg
    exact absurd hmw.intent.1 (by simp [AsyncCopy.Part.writes])
  | thread o =>
    have hoa : X.Access o fp true := accOf hmw
    have ho := access_thread_lt hX hoa
    obtain ⟨h8, h12, -, st', hst', hcs⟩ := ht.staging_access ho hoa hfp hstg
    obtain ⟨hh', hh2', hline⟩ := hcs.1
    obtain ⟨hl', hb1, hb2⟩ := line_stage hh2' (rowOf_lt L o.1) hline hfp
    have hco : ctaOf L o.1 = c ∧ st' = st ∧ rowOf L o.1 = rowAt L l := by
      obtain ⟨-, hc1, h1, h2⟩ := hl
      obtain ⟨-, hc2, h3, h4⟩ := hl'
      refine ⟨hc2.symm.trans hc1, by omega, ?_⟩
      unfold lineBase at hb1 hb2 hlb1 hlb2
      have := rowOf_lt L o.1
      have := rowOf_lt L g
      omega
    obtain ⟨hco1, hss, hρ⟩ := hco
    rw [hss] at hcs
    have hog : o.1 = g := corr_unique hpre (hco1.trans hcorr.2.1.symm) h8 h12 hcorr.2.2.1
      hcorr.2.2.2 (hρ.trans hrow.symm)
    obtain ⟨og, oi⟩ := o
    simp only at hog
    subst hog
    have hgen' : gen L X c st (arrivals (stagedBar L c st) ((X.tr g).take oi)) (g, oi) :=
      ⟨hcorr, ⟨fp, hoa, hcs⟩, rfl⟩
    rcases Nat.lt_trichotomy (arrivals (stagedBar L c st) ((X.tr g).take oi)) jj with
      hlt | heq | hgt
    · have hoi : oi < imax := by
        by_contra hge
        have := arrivals_mono (X := X) (stagedBar L c st) g (Nat.le_of_not_lt hge)
        omega
      exact .inr (.inl (.direct (modelCausality.of_base L
        (.single (.inl (po_of_overlap hoa hacc rfl hoi ⟨l, hfp, hcovmax⟩))))))
    · have hle : oi ≤ imax := Nat.le_findGreatest hoa.lt.le ⟨fp, bs', hmw, hfp, heq⟩
      rcases Nat.lt_or_eq_of_le hle with hoi | hoi
      · exact .inr (.inl (.direct (modelCausality.of_base L
          (.single (.inl (po_of_overlap hoa hacc rfl hoi ⟨l, hfp, hcovmax⟩))))))
      · exact .inl (by rw [hoi])
    · exact .inr (.inr (.direct (release_vis hX hH hst hr hgen' hgt hoa hcov)))

/-- **Two stores of one item with one specification write the same byte at a slot**: their
source reads of the slot read the slot's ordered source write (`item_source`). -/
theorem item_bytes_eq {c st jj : Nat} (hst : st < 2) {i j : EvId} {x y k pc addr : Nat}
    {s : TensorStore.Spec} {o o' : TensorStore.Observation} {b b' : Byte}
    (hri : rd L X c st jj i (x, y, k)) (hrj : rd L X c st jj j (x, y, k))
    (hgi : X.get i = some ⟨pc, .tensorStore addr s⟩)
    (hgj : X.get j = some ⟨pc, .tensorStore addr s⟩) (ho : X.tensorStores i = some o)
    (ho' : X.tensorStores j = some o') (hb : TensorStore.writeByte o x y k = some b)
    (hb' : TensorStore.writeByte o' x y k = some b') : b = b' := by
  have hspec : ∀ {i : EvId} {o : TensorStore.Observation},
      X.get i = some ⟨pc, .tensorStore addr s⟩ → X.tensorStores i = some o → o.spec = s := by
    intro i o hg ho
    obtain ⟨⟨addr', pc', hg'⟩, -⟩ := hX.store i o ho
    rw [hg] at hg'
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tensorStore.injEq] at hg'
    exact hg'.2.2.symm
  have hs := hspec hgi ho
  have hs' := hspec hgj ho'
  have hsrc : StoreSrc L X i.1 i.2 pc s st := by
    obtain ⟨-, ⟨pc1, addr1, s1, hg1, hsrc⟩, -⟩ := hri
    rw [hgi] at hg1
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tensorStore.injEq] at hg1
    obtain ⟨rfl, -, rfl⟩ := hg1
    exact hsrc
  have hred : o.spec.reduce = none := by rw [hs]; exact hsrc.1
  have hred' : o'.spec.reduce = none := by rw [hs']; exact hsrc.1
  obtain ⟨-, l, hl⟩ := TensorStore.writeByte_read (hX.store i o ho).2.2 hred hb
  rw [hs] at hl
  have hli : InStage L c st l := hri.1.2.1 ▸ hsrc.2.1 x y k l hl
  obtain ⟨n, dst, bs, -, -, hw⟩ := item_source hpre hX ht hH hasync hst hli hri
  have hv := hX.store_read_byte ho hred hb (by rw [hs]; exact hl) (hw i x y k pc addr s hri hgi hl)
  have hv' := hX.store_read_byte ho' hred' hb' (by rw [hs']; exact hl)
    (hw j x y k pc addr s hrj hgj hl)
  exact Option.some.inj (hv.trans hv'.symm)

end Output

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The generations of the statistics barriers

Statistics barrier `statsId st k` of a CTA has two participant warps (`pair st k`): softmax warp
`k + 4 st`, which only arrives (`bar.arrive`), and correction warp `8 + k`, which only waits
(`bar.sync`), each counting 64 (`shape`, `sources`). So generation `G` of the barrier is the
softmax warp's arrival number `G` with the correction warp's `bar.sync` number `G` (`gen_key`,
from `NamedBar.Sources.arrival_key`).

The softmax never arrives twice in one generation: before its arrival number `G + 1` it polls its
stage's credit barrier for the `G + 2`-th time, which observes the credit arrival with `G` earlier
ones of every correction thread of its CTA (`StatsCredit`); that arrival of the partner warp's
lane 0 follows its `bar.sync` number `G`, which therefore passed (`partner`). Hence generation `G`
is done before the softmax arrives again (`done_of_arrive`, `NamedBar.arrive_done_of_partner`),
and no arrival on any barrier faults (`not_ctaBarFault`) once barrier 2's `bar.arrive`, each the
last event of its thread on barrier 2, is accounted for (`Bar2ArriveLast`, a fact of the Tensor
Memory protocol). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof CtaBarrier PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Stats

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {K : Kernel}
  {A : List Assumption}

/-- The two warps of statistics barrier `statsId st k`. -/
@[expose] def pair (st k : Nat) : Finset Nat := {k + 4 * st, 8 + k}

theorem pair_card {st k : Nat} (hst : st < 2) : (pair st k).card = 2 :=
  Finset.card_pair (by omega)

/-- **The group of a statistics barrier**: its two warps, each counting 64. -/
theorem shape (hpre : Pre P L mem0) {st k : Nat} (hst : st < 2) (hk : k < 4) :
    NamedBar.Shape L (some 64) (pair st k) (statsId st k) where
  pos := by rw [pair_card hst]; decide
  target := by
    rw [pair_card hst]
    exact NamedBar.target_some_mul (n := 2) (by decide) (by decide)
  bound := by
    intro w hw
    rw [hpre.block]
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hw
    omega
  id_lt := by unfold statsId; omega

/-- An event on a barrier other than 2 is on a statistics barrier, counting 64: a softmax
`bar.arrive` or a correction `bar.sync`. -/
theorem stats_of_bar (ht : StatsFacts L X) {g i pc id : Nat} {cnt : Option Nat} {m : BarMode}
    (hg : g < L.threads) (he : X.get (g, i) = some ⟨pc, .bar id cnt m⟩) (hid : id ≠ 2) :
    cnt = some 64 ∧ ∃ st k, st < 2 ∧ k < 4 ∧ id = statsId st k ∧
      ((warpOf L g = k + 4 * st ∧ m = .arrive) ∨ (warpOf L g = 8 + k ∧ m = .sync)) := by
  rcases ht.bar_form hg he with ⟨h2, -⟩ | ⟨hc, hw⟩
  · exact absurd h2 hid
  refine ⟨hc, ?_⟩
  rcases hw with ⟨hw8, rfl, rfl⟩ | ⟨h8, h12, hid', rfl⟩
  · exact ⟨warpOf L g / 4, warpOf L g % 4, by omega, by omega, by unfold statsId; omega,
      .inl ⟨by omega, rfl⟩⟩
  · rcases hid' with rfl | rfl
    · exact ⟨0, warpOf L g - 8, by omega, by omega, by unfold statsId; omega,
        .inr ⟨by omega, rfl⟩⟩
    · exact ⟨1, warpOf L g - 8, by omega, by omega, by unfold statsId; omega,
        .inr ⟨by omega, rfl⟩⟩

theorem statsId_inj {st k st' k' : Nat} (hk : k < 4) (hk' : k' < 4)
    (h : statsId st k = statsId st' k') : st = st' ∧ k = k' := by
  unfold statsId at h
  omega

/-- **The sources of a statistics barrier**: only its two warps arrive there, counting 64. -/
theorem sources (ht : StatsFacts L X) {st k : Nat} (hk : k < 4) :
    NamedBar.Sources L X (some 64) (pair st k) (statsId st k) := by
  intro e pc cnt ⟨m, he⟩ hg
  obtain ⟨hc, st', k', -, hk', hid, hw⟩ :=
    stats_of_bar ht (i := e.2) hg he (by unfold statsId; omega)
  obtain ⟨rfl, rfl⟩ := statsId_inj hk hk' hid
  refine ⟨?_, hc⟩
  simp only [pair, Finset.mem_insert, Finset.mem_singleton]
  unfold warpOf at hw
  omega

/-- An entry of a list adds one to the count of the selected entries before the next index. -/
theorem countP_take_succ {α : Type} {p : α → Bool} {xs : List α} {i : Nat} {x : α}
    (hx : xs[i]? = some x) :
    (xs.take (i + 1)).countP p = (xs.take i).countP p + if p x then 1 else 0 := by
  rw [List.take_add_one, hx, Option.toList_some, List.countP_append, List.countP_singleton]

/-- A later event on barrier `id` has a larger ordinal. -/
theorem barOrd_lt {g i j pc id : Nat} {cnt : Option Nat} {m : BarMode}
    (he : X.get (g, i) = some ⟨pc, .bar id cnt m⟩) (hij : i < j) :
    barOrd X g i id + 1 ≤ barOrd X g j id := by
  have h1 := countP_take_succ (p := Execution.isBarId id) (show (X.tr g)[i]? = _ from he)
  have h2 := (List.take_sublist_take_left (l := X.tr g) (by omega : i + 1 ≤ j)).countP_le
    (p := Execution.isBarId id)
  simp only [Execution.isBarId, beq_self_eq_true, ↓reduceIte] at h1
  unfold barOrd
  omega

/-- The event of a thread with `c` earlier events on barrier `id`, before an event with more. -/
theorem exists_bar {g x c id : Nat} (hc : c + 1 ≤ barOrd X g x id) :
    ∃ y pc cnt m, y < x ∧ X.get (g, y) = some ⟨pc, .bar id cnt m⟩ ∧ barOrd X g y id = c := by
  obtain ⟨y, ev, hy, hp, hcnt⟩ := MbarRing.Slot.exists_nth_countP (Execution.isBarId id) hc
  have hyx : y < x := by
    have := (List.getElem?_eq_some_iff.mp hy).1
    simp only [List.length_take] at this
    omega
  rw [List.take_take, Nat.min_eq_left hyx.le] at hcnt
  have hget : X.get (g, y) = some ev := by
    change (X.tr g)[y]? = some ev
    rw [← hy, List.getElem?_take, ite_eq_left hyx]
  obtain ⟨pc, cnt, m, rfl⟩ := NamedBar.isBarId_form hp
  exact ⟨y, pc, cnt, m, hyx, hget, hcnt⟩

/-- **The credit partner of a softmax arrival**: when the softmax thread arrives again on its
statistics barrier, the partner warp's lane 0 has passed its `bar.sync` of the same ordinal. -/
theorem partner (hpre : Pre P L mem0) (ht : StatsFacts L X) (hU : StatsCredit L X)
    {g i j pc id : Nat} {cnt : Option Nat} {ev : Event} (hg : g < L.threads)
    (he : X.get (g, i) = some ⟨pc, .bar id cnt .arrive⟩) (hid : id ≠ 2) (hij : i < j)
    (hj : X.get (g, j) = some ev) (hjb : Execution.isBarId id ev = true) :
    ∃ f pcf, f.1 / L.block = g / L.block ∧ X.IsBarrier f id (some 64) pcf ∧
      f.2 + 1 < (X.tr f.1).length ∧ barOrd X f.1 f.2 id = barOrd X g i id := by
  obtain ⟨-, st, k, hst, hk, rfl, hw⟩ := stats_of_bar ht hg he hid
  have hwg : warpOf L g = k + 4 * st := by
    rcases hw with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · cases h
  obtain ⟨pcj, cntj, mj, rfl⟩ := NamedBar.isBarId_form hjb
  have hlt := barOrd_lt he hij
  have hcr := ht.soft_credit hg (by omega) hj (by unfold statsId; omega)
  have hsw : warpOf L g / 4 = st := by omega
  rw [hsw] at hcr
  obtain ⟨p, pcp, par, acq, sc, -, hpoll, hq⟩ :=
    MbarRing.UnitHandoff.exists_poll (X := X) (m := statsBar L (ctaOf L g) st) (h := g) (f := j)
      (c := barOrd X g i (statsId st k) + 1) (by omega)
  obtain ⟨hcorr, hw'⟩ := corrLead_in hpre (cta_lt hg) hk
  obtain ⟨x, hx, rs, ⟨tx, cntx, pcx, hxget⟩, -⟩ :=
    hU (ctaOf L g) st hst g p pcp par acq sc _ ⟨hg, rfl, by omega, hsw⟩ hpoll hq _ hcorr
  have hcc := ht.corr_credit hcorr.1 (by omega) (by omega) hst hxget (by rw [hcorr.2.1])
  rw [hw', hx, show 8 + k - 5 + 4 * st = statsId st k by unfold statsId; omega] at hcc
  obtain ⟨y, pcy, cnty, my, hyx, hyget, hyo⟩ :=
    exists_bar (X := X) (g := corrLead L (ctaOf L g) k) (x := x) (id := statsId st k)
      (c := barOrd X g i (statsId st k))
      (by omega)
  obtain ⟨hcy, st', k', hst', hk', hid', hw''⟩ :=
    stats_of_bar ht hcorr.1 hyget (by unfold statsId; omega)
  have hmy : my = .sync := by
    rcases hw'' with ⟨h, -⟩ | ⟨-, h⟩
    · omega
    · exact h
  subst hmy hcy
  refine ⟨(corrLead L (ctaOf L g) k, y), pcy, hcorr.2.1, hyget, ?_, hyo⟩
  have := len_of_get hxget
  simp only at this ⊢
  omega

/-- **The generation of a softmax arrival is done before the softmax arrives again.** -/
theorem done_of_arrive (hpre : Pre P L mem0) (hX : Consistent L K A mem0 X)
    (ht : StatsFacts L X) (hU : StatsCredit L X) {e : EvId} {key pc j : Nat}
    {cnt : Option Nat} {ev : Event} (hk : CtaBarArrivalK L X e key)
    (he : X.get e = some ⟨pc, .bar (key % 16) cnt .arrive⟩) (hij : e.2 < j)
    (hj : X.get (e.1, j) = some ev) (hjb : Execution.isBarId (key % 16) ev = true)
    (h2 : key % 16 ≠ 2) : CtaBarDone L X (e.1 / L.block) key := by
  have hg := event_thread_lt hX he
  obtain ⟨-, st, k, hst, hk4, hid, -⟩ := stats_of_bar ht hg he h2
  obtain ⟨f, pcf, hcta, hf, hpass, hord⟩ := partner hpre ht hU hg he h2 hij hj hjb
  rw [hid] at he hf hord
  exact (sources ht hk4).arrive_done_of_partner hX (shape hpre hst hk4) hk he hcta hf hpass hord

/-- **Barrier 2's premise (the last arrival)**: each `bar.arrive` on barrier 2 is the last event
of its thread on barrier 2 (barrier 2 belongs to the Tensor Memory allocation protocol). -/
@[expose] def Bar2ArriveLast (X : Execution) : Prop :=
  ∀ g i j pc cnt ev, X.get (g, i) = some ⟨pc, .bar 2 cnt .arrive⟩ → i < j →
    X.get (g, j) = some ev → Execution.isBarId 2 ev = false

/-- **No CTA barrier arrival faults.** -/
theorem not_ctaBarFault (hpre : Pre P L mem0) (hX : Consistent L K A mem0 X)
    (ht : StatsFacts L X) (hU : StatsCredit L X) (h2 : Bar2ArriveLast X) :
    ¬ CtaBarFault L X := by
  refine NamedBar.no_duplicate_arrival hX ?_ ?_
  · intro e f id cnt cnt' pc pc' m m' _ he hf
    have hge := event_thread_lt hX he
    have hgf := event_thread_lt hX hf
    rcases ht.bar_form hge he with ⟨rfl, rfl⟩ | ⟨rfl, hw⟩ <;>
      rcases ht.bar_form hgf hf with ⟨hid, rfl⟩ | ⟨rfl, hw'⟩
    · rfl
    · rcases hw' with ⟨-, h, -⟩ | ⟨h8, -, h | h, -⟩ <;> omega
    · rcases hw with ⟨-, h, -⟩ | ⟨h8, -, h | h, -⟩ <;> omega
    · rfl
  · intro e key pc cnt j ev hk he hij hj hjb
    by_cases hid : key % 16 = 2
    · rw [hid] at he hjb
      rw [h2 e.1 e.2 j pc cnt ev he hij hj] at hjb
      cases hjb
    · exact done_of_arrive hpre hX ht hU hk he hij hj hjb hid

end Stats

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The statistics credit barriers are gated unit objects

Stage `st`'s credit barrier of CTA `c` (`statsBar`, count 128) is a unit object
(`MbarRing.Unit.Obj`, offset 1): its arrivals are the release arrivals without transaction bytes
of the CTA's 128 correction threads (`corrThread`), its polls the softmax threads' of the stage,
with the parity of their earlier successful polls plus one (`StatsFacts.credit_arrive`,
`credit_poll`; no copy, commit, bulk copy, cancellation request or invalidation touches it). Its
history starts with its only initialization (`StatsInit`, the premise of the ring barriers'
`RingInit` for these barriers).

It is gated by the softmax polls (`MbarRing.Unit.Gate`): correction thread `a` is paired with the
softmax threads of the stage's warp handling its rows (`softPair`). Its credit arrival of use
`s ≥ 1` follows its `bar.sync` of ordinal `s` on the statistics barrier (`corr_credit`), whose
generation the partner softmax lane's `bar.arrive` of ordinal `s` joins (a rendezvous,
`Sources.arrive_key_of_credit`), and that arrival follows the lane's credit poll with `s` earlier
successful ones (`soft_credit`), which spins: an enabling path poll, arrival, `bar.sync`, credit
arrival (`gate_path`). That the partner lane made its arrival of the ordinal is `SoftArrives`, a
premise: a passed `bar.sync` has every participant's arrival unless the participant exited, and an
exited softmax lane made all its arrivals (the role layer's exit counts).

So `StatsCredit` holds (`statsCredit`, `MbarRing.Unit.Gate.handoff`), and a softmax thread
blocked at its credit wait is one use ahead of the barrier's phase, which some correction thread
has not yet completed (`creditBlocked`, `MbarRing.Unit.Gate.blocked`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof CtaBarrier PTX.V5 PTX.V5.Core PTX.V5.Domain
open AsyncCopy

noncomputable section

namespace Stats

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {K : Kernel}
  {A : List Assumption}

/-- Correction thread `a` (of the 128) of CTA `c`. -/
@[expose] def corrThread (L : Launch) (c : Nat) (a : Fin 128) : Nat := c * L.block + (256 + a.val)

/-- Softmax thread `h` of stage `st` handles the rows of correction thread `a` of CTA `c`. -/
@[expose] def softPair (L : Launch) (c st : Nat) (a : Fin 128) (h : Nat) : Prop :=
  ctaOf L h = c ∧ warpOf L h = a.val / 32 + 4 * st

/-- **The initialization premise** of the credit barriers: each history starts with its only
initialization, without fault, with count 128. -/
@[expose] def StatsInit (L : Launch) (X : Execution) : Prop :=
  ∀ c st, st < 2 → PairTmaRing.InitFirst X (statsBar L c st) 128

/-- **The partner arrival premise**: a passed `bar.sync` of a statistics barrier has, for every
lane of the barrier's softmax warp, its event on the barrier of the same ordinal. -/
@[expose] def SoftArrives (L : Launch) (X : Execution) : Prop :=
  ∀ {y j pc st k h : Nat}, st < 2 → k < 4 → X.IsBarrier (y, j) (statsId st k) (some 64) pc →
    j + 1 < (X.tr y).length → h < L.threads → ctaOf L h = ctaOf L y → warpOf L h = k + 4 * st →
      ∃ i pc' cnt md, X.get (h, i) = some ⟨pc', .bar (statsId st k) cnt md⟩ ∧
        barOrd X h i (statsId st k) = barOrd X y j (statsId st k)

theorem corrThread_facts (hpre : Pre P L mem0) {c : Nat} (hc : c < L.grid) (a : Fin 128) :
    corrThread L c a < L.threads ∧ ctaOf L (corrThread L c a) = c ∧
      warpOf L (corrThread L c a) = 8 + a.val / 32 := by
  have hb := hpre.block
  have ha := a.isLt
  unfold corrThread ctaOf warpOf Launch.threads
  rw [hb] at *
  refine ⟨by nlinarith, by omega, by omega⟩

theorem corrThread_inj (L : Launch) (c : Nat) : Function.Injective (corrThread L c) := by
  intro a b h
  unfold corrThread at h
  exact Fin.ext (by omega)

/-- A correction thread of CTA `c` is one of its 128. -/
theorem corrThread_of (hpre : Pre P L mem0) {c g : Nat} (h : corrIn L c g) :
    ∃ a, g = corrThread L c a := by
  obtain ⟨-, hc, h8, h12⟩ := h
  have hb := hpre.block
  simp only [ctaOf, warpOf, hb] at hc h8 h12
  refine ⟨⟨g % 512 - 256, by omega⟩, ?_⟩
  unfold corrThread
  rw [hb]
  simp only
  omega

/-- A thread of CTA `c` is a launched thread when the arrival thread of `c` is. -/
theorem thread_lt_of_cta {g h : Nat} (hg : g < L.threads) (hc : ctaOf L h = ctaOf L g) :
    h < L.threads := by
  have := cta_lt hg
  unfold ctaOf Launch.threads at *
  rw [← hc] at this
  have hb : 0 < L.block := by
    rcases Nat.eq_zero_or_pos L.block with h0 | h0
    · rw [h0, Nat.mul_zero] at hg; omega
    · exact h0
  calc h < (h / L.block + 1) * L.block := by
        have := Nat.lt_div_mul_add (a := h) hb
        rw [Nat.add_mul, Nat.one_mul]
        exact this
    _ ≤ L.grid * L.block := Nat.mul_le_mul_right _ this

/-- **Stage `st`'s credit barrier of CTA `c` is a unit object** of the CTA's correction
threads. -/
theorem obj (hpre : Pre P L mem0) (hX : Consistent L K A mem0 X) (ht : StatsFacts L X)
    (htm : TmemFacts L X) (hinit : StatsInit L X) {c st : Nat} (hst : st < 2) :
    MbarRing.Unit.Obj X (statsBar L c st) 128 (corrThread L c) 1 where
  pos := by decide
  inj := corrThread_inj L c
  src r hr := by
    cases record_source hX.tma.2.2.1 hr with
    | init _ _ ha => exact .init ha
    | inval _ he _ => exact (htm.no_inval he).elim
    | @arrive g j pc tx cnt rel sc hid he ha =>
      have hg := event_thread_lt hX he
      obtain ⟨h8, h12, hc, rfl, rfl, rfl⟩ := ht.credit_arrive hg hst he
      subst hc
      exact .arrive hid (corrThread_of hpre ⟨hg, rfl, h8, h12⟩) he ha
    | wait hid he ha => exact .poll hid he ha
    | tensor _ he hm _ => exact (ht.credit_tensor hst he hm).elim
    | increment _ he _ => exact (htm.no_arriveOn he).elim
    | arriveOn _ he _ _ _ => exact (htm.no_arriveOn he).elim
    | bulk _ he _ _ _ => exact (htm.no_bulk he).elim
    | commit _ he htg _ => exact (ht.credit_commit hst he htg).elim
    | clc _ he _ _ _ => exact (htm.no_clc he).elim
  init := hinit c st hst
  noInval := objects_noInval hX.tma.2.2.1 (fun _ _ ⟨_, he⟩ => htm.no_inval he) _
  parity he := (ht.credit_poll (event_thread_lt hX he) hst he).2.2.2.1
  δ_le := le_refl 1

/-- **The gate path**: correction thread `a`'s credit arrival of use `s` is enabled by each
partner softmax lane's credit poll with `s` earlier successful ones. -/
theorem gate_path (hpre : Pre P L mem0) (hX : Consistent L K A mem0 X) (ht : StatsFacts L X)
    (hsoft : SoftArrives L X)
    (hspin : ∀ w pc m q acq sc, X.get w = some ⟨pc, .wait m q true acq sc⟩ →
      ∃ exit, K.CanonicalSpin pc exit)
    {c st : Nat} (hst : st < 2) {a : Fin 128} {h i pc : Nat} {sc : MbarScope}
    (hpair : softPair L c st a h)
    (he : X.get (corrThread L c a, i) = some ⟨pc, .arrive (statsBar L c st) 0 1 true sc⟩) :
    ∃ j pc' p acq sc', X.get (h, j) = some ⟨pc', .wait (statsBar L c st) p true acq sc'⟩ ∧
      okPolls (statsBar L c st) ((X.tr h).take j) + 1 =
        arrivals (statsBar L c st) ((X.tr (corrThread L c a)).take i) + 1 ∧
      Relation.TransGen (DepStep L K X) (.thread (h, j), true)
        (.thread (corrThread L c a, i), false) := by
  set g := corrThread L c a with hgdef
  set s := arrivals (statsBar L c st) ((X.tr g).take i) with hsdef
  have hg := event_thread_lt hX he
  obtain ⟨h8, h12, hcg, -⟩ := ht.credit_arrive hg hst he
  have hcl : c < L.grid := hcg ▸ cta_lt hg
  obtain ⟨-, hcg', hwg⟩ := corrThread_facts hpre hcl a
  set k := a.val / 32 with hkdef
  have hk : k < 4 := by have := a.isLt; omega
  have hid2 : statsId st k ≠ 2 := by unfold statsId; omega
  -- the correction's `bar.sync` of ordinal `s`
  have hcc := ht.corr_credit (g := g) (i := i) hg h8 h12 hst he (by rw [← hcg])
  rw [hwg, show 8 + k - 5 + 4 * st = statsId st k by unfold statsId; omega] at hcc
  obtain ⟨y, pcy, cnty, my, hyi, hyget, hyo⟩ :=
    exists_bar (X := X) (g := g) (x := i) (id := statsId st k) (c := s) (by omega)
  obtain ⟨hcy, st', k', hst', hk', hid', hw'⟩ := stats_of_bar ht hg hyget hid2
  obtain ⟨rfl, rfl⟩ := statsId_inj hk hk' hid'
  have hmy : my = .sync := by
    rcases hw' with ⟨h1, -⟩ | ⟨-, h2⟩
    · omega
    · exact h2
  subst hmy hcy
  have hf : X.IsBarrier (g, y) (statsId st k) (some 64) pcy := hyget
  have hpassed : y + 1 < (X.tr g).length := by have := len_of_get he; simp only at this; omega
  -- the partner softmax lane's arrival of ordinal `s`
  obtain ⟨hch, hwh⟩ := hpair
  have hh : h < L.threads := thread_lt_of_cta hg (by rw [hch, hcg'])
  obtain ⟨i', pc', cnt', md, hhget, hord⟩ := hsoft hst hk hf hpassed hh (by rw [hch, hcg'])
    (by omega)
  obtain ⟨hch', -, -, -, -, hidh, -⟩ := stats_of_bar ht hh hhget hid2
  subst hch'
  -- its credit poll with `s` earlier successful ones
  have hcr := ht.soft_credit hh (by omega) hhget hid2
  rw [show warpOf L h / 4 = st by omega, hch, hord, hyo] at hcr
  obtain ⟨j, pcw, p, acq, scw, hji, hw, hjq⟩ :=
    MbarRing.Poll.exists_nth (X := X) (m := statsBar L c st) (g := h) (k := i') (n := s)
      (by omega)
  have hnth : MbarRing.Poll.nth X (statsBar L c st) h s = j := by
    rw [← hjq, MbarRing.Poll.nth_eq hw]
  have g1 := MbarRing.Poll.guard (m := statsBar L c st) (g := h) (k := i') hspin
    (len_of_get hhget) (n := s) (by omega)
  rw [hnth] at g1
  -- the rendezvous of the arrival and the `bar.sync`
  have hS := sources ht (st := st) hk
  have hG := shape hpre hst hk
  have hsame : SameCta L h g := ⟨hh, hg, by
    unfold ctaOf at hch hcg'
    rw [hch, hcg']⟩
  have hke := hS.arrive_key_of_credit hX hG hhget hh hsame.2.2.symm hf hpassed
    (by unfold barOrd at hord; exact hord.symm)
  obtain ⟨key, hkf, hdone⟩ := ctaBarDone_of_returned hX hf hpassed
  have hkey := hS.arrival_key hX hG hf (CtaBarK.arrival hkf)
  simp only at hkey hke
  unfold barOrd at hord
  rw [hkey, ← hord] at hkf hdone
  obtain ⟨ic, hcomp⟩ := hdone
  -- the partner's arrival is a witness of the `bar.sync`'s return
  have hwit : Witness L X (.thread (h, i')) (g, y) :=
    Witness.of_ctaBarCounted hkf hcomp hke hsame.2.2
  have g2 : Resumes K X (g, y) (g, i) :=
    Resumes.of_blocking hyget (b := false) rfl ⟨rfl, hyi, len_of_get he⟩
  refine ⟨j, pcw, p, acq, scw, hw, by omega, ?_⟩
  exact ((Relation.TransGen.single (DepStep.of_resumes L g1)).tail
    (DepStep.of_witness L hwit)).tail (DepStep.of_resumes L g2)

/-- **Stage `st`'s credit barrier of CTA `c` is gated by the softmax polls.** -/
theorem gate (hpre : Pre P L mem0) (hX : Consistent L K A mem0 X) (ht : StatsFacts L X)
    (htm : TmemFacts L X) (hinit : StatsInit L X) (hsoft : SoftArrives L X)
    (hspin : ∀ w pc m q acq sc, X.get w = some ⟨pc, .wait m q true acq sc⟩ →
      ∃ exit, K.CanonicalSpin pc exit)
    {c st : Nat} (hst : st < 2) :
    MbarRing.Unit.Gate L K A X (statsBar L c st) 128 (corrThread L c) 1 (softIn L c st)
      (softPair L c st) where
  toObj := obj hpre hX ht htm hinit hst
  cover h hh := by
    obtain ⟨-, hc, hw8, hws⟩ := hh
    have hb := hpre.block
    refine ⟨⟨h % L.block % 128, by rw [hb]; omega⟩, hc, ?_⟩
    unfold warpOf at *
    rw [hb] at *
    simp only
    omega
  partner a := by
    have hb := hpre.block
    have ha := a.isLt
    refine ⟨c * L.block + (128 * st + a.val), ?_, ?_⟩ <;> simp only [ctaOf, warpOf, hb] <;>
      omega
  gate hpair he _ := gate_path hpre hX ht hsoft hspin hst hpair he
  acq hh he := (ht.credit_poll hh.1 hst he).2.2.2.2 rfl
  cta a h hh := by
    obtain ⟨hlt, hc, -, -⟩ := hh
    obtain ⟨hlt', hc', -⟩ := corrThread_facts hpre (hc ▸ cta_lt hlt) a
    exact ⟨hlt', hlt, by unfold ctaOf at hc hc'; rw [hc, hc']⟩

/-- **The statistics credit handoff** (`StatsCredit`). -/
theorem statsCredit (hpre : Pre P L mem0) (hX : Consistent L K A mem0 X) (ht : StatsFacts L X)
    (htm : TmemFacts L X) (hinit : StatsInit L X) (hsoft : SoftArrives L X)
    (hspin : ∀ w pc m q acq sc, X.get w = some ⟨pc, .wait m q true acq sc⟩ →
      ∃ exit, K.CanonicalSpin pc exit) :
    StatsCredit L X := fun _ _ hst =>
  MbarRing.UnitHandoff.mono ((gate hpre hX ht htm hinit hsoft hspin hst).handoff hX)
    (fun _ hg => corrThread_of hpre hg) (fun _ hh => hh)

/-- **Who blocks a softmax thread at its credit wait.** A softmax thread of stage `st` of CTA `c`
whose credit barrier ends in a phase of the parity its next poll does not find has polled
successfully once more than that phase, and some correction thread of the CTA has exactly that
phase's number of counted credit arrivals. -/
@[expose] def CreditBlocked (L : Launch) (X : Execution) : Prop :=
  ∀ c st h, st < 2 → softIn L c st h → ∀ {before : MBarrier.State},
    MBarrier.stateBefore (X.objects (statsBar L c st)) (X.objects (statsBar L c st)).length =
      some before →
    before.phase % 2 = (okPolls (statsBar L c st) (X.tr h) + 1) % 2 →
      before.phase + 1 = okPolls (statsBar L c st) (X.tr h) ∧
        ∃ a, (X.objects (statsBar L c st)).countP
          (MbarRing.Unit.unitsOf (corrThread L c a)) = before.phase

theorem creditBlocked (hpre : Pre P L mem0) (hX : Consistent L K A mem0 X) (ht : StatsFacts L X)
    (htm : TmemFacts L X) (hinit : StatsInit L X) (hsoft : SoftArrives L X)
    (hspin : ∀ w pc m q acq sc, X.get w = some ⟨pc, .wait m q true acq sc⟩ →
      ∃ exit, K.CanonicalSpin pc exit) :
    CreditBlocked L X := fun _ _ _ hst hh _ hs hp =>
  (gate hpre hX ht htm hinit hsoft hspin hst).blocked hX hh hs hp

end Stats

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The output barriers form a ring of two unit objects

Stage `st`'s staged barrier (`stagedBar`, count 128) and free barrier (`freeBar`, count 32) of a
CTA `c < grid` are a ring of two unit objects (`MbarRing.Unit.Ring`, `unitRing`): the CTA's 128
correction threads (`Stats.corrThread`) make the staged barrier's release arrivals, each after
more successful polls of the free barrier than its earlier staged arrivals, and the CTA's 32 store
lanes (`storeThread`) make the free barrier's, each after more successful polls of the staged
barrier than its earlier free arrivals (`OutputFacts.staged_arrive`, `free_arrive`). The store
lanes poll the staged barrier at the parity of their earlier successful polls, the correction
threads the free barrier at that parity plus one (`staged_poll`, `free_poll`); no copy, commit,
bulk copy, cancellation request or invalidation touches either barrier. Each history starts with
its only initialization (`OutputInit`, a premise as `RingInit`).

The ring's attribution (`MbarRing.Items.Ring`) gives the handoffs of both barriers:
`OutputHandoff` (`outputHandoff`). Both barriers are gated unit objects
(`MbarRing.Unit.Ring.fullGate`, `emptyGate`), so a store lane blocked at a staged wait and a
correction thread blocked at a free wait are one use ahead of a phase some producer has not
completed (`StoreBlocked`, `storeBlocked`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
open AsyncCopy

noncomputable section

namespace Output

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {K : Kernel}
  {A : List Assumption}

/-- Store lane `b` of CTA `c` (warp 13). -/
@[expose] def storeThread (L : Launch) (c : Nat) (b : Fin 32) : Nat := c * L.block + (416 + b.val)

/-- **The initialization premise** of the output barriers: each history starts with its only
initialization, without fault, with the barrier's count. -/
@[expose] def OutputInit (L : Launch) (X : Execution) : Prop :=
  ∀ c st, st < 2 → PairTmaRing.InitFirst X (stagedBar L c st) 128 ∧
    PairTmaRing.InitFirst X (freeBar L c st) 32

theorem storeThread_facts (hpre : Pre P L mem0) {c : Nat} (hc : c < L.grid) (b : Fin 32) :
    storeThread L c b < L.threads ∧ ctaOf L (storeThread L c b) = c := by
  have hb := hpre.block
  have := b.isLt
  unfold storeThread ctaOf Launch.threads
  rw [hb] at *
  exact ⟨by nlinarith, by omega⟩

/-- A store lane of CTA `c` is one of its 32. -/
theorem storeThread_of (hpre : Pre P L mem0) {c g : Nat} (h : storeIn L c g) :
    ∃ b, g = storeThread L c b := by
  obtain ⟨-, hc, h13⟩ := h
  have hb := hpre.block
  simp only [ctaOf, warpOf, hb] at hc h13
  refine ⟨⟨g % 512 - 416, by omega⟩, ?_⟩
  unfold storeThread
  rw [hb]
  simp only
  omega

/-- **The output barriers of stage `st` of CTA `c` are a ring of two unit objects.** -/
theorem unitRing (hpre : Pre P L mem0) (hX : Consistent L K A mem0 X) (ht : OutputFacts L X)
    (htm : TmemFacts L X) (hinit : OutputInit L X)
    (hspin : ∀ w pc m q acq sc, X.get w = some ⟨pc, .wait m q true acq sc⟩ →
      ∃ exit, K.CanonicalSpin pc exit)
    {c st : Nat} (hc : c < L.grid) (hst : st < 2) :
    MbarRing.Unit.Ring L K A X (stagedBar L c st) (freeBar L c st) 128 32 (Stats.corrThread L c)
      (storeThread L c) where
  F :=
    { pos := by decide
      inj := Stats.corrThread_inj L c
      src := fun r hr => by
        cases record_source hX.tma.2.2.1 hr with
        | init _ _ ha => exact .init ha
        | inval _ he _ => exact (htm.no_inval he).elim
        | @arrive g j pc tx cnt rel sc hid he ha =>
          have hg := event_thread_lt hX he
          obtain ⟨h8, h12, hcg, rfl, rfl, rfl, -⟩ := ht.staged_arrive hg hst he
          subst hcg
          exact .arrive hid (Stats.corrThread_of hpre ⟨hg, rfl, h8, h12⟩) he ha
        | wait hid he ha => exact .poll hid he ha
        | tensor _ he hm _ => exact ((ht.stage_tensor hst he).1 hm).elim
        | increment _ he _ => exact (htm.no_arriveOn he).elim
        | arriveOn _ he _ _ _ => exact (htm.no_arriveOn he).elim
        | bulk _ he _ _ _ => exact (htm.no_bulk he).elim
        | commit _ he htg _ => exact ((ht.stage_commit hst he).1 htg).elim
        | clc _ he _ _ _ => exact (htm.no_clc he).elim
      init := (hinit c st hst).1
      noInval := objects_noInval hX.tma.2.2.1 (fun _ _ ⟨_, he⟩ => htm.no_inval he) _
      parity := fun he => by
        rw [Nat.add_zero]
        exact (ht.staged_poll (event_thread_lt hX he) hst he).2.2.1
      δ_le := Nat.zero_le 1 }
  E :=
    { pos := by decide
      inj := fun a b h => Fin.ext (by unfold storeThread at h; omega)
      src := fun r hr => by
        cases record_source hX.tma.2.2.1 hr with
        | init _ _ ha => exact .init ha
        | inval _ he _ => exact (htm.no_inval he).elim
        | @arrive g j pc tx cnt rel sc hid he ha =>
          have hg := event_thread_lt hX he
          obtain ⟨h13, hcg, rfl, rfl, rfl, -⟩ := ht.free_arrive hg hst he
          subst hcg
          exact .arrive hid (storeThread_of hpre ⟨hg, rfl, h13⟩) he ha
        | wait hid he ha => exact .poll hid he ha
        | tensor _ he hm _ => exact ((ht.stage_tensor hst he).2 hm).elim
        | increment _ he _ => exact (htm.no_arriveOn he).elim
        | arriveOn _ he _ _ _ => exact (htm.no_arriveOn he).elim
        | bulk _ he _ _ _ => exact (htm.no_bulk he).elim
        | commit _ he htg _ => exact ((ht.stage_commit hst he).2 htg).elim
        | clc _ he _ _ _ => exact (htm.no_clc he).elim
      init := (hinit c st hst).2
      noInval := objects_noInval hX.tma.2.2.1 (fun _ _ ⟨_, he⟩ => htm.no_inval he) _
      parity := fun he => (ht.free_poll (event_thread_lt hX he) hst he).2.2.2.1
      δ_le := le_refl 1 }
  gateP he := (ht.staged_arrive (event_thread_lt hX he) hst he).2.2.2.2.2.2
  gateC he := (ht.free_arrive (event_thread_lt hX he) hst he).2.2.2.2.2
  spins := hspin
  acqF he := (ht.staged_poll (event_thread_lt hX he) hst he).2.2.2 rfl
  acqE he := (ht.free_poll (event_thread_lt hX he) hst he).2.2.2.2 rfl
  cta a b := by
    obtain ⟨h1, h2, -⟩ := Stats.corrThread_facts hpre hc a
    obtain ⟨h3, h4⟩ := storeThread_facts hpre hc b
    exact ⟨h1, h3, by unfold ctaOf at h2 h4; rw [h2, h4]⟩

/-- A handoff with consumers of a CTA beyond the grid holds: there are none. -/
theorem handoff_out {c : Nat} (hc : ¬ c < L.grid) {m : Loc} {prod cons : Nat → Prop} {δ : Nat}
    (hcons : ∀ h, cons h → h < L.threads ∧ ctaOf L h = c) :
    MbarRing.UnitHandoff L X m prod cons δ := by
  intro h _ _ _ _ _ _ hh
  obtain ⟨hlt, hcta⟩ := hcons h hh
  exact absurd (hcta ▸ cta_lt hlt) hc

/-- **The output handoffs** (`OutputHandoff`). -/
theorem outputHandoff (hpre : Pre P L mem0) (hX : Consistent L K A mem0 X) (ht : OutputFacts L X)
    (htm : TmemFacts L X) (hinit : OutputInit L X)
    (hspin : ∀ w pc m q acq sc, X.get w = some ⟨pc, .wait m q true acq sc⟩ →
      ∃ exit, K.CanonicalSpin pc exit) :
    OutputHandoff L X := by
  intro c st hst
  by_cases hc : c < L.grid
  · have R := unitRing hpre hX ht htm hinit hspin hc hst
    exact ⟨MbarRing.UnitHandoff.mono (R.full_handoff hX)
        (fun _ hg => Stats.corrThread_of hpre hg) (fun _ hh => storeThread_of hpre hh),
      MbarRing.UnitHandoff.mono (R.empty_handoff hX)
        (fun _ hg => storeThread_of hpre hg) (fun _ hh => Stats.corrThread_of hpre hh)⟩
  · exact ⟨handoff_out hc fun _ hh => ⟨hh.1, hh.2.1⟩, handoff_out hc fun _ hh => ⟨hh.1, hh.2.1⟩⟩

/-- **Who blocks the output stages.** A store lane of CTA `c` whose stage's staged barrier ends in
a phase of the parity its next poll does not find has polled successfully as many times as that
phase, and some correction thread of the CTA has exactly that phase's number of counted staged
arrivals; a correction thread whose stage's free barrier ends in such a phase has polled
successfully once more than it, and some store lane has exactly that phase's number of counted
free arrivals. -/
@[expose] def StoreBlocked (L : Launch) (X : Execution) : Prop :=
  ∀ c st, st < 2 →
    (∀ h, storeIn L c h → ∀ {before : MBarrier.State},
      MBarrier.stateBefore (X.objects (stagedBar L c st)) (X.objects (stagedBar L c st)).length =
        some before →
      before.phase % 2 = okPolls (stagedBar L c st) (X.tr h) % 2 →
        before.phase = okPolls (stagedBar L c st) (X.tr h) ∧
          ∃ a, (X.objects (stagedBar L c st)).countP
            (MbarRing.Unit.unitsOf (Stats.corrThread L c a)) = before.phase) ∧
    (∀ h, Stats.corrIn L c h → ∀ {before : MBarrier.State},
      MBarrier.stateBefore (X.objects (freeBar L c st)) (X.objects (freeBar L c st)).length =
        some before →
      before.phase % 2 = (okPolls (freeBar L c st) (X.tr h) + 1) % 2 →
        before.phase + 1 = okPolls (freeBar L c st) (X.tr h) ∧
          ∃ b, (X.objects (freeBar L c st)).countP
            (MbarRing.Unit.unitsOf (storeThread L c b)) = before.phase)

theorem storeBlocked (hpre : Pre P L mem0) (hX : Consistent L K A mem0 X) (ht : OutputFacts L X)
    (htm : TmemFacts L X) (hinit : OutputInit L X)
    (hspin : ∀ w pc m q acq sc, X.get w = some ⟨pc, .wait m q true acq sc⟩ →
      ∃ exit, K.CanonicalSpin pc exit) :
    StoreBlocked L X := by
  intro c st hst
  refine ⟨fun h hh before hs hp => ?_, fun h hh before hs hp => ?_⟩
  · have R := unitRing hpre hX ht htm hinit hspin (hh.2.1 ▸ cta_lt hh.1) hst
    have := (R.fullGate hX).blocked hX (storeThread_of hpre hh) hs (by rw [Nat.add_zero]; exact hp)
    rwa [Nat.add_zero] at this
  · have R := unitRing hpre hX ht htm hinit hspin (hh.2.1 ▸ cta_lt hh.1) hst
    exact (R.emptyGate hX).blocked hX (Stats.corrThread_of hpre hh) hs hp

end Output

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The other proxies at the statistics words and the staging buffers

An access of another proxy covering a shared byte is an MMA operand read, a tensor store's
source read, a tensor load's write, a CLC response write or a bulk copy's access
(`Execution.shared_intent`). The kernel has no CLC request or bulk copy (`TmemFacts`); a tensor
load writes a Q or KV ring region (`RingFacts.write`); a tensor store reads a staging buffer
(`OutputFacts.store_tma`); and an MMA operand read of shared memory reads a Q or KV ring region
(`MmaReadsRings`, the region layer's premise: the MMA warp's shared-memory descriptors name only
the ring stages, P being read from Tensor Memory). The ring regions start at offset `68608`, past
the statistics words (`332` to `1356`) and the staging buffers (`3072` to `68608`).

So no access of another proxy touches a statistics byte (`statsAsync`, the premise `hasync` of
`Stats.stats_ordered`), and the accesses of another proxy to a staging byte are tensor-store
source reads (`stagingAsync`, the premise `hasync` of `Output.staging_ordered`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
open AsyncCopy

noncomputable section

/-- **The MMA region premise**: an MMA operand read of a shared byte reads a Q or KV ring
region. -/
@[expose] def MmaReadsRings (L : Launch) (X : Execution) : Prop :=
  ∀ i isB idx l, AsyncCovers X i (.mmaRead isB idx) l → l.space = .shared →
    ∃ c b, FBar.isFull b ∧ InRegion L c b l

variable {L : Launch} {K : Kernel} {A : List Assumption} {mem0 : Mem0} {X : Execution}

/-- A ring region lies past the staging buffers. -/
theorem region_past {c : Nat} {b : FBar} {l : Loc} (hb : b.isFull) (h : InRegion L c b l) :
    L.sharedBase + 68608 ≤ l.addr := by
  obtain ⟨-, -, h1, -⟩ := h
  cases b <;> simp only [FBar.isFull, Bool.false_eq_true] at hb <;>
    simp only [FBar.regionOff] at h1 <;> omega

/-- **An access of another proxy to a shared byte** is past the staging buffers, or a tensor
store's source read of a staging byte. -/
theorem async_shared (hX : Consistent L K A mem0 X) (hr : RingFacts L X) (ho : OutputFacts L X)
    (htm : TmemFacts L X) (hmma : MmaReadsRings L X) {i : EvId} {p : Part} {a : Acc} {w : Bool}
    {l : Loc} (h : X.Intent (.async i p) a w) (hc : a.Covers l) (hs : l.space = .shared) :
    L.sharedBase + 68608 ≤ l.addr ∨ (∃ x y k, p = .read (.store x y k)) ∧ InStaging L l := by
  rcases Execution.shared_intent h hc hs with ⟨e, he, -⟩ | ⟨i', isB, idx, he⟩ |
    ⟨i', x, y, k, he⟩ | ⟨i', x, y, k, he⟩ | ⟨i', c, s, tg, he, ⟨pc, hci⟩, -⟩ |
    ⟨i', q, s, -, ⟨pc, hb⟩⟩ | ⟨i', -, ⟨pc, hb⟩⟩
  · cases he
  · cases he
    obtain ⟨c, b, hb, hreg⟩ := hmma i isB idx l ⟨a, w, h, hc⟩ hs
    exact .inl (region_past hb hreg)
  · cases he
    obtain ⟨-, sp, addr, ⟨pc, hget⟩, hloc, hsz⟩ := h
    obtain ⟨-, st, hst, hsrc⟩ := ho.store_tma (event_thread_lt hX hget) hget
    have hl' := hsrc.2.1 x y k a.loc hloc
    have hla : l = a.loc := by
      obtain ⟨h1, h2, h3, h4⟩ := hc
      rw [hsz] at h4
      cases l
      cases ha : a.loc
      rw [ha] at h1 h2 h3 h4
      simp only at h1 h2 h3 h4
      rw [h1, h2, show _ = _ from Nat.le_antisymm (by omega) h3]
    rw [← hla] at hl'
    obtain ⟨h1, -, h3, h4⟩ := hl'
    exact .inr ⟨⟨x, y, k, rfl⟩, h1, by omega, by omega⟩
  · cases he
    obtain ⟨-, -, -, b, -, hb, -, hreg⟩ := hr.write (g := i.1) (k := i.2) ⟨a, w, h, hc⟩
    exact .inl (region_past hb hreg)
  · exact (htm.no_clc hci).elim
  · exact (htm.no_bulk hb).elim
  · exact (htm.no_prefetch hb).elim

/-- **No access of another proxy touches a statistics byte.** -/
theorem statsAsync (hX : Consistent L K A mem0 X) (hr : RingFacts L X) (ho : OutputFacts L X)
    (htm : TmemFacts L X) (hmma : MmaReadsRings L X) :
    ∀ i p a w l, X.Intent (.async i p) a w → a.Covers l → InStatsArea L l → False := by
  intro i p a w l h hc ⟨hs, h1, h2⟩
  rcases async_shared hX hr ho htm hmma h hc hs with h3 | ⟨-, -, h3, -⟩ <;> omega

/-- **The accesses of another proxy to a staging byte are tensor-store source reads.** -/
theorem stagingAsync (hX : Consistent L K A mem0 X) (hr : RingFacts L X) (ho : OutputFacts L X)
    (htm : TmemFacts L X) (hmma : MmaReadsRings L X) :
    ∀ i p a w l, X.Intent (.async i p) a w → a.Covers l → InStaging L l →
      ∃ x y k, p = .read (.store x y k) := by
  intro i p a w l h hc ⟨hs, h1, h2⟩
  rcases async_shared hX hr ho htm hmma h hc hs with h3 | ⟨hp, -⟩
  · omega
  · exact hp

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The static schedule

Every role of both CTAs of cluster `c` (but the odd CTA's MMA warp) walks the items
`c, c + G, c + 2G, …` below the item count `T` (`G = P.clusters`, `T = P.items`). Under `Pre`:

* **Items.** Item `i` exists exactly when `i < count G T c` (`work_lt_iff`), its work item is
  the `i`-th smallest of `visits G T c` (`visits_eq`, `work_strictMono`, `work_mem_visits`), and
  the code's coordinates of an item are the exact split of its index into (batch, head, query
  block) (`coords_eq`, `coords_lt`): the parameter objects divide exactly (`Divmod.Exact`).
* Both CTAs of a cluster, all of whose threads have cluster `c`, walk the same items
  (`work_of_cluster`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Schedule
open PTX PTX.Proof PTX.PCC StaticSchedule PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-! ### The launch's schedule parameters -/

theorem clusterCount_eq (hpre : Pre P L mem0) : clusterCount L = P.clusters := by
  simp only [clusterCount, hpre.grid, hpre.cluster]
  omega

theorem totOf_items (hpre : Pre P L mem0) : totOf L = P.items := by
  rw [totOf_eq hpre]
  have := hpre.scheduleRange
  omega

/-- The work items of thread `g` are those of its cluster. -/
theorem work_of_cluster {g g' : Nat} (h : clusterOf L g = clusterOf L g') (i : Nat) :
    workOf L g i = workOf L g' i := by
  simp only [workOf, h]

/-! ### Items -/

/-! ### Coordinates -/

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Schedule

/-! # The cluster start

All 1024 threads of a cluster pass one cluster-barrier phase, after the barrier initializations
and their `fence.mbarrier_init.release.cluster`: a relaxed, unaligned arrival and an unaligned
wait (`ClusterFacts`). From it:

* **ClusterOk.** Each thread's operations alternate (`ops_alternate`), so no cluster-barrier
  collective faults (`no_cluster_fault`); none is aligned, so none mismatches
  (`no_cluster_mismatch`).
* **InitPublished.** Every barrier initialization is published to every event of the cluster
  that is not of the prologue's kinds (`init_published`): the restricted pattern of
  OBJ-MBAR-INIT-PUBLICATION (initialization, `fence.mbarrier_init`, relaxed arrival, wait of the
  same generation, program order), since a relaxed arrival does not synchronize.
* **PeerStarted.** Every CTA of the cluster started before the issue of such an event
  (`peer_started`): thread 0 of the CTA shuffled before its arrival, the event's thread waited
  for that arrival, and the wait guards the event.

Publication is not order: the history of a barrier puts its initialization before an operation
only when the initialization happens before the operation (`object_not_before_of_baseCausality`),
and the relaxed arrival gives no such order. That a table barrier's initialization is the first
record of its history is therefore not a consequence of this protocol. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.ClusterStart
open PTX PTX.Proof ClusterLanes PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A thread's events before its first cluster-barrier operation are neither cluster-barrier
operations nor exits. -/
theorem before (hc : ClusterFacts L X) :
    ∀ g < L.threads, ∀ j < clFirst X g, ∀ ev, X.get (g, j) = some ev →
      (∀ op : ClusterOp, ev.kind ≠ .cluster op) ∧ ev.kind ≠ .exit := by
  intro g hg j hj ev he
  refine ⟨fun op hk => ?_, fun hk => ?_⟩
  · have h := V5.Progress.not_cluster_before hj he
    simp [PTX.isCluster, hk] at h
  · have h := hc.post hg he (by rw [hk]; exact id) (by rw [hk]; exact fun f h => by cases h)
    omega

theorem arrive' (hc : ClusterFacts L X) : ∀ g < L.threads, clFirst X g < (X.tr g).length →
    ∃ pc al, X.get (g, clFirst X g) = some ⟨pc, .cluster (.arrive false al)⟩ :=
  fun _ hg hl => (hc.arrive hg hl).imp fun _ h => ⟨_, h⟩

theorem wait' (hc : ClusterFacts L X) : ∀ g < L.threads, clFirst X g + 1 < (X.tr g).length →
    ∃ pc al, X.get (g, clFirst X g + 1) = some ⟨pc, .cluster (.wait al)⟩ :=
  fun _ hg hl => (hc.wait hg hl).imp fun _ h => ⟨_, h⟩

/-- **No cluster-barrier collective of the kernel faults.** -/
theorem no_cluster_fault (hX : Consistent L kernel asms mem0 X) (hc : ClusterFacts L X) :
    ¬ ClusterFault L X :=
  no_fault_of_ops hX.cluster (ClusterBlocking.of_consistent hX) hX.object
    (V5.Progress.ops_alternate hX hc.toStart)

/-- **No cluster-barrier operation of the kernel mismatches**: none is aligned, so neither
`barrier.cluster` clause of `AlignedMismatch` applies. -/
theorem no_cluster_mismatch (hX : Consistent L kernel asms mem0 X) (hc : ClusterFacts L X) :
    ¬ AlignedClass.cluster.Divergent L kernel X ∧ ¬ AlignedClass.cluster.Exited L kernel X := by
  have hal : ∀ {e : EvId} {pc : Nat} {op : ClusterOp},
      X.get e = some ⟨pc, .cluster op⟩ → op.aligned = false := by
    intro e pc op he
    rcases V5.Progress.cl_event hX hc.toStart he with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨g, h, i, j, pc, pc', op, op', -, hi, hj, -, hor, -⟩ :=
      (AlignedClass.divergent_cluster_iff L).mp h
    rcases hor with ho | ho
    · rw [hal hi] at ho; cases ho
    · rw [hal hj] at ho; cases ho
  · obtain ⟨e, f, k, pc, op, -, he, ha, -⟩ := (AlignedClass.exited_cluster_iff L).mp h
    rw [hal he] at ha; cases ha

/-- **Every barrier initialization is published to every later event of its cluster**: an event
of a thread of the same cluster whose kind is not the prologue's (nor undefined behaviour). -/
theorem init_published (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hc : ClusterFacts L X) {g0 a pc c : Nat} {m : Loc}
    (hinit : X.get (g0, a) = some ⟨pc, .mbInit m c⟩) {g j : Nat} {ev : Event}
    (he : X.get (g, j) = some ev) (hk : ¬ PreKind ev.kind) (hub : ∀ f, ev.kind ≠ .ub f)
    (hcl : clusterOf L g0 = clusterOf L g) : InitPublished L X (g0, a) (g, j) m := by
  have hg0 := V5.Frame.lt_of_get hX hinit
  have hg := V5.Frame.lt_of_get hX he
  -- `g` passed the start barrier, so `g0`, of its cluster, reached its arrival.
  obtain ⟨-, ha, -⟩ := start_of_post_event hX (by rw [hpre.block]; decide)
    hpre.oneDimLaunch.1 (before hc) (arrive' hc) (wait' hc) ⟨hg0, hg, hcl⟩ he
    (hc.post hg he hk hub)
  obtain ⟨_, _, hapres⟩ := hX.cluster.arrival_present ha
  obtain ⟨f, pcf, haf, hf, hfe⟩ := hc.fence hg0 (len_of_get hapres) hinit
  obtain ⟨b, rfl, -, -⟩ := hc.init_site hg0 hinit
  exact init_fence_published_of_post hX (by rw [hpre.block]; decide) hpre.oneDimLaunch.1
    (before hc) (arrive' hc)
    (wait' hc) ⟨pc, hinit⟩ hfe haf hf rfl rfl ⟨hg0, hg, hcl⟩ he (hc.post hg he hk hub)

/-- **Every CTA of a cluster started before the issue of a later event of the cluster**, an
event whose kind is not the prologue's: its thread 0's first shuffle precedes the event's issue
in the enabling order. -/
theorem peer_started (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hc : ClusterFacts L X) {g j : Nat} {ev : Event} (he : X.get (g, j) = some ev)
    (hk : ¬ PreKind ev.kind) (hub : ∀ f, ev.kind ≠ .ub f) {owner : Nat} (how : owner < L.grid)
    (hcl : L.clusterOfCta owner = clusterOf L g) (e : AsyncCopy.Ref) (hi : e.issuer = (g, j)) :
    PeerSharedStarted L kernel asms X e owner := by
  have hb : 0 < L.block := by rw [hpre.block]; decide
  have hg := V5.Frame.lt_of_get hX he
  have hj := hc.post hg he hk hub
  have hg0 : owner * L.block < L.threads := by
    simp only [Launch.threads]
    exact Nat.mul_lt_mul_of_pos_right how hb
  have hdiv : owner * L.block / L.block = owner := Nat.mul_div_cancel _ hb
  have hsc : SameCluster L (owner * L.block) g := ⟨hg0, hg, by rw [hdiv]; exact hcl⟩
  obtain ⟨-, ha, -⟩ := start_of_post_event hX hb hpre.oneDimLaunch.1 (before hc) (arrive' hc)
    (wait' hc) hsc he hj
  obtain ⟨_, _, hapres⟩ := hX.cluster.arrival_present ha
  obtain ⟨h0, pc, md, x, y, z, r, o, hs⟩ := hc.shfl0 hg0 (len_of_get hapres)
  refine ⟨(owner * L.block, 0), _, hg0, hdiv, hs, ?_⟩
  rw [hi]
  exact lifetime_of_post hX hb hpre.oneDimLaunch.1 (before hc) (arrive' hc) (wait' hc) hsc
    (blockingReturn_of_shfl hs h0 (len_of_get hapres)) he hj

end
end PTX.Kernels.FlashAttn4Fwd.Proof.ClusterStart

/-! # Every Tensor Memory load returns single-precision floats

A register of a Tensor Memory load returns a word that contains the value its read source wrote
(DEP-TC-LOAD-VALUE, `LoadReadOk`). Each register's source is an MMA (`LoadSources`): a softmax load
reads the last QK MMA of its tile (`Score.s_readSource`), a correction load the last PV MMA of the
previous tile (`OAcc.o_readSource`). An MMA result is the ideal `kind::f16` MMA's value with an f32
accumulator (assumption `fa4-fwd-ideal-arith`, `FloatFacts.mma_kind`; `TcMma.eval_f16`), a
single-precision float (`wrote_f32`; the kernel has no `tcgen05.cp`, `ScoreFacts.no_cp`, and a
store is not an MMA).

An f32 value fills its word, so the loaded word is that value (`load_floats`). No load reads a
word written by a `tcgen05.st` of the softmax or correction threads (packed f16 pairs of `P`, the
rescaled f32 accumulator, which the next PV MMA reads), which `LoadSources` states. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Floats

variable {L : Launch} {X : Execution} {K : Kernel} {mem0 : Mem0}

/-- Each register of a Tensor Memory load has a read source that is an MMA, with the value the
MMA wrote there. -/
@[expose] def LoadSources (L : Launch) (X : Execution) : Prop :=
  ∀ {h i a j : Nat} {vals : List Value}, h < L.threads → X.TLd (h, i) a vals .s32x32b →
    j < vals.length →
    ∃ src value, ReadSource L X .ld src (h, i) (tcDataCell32 L h a j) ∧
      Wrote L asms X src (tcDataCell32 L h a j) value ∧ IsMma X src

/-- **An MMA result of the kernel is a single-precision float.** -/
theorem result_f32 (hf : FloatFacts L X) {i : EvId} {cell : Cell} {v : Value}
    (h : Result L asms X i cell v) : ∃ r, v = .float .f32 r := by
  cases h with
  | overwrite hi _ _ ha =>
    exact eval_f16 (hf.mma_kind hi) (by rw [hf.mma_kind hi]; exact List.mem_singleton.mpr rfl) ha
  | accumulate hi _ _ _ _ ha =>
    exact eval_f16 (hf.mma_kind hi) (by rw [hf.mma_kind hi]; exact List.mem_singleton.mpr rfl) ha
  | accumulateStored hi _ _ _ _ ha =>
    exact eval_f16 (hf.mma_kind hi) (by rw [hf.mma_kind hi]; exact List.mem_singleton.mpr rfl) ha

/-- **The value an MMA leaves in a cell is a single-precision float.** -/
theorem wrote_f32 (ht : ScoreFacts L X) (hf : FloatFacts L X) {src : EvId} {cell : Cell}
    {v : Value} (h : Wrote L asms X src cell v) (hsrc : IsMma X src) :
    ∃ r, v = .float .f32 r := by
  rcases h with h | ⟨a, vals, sh, j, ⟨pc', hs⟩, -, -⟩ | ⟨c, k, cta, ops, row, col, lane, hcp, -⟩ |
      ⟨source, fr, ⟨⟨sp, hsh, -⟩, -⟩, -⟩
  · exact result_f32 hf h
  · obtain ⟨d, s, acc, mask, pc, hm⟩ := hsrc
    rw [hs] at hm
    cases hm
  · exact (ht.no_cp _ _ hcp).elim
  · exact (ht.no_shift _ _ hsh).elim

/-- **Every Tensor Memory load returns single-precision floats.** -/
theorem load_floats (hX : Consistent L K asms mem0 X) (ht : ScoreFacts L X)
    (hf : FloatFacts L X) (hs : LoadSources L X) {g k pc a : Nat} {vals : List Value}
    (hg : g < L.threads) (he : X.get (g, k) = some ⟨pc, .tc (.ld a vals .s32x32b)⟩) :
    F32s vals := by
  intro v hv
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  obtain ⟨src, value, hrs, hwr, hsrc⟩ := hs hg ⟨pc, he⟩ hj
  obtain ⟨word, hword, hc⟩ :=
    hX.tcRead.1 _ a vals _ j src _ value ⟨pc, he⟩ (loadCell32 ⟨pc, he⟩ hj) hrs hwr
  obtain ⟨r, rfl⟩ := wrote_f32 ht hf hwr hsrc
  rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hword
  rw [hword]
  rcases hc with ⟨-, rfl⟩ | ⟨hb, -⟩
  · exact ⟨r, rfl⟩
  · simp [Value.bytes, FloatFmt.bytes] at hb

end Floats

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The P-ready objects

Stage `st`'s P-ready object of a pair (`pReadyBar`, offset `144 + 8 st` of the leader CTA, count
512) is arrived on by the stage's 128 softmax threads and the 128 correction threads of each CTA
of the pair (`pProd`) and polled by the leader's MMA warp (`mmaIn`), whose first poll needs an
arrival. **PPhase**: its phase `u` holds each producer's arrival with `u` earlier ones (a softmax
thread's arrival of score tile `u`, a correction thread's credit `u`), and the MMA warp's poll with
`u` earlier successful polls observes it: the unit handoff with offset 0 (`PReadyHandoff`). Its
derivation from the object's history (`MbarRing.Multi.phase_of_counts`: every phase needs one unit
of every producer, a unit of use `u` is enabled by the polls before `u`) is the ring layer's, and
the protocol takes it as its premise (derived in `PReadyObj`, `pReadyHandoff`, from the object's
unit-object facts and the reuse paths `PReadyReach`).

The columns `112 …` of `P` are published through the second object (`pReady2Bar`, count 8): the
warp's elected lane arrives after `bar.warp.sync`, which follows every lane's `wait::st`. That a
lane's store of tile `u` to those columns is followed by a `wait::st` that happens before every
MMA of the pair after the poll of phase `u` of the second object (`P2Gate`) needs the warp
rendezvous and that object's ring; it is a premise (derived in `PReady2Gate`, `p2Gate`, from its
warp part and its object part).

Exports:
* **OverwriteGate** (`overwrite_gate`): every event of a producer up to its arrival of phase `u`
  happens before every MMA of the pair issued after the poll of phase `u`: every QK MMA of a later
  score tile (`ScoreFacts.qk_polls`) and every PV MMA of tile `u` or later. That arrival is in the
  producer's trace, after each of its `tcgen05` events with at most `u` arrivals before it
  (`gate_after`): a trace that stops earlier has no such MMA.
* **PPublished** (`store_done`): a softmax store of tile `u` is done (`StoreDoneBefore`, through its
  `wait::st`) before every MMA of the pair after the polls of phase `u` of the object its columns
  are published through.

The order lemmas used by the score and accumulator protocols are here too: program order between
non-memory events (`baseCausality_src`), the order of events by their counts (`lt_of_count_lt`), the
synchronizing count after a non-arrival (`count_succ_not`), and the thread of a cell
(`soft_cell_thread`, `corr_cell_thread`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

section
variable {L : Launch} {X : Execution}

/-- Program order from a non-memory event is causality. -/
theorem baseCausality_src {e f : EvId} {ev : Event} (he : X.get e = some ev) (hacc : ev.acc = none)
    (hs : e.1 = f.1) (hlt : e.2 < f.2) (hf : f.2 < (X.tr f.1).length) : baseCausality L X e f :=
  .single (.inl (po_of_source_not_access hs hlt hf (by rw [he]; exact hacc)))

/-- Program order from a tcgen05 event is causality. -/
theorem baseCausality_tc {e f : EvId} {pc : Nat} {k : TcKind} (he : X.get e = some ⟨pc, .tc k⟩)
    (hs : e.1 = f.1) (hlt : e.2 < f.2) (hf : f.2 < (X.tr f.1).length) : baseCausality L X e f :=
  baseCausality_src he rfl hs hlt hf

/-- An MMA's event. -/
theorem IsMma.get {i : EvId} (h : IsMma X i) :
    ∃ pc d s acc mask, X.get i = some ⟨pc, .tc (.mma d s acc mask)⟩ := by
  obtain ⟨d, s, acc, mask, pc, hp⟩ := h
  exact ⟨pc, d, s, acc, mask, hp⟩

theorem IsMma.lt {i : EvId} (h : IsMma X i) : i.2 < (X.tr i.1).length := by
  obtain ⟨_, _, _, _, _, hp⟩ := h.get
  exact len_of_get hp

/-- Program order from an MMA is causality. -/
theorem IsMma.baseCausality {i f : EvId} (h : IsMma X i) (hs : i.1 = f.1) (hlt : i.2 < f.2)
    (hf : f.2 < (X.tr f.1).length) : baseCausality L X i f := by
  obtain ⟨_, _, _, _, _, hp⟩ := h.get
  exact baseCausality_tc hp hs hlt hf

end

namespace Score

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The MMA warp of leader CTA `c`. -/
@[expose]
def mmaIn (L : Launch) (c g : Nat) : Prop := g < L.threads ∧ ctaOf L g = c ∧ warpOf L g = 12

/-- A producer of stage `st`'s P-ready object of the pair led by `c`: a softmax thread of the stage
or a correction thread, of either CTA of the pair. -/
@[expose] def pProd (L : Launch) (c st g : Nat) : Prop :=
  g < L.threads ∧ leadCta (ctaOf L g) = c ∧
    ((warpOf L g < 8 ∧ warpOf L g / 4 = st) ∨ (8 ≤ warpOf L g ∧ warpOf L g < 12))

/-- **PPhase**, the P-ready handoff of every stage of every pair. -/
@[expose] def PReadyHandoff (L : Launch) (X : Execution) : Prop :=
  ∀ c st, leadCta c = c → st < 2 →
    MbarRing.UnitHandoff L X (pReadyBar L c st) (pProd L c st) (mmaIn L c) 0

/-- **The second P-ready gate**: a softmax lane's store of tile `u` to columns `112 …` is followed
by a `wait::st` of the tile that happens before every MMA of its pair after the poll of phase `u`
of the second object. -/
@[expose] def P2Gate (L : Launch) (X : Execution) : Prop :=
  ∀ {h i a : Nat} {vals : List Value} {f : EvId}, h < L.threads → warpOf L h < 8 →
    X.TSt (h, i) a vals .s32x32b →
    (∀ j < vals.length, InPHigh (warpOf L h / 4) (tcDataCell32 L h a j)) → IsMma X f →
    ctaOf L f.1 = leadCta (ctaOf L h) →
    sPolls L X h (warpOf L h / 4) i ≤ p2Polls L X f.1 (warpOf L h / 4) f.2 →
      ∃ w pc, i < w ∧ X.get (h, w) = some ⟨pc, .tc .waitSt⟩ ∧ baseCausality L X (h, w) f

/-! ## Order lemmas -/

theorem TLd.lt {e : EvId} {a : Nat} {vals : List Value} {sh : TcShape}
    (h : X.TLd e a vals sh) :
    e.2 < (X.tr e.1).length := by
  obtain ⟨pc, hp⟩ := h
  exact len_of_get hp

theorem TSt.lt {e : EvId} {a : Nat} {vals : List Value} {sh : TcShape}
    (h : X.TSt e a vals sh) :
    e.2 < (X.tr e.1).length := by
  obtain ⟨pc, hp⟩ := h
  exact len_of_get hp

/-- A smaller prefix count comes first. -/
theorem lt_of_count_lt {p : Event → Bool} {g i j : Nat}
    (h : ((X.tr g).take i).countP p < ((X.tr g).take j).countP p) : i < j := by
  by_contra hle
  have := countP_take_mono p (X.tr g) (Nat.le_of_not_lt hle)
  omega

/-- The count of events of a kind does not change over an event of another kind. -/
theorem count_succ_not {p : Event → Bool} {g i : Nat} {ev : Event} (he : X.get (g, i) = some ev)
    (hp : p ev = false) : ((X.tr g).take (i + 1)).countP p = ((X.tr g).take i).countP p := by
  have he' : (X.tr g)[i]? = some ev := he
  rw [List.take_add_one, he', Option.toList_some, List.countP_append]
  simp [hp]

/-- A tcgen05 event is no arrival. -/
theorem pArr_succ_tc {g st i pc : Nat} {k : TcKind} (he : X.get (g, i) = some ⟨pc, .tc k⟩) :
    pArr L X g st (i + 1) = pArr L X g st i :=
  count_succ_not he (by simp [arrivesOn, sourceArrive])

/-- **An MMA's completion observed before `e` is observed before what follows `e`.** -/
theorem DoneBefore.of_po {x e e' : EvId} (h : DoneBefore L X x e) (hp : po X e e') :
    DoneBefore L X x e' := by
  rcases h with ⟨w, ws, ho, hs, hw⟩ | ⟨w, hc, f, hwf, hf, hfe⟩
  · exact .inl ⟨w, ws, ho, hs, hw.trans (.single (.inl hp))⟩
  · exact .inr ⟨w, hc, f, hwf, hf, po_trans hfe hp⟩

/-- Two MMAs of one thread with the same accumulator, in program order, are pipelined. -/
theorem mma_writeBefore (ht : ScoreFacts L X) {x y : EvId} {d d' : Nat} {s s' : OperandSpec}
    {acc acc' : Bool} {mask mask' : List Nat} (hx : X.MmaIssue x d s acc mask)
    (hy : X.MmaIssue y d' s' acc' mask') (hthr : x.1 = y.1) (hlt : x.2 < y.2)
    (hacc : SameAccumulator d s d' s') : Before L X x y := by
  obtain ⟨hg, -⟩ := ht.mma_cells hx
  have hyl : y.2 < (X.tr y.1).length := IsMma.lt ⟨_, _, _, _, hy⟩
  refine .inr ⟨⟨⟨hg, hthr ▸ hg, by rw [hthr]⟩, by rw [hthr]⟩,
    .inl (IsMma.baseCausality ⟨_, _, _, _, hx⟩ hthr hlt
        hyl), d, s, acc, mask, d', s', acc', mask', hx, hy,
    hacc⟩

/-- An MMA writing a cell of stage `st`'s scores writes only cells of them, in its pair. -/
theorem mma_s (ht : ScoreFacts L X) {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool}
    {mask : List Nat} {cell : Cell} {st : Nat} (hi : X.MmaIssue i d s acc mask)
    (hc : X.MmaCell i cell) (hs : InS st cell) (hst : st < 2) :
    ∀ c, X.MmaCell i c → InS st c ∧ leadCta c.cta = ctaOf L i.1 := by
  obtain ⟨-, -, -, st', -, h | h⟩ := ht.mma_cells hi
  · have h1 := (h cell hc).1
    unfold InS at hs h1
    have : st' = st := by omega
    subst this
    exact h
  · have h1 := (h cell hc).1
    unfold InS at hs
    unfold InO at h1
    omega

/-- An MMA writing a cell of stage `st`'s accumulator writes only cells of it, in its pair. -/
theorem mma_o (ht : ScoreFacts L X) {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool}
    {mask : List Nat} {cell : Cell} {st : Nat} (hi : X.MmaIssue i d s acc mask)
    (hc : X.MmaCell i cell) (hs : InO st cell) :
    ∀ c, X.MmaCell i c → InO st c ∧ leadCta c.cta = ctaOf L i.1 := by
  obtain ⟨-, -, -, st', hst', h | h⟩ := ht.mma_cells hi
  · have h1 := (h cell hc).1
    unfold InO at hs
    unfold InS at h1
    omega
  · have h1 := (h cell hc).1
    unfold InO at hs h1
    have : st' = st := by omega
    subst this
    exact h

/-- The MMA warp of the issuer's CTA. -/
theorem mma_in (ht : ScoreFacts L X) {i : EvId} (hi : IsMma X i) :
    mmaIn L (ctaOf L i.1) i.1 ∧ leadCta (ctaOf L i.1) = ctaOf L i.1 := by
  obtain ⟨d, s, acc, mask, hm⟩ := hi
  obtain ⟨hg, hw, hl, -⟩ := ht.mma_cells hm
  exact ⟨⟨hg, rfl, hw⟩, hl⟩

/-- Two softmax threads of one stage loading or storing one cell are one thread. -/
theorem soft_cell_thread (hpre : Pre P L mem0) {h h' a a' j j' : Nat}
    (hst : warpOf L h / 4 = warpOf L h' / 4)
    (hc : tcDataCell32 L h a j = tcDataCell32 L h' a' j') : h = h' := by
  simp only [tcDataCell32, laneBase, laneOf, Cell.mk.injEq] at hc
  obtain ⟨h1, h2, -⟩ := hc
  unfold warpOf at *
  rw [hpre.block] at *
  omega

/-- Two correction threads loading or storing one cell are one thread. -/
theorem corr_cell_thread (hpre : Pre P L mem0) {h h' a a' j j' : Nat} (hw : 8 ≤ warpOf L h)
    (hw1 : warpOf L h < 12) (hw' : 8 ≤ warpOf L h') (hw1' : warpOf L h' < 12)
    (hc : tcDataCell32 L h a j = tcDataCell32 L h' a' j') : h = h' := by
  simp only [tcDataCell32, laneBase, laneOf, Cell.mk.injEq] at hc
  obtain ⟨h1, h2, -⟩ := hc
  unfold warpOf at *
  rw [hpre.block] at *
  omega

/-- A leader CTA is its own leader. -/
theorem leadCta_idem (c : Nat) : leadCta (leadCta c) = leadCta c := by
  unfold leadCta
  omega

/-- The CTA of a load's or store's cell. -/
theorem cell_cta (L : Launch) (h a j : Nat) : (tcDataCell32 L h a j).cta = ctaOf L h := rfl

/-! ## OverwriteGate -/

/-- **OverwriteGate.** An event of a producer of stage `st`'s P-ready object with at most `u`
arrivals before it happens before every MMA of its pair after the MMA thread's poll of phase
`u`. -/
theorem overwrite_gate (ht : ScoreFacts L X) (hP : PReadyHandoff L X) {g e u st : Nat}
    {f : EvId} (hst : st < 2) (hg : pProd L (leadCta (ctaOf L g)) st g)
    (he : pArr L X g st e ≤ u) (hf : IsMma X f) (hc : ctaOf L f.1 = leadCta (ctaOf L g))
    (hu : u + 1 ≤ pPolls L X f.1 st f.2) : baseCausality L X (g, e) f := by
  obtain ⟨hin, hl⟩ := mma_in ht hf
  have hlc : leadCta (leadCta (ctaOf L g)) = leadCta (ctaOf L g) := by rw [← hc, hl]
  rw [hc] at hin
  simp only [pPolls, hc] at hu
  exact (hP _ st hlc hst).baseCausality_of_counts (h := f.1) (f := f.2) hin hg he
      (by simpa using hu) hf.lt

/-- A thread with an event after `i` has an event at `i + 1`. -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.NonTcAfter.succ_lt {h i e : Nat}
    (hn : NonTcAfter X h i e) : i + 1 < (X.tr h).length := by
  obtain ⟨hie, ev, he, -⟩ := hn
  have := (List.getElem?_eq_some_iff.mp (show (X.tr h)[e]? = some ev from he)).1
  omega

/-- **The observed arrival is after the producer's `tcgen05` events**: an MMA of the pair after
the MMA thread's poll of phase `u` of stage `st`'s P-ready object comes after a producer's arrival
on the object with `u` earlier ones, which is a later event of the producer than each of its
`tcgen05` events with at most `u` arrivals before it. -/
theorem gate_after (ht : ScoreFacts L X) (hP : PReadyHandoff L X) {g k u st pck : Nat}
    {tk : TcKind} {f : EvId} (hst : st < 2) (hg : pProd L (leadCta (ctaOf L g)) st g)
    (hk : X.get (g, k) = some ⟨pck, .tc tk⟩) (hku : pArr L X g st k ≤ u) (hf : IsMma X f)
    (hc : ctaOf L f.1 = leadCta (ctaOf L g)) (hu : u + 1 ≤ pPolls L X f.1 st f.2) :
    ∃ e, NonTcAfter X g k e ∧ pArr L X g st e = u := by
  obtain ⟨hin, hl⟩ := mma_in ht hf
  have hlc : leadCta (leadCta (ctaOf L g)) = leadCta (ctaOf L g) := by rw [← hc, hl]
  rw [hc] at hin
  simp only [pPolls, hc] at hu
  obtain ⟨j, pc, p, acq, sc, -, hw, hq⟩ :=
    MbarRing.UnitHandoff.exists_poll (X := X) (h := f.1) (f := f.2) (c := u) hu
  obtain ⟨e, he, hs⟩ := hP _ st hlc hst f.1 j pc p acq sc u hin hw (by simpa using hq) g hg
  obtain ⟨ev, hev, ha⟩ := hs.arrives
  have hke := MbarRing.arrival_index_ge hev ha he hku
  refine ⟨e, ⟨?_, ev, hev, fun tk' htk => ?_, fun f hf => ?_⟩, he⟩
  · rcases Nat.lt_or_eq_of_le hke with h | rfl
    · exact h
    · rw [hk] at hev
      cases hev
      simp [arrivesOn, sourceArrive] at ha
  · obtain ⟨pce, kind⟩ := ev
    simp only at htk
    subst htk
    simp [arrivesOn, sourceArrive] at ha
  · obtain ⟨pce, kind⟩ := ev
    simp only at hf
    subst hf
    simp [arrivesOn, sourceArrive] at ha

/-! ## PPublished -/

/-- A softmax thread of stage `warpOf / 4` is a producer of the stage's P-ready object. -/
theorem soft_prod {h : Nat} (hh : h < L.threads) (hw : warpOf L h < 8) :
    pProd L (leadCta (ctaOf L h)) (warpOf L h / 4) h :=
  ⟨hh, rfl, .inl ⟨hw, rfl⟩⟩

/-- **PPublished.** A softmax store of tile `u` is done before every MMA of its pair after the
MMA thread's poll of phase `u` of the P-ready object (columns below `112`) or of the second object
(columns `112 …`). -/
theorem store_done (ht : ScoreFacts L X) (hP : PReadyHandoff L X) (h2 : P2Gate L X)
    {h i a : Nat} {vals : List Value} {f : EvId} (hh : h < L.threads) (hw : warpOf L h < 8)
    (hs : X.TSt (h, i) a vals .s32x32b) (hf : IsMma X f) (hc : ctaOf L f.1 = leadCta (ctaOf L h))
    (hlow : sPolls L X h (warpOf L h / 4) i ≤ pPolls L X f.1 (warpOf L h / 4) f.2)
    (hhigh : (∀ j < vals.length, InPHigh (warpOf L h / 4) (tcDataCell32 L h a j)) →
      sPolls L X h (warpOf L h / 4) i ≤ p2Polls L X f.1 (warpOf L h / 4) f.2) :
    StoreDoneBefore L X (h, i) f := by
  obtain ⟨-, -, h1, -, hpub, hwait⟩ := ht.soft_st hh hw hs
  rcases hpub with hhi | harr
  · obtain ⟨w, pc, hiw, hwget, hhb⟩ := h2 hh hw hs hhi hf hc (hhigh hhi)
    exact ⟨⟨a, vals, _, hs⟩, .inl ⟨(h, w), ⟨pc, hwget⟩, rfl, hiw, .inl hhb⟩⟩
  · have hst : warpOf L h / 4 < 2 := by omega
    obtain ⟨pcs, hsget⟩ := id hs
    obtain ⟨e, hne, he⟩ := gate_after ht hP hst (soft_prod hh hw) hsget
      (u := sPolls L X h (warpOf L h / 4) i - 1) (by omega) hf hc (by omega)
    obtain ⟨w, pc, hiw, hwe, hwget, -⟩ := hwait e hne
    have hwu : pArr L X h (warpOf L h / 4) w ≤ sPolls L X h (warpOf L h / 4) i - 1 := by
      rw [← he]
      exact countP_take_mono _ _ hwe.le
    exact ⟨⟨a, vals, _, hs⟩, .inl ⟨(h, w), ⟨pc, hwget⟩, rfl, hiw, .inl
      (overwrite_gate ht hP hst (soft_prod hh hw) hwu hf hc (by omega))⟩⟩

end Score

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The output accumulator

Stage `st`'s output accumulator `O` (Tensor Memory columns `256 + 128 st …`, `InO`) of a pair is
written by the PV MMAs of each tile `u` (`pPolls = u + 1`: after the MMA thread's poll of phase `u`
of the P-ready object) and by the correction threads' rescale stores, and loaded by the correction
threads. The correction's load or store of credit `q` (`pArr = q`) lies between the PV MMAs of tiles
`q - 1` and `q`: its arrival of credit `q` is in phase `q` of the P-ready object (`PReadyHandoff`),
which the PV MMAs of tile `q` wait for.

**OReady** (`OReady`): every PV MMA of a tile before `q` is done before a correction load of credit
`q` of its stage. For a rescale this is the softmax's poll of score tile `q` (whose commit tracks
the PV MMAs of tile `q - 1`, `Score.sfull_observes`) followed by the statistics barrier to the
correction's `bar.sync`; for the final pass it is the correction's poll of the O-full object
(+192 + 8 st). Both chains go through the statistics and O-full protocols; it is a premise here
(derived in `OAccReady`, `oready`, from SFull, the O-full handoff and the loads' routes).

Exports:
* **OSource** (`o_loadStable`, `o_readSource`): a correction load of credit `q` reads, at each
  cell, the last PV MMA of tile `q - 1` writing it (`src`): an earlier PV MMA is pipelined before
  `src`, a later one waits for the load's implicit `wait::ld` through the correction's arrival of
  credit `q`; an earlier store of the thread is done before `src` (`wait::st`, arrival, poll), a
  later one follows the load (ld→st pipeline).
* **The rescale** (`o_accSource_store`): a correction store of credit `q` is the accumulator source
  of the first PV MMA of tile `q` at its cell (Core `accumulateStored`); `o_rescale_result` is the
  value chain load → `F` → store → accumulate (`TcMma.Result.of_rescale`), with `F` the thread's
  multiplication by `α`, supplied by the Result layer.
* **ORescaleSkip** (`o_accSource_skip`, `o_skip_result`): when no store of credit `q` writes the
  cell (the warp's ballot was zero), the last PV MMA of tile `q - 1` is the accumulator source of
  the first PV MMA of tile `q`, and the value is carried unchanged into the accumulation.

These are the hooks of the max-agnostic value invariant `O = Σ_t 2^(x_t − m_ref) V_t` of the Result
layer: each PV MMA accumulates onto either the previous tile's result or its rescaled copy. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace OAcc
open Score

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {A : List Assumption}

/-- **OReady**: every PV MMA of stage `st` of a tile before `q` is done before a correction load of
credit `q` of the stage. -/
@[expose] def OReady (L : Launch) (X : Execution) : Prop :=
  ∀ {h i a st : Nat} {vals : List Value} {x : EvId}, h < L.threads → 8 ≤ warpOf L h →
    warpOf L h < 12 → X.TLd (h, i) a vals .s32x32b →
    (∀ j < vals.length, InO st (tcDataCell32 L h a j)) →
    IsMma X x → (∃ cell, X.MmaCell x cell ∧ InO st cell) → ctaOf L x.1 = leadCta (ctaOf L h) →
    pPolls L X x.1 st x.2 ≤ pArr L X h st i → DoneBefore L X x (h, i)

/-- A correction thread is a producer of every stage's P-ready object. -/
theorem corr_prod {h st : Nat} (hh : h < L.threads) (h8 : 8 ≤ warpOf L h)
    (h12 : warpOf L h < 12) : pProd L (leadCta (ctaOf L h)) st h :=
  ⟨hh, rfl, .inr ⟨h8, h12⟩⟩

/-- An MMA writing a cell of a correction thread's row of an accumulator is in its pair. -/
theorem mma_cta (ht : ScoreFacts L X) {x : EvId} {d : Nat} {s : OperandSpec} {acc : Bool}
    {mask : List Nat} {cell : Cell} {st : Nat} (hx : X.MmaIssue x d s acc mask)
    (hc : X.MmaCell x cell) (hO : InO st cell) : ctaOf L x.1 = leadCta cell.cta :=
  ((mma_o ht hx hc hO _ hc).2).symm

/-- A store of a cell of an accumulator is a correction thread's, of the cell's stage. -/
theorem store_corr (hpre : Pre P L mem0) (ht : ScoreFacts L X)
    {h a j st : Nat} (hh : h < L.threads) (h8 : 8 ≤ warpOf L h)
    (h12 : warpOf L h < 12) (hO : InO st (tcDataCell32 L h a j)) (hst : st < 2) {other : EvId}
    (hwo : StoreCell L X other (tcDataCell32 L h a j)) :
    other.1 = h ∧ ∃ a' vals' j', X.TSt other a' vals' .s32x32b ∧ j' < vals'.length ∧
      tcDataCell32 L h a j = tcDataCell32 L h a' j' := by
  obtain ⟨a', vals', j', hst', hj', hceq⟩ := ht.storeCell hwo
  obtain ⟨hgl, hgw⟩ := ht.tc_role (.inr hst')
  by_cases hc8 : 8 ≤ warpOf L other.1
  · have hthr := corr_cell_thread hpre h8 h12 hc8 hgw hceq
    subst hthr
    exact ⟨rfl, a', vals', j', hst', hj', hceq⟩
  · have := (ht.soft_st hgl (by omega) hst').1 j' hj'
    rw [← hceq] at this
    unfold InP at this
    unfold InO at hO
    omega

/-- The stage of a correction store's cell. -/
theorem st_stage (ho : OAccFacts L X) {h k a j st : Nat} {vals : List Value}
    (hh : h < L.threads) (h8 : 8 ≤ warpOf L h) (h12 : warpOf L h < 12)
    (hs : X.TSt (h, k) a vals .s32x32b) (hj : j < vals.length)
    (hO : InO st (tcDataCell32 L h a j)) :
    1 ≤ pArr L X h st k ∧
      (∃ i' a' vals', i' < k ∧ X.TLd (h, i') a' vals' .s32x32b ∧
        (∀ j < vals'.length, InO st (tcDataCell32 L h a' j)) ∧ pArr L X h st i' = pArr L X h st k) ∧
      ∀ e, NonTcAfter X h k e →
        ∃ w pc, k < w ∧ w < e ∧ X.get (h, w) = some ⟨pc, .tc .waitSt⟩ ∧
          pArr L X h st w = pArr L X h st k := by
  obtain ⟨st', -, hc, h1, hld, hw⟩ := ho.corr_st hh h8 h12 hs
  have := hc j hj
  have hs : st' = st := by
    unfold InO at this hO
    omega
  subst hs
  exact ⟨h1, hld, hw⟩

/-- A correction store of credit `q` is done before every MMA of its pair after the poll of
phase `q`. -/
theorem store_done (ht : ScoreFacts L X) (ho : OAccFacts L X) (hP : PReadyHandoff L X)
    {h k a j st : Nat} {vals : List Value} (hh : h < L.threads) (h8 : 8 ≤ warpOf L h)
    (h12 : warpOf L h < 12) (hst : st < 2) (hs : X.TSt (h, k) a vals .s32x32b)
    (hj : j < vals.length)
    (hO : InO st (tcDataCell32 L h a j)) {f : EvId} (hf : IsMma X f)
    (hc : ctaOf L f.1 = leadCta (ctaOf L h)) (hu : pArr L X h st k + 1 ≤ pPolls L X f.1 st f.2) :
    StoreDoneBefore L X (h, k) f := by
  obtain ⟨-, -, hwait⟩ := st_stage ho hh h8 h12 hs hj hO
  obtain ⟨pcs, hsget⟩ := id hs
  obtain ⟨e, hne, -⟩ := gate_after ht hP hst (corr_prod hh h8 h12) hsget
    (u := pArr L X h st k) le_rfl hf hc hu
  obtain ⟨w, pc, hkw, -, hw, hwk⟩ := hwait e hne
  exact ⟨⟨a, vals, _, hs⟩, .inl ⟨(h, w), ⟨pc, hw⟩, rfl, hkw, .inl
    (overwrite_gate ht hP hst (corr_prod hh h8 h12) (u := pArr L X h st k) hwk.le hf hc hu)⟩⟩

/-- A correction store of credit `q` comes after an MMA that is done before the correction's loads
of credit `q`. -/
theorem done_store (ho : OAccFacts L X) (hR : OReady L X) {h k a j st : Nat}
    {vals : List Value} (hh : h < L.threads) (h8 : 8 ≤ warpOf L h) (h12 : warpOf L h < 12)
    (hs : X.TSt (h, k) a vals .s32x32b) (hj : j < vals.length) (hO : InO st (tcDataCell32 L h a j))
    {x : EvId} (hx : IsMma X x) (hxc : ∃ cell, X.MmaCell x cell ∧ InO st cell)
    (hc : ctaOf L x.1 = leadCta (ctaOf L h)) (hu : pPolls L X x.1 st x.2 ≤ pArr L X h st k) :
    DoneBefore L X x (h, k) := by
  obtain ⟨-, ⟨i', a', vals', hik, ⟨pc, hld⟩, hcells, heq⟩, -⟩ := st_stage ho hh h8 h12 hs hj hO
  refine DoneBefore.of_po (hR hh h8 h12 ⟨pc, hld⟩ hcells hx hxc hc (by omega))
    (po_of_source_not_access rfl hik (TSt.lt hs) (by rw [hld]; rfl))

/-- **OSource: stability.** A correction load of credit `q` reads, at each of its cells, the last
PV MMA of tile `q - 1` writing the cell (`hlast`), stably. -/
theorem o_loadStable (hpre : Pre P L mem0) (ht : ScoreFacts L X) (ho : OAccFacts L X)
    (hP : PReadyHandoff L X) {h i a j st : Nat} {vals : List Value} (hh : h < L.threads)
    (h8 : 8 ≤ warpOf L h) (h12 : warpOf L h < 12) (hld : X.TLd (h, i) a vals .s32x32b)
    (hj : j < vals.length) (hO : InO st (tcDataCell32 L h a j)) {src : EvId} (hsrc : IsMma X src)
    (hsc : X.MmaCell src (tcDataCell32 L h a j))
    (hcnt : pPolls L X src.1 st src.2 = pArr L X h st i)
    (hlast : ∀ x, IsMma X x → X.MmaCell x (tcDataCell32 L h a j) →
      pPolls L X x.1 st x.2 ≤ pPolls L X src.1 st src.2 → x = src ∨ x.2 < src.2) :
    ∀ other, TmemWrite L X other (tcDataCell32 L h a j) →
      other = src ∨ WriteBefore L X other src ∨ ReadBefore L X .ld (h, i) other := by
  obtain ⟨st', hst', hcells, hwait, -⟩ := ho.corr_ld hh h8 h12 hld
  have hst : st < 2 := by
    have := hcells j hj
    unfold InO at this hO
    omega
  obtain ⟨d', s', acc', mask', hsi⟩ := hsrc
  have hcs := mma_cta ht hsi hsc hO
  obtain ⟨pcl, hldget⟩ := hld
  intro other hwo
  rcases tmemWrite_of_no_copy ht.no_cp ht.no_shift hwo with hm | hstc
  · obtain ⟨d, s, acc, mask, -, -, hoi, -⟩ := id hm
    have hco := mma_cta ht hoi hm hO
    have hthr : other.1 = src.1 := ht.tc_one ⟨_, _, _, _, hoi⟩ (.inl ⟨_, _, _, _, hsi⟩)
      (by rw [hco, hcs])
    by_cases hle : pPolls L X other.1 st other.2 ≤ pPolls L X src.1 st src.2
    · rcases hlast other ⟨_, _, _, _, hoi⟩ hm hle with rfl | hlt
      · exact .inl rfl
      · exact .inr (.inl (.inl (mma_writeBefore ht hoi hsi hthr hlt
          (ht.mma_acc hoi hsi hm hsc rfl (.inr ⟨hO, hO⟩)))))
    · obtain ⟨e, hne, -⟩ := gate_after ht hP hst (corr_prod hh h8 h12) hldget
        (u := pArr L X h st i) le_rfl ⟨_, _, _, _, hoi⟩ hco (by omega)
      obtain ⟨pcw, hwait⟩ := hwait hne.succ_lt
      refine .inr (.inr (ReadBefore.of_waitLd hwait rfl (Nat.lt_succ_self i) (.inl ?_)))
      exact overwrite_gate ht hP hst (corr_prod hh h8 h12) (u := pArr L X h st i)
        (by rw [pArr_succ_tc hldget]) ⟨_, _, _, _, hoi⟩ hco (by omega)
  · obtain ⟨hthr, a', vals', j', hst', hj', hceq⟩ := store_corr hpre ht hh h8 h12 hO hst hstc
    obtain ⟨g, k⟩ := other
    simp only at hthr
    subst hthr
    obtain ⟨pcs, hsget⟩ := id hst'
    rcases Nat.lt_trichotomy k i with hlt | rfl | hlt
    · have hle := countP_take_mono (arrivesOn (pReadyBar L (leadCta (ctaOf L g)) st)) (X.tr g)
        hlt.le
      have hne : pArr L X g st k ≠ pArr L X g st i := fun he =>
        absurd (ho.corr_ld_st hh h8 h12 ⟨pcl, hldget⟩ hst' hj hj' hceq hO he.symm) (by omega)
      have hO' : InO st (tcDataCell32 L g a' j') := hceq ▸ hO
      refine .inr (.inl (.inr (.inl (store_done ht ho hP hh h8 h12 hst hst' hj' hO'
        ⟨_, _, _, _, hsi⟩ hcs ?_))))
      unfold pArr arrivals at hne hcnt ⊢
      omega
    · rw [hldget] at hsget
      cases hsget
    · exact .inr (.inr (.inr ⟨⟨⟨hh, hh, rfl⟩, rfl⟩,
        .inl (baseCausality_tc hldget rfl hlt (len_of_get hsget)), ⟨a, vals, _, pcl, hldget⟩,
        a', vals', _, pcs, hsget⟩))

/-- **OSource.** A correction load of credit `q` reads, at each of its cells, the last PV MMA of
tile `q - 1` writing the cell, given that the allocation keeps it live. -/
theorem o_readSource (hpre : Pre P L mem0) (ht : ScoreFacts L X) (ho : OAccFacts L X)
    (hP : PReadyHandoff L X) (hR : OReady L X) {h i a j st : Nat} {vals : List Value}
    (hh : h < L.threads) (h8 : 8 ≤ warpOf L h) (h12 : warpOf L h < 12)
    (hld : X.TLd (h, i) a vals .s32x32b) (hj : j < vals.length) (hO : InO st (tcDataCell32 L h a j))
    {src : EvId} (hsrc : IsMma X src) (hsc : X.MmaCell src (tcDataCell32 L h a j))
    (hcnt : pPolls L X src.1 st src.2 = pArr L X h st i)
    (hlast : ∀ x, IsMma X x → X.MmaCell x (tcDataCell32 L h a j) →
      pPolls L X x.1 st x.2 ≤ pPolls L X src.1 st src.2 → x = src ∨ x.2 < src.2)
    (hlive : SourceLive L X src (h, i) (tcDataCell32 L h a j)) :
    ReadSource L X .ld src (h, i) (tcDataCell32 L h a j) := by
  obtain ⟨st', -, hcells, -, -⟩ := ho.corr_ld hh h8 h12 hld
  have hst : st' = st := by
    have := hcells j hj
    unfold InO at this hO
    omega
  subst hst
  obtain ⟨d, s, acc, mask, hsi⟩ := hsrc
  have hcs : ctaOf L src.1 = leadCta (ctaOf L h) := mma_cta ht hsi hsc hO
  have hne : src ≠ (h, i) := by
    rintro rfl
    obtain ⟨pc, hp⟩ := hsi
    obtain ⟨pc', hp'⟩ := hld
    rw [hp] at hp'
    cases hp'
  exact ⟨hne, .inl hsc,
    WriteBefore.of_done (hR hh h8 h12 hld hcells ⟨_, _, _, _, hsi⟩ ⟨_, hsc, hO⟩ hcs hcnt.le),
    o_loadStable hpre ht ho hP hh h8 h12 hld hj hO ⟨_, _, _, _, hsi⟩ hsc hcnt hlast, hlive⟩

/-- **The rescale.** A correction store of credit `q` is the accumulator source of the first PV
MMA of tile `q` writing its cell (`hfirst`). -/
theorem o_accSource_store (hpre : Pre P L mem0) (ht : ScoreFacts L X) (ho : OAccFacts L X)
    (hP : PReadyHandoff L X) (hR : OReady L X) {h i a j st : Nat} {vals : List Value}
    (hh : h < L.threads) (h8 : 8 ≤ warpOf L h) (h12 : warpOf L h < 12)
    (hs : X.TSt (h, i) a vals .s32x32b) (hj : j < vals.length) (hO : InO st (tcDataCell32 L h a j))
    {c : EvId} (hc : IsMma X c) (hcc : X.MmaCell c (tcDataCell32 L h a j))
    (hcnt : pPolls L X c.1 st c.2 = pArr L X h st i + 1)
    (hfirst : ∀ x, IsMma X x → X.MmaCell x (tcDataCell32 L h a j) →
      pArr L X h st i + 1 ≤ pPolls L X x.1 st x.2 → x = c ∨ c.2 < x.2)
    (hlive : SourceLive L X (h, i) c (tcDataCell32 L h a j)) :
    ReadSource L X .acc (h, i) c (tcDataCell32 L h a j) := by
  have hst : st < 2 := by
    obtain ⟨st', hst', hcells, -⟩ := ho.corr_st hh h8 h12 hs
    have := hcells j hj
    unfold InO at this hO
    omega
  obtain ⟨dc, sc, accc, maskc, hci⟩ := hc
  have hcs := mma_cta ht hci hcc hO
  obtain ⟨pcs, hsget⟩ := id hs
  have hne : (h, i) ≠ c := by
    rintro rfl
    obtain ⟨pc', hp⟩ := hci
    rw [hsget] at hp
    cases hp
  refine readSource_acc.mpr ⟨hne, .inr (.inl (storeCell32 hs hj)),
    .inr (.inl (store_done ht ho hP hh h8 h12 hst hs hj hO ⟨_, _, _, _, hci⟩ hcs (by omega))),
    fun other hwo => ?_, hlive⟩
  rcases tmemWrite_of_no_copy ht.no_cp ht.no_shift hwo with hm | hstc
  · obtain ⟨d, s, acc, mask, -, -, hoi, -⟩ := id hm
    have hco := mma_cta ht hoi hm hO
    have hthr : c.1 = other.1 := ht.tc_one ⟨_, _, _, _, hci⟩ (.inl ⟨_, _, _, _, hoi⟩)
      (by rw [hco, hcs])
    by_cases hle : pPolls L X other.1 st other.2 ≤ pArr L X h st i
    · exact .inr (.inr (.inl (.inl (.inl (done_store ho hR hh h8 h12 hs hj hO
        ⟨_, _, _, _, hoi⟩ ⟨_, hm, hO⟩ hco hle)))))
    · rcases hfirst other ⟨_, _, _, _, hoi⟩ hm (by omega) with rfl | hlt
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inr (mma_writeBefore ht hci hoi hthr hlt
          (ht.mma_acc hci hoi hcc hm rfl (.inr ⟨hO, hO⟩)))))
  · obtain ⟨hthr, a', vals', j', hst', hj', hceq⟩ := store_corr hpre ht hh h8 h12 hO hst hstc
    obtain ⟨g, k⟩ := other
    simp only at hthr
    subst hthr
    have hO' : InO st (tcDataCell32 L g a' j') := hceq ▸ hO
    rcases Nat.lt_trichotomy (pArr L X g st k) (pArr L X g st i) with hlt | heq | hgt
    · have hki : k < i := lt_of_count_lt hlt
      obtain ⟨pck, hkget⟩ := id hst'
      exact .inr (.inr (.inl (WriteBefore.of_pipe hst' ⟨⟨hh, hh, rfl⟩, rfl⟩
        (.inl (baseCausality_tc hkget rfl hki (TSt.lt hs))) (.inr ⟨a, vals, _, hs⟩))))
    · exact .inl (by rw [ho.corr_st_one hh h8 h12 hst' hs hj' hj hceq.symm hO' heq])
    · exact .inr (.inr (.inr (.inl (done_store ho hR hh h8 h12 hst' hj' hO' ⟨_, _, _, _, hci⟩
        ⟨_, hcc, hO⟩ hcs (by omega)))))

/-- **ORescaleSkip.** When no store of credit `q` writes a cell of stage `st`'s accumulator, the
last PV MMA of tile `q - 1` writing it (`src`) is the accumulator source of the first PV MMA of
tile `q` writing it (`c`). -/
theorem o_accSource_skip (ht : ScoreFacts L X) (ho : OAccFacts L X)
    (hP : PReadyHandoff L X) (hR : OReady L X) {st : Nat} {cell : Cell} (hO : InO st cell)
    (hst : st < 2) {src c : EvId} (hsrc : IsMma X src) (hsc : X.MmaCell src cell)
    (hc : IsMma X c) (hcc : X.MmaCell c cell)
    (hcnt : pPolls L X c.1 st c.2 = pPolls L X src.1 st src.2 + 1)
    (hlast : ∀ x, IsMma X x → X.MmaCell x cell →
      pPolls L X x.1 st x.2 ≤ pPolls L X src.1 st src.2 → x = src ∨ x.2 < src.2)
    (hfirst : ∀ x, IsMma X x → X.MmaCell x cell →
      pPolls L X src.1 st src.2 + 1 ≤ pPolls L X x.1 st x.2 → x = c ∨ c.2 < x.2)
    (hskip : ∀ g k a j : Nat, ∀ vals : List Value, X.TSt (g, k) a vals .s32x32b → j < vals.length →
      tcDataCell32 L g a j = cell → pArr L X g st k ≠ pPolls L X src.1 st src.2)
    (hlive : SourceLive L X src c cell) : ReadSource L X .acc src c cell := by
  obtain ⟨ds, ss, accs, masks, hsi⟩ := hsrc
  obtain ⟨dc, sc, accc, maskc, hci⟩ := hc
  have hcs := mma_cta ht hsi hsc hO
  have hcc' := mma_cta ht hci hcc hO
  have hthr : src.1 = c.1 := ht.tc_one ⟨_, _, _, _, hsi⟩ (.inl ⟨_, _, _, _, hci⟩)
    (by rw [hcs, hcc'])
  have hsrc_c : src.2 < c.2 := by
    have : pPolls L X src.1 st src.2 < pPolls L X c.1 st c.2 := by omega
    rw [hthr] at this
    unfold pPolls okPolls at this
    exact lt_of_count_lt this
  have hacc := ht.mma_acc hsi hci hsc hcc rfl (.inr ⟨hO, hO⟩)
  refine readSource_acc.mpr ⟨fun he => by rw [he] at hsrc_c; omega, .inl hsc,
    .inl (mma_writeBefore ht hsi hci hthr hsrc_c hacc), fun other hwo => ?_, hlive⟩
  rcases tmemWrite_of_no_copy ht.no_cp ht.no_shift hwo with hm | hstc
  · obtain ⟨d, s, acc, mask, -, -, hoi, -⟩ := id hm
    have hco := mma_cta ht hoi hm hO
    by_cases hle : pPolls L X other.1 st other.2 ≤ pPolls L X src.1 st src.2
    · have hthr' : other.1 = src.1 := ht.tc_one ⟨_, _, _, _, hoi⟩ (.inl ⟨_, _, _, _, hsi⟩)
        (by rw [hco, hcs])
      rcases hlast other ⟨_, _, _, _, hoi⟩ hm hle with rfl | hlt
      · exact .inl rfl
      · exact .inr (.inr (.inl (.inl (mma_writeBefore ht hoi hsi hthr' hlt
          (ht.mma_acc hoi hsi hm hsc rfl (.inr ⟨hO, hO⟩))))))
    · have hthr' : c.1 = other.1 := ht.tc_one ⟨_, _, _, _, hci⟩ (.inl ⟨_, _, _, _, hoi⟩)
        (by rw [hco, hcc'])
      rcases hfirst other ⟨_, _, _, _, hoi⟩ hm (by omega) with rfl | hlt
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inr (mma_writeBefore ht hci hoi hthr' hlt
          (ht.mma_acc hci hoi hcc hm rfl (.inr ⟨hO, hO⟩)))))
  · obtain ⟨a', vals', j', hst', hj', hceq⟩ := ht.storeCell hstc
    obtain ⟨hgl, hgw⟩ := ht.tc_role (.inr hst')
    by_cases h8 : 8 ≤ warpOf L other.1
    · have hO' : InO st (tcDataCell32 L other.1 a' j') := hceq ▸ hO
      have hcta : cell.cta = ctaOf L other.1 := by rw [hceq]; rfl
      have hq := hskip other.1 other.2 a' j' vals' hst' hj' hceq.symm
      rcases Nat.lt_or_gt_of_ne hq with hlt | hgt
      · exact .inr (.inr (.inl (.inr (.inl (store_done ht ho hP hgl h8 hgw hst hst' hj' hO'
          ⟨_, _, _, _, hsi⟩ (by rw [hcs, hcta]) (by omega))))))
      · exact .inr (.inr (.inr (.inl (done_store ho hR hgl h8 hgw hst' hj' hO'
          ⟨_, _, _, _, hci⟩ ⟨_, hcc, hO⟩ (by rw [hcc', hcta]) (by omega)))))
    · have := (ht.soft_st hgl (by omega) hst').1 j' hj'
      rw [← hceq] at this
      unfold InP at this
      unfold InO at hO
      omega

/-! ## Value hooks -/

end OAcc

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The score handoff

Stage `st`'s scores `S` (Tensor Memory columns `128 st …`, `InS`) of a pair are written by the QK
MMAs of each score tile `u` and loaded by the stage's softmax threads; the MMA thread's commit to
the stage's S-full object (count 1, multicast to both CTAs) after the QK MMAs of tile `u` fills
it. The object has no empty side: the next tile's QK MMAs wait for the P-ready object instead
(`Score.overwrite_gate`).

**SFull** (`SFullHandoff`): a softmax thread's poll of the S-full object with `u` earlier successful
polls observes the notification of the commit with `u` earlier commits to the object. This is the
content of the object's phases (one commit per phase), the ring layer's (`MbarRing.Items`), and a
premise here (derived in `ScoreSFull`, `sFullHandoff`, from the object's attribution
`SFullUnits`). From it:

* **SFull.observes** (`sfull_observes`): that poll observes the completion of every MMA of the
  pair issued before the commit (a commit tracks all earlier MMAs of its thread, `TracksMma`), so
  every such MMA is done before every later event of the softmax thread (`s_doneBefore`).
* **SLoadSource**: a softmax load of tile `u` reads, at each cell, the last QK MMA of tile `u`
  writing the cell (`src`). That write is before the load (`s_writeBefore`) and stable for it
  (`s_loadStable`): an earlier QK MMA is pipelined before `src` (one thread, one accumulator); a
  later one is issued after the MMA thread's poll of phase `u` of the P-ready object, which follows
  the load's implicit `wait::ld` (assumption `fa4-fwd-tcld-dataflow`) and the thread's arrival of
  tile `u` (`ReadBefore.of_waitLd`, OverwriteGate); a store of the thread to the cell in an earlier
  tile is done before `src` (`Score.store_done`), one in tile `u` or later follows the load in
  program order (the ld→st pipeline). With the liveness of `src` (`SourceLive`, from the Tensor
  Memory allocation protocol), this is the load's read source (`s_readSource`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Score

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {A : List Assumption}

/-- **SFull**: a softmax poll of its stage's S-full object with `u` earlier successful polls
observes the notification of the MMA thread's commit to the object with `u` earlier commits. -/
@[expose] def SFullHandoff (L : Launch) (X : Execution) : Prop :=
  ∀ {h j pc p : Nat} {acq : Bool} {sc : MbarScope}, h < L.threads → warpOf L h < 8 →
    X.get (h, j) = some ⟨pc, .wait (sFullBar L (ctaOf L h) (warpOf L h / 4)) p true acq sc⟩ →
    ∃ x s rank ws, X.Commit x s ∧ leadCta (ctaOf L x.1) = leadCta (ctaOf L h) ∧
      s.mbar = sFullBar L (ctaOf L x.1) (warpOf L h / 4) ∧
      sCommits L X x.1 (warpOf L h / 4) x.2 = sPolls L X h (warpOf L h / 4) j ∧
      TcCommit.target s rank = some (sFullBar L (ctaOf L h) (warpOf L h / 4)) ∧
      rank ∈ X.tcNotified x ∧
      AsyncCopy.WaitObserves X (.async x (.tcNotify rank)) (h, j)
        (sFullBar L (ctaOf L h) (warpOf L h / 4)) true ws ∧ ScopesMeet L .cluster x.1 ws h

/-- **SFull.observes.** A softmax poll of the S-full object with `u` earlier successful polls
observes the completion of every MMA of its pair issued before `u + 1` commits to the object. -/
theorem sfull_observes (ht : ScoreFacts L X) (hS : SFullHandoff L X) {h j pc p : Nat}
    {acq : Bool} {sc : MbarScope} (hh : h < L.threads) (hw : warpOf L h < 8)
    (hget : X.get (h, j) = some ⟨pc, .wait (sFullBar L (ctaOf L h) (warpOf L h / 4)) p true acq sc⟩)
    {i : EvId} (hi : IsMma X i) (hc : leadCta (ctaOf L i.1) = leadCta (ctaOf L h))
    (hu : sCommits L X i.1 (warpOf L h / 4) i.2 ≤ sPolls L X h (warpOf L h / 4) j) :
    ∃ ws, AsyncCopy.AsyncObserved X i .mmaDone (h, j) true ws ∧
      ScopesMeet L .cluster i.1 ws h := by
  obtain ⟨x, s, rank, ws, hcom, hcx, hmbar, hcnt, htgt, hrank, hobs, hsc⟩ := hS hh hw hget
  have hthr : i.1 = x.1 := ht.tc_one hi (.inr ⟨s, hcom⟩) (hc.trans hcx.symm)
  obtain ⟨pcx, hx⟩ := hcom
  have hlt : i.2 < x.2 := by
    obtain ⟨_, _, _, _, _, hip⟩ := hi.get
    by_contra hle
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hle) with hlt | heq
    · have h1 := countP_take_succ (p := commitsTo (sFullBar L (ctaOf L x.1) (warpOf L h / 4)))
        hx (by simp [commitsTo, hmbar])
      have h2 := countP_take_mono (commitsTo (sFullBar L (ctaOf L x.1) (warpOf L h / 4)))
        (X.tr x.1) (show x.2 + 1 ≤ i.2 by omega)
      unfold sCommits at hcnt hu
      rw [hthr] at hu
      omega
    · have hxi : x = i := Prod.ext hthr.symm heq
      rw [hxi, hip] at hx
      cases hx
  refine ⟨ws, ⟨.async x (.tcNotify rank), sFullBar L (ctaOf L h) (warpOf L h / 4),
    ⟨x, s, rank, rfl, ⟨hthr, hlt, .inl hi, s, pcx, hx⟩, ⟨pcx, hx⟩, htgt, hrank⟩, hobs⟩, ?_⟩
  rw [hthr]
  exact hsc

/-- **An MMA before the commit of tile `u` is done before every softmax event after its poll of
tile `u`.** -/
theorem s_doneBefore (ht : ScoreFacts L X) (hS : SFullHandoff L X) {h f : Nat}
    (hh : h < L.threads) (hw : warpOf L h < 8) {i : EvId} (hi : IsMma X i)
    (hc : leadCta (ctaOf L i.1) = leadCta (ctaOf L h))
    (hu : sCommits L X i.1 (warpOf L h / 4) i.2 + 1 ≤ sPolls L X h (warpOf L h / 4) f)
    (hf : f < (X.tr h).length) : DoneBefore L X i (h, f) := by
  obtain ⟨j, pc, p, acq, sc, hjf, hget, hq⟩ :=
    MbarRing.UnitHandoff.exists_poll (m := sFullBar L (ctaOf L h) (warpOf L h / 4)) hu
  obtain ⟨ws, ho, hsc⟩ := sfull_observes ht hS hh hw hget hi hc (by unfold sPolls; omega)
  exact .inl ⟨(h, j), ws, ho, hsc, baseCausality_src hget rfl rfl hjf hf⟩

/-- **The last QK MMA of tile `u` writing a cell is written before a softmax load of tile `u`.** -/
theorem s_writeBefore (ht : ScoreFacts L X) (hS : SFullHandoff L X) {h i a : Nat}
    {vals : List Value} (hh : h < L.threads) (hw : warpOf L h < 8)
    (hld : X.TLd (h, i) a vals .s32x32b)
    {src : EvId} (hsrc : IsMma X src) (hc : leadCta (ctaOf L src.1) = leadCta (ctaOf L h))
    (hcnt : sCommits L X src.1 (warpOf L h / 4) src.2 + 1 = sPolls L X h (warpOf L h / 4) i) :
    WriteBefore L X src (h, i) :=
  WriteBefore.of_done (s_doneBefore ht hS hh hw hsrc hc (by omega) (TLd.lt hld))

/-- **SLoadSource: stability.** A softmax load of tile `u` reads, at each of its cells, the last
QK MMA of tile `u` writing the cell (`hlast`), stably. -/
theorem s_loadStable (hpre : Pre P L mem0) (ht : ScoreFacts L X) (ho : OAccFacts L X)
    (hP : PReadyHandoff L X) (h2 : P2Gate L X) {h i a j : Nat} {vals : List Value}
    (hh : h < L.threads) (hw : warpOf L h < 8) (hld : X.TLd (h, i) a vals .s32x32b)
    (hj : j < vals.length) {src : EvId} (hsrc : IsMma X src)
    (hsc : X.MmaCell src (tcDataCell32 L h a j))
    (hcnt : sCommits L X src.1 (warpOf L h / 4) src.2 + 1 = sPolls L X h (warpOf L h / 4) i)
    (hlast : ∀ x, IsMma X x → X.MmaCell x (tcDataCell32 L h a j) →
      sCommits L X x.1 (warpOf L h / 4) x.2 ≤ sCommits L X src.1 (warpOf L h / 4) src.2 →
      x = src ∨ x.2 < src.2) :
    ∀ other, TmemWrite L X other (tcDataCell32 L h a j) →
      other = src ∨ WriteBefore L X other src ∨ ReadBefore L X .ld (h, i) other := by
  obtain ⟨hcells, hwait, harr⟩ := ht.soft_ld hh hw hld
  have hS := hcells j hj
  have hst : warpOf L h / 4 < 2 := by omega
  obtain ⟨d', s', acc', mask', hsi⟩ := hsrc
  have hcs : ctaOf L src.1 = leadCta (ctaOf L h) := by
    rw [← (mma_s ht hsi hsc hS hst _ hsc).2]
    rfl
  obtain ⟨pcl, hldget⟩ := hld
  intro other hwo
  rcases tmemWrite_of_no_copy ht.no_cp ht.no_shift hwo with hm | hstc
  · obtain ⟨d, s, acc, mask, -, -, hoi, -⟩ := id hm
    have hco : ctaOf L other.1 = leadCta (ctaOf L h) := by
      rw [← (mma_s ht hoi hm hS hst _ hm).2]
      rfl
    have hthr : other.1 = src.1 := ht.tc_one ⟨_, _, _, _, hoi⟩ (.inl ⟨_, _, _, _, hsi⟩)
      (by rw [(mma_in ht ⟨_, _, _, _, hoi⟩).2, (mma_in ht ⟨_, _, _, _, hsi⟩).2, hco, hcs])
    by_cases hle : sCommits L X other.1 (warpOf L h / 4) other.2 ≤
        sCommits L X src.1 (warpOf L h / 4) src.2
    · rcases hlast other ⟨_, _, _, _, hoi⟩ hm hle with rfl | hlt
      · exact .inl rfl
      · exact .inr (.inl (.inl (mma_writeBefore ht hoi hsi hthr hlt
          (ht.mma_acc hoi hsi hm hsc rfl (.inl ⟨hS, hS⟩)))))
    · have hq := (ht.qk_polls ⟨_, _, _, _, hoi⟩ hm hS).1
      obtain ⟨e, hne, -⟩ := gate_after ht hP hst (soft_prod hh hw) hldget
        (u := sPolls L X h (warpOf L h / 4) i - 1) (by omega) ⟨_, _, _, _, hoi⟩ hco (by omega)
      obtain ⟨pcw, hwait⟩ := hwait hne.succ_lt
      refine .inr (.inr (ReadBefore.of_waitLd hwait rfl (Nat.lt_succ_self i) (.inl ?_)))
      exact overwrite_gate ht hP hst (soft_prod hh hw)
        (u := sPolls L X h (warpOf L h / 4) i - 1)
        (by rw [pArr_succ_tc hldget]; omega) ⟨_, _, _, _, hoi⟩ hco (by omega)
  · obtain ⟨a', vals', j', hst', hj', hceq⟩ := ht.storeCell hstc
    obtain ⟨hgl, hgw⟩ := ht.tc_role (.inr hst')
    by_cases hc8 : 8 ≤ warpOf L other.1
    · obtain ⟨st', hst'2, hO, -⟩ := ho.corr_st hgl hc8 hgw hst'
      have := hO j' hj'
      rw [← hceq] at this
      unfold InO at this
      unfold InS at hS
      omega
    have hw' : warpOf L other.1 < 8 := by omega
    have hP' := (ht.soft_st hgl hw' hst').1 j' hj'
    rw [← hceq] at hP'
    have hsteq : warpOf L h / 4 = warpOf L other.1 / 4 := by
      unfold InP at hP'
      unfold InS at hS
      omega
    have hthr : h = other.1 := soft_cell_thread hpre hsteq hceq
    obtain ⟨g, k⟩ := other
    simp only at hthr
    subst hthr
    obtain ⟨pcs, hsget⟩ := hst'
    rcases Nat.lt_trichotomy k i with hlt | rfl | hlt
    · have hle := countP_take_mono (okPoll (sFullBar L (ctaOf L h) (warpOf L h / 4))) (X.tr h)
        hlt.le
      have hne : sPolls L X h (warpOf L h / 4) k ≠ sPolls L X h (warpOf L h / 4) i := fun he =>
        absurd (ht.soft_ld_st hh hw ⟨pcl, hldget⟩ ⟨pcs, hsget⟩ he.symm) (by omega)
      have hq := ht.qk_polls ⟨_, _, _, _, hsi⟩ hsc hS
      have hcnt' := hcnt
      unfold sPolls okPolls at hne hcnt'
      refine .inr (.inl (.inr (.inl (store_done ht hP h2 hh hw ⟨pcs, hsget⟩
        ⟨_, _, _, _, hsi⟩ hcs ?_ fun _ => ?_))))
      · unfold sPolls okPolls
        omega
      · unfold sPolls okPolls
        omega
    · rw [hldget] at hsget
      cases hsget
    · exact .inr (.inr (.inr ⟨⟨⟨hh, hh, rfl⟩, rfl⟩,
        .inl (baseCausality_tc hldget rfl hlt (len_of_get hsget)), ⟨a, vals, _, pcl, hldget⟩,
        a', vals', _, pcs, hsget⟩))

/-- **SLoadSource.** A softmax load of tile `u` reads, at each of its cells, the last QK MMA of
tile `u` writing the cell, given that the allocation keeps it live. -/
theorem s_readSource (hpre : Pre P L mem0) (ht : ScoreFacts L X) (ho : OAccFacts L X)
    (hP : PReadyHandoff L X) (h2 : P2Gate L X) (hS : SFullHandoff L X) {h i a j : Nat}
    {vals : List Value} (hh : h < L.threads) (hw : warpOf L h < 8)
    (hld : X.TLd (h, i) a vals .s32x32b)
    (hj : j < vals.length) {src : EvId} (hsrc : IsMma X src)
    (hsc : X.MmaCell src (tcDataCell32 L h a j))
    (hcnt : sCommits L X src.1 (warpOf L h / 4) src.2 + 1 = sPolls L X h (warpOf L h / 4) i)
    (hlast : ∀ x, IsMma X x → X.MmaCell x (tcDataCell32 L h a j) →
      sCommits L X x.1 (warpOf L h / 4) x.2 ≤ sCommits L X src.1 (warpOf L h / 4) src.2 →
      x = src ∨ x.2 < src.2)
    (hlive : SourceLive L X src (h, i) (tcDataCell32 L h a j)) :
    ReadSource L X .ld src (h, i) (tcDataCell32 L h a j) := by
  have hS' := (ht.soft_ld hh hw hld).1 j hj
  have hst : warpOf L h / 4 < 2 := by omega
  obtain ⟨d, s, acc, mask, hsi⟩ := hsrc
  have hc : leadCta (ctaOf L src.1) = leadCta (ctaOf L h) := by
    rw [(mma_in ht ⟨_, _, _, _, hsi⟩).2, ← (mma_s ht hsi hsc hS' hst _ hsc).2]
    rfl
  have hne : src ≠ (h, i) := by
    rintro rfl
    obtain ⟨pc, hp⟩ := hsi
    obtain ⟨pc', hp'⟩ := hld
    rw [hp] at hp'
    cases hp'
  exact ⟨hne, .inl hsc, s_writeBefore ht hS hh hw hld ⟨_, _, _, _, hsi⟩ hc hcnt,
    s_loadStable hpre ht ho hP h2 hh hw hld hj ⟨_, _, _, _, hsi⟩ hsc hcnt hlast, hlive⟩

end Score

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The sources of the Tensor Memory loads

`loadSources` proves `Floats.LoadSources`: each register of a Tensor Memory load has a read source
that is an MMA. A softmax load of tile `u` reads the last QK MMA of tile `u` writing the cell
(`Score.s_readSource`; the stores of `P` into the columns of `S` are not floats and are not
sources, since the S-full object orders the QK MMAs of tile `u` before the load and the P-ready
object the load before the next tile's MMAs). A correction load of credit `q` reads the last PV
MMA of tile `q - 1` writing the cell (`OAcc.o_readSource`).

The theorems `Score.s_readSource` and `OAcc.o_readSource` take the source as an argument. Here it
is constructed (`last_mma`): among the MMAs of the cell's issuing thread whose commit or poll
count is at most the tile's, the one of the greatest index. It exists by the cover premises
(`SoftCover`, `CorrCover`: the MMAs of tile `u` write every cell of the tile's region), and its
count is the tile's. The values and the release order are premises of the value and lifetime
protocols (`hv`, `TmemLive`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Floats

variable {P : Params} {L : Launch} {X : Execution} {K : Kernel} {mem0 : Mem0}

/-- **SoftCover**: the QK MMAs of the score tile a softmax load reads write each cell it loads. -/
@[expose] def SoftCover (L : Launch) (X : Execution) : Prop :=
  ∀ {h i a j : Nat} {vals : List Value}, h < L.threads → warpOf L h < 8 →
    X.TLd (h, i) a vals .s32x32b → j < vals.length →
    ∃ x, IsMma X x ∧ X.MmaCell x (tcDataCell32 L h a j) ∧
      sCommits L X x.1 (warpOf L h / 4) x.2 + 1 = sPolls L X h (warpOf L h / 4) i

/-- **CorrCover**: the PV MMAs of the tile before a correction load's credit write each cell it
loads. -/
@[expose] def CorrCover (L : Launch) (X : Execution) : Prop :=
  ∀ {h i a j st : Nat} {vals : List Value}, h < L.threads → 8 ≤ warpOf L h →
    warpOf L h < 12 → X.TLd (h, i) a vals .s32x32b → j < vals.length →
    InO st (tcDataCell32 L h a j) →
    ∃ x, IsMma X x ∧ X.MmaCell x (tcDataCell32 L h a j) ∧
      pPolls L X x.1 st x.2 = pArr L X h st i

/-- **TmemLive**: an access completes before every release of an allocation that covers its cell
(through the paired allocation for a cell of the other CTA of the pair, EXT-PAIR-ALLOC-ORDER). -/
@[expose] def TmemLive (L : Launch) (X : Execution) : Prop :=
  ∀ {e : EvId} {cell : Cell}, Tmem.Pair.Access L X e cell →
    ∀ cta r, r ∈ X.tmemHistory cta → Tmem.Pair.Covers L X r cell.cta e cell.column →
      ∀ d, Tmem.Pair.ReleaseOf L X r d → TcMma.CompletedBefore L X e d

/-- The MMAs writing one cell are one thread's. -/
theorem mma_lead (ht : ScoreFacts L X) {x : EvId} {cell : Cell} (hx : IsMma X x)
    (hc : X.MmaCell x cell) : ctaOf L x.1 = leadCta cell.cta := by
  obtain ⟨d, s, acc, mask, hi⟩ := hx
  obtain ⟨-, -, -, st, -, h | h⟩ := ht.mma_cells hi
  · exact (h cell hc).2.symm
  · exact (h cell hc).2.symm

theorem mma_thread (ht : ScoreFacts L X) {x y : EvId} {cell : Cell} (hx : IsMma X x)
    (hy : IsMma X y) (hxc : X.MmaCell x cell) (hyc : X.MmaCell y cell) : x.1 = y.1 :=
  ht.tc_one hx (.inl hy) (by rw [mma_lead ht hx hxc, mma_lead ht hy hyc])

/-- **The last MMA.** Among the MMAs writing a cell with `F ≤ F x0`, one of the greatest index
has `F = F x0`, given a monotone `F`. -/
theorem last_mma (ht : ScoreFacts L X) {cell : Cell} (F : EvId → Nat)
    (hmono : ∀ g k k', k ≤ k' → F (g, k) ≤ F (g, k')) {x0 : EvId} (h0 : IsMma X x0)
    (hc0 : X.MmaCell x0 cell) :
    ∃ src, IsMma X src ∧ X.MmaCell src cell ∧ F src = F x0 ∧
      ∀ x, IsMma X x → X.MmaCell x cell → F x ≤ F src → x = src ∨ x.2 < src.2 := by
  classical
  let Q : Nat → Prop := fun k => IsMma X (x0.1, k) ∧ X.MmaCell (x0.1, k) cell ∧
    F (x0.1, k) ≤ F x0
  have hQ0 : Q x0.2 := ⟨h0, hc0, le_rfl⟩
  have hle : x0.2 ≤ (X.tr x0.1).length := h0.lt.le
  obtain ⟨k, hk, hge, hmax⟩ : ∃ k, Q k ∧ x0.2 ≤ k ∧
      ∀ m, m ≤ (X.tr x0.1).length → Q m → m ≤ k :=
    ⟨Nat.findGreatest Q _, Nat.findGreatest_spec hle hQ0, Nat.le_findGreatest hle hQ0,
      fun m hm hQm => Nat.le_findGreatest hm hQm⟩
  obtain ⟨hk1, hk2, hk3⟩ := hk
  refine ⟨(x0.1, k), hk1, hk2, le_antisymm hk3 (hmono x0.1 x0.2 k hge), ?_⟩
  rintro ⟨xa, xb⟩ hx hxc hFx
  have hxg : xa = x0.1 := mma_thread ht hx h0 hxc hc0
  subst hxg
  have hQx : Q xb := ⟨hx, hxc, hFx.trans hk3⟩
  have hlt : xb ≤ k := hmax xb hx.lt.le hQx
  rcases Nat.lt_or_eq_of_le hlt with h | h
  · exact .inr h
  · exact .inl (by rw [h])

/-- **A softmax load register's source is an MMA**, given the values of the MMAs writing the
loaded cell that completed before the load. -/
theorem soft_source (hpre : Pre P L mem0) (hX : Consistent L K asms mem0 X)
    (ht : ScoreFacts L X) (ho : OAccFacts L X) (hP : Score.PReadyHandoff L X)
    (h2 : Score.P2Gate L X) (hS : Score.SFullHandoff L X) (hc : SoftCover L X) {h i a j : Nat}
    (hv : ∀ {x d s acc mask}, X.MmaIssue x d s acc mask → X.MmaCell x (tcDataCell32 L h a j) →
      DoneBefore L X x (h, i) → CompletedValues L asms X x)
    (hl : TmemLive L X) {vals : List Value} (hh : h < L.threads)
    (hw : warpOf L h < 8) (hld : X.TLd (h, i) a vals .s32x32b) (hj : j < vals.length) :
    ∃ src value, ReadSource L X .ld src (h, i) (tcDataCell32 L h a j) ∧
      Wrote L asms X src (tcDataCell32 L h a j) value ∧ IsMma X src := by
  obtain ⟨x0, hx0, hxc0, hn⟩ := hc hh hw hld hj
  obtain ⟨src, hsrc, hsc, hF, hlast⟩ := last_mma ht
    (fun x => sCommits L X x.1 (warpOf L h / 4) x.2)
    (fun g k k' hk => countP_take_mono _ (X.tr g) hk) hx0 hxc0
  have hcnt : sCommits L X src.1 (warpOf L h / 4) src.2 + 1 = sPolls L X h (warpOf L h / 4) i := by
    omega
  have hS' := (ht.soft_ld hh hw hld).1 j hj
  have hst : warpOf L h / 4 < 2 := by omega
  obtain ⟨d, s, acc, mask, hsi⟩ := id hsrc
  have hlead : leadCta (ctaOf L src.1) = leadCta (ctaOf L h) := by
    rw [(Score.mma_in ht hsrc).2, ← (Score.mma_s ht hsi hsc hS' hst _ hsc).2]
    rfl
  have hdone := Score.s_doneBefore ht hS hh hw hsrc hlead hcnt.le (Score.TLd.lt hld)
  obtain ⟨value, hres⟩ := hv hsi hsc hdone (hdone.done hX.tcCommit) _ hsc
  have hla : Tmem.Pair.Access L X (h, i) (tcDataCell32 L h a j) :=
    .inr (.inl ⟨j, loadCell32 hld hj⟩)
  exact ⟨src, value, Score.s_readSource hpre ht ho hP h2 hS hh hw hld hj hsrc hsc hcnt hlast
    (fun cta r hr hcov rel hrel => .inl (hl hla cta r hr hcov rel hrel)), .inl hres, hsrc⟩

/-- **A correction load register's source is an MMA**, given the values of the MMAs writing the
loaded cell that completed before the load. -/
theorem corr_source (hpre : Pre P L mem0) (hX : Consistent L K asms mem0 X)
    (ht : ScoreFacts L X) (ho : OAccFacts L X) (hP : Score.PReadyHandoff L X)
    (hR : OAcc.OReady L X) (hc : CorrCover L X) {h i a j : Nat}
    (hv : ∀ {x d s acc mask}, X.MmaIssue x d s acc mask → X.MmaCell x (tcDataCell32 L h a j) →
      DoneBefore L X x (h, i) → CompletedValues L asms X x)
    (hl : TmemLive L X) {vals : List Value} (hh : h < L.threads)
    (h8 : 8 ≤ warpOf L h) (h12 : warpOf L h < 12) (hld : X.TLd (h, i) a vals .s32x32b)
    (hj : j < vals.length) :
    ∃ src value, ReadSource L X .ld src (h, i) (tcDataCell32 L h a j) ∧
      Wrote L asms X src (tcDataCell32 L h a j) value ∧ IsMma X src := by
  obtain ⟨st, -, hcells, -, -⟩ := ho.corr_ld hh h8 h12 hld
  have hO := hcells j hj
  obtain ⟨x0, hx0, hxc0, hn⟩ := hc hh h8 h12 hld hj hO
  obtain ⟨src, hsrc, hsc, hF, hlast⟩ := last_mma ht (fun x => pPolls L X x.1 st x.2)
    (fun g k k' hk => countP_take_mono _ (X.tr g) hk) hx0 hxc0
  have hcnt : pPolls L X src.1 st src.2 = pArr L X h st i := hF.trans hn
  obtain ⟨d, s, acc, mask, hsi⟩ := id hsrc
  have hcs : ctaOf L src.1 = leadCta (tcDataCell32 L h a j).cta := OAcc.mma_cta ht hsi hsc hO
  have hdone : DoneBefore L X src (h, i) :=
    hR hh h8 h12 hld hcells hsrc ⟨_, hsc, hO⟩ hcs hcnt.le
  obtain ⟨value, hres⟩ := hv hsi hsc hdone (hdone.done hX.tcCommit) _ hsc
  have hla : Tmem.Pair.Access L X (h, i) (tcDataCell32 L h a j) :=
    .inr (.inl ⟨j, loadCell32 hld hj⟩)
  exact ⟨src, value, OAcc.o_readSource hpre ht ho hP hR hh h8 h12 hld hj hO hsrc hsc hcnt hlast
    (fun cta r hr hcov rel hrel => .inl (hl hla cta r hr hcov rel hrel)), .inl hres, hsrc⟩

/-- **Every register of a Tensor Memory load has a read source that is an MMA.** -/
theorem loadSources (hpre : Pre P L mem0) (hX : Consistent L K asms mem0 X)
    (ht : ScoreFacts L X) (ho : OAccFacts L X) (hP : Score.PReadyHandoff L X)
    (h2 : Score.P2Gate L X) (hS : Score.SFullHandoff L X) (hR : OAcc.OReady L X)
    (hsc : SoftCover L X) (hcc : CorrCover L X)
    (hv : ∀ {i d s acc mask}, X.MmaIssue i d s acc mask → CompletedValues L asms X i)
    (hl : TmemLive L X) : LoadSources L X := by
  intro h i a j vals hh hld hj
  obtain ⟨-, h12⟩ := ht.tc_role (.inl hld)
  by_cases h8 : warpOf L h < 8
  · exact soft_source hpre hX ht ho hP h2 hS hsc (fun hx _ _ => hv hx) hl hh h8 hld hj
  · exact corr_source hpre hX ht ho hP hR hcc (fun hx _ _ => hv hx) hl hh (by omega) h12 hld hj

end Floats

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The accumulator is ready for the correction's loads

**OReady** (`OAcc.OReady`): every PV MMA of stage `st` of a tile before `q` is done before a
correction load of credit `q` of the stage. A load of credit `q` is a rescale's or a final
pass's, and each reaches the PV MMAs by its own route (`ORoute`):

* **rescale**: a softmax thread of the stage and CTA, at an event with more than `q` successful
  polls of the S-full object, happens before the load (its statistics `bar.arrive` and the
  correction's `bar.sync`, `Stats.stats_baseCausality`'s chain). The softmax poll of tile `q`
  observes the commit of tile `q` (`SFullHandoff`), which tracks every MMA issued before it, the PV
  MMAs of the tiles before `q` among them (`ScoreFacts.pv_polls`: a PV MMA of tile `u` comes before
  the commit of tile `u + 1`) (`rescale_done`).
* **final**: the correction's earlier poll of its stage's O-full object observes the commit to
  it that follows the PV MMAs of the item (`OFullHandoff`, the O-full analog of SFull: the poll
  with `u` earlier successful polls observes the notification of the commit with `u` earlier
  commits) (`final_done`).

`oready` assembles them. The routes' thread facts (the statistics barrier ordinals against the
tile and credit counts; the O-full commit after the item's PV MMAs) and the O-full attribution
are the premises `ORoute` and `OFullHandoff`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace OAcc
open Score

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- Commits of thread `g` to stage `st`'s O-full object of its CTA before its event `i`. -/
@[expose] def oCommits (L : Launch) (X : Execution) (g st i : Nat) : Nat :=
  ((X.tr g).take i).countP (commitsTo (oFullBar L (ctaOf L g) st))

/-- **The O-full handoff**: a correction poll of its stage's O-full object with `u` earlier
successful polls observes the notification of the MMA thread's commit to the object with `u`
earlier commits. -/
@[expose] def OFullHandoff (L : Launch) (X : Execution) : Prop :=
  ∀ {h j pc p st : Nat} {acq : Bool} {sc : MbarScope}, h < L.threads → 8 ≤ warpOf L h →
    warpOf L h < 12 → st < 2 →
    X.get (h, j) = some ⟨pc, .wait (oFullBar L (ctaOf L h) st) p true acq sc⟩ →
    ∃ x s rank ws, X.Commit x s ∧ leadCta (ctaOf L x.1) = leadCta (ctaOf L h) ∧
      s.mbar = oFullBar L (ctaOf L x.1) st ∧
      oCommits L X x.1 st x.2 = okPolls (oFullBar L (ctaOf L h) st) ((X.tr h).take j) ∧
      TcCommit.target s rank = some (oFullBar L (ctaOf L h) st) ∧
      rank ∈ X.tcNotified x ∧
      AsyncCopy.WaitObserves X (.async x (.tcNotify rank)) (h, j) (oFullBar L (ctaOf L h) st)
        true ws ∧ ScopesMeet L .cluster x.1 ws h

/-- **The routes of a correction load**: a load of credit `q ≥ 1` of stage `st` follows a softmax
event of the stage and CTA with more than `q` S-full polls (rescale), or an earlier successful
poll of the stage's O-full object whose commit follows every PV MMA of the stage of a tile
before `q` (final). -/
@[expose] def ORoute (L : Launch) (X : Execution) : Prop :=
  ∀ {h i a st : Nat} {vals : List Value}, h < L.threads → 8 ≤ warpOf L h → warpOf L h < 12 →
    X.TLd (h, i) a vals .s32x32b → (∀ j < vals.length, InO st (tcDataCell32 L h a j)) →
    (∃ g e, g < L.threads ∧ ctaOf L g = ctaOf L h ∧ warpOf L g < 8 ∧ warpOf L g / 4 = st ∧
      e < (X.tr g).length ∧ pArr L X h st i + 1 ≤ sPolls L X g st e ∧ baseCausality L X (g, e) (h,
          i) ) ∨
    (∃ j pc p acq sc, j < i ∧
      X.get (h, j) = some ⟨pc, .wait (oFullBar L (ctaOf L h) st) p true acq sc⟩ ∧
      ∀ x, IsMma X x → (∃ cell, X.MmaCell x cell ∧ InO st cell) →
        ctaOf L x.1 = leadCta (ctaOf L h) → pPolls L X x.1 st x.2 ≤ pArr L X h st i →
          oCommits L X x.1 st x.2 ≤ okPolls (oFullBar L (ctaOf L h) st) ((X.tr h).take j))

/-- The stage of an MMA writing a cell of a stage's accumulator. -/
theorem mma_pv (ht : ScoreFacts L X) {x : EvId} (hx : IsMma X x) {st : Nat}
    (hxc : ∃ cell, X.MmaCell x cell ∧ InO st cell) :
    sCommits L X x.1 st x.2 ≤ pPolls L X x.1 st x.2 := by
  obtain ⟨d, s, acc, mask, hm⟩ := hx
  obtain ⟨cell, hc, hO⟩ := hxc
  exact (ht.pv_polls hm hc hO).2.1

/-- **The rescale route.** A PV MMA of a tile before `q` is done before an event that a softmax
event with more than `q` S-full polls happens before. -/
theorem rescale_done (ht : ScoreFacts L X) (hS : SFullHandoff L X) {g e st q : Nat}
    {f : EvId} (hg : g < L.threads) (hw : warpOf L g < 8) (hst : warpOf L g / 4 = st)
    (he : e < (X.tr g).length) (hq : q + 1 ≤ sPolls L X g st e) (hf : baseCausality L X (g, e) f)
    {x : EvId} (hx : IsMma X x) (hxc : ∃ cell, X.MmaCell x cell ∧ InO st cell)
    (hc : leadCta (ctaOf L x.1) = leadCta (ctaOf L g)) (hu : pPolls L X x.1 st x.2 ≤ q) :
    DoneBefore L X x f := by
  subst hst
  have hsc := mma_pv ht hx hxc
  obtain ⟨j, pc, p, acq, sc, hje, hget, hcnt⟩ :=
    MbarRing.UnitHandoff.exists_poll (X := X) (h := g) (f := e)
      (m := sFullBar L (ctaOf L g) (warpOf L g / 4))
      (c := sCommits L X x.1 (warpOf L g / 4) x.2) (by unfold sPolls at hq; omega)
  obtain ⟨ws, ho, hs⟩ := sfull_observes ht hS hg hw hget hx hc (by unfold sPolls; omega)
  exact .inl ⟨(g, j), ws, ho, hs, (baseCausality_src (f := (g, e)) hget rfl rfl hje he).trans hf⟩

/-- **The final route.** A PV MMA before the commit observed by a correction poll of the O-full
object is done before every later event of the correction thread. -/
theorem final_done (ht : ScoreFacts L X) (hO : OFullHandoff L X) {h j f pc p st : Nat}
    {acq : Bool} {sc : MbarScope} (hh : h < L.threads) (h8 : 8 ≤ warpOf L h)
    (h12 : warpOf L h < 12) (hst : st < 2)
    (hget : X.get (h, j) = some ⟨pc, .wait (oFullBar L (ctaOf L h) st) p true acq sc⟩)
    (hjf : j < f) (hf : f < (X.tr h).length) {x : EvId} (hx : IsMma X x)
    (hc : leadCta (ctaOf L x.1) = leadCta (ctaOf L h))
    (hu : oCommits L X x.1 st x.2 ≤ okPolls (oFullBar L (ctaOf L h) st) ((X.tr h).take j)) :
    DoneBefore L X x (h, f) := by
  obtain ⟨y, s, rank, ws, hcom, hcy, hmbar, hcnt, htgt, hrank, hobs, hsc⟩ :=
    hO hh h8 h12 hst hget
  have hthr : x.1 = y.1 := ht.tc_one hx (.inr ⟨s, hcom⟩) (hc.trans hcy.symm)
  obtain ⟨pcy, hy⟩ := hcom
  have hlt : x.2 < y.2 := by
    obtain ⟨_, _, _, _, _, hxp⟩ := hx.get
    by_contra hle
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hle) with hlt | heq
    · have h1 := countP_take_succ (p := commitsTo (oFullBar L (ctaOf L y.1) st)) hy
        (by simp [commitsTo, hmbar])
      have h2 := countP_take_mono (commitsTo (oFullBar L (ctaOf L y.1) st)) (X.tr y.1)
        (show y.2 + 1 ≤ x.2 by omega)
      unfold oCommits at hcnt hu
      rw [hthr] at hu
      omega
    · have hxy : y = x := Prod.ext hthr.symm heq
      rw [hxy, hxp] at hy
      cases hy
  refine .inl ⟨(h, j), ws, ⟨.async y (.tcNotify rank), oFullBar L (ctaOf L h) st,
    ⟨y, s, rank, rfl, ⟨hthr, hlt, .inl hx, s, pcy, hy⟩, ⟨pcy, hy⟩, htgt, hrank⟩, hobs⟩, ?_,
    baseCausality_src hget rfl rfl hjf hf⟩
  rw [hthr]
  exact hsc

/-- **OReady** from the S-full and O-full handoffs and the routes of the correction loads. -/
theorem oready (ht : ScoreFacts L X) (hS : SFullHandoff L X) (hO : OFullHandoff L X)
    (hR : ORoute L X) : OReady L X := by
  intro h i a st vals x hh h8 h12 hld hcells hx hxc hc hu
  have hst : st < 2 := by
    obtain ⟨d, s, acc, mask, hm⟩ := hx
    obtain ⟨cell, hcl, hO'⟩ := hxc
    obtain ⟨-, -, -, st', hst', h1 | h1⟩ := ht.mma_cells hm
    · have := (h1 cell hcl).1
      unfold InS at this
      unfold InO at hO'
      omega
    · have := (h1 cell hcl).1
      unfold InO at this hO'
      omega
  have hcx : leadCta (ctaOf L x.1) = leadCta (ctaOf L h) := by
    rw [hc, leadCta_idem]
  rcases hR hh h8 h12 hld hcells with ⟨g, e, hg, hcg, hw, hgs, he, hq, hhb⟩ |
      ⟨j, pc, p, acq, sc, hji, hget, hall⟩
  · exact rescale_done ht hS hg hw hgs he hq hhb hx hxc (by rw [hcx, hcg]) hu
  · exact final_done ht hO hh h8 h12 hst hget hji (TLd.lt hld) hx hcx (hall x hx hxc hc hu)

end OAcc

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The P-ready objects are unit objects

Stage `st`'s P-ready object of the pair led by CTA `c` (`pReadyBar`, count 512) is a unit object
(`MbarRing.Unit.Obj`, offset 0): its arrivals are the release arrivals without transaction bytes
of its 512 producers (`pThread`: the stage's 128 softmax threads and the 128 correction threads of
each CTA of the pair, `PReadyFacts.p_arrive`), its polls the leader's MMA warp's, with the parity
of their earlier successful polls (`p_poll`); no copy, commit, bulk copy, cancellation request or
invalidation touches it. Its history starts with its only initialization (`PReadyInit`, a
premise, as `Stats.StatsInit` for the credit barriers).

**PPhase** (`pReadyHandoff`): the unit handoff (`PReadyHandoff`) holds when the MMA warp's polls
enable the producers' later arrivals (`PReadyReach`, `MbarRing.Unit.Reach`: a producer's arrival
of use `t` is enabled by each MMA lane's polls for the uses before `t`), by the counting argument
on the object's history (`MbarRing.Unit.Obj.handoff`, `MbarRing.Multi.Units`). The enabling paths
cross the S-full objects (a softmax arrival of tile `t` follows its poll observing the commit of
tile `t`, which follows the MMA thread's poll of phase `t - 1`) and the statistics and O-full
objects (a correction arrival of credit `t`); their joint induction is the premise
`PReadyReach`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
open AsyncCopy

noncomputable section

namespace Score

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {K : Kernel}
  {A : List Assumption}

/-- Producer `a` (of the 512) of stage `st`'s P-ready object of the pair led by `c`: softmax
thread `a % 128` of the stage (`a < 256`) or correction thread `a % 128` (`a ≥ 256`), of CTA
`c + a % 256 / 128`. -/
@[expose] def pThread (L : Launch) (c st : Nat) (a : Fin 512) : Nat :=
  if a.val < 256 then (c + a.val / 128) * L.block + 128 * st + a.val % 128
  else (c + (a.val - 256) / 128) * L.block + 256 + (a.val - 256) % 128

/-- **The initialization premise** of the P-ready objects: each history starts with its only
initialization, without fault, with count 512. -/
@[expose] def PReadyInit (L : Launch) (X : Execution) : Prop :=
  ∀ c st, leadCta c = c → st < 2 → PairTmaRing.InitFirst X (pReadyBar L c st) 512

/-- **The reuse premise** of the P-ready objects: each MMA lane's polls of the object for the uses
before `t` enable each producer's arrival of use `t`. -/
@[expose] def PReadyReach (L : Launch) (K : Kernel) (A : List Assumption) (X : Execution) : Prop :=
  ∀ c st, leadCta c = c → st < 2 → ∀ h, mmaIn L c h →
    MbarRing.Unit.Reach L K A X (pReadyBar L c st) 512 (pThread L c st) 0 h

theorem pThread_inj (hpre : Pre P L mem0) (c : Nat) {st : Nat} (hst : st < 2) :
    Function.Injective (pThread L c st) := by
  intro a b h
  have hb := hpre.block
  have ha := a.isLt
  have hb' := b.isLt
  unfold pThread at h
  rw [hb] at h
  apply Fin.ext
  split_ifs at h <;> omega

/-- A producer of the pair led by `c` is one of the 512. -/
theorem pThread_of (hpre : Pre P L mem0) {c st g : Nat} (hc : leadCta c = c)
    (h : pProd L c st g) : ∃ a, g = pThread L c st a := by
  obtain ⟨-, hl, hr⟩ := h
  have hb := hpre.block
  unfold leadCta at hl hc
  unfold ctaOf at hl
  unfold warpOf at hr
  rw [hb] at hl hr
  rcases hr with ⟨h8, hs⟩ | ⟨h8, h12⟩
  · refine ⟨⟨(g / 512 - c) * 128 + (g % 512 - 128 * st), by omega⟩, ?_⟩
    unfold pThread
    rw [hb]
    simp only
    split_ifs <;> omega
  · refine ⟨⟨256 + (g / 512 - c) * 128 + (g % 512 - 256), by omega⟩, ?_⟩
    unfold pThread
    rw [hb]
    simp only
    split_ifs <;> omega

/-- **Stage `st`'s P-ready object of the pair led by `c` is a unit object** of its 512
producers. -/
theorem pObj (hpre : Pre P L mem0) (hX : Consistent L K A mem0 X) (hp : PReadyFacts L X)
    (htm : TmemFacts L X) (hinit : PReadyInit L X) {c st : Nat} (hc : leadCta c = c)
    (hst : st < 2) : MbarRing.Unit.Obj X (pReadyBar L c st) 512 (pThread L c st) 0 where
  pos := by decide
  inj := pThread_inj hpre c hst
  src r hr := by
    cases record_source hX.tma.2.2.1 hr with
    | init _ _ ha => exact .init ha
    | inval _ he _ => exact (htm.no_inval he).elim
    | @arrive g j pc tx cnt rel sc hid he ha =>
      have hg := event_thread_lt hX he
      obtain ⟨hl, hrole, rfl, rfl, rfl, -⟩ := hp.p_arrive hg hst he
      exact .arrive hid (pThread_of hpre hc ⟨hg, hl, hrole⟩) he ha
    | wait hid he ha => exact .poll hid he ha
    | tensor _ he hm _ => exact (hp.p_tensor hst he hm).elim
    | increment _ he _ => exact (htm.no_arriveOn he).elim
    | arriveOn _ he _ _ _ => exact (htm.no_arriveOn he).elim
    | bulk _ he _ _ _ => exact (htm.no_bulk he).elim
    | commit _ he htg _ => exact (hp.p_commit hst he htg).elim
    | clc _ he _ _ _ => exact (htm.no_clc he).elim
  init := hinit c st hc hst
  noInval := objects_noInval hX.tma.2.2.1 (fun _ _ ⟨_, he⟩ => htm.no_inval he) _
  parity he := by simpa using (hp.p_poll (event_thread_lt hX he) hst he).2.2.1
  δ_le := Nat.zero_le _

/-- Two threads of one pair are of one cluster. -/
theorem sameCluster_of_pair (hpre : Pre P L mem0) {g h : Nat} (hg : g < L.threads)
    (hh : h < L.threads) (hc : leadCta (ctaOf L g) = leadCta (ctaOf L h)) : SameCluster L g h := by
  refine ⟨hg, hh, ?_⟩
  simp only [Launch.oneDim_clusterOfCta hpre.oneDimLaunch.1, hpre.cluster]
  unfold leadCta ctaOf at hc
  omega

/-- **PPhase**: the P-ready handoff of every stage of every pair, given the reuse premise. -/
theorem pReadyHandoff (hpre : Pre P L mem0) (hX : Consistent L K A mem0 X)
    (hp : PReadyFacts L X) (htm : TmemFacts L X) (hinit : PReadyInit L X)
    (hR : PReadyReach L K A X) : PReadyHandoff L X := by
  intro c st hc hst
  have hsc : ∀ {a : Fin 512} {h i j pc pc' p : Nat} {acq : Bool} {sc sc' : MbarScope},
      mmaIn L c h →
      X.get (pThread L c st a, i) = some ⟨pc, .arrive (pReadyBar L c st) 0 1 true sc⟩ →
      X.get (h, j) = some ⟨pc', .wait (pReadyBar L c st) p true acq sc'⟩ →
      ScopesMeet L sc (pThread L c st a) sc' h := by
    intro a h i j pc pc' p acq sc sc' hh ha hw
    have hga := event_thread_lt hX ha
    obtain ⟨hl, -, -, -, -, rfl⟩ := hp.p_arrive hga hst ha
    obtain ⟨-, -, -, hok⟩ := hp.p_poll hh.1 hst hw
    obtain ⟨-, rfl⟩ := hok rfl
    have hcl : leadCta (ctaOf L (pThread L c st a)) = leadCta (ctaOf L h) := by
      rw [hl, hh.2.1, hc]
    exact ⟨sameCluster_of_pair hpre hga hh.1 hcl, sameCluster_of_pair hpre hh.1 hga hcl.symm⟩
  have hU := (pObj hpre hX hp htm hinit hc hst).handoff hX (hR c st hc hst)
    (fun hh he => ((hp.p_poll hh.1 hst he).2.2.2 rfl).1) hsc
  exact fun h j pc p acq sc q hh hw hq g hg =>
    hU h j pc p acq sc q hh hw hq g (pThread_of hpre hc hg)

end Score

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # Who blocks the S-full and O-full objects

Stage `st`'s S-full object (`sFullBar`) and O-full object (`oFullBar`) of each CTA have count 1
and are completed by the MMA thread's commits alone (`SFullFacts`, `OFullFacts`: no thread
arrives and no copy completes on them; `TmemFacts`: no bulk copy, cancellation request or
invalidation). Their histories start with their only initialization (`SFullInit`, `OFullInit`,
premises, as the other table barriers' `InitFirst`).

* **SBlocked**, **OBlocked** (`sBlocked`, `oBlocked`): the arrival units of the object's history
  are its phase number (`MbarRing.Blocker.commitObj_blocked`), so its current phase awaits the
  notification of the next commit.
* **PBlocked** (`pBlocked`): a P-ready object is a unit object of its 512 producers (`pObj`), so
  some producer (`pThread`) has recorded no more arrivals on it than its phase number
  (`MbarRing.Unit.Obj.blocked`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof MBarrier PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Score

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {K : Kernel}
  {A : List Assumption}

/-- **The initialization premise** of the S-full objects (count 1). -/
@[expose] def SFullInit (L : Launch) (X : Execution) : Prop :=
  ∀ c st, st < 2 → PairTmaRing.InitFirst X (sFullBar L c st) 1

/-- **The initialization premise** of the O-full objects (count 1). -/
@[expose] def OFullInit (L : Launch) (X : Execution) : Prop :=
  ∀ c st, st < 2 → PairTmaRing.InitFirst X (oFullBar L c st) 1

end Score

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The S-full handoff from the object's attribution

Stage `st`'s S-full object of a CTA (count 1) is completed by the notifications of the MMA
thread's commits, multicast over the pair, and polled by the CTA's softmax threads of the stage.
**SFull** (`Score.SFullHandoff`): the softmax poll with `u` earlier successful polls observes the
notification of the commit with `u` earlier commits.

It follows (`sFullHandoff`) from the attribution of the object's phases as each softmax thread
polls it (`SFullUnits`, a `MbarRing.Multi.Units` with one kind: unit `t` is the notification on
the thread's S-full object of the commit with `t` earlier commits; its consumer's poll for use `j`
is its successful poll with `j` earlier ones): the poll for use `u` observes unit `u`
(`Units.observes`), an observation that is the object's (`Observed.waitObserves_tcNotify`), by an
acquire poll at cluster scope of a thread of the committing thread's pair (`SFullFacts.s_poll`).

`SFullUnits` holds the object's history facts (each poll observes a completed phase and every
notification in it, a phase holds a notification, later polls observe later phases: the count-1
commit object's `UnitItems`) and the reuse paths (the commit of tile `t` is enabled by every
softmax poll for a tile before `t`, through the P-ready object), which it shares with
`PReadyReach`; it is the premise. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Score

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {K : Kernel}
  {A : List Assumption}

/-- **The attribution premise of the S-full objects**: each softmax thread's polls of its stage's
S-full object, read as units of one kind whose unit `t` is the notification on that object of the
commit with `t` earlier commits to the stage's object of its CTA, by a thread of the pair. -/
@[expose] def SFullUnits (L : Launch) (K : Kernel) (A : List Assumption) (X : Execution) : Prop :=
  ∀ h, h < L.threads → warpOf L h < 8 → ∃ U : MbarRing.Multi.Units L K A X (Fin 1),
    (∀ j, U.w j = (h, MbarRing.Poll.nth X (sFullBar L (ctaOf L h) (warpOf L h / 4)) h j)) ∧
    (∀ k t, U.use k t = t) ∧
    ∀ x ∈ U.S, ∃ y s rank, U.it x.1 x.2 = .async y (.tcNotify rank) ∧ X.Commit y s ∧
      leadCta (ctaOf L y.1) = leadCta (ctaOf L h) ∧
      s.mbar = sFullBar L (ctaOf L y.1) (warpOf L h / 4) ∧
      sCommits L X y.1 (warpOf L h / 4) y.2 = x.2 ∧
      TcCommit.target s rank = some (sFullBar L (ctaOf L h) (warpOf L h / 4))

/-- **SFull** from the attribution of the S-full objects. -/
theorem sFullHandoff (hpre : Pre P L mem0) (hX : Consistent L K A mem0 X) (hs : SFullFacts L X)
    (hU : SFullUnits L K A X) : SFullHandoff L X := by
  intro h j pc p acq sc hh hw hget
  set m := sFullBar L (ctaOf L h) (warpOf L h / 4)
  have hst : warpOf L h / 4 < 2 := by omega
  obtain ⟨-, -, -, -, hok⟩ := hs.s_poll hh hst hget
  obtain ⟨rfl, rfl⟩ := hok rfl
  obtain ⟨U, hUw, hUu, hUit⟩ := hU h hh hw
  have hjn : MbarRing.Poll.nth X m h (sPolls L X h (warpOf L h / 4) j) = j :=
    MbarRing.Poll.nth_eq hget
  have hpw : X.RefPresent (.thread (U.w (sPolls L X h (warpOf L h / 4) j))) := by
    rw [hUw, hjn]
    exact ⟨_, hget⟩
  obtain ⟨t, hS, ht, hobs⟩ := U.observes (DepStepAcyclic.of_dependency hX.dependency) hpw 0
  rw [hUu] at ht
  subst ht
  obtain ⟨y, s, rank, hit, hcom, hcta, hmbar, hcnt, htgt⟩ := hUit _ hS
  rw [hit, hUw, hjn] at hobs
  obtain ⟨hrank, hwo⟩ := hobs.waitObserves_tcNotify hget
  obtain ⟨pcy, hy⟩ := hcom
  have hyl := event_thread_lt hX hy
  refine ⟨y, s, rank, .cluster, ⟨pcy, hy⟩, hcta, hmbar, hcnt, htgt, hrank, hwo, ?_⟩
  exact ⟨sameCluster_of_pair hpre hyl hh hcta, sameCluster_of_pair hpre hh hyl hcta.symm⟩

end Score

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The attribution of the S-full objects

Stage `st`'s S-full object of a CTA (count 1) is completed by the notifications of commits only
(`SFullFacts`: no thread arrives, no copy completes on it; `TmemFacts`: no bulk copy,
cancellation request or invalidation), and its history starts with its only initialization
(`SFullInit`). With the commit premise (`FullCommit`: a commit notifying it names the stage's
object of its own CTA, and the commits notifying one pair's objects of a stage are one thread's)
it is a commit object (`MbarRing.Notify.Obj`, offset 0) of that thread (`fullObj`, shared with
the O-full objects). The commit premise holds of a family whose commits are each the elected
lane's of warp 12 of the pair leader, naming the stage's object of its own CTA
(`fullCommit_of`): the elected lanes of one warp are one thread (`selected_elect_thread_unique`).
For the S-full objects that is `SFullFacts.s_commit` (`sFullCommit`).

**SFullUnits** (`sFullUnits`): each softmax thread's polls of its stage's S-full object read as
the object's units (`MbarRing.Notify.Obj.units`): the observation of a phase and every unit of
it, a phase holding a unit, later polls observing later phases come from the object's history;
the units are commit notifications of the pair's thread (`InitFacts.commit_cluster`) whose
counter is `sCommits`. The enabling paths of the object's reuse (the commit of tile `t` is
enabled by every softmax poll for a tile before `t`, through the P-ready object) are the
premise `SFullReach`, shared with `PReadyReach`'s joint induction. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Score

variable {L : Launch} {mem0 : Mem0} {X : Execution} {K : Kernel} {A : List Assumption}

/-- **The commit premise** of a family `bar c st` of objects completed by commits (the S-full
and O-full objects): a commit notifying stage `st`'s object of a CTA names the stage's object of
its own CTA, and the commits notifying stage `st`'s objects of one pair are one thread's. -/
@[expose] def FullCommit (L : Launch) (X : Execution) (bar : Nat → Nat → Loc) : Prop :=
  ∀ {y y' : EvId} {s s' : TcCommit.Spec} {r r' : Fin 16} {c c' st : Nat}, st < 2 →
    X.Commit y s → X.Commit y' s' → TcCommit.target s r = some (bar c st) →
    TcCommit.target s' r' = some (bar c' st) → leadCta c = leadCta c' →
      s.mbar = bar (ctaOf L y.1) st ∧ y'.1 = y.1

/-- **The commit premise from the committing lanes**: when every commit notifying stage `st`'s
object of a CTA `c` is a thread's of warp 12 of `c`'s pair leader, after a full-mask election
that returned its lane, and names the stage's object of its own CTA, the commits notifying one
pair's objects of a stage are one thread's. -/
theorem fullCommit_of (hX : Consistent L K A mem0 X) {bar : Nat → Nat → Loc}
    (hcom : ∀ {g k pc c st : Nat} {sp : TcCommit.Spec} {r : Fin 16}, g < L.threads → st < 2 →
      X.get (g, k) = some ⟨pc, .tc (.commit sp)⟩ → TcCommit.target sp r = some (bar c st) →
        warpOf L g = 12 ∧ leadCta c = ctaOf L g ∧ LeadAt L X g k ∧
          sp.mbar = bar (ctaOf L g) st) :
    FullCommit L X bar := by
  intro y y' s s' r r' c c' st hst ⟨pc, hy⟩ ⟨pc', hy'⟩ ht ht' hc
  have hg := event_thread_lt hX hy
  have hg' := event_thread_lt hX hy'
  obtain ⟨hw, hl, ⟨j, -, pj, ij, hj⟩, hm⟩ := hcom hg hst hy ht
  obtain ⟨hw', hl', ⟨j', -, pj', ij', hj'⟩, -⟩ := hcom hg' hst hy' ht'
  refine ⟨hm, (selected_elect_thread_unique hX.elect hj hj' ?_ rfl rfl).symm⟩
  refine ⟨⟨hg, hg', ?_⟩, ?_⟩
  · show ctaOf L y.1 = ctaOf L y'.1
    rw [← hl, ← hl', hc]
  · show warpOf L y.1 = warpOf L y'.1
    rw [hw, hw']

/-- **The commit premise of the S-full objects.** -/
theorem sFullCommit (hX : Consistent L K A mem0 X) (hs : SFullFacts L X) :
    FullCommit L X (sFullBar L) :=
  fullCommit_of hX hs.s_commit

/-- **The reuse premise** of the S-full objects: each softmax thread's polls of its stage's
S-full object for the uses before `t` enable the recorded notification of a commit with `t`
earlier commits to the object. -/
@[expose] def SFullReach (L : Launch) (K : Kernel) (X : Execution) : Prop :=
  ∀ h, h < L.threads → warpOf L h < 8 → ∀ (y : EvId) (rank : Fin 16),
    (∃ r ∈ X.objects (sFullBar L (ctaOf L h) (warpOf L h / 4)),
      r.id = .async y (.tcNotify rank) ∧ r.fault = none) →
    ∀ j < sCommits L X y.1 (warpOf L h / 4) y.2,
      Relation.TransGen (DepStep L K X)
        (.thread (h, MbarRing.Poll.nth X (sFullBar L (ctaOf L h) (warpOf L h / 4)) h j), true)
        (.async y (.tcNotify rank), false)

/-- **An object of the family completed by commits alone is a commit object** of the thread
that commits to it. -/
theorem fullObj (hX : Consistent L K A mem0 X) (htm : TmemFacts L X) {bar : Nat → Nat → Loc}
    (hcom : FullCommit L X bar) {c st : Nat} (hst : st < 2)
    (hinit : PairTmaRing.InitFirst X (bar c st) 1)
    (harr : ∀ {g i pc tx cnt : Nat} {rel : Bool} {sc : MbarScope},
      X.get (g, i) ≠ some ⟨pc, .arrive (bar c st) tx cnt rel sc⟩)
    (hten : ∀ {i : EvId} {pc a : Nat} {sp : TensorCopy.Spec},
      X.get i = some ⟨pc, .tensorIssue a sp⟩ → sp.mbar ≠ bar c st)
    (hpar : ∀ {h k pc p : Nat} {acq : Bool} {sc : MbarScope},
      X.get (h, k) = some ⟨pc, .wait (bar c st) p true acq sc⟩ →
        p % 2 = okPolls (bar c st) ((X.tr h).take k) % 2) :
    ∃ g, MbarRing.Notify.Obj X (bar c st) g (bar (ctaOf L g) st) 0 := by
  have hg : ∃ g, ∀ {i : EvId} {pc : Nat} {sp : TcCommit.Spec} {r : Fin 16},
      X.get i = some ⟨pc, .tc (.commit sp)⟩ → TcCommit.target sp r = some (bar c st) →
        i.1 = g ∧ sp.mbar = bar (ctaOf L g) st := by
    by_cases hex : ∃ (i : EvId) (pc : Nat) (sp : TcCommit.Spec) (r : Fin 16),
        X.get i = some ⟨pc, .tc (.commit sp)⟩ ∧ TcCommit.target sp r = some (bar c st)
    · obtain ⟨i, pc, sp, r, he, ht⟩ := hex
      refine ⟨i.1, fun {i'} {pc'} {sp'} {r'} he' ht' => ?_⟩
      have h1 := (hcom hst ⟨pc, he⟩ ⟨pc', he'⟩ ht ht' rfl).2
      have h2 := (hcom hst ⟨pc', he'⟩ ⟨pc', he'⟩ ht' ht' rfl).1
      rw [h1] at h2
      exact ⟨h1, h2⟩
    · exact ⟨0, fun he ht => (hex ⟨_, _, _, _, he, ht⟩).elim⟩
  obtain ⟨g, hg⟩ := hg
  exact ⟨g, MbarRing.Notify.Obj.of_commits hX hinit harr hten (fun he => (htm.no_bulk he).elim)
    (fun he => (htm.no_arriveOn he).elim) htm.no_clc htm.no_inval hg
    (fun he => by simpa using hpar he) (Nat.zero_le _)⟩

/-- **SFullUnits** from the reuse of the S-full objects. -/
theorem sFullUnits (hX : Consistent L K A mem0 X) (hs : SFullFacts L X) (htm : TmemFacts L X)
    (hi : InitFacts L X) (hinit : SFullInit L X) (hcom : FullCommit L X (sFullBar L))
    (hR : SFullReach L K X) : SFullUnits L K A X := by
  intro h hh hw
  have hst : warpOf L h / 4 < 2 := by omega
  obtain ⟨g, O⟩ := fullObj hX htm hcom hst (hinit _ _ hst) (hs.s_arrive hst) (hs.s_tensor hst)
    (fun he => (hs.s_poll (event_thread_lt hX he) hst he).2.2.2.1)
  have hRe := MbarRing.Notify.Reach.of_records (A := A) O (h := h)
    (fun i rank hrec j hj => hR h hh hw (g, i) rank hrec j hj)
  refine ⟨O.units hX h hRe, fun j => rfl, fun k t => rfl, fun x hx => ?_⟩
  obtain ⟨-, pc, sp, hget, -, ht, hc⟩ := O.S_rec hx
  refine ⟨_, sp, _, rfl, ⟨pc, hget⟩, ?_, (hcom hst ⟨pc, hget⟩ ⟨pc, hget⟩ ht ht rfl).1, hc, ht⟩
  have hcl := hi.commit_cluster hget ht
  simp only [sFullBar] at hcl
  show leadCta (ctaOf L g) = _
  unfold leadCta
  omega

/-- **SFullUnits** from the reuse of the S-full objects, with the commit premise from
`SFullFacts.s_commit`. -/
theorem sFullUnits_of_facts (hX : Consistent L K A mem0 X) (hs : SFullFacts L X)
    (htm : TmemFacts L X) (hi : InitFacts L X) (hinit : SFullInit L X)
    (hR : SFullReach L K X) : SFullUnits L K A X :=
  sFullUnits hX hs htm hi hinit (sFullCommit hX hs) hR

end Score

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The O-full handoff

Stage `st`'s O-full object of a CTA (count 1) is completed by the notifications of the MMA
thread's commits, multicast over the pair, and polled by the CTA's correction threads. Like the
S-full objects it is a commit object of the pair's committing thread (`Score.fullObj`: `OFullFacts`,
`TmemFacts`, its initialization `OFullInit`, the commit premise `FullCommit`).

**OFullHandoff** (`oFullHandoff`): a correction poll of the object with `u` earlier successful
polls observes the notification of the commit with `u` earlier commits
(`MbarRing.Notify.Obj.observes`), by an acquire poll at cluster scope of a thread of the
committing thread's pair (`OFullFacts.o_poll`). The enabling paths of the object's reuse (the
commit of an item is enabled by the correction's polls for the earlier items) are the premise
`OFullReach`. The commit premise is `OFullFacts.o_commit` (`oFullCommit`,
`oFullHandoff_of_facts`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace OAcc
open Score

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {K : Kernel}
  {A : List Assumption}

/-- **The reuse premise** of the O-full objects: each correction thread's polls of stage `st`'s
O-full object for the uses before `t` enable the recorded notification of a commit with `t`
earlier commits to the object. -/
@[expose] def OFullReach (L : Launch) (K : Kernel) (X : Execution) : Prop :=
  ∀ h st, h < L.threads → 8 ≤ warpOf L h → warpOf L h < 12 → st < 2 →
    ∀ (y : EvId) (rank : Fin 16), (∃ r ∈ X.objects (oFullBar L (ctaOf L h) st),
      r.id = .async y (.tcNotify rank) ∧ r.fault = none) →
    ∀ j < oCommits L X y.1 st y.2,
      Relation.TransGen (DepStep L K X)
        (.thread (h, MbarRing.Poll.nth X (oFullBar L (ctaOf L h) st) h j), true)
        (.async y (.tcNotify rank), false)

/-- **OFullHandoff** from the reuse of the O-full objects. -/
theorem oFullHandoff (hpre : Pre P L mem0) (hX : Consistent L K A mem0 X)
    (ho : OFullFacts L X) (htm : TmemFacts L X) (hi : InitFacts L X) (hinit : OFullInit L X)
    (hcom : FullCommit L X (oFullBar L)) (hR : OFullReach L K X) : OFullHandoff L X := by
  intro h j pc p st acq sc hh h8 h12 hst hget
  obtain ⟨-, -, -, -, hok⟩ := ho.o_poll hh hst hget
  obtain ⟨rfl, rfl⟩ := hok rfl
  obtain ⟨g, O⟩ := fullObj hX htm hcom hst (hinit _ _ hst) (ho.o_arrive hst) (ho.o_tensor hst)
    (fun he => (ho.o_poll (event_thread_lt hX he) hst he).2.2.2.1)
  have hRe := MbarRing.Notify.Reach.of_records (A := A) O (h := h)
    (fun i rank hrec j hj => hR h st hh h8 h12 hst (g, i) rank hrec j hj)
  obtain ⟨i, pc', sp, rank, hgi, -, ht, hc, hrank, hwo⟩ := O.observes hX hRe hget rfl
  have hcta : leadCta (ctaOf L g) = leadCta (ctaOf L h) := by
    have hcl := hi.commit_cluster hgi ht
    simp only [oFullBar] at hcl
    unfold leadCta
    omega
  have hgl := event_thread_lt hX hgi
  refine ⟨(g, i), sp, rank, .cluster, ⟨pc', hgi⟩, hcta,
    (hcom hst ⟨pc', hgi⟩ ⟨pc', hgi⟩ ht ht rfl).1, hc, ht, hrank, hwo, ?_⟩
  exact ⟨sameCluster_of_pair hpre hgl hh hcta, sameCluster_of_pair hpre hh hgl hcta.symm⟩

/-- **The commit premise of the O-full objects.** -/
theorem oFullCommit (hX : Consistent L K A mem0 X) (ho : OFullFacts L X) :
    FullCommit L X (oFullBar L) :=
  fullCommit_of hX ho.o_commit

/-- **OFullHandoff** from the reuse of the O-full objects, with the commit premise from
`OFullFacts.o_commit`. -/
theorem oFullHandoff_of_facts (hpre : Pre P L mem0) (hX : Consistent L K A mem0 X)
    (ho : OFullFacts L X) (htm : TmemFacts L X) (hi : InitFacts L X) (hinit : OFullInit L X)
    (hR : OFullReach L K X) : OFullHandoff L X :=
  oFullHandoff hpre hX ho htm hi hinit (oFullCommit hX ho) hR

end OAcc

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Protocol.Mbar
public import Lemmas.Protocol.UnitReachBlocker
public import Lemmas.Protocol.GatedFaults
public import Lemmas.Protocol.UnitGate
public import Lemmas.Protocol.UnitsTrace
public import Lemmas.Protocol.PollLe

public section

/-! # The output rings: ready, free, and the unused objects

* **Ready** (stage `st`, count 128): each of the CTA's 128 correction lanes arrives once (the
  CTA's one tile; `CorrFacts.ready_once`), after its free poll (`CorrFacts.ready_gate`); the
  output warp polls it with offset 0.
* **Free** (stage `st`, count 32): each of the output warp's 32 lanes arrives once
  (`EpiFacts.free_once`), after its ready poll (`EpiFacts.free_gate`); the correction lanes poll
  it with offset 1 (the fresh object passes their first poll).

Both are unit objects (`MbarRing.Unit.Obj`) whose arrivals all have use 0, so the reuse paths of
`MbarRing.Unit.Reach` are vacuous: every record is fault-free (`Unit.Obj.fault_free`), a blocked
poller is one use ahead and some producer is short (`Unit.Obj.reach_short`), and a poll
synchronizes with every arrival of its phase (`Unit.Obj.handoff`). A correction lane blocked at
its first free poll cannot be: the free object completes its phase only after every output lane's
ready poll, so after every correction lane's ready arrival, so after this lane's first free poll.

* **Unused** objects have only their initialization (no thread polls, arrives on, commits to or
  copies to them), so no record faults.

The credit objects need the statistics-barrier rendezvous, whose facts are not in
`Iface.ThreadFacts`; see change requests CR-7.O3 to CR-7.O6. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Protocol
open PTX PTX.V5 PTX.MbarRing Iface

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ## Lanes -/

/-- Correction lane `a` of CTA `c` (threads 256 to 383). -/
@[expose] def corrLane (L : Launch) (c : Nat) (a : Fin 128) : Nat := c * L.block + 256 + a.val

/-- Output lane `a` of CTA `c` (threads 416 to 447). -/
@[expose] def epiLane (L : Launch) (c : Nat) (a : Fin 32) : Nat := c * L.block + 416 + a.val

theorem corrLane_inj (L : Launch) (c : Nat) : Function.Injective (corrLane L c) := by
  intro a b h
  simp only [corrLane] at h
  exact Fin.ext (by omega)

theorem epiLane_inj (L : Launch) (c : Nat) : Function.Injective (epiLane L c) := by
  intro a b h
  simp only [epiLane] at h
  exact Fin.ext (by omega)

theorem corrLane_cta (hp : Pre p L m) (c : Nat) (a : Fin 128) : cta L (corrLane L c a) = c := by
  have hb := hp.block
  have ha := a.isLt
  simp only [cta, corrLane, hb]
  omega

theorem epiLane_cta (hp : Pre p L m) (c : Nat) (a : Fin 32) : cta L (epiLane L c a) = c := by
  have hb := hp.block
  have ha := a.isLt
  simp only [cta, epiLane, hb]
  omega

theorem corrLane_corr (hp : Pre p L m) (c : Nat) (a : Fin 128) : IsCorr L (corrLane L c a) := by
  have hb := hp.block
  have ha := a.isLt
  simp only [IsCorr, warp, corrLane, hb]
  omega

theorem epiLane_epi (hp : Pre p L m) (c : Nat) (a : Fin 32) : IsEpi L (epiLane L c a) := by
  have hb := hp.block
  have ha := a.isLt
  simp only [IsEpi, warp, epiLane, hb]
  omega

theorem corrLane_of (hp : Pre p L m) {h : Nat} (hw : IsCorr L h) :
    ∃ a, h = corrLane L (cta L h) a := by
  have hb := hp.block
  have hm := Nat.div_add_mod h L.block
  simp only [IsCorr, warp, hb] at hw
  refine ⟨⟨h % 512 - 256, by omega⟩, ?_⟩
  simp only [corrLane, cta, hb] at hm ⊢
  omega

theorem epiLane_of (hp : Pre p L m) {h : Nat} (hw : IsEpi L h) :
    ∃ a, h = epiLane L (cta L h) a := by
  have hb := hp.block
  have hm := Nat.div_add_mod h L.block
  simp only [IsEpi, warp, hb] at hw
  refine ⟨⟨h % 512 - 416, by omega⟩, ?_⟩
  simp only [epiLane, cta, hb] at hm ⊢
  omega

theorem lane_lt (hp : Pre p L m) {g h : Nat} (hg : g < L.threads) (hc : cta L h = cta L g) :
    h < L.threads := by
  have hb : 0 < L.block := by rw [hp.block]; decide
  have h1 : g / L.block < L.grid := (Nat.div_lt_iff_lt_mul hb).2 hg
  simp only [cta] at hc
  rw [← hc] at h1
  exact (Nat.div_lt_iff_lt_mul hb).1 h1

/-! ## Unit objects of a family -/

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
include hp hX ht

/-- **Object `b` of CTA `c` is a unit object** of the producers `prod`, when its arrivers of
the CTA are the producers, it has no other kind of producer, no transaction bytes, and its
count is the producers'. -/
theorem unitObj {b : Mb} {c N : Nat} {prod : Fin N → Nat} (hN : 0 < N)
    (hinj : Function.Injective prod) (hcount : b.count = N) (htx : b.txBytes = 0)
    (hoff : b.pollOffset ≤ 1) (harr : ∀ g, g < L.threads → b.Arriver L g → cta L g = c →
      ∃ a, g = prod a)
    (hcm : ∀ g, ¬ b.Committer L g) (hcp : ∀ g, ¬ b.Copier L g) (hao : ∀ g, ¬ b.ArriverOn L g) :
    Unit.Obj X (b.loc L c) N prod b.pollOffset := by
  refine ⟨hN, hinj, fun r hr => ?_, hcount ▸ initFirst hp hX ht b c, noInval hX ht _,
    fun {g k pc par acq sc} he => ?_, hoff⟩
  · cases AsyncCopy.record_source hX.tma.2.2.1 hr with
    | init _ _ ha => exact .init ha
    | wait hid he ha => exact .poll hid he ha
    | @arrive g j pc tx cnt rel sc hid he ha =>
      have hg := Frame.lt_of_get hX he
      have hc := named_cta ht hg he rfl
      rw [← hc] at he
      obtain ⟨hA, rfl, rfl, rfl⟩ := ht.ring.arrive hg he rfl
      rw [htx] at he ha
      rw [hc] at he
      exact .arrive hid (harr g hg hA hc) he ha
    | inval _ he _ => exact (ht.ring.no_inval (Frame.lt_of_get hX he) he rfl).elim
    | increment _ he _ =>
      have := (ht.ring.arriveOn (Frame.lt_of_get hX he) he rfl).1
      cases this
    | tensor _ he hm _ =>
      have hg := Frame.lt_of_get hX he
      obtain ⟨b', hb', hC⟩ := ht.ring.issue hg he rfl
      rw [hm] at hb'
      obtain ⟨rfl, -⟩ := Mb.loc_inj hb'
      exact (hcp _ hC).elim
    | arriveOn _ he hm _ _ =>
      have hg := Frame.lt_of_get hX he
      obtain ⟨-, b', hb', hA⟩ := ht.ring.arriveOn hg he rfl
      rw [hm] at hb'
      obtain ⟨rfl, -⟩ := Mb.loc_inj hb'
      exact (hao _ hA).elim
    | bulk _ he hc _ _ =>
      have := ht.ring.copy_group (Frame.lt_of_get hX he) he rfl
      rw [hc] at this
      cases this
    | commit _ he ht' _ =>
      have hg := Frame.lt_of_get hX he
      obtain ⟨b', hb', hC, hall⟩ := ht.ring.commit hg he rfl
      have h1 := hall _ _ ht'
      rw [← h1] at hb'
      obtain ⟨rfl, -⟩ := Mb.loc_inj hb'
      exact (hcm _ hC).elim
    | clc _ he _ _ _ => exact (ht.ring.no_clc (Frame.lt_of_get hX he) he rfl).elim
  · have hg := Frame.lt_of_get hX he
    have hc := named_cta ht hg he rfl
    rw [← hc] at he ⊢
    exact (ht.ring.wait hg he rfl).2.2

omit hp hX in
/-- What thread `y` has produced on an object it only arrives on is its arrivals. -/
theorem produced_eq {b : Mb} {y : Nat} (hy : y < L.threads) (hcm : ¬ b.Committer L y)
    (hao : ¬ b.ArriverOn L y) (hcpa : b.copiesPerArrive = 0) :
    b.produced L X y = arrivals (b.loc L (cta L y)) (X.tr y) := by
  have h1 : commits L X y (X.tr y).length b = 0 := by
    simp only [commits, pre, List.take_length, List.countP_eq_zero]
    intro e he hc
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp he
    obtain ⟨pc, kd⟩ := e
    cases kd <;> simp [Domain.commitsTo] at hc
    rename_i tk
    cases tk <;> simp at hc
    rename_i sp
    obtain ⟨b', hb', hC, -⟩ := ht.ring.commit hy hk rfl
    rw [hc] at hb'
    obtain ⟨rfl, -⟩ := Mb.loc_inj hb'
    exact hcm hC
  have h2 : arriveOns L X y (X.tr y).length b = 0 := by
    simp only [arriveOns, pre, List.take_length, List.countP_eq_zero]
    intro e he hc
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp he
    obtain ⟨pc, kd⟩ := e
    cases kd <;> simp [MbarRing.arriveOnTo] at hc
    rename_i l noinc
    cases noinc <;> simp at hc
    obtain ⟨-, b', hb', hA⟩ := ht.ring.arriveOn hy hk rfl
    rw [hc] at hb'
    obtain ⟨rfl, -⟩ := Mb.loc_inj hb'
    exact hao hA
  simp only [Mb.produced, Mb.arrUses, hcpa, h1, h2, Nat.add_zero, arrs, pre, List.take_length,
    ite_true]

omit hp hX ht in
/-- A thread's successful polls before a position are at most its successful polls. -/
theorem okPolls_take_le (l : Loc) (es : List Event) (k : Nat) :
    okPolls l (es.take k) ≤ okPolls l es := by
  unfold okPolls
  exact (List.take_sublist _ _).countP_le

/-! ## Unused objects -/

omit hp hX in
/-- **Only an initialization names an unused object.** -/
theorem unused_named {k : Fin 6} {c g j : Nat} {e : Event} (hg : g < L.threads) (he : At X g j e)
    (hm : namedMbar e.kind = some ((Mb.unused k).loc L c)) : ∃ l n, e.kind = .mbInit l n := by
  have hc := named_cta ht hg he hm
  subst hc
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp only [namedMbar, reduceCtorEq, Option.some.injEq] at hm
  case wait l par ok acq sc =>
    subst hm
    exact (ht.ring.wait hg he rfl).1.elim
  case arrive l tx cnt rel sc =>
    subst hm
    exact (ht.ring.arrive hg he rfl).1.elim
  case asyncArrive l noinc =>
    obtain ⟨-, b', hb', hA⟩ := ht.ring.arriveOn hg he rfl
    rw [hm] at hb'
    obtain ⟨rfl, -⟩ := Mb.loc_inj hb'
    exact hA.elim
  case mbInit l n => exact ⟨l, n, rfl⟩
  case mbInval l => exact (ht.ring.no_inval hg he rfl).elim
  case tc tk =>
    cases tk <;> simp only [reduceCtorEq] at hm
    case commit sp =>
      obtain ⟨b', hb', hC, -⟩ := ht.ring.commit hg he rfl
      simp only [Option.some.injEq] at hm
      rw [hm] at hb'
      obtain ⟨rfl, -⟩ := Mb.loc_inj hb'
      exact hC.elim
  case tensorIssue a sp =>
    obtain ⟨b', hb', hC⟩ := ht.ring.issue hg he rfl
    rw [hm] at hb'
    obtain ⟨rfl, -⟩ := Mb.loc_inj hb'
    exact hC.elim

/-- **An unused object has only its initialization**, which does not fault. -/
theorem faultFree_unused (k : Fin 6) : FaultFreeOf L X (.unused k) := by
  intro c r hr
  by_cases hin : ∃ n, r.action = .init n
  · obtain ⟨r0, -, -, hf, hall⟩ := initFirst hp hX ht (.unused k) c r hr
    rw [hall r hr hin]
    exact hf
  · push Not at hin
    obtain ⟨g, j, e, -, hg, he, hm, hni⟩ := record_named hX ht hr hin
    obtain ⟨l, n, hk⟩ := unused_named ht hg he hm
    exact (hni l n hk).elim

omit hp hX ht in
/-- An unused object has no poller. -/
theorem shortfall_unused (k : Fin 6) : ShortfallOf L X (.unused k) :=
  fun _ hb => hb.elim

/-! ## Ready -/

/-- **The ready object of stage `st` is a unit object** of the CTA's 128 correction lanes. -/
theorem readyObj (c : Nat) (st : Fin 2) :
    Unit.Obj X ((Mb.ready st).loc L c) 128 (corrLane L c) (Mb.ready st).pollOffset :=
  unitObj hp hX ht (by decide) (corrLane_inj L c) rfl rfl (by simp [Mb.pollOffset])
    (fun g _ hA hc => by
      obtain ⟨a, ha⟩ := corrLane_of hp hA
      exact ⟨a, by rw [ha, hc]⟩)
    (fun _ h => h) (fun _ h => h) (fun _ h => h)

/-- **The free object of stage `st` is a unit object** of the CTA's 32 output lanes. -/
theorem freeObj (c : Nat) (st : Fin 2) :
    Unit.Obj X ((Mb.free st).loc L c) 32 (epiLane L c) (Mb.free st).pollOffset :=
  unitObj hp hX ht (by decide) (epiLane_inj L c) rfl rfl (by simp [Mb.pollOffset])
    (fun g _ hA hc => by
      obtain ⟨a, ha⟩ := epiLane_of hp hA
      exact ⟨a, by rw [ha, hc]⟩)
    (fun _ h => h) (fun _ h => h) (fun _ h => h)

/-- A correction lane's arrival on a ready object is its first. -/
theorem ready_arr0 {c : Nat} {st : Fin 2} {a : Fin 128} {i pc : Nat} {sc : MbarScope}
    (h : X.get (corrLane L c a, i) = some ⟨pc, .arrive ((Mb.ready st).loc L c) 0 1 true sc⟩) :
    arrivals ((Mb.ready st).loc L c) ((X.tr (corrLane L c a)).take i) = 0 := by
  have hg := Frame.lt_of_get hX h
  have hc := corrLane_cta hp c a
  have := ht.corr.ready_once hg h (by rw [hc])
  simpa only [arrs, pre, hc] using this

/-- An output lane's arrival on a free object is its first. -/
theorem free_arr0 {c : Nat} {st : Fin 2} {a : Fin 32} {i pc : Nat} {sc : MbarScope}
    (h : X.get (epiLane L c a, i) = some ⟨pc, .arrive ((Mb.free st).loc L c) 0 1 true sc⟩) :
    arrivals ((Mb.free st).loc L c) ((X.tr (epiLane L c a)).take i) = 0 := by
  have hg := Frame.lt_of_get hX h
  have hc := epiLane_cta hp c a
  have := ht.epi.free_once hg h (by rw [hc])
  simpa only [arrs, pre, hc] using this

/-- **Every record of a ready object is fault-free.** -/
theorem faultFree_ready (st : Fin 2) : FaultFreeOf L X (.ready st) := fun c =>
  (readyObj hp hX ht c st).fault_free hX fun hev hpos => by
    have := ready_arr0 hp hX ht hev
    omega

/-- **Every record of a free object is fault-free.** -/
theorem faultFree_free (st : Fin 2) : FaultFreeOf L X (.free st) := fun c =>
  (freeObj hp hX ht c st).fault_free hX fun hev hpos => by
    have := free_arr0 hp hX ht hev
    omega

set_option maxRecDepth 4000 in
/-- The ready objects are not reused. -/
theorem readyReach (c : Nat) (st : Fin 2) (h : Nat) :
    Unit.Reach L kernel Assumptions.all X ((Mb.ready st).loc L c) 128 (corrLane L c)
      (Mb.ready st).pollOffset h := by
  intro y hy j hj
  exfalso
  obtain ⟨-, ⟨pc, sc, hget⟩, harr⟩ := (readyObj hp hX ht c st).S_rec hy
  have := ready_arr0 hp hX ht (i := (Unit.it X _ (corrLane L c) y.1 y.2).2) hget
  omega

/-- The free objects are not reused. -/
theorem freeReach (c : Nat) (st : Fin 2) (h : Nat) :
    Unit.Reach L kernel Assumptions.all X ((Mb.free st).loc L c) 32 (epiLane L c)
      (Mb.free st).pollOffset h := by
  intro y hy j hj
  exfalso
  obtain ⟨-, ⟨pc, sc, hget⟩, harr⟩ := (freeObj hp hX ht c st).S_rec hy
  have := free_arr0 hp hX ht (i := (Unit.it X _ (epiLane L c) y.1 y.2).2) hget
  omega

/-- **A blocked poll of a ready object is short**: some correction lane has not arrived. -/
theorem shortfall_ready (st : Fin 2) : ShortfallOf L X (.ready st) := by
  intro g hg _ before hst hph
  have O := readyObj hp hX ht (cta L g) st
  simp only [polls, pre, List.take_length] at hph
  obtain ⟨hphase, a, ha⟩ := O.reach_short hX (readyReach hp hX ht (cta L g) st g)
    (faultFree_ready hp hX ht st (cta L g)) hst (Nat.zero_le _) hph
  refine short_of hp hX (lane_lt hp hg (corrLane_cta hp _ a)) (corrLane_cta hp _ a)
    (.inl (corrLane_corr hp _ a))
    (.inl (maker_plain rfl (fun _ h => nomatch h) (.inl (corrLane_corr hp _ a)))) ?_
  have hy := lane_lt hp hg (corrLane_cta hp (cta L g) a)
  rw [produced_eq ht hy (fun h => by simp [Mb.Committer] at h)
    (fun h => by simp [Mb.ArriverOn] at h) rfl, corrLane_cta hp]
  simp only [Mb.need, polls, pre, List.take_length]
  simp only [Mb.pollOffset] at hphase ⊢
  omega

/-- **A correction lane that has passed no free poll blocks no completed free phase**: a
completed phase holds every output lane's arrival, after its ready poll, so the ready object
completed a phase, which holds this lane's ready arrival, after its free poll. -/
theorem free_polled {g : Nat} (hg : g < L.threads) (hcg : IsCorr L g) (st : Fin 2)
    {before : MBarrier.State}
    (hst : MBarrier.stateBefore (X.objects ((Mb.free st).loc L (cta L g)))
      (X.objects ((Mb.free st).loc L (cta L g))).length = some before)
    (hpos : 0 < before.phase) : 1 ≤ okPolls ((Mb.free st).loc L (cta L g)) (X.tr g) := by
  have OF := freeObj hp hX ht (cta L g) st
  have OR := readyObj hp hX ht (cta L g) st
  -- output lane 0 has arrived on the free object
  obtain ⟨q, r, i, -, hr, -, hra, hid, -, -⟩ := OF.phase_all hX le_rfl hst hpos
    (fun _ _ r a i _ _ hr _ ha hid _ => by
      obtain ⟨pc, sc, hev⟩ := OF.arrive_of_id hr ha hid
      exact free_arr0 hp hX ht hev) ⟨0, by decide⟩
  obtain ⟨pc, sc, hev⟩ := OF.arrive_of_id hr hra hid
  set z := epiLane L (cta L g) ⟨0, by decide⟩
  have hz := Frame.lt_of_get hX hev
  have hzc : cta L z = cta L g := epiLane_cta hp _ _
  rw [← hzc] at hev
  have hgate := ht.epi.free_gate hz hev rfl
  simp only [polls, pre, hzc] at hgate
  have hzr : 0 < okPolls ((Mb.ready st).loc L (cta L g)) (X.tr z) :=
    Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) hgate) (okPolls_take_le _ _ _)
  -- the ready object completed a phase
  obtain ⟨k, w, st', hk, -, -, -, hs', hpos', -⟩ := OR.poll_obs hX (n := 0) (by
    simp [Mb.pollOffset]) hzr
  obtain ⟨a, ha⟩ := corrLane_of hp hcg
  obtain ⟨q', r', i', -, hr', -, hra', hid', -, -⟩ := OR.phase_all hX
    (List.getElem?_eq_some_iff.mp hk).1.le hs' hpos'
    (fun _ _ r a i _ _ hr _ ha hid _ => by
      obtain ⟨pc, sc, hev⟩ := OR.arrive_of_id hr ha hid
      exact ready_arr0 hp hX ht hev) a
  obtain ⟨pc', sc', hev'⟩ := OR.arrive_of_id hr' hra' hid'
  rw [← ha] at hev'
  have hg2 := ht.corr.ready_gate hg hev' rfl
  simp only [polls, pre] at hg2
  have := okPolls_take_le ((Mb.free st).loc L (cta L g)) (X.tr g) i'
  omega

/-- **A blocked poll of a free object is short**: some output lane has not arrived. -/
theorem shortfall_free (st : Fin 2) : ShortfallOf L X (.free st) := by
  intro g hg hcg before hst hph
  have O := freeObj hp hX ht (cta L g) st
  simp only [polls, pre, List.take_length] at hph
  have hδ : (Mb.free st).pollOffset ≤ okPolls ((Mb.free st).loc L (cta L g)) (X.tr g) := by
    simp only [Mb.pollOffset] at hph ⊢
    rcases Nat.eq_zero_or_pos (okPolls ((Mb.free st).loc L (cta L g)) (X.tr g)) with h0 | h0
    · exact free_polled hp hX ht hg hcg st hst (by omega)
    · exact h0
  obtain ⟨hphase, a, ha⟩ := O.reach_short hX (freeReach hp hX ht (cta L g) st g)
    (faultFree_free hp hX ht st (cta L g)) hst hδ hph
  refine short_of hp hX (lane_lt hp hg (epiLane_cta hp _ a)) (epiLane_cta hp _ a)
    (.inl (epiLane_epi hp _ a))
    (.inl (maker_plain rfl (fun _ h => nomatch h) (.inl (epiLane_epi hp _ a)))) ?_
  have hy := lane_lt hp hg (epiLane_cta hp (cta L g) a)
  rw [produced_eq ht hy (fun h => by simp [Mb.Committer] at h)
    (fun h => by simp [Mb.ArriverOn] at h) rfl, epiLane_cta hp]
  simp only [Mb.need, polls, pre, List.take_length]
  simp only [Mb.pollOffset] at hphase ⊢
  omega

/-- The pollers of object `b` of CTA `c`. -/
@[expose] def PollerIn (L : Launch) (b : Mb) (c h : Nat) : Prop :=
  h < L.threads ∧ cta L h = c ∧ b.Poller L h

omit hp hX in
/-- A poller's successful poll of its CTA's object acquires. -/
theorem poll_acq {b : Mb} {c h j pc par : Nat} {acq : Bool} {sc : MbarScope}
    (hh : PollerIn L b c h) (hw : X.get (h, j) = some ⟨pc, .wait (b.loc L c) par true acq sc⟩) :
    acq = true := by
  obtain ⟨hlt, hc, -⟩ := hh
  rw [← hc] at hw
  exact (ht.ring.wait hlt hw rfl).2.1

/-- **The ready hand-off**: the output lane's successful ready poll synchronizes with every
correction lane's ready arrival. -/
theorem readyHandoff (c : Nat) (st : Fin 2) :
    UnitHandoff L X ((Mb.ready st).loc L c) (fun y => ∃ a, y = corrLane L c a)
      (PollerIn L (.ready st) c) (Mb.ready st).pollOffset :=
  (readyObj hp hX ht c st).handoff hX (fun h _ => readyReach hp hX ht c st h)
    (fun hh hw => poll_acq ht hh hw) (by
      intro a h _ _ _ _ _ _ _ _ hh hev _
      refine Unit.Gate.scopesMeet ⟨Frame.lt_of_get hX hev, hh.1, ?_⟩ _ _
      have h1 := corrLane_cta hp c a
      have h2 := hh.2.1
      simp only [cta] at h1 h2
      omega)

/-- **The free hand-off**: a correction lane's successful free poll after its first (which passes
the fresh object) synchronizes with every output lane's free arrival. -/
theorem freeHandoff (c : Nat) (st : Fin 2) :
    UnitHandoff L X ((Mb.free st).loc L c) (fun y => ∃ a, y = epiLane L c a)
      (PollerIn L (.free st) c) (Mb.free st).pollOffset :=
  (freeObj hp hX ht c st).handoff hX (fun h _ => freeReach hp hX ht c st h)
    (fun hh hw => poll_acq ht hh hw) (by
      intro a h _ _ _ _ _ _ _ _ hh hev _
      refine Unit.Gate.scopesMeet ⟨Frame.lt_of_get hX hev, hh.1, ?_⟩ _ _
      have h1 := epiLane_cta hp c a
      have h2 := hh.2.1
      simp only [cta] at h1 h2
      omega)

end

end
end PTX.Kernels.TmlFa4Fwd.Proof.Protocol

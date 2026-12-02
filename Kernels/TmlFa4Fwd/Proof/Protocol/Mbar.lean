-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Iface.Time
public import Lemmas.Kernel.Safety.Handoff
public import Lemmas.Kernel.ElectSource
public import Lemmas.Protocol.InitFirst
public import Lemmas.Protocol.ObjectSource
public import Lemmas.Protocol.CountNth
public import Lemmas.V5.Progress.Rank
public import Lemmas.V5.Protocol.MbarRing

public section

/-! # The mbarrier objects: initialization, publication and their records

The startup's thread 0 of each CTA initializes the 34 objects (`Iface.Mb.all`), fences them and
passes barrier 0; every other use of an object follows its thread's barrier 0
(`RingFacts.after_bar0`). Barrier 0 is a hand-off (`Frame.Handoff.of_bar_upTo` with one
generation), so the initialization happens before every use (`init_pub`): no use is uninitialized
(`noUninit`), and every object's first record is its initialization (`initFirst`).

`Short` is the conclusion of the rings' `shortfall` theorems (design section 3d): a failed poll
of a blocked phase has an open asynchronous obligation, or a producer of the waiter's CTA short of
the waited use. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Protocol
open PTX PTX.V5 PTX.MbarRing Iface

noncomputable section

/-- **A failed poll of `b` by `g` is short**: an open asynchronous obligation, or a producer of
`g`'s CTA that has produced fewer than the waited use. -/
@[expose] def Short (L : Launch) (X : Execution) (g : Nat) (b : Mb) : Prop :=
  (∃ o, V5.Progress.AsyncObl o ∧ PTX.Descent.Obl L X o) ∨
    ∃ y, y < L.threads ∧ cta L y = cta L g ∧ b.Maker L X y ∧
      b.produced L X y < b.need (polls L X g (X.tr g).length b)

/-- **The shortfall of object `b`** (design section 3d): a failed poll of a phase that has the
poll's parity is short (`Short`), for every poller of `b`. -/
@[expose] def ShortfallOf (L : Launch) (X : Execution) (b : Mb) : Prop :=
  ∀ {g : Nat}, g < L.threads → b.Poller L g → ∀ {before : MBarrier.State},
    MBarrier.stateBefore (X.objects (b.loc L (cta L g))) (X.objects (b.loc L (cta L g))).length =
      some before →
    before.phase % 2 = (polls L X g (X.tr g).length b + b.pollOffset) % 2 → Short L X g b

/-- **Object `b` of every CTA has no faulting record.** -/
@[expose] def FaultFreeOf (L : Launch) (X : Execution) (b : Mb) : Prop :=
  ∀ c r, r ∈ X.objects (b.loc L c) → r.fault = none

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ## Objects and offsets -/

theorem Mb.mem_all (b : Mb) : b ∈ Mb.all := by
  cases b <;> rename_i x <;> fin_cases x <;> simp [Mb.all]

theorem Mb.off_inj {b b' : Mb} (h : b.off = b'.off) : b = b' := by
  cases b <;> cases b' <;> rename_i x y <;> simp only [Mb.off, Mb.qFull.injEq, Mb.qEmpty.injEq,
    Mb.kvFull.injEq, Mb.kvEmpty.injEq, Mb.sFull.injEq, Mb.pFull.injEq, Mb.p2Full.injEq,
    Mb.oFull.injEq, Mb.credit.injEq, Mb.ready.injEq, Mb.free.injEq, Mb.biasFull.injEq,
    Mb.biasEmpty.injEq, Mb.unused.injEq, reduceCtorEq] at h ⊢ <;>
    have := x.isLt <;> have := y.isLt <;> (try split_ifs at h) <;> omega

/-- Distinct objects, or objects of distinct CTAs, are distinct locations. -/
theorem Mb.loc_inj {b b' : Mb} {c c' : Nat} (h : b.loc L c = b'.loc L c') : b = b' ∧ c = c' := by
  simp only [Mb.loc, Tm.bar, Loc.mk.injEq] at h
  exact ⟨Mb.off_inj (by omega), h.2.1⟩

theorem Mb.loc_cta (b : Mb) (c : Nat) : (b.loc L c).cta = c := rfl

theorem Mb.loc_space (b : Mb) (c : Nat) : (b.loc L c).space = .shared := rfl

theorem Mb.count_valid (b : Mb) : MBarrier.validCount b.count := by
  cases b <;> simp only [Mb.count] <;> (try split) <;> decide

/-- An event naming object `b` of CTA `c` is a thread of `c`. -/
theorem named_cta (ht : ThreadFacts L X) {b : Mb} {c g k : Nat} {e : Event} (hg : g < L.threads)
    (he : At X g k e) (hm : namedMbar e.kind = some (b.loc L c)) : cta L g = c := by
  obtain ⟨b', hb'⟩ := ht.ring.own hg he hm
  exact (Mb.loc_inj hb').2.symm

/-! ## Threads and CTAs -/

/-- Thread 0 of `g`'s CTA. -/
@[expose] def lead (L : Launch) (g : Nat) : Nat := cta L g * L.block

theorem lead_lt (hp : Pre p L m) {g : Nat} (hg : g < L.threads) : lead L g < L.threads := by
  have hb : 0 < L.block := by rw [hp.block]; decide
  have h1 : g / L.block < L.grid := (Nat.div_lt_iff_lt_mul hb).2 hg
  have h2 := Nat.mul_le_mul_right L.block (Nat.succ_le_of_lt h1)
  simp only [lead, cta, Launch.threads] at hg ⊢
  rw [Nat.succ_mul] at h2
  omega

theorem lead_cta (hp : Pre p L m) (g : Nat) : cta L (lead L g) = cta L g := by
  have hb : 0 < L.block := by rw [hp.block]; decide
  simp [lead, cta, Nat.mul_div_cancel _ hb]

theorem lead_tid (g : Nat) : tid L (lead L g) = 0 := by
  simp [lead, tid]

/-- Thread 0 of a CTA is the CTA's only thread of index 0. -/
theorem eq_lead {g : Nat} (h : tid L g = 0) : g = lead L g := by
  have := Nat.div_add_mod g L.block
  simp only [tid, lead, cta] at h ⊢
  rw [h, Nat.add_zero, Nat.mul_comm] at this
  exact this.symm

/-! ## Barrier 0 -/

/-- Barrier 0's group: the CTA's sixteen warps. -/
theorem shape0 (hp : Pre p L m) : NamedBar.Shape L none (Finset.range 16) barStart where
  pos := by simp
  target := by rw [hp.block]; rfl
  bound := by intro w hw; rw [hp.block]; simp at hw; omega
  id_lt := by decide

/-- **Barrier 0's arrivals**: every one is a lane of the CTA's sixteen warps passing no count. -/
theorem srcs0 (hp : Pre p L m) (ht : ThreadFacts L X) :
    NamedBar.Sources L X none (Finset.range 16) barStart := by
  rintro ⟨h, i⟩ pc cnt ⟨mode, he⟩ hh
  refine ⟨?_, ht.sched.bar_count hh he rfl⟩
  simp only [Finset.mem_range]
  rw [hp.block]
  omega

/-- A thread with a barrier-0 event before position `K` has a first one. -/
theorem first_bar0 {g K : Nat} (hpos : 0 < ((X.tr g).take K).countP (Execution.isBarId barStart)) :
    ∃ i < K, ∃ pc cnt md, At X g i ⟨pc, .bar barStart cnt md⟩ ∧
      ((X.tr g).take i).countP (Execution.isBarId barStart) = 0 := by
  obtain ⟨j, ev, hj, hP, hc⟩ := MbarRing.Slot.exists_nth_countP (Execution.isBarId barStart)
    (c := 0) (by omega : 0 + 1 ≤ ((X.tr g).take K).countP (Execution.isBarId barStart))
  have hjK : j < K := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    simp only [List.length_take] at this
    omega
  rw [List.take_take, Nat.min_eq_left hjK.le] at hc
  have hget : X.get (g, j) = some ev := by
    change (X.tr g)[j]? = some ev
    rw [← hj, List.getElem?_take_of_lt hjK]
  obtain ⟨pc, kind⟩ := ev
  cases kind <;> simp [Execution.isBarId] at hP
  rename_i id cnt mode
  subst hP
  exact ⟨j, hjK, pc, cnt, mode, hget, hc⟩

/-- An event at position `j` counts in the prefix of any later position. -/
theorem countP_take_pos {P : Event → Bool} {g j K : Nat} {e : Event} (he : At X g j e)
    (hP : P e = true) (hj : j < K) : 0 < ((X.tr g).take K).countP P := by
  have hmem : e ∈ (X.tr g).take K := by
    have : ((X.tr g).take K)[j]? = some e := by
      rw [List.getElem?_take_of_lt hj]
      exact he
    exact List.mem_of_getElem? this
  exact List.countP_pos_iff.mpr ⟨e, hmem, hP⟩

theorem countP_take_le (P : Event → Bool) (es : List Event) {a b : Nat} (h : a ≤ b) :
    (es.take a).countP P ≤ (es.take b).countP P := by
  have : es.take a = (es.take b).take a := by rw [List.take_take, Nat.min_eq_left h]
  rw [this]
  exact (List.take_sublist _ _).countP_le

/-- An event of thread `g` is before its trace's end. -/
theorem lt_len_of_at {g k : Nat} {e : Event} (he : At X g k e) : k < (X.tr g).length :=
  (List.getElem?_eq_some_iff.mp (show (X.tr g)[k]? = some e from he)).1

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
include hp hX ht

/-- **Barrier 0 is a hand-off**: an event of a thread before its first barrier-0 event happens
before every event of its CTA after a barrier-0 event. -/
theorem handoff0 {g h e f : Nat} (hg : g < L.threads) (hh : h < L.threads)
    (hc : cta L g = cta L h)
    (hpre : ((X.tr g).take (e + 1)).countP (Execution.isBarId barStart) = 0)
    (hf : f < (X.tr h).length)
    (hpost : 0 < ((X.tr h).take f).countP (Execution.isBarId barStart)) :
    baseCausality L X (g, e) (h, f) := by
  have H := Frame.Handoff.of_bar_upTo hX (srcs0 hp ht) (shape0 hp) (syncs := fun _ => True)
    (fun _ _ _ _ _ _ he => ht.sched.bar0 (Frame.lt_of_get hX he) he) 1
    (fun g hg _ ⟨j, pc, hj⟩ => by
      obtain ⟨i, -, pc', cnt, hb⟩ := ht.ring.exit_bar0 hg hj
      have h1 := countP_take_pos (P := Execution.isBarId barStart) hb (by simp [Execution.isBarId])
        (lt_len_of_at hb)
      rw [List.take_length] at h1
      omega)
  refine H g h e f ⟨⟨hg, hh, hc⟩, ?_, trivial⟩ hf ?_
  · simp only [Finset.mem_range]
    rw [hp.block]
    omega
  · simp only [hpre]
    omega

/-- **Every thread of a CTA arrives at the first barrier-0 generation**, once a thread of the
CTA has passed its barrier 0 (it has a later event). -/
theorem arrives_bar0 {g j k pc y : Nat} {cnt : Option Nat} (hg : g < L.threads)
    (hj : At X g j ⟨pc, .bar barStart cnt .sync⟩) (hjk : j < k) (hk : k < (X.tr g).length)
    (hy : y < L.threads) (hcy : cta L y = cta L g) :
    ∃ i pc', At X y i ⟨pc', .bar barStart none .sync⟩ ∧
      ((X.tr y).take i).countP (Execution.isBarId barStart) = 0 := by
  have hpos := countP_take_pos (P := Execution.isBarId barStart) hj (by simp [Execution.isBarId])
    (Nat.lt_succ_self j)
  obtain ⟨i0, hi0, pc0, cnt0, md0, he0, hc0⟩ := first_bar0 hpos
  have hmd := ht.sched.bar0 hg he0
  subst hmd
  have hf : X.IsBarrier (g, i0) barStart cnt0 pc0 := he0
  have hcta0 : y / L.block = (g, i0).1 / L.block := hcy
  have hw : y % L.block / 32 ∈ Finset.range 16 := by
    have : y % L.block < 512 := by rw [hp.block]; exact Nat.mod_lt _ (by decide)
    rw [Finset.mem_range]; omega
  obtain ⟨i1, pc1, md1, he1, hc1⟩ := (srcs0 hp ht).member_arrival_any hX (shape0 hp) hf
    (by simp only; omega) hcta0 hw (fun ⟨j', pcx, hx'⟩ => by
      obtain ⟨i, -, pc', cnt', hb⟩ := ht.ring.exit_bar0 hy hx'
      obtain ⟨i1, -, pc1, cnt1, md1, he1, hc1⟩ := first_bar0 (countP_take_pos
        (P := Execution.isBarId barStart) hb (by simp [Execution.isBarId]) (Nat.lt_succ_self i))
      have := ht.sched.bar_count hy he1 rfl
      subst this
      exact ⟨i1, pc1, md1, he1, by simp only; rw [hc1, hc0]⟩)
  simp only [hc0] at hc1
  have hmd := ht.sched.bar0 hy he1
  subst hmd
  exact ⟨i1, pc1, he1, hc1⟩

/-- **The elected lane of warp 0 initializes every object before its first barrier-0 event**,
once a thread of the CTA has passed its barrier 0 (it has a later event). -/
theorem init_of_bar0 {g j k pc : Nat} {cnt : Option Nat} (hg : g < L.threads)
    (hj : At X g j ⟨pc, .bar barStart cnt .sync⟩) (hjk : j < k) (hk : k < (X.tr g).length)
    (b : Mb) : ∃ y i pc', y < L.threads ∧ cta L y = cta L g ∧
      At X y i ⟨pc', .mbInit (b.loc L (cta L g)) b.count⟩ ∧
      ((X.tr y).take (i + 1)).countP (Execution.isBarId barStart) = 0 := by
  have hb : 0 < L.block := by rw [hp.block]; decide
  have hlt := lead_lt hp hg
  obtain ⟨i0, pc0, he0, -⟩ := arrives_bar0 hp hX ht hg hj hjk hk hlt (lead_cta hp g)
  have hw0 : warp L (lead L g) = 0 := by simp [warp, lead]
  obtain ⟨j0, -, pcj, inst, ld, hel, -⟩ := ht.ring.init_all hlt hw0 he0
  have hld : ld < 32 := (hX.elect.1 (lead L g, j0) pcj _ inst ld hel).2.2.1
  -- the leader lane
  set y := lead L g + ld with hy
  have hym : y % L.block = ld := by
    simp only [hy, lead]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by rw [hp.block]; omega)]
  have hyc : cta L y = cta L g := by
    simp only [cta, hy, lead]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt (by rw [hp.block]; omega),
      Nat.zero_add]
  have hyt : y < L.threads := by
    have h1 : g / L.block < L.grid := (Nat.div_lt_iff_lt_mul hb).2 hg
    have h2 := Nat.mul_le_mul_right L.block (Nat.succ_le_of_lt h1)
    simp only [hy, lead, cta, Launch.threads] at hg ⊢
    rw [Nat.succ_mul, hp.block] at h2
    rw [hp.block] at hg ⊢
    omega
  obtain ⟨i1, pc1, he1, hc1⟩ := arrives_bar0 hp hX ht hg hj hjk hk hyt hyc
  have hwy : warp L y = 0 := by simp only [warp, hym]; omega
  obtain ⟨j1, -, pcj1, inst1, ld1, hel1, hall⟩ := ht.ring.init_all hyt hwy he1
  have hsw : SameWarp L (lead L g, j0).1 (y, j1).1 := by
    refine ⟨⟨hlt, hyt, ?_⟩, ?_⟩
    · show lead L g / L.block = y / L.block
      exact (lead_cta hp g).trans hyc.symm
    · show lead L g % L.block / 32 = y % L.block / 32
      rw [hym]; simp [lead]; omega
  have hl1 : ld1 = lane L y := by
    rw [← elect_leader hX hel hel1 hsw]
    simp only [lane, hym]; omega
  obtain ⟨i, f, hif, hf1, ⟨pc', hinit⟩, -⟩ := hall hl1 b (Mb.mem_all b)
  rw [hyc] at hinit
  refine ⟨y, i, pc', hyt, hyc, hinit, ?_⟩
  have := countP_take_le (Execution.isBarId barStart) (X.tr y) (show i + 1 ≤ i1 by omega)
  omega

omit hp in
/-- **The initializations of an object are one event of one thread of its CTA** (the elected
lane of warp 0). -/
theorem init_unique {c : Nat} {b : Mb} {g g' j j' pc pc' n n' : Nat}
    (hg : g < L.threads) (hg' : g' < L.threads)
    (he : At X g j ⟨pc, .mbInit (b.loc L c) n⟩) (he' : At X g' j' ⟨pc', .mbInit (b.loc L c) n'⟩) :
    g = g' ∧ j = j' ∧ n = n' := by
  obtain ⟨hw, ⟨i, -, pci, inst, hel⟩, b1, -, hm1, hn1⟩ := ht.ring.init hg he rfl
  obtain ⟨hw', ⟨i', -, pci', inst', hel'⟩, b2, -, hm2, hn2⟩ := ht.ring.init hg' he' rfl
  obtain ⟨rfl, hc1⟩ := Mb.loc_inj hm1
  obtain ⟨rfl, hc2⟩ := Mb.loc_inj hm2
  have hsw : SameWarp L (g, i).1 (g', i').1 := by
    refine ⟨⟨hg, hg', ?_⟩, ?_⟩
    · show g / L.block = g' / L.block
      exact hc1.symm.trans hc2
    · show g % L.block / 32 = g' % L.block / 32
      simp only [warp] at hw hw'; omega
  have hl := elect_winner hX hel hel' hsw
  have hgg : g = g' := by
    have h1 := Nat.div_add_mod g L.block
    have h2 := Nat.div_add_mod g' L.block
    simp only [laneOf] at hl
    simp only [warp] at hw hw'
    have hc : g / L.block = g' / L.block := hc1.symm.trans hc2
    have : g % L.block = g' % L.block := by omega
    rw [← h1, ← h2, hc, this]
  subst hgg
  exact ⟨rfl, ht.ring.init_once hg he he' rfl rfl, by rw [hn1, hn2]⟩

/-- **A use of an object follows its initialization**: an event of a thread naming an object
of its CTA, other than an initialization, has the CTA's initialization of the object happen
before it. -/
theorem use_pub {g k : Nat} {e : Event} {l : Loc} (hg : g < L.threads) (he : At X g k e)
    (hm : namedMbar e.kind = some l) (hni : ∀ l' c, e.kind ≠ .mbInit l' c) :
    ∃ b : Mb, l = b.loc L (cta L g) ∧ ∃ y i pc, y < L.threads ∧
      At X y i ⟨pc, .mbInit l b.count⟩ ∧ baseCausality L X (y, i) (g, k) := by
  obtain ⟨b, rfl⟩ := ht.ring.own hg he hm
  obtain ⟨j, hjk, pc, cnt, hj⟩ := ht.ring.after_bar0 hg he hm hni
  obtain ⟨y, i, pc', hy, hyc, hi, hc⟩ := init_of_bar0 hp hX ht hg hj hjk (lt_len_of_at he) b
  refine ⟨b, rfl, y, i, pc', hy, hi, handoff0 hp hX ht hy hg hyc hc
    (lt_len_of_at he) (countP_take_pos (P := Execution.isBarId barStart) hj
      (by simp [Execution.isBarId]) hjk)⟩

omit hp in
/-- The event of a use of an object (`UsesMbar`) that is no initialization of it names the
object, and is no initialization of any object. -/
theorem named_of_uses {g k : Nat} {l : Loc} (hu : X.UsesMbar (g, k) l)
    (hn : ∀ c, ¬ X.MbInit (g, k) l c) : g < L.threads ∧ ∃ e, At X g k e ∧
      namedMbar e.kind = some l ∧ ∀ l' c, e.kind ≠ .mbInit l' c := by
  have key : ∀ {pc : Nat} {kd : Kind}, X.get (g, k) = some ⟨pc, kd⟩ → namedMbar kd = some l →
      (∀ l' c, kd ≠ .mbInit l' c) → g < L.threads ∧ ∃ e, At X g k e ∧
        namedMbar e.kind = some l ∧ ∀ l' c, e.kind ≠ .mbInit l' c :=
    fun he h1 h2 => ⟨Frame.lt_of_get hX he, _, he, h1, h2⟩
  rcases hu with ⟨tx, c, rel, sc, pc, he⟩ | ⟨s, ⟨pc, he⟩, hc⟩ | ⟨noinc, pc, he⟩ |
    ⟨s, r, ⟨pc, he⟩, ht'⟩ | ⟨pc, q, ok, acq, sc, he⟩ | ⟨pc, he⟩ | ⟨a, s, ⟨pc, he⟩, hm⟩ |
    ⟨s, tg, c, ⟨pc, he⟩, -⟩ | ⟨c, hi⟩
  · exact key he rfl nofun
  · have := ht.ring.copy_group (Frame.lt_of_get hX he) he rfl
    rw [hc] at this
    cases this
  · exact key he rfl nofun
  · obtain ⟨-, -, -, h1⟩ := ht.ring.commit (Frame.lt_of_get hX he) he rfl
    obtain rfl := h1 r l ht'
    exact key he rfl nofun
  · exact key he rfl nofun
  · exact (ht.ring.no_inval (Frame.lt_of_get hX he) he rfl).elim
  · subst hm
    exact key he rfl nofun
  · exact (ht.ring.no_clc (Frame.lt_of_get hX he) he rfl).elim
  · exact (hn c hi).elim

/-- **ERR-MBAR-UNINITIALIZED**: every use of an mbarrier has an initialization of its object
published to it, by the barrier-0 hand-off. -/
theorem noUninit : ¬ MbarUninit L X := by
  rintro ⟨⟨g, k⟩, l, hu, hn, hno⟩
  obtain ⟨hg, e, he, hm, hni⟩ := named_of_uses hX ht hu hn
  obtain ⟨b, -, y, j, pc, -, hj, hc⟩ := use_pub hp hX ht hg he hm hni
  exact hno ⟨_, _, ⟨pc, hj⟩, .inl hc⟩

omit hp in
/-- The issuing event of a record that is no initialization names the object. -/
theorem record_named {l : Loc} {r : MBarrier.Record AsyncCopy.Ref} (hr : r ∈ X.objects l)
    (hni : ∀ n, r.action ≠ .init n) : ∃ g k e, r.id.issuer = (g, k) ∧ g < L.threads ∧
      At X g k e ∧ namedMbar e.kind = some l ∧ ∀ l' c, e.kind ≠ .mbInit l' c := by
  have key : ∀ {g k pc : Nat} {kd : Kind}, r.id.issuer = (g, k) → X.get (g, k) = some ⟨pc, kd⟩ →
      namedMbar kd = some l → (∀ l' c, kd ≠ .mbInit l' c) → ∃ g k e, r.id.issuer = (g, k) ∧
        g < L.threads ∧ At X g k e ∧ namedMbar e.kind = some l ∧
          ∀ l' c, e.kind ≠ .mbInit l' c :=
    fun hi he h1 h2 => ⟨_, _, _, hi, Frame.lt_of_get hX he, he, h1, h2⟩
  cases AsyncCopy.record_source hX.tma.2.2.1 hr with
  | init _ _ ha => exact (hni _ ha).elim
  | inval _ he _ => exact (ht.ring.no_inval (Frame.lt_of_get hX he) he rfl).elim
  | arrive hid he _ => exact key (by rw [hid]; rfl) he rfl nofun
  | wait hid he _ => exact key (by rw [hid]; rfl) he rfl nofun
  | increment hid he _ => exact key (by rw [hid]; rfl) he rfl nofun
  | tensor hid he hm _ =>
    subst hm
    exact key (by rw [hid]; rfl) he rfl nofun
  | arriveOn hid he hm _ _ =>
    subst hm
    exact key (by rw [hid]; rfl) he rfl nofun
  | bulk _ he hc _ _ =>
    have := ht.ring.copy_group (Frame.lt_of_get hX he) he rfl
    rw [hc] at this
    cases this
  | commit hid he ht' _ =>
    obtain ⟨-, -, -, h1⟩ := ht.ring.commit (Frame.lt_of_get hX he) he rfl
    obtain rfl := h1 _ _ ht'
    exact key (by rw [hid]; rfl) he rfl nofun
  | clc _ he _ _ _ => exact (ht.ring.no_clc (Frame.lt_of_get hX he) he rfl).elim

/-- **Every object's first record is its fault-free initialization**, its only one. -/
theorem initFirst (b : Mb) (c : Nat) : PairTmaRing.InitFirst X (b.loc L c) b.count := by
  intro r hr
  -- an initialization event of the object
  have hex : ∃ g i pc, g < L.threads ∧ At X g i ⟨pc, .mbInit (b.loc L c) b.count⟩ := by
    by_cases hin : ∃ n, r.action = .init n
    · obtain ⟨n, hn⟩ := hin
      cases AsyncCopy.record_source hX.tma.2.2.1 hr with
      | init _ he _ =>
        have hg := Frame.lt_of_get hX he
        obtain ⟨-, -, b', -, hm, hcn⟩ := ht.ring.init hg he rfl
        obtain ⟨rfl, -⟩ := Mb.loc_inj hm
        subst hcn
        exact ⟨_, _, _, hg, he⟩
      | inval _ _ ha | arrive _ _ ha | wait _ _ ha | increment _ _ ha | tensor _ _ _ ha
      | arriveOn _ _ _ _ ha | bulk _ _ _ _ ha | commit _ _ _ ha | clc _ _ _ _ ha =>
        rw [hn] at ha; cases ha
    · push Not at hin
      obtain ⟨g, k, e, -, hg, he, hm, hni⟩ := record_named hX ht hr hin
      obtain ⟨b', hb, y, i, pc, hy, hi, -⟩ := use_pub hp hX ht hg he hm hni
      obtain ⟨rfl, -⟩ := Mb.loc_inj hb
      exact ⟨_, _, _, hy, hi⟩
  obtain ⟨g0, i0, pc0, hg0, h0⟩ := hex
  refine initFirst_of_published hX ⟨pc0, h0⟩ (Mb.count_valid b) (fun ⟨g, k⟩ pc n he => ?_)
    (fun s hs hni => ?_) r hr
  · obtain ⟨rfl, rfl, rfl⟩ := init_unique hX ht hg0 (Frame.lt_of_get hX he) h0 he
    exact ⟨rfl, rfl⟩
  · obtain ⟨g, k, e, hid, hg, he, hm, hni'⟩ := record_named hX ht hs hni
    obtain ⟨b', hb, y, i, pc, hy, hi, hcau⟩ := use_pub hp hX ht hg he hm hni'
    obtain ⟨rfl, -⟩ := Mb.loc_inj hb
    rw [hid]
    obtain ⟨rfl, rfl, -⟩ := init_unique hX ht hg0 hy h0 hi
    exact .inl hcau

omit hp in
/-- No object is invalidated. -/
theorem noInval (l : Loc) : MBarrier.NoInval (X.objects l) :=
  AsyncCopy.objects_noInval hX.tma.2.2.1 (fun ⟨_, _⟩ _ ⟨_, he⟩ =>
    ht.ring.no_inval (Frame.lt_of_get hX he) he rfl) l

/-- **The object a thread past its barrier 0 polls has a state**: its CTA's thread 0 has
initialized it, so its history is nonempty and starts with the initialization. -/
theorem state_exists {g j k pc : Nat} {cnt : Option Nat} (hg : g < L.threads)
    (hj : At X g j ⟨pc, .bar barStart cnt .sync⟩) (hjk : j < k) (hk : k < (X.tr g).length)
    (b : Mb) : ∃ before, MBarrier.stateBefore (X.objects (b.loc L (cta L g)))
      (X.objects (b.loc L (cta L g))).length = some before ∧ before.expected = b.count := by
  obtain ⟨y, i, pc', -, -, hi, -⟩ := init_of_bar0 hp hX ht hg hj hjk hk b
  obtain ⟨n, r, hr, -⟩ := PTX.init_record_of_consistent hX ⟨pc', hi⟩
  have hlen := (List.getElem?_eq_some_iff.mp hr).1
  exact V5.ring_state_after_init (X.objects_checked hX _) (noInval hX ht _)
    (fun r hr => by
      obtain ⟨r0, h0, ha, hf, -⟩ := initFirst hp hX ht b (cta L g) r hr
      exact ⟨r0, h0, ha, hf⟩) (List.mem_of_getElem? hr) (by omega) le_rfl

end

/-! ## The makers of an object -/

/-- Thread `y` has won a full-mask election. -/
@[expose] def Won (X : Execution) (L : Launch) (y : Nat) : Prop :=
  ∃ j pc inst, At X y j ⟨pc, .elect 4294967295 inst (lane L y)⟩

/-- The producers of an object are those of a warp. -/
theorem producer_warp {b : Mb} {y y' : Nat} (hw : warp L y' = warp L y) :
    b.Producer L y' ↔ b.Producer L y := by
  cases b <;> simp [Mb.Producer, Mb.Arriver, Mb.Committer, Mb.ArriverOn, IsSoft, IsCorr, IsMma,
    IsEpi, IsLd, softStage, hw]

/-- A producer of an object that is neither elected nor `biasEmpty` is a maker. -/
theorem maker_plain {b : Mb} {y : Nat} (he : b.elected = false) (hb : ∀ st, b ≠ .biasEmpty st)
    (hp : b.Producer L y) : b.Maker L X y :=
  ⟨hp, fun st h => (hb st h).elim, fun h => by rw [he] at h; cases h⟩

/-- Lane 0 of a producer warp of a `biasEmpty` object is a maker. -/
theorem maker_lane0 {st : Fin 2} {y : Nat} (hp : (Mb.biasEmpty st).Producer L y)
    (hl : lane L y = 0) : (Mb.biasEmpty st).Maker L X y :=
  ⟨hp, fun _ _ => hl, fun h => by cases h⟩

/-- A producer of an elected object that has won a full-mask election is a maker. -/
theorem maker_of_won (hX : Consistent L kernel Assumptions.all m X) {b : Mb} {y : Nat}
    (he : b.elected = true) (hp : b.Producer L y) (hw : Won X L y) : b.Maker L X y := by
  obtain ⟨j, pc, inst, hj⟩ := hw
  refine ⟨hp, fun st h => (by subst h; cases he), fun _ j' pc' inst' ld h' => ?_⟩
  exact (elect_leader hX hj h' (show SameWarp L y y from ⟨⟨Frame.lt_of_get hX hj,
    Frame.lt_of_get hX hj, rfl⟩, rfl⟩)).symm

/-- A thread that has made no full-mask election is a maker of every elected object it
produces. -/
theorem maker_of_noElect {b : Mb} {y : Nat} (he : b.elected = true) (hp : b.Producer L y)
    (hn : ∀ j pc inst ld, X.get (y, j) ≠ some ⟨pc, .elect 4294967295 inst ld⟩) :
    b.Maker L X y :=
  ⟨hp, fun st h => (by subst h; cases he), fun _ j pc inst ld h => (hn j pc inst ld h).elim⟩

/-- An event of a thread's trace is one of its events. -/
theorem at_of_mem {y : Nat} {e : Event} (h : e ∈ X.tr y) : ∃ k, At X y k e := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp h
  exact ⟨k, hk⟩

/-- **A thread that makes no arrival, commit or arrive-on on an object has produced nothing.** -/
theorem produced_zero_of {b : Mb} {y : Nat}
    (harr : ∀ k pc l tx c rel sc, At X y k ⟨pc, .arrive l tx c rel sc⟩ →
      l ≠ b.loc L (cta L y))
    (hcom : ∀ k pc (sp : TcCommit.Spec), At X y k ⟨pc, .tc (.commit sp)⟩ →
      sp.mbar ≠ b.loc L (cta L y))
    (hon : ∀ k pc l noinc, At X y k ⟨pc, .asyncArrive l noinc⟩ → l ≠ b.loc L (cta L y)) :
    b.produced L X y = 0 := by
  have h1 : arrs L X y (X.tr y).length b = 0 := by
    simp only [arrs, pre, List.take_length, arrivals]
    refine List.countP_eq_zero.mpr fun e hmem hc => ?_
    obtain ⟨k, hk⟩ := at_of_mem hmem
    obtain ⟨pc, kd⟩ := e
    cases kd <;> simp [arrivesOn, sourceArrive] at hc
    exact harr k _ _ _ _ _ _ hk hc
  have h2 : commits L X y (X.tr y).length b = 0 := by
    simp only [commits, pre, List.take_length]
    refine List.countP_eq_zero.mpr fun e hmem hc => ?_
    obtain ⟨k, hk⟩ := at_of_mem hmem
    obtain ⟨pc, kd⟩ := e
    cases kd <;> simp [V5.Domain.commitsTo] at hc
    rename_i kk
    cases kk <;> simp at hc
    exact hcom k _ _ hk hc
  have h3 : arriveOns L X y (X.tr y).length b = 0 := by
    simp only [arriveOns, pre, List.take_length]
    refine List.countP_eq_zero.mpr fun e hmem hc => ?_
    obtain ⟨k, hk⟩ := at_of_mem hmem
    obtain ⟨pc, kd⟩ := e
    cases kd <;> simp [MbarRing.arriveOnTo] at hc
    rename_i l noinc
    cases noinc <;> simp at hc
    exact hon k _ _ _ hk hc
  have h4 : b.arrUses L X y ≤ arrs L X y (X.tr y).length b := by
    unfold Mb.arrUses
    split <;> omega
  simp only [Mb.produced]
  omega

/-- **A thread that has won no full-mask election has produced nothing on an elected object.** -/
theorem produced_zero (ht : ThreadFacts L X) {b : Mb} {y : Nat} (hy : y < L.threads)
    (he : b.elected = true) (hn : ¬ Won X L y) : b.produced L X y = 0 := by
  have key : ∀ k e, At X y k e → namedMbar e.kind = some (b.loc L (cta L y)) →
      (∀ par ok acq sc, e.kind ≠ .wait (b.loc L (cta L y)) par ok acq sc) → False := by
    intro k e hk hm hw
    obtain ⟨j, -, pc, inst, hj⟩ := ht.ring.elected hy hk hm rfl he hw
    exact hn ⟨j, pc, inst, hj⟩
  refine produced_zero_of (fun k pc l tx c rel sc hk hl => ?_) (fun k pc sp hk hl => ?_)
    (fun k pc l noinc hk hl => ?_)
  · subst hl; exact key k _ hk rfl nofun
  · exact key k _ hk (by simp [namedMbar, hl]) nofun
  · subst hl; exact key k _ hk rfl nofun

/-- The thread of `y`'s warp at lane `ld`. -/
@[expose] def mate (L : Launch) (y ld : Nat) : Nat := y - lane L y + ld

theorem mate_facts (hp : Pre p L m) {y ld : Nat} (hy : y < L.threads) (hld : ld < 32) :
    mate L y ld < L.threads ∧ cta L (mate L y ld) = cta L y ∧
      warp L (mate L y ld) = warp L y ∧ lane L (mate L y ld) = ld := by
  have hb := hp.block
  have hd := Nat.div_add_mod' y L.block
  have hm := Nat.mod_lt y (show 0 < L.block by omega)
  have hd2 := Nat.div_add_mod (y % L.block) 32
  have hm2 := Nat.mod_lt (y % L.block) (show 0 < 32 by omega)
  have h1 : y / L.block < L.grid := (Nat.div_lt_iff_lt_mul (by omega)).2 hy
  have h2 := Nat.mul_le_mul_right L.block (Nat.succ_le_of_lt h1)
  rw [Nat.succ_mul] at h2
  simp only [Launch.threads] at hy ⊢
  -- `mate = c * B + 32 w + ld`
  have hy' : mate L y ld = y / L.block * L.block + (32 * (y % L.block / 32) + ld) := by
    simp only [mate, lane]
    omega
  have hlt : 32 * (y % L.block / 32) + ld < L.block := by omega
  refine ⟨by rw [hy']; nlinarith, ?_, ?_, ?_⟩
  · simp only [cta, hy']
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt, Nat.add_zero]
  · simp only [warp, hy']
    rw [Nat.mul_comm (y / L.block), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    omega
  · simp only [lane, hy']
    rw [Nat.mul_comm (y / L.block), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    omega

/-- **A short producer gives a short maker**: when the producer is no maker, the makers of its
warp have produced nothing, and the warp has a maker (its election leader's lane, lane 0 for
`biasEmpty`, or the producer itself). -/
theorem short_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {g y : Nat} {b : Mb} (hy : y < L.threads) (hc : cta L y = cta L g)
    (hpy : b.Producer L y)
    (hm : b.Maker L X y ∨ ∀ y', y' < L.threads → cta L y' = cta L y →
      warp L y' = warp L y → b.Maker L X y' → b.produced L X y' = 0)
    (hlt : b.produced L X y < b.need (polls L X g (X.tr g).length b)) : Short L X g b := by
  rcases hm with hm | hn
  · exact .inr ⟨y, hy, hc, hm, hlt⟩
  have hmk : ∃ y', y' < L.threads ∧ cta L y' = cta L y ∧ warp L y' = warp L y ∧
      b.Maker L X y' := by
    by_cases he : b.elected = true
    · by_cases hE : ∃ j pc inst ld, X.get (y, j) = some ⟨pc, .elect 4294967295 inst ld⟩
      · obtain ⟨j, pc, inst, ld, hj⟩ := hE
        have hld : ld < 32 := (hX.elect.1 (y, j) pc _ inst ld hj).2.2.1
        obtain ⟨hlt', hc', hw', hl'⟩ := mate_facts hp hy hld
        refine ⟨_, hlt', hc', hw', (producer_warp hw').2 hpy, fun st h => (by subst h; cases he),
          fun _ j' pc' inst' ld' h' => ?_⟩
        rw [hl']
        have hsw : SameWarp L (y, j).1 (mate L y ld, j').1 := ⟨⟨hy, hlt', by
          simp only [cta] at hc'; exact hc'.symm⟩, by simp only [warp] at hw'; exact hw'.symm⟩
        exact (elect_leader hX hj h' hsw).symm
      · push Not at hE
        exact ⟨y, hy, rfl, rfl, maker_of_noElect he hpy hE⟩
    · by_cases hb : ∃ st, b = .biasEmpty st
      · obtain ⟨st, rfl⟩ := hb
        obtain ⟨hlt', hc', hw', hl'⟩ := mate_facts hp hy (show 0 < 32 by decide)
        exact ⟨_, hlt', hc', hw', maker_lane0 ((producer_warp hw').2 hpy) hl'⟩
      · push Not at hb
        exact ⟨y, hy, rfl, rfl, maker_plain (by simpa using he) hb hpy⟩
  obtain ⟨y', hy', hc', hw', hmk'⟩ := hmk
  refine .inr ⟨y', hy', hc'.trans hc, hmk', ?_⟩
  rw [hn y' hy' hc' hw' hmk']
  omega

end
end PTX.Kernels.TmlFa4Fwd.Proof.Protocol

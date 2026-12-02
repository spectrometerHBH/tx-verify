-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.TmlFa4Fwd.Proof.Protocol.Mbar
public import Lemmas.Protocol.NotifyBlocker
public import Lemmas.Protocol.UnitReachBlocker
public import Lemmas.Protocol.GatedFaults
public import Lemmas.Kernel.ElectSource
public import Lemmas.Protocol.ReachJoint
public import Lemmas.Protocol.UnitNotifyWait
public import Lemmas.Exec.Order.ElectOrdinal
public import Lemmas.Protocol.NamedBarArrive

public section

/-! # The Tensor Memory rings: S-full, P-full, second P and O-full

Per CTA and stage `st`:

* **S-full** (`sFull st`, count 1) and **O-full** (`oFull st`, count 1) are commit objects of the
  one MMA lane that commits (`commitLane`, the winner of the warp's elections):
  `MbarRing.Notify.Obj` (`sObj`, `oObj`).
* **P-full** (`pFull st`, count 256) is a unit object of the stage's 128 softmax lanes and the 128
  correction lanes (`pProd`), **second P** (`p2Full st`, count 4) one of the stage's four
  softmax warps' elected lanes (`p2Prod`): `MbarRing.Unit.Obj` (`pObj`, `p2Obj`).

The O-full object takes one commit, so it is fault-free and its shortfall holds from the thread
facts alone (`faultFree_oFull`, `shortfall_oFull`). The other three are reused every round; their
fault freedom and their phase bound need the reuse paths of the rounds (`TmemReach`: the dependency
paths from each poll to the next use's productions, and the gates of `GatedFaults`), proved by one
induction along the dependency order (`RingsTmem.reach_all`, `tmemReach`) from the route facts of
the MMA, softmax and correction lanes (with `SchedFacts.elect_full`,
`CorrFacts.sync_not_final` and `CorrFacts.o_final`) and the canonical spin of the polls
(`SpinAll`). Given those, the shortfall follows from the
library blockers (`Notify.Obj.blocker`, `Unit.Obj.reach_short`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Protocol
open PTX PTX.V5 PTX.V5.Domain PTX.MbarRing Iface

noncomputable section

namespace RingsTmem

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ## Counting helpers -/

/-- A count over a thread's trace is zero when no event of it counts. -/
theorem countP_tr_zero {P : Event → Bool} {y : Nat} (h : ∀ k e, At X y k e → P e = false) :
    (X.tr y).countP P = 0 := by
  rw [List.countP_eq_zero]
  intro e he
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp he
  simp [h k e hk]

theorem pre_length (g : Nat) : pre X g (X.tr g).length = X.tr g := List.take_length

/-! ## The committing lane -/

/-- The MMA lane of CTA `c` that commits (lane 0 of warp 12 if none does). -/
@[expose] def commitLane (L : Launch) (X : Execution) (c : Nat) : Nat :=
  open Classical in
  if h : ∃ g k e sp, g < L.threads ∧ cta L g = c ∧ At X g k e ∧ e.kind = .tc (.commit sp) then
    h.choose else c * L.block + 384

/-- The producers of stage `st`'s P-full object of CTA `c`: the stage's 128 softmax lanes
(`a < 128`), then the 128 correction lanes. -/
@[expose] def pProd (L : Launch) (c st : Nat) (a : Fin 256) : Nat :=
  c * L.block + if a.val < 128 then 128 * st + a.val else 128 + a.val

/-- The producer of stage `st`'s second P object of CTA `c` in softmax warp `4 st + w`: the lane
of the warp that arrives (lane 0 if none does). -/
@[expose] def p2Prod (L : Launch) (X : Execution) (c : Nat) (st : Fin 2) (w : Fin 4) : Nat :=
  open Classical in
  if h : ∃ g k e, g < L.threads ∧ cta L g = c ∧ warp L g = 4 * st.val + w.val ∧ At X g k e ∧
      ∃ tx cn rel sc, e.kind = .arrive ((Mb.p2Full st).loc L c) tx cn rel sc then h.choose
  else c * L.block + 32 * (4 * st.val + w.val)

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
include hp hX ht

omit hp hX in
/-- A committing thread is an MMA lane of the CTA of the object, which won an election. -/
theorem commit_info {g k e} {sp : TcCommit.Spec} (hg : g < L.threads) (he : At X g k e)
    (hk : e.kind = .tc (.commit sp)) :
    ∃ b : Mb, sp.mbar = b.loc L (cta L g) ∧ b.Committer L g ∧ IsMma L g ∧
      ∃ j < k, ∃ pc inst, At X g j ⟨pc, .elect 4294967295 inst (lane L g)⟩ := by
  obtain ⟨b, hb, hc, -⟩ := ht.ring.commit hg he hk
  have hmma : IsMma L g := by cases b <;> simp_all [Mb.Committer]
  have hel : b.elected = true := by cases b <;> simp_all [Mb.Committer, Mb.elected]
  obtain ⟨j, hj, pc, inst, hj'⟩ := ht.ring.elected hg he (by rw [hk]; rfl) hb hel
    (by intro par ok acq sc h; rw [hk] at h; cases h)
  exact ⟨b, hb, hc, hmma, j, hj, pc, inst, hj'⟩

omit hp in
/-- **Two committing threads of one CTA are one.** -/
theorem commit_eq {g g' k k' e e'} {sp sp' : TcCommit.Spec} (hg : g < L.threads)
    (hg' : g' < L.threads) (hc : cta L g = cta L g') (he : At X g k e)
    (hk : e.kind = .tc (.commit sp)) (he' : At X g' k' e') (hk' : e'.kind = .tc (.commit sp')) :
    g = g' := by
  obtain ⟨-, -, -, hm, j, -, pc, inst, hj⟩ := commit_info ht hg he hk
  obtain ⟨-, -, -, hm', j', -, pc', inst', hj'⟩ := commit_info ht hg' he' hk'
  have hw : SameWarp L g g' := by
    refine ⟨⟨hg, hg', hc⟩, ?_⟩
    simp only [IsMma, warp] at hm hm'
    omega
  have hl := elect_leader hX (e := (g, j)) (f := (g', j')) hj hj' hw
  simp only [lane] at hl
  obtain ⟨⟨-, -, hcc⟩, hww⟩ := hw
  have h1 := Nat.div_add_mod g L.block
  have h2 := Nat.div_add_mod g' L.block
  have h3 := Nat.div_add_mod (g % L.block) 32
  have h4 := Nat.div_add_mod (g' % L.block) 32
  rw [hcc] at h1
  rw [hww] at h3
  omega

omit hp in
/-- **Every commit of a CTA is its committing lane's.** -/
theorem commit_lane {g k e} {sp : TcCommit.Spec} (hg : g < L.threads) (he : At X g k e)
    (hk : e.kind = .tc (.commit sp)) : g = commitLane L X (cta L g) := by
  have hex : ∃ g' k e sp, g' < L.threads ∧ cta L g' = cta L g ∧ At X g' k e ∧
      e.kind = .tc (.commit sp) := ⟨g, k, e, sp, hg, rfl, he, hk⟩
  unfold commitLane
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨k', e', sp', hg', hc', he', hk'⟩ := hex.choose_spec
  exact commit_eq hX ht hg hg' hc'.symm he hk he' hk'

omit hp hX in
/-- An event of a thread naming an object of CTA `c` is a thread of `c`. -/
theorem named_cta {g k e} {b : Mb} {c : Nat} (hg : g < L.threads) (he : At X g k e)
    (hm : namedMbar e.kind = some (b.loc L c)) : cta L g = c := by
  obtain ⟨b', hb'⟩ := ht.ring.own hg he hm
  exact (Mb.loc_inj hb').2.symm

omit hp in
/-- **A successful poll of object `b` of CTA `c`** is a poller's of `c`, with the parity of its
earlier successful polls plus the offset. -/
theorem wait_of {h k pc par : Nat} {acq : Bool} {sc : MbarScope} {b : Mb} {c : Nat}
    (he : X.get (h, k) = some ⟨pc, .wait (b.loc L c) par true acq sc⟩) :
    h < L.threads ∧ cta L h = c ∧ b.Poller L h ∧
      par % 2 = (okPolls (b.loc L c) ((X.tr h).take k) + b.pollOffset) % 2 := by
  have hh := Frame.lt_of_get hX he
  have hc := named_cta ht hh he rfl
  subst hc
  obtain ⟨h1, -, h3⟩ := ht.ring.wait hh he rfl
  exact ⟨hh, rfl, h1, h3⟩

omit hp in
/-- A commit targeting object `b` of CTA `c` is the committing lane's, naming that object. -/
theorem commit_target {i : EvId} {pc : Nat} {sp : TcCommit.Spec} {r : Fin 16} {b : Mb} {c : Nat}
    (he : X.get i = some ⟨pc, .tc (.commit sp)⟩) (htg : TcCommit.target sp r = some (b.loc L c)) :
    i.1 = commitLane L X c ∧ sp.mbar = b.loc L c := by
  obtain ⟨g, k⟩ := i
  have hg := Frame.lt_of_get hX he
  obtain ⟨b', hb', -, h4⟩ := ht.ring.commit hg he rfl
  have hm := h4 r _ htg
  rw [← hm] at hb'
  have hc := (Mb.loc_inj hb').2
  subst hc
  exact ⟨commit_lane hX ht hg he rfl, hm.symm⟩

omit hX in
theorem commitLane_spec {c : Nat} (hc : c < L.grid) :
    commitLane L X c < L.threads ∧ cta L (commitLane L X c) = c ∧
      IsMma L (commitLane L X c) := by
  have hb : L.block = 512 := hp.block
  unfold commitLane
  split
  · rename_i hex
    obtain ⟨k, e, sp, hg, hcta, he, hk⟩ := hex.choose_spec
    obtain ⟨-, -, -, hm, -⟩ := commit_info ht hg he hk
    exact ⟨hg, hcta, hm⟩
  · refine ⟨?_, ?_, ?_⟩
    · have := Nat.mul_le_mul_right L.block (Nat.succ_le_of_lt hc)
      simp only [Launch.threads]
      rw [Nat.succ_mul] at this
      omega
    · simp only [cta, hb]; omega
    · simp only [IsMma, warp, hb]; omega

/-- **A commit object**: an object that no thread arrives, copies or arrives-on is completed by
its CTA's committing lane's commits. -/
theorem notifyObj (b : Mb) (hA : ∀ g, ¬ b.Arriver L g) (hC : ∀ g, ¬ b.Copier L g)
    (hO : ∀ g, ¬ b.ArriverOn L g) (hδ : b.pollOffset ≤ 1) (hcnt : b.count = 1)
    (c : Nat) :
    Notify.Obj X (b.loc L c) (commitLane L X c) (b.loc L c) b.pollOffset := by
  refine Notify.Obj.of_commits hX ?_ (fun {h i pc tx cnt rel sc} he => ?_)
    (fun {i pc a sp} he hm => ?_) (fun {i pc s} he hc => ?_) (fun {i pc m' noinc} he hm => ?_)
    (fun {i pc sp tg} he => ht.ring.no_clc (Frame.lt_of_get hX he) he rfl)
    (fun {i pc m'} he => ht.ring.no_inval (Frame.lt_of_get hX he) he rfl)
    (fun {i pc sp r} he htg => commit_target hX ht he htg)
    (fun {h k pc par acq sc} he => (wait_of hX ht he).2.2.2) hδ
  · have := initFirst hp hX ht b c
    rwa [hcnt] at this
  · have hh := Frame.lt_of_get hX he
    have hc := named_cta ht hh he rfl
    subst hc
    exact hA h (ht.ring.arrive hh he rfl).1
  · obtain ⟨g, k⟩ := i
    have hg := Frame.lt_of_get hX he
    obtain ⟨b', hb', hcp⟩ := ht.ring.issue hg he rfl
    rw [hm] at hb'
    obtain ⟨rfl, -⟩ := Mb.loc_inj hb'
    exact hC g hcp
  · rw [ht.ring.copy_group (Frame.lt_of_get hX he) he rfl] at hc
    cases hc
  · obtain ⟨g, k⟩ := i
    have hg := Frame.lt_of_get hX he
    obtain ⟨-, b', hb', hao⟩ := ht.ring.arriveOn hg he rfl
    rw [hm] at hb'
    obtain ⟨rfl, -⟩ := Mb.loc_inj hb'
    exact hO g hao

/-! ## Productions that do not happen -/

omit hp hX in
/-- A thread makes no arrivals on an object it does not arrive on. -/
theorem arrivals_zero {b : Mb} (hA : ∀ g, ¬ b.Arriver L g) {y c : Nat} (hy : y < L.threads) :
    arrivals (b.loc L c) (X.tr y) = 0 := by
  refine countP_tr_zero fun k e he => Bool.eq_false_iff.mpr fun hP => ?_
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp [arrivesOn, sourceArrive] at hP
  subst hP
  have hc := named_cta ht hy he rfl
  subst hc
  exact hA y (ht.ring.arrive hy he rfl).1

omit hp hX in
/-- A thread makes no arrive-ons on an object it does not arrive-on. -/
theorem arriveOns_zero {b : Mb} (hO : ∀ g, ¬ b.ArriverOn L g) {y c : Nat} (hy : y < L.threads) :
    (X.tr y).countP (arriveOnTo (b.loc L c)) = 0 := by
  refine countP_tr_zero fun k e he => Bool.eq_false_iff.mpr fun hP => ?_
  obtain ⟨pc, kd⟩ := e
  cases kd with
  | asyncArrive l noinc =>
    cases noinc <;> simp [arriveOnTo] at hP
    subst hP
    obtain ⟨-, b', hb', hao⟩ := ht.ring.arriveOn hy he rfl
    obtain ⟨rfl, -⟩ := Mb.loc_inj hb'
    exact hO y hao
  | _ => simp [arriveOnTo] at hP

omit hp hX in
/-- A thread makes no commits to an object it does not commit to. -/
theorem commits_zero {b : Mb} (hC : ∀ g, ¬ b.Committer L g) {y c : Nat} (hy : y < L.threads) :
    (X.tr y).countP (commitsTo (b.loc L c)) = 0 := by
  refine countP_tr_zero fun k e he => Bool.eq_false_iff.mpr fun hP => ?_
  obtain ⟨sp, hk, hm⟩ := Notify.commit_of_commitsTo hP
  obtain ⟨b', hb', hc, -⟩ := ht.ring.commit hy he hk
  rw [hm] at hb'
  obtain ⟨rfl, -⟩ := Mb.loc_inj hb'
  exact hC y hc

omit hp hX in
/-- What a committer of a commit object has produced: its commits. -/
theorem produced_commits {b : Mb} (hA : ∀ g, ¬ b.Arriver L g) (hO : ∀ g, ¬ b.ArriverOn L g)
    (hcp : b.copiesPerArrive = 0) {y : Nat} (hy : y < L.threads) :
    b.produced L X y = (X.tr y).countP (commitsTo (b.loc L (cta L y))) := by
  simp only [Mb.produced, Mb.arrUses, hcp, ite_true, arrs, Iface.commits, Iface.arriveOns,
    pre_length, arrivals_zero ht hA hy, arriveOns_zero ht hO hy, Nat.zero_add, Nat.add_zero]

omit hp hX in
/-- What an arriver of a unit object has produced: its arrivals. -/
theorem produced_arrivals {b : Mb} (hC : ∀ g, ¬ b.Committer L g) (hO : ∀ g, ¬ b.ArriverOn L g)
    (hcp : b.copiesPerArrive = 0) {y : Nat} (hy : y < L.threads) :
    b.produced L X y = arrivals (b.loc L (cta L y)) (X.tr y) := by
  simp only [Mb.produced, Mb.arrUses, hcp, ite_true, arrs, Iface.commits, Iface.arriveOns,
    pre_length, commits_zero ht hC hy, arriveOns_zero ht hO hy, Nat.add_zero]

/-! ## Commit objects: the shortfall -/

omit hp hX in
/-- A thread that makes no arrival, arrive-on or commit on `b` of the kinds `b` has none of has
produced nothing on `b`, when it makes no commit on `b`. -/
theorem produced_zero_noCommit {b : Mb} (hA : ∀ g, ¬ b.Arriver L g)
    (hO : ∀ g, ¬ b.ArriverOn L g) {y : Nat} (hy : y < L.threads)
    (hcom : ∀ k pc (sp : TcCommit.Spec), At X y k ⟨pc, .tc (.commit sp)⟩ →
      sp.mbar ≠ b.loc L (cta L y)) : b.produced L X y = 0 := by
  refine produced_zero_of (fun k pc l tx c rel sc hk hl => ?_) hcom (fun k pc l noinc hk hl => ?_)
  · subst hl; exact hA y (ht.ring.arrive hy hk rfl).1
  · subst hl
    obtain ⟨-, b', hb', hO'⟩ := ht.ring.arriveOn hy hk rfl
    obtain ⟨rfl, -⟩ := Mb.loc_inj hb'
    exact hO y hO'

/-- **The committing lane of a CTA is a maker** of an elected commit object, or no thread of the
CTA has committed, so the CTA's makers have produced nothing. -/
theorem commitLane_maker {b : Mb} (he : b.elected = true) (hA : ∀ g, ¬ b.Arriver L g)
    (hO : ∀ g, ¬ b.ArriverOn L g) (hC : ∀ g, b.Committer L g ↔ IsMma L g) {c : Nat}
    (hcg : c < L.grid) :
    b.Maker L X (commitLane L X c) ∨ ∀ y', y' < L.threads → cta L y' = cta L (commitLane L X c) →
      warp L y' = warp L (commitLane L X c) → b.Maker L X y' → b.produced L X y' = 0 := by
  obtain ⟨hcl, hcc, hcm⟩ := commitLane_spec hp ht (X := X) hcg
  by_cases hex : ∃ g k e sp, g < L.threads ∧ cta L g = c ∧ At X g k e ∧
      e.kind = .tc (.commit sp)
  · have hs : commitLane L X c = hex.choose := by
      unfold commitLane
      rw [dite_eq_left_of_eq_true (eq_true hex)]
    obtain ⟨k, e, sp, hg, -, he', hk⟩ := hex.choose_spec
    obtain ⟨-, -, -, -, j, -, pc, inst, hj⟩ := commit_info ht hg he' hk
    rw [← hs] at hj
    exact .inl (maker_of_won hX he (.inr (.inl ((hC _).2 hcm))) ⟨j, pc, inst, hj⟩)
  · refine .inr fun y' hy' hc' _ _ => produced_zero_noCommit ht hA hO hy' ?_
    intro k pc sp hk _
    exact hex ⟨y', k, _, sp, hy', hc'.trans hcc, hk, rfl⟩

omit hp hX ht in
theorem obl_commit (h : ¬ ∀ i s rank m', X.Commit i s → TcCommit.target s rank = some m' →
    rank ∈ X.tcNotified i) : ∃ o, V5.Progress.AsyncObl o ∧ PTX.Descent.Obl L X o :=
  ⟨.commit, .inl rfl, h⟩

/-- **The shortfall of a commit object**, from its reuse paths as the waiter polls it and its
fault freedom: the object is one phase short, so its committing lane has committed no more than
the waiter's polls, or a commit's notification is undelivered. -/
theorem notify_short (b : Mb) (he : b.elected = true)
    (hA : ∀ g, ¬ b.Arriver L g) (hC : ∀ g, b.Committer L g ↔ IsMma L g)
    (hO : ∀ g, ¬ b.ArriverOn L g) (hCp : ∀ g, ¬ b.Copier L g) (hcp : b.copiesPerArrive = 0)
    (hδ : b.pollOffset = 0) (hcnt : b.count = 1) {g : Nat} (hg : g < L.threads)
    (hR : Notify.Reach L kernel Assumptions.all X (b.loc L (cta L g))
      (commitLane L X (cta L g)) (b.loc L (cta L g)) 0 g)
    (hff : ∀ r ∈ X.objects (b.loc L (cta L g)), r.fault = none) {before : MBarrier.State}
    (hst : MBarrier.stateBefore (X.objects (b.loc L (cta L g)))
      (X.objects (b.loc L (cta L g))).length = some before)
    (hph : before.phase % 2 = (polls L X g (X.tr g).length b + b.pollOffset) % 2) :
    Short L X g b := by
  have O := notifyObj hp hX ht b hA hCp hO (by omega) hcnt (cta L g)
  rw [hδ] at O
  have hcg : cta L g < L.grid := by
    have hb : 0 < L.block := by rw [hp.block]; decide
    exact (Nat.div_lt_iff_lt_mul hb).2 hg
  obtain ⟨hcl, hcc, hcm⟩ := commitLane_spec hp ht (X := X) hcg
  have htgt : ∀ {i pc : Nat} {sp : TcCommit.Spec},
      X.get (commitLane L X (cta L g), i) = some ⟨pc, .tc (.commit sp)⟩ →
      sp.mbar = b.loc L (cta L g) → ∃ rank, TcCommit.target sp rank = some (b.loc L (cta L g)) :=
    fun he hm => by
      obtain ⟨r, hr⟩ := ht.ring.commit_self hcl he rfl
      exact ⟨r, hm ▸ hr⟩
  simp only [polls, pre_length, hδ, Nat.add_zero] at hph
  obtain ⟨hle, hor⟩ := O.blocker hX hR hff htgt hst (by simpa using hph) (Nat.zero_le _)
  rcases hor with hc | hc
  · refine short_of hp hX hcl hcc (.inr (.inl ((hC _).2 hcm)))
      (commitLane_maker hp hX ht he hA hO hC hcg) ?_
    rw [produced_commits ht hA hO hcp hcl, hcc]
    simp only [Mb.need, polls, pre_length, hδ]
    omega
  · exact .inl (obl_commit hc)

omit hp hX in
/-- A commit naming object `b` of CTA `c` is a thread of `c`. -/
theorem commit_cta {g i pc : Nat} {sp : TcCommit.Spec} {b : Mb} {c : Nat}
    (he : X.get (g, i) = some ⟨pc, .tc (.commit sp)⟩) (hg : g < L.threads)
    (hm : sp.mbar = b.loc L c) : cta L g = c := by
  obtain ⟨b', hb', -⟩ := ht.ring.commit hg he rfl
  rw [hm] at hb'
  exact (Mb.loc_inj hb').2.symm

/-! ## O-full: one commit -/

/-- Stage `st`'s O-full object of CTA `c` is a commit object. -/
theorem oObj (st : Fin 2) (c : Nat) :
    Notify.Obj X ((Mb.oFull st).loc L c) (commitLane L X c) ((Mb.oFull st).loc L c) 0 :=
  notifyObj hp hX ht (.oFull st) (fun _ h => h) (fun _ h => h) (fun _ h => h)
    (by simp [Mb.pollOffset]) rfl c

omit hp in
/-- An O-full commit has no earlier one. -/
theorem o_first {g i pc : Nat} {sp : TcCommit.Spec} {st : Fin 2} {c : Nat}
    (he : X.get (g, i) = some ⟨pc, .tc (.commit sp)⟩)
    (hm : sp.mbar = (Mb.oFull st).loc L c) :
    ((X.tr g).take i).countP (commitsTo ((Mb.oFull st).loc L c)) = 0 := by
  have hg := Frame.lt_of_get hX he
  have hc := commit_cta ht he hg hm
  subst hc
  exact (ht.mma.o_commit hg he rfl hm).1

/-- The reuse paths of an O-full object are vacuous: its one notification is of use 0. -/
theorem oReach (st : Fin 2) (c h : Nat) :
    Notify.Reach L kernel Assumptions.all X ((Mb.oFull st).loc L c) (commitLane L X c)
      ((Mb.oFull st).loc L c) 0 h := by
  intro x hx' j hj
  obtain ⟨-, pc, sp, he, hm, -, hcnt⟩ := (oObj hp hX ht st c).S_rec hx'
  rw [o_first hX ht he hm] at hcnt
  omega

/-! ## Elected producers -/

omit hp ht in
/-- **Two threads of one warp that each won a full-mask election are one.** -/
theorem elected_eq {g g' j j' pc pc' inst inst' : Nat} (hg : g < L.threads)
    (hg' : g' < L.threads) (hc : cta L g = cta L g') (hw : warp L g = warp L g')
    (hj : At X g j ⟨pc, .elect 4294967295 inst (lane L g)⟩)
    (hj' : At X g' j' ⟨pc', .elect 4294967295 inst' (lane L g')⟩) : g = g' := by
  have hsw : SameWarp L g g' := ⟨⟨hg, hg', hc⟩, hw⟩
  have hl := elect_leader hX (e := (g, j)) (f := (g', j')) hj hj' hsw
  simp only [lane] at hl
  simp only [cta, warp] at hc hw
  have h1 := Nat.div_add_mod g L.block
  have h2 := Nat.div_add_mod g' L.block
  have h3 := Nat.div_add_mod (g % L.block) 32
  have h4 := Nat.div_add_mod (g' % L.block) 32
  rw [hc] at h1
  rw [hw] at h3
  omega

/-! ## Unit objects -/

/-- **A unit object**: an object whose records besides its initialization and polls are the unit
arrivals of the producers `prod`. -/
theorem unitObj (b : Mb) {N : Nat} (prod : Fin N → Nat) (hN : 0 < N)
    (hinj : Function.Injective prod) (hcount : b.count = N) (hδ : b.pollOffset ≤ 1)
    (hC : ∀ g, ¬ b.Committer L g) (hCp : ∀ g, ¬ b.Copier L g) (hO : ∀ g, ¬ b.ArriverOn L g)
    (htx : b.txBytes = 0) (c : Nat)
    (hprod : ∀ {g k e tx cn rel sc}, g < L.threads → cta L g = c → At X g k e →
      e.kind = .arrive (b.loc L c) tx cn rel sc → ∃ a, g = prod a) :
    Unit.Obj X (b.loc L c) N prod b.pollOffset where
  pos := hN
  inj := hinj
  init := by rw [← hcount]; exact initFirst hp hX ht b c
  noInval := noInval hX ht _
  parity he := (wait_of hX ht he).2.2.2
  δ_le := hδ
  src r hr := by
    cases AsyncCopy.record_source hX.tma.2.2.1 hr with
    | init _ _ ha => exact .init ha
    | inval _ he _ => exact (ht.ring.no_inval (Frame.lt_of_get hX he) he rfl).elim
    | wait hid he ha => exact .poll hid he ha
    | @arrive g j pc tx cn rel sc hid he ha =>
      have hg := Frame.lt_of_get hX he
      have hc := named_cta ht hg he rfl
      obtain ⟨a, rfl⟩ := hprod hg hc he rfl
      subst hc
      obtain ⟨-, htx', hcn, hrel⟩ := ht.ring.arrive hg he rfl
      subst hcn hrel
      rw [htx] at htx'
      subst htx'
      exact .arrive hid ⟨a, rfl⟩ he ha
    | increment _ he _ =>
      exact absurd (ht.ring.arriveOn (Frame.lt_of_get hX he) he rfl).1 (by simp)
    | tensor _ he hm _ =>
      obtain ⟨b', hb', hcp⟩ := ht.ring.issue (Frame.lt_of_get hX he) he rfl
      rw [hm] at hb'
      obtain ⟨rfl, -⟩ := Mb.loc_inj hb'
      exact (hCp _ hcp).elim
    | arriveOn _ he hm _ _ =>
      obtain ⟨-, b', hb', hao⟩ := ht.ring.arriveOn (Frame.lt_of_get hX he) he rfl
      rw [hm] at hb'
      obtain ⟨rfl, -⟩ := Mb.loc_inj hb'
      exact (hO _ hao).elim
    | bulk _ he hc _ _ =>
      rw [ht.ring.copy_group (Frame.lt_of_get hX he) he rfl] at hc
      cases hc
    | commit _ he htg _ =>
      obtain ⟨b', hb', hcm, h4⟩ := ht.ring.commit (Frame.lt_of_get hX he) he rfl
      rw [← h4 _ _ htg] at hb'
      obtain ⟨rfl, -⟩ := Mb.loc_inj hb'
      exact (hC _ hcm).elim
    | clc _ he _ _ _ => exact (ht.ring.no_clc (Frame.lt_of_get hX he) he rfl).elim

/-! ## P-full and second P -/

omit hX ht in
theorem thread_of_tid {c t : Nat} (hc : c < L.grid) (htl : t < 512) :
    c * L.block + t < L.threads ∧ cta L (c * L.block + t) = c ∧ tid L (c * L.block + t) = t := by
  have hb := hp.block
  have := Nat.mul_le_mul_right L.block (Nat.succ_le_of_lt hc)
  rw [Nat.succ_mul] at this
  refine ⟨by simp only [Launch.threads]; omega, ?_, ?_⟩ <;> simp only [cta, tid, hb] <;> omega

omit hX ht in
theorem pProd_spec {c : Nat} (hc : c < L.grid) (st : Fin 2) (a : Fin 256) :
    pProd L c st.val a < L.threads ∧ cta L (pProd L c st.val a) = c ∧
      (Mb.pFull st).Arriver L (pProd L c st.val a) := by
  have hb := hp.block
  have hst := st.isLt
  have ha := a.isLt
  obtain ⟨h1, h2, h3⟩ := thread_of_tid hp hc (t := if a.val < 128 then 128 * st.val + a.val
    else 128 + a.val) (by split <;> omega)
  refine ⟨h1, h2, ?_⟩
  simp only [pProd] at h3 ⊢
  simp only [Mb.Arriver, IsSoft, IsCorr, softStage, warp]
  simp only [tid] at h3
  rw [h3]
  split <;> omega

omit hp hX ht in
theorem pProd_inj (c : Nat) (st : Fin 2) : Function.Injective (pProd L c st.val) := by
  intro a a' h
  have := st.isLt
  simp only [pProd] at h
  apply Fin.ext
  split at h <;> split at h <;> omega

omit hp hX in
/-- An arrival on an object with elected producers follows the thread's election. -/
theorem arrive_elected {g k e tx cn rel sc} {b : Mb} (hel : b.elected = true)
    (hg : g < L.threads) (he : At X g k e)
    (hk : e.kind = .arrive (b.loc L (cta L g)) tx cn rel sc) :
    ∃ j pc inst, At X g j ⟨pc, .elect 4294967295 inst (lane L g)⟩ := by
  obtain ⟨j, -, pc, inst, hj⟩ := ht.ring.elected hg he (by rw [hk]; rfl) rfl hel
    (by intro par ok acq sc' h; rw [hk] at h; cases h)
  exact ⟨j, pc, inst, hj⟩

omit hX ht in
theorem p2Prod_spec {c : Nat} (hc : c < L.grid) (st : Fin 2) (w : Fin 4) :
    p2Prod L X c st w < L.threads ∧ cta L (p2Prod L X c st w) = c ∧
      warp L (p2Prod L X c st w) = 4 * st.val + w.val := by
  unfold p2Prod
  split
  · rename_i hex
    obtain ⟨k, e, hg, hcc, hw, -⟩ := hex.choose_spec
    exact ⟨hg, hcc, hw⟩
  · have hb := hp.block
    have := st.isLt
    have := w.isLt
    obtain ⟨h1, h2, h3⟩ := thread_of_tid hp hc (t := 32 * (4 * st.val + w.val)) (by omega)
    refine ⟨h1, h2, ?_⟩
    simp only [warp]
    simp only [tid] at h3
    rw [h3]
    omega

omit hX ht in
theorem p2Prod_inj {c : Nat} (hc : c < L.grid) (st : Fin 2) :
    Function.Injective (p2Prod L X c st) := by
  intro w w' h
  have h1 := (p2Prod_spec (X := X) hp hc st w).2.2
  have h2 := (p2Prod_spec (X := X) hp hc st w').2.2
  rw [h] at h1
  exact Fin.ext (by omega)

/-- **The elected producer of a second P object of a warp is a maker**, or no lane of the warp has
arrived on it, so the warp's makers have produced nothing. -/
theorem p2Prod_maker {c : Nat} (hcg : c < L.grid) (st : Fin 2) (w : Fin 4) :
    (Mb.p2Full st).Maker L X (p2Prod L X c st w) ∨ ∀ y', y' < L.threads →
      cta L y' = cta L (p2Prod L X c st w) → warp L y' = warp L (p2Prod L X c st w) →
      (Mb.p2Full st).Maker L X y' → (Mb.p2Full st).produced L X y' = 0 := by
  obtain ⟨h1, h2, h3⟩ := p2Prod_spec (X := X) hp hcg st w
  have hP : (Mb.p2Full st).Producer L (p2Prod L X c st w) := by
    refine .inl ⟨?_, ?_⟩
    · simp only [IsSoft]; omega
    · simp only [softStage]; omega
  by_cases hex : ∃ g k e, g < L.threads ∧ cta L g = c ∧ warp L g = 4 * st.val + w.val ∧
      At X g k e ∧ ∃ tx cn rel sc, e.kind = .arrive ((Mb.p2Full st).loc L c) tx cn rel sc
  · have hs : p2Prod L X c st w = hex.choose := by
      unfold p2Prod
      rw [dite_eq_left_of_eq_true (eq_true hex)]
    obtain ⟨k, e, hg, hcc, -, he', tx, cn, rel, sc, hk⟩ := hex.choose_spec
    rw [← hcc] at hk
    obtain ⟨j, pc, inst, hj⟩ := arrive_elected ht rfl hg he' hk
    rw [← hs] at hj
    exact .inl (maker_of_won hX rfl hP ⟨j, pc, inst, hj⟩)
  · refine .inr fun y' hy' hc' hw' _ => produced_zero_of (fun k pc l tx cn rel sc hk hl => ?_)
      (fun k pc sp hk hl => ?_) (fun k pc l noinc hk hl => ?_)
    · subst hl
      exact hex ⟨y', k, _, hy', hc'.trans h2, hw'.trans h3, hk, tx, cn, rel, sc,
        by rw [hc'.trans h2]⟩
    · obtain ⟨b', hb', hC', -⟩ := ht.ring.commit hy' hk rfl
      rw [hl] at hb'
      obtain ⟨rfl, -⟩ := Mb.loc_inj hb'
      exact hC'
    · subst hl
      obtain ⟨-, b', hb', hO'⟩ := ht.ring.arriveOn hy' hk rfl
      obtain ⟨rfl, -⟩ := Mb.loc_inj hb'
      exact hO'

/-- Stage `st`'s P-full object of CTA `c` is a unit object of its 256 producers. -/
theorem pObj (st : Fin 2) {c : Nat} (hc : c < L.grid) :
    Unit.Obj X ((Mb.pFull st).loc L c) 256 (pProd L c st.val) 0 :=
  unitObj hp hX ht (.pFull st) _ (by decide) (pProd_inj c st) rfl (by simp [Mb.pollOffset])
    (fun _ h => h) (fun _ h => h) (fun _ h => h) rfl c fun {g k e tx cn rel sc} hg hcc he hk => by
      subst hcc
      have hA := (ht.ring.arrive hg he hk).1
      have hb := hp.block
      have hst := st.isLt
      simp only [Mb.Arriver, IsSoft, IsCorr, softStage, warp] at hA
      have hd := Nat.div_add_mod g L.block
      have hm := Nat.mul_comm (g / L.block) L.block
      by_cases hs : g % L.block < 256
      · refine ⟨⟨g % L.block - 128 * st.val, by omega⟩, ?_⟩
        simp only [pProd, cta]
        split <;> omega
      · refine ⟨⟨g % L.block - 128, by omega⟩, ?_⟩
        simp only [pProd, cta]
        split <;> omega

/-- Stage `st`'s second P object of CTA `c` is a unit object of its four elected lanes. -/
theorem p2Obj (st : Fin 2) {c : Nat} (hc : c < L.grid) :
    Unit.Obj X ((Mb.p2Full st).loc L c) 4 (p2Prod L X c st) 0 :=
  unitObj hp hX ht (.p2Full st) _ (by decide) (p2Prod_inj (X := X) hp hc st) rfl
    (by simp [Mb.pollOffset]) (fun _ h => h) (fun _ h => h) (fun _ h => h) rfl c
    fun {g k e tx cn rel sc} hg hcc he hk => by
      have hk' := hk
      rw [← hcc] at hk'
      have hA := (ht.ring.arrive hg he hk').1
      simp only [Mb.Arriver, IsSoft, softStage] at hA
      have hst := st.isLt
      let w : Fin 4 := ⟨warp L g % 4, Nat.mod_lt _ (by decide)⟩
      have hw : warp L g = 4 * st.val + w.val := by simp only [w]; omega
      refine ⟨w, ?_⟩
      have hex : ∃ g k e, g < L.threads ∧ cta L g = c ∧ warp L g = 4 * st.val + w.val ∧
          At X g k e ∧ ∃ tx cn rel sc, e.kind = .arrive ((Mb.p2Full st).loc L c) tx cn rel sc :=
        ⟨g, k, e, hg, hcc, hw, he, tx, cn, rel, sc, hk⟩
      unfold p2Prod
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      obtain ⟨k', e', hg', hc', hw', he', tx', cn', rel', sc', hk''⟩ := hex.choose_spec
      obtain ⟨j, pc, inst, hj⟩ := arrive_elected ht rfl hg he hk'
      rw [← hc'] at hk''
      obtain ⟨j', pc', inst', hj'⟩ := arrive_elected ht rfl hg' he' hk''
      exact elected_eq hX hg hg' (hcc.trans hc'.symm) (hw.trans hw'.symm) hj hj'

omit hp hX ht in
theorem cta_lt {g : Nat} (hg : g < L.threads) : cta L g < L.grid := by
  have hb : 0 < L.block := by
    rcases Nat.eq_zero_or_pos L.block with h | h
    · simp [Launch.threads, h] at hg
    · exact h
  exact (Nat.div_lt_iff_lt_mul hb).2 hg

/-- **The shortfall of a unit object**, from its reuse paths as the waiter polls it and its
fault freedom: the object is one phase short, so some producer has arrived no more often than
the waiter's polls. -/
theorem unit_short (b : Mb) {N : Nat} {prod : Fin N → Nat} {g : Nat}
    (O : Unit.Obj X (b.loc L (cta L g)) N prod 0) (hδ : b.pollOffset = 0)
    (hC : ∀ g, ¬ b.Committer L g) (hO : ∀ g, ¬ b.ArriverOn L g) (hcp : b.copiesPerArrive = 0)
    (hprod : ∀ a, prod a < L.threads ∧ cta L (prod a) = cta L g ∧ b.Arriver L (prod a))
    (hmk : ∀ a, b.Maker L X (prod a) ∨ ∀ y', y' < L.threads → cta L y' = cta L (prod a) →
      warp L y' = warp L (prod a) → b.Maker L X y' → b.produced L X y' = 0)
    (hR : Unit.Reach L kernel Assumptions.all X (b.loc L (cta L g)) N prod 0 g)
    (hff : ∀ r ∈ X.objects (b.loc L (cta L g)), r.fault = none) {before : MBarrier.State}
    (hst : MBarrier.stateBefore (X.objects (b.loc L (cta L g)))
      (X.objects (b.loc L (cta L g))).length = some before)
    (hph : before.phase % 2 = (polls L X g (X.tr g).length b + b.pollOffset) % 2) :
    Short L X g b := by
  simp only [polls, pre_length, hδ] at hph
  obtain ⟨heq, a, ha⟩ := O.reach_short hX hR hff hst (Nat.zero_le _) hph
  obtain ⟨hl, hc, hA⟩ := hprod a
  refine short_of hp hX hl hc (.inl hA) (hmk a) ?_
  rw [produced_arrivals ht hC hO hcp hl, hc]
  simp only [Mb.need, polls, pre_length, hδ]
  omega

omit hp hX ht in
/-- The records of an object of a CTA beyond the grid: none. -/
theorem objects_nil_of_ge (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
    {b : Mb} {c : Nat} (hc : ¬ c < L.grid) :
    X.objects (b.loc L c) = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro r hr
  by_cases hin : ∃ n, r.action = .init n
  · obtain ⟨n, hn⟩ := hin
    cases AsyncCopy.record_source hX.tma.2.2.1 hr with
    | init _ he _ =>
      have hg := Frame.lt_of_get hX he
      exact hc (by rw [← named_cta ht hg he rfl]; exact cta_lt hg)
    | inval _ _ ha | arrive _ _ ha | wait _ _ ha | increment _ _ ha | tensor _ _ _ ha
    | arriveOn _ _ _ _ ha | bulk _ _ _ _ ha | commit _ _ _ ha | clc _ _ _ _ ha =>
      rw [hn] at ha; cases ha
  · push Not at hin
    obtain ⟨g, k, e, -, hg, he, hm, -⟩ := record_named hX ht hr hin
    exact hc (by rw [← named_cta ht hg he hm]; exact cta_lt hg)

/-! ## S-full, P-full and second P -/

/-- Stage `st`'s S-full object of CTA `c` is a commit object. -/
theorem sObj (st : Fin 2) (c : Nat) :
    Notify.Obj X ((Mb.sFull st).loc L c) (commitLane L X c) ((Mb.sFull st).loc L c) 0 :=
  notifyObj hp hX ht (.sFull st) (fun _ h => h) (fun _ h => h) (fun _ h => h)
    (by simp [Mb.pollOffset]) rfl c

end

/-! ## The reuse paths of the rounds -/

/-- Every poll is the poll of a canonical spin (`Iface.AsyncFacts.spin`). -/
@[expose] def SpinAll (X : Execution) : Prop :=
  ∀ w pc mb q ok acq sc, X.get w = some ⟨pc, .wait mb q ok acq sc⟩ →
    ∃ exit, kernel.CanonicalSpin pc exit

/-- The canonical spin of the successful polls, from that of every poll. -/
theorem spinT
    (hspin : ∀ w pc mb q ok acq sc, X.get w = some ⟨pc, .wait mb q ok acq sc⟩ →
      ∃ exit, kernel.CanonicalSpin pc exit) :
    ∀ w pc mb q acq sc, X.get w = some ⟨pc, .wait mb q true acq sc⟩ →
      ∃ exit, kernel.CanonicalSpin pc exit :=
  fun w pc mb q acq sc h => hspin w pc mb q true acq sc h

theorem member_full : ∀ l, l < 32 → electMember 4294967295 l := by decide

theorem isElect_eq : (isElect : Event → Bool) = isElectEv := by
  funext e
  rfl

theorem poll_lt {g k n : Nat} {mb : Loc} (hk : k ≤ (X.tr g).length)
    (h : n + 1 ≤ okPolls mb ((X.tr g).take k)) : n < okPolls mb (X.tr g) := by
  have := MbarRing.Poll.okPolls_mono mb (X.tr g) hk
  rw [List.take_of_length_le (le_refl _)] at this
  omega

/-- The goals at a node: the reuse paths of stage `st`'s P-full, second P and S-full objects of
CTA `c` that end there. -/
structure ReachAt (L : Launch) (X : Execution) (c : Nat) (st : Fin 2)
    (n : AsyncCopy.Ref × Bool) : Prop where
  p : ∀ h, h < L.threads → cta L h = c → IsMma L h →
    Reach.UnitAt L kernel X ((Mb.pFull st).loc L c) 256 (pProd L c st.val) 0 h n
  p2 : ∀ h, h < L.threads → cta L h = c → IsMma L h →
    Reach.UnitAt L kernel X ((Mb.p2Full st).loc L c) 4 (p2Prod L X c st) 0 h n
  s : ∀ h, h < L.threads → cta L h = c → IsSoft L h → softStage L h = st.val →
    Reach.NotifyAt L kernel X ((Mb.sFull st).loc L c) (commitLane L X c)
      ((Mb.sFull st).loc L c) 0 h n

/-- The goals at the earlier nodes. -/
@[expose] def ReachIH (L : Launch) (X : Execution) (c : Nat) (st : Fin 2)
    (n : AsyncCopy.Ref × Bool) : Prop :=
  ∀ n' ∈ Reach.nodes L X, Relation.TransGen (DepStep L kernel X) n' n → ReachAt L X c st n'

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
  (hspin : ∀ w pc mb q ok acq sc, X.get w = some ⟨pc, .wait mb q ok acq sc⟩ →
    ∃ exit, kernel.CanonicalSpin pc exit)

include hX ht in
/-- **Lane to commit**: an MMA lane has an election of the same ordinal as an election of
another MMA lane, before every later event of that lane. -/
theorem lane_to_commit {Y j k h pc inst ld : Nat} (hY : Y < L.threads) (hh : h < L.threads)
    (hc : cta L h = cta L Y) (hmY : IsMma L Y) (hmh : IsMma L h)
    (hel : At X Y j ⟨pc, .elect 4294967295 inst ld⟩) (hjk : j < k) (hk : k < (X.tr Y).length) :
    ∃ e pce inste lde, At X h e ⟨pce, .elect 4294967295 inste lde⟩ ∧
      (pre X h e).countP isElect = (pre X Y j).countP isElect ∧
      Relation.TransGen (DepStep L kernel X) (.thread (h, e), false) (.thread (Y, k), false) := by
  have hw : SameWarp L Y h := ⟨⟨hY, hh, hc.symm⟩, by simp only [IsMma, warp] at hmY hmh; omega⟩
  have hel' : X.Elect (Y, j) pc 4294967295 inst ld := hel
  have hmf : ∀ {g j pc mask inst l}, g < L.threads → X.Elect (g, j) pc mask inst l →
      ∀ l', l' < 32 → electMember mask l' := fun hg he l' hl' => by
    rw [ht.sched.elect_full hg he]
    exact member_full l' hl'
  obtain ⟨x, hx⟩ := ElectOrd.partner hX hw hel' (member_full _ (Nat.mod_lt _ (by decide)))
  have hord := ElectOrd.ordinal_eq hX hw
    (fun _ _ _ _ _ he => hmf hY he _ (Nat.mod_lt _ (by decide)))
    (fun _ _ _ _ _ he => hmf hh he _ (Nat.mod_lt _ (by decide))) hx
  obtain ⟨pc0, pc', mask0, mask', inst', l0, l', h0, h1⟩ := hx
  have h0' : X.get (Y, j) = some ⟨pc0, .elect mask0 inst' l0⟩ := h0
  rw [hel] at h0'
  simp only [Option.some.injEq, Event.mk.injEq, Kind.elect.injEq] at h0'
  obtain ⟨-, -, rfl, -⟩ := h0'
  have hm' := ht.sched.elect_full hh h1
  subst hm'
  refine ⟨x, pc', inst, l', h1, ?_, elect_depStep hX (sameWarp_symm hw) h1 hel' hjk hk⟩
  simp only [PTX.elections] at hord
  simp only [pre, isElect_eq]
  exact hord.symm

include hX ht hspin in
/-- **The polls before an S-full commit**: an MMA lane's P-full and second-P polls of the uses
before the commit's precede it. -/
theorem s_commit_lane {c Y k h pc j : Nat} {sp : TcCommit.Spec} {st : Fin 2}
    (hY : Y < L.threads) (hYc : cta L Y = c) (hh : h < L.threads) (hc : cta L h = c)
    (hmh : IsMma L h) (he : At X Y k ⟨pc, .tc (.commit sp)⟩)
    (hb : sp.mbar = (Mb.sFull st).loc L c)
    (hj : j < ((X.tr Y).take k).countP (commitsTo ((Mb.sFull st).loc L c))) :
    Relation.TransGen (DepStep L kernel X)
        (.thread (h, Poll.nth X ((Mb.pFull st).loc L c) h j), true) (.thread (Y, k), false) ∧
      Relation.TransGen (DepStep L kernel X)
        (.thread (h, Poll.nth X ((Mb.p2Full st).loc L c) h j), true) (.thread (Y, k), false) := by
  subst hYc
  obtain ⟨-, -, -, hmY, -⟩ := commit_info ht hY he rfl
  obtain ⟨j', hj', pce, inst, ld, hel, hall⟩ := ht.mma.s_route hY he rfl hb
  obtain ⟨e, pce', inste, lde, hle, hcnt, hpath⟩ :=
    lane_to_commit hX ht hY hh hc hmY hmh hel hj' (lt_len_of_at he)
  obtain ⟨h1, h2⟩ := hall h e pce' inste lde hh hc hmh hle hcnt
  have hl := lt_len_of_at hle
  simp only [Iface.commits, polls, pre, hc] at h1 h2
  exact ⟨.head (Reach.poll_guard (spinT hspin) hl (by omega)) hpath,
    .head (Reach.poll_guard (spinT hspin) hl (by omega)) hpath⟩

include hp hX ht hspin in
/-- **The content of a softmax lane's S-full poll** that precedes node `n`: the notification of
the committing lane's commit of its use. -/
theorem s_content {c : Nat} {st : Fin 2} {n : AsyncCopy.Ref × Bool} (ih : ReachIH L X c st n)
    {h J : Nat} (hh : h < L.threads) (hc : cta L h = c) (hs : IsSoft L h)
    (hss : softStage L h = st.val) (hJ : J < okPolls ((Mb.sFull st).loc L c) (X.tr h))
    (hpath : Relation.TransGen (DepStep L kernel X)
      (.thread (h, Poll.nth X ((Mb.sFull st).loc L c) h J), true) n) :
    ∃ i pc sp rank, X.get (commitLane L X c, i) = some ⟨pc, .tc (.commit sp)⟩ ∧
      sp.mbar = (Mb.sFull st).loc L c ∧
      ((X.tr (commitLane L X c)).take i).countP (commitsTo ((Mb.sFull st).loc L c)) = J ∧
      rank ∈ X.tcNotified (commitLane L X c, i) ∧
      Witness L X (.async (commitLane L X c, i) (.tcNotify rank))
        (h, Poll.nth X ((Mb.sFull st).loc L c) h J) := by
  have O := sObj hp hX ht st c
  obtain ⟨hS, hobs⟩ := Reach.notify_content hX O (spinT hspin) (h := h) (J := J) (by omega)
    hpath (fun n' hn' hlt => (ih n' hn' hlt).s h hh hc hs hss)
  obtain ⟨⟨kr, r, hk, hid, -, -⟩, pc, sp, hget, hb, -, hcnt⟩ := O.S_rec hS
  obtain ⟨-, -, -, -, hr⟩ := Reach.notify_rec hX (List.mem_of_getElem? hk) hid
  exact ⟨_, pc, sp, _, hget, hb, hcnt, hr, hobs⟩

include hp hX ht hspin in
/-- **From an MMA lane's poll to a softmax event**: a softmax event after `j + 2` S-full polls
follows every MMA lane's P-full and second-P polls of use `j`. -/
theorem soft_reach {c : Nat} {st : Fin 2} {n : AsyncCopy.Ref × Bool} (hcg : c < L.grid)
    (ih : ReachIH L X c st n) {h0 h e j : Nat} (hh0 : h0 < L.threads) (hc0 : cta L h0 = c)
    (hm0 : IsMma L h0) (hh : h < L.threads) (hc : cta L h = c) (hs : IsSoft L h)
    (hss : softStage L h = st.val) (he : e < (X.tr h).length)
    (hj : j + 2 ≤ okPolls ((Mb.sFull st).loc L c) ((X.tr h).take e))
    (hn : Relation.ReflTransGen (DepStep L kernel X) (.thread (h, e), false) n) :
    Relation.TransGen (DepStep L kernel X)
        (.thread (h0, Poll.nth X ((Mb.pFull st).loc L c) h0 j), true) n ∧
      Relation.TransGen (DepStep L kernel X)
        (.thread (h0, Poll.nth X ((Mb.p2Full st).loc L c) h0 j), true) n := by
  have hpoll := (Relation.TransGen.single
    (Reach.poll_guard (K := kernel) (n := j + 1) (spinT hspin) he (by omega))).trans_left hn
  obtain ⟨i, pc, sp, rank, hget, hb, hcnt, hr, hobs⟩ :=
    s_content hp hX ht hspin ih hh hc hs hss (poll_lt he.le (by omega)) hpoll
  obtain ⟨hYl, hYc, -⟩ := commitLane_spec hp ht (X := X) hcg
  obtain ⟨h1, h2⟩ := s_commit_lane hX ht hspin (j := j) hYl hYc hh0 hc0 hm0 hget hb
    (by omega)
  have htail := ((Relation.TransGen.single
    (Reach.commit_notify (K := kernel) (L := L) hget hr)).tail
    (DepStep.of_witness L hobs)).trans hpoll
  exact ⟨h1.trans htail, h2.trans htail⟩

omit hX hspin in
include ht in
/-- **The arrivals on statistics barrier `statId st q`**: lanes of its softmax and correction
warps, with count 64. -/
theorem stat_sources {st q : Nat} (hst : st < 2) (hq : q < 4) :
    NamedBar.Sources L X (some 64) {q + 4 * st, 8 + q} (statId st q) := by
  rintro ⟨g, i⟩ pc cnt ⟨md, he⟩ hg
  have hgrp := ht.sched.bar_group hg he
  have hcnt := ht.sched.bar_count hg he rfl
  have hG : barGroup (statId st q) = {q + 4 * st, 8 + q} := by
    interval_cases st <;> interval_cases q <;> decide
  have hC : barCount (statId st q) = some 64 := by
    interval_cases st <;> interval_cases q <;> decide
  rw [hG] at hgrp
  exact ⟨hgrp, hcnt.trans hC⟩

omit hX ht in
include hp in
/-- The shape of statistics barrier `statId st q`: two warps. -/
theorem stat_shape {st q : Nat} (hst : st < 2) (hq : q < 4) :
    NamedBar.Shape L (some 64) {q + 4 * st, 8 + q} (statId st q) where
  pos := by interval_cases st <;> interval_cases q <;> decide
  target := by
    have hcard : ({q + 4 * st, 8 + q} : Finset Nat).card = 2 := by
      interval_cases st <;> interval_cases q <;> decide
    rw [hcard]
    simp [CtaBarrier.target]
  bound := by
    rw [hp.block]
    interval_cases st <;> interval_cases q <;> decide
  id_lt := by interval_cases st <;> interval_cases q <;> decide

include hp hX ht in
/-- **The statistics rendezvous**: a passed `bar.sync` of a correction lane on its statistics
barrier has, in its softmax partner lane `h`, an arrival of the same ordinal that is a witness of
its return. -/
theorem stat_rendezvous {y j pc st q h : Nat} {cnt : Option Nat} (hst : st < 2) (hq : q < 4)
    (hy : y < L.threads) (hj : At X y j ⟨pc, .bar (statId st q) cnt .sync⟩)
    (hpass : j + 1 < (X.tr y).length) (hh : h < L.threads) (hc : cta L h = cta L y)
    (hw : warp L h = q + 4 * st) :
    ∃ i pc', At X h i ⟨pc', .bar (statId st q) (some 64) .arrive⟩ ∧
      bars X h i (statId st q) = bars X y j (statId st q) ∧
      Witness L X (.thread (h, i)) (y, j) := by
  have hS := stat_sources (X := X) ht hst hq
  have hG := stat_shape hp hst hq
  have hcnt : cnt = some 64 := (hS (y, j) pc cnt ⟨_, hj⟩ hy).2
  subst hcnt
  have hf : X.IsBarrier (y, j) (statId st q) (some 64) pc := hj
  have hyw : warp L y = 8 + q := by
    rcases ht.sched.stat_mode hy hst hq hj with ⟨-, h1⟩ | ⟨h1, -⟩
    · cases h1
    · exact h1
  have hsoft : IsSoft L h := by simp only [IsSoft]; omega
  have hss : softStage L h = st := by simp only [softStage]; omega
  have hw4 : warp L h % 4 = q := by omega
  obtain ⟨i, pc', md, hi, hord⟩ := hS.member_arrival_any hX hG hf hpass hc
    (by simp only [Finset.mem_insert, Finset.mem_singleton]; left; exact hw)
    (fun ⟨jx, pcx, hx⟩ => by
      have hle := ht.soft.exit_stat hh hsoft hx hy (by simp only [IsCorr]; omega) hc.symm
        (by omega)
      rw [hss, hw4] at hle
      have hpos := countP_take_pos (P := Execution.isBarId (statId st q)) hj
        (by simp [Execution.isBarId]) (Nat.lt_succ_self j)
      have hmono := countP_take_le (Execution.isBarId (statId st q)) (X.tr y)
        (show j + 1 ≤ (X.tr y).length by omega)
      rw [List.take_length] at hmono
      have hjc : ((X.tr y).take j).countP (Execution.isBarId (statId st q)) + 1 ≤
          ((X.tr y).take (j + 1)).countP (Execution.isBarId (statId st q)) := by
        rw [List.take_add_one, List.countP_append]
        have : (X.tr y)[j]? = some ⟨pc, .bar (statId st q) (some 64) .sync⟩ := hj
        rw [this]
        simp [Execution.isBarId]
      simp only [bars, pre, List.take_length] at hle
      have hle' : (X.tr y).countP (Execution.isBarId (statId st q)) ≤
          ((X.tr h).take jx).countP (Execution.isBarId (statId st q)) := hle
      obtain ⟨i, ev, hiev, hP, hcnt⟩ := MbarRing.Slot.exists_nth_countP
        (Execution.isBarId (statId st q)) (xs := (X.tr h).take jx)
        (c := ((X.tr y).take j).countP (Execution.isBarId (statId st q))) (by omega)
      have hijx : i < jx := by
        have := (List.getElem?_eq_some_iff.mp hiev).1
        simp only [List.length_take] at this
        omega
      rw [List.take_take, Nat.min_eq_left hijx.le] at hcnt
      have hget : X.get (h, i) = some ev := by
        change (X.tr h)[i]? = some ev
        rw [← hiev, List.getElem?_take_of_lt hijx]
      obtain ⟨pce, kind⟩ := ev
      cases kind <;> simp [Execution.isBarId] at hP
      rename_i id' cnt' md'
      subst hP
      have := (hS (h, i) pce cnt' ⟨md', hget⟩ hh).2
      subst this
      exact ⟨i, pce, md', hget, by simp only; rw [hcnt]⟩)
  have hmd : md = .arrive := by
    rcases ht.sched.stat_mode hh hst hq hi with ⟨-, h1⟩ | ⟨h1, -⟩
    · exact h1
    · omega
  subst hmd
  refine ⟨i, pc', hi, by simp only [bars, pre]; exact hord, ?_⟩
  have hke := hS.arrive_key_of_credit hX hG hi hh (show y / L.block = h / L.block from hc.symm)
    hf hpass hord.symm
  obtain ⟨key, hkf, hdone⟩ := ctaBarDone_of_returned hX hf hpass
  have hkey := hS.arrival_key hX hG hf (CtaBarK.arrival hkf)
  simp only at hkey hke
  rw [hkey, ← hord] at hkf hdone
  obtain ⟨ic, hcomp⟩ := hdone
  exact Witness.of_ctaBarCounted hkf hcomp hke hc

omit hX ht in
include hp in
/-- A softmax lane of stage `st` of CTA `c` is a P-full producer of the stage. -/
theorem pProd_soft {c h : Nat} {st : Fin 2} (hc : cta L h = c) (hs : IsSoft L h)
    (hss : softStage L h = st.val) :
    ∃ a : Fin 256, pProd L c st.val a = h := by
  have hb := hp.block
  simp only [IsSoft, softStage, warp, cta] at hs hss hc
  have hd := Nat.div_add_mod h L.block
  have hm := Nat.mod_lt h (show 0 < L.block by omega)
  refine ⟨⟨h % L.block - 128 * st.val, by omega⟩, ?_⟩
  simp only [pProd]
  subst hc
  rw [Nat.mul_comm] at hd
  split <;> omega

set_option maxRecDepth 4000 in
include hp hX ht hspin in
/-- **The S-full path**: the notification of a commit with `t` earlier commits follows each
softmax lane's S-full polls of the uses before `t`, through the committing lane's P-full poll that
observes the softmax lane's P-full arrival. -/
theorem s_path {c : Nat} {st : Fin 2} (hcg : c < L.grid) {n0 : AsyncCopy.Ref × Bool}
    {i pc : Nat} {sp : TcCommit.Spec} {rank : Fin 16}
    (hget : X.get (commitLane L X c, i) = some ⟨pc, .tc (.commit sp)⟩)
    (hb : sp.mbar = (Mb.sFull st).loc L c) (hr : rank ∈ X.tcNotified (commitLane L X c, i))
    (hP : ∀ n' ∈ Reach.nodes L X, Relation.TransGen (DepStep L kernel X) n' n0 → ∀ h,
      h < L.threads → cta L h = c → IsMma L h →
      Reach.UnitAt L kernel X ((Mb.pFull st).loc L c) 256 (pProd L c st.val) 0 h n')
    (hn0 : n0 = (.async (commitLane L X c, i) (.tcNotify rank), false)) {h j : Nat}
    (hh : h < L.threads) (hc : cta L h = c) (hs : IsSoft L h) (hss : softStage L h = st.val)
    (hj : j < ((X.tr (commitLane L X c)).take i).countP (commitsTo ((Mb.sFull st).loc L c))) :
    Relation.TransGen (DepStep L kernel X)
      (.thread (h, Poll.nth X ((Mb.sFull st).loc L c) h j), true) n0 := by
  subst hn0
  obtain ⟨hYl, hYc, hYm⟩ := commitLane_spec hp ht (X := X) hcg
  have hpath := ((s_commit_lane hX ht hspin (j := j) hYl hYc hYl hYc hYm hget hb hj).1).tail
    (Reach.commit_notify (K := kernel) (L := L) hget hr)
  have hJ : j < okPolls ((Mb.pFull st).loc L c) (X.tr (commitLane L X c)) := by
    obtain ⟨z, hz, -⟩ := Relation.TransGen.head'_iff.mp hpath
    exact MbarRing.Poll.nth_present.mp (DepStep.present_of_return hz)
  obtain ⟨a, hprod⟩ := pProd_soft hp hc hs hss
  have O := pObj hp hX ht st hcg
  obtain ⟨hSP, hobs⟩ := Reach.unit_content hX O (spinT hspin) (g := commitLane L X c) (J := j)
    (by omega) hpath (fun n' hn' hlt => hP n' hn' hlt _ hYl hYc hYm) a
  obtain ⟨-, ⟨pca, sca, hga⟩, harr⟩ := O.S_rec hSP
  have e1 : Unit.it X ((Mb.pFull st).loc L c) (pProd L c st.val) a j =
      (h, nthEv X (arrivesOn ((Mb.pFull st).loc L c)) h j) := by simp only [Unit.it, hprod]
  simp only [e1] at hga harr hobs
  rw [hprod] at harr
  have hga' : At X h (nthEv X (arrivesOn ((Mb.pFull st).loc L c)) h j)
      ⟨pca, .arrive ((Mb.pFull st).loc L (cta L h)) 0 1 true sca⟩ := by rw [hc]; exact hga
  have hsp := ht.soft.p_gate hh hs hga' rfl
  simp only [arrs, polls, pre, hc] at hsp
  exact .head (Reach.poll_guard (spinT hspin) (lt_len_of_at hga) (by omega))
    ((Relation.TransGen.single (DepStep.of_witness L hobs)).trans hpath)

include hp hX ht hspin in
/-- **The S-full step.** -/
theorem stepS {c : Nat} {st : Fin 2} (hcg : c < L.grid) {n : AsyncCopy.Ref × Bool}
    (ih : ReachIH L X c st n) {h : Nat} (hh : h < L.threads) (hc : cta L h = c)
    (hs : IsSoft L h) (hss : softStage L h = st.val) :
    Reach.NotifyAt L kernel X ((Mb.sFull st).loc L c) (commitLane L X c)
      ((Mb.sFull st).loc L c) 0 h n := by
  intro x hx hn j hj
  obtain ⟨⟨kr, r, hk, hid, -, -⟩, pc, sp, hget, hb, -, hcnt⟩ := (sObj hp hX ht st c).S_rec hx
  obtain ⟨-, -, -, -, hr⟩ := Reach.notify_rec hX (List.mem_of_getElem? hk) hid
  exact s_path hp hX ht hspin hcg hget hb hr (fun n' hn' hlt => (ih n' hn' hlt).p) hn hh hc
    hs hss (by omega)

include hp hX ht hspin in
/-- **The P-full step**, at any arrival of a producer: it follows every MMA lane's P-full polls
of the earlier uses. A softmax arrival follows its round's S-full poll; a correction arrival
follows its round's statistics rendezvous with its softmax partner, or (the final one) its O-full
poll, which observes the O-full commit, after every MMA lane's P-full polls. -/
theorem p_arrive_reach {c : Nat} {st : Fin 2} (hcg : c < L.grid) {y i pc j h0 : Nat}
    {sc : MbarScope} (ih : ReachIH L X c st (.thread (y, i), false)) (hh0 : h0 < L.threads)
    (hc0 : cta L h0 = c) (hm0 : IsMma L h0)
    (hga : X.get (y, i) = some ⟨pc, .arrive ((Mb.pFull st).loc L c) 0 1 true sc⟩)
    (hj : j < arrivals ((Mb.pFull st).loc L c) ((X.tr y).take i)) :
    Relation.TransGen (DepStep L kernel X)
      (.thread (h0, Poll.nth X ((Mb.pFull st).loc L c) h0 j), true)
      (.thread (y, i), false) := by
  have hy := Frame.lt_of_get hX hga
  have hcy : cta L y = c := named_cta ht hy hga rfl
  have hga' : At X y i ⟨pc, .arrive ((Mb.pFull st).loc L (cta L y)) 0 1 true sc⟩ := by
    rw [hcy]; exact hga
  have hlen := lt_len_of_at hga
  rcases (ht.ring.arrive hy hga' rfl).1 with ⟨hs, hss⟩ | hcorr
  · have hsp := ht.soft.p_gate hy hs hga' rfl
    simp only [arrs, polls, pre, hcy] at hsp
    exact (soft_reach hp hX ht hspin hcg ih hh0 hc0 hm0 hy hcy hs hss hlen (by omega)
      .refl).1
  have harr1 : 1 ≤ arrs L X y i (.pFull st) := by simp only [arrs, pre, hcy]; omega
  have hroute : (¬ ∃ jo < i, ∃ pco par acq sco, At X y jo ⟨pco, .wait ((Mb.oFull st).loc L
      (cta L y)) par true acq sco⟩) ∧ (∃ z < i, ∃ pcz, At X y z ⟨pcz, .bar (statId st.val
        (warp L y - 8)) (some 64) .sync⟩ ∧ bars X y z (statId st.val (warp L y - 8)) =
          arrs L X y i (.pFull st)) ∨
      ∃ jo < i, ∃ pco par acq sco, At X y jo ⟨pco, .wait ((Mb.oFull st).loc L (cta L y)) par
        true acq sco⟩ := by
    by_cases hO : ∃ jo < i, ∃ pco par acq sco, At X y jo ⟨pco, .wait ((Mb.oFull st).loc L
        (cta L y)) par true acq sco⟩
    · exact .inr hO
    · rcases ht.corr.p_route hy hcorr hga' rfl harr1 with h1 | h2
      · exact .inl ⟨hO, h1⟩
      · exact absurd h2 hO
  rcases hroute with ⟨hnoO, z, hzi, pcz, hz, hzo⟩ | ⟨jo, hjo, pco, par, acq, sco, hoget⟩
  · -- a rescale round: the statistics rendezvous
    have hb := hp.block
    have hq : warp L y - 8 < 4 := by simp only [IsCorr] at hcorr; omega
    have hst := st.isLt
    obtain ⟨hhl, hhc, hht⟩ := thread_of_tid hp hcg (t := 32 * (warp L y - 8 + 4 * st.val))
      (by omega)
    set h := c * L.block + 32 * (warp L y - 8 + 4 * st.val) with hhdef
    have hw : warp L h = warp L y - 8 + 4 * st.val := by
      have hht' : h % L.block = 32 * (warp L y - 8 + 4 * st.val) := hht
      show h % L.block / 32 = _
      rw [hht']
      omega
    obtain ⟨i', pc', hhget, hord, hwit⟩ := stat_rendezvous hp hX ht hst hq hy hz (by omega) hhl
      (hhc.trans hcy.symm) hw
    have hs : IsSoft L h := by simp only [IsSoft]; omega
    have hss : softStage L h = st.val := by simp only [softStage]; omega
    have hw4 : warp L h % 4 = warp L y - 8 := by omega
    have hst' : (⟨softStage L h % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = st := by
      ext; simp only [hss]; omega
    rcases ht.soft.stat_arrive hhl hs hhget (by rw [hss, hw4]) with h1 | ⟨h1, -⟩
    · rw [hst'] at h1
      simp only [polls, bars, pre, hhc] at h1 hord hzo
      simp only [arrs, pre, hcy] at hzo
      refine (soft_reach hp hX ht hspin hcg ih hh0 hc0 hm0 hhl hhc hs hss (lt_len_of_at hhget)
        (by omega) ?_).1
      exact ((Relation.TransGen.single (DepStep.of_witness L hwit)).tail
        (DepStep.of_resumes L
          (Resumes.of_blocking (f := (y, i)) hz (b := false) rfl ⟨rfl, hzi, hlen⟩))
        ).to_reflTransGen
    · rw [hst'] at h1
      exact absurd h1 (ht.corr.sync_not_final hy hcorr hga' rfl
        (fun jo hjo pco par acq sco hget => hnoO ⟨jo, hjo, pco, par, acq, sco, hget⟩) hhl hs
        (hhc.trans hcy.symm) hw hhget (hord.trans hzo))
  · -- the final arrival: the O-full poll observes the O-full commit
    have hoget' : X.get (y, jo) = some ⟨pco, .wait ((Mb.oFull st).loc L c) par true acq sco⟩ := by
      rw [← hcy]; exact hoget
    obtain ⟨io, pcc, sp, rank, hget, hb, -, -, hwit⟩ :=
      (oObj hp hX ht st c).observes_witness hX (oReach hp hX ht st c y) hoget' (u :=
        okPolls ((Mb.oFull st).loc L c) ((X.tr y).take jo)) (by simp)
    obtain ⟨hYl, hYc, hYm⟩ := commitLane_spec hp ht (X := X) hcg
    have hb' : sp.mbar = (Mb.oFull st).loc L (cta L (commitLane L X c)) := by rw [hYc]; exact hb
    obtain ⟨j', hj', pce, inst, ld, hel, hall⟩ := ht.mma.o_route hYl hget rfl hb'
    obtain ⟨e, pce', inste, lde, hle, hcnt, hpath⟩ := lane_to_commit hX ht hYl hh0
      (hc0.trans hYc.symm) hYm hm0 hel hj' (lt_len_of_at hget)
    have hP := hall h0 e pce' inste lde hh0 (hc0.trans hYc.symm) hm0 hle hcnt
    have hfin := ht.corr.o_final hy hcorr hga' rfl hYl (hYc.trans hcy.symm) hget rfl hb' hh0
      (hc0.trans hcy.symm) hm0
    simp only [polls, pre, List.take_length, hc0, arrs, hcy] at hP hfin
    have hr : rank ∈ X.tcNotified (commitLane L X c, io) := by
      obtain ⟨_, _, hx, _⟩ := hwit
      exact hx
    have hg1 := Reach.poll_guard (L := L) (K := kernel) (m := (Mb.oFull st).loc L c)
      (n := okPolls ((Mb.oFull st).loc L c) ((X.tr y).take jo)) (spinT hspin) hlen (by
        have h1 := MbarRing.Poll.okPoll_get hoget'
        have h2 := MbarRing.Poll.okPolls_mono ((Mb.oFull st).loc L c) (X.tr y)
          (show jo + 1 ≤ i by omega)
        omega)
    rw [MbarRing.Poll.nth_eq hoget'] at hg1
    refine .head (Reach.poll_guard (spinT hspin) (lt_len_of_at hle) (by omega)) ?_
    exact hpath.trans (((Relation.TransGen.single (Reach.commit_notify (K := kernel) (L := L)
      hget hr)).tail (DepStep.of_witness L hwit)).tail hg1)

include hp hX ht hspin in
/-- **The second P step**, at any arrival. -/
theorem p2_arrive_reach {c : Nat} {st : Fin 2} (hcg : c < L.grid) {y i pc j h0 : Nat}
    {sc : MbarScope} (ih : ReachIH L X c st (.thread (y, i), false)) (hh0 : h0 < L.threads)
    (hc0 : cta L h0 = c) (hm0 : IsMma L h0)
    (hga : X.get (y, i) = some ⟨pc, .arrive ((Mb.p2Full st).loc L c) 0 1 true sc⟩)
    (hj : j < arrivals ((Mb.p2Full st).loc L c) ((X.tr y).take i)) :
    Relation.TransGen (DepStep L kernel X)
      (.thread (h0, Poll.nth X ((Mb.p2Full st).loc L c) h0 j), true)
      (.thread (y, i), false) := by
  have hy := Frame.lt_of_get hX hga
  have hcy : cta L y = c := named_cta ht hy hga rfl
  have hga' : At X y i ⟨pc, .arrive ((Mb.p2Full st).loc L (cta L y)) 0 1 true sc⟩ := by
    rw [hcy]; exact hga
  obtain ⟨hs, hss⟩ := (ht.ring.arrive hy hga' rfl).1
  have hsp := ht.soft.p2_gate hy hga' rfl
  simp only [arrs, polls, pre, hcy] at hsp
  exact (soft_reach hp hX ht hspin hcg ih hh0 hc0 hm0 hy hcy hs hss (lt_len_of_at hga)
    (by omega) .refl).2

set_option maxRecDepth 4000 in
include hp hX ht hspin in
/-- **The reuse paths of the three objects at every node.** -/
theorem reach_all {c : Nat} (hcg : c < L.grid) (st : Fin 2) :
    ∀ n ∈ Reach.nodes L X, ReachAt L X c st n := fun n hn =>
  Reach.joint hX (ι := PUnit) (fun _ n => ReachAt L X c st n) (fun n _ ih _ => by
    have ih' : ReachIH L X c st n := fun n' hn' hlt => ih n' hn' hlt ⟨⟩
    refine ⟨fun h hh hc hm x hx hxn j hj => ?_, fun h hh hc hm x hx hxn j hj => ?_,
      fun h hh hc hs hss => stepS hp hX ht hspin hcg ih' hh hc hs hss⟩
    · obtain ⟨-, ⟨pc, sc, hget⟩, harr⟩ := (pObj hp hX ht st hcg).S_rec hx
      subst hxn
      exact p_arrive_reach hp hX ht hspin hcg ih' hh hc hm hget (lt_of_lt_of_eq hj harr.symm)
    · obtain ⟨-, ⟨pc, sc, hget⟩, harr⟩ := (p2Obj hp hX ht st hcg).S_rec hx
      subst hxn
      exact p2_arrive_reach hp hX ht hspin hcg ih' hh hc hm hget
        (lt_of_lt_of_eq hj harr.symm)) ⟨⟩ n hn

end

end RingsTmem

open RingsTmem

/-! ## The reuse paths of the rounds -/

/-- **The reuse paths and gates of the S-full, P-full and second P objects** of every CTA and
stage: each waiter's polls precede, in the dependency order, the next uses' productions
(`Notify.Reach`, `Unit.Reach`), and each production of use `s ≥ 1` follows some poll of use
`s - 1` (`Notify.Gated`, `Unit.Gated`). They are the conclusion of the joint induction of
`MbarRing.Reach.joint` over the route facts of the MMA, softmax and correction lanes (old
`Protocol/P/Reach.lean`); see the change requests CR-7.T2 to CR-7.T5. -/
structure TmemReach (L : Launch) (X : Execution) : Prop where
  s_reach : ∀ (st : Fin 2) {g : Nat}, g < L.threads → (Mb.sFull st).Poller L g →
    Notify.Reach L kernel Assumptions.all X ((Mb.sFull st).loc L (cta L g))
      (commitLane L X (cta L g)) ((Mb.sFull st).loc L (cta L g)) 0 g
  s_gated : ∀ (st : Fin 2) (c : Nat), c < L.grid →
    Notify.Gated L kernel Assumptions.all X ((Mb.sFull st).loc L c) (commitLane L X c)
      ((Mb.sFull st).loc L c) 0
  p_reach : ∀ (st : Fin 2) {g : Nat}, g < L.threads → (Mb.pFull st).Poller L g →
    Unit.Reach L kernel Assumptions.all X ((Mb.pFull st).loc L (cta L g)) 256
      (pProd L (cta L g) st.val) 0 g
  p_gated : ∀ (st : Fin 2) (c : Nat), c < L.grid →
    Unit.Gated L kernel Assumptions.all X ((Mb.pFull st).loc L c) 256 (pProd L c st.val) 0
  p2_reach : ∀ (st : Fin 2) {g : Nat}, g < L.threads → (Mb.p2Full st).Poller L g →
    Unit.Reach L kernel Assumptions.all X ((Mb.p2Full st).loc L (cta L g)) 4
      (p2Prod L X (cta L g) st) 0 g
  p2_gated : ∀ (st : Fin 2) (c : Nat), c < L.grid →
    Unit.Gated L kernel Assumptions.all X ((Mb.p2Full st).loc L c) 4 (p2Prod L X c st) 0

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
include hp hX ht

set_option maxRecDepth 4000 in
/-- **The reuse paths and gates of the S-full, P-full and second P objects**, by the joint
induction (`RingsTmem.reach_all`). -/
theorem tmemReach (hspin : SpinAll X) : TmemReach L X := by
  have hb := hp.block
  have mma_lane : ∀ c, c < L.grid → c * L.block + 384 < L.threads ∧
      cta L (c * L.block + 384) = c ∧ IsMma L (c * L.block + 384) := fun c hc => by
    obtain ⟨h1, h2, h3⟩ := thread_of_tid hp hc (t := 384) (by omega)
    refine ⟨h1, h2, ?_⟩
    simp only [IsMma, warp]
    simp only [tid] at h3
    rw [h3]
  refine ⟨fun st g hg hpl => ?_, fun st c hc => ?_, fun st g hg hpl => ?_, fun st c hc => ?_,
    fun st g hg hpl => ?_, fun st c hc => ?_⟩
  · exact Reach.notify_reach hX (sObj hp hX ht st _) fun n hn =>
      (reach_all hp hX ht hspin (cta_lt hg) st n hn).s g hg rfl hpl.1 hpl.2
  · refine Notify.gated_of_paths (A := Assumptions.all) fun {i pc sp rank} hget hm _ hrec hpos => ?_
    obtain ⟨r, hr, hid⟩ := hrec
    obtain ⟨-, -, -, -, hn⟩ := Reach.notify_rec hX hr hid
    have hst := st.isLt
    obtain ⟨h1, h2, h3⟩ := thread_of_tid hp hc (t := 128 * st.val) (by omega)
    refine ⟨c * L.block + 128 * st.val, s_path hp hX ht hspin hc hget hm hn
      (fun n' hn' _ => (reach_all hp hX ht hspin hc st n' hn').p) rfl h1 h2 ?_ ?_ (by omega)⟩
    · simp only [IsSoft, warp]; simp only [tid] at h3; rw [h3]; omega
    · simp only [softStage, warp]; simp only [tid] at h3; rw [h3]; omega
  · exact Reach.unit_reach hX (pObj hp hX ht st (cta_lt hg)) fun n hn =>
      (reach_all hp hX ht hspin (cta_lt hg) st n hn).p g hg rfl hpl
  · obtain ⟨h1, h2, h3⟩ := mma_lane c hc
    exact Unit.gated_of_paths (A := Assumptions.all) fun {a i pc sc} he hpos =>
      ⟨_, p_arrive_reach hp hX ht hspin hc (fun n' hn' _ => reach_all hp hX ht hspin hc st
        n' hn') h1 h2 h3 he (by omega)⟩
  · exact Reach.unit_reach hX (p2Obj hp hX ht st (cta_lt hg)) fun n hn =>
      (reach_all hp hX ht hspin (cta_lt hg) st n hn).p2 g hg rfl hpl
  · obtain ⟨h1, h2, h3⟩ := mma_lane c hc
    exact Unit.gated_of_paths (A := Assumptions.all) fun {a i pc sc} he hpos =>
      ⟨_, p2_arrive_reach hp hX ht hspin hc (fun n' hn' _ => reach_all hp hX ht hspin hc st
        n' hn') h1 h2 h3 he (by omega)⟩

/-- **No record of an O-full object faults**: it takes one commit. -/
theorem faultFree_oFull (st : Fin 2) : FaultFreeOf L X (.oFull st) := by
  intro c
  refine (oObj hp hX ht st c).fault_free hX fun {i pc sp rank} he hm _ _ hn => ?_
  rw [o_first hX ht he hm] at hn
  omega

/-- **The shortfall of an O-full object.** -/
theorem shortfall_oFull (st : Fin 2) :
    ShortfallOf L X (.oFull st) := by
  intro g hg _ before hst hph
  exact notify_short hp hX ht (.oFull st) rfl (fun _ h => h) (fun _ => Iff.rfl)
    (fun _ h => h) (fun _ h => h) rfl rfl rfl hg (oReach hp hX ht st _ g)
    (faultFree_oFull hp hX ht st _) hst hph

/-- **No record of an S-full object faults.** -/
theorem faultFree_sFull (hspin : SpinAll X) (st : Fin 2) :
    FaultFreeOf L X (.sFull st) := by
  intro c
  by_cases hc : c < L.grid
  · exact (sObj hp hX ht st c).fault_free hX ((tmemReach hp hX ht hspin).s_gated st c hc)
  · rw [objects_nil_of_ge hX ht hc]
    simp

/-- **No record of a P-full object faults.** -/
theorem faultFree_pFull (hspin : SpinAll X) (st : Fin 2) :
    FaultFreeOf L X (.pFull st) := by
  intro c
  by_cases hc : c < L.grid
  · exact (pObj hp hX ht st hc).fault_free hX ((tmemReach hp hX ht hspin).p_gated st c hc)
  · rw [objects_nil_of_ge hX ht hc]
    simp

/-- **No record of a second P object faults.** -/
theorem faultFree_p2Full (hspin : SpinAll X) (st : Fin 2) :
    FaultFreeOf L X (.p2Full st) := by
  intro c
  by_cases hc : c < L.grid
  · exact (p2Obj hp hX ht st hc).fault_free hX ((tmemReach hp hX ht hspin).p2_gated st c hc)
  · rw [objects_nil_of_ge hX ht hc]
    simp

/-- **The shortfall of an S-full object.** -/
theorem shortfall_sFull (hspin : SpinAll X)
    (st : Fin 2) : ShortfallOf L X (.sFull st) := by
  intro g hg hpl before hst hph
  exact notify_short hp hX ht (.sFull st) rfl (fun _ h => h) (fun _ => Iff.rfl)
    (fun _ h => h) (fun _ h => h) rfl rfl rfl hg ((tmemReach hp hX ht hspin).s_reach st hg hpl)
    (faultFree_sFull hp hX ht hspin st _) hst hph

/-- **The shortfall of a P-full object.** -/
theorem shortfall_pFull (hspin : SpinAll X) (st : Fin 2) :
    ShortfallOf L X (.pFull st) := by
  intro g hg hpl before hst hph
  have hc := cta_lt hg
  exact unit_short hp hX ht (.pFull st) (pObj hp hX ht st hc) rfl (fun _ h => h) (fun _ h => h)
    rfl (pProd_spec hp hc st)
    (fun a => .inl (maker_plain rfl (fun _ h => nomatch h) (.inl (pProd_spec hp hc st a).2.2)))
    ((tmemReach hp hX ht hspin).p_reach st hg hpl)
    (faultFree_pFull hp hX ht hspin st _) hst hph

/-- **The shortfall of a second P object.** -/
theorem shortfall_p2Full (hspin : SpinAll X) (st : Fin 2) :
    ShortfallOf L X (.p2Full st) := by
  intro g hg hpl before hst hph
  have hc := cta_lt hg
  refine unit_short hp hX ht (.p2Full st) (p2Obj hp hX ht st hc) rfl (fun _ h => h)
    (fun _ h => h) rfl (fun a => ?_) (p2Prod_maker hp hX ht hc st)
    ((tmemReach hp hX ht hspin).p2_reach st hg hpl)
    (faultFree_p2Full hp hX ht hspin st _) hst hph
  obtain ⟨h1, h2, h3⟩ := p2Prod_spec (X := X) hp hc st a
  refine ⟨h1, h2, ?_, ?_⟩
  · simp only [IsSoft]; omega
  · simp only [softStage]; omega

/-! ## Hand-offs -/

/-- **The S-full hand-off**: a softmax poll of its stage's S-full object with `u` earlier
successful polls observes the notification of the committing lane's commit with `u` earlier
commits. -/
theorem s_observes (hspin : SpinAll X) (st : Fin 2) {h j pc p u : Nat}
    {acq : Bool} {sc : MbarScope}
    (he : X.get (h, j) = some ⟨pc, .wait ((Mb.sFull st).loc L (cta L h)) p true acq sc⟩)
    (hu : polls L X h j (.sFull st) = u) :
    ∃ i pc' sp rank, X.get (commitLane L X (cta L h), i) = some ⟨pc', .tc (.commit sp)⟩ ∧
      sp.mbar = (Mb.sFull st).loc L (cta L h) ∧
      TcCommit.target sp rank = some ((Mb.sFull st).loc L (cta L h)) ∧
      Iface.commits L X (commitLane L X (cta L h)) i (.sFull st) = u ∧
      rank ∈ X.tcNotified (commitLane L X (cta L h), i) ∧
      AsyncCopy.WaitObserves X (.async (commitLane L X (cta L h), i) (.tcNotify rank)) (h, j)
        ((Mb.sFull st).loc L (cta L h)) acq sc := by
  obtain ⟨hh, -, hpl, -⟩ := wait_of hX ht he
  have hcg := cta_lt hh
  obtain ⟨hcl, hcc, -⟩ := commitLane_spec hp ht (X := X) hcg
  obtain ⟨i, pc', sp, rank, hget, hm, htg, hc, hn, hw⟩ :=
    (sObj hp hX ht st (cta L h)).observes hX ((tmemReach hp hX ht hspin).s_reach st hh hpl) he
      (u := u) (by
      rw [← hu]; rfl)
  refine ⟨i, pc', sp, rank, hget, hm, htg, ?_, hn, hw⟩
  simp only [Iface.commits, pre, hcc]
  exact hc

/-- **The O-full hand-off**: a correction poll of a stage's O-full object observes the
notification of the committing lane's (only) commit to it. -/
theorem o_observes (st : Fin 2) {h j pc p : Nat} {acq : Bool}
    {sc : MbarScope}
    (he : X.get (h, j) = some ⟨pc, .wait ((Mb.oFull st).loc L (cta L h)) p true acq sc⟩) :
    ∃ i pc' sp rank, X.get (commitLane L X (cta L h), i) = some ⟨pc', .tc (.commit sp)⟩ ∧
      sp.mbar = (Mb.oFull st).loc L (cta L h) ∧
      TcCommit.target sp rank = some ((Mb.oFull st).loc L (cta L h)) ∧
      polls L X h j (.oFull st) = 0 ∧
      rank ∈ X.tcNotified (commitLane L X (cta L h), i) ∧
      AsyncCopy.WaitObserves X (.async (commitLane L X (cta L h), i) (.tcNotify rank)) (h, j)
        ((Mb.oFull st).loc L (cta L h)) acq sc := by
  set u := polls L X h j (.oFull st) with hu
  obtain ⟨i, pc', sp, rank, hget, hm, htg, hc, hn, hw⟩ :=
    (oObj hp hX ht st (cta L h)).observes hX (oReach hp hX ht st _ h) he (u := u) rfl
  refine ⟨i, pc', sp, rank, hget, hm, htg, ?_, hn, hw⟩
  rw [o_first hX ht hget hm] at hc
  exact hc.symm

/-- **The P-full hand-off**: an MMA lane's poll of a stage's P-full object with `q` earlier
successful polls synchronizes with every producer's arrival with `q` earlier arrivals. -/
theorem p_handoff (hspin : SpinAll X) (st : Fin 2) {c : Nat}
    (hc : c < L.grid) :
    MbarRing.UnitHandoff L X ((Mb.pFull st).loc L c) (fun g => ∃ a, g = pProd L c st.val a)
      (fun h => h < L.threads ∧ cta L h = c ∧ IsMma L h) 0 := by
  refine (pObj hp hX ht st hc).handoff hX (fun h ⟨hh, hcc, hm⟩ => ?_)
    (fun ⟨hh, hcc, _⟩ he => ?_) (fun {a h i j pc pc' p acq sc sc'} ⟨hh, hcc, _⟩ hi _ => ?_)
  · have := (tmemReach hp hX ht hspin).p_reach st hh hm
    rwa [hcc] at this
  · subst hcc
    exact (ht.ring.wait hh he rfl).2.1
  · obtain ⟨hl, hca, -⟩ := pProd_spec hp hc st a
    exact MbarRing.Unit.Gate.scopesMeet ⟨hl, hh, by simp only [cta] at hca hcc; omega⟩ _ _

end
end
end PTX.Kernels.TmlFa4Fwd.Proof.Protocol

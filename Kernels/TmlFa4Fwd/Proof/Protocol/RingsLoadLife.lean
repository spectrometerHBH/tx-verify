-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Protocol.RingsLoad
public import Kernels.TmlFa4Fwd.Proof.Protocol.SharedLife
public import Kernels.TmlFa4Fwd.Proof.Protocol.KvOrder

public section

/-! # The load rings' asynchronous operations are observed before their CTA exits

The `LifeObs` facts of `Protocol/SharedLife.lean` for the load rings (WP8's request):

* a K/V arrive-on (`life_arriveOn`): the loader lane's drain (`LdFacts.exit_kv`) polled the slot's
  empty object past the arrive-on's use, so the MMA warp's committing lane released the use, after
  polling the slot's full object for it (`MmaFacts.kv_release`); that poll observes every lane's
  arrive-on of the use (`KRing.full_observes`);
* a Q tensor load (`life_load_q`): warp 14's drain re-polls the stage-1 Q-empty object
  (`LdFacts.exit_q`), so the MMA lane polled the stage-1 Q-full object, and the stage-0 one before
  it (`QLife.q_order`, change request CR-7.L9); that poll observes the load (`KRing.full_observes`);
* a Bias tensor load (`biasSeen`): an exited lane-0 softmax thread polled every Bias arrival of
  warp 14 (`SoftFacts.exit_bias`);
* a stage-1 Q-empty or K/V-empty commit (`life_commit_q`, `life_commit_kv`): its release follows
  the MMA lane's poll of the full object, which observes the producers' use; a producer's drain
  re-polls the empty object past that use, observing the commit (`KRing.empty_observes`). The
  stage-0 Q-empty commit finishes through the commit-order assumption and the stage-1 drain.

`lifeObs_of` assembles `LifeObs` from these and the other rings' observations (S-full and O-full
commits, MMA completion: `Protocol/RingsTmem*`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Protocol
open PTX PTX.V5 PTX.V5.Domain PTX.MbarRing Iface AsyncCopy

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- Every commit targets rank 0 only (change request CR-7.10). -/
@[expose] def RankZero (L : Launch) (X : Execution) : Prop :=
  ∀ {g k e} {sp : TcCommit.Spec} {r : Fin 16} {l : Loc}, g < L.threads →
    At X g k e → e.kind = .tc (.commit sp) → TcCommit.target sp r = some l → r.val = 0

/-- Every commit targets rank 0 only (`RingFacts.commit_rank`). -/
theorem rankZero (ht : ThreadFacts L X) : RankZero L X := ht.ring.commit_rank

/-- **Every Bias tensor load of an exited CTA is observed** by a successful Bias-full poll of a
thread of the CTA (change request CR-7.L5). -/
@[expose] def BiasSeen (L : Launch) (X : Execution) : Prop :=
  ∀ {g k pc a} {sp : TensorCopy.Spec} {st : Fin 2}, g < L.threads →
    At X g k ⟨pc, .tensorIssue a sp⟩ → sp.mbar = (Mb.biasFull st).loc L (cta L g) →
    CtaExited L X (g / L.block) → Seen L X (.async (g, k) (.notify .load)) (g / L.block)

/-- **The MMA lanes' Q polls** (change request CR-7.L9, single-thread facts of the MMA machine):
a lane polls the stage-0 Q-full object before the stage-1 one, and each Q-full object at most once
(one tile per CTA). -/
structure QLife (L : Launch) (X : Execution) : Prop where
  q_order : ∀ {g k}, g < L.threads → IsMma L g → 1 ≤ polls L X g k (.qFull 1) →
    1 ≤ polls L X g k (.qFull 0)
  q_one : ∀ {g k} {st : Fin 2}, g < L.threads → IsMma L g → polls L X g k (.qFull st) ≤ 1

/-- The MMA lane's commit of Q-empty stage 0 is at the ordered site, and its next commit
releases stage 1 if the CTA exits. -/
@[expose] def QEmptyNext (L : Launch) (X : Execution) : Prop :=
  ∀ {g k pc} {sp : TcCommit.Spec}, At X g k ⟨pc, .tc (.commit sp)⟩ →
    sp.mbar = (Mb.qEmpty 0).loc L (cta L g) → CtaExited L X (g / L.block) →
    pc = 2537 ∧ ∃ j > k, ∃ pc' sp', At X g j ⟨pc', .tc (.commit sp')⟩ ∧
      sp'.mbar = (Mb.qEmpty 1).loc L (cta L g) ∧
      (∀ n, k < n → n < j → ¬ ∃ s, X.Commit (g, n) s)

/-- An exited CTA's thread ends with its exit. -/
theorem exit_at {c y : Nat} (hx : CtaExited L X c) (hy : y < L.threads) (hyc : cta L y = c) :
    ∃ pc, At X y ((X.tr y).length - 1) ⟨pc, .exit⟩ := by
  obtain ⟨pc, hl⟩ := hx y hy hyc
  exact ⟨pc, V5.Progress.exit_get hl⟩

/-- An event counted by `P` before position `K` counts in the prefix of `K`. -/
theorem count_lt_at {P : Event → Bool} {y k K : Nat} {e : Event} (he : At X y k e)
    (hP : P e = true) (hk : k < K) :
    ((X.tr y).take k).countP P + 1 ≤ ((X.tr y).take K).countP P := by
  have h1 := countP_take_le P (X.tr y) (show k + 1 ≤ K by omega)
  have he' : (X.tr y)[k]? = some e := he
  rw [List.take_add_one, he', Option.toList_some, List.countP_append] at h1
  simpa [hP] using h1

/-- An event before an exit at the trace's end is before it. -/
theorem lt_exit {y k pc : Nat} {e : Event} (he : At X y k e)
    (hx : At X y ((X.tr y).length - 1) ⟨pc, .exit⟩) (hne : e.kind ≠ .exit) :
    k < (X.tr y).length - 1 := by
  have hk := lt_len_of_at he
  rcases Nat.lt_or_ge k ((X.tr y).length - 1) with h | h
  · exact h
  · have hk' : k = (X.tr y).length - 1 := by omega
    rw [hk'] at he
    have h := he.symm.trans hx
    simp only [Option.some.injEq] at h
    exact absurd (by rw [h]) hne

/-- A count over a trace ending in an exit is its count before the exit. -/
theorem count_full_exit {P : Event → Bool} {y pc : Nat}
    (hx : At X y ((X.tr y).length - 1) ⟨pc, .exit⟩) (hP : P ⟨pc, .exit⟩ = false) :
    (X.tr y).countP P = ((X.tr y).take ((X.tr y).length - 1)).countP P := by
  have hl := lt_len_of_at hx
  have hx' : (X.tr y)[(X.tr y).length - 1]? = some ⟨pc, .exit⟩ := hx
  conv_lhs => rw [← List.take_length (l := X.tr y),
    show (X.tr y).length = (X.tr y).length - 1 + 1 by omega, List.take_add_one, hx']
  simp [hP]

/-- The rank by which a commit object counts a commit is the commit's, every rank being 0. -/
theorem rank_eq (hrank : RankZero L X) {g k pc u : Nat} {sp : TcCommit.Spec} {rank : Fin 16}
    {l l0 : Loc} (hg : g < L.threads) (hget : At X g k ⟨pc, .tc (.commit sp)⟩)
    (htg : TcCommit.target sp rank = some l) (hcm : Notify.cm X g l0 u = k) :
    Notify.rank X l g l0 u = rank := by
  have hex : ∃ r : Fin 16, ∃ pc sp, X.get (g, Notify.cm X g l0 u) = some ⟨pc, .tc (.commit sp)⟩ ∧
      TcCommit.target sp r = some l := ⟨rank, pc, sp, by rw [hcm]; exact hget, htg⟩
  unfold Notify.rank
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨pc', sp', hget', htg'⟩ := Classical.choose_spec hex
  rw [hcm] at hget'
  have h1 := hrank hg hget' rfl htg'
  have h2 := hrank hg hget rfl htg
  exact Fin.ext (by omega)

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
  (he : LoadExtra L X)
  (hspin : ∀ w pc l q ok acq sc, X.get w = some ⟨pc, .wait l q ok acq sc⟩ →
    ∃ exit, kernel.CanonicalSpin pc exit)
include hp hX ht

/-- **The phase of an empty object is at most the committing lane's commits.** -/
theorem empty_phase_le {b : Mb} (hb : CommitFam b) (c : Nat) {before : MBarrier.State}
    (hst : MBarrier.stateBefore (X.objects (b.loc L c)) (X.objects (b.loc L c)).length =
      some before) :
    before.phase ≤ (X.tr (elLane L X c 12)).countP (commitsTo (b.loc L c)) := by
  have O := notifyObj hp hX ht hb c
  exact phase_le_uses hX (N := 1) one_pos O.init O.noInval (no_increment hX ht _)
    (fun hk _ ha => (O.arrive_rec hk ha).1) (it := fun _ t => Notify.it X _ _ _ t)
    (fun hk hf ha => O.rec_S hk hf ha) (κ0 := {0}) (by simp)
    (fun x hx' => ⟨by simp [Fin.fin_one_eq_zero x.1], notify_count O hx'⟩) hst

/-- **A drained producer's polls of an empty object exceed the committing lane's polls of the
full object by at most one**: its polls are at most the empty object's phase plus one, the phase
at most the commits, and each commit follows a poll of the full object. -/
theorem drain_polls {b bF : Mb} (hb : CommitFam b) {y j0 pc0 : Nat} {cnt : Option Nat}
    (hy : y < L.threads) (hj0 : At X y j0 ⟨pc0, .bar barStart cnt .sync⟩)
    (hj : j0 + 1 < (X.tr y).length)
    (hrel : (X.tr (elLane L X (cta L y) 12)).countP (commitsTo (b.loc L (cta L y))) ≤
      okPolls (bF.loc L (cta L y)) (X.tr (elLane L X (cta L y) 12))) (K : Nat) :
    okPolls (b.loc L (cta L y)) ((X.tr y).take K) ≤
      okPolls (bF.loc L (cta L y)) (X.tr (elLane L X (cta L y) 12)) + 1 := by
  obtain ⟨before, hst, -⟩ := state_exists hp hX ht hy hj0 (Nat.lt_succ_self j0) hj b
  have h1 := polls_le_phase hp hX ht (g := y) hst
  have h2 := empty_phase_le hp hX ht hb (cta L y) hst
  have h3 := countP_take_le_all (okPoll (b.loc L (cta L y))) (X.tr y) K
  rw [hb.off] at h1
  simp only [okPolls] at h1 h3 hrel ⊢
  omega

omit hp hX in
/-- The barrier-0 event of an exited thread, passed. -/
theorem bar0_of_exit {y kx pc : Nat} (hy : y < L.threads) (hx : At X y kx ⟨pc, .exit⟩) :
    ∃ j0 pc0 cnt, At X y j0 ⟨pc0, .bar barStart cnt .sync⟩ ∧ j0 + 1 < (X.tr y).length := by
  obtain ⟨j0, hj0, pc0, cnt, hb0⟩ := ht.ring.exit_bar0 hy hx
  exact ⟨j0, pc0, cnt, hb0, by have := lt_len_of_at hx; omega⟩

omit hX in
/-- The committing lane's Q-empty commits follow its Q-full polls. -/
theorem q_rel (c : Nat) (hc : c < L.grid) (st : Fin 2) :
    (X.tr (elLane L X c 12)).countP (commitsTo ((Mb.qEmpty st).loc L c)) ≤
      okPolls ((Mb.qFull st).loc L c) (X.tr (elLane L X c 12)) := by
  obtain ⟨hcc, hccc, -⟩ := elLane_cta (X := X) hp hc (show 12 < 16 by decide)
  have := q_release_pre ht hcc st (X.tr (elLane L X c 12)).length
  simpa [hccc] using this

omit hX in
/-- The committing lane's K/V-empty commits follow its K/V-full polls. -/
theorem kv_rel (c : Nat) (hc : c < L.grid) (j : Fin 3) :
    (X.tr (elLane L X c 12)).countP (commitsTo ((Mb.kvEmpty j).loc L c)) ≤
      okPolls ((Mb.kvFull j).loc L c) (X.tr (elLane L X c 12)) := by
  obtain ⟨hcc, hccc, -⟩ := elLane_cta (X := X) hp hc (show 12 < 16 by decide)
  have := kv_release_pre ht hcc j (X.tr (elLane L X c 12)).length
  simpa [hccc] using this

include he hspin

set_option maxRecDepth 4000 in
/-- **A K/V arrive-on of an exited CTA is observed** by the MMA lane's K/V-full poll of its
use. -/
theorem life_arriveOn : ∀ i l noinc, X.AsyncArrive i l noinc → CtaExited L X (i.1 / L.block) →
    Seen L X (.async i .arriveOn) (i.1 / L.block) := by
  rintro ⟨y, k⟩ l noinc ⟨pc, hget⟩ hx
  simp only at hx ⊢
  have hy := Frame.lt_of_get hX hget
  obtain ⟨rfl, b, rfl, hon⟩ := ht.ring.arriveOn hy hget rfl
  obtain ⟨j, rfl⟩ : ∃ j, b = .kvFull j := by cases b <;> first | exact ⟨_, rfl⟩ | exact hon.elim
  have hld : IsLd L y := hon
  set c := cta L y with hcd
  have hc := cta_lt' hy
  obtain ⟨a, ha⟩ := kvProd_of hp hld
  obtain ⟨pcx, hxe⟩ := exit_at hx hy rfl
  have hkx := lt_exit hget hxe nofun
  obtain ⟨j0, pc0, cnt, hb0, hj0⟩ := bar0_of_exit ht hy hxe
  -- the use is below the MMA lane's polls of the full object
  set t := ((X.tr y).take k).countP (arriveOnTo ((Mb.kvFull j).loc L c)) with htd
  have h1 := count_lt_at (P := arriveOnTo ((Mb.kvFull j).loc L c)) hget (arriveOnTo_of rfl) hkx
  have h2 := ht.ld.exit_kv (j := j) hy hld hxe
  have h3 := drain_polls hp hX ht (commitFam_kv j) (bF := .kvFull j) hy hb0 hj0
    (kv_rel hp ht c hc j) ((X.tr y).length - 1)
  unfold arriveOns polls pre at h2
  have hu : t < okPolls ((Mb.kvFull j).loc L c) (X.tr (elLane L X c 12)) := by
    rw [← hcd] at h2 h3; omega
  -- the poll observes the arrive-on
  obtain ⟨-, hub⟩ := (kvRing hp hX ht he hspin j c).full_observes hX (b := 0) hu a
  obtain ⟨pcw, par, acq, sc, hw, -⟩ := Poll.nth_spec hu
  obtain ⟨hcc, hccc, -⟩ := elLane_cta (X := X) hp hc (show 12 < 16 by decide)
  have hit : (kvRing hp hX ht he hspin j c).itF a t = .async (y, k) .arriveOn := by
    show NoInc.it X ((Mb.kvFull j).loc L c) (kvProd L c) a t = _
    have ha' : kvProd L c a = y := ha.symm
    simp only [NoInc.it, NoInc.op, ha']
    rw [htd, V5.Core.nthEv_eq hget (arriveOnTo_of rfl)]
  rw [hit] at hub
  exact ⟨(elLane L X c 12, Poll.nth X ((Mb.kvFull j).loc L c) (elLane L X c 12) t),
    (Mb.kvFull j).loc L c, acq, sc, hcc, hccc, ⟨pcw, par, hw⟩, hub⟩

/-- **A Q tensor load of an exited CTA is observed** by the MMA lane's Q-full poll of its use:
warp 14's drain re-polls the stage-1 Q-empty object (`LdFacts.exit_q`), so the MMA lane polled the
stage-1 Q-full object, and so the stage-0 one before it (`QLife.q_order`). -/
theorem life_load_q (hQ : QLife L X) {y k pc a : Nat} {sp : TensorCopy.Spec} {st : Fin 2}
    (hget : At X y k ⟨pc, .tensorIssue a sp⟩) (hm : sp.mbar = (Mb.qFull st).loc L (cta L y))
    (hx : CtaExited L X (y / L.block)) :
    Seen L X (.async (y, k) (.notify .load)) (y / L.block) := by
  have hy := Frame.lt_of_get hX hget
  set c := cta L y with hcd
  have hc := cta_lt' hy
  have hw : warp L y = 14 := by
    obtain ⟨b, hb, hcp⟩ := ht.ring.issue hy hget rfl
    rw [hm] at hb
    obtain ⟨rfl, -⟩ := Mb.loc_inj hb
    exact hcp
  have hyl : y = elLane L X c 14 := by
    have := elected_lane hX ht hy hget (show namedMbar (Kind.tensorIssue a sp) = _ from
      congrArg some hm) rfl nofun
    rwa [hw] at this
  obtain ⟨pcx, hxe⟩ := exit_at hx hy rfl
  have hkx := lt_exit hget hxe nofun
  obtain ⟨j0, pc0, cnt, hb0, hj0⟩ := bar0_of_exit ht hy hxe
  set q := ((X.tr y).take k).countP (issuesTo ((Mb.qFull st).loc L c)) with hqd
  have hq2 : q < 2 := ht.ld.q_once hy hget hm
  have hiss : 0 < issues L X y ((X.tr y).length - 1) (.qFull st) := by
    have := count_lt_at (P := issuesTo ((Mb.qFull st).loc L c)) hget
      (by simp [issuesTo, hm]) hkx
    simp only [issues, pre, ← hcd]
    omega
  have h3 := (ht.ld.exit_q (st := st) hy hw hxe hiss).2
  have h4 := drain_polls hp hX ht (commitFam_q 1) (bF := .qFull 1) hy hb0 hj0
    (q_rel hp ht c hc 1) ((X.tr y).length - 1)
  simp only [polls, pre, ← hcd] at h3
  rw [← hcd] at h4
  obtain ⟨hcc, hccc, hccw⟩ := elLane_cta (X := X) hp hc (show 12 < 16 by decide)
  have h1q : 1 ≤ okPolls ((Mb.qFull 1).loc L c) (X.tr (elLane L X c 12)) := by
    simp only [okPolls] at h3 h4 ⊢
    omega
  have hu : q / 2 < okPolls ((Mb.qFull st).loc L c) (X.tr (elLane L X c 12)) := by
    have key : 1 ≤ okPolls ((Mb.qFull st).loc L c) (X.tr (elLane L X c 12)) := by
      fin_cases st
      · have := hQ.q_order hcc hccw (k := (X.tr (elLane L X c 12)).length)
          (by rw [polls, pre, hccc, ← hcd, List.take_length]; exact h1q)
        rw [polls, pre, hccc, ← hcd, List.take_length] at this
        exact this
      · exact h1q
    omega
  have hk3 : 1 + q % 2 < 3 := by omega
  obtain ⟨-, hub⟩ := (qRing hp hX ht he hspin st c).full_observes hX (b := 0) hu ⟨1 + q % 2, hk3⟩
  obtain ⟨pcw, par, acq, sc, hwt, -⟩ := Poll.nth_spec hu
  have hit : (qRing hp hX ht he hspin st c).itF ⟨1 + q % 2, hk3⟩ (q / 2) =
      .async (y, k) (.notify .load) := by
    show TmaUnits.it X ((Mb.qFull st).loc L c) (elLane L X c 14) 2 ⟨1 + q % 2, hk3⟩ (q / 2) = _
    simp only [TmaUnits.it, TmaUnits.op, ← hyl, show ¬ 1 + q % 2 = 0 by omega, ↓reduceIte,
      show 2 * (q / 2) + (1 + q % 2 - 1) = q by omega]
    rw [hqd, V5.Core.nthEv_eq hget (by simp [issuesTo, hm])]
  rw [hit] at hub
  exact ⟨(elLane L X c 12, Poll.nth X ((Mb.qFull st).loc L c) (elLane L X c 12) (q / 2)),
    (Mb.qFull st).loc L c, acq, sc, hcc, hccc, ⟨pcw, par, hwt⟩, hub⟩

/-- **A Bias tensor load of an exited CTA is observed** by a lane-0 softmax thread's Bias-full
poll of its use: an exited lane 0 has polled every Bias arrival of warp 14
(`SoftFacts.exit_bias`), and the load's use is below warp 14's arrivals (`LdFacts.copy_after`). -/
theorem biasSeen : BiasSeen L X := by
  intro y k pc a sp st hy hget hm hx
  set c := cta L y with hcd
  have hc := cta_lt' hy
  have hw : warp L y = 14 := by
    obtain ⟨b, hb, hcp⟩ := ht.ring.issue hy hget rfl
    rw [hm] at hb
    obtain ⟨rfl, -⟩ := Mb.loc_inj hb
    exact hcp
  have hyl : y = elLane L X c 14 := by
    have := elected_lane hX ht hy hget (show namedMbar (Kind.tensorIssue a sp) = _ from
      congrArg some hm) rfl nofun
    rwa [hw] at this
  set q := ((X.tr y).take k).countP (issuesTo ((Mb.biasFull st).loc L c)) with hqd
  have h1 := ht.ld.copy_after hy hget rfl hm
  have h2 := countP_take_le_all (arrivesOn ((Mb.biasFull st).loc L c)) (X.tr y) k
  simp only [issues, arrs, pre, arrivals, Mb.copiesPerArrive, ← hcd] at h1
  -- lane 0 of the stage's first softmax warp has exited, after polling every arrival
  obtain ⟨hbt, hbc, hbw, hbl⟩ := biasLane_facts (L := L) hp hc st ⟨0, by decide⟩
  set z := biasLane L c st.val ⟨0, by decide⟩ with hzd
  obtain ⟨pcx, hxe⟩ := exit_at hx hbt hbc
  have hsoft : IsSoft L z := by simp only [IsSoft, hbw]; omega
  have hss : (⟨softStage L z % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = st := by
    apply Fin.ext
    simp only [softStage, hbw]
    omega
  have h3 := ht.soft.exit_bias hbt hsoft hbl hxe hy hw hbc.symm
  rw [hss] at h3
  simp only [arrs, polls, pre, List.take_length, arrivals, hbc, ← hcd] at h3
  have h5 := countP_take_le_all (okPoll ((Mb.biasFull st).loc L c)) (X.tr z)
    ((X.tr z).length - 1)
  have hu : q / 2 < okPolls ((Mb.biasFull st).loc L c) (X.tr ((biasRing hp hX ht he hspin st
      c).cons ⟨0, by decide⟩)) := by
    show q / 2 < okPolls ((Mb.biasFull st).loc L c) (X.tr z)
    simp only [okPolls] at h3 h5 ⊢
    omega
  have hk3 : 1 + q % 2 < 3 := by omega
  obtain ⟨-, hub⟩ := (biasRing hp hX ht he hspin st c).full_observes hX hu ⟨1 + q % 2, hk3⟩
  obtain ⟨pcw, par, acq, sc, hwt, -⟩ := Poll.nth_spec hu
  have hit : (biasRing hp hX ht he hspin st c).itF ⟨1 + q % 2, hk3⟩ (q / 2) =
      .async (y, k) (.notify .load) := by
    show TmaUnits.it X ((Mb.biasFull st).loc L c) (elLane L X c 14) 2 ⟨1 + q % 2, hk3⟩ (q / 2) = _
    simp only [TmaUnits.it, TmaUnits.op, ← hyl, show ¬ 1 + q % 2 = 0 by omega, ↓reduceIte,
      show 2 * (q / 2) + (1 + q % 2 - 1) = q by omega]
    rw [hqd, V5.Core.nthEv_eq hget (by simp [issuesTo, hm])]
  rw [hit] at hub
  refine ⟨(z, Poll.nth X ((Mb.biasFull st).loc L c) z (q / 2)), (Mb.biasFull st).loc L c, acq, sc,
    hbt, ?_, ⟨pcw, par, hwt⟩, hub⟩
  exact hbc

/-- **Every tensor load of an exited CTA is observed** (the Q loads by the MMA lane, the Bias
loads by a lane-0 softmax thread). -/
theorem life_load (hQ : QLife L X) : ∀ i a (s : TensorCopy.Spec), X.TensorIssue i a s →
    CtaExited L X (i.1 / L.block) → Seen L X (.async i (.notify .load)) (i.1 / L.block) := by
  rintro ⟨y, k⟩ a sp ⟨pc, hget⟩ hx
  have hy := Frame.lt_of_get hX hget
  obtain ⟨b, hb, hcp⟩ := ht.ring.issue hy hget rfl
  cases b with
  | qFull st => exact life_load_q hp hX ht he hspin hQ hget hb hx
  | biasFull st => exact biasSeen hp hX ht he hspin hy hget hb hx
  | _ => exact hcp.elim

omit hp he hspin in
/-- The committing lane of a commit to an empty object is the MMA warp's election winner, and
the commit notifies only the object it names. -/
theorem empty_commit {b : Mb} (hb : CommitFam b) {g k pc : Nat} {sp : TcCommit.Spec}
    {rank : Fin 16} {l : Loc} (hget : At X g k ⟨pc, .tc (.commit sp)⟩)
    (hm : sp.mbar = b.loc L (cta L g)) (htg : TcCommit.target sp rank = some l) :
    g < L.threads ∧ g = elLane L X (cta L g) 12 ∧ l = b.loc L (cta L g) := by
  have hg := Frame.lt_of_get hX hget
  obtain ⟨b', hb', hcm, htg'⟩ := ht.ring.commit hg hget rfl
  rw [hm] at hb'
  obtain ⟨rfl, -⟩ := Mb.loc_inj hb'
  have hy := elected_lane hX ht hg hget (show namedMbar (Kind.tc (.commit sp)) = _ from
    congrArg some hm) hb.el nofun
  rw [hb.com L g hcm] at hy
  exact ⟨hg, hy, (htg' _ _ htg).trans hm⟩

/-- **A stage-1 Q-empty commit of an exited CTA is observed** by warp 14's drain poll of the
stage's empty object: the MMA lane polls the stage-1 Q-full object at most once (`QLife.q_one`),
so the commit is the first, and the drain polls the empty object twice (`LdFacts.exit_q`). -/
theorem life_commit_q (hrank : RankZero L X) (hQ : QLife L X) {g k pc : Nat}
    {sp : TcCommit.Spec} {rank : Fin 16} {l : Loc} (hget : At X g k ⟨pc, .tc (.commit sp)⟩)
    (hm : sp.mbar = (Mb.qEmpty 1).loc L (cta L g)) (htg : TcCommit.target sp rank = some l)
    (hx : CtaExited L X (g / L.block)) :
    Seen L X (.async (g, k) (.tcNotify rank)) (g / L.block) := by
  obtain ⟨hg, hgl, rfl⟩ := empty_commit hX ht (commitFam_q 1) hget hm htg
  set c := cta L g with hcd
  have hc := cta_lt' hg
  obtain ⟨hyt, hyc, hyw⟩ := elLane_cta (X := X) hp hc (show 14 < 16 by decide)
  set y := elLane L X c 14 with hyd
  -- the commit's use is below the MMA lane's polls of the full object, at most one
  set u := ((X.tr g).take k).countP (commitsTo ((Mb.qEmpty 1).loc L c)) with hud
  have hq := ht.mma.q_release hg hget rfl hm
  simp only [Iface.commits, polls, pre] at hq
  rw [← hcd] at hq
  have hu : u < okPolls ((Mb.qFull 1).loc L c) (X.tr (elLane L X c 12)) := by
    rw [← hgl]
    exact lt_of_lt_of_le hq (countP_take_le_all _ _ _)
  have hone := hQ.q_one (st := 1) (k := (X.tr g).length) hg (by
    rw [hgl]; exact (elLane_cta (X := X) hp hc (show 12 < 16 by decide)).2.2)
  rw [polls, pre, List.take_length, ← hcd] at hone
  rw [← hgl] at hu
  have hu0 : u = 0 := by omega
  -- warp 14 issued a stage-1 copy before its exit
  have hS := ((qRing hp hX ht he hspin 1 c).full_observes hX (b := 0) (hgl ▸ hu)
    ⟨1, by decide⟩).1
  obtain ⟨-, -, hcp⟩ := (tmaObj hp hX ht he (tmaFam_q 1) c).source hS
  obtain ⟨⟨pci, al, spi, hgeti, hmi⟩, -⟩ := hcp (by simp)
  obtain ⟨pcx, hxe⟩ := exit_at hx hyt hyc
  have hki := lt_exit hgeti hxe nofun
  have hiss : 0 < issues L X y ((X.tr y).length - 1) (.qFull 1) := by
    have := count_lt_at (P := issuesTo ((Mb.qFull 1).loc L c)) hgeti
      (by simp [issuesTo, hmi]) hki
    rw [issues, pre, hyc, hyd, ← hcd]
    omega
  have h2 := (ht.ld.exit_q (st := 1) hyt hyw hxe hiss).2
  have h4 := countP_take_le_all (okPoll ((Mb.qEmpty 1).loc L c)) (X.tr y)
    ((X.tr y).length - 1)
  rw [polls, pre, hyc, ← hcd] at h2
  have hE : u + 1 < okPolls ((Mb.qEmpty 1).loc L c) (X.tr y) := by
    simp only [okPolls] at h2 h4 ⊢
    omega
  obtain ⟨-, hub⟩ := (qRing hp hX ht he hspin 1 c).empty_observes hX (a := 0) hE 0
  obtain ⟨pcw, par, acq, sc, hwt, -⟩ := Poll.nth_spec hE
  have hcm : Notify.cm X (elLane L X c 12) ((Mb.qEmpty 1).loc L c) u = k := by
    rw [← hgl, hud]
    exact V5.Core.nthEv_eq hget (by simp [commitsTo, hm])
  have hit : (qRing hp hX ht he hspin 1 c).note 0 u = .async (g, k) (.tcNotify rank) := by
    show Notify.it X ((Mb.qEmpty 1).loc L c) (elLane L X c 12) ((Mb.qEmpty 1).loc L c) u = _
    have hcm' : Notify.cm X g ((Mb.qEmpty 1).loc L c) u = k := by rw [hgl]; exact hcm
    simp only [Notify.it, ← hgl, hcm', rank_eq hrank hg hget htg hcm']
  rw [hit] at hub
  exact ⟨(y, Poll.nth X ((Mb.qEmpty 1).loc L c) y (u + 1)), (Mb.qEmpty 1).loc L c, acq, sc,
    hyt, hyc, ⟨pcw, par, hwt⟩, hub⟩

set_option maxRecDepth 4000 in
/-- **A K/V-empty commit of an exited CTA is observed** by a loader lane's drain poll of the
slot's empty object past its use. -/
theorem life_commit_kv (hrank : RankZero L X) {g k pc : Nat} {sp : TcCommit.Spec}
    {rank : Fin 16} {l : Loc} {j : Fin 3} (hget : At X g k ⟨pc, .tc (.commit sp)⟩)
    (hm : sp.mbar = (Mb.kvEmpty j).loc L (cta L g)) (htg : TcCommit.target sp rank = some l)
    (hx : CtaExited L X (g / L.block)) :
    Seen L X (.async (g, k) (.tcNotify rank)) (g / L.block) := by
  obtain ⟨hg, hgl, rfl⟩ := empty_commit hX ht (commitFam_kv j) hget hm htg
  set c := cta L g with hcd
  have hc := cta_lt' hg
  set a : Fin 64 := ⟨0, by decide⟩
  obtain ⟨hyt, hyc, hyl⟩ := kvProd_facts hp hc a
  set y := kvProd L c a with hyd
  set u := ((X.tr g).take k).countP (commitsTo ((Mb.kvEmpty j).loc L c)) with hud
  have hq := ht.mma.kv_release hg hget rfl hm
  simp only [Iface.commits, polls, pre] at hq
  rw [← hcd] at hq
  have hu : u < okPolls ((Mb.kvFull j).loc L c) (X.tr (elLane L X c 12)) := by
    rw [← hgl]
    exact lt_of_lt_of_le hq (countP_take_le_all _ _ _)
  have hS := ((kvRing hp hX ht he hspin j c).full_observes hX (b := 0) hu a).1
  obtain ⟨-, ⟨pc', hget'⟩, hcnt', -⟩ := NoInc.S_rec (kvFullObj hp hX ht j c) hS
  have hge := countP_ge_of_at (P := arriveOnTo ((Mb.kvFull j).loc L c)) hget'
    (arriveOnTo_of rfl)
  simp only [NoInc.op] at hge hcnt'
  rw [← hyd] at hge hcnt'
  rw [hcnt'] at hge
  -- the lane's drain re-polls the empty object past the use
  obtain ⟨pcx, hxe⟩ := exit_at hx hyt hyc
  have h2 := ht.ld.exit_kv (j := j) hyt hyl hxe
  have h3 := count_full_exit (P := arriveOnTo ((Mb.kvFull j).loc L c)) hxe rfl
  have h4 := countP_take_le_all (okPoll ((Mb.kvEmpty j).loc L c)) (X.tr y)
    ((X.tr y).length - 1)
  simp only [arriveOns, polls, pre] at h2
  rw [hyc, ← hcd] at h2
  have hE : u + 1 < okPolls ((Mb.kvEmpty j).loc L c) (X.tr y) := by
    simp only [okPolls] at h2 h4 ⊢
    omega
  obtain ⟨-, hub⟩ := (kvRing hp hX ht he hspin j c).empty_observes hX (a := a) hE 0
  obtain ⟨pcw, par, acq, sc, hwt, -⟩ := Poll.nth_spec hE
  have hcm : Notify.cm X (elLane L X c 12) ((Mb.kvEmpty j).loc L c) u = k := by
    rw [← hgl, hud]
    exact V5.Core.nthEv_eq hget (by simp [commitsTo, hm])
  have hit : (kvRing hp hX ht he hspin j c).note 0 u = .async (g, k) (.tcNotify rank) := by
    show Notify.it X ((Mb.kvEmpty j).loc L c) (elLane L X c 12) ((Mb.kvEmpty j).loc L c) u = _
    have hcm' : Notify.cm X g ((Mb.kvEmpty j).loc L c) u = k := by rw [hgl]; exact hcm
    simp only [Notify.it, ← hgl, hcm', rank_eq hrank hg hget htg hcm']
  rw [hit] at hub
  exact ⟨(y, Poll.nth X ((Mb.kvEmpty j).loc L c) y (u + 1)), (Mb.kvEmpty j).loc L c, acq, sc,
    hyt, hyc, ⟨pcw, par, hwt⟩, hub⟩

end

/-- Observations of the S-full and O-full commit notifications of an exited CTA. -/
abbrev TmemCommitsSeen (L : Launch) (X : Execution) : Prop :=
  ∀ {g k pc} {sp : TcCommit.Spec} {rank : Fin 16} {l : Loc}, g < L.threads →
    At X g k ⟨pc, .tc (.commit sp)⟩ → TcCommit.target sp rank = some l →
    ((∃ st : Fin 2, sp.mbar = (Mb.sFull st).loc L (cta L g)) ∨
      ∃ st : Fin 2, sp.mbar = (Mb.oFull st).loc L (cta L g)) →
    CtaExited L X (g / L.block) → Seen L X (.async (g, k) (.tcNotify rank)) (g / L.block)

/-- Observations of the MMA completions of an exited CTA. -/
abbrev MmasSeen (L : Launch) (X : Execution) : Prop :=
  ∀ i d s acc mask, X.MmaIssue i d s acc mask → CtaExited L X (i.1 / L.block) →
    ∃ w acq ws, w.1 < L.threads ∧ w.1 / L.block = i.1 / L.block ∧
      AsyncCopy.AsyncObserved X i .mmaDone w acq ws

/-- **The shared-memory lifetime observations** (`LifeObs`), from the load rings and the other
rings' observations. -/
theorem lifeObs_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (he : LoadExtra L X)
    (hspin : ∀ w pc l q ok acq sc, X.get w = some ⟨pc, .wait l q ok acq sc⟩ →
      ∃ exit, kernel.CanonicalSpin pc exit)
    (hQ : QLife L X) (h0 : QEmptyNext L X) (ho : TmemCommitsSeen L X)
    (hmma : MmasSeen L X) : LifeObs L X where
  load := life_load hp hX ht he hspin hQ
  arriveOn := life_arriveOn hp hX ht he hspin
  commit := by
    rintro ⟨g, k⟩ sp rank l ⟨pc, hget⟩ htg hx
    have hg := Frame.lt_of_get hX hget
    obtain ⟨b, hb, hcm, -⟩ := ht.ring.commit hg hget rfl
    cases b with
    | qEmpty st =>
      match st with
      | ⟨0, _⟩ =>
        obtain ⟨rfl, j, hj, pc', sp', hget', hb', hnone⟩ := h0 hget hb hx
        have hg' := Frame.lt_of_get hX hget'
        obtain ⟨r, hr⟩ := ht.ring.commit_self hg' hget' rfl
        have hr' : r = rank := Fin.ext ((rankZero ht hg' hget' rfl hr).trans
          (rankZero ht hg hget rfl htg).symm)
        subst r
        have hs := life_commit_q hp hX ht he hspin (rankZero ht) hQ hget' hb' hr hx
        have hperformed := commit_seen_present hX hs
        have hA := hX.asm Assumptions.commitOrder
          (by simp [Assumptions.all, Assumptions.synchronization])
        have hnext : X.Commit (g, j) sp' := ⟨pc', hget'⟩
        have hprev := hA g k j 2537 sp rank hget (by decide) hj ⟨sp', hnext⟩ hnone hperformed
        have hn : CommitNext Assumptions.all X
            (.async (g, k) (.tcNotify rank)) (.async (g, j) (.tcNotify rank)) :=
          ⟨rfl, rfl, hj, hprev, hperformed, ⟨_, _, hget, by decide⟩,
            ⟨sp', hnext⟩, hnone⟩
        exact finished_of_next_commit hX hn hs hx
      | ⟨1, _⟩ =>
        exact finished_of_seen hX (.inr (.inr ⟨_, rfl⟩))
          (life_commit_q hp hX ht he hspin (rankZero ht) hQ hget hb htg hx) hx
    | kvEmpty j =>
      exact finished_of_seen hX (.inr (.inr ⟨_, rfl⟩))
        (life_commit_kv hp hX ht he hspin (rankZero ht) hget hb htg hx) hx
    | sFull st =>
      exact finished_of_seen hX (.inr (.inr ⟨_, rfl⟩))
        (ho hg hget htg (.inl ⟨st, hb⟩) hx) hx
    | oFull st =>
      exact finished_of_seen hX (.inr (.inr ⟨_, rfl⟩))
        (ho hg hget htg (.inr ⟨st, hb⟩) hx) hx
    | _ => exact hcm.elim
  mma := hmma

/-! ## The orders of the Q loads at a byte (`LoadOrders.q_unique`, `q_read`) -/

/-- **The load facts the byte orders use beyond `ThreadFacts`** (change requests CR-7.L6 to
CR-7.L8): an MMA follows its lane's winning of a full-mask election; a Q tensor copy has fewer than
two earlier copies on its Q-full object (each stage is filled once); a tensor copy writes its
issuer's CTA. -/
structure LoadPlaces (L : Launch) (X : Execution) : Prop where
  mma_elected : ∀ {g k e}, g < L.threads → At X g k e → isMmaEv e = true →
    ∃ j < k, ∃ pc inst, At X g j ⟨pc, .elect 4294967295 inst (lane L g)⟩
  q_once : ∀ {g k pc a} {sp : TensorCopy.Spec} {st : Fin 2}, g < L.threads →
    At X g k ⟨pc, .tensorIssue a sp⟩ → sp.mbar = (Mb.qFull st).loc L (cta L g) →
    issues L X g k (.qFull st) < 2
  q_box : ∀ {g k pc a x y z} {l : Loc} {sp : TensorCopy.Spec} {st : Fin 2}, g < L.threads →
    At X g k ⟨pc, .tensorIssue a sp⟩ → sp.mbar = (Mb.qFull st).loc L (cta L g) →
    TensorCopy.writeLoc sp x y z = some l →
    (qBoxLoc L (cta L g) st.val (issues L X g k (.qFull st))).addr ≤ l.addr ∧
      l.addr < (qBoxLoc L (cta L g) st.val (issues L X g k (.qFull st))).addr + 16384
  tma_cta : ∀ {g k pc a x y z l} {sp : TensorCopy.Spec}, g < L.threads →
    At X g k ⟨pc, .tensorIssue a sp⟩ → TensorCopy.writeLoc sp x y z = some l → l.cta = cta L g

/-- The fields of `LoadPlaces` are `ThreadFacts` fields (Iface batch 4). -/
theorem loadPlaces (ht : ThreadFacts L X) : LoadPlaces L X :=
  ⟨ht.mma.mma_elected, ht.ld.q_once, ht.ld.q_box, ht.ld.tma_cta⟩

theorem cover_load {i : EvId} {pc al : Nat} {s : TensorCopy.Spec}
    (he : X.get i = some ⟨pc, .tensorIssue al s⟩) {x y z : Nat} {l : Loc}
    (hl : TensorCopy.writeLoc s x y z = some l) : AsyncCovers X i (.write (.load x y z)) l :=
  ⟨{ loc := l, size := 1 }, true, ⟨rfl, s, al, ⟨pc, he⟩, hl, rfl⟩, ⟨rfl, rfl, le_rfl, by simp⟩⟩

/-- A tensor load writes distinct bytes at distinct slots. -/
theorem writeLoc_inj {sp : TensorCopy.Spec} {x y z x' y' z' : Nat} {l : Loc}
    (h : TensorCopy.writeLoc sp x y z = some l) (h' : TensorCopy.writeLoc sp x' y' z' = some l) :
    x = x' ∧ y = y' ∧ z = z' := by
  obtain ⟨s1, hs1, hl1⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨s2, hs2, hl2⟩ := Option.map_eq_some_iff.mp h'
  have hslot : s1 = s2 :=
    TensorTransfer.sharedByte_injective _ _ (congrArg Loc.addr (hl1.trans hl2.symm))
  obtain ⟨a1, a2, a3⟩ := TensorCopy.slotAt_coordinates hs1
  obtain ⟨b1, b2, b3⟩ := TensorCopy.slotAt_coordinates hs2
  subst hslot
  exact ⟨a1.symm.trans b1, a2.symm.trans b2, a3.symm.trans b3⟩

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
  (he : LoadExtra L X)
  (hspin : ∀ w pc l q ok acq sc, X.get w = some ⟨pc, .wait l q ok acq sc⟩ →
    ∃ exit, kernel.CanonicalSpin pc exit) (hP : LoadPlaces L X)
include hp hX ht he hspin hP

/-- **A Q copy's byte is before every QK MMA's read of it** (the Q-full hand-off). -/
theorem q_read {g k pc al x y z gm km idx u : Nat} {l : Loc} {sp : TensorCopy.Spec} {st : Fin 2}
    {j : Fin 8} (hget : At X g k ⟨pc, .tensorIssue al sp⟩)
    (hw : TensorCopy.writeLoc sp x y z = some l) (hm : sp.mbar = (Mb.qFull st).loc L (cta L g))
    (hQ : Tm.Qk L X gm km st.val u j) (hr : AsyncCovers X (gm, km) (.mmaRead false idx) l)
    (hlc : l.cta = cta L gm) :
    modelCausality L X l (.async (g, k) (.write (.load x y z)))
      (.async (gm, km) (.mmaRead false idx)) := by
  have hg := Frame.lt_of_get hX hget
  obtain ⟨pcm, da, db, hme⟩ := hQ.issue
  have hgm := Frame.lt_of_get hX hme
  have hcc : cta L g = cta L gm := (hP.tma_cta hg hget hw).symm.trans hlc
  set c := cta L gm with hc
  -- the MMA lane and the loader lane are the election winners
  have hwm : warp L gm = 12 := ht.mma.mma_role hgm hme rfl
  obtain ⟨jm, -, pce, inst, hel⟩ := hP.mma_elected hgm hme rfl
  have hgm' : gm = elLane L X c 12 := by rw [← hwm]; exact elLane_eq hX hgm hel
  have hnm : namedMbar (Kind.tensorIssue al sp) = some ((Mb.qFull st).loc L (cta L g)) :=
    congrArg some hm
  have hgw := elected_lane hX ht hg hget hnm rfl nofun
  obtain ⟨b', hb', hcp⟩ := ht.ring.issue hg hget rfl
  rw [hm] at hb'
  obtain ⟨rfl, -⟩ := Mb.loc_inj hb'
  have hw14 : warp L g = 14 := hcp
  rw [hw14, hcc] at hgw
  -- the copy is item `n + 1` of use 0
  set n := issues L X g k (.qFull st) with hn
  have hn2 : n < 2 := hP.q_once hg hget hm
  have hop : TmaUnits.op X ((Mb.qFull st).loc L c) (elLane L X c 14) 2
      ⟨n + 1, by omega⟩ 0 = (g, k) := by
    simp only [TmaUnits.op, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, Nat.mul_zero, Nat.zero_add]
    rw [← hgw]
    have := nthEv_eq (p := issuesTo ((Mb.qFull st).loc L c)) hget (by
      simp [issuesTo, hm, hcc])
    rw [← this]
    congr 1
    simp only [hn, Iface.issues, pre, hcc]
  -- the MMA lane's first Q-full poll observes it
  have hq := hQ.q
  have hpl : 0 + 1 ≤ okPolls ((Mb.qFull st).loc L c) ((X.tr gm).take km) := by
    have : (Mb.qFull st).loc L c = Tm.bar L (gm / L.block) (8 * st.val) := rfl
    rw [this, hq]
  have hlt : 0 < okPolls ((Mb.qFull st).loc L c) (X.tr gm) :=
    lt_of_lt_of_le hpl ((List.take_sublist _ _).countP_le)
  have hlt' : 0 < okPolls ((Mb.qFull st).loc L c) (X.tr (elLane L X c 12)) := hgm' ▸ hlt
  obtain ⟨-, hU⟩ := (qRing hp hX ht he hspin st c).full_observes hX (b := 0) (u := 0) hlt'
    ⟨n + 1, by omega⟩
  change MBarrier.UpdateBeforeWait _ (TmaUnits.it X ((Mb.qFull st).loc L c) (elLane L X c 14) 2
    ⟨n + 1, by omega⟩ 0) (.thread (elLane L X c 12, Poll.nth X ((Mb.qFull st).loc L c)
      (elLane L X c 12) 0)) at hU
  rw [show TmaUnits.it X ((Mb.qFull st).loc L c) (elLane L X c 14) 2 ⟨n + 1, by omega⟩ 0 =
    .async (g, k) (.notify .load) by simp [TmaUnits.it, hop]] at hU
  rw [← hgm'] at hU
  obtain ⟨pcw, par, acq, sc, hwe, -⟩ := Poll.nth_spec hlt
  have hacq : acq = true := (ht.ring.wait hgm hwe rfl).2.1
  subst hacq
  have hjk : Poll.nth X ((Mb.qFull st).loc L c) gm 0 < km := Poll.nth_lt hpl
  -- the copy's notification
  obtain ⟨ii, jj, r, w', phase, hrec, hid, -⟩ := id hU
  have hpres := object_record_present hX.tma (List.mem_of_getElem? hrec)
  rw [hid] at hpres
  obtain ⟨o, ho, hno⟩ := id hpres
  obtain ⟨⟨addr, pco, hio⟩, -⟩ := hX.tensor _ o ho
  have hos : o.spec = sp := by
    rw [hget] at hio
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tensorIssue.injEq] at hio
    exact hio.2.2.symm
  have hsame : SameCta L g gm := ⟨hg, hgm, hcc⟩
  refine ⟨.inl hsame, .direct ⟨cover_load hget hw, hr, .inl ⟨(gm, Poll.nth X
    ((Mb.qFull st).loc L c) gm 0), .inr ⟨sc, ⟨_, _, ⟨rfl, o, addr, ho, ⟨pco, hio⟩,
      by rw [hos, hm, hcc], hno⟩, ⟨⟨pcw, par, hwe⟩, hU⟩⟩, ScopesMeet.of_sameCta hsame⟩, ?_⟩⟩⟩
  exact .single (.inl (po_of_source_not_access rfl hjk (lt_len_of_at hme)
    (by simp [hwe, Event.acc])))
omit hp he hspin hP in
/-- A Q tensor copy is the election winner of warp 14's. -/
theorem q_lane {g k pc al : Nat} {sp : TensorCopy.Spec} {st : Fin 2} (hg : g < L.threads)
    (hget : At X g k ⟨pc, .tensorIssue al sp⟩) (hm : sp.mbar = (Mb.qFull st).loc L (cta L g)) :
    g = elLane L X (cta L g) 14 := by
  have hgw := elected_lane hX ht hg hget (congrArg some hm : namedMbar
    (Kind.tensorIssue al sp) = _) rfl nofun
  obtain ⟨b', hb', hcp⟩ := ht.ring.issue hg hget rfl
  rw [hm] at hb'
  obtain ⟨rfl, -⟩ := Mb.loc_inj hb'
  have hw14 : warp L g = 14 := hcp
  rw [hw14] at hgw
  exact hgw

omit hp he hspin in
/-- **A byte of a Q stage is written by one tensor-load byte** (each Q stage is filled once). -/
theorem q_unique {g k pc al x y z g' k' pc' al' x' y' z' : Nat} {l : Loc}
    {sp sp' : TensorCopy.Spec} {st st' : Fin 2} (hget : At X g k ⟨pc, .tensorIssue al sp⟩)
    (hget' : At X g' k' ⟨pc', .tensorIssue al' sp'⟩) (hw : TensorCopy.writeLoc sp x y z = some l)
    (hw' : TensorCopy.writeLoc sp' x' y' z' = some l)
    (hm : sp.mbar = (Mb.qFull st).loc L (cta L g))
    (hm' : sp'.mbar = (Mb.qFull st').loc L (cta L g')) :
    (Ref.async (g, k) (.write (.load x y z)) : Ref) =
      .async (g', k') (.write (.load x' y' z')) := by
  have hg := Frame.lt_of_get hX hget
  have hg' := Frame.lt_of_get hX hget'
  have hcc : cta L g = cta L g' := (hP.tma_cta hg hget hw).symm.trans (hP.tma_cta hg' hget' hw')
  have h1 := hP.q_box hg hget hm hw
  have h2 := hP.q_box hg' hget' hm' hw'
  have n1 := hP.q_once hg hget hm
  have n2 := hP.q_once hg' hget' hm'
  have hs1 := st.isLt
  have hs2 := st'.isLt
  simp only [qBoxLoc, Sh.base, Nat.mod_eq_of_lt hs1, Nat.mod_eq_of_lt hs2] at h1 h2
  have hst : st = st' := Fin.ext (by omega)
  subst hst
  have hnn : issues L X g k (.qFull st) = issues L X g' k' (.qFull st) := by omega
  have hgg : g = g' := by rw [q_lane hX ht hg hget hm, q_lane hX ht hg' hget' hm', hcc]
  subst hgg
  have hkk : k = k' := nthEv_unique (p := issuesTo ((Mb.qFull st).loc L (cta L g))) hget
    (by simp [issuesTo, hm]) hget' (by simp [issuesTo, hm']) hnn
  subst hkk
  have hee : (some ⟨pc, .tensorIssue al sp⟩ : Option Event) = some ⟨pc', .tensorIssue al' sp'⟩ :=
    hget.symm.trans hget'
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tensorIssue.injEq] at hee
  obtain ⟨-, -, rfl⟩ := hee
  obtain ⟨rfl, rfl, rfl⟩ := writeLoc_inj hw hw'
  rfl

end

/-- **The orders of the load rings at a byte** (`LoadOrders`, WP8's request): the Q fields from
the Q ring (`q_unique`, `q_read`); the K/V and Bias fields (`LoadOrdersRest`) are premises,
pending change requests CR-7.L10 (per-slot K/V ordinals and the rows of a packet: `row_row`,
`row_mma`), CR-7.L11 (Bias boxes: `bias_tma`) and CR-7.L12 (Bias readers' lockstep and proxy
fence: `bias_rd`). -/
structure LoadOrdersRest (L : Launch) (X : Execution) : Prop where
  row_row : ∀ {y jc pc sp y' jc' pc' sp' l}, IsLd L y → IsLd L y' →
    At X y jc ⟨pc, .copy sp⟩ → At X y' jc' ⟨pc', .copy sp'⟩ → sp.dst.Covers l →
    sp'.dst.Covers l → (y, jc) ≠ (y', jc') →
    modelCausality L X l (.async (y, jc) (.write .copy)) (.async (y', jc') (.write .copy)) ∨
      modelCausality L X l (.async (y', jc') (.write .copy)) (.async (y, jc) (.write .copy))
  row_mma : ∀ {y jc pc sp g k idx l}, IsLd L y → At X y jc ⟨pc, .copy sp⟩ → sp.dst.Covers l →
    IsMma L g → AsyncCovers X (g, k) (.mmaRead true idx) l →
    modelCausality L X l (.async (y, jc) (.write .copy)) (.async (g, k) (.mmaRead true idx)) ∨
      modelCausality L X l (.async (g, k) (.mmaRead true idx)) (.async (y, jc) (.write .copy))
  bias_tma : ∀ {g k pc al sp x y z g' k' pc' al' sp' x' y' z' l} {st st' : Fin 2},
    At X g k ⟨pc, .tensorIssue al sp⟩ → At X g' k' ⟨pc', .tensorIssue al' sp'⟩ →
    TensorCopy.writeLoc sp x y z = some l → TensorCopy.writeLoc sp' x' y' z' = some l →
    sp.mbar = (Mb.biasFull st).loc L (cta L g) → sp'.mbar = (Mb.biasFull st').loc L (cta L g') →
    (Ref.async (g, k) (.write (.load x y z)) : Ref) ≠ .async (g', k') (.write (.load x' y' z')) →
    modelCausality L X l (.async (g, k) (.write (.load x y z)))
        (.async (g', k') (.write (.load x' y' z'))) ∨
      modelCausality L X l (.async (g', k') (.write (.load x' y' z')))
        (.async (g, k) (.write (.load x y z)))
  bias_rd : ∀ {g k pc al sp x y z h i pc' a bs l} {st : Fin 2},
    At X g k ⟨pc, .tensorIssue al sp⟩ → TensorCopy.writeLoc sp x y z = some l →
    sp.mbar = (Mb.biasFull st).loc L (cta L g) → IsSoft L h → At X h i ⟨pc', .rd a bs⟩ →
    BiasRdAt L h a → a.Covers l →
    modelCausality L X l (.async (g, k) (.write (.load x y z))) (.thread (h, i)) ∨
      modelCausality L X l (.thread (h, i)) (.async (g, k) (.write (.load x y z)))

/-- **`LoadOrders`** from the Q ring and the K/V and Bias orders. -/
theorem loadOrders (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (he : LoadExtra L X)
    (hspin : ∀ w pc l q ok acq sc, X.get w = some ⟨pc, .wait l q ok acq sc⟩ →
      ∃ exit, kernel.CanonicalSpin pc exit)
    (hR : LoadOrdersRest L X) : LoadOrders L X where
  row_row := hR.row_row
  row_mma := hR.row_mma
  q_unique hget hget' hw hw' hm hm' := q_unique hX ht (loadPlaces ht) hget hget' hw hw' hm hm'
  q_read hget hw hm hQ hr hlc := q_read hp hX ht he hspin (loadPlaces ht) hget hw hm hQ hr hlc
  bias_tma := hR.bias_tma
  bias_rd := hR.bias_rd

end
end PTX.Kernels.TmlFa4Fwd.Proof.Protocol

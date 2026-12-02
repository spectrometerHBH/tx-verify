-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Progress.Cluster
public import Lemmas.Hw.Step.CtaBarNamed
public import Lemmas.Hw.Step.ExitLast
public import Kernels.Fp16Gemm8192.Proof.Support
public import Lemmas.Hw.Step.SetMaxNReg
public import Lemmas.Hw.Step.RegIssue

public section

section
/-! # The times of a group's barrier arrivals in the rank table

A consumer's arrivals on its group's CLC barrier and output barrier are counted along its trace
from its accumulator polls and its site (`ThreadFacts.cons_bars`). The rank table puts the
`(m + 1)`-th arrival on the CLC barrier at the barrier site of block `m` (`clcBarTime`), and the
`(m + 1)`-th arrival on the output barrier at the slice's barrier site (`outBarTime`). A consumer
outside its exit stage that has made at most `m` arrivals has its next event at or before that
time (`bar_vtime_le`); one that has made more is after it (`bar_vtime_lt`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

/-- The time of the `(m + 1)`-th arrival on a group's CLC barrier: its site in block `m`. -/
@[expose] def clcBarTime (m : Nat) : Nat := blockAt m + 50

/-- The time of the `(m + 1)`-th arrival on a group's output barrier: the first or second barrier
of slice `(m % 16) / 2` of the epilogue of tile `m / 16`. -/
@[expose] def outBarTime (m : Nat) : Nat := blockAt (m / 16) + 4282 + 32 * (m % 16) + 2 * (m % 2)

/-- The arrival counts of a consumer's state after `T` successful accumulator-full polls: the
relation `ThreadFacts.cons_bars` gives for the CLC barrier (`clc`) or the output barrier. -/
@[expose] def BarFact (clc : Bool) (c : Consumer.D) (T n : Nat) : Prop :=
  if clc then n + c.clcHold + Consumer.holds c = T + Consumer.tileOpen c
  else n + 16 * (Consumer.holds c + c.inEpi) = 16 * T + c.outPhase

/-- The time of the `(m + 1)`-th arrival on a barrier of the kind. -/
@[expose] def barTime (clc : Bool) (m : Nat) : Nat := if clc then clcBarTime m else outBarTime m

theorem outPhase_le (c : Consumer.D) : c.outPhase ≤ 16 * c.inEpi := by
  unfold Consumer.D.outPhase Consumer.D.inEpi
  cases hs : c.site <;> simp <;> omega

/-- A consumer outside its exit stage that has made at most `m` arrivals on a barrier has its next
event at or before the barrier's `(m + 1)`-th arrival. -/
theorem bar_vtime_le {clc : Bool} {c : Consumer.D} {T n m : Nat}
    (hx : Consumer.exitOff c = none) (hT : c.started + Consumer.holds c ≤ T)
    (hn : BarFact clc c T n) (hm : n ≤ m) : Consumer.vtime T c ≤ barTime clc m := by
  unfold BarFact barTime at *
  unfold Consumer.D.clcHold Consumer.holds Consumer.tileOpen Consumer.D.started Consumer.D.inEpi
    Consumer.D.outPhase Consumer.vtime Consumer.exitOff clcBarTime outBarTime blockAt blockSpan at *
  cases hs : c.site <;> cases clc <;> simp [hs] at * <;> omega

/-- A consumer outside its exit stage that has made more than `m` arrivals on a barrier has its
next event after the barrier's `(m + 1)`-th arrival. -/
theorem bar_vtime_lt {clc : Bool} {c : Consumer.D} {T n m : Nat}
    (hx : Consumer.exitOff c = none) (hs0 : c.site ≠ .setMaxReg)
      (hT : c.started + Consumer.holds c ≤ T)
    (hn : BarFact clc c T n) (hm : m + 1 ≤ n) : barTime clc m < Consumer.vtime T c := by
  unfold BarFact barTime at *
  unfold Consumer.D.clcHold Consumer.holds Consumer.tileOpen Consumer.D.started Consumer.D.inEpi
    Consumer.D.outPhase Consumer.vtime Consumer.exitOff clcBarTime outBarTime blockAt blockSpan at *
  cases hs : c.site <;> cases clc <;> simp [hs] at * <;> omega

end

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end

section
/-! # The blocker of a named barrier wait: a participant that has not arrived

A consumer `g` whose last event is its `N`-th arrival on its group's barrier (the CLC barrier or the
output barrier), not released, and a thread `h` of the same warp group of the same CTA with fewer
arrivals on it (`bar_lag_blocker`). The thread `h` is a thread of `g`'s cluster, which has not
exited (the cluster's exit would have made `g`'s two cluster arrivals), so it is not canceled and
pending. Its next event is earlier in the rank table:

* outside its exit stage, it has made at most `N - 1` arrivals, so its time is at most that of the
  barrier's `N`-th arrival, below `g`'s (`bar_vtime_le`, `bar_vtime_lt`);
* in its exit stage it has read, as its last response, a response claiming no CTA, after a
  successful poll that `g`, which has polled at least `N` times and read the same response
  (`AllResponsesAgree`), also made and then read as claiming (`ThreadFacts.cons_claims`): a
  contradiction. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The id of a group's CLC barrier (`clc`) or output barrier. -/
@[expose] def barId (clc : Bool) (q : Nat) : Nat := if clc then q + 1 else q + 10

/-- A trace's arrivals on its group's barrier. -/
@[expose] def barCount (clc : Bool) (q : Nat) (es : List Event) : Nat :=
  es.countP (Execution.isBarId (barId clc q))

theorem holds_le_tileOpen (c : Consumer.D) : Consumer.holds c ≤ Consumer.tileOpen c := by
  unfold Consumer.holds Consumer.tileOpen
  cases c.site <;> simp

/-- **A consumer's barrier arrivals** at its trace's end, for the group's barrier of the kind. -/
theorem barFact_of (ht : ThreadFacts L X) {h q : Nat} {c : Consumer.D} (clc : Bool)
    (hh : h < L.threads) (hσ : V5.Frame.stateAt (code L) X h (X.tr h).length =
      some (some (.inr (.cons c))))
    (hq : Consumer.tidOf L h / 32 / 4 = q) :
    BarFact clc c (consCount L h (X.tr h)) (barCount clc q (X.tr h)) ∧
      c.started + Consumer.holds c ≤ consCount L h (X.tr h) := by
  obtain ⟨h1, h2, h3⟩ := ht.cons_bars hh hσ
  refine ⟨?_, h3⟩
  cases clc
  · simp only [BarFact, barCount, barId, Bool.false_eq_true, ↓reduceIte]
    rw [← hq]
    rw [Consumer.outBars_eq] at h2
    exact h2
  · simp only [BarFact, barCount, barId, ↓reduceIte]
    rw [← hq]
    exact h1

/-- A trace's successful polls of a barrier before a position are at most those of the trace. -/
theorem okPolls_take_le' (m : Loc) (es : List Event) (k : Nat) :
    okPolls m (es.take k) ≤ okPolls m es :=
  (List.take_sublist k es).countP_le

/-- The successful polls up to just after a poll are one more than those before it. -/
theorem okPolls_take_succ' (m : Loc) (es : List Event) {j : Nat} {e : Event}
    (hj : es[j]? = some e) :
    okPolls m (es.take (j + 1)) = okPolls m (es.take j) + (if okPoll m e then 1 else 0) := by
  rw [List.take_add_one, hj]
  exact okPolls_snoc m _ e

/-- A consumer in an exit-stage site has no tile open, and holds no accumulator and no response. -/
theorem exit_counts (c : Consumer.D) (hx : Consumer.exitOff c ≠ none) :
    Consumer.tileOpen c = 0 ∧ Consumer.holds c = 0 ∧ c.clcHold = 0 ∧ c.inEpi = 0 ∧
      c.outPhase = 0 := by
  unfold Consumer.exitOff at hx
  unfold Consumer.tileOpen Consumer.holds Consumer.D.clcHold Consumer.D.inEpi Consumer.D.outPhase
  cases hs : c.site <;> simp_all

/-- **A consumer in its exit stage cannot be behind a consumer that has polled further.** Its
response polls are `T`; a consumer `g` of its cluster with more than `T` successful response polls
has read a claiming response at the poll the exit stage's consumer read as claiming no CTA. -/
theorem exit_excluded (ht : ThreadFacts L X) (hagree : AllResponsesAgree L X) {g h : Nat}
    {cg ch : Consumer.D} (hg : g < L.threads) (hh : h < L.threads)
    (hsame : h / L.block / 2 = g / L.block / 2)
    (hσg : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.cons cg))))
    (hσh : V5.Frame.stateAt (code L) X h (X.tr h).length = some (some (.inr (.cons ch))))
    (hx : Consumer.exitOff ch ≠ none)
    (hlt : consCount L h (X.tr h) <
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g))
    (hub : ¬ HasUb X) : False := by
  have hub' : ∀ k pc f, X.get (h, k) ≠ some ⟨pc, .ub f⟩ :=
    fun k pc f hk => hub ⟨(h, k), pc, f, hk⟩
  obtain ⟨hx1, hx2, -⟩ := exit_counts ch hx
  have hcons := ht.cons_tiles hh hub' hσh
  rw [hx1, hx2] at hcons
  obtain ⟨j, pc, p, acq, sc, pcr, src, bs, rr, hwj, hrj, hsf, hresp, hcl2⟩ :=
    ht.cons_exit_read hh hσh hx
  have hpoll_j : okPoll (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩)
      ⟨pc, .wait (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) p true acq sc⟩ = true := by
    simp [okPoll, sourceWaitSuccess]
  have hjk := okPolls_take_succ' (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) (X.tr h) hwj
  rw [hpoll_j] at hjk
  simp only [ite_true] at hjk
  have hle := okPolls_take_le' (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) (X.tr h) (j + 1)
  -- the poll of `g` with the same ordinal, which is not `g`'s latest
  have hr_lt : okPolls (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) ((X.tr h).take j) + 1 <
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) := by
    omega
  obtain ⟨jm, e, hjm, hokm, hordm⟩ := NamedBar.exists_ordinal
    (okPoll (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩)) (X.tr g)
    (r := okPolls (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) ((X.tr h).take j))
    (show _ < okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) by omega)
  obtain ⟨pcm, km⟩ := e
  obtain ⟨pm, acqm, scm, hkm⟩ := okPoll_wait_form hokm
  dsimp only at hkm
  subst hkm
  -- another poll follows it, so its read is in the trace
  have hnext : jm + 1 < (X.tr g).length := by
    by_contra hnl
    push Not at hnl
    have h1 := okPolls_take_succ' (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) hjm
    have h2 : okPoll (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩)
        ⟨pcm, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) pm true acqm scm⟩ = true := hokm
    rw [h2, List.take_of_length_le hnl] at h1
    simp only [ite_true] at h1
    have h3 : okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take jm) =
        okPolls (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) ((X.tr h).take j) := hordm
    omega
  obtain ⟨pcr2, src2, bs2, hrd2, hsf2⟩ := ht.poll_read hg (j := jm) (pc := pcm) (p := pm)
    (acq := acqm) (sc := scm) hjm hnext
  have hordeq : okPolls (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) ((X.tr h).take j) =
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take jm) := hordm.symm
  have hbs := hagree (g / L.block / 2) h g j jm pc pcm p pm pcr pcr2 acq acqm sc scm src src2 bs
    bs2 hsame rfl hwj hjm hordeq hrj hsf hrd2 hsf2
  subst hbs
  have hlt' : okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take jm) + 1 <
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) := by
    rw [← hordeq]
    exact hr_lt
  exact hcl2 (ht.cons_claims hg hσg jm pcm pm acqm scm pcr2 src2 bs rr
    (by rw [List.take_length]; exact hjm) (by rw [List.take_length]; exact hrd2) hsf2 hresp
    (by rw [List.take_length]; exact hlt'))

theorem barTime_ge (clc : Bool) (m : Nat) : 114 ≤ barTime clc m := by
  cases clc
  · simp [barTime, outBarTime, blockAt, blockSpan]; omega
  · simp [barTime, clcBarTime, blockAt, blockSpan]

/-- **A participant of a group's barrier that has made fewer arrivals blocks the thread that has
made `N`.** A thread `h` of the warp group of a consumer `g`, in `g`'s CTA, whose arrivals on the
group's barrier are fewer than the `N` of `g`, which has not exited and is in its task loop, is
pending and has a smaller rank. -/
theorem bar_lag_blocker (ht : ThreadFacts L X) (hub : ¬ HasUb X)
    (hX : Consistent L kernel Prod mem0 X) (hagree : AllResponsesAgree L X)
    (hexit : ClusterExitAll L X) {g h q : Nat} {clc : Bool} {cg : Consumer.D}
    (hg : g < L.threads) (hh : h < L.threads) (hne : X.tr g ≠ [])
    (hcta : h / L.block = g / L.block)
    (hσg : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.cons cg))))
    (hxg : Consumer.exitOff cg = none) (hs0 : cg.site ≠ .setMaxReg)
    (hqg : Consumer.tidOf L g / 32 / 4 = q) (hqh : Consumer.tidOf L h / 32 / 4 = q)
    (hcl1 : clArrives (X.tr g) = 1) (hrel : ¬ Step.Released L X g)
    {N : Nat} (hN : barCount clc q (X.tr g) = N) (hN1 : 1 ≤ N)
    (hlag : barCount clc q (X.tr h) < N) :
    Descent.Obl L X (.thread h) ∧ rank L X (.thread h) < rank L X (.thread g) := by
  have hclu : L.clusterOfCta (h / L.block) = L.clusterOfCta (g / L.block) := by rw [hcta]
  have hnoexit : ∀ pc, (X.tr h).getLast? ≠ some ⟨pc, .exit⟩ := by
    intro pc hl
    have := hexit h pc hh hl g hg hclu.symm
    omega
  refine ⟨⟨hh, not_canceled_of_peer hX hg hne hclu, hnoexit⟩, ?_⟩
  have hub' : ∀ (y : Nat), ∀ k pc f, X.get (y, k) ≠ some ⟨pc, .ub f⟩ :=
    fun y k pc f hk => hub ⟨(y, k), pc, f, hk⟩
  -- the time of `g`
  obtain ⟨hfg, hTg⟩ := barFact_of ht clc hg hσg hqg
  rw [hN] at hfg
  have hgt : threadTime L X g = Consumer.vtime (consCount L g (X.tr g)) cg :=
    threadTime_of hσg hxg
  have hlow := bar_vtime_lt (clc := clc) hxg hs0 hTg hfg (m := N - 1) (by omega)
  have hrg : rank L X (.thread g) = threadTime L X g + 1 := by simp [rank, hrel]
  have hrh := rank_thread_le (L := L) (X := X) (g := h)
  have h114 := barTime_ge clc (N - 1)
  suffices hlt : threadTime L X h < threadTime L X g by omega
  have hwg := ht.role_warp hg (le_refl _) hσg
  simp only [roleWarp] at hwg
  have hq2 : q < 2 := by
    simp only [Consumer.tidOf] at hqg
    omega
  cases hσh : V5.Frame.stateAt (code L) X h (X.tr h).length with
  | none =>
    have : threadTime L X h = 0 := by simp [threadTime, hσh]
    omega
  | some σ =>
    cases σ with
    | none => exact absurd hσh (ht.tracked h _ hh)
    | some d =>
      cases d with
      | inl p =>
        have hex : ThreadD.exitOff (Sum.inl p) = none := rfl
        have := threadTime_of (L := L) (X := X) hσh hex
        have h56 := Prologue.site_vtime_le p.site
        simp only [ThreadD.vtime] at this
        omega
      | inr r =>
        have hrw := ht.role_warp hh (le_refl _) hσh
        cases r with
        | loader l => simp only [roleWarp] at hrw; simp only [Consumer.tidOf] at hqh; omega
        | mma m => simp only [roleWarp] at hrw; simp only [Consumer.tidOf] at hqh; omega
        | sched s => simp only [roleWarp] at hrw; simp only [Consumer.tidOf] at hqh; omega
        | cons ch =>
          by_cases hxh : Consumer.exitOff ch = none
          · obtain ⟨hfh, hTh⟩ := barFact_of ht clc hh hσh hqh
            have hup := bar_vtime_le (clc := clc) hxh hTh hfh (m := N - 1) (by omega)
            have hht : threadTime L X h = Consumer.vtime (consCount L h (X.tr h)) ch :=
              threadTime_of hσh hxh
            omega
          · exfalso
            refine exit_excluded ht hagree hg hh (by omega) hσg hσh hxh ?_ hub
            -- the exit stage's consumer has polled fewer times than `g`
            obtain ⟨hfh, -⟩ := barFact_of ht clc hh hσh hqh
            obtain ⟨hx1, hx2, hx3, hx4, hx5⟩ := exit_counts ch hxh
            have hcg := ht.cons_tiles hg (fun k pc f hk => hub ⟨(g, k), pc, f, hk⟩) hσg
            have hho := holds_le_tileOpen cg
            have hphase := outPhase_le cg
            cases clc <;> simp only [BarFact, Bool.false_eq_true, ↓reduceIte] at hfh hfg <;> omega

end

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end

section
/-! # The participants of a group's named barrier

The arrivals on a consumer warp group's barrier (the group's CLC barrier or output barrier) in a
CTA are the lanes of the group's four warps, each counting 128 threads (`bar_event_facts`,
`bar_sources`), and none of those lanes has an exit event while a thread of the CTA is in its task
loop: an exit completes both cluster arrivals of every thread of the cluster (`ClusterExitAll`). So
the group's warps are the participants of the named resource (`bar_part`, `NamedBar.Part`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The warps of consumer warp group `q`. -/
@[expose] def group (q : Nat) : Finset Nat := {4 * q, 4 * q + 1, 4 * q + 2, 4 * q + 3}

theorem group_card (q : Nat) : (group q).card = 4 := by
  simp only [group]
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
    Finset.card_pair (by omega)]

theorem mem_group {q w : Nat} : w ∈ group q ↔ w / 4 = q := by
  simp only [group, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- A consumer with no exit stage has made exactly its first cluster arrival. -/
theorem clPhase_of_loop {c : Consumer.D} (h : Consumer.exitOff c = none) :
    ThreadD.clPhase (Sum.inr (Prologue.Role.cons c)) = 1 := by
  unfold ThreadD.clPhase Consumer.exitOff at *
  cases hs : c.site <;> simp_all

/-- A named barrier arrival is a consumer's, counting 128 threads, on its group's CLC barrier or
output barrier. -/
theorem bar_event_facts (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    (hub : ¬ HasUb X) {y j pc id : Nat}
    {cnt : Option Nat} (hy : y < L.threads) (he : X.get (y, j) = some ⟨pc, .bar id cnt⟩) :
    cnt = some 128 ∧
      (id = Consumer.tidOf L y / 32 / 4 + 1 ∨ id = Consumer.outId L y) ∧
      Consumer.tidOf L y / 32 < 8 := by
  obtain ⟨d, hσ⟩ := V5.Frame.state_of_noUb ht.sound hX ht.tracked hub he
  obtain ⟨c, rfl⟩ := ht.bar_role hy he hσ rfl
  have hrw := ht.role_warp hy (len_of_get he).le hσ
  simp only [roleWarp] at hrw
  rcases (ht.cons_out hy he hσ).2.2.2.2.1 id cnt rfl with ⟨-, hid, hc⟩ | ⟨-, hid, hc⟩
  · exact ⟨hc, .inl hid, hrw⟩
  · exact ⟨hc, .inr hid, hrw⟩

/-- The shape of a group's barrier: the four warps of the group, each counting 128. -/
theorem bar_shape (hpre : Pre P L mem0) {q : Nat} (clc : Bool) (hq : q < 2) :
    NamedBar.Shape L (some 128) (group q) (barId clc q) := by
  have hB : L.block = 384 := hpre.block
  refine ⟨by rw [group_card]; decide, ?_, fun w hw => ?_, by cases clc <;> simp [barId] <;> omega⟩
  · rw [group_card]
    exact NamedBar.target_some_mul (n := 4) (by decide) (by decide)
  · have := mem_group.mp hw
    omega

/-- **The sources of a group's barrier**: its arrivals are the lanes of the group's warps, each
counting 128. -/
theorem bar_sources (ht : ThreadFacts L X) (hub : ¬ HasUb X) (hX : Consistent L kernel Prod mem0 X)
    {q : Nat} (clc : Bool) (hq : q < 2) :
    NamedBar.Sources L X (some 128) (group q) (barId clc q) := by
  intro e pc cnt he hy
  obtain ⟨h1, h2, h3⟩ := bar_event_facts hX ht hub (y := e.1) (j := e.2) hy
    (hX.isBarrier_of_arrival Fact.out he)
  refine ⟨mem_group.mpr ?_, h1⟩
  simp only [Consumer.tidOf, Consumer.outId, barId] at h2 h3 ⊢
  cases clc <;> simp at h2 <;> omega

/-- **The participants of a group's barrier in a CTA.** When a thread of the CTA is in its task loop
(its cluster arrivals are one), the warps of the group are the participants of the group's barrier
(`id = barId clc q`): its arrivals are their lanes', counting 128 (`bar_sources`), and none of
their lanes has an exit event. -/
theorem bar_part (ht : ThreadFacts L X) (hub : ¬ HasUb X) (hX : Consistent L kernel Prod mem0 X)
    (hexit : ClusterExitAll L X) {g q : Nat} {clc : Bool} (hq : q < 2) (hg : g < L.threads)
    (hcl1 : clArrives (X.tr g) = 1) :
    NamedBar.Part L X (g / L.block) (some 128) (barId clc q) (group q) := by
  refine NamedBar.Sources.part hX (bar_sources ht hub hX clc hq) fun y hyc hyw j pc hj => ?_
  have hy : y < L.threads := V5.Frame.lt_of_get hX hj
  have hlast := Execution.exit_last hX hy hj
  have hl : (X.tr y).getLast? = some ⟨pc, .exit⟩ := by
    rw [List.getLast?_eq_getElem?]
    have : (X.tr y).length - 1 = j := by omega
    rw [this]
    exact hj
  have hclu : L.clusterOfCta (g / L.block) = L.clusterOfCta (y / L.block) := by rw [hyc]
  have := hexit y pc hy hl g hg hclu
  omega

end

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end

section
/-! # Progress at a named barrier

The named barriers of the kernel are the consumers': each warp group's CLC barrier and its output
barrier, passed twice per slice of the epilogue. A pending consumer at one of these sites, whose
last event is released, arrives on the barrier: a counted extension (`bar_next_steps`,
`Step.bar_counted_extension`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **Progress at a named barrier site.** A pending consumer at its group's CLC barrier or at a
slice's output barrier, whose last event is released, arrives there: a counted extension. -/
theorem bar_next_steps (ht : ThreadFacts L X) (hub : ¬ HasUb X)
    (hmax : Maximal L kernel Prod mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g) {c : Consumer.D}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.cons c))))
    (hs : c.site = .clcBar ∨ (∃ k, c.site = .barA k) ∨ ∃ k, c.site = .barB k)
    (hrel : Step.Released L X g) : V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L)
      (rank L) X (.thread g) := by
  obtain ⟨t, hrun⟩ := V5.Frame.run_some hmax.1 hub hp
  obtain ⟨t1, u, id, hl, he⟩ := ht.bar_fire hp.1 hσ hs hrun
  have hne : X.tr g ≠ [] := by
    intro h0
    simp only [V5.Frame.stateAt, h0, List.take_nil] at hσ
    cases hσ
  exact .inl (Step.bar_counted_extension hmax.1 hp.1 (.inl hne) hrel (prod_wf _) hrun hl he)

end

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end

section
/-! # Progress at a blocked named barrier wait

A pending consumer whose last event is its arrival on a group's named barrier (its CLC barrier or
output barrier) that is not released (`bar_wait_steps`). Let `N` be its number of arrivals on the
barrier, and `G = N - 1` the generation of its last arrival. The threads of its warp group in its
CTA are the participants (`bar_part`).

* Some participant has fewer than `N` arrivals: it is pending and earlier in the rank table
  (`bar_lag_blocker`).
* Otherwise the participant warps' records that the CTA's history lacks are appended, which
  releases the thread's arrival (`NamedBar.wait_cases`) and lowers its rank by one. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The rank table's time of a thread depends only on the thread's traces. -/
theorem threadTime_congr {Y : Execution} (h : Y.tr = X.tr) (g : Nat) :
    threadTime L Y g = threadTime L X g := by
  simp only [threadTime, exitBase, baseTime, V5.Frame.stateAt, h]

/-- **Progress at a blocked named barrier wait.** A pending consumer whose last event is its arrival
on its group's named barrier (CLC barrier or output barrier), not released, extends a maximal
execution or passes to an obligation of smaller rank: a participant that has made fewer arrivals, or
the same execution with the records of the participant warps that its barrier history lacks
appended, which releases the arrival. -/
theorem bar_wait_steps (hpre : Pre P L mem0) (ht : ThreadFacts L X) (hub : ¬ HasUb X)
    (hmax : Maximal L kernel Prod mem0 X) (hagree : AllResponsesAgree L X)
    (hexit : ClusterExitAll L X) {g : Nat} (hp : V5.Frame.Pending L X g) {c : Consumer.D}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.cons c))))
      {pc id : Nat}
    (hlast : X.get (g, (X.tr g).length - 1) = some ⟨pc, .bar id (some 128)⟩)
    (hnr : ¬ Step.Released L X g) : V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L)
      (rank L) X (.thread g) := by
  have hX := hmax.1
  have hg := hp.1
  have hB : L.block = 384 := hpre.block
  have hb : 0 < L.block := by omega
  have hlen : 0 < (X.tr g).length := by
    have := len_of_get hlast
    simp only at this
    omega
  have hne : X.tr g ≠ [] := List.ne_nil_of_length_pos hlen
  have hcta : g / L.block < L.grid := (Nat.div_lt_iff_lt_mul hb).mpr hg
  -- the thread's state before its last event, and the barrier
  obtain ⟨d0, hd0⟩ := V5.Frame.state_of_noUb ht.sound hX ht.tracked hub hlast
  obtain ⟨c0, rfl⟩ := ht.bar_role hg hlast hd0 rfl
  have hout := (ht.cons_out hg hlast hd0).2.2.2.2.1 id (some 128) rfl
  have hwarp := ht.role_warp hg (le_refl _) hσ
  simp only [roleWarp] at hwarp
  obtain ⟨q, hqdef⟩ : ∃ q, q = Consumer.tidOf L g / 32 / 4 := ⟨_, rfl⟩
  have hq2 : q < 2 := by
    simp only [Consumer.tidOf] at hqdef
    omega
  obtain ⟨clc, hid⟩ : ∃ clc : Bool, id = barId clc q := by
    rcases hout with ⟨-, hid, -⟩ | ⟨-, hid, -⟩
    · exact ⟨true, by simp [barId, hid, hqdef]⟩
    · exact ⟨false, by simp [barId, hid, hqdef, Consumer.outId]⟩
  subst hid
  have hσ1 : V5.Frame.stateAt (code L) X g ((X.tr g).length - 1 + 1) = some (some (.inr
    (.cons c))) :=
    by
    rw [show (X.tr g).length - 1 + 1 = (X.tr g).length by omega]
    exact hσ
  obtain ⟨hxg, hs0⟩ := ht.cons_after_bar hg hlast rfl hd0 hσ1
  have hcl1 : clArrives (X.tr g) = 1 := by
    rw [ht.cl_phase hg hσ]
    exact clPhase_of_loop hxg
  have hP := bar_part ht hub hX hexit (q := q) (clc := clc) hq2 hg hcl1
  have hrank : rank L X (.thread g) = threadTime L X g + 1 := by simp [rank, hnr]
  rcases NamedBar.wait_cases hmax (fun Y => prod_wf Y) (bar_shape hpre clc hq2) hg hP hlast hnr
    with ⟨h, hh, hhc, hhw, hhl⟩ | ⟨Y, hmaxY, hYtr, hrelY⟩
  · -- a participant behind the thread blocks it
    have hgrp : Consumer.tidOf L h / 32 / 4 = q := by
      simp only [Consumer.tidOf]
      exact mem_group.mp hhw
    have hNg := NamedBar.countP_last (id := barId clc q)
      (show (X.tr g)[(X.tr g).length - 1]? = _ from hlast) (by simp [Execution.isBarId])
    exact .inr ⟨X, .thread h, hmax, bar_lag_blocker ht hub hX hagree hexit hg hh hne hhc hσ hxg
      hs0 hqdef.symm hgrp hcl1 hnr rfl (by unfold barCount; omega) hhl⟩
  · -- the records the barrier history lacks are appended, which releases the thread
    refine .inr ⟨Y, .thread g, hmaxY, ⟨hg, fun h => hne (hYtr ▸ h.1),
      fun pc' hl => hp.2.2 pc' (by rwa [hYtr] at hl)⟩, ?_⟩
    rw [rank_released hrelY, threadTime_congr hYtr]
    omega

end

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end

section
/-! # Progress at the register request

The class of the register request (`setmaxnreg`): a thread whose last event is a request whose
warp is incomplete (`RegWait`, DEP-SETMAXNREG-RENDEZVOUS). A lane of the request's warp has made no
request (`unissued_of_not_same`): it is pending, and earlier in the rank table, since the states
before a request are early and the states after it are late (`regEarly`, `regLate`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX PTX.V5 Classical

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The ordinal of a request is the requests before it in its thread. -/
theorem ordinal_eq (e : EvId) : SetMaxNReg.ordinal X e = regOps ((X.tr e.1).take e.2) := rfl

/-- A thread with a request event has made a request. -/
theorem regOps_ne_of_get {g k pc : Nat} {inc : Bool} {n inst : Nat}
    (he : X.get (g, k) = some ⟨pc, .setMaxReg inc n inst⟩) : regOps (X.tr g) ≠ 0 := by
  have he' : (X.tr g)[k]? = some ⟨pc, .setMaxReg inc n inst⟩ := he
  have hmem : (⟨pc, .setMaxReg inc n inst⟩ : Event) ∈ X.tr g := List.mem_of_getElem? he'
  have : 0 < regOps (X.tr g) := List.countP_pos_iff.mpr ⟨_, hmem, rfl⟩
  exact Nat.pos_iff_ne_zero.mp this

/-- A thread that has made a request has a request event. -/
theorem exists_request_of_regOps {es : List Event} (h : regOps es ≠ 0) :
    ∃ (j pc : Nat) (inc : Bool) (n inst : Nat), es[j]? =
      some (⟨pc, .setMaxReg inc n inst⟩ : Event) := by
  have hpos : 0 < es.countP isSetMaxReg := Nat.pos_of_ne_zero h
  obtain ⟨a, ha, hsm⟩ := List.countP_pos_iff.mp hpos
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ha
  obtain ⟨pc, k⟩ := a
  cases k <;> simp [isSetMaxReg] at hsm
  exact ⟨j, pc, _, _, _, hj⟩

/-- **A lane with no matching request has made no request.** A thread of the request's warp
whose events match none of it has no request: its request would be the warp's, and its first. -/
theorem unissued_of_not_same (ht : ThreadFacts L X) {e : EvId} {pc n inst : Nat} {inc : Bool}
    (he : SetMaxNReg.Request X e pc inc n inst) (hge : e.1 < L.threads) {h : Nat}
    (hh : h < L.threads) (hw : SameWarp L e.1 h)
    (hno : ∀ j, ¬ SetMaxNReg.SameRequest L X e (h, j)) : regOps (X.tr h) = 0 := by
  by_contra hne
  obtain ⟨j, pc', inc', n', inst', hj⟩ := exists_request_of_regOps hne
  have hj' : X.get (h, j) = some ⟨pc', .setMaxReg inc' n' inst'⟩ := hj
  obtain ⟨hs1, hord1, -⟩ := ht.reg_event hge he
  obtain ⟨hs2, hord2, -⟩ := ht.reg_event hh hj'
  rw [← hw.2] at hs2
  have hs : (pc, inc, n) = (pc', inc', n') := hs1.trans hs2.symm
  simp only [Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl, rfl⟩ := hs
  exact hno j ⟨hw, by rw [ordinal_eq, ordinal_eq]; simp only [hord1, hord2], pc, inc, n, inst,
    inst',
    he, hj'⟩

/-- A state in the exit stage has made its request. -/
theorem regOps_ne_of_exitOff {d : ThreadD} (h : d.exitOff ≠ none) : d.regOps ≠ 0 := by
  rcases d with ⟨site, w'⟩ | (⟨site, m, n, q, cp, r, x⟩ | ⟨site, w', q, fp, ap, cp, r, x⟩ |
      ⟨site, ap, cp, r, x⟩ | ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩)
  · exact absurd rfl h
  · simp [ThreadD.regOps]
  · simp [ThreadD.regOps]
  · simp [ThreadD.regOps]
  · have hs : site ≠ .setMaxReg := by
      intro hs
      simp [ThreadD.exitOff, Consumer.exitOff, hs] at h
    simp [ThreadD.regOps, hs]

/-- A thread with no request is no exit, by its state and the requests of its prefix. -/
theorem unissued_not_exit (ht : ThreadFacts L X) {h : Nat} (hh : h < L.threads)
    (hu : regOps (X.tr h) = 0) : ∀ pc, (X.tr h).getLast? ≠ some ⟨pc, .exit⟩ := by
  intro pc hl
  have hne : X.tr h ≠ [] := by
    intro h0
    rw [h0] at hl
    cases hl
  have hget : X.get (h, (X.tr h).length - 1) = some ⟨pc, .exit⟩ := by
    change (X.tr h)[(X.tr h).length - 1]? = _
    rw [← List.getLast?_eq_getElem?]
    exact hl
  obtain ⟨d, hσ, hx⟩ := ht.exit_event_state hh hget
  have h1 := ht.reg_ops hh hσ
  have h2 := regOps_ne_of_exitOff (d := d) hx
  have h3 : regOps ((X.tr h).take ((X.tr h).length - 1)) ≤ regOps (X.tr h) :=
    (List.take_sublist _ _).countP_le
  omega

/-- An unissued thread of the cluster of a started thread is pending. -/
theorem pending_unissued (ht : ThreadFacts L X) (hX : Consistent L kernel Prod mem0 X)
    {g h : Nat} (hg : g < L.threads) (hne : X.tr g ≠ []) (hh : h < L.threads)
    (hc : L.clusterOfCta (h / L.block) = L.clusterOfCta (g / L.block))
    (hu : regOps (X.tr h) = 0) : V5.Frame.Pending L X h :=
  ⟨hh, not_canceled_of_peer hX hg hne hc, unissued_not_exit ht hh hu⟩

/-- **An unissued thread is earlier than an issued one.** A thread with no request is early in the
rank table, and a thread with one is late, when the warps' bounds are ordered. -/
theorem threadTime_lt_of_reg (ht : ThreadFacts L X) {g h : Nat} (hg : g < L.threads)
    (hh : h < L.threads) {dg : ThreadD}
    (hσg : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some dg)) (hgi : regOps
      (X.tr g) ≠ 0)
    (hhu : regOps (X.tr h) = 0)
    (hlt : regEarly (h % L.block / 32) < regLate (g % L.block / 32)) :
    threadTime L X h < threadTime L X g := by
  have hsg := (ht.reg_stage hg hσg).2 hgi
  have hbase : 1 ≤ exitBase L X := by simp only [exitBase]; omega
  -- the early thread `h`
  have hh1 : threadTime L X h < exitBase L X ∧
      threadTime L X h ≤ regEarly (h % L.block / 32) := by
    cases hσh : V5.Frame.stateAt (code L) X h (X.tr h).length with
    | none => simp only [threadTime, hσh]; omega
    | some σ =>
      cases σ with
      | none => exact absurd hσh (ht.tracked h _ hh)
      | some dh =>
        obtain ⟨hex, hv⟩ := (ht.reg_stage hh hσh).1 hhu
        have h1 := threadTime_lt_exitBase (X := X) hh hσh hex
        rw [threadTime_of hσh hex] at h1 ⊢
        exact ⟨h1, hv⟩
  rcases hsg with hsome | hge
  · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hsome
    rw [threadTime_exit hσg ho]
    omega
  · cases hx : dg.exitOff with
    | none =>
      rw [threadTime_of hσg hx]
      omega
    | some o =>
      rw [threadTime_exit hσg hx]
      omega

/-- A thread of the warp of `g` in a given lane. -/
theorem warp_mate (hpre : Pre P L mem0) {g : Nat} (hg : g < L.threads) {lane : Nat}
    (hl : lane < 32) : ∃ h, h < L.threads ∧ SameWarp L g h ∧ laneOf L h = lane := by
  have hb := hpre.block
  refine ⟨g / L.block * L.block + g % L.block / 32 * 32 + lane, ?_, ?_, ?_⟩
  all_goals simp only [Launch.threads, SameWarp, SameCta, laneOf, hb] at hg ⊢
  · omega
  · refine ⟨⟨hg, ?_, ?_⟩, ?_⟩ <;> omega
  · omega

/-- A thread whose last event is a register request that is not ready: some lane of its warp has
no matching request (DEP-SETMAXNREG-RENDEZVOUS). -/
@[expose] def RegWait (L : Launch) (X : Execution) (g : Nat) : Prop :=
  ∃ pc inc n inst, X.get (g, (X.tr g).length - 1) = some ⟨pc, .setMaxReg inc n inst⟩ ∧
    ¬ Ready L X (g, (X.tr g).length - 1)

/-- A thread that waits for a request passes to an unissued thread of its cluster that is earlier
in the rank table. -/
theorem steps_of_unissued (ht : ThreadFacts L X) (hmax : Maximal L kernel Prod mem0 X) {g h : Nat}
    (hg : g < L.threads) (hne : X.tr g ≠ []) {dg : ThreadD}
    (hσg : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some dg)) (hgi : regOps
      (X.tr g) ≠ 0)
    (hh : h < L.threads) (hc : L.clusterOfCta (h / L.block) = L.clusterOfCta (g / L.block))
    (hu : regOps (X.tr h) = 0) (hrel : ¬ Step.Released L X g)
    (hlt : regEarly (h % L.block / 32) < regLate (g % L.block / 32)) :
    V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L) (rank L) X (.thread g) := by
  refine .inr ⟨X, .thread h, hmax, pending_unissued ht hmax.1 hg hne hh hc hu, ?_⟩
  have h1 := rank_thread_le (L := L) (X := X) (g := h)
  have h2 : rank L X (.thread g) = threadTime L X g + 1 := by simp [rank, hrel]
  have := threadTime_lt_of_reg ht hg hh hσg hgi hu hlt
  omega

/-- **Progress at a register request.** A pending thread whose last event is a register request
whose warp is incomplete steps: a thread of the warp that has made no request is pending and
earlier in the rank table. -/
theorem reg_wait_steps (hpre : Pre P L mem0) (ht : ThreadFacts L X)
    (hsafe : ¬ Unsafe L kernel Prod mem0 X) (hmax : Maximal L kernel Prod mem0 X) {g : Nat}
    (hp : V5.Frame.Pending L X g) (hw : RegWait L X g) : V5.Descent.Steps L kernel Prod mem0
      (Descent.Obl L) (rank L) X (.thread g) := by
  obtain ⟨pc, inc, n, inst, hlast, hm⟩ := hw
  have hg := hp.1
  have hlen : 0 < (X.tr g).length := by
    have : (X.tr g).length - 1 < (X.tr g).length := len_of_get hlast
    omega
  have hne : X.tr g ≠ [] := List.ne_nil_of_length_pos hlen
  have hrel : ¬ Step.Released L X g := fun hr => hm (hr.ready pc _ hlast rfl)
  obtain ⟨-, -, dg, hσ'⟩ := ht.reg_event hg hlast
  have hσg : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some dg) := by
    rwa [Nat.sub_add_cancel hlen] at hσ'
  have hgi := regOps_ne_of_get hlast
  obtain ⟨lane, hl, hmiss⟩ := Step.missing_member_lane hsafe hlast hm
  obtain ⟨h, hh, hwh, hlane⟩ := warp_mate hpre hg hl
  have hu := unissued_of_not_same ht hlast hg hh hwh (hmiss h hh hwh hlane).1
  refine steps_of_unissued ht hmax hg hne hσg hgi hh (by rw [hwh.1.2.2]) hu hrel ?_
  rw [← hwh.2]
  simp only [regEarly, regLate]
  split <;> omega

/-- **Progress at the register request site.** A pending thread whose next event is its register
request, and whose last event (the prologue's cluster wait) is released, issues it: a counted
extension. -/
theorem reg_next_steps (ht : ThreadFacts L X) (hmax : Maximal L kernel Prod mem0 X)
    (hub : ¬ HasUb X) {g : Nat} (hp : V5.Frame.Pending L X g) {d : ThreadD}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d)) (hat : d.AtSetMaxReg)
    (hrel : Step.Released L X g) : V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L)
      (rank L) X (.thread g) := by
  have hX := hmax.1
  have hg := hp.1
  obtain ⟨t, hrun⟩ := V5.Frame.run_some hX hub hp
  obtain ⟨t1, u, hl, he⟩ := ht.reg_fire hg hσ hat hrun
  obtain ⟨pc, hprev⟩ := ht.reg_prev hg hσ hat
  have hne : X.tr g ≠ [] := by
    have : (X.tr g).length - 1 < (X.tr g).length := len_of_get hprev
    exact List.ne_nil_of_length_pos (by omega)
  have hops : regOps (X.tr g) = 0 := by
    have := ht.reg_ops hg hσ
    rw [List.take_length] at this
    rw [this]
    rcases d with ⟨site, w⟩ | (l | m | s | c)
    · change site = .setMaxReg at hat
      simp [ThreadD.regOps, hat]
    · exact hat.elim
    · exact hat.elim
    · exact hat.elim
    · change c.site = .setMaxReg at hat
      simp [ThreadD.regOps, hat]
  have hno : ∀ j pc' inc' n' inst', ¬ SetMaxNReg.Request X (g, j) pc' inc' n' inst' :=
    fun j pc' inc' n' inst' hr => regOps_ne_of_get hr hops
  obtain ⟨Y, hY, hle, hsize⟩ := Step.reg_issue_counted_extension hX hg hprev hrel.ready hno hrun hl
    (he 0) (fun a ha => prod_wfFree a ha _)
  exact .inl ⟨Y, hY, hle, hsize⟩

end

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end

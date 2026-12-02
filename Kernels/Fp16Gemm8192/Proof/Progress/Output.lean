-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Progress.Cluster
public import Lemmas.Hw.Step.BulkWait
public import Lemmas.Hw.Step.BulkWaitReady
public import Kernels.Fp16Gemm8192.Proof.Progress.Input
public import Kernels.Fp16Gemm8192.Proof.Progress.Tmem
public import Kernels.Fp16Gemm8192.Proof.Progress.Clc
public import Kernels.Fp16Gemm8192.Proof.Progress.Bar
public import Lemmas.Kernel.Unreleased
import Kernels.Fp16Gemm8192.Proof.Support
import Kernels.Fp16Gemm8192.Proof.Progress.Warp
import Kernels.Fp16Gemm8192.Proof.Progress.Next
import Lemmas.Protocol.MbarPending

public section

section
/-! # The kinds of a thread's next event

The progress assembly splits a pending thread whose last event is released by the site of its
machine state, that is by the kind of its next event (`nextKind`, `Thread/NextKind.lean`): one
of the mbarrier waits whose class is proved, a cluster barrier operation, a named barrier
arrival, a register request, a paired Tensor Memory operation, or one of the kinds whose step is
still a premise of the assembly (`Assembly.lean`). The lemmas below turn a kind back into the site
predicates the class theorems take. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX

theorem nextKind_emptyWait {d : ThreadD} (h : nextKind d = .emptyWait) :
    ∃ l b, d = .inr (.loader l) ∧ l.site = .wait b := by
  rcases d with ⟨s, _⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ <;> cases s <;>
    simp_all [nextKind, prologueKind, loaderKind, mmaKind, schedKind, consKind]

theorem nextKind_drainWait {d : ThreadD} (h : nextKind d = .drainWait) :
    ∃ l i, d = .inr (.loader l) ∧ l.site = .drain i := by
  rcases d with ⟨s, _⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ <;> cases s <;>
    simp_all [nextKind, prologueKind, loaderKind, mmaKind, schedKind, consKind]

theorem nextKind_fullWait {d : ThreadD} (h : nextKind d = .fullWait) :
    ∃ m s, d = .inr (.mma m) ∧ m.site = .full s := by
  rcases d with ⟨s, _⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ <;> cases s <;>
    simp_all [nextKind, prologueKind, loaderKind, mmaKind, schedKind, consKind]

theorem nextKind_mmaAccWait {d : ThreadD} (h : nextKind d = .mmaAccWait) :
    ∃ m, d = .inr (.mma m) ∧ m.site = .accWait := by
  rcases d with ⟨s, _⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ <;> cases s <;>
    simp_all [nextKind, prologueKind, loaderKind, mmaKind, schedKind, consKind]

theorem nextKind_consAccWait {d : ThreadD} (h : nextKind d = .consAccWait) :
    ∃ c, d = .inr (.cons c) ∧ c.site = .accWait := by
  rcases d with ⟨s, _⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ <;> cases s <;>
    simp_all [nextKind, prologueKind, loaderKind, mmaKind, schedKind, consKind]

theorem nextKind_bulkWait {d : ThreadD} (h : nextKind d = .bulkWait) :
    ∃ c, d = .inr (.cons c) ∧ ((∃ k, c.site = .drain k) ∨ c.site = .finalDrain) := by
  rcases d with ⟨s, _⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ <;> cases s <;>
    simp_all [nextKind, prologueKind, loaderKind, mmaKind, schedKind, consKind]

theorem nextKind_clcWait {d : ThreadD} (h : nextKind d = .clcWait) : d.AtClcWait := by
  rcases d with ⟨s, _⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ <;> cases s <;>
    simp_all [nextKind, prologueKind, loaderKind, mmaKind, schedKind, consKind,
      ThreadD.AtClcWait]

theorem nextKind_ackWait {d : ThreadD} (h : nextKind d = .ackWait) :
    ∃ s, d = .inr (.sched s) ∧ s.site = .ackWait := by
  rcases d with ⟨s, _⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ <;> cases s <;>
    simp_all [nextKind, prologueKind, loaderKind, mmaKind, schedKind, consKind]

theorem nextKind_cluster {d : ThreadD} (h : nextKind d = .cluster) : d.AtCluster := by
  rcases d with ⟨s, _⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ <;> cases s <;>
    simp_all [nextKind, prologueKind, loaderKind, mmaKind, schedKind, consKind,
      ThreadD.AtCluster]

theorem nextKind_bar {d : ThreadD} (h : nextKind d = .bar) :
    ∃ c, d = .inr (.cons c) ∧
      (c.site = .clcBar ∨ (∃ k, c.site = .barA k) ∨ ∃ k, c.site = .barB k) := by
  rcases d with ⟨s, _⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ <;> cases s <;>
    simp_all [nextKind, prologueKind, loaderKind, mmaKind, schedKind, consKind]

theorem nextKind_reg {d : ThreadD} (h : nextKind d = .reg) : d.AtSetMaxReg := by
  rcases d with ⟨s, _⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ <;> cases s <;>
    simp_all [nextKind, prologueKind, loaderKind, mmaKind, schedKind, consKind,
      ThreadD.AtSetMaxReg]

theorem nextKind_tmem {d : ThreadD} (h : nextKind d = .tmem) : d.AtTmem := by
  rcases d with ⟨s, _⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ <;> cases s <;>
    simp_all [nextKind, prologueKind, loaderKind, mmaKind, schedKind, consKind,
      ThreadD.AtTmem]

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end

section
/-! # Progress at a bulk-group wait

A consumer waits, after each slice of its epilogue and once more before it leaves, for its TMA
stores to complete (`cp.async.bulk.wait_group`). A pending consumer at such a site, whose last event
is released, performs the wait (a counted extension, `Step.BulkWait.bulk_wait_counted_extension`,
`bulk_next_steps`). The wait blocks until the stores it covers are complete: that is the readiness
of the wait as the thread's last event, which the release of its next event demands. A wait that is
not ready has a store it covers open (`Step.BulkWait.ready_of_drained`; the kernel issues no linear
copy): an obligation of rank 1, below every thread that has made an event (`bulk_unready_steps`,
`threadTime_pos`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A thread that has made an event has a positive time: only the prologue's first site, before
any event, has time 0, and every exit-stage time is above `exitBase`, which is positive. -/
theorem threadTime_pos (ht : ThreadFacts L X) (hub : ¬ HasUb X) {g : Nat} (hg : g < L.threads)
    {d : ThreadD} (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d))
    (hne : X.tr g ≠ []) : 1 ≤ threadTime L X g := by
  unfold threadTime
  rw [hσ]
  cases ho : d.exitOff with
  | some o => simp only [ho]; unfold exitBase; omega
  | none =>
    simp only [ho]
    rcases d with ⟨site, w⟩ | (l | m | sc | c)
    · cases site
      case shfl =>
        exact absurd (ht.coll_before hg (fun k pc f h => hub ⟨(g, k), pc, f, h⟩) hσ rfl) hne
      all_goals simp only [ThreadD.vtime, Prologue.Site.vtime]; omega
    · obtain ⟨site, _, _, _, _, _⟩ := l
      cases site <;> simp only [ThreadD.exitOff, Loader.exitOff, reduceCtorEq] at ho <;>
        simp only [ThreadD.vtime, Loader.vtime, ringAt, blockAt] <;> omega
    · obtain ⟨site, _, _, _, _, _, _, _⟩ := m
      cases site <;> simp only [ThreadD.exitOff, Mma.exitOff, reduceCtorEq] at ho <;>
        simp only [ThreadD.vtime, Mma.vtime, ringAt, blockAt] <;> omega
    · obtain ⟨site, _, _, _, _⟩ := sc
      cases site <;> simp only [ThreadD.exitOff, Scheduler.exitOff, reduceCtorEq] at ho <;>
        simp only [ThreadD.vtime, Scheduler.vtime, blockAt] <;> omega
    · rcases c with ⟨site⟩
      cases site <;> simp only [ThreadD.exitOff, Consumer.exitOff, reduceCtorEq] at ho <;>
        simp only [ThreadD.vtime, Consumer.vtime, blockAt] <;> omega

/-- **Progress at a bulk-group wait that is not ready.** A thread whose last event is a bulk-group
wait that is not ready, and whose machine goes on after it (`hlive`), has an open store obligation,
of rank 1, below its own. -/
theorem bulk_unready_steps (ht : ThreadFacts L X) (hub : ¬ HasUb X)
    (hmax : Maximal L kernel Prod mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g) {pc : Nat}
    {mode : BulkGroup.WaitMode} {n : Nat}
    (hlast : X.get (g, (X.tr g).length - 1) = some ⟨pc, .bulkWait mode n⟩)
    (hnr : ¬ Ready L X (g, (X.tr g).length - 1))
    (hlive : V5.Frame.stateAt (code L) X g (X.tr g).length ≠ none) :
    V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L) (rank L) X (.thread g) := by
  have hX := hmax.1
  have hrel : ¬ Step.Released L X g := fun hr => hnr (hr.ready pc _ hlast rfl)
  refine .inr ⟨X, .store, hmax, fun hall => hnr (Step.BulkWait.ready_of_drained hX hlast hall
    fun i s hc _ => ?_), ?_⟩
  · obtain ⟨pci, he⟩ := hc
    have hgi : i.1 < L.threads := V5.Frame.lt_of_get hX he
    obtain ⟨d, hσ⟩ := V5.Frame.state_of_noUb ht.sound hX ht.tracked hub he
    exact ((ht.ring_event hgi he hσ).copy s rfl).elim
  · have hne : X.tr g ≠ [] := by
      intro h0
      have := len_of_get hlast
      simp [h0] at this
    obtain ⟨d, hσ⟩ : ∃ d, V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d) := by
      cases hσ : V5.Frame.stateAt (code L) X g (X.tr g).length with
      | none => exact absurd hσ hlive
      | some σ =>
        cases σ with
        | none => exact absurd hσ (ht.tracked g _ hp.1)
        | some d => exact ⟨d, rfl⟩
    have := threadTime_pos ht hub hp.1 hσ hne
    simp only [rank, hrel, ite_false]
    omega

/-- **Progress at a bulk-group wait.** A pending consumer at a slice's drain or at its final drain,
whose last event is released, performs the wait. -/
theorem bulk_next_steps (ht : ThreadFacts L X) (hub : ¬ HasUb X)
    (hmax : Maximal L kernel Prod mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g) {c : Consumer.D}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.cons c))))
    (hs : (∃ k, c.site = .drain k) ∨ c.site = .finalDrain) (hrel : Step.Released L X g) :
    V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L) (rank L) X (.thread g) := by
  obtain ⟨t, hrun⟩ := V5.Frame.run_some hmax.1 hub hp
  obtain ⟨t1, u, mode, n, hl, he⟩ := ht.bulk_fire hp.1 hσ hs hrun
  have hne : X.tr g ≠ [] := by
    intro h0
    simp only [V5.Frame.stateAt, h0, List.take_nil] at hσ
    cases hσ
  exact .inl (Step.BulkWait.bulk_wait_counted_extension hmax.1 hp.1 hne hrel
    (fun a ha => prod_wfFree a ha _) hrun hl he)

end

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end

section
/-! # Progress at a loader's tail drain

A loader that has left its task loop polls, in a tail drain, the four input empty barriers in
turn, with parity 1: it waits for the MMA threads to return every slot it filled. This is the
loader's empty wait of `LoaderEmpty.lean` after its last task, and its blocker is the same: a failed
poll of a not-ready barrier leaves the slot outstanding (`DrainBlocked`), and one MMA consumer of
the cluster has left as many notifications as the barrier's phase. Its warp provides a blocker of
smaller rank:

* an undelivered commit (the `commit` obligation, of rank 2);
* a lane that has not elected yet (`mma_unelected`);
* the elected lane, still working: its commits to the slot are at most the notifications
  (`CommitsCounted`), so it committed at least four k-blocks before the loader's count, and its
  next event is earlier in the schedule (`ringAt_lt`).

The elected lane cannot have finished: it would have read, at its last response poll, a response
that claims nothing, while the loader read a response that claims a CTA at the poll of the same
index, since that poll is not its latest (`ThreadFacts.loader_claims_before`; `AllResponsesAgree`).
-/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain MBarrier AsyncCopy Classical

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

/-- The protocol exports the loader's tail drain step uses, for every consistent execution. -/
structure DrainWaitFacts (L : Launch) (mem0 : Mem0) : Prop where
  ub : ∀ Y, Consistent L kernel Prod mem0 Y → ¬ HasUb Y
  thread : ∀ Y, Consistent L kernel Prod mem0 Y → ThreadFacts L Y
  blocked : ∀ Y, Consistent L kernel Prod mem0 Y → DrainBlocked L Y
  agree : ∀ Y, Consistent L kernel Prod mem0 Y → AllResponsesAgree L Y
  commits : ∀ Y, Consistent L kernel Prod mem0 Y → CommitsCounted L Y

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **The blocker of a loader at its tail drain.** In a maximal execution where a loader stopped at
a failed poll of the not-ready empty barrier of slot `i`, some open obligation ranks below the
loader's next event. -/
theorem drain_blocker_rank (hF : DrainWaitFacts L mem0) (hpre : Pre P L mem0)
    {Y : Execution} (hY : Maximal L kernel Prod mem0 Y) {g : Nat} (hg : g < L.threads)
    {l : Loader.D} {i : Fin 4}
    (hσ : V5.Frame.stateAt (code L) Y g (Y.tr g).length = some (some (.inr (.loader l))))
      (hs : l.site = .drain i)
    (hσp : V5.Frame.stateAt (code L) Y g ((Y.tr g).length - 1) = some (some (.inr (.loader l))))
    {pc : Nat} {m : Loc} {p : Nat} {acq : Bool} {sc : MbarScope}
    (hlast : (Y.tr g).getLast? = some ⟨pc, .wait m p false acq sc⟩)
    (hm : m = InputRing.emptyLoc L (g / L.block) i) {before : State}
    (hstate : stateBefore (Y.objects (InputRing.emptyLoc L (g / L.block) i))
      (Y.objects (InputRing.emptyLoc L (g / L.block) i)).length = some before)
    (hpar : before.phase % 2 = 1) :
    ∃ o', Descent.Obl L Y o' ∧ rank L Y o' < Loader.vtime (loaderCount L g (Y.tr g)) l := by
  have hYc := hY.1
  have ht := hF.thread Y hYc
  have hblock := hpre.block
  obtain ⟨hout, b', hcnt⟩ :=
    hF.blocked Y hYc g l i pc m p acq sc before hg hσ hs hlast hm hstate hpar
  set cta := g / L.block with hcta
  set c := cta / 2 with hc
  set K := loaderCount L g (Y.tr g) with hK
  obtain ⟨hslots, -⟩ := ht.loader_rank hg hσ
  obtain ⟨hK128, hKi⟩ := by
    have h := ht.loader_site_count hg hσ
    rw [hs] at h
    exact h
  have hR' : okPolls (Bar.loc L cta ⟨.clc, 0, true⟩) (Y.tr g) = K / 128 :=
    (ht.loader_count_ok hg hσ).2.2.2.2.2 i hs
  have hKs : okPolls (InputRing.emptyLoc L cta i) (Y.tr g) = (K + 3 - i.val) / 4 := by
    rw [emptyLoc_eq]; exact hslots i
  have hphase : before.phase + 1 = (K + 3 - i.val) / 4 := hout.trans hKs
  have hi4 := i.isLt
  have hvt : Loader.vtime K l = blockAt (K / 128 - 1) + 4190 + 2 * i.val := by
    simp only [Loader.vtime, hs]
  rw [hvt]
  have hgrid : cta < L.grid := by
    have : g < L.grid * L.block := hg
    rw [hcta, Nat.div_lt_iff_lt_mul (by omega)]
    exact this
  -- the commit obligation
  by_cases hall : ∀ i sp (rank : Fin 16) m, Y.Commit i sp → TcCommit.target sp rank = some m →
      rank ∈ Y.tcNotified i
  swap
  · refine ⟨.commit, ?_, ?_⟩
    · simp only [Descent.Obl]
      exact hall
    · simp only [rank, blockAt]
      omega
  have hcc : ∀ {h : Nat}, h / L.block = 2 * c → h / L.block + (cta % 2) = cta := by
    intro h hh; omega
  -- the warp of MMA consumer `b'`
  by_cases hel : ∃ h j epc mask inst leader, h < L.threads ∧ h / L.block = 2 * c ∧
      h % L.block / 32 = 8 + b'.val ∧ Y.Elect (h, j) epc mask inst leader
  · obtain ⟨h, j, epc, mask, inst, ld, hh, hhc, hhw, hE⟩ := hel
    obtain ⟨h', j', _, hh', hcta', hwarp', hE'⟩ := elected_lane hpre hY.1 hh hE
    have hh'c : h' / L.block = 2 * c := by omega
    have hh'w : h' % L.block / 32 = 8 + b'.val := by omega
    have hb2 := b'.isLt
    have hsel : InputRing.consumerThread L (h' / L.block / 2) b' h' = true := by
      simp only [InputRing.consumerThread, decide_eq_true_eq]; omega
    have hall' : ∀ i sp (rank : Fin 16) m, Y.Commit i sp → TcCommit.target sp rank = some m →
        rank ∈ Y.tcNotified i := hall
    have hcom := hF.commits Y hYc hall' h' b' ⟨cta % 2, Nat.mod_lt _ (by decide)⟩ i hh' hsel
    have hcom' : (Y.tr h').countP (commitsTo (inputEmpty L (h' / L.block) i)) ≤ before.phase := by
      refine hcom.trans (le_of_eq ?_)
      rw [← hcnt]
      have h1 : h' / L.block + cta % 2 = cta := hcc hh'c
      have h2 : h' / L.block / 2 = cta / 2 := by omega
      simp only [h1, h2]
      rfl
    have hne' : Y.tr h' ≠ [] := by
      intro he
      have := len_of_get hE'
      rw [he] at this
      simp at this
    rcases ht.mma_leader hh' (by omega) (by omega) hE' with ⟨mm, hσh, hex, hsite⟩ |
      ⟨hper, j2, pc2, p2, acq2, sc2, pcr2, src2, bs2, rr2, hn2, hw2, hr2, hf2, hrr2, hnc⟩ | hdead
    · -- working: an earlier point of the schedule
      obtain ⟨hcs, hrel⟩ := ht.mma_rank hh' hσh
      set D := mmaCount L h' (Y.tr h')
      have hDs := hcs i
      have hDK : D + 4 ≤ K := by omega
      refine ⟨.thread h', ⟨hh', fun hcan => hne' hcan.1, fun pc' hl => ?_⟩, ?_⟩
      · rw [ht.exited_state hh' hl] at hσh
        cases hσh
      · calc rank L Y (.thread h') ≤ threadTime L Y h' + 1 := rank_thread_le
          _ = Mma.vtime D mm + 1 := by rw [threadTime_of hσh hex]; rfl
          _ ≤ ringAt D + 21 := by have := mma_vtime_le mm D hsite hex hrel; omega
          _ < blockAt (K / 128 - 1) + 4190 + 2 * i.val := by
            unfold ringAt blockAt blockSpan
            omega
    · -- finished: impossible, it read a response that the loader read as a claim
      exfalso
      set R := okPolls (Bar.loc L (h' / L.block) ⟨.clc, 0, true⟩) (Y.tr h')
      have hDs := hper i
      have hRK : R + 1 ≤ K / 128 := by omega
      have hR1 : R - 1 + 1 ≤ okPolls (Bar.loc L cta ⟨.clc, 0, true⟩) (Y.tr g) := by
        rw [hR']; omega
      obtain ⟨j1, ev1, hj1, hok1, hc1⟩ :=
        MbarRing.Slot.exists_nth_countP (okPoll (Bar.loc L cta ⟨.clc, 0, true⟩)) hR1
      obtain ⟨pc1, k1⟩ := ev1
      cases k1 with
      | wait m1 p1 ok1 acq1 sc1 =>
        have hok1' : ok1 = true ∧ m1 = Bar.loc L cta ⟨.clc, 0, true⟩ := by
          cases ok1 <;> simp_all [okPoll, sourceWaitSuccess]
        obtain ⟨rfl, rfl⟩ := hok1'
        have hw1 : Y.get (g, j1) =
            some ⟨pc1, .wait (Bar.loc L cta ⟨.clc, 0, true⟩) p1 true acq1 sc1⟩ :=
          hj1
        have hcount1 : okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((Y.tr g).take j1) + 1 <
            okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (Y.tr g) := by
          have h1 : okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((Y.tr g).take j1) =
            R - 1 := hc1
          rw [h1, hR']
          omega
        obtain ⟨pcr1, src1, bs1, rr1, hr1, hf1, hrr1, hcl1⟩ :=
          ht.loader_claims_before hg hσ j1 pc1 p1 acq1 sc1 hw1 hcount1
        have hrw := ht.role_warp hg (le_refl _) hσ
        simp only [roleWarp] at hrw
        have hbs := hF.agree Y hYc c g h' j1 j2 pc1 pc2 p1 p2 pcr1 pcr2 acq1 acq2 sc1 sc2 src1
          src2 bs1 bs2 (by omega) (by omega) hw1 hw2 (by
            have h1 : okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((Y.tr g).take j1) =
              R - 1 := hc1
            omega) hr1 hf1 hr2 hf2
        subst hbs
        rw [hrr1] at hrr2
        cases hrr2
        exact hnc hcl1
      | _ => simp [okPoll, sourceWaitSuccess] at hok1
    · -- dead: no longer followed, so of rank 1
      refine ⟨.thread h', ⟨hh', fun hcan => hne' hcan.1, hdead.2⟩, ?_⟩
      · calc rank L Y (.thread h') ≤ threadTime L Y h' + 1 := rank_thread_le
          _ = 1 := by simp [threadTime, hdead.1]
          _ < blockAt (K / 128 - 1) + 4190 + 2 * i.val := by unfold blockAt blockSpan; omega
  · -- no lane has elected: lane 0 of the warp is before its election
    push Not at hel
    set h0 := 2 * c * L.block + 32 * (8 + b'.val) with hh0
    have hb2 := b'.isLt
    have hh0t : h0 < L.threads := by
      have : 2 * c < L.grid := by omega
      show h0 < L.grid * L.block
      rw [hh0, hblock]
      omega
    have hh0c : h0 / L.block = 2 * c := by rw [hh0, hblock]; omega
    have hh0w : h0 % L.block / 32 = 8 + b'.val := by rw [hh0, hblock]; omega
    have hh0e : h0 / L.block % 2 = 0 := by rw [hh0c]; omega
    have hh0w' : h0 % L.block / 32 = 8 ∨ h0 % L.block / 32 = 9 := by rw [hh0w]; omega
    obtain ⟨d, hσ0, hex0, hv0⟩ := ht.mma_unelected hh0t hh0e hh0w'
      (fun j epc mask inst leader => hel h0 j epc mask inst leader hh0t hh0c hh0w)
    have hlen : 0 < (Y.tr g).length := by
      have := List.getLast?_isSome.mp (by rw [hlast]; rfl)
      exact List.length_pos_of_ne_nil this
    obtain ⟨ev, hev⟩ : ∃ ev, Y.get (g, (Y.tr g).length - 1) = some ev :=
      ⟨_, List.getElem?_eq_getElem (Nat.sub_lt hlen Nat.one_pos)⟩
    have hne0 := ht.cluster_started hg hev hσp hh0t (by
      rw [clusterOfCta_eq hpre, clusterOfCta_eq hpre, hh0c, hc, hcta]
      omega)
    refine ⟨.thread h0, ⟨hh0t, fun hcan => hne0 hcan.1, fun pc' hl => ?_⟩, ?_⟩
    · rw [ht.exited_state hh0t hl] at hσ0
      cases hσ0
    · calc rank L Y (.thread h0) ≤ threadTime L Y h0 + 1 := rank_thread_le
        _ = d.vtime L h0 (Y.tr h0) + 1 := by rw [threadTime_of hσ0 hex0]
        _ ≤ 59 := by omega
        _ < blockAt (K / 128 - 1) + 4190 + 2 * i.val := by unfold blockAt blockSpan; omega

/-- **Progress at a loader's tail drain.** A pending loader at the drain poll of a slot's empty
barrier, whose last event is released, extends a maximal execution or passes to an obligation of
smaller rank. -/
theorem loader_drain_steps (hF : DrainWaitFacts L mem0) (hpre : Pre P L mem0)
    (hmax : Maximal L kernel Prod mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g)
    {l : Loader.D} {i : Fin 4}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.loader l))))
      (hs : l.site = .drain i)
    (hrel : Step.Released L X g) : V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L)
      (rank L) X (.thread g) := by
  have hX := hmax.1
  have ht := hF.thread X hX
  have hg := hp.1
  have hblock := hpre.block
  obtain ⟨t, hrun⟩ := V5.Frame.run_some hX (hF.ub X hX) hp
  have hne := trace_ne_nil_of_role hσ
  set cta := g / L.block with hcta
  set m := InputRing.emptyLoc L cta i with hm
  -- the barrier is initialized, so it has a state
  have hgrid : cta < L.grid := by
    have : g < L.grid * L.block := hg
    rw [hcta, Nat.div_lt_iff_lt_mul (by omega)]
    exact this
  have hw11 : g % L.block / 32 = 11 := by
    have := ht.role_warp hg (le_refl _) hσ
    simpa [roleWarp] using this
  obtain ⟨ipc, hinit⟩ := ht.ring_init_exists (b := ⟨.input, i.val, false⟩) hg (by omega)
    (le_refl _) hσ
    (by simp only [Bar.Valid, Ring.slots]; exact i.isLt) hgrid rfl
  have hloc : Bar.loc L cta ⟨.input, i.val, false⟩ = m := (InputRing.emptyLoc_bar L cta i).symm
  rw [hloc] at hinit
  obtain ⟨i0, r, hr, -, hra, -, -⟩ := init_record_of_actual_get hX hinit
  obtain ⟨before, hstate⟩ := stateBefore_length_some (hX.tma.2.2.1 m).1 (objects_noInval hX ht m)
      (List.mem_of_getElem? hr)
    hra (by simp only [Bar.count]; decide)
  -- the rank of the loader
  have hrank : rank L X (.thread g) = Loader.vtime (loaderCount L g (X.tr g)) l := by
    rw [rank_released hrel, threadTime_of hσ (by simp [ThreadD.exitOff, Loader.exitOff, hs])]
    simp [ThreadD.vtime]
  refine Descent.mbar_wait_steps prod_wfFree (hF.ub X hX) hmax hp hrel hne
    (fun t hrun ok => ht.loader_drain_poll hg hσ hs hrun ok) hstate fun sc hafter hready hYmax => ?_
  set Y := Step.failedPoll X g (Loader.Site.drain i).pc 1 m true sc before with hY
  have htrY : Y.tr g = X.tr g ++ [⟨(Loader.Site.drain i).pc, .wait m 1 false true sc⟩] := by
    rw [hY, Step.failedPoll_tr]; simp
  have hσY : V5.Frame.stateAt (code L) Y g (Y.tr g).length = some (some (.inr (.loader l))) := by
    simp only [V5.Frame.stateAt, List.take_length]
    rw [htrY]
    exact hafter
  have hσpY : V5.Frame.stateAt (code L) Y g ((Y.tr g).length - 1) = some (some (.inr
    (.loader l))) :=
    by
    simp only [V5.Frame.stateAt]
    rw [htrY, List.length_append, List.length_singleton, Nat.add_sub_cancel,
      List.take_left' rfl]
    simpa [V5.Frame.stateAt] using hσ
  have hlastY : (Y.tr g).getLast? = some ⟨(Loader.Site.drain i).pc, .wait m 1 false true sc⟩ := by
    rw [htrY]; simp
  have hstateY : stateBefore (Y.objects m) (Y.objects m).length = some before := by
    rw [hY, Step.failedPoll_objects]
    simp only [ite_true, List.length_append, List.length_singleton]
    simp [stateBefore, Step.failedRecord]
  obtain ⟨o', hobl, hlt⟩ := drain_blocker_rank hF hpre hYmax hg hσY hs hσpY hlastY rfl hstateY
    hready
  have hK : loaderCount L g (Y.tr g) = loaderCount L g (X.tr g) := by
    rw [htrY]
    simp [loaderCount, V5.okPolls, List.countP_append, okPoll, sourceWaitSuccess]
  refine ⟨o', hobl, ?_⟩
  rw [hrank, ← hK]
  exact hlt

end

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end

section
/-! # An issued tensor store completes

An open store obligation of a maximal execution is an issued TMA store whose observation is not yet
fully done. Every byte the store reads has a source write visible to its read, and every visible
write has a defined byte (`OutputSources`), so the store makes progress: its missing
reads are recorded from the latest visible writers, then its writes and its completion flags
(`Step.StoreDone.pending_issue_visible`). A maximal execution has no such store
(`store_obl_steps`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

/-- The facts the open store obligation's step uses, for every consistent execution. -/
structure StoreFacts (L : Launch) (mem0 : Mem0) : Prop where
  ub : ∀ Y, Consistent L kernel Prod mem0 Y → ¬ HasUb Y
  thread : ∀ Y, Consistent L kernel Prod mem0 Y → ThreadFacts L Y
  sources : ∀ Y, Consistent L kernel Prod mem0 Y → OutputSources L Y

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **An open store obligation steps.** An issued tensor store whose observation is not fully done
extends the execution by a counted event. -/
theorem store_obl_steps (hF : StoreFacts L mem0)
    (hmax : Maximal L kernel Prod mem0 X) (hsg : SyncGuarded L kernel X)
    (ho : Descent.Obl L X .store) : V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L)
      (rank L) X .store := by
  classical
  have hX := hmax.1
  obtain ⟨i, a, spec, hi, hn⟩ : ∃ i a spec, X.TensorStoreIssue i a spec ∧
      ¬ ∃ o, X.tensorStores i = some o ∧ o.effects.fullDone = true := by
    by_contra hc
    push Not at hc
    exact ho fun i a spec hi => hc i a spec hi
  have ht := hF.thread X hX
  obtain ⟨pc, hge⟩ := hi
  have hht : i.1 < L.threads := V5.Frame.lt_of_get hX hge
  obtain ⟨d, hσ⟩ := V5.Frame.state_of_noUb ht.sound hX ht.tracked (hF.ub X hX) hge
  obtain ⟨c, st, rfl, hsite, hvalid, b, cls, origin, hsp⟩ := ht.cons_tma hht hge hσ
  exact .inl (Step.StoreDone.pending_issue_visible hX (fun Y a ha => prod_wfFree a ha Y)
    ⟨a, pc, hge⟩ hvalid hn (hF.sources X hX i a spec ⟨pc, hge⟩) hsg (by rw [hsp]))

end

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end

section
/-! # The progress assembly: every open obligation steps

Every open obligation of a maximal execution steps (`obl_steps`), so every maximal execution is
complete (`progress_of_classes`, through `V5.Descent.progress_of_steps`).

A pending thread splits on its last event.

* Not released (`Step.Released` fails): its last event blocks and is not ready
  (`unreleased_cases`). An unrecorded cluster operation (`cluster_last_steps`), a register request
  some lane of the warp has not matched (`reg_wait_steps`), a paired Tensor Memory operation that
  cannot return yet (`tmem_wait_steps`), an unreleased named barrier arrival (`bar_wait_steps`), a
  Tensor Memory load or wait some lane of the warp has not reached (`tc_data_steps`), or a
  bulk-group wait whose stores are open (`bulk_unready_steps`). After an allocation completes,
  a lane waiting for the address can advance its warp's leader through the result store
  (`allocation_publication`).
* Released, machine stopped: the thread performs its undefined behaviour (`V5.Descent.dead_steps`).
* Released, machine at a state: the kind of its next event (`nextKind`) picks the class. The
  mbarrier waits (loader empty, MMA full, both accumulator waits, CLC response, acknowledgement)
  poll (`Descent.mbar_wait_steps` through the class theorems; the loader's tail drain among them);
  the cluster, named barrier, register and Tensor Memory sites perform their operation
  (`*_next_steps`); a plain event, the exit, an mbarrier initialization or arrival, an MMA, a
  commit, a copy issue, a cancellation request and a read, a Tensor Memory load and its wait are
  performed (`NextPlain.lean`, `NextObject.lean`, `NextTc.lean`, `NextIssue.lean`, `NextRead.lean`,
  `TcLoad.lean`); a warp collective by `warp_steps` (`NextSteps L mem0 .warp`).

The asynchronous obligations: CLC notifications, linear copies, arrive-ons and commits drain
(`clc_steps`, `bulk_steps`, `arriveOn_steps`, `commit_steps`); the paired Tensor Memory
obligations pass to a pending thread (`tmem_steps`); an issued tensor store completes once its
staging bytes have visible sources (`store_obl_steps`); MMAs and tensor copies by
`ClassFacts.mmaObl` and `tensorObl`.

The per-execution facts the classes use are `ClassFacts`, instantiated at the top of the
tree (`Proof/ProgressFacts.lean`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain MBarrier Classical

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

/-- The per-execution facts and blocker exports the proved classes use. -/
structure ClassFacts (L : Launch) (mem0 : Mem0) : Prop where
  /-- No consistent execution is unsafe. -/
  safe : ∀ Y, Consistent L kernel Prod mem0 Y → ¬ Unsafe L kernel Prod mem0 Y
  thread : ∀ Y, Consistent L kernel Prod mem0 Y → ThreadFacts L Y
  /-- Synchronization is guarded (`SyncGuarded`). -/
  guard : ∀ Y, Consistent L kernel Prod mem0 Y → SyncGuarded L kernel Y
  agree : ∀ Y, Consistent L kernel Prod mem0 Y → AllResponsesAgree L Y
  clusterAll : ∀ Y, Consistent L kernel Prod mem0 Y → ClusterExitAll L Y
  /-- The accumulator ring's values. -/
  words : ∀ Y, Consistent L kernel Prod mem0 Y → TmemWords L Y
  loader : LoaderEmptyFacts L mem0
  drain : DrainWaitFacts L mem0
  store : StoreFacts L mem0
  /-- An issued MMA that has not completed. -/
  mmaObl : ∀ X, Maximal L kernel Prod mem0 X → Descent.Obl L X .mma →
    V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L) (rank L) X .mma
  /-- An issued tensor copy that has not notified. -/
  tensorObl : ∀ X, Maximal L kernel Prod mem0 X → Descent.Obl L X .tensor →
    V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L) (rank L) X .tensor
  mmaFull : MmaFullFacts L mem0
  acc : AccWaitFacts L mem0
  consAcc : ConsAccBlocked L mem0
  clc : ClcWaitFacts L mem0
  /-- A consumer at its CLC response wait finds its CTA's response barrier initialized. -/
  consClcInit : ∀ Y g (c : Consumer.D), Consistent L kernel Prod mem0 Y → g < L.threads →
    V5.Frame.stateAt (code L) Y g (Y.tr g).length = some (some (.inr (.cons c))) → c.site
      = .clcWait →
    ∃ pc, Y.get (g / L.block * L.block, (⟨.clc, 0, true⟩ : Bar).initIndex) =
      some ⟨pc, .mbInit (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (⟨.clc, 0, true⟩ : Bar).count⟩
  /-- The machine does not stop after a cluster operation, a named barrier arrival or a
  bulk-group wait. -/
  live : ∀ Y g, Consistent L kernel Prod mem0 Y → g < L.threads → 0 < (Y.tr g).length →
    ((∃ pc op, Y.get (g, (Y.tr g).length - 1) = some ⟨pc, .cluster op⟩) ∨
      (∃ pc id cnt, Y.get (g, (Y.tr g).length - 1) = some ⟨pc, .bar id cnt⟩) ∨
      ∃ pc m n, Y.get (g, (Y.tr g).length - 1) = some ⟨pc, .bulkWait m n⟩) →
    V5.Frame.stateAt (code L) Y g (Y.tr g).length ≠ none

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **The failing part of a release.** A thread whose last event is not released has a blocking
last event that is not ready (`Descent.unreleased_cases`): a cluster operation, a register request,
a paired Tensor Memory operation that cannot return yet, a named barrier arrival, a Tensor Memory
load or wait, or a bulk-group wait. The kernel has no `bar.arrive` and no `cp.async` group wait. -/
theorem unreleased_cases {g : Nat} (hX : Consistent L kernel Prod mem0 X)
    (h : ¬ Step.Released L X g) :
    (∃ pc op, X.get (g, (X.tr g).length - 1) = some ⟨pc, .cluster op⟩ ∧
      ¬ Ready L X (g, (X.tr g).length - 1)) ∨
    RegWait L X g ∨ TmemWait L X g ∨
    (∃ pc id cnt, X.get (g, (X.tr g).length - 1) = some ⟨pc, .bar id cnt⟩) ∨
    (∃ e, X.get (g, (X.tr g).length - 1) = some e ∧ isTcData e = true) ∨
    (∃ pc m n, X.get (g, (X.tr g).length - 1) = some ⟨pc, .bulkWait m n⟩ ∧
      ¬ Ready L X (g, (X.tr g).length - 1)) := by
  obtain ⟨pc, k, hq, hk, hnr⟩ := Descent.unreleased_cases h
  cases k with
  | cluster op => exact .inl ⟨pc, op, hq, hnr⟩
  | setMaxReg inc n inst => exact .inr (.inl ⟨pc, inc, n, inst, hq, hnr⟩)
  | bar id cnt mode =>
    cases mode with
    | sync => exact .inr (.inr (.inr (.inl ⟨pc, id, cnt, hq⟩)))
    | arrive => exact (hX.noBarArrive Fact.out _ pc id cnt hq).elim
  | bulkWait m n => exact .inr (.inr (.inr (.inr (.inr ⟨pc, m, n, hq, hnr⟩))))
  | asyncWait n => exact (no_asyncWait hX hq).elim
  | tc t =>
    cases t with
    | resource group dst action => exact .inr (.inr (.inl (not_ready_tmem hq hnr)))
    | ld a vals shape => exact .inr (.inr (.inr (.inr (.inl ⟨_, hq, rfl⟩))))
    | st a vals shape => exact .inr (.inr (.inr (.inr (.inl ⟨_, hq, rfl⟩))))
    | waitLd => exact .inr (.inr (.inr (.inr (.inl ⟨_, hq, rfl⟩))))
    | waitSt => exact .inr (.inr (.inr (.inr (.inl ⟨_, hq, rfl⟩))))
    | _ => simp [Kind.resume, TcKind.resume] at hk
  | _ => simp [Kind.resume] at hk

/-- A checked mbarrier with an initialization of a valid count has a state after its history. -/
theorem init_state (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {b : Bar}
    {cta pc : Nat}
    (hinit : X.get (cta * L.block, b.initIndex) = some ⟨pc, .mbInit (b.loc L cta) b.count⟩) :
    ∃ before, stateBefore (X.objects (b.loc L cta)) (X.objects (b.loc L cta)).length =
      some before := by
  obtain ⟨i0, r, hr, -, hra, -, -⟩ := init_record_of_actual_get hX hinit
  refine stateBefore_length_some (hX.tma.2.2.1 _).1 (objects_noInval hX ht _)
      (List.mem_of_getElem? hr) hra ?_
  rcases b with ⟨ring, s, full⟩
  cases ring <;> cases full <;> simp only [Bar.count] <;> decide

/-- The CTA of a thread is below the grid. -/
theorem cta_lt (hpre : Pre P L mem0) {g : Nat} (hg : g < L.threads) : g / L.block < L.grid := by
  have hb : 0 < L.block := by have := hpre.block; omega
  exact (Nat.div_lt_iff_lt_mul hb).mpr hg

/-- **A role at its CLC response wait steps** (`clc_wait_steps`): its time is at least the block
of its successful response polls plus six, and its CTA's response barrier is initialized. -/
theorem clc_class_steps (hC : ClassFacts L mem0) (hpre : Pre P L mem0)
    (hmax : Maximal L kernel Prod mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g)
    (hrel : Step.Released L X g) {d : ThreadD}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d)) (hd : d.AtClcWait) :
    V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L) (rank L) X (.thread g) := by
  have hX := hmax.1
  have hg := hp.1
  have ht := hC.thread X hX
  have hub := noUb_of_safe (hC.safe X hX)
  have hub' : ∀ k pc f, X.get (g, k) ≠ some ⟨pc, .ub f⟩ := fun k pc f h => hub ⟨(g, k), pc, f, h⟩
  have hgrid := cta_lt hpre hg
  rcases d with p | r
  · exact hd.elim
  have hne := trace_ne_nil_of_role hσ
  have hinit : ∃ pc, X.get (g / L.block * L.block, (⟨.clc, 0, true⟩ : Bar).initIndex) =
      some ⟨pc, .mbInit (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (⟨.clc, 0, true⟩ : Bar).count⟩ :=
        by
    cases r with
    | cons c => exact hC.consClcInit X g c hX hg hσ hd
    | _ =>
      refine ht.ring_init_exists hg ?_ (le_refl _) hσ (by simp [Bar.Valid, Ring.slots]) hgrid rfl
      have := ht.role_warp hg (le_refl _) hσ
      simp only [roleWarp] at this
      omega
  obtain ⟨pc, hget⟩ := hinit
  obtain ⟨before, hstate⟩ := init_state hX ht hget
  refine clc_wait_steps hC.clc hmax hp hrel hne hσ hd ?_ hstate
  cases r with
  | loader l =>
    have hs : l.site = .clcWait := hd
    have hK := ht.loader_clc_count hg hub' hσ hs
    rw [threadTime_of hσ (by simp [ThreadD.exitOff, Loader.exitOff, hs])]
    simp only [ThreadD.vtime, Loader.vtime, hs, hK, Nat.add_sub_cancel]
    unfold blockAt
    omega
  | mma m =>
    have hs : m.site = .clcWait := hd
    have hD := ht.mma_clc_count hg hub' hσ hs
    rw [threadTime_of hσ (by simp [ThreadD.exitOff, Mma.exitOff, hs])]
    simp only [ThreadD.vtime, Mma.vtime, hs, hD, Nat.mul_div_cancel_left _ (by decide : 0 < 128)]
    unfold blockAt
    omega
  | sched s =>
    have hs : s.site = .clcWait := hd
    rw [threadTime_of hσ (by simp [ThreadD.exitOff, Scheduler.exitOff, hs])]
    simp only [ThreadD.vtime, Scheduler.vtime, hs, schedCount]
    exact le_refl _
  | cons c =>
    have hs : c.site = .clcWait := hd
    have hT : consCount L g (X.tr g) =
        okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) := by
      have := ht.cons_tiles hg hub' hσ
      simpa [Consumer.tileOpen, Consumer.holds, hs] using this
    rw [threadTime_of hσ (by simp [ThreadD.exitOff, Consumer.exitOff, hs])]
    simp only [ThreadD.vtime, Consumer.vtime, hs, hT]
    omega

/-- **The leader scheduler at its acknowledgement wait steps** (`ack_wait_steps`): it runs on
its cluster's leader CTA in warp 10, its time is the block of its successful acknowledgement
polls, and its CTA's acknowledgement barrier is initialized. -/
theorem ack_class_steps (hC : ClassFacts L mem0) (hpre : Pre P L mem0)
    (hmax : Maximal L kernel Prod mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g)
    (hrel : Step.Released L X g) {s : Scheduler.D}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.sched s))))
    (hs : s.site = .ackWait) : V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L)
      (rank L) X (.thread g) := by
  have hX := hmax.1
  have hg := hp.1
  have ht := hC.thread X hX
  have hub := noUb_of_safe (hC.safe X hX)
  have hub' : ∀ k pc f, X.get (g, k) ≠ some ⟨pc, .ub f⟩ := fun k pc f h => hub ⟨(g, k), pc, f, h⟩
  have hgrid := cta_lt hpre hg
  have hne := trace_ne_nil_of_role hσ
  obtain ⟨t, hrun⟩ := V5.Frame.run_some hX hub hp
  obtain ⟨-, -, -, -, hinv, -⟩ := V5.Frame.end_at ht.sound hg hrun hσ (.inl rfl)
  have hlead : Loader.leader L g = true := CodeParams.inv_sched_lead hinv (.inl hs)
  have hw : g % L.block / 32 = 10 := by
    have := ht.role_warp hg (le_refl _) hσ
    simpa [roleWarp] using this
  obtain ⟨pc, hget⟩ := ht.ring_init_exists (b := ⟨.clc, 0, false⟩) hg (by omega) (le_refl _) hσ
    (by simp [Bar.Valid, Ring.slots]) hgrid rfl
  obtain ⟨before, hstate⟩ := init_state hX ht hget
  refine ack_wait_steps hC.clc hmax hp hrel hne (by simpa [Loader.leader] using hlead) hw
    (pcw := s.site.pc) (par := s.ap) (fun t hr ok => ?_) ?_ hstate
  · obtain ⟨t1, u, sc, h1, h2, -⟩ := ht.sched_ack_poll hg hσ hs hr ok
    exact ⟨t1, u, sc, h1, h2⟩
  · rw [threadTime_of hσ (by simp [ThreadD.exitOff, Scheduler.exitOff, hs]),
      ht.sched_ack_count hg hub' hσ hs]
    simp [ThreadD.vtime, Scheduler.vtime, hs, schedCount]

/-- **A released pending thread steps**, by the kind of its next event. -/
theorem released_steps (hC : ClassFacts L mem0) (hpre : Pre P L mem0)
    (hmax : Maximal L kernel Prod mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g)
    (hrel : Step.Released L X g) : V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L)
      (rank L) X (.thread g) := by
  have hX := hmax.1
  have hg := hp.1
  have ht := hC.thread X hX
  have hsafe := hC.safe X hX
  have hub := noUb_of_safe hsafe
  cases hσ : V5.Frame.stateAt (code L) X g (X.tr g).length with
  | none => exact V5.Descent.dead_steps prod_wfFree hmax hub ht.sound hp hσ hrel
  | some σ =>
    cases σ with
    | none => exact absurd hσ (ht.tracked g _ hg)
    | some d =>
      cases hk : nextKind d with
      | emptyWait =>
        obtain ⟨l, b, rfl, hs⟩ := nextKind_emptyWait hk
        exact loader_empty_steps hC.loader hpre hmax hp hσ hs hrel
      | fullWait =>
        obtain ⟨m, s, rfl, hs⟩ := nextKind_fullWait hk
        exact mma_full_steps hpre hC.mmaFull hmax hp hσ hs hrel
      | mmaAccWait =>
        obtain ⟨m, rfl, hs⟩ := nextKind_mmaAccWait hk
        exact mma_acc_steps hpre hub hmax ht hC.acc hp hσ hs hrel
      | consAccWait =>
        obtain ⟨c, rfl, hs⟩ := nextKind_consAccWait hk
        exact cons_acc_steps hub hmax ht hC.consAcc hp hσ hs hrel
      | clcWait => exact clc_class_steps hC hpre hmax hp hrel hσ (nextKind_clcWait hk)
      | ackWait =>
        obtain ⟨s, rfl, hs⟩ := nextKind_ackWait hk
        exact ack_class_steps hC hpre hmax hp hrel hσ hs
      | cluster => exact cluster_next_steps ht hub hmax hp hσ (nextKind_cluster hk) hrel
      | bar =>
        obtain ⟨c, rfl, hs⟩ := nextKind_bar hk
        exact bar_next_steps ht hub hmax hp hσ hs hrel
      | reg => exact reg_next_steps ht hmax hub hp hσ (nextKind_reg hk) hrel
      | tmem => exact tmem_next_steps ht hmax hub hp hσ (nextKind_tmem hk) hrel
      | warp => exact warp_steps hpre hC.thread hC.safe X g d hmax hp hσ hk hrel
      | drainWait =>
        obtain ⟨l, i, rfl, hs⟩ := nextKind_drainWait hk
        exact loader_drain_steps hC.drain hpre hmax hp hσ hs hrel
      | arrive => exact arrive_next_steps hpre ht (hC.guard X hX) hsafe hmax hp hσ hk hrel
      | init => exact init_next_steps hpre ht (hC.guard X hX) hsafe hmax hp hσ hk hrel
      | tensorLoad => exact tensorLoad_next_steps hpre ht (hC.guard X hX) hsafe hmax hp hσ hk hrel
      | tensorStore => exact tensorStore_next_steps hpre ht (hC.guard X hX) hsafe hmax hp hσ hk hrel
      | mma => exact mma_next_steps hpre ht (hC.guard X hX) hsafe hmax hp hσ hk hrel
      | commit => exact commit_next_steps hpre ht (hC.guard X hX) hsafe hmax hp hσ hk hrel
      | clcIssue => exact clcIssue_next_steps hpre ht (hC.guard X hX) hC.safe hmax hp hσ hk hrel
      | bulkWait =>
        obtain ⟨c, rfl, hs⟩ := nextKind_bulkWait hk
        exact bulk_next_steps ht hub hmax hp hσ hs hrel
      | tcLoad =>
        exact tc_load_next_steps ht (hC.words X hX) (hC.guard X hX) hsafe hmax hp hσ hk hrel
      | read => exact read_next_steps ht (hC.guard X hX) hub hmax hp hσ hk hrel
      | plain => exact plain_next_steps hpre ht (hC.guard X hX) hsafe hmax hp hσ hk hrel
      | exit => exact exit_next_steps ht hub hmax hp hσ hk hrel

/-- **A pending thread steps**: by the failing part of its release, or by its next event. -/
theorem thread_steps (hC : ClassFacts L mem0) (hpre : Pre P L mem0)
    (hmax : Maximal L kernel Prod mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g) :
    V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L) (rank L) X (.thread g) := by
  have hX := hmax.1
  have hg := hp.1
  have ht := hC.thread X hX
  have hsafe := hC.safe X hX
  have hub := noUb_of_safe hsafe
  by_cases hrel : Step.Released L X g
  · exact released_steps hC hpre hmax hp hrel
  rcases unreleased_cases hX hrel with
    ⟨pc, op, hlast, hnr⟩ | hw | hw | ⟨pc, id, cnt, hlast⟩ | ⟨e, hlast, hd⟩ | ⟨pc, m, n, hlast, hnr⟩
  · cases hσ : V5.Frame.stateAt (code L) X g (X.tr g).length with
    | none =>
      have hl : 0 < (X.tr g).length := by
        have := len_of_get hlast
        simp only at this
        omega
      exact absurd hσ (hC.live X g hX hg hl (.inl ⟨pc, op, hlast⟩))
    | some σ =>
      cases σ with
      | none => exact absurd hσ (ht.tracked g _ hg)
      | some dg => exact cluster_last_steps hpre ht hub hmax hp hσ hlast hnr
  · exact reg_wait_steps hpre ht hsafe hmax hp hw
  · by_cases hret : Tmem.Pair.ReturnReady L X (g, (X.tr g).length - 1)
    · obtain ⟨pc, group, dst, action, he, hn⟩ := hw
      cases action with
      | alloc n =>
        rcases allocation_publication hpre ht hX hub he hret with
          published | ⟨_, _, _, hp', hr', hstate⟩
        · exact (hn (Tmem.Pair.ReturnReady.ready hX.tmemPair he hret
            (fun _ _ _ => published))).elim
        · exact plain_next_steps hpre ht (hC.guard X hX) hsafe hmax hp' hstate rfl hr'
      | dealloc base n =>
        exact (hn (Tmem.Pair.ReturnReady.ready hX.tmemPair he hret
          (fun _ h _ => by cases h))).elim
      | relinquish =>
        exact (hn (Tmem.Pair.ReturnReady.ready hX.tmemPair he hret
          (fun _ h _ => by cases h))).elim
    · exact tmem_wait_steps hpre ht hsafe hmax hw hret
  · -- the arrival was a consumer's, on a barrier of 128 threads
    have hl : 0 < (X.tr g).length := by
      have := len_of_get hlast
      simp only at this
      omega
    obtain ⟨d0, hd0⟩ := V5.Frame.state_of_noUb ht.sound hX ht.tracked hub hlast
    obtain ⟨c0, rfl⟩ := ht.bar_role hg hlast hd0 rfl
    have hcnt : cnt = some 128 := by
      rcases (ht.cons_out hg hlast hd0).2.2.2.2.1 id cnt rfl with
        ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> exact h
    subst hcnt
    have hlast' : (X.tr g)[(X.tr g).length - 1]? = some ⟨pc, .bar id (some 128)⟩ := hlast
    have hsucc := V5.Frame.stateAt_succ (C := code L) hlast'
    rw [Nat.sub_add_cancel hl, hd0] at hsucc
    cases hσ : V5.Frame.stateAt (code L) X g (X.tr g).length with
    | none => exact absurd hσ (hC.live X g hX hg hl (.inr (.inl ⟨pc, id, some 128, hlast⟩)))
    | some σ =>
      cases σ with
      | none => exact absurd hσ (ht.tracked g _ hg)
      | some dg =>
        rw [hσ] at hsucc
        have hn : (Consumer.next L g c0 ⟨pc, .bar id (some 128)⟩).map
            (Option.map (Sum.inr ∘ Prologue.Role.cons)) = some (some dg) := hsucc.symm
        rcases hcn : Consumer.next L g c0 ⟨pc, .bar id (some 128)⟩ with _ | _ | c
        · rw [hcn] at hn
          cases hn
        · rw [hcn] at hn
          cases hn
        · rw [hcn] at hn
          simp only [Option.map_some, Option.some.injEq, Function.comp_apply] at hn
          subst hn
          exact bar_wait_steps hpre ht hub hmax (hC.agree X hX)
            (hC.clusterAll X hX) hp hσ hlast hrel
  · exact tc_data_steps ht (hC.words X hX) hsafe hmax (hC.agree X hX) (hC.clusterAll X hX) hp
      hlast hd hrel
  · have hl : 0 < (X.tr g).length := by
      have := len_of_get hlast
      simp only at this
      omega
    exact bulk_unready_steps ht hub hmax hp hlast hnr
      (hC.live X g hX hg hl (.inr (.inr ⟨pc, m, n, hlast⟩)))

/-- **Every open obligation steps.** -/
theorem obl_steps (hC : ClassFacts L mem0) (hpre : Pre P L mem0)
    (hmax : Maximal L kernel Prod mem0 X) {o : Descent.Obligation} (ho : Descent.Obl L X o) :
    V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L) (rank L) X o := by
  have hX := hmax.1
  have ht := hC.thread X hX
  have hsafe := hC.safe X hX
  have hub := noUb_of_safe hsafe
  cases o with
  | thread g => exact thread_steps hC hpre hmax ho
  | bulk => exact bulk_steps hmax ht hub ho
  | arriveOn => exact arriveOn_steps hmax ho
  | mma => exact hC.mmaObl X hmax ho
  | clc => exact clc_steps hmax ho
  | tensor => exact hC.tensorObl X hmax ho
  | store => exact store_obl_steps hC.store hmax (hC.guard X hmax.1) ho
  | commit => exact commit_steps hmax ho
  | tmem => exact tmem_steps hpre ht hsafe hmax ho

/-- **Progress from the classes.** Given the per-execution facts of the classes, every maximal
execution is complete. -/
theorem progress_of_classes (hC : ClassFacts L mem0)
    (hpre : Pre P L mem0) : ProgressGoal kernel Prod L mem0 :=
  V5.Descent.progress_of_steps (Descent.Obl L) (rank L)
    (fun _ _ hn => Descent.cover hn)
    fun _ _ hmax ho => obl_steps hC hpre hmax ho

end

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end

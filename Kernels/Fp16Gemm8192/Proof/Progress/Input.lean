-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Progress.Cluster
public import Lemmas.Protocol.MbarPending
public import Lemmas.Hw.MBarrier.MBarrierInitOrder
public import Lemmas.Protocol.CountNth
public import Lemmas.Exec.Order.ElectOrdinal
import Kernels.Fp16Gemm8192.Proof.Support

public section

section
/-! # Progress at a loader's empty wait

The first wait class of the descent. A pending loader at a slot's empty wait, whose last event no
longer blocks, either polls the barrier successfully (a counted extension, when the barrier is
ready) or is blocked (`loader_empty_steps`). Then a failed poll is appended, which keeps the
execution maximal (`Step.failed_poll_maximal`), and the slot is outstanding: one MMA consumer of
the cluster left as many notifications on the barrier as its phase (`InputBlocked`). Its warp
provides a blocker of smaller rank:

* an undelivered commit (the `commit` obligation, of rank 0);
* a lane that has not elected yet, before every k-block in the schedule (`mma_unelected`);
* the elected lane, still working: its commits to the slot are at most the notifications
  (`CommitsCounted`), so it committed at most up to the k-block four before the loader's, and its
  next event is earlier in the schedule (`ringAt_lt`).

The elected lane cannot have finished: it would have committed every k-block of the task the
loader is in, since both read the same responses (`AllResponsesAgree`) and the loader read only
claims (`ThreadFacts.loader_tasks`, `ThreadFacts.mma_leader`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain MBarrier AsyncCopy Classical

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

theorem ringAt_lt {D K : Nat} (h : D + 4 ≤ K) : ringAt D + 21 < ringAt K := by
  unfold ringAt blockAt blockSpan
  omega

theorem ringAt_pos (K : Nat) : 58 < ringAt K := by
  unfold ringAt blockAt
  omega

/-- A working MMA thread's next event is no later than its next commit. -/
theorem mma_vtime_le (m : Mma.D) (D : Nat) (hs : m.site ≠ .elect) (he : Mma.exitOff m = none)
    (hr : match m.site with
     | .full s | .mma s _ | .commit s => D % 128 = m.q + s.val ∧ m.q % 4 = 0
     | .clcWait | .clcLoad | .clcStatus | .clcFirst | .clcFence | .ack | .accWait => D % 128 = 0
     | .accCommit => 128 ≤ D ∧ D % 128 = 0
     | _ => True) :
    Mma.vtime D m ≤ ringAt D + 20 := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := m
  cases site <;> simp only [Mma.exitOff, reduceCtorEq] at he hs <;>
    simp only [Mma.vtime, ringAt, blockAt, blockSpan] at hr ⊢ <;> omega

/-- The protocol exports the loader's empty-wait step uses, for every consistent execution. -/
structure LoaderEmptyFacts (L : Launch) (mem0 : Mem0) : Prop where
  ub : ∀ Y, Consistent L kernel Prod mem0 Y → ¬ HasUb Y
  thread : ∀ Y, Consistent L kernel Prod mem0 Y → ThreadFacts L Y
  blocked : ∀ Y, Consistent L kernel Prod mem0 Y → InputBlocked L Y
  agree : ∀ Y, Consistent L kernel Prod mem0 Y → AllResponsesAgree L Y
  commits : ∀ Y, Consistent L kernel Prod mem0 Y → CommitsCounted L Y

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The thread's state after a trace that is not empty. -/
theorem trace_ne_nil_of_role {g : Nat} {r : Prologue.Role}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr r))) : X.tr g ≠ [] := by
  intro h
  simp only [V5.Frame.stateAt, h, List.length_nil, List.take_zero] at hσ
  cases hσ

theorem emptyLoc_eq (L : Launch) (cta : Nat) (s : Fin 4) :
    InputRing.emptyLoc L cta s = inputEmpty L cta s := by
  simp only [InputRing.emptyLoc, inputEmpty, Bar.loc, Bar.off]
  congr 1
  omega

/-- **The elected lane of an election.** The lane that an election of thread `h` elects is a
thread of the same warp with an election of the same instance that elects itself: the election
returned, so the election of each lane of its mask is present (`elect_ready`), and the elections of
one instance in one warp agree on the leader. -/
theorem elected_lane {Y : Execution} (hpre : Pre P L mem0) (hY : Consistent L kernel Prod mem0 Y)
    {h j epc mask inst ld : Nat} (hh : h < L.threads) (hE : Y.Elect (h, j) epc mask inst ld) :
    ∃ h' j' epc', h' < L.threads ∧ h' / L.block = h / L.block ∧
      h' % L.block / 32 = h % L.block / 32 ∧ Y.Elect (h', j') epc' mask inst (laneOf L h') := by
  have hblock := hpre.block
  have hmem := (hY.elect.1 _ _ _ _ _ hE).2.2
  obtain ⟨-, -, j', epc', ld', rfl, hE'⟩ := elect_ready hY hE _ (elect_need_mem hE hmem)
  have hld := hmem.1
  have hh' : warpLane L h ld < L.threads := by
    have : h < L.grid * L.block := hh
    simp only [warpLane, laneOf, Launch.threads]
    rw [hblock] at this ⊢
    omega
  have hc : warpLane L h ld / L.block = h / L.block := by
    simp only [warpLane, laneOf]; rw [hblock]; omega
  have hw : warpLane L h ld % L.block / 32 = h % L.block / 32 := by
    simp only [warpLane, laneOf]; rw [hblock]; omega
  have hsw : SameWarp L h (warpLane L h ld) := ⟨⟨hh, hh', hc.symm⟩, hw.symm⟩
  obtain ⟨-, -, rfl, -⟩ := hY.elect.2.1 _ _ _ _ _ _ _ _ _ hE hE' hsw
  have hlane : laneOf L (warpLane L h ld) = ld := by
    simp only [warpLane, laneOf]; rw [hblock]; omega
  refine ⟨_, j', epc', hh', hc, hw, ?_⟩
  rw [hlane]
  exact hE'

/-- **The blocker of a loader at a slot's empty wait.** In a maximal execution where a loader
stopped at a failed poll of a not-ready empty barrier, some open obligation ranks below the
loader's next event. -/
theorem loader_blocker_rank (hF : LoaderEmptyFacts L mem0) (hpre : Pre P L mem0)
    {Y : Execution} (hY : Maximal L kernel Prod mem0 Y) {g : Nat} (hg : g < L.threads)
    {l : Loader.D} {b : Fin 8}
    (hσ : V5.Frame.stateAt (code L) Y g (Y.tr g).length = some (some (.inr (.loader l))))
      (hs : l.site = .wait b)
    (hσp : V5.Frame.stateAt (code L) Y g ((Y.tr g).length - 1) = some (some (.inr (.loader l))))
    {pc : Nat} {m : Loc} {p : Nat} {acq : Bool} {sc : MbarScope}
    (hlast : (Y.tr g).getLast? = some ⟨pc, .wait m p false acq sc⟩) {before : State}
    (hstate : stateBefore (Y.objects (InputRing.emptyLoc L (g / L.block) (InputRing.slotOf b)))
      (Y.objects (InputRing.emptyLoc L (g / L.block) (InputRing.slotOf b))).length = some before)
    (hpar : before.phase % 2 = InputRing.producerParity b % 2) :
    ∃ o', Descent.Obl L Y o' ∧ rank L Y o' < ringAt (loaderCount L g (Y.tr g)) := by
  have hYc := hY.1
  have ht := hF.thread Y hYc
  have hblock := hpre.block
  obtain ⟨hout, b', hcnt⟩ := hF.blocked Y hYc g l b pc m p acq sc before hg hσ hs hlast hstate hpar
  set cta := g / L.block with hcta
  set c := cta / 2 with hc
  set s := InputRing.slotOf b with hsdef
  set K := loaderCount L g (Y.tr g) with hK
  obtain ⟨hslots, hwait⟩ := ht.loader_rank hg hσ
  obtain ⟨hKq, hq8⟩ := hwait b hs
  have hsv : s.val = b.val % 4 := rfl
  have hKs : okPolls (InputRing.emptyLoc L cta s) (Y.tr g) = (K + 3 - s.val) / 4 := by
    rw [emptyLoc_eq]; exact hslots s
  have hphase : before.phase + 1 = (K + 3 - s.val) / 4 := hout.trans hKs
  have hb8 := b.isLt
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
    · simp only [rank]
      exact Nat.lt_of_lt_of_le (by decide) (ringAt_pos K).le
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
    have hcom := hF.commits Y hYc hall h' b' ⟨cta % 2, Nat.mod_lt _ (by decide)⟩ s hh' hsel
    have hcom' : (Y.tr h').countP (commitsTo (inputEmpty L (h' / L.block) s)) ≤ before.phase := by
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
      have hDs := hcs s
      have hDK : D + 4 ≤ K := by omega
      refine ⟨.thread h', ⟨hh', fun hcan => hne' hcan.1, fun pc' hl => ?_⟩, ?_⟩
      · rw [ht.exited_state hh' hl] at hσh
        cases hσh
      · calc rank L Y (.thread h') ≤ threadTime L Y h' + 1 := rank_thread_le
          _ = Mma.vtime D mm + 1 := by rw [threadTime_of hσh hex]; rfl
          _ ≤ ringAt D + 21 := by have := mma_vtime_le mm D hsite hex hrel; omega
          _ < ringAt K := ringAt_lt hDK
    · -- finished: impossible, it read a response the loader read as a claim
      exfalso
      set R := okPolls (Bar.loc L (h' / L.block) ⟨.clc, 0, true⟩) (Y.tr h')
      have hDs := hper s
      have hRK : 128 * R + 4 ≤ K := by omega
      obtain ⟨hRl, hreads⟩ := ht.loader_tasks hg hσ hs
      have hR1 : R - 1 + 1 ≤ okPolls (Bar.loc L cta ⟨.clc, 0, true⟩) (Y.tr g) := by
        rw [← hRl]; omega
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
        obtain ⟨pcr1, src1, bs1, rr1, hr1, hf1, hrr1, hcl1⟩ := hreads j1 pc1 p1 acq1 sc1 hw1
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
    · -- dead: no longer followed, so of rank 0
      refine ⟨.thread h', ⟨hh', fun hcan => hne' hcan.1, hdead.2⟩, ?_⟩
      · calc rank L Y (.thread h') ≤ threadTime L Y h' + 1 := rank_thread_le
          _ = 1 := by simp [threadTime, hdead.1]
          _ < ringAt K := by have := ringAt_pos K; unfold ringAt blockAt at *; omega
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
        _ < ringAt K := by have := ringAt_pos K; unfold ringAt blockAt at *; omega

/-- **Progress at a loader's empty wait.** A pending loader at a slot's empty wait, whose last
event is released, extends a maximal execution or passes to an obligation of smaller rank. -/
theorem loader_empty_steps (hF : LoaderEmptyFacts L mem0) (hpre : Pre P L mem0)
    (hmax : Maximal L kernel Prod mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g)
    {l : Loader.D} {b : Fin 8}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.loader l))))
      (hs : l.site = .wait b)
    (hrel : Step.Released L X g) : V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L)
      (rank L) X (.thread g) := by
  have hX := hmax.1
  have ht := hF.thread X hX
  have hg := hp.1
  have hblock := hpre.block
  obtain ⟨t, hrun⟩ := V5.Frame.run_some hX (hF.ub X hX) hp
  have hne := trace_ne_nil_of_role hσ
  set cta := g / L.block with hcta
  set s := InputRing.slotOf b
  set m := InputRing.emptyLoc L cta s with hm
  -- the barrier is initialized, so it has a state
  have hgrid : cta < L.grid := by
    have : g < L.grid * L.block := hg
    rw [hcta, Nat.div_lt_iff_lt_mul (by omega)]
    exact this
  have hw11 : g % L.block / 32 = 11 := by
    have := ht.role_warp hg (le_refl _) hσ
    simpa [roleWarp] using this
  obtain ⟨ipc, hinit⟩ := ht.ring_init_exists (b := ⟨.input, s.val, false⟩) hg (by omega)
    (le_refl _) hσ
    (by simp only [Bar.Valid, Ring.slots]; exact s.isLt) hgrid rfl
  have hloc : Bar.loc L cta ⟨.input, s.val, false⟩ = m := (InputRing.emptyLoc_bar L cta s).symm
  rw [hloc] at hinit
  obtain ⟨i0, r, hr, -, hra, -, -⟩ := init_record_of_actual_get hX hinit
  obtain ⟨before, hstate⟩ := stateBefore_length_some (hX.tma.2.2.1 m).1 (objects_noInval hX ht m)
      (List.mem_of_getElem? hr)
    hra (by simp only [Bar.count]; decide)
  -- the rank of the loader
  have hrank : rank L X (.thread g) = ringAt (loaderCount L g (X.tr g)) := by
    rw [rank_released hrel, threadTime_of hσ (by simp [ThreadD.exitOff, Loader.exitOff, hs])]
    simp [ThreadD.vtime, Loader.vtime, hs]
  refine Descent.mbar_wait_steps prod_wfFree (hF.ub X hX) hmax hp hrel hne
    (fun t hrun ok => ht.loader_poll hg hσ hs hrun ok) hstate fun sc hafter hready hYmax => ?_
  set Y := Step.failedPoll X g (Loader.Site.wait b).pc (InputRing.producerParity b) m true sc
    before with hY
  have htrY : Y.tr g = X.tr g ++ [⟨(Loader.Site.wait b).pc,
      .wait m (InputRing.producerParity b) false true sc⟩] := by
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
  have hlastY : (Y.tr g).getLast? = some ⟨(Loader.Site.wait b).pc,
      .wait m (InputRing.producerParity b) false true sc⟩ := by
    rw [htrY]; simp
  have hstateY : stateBefore (Y.objects m) (Y.objects m).length = some before := by
    rw [hY, Step.failedPoll_objects]
    simp only [ite_true, List.length_append, List.length_singleton]
    simp [stateBefore, Step.failedRecord]
  obtain ⟨o', hobl, hlt⟩ := loader_blocker_rank hF hpre hYmax hg hσY hs hσpY hlastY hstateY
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
/-! # The arithmetic of an MMA thread's full-wait blocker

An MMA thread at its full wait on slot `s` has made `D = 4 u + s` commits, where `u` is its phase.
A loader of its cluster that blocks it has issued (or arrived) fewer than `u + 1` rounds on that
slot's full barrier. Its successful empty polls are fixed by its site (`SiteK`) and by its count
`K`, and its exact counts give `K`'s slot count. The lemmas here bound the loader's next event by
the MMA's block: a loader at a K-loop site has its current block at most `D`, and a loader at a
task-end or drain site has at most `D / 128` tasks. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

/-- The ring steps are monotone. -/
theorem ringAt_mono {j k : Nat} (h : j ≤ k) : ringAt j ≤ ringAt k := by
  unfold ringAt blockAt blockSpan
  omega

/-- A task-end block of an earlier task is below every ring step of the MMA's block. -/
theorem blockAt_pred_le {R D : Nat} (h1 : 1 ≤ R) (h : 128 * R ≤ D) :
    blockAt (R - 1) + 4200 ≤ ringAt D := by
  unfold ringAt blockAt blockSpan
  omega

/-- A loader's site against its successful empty polls `K`: the same facts as
`ThreadFacts.loader_site_count`. -/
@[expose] def SiteK (l : Loader.D) (K : Nat) : Prop :=
  match l.site with
  | .wait b => K % 128 = l.q + b.val ∧ l.q % 8 = 0
  | .load b _ | .arrive b => 0 < K ∧ (K - 1) % 128 = l.q + b.val
  | .clcWait | .clcLoad | .clcStatus | .clcFirst | .clcFence | .ack => 128 ≤ K ∧ K % 128 = 0
  | .drain i => 128 ≤ K ∧ K % 128 = i.val
  | _ => True

/-- A task-end site's time is below the block of its task's end, four thousand blocks in. -/
theorem vtime_clc_le (K : Nat) (d : Loader.D)
    (h : d.site = .clcWait ∨ d.site = .clcLoad ∨ d.site = .clcStatus ∨ d.site = .clcFirst ∨
      d.site = .clcFence ∨ d.site = .ack) :
    Loader.vtime K d ≤ blockAt (K / 128 - 1) + 4180 := by
  obtain ⟨site, m, n, q, cp, resp, x⟩ := d
  rcases h with h | h | h | h | h | h <;> dsimp only at h <;> subst h <;>
    dsimp only [Loader.vtime] <;> omega

/-- At a task-end site with `K` successful empty polls (a multiple of 128) and the MMA's phase `u`,
the loader's count on the slot is short only when its task is before the MMA's. -/
theorem clc_block_le {K D I u : Nat} {s : Fin 4} (hD : D = 4 * u + s.val)
    (hK : 128 ≤ K ∧ K % 128 = 0) (hI : I = 3 * ((K + 3 - s.val) / 4)) (hlt : I < 3 * (u + 1)) :
    blockAt (K / 128 - 1) + 4180 ≤ ringAt D := by
  have hs4 := s.isLt
  have h1 : 1 ≤ K / 128 := by omega
  have h2 : 128 * (K / 128) ≤ D := by omega
  have := blockAt_pred_le h1 h2
  omega

/-- A task-end site's loader, its time at most the block of the MMA's `D`, when its issues on the
slot are short. -/
theorem clc_vtime_of {K D I u : Nat} {d : Loader.D} {s : Fin 4} (hD : D = 4 * u + s.val)
    (hcl : d.site = .clcWait ∨ d.site = .clcLoad ∨ d.site = .clcStatus ∨ d.site = .clcFirst ∨
      d.site = .clcFence ∨ d.site = .ack)
    (hK : 128 ≤ K ∧ K % 128 = 0)
    (hI : I + Loader.remaining d s + 3 * Loader.drained d s = 3 * ((K + 3 - s.val) / 4))
    (hlt : I < 3 * (u + 1)) : Loader.vtime K d ≤ ringAt D + 8 := by
  have h0 : Loader.remaining d s = 0 ∧ Loader.drained d s = 0 := by
    obtain ⟨site, m, n, q, cp, resp, x⟩ := d
    rcases hcl with h | h | h | h | h | h <;> subst h <;> exact ⟨rfl, rfl⟩
  have hI' : I = 3 * ((K + 3 - s.val) / 4) := by
    rw [h0.1, h0.2] at hI
    omega
  have hb := clc_block_le hD hK hI' hlt
  have hv := vtime_clc_le K d hcl
  omega

/-- **A loader's time at its K-loop site, with its issues on the slot short.** A non-exit loader
whose successful empty polls fix its issues (`I + remaining + 3 drained = 3 polls`), with the MMA's
phase `u` and `D = 4 u + s`, is at most one block past the MMA's block `D`. -/
theorem vtime_of_issues {l : Loader.D} {K D I u : Nat} {s : Fin 4} (hD : D = 4 * u + s.val)
    (hdone : l.site.done = false) (hq8 : l.q % 8 = 0) (hK : SiteK l K)
    (hI : I + Loader.remaining l s + 3 * Loader.drained l s = 3 * ((K + 3 - s.val) / 4))
    (hlt : I < 3 * (u + 1)) : Loader.vtime K l ≤ ringAt D + 8 := by
  have hs4 := s.isLt
  obtain ⟨site, m, n, q, cp, resp, x⟩ := l
  cases site with
  | exitArrive => simp [Loader.Site.done] at hdone
  | exitWait => simp [Loader.Site.done] at hdone
  | exit => simp [Loader.Site.done] at hdone
  | wait b =>
    dsimp only [SiteK] at hK
    dsimp only [Loader.remaining, Loader.drained] at hI
    have hKD : K ≤ D := by omega
    have := ringAt_mono hKD
    show ringAt K ≤ ringAt D + 8
    omega
  | load b j =>
    dsimp only [SiteK] at hK
    dsimp only at hq8
    have hj := j.isLt
    have hb := b.isLt
    have hcur : K - 1 ≤ D := by
      by_cases hbs : b.val % 4 = s.val
      · have hslot : InputRing.slotOf b = s := Fin.ext hbs
        dsimp only [Loader.remaining, Loader.drained] at hI
        simp only [hslot, ↓reduceIte] at hI
        omega
      · have hslot : ¬ InputRing.slotOf b = s := fun h => hbs (congrArg Fin.val h)
        dsimp only [Loader.remaining, Loader.drained] at hI
        simp only [hslot, ↓reduceIte] at hI
        omega
    have := ringAt_mono hcur
    show ringAt (K - 1) + 2 + 2 * j.val ≤ ringAt D + 8
    omega
  | arrive b =>
    dsimp only [SiteK] at hK
    dsimp only [Loader.remaining, Loader.drained] at hI
    have hcur : K - 1 ≤ D := by omega
    have := ringAt_mono hcur
    show ringAt (K - 1) + 8 ≤ ringAt D + 8
    omega
  | clcWait =>
    exact clc_vtime_of hD (Or.inl rfl) hK hI hlt
  | clcLoad =>
    exact clc_vtime_of hD (Or.inr (Or.inl rfl)) hK hI hlt
  | clcStatus =>
    exact clc_vtime_of hD (Or.inr (Or.inr (Or.inl rfl))) hK
      hI hlt
  | clcFirst =>
    exact clc_vtime_of hD (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hK hI hlt
  | clcFence =>
    exact clc_vtime_of hD (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      hK hI hlt
  | ack =>
    exact clc_vtime_of hD (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      hK hI hlt
  | drain i =>
    dsimp only [SiteK] at hK
    dsimp only [Loader.remaining, Loader.drained] at hI
    have hi := i.isLt
    have hR : 128 * (K / 128) ≤ D := by
      split_ifs at hI <;> omega
    have hpos : 1 ≤ K / 128 := by omega
    have hb := blockAt_pred_le hpos hR
    show blockAt (K / 128 - 1) + 4190 + 2 * i.val ≤ ringAt D + 8
    omega

/-- The arrival form of `clc_block_le`: the leader's arrivals at a task-end site are its polls. -/
theorem clc_block_le_arr {K D A u : Nat} {s : Fin 4} (hD : D = 4 * u + s.val)
    (hK : 128 ≤ K ∧ K % 128 = 0) (hA : A = (K + 3 - s.val) / 4) (hlt : A < u + 1) :
    blockAt (K / 128 - 1) + 4180 ≤ ringAt D := by
  have hs4 := s.isLt
  have h1 : 1 ≤ K / 128 := by omega
  have h2 : 128 * (K / 128) ≤ D := by omega
  have := blockAt_pred_le h1 h2
  omega

/-- The arrival form of `clc_vtime_of`, at a task-end site. -/
theorem clc_vtime_of_arr {K D A u : Nat} {d : Loader.D} {s : Fin 4} (hD : D = 4 * u + s.val)
    (hcl : d.site = .clcWait ∨ d.site = .clcLoad ∨ d.site = .clcStatus ∨ d.site = .clcFirst ∨
      d.site = .clcFence ∨ d.site = .ack)
    (hK : 128 ≤ K ∧ K % 128 = 0)
    (hA : A + (if Loader.pending d s then 1 else 0) + Loader.drained d s = (K + 3 - s.val) / 4)
    (hlt : A < u + 1) : Loader.vtime K d ≤ ringAt D + 8 := by
  have h0 : (if Loader.pending d s then 1 else 0) = 0 ∧ Loader.drained d s = 0 := by
    obtain ⟨site, m, n, q, cp, resp, x⟩ := d
    rcases hcl with h | h | h | h | h | h <;> subst h <;> exact ⟨rfl, rfl⟩
  have hA' : A = (K + 3 - s.val) / 4 := by
    rw [h0.1, h0.2] at hA
    omega
  have hb := clc_block_le_arr hD hK hA' hlt
  have hv := vtime_clc_le K d hcl
  omega

/-- **A loader's time at its K-loop site, with its arrivals on the slot short.** A leader loader
whose arrivals (with its pending batch and drain) are its successful empty polls, with `A < u + 1`,
is at most one block past the MMA's block `D`. -/
theorem vtime_of_arrivals {l : Loader.D} {K D A u : Nat} {s : Fin 4} (hD : D = 4 * u + s.val)
    (hdone : l.site.done = false) (hq8 : l.q % 8 = 0) (hK : SiteK l K)
    (hA : A + (if Loader.pending l s then 1 else 0) + Loader.drained l s = (K + 3 - s.val) / 4)
    (hlt : A < u + 1) : Loader.vtime K l ≤ ringAt D + 8 := by
  have hs4 := s.isLt
  obtain ⟨site, m, n, q, cp, resp, x⟩ := l
  cases site with
  | exitArrive => simp [Loader.Site.done] at hdone
  | exitWait => simp [Loader.Site.done] at hdone
  | exit => simp [Loader.Site.done] at hdone
  | wait b =>
    dsimp only [SiteK] at hK
    dsimp only [Loader.pending, Loader.drained] at hA
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hA
    have hKD : K ≤ D := by omega
    have := ringAt_mono hKD
    show ringAt K ≤ ringAt D + 8
    omega
  | load b j =>
    dsimp only [SiteK] at hK
    dsimp only at hq8
    have hj := j.isLt
    have hb := b.isLt
    have hcur : K - 1 ≤ D := by
      by_cases hbs : b.val % 4 = s.val
      · have hslot : InputRing.slotOf b = s := Fin.ext hbs
        dsimp only [Loader.pending, Loader.drained] at hA
        simp only [hslot, decide_true, ↓reduceIte] at hA
        omega
      · have hslot : ¬ InputRing.slotOf b = s := fun h => hbs (congrArg Fin.val h)
        dsimp only [Loader.pending, Loader.drained] at hA
        simp only [hslot, decide_false, Bool.false_eq_true, ↓reduceIte] at hA
        omega
    have := ringAt_mono hcur
    show ringAt (K - 1) + 2 + 2 * j.val ≤ ringAt D + 8
    omega
  | arrive b =>
    dsimp only [SiteK] at hK
    dsimp only at hq8
    have hb := b.isLt
    have hcur : K - 1 ≤ D := by
      by_cases hbs : b.val % 4 = s.val
      · have hslot : InputRing.slotOf b = s := Fin.ext hbs
        dsimp only [Loader.pending, Loader.drained] at hA
        simp only [hslot, decide_true, ↓reduceIte] at hA
        omega
      · have hslot : ¬ InputRing.slotOf b = s := fun h => hbs (congrArg Fin.val h)
        dsimp only [Loader.pending, Loader.drained] at hA
        simp only [hslot, decide_false, Bool.false_eq_true, ↓reduceIte] at hA
        omega
    have := ringAt_mono hcur
    show ringAt (K - 1) + 8 ≤ ringAt D + 8
    omega
  | clcWait =>
    exact clc_vtime_of_arr hD (Or.inl rfl) hK hA hlt
  | clcLoad =>
    exact clc_vtime_of_arr hD (Or.inr (Or.inl rfl)) hK hA hlt
  | clcStatus =>
    exact clc_vtime_of_arr hD (Or.inr (Or.inr (Or.inl rfl))) hK
      hA hlt
  | clcFirst =>
    exact clc_vtime_of_arr hD (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      hK hA hlt
  | clcFence =>
    exact clc_vtime_of_arr hD (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      hK hA hlt
  | ack =>
    exact clc_vtime_of_arr hD (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      hK hA hlt
  | drain i =>
    dsimp only [SiteK] at hK
    dsimp only [Loader.pending, Loader.drained] at hA
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hA
    have hi := i.isLt
    have hR : 128 * (K / 128) ≤ D := by
      split_ifs at hA <;> omega
    have hpos : 1 ≤ K / 128 := by omega
    have hb := blockAt_pred_le hpos hR
    show blockAt (K / 128 - 1) + 4190 + 2 * i.val ≤ ringAt D + 8
    omega

end
end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end

section
/-! # The MMA full blocker, per execution

An MMA thread `g` of a leader CTA, stopped at a failed poll of slot `s`'s full barrier whose phase
`u` has the poll's parity, has `D = 4 u + s` commits (`mma_rank`, `mma_full_count`). The input-full
blocker (`InputFullBlocked`) names one of four things: a tensor copy on the barrier that is not
notified (rank 1), an elected warp-11 loader of the cluster whose issues on the barrier fall short
of `u + 1` rounds, an elected warp-11 loader of the leader CTA whose arrivals fall short of `u + 1`,
or an unelected warp-11 lane of the cluster (time at most 56).

A blocking loader is not in its exit stage: the counts of an exit-stage loader contradict its
shortfall, since the MMA thread has polled no more responses than the loader (`mma_polls_le_exit`,
`elected_loader_iss`, `elected_loader_arr`). Otherwise the loader's time is at most `ringAt D + 8`,
below the MMA's block `ringAt D + 10` (`vtime_of_issues`, `vtime_of_arrivals`). A thread outside its
exit stage whose time is at most `B` ranks at most `B + 1` (`rank_le_of_state`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

/-- The ring's time is above 58. -/
theorem ringAt_pos_58 (K : Nat) : 58 < ringAt K := by
  unfold ringAt blockAt blockSpan
  omega

/-- The full barrier of slot `s` that an MMA thread of `g`'s CTA polls. -/
abbrev mmaFullLoc (L : Launch) (g : Nat) (s : Fin 4) : Loc :=
  ⟨.shared, g / L.block, L.sharedBase + 8 + 8 * s.val⟩

/-- A loader's empty barrier is the input empty barrier of its CTA. -/
theorem emptyLoc_eq_inputEmpty (L : Launch) (cta : Nat) (s : Fin 4) :
    InputRing.emptyLoc L cta s = inputEmpty L cta s := by
  simp only [InputRing.emptyLoc, inputEmpty, Bar.loc, Bar.off]
  congr 1
  omega

/-- A loader not in its exit stage has no exit offset. -/
theorem exitOff_loader_none {l : Loader.D} (h : l.site.done = false) : Loader.exitOff l = none := by
  obtain ⟨site, m, n, q, cp, resp, x⟩ := l
  cases site <;> simp_all [Loader.exitOff, Loader.Site.done]

/-- The exit stage's sites. -/
theorem exit_site_of_done {l : Loader.D} (h : l.site.done = true) :
    l.site = .exitArrive ∨ l.site = .exitWait ∨ l.site = .exit := by
  obtain ⟨site, m, n, q, cp, resp, x⟩ := l
  cases site <;> simp_all [Loader.Site.done]

/-- A prologue time is at most 56. -/
theorem prologue_vtime_le (s : Prologue.Site) : Prologue.Site.vtime s ≤ 56 := by
  cases s with
  | init i =>
    have hi := i.isLt
    show 4 + 2 * i.val ≤ 56
    omega
  | shfl => decide
  | elect => decide
  | alloc => decide
  | allocWrite => decide
  | warpBar => decide
  | fence => decide
  | fenceInit => decide
  | arrive => decide
  | wait => decide
  | setMaxReg => decide
  | roleElect => decide

/-- **A thread outside its exit stage ranks at most one above its time.** A thread whose state is
`none` (dead) has time zero. -/
theorem rank_le_of_state {L : Launch} {X : Execution} {g B : Nat}
    (h : V5.Frame.stateAt (code L) X g (X.tr g).length = none ∨
      ∃ d, V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d) ∧ d.exitOff = none ∧
        d.vtime L g (X.tr g) ≤ B) :
    rank L X (.thread g) ≤ B + 1 := by
  refine le_trans rank_thread_le ?_
  rcases h with h | ⟨d, hd, he, hv⟩
  · simp [threadTime, h]
  · rw [threadTime_of hd he]
    omega

/-- **A thread whose trace is not empty, and whose cluster has every arrival, is pending** unless it
has exited: an exit would make its cluster's arrivals two. -/
theorem pending_of_cluster {L : Launch} {X : Execution} (hce : ClusterExitAll L X) {g h : Nat}
    (hg : g < L.threads) (hh : h < L.threads)
    (hc : L.clusterOfCta (h / L.block) = L.clusterOfCta (g / L.block))
    (hclg : clArrives (X.tr g) = 1) (hne : X.tr h ≠ []) : V5.Frame.Pending L X h := by
  refine ⟨hh, fun hcan => hne hcan.1, fun pc hl => ?_⟩
  have h2 := hce h pc hh hl g hg hc.symm
  omega

/-- The ordinal of a successful poll: the `r`-th successful poll of `m` is an event of the trace,
and the successful polls before it are `r`. -/
theorem okPolls_ordinal' {m : Loc} (es : List Event) {r : Nat} (hr : r < okPolls m es) :
    ∃ j e, es[j]? = some e ∧ okPoll m e = true ∧ okPolls m (es.take j) = r := by
  induction es generalizing r with
  | nil => simp [okPolls] at hr
  | cons a t ih =>
    by_cases ha : okPoll m a = true
    · have e2 : okPolls m (a :: t) = okPolls m t + 1 := by simp [okPolls, ha]
      cases r with
      | zero =>
        refine ⟨0, a, by simp, ha, ?_⟩
        simp [okPolls]
      | succ r =>
        have hr' : r < okPolls m t := by
          rw [e2] at hr
          omega
        obtain ⟨j, e, hj, he, hjr⟩ := ih hr'
        have e1 : okPolls m (a :: t.take j) = okPolls m (t.take j) + 1 := by
          simp [okPolls, ha]
        refine ⟨j + 1, e, by simpa using hj, he, ?_⟩
        rw [List.take_succ_cons, e1, hjr]
    · have ha' : okPoll m a = false := by simpa using ha
      have e2 : okPolls m (a :: t) = okPolls m t := by simp [okPolls, ha']
      have hr' : r < okPolls m t := by
        rw [e2] at hr
        exact hr
      obtain ⟨j, e, hj, he, hjr⟩ := ih hr'
      have e1 : okPolls m (a :: t.take j) = okPolls m (t.take j) := by simp [okPolls, ha']
      refine ⟨j + 1, e, by simpa using hj, he, ?_⟩
      rw [List.take_succ_cons, e1]
      exact hjr

/-- **An exit-stage loader's response polls bound the MMA's.** The loader's last response poll is
read claimless, and the MMA thread, polling the same response with a poll after it, reads it
claiming: so the MMA thread has not polled more responses than the loader. -/
theorem mma_polls_le_exit {L : Launch} {X : Execution} (ht : ThreadFacts L X)
    (hag : AllResponsesAgree L X) {g h : Nat} {mm : Mma.D} {l : Loader.D}
    (hg : g < L.threads) (hh : h < L.threads) (hcl : h / L.block / 2 = g / L.block / 2)
    (hσg : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.mma mm))))
    (hσh : V5.Frame.stateAt (code L) X h (X.tr h).length = some (some (.inr (.loader l))))
    (hdisj : (∃ i : Fin 4, l.site = .drain i) ∨ l.site = .exitArrive ∨ l.site = .exitWait ∨
      l.site = .exit)
    (hpos : 0 < okPolls (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) (X.tr h)) :
    okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) ≤
      okPolls (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) (X.tr h) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨j, pc, p, acq, sc, pcr, a, bs, rr, hwj, hrj, ha, hsz, hresp, hncl, hcnt⟩ :=
    ht.loader_exit_claim hh hσh hdisj hpos
  have hr_lt : okPolls (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) ((X.tr h).take j) <
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) := by
    omega
  obtain ⟨jm, e, hjm, hokm, hordm⟩ :=
    okPolls_ordinal' (m := Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) hr_lt
  obtain ⟨pcm, km⟩ := e
  obtain ⟨pm, acqm, scm, hkm⟩ := okPoll_wait_form hokm
  dsimp only at hkm
  subst hkm
  have hcount : okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take jm) + 1 <
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) := by
    omega
  obtain ⟨pcr2, a2, bs2, rr2, hrd2, ha2, hs2, hresp2, hcl2⟩ :=
    ht.mma_claims_before hg hσg jm pcm pm acqm scm hjm hcount
  have hbs := hag (h / L.block / 2) h g j jm pc pcm p pm pcr pcr2 acq acqm sc scm a a2 bs bs2 rfl
    hcl.symm hwj hjm (by omega) hrj ⟨ha, hsz⟩ hrd2 ⟨ha2, hs2⟩
  have hrr : rr = rr2 := by
    rw [hbs] at hresp
    exact Option.some.inj (hresp.symm.trans hresp2)
  exact hncl (by rw [hrr]; exact hcl2)

/-- **An elected loader of the cluster, short of issues on the barrier.** Its exit stage is excluded
by the counts of the exit stage and the response polls; otherwise its time is at most the MMA's
block. -/
theorem elected_loader_iss {L : Launch} {X : Execution} (ht : ThreadFacts L X) (hub : ¬ HasUb X)
    (hce : ClusterExitAll L X) (hag : AllResponsesAgree L X) {g h : Nat} {mm : Mma.D} {s : Fin 4}
    {u : Nat} (hg : g < L.threads) (hh : h < L.threads)
    (hσg : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.mma mm))))
    (hclg : clArrives (X.tr g) = 1)
    (hcl : h / L.block / 2 = g / L.block / 2)
    (hcc : L.clusterOfCta (h / L.block) = L.clusterOfCta (g / L.block))
    (hw : h % L.block / 32 = 11)
    (hel : ∃ j pc mask inst, X.Elect (h, j) pc mask inst (laneOf L h))
    (hD : mmaCount L g (X.tr g) = 4 * u + s.val)
    (htask : okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) =
      mmaCount L g (X.tr g) / 128 + 1)
    (hI : (X.tr h).countP (issuesTo (InputRing.fullLoc L (g / L.block / 2) s)) < 3 * (u + 1)) :
    ∃ o', Descent.Obl L X o' ∧ rank L X o' < ringAt (mmaCount L g (X.tr g)) + 10 := by
  have hs4 := s.isLt
  have hel' := hel
  obtain ⟨j, pc, mask, inst, hj⟩ := hel
  have hXh : X.tr h ≠ [] := by
    intro he
    have hj' : (X.tr h)[j]? = some ⟨pc, .elect mask inst (laneOf L h)⟩ := hj
    rw [he] at hj'
    simp at hj'
  have hpend := pending_of_cluster hce hg hh hcc hclg hXh
  have hnoub : ∀ k pc' f, X.get (h, k) ≠ some ⟨pc', .ub f⟩ :=
    fun k pc' f hk => hub ⟨(h, k), pc', f, hk⟩
  have hfo : Loader.fullOf L h s = InputRing.fullLoc L (g / L.block / 2) s := by
    simp only [Loader.fullOf, hcl]
  rcases hσh : V5.Frame.stateAt (code L) X h (X.tr h).length with _ | o
  · refine ⟨.thread h, hpend, ?_⟩
    have h1 := rank_le_of_state (B := 0) (Or.inl hσh)
    have h2 := ringAt_pos_58 (mmaCount L g (X.tr g))
    omega
  · cases o with
    | none => exact absurd hσh (ht.tracked h _ hh)
    | some d =>
      cases d with
      | inl p =>
        refine ⟨.thread h, hpend, ?_⟩
        have h1 := rank_le_of_state (B := 56) (Or.inr ⟨.inl p, hσh, rfl, prologue_vtime_le p.site⟩)
        have h2 := ringAt_pos_58 (mmaCount L g (X.tr g))
        omega
      | inr r =>
        have hrw := ht.role_warp hh (le_refl _) hσh
        cases r with
        | mma m =>
          simp only [roleWarp] at hrw
          omega
        | sched sd =>
          simp only [roleWarp] at hrw
          omega
        | cons c =>
          simp only [roleWarp] at hrw
          omega
        | loader l =>
          by_cases hdone : l.site.done = true
          · -- the exit stage: its counts and the MMA's response polls give a contradiction
            exfalso
            obtain ⟨hK0, hR0⟩ := ht.loader_elected_exit hh hw hel' hσh hdone
            have hex := (ht.loader_exit_exact hh hnoub hσh hdone hK0).1 s
            have hT := ht.loader_exit_tasks hh hσh hdone hK0
            have hRa := (ht.loader_rank hh hσh).1 s
            have hpoll := mma_polls_le_exit ht hag hg hh hcl hσg hσh
              (by rcases exit_site_of_done hdone with h1 | h1 | h1
                  · exact Or.inr (Or.inl h1)
                  · exact Or.inr (Or.inr (Or.inl h1))
                  · exact Or.inr (Or.inr (Or.inr h1)))
              hR0
            have hex' : (X.tr h).countP (issuesTo (Loader.fullOf L h s)) + 3 =
                3 * okPolls (InputRing.emptyLoc L (h / L.block) s) (X.tr h) := hex
            rw [emptyLoc_eq_inputEmpty, hfo] at hex'
            have hM := htask
            omega
          · have hdf : l.site.done = false := by simpa using hdone
            refine ⟨.thread h, hpend, ?_⟩
            have hq8 := ht.loader_q8 hh hσh
            have hK := ht.loader_site_count hh hσh
            have hex := (ht.loader_exact hh hnoub hσh hdf).1 s
            have hRa := (ht.loader_rank hh hσh).1 s
            have hex' : (X.tr h).countP (issuesTo (Loader.fullOf L h s)) +
                Loader.remaining l s + 3 * Loader.drained l s =
                3 * okPolls (InputRing.emptyLoc L (h / L.block) s) (X.tr h) := hex
            rw [emptyLoc_eq_inputEmpty, hfo] at hex'
            have hv := vtime_of_issues (l := l) (K := loaderCount L h (X.tr h))
              (D := mmaCount L g (X.tr g)) (I := (X.tr h).countP
                (issuesTo (InputRing.fullLoc L (g / L.block / 2) s)))
              (u := u) (s := s) hD hdf hq8 hK (by rw [hex', hRa]) hI
            have h1 := rank_le_of_state (B := ringAt (mmaCount L g (X.tr g)) + 8)
              (Or.inr ⟨.inr (.loader l), hσh, exitOff_loader_none hdf, hv⟩)
            omega

/-- **An elected loader of the leader CTA, short of arrivals on the barrier.** Its exit stage is
excluded as in `elected_loader_iss`; otherwise its time is at most the MMA's block. -/
theorem elected_loader_arr {L : Launch} {X : Execution} (ht : ThreadFacts L X) (hub : ¬ HasUb X)
    (hce : ClusterExitAll L X) (hag : AllResponsesAgree L X) {g h : Nat} {mm : Mma.D} {s : Fin 4}
    {u : Nat} (hg : g < L.threads) (hh : h < L.threads)
    (hσg : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.mma mm))))
    (hclg : clArrives (X.tr g) = 1)
    (hcl : h / L.block / 2 = g / L.block / 2) (hlh : h / L.block % 2 = 0)
    (hcc : L.clusterOfCta (h / L.block) = L.clusterOfCta (g / L.block))
    (hw : h % L.block / 32 = 11)
    (hel : ∃ j pc mask inst, X.Elect (h, j) pc mask inst (laneOf L h))
    (hD : mmaCount L g (X.tr g) = 4 * u + s.val)
    (htask : okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) =
      mmaCount L g (X.tr g) / 128 + 1)
    (hA : arrivals (InputRing.fullLoc L (g / L.block / 2) s) (X.tr h) < u + 1) :
    ∃ o', Descent.Obl L X o' ∧ rank L X o' < ringAt (mmaCount L g (X.tr g)) + 10 := by
  have hs4 := s.isLt
  have hel' := hel
  obtain ⟨j, pc, mask, inst, hj⟩ := hel
  have hXh : X.tr h ≠ [] := by
    intro he
    have hj' : (X.tr h)[j]? = some ⟨pc, .elect mask inst (laneOf L h)⟩ := hj
    rw [he] at hj'
    simp at hj'
  have hpend := pending_of_cluster hce hg hh hcc hclg hXh
  have hnoub : ∀ k pc' f, X.get (h, k) ≠ some ⟨pc', .ub f⟩ :=
    fun k pc' f hk => hub ⟨(h, k), pc', f, hk⟩
  have hfo : Loader.fullOf L h s = InputRing.fullLoc L (g / L.block / 2) s := by
    simp only [Loader.fullOf, hcl]
  have hleader : Loader.leader L h = true := by simp [Loader.leader, hlh]
  rcases hσh : V5.Frame.stateAt (code L) X h (X.tr h).length with _ | o
  · refine ⟨.thread h, hpend, ?_⟩
    have h1 := rank_le_of_state (B := 0) (Or.inl hσh)
    have h2 := ringAt_pos_58 (mmaCount L g (X.tr g))
    omega
  · cases o with
    | none => exact absurd hσh (ht.tracked h _ hh)
    | some d =>
      cases d with
      | inl p =>
        refine ⟨.thread h, hpend, ?_⟩
        have h1 := rank_le_of_state (B := 56) (Or.inr ⟨.inl p, hσh, rfl, prologue_vtime_le p.site⟩)
        have h2 := ringAt_pos_58 (mmaCount L g (X.tr g))
        omega
      | inr r =>
        have hrw := ht.role_warp hh (le_refl _) hσh
        cases r with
        | mma m =>
          simp only [roleWarp] at hrw
          omega
        | sched sd =>
          simp only [roleWarp] at hrw
          omega
        | cons c =>
          simp only [roleWarp] at hrw
          omega
        | loader l =>
          by_cases hdone : l.site.done = true
          · exfalso
            obtain ⟨hK0, hR0⟩ := ht.loader_elected_exit hh hw hel' hσh hdone
            have hex := (ht.loader_exit_exact hh hnoub hσh hdone hK0).2 hleader s
            have hT := ht.loader_exit_tasks hh hσh hdone hK0
            have hRa := (ht.loader_rank hh hσh).1 s
            have hpoll := mma_polls_le_exit ht hag hg hh hcl hσg hσh
              (by rcases exit_site_of_done hdone with h1 | h1 | h1
                  · exact Or.inr (Or.inl h1)
                  · exact Or.inr (Or.inr (Or.inl h1))
                  · exact Or.inr (Or.inr (Or.inr h1)))
              hR0
            have hex' : arrivals (Loader.fullOf L h s) (X.tr h) + 1 =
                okPolls (InputRing.emptyLoc L (h / L.block) s) (X.tr h) := hex
            rw [emptyLoc_eq_inputEmpty, hfo] at hex'
            have hM := htask
            omega
          · have hdf : l.site.done = false := by simpa using hdone
            refine ⟨.thread h, hpend, ?_⟩
            have hq8 := ht.loader_q8 hh hσh
            have hK := ht.loader_site_count hh hσh
            have hex := (ht.loader_exact hh hnoub hσh hdf).2 hleader s
            have hRa := (ht.loader_rank hh hσh).1 s
            have hex' : arrivals (Loader.fullOf L h s) (X.tr h) +
                (if Loader.pending l s then 1 else 0) + Loader.drained l s =
                okPolls (InputRing.emptyLoc L (h / L.block) s) (X.tr h) := hex
            rw [emptyLoc_eq_inputEmpty, hfo] at hex'
            have hv := vtime_of_arrivals (l := l) (K := loaderCount L h (X.tr h))
              (D := mmaCount L g (X.tr g)) (A := arrivals (InputRing.fullLoc L (g / L.block / 2) s)
                (X.tr h))
              (u := u) (s := s) hD hdf hq8 hK (by rw [hex', hRa]) hA
            have h1 := rank_le_of_state (B := ringAt (mmaCount L g (X.tr g)) + 8)
              (Or.inr ⟨.inr (.loader l), hσh, exitOff_loader_none hdf, hv⟩)
            omega

/-- **The MMA full blocker, per execution.** An MMA thread of a leader CTA, stopped at a failed poll
of slot `s`'s full barrier whose phase has the poll's parity, has an open obligation of rank below
its block `ringAt D + 10`, `D` its commits. -/
theorem mma_full_blocked_of {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (ht : ThreadFacts L X) (hub : ¬ HasUb X) (hIF : InputFullBlocked L X)
    (hag : AllResponsesAgree L X) (hce : ClusterExitAll L X)
    {g : Nat} {mm : Mma.D} {s : Fin 4} {pc : Nat} {sc : MbarScope} {before : MBarrier.State}
    (hg : g < L.threads) (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length =
      some (some (.inr (.mma mm))))
    (hσp : V5.Frame.stateAt (code L) X g ((X.tr g).length - 1) = some (some (.inr (.mma mm))))
    (hs : mm.site = .full s)
    (hlast : (X.tr g).getLast? = some ⟨pc, .wait (mmaFullLoc L g s) (mm.fp % 2) false true sc⟩)
    (hstate : MBarrier.stateBefore (X.objects (mmaFullLoc L g s))
      (X.objects (mmaFullLoc L g s)).length = some before)
    (hpar : before.phase % 2 = mm.fp % 2) :
    ∃ o', Descent.Obl L X o' ∧ rank L X o' < ringAt (mmaCount L g (X.tr g)) + 10 := by
  have hub' : ∀ k pc' f, X.get (g, k) ≠ some ⟨pc', .ub f⟩ :=
    fun k pc' f hk => hub ⟨(g, k), pc', f, hk⟩
  have hlead : g / L.block % 2 = 0 := by
    have h0 := ht.mma_lead hg hσ
    unfold Mma.Lead at h0
    rcases h0 with h1 | h1 | h1 | h1
    · rw [hs] at h1
      cases h1
    · rw [hs] at h1
      cases h1
    · rw [hs] at h1
      cases h1
    · exact h1
  have hfl : InputRing.fullLoc L (g / L.block / 2) s = mmaFullLoc L g s := by
    have h2 : 2 * (g / L.block / 2) = g / L.block := by omega
    simp only [InputRing.fullLoc, mmaFullLoc, h2]
  have hlast' : (X.tr g).getLast? =
      some ⟨pc, .wait (InputRing.fullLoc L (g / L.block / 2) s) (mm.fp % 2) false true sc⟩ := by
    rw [hfl]
    exact hlast
  have hstate' : MBarrier.stateBefore (X.objects (InputRing.fullLoc L (g / L.block / 2) s))
      (X.objects (InputRing.fullLoc L (g / L.block / 2) s)).length = some before := by
    rw [hfl]
    exact hstate
  obtain ⟨hph, hcases⟩ := hIF g mm s pc sc before hg hlead hσ hs hlast' hstate' hpar
  have hfull := ht.mma_full_count hg hub' hσ hs
  have hrk := (ht.mma_rank hg hσ).2
  simp only [hs] at hrk
  have htask := ht.mma_task_count hg hσ
  simp only [hs] at htask
  have hclg : clArrives (X.tr g) = 1 := by
    have h1 := ht.cl_phase hg hσ
    simpa [ThreadD.clPhase, hs] using h1
  have hu : before.phase = (mmaCount L g (X.tr g) + 3 - s.val) / 4 := by
    rw [hph, hfl]
    exact hfull
  have hD : mmaCount L g (X.tr g) = 4 * before.phase + s.val := by
    have hs4 := s.isLt
    have h1 := hrk.1
    have h2 := hrk.2
    omega
  have hcc : ∀ h', h' / L.block / 2 = g / L.block / 2 →
      L.clusterOfCta (h' / L.block) = L.clusterOfCta (g / L.block) := by
    intro h' hh'
    simp only [clusterOfCta_eq hpre]
    exact hh'
  rcases hcases with ⟨i, mapAddress, s', hti, _, hnot⟩ |
      ⟨h, hh, hcl, hw, hel, hI⟩ | ⟨h, hh, hcl, hw, hel, hA⟩ | ⟨h, hh, hcl, hw, hnoel⟩
  · -- a tensor copy on the barrier is issued and not notified
    refine ⟨.tensor, ?_, ?_⟩
    · simp only [Descent.Obl]
      intro hall
      obtain ⟨obs, hobs, hn⟩ := hall i mapAddress s' hti
      exact hnot ⟨obs, hobs, hn⟩
    · have h1 := ringAt_pos_58 (mmaCount L g (X.tr g))
      simp only [rank]
      omega
  · -- an elected loader of the cluster has issued fewer copies than the phase
    exact elected_loader_iss ht hub hce hag hg hh hσ hclg hcl (hcc h hcl) hw hel hD htask
      hI
  · -- an elected loader of the leader CTA has arrived fewer times than the phase
    have hcl' : h / L.block / 2 = g / L.block / 2 := by rw [hcl]
    have hlh : h / L.block % 2 = 0 := by rw [hcl]; exact hlead
    exact elected_loader_arr ht hub hce hag hg hh hσ hclg hcl' hlh (hcc h hcl') hw hel hD htask
      hA
  · -- an unelected warp-11 lane of the cluster: its time is at most 56
    have hcl' : h / L.block / 2 = g / L.block / 2 := hcl
    obtain ⟨d, hσd, ⟨p, rfl⟩, hexo, hv⟩ := ht.loader_unelected hh hw hnoel
    have hev : X.get (g, (X.tr g).length - 1) = some
      ⟨pc, .wait (mmaFullLoc L g s) (mm.fp % 2) false true sc⟩ := by
      show (X.tr g)[(X.tr g).length - 1]? = _
      rw [← List.getLast?_eq_getElem?]
      exact hlast
    have hXh : X.tr h ≠ [] := ht.cluster_started hg hev hσp hh (hcc h hcl')
    have hpend := pending_of_cluster hce hg hh (hcc h hcl') hclg hXh
    refine ⟨.thread h, hpend, ?_⟩
    have h1 := rank_le_of_state (B := 56) (Or.inr ⟨.inl p, hσd, hexo, hv⟩)
    have h2 := ringAt_pos_58 (mmaCount L g (X.tr g))
    omega

end

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end

section
/-! # Progress at an MMA thread's full wait

A pending MMA thread at a slot's full wait, whose last event is released, extends a maximal
execution or passes to an obligation of smaller rank (`mma_full_steps`), by the mbarrier wait step
`Descent.mbar_wait_steps`: its successful poll is a counted extension, and a failed poll is blocked.
The blocked case is proved per execution (`mma_full_blocked_of`, `Progress/MmaFullBlocker`), from
the thread facts and the protocol exports of `MmaFullFacts`. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain MBarrier AsyncCopy

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

/-- The per-execution exports the MMA full blocker uses, for every consistent execution: the thread
facts, the input-full blocker, the agreement of the CLC readers, and the cluster's exit. -/
structure MmaFullFacts (L : Launch) (mem0 : Mem0) : Prop where
  ub : ∀ Y, Consistent L kernel Prod mem0 Y → ¬ HasUb Y
  thread : ∀ Y, Consistent L kernel Prod mem0 Y → ThreadFacts L Y
  inputFull : ∀ Y, Consistent L kernel Prod mem0 Y → InputFullBlocked L Y
  agree : ∀ Y, Consistent L kernel Prod mem0 Y → AllResponsesAgree L Y
  clusterAll : ∀ Y, Consistent L kernel Prod mem0 Y → ClusterExitAll L Y

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The thread's state after a trace that is not empty. -/
theorem trace_ne_nil_of_mma {g : Nat} {mm : Mma.D}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.mma mm)))) : X.tr g ≠
      [] := by
  intro h
  simp only [V5.Frame.stateAt, h, List.length_nil, List.take_zero] at hσ
  cases hσ

/-- **Progress at an MMA thread's full wait.** A pending MMA thread at a slot's full wait, whose
last event is released, extends a maximal execution or passes to an obligation of smaller rank. -/
theorem mma_full_steps (hpre : Pre P L mem0) (hM : MmaFullFacts L mem0)
    (hmax : Maximal L kernel Prod mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g)
    {mm : Mma.D} {s : Fin 4}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.mma mm))))
    (hs : mm.site = .full s) (hrel : Step.Released L X g) : V5.Descent.Steps L kernel Prod mem0
      (Descent.Obl L) (rank L) X (.thread g) := by
  have hX := hmax.1
  have hg := hp.1
  have ht := hM.thread X hX
  have hub := hM.ub X hX
  have hne := trace_ne_nil_of_mma hσ
  have hblock := hpre.block
  have hgrid : g / L.block < L.grid := by
    have : g < L.grid * L.block := hg
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    exact this
  have hw8 : 8 ≤ g % L.block / 32 := by
    have := ht.role_warp hg (le_refl _) hσ
    simp only [roleWarp] at this
    omega
  -- the barrier is initialized, so it has a state
  obtain ⟨ipc, hinit⟩ := ht.ring_init_exists (b := ⟨.input, s.val, true⟩) hg hw8 (le_refl _) hσ
    (by simp only [Bar.Valid, Ring.slots]; exact s.isLt) hgrid rfl
  have hloc : Bar.loc L (g / L.block) ⟨.input, s.val, true⟩ = mmaFullLoc L g s := by
    simp only [mmaFullLoc, Bar.loc, Bar.off, Nat.add_assoc]
  rw [hloc] at hinit
  obtain ⟨i0, r, hr, -, hra, -, -⟩ := init_record_of_actual_get hX hinit
  obtain ⟨before, hstate⟩ := stateBefore_length_some (hX.tma.2.2.1 (mmaFullLoc L g s)).1
      (objects_noInval hX ht (mmaFullLoc L g s))
    (List.mem_of_getElem? hr) hra (by simp only [Bar.count]; decide)
  -- the rank of the thread
  have hrank : rank L X (.thread g) = ringAt (mmaCount L g (X.tr g)) + 10 := by
    rw [rank_released hrel, threadTime_of hσ (by simp [ThreadD.exitOff, Mma.exitOff, hs])]
    simp [ThreadD.vtime, Mma.vtime, hs]
  refine Descent.mbar_wait_steps prod_wfFree hub hmax hp hrel hne
    (fun t hrun ok => ht.mma_poll hg hσ hs hrun ok) hstate fun sc hafter hready hYmax => ?_
  set Y := Step.failedPoll X g mm.site.pc (mm.fp % 2) (mmaFullLoc L g s) true sc before with hY
  have htrY : Y.tr g = X.tr g ++ [⟨mm.site.pc,
      .wait (mmaFullLoc L g s) (mm.fp % 2) false true sc⟩] := by
    rw [hY, Step.failedPoll_tr]; simp
  have hσY : V5.Frame.stateAt (code L) Y g (Y.tr g).length = some (some (.inr (.mma mm))) := by
    simp only [V5.Frame.stateAt, List.take_length]
    rw [htrY]
    exact hafter
  have hσpY : V5.Frame.stateAt (code L) Y g ((Y.tr g).length - 1) = some (some (.inr
    (.mma mm))) := by
    simp only [V5.Frame.stateAt]
    rw [htrY, List.length_append, List.length_singleton, Nat.add_sub_cancel,
      List.take_left' rfl]
    simpa [V5.Frame.stateAt] using hσ
  have hlastY : (Y.tr g).getLast? = some ⟨mm.site.pc,
      .wait (mmaFullLoc L g s) (mm.fp % 2) false true sc⟩ := by
    rw [htrY]; simp
  have hstateY : stateBefore (Y.objects (mmaFullLoc L g s))
      (Y.objects (mmaFullLoc L g s)).length = some before := by
    rw [hY, Step.failedPoll_objects]
    simp only [ite_true, List.length_append, List.length_singleton]
    simp [stateBefore, Step.failedRecord]
  have hready' : before.phase % 2 = mm.fp % 2 := by simpa [Nat.mod_mod] using hready
  have hYX : Consistent L kernel Prod mem0 Y := hYmax.1
  obtain ⟨o', hobl, hlt⟩ := mma_full_blocked_of hpre (hM.thread Y hYX) (hM.ub Y hYX)
    (hM.inputFull Y hYX) (hM.agree Y hYX) (hM.clusterAll Y hYX) hg hσY hσpY hs hlastY hstateY
    hready'
  have hK : mmaCount L g (Y.tr g) = mmaCount L g (X.tr g) := by
    rw [htrY]
    simp [mmaCount, List.countP_append, commitsTo]
  refine ⟨o', hobl, ?_⟩
  rw [hrank, ← hK]
  exact hlt

end

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end

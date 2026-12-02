-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Progress.Cluster
public import Lemmas.Hw.Step.Issue
public import Lemmas.Hw.Tmem.PairProtocol
public import Lemmas.Hw.Tmem.TmemResourceReady
import Kernels.Fp16Gemm8192.Proof.Progress.Input
import Kernels.Fp16Gemm8192.Proof.Support
import Kernels.Fp16Gemm8192.Proof.Progress.Bar

public section

section
/-! # Progress at the accumulator waits

The two accumulator wait classes, each stepped by the mbarrier wait step `Descent.mbar_wait_steps`:

* an MMA leader at its accumulator-empty wait (`Mma.Site.accWait`) polls its warp's buffer
  `w % 2` on the leader CTA's empty barrier with its parity `ap` (`mma_acc_poll`);
* a consumer at its accumulator-full wait (`Consumer.Site.accWait`) polls its CTA's full barrier
  of its accumulator with its phase `ap` (`cons_acc_poll`).

A successful poll is a counted extension. A failed poll is blocked. The MMA blocker is a consumer
of the cluster that the accumulator witness names (`AccEmptyWitness`, a per-execution fact of
`AccWaitFacts`), a thread outside its exit stage whose time is below the MMA thread's. The consumer
blocker is a premise of the class, `ConsAccBlocked`, stated as the obligation of smaller rank that
the protocol layer must give (an undelivered commit or an MMA leader that has not committed the
tile); it is not proven here. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain MBarrier AsyncCopy

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

/-- The accumulator-empty barrier of buffer `w % 2` in the leader CTA's warps: the one an MMA
thread of warp `w` polls, in thread `g`'s CTA. -/
abbrev mmaAccLoc (L : Launch) (g w : Nat) : Loc :=
  ⟨.shared, g / L.block, L.sharedBase + 8 * (w % 2) + 88⟩

/-- The accumulator-full barrier a consumer thread `g` polls: its CTA's, of its warp group. -/
abbrev consAccLoc (L : Launch) (g : Nat) : Loc :=
  Bar.loc L (g / L.block) ⟨.acc, g % L.block / 32 / 4, true⟩

/-- **The blocker of a consumer at its accumulator-full wait** (a premise, not proven here). In a
maximal execution where a consumer thread `g` stopped at a failed poll of its accumulator's full
barrier, whose phase has the poll's parity, some open obligation ranks below the thread's time,
`blockAt T + 4200` with `T` its successful accumulator polls. -/
@[expose] def ConsAccBlocked (L : Launch) (mem0 : Mem0) : Prop :=
  ∀ (Y : Execution) (g : Nat) (c : Consumer.D) (pc : Nat) (sc : MbarScope)
    (before : MBarrier.State),
    Maximal L kernel Prod mem0 Y → g < L.threads →
    V5.Frame.stateAt (code L) Y g (Y.tr g).length = some (some (.inr (.cons c))) → c.site
      = .accWait →
    (Y.tr g).getLast? = some ⟨pc, .wait (consAccLoc L g) c.ap false true sc⟩ →
    stateBefore (Y.objects (consAccLoc L g)) (Y.objects (consAccLoc L g)).length = some before →
    before.phase % 2 = c.ap % 2 →
    ∃ o', Descent.Obl L Y o' ∧ rank L Y o' < blockAt (consCount L g (Y.tr g)) + 4200

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The thread's state after a trace that is not empty, for a consumer. -/
theorem trace_ne_nil_of_cons {g : Nat} {c : Consumer.D}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.cons c)))) : X.tr g ≠
      [] := by
  intro h
  simp only [V5.Frame.stateAt, h, List.length_nil, List.take_zero] at hσ
  cases hσ

/-- The per-execution facts the accumulator classes use. The MMA leaders' accumulator witness
(`witness`, the statement `AccEmptyWitness`) is proven in the protocol layer (`accEmptyWitness`)
from the MMA leaders' working claims (`mma_working_claims`, a consequence of the thread facts). The
consumers' accumulator-full barrier initialization is the thread fact `ThreadFacts.cons_acc_init`.
-/
structure AccWaitFacts (L : Launch) (mem0 : Mem0) : Prop where
  ub : ∀ Y, Consistent L kernel Prod mem0 Y → ¬ HasUb Y
  thread : ∀ Y, Consistent L kernel Prod mem0 Y → ThreadFacts L Y
  witness : ∀ Y, Consistent L kernel Prod mem0 Y → AccEmptyWitness L Y

/-- **Progress at an MMA leader's accumulator-empty wait.** A pending MMA thread at its
accumulator-empty wait, whose last event is released, extends a maximal execution or passes to an
obligation of smaller rank: the consumer that the accumulator witness of its failed poll names,
whose time is below the thread's rank `blockAt (D / 128) + 32` with `D` its commits. -/
theorem mma_acc_steps (hpre : Pre P L mem0) (hub : ¬ HasUb X) (hmax : Maximal L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hF : AccWaitFacts L mem0) {g : Nat} (hp : V5.Frame.Pending L X g)
    {mm : Mma.D} (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.mma mm))))
    (hs : mm.site = .accWait) (hrel : Step.Released L X g) : V5.Descent.Steps L kernel Prod mem0
      (Descent.Obl L) (rank L) X (.thread g) := by
  have hX := hmax.1
  have hg := hp.1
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
  have hv : (⟨.acc, mm.w % 2, false⟩ : Bar).Valid := by
    simp only [Bar.Valid, Ring.slots]
    exact Nat.mod_lt _ (by decide)
  obtain ⟨ipc, hinit⟩ := ht.ring_init_exists (b := ⟨.acc, mm.w % 2, false⟩) hg hw8 (le_refl _) hσ
    hv hgrid rfl
  have hloc : Bar.loc L (g / L.block) ⟨.acc, mm.w % 2, false⟩ = mmaAccLoc L g mm.w := by
    simp only [Bar.loc, Bar.off, mmaAccLoc]
    congr 1
    omega
  rw [hloc] at hinit
  obtain ⟨i0, r, hr, -, hra, -, -⟩ := init_record_of_actual_get hX hinit
  obtain ⟨before, hstate⟩ := stateBefore_length_some (hX.tma.2.2.1 (mmaAccLoc L g mm.w)).1
      (objects_noInval hX ht (mmaAccLoc L g mm.w))
    (List.mem_of_getElem? hr) hra (by simp only [Bar.count]; decide)
  -- the rank of the thread
  have hrank : rank L X (.thread g) = blockAt (mmaCount L g (X.tr g) / 128) + 32 := by
    rw [rank_released hrel, threadTime_of hσ (by simp [ThreadD.exitOff, Mma.exitOff, hs])]
    simp [ThreadD.vtime, Mma.vtime, hs]
  refine Descent.mbar_wait_steps prod_wfFree hub hmax hp hrel hne
    (fun t hrun ok => ht.mma_acc_poll hg hσ hs hrun ok) hstate fun sc hafter hready hYmax => ?_
  set Y := Step.failedPoll X g mm.site.pc mm.ap (mmaAccLoc L g mm.w) true sc before with hY
  have htrY : Y.tr g = X.tr g ++ [⟨mm.site.pc, .wait (mmaAccLoc L g mm.w) mm.ap false true sc⟩] :=
    by
    rw [hY, Step.failedPoll_tr]; simp
  have hσY : V5.Frame.stateAt (code L) Y g (Y.tr g).length = some (some (.inr (.mma mm))) := by
    simp only [V5.Frame.stateAt, List.take_length]
    rw [htrY]
    exact hafter
  have hlastY : (Y.tr g).getLast? = some ⟨mm.site.pc,
      .wait (Bar.loc L (g / L.block) ⟨.acc, mm.w % 2, false⟩) mm.ap false true sc⟩ := by
    rw [htrY, hloc]; simp
  have hstateY : stateBefore (Y.objects (Bar.loc L (g / L.block) ⟨.acc, mm.w % 2, false⟩))
      (Y.objects (Bar.loc L (g / L.block) ⟨.acc, mm.w % 2, false⟩)).length = some before := by
    rw [hloc, hY, Step.failedPoll_objects]
    simp only [ite_true, List.length_append, List.length_singleton]
    simp [stateBefore, Step.failedRecord]
  have hYX : Consistent L kernel Prod mem0 Y := hYmax.1
  have hYt : ThreadFacts L Y := hF.thread Y hYX
  have hubY : ¬ HasUb Y := hF.ub Y hYX
  -- the MMA thread is on its cluster's leader CTA (it is not in the common exit)
  have hlead : g / L.block % 2 = 0 := by
    have hl : mm.site = .exitArrive ∨ mm.site = .exitWait ∨ mm.site = .exit ∨
        g / L.block % 2 = 0 := ht.mma_lead hg hσ
    rcases hl with h1 | h1 | h1 | h1
    · simp [hs] at h1
    · simp [hs] at h1
    · simp [hs] at h1
    · exact h1
  -- the accumulator witness of the failed poll: a consumer `kc` of the buffer in the cluster, in
  -- the buffer's warp group, which has arrived as many times as the phase, outside its exit stage
  obtain ⟨hTY, kc, hkc, hsame, hwg, harr, hnx, hexo⟩ :=
    hF.witness Y hYX g mm mm.site.pc sc before hg hlead hσY hs hlastY hstateY hready
  -- the MMA thread's accumulator polls at `Y`: its phase plus one is its task count
  have hKB : before.phase + 1 = mmaCount L g (Y.tr g) / 128 := by
    have hB := (hYt.mma_acc_count hg (fun k pc f hk => hubY ⟨(g, k), pc, f, hk⟩) hσY).2
    simp [hs] at hB
    omega
  have hK : mmaCount L g (Y.tr g) = mmaCount L g (X.tr g) := by
    rw [htrY]
    simp [mmaCount, List.countP_append, commitsTo]
  -- the consumer is not canceled: its cluster's MMA thread has a role state, so its trace is
  -- nonempty
  have hYget : Y.get (g, (X.tr g).length) =
      some ⟨mm.site.pc, .wait (mmaAccLoc L g mm.w) mm.ap false true sc⟩ := by
    change (Y.tr g)[(X.tr g).length]? = _
    rw [htrY]
    simp
  have hYσ : V5.Frame.stateAt (code L) Y g (X.tr g).length = some (some (.inr (.mma mm))) := by
    have htk : (Y.tr g).take (X.tr g).length = X.tr g := by
      rw [htrY]
      exact List.take_left' rfl
    unfold V5.Frame.stateAt
    rw [htk]
    simpa [V5.Frame.stateAt] using hσ
  have hclus : L.clusterOfCta (kc / L.block) = L.clusterOfCta (g / L.block) := by
    rw [clusterOfCta_eq hpre, clusterOfCta_eq hpre]
    omega
  have hkne : Y.tr kc ≠ [] := hYt.cluster_started hg hYget hYσ hkc hclus
  have hpend : V5.Frame.Pending L Y kc := ⟨hkc, fun hc => hkne hc.1, hnx⟩
  -- the consumer's time: a thread outside its exit stage ranks below `blockAt n + 32`, where `n`
  -- is the MMA leader's task count (`Consumer.vtime_lt_block`); prologue times are small
  have hv56 : ∀ s : Prologue.Site, Prologue.Site.vtime s ≤ 56 := by
    intro s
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
  have hblockpos : ∀ n, 64 ≤ blockAt n := fun n => by
    unfold blockAt
    exact Nat.le_add_right _ _
  have hloc2 : Bar.loc L (2 * (kc / L.block / 2)) ⟨.acc, Consumer.tidOf L kc / 32 / 4, false⟩ =
      Bar.loc L (g / L.block) ⟨.acc, mm.w % 2, false⟩ := by
    have h1 : 2 * (kc / L.block / 2) = g / L.block := by omega
    have h2 : Consumer.tidOf L kc / 32 / 4 = mm.w % 2 := hwg
    rw [h1, h2]
  have hTT : threadTime L Y kc + 1 < blockAt (mmaCount L g (Y.tr g) / 128) + 32 := by
    have hb := hblockpos (mmaCount L g (Y.tr g) / 128)
    obtain ⟨σ, hσk⟩ : ∃ σ, V5.Frame.stateAt (code L) Y kc (Y.tr kc).length = σ := ⟨_, rfl⟩
    cases σ with
    | none =>
      simp only [threadTime, hσk]
      omega
    | some σ' =>
      cases σ' with
      | none =>
        simp only [threadTime, hσk]
        omega
      | some d =>
        rw [threadTime_of hσk (hexo d hσk)]
        cases d with
        | inl p =>
          have hp56 := hv56 p.site
          simp only [ThreadD.vtime]
          omega
        | inr r =>
          have hrw := hYt.role_warp hkc (le_refl _) hσk
          cases r with
          | loader l =>
            simp only [roleWarp] at hrw
            exact absurd hrw (by omega)
          | mma m' =>
            simp only [roleWarp] at hrw
            exact absurd hrw.2 (by omega)
          | sched s =>
            simp only [roleWarp] at hrw
            exact absurd hrw (by omega)
          | cons c =>
            have hcc := hYt.cons_acc_count hkc hσk
            rw [hloc2, harr] at hcc
            have hv := Consumer.vtime_lt_block c before.phase (consCount L kc (Y.tr kc)) hcc
            rw [hKB] at hv
            simp only [ThreadD.vtime]
            exact hv
  refine ⟨.thread kc, hpend, ?_⟩
  have hr := rank_thread_le (L := L) (X := Y) (g := kc)
  rw [hrank, ← hK]
  omega

/-- **Progress at a consumer's accumulator-full wait.** A pending consumer thread at its
accumulator-full wait, whose last event is released, extends a maximal execution or passes to an
obligation of smaller rank (`ConsAccBlocked`). The barrier's initialization is the thread fact
`ThreadFacts.cons_acc_init`. -/
theorem cons_acc_steps (hub : ¬ HasUb X) (hmax : Maximal L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hblk : ConsAccBlocked L mem0)
    {g : Nat} (hp : V5.Frame.Pending L X g)
    {c : Consumer.D} (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length =
      some (some (.inr (.cons c))))
    (hs : c.site = .accWait) (hrel : Step.Released L X g) : V5.Descent.Steps L kernel Prod mem0
      (Descent.Obl L) (rank L) X (.thread g) := by
  have hX := hmax.1
  have hg := hp.1
  have hne := trace_ne_nil_of_cons hσ
  obtain ⟨ipc, hget⟩ := ht.cons_acc_init hg hσ hs
  obtain ⟨i0, r, hr, -, hra, -, -⟩ := init_record_of_actual_get hX hget
  obtain ⟨before, hstate⟩ := stateBefore_length_some (hX.tma.2.2.1 (consAccLoc L g)).1
      (objects_noInval hX ht (consAccLoc L g))
    (List.mem_of_getElem? hr) hra (by simp only [Bar.count]; decide)
  -- the rank of the thread
  have hrank : rank L X (.thread g) = blockAt (consCount L g (X.tr g)) + 4200 := by
    rw [rank_released hrel, threadTime_of hσ (by simp [ThreadD.exitOff, Consumer.exitOff, hs])]
    simp [ThreadD.vtime, Consumer.vtime, hs]
  refine Descent.mbar_wait_steps prod_wfFree hub hmax hp hrel hne
    (fun t hrun ok => ht.cons_acc_poll hg hσ hs hrun ok) hstate fun sc hafter hready hYmax => ?_
  set Y := Step.failedPoll X g Consumer.Site.accWait.pc c.ap (consAccLoc L g) true sc before with hY
  have htrY : Y.tr g = X.tr g ++ [⟨Consumer.Site.accWait.pc,
      .wait (consAccLoc L g) c.ap false true sc⟩] := by
    rw [hY, Step.failedPoll_tr]; simp
  have hσY : V5.Frame.stateAt (code L) Y g (Y.tr g).length = some (some (.inr (.cons c))) := by
    simp only [V5.Frame.stateAt, List.take_length]
    rw [htrY]
    exact hafter
  have hlastY : (Y.tr g).getLast? = some ⟨Consumer.Site.accWait.pc,
      .wait (consAccLoc L g) c.ap false true sc⟩ := by
    rw [htrY]; simp
  have hstateY : stateBefore (Y.objects (consAccLoc L g))
      (Y.objects (consAccLoc L g)).length = some before := by
    rw [hY, Step.failedPoll_objects]
    simp only [ite_true, List.length_append, List.length_singleton]
    simp [stateBefore, Step.failedRecord]
  obtain ⟨o', hobl, hlt⟩ := hblk Y g c Consumer.Site.accWait.pc sc before hYmax hg hσY hs hlastY
    hstateY hready
  have hK : consCount L g (Y.tr g) = consCount L g (X.tr g) := by
    rw [htrY]
    simp [consCount, V5.okPolls, List.countP_append, okPoll, sourceWaitSuccess]
  refine ⟨o', hobl, ?_⟩
  rw [hrank, ← hK]
  exact hlt

end

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end

section
/-! # The times of a consumer's data events in the rank table

A consumer outside its exit stage and past its start has its next event at an offset in the block
of one task (`vtime_decomp`), and has made, with the accumulator it holds, thirty-two data events
per accumulator released plus its position in the tile it is loading. Its data events made, less the
thirty-two of the accumulator it holds, are the block's thirty-two per task and the phase of its
offset (`tcPhase`): the data events a consumer has made grow with its time (`tc_vtime_lt`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX

noncomputable section

/-- The data events of a block's tile that have been made by an offset in the block: none before the
loads (at 4202), one per two, all thirty-two after the last wait. -/
@[expose] def tcPhase (o : Nat) : Nat := min 32 ((o - 4202) / 2)

theorem tcPhase_le (o : Nat) : tcPhase o ≤ 32 := by
  unfold tcPhase
  omega

theorem tcPhase_mono {o o' : Nat} (h : o ≤ o') : tcPhase o ≤ tcPhase o' := by
  unfold tcPhase
  omega

/-- A consumer in its task loop has its next event in a block, and has made the block's data events
and the phase of the offset. -/
theorem vtime_decomp {c : Consumer.D} {T : Nat} (hx : Consumer.exitOff c = none)
    (hs0 : c.site ≠ .setMaxReg) (hT : c.started + Consumer.holds c ≤ T) :
    ∃ n, blockAt n ≤ Consumer.vtime T c ∧ Consumer.vtime T c < blockAt n + blockSpan ∧
      32 * T + c.tcPos =
        32 * n + tcPhase (Consumer.vtime T c - blockAt n) + 32 * Consumer.holds c := by
  unfold Consumer.D.started at hT
  unfold Consumer.exitOff at hx
  unfold Consumer.vtime Consumer.D.tcPos tcPhase blockAt blockSpan Consumer.holds
  unfold Consumer.holds at hT
  cases hs : c.site <;> simp only [hs] at hT hx hs0 ⊢
  all_goals first
    | exact absurd rfl hs0
    | (exfalso; revert hx; simp; done)
    | (refine ⟨T, ?_, ?_, ?_⟩ <;> omega)
    | (refine ⟨T - 1, ?_, ?_, ?_⟩ <;> omega)

/-- A consumer's data events made, with the thirty-two of the accumulator it holds, are at most its
polls: the position in the tile is within the accumulator held. -/
theorem tcPos_le (c : Consumer.D) : c.tcPos ≤ 32 * Consumer.holds c := by
  unfold Consumer.D.tcPos Consumer.holds
  cases hs : c.site <;> simp
  · omega
  · omega

/-- **Fewer data events made, earlier in the rank table.** -/
theorem tc_vtime_lt {c c' : Consumer.D} {T T' : Nat} (hx : Consumer.exitOff c = none)
    (hs0 : c.site ≠ .setMaxReg) (hT : c.started + Consumer.holds c ≤ T)
    (hx' : Consumer.exitOff c' = none) (hs0' : c'.site ≠ .setMaxReg)
    (hT' : c'.started + Consumer.holds c' ≤ T') {a a' : Nat}
    (ha : a + 32 * Consumer.holds c = 32 * T + c.tcPos)
    (ha' : a' + 32 * Consumer.holds c' = 32 * T' + c'.tcPos) (hlt : a' < a) :
    Consumer.vtime T' c' < Consumer.vtime T c := by
  obtain ⟨n, hv1, hv2, hn⟩ := vtime_decomp hx hs0 hT
  obtain ⟨n', hv1', hv2', hn'⟩ := vtime_decomp hx' hs0' hT'
  by_contra hge
  push Not at hge
  have hmono : (n = n' ∧ tcPhase (Consumer.vtime T c - blockAt n) ≤
      tcPhase (Consumer.vtime T' c' - blockAt n')) ∨ n + 1 ≤ n' := by
    simp only [blockAt, blockSpan] at hv1 hv2 hv1' hv2'
    by_cases hnn : n = n'
    · subst hnn
      exact .inl ⟨rfl, tcPhase_mono (by omega)⟩
    · exact .inr (by omega)
  have h1 := tcPhase_le (Consumer.vtime T c - blockAt n)
  have h2 := tcPhase_le (Consumer.vtime T' c' - blockAt n')
  omega

/-- A consumer in its task loop is after the prologue and the register request in the rank table. -/
theorem tc_vtime_big {c : Consumer.D} {T : Nat} (hx : Consumer.exitOff c = none)
    (hs0 : c.site ≠ .setMaxReg) (hT : c.started + Consumer.holds c ≤ T) :
    58 < Consumer.vtime T c := by
  obtain ⟨n, hv1, -, -⟩ := vtime_decomp hx hs0 hT
  simp only [blockAt] at hv1
  omega

/-- A consumer in its exit stage is at no position of a tile. -/
theorem tcPos_exit {c : Consumer.D} (hx : Consumer.exitOff c ≠ none) : c.tcPos = 0 := by
  unfold Consumer.exitOff at hx
  unfold Consumer.D.tcPos
  cases hs : c.site <;> simp_all

/-- The paired Tensor Memory operations of a consumer state are at least its warp's one, and exactly
it in the task loop. -/
theorem tmemOps_cons_ge (w0 : Bool) (c : Consumer.D) :
    (if w0 then 1 else 0) ≤ ThreadD.tmemOps w0 (.inr (.cons c)) := by
  unfold ThreadD.tmemOps
  cases w0 <;> simp
  split <;> omega

theorem tmemOps_cons_loop (w0 : Bool) {c : Consumer.D} (hx : Consumer.exitOff c = none) :
    ThreadD.tmemOps w0 (.inr (.cons c)) = if w0 then 1 else 0 := by
  unfold Consumer.exitOff at hx
  unfold ThreadD.tmemOps
  cases w0 <;> simp
  cases hs : c.site <;> simp_all

end

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end

section
/-! # Progress at a blocked warp-collective `tcgen05` wait

A pending consumer whose last event is a Tensor Memory load or the wait for one (a data event) that
is not released. The event is its `k`-th warp-collective `tcgen05` event, so what it lacks to be
ready is that every lane of its warp has executed its `k`-th collective (`tcNeeds`, DEP-ORDER).
Some lane of the warp has made at most `k` collectives (`tc_lane`). The lane is a thread of the
cluster of the thread, which has not exited, so it is not canceled and pending. Its next event is
earlier in the rank table:

* in the prologue or at the register request it is before every task;
* in its task loop, its collectives made, less its paired Tensor Memory operations (the same for
  the warp), are fewer than the thread's, and a consumer's grow with its time (`tc_vtime_lt`);
* in its exit stage its accumulator polls are fewer than the thread's response polls, so it has
read,
  as its last response, a response claiming no CTA after a poll that the thread also made and read
  as claiming (`exit_excluded`): a contradiction. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A data event is a warp-collective one, and no event the last-event releases concern. -/
theorem isTcData_facts {e : Event} (h : isTcData e = true) :
    isTcColl e = true ∧ (∀ op, e.kind ≠ .cluster op) ∧
      (∀ inc n inst, e.kind ≠ .setMaxReg inc n inst) ∧
      (∀ grp dst act, e.kind ≠ .tc (.resource grp dst act)) ∧ (∀ id cnt, e.kind ≠ .bar id cnt) := by
  obtain ⟨pc, k⟩ := e
  cases k <;> try (simp [isTcData] at h; done)
  rename_i kk
  cases kk <;> simp [isTcData, isTcColl] at h ⊢

/-- A trace's collectives, with the last event one of them. -/
theorem countTc_last {es : List Event} {e : Event} (hl : es[es.length - 1]? = some e)
    (hb : isTcColl e = true) :
    es.countP isTcColl = (es.take (es.length - 1)).countP isTcColl + 1 := by
  have hlt : es.length - 1 < es.length := (List.getElem?_eq_some_iff.mp hl).1
  conv_lhs => rw [← List.take_append_drop (es.length - 1) es]
  rw [List.drop_eq_getElem_cons hlt, List.drop_eq_nil_of_le (by omega)]
  have he : es[es.length - 1] = e := (List.getElem?_eq_some_iff.mp hl).2
  rw [he]
  simp [List.countP_append, hb]

/-- A lane of the warp of a thread is a thread. -/
theorem lt_threads_of_mem_warpLanes {g h : Nat} (hg : g < L.threads) (hm : h ∈ warpLanes L g) :
    h < L.threads := by
  have hb : 0 < L.block := by
    rcases Nat.eq_zero_or_pos L.block with h0 | h0
    · simp [Launch.threads, h0] at hg
    · exact h0
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
  rw [List.mem_range] at hl
  unfold warpSize at hl
  rw [lt_min_iff] at hl
  have e1 : g / L.block * L.block + g % L.block = g := Nat.div_add_mod' g L.block
  have e2 := Nat.div_add_mod (g % L.block) 32
  have hr := Nat.mod_lt g hb
  have hc : g / L.block < L.grid := (Nat.div_lt_iff_lt_mul hb).mpr hg
  have hcb : (g / L.block + 1) * L.block ≤ L.grid * L.block := Nat.mul_le_mul_right _ hc
  rw [Nat.add_mul, Nat.one_mul] at hcb
  unfold warpLane laneOf
  show _ < L.grid * L.block
  generalize g / L.block * L.block = A at e1 hcb
  omega

/-- **A lane that has not reached the collective.** A thread whose last event is a data event and
that is not released has a lane in its warp with fewer collectives: otherwise each lane of the warp
has its collective of the same ordinal, which fills every need of the event (`tcNeeds`). -/
theorem tc_lane {g : Nat} (hg : g < L.threads) {e : Event}
    (hlast : X.get (g, (X.tr g).length - 1) = some e)
    (hd : isTcData e = true) (hnr : ¬ Step.Released L X g) :
    ∃ h, h < L.threads ∧ SameWarp L g h ∧
      (X.tr h).countP isTcColl < (X.tr g).countP isTcColl := by
  obtain ⟨hcoll, -, -, -, -⟩ := isTcData_facts hd
  have hl' : (X.tr g)[(X.tr g).length - 1]? = some e := hlast
  have hN := countTc_last hl' hcoll
  by_contra hcon
  push Not at hcon
  apply hnr
  refine ⟨fun pc k hq hk => ?_⟩
  clear hk
  rw [hlast] at hq
  obtain rfl := Option.some.inj hq
  have hneeds : Needs L X (g, (X.tr g).length - 1) = tcNeeds L X (g, (X.tr g).length - 1) := by
    simp only [Needs, hlast]
    cases k <;> simp [isTcData] at hd
    rename_i t
    cases t <;> first | rfl | simp at hd
  intro n hn
  rw [hneeds] at hn
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hn
  have hht := lt_threads_of_mem_warpLanes hg hh
  have hsw := sameWarp_of_mem_warpLanes hh hht hg
  have hle := hcon h hht (sameWarp_symm hsw)
  obtain ⟨j, e', hj, hq', hord⟩ := NamedBar.exists_ordinal isTcColl (X.tr h)
    (r := ((X.tr g).take ((X.tr g).length - 1)).countP isTcColl) (by omega)
  exact ⟨.thread (h, j), ⟨e', hj⟩, j, rfl, ⟨e', hj, hq'⟩, hord⟩

/-- **Progress at a blocked warp-collective `tcgen05` wait.** A pending consumer whose last event is
a Tensor Memory load or a wait, not released, passes to a lane of its warp that has made fewer
collectives: pending, and earlier in the rank table. -/
theorem tc_wait_steps (ht : ThreadFacts L X) (hub : ¬ HasUb X)
    (hmax : Maximal L kernel Prod mem0 X) (hagree : AllResponsesAgree L X)
    (hexit : ClusterExitAll L X) {g : Nat} (hp : V5.Frame.Pending L X g) {c : Consumer.D}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.cons c)))) {e : Event}
    (hlast : X.get (g, (X.tr g).length - 1) = some e) (hd : isTcData e = true)
    (hnr : ¬ Step.Released L X g) : V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L)
      (rank L) X (.thread g) := by
  have hX := hmax.1
  have hg := hp.1
  have hlen : 0 < (X.tr g).length := by
    have := len_of_get hlast
    simp only at this
    omega
  have hne : X.tr g ≠ [] := List.ne_nil_of_length_pos hlen
  obtain ⟨d0, hd0⟩ := V5.Frame.state_of_noUb ht.sound hX ht.tracked hub hlast
  have hσ1 : V5.Frame.stateAt (code L) X g ((X.tr g).length - 1 + 1) = some (some (.inr
    (.cons c))) :=
    by
    rw [show (X.tr g).length - 1 + 1 = (X.tr g).length by omega]
    exact hσ
  obtain ⟨hxg, hs0⟩ := ht.cons_after_tc hg hlast hd hd0 hσ1
  have hcl1 : clArrives (X.tr g) = 1 := by
    rw [ht.cl_phase hg hσ]
    exact clPhase_of_loop hxg
  obtain ⟨h, hh, hsw, hlt⟩ := tc_lane hg hlast hd hnr
  obtain ⟨⟨-, -, hcta⟩, hwarp⟩ := hsw
  have hclu : L.clusterOfCta (h / L.block) = L.clusterOfCta (g / L.block) := by rw [hcta]
  have hnoexit : ∀ pc, (X.tr h).getLast? ≠ some ⟨pc, .exit⟩ := by
    intro pc hl
    have := hexit h pc hh hl g hg hclu.symm
    omega
  refine .inr ⟨X, .thread h, hmax, ⟨hh, not_canceled_of_peer hX hg hne hclu, hnoexit⟩, ?_⟩
  have hub' : ∀ (y : Nat), ∀ k pc f, X.get (y, k) ≠ some ⟨pc, .ub f⟩ :=
    fun y k pc f hk => hub ⟨(y, k), pc, f, hk⟩
  have hrg : rank L X (.thread g) = threadTime L X g + 1 := by simp [rank, hnr]
  have hrh := rank_thread_le (L := L) (X := X) (g := h)
  suffices htt : threadTime L X h < threadTime L X g by omega
  -- the thread's time and counts
  have hgt : threadTime L X g = Consumer.vtime (consCount L g (X.tr g)) c := threadTime_of hσ hxg
  obtain ⟨-, -, hTg⟩ := ht.cons_bars hg hσ
  have hbig := tc_vtime_big hxg hs0 hTg
  have hcg := ht.cons_tc hg hσ
  have hmg : tmemOps (X.tr g) =
      if decide (g % L.block / 32 = 0) then 1 else 0 := by
    have := ht.tmem_ops hg (hub' g) hσ
    rw [List.take_length] at this
    rw [this]
    exact tmemOps_cons_loop _ hxg
  have hpos := tcPos_le c
  have hw0 : decide (h % L.block / 32 = 0) = decide (g % L.block / 32 = 0) := by rw [hwarp]
  have hwg := ht.role_warp hg (le_refl _) hσ
  simp only [roleWarp] at hwg
  cases hσh : V5.Frame.stateAt (code L) X h (X.tr h).length with
  | none =>
    have : threadTime L X h = 0 := by simp [threadTime, hσh]
    omega
  | some σ =>
    cases σ with
    | none => exact absurd hσh (ht.tracked h _ hh)
    | some dh =>
      cases dh with
      | inl p =>
        have := threadTime_of (L := L) (X := X) hσh (show ThreadD.exitOff (Sum.inl p) =
          none from rfl)
        have h56 := Prologue.site_vtime_le p.site
        simp only [ThreadD.vtime] at this
        omega
      | inr r =>
        have hrw := ht.role_warp hh (le_refl _) hσh
        cases r with
        | loader l => simp only [roleWarp] at hrw; omega
        | mma m => simp only [roleWarp] at hrw; omega
        | sched s => simp only [roleWarp] at hrw; omega
        | cons ch =>
          have hch := ht.cons_tc hh hσh
          have hmh := ht.tmem_ops hh (hub' h) hσh
          rw [List.take_length] at hmh
          rw [hw0] at hmh
          by_cases hxh : Consumer.exitOff ch = none
          · obtain ⟨-, -, hTh⟩ := ht.cons_bars hh hσh
            have hmh' : tmemOps (X.tr h) = tmemOps (X.tr g) := by
              rw [hmh, hmg]
              exact tmemOps_cons_loop _ hxh
            have hht : threadTime L X h = Consumer.vtime (consCount L h (X.tr h)) ch :=
              threadTime_of hσh hxh
            by_cases hsh : ch.site = .setMaxReg
            · rw [hht]
              simp only [Consumer.vtime, hsh]
              omega
            · rw [hht, hgt]
              refine tc_vtime_lt hxg hs0 hTg hxh hsh hTh (a := (X.tr g).countP isTcColl -
                tmemOps (X.tr g))
                (a' := (X.tr h).countP isTcColl - tmemOps (X.tr h)) ?_ ?_ ?_
              · have := Nat.mul_le_mul_left 32 (show Consumer.holds c ≤ consCount L g (X.tr g) by
                  unfold Consumer.D.started at hTg; omega)
                omega
              · have := Nat.mul_le_mul_left 32 (show Consumer.holds ch ≤ consCount L h (X.tr h) by
                omega)
                omega
              · omega
          · exfalso
            obtain ⟨hx1, hx2, -⟩ := exit_counts ch hxh
            have hp0 := tcPos_exit hxh
            have hge := tmemOps_cons_ge (decide (g % L.block / 32 = 0)) ch
            have hct := ht.cons_tiles hg (hub' g) hσ
            have hho := holds_le_tileOpen c
            refine exit_excluded ht hagree hg hh (by omega) hσ hσh hxh ?_ hub
            rw [hx2] at hch
            omega

end

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end

section
/-! # The lanes of a Tensor Memory pair

The paired Tensor Memory operations of the kernel are made by warp 0 of the two CTAs of a cluster
(`ThreadFacts.warpOps`): the library's lanes of a pair (`Tmem.Pair.pairLane L 0`), whose `n`-th
operations are covered together (`Tmem.Pair.covered_all`), made as one collective instance
(`Tmem.Pair.tcCount_eq`), and completed by a ready step (`Tmem.Pair.pair_ready`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX

set_option linter.unusedSectionVars false
variable [CodeParams]

/-- An execution without undefined behaviour has none in any thread. -/
theorem noUb_of {X : Execution} (hub : ¬ HasUb X) (h : Nat) :
    ∀ k pc f, X.get (h, k) ≠ some ⟨pc, .ub f⟩ :=
  fun _ _ _ he => hub ⟨_, _, _, he⟩

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end

section
/-! # Who an uncovered Tensor Memory operation waits for

An uncovered paired Tensor Memory operation of a lane of a pair, in a safe execution: take the
first `n` whose operations are not all made and covered by the pair (`PairDone`). If every lane
has made its `n`-th operation, a step completing the `n`-th operations is ready (`pair_ready`);
otherwise a lane that has made at most `n` operations, no more than the uncovered one's, is
pending (`pair_dichotomy`). Such a lane is earlier in the rank table than a thread that has just
made a later operation (`time_lt_of_tmem`): the rank table places the operations of warp 0 at
the allocation, in the prologue, and at the relinquishment and the deallocation, in the exit
stage. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX PTX.V5 PTX.Tmem.Pair Classical

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The `n`-th operations of the pair of `key` are made and covered. -/
@[expose] def PairDone (L : Launch) (X : Execution) (key n : Nat) : Prop :=
  ∀ s, s < 2 → ∀ ℓ : Fin 32, ∃ j, TmemOp X (pairLane L 0 key s ℓ) n j ∧
    Covered L X (pairLane L 0 key s ℓ, j)

/-- **The dichotomy at an uncovered operation**: a ready step of its pair, or a pending lane
of the pair that has made no more operations than the uncovered one's. -/
theorem pair_dichotomy (hpre : Pre P L mem0) (ht : ThreadFacts L X)
    (hX : Consistent L kernel Prod mem0 X) (hub : ¬ HasUb X) (htc : ¬ AlignedMismatch L kernel X)
    {g j pc : Nat} {grp : CtaGroup} {dst : Option Loc} {act : Tmem.Request} (hg : g < L.threads)
    (he : X.get (g, j) = some ⟨pc, .tc (.resource grp dst act)⟩) (hn : ¬ Covered L X (g, j)) :
    ((∃ c r, Step.EntryReady L X c r) ∨ ∃ q, Step.PairingReady L X q) ∨
      ∃ h, V5.Frame.Pending L X h ∧ h % L.block / 32 = 0 ∧
        tmemOps (X.tr h) ≤ tmemOps ((X.tr g).take j) := by
  have hb := hpre.block
  have hgr := hpre.grid
  have hcl := hpre.cluster
  obtain ⟨h0, -, -, hsh, -⟩ := ht.tmem_event hg (noUb_of hub g) he
  have hm3 := lt_of_tmemShape hsh
  have hgc : g / L.block < L.grid :=
    (Nat.div_lt_iff_lt_mul (by omega)).2 (by simpa [Launch.threads] using hg)
  generalize hq : g / L.block = q at hgc
  obtain ⟨key, hkd⟩ : ∃ key, key = q - q % 2 := ⟨_, rfl⟩
  have hkey : key % 2 = 0 := by omega
  have hk : key + 1 < L.grid := by omega
  obtain ⟨s0, ℓ0, hs0, hℓ0, hg0⟩ := pairLane_of hkey (by rw [hq]; omega) h0
  have hop0 : TmemOp X (pairLane L 0 key s0 ℓ0) (tmemOps ((X.tr g).take j)) j := by
    rw [← hg0]
    exact ⟨⟨_, _, _, _, he⟩, rfl⟩
  have hnd : ¬ PairDone L X key (tmemOps ((X.tr g).take j)) := by
    intro hd
    obtain ⟨j', hop', hc⟩ := hd s0 hs0 ⟨ℓ0, hℓ0⟩
    have hc' : Covered L X (pairLane L 0 key s0 ℓ0, j) := by
      rw [tmemOp_unique hop' hop0] at hc
      exact hc
    rw [← hg0] at hc'
    exact hn hc'
  have hex : ∃ n, ¬ PairDone L X (key) n := ⟨_, hnd⟩
  obtain ⟨n, hnd', hdone⟩ : ∃ n, ¬ PairDone L X key n ∧ ∀ m < n, PairDone L X key m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => not_not.mp (Nat.find_min hex hm)⟩
  have hnm : n ≤ tmemOps ((X.tr g).take j) := by
    by_contra hlt
    exact hnd (hdone _ (by omega))
  by_cases hiss : ∀ s, s < 2 → ∀ ℓ : Fin 32,
      n < tmemOps (X.tr (pairLane L 0 key s ℓ))
  · left
    simp only [PairDone, not_forall, not_exists, not_and] at hnd'
    obtain ⟨s1, hs1, ℓ1, hno⟩ := hnd'
    obtain ⟨j1, hop1⟩ := tmemOp_exists (hiss s1 hs1 ℓ1)
    refine pair_ready hX (ht.warpOps hpre) htc (n := n) hkey hk (fun s hs ℓ => ?_)
      (fun m hm s hs ℓ j hop => ?_)
    · obtain ⟨jj, hopj⟩ := tmemOp_exists (hiss s hs ℓ)
      exact ⟨jj, hopj, fun hc => hno j1 hop1
        (covered_all hX (ht.warpOps hpre) hkey hs ℓ.isLt hs1 ℓ1.isLt hopj hc hop1)⟩
    · obtain ⟨j', hop', hc⟩ := hdone m hm s hs ℓ
      rwa [tmemOp_unique hop hop']
  · right
    push Not at hiss
    obtain ⟨s, hs, ℓ, hle⟩ := hiss
    have hℓ := ℓ.isLt
    have hdm := pairLane_div_mod (ht.warpOps hpre) (key := key) (s := s) ℓ.isLt
    have hlt := pairLane_lt (ht.warpOps hpre) hk hs ℓ.isLt
    refine ⟨_, ⟨hlt, ?_, ?_⟩, by rw [hdm.2]; omega, by omega⟩
    · have hne : X.tr g ≠ [] := by
        intro h0'
        have := len_of_get he
        rw [h0'] at this
        simp at this
      apply not_canceled_of_peer hX hg hne
      rw [hdm.1]
      rw [clusterOfCta_eq hpre, clusterOfCta_eq hpre, hq]
      omega
    · intro pc' hl
      have hlen : 0 < (X.tr (pairLane L 0 key s ℓ)).length := by
        rcases h : X.tr (pairLane L 0 key s ℓ) with _ | ⟨x, xs⟩
        · rw [h] at hl; cases hl
        · simp
      have hget : X.get (pairLane L 0 key s ℓ,
          (X.tr (pairLane L 0 key s ℓ)).length - 1) = some ⟨pc', .exit⟩ := by
        change (X.tr _)[_]? = _
        rw [← List.getLast?_eq_getElem?]
        exact hl
      have h3 := ht.tmem_exit hlt (noUb_of hub _) (by rw [hdm.2]; omega) hget
      have h4 : tmemOps ((X.tr (pairLane L 0 key s ℓ)).take
          ((X.tr (pairLane L 0 key s ℓ)).length - 1)) ≤
          tmemOps (X.tr (pairLane L 0 key s ℓ)) :=
        (List.take_sublist _ _).countP_le
      omega

/-- The time of a thread at its trace's end, in the rank table, when it just made its `m`-th
operation. -/
theorem time_after {g : Nat} {d : ThreadD} (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length =
    some (some d)) {m : Nat}
    (ha : TmemAfter m d) (hm : m < 3) :
    (m = 0 → 42 ≤ threadTime L X g) ∧ (m = 1 → threadTime L X g = exitBase L X + 6) ∧
      (m = 2 → threadTime L X g = exitBase L X + 10) := by
  rcases m with _ | _ | _ | m
  · obtain ⟨p, rfl, hs⟩ := ha
    rw [threadTime_of hσ rfl]
    refine ⟨fun _ => ?_, by omega, by omega⟩
    rcases hs with hs | hs <;> simp [ThreadD.vtime, hs, Prologue.Site.vtime]
  · obtain ⟨c, rfl, hs⟩ := ha
    rw [threadTime_exit (o := 6) hσ (by simp [ThreadD.exitOff, Consumer.exitOff, hs])]
    exact ⟨by omega, fun _ => rfl, by omega⟩
  · obtain ⟨c, rfl, hs⟩ := ha
    rw [threadTime_exit (o := 10) hσ (by simp [ThreadD.exitOff, Consumer.exitOff, hs])]
    exact ⟨by omega, by omega, fun _ => rfl⟩
  · omega

/-- **A lane with no more operations than a thread's last is earlier than it.** -/
theorem time_lt_of_tmem (ht : ThreadFacts L X) (hub : ¬ HasUb X) {g h m : Nat} {d : ThreadD}
    (hh : h < L.threads) (hh0 : h % L.block / 32 = 0)
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d)) (ha : TmemAfter m d)
      (hm : m < 3)
    (hle : tmemOps (X.tr h) ≤ m) : threadTime L X h < threadTime L X g := by
  obtain ⟨t0, t1, t2⟩ := time_after hσ ha hm
  have hbase : 1 ≤ exitBase L X := by simp only [exitBase]; omega
  cases hσh : V5.Frame.stateAt (code L) X h (X.tr h).length with
  | none =>
    have : threadTime L X h = 0 := by simp [threadTime, hσh]
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
    · have := t0 rfl; omega
    · have := t1 rfl; omega
    · have := t2 rfl; omega
  | some σ =>
    cases σ with
    | none =>
      have : threadTime L X h = 0 := by simp [threadTime, hσh]
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
      · have := t0 rfl; omega
      · have := t1 rfl; omega
      · have := t2 rfl; omega
    | some dh =>
      have hst := ht.tmem_stage hh (noUb_of hub h) hh0 hσh
      generalize hn : tmemOps (X.tr h) = n at hst hle
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
      · obtain ⟨p, rfl, hv⟩ := hst
        have h1 : threadTime L X h = p.site.vtime := threadTime_of hσh rfl
        have h2 := threadTime_lt_exitBase (X := X) hh hσh rfl
        rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
        · have := t0 rfl; omega
        · have := t1 rfl; omega
        · have := t2 rfl; omega
      · have hm1 : m = 1 ∨ m = 2 := by omega
        have hg' : exitBase L X + 6 ≤ threadTime L X g := by
          rcases hm1 with rfl | rfl
          · have := t1 rfl; omega
          · have := t2 rfl; omega
        rcases hst with hx | ⟨o, hx, ho⟩
        · have := threadTime_lt_exitBase (X := X) hh hσh hx
          omega
        · rw [threadTime_exit hσh hx]
          omega
      · obtain ⟨o, hx, ho⟩ := hst
        have := t2 (by omega)
        rw [threadTime_exit hσh hx]
        omega

end

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end

section
/-! # Progress at the paired Tensor Memory operations

The class of the paired Tensor Memory operations (`tcgen05.alloc`, `relinquish_alloc_permit`,
`dealloc`, `cta_group::2`): an operation is covered when the two CTAs' allocators performed the
two requests of its pair and they are paired (`Tmem.Pair.Covered`). A thread returns from an
operation only once its CTA's allocator has performed its request, and, if its return waits for
the operation (`Tmem.Pair.MustWait`, always so for the allocation), once it is covered
(`Tmem.Pair.ReturnReady`). A thread whose last event is an operation that waits and is not
covered is pending (`pending_of_mustWait`): the return is the last event of its thread
(`Step.pending_is_last`).

A thread whose last event cannot return yet (`TmemWait`) is uncovered, since a covered event is
performed. In a safe maximal execution it steps (`tmem_wait_steps`): a ready step of its pair (a
CTA's allocator performing a request, or a pairing) is recorded by a counted extension
(`tmem_ready_steps`, from `Step.entry_counted` and `Step.pairing_counted`), and
otherwise a lane of the pair that has made no more operations is pending and earlier in the rank
table (`pair_dichotomy`, `time_lt_of_tmem`). The record of a performed operation holds the events
of all lanes of its warp, so an operation that is not ready cannot return yet
(`ReturnReady.ready`, `not_ready_tmem`). An open obligation of the pair (`.tmem`)
passes the same way to a pending lane, which ranks below a pending pair (`tmem_steps`). A released
pending thread at an operation's site issues it, or its undefined behaviour (`tmem_next_steps`, from
`Step.tccoll_counted_extension`); an allocation's result is column 0, since its CTA's history
is empty while its warp has not allocated. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX PTX.V5 PTX.Tmem.Pair Classical

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A thread whose last event is a paired Tensor Memory operation that cannot return yet: its
CTA's allocator has not performed it, or it waits for its operation and no completion covers it. -/
@[expose] def TmemWait (L : Launch) (X : Execution) (g : Nat) : Prop :=
  ∃ pc group dst action, X.get (g, (X.tr g).length - 1) =
      some ⟨pc, .tc (.resource group dst action)⟩ ∧ ¬ Ready L X (g, (X.tr g).length - 1)

/-- An allocation-management last event that is not ready cannot return yet. -/
theorem not_ready_tmem {g pc : Nat} {group : CtaGroup}
    {dst : Option Loc} {action : Tmem.Request}
    (hlast : X.get (g, (X.tr g).length - 1) = some ⟨pc, .tc (.resource group dst action)⟩)
    (hnr : ¬ Ready L X (g, (X.tr g).length - 1)) : TmemWait L X g :=
  ⟨pc, group, dst, action, hlast, hnr⟩

/-- **A ready step steps**: recording a ready request or pairing is a counted extension of the
execution. -/
theorem tmem_ready_steps (hmax : Maximal L kernel Prod mem0 X)
    (hR : (∃ c r, Step.EntryReady L X c r) ∨ ∃ q, Step.PairingReady L X q)
      {o : Descent.Obligation} :
    V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L) (rank L) X o := by
  rcases hR with ⟨c, r, hR⟩ | ⟨q, hR⟩
  · obtain ⟨Y, hY, hle, hsize, -⟩ := Step.entry_counted hmax.1 hR
      (fun a ha => prod_wfFree a ha _)
    exact .inl ⟨Y, hY, hle, hsize⟩
  · obtain ⟨Y, hY, hle, hsize, -⟩ := Step.pairing_counted hmax.1 hR
      (fun a ha => prod_wfFree a ha _)
    exact .inl ⟨Y, hY, hle, hsize⟩

/-- A safe execution has no undefined behaviour. -/
theorem noUb_of_safe (hsafe : ¬ Unsafe L kernel Prod mem0 X) : ¬ HasUb X :=
  fun h => hsafe (by unfold Unsafe; exact .inl h)

/-- A safe execution has no aligned-instruction mismatch. -/
theorem noAligned_of_safe (hsafe : ¬ Unsafe L kernel Prod mem0 X) :
    ¬ AlignedMismatch L kernel X :=
  fun h => hsafe (by simp [Unsafe, h])

/-- **Progress at a paired Tensor Memory operation.** A thread whose last event is an uncovered
operation that its return waits for steps: a ready step of its pair is recorded by a
counted extension; otherwise a lane of the pair that has made no more operations is pending and
earlier in the rank table. -/
theorem tmem_wait_steps (hpre : Pre P L mem0) (ht : ThreadFacts L X)
    (hsafe : ¬ Unsafe L kernel Prod mem0 X) (hmax : Maximal L kernel Prod mem0 X) {g : Nat}
    (hw : TmemWait L X g) (hnr : ¬ ReturnReady L X (g, (X.tr g).length - 1)) :
    V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L)
      (rank L) X (.thread g) := by
  have hX := hmax.1
  have hub := noUb_of_safe hsafe
  obtain ⟨pc, group, dst, action, hlast, _⟩ := hw
  have hnc : ¬ Covered L X (g, (X.tr g).length - 1) :=
    fun hc => hnr ⟨hc.performed hX.tmemPair, fun _ => hc⟩
  have hg : g < L.threads := V5.Frame.lt_of_get hX hlast
  rcases pair_dichotomy hpre ht hX hub (noAligned_of_safe hsafe) hg hlast hnc with
    hR | ⟨h, hp, hh0, hle⟩
  · exact tmem_ready_steps hmax hR
  · refine .inr ⟨X, .thread h, hmax, hp, ?_⟩
    have hlen : 0 < (X.tr g).length := by
      have : (X.tr g).length - 1 < (X.tr g).length := len_of_get hlast
      omega
    have hrel : ¬ Step.Released L X g :=
      fun hr => hnr (ReturnReady.of_ready hlast (hr.ready pc _ hlast rfl))
    obtain ⟨-, -, -, hsh, d, hσ, ha⟩ := ht.tmem_event hg (noUb_of hub g) hlast
    rw [Nat.sub_add_cancel hlen] at hσ
    have hlt := time_lt_of_tmem ht hub hp.1 hh0 hσ ha (lt_of_tmemShape hsh) hle
    have h1 := rank_thread_le (L := L) (X := X) (g := h)
    have h2 : rank L X (.thread g) = threadTime L X g + 1 := by simp [rank, hrel]
    omega

/-- **An open obligation of the pair passes to a pending thread**: an uncovered operation has a
ready step, or a pending lane of its pair, which ranks below a pending pair. -/
theorem tmem_steps (hpre : Pre P L mem0) (ht : ThreadFacts L X)
    (hsafe : ¬ Unsafe L kernel Prod mem0 X) (hmax : Maximal L kernel Prod mem0 X)
    (ho : Descent.Obl L X .tmem) : V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L)
      (rank L) X .tmem := by
  have hX := hmax.1
  simp only [Descent.Obl, Drained, not_forall] at ho
  obtain ⟨i, pc, group, dst, action, hget, hn⟩ := ho
  rcases pair_dichotomy hpre ht hX (noUb_of_safe hsafe) (noAligned_of_safe hsafe)
      (V5.Frame.lt_of_get hX hget) hget hn with hR | ⟨h, hp, -, -⟩
  · exact tmem_ready_steps hmax hR
  · exact .inr ⟨X, .thread h, hmax, hp, rank_thread_lt_tmem hp.1⟩

/-- **Progress at a paired Tensor Memory site.** A pending thread whose next event is a paired
Tensor Memory operation, and whose last event is released, issues it (an allocation names only
its column count) or its undefined behaviour: a counted extension. -/
theorem tmem_next_steps (ht : ThreadFacts L X)
    (hmax : Maximal L kernel Prod mem0 X) (hub : ¬ HasUb X) {g : Nat} (hp : V5.Frame.Pending L X g)
    {d : ThreadD} (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d))
      (hat : d.AtTmem)
    (hrel : Step.Released L X g) : V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L)
      (rank L) X (.thread g) := by
  have hX := hmax.1
  have hg := hp.1
  obtain ⟨t, hrun⟩ := V5.Frame.run_some hX hub hp
  have hne : X.tr g ≠ [] := by
    intro h0
    have h0' : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inl ⟨.shfl, 0⟩)) := by
      rw [h0]
      rfl
    rw [h0'] at hσ
    cases hσ
    simp [ThreadD.AtTmem] at hat
  obtain ⟨t1, m, hl, hout, htm⟩ := ht.tmem_fire hg hσ hat hrun
  have hasm : ∀ e : Event, ∀ a ∈ Prod, a.wf L mem0 (X.snoc g e (fun _ => none)) :=
    fun e a ha => prod_wfFree a ha _
  cases m
  case ub f =>
    exact .inl (Step.plain_counted_extension hX hg (.inl hne) hrel hrun hl
      (o := none) (e := ⟨t1.pc, .ub f⟩) ⟨_, hout, by simp [Fires]⟩ trivial rfl nofun nofun nofun rfl
      (hX.tmemPairResult.snoc_not_wr nofun) (hasm _))
  case tc k u =>
    cases k
    case resource grp dst act =>
      obtain rfl := htm
      exact .inl (Step.tccoll_counted_extension hX hg (.inl hne) hrel hrun hl
        (o := some u) (pc := t1.pc) (k := .resource .two dst act)
        ⟨_, hout, by simp [Fires]⟩ rfl (hX.tmemPairResult.snoc_not_wr nofun)
        (hX.tcRead_snoc_tc nofun) (hasm _))
    all_goals simp [V5.Domain.TmemTmpl] at htm
  all_goals simp [V5.Domain.TmemTmpl] at htm

end

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end

-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Interface.ProgressAsync
public import Kernels.FlashAttn4Fwd.Proof.Interface.ProgressPolls
import Kernels.FlashAttn4Fwd.Proof.Polls.Ring
public import Kernels.FlashAttn4Fwd.Proof.Progress.Collective
public import Kernels.FlashAttn4Fwd.Proof.Protocol.CreditBlocked
public import Kernels.FlashAttn4Fwd.Proof.Protocol.FreeBlocked
import Kernels.FlashAttn4Fwd.Proof.Protocol.InitFirst
import Kernels.FlashAttn4Fwd.Proof.Protocol.OFullBlocked
import Kernels.FlashAttn4Fwd.Proof.Protocol.PollState
public import Kernels.FlashAttn4Fwd.Proof.Protocol.SFullBlocked
public import Kernels.FlashAttn4Fwd.Proof.Protocol.StagedBlocked
public import Kernels.FlashAttn4Fwd.Proof.Protocol.TmemReachPath

public section

/-! # TMEM, statistics-credit, and output-staging poll blockers

Blocker theorems for the S-full, statistics credit, O-full, staging-free, and staged
mbarrier polls. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Progress

open PTX PTX.Flow

noncomputable section

/-- **A softmax thread at its S-full wait polls with a blocker when not ready.** -/
theorem sFull_pollBlocked {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hs : SafeGoal kernel asms L mem0)
    (hmax : Maximal L kernel asms mem0 X) (hI : AsyncInputs P L X) (hW : WaitInputs L X)
    (hF : SFullPollFacts L X) (hRC : Score.RouteCtx P L mem0 kernel asms X) {g : Nat}
    (hp : Frame.Pending L X g) (_hrel : Step.Released L X g)
    {d : Softmax.D} (hσ : St L X g (X.tr g).length = some (some (.inr (.softmax d))))
    (hsite : ∃ lp, d.site = .sW lp) : Sched.PollBlocked (timed L) X g := by
  have hX := hmax.1
  have hg : g < L.threads := hp.1
  have hw : warpOf L g < 8 := (prologueFacts hpre hX).role_warp hg hσ
  have hst : warpOf L g / 4 < 2 := by omega
  obtain ⟨lp, hl⟩ := hsite
  have ht : Time.regT < stateTime L g (.inr (.softmax d)) := by
    simp only [stateTime, Time.softmax, hl]
    exact Time.fixed_lt (by decide)
  obtain ⟨before, hstate⟩ := state_of_time hpre hX hI hW hg hσ ht (.sFull ⟨_, hst⟩)
  refine Sched.pollBlocked_of (hF.poll hg hσ hl) hstate (fun hpar => ?_)
  obtain ⟨hph, y, hy, hwy, hcy, hself, hb⟩ := Score.sFull_blocked hRC hI.tc hg hw
    (fun _ hr => InitFirst.fault_free (hs.2 X hX) hr) hstate (by simpa using hpar)
  rcases hb with hle | hobl
  · have hcl : leadCta (ctaOf L y) = leadCta (ctaOf L g) := by rw [hcy]; unfold leadCta; omega
    exact Sched.blk_of_lags hX (Sched.safe_noUb (hs.2 X hX)) hg (ne_nil_of_role hσ) hσ hy
      (Score.sameCluster_of_pair hpre hy hg hcl).2.2
      (hF.lag hg hσ hl hy hwy hcy hself (le_trans hle hph))
  · exact .inl ⟨.commit, .inl rfl, hobl⟩

/-- **A softmax thread at a credit poll polls with a blocker when not ready.** -/
theorem credit_pollBlocked {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hs : SafeGoal kernel asms L mem0)
    (hmax : Maximal L kernel asms mem0 X) (hI : AsyncInputs P L X) (hW : WaitInputs L X)
    (hF : CreditPollFacts L X) (hsoft : Stats.SoftArrives L X) {g : Nat}
    (hp : Frame.Pending L X g) (_hrel : Step.Released L X g)
    {d : Softmax.D} (hσ : St L X g (X.tr g).length = some (some (.inr (.softmax d))))
    (hsite : ∃ k, d.site = .statsW k) : Sched.PollBlocked (timed L) X g := by
  have hX := hmax.1
  have hg : g < L.threads := hp.1
  have hw : warpOf L g < 8 := (prologueFacts hpre hX).role_warp hg hσ
  have hst : warpOf L g / 4 < 2 := by omega
  have ht : Time.regT < stateTime L g (.inr (.softmax d)) := by
    obtain ⟨k, hk⟩ := hsite
    simp only [stateTime, Time.softmax, hk]
    fin_cases k <;> simp only [Time.tailTime] <;> exact Time.fixed_lt (by decide)
  obtain ⟨before, hstate⟩ := state_of_time hpre hX hI hW hg hσ ht (.stats ⟨_, hst⟩)
  refine Sched.pollBlocked_of (hF.poll hg hσ hsite) hstate (fun hpar => ?_)
  obtain ⟨a, ha⟩ := Stats.credit_short hpre hX hW.stats hW.tmem
    (InitFirst.statsInit hpre hX hI.cluster hW.tmem hI.init hW.stats) hsoft
    (fun w pc _ _ _ _ he => hI.rings.spins (Frame.lt_of_get hX he) he) hst ⟨hg, rfl, hw, rfl⟩
    (fun _ hr => InitFirst.fault_free (hs.2 X hX) hr) hstate hpar
  obtain ⟨hy, hcy, hwy⟩ := Stats.corrThread_facts hpre (cta_lt hg) a
  refine Sched.blk_of_lags hX (Sched.safe_noUb (hs.2 X hX)) hg (ne_nil_of_role hσ) hσ hy
    (congrArg L.clusterOfCta hcy)
    (hF.lag hg hy hcy (by omega) (by omega) hσ hsite (by omega))

/-- **A correction thread at its O-full wait polls with a blocker when not ready.** -/
theorem oFull_pollBlocked {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hs : SafeGoal kernel asms L mem0)
    (hmax : Maximal L kernel asms mem0 X) (hI : AsyncInputs P L X) (hW : WaitInputs L X)
    (hF : OFullPollFacts L X) (hRC : Score.RouteCtx P L mem0 kernel asms X) {g : Nat}
    (hp : Frame.Pending L X g) (_hrel : Step.Released L X g)
    {d : Correction.D} (hσ : St L X g (X.tr g).length = some (some (.inr (.corr d))))
    (hsite : ∃ st, d.site = .oWait st) : Sched.PollBlocked (timed L) X g := by
  have hX := hmax.1
  have hg : g < L.threads := hp.1
  obtain ⟨h8, h12⟩ : 8 ≤ warpOf L g ∧ warpOf L g < 12 :=
    (prologueFacts hpre hX).role_warp hg hσ
  obtain ⟨st, hl⟩ := hsite
  have ht : Time.regT < stateTime L g (.inr (.corr d)) := by
    simp only [stateTime, Time.correction, hl]
    exact Time.fixed_lt (by decide)
  obtain ⟨before, hstate⟩ := state_of_time hpre hX hI hW hg hσ ht (.oFull st)
  refine Sched.pollBlocked_of (hF.poll hg hσ hl) hstate (fun hpar => ?_)
  obtain ⟨hph, y, hy, hwy, hcy, hself, hb⟩ := OAcc.oFull_blocked hRC hI.tc hg h8 h12 st.isLt
    (fun _ hr => InitFirst.fault_free (hs.2 X hX) hr) hstate (by simpa using hpar)
  rcases hb with hle | hobl
  · have hcl : leadCta (ctaOf L y) = leadCta (ctaOf L g) := by rw [hcy]; unfold leadCta; omega
    exact Sched.blk_of_lags hX (Sched.safe_noUb (hs.2 X hX)) hg (ne_nil_of_role hσ) hσ hy
      (Score.sameCluster_of_pair hpre hy hg hcl).2.2
      (hF.lag hg hσ hl hy hwy hcy hself (le_trans hle hph))
  · exact .inl ⟨.commit, .inl rfl, hobl⟩

/-- **A correction thread at a staging-free poll polls with a blocker when not ready.** -/
theorem free_pollBlocked {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hs : SafeGoal kernel asms L mem0)
    (hmax : Maximal L kernel asms mem0 X) (hI : AsyncInputs P L X) (hW : WaitInputs L X)
    (hF : FreePollFacts L X) {g : Nat} (hp : Frame.Pending L X g)
    (_hrel : Step.Released L X g)
    {d : Correction.D} (hσ : St L X g (X.tr g).length = some (some (.inr (.corr d))))
    (hsite : (∃ st, d.site = .fWait st) ∨ d.site = .tailWait) :
    Sched.PollBlocked (timed L) X g := by
  have hX := hmax.1
  have hg : g < L.threads := hp.1
  have hw := (prologueFacts hpre hX).role_warp hg hσ
  obtain ⟨st, hfs⟩ : ∃ st, FreeSite d.site st := by
    rcases hsite with ⟨st, h⟩ | h
    · exact ⟨st, Or.inl h⟩
    · exact ⟨1, Or.inr ⟨h, rfl⟩⟩
  have ht : Time.regT < stateTime L g (.inr (.corr d)) := by
    rcases hfs with h | ⟨h, -⟩ <;> simp only [stateTime, Time.correction, h, Time.tailTime] <;>
      exact Time.fixed_lt (by decide)
  obtain ⟨before, hstate⟩ := state_of_time hpre hX hI hW hg hσ ht (.oFree st)
  refine Sched.pollBlocked_of (hF.poll hg hσ hfs) hstate (fun hpar => ?_)
  obtain ⟨b, hb⟩ := Output.free_short hpre hX hI.output hW.tmem
    (InitFirst.outputInit hpre hX hI.cluster hW.tmem hI.init hI.output)
    (fun w pc _ _ _ _ he => hI.rings.spins (Frame.lt_of_get hX he) he) st.isLt ⟨hg, rfl, hw.1, hw.2⟩
    (fun _ hr => InitFirst.fault_free (hs.2 X hX) hr) hstate hpar
  obtain ⟨hy, hcy⟩ := Output.storeThread_facts hpre (cta_lt hg) b
  have hwy : warpOf L (Output.storeThread L (ctaOf L g) b) = 13 := by
    have := b.isLt
    simp only [Output.storeThread, warpOf, hpre.block]
    omega
  refine Sched.blk_of_lags hX (Sched.safe_noUb (hs.2 X hX)) hg (ne_nil_of_role hσ) hσ hy
    (congrArg L.clusterOfCta hcy)
    (hF.lag hg hy hcy hwy hσ hfs (by omega))

/-- **A store lane at a staged poll polls with a blocker when not ready.** -/
theorem staged_pollBlocked {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hs : SafeGoal kernel asms L mem0)
    (hmax : Maximal L kernel asms mem0 X) (hI : AsyncInputs P L X) (hW : WaitInputs L X)
    (hF : StagedPollFacts L X) {g : Nat} (hp : Frame.Pending L X g)
    (_hrel : Step.Released L X g)
    {d : Store.D} (hσ : St L X g (X.tr g).length = some (some (.inr (.store d))))
    (hsite : ∃ st, d.site = .wait st) : Sched.PollBlocked (timed L) X g := by
  have hX := hmax.1
  have hg : g < L.threads := hp.1
  have hw : warpOf L g = 13 := (prologueFacts hpre hX).role_warp hg hσ
  obtain ⟨st, hst⟩ := hsite
  have ht : Time.regT < stateTime L g (.inr (.store d)) := by
    simp only [stateTime, Time.store, hst, Time.storeAt]
    exact Time.fixed_lt (by decide)
  obtain ⟨before, hstate⟩ := state_of_time hpre hX hI hW hg hσ ht (.oStaged st)
  refine Sched.pollBlocked_of (hF.poll hg hσ hst) hstate (fun hpar => ?_)
  obtain ⟨a, ha⟩ := Output.staged_short hpre hX hI.output hW.tmem
    (InitFirst.outputInit hpre hX hI.cluster hW.tmem hI.init hI.output)
    (fun w pc _ _ _ _ he => hI.rings.spins (Frame.lt_of_get hX he) he) st.isLt ⟨hg, rfl, hw⟩
    (fun _ hr => InitFirst.fault_free (hs.2 X hX) hr) hstate (by simpa using hpar)
  obtain ⟨hy, hcy, hwy⟩ := Stats.corrThread_facts hpre (cta_lt hg) a
  refine Sched.blk_of_lags hX (Sched.safe_noUb (hs.2 X hX)) hg (ne_nil_of_role hσ) hσ hy
    (congrArg L.clusterOfCta hcy)
    (hF.lag hg hy hcy (by omega) (by omega) hσ hst (by omega))

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Progress

-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Interface.StepsPolls
public import Kernels.FlashAttn4Fwd.Proof.Progress.Steps
public import Kernels.FlashAttn4Fwd.Proof.Protocol.Sources
public import Kernels.FlashAttn4Fwd.Proof.Protocol.Lifetime
public import Kernels.FlashAttn4Fwd.Proof.Protocol.Rings
public import Kernels.FlashAttn4Fwd.Proof.Protocol.Blocked
public import Kernels.FlashAttn4Fwd.Proof.Ref.Thread
public import Lemmas.Protocol.ElectCount
public import Kernels.FlashAttn4Fwd.Proof.Glue

public section

/-! # The prologue facts

`PrologueFacts` (stated in `Interface/Thread`) holds for every consistent execution, from the
thread machine's soundness and run invariants (`Ref/Thread`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.V5

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The prologue facts of every consistent execution of a launch satisfying the precondition. -/
theorem prologueFacts (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X) :
    PrologueFacts L X where
  sound _ hg := sound hpre hg
  role_warp {_ k r} hg h :=
    role_warp_run hpre hg (Frame.trace (C := code L) (fun _ hg => sound hpre hg) hX hg) k r h
  prologue_run {_ k p} hg h :=
    Prologue.run hpre hg (Frame.trace (C := code L) (fun _ hg => sound hpre hg) hX hg) k p h

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # Ring, loader, P-ready, P2, and handshake poll blockers

Shared role-state poll helpers and blocker theorems for the loader, MMA ring, P-ready, P2,
and deallocation-handshake mbarrier polls. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Progress

open PTX PTX.Flow MBarrier PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-- A thread in a role state has a nonempty trace. -/
theorem ne_nil_of_role {r : Role} (hσ : St L X g (X.tr g).length = some (some (.inr r))) :
    X.tr g ≠ [] := by
  intro h0
  have h0' : St L X g (X.tr g).length = some (some (.inl ⟨.shfl0⟩)) := by
    rw [h0]
    exact Frame.stateAt_zero
  rw [h0'] at hσ
  cases hσ

/-- A thread at a state later than the register requests' time has made its request. -/
theorem reg_of_time (hW : WaitInputs L X) (hg : g < L.threads) {d : ThreadD}
    (hσ : St L X g (X.tr g).length = some (some d)) (ht : Time.regT < stateTime L g d) :
    ∃ j pc inc n inst, X.get (g, j) = some ⟨pc, .setMaxReg inc n inst⟩ := by
  by_contra hn
  push Not at hn
  have := hW.waits.reg.before hg (fun j pc inc n inst => hn j pc inc n inst)
  rw [endTime_of hσ] at this
  omega

/-- **A table barrier of the CTA of a thread later than the register requests has a final
state.** -/
theorem state_of_time (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hI : AsyncInputs P L X) (hW : WaitInputs L X) (hg : g < L.threads) {d : ThreadD}
    (hσ : St L X g (X.tr g).length = some (some d)) (ht : Time.regT < stateTime L g d)
    (b : FBar) :
    ∃ s, stateBefore (X.objects (b.loc L (ctaOf L g))) (X.objects (b.loc L (ctaOf L g))).length =
      some s := by
  obtain ⟨j, pc, inc, n, inst, he⟩ := reg_of_time hW hg hσ ht
  exact InitFirst.state_of_reg hpre hX hI.cluster hW.tmem hI.init b he rfl

end

/-- The full barrier of a loader poll site is a ring full barrier. -/
theorem loaderPollBar_isFull {d : Loader.D} (h : loaderKind d.site = .wait) :
    (loaderPollBar d).isFull := by
  rcases d with ⟨site, i, t, s, ph, qp⟩
  cases site <;> simp [loaderKind] at h <;>
    first
    | (rename_i u; cases u <;> rfl)
    | rfl

/-- **The loader's empty waits and drain have a blocker.** -/
theorem loader_pollBlocked {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hs : SafeGoal kernel asms L mem0)
    (hmax : Maximal L kernel asms mem0 X) (hI : AsyncInputs P L X) (_hW : WaitInputs L X)
    (hF : LoaderPollFacts L X) {g : Nat} (hp : Frame.Pending L X g)
    (_hrel : Step.Released L X g) {d : Loader.D}
    (hσ : St L X g (X.tr g).length = some (some (.inr (.loader d))))
    (hsite : loaderKind d.site = .wait) : V5.Progress.PollBlocked (timed L) X g := by
  have hX := hmax.1
  have hg : g < L.threads := hp.1
  obtain ⟨hw, hpoll⟩ := hF.poll hg hσ hsite
  have hb := loaderPollBar_isFull hsite
  set b := loaderPollBar d with hbdef
  have hinit := InitFirst.ringInit hpre hX hI.cluster hI.tmem hI.init hI.rings
  have H := Rings.hyp hpre hX hI.rings hI.tmem hinit hb (ctaOf L g / 2)
  obtain ⟨hprod, hempty⟩ := Rings.slot_rank (X := X) (b := b) g
  have hni : MBarrier.NoInval (X.objects (b.partner.loc L (ctaOf L g))) := by
    rw [← hempty]; exact H.empty_noInval _
  obtain ⟨j, ev, he, hk, hub⟩ := hF.started hg hσ hsite
  obtain ⟨before, hstate⟩ := Rings.ring_state hpre hX hI.cluster hI.init hni he hk hub rfl
  refine V5.Progress.pollBlocked_of hpoll hstate fun hpar => ?_
  have hgrid := cta_lt hg
  have hpb : pairBase L g < L.grid := by unfold pairBase; omega
  rcases Rings.loaderBlocked hpre hX hI.rings hI.tmem hinit hI.tc hb hg hstate hpar with
    h | h | h
  · -- the MMA lane lags the lane
    have hy := Rings.leadOf_lt (X := X) hpre (w := 12) (by decide) hpb
    obtain ⟨hcy, hwy⟩ := Rings.leadOf_place (X := X) hpre (cta := pairBase L g) (w := 12)
      (by decide)
    have hne : X.tr g ≠ [] := ne_nil_of_kind hσ (by
      change loaderKind d.site ≠ .warp
      rw [hsite]; decide)
    have ht := wait_base_le L g (d := .inr (.loader d)) hsite
    refine V5.Progress.blk_of_lags hX (V5.Progress.safe_noUb (hs.2 X hX)) hg hne hσ hy ?_
      (hF.lag hg hy hσ hsite hwy hcy
        (Rings.leadOf_selfElected hpre hX (fun he => elect_full hX he) (by decide))
        (by rw [hcy]; exact h))
    change L.clusterOfCta (ctaOf L _) = L.clusterOfCta (ctaOf L g)
    rw [hcy]
    simp only [Launch.oneDim_clusterOfCta hpre.oneDimLaunch.1, hpre.cluster, pairBase]
    omega
  · exact .inl ⟨.commit, .inl rfl, h⟩
  · -- the lead loader lane would have made more elections than the lane
    exfalso
    have hy := Rings.leadOf_lt (X := X) hpre (w := 14) (by decide) hgrid
    obtain ⟨hcy, hwy⟩ := Rings.leadOf_place (X := X) hpre (cta := ctaOf L g) (w := 14)
      (by decide)
    have hsw : SameWarp L g (Rings.leadOf L X (ctaOf L g) 14) :=
      ⟨⟨hg, hy, hcy.symm⟩, by
        change warpOf L g = warpOf L _
        rw [hwy, hw]⟩
    have hlt := hF.lane hg hy hsw hσ hsite h
    have hle := electCount_le hX (fun he => elect_full hX he) (sameWarp_symm hsw)
    omega

section
open Rings

/-- An MMA state at a Q-full or KV-full poll site has a positive time. -/
theorem one_le_mmaWait {L : Launch} {g : Nat} {d : Mma.D}
    (hsite : (∃ k, d.site = .qWait k) ∨ ∃ k, d.site = .kvWait k) :
    1 ≤ stateTime L g (.inr (.mma d)) := by
  obtain ⟨site, i, t, base⟩ := d
  rcases hsite with ⟨k, hk⟩ | ⟨k, hk⟩ <;> simp only at hk <;> subst hk <;>
    simp only [stateTime, Time.mma, Time.mmaAt, Time.slotTime, Time.base] <;> split_ifs <;> omega

/-- **The MMA warp's Q-full and KV-full polls have a blocker.** -/
theorem mmaRing_pollBlocked {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hs : SafeGoal kernel asms L mem0)
    (hmax : Maximal L kernel asms mem0 X) (hI : AsyncInputs P L X) (_hW : WaitInputs L X)
    (hF : MmaRingPollFacts L X) {g : Nat} (hp : Frame.Pending L X g)
    (_hrel : Step.Released L X g) {d : Mma.D}
    (hσ : St L X g (X.tr g).length = some (some (.inr (.mma d))))
    (hsite : (∃ k, d.site = .qWait k) ∨ ∃ k, d.site = .kvWait k) :
    V5.Progress.PollBlocked (timed L) X g := by
  have hX := hmax.1
  have hg := hp.1
  obtain ⟨hev, hw12, ⟨j, pc, hbar⟩, hpoll⟩ := hF.poll hg hσ hsite
  obtain ⟨b, hbq, hfull⟩ : ∃ b, Mma.pollBar L d = some b ∧ b.isFull := by
    rcases hsite with ⟨k, hk⟩ | ⟨k, hk⟩ <;> simp [Mma.pollBar, hk, FBar.isFull]
  have hne : X.tr g ≠ [] := by
    intro h
    have h' : (X.tr g)[j]? = some _ := hbar
    simp [h] at h'
  set c := ctaOf L g / 2 with hc
  have hcg : ctaOf L g = 2 * c := by omega
  have hP := hpoll b hbq
  rw [hcg] at hP
  obtain ⟨before, hst⟩ := MmaRing.full_state hpre hX hI.cluster hI.init hI.tmem hI.rings hfull
    hbar (by simp [PreKind]) (by simp) hc.symm
  refine V5.Progress.pollBlocked_of hP hst (fun hpar => ?_)
  have h2c : 2 * c < L.grid := hcg ▸ cta_lt hg
  have h2c1 : 2 * c + 1 < L.grid := by
    have := hpre.grid
    omega
  have h1 := one_le_mmaWait (L := L) (g := g) hsite
  have hcl : ∀ y, ctaOf L y / 2 = c →
      L.clusterOfCta (y / L.block) = L.clusterOfCta (g / L.block) := by
    intro y hy
    change clusterOf L y = clusterOf L g
    rw [clusterOf_eq hpre, clusterOf_eq hpre]
    omega
  -- The elected MMA lane's commits are at most `n`.
  have hy := MmaRing.leadOf_lt (X := X) hpre h2c (by decide : 12 < 16)
  obtain ⟨hyc, hyw⟩ := leadOf_place (X := X) (cta := 2 * c) (w := 12) hpre (by decide)
  have hsw : SameWarp L g (leadOf L X (2 * c) 12) := by
    refine ⟨⟨hg, hy, ?_⟩, ?_⟩
    · change ctaOf L g = ctaOf L _
      rw [hyc, hcg]
    · change warpOf L g = warpOf L _
      rw [hyw, hw12]
  have hE := electCount_le hX (fun he => elect_full hX he) (sameWarp_symm hsw)
  have hC := hF.commits hg hsw hσ hsite hbq
    (MmaRing.leadOf_selfElected hpre hX (by decide)) hE
  rw [hcg] at hC
  have hinit : RingInit L X := InitFirst.ringInit hpre hX hI.cluster hI.tmem hI.init hI.rings
  rcases MmaRing.mmaRingBlocked hpre hX hI.rings hI.tmem hinit c b hfull hst hC
      (by simpa using hpar) with harr | ⟨a, hcp⟩ | hobl
  · -- The leader CTA's loader lane has made at most `n` arrivals.
    have hy0 := MmaRing.leadOf_lt (X := X) hpre h2c (by decide : 14 < 16)
    obtain ⟨hy0c, hy0w⟩ := leadOf_place (X := X) (cta := 2 * c) (w := 14) hpre (by decide)
    refine V5.Progress.blk_of_lags hX (V5.Progress.safe_noUb (hs.2 X hX))
        hg hne hσ hy0 (hcl _ (by omega))
      (hF.arrive hg hy0 hσ hsite hbq (by rw [hy0c, hcg]) hy0w
        (MmaRing.leadOf_selfElected hpre hX (by decide)) ?_)
    rw [hcg]
    exact harr
  · -- A loader lane of the pair has issued fewer than `n + 1` uses' copies.
    have hca : 2 * c + a.val < L.grid := by
      rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with ha | ha <;> subst ha
      · exact h2c
      · exact h2c1
    have hya := MmaRing.leadOf_lt (X := X) hpre hca (by decide : 14 < 16)
    obtain ⟨hyac, hyaw⟩ := leadOf_place (X := X) (cta := 2 * c + a.val) (w := 14) hpre
      (by decide)
    have ha2 := a.isLt
    refine V5.Progress.blk_of_lags hX (V5.Progress.safe_noUb (hs.2 X hX))
        hg hne hσ hya (hcl _ (by omega))
      (hF.copies hg hya hσ hsite hbq (by omega) hyaw
        (MmaRing.leadOf_selfElected hpre hX (by decide)) ?_)
    rw [hcg]
    exact hcp
  · exact .inl ⟨.tensor, by simp [V5.Progress.AsyncObl], hobl⟩

end

/-- An MMA thread's state at a (second) P-ready poll is after the register requests. -/
theorem regT_lt_mmaTime {L : Launch} {g : Nat} {d : Mma.D} {k : Fin 4}
    (hk : d.site = .pWait k ∨ ∃ lead, d.site = .p2Wait k lead) :
    Time.regT < stateTime L g (.inr (.mma d)) := by
  rcases hk with hk | ⟨lead, hk⟩ <;>
  · simp only [stateTime, Time.mma, hk]
    split_ifs <;> simp only [Time.mmaAt, Time.slotTime, Time.base, Time.regT] <;> omega

/-- A thread's CTA is one of the grid's. -/
theorem cta_lt_grid {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0) {g : Nat}
    (hg : g < L.threads) : ctaOf L g < L.grid := by
  have hb := hpre.block
  simp only [ctaOf, Launch.threads] at hg ⊢
  rw [hb] at hg ⊢
  omega

/-- **A released MMA thread at a P-ready poll polls with a blocker when not ready.** -/
theorem pReady_pollBlocked {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hs : SafeGoal kernel asms L mem0)
    (hmax : Maximal L kernel asms mem0 X) (hI : AsyncInputs P L X) (hW : WaitInputs L X)
    (hF : PReadyPollFacts L X) (hRC : Score.RouteCtx P L mem0 kernel asms X) {g : Nat}
    (hp : Frame.Pending L X g) (_hrel : Step.Released L X g)
    {d : Mma.D} (hσ : St L X g (X.tr g).length = some (some (.inr (.mma d))))
    (hsite : ∃ k, d.site = .pWait k) : V5.Progress.PollBlocked (timed L) X g := by
  obtain ⟨k, hk⟩ := hsite
  have hX := hmax.1
  have hg := hp.1
  obtain ⟨hw12, hlead, hpoll⟩ := hF.poll hg hσ hk
  have hst : k.val % 2 < 2 := Nat.mod_lt _ (by decide)
  have ht := regT_lt_mmaTime (L := L) (g := g) (.inl hk)
  obtain ⟨before, hb⟩ := state_of_time hpre hX hI hW hg hσ ht (.pReady ⟨k.val % 2, hst⟩)
  refine V5.Progress.pollBlocked_of hpoll hb fun hpar => ?_
  obtain ⟨hph, a, ha⟩ := Score.pReady_blocked hRC hlead hst ⟨hg, rfl, hw12⟩
    (fun _ hr => InitFirst.fault_free (hs.2 X hX) hr) hb (by simpa using hpar)
  obtain ⟨hy, hly, hwy⟩ := Score.pThread_spec hpre hlead (cta_lt_grid hpre hg) hst a
  rw [hph] at ha
  have hl : Lags L X (Score.pThread L (ctaOf L g) (k.val % 2) a) g (.inr (.mma d)) := by
    rcases hwy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hF.lag_soft hg hy hσ hk hly h1 h2 ha
    · exact hF.lag_corr hg hy hσ hk hly h1 h2 ha
  exact V5.Progress.blk_of_lags hX (V5.Progress.safe_noUb (hs.2 X hX)) hg (ne_nil_of_role hσ) hσ hy
    (Score.sameCluster_of_pair hpre hy hg (hly.trans hlead.symm)).2.2 hl

/-- **A released MMA thread at a second P-ready poll polls with a blocker when not ready.** -/
theorem p2_pollBlocked {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hs : SafeGoal kernel asms L mem0)
    (hmax : Maximal L kernel asms mem0 X) (hI : AsyncInputs P L X) (hW : WaitInputs L X)
    (hF : P2PollFacts L X) (hRC : Score.RouteCtx P L mem0 kernel asms X) {g : Nat}
    (hp : Frame.Pending L X g) (_hrel : Step.Released L X g)
    {d : Mma.D} (hσ : St L X g (X.tr g).length = some (some (.inr (.mma d))))
    (hsite : ∃ k lead, d.site = .p2Wait k lead) : V5.Progress.PollBlocked (timed L) X g := by
  obtain ⟨k, lead, hk⟩ := hsite
  have hX := hmax.1
  have hg := hp.1
  obtain ⟨hw12, hlead, hpoll⟩ := hF.poll hg hσ hk
  have hst : k.val % 2 < 2 := Nat.mod_lt _ (by decide)
  have ht := regT_lt_mmaTime (L := L) (g := g) (.inr ⟨lead, hk⟩)
  obtain ⟨before, hb⟩ := state_of_time hpre hX hI hW hg hσ ht (.pReady2 ⟨k.val % 2, hst⟩)
  refine V5.Progress.pollBlocked_of hpoll hb fun hpar => ?_
  obtain ⟨hph, y, hy, hly, hw8, hws, hsel, ha⟩ := Score.p2_blocked hRC hlead
    (cta_lt_grid hpre hg) hst ⟨hg, rfl, hw12⟩ (fun _ hr => InitFirst.fault_free (hs.2 X hX) hr)
    hb (by simpa using hpar)
  rw [hph] at ha
  exact V5.Progress.blk_of_lags hX (V5.Progress.safe_noUb (hs.2 X hX)) hg (ne_nil_of_role hσ) hσ hy
    (Score.sameCluster_of_pair hpre hy hg (hly.trans hlead.symm)).2.2
    (hF.lag_soft hg hy hσ hk hly hw8 hws hsel ha)

/-- **An MMA lane at the handshake poll polls with a blocker when not ready.** -/
theorem handshake_pollBlocked {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hs : SafeGoal kernel asms L mem0)
    (hmax : Maximal L kernel asms mem0 X) (hI : AsyncInputs P L X) (hW : WaitInputs L X)
    (hF : HandshakePollFacts L X) {g : Nat} (hp : Frame.Pending L X g)
    (_hrel : Step.Released L X g)
    {d : Mma.D} (hσ : St L X g (X.tr g).length = some (some (.inr (.mma d))))
    (hsite : d.site = .waitDealloc) : V5.Progress.PollBlocked (timed L) X g := by
  have hX := hmax.1
  have hg : g < L.threads := hp.1
  have ht : Time.regT < stateTime L g (.inr (.mma d)) := by
    simp only [stateTime, Time.mma, hsite, Time.mmaTail, Time.tailTime]
    exact Time.fixed_lt (by decide)
  obtain ⟨before, hstate⟩ := state_of_time hpre hX hI hW hg hσ ht .dealloc
  obtain ⟨hpoll, h0⟩ := hF.poll hg hσ hsite
  refine V5.Progress.pollBlocked_of hpoll hstate (fun hpar => ?_)
  rw [h0] at hpar
  obtain ⟨l, hl, hz⟩ := TmemAlloc.handshake_short hpre hX hW.tmem
    (HsInitProof.hsInit hpre hX hI.cluster hW.tmem hI.init (ctaOf L g)) hstate hpar
  have hb := hpre.block
  have hgr := hpre.grid
  have hcg := cta_lt hg
  have hy : TmemAlloc.lane0 L (pairCta (ctaOf L g)) + l < L.threads := by
    have : pairCta (ctaOf L g) < L.grid := by unfold pairCta; omega
    simp only [TmemAlloc.lane0, Launch.threads, hb] at this ⊢
    nlinarith
  have hcy : ctaOf L (TmemAlloc.lane0 L (pairCta (ctaOf L g)) + l) = pairCta (ctaOf L g) := by
    simp only [TmemAlloc.lane0, ctaOf, hb]
    omega
  have hwy : warpOf L (TmemAlloc.lane0 L (pairCta (ctaOf L g)) + l) = 12 := by
    simp only [TmemAlloc.lane0, warpOf, hb]
    omega
  refine V5.Progress.blk_of_lags hX (V5.Progress.safe_noUb (hs.2 X hX))
      hg (ne_nil_of_role hσ) hσ hy ?_
    (hF.lag hg hy hcy hwy hσ hsite hz)
  change L.clusterOfCta (ctaOf L _) = L.clusterOfCta (ctaOf L g)
  rw [hcy]
  simp only [Launch.oneDim_clusterOfCta hpre.oneDimLaunch.1, hpre.cluster, pairCta]
  omega

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Progress

/-! # TMEM, statistics-credit, and output-staging poll blockers

Blocker theorems for the S-full, statistics credit, O-full, staging-free, and staged
mbarrier polls. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Progress

open PTX PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- **A softmax thread at its S-full wait polls with a blocker when not ready.** -/
theorem sFull_pollBlocked {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hs : SafeGoal kernel asms L mem0)
    (hmax : Maximal L kernel asms mem0 X) (hI : AsyncInputs P L X) (hW : WaitInputs L X)
    (hF : SFullPollFacts L X) (hRC : Score.RouteCtx P L mem0 kernel asms X) {g : Nat}
    (hp : Frame.Pending L X g) (_hrel : Step.Released L X g)
    {d : Softmax.D} (hσ : St L X g (X.tr g).length = some (some (.inr (.softmax d))))
    (hsite : ∃ lp, d.site = .sW lp) : V5.Progress.PollBlocked (timed L) X g := by
  have hX := hmax.1
  have hg : g < L.threads := hp.1
  have hw : warpOf L g < 8 := (prologueFacts hpre hX).role_warp hg hσ
  have hst : warpOf L g / 4 < 2 := by omega
  obtain ⟨lp, hl⟩ := hsite
  have ht : Time.regT < stateTime L g (.inr (.softmax d)) := by
    simp only [stateTime, Time.softmax, hl]
    exact Time.fixed_lt (by decide)
  obtain ⟨before, hstate⟩ := state_of_time hpre hX hI hW hg hσ ht (.sFull ⟨_, hst⟩)
  refine V5.Progress.pollBlocked_of (hF.poll hg hσ hl) hstate (fun hpar => ?_)
  obtain ⟨hph, y, hy, hwy, hcy, hself, hb⟩ := Score.sFull_blocked hRC hI.tc hg hw
    (fun _ hr => InitFirst.fault_free (hs.2 X hX) hr) hstate (by simpa using hpar)
  rcases hb with hle | hobl
  · have hcl : leadCta (ctaOf L y) = leadCta (ctaOf L g) := by rw [hcy]; unfold leadCta; omega
    exact V5.Progress.blk_of_lags hX (V5.Progress.safe_noUb (hs.2 X hX))
        hg (ne_nil_of_role hσ) hσ hy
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
    (hsite : ∃ k, d.site = .statsW k) : V5.Progress.PollBlocked (timed L) X g := by
  have hX := hmax.1
  have hg : g < L.threads := hp.1
  have hw : warpOf L g < 8 := (prologueFacts hpre hX).role_warp hg hσ
  have hst : warpOf L g / 4 < 2 := by omega
  have ht : Time.regT < stateTime L g (.inr (.softmax d)) := by
    obtain ⟨k, hk⟩ := hsite
    simp only [stateTime, Time.softmax, hk]
    fin_cases k <;> simp only [Time.tailTime] <;> exact Time.fixed_lt (by decide)
  obtain ⟨before, hstate⟩ := state_of_time hpre hX hI hW hg hσ ht (.stats ⟨_, hst⟩)
  refine V5.Progress.pollBlocked_of (hF.poll hg hσ hsite) hstate (fun hpar => ?_)
  obtain ⟨a, ha⟩ := Stats.credit_short hpre hX hW.stats hW.tmem
    (InitFirst.statsInit hpre hX hI.cluster hW.tmem hI.init hW.stats) hsoft
    (fun w pc _ _ _ _ he => hI.rings.spins (Frame.lt_of_get hX he) he) hst ⟨hg, rfl, hw, rfl⟩
    (fun _ hr => InitFirst.fault_free (hs.2 X hX) hr) hstate hpar
  obtain ⟨hy, hcy, hwy⟩ := Stats.corrThread_facts hpre (cta_lt hg) a
  refine V5.Progress.blk_of_lags hX (V5.Progress.safe_noUb (hs.2 X hX)) hg (ne_nil_of_role hσ) hσ hy
    (congrArg L.clusterOfCta hcy)
    (hF.lag hg hy hcy (by omega) (by omega) hσ hsite (by omega))

/-- **A correction thread at its O-full wait polls with a blocker when not ready.** -/
theorem oFull_pollBlocked {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hs : SafeGoal kernel asms L mem0)
    (hmax : Maximal L kernel asms mem0 X) (hI : AsyncInputs P L X) (hW : WaitInputs L X)
    (hF : OFullPollFacts L X) (hRC : Score.RouteCtx P L mem0 kernel asms X) {g : Nat}
    (hp : Frame.Pending L X g) (_hrel : Step.Released L X g)
    {d : Correction.D} (hσ : St L X g (X.tr g).length = some (some (.inr (.corr d))))
    (hsite : ∃ st, d.site = .oWait st) : V5.Progress.PollBlocked (timed L) X g := by
  have hX := hmax.1
  have hg : g < L.threads := hp.1
  obtain ⟨h8, h12⟩ : 8 ≤ warpOf L g ∧ warpOf L g < 12 :=
    (prologueFacts hpre hX).role_warp hg hσ
  obtain ⟨st, hl⟩ := hsite
  have ht : Time.regT < stateTime L g (.inr (.corr d)) := by
    simp only [stateTime, Time.correction, hl]
    exact Time.fixed_lt (by decide)
  obtain ⟨before, hstate⟩ := state_of_time hpre hX hI hW hg hσ ht (.oFull st)
  refine V5.Progress.pollBlocked_of (hF.poll hg hσ hl) hstate (fun hpar => ?_)
  obtain ⟨hph, y, hy, hwy, hcy, hself, hb⟩ := OAcc.oFull_blocked hRC hI.tc hg h8 h12 st.isLt
    (fun _ hr => InitFirst.fault_free (hs.2 X hX) hr) hstate (by simpa using hpar)
  rcases hb with hle | hobl
  · have hcl : leadCta (ctaOf L y) = leadCta (ctaOf L g) := by rw [hcy]; unfold leadCta; omega
    exact V5.Progress.blk_of_lags hX (V5.Progress.safe_noUb (hs.2 X hX))
        hg (ne_nil_of_role hσ) hσ hy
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
    V5.Progress.PollBlocked (timed L) X g := by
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
  refine V5.Progress.pollBlocked_of (hF.poll hg hσ hfs) hstate (fun hpar => ?_)
  obtain ⟨b, hb⟩ := Output.free_short hpre hX hI.output hW.tmem
    (InitFirst.outputInit hpre hX hI.cluster hW.tmem hI.init hI.output)
    (fun w pc _ _ _ _ he => hI.rings.spins (Frame.lt_of_get hX he) he) st.isLt ⟨hg, rfl, hw.1, hw.2⟩
    (fun _ hr => InitFirst.fault_free (hs.2 X hX) hr) hstate hpar
  obtain ⟨hy, hcy⟩ := Output.storeThread_facts hpre (cta_lt hg) b
  have hwy : warpOf L (Output.storeThread L (ctaOf L g) b) = 13 := by
    have := b.isLt
    simp only [Output.storeThread, warpOf, hpre.block]
    omega
  refine V5.Progress.blk_of_lags hX (V5.Progress.safe_noUb (hs.2 X hX)) hg (ne_nil_of_role hσ) hσ hy
    (congrArg L.clusterOfCta hcy)
    (hF.lag hg hy hcy hwy hσ hfs (by omega))

/-- **A store lane at a staged poll polls with a blocker when not ready.** -/
theorem staged_pollBlocked {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hs : SafeGoal kernel asms L mem0)
    (hmax : Maximal L kernel asms mem0 X) (hI : AsyncInputs P L X) (hW : WaitInputs L X)
    (hF : StagedPollFacts L X) {g : Nat} (hp : Frame.Pending L X g)
    (_hrel : Step.Released L X g)
    {d : Store.D} (hσ : St L X g (X.tr g).length = some (some (.inr (.store d))))
    (hsite : ∃ st, d.site = .wait st) : V5.Progress.PollBlocked (timed L) X g := by
  have hX := hmax.1
  have hg : g < L.threads := hp.1
  have hw : warpOf L g = 13 := (prologueFacts hpre hX).role_warp hg hσ
  obtain ⟨st, hst⟩ := hsite
  have ht : Time.regT < stateTime L g (.inr (.store d)) := by
    simp only [stateTime, Time.store, hst, Time.storeAt]
    exact Time.fixed_lt (by decide)
  obtain ⟨before, hstate⟩ := state_of_time hpre hX hI hW hg hσ ht (.oStaged st)
  refine V5.Progress.pollBlocked_of (hF.poll hg hσ hst) hstate (fun hpar => ?_)
  obtain ⟨a, ha⟩ := Output.staged_short hpre hX hI.output hW.tmem
    (InitFirst.outputInit hpre hX hI.cluster hW.tmem hI.init hI.output)
    (fun w pc _ _ _ _ he => hI.rings.spins (Frame.lt_of_get hX he) he) st.isLt ⟨hg, rfl, hw⟩
    (fun _ hr => InitFirst.fault_free (hs.2 X hX) hr) hstate (by simpa using hpar)
  obtain ⟨hy, hcy, hwy⟩ := Stats.corrThread_facts hpre (cta_lt hg) a
  refine V5.Progress.blk_of_lags hX (V5.Progress.safe_noUb (hs.2 X hX)) hg (ne_nil_of_role hσ) hσ hy
    (congrArg L.clusterOfCta hcy)
    (hF.lag hg hy hcy (by omega) (by omega) hσ hst (by omega))

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Progress

/-! # Every mbarrier poll has a blocker when its object is not ready

This file sits outside the layers (as `ProgressFacts.lean` does): it joins the thread layer's
`ProgressPolls` and the protocols' blocker exports into the progress layer's `PollsBlocked`. A
released pending thread at a poll is at one of the wait classes, picked by its site, and the
class lemma (`Polls/*.lean`) gives `PollBlocked` (`pollBlocked_at`). The statistics credit class
uses `Stats.SoftArrives`, from the older facts (`Stats.softArrives`); the S-full and O-full
classes use the routes' context (`routeCtx`, as the safety glue builds it). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Progress

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **A thread at an mbarrier poll has a blocker when the object is not ready**, by its wait
class. -/
theorem pollBlocked_at (hpre : Pre P L mem0) (hs : SafeGoal kernel asms L mem0)
    (hmax : Maximal L kernel asms mem0 X) (hI : AsyncInputs P L X) (hW : WaitInputs L X)
    (hQ : ProgressPolls L X) (hN : PollInputs P L X) {g : Nat} (hp : Frame.Pending L X g)
    (hrel : Step.Released L X g) {d : ThreadD}
    (hσ : St L X g (X.tr g).length = some (some d)) (hk : nextKind d = .wait) :
    V5.Progress.PollBlocked (timed L) X g := by
  have hX := hmax.1
  have hsoft : Stats.SoftArrives L X := Stats.softArrives hpre hX hW.stats hN.older
  have hRC := routeCtx hpre hX hN.route hN.pready hN.p2 hN.sfull hN.ofull hW.stats hI.tmem
    hI.init hI.cluster hsoft fun w pc _ _ _ _ he => hI.rings.spins (Frame.lt_of_get hX he) he
  rcases d with p | r
  · cases hs : p.site <;> simp [nextKind, prologueKind, hs] at hk
  · cases r with
    | idle s => cases hs : s.site <;> simp [nextKind, idleKind, hs] at hk
    | loader d => exact loader_pollBlocked hpre hs hmax hI hW hQ.loader hp hrel hσ hk
    | mma d =>
      cases hsite : d.site <;> simp [nextKind, mmaKind, hsite] at hk
      · exact mmaRing_pollBlocked hpre hs hmax hI hW hQ.mmaRing hp hrel hσ (.inl ⟨_, hsite⟩)
      · exact mmaRing_pollBlocked hpre hs hmax hI hW hQ.mmaRing hp hrel hσ (.inr ⟨_, hsite⟩)
      · exact pReady_pollBlocked hpre hs hmax hI hW hQ.pReady hRC hp hrel hσ ⟨_, hsite⟩
      · exact p2_pollBlocked hpre hs hmax hI hW hQ.p2 hRC hp hrel hσ ⟨_, _, hsite⟩
      · exact handshake_pollBlocked hpre hs hmax hI hW hQ.handshake hp hrel hσ hsite
    | store d =>
      cases hsite : d.site <;> simp [nextKind, storeKind, hsite] at hk
      exact staged_pollBlocked hpre hs hmax hI hW hQ.staged hp hrel hσ ⟨_, hsite⟩
    | softmax d =>
      cases hsite : d.site <;> simp [nextKind, softmaxKind, hsite] at hk
      · exact credit_pollBlocked hpre hs hmax hI hW hQ.credit hsoft hp hrel hσ ⟨_, hsite⟩
      · exact sFull_pollBlocked hpre hs hmax hI hW hQ.sFull hRC hp hrel hσ ⟨_, hsite⟩
    | corr d =>
      cases hsite : d.site <;> simp [nextKind, corrKind, hsite] at hk
      · exact oFull_pollBlocked hpre hs hmax hI hW hQ.oFull hRC hp hrel hσ ⟨_, hsite⟩
      · exact free_pollBlocked hpre hs hmax hI hW hQ.free hp hrel hσ (.inl ⟨_, hsite⟩)
      · exact free_pollBlocked hpre hs hmax hI hW hQ.free hp hrel hσ (.inr hsite)

/-- **`PollsBlocked` from the thread layer's facts**, for every consistent execution. -/
theorem pollsBlocked (hpre : Pre P L mem0) (hs : SafeGoal kernel asms L mem0)
    (hA : ∀ X, Consistent L kernel asms mem0 X → AsyncInputs P L X)
    (hW : ∀ X, Consistent L kernel asms mem0 X → WaitInputs L X)
    (hQ : ∀ X, Consistent L kernel asms mem0 X → ProgressPolls L X)
    (hN : ∀ X, Consistent L kernel asms mem0 X → PollInputs P L X) : PollsBlocked L mem0 :=
  fun X _ _ hmax hp hrel hσ hk =>
    pollBlocked_at hpre hs hmax (hA X hmax.1) (hW X hmax.1) (hQ X hmax.1) (hN X hmax.1) hp hrel
      hσ hk

end

end PTX.Kernels.FlashAttn4Fwd.Proof.Progress

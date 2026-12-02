-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Lemmas.Kernel.SharedLifetime
public import Lemmas.Hw.TensorStore.TensorExecution
import Kernels.Fp16Gemm8192.Proof.Protocol.Core
import Kernels.Fp16Gemm8192.Proof.Protocol.InputRing.Ring
import Kernels.Fp16Gemm8192.Proof.Support
import Lemmas.Kernel.ExitChain
import Lemmas.Protocol.ClusterTrace
import Lemmas.Protocol.PairTmaRing.Order
import Lemmas.Protocol.PollIndex

public section

/-! # The input ring's exit coverage -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy MBarrier
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace InputRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A state outside the exit stage has made at most one cluster arrival. -/
theorem clPhase_le_of_exitOff {d : ThreadD} (h : d.exitOff = none) : d.clPhase ≤ 1 := by
  rcases d with ⟨site, _⟩ | (⟨site, _⟩ | ⟨site, _⟩ | ⟨site, _⟩ | ⟨site, _⟩) <;>
    cases site <;> simp_all [ThreadD.exitOff, ThreadD.clPhase, Loader.exitOff, Mma.exitOff,
      Scheduler.exitOff, Consumer.exitOff]

/-- The last event of an exited thread is an exit event. -/
theorem exit_get {h pc : Nat} (hlast : (X.tr h).getLast? = some ⟨pc, .exit⟩) :
    X.get (h, (X.tr h).length - 1) = some ⟨pc, .exit⟩ := by
  change (X.tr h)[(X.tr h).length - 1]? = _
  rw [← List.getLast?_eq_getElem?]
  exact hlast

/-- **An elected MMA lane past its exit arrival.** Once a thread of cluster `c` has exited, warp 8
of the leader CTA has a lane elected by its warp, with both its cluster arrivals. -/
theorem elected_mma (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {hx px : Nat} (hhx : hx < L.threads)
    (hlast : (X.tr hx).getLast? = some ⟨px, .exit⟩) :
    ∃ M jM pcM maskM instM, M < L.threads ∧ M / L.block = 2 * (hx / L.block / 2) ∧
      M % L.block / 32 = 8 ∧ X.Elect (M, jM) pcM maskM instM (laneOf L M) ∧
      clArrives (X.tr M) = 2 := by
  have hb := hpre.block
  have hce := clusterExitAll hpre hX ht
  set c := hx / L.block / 2 with hc
  have hgx : hx / L.block < L.grid := by
    have : hx < L.grid * L.block := hhx
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr this
  have hc2 : 2 * c + 1 ≤ L.grid := by omega
  set h0 := 2 * c * L.block + 256 with hh0
  have hh0t : h0 < L.threads := by
    change _ < L.grid * L.block
    rw [hh0, hb]
    omega
  have hh0c : h0 / L.block = 2 * c := by rw [hh0, hb]; omega
  have hh0w : h0 % L.block / 32 = 8 := by rw [hh0, hb]; omega
  have hsame : ∀ g, g / L.block / 2 = c →
      L.clusterOfCta (g / L.block) = L.clusterOfCta (hx / L.block) := by
    intro g hg
    simp only [clusterOfCta_eq hpre]
    omega
  have h02 : clArrives (X.tr h0) = 2 := hce hx px hhx hlast h0 hh0t (hsame h0 (by omega))
  by_cases hel : ∃ j pc mask inst leader, X.Elect (h0, j) pc mask inst leader
  · obtain ⟨j, pc, mask, inst, leader, hE⟩ := hel
    obtain ⟨M, jM, hM, ⟨⟨-, -, hcta⟩, hwarp⟩, hE'⟩ := elected_of_elect hpre hX hE
    exact ⟨M, jM, pc, mask, inst, hM, by omega, by omega, hE',
      hce hx px hhx hlast M hM (hsame M (by omega))⟩
  · exfalso
    obtain ⟨d, hσ, hoff, -⟩ := ht.mma_unelected hh0t (by omega) (.inl hh0w)
      (fun j pc mask inst leader h => hel ⟨j, pc, mask, inst, leader, h⟩)
    have h1 := ht.cl_phase hh0t hσ
    have h2 := clPhase_le_of_exitOff hoff
    omega

/-- **The exit arrival of an MMA lane.** A thread of warp 8 or 9 with both its cluster arrivals
makes the second at an MMA state at its exit arrival, with one arrival before it. -/
theorem exit_arrival (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {M : Nat}
    (hM : M < L.threads) (hMw : M % L.block / 32 = 8 ∨ M % L.block / 32 = 9)
    (h2 : clArrives (X.tr M) = 2) :
    ∃ ka m, ka < (X.tr M).length ∧ V5.Frame.stateAt (code L) X M ka = some (some (.inr (.mma m))) ∧
      m.site = .exitArrive ∧ clArrives ((X.tr M).take ka) = 1 ∧
      ∃ ea, X.get (M, ka) = some ea ∧ isClArrive ea = true := by
  obtain ⟨ka, ea, hea, harr, hcnt⟩ := MbarRing.Slot.exists_nth_countP isClArrive
    (xs := X.tr M) (c := 1) (by unfold clArrives at h2; omega)
  have hlt := (List.getElem?_eq_some_iff.mp hea).1
  obtain ⟨rel, al, hk⟩ := ClusterTrace.isArr_kind harr
  have he : X.get (M, ka) = some ea := hea
  obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he (by rintro pc f rfl; cases hk)
  have hph := (ht.cluster hM he hσ).1
  have hc1 : clArrives ((X.tr M).take ka) = 1 := hcnt
  rw [hc1] at hph
  obtain ⟨hev, hat⟩ := ((ht.cl_ops hM hσ).2 ea he).1 (by simp [isCluster, hk])
  rcases d with p | (l | m | sd | cs)
  · exfalso
    simp only [ThreadD.AtCluster] at hat
    rcases hat with h | h
    · simp [ThreadD.clPhase, h] at hph
    · simp only [ThreadD.clOps, h, clEvent] at hev
      rw [hev] at hk
      cases hk
  · have := ht.role_warp hM hlt.le hσ
    simp only [roleWarp] at this
    omega
  · simp only [ThreadD.AtCluster] at hat
    rcases hat with h | h
    · exact ⟨ka, m, hlt, hσ, h, hc1, ea, he, harr⟩
    · simp [ThreadD.clPhase, h] at hph
  · have := ht.role_warp hM hlt.le hσ
    simp only [roleWarp] at this
    omega
  · have := ht.role_warp hM hlt.le hσ
    simp only [roleWarp] at this
    omega

/-- **A tensor load is observed before every exit of its cluster.** Once a thread of the load's
cluster has exited, a successful full poll of the elected MMA lane observes the load's completion,
and that poll happens before every exit in the cluster. -/
theorem issue_observed (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hag : AllResponsesAgree L X) {gl kl pc a : Nat}
    {sp : TensorCopy.Spec} (hel : X.get (gl, kl) = some ⟨pc, .tensorIssue a sp⟩) {hx px : Nat}
    (hhx : hx < L.threads) (hlast : (X.tr hx).getLast? = some ⟨px, .exit⟩)
    (hxc : hx / L.block / 2 = gl / L.block / 2) :
    ∃ w ws, AsyncObserved X (gl, kl) (.notify .load) w true ws ∧ ∀ f pcf, X.get f =
      some ⟨pcf, .exit⟩ →
      f.1 / L.block / 2 = gl / L.block / 2 →
        Relation.TransGen (DepStep L kernel X) (.thread w, true) (.thread f, false) := by
  have hb := hpre.block
  have hgl := V5.Frame.lt_of_get hX hel
  set c := gl / L.block / 2 with hc
  obtain ⟨dl, hσl⟩ := V5.Frame.event_state ht.sound hX ht.tracked hel (by simp)
  obtain ⟨l, bb, jj, rfl, hsite, hmb, -, -, hcount⟩ := ht.tensor_issue hgl hel hσl rfl
  set s := slotOf bb with hs
  have hml : sp.mbar = (slot L c s).full 0 := by rw [hmb, fullLoc_bar]; rfl
  obtain ⟨hE, hclaims⟩ := ht.loader_load_tasks hgl hσl hsite
  -- the elected MMA lane of warp 8 and its exit arrival
  obtain ⟨M, jM, pcM, maskM, instM, hM, hMc, hMw, hMel, hM2⟩ := elected_mma hpre hX ht hhx hlast
  rw [hxc] at hMc
  obtain ⟨ka, m, hkal, hσa, hsa, hka1, -⟩ := exit_arrival hX ht hM (.inl hMw) hM2
  obtain ⟨hfull, hclaimless, hzero, -⟩ := ht.mma_exit_tasks hM hσa hsa
  set RM := okPolls (Bar.loc L (M / L.block) ⟨.clc, 0, true⟩) ((X.tr M).take ka) with hRM
  set Rl := okPolls (Bar.loc L (gl / L.block) ⟨.clc, 0, true⟩) ((X.tr gl).take kl) with hRl
  have hpos : 0 < RM := by
    by_contra h0
    rcases hzero (by omega) with h | ⟨j, pcj, mask, inst, lane, -, hEj, hne⟩
    · simp only [Loader.leader, decide_eq_false_iff_not] at h
      omega
    · have hj := ht.elect_once hM hMel hEj
      subst hj
      have h := hMel.symm.trans hEj
      simp only [Option.some.injEq, Event.mk.injEq, Kind.elect.injEq] at h
      exact hne h.2.2.2.symm
  obtain ⟨jm, pcm, pm, acqm, scm, pcr, ra, bs, rr, hjm, hwm, hrm, hram, hresp, hncl, hcntm⟩ :=
    hclaimless hpos
  -- the loader's task is before the MMA lane's last
  have hlt : Rl < RM := by
    by_contra hge
    obtain ⟨jl, pcl, pl, acql, scl, hjl, hwl, hcl'⟩ := MbarRing.Poll.exists_nth (X := X) (g := gl)
      (k := kl) (m := Bar.loc L (gl / L.block) ⟨.clc, 0, true⟩) (n := RM - 1)
      (by omega)
    obtain ⟨pcr2, src2, bs2, rr2, hr2, hf2, hresp2, hcl2⟩ := hclaims jl pcl pl acql scl hjl hwl
    have hbs := hag c gl M jl jm pcl pcm pl pm pcr2 pcr acql acqm scl scm src2 ra bs2 bs rfl
      (by omega) hwl hwm (by omega) hr2 hf2 hrm hram
    rw [hbs, hresp] at hresp2
    obtain rfl := Option.some.inj hresp2
    exact hncl hcl2
  -- the load's production is below the MMA lane's full polls
  have hfo : Loader.fullOf L gl s = (slot L c s).full 0 := by
    rw [show Loader.fullOf L gl s = fullLoc L c s from rfl, fullLoc_bar]; rfl
  rw [hfo] at hcount
  have hfM : (⟨.shared, M / L.block, L.sharedBase + 8 + 8 * s.val⟩ : Loc) =
      (slot L c s).full 0 := by
    rw [hMc, show (slot L c s).full 0 = fullLoc L c s from (fullLoc_bar L c s).symm]; rfl
  have hFM := hfull s
  rw [hfM] at hFM
  have hEs := hE s
  set n := ((X.tr gl).take kl).countP (issuesTo ((slot L c s).full 0)) / 3 with hn
  have hjj := jj.isLt
  have hpolls : n + 1 ≤ okPolls ((slot L c s).full 0) ((X.tr M).take ka) := by
    have : n + 1 = okPolls (Loader.emptyOf L gl s) ((X.tr gl).take kl) := by omega
    rw [hFM]
    nlinarith
  obtain ⟨jp, pcp, pp, acqp, scp, hjp, hwp, hcp⟩ := MbarRing.Poll.exists_nth (X := X)
    (n := n) hpolls
  have hcons : consumerThread L c 0 M = true := by
    simp only [consumerThread, decide_eq_true_eq]
    exact ⟨hMc, by simpa using hMw⟩
  have hMeq := consumerOf_eq hX ht hcons hwp
  have hwp' := hwp
  rw [hMeq] at hwp' hcp
  have hTO := copy_observed hpre hX ht (b := 0) hel hml hwp' (hcp.trans hn)
  rw [← hMeq] at hTO
  refine ⟨(M, jp), _, hTO, fun f pcf hf hfc => ?_⟩
  -- the poll is before the exit arrival, so before every exit of the cluster
  obtain ⟨dp, hσp⟩ := V5.Frame.event_state ht.sound hX ht.tracked hwp (by simp)
  have hph1 : dp.clPhase ≤ 1 := by
    have h1 := (ht.cluster hM hwp hσp).1
    have hmono := ((List.take_prefix_take_left (l := X.tr M) (show jp ≤ ka by omega)).sublist
      ).countP_le (p := isClArrive)
    change clArrives _ ≤ clArrives _ at hmono
    omega
  have hf1 := V5.Frame.lt_of_get hX hf
  exact exitEnables hpre hX ht hwp hσp hph1 hf
    ⟨hM, hf1, by simp only [clusterOfCta_eq hpre]; omega⟩

/-- The notification of a tensor load, recorded before a wait that precedes an event in the
dependency order, finishes before it. -/
theorem notify_waits {i w f : EvId} {ws : MbarScope}
    (hTO : AsyncObserved X i (.notify .load) w true ws)
    (hen : Relation.TransGen (DepStep L kernel X) (.thread w, true) (.thread f, false)) :
    CompletedBefore L kernel Prod X (.async i (.notify .load)) (.thread f, false) := by
  obtain ⟨o, -, -, -, -, hwo⟩ := hTO.tensor
  exact CompletedBefore.of_before hwo.before hen

/-- **The input ring's exit coverage.** -/
theorem tensorExitFinished (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hag : AllResponsesAgree L X) : TensorExitFinished L X := by
  have hb := hpre.block
  -- a CTA of the load's cluster that has exited has an exit, after the load's observation
  have key : ∀ i address s T, X.TensorIssue i address s → CtaExited L X T → T < L.grid →
      T / 2 = i.1 / L.block / 2 →
      ∃ o, X.tensor i = some o ∧ o.spec = s ∧ o.effects.notified = true ∧
        (∀ slot, ∃ v, o.effects.write slot = some v) ∧
        ∃ finish pcx, finish.1 < L.threads ∧ finish.1 / L.block = T ∧
          X.get finish = some ⟨pcx, .exit⟩ ∧
          CompletedBefore L kernel Prod X (.async i (.notify .load)) (.thread finish, false) := by
    intro i address s T hi hex hT hTc
    obtain ⟨pc, hel⟩ := hi
    set g0 := T * L.block with hg0
    have hg0t : g0 < L.threads := by
      change _ < L.grid * L.block
      rw [hg0, hb]
      omega
    have hg0c : g0 / L.block = T := by rw [hg0, hb]; omega
    obtain ⟨pcx, hlast⟩ := hex g0 hg0t hg0c
    obtain ⟨w, ws, hTO, hall⟩ :=
      issue_observed (gl := i.1) (kl := i.2) hpre hX ht hag hel hg0t hlast
      (by rw [hg0c]; exact hTc)
    have hfx := exit_get hlast
    have hhb := hall _ pcx hfx (by simp only; rw [hg0c]; exact hTc)
    have hTO' := hTO
    obtain ⟨o, mA, ho, ⟨pc', hiss⟩, hnot, -⟩ := hTO'.tensor
    have hspec : o.spec = s := by
      have h := Option.some.inj (hiss.symm.trans hel)
      simp only [Event.mk.injEq, Kind.tensorIssue.injEq] at h
      exact h.2.2
    obtain ⟨o', ho', hw⟩ := PTX.AsyncObserved.all_writes hX.tensor hTO
    rw [ho] at ho'
    obtain rfl := Option.some.inj ho'
    exact ⟨o, ho, hspec, hnot, hw, _, pcx, hg0t, hg0c, hfx, notify_waits hTO hhb⟩
  -- the issue's CTAs: its loader's, and the leader CTA of its cluster
  have hsrc : ∀ i address s, X.TensorIssue i address s →
      i.1 / L.block < L.grid ∧ s.sharedBase.cta = i.1 / L.block ∧
        s.mbar.cta = 2 * (i.1 / L.block / 2) := by
    intro i address s ⟨pc, hel⟩
    have hg := V5.Frame.lt_of_get hX hel
    obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked hel (by simp)
    obtain ⟨l, b, j, -, -, hmb, ⟨base, cls, origin, hsp, -⟩, -⟩ :=
      ht.tensor_issue hg hel hσ rfl
    refine ⟨(Nat.div_lt_iff_lt_mul (by omega)).mpr hg, by rw [hsp]; rfl, by rw [hmb]; rfl⟩
  constructor
  · intro i address s hi hex
    obtain ⟨hgr, hcta, -⟩ := hsrc i address s hi
    rw [hcta] at hex ⊢
    obtain ⟨o, ho, hspec, hnot, hw, finish, pcx, hft, hfc, hfx, hchain⟩ :=
      key i address s _ hi hex hgr rfl
    subst hspec
    intro x y z hsl
    obtain ⟨slot, hslot⟩ := Option.isSome_iff_exists.mp hsl
    obtain ⟨v, hv⟩ := hw slot
    have hwp : X.AsyncPresent i (.write (.load x y z)) := ⟨o, slot, v, ho, hslot, hv⟩
    have hnp : X.AsyncPresent i (.notify .load) := ⟨o, ho, hnot⟩
    refine ⟨hwp, finish, pcx, hft, hfc, hfx, ?_⟩
    exact CompletedBefore.of_stage hchain hnp (.inr ⟨rfl, rfl, rfl, rfl, hwp, hnp⟩)
  · intro i address s hi hex
    obtain ⟨hgr, -, hmc⟩ := hsrc i address s hi
    rw [hmc] at hex ⊢
    obtain ⟨o, ho, -, hnot, -, finish, pcx, hft, hfc, hfx, hchain⟩ :=
      key i address s _ hi hex (by omega) (by omega)
    exact ⟨⟨o, ho, hnot⟩, finish, pcx, hft, hfc, hfx, hchain⟩
end InputRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # A slot's commits notified an exited CTA -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy MBarrier
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace InputRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **Distinct entries that are as many as the positions hit every position.** A list without
repetitions whose entries name distinct positions below `K` of entries of `es` satisfying `p`, at
least as long as the count of such entries, names each of them. -/
theorem exists_hit {α β : Type} [DecidableEq α] (xs : List α) (hxs : xs.Nodup)
    (es : List β) (p : β → Bool) (K : Nat) (f : α → Nat)
    (hf : ∀ x ∈ xs, f x < K ∧ (es[f x]?).any p = true)
    (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y)
    (hlen : (es.take K).countP p ≤ xs.length) {k : Nat} (hk : k < K)
    (hp : (es[k]?).any p = true) : ∃ x ∈ xs, f x = k := by
  classical
  by_contra hno
  push Not at hno
  rw [MbarRing.Slot.countP_take_card] at hlen
  set S := (Finset.range K).filter (fun j => (es[j]?).any p = true) with hS
  have hsub : xs.toFinset.image f ⊆ S.erase k := by
    intro j hj
    simp only [Finset.mem_image, List.mem_toFinset] at hj
    obtain ⟨x, hx, rfl⟩ := hj
    simp only [Finset.mem_erase, hS, Finset.mem_filter, Finset.mem_range]
    exact ⟨hno x hx, (hf x hx).1, (hf x hx).2⟩
  have hcard : (xs.toFinset.image f).card = xs.length := by
    rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup hxs]
    intro x hx y hy h
    exact hinj x (List.mem_toFinset.mp (Finset.mem_coe.mp hx)) y
      (List.mem_toFinset.mp (Finset.mem_coe.mp hy)) h
  have hkS : k ∈ S := by
    simp only [hS, Finset.mem_filter, Finset.mem_range]
    exact ⟨hk, hp⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hkS, hcard] at hle
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨k, hkS⟩
  omega

/-- **The elected loader of an exited CTA.** A CTA that has exited has a warp-11 lane elected by
its warp. -/
theorem elected_loader (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {T : Nat} (hT : T < L.grid) (hex : CtaExited L X T) :
    ∃ gl jl pcl maskl instl, gl < L.threads ∧ gl / L.block = T ∧ gl % L.block / 32 = 11 ∧
      X.Elect (gl, jl) pcl maskl instl (laneOf L gl) := by
  have hb := hpre.block
  set h0 := T * L.block + 352 with hh0
  have hh0t : h0 < L.threads := by
    change _ < L.grid * L.block
    rw [hh0, hb]
    omega
  have hh0c : h0 / L.block = T := by rw [hh0, hb]; omega
  have hh0w : h0 % L.block / 32 = 11 := by rw [hh0, hb]; omega
  by_cases hel : ∃ j pc mask inst leader, X.Elect (h0, j) pc mask inst leader
  · obtain ⟨j, pc, mask, inst, leader, hE⟩ := hel
    obtain ⟨M, jM, hM, ⟨⟨-, -, hcta⟩, hwarp⟩, hE'⟩ := elected_of_elect hpre hX hE
    exact ⟨M, jM, pc, mask, inst, hM, by omega, by omega, hE'⟩
  · exfalso
    obtain ⟨d, hσ, -⟩ := ht.loader_unelected hh0t hh0w
      (fun j pc mask inst leader h => hel ⟨j, pc, mask, inst, leader, h⟩)
    obtain ⟨px, hlast⟩ := hex h0 hh0t hh0c
    rw [ht.exited_state hh0t hlast] at hσ
    cases hσ

/-- **Every commit of an MMA thread precedes its exit arrival.** A commit fires at a commit site,
before both cluster arrivals; the exit arrival is the second. -/
theorem commit_before_arrival (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    {M ka : Nat} (hM : M < L.threads)
    {ea : Event} (hea : X.get (M, ka) = some ea) (harr : isClArrive ea = true)
    (hka1 : clArrives ((X.tr M).take ka) = 1) {jc pcj : Nat} {spj : TcCommit.Spec}
    (hj : X.get (M, jc) = some ⟨pcj, .tc (.commit spj)⟩) : jc < ka := by
  obtain ⟨dj, hσj⟩ := V5.Frame.event_state ht.sound hX ht.tracked hj (by simp)
  obtain ⟨mj, rfl, -, hsite⟩ := ht.commit_spec hM hj hσj rfl
  have hph := (ht.cluster hM hj hσj).1
  have h1 : clArrives ((X.tr M).take jc) = 1 := by
    rw [hph]
    rcases hsite with ⟨s', hs', -⟩ | ⟨hs', -⟩ <;> simp [ThreadD.clPhase, hs']
  by_contra hge
  have hne : ka ≠ jc := by
    rintro rfl
    rw [hj] at hea
    obtain rfl := Option.some.inj hea
    simp [isClArrive] at harr
  have := ClusterTrace.countP_take_lt (xs := X.tr M) (p := isClArrive) (by omega : ka < jc)
    hea harr
  change clArrives _ + 1 ≤ clArrives _ at this
  omega

/-- **A successful poll of an exited thread precedes its exit in the dependency order.** The
poll is a canonical spin, so its return resumes every later event of its thread, the exit
included. -/
theorem before_exit (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    {g j pc pcw q : Nat} {m : Loc} {acq : Bool}
    {sc : MbarScope} (hlast : (X.tr g).getLast? = some ⟨pc, .exit⟩)
    (hj : X.get (g, j) = some ⟨pcw, .wait m q true acq sc⟩) :
    Relation.TransGen (DepStep L kernel X) (.thread (g, j), true)
      (.thread (g, (X.tr g).length - 1), false) := by
  have hjl : j < (X.tr g).length := len_of_get hj
  have hx := exit_get hlast
  have hne' : j ≠ (X.tr g).length - 1 := by
    rintro rfl
    rw [hx] at hj
    cases hj
  obtain ⟨ex, hspin⟩ := ht.wait_spins (V5.Frame.lt_of_get hX hj) hj
  exact .single (DepStep.of_resumes L
    (Resumes.of_spin hj hspin rfl (by simp only; omega) (by simp only; omega)))

/-- **A slot's commit notified an exited CTA of the pair.** -/
theorem slot_commit_notified (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hag : AllResponsesAgree L X) {M kc pcc : Nat}
    {csp : TcCommit.Spec} {s : Fin 4} {a : Fin 2}
    (hec : X.get (M, kc) = some ⟨pcc, .tc (.commit csp)⟩)
    (hmb : csp.mbar = inputEmpty L (M / L.block) s)
    (hex : CtaExited L X (M / L.block + a.val)) :
    SharedFinished L kernel Prod X (.async (M, kc) (.tcNotify ⟨a.val, by omega⟩))
      (M / L.block + a.val) := by
  classical
  have hb := hpre.block
  have hgr := hpre.grid
  have hM := V5.Frame.lt_of_get hX hec
  obtain ⟨dc, hσc⟩ := V5.Frame.event_state ht.sound hX ht.tracked hec (by simp)
  obtain ⟨mc, rfl, heven, -⟩ := ht.commit_spec hM hec hσc rfl
  have hwM := ht.role_warp hM (len_of_get hec).le hσc
  simp only [roleWarp] at hwM
  set c := M / L.block / 2 with hc
  have hMc : M / L.block = 2 * c := by omega
  have hMg : M / L.block < L.grid := (Nat.div_lt_iff_lt_mul (by omega)).mpr hM
  have hTg : M / L.block + a.val < L.grid := by
    have := a.isLt
    rw [hgr] at hMg ⊢
    omega
  -- the drained loader of the exited CTA
  obtain ⟨gl, jl, pcl, maskl, instl, hgl, hglc, hglw, hglE⟩ := elected_loader hpre hX ht hTg hex
  obtain ⟨pxl, hlastl⟩ := hex gl hgl hglc
  obtain ⟨hRpos, hpolls, jlr, pclr, plr, acqlr, sclr, pcrl, srcl, bsl, rrl, hwlr, hrlr, hsfl,
    hrespl, hncl, hcntl⟩ := ht.loader_exit_drain hgl hglw ⟨jl, pcl, maskl, instl, hglE⟩ hlastl
  -- the MMA thread's exit arrival
  have h2 := clusterExitAll hpre hX ht gl pxl hgl hlastl M hM
    (by simp only [clusterOfCta_eq hpre]; omega)
  obtain ⟨ka, m', hkal, hσa, hsa, hka1, ea, hea, harr⟩ := exit_arrival hX ht hM hwM.2 h2
  obtain ⟨hfullM, hclaimless, -, hcm⟩ := ht.mma_exit_tasks hM hσa hsa
  obtain ⟨-, hcb⟩ := ht.mma_exit_reads hM hkal.le hσa hsa
  set Rl := okPolls (Bar.loc L (gl / L.block) ⟨.clc, 0, true⟩) (X.tr gl) with hRl
  set RM := okPolls (Bar.loc L (M / L.block) ⟨.clc, 0, true⟩) ((X.tr M).take ka) with hRM
  -- the loader polled the response at least as often
  have hle : RM ≤ Rl := by
    by_contra hlt
    push Not at hlt
    obtain ⟨jm, pcm, pm, acqm, scm, hjm, hwm, hcm'⟩ := MbarRing.Poll.exists_nth (X := X) (g := M)
      (k := ka) (m := Bar.loc L (M / L.block) ⟨.clc, 0, true⟩) (n := Rl - 1)
      (by omega)
    obtain ⟨pcr, a', bs', rr', hrd, hsf, hresp, hcl⟩ := hcb jm pcm pm acqm scm hwm (by omega)
    have hbs := hag c gl M jlr jm pclr pcm plr pm pcrl pcr acqlr acqm sclr scm srcl a' bsl bs'
      (by omega) rfl hwlr hwm (by omega) hrlr hsfl hrd hsf
    rw [hbs, hresp] at hrespl
    obtain rfl := Option.some.inj hrespl
    exact hncl hcl
  -- the loader's last poll of the slot's empty barrier
  set E := (slot L c s).empty a with hE
  have hEl : emptyLoc L (gl / L.block) s = E := by
    rw [hE, emptyLoc_bar, hglc, hMc]
    rfl
  have hlast := hpolls s
  rw [hEl] at hlast
  obtain ⟨jw, pcw, pw, acqw, scw, hjw, hww, hcw⟩ := MbarRing.Poll.exists_nth (X := X)
    (g := gl) (k := (X.tr gl).length) (m := E) (n := 32 * Rl)
    (by rw [List.take_length]; omega)
  have hprod : producerThread L c a gl = true := by
    simp only [producerThread, decide_eq_true_eq]
    exact ⟨by omega, hglw⟩
  have hpos : 0 < 32 * Rl := by omega
  obtain ⟨jr, w, hjr, hwid, -, -, -, hnot⟩ := producer_poll hpre hX ht hprod hww
    (q := 32 * Rl - 1) (by rw [hcw]; omega)
  -- the MMA thread is the slot's MMA thread of its warp
  set b : Fin 2 := ⟨M % L.block / 32 - 8, by omega⟩ with hbdef
  have hcons : consumerThread L c b M = true := by
    simp only [consumerThread, decide_eq_true_eq, hbdef]
    omega
  have hE0 : (⟨.shared, M / L.block, L.sharedBase + 40 + 8 * s.val⟩ : Loc) =
      (slot L c s).empty 0 := by
    rw [hMc]
    exact emptyLoc_bar L (2 * c) s
  have hF0 : (⟨.shared, M / L.block, L.sharedBase + 8 + 8 * s.val⟩ : Loc) =
      (slot L c s).full 0 := by
    rw [hMc]
    exact fullLoc_bar L c s
  have hcommits := hcm s
  rw [hfullM s, hE0] at hcommits
  have hkc : kc < ka := commit_before_arrival hX ht hM hea harr hka1 hec
  have hIE : inputEmpty L (M / L.block) s = (slot L c s).empty 0 := by
    rw [← hE0]
    exact (emptyLoc_bar L (M / L.block) s).symm
  have hcmb : commitsTo ((slot L c s).empty 0) ⟨pcc, .tc (.commit csp)⟩ = true := by
    simp [commitsTo, hmb, hIE]
  have hpoll : ∃ jf pcf pf acqf scf, X.get (M, jf) =
      some ⟨pcf, .wait ((slot L c s).full 0) pf true acqf scf⟩ := by
    have hk1 : ((X.tr M).take kc).countP (commitsTo ((slot L c s).empty 0)) + 1 ≤
        ((X.tr M).take ka).countP (commitsTo ((slot L c s).empty 0)) :=
      ClusterTrace.countP_take_lt (xs := X.tr M) hkc hec hcmb
    obtain ⟨jf, pcf, pf, acqf, scf, -, hf, -⟩ := MbarRing.Poll.exists_nth (X := X) (g := M)
      (k := ka) (m := (slot L c s).full 0) (n := 0)
      (by have hcs := hcm s; rw [hE0, hF0] at hcs; omega)
    exact ⟨jf, pcf, pf, acqf, scf, hf⟩
  obtain ⟨jf, pcf, pf, acqf, scf, hf⟩ := hpoll
  have hMeq := consumerOf_eq hX ht hcons hf
  -- the notifications before the loader's poll name every commit; one names this commit
  let f : Record Ref → Nat := fun x => match x.id with
    | .async i _ => i.2
    | _ => 0
  set xs := ((X.objects E).take jr).filter ((slot L c s).notification a b) with hxs
  have hnd : (X.objects E).Nodup := List.Nodup.of_map _ (hX.tma.2.2.1 E).1.1
  have hxsnd : xs.Nodup := (hnd.sublist (List.take_sublist _ _)).filter _
  have hcommit_of : ∀ x ∈ xs, ∃ jc pcx sp, x.id = .async (M, jc) (.tcNotify ⟨a.val, by omega⟩) ∧
      X.get (M, jc) = some ⟨pcx, .tc (.commit sp)⟩ ∧ sp.mbar = (slot L c s).empty 0 ∧
      x ∈ X.objects E := by
    intro x hx
    obtain ⟨hxt, hxn⟩ := List.mem_filter.mp hx
    obtain ⟨jc, pcx, sp, hid, hcx, hmbx, -⟩ :=
      notification_commit hX ht (List.mem_of_mem_take hxt) hxn
    rw [← hMeq] at hid hcx
    exact ⟨jc, pcx, sp, hid, hcx, hmbx, List.mem_of_mem_take hxt⟩
  obtain ⟨x, hx, hfx⟩ := exists_hit xs hxsnd (X.tr M) (commitsTo ((slot L c s).empty 0)) ka f
    (fun x hx => by
      obtain ⟨jc, pcx, sp, hid, hcx, hmbx, -⟩ := hcommit_of x hx
      have hfx : f x = jc := by simp only [f, hid]
      rw [hfx]
      refine ⟨commit_before_arrival hX ht hM hea harr hka1 hcx, ?_⟩
      change (X.get (M, jc)).any _ = true
      rw [hcx]
      simp [commitsTo, hmbx])
    (fun x hx y hy hxy => by
      obtain ⟨jc, -, -, hid, -, -, hxm⟩ := hcommit_of x hx
      obtain ⟨jc', -, -, hid', -, -, hym⟩ := hcommit_of y hy
      have h1 : f x = jc := by simp only [f, hid]
      have h2 : f y = jc' := by simp only [f, hid']
      rw [h1, h2] at hxy
      subst hxy
      exact hX.record_eq hxm hym (hid.trans hid'.symm))
    (by
      rw [hcommits, hxs, ← List.countP_eq_length_filter]
      have := hnot b
      rw [← hE] at this
      omega)
    hkc (by change (X.get (M, kc)).any _ = true; rw [hec]; exact hcmb)
  obtain ⟨jc, pcx, sp, hid, -, -, hxm⟩ := hcommit_of x hx
  have hfx' : f x = jc := by simp only [f, hid]
  rw [hfx'] at hfx
  subst hfx
  -- the notification is present, and before the poll in the barrier's history
  have hobj : objectAction X X.async E (.async (M, jc) (.tcNotify ⟨a.val, by omega⟩)) =
      some x.action := by
    have h := ((hX.tma.2.2.1 _).2.1 x hxm).1
    rw [hid] at h
    exact h
  obtain ⟨-, -, -, -, hnotif⟩ := PairTmaRing.tcNotify_facts hobj
  obtain ⟨hxt, -⟩ := List.mem_filter.mp hx
  obtain ⟨ix, hix⟩ := List.getElem?_of_mem hxt
  have hixl : ix < jr := by
    have := (List.getElem?_eq_some_iff.mp hix).1
    simp only [List.length_take] at this
    omega
  rw [List.getElem?_take_of_lt hixl] at hix
  have hbefore : MBarrier.Before (X.objects E) (.async (M, jc) (.tcNotify ⟨a.val, by omega⟩))
      (.thread (gl, jw)) := ⟨ix, jr, x, w, hix, hid, hjr, hwid, hixl⟩
  refine ⟨hnotif, (gl, (X.tr gl).length - 1), pxl, hgl, hglc, exit_get hlastl, ?_⟩
  exact CompletedBefore.of_before hbefore (before_exit hX ht hlastl hww)
end InputRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # An MMA completes before a CTA of its pair exits -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy MBarrier
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace InputRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- An event that commits to `m` is a commit whose mbarrier is `m`. -/
theorem commitsTo_form {m : Loc} {e : Event} (h : commitsTo m e = true) :
    ∃ sp, e.kind = .tc (.commit sp) ∧ sp.mbar = m := by
  obtain ⟨pc, k⟩ := e
  cases k with
  | tc op =>
    cases op with
    | commit sp => exact ⟨sp, rfl, by simpa [commitsTo] using h⟩
    | _ => simp [commitsTo] at h
  | _ => simp [commitsTo] at h

/-- **The commit after an MMA.** Once CTA `g / L.block + r` of the pair of an MMA `(g, k)` has
exited, a later commit of the MMA thread tracks the MMA, notified that CTA's barrier and finished
before an exit of it; the MMA has completed. -/
theorem mma_exit_commit (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hcn : CommitNotified L X) {g k pc dst : Nat}
    {sp : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (he : X.get (g, k) = some ⟨pc, .tc (.mma dst sp acc mask)⟩) {r : Fin 16} (hr : r.val < 2)
    (hex : CtaExited L X (g / L.block + r.val)) :
    ∃ kc, TracksMma X (g, k) (g, kc) ∧
      SharedFinished L kernel Prod X (.async (g, kc) (.tcNotify r)) (g / L.block + r.val) ∧
      X.async.mmaDone (g, k) = true := by
  have hb := hpre.block
  have hgr := hpre.grid
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he (by simp)
  obtain ⟨m, s, j, rfl, hsite, heven, -, hcnt⟩ := ht.mma_issue hg he hσ rfl
  have hw := ht.role_warp hg (len_of_get he).le hσ
  simp only [roleWarp] at hw
  have hgc : g / L.block < L.grid := (Nat.div_lt_iff_lt_mul (by omega)).mpr hg
  -- an exited thread of the CTA, and the MMA thread's exit arrival
  set g0 := (g / L.block + r.val) * L.block with hg0
  have hg0t : g0 < L.threads := by
    change _ < L.grid * L.block
    rw [hb] at heven hgc
    rw [hg0, hb, hgr]
    rw [hgr] at hgc
    omega
  have hg0c : g0 / L.block = g / L.block + r.val := by rw [hg0, hb]; omega
  obtain ⟨px, hlast⟩ := hex g0 hg0t hg0c
  have h2 := clusterExitAll hpre hX ht g0 px hg0t hlast g hg
    (by simp only [clusterOfCta_eq hpre]; omega)
  obtain ⟨ka, m', -, hσa, hsa, hka1, ea, hea, harr⟩ := exit_arrival hX ht hg hw.2 h2
  obtain ⟨-, -, -, hcm⟩ := ht.mma_exit_tasks hg hσa hsa
  -- the MMA is before the exit arrival
  have hkka : k < ka := by
    have hph := (ht.cluster hg he hσ).1
    simp only [ThreadD.clPhase, hsite] at hph
    by_contra hge
    have hne' : ka ≠ k := by
      rintro rfl
      rw [he] at hea
      obtain rfl := Option.some.inj hea
      simp [isClArrive] at harr
    have := ClusterTrace.countP_take_lt (xs := X.tr g) (p := isClArrive) (by omega : ka < k)
      hea harr
    change clArrives _ + 1 ≤ clArrives _ at this
    omega
  -- a commit to the slot follows the MMA before the exit arrival
  set em : Loc := ⟨.shared, g / L.block, L.sharedBase + 40 + 8 * s.val⟩ with hem
  set fm : Loc := ⟨.shared, g / L.block, L.sharedBase + 8 + 8 * s.val⟩ with hfm
  have hmono : okPolls fm ((X.tr g).take k) ≤ okPolls fm ((X.tr g).take ka) :=
    ((List.take_prefix_take_left (l := X.tr g) hkka.le).sublist).countP_le
  obtain ⟨kc, ec, hec, hecm, hkc⟩ := MbarRing.Slot.exists_nth_countP (commitsTo em)
    (xs := (X.tr g).take ka) (c := ((X.tr g).take k).countP (commitsTo em))
    (by
      have h1 : ((X.tr g).take ka).countP (commitsTo em) = okPolls fm ((X.tr g).take ka) :=
        hcm s
      omega)
  have hkcka : kc < ka := by
    have := (List.getElem?_eq_some_iff.mp hec).1
    simp only [List.length_take] at this
    omega
  rw [List.getElem?_take_of_lt hkcka] at hec
  rw [List.take_take, Nat.min_eq_left hkcka.le] at hkc
  have hec' : X.get (g, kc) = some ec := hec
  have hkkc : k < kc := by
    by_contra hge
    have hne' : kc ≠ k := by
      rintro rfl
      rw [he] at hec'
      obtain rfl := Option.some.inj hec'
      simp [commitsTo] at hecm
    have := ClusterTrace.countP_take_lt (xs := X.tr g) (p := commitsTo em) (by omega : kc < k)
      hec hecm
    omega
  obtain ⟨csp, hck, hcmb⟩ := commitsTo_form hecm
  obtain ⟨dc, hσc⟩ := V5.Frame.event_state ht.sound hX ht.tracked hec'
    (by rintro pc f rfl; cases hck)
  have hmb : csp.mbar = inputEmpty L (g / L.block) s := by
    rw [hcmb, ← emptyLoc_eq_inputEmpty]
    rfl
  have htarget := ht.commit_ranks s r hg hec' hσc hck hmb hr
  obtain ⟨pcc, kind⟩ := ec
  simp only at hck
  subst hck
  have hcommit : X.Commit (g, kc) csp := ⟨pcc, hec'⟩
  obtain ⟨hnot, hfin⟩ :=
    hcn (g, kc) csp r _ hcommit htarget (by simpa [inputEmpty, Bar.loc] using hex)
  have htrack : TracksMma X (g, k) (g, kc) :=
    ⟨rfl, hkkc, .inl ⟨dst, _, acc, mask, ⟨pc, he⟩⟩, csp, hcommit⟩
  exact ⟨kc, htrack, ⟨hnot, by simpa [inputEmpty, Bar.loc] using hfin⟩,
    (hX.tcCommit (g, kc) r hnot).2 (g, k) htrack⟩

/-- **The MMAs complete before the exits of their pairs.** -/
theorem mmaExitDone (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hcn : CommitNotified L X) : MmaExitDone L X := by
  intro ⟨g, k⟩ dst sp acc mask ⟨pc, he⟩ owner ho hex
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he (by simp)
  obtain ⟨m, s, j, rfl, -, heven, hsp, -⟩ := ht.mma_issue hg he hσ rfl
  obtain ⟨r, hr, rfl⟩ : ∃ r : Fin 16, r.val < 2 ∧ owner = g / L.block + r.val := by
    rw [hsp] at ho
    simp only [mmaSpec] at ho
    rcases ho with rfl | rfl
    · exact ⟨0, by decide, by simp only [Fin.val_zero]; omega⟩
    · exact ⟨1, by decide, by simp only [Fin.isValue, Fin.val_one]; omega⟩
  obtain ⟨kc, htrack, ⟨hnp, finish, pcx, hft, hfc, hfx, hchain⟩, hdone⟩ :=
    mma_exit_commit hpre hX ht hcn he hr hex
  have hnp' : X.AsyncPresent (g, kc) (.tcNotify r) := hnp
  exact ⟨hdone, finish, pcx, hft, hfc, hfx,
    CompletedBefore.of_stage hchain hnp' (.inr ⟨rfl, rfl, htrack, hdone, hnp'⟩)⟩
end InputRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # The MMAs' operand reads finish before the CTA they read exits -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy MBarrier
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace InputRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- A completed MMA has read its operand bytes: a byte its issue addresses is present. -/
theorem mmaRead_of_done (hX : Consistent L kernel Prod mem0 X) {i : EvId}
    (hdone : X.async.mmaDone i = true) {d : Nat} {sp : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} (hi : X.MmaIssue i d sp acc mask) {isB : Bool} {idx : Nat} {l : Loc}
    (hl : sp.byteLoc (if isB then .b else .a) idx = some l)
    (hidx : idx < (if isB then TcMma.Operand.b else .a).bytes sp.descriptor) :
    X.AsyncPresent i (.mmaRead isB idx) := by
  rcases hX.tma.2.1.1 i (hX.tma.2.1.2 i hdone) with
    ⟨d', sp', acc', mask', ops, hi', hops, -, ha, hb⟩ | ⟨c, ops, hc, -⟩ | ⟨c, ops, hc, -⟩
  · obtain ⟨pc, he⟩ := hi
    obtain ⟨pc', he'⟩ := hi'
    rw [he] at he'
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he'
    obtain ⟨-, -, rfl, -, -⟩ := he'
    have hlt : idx < (if isB then ops.b else ops.a).length := by
      cases isB <;> simp_all
    obtain ⟨b, hb'⟩ : ∃ b, (if isB then ops.b else ops.a)[idx]? = some b :=
      ⟨_, List.getElem?_eq_getElem hlt⟩
    exact ⟨l, b, Or.inl ⟨d, sp, acc, mask, ⟨pc, he⟩, hl⟩, ops, hops, hb'⟩
  · obtain ⟨pc, he⟩ := hi
    obtain ⟨pc', he'⟩ := hc
    rw [he] at he'
    simp at he'
  · obtain ⟨pc, he⟩ := hi
    obtain ⟨pc', he'⟩ := hc
    rw [he] at he'
    simp at he'

/-- **The MMAs' operand reads.** -/
theorem readsFinished (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hcn : CommitNotified L X) : ReadsFinished L X := by
  intro ⟨g, k⟩ isB idx l hfp hex
  rcases hfp with ⟨dst, sp, acc, mask, ⟨pc, he⟩, hl⟩ | ⟨a, src, cta, ⟨pc, he⟩, -, -⟩
  swap
  · exfalso
    have hg := V5.Frame.lt_of_get hX he
    obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he (by simp)
    exact ht.no_tc_cp hg he hσ rfl
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he (by simp)
  obtain ⟨m, s, j, rfl, -, heven, hsp, -⟩ := ht.mma_issue hg he hσ rfl
  -- the byte lies in CTA `g / L.block + idx / 32 / 128` of the pair
  have hsb : L.sharedBase % 128 = 0 := by have := hpre.sharedAlignment; omega
  have hl0 := hl
  rw [hsp] at hl
  obtain ⟨hrow, rfl⟩ := mma_byteLoc L (g / L.block) (g % L.block / 32) s j _ hsb hl
  simp only [stageByte] at hex ⊢
  have hr : idx / 32 / 128 < 2 := by omega
  have hT : g / L.block / 2 * 2 + idx / 32 / 128 =
      g / L.block + (⟨idx / 32 / 128, by omega⟩ : Fin 16).val := by
    show _ = g / L.block + idx / 32 / 128
    omega
  rw [hT] at hex ⊢
  -- the commit after the MMA completed it, and its notification finished before the exit
  obtain ⟨kc, htrack, ⟨hnot, finish, pcx, hft, hfc, hfx, hchain⟩, hdone⟩ :=
    mma_exit_commit hpre hX ht hcn he (r := ⟨idx / 32 / 128, by omega⟩) hr hex
  have hidx : idx < (if isB then TcMma.Operand.b else .a).bytes sp.descriptor := by
    rw [hsp]
    cases isB <;> simp [TcMma.Operand.bytes, TcMma.Operand.rows, TcMma.Operand.extent, mmaSpec,
      mmaDescriptor, TcMma.Kind.k, TcMma.Kind.width] <;> omega
  have hrp := mmaRead_of_done hX hdone ⟨pc, he⟩ hl0 hidx
  have hdp : X.AsyncPresent (g, k) .mmaDone := hdone
  have hnp : X.AsyncPresent (g, kc) (.tcNotify ⟨idx / 32 / 128, by omega⟩) := hnot
  refine ⟨hrp, finish, pcx, hft, hfc, hfx, ?_⟩
  have hdone : CompletedBefore L kernel Prod X (.async (g, k) .mmaDone) (.thread finish, false) :=
    CompletedBefore.of_stage hchain hnp (.inr ⟨rfl, rfl, htrack, hdp, hnp⟩)
  exact CompletedBefore.of_stage hdone hdp (.inr ⟨rfl, rfl, rfl, hrp, hdp⟩)
end InputRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

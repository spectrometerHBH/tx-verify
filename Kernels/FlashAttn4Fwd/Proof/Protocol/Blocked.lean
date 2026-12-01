-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Bars
public import Kernels.FlashAttn4Fwd.Proof.Contracts
public import Kernels.FlashAttn4Fwd.Proof.Interface.Steps
public import Kernels.FlashAttn4Fwd.Proof.Interface.StepsPolls
public import Kernels.FlashAttn4Fwd.Proof.Interface.Thread
public import Kernels.FlashAttn4Fwd.Proof.Protocol.Handoffs
public import Kernels.FlashAttn4Fwd.Proof.Protocol.Lifetime
public import Kernels.FlashAttn4Fwd.Proof.Protocol.Sources
public import Kernels.FlashAttn4Fwd.Proof.Support
public import Kernels.FlashAttn4Fwd.Spec
public import Lemmas.Kernel.Goals
public import Lemmas.Kernel.Obligation
public import Lemmas.Order.ElectOrdinal
public import Lemmas.Protocol.MbarPending
public import Lemmas.Protocol.NotifyBlocker
public import Lemmas.Protocol.PairTmaRing.CommitBound
public import Lemmas.Protocol.PairTmaRing.Waiter
public import Lemmas.Protocol.UnitReachBlocker
public import Lemmas.Protocol.UnitsTrace

public section

/-! # Who blocks a loader lane at a ring empty barrier

A loader lane `g` (any lane of warp 14, not only the elected one) polls its CTA's empty barrier
of a Q stage or KV slot, the partner of full barrier `b`, of the slot `Rings.slot L X c b` of its
pair `c`, as producer `a` (its CTA's rank in the pair). With `K` its successful polls of that
barrier, when the barrier's final phase has the parity of `K + 1` (`loaderBlocked`, from
`PairTmaRing.waiter_short`):

* the pair's MMA lane (`leadOf` of warp 12 of the even CTA) has made fewer than `K` commits to
  its CTA's empty barrier of the slot;
* or a commit has an undelivered target (`Descent.Obl L X .commit`);
* or the elected loader lane of `g`'s CTA has issued the copies of `K + 1` uses on the slot.

Every commit is the MMA lane's multicast over the pair with mask 3 (`TcFacts.commit_spec`), so
it notifies the empty barrier of both CTAs. The barrier has a state once a thread of its pair
has made an event after the start (`ring_state`: warp 0 initialized it, `InitFirst`). The MMA
lane is self-elected (`leadOf_selfElected`: the lane an election returned is the warp's lead
thread; every election names the full mask, a premise `elect_full` discharges). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Flow PTX.Proof AsyncCopy MBarrier PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Rings

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A thread of a launched CTA is a launched thread. -/
theorem lt_threads (hpre : Pre P L mem0) {y : Nat} (h : ctaOf L y < L.grid) : y < L.threads := by
  have hb : 0 < L.block := by rw [hpre.block]; decide
  unfold ctaOf at h
  unfold Launch.threads
  exact (Nat.div_lt_iff_lt_mul hb).mp h

/-- The lead thread of a warp of a launched CTA is launched. -/
theorem leadOf_lt (hpre : Pre P L mem0) {cta w : Nat} (hw : w < 16) (hc : cta < L.grid) :
    leadOf L X cta w < L.threads :=
  lt_threads hpre (by rw [(leadOf_place hpre hw).1]; exact hc)

/-- **The lead thread of a warp is self-elected**: an election it made returned a lane whose
thread made an election of the same instance (`ElectOrd.partner`, a filled need of the
election), which returned the same lane (full masks), so that thread is the warp's lead
thread. -/
theorem leadOf_selfElected (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hfull : ∀ {e : EvId} {pc mask inst l : Nat}, X.Elect e pc mask inst l → mask = 4294967295)
    {cta w : Nat} (hw : w < 16) : SelfElected L X (leadOf L X cta w) := by
  intro j pc mask inst leader he
  have hmask := hfull he
  subst hmask
  have hb := hpre.block
  obtain ⟨hy, -, hlm⟩ := hX.elect.1 _ _ _ _ _ he
  have hl32 : leader < 32 := hlm.1
  generalize hyd : leadOf L X cta w = y at he hy ⊢
  have hht : y - laneOf L y + leader < L.threads := by
    unfold laneOf Launch.threads at *
    rw [hb] at *
    omega
  have hsw : SameWarp L y (y - laneOf L y + leader) := by
    refine ⟨⟨hy, hht, ?_⟩, ?_⟩ <;> unfold laneOf <;> rw [hb] <;> omega
  have hlh : laneOf L (y - laneOf L y + leader) = leader := by
    unfold laneOf
    rw [hb]
    omega
  obtain ⟨x, pc0, pc', m0, m', inst', l0, l', -, hx⟩ :=
    ElectOrd.partner hX hsw he (by rw [hlh]; exact hlm)
  have hm' := hfull hx
  subst hm'
  have hll : leader = l' := hX.elect.2.2 _ _ _ _ _ _ _ _ _ he hx hsw
  have hl' : l' = laneOf L (y - laneOf L y + leader) := by rw [hlh]; exact hll.symm
  have hlead : LeadAt L X (y - laneOf L y + leader) (x + 1) :=
    ⟨x, Nat.lt_succ_self _, pc', inst', hl' ▸ hx⟩
  have heq := leadOf_eq hX hht hlead
  obtain ⟨hc0, hw0⟩ := leadOf_place (X := X) hpre (cta := cta) hw
  rw [hyd] at hc0 hw0
  obtain ⟨⟨-, -, hc⟩, hwp⟩ := hsw
  have hch : ctaOf L (y - laneOf L y + leader) = cta := by rw [← hc0]; exact hc.symm
  have hwh : warpOf L (y - laneOf L y + leader) = w := by rw [← hw0]; exact hwp.symm
  rw [hch, hwh, hyd] at heq
  rw [heq, hlh]

/-- **A ring barrier has a state** once a thread of its pair has made an event after the
start. -/
theorem ring_state (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hc : ClusterFacts L X) (hi : InitFacts L X) {b : FBar} {cta : Nat}
    (hni : NoInval (X.objects (b.loc L cta))) {g j : Nat} {ev : Event}
    (he : X.get (g, j) = some ev) (hk : ¬ PreKind ev.kind) (hub : ∀ f, ev.kind ≠ .ub f)
    (hcl : ctaOf L g / 2 = cta / 2) :
    ∃ before, stateBefore (X.objects (b.loc L cta)) (X.objects (b.loc L cta)).length =
      some before := by
  obtain ⟨⟨h, k⟩, pc, n, hget⟩ := InitFirst.init_exists hpre hX hc hi b he hk hub hcl
  have hact : objectAction X X.async (b.loc L cta) (.thread (h, k)) = some (.init n) := by
    simp [objectAction, hget]
  obtain ⟨r, hr, hid⟩ := (hX.tma.2.2.1 _).2.2 _ _ hact
  have hra := ((hX.tma.2.2.1 _).2.1 r hr).1
  rw [hid, hact, Option.some.injEq] at hra
  obtain ⟨-, -, rfl⟩ := InitFirst.init_of_site hc (V5.Frame.lt_of_get hX hget) hget
  exact stateBefore_length_some (X.objects_checked hX _) hni hr hra.symm
    (InitFirst.count_valid b)

/-- The slot of `g`'s pair: its producer of rank `ctaOf g % 2` is the lead loader thread of
`g`'s CTA, and that rank's empty barrier is `g`'s CTA's. -/
theorem slot_rank {b : FBar} (g : Nat) :
    (slot L X (ctaOf L g / 2) b).prod ⟨ctaOf L g % 2, Nat.mod_lt _ (by decide)⟩ =
        leadOf L X (ctaOf L g) 14 ∧
      (slot L X (ctaOf L g / 2) b).empty ⟨ctaOf L g % 2, Nat.mod_lt _ (by decide)⟩ =
        b.partner.loc L (ctaOf L g) := by
  have h : 2 * (ctaOf L g / 2) + ctaOf L g % 2 = ctaOf L g := by omega
  refine ⟨?_, ?_⟩ <;> simp [slot, h]

/-- **The commits notify both CTAs' empty barriers**: a commit of the slot's consumer to its
CTA's empty barrier targets the empty barrier of rank `a`. -/
theorem commit_target (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (htc : TcFacts L X) {b : FBar} {c : Nat} (a : Fin 2) {j pc : Nat} {sp : TcCommit.Spec}
    (he : X.get ((slot L X c b).cons 0, j) = some ⟨pc, .tc (.commit sp)⟩)
    (hm : sp.mbar = (slot L X c b).empty 0) :
    TcCommit.target sp (PairTmaRing.rankOf a) = some ((slot L X c b).empty a) := by
  have hcons : ctaOf L (leadOf L X (2 * c) 12) = 2 * c := (leadOf_place hpre (by decide)).1
  obtain ⟨-, -, b', -, rfl⟩ := htc.commit_spec (V5.Frame.lt_of_get hX he) he
  simp only [slot, FBar.loc, Loc.mk.injEq] at hm ⊢
  rw [hcons] at hm ⊢
  obtain ⟨-, -, hoff⟩ := hm
  obtain ⟨a, ha⟩ := a
  simp only [TcCommit.target, PairTmaRing.rankOf]
  rw [hoff]
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> simp

/-- **Who blocks a loader lane at a ring empty barrier.** A thread `g` whose CTA's empty barrier
partnered with full barrier `b` ends in a phase of the parity of `K + 1`, `K` its successful polls
of that barrier: the pair's MMA lane made fewer than `K` commits to its CTA's empty barrier of
the slot, or a commit has an undelivered target, or the lead loader thread of `g`'s CTA issued
the copies of `K + 1` uses on the slot. -/
@[expose] def LoaderBlocked (L : Launch) (X : Execution) : Prop :=
  ∀ {b : FBar} {g : Nat} {before : State}, b.isFull → g < L.threads →
    stateBefore (X.objects (b.partner.loc L (ctaOf L g)))
      (X.objects (b.partner.loc L (ctaOf L g))).length = some before →
    before.phase % 2 = (okPolls (b.partner.loc L (ctaOf L g)) (X.tr g) + 1) % 2 →
    (X.tr (leadOf L X (pairBase L g) 12)).countP
        (commitsTo (b.partner.loc L (pairBase L g))) + 1 ≤
        okPolls (b.partner.loc L (ctaOf L g)) (X.tr g) ∨
      Descent.Obl L X .commit ∨
      b.copies * (okPolls (b.partner.loc L (ctaOf L g)) (X.tr g) + 1) ≤
        (X.tr (leadOf L X (ctaOf L g) 14)).countP (issuesTo (b.loc L (pairBase L g)))

theorem loaderBlocked (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : RingFacts L X) (htm : TmemFacts L X) (hinit : RingInit L X) (htc : TcFacts L X) :
    LoaderBlocked L X := by
  intro b g before hb hg hstate hpar
  have H := hyp hpre hX ht htm hinit hb (ctaOf L g / 2)
  obtain ⟨hprod, hempty⟩ := slot_rank (X := X) (b := b) g
  rw [← hempty] at hstate hpar
  rcases PairTmaRing.waiter_short hX H hstate hpar
      (fun he hm => commit_target hpre hX htc _ he hm) with h | h | h
  · left
    rw [← hempty]
    exact h
  · exact .inr (.inl h)
  · right; right
    rw [← hempty, ← hprod]
    exact h

end Rings

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # Who blocks the MMA warp at a Q-full or KV-full poll

A slot of the Q or KV ring of pair `c` is the pair TMA ring slot `Rings.slot L X c b` (`b` its
full barrier). Its consumer is the elected lane of the even CTA's MMA warp, and its producers
are the elected loader lanes of both CTAs (`Rings.leadOf`). Every lane of the MMA warp polls the
full barrier, so a waiting lane need not be the consumer. Its blocker is stated through the
consumer's commits:

* `MmaRingBlocked`: when the full barrier's final phase has the parity of a number `n` at least
  the consumer's commits to the slot, the leader CTA's loader lane has made at most `n` arrivals
  on the barrier, or a loader lane of the pair has issued fewer than `n + 1` uses' copies on it,
  or a tensor copy has not completed (`PairTmaRing.full_blocked_of_commits`).
* `leadOf_selfElected`: each election a warp's lead thread made returned its lane, since all
  of the kernel's elections name the full mask (`ElectOk.deterministic`). When no thread of the
  warp is elected, its lane 0 made no election.
* `full_state`: the full barrier has a final state once a thread of the pair has made an event
  after the cluster start (its initialization precedes the start, `InitFirst.init_exists`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Flow PTX.Proof AsyncCopy MBarrier PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace MmaRing

open Rings

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The lead thread of a warp of a launched CTA is a launched thread. -/
theorem leadOf_lt (hpre : Pre P L mem0) {cta w : Nat} (hc : cta < L.grid) (hw : w < 16) :
    leadOf L X cta w < L.threads := by
  unfold leadOf
  split
  · rename_i h
    exact h.choose_spec.1
  · have hb := hpre.block
    simp only [Launch.threads, hb] at ⊢
    nlinarith

/-- **A warp's lead thread is self-elected**: every election it made returned its lane. -/
theorem leadOf_selfElected (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    {cta w : Nat} (hw : w < 16) : SelfElected L X (leadOf L X cta w) := by
  intro j pc mask inst leader he
  have hy : leadOf L X cta w < L.threads := (hX.elect.1 _ _ _ _ _ he).1
  have hself : SameWarp L (leadOf L X cta w) (leadOf L X cta w) := ⟨⟨hy, hy, rfl⟩, rfl⟩
  by_cases hex : ∃ g, g < L.threads ∧ ctaOf L g = cta ∧ warpOf L g = w ∧ ∃ k, LeadAt L X g k
  · have hg : leadOf L X cta w = hex.choose := by simp only [leadOf, hex, dite_true]
    obtain ⟨-, -, -, k, j', -, pc', inst', hel⟩ := hex.choose_spec
    rw [← hg] at hel
    have hm := elect_full hX he
    subst hm
    exact hX.elect.deterministic he hel hself
  · -- the leader lane made an election of the same instance (`ElectOrd.partner`), which
    -- returned the same lane, so it is an elected thread of the warp
    have hb := hpre.block
    obtain ⟨-, -, hm⟩ := hX.elect.1 _ _ _ _ _ he
    have hl32 : leader < 32 := hm.1
    generalize hyd : leadOf L X cta w = y at he hy hself ⊢
    have hht : y - laneOf L y + leader < L.threads := by
      unfold laneOf Launch.threads at *
      rw [hb] at *
      omega
    have hsw : SameWarp L y (y - laneOf L y + leader) := by
      refine ⟨⟨hy, hht, ?_⟩, ?_⟩ <;> unfold laneOf <;> rw [hb] <;> omega
    have hlh : laneOf L (y - laneOf L y + leader) = leader := by
      unfold laneOf
      rw [hb]
      omega
    obtain ⟨x, pc0, pc', m0, m', inst', l0, l', h0, hx⟩ :=
      ElectOrd.partner hX hsw he (by rw [hlh]; exact hm)
    have h1 : X.get (y, j) = some ⟨pc0, .elect m0 inst' l0⟩ := h0
    have h2 : X.get (y, j) = some ⟨pc, .elect mask inst leader⟩ := he
    rw [h2] at h1
    simp only [Option.some.injEq, Event.mk.injEq, Kind.elect.injEq] at h1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
    obtain ⟨-, -, rfl, -⟩ := hX.elect.2.1 _ _ _ _ _ _ _ _ _ h0 hx hsw
    obtain ⟨hc, hwp⟩ := leadOf_place (X := X) (cta := cta) hpre hw
    rw [hyd] at hc hwp
    obtain ⟨⟨-, -, hct⟩, hwh⟩ := hsw
    refine absurd ⟨_, hht, ?_, ?_, x + 1, x, by omega, pc', inst, ?_⟩ hex
    · rw [← hc]; exact hct.symm
    · rw [← hwp]; exact hwh.symm
    · rw [hlh, ← elect_full hX hx]; exact hx

/-- **A ring full barrier has a final state** once a thread of its pair has made an event after
the cluster start. -/
theorem full_state (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hc : ClusterFacts L X) (hi : InitFacts L X) (htm : TmemFacts L X) (ht : RingFacts L X)
    {b : FBar} (hb : b.isFull) {c g j : Nat} {ev : Event} (he : X.get (g, j) = some ev)
    (hk : ¬ PreKind ev.kind) (hub : ∀ f, ev.kind ≠ .ub f) (hcl : ctaOf L g / 2 = c) :
    ∃ before, stateBefore (X.objects (b.loc L (2 * c))) (X.objects (b.loc L (2 * c))).length =
      some before := by
  obtain ⟨e, pc, n, hinit⟩ := InitFirst.init_exists hpre hX hc hi b (cta := 2 * c) he hk hub
    (by omega)
  have hact : objectAction X X.async (b.loc L (2 * c)) (Ref.thread e) = some (.init n) := by
    simp [objectAction, hinit]
  obtain ⟨r, hr, -⟩ := (hX.tma.2.2.1 (b.loc L (2 * c))).2.2 (Ref.thread e) _ hact
  obtain ⟨r0, h0, ha0, hf0, -⟩ :=
    InitFirst.ringInit hpre hX hc htm hi ht (2 * c) b (isFull_ring hb) r hr
  have hni : NoInval (X.objects (b.loc L (2 * c))) :=
    objects_noInval hX.tma.2.2.1 (fun _ _ ⟨_, h⟩ => htm.no_inval h) _
  have hpos : 0 < (X.objects (b.loc L (2 * c))).length := List.length_pos_of_mem hr
  obtain ⟨s, hs, -⟩ := ObjectInit.checked_expected_after_init (X.objects_checked hX _) hni h0 ha0
    hf0 hpos (le_refl _)
  exact ⟨s, hs⟩

/-- **Who blocks the MMA warp's ring full polls.** When the full barrier `b` of pair `c` ends in
a phase of the parity of a number `n` at least the elected MMA lane's commits to the partner
empty barrier, the leader CTA's elected loader lane has made at most `n` arrivals on `b`, or the
elected loader lane of a CTA of the pair has issued fewer than `n + 1` uses' copies on `b`, or a
tensor copy has not completed. -/
@[expose] def MmaRingBlocked (L : Launch) (X : Execution) : Prop :=
  ∀ c (b : FBar), b.isFull → ∀ {before : State} {n : Nat},
    stateBefore (X.objects (b.loc L (2 * c))) (X.objects (b.loc L (2 * c))).length =
      some before →
    (X.tr (leadOf L X (2 * c) 12)).countP (commitsTo (b.partner.loc L (2 * c))) ≤ n →
    before.phase % 2 = n % 2 →
    arrivals (b.loc L (2 * c)) (X.tr (leadOf L X (2 * c) 14)) ≤ n ∨
      (∃ a : Fin 2, (X.tr (leadOf L X (2 * c + a.val) 14)).countP
        (issuesTo (b.loc L (2 * c))) < b.copies * (n + 1)) ∨
      Descent.Obl L X .tensor

theorem mmaRingBlocked (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : RingFacts L X) (htm : TmemFacts L X) (hinit : RingInit L X) : MmaRingBlocked L X :=
  fun c _ hb _ _ hst hC hpar =>
    PairTmaRing.full_blocked_of_commits hX (hyp hpre hX ht htm hinit hb c) 0 hst hC hpar

end MmaRing

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # Who blocks the MMA warp at a P-ready poll

Stage `st`'s P-ready object of the pair led by CTA `c` (`pReadyBar`) is a unit object of its 512
producers (`pObj`), whose arrivals the MMA warp's polls enable (`pReadyReach`, from the routes'
context `RouteCtx`). So when its final phase has the parity of an MMA thread's next poll, the
phase is the thread's successful polls of it, and some producer (`pThread`: a softmax thread of
the stage or a correction thread, of either CTA of the pair) has made no more arrivals on it than
that phase (`pReady_blocked`, by `MbarRing.Unit.Obj.reach_short`, when no record faults).

`pThread_spec` places each producer: a launched thread of the pair, of the stage's softmax warps
or of the correction warps. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Flow PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
open AsyncCopy MBarrier

noncomputable section

namespace Score

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {K : Kernel}
  {A : List Assumption}

/-- A P-ready producer is a launched thread of the pair: a softmax thread of the stage or a
correction thread. -/
theorem pThread_spec (hpre : Pre P L mem0) {c st : Nat} (hc : leadCta c = c) (hcg : c < L.grid)
    (hst : st < 2) (a : Fin 512) :
    pThread L c st a < L.threads ∧ leadCta (ctaOf L (pThread L c st a)) = c ∧
      ((warpOf L (pThread L c st a) < 8 ∧ warpOf L (pThread L c st a) / 4 = st) ∨
        (8 ≤ warpOf L (pThread L c st a) ∧ warpOf L (pThread L c st a) < 12)) := by
  have hb := hpre.block
  have hgr := hpre.grid
  have ha := a.isLt
  unfold leadCta at hc ⊢
  unfold pThread ctaOf warpOf
  simp only [Launch.threads]
  rw [hb] at ⊢
  split_ifs with h
  · exact ⟨by omega, by omega, .inl ⟨by omega, by omega⟩⟩
  · exact ⟨by omega, by omega, .inr ⟨by omega, by omega⟩⟩

/-- **The P-ready blocker.** When the final phase of stage `st`'s P-ready object of the pair led
by `c` has the parity of an MMA thread's next poll, the phase is the thread's successful polls of
it, and some producer has made no more arrivals on it than the phase. -/
theorem pReady_blocked (H : RouteCtx P L mem0 K A X) {c st h : Nat} (hc : leadCta c = c)
    (hst : st < 2) (hh : mmaIn L c h) (hff : ∀ r ∈ X.objects (pReadyBar L c st), r.fault = none)
    {before : State}
    (hb : stateBefore (X.objects (pReadyBar L c st)) (X.objects (pReadyBar L c st)).length =
      some before)
    (hpar : before.phase % 2 = okPolls (pReadyBar L c st) (X.tr h) % 2) :
    before.phase = okPolls (pReadyBar L c st) (X.tr h) ∧
      ∃ a, arrivals (pReadyBar L c st) (X.tr (pThread L c st a)) ≤ before.phase := by
  have O := pObj H.pre H.cons H.pf H.tm H.pinit hc hst
  obtain ⟨h1, h2⟩ := O.reach_short H.cons (pReadyReach H c st hc hst h hh) hff hb
    (Nat.zero_le _) (by simpa using hpar)
  exact ⟨by simpa using h1, h2⟩

end Score

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # Who blocks the MMA warp at a second P-ready poll

Stage `st`'s second P-ready object of the pair led by CTA `c` (`pReady2Bar`) is a unit object of
its 8 producers (`p2Obj`: producer `a` is the thread of warp `a` that arrives on it, or the warp's
first thread when none does), whose arrivals the MMA warp's polls enable (`p2Reach`). So when its
final phase has the parity of an MMA thread's next poll, the phase is the thread's successful
polls of it, and some producer has made no more arrivals on it than that phase
(`MbarRing.Unit.Obj.reach_short`, when no record faults).

That producer's warp has a thread every election of which returned its own lane (`SelfElected`)
with no more arrivals (`p2_blocked`). All elections use the full mask, so the elections of one warp
return one lane (DEP-WARP-ELECT, `ElectOk.deterministic`), and a thread that went on as the leader
of one of them is the leader of all of them (`selfElected_of_elect`):

* when a thread of the warp arrives, it is the producer, and it arrived after an election that
  returned its lane (`P2Facts.p2_arrive`);
* otherwise no thread of the warp has an arrival on the object; the warp's leader lane, when the
  warp made an election (`ElectOk` names a participant at the leader's lane), and the producer
  else (it made no election), is such a thread. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Flow PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
open AsyncCopy MBarrier

noncomputable section

namespace Score

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {K : Kernel}
  {A : List Assumption}

/-- **A thread that went on as the leader of an election is the leader of all its elections.** -/
theorem selfElected_of_elect (H : RouteCtx P L mem0 K A X) {y j pc mask inst : Nat}
    (he : X.Elect (y, j) pc mask inst (laneOf L y)) : SelfElected L X y := by
  intro j' pc' mask' inst' leader he'
  have hm := H.efull he
  have hm' := H.efull he'
  subst hm hm'
  have hy := (H.cons.elect.1 _ _ _ _ _ he).1
  exact H.cons.elect.deterministic he' he ⟨⟨hy, hy, rfl⟩, rfl⟩

/-- **The second P-ready blocker.** When the final phase of stage `st`'s second P-ready object of
the pair led by `c` has the parity of an MMA thread's next poll, the phase is the thread's
successful polls of it, and a softmax thread of the stage in the pair, every election of which
returned its own lane, has made no more arrivals on it than the phase. -/
theorem p2_blocked (H : RouteCtx P L mem0 K A X) {c st h : Nat} (hc : leadCta c = c)
    (hcg : c < L.grid) (hst : st < 2) (hh : mmaIn L c h)
    (hff : ∀ r ∈ X.objects (pReady2Bar L c st), r.fault = none) {before : State}
    (hb : stateBefore (X.objects (pReady2Bar L c st)) (X.objects (pReady2Bar L c st)).length =
      some before)
    (hpar : before.phase % 2 = okPolls (pReady2Bar L c st) (X.tr h) % 2) :
    before.phase = okPolls (pReady2Bar L c st) (X.tr h) ∧
      ∃ y, y < L.threads ∧ leadCta (ctaOf L y) = c ∧ warpOf L y < 8 ∧ warpOf L y / 4 = st ∧
        SelfElected L X y ∧ arrivals (pReady2Bar L c st) (X.tr y) ≤ before.phase := by
  have O := p2Obj H.pre H.cons H.p2 H.tm H.p2init hc hst
  obtain ⟨h1, a, ha⟩ := O.reach_short H.cons (p2Reach H c st hc hst h hh) hff hb
    (Nat.zero_le _) (by simpa using hpar)
  refine ⟨by simpa using h1, ?_⟩
  have hbl := H.pre.block
  have hwarp : ∀ y, InP2Warp L c st a y →
      leadCta (ctaOf L y) = c ∧ warpOf L y < 8 ∧ warpOf L y / 4 = st := by
    rintro y ⟨-, hcy, hwy⟩
    have := a.isLt
    unfold leadCta at hc ⊢
    rw [hcy, hwy]
    omega
  by_cases hA : ∃ g, InP2Warp L c st a g ∧ P2Arrives L X c st g
  · obtain ⟨g, hin, harr⟩ := hA
    have hgp := p2Prod_eq H.cons H.p2 hst hin harr
    obtain ⟨k, pc, tx, cnt, rel, sc, hk⟩ := harr
    obtain ⟨-, -, -, -, -, -, -, -, -, e, pce, inst, -, he⟩ := H.p2.p2_arrive hin.1 hst hk
    obtain ⟨h1, h2, h3⟩ := hwarp g hin
    refine ⟨g, hin.1, h1, h2, h3, selfElected_of_elect H he, ?_⟩
    rw [hgp]
    exact ha
  · -- no thread of the warp arrives on the object
    have hz : ∀ y, InP2Warp L c st a y → arrivals (pReady2Bar L c st) (X.tr y) = 0 := by
      intro y hy
      unfold arrivals
      refine List.countP_eq_zero.mpr fun e he hp => ?_
      obtain ⟨k, hk, hke⟩ := List.getElem_of_mem he
      obtain ⟨pc, kind⟩ := e
      cases kind with
      | arrive m' tx cnt rel sc =>
        have hm : m' = pReady2Bar L c st := by simpa [arrivesOn, sourceArrive] using hp
        subst hm
        exact hA ⟨y, hy, k, pc, tx, cnt, rel, sc, by
          show (X.tr y)[k]? = _
          rw [List.getElem?_eq_getElem hk, hke]⟩
      | _ => simp [arrivesOn, sourceArrive] at hp
    by_cases hE : ∃ y0 j pc mask inst l, InP2Warp L c st a y0 ∧ X.Elect (y0, j) pc mask inst l
    · obtain ⟨y0, j, pc, mask, inst, l, hin, he⟩ := hE
      -- the leader lane made an election of the same instance (`ElectOrd.partner`), which
      -- returned the same lane
      obtain ⟨hy0, -, hmem⟩ := H.cons.elect.1 _ _ _ _ _ he
      have hl32 : l < 32 := hmem.1
      have hy : y0 - laneOf L y0 + l < L.threads := by
        unfold laneOf Launch.threads at *
        rw [hbl] at *
        omega
      have hsw : SameWarp L y0 (y0 - laneOf L y0 + l) := by
        refine ⟨⟨hy0, hy, ?_⟩, ?_⟩ <;> unfold laneOf <;> rw [hbl] <;> omega
      have hly : laneOf L (y0 - laneOf L y0 + l) = l := by
        unfold laneOf
        rw [hbl]
        omega
      obtain ⟨j', pc0, pc', m0, m', inst', l0, l', h0, he'⟩ :=
        ElectOrd.partner H.cons hsw he (by rw [hly]; exact hmem)
      have h1 : X.get (y0, j) = some ⟨pc0, .elect m0 inst' l0⟩ := h0
      have h2 : X.get (y0, j) = some ⟨pc, .elect mask inst l⟩ := he
      rw [h2] at h1
      simp only [Option.some.injEq, Event.mk.injEq, Kind.elect.injEq] at h1
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
      obtain ⟨-, -, rfl, -⟩ := H.cons.elect.2.1 _ _ _ _ _ _ _ _ _ h0 he' hsw
      generalize y0 - laneOf L y0 + l = y at hy hsw hly he'
      have hin' : InP2Warp L c st a y := by
        obtain ⟨⟨-, -, hct⟩, hwp⟩ := hsw
        have e1 : ctaOf L y0 = ctaOf L y := hct
        have e2 : warpOf L y0 = warpOf L y := hwp
        exact ⟨hy, e1 ▸ hin.2.1, e2 ▸ hin.2.2⟩
      rw [← hly] at he'
      obtain ⟨h1, h2, h3⟩ := hwarp y hin'
      exact ⟨y, hy, h1, h2, h3, selfElected_of_elect H he', by rw [hz y hin']; omega⟩
    · have hin : InP2Warp L c st a (p2Prod L X c st a) := by
        obtain ⟨hcy, hwy⟩ := p2Prod_spec (X := X) H.pre (c := c) hst a
        refine ⟨?_, hcy, hwy⟩
        have := a.isLt
        have hgr := H.pre.grid
        unfold leadCta at hc
        unfold p2Prod
        rw [dite_eq_right_of_eq_false (eq_false hA)]
        simp only [Launch.threads]
        rw [hbl]
        omega
      obtain ⟨h1, h2, h3⟩ := hwarp _ hin
      exact ⟨_, hin.1, h1, h2, h3,
        fun j pc mask inst leader he => absurd ⟨_, j, pc, mask, inst, leader, hin, he⟩ hE,
        by rw [hz _ hin]; omega⟩

end Score

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # Who blocks a softmax thread at its credit poll, by trace counts

`CreditBlocked` (`creditBlocked`) counts a correction thread's credit arrivals in the credit
barrier's history (`MbarRing.Unit.unitsOf`). When no record of the history faults, these are the
thread's arrival events on the barrier (`MbarRing.Unit.unitsOf_eq_arrivals`). So a softmax thread
of stage `st` whose credit barrier ends in a phase of the parity its next poll does not find has
a correction thread of its CTA with one credit arrival on the stage fewer than its own successful
polls of the barrier (`credit_short`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Stats

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {K : Kernel}
  {A : List Assumption}

/-- **A correction thread is one credit arrival short of a blocked softmax thread's successful
polls.** -/
theorem credit_short (hpre : Pre P L mem0) (hX : Consistent L K A mem0 X) (ht : StatsFacts L X)
    (htm : TmemFacts L X) (hinit : StatsInit L X) (hsoft : SoftArrives L X)
    (hspin : ∀ w pc m q acq sc, X.get w = some ⟨pc, .wait m q true acq sc⟩ →
      ∃ exit, K.CanonicalSpin pc exit)
    {c st h : Nat} (hst : st < 2) (hh : softIn L c st h)
    (hf : ∀ r ∈ X.objects (statsBar L c st), r.fault = none) {before : MBarrier.State}
    (hs : MBarrier.stateBefore (X.objects (statsBar L c st)) (X.objects (statsBar L c st)).length =
      some before)
    (hpar : before.phase % 2 = (okPolls (statsBar L c st) (X.tr h) + 1) % 2) :
    ∃ a, arrivals (statsBar L c st) (X.tr (corrThread L c a)) + 1 =
      okPolls (statsBar L c st) (X.tr h) := by
  obtain ⟨h1, a, ha⟩ := creditBlocked hpre hX ht htm hinit hsoft hspin c st h hst hh hs hpar
  rw [MbarRing.Unit.unitsOf_eq_arrivals hX hf] at ha
  exact ⟨a, by omega⟩

end Stats

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # Who blocks a correction thread at its staging-free poll, by trace counts

`StoreBlocked` (`storeBlocked`) counts a store lane's free arrivals in the free barrier's history
(`MbarRing.Unit.unitsOf`). When no record of the history faults, these are the lane's arrival
events on the barrier (`MbarRing.Unit.unitsOf_eq_arrivals`). So a correction thread whose stage's
free barrier ends in a phase of the parity its next poll does not find has a store lane of its CTA
with one free arrival on the stage fewer than its own successful polls of the barrier
(`free_short`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Output

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {K : Kernel}
  {A : List Assumption}

/-- **A store lane is one free arrival short of a blocked correction thread's successful
polls.** -/
theorem free_short (hpre : Pre P L mem0) (hX : Consistent L K A mem0 X) (ht : OutputFacts L X)
    (htm : TmemFacts L X) (hinit : OutputInit L X)
    (hspin : ∀ w pc m q acq sc, X.get w = some ⟨pc, .wait m q true acq sc⟩ →
      ∃ exit, K.CanonicalSpin pc exit)
    {c st h : Nat} (hst : st < 2) (hh : Stats.corrIn L c h)
    (hf : ∀ r ∈ X.objects (freeBar L c st), r.fault = none) {before : MBarrier.State}
    (hs : MBarrier.stateBefore (X.objects (freeBar L c st)) (X.objects (freeBar L c st)).length =
      some before)
    (hpar : before.phase % 2 = (okPolls (freeBar L c st) (X.tr h) + 1) % 2) :
    ∃ b, arrivals (freeBar L c st) (X.tr (storeThread L c b)) + 1 =
      okPolls (freeBar L c st) (X.tr h) := by
  obtain ⟨h1, b, hb⟩ := (storeBlocked hpre hX ht htm hinit hspin c st hst).2 h hh hs hpar
  rw [MbarRing.Unit.unitsOf_eq_arrivals hX hf] at hb
  exact ⟨b, by omega⟩

end Output

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # Who blocks a softmax thread at its S-full wait

Stage `st`'s S-full object of CTA `c` (count 1) is completed by the notifications of the commits
of one lane of warp 12 of `c`'s pair leader, multicast over the pair, and polled by the softmax
threads of stage `st` of `c` with the parity of their earlier successful polls.

* **The committing lane** (`selfElected_lane`): warp 12 of a launched CTA has a lane `y` every
  election of which returned its own lane, and every lane of the warp whose full-mask election
  returned its own lane is `y`. If some lane of the warp made an election, `y` is the lane of its
  leader (all elections of a warp with one mask return one leader, `ElectOk`); otherwise any lane
  is such a lane, and no lane of the warp made an election.
* **A commit object blocker** (`full_blocked`): an object of a family completed by commits alone
  (the S-full and O-full objects), each commit the elected lane's of warp 12 of the pair leader
  naming the stage's object of its own CTA (`TcFacts.commit_spec`: mask 3 over the pair, so each
  such commit targets the object), is a commit object of that lane
  (`MbarRing.Notify.Obj.of_commits`). With the enabling paths of its reuse as a thread `h` polls
  it and fault-free records, when its final phase has the parity of `h`'s successful polls, the
  phase is at most those polls, and the lane made no more commits to the stage's object of its
  own CTA than the phase number, or some commit's notification is undelivered
  (`MbarRing.Notify.Obj.blocker`).
* **The S-full objects** (`sFull_blocked`): the premises from `SFullFacts`, `SFullInit` and
  `SFullReach` (the context of the routes, `RouteCtx`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Flow PTX.Proof MBarrier PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Score

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {K : Kernel}
  {A : List Assumption}

/-- **The committing lane of warp 12 of a launched CTA**: a lane every election of which returned
its own lane, which is every lane of the warp whose full-mask election returned its own lane. -/
theorem selfElected_lane (hpre : Pre P L mem0) (hX : Consistent L K A mem0 X)
    (hfull : ∀ {e : EvId} {pc mask inst l : Nat}, X.Elect e pc mask inst l → mask = fullMask)
    {c : Nat} (hc : c < L.grid) :
    ∃ y, y < L.threads ∧ warpOf L y = 12 ∧ ctaOf L y = c ∧ SelfElected L X y ∧
      ∀ g k, g < L.threads → warpOf L g = 12 → ctaOf L g = c → LeadAt L X g k → g = y := by
  have hb := hpre.block
  by_cases hE : ∃ (e : EvId) (pc mask inst l : Nat), X.Elect e pc mask inst l ∧
      warpOf L e.1 = 12 ∧ ctaOf L e.1 = c
  · -- the warp's elections all return one leader lane `l` (`ElectOk`, full masks)
    obtain ⟨e, pc, mask, inst, l, he, hw, hce⟩ := hE
    obtain ⟨he1, -, hl, -⟩ := hX.elect.1 e pc mask inst l he
    have hsw : ∀ g, g < L.threads → warpOf L g = 12 → ctaOf L g = c → SameWarp L e.1 g :=
      fun g hg hwg hcg => ⟨⟨he1, hg, by unfold ctaOf at hce hcg; omega⟩,
        by unfold warpOf at hw hwg; omega⟩
    have hy : c * L.block + 384 + l < L.threads := by
      unfold Launch.threads; rw [hb]; omega
    have hwy : warpOf L (c * L.block + 384 + l) = 12 := by unfold warpOf; rw [hb]; omega
    have hcy : ctaOf L (c * L.block + 384 + l) = c := by unfold ctaOf; rw [hb]; omega
    have hly : laneOf L (c * L.block + 384 + l) = l := by unfold laneOf; rw [hb]; omega
    have hm := hfull he
    subst hm
    refine ⟨_, hy, hwy, hcy, fun j' pc' mask' inst' l' he' => ?_,
      fun g k hg hwg hcg hlead => ?_⟩
    · rw [hfull he'] at he'
      rw [← hX.elect.2.2 _ _ _ _ _ _ _ _ _ he he' (hsw _ hy hwy hcy), hly]
    · obtain ⟨j0, -, pc0, inst0, hg0⟩ := hlead
      have hll := hX.elect.2.2 _ _ _ _ _ _ _ _ _ he hg0 (hsw g hg hwg hcg)
      have hlg : laneOf L g = l := hll.symm
      unfold laneOf at hlg
      unfold warpOf at hwg
      unfold ctaOf at hcg
      rw [hb] at hlg hwg hcg ⊢
      omega
  · push Not at hE
    have hy : c * L.block + 384 < L.threads := by
      unfold Launch.threads; rw [hb]; omega
    have hwy : warpOf L (c * L.block + 384) = 12 := by unfold warpOf; rw [hb]; omega
    have hcy : ctaOf L (c * L.block + 384) = c := by unfold ctaOf; rw [hb]; omega
    refine ⟨_, hy, hwy, hcy, fun j pc mask inst l he => absurd hcy (hE _ pc mask inst l he hwy),
      fun g k _ hwg hcg hlead => ?_⟩
    obtain ⟨j0, -, pc0, inst0, hg0⟩ := hlead
    exact absurd hcg (hE (g, j0) _ _ _ _ hg0 hwg)

/-- **Who blocks a thread at a poll of an object completed by commits.** -/
theorem full_blocked (hpre : Pre P L mem0) (hX : Consistent L K A mem0 X) (htm : TmemFacts L X)
    (htc : TcFacts L X)
    (hfull : ∀ {e : EvId} {pc mask inst l : Nat}, X.Elect e pc mask inst l → mask = fullMask)
    {bar : Nat → Nat → Loc} (hbar : ∀ c c' st, bar c st = ⟨.shared, c, (bar c' st).addr⟩)
    {c st h : Nat} (hc : c < L.grid) (hinit : PairTmaRing.InitFirst X (bar c st) 1)
    (harr : ∀ {g i pc tx cnt : Nat} {rel : Bool} {sc : MbarScope},
      X.get (g, i) ≠ some ⟨pc, .arrive (bar c st) tx cnt rel sc⟩)
    (hten : ∀ {i : EvId} {pc a : Nat} {sp : TensorCopy.Spec},
      X.get i = some ⟨pc, .tensorIssue a sp⟩ → sp.mbar ≠ bar c st)
    (hpoll : ∀ {g k pc p : Nat} {acq : Bool} {sc : MbarScope},
      X.get (g, k) = some ⟨pc, .wait (bar c st) p true acq sc⟩ →
        p % 2 = okPolls (bar c st) ((X.tr g).take k) % 2)
    (hcom : ∀ {g k pc : Nat} {sp : TcCommit.Spec} {r : Fin 16}, g < L.threads →
      X.get (g, k) = some ⟨pc, .tc (.commit sp)⟩ → TcCommit.target sp r = some (bar c st) →
        warpOf L g = 12 ∧ leadCta c = ctaOf L g ∧ LeadAt L X g k ∧
          sp.mbar = bar (ctaOf L g) st)
    (hR : ∀ (y : EvId) (rank : Fin 16), (∃ r ∈ X.objects (bar c st),
        r.id = .async y (.tcNotify rank) ∧ r.fault = none) →
      ∀ j < ((X.tr y.1).take y.2).countP (commitsTo (bar (ctaOf L y.1) st)),
        Relation.TransGen (DepStep L K X)
          (.thread (h, MbarRing.Poll.nth X (bar c st) h j), true)
          (.async y (.tcNotify rank), false))
    (hff : ∀ r ∈ X.objects (bar c st), r.fault = none) {before : State}
    (hs : stateBefore (X.objects (bar c st)) (X.objects (bar c st)).length = some before)
    (hpar : before.phase % 2 = okPolls (bar c st) (X.tr h) % 2) :
    before.phase ≤ okPolls (bar c st) (X.tr h) ∧ ∃ y, y < L.threads ∧ warpOf L y = 12 ∧
      ctaOf L y = leadCta c ∧ SelfElected L X y ∧
      ((X.tr y).countP (commitsTo (bar (ctaOf L y) st)) ≤ before.phase ∨
        ¬ ∀ i s rank m', X.Commit i s → TcCommit.target s rank = some m' →
          rank ∈ X.tcNotified i) := by
  have hlc : leadCta c < L.grid := by unfold leadCta; omega
  obtain ⟨y, hy, hwy, hcy, hself, huniq⟩ := selfElected_lane hpre hX hfull hlc
  have hcom' : ∀ {i : EvId} {pc : Nat} {sp : TcCommit.Spec} {r : Fin 16},
      X.get i = some ⟨pc, .tc (.commit sp)⟩ → TcCommit.target sp r = some (bar c st) →
        i.1 = y ∧ sp.mbar = bar (ctaOf L y) st := by
    intro i pc sp r he ht
    obtain ⟨g, k⟩ := i
    have hg := event_thread_lt hX he
    obtain ⟨hw, hl, hlead, hm⟩ := hcom hg he ht
    have hgy := huniq g k hg hw hl.symm hlead
    subst hgy
    exact ⟨rfl, hm⟩
  have O : MbarRing.Notify.Obj X (bar c st) y (bar (ctaOf L y) st) 0 :=
    MbarRing.Notify.Obj.of_commits hX hinit harr hten (fun he => (htm.no_bulk he).elim)
      (fun he => (htm.no_arriveOn he).elim) htm.no_clc htm.no_inval hcom'
      (fun he => by simpa using hpoll he) (Nat.zero_le _)
  have hRe := MbarRing.Notify.Reach.of_records (A := A) O (h := h)
    (fun i rank hrec j hj => hR (y, i) rank hrec j hj)
  have htgt : ∀ {i pc : Nat} {sp : TcCommit.Spec},
      X.get (y, i) = some ⟨pc, .tc (.commit sp)⟩ → sp.mbar = bar (ctaOf L y) st →
        ∃ rank, TcCommit.target sp rank = some (bar c st) := by
    intro i pc sp he hm
    obtain ⟨-, -, b, -, rfl⟩ := htc.commit_spec hy he
    have hc2 : c = ctaOf L y + c % 2 := by unfold leadCta at hcy; omega
    have hr : c % 2 < 2 ∧ (3 : BitVec 16).toNat / 2 ^ (c % 2) % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one c with h0 | h0 <;> rw [h0] <;> decide
    refine ⟨⟨c % 2, by omega⟩, ?_⟩
    simp only at hm
    simp only [TcCommit.target]
    rw [ite_eq_left hr, hm, hbar c (ctaOf L y) st, ← hc2]
  obtain ⟨hle, hb⟩ := O.blocker hX hRe hff htgt hs (by simpa using hpar) (Nat.zero_le _)
  exact ⟨by simpa using hle, y, hy, hwy, hcy, hself, hb⟩

/-- **Who blocks a softmax thread at its S-full wait**: when its stage's S-full object of its
CTA ends in a phase of the parity of the thread's successful polls of it, the phase is at most
those polls, and the committing lane of warp 12 of the pair leader made no more commits to the
stage's S-full object of its own CTA than the phase number, or some commit's notification is
undelivered. -/
theorem sFull_blocked (H : RouteCtx P L mem0 K A X) (htc : TcFacts L X) {h : Nat}
    (hh : h < L.threads) (hw : warpOf L h < 8)
    (hff : ∀ r ∈ X.objects (sFullBar L (ctaOf L h) (warpOf L h / 4)), r.fault = none)
    {before : State}
    (hs : stateBefore (X.objects (sFullBar L (ctaOf L h) (warpOf L h / 4)))
      (X.objects (sFullBar L (ctaOf L h) (warpOf L h / 4))).length = some before)
    (hpar : before.phase % 2 =
      okPolls (sFullBar L (ctaOf L h) (warpOf L h / 4)) (X.tr h) % 2) :
    before.phase ≤ okPolls (sFullBar L (ctaOf L h) (warpOf L h / 4)) (X.tr h) ∧
      ∃ y, y < L.threads ∧ warpOf L y = 12 ∧ ctaOf L y = leadCta (ctaOf L h) ∧
        SelfElected L X y ∧
        ((X.tr y).countP (commitsTo (sFullBar L (ctaOf L y) (warpOf L h / 4))) ≤
            before.phase ∨
          ¬ ∀ i s rank m', X.Commit i s → TcCommit.target s rank = some m' →
            rank ∈ X.tcNotified i) := by
  have hst : warpOf L h / 4 < 2 := by omega
  have hc : ctaOf L h < L.grid := by
    unfold ctaOf; unfold Launch.threads at hh; rw [H.pre.block] at hh ⊢; omega
  exact full_blocked H.pre H.cons H.tm htc H.efull (fun _ _ _ => rfl) hc (H.sinit _ _ hst)
    (H.sf.s_arrive hst) (H.sf.s_tensor hst)
    (fun he => (H.sf.s_poll (event_thread_lt H.cons he) hst he).2.2.2.1)
    (fun hg he ht => H.sf.s_commit hg hst he ht)
    (fun y rank hrec j hj => sFullReach H h hh hw y rank hrec j hj) hff hs hpar

end Score

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # Who blocks a correction thread at its O-full wait

Stage `st`'s O-full object of CTA `c` (count 1) is completed by the notifications of the commits
of the committing lane of warp 12 of `c`'s pair leader, multicast over the pair, and polled by
the correction threads of `c` with the parity of their earlier successful polls. It is an object
of a family completed by commits alone (`Score.full_blocked`), with its premises from
`OFullFacts`, `OFullInit` and `OFullReach` (the context of the routes, `RouteCtx`):
`oFull_blocked`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Flow PTX.Proof MBarrier PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace OAcc
open Score

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {K : Kernel}
  {A : List Assumption}

/-- **Who blocks a correction thread at its O-full wait**: when stage `st`'s O-full object of
its CTA ends in a phase of the parity of the thread's successful polls of it, the phase is at
most those polls, and the committing lane of warp 12 of the pair leader made no more commits to
the stage's O-full object of its own CTA than the phase number, or some commit's notification is
undelivered. -/
theorem oFull_blocked (H : RouteCtx P L mem0 K A X) (htc : TcFacts L X) {h st : Nat}
    (hh : h < L.threads) (h8 : 8 ≤ warpOf L h) (h12 : warpOf L h < 12) (hst : st < 2)
    (hff : ∀ r ∈ X.objects (oFullBar L (ctaOf L h) st), r.fault = none) {before : State}
    (hs : stateBefore (X.objects (oFullBar L (ctaOf L h) st))
      (X.objects (oFullBar L (ctaOf L h) st)).length = some before)
    (hpar : before.phase % 2 = okPolls (oFullBar L (ctaOf L h) st) (X.tr h) % 2) :
    before.phase ≤ okPolls (oFullBar L (ctaOf L h) st) (X.tr h) ∧
      ∃ y, y < L.threads ∧ warpOf L y = 12 ∧ ctaOf L y = leadCta (ctaOf L h) ∧
        SelfElected L X y ∧
        ((X.tr y).countP (commitsTo (oFullBar L (ctaOf L y) st)) ≤ before.phase ∨
          ¬ ∀ i s rank m', X.Commit i s → TcCommit.target s rank = some m' →
            rank ∈ X.tcNotified i) := by
  have hc : ctaOf L h < L.grid := by
    unfold ctaOf; unfold Launch.threads at hh; rw [H.pre.block] at hh ⊢; omega
  exact full_blocked H.pre H.cons H.tm htc H.efull (fun _ _ _ => rfl) hc (H.oinit _ _ hst)
    (H.ofa.o_arrive hst) (H.ofa.o_tensor hst)
    (fun he => (H.ofa.o_poll (event_thread_lt H.cons he) hst he).2.2.2.1)
    (fun hg he ht => H.ofa.o_commit hg hst he ht)
    (fun y rank hrec j hj => oFullReach H h st hh h8 h12 hst y rank hrec j hj) hff hs hpar

end OAcc

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # Who blocks a store lane at its staged poll, by trace counts

`StoreBlocked` (`storeBlocked`) counts a correction thread's staged arrivals in the staged
barrier's history (`MbarRing.Unit.unitsOf`). When no record of the history faults, these are the
thread's arrival events on the barrier (`MbarRing.Unit.unitsOf_eq_arrivals`). So a store lane
whose stage's staged barrier ends in a phase of the parity its next poll does not find has a
correction thread of its CTA with as many staged arrivals on the stage as its own successful
polls of the barrier (`staged_short`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Output

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {K : Kernel}
  {A : List Assumption}

/-- **A correction thread has no more staged arrivals than a blocked store lane's successful
polls.** -/
theorem staged_short (hpre : Pre P L mem0) (hX : Consistent L K A mem0 X) (ht : OutputFacts L X)
    (htm : TmemFacts L X) (hinit : OutputInit L X)
    (hspin : ∀ w pc m q acq sc, X.get w = some ⟨pc, .wait m q true acq sc⟩ →
      ∃ exit, K.CanonicalSpin pc exit)
    {c st h : Nat} (hst : st < 2) (hh : storeIn L c h)
    (hf : ∀ r ∈ X.objects (stagedBar L c st), r.fault = none) {before : MBarrier.State}
    (hs : MBarrier.stateBefore (X.objects (stagedBar L c st))
      (X.objects (stagedBar L c st)).length = some before)
    (hpar : before.phase % 2 = okPolls (stagedBar L c st) (X.tr h) % 2) :
    ∃ a, arrivals (stagedBar L c st) (X.tr (Stats.corrThread L c a)) =
      okPolls (stagedBar L c st) (X.tr h) := by
  obtain ⟨h1, a, ha⟩ := (storeBlocked hpre hX ht htm hinit hspin c st hst).1 h hh hs hpar
  rw [MbarRing.Unit.unitsOf_eq_arrivals hX hf] at ha
  exact ⟨a, by omega⟩

end Output

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # A polled table barrier has a state, and a safe execution's histories do not fault

Two facts the progress of the mbarrier polls uses for every wait class.

* **The polled barrier has a final state** (`state_of_reg`). A thread that has made its role's
  register request (`setmaxnreg`, an event after the start that is not of the prologue's kinds)
  is past the start cluster barrier, so every table barrier of its cluster is initialized
  (`init_exists`). The initialization is recorded in the barrier's history with a valid count
  (`count_valid`), so the checked history ends in a state (`MBarrier.stateBefore_length_some`).
* **No record faults** (`fault_free`): a record with a fault makes the execution unsafe
  (`TmaUnsafe`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.InitFirst
open PTX PTX.Flow PTX.Proof AsyncCopy MBarrier PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **A table barrier of the cluster of a thread past its register request has a final
state.** -/
theorem state_of_reg (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hc : ClusterFacts L X) (htm : TmemFacts L X) (hi : InitFacts L X) (b : FBar)
    {cta g j pc n inst : Nat} {inc : Bool}
    (he : X.get (g, j) = some ⟨pc, .setMaxReg inc n inst⟩) (hcl : ctaOf L g / 2 = cta / 2) :
    ∃ s, stateBefore (X.objects (b.loc L cta)) (X.objects (b.loc L cta)).length = some s := by
  obtain ⟨⟨g0, k0⟩, pc0, n0, hinit⟩ :=
    init_exists hpre hX hc hi b he (by simp [PreKind]) (by simp) hcl
  have hact : objectAction X X.async (b.loc L cta) (.thread (g0, k0)) = some (.init n0) := by
    simp [objectAction, hinit]
  obtain ⟨r, hr, hid⟩ := (hX.tma.2.2.1 _).2.2 _ _ hact
  have hra : r.action = .init n0 := by
    have h := ((hX.tma.2.2.1 _).2.1 r hr).1
    rw [hid, hact] at h
    exact (Option.some.inj h).symm
  obtain ⟨-, -, rfl⟩ := init_of_site hc (V5.Frame.lt_of_get hX hinit) hinit
  exact stateBefore_length_some (hX.tma.2.2.1 _).1
    (objects_noInval hX.tma.2.2.1 (fun _ _ ⟨_, h⟩ => htm.no_inval h) _) hr hra (count_valid b)

/-- **No record of a safe execution's object histories faults.** -/
theorem fault_free (hsafe : ¬ Unsafe L kernel asms mem0 X) {m : Loc} {r : Record Ref}
    (hr : r ∈ X.objects m) : r.fault = none := by
  cases hf : r.fault with
  | none => rfl
  | some f =>
    exact absurd (by
      unfold Unsafe
      exact .inr (.inr (.inr (.inr (.inr (.inl (.inl ⟨m, r, hr, by simp [hf]⟩))))))) hsafe

end

end PTX.Kernels.FlashAttn4Fwd.Proof.InitFirst

-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Interface.Cluster
public import Kernels.FlashAttn4Fwd.Proof.Interface.OAcc
public import Kernels.FlashAttn4Fwd.Proof.Interface.Older
public import Kernels.FlashAttn4Fwd.Proof.Interface.Output
public import Kernels.FlashAttn4Fwd.Proof.Interface.P2
public import Kernels.FlashAttn4Fwd.Proof.Interface.ProgressNext
public import Kernels.FlashAttn4Fwd.Proof.Interface.ProgressWaits
public import Kernels.FlashAttn4Fwd.Proof.Interface.Rings
public import Kernels.FlashAttn4Fwd.Proof.Interface.Score
public import Kernels.FlashAttn4Fwd.Proof.Interface.Stats
public import Kernels.FlashAttn4Fwd.Proof.Interface.Tmem
public import Kernels.FlashAttn4Fwd.Proof.Interface.TmemRoute
public import Kernels.FlashAttn4Fwd.Proof.Ref.MmaCounts
public import Lemmas.Kernel.Progress.Poll
public import Lemmas.Order.ElectOrdinal

public section

/-! # What the thread layer exports for the progress at the mbarrier polls

A released thread whose next event is an mbarrier poll waits for the producers of the polled
object. One structure per wait class (in the shapes of `ProgressPolls/Base.lean`: the waiter
`PollsOn` its object, and a producer that has made no more producing events than the waiter's
poll needs `Lags` it):

* `LoaderPollFacts`: the loader's Q and KV empty waits and its tail drain;
* `MmaRingPollFacts`: the MMA warp's Q-full and KV-full waits;
* `PReadyPollFacts`, `P2PollFacts`: the MMA warp's P-ready waits on the two P-ready objects;
* `HandshakePollFacts`: the MMA warp's deallocation handshake (`+320`);
* `SFullPollFacts`, `CreditPollFacts`: the softmax S-full and statistics credit waits;
* `OFullPollFacts`, `FreePollFacts`: the correction's O-full and staging-free waits;
* `StagedPollFacts`: the store warp's staged waits.

Each is a fact of single threads' runs, from the roles' run invariants and the site tables of
`Thread/Roles.lean`. `PollInputs` collects the thread layer's existing exports the blocker exports
of the Tensor Memory objects and of the statistics credit read (the routes' facts and the older
facts, as the safety glue reads them). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Flow

noncomputable section

/-- **Thread `g`'s next event polls `m`**, with the parity of its successful polls of `m` plus
`δ` (`Sched.PollsOn`). -/
abbrev PollsOn (L : Launch) (X : Execution) (g : Nat) (m : Loc) (δ : Nat) : Prop :=
  Sched.PollsOn kernel asms L X g m δ

/-- **Thread `y` lags thread `g` at its state `d`** (`Sched.Lags`): when the execution has no
undefined behaviour, `y` has not exited, and its current time (`endTime`) is earlier than `d`. -/
abbrev Lags (L : Launch) (X : Execution) (y g : Nat) (d : ThreadD) : Prop :=
  Sched.Lags (timed L) X y (stateTime L g d)

/-- Every election thread `y` made returned its own lane. -/
@[expose] def SelfElected (L : Launch) (X : Execution) (y : Nat) : Prop :=
  ∀ j pc mask inst leader, X.Elect (y, j) pc mask inst leader → leader = laneOf L y

/-- The full barrier whose partner empty barrier the loader's poll at state `d` polls: the Q
stage of a Q use or of the drain's last poll, the KV slot of a K or V use or of the drain's poll
`k`. -/
@[expose] def loaderPollBar (d : Loader.D) : FBar :=
  match d.site with
  | .wait .q0 => .qFull 0
  | .wait .q1 | .drainQ => .qFull 1
  | .wait .k0 | .wait .k => .kvFull ⟨d.s % 6, Nat.mod_lt _ (by decide)⟩
  | .wait .v0 | .wait .v => .kvFull ⟨(d.s + 1) % 6, Nat.mod_lt _ (by decide)⟩
  | .drain k => .kvFull ⟨(d.s + k.val) % 6, Nat.mod_lt _ (by decide)⟩
  | _ => .qFull 0

/-- The thread layer's facts for the loader's empty waits and drain. -/
structure LoaderPollFacts (L : Launch) (X : Execution) : Prop where
  /-- A loader thread at a poll site is a lane of warp 14 whose next event polls its CTA's empty
  barrier partnered with `loaderPollBar d`, with the parity of its successful polls of that
  barrier plus one. -/
  poll : ∀ {g : Nat} {d : Loader.D}, g < L.threads →
    St L X g (X.tr g).length = some (some (.inr (.loader d))) → loaderKind d.site = .wait →
      warpOf L g = 14 ∧ PollsOn L X g ((loaderPollBar d).partner.loc L (ctaOf L g)) 1
  /-- A loader thread at a poll site has made an event of a kind the prologue does not make,
  and which is not undefined behaviour (its `setmaxnreg`). -/
  started : ∀ {g : Nat} {d : Loader.D}, g < L.threads →
    St L X g (X.tr g).length = some (some (.inr (.loader d))) → loaderKind d.site = .wait →
      ∃ j ev, X.get (g, j) = some ev ∧ ¬ PreKind ev.kind ∧ ∀ f, ev.kind ≠ .ub f
  /-- A lane `y` of the warp of a loader thread `g` at a poll site, whose copies on the pair's
  full barrier `loaderPollBar d` are at least that barrier's copies per use times one more than
  `g`'s successful polls of the empty barrier, has made more elections than `g`. -/
  lane : ∀ {g y : Nat} {d : Loader.D}, g < L.threads → y < L.threads → SameWarp L g y →
    St L X g (X.tr g).length = some (some (.inr (.loader d))) → loaderKind d.site = .wait →
    (loaderPollBar d).copies *
        (okPolls ((loaderPollBar d).partner.loc L (ctaOf L g)) (X.tr g) + 1) ≤
      (X.tr y).countP (issuesTo ((loaderPollBar d).loc L (pairBase L g))) →
      (X.tr g).countP isElectEv < (X.tr y).countP isElectEv
  /-- A thread `y` of warp 12 of the pair's even CTA, every election of which returned its own
  lane, with fewer commits to its CTA's empty barrier partnered with `loaderPollBar d` than a
  loader thread `g` at a poll site has successful polls of its own CTA's one, lags `g`. -/
  lag : ∀ {g y : Nat} {d : Loader.D}, g < L.threads → y < L.threads →
    St L X g (X.tr g).length = some (some (.inr (.loader d))) → loaderKind d.site = .wait →
    warpOf L y = 12 → ctaOf L y = pairBase L g → SelfElected L X y →
    (X.tr y).countP (commitsTo ((loaderPollBar d).partner.loc L (ctaOf L y))) + 1 ≤
      okPolls ((loaderPollBar d).partner.loc L (ctaOf L g)) (X.tr g) →
      Lags L X y g (.inr (.loader d))

/-- The thread layer's facts for the MMA warp's Q-full and KV-full polls. -/
structure MmaRingPollFacts (L : Launch) (X : Execution) : Prop where
  /-- An MMA thread at a Q-full or KV-full poll site is a thread of warp 12 of an even CTA,
  has made a `bar.sync 2, 416`, and its next event polls the site's full barrier of its CTA
  with the parity of its successful polls of it. -/
  poll : ∀ {g : Nat} {d : Mma.D}, g < L.threads →
    St L X g (X.tr g).length = some (some (.inr (.mma d))) →
    ((∃ k, d.site = .qWait k) ∨ ∃ k, d.site = .kvWait k) →
    ctaOf L g % 2 = 0 ∧ warpOf L g = 12 ∧
      (∃ j pc, X.get (g, j) = some ⟨pc, .bar 2 (some 416) .sync⟩) ∧
      ∀ b, Mma.pollBar L d = some b → PollsOn L X g (b.loc L (ctaOf L g)) 0
  /-- A lane of the waiter's warp whose elections all returned its lane, with no more
  elections than the waiter, has committed to the partner empty barrier of the polled barrier
  of the waiter's CTA no more often than the waiter's successful polls of the polled
  barrier. -/
  commits : ∀ {g y : Nat} {d : Mma.D} {b : FBar}, g < L.threads → SameWarp L g y →
    St L X g (X.tr g).length = some (some (.inr (.mma d))) →
    ((∃ k, d.site = .qWait k) ∨ ∃ k, d.site = .kvWait k) → Mma.pollBar L d = some b →
    SelfElected L X y → (X.tr y).countP isElectEv ≤ (X.tr g).countP isElectEv →
    (X.tr y).countP (commitsTo (b.partner.loc L (ctaOf L g))) ≤
      okPolls (b.loc L (ctaOf L g)) (X.tr g)
  /-- An elected loader lane of the waiter's CTA with no more arrivals on the polled barrier
  than the waiter's successful polls of it lags the waiter. -/
  arrive : ∀ {g y : Nat} {d : Mma.D} {b : FBar}, g < L.threads → y < L.threads →
    St L X g (X.tr g).length = some (some (.inr (.mma d))) →
    ((∃ k, d.site = .qWait k) ∨ ∃ k, d.site = .kvWait k) → Mma.pollBar L d = some b →
    ctaOf L y = ctaOf L g → warpOf L y = 14 → SelfElected L X y →
    arrivals (b.loc L (ctaOf L g)) (X.tr y) ≤ okPolls (b.loc L (ctaOf L g)) (X.tr g) →
    Lags L X y g (.inr (.mma d))
  /-- An elected loader lane of the waiter's pair with fewer copies on the polled barrier than
  the barrier's copies per use times one more than the waiter's successful polls of it lags
  the waiter. -/
  copies : ∀ {g y : Nat} {d : Mma.D} {b : FBar}, g < L.threads → y < L.threads →
    St L X g (X.tr g).length = some (some (.inr (.mma d))) →
    ((∃ k, d.site = .qWait k) ∨ ∃ k, d.site = .kvWait k) → Mma.pollBar L d = some b →
    ctaOf L y / 2 = ctaOf L g / 2 → warpOf L y = 14 → SelfElected L X y →
    (X.tr y).countP (issuesTo (b.loc L (ctaOf L g))) <
      b.copies * (okPolls (b.loc L (ctaOf L g)) (X.tr g) + 1) →
    Lags L X y g (.inr (.mma d))

/-- The thread layer's facts for the MMA warp's P-ready polls. -/
structure PReadyPollFacts (L : Launch) (X : Execution) : Prop where
  /-- An MMA thread at a P-ready poll `pWait k` is of warp 12 of a pair-leader CTA, and its next
  event polls stage `k % 2`'s P-ready object of its CTA, with the parity of its successful polls
  of it. -/
  poll : ∀ {g : Nat} {d : Mma.D} {k : Fin 4}, g < L.threads →
    St L X g (X.tr g).length = some (some (.inr (.mma d))) → d.site = .pWait k →
      warpOf L g = 12 ∧ leadCta (ctaOf L g) = ctaOf L g ∧
        PollsOn L X g (pReadyBar L (ctaOf L g) (k.val % 2)) 0
  /-- A softmax thread of stage `k % 2` of the waiter's pair that has made no more arrivals on the
  polled object than the waiter's successful polls of it lags the waiter. -/
  lag_soft : ∀ {g y : Nat} {d : Mma.D} {k : Fin 4}, g < L.threads → y < L.threads →
    St L X g (X.tr g).length = some (some (.inr (.mma d))) → d.site = .pWait k →
    leadCta (ctaOf L y) = ctaOf L g → warpOf L y < 8 → warpOf L y / 4 = k.val % 2 →
    arrivals (pReadyBar L (ctaOf L g) (k.val % 2)) (X.tr y) ≤
      okPolls (pReadyBar L (ctaOf L g) (k.val % 2)) (X.tr g) →
      Lags L X y g (.inr (.mma d))
  /-- A correction thread of the waiter's pair that has made no more arrivals on the polled
  object than the waiter's successful polls of it lags the waiter. -/
  lag_corr : ∀ {g y : Nat} {d : Mma.D} {k : Fin 4}, g < L.threads → y < L.threads →
    St L X g (X.tr g).length = some (some (.inr (.mma d))) → d.site = .pWait k →
    leadCta (ctaOf L y) = ctaOf L g → 8 ≤ warpOf L y → warpOf L y < 12 →
    arrivals (pReadyBar L (ctaOf L g) (k.val % 2)) (X.tr y) ≤
      okPolls (pReadyBar L (ctaOf L g) (k.val % 2)) (X.tr g) →
      Lags L X y g (.inr (.mma d))

/-- The thread layer's facts for the MMA warp's second P-ready polls. -/
structure P2PollFacts (L : Launch) (X : Execution) : Prop where
  /-- An MMA thread at a second P-ready poll `p2Wait k lead` is of warp 12 of a pair-leader CTA,
  and its next event polls stage `k % 2`'s second P-ready object of its CTA, with the parity of
  its successful polls of it. -/
  poll : ∀ {g : Nat} {d : Mma.D} {k : Fin 4} {lead : Bool}, g < L.threads →
    St L X g (X.tr g).length = some (some (.inr (.mma d))) → d.site = .p2Wait k lead →
      warpOf L g = 12 ∧ leadCta (ctaOf L g) = ctaOf L g ∧
        PollsOn L X g (pReady2Bar L (ctaOf L g) (k.val % 2)) 0
  /-- A softmax thread of stage `k % 2` of the waiter's pair, every election of which returned
  its own lane, that has made no more arrivals on the polled object than the waiter's successful
  polls of it lags the waiter. -/
  lag_soft : ∀ {g y : Nat} {d : Mma.D} {k : Fin 4} {lead : Bool}, g < L.threads →
    y < L.threads → St L X g (X.tr g).length = some (some (.inr (.mma d))) →
    d.site = .p2Wait k lead → leadCta (ctaOf L y) = ctaOf L g → warpOf L y < 8 →
    warpOf L y / 4 = k.val % 2 → SelfElected L X y →
    arrivals (pReady2Bar L (ctaOf L g) (k.val % 2)) (X.tr y) ≤
      okPolls (pReady2Bar L (ctaOf L g) (k.val % 2)) (X.tr g) →
      Lags L X y g (.inr (.mma d))

/-- The thread layer's facts for the deallocation handshake poll. -/
structure HandshakePollFacts (L : Launch) (X : Execution) : Prop where
  /-- An MMA lane at its `waitDealloc` site polls its CTA's handshake barrier, with the parity of
  its successful polls of the barrier, of which it has made none. -/
  poll : ∀ {g : Nat} {d : Mma.D}, g < L.threads →
    St L X g (X.tr g).length = some (some (.inr (.mma d))) → d.site = .waitDealloc →
      PollsOn L X g (FBar.loc L (ctaOf L g) .dealloc) 0 ∧
        okPolls (FBar.loc L (ctaOf L g) .dealloc) (X.tr g) = 0
  /-- A lane of the other CTA's MMA warp that has made no arrival on the handshake barrier of the
  CTA of an MMA lane at its `waitDealloc` site lags that lane. -/
  lag : ∀ {g y : Nat} {d : Mma.D}, g < L.threads → y < L.threads →
    ctaOf L y = pairCta (ctaOf L g) → warpOf L y = 12 →
    St L X g (X.tr g).length = some (some (.inr (.mma d))) → d.site = .waitDealloc →
    arrivals (FBar.loc L (ctaOf L g) .dealloc) (X.tr y) = 0 →
      Lags L X y g (.inr (.mma d))

/-- The thread layer's facts for the softmax S-full waits. -/
structure SFullPollFacts (L : Launch) (X : Execution) : Prop where
  /-- A softmax thread at its S-full wait polls next its stage's S-full object of its CTA, with
  the parity of its successful polls of it. -/
  poll : ∀ {g : Nat} {d : Softmax.D} {lp : Bool}, g < L.threads →
    St L X g (X.tr g).length = some (some (.inr (.softmax d))) → d.site = .sW lp →
      PollsOn L X g (sFullBar L (ctaOf L g) (warpOf L g / 4)) 0
  /-- A lane of warp 12 of the pair leader of a softmax thread at its S-full wait, every
  election of which returned its own lane, that has made no more commits naming the stage's
  S-full object of its own CTA than the thread's successful polls of its stage's S-full object
  lags the thread. -/
  lag : ∀ {g y : Nat} {d : Softmax.D} {lp : Bool}, g < L.threads →
    St L X g (X.tr g).length = some (some (.inr (.softmax d))) → d.site = .sW lp →
    y < L.threads → warpOf L y = 12 → ctaOf L y = leadCta (ctaOf L g) → SelfElected L X y →
    (X.tr y).countP (commitsTo (sFullBar L (ctaOf L y) (warpOf L g / 4))) ≤
      okPolls (sFullBar L (ctaOf L g) (warpOf L g / 4)) (X.tr g) →
      Lags L X y g (.inr (.softmax d))

/-- The thread layer's facts for the statistics credit polls. -/
structure CreditPollFacts (L : Launch) (X : Execution) : Prop where
  /-- A softmax thread at a credit poll (`statsW k`) polls its stage's credit barrier of its CTA
  (`statsBar`, stage `warpOf / 4`), with the parity of its successful polls of the barrier plus
  one. -/
  poll : ∀ {g : Nat} {d : Softmax.D}, g < L.threads →
    St L X g (X.tr g).length = some (some (.inr (.softmax d))) → (∃ k, d.site = .statsW k) →
      PollsOn L X g (statsBar L (ctaOf L g) (warpOf L g / 4)) 1
  /-- A correction thread of the CTA of a softmax thread at a credit poll, with fewer credit
  arrivals on the thread's stage than the thread's successful polls of that stage's credit
  barrier, lags the softmax thread. -/
  lag : ∀ {g y : Nat} {d : Softmax.D}, g < L.threads → y < L.threads →
    ctaOf L y = ctaOf L g → 8 ≤ warpOf L y → warpOf L y < 12 →
    St L X g (X.tr g).length = some (some (.inr (.softmax d))) → (∃ k, d.site = .statsW k) →
    arrivals (statsBar L (ctaOf L g) (warpOf L g / 4)) (X.tr y) + 1 ≤
      okPolls (statsBar L (ctaOf L g) (warpOf L g / 4)) (X.tr g) →
      Lags L X y g (.inr (.softmax d))

/-- The thread layer's facts for the correction O-full waits. -/
structure OFullPollFacts (L : Launch) (X : Execution) : Prop where
  /-- A correction thread at its O-full wait of stage `st` polls next stage `st`'s O-full object
  of its CTA, with the parity of its successful polls of it. -/
  poll : ∀ {g : Nat} {d : Correction.D} {st : Fin 2}, g < L.threads →
    St L X g (X.tr g).length = some (some (.inr (.corr d))) → d.site = .oWait st →
      PollsOn L X g (oFullBar L (ctaOf L g) st) 0
  /-- A lane of warp 12 of the pair leader of a correction thread at its O-full wait of stage
  `st`, every election of which returned its own lane, that has made no more commits naming
  stage `st`'s O-full object of its own CTA than the thread's successful polls of stage `st`'s
  O-full object lags the thread. -/
  lag : ∀ {g y : Nat} {d : Correction.D} {st : Fin 2}, g < L.threads →
    St L X g (X.tr g).length = some (some (.inr (.corr d))) → d.site = .oWait st →
    y < L.threads → warpOf L y = 12 → ctaOf L y = leadCta (ctaOf L g) → SelfElected L X y →
    (X.tr y).countP (commitsTo (oFullBar L (ctaOf L y) st)) ≤
      okPolls (oFullBar L (ctaOf L g) st) (X.tr g) →
      Lags L X y g (.inr (.corr d))

/-- The staging-free poll sites of a correction thread with the stage they poll: `fWait st`, and
the tail's `tailWait` for stage 1. -/
@[expose] def FreeSite (s : Correction.Site) (st : Fin 2) : Prop :=
  s = .fWait st ∨ (s = .tailWait ∧ st = 1)

/-- The thread layer's facts for the staging-free polls. -/
structure FreePollFacts (L : Launch) (X : Execution) : Prop where
  /-- A correction thread at a staging-free poll site of stage `st` polls stage `st`'s free
  barrier of its CTA (`freeBar`), with the parity of its successful polls of the barrier plus
  one. -/
  poll : ∀ {g : Nat} {d : Correction.D} {st : Fin 2}, g < L.threads →
    St L X g (X.tr g).length = some (some (.inr (.corr d))) → FreeSite d.site st →
      PollsOn L X g (freeBar L (ctaOf L g) st) 1
  /-- A store lane of the CTA of a correction thread at a staging-free poll site of stage `st`,
  with fewer free arrivals on stage `st` than the correction thread's successful polls of the
  stage's free barrier, lags the correction thread. -/
  lag : ∀ {g y : Nat} {d : Correction.D} {st : Fin 2}, g < L.threads → y < L.threads →
    ctaOf L y = ctaOf L g → warpOf L y = 13 →
    St L X g (X.tr g).length = some (some (.inr (.corr d))) → FreeSite d.site st →
    arrivals (freeBar L (ctaOf L g) st) (X.tr y) + 1 ≤ okPolls (freeBar L (ctaOf L g) st) (X.tr g) →
      Lags L X y g (.inr (.corr d))

/-- The thread layer's facts for the staged polls. -/
structure StagedPollFacts (L : Launch) (X : Execution) : Prop where
  /-- A store lane at its `wait st` site polls stage `st`'s staged barrier of its CTA
  (`stagedBar`), with the parity of its successful polls of the barrier. -/
  poll : ∀ {g : Nat} {d : Store.D} {st : Fin 2}, g < L.threads →
    St L X g (X.tr g).length = some (some (.inr (.store d))) → d.site = .wait st →
      PollsOn L X g (stagedBar L (ctaOf L g) st) 0
  /-- A correction thread of the CTA of a store lane at its `wait st` site, with no more staged
  arrivals on stage `st` than the lane's successful polls of the stage's staged barrier, lags the
  store lane. -/
  lag : ∀ {g y : Nat} {d : Store.D} {st : Fin 2}, g < L.threads → y < L.threads →
    ctaOf L y = ctaOf L g → 8 ≤ warpOf L y → warpOf L y < 12 →
    St L X g (X.tr g).length = some (some (.inr (.store d))) → d.site = .wait st →
    arrivals (stagedBar L (ctaOf L g) st) (X.tr y) ≤ okPolls (stagedBar L (ctaOf L g) st) (X.tr g) →
      Lags L X y g (.inr (.store d))

/-- The thread layer's facts for the progress at the mbarrier polls. -/
structure ProgressPolls (L : Launch) (X : Execution) : Prop where
  loader : LoaderPollFacts L X
  mmaRing : MmaRingPollFacts L X
  pReady : PReadyPollFacts L X
  p2 : P2PollFacts L X
  handshake : HandshakePollFacts L X
  sFull : SFullPollFacts L X
  credit : CreditPollFacts L X
  oFull : OFullPollFacts L X
  free : FreePollFacts L X
  staged : StagedPollFacts L X

/-- The thread layer's existing exports the poll blockers read: the facts of the reuse routes
through the P-ready, second P-ready, S-full and O-full objects (`Score.RouteCtx`) and the older
facts (`Stats.softArrives`). -/
structure PollInputs (P : Params) (L : Launch) (X : Execution) : Prop where
  route : RouteFacts L X
  pready : PReadyFacts L X
  p2 : P2Facts L X
  sfull : SFullFacts L X
  ofull : OFullFacts L X
  older : OlderFacts P L X

end
end PTX.Kernels.FlashAttn4Fwd.Proof

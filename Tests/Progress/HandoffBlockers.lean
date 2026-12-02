-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Progress.Poll
public import Lemmas.V5.Domain.Trace
public import Lemmas.Protocol.NoIncBlocker
public import Lemmas.Protocol.NotifyBlocker
public import Lemmas.Protocol.TmaUnitBlock

/-! # A waiter of a no-increment or commit object is an `MbarAt` thread

A waiter at a no-increment object (tml-fa4's K/V full barriers, with 64 loader lanes and
`δ = 0`) or at a commit object (one committing lane) has a blocker when its poll is unsuccessful.
The V5 descent assigns that blocker a time at most one below the waiter's time.
A one-CTA TMA unit object (tml-fa4's Q stages) expects two copies of 16384 bytes per use.
A producer that lags the waiter while short of an arrival or a copy blocks its wait. -/

namespace PTX.Tests.HandoffBlockers
open PTX PTX.V5 PTX.V5.Domain PTX.V5.Progress
open _root_.PTX.MBarrier hiding okPolls

variable {mode : SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0}
  {M : Timed mode K A L} {X : Execution}

/-- The producer and consumer schedule of a hand-off with zero poll offset. -/
private structure Lag (M : Timed mode K A L) (X : Execution) (m : Loc)
    (prod cons : Nat → Prop) (τ : Nat → Nat) (U : Nat) (cnt : Event → Bool) : Prop where
  mono : Monotone τ
  wait : ∀ g d, cons g → Frame.stateAt M.code X g (X.tr g).length = some (some d) →
    τ (okPolls m (X.tr g)) ≤ M.time g d
  early : ∀ y, prod y → y < L.threads → threadTime M X y < τ ((X.tr y).countP cnt)
  exit : ∀ y k pc, prod y → X.get (y, k) = some ⟨pc, .exit⟩ → U ≤ (X.tr y).countP cnt
  bound : ∀ g, cons g → okPolls m (X.tr g) < U

private theorem Lag.blk {m : Loc} {prod cons : Nat → Prop} {τ : Nat → Nat} {U : Nat}
    {cnt : Event → Bool} (H : Lag M X m prod cons τ U cnt)
    (hX : Consistent L K A mem0 X) (hub : ¬ HasUb X) {g : Nat} (hg : g < L.threads)
    (hc : cons g) (hne : X.tr g ≠ []) {d : (M.code g).D}
    (hσ : Frame.stateAt M.code X g (X.tr g).length = some (some d))
    {y : Nat} (hy : prod y) (hyt : y < L.threads)
    (hcl : L.clusterOfCta (y / L.block) = L.clusterOfCta (g / L.block))
    (hshort : (X.tr y).countP cnt ≤ okPolls m (X.tr g)) : Blk M X g := by
  refine blk_of_lags hX hub hg hne hσ hyt hcl fun _ => ⟨fun k pc hx => ?_, ?_⟩
  · have h1 := H.exit y k pc hy hx
    have h2 := H.bound g hc
    omega
  · exact (H.early y hy hyt).trans_le ((H.mono hshort).trans (H.wait g d hc hσ))

example {m : Loc} {prod cons : Nat → Prop} {τ : Nat → Nat} {U : Nat}
    (H : Lag M X m prod cons τ U (MbarRing.arriveOnTo m)) (hX : Consistent L K A mem0 X)
    (hub : ¬ HasUb X) (O : MbarRing.NoIncObject X m 64) {pr : Fin 64 → Nat}
    (hinj : Function.Injective pr) {g : Nat}
    (hpr : ∀ a, prod (pr a) ∧ pr a < L.threads ∧
      L.clusterOfCta (pr a / L.block) = L.clusterOfCta (g / L.block))
    (hff : ∀ r ∈ X.objects m, r.fault = none) (hg : g < L.threads) (hc : cons g)
    (hp : PollsOn K A L X g m 0) (hne : X.tr g ≠ []) {d : (M.code g).D}
    (hσ : Frame.stateAt M.code X g (X.tr g).length = some (some d)) {before : State}
    (hst : stateBefore (X.objects m) (X.objects m).length = some before)
    (hle : before.phase ≤ okPolls m (X.tr g) + 1) :
    MbarAt M mem0 X g (threadTime M X g - 1) := by
  apply mbarAt_of (pollBlocked_of hp hst ?_)
  intro hpar
  by_cases hob : PTX.Descent.Obl L X .arriveOn
  · exact .inl ⟨.arriveOn, by simp [AsyncObl], hob⟩
  obtain ⟨a, ha⟩ := O.blocked hX hinj hst
  have hrec := MbarRing.arr_recorded hX hob hff (pr a)
  obtain ⟨hprod, hlt, hcluster⟩ := hpr a
  exact H.blk hX hub hg hc hne hσ hprod hlt hcluster (by omega)

example {m m0 : Loc} {c : Nat} {prod cons : Nat → Prop} {τ : Nat → Nat} {U : Nat}
    (H : Lag M X m prod cons τ U (commitsTo m0)) (hX : Consistent L K A mem0 X)
    (hub : ¬ HasUb X) (O : MbarRing.Notify.Obj X m c m0 0) {g : Nat}
    (hR : MbarRing.Notify.Reach L K A X m c m0 0 g) (hff : ∀ r ∈ X.objects m, r.fault = none)
    (htgt : ∀ {i pc : Nat} {sp : TcCommit.Spec}, X.get (c, i) = some ⟨pc, .tc (.commit sp)⟩ →
      sp.mbar = m0 → ∃ rank, TcCommit.target sp rank = some m)
    (hcp : prod c ∧ c < L.threads ∧ L.clusterOfCta (c / L.block) = L.clusterOfCta (g / L.block))
    (hg : g < L.threads) (hc : cons g) (hp : PollsOn K A L X g m 0) (hne : X.tr g ≠ [])
    {d : (M.code g).D} (hσ : Frame.stateAt M.code X g (X.tr g).length = some (some d))
    {before : State} (hst : stateBefore (X.objects m) (X.objects m).length = some before) :
    MbarAt M mem0 X g (threadTime M X g - 1) := by
  apply mbarAt_of (pollBlocked_of hp hst ?_)
  intro hpar
  obtain ⟨hle, hb⟩ := O.blocker hX hR hff htgt hst hpar (Nat.zero_le _)
  rcases hb with hb | hb
  · exact H.blk hX hub hg hc hne hσ hcp.1 hcp.2.1 hcp.2.2 (by omega)
  · exact .inl ⟨.commit, by simp [AsyncObl], hb⟩

private theorem blk_tmaUnit {m : Loc} {prod : Nat → Prop}
    (hX : Consistent L K A mem0 X) (hub : ¬ HasUb X)
    (O : MbarRing.TmaUnitObject X m prod) (hff : ∀ r ∈ X.objects m, r.fault = none)
    (hbytes : expectedTxBytes (X.objects m) = 2 * 16384 * arrivalUnits (X.objects m))
    (hu : UniformCompletedTx (X.objects m) 16384) {before : State}
    (hst : stateBefore (X.objects m) (X.objects m).length = some before)
    (hle : completedTxCount (X.objects m) ≤ 2 * (before.phase + 1)) {g : Nat}
    (hg : g < L.threads) (hne : X.tr g ≠ []) {d : (M.code g).D}
    (hσ : Frame.stateAt M.code X g (X.tr g).length = some (some d)) {y : Nat}
    (hyt : y < L.threads) (hcl : L.clusterOfCta (y / L.block) = L.clusterOfCta (g / L.block))
    (hlag : arrivals m (X.tr y) ≤ before.phase ∨
      (X.tr y).countP (issuesTo m) < 2 * (before.phase + 1) → Lags M X y (M.time g d)) :
    Blk M X g := by
  by_cases hob : PTX.Descent.Obl L X .tensor
  · exact .inl ⟨.tensor, by simp [AsyncObl], hob⟩
  refine blk_of_lags hX hub hg hne hσ hyt hcl (hlag ?_)
  rcases O.short hX hst hbytes hu hle with h | ⟨-, h⟩
  · exact .inl ((O.arrivals_le_units hX hff y).trans h.le)
  · exact .inr ((O.issues_le_completions hX hff y
      (MbarRing.TmaUnitObject.notified_rec hX hob)).trans_lt h)

example {m : Loc} {prod : Nat → Prop} (hX : Consistent L K A mem0 X) (hub : ¬ HasUb X)
    (O : MbarRing.TmaUnitObject X m prod) (hff : ∀ r ∈ X.objects m, r.fault = none)
    (hbytes : expectedTxBytes (X.objects m) = 2 * 16384 * arrivalUnits (X.objects m))
    (hu : UniformCompletedTx (X.objects m) 16384) {before : State}
    (hst : stateBefore (X.objects m) (X.objects m).length = some before)
    (hle : completedTxCount (X.objects m) ≤ 2 * (before.phase + 1)) {g : Nat}
    (hg : g < L.threads) (hne : X.tr g ≠ []) {d : (M.code g).D}
    (hσ : Frame.stateAt M.code X g (X.tr g).length = some (some d)) {y : Nat}
    (hyt : y < L.threads) (hcl : L.clusterOfCta (y / L.block) = L.clusterOfCta (g / L.block))
    (hlag : Lags M X y (M.time g d)) : Blk M X g :=
  blk_tmaUnit hX hub O hff hbytes hu hst hle hg hne hσ hyt hcl fun _ => hlag

end PTX.Tests.HandoffBlockers

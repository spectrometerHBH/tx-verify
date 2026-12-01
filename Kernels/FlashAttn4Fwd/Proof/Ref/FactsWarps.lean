-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashAttn4Fwd.Proof.Cert.Shard0
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard1
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard3
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard4
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard5
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard6
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard8
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9
import Kernels.FlashAttn4Fwd.Proof.Ref.PrologueV5
import Kernels.FlashAttn4Fwd.Proof.Ref.StoreV5
import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionV5
import Kernels.FlashAttn4Fwd.Proof.Ref.LoaderV5
import Kernels.FlashAttn4Fwd.Proof.Ref.MmaV5
import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5
public import Kernels.FlashAttn4Fwd.Proof.Contracts
public import Kernels.FlashAttn4Fwd.Proof.Interface.Steps
public import Kernels.FlashAttn4Fwd.Proof.Interface.Thread
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsRoles
public import Kernels.FlashAttn4Fwd.Proof.Ref.Follow
public import Kernels.FlashAttn4Fwd.Proof.Ref.Sites
public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxStoreTrace
public import Kernels.FlashAttn4Fwd.Proof.Ref.TileDef
public import Kernels.FlashAttn4Fwd.Proof.Support
public import Lemmas.Protocol.NamedBarWarp

public section

-- ===== from FactsWarp =====
/-! # The lanes of a warp (`WarpSyncFacts`, `StatsFacts.bar_warp`)

The fields of `WarpSyncFacts` and `StatsFacts.bar_warp` speak of the lanes of a warp through
functions of the warp (`warpKey`) or through a prefix order of their barrier events. Each is
reduced here to a pairwise fact of two lanes of one warp, which the role packages prove from
their run invariants (the lanes of a warp run one role on one schedule, so their states at
equal counts agree):

* `poll_round` from `PollAgree`: two lanes polling at one position in one round poll one object
  with one parity (`exists_fun_of_agree`);
* `tc_seq` from `TcAgree`: the `n`-th warp-collective `tcgen05` events of two lanes are at one
  position with one static part;
* `tc_count` from `TcExitAgree` and `TcExitAbove`: lanes exit with one count of collective
  events, above every ordinal of a collective event of the warp (`exists_bound_of_exit`);
* `bar_warp` from `BarAgree`: the `n`-th named-barrier events of two lanes are equal
  (`prefix_of_agree`);
* `poll_order` from `PollColl` and `PollRest` by `PollRounds.of_collectives`, with the
  elections' facts of every consistent execution (`ElectOk`, and `ElectOrdinal` from the full
  masks, `elect_full`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Cross
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- Two launched threads with one warp key are in one warp. -/
theorem sameWarp_of_key {g h : Nat} (hg : g < L.threads) (hh : h < L.threads)
    (hk : warpKey L g = warpKey L h) : SameWarp L g h := by
  simp only [warpKey, ctaOf, warpOf, Prod.mk.injEq] at hk
  exact ⟨⟨hg, hh, hk.1⟩, hk.2⟩

/-! ### Polls -/

/-- Two lanes of a warp polling at one position in one round poll one object with one parity
(per role: the state at a poll is fixed by the position and the round). -/
@[expose] def PollAgree (L : Launch) (X : Execution) : Prop :=
  ∀ {g h k k' pc p p' : Nat} {m m' : Loc} {ok ok' acq acq' : Bool} {sc sc' : MbarScope}
    {d d' : ThreadD}, SameWarp L g h → St L X g k = some (some d) →
    St L X h k' = some (some d') → X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩ →
    X.get (h, k') = some ⟨pc, .wait m' p' ok' acq' sc'⟩ →
    pollRound pc ((X.tr g).take k) = pollRound pc ((X.tr h).take k') → m = m' ∧ p % 2 = p' % 2

/-- **The object and the parity of a poll are a function of the warp, the position and the
poll's round.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.WarpSyncFacts_poll_round
    (_hpre : Pre P L mem0) (_hX : Consistent L kernel asms mem0 X)
    (_ht : V5.Frame.Tracked (code L) X) (hagree : PollAgree L X) :
    ∃ R : Nat × Nat → Nat → Nat → Loc × Nat,
      ∀ {g k pc : Nat} {m : Loc} {p : Nat} {ok acq : Bool} {sc : MbarScope} {d : ThreadD},
        g < L.threads → St L X g k = some (some d) →
        X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩ →
        R (warpKey L g) pc (pollRound pc ((X.tr g).take k)) = (m, p % 2) := by
  have : Inhabited (Loc × Nat) := ⟨(⟨.shared, 0, 0⟩, 0)⟩
  obtain ⟨F, hF⟩ := exists_fun_of_agree (warpKey L)
    (fun g (a : Nat × Nat) (b : Loc × Nat) => ∃ k m p ok acq sc d, g < L.threads ∧
      St L X g k = some (some d) ∧ X.get (g, k) = some ⟨a.1, .wait m p ok acq sc⟩ ∧
      pollRound a.1 ((X.tr g).take k) = a.2 ∧ b = (m, p % 2))
    (by
      rintro g h ⟨pc, r⟩ b b' hk ⟨k, m, p, ok, acq, sc, d, hg, hσ, he, hr, rfl⟩
        ⟨k', m', p', ok', acq', sc', d', hh, hσ', he', hr', rfl⟩
      obtain ⟨h1, h2⟩ := hagree (sameWarp_of_key hg hh hk) hσ hσ' he he' (hr.trans hr'.symm)
      rw [h1, h2])
  exact ⟨fun key pc r => F key (pc, r), fun {g k pc m p ok acq sc d} hg hσ he =>
    hF ⟨k, m, p, ok, acq, sc, d, hg, hσ, he, rfl, rfl⟩⟩

/-- The rendezvous positions' collectives (`rdvSites`, EXT-DEPENDENCY-ORDER): an ordinal fixed by
the warp, the position and the round, performed by each lane after its poll of the round when
another lane of its warp polls the position in a later round, and before each poll of a later
round (per role: the MMA and loader warps' elections and shuffles). -/
@[expose] def PollColl (L : Launch) (X : Execution) : Prop :=
  ∃ C : Nat × Nat → Nat → Nat → Bool × Nat,
    (∀ {g h k k' pc m m' p p' ok ok' acq acq' sc sc'}, g < L.threads → h < L.threads →
      g ≠ h → SameWarp L g h → X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩ →
      X.get (h, k') = some ⟨pc, .wait m' p' ok' acq' sc'⟩ →
      rdvPos (pc + 1) = true →
      pollRound pc ((X.tr g).take k) < pollRound pc ((X.tr h).take k') →
      ∃ a, k < a ∧ CollAt X g a (C (warpKey L g) pc (pollRound pc ((X.tr g).take k)))) ∧
    (∀ {g k pc m p ok acq sc r}, g < L.threads →
      X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩ →
      rdvPos (pc + 1) = true →
      r < pollRound pc ((X.tr g).take k) → ∃ b, b < k ∧ CollAt X g b (C (warpKey L g) pc r))

/-- At the other positions followed by a poll branch (a guarded `bra.uni` on the poll's predicate;
the MMA warp's inner P-ready polls are followed by a plain `@p bra`), two lanes' polls of
different rounds are ordered in the execution-dependency order (`PollBefore`), except polls of
one object at the poll branches `Assumptions.pollAgree` selects (per role: the softmax warps'
`bar.warp.sync`, and the phases the correction warps wait on; the store warp's polls are all
exempt, `Cross.PollRest_store`). -/
@[expose] def PollRest (L : Launch) (X : Execution) : Prop :=
  ∀ g h k k' pc m m' p p' ok ok' acq acq' sc sc', g < L.threads → h < L.threads →
    g ≠ h → SameWarp L g h → X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩ →
    X.get (h, k') = some ⟨pc, .wait m' p' ok' acq' sc'⟩ →
    V5.pollBranch kernel (pc + 1) = true →
    rdvPos (pc + 1) = false →
    (m ≠ m' ∨ Assumptions.all.any (·.uniPoll (pc + 1)) = false) →
    pollRound pc ((X.tr g).take k) < pollRound pc ((X.tr h).take k') →
    PollBefore L kernel X (g, k) (h, k')

/-- **Two distinct lanes of a warp polling at one position in different rounds are met**, when
they poll different objects or at a branch no assumption selects. -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.WarpSyncFacts_poll_order
    (_hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (_ht : V5.Frame.Tracked (code L) X) (hc : PollColl L X) (hr : PollRest L X) :
    PollRounds L kernel Assumptions.all X := by
  obtain ⟨C, hafter, hbefore⟩ := hc
  exact PollRounds.of_collectives hX
    (electOrdinal hX (ElectMutual.of_full fun he => elect_full hX he)) rdvPos (warpKey L)
    warpKey_eq C hafter hbefore hr

/-! ### Warp-collective `tcgen05` events -/

/-- The `n`-th warp-collective `tcgen05` events of two lanes of a warp are at one position with
one static part (per role: the lanes run the same sites with warp-uniform operands). -/
@[expose] def TcAgree (L : Launch) (X : Execution) : Prop :=
  ∀ {g h k k' pc pc' n : Nat} {kd kd' : TcKind} {d d' : ThreadD}, SameWarp L g h →
    St L X g k = some (some d) → St L X h k' = some (some d') →
    X.get (g, k) = some ⟨pc, .tc kd⟩ → X.get (h, k') = some ⟨pc', .tc kd'⟩ →
    X.TcK (g, k) n → X.TcK (h, k') n → pc = pc' ∧ tcStatic kd = tcStatic kd'

/-- **The position and the operands of the `n`-th warp-collective `tcgen05` event of a lane are a
function of the warp and `n`.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.WarpSyncFacts_tc_seq
    (_hpre : Pre P L mem0) (_hX : Consistent L kernel asms mem0 X)
    (_ht : V5.Frame.Tracked (code L) X) (hagree : TcAgree L X) :
    ∃ F : Nat × Nat → Nat → Nat × TcKind,
      ∀ {g k pc n : Nat} {kd : TcKind} {d : ThreadD}, g < L.threads →
        St L X g k = some (some d) → X.get (g, k) = some ⟨pc, .tc kd⟩ → X.TcK (g, k) n →
        F (warpKey L g) n = (pc, tcStatic kd) := by
  have : Inhabited (Nat × TcKind) := ⟨(0, .waitLd)⟩
  obtain ⟨F, hF⟩ := exists_fun_of_agree (warpKey L)
    (fun g (n : Nat) (b : Nat × TcKind) => ∃ k pc kd d, g < L.threads ∧
      St L X g k = some (some d) ∧ X.get (g, k) = some ⟨pc, .tc kd⟩ ∧ X.TcK (g, k) n ∧
      b = (pc, tcStatic kd))
    (by
      rintro g h n b b' hk ⟨k, pc, kd, d, hg, hσ, he, hK, rfl⟩
        ⟨k', pc', kd', d', hh, hσ', he', hK', rfl⟩
      obtain ⟨h1, h2⟩ := hagree (sameWarp_of_key hg hh hk) hσ hσ' he he' hK hK'
      rw [h1, h2])
  exact ⟨F, fun {g k pc n kd d} hg hσ he hK => hF ⟨k, pc, kd, d, hg, hσ, he, hK, rfl⟩⟩

/-- Two lanes of a warp exit with one count of warp-collective `tcgen05` events. -/
@[expose] def TcExitAgree (L : Launch) (X : Execution) : Prop :=
  ∀ {g h k k' pc pc' : Nat} {d d' : ThreadD}, SameWarp L g h →
    St L X g k = some (some d) → St L X h k' = some (some d') →
    X.get (g, k) = some ⟨pc, .exit⟩ → X.get (h, k') = some ⟨pc', .exit⟩ →
    ((X.tr g).take k).countP isTcColl = ((X.tr h).take k').countP isTcColl

/-- A lane at its exit has made more warp-collective `tcgen05` events than the ordinal of any
such event of a lane of its warp. -/
@[expose] def TcExitAbove (L : Launch) (X : Execution) : Prop :=
  ∀ {g h k k' pc n : Nat} {d d' : ThreadD}, SameWarp L g h →
    St L X g k = some (some d) → St L X h k' = some (some d') →
    X.get (h, k') = some ⟨pc, .exit⟩ → X.TcK (g, k) n →
    n < ((X.tr h).take k').countP isTcColl

/-- **A lane performs fewer warp-collective `tcgen05` events than a number fixed by its warp, and
has performed at least that many when it exits.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.WarpSyncFacts_tc_count
    (_hpre : Pre P L mem0) (_hX : Consistent L kernel asms mem0 X)
    (_ht : V5.Frame.Tracked (code L) X) (hagree : TcExitAgree L X) (habove : TcExitAbove L X) :
    ∃ T : Nat × Nat → Nat,
      (∀ {g k n : Nat} {d : ThreadD}, g < L.threads → St L X g k = some (some d) →
        X.TcK (g, k) n → n < T (warpKey L g)) ∧
      (∀ {g k pc : Nat} {d : ThreadD}, g < L.threads → St L X g k = some (some d) →
        X.get (g, k) = some ⟨pc, .exit⟩ →
        T (warpKey L g) ≤ ((X.tr g).take k).countP isTcColl) := by
  obtain ⟨T, h1, h2⟩ := exists_bound_of_exit (warpKey L) L.threads
    (fun g o => ∃ k d, St L X g k = some (some d) ∧ X.TcK (g, k) o)
    (fun g => (X.tr g).length + 1)
    (by
      rintro g o - ⟨k, d, -, ⟨ev, he, -⟩, hc⟩
      have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
      have : ((X.tr g).take k).countP isTcColl ≤ k :=
        (List.countP_le_length).trans (by simp)
      simp only at hc
      omega)
    (fun g c => ∃ k pc d, St L X g k = some (some d) ∧ X.get (g, k) = some ⟨pc, .exit⟩ ∧
      c = ((X.tr g).take k).countP isTcColl)
    (by
      rintro g h c c' hg hh hk ⟨k, pc, d, hσ, he, rfl⟩ ⟨k', pc', d', hσ', he', rfl⟩
      exact hagree (sameWarp_of_key hg hh hk) hσ hσ' he he')
    (by
      rintro g h c o hg hh hk ⟨k', pc, d', hσ', he', rfl⟩ ⟨k, d, hσ, hK⟩
      exact habove (sameWarp_of_key hg hh hk) hσ hσ' he' hK)
  exact ⟨T, fun {g k n d} hg hσ hK => h1 hg ⟨k, d, hσ, hK⟩,
    fun {g k pc d} hg hσ he => h2 hg ⟨k, pc, d, hσ, he, rfl⟩⟩

/-! ### Named-barrier events -/

/-- Two lanes of a warp make the same named-barrier event as their `n`-th (per role: the
softmax, correction and MMA lanes of a warp pass the same barrier sites with warp-uniform
ids). -/
@[expose] def BarAgree (L : Launch) (X : Execution) : Prop :=
  ∀ {g h i j : Nat} {x y : Event}, SameWarp L g h → X.get (g, i) = some x →
    X.get (h, j) = some y → Execution.isBar x = true → Execution.isBar y = true →
    ((X.tr g).take i).countP Execution.isBar = ((X.tr h).take j).countP Execution.isBar → x = y

/-- The `n`-th entry of a filtered list is an entry with `n` selected entries before it. -/
theorem filter_entry {α : Type} {p : α → Bool} {l : List α} {n : Nat} {x : α}
    (h : (l.filter p)[n]? = some x) :
    ∃ i, l[i]? = some x ∧ p x = true ∧ (l.take i).countP p = n := by
  have hn : n < (l.take l.length).countP p := by
    rw [List.take_length, List.countP_eq_length_filter]
    exact (List.getElem?_eq_some_iff.mp h).1
  obtain ⟨b, -, y, hy, hp, hc⟩ := nth_countP hn
  have hf := NamedBar.getElem_filter_countP hy hp
  rw [hc, h] at hf
  cases hf
  exact ⟨b, hy, hp, hc⟩

/-- **The lanes of a warp make the same named-barrier events in the same order.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.StatsFacts_bar_warp
    (_hpre : Pre P L mem0) (_hX : Consistent L kernel asms mem0 X)
    (_ht : V5.Frame.Tracked (code L) X) (hagree : BarAgree L X) : NamedBar.WarpBars L X := by
  intro g h hw
  refine prefix_of_agree fun n x y hx hy => ?_
  obtain ⟨i, hi, hpi, hci⟩ := filter_entry hx
  obtain ⟨j, hj, hpj, hcj⟩ := filter_entry hy
  exact hagree hw hi hj hpi hpj (hci.trans hcj.symm)

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Cross

-- ===== from FactsWarpColl =====
/-! # The lanes of a warp at the warp collectives (`WarpCollFacts.exit`, `lag`)

* `exit`: lanes exit with one count of warp collectives, above the count of every lane of the
  warp at a warp collective (`WarpExitAgree`, `WarpExitAbove`), so a bound fixed by the warp
  exists (`exists_bound_of_exit`).
* `lag`: the warp collectives' schedule (`WarpSched`: a `CollSched` of `V5.Progress.isWarpColl` with
  strict clauses at the trace's end, for a stopped machine and between ordinals) places every lane
  that has made at most `n` warp collectives, and is not at its `n`-th, before the time `S key n` of
  a lane at its `n`-th; the positivity of that time is `WarpLagPos`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Cross
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The warp collectives' schedule of each warp, with its strict clauses (per role: the prologue's,
the loader's, the MMA warp's, the softmax and correction warps' collective sites). -/
structure WarpSched (L : Launch) (X : Execution) (S : Nat × Nat → Nat → Nat) : Prop where
  sched : V5.Progress.CollSched (timed L) X V5.Progress.isWarpColl (warpKey L) (fun _ => True) S
  /-- A state at the trace's end at a warp collective is at the collective's time. -/
  endAt : ∀ {g : Nat} {d : ThreadD}, g < L.threads → St L X g (X.tr g).length = some (some d) →
    nextKind d = .warp → stateTime L g d = S (warpKey L g) ((X.tr g).countP V5.Progress.isWarpColl)
  /-- A state at the trace's end at no warp collective is earlier than the next one. -/
  endLt : ∀ {g : Nat} {d : ThreadD}, g < L.threads → St L X g (X.tr g).length = some (some d) →
    nextKind d ≠ .warp → stateTime L g d < S (warpKey L g) ((X.tr g).countP V5.Progress.isWarpColl)
  /-- A machine stopped at an event other than a warp collective is earlier than the next one,
  by more than one. -/
  stopLt : ∀ {g : Nat} {d : ThreadD} {e : Event}, g < L.threads →
    St L X g (X.tr g).length = none → St L X g ((X.tr g).length - 1) = some (some d) →
    X.get (g, (X.tr g).length - 1) = some e → V5.Progress.isWarpColl e = false →
    stateTime L g d + 1 < S (warpKey L g) ((X.tr g).countP V5.Progress.isWarpColl)
  /-- Consecutive collectives are more than one apart. -/
  gap : ∀ c n, S c n + 1 < S c (n + 1)

/-- The positivity clause of `lag` (prologue package: a lane at its `n`-th warp collective with a
lagging lane of its warp is past the first state). -/
@[expose] def WarpLagPos (L : Launch) (X : Execution) : Prop :=
  ∀ {g h : Nat} {d : ThreadD}, g < L.threads → h < L.threads → SameWarp L g h →
    St L X g (X.tr g).length = some (some d) → nextKind d = .warp →
    (X.tr h).countP V5.Progress.isWarpColl ≤ (X.tr g).countP V5.Progress.isWarpColl →
    ¬ ((X.tr h).countP V5.Progress.isWarpColl = (X.tr g).countP V5.Progress.isWarpColl ∧
      ∃ d', St L X h (X.tr h).length = some (some d') ∧ nextKind d' = .warp) →
    0 < stateTime L g d

/-- **`WarpCollFacts.lag`.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.WarpCollFacts_lag {S : Nat × Nat → Nat → Nat}
    (hs : WarpSched L X S) (hpos : WarpLagPos L X) :
    ∀ {g h : Nat} {d : ThreadD}, g < L.threads → h < L.threads → SameWarp L g h →
      St L X g (X.tr g).length = some (some d) → nextKind d = .warp →
      (X.tr h).countP V5.Progress.isWarpColl ≤ (X.tr g).countP V5.Progress.isWarpColl →
      ¬ ((X.tr h).countP V5.Progress.isWarpColl = (X.tr g).countP V5.Progress.isWarpColl ∧
        ∃ d', St L X h (X.tr h).length = some (some d') ∧ nextKind d' = .warp) →
      0 < stateTime L g d ∧ endTime L X h < stateTime L g d := by
  intro g h d hg hh hw hσ hk hc hn
  have hp := hpos hg hh hw hσ hk hc hn
  refine ⟨hp, ?_⟩
  have hkey := warpKey_eq hw
  rw [hs.endAt hg hσ hk, hkey] at hp ⊢
  rcases Nat.lt_or_ge ((X.tr h).countP V5.Progress.isWarpColl)
      ((X.tr g).countP V5.Progress.isWarpColl) with hlt
      | hge
  · exact (V5.Progress.threadTime_le_sched hs.sched hh trivial).trans_lt (V5.Progress.sched_lt
      hs.sched.mono _ hlt)
  have heq : (X.tr h).countP V5.Progress.isWarpColl =
      (X.tr g).countP V5.Progress.isWarpColl := by omega
  rw [← heq] at hp ⊢
  unfold V5.Progress.threadTime; dsimp only [timed]
  split
  · rename_i d' hσ'
    exact hs.endLt hh hσ' fun hk' => hn ⟨heq, d', hσ', hk'⟩
  · exact hp
  · rename_i hσ0
    split
    · rename_i d' hσ'
      have hlen := V5.Progress.len_pos_of_stop hσ0
      have hj : (X.tr h).length - 1 < (X.tr h).length := by omega
      have he : X.get (h, (X.tr h).length - 1) = some (X.tr h)[(X.tr h).length - 1] :=
        List.getElem?_eq_getElem hj
      have hsp := V5.Progress.split_last (X := X) (g := h) hlen
      cases hpe : V5.Progress.isWarpColl (X.tr h)[(X.tr h).length - 1]
      · exact hs.stopLt hh hσ0 hσ' he hpe
      · have h1 : stateTime L _ _ = _ := hs.sched.atEv hh trivial hσ' he hpe
        have h2 := congrArg (List.countP V5.Progress.isWarpColl) hsp
        rw [List.countP_append] at h2
        simp only [List.countP_singleton, hpe] at h2
        simp at h2
        rw [h2, h1]
        exact hs.gap _ _
    · exact hp

/-- Two lanes of a warp exit with one count of warp collectives. -/
@[expose] def WarpExitAgree (L : Launch) (X : Execution) : Prop :=
  ∀ {g h k k' pc pc' : Nat} {d d' : ThreadD}, SameWarp L g h →
    St L X g k = some (some d) → St L X h k' = some (some d') →
    X.get (g, k) = some ⟨pc, .exit⟩ → X.get (h, k') = some ⟨pc', .exit⟩ →
    ((X.tr g).take k).countP V5.Progress.isWarpColl =
      ((X.tr h).take k').countP V5.Progress.isWarpColl

/-- A lane at its exit has made more warp collectives than a lane of its warp at a warp
collective. -/
@[expose] def WarpExitAbove (L : Launch) (X : Execution) : Prop :=
  ∀ {g h k pc : Nat} {d d' : ThreadD}, SameWarp L g h →
    St L X g (X.tr g).length = some (some d) → nextKind d = .warp →
    St L X h k = some (some d') → X.get (h, k) = some ⟨pc, .exit⟩ →
    (X.tr g).countP V5.Progress.isWarpColl < ((X.tr h).take k).countP V5.Progress.isWarpColl

/-- **`WarpCollFacts.exit`.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.WarpCollFacts_exit (hagree : WarpExitAgree L X)
    (habove : WarpExitAbove L X) :
    ∃ T : Nat × Nat → Nat,
      (∀ {g : Nat} {d : ThreadD}, g < L.threads → St L X g (X.tr g).length = some (some d) →
        nextKind d = .warp → (X.tr g).countP V5.Progress.isWarpColl < T (warpKey L g)) ∧
      (∀ {g k pc : Nat} {d : ThreadD}, g < L.threads → St L X g k = some (some d) →
        X.get (g, k) = some ⟨pc, .exit⟩ →
        T (warpKey L g) ≤ ((X.tr g).take k).countP V5.Progress.isWarpColl) := by
  obtain ⟨T, h1, h2⟩ := exists_bound_of_exit (warpKey L) L.threads
    (fun g o => ∃ d, St L X g (X.tr g).length = some (some d) ∧ nextKind d = .warp ∧
      o = (X.tr g).countP V5.Progress.isWarpColl)
    (fun g => (X.tr g).length + 1)
    (by
      rintro g o - ⟨d, -, -, rfl⟩
      have := List.countP_le_length (p := V5.Progress.isWarpColl) (l := X.tr g)
      omega)
    (fun g c => ∃ k pc d, St L X g k = some (some d) ∧ X.get (g, k) = some ⟨pc, .exit⟩ ∧
      c = ((X.tr g).take k).countP V5.Progress.isWarpColl)
    (by
      rintro g h c c' hg hh hk ⟨k, pc, d, hσ, he, rfl⟩ ⟨k', pc', d', hσ', he', rfl⟩
      exact hagree (sameWarp_of_key hg hh hk) hσ hσ' he he')
    (by
      rintro g h c o hg hh hk ⟨k, pc, d', hσ', he', rfl⟩ ⟨d, hσ, hkd, rfl⟩
      exact habove (sameWarp_of_key hg hh hk) hσ hkd hσ' he')
  exact ⟨T, fun {g d} hg hσ hk => h1 hg ⟨d, hσ, hk, rfl⟩,
    fun {g k pc d} hg hσ he => h2 hg ⟨k, pc, d, hσ, he, rfl⟩⟩

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Cross

-- ===== from FactsSchedBase =====
/-! # Collective schedules from the roles' counts and site tables

A collective schedule (`Cross.CollSched`) of the events `p` follows from three facts of the
threads' machine states and one of the schedule:

* the events `p` before a state are a function `C g d` of the state (a conjunct of the role's run
  invariant, `roleJ`);
* the event fired from a state is one of `p` exactly when the state's site is a collective site
  (`isP g d`: the site's kind, `nextKind`, or its barrier);
* a state at a collective site has time `S (key g) (C g d)`, a state at another site an earlier
  time (the site tables against the schedule);
* `S` increases with the ordinal.

The first two hold at every followed state of a thread, the state at the trace's end included,
when no site of a machine has an undefined-behaviour template (`Cross.SitesTmplOk`): the run then
continues after its last event (`state_facts`), and a fired event has its site's kind
(`kind_isWarpColl`, `kind_isTcColl`, `kind_isTmemOp`, `kind_bar`). `V5.Progress.collSched_of`
assembles the schedule. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Sched
open PTX PTX.Proof PTX.Flow Cross PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-! ### The kind of a fired event -/

/-- A named-barrier event. -/
@[expose] def isBar (e : Event) : Bool :=
  match e.kind with
  | .bar .. => true
  | _ => false

/-- The kinds of the warp-collective `tcgen05` events. -/
@[expose] def tcKind (k : NextKind) : Bool := k == .tmem || k == .tcLoad || k == .tcStore

/-- An event fired from a template of kind `k` is a warp collective, a warp-collective `tcgen05`
event, a paired Tensor Memory operation or a named-barrier event as `k` says. -/
theorem fires_kind {pc : Nat} {k : NextKind} {m : Tmpl} {e : Event} {o : Option TState}
    (hk : KindTmpl k m) (hf : Fires pc m e o) :
    V5.Progress.isWarpColl e = (k == .warp) ∧ isTcColl e = tcKind k ∧
      Tmem.Pair.isTmemOp e = (k == .tmem) ∧ isBar e = (k == .bar) := by
  cases k <;> simp only [KindTmpl] at hk
  all_goals (try casesm* _ ∨ _, ∃ _, _, _ ∧ _)
  all_goals subst_vars
  all_goals simp only [Fires] at hf
  all_goals (try casesm* _ ∨ _, ∃ _, _, _ ∧ _)
  all_goals subst_vars
  all_goals simp [V5.Progress.isWarpColl, isTcColl, Tmem.Pair.isTmemOp, isBar, tcKind]

/-! ### The schedule -/

/-- The role of a thread's state is its warp's. -/
theorem role_cases {g : Nat} {d : ThreadD} (hw : ∀ r, d = .inr r → r.kind.Warp (warpOf L g)) :
    (∃ p, d = .inl p) ∨
      (warpOf L g = 15 ∧ ∃ s, d = .inr (.idle s)) ∨
      (warpOf L g = 14 ∧ ∃ l, d = .inr (.loader l)) ∨
      (warpOf L g = 12 ∧ ∃ m, d = .inr (.mma m)) ∨
      (warpOf L g = 13 ∧ ∃ s, d = .inr (.store s)) ∨
      (warpOf L g < 8 ∧ ∃ s, d = .inr (.softmax s)) ∨
      (8 ≤ warpOf L g ∧ warpOf L g < 12 ∧ ∃ c, d = .inr (.corr c)) := by
  rcases d with p | r
  · exact .inl ⟨p, rfl⟩
  · have h := hw r rfl
    cases r <;> simp only [Role.kind, RoleKind.Warp] at h
    · exact .inr (.inl ⟨h, _, rfl⟩)
    · exact .inr (.inr (.inl ⟨h, _, rfl⟩))
    · exact .inr (.inr (.inr (.inl ⟨h, _, rfl⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨h, _, rfl⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨h, _, rfl⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨h.1, h.2, _, rfl⟩)))))

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X) (hok : SitesTmplOk L)
include hpre hX ht hok

omit ht in
/-- **An event fired from a followed state has its site's kind.** -/
theorem fired_kind {g k : Nat} {d : ThreadD} {e : Event} (hg : g < L.threads)
    (hσ : St L X g k = some (some d)) (he : X.get (g, k) = some e) :
    V5.Progress.isWarpColl e = (nextKind d == .warp) ∧ isTcColl e = tcKind (nextKind d) ∧
      Tmem.Pair.isTmemOp e = (nextKind d == .tmem) ∧ isBar e = (nextKind d == .bar) := by
  have hC : ∀ g < L.threads, (code L g).Sound := fun _ hg => sound hpre hg
  obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := V5.Frame.fired_site hC hX he hσ (.inl rfl)
  rcases tmpl_kind hat hc with ⟨f, hub⟩ | hk
  · exact absurd hub (hok g hg d t ins hat hinv hc f)
  · exact fires_kind hk hf

omit ht in
/-- An event of a thread fires from the state before it, which, when followed, is a state of the
run with the machine's invariant. -/
theorem last_step {g : Nat} {d : ThreadD} (hg : g < L.threads)
    (hσ : St L X g (X.tr g).length = some (some d)) (hl : 0 < (X.tr g).length)
    {d0 : ThreadD} (hσ0 : St L X g ((X.tr g).length - 1) = some (some d0)) :
    ∃ t ins u, (code L g).AtD d0 t ∧ (code L g).inv d0 ∧
      kernel.code[(code L g).pc d0]? = some ins ∧
      Fires ((code L g).pc d0) (eventTmpl asms L g t ins.op) (X.tr g)[(X.tr g).length - 1]
        (some u) ∧ (code L g).next d0 (X.tr g)[(X.tr g).length - 1] = some (some d) := by
  have hC : ∀ g < L.threads, (code L g).Sound := fun _ hg => sound hpre hg
  have hk : (X.tr g).length - 1 < (X.tr g).length := by omega
  have hget : X.get (g, (X.tr g).length - 1) = some (X.tr g)[(X.tr g).length - 1] :=
    List.getElem?_eq_getElem hk
  have hsucc := V5.Frame.stateAt_succ (C := code L) (X := X) (g := g) (k := (X.tr g).length - 1)
    hget
  have hσ0' : V5.Frame.stateAt (code L) X g ((X.tr g).length - 1) = some (some d0) := hσ0
  rw [Nat.sub_add_cancel hl, hσ0'] at hsucc
  change St L X g (X.tr g).length = (code L g).next d0 _ at hsucc
  rw [hσ] at hsucc
  obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := V5.Frame.fired_site hC hX hget hσ0 (.inl rfl)
  cases o with
  | some u => exact ⟨t, ins, u, hat, hinv, hc, hf, hsucc.symm⟩
  | none =>
    exfalso
    rcases fires_none_ends hf with ⟨f, hk'⟩ | hk'
    · exact hok g hg d0 t ins hat hinv hc f (fires_ub hf hk')
    · have hget' : X.get (g, (X.tr g).length - 1) =
          some ⟨(X.tr g)[(X.tr g).length - 1].pc, .exit⟩ := by
        rw [hget, ← hk']
      rw [Lag.next_exit_pc (Lag.exit_pc hpre hX hget' hσ0)] at hsucc
      cases hsucc

/-- **A followed state of a thread**, before an event or at the trace's end, has the roles' run
invariant of the events before it, the machine's invariant and its warp's role. -/
theorem state_facts {g k : Nat} {d : ThreadD} (hg : g < L.threads) (hk : k ≤ (X.tr g).length)
    (hσ : St L X g k = some (some d)) :
    roleJ L g d ((X.tr g).take k) ∧ (code L g).inv d ∧
      ∀ r, d = .inr r → r.kind.Warp (warpOf L g) := by
  have hC : ∀ g < L.threads, (code L g).Sound := fun _ hg => sound hpre hg
  have htr := V5.Frame.trace (C := code L) hC hX hg
  have hwarp : ∀ r, d = .inr r → r.kind.Warp (warpOf L g) := by
    intro r hr
    subst hr
    exact role_warp_run hpre hg htr k r hσ
  rcases Nat.lt_or_ge k (X.tr g).length with hlt | hge
  · have hget : X.get (g, k) = some (X.tr g)[k] := List.getElem?_eq_getElem hlt
    obtain ⟨t, ins, o, -, hinv, -, -⟩ := V5.Frame.fired_site hC hX hget hσ (.inl rfl)
    exact ⟨RunInv.holds hpre hX hg (roleJ_run hpre hg) hlt hσ, hinv, hwarp⟩
  have hk' : k = (X.tr g).length := by omega
  subst hk'
  refine ⟨?_, ?_, hwarp⟩
  · rw [List.take_length]
    by_cases hl : (X.tr g).length = 0
    · have h0 : X.tr g = [] := List.length_eq_zero_iff.mp hl
      have hi : St L X g (X.tr g).length = some (some (code L g).init) := by
        rw [hl]; exact V5.Frame.stateAt_zero
      rw [hσ] at hi
      cases hi
      rw [h0]
      exact (roleJ_run hpre hg).init
    · obtain ⟨d0, hσ0⟩ := V5.Frame.stateAt_live (C := code L) ht hg hσ (Nat.sub_le _ 1)
      obtain ⟨t, ins, u, hat, hinv, hc, hf, hn⟩ := last_step hpre hX hok hg hσ (by omega) hσ0
      have hJ := RunInv.holds hpre hX hg (roleJ_run hpre hg) (by omega) hσ0
      have h := (roleJ_run hpre hg).step hJ hat hinv hc hf hn
      rwa [← List.take_succ_eq_append_getElem (by omega), Nat.sub_add_cancel (by omega),
        List.take_length] at h
  · obtain ⟨o, hr⟩ := hX.thr g hg
    cases o with
    | some u =>
      obtain ⟨t', -, -, hinv⟩ := SiteMachine.end_site (hC g hg) hr
        (by rw [← V5.Frame.stateAt_end]; exact hσ) (.inl rfl)
      exact hinv
    | none =>
      exfalso
      obtain ⟨e, he, hk⟩ := run_ended_last hr
      have hl : 0 < (X.tr g).length := by
        cases h : X.tr g with
        | nil => rw [h] at he; cases he
        | cons _ _ => simp
      have hge : (X.tr g)[(X.tr g).length - 1] = e := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at he
        exact Option.some.inj he
      obtain ⟨d0, hσ0⟩ := V5.Frame.stateAt_live (C := code L) ht hg hσ (Nat.sub_le _ 1)
      obtain ⟨t, ins, u, -, -, -, hf, -⟩ := last_step hpre hX hok hg hσ hl hσ0
      rw [hge] at hf
      cases fires_end_none hf hk

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Sched

-- ===== from FactsSchedMma =====
/-! # The MMA warp's paired Tensor Memory schedule (`Cross.TmemSched`)

The MMA warp's paired Tensor Memory operations are its allocation (time `allocT`), its
relinquishment and its deallocation (`mmaTail … 0`, `mmaTail … 22`): before a site there are
`Mma.tmemA` of them (`Counts.tmem`). The schedule `tmemS n T k` is the time of the `k`-th, a
time far in the tail after the third. Every other site of the MMA warp is earlier than its next
operation: the fixed sites before the item loop are below `base`, every item site is in a slot of
an item of the cluster (`time_item`), before the tail, and the exit stage is ordered by its offsets.
The two CTAs of a cluster run the same items, so the schedule of the warps 12 of a pair is a
function of the cluster (`Tk`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Sched
open PTX PTX.Proof PTX.Flow Cross Progress.Time PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The items of cluster `c`. -/
@[expose] def Tk (L : Launch) (c : Nat) : Nat := StaticSchedule.count (Work.G L) (totOf L) c

theorem T_eq (L : Launch) (g : Nat) : Work.T L g = Tk L (L.clusterOfCta (ctaOf L g)) := rfl

theorem T_eq_pair (hpre : Pre P L mem0) (g : Nat) : Work.T L g = Tk L (ctaOf L g / 2) := by
  rw [T_eq]
  simp only [Launch.oneDim_clusterOfCta hpre.oneDimLaunch.1, hpre.cluster]

/-! ### The MMA warp's times -/

theorem mmaOff_lt (s : Mma.Site) : mmaOff s < 300 := by
  cases s <;> (repeat' (first | revert ‹Fin _› | revert ‹Bool›)) <;> decide

theorem Mma.time_item_eq {n T : Nat} (d : Mma.D) (hs : Mma.ItemSite d.site) :
    mma n T d = mmaAt n d.i (if Mma.region d.site = 1 then 0 else if Mma.region d.site = 2 then
      d.t + 1 else n) (mmaOff d.site) := by
  unfold mma
  split
  case h_13 => split_ifs <;> rfl
  all_goals simp_all [Mma.ItemSite]

/-- **An item site of the MMA warp is in a slot of an item of the cluster**: after every fixed
time, before the tail. -/
theorem Mma.time_item (hpre : Pre P L mem0) {g : Nat} {d : Mma.D} (hi : Mma.Inv L g d)
    (hs : Mma.ItemSite d.site) :
    base ≤ mma (Work.n L) (Work.T L g) d ∧
      mma (Work.n L) (Work.T L g) d < tailTime (Work.n L) (Work.T L g) 0 := by
  have hIt : d.i < Work.T L g := (Work.mma_work_lt hpre).mp (hi.i hs).1
  have htrip := hi.trip
  have ho := mmaOff_lt d.site
  rw [Mma.time_item_eq d hs]
  have hsl : (if Mma.region d.site = 1 then 0 else if Mma.region d.site = 2 then d.t + 1
      else Work.n L) ≤ Work.n L := by
    unfold Mma.TripOk at htrip
    split_ifs with h1 h2
    · omega
    · simp only [h2] at htrip
      have : Mma.trips L = Work.n L := rfl
      omega
    · omega
  refine ⟨?_, ?_⟩
  · exact Progress.Time.base_le
  · exact Progress.Time.lt_tail hsl hIt (by simp only [bandM, span]; omega)

/-! ### The paired Tensor Memory schedule -/

/-- The time of the MMA warp's `k`-th paired Tensor Memory operation. -/
@[expose] def tmemS (n T : Nat) : Nat → Nat
  | 0 => allocT
  | 1 => mmaTail n T 0
  | 2 => mmaTail n T 22
  | k + 3 => mmaTail n T (100 + k)

theorem tmemS_mono (n T k : Nat) : tmemS n T k < tmemS n T (k + 1) := by
  match k with
  | 0 => simp only [tmemS, mmaTail, tailTime]; exact Progress.Time.fixed_lt (by decide)
  | 1 => exact Progress.Time.tail_lt (by decide)
  | 2 => exact Progress.Time.tail_lt (by decide)
  | k + 3 => exact Progress.Time.tail_lt (by omega)

theorem Mma.item_tmemA {s : Mma.Site} (hs : Mma.ItemSite s) : Mma.tmemA s = 1 ∧
    mmaKind s ≠ .tmem := by
  cases s <;> simp_all [Mma.ItemSite, Mma.tmemA, mmaKind]

/-- **The MMA warp's sites against its paired Tensor Memory schedule.** -/
theorem Mma.tmem_time (hpre : Pre P L mem0) {g : Nat} {d : Mma.D} (hi : Mma.Inv L g d) :
    (mmaKind d.site = .tmem →
      mma (Work.n L) (Work.T L g) d = tmemS (Work.n L) (Work.T L g) (Mma.tmemA d.site)) ∧
    (mmaKind d.site ≠ .tmem →
      mma (Work.n L) (Work.T L g) d < tmemS (Work.n L) (Work.T L g) (Mma.tmemA d.site)) := by
  by_cases hI : Mma.ItemSite d.site
  · obtain ⟨h1, h2⟩ := Mma.item_tmemA hI
    refine ⟨fun h => absurd h h2, fun _ => ?_⟩
    rw [h1]
    have := (Mma.time_item hpre hi hI).2
    exact this.trans (Progress.Time.tail_lt (by decide))
  · obtain ⟨s, i, t, b⟩ := d
    cases s <;> simp only [Mma.ItemSite, not_true_eq_false] at hI
    all_goals simp only [mma, Mma.tmemA, mmaKind, tmemS, ne_eq, reduceCtorEq, not_false_eq_true,
      not_true_eq_false, IsEmpty.forall_iff, forall_const, true_and, and_true]
    all_goals first
      | decide
      | exact Progress.Time.fixed_lt (by decide)
      | exact Progress.Time.tail_lt (by decide)

/-- The paired Tensor Memory operations before a state of warp 12. -/
@[expose] def tmemCnt : ThreadD → Nat
  | .inr (.mma m) => Mma.tmemA m.site
  | _ => 0

theorem prologue_not_tmem {es : List Event} (h : ∀ x ∈ es, Prologue.ProKind x.kind) :
    es.countP Tmem.Pair.isTmemOp = 0 := by
  refine List.countP_eq_zero.mpr fun x hx => ?_
  have := h x hx
  obtain ⟨pc, k⟩ := x
  cases k <;> simp_all [Prologue.ProKind, Tmem.Pair.isTmemOp]

theorem prologue_kind_ne_tmem (p : Prologue.D) : nextKind (.inl p) ≠ .tmem := by
  obtain ⟨s⟩ := p
  cases s <;> simp [nextKind, prologueKind]

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X) (hok : SitesTmplOk L)
include hpre hX ht hok

/-- **`Cross.TmemSched`.** -/
theorem tmemSched : TmemSched L X := by
  refine ⟨fun c k => tmemS (Work.n L) (Tk L c) k,
    V5.Progress.collSched_of (fun _ d => tmemCnt d) (fun _ d => nextKind d == .tmem) ?_ ?_ ?_
      (fun c k => tmemS_mono _ _ k)⟩
  · intro g k d hg hG hk hσ
    obtain ⟨hJ, -, hw⟩ := state_facts hpre hX ht hok hg hk hσ
    rcases role_cases hw with ⟨p, rfl⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ | ⟨-, m, rfl⟩ | ⟨hw', -⟩ |
        ⟨hw', -⟩ | ⟨hw', hw'', -⟩
    · exact prologue_not_tmem hJ.1
    all_goals (try omega)
    exact hJ.tmem
  · intro g k d e hg _ hσ he
    exact (fired_kind hpre hX hok hg hσ he).2.2.1
  · intro g k d hg hG hk hσ
    obtain ⟨-, hinv, hw⟩ := state_facts hpre hX ht hok hg hk hσ
    rcases role_cases hw with ⟨p, rfl⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ | ⟨-, m, rfl⟩ | ⟨hw', -⟩ |
        ⟨hw', -⟩ | ⟨hw', hw'', -⟩
    · have hne := prologue_kind_ne_tmem p
      refine ⟨fun h => absurd (beq_iff_eq.mp h) hne, fun _ => ?_⟩
      have := Progress.Time.prologue_lt_reg p.site
      simp only [stateTime, tmemCnt, tmemS]
      exact this.trans (by decide)
    all_goals (try omega)
    have h := Mma.tmem_time (g := g) (d := m) hpre (by simp at hinv; exact hinv.1)
    simp only [stateTime, tmemCnt, nextKind, beq_iff_eq, beq_eq_false_iff_ne]
    rw [← T_eq_pair hpre g]
    exact h

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Sched

-- ===== from FactsSchedSoftTc =====
/-! # The softmax warps' warp-collective `tcgen05` schedule

A softmax tile makes fourteen warp-collective `tcgen05` events, at fixed offsets of its slot in
the band of the warp's stage (`Time.softmax`): the four loads and their waits (`+4 … +18`), three
stores (`+24`, `+26`, `+28`), the first store wait (`+30`), the fourth store (`+34`) and the second
wait (`+36`). An item has `n` tiles, tile `τ` in slot `τ`; before a state there are
`14 n i + tcPos d` such events (`tcPos`: the tile's earlier events, fourteen per earlier tile).
The `c`-th event is event `c % 14` of the item's tile `m = c / 14` of the cluster's run, in global
slot `m + m / n` (`tcS`); past the cluster's items the schedule is in the tail, after every
softmax state. A state at a collective site is at its event's time; every other state is before
the next event: earlier in its slot, or the next tile is in a later slot (`next_tile`).

The count is the softmax package's (`SoftTcCount`, `Softmax.tcColl_sched`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Sched
open PTX PTX.Proof PTX.Flow Cross Progress.Time PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace Soft

/-- The warp-collective `tcgen05` events of the item before a softmax state. -/
@[expose] def tcPos (L : Launch) (d : Softmax.D) : Nat :=
  match d.site with
  | .setMaxReg | .bar0 | .statsW 0 | .statsW 3 | .barEnd | .exit => 0
  | .statsW 1 => 14
  | .statsW 2 => 14 * (d.t + 2)
  | .sW lp => 14 * softSlot d lp
  | .ld lp c => 14 * softSlot d lp + 2 * c.val
  | .ldW lp c => 14 * softSlot d lp + 2 * c.val + 1
  | .alphaSt => 14 * (d.t + 1) + 8
  | .gen 0 => 8
  | .gen 1 => 14 * (d.t + 1) + 8
  | .gen 2 | .lSt => 14 * Softmax.trips L
  | .pst lp c => 14 * softSlot d lp + (if c.val < 3 then 8 + c.val else 12)
  | .pwait lp h => 14 * softSlot d lp + (if h.val = 0 then 11 else 13)
  | .pArr lp => 14 * softSlot d lp + 12
  | .warpBar lp | .el lp | .p2Arr lp => 14 * softSlot d lp + 14

/-- The softmax package's count of its warp-collective `tcgen05` events at a state of the role
(`Softmax.tcColl_sched`, from `Counts.tcColl` and the invariant). -/
@[expose] def SoftTcCount (L : Launch) : Prop :=
  ∀ {g : Nat} {d : Softmax.D} {es : List Event}, Softmax.Counts L g d es → Softmax.Inv L g d →
    es.countP isTcColl = 14 * Softmax.trips L * d.i + tcPos L d

/-- The offset of a tile's `p`-th event in its band. -/
@[expose] def tcOff (p : Nat) : Nat :=
  if p < 8 then 4 + 2 * p else if p < 11 then 24 + 2 * (p - 8) else if p = 11 then 30
  else if p = 12 then 34 else 36

theorem tcOff_lt (p : Nat) : tcOff p ≤ 36 := by unfold tcOff; split_ifs <;> omega

theorem tcOff_mono {p : Nat} (hp : p < 13) : tcOff p < tcOff (p + 1) := by
  unfold tcOff; split_ifs <;> omega

/-- The time of the `c`-th warp-collective `tcgen05` event of a softmax warp of stage `st` in a
cluster of `T` items of `n` tiles. -/
@[expose] def tcS (n T st c : Nat) : Nat :=
  if c < 14 * (n * T) then base + span * (c / 14 + c / 14 / n) + (bandS st + tcOff (c % 14))
  else tailTime n T (4000 + 600 * st + (c - 14 * (n * T)))

/-- The event of tile `τ < n` of item `i < T`. -/
theorem tcS_at {n T st i τ p : Nat} (hi : i < T) (hτ : τ < n) (hp : p < 14) :
    tcS n T st (14 * n * i + (14 * τ + p)) = slotTime n i τ (bandS st + tcOff p) := by
  have hn : 0 < n := by omega
  have h14 : 14 * n * i = 14 * (n * i) := by ring
  have hlt : 14 * n * i + (14 * τ + p) < 14 * (n * T) := by
    have : n * (i + 1) ≤ n * T := Nat.mul_le_mul_left _ hi
    rw [Nat.mul_succ] at this
    omega
  have h1 : (14 * n * i + (14 * τ + p)) / 14 = n * i + τ := by rw [h14]; omega
  have h2 : (14 * n * i + (14 * τ + p)) % 14 = p := by rw [h14]; omega
  have h3 : (n * i + τ) / n = i := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hτ, Nat.zero_add]
  simp only [tcS, hlt, ↓reduceIte, h1, h2, h3, slotTime, gslot]
  ring

/-- Past the cluster's items the schedule is in the tail. -/
theorem tcS_tail {n T st : Nat} :
    tcS n T st (14 * n * T) = tailTime n T (4000 + 600 * st) := by
  have : 14 * n * T = 14 * (n * T) := by ring
  simp [tcS, this]

theorem tcS_mono (n T st c : Nat) : tcS n T st c < tcS n T st (c + 1) := by
  unfold tcS
  have ho := tcOff_lt (c % 14)
  have ho' := tcOff_lt ((c + 1) % 14)
  by_cases h1 : c + 1 < 14 * (n * T)
  · have h0 : c < 14 * (n * T) := by omega
    simp only [h0, h1, ↓reduceIte]
    by_cases hp : c % 14 < 13
    · have hq : (c + 1) / 14 = c / 14 := by omega
      have hr : (c + 1) % 14 = c % 14 + 1 := by omega
      rw [hq, hr]
      have := tcOff_mono hp
      omega
    · have hq : (c + 1) / 14 = c / 14 + 1 := by omega
      rw [hq]
      have : c / 14 / n ≤ (c / 14 + 1) / n := Nat.div_le_div_right (by omega)
      have : span * (c / 14 + c / 14 / n) + span ≤ span * (c / 14 + 1 + (c / 14 + 1) / n) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      simp only [bandS, span] at *
      omega
  · simp only [h1, ↓reduceIte]
    by_cases h0 : c < 14 * (n * T)
    · simp only [h0, ↓reduceIte]
      have hc : c = 14 * (n * T) - 1 := by omega
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h; simp at h0
        · exact h
      have hm : c / 14 < n * T := by omega
      have hmn : c / 14 / n < T := (Nat.div_lt_iff_lt_mul hn).mpr (by rw [Nat.mul_comm]; exact hm)
      unfold tailTime slotTime gslot
      have : span * (c / 14 + c / 14 / n) + span * 2 ≤ span * (T * (n + 1) + 0) := by
        rw [← Nat.mul_add]
        refine Nat.mul_le_mul_left _ ?_
        have : n * T = T * n := Nat.mul_comm _ _
        rw [Nat.mul_succ]
        omega
      simp only [bandS, span] at *
      omega
    · simp only [h0, ↓reduceIte]
      exact Progress.Time.tail_lt (by omega)

/-- Before the next tile: a time in slot `τ < n` of item `i < T` is before the first event of the
next tile. -/
theorem next_tile {n T st i τ o : Nat} (hi : i < T) (hτ : τ < n) (ho : o < span) :
    slotTime n i τ o < tcS n T st (14 * n * i + 14 * (τ + 1)) := by
  by_cases h : τ + 1 < n
  · rw [show 14 * (τ + 1) = 14 * (τ + 1) + 0 by rfl, tcS_at hi h (by decide)]
    exact Progress.Time.lt_of_slot (by omega) ho
  · have hτ' : τ + 1 = n := by omega
    rw [hτ', show 14 * n * i + 14 * n = 14 * n * (i + 1) by ring]
    by_cases hT : i + 1 < T
    · rw [show 14 * n * (i + 1) = 14 * n * (i + 1) + (14 * 0 + 0) by ring,
        tcS_at hT (by omega) (by decide)]
      exact Progress.Time.lt_of_item (by omega) (by omega) ho
    · rw [show i + 1 = T by omega, tcS_tail]
      exact Progress.Time.lt_tail (by omega) hi ho

/-- The end of an item: a time in slot `s ≤ n` of item `i < T` is before the next item's first
event. -/
theorem next_item {n T st i s o : Nat} (hn : 0 < n) (hi : i < T) (hs : s ≤ n) (ho : o < span) :
    slotTime n i s o < tcS n T st (14 * n * i + 14 * n) := by
  rw [show 14 * n * i + 14 * n = 14 * n * (i + 1) by ring]
  by_cases hT : i + 1 < T
  · rw [show 14 * n * (i + 1) = 14 * n * (i + 1) + (14 * 0 + 0) by ring,
      tcS_at hT hn (by decide)]
    exact Progress.Time.lt_of_item hs (by omega) ho
  · rw [show i + 1 = T by omega, tcS_tail]
    exact Progress.Time.lt_tail hs hi ho

theorem at_eq {n T st i τ p o : Nat} (hi : i < T) (hτ : τ < n) (hp : p < 14)
    (ho : tcOff p = o) :
    slotTime n i τ (bandS st + o) = tcS n T st (14 * n * i + (14 * τ + p)) := by
  rw [tcS_at hi hτ hp, ho]

theorem at_lt {n T st i τ p o : Nat} (hi : i < T) (hτ : τ < n) (hp : p < 14)
    (ho : o < tcOff p) :
    slotTime n i τ (bandS st + o) < tcS n T st (14 * n * i + (14 * τ + p)) := by
  rw [tcS_at hi hτ hp]
  exact Progress.Time.lt_of_off (by omega)

theorem softSlot_lt {d : Softmax.D} {n : Nat} (hn : 0 < n) (lp : Bool)
    (ht : lp = true → d.t + 1 < n) : softSlot d lp < n := by
  unfold softSlot; cases lp
  · simpa using hn
  · simpa using ht rfl

/-- **The softmax sites against the schedule.** -/
theorem tc_time {g : Nat} {d : Softmax.D} (hn : 0 < Work.n L) (hi : Softmax.Inv L g d)
    {st : Nat} (hst : st < 2) :
    (tcKind (softmaxKind d.site) = true → softmax (Work.n L) (Work.T L g) st d =
      tcS (Work.n L) (Work.T L g) st (14 * Work.n L * d.i + tcPos L d)) ∧
    (tcKind (softmaxKind d.site) = false → softmax (Work.n L) (Work.T L g) st d <
      tcS (Work.n L) (Work.T L g) st (14 * Work.n L * d.i + tcPos L d)) := by
  obtain ⟨site, i, t, w, m, l⟩ := d
  have hitem := hi.item
  have htail := hi.tail
  have hstart := hi.start
  have htrip := hi.trip
  have hlast := hi.last
  simp only at hitem htail hstart htrip hlast
  have hN : Softmax.trips L = Work.n L := rfl
  have hI : Softmax.items L g = Work.T L g := rfl
  rw [hN] at htrip hlast
  rw [hI] at hitem htail
  have hb : ∀ o, o < 600 → bandS st + o < span := fun o ho => by simp only [bandS, span]; omega
  have hsl : ∀ lp, (lp = true → t + 1 < Work.n L) →
      softSlot ⟨site, i, t, w, m, l⟩ lp < Work.n L := fun lp h => softSlot_lt hn lp h
  cases site with
  | setMaxReg | bar0 =>
    obtain ⟨rfl, rfl⟩ := hstart (by simp)
    simp only [softmax, tcPos, softmaxKind, tcKind, Nat.mul_zero, Nat.add_zero]
    refine ⟨by simp, fun _ => ?_⟩
    unfold tcS
    split_ifs
    · simp only [bandS, span, regT, bar0T, base]; omega
    · exact Progress.Time.fixed_lt (by decide)
  | statsW w =>
    rcases Softmax.fin4_cases w with rfl | rfl | rfl | rfl
    · have hiT := hitem rfl
      simp only [softmax, tcPos, softmaxKind, tcKind]
      refine ⟨by simp, fun _ => ?_⟩
      exact at_lt (p := 0) (τ := 0) hiT hn (by decide) (by simp [tcOff])
    · have hiT := hitem rfl
      simp only [softmax, tcPos, softmaxKind, tcKind]
      refine ⟨by simp, fun _ => ?_⟩
      by_cases h1 : 1 < Work.n L
      · exact at_lt (p := 0) (τ := 1) hiT h1 (by decide) (by simp [tcOff])
      · have h1' : Work.n L = 1 := by omega
        rw [h1']
        exact next_item (by decide) hiT le_rfl (hb _ (by decide))
    · have hiT := hitem rfl
      have ht := htrip rfl
      simp only [softmax, tcPos, softmaxKind, tcKind]
      refine ⟨by simp, fun _ => ?_⟩
      by_cases h1 : t + 2 < Work.n L
      · exact at_lt (p := 0) hiT h1 (by decide) (by simp [tcOff])
      · rw [show 14 * (t + 2) = 14 * Work.n L by omega]
        exact next_item hn hiT (by omega) (hb _ (by decide))
    · obtain ⟨rfl, rfl⟩ := htail (by simp)
      simp only [softmax, tcPos, softmaxKind, tcKind, Nat.add_zero, tcS_tail]
      exact ⟨by simp, fun _ => Progress.Time.tail_lt (by simp only [bandS]; omega)⟩
  | sW lp =>
    simp only [softmax, tcPos, softmaxKind, tcKind]
    refine ⟨by simp, fun _ => ?_⟩
    exact at_lt (p := 0) (hitem rfl) (hsl lp fun h => htrip (by subst h; rfl)) (by decide)
      (by simp [tcOff])
  | ld lp c =>
    simp only [softmax, tcPos, softmaxKind, tcKind]
    refine ⟨fun _ => ?_, by simp⟩
    exact at_eq (hitem rfl) (hsl lp fun h => htrip (by subst h; rfl)) (by omega)
      (by unfold tcOff; split_ifs <;> omega)
  | ldW lp c =>
    simp only [softmax, tcPos, softmaxKind, tcKind]
    refine ⟨fun _ => ?_, by simp⟩
    rw [show 14 * softSlot ⟨.ldW lp c, i, t, w, m, l⟩ lp + 2 * c.val + 1 =
      14 * softSlot ⟨.ldW lp c, i, t, w, m, l⟩ lp + (2 * c.val + 1) by ring]
    exact at_eq (hitem rfl) (hsl lp fun h => htrip (by subst h; rfl)) (by omega)
      (by unfold tcOff; split_ifs <;> omega)
  | alphaSt =>
    simp only [softmax, tcPos, softmaxKind, tcKind]
    refine ⟨by simp, fun _ => ?_⟩
    exact at_lt (hitem rfl) (htrip rfl) (by decide) (by simp [tcOff])
  | gen j =>
    rcases Softmax.fin3_cases j with rfl | rfl | rfl
    · simp only [softmax, tcPos, softmaxKind, tcKind]
      refine ⟨by simp, fun _ => ?_⟩
      exact at_lt (τ := 0) (p := 8) (hitem rfl) hn (by decide) (by simp [tcOff])
    · simp only [softmax, tcPos, softmaxKind, tcKind]
      refine ⟨by simp, fun _ => ?_⟩
      exact at_lt (hitem rfl) (htrip rfl) (by decide) (by simp [tcOff])
    · simp only [softmax, tcPos, softmaxKind, tcKind, hN]
      refine ⟨by simp, fun _ => ?_⟩
      exact next_item hn (hitem rfl) le_rfl (hb _ (by decide))
  | lSt =>
    simp only [softmax, tcPos, softmaxKind, tcKind, hN]
    refine ⟨by simp, fun _ => ?_⟩
    exact next_item hn (hitem rfl) le_rfl (hb _ (by decide))
  | pst lp c =>
    simp only [softmax, tcPos, softmaxKind, tcKind]
    refine ⟨fun _ => ?_, by simp⟩
    exact at_eq (hitem rfl) (hsl lp fun h => htrip (by subst h; rfl)) (by split_ifs <;> omega)
      (by unfold tcOff; split_ifs <;> omega)
  | pwait lp h =>
    simp only [softmax, tcPos, softmaxKind, tcKind]
    refine ⟨fun _ => ?_, by simp⟩
    exact at_eq (hitem rfl) (hsl lp fun h => htrip (by subst h; rfl)) (by split_ifs <;> omega)
      (by have := h.isLt; unfold tcOff; split_ifs <;> omega)
  | pArr lp =>
    simp only [softmax, tcPos, softmaxKind, tcKind]
    refine ⟨by simp, fun _ => ?_⟩
    exact at_lt (hitem rfl) (hsl lp fun h => htrip (by subst h; rfl)) (by decide)
      (by simp [tcOff])
  | warpBar lp | el lp | p2Arr lp =>
    simp only [softmax, tcPos, softmaxKind, tcKind]
    refine ⟨by simp, fun _ => ?_⟩
    exact next_tile (hitem rfl) (hsl lp fun h => htrip (by subst h; rfl)) (hb _ (by decide))
  | barEnd | exit =>
    obtain ⟨rfl, rfl⟩ := htail (by simp)
    simp only [softmax, tcPos, softmaxKind, tcKind, Nat.add_zero, tcS_tail]
    exact ⟨by simp, fun _ => Progress.Time.tail_lt (by omega)⟩

end Soft
end
end PTX.Kernels.FlashAttn4Fwd.Proof.Sched

-- ===== from FactsSoftSchedTc =====
/-! # The softmax `tcgen05` count in the schedule's form

`Counts.tcColl` counts the warp-collective `tcgen05` events by the load, wait, store and
`wait::st` positions of the site (`Softmax.tcPos`); at a state with the role's invariant this is
the schedule's offset table `Sched.Soft.tcPos` (at the item's end the trip is the last,
`Inv.last`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The two offset tables agree at a state with the role's invariant. -/
theorem Softmax.tcPos_sched {L : Launch} {g : Nat} {d : Softmax.D} (hi : Softmax.Inv L g d) :
    Softmax.tcPos d = Sched.Soft.tcPos L d := by
  have ht0 := hi.tile0
  have hla := hi.last
  obtain ⟨site, i, t, w, m, l⟩ := d
  simp only at ht0 hla
  rcases site with _ | _ | w | lp | ⟨lp, c⟩ | ⟨lp, c⟩ | _ | j | ⟨lp, c⟩ | ⟨lp, c⟩ | lp |
    lp | lp | lp | _ | _ | _
  all_goals (try rcases Softmax.fin4_cases w with rfl | rfl | rfl | rfl)
  all_goals (try rcases Softmax.fin3_cases j with rfl | rfl | rfl)
  all_goals (try rcases Softmax.fin4_cases c with rfl | rfl | rfl | rfl)
  all_goals (try rcases Softmax.fin2_cases c with rfl | rfl)
  all_goals (try cases lp)
  all_goals simp [Softmax.tcPos, Softmax.ldPos, Softmax.wlPos, Softmax.stPos, Softmax.waitPos,
    Softmax.tileNo, Softmax.Site.tile0, Softmax.Site.inTrip, Sched.Soft.tcPos,
    Progress.Time.softSlot]
    at ht0 hla ⊢
  all_goals omega

/-- **The softmax count in the schedule's form** (`Sched.Soft.SoftTcCount`, with the role's
invariant at the state). -/
theorem Softmax.tcColl_sched {L : Launch} {g : Nat} {d : Softmax.D} {es : List Event}
    (hc : Softmax.Counts L g d es) (hi : Softmax.Inv L g d) :
    es.countP isTcColl = 14 * Softmax.trips L * d.i + Sched.Soft.tcPos L d := by
  rw [hc.tcColl, Softmax.tcPos_sched hi]

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsSchedTc =====
/-! # The warp-collective `tcgen05` schedule of every warp (`Cross.TcSched`)

The schedule of a warp is its role's (the role is a function of the warp index):

* the softmax warps (`< 8`): fourteen events per tile (`Soft.tcS`), from the softmax count
  (`Softmax.tcColl_sched`);
* the correction warps (`8 … 11`): their loads and stores of a rescale follow the trip's ballot,
  so their count is not a function of the state alone; their schedule is the premise
  `CorrTcSched`;
* the MMA warp (`12`): its warp-collective `tcgen05` events are its paired Tensor Memory
  operations (no site of the warp loads or stores Tensor Memory), on the schedule `tmemS`;
* the store, loader and idle warps (`13 … 15`) make none: the schedule `noneS` is in the tail,
  after each of their states (`none_time`).

The prologue makes none, before every role's schedule. The four schedules join into one
(`V5.Progress.collSched_union`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Sched
open PTX PTX.Proof PTX.Flow Cross Progress.Time PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The items of the cluster of CTA `c`. -/
abbrev Tc (L : Launch) (c : Nat) : Nat := Tk L (L.clusterOfCta c)

theorem prologue_not_tc {es : List Event} (h : ∀ x ∈ es, Prologue.ProKind x.kind) :
    es.countP isTcColl = 0 := by
  refine List.countP_eq_zero.mpr fun x hx => ?_
  have := h x hx
  obtain ⟨pc, k⟩ := x
  cases k <;> simp_all [Prologue.ProKind, isTcColl]

theorem prologue_tcKind (p : Prologue.D) : tcKind (nextKind (.inl p)) = false := by
  obtain ⟨s⟩ := p
  cases s <;> simp [nextKind, prologueKind, tcKind]

/-! ### The warps without `tcgen05` collectives -/

/-- The schedule of a warp without warp-collective `tcgen05` events: in the tail. -/
@[expose] def noneS (n T k : Nat) : Nat := tailTime n T (4000 + k)

/-- Every loader state is before the tail's offset 100. -/
theorem Loader.time_lt {g : Nat} {d : Loader.D} (hi : Loader.Inv L g d) :
    loader (Work.n L) (Work.T L g) d < tailTime (Work.n L) (Work.T L g) 100 := by
  obtain ⟨site, i, t, s, ph, qp⟩ := d
  have hitem := hi.item
  have htrip := hi.trip
  simp only at hitem htrip
  have huse : ∀ (u : Loader.UseK) (o : Nat), o < 16 → (Loader.Site.inItem site = true) →
      (u = .k ∨ u = .v → Loader.Site.inTrip site = true) →
      loaderUse (Work.n L) i (loaderSlot t u) (loaderBand u) o <
        tailTime (Work.n L) (Work.T L g) 100 := by
    intro u o ho hin htr
    have hiT := hitem hin
    unfold loaderUse
    refine Progress.Time.lt_tail ?_ hiT ?_
    · cases u <;> simp only [loaderSlot] <;> first | omega |
        (have := htrip (htr (by simp)); omega)
    · cases u <;> simp only [loaderBand, bandL, span] <;> omega
  cases site with
  | setMaxReg => simp only [loader]; exact Progress.Time.fixed_lt (by decide)
  | head =>
    exact huse .k0 0 (by decide) rfl (by simp)
  | wait u => exact huse u 1 (by decide) rfl (by rintro (rfl | rfl) <;> rfl)
  | elA u => exact huse u 2 (by decide) rfl (by rintro (rfl | rfl) <;> rfl)
  | arrive u => exact huse u 3 (by decide) rfl (by rintro (rfl | rfl) <;> rfl)
  | elC u j =>
    exact huse u (4 + 2 * j.val) (by omega) rfl (by rintro (rfl | rfl) <;> rfl)
  | copy u j =>
    exact huse u (5 + 2 * j.val) (by omega) rfl (by rintro (rfl | rfl) <;> rfl)
  | drain k => simp only [loader]; exact Progress.Time.tail_lt (by omega)
  | drainQ | elTail | arriveTail | exit => exact Progress.Time.tail_lt (by decide)

/-- Every store state is before the tail's offset 2100. -/
theorem Store.time_lt {g : Nat} {d : Store.D} (hi : d.site = .setMaxReg ∨ Store.Inv L g d) :
    store (Work.n L) (Work.T L g) d < tailTime (Work.n L) (Work.T L g) 2100 := by
  obtain ⟨site, i⟩ := d
  cases site with
  | exit => exact Progress.Time.tail_lt (by decide)
  | setMaxReg => simp only [store]; exact Progress.Time.fixed_lt (by decide)
  | _ =>
    have hiT : i < Work.T L g := by
      rcases hi with h | h
      · simp at h
      · exact h (by simp)
    simp only [store, storeAt]
    refine Progress.Time.lt_tail le_rfl hiT ?_
    simp only [bandST, span]
    omega

/-- Every idle state is before every slot. -/
theorem Idle.time_lt (s : Idle.Site) {n T o : Nat} : idle s < tailTime n T o := by
  cases s <;> exact Progress.Time.fixed_lt (by decide)

theorem Soft.tcS_ge (n T st k : Nat) : base ≤ Soft.tcS n T st k := by
  unfold Soft.tcS
  split_ifs
  · omega
  · exact Progress.Time.base_le

theorem mma_tcKind (s : Mma.Site) : tcKind (mmaKind s) = (mmaKind s == .tmem) := by
  cases s <;> rfl

/-- The premise of the correction warps' schedule (owner: the correction package): their loads
and stores of a trip's rescale are made only when the trip's ballot is not zero, so the time of
their `n`-th warp-collective `tcgen05` event is a function of the warp's ballots. -/
@[expose] def CorrTcSched (L : Launch) (X : Execution) : Prop :=
  ∃ S, V5.Progress.CollSched (timed L) X isTcColl (warpKey L) (fun g => 8 ≤ warpOf L g ∧
      warpOf L g < 12) S

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X) (hok : SitesTmplOk L)
include hpre hX ht hok

/-- The warp-collective `tcgen05` events of a state's thread before it. -/
@[expose] def tcCnt (L : Launch) : ThreadD → Nat
  | .inr (.softmax s) => 14 * Work.n L * s.i + Soft.tcPos L s
  | .inr (.mma m) => Mma.tmemA m.site
  | _ => 0

/-- **The softmax warps' schedule.** -/
theorem softTcSched (hsc : Soft.SoftTcCount L) :
    V5.Progress.CollSched (timed L) X isTcColl (warpKey L) (fun g => warpOf L g < 8)
      (fun c k => Soft.tcS (Work.n L) (Tc L c.1) (c.2 / 4) k) := by
  refine V5.Progress.collSched_of (fun _ d => tcCnt L d) (fun _ d => tcKind (nextKind d)) ?_ ?_ ?_
    (fun c k => Soft.tcS_mono _ _ _ k)
  · intro g k d hg hG hk hσ
    obtain ⟨hJ, hinv, hw⟩ := state_facts hpre hX ht hok hg hk hσ
    rcases role_cases hw with ⟨p, rfl⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ |
        ⟨-, s, rfl⟩ | ⟨hw', hw'', -⟩
    · exact prologue_not_tc hJ.1
    all_goals (try omega)
    exact hsc hJ hinv
  · intro g k d e hg _ hσ he
    exact (fired_kind hpre hX hok hg hσ he).2.1
  · intro g k d hg hG hk hσ
    obtain ⟨-, hinv, hw⟩ := state_facts hpre hX ht hok hg hk hσ
    rcases role_cases hw with ⟨p, rfl⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ |
        ⟨-, s, rfl⟩ | ⟨hw', hw'', -⟩
    · rw [prologue_tcKind p]
      refine ⟨fun h => absurd h (by simp), fun _ => ?_⟩
      have := Progress.Time.prologue_lt_reg p.site
      have := Soft.tcS_ge (Work.n L) (Tc L (ctaOf L g)) (warpOf L g / 4) 0
      simp only [stateTime, tcCnt, warpKey]
      simp only [regT, base] at *
      omega
    all_goals (try omega)
    have hn : 0 < Work.n L := trips_pos hpre
    exact Soft.tc_time hn hinv (st := warpOf L g / 4) (by omega)

/-- **The MMA warp's schedule**: its warp-collective `tcgen05` events are its paired Tensor
Memory operations. -/
theorem mmaTcSched :
    V5.Progress.CollSched (timed L) X isTcColl (warpKey L) (fun g => warpOf L g = 12)
      (fun c k => tmemS (Work.n L) (Tc L c.1) k) := by
  refine V5.Progress.collSched_of (fun _ d => tmemCnt d) (fun _ d => tcKind (nextKind d)) ?_ ?_ ?_
    (fun c k => tmemS_mono _ _ k)
  · intro g k d hg hG hk hσ
    obtain ⟨hJ, -, hw⟩ := state_facts hpre hX ht hok hg hk hσ
    have hcongr : ((X.tr g).take k).countP isTcColl =
        ((X.tr g).take k).countP Tmem.Pair.isTmemOp := by
      refine V5.Progress.countP_take_congr ht hg hσ fun {j d' e} hj hσ' he => ?_
      have hk' := fired_kind hpre hX hok hg hσ' he
      rw [hk'.2.1, hk'.2.2.1]
      obtain ⟨-, -, hw'⟩ := state_facts hpre hX ht hok hg (by omega) hσ'
      rcases role_cases hw' with ⟨p, rfl⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ | ⟨-, m, rfl⟩ | ⟨hw', -⟩ |
          ⟨hw', -⟩ | ⟨hw', hw'', -⟩
      · rw [prologue_tcKind p]
        obtain ⟨s⟩ := p
        cases s <;> rfl
      all_goals (try omega)
      exact mma_tcKind m.site
    rw [hcongr]
    rcases role_cases hw with ⟨p, rfl⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ | ⟨-, m, rfl⟩ | ⟨hw', -⟩ |
        ⟨hw', -⟩ | ⟨hw', hw'', -⟩
    · exact prologue_not_tmem hJ.1
    all_goals (try omega)
    exact hJ.tmem
  · intro g k d e hg _ hσ he
    exact (fired_kind hpre hX hok hg hσ he).2.1
  · intro g k d hg hG hk hσ
    obtain ⟨-, hinv, hw⟩ := state_facts hpre hX ht hok hg hk hσ
    rcases role_cases hw with ⟨p, rfl⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ | ⟨-, m, rfl⟩ | ⟨hw', -⟩ |
        ⟨hw', -⟩ | ⟨hw', hw'', -⟩
    · rw [prologue_tcKind p]
      refine ⟨fun h => absurd h (by simp), fun _ => ?_⟩
      have := Progress.Time.prologue_lt_reg p.site
      simp only [stateTime, tmemCnt, tmemS]
      exact this.trans (by decide)
    all_goals (try omega)
    have h := Mma.tmem_time (g := g) (d := m) hpre (by simp at hinv; exact hinv.1)
    simp only [stateTime, tmemCnt, nextKind, mma_tcKind, beq_iff_eq, beq_eq_false_iff_ne]
    exact h

/-- **The store, loader and idle warps' schedule**: they make no warp-collective `tcgen05`
event. -/
theorem noneTcSched :
    V5.Progress.CollSched (timed L) X isTcColl (warpKey L) (fun g => 12 < warpOf L g)
      (fun c k => noneS (Work.n L) (Tc L c.1) k) := by
  have hk0 : ∀ {g j : Nat} {d : ThreadD}, g < L.threads → 12 < warpOf L g →
      j ≤ (X.tr g).length → St L X g j = some (some d) → tcKind (nextKind d) = false := by
    intro g j d hg hG hj hσ
    obtain ⟨-, -, hw⟩ := state_facts hpre hX ht hok hg hj hσ
    rcases role_cases hw with ⟨p, rfl⟩ | ⟨-, s, rfl⟩ | ⟨-, l, rfl⟩ | ⟨hw', -⟩ | ⟨-, s, rfl⟩ |
        ⟨hw', -⟩ | ⟨hw', hw'', -⟩
    · exact prologue_tcKind p
    · obtain ⟨site⟩ := s; cases site <;> rfl
    · cases h : l.site <;> simp [nextKind, loaderKind, tcKind, h]
    all_goals (try omega)
    cases h : s.site <;> simp [nextKind, storeKind, tcKind, h]
  refine V5.Progress.collSched_of (fun _ _ => 0) (fun _ d => tcKind (nextKind d)) ?_ ?_ ?_
    (fun c k => Progress.Time.tail_lt (by omega))
  · intro g k d hg hG hk hσ
    have h := V5.Progress.countP_take_congr (p := isTcColl) (q := fun _ => false) ht hg hσ
      fun {j d' e} hj hσ' he => by
        rw [(fired_kind hpre hX hok hg hσ' he).2.1]
        exact hk0 hg hG (by omega) hσ'
    rw [h]
    simp
  · intro g k d e hg _ hσ he
    exact (fired_kind hpre hX hok hg hσ he).2.1
  · intro g k d hg hG hk hσ
    rw [hk0 hg hG hk hσ]
    refine ⟨fun h => absurd h (by simp), fun _ => ?_⟩
    obtain ⟨-, hinv, hw⟩ := state_facts hpre hX ht hok hg hk hσ
    simp only [noneS, Nat.add_zero, warpKey]
    show stateTime L g d < tailTime (Work.n L) (Work.T L g) 4000
    rcases role_cases hw with ⟨p, rfl⟩ | ⟨-, s, rfl⟩ | ⟨-, l, rfl⟩ | ⟨hw', -⟩ | ⟨-, s, rfl⟩ |
        ⟨hw', -⟩ | ⟨hw', hw'', -⟩
    · exact Progress.Time.fixed_lt ((Progress.Time.prologue_lt_reg p.site).trans (by decide))
    · exact Idle.time_lt s.site
    · exact (Loader.time_lt hinv).trans (Progress.Time.tail_lt (by decide))
    all_goals (try omega)
    exact (Store.time_lt hinv).trans (Progress.Time.tail_lt (by decide))

/-- **`Cross.TcSched`**, from the correction warps' schedule. -/
theorem tcSched (hcorr : CorrTcSched L X) : TcSched L X := by
  obtain ⟨Sc, hSc⟩ := hcorr
  refine ⟨_, V5.Progress.collSched_union (Q := fun c : Nat × Nat => c.2 < 8)
    ((softTcSched hpre hX ht hok
      (fun hc hi => Softmax.tcColl_sched hc hi)).mono_grp fun g h => h.2)
    (V5.Progress.collSched_union (Q := fun c : Nat × Nat => c.2 < 12)
      (hSc.mono_grp fun g h => ⟨?_, h.2⟩)
      (V5.Progress.collSched_union (Q := fun c : Nat × Nat => c.2 = 12)
        ((mmaTcSched hpre hX ht hok).mono_grp fun g h => h.2)
        ((noneTcSched hpre hX ht hok).mono_grp fun g h => ?_)))⟩
  · have := h.1.2
    simp only [warpKey] at this
    omega
  · have := h.1.2
    have := h.1.1.2
    have := h.2
    simp only [warpKey] at *
    omega

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Sched

-- ===== from FactsWaits =====
/-! # The cluster barrier's waits and the register requests' time (`ClusterWaitFacts`)

* **Positions.** The kernel's only cluster arrival is at `clusterArrive_0` and its only cluster
  wait at `clusterWait_0` (`kernel_clArrive_pcs`, `kernel_clWait_pcs`); an event is at its
  instruction's position (`fires_source_pc`), which gives `arrive_pc` and `wait_pc`.
* **Liveness.** A cluster-barrier operation fires at the prologue's arrival or wait site
  (`cluster_state`); the arrival continues at the wait, the wait at the role of the warp, whose
  start state exists for every role (`Role.start`), so the machine is at a state after it
  (`live`).
* **Times.** Every role state but the register request is later than the requests' time
  (`regT_lt_role`), and the request is at it (`regT_le_role`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Cross
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A cluster arrival instruction. -/
@[expose] def clArriveOp : Op → Bool
  | .cluster (.arrive ..) => true
  | _ => false

/-- A cluster wait instruction. -/
@[expose] def clWaitOp : Op → Bool
  | .cluster (.wait ..) => true
  | _ => false

theorem kernel_clArrive_pcs : OpPcsFast kernel.code clArriveOp [Ref.Sites.clusterArrive_0] = true
  := by
  decide +kernel

theorem kernel_clWait_pcs : OpPcsFast kernel.code clWaitOp [Ref.Sites.clusterWait_0] = true := by
  decide +kernel

/-- **Every cluster-barrier arrival is at `clusterArrive_0`.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.ClusterWaitFacts_arrive_pc (hpre : Pre P L mem0)
    (hX : Consistent L kernel asms mem0 X) (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g k pc : Nat} {rel al : Bool}, g < L.threads →
      X.get (g, k) = some ⟨pc, .cluster (.arrive rel al)⟩ → pc = Ref.Sites.clusterArrive_0 := by
  intro g k pc rel al _ he
  obtain ⟨d, t, ins, o, -, -, -, -, hc, hf⟩ :=
    event_origin hpre hX ht (J := fun _ _ _ => True) (fun g _ => trueJ_run L g) he nofun
  have hop := fires_cluster_op hf rfl
  have hpc := OpPcsFast.mem kernel_clArrive_pcs hc (by rw [hop]; rfl)
  rw [List.mem_singleton] at hpc
  rw [← hpc]
  exact EventFrame.fires_source_pc hf

/-- **Every cluster-barrier wait is at `clusterWait_0`.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.ClusterWaitFacts_wait_pc (hpre : Pre P L mem0)
    (hX : Consistent L kernel asms mem0 X) (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g k pc : Nat} {al : Bool}, g < L.threads →
      X.get (g, k) = some ⟨pc, .cluster (.wait al)⟩ → pc = Ref.Sites.clusterWait_0 := by
  intro g k pc al _ he
  obtain ⟨d, t, ins, o, -, -, -, -, hc, hf⟩ :=
    event_origin hpre hX ht (J := fun _ _ _ => True) (fun g _ => trueJ_run L g) he nofun
  have hop := fires_cluster_op hf rfl
  have hpc := OpPcsFast.mem kernel_clWait_pcs hc (by rw [hop]; rfl)
  rw [List.mem_singleton] at hpc
  rw [← hpc]
  exact EventFrame.fires_source_pc hf

/-- **After a cluster-barrier operation the machine is at a state.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.ClusterWaitFacts_live (hpre : Pre P L mem0)
    (hX : Consistent L kernel asms mem0 X) (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g k pc : Nat} {op : ClusterOp}, g < L.threads →
      X.get (g, k) = some ⟨pc, .cluster op⟩ → ∃ d, St L X g (k + 1) = some (some d) := by
  intro g k pc op _ he
  obtain ⟨p, hσ, hs⟩ := cluster_state hpre hX ht he
  have hst : St L X g (k + 1) =
      (Prologue.next L g p ⟨pc, .cluster op⟩).map (Option.bind · (handoff L g)) := by
    unfold St
    rw [V5.Frame.stateAt_succ he, hσ]
    rfl
  obtain ⟨s⟩ := p
  simp only at hs
  rcases hs with rfl | rfl
  · exact ⟨_, by rw [hst]; rfl⟩
  · rw [hst]
    simp only [Prologue.next, Option.map_some, Option.bind_some, handoff]
    generalize RoleKind.ofWarp (warpOf L g) = rk
    cases rk <;> exact ⟨_, rfl⟩

/-- Unfold the time tables' coordinates to numerals and slot arithmetic. -/
macro "time_unfold" : tactic => `(tactic| simp only [Progress.Time.loaderUse,
  Progress.Time.mmaAt, Progress.Time.mmaTail, Progress.Time.storeAt, Progress.Time.slotTime,
  Progress.Time.tailTime, Progress.Time.regT, Progress.Time.base, Progress.Time.span,
  Progress.Time.bandL, Progress.Time.bandM, Progress.Time.bandS, Progress.Time.bandC,
  Progress.Time.bandST, Progress.Time.idleExitT, Progress.Time.allocT,
  Progress.Time.allocWriteT, Progress.Time.bar0T, Progress.Time.ldBaseT, Progress.Time.shflQT,
  Progress.Time.freeT] at *)

/-- **Every role state but the register request is later than the requests' time.** -/
theorem regT_lt_role (L : Launch) (g : Nat) (r : Role) (h : nextKind (.inr r) ≠ .reg) :
    Progress.Time.regT < stateTime L g (.inr r) := by
  cases r with
  | idle s =>
    obtain ⟨s⟩ := s
    cases s <;> simp_all [nextKind, idleKind, stateTime, Progress.Time.idle,
      Progress.Time.idleExitT, Progress.Time.regT]
  | loader d =>
    simp only [stateTime, Progress.Time.loader]
    cases hs : d.site <;> simp [nextKind, loaderKind, hs] at h ⊢ <;> time_unfold <;> omega
  | mma d =>
    simp only [stateTime, Progress.Time.mma]
    cases hs : d.site <;> simp [nextKind, mmaKind, hs] at h ⊢ <;> time_unfold <;>
      (try split) <;> (try split) <;> omega
  | store d =>
    simp only [stateTime, Progress.Time.store]
    cases hs : d.site <;> simp [nextKind, storeKind, hs] at h ⊢ <;> time_unfold <;> omega
  | softmax d =>
    simp only [stateTime, Progress.Time.softmax]
    cases hs : d.site <;> simp [nextKind, softmaxKind, hs] at h ⊢
    all_goals (try split)
    all_goals time_unfold
    all_goals (first | omega | simp_all)
  | corr d =>
    simp only [stateTime, Progress.Time.correction]
    cases hs : d.site <;> simp [nextKind, corrKind, hs] at h ⊢
    all_goals (try split)
    all_goals time_unfold
    all_goals (first | omega | simp_all)

/-- A site of the register-request kind is a role's register request. -/
theorem reg_site (r : Role) (h : nextKind (.inr r) = .reg) :
    (∃ s : Idle.D, r = .idle s ∧ s.site = .setMaxReg) ∨
    (∃ d : Loader.D, r = .loader d ∧ d.site = .setMaxReg) ∨
    (∃ d : Mma.D, r = .mma d ∧ d.site = .setMaxReg) ∨
    (∃ d : Store.D, r = .store d ∧ d.site = .setMaxReg) ∨
    (∃ d : Softmax.D, r = .softmax d ∧ d.site = .setMaxReg) ∨
    (∃ d : Correction.D, r = .corr d ∧ d.site = .setMaxReg) := by
  cases r with
  | idle s => obtain ⟨s⟩ := s; cases s <;> simp_all [nextKind, idleKind]
  | loader d => cases hs : d.site <;> simp_all [nextKind, loaderKind]
  | mma d => cases hs : d.site <;> simp_all [nextKind, mmaKind]
  | store d => cases hs : d.site <;> simp_all [nextKind, storeKind]
  | softmax d => cases hs : d.site <;> simp_all [nextKind, softmaxKind]
  | corr d => cases hs : d.site <;> simp_all [nextKind, corrKind]

/-- **After a register request the thread is at a state later than the requests' time.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.RegWaitFacts_after (hpre : Pre P L mem0)
    (hX : Consistent L kernel asms mem0 X) (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g k pc n inst : Nat} {inc : Bool}, g < L.threads →
      X.get (g, k) = some ⟨pc, .setMaxReg inc n inst⟩ →
      ∃ d, St L X g (k + 1) = some (some d) ∧ Progress.Time.regT < stateTime L g d := by
  intro g k pc n inst inc hg he
  obtain ⟨d, t, ins, u, hσ, -, hat, -, hc, hf⟩ :=
    event_cont hpre hX ht (J := fun _ _ _ => True) (fun g _ => trueJ_run L g) he
      (by rintro (⟨f, hf⟩ | hf) <;> cases hf)
  have hop := fires_setMaxReg_op hf rfl
  have hk := site_kindOp d hc
  rw [hop] at hk
  have hreg : nextKind d = .reg := by
    generalize nextKind d = k at hk
    cases k <;> simp_all [kindOp]
  have hst : St L X g (k + 1) = (code L g).next d ⟨pc, .setMaxReg inc n inst⟩ := by
    unfold St
    rw [V5.Frame.stateAt_succ he, hσ]
    rfl
  rcases d with p | r
  · obtain ⟨s⟩ := p
    cases s <;> simp [nextKind, prologueKind] at hreg
  rcases reg_site r hreg with ⟨s, rfl, hs⟩ | ⟨d, rfl, hs⟩ | ⟨d, rfl, hs⟩ |
      ⟨d, rfl, hs⟩ |
      ⟨d, rfl, hs⟩ | ⟨d, rfl, hs⟩
  · refine ⟨_, by rw [hst]; simp [Idle.next, hs]; rfl, ?_⟩
    exact regT_lt_role L g _ (by simp [nextKind, idleKind])
  · refine ⟨_, by rw [hst]; simp [Loader.next, hs]; rfl, ?_⟩
    exact regT_lt_role L g _ (by split <;> simp [nextKind, loaderKind])
  · refine ⟨_, by rw [hst]; simp [Mma.next, hs]; rfl, ?_⟩
    exact regT_lt_role L g _ (by simp [nextKind, mmaKind])
  · refine ⟨_, by rw [hst]; simp [Store.next, hs]; rfl, ?_⟩
    exact regT_lt_role L g _ (by split <;> simp [nextKind, storeKind])
  · refine ⟨_, by rw [hst]; simp [Softmax.next, hs]; rfl, ?_⟩
    exact regT_lt_role L g _ (by simp [nextKind, softmaxKind])
  · refine ⟨_, by rw [hst]; simp [Correction.next, hs]; rfl, ?_⟩
    exact regT_lt_role L g _ (by simp [nextKind, corrKind])

/-- A register request event. -/
@[expose] def isReg (e : Event) : Bool := match e.kind with
  | .setMaxReg .. => true
  | _ => false

/-- A register request instruction with an invalid count. -/
@[expose] def badRegOp : Op → Bool
  | .setMaxReg _ n => !SetMaxNReg.validCount n
  | _ => false

theorem kernel_regs_valid : OpPcsFast kernel.code badRegOp [] = true := by
  decide +kernel

/-- **A role state past its register request follows the request.** -/
theorem reg_made (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X) {g : Nat}
    (hg : g < L.threads) :
    ∀ j r, V5.Frame.stateAt (code L) X g j = some (some (.inr r)) → nextKind (.inr r) ≠ .reg →
      ∃ x ∈ (X.tr g).take j, isReg x = true := by
  have htr := V5.Frame.trace (C := code L) (fun _ hg => sound hpre hg) hX hg
  have h := PTX.V5.Domain.SiteMachine.run_inv (sound hpre hg) htr
    (fun d es => ∀ r, d = .inr r → nextKind (.inr r) ≠ .reg → ∃ x ∈ es, isReg x = true)
    (fun r h => by cases h) ?_ (.inl rfl)
  · exact fun j r hσ hk => h j _ hσ r rfl hk
  intro d d' pre e t ins o hJ hat _ hc hf hn r hr hk
  subst hr
  rcases d with p | r0
  · change (Prologue.next L g p e).map (Option.bind · (handoff L g)) = some (some (.inr r)) at hn
    cases hx : Prologue.next L g p e with
    | none => rw [hx] at hn; cases hn
    | some x =>
      rw [hx] at hn
      cases x with
      | none => cases hn
      | some x =>
        cases x with
        | inl p' => simp [handoff] at hn
        | inr rk =>
          simp only [Option.map_some, Option.bind_some, handoff] at hn
          exfalso
          cases rk <;> simp only [Role.start, Option.map_some, Option.some.injEq,
            Sum.inr.injEq] at hn <;> subst hn <;>
            simp [nextKind, idleKind, loaderKind, mmaKind, storeKind, softmaxKind, corrKind,
              Idle.start, Softmax.start, Loader.start, Mma.start, Store.start] at hk
  · by_cases hk0 : nextKind (.inr r0) = .reg
    · refine ⟨e, List.mem_append_right _ (List.mem_singleton_self e), ?_⟩
      have hkop := site_kindOp (L := L) (g := g) (.inr r0) hc
      rw [hk0] at hkop
      generalize hop : ins.op = op at hkop hf
      cases op <;> simp only [kindOp, Bool.false_eq_true] at hkop
      rename_i inc n
      have hv : SetMaxNReg.validCount n = true := by
        by_contra hne
        have := OpPcsFast.mem kernel_regs_valid hc (by rw [hop]; simpa [badRegOp] using hne)
        simp at this
      obtain ⟨inst, rfl⟩ := fires_of_setMaxReg_op hv hf
      rfl
    · obtain ⟨x, hx, hr⟩ := hJ r0 rfl hk0
      exact ⟨x, List.mem_append_left _ hx, hr⟩

theorem prologue_time_lt (s : Prologue.Site) : Progress.Time.prologue s < Progress.Time.regT := by
  cases s <;> site_decide

theorem reg_time (L : Launch) (g : Nat) (r : Role) (h : nextKind (.inr r) = .reg) :
    stateTime L g (.inr r) = Progress.Time.regT := by
  rcases reg_site r h with ⟨s, rfl, hs⟩ | ⟨d, rfl, hs⟩ | ⟨d, rfl, hs⟩ |
      ⟨d, rfl, hs⟩ |
      ⟨d, rfl, hs⟩ | ⟨d, rfl, hs⟩ <;>
    simp [stateTime, Progress.Time.idle, Progress.Time.loader, Progress.Time.mma,
      Progress.Time.store, Progress.Time.softmax, Progress.Time.correction, hs]

/-- **A thread that has made no register request is no later than the requests' time.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.RegWaitFacts_before (hpre : Pre P L mem0)
    (hX : Consistent L kernel asms mem0 X) (_ht : V5.Frame.Tracked (code L) X) :
    ∀ {g : Nat}, g < L.threads →
      (∀ j pc inc n inst, X.get (g, j) ≠ some ⟨pc, .setMaxReg inc n inst⟩) →
      endTime L X g ≤ Progress.Time.regT := by
  intro g hg hno
  have noreg : ∀ j, ∀ x ∈ (X.tr g).take j, isReg x = false := by
    intro j x hx
    obtain ⟨i, -, hget⟩ := get_of_mem_take hx
    obtain ⟨pc, k⟩ := x
    cases k <;> simp only [isReg]
    exact absurd hget (hno i pc _ _ _)
  -- the time of a state the thread reaches without a register request
  have timeOf : ∀ j d, V5.Frame.stateAt (code L) X g j = some (some d) →
      stateTime L g d ≤ Progress.Time.regT ∧
        ((∃ p, d = .inl p) ∨ nextKind d = .reg) := by
    intro j d hσ
    rcases d with p | r
    · exact ⟨(prologue_time_lt p.site).le, .inl ⟨p, rfl⟩⟩
    · by_cases hk : nextKind (.inr r) = .reg
      · exact ⟨(reg_time L g r hk).le, .inr hk⟩
      · obtain ⟨x, hx, hr⟩ := reg_made hpre hX hg j r hσ hk
        rw [noreg j x hx] at hr
        cases hr
  unfold V5.Progress.threadTime; dsimp only [timed]
  split
  · rename_i d hσ
    exact (timeOf _ d hσ).1
  · exact Nat.zero_le _
  · rename_i hσ
    split
    · rename_i d hσ'
      -- the last event fired at `d` and stopped the machine
      have hlen : 0 < (X.tr g).length := by
        by_contra h0
        have hl : (X.tr g).length = 0 := by omega
        have h1 : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (code L g).init) := by
          rw [hl]
          exact V5.Frame.stateAt_zero
        rw [h1] at hσ
        cases hσ
      obtain ⟨hle, hk⟩ := timeOf _ d hσ'
      rcases hk with ⟨p, rfl⟩ | hk
      · have := prologue_time_lt p.site
        simp only [stateTime]
        omega
      · exfalso
        -- the last event is a register request
        have hj : (X.tr g).length - 1 < (X.tr g).length := by omega
        obtain ⟨e, he⟩ : ∃ e, X.get (g, (X.tr g).length - 1) = some e :=
          ⟨_, List.getElem?_eq_getElem hj⟩
        obtain ⟨t, ins, o, hat, -, hc, hf⟩ :=
          V5.Frame.fired_site (C := code L) (fun _ hg => sound hpre hg) hX he hσ' (.inl rfl)
        have hkop := site_kindOp (L := L) (g := g) d hc
        rw [hk] at hkop
        generalize hop : ins.op = op at hkop hf
        cases op <;> simp only [kindOp, Bool.false_eq_true] at hkop
        rename_i inc n
        have hv : SetMaxNReg.validCount n = true := by
          by_contra hne
          have := OpPcsFast.mem kernel_regs_valid hc (by rw [hop]; simpa [badRegOp] using hne)
          simp at this
        obtain ⟨inst, rfl⟩ := fires_of_setMaxReg_op hv hf
        exact hno _ _ _ _ _ he
    · exact Nat.zero_le _

/-- No role step returns to the role's register request (per role: its successor function never
yields its `setMaxReg` site). -/
@[expose] def NoRegReentry (L : Launch) : Prop :=
  ∀ {g : Nat} {r r' : Role} {e : Event}, (code L g).next (.inr r) e = some (some (.inr r')) →
    nextKind (.inr r') ≠ .reg

/-- **A thread at a register request has made none, and its last event is a cluster-barrier
operation.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.NextFacts_reg_entry (hpre : Pre P L mem0)
    (hX : Consistent L kernel asms mem0 X) (hnr : NoRegReentry L) :
    ∀ {g : Nat} {d : ThreadD}, g < L.threads →
      V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d) → nextKind d = .reg →
      (∃ pc op, X.get (g, (X.tr g).length - 1) = some ⟨pc, .cluster op⟩) ∧
        ∀ j pc inc n inst, X.get (g, j) ≠ some ⟨pc, .setMaxReg inc n inst⟩ := by
  intro g d hg hσ hk
  have htr := V5.Frame.trace (C := code L) (fun _ hg => sound hpre hg) hX hg
  have hJ := PTX.V5.Domain.SiteMachine.run_inv (sound hpre hg) htr
    (fun d es => (∀ p, d = .inl p → ∀ x ∈ es, Prologue.ProKind x.kind) ∧
      (∀ r, d = .inr r → nextKind (.inr r) = .reg →
        (∀ x ∈ es, isReg x = false) ∧
          ∃ x op, es.getLast? = some x ∧ x.kind = .cluster op))
    ⟨fun _ _ x hx => (List.not_mem_nil hx).elim, fun r h => (Sum.inl_ne_inr h).elim⟩ ?_ (.inl rfl)
  · obtain ⟨-, h2⟩ := hJ (X.tr g).length d (by rw [← V5.Frame.stateAt]; exact hσ)
    rw [List.take_length] at h2
    rcases d with p | r
    · obtain ⟨s⟩ := p
      cases s <;> simp [nextKind, prologueKind] at hk
    obtain ⟨hno, x, op, hl, hx⟩ := h2 r rfl hk
    refine ⟨⟨x.pc, op, ?_⟩, fun j pc inc n inst he => ?_⟩
    · rw [← hx]
      change (X.tr g)[(X.tr g).length - 1]? = some x
      rw [← List.getLast?_eq_getElem?]
      exact hl
    · have hx' := hno _ (List.mem_of_getElem? he)
      simp [isReg] at hx'
  intro d d' pre e t ins o hJ hat _ hc hf hn
  obtain ⟨hJ1, hJ2⟩ := hJ
  rcases d with p | r
  · change (Prologue.next L g p e).map (Option.bind · (handoff L g)) = some (some d') at hn
    have hat' : Prologue.AtD L g p t :=
      hat
    cases hx : Prologue.next L g p e with
    | none => rw [hx] at hn; cases hn
    | some x =>
      rw [hx] at hn
      cases x with
      | none => cases hn
      | some x =>
        have hev : Prologue.EvOk L g p.site e.kind := by
          rcases Prologue.event_cases hpre hat' hc hf with h | ⟨-, h⟩
          · exact h
          · exact absurd hx (h x)
        have hall : ∀ y ∈ pre ++ [e], Prologue.ProKind y.kind := by
          intro y hy
          rcases List.mem_append.mp hy with hy | hy
          · exact hJ1 p rfl y hy
          · rw [List.mem_singleton.mp hy]; exact hev.proKind
        cases x with
        | inl p' =>
          simp only [Option.map_some, Option.bind_some, handoff, Option.some.injEq] at hn
          subst hn
          exact ⟨fun _ _ => hall, fun r h => (Sum.inl_ne_inr h).elim⟩
        | inr rk =>
          have hs : p.site = .clWait := by
            obtain ⟨s⟩ := p
            cases s <;> simp only [Prologue.next] at hx
            all_goals (repeat' split at hx) <;> simp_all
          refine ⟨fun p' h => ?_, fun r _ _ => ?_⟩
          · simp only [Option.map_some, Option.bind_some, handoff] at hn
            subst h
            cases rk <;> simp [Role.start] at hn
          · rw [hs] at hev
            obtain ⟨op, hop⟩ := hev
            refine ⟨fun y hy => ?_, e, op, by simp, hop⟩
            have hk := hall y hy
            obtain ⟨pc, k⟩ := y
            cases k <;> simp only [Prologue.ProKind] at hk <;> rfl
  · obtain ⟨r', rfl, -⟩ := code_next_inr hn
    refine ⟨fun p h => (Sum.inl_ne_inr h.symm).elim, fun r'' h hk => ?_⟩
    cases h
    exact absurd hk (hnr hn)

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Cross

-- ===== from FactsLoaderPoll =====
/-! # The loader's part of `Cross.PollAgree`

Two lanes of warp 14 polling at one position in one round poll one barrier with one parity. The
position names the site (`Loader.poll_site_inj`). At an item poll the round is the item (a use of
the item's first four) or the item's trips and the trip (a use of each trip) (`Counts.rounds`), so
the two lanes are at the same item and trip (`Loader.mul_add_inj`); at a drain poll the state is
past every item. The lanes are in one CTA, so they have one item count, and the ring registers are
those of one use (`Loader.ring_eq`). The barrier and the parity of a poll are those of the site and
the ring use (`Loader.wait_fact`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace Loader
open Work

/-- Two poll sites at one position are one site. -/
theorem poll_site_inj (s s' : Site) (h : s.pc ∈ waitPcs) (h' : s'.pc ∈ waitPcs)
    (hp : s.pc = s'.pc) : s = s' := by
  rcases site_wait s' h' with ⟨u, rfl⟩ | ⟨k, rfl⟩ | rfl
  · exact wait_pc_inj s u h hp
  · rcases site_wait s h with ⟨u, rfl⟩ | ⟨k', rfl⟩ | rfl
    · exfalso; revert hp; revert k; cases u <;> decide
    · fin_cases k <;> fin_cases k' <;> first | rfl | (exfalso; revert hp; decide)
    · exfalso; revert hp; revert k; decide
  · rcases site_wait s h with ⟨u, rfl⟩ | ⟨k', rfl⟩ | rfl
    · exfalso; revert hp; cases u <;> decide
    · exfalso; revert hp; revert k'; decide
    · rfl

/-- A number written as `a N + b` with `b < N` determines `a` and `b`. -/
theorem mul_add_inj {a b a' b' N : Nat} (h : a * N + b = a' * N + b') (hb : b < N)
    (hb' : b' < N) : a = a' ∧ b = b' := by
  have hN : 0 < N := by omega
  have h1 : (a * N + b) / N = a := by
    rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hb, Nat.add_zero]
  have h2 : (a' * N + b') / N = a' := by
    rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hb', Nat.add_zero]
  have h3 : (a * N + b) % N = b := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  have h4 : (a' * N + b') % N = b' := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb']
  exact ⟨by rw [← h1, h, h2], by rw [← h3, h, h4]⟩

/-- The ring use and the Q parity count of a state are functions of its site, item, trip and
the item count. -/
theorem ring_eq {g h : Nat} {a b : D} (hs : a.site = b.site) (hns : a.site ≠ .setMaxReg)
    (hT : T L g = T L h)
    (hi : a.site.inItem = true → a.i = b.i) (ht : a.site.inTrip = true → a.t = b.t) :
    kvB L g a = kvB L h b ∧ qB L g a = qB L h b := by
  obtain ⟨sa, ia, ta, xa, ya, za⟩ := a
  obtain ⟨sb, ib, tb, xb, yb, zb⟩ := b
  simp only at hs hns hi ht
  subst hs
  cases sa <;> (try cases ‹UseK›) <;> simp_all [kvB, qB, Site.inItem, Site.inTrip]

/-- At use `u`'s poll site, the use's rounds: the item, or the item's trips and the trip. -/
theorem roundOf_wait {g : Nat} {d : D} {u : UseK} (hs : d.site = .wait u) :
    roundOf L g d u = if u.trip then d.i * (n L - 1) + d.t else d.i := by
  obtain ⟨site, i, t, x, y, z⟩ := d
  simp only at hs
  subst hs
  cases u <;> simp [roundOf, Site.inTrip, Site.ord, UseK.word, UseK.trip]

end Loader

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **`Cross.PollAgree` for warp 14**: two lanes polling at one position in one round poll one
barrier with one parity. -/
theorem Cross.PollAgree_loader : ∀ {g h k k' pc p p' : Nat} {m m' : Loc}
    {ok ok' acq acq' : Bool} {sc sc' : MbarScope} {d d' : ThreadD}, warpOf L g = 14 →
    SameWarp L g h → St L X g k = some (some d) → St L X h k' = some (some d') →
    X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩ →
    X.get (h, k') = some ⟨pc, .wait m' p' ok' acq' sc'⟩ →
    pollRound pc ((X.tr g).take k) = pollRound pc ((X.tr h).take k') → m = m' ∧ p % 2 = p' % 2 := by
  intro g h k k' pc p p' m m' ok ok' acq acq' sc sc' d d' hw hs _ _ he he' hr
  have hcta : ctaOf L g = ctaOf L h := hs.1.2.2
  have hwh : warpOf L h = 14 := by have := hs.2; simp only [warpOf] at hw ⊢; omega
  obtain ⟨a, ta, ia, oa, -, hJa, hha, hia, hca, hfa⟩ :=
    Loader.origin hpre hX ht he nofun (by simp [Prologue.ProKind]) hw
  obtain ⟨b, tb, ib, ob, -, hJb, hhb, hib, hcb, hfb⟩ :=
    Loader.origin hpre hX ht he' nofun (by simp [Prologue.ProKind]) hwh
  obtain ⟨ba, -, hma, -, -, hba, hpa⟩ :=
    Loader.wait_fact hpre (V5.Frame.lt_of_get hX he) hJa hia hha hca hfa rfl
  obtain ⟨bb, -, hmb, -, -, hbb, hpb⟩ :=
    Loader.wait_fact hpre (V5.Frame.lt_of_get hX he') hJb hib hhb hcb hfb rfl
  have hpca : pc = a.site.pc := Loader.fires_pc hfa
  have hpcb : pc = b.site.pc := Loader.fires_pc hfb
  have hwa := OpPcsFast.mem Loader.kernel_wait_pcs hca (Loader.waitOp_of hfa rfl)
  have hwb := OpPcsFast.mem Loader.kernel_wait_pcs hcb (Loader.waitOp_of hfb rfl)
  have hsite : a.site = b.site := Loader.poll_site_inj _ _ hwa hwb (hpca.symm.trans hpcb)
  have hT : Work.T L g = Work.T L h := by
    simp only [Work.T, Work.cid, clusterOf]
    rw [hcta]
  -- the item and the trip, from the rounds at an item poll
  have hit : (a.site.inItem = true → a.i = b.i) ∧ (a.site.inTrip = true → a.t = b.t) := by
    rcases Loader.site_wait a.site hwa with ⟨u, hu⟩ | ⟨kk, hu⟩ | hu
    · have hra := hJa.rounds u
      have hrb := hJb.rounds u
      have hpu : (Loader.Site.wait u).pc = pc := by rw [← hu, ← hpca]
      rw [hpu] at hra hrb
      have hround : Loader.roundOf L g a u = Loader.roundOf L h b u := by
        rw [← hra, ← hrb, hr]
      rw [Loader.roundOf_wait hu, Loader.roundOf_wait (hsite ▸ hu)] at hround
      cases hu' : u.trip
      · simp only [hu', Bool.false_eq_true, ↓reduceIte] at hround
        refine ⟨fun _ => hround, fun htr => ?_⟩
        rw [hu] at htr
        cases u <;> simp [Loader.UseK.trip, Loader.Site.inTrip] at hu' htr
      · simp only [hu', ↓reduceIte] at hround
        have hta := hia.trip (by
          rw [hu]; cases u <;> simp_all [Loader.UseK.trip, Loader.Site.inTrip])
        have htb := hib.trip (by
          rw [← hsite, hu]; cases u <;> simp_all [Loader.UseK.trip, Loader.Site.inTrip])
        obtain ⟨h1, h2⟩ := Loader.mul_add_inj hround (by omega) (by omega)
        exact ⟨fun _ => h1, fun _ => h2⟩
    · rw [hu]; exact ⟨fun h => by simp [Loader.Site.inItem] at h,
        fun h => by simp [Loader.Site.inTrip] at h⟩
    · rw [hu]; exact ⟨fun h => by simp [Loader.Site.inItem] at h,
        fun h => by simp [Loader.Site.inTrip] at h⟩
  have hns : a.site ≠ .setMaxReg := by
    rcases Loader.site_wait a.site hwa with ⟨u, hu⟩ | ⟨kk, hu⟩ | hu <;> rw [hu] <;> simp
  obtain ⟨hB, hQ⟩ := Loader.ring_eq hsite hns hT hit.1 hit.2
  refine ⟨?_, ?_⟩
  · rw [hma, hmb, hba, hbb, hsite, hB, hcta]
  · rw [hpa, hpb, hsite, hB, hQ]

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsMmaBase =====
/-! # The MMA warp's events, from its machine

The tools of the MMA warp's thread facts:

* an event of a thread of warp 12 that is not of the prologue's kinds fires from a state of the
  MMA role, with the role's run invariant `Mma.Counts` over the thread's earlier events, its
  state invariant, the register facts of its site and the site's instruction (`mma_state`; with
  a successor state when the event does not end the thread, `mma_state_cont`);
* a thread whose elections all use the full mask (every election of the kernel does) led every
  election of its trace or none (`mma_lead`), and a thread at a site of the elected lane led
  them all (`lead_of_site`);
* the arrival and the polls of a site (`arrive_ev`, `wait_ev`), and the `bar.sync 2` of each
  ordinal below the site's count (`bar2_nth`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A role state of a thread of warp 12 is an MMA state. -/
theorem mma_of_warp (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X) {g k : Nat}
    {r : Role} (hg : g < L.threads) (hw : warpOf L g = 12)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr r))) : ∃ d, r = .mma d := by
  have h := role_warp_run hpre hg (V5.Frame.trace (C := code L) (fun _ hg => sound hpre hg) hX hg) k
    r hσ
  rw [hw] at h
  cases r <;> simp only [Role.kind, RoleKind.Warp] at h <;> first | omega | exact ⟨_, rfl⟩

/-- **The MMA state of an event of warp 12** that is not of the prologue's kinds. -/
theorem mma_state (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hw : warpOf L g = 12) (hp : ¬ Prologue.ProKind e.kind) (hub : ∀ f, e.kind ≠ .ub f) :
    ∃ (d : Mma.D) (t : TState) (ins : Instr) (o : Option TState),
      V5.Frame.stateAt (code L) X g k = some (some (.inr (.mma d))) ∧
      Mma.Counts L g d ((X.tr g).take k) ∧ Mma.Inv L g d ∧ t.pc = d.site.pc ∧
      Mma.BaseOk d ∧ Mma.AtD L g d t ∧ kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl asms L g t ins.op) e o := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨d, t, ins, o, hσ, hJ, hat, hi, hc, hf⟩ :=
    event_origin hpre hX ht (fun g hg => roleJ_run hpre hg) he
      (fun pc f h => hub f (by rw [h]))
  rcases d with p | r
  · exact absurd (pro_event hpre hX he hσ hub).proKind hp
  · obtain ⟨m, rfl⟩ := mma_of_warp hpre hX hg hw hσ
    exact ⟨m, t, ins, o, hσ, hJ, hi.1, Mma.atD_pc hat, hi.2, hat, hc, hf⟩

/-- **The MMA state of a continuing event of warp 12.** -/
theorem mma_state_cont (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hw : warpOf L g = 12) (hp : ¬ Prologue.ProKind e.kind) (hend : ¬ EventEnds e) :
    ∃ (d : Mma.D) (t : TState) (ins : Instr) (u : TState),
      V5.Frame.stateAt (code L) X g k = some (some (.inr (.mma d))) ∧
      Mma.Counts L g d ((X.tr g).take k) ∧ Mma.Inv L g d ∧ t.pc = d.site.pc ∧
      Mma.BaseOk d ∧ Mma.AtD L g d t ∧ kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u) := by
  obtain ⟨d, t, ins, o, hσ, hJ, hi, hpc, hs, h, hc, hf⟩ :=
    mma_state hpre hX ht he hw hp fun f hk => hend (.inl ⟨f, hk⟩)
  cases o with
  | none => exact absurd (fires_none_ends hf) hend
  | some u => exact ⟨d, t, ins, u, hσ, hJ, hi, hpc, hs, h, hc, hf⟩

/-- Every election of a thread uses the full mask. -/
theorem elect_mask_full (hX : Consistent L kernel asms mem0 X) (g : Nat) :
    ElectMask 4294967295 (X.tr g) := fun e he mask inst ld hk => by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
  exact elect_full hX (e := (g, j)) (pc := e.pc) (show (X.tr g)[j]? = _ by rw [hj, ← hk])

/-- A thread led every election of its trace or none. -/
theorem mma_lead (hX : Consistent L kernel asms mem0 X) (g : Nat) :
    ElectLead L g (X.tr g) ∨ ElectNonLead L g (X.tr g) :=
  electLead_or_nonLead hX.elect (elect_mask_full hX g)

/-- A thread at a site of the elected lane led every election of its trace. -/
theorem lead_of_site (hX : Consistent L kernel asms mem0 X) {g k : Nat} {d : Mma.D}
    (hJ : Mma.Counts L g d ((X.tr g).take k)) (hl : d.site.lead = true) :
    ElectLead L g (X.tr g) := by
  rcases mma_lead hX g with h | h
  · exact h
  · exact absurd hl (by rw [(hJ.nonLead (h.take k)).1]; decide)

/-- An event of a prefix of the thread's trace is an event of the execution before its end. -/
theorem mem_take_get {g k : Nat} {x : Event} (hx : x ∈ (X.tr g).take k) :
    ∃ j < k, X.get (g, j) = some x :=
  get_of_mem_take hx

/-- An event at a position below `k` is in the prefix of length `k`. -/
theorem mem_take_of_get {g j k : Nat} {e : Event} (he : X.get (g, j) = some e) (hj : j < k) :
    e ∈ (X.tr g).take k :=
  List.mem_iff_getElem?.mpr ⟨j, by rw [List.getElem?_take_of_lt hj]; exact he⟩

/-- **The `bar.sync 2` of each ordinal below the site's count** comes before the state. -/
theorem bar2_nth {g k n : Nat} {d : Mma.D} (hJ : Mma.Counts L g d ((X.tr g).take k))
    (hn : n < Mma.bar2A d.site) : ∃ b < k, Bar2Sync X g b n := by
  have hc := hJ.bar2
  obtain ⟨j, e, hj, he, hp, hcnt⟩ := exists_nthEv (X := X) (p := Execution.isBarId 2) (g := g)
    (k := k) (n := n) (by omega)
  refine ⟨j, hj, e.pc, ?_, hcnt⟩
  rw [he, ← hJ.bar2Sync e (mem_take_of_get he hj) hp]

/-- The parity of a site's poll. -/
@[expose] def Mma.pollPar (L : Launch) (d : Mma.D) : Nat :=
  match d.site with
  | .qWait _ => d.i % 2
  | .kvWait k => Mma.kvPar L d.i (Mma.kvU k d.t)
  | .pWait _ | .p2Wait _ _ => Mma.pPar L d.i d.t
  | _ => 0

/-- **A poll of an MMA site** is of the site's poll barrier of the thread's CTA, with the site's
parity. -/
theorem wait_ev {g : Nat} {d : Mma.D} {e : Event} {m : Loc} {p : Nat} {ok acq : Bool}
    {sc : MbarScope} (hev : Mma.Ev L g d e) (hk : e.kind = .wait m p ok acq sc) :
    ∃ B, Mma.pollBar L d = some B ∧ m = Mma.bar L g B ∧ p = Mma.pollPar L d := by
  obtain ⟨site, i, t, base⟩ := d
  cases site <;> simp only [Mma.Ev] at hev <;> simp only [Mma.pollBar, Mma.pollPar]
  case qWait k | kvWait k | pWait k | p2Wait k _ | waitDealloc =>
    obtain ⟨ok', acq', sc', h⟩ := hev
    rw [hk] at h
    obtain ⟨rfl, rfl, -⟩ := Kind.wait.inj h
    exact ⟨_, rfl, rfl, rfl⟩
  case arrivePeer =>
    obtain ⟨rel, sc', h⟩ := hev
    rw [hk] at h
    cases h
  case commit c =>
    rw [hk] at hev
    cases hev
  case mma b j => exact absurd (by rw [hk]; trivial) (Mma.notObject_of_mma hev)
  all_goals exact absurd (by rw [hk]; trivial) hev.1

/-- **An arrival of an MMA site** is the hand-off: one arrival on the peer's handshake
barrier. -/
theorem arrive_ev {g : Nat} {d : Mma.D} {e : Event} {m : Loc} {tx c : Nat} {rel : Bool}
    {sc : MbarScope} (hev : Mma.Ev L g d e) (hk : e.kind = .arrive m tx c rel sc) :
    d.site = .arrivePeer ∧ m = FBar.loc L (Mma.peer L g) .dealloc ∧ tx = 0 ∧ c = 1 := by
  obtain ⟨site, i, t, base⟩ := d
  cases site <;> simp only [Mma.Ev] at hev
  case arrivePeer =>
    obtain ⟨rel', sc', h⟩ := hev
    rw [hk] at h
    obtain ⟨rfl, rfl, rfl, -⟩ := Kind.arrive.inj h
    exact ⟨rfl, rfl, rfl, rfl⟩
  case qWait k | kvWait k | pWait k | p2Wait k _ | waitDealloc =>
    obtain ⟨ok', acq', sc', h⟩ := hev
    rw [hk] at h
    cases h
  case commit c =>
    rw [hk] at hev
    cases hev
  case mma b j => exact absurd (by rw [hk]; trivial) (Mma.notObject_of_mma hev)
  all_goals exact absurd (by rw [hk]; trivial) hev.1

/-- The peer of the hand-off is the other CTA of the pair. -/
theorem peer_eq (hpre : Pre P L mem0) (g : Nat) : Mma.peer L g = pairCta (ctaOf L g) := by
  simp only [Mma.peer, clusterOf, ctaOf, Mma.rank,
    Launch.oneDim_clusterOfCta hpre.oneDimLaunch.1, hpre.cluster, pairCta]

/-- The last event of a prefix is the event before its end. -/
theorem getLast_take {g k : Nat} {x : Event} (h : ((X.tr g).take k).getLast? = some x)
    (hk : k ≤ (X.tr g).length) : ∃ j, k = j + 1 ∧ X.get (g, j) = some x := by
  cases k with
  | zero => simp at h
  | succ j =>
    refine ⟨j, rfl, ?_⟩
    rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left hk, Nat.add_sub_cancel,
      List.getElem?_take_of_lt (by omega)] at h
    exact h

/-- An event that is no poll leaves the successful polls of a prefix. -/
theorem okPolls_take_succ {g j : Nat} {x : Event} (m : Loc) (he : X.get (g, j) = some x)
    (hx : ∀ l p ok acq sc, x.kind ≠ .wait l p ok acq sc) :
    okPolls m ((X.tr g).take (j + 1)) = okPolls m ((X.tr g).take j) := by
  have he' : (X.tr g)[j]? = some x := he
  rw [List.take_add_one, he', Option.toList_some, okPolls_snoc, okPoll_notWait hx]
  rfl

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsTmemAlloc =====
/-! # The Tensor Memory allocation, from the MMA warp's run invariant

Only the MMA warp's sites are paired Tensor Memory instructions (`kernel_tmem_pcs`), so every
allocation, relinquishment and deallocation fires at an MMA state (`tmem_state`), where the run
invariant counts the thread's earlier operations (`Mma.Counts.tmem`): the allocation of 512
columns into the base word is the first, the relinquishment the second, the deallocation the
third, and the thread exits after the three (`TmemFacts.event`, `TmemFacts.exit`). The
deallocation frees the column the read-back of the base word returned (`Counts.baseRead`). The
events on barrier 2 are the two `bar.sync 2, 416` after the allocation and after the
relinquishment (`Counts.bar2`); the deallocation follows the second and the successful acquire
poll of the own handshake barrier (`Counts.dealloc`). Lane 0's address store is the event after
its allocation, before barrier 2 (`Counts.allocWrite`, `Counts.wrote`).

The facts that hold of every thread because only warp 12 makes the event are stated as fields;
those whose other roles' part is another package's are stated for warp 12 (`Facts.Mma.*`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-! ### Only the MMA warp makes paired Tensor Memory operations -/

/-- The positions of the paired Tensor Memory instructions. -/
abbrev tmemPcs : List Nat := [Ref.Sites.tmemAlloc_0, Ref.Sites.tmemRelinquish_0,
  Ref.Sites.tmemDealloc_0]

theorem kernel_tmem_pcs : OpPcsFast kernel.code tmemOp tmemPcs = true := by
  decide +kernel

theorem Loader.site_not_tmem (s : Loader.Site) : s.pc ∉ tmemPcs := by
  cases s <;> site_decide

theorem Store.site_not_tmem (s : Store.Site) : s.pc ∉ tmemPcs := by
  cases s <;> site_decide

theorem Idle.site_not_tmem (s : Idle.Site) : s.pc ∉ tmemPcs := by
  cases s <;> site_decide

theorem Correction.site_not_tmem (s : Correction.Site) : s.pc ∉ tmemPcs := by
  cases s <;> site_decide

theorem Softmax.site_not_tmem (s : Softmax.Site) : s.pc ∉ tmemPcs := by
  cases s <;> site_decide

/-- **A paired Tensor Memory operation fires at an MMA state** of a thread of warp 12. -/
theorem tmem_state (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k pc : Nat} {grp : CtaGroup} {dst : Option Loc}
    {act : Tmem.Request} (he : X.get (g, k) = some ⟨pc, .tc (.resource grp dst act)⟩) :
    warpOf L g = 12 ∧ ∃ (d : Mma.D) (t : TState) (ins : Instr) (u : TState),
      Mma.Counts L g d ((X.tr g).take k) ∧ Mma.Inv L g d ∧ t.pc = d.site.pc ∧
      Mma.BaseOk d ∧ Mma.AtD L g d t ∧ kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl asms L g t ins.op) ⟨pc, .tc (.resource grp dst act)⟩
        (some u) := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨d, t, ins, o, hσ, hJ, hat, hi, hc, hf⟩ :=
    event_origin hpre hX ht (fun g hg => roleJ_run hpre hg) he nofun
  cases o with
  | none => exact absurd (fires_none_ends hf) (by rintro (⟨f, h⟩ | h) <;> cases h)
  | some u =>
  have hpc := OpPcsFast.mem kernel_tmem_pcs hc (fires_resource_op hf rfl)
  rcases d with p | r
  · exact absurd (pro_event hpre hX he hσ (fun f h => by cases h)).proKind
      (by simp [Prologue.ProKind])
  cases r with
  | idle s => exact absurd hpc (Idle.site_not_tmem s.site)
  | loader l => exact absurd hpc (Loader.site_not_tmem l.site)
  | store s => exact absurd hpc (Store.site_not_tmem s.site)
  | softmax s => exact absurd hpc (Softmax.site_not_tmem s.site)
  | corr c => exact absurd hpc (Correction.site_not_tmem c.site)
  | mma m =>
    have hw : RoleKind.Warp .mma (warpOf L g) :=
      role_warp_run hpre hg (V5.Frame.trace (C := code L) (fun _ hg => sound hpre hg) hX hg) k
        (.mma m) hσ
    exact ⟨hw, m, t, ins, u, hJ, hi.1, Mma.atD_pc hat, hi.2, hat, hc, hf⟩

/-- The site of a paired Tensor Memory operation: the allocation, the relinquishment or the
deallocation, with its operation. -/
theorem tmem_site (hpre : Pre P L mem0) {g pc : Nat} {grp : CtaGroup} {dst : Option Loc}
    {act : Tmem.Request} {d : Mma.D} {t u : TState} {ins : Instr}
    (h : Mma.AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) ⟨pc, .tc (.resource grp dst act)⟩
      (some u)) :
    (d.site = .alloc ∧ grp = .two ∧ dst = some (Mma.baseAt L g) ∧ act = .alloc 512) ∨
    (d.site = .relinquish ∧ grp = .two ∧ act = .relinquish) ∨
    (d.site = .dealloc ∧ grp = .two ∧ ∃ a, act = .dealloc a 512 ∧
      ∀ col, d.base = b32 col → a = col % 2 ^ 32) := by
  have hop := Mma.tmemOp_site hpre h hc hf
  obtain ⟨site, i, tt, base⟩ := d
  cases site <;> simp [Tmem.Pair.isTmemOp, Mma.tmemEv] at hop
  · have hk := Mma.alloc_site hpre rfl h hc hf
    simp only [Kind.tc.injEq, TcKind.resource.injEq] at hk
    exact .inl ⟨rfl, hk.1, hk.2.1, hk.2.2⟩
  · code_at hc
    subst hc
    obtain ⟨h1, -, h3⟩ := fires_tcRelinquish_resource hf rfl
    exact .inr (.inl ⟨rfl, h1, h3⟩)
  · obtain ⟨a, hk, hb⟩ := Mma.dealloc_site rfl h hc hf
    simp only [Kind.tc.injEq, TcKind.resource.injEq] at hk
    exact .inr (.inr ⟨rfl, hk.1, a, hk.2.2, hb⟩)

/-- The bytes of a 32-bit value rebuild it. -/
theorem rebuild_b32 (col : Nat) : rebuild 3 ((b32 col).toBytes.map some) = .ok (b32 col) := by
  simp [rebuild, b32, Value.toBytes, Value.bytes, Value.byteAt, List.range, List.range.loop,
    pure, Except.pure]

/-! ### `TmemFacts` -/

/-- **The field `TmemFacts.event`.** -/
theorem TmemFacts_event (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k pc : Nat} {grp : CtaGroup} {dst : Option Loc}
    {act : Tmem.Request} (_ : g < L.threads)
    (he : X.get (g, k) = some ⟨pc, .tc (.resource grp dst act)⟩) :
    warpOf L g = 12 ∧ grp = .two ∧ Tmem.Pair.TmemShape (Tmem.Pair.tmemOps ((X.tr g).take k)) act ∧
      ∀ n, act = .alloc n → dst = some (baseLoc L (ctaOf L g)) := by
  obtain ⟨hw, d, t, ins, u, hJ, -, -, hs, h, hc, hf⟩ := tmem_state hpre hX ht he
  rw [hJ.tmem]
  rcases tmem_site hpre h hc hf with ⟨hd, rfl, rfl, rfl⟩ | ⟨hd, rfl, rfl⟩ |
    ⟨hd, rfl, a, rfl, -⟩ <;> rw [hd]
  · exact ⟨hw, rfl, rfl, fun _ _ => rfl⟩
  · exact ⟨hw, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨hw, rfl, ⟨a, rfl⟩, fun _ h => by cases h⟩

/-- **The field `TmemFacts.exit`.** -/
theorem TmemFacts_exit (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k pc : Nat} (_ : g < L.threads) (hw : warpOf L g = 12)
    (he : X.get (g, k) = some ⟨pc, .exit⟩) : Tmem.Pair.tmemOps ((X.tr g).take k) = 3 := by
  obtain ⟨d, t, ins, o, -, hJ, -, -, -, -, hc, hf⟩ :=
    mma_state hpre hX ht he hw (by simp [Prologue.ProKind]) (fun f h => by cases h)
  rw [hJ.tmem, Mma.exit_site hc hf rfl]
  rfl

/-- **The field `TmemFacts.dealloc_base`.** -/
theorem TmemFacts_dealloc_base (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k pc : Nat} {grp : CtaGroup} {dst : Option Loc}
    {a n : Nat} (_ : g < L.threads)
    (he : X.get (g, k) = some ⟨pc, .tc (.resource grp dst (.dealloc a n))⟩) :
    ∃ j < k, ∃ pcr ra bs, X.get (g, j) = some ⟨pcr, .rd ra bs⟩ ∧
      ra.loc = baseLoc L (ctaOf L g) ∧ ra.size = 4 ∧
      ∀ col, bs = (b32 col).toBytes.map some → a = col % 2 ^ 32 := by
  obtain ⟨-, d, t, ins, u, hJ, -, -, hs, h, hc, hf⟩ := tmem_state hpre hX ht he
  rcases tmem_site hpre h hc hf with ⟨-, -, -, h'⟩ | ⟨-, -, h'⟩ | ⟨hd, -, a', ha, hb⟩
  · cases h'
  · cases h'
  obtain ⟨rfl, -⟩ := Tmem.Request.dealloc.inj ha
  obtain ⟨x, hx, ra, bs, hk, hloc, hsz, hreb⟩ := hJ.baseRead (by rw [hd]; decide)
  obtain ⟨j, hj, hgj⟩ := mem_take_get hx
  refine ⟨j, hj, x.pc, ra, bs, by rw [hgj, ← hk], hloc, hsz, fun col hcol => hb col ?_⟩
  rw [hcol, rebuild_b32] at hreb
  exact (Except.ok.inj hreb).symm

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsTmemLife =====
/-! # The lifetime of the Tensor Memory allocation, from the MMA warp's run invariant

The MMA warp's barrier-2 events, hand-off and base word:

* an event of warp 12 on barrier 2 is one of its two `bar.sync 2, 416` (`Mma.bar2_site`), after
  its allocation (`Counts.tmem`); a deallocation, an MMA and the hand-off arrival come after the
  `bar.sync` of the ordinals 1, 0 and 1 (`Counts.bar2`, `bar2_nth`);
* the only arrival of warp 12 is the hand-off, once, on the peer's handshake barrier, a release
  widened to cluster scope (`Counts.handoff`, the assumption `clusterMbar` at `1121`); its only
  poll of a handshake barrier is of its own, parity 0, an acquire widened to cluster scope
  (`1122`), and the deallocation follows a successful one (`Counts.dealloc`);
* the only write of warp 12 is lane 0's address store, the event after its allocation; its reads
  of the base word follow its first `bar.sync 2` (`Counts.allocWrite`, `Counts.wrote`).

Only the MMA warp issues MMAs (`kernel_issue_pcs`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-! ### The hand-off and the handshake polls of warp 12 -/

theorem asms_cluster_1121 : asms.any (·.clusterScopeMbar 1121) = true := by decide +kernel
theorem asms_cluster_1122 : asms.any (·.clusterScopeMbar 1122) = true := by decide +kernel

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **An arrival of warp 12** is its hand-off: once, on the peer's handshake barrier, one arrival
without bytes, a release at cluster scope, at the site after its second `bar.sync 2`. -/
theorem mma_arrive {g k pc tx c : Nat} {m : Loc} {rel : Bool} {sc : MbarScope}
    (hw : warpOf L g = 12) (he : X.get (g, k) = some ⟨pc, .arrive m tx c rel sc⟩) :
    ∃ d : Mma.D, Mma.Counts L g d ((X.tr g).take k) ∧ d.site = .arrivePeer ∧
      m = FBar.loc L (Mma.peer L g) .dealloc ∧ tx = 0 ∧ c = 1 ∧ rel = true ∧ sc = .cluster := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨d, t, ins, u, -, hJ, hiM, hpc, hbM, h, hc, hf⟩ :=
    mma_state_cont hpre hX ht he hw (by simp [Prologue.ProKind])
      (by rintro (⟨f, h⟩ | h) <;> cases h)
  have hev := Mma.site_event hpre hg h ⟨hiM, hbM⟩ hc hf
  obtain ⟨hs, rfl, rfl, rfl⟩ := arrive_ev hev rfl
  obtain ⟨b, off, tx', c', cl, sc0, st, hop, hfl⟩ := fires_arrive_flags hf rfl
  rw [hs] at hc hpc
  code_at hc
  subst hc
  simp only [Op.mbarArrive.injEq] at hop
  obtain ⟨-, -, -, -, -, rfl, rfl, -⟩ := hop
  exact ⟨d, hJ, hs, rfl, rfl, rfl, rfl, hfl (by rw [hpc]; exact asms_cluster_1121) rfl rfl⟩

/-- **A poll of warp 12** is of its site's poll barrier of its CTA, with the site's parity. -/
theorem mma_wait {g k pc p : Nat} {m : Loc} {ok acq : Bool} {sc : MbarScope} (hw : warpOf L g = 12)
    (he : X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩) :
    ∃ (d : Mma.D) (B : FBar) (t : TState) (ins : Instr), Mma.Counts L g d ((X.tr g).take k) ∧
      Mma.Inv L g d ∧ Mma.pollBar L d = some B ∧ m = Mma.bar L g B ∧ p = Mma.pollPar L d ∧
      t.pc = d.site.pc ∧ kernel.code[d.site.pc]? = some ins ∧
      ∃ p' b off par sc0, ins.op = .mbarWait p' b off par acq sc0 ∧
        (asms.any (·.clusterScopeMbar t.pc) = true → acq = true → sc0 = .cta → sc = .cluster) := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨d, t, ins, u, -, hJ, hi, hpc, hbM, h, hc, hf⟩ :=
    mma_state_cont hpre hX ht he hw (by simp [Prologue.ProKind])
      (by rintro (⟨f, h⟩ | h) <;> cases h)
  obtain ⟨B, hB, hm, hp⟩ := wait_ev (Mma.site_event hpre hg h ⟨hi, hbM⟩ hc hf) rfl
  exact ⟨d, B, t, ins, hJ, hi, hB, hm, hp, hpc, hc, fires_wait_flags hf rfl⟩

/-- **A poll of warp 12 on a handshake barrier** is of its own CTA's, parity 0, at the wait
site; a successful one acquires at cluster scope. -/
theorem mma_hs_wait {g k pc p cta : Nat} {ok acq : Bool} {sc : MbarScope} (hw : warpOf L g = 12)
    (he : X.get (g, k) = some ⟨pc, .wait (FBar.loc L cta .dealloc) p ok acq sc⟩) :
    ∃ d : Mma.D, Mma.Counts L g d ((X.tr g).take k) ∧ d.site = .waitDealloc ∧
      cta = ctaOf L g ∧ p = 0 ∧ acq = true ∧ sc = .cluster := by
  obtain ⟨d, B, t, ins, hJ, -, hB, hm, hp, hpc, hc, hfl⟩ := mma_wait hpre hX ht hw he
  obtain ⟨rfl, rfl⟩ := FBar.loc_inj hm
  have hs : d.site = .waitDealloc := by
    obtain ⟨site, i, tt, base⟩ := d
    cases site <;> simp [Mma.pollBar] at hB
    rfl
  rw [hs] at hc hpc
  code_at hc
  subst hc
  obtain ⟨p', b, off, par, sc0, hop, hfl⟩ := hfl
  simp only [Op.mbarWait.injEq] at hop
  obtain ⟨-, -, -, -, rfl, rfl⟩ := hop
  exact ⟨d, hJ, hs, rfl, by rw [hp, Mma.pollPar, hs], rfl,
    hfl (by rw [hpc]; exact asms_cluster_1122) rfl
    rfl⟩

/-- The site of an event of warp 12 on barrier 2: one of the two `bar.sync 2`. -/
theorem mma_bar2 {g k pc id : Nat} {cnt : Option Nat} {md : BarMode} (hw : warpOf L g = 12)
    (he : X.get (g, k) = some ⟨pc, .bar id cnt md⟩) (hid : id = 2) :
    ∃ d : Mma.D, Mma.Counts L g d ((X.tr g).take k) ∧ (d.site = .bar0 ∨ d.site = .bar1) := by
  subst hid
  obtain ⟨d, t, ins, u, -, hJ, -, -, -, -, hc, hf⟩ :=
    mma_state_cont hpre hX ht he hw (by simp [Prologue.ProKind])
      (by rintro (⟨f, h⟩ | h) <;> cases h)
  have hb := (Mma.bar2_site hpre hc hf).1
  refine ⟨d, hJ, ?_⟩
  obtain ⟨site, i, tt, base⟩ := d
  cases site <;> simp_all [Execution.isBarId, Mma.bar2Ev]

/-! ### `TmemFacts` (handshake, warp 12) -/

/-- **The field `TmemFacts.hs_arrive`, for warp 12.** -/
theorem TmemFacts_hs_arrive_mma {g k pc tx c cta : Nat} {m : Loc} {rel : Bool} {sc : MbarScope}
    (_ : g < L.threads) (hw : warpOf L g = 12)
    (he : X.get (g, k) = some ⟨pc, .arrive m tx c rel sc⟩) (hm : m = FBar.loc L cta .dealloc) :
    warpOf L g = 12 ∧ cta = pairCta (ctaOf L g) ∧ tx = 0 ∧ c = 1 ∧
      ∀ k' pc' tx' c' rel' sc', X.get (g, k') = some ⟨pc', .arrive m tx' c' rel' sc'⟩ → k' = k := by
  obtain ⟨d, hJ, hs, hm', rfl, rfl, -, -⟩ := mma_arrive hpre hX ht hw he
  rw [hm] at hm'
  obtain ⟨-, rfl⟩ := FBar.loc_inj hm'
  refine ⟨hw, peer_eq hpre g, rfl, rfl, fun k' pc' tx' c' rel' sc' he' => ?_⟩
  obtain ⟨d', hJ', hs', -⟩ := mma_arrive hpre hX ht hw he'
  have h1 := hJ.handoff
  have h2 := hJ'.handoff
  rw [hs] at h1
  rw [hs'] at h2
  simp only [Mma.handoffA] at h1 h2
  have ha : ∀ j pcj txj cj relj scj, X.get (g, j) = some ⟨pcj, .arrive m txj cj relj scj⟩ →
      ((X.tr g).take (j + 1)).countP (arrivesOn (FBar.loc L (Mma.peer L g) .dealloc)) =
        ((X.tr g).take j).countP (arrivesOn (FBar.loc L (Mma.peer L g) .dealloc)) + 1 :=
    fun j pcj txj cj relj scj hj => PTX.V5.Core.countP_take_succ hj (by
      simp [arrivesOn, sourceArrive, hm])
  unfold arrivals at h1 h2
  rcases Nat.lt_trichotomy k k' with hlt | heq | hgt
  · have := PTX.V5.Core.countP_take_mono (arrivesOn (FBar.loc L (Mma.peer L g) .dealloc)) (X.tr g)
      (show k + 1 ≤ k' by omega)
    have := ha k pc 0 1 rel sc he
    omega
  · exact heq.symm
  · have := PTX.V5.Core.countP_take_mono (arrivesOn (FBar.loc L (Mma.peer L g) .dealloc)) (X.tr g)
      (show k' + 1 ≤ k by omega)
    have := ha k' pc' tx' c' rel' sc' he'
    omega

/-- **The field `TmemFacts.hs_wait`, for warp 12.** -/
theorem TmemFacts_hs_wait_mma {g k pc p cta : Nat} {m : Loc} {ok acq : Bool} {sc : MbarScope}
    (_ : g < L.threads) (hw : warpOf L g = 12) (he : X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩)
    (hm : m = FBar.loc L cta .dealloc) :
    warpOf L g = 12 ∧ cta = ctaOf L g ∧ p = 0 := by
  subst hm
  obtain ⟨-, -, -, hc, hp, -⟩ := mma_hs_wait hpre hX ht hw he
  exact ⟨hw, hc, hp⟩

/-- **The field `ExitFacts.hs_wait`, for warp 12.** -/
theorem ExitFacts_hs_wait_mma {g k pc p cta : Nat} {acq : Bool} {sc : MbarScope} (_ : g < L.threads)
    (hw : warpOf L g = 12)
    (he : X.get (g, k) = some ⟨pc, .wait (FBar.loc L cta .dealloc) p true acq sc⟩) :
    acq = true ∧ sc = .cluster := by
  obtain ⟨-, -, -, -, -, ha, hs⟩ := mma_hs_wait hpre hX ht hw he
  exact ⟨ha, hs⟩

/-- **The field `TmemLifeFacts.hs_release`, for warp 12.** -/
theorem TmemLifeFacts_hs_release_mma {g y pc tx c cta : Nat} {rel : Bool} {sc : MbarScope}
    (_ : g < L.threads) (hw : warpOf L g = 12)
    (he : X.get (g, y) = some ⟨pc, .arrive (FBar.loc L cta .dealloc) tx c rel sc⟩) :
    rel = true ∧ sc = .cluster ∧ ∃ b < y, Bar2Sync X g b 1 := by
  obtain ⟨d, hJ, hs, -, -, -, hr, hsc⟩ := mma_arrive hpre hX ht hw he
  exact ⟨hr, hsc, bar2_nth hJ (by rw [hs]; decide)⟩

/-- **The field `ExitFacts.hs_arrive`, for warp 12.** -/
theorem ExitFacts_hs_arrive_mma {g k pc tx cnt cta : Nat} {rel : Bool} {sc : MbarScope}
    (hg : g < L.threads) (hw : warpOf L g = 12)
    (he : X.get (g, k) = some ⟨pc, .arrive (FBar.loc L cta .dealloc) tx cnt rel sc⟩) :
    rel = true ∧ sc = .cluster ∧
      ∃ i < k, ∃ pci cnti, X.IsBarrier (g, i) 2 cnti pci ∧ barOrd X g i 2 = 1 := by
  obtain ⟨hr, hsc, b, hb, pcb, hgb, ho⟩ := TmemLifeFacts_hs_release_mma hpre hX ht hg hw he
  exact ⟨hr, hsc, b, hb, pcb, some 416, hgb, ho⟩

/-! ### `TmemLifeFacts` -/

/-- **The field `TmemLifeFacts.bar2_alloc`.** -/
theorem TmemLifeFacts_bar2_alloc {g b pc : Nat} {cnt : Option Nat} {m : BarMode}
    (hg : g < L.threads) (hw : warpOf L g = 12) (he : X.get (g, b) = some ⟨pc, .bar 2 cnt m⟩) :
    ∃ j < b, ∃ pca grp dst n, X.get (g, j) = some ⟨pca, .tc (.resource grp dst (.alloc n))⟩ := by
  obtain ⟨d, hJ, hs⟩ := mma_bar2 hpre hX ht hw he rfl
  have h1 : 0 + 1 ≤ Tmem.Pair.tmemOps ((X.tr g).take b) := by
    rw [hJ.tmem]
    rcases hs with hs | hs <;> rw [hs] <;> decide
  obtain ⟨j, e, hj, hej, hp, hcnt⟩ := exists_nthEv (X := X) (p := Tmem.Pair.isTmemOp) h1
  unfold Tmem.Pair.isTmemOp at hp
  split at hp
  · rename_i grp dst act hk
    obtain ⟨-, -, hsh, -⟩ := TmemFacts_event hpre hX ht hg (get_kind hej hk)
    have hz : Tmem.Pair.tmemOps ((X.tr g).take j) = 0 := hcnt
    rw [hz] at hsh
    exact ⟨j, hj, e.pc, grp, dst, 512, by rw [get_kind hej hk, show act = _ from hsh]⟩
  · cases hp

/-- The site of a deallocation. -/
theorem dealloc_state {g k pc a n : Nat} {grp : CtaGroup} {dst : Option Loc}
    (he : X.get (g, k) = some ⟨pc, .tc (.resource grp dst (.dealloc a n))⟩) :
    warpOf L g = 12 ∧ ∃ d : Mma.D, Mma.Counts L g d ((X.tr g).take k) ∧ d.site = .dealloc := by
  obtain ⟨hw, d, t, ins, u, hJ, -, -, hs, h, hc, hf⟩ := tmem_state hpre hX ht he
  rcases tmem_site hpre h hc hf with ⟨-, -, -, h'⟩ | ⟨-, -, h'⟩ | ⟨hd, -⟩
  · cases h'
  · cases h'
  · exact ⟨hw, d, hJ, hd⟩

/-- **The field `TmemLifeFacts.dealloc_sync`.** -/
theorem TmemLifeFacts_dealloc_sync {g k pc a n : Nat} {grp : CtaGroup} {dst : Option Loc}
    (_ : g < L.threads) (he : X.get (g, k) = some ⟨pc, .tc (.resource grp dst (.dealloc a n))⟩) :
    ∃ b < k, Bar2Sync X g b 1 := by
  obtain ⟨-, d, hJ, hd⟩ := dealloc_state hpre hX ht he
  exact bar2_nth hJ (by rw [hd]; decide)

/-- **The field `TmemLifeFacts.dealloc_wait`.** -/
theorem TmemLifeFacts_dealloc_wait {g k pc a n : Nat} {grp : CtaGroup} {dst : Option Loc}
    (_ : g < L.threads) (he : X.get (g, k) = some ⟨pc, .tc (.resource grp dst (.dealloc a n))⟩) :
    ∃ w < k, ∃ pcw p, X.get (g, w) =
      some ⟨pcw, .wait (FBar.loc L (ctaOf L g) .dealloc) p true true .cluster⟩ := by
  obtain ⟨hw, d, hJ, hd⟩ := dealloc_state hpre hX ht he
  have h1 := hJ.dealloc
  rw [hd] at h1
  obtain ⟨j, pcj, p, acq, sc, hj, hgj⟩ := exists_okPoll (X := X) (by rw [h1]; decide)
  obtain ⟨-, -, -, -, -, rfl, rfl⟩ := mma_hs_wait hpre hX ht hw hgj
  exact ⟨j, hj, pcj, p, hgj⟩
end

/-- The positions of the MMAs. -/
abbrev issuePcs : List Nat := Ref.Sites.mma.toList

theorem kernel_issue_pcs : OpPcsFast kernel.code tcMmaOp issuePcs = true := by
  decide +kernel

theorem Loader.site_not_issue (s : Loader.Site) : s.pc ∉ issuePcs := by
  cases s <;> site_decide

theorem Store.site_not_issue (s : Store.Site) : s.pc ∉ issuePcs := by
  cases s <;> site_decide

theorem Idle.site_not_issue (s : Idle.Site) : s.pc ∉ issuePcs := by
  cases s <;> site_decide

theorem Correction.site_not_issue (s : Correction.Site) : s.pc ∉ issuePcs := by
  cases s <;> site_decide

theorem Softmax.site_not_issue (s : Softmax.Site) : s.pc ∉ issuePcs := by
  cases s <;> site_decide

/-- **An MMA fires at an MMA site of the MMA role.** -/
theorem mma_issue_state (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {x : EvId} (hm : IsMma X x) :
    warpOf L x.1 = 12 ∧ ∃ d : Mma.D, Mma.Counts L x.1 d ((X.tr x.1).take x.2) ∧ Mma.Inv L x.1 d ∧
      d.site.isMma = true := by
  obtain ⟨g, k⟩ := x
  obtain ⟨dd, sp, acc, mask, pc, he⟩ := hm
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨d, t, ins, o, hσ, hJ, hat, hi, hc, hf⟩ :=
    event_origin hpre hX ht (fun g hg => roleJ_run hpre hg) he nofun
  have hpc := OpPcsFast.mem kernel_issue_pcs hc (fires_tcMma_op hf rfl)
  rcases d with p | r
  · exact absurd (pro_event hpre hX he hσ (fun f h => by cases h)).proKind
      (by simp [Prologue.ProKind])
  cases r with
  | idle s => exact absurd hpc (Idle.site_not_issue s.site)
  | loader l => exact absurd hpc (Loader.site_not_issue l.site)
  | store s => exact absurd hpc (Store.site_not_issue s.site)
  | softmax s => exact absurd hpc (Softmax.site_not_issue s.site)
  | corr c => exact absurd hpc (Correction.site_not_issue c.site)
  | mma m =>
    have hw : RoleKind.Warp .mma (warpOf L g) :=
      role_warp_run hpre hg (V5.Frame.trace (C := code L) (fun _ hg => sound hpre hg) hX hg) k
        (.mma m) hσ
    refine ⟨hw, m, hJ, hi.1, ?_⟩
    cases hs : m.site.isMma
    · have := Mma.isMma_ev (Mma.site_event hpre hg hat hi hc hf) hs
      simp [Mma.isMma] at this
    · rfl

/-- **The field `TmemLifeFacts.mma_sync`.** -/
theorem TmemLifeFacts_mma_sync (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {x : EvId} (hm : IsMma X x) :
    ∃ b < x.2, Bar2Sync X x.1 b 0 := by
  obtain ⟨-, d, hJ, -, hs⟩ := mma_issue_state hpre hX ht hm
  refine bar2_nth hJ ?_
  obtain ⟨site, i, tt, base⟩ := d
  cases site <;> simp_all [Mma.Site.isMma, Mma.bar2A]

/-! ### The base word -/

/-- **The field `OlderFacts.base_written`.** -/
theorem OlderFacts_base_written (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g i pc : Nat} {cnt : Option Nat} {m : BarMode}
    (_ : g < L.threads) (h384 : g % L.block = 384) (he : X.get (g, i) = some ⟨pc, .bar 2 cnt m⟩) :
    ∃ k < i, ∃ a bs, X.Writes (g, k) a bs ∧ a.loc = baseLoc L (ctaOf L g) ∧ a.size = 4 := by
  have hw : warpOf L g = 12 := by simp only [warpOf, h384]
  obtain ⟨d, hJ, hs⟩ := mma_bar2 hpre hX ht hw he rfl
  obtain ⟨x, hx, a, bs, hk, hloc, hsz⟩ := hJ.wrote (by simp only [laneOf, h384])
    (by rcases hs with hs | hs <;> rw [hs] <;> decide)
  obtain ⟨k, hk', hgk⟩ := mem_take_get hx
  exact ⟨k, hk', a, bs, ⟨x.pc, by rw [hgk, ← hk]⟩, hloc, hsz⟩

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsMmaPollAgree =====
/-! # The lanes of the MMA warp agree on their polls of one round

A poll of warp 12 at a position is a poll site's (two sites share a position only as the inner
P-ready poll of the elected lane and of the others, which poll one barrier with one parity:
`pollKey`). Its round, the thread's successful polls at that position before it, is the item `i`
for a site before or after the trip loop and `(n - 1) i + t` for a site in it (`Counts.pollsAt`,
`round_at`), which with the trip facts of `Inv` gives the item and the trip. The barrier and the
parity of the poll are functions of the site, the item and the trip, so two lanes polling at one
position in one round poll one barrier with one parity (`Cross.PollAgree_mma`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A poll site up to the lane's election at the inner P-ready poll. -/
@[expose] def Mma.Site.pollKey : Mma.Site → Mma.Site
  | .p2Wait k _ => .p2Wait k false
  | s => s

private def Mma.Site.pollKeyId : Mma.Site → Nat
  | .qWait k => k.val
  | .kvWait k => 2 + k.val
  | .pWait k => 6 + k.val
  | .p2Wait k _ => 10 + k.val
  | .waitDealloc => 14
  | _ => 15

private def Mma.Site.ofPollKeyId : Nat → Mma.Site
  | 0 => .qWait 0 | 1 => .qWait 1
  | 2 => .kvWait 0 | 3 => .kvWait 1 | 4 => .kvWait 2 | 5 => .kvWait 3
  | 6 => .pWait 0 | 7 => .pWait 1 | 8 => .pWait 2 | 9 => .pWait 3
  | 10 => .p2Wait 0 false | 11 => .p2Wait 1 false | 12 => .p2Wait 2 false | 13 => .p2Wait 3 false
  | _ => .waitDealloc

private theorem Mma.ofPollKeyId_pollKeyId {s : Mma.Site} (hs : s.isPoll = true) :
    Mma.Site.ofPollKeyId s.pollKeyId = s.pollKey := by
  cases s with
  | qWait k => fin_cases k <;> rfl
  | kvWait k => fin_cases k <;> rfl
  | pWait k => fin_cases k <;> rfl
  | p2Wait k _ => fin_cases k <;> rfl
  | waitDealloc => rfl
  | _ => simp [Mma.Site.isPoll] at hs

private theorem Mma.pollKeyId_pc : Mma.allSites.all (fun s => Mma.allSites.all fun s' =>
    !(s.isPoll && s'.isPoll && decide (s.pc = s'.pc)) || decide (s.pollKeyId = s'.pollKeyId)) =
    true := by
  decide +kernel

/-- Poll sites at one position have one key. -/
theorem Mma.pollKey_eq {s s' : Mma.Site} (hs : s.isPoll = true) (hs' : s'.isPoll = true)
    (hpc : s.pc = s'.pc) : s.pollKey = s'.pollKey := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp Mma.pollKeyId_pc s (Mma.mem_allSites s)) s'
    (Mma.mem_allSites s')
  have hid : s.pollKeyId = s'.pollKeyId := by simpa [hs, hs', hpc] using h
  rw [← Mma.ofPollKeyId_pollKeyId hs, ← Mma.ofPollKeyId_pollKeyId hs', hid]

/-- The round of a poll at its own site. -/
theorem Mma.round_at {g : Nat} {d : Mma.D} (hi : Mma.Inv L g d) (hs : d.site.isPoll = true) :
    (d.site = .waitDealloc ∧ Mma.pollCnt L d.site d = 0) ∨
    (Mma.region d.site = 2 ∧ Mma.pollCnt L d.site d = (Mma.trips L - 1) * d.i + d.t ∧
      d.t + 1 < Mma.trips L) ∨
    (Mma.region d.site = 1 ∧ Mma.pollCnt L d.site d = d.i ∧ d.t = 0) ∨
    (Mma.region d.site = 3 ∧ Mma.pollCnt L d.site d = d.i ∧ d.t + 1 = Mma.trips L) := by
  have htr := hi.trip
  obtain ⟨site, i, t, base⟩ := d
  cases site <;> simp [Mma.Site.isPoll] at hs
  case waitDealloc => simp [Mma.pollCnt, Mma.deallocA]
  case p2Wait k ld =>
    fin_cases k <;> simp [Mma.TripOk, Mma.region] at htr <;>
      simp [Mma.pollCnt, Mma.region, Mma.cntL, Mma.cnt, Mma.Site.after, Mma.Site.inTrip,
        Mma.Site.loop, Mma.Site.ord, Mma.p2Ord, htr]
  all_goals
    rename_i k
    fin_cases k <;> simp [Mma.TripOk, Mma.region] at htr <;>
      simp [Mma.pollCnt, Mma.region, Mma.cntL, Mma.cnt, Mma.Site.after, Mma.Site.inTrip,
        Mma.Site.loop, Mma.Site.ord, Mma.qOrd, Mma.kvOrd, Mma.pOrd, htr]

/-- The barrier and the parity of a poll site, its part of the item and whether it is the
hand-off wait, are those of its key. -/
theorem Mma.poll_key1 (s : Mma.Site) (i t : Nat) (b b' : Value) :
    Mma.pollBar L ⟨s, i, t, b⟩ = Mma.pollBar L ⟨s.pollKey, i, t, b'⟩ ∧
      Mma.pollPar L ⟨s, i, t, b⟩ = Mma.pollPar L ⟨s.pollKey, i, t, b'⟩ ∧
      Mma.region s = Mma.region s.pollKey ∧ (s = .waitDealloc ↔ s.pollKey = .waitDealloc) := by
  cases s
  case p2Wait k ld => fin_cases k <;> exact ⟨rfl, rfl, rfl, by simp [Mma.Site.pollKey]⟩
  all_goals exact ⟨rfl, rfl, rfl, Iff.rfl⟩

theorem Mma.poll_key (s s' : Mma.Site) (i t : Nat) (b b' : Value)
    (hk : s.pollKey = s'.pollKey) :
    Mma.pollBar L ⟨s, i, t, b⟩ = Mma.pollBar L ⟨s', i, t, b'⟩ ∧
      Mma.pollPar L ⟨s, i, t, b⟩ = Mma.pollPar L ⟨s', i, t, b'⟩ ∧
      Mma.region s = Mma.region s' ∧ (s = .waitDealloc ↔ s' = .waitDealloc) := by
  obtain ⟨a1, a2, a3, a4⟩ := Mma.poll_key1 (L := L) s i t b b'
  obtain ⟨c1, c2, c3, c4⟩ := Mma.poll_key1 (L := L) s' i t b' b'
  rw [hk] at a1 a2 a3 a4
  exact ⟨a1.trans c1.symm, a2.trans c2.symm, a3.trans c3.symm, a4.trans c4.symm⟩

/-- **A poll of warp 12** is a poll site's, at its position, of its barrier and parity. -/
theorem mma_poll (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k pc p : Nat} {m : Loc} {ok acq : Bool} {sc : MbarScope}
    (hw : warpOf L g = 12) (he : X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩) :
    ∃ d : Mma.D, Mma.Counts L g d ((X.tr g).take k) ∧ Mma.Inv L g d ∧ pc = d.site.pc ∧
      d.site.isPoll = true ∧ ∃ B, Mma.pollBar L d = some B ∧ m = Mma.bar L g B ∧
        p = Mma.pollPar L d := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨d, t, ins, u, -, hJ, hi, -, hbM, h, hc, hf⟩ :=
    mma_state_cont hpre hX ht he hw (by simp [Prologue.ProKind])
      (by rintro (⟨f, h⟩ | h) <;> cases h)
  obtain ⟨B, hB, hm, hp⟩ := wait_ev (Mma.site_event hpre hg h ⟨hi, hbM⟩ hc hf) rfl
  refine ⟨d, hJ, hi, fires_pc hf, ?_, B, hB, hm, hp⟩
  obtain ⟨site, _⟩ := d
  cases site <;> simp_all [Mma.pollBar, Mma.Site.isPoll]

/-- Division with remainder below the divisor is unique. -/
theorem divmod_unique {a q q' r r' : Nat} (h : a * q + r = a * q' + r') (hr : r < a)
    (hr' : r' < a) : q = q' ∧ r = r' := by
  have h1 : (r + a * q) / a = q := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
  have h2 : (r' + a * q') / a = q' := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr', Nat.zero_add]
  have hq : q = q' := by rw [← h1, ← h2, Nat.add_comm r, Nat.add_comm r', h]
  subst hq
  exact ⟨rfl, by omega⟩

/-- **`Cross.PollAgree`, for warp 12.** -/
theorem Cross.PollAgree_mma (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g h k k' pc p p' : Nat} {m m' : Loc} {ok ok' acq acq' : Bool} {sc sc' : MbarScope}
      {d d' : ThreadD}, SameWarp L g h → warpOf L g = 12 → St L X g k = some (some d) →
      St L X h k' = some (some d') → X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩ →
      X.get (h, k') = some ⟨pc, .wait m' p' ok' acq' sc'⟩ →
      pollRound pc ((X.tr g).take k) = pollRound pc ((X.tr h).take k') →
      m = m' ∧ p % 2 = p' % 2 := by
  intro g h k k' pc p p' m m' ok ok' acq acq' sc sc' _ _ hs hw _ _ he he' hr
  have hw' : warpOf L h = 12 := by rw [← hw]; exact hs.2.symm
  obtain ⟨e, hJ, hi, hpc, hpoll, B, hB, hm, hp⟩ := mma_poll hpre hX ht hw he
  obtain ⟨e', hJ', hi', hpc', hpoll', B', hB', hm', hp'⟩ := mma_poll hpre hX ht hw' he'
  have hkey := Mma.pollKey_eq hpoll hpoll' (hpc.symm.trans hpc')
  have h1 := hJ.pollsAt e.site hpoll
  have h2 := hJ'.pollsAt e'.site hpoll'
  have h2' : ((X.tr h).take k').countP (okPollAt e.site.pc) = Mma.pollCnt L e'.site e' := by
    rw [← hpc, hpc']
    exact h2
  unfold pollRound at hr
  rw [hpc, h1, h2'] at hr
  have hcta : g / L.block = h / L.block := hs.1.2.2
  have key : e.i = e'.i ∧ e.t = e'.t ∨ e.site = .waitDealloc := by
    obtain ⟨site, i, t, base⟩ := e
    obtain ⟨site', i', t', base'⟩ := e'
    simp only at hkey hr ⊢
    obtain ⟨-, -, hreg, hwd⟩ := Mma.poll_key (L := L) site site' i t base base' hkey
    have R := Mma.round_at hi hpoll
    have R' := Mma.round_at hi' hpoll'
    simp only at R R'
    rcases R with ⟨hd, -⟩ | ⟨h2r, hc, htt⟩ | ⟨h1r, hc, htt⟩ | ⟨h3r, hc, htt⟩
    · exact .inr hd
    all_goals rcases R' with ⟨hd', -⟩ | ⟨h2r', hc', htt'⟩ | ⟨h1r', hc', htt'⟩ |
      ⟨h3r', hc', htt'⟩
    all_goals first
      | omega
      | (exfalso
         have := hwd.mpr hd'
         subst this
         simp [Mma.region] at *)
      | (left
         rw [hc, hc'] at hr
         exact divmod_unique hr (by omega) (by omega))
  have hcta : g / L.block = h / L.block := hs.1.2.2
  obtain ⟨site, i, t, base⟩ := e
  obtain ⟨site', i', t', base'⟩ := e'
  simp only at hkey key hB hB' hp hp' hm hm' ⊢
  rcases key with ⟨rfl, rfl⟩ | hd
  · obtain ⟨h1, h2, -⟩ := Mma.poll_key (L := L) site site' i t base base' hkey
    rw [h1, hB'] at hB
    obtain rfl := Option.some.inj hB
    refine ⟨by rw [hm, hm']; simp [Mma.bar, hcta], by rw [hp, hp', h2]⟩
  · obtain ⟨-, -, -, hwd⟩ := Mma.poll_key (L := L) site site' i t base base' hkey
    have hd' := hwd.mp hd
    subst hd hd'
    simp only [Mma.pollBar, Option.some.injEq] at hB hB'
    subst hB hB'
    exact ⟨by rw [hm, hm']; simp [Mma.bar, hcta], by rw [hp, hp']; rfl⟩

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsMmaElect =====
/-! # The lanes of the MMA warp at their elections of one ordinal

Two lanes' elections of one ordinal are one instance (`ElectOk`, `ElectOrdinal`), so they are at
one position: the prologue's election of warp 12, or one election site of the role
(`Mma.electSite_pc`). A lane's elections before an election site are the prologue's one and
`(8 n + 4) i + elA site + 8 t` of the role (`Counts.elects`), which with the trip facts gives the
item and the trip. The P-ready polls before it are a function of the site, the item and the trip
(`Counts.pReady`, `Counts.pReady2`; `RouteFacts.mma_elect`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

@[expose] def Mma.Site.elId : Mma.Site → Nat
  | .elM b => b.val
  | .elC c => 8 + c.val
  | _ => 20

private def Mma.Site.ofElId : Nat → Mma.Site
  | 0 => .elM 0 | 1 => .elM 1 | 2 => .elM 2 | 3 => .elM 3
  | 4 => .elM 4 | 5 => .elM 5 | 6 => .elM 6 | 7 => .elM 7
  | 8 => .elC 0 | 9 => .elC 1 | 10 => .elC 2 | 11 => .elC 3
  | 12 => .elC 4 | 13 => .elC 5 | 14 => .elC 6 | 15 => .elC 7
  | 16 => .elC 8 | 17 => .elC 9 | 18 => .elC 10 | 19 => .elC 11
  | _ => .elM 0

private theorem Mma.ofElId_elId {s : Mma.Site} (hs : s.isElect = true) :
    Mma.Site.ofElId s.elId = s := by
  cases s with
  | elM b => fin_cases b <;> rfl
  | elC c => fin_cases c <;> rfl
  | _ => simp [Mma.Site.isElect] at hs

/-- The election sites are at distinct positions, none the prologue's election of warp 12. -/
theorem Mma.electSite_pc : Mma.allSites.all (fun s => Mma.allSites.all fun s' =>
    !(s.isElect && s'.isElect && decide (s.pc = s'.pc)) || decide (s.elId = s'.elId)) = true ∧
    Mma.allSites.all (fun s => !s.isElect || decide (s.pc ≠ Prologue.Site.elect12.pc)) = true ∧
    Mma.allSites.all (fun s => !s.isElect ||
      (decide (Mma.region s = 1) && s.loop == 0) ||
      (decide (Mma.region s = 2) && s.loop == 1 && decide (Mma.elA s ≤ 12)) ||
      (decide (Mma.region s = 3) && s.loop == 1)) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- The state of an election of warp 12: the prologue's election, or an election site. -/
theorem mma_elect_state (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k pc mask inst l : Nat} (hw : warpOf L g = 12)
    (he : X.Elect (g, k) pc mask inst l) :
    (pc = Prologue.Site.elect12.pc ∧ ∀ x ∈ (X.tr g).take k, Prologue.ProKind x.kind) ∨
    ∃ d : Mma.D, Mma.Counts L g d ((X.tr g).take k) ∧ Mma.Inv L g d ∧ d.site.isElect = true ∧
      pc = d.site.pc := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨d, t, ins, o, hσ, hJ, hat, hi, hc, hf⟩ :=
    event_origin hpre hX ht (fun g hg => roleJ_run hpre hg) he nofun
  have hpc := fires_pc hf
  rcases d with p | r
  · have hat' : Prologue.AtD L g p t :=
      hat
    have hev : Prologue.EvOk L g p.site (.elect mask inst l) := by
      rcases Prologue.event_cases hpre hat' hc hf with h | ⟨⟨f, hf'⟩, -⟩
      · exact h
      · cases hf'
    refine .inl ⟨?_, hJ.1⟩
    obtain ⟨s⟩ := p
    cases s <;> simp [Prologue.EvOk] at hev
    · exact hpc
    · rename_i k'
      exact absurd (hi.warp0 (.inl ⟨k', rfl⟩)) (by omega)
  · obtain ⟨m, rfl⟩ := mma_of_warp hpre hX hg hw hσ
    refine .inr ⟨m, hJ, hi.1, ?_, hpc⟩
    cases hs : m.site.isElect
    · have := Mma.notElect_site hc hf hs
      simp [Mma.isElectE] at this
    · rfl

/-- The elections before an election site give the item and the trip. -/
theorem Mma.elect_it {g g' : Nat} {d d' : Mma.D} (hi : Mma.Inv L g d) (hi' : Mma.Inv L g' d')
    (hs : d.site = d'.site) (he : d.site.isElect = true)
    (hc : Mma.cnt L Mma.elA 8 4 d = Mma.cnt L Mma.elA 8 4 d') : d.i = d'.i ∧ d.t = d'.t := by
  have htr := hi.trip
  have htr' := hi'.trip
  have h12 := List.all_eq_true.mp Mma.electSite_pc.2.2 d.site (Mma.mem_allSites _)
  rw [he] at h12
  obtain ⟨site, i, t, base⟩ := d
  obtain ⟨site', i', t', base'⟩ := d'
  simp only at hs he hc htr htr' h12 ⊢
  subst hs
  unfold Mma.cnt at hc
  simp only at hc
  have hpos : 0 < 8 * Mma.trips L + 4 := by omega
  unfold Mma.TripOk at htr htr'
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h12
  rcases h12 with (⟨h1, hl⟩ | ⟨⟨h1, hl⟩, ha⟩) | ⟨h1, hl⟩ <;> rw [h1] at htr htr' <;>
    simp only at htr htr' <;> rw [hl] at hc
  · subst htr htr'
    exact ⟨Nat.eq_of_mul_eq_mul_left hpos (by simpa using hc), rfl⟩
  · have hc' : (8 * Mma.trips L + 4) * i + (Mma.elA site + 8 * t) =
        (8 * Mma.trips L + 4) * i' + (Mma.elA site + 8 * t') := by simp at hc; omega
    obtain ⟨h1, h2⟩ := divmod_unique hc' (by omega) (by omega)
    exact ⟨h1, by omega⟩
  · have ht : t = t' := by omega
    subst ht
    exact ⟨Nat.eq_of_mul_eq_mul_left hpos (by simp only [Nat.mul_one] at hc; omega), rfl⟩

theorem isElectE_eq (x : Event) : Mma.isElectE x = isElectEv x := by
  obtain ⟨_, k⟩ := x
  cases k <;> rfl

/-- A count formula is a function of the site, the item and the trip. -/
theorem Mma.cnt_congr {A : Mma.Site → Nat} {m k : Nat} {d d' : Mma.D} (hs : d.site = d'.site)
    (hi : d.i = d'.i) (ht : d.t = d'.t) : Mma.cnt L A m k d = Mma.cnt L A m k d' := by
  simp only [Mma.cnt, hs, hi, ht]

/-- The full mask names every lane. -/
theorem electMember_lane (g : Nat) : electMember 4294967295 (laneOf L g) := by
  have hl : laneOf L g < 32 := Nat.mod_lt _ (by decide)
  revert hl
  generalize laneOf L g = lane
  revert lane
  decide

/-- **An election has an election of each lane its mask names**, of its instance, at the same
site with the same mask and leader (DEP-WARP-ELECT: the elections of the lanes are its needs). -/
theorem elect_participant (hX : Consistent L kernel asms mem0 X) {h g y pc mask inst l : Nat}
    (hs : SameWarp L h g) (hy : X.Elect (h, y) pc mask inst l)
    (hm : electMember mask (laneOf L g)) : ∃ j, X.Elect (g, j) pc mask inst l := by
  obtain ⟨j, pc1, pc2, m1, m2, i1, l1, l2, h1, h2⟩ := ElectOrd.partner hX hs hy hm
  have e1 : X.get (h, y) = some ⟨pc, .elect mask inst l⟩ := hy
  have e2 : X.get (h, y) = some ⟨pc1, .elect m1 i1 l1⟩ := h1
  rw [e1] at e2
  simp only [Option.some.injEq, Event.mk.injEq, Kind.elect.injEq] at e2
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e2
  obtain ⟨rfl, rfl, rfl, -⟩ := hX.elect.2.1 _ _ _ _ _ _ _ _ _ hy h2 hs
  exact ⟨j, h2⟩

/-- Two elections of one thread with equally many elections before them are one event. -/
private theorem elect_eq_of_elections {h j b pc pc' mask mask' inst inst' l l' : Nat}
    (hj : X.Elect (h, j) pc mask inst l) (hb : X.Elect (h, b) pc' mask' inst' l')
    (he : elections X h j = elections X h b) : j = b := by
  have mono : ∀ {x y pc mask inst l}, X.Elect (h, x) pc mask inst l → x < y →
      elections X h x < elections X h y := fun {x y _ _ _ _} hx hxy => by
    have h1 := ElectOrd.elections_succ hx
    have h2 : elections X h (x + 1) ≤ elections X h y :=
      (List.take_sublist_take_left (by omega)).countP_le
    omega
  rcases Nat.lt_trichotomy j b with hlt | rfl | hgt
  · exact absurd he (Nat.ne_of_lt (mono hj hlt))
  · rfl
  · exact absurd he.symm (Nat.ne_of_lt (mono hb hgt))

/-- **The field `RouteFacts.mma_elect`.** -/
theorem RouteFacts_mma_elect (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {h h' e e' pc pc' mask mask' inst inst' l l' st : Nat}
    (_ : h < L.threads) (hw : warpOf L h = 12) (hs : SameWarp L h h') (hst : st < 2)
    (he : X.Elect (h, e) pc mask inst l) (he' : X.Elect (h', e') pc' mask' inst' l')
    (hc : ((X.tr h).take e).countP isElectEv = ((X.tr h').take e').countP isElectEv) :
    pPolls L X h st e = pPolls L X h' st e' ∧ p2Polls L X h st e = p2Polls L X h' st e' := by
  have hw' : warpOf L h' = 12 := by rw [← hw]; exact hs.2.symm
  have hcta : h / L.block = h' / L.block := hs.1.2.2
  obtain rfl := elect_full hX he
  obtain ⟨j, hj⟩ := elect_participant hX hs he (electMember_lane (L := L) h')
  have ho := electOrdinal hX (ElectMutual.of_full fun he => elect_full hX he) hs he hj
  have hje : j = e' := elect_eq_of_elections hj he' (by
    simp only at ho
    unfold elections
    omega)
  subst hje
  have hpc : pc' = pc := by
    have h1 : X.get (h', j) = some ⟨pc, .elect 4294967295 inst l⟩ := hj
    have h2 : X.get (h', j) = some ⟨pc', .elect mask' inst' l'⟩ := he'
    rw [h1] at h2
    simp only [Option.some.injEq, Event.mk.injEq] at h2
    exact h2.1.symm
  subst hpc
  rcases mma_elect_state hpre hX ht hw he with ⟨hp, hk⟩ | ⟨d, hJ, hi, hel, hdp⟩ <;>
    rcases mma_elect_state hpre hX ht hw' he' with ⟨hp', hk'⟩ | ⟨d', hJ', hi', hel', hdp'⟩
  · have hz : ∀ (q m : Nat) (es : List Event), (∀ x ∈ es, Prologue.ProKind x.kind) →
        okPolls ⟨.shared, q, m⟩ es = 0 := fun q m es hes =>
      List.countP_eq_zero.mpr fun x hx => by
        simp [((Prologue.ProKind.quiet (hes x hx)).1 _).1]
    exact ⟨(hz _ _ _ hk).trans (hz _ _ _ hk').symm, (hz _ _ _ hk).trans (hz _ _ _ hk').symm⟩
  · have := List.all_eq_true.mp Mma.electSite_pc.2.1 d'.site (Mma.mem_allSites _)
    simp [hel', ← hdp', hp] at this
  · have := List.all_eq_true.mp Mma.electSite_pc.2.1 d.site (Mma.mem_allSites _)
    simp [hel, ← hdp, hp'] at this
  · have hsite : d.site = d'.site := by
      have := List.all_eq_true.mp (List.all_eq_true.mp Mma.electSite_pc.1 d.site
        (Mma.mem_allSites _)) d'.site (Mma.mem_allSites _)
      have hid : d.site.elId = d'.site.elId := by simpa [hel, hel', ← hdp, ← hdp'] using this
      rw [← Mma.ofElId_elId hel, ← Mma.ofElId_elId hel', hid]
    have he1 := hJ.elects
    have he2 := hJ'.elects
    rw [show ((X.tr h).take e).countP Mma.isElectE = ((X.tr h).take e).countP isElectEv from
      List.countP_congr fun x _ => by rw [isElectE_eq]] at he1
    rw [show ((X.tr h').take j).countP Mma.isElectE =
      ((X.tr h').take j).countP isElectEv from
      List.countP_congr fun x _ => by rw [isElectE_eq]] at he2
    obtain ⟨hii, htt⟩ := Mma.elect_it hi hi' hsite hel (by omega)
    have hb : ∀ b : FBar, Mma.bar L h b = Mma.bar L h' b := fun b => by simp [Mma.bar, hcta]
    unfold pPolls p2Polls
    rw [show pReadyBar L (ctaOf L h) st = Mma.bar L h (.pReady ⟨st, hst⟩) from rfl,
      show pReadyBar L (ctaOf L h') st = Mma.bar L h' (.pReady ⟨st, hst⟩) from rfl,
      show pReady2Bar L (ctaOf L h) st = Mma.bar L h (.pReady2 ⟨st, hst⟩) from rfl,
      show pReady2Bar L (ctaOf L h') st = Mma.bar L h' (.pReady2 ⟨st, hst⟩) from rfl,
      hJ.pReady, hJ'.pReady, hJ.pReady2, hJ'.pReady2]
    exact ⟨Mma.cnt_congr hsite hii htt, Mma.cnt_congr hsite hii htt⟩

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsMmaCommit =====
/-! # The MMA warp's commits

Every Tensor Core commit fires at a commit site of the MMA role (`mma_commitRun`), on the
leader CTA (`Mma.Inv.i`): `tcgen05.commit` with mask 3 over the pair from the thread's CTA, on
the site's barrier `cBar` of the thread's CTA, one of the S-full, KV-empty, Q-empty and O-full
barriers (`commit_state`). Its targets are that barrier in both CTAs of the pair
(`commit_target_loc`), so no commit names a handshake, P-ready, second P-ready, credit, staged or
free barrier.

The commit's count follows the run invariant: the S-full and O-full commits of item `i` are the
`n i …` and `i`-th (`Counts.sFull`, `Counts.oFull`), of an item that passed the loop test
(`Mma.Inv.i`); the commit to `qEmpty 0` is commit site 7 at `995`, and the next commit of the
thread is commit site 8, to `qEmpty 1`, of the same item (`Counts.commits`, all commits). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-! ### The state of a commit -/

/-- **A commit fires at a commit site of the MMA role on the leader CTA.** -/
theorem commit_state (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k pc : Nat} {sp : TcCommit.Spec}
    (he : X.get (g, k) = some ⟨pc, .tc (.commit sp)⟩) :
    warpOf L g = 12 ∧ ∃ (d : Mma.D) (c : Fin 12), Mma.Counts L g d ((X.tr g).take k) ∧
      Mma.Inv L g d ∧ d.site = .commit c ∧ sp = Mma.cSpec L g (Mma.bar L g (Mma.cBar L d c)) ∧
      Mma.rank L g = 0 ∧ pc = d.site.pc := by
  have hg := event_thread_lt hX he
  obtain ⟨hw, d, t, ins, o, hJ, hi, h, hc, hf⟩ := mma_commitRun hpre hX ht he
  obtain ⟨c, hs, rfl⟩ := Mma.commit_site_ev
    (Mma.site_event hpre hg h ⟨hi, Mma.baseOk_of_commit hc hf rfl⟩ hc hf) rfl
  exact ⟨hw, d, c, hJ, hi, hs, rfl, (hi.i (by rw [hs]; trivial)).2, fires_pc hf⟩

/-- The targets of a commit are its barrier in the CTAs of the pair. -/
theorem commit_target_loc {d : Mma.D} {g : Nat} {c : Fin 12} {r : Fin 16} {m : Loc}
    (ht : TcCommit.target (Mma.cSpec L g (Mma.bar L g (Mma.cBar L d c))) r = some m) :
    m = (Mma.cBar L d c).loc L (g / L.block / 2 * 2 + r.val) := by
  simp only [TcCommit.target, Mma.cSpec] at ht
  obtain ⟨-, ht⟩ := Option.ite_none_right_eq_some.mp ht
  rw [← Option.some.inj ht]
  rfl

/-- The barrier of a commit site is an S-full, KV-empty, Q-empty or O-full barrier. -/
theorem cBar_cases (d : Mma.D) (c : Fin 12) :
    (Mma.cBar L d c).isEmpty = true ∨ ∃ st, Mma.cBar L d c = .sFull st ∨
      Mma.cBar L d c = .oFull st := by
  fin_cases c <;> simp [Mma.cBar, FBar.isEmpty]

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **No commit names a barrier other than an S-full, ring empty or O-full one.** -/
theorem commit_not {i : EvId} {pc c : Nat} {sp : TcCommit.Spec} {r : Fin 16} {b : FBar}
    (hb : b.isEmpty = false ∧ ∀ st, b ≠ .sFull st ∧ b ≠ .oFull st)
    (he : X.get i = some ⟨pc, .tc (.commit sp)⟩) : TcCommit.target sp r ≠ some (b.loc L c) := by
  obtain ⟨g, k⟩ := i
  obtain ⟨-, d, cc, -, -, -, rfl, -, -⟩ := commit_state hpre hX ht he
  intro htg
  obtain ⟨rfl, -⟩ := FBar.loc_inj (commit_target_loc htg).symm
  rcases cBar_cases (L := L) d cc with h | ⟨st, h | h⟩
  · rw [hb.1] at h
    cases h
  · exact (hb.2 st).1 h
  · exact (hb.2 st).2 h

/-! ### The commit fields -/

/-- **The field `TcFacts.commit_spec`.** -/
theorem TcFacts_commit_spec {g k pc : Nat} {sp : TcCommit.Spec} (_ : g < L.threads)
    (he : X.get (g, k) = some ⟨pc, .tc (.commit sp)⟩) :
    warpOf L g = 12 ∧ ctaOf L g % 2 = 0 ∧ ∃ b : FBar, b ≠ .dealloc ∧
      sp = ⟨.two, b.loc L (ctaOf L g), 3, ctaOf L g, 2⟩ := by
  obtain ⟨hw, d, c, -, -, -, rfl, hr, -⟩ := commit_state hpre hX ht he
  simp only [Mma.rank] at hr
  refine ⟨hw, hr, Mma.cBar L d c, ?_, ?_⟩
  · fin_cases c <;> simp [Mma.cBar]
  · simp only [Mma.cSpec, Mma.bar, ctaOf]
    congr 1
    omega

/-- **The field `ExitFacts.commit_target`.** -/
theorem ExitFacts_commit_target {g k pc : Nat} {sp : TcCommit.Spec} {r : Fin 16} {m : Loc}
    (_ : g < L.threads) (he : X.get (g, k) = some ⟨pc, .tc (.commit sp)⟩)
    (htg : TcCommit.target sp r = some m) :
    ∃ (b : FBar) (c : Nat), m = b.loc L c ∧ (b.isEmpty ∨ ∃ st, b = .sFull st ∨ b = .oFull st) := by
  obtain ⟨-, d, c, -, -, -, rfl, -, -⟩ := commit_state hpre hX ht he
  exact ⟨_, _, commit_target_loc htg, cBar_cases d c⟩

/-- **The field `TmemFacts.hs_commit`.** -/
theorem TmemFacts_hs_commit {i : EvId} {pc cta : Nat} {sp : TcCommit.Spec} {rank : Fin 16}
    (he : X.get i = some ⟨pc, .tc (.commit sp)⟩) :
    TcCommit.target sp rank ≠ some (FBar.loc L cta .dealloc) :=
  commit_not hpre hX ht ⟨rfl, fun _ => ⟨nofun, nofun⟩⟩ he

/-- **The field `PReadyFacts.p_commit`.** -/
theorem PReadyFacts_p_commit {i : EvId} {pc c st : Nat} {sp : TcCommit.Spec} {rank : Fin 16}
    (hst : st < 2) (he : X.get i = some ⟨pc, .tc (.commit sp)⟩) :
    TcCommit.target sp rank ≠ some (pReadyBar L c st) := by
  rw [show pReadyBar L c st = pReadyBar L c (⟨st, hst⟩ : Fin 2) from rfl, pReadyBar_eq]
  exact commit_not hpre hX ht ⟨rfl, fun _ => ⟨nofun, nofun⟩⟩ he

/-- **The field `P2Facts.p2_commit`.** -/
theorem P2Facts_p2_commit {i : EvId} {pc c st : Nat} {sp : TcCommit.Spec} {rank : Fin 16}
    (hst : st < 2) (he : X.get i = some ⟨pc, .tc (.commit sp)⟩) :
    TcCommit.target sp rank ≠ some (pReady2Bar L c st) := by
  rw [show pReady2Bar L c st = pReady2Bar L c (⟨st, hst⟩ : Fin 2) from rfl, pReady2Bar_eq]
  exact commit_not hpre hX ht ⟨rfl, fun _ => ⟨nofun, nofun⟩⟩ he

/-- **The field `StatsFacts.credit_commit`.** -/
theorem StatsFacts_credit_commit {i : EvId} {pc c st : Nat} {sp : TcCommit.Spec} {rank : Fin 16}
    (hst : st < 2) (he : X.get i = some ⟨pc, .tc (.commit sp)⟩) :
    TcCommit.target sp rank ≠ some (statsBar L c st) := by
  rw [show statsBar L c st = statsBar L c (⟨st, hst⟩ : Fin 2) from rfl, statsBar_eq]
  exact commit_not hpre hX ht ⟨rfl, fun _ => ⟨nofun, nofun⟩⟩ he

/-- **The field `OutputFacts.stage_commit`.** -/
theorem OutputFacts_stage_commit {i : EvId} {pc c st : Nat} {sp : TcCommit.Spec} {rank : Fin 16}
    (hst : st < 2) (he : X.get i = some ⟨pc, .tc (.commit sp)⟩) :
    TcCommit.target sp rank ≠ some (stagedBar L c st) ∧
      TcCommit.target sp rank ≠ some (freeBar L c st) := by
  rw [show stagedBar L c st = stagedBar L c (⟨st, hst⟩ : Fin 2) from rfl, stagedBar_eq,
    show freeBar L c st = freeBar L c (⟨st, hst⟩ : Fin 2) from rfl, freeBar_eq]
  exact ⟨commit_not hpre hX ht ⟨rfl, fun _ => ⟨nofun, nofun⟩⟩ he,
    commit_not hpre hX ht ⟨rfl, fun _ => ⟨nofun, nofun⟩⟩ he⟩

/-- **The field `SFullFacts.s_commit`.** -/
theorem SFullFacts_s_commit {g k pc c st : Nat} {sp : TcCommit.Spec} {r : Fin 16}
    (hg : g < L.threads) (hst : st < 2) (he : X.get (g, k) = some ⟨pc, .tc (.commit sp)⟩)
    (htg : TcCommit.target sp r = some (sFullBar L c st)) :
    warpOf L g = 12 ∧ leadCta c = ctaOf L g ∧ LeadAt L X g k ∧
      sp.mbar = sFullBar L (ctaOf L g) st :=
  Mma.sFull_commit hpre hX (mma_commitRun hpre hX ht) hg hst he htg

/-- **The field `OFullFacts.o_commit`.** -/
theorem OFullFacts_o_commit {g k pc c st : Nat} {sp : TcCommit.Spec} {r : Fin 16}
    (hg : g < L.threads) (hst : st < 2) (he : X.get (g, k) = some ⟨pc, .tc (.commit sp)⟩)
    (htg : TcCommit.target sp r = some (oFullBar L c st)) :
    warpOf L g = 12 ∧ leadCta c = ctaOf L g ∧ LeadAt L X g k ∧
      sp.mbar = oFullBar L (ctaOf L g) st :=
  Mma.oFull_commit hpre hX (mma_commitRun hpre hX ht) hg hst he htg

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsMmaCommitCount =====
/-! # The counts of the MMA warp's commits

A commit fires at a site of the elected lane, so its thread led every election of its trace
(`lead_of_site`) and the run invariant's commit counts hold at it:

* a commit to stage `st`'s S-full barrier of item `i` has `n i + x` commits there before it, `x`
  below the item's `n` tiles; one to an O-full barrier has `i`; the item passed the loop test
  (`Mma.Inv.i`; `ExitFacts.sfull_commit`, `ExitFacts.ofull_commit`);
* a commit to a ring empty barrier releases a use the thread polled the partner full barrier
  for (`RingFacts.commit`: the KV use `U` it releases is below the uses polled, the Q stage is
  polled once per item);
* the commit to `qEmpty 0` is commit site 7, and the thread's commit to `qEmpty 1` with as many
  earlier ones is site 8 of the same item, the thread's next commit (`Counts.commits` counts all
  commits; `ExitFacts.q_next`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The barrier a commit names is its site's. -/
theorem commit_bar {g : Nat} {d : Mma.D} {c : Fin 12} {b : FBar} {sp : TcCommit.Spec}
    (hsp : sp = Mma.cSpec L g (Mma.bar L g (Mma.cBar L d c))) (hm : sp.mbar = b.loc L (ctaOf L g)) :
    Mma.cBar L d c = b := by
  subst hsp
  exact (FBar.loc_inj hm).1

/-- The KV ring trips of an item are the key-value blocks. -/
theorem trips_eq (hpre : Pre P L mem0) : Mma.trips L = kvBlocks P := by
  simp [Mma.trips, kvBlocks, skOf_eq hpre]

theorem mma_trips_pos (hpre : Pre P L mem0) : 0 < Mma.trips L := by
  have := skOf_eq hpre
  have := hpre.skPos
  unfold Mma.trips
  omega

/-- The ring uses `U < N` of a slot grow with `N`. -/
theorem slots_mono {N N' : Nat} (h : N ≤ N') (s : Fin 6) : Mma.slots N s ≤ Mma.slots N' s :=
  Nat.div_le_div_right (by omega)

theorem slots_succ_le {U N : Nat} (h : U < N) (s : Fin 6) (hs : U % 6 = s.val) :
    Mma.slots U s + 1 ≤ Mma.slots N s := by
  have := Mma.slots_succ U s
  simp only [hs, ite_true] at this
  rw [← this]
  exact slots_mono h s

/-- **The field `ExitFacts.sfull_commit`.** -/
theorem ExitFacts_sfull_commit (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k pc st : Nat} {sp : TcCommit.Spec} (_ : g < L.threads)
    (hst : st < 2) (he : X.get (g, k) = some ⟨pc, .tc (.commit sp)⟩)
    (hm : sp.mbar = sFullBar L (ctaOf L g) st) :
    workOf L g (((X.tr g).take k).countP (commitsTo sp.mbar) / kvBlocks P) < totOf L := by
  obtain ⟨-, d, c, hJ, hi, hs, hsp, -, -⟩ := commit_state hpre hX ht he
  have hL := lead_of_site hX hJ (by rw [hs]; rfl)
  rw [show sFullBar L (ctaOf L g) st = sFullBar L (ctaOf L g) (⟨st, hst⟩ : Fin 2) from rfl,
    sFullBar_eq] at hm
  have hb := commit_bar hsp hm
  have hcnt := hJ.sFull (hL.take k) ⟨st, hst⟩
  rw [show FBar.loc L (ctaOf L g) (.sFull ⟨st, hst⟩) = Mma.bar L g (.sFull ⟨st, hst⟩) from rfl]
    at hm
  rw [hm, hcnt, ← trips_eq hpre]
  have hw := (hi.i (by rw [hs]; trivial)).1
  have hn := mma_trips_pos hpre
  have htr := hi.trip
  suffices hq : Mma.cnt L (Mma.sA ⟨st, hst⟩) 1 0 d / Mma.trips L = d.i by
    rw [hq]
    exact hw
  apply Nat.div_eq_of_lt_le
  all_goals
    obtain ⟨site, i, tt, base⟩ := d
    simp only at hs hb htr ⊢
    subst hs
    fin_cases c <;> simp [Mma.cBar] at hb <;> subst hb <;>
      simp [Mma.TripOk, Mma.region] at htr <;>
      simp [Mma.cnt, Mma.sA, Mma.Site.after, Mma.Site.inTrip, Mma.Site.loop, Mma.Site.ord,
        Mma.elCOrd] <;> nlinarith

/-- **The field `ExitFacts.ofull_commit`.** -/
theorem ExitFacts_ofull_commit (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k pc st : Nat} {sp : TcCommit.Spec} (_ : g < L.threads)
    (hst : st < 2) (he : X.get (g, k) = some ⟨pc, .tc (.commit sp)⟩)
    (hm : sp.mbar = oFullBar L (ctaOf L g) st) :
    workOf L g (((X.tr g).take k).countP (commitsTo sp.mbar)) < totOf L := by
  obtain ⟨-, d, c, hJ, hi, hs, hsp, -, -⟩ := commit_state hpre hX ht he
  have hL := lead_of_site hX hJ (by rw [hs]; rfl)
  rw [show oFullBar L (ctaOf L g) st = oFullBar L (ctaOf L g) (⟨st, hst⟩ : Fin 2) from rfl,
    oFullBar_eq] at hm
  have hb := commit_bar hsp hm
  have hcnt := hJ.oFull (hL.take k) ⟨st, hst⟩
  rw [show FBar.loc L (ctaOf L g) (.oFull ⟨st, hst⟩) = Mma.bar L g (.oFull ⟨st, hst⟩) from rfl]
    at hm
  rw [hm, hcnt]
  have hw := (hi.i (by rw [hs]; trivial)).1
  suffices hq : Mma.cnt L (Mma.ofA ⟨st, hst⟩) 0 1 d = d.i by
    rw [hq]
    exact hw
  obtain ⟨site, i, tt, base⟩ := d
  simp only at hs hb ⊢
  subst hs
  fin_cases c <;> simp [Mma.cBar] at hb <;> subst hb <;>
    simp [Mma.cnt, Mma.ofA, Mma.Site.after, Mma.Site.loop, Mma.Site.ord, Mma.elCOrd]

/-- **The field `ExitFacts.q_next`.** -/
theorem ExitFacts_q_next (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g j j' pc pc' : Nat} {sp sp' : TcCommit.Spec}
    (_ : g < L.threads) (he : X.get (g, j) = some ⟨pc, .tc (.commit sp)⟩)
    (hm : sp.mbar = FBar.loc L (ctaOf L g) (.qEmpty 0)) :
    pc = 995 ∧
      (X.get (g, j') = some ⟨pc', .tc (.commit sp')⟩ →
        sp'.mbar = FBar.loc L (ctaOf L g) (.qEmpty 1) →
        ((X.tr g).take j').countP (commitsTo sp'.mbar) =
          ((X.tr g).take j).countP (commitsTo sp.mbar) →
        j < j' ∧
          ∀ k, j < k → k < j' → ∀ pck spk, X.get (g, k) ≠ some ⟨pck, .tc (.commit spk)⟩) := by
  obtain ⟨-, d, c, hJ, hi, hs, hsp, -, hpc⟩ := commit_state hpre hX ht he
  have hL := lead_of_site hX hJ (by rw [hs]; rfl)
  have hb := commit_bar hsp hm
  obtain rfl : c = 7 := by fin_cases c <;> simp [Mma.cBar] at hb ⊢
  refine ⟨by rw [hpc, hs]; decide, fun he' hm' hcnt => ?_⟩
  obtain ⟨-, d', c', hJ', hi', hs', hsp', -, -⟩ := commit_state hpre hX ht he'
  have hb' := commit_bar hsp' hm'
  obtain rfl : c' = 8 := by fin_cases c' <;> simp [Mma.cBar] at hb' ⊢
  have h0 := hJ.qEmpty (hL.take j) 0
  have h1 := hJ'.qEmpty (hL.take j') 1
  have T := hJ.commits (hL.take j)
  have T' := hJ'.commits (hL.take j')
  have htr := hi.trip
  have htr' := hi'.trip
  rw [hm, hm'] at hcnt
  change ((X.tr g).take j').countP (commitsTo (Mma.bar L g (.qEmpty 1))) =
    ((X.tr g).take j).countP (commitsTo (Mma.bar L g (.qEmpty 0))) at hcnt
  rw [h0, h1] at hcnt
  obtain ⟨site, i, tt, base⟩ := d
  obtain ⟨site', i', tt', base'⟩ := d'
  simp only at hs hs' hcnt T T' htr htr'
  subst hs hs'
  simp [Mma.TripOk, Mma.region] at htr htr'
  simp [Mma.cnt, Mma.qeA, Mma.Site.after, Mma.Site.loop, Mma.Site.ord, Mma.elCOrd] at hcnt
  subst hcnt
  have htt : tt' = tt := by omega
  subst htt
  simp [Mma.cnt, Mma.comA, Mma.sA, Mma.relA, Mma.qeA, Mma.ofA, Mma.Site.after,
    Mma.Site.inTrip, Mma.Site.loop, Mma.Site.ord, Mma.elCOrd] at T T'
  have hsucc := PTX.V5.Core.countP_take_succ (p := Mma.isTcCommit) he rfl
  refine ⟨?_, fun k hjk hkj pck spk hk => ?_⟩
  · by_contra hle
    have := PTX.V5.Core.countP_take_mono Mma.isTcCommit (X.tr g) (Nat.le_of_not_lt hle)
    omega
  · have h2 := PTX.V5.Core.countP_take_succ (p := Mma.isTcCommit) hk rfl
    have m1 := PTX.V5.Core.countP_take_mono Mma.isTcCommit (X.tr g) (show j + 1 ≤ k by omega)
    have m2 := PTX.V5.Core.countP_take_mono Mma.isTcCommit (X.tr g) (show k + 1 ≤ j' by omega)
    omega

/-- **The field `RingFacts.commit`.** -/
theorem RingFacts_commit (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k pc c : Nat} {b : FBar} {sp : TcCommit.Spec}
    {r : Fin 16} (_ : g < L.threads) (he : X.get (g, k) = some ⟨pc, .tc (.commit sp)⟩)
    (htg : TcCommit.target sp r = some (b.loc L c)) (hring : b.ring) :
    b.isEmpty ∧ warpOf L g = 12 ∧ ctaOf L g % 2 = 0 ∧ LeadAt L X g k ∧
      sp.mbar = b.loc L (ctaOf L g) ∧ sp.clusterBase = ctaOf L g ∧ sp.clusterSize = 2 ∧
      ((X.tr g).take k).countP (commitsTo sp.mbar) + 1 ≤
        okPolls (b.partner.loc L (ctaOf L g)) ((X.tr g).take k) := by
  obtain ⟨hw, -, hlead, hmb⟩ := Mma.commit_fbar hpre hX (mma_commitRun hpre hX ht) he htg
  obtain ⟨-, d, cc, hJ, hi, hs, hsp, hr, -⟩ := commit_state hpre hX ht he
  have hL := (lead_of_site hX hJ (by rw [hs]; rfl)).take k
  have hb := commit_bar hsp hmb
  simp only [Mma.rank] at hr
  have hbase : sp.clusterBase = ctaOf L g ∧ sp.clusterSize = 2 := by
    subst hsp
    refine ⟨?_, rfl⟩
    show g / L.block / 2 * 2 = g / L.block
    omega
  refine ⟨?_, hw, hr, hlead, hmb, hbase.1, hbase.2, ?_⟩
  · subst hb
    fin_cases cc <;> simp_all [Mma.cBar, FBar.ring, FBar.isEmpty]
  rw [hmb]
  change ((X.tr g).take k).countP (commitsTo (Mma.bar L g b)) + 1 ≤
    okPolls (Mma.bar L g b.partner) ((X.tr g).take k)
  have htr := hi.trip
  obtain ⟨site, i, tt, base⟩ := d
  simp only at hs htr hb
  subst hs hb
  simp [Mma.TripOk, Mma.region] at htr
  fin_cases cc <;> simp only [Mma.cBar, FBar.ring, FBar.partner] at hring ⊢
  all_goals try simp at hring
  all_goals first
    | (rw [hJ.qEmpty hL, hJ.qFull]
       simp [Mma.cnt, Mma.qeA, Mma.qA, Mma.Site.after, Mma.Site.ord, Mma.elCOrd])
    | (rw [hJ.kvEmpty hL, hJ.kvFull]
       apply slots_succ_le
       · simp [Mma.cnt, Mma.relA, Mma.kvA, Mma.Site.after, Mma.Site.inTrip, Mma.Site.loop,
           Mma.Site.ord, Mma.elCOrd]
       · simp [Mma.cnt, Mma.relA, Mma.Site.after, Mma.Site.inTrip, Mma.Site.loop, Mma.Site.ord,
           Mma.elCOrd, Mma.slotOf, Mma.kvSlot, Mma.kvUse, Mma.kvBase]
         try ring_nf)

/-- **The field `RouteFacts.mma_commit`.** -/
theorem RouteFacts_mma_commit (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {y : EvId} {s : TcCommit.Spec} {st : Nat}
    (hcm : X.Commit y s) (hst : st < 2)
    (hm : s.mbar = sFullBar L (ctaOf L y.1) st ∨ s.mbar = oFullBar L (ctaOf L y.1) st) :
    y.1 < L.threads ∧ warpOf L y.1 = 12 ∧ leadCta (ctaOf L y.1) = ctaOf L y.1 ∧
      ∃ k pc inst l, k < y.2 ∧ X.Elect (y.1, k) pc fullMask inst l ∧
        (s.mbar = sFullBar L (ctaOf L y.1) st → sCommits L X y.1 st y.2 ≤ pPolls L X y.1 st k ∧
          sCommits L X y.1 st y.2 ≤ p2Polls L X y.1 st k) ∧
        (s.mbar = oFullBar L (ctaOf L y.1) st →
          kvTiles L * (oFullCommits L X y.1 st y.2 + 1) ≤ pPolls L X y.1 st k) := by
  obtain ⟨g, k⟩ := y
  obtain ⟨pc, he⟩ := hcm
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨hw, d, c, hJ, hi, hs, hsp, hr, -⟩ := commit_state hpre hX ht he
  have hL := (lead_of_site hX hJ (by rw [hs]; rfl)).take k
  obtain ⟨x, inst, hlast, hkx⟩ := hJ.commitElect c hs
  obtain ⟨j, rfl, hj⟩ := getLast_take hlast
    (Nat.le_of_lt (List.getElem?_eq_some_iff.mp he).1)
  have hnw : ∀ l p ok acq sc, x.kind ≠ .wait l p ok acq sc := fun _ _ _ _ _ h => by
    rw [hkx] at h
    cases h
  have hP := okPolls_take_succ (pReadyBar L (ctaOf L g) st) hj hnw
  have hP2 := okPolls_take_succ (pReady2Bar L (ctaOf L g) st) hj hnw
  simp only [Mma.rank] at hr
  refine ⟨hg, hw, by simp only [leadCta, ctaOf] at hr ⊢; omega, j, x.pc, inst, laneOf L g,
    by omega, by
      show (X.tr g)[j]? = _
      rw [show (X.tr g)[j]? = some x from hj]
      obtain ⟨xpc, xk⟩ := x
      simp only at hkx
      rw [hkx]
      rfl,
    ?_, ?_⟩ <;> intro hm' <;>
    simp only [sCommits, pPolls, p2Polls, oFullCommits, ← hP, ← hP2]
  · rw [show sFullBar L (ctaOf L g) st = sFullBar L (ctaOf L g) (⟨st, hst⟩ : Fin 2) from rfl,
      sFullBar_eq] at hm' ⊢
    rw [show pReadyBar L (ctaOf L g) st = pReadyBar L (ctaOf L g) (⟨st, hst⟩ : Fin 2) from rfl,
      pReadyBar_eq,
      show pReady2Bar L (ctaOf L g) st = pReady2Bar L (ctaOf L g) (⟨st, hst⟩ : Fin 2) from rfl,
      pReady2Bar_eq]
    have hb := commit_bar (sp := s) hsp hm'
    change ((X.tr g).take (j + 1)).countP (commitsTo (Mma.bar L g (.sFull ⟨st, hst⟩))) ≤
        okPolls (Mma.bar L g (.pReady ⟨st, hst⟩)) _ ∧
      ((X.tr g).take (j + 1)).countP (commitsTo (Mma.bar L g (.sFull ⟨st, hst⟩))) ≤
        okPolls (Mma.bar L g (.pReady2 ⟨st, hst⟩)) _
    rw [hJ.sFull hL, hJ.pReady, hJ.pReady2]
    have htr := hi.trip
    obtain ⟨site, i, tt, base⟩ := d
    simp only at hs hb htr ⊢
    subst hs
    fin_cases c <;> simp [Mma.cBar] at hb <;> subst hb <;>
      simp [Mma.TripOk, Mma.region] at htr <;>
      simp [Mma.cnt, Mma.sA, Mma.pA, Mma.p2A, Mma.Site.after, Mma.Site.inTrip, Mma.Site.loop,
        Mma.Site.ord, Mma.elCOrd]
  · rw [show oFullBar L (ctaOf L g) st = oFullBar L (ctaOf L g) (⟨st, hst⟩ : Fin 2) from rfl,
      oFullBar_eq] at hm' ⊢
    rw [show pReadyBar L (ctaOf L g) st = pReadyBar L (ctaOf L g) (⟨st, hst⟩ : Fin 2) from rfl,
      pReadyBar_eq]
    have hb := commit_bar (sp := s) hsp hm'
    change kvTiles L * (((X.tr g).take (j + 1)).countP
        (commitsTo (Mma.bar L g (.oFull ⟨st, hst⟩))) + 1) ≤
      okPolls (Mma.bar L g (.pReady ⟨st, hst⟩)) _
    rw [hJ.oFull hL, hJ.pReady]
    have htr := hi.trip
    change Mma.trips L * _ ≤ _
    obtain ⟨site, i, tt, base⟩ := d
    simp only at hs hb htr ⊢
    subst hs
    fin_cases c <;> simp [Mma.cBar] at hb <;> subst hb <;>
      simp [Mma.TripOk, Mma.region] at htr <;>
      simp [Mma.cnt, Mma.ofA, Mma.pA, Mma.Site.after, Mma.Site.inTrip, Mma.Site.loop,
        Mma.Site.ord, Mma.elCOrd] <;> nlinarith

end
end PTX.Kernels.FlashAttn4Fwd.Proof

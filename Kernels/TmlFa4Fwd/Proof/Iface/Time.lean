-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Assumptions
public import Kernels.TmlFa4Fwd.Proof.Iface.Thread
public import Lemmas.V5.Progress.Poll

public section

/-! # The time table's contract (milestone-2 interface)

Progress is a ranked descent over a V5 time table `M : Iface.Timed L` (`V5.Progress.Timed`: the
thread machine and a time on its states, `Ref/Time*.lean`). The upper progress layer
(`Progress/`) never sees the machine: it knows the time table only through `TimeFacts`, the lag
contracts of the mbarrier families and of the CTA barriers, in the shape of the old tree's
`Sched.LagShort` and of `V5.Progress.bar_sync_steps`'s `hlag`:

* a poller of object `b` whose next event polls `b` after `n` successful polls is at time at
  least `τ (n + 1 - b.pollOffset)` (`MbarLag.wait`);
* a producer of `b` in the waiter's CTA that has produced fewer than `k` times and has not exited
  is at a time below `τ k` (`MbarLag.early`);
* a producer that has exited has produced `total` times, and no poller needs more (`exit`,
  `bound`).

The protocol layer supplies the other half: a failed poll of a blocked phase leaves a producer
short of the waiter's count (`Protocol/<Ring>.lean`), so the producer is earlier (`Progress/`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Iface
open PTX PTX.V5 PTX.V5.Progress

noncomputable section

/-- A time table of the kernel: a V5 site machine per thread and a time on its states. -/
abbrev Timed (L : Launch) : Type 1 := V5.Progress.Timed .deferred kernel Assumptions.all L

namespace Mb

/-- The producers of object `b`: its arrivers, committers and arrivers-on. -/
@[expose] def Producer (L : Launch) (y : Nat) (b : Mb) : Prop :=
  b.Arriver L y ∨ b.Committer L y ∨ b.ArriverOn L y

/-- The completed uses of object `b` by thread `y` from its arrivals: its arrivals, and for an
object whose arrivals expect tensor copies (`copiesPerArrive ≠ 0`: `qFull`, `biasFull`) only
those whose copies it has issued, `min arrs (issues / copiesPerArrive)` (a TMA phase is short of
its arrival or of its copies, `TmaUnitObject.short`). -/
@[expose] def arrUses (L : Launch) (X : Execution) (y : Nat) (b : Mb) : Nat :=
  if b.copiesPerArrive = 0 then arrs L X y (X.tr y).length b
  else min (arrs L X y (X.tr y).length b) (issues L X y (X.tr y).length b / b.copiesPerArrive)

/-- What thread `y` has produced on object `b` of its CTA over its whole trace: its completed
arrivals (`arrUses`), commits and arrive-ons. -/
@[expose] def produced (L : Launch) (X : Execution) (y : Nat) (b : Mb) : Nat :=
  b.arrUses L X y + commits L X y (X.tr y).length b + arriveOns L X y (X.tr y).length b

/-- The productions of each producer that the poll after `n` successful polls waits for. -/
@[expose] def need (b : Mb) (n : Nat) : Nat := n + 1 - b.pollOffset

end Mb

/-- The producers of `b` that make its productions: lane 0 for `biasEmpty`, and for an elected
object a lane that has lost no full-mask election (the warp's leader, or a lane before its first
election). The other producer lanes never produce, so the lag contract is about these. -/
@[expose] def Mb.Maker (L : Launch) (X : Execution) (y : Nat) (b : Mb) : Prop :=
  b.Producer L y ∧ (∀ st, b = .biasEmpty st → lane L y = 0) ∧
    (b.elected = true → ∀ j pc inst ld,
      X.get (y, j) = some ⟨pc, .elect 4294967295 inst ld⟩ → ld = lane L y)

/-- **The lag contract of object `b`** under the time table `M` in execution `X`, with the time
bound `τ c k` of the `k`-th production in CTA `c` (CTA-dependent: a CTA's tile has its own number
of rounds) and the productions `total c` each maker of CTA `c` makes over a complete run. -/
structure MbarLag (L : Launch) (M : Timed L) (X : Execution) (b : Mb) (τ : Nat → Nat → Nat)
    (total : Nat → Nat) : Prop where
  mono : ∀ c, Monotone (τ c)
  /-- Every bound is at least 2 (the asynchronous obligations rank up to 2, and
  `V5.Progress.mbar_at_steps` needs `2 ≤ threadTime M X g` of the poller). -/
  two : ∀ c, 2 ≤ τ c 0
  /-- A pending poller whose next event polls `b` is no earlier than its need. -/
  wait : ∀ {g}, ¬ HasUb X → g < L.threads → b.Poller L g → Frame.Pending L X g →
    PollsOn kernel Assumptions.all L X g (b.loc L (cta L g)) b.pollOffset →
    τ (cta L g) (b.need (polls L X g (X.tr g).length b)) ≤ threadTime M X g
  /-- A maker short of `k ≤ total` productions that has not exited is earlier than `τ c k`. -/
  early : ∀ {y k}, y < L.threads → b.Maker L X y → b.produced L X y < k →
    k ≤ total (cta L y) → (∀ j pc, X.get (y, j) ≠ some ⟨pc, .exit⟩) →
    threadTime M X y < τ (cta L y) k
  /-- A maker that has exited has made all its productions. -/
  exit : ∀ {y j pc}, y < L.threads → b.Maker L X y → X.get (y, j) = some ⟨pc, .exit⟩ →
    total (cta L y) ≤ b.produced L X y
  /-- No poller needs more than the total. -/
  bound : ∀ {g}, ¬ HasUb X → g < L.threads → b.Poller L g → Frame.Pending L X g →
    PollsOn kernel Assumptions.all L X g (b.loc L (cta L g)) b.pollOffset →
    b.need (polls L X g (X.tr g).length b) ≤ total (cta L g)

/-- **The lag contract of the CTA barriers**: a participant of a blocked `bar.sync` that has not
made the waiter's arrival has not exited and is earlier (`hlag` of
`V5.Progress.bar_sync_steps`). -/
structure BarLag (L : Launch) (M : Timed L) (X : Execution) : Prop where
  lag : ∀ {g id pc} {cnt : Option Nat}, ¬ HasUb X → g < L.threads → Frame.Pending L X g →
    ¬ Step.Released L X g → 0 < (X.tr g).length →
    X.IsBarrier (g, (X.tr g).length - 1) id cnt pc → ∀ y, y < L.block → y / 32 ∈ barGroup id →
    (X.tr (g / L.block * L.block + y)).countP (Execution.isBarId id) ≤
      ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId id) →
    (∀ k pc', X.get (g / L.block * L.block + y, k) ≠ some ⟨pc', .exit⟩) ∧
      threadTime M X (g / L.block * L.block + y) < threadTime M X g

/-- **The time facts** of execution `X` under the time table `M`. -/
structure TimeFacts (L : Launch) (M : Timed L) (X : Execution) : Prop where
  mbar : ∀ b : Mb, ∃ τ total, MbarLag L M X b τ total
  bar : BarLag L M X

end
end PTX.Kernels.TmlFa4Fwd.Proof.Iface

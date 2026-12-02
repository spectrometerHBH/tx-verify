-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.NextColl
public import Kernels.TmlFa4Fwd.Proof.Ref.NextIssue
public import Kernels.TmlFa4Fwd.Proof.Ref.TimeOut

public section

/-! # The progress contract of the time table (`Ref/TimeLag.lean`)

`Iface.Contract.progress` for `TmlFa4Fwd`'s time table `Time.timed p L`:

* the machines are sound (`timed_sound`);
* `TimeFacts`: an `MbarLag` per object and the `BarLag` of the CTA barriers. Per object family
  the lag is assembled from state tables (`mbarLag_of`: the poller's end state is no earlier
  than its need's bound, a maker's state short of the total is more than one before the bound
  of its next production, the exit and bound counts); the six unused objects have no poller
  and no maker (`unusedLag`);
* `ThreadNext`: `Next.threadNext_of` with `NextPrem` from the warp lag (`NextColl.WarpLag`),
  the role facts of the warp steps (`NextColl.CollFacts`), the roles' poll tables
  (`Next.pollTable`) and the issue premises (`Next.IssuePrem`); the strong pairs are ordered in
  every consistent execution (`Next.strongOrdered`).

`progress_all` is the contract from the remaining premise bundles `LagPrem` (per execution) and
`NextInputs` (per maximal execution of a safe launch). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Time
open PTX PTX.V5 PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.Next PTX.Kernels.TmlFa4Fwd.Proof.NextColl

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ## A lag contract from state tables -/

/-- **`MbarLag` of object `b` from its state tables**: the bounds `τ` (monotone, at least 2),
the totals, and

* `hwait`: a pending poller's followed end state, whose next event polls `b`, is no earlier than
  the bound of its need;
* `hearly`: a followed state (before event `k`) of a maker that never exits, short of the total,
  is more than one before the bound of its next production;
* `hexit`, `hbound`: `MbarLag.exit` and `MbarLag.bound`. -/
theorem mbarLag_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) {b : Iface.Mb} {τ : Nat → Nat → Nat} {total : Nat → Nat}
    (hmono : ∀ c, Monotone (τ c)) (h2 : ∀ c, 2 ≤ τ c 0)
    (hwait : ∀ {g : Nat} {σ : (ctl p L g).D}, ¬ HasUb X → g < L.threads → b.Poller L g →
      Frame.Pending L X g →
      PollsOn kernel Assumptions.all L X g (b.loc L (Iface.cta L g)) b.pollOffset →
      Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ) →
      τ (Iface.cta L g) (b.need (Iface.polls L X g (X.tr g).length b)) ≤
        time p L g (σ, cnt X g (X.tr g).length))
    (hearly : ∀ {y k : Nat} {σ : (ctl p L y).D}, y < L.threads → b.Maker L X y →
      (∀ j pc, X.get (y, j) ≠ some ⟨pc, .exit⟩) → k ≤ (X.tr y).length →
      Frame.stateAt (ctl p L) X y k = some (some σ) →
      prodAt L X y k b < total (Iface.cta L y) →
      time p L y (σ, cnt X y k) + 1 < τ (Iface.cta L y) (prodAt L X y k b + 1))
    (hexit : ∀ {y j pc}, y < L.threads → b.Maker L X y → X.get (y, j) = some ⟨pc, .exit⟩ →
      total (Iface.cta L y) ≤ b.produced L X y)
    (hbound : ∀ {g}, ¬ HasUb X → g < L.threads → b.Poller L g → Frame.Pending L X g →
      PollsOn kernel Assumptions.all L X g (b.loc L (Iface.cta L g)) b.pollOffset →
      b.need (Iface.polls L X g (X.tr g).length b) ≤ total (Iface.cta L g)) :
    Iface.MbarLag L (timed p L) X b τ total where
  mono := hmono
  two := h2
  wait := fun hub hg hb hpd hpoll =>
    wait_of_table hp hX ht (fun hg' hb' hpd' hpoll' hσ => hwait hub hg' hb' hpd' hpoll' hσ)
      hub hg hb hpd hpoll
  early := fun hy hmk hk hkt hne =>
    early_of_table (Mk := fun y => b.Maker L X y ∧ ∀ j pc, X.get (y, j) ≠ some ⟨pc, .exit⟩)
      hmono h2 (fun hy' hm' hk' hσ hlt => hearly hy' hm'.1 hm'.2 hk' hσ hlt) hy ⟨hmk, hne⟩ hk hkt
  exit := hexit
  bound := hbound

/-! ## The unused objects -/

/-- **The lag of an unused object**: it has no poller and no production. -/
theorem unusedLag (k : Fin 6) :
    Iface.MbarLag L (timed p L) X (.unused k) (fun _ _ => 2) (fun _ => 0) where
  mono _ := monotone_const
  two _ := le_rfl
  wait := fun _ _ hb => hb.elim
  early := fun _ _ hk hkt _ => by omega
  exit := fun _ _ _ => Nat.zero_le _
  bound := fun _ _ hb => hb.elim

/-! ## The time facts -/

/-- **The lag premises of one execution**: an `MbarLag` for every named object and the lag of
the CTA barriers. -/
structure LagPrem (p : Params) (L : Launch) (X : Execution) : Prop where
  mbar : ∀ b : Iface.Mb, (∀ k, b ≠ .unused k) → ∃ τ total, Iface.MbarLag L (timed p L) X b τ total
  bar : Iface.BarLag L (timed p L) X

/-- **The time facts** from the lag premises. -/
theorem timeFacts_of (h : LagPrem p L X) : Iface.TimeFacts L (timed p L) X where
  mbar b := by
    by_cases hu : ∃ k, b = .unused k
    · obtain ⟨k, rfl⟩ := hu
      exact ⟨_, _, unusedLag k⟩
    · exact h.mbar b fun k hk => hu ⟨k, hk⟩
  bar := h.bar

/-! ## What a pending thread does next -/

/-- **The inputs of the next-step classification** for one maximal execution: the warp lag, the
role facts of the warp steps and the issue premises (the roles' poll tables are
`Next.pollTable`). -/
structure NextInputs (p : Params) (L : Launch) (m : Mem0) (X : Execution) : Prop where
  warp : WarpLag p L X
  coll : CollFacts p L m X
  issue : IssuePrem p L X

/-- **`ThreadNext`** of every pending thread of a maximal execution of a safe launch, from the
next-step inputs and tracking. -/
theorem threadNext_all (hp : Pre p L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hmax : Maximal L kernel Assumptions.all m X) (ht : Frame.Tracked (ctl p L) X)
    (hN : NextInputs p L m X) {g : Nat} (hpd : Frame.Pending L X g) :
    Iface.ThreadNext L m (timed p L) X g :=
  threadNext_of hp hs hmax ht
    (nextPrem_of hp hs hmax hN.warp hN.coll (strongOrdered hmax.1)
      (fun hR => pollSite_of hp hmax.1 (safe_noUb (hs.2 X hmax.1))
        (pollTable hp hmax.1 (safe_noUb (hs.2 X hmax.1))) hR)
      (nextIssue hp hs hmax hN.issue)) hpd

/-! ## The contract -/

/-- **`Iface.Contract.progress`** for `TmlFa4Fwd`'s time table, from the thread facts' tracking,
the lag premises of every consistent execution and the next-step inputs of every maximal
execution of a safe launch. -/
theorem progress_all (hp : Pre p L m)
    (hf : ∀ X, Consistent L kernel Assumptions.all m X → Frame.Tracked (ctl p L) X)
    (hlag : ∀ X, Consistent L kernel Assumptions.all m X → LagPrem p L X)
    (hnext : SafeGoal kernel Assumptions.all L m → ∀ X, Maximal L kernel Assumptions.all m X →
      NextInputs p L m X) :
    ∃ M : Iface.Timed L, (∀ g < L.threads, (M.code g).Sound) ∧
      (∀ X, Consistent L kernel Assumptions.all m X → Iface.TimeFacts L M X) ∧
      (SafeGoal kernel Assumptions.all L m → ∀ X g, Maximal L kernel Assumptions.all m X →
        Frame.Pending L X g → Iface.ThreadNext L m M X g) :=
  ⟨timed p L, timed_sound hp, fun X hX => timeFacts_of (hlag X hX),
    fun hs X _ hmax hpd => threadNext_all hp hs hmax (hf X hmax.1) (hnext hs X hmax) hpd⟩

end
end PTX.Kernels.TmlFa4Fwd.Proof.Time

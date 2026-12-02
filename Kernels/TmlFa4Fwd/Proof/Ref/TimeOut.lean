-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Time
public import Kernels.TmlFa4Fwd.Proof.Ref.Trace
public import Lemmas.Protocol.NamedBarSources
public import Lemmas.V5.Progress.Sched
public import Lemmas.V5.Progress.Bar
public import Kernels.TmlFa4Fwd.Proof.Ref.Facts
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceLoader
import Kernels.TmlFa4Fwd.Proof.Ref.TraceMma
import Kernels.TmlFa4Fwd.Proof.Ref.MmaV5
import Kernels.TmlFa4Fwd.Proof.Ref.StartupV5
import Kernels.TmlFa4Fwd.Proof.Ref.LoaderV5

public section

/-! # The time table's lags: CTA barriers and the output objects (`Ref/TimeOut.lean`)

* Barrier 0 (`bar0_lag`): every thread arrives once, at its startup's barrier site; a thread
  that has not arrived is still in the startup (before pc 174), and a waiter past its arrival is
  at its role's first state (from the first scan's base on). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Time
open PTX PTX.V5 PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ## The startup's barrier -/

/-- Whether a startup site is a dispatch. -/
@[expose] def isEnterSite : Startup.Site → Bool
  | .enter _ => true
  | _ => false

private theorem afterSite_ne (j : Fin 16) : isEnterSite (Startup.afterSite j) = false := by
  fin_cases j <;> rfl

private theorem nonzeroSite_ne (j : Fin 16) : isEnterSite (Startup.nonzeroSite j) = false := by
  fin_cases j <;> rfl

private theorem firstInit_ne (j : Fin 16) : isEnterSite (Startup.firstInit j) = false := by
  fin_cases j <;> rfl

private theorem initSucc_ne (n : Fin 34) : isEnterSite (Startup.initSucc n) = false := by
  fin_cases n <;> rfl

private theorem afterBlock_ne (d : Startup.D) (j : Fin 16) :
    isEnterSite (Startup.afterBlock d j).site = false := by
  unfold Startup.afterBlock
  split_ifs
  · exact nonzeroSite_ne j
  · exact afterSite_ne j

/-- **A startup step into a dispatch is the step of the barrier.** -/
theorem succ_enter {g : Nat} {s0 s' : Startup.D} {e : Event}
    (hn : Startup.succ L g s0 e = some (some s')) (hx : isEnterSite s'.site = true) :
    s0.site = .bar := by
  obtain ⟨site, x1, x2, x3⟩ := s0
  cases site with
  | sh j =>
    simp only [Startup.succ] at hn
    split at hn
    · simp only [Startup.word32] at hn
      split at hn
      · simp only [Option.some.injEq] at hn
        subst hn
        rcases j with ⟨_ | _ | _ | j, hj⟩
        · cases hx
        · cases hx
        · simp only at hx
          split_ifs at hx <;> cases hx
        · omega
      · cases hn
    · cases hn
  | elect j =>
    simp only [Startup.succ] at hn
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      split_ifs at hx
      · rw [firstInit_ne] at hx; cases hx
      · rw [afterBlock_ne] at hx; cases hx
    · cases hn
  | init n =>
    simp only [Startup.succ] at hn
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      rw [afterBlock_ne] at hx; cases hx
    · simp only [Option.some.injEq] at hn
      subst hn
      rename_i s hs
      simp only at hx
      have := initSucc_ne n
      rw [hx] at this; cases this
  | fence =>
    simp only [Startup.succ, Option.some.injEq] at hn
    subst hn; cases hx
  | bar => rfl
  | enter r => simp [Startup.succ] at hn

/-- A dispatch state enters a role. -/
theorem exit_enterOf_some {g : Nat} (s : Startup.D) :
    ∃ i, exit L g (Startup.enterOf s) = some i := by
  unfold Startup.enterOf exit
  split_ifs <;> exact ⟨_, rfl⟩

theorem exit_isEnter {g : Nat} {s : Startup.D} {i : Role} (hx : exit L g s = some i) :
    isEnterSite s.site = true := by
  unfold exit at hx
  split at hx
  · next r hr => rw [hr]; rfl
  · cases hx

/-- A startup event of a non-dispatch site that is a barrier arrival is at the barrier site. -/
theorem start_bar_site {g : Nat} {s : Startup.D} {e : Event} {id : Nat} {cnt : Option Nat}
    {md : BarMode} (hE : Startup.Ev L g s e) (hk : e.kind = .bar id cnt md)
    (hx : exit L g s = none) : s.site = .bar := by
  obtain ⟨site, x1, x2, x3⟩ := s
  cases site with
  | sh j =>
    rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
      first
        | (obtain ⟨r, ok, h⟩ := hE; rw [hk] at h; cases h)
        | omega
  | elect j =>
    rcases hE with ⟨inst, ld, -, h⟩ | ⟨f, h⟩ <;> rw [hk] at h <;> cases h
  | init n => rcases hE with ⟨l, c, h⟩ | ⟨f, h⟩ <;> rw [hk] at h <;> cases h
  | fence => have h : e.kind = .fenceMbarInit := hE; rw [hk] at h; cases h
  | bar => rfl
  | enter r => simp [exit] at hx

/-- No startup event of a non-dispatch site is an exit. -/
theorem start_not_exit {g : Nat} {s : Startup.D} {e : Event} (hE : Startup.Ev L g s e)
    (hx : exit L g s = none) : e.kind ≠ .exit := by
  intro hk
  obtain ⟨site, x1, x2, x3⟩ := s
  cases site with
  | sh j =>
    rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
      first
        | (obtain ⟨r, ok, h⟩ := hE; rw [hk] at h; cases h)
        | omega
  | elect j =>
    rcases hE with ⟨inst, ld, -, h⟩ | ⟨f, h⟩ <;> rw [hk] at h <;> cases h
  | init n => rcases hE with ⟨l, c, h⟩ | ⟨f, h⟩ <;> rw [hk] at h <;> cases h
  | fence => have h : e.kind = .fenceMbarInit := hE; rw [hk] at h; cases h
  | bar => have h : e.kind = .bar 0 none .sync := hE; rw [hk] at h; cases h
  | enter r => simp [exit] at hx

/-- A followed startup state is at a pc of the startup, at most the barrier's. -/
theorem startTime_le {g k : Nat} {s : Startup.D}
    (h : Frame.stateAt (ctl p L) X g k = some (some (.inl s))) : startTime s ≤ 173 := by
  have hx := inl_exit (R := roleCtl p L) h
  obtain ⟨site, x1, x2, x3⟩ := s
  simp only [startTime]
  split_ifs
  · omega
  cases site with
  | sh j => fin_cases j <;> decide
  | elect j => fin_cases j <;> decide
  | init n => fin_cases n <;> decide
  | fence => decide
  | bar => decide
  | enter r => simp [exit] at hx

/-- An event of an execution without undefined behaviour is not undefined behaviour. -/
theorem noUb_get (hub : ¬ HasUb X) {h j : Nat} {e : Event} (he : X.get (h, j) = some e) :
    ∀ f, e.kind ≠ .ub f := by
  intro f hf
  obtain ⟨pc, k⟩ := e
  simp only at hf
  subst hf
  exact hub ⟨_, pc, f, he⟩

/-- **A role state follows a barrier-0 event**, when there is no undefined behaviour. -/
theorem role_bar0 (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {g k : Nat} {i : Role} {d : (roleCtl p L g i).D}
    (h : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨i, d⟩))) :
    ∃ j < k, ∃ pc, X.get (g, j) = some ⟨pc, .bar Iface.barStart none .sync⟩ ∧
      Frame.stateAt (ctl p L) X g (j + 1) = some (some (.inr ⟨i, (roleCtl p L g i).init⟩)) := by
  obtain ⟨k0, hk0, s0, e0, h1, h2, h3, -⟩ := inr_entry (R := roleCtl p L) h
  have h3' := h3
  rw [Frame.stateAt_succ h2, h1] at h3
  obtain ⟨s', hn, hx, -⟩ := br_next_inl_inr h3
  change Startup.succ L g s0 e0 = _ at hn
  have hb := succ_enter hn (exit_isEnter hx)
  have hE := start_ev hp hX h2 (noUb_get hub h2) h1
  unfold Startup.Ev at hE
  rw [hb] at hE
  obtain ⟨pc, kd⟩ := e0
  simp only at hE
  subst hE
  exact ⟨k0, hk0, pc, h2, h3'⟩

/-- The state after a barrier site's event is a role's first state. -/
theorem after_bar {g k : Nat} {s : Startup.D} {e : Event}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inl s))) (hs : s.site = .bar)
    (he : X.get (g, k) = some e) :
    ∃ i, Frame.stateAt (ctl p L) X g (k + 1) =
      some (some (.inr ⟨i, (roleCtl p L g i).init⟩)) := by
  obtain ⟨i, hi⟩ := exit_enterOf_some (L := L) (g := g) s
  refine ⟨i, ?_⟩
  rw [Frame.stateAt_succ he, hσ]
  change ((Startup.code p L g).next s e).map (Option.map (SiteMachine.enter _ _ _)) = _
  change (Startup.succ L g s e).map _ = _
  simp only [Startup.succ, hs, Option.map_some]
  rw [SiteMachine.enter_some hi]

/-! ## Barrier 0 -/

private theorem isBarId0_of {e : Event} (h : Execution.isBarId Iface.barStart e = true) :
    ∃ pc cnt md, e = ⟨pc, .bar Iface.barStart cnt md⟩ := by
  obtain ⟨pc, k⟩ := e
  cases k <;> simp_all [Execution.isBarId]

/-- **The lag at barrier 0.** Every barrier-0 event is at a startup state (`hno`, from the
roles' rows); then a waiter has made no arrival before its last event, a lane of its CTA that
has made none is in its startup and has not exited, and the waiter is at its role's first
state. -/
theorem bar0_lag (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X)
    (hno : ∀ {y j pc cnt md}, y < L.threads → X.get (y, j) = some ⟨pc, .bar Iface.barStart cnt md⟩ →
      ∃ s, Frame.stateAt (ctl p L) X y j = some (some (.inl s)))
    {g pc : Nat} {cnt : Option Nat} (hg : g < L.threads) (hlen : 0 < (X.tr g).length)
    (hlast : X.IsBarrier (g, (X.tr g).length - 1) Iface.barStart cnt pc) {y : Nat}
    (hy : y < L.block)
    (hc : (X.tr (g / L.block * L.block + y)).countP (Execution.isBarId Iface.barStart) ≤
      ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId Iface.barStart)) :
    (∀ k pc', X.get (g / L.block * L.block + y, k) ≠ some ⟨pc', .exit⟩) ∧
      threadTime (timed p L) X (g / L.block * L.block + y) < threadTime (timed p L) X g := by
  have hnu : ∀ {h j e}, X.get (h, j) = some e → ∀ f, e.kind ≠ .ub f :=
    fun he => noUb_get hub he
  -- the waiter's last event is at the startup's barrier site
  obtain ⟨s, hs⟩ := hno hg hlast
  have hsx := inl_exit (R := roleCtl p L) hs
  have hsb : s.site = .bar := start_bar_site (start_ev hp hX hlast (hnu hlast) hs) rfl hsx
  -- no earlier barrier-0 event of the waiter
  have h0 :
      ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId Iface.barStart) = 0 := by
    rw [List.countP_eq_zero]
    intro x hx hbx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hjl : j < (X.tr g).length - 1 := by rw [List.length_take] at hj; omega
    have hget : X.get (g, j) = some ((X.tr g).take ((X.tr g).length - 1))[j] := by
      rw [List.getElem_take]; exact List.getElem?_eq_getElem (l := X.tr g) (by omega)
    obtain ⟨pcj, cj, mj, hej⟩ := isBarId0_of hbx
    rw [hej] at hget
    obtain ⟨sj, hsj⟩ := hno hg hget
    have hbj := start_bar_site (start_ev hp hX hget (hnu hget) hsj) rfl
      (inl_exit (R := roleCtl p L) hsj)
    obtain ⟨i, hi⟩ := after_bar hsj hbj hget
    obtain ⟨s'', hs''⟩ := inl_le (R := roleCtl p L) hs (show j + 1 ≤ (X.tr g).length - 1 by omega)
    rw [hi] at hs''
    cases hs''
  rw [h0] at hc
  have hb : 0 < L.block := NamedBar.block_pos_of_thread_lt hg
  have hY : g / L.block * L.block + y < L.threads :=
    NamedBar.cta_thread_lt (NamedBar.cta_lt hg) hy
  set Y := g / L.block * L.block + y
  have hnone : ∀ j pc' cnt' md', X.get (Y, j) ≠ some ⟨pc', .bar Iface.barStart cnt' md'⟩ := by
    intro j pc' cnt' md' hj
    have hmem : (⟨pc', .bar Iface.barStart cnt' md'⟩ : Event) ∈ X.tr Y :=
      List.mem_of_getElem? hj
    have hb0 : Execution.isBarId Iface.barStart ⟨pc', .bar Iface.barStart cnt' md'⟩ = true :=
      beq_self_eq_true _
    have := List.countP_pos_iff.mpr ⟨_, hmem, hb0⟩
    omega
  have hnorole : ∀ {k i} {d : (roleCtl p L Y i).D},
      Frame.stateAt (ctl p L) X Y k = some (some (.inr ⟨i, d⟩)) → False := fun h => by
    obtain ⟨j, -, pc', hj, -⟩ := role_bar0 hp hX hub h
    exact hnone j pc' none .sync hj
  refine ⟨fun k pc' hk => ?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := followed hp hX ht hk (hnu hk)
    rcases σ with s' | ⟨i, d⟩
    · exact start_not_exit (start_ev hp hX hk (hnu hk) hσ) (inl_exit (R := roleCtl p L) hσ) rfl
    · exact hnorole hσ
  · have hg' : threadTime (timed p L) X g ≥ 255 := by
      obtain ⟨i, hi⟩ := after_bar hs hsb hlast
      rw [Nat.sub_add_cancel hlen] at hi
      rw [threadTime_of hi]
      have := roleTime_ge (p := p) (L := L) (g := g) i (roleCtl p L g i).init
        (Time.cnt X g (X.tr g).length)
      simp only [time, scanBase] at this ⊢
      omega
    have hy' : threadTime (timed p L) X Y ≤ 174 := by
      rcases threadTime_cases (p := p) (L := L) (X := X) (g := Y) with
        ⟨σ, hσ, htt⟩ | ⟨σ, hσ, -, htt⟩ | htt
      · rcases σ with s' | ⟨i, d⟩
        · rw [htt]; have := startTime_le hσ; simp only [time]; omega
        · exact (hnorole hσ).elim
      · rcases σ with s' | ⟨i, d⟩
        · rw [htt]; have := startTime_le hσ; simp only [time]; omega
        · exact (hnorole hσ).elim
      · omega
    omega

/-! ## Named barriers from a barrier schedule -/

/-- **The lag at a barrier from its schedule.** The arrivals on barrier `id` of the CTA's
participant lanes are a collective schedule of the time table (`V5.Progress.CollSched` with key
the CTA: a lane's `n`-th arrival is at time `S c n`), a waiter's state after its blocked arrival
is later than its state at it, and a participant that has exited made more arrivals than any
waiter had before its last (`hexit`). Then every participant short of a waiter's arrival has
not exited and is earlier than the waiter. -/
theorem barLag_of_sched {id : Nat} {S : Nat → Nat → Nat}
    (hs : CollSched (timed p L) X (Execution.isBarId id) (Iface.cta L)
      (fun y => y % L.block / 32 ∈ Iface.barGroup id) S)
    (hexit : ∀ {g y j pc pc'} {cnt : Option Nat}, g < L.threads → ¬ Step.Released L X g →
      X.IsBarrier (g, (X.tr g).length - 1) id cnt pc →
      y < L.threads → Iface.cta L y = Iface.cta L g →
      y % L.block / 32 ∈ Iface.barGroup id → X.get (y, j) = some ⟨pc', .exit⟩ →
      ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId id) <
        (X.tr y).countP (Execution.isBarId id))
    (hafter : ∀ {g pc : Nat} {cnt : Option Nat} {d : ((timed p L).code g).D},
      g < L.threads → ¬ Step.Released L X g → 0 < (X.tr g).length →
      X.IsBarrier (g, (X.tr g).length - 1) id cnt pc →
      Frame.stateAt (timed p L).code X g ((X.tr g).length - 1) = some (some d) →
      (timed p L).time g d < threadTime (timed p L) X g)
    {g pc : Nat} {cnt : Option Nat} (hg : g < L.threads) (hgG : g % L.block / 32 ∈
      Iface.barGroup id) (hnr : ¬ Step.Released L X g) (hlen : 0 < (X.tr g).length)
    (hσ : ∃ d, Frame.stateAt (timed p L).code X g ((X.tr g).length - 1) = some (some d))
    (hlast : X.IsBarrier (g, (X.tr g).length - 1) id cnt pc) {y : Nat} (hy : y < L.block)
    (hyG : y / 32 ∈ Iface.barGroup id)
    (hc : (X.tr (g / L.block * L.block + y)).countP (Execution.isBarId id) ≤
      ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId id)) :
    (∀ k pc', X.get (g / L.block * L.block + y, k) ≠ some ⟨pc', .exit⟩) ∧
      threadTime (timed p L) X (g / L.block * L.block + y) < threadTime (timed p L) X g := by
  have hb : 0 < L.block := NamedBar.block_pos_of_thread_lt hg
  have hY : g / L.block * L.block + y < L.threads :=
    NamedBar.cta_thread_lt (NamedBar.cta_lt hg) hy
  obtain ⟨hdiv, hmod⟩ := NamedBar.lane_cta (c := g / L.block) hb hy
  have hcta : Iface.cta L (g / L.block * L.block + y) = Iface.cta L g := hdiv
  have hYG : (g / L.block * L.block + y) % L.block / 32 ∈ Iface.barGroup id := by
    rw [hmod]; exact hyG
  refine ⟨fun k pc' hk => ?_, ?_⟩
  · have := hexit hg hnr hlast hY hcta hYG hk
    omega
  · obtain ⟨d, hd⟩ := hσ
    have hle := lag_of_sched hs hg hY hgG hYG hcta hd hlast (by
      show Execution.isBarId id ⟨pc, .bar id cnt .sync⟩ = true
      exact beq_self_eq_true _) hc
    exact lt_of_le_of_lt hle (hafter hg hnr hlen hlast hd)

/-- The time table gives barrier-0 lag directly from the startup and role rows. -/
theorem barStart_lag (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hr : Facts.RoleFacts p L X) (hub : ¬ HasUb X)
    {g pc : Nat} {cnt : Option Nat} (hg : g < L.threads) (hlen : 0 < (X.tr g).length)
    (hlast : X.IsBarrier (g, (X.tr g).length - 1) Iface.barStart cnt pc) {y : Nat}
    (hy : y < L.block)
    (hc : (X.tr (g / L.block * L.block + y)).countP (Execution.isBarId Iface.barStart) ≤
      ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId Iface.barStart)) :
    (∀ k pc', X.get (g / L.block * L.block + y, k) ≠ some ⟨pc', .exit⟩) ∧
      threadTime (timed p L) X (g / L.block * L.block + y) < threadTime (timed p L) X g :=
  bar0_lag hp hX ht hub (Facts.start_of_bar0 hp hX ht hr) hg hlen hlast hy hc

/-! ## Lag contracts from pairwise lags (every object family)

`Iface.MbarLag` asks for bounds `τ c k` and totals `total c` of the CTA's productions. Since
`TimeFacts.mbar` chooses them per execution, they can be read off the execution itself
(`pairTau`: the earliest time of a pending poller of the CTA needing `k` productions;
`pairTotal`: the fewest productions of an exited maker of the CTA), and the contract reduces to
two pairwise facts of the object (`MbarPairs`): a maker short of a pending poller's need that
has not exited is earlier than the poller, and an exited maker has made every production a
pending poller needs (`mbarLag_pairs`). -/

/-- **The pairwise lag of object `b`** in execution `X`: for a pending poller `g` whose next
event polls `b` and a maker `y` of `g`'s CTA, `y` is earlier than `g` if it is short of `g`'s
need and has not exited (`lag`), and has made `g`'s need if it has exited (`exit`). -/
structure MbarPairs (p : Params) (L : Launch) (X : Execution) (b : Iface.Mb) : Prop where
  lag : ∀ {g y : Nat}, ¬ HasUb X → g < L.threads → b.Poller L g → Frame.Pending L X g →
    PollsOn kernel Assumptions.all L X g (b.loc L (Iface.cta L g)) b.pollOffset →
    y < L.threads → Iface.cta L y = Iface.cta L g → b.Maker L X y →
    (∀ j pc, X.get (y, j) ≠ some ⟨pc, .exit⟩) →
    b.produced L X y < b.need (Iface.polls L X g (X.tr g).length b) →
    threadTime (timed p L) X y < threadTime (timed p L) X g
  exit : ∀ {g y j pc : Nat}, ¬ HasUb X → g < L.threads → b.Poller L g → Frame.Pending L X g →
    PollsOn kernel Assumptions.all L X g (b.loc L (Iface.cta L g)) b.pollOffset →
    y < L.threads → Iface.cta L y = Iface.cta L g → b.Maker L X y →
    X.get (y, j) = some ⟨pc, .exit⟩ →
    b.need (Iface.polls L X g (X.tr g).length b) ≤ b.produced L X y

/-- Thread `g` is a pending poller of `b` in CTA `c` (without undefined behaviour) whose next
poll needs at least `k` productions. -/
@[expose] def PollerAt (L : Launch) (X : Execution) (b : Iface.Mb) (c k g : Nat) : Prop :=
  ¬ HasUb X ∧ g < L.threads ∧ Iface.cta L g = c ∧ b.Poller L g ∧ Frame.Pending L X g ∧
    PollsOn kernel Assumptions.all L X g (b.loc L (Iface.cta L g)) b.pollOffset ∧
    k ≤ b.need (Iface.polls L X g (X.tr g).length b)

/-- A time above every thread's. -/
@[expose] def pairCap (p : Params) (L : Launch) (X : Execution) : Nat :=
  (Finset.range L.threads).sup (threadTime (timed p L) X) + 2

/-- The bound of the `k`-th production of `b` in CTA `c`: the earliest pending poller needing
it, or `pairCap`. -/
@[expose] def pairTau (p : Params) (L : Launch) (X : Execution) (b : Iface.Mb) (c k : Nat) :
    Nat :=
  sInf {t | t = pairCap p L X ∨ ∃ g, PollerAt L X b c k g ∧ t = threadTime (timed p L) X g}

/-- The total of `b` in CTA `c`: the fewest productions of an exited maker, or more than any
poll count. -/
@[expose] def pairTotal (L : Launch) (X : Execution) (b : Iface.Mb) (c : Nat) : Nat :=
  sInf {t | t = (Finset.range L.threads).sup (fun g => Iface.polls L X g (X.tr g).length b + 1) ∨
    ∃ y j pc, y < L.threads ∧ Iface.cta L y = c ∧ b.Maker L X y ∧
      X.get (y, j) = some ⟨pc, .exit⟩ ∧ t = b.produced L X y}

theorem threadTime_lt_cap {y : Nat} (hy : y < L.threads) :
    threadTime (timed p L) X y < pairCap p L X := by
  have := Finset.le_sup (f := threadTime (timed p L) X) (Finset.mem_range.2 hy)
  unfold pairCap; omega

/-- **`MbarLag` of any object from its pairwise lag.** -/
theorem mbarLag_pairs (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) {b : Iface.Mb} (H : MbarPairs p L X b) :
    Iface.MbarLag L (timed p L) X b (pairTau p L X b) (pairTotal L X b) where
  mono c k k' hk := by
    refine le_csInf ⟨_, Or.inl rfl⟩ fun t ht => Nat.sInf_le ?_
    rcases ht with h | ⟨g, ⟨h1, h2, h3, h4, h5, h6, h7⟩, h⟩
    · exact .inl h
    · exact .inr ⟨g, ⟨h1, h2, h3, h4, h5, h6, le_trans hk h7⟩, h⟩
  two c := by
    refine le_csInf ⟨_, Or.inl rfl⟩ fun t ht => ?_
    rcases ht with h | ⟨g, ⟨hub, -, -, -, hpd, hpoll, -⟩, h⟩
    · rw [h]; unfold pairCap; omega
    · obtain ⟨σ, hσ⟩ := followed_of_pollsOn hp hX ht hub hpd hpoll
      rw [h]; exact threadTime_ge_two hσ
  wait hub hg hb hpd hpoll :=
    Nat.sInf_le (.inr ⟨_, ⟨hub, hg, rfl, hb, hpd, hpoll, le_rfl⟩, rfl⟩)
  early {y k} hy hm hk _ hne := by
    rcases Nat.sInf_mem (s := {t | t = pairCap p L X ∨ ∃ g, PollerAt L X b (Iface.cta L y) k g ∧
        t = threadTime (timed p L) X g}) ⟨_, Or.inl rfl⟩ with h | ⟨g, hP, h⟩
    · show _ < sInf _
      rw [h]; exact threadTime_lt_cap hy
    · show _ < sInf _
      obtain ⟨hub, hg, hc, hb, hpd, hpoll, hkn⟩ := hP
      rw [h]
      exact H.lag hub hg hb hpd hpoll hy hc.symm hm hne (by omega)
  exit hy hm hex := Nat.sInf_le (.inr ⟨_, _, _, hy, rfl, hm, hex, rfl⟩)
  bound {g} hub hg hb hpd hpoll := by
    refine le_csInf ⟨_, Or.inl rfl⟩ fun t ht => ?_
    rcases ht with h | ⟨y, j, pc, hy, hc, hm, hex, h⟩
    · rw [h]
      have := Finset.le_sup (f := fun g => Iface.polls L X g (X.tr g).length b + 1)
        (Finset.mem_range.2 hg)
      simp only [Iface.Mb.need] at this ⊢
      omega
    · rw [h]; exact H.exit hub hg hb hpd hpoll hy hc hm hex

/-! ## The K/V ring's tables: the MMA warp's polls and the loader's packets -/

/-- The MMA warp's poll sites of the K/V-full objects: place, slot of the poll. -/
private theorem mma_kv_site {r j : Nat} (hj : j < 3) {s : Mma.Site} (hs : Mma.isPoll s = true)
    (ho : Mma.pollO r s = 32 + 8 * j) :
    (s.ord = 2 ∨ s.ord = 20 ∨ s.ord = 29 ∨ s.ord = 64) ∧ s.pipe = true ∧
      (s.ord < 20 → j = 0) ∧ (20 ≤ s.ord → Mma.ringAcq s.ord r % 3 = j) := by
  cases s <;> simp [Mma.isPoll] at hs
  case wt k =>
    fin_cases k <;> simp [Mma.pollO, Mma.Site.ord, Mma.Site.pipe, Mma.ringAcq, Mma.pq] at ho ⊢ <;>
      omega
  case mw b ld =>
    simp only [Mma.pollO] at ho; split_ifs at ho <;> omega

private theorem mma_start_noWait : ∀ s : Mma.Start,
    (kernel.code[s.pc]?.map fun i => decide (opEventClass i.op = .wait)) = some false := by
  intro s; cases s <;> decide +kernel

/-- **The MMA warp's K/V wait table**: a pending MMA lane whose next event polls K/V-full slot
`j` after `n` successful polls of it is no earlier than `Ld.bound p (3 n + j)`. -/
theorem mma_kv_wait (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {g : Nat} {j : Fin 3}
    (hm : Iface.IsMma L g) (hpd : Frame.Pending L X g)
    (hpoll : PollsOn kernel Assumptions.all L X g ((Iface.Mb.kvFull j).loc L (Iface.cta L g))
      (Iface.Mb.kvFull j).pollOffset) :
    Ld.bound p (3 * Iface.polls L X g (X.tr g).length (.kvFull j) + j.val) ≤
      threadTime (timed p L) X g := by
  have hg := hpd.1
  obtain ⟨σ, hσ⟩ := followed_of_pollsOn hp hX ht hub hpd hpoll
  obtain ⟨t, ins, e, o, hat, hinv, hc, hf, par, ok, sc, he⟩ :=
    pending_fires hp hX hub hpd hσ hpoll
  rw [threadTime_of hσ]
  rcases σ with s | ⟨i, dd⟩
  · have hE := Startup.shape hp hat hc hf
    have hx := inl_exit (R := roleCtl p L) hσ
    obtain ⟨site, x1, x2, x3⟩ := s
    rw [he] at hE
    cases site with
    | sh jj =>
      rcases jj with ⟨_ | _ | _ | jj, hjj⟩ <;>
        first | (obtain ⟨r, ok', h⟩ := hE; cases h) | omega
    | elect jj => rcases hE with ⟨inst, ld, -, h⟩ | ⟨f, h⟩ <;> cases h
    | init n => rcases hE with ⟨l, c, h⟩ | ⟨f, h⟩ <;> cases h
    | fence => cases hE
    | bar => cases hE
    | enter r => simp [exit] at hx
  have hi : i = .mma := by
    have h := no_stub hp hX hg hσ
    have hw : Thread.warp L g = 12 := hm
    rw [h, hw]; rfl
  subst hi
  rcases dd with s | ⟨⟨⟩, d⟩
  · have hcl := fires_eventClass hf
    have hs := mma_start_noWait s
    change kernel.code[s.pc]? = some ins at hc
    rw [hc] at hs
    simp only [Option.map_some, Option.some.injEq, decide_eq_false_iff_not] at hs
    rw [he] at hcl
    revert hs hcl
    generalize opEventClass ins.op = cl
    cases cl <;> simp [EventInClass]
  · have hE : Mma.Ev p L g d e := Mma.shape hp hat hc hf
    have hno : TraceMma.NoUb X g (X.tr g).length := fun _ _ _ he' => noUb_get hub he'
    have hk : e.kind = .wait ((Iface.Mb.kvFull j).loc L (Iface.cta L g)) par ok true sc := by
      rw [he]
    have hs := TraceMma.ev_wait hE hk
    have hL := TraceMma.ledger hp hX hg le_rfl hσ hno
    obtain ⟨r', w, hQ⟩ := hL
    have hl : Mma.pollLoc L g d = Mma.bl L g (Mma.pollO r' d.site) := by
      obtain ⟨site, v⟩ := d
      cases site <;> simp [Mma.isPoll] at hs
      case wt k => exact (TraceMma.poll_wt hp k hQ).1
      case mw b ld => exact (TraceMma.poll_mw hp b ld hQ).1
    replace hQ := hQ.1
    have hoff : Mma.pollO r' d.site = 32 + 8 * j.val := by
      rcases TraceMma.ev_poll hs hE with ⟨ok', h⟩ | ⟨f, h⟩ <;> rw [hk] at h <;>
        simp only [Kind.wait.injEq, reduceCtorEq] at h
      have h2 := h.1
      rw [hl] at h2
      simp only [Iface.Mb.loc, Tm.bar, Mma.bl, Iface.Mb.off, Iface.cta, Loc.mk.injEq] at h2
      omega
    obtain ⟨hq, hpipe, hq0, hq1⟩ := mma_kv_site j.isLt hs hoff
    have hpolls : Iface.polls L X g (X.tr g).length (.kvFull j) =
        Mma.ringCount (Mma.ringAcq d.site.ord r') j.val := by
      rw [TraceMma.polls_cnt, hQ.acq]
      exact TraceMma.acq_ring j.isLt
    have hA : 3 * Mma.ringCount (Mma.ringAcq d.site.ord r') j.val + j.val =
        Mma.ringAcq d.site.ord r' := by
      by_cases h20 : 20 ≤ d.site.ord
      · have := hq1 h20; unfold Mma.ringCount; omega
      · have hr0 := hQ.pre (by omega)
        have hj0 := hq0 (by omega)
        subst hr0
        have h2 : d.site.ord = 2 := by omega
        rw [h2, hj0]; decide
    rw [hpolls, hA]
    show _ ≤ Mm.time p d _
    simp only [Mm.time, hpipe, ↓reduceIte]
    exact (Ld.bound_le p _).trans (Mm.kv_time p hq hQ.ps hQ.pre)

private theorem isCommitGroup_eq : isCommitGroup = TraceLoader.isACom := by
  funext e; obtain ⟨pc, k⟩ := e; cases k <;> rfl

/-- A pipeline site of the loader has published at least two packets. -/
private theorem ld_pipe_np {b W : Bool} {s : Loader.Site} {v : Loader.V} {j A R : Nat}
    (hs : Ld.pipe s = true) (hw : TraceLoader.Words b W s v j A R) :
    2 ≤ (TraceLoader.kvPos s j A).2 := by
  have h := hw.2.2.1
  cases s with
  | pgLd per _ => cases per <;> simp_all [Ld.pipe, TraceLoader.ph, TraceLoader.blkPh,
      TraceLoader.kvPos, TraceLoader.pbase]
  | pgSt per _ => cases per <;> simp_all [Ld.pipe, TraceLoader.ph, TraceLoader.blkPh,
      TraceLoader.kvPos, TraceLoader.pbase]
  | rwSt per _ => cases per <;> simp_all [Ld.pipe, TraceLoader.ph, TraceLoader.blkPh,
      TraceLoader.kvPos, TraceLoader.pbase]
  | slot per v | commit per v | arrive per v | ptP per v _ | ptR per v _ | ptS per v _
  | lw per v _ | xl per v _ | xh per v _ | cp per v _ _ =>
    cases per <;> cases v <;>
      simp_all [Ld.pipe, TraceLoader.ph, TraceLoader.blkPh, TraceLoader.kvPos, TraceLoader.pkt,
        TraceLoader.pbase] <;> omega
  | tw t | ta t | te t _ | tc t _ =>
    simp only [Ld.pipe, decide_eq_true_eq] at hs
    simp only [TraceLoader.ph] at h
    have := (h hs).2
    simp only [TraceLoader.kvPos]
    split_ifs <;> omega
  | _ => simp [Ld.pipe] at hs

/-- A loader site outside the first block and the pipeline is a scheduler, second-pass or
drain site. -/
private theorem ld_rest {s : Loader.Site} (h1 : Ld.prime s = false) (h2 : Ld.pipe s = false) :
    TraceLoader.ph s = .sched ∨ TraceLoader.ph s = .late ∨ ∃ i, TraceLoader.ph s = .drain i := by
  cases s with
  | pgLd per _ | pgSt per _ | rwSt per _ | slot per _ | ptP per _ _ | ptR per _ _
  | ptS per _ _ | lw per _ _ | xl per _ _ | xh per _ _ | cp per _ _ _ | commit per _
  | arrive per _ => cases per <;> simp [Ld.prime, Ld.pipe] at h1 h2
  | tw t | te t _ | ta t | tc t _ =>
    simp only [Ld.prime, Ld.pipe, decide_eq_false_iff_not] at h1 h2; omega
  | word sk | down sk | up sk _ | total sk =>
    simp only [TraceLoader.ph]; split <;> simp
  | vote l | pre l | tiles l => simp only [TraceLoader.ph]; split <;> simp
  | dw i => exact .inr (.inr ⟨_, rfl⟩)
  | dq | de | da | exit => exact .inr (.inr ⟨_, rfl⟩)
  | setmax | q0 | q1 | uk => exact .inl rfl

/-- **The loader's K/V early table**: a followed loader state (no undefined behaviour before
it) is at a first-pass site, past the pipeline (second pass or drain), or more than one before
the bound `Ld.bound` of the packets it has published. -/
theorem ld_kv_table (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {y k : Nat} {b : Bool} {d : Loader.D} (hy : y < L.threads) (hk : k ≤ (X.tr y).length)
    (hσ : Frame.stateAt (ctl p L) X y k = some (some (.inr ⟨.loader b, d⟩)))
    (hnub : ∀ j < k, ∀ e, X.get (y, j) = some e → ∀ f, e.kind ≠ .ub f) :
    (∀ i : Fin 3, Iface.arriveOns L X y k (.kvFull i) =
      TraceLoader.cnt (Iface.kvPackets L X y k) i.val) ∧
    (TraceLoader.ph d.site = .sched ∨ TraceLoader.ph d.site = .late ∨
      (∃ i, TraceLoader.ph d.site = .drain i) ∨
      time p L y (.inr ⟨.loader b, d⟩, cnt X y k) + 1 <
        Ld.bound p (Iface.kvPackets L X y k)) := by
  obtain ⟨j, A, R, t6, hw, hC, -, -⟩ := TraceLoader.led_le hp hX hy hσ hk hnub
  obtain ⟨hP, -, hco, -⟩ := hC
  have hkv : Iface.kvPackets L X y k = (TraceLoader.kvPos d.site j A).2 := by
    unfold Iface.kvPackets
    rw [(hP (.kvFull 0)).2.2.2, (hP (.kvFull 1)).2.2.2, (hP (.kvFull 2)).2.2.2]
    simp only [TraceLoader.FO, TraceLoader.snap, TraceLoader.cnt, Fin.val_zero, Fin.val_one,
      Fin.val_two]
    omega
  have hidx : Ld.idx d.site (cnt X y k) = (TraceLoader.kvPos d.site j A).2 := by
    have h1 : cnt X y k isCommitGroup = TraceLoader.acoms X y k := by
      rw [isCommitGroup_eq]; rfl
    simp only [Ld.idx, h1, hco, TraceLoader.snap]
    cases d.site <;> simp [TraceLoader.isArr]
  refine ⟨fun i => by
    rw [(hP (.kvFull i)).2.2.2, hkv]; rfl, ?_⟩
  show _ ∨ _ ∨ _ ∨ Ld.time p d (cnt X y k) + 1 < _
  cases hpr : Ld.prime d.site
  · cases hpi : Ld.pipe d.site
    · rcases ld_rest hpr hpi with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    · refine .inr (.inr (.inr ?_))
      have h2 := ld_pipe_np hpi hw
      rw [hkv]
      exact Ld.time_pipe hpi (by rw [hidx]; exact h2) (by rw [hidx])
  · refine .inr (.inr (.inr ?_))
    exact lt_of_lt_of_le (Ld.time_prime hpr) (Ld.pipeBase_le_bound p _)


/-- **The loader-side premises of the K/V lag**, what the loader's scheduler scan must supply: a
first-pass state of a loader lane is before the pipeline (`first`: the first scan's collectives
are bounded), and a loader lane past its pipeline (second pass or drain) has published every
packet a pending MMA lane of its CTA polls for (`tile`: the tile agreement of the loader's and
the MMA warp's scans). -/
structure LdKvPrem (p : Params) (L : Launch) (X : Execution) : Prop where
  first : ∀ {y k : Nat} {b : Bool} {d : Loader.D}, y < L.threads → k ≤ (X.tr y).length →
    Frame.stateAt (ctl p L) X y k = some (some (.inr ⟨.loader b, d⟩)) →
    TraceLoader.ph d.site = .sched →
    time p L y (.inr ⟨.loader b, d⟩, cnt X y k) + 1 < pipeBase p
  tile : ∀ {g y k : Nat} {b : Bool} {d : Loader.D} {j : Fin 3}, ¬ HasUb X → g < L.threads →
    Iface.IsMma L g → Frame.Pending L X g →
    PollsOn kernel Assumptions.all L X g ((Iface.Mb.kvFull j).loc L (Iface.cta L g))
      (Iface.Mb.kvFull j).pollOffset →
    y < L.threads → Iface.cta L y = Iface.cta L g → k ≤ (X.tr y).length →
    Frame.stateAt (ctl p L) X y k = some (some (.inr ⟨.loader b, d⟩)) →
    (TraceLoader.ph d.site = .late ∨ ∃ i, TraceLoader.ph d.site = .drain i) →
    3 * Iface.polls L X g (X.tr g).length (.kvFull j) + j.val < Iface.kvPackets L X y k

/-- A loader lane's role is a loader's. -/
private theorem ld_role (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {y k : Nat} (hy : y < L.threads) (hld : Iface.IsLd L y) {i : Role}
    {dd : (roleCtl p L y i).D}
    (hσ : Frame.stateAt (ctl p L) X y k = some (some (.inr ⟨i, dd⟩))) : ∃ b, i = .loader b := by
  have h := no_stub hp hX hy hσ
  have hw : Thread.warp L y = 14 ∨ Thread.warp L y = 15 := hld
  rcases hw with hw | hw <;> rw [h, hw]
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

/-- A loader state with at most `n` arrive-ons on K/V-full slot `j`, `n` the successful polls of
the slot by a pending MMA lane of its CTA, is more than one before `Ld.bound p (3 n + j)`. -/
private theorem ld_kv_lt (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) (H : LdKvPrem p L X) {g y k : Nat} {j : Fin 3} {σ : (ctl p L y).D}
    (hg : g < L.threads) (hm : Iface.IsMma L g) (hpd : Frame.Pending L X g)
    (hpoll : PollsOn kernel Assumptions.all L X g ((Iface.Mb.kvFull j).loc L (Iface.cta L g))
      (Iface.Mb.kvFull j).pollOffset)
    (hy : y < L.threads) (hc : Iface.cta L y = Iface.cta L g) (hld : Iface.IsLd L y)
    (hk : k ≤ (X.tr y).length) (hσ : Frame.stateAt (ctl p L) X y k = some (some σ))
    (hn : Iface.arriveOns L X y k (.kvFull j) ≤ Iface.polls L X g (X.tr g).length (.kvFull j)) :
    time p L y (σ, cnt X y k) + 1 <
      Ld.bound p (3 * Iface.polls L X g (X.tr g).length (.kvFull j) + j.val) := by
  have hnub : ∀ i < k, ∀ e, X.get (y, i) = some e → ∀ f, e.kind ≠ .ub f :=
    fun _ _ _ he => noUb_get hub he
  have hpb := Ld.pipeBase_le_bound p (3 * Iface.polls L X g (X.tr g).length (.kvFull j) + j.val)
  rcases σ with s | ⟨i, dd⟩
  · have := startTime_le hσ
    show startTime s + 1 < _
    simp only [pipeBase, primeBase, scanBase] at hpb
    omega
  obtain ⟨b, rfl⟩ := ld_role hp hX hy hld hσ
  obtain ⟨hcnt, hcase⟩ := ld_kv_table hp hX hy hk hσ hnub
  have hle : Iface.kvPackets L X y k ≤
      3 * Iface.polls L X g (X.tr g).length (.kvFull j) + j.val := by
    rw [hcnt j] at hn
    have := j.isLt
    unfold TraceLoader.cnt at hn
    omega
  rcases hcase with h | h | h | h
  · exact lt_of_lt_of_le (H.first hy hk hσ h) hpb
  · have := H.tile hub hg hm hpd hpoll hy hc hk hσ (.inl h); omega
  · have := H.tile hub hg hm hpd hpoll hy hc hk hσ (.inr h); omega
  · exact lt_of_lt_of_le h (Ld.bound_mono p hle)

private theorem kv_maker {y : Nat} {j : Fin 3} (h : (Iface.Mb.kvFull j).Maker L X y) :
    Iface.IsLd L y := by
  rcases h.1 with h | h | h
  · exact h.elim
  · exact h.elim
  · exact h

private theorem arriveOns_le_produced {y : Nat} {b : Iface.Mb} :
    Iface.arriveOns L X y (X.tr y).length b ≤ b.produced L X y := by
  unfold Iface.Mb.produced; omega

/-- **The pairwise lag of K/V-full slot `j`** from the loader-side premises. -/
theorem pairs_kvFull (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (H : LdKvPrem p L X) (j : Fin 3) :
    MbarPairs p L X (.kvFull j) where
  lag := by
    intro g y hub hg hb hpd hpoll hy hc hm _ hlt
    have hld := kv_maker hm
    have hwait := mma_kv_wait hp hX ht hub hb hpd hpoll
    have hn : Iface.arriveOns L X y (X.tr y).length (.kvFull j) ≤
        Iface.polls L X g (X.tr g).length (.kvFull j) := by
      have := arriveOns_le_produced (L := L) (X := X) (y := y) (b := .kvFull j)
      simp only [Iface.Mb.need, Iface.Mb.pollOffset] at hlt
      omega
    refine lt_of_lt_of_le ?_ hwait
    rcases threadTime_cases (p := p) (L := L) (X := X) (g := y) with
      ⟨σ, hσ, htt⟩ | ⟨σ, hσ, -, htt⟩ | htt
    · rw [htt]
      have := ld_kv_lt hp hX hub H hg hb hpd hpoll hy hc hld le_rfl hσ hn
      omega
    · rw [htt]
      have hmono := take_countP_mono (X := X) (y := y)
        (PTX.MbarRing.arriveOnTo ((Iface.Mb.kvFull j).loc L (Iface.cta L y)))
        (Nat.sub_le (X.tr y).length 1)
      exact ld_kv_lt hp hX hub H hg hb hpd hpoll hy hc hld (Nat.sub_le _ _) hσ
        (le_trans hmono hn)
    · rw [htt]
      have := Ld.pipeBase_le_bound p (3 * Iface.polls L X g (X.tr g).length (.kvFull j) + j.val)
      unfold pipeBase at this
      omega
  exit := by
    intro g y jx pc hub hg hb hpd hpoll hy hc hm hex
    have hld := kv_maker hm
    have hnu : ∀ f, (⟨pc, .exit⟩ : Event).kind ≠ .ub f := fun f h => by cases h
    obtain ⟨σ, hσ⟩ := followed hp hX ht hex hnu
    have hjx : jx < (X.tr y).length := (List.getElem?_eq_some_iff.mp hex).1
    rcases σ with s | ⟨i, dd⟩
    · exact (start_not_exit (start_ev hp hX hex hnu hσ) (inl_exit (R := roleCtl p L) hσ)
        rfl).elim
    obtain ⟨b, rfl⟩ := ld_role hp hX hy hld hσ
    obtain ⟨t, ins, o, hat, hinv, hc', hf⟩ := fires hp hX hex hnu hσ
    have hs := TraceLoader.exit_site (Loader.shape hp hinv hat hc' hf) rfl
    have hT := H.tile hub hg hb hpd hpoll hy hc hjx.le hσ (.inr ⟨6, by rw [hs]; rfl⟩)
    have hnub : ∀ i < jx, ∀ e, X.get (y, i) = some e → ∀ f, e.kind ≠ .ub f :=
      fun _ _ _ he => noUb_get hub he
    obtain ⟨hcnt, -⟩ := ld_kv_table hp hX hy hjx.le hσ hnub
    have hmono := take_countP_mono (X := X) (y := y)
      (PTX.MbarRing.arriveOnTo ((Iface.Mb.kvFull j).loc L (Iface.cta L y))) hjx.le
    have h1 : Iface.arriveOns L X y jx (.kvFull j) ≤
        Iface.arriveOns L X y (X.tr y).length (.kvFull j) := hmono
    have h2 := arriveOns_le_produced (L := L) (X := X) (y := y) (b := .kvFull j)
    rw [hcnt j] at h1
    have := j.isLt
    simp only [Iface.Mb.need, Iface.Mb.pollOffset]
    unfold TraceLoader.cnt at h1
    omega

/-- **The lag of K/V-full slot `j`** (`TimeFacts.mbar`) from the loader-side premises. -/
theorem lag_kvFull (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (H : LdKvPrem p L X) (j : Fin 3) :
    ∃ τ total, Iface.MbarLag L (timed p L) X (.kvFull j) τ total :=
  ⟨_, _, mbarLag_pairs hp hX ht (pairs_kvFull hp hX ht H j)⟩

end
end PTX.Kernels.TmlFa4Fwd.Proof.Time

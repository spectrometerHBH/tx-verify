-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Frame

@[expose] public section

/-! # Three-axis sequential phase algebra for unified thread machines

Every thread of a kernel runs on a single generated site machine `C g : SiteMachine mode K A L g`.
Its execution is factored along two orthogonal axes:

1. **Longitudinal (`Phase`, `Phase.seq`)**: sequential phases of a thread's run (e.g. Startup,
   Prologue, MainLoop, Epilogue). Each phase proves `Phase.Traces` from its entry `In` to its
   invariant `Inv` or exit `Out`; phases compose by `Phase.Traces.seq` without leaking internal
   invariants across phase boundaries.
2. **Transverse (`AxisLift`: `Ctrl` → `Addr` → `Val`)**: inside one phase, control counters and
   event ledgers (`Ctrl`), memory footprints and alignments (`Addr`), and floating/real values
   (`Val`) are stratified as separate lifts over the same `At C X g k s` trace predicate. Editing
   `Val` triggers zero rebuilds of `Ctrl`, `Addr`, `Protocol`, or `Progress`. -/

namespace PTX.V5
open PTX

variable {mode : SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch}
  {C : (g : Nat) → SiteMachine mode K A L g}
  {X : Execution} {g : Nat}

/-- Thread `g`'s machine follows the thread and is at state `s` before event `k`. -/
abbrev At (C : (g : Nat) → SiteMachine mode K A L g) (X : Execution) (g k : Nat)
    (s : (C g).D) : Prop :=
  Frame.stateAt C X g k = some (some s)

/-- A phase of thread `g`'s run: entry condition, invariant (indexed by entry position), and exit
condition. -/
structure Phase (C : (g : Nat) → SiteMachine mode K A L g) (g : Nat) where
  In : Nat → (C g).D → Prop
  Inv : Nat → Nat → (C g).D → Prop
  Out : Nat → Nat → (C g).D → Prop

/-- From `In` at a followed state `k0`, every later followed state before an event satisfies `Inv`,
or `Out` held at some followed state between `k0` and `k`. -/
def Phase.Traces (Φ : Phase C g) (X : Execution) : Prop :=
  ∀ k0 s0 k s, At C X g k0 s0 → Φ.In k0 s0 → k0 ≤ k → k < (X.tr g).length → At C X g k s →
    Φ.Inv k0 k s ∨ ∃ j s1, k0 ≤ j ∧ j ≤ k ∧ At C X g j s1 ∧ Φ.Out k0 j s1

/-- Refine `Φ` so its exit is taken at the first position where `Out` holds. -/
def Phase.first (Φ : Phase C g) (X : Execution) : Phase C g where
  In := Φ.In
  Inv := Φ.Inv
  Out k0 j s1 := Φ.Out k0 j s1 ∧ ∀ i si, k0 ≤ i → i < j → At C X g i si → Φ.Inv k0 i si

open Classical in
theorem Phase.Traces.first {Φ : Phase C g} (h : Φ.Traces X) : (Φ.first X).Traces X := by
  intro k0 s0 k s h0 hin hk0 hk hs
  rcases h k0 s0 k s h0 hin hk0 hk hs with hi | hex
  · exact .inl hi
  · have hex' : ∃ j, k0 ≤ j ∧ j ≤ k ∧ ∃ s1, At C X g j s1 ∧ Φ.Out k0 j s1 := by
      obtain ⟨j, s1, h1, h2, h3, h4⟩ := hex
      exact ⟨j, h1, h2, s1, h3, h4⟩
    obtain ⟨h1, h2, s1, h3, h4⟩ := Nat.find_spec hex'
    refine .inr ⟨Nat.find hex', s1, h1, h2, h3, h4, fun i si hi1 hi2 hsi => ?_⟩
    rcases h k0 s0 i si h0 hin hi1 (by omega) hsi with hi | ⟨j', s', h1', h2', h3', h4'⟩
    · exact hi
    · exact absurd (Nat.find_min' hex' ⟨h1', by omega, s', h3', h4'⟩) (by omega)

/-- Sequential composition of two phases. -/
def Phase.seq (Φ Ψ : Phase C g) (X : Execution) : Phase C g where
  In := Φ.In
  Inv k0 k s := Φ.Inv k0 k s ∨
    ∃ j s1, k0 ≤ j ∧ j ≤ k ∧ At C X g j s1 ∧ Φ.Out k0 j s1 ∧ Ψ.In j s1 ∧ Ψ.Inv j k s
  Out k0 k s :=
    ∃ j s1, k0 ≤ j ∧ j ≤ k ∧ At C X g j s1 ∧ Φ.Out k0 j s1 ∧ Ψ.In j s1 ∧ Ψ.Out j k s

theorem Phase.Traces.seq {Φ Ψ : Phase C g} (hΦ : Φ.Traces X) (hΨ : Ψ.Traces X)
    (hlink : ∀ k0 j s1, At C X g j s1 → Φ.Out k0 j s1 → Ψ.In j s1) : (Φ.seq Ψ X).Traces X := by
  intro k0 s0 k s h0 hin hk0 hk hs
  rcases hΦ k0 s0 k s h0 hin hk0 hk hs with hi | ⟨j, s1, h1, h2, h3, h4⟩
  · exact .inl (.inl hi)
  · have hin2 := hlink k0 j s1 h3 h4
    rcases hΨ j s1 k s h3 hin2 h2 hk hs with hi | ⟨j2, s2, h5, h6, h7, h8⟩
    · exact .inl (.inr ⟨j, s1, h1, h2, h3, h4, hin2, hi⟩)
    · exact .inr ⟨j2, s2, by omega, h6, h7, j, s1, h1, h5, h3, h4, hin2, h8⟩

theorem Phase.Traces.mono {Φ Ψ : Phase C g} (h : Φ.Traces X)
    (hin : ∀ k s, At C X g k s → Ψ.In k s → Φ.In k s)
    (hinv : ∀ k0 k s, Φ.Inv k0 k s → Ψ.Inv k0 k s)
    (hout : ∀ k0 j s, At C X g j s → Φ.Out k0 j s → Ψ.Out k0 j s) : Ψ.Traces X := by
  intro k0 s0 k s h0 hi hk0 hk hs
  rcases h k0 s0 k s h0 (hin k0 s0 h0 hi) hk0 hk hs with h1 | ⟨j, s1, h1, h2, h3, h4⟩
  · exact .inl (hinv _ _ _ h1)
  · exact .inr ⟨j, s1, h1, h2, h3, hout _ _ _ h3 h4⟩

theorem at_zero : At C X g 0 (C g).init :=
  Frame.stateAt_zero

theorem Phase.Traces.run {Φ : Phase C g} (h : Φ.Traces X) (hin : Φ.In 0 (C g).init) {k : Nat}
    {s : (C g).D} (hk : k < (X.tr g).length) (hs : At C X g k s) :
    Φ.Inv 0 k s ∨ ∃ j s1, j ≤ k ∧ At C X g j s1 ∧ Φ.Out 0 j s1 := by
  rcases h 0 _ k s at_zero hin (Nat.zero_le _) hk hs with hi | ⟨j, s1, -, h2, h3, h4⟩
  · exact .inl hi
  · exact .inr ⟨j, s1, h2, h3, h4⟩

/-- **Orthogonal axis lift (`Ctrl` → `Addr` / `Val`)**: refine a proved phase `Φ` with an extra
axis invariant `Q` (e.g. footprints or real values) that assumes `Φ.Inv` holds up to `k`, without
modifying or rebuilding `Φ`. -/
def Phase.withAxis (Φ : Phase C g) (QIn : Nat → (C g).D → Prop)
    (Q : Nat → Nat → (C g).D → Prop) : Phase C g where
  In k s := Φ.In k s ∧ QIn k s
  Inv k0 k s := Φ.Inv k0 k s ∧ Q k0 k s
  Out k0 k s := Φ.Out k0 k s

theorem Phase.Traces.liftAxis {Φ : Phase C g} {QIn : Nat → (C g).D → Prop}
    {Q : Nat → Nat → (C g).D → Prop} (hΦ : Φ.Traces X)
    (hQ : ∀ k0 s0 k s, At C X g k0 s0 → Φ.In k0 s0 → QIn k0 s0 → k0 ≤ k →
      k < (X.tr g).length → At C X g k s → Φ.Inv k0 k s →
      (∀ i si, k0 ≤ i → i < k → At C X g i si → Φ.Inv k0 i si) → Q k0 k s) :
    (Φ.withAxis QIn Q).Traces X := by
  intro k0 s0 k s h0 ⟨hin, hqin⟩ hk0 hk hs
  rcases hΦ.first k0 s0 k s h0 hin hk0 hk hs with hi | ⟨j, s1, h1, h2, h3, h4, _⟩
  · by_cases hex : ∃ j s1, k0 ≤ j ∧ j ≤ k ∧ At C X g j s1 ∧ Φ.Out k0 j s1
    · exact .inr hex
    · refine .inl ⟨hi, hQ k0 s0 k s h0 hin hqin hk0 hk hs hi fun i si hi1 hi2 hsi => ?_⟩
      rcases hΦ k0 s0 i si h0 hin hi1 (by omega) hsi with hii | ⟨j, s1, hj1, hj2, hj3, hj4⟩
      · exact hii
      · exact absurd ⟨j, s1, hj1, by omega, hj3, hj4⟩ hex
  · exact .inr ⟨j, s1, h1, h2, h3, h4⟩

/-- **None of the first `k` events of thread `g` is undefined behaviour.** -/
def NoUb (X : Execution) (g k : Nat) : Prop :=
  ∀ i < k, ∀ pc f, X.get (g, i) ≠ some ⟨pc, .ub f⟩

theorem NoUb.mono {j k : Nat} (h : NoUb X g k) (hjk : j ≤ k) : NoUb X g j :=
  fun i hi => h i (by omega)

/-- An undefined-behaviour event is a thread's last: none precedes a position that an event
follows. -/
theorem noUb_of_lt {mem0 : Mem0} (hX : Consistent L K A mem0 X) {k : Nat}
    (hk : k < (X.tr g).length) : NoUb X g k := by
  intro i hi pc f he
  obtain ⟨e', he'⟩ : ∃ e', (X.tr g)[k]? = some e' := ⟨_, List.getElem?_eq_getElem hk⟩
  obtain ⟨o, hr⟩ := hX.thr g (Frame.lt_of_get hX he')
  have hlast := run_end_last hr he (.inl ⟨f, rfl⟩)
  omega

/-- An execution without undefined behaviour has none before any position. -/
theorem noUb_of_not_hasUb (h : ¬ HasUb X) (k : Nat) : NoUb X g k :=
  fun i _ pc f he => h ⟨(g, i), pc, f, he⟩

/-- **The theorem of a phase at every followed state**, the one after the thread's last event
included: from the entry condition at a followed state at `k0`, every later followed state
satisfies the invariant, or the exit condition held at a followed state between the entry and
it. -/
def Phase.Runs (Φ : Phase C g) (X : Execution) : Prop :=
  ∀ k0 s0 k s, At C X g k0 s0 → Φ.In k0 s0 → k0 ≤ k → k ≤ (X.tr g).length → At C X g k s →
    Φ.Inv k0 k s ∨ ∃ j s1, k0 ≤ j ∧ j ≤ k ∧ At C X g j s1 ∧ Φ.Out k0 j s1

/-- Restrict a phase run to states before an event. -/
theorem Phase.Runs.traces {Φ : Phase C g} (h : Φ.Runs X) : Φ.Traces X :=
  fun k0 s0 k s h0 hin hk0 hk hs => by
    rcases h k0 s0 k s h0 hin hk0 hk.le hs with
      hi | ⟨j, s1, h1, h2, h3, h4⟩
    · exact .inl hi
    · exact .inr ⟨j, s1, h1, h2, h3, h4⟩

/-- **A phase whose invariant is asked only when no undefined-behaviour event precedes the
position**, with a *weak invariant* `W` that holds at every position. Before an event the guard
holds (`noUb_of_lt`); at the state after the thread's last event it says that this event is not
undefined behaviour. -/
def Phase.guard (Φ : Phase C g) (W : Nat → Nat → (C g).D → Prop) (X : Execution) :
    Phase C g where
  In := Φ.In
  Inv k0 k s := W k0 k s ∧ (NoUb X g k → Φ.Inv k0 k s)
  Out := Φ.Out

/-- **From a step lemma for defined events to the theorem of the guarded phase.** If the
entry condition gives the invariant at the entry, from a followed state with the invariant the
successor state along an event that is not undefined behaviour has the invariant or the exit
condition, and along any event it has the weak invariant, then the guarded phase runs. (`hlt`:
no undefined-behaviour event precedes an event; `noUb_of_lt`.) -/
theorem Phase.Runs.of_step_noUb {Φ : Phase C g} {W : Nat → Nat → (C g).D → Prop}
    (hlt : ∀ k, k < (X.tr g).length → NoUb X g k)
    (hentry : ∀ k0 s0, At C X g k0 s0 → Φ.In k0 s0 → Φ.Inv k0 k0 s0)
    (hW : ∀ k0 k s, Φ.Inv k0 k s → W k0 k s)
    (hstep : ∀ k0 k e s s', k0 ≤ k → X.get (g, k) = some e → At C X g k s → Φ.Inv k0 k s →
      (∀ pc f, e ≠ ⟨pc, .ub f⟩) → (C g).next s e = some (some s') →
      Φ.Inv k0 (k + 1) s' ∨ Φ.Out k0 (k + 1) s')
    (hweak : ∀ k0 k e s s', k0 ≤ k → X.get (g, k) = some e → At C X g k s → Φ.Inv k0 k s →
      (C g).next s e = some (some s') → W k0 (k + 1) s') :
    (Φ.guard W X).Runs X := by
  intro k0 s0 k s h0 hin hk0 hk hs
  induction k, hk0 using Nat.le_induction generalizing s with
  | base =>
    obtain rfl : s0 = s := Option.some.inj (Option.some.inj (h0.symm.trans hs))
    exact .inl ⟨hW _ _ _ (hentry k0 s0 h0 hin), fun _ => hentry k0 s0 h0 hin⟩
  | succ k hk0 ih =>
    obtain ⟨e, he⟩ : ∃ e, (X.tr g)[k]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨s1, hs1⟩ := Frame.followed_of_le hs (Nat.le_succ k)
    rcases ih s1 (by omega) hs1 with hI | ⟨j, s2, h1, h2, h3, h4⟩
    · have hI1 := hI.2 (hlt k (by omega))
      have hn : (C g).next s1 e = some (some s) := by
        have h := hs
        rw [At, Frame.stateAt_succ he, hs1] at h
        exact h
      by_cases hub : NoUb X g (k + 1)
      · have hne : ∀ pc f, e ≠ ⟨pc, .ub f⟩ :=
          fun pc f h => hub k (Nat.lt_succ_self k) pc f (h ▸ he)
        rcases hstep k0 k e s1 s hk0 he hs1 hI1 hne hn with h | h
        · exact .inl ⟨hW _ _ _ h, fun _ => h⟩
        · exact .inr ⟨k + 1, s, by omega, le_rfl, hs, h⟩
      · exact .inl ⟨hweak k0 k e s1 s hk0 he hs1 hI1 hn, fun h => absurd h hub⟩
    · exact .inr ⟨j, s2, h1, by omega, h3, h4⟩

/-- **From a step lemma for every event to the theorem of a phase.** -/
theorem Phase.Runs.of_step {Φ : Phase C g}
    (hentry : ∀ k0 s0, At C X g k0 s0 → Φ.In k0 s0 → Φ.Inv k0 k0 s0)
    (hstep : ∀ k0 k e s s', k0 ≤ k → X.get (g, k) = some e → At C X g k s → Φ.Inv k0 k s →
      (C g).next s e = some (some s') → Φ.Inv k0 (k + 1) s' ∨ Φ.Out k0 (k + 1) s') :
    Φ.Runs X := by
  intro k0 s0 k s h0 hin hk0 hk hs
  induction k, hk0 using Nat.le_induction generalizing s with
  | base =>
    obtain rfl : s0 = s := Option.some.inj (Option.some.inj (h0.symm.trans hs))
    exact .inl (hentry k0 s0 h0 hin)
  | succ k hk0 ih =>
    obtain ⟨e, he⟩ : ∃ e, (X.tr g)[k]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨s1, hs1⟩ := Frame.followed_of_le hs (Nat.le_succ k)
    rcases ih s1 (by omega) hs1 with hI | ⟨j, s2, h1, h2, h3, h4⟩
    · have hn : (C g).next s1 e = some (some s) := by
        have h := hs
        rw [At, Frame.stateAt_succ he, hs1] at h
        exact h
      rcases hstep k0 k e s1 s hk0 he hs1 hI hn with h | h
      · exact .inl h
      · exact .inr ⟨k + 1, s, by omega, le_rfl, hs, h⟩
    · exact .inr ⟨j, s2, h1, by omega, h3, h4⟩

open Classical in
/-- A phase leaves through a first exit (`Phase.Traces.first` for `Runs`). -/
theorem Phase.Runs.first {Φ : Phase C g} (h : Φ.Runs X) : (Φ.first X).Runs X := by
  intro k0 s0 k s h0 hin hk0 hk hs
  rcases h k0 s0 k s h0 hin hk0 hk hs with hi | hex
  · exact .inl hi
  · have hex' : ∃ j, k0 ≤ j ∧ j ≤ k ∧ ∃ s1, At C X g j s1 ∧ Φ.Out k0 j s1 := by
      obtain ⟨j, s1, h1, h2, h3, h4⟩ := hex
      exact ⟨j, h1, h2, s1, h3, h4⟩
    obtain ⟨h1, h2, s1, h3, h4⟩ := Nat.find_spec hex'
    refine .inr ⟨Nat.find hex', s1, h1, h2, h3, h4, fun i si hi1 hi2 hsi => ?_⟩
    rcases h k0 s0 i si h0 hin hi1 (by omega) hsi with hi | ⟨j', s', h1', h2', h3', h4'⟩
    · exact hi
    · exact absurd (Nat.find_min' hex' ⟨h1', by omega, s', h3', h4'⟩) (by omega)

/-- Joining two phases (`Phase.Traces.seq` for `Runs`). -/
theorem Phase.Runs.seq {Φ Ψ : Phase C g} (hΦ : Φ.Runs X) (hΨ : Ψ.Runs X)
    (hlink : ∀ k0 j s1, At C X g j s1 → Φ.Out k0 j s1 → Ψ.In j s1) : (Φ.seq Ψ X).Runs X := by
  intro k0 s0 k s h0 hin hk0 hk hs
  rcases hΦ k0 s0 k s h0 hin hk0 hk hs with hi | ⟨j, s1, h1, h2, h3, h4⟩
  · exact .inl (.inl hi)
  · have hin2 := hlink k0 j s1 h3 h4
    rcases hΨ j s1 k s h3 hin2 h2 hk hs with hi | ⟨j2, s2, h5, h6, h7, h8⟩
    · exact .inl (.inr ⟨j, s1, h1, h2, h3, h4, hin2, hi⟩)
    · exact .inr ⟨j2, s2, by omega, h6, h7, j, s1, h1, h5, h3, h4, hin2, h8⟩

/-- The whole run (`Phase.Traces.run` for `Runs`): a chain whose entry condition holds of the
initial state gives, at every followed state, the invariant of the chain with entry index 0 or
an exit of the chain at an earlier position. -/
theorem Phase.Runs.run {Φ : Phase C g} (h : Φ.Runs X) (hin : Φ.In 0 (C g).init)
    {k : Nat} {s : (C g).D} (hk : k ≤ (X.tr g).length) (hs : At C X g k s) :
    Φ.Inv 0 k s ∨ ∃ j s1, j ≤ k ∧ At C X g j s1 ∧ Φ.Out 0 j s1 := by
  rcases h 0 _ k s at_zero hin (Nat.zero_le _) hk hs with hi | ⟨j, s1, -, h2, h3, h4⟩
  · exact .inl hi
  · exact .inr ⟨j, s1, h2, h3, h4⟩

/-- **A phase entered with a history**: the entry condition is the history `H` (a fact about
the entry position and state), and the exit condition keeps it at the entry index, together
with the order of the two positions and that the exit position is in the trace. -/
def Phase.after (Φ : Phase C g) (H : Nat → (C g).D → Prop) (X : Execution) :
    Phase C g where
  In := H
  Inv := Φ.Inv
  Out k0 j s := (∃ s0, At C X g k0 s0 ∧ H k0 s0) ∧ k0 ≤ j ∧ j ≤ (X.tr g).length ∧ Φ.Out k0 j s

/-- A phase that runs also runs when entered with a history that gives its entry condition. -/
theorem Phase.Runs.after {Φ : Phase C g} {H : Nat → (C g).D → Prop}
    (h : Φ.Runs X) (hH : ∀ k s, At C X g k s → H k s → Φ.In k s) : (Φ.after H X).Runs X := by
  intro k0 s0 k s h0 hin hk0 hk hs
  rcases h k0 s0 k s h0 (hH k0 s0 h0 hin) hk0 hk hs with hi | ⟨j, s1, h1, h2, h3, h4⟩
  · exact .inl hi
  · exact .inr ⟨j, s1, h1, h2, h3, ⟨s0, h0, hin⟩, h1, by omega, h4⟩


end PTX.V5

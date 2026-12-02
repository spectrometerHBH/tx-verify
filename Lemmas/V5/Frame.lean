-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Machine
public import Lemmas.Exec.Execution.EventFrameSource
public import Core.Assembly.Correctness

@[expose] public section

/-! # Unified V5 Thread Frame (`PTX.V5.Frame`)

Mirrors `Lemmas/Kernel/Frame.lean` over `C : (g : Nat) → PTX.V5.SiteMachine mode K A L g` with
zero `Lemmas/Flow` imports and uniform support for both `SafetyMode.inline` and
`SafetyMode.deferred`:

* `stateAt C X g k`: the abstract state before thread `g`'s `k`-th event (`some none` when
  unfollowed, `none` after an event into a dead state).
* `Tracked C X`, `tracked_of`, `tracked_of_next`, `stateAt_none_mono`, `stateAt_live`.
* `Pending L X g`, `lt_of_get`, `trace`, `fired`.
* `fired_site_of`, `fired_site_some_of`, `fired_site`, `fired_site_of_noUb`, `event_pc`,
  `event_pc_of_noUb`, `event_state`, `state_of_noUb`, `first_stop`.
* `run_some`, `end_good`, `end_at`, `end_at_or_dead`, `end_dead`.
* `first_stop_any`, `first_stop_event`, `next_none_of_stop`, `noUb_of_first_stop`, `FollowedAt`,
  `noUb_of_followed_sites`, `strict_site`, `stateAt_erase`. -/

namespace PTX.V5.Frame

open PTX PTX.V5 PTX.V5.Core

noncomputable section

variable {mode : SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch}
  (C : (g : Nat) → SiteMachine mode K A L g)

/-- The abstract state of thread `g` before its `k`-th event: `some none` when the machine no
longer follows the thread, `none` after an event into a dead state. -/
def stateAt (X : Execution) (g k : Nat) : Option (Option (C g).D) :=
  (C g).toMachine.after (some (C g).init) ((X.tr g).take k)

/-- Every launched thread is followed by its machine at each of its events: it never reaches
`some none`. -/
def Tracked (X : Execution) : Prop :=
  ∀ g k, g < L.threads → stateAt C X g k ≠ some none

/-- A launched thread that has neither exited nor been canceled. -/
def Pending (L : Launch) (X : Execution) (g : Nat) : Prop :=
  g < L.threads ∧ ¬ ClcCanceled L X g ∧ ∀ pc, (X.tr g).getLast? ≠ some ⟨pc, .exit⟩

variable {C} {X : Execution} {g k : Nat}

theorem stateAt_zero : stateAt C X g 0 = some (some (C g).init) := by
  unfold stateAt
  rw [List.take_zero]
  rfl

theorem stateAt_succ {e : Event} (he : (X.tr g)[k]? = some e) :
    stateAt C X g (k + 1) = (stateAt C X g k).bind fun σ => (C g).toMachine.next σ e := by
  unfold stateAt
  rw [List.take_add_one, he, Option.toList_some]
  exact Core.Machine.after_snoc _ _ _ _

theorem stateAt_end : stateAt C X g (X.tr g).length =
    (C g).toMachine.after (some (C g).init) (X.tr g) := by
  unfold stateAt
  rw [List.take_length]

theorem stateAt_of_le (hk : (X.tr g).length ≤ k) :
    stateAt C X g k = stateAt C X g (X.tr g).length := by
  unfold stateAt
  rw [List.take_of_length_le hk, List.take_length]

/-- A stopped machine stays stopped. -/
theorem stateAt_none_mono (h : stateAt C X g k = none) {n : Nat} (hkn : k ≤ n) :
    stateAt C X g n = none := by
  induction n with
  | zero => rwa [show k = 0 by omega] at h
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hkn with heq | hlt
    · rwa [← heq]
    have ih' := ih (by omega)
    by_cases hn : n < (X.tr g).length
    · obtain ⟨e, he⟩ : ∃ e, (X.tr g)[n]? = some e := ⟨_, List.getElem?_eq_getElem hn⟩
      rw [stateAt_succ he, ih']
      rfl
    · rw [stateAt_of_le (by omega)]
      rwa [stateAt_of_le (by omega)] at ih'

/-- A machine that gave up has given up at every later position. -/
theorem stateAt_giveUp_mono (h : stateAt C X g k = some none) (hkn : k ≤ n) :
    stateAt C X g n = some none := by
  induction n with
  | zero => rwa [show k = 0 by omega] at h
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hkn with heq | hlt
    · rwa [← heq]
    have ih' := ih (by omega)
    by_cases hn : n < (X.tr g).length
    · obtain ⟨e, he⟩ : ∃ e, (X.tr g)[n]? = some e := ⟨_, List.getElem?_eq_getElem hn⟩
      rw [stateAt_succ he, ih']
      rfl
    · rw [stateAt_of_le (by omega)]
      rwa [stateAt_of_le (by omega)] at ih'

/-- **Before a followed state the machine is at a state**: a machine that stopped or gave up
stays so. No tracking hypothesis. -/
theorem followed_of_le {d : (C g).D} (hσ : stateAt C X g n = some (some d))
    (hk : k ≤ n) : ∃ d', stateAt C X g k = some (some d') := by
  cases h : stateAt C X g k with
  | none => rw [stateAt_none_mono h hk] at hσ; cases hσ
  | some σ =>
    cases σ with
    | none => rw [stateAt_giveUp_mono h hk] at hσ; cases hσ
    | some d' => exact ⟨d', rfl⟩

/-- **Tracking from the successors**: a machine whose successor along each event of a launched
thread, from a followed state, is never `some none` follows every thread. -/
theorem tracked_of
    (h : ∀ g k d e, g < L.threads → (X.tr g)[k]? = some e → stateAt C X g k = some (some d) →
      (C g).next d e ≠ some none) : Tracked C X := by
  intro g k hg
  have hall : ∀ k, k ≤ (X.tr g).length → stateAt C X g k ≠ some none := by
    intro k
    induction k with
    | zero => intro _; rw [stateAt_zero]; simp
    | succ k ih =>
      intro hk
      obtain ⟨e, he⟩ : ∃ e, (X.tr g)[k]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [stateAt_succ he]
      cases hs : stateAt C X g k with
      | none => intro h; cases h
      | some σ =>
        cases σ with
        | none => exact absurd hs (ih (by omega))
        | some d =>
          simp only [Option.bind_some]
          exact h g k d e hg he hs
  by_cases hk : k ≤ (X.tr g).length
  · exact hall k hk
  · rw [stateAt_of_le (by omega)]
    exact hall _ le_rfl

/-- A machine that never gives up follows every thread. -/
theorem tracked_of_next (h : ∀ g d e, (C g).next d e ≠ some none) : Tracked C X :=
  tracked_of fun g _ d e _ _ _ => h g d e

/-- Before a state of a machine that follows its thread, the machine is at a state. -/
theorem stateAt_live (ht : Tracked C X) (hg : g < L.threads) {n : Nat} {d : (C g).D}
    (hσ : stateAt C X g n = some (some d)) (hk : k ≤ n) :
    ∃ d', stateAt C X g k = some (some d') := by
  cases h : stateAt C X g k with
  | none => rw [stateAt_none_mono h hk] at hσ; cases hσ
  | some σ =>
    cases σ with
    | none => exact absurd h (ht g k hg)
    | some d' => exact ⟨d', rfl⟩

variable {mem0 : Mem0}

/-- An event belongs to a launched thread. -/
theorem lt_of_get (hX : Consistent L K A mem0 X) {g k : Nat} {e : Event}
    (he : X.get (g, k) = some e) : g < L.threads := by
  have hk := (List.getElem?_eq_some_iff.mp he).1
  by_contra hn
  rw [hX.outside g (by omega)] at hk
  simp at hk

variable (hC : ∀ g < L.threads, (C g).Sound) (hX : Consistent L K A mem0 X)
include hC hX

/-- The run of a launched thread is a run of its machine. -/
theorem trace (hg : g < L.threads) : (C g).toMachine.Trace (some (C g).init) (X.tr g) :=
  (hC g hg).machine.produces (hX.thr g hg)

/-- **Each event fired from the state before it**, or is undefined behaviour after the machine
stopped. -/
theorem fired {e : Event} (he : X.get (g, k) = some e) :
    (∃ σ o, stateAt C X g k = some σ ∧ (C g).toMachine.Fired σ e o) ∨
      (stateAt C X g k = none ∧ ∃ pc f, e = ⟨pc, .ub f⟩) :=
  (trace hC hX (lt_of_get hX he)).fired he

omit hX in
/-- An event fired from a followed state is the event of the instruction at the state's site,
under `mode = .inline ∨ ∀ pc f, e ≠ ⟨pc, .ub f⟩`. -/
theorem fired_site_of {d : (C g).D} {e : Event} {o : Option TState} (hg : g < L.threads)
    (hf : (C g).toMachine.Fired (some d) e o)
    (hSafe : mode = .inline ∨ ∀ pc f, e ≠ ⟨pc, .ub f⟩) :
    ∃ t ins, (C g).AtD d t ∧ (C g).inv d ∧ K.code[(C g).pc d]? = some ins ∧
      Fires ((C g).pc d) (eventTmpl A L g t ins.op) e o :=
  SiteMachine.fired_site (hC g hg) hf hSafe

omit hX in
/-- A continuing event fired from a followed state is unconditionally the site instruction's event
in both `.inline` and `.deferred` modes. -/
theorem fired_site_some_of {d : (C g).D} {e : Event} {u : TState} (hg : g < L.threads)
    (hf : (C g).toMachine.Fired (some d) e (some u)) :
    ∃ t ins, (C g).AtD d t ∧ (C g).inv d ∧ K.code[(C g).pc d]? = some ins ∧
      Fires ((C g).pc d) (eventTmpl A L g t ins.op) e (some u) :=
  SiteMachine.fired_site_some (hC g hg) hf

/-- **An event at a followed state is its site instruction's event**, under
`mode = .inline ∨ ∀ pc f, e ≠ ⟨pc, .ub f⟩`. -/
theorem fired_site {d : (C g).D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : stateAt C X g k = some (some d))
    (hSafe : mode = .inline ∨ ∀ pc f, e ≠ ⟨pc, .ub f⟩) :
    ∃ t ins o, (C g).AtD d t ∧ (C g).inv d ∧ K.code[(C g).pc d]? = some ins ∧
      Fires ((C g).pc d) (eventTmpl A L g t ins.op) e o := by
  have hg := lt_of_get hX he
  obtain ⟨o, hf⟩ := (trace hC hX hg).fired_at he hσ
  obtain ⟨t, ins, h1, h2, h3, h4⟩ := fired_site_of hC hg hf hSafe
  exact ⟨t, ins, o, h1, h2, h3, h4⟩

/-- **An event at a followed state is its site instruction's event**, under
`mode = .inline ∨ ¬ HasUb X`. -/
theorem fired_site_of_noUb {d : (C g).D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : stateAt C X g k = some (some d)) (hSafe : mode = .inline ∨ ¬ HasUb X) :
    ∃ t ins o, (C g).AtD d t ∧ (C g).inv d ∧ K.code[(C g).pc d]? = some ins ∧
      Fires ((C g).pc d) (eventTmpl A L g t ins.op) e o :=
  fired_site hC hX he hσ
    (hSafe.imp id fun hub pc f h => hub ⟨(g, k), pc, f, h ▸ he⟩)

/-- **An event is at its state's program counter**, under
`mode = .inline ∨ ∀ pc f, e ≠ ⟨pc, .ub f⟩`. -/
theorem event_pc {d : (C g).D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : stateAt C X g k = some (some d))
    (hSafe : mode = .inline ∨ ∀ pc f, e ≠ ⟨pc, .ub f⟩) : e.pc = (C g).pc d := by
  obtain ⟨_, _, _, -, -, -, hf⟩ := fired_site hC hX he hσ hSafe
  exact EventFrame.fires_source_pc hf

/-- **An event is at its state's program counter**, under `mode = .inline ∨ ¬ HasUb X`. -/
theorem event_pc_of_noUb {d : (C g).D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : stateAt C X g k = some (some d)) (hSafe : mode = .inline ∨ ¬ HasUb X) :
    e.pc = (C g).pc d :=
  event_pc hC hX he hσ
    (hSafe.imp id fun hub pc f h => hub ⟨(g, k), pc, f, h ▸ he⟩)

/-- **An event that is not undefined behaviour fires from a followed state.** -/
theorem event_state (ht : Tracked C X) {e : Event} (he : X.get (g, k) = some e)
    (hub : ∀ pc f, e ≠ ⟨pc, .ub f⟩) : ∃ d, stateAt C X g k = some (some d) := by
  rcases fired hC hX he with ⟨σ, _, hσ, -⟩ | ⟨-, pc, f, rfl⟩
  · cases σ with
    | none => exact absurd hσ (ht g k (lt_of_get hX he))
    | some d => exact ⟨d, hσ⟩
  · exact absurd rfl (hub pc f)

/-- In an execution without undefined behaviour, every event fires from a followed state. -/
theorem state_of_noUb (ht : Tracked C X) (hub : ¬ HasUb X) {e : Event}
    (he : X.get (g, k) = some e) : ∃ d, stateAt C X g k = some (some d) :=
  event_state hC hX ht he fun pc f h => hub ⟨(g, k), pc, f, h ▸ he⟩

omit hC hX in
/-- **A thread whose machine has stopped by event `k` stopped at an event**: the state before it
is followed and the one after it is not. -/
theorem first_stop (ht : Tracked C X) (hg : g < L.threads) (hk : stateAt C X g k = none) :
    ∃ i d, i < k ∧ stateAt C X g i = some (some d) ∧ stateAt C X g (i + 1) = none := by
  induction k with
  | zero => rw [stateAt_zero] at hk; cases hk
  | succ k ih =>
    cases hs : stateAt C X g k with
    | none =>
      obtain ⟨i, d, hi, h1, h2⟩ := ih hs
      exact ⟨i, d, by omega, h1, h2⟩
    | some σ =>
      cases σ with
      | none => exact absurd hs (ht g k hg)
      | some d => exact ⟨k, d, by omega, hs, hk⟩

omit hC in
/-- **A pending thread of an execution without undefined behaviour has a run that ends in a
state**: its trace ends neither with an exit nor with undefined behaviour. -/
theorem run_some (hub : ¬ HasUb X) (hp : Pending L X g) :
    ∃ t, Run K A L g {} (X.tr g) (some t) := by
  obtain ⟨o, hr⟩ := hX.thr g hp.1
  cases o with
  | some t => exact ⟨t, hr⟩
  | none =>
    obtain ⟨e, he, hk⟩ := run_ended_last hr
    exfalso
    rcases hk with ⟨f, hf⟩ | hx
    · apply hub
      refine ⟨(g, (X.tr g).length - 1), e.pc, f, ?_⟩
      change (X.tr g)[(X.tr g).length - 1]? = _
      rw [← List.getLast?_eq_getElem?, he]
      cases e
      simp only at hf
      rw [hf]
    · apply hp.2.2 e.pc
      rw [he]
      cases e
      simp only at hx
      rw [hx]

omit hX in
/-- **Where a run that has not ended stops** (unconditional for both modes): after local steps,
at a `Good (some d)` state. -/
theorem end_good (hg : g < L.threads) {t : TState} (hr : Run K A L g {} (X.tr g) (some t))
    {d : (C g).D} (hσ : stateAt C X g (X.tr g).length = some (some d)) :
    ∃ t1, Relation.ReflTransGen (Tau K A L g) t t1 ∧ (C g).Good (some d) t1 := by
  rw [stateAt_end] at hσ
  exact SiteMachine.end_good (hC g hg) hr hσ

omit hX in
/-- **Where a run that has not ended stops**: after local steps, at a concrete state of the
machine's last state whose template is its site instruction's event, under
`mode = .inline ∨ ¬ UbEnd K A L g t`. -/
theorem end_at (hg : g < L.threads) {t : TState} (hr : Run K A L g {} (X.tr g) (some t))
    {d : (C g).D} (hσ : stateAt C X g (X.tr g).length = some (some d))
    (hSafe : mode = .inline ∨ ¬ UbEnd K A L g t) :
    ∃ t1 ins, Relation.ReflTransGen (Tau K A L g) t t1 ∧ (C g).AtD d t1 ∧ (C g).inv d ∧
      K.code[(C g).pc d]? = some ins ∧ out K A L g t1 = .ev (eventTmpl A L g t1 ins.op) := by
  rw [stateAt_end] at hσ
  obtain ⟨t1, hl, hat, hinv⟩ := SiteMachine.end_site (hC g hg) hr hσ hSafe
  obtain ⟨ins, hc, hout⟩ := SiteMachine.site_out (hC g hg) hat hinv
  exact ⟨t1, ins, hl, hat, hinv, hc, hout⟩

omit hX in
/-- Unconditional dichotomy for both `.inline` and `.deferred` modes: either local steps reach a
concrete state of `d` at its site instruction, or `t` is dead (`UbEnd`). -/
theorem end_at_or_dead (hg : g < L.threads) {t : TState} (hr : Run K A L g {} (X.tr g) (some t))
    {d : (C g).D} (hσ : stateAt C X g (X.tr g).length = some (some d)) :
    (∃ t1 ins, Relation.ReflTransGen (Tau K A L g) t t1 ∧ (C g).AtD d t1 ∧ (C g).inv d ∧
      K.code[(C g).pc d]? = some ins ∧ out K A L g t1 = .ev (eventTmpl A L g t1 ins.op)) ∨
    UbEnd K A L g t := by
  by_cases hd : UbEnd K A L g t
  · exact .inr hd
  · exact .inl (end_at hC hg hr hσ (.inr hd))

omit hX in
/-- A run that has not ended, along which the machine stopped, ends in a dead state. -/
theorem end_dead (hg : g < L.threads) {t : TState} (hr : Run K A L g {} (X.tr g) (some t))
    (hσ : stateAt C X g (X.tr g).length = none) :
    Core.Machine.Dead (K := K) (A := A) (L := L) (g := g) t := by
  rw [stateAt_end] at hσ
  exact (hC g hg).machine.final_dead hr hσ

end

/-! ## First Stops, UB from Followed Sites, Strict Sites, and Erasure along a Trace -/

noncomputable section

variable {mode : SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch}
  {C : (g : Nat) → SiteMachine mode K A L g} {X : Execution} {g k : Nat}

/-- **A thread whose machine has stopped by event `k`** (dead, `none`, or unfollowed,
`some none`) **stopped at an event before `k`**. Needs no `Tracked` premise. -/
theorem first_stop_any
    (hk : stateAt C X g k = none ∨ stateAt C X g k = some none) :
    ∃ i d, i < k ∧ stateAt C X g i = some (some d) ∧
      (stateAt C X g (i + 1) = none ∨ stateAt C X g (i + 1) = some none) := by
  induction k with
  | zero => rw [stateAt_zero] at hk; simp at hk
  | succ k ih =>
    cases hs : stateAt C X g k with
    | none =>
      obtain ⟨i, d, hi, h1, h2⟩ := ih (.inl hs)
      exact ⟨i, d, by omega, h1, h2⟩
    | some σ =>
      cases σ with
      | none =>
        obtain ⟨i, d, hi, h1, h2⟩ := ih (.inr hs)
        exact ⟨i, d, by omega, h1, h2⟩
      | some d => exact ⟨k, d, by omega, hs, hk⟩

/-- **The event that first loses the site**: every earlier state is followed, and the event's
step stops (`none`) or gives up (`some none`). -/
theorem first_stop_event
    (hk : stateAt C X g k = none ∨ stateAt C X g k = some none) :
    ∃ i < k, ∃ d e, X.get (g, i) = some e ∧ stateAt C X g i = some (some d) ∧
      ((C g).next d e = none ∨ (C g).next d e = some none) ∧
      ∀ j ≤ i, ∃ a, stateAt C X g j = some (some a) := by
  classical
  let bad (n : Nat) := stateAt C X g n = none ∨ stateAt C X g n = some none
  have hex : ∃ n, bad n := ⟨k, hk⟩
  have stop : bad (Nat.find hex) := Nat.find_spec hex
  have hmin : ∀ j < Nat.find hex, ¬ bad j := fun j hj => Nat.find_min hex hj
  have hle : Nat.find hex ≤ k := Nat.find_min' hex hk
  have alive (j : Nat) (hj : j < Nat.find hex) : ∃ d, stateAt C X g j = some (some d) := by
    cases hs : stateAt C X g j with
    | none => exact (hmin j hj (.inl hs)).elim
    | some o =>
      cases o with
      | none => exact (hmin j hj (.inr hs)).elim
      | some d => exact ⟨d, rfl⟩
  generalize hn : Nat.find hex = n at stop hmin hle alive
  cases n with
  | zero =>
    simp only [bad, stateAt_zero, Option.some.injEq, reduceCtorEq, or_self] at stop
  | succ i =>
    obtain ⟨d, hs⟩ := alive i (by omega)
    simp only [bad] at stop
    have hi : i < (X.tr g).length := by
      by_contra! h
      have heq := (stateAt_of_le (C := C) (X := X) (g := g) (k := i + 1) (by omega)).trans
        (stateAt_of_le h).symm
      simp only [heq, hs, Option.some.injEq, reduceCtorEq, or_self] at stop
    have he := List.getElem?_eq_getElem hi
    refine ⟨i, by omega, d, _, he, hs, ?_, fun j hj => alive j (by omega)⟩
    rw [stateAt_succ he, hs] at stop
    exact stop

/-- At the first stop, a step that gives up is excluded once the next state is not unfollowed. -/
theorem next_none_of_stop {d : (C g).D} {e : Event} (he : X.get (g, k) = some e)
    (hd : stateAt C X g k = some (some d))
    (h : (C g).next d e = none ∨ (C g).next d e = some none)
    (kept : stateAt C X g (k + 1) ≠ some none) : (C g).next d e = none := by
  rw [stateAt_succ he, hd] at kept
  exact h.resolve_right kept

/-- **It suffices to exclude UB at followed sites and to show that the first loss of a site ends
the thread** (its event is the exit). -/
theorem noUb_of_first_stop {mem0 : Mem0} {e : Event} (hX : Consistent L K A mem0 X)
    (safe : ∀ i d v, X.get (g, i) = some v → stateAt C X g i = some (some d) →
      ∀ f, v.kind ≠ .ub f)
    (stop : ∀ i d v, X.get (g, i) = some v → stateAt C X g i = some (some d) →
      (∀ j ≤ i, ∃ a, stateAt C X g j = some (some a)) →
      ((C g).next d v = none ∨ (C g).next d v = some none) → v.kind = .exit)
    (he : X.get (g, k) = some e) (f : Fault) : e.kind ≠ .ub f := by
  by_cases alive : ∃ d, stateAt C X g k = some (some d)
  · obtain ⟨d, hd⟩ := alive
    exact safe k d e he hd f
  have lost : stateAt C X g k = none ∨ stateAt C X g k = some none := by
    cases h : stateAt C X g k with
    | none => exact .inl rfl
    | some o =>
      cases o with
      | none => exact .inr rfl
      | some d => exact (alive ⟨d, h⟩).elim
  obtain ⟨i, hik, d, ⟨pc, kd⟩, hi, hd, hn, prefixLive⟩ := first_stop_event lost
  have hx := stop i d _ hi hd prefixLive hn
  change kd = .exit at hx
  subst kd
  obtain ⟨r, hr⟩ := hX.thr g (lt_of_get hX he)
  have hl := run_end_last hr hi (.inr rfl)
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  omega

/-- The machine follows thread `g` before its `k`-th event, at a state that satisfies `J`. -/
def FollowedAt (C : (g : Nat) → SiteMachine mode K A L g) (J : ∀ g, (C g).D → Prop)
    (X : Execution) (g k : Nat) : Prop :=
  stateAt C X g k ≠ some none ∧ ∀ d, stateAt C X g k = some (some d) → J g d

/-- **An invariant that excludes UB at each followed site and permits a stop only at the exit
excludes UB throughout the thread.** -/
theorem noUb_of_followed_sites {mem0 : Mem0} {J : ∀ g, (C g).D → Prop}
    (hX : Consistent L K A mem0 X) (hF : ∀ k, FollowedAt C J X g k)
    (safe : ∀ k d e, X.get (g, k) = some e → stateAt C X g k = some (some d) → J g d →
      ∀ f, e.kind ≠ .ub f)
    (live : ∀ k d e, X.get (g, k) = some e → stateAt C X g k = some (some d) → J g d →
      (∀ f, e.kind ≠ .ub f) → (C g).next d e = none → e.kind = .exit)
    {e : Event} (he : X.get (g, k) = some e) (f : Fault) : e.kind ≠ .ub f := by
  refine noUb_of_first_stop (C := C) hX
    (fun i d v hi hd => safe i d v hi hd ((hF i).2 d hd)) ?_ he f
  intro i d v hi hd _ hn
  have inv := (hF i).2 d hd
  exact live i d v hi hd inv (safe i d v hi hd inv)
    (next_none_of_stop hi hd hn (hF (i + 1)).1)

/-- **An event at a followed state fires from a concrete state of its site** when the step into
the state is strict for its event (`SiteMachine.StepFor`), or, at the first event, from a strict
start. -/
theorem strict_site {mem0 : Mem0} (hC : ∀ g < L.threads, (C g).Sound)
    (hX : Consistent L K A mem0 X) {e : Event} {σ : (C g).D} (he : X.get (g, k) = some e)
    (hσ : stateAt C X g k = some (some σ))
    (hfirst : k = 0 → ∃ t, Relation.ReflTransGen (Tau K A L g) {} t ∧
      (C g).AtD (C g).init t ∧ (C g).inv (C g).init)
    (hprev : ∀ j dj ej, j + 1 = k → (X.tr g)[j]? = some ej →
      stateAt C X g j = some (some dj) → (C g).next dj ej = some (some σ) →
      (C g).StepFor dj ej) :
    ∃ t o ins, (C g).AtD σ t ∧ (C g).inv σ ∧ K.code[(C g).pc σ]? = some ins ∧
      Fires ((C g).pc σ) (eventTmpl A L g t ins.op) e o := by
  have hg := lt_of_get hX he
  obtain ⟨o0, hr⟩ := hX.thr g hg
  have hcore : ∃ t o', (C g).AtD σ t ∧ (C g).inv σ ∧ EStep K A L g t e o' := by
    cases k with
    | zero =>
      rw [stateAt_zero] at hσ
      obtain rfl := Option.some.inj (Option.some.inj hσ)
      have he0 : (X.tr g)[0]? = some e := he
      cases hl : X.tr g with
      | nil => rw [hl] at he0; simp at he0
      | cons a rest =>
        rw [hl] at he0 hr
        simp only [List.getElem?_cons_zero, Option.some.injEq] at he0
        subst he0
        exact SiteMachine.strict_first (hC g hg) (hfirst rfl) hr rfl
    | succ j =>
      have hlen := (List.getElem?_eq_some_iff.mp (show (X.tr g)[j + 1]? = some e from he)).1
      obtain ⟨ej, hej⟩ : ∃ ej, (X.tr g)[j]? = some ej :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [stateAt_succ hej] at hσ
      rcases hs : stateAt C X g j with _ | _ | dj
      · rw [hs] at hσ; cases hσ
      · rw [hs] at hσ; cases hσ
      · rw [hs] at hσ
        have hn : (C g).next dj ej = some (some σ) := hσ
        exact SiteMachine.strict_window (hC g hg) hr (SiteMachine.reach_init (hC g hg)) hej he
          hs hn (hprev j dj ej rfl hej hs hn)
  obtain ⟨t, o', ha, hi, hes⟩ := hcore
  obtain ⟨ins, hc, hf⟩ := SiteMachine.fired_of_atD (hC g hg).steps ha hi hes
  exact ⟨t, o', ins, ha, hi, hc, hf⟩

/-- **Before every event a followed value state erases to the control state** on the same prefix
of the thread's trace. -/
theorem stateAt_erase {mode' : SafetyMode} {C' : (g : Nat) → SiteMachine mode' K A L g}
    {er : ∀ g, (C' g).D → (C g).D} (h : ∀ g, SiteMachine.Erases (C' g) (C g) (er g))
    {s : (C' g).D} (hs : stateAt C' X g k = some (some s)) :
    stateAt C X g k = some (some (er g s)) := by
  unfold stateAt at hs ⊢
  rw [← (h g).init]
  exact (h g).after _ _ hs

end

end PTX.V5.Frame

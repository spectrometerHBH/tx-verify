-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Core.Exec
public import Lemmas.V5.NotEvent
public import Lemmas.Exec.Order.CausalThreadCount

@[expose] public section

/-! # Unified Pure-PCC Site Machine (`SafetyMode`: `inline | deferred`)

Replaces `Lemmas/Flow/Code.lean`, `CodeU.lean`, `EndSite.lean`, `Final.lean`, `Bound.lean`,
`Polls.lean`, `PollRounds.lean`, and `Counted.lean` with a single register-table-free `SiteMachine`
parameterized by `SafetyMode` (`inline` vs `deferred`) and zero `Lemmas/Flow` imports:

* `SiteMachine mode K A L g`: abstract states `D`, `pc`, optional `sub`/`acc`, arbitrary concrete
  predicate `AtD : D → TState → Prop` (no `facts` register table), `guardOk`, `inv`, and `next`.
* `toMachine`, `StepAt`, `Sound`, `site_out`, `fired_site`, `fired_site_some`, `end_good`,
  `end_site`, `promoteInline`, and `Sound.toDeferred`.
* Trace termination helpers (`Ends`, `Run.ended_last`) and rank-based work bounds
  (`Core.Machine.Trace.count_le`, `count_le_resets_at`).
* Unified `Polls` (`okPoll`, `okPolls`, `arrivesOn`, `arrivals`, `PollOn`, `okPollAt`, `pollRound`,
  `PollBefore`, `PollSynced`, `PollRoundsMet`, `PollSynced.of_rounds`).
* Unified ghost-ledger `Counted` (`SiteMachine.counted`, `counted_sound`, `ledger`, `ringUses`).
* Strict steps inside UB-tolerant machines (`StepFor`, `StepForQ`, `strict_window`,
  `strict_first`, `strictQ_from(Pc)`, `strictQ_window(Pc)`, `counted_stepFor(Q)`).
* Value machines over control machines (`Erases`, `Erases.after`, `Erases.counted`, `Over`,
  `Over.DataStep`, `Over.stepAt`, `Over.stepAt_strict`, `Over.sound`). -/

namespace PTX.V5

open PTX PTX.V5.Core

noncomputable section

/-! ## 1. Trace Termination & Rank Bounds on `Core.Machine` -/

/-- An event that ends the thread: undefined behaviour or the exit. -/
def EventEnds (e : Event) : Prop := (∃ f, e.kind = .ub f) ∨ e.kind = .exit

/-- An undefined behaviour or the exit does not continue the thread. -/
theorem fires_end_none {pc : Nat} {m : Tmpl} {e : Event} {o : Option TState}
    (hf : Fires pc m e o) (he : EventEnds e) : o = none := by
  obtain ⟨epc, k⟩ := e
  cases m <;> simp only [Fires] at hf
  all_goals first | exact hf.2 | (rcases he with ⟨f, he⟩ | he <;> simp_all)

/-- An undefined behaviour or the exit is the last event of a run. -/
theorem run_end_last {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {es : List Event} {o : Option TState} (hr : Run K A L g t es o) {j : Nat} {e : Event}
    (he : es[j]? = some e) (hk : EventEnds e) : j + 1 = es.length := by
  induction hr generalizing j with
  | nil => simp at he
  | step _ hs _ ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at he
      subst he
      obtain ⟨m, -, hf⟩ := hs
      cases fires_end_none hf hk
    | succ j =>
      have := ih (by simpa using he)
      simp [this]
  | last _ _ =>
    cases j with
    | zero => rfl
    | succ j => simp at he

/-- An event after which the thread does not continue ends it. -/
theorem fires_none_ends {pc : Nat} {m : Tmpl} {e : Event} (hf : Fires pc m e none) :
    EventEnds e := by
  obtain ⟨epc, k⟩ := e
  cases m <;> simp only [Fires] at hf
  all_goals first
    | (obtain ⟨he, -⟩ := hf; cases he; exact .inr rfl)
    | (obtain ⟨he, -⟩ := hf; cases he; exact .inl ⟨_, rfl⟩)
    | simp_all

/-- A run that has ended finishes with an event that ends the thread. -/
theorem run_ended_last {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {es : List Event} (hr : Run K A L g t es none) :
    ∃ e, es.getLast? = some e ∧ EventEnds e := by
  generalize ho : (none : Option TState) = o at hr
  induction hr with
  | nil => cases ho
  | step _ _ _ ih =>
    obtain ⟨e, he, hk⟩ := ih ho
    refine ⟨e, ?_, hk⟩
    rw [List.getLast?_cons, he]; rfl
  | last _ hs =>
    obtain ⟨m, -, hf⟩ := hs
    exact ⟨_, rfl, fires_none_ends hf⟩

/-- Rank-based work bound on a `Core.Machine.Trace`. -/
theorem trace_count_le {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    {M : Core.Machine K A L g} (rank : M.St → Nat)
    (hdec : ∀ σ σ' e, M.next σ e = some σ' → rank σ' + (if e.counts then 1 else 0) ≤ rank σ)
    {σ : M.St} {es : List Event} (h : M.Trace σ es) :
    es.countP Event.counts ≤ rank σ + 2 := by
  induction h with
  | nil => simp
  | @step σ σ' e es u _ hn _ ih =>
    have hd := hdec σ σ' e hn
    rw [List.countP_cons]
    split_ifs at hd ⊢ <;> omega
  | last => exact List.countP_le_length.trans (by simp)
  | dead _ _ hlen =>
    exact List.countP_le_length.trans (by simp only [List.length_cons]; omega)

/-- Rank-based work bound with resets, indexed by trace position. -/
theorem trace_count_le_resets_at {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    {M : Core.Machine K A L g} (rank : M.St → Nat) (reset : Event → Bool) (budget : Nat)
    {σ : M.St} {es : List Event} (h : M.Trace σ es)
    (hdec : ∀ k e σ1 σ2 u, es[k]? = some e → M.after σ (es.take k) = some σ1 →
      M.after σ (es.take (k + 1)) = some σ2 → M.Fired σ1 e (some u) →
      rank σ2 + (if e.counts then 1 else 0) ≤ rank σ1 + (if reset e then budget else 0)) :
    es.countP Event.counts ≤ rank σ + 2 + budget * es.countP reset := by
  induction h with
  | nil => simp
  | @step σ σ' e es u hfire hn _ ih =>
    have hd := hdec 0 e σ σ' u (by simp) (by simp) (by simp [hn]) hfire
    have ih' := ih fun k e' σ1 σ2 u' hk h1 h2 hf =>
      hdec (k + 1) e' σ1 σ2 u' (by simpa using hk) (by simpa [hn] using h1)
        (by simpa [hn] using h2) hf
    rw [List.countP_cons, List.countP_cons, Nat.mul_add]
    split_ifs at hd ⊢ <;> omega
  | last => exact List.countP_le_length.trans (by simp only [List.length_singleton]; omega)
  | dead _ _ hlen =>
    exact List.countP_le_length.trans (by simp only [List.length_cons]; omega)

/-! ## 2. `SafetyMode` and Register-Table-Free `SiteMachine` -/

/-- Whether a `SiteMachine` rules out undefined behaviour inline during local crossings (`.inline`)
or allows crossings to terminate in UB and discharges UB later at the execution level
(`.deferred`). -/
inductive SafetyMode where
  | inline
  | deferred
  deriving DecidableEq, Repr

/-- A register-table-free site machine for thread `g` of kernel `K`. -/
structure SiteMachine (mode : SafetyMode) (K : Kernel) (A : List Assumption) (L : Launch)
    (g : Nat) where
  D : Type
  init : D
  pc : D → Nat
  sub : D → Nat := fun _ => 0
  acc : D → List Value := fun _ => []
  AtD : D → TState → Prop
  atD_pc : ∀ {d t}, AtD d t → t.pc = pc d
  atD_fault : ∀ {d t}, AtD d t → t.fault = none
  guardOk : D → Option (Nat × Bool) → Prop := fun _ gd => gd = none
  guardOk_sound : ∀ {d t gd}, AtD d t → guardOk d gd → guardHolds t gd = .ok true
  inv : D → Prop
  next : D → Event → Option (Option D)

/-- A concrete thread state whose local steps reach undefined behaviour. -/
abbrev UbEnd (K : Kernel) (A : List Assumption) (L : Launch) (g : Nat) (u : TState) : Prop :=
  Core.Machine.Dead (K := K) (A := A) (L := L) (g := g) u

namespace SiteMachine

variable {mode : SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
  (C : SiteMachine mode K A L g)

/-- Re-tag a `SiteMachine` with another `SafetyMode` (all structural fields are unchanged). -/
@[reducible] def toMode (m' : SafetyMode) : SiteMachine m' K A L g where
  D := C.D
  init := C.init
  pc := C.pc
  sub := C.sub
  acc := C.acc
  AtD := C.AtD
  atD_pc := C.atD_pc
  atD_fault := C.atD_fault
  guardOk := C.guardOk
  guardOk_sound := C.guardOk_sound
  inv := C.inv
  next := C.next

/-- View a `.deferred` machine as an `.inline` machine. -/
@[reducible] def toInline (C : SiteMachine .deferred K A L g) : SiteMachine .inline K A L g :=
  C.toMode .inline

/-- View an `.inline` machine as a `.deferred` machine. -/
@[reducible] def toDeferred (C : SiteMachine .inline K A L g) : SiteMachine .deferred K A L g :=
  C.toMode .deferred

/-- Concrete satisfaction of an abstract state `σ : Option C.D`. In `.deferred` mode, a followed
state `some d` may also be a concrete state about to fire UB. -/
def Good : Option C.D → TState → Prop
  | none, t => Stops K A L g t
  | some d, t =>
    match mode with
    | .inline => C.AtD d t ∧ C.inv d
    | .deferred => (C.AtD d t ∧ C.inv d) ∨ ∃ f, out K A L g t = .ev (.ub f)

/-- Event template of an abstract state `σ` at concrete state `t`. -/
def tmpl : Option C.D → TState → Tmpl
  | none, t => match out K A L g t with
    | .ev m => m
    | .tau _ => .ub .noRule
  | some d, t =>
    match mode with
    | .inline => match K.code[C.pc d]? with
      | some ins => eventTmpl A L g t ins.op
      | none => .ub .pcOutOfRange
    | .deferred => match out K A L g t with
      | .ev m => m
      | .tau _ => .ub .noRule

/-- Underlying `Core.Machine` for trace induction and frame tracking. -/
def toMachine : Core.Machine K A L g where
  St := Option C.D
  init := some C.init
  Good := C.Good
  tmpl := C.tmpl
  next := fun σ e => match σ with
    | none => some none
    | some d => C.next d e

/-- Per-site soundness obligation for abstract state `d`. -/
structure StepAt (d : C.D) : Prop where
  site : C.inv d → ∃ ins, K.code[C.pc d]? = some ins ∧ ins.op.isLocal = false ∧
    C.guardOk d ins.guard
  step : ∀ {t e u} ins, C.AtD d t → C.inv d → K.code[C.pc d]? = some ins →
    Fires (C.pc d) (eventTmpl A L g t ins.op) e (some u) →
    (C.next d e = some none ∨
      ∃ d' t', C.next d e = some (some d') ∧ Relation.ReflTransGen (Tau K A L g) u t' ∧
        C.Good (some d') t') ∨
    (C.next d e = none ∧ Core.Machine.Dead (K := K) (A := A) (L := L) (g := g) u)

/-- Full soundness of a `SiteMachine`. -/
structure Sound : Prop where
  start : ∃ t, Relation.ReflTransGen (Tau K A L g) {} t ∧ C.Good (some C.init) t
  steps : ∀ d, C.StepAt d

variable {C}

theorem good_of_atD {d : C.D} {t : TState} (ha : C.AtD d t) (hi : C.inv d) :
    C.Good (some d) t := by
  cases mode
  · exact ⟨ha, hi⟩
  · exact .inl ⟨ha, hi⟩

/-- From `none` (unfollowed state), the machine stays in `none`. -/
theorem after_none (C : SiteMachine mode K A L g) (es : List Event) :
    C.toMachine.after none es = some none := by
  induction es with
  | nil => rfl
  | cons e es ih => exact ih

/-- At a concrete state satisfying `AtD d t` and `inv d`, `out` is the site instruction's event. -/
theorem site_out_steps (hS : ∀ d, C.StepAt d) {d : C.D} {t : TState}
    (ha : C.AtD d t) (hi : C.inv d) :
    ∃ ins, K.code[C.pc d]? = some ins ∧ out K A L g t = .ev (eventTmpl A L g t ins.op) := by
  obtain ⟨ins, hc, hl, hg⟩ := (hS d).site hi
  have hc' : K.code[t.pc]? = some ins := by rw [C.atD_pc ha]; exact hc
  exact ⟨ins, hc, out_event (C.atD_fault ha) hc' (C.guardOk_sound ha hg) hl⟩

theorem site_out (hC : C.Sound) {d : C.D} {t : TState} (ha : C.AtD d t) (hi : C.inv d) :
    ∃ ins, K.code[C.pc d]? = some ins ∧ out K A L g t = .ev (eventTmpl A L g t ins.op) :=
  site_out_steps hC.steps ha hi

theorem out_eq_steps (hS : ∀ d, C.StepAt d) {σ : Option C.D} {t : TState} (h : C.Good σ t) :
    out K A L g t = .ev (C.tmpl σ t) := by
  cases σ with
  | none =>
    obtain ⟨m, hm⟩ := h
    simp only [tmpl, hm]
  | some d =>
    cases mode with
    | inline =>
      obtain ⟨ha, hi⟩ := h
      obtain ⟨ins, hc, ho⟩ := site_out_steps hS ha hi
      simp only [tmpl, hc, ho]
    | deferred =>
      rcases h with ⟨ha, hi⟩ | ⟨f, hf⟩
      · obtain ⟨ins, _, ho⟩ := site_out_steps hS ha hi
        simp only [tmpl, ho]
      · simp only [tmpl, hf]

theorem out_eq_of (hC : C.Sound) {σ : Option C.D} {t : TState} (h : C.Good σ t) :
    out K A L g t = .ev (C.tmpl σ t) :=
  out_eq_steps hC.steps h

/-- Step obligation of `C.toMachine`, derived uniformly for both `.inline` and `.deferred`. -/
theorem machine_step (hS : ∀ d, C.StepAt d) {σ : Option C.D} {t : TState} {e : Event}
    {u : TState} (h : C.Good σ t) (hf : Fires t.pc (C.tmpl σ t) e (some u)) :
    (∃ σ', C.toMachine.next σ e = some σ' ∧ C.toMachine.Reach σ' u) ∨
      (C.toMachine.next σ e = none ∧ Core.Machine.Dead (K := K) (A := A) (L := L) (g := g) u) := by
  cases σ with
  | none => exact .inl ⟨none, rfl, fun _ _ hs => hs⟩
  | some d =>
    cases mode with
    | inline =>
      obtain ⟨ha, hi⟩ := h
      obtain ⟨ins, hc, -, -⟩ := (hS d).site hi
      change Fires t.pc (C.tmpl (some d) t) e (some u) at hf
      simp only [tmpl, hc, C.atD_pc ha] at hf
      rcases (hS d).step ins ha hi hc hf with (hn | ⟨d', t', hn, hl, hg⟩) | ⟨hn, hd⟩
      · exact .inl ⟨none, by simp [toMachine, hn], fun _ _ hs => hs⟩
      · exact .inl ⟨some d', by simp [toMachine, hn],
          Core.Machine.reach_of (M := C.toMachine) (fun h => out_eq_steps hS h) hl hg⟩
      · exact .inr ⟨by simp [toMachine, hn], hd⟩
    | deferred =>
      rcases h with ⟨ha, hi⟩ | ⟨f, ho⟩
      · obtain ⟨ins, hc, ho⟩ := site_out_steps hS ha hi
        change Fires t.pc (C.tmpl (some d) t) e (some u) at hf
        simp only [tmpl, ho, C.atD_pc ha] at hf
        rcases (hS d).step ins ha hi hc hf with (hn | ⟨d', t', hn, hl, hg⟩) | ⟨hn, hd⟩
        · exact .inl ⟨none, by simp [toMachine, hn], fun _ _ hs => hs⟩
        · exact .inl ⟨some d', by simp [toMachine, hn],
            Core.Machine.reach_of (M := C.toMachine) (fun h => out_eq_steps hS h) hl hg⟩
        · exact .inr ⟨by simp [toMachine, hn], hd⟩
      · change Fires t.pc (C.tmpl (some d) t) e (some u) at hf
        simp only [tmpl, ho, Fires] at hf
        cases hf.2

theorem Sound.machine (hC : C.Sound) : C.toMachine.Sound where
  start := hC.start
  out_eq := fun h => out_eq_of hC h
  step := fun h hf => machine_step hC.steps h hf

/-- A run from a state whose local steps reach a `Good` state of `σ` is a trace of `C.toMachine`. -/
theorem trace_from_steps (hS : ∀ d, C.StepAt d) {σ : Option C.D} {t u : TState}
    (hl : Relation.ReflTransGen (Tau K A L g) t u) (hg : C.Good σ u) {es : List Event}
    {o : Option TState} (hr : Run K A L g t es o) : C.toMachine.Trace σ es :=
  Core.Machine.trace_from_of (M := C.toMachine) (fun h => out_eq_steps hS h)
    (fun h hf => machine_step hS h hf)
    (Core.Machine.reach_of (M := C.toMachine) (fun h => out_eq_steps hS h) hl hg) hr

/-- An event fired from a followed state `some d` comes from the site instruction at `C.pc d`,
provided either `mode = .inline` or the event is not undefined behaviour. -/
theorem fired_site (hC : C.Sound) {d : C.D} {e : Event} {o : Option TState}
    (hf : C.toMachine.Fired (some d) e o)
    (hSafe : mode = .inline ∨ ∀ pc f, e ≠ ⟨pc, .ub f⟩) :
    ∃ t ins, C.AtD d t ∧ C.inv d ∧ K.code[C.pc d]? = some ins ∧
      Fires (C.pc d) (eventTmpl A L g t ins.op) e o := by
  obtain ⟨t, hgood, hfire⟩ := hf
  cases mode with
  | inline =>
    obtain ⟨ha, hi⟩ := hgood
    obtain ⟨ins, hc, -, -⟩ := (hC.steps d).site hi
    change Fires t.pc (C.tmpl (some d) t) e o at hfire
    simp only [tmpl, hc, C.atD_pc ha] at hfire
    exact ⟨t, ins, ha, hi, hc, hfire⟩
  | deferred =>
    rcases hgood with ⟨ha, hi⟩ | ⟨f, ho⟩
    · obtain ⟨ins, hc, ho⟩ := site_out hC ha hi
      change Fires t.pc (C.tmpl (some d) t) e o at hfire
      simp only [tmpl, ho, C.atD_pc ha] at hfire
      exact ⟨t, ins, ha, hi, hc, hfire⟩
    · change Fires t.pc (C.tmpl (some d) t) e o at hfire
      simp only [tmpl, ho, Fires] at hfire
      obtain ⟨rfl, -⟩ := hfire
      rcases hSafe with h | hub
      · cases h
      · exact absurd rfl (hub t.pc f)

/-- A continuing event (`o = some u`) fired from `some d` is never UB, so `fired_site` holds
unconditionally for both `.inline` and `.deferred` modes. -/
theorem fired_site_some (hC : C.Sound) {d : C.D} {e : Event} {u : TState}
    (hf : C.toMachine.Fired (some d) e (some u)) :
    ∃ t ins, C.AtD d t ∧ C.inv d ∧ K.code[C.pc d]? = some ins ∧
      Fires (C.pc d) (eventTmpl A L g t ins.op) e (some u) := by
  refine fired_site hC hf (.inr fun pc f heq => ?_)
  obtain ⟨t, -, hfire⟩ := hf
  have h1 := fires_end_none hfire (.inl ⟨f, by simp [heq]⟩)
  cases h1

/-- After a run from `t` reaching `some d'`, local steps from `u` reach a `Good (some d')` state. -/
theorem end_good_from (hC : C.Sound) {es : List Event} {t u : TState} {d : C.D}
    (hg : ∃ t', Relation.ReflTransGen (Tau K A L g) t t' ∧ C.Good (some d) t')
    (hr : Run K A L g t es (some u)) {d' : C.D}
    (ha : C.toMachine.after (some d) es = some (some d')) :
    ∃ t', Relation.ReflTransGen (Tau K A L g) u t' ∧ C.Good (some d') t' := by
  generalize ho : some u = o at hr
  induction hr generalizing d with
  | nil t =>
    cases ho
    simp only [Core.Machine.after] at ha
    cases ha
    exact hg
  | step hl he _ ih =>
    obtain ⟨t', ht', hgood⟩ := hg
    have hs' : Stops K A L g t' := ⟨_, out_eq_of hC hgood⟩
    have heq := stop_unique hl ht' (stops_of_estep he) hs'
    subst heq
    obtain ⟨m, hm, hf⟩ := he
    rw [out_eq_of hC hgood] at hm
    cases hm
    cases mode with
    | inline =>
      obtain ⟨hat, hinv⟩ := hgood
      obtain ⟨ins, hc, -, -⟩ := (hC.steps d).site hinv
      change Fires _ (C.tmpl (some d) _) _ _ at hf
      simp only [tmpl, hc, C.atD_pc hat] at hf
      rcases (hC.steps d).step ins hat hinv hc hf with (hn | ⟨d'', t'', hn, hl', hg'⟩) | ⟨hn, -⟩
      · change (C.next d _).bind (fun σ' => C.toMachine.after σ' _) = _ at ha
        rw [hn] at ha
        change C.toMachine.after none _ = _ at ha
        rw [after_none] at ha
        cases ha
      · refine ih ⟨t'', hl', hg'⟩ ?_ ho
        change (C.next d _).bind (fun σ' => C.toMachine.after σ' _) = _ at ha
        rw [hn] at ha
        exact ha
      · change (C.next d _).bind (fun σ' => C.toMachine.after σ' _) = _ at ha
        rw [hn] at ha
        cases ha
    | deferred =>
      rcases hgood with ⟨hat, hinv⟩ | ⟨f, huf⟩
      · obtain ⟨ins, hc, hout⟩ := site_out hC hat hinv
        change Fires _ (C.tmpl (some d) _) _ _ at hf
        simp only [tmpl, hout, C.atD_pc hat] at hf
        rcases (hC.steps d).step ins hat hinv hc hf with (hn | ⟨d'', t'', hn, hl', hg'⟩) | ⟨hn, -⟩
        · change (C.next d _).bind (fun σ' => C.toMachine.after σ' _) = _ at ha
          rw [hn] at ha
          change C.toMachine.after none _ = _ at ha
          rw [after_none] at ha
          cases ha
        · refine ih ⟨t'', hl', hg'⟩ ?_ ho
          change (C.next d _).bind (fun σ' => C.toMachine.after σ' _) = _ at ha
          rw [hn] at ha
          exact ha
        · change (C.next d _).bind (fun σ' => C.toMachine.after σ' _) = _ at ha
          rw [hn] at ha
          cases ha
      · change Fires _ (C.tmpl (some d) _) _ _ at hf
        simp only [tmpl, huf, Fires] at hf
        cases hf.2
  | last => cases ho

/-- After a run from `{}` ending in `some d`, local steps from `u` reach `Good (some d)`. -/
theorem end_good (hC : C.Sound) {es : List Event} {u : TState} {d : C.D}
    (hr : Run K A L g {} es (some u)) (ha : C.toMachine.after (some C.init) es = some (some d)) :
    ∃ t', Relation.ReflTransGen (Tau K A L g) u t' ∧ C.Good (some d) t' :=
  end_good_from hC hC.start hr ha

/-- After a run from `{}` ending in `some d`, local steps from `u` reach a concrete state of `d`
(`AtD d t' ∧ inv d`), provided either `mode = .inline` or `¬ UbEnd K A L g u`. -/
theorem end_site (hC : C.Sound) {es : List Event} {u : TState} {d : C.D}
    (hr : Run K A L g {} es (some u)) (ha : C.toMachine.after (some C.init) es = some (some d))
    (hSafe : mode = .inline ∨ ¬ UbEnd K A L g u) :
    ∃ t', Relation.ReflTransGen (Tau K A L g) u t' ∧ C.AtD d t' ∧ C.inv d := by
  obtain ⟨t', hl, hgood⟩ := end_good hC hr ha
  cases mode with
  | inline => exact ⟨t', hl, hgood⟩
  | deferred =>
    rcases hgood with ⟨hat, hinv⟩ | ⟨f, hf⟩
    · exact ⟨t', hl, hat, hinv⟩
    · rcases hSafe with h | hnoUb
      · cases h
      · exact absurd ⟨t', f, hl, hf⟩ hnoUb

/-- Downgrade an `.inline` `StepAt` to `.deferred`. -/
theorem StepAt.toDeferred {C : SiteMachine .inline K A L g} {d : C.D} (h : C.StepAt d) :
    C.toDeferred.StepAt d where
  site := h.site
  step := by
    intro t e u ins ha hi hc hf
    rcases h.step ins ha hi hc hf with (hn | ⟨d', t', hn, hl, hg⟩) | hd
    · exact .inl (.inl hn)
    · exact .inl (.inr ⟨d', t', hn, hl, .inl hg⟩)
    · exact .inr hd

/-- Downgrade an `.inline` sound machine to `.deferred`. -/
theorem Sound.toDeferred {C : SiteMachine .inline K A L g} (hC : C.Sound) : C.toDeferred.Sound where
  start := by
    obtain ⟨t, hl, hg⟩ := hC.start
    exact ⟨t, hl, .inl hg⟩
  steps := fun d => (hC.steps d).toDeferred

/-- Upgrade a `.deferred` sound machine to `.inline` once UB-freedom of crossings is established. -/
theorem promoteInline {C : SiteMachine .deferred K A L g} (hC : C.Sound)
    (hstart : ¬ UbEnd K A L g {})
    (hnoUb : ∀ d t e u ins, C.AtD d t → C.inv d → K.code[C.pc d]? = some ins →
      Fires (C.pc d) (eventTmpl A L g t ins.op) e (some u) →
      (∃ d', C.next d e = some (some d')) → ¬ UbEnd K A L g u) :
    C.toInline.Sound where
  start := by
    obtain ⟨t, hl, hg⟩ := hC.start
    rcases hg with ⟨ha, hi⟩ | ⟨f, hf⟩
    · exact ⟨t, hl, ha, hi⟩
    · exact absurd ⟨t, f, hl, hf⟩ hstart
  steps := fun d =>
    { site := (hC.steps d).site
      step := fun {t e u} ins ha hi hc hf => by
        rcases (hC.steps d).step ins ha hi hc hf with (hn | ⟨d', t', hn, hl, hg⟩) | hd
        · exact .inl (.inl hn)
        · rcases hg with ⟨ha', hi'⟩ | ⟨f, huf⟩
          · exact .inl (.inr ⟨d', t', hn, hl, ha', hi'⟩)
          · exact absurd ⟨t', f, hl, huf⟩ (hnoUb d t e u ins ha hi hc hf ⟨d', hn⟩)
        · exact .inr hd }

end SiteMachine

/-! ## 3. Polls, Arrivals, and Poll Rounds (`Polls`, `PollOn`, `PollRounds`) -/

section Polls

/-- Whether event `e` is a successful poll on `m`. -/
abbrev okPoll (m : Loc) (e : Event) : Bool := sourceWaitSuccess m e

/-- The successful polls on `m` among the events `es`. -/
def okPolls (m : Loc) (es : List Event) : Nat := es.countP (okPoll m)

theorem okPolls_snoc (m : Loc) (es : List Event) (e : Event) :
    okPolls m (es ++ [e]) = okPolls m es + if okPoll m e then 1 else 0 := by
  simp only [okPolls, List.countP_append, List.countP_singleton]

theorem okPoll_notWait {m : Loc} {e : Event} (h : ∀ l p ok acq sc, e.kind ≠ .wait l p ok acq sc) :
    okPoll m e = false := by
  unfold okPoll sourceWaitSuccess
  split
  · rename_i heq; exact absurd heq (h _ _ _ _ _)
  · rfl

theorem okPoll_wait {m l : Loc} {e : Event} {pc p : Nat} {ok acq : Bool} {sc : MbarScope}
    (he : e = ⟨pc, .wait l p ok acq sc⟩) : okPoll m e = (ok && decide (l = m)) := by
  subst he
  cases ok <;> simp [okPoll, sourceWaitSuccess]

/-- Whether event `e` is an arrival on `m`. -/
abbrev arrivesOn (m : Loc) (e : Event) : Bool := sourceArrive m e

/-- The arrivals on `m` among the events `es`. -/
def arrivals (m : Loc) (es : List Event) : Nat := es.countP (arrivesOn m)

theorem arrivals_snoc (m : Loc) (es : List Event) (e : Event) :
    arrivals m (es ++ [e]) = arrivals m es + if arrivesOn m e then 1 else 0 := by
  simp only [arrivals, List.countP_append, List.countP_singleton]

theorem arrivesOn_arrive {m l : Loc} {e : Event} {pc tx c : Nat} {rel : Bool} {sc : MbarScope}
    (he : e = ⟨pc, .arrive l tx c rel sc⟩) : arrivesOn m e = decide (l = m) := by
  subst he
  rfl

theorem arrivesOn_notArrive {m : Loc} {e : Event}
    (h : ∀ l tx c rel sc, e.kind ≠ .arrive l tx c rel sc) : arrivesOn m e = false := by
  unfold arrivesOn sourceArrive
  split
  · rename_i heq; exact absurd heq (h _ _ _ _ _)
  · rfl

/-- A thread with a successful poll on `m` among its first `k` events has one at some index. -/
theorem exists_okPoll {X : Execution} {g k : Nat} {m : Loc}
    (h : 0 < okPolls m ((X.tr g).take k)) :
    ∃ j pc p acq sc, j < k ∧ X.get (g, j) = some ⟨pc, .wait m p true acq sc⟩ := by
  obtain ⟨e, he, hok⟩ := List.countP_pos_iff.mp h
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  rw [List.length_take] at hj
  have hget : X.get (g, j) = some (X.tr g)[j] := by
    show (X.tr g)[j]? = _
    exact List.getElem?_eq_getElem (by omega)
  rw [List.getElem_take] at hok
  generalize (X.tr g)[j] = ev at hok hget
  obtain ⟨pc, kind⟩ := ev
  cases kind
  case wait target p ok acq sc =>
    cases ok
    · simp [okPoll, sourceWaitSuccess] at hok
    · simp only [okPoll, sourceWaitSuccess, decide_eq_true_eq] at hok
      subst hok
      exact ⟨j, pc, p, acq, sc, by omega, hget⟩
  all_goals simp [okPoll, sourceWaitSuccess] at hok

/-- Any instruction whose `opEventClass` is not `.wait` leaves every poll count unchanged. -/
theorem okPoll_of_notWaitClass {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {op : Op} {pc : Nat} {e : Event} {o : Option TState} {m : Loc}
    (hop : opEventClass op ≠ .wait) (hf : Fires pc (eventTmpl A L g t op) e o) :
    okPoll m e = false := by
  apply okPoll_notWait
  intro l p ok acq sc hk
  have hc := fires_eventClass hf
  rw [hk] at hc
  cases hcls : opEventClass op <;> simp [hcls, EventInClass] at hc hop

/-- Any instruction whose `opEventClass` is not `.arrive` leaves every arrival count unchanged. -/
theorem arrivesOn_of_notArriveClass {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {op : Op} {pc : Nat} {e : Event} {o : Option TState} {m : Loc}
    (hop : opEventClass op ≠ .arrive) (hf : Fires pc (eventTmpl A L g t op) e o) :
    arrivesOn m e = false := by
  apply arrivesOn_notArrive
  intro l tx c rel sc hk
  have hc := fires_eventClass hf
  rw [hk] at hc
  cases hcls : opEventClass op <;> simp [hcls, EventInClass] at hc hop

/-- An event after which the thread stops (an exit or a fault) is not a poll. -/
theorem fires_none_notWait {pc : Nat} {m : Tmpl} {e : Event} (hf : Fires pc m e none) :
    ∀ l p ok acq sc, e.kind ≠ .wait l p ok acq sc := by
  intro l p ok acq sc he
  rcases fires_none_ends hf with ⟨f, h⟩ | h <;> rw [he] at h <;> cases h

/-- A site `d` of `C` polls mbarrier `m` with parity `par` (at `C.pc d`). -/
def PollOn {mode : SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    (C : SiteMachine mode K A L g) (d : C.D) (m : Loc) (par : Nat) : Prop :=
  ∀ e o, C.toMachine.Fired (some d) e o → (mode = .inline ∨ ∀ pc f, e ≠ ⟨pc, .ub f⟩) →
    ∃ ok acq sc, e = ⟨C.pc d, .wait m par ok acq sc⟩

/-- A successful poll at position `pc`. -/
def okPollAt (pc : Nat) : Event → Bool
  | ⟨pc', .wait _ _ true _ _⟩ => pc' == pc
  | _ => false

/-- The round of a poll at position `pc` after the events `es`: the successful polls at `pc`
among them. -/
def pollRound (pc : Nat) (es : List Event) : Nat := es.countP (okPollAt pc)

theorem pollRound_snoc (pc : Nat) (es : List Event) (e : Event) :
    pollRound pc (es ++ [e]) = pollRound pc es + if okPollAt pc e then 1 else 0 := by
  simp only [pollRound, List.countP_append, List.countP_singleton]

/-- Some instruction of the kernel branches to `pc`. -/
def branchTarget (K : Kernel) (pc : Nat) : Bool :=
  K.code.any fun ins => match ins.op with
    | .bra target _ => target == pc
    | .brx _ targets _ => targets.contains pc
    | _ => false

/-- The instruction at `pc` is a `bra.uni` guarded by the predicate that the unguarded
`mbarrier.try_wait` at `pc - 1` writes, and no branch enters `pc`. -/
def pollBranch (K : Kernel) (pc : Nat) : Bool :=
  0 < pc && !branchTarget K pc &&
    match K.code[pc]?, K.code[pc - 1]? with
    | some ⟨some (p, _), .bra _ true⟩, some ⟨none, .mbarWait dst ..⟩ => p == dst
    | _, _ => false

/-- The poll `e` is ordered before the poll `f`: an event `e`'s thread performs after `e`
precedes `f` in the execution-dependency order. -/
def PollBefore (L : Launch) (K : Kernel) (X : Execution) (e f : EvId) : Prop :=
  ∃ a, e.2 < a ∧ DepBefore L K X (e.1, a) f

/-- Two distinct lanes of a warp polling at one position whose next instruction is a poll branch,
different objects or at a branch no assumption selects with `uniPoll`, are ordered. -/
def PollSynced (L : Launch) (K : Kernel) (A : List Assumption) (X : Execution) : Prop :=
  ∀ g h k k' pc m m' p p' ok ok' acq acq' sc sc', g < L.threads → h < L.threads → g ≠ h →
    SameWarp L g h → X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩ →
    X.get (h, k') = some ⟨pc, .wait m' p' ok' acq' sc'⟩ → pollBranch K (pc + 1) = true →
    (m ≠ m' ∨ A.any (·.uniPoll (pc + 1)) = false) →
    PollBefore L K X (g, k) (h, k') ∨ PollBefore L K X (h, k') (g, k)

/-- Two distinct lanes of a warp polling at one position in different rounds are ordered. -/
def PollRounds (L : Launch) (K : Kernel) (A : List Assumption) (X : Execution) : Prop :=
  ∀ g h k k' pc m m' p p' ok ok' acq acq' sc sc', g < L.threads → h < L.threads → g ≠ h →
    SameWarp L g h → X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩ →
    X.get (h, k') = some ⟨pc, .wait m' p' ok' acq' sc'⟩ → pollBranch K (pc + 1) = true →
    (m ≠ m' ∨ A.any (·.uniPoll (pc + 1)) = false) →
    pollRound pc ((X.tr g).take k) < pollRound pc ((X.tr h).take k') →
    PollBefore L K X (g, k) (h, k')

theorem sameWarp_symm {L : Launch} {g h : Nat} (hw : SameWarp L g h) : SameWarp L h g :=
  ⟨⟨hw.1.2.1, hw.1.1, hw.1.2.2.symm⟩, hw.2.symm⟩

/-- `PollSynced` from per-round object/parity uniformity and `PollRounds`. -/
theorem pollSynced_of_rounds {L : Launch} {K : Kernel} {A : List Assumption} {X : Execution}
    {κ : Type} (key : Nat → κ) (R : κ → Nat → Nat → Loc × Nat)
    (hkey : ∀ {g h}, SameWarp L g h → key g = key h)
    (hR : ∀ {g k pc m p ok acq sc}, g < L.threads →
      X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩ →
      R (key g) pc (pollRound pc ((X.tr g).take k)) = (m, p % 2))
    (hsel : ∀ pc, pollBranch K (pc + 1) = true → A.any (·.uniPoll (pc + 1)) = true)
    (hord : PollRounds L K A X) : PollSynced L K A X := by
  intro g h k k' pc m m' p p' ok ok' acq acq' sc sc' hg hh hgh hw he he' hpb hd
  rcases Nat.lt_trichotomy (pollRound pc ((X.tr g).take k)) (pollRound pc ((X.tr h).take k'))
    with hlt | heq | hgt
  · exact .inl (hord _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hg hh hgh hw he he' hpb hd hlt)
  · have h1 := hR hg he
    have h2 := hR hh he'
    rw [heq, hkey hw, h2] at h1
    simp only [Prod.mk.injEq] at h1
    rcases hd with hd | hd
    · exact absurd h1.1.symm hd
    · rw [hsel pc hpb] at hd
      cases hd
  · exact .inr (hord _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hh hg (Ne.symm hgh) (sameWarp_symm hw) he' he hpb
      (hd.imp Ne.symm id) hgt)

end Polls

/-! ## 4. Unified Ghost-Ledger `Counted` over `SiteMachine mode` -/

namespace SiteMachine

variable {mode : SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

/-- The counts after an event: one more for every class of the event. -/
def bump {κ : Type} (cls : κ → Event → Bool) (n : κ → Nat) (e : Event) : κ → Nat :=
  fun c => n c + if cls c e then 1 else 0

/-- The machine `C` augmented with a ghost count of the events of each class `c : κ`. -/
@[reducible] def counted (C : SiteMachine mode K A L g) {κ : Type} (cls : κ → Event → Bool) :
    SiteMachine mode K A L g where
  D := C.D × (κ → Nat)
  init := (C.init, fun _ => 0)
  pc := fun d => C.pc d.1
  sub := fun d => C.sub d.1
  acc := fun d => C.acc d.1
  AtD := fun d t => C.AtD d.1 t
  atD_pc := fun h => C.atD_pc h
  atD_fault := fun h => C.atD_fault h
  guardOk := fun d gd => C.guardOk d.1 gd
  guardOk_sound := fun h hg => C.guardOk_sound h hg
  inv := fun d => C.inv d.1
  next := fun d e => (C.next d.1 e).map (Option.map fun d' => (d', bump cls d.2 e))

variable {C : SiteMachine mode K A L g} {κ : Type} {cls : κ → Event → Bool}

@[simp] theorem counted_pc (d : (C.counted cls).D) : (C.counted cls).pc d = C.pc d.1 := rfl
@[simp] theorem counted_inv (d : (C.counted cls).D) : (C.counted cls).inv d = C.inv d.1 := rfl

theorem counted_next (d : C.D) (n : κ → Nat) (e : Event) :
    (C.counted cls).next (d, n) e = (C.next d e).map (Option.map fun d' => (d', bump cls n e)) :=
  rfl

theorem counted_next_some {d : C.D} {n : κ → Nat} {e : Event} {d' : (C.counted cls).D}
    (h : (C.counted cls).next (d, n) e = some (some d')) :
    C.next d e = some (some d'.1) ∧ d'.2 = bump cls n e := by
  rw [counted_next] at h
  cases hn : C.next d e with
  | none => rw [hn] at h; cases h
  | some σ =>
    cases σ with
    | none => rw [hn] at h; cases h
    | some d₁ =>
      rw [hn] at h
      cases h
      exact ⟨rfl, rfl⟩

theorem counted_next_none_iff {d : C.D} {n : κ → Nat} {e : Event} :
    (C.counted cls).next (d, n) e = some none ↔ C.next d e = some none := by
  rw [counted_next]
  match C.next d e with
  | none => simp
  | some none => simp
  | some (some _) => simp

theorem counted_next_eq_none_iff {d : C.D} {n : κ → Nat} {e : Event} :
    (C.counted cls).next (d, n) e = none ↔ C.next d e = none := by
  rw [counted_next]
  match C.next d e with
  | none => simp
  | some none => simp
  | some (some _) => simp

theorem counted_atD {d : (C.counted cls).D} {t : TState} :
    (C.counted cls).AtD d t ↔ C.AtD d.1 t := Iff.rfl

theorem counted_good {d : C.D} {n : κ → Nat} {t : TState} :
    (C.counted cls).Good (some (d, n)) t ↔ C.Good (some d) t := by
  cases mode <;> rfl

/-- Step obligations of the counted machine are those of `C` (both `.inline` and `.deferred`). -/
theorem counted_steps {d : C.D} (h : C.StepAt d) (n : κ → Nat) : (C.counted cls).StepAt (d, n) where
  site := h.site
  step := by
    intro t e u ins hat hinv hc hf
    rcases h.step ins hat hinv hc hf with (hn | ⟨d', t', hn, hl, hg⟩) | ⟨hn, hd⟩
    · exact .inl (.inl (by rw [counted_next, hn]; rfl))
    · exact .inl (.inr ⟨(d', bump cls n e), t', by rw [counted_next, hn]; rfl, hl,
        (counted_good (cls := cls)).mpr hg⟩)
    · exact .inr ⟨by rw [counted_next, hn]; rfl, hd⟩

/-- The counted machine of a sound machine is sound (both `.inline` and `.deferred`). -/
theorem counted_sound (hC : C.Sound) : (C.counted cls).Sound where
  start := by
    obtain ⟨t, hl, hg⟩ := hC.start
    exact ⟨t, hl, (counted_good (cls := cls)).mpr hg⟩
  steps := fun d => counted_steps (hC.steps d.1) d.2

theorem counted_fired {d : C.D} {n : κ → Nat} {e : Event} {o : Option TState} :
    (C.counted cls).toMachine.Fired (some (d, n)) e o ↔ C.toMachine.Fired (some d) e o := by
  cases mode <;> rfl

/-- The counted machine after a list of events is the machine after it, with the counts of the
list added. -/
theorem counted_after_map (es : List Event) (σ : Option C.D) (n : κ → Nat) :
    (C.counted cls).toMachine.after (σ.map (·, n)) es =
      (C.toMachine.after σ es).map
        (Option.map fun d => (d, fun c => n c + es.countP (cls c))) := by
  induction es generalizing σ n with
  | nil => cases σ <;> rfl
  | cons e es ih =>
    cases σ with
    | none =>
      simp only [Option.map_none]
      rw [after_none, after_none]
      rfl
    | some d =>
      show ((C.counted cls).next (d, n) e).bind _ = ((C.next d e).bind _).map _
      rw [counted_next]
      cases C.next d e with
      | none => rfl
      | some σ' =>
        have := ih σ' (bump cls n e)
        change (C.counted cls).toMachine.after (σ'.map (·, bump cls n e)) es =
          (C.toMachine.after σ' es).map _
        rw [this]
        congr 2
        funext d'
        congr 1
        funext c
        simp only [bump, List.countP_cons]
        omega

/-- A run of a machine is a run of its counted machine. -/
theorem trace_counted {σ : C.toMachine.St} {es : List Event} (h : C.toMachine.Trace σ es)
    (n : κ → Nat) : (C.counted cls).toMachine.Trace (Option.map (·, n) σ) es := by
  induction h generalizing n with
  | nil => exact .nil _
  | @step σ σ' e es u hf hn _ ih =>
    cases σ with
    | none =>
      cases hn
      exact .step hf rfl (ih n)
    | some d =>
      refine .step (σ' := Option.map (·, bump cls n e) σ')
        ((counted_fired (cls := cls)).mpr hf) ?_ (ih _)
      change (C.counted cls).next (d, n) e = _
      rw [counted_next]
      change C.next d e = some σ' at hn
      rw [hn]
      rfl
  | @last σ e hf =>
    cases σ with
    | none => exact .last hf
    | some d => exact .last ((counted_fired (cls := cls)).mpr hf)
  | @dead σ e es u hf hn hl hu =>
    cases σ with
    | none => cases hn
    | some d =>
      refine .dead ((counted_fired (cls := cls)).mpr hf) ?_ hl hu
      change (C.counted cls).next (d, n) e = none
      rw [counted_next]
      change C.next d e = none at hn
      rw [hn]
      rfl

/-- **A ledger invariant**: an invariant `I` of a state and its event counts preserved by every
followed step holds at every state of a run with the counts of the events before it. -/
theorem ledger (I : C.D → (κ → Nat) → Prop) (h0 : I C.init fun _ => 0)
    (hs : ∀ d n e o d', C.toMachine.Fired (some d) e o → C.next d e = some (some d') →
      I d n → I d' (bump cls n e))
    {es : List Event} (ht : C.toMachine.Trace (some C.init) es) {j : Nat} {d : C.D}
    (hj : C.toMachine.after (some C.init) (es.take j) = some (some d)) :
    I d fun c => (es.take j).countP (cls c) := by
  have ht' := trace_counted (cls := cls) ht fun _ => 0
  have hj' := counted_after_map (cls := cls) (es.take j) (some C.init) fun _ => 0
  rw [hj] at hj'
  simp only [Option.map_some, Nat.zero_add] at hj'
  refine ht'.prefix_induction (fun σ _ => ∀ dn, σ = some dn → I dn.1 dn.2)
    (fun dn h => by cases h; exact h0) ?_ j _ hj' _ rfl
  intro σ _ e σ' o ih hf hn dn' hσ'
  subst hσ'
  cases σ with
  | none => cases hn
  | some dn =>
    obtain ⟨hn', h2⟩ := counted_next_some (C := C) (d := dn.1) (n := dn.2) hn
    rw [h2]
    exact hs dn.1 dn.2 e o dn'.1 ((counted_fired (cls := cls)).mp hf) hn' (ih dn rfl)

end SiteMachine

/-! ## 5. Strict Steps (`StepFor`, `StepForQ`) and the Strict Chain

A `.deferred` machine is sound only through final undefined behaviour, but a state may still prove
its step strictly for one event (`StepFor`): the successor is then reached at a concrete state
(`AtD ∧ inv`), not at the UB alternative of `Good`. All statements are uniform in `mode`. -/

namespace SiteMachine

variable {mode : SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
  {C : SiteMachine mode K A L g}

/-- The strict step obligation of one state for one event. -/
def StepFor (C : SiteMachine mode K A L g) (d : C.D) (e : Event) : Prop :=
  ∀ {t u : TState} (ins : Instr), C.AtD d t → C.inv d → K.code[C.pc d]? = some ins →
    Fires (C.pc d) (eventTmpl A L g t ins.op) e (some u) →
    (C.next d e = some none ∨
      ∃ d' t', C.next d e = some (some d') ∧ Relation.ReflTransGen (Tau K A L g) u t' ∧
        C.AtD d' t' ∧ C.inv d') ∨
    (C.next d e = none ∧ Core.Machine.Dead (K := K) (A := A) (L := L) (g := g) u)

/-- Every step obligation of an `.inline` machine is strict. -/
theorem StepAt.stepFor {C : SiteMachine .inline K A L g} {d : C.D} (h : C.StepAt d)
    (e : Event) : C.StepFor d e :=
  fun ins ha hi hc hf => h.step ins ha hi hc hf

/-- A followed state that fires a continuing event is at a concrete state of its site. -/
theorem atD_of_fires {d : C.D} {t u : TState} {e : Event} (h : C.Good (some d) t)
    (he : EStep K A L g t e (some u)) : C.AtD d t ∧ C.inv d := by
  cases mode with
  | inline => exact h
  | deferred =>
    rcases h with h | ⟨f, hf⟩
    · exact h
    · obtain ⟨m, hm, hfire⟩ := he
      rw [hf] at hm
      cases hm
      simp [Fires] at hfire

/-- A followed state that fires an event that is not undefined behaviour is at a concrete state of
its site. -/
theorem atD_of_estep {d : C.D} {t : TState} {e : Event} {o : Option TState}
    (h : C.Good (some d) t) (he : EStep K A L g t e o) (hub : ∀ f, e.kind ≠ .ub f) :
    C.AtD d t ∧ C.inv d := by
  cases mode with
  | inline => exact h
  | deferred =>
    rcases h with h | ⟨f, hf⟩
    · exact h
    · obtain ⟨m, hm, hfire⟩ := he
      rw [hf] at hm
      cases hm
      simp only [Fires] at hfire
      exact absurd (by rw [hfire.1]) (hub f)

theorem stops_of_atD (hS : ∀ d, C.StepAt d) {d : C.D} {t : TState} (ha : C.AtD d t)
    (hi : C.inv d) : Stops K A L g t := by
  obtain ⟨ins, -, ho⟩ := site_out_steps hS ha hi
  exact ⟨_, ho⟩

/-- The event fired at a concrete state of a site is its instruction's event. -/
theorem fired_of_atD (hS : ∀ d, C.StepAt d) {d : C.D} {t : TState} (ha : C.AtD d t)
    (hi : C.inv d) {e : Event} {o : Option TState} (he : EStep K A L g t e o) :
    ∃ ins, K.code[C.pc d]? = some ins ∧ Fires (C.pc d) (eventTmpl A L g t ins.op) e o := by
  obtain ⟨ins, hc, ho⟩ := site_out_steps hS ha hi
  obtain ⟨m, hm, hf⟩ := he
  rw [ho] at hm
  cases hm
  rw [← C.atD_pc ha]
  exact ⟨ins, by rw [C.atD_pc ha]; exact hc, hf⟩

/-- The machine's reach of its first state, from the launch state. -/
theorem reach_init (hC : C.Sound) : C.toMachine.Reach (some C.init) {} := by
  obtain ⟨t, hl, hg⟩ := hC.start
  exact hC.machine.reach_of hl hg

/-- **The strict window**: if the step of the state `dk` before event `k` is strict for it and
reaches `d'`, the state that fires event `k + 1` is a concrete state of `d'`. -/
theorem strict_window (hC : C.Sound) {u : TState} {es : List Event} {o : Option TState}
    (hr : Run K A L g u es o) :
    ∀ {k : Nat} {d dk d' : C.D} {ek e' : Event},
      C.toMachine.Reach (some d) u → es[k]? = some ek → es[k + 1]? = some e' →
      C.toMachine.after (some d) (es.take k) = some (some dk) →
      C.next dk ek = some (some d') → C.StepFor dk ek →
      ∃ t o', C.AtD d' t ∧ C.inv d' ∧ EStep K A L g t e' o' := by
  induction hr with
  | nil t => intro k d dk d' ek e' _ h; simp at h
  | @step t t1 t2 e0 rest o hl he hrest ih =>
    intro k d dk d' ek e' hreach hek he' hafter hnext hfor
    have hg := hreach t1 hl (stops_of_estep he)
    cases k with
    | zero =>
      obtain ⟨ha, hi⟩ := atD_of_fires hg he
      rw [List.take_zero] at hafter
      change some (some _) = some (some _) at hafter
      obtain rfl := Option.some.inj (Option.some.inj hafter)
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hek
      subst hek
      obtain ⟨ins, hc, hf⟩ := fired_of_atD hC.steps ha hi he
      rcases hfor ins ha hi hc hf with (hn | ⟨d'', t', hn, hl', ha', hi'⟩) | ⟨hn, -⟩
      · rw [hnext] at hn; cases hn
      · rw [hnext] at hn
        cases hn
        cases hrest with
        | nil => simp at he'
        | step hl2 he2 _ =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at he'
          subst he'
          obtain rfl := stop_unique hl2 hl' (stops_of_estep he2) (stops_of_atD hC.steps ha' hi')
          exact ⟨_, _, ha', hi', he2⟩
        | last hl2 he2 =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at he'
          subst he'
          obtain rfl := stop_unique hl2 hl' (stops_of_estep he2) (stops_of_atD hC.steps ha' hi')
          exact ⟨_, _, ha', hi', he2⟩
      · rw [hnext] at hn; cases hn
    | succ k =>
      simp only [List.take_succ_cons] at hafter
      change (C.next d e0).bind _ = _ at hafter
      obtain ⟨m, hm, hf⟩ := he
      rw [hC.machine.out_eq hg] at hm
      cases hm
      rcases hC.machine.step hg hf with ⟨σ', hn, hreach'⟩ | ⟨hn, -⟩
      · change C.next d e0 = some σ' at hn
        rw [hn] at hafter
        change C.toMachine.after σ' _ = _ at hafter
        cases σ' with
        | none => rw [after_none] at hafter; cases hafter
        | some d1 =>
          rw [List.getElem?_cons_succ] at hek he'
          exact ih hreach' hek he' hafter hnext hfor
      · change C.next d e0 = none at hn
        rw [hn] at hafter; cases hafter
  | last hl he => intro k d dk d' ek e' _ hek he'; cases k <;> simp at he'

/-- **The first event** fires from a concrete state of the first state, given a strict start. -/
theorem strict_first (hC : C.Sound)
    (hstart : ∃ t, Relation.ReflTransGen (Tau K A L g) {} t ∧ C.AtD C.init t ∧ C.inv C.init)
    {es : List Event} {o : Option TState} (hr : Run K A L g {} es o) {e0 : Event}
    {rest : List Event} (h : es = e0 :: rest) :
    ∃ t o', C.AtD C.init t ∧ C.inv C.init ∧ EStep K A L g t e0 o' := by
  obtain ⟨t0, hl0, ha, hi⟩ := hstart
  subst h
  cases hr with
  | step hl he _ =>
    obtain rfl := stop_unique hl hl0 (stops_of_estep he) (stops_of_atD hC.steps ha hi)
    exact ⟨_, _, ha, hi, he⟩
  | last hl he =>
    obtain rfl := stop_unique hl hl0 (stops_of_estep he) (stops_of_atD hC.steps ha hi)
    exact ⟨_, _, ha, hi, he⟩

/-- The strict step obligation of one state for one event under an invariant `Q` of the concrete
state and a well-formedness condition `Wf` of the event (no `some none` successor). -/
def StepForQ (C : SiteMachine mode K A L g) (Q : TState → Prop) (Wf : Event → Prop) (d : C.D)
    (e : Event) : Prop :=
  ∀ {t u : TState} (ins : Instr), C.AtD d t → C.inv d → K.code[C.pc d]? = some ins → Q t →
    Wf e → Fires (C.pc d) (eventTmpl A L g t ins.op) e (some u) →
    (∃ d' t', C.next d e = some (some d') ∧ Relation.ReflTransGen (Tau K A L g) u t' ∧
        C.AtD d' t' ∧ C.inv d' ∧ Q t') ∨
      (C.next d e = none ∧ Core.Machine.Dead (K := K) (A := A) (L := L) (g := g) u)

/-- A strict step whose landing states satisfy the invariant by themselves. -/
theorem StepFor.toQ {Q : TState → Prop} {Wf : Event → Prop} {d : C.D} {e : Event}
    (h : C.StepFor d e) (hn : C.next d e ≠ some none)
    (hq : ∀ d' t', C.next d e = some (some d') → C.AtD d' t' → C.inv d' → Q t') :
    C.StepForQ Q Wf d e := by
  intro t u ins hat hinv hc _ _ hf
  rcases h ins hat hinv hc hf with (h1 | ⟨d', t', h1, h2, h3, h4⟩) | h5
  · exact absurd h1 hn
  · exact .inl ⟨d', t', h1, h2, h3, h4, hq d' t' h1 h3 h4⟩
  · exact .inr h5

/-- **The strict chain** (with the event's position known to `Ok`): from a concrete state of `d`
satisfying `Q`, the state before every event `n` of the run is a concrete state satisfying `Q`. -/
theorem strictQ_fromPc (hC : C.Sound) {Q : TState → Prop} {Wf : Event → Prop}
    {Ok : C.D → Prop} (hS : ∀ d e, Ok d → C.StepForQ Q Wf d e)
    (hOk : ∀ d e d', Ok d → Wf e → e.pc = C.pc d → C.next d e = some (some d') → Ok d')
    {t : TState} {es : List Event} {o : Option TState} (hr : Run K A L g t es o) :
    ∀ {n : Nat} {d dn : C.D} {e' : Event}, Ok d →
      (∃ t1, Relation.ReflTransGen (Tau K A L g) t t1 ∧ C.AtD d t1 ∧ C.inv d ∧ Q t1) →
      (∀ e ∈ es.take n, Wf e) → C.toMachine.after (some d) (es.take n) = some (some dn) →
      es[n]? = some e' →
      Ok dn ∧ ∃ t1 o', C.AtD dn t1 ∧ C.inv dn ∧ Q t1 ∧ EStep K A L g t1 e' o' := by
  induction hr with
  | nil t => intro n d dn e' _ _ _ _ h; simp at h
  | @step t t1 t2 e0 rest o hl he hrest ih =>
    intro n d dn e' hOkd hland hW hafter hn
    obtain ⟨s1, hl1, ha1, hi1, hq1⟩ := hland
    obtain rfl := stop_unique hl hl1 (stops_of_estep he) (stops_of_atD hC.steps ha1 hi1)
    cases n with
    | zero =>
      rw [List.take_zero] at hafter
      change some (some _) = some (some _) at hafter
      obtain rfl := Option.some.inj (Option.some.inj hafter)
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
      subst hn
      exact ⟨hOkd, _, _, ha1, hi1, hq1, he⟩
    | succ n =>
      simp only [List.take_succ_cons, List.mem_cons, forall_eq_or_imp] at hW hafter
      simp only [List.getElem?_cons_succ] at hn
      obtain ⟨hW0, hW⟩ := hW
      obtain ⟨ins, hc, hf⟩ := fired_of_atD hC.steps ha1 hi1 he
      rcases hS d e0 hOkd ins ha1 hi1 hc hq1 hW0 hf with
        ⟨d1, t', hn1, hl', ha', hi', hq'⟩ | ⟨hn1, -⟩
      · have hafter' : C.toMachine.after (some d1) (rest.take n) = some (some dn) := by
          change (C.next d e0).bind _ = _ at hafter
          rw [hn1] at hafter
          exact hafter
        exact ih (hOk d e0 d1 hOkd hW0 (PTX.Proof.fires_event_pc hf) hn1)
          ⟨t', hl', ha', hi', hq'⟩ hW hafter' hn
      · change (C.next d e0).bind _ = _ at hafter
        rw [hn1] at hafter
        cases hafter
  | @last t t1 e hl he =>
    intro n d dn e' hOkd hland hW hafter hn
    obtain ⟨s1, hl1, ha1, hi1, hq1⟩ := hland
    obtain rfl := stop_unique hl hl1 (stops_of_estep he) (stops_of_atD hC.steps ha1 hi1)
    cases n with
    | zero =>
      rw [List.take_zero] at hafter
      change some (some _) = some (some _) at hafter
      obtain rfl := Option.some.inj (Option.some.inj hafter)
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
      subst hn
      exact ⟨hOkd, _, _, ha1, hi1, hq1, he⟩
    | succ n => simp at hn

/-- **The strict chain** from a concrete state satisfying `Q`. -/
theorem strictQ_from (hC : C.Sound) {Q : TState → Prop} {Wf : Event → Prop} {Ok : C.D → Prop}
    (hS : ∀ d e, Ok d → C.StepForQ Q Wf d e)
    (hOk : ∀ d e d', Ok d → Wf e → C.next d e = some (some d') → Ok d')
    {t : TState} {es : List Event} {o : Option TState} (hr : Run K A L g t es o) :
    ∀ {n : Nat} {d dn : C.D} {e' : Event}, Ok d →
      (∃ t1, Relation.ReflTransGen (Tau K A L g) t t1 ∧ C.AtD d t1 ∧ C.inv d ∧ Q t1) →
      (∀ e ∈ es.take n, Wf e) → C.toMachine.after (some d) (es.take n) = some (some dn) →
      es[n]? = some e' →
      Ok dn ∧ ∃ t1 o', C.AtD dn t1 ∧ C.inv dn ∧ Q t1 ∧ EStep K A L g t1 e' o' :=
  strictQ_fromPc hC hS (fun d e d' h1 h2 _ h3 => hOk d e d' h1 h2 h3) hr

/-- **The strict chain after a UB-tolerant prefix** (with the event's position known to `Ok`).
The machine follows the run from `u` to the state `dk0` before event `k0`, where `Q` holds by the
state alone (`hQ0`); from there the steps are strict up to event `k0 + m + 1`. -/
theorem strictQ_windowPc (hC : C.Sound) {Q : TState → Prop} {Wf : Event → Prop}
    {Ok : C.D → Prop} (hS : ∀ d e, Ok d → C.StepForQ Q Wf d e)
    (hOk : ∀ d e d', Ok d → Wf e → e.pc = C.pc d → C.next d e = some (some d') → Ok d')
    {u : TState} {es : List Event} {o : Option TState} (hr : Run K A L g u es o) :
    ∀ {k0 m : Nat} {d dk0 dn : C.D} {e' : Event}, C.toMachine.Reach (some d) u →
      C.toMachine.after (some d) (es.take k0) = some (some dk0) → Ok dk0 →
      (∀ t, C.AtD dk0 t → C.inv dk0 → Q t) → (∀ e ∈ (es.drop k0).take (m + 1), Wf e) →
      C.toMachine.after (some dk0) ((es.drop k0).take (m + 1)) = some (some dn) →
      es[k0 + (m + 1)]? = some e' →
      Ok dn ∧ ∃ t1 o', C.AtD dn t1 ∧ C.inv dn ∧ Q t1 ∧ EStep K A L g t1 e' o' := by
  induction hr with
  | nil t => intro k0 m d dk0 dn e' _ _ _ _ _ _ h; simp at h
  | @step t t1 t2 e0 rest o hl he hrest ih =>
    intro k0 m d dk0 dn e' hreach hafter hOkd hQ0 hW hafter2 hn
    have hg := hreach t1 hl (stops_of_estep he)
    obtain ⟨ha, hi⟩ := atD_of_fires hg he
    cases k0 with
    | zero =>
      rw [List.take_zero] at hafter
      change some (some _) = some (some _) at hafter
      obtain rfl := Option.some.inj (Option.some.inj hafter)
      simp only [List.drop_zero, Nat.zero_add] at hW hafter2 hn
      exact strictQ_fromPc hC hS hOk (Run.step hl he hrest) hOkd ⟨t1, hl, ha, hi, hQ0 t1 ha hi⟩
        hW hafter2 hn
    | succ k =>
      simp only [List.take_succ_cons] at hafter
      change (C.next d e0).bind _ = _ at hafter
      obtain ⟨mm, hm, hf⟩ := he
      rw [hC.machine.out_eq hg] at hm
      cases hm
      rcases hC.machine.step hg hf with ⟨σ', hn', hreach'⟩ | ⟨hn', -⟩
      · change C.next d e0 = some σ' at hn'
        rw [hn'] at hafter
        change C.toMachine.after σ' _ = _ at hafter
        cases σ' with
        | none => rw [after_none] at hafter; cases hafter
        | some d1 =>
          simp only [List.drop_succ_cons] at hW hafter2
          rw [Nat.succ_add] at hn
          simp only [List.getElem?_cons_succ] at hn
          exact ih hreach' hafter hOkd hQ0 hW hafter2 hn
      · change C.next d e0 = none at hn'
        rw [hn'] at hafter; cases hafter
  | @last t t1 e hl he =>
    intro k0 m d dk0 dn e' hreach hafter hOkd hQ0 hW hafter2 hn
    cases k0 with
    | zero => simp at hn
    | succ k => rw [Nat.succ_add] at hn; simp at hn

/-- **The strict chain after a UB-tolerant prefix.** -/
theorem strictQ_window (hC : C.Sound) {Q : TState → Prop} {Wf : Event → Prop} {Ok : C.D → Prop}
    (hS : ∀ d e, Ok d → C.StepForQ Q Wf d e)
    (hOk : ∀ d e d', Ok d → Wf e → C.next d e = some (some d') → Ok d')
    {u : TState} {es : List Event} {o : Option TState} (hr : Run K A L g u es o) :
    ∀ {k0 m : Nat} {d dk0 dn : C.D} {e' : Event}, C.toMachine.Reach (some d) u →
      C.toMachine.after (some d) (es.take k0) = some (some dk0) → Ok dk0 →
      (∀ t, C.AtD dk0 t → C.inv dk0 → Q t) → (∀ e ∈ (es.drop k0).take (m + 1), Wf e) →
      C.toMachine.after (some dk0) ((es.drop k0).take (m + 1)) = some (some dn) →
      es[k0 + (m + 1)]? = some e' →
      Ok dn ∧ ∃ t1 o', C.AtD dn t1 ∧ C.inv dn ∧ Q t1 ∧ EStep K A L g t1 e' o' :=
  strictQ_windowPc hC hS (fun d e d' h1 h2 _ h3 => hOk d e d' h1 h2 h3) hr

variable {κ : Type} {cls : κ → Event → Bool}

/-- The ledger keeps a strict step. -/
theorem counted_stepFor {d : C.D} {e : Event} (h : C.StepFor d e) (n : κ → Nat) :
    (C.counted cls).StepFor (d, n) e := by
  intro t u ins hat hinv hc hf
  rcases h ins hat hinv hc hf with (hn | ⟨d', t', hn, hl, ha, hi⟩) | ⟨hn, hd⟩
  · exact .inl (.inl (by rw [counted_next, hn]; rfl))
  · exact .inl (.inr ⟨(d', bump cls n e), t', by rw [counted_next, hn]; rfl, hl, ha, hi⟩)
  · exact .inr ⟨by rw [counted_next, hn]; rfl, hd⟩

/-- The ledger keeps a strict step under an invariant. -/
theorem counted_stepForQ {Q : TState → Prop} {Wf : Event → Prop} {d : C.D} {e : Event}
    (h : C.StepForQ Q Wf d e) (n : κ → Nat) : (C.counted cls).StepForQ Q Wf (d, n) e := by
  intro t u ins hat hinv hc hq hw hf
  rcases h ins hat hinv hc hq hw hf with ⟨d', t', hn, hl, hg, hi, hq'⟩ | ⟨hn, hd⟩
  · exact .inl ⟨(d', bump cls n e), t', by rw [counted_next, hn]; rfl, hl, hg, hi, hq'⟩
  · exact .inr ⟨by rw [counted_next, hn]; rfl, hd⟩

end SiteMachine

/-! ## 6. Value Machines over Control Machines (`Erases`, `Over`, `Over.DataStep`)

A value (data) machine `C'` follows a thread as a control machine `C` does, with more in its
states. `Erases C' C er`: the erasure maps the first state to the first state and every followed
step of `C'` to a step of `C` (`C'` may stop following, `some none`, where `C` goes on).
`Over C' C er DataAt`: moreover `C'`'s sites, invariants and guards are `C`'s, its concrete states
are `C`'s plus the data predicate `DataAt`, and it is dead only where `C` is. Then `C'` obeys its
step obligations from `C`'s and an incremental data step (`Over.stepAt`). -/

namespace SiteMachine

variable {mode mode' : SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

/-- `C'` erases to `C` by `er`. -/
structure Erases (C' : SiteMachine mode' K A L g) (C : SiteMachine mode K A L g)
    (er : C'.D → C.D) : Prop where
  init : er C'.init = C.init
  next : ∀ {d e d'}, C'.next d e = some (some d') → C.next (er d) e = some (some (er d'))

/-- A machine erases to itself. -/
theorem Erases.rfl' (C : SiteMachine mode K A L g) : Erases C C id := ⟨rfl, fun h => h⟩

/-- Erasures compose. -/
theorem Erases.trans {mode'' : SafetyMode} {C'' : SiteMachine mode'' K A L g}
    {C' : SiteMachine mode' K A L g} {C : SiteMachine mode K A L g} {er' : C''.D → C'.D}
    {er : C'.D → C.D} (h' : Erases C'' C' er') (h : Erases C' C er) :
    Erases C'' C (er ∘ er') :=
  ⟨by simp only [Function.comp, h'.init, h.init], fun hn => h.next (h'.next hn)⟩

/-- Along a list of events, a followed state erases to a followed state. -/
theorem Erases.after {C' : SiteMachine mode' K A L g} {C : SiteMachine mode K A L g}
    {er : C'.D → C.D} (h : Erases C' C er) :
    ∀ (es : List Event) (a : C'.D) {s : C'.D},
      C'.toMachine.after (some a) es = some (some s) →
      C.toMachine.after (some (er a)) es = some (some (er s)) := by
  intro es
  induction es with
  | nil => intro a s hs; cases hs; rfl
  | cons e es ih =>
    intro a s hs
    change (C'.next a e).bind _ = _ at hs
    change (C.next (er a) e).bind _ = _
    rcases hn : C'.next a e with _ | _ | b
    · rw [hn] at hs; cases hs
    · rw [hn] at hs
      change C'.toMachine.after none es = _ at hs
      rw [after_none] at hs
      cases hs
    · rw [hn] at hs
      rw [h.next hn]
      exact ih _ hs

/-- **The ledger keeps erasure.** -/
theorem Erases.counted {C' : SiteMachine mode' K A L g} {C : SiteMachine mode K A L g}
    {er : C'.D → C.D} (h : Erases C' C er) {κ : Type} (cls : κ → Event → Bool) :
    Erases (C'.counted cls) (C.counted cls) (fun d => (er d.1, d.2)) := by
  refine ⟨by simp only [SiteMachine.counted, h.init], fun {d e d'} hn => ?_⟩
  change (C'.next d.1 e).map _ = _ at hn
  change (C.next (er d.1) e).map _ = _
  rcases hp : C'.next d.1 e with _ | _ | b
  · rw [hp] at hn; cases hn
  · rw [hp] at hn; cases hn
  · rw [hp] at hn
    simp only [Option.map_some, Option.some.injEq] at hn
    subst hn
    rw [h.next hp]
    rfl

/-- `C'` lies over `C`: erasure `er`, data predicate `DataAt`. -/
structure Over (C' C : SiteMachine mode K A L g) (er : C'.D → C.D)
    (DataAt : C'.D → TState → Prop) : Prop where
  pc : ∀ d, C'.pc d = C.pc (er d)
  inv : ∀ d, C'.inv d ↔ C.inv (er d)
  atD : ∀ d t, C'.AtD d t ↔ C.AtD (er d) t ∧ DataAt d t
  guard : ∀ d gd, C.guardOk (er d) gd → C'.guardOk d gd
  next : ∀ {d e d'}, C'.next d e = some (some d') → C.next (er d) e = some (some (er d'))
  stop : ∀ {d e}, C'.next d e = none → C.next (er d) e = none

/-- A value machine over a control machine erases to it. -/
theorem Over.erases {C' C : SiteMachine mode K A L g} {er : C'.D → C.D}
    {DataAt : C'.D → TState → Prop} (h : Over C' C er DataAt) (hi : er C'.init = C.init) :
    Erases C' C er :=
  ⟨hi, h.next⟩

/-- **The data step of a value state**: after a followed event, the successor's data predicate at
the first state that performs an event, or a dead thread. -/
def Over.DataStep (C' : SiteMachine mode K A L g) (DataAt : C'.D → TState → Prop) (d : C'.D) :
    Prop :=
  ∀ {t e u d'} ins, C'.AtD d t → C'.inv d → K.code[C'.pc d]? = some ins →
    Fires (C'.pc d) (eventTmpl A L g t ins.op) e (some u) → C'.next d e = some (some d') →
    (∀ t', Relation.ReflTransGen (Tau K A L g) u t' → Stops K A L g t' → DataAt d' t') ∨
      Core.Machine.Dead (K := K) (A := A) (L := L) (g := g) u

/-- The data step with no dead alternative (for `.inline` value machines). -/
def Over.DataStepStrict (C' : SiteMachine mode K A L g) (DataAt : C'.D → TState → Prop)
    (d : C'.D) : Prop :=
  ∀ {t e u d'} ins, C'.AtD d t → C'.inv d → K.code[C'.pc d]? = some ins →
    Fires (C'.pc d) (eventTmpl A L g t ins.op) e (some u) → C'.next d e = some (some d') →
    ∀ t', Relation.ReflTransGen (Tau K A L g) u t' → Stops K A L g t' → DataAt d' t'

/-- The data predicate at one state that performs an event is at every such state after the same
local steps: it is the first (`stop_unique`). -/
theorem Over.DataStep.of_run {u t2 : TState} {P : TState → Prop}
    (h : Relation.ReflTransGen (Tau K A L g) u t2) (hs : Stops K A L g t2) (hP : P t2) :
    ∀ t', Relation.ReflTransGen (Tau K A L g) u t' → Stops K A L g t' → P t' :=
  fun _ h' hs' => stop_unique h h' hs hs' ▸ hP

section OverStep

variable {C' C : SiteMachine mode K A L g} {er : C'.D → C.D} {DataAt : C'.D → TState → Prop}

theorem Over.good (hO : Over C' C er DataAt) {d : C'.D} {t : TState}
    (hg : C.Good (some (er d)) t) (hD : DataAt d t) : C'.Good (some d) t := by
  cases mode with
  | inline => exact ⟨(hO.atD d t).mpr ⟨hg.1, hD⟩, (hO.inv d).mpr hg.2⟩
  | deferred =>
    rcases hg with ⟨ha, hi⟩ | hub
    · exact .inl ⟨(hO.atD d t).mpr ⟨ha, hD⟩, (hO.inv d).mpr hi⟩
    · exact .inr hub

private theorem Over.stepAt_aux (hO : Over C' C er DataAt) (hS : ∀ c, C.StepAt c) {d : C'.D}
    (hD : ∀ {t e u d'} ins, C'.AtD d t → C'.inv d → K.code[C'.pc d]? = some ins →
      Fires (C'.pc d) (eventTmpl A L g t ins.op) e (some u) → C'.next d e = some (some d') →
      (∀ t', Relation.ReflTransGen (Tau K A L g) u t' → Stops K A L g t' → DataAt d' t') ∨
        (mode = .deferred ∧ Core.Machine.Dead (K := K) (A := A) (L := L) (g := g) u)) :
    C'.StepAt d where
  site := by
    intro hi
    obtain ⟨ins, hc, hl, hg⟩ := (hS (er d)).site ((hO.inv d).mp hi)
    exact ⟨ins, by rw [hO.pc]; exact hc, hl, hO.guard d _ hg⟩
  step := by
    intro t e u ins ht hi hc0 hf0
    have htc : C.AtD (er d) t := ((hO.atD d t).mp ht).1
    have hic := (hO.inv d).mp hi
    have hc : K.code[C.pc (er d)]? = some ins := by rw [← hO.pc]; exact hc0
    have hf : Fires (C.pc (er d)) (eventTmpl A L g t ins.op) e (some u) := by
      rw [← hO.pc]; exact hf0
    rcases hn : C'.next d e with _ | _ | d'
    · rcases (hS (er d)).step ins htc hic hc hf with (hx | ⟨_, _, hx, -⟩) | ⟨-, hd⟩
      · rw [hO.stop hn] at hx; cases hx
      · rw [hO.stop hn] at hx; cases hx
      · exact .inr ⟨rfl, hd⟩
    · exact .inl (.inl rfl)
    · have hx := hO.next hn
      rcases (hS (er d)).step ins htc hic hc hf with (hy | ⟨c', t', hy, hl, hg⟩) | ⟨hy, -⟩
      · rw [hx] at hy; cases hy
      · rw [hx] at hy
        cases hy
        rcases hD ins ht hi hc0 hf0 hn with hF2 | ⟨hmode, s, f, hs, hub⟩
        · have hs1 : Stops K A L g t' := ⟨_, out_eq_steps hS hg⟩
          exact .inl (.inr ⟨d', t', rfl, hl, hO.good hg (hF2 t' hl hs1)⟩)
        · subst hmode
          exact .inl (.inr ⟨d', s, rfl, hs, .inr ⟨f, hub⟩⟩)
      · rw [hx] at hy; cases hy

/-- **A `.deferred` value state obeys its obligations** from the control machine's and its data
step. -/
theorem Over.stepAt {C' C : SiteMachine .deferred K A L g} {er : C'.D → C.D}
    {DataAt : C'.D → TState → Prop} (hO : Over C' C er DataAt) (hS : ∀ c, C.StepAt c)
    {d : C'.D} (hD : Over.DataStep C' DataAt d) : C'.StepAt d :=
  hO.stepAt_aux hS fun ins ht hi hc hf hn =>
    (hD ins ht hi hc hf hn).imp id fun hd => ⟨rfl, hd⟩

/-- **A value state obeys its obligations** (any mode) from the control machine's and a strict
data step. -/
theorem Over.stepAt_strict (hO : Over C' C er DataAt) (hS : ∀ c, C.StepAt c) {d : C'.D}
    (hD : Over.DataStepStrict C' DataAt d) : C'.StepAt d :=
  hO.stepAt_aux hS fun ins ht hi hc hf hn => .inl (hD ins ht hi hc hf hn)

/-- **A value machine over a sound control machine is sound**, given a start and data steps. -/
theorem Over.sound {C' C : SiteMachine .deferred K A L g} {er : C'.D → C.D}
    {DataAt : C'.D → TState → Prop} (hO : Over C' C er DataAt) (hC : C.Sound)
    (hstart : ∃ t, Relation.ReflTransGen (Tau K A L g) {} t ∧ C'.Good (some C'.init) t)
    (hD : ∀ d, Over.DataStep C' DataAt d) : C'.Sound :=
  ⟨hstart, fun d => hO.stepAt hC.steps (hD d)⟩

end OverStep

end SiteMachine

/-- The uses of slot `s` of an `S`-slot ring among the first `k` items, item `b` taking slot
`b % S`. -/
def ringUses (S s k : Nat) : Nat := (k + (S - 1 - s)) / S

theorem ringUses_zero {S s : Nat} (h : s < S) : ringUses S s 0 = 0 :=
  Nat.div_eq_of_lt (by omega)

private theorem div_small {S m : Nat} (h : m < 2 * S) :
    m / S = if S ≤ m then 1 else 0 := by
  split
  · exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · exact Nat.div_eq_of_lt (by omega)

private theorem ringUses_qr {S s q r : Nat} (h : s < S) (hr : r < S) :
    ringUses S s (S * q + r) = q + if s < r then 1 else 0 := by
  unfold ringUses
  rw [Nat.add_assoc, Nat.mul_add_div (by omega), div_small (by omega)]
  split <;> split <;> omega

private theorem ringUses_split {S s k : Nat} (h : s < S) :
    ringUses S s k = k / S + if s < k % S then 1 else 0 := by
  conv => lhs; rw [← Nat.div_add_mod k S]
  exact ringUses_qr h (Nat.mod_lt k (by omega))

theorem ringUses_succ {S s : Nat} (h : s < S) (k : Nat) :
    ringUses S s (k + 1) = ringUses S s k + if k % S = s then 1 else 0 := by
  have hm := Nat.mod_lt k (by omega : 0 < S)
  rw [← Nat.div_add_mod k S]
  generalize k / S = q
  generalize k % S = r at hm
  rw [ringUses_qr h hm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hm]
  by_cases hw : r + 1 = S
  · rw [Nat.add_assoc, hw, show S * q + S = S * (q + 1) + 0 by rw [Nat.mul_add]; omega,
      ringUses_qr h (by omega)]
    split_ifs <;> omega
  · rw [Nat.add_assoc, ringUses_qr h (by omega)]
    split_ifs <;> omega

theorem ringUses_here {S s k : Nat} (h : k % S = s) (hs : s < S) : ringUses S s k = k / S := by
  rw [ringUses_split hs]
  simp [h]

end

end PTX.V5

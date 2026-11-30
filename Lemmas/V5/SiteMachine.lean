-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.Flow.Machine
public import Lemmas.Flow.Determinism

@[expose] public section

/-! # Pure-PCC site machine (`V5.SiteMachine`)

Register-table-free replacement for `Flow.Code`: each abstract state `d : D` carries an arbitrary
predicate `AtD d t : Prop` (typically expressed directly via semantic register aliases from
`Proof/Cert/Regs.lean` and discharged by `pcc_run` + `UnrollCheck` + `SiteStep`), with no
`List (Nat × Value)` or `Holds` table. -/

namespace PTX.V5

noncomputable section

open PTX PTX.Flow

/-- Event-producing step equation from `t.fault = none`, code lookup, guard holding, and
non-local op. -/
theorem out_event_at {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {ins : Instr} (hf : t.fault = none) (hc : K.code[t.pc]? = some ins)
    (hg : guardHolds t ins.guard = .ok true) (hl : ins.op.isLocal = false) :
    out K A L g t = .ev (eventTmpl A L g t ins.op) := by
  simp [out, hf, hc, hg, hl]

/-- Abstract site machine parameterized by an arbitrary state predicate `AtD` (no register-fact
tables). -/
structure SiteMachine (K : Kernel) (A : List Assumption) (L : Launch) (g : Nat) where
  D : Type
  init : D
  pc : D → Nat
  sub : D → Nat := fun _ => 0
  acc : D → List Value := fun _ => []
  AtD : D → TState → Prop
  atD_pc : ∀ {d t}, AtD d t → t.pc = pc d
  atD_sub : ∀ {d t}, AtD d t → t.sub = sub d
  atD_acc : ∀ {d t}, AtD d t → t.acc = acc d
  atD_fault : ∀ {d t}, AtD d t → t.fault = none
  inv : D → Prop
  /-- Successor after event `e`: `some none` is a pending fault. -/
  next : D → Event → Option (Option D)

namespace SiteMachine

variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat} (C : SiteMachine K A L g)

def Good : Option C.D → TState → Prop
  | none, t => ∃ m, out K A L g t = .ev m
  | some d, t => C.AtD d t ∧ C.inv d

def tmpl : Option C.D → TState → Tmpl
  | none, t => match out K A L g t with
    | .ev m => m
    | .tau _ => .ub .noRule
  | some d, t => match K.code[C.pc d]? with
    | some ins => eventTmpl A L g t ins.op
    | none => .ub .pcOutOfRange

def toMachine : Machine K A L g where
  St := Option C.D
  init := some C.init
  Good := C.Good
  tmpl := C.tmpl
  next := fun σ e => match σ with
    | none => some none
    | some d => C.next d e

/-- Obligations of one abstract state `d`: at `AtD d t` with `inv d`, the instruction at `pc d` is
a non-local event instruction whose guard holds, and every continuing event reaches a concrete
state of its successor (or a dead state where the machine stops). -/
structure StepAt (d : C.D) : Prop where
  site : ∀ {t}, C.AtD d t → C.inv d → ∃ ins, K.code[C.pc d]? = some ins ∧
    ins.op.isLocal = false ∧ guardHolds t ins.guard = .ok true
  step : ∀ {t e u} ins, C.AtD d t → C.inv d → K.code[C.pc d]? = some ins →
    Fires (C.pc d) (eventTmpl A L g t ins.op) e (some u) →
    (C.next d e = some none ∨
      ∃ d' t', C.next d e = some (some d') ∧ Relation.ReflTransGen (Tau K A L g) u t' ∧
        C.Good (some d') t') ∨
    (C.next d e = none ∧ Machine.Dead (K := K) (A := A) (L := L) (g := g) u)

/-- Obligations of the whole site machine. -/
structure Sound : Prop where
  start : ∃ t, Relation.ReflTransGen (Tau K A L g) {} t ∧ C.AtD C.init t ∧ C.inv C.init
  steps : ∀ d, C.StepAt d

variable {C}

theorem site_out_steps (hS : ∀ d, C.StepAt d) {d : C.D} {t : TState} (h : C.Good (some d) t) :
    out K A L g t = .ev (C.tmpl (some d) t) := by
  obtain ⟨ha, hinv⟩ := h
  obtain ⟨ins, hc, hl, hg⟩ := (hS d).site ha hinv
  have hc' : K.code[t.pc]? = some ins := by rw [C.atD_pc ha]; exact hc
  rw [out_event_at (C.atD_fault ha) hc' hg hl]
  simp only [tmpl, hc]

theorem site_out (hC : C.Sound) {d : C.D} {t : TState} (h : C.Good (some d) t) :
    out K A L g t = .ev (C.tmpl (some d) t) :=
  site_out_steps hC.steps h

theorem out_eq_steps (hS : ∀ d, C.StepAt d) {σ : Option C.D} {t : TState} (h : C.Good σ t) :
    out K A L g t = .ev (C.tmpl σ t) := by
  cases σ with
  | none =>
    obtain ⟨m, hm⟩ := h
    show out K A L g t = .ev (C.tmpl none t)
    simp only [tmpl, hm]
  | some d => exact site_out_steps hS h

theorem out_eq_of (hC : C.Sound) {σ : Option C.D} {t : TState} (h : C.Good σ t) :
    out K A L g t = .ev (C.tmpl σ t) :=
  out_eq_steps hC.steps h

theorem machine_step (hS : ∀ d, C.StepAt d) {σ : Option C.D} {t : TState} {e : Event}
    {u : TState} (h : C.Good σ t) (hf : Fires t.pc (C.tmpl σ t) e (some u)) :
    (∃ σ', C.toMachine.next σ e = some σ' ∧ C.toMachine.Reach σ' u) ∨
      (C.toMachine.next σ e = none ∧ Machine.Dead (K := K) (A := A) (L := L) (g := g) u) := by
  cases σ with
  | none => exact .inl ⟨none, rfl, fun t1 _ hs => hs⟩
  | some d =>
    obtain ⟨ha, hinv⟩ := h
    obtain ⟨ins, hc, -, -⟩ := (hS d).site ha hinv
    change Fires t.pc (C.tmpl (some d) t) e (some u) at hf
    simp only [tmpl, hc, C.atD_pc ha] at hf
    rcases (hS d).step ins ha hinv hc hf with (hn | ⟨d', t', hn, hl, hg⟩) | ⟨hn, hd⟩
    · exact .inl ⟨none, by simp [toMachine, hn], fun t1 _ hs => hs⟩
    · exact .inl ⟨some d', by simp [toMachine, hn],
        Machine.reach_of (M := C.toMachine) (fun h => out_eq_steps hS h) hl hg⟩
    · exact .inr ⟨by simp [toMachine, hn], hd⟩

theorem Sound.machine (hC : C.Sound) : C.toMachine.Sound where
  start := by
    obtain ⟨t, hl, ha, hi⟩ := hC.start
    exact ⟨t, hl, ha, hi⟩
  out_eq := fun h => out_eq_of hC h
  step := fun h hf => machine_step hC.steps h hf

theorem trace_from_steps (hS : ∀ d, C.StepAt d) {σ : Option C.D} {t u : TState}
    (hl : Relation.ReflTransGen (Tau K A L g) t u) (hg : C.Good σ u) {es : List Event}
    {o : Option TState} (hr : Run K A L g t es o) : C.toMachine.Trace σ es :=
  Machine.trace_from_of (M := C.toMachine) (fun h => out_eq_steps hS h)
    (fun h hf => machine_step hS h hf)
    (Machine.reach_of (M := C.toMachine) (fun h => out_eq_steps hS h) hl hg) hr

theorem fired_site (hC : C.Sound) {d : C.D} {e : Event} {o : Option TState}
    (hf : C.toMachine.Fired (some d) e o) :
    ∃ t ins, C.AtD d t ∧ C.inv d ∧ K.code[C.pc d]? = some ins ∧
      Fires (C.pc d) (eventTmpl A L g t ins.op) e o := by
  obtain ⟨t, hg, hf⟩ := hf
  obtain ⟨ins, hc, -, -⟩ := (hC.steps d).site hg.1 hg.2
  change Fires t.pc (C.tmpl (some d) t) e o at hf
  simp only [tmpl, hc, C.atD_pc hg.1] at hf
  exact ⟨t, ins, hg.1, hg.2, hc, hf⟩

theorem after_none (es : List Event) : C.toMachine.after none es = some none := by
  induction es with
  | nil => rfl
  | cons e es ih => exact ih

theorem end_site_from (hC : C.Sound) {es : List Event} {t u : TState} {d : C.D}
    (hg : ∃ t', Relation.ReflTransGen (Tau K A L g) t t' ∧ C.Good (some d) t')
    (hr : Run K A L g t es (some u)) {d' : C.D}
    (ha : C.toMachine.after (some d) es = some (some d')) :
    ∃ t', Relation.ReflTransGen (Tau K A L g) u t' ∧ C.Good (some d') t' := by
  generalize ho : some u = o at hr
  induction hr generalizing d with
  | nil t =>
    cases ho
    simp only [Machine.after] at ha
    cases ha
    exact hg
  | step hl he hrest ih =>
    obtain ⟨t', ht', hgood⟩ := hg
    have hs' : Stops K A L g t' := ⟨_, out_eq_of hC hgood⟩
    have heq := stop_unique hl ht' (stops_of_estep he) hs'
    subst heq
    have hat := hgood.1
    have hinv := hgood.2
    obtain ⟨m, hm, hf⟩ := he
    rw [out_eq_of hC hgood] at hm
    cases hm
    obtain ⟨ins, hc, -, -⟩ := (hC.steps d).site hat hinv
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
  | last => cases ho

theorem end_site (hC : C.Sound) {es : List Event} {u : TState} {d : C.D}
    (hr : Run K A L g {} es (some u)) (ha : C.toMachine.after (some C.init) es = some (some d)) :
    ∃ t', Relation.ReflTransGen (Tau K A L g) u t' ∧ C.Good (some d) t' := by
  obtain ⟨t, hl, hat, hinv⟩ := hC.start
  exact end_site_from hC ⟨t, hl, hat, hinv⟩ hr ha

end SiteMachine
end
end PTX.V5

-- SPDX-License-Identifier: Apache-2.0
module

public import Core.Assembly.Correctness
public import Assumption.IdealReal
public import Lemmas.Execution.EventFrameSource
public import Lemmas.V5.ArithAttr
public import Mathlib.Logic.Relation
public import Mathlib.Data.List.Basic
public import Mathlib.Order.Basic

@[expose] public section

/-! # Self-contained V5 Operational-Semantics Foundation

Consolidates thread determinism, local runs, undefined-behaviour stopping, extensible assumption
dispatch (`PlainNonFloat`, `noSeg_of_pc_not_mem`, `execLocalA_cons_skip`, `step_segmentRule`),
the generic trace-producing abstract machine (`Machine`, `Trace`, `Trace.prefix_induction`), and
per-thread event ordinals (`nthEv`) directly on top of `Core/` with zero `Lemmas.Flow` imports. -/

namespace PTX.V5.Core
open PTX

noncomputable section

/-- Reduce local pointer arithmetic without unfolding the generic pointer dispatcher. -/
@[simp, pcc_arith] theorem offsetPointer_local (w pw : Nat) (generic : Bool) (owner : Nat)
    (off : BitVec 64) (delta : Int) :
    offsetPointer w (.ptr pw generic (.local owner) off) delta =
      if w = pw ∧ (w = 32 ∨ w = 64) then
        if 0 ≤ (off.toNat : Int) + delta ∧ (off.toNat : Int) + delta < 2 ^ 32 then
          .ok (.ptr w generic (.local owner) (BitVec.ofInt 64 ((off.toNat : Int) + delta)))
        else .error .noRule
      else .error .noRule := by
  simp only [offsetPointer, true_and]
  split_ifs <;> rfl

/-- Global addresses represented as integer words use integer arithmetic in `execInt`. -/
@[simp, pcc_arith] theorem offsetPointer_bits (w pw : Nat) (off : BitVec 64) (delta : Int) :
    offsetPointer w (.bits pw off) delta = .error .noRule := rfl

/-! ## 1. Determinism, Stopping, and Event Sourcing -/

section Determinism
variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

theorem tau_det {t t1 t2 : TState} (h1 : Tau K A L g t t1) (h2 : Tau K A L g t t2) :
    t1 = t2 := by
  unfold Tau at h1 h2; rw [h1] at h2; exact Out.tau.inj h2

/-- A state that performs an event has no local step. -/
def Stops (K : Kernel) (A : List Assumption) (L : Launch) (g : Nat) (t : TState) : Prop :=
  ∃ m, out K A L g t = .ev m

theorem not_tau_of_stops {t t' : TState} (hs : Stops K A L g t) : ¬ Tau K A L g t t' := by
  obtain ⟨m, hm⟩ := hs; intro h; unfold Tau at h; rw [hm] at h; cases h

theorem stops_of_estep {t : TState} {e : Event} {o : Option TState} (h : EStep K A L g t e o) :
    Stops K A L g t := by
  obtain ⟨m, hm, -⟩ := h; exact ⟨m, hm⟩

/-- Two local runs from one state: one extends the other. -/
theorem rtg_tau_total {t t1 t2 : TState} (h1 : Relation.ReflTransGen (Tau K A L g) t t1)
    (h2 : Relation.ReflTransGen (Tau K A L g) t t2) :
    Relation.ReflTransGen (Tau K A L g) t1 t2 ∨ Relation.ReflTransGen (Tau K A L g) t2 t1 := by
  induction h1 generalizing t2 with
  | refl => exact .inl h2
  | @tail b c hb hbc ih =>
    rcases ih h2 with h | h
    · rcases Relation.ReflTransGen.cases_head h with rfl | ⟨d, hbd, hd⟩
      · exact .inr (.single hbc)
      · rw [tau_det hbc hbd]; exact .inl hd
    · exact .inr (h.tail hbc)

/-- The first state that performs an event is unique. -/
theorem stop_unique {t t1 t2 : TState} (h1 : Relation.ReflTransGen (Tau K A L g) t t1)
    (h2 : Relation.ReflTransGen (Tau K A L g) t t2) (s1 : Stops K A L g t1)
    (s2 : Stops K A L g t2) : t1 = t2 := by
  rcases rtg_tau_total h1 h2 with h | h
  · rcases Relation.ReflTransGen.cases_head h with rfl | ⟨d, hd, -⟩
    · rfl
    · exact absurd hd (not_tau_of_stops s1)
  · rcases Relation.ReflTransGen.cases_head h with rfl | ⟨d, hd, -⟩
    · rfl
    · exact absurd hd (not_tau_of_stops s2)

theorem fires_det {pc : Nat} {m : Tmpl} {e : Event} {o o' : Option TState}
    (h : Fires pc m e o) (h' : Fires pc m e o') : o = o' := by
  cases m <;> simp only [Fires] at h h'
  all_goals try exact h.2.trans h'.2.symm
  case read | readNC =>
    obtain ⟨bs, _, rfl, rfl⟩ := h
    obtain ⟨bs', _, he, rfl⟩ := h'
    cases he
    rfl
  case elect | shfl | match_ =>
    obtain ⟨r, k, rfl, rfl⟩ := h
    obtain ⟨r', k', he, rfl⟩ := h'
    cases he
    rfl
  case setMaxReg | warpBar | wait | vote | voteMode | redux | activemask =>
    obtain ⟨v, rfl, rfl⟩ := h
    obtain ⟨v', he, rfl⟩ := h'
    cases he
    rfl
  case tcAllocStore =>
    obtain ⟨_, -, -, rfl⟩ := h
    obtain ⟨_, -, -, rfl⟩ := h'
    rfl
  case tcLd =>
    obtain ⟨vs, _, rfl, rfl⟩ := h
    obtain ⟨vs', _, he, rfl⟩ := h'
    cases he
    rfl
  case rmw =>
    obtain ⟨old, -, he, ho⟩ := h
    obtain ⟨old', -, he', ho'⟩ := h'
    rw [he] at he'
    injection he' with _ hk
    injection hk with _ hr _
    subst hr
    rw [ho, ho']
  case matrix =>
    obtain ⟨r, he, ho⟩ := h
    obtain ⟨r', he', ho'⟩ := h'
    rw [he] at he'
    injection he' with _ hk
    injection hk with _ _ hr
    subst hr
    rw [ho, ho']
  case sreg =>
    obtain ⟨r, -, he, ho⟩ := h
    obtain ⟨r', -, he', ho'⟩ := h'
    rw [he] at he'
    injection he' with _ hk
    injection hk with _ hr
    subst hr
    rw [ho, ho']

theorem estep_det {t : TState} {e : Event} {o o' : Option TState} (h : EStep K A L g t e o)
    (h' : EStep K A L g t e o') : o = o' := by
  obtain ⟨m, hm, hf⟩ := h; obtain ⟨m', hm', hf'⟩ := h'
  rw [hm] at hm'; cases hm'; exact fires_det hf hf'

/-- The state after a trace is unique. -/
theorem run_det {t : TState} {l : List Event} {o o' : Option TState}
    (h : Run K A L g t l o) (h' : Run K A L g t l o') : o = o' := by
  induction h generalizing o' with
  | nil => cases h'; rfl
  | @step t t1 t2 e rest o hl he hr ih =>
    cases h' with
    | step hl' he' hr' =>
      have e1 := stop_unique hl hl' (stops_of_estep he) (stops_of_estep he')
      subst e1
      have e2 := estep_det he he'
      cases e2
      exact ih hr'
    | last hl' he' =>
      have e1 := stop_unique hl hl' (stops_of_estep he) (stops_of_estep he')
      subst e1
      cases estep_det he he'
  | @last t t1 e hl he =>
    cases h' with
    | step hl' he' hr' =>
      have e1 := stop_unique hl hl' (stops_of_estep he) (stops_of_estep he')
      subst e1
      cases estep_det he he'
    | last => rfl

/-- Extend a trace by the next event. -/
theorem run_snoc {t t' t1 : TState} {l : List Event} {e : Event} {o : Option TState}
    (h : Run K A L g t l (some t')) (hl : Relation.ReflTransGen (Tau K A L g) t' t1)
    (he : EStep K A L g t1 e o) : Run K A L g t (l ++ [e]) o := by
  induction l generalizing t with
  | nil =>
    cases h
    cases o with
    | none => exact .last hl he
    | some t2 => exact .step hl he (.nil t2)
  | cons e0 rest ih =>
    cases h with
    | step hl0 he0 hr0 => exact .step hl0 he0 (ih hr0)

/-- A prefix of a trace is a trace. -/
theorem run_prefix {t : TState} {l1 l2 : List Event} {o : Option TState}
    (h : Run K A L g t (l1 ++ l2) o) : ∃ o1, Run K A L g t l1 o1 := by
  induction l1 generalizing t with
  | nil => exact ⟨some t, .nil t⟩
  | cons e rest ih =>
    generalize hx : (e :: rest) ++ l2 = x at h
    cases h with
    | nil => simp at hx
    | step hl he hr =>
      simp only [List.cons_append, List.cons.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      obtain ⟨o1, h1⟩ := ih hr
      exact ⟨o1, .step hl he h1⟩
    | last hl he =>
      simp only [List.cons_append, List.cons.injEq, List.append_eq_nil_iff] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      exact ⟨none, .last hl he⟩

/-- A trace that ended (`none`) cannot be extended. -/
theorem run_ended {t : TState} {l l' : List Event} {o : Option TState}
    (h : Run K A L g t l none) (h' : Run K A L g t (l ++ l') o) : l' = [] := by
  induction l generalizing t with
  | nil => cases h
  | cons e rest ih =>
    generalize hx : (e :: rest) ++ l' = x at h'
    cases h with
    | step hl he hr =>
      cases h' with
      | nil => simp at hx
      | step hl' he' hr' =>
        simp only [List.cons_append, List.cons.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        have e1 := stop_unique hl hl' (stops_of_estep he) (stops_of_estep he')
        subst e1
        cases estep_det he he'
        exact ih hr hr'
      | last hl' he' =>
        simp only [List.cons_append, List.cons.injEq, List.append_eq_nil_iff] at hx
        obtain ⟨rfl, rfl, rfl⟩ := hx
        have e1 := stop_unique hl hl' (stops_of_estep he) (stops_of_estep he')
        subst e1
        cases estep_det he he'
    | last hl he =>
      cases h' with
      | nil => simp at hx
      | step hl' he' hr' =>
        simp only [List.cons_append, List.cons.injEq, List.nil_append] at hx
        obtain ⟨rfl, rfl⟩ := hx
        have e1 := stop_unique hl hl' (stops_of_estep he) (stops_of_estep he')
        subst e1
        cases estep_det he he'
      | last hl' he' =>
        simp only [List.cons_append, List.cons.injEq, List.nil_append] at hx
        exact hx.2

theorem out_event {t : TState} {ins : Instr} (hf : t.fault = none) (hc : K.code[t.pc]? = some ins)
    (hgd : guardHolds t ins.guard = .ok true) (hl : ins.op.isLocal = false) :
    out K A L g t = .ev (eventTmpl A L g t ins.op) := by
  unfold out; rw [hf]; simp only [hc, hgd, hl, Bool.false_eq_true, ↓reduceIte]

theorem out_tau {t t' : TState} {ins : Instr} (hf : t.fault = none) (hc : K.code[t.pc]? = some ins)
    (hgd : guardHolds t ins.guard = .ok true) (hl : ins.op.isLocal = true)
    (he : execLocalA A L g t ins.op = .ok t') :
    out K A L g t = .tau t' := by
  unfold out; rw [hf]; simp only [hc, hgd, hl, ↓reduceIte, he]

theorem out_ub {t : TState} {ins : Instr} {f : Fault} (hf : t.fault = none)
    (hc : K.code[t.pc]? = some ins) (hgd : guardHolds t ins.guard = .ok true)
    (hl : ins.op.isLocal = true) (he : execLocalA A L g t ins.op = .error f) :
    out K A L g t = .ev (.ub f) := by
  unfold out; rw [hf]; simp only [hc, hgd, hl, ↓reduceIte, he]

theorem out_skip {t : TState} {ins : Instr} (hf : t.fault = none) (hc : K.code[t.pc]? = some ins)
    (hgd : guardHolds t ins.guard = .ok false) :
    out K A L g t = .tau (skip t) := by
  unfold out; rw [hf]; simp only [hc, hgd]

/-- Every event outcome of `out` is either undefined behaviour or the event template of the
instruction at `t.pc`. -/
theorem out_ev {t : TState} {m : Tmpl} (h : out K A L g t = .ev m) :
    (∃ f, m = .ub f) ∨ ∃ ins, K.code[t.pc]? = some ins ∧ m = eventTmpl A L g t ins.op := by
  unfold out at h
  cases hf : t.fault with
  | some f => simp only [hf] at h; cases h; exact .inl ⟨f, rfl⟩
  | none =>
    simp only [hf] at h
    cases hc : K.code[t.pc]? with
    | none => simp only [hc] at h; cases h; exact .inl ⟨.pcOutOfRange, rfl⟩
    | some ins =>
      simp only [hc] at h
      cases hg : guardHolds t ins.guard with
      | error f => simp only [hg] at h; cases h; exact .inl ⟨f, rfl⟩
      | ok b =>
        simp only [hg] at h
        cases b with
        | false => cases h
        | true =>
          by_cases hl : ins.op.isLocal = true
          · simp only [hl, ↓reduceIte] at h
            cases he : execLocalA A L g t ins.op with
            | ok t' => simp only [he] at h; cases h
            | error f => simp only [he] at h; cases h; exact .inl ⟨f, rfl⟩
          · simp only [hl] at h
            cases h
            exact .inr ⟨ins, rfl, rfl⟩

/-- Every event in a thread's `Run` was produced by some `EStep`. -/
theorem run_estep {t : TState} {es : List Event} {o : Option TState}
    (hr : Run K A L g t es o) {e : Event} (he : e ∈ es) :
    ∃ t1 o', EStep K A L g t1 e o' := by
  induction hr with
  | nil => cases he
  | step _ hstep _ ih =>
    rcases List.mem_cons.mp he with rfl | hmem
    · exact ⟨_, _, hstep⟩
    · exact ih hmem
  | last _ hstep =>
    rcases List.mem_cons.mp he with rfl | hmem
    · exact ⟨_, _, hstep⟩
    · cases hmem

/-- An event of a thread's trace is undefined behaviour or the event of the instruction at its
source position. -/
theorem event_source {es : List Event} (hp : Produces K A L g es) {e : Event} (he : e ∈ es) :
    (∃ f, e.kind = .ub f) ∨
      ∃ t ins o, t.pc = e.pc ∧ K.code[e.pc]? = some ins ∧
        Fires e.pc (eventTmpl A L g t ins.op) e o := by
  obtain ⟨o, hr⟩ := hp
  obtain ⟨t, o', m, hm, hf⟩ := run_estep hr he
  have hpc := PTX.EventFrame.fires_source_pc hf
  rcases out_ev hm with ⟨f, rfl⟩ | ⟨ins, hc, rfl⟩
  · obtain ⟨rfl, -⟩ := hf
    exact .inl ⟨f, rfl⟩
  · exact .inr ⟨t, ins, o', hpc.symm, hpc ▸ hc, hpc ▸ hf⟩

/-- An event of a consistent execution is undefined behaviour or the event of the instruction at
its source position. -/
theorem get_source {mem0 : Mem0} {X : Execution} (hX : Consistent L K A mem0 X) {i : EvId}
    {e : Event} (he : X.get i = some e) :
    (∃ f, e.kind = .ub f) ∨
      ∃ t ins o, t.pc = e.pc ∧ K.code[e.pc]? = some ins ∧
        Fires e.pc (eventTmpl A L i.1 t ins.op) e o := by
  obtain ⟨g, k⟩ := i
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hg : g < L.threads := by
    by_contra hn
    rw [hX.outside g (by omega)] at hk
    simp at hk
  exact event_source (hX.thr g hg) (List.mem_of_getElem? he)

end Determinism

/-! ## 2. Local Runs (`tauStep`, `run`, `Next`) -/

section LocalRun
variable (K : Kernel) (A : List Assumption) (L : Launch) (g : Nat)

/-- One local step, or `none` if the instruction performs an event. -/
def tauStep (t : TState) : Option TState :=
  match out K A L g t with
  | .tau t' => some t'
  | .ev _ => none

def run : Nat → TState → Option TState
  | 0, t => some t
  | n + 1, t => (tauStep K A L g t).bind (run n)

/-- The local steps from `t` stop at `t1`, which performs an event from template `m`. -/
structure Next (t t1 : TState) (m : Tmpl) : Prop where
  steps : Relation.ReflTransGen (Tau K A L g) t t1
  stop : out K A L g t1 = .ev m

end LocalRun

section LocalRunLemmas
variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

theorem tauStep_iff {t t' : TState} : tauStep K A L g t = some t' ↔ Tau K A L g t t' := by
  unfold tauStep Tau; cases out K A L g t <;> simp

theorem run_rtg : ∀ {n : Nat} {t t' : TState}, run K A L g n t = some t' →
    Relation.ReflTransGen (Tau K A L g) t t'
  | 0, t, t', h => by simp only [run, Option.some.injEq] at h; subst h; exact .refl
  | n + 1, t, t', h => by
    simp only [run] at h
    cases hs : tauStep K A L g t with
    | none => simp [hs] at h
    | some t1 =>
      rw [hs, Option.bind_some] at h
      exact .head (tauStep_iff.mp hs) (run_rtg h)

theorem run_add : ∀ (m n : Nat) (t : TState),
    run K A L g (m + n) t = (run K A L g m t).bind (run K A L g n)
  | 0, n, t => by simp [run]
  | m + 1, n, t => by
    rw [show m + 1 + n = (m + n) + 1 by omega, run, run]
    cases tauStep K A L g t <;> simp [run_add m n]

theorem run_comp {m n : Nat} {t0 t1 t2 : TState} (h1 : run K A L g m t0 = some t1)
    (h2 : run K A L g n t1 = some t2) : run K A L g (m + n) t0 = some t2 := by
  rw [run_add, h1]; exact h2

end LocalRunLemmas

/-! ## 3. Undefined-Behaviour Stopping (`UbStop`) -/

section UbStop

/-- An undefined-behaviour event fires only from that template. -/
theorem fires_ub {pc : Nat} {m : Tmpl} {e : Event} {o : Option TState} {f : Fault}
    (hf : Fires pc m e o) (he : e.kind = .ub f) : m = .ub f := by
  obtain ⟨epc, ek⟩ := e
  simp only at he
  subst he
  cases m <;> simp_all [Fires]

/-- A template from which no undefined-behaviour event fires is not undefined behaviour. -/
theorem not_ub_of_fires {pc : Nat} {m : Tmpl} (h : ∀ f, Fires pc m ⟨pc, .ub f⟩ none → False)
    (f : Fault) : m ≠ .ub f := by
  rintro rfl
  exact h f ⟨rfl, rfl⟩

/-- Instructions whose event is never undefined behaviour in a launch of whole warps. -/
def plainOk : Op → Bool
  | .fence (.proxy _ _ none) | .fenceMbarInit | .cluster _ | .ret | .exit | .tcRelinquish _
  | .tcWaitLd | .tcWaitSt | .tcFenceBefore | .tcFenceAfter | .bulkCommit | .bulkWait _ _ => true
  | .setMaxReg _ n => SetMaxNReg.validCount n
  | _ => false

/-- The event of a plain instruction is not undefined behaviour. -/
theorem plainOk_tmpl {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    (hb : L.block % 32 = 0) (h : plainOk op = true) (f : Fault) : eventTmpl A L g t op ≠ .ub f := by
  cases op
  case fence fi =>
    cases fi with
    | thread sem scope =>
      have hz : plainOk (.fence (.thread sem scope)) = false := rfl
      rw [hz] at h
      exact absurd h (by simp)
    | proxy k o a =>
      cases a with
      | none => simp [eventTmpl, fenceTmpl]
      | some x =>
        have hz : plainOk (.fence (.proxy k o (some x))) = false := rfl
        rw [hz] at h
        exact absurd h (by simp)
  all_goals simp only [plainOk, Bool.false_eq_true] at h
  all_goals
    simp [eventTmpl, tmaTmpl, widenMbarScope, tcTmpl, tensorStoreTmpl, SetMaxNReg.tmpl, ofExec,
      hb, h, pure, Except.pure]

end UbStop

/-! ## 4. Extensible Assumption Dispatch (`PlainNonFloat`, `segmentRule`, `localRule`) -/

section AssumptionDispatch

/-- No assumption in `A` takes a segment at state `t`. -/
def SegFreeAt (A : List Assumption) (L : Launch) (g : Nat) (t : TState) : Prop :=
  ∀ a ∈ A, a.segmentRule L g t = none

/-- No assumption in `A` takes a segment at program counter `pc`. -/
def SegFreePc (A : List Assumption) (pc : Nat) : Prop :=
  ∀ a ∈ A, ∀ L g t, t.pc = pc → a.segmentRule L g t = none

theorem SegFreePc.at {A : List Assumption} {pc : Nat} (h : SegFreePc A pc)
    {L : Launch} {g : Nat} {t : TState} (hpc : t.pc = pc) : SegFreeAt A L g t :=
  fun a ha => h a ha L g t hpc

/-- If every assumption's `segmentRule` only triggers on PCs in `segPcs a`, then any PC outside
all `segPcs a` is segment-free. -/
theorem noSeg_of_pc_not_mem {A : List Assumption} {segPcs : Assumption → List Nat} {pc : Nat}
    (hguard : ∀ a ∈ A, ∀ L g t, t.pc ∉ segPcs a → a.segmentRule L g t = none)
    (hnot : ∀ a ∈ A, pc ∉ segPcs a) :
    SegFreePc A pc := by
  intro a ha L g t hpc
  exact hguard a ha L g t (hpc ▸ hnot a ha)

theorem execLocalA_nil {L : Launch} {g : Nat} {t : TState} {op : Op} :
    execLocalA [] L g t op = execLocal L g t op := by
  unfold execLocalA execLocalRule
  simp only [List.findSome?_nil]

/-- Skip a head assumption whose `segmentRule` and `localRule` both return `none`. -/
theorem execLocalA_cons_skip {a : Assumption} {rest : List Assumption} {L : Launch} {g : Nat}
    {t : TState} {op : Op}
    (hseg : a.segmentRule L g t = none) (hloc : a.localRule L g t op = none) :
    execLocalA (a :: rest) L g t op = execLocalA rest L g t op := by
  unfold execLocalA execLocalRule
  simp only [List.findSome?_cons, hseg, hloc]

/-- When no assumption in `A` fires a segment or local rule at `(L, g, t, op)`, `execLocalA`
reduces directly to Core's `execLocal`. -/
theorem execLocalA_of_noSeg_noRule {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {op : Op} (hseg : SegFreeAt A L g t) (hloc : ∀ a ∈ A, a.localRule L g t op = none) :
    execLocalA A L g t op = execLocal L g t op := by
  rw [execLocalA_noSegment hseg, execLocalRule_of_none hloc]

/-- Execute a multi-instruction `segmentRule` hook as a single `Tau` step. -/
theorem step_segmentRule {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    {t t' : TState} {ins : Instr}
    (hf : t.fault = none) (hc : K.code[t.pc]? = some ins)
    (hgd : guardHolds t ins.guard = .ok true) (hl : ins.op.isLocal = true)
    (hseg : A.findSome? (fun a => a.segmentRule L g t) = some (.ok t')) :
    Tau K A L g t t' := by
  apply out_tau hf hc hgd hl
  unfold execLocalA
  rw [hseg]

/-- Typeclass asserting that an assumption list `A` has no `segmentRule` hooks and no `localRule`
overrides on non-float instructions (`Assumption.FloatForm.ofOp op = none`). Eliminates per-file
`prod_noSeg` / `prod_int` / `prod_move` boilerplate. -/
class PlainNonFloat (A : List Assumption) : Prop where
  noSeg : ∀ a ∈ A, ∀ L g t, a.segmentRule L g t = none
  noNonFloatLocal : ∀ a ∈ A, ∀ L g t op,
    Assumption.FloatForm.ofOp op = none → a.localRule L g t op = none

instance : PlainNonFloat [] where
  noSeg _ h := nomatch h
  noNonFloatLocal _ h := nomatch h

instance {name why : String} {s : Assumption.IdealScope} {rest : List Assumption}
    [hrest : PlainNonFloat rest] :
    PlainNonFloat (Assumption.idealReal name s why :: rest) where
  noSeg a ha L g t := by
    rcases List.mem_cons.mp ha with rfl | ha
    · rfl
    · exact hrest.noSeg a ha L g t
  noNonFloatLocal a ha L g t op hnf := by
    rcases List.mem_cons.mp ha with rfl | ha
    · simp [Assumption.idealReal, hnf]
    · exact hrest.noNonFloatLocal a ha L g t op hnf

theorem execLocalA_eq_execLocal_of_plainNonFloat {A : List Assumption} [hA : PlainNonFloat A]
    {L : Launch} {g : Nat} {t : TState} {op : Op} (hnf : Assumption.FloatForm.ofOp op = none) :
    execLocalA A L g t op = execLocal L g t op :=
  execLocalA_of_noSeg_noRule (fun a ha => hA.noSeg a ha L g t)
    (fun a ha => hA.noNonFloatLocal a ha L g t op hnf)

end AssumptionDispatch

/-! ## 5. Generic Trace-Producing Abstract Machine & Trace Induction -/

/-- A generic trace-producing abstract machine for thread `g` of kernel `K`. -/
structure Machine (K : Kernel) (A : List Assumption) (L : Launch) (g : Nat) where
  St : Type
  init : St
  Good : St → TState → Prop
  tmpl : St → TState → Tmpl
  next : St → Event → Option St

namespace Machine

variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat} (M : Machine K A L g)

/-- Every state reachable by local steps from `u` that performs an event belongs to `σ`. -/
def Reach (σ : M.St) (u : TState) : Prop :=
  ∀ t, Relation.ReflTransGen (Tau K A L g) u t → Stops K A L g t → M.Good σ t

/-- A thread state whose local steps reach undefined behaviour. -/
def Dead (u : TState) : Prop :=
  ∃ t f, Relation.ReflTransGen (Tau K A L g) u t ∧ out K A L g t = .ev (.ub f)

theorem Dead.all {u : TState} (hd : Dead (K := K) (A := A) (L := L) (g := g) u) {t : TState}
    (ht : Relation.ReflTransGen (Tau K A L g) u t) (hs : Stops K A L g t) :
    ∃ f, out K A L g t = .ev (.ub f) := by
  obtain ⟨t', f, ht', hf⟩ := hd
  rw [stop_unique ht ht' hs ⟨_, hf⟩]
  exact ⟨f, hf⟩

theorem dead_of_ub {t : TState} {f : Fault} (h : out K A L g t = .ev (.ub f)) :
    Dead (K := K) (A := A) (L := L) (g := g) t :=
  ⟨t, f, .refl, h⟩

theorem dead_of_fault {u : TState} {f : Fault} (h : u.fault = some f) :
    Dead (K := K) (A := A) (L := L) (g := g) u :=
  dead_of_ub (f := f) (by simp [out, h])

theorem dead_of_tau {t t' : TState} (h : out K A L g t = .tau t')
    (hd : Dead (K := K) (A := A) (L := L) (g := g) t') :
    Dead (K := K) (A := A) (L := L) (g := g) t := by
  obtain ⟨s, f, hs, hf⟩ := hd
  exact ⟨s, f, .head h hs, hf⟩

/-- Per-state soundness obligations of a trace-producing machine. -/
structure Sound : Prop where
  start : ∃ t, Relation.ReflTransGen (Tau K A L g) {} t ∧ M.Good M.init t
  out_eq : ∀ {σ t}, M.Good σ t → out K A L g t = .ev (M.tmpl σ t)
  step : ∀ {σ t e u}, M.Good σ t → Fires t.pc (M.tmpl σ t) e (some u) →
    (∃ σ', M.next σ e = some σ' ∧ M.Reach σ' u) ∨
      (M.next σ e = none ∧ Dead (K := K) (A := A) (L := L) (g := g) u)

/-- Event `e` fires from a concrete state of `σ`, continuing in `o`. -/
def Fired (σ : M.St) (e : Event) (o : Option TState) : Prop :=
  ∃ t, M.Good σ t ∧ Fires t.pc (M.tmpl σ t) e o

/-- Abstract runs of the machine. -/
inductive Trace : M.St → List Event → Prop
  | nil (σ : M.St) : Trace σ []
  | step {σ σ' : M.St} {e : Event} {es : List Event} {u : TState} :
      M.Fired σ e (some u) → M.next σ e = some σ' → Trace σ' es → Trace σ (e :: es)
  | last {σ : M.St} {e : Event} : M.Fired σ e none → Trace σ [e]
  | dead {σ : M.St} {e : Event} {es : List Event} {u : TState} :
      M.Fired σ e (some u) → M.next σ e = none → es.length ≤ 1 →
      (∀ e' ∈ es, ∃ pc f, e' = ⟨pc, .ub f⟩) → Trace σ (e :: es)

/-- The abstract state after a list of events. -/
def after : M.St → List Event → Option M.St
  | σ, [] => some σ
  | σ, e :: es => (M.next σ e).bind (fun σ' => after σ' es)

@[simp] theorem after_nil (σ : M.St) : M.after σ [] = some σ := rfl

@[simp] theorem after_cons (σ : M.St) (e : Event) (es : List Event) :
    M.after σ (e :: es) = (M.next σ e).bind (fun σ' => M.after σ' es) := rfl

theorem after_append (σ : M.St) (a b : List Event) :
    M.after σ (a ++ b) = (M.after σ a).bind (fun σ' => M.after σ' b) := by
  induction a generalizing σ with
  | nil => rfl
  | cons e a ih =>
    simp only [List.cons_append, after_cons]
    cases M.next σ e with
    | none => rfl
    | some σ' => exact ih σ'

theorem after_snoc (σ : M.St) (es : List Event) (e : Event) :
    M.after σ (es ++ [e]) = (M.after σ es).bind (fun τ => M.next τ e) := by
  rw [after_append]
  cases M.after σ es with
  | none => rfl
  | some τ => simp [after]

theorem after_induction {σ0 : M.St} (Q : M.St → List Event → Prop) (h0 : Q σ0 [])
    (hs : ∀ σ es e σ', Q σ es → M.next σ e = some σ' → Q σ' (es ++ [e])) :
    ∀ (es : List Event) (σ : M.St), M.after σ0 es = some σ → Q σ es := by
  intro es
  induction es using List.reverseRecOn with
  | nil => intro σ h; cases h; exact h0
  | append_singleton es e ih =>
    intro σ' h
    rw [after_snoc] at h
    cases ha : M.after σ0 es with
    | none => rw [ha] at h; cases h
    | some σ =>
      rw [ha] at h
      exact hs σ es e σ' (ih σ ha) h

variable {M}

theorem reach_of (hout : ∀ {σ t}, M.Good σ t → out K A L g t = .ev (M.tmpl σ t)) {σ : M.St}
    {u t : TState} (hl : Relation.ReflTransGen (Tau K A L g) u t) (hg : M.Good σ t) :
    M.Reach σ u := by
  intro t1 hl1 hs1
  have hs : Stops K A L g t := ⟨_, hout hg⟩
  rw [stop_unique hl1 hl hs1 hs]
  exact hg

theorem Sound.reach_of (hM : M.Sound) {σ : M.St} {u t : TState}
    (hl : Relation.ReflTransGen (Tau K A L g) u t) (hg : M.Good σ t) : M.Reach σ u :=
  Machine.reach_of hM.out_eq hl hg

theorem dead_run {u : TState} (hd : Dead (K := K) (A := A) (L := L) (g := g) u) {es : List Event}
    {o : Option TState} (hr : Run K A L g u es o) :
    es.length ≤ 1 ∧ (∀ e' ∈ es, ∃ pc f, e' = ⟨pc, .ub f⟩) ∧ (o = none ∨ es = []) := by
  cases hr with
  | nil => simp
  | step hl he _ =>
    obtain ⟨f, hf⟩ := hd.all hl (stops_of_estep he)
    obtain ⟨m, hm, hfire⟩ := he
    rw [hf] at hm
    cases hm
    simp [Fires] at hfire
  | last hl he =>
    obtain ⟨f, hf⟩ := hd.all hl (stops_of_estep he)
    obtain ⟨m, hm, hfire⟩ := he
    rw [hf] at hm
    cases hm
    obtain ⟨rfl, -⟩ := hfire
    simp

theorem trace_from_of (hout : ∀ {σ t}, M.Good σ t → out K A L g t = .ev (M.tmpl σ t))
    (hstep : ∀ {σ t e u}, M.Good σ t → Fires t.pc (M.tmpl σ t) e (some u) →
      (∃ σ', M.next σ e = some σ' ∧ M.Reach σ' u) ∨
        (M.next σ e = none ∧ Dead (K := K) (A := A) (L := L) (g := g) u))
    {es : List Event} {σ : M.St} {t : TState}
    {o : Option TState} (hreach : M.Reach σ t) (hr : Run K A L g t es o) : M.Trace σ es := by
  induction hr generalizing σ with
  | nil t => exact .nil σ
  | step hl he hrest ih =>
    have hg := hreach _ hl (stops_of_estep he)
    obtain ⟨m, hm, hf⟩ := he
    rw [hout hg] at hm
    cases hm
    rcases hstep hg hf with ⟨σ', hnext, hreach'⟩ | ⟨hnext, hdead⟩
    · exact .step ⟨_, hg, hf⟩ hnext (ih hreach')
    · obtain ⟨hlen, hub, -⟩ := dead_run hdead hrest
      exact .dead ⟨_, hg, hf⟩ hnext hlen hub
  | last hl he =>
    have hg := hreach _ hl (stops_of_estep he)
    obtain ⟨m, hm, hf⟩ := he
    rw [hout hg] at hm
    cases hm
    exact .last ⟨_, hg, hf⟩

theorem Sound.trace_from (hM : M.Sound) {es : List Event} {σ : M.St} {t : TState}
    {o : Option TState} (hreach : M.Reach σ t) (hr : Run K A L g t es o) : M.Trace σ es :=
  trace_from_of hM.out_eq hM.step hreach hr

theorem Sound.trace (hM : M.Sound) {es : List Event} {o : Option TState}
    (hr : Run K A L g {} es o) : M.Trace M.init es := by
  obtain ⟨t, hl, hg⟩ := hM.start
  exact hM.trace_from (hM.reach_of hl hg) hr

theorem Sound.produces (hM : M.Sound) {es : List Event} (hp : Produces K A L g es) :
    M.Trace M.init es := by
  obtain ⟨o, hr⟩ := hp
  exact hM.trace hr

theorem Sound.run_end (hM : M.Sound) {es : List Event} {σ : M.St} {t u : TState}
    (hreach : M.Reach σ t) (hr : Run K A L g t es (some u)) :
    (∃ τ, M.after σ es = some τ ∧ M.Reach τ u) ∨ M.after σ es = none := by
  generalize ho : some u = o at hr
  induction hr generalizing σ with
  | nil t =>
    cases ho
    exact .inl ⟨σ, rfl, hreach⟩
  | step hl he hrest ih =>
    have hg := hreach _ hl (stops_of_estep he)
    obtain ⟨m, hm, hf⟩ := he
    rw [hM.out_eq hg] at hm
    cases hm
    rcases hM.step hg hf with ⟨σ', hnext, hreach'⟩ | ⟨hnext, -⟩
    · rcases ih hreach' ho with ⟨τ, ha, hτ⟩ | ha
      · exact .inl ⟨τ, by simp only [after_cons, hnext, Option.bind_some, ha], hτ⟩
      · exact .inr (by simp only [after_cons, hnext, Option.bind_some, ha])
    · exact .inr (by simp only [after_cons, hnext, Option.bind_none])
  | last => cases ho

theorem Sound.final (hM : M.Sound) {es : List Event} {u : TState}
    (hr : Run K A L g {} es (some u)) :
    (∃ τ, M.after M.init es = some τ ∧ M.Reach τ u) ∨ M.after M.init es = none := by
  obtain ⟨t, hl, hg⟩ := hM.start
  exact hM.run_end (hM.reach_of hl hg) hr

theorem Sound.dead_end (hM : M.Sound) {es : List Event} {σ : M.St} {t u : TState}
    (hreach : M.Reach σ t) (hr : Run K A L g t es (some u)) (ha : M.after σ es = none) :
    Dead (K := K) (A := A) (L := L) (g := g) u := by
  generalize ho : some u = o at hr
  induction hr generalizing σ with
  | nil t => cases ha
  | step hl he hrest ih =>
    have hg := hreach _ hl (stops_of_estep he)
    obtain ⟨m, hm, hf⟩ := he
    rw [hM.out_eq hg] at hm
    cases hm
    rcases hM.step hg hf with ⟨σ', hnext, hreach'⟩ | ⟨-, hdead⟩
    · exact ih hreach' (by simpa only [after_cons, hnext, Option.bind_some] using ha) ho
    · obtain ⟨-, -, hnil⟩ := dead_run hdead hrest
      rcases hnil with rfl | rfl
      · cases ho
      · cases hrest
        cases ho
        exact hdead
  | last => cases ho

theorem Sound.final_dead (hM : M.Sound) {es : List Event} {u : TState}
    (hr : Run K A L g {} es (some u)) (ha : M.after M.init es = none) :
    Dead (K := K) (A := A) (L := L) (g := g) u := by
  obtain ⟨t, hl, hg⟩ := hM.start
  exact hM.dead_end (hM.reach_of hl hg) hr ha

theorem Trace.fired {σ : M.St} {es : List Event} (h : M.Trace σ es) :
    ∀ {j : Nat} {e : Event}, es[j]? = some e →
      (∃ τ o, M.after σ (es.take j) = some τ ∧ M.Fired τ e o) ∨
        (M.after σ (es.take j) = none ∧ ∃ pc f, e = ⟨pc, .ub f⟩) := by
  induction h with
  | nil σ => intro j e hj; simp at hj
  | step hf hn _ ih =>
    intro j e hj
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      exact .inl ⟨_, _, rfl, hf⟩
    | succ j =>
      simp only [List.take_succ_cons, after_cons, hn, Option.bind_some]
      exact ih (by simpa using hj)
  | last hf =>
    intro j e hj
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      exact .inl ⟨_, _, rfl, hf⟩
    | succ j => simp at hj
  | dead hf hn _ hub =>
    intro j e hj
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      exact .inl ⟨_, _, rfl, hf⟩
    | succ j =>
      exact .inr ⟨by simp only [List.take_succ_cons, after_cons, hn, Option.bind_none],
        hub e (List.mem_of_getElem? (by simpa using hj))⟩

theorem Trace.fired_at {σ : M.St} {es : List Event} (h : M.Trace σ es) {j : Nat} {e : Event}
    {τ : M.St} (hj : es[j]? = some e) (hτ : M.after σ (es.take j) = some τ) :
    ∃ o, M.Fired τ e o := by
  rcases h.fired hj with ⟨τ', o, ha, hf⟩ | ⟨ha, -⟩
  · rw [hτ] at ha
    cases ha
    exact ⟨o, hf⟩
  · rw [hτ] at ha
    cases ha

/-- Induction along a trace carrying the witness that each event fired from the current abstract
state. -/
theorem Trace.prefix_induction {σ0 : M.St} {es : List Event} (h : M.Trace σ0 es)
    (Q : M.St → List Event → Prop) (h0 : Q σ0 [])
    (hs : ∀ σ pre e σ' o, Q σ pre → M.Fired σ e o → M.next σ e = some σ' → Q σ' (pre ++ [e])) :
    ∀ j σ, M.after σ0 (es.take j) = some σ → Q σ (es.take j) := by
  intro j
  induction j with
  | zero =>
    intro σ hσ
    simp only [List.take_zero, after_nil, Option.some.injEq] at hσ
    subst hσ
    exact h0
  | succ j ih =>
    intro σ' hσ'
    by_cases hj : j < es.length
    · obtain ⟨e, he⟩ : ∃ e, es[j]? = some e := ⟨es[j], List.getElem?_eq_getElem hj⟩
      have htake : es.take (j + 1) = es.take j ++ [e] := by
        rw [List.take_add_one, he]; rfl
      rw [htake, after_snoc] at hσ'
      cases hτ : M.after σ0 (es.take j) with
      | none => rw [hτ] at hσ'; cases hσ'
      | some τ =>
        rw [hτ] at hσ'
        obtain ⟨o, hfired⟩ := h.fired_at he hτ
        exact htake ▸ hs τ (es.take j) e σ' o (ih τ hτ) hfired hσ'
    · have htake : es.take (j + 1) = es.take j := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      rw [htake] at hσ' ⊢
      exact ih σ' hσ'

end Machine

/-! ## 6. Per-Thread Event Ordinals (`NthEv`) -/

section NthEv

/-- The position of the `n`-th element satisfying `q` among those before position `k`. -/
theorem exists_nth {α : Type} (q : α → Bool) (es : List α) {n k : Nat}
    (h : n < (es.take k).countP q) :
    ∃ j < k, ∃ x, es[j]? = some x ∧ q x = true ∧ (es.take j).countP q = n := by
  induction k generalizing n with
  | zero => simp at h
  | succ k ih =>
    by_cases hk : k < es.length
    · have htake : es.take (k + 1) = es.take k ++ [es[k]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk]; rfl
      rw [htake, List.countP_append, List.countP_singleton] at h
      by_cases hn : n < (es.take k).countP q
      · obtain ⟨j, hj, x, hx, hq, hc⟩ := ih hn
        exact ⟨j, by omega, x, hx, hq, hc⟩
      · have hqk : q es[k] = true := by
          by_contra hf
          simp [hf] at h
          omega
        simp only [hqk, ↓reduceIte] at h
        exact ⟨k, by omega, es[k], List.getElem?_eq_getElem hk, hqk, by omega⟩
    · have : es.take (k + 1) = es.take k := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      rw [this] at h
      obtain ⟨j, hj, x, hx, hq, hc⟩ := ih h
      exact ⟨j, by omega, x, hx, hq, hc⟩

/-- Two `p`-positions with the same count of earlier `p`-elements are equal. -/
theorem eq_of_count_eq {α : Type} (p : α → Bool) (es : List α) {k k' : Nat} {x x' : α}
    (hx : es[k]? = some x) (hp : p x = true) (hx' : es[k']? = some x') (hp' : p x' = true)
    (hc : (es.take k).countP p = (es.take k').countP p) : k = k' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have hle : (es.take (k + 1)).countP p ≤ (es.take k').countP p :=
      (List.take_sublist_take_left (by omega)).countP_le
    have hk : k < es.length := (List.getElem?_eq_some_iff.mp hx).1
    rw [List.take_add_one, List.getElem?_eq_getElem hk, List.countP_append] at hle
    have : es[k] = x := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hx)
    simp [this, hp] at hle
    omega
  · have hle : (es.take (k' + 1)).countP p ≤ (es.take k).countP p :=
      (List.take_sublist_take_left (by omega)).countP_le
    have hk : k' < es.length := (List.getElem?_eq_some_iff.mp hx').1
    rw [List.take_add_one, List.getElem?_eq_getElem hk, List.countP_append] at hle
    have : es[k'] = x' := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hx')
    simp [this, hp'] at hle
    omega

theorem countP_take_mono {α : Type} (p : α → Bool) (es : List α) {i j : Nat} (hij : i ≤ j) :
    (es.take i).countP p ≤ (es.take j).countP p :=
  (List.take_sublist_take_left hij).countP_le

theorem countP_take_le_length {α : Type} (p : α → Bool) (es : List α) (j : Nat) :
    (es.take j).countP p ≤ j :=
  (List.countP_le_length).trans (by simp)

variable {X : Execution}

open Classical in
/-- Position of thread `g`'s `n`-th event satisfying `p`, or `(X.tr g).length` when none exists. -/
def nthEv (X : Execution) (p : Event → Bool) (g n : Nat) : Nat :=
  if h : ∃ j e, X.get (g, j) = some e ∧ p e = true ∧ ((X.tr g).take j).countP p = n then
    Classical.choose h
  else (X.tr g).length

theorem countP_take_succ {p : Event → Bool} {g j : Nat} {e : Event}
    (he : X.get (g, j) = some e) (hp : p e = true) :
    ((X.tr g).take (j + 1)).countP p = ((X.tr g).take j).countP p + 1 := by
  have he' : (X.tr g)[j]? = some e := he
  rw [List.take_add_one, he', Option.toList_some, List.countP_append]
  simp [hp]

theorem nthEv_unique {p : Event → Bool} {g j j' : Nat} {e e' : Event}
    (he : X.get (g, j) = some e) (hp : p e = true) (he' : X.get (g, j') = some e')
    (hp' : p e' = true) (hc : ((X.tr g).take j).countP p = ((X.tr g).take j').countP p) :
    j = j' :=
  eq_of_count_eq p (X.tr g) he hp he' hp' hc

theorem exists_nthEv {p : Event → Bool} {g k n : Nat}
    (h : n + 1 ≤ ((X.tr g).take k).countP p) :
    ∃ j e, j < k ∧ X.get (g, j) = some e ∧ p e = true ∧ ((X.tr g).take j).countP p = n := by
  obtain ⟨j, hj, e, he, hp, hc⟩ := exists_nth p (X.tr g) (n := n) (k := k) (by omega)
  exact ⟨j, e, hj, he, hp, hc⟩

theorem nthEv_spec {p : Event → Bool} {g n : Nat} (h : n < (X.tr g).countP p) :
    ∃ e, X.get (g, nthEv X p g n) = some e ∧ p e = true ∧
      ((X.tr g).take (nthEv X p g n)).countP p = n := by
  have h' : n + 1 ≤ ((X.tr g).take (X.tr g).length).countP p := by
    rw [List.take_length]; omega
  obtain ⟨j, e, -, he, hp, hc⟩ := exists_nthEv h'
  have hex : ∃ j e, X.get (g, j) = some e ∧ p e = true ∧ ((X.tr g).take j).countP p = n :=
    ⟨j, e, he, hp, hc⟩
  unfold nthEv
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact Classical.choose_spec hex

theorem nthEv_eq {p : Event → Bool} {g j : Nat} {e : Event} (he : X.get (g, j) = some e)
    (hp : p e = true) : nthEv X p g (((X.tr g).take j).countP p) = j := by
  have hlt : ((X.tr g).take j).countP p < (X.tr g).countP p := by
    have h1 := countP_take_succ he hp
    have h2 := countP_take_mono p (X.tr g) (show j + 1 ≤ (X.tr g).length from
      (List.getElem?_eq_some_iff.mp he).1)
    rw [List.take_length] at h2
    omega
  obtain ⟨e', he', hp', hc'⟩ := nthEv_spec hlt
  exact nthEv_unique he' hp' he hp hc'

theorem nthEv_lt_iff {p : Event → Bool} {g n : Nat} :
    nthEv X p g n < (X.tr g).length ↔ n < (X.tr g).countP p := by
  constructor
  · intro hlt
    by_contra hn
    have hex : ¬ ∃ j e, X.get (g, j) = some e ∧ p e = true ∧ ((X.tr g).take j).countP p = n := by
      rintro ⟨j, e, he, hp, rfl⟩
      have h1 := countP_take_succ he hp
      have h2 := countP_take_mono p (X.tr g) (show j + 1 ≤ (X.tr g).length from
        (List.getElem?_eq_some_iff.mp he).1)
      rw [List.take_length] at h2
      omega
    unfold nthEv at hlt
    rw [dite_eq_right_of_eq_false (eq_false hex)] at hlt
    omega
  · intro h
    obtain ⟨e, he, -, -⟩ := nthEv_spec h
    exact (List.getElem?_eq_some_iff.mp he).1

theorem nthEv_spec_of_get {p : Event → Bool} {g n : Nat} {e : Event}
    (he : X.get (g, nthEv X p g n) = some e) :
    p e = true ∧ ((X.tr g).take (nthEv X p g n)).countP p = n := by
  have hn := nthEv_lt_iff.mp (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨e', he', hp, hc⟩ := nthEv_spec hn
  rw [he] at he'
  cases he'
  exact ⟨hp, hc⟩

theorem nthEv_lt {p : Event → Bool} {g k n : Nat} (h : n + 1 ≤ ((X.tr g).take k).countP p) :
    nthEv X p g n < k ∧ ∃ e, X.get (g, nthEv X p g n) = some e ∧ p e = true := by
  obtain ⟨j, e, hj, he, hp, hc⟩ := exists_nthEv h
  rw [← hc, nthEv_eq he hp]
  exact ⟨hj, e, he, hp⟩

end NthEv

end

end PTX.V5.Core

namespace PTX
export PTX.V5.Core (nthEv nthEv_unique exists_nthEv nthEv_spec nthEv_eq nthEv_lt_iff
  nthEv_spec_of_get nthEv_lt)
end PTX

-- SPDX-License-Identifier: Apache-2.0
module

public import Core.Assembly.Correctness
public import Assumption.IdealReal
public import Assumption.ApproxExact
public import Assumption.SegmentExact
public import Assumption.PairEven
public import Assumption.CommitOrder
public import Assumption.PollAgree
public import Assumption.TcLdDataflow
public import Assumption.NcReadOnly
public import Assumption.SetMaxNRegSync
public import Lemmas.Execution.EventFrameBase
public import Lemmas.Isa.Rule
public import Lemmas.V5.ArithAttr
public meta import Lean
public import Mathlib.Logic.Relation
public import Mathlib.Data.List.Basic
public import Mathlib.Order.Basic

@[expose] public section

/-! # Self-contained V5 Operational-Semantics Foundation

Consolidates thread determinism, local runs, undefined-behaviour stopping, extensible assumption
dispatch (`PlainNonFloat`, `noSeg_of_pc_not_mem`, `execLocalA_cons_skip`, `step_segmentRule`),
the segment-free API of `Lemmas.Flow.SegFree` / `Lemmas.Flow.Hooks` (`SegFreeAt`, `SegFreePc`,
`SegSites`, `NoSegments`, `NoCommitOrder` and the `v5_seg_free` / `v5_hooks_off` tactics),
`PlainNonFloatOffSeg` (plain dispatch at every `pc` off the segment sites,
`execLocalA_eq_execLocal_of_not_mem`), the `pairEvenAt` peer-bit step (`step_pairEvenAt`),
local execution of by-value parameter loads (`paramNat`, `ParamSupplied`, `loadParamObject_eq`),
symbol moves, `cvta`, `mapa`, `prefetch.tensormap`, generic shared pointer `add`, Swizzle<1,4,3>
/ SW128 address arithmetic and `mbarStateDest`, the generic trace-producing abstract machine
(`Machine`, `Trace`, `Trace.prefix_induction`), and per-thread event ordinals (`nthEv`) directly on
top of `Core/` with zero `Lemmas.Flow` imports. It does not import `Lemmas.Assumption.Facts`
(which imports this module) or anything above it, such as `Lemmas.Register.RegisterFrame`. -/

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

/-- The event a template fires is at the template's position. -/
private theorem fires_pc_src {pc : Nat} {m : Tmpl} {e : Event} {o : Option TState}
    (hf : Fires pc m e o) : e.pc = pc := by
  cases m <;> simp only [Fires] at hf <;> aesop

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
  have hpc := fires_pc_src hf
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

/-! ### Segment-free positions (the `Lemmas.Flow.SegFree` / `Lemmas.Flow.Hooks` API, Flow-free) -/

/-- Every segment an assumption of `A` takes starts at a pc of `S`. -/
def SegSites (A : List Assumption) (S : List Nat) : Prop :=
  ∀ a ∈ A, ∀ L g (t : TState), t.pc ∉ S → a.segmentRule L g t = none

/-- No assumption of `A` takes a straight-line segment as one step (`segmentRule`). -/
def NoSegments (A : List Assumption) : Prop := ∀ a ∈ A, ∀ L g t, a.segmentRule L g t = none

/-- No assumption of `A` orders commit arrive-ons (`commitInOrder`). -/
def NoCommitOrder (A : List Assumption) : Prop := ∀ a ∈ A, ∀ pc, a.commitInOrder pc = false

section SegFreeApi
variable {A : List Assumption} {L : Launch} {g : Nat} {t : TState}

/-- Without a segment at the state, the local step is the local rule. -/
theorem SegFreeAt.exec (h : SegFreeAt A L g t) {op : Op} :
    execLocalA A L g t op = execLocalRule A L g t op :=
  execLocalA_noSegment h

theorem SegFreeAt.tail {a : Assumption} (h : SegFreeAt (a :: A) L g t) : SegFreeAt A L g t :=
  fun b hb => h b (List.mem_cons_of_mem _ hb)

/-- `SegFreePc.at` with the position first, so that a tactic finds it before the list. -/
theorem SegFreeAt.of_pc {pc : Nat} (hpc : t.pc = pc) (h : SegFreePc A pc) : SegFreeAt A L g t :=
  h.at hpc

/-- Without a segment at `pc`, the local step of a state at `pc` is the local rule. -/
theorem SegFreePc.exec {pc : Nat} (h : SegFreePc A pc) {op : Op} (hpc : t.pc = pc) :
    execLocalA A L g t op = execLocalRule A L g t op :=
  (h.at hpc).exec

theorem SegFreePc.of_eq {pc pc' : Nat} (hpc : pc = pc') (h : SegFreePc A pc') :
    SegFreePc A pc :=
  hpc ▸ h

theorem SegFreePc.nil {pc : Nat} : SegFreePc [] pc := nofun

theorem SegFreePc.cons {a : Assumption} {pc : Nat}
    (ha : ∀ L g (t : TState), t.pc = pc → a.segmentRule L g t = none) (h : SegFreePc A pc) :
    SegFreePc (a :: A) pc := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ha
  · exact h b hb

theorem SegFreePc.tail {a : Assumption} {pc : Nat} (h : SegFreePc (a :: A) pc) :
    SegFreePc A pc := fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem SegSites.nil {S : List Nat} : SegSites [] S := nofun

theorem SegSites.cons {a : Assumption} {S : List Nat}
    (ha : ∀ L g (t : TState), t.pc ∉ S → a.segmentRule L g t = none) (h : SegSites A S) :
    SegSites (a :: A) S := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ha
  · exact h b hb

/-- Off the sites, no segment. -/
theorem SegSites.pc {S : List Nat} {pc : Nat} (h : SegSites A S) (hpc : pc ∉ S) :
    SegFreePc A pc :=
  fun a ha L g t ht => h a ha L g t (ht ▸ hpc)

theorem noSegments_nil : NoSegments [] := nofun

theorem NoSegments.cons {a : Assumption} (ha : ∀ L g t, a.segmentRule L g t = none)
    (hA : NoSegments A) : NoSegments (a :: A) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ha
  · exact hA b hb

theorem NoSegments.tail {a : Assumption} (h : NoSegments (a :: A)) : NoSegments A :=
  fun b hb => h b (List.mem_cons_of_mem _ hb)

/-- Without segments, no segment at any state. -/
theorem NoSegments.segFreeAt (hA : NoSegments A) : SegFreeAt A L g t :=
  fun a ha => hA a ha L g t

/-- Without segments, no segment at any position. -/
theorem NoSegments.segFreePc (hA : NoSegments A) {pc : Nat} : SegFreePc A pc :=
  fun a ha L g t _ => hA a ha L g t

/-- Without segments, no segment off any site list. -/
theorem NoSegments.segSites (hA : NoSegments A) {S : List Nat} : SegSites A S :=
  fun a ha L g t _ => hA a ha L g t

/-- Without segments, the local step is the local rule. -/
theorem NoSegments.exec (hA : NoSegments A) {op : Op} :
    execLocalA A L g t op = execLocalRule A L g t op :=
  execLocalA_noSegment fun a ha => hA a ha L g t

end SegFreeApi

/-- A `segmentExact` takes no segment at a `pc` outside its sites. -/
theorem segmentExact_segFreePc {σ : Type} [DecidableEq σ] {K : Kernel} {name : String}
    {T : Assumption.SegTemplate σ} {sites : List Nat} {why : String} {pc : Nat}
    (h : sites.contains pc = false) :
    ∀ L g (t : TState), t.pc = pc →
      (Assumption.segmentExact K name T sites why).segmentRule L g t = none := by
  intro L g t ht
  have h' : pc ∉ sites := by simpa using h
  simp [Assumption.segmentExact, ht, h']

/-- A `pairEvenAt` takes no segment at a `pc` outside its sites. -/
theorem pairEvenAt_segFreePc {K : Kernel} {name : String} {sites : List Nat} {why : String}
    {pc : Nat} (h : sites.contains pc = false) :
    ∀ L g (t : TState), t.pc = pc →
      (Assumption.pairEvenAt K name sites why).segmentRule L g t = none := by
  intro L g t ht
  have h' : pc ∉ sites := by simpa using h
  simp [Assumption.pairEvenAt, ht, h']

/-- The segments of a `segmentExact` start at its sites. -/
theorem segmentExact_segSites {σ : Type} [DecidableEq σ] {K : Kernel} {name : String}
    {T : Assumption.SegTemplate σ} {sites S : List Nat} {why : String}
    (h : ∀ s ∈ sites, s ∈ S) :
    ∀ L g (t : TState), t.pc ∉ S →
      (Assumption.segmentExact K name T sites why).segmentRule L g t = none := by
  intro L g t ht
  have : t.pc ∉ sites := fun hm => ht (h _ hm)
  simp [Assumption.segmentExact, this]

/-- The segments of a `pairEvenAt` start at its sites. -/
theorem pairEvenAt_segSites {K : Kernel} {name : String} {sites S : List Nat} {why : String}
    (h : ∀ s ∈ sites, s ∈ S) :
    ∀ L g (t : TState), t.pc ∉ S →
      (Assumption.pairEvenAt K name sites why).segmentRule L g t = none := by
  intro L g t ht
  have : t.pc ∉ sites := fun hm => ht (h _ hm)
  simp [Assumption.pairEvenAt, this]

/-! ### `PlainNonFloatOffSeg`: plain dispatch away from the segment sites -/

/-- An operation no ideal-real or approximate-as-exact form names. -/
def PlainOp (op : Op) : Prop :=
  Assumption.FloatForm.ofOp op = none ∧ Assumption.ApproxForm.ofOp op = none

/-- `PlainNonFloat` generalized to assumption lists with segments: every segment starts at a pc
of `segPcs` (an `outParam`, computed from the list by instance search: the site lists of its
`segmentExact` and `pairEvenAt` assumptions, concatenated), and no assumption has a local rule
for an operation no floating (`FloatForm`) or approximate (`ApproxForm`) form names. Then
`execLocalA_eq_execLocal_of_not_mem` reduces the local step to Core's `execLocal` at every
`t.pc ∉ segPcs`. -/
class PlainNonFloatOffSeg (A : List Assumption) (segPcs : outParam (List Nat)) : Prop where
  noSeg : ∀ a ∈ A, ∀ L g (t : TState), t.pc ∉ segPcs → a.segmentRule L g t = none
  noPlainLocal : ∀ a ∈ A, ∀ L g t op, PlainOp op → a.localRule L g t op = none

namespace PlainNonFloatOffSeg

theorem segSites {A : List Assumption} {S : List Nat} (h : PlainNonFloatOffSeg A S) :
    SegSites A S := h.noSeg

/-- Prepend an assumption without segments and without local rules on plain operations. -/
theorem cons_of {a : Assumption} {A : List Assumption} {S : List Nat}
    (hs : ∀ L g t, a.segmentRule L g t = none)
    (hl : ∀ L g t op, PlainOp op → a.localRule L g t op = none)
    (h : PlainNonFloatOffSeg A S) : PlainNonFloatOffSeg (a :: A) S where
  noSeg b hb L g t hpc := by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hs L g t
    · exact h.noSeg b hb L g t hpc
  noPlainLocal b hb L g t op hp := by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hl L g t op hp
    · exact h.noPlainLocal b hb L g t op hp

/-- Prepend an assumption whose segments start at `sites` and without local rules. -/
theorem cons_sites {a : Assumption} {A : List Assumption} {sites S : List Nat}
    (hs : ∀ L g (t : TState), t.pc ∉ sites → a.segmentRule L g t = none)
    (hl : ∀ L g t op, a.localRule L g t op = none)
    (h : PlainNonFloatOffSeg A S) : PlainNonFloatOffSeg (a :: A) (sites ++ S) where
  noSeg b hb L g t hpc := by
    have h1 : t.pc ∉ sites := fun hm => hpc (List.mem_append_left _ hm)
    have h2 : t.pc ∉ S := fun hm => hpc (List.mem_append_right _ hm)
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hs L g t h1
    · exact h.noSeg b hb L g t h2
  noPlainLocal b hb L g t op hp := by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hl L g t op
    · exact h.noPlainLocal b hb L g t op hp

/-- A larger site list also bounds the segments. -/
theorem mono {A : List Assumption} {S S' : List Nat} (h : PlainNonFloatOffSeg A S)
    (hS : ∀ s ∈ S, s ∈ S') : PlainNonFloatOffSeg A S' where
  noSeg a ha L g t hpc := h.noSeg a ha L g t fun hm => hpc (hS _ hm)
  noPlainLocal := h.noPlainLocal

end PlainNonFloatOffSeg

section PlainNonFloatOffSegInstances
variable {name why : String} {rest : List Assumption} {S : List Nat}

instance plainNonFloatOffSeg_nil : PlainNonFloatOffSeg [] [] where
  noSeg _ h := nomatch h
  noPlainLocal _ h := nomatch h

instance plainNonFloatOffSeg_idealReal {s : Assumption.IdealScope}
    [h : PlainNonFloatOffSeg rest S] :
    PlainNonFloatOffSeg (Assumption.idealReal name s why :: rest) S :=
  .cons_of (fun _ _ _ => rfl) (fun _ _ _ _ hp => by simp [Assumption.idealReal, hp.1]) h

instance plainNonFloatOffSeg_approxExact {fs : List Assumption.ApproxForm}
    [h : PlainNonFloatOffSeg rest S] :
    PlainNonFloatOffSeg (Assumption.approxExact name fs why :: rest) S :=
  .cons_of (fun _ _ _ => rfl) (fun _ _ _ _ hp => by simp [Assumption.approxExact, hp.2]) h

instance plainNonFloatOffSeg_clusterScopeMbarAt {sites : List Nat}
    [h : PlainNonFloatOffSeg rest S] :
    PlainNonFloatOffSeg (Assumption.clusterScopeMbarAt name sites why :: rest) S :=
  .cons_of (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) h

instance plainNonFloatOffSeg_pollAgreeAt {sites : List Nat} [h : PlainNonFloatOffSeg rest S] :
    PlainNonFloatOffSeg (Assumption.pollAgreeAt name sites why :: rest) S :=
  .cons_of (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) h

instance plainNonFloatOffSeg_tcLdDataflowAt {K : Kernel} {sites : List Nat}
    [h : PlainNonFloatOffSeg rest S] :
    PlainNonFloatOffSeg (Assumption.tcLdDataflowAt K name sites why :: rest) S :=
  .cons_of (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) h

instance plainNonFloatOffSeg_commitOrderAt {sites : List Nat} [h : PlainNonFloatOffSeg rest S] :
    PlainNonFloatOffSeg (Assumption.commitOrderAt name sites why :: rest) S :=
  .cons_of (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) h

instance plainNonFloatOffSeg_ncReadOnly {sites : List Nat} [h : PlainNonFloatOffSeg rest S] :
    PlainNonFloatOffSeg (Assumption.ncReadOnly name sites why :: rest) S :=
  .cons_of (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) h

instance plainNonFloatOffSeg_setMaxNRegSyncAt {sites : List Nat}
    [h : PlainNonFloatOffSeg rest S] :
    PlainNonFloatOffSeg (Assumption.setMaxNRegSyncAt name sites why :: rest) S :=
  .cons_of (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) h

instance plainNonFloatOffSeg_segmentExact {σ : Type} [DecidableEq σ] {K : Kernel}
    {T : Assumption.SegTemplate σ} {sites : List Nat} [h : PlainNonFloatOffSeg rest S] :
    PlainNonFloatOffSeg (Assumption.segmentExact K name T sites why :: rest) (sites ++ S) :=
  .cons_sites (segmentExact_segSites fun _ hs => hs) (fun _ _ _ _ => rfl) h

instance plainNonFloatOffSeg_pairEvenAt {K : Kernel} {sites : List Nat}
    [h : PlainNonFloatOffSeg rest S] :
    PlainNonFloatOffSeg (Assumption.pairEvenAt K name sites why :: rest) (sites ++ S) :=
  .cons_sites (pairEvenAt_segSites fun _ hs => hs) (fun _ _ _ _ => rfl) h

end PlainNonFloatOffSegInstances

/-- **The local step away from the segment sites is Core's rule**: for an assumption list with
a `PlainNonFloatOffSeg` instance, at a state whose `pc` is no segment site and an operation no
floating or approximate form names. -/
theorem execLocalA_eq_execLocal_of_not_mem {A : List Assumption} {segPcs : List Nat}
    [hA : PlainNonFloatOffSeg A segPcs] {L : Launch} {g : Nat} {t : TState} {op : Op}
    (hnf : Assumption.FloatForm.ofOp op = none := by rfl)
    (hna : Assumption.ApproxForm.ofOp op = none := by rfl)
    (hpc : t.pc ∉ segPcs := by first | decide | simp_all | omega) :
    execLocalA A L g t op = execLocal L g t op :=
  execLocalA_of_noSeg_noRule (fun a ha => hA.noSeg a ha L g t hpc)
    (fun a ha => hA.noPlainLocal a ha L g t op ⟨hnf, hna⟩)

/-- `execLocalA_eq_execLocal_of_not_mem` with the side conditions first, for `simp`. -/
theorem execLocalA_of_plainOffSeg {A : List Assumption} {segPcs : List Nat}
    [hA : PlainNonFloatOffSeg A segPcs] {L : Launch} {g : Nat} {t : TState} {op : Op}
    (hpc : t.pc ∉ segPcs) (hnf : Assumption.FloatForm.ofOp op = none)
    (hna : Assumption.ApproxForm.ofOp op = none) :
    execLocalA A L g t op = execLocal L g t op :=
  execLocalA_eq_execLocal_of_not_mem hnf hna hpc

/-! ### The `pairEvenAt` peer-bit step -/

/-- The first assumption that selects a segment gives the local step. -/
theorem execLocalA_select {A₁ A₂ : List Assumption} {a : Assumption} {L : Launch} {g : Nat}
    {t : TState} {r : Exec TState} (h₁ : SegFreeAt A₁ L g t) (ha : a.segmentRule L g t = some r)
    {op : Op} : execLocalA (A₁ ++ a :: A₂) L g t op = r := by
  unfold execLocalA
  rw [List.findSome?_append, List.findSome?_eq_none_iff.mpr h₁, Option.none_or,
    List.findSome?_cons, ha]

/-- At one of its sites, between instructions, at `and.b32 d, a, -16777217`, a `pairEvenAt`
takes the peer-bit step. -/
theorem pairEvenAt_select {K : Kernel} {name : String} {sites : List Nat} {why : String}
    {L : Launch} {g : Nat} {t : TState} {d a : Nat} (hs : t.pc ∈ sites) (hsub : t.sub = 0)
    (hc : K.code[t.pc]? = some ⟨none, .int ⟨.and, .int .b 32, false, [some d],
      [.reg a, .imm Assumption.peerBitMask]⟩⟩) :
    (Assumption.pairEvenAt K name sites why).segmentRule L g t =
      some (Assumption.execPairEven L g t d a) := by
  simp [Assumption.pairEvenAt, hs, hsub, hc]

/-- The peer-bit step of a register holding a `.shared::cta` window address below `2 ^ 24`, in
a launch whose cluster of the executing CTA has even size: the even CTA's byte. -/
theorem execPairEven_ok {L : Launch} {g : Nat} {t : TState} {d a w : Nat} {x : BitVec 64}
    {even : Nat} (hr : t.regs a = some (.bits w x)) (hoff : (truncBits 32 x).toNat < 2 ^ 24)
    (hcl : L.clusterSizeOf (g / L.block) % 2 = 0)
    (hp : L.peerCta (g / L.block) (L.rankOfCta (g / L.block) / 2 * 2) = some even) :
    Assumption.execPairEven L g t d a = .ok (next (setReg t d
      (.ptr 32 false (.shared (g / L.block) even)
        (BitVec.ofNat 64 (truncBits 32 x).toNat)))) := by
  have hoff' : (truncBits 32 x).toNat < 16777216 := hoff
  simp [Assumption.execPairEven, readReg, hr, hoff', hcl, hp, bind, Except.bind, pure,
    Except.pure]

/-- **The `pairEvenAt` local step** (`and.b32 d, a, -16777217` at a selected site): the assumptions
before the `pairEvenAt` take no segment, and the step gives the even CTA's `.shared::cluster`
pointer to the same byte. -/
theorem execLocalA_pairEvenAt {A₁ A₂ : List Assumption} {K : Kernel} {name why : String}
    {sites : List Nat} {L : Launch} {g : Nat} {t : TState} {d a w : Nat} {x : BitVec 64}
    {even : Nat} {op : Op} (h₁ : SegFreeAt A₁ L g t) (hs : t.pc ∈ sites) (hsub : t.sub = 0)
    (hc : K.code[t.pc]? = some ⟨none, .int ⟨.and, .int .b 32, false, [some d],
      [.reg a, .imm Assumption.peerBitMask]⟩⟩)
    (hr : t.regs a = some (.bits w x)) (hoff : (truncBits 32 x).toNat < 2 ^ 24)
    (hcl : L.clusterSizeOf (g / L.block) % 2 = 0)
    (hp : L.peerCta (g / L.block) (L.rankOfCta (g / L.block) / 2 * 2) = some even) :
    execLocalA (A₁ ++ Assumption.pairEvenAt K name sites why :: A₂) L g t op =
      .ok (next (setReg t d (.ptr 32 false (.shared (g / L.block) even)
        (BitVec.ofNat 64 (truncBits 32 x).toNat)))) := by
  rw [execLocalA_select h₁ (pairEvenAt_select hs hsub hc), execPairEven_ok hr hoff hcl hp]

/-- **The `pairEvenAt` step as one `Tau` step** of thread `g` of `K`. -/
theorem step_pairEvenAt {A₁ A₂ : List Assumption} {K : Kernel} {name why : String}
    {sites : List Nat} {L : Launch} {g : Nat} {t : TState} {d a w : Nat} {x : BitVec 64}
    {even : Nat} (hf : t.fault = none) (h₁ : SegFreeAt A₁ L g t) (hs : t.pc ∈ sites)
    (hsub : t.sub = 0)
    (hc : K.code[t.pc]? = some ⟨none, .int ⟨.and, .int .b 32, false, [some d],
      [.reg a, .imm Assumption.peerBitMask]⟩⟩)
    (hr : t.regs a = some (.bits w x)) (hoff : (truncBits 32 x).toNat < 2 ^ 24)
    (hcl : L.clusterSizeOf (g / L.block) % 2 = 0)
    (hp : L.peerCta (g / L.block) (L.rankOfCta (g / L.block) / 2 * 2) = some even) :
    Tau K (A₁ ++ Assumption.pairEvenAt K name sites why :: A₂) L g t
      (next (setReg t d (.ptr 32 false (.shared (g / L.block) even)
        (BitVec.ofNat 64 (truncBits 32 x).toNat)))) :=
  out_tau hf hc rfl rfl (execLocalA_pairEvenAt h₁ hs hsub hc hr hoff hcl hp)

end AssumptionDispatch

/-! ## 4b. Local Execution of Parameter, Address and Pointer Instructions -/

section LocalExec
variable {L : Launch} {g : Nat} {t : TState}

/-- Truncating a 64-bit vector to 64 bits keeps it. -/
theorem exec_truncBits_64 (x : BitVec 64) : truncBits 64 x = x := by
  apply BitVec.eq_of_toNat_eq
  simp [truncBits, Nat.mod_eq_of_lt x.isLt]

private theorem exec_toNat_ofNat {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

private theorem exec_truncBits_ofNat {w n : Nat} (hn : n < 2 ^ w) (hw : w ≤ 64) :
    truncBits w (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  have h64 : n < 2 ^ 64 := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hw)
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt hn]

/-! ### By-value parameter objects (`ld.param`) -/

/-- The little-endian number in the `n` bytes of parameter object `name` from byte `off`; a
byte the launch does not supply counts as zero. -/
def paramNat (L : Launch) (name : String) (off : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ((L.paramBytes name off).getD 0).toNat + 256 * paramNat L name (off + 1) n

/-- The launch supplies the `n` bytes of parameter object `name` from byte `off`. -/
def ParamSupplied (L : Launch) (name : String) (off n : Nat) : Prop :=
  ∀ k < n, ∃ b, L.paramBytes name (off + k) = some b

theorem ParamSupplied.mono {name : String} {off n m : Nat} (h : ParamSupplied L name off n)
    (hm : m ≤ n) : ParamSupplied L name off m :=
  fun k hk => h k (by omega)

theorem ParamSupplied.shift {name : String} {off n k : Nat} (h : ParamSupplied L name off n)
    (hk : k ≤ n) : ParamSupplied L name (off + k) (n - k) := fun j hj => by
  obtain ⟨b, hb⟩ := h (k + j) (by omega)
  exact ⟨b, by rw [Nat.add_assoc]; exact hb⟩

theorem paramObjectBits_eq {name : String} :
    ∀ {off n : Nat}, ParamSupplied L name off n →
      paramObjectBits L name off n = .ok (paramNat L name off n)
  | _, 0, _ => rfl
  | off, n + 1, h => by
    obtain ⟨b, hb⟩ := h 0 (Nat.succ_pos n)
    have hr : ParamSupplied L name (off + 1) n := fun k hk => by
      obtain ⟨b', hb'⟩ := h (k + 1) (by omega)
      exact ⟨b', by rw [show off + 1 + k = off + (k + 1) by omega]; exact hb'⟩
    rw [Nat.add_zero] at hb
    simp only [paramObjectBits, paramNat, hb, paramObjectBits_eq hr, Option.getD_some, bind,
      Except.bind, pure, Except.pure]

/-- The registers after loading consecutive `w`-bit elements from byte `off` into `ds`. -/
def loadParamRegs (L : Launch) (w dw : Nat) (p : String) (t : TState) : Nat → List Nat → TState
  | _, [] => t
  | off, d :: ds =>
    loadParamRegs L w dw p (setReg t d (paramElem w dw (paramNat L p off (w / 8))))
      (off + w / 8) ds

@[simp] theorem loadParamRegs_nil {w dw : Nat} {p : String} {off : Nat} :
    loadParamRegs L w dw p t off [] = t := rfl

@[simp] theorem loadParamRegs_cons {w dw : Nat} {p : String} {off d : Nat} {ds : List Nat} :
    loadParamRegs L w dw p t off (d :: ds) =
      loadParamRegs L w dw p (setReg t d (paramElem w dw (paramNat L p off (w / 8))))
        (off + w / 8) ds := rfl

theorem loadParamObject_eq {w dw : Nat} {p : String} :
    ∀ {t : TState} {off : Nat} {ds : List Nat}, ParamSupplied L p off (w / 8 * ds.length) →
      loadParamObject L w dw p t off ds = .ok (loadParamRegs L w dw p t off ds)
  | _, _, [], _ => rfl
  | t, off, d :: ds, h => by
    have h1 : ParamSupplied L p off (w / 8) := fun k hk =>
      h k (by simp only [List.length_cons]; rw [Nat.mul_succ]; omega)
    have h2 : ParamSupplied L p (off + w / 8) (w / 8 * ds.length) := fun k hk => by
      obtain ⟨b, hb⟩ := h (w / 8 + k) (by simp only [List.length_cons]; rw [Nat.mul_succ]; omega)
      exact ⟨b, by rw [show off + w / 8 + k = off + (w / 8 + k) by omega]; exact hb⟩
    simp only [loadParamObject, loadParamRegs, paramObjectBits_eq h1, bind, Except.bind]
    exact loadParamObject_eq h2

/-- One destination register. -/
theorem loadParamObject_one {w dw : Nat} {p : String} {off d : Nat}
    (h : ParamSupplied L p off (w / 8)) :
    loadParamObject L w dw p t off [d] =
      .ok (setReg t d (paramElem w dw (paramNat L p off (w / 8)))) :=
  loadParamObject_eq (by simpa using h)

/-- Two destination registers (`.v2`). -/
theorem loadParamObject_two {w dw : Nat} {p : String} {off d₀ d₁ : Nat}
    (h : ParamSupplied L p off (w / 8 * 2)) :
    loadParamObject L w dw p t off [d₀, d₁] =
      .ok (setReg (setReg t d₀ (paramElem w dw (paramNat L p off (w / 8)))) d₁
        (paramElem w dw (paramNat L p (off + w / 8) (w / 8)))) :=
  loadParamObject_eq (by simpa using h)

private theorem exec_filterMap_map_some (ds : List Nat) : (ds.map some).filterMap id = ds := by
  induction ds <;> simp_all

/-- **`ld.param` of a by-value parameter object** `[p + off]` whose bytes the launch supplies:
register `j` of `ds` receives element `j` (`w` bits, in a `dw`-bit register: the same width or
zero-extended). `hr` is the rule premise, by `rfl` for a concrete access. -/
theorem execLocal_ldParamObject {w dw off : Nat} {ds : List Nat} {p : String} {ty : DType}
    {ext : MemExt} (hext : ext = .same ∧ dw = w ∨ ext = .zero dw)
    (h : ParamSupplied L p off (w / 8 * ds.length)) (hw : ty.width = w)
    (hr : MemAccess.rule
      { kind := .load, space := some .param, sem := .weak, elem := ty, vec := ds.length,
        ext := ext, addr := ⟨.param p true, (off : Int)⟩, dsts := ds.map some } =
        some .threadMove) :
    execLocal L g t (.mem
      { kind := .load, space := some .param, sem := .weak, elem := ty, vec := ds.length,
        ext := ext, addr := ⟨.param p true, (off : Int)⟩, dsts := ds.map some }) =
      .ok (next (loadParamRegs L w dw p t off ds)) := by
  subst hw
  rw [execLocal_mem hr]
  rcases hext with ⟨rfl, rfl⟩ | rfl <;>
    simp only [execMove, MemAccess.regs, exec_filterMap_map_some, Int.toNat_natCast,
      loadParamObject_eq h, Functor.map, Except.map]

/-- **`ld.param` through a register pointer** `[%r + off]` to a by-value parameter object: the
register holds the parameter-space pointer to object `p` (offset 0), the access lies in the
object and is aligned to its size, and the launch supplies the bytes. -/
theorem execLocal_ldParamReg {r rw pw w dw off : Nat} {ds : List Nat} {p : String} {ty : DType}
    {ext : MemExt} {decl : ParamObjectDecl} {base : Nat}
    (hext : ext = .same ∧ dw = w ∨ ext = .zero dw) (hw : ty.width = w)
    (hreg : t.regs r = some (.ptr pw false (.param p) 0))
    (hobj : L.paramObjects p = some (decl, base))
    (hin : off + w / 8 * ds.length ≤ decl.bytes)
    (hal : 0 < w / 8 * ds.length ∧ off % (w / 8 * ds.length) = 0 ∧
      decl.alignment % (w / 8 * ds.length) = 0)
    (h : ParamSupplied L p off (w / 8 * ds.length))
    (hr : MemAccess.rule
      { kind := .load, space := some .param, sem := .weak, elem := ty, vec := ds.length,
        ext := ext, addr := ⟨.reg r rw, (off : Int)⟩, dsts := ds.map some } =
        some .threadMove) :
    execLocal L g t (.mem
      { kind := .load, space := some .param, sem := .weak, elem := ty, vec := ds.length,
        ext := ext, addr := ⟨.reg r rw, (off : Int)⟩, dsts := ds.map some }) =
      .ok (next (loadParamRegs L w dw p t off ds)) := by
  subst hw
  rw [execLocal_mem hr]
  have hpo : paramObjectOf L t r (off : Int) (ty.width / 8 * ds.length) = .ok p := by
    simp [paramObjectOf, readReg, hreg, hobj, hin, hal, bind, Except.bind, pure, Except.pure]
  rcases hext with ⟨rfl, rfl⟩ | rfl <;>
    simp only [execMove, MemAccess.regs, exec_filterMap_map_some, Int.toNat_natCast, hpo,
      loadParamObject_eq h, Functor.map, Except.map, bind, Except.bind]

/-- `ld.param.b32 d, [p + off]`. -/
theorem execLocal_ldParam_b32 {p : String} {off d : Nat} (h : ParamSupplied L p off 4) :
    execLocal L g t (.mem
      { kind := .load, space := some .param, sem := .weak, elem := .int .b 32,
        addr := ⟨.param p true, (off : Int)⟩, dsts := [some d] }) =
      .ok (next (setReg t d (.bits 32 (BitVec.ofNat 64 (paramNat L p off 4))))) := by
  have := execLocal_ldParamObject (L := L) (g := g) (t := t) (ds := [d]) (ty := .int .b 32)
    (dw := 32) (Or.inl ⟨rfl, rfl⟩) (by simpa using h) rfl rfl
  simpa [loadParamRegs, paramElem] using this

/-- `ld.param.b64 d, [p + off]`. -/
theorem execLocal_ldParam_b64 {p : String} {off d : Nat} (h : ParamSupplied L p off 8) :
    execLocal L g t (.mem
      { kind := .load, space := some .param, sem := .weak, elem := .int .b 64,
        addr := ⟨.param p true, (off : Int)⟩, dsts := [some d] }) =
      .ok (next (setReg t d (.bits 64 (BitVec.ofNat 64 (paramNat L p off 8))))) := by
  have := execLocal_ldParamObject (L := L) (g := g) (t := t) (ds := [d]) (ty := .int .b 64)
    (dw := 64) (Or.inl ⟨rfl, rfl⟩) (by simpa using h) rfl rfl
  simpa [loadParamRegs, paramElem] using this

/-- `ld.param.v2.b32 {d₀, d₁}, [p + off]`. -/
theorem execLocal_ldParam_v2_b32 {p : String} {off d₀ d₁ : Nat} (h : ParamSupplied L p off 8) :
    execLocal L g t (.mem
      { kind := .load, space := some .param, sem := .weak, elem := .int .b 32, vec := 2,
        addr := ⟨.param p true, (off : Int)⟩, dsts := [some d₀, some d₁] }) =
      .ok (next (setReg (setReg t d₀ (.bits 32 (BitVec.ofNat 64 (paramNat L p off 4)))) d₁
        (.bits 32 (BitVec.ofNat 64 (paramNat L p (off + 4) 4))))) := by
  have := execLocal_ldParamObject (L := L) (g := g) (t := t) (ds := [d₀, d₁])
    (ty := .int .b 32) (dw := 32) (Or.inl ⟨rfl, rfl⟩) (by simpa using h) rfl rfl
  simpa [loadParamRegs, paramElem] using this

/-- `ld.param.v2.b8 {d₀, d₁}, [p + off]` into `.b16` registers (zero-extended). -/
theorem execLocal_ldParam_v2_b8_zext16 {p : String} {off d₀ d₁ : Nat}
    (h : ParamSupplied L p off 2) :
    execLocal L g t (.mem
      { kind := .load, space := some .param, sem := .weak, elem := .int .b 8, vec := 2,
        ext := .zero 16, addr := ⟨.param p true, (off : Int)⟩, dsts := [some d₀, some d₁] }) =
      .ok (next (setReg (setReg t d₀ (.bits 16 (BitVec.ofNat 64 (paramNat L p off 1)))) d₁
        (.bits 16 (BitVec.ofNat 64 (paramNat L p (off + 1) 1))))) := by
  have := execLocal_ldParamObject (L := L) (g := g) (t := t) (ds := [d₀, d₁])
    (ty := .int .b 8) (dw := 16) (Or.inr rfl) (by simpa [DType.width] using h) rfl rfl
  simpa [loadParamRegs, paramElem, DType.width] using this

/-- `ld.param.b32 d, [%r + off]` through a register pointer to a by-value parameter object. -/
theorem execLocal_ldParamReg_b32 {r rw pw off d base : Nat} {p : String}
    {decl : ParamObjectDecl} (hreg : t.regs r = some (.ptr pw false (.param p) 0))
    (hobj : L.paramObjects p = some (decl, base)) (hin : off + 4 ≤ decl.bytes)
    (hoff : off % 4 = 0) (halign : decl.alignment % 4 = 0) (h : ParamSupplied L p off 4)
    (hrw : rw = 32 ∨ rw = 64) :
    execLocal L g t (.mem
      { kind := .load, space := some .param, sem := .weak, elem := .int .b 32,
        addr := ⟨.reg r rw, (off : Int)⟩, dsts := [some d] }) =
      .ok (next (setReg t d (.bits 32 (BitVec.ofNat 64 (paramNat L p off 4))))) := by
  have := execLocal_ldParamReg (L := L) (g := g) (t := t) (ds := [d]) (ty := .int .b 32)
    (dw := 32) (rw := rw) (Or.inl ⟨rfl, rfl⟩) rfl hreg hobj (by simpa using hin)
    (by simpa using ⟨hoff, halign⟩) (by simpa using h)
    (by rcases hrw with rfl | rfl <;> rfl)
  simpa [loadParamRegs, paramElem] using this

/-- `ld.param.b64 d, [%r + off]` through a register pointer to a by-value parameter object. -/
theorem execLocal_ldParamReg_b64 {r rw pw off d base : Nat} {p : String}
    {decl : ParamObjectDecl} (hreg : t.regs r = some (.ptr pw false (.param p) 0))
    (hobj : L.paramObjects p = some (decl, base)) (hin : off + 8 ≤ decl.bytes)
    (hoff : off % 8 = 0) (halign : decl.alignment % 8 = 0) (h : ParamSupplied L p off 8)
    (hrw : rw = 32 ∨ rw = 64) :
    execLocal L g t (.mem
      { kind := .load, space := some .param, sem := .weak, elem := .int .b 64,
        addr := ⟨.reg r rw, (off : Int)⟩, dsts := [some d] }) =
      .ok (next (setReg t d (.bits 64 (BitVec.ofNat 64 (paramNat L p off 8))))) := by
  have := execLocal_ldParamReg (L := L) (g := g) (t := t) (ds := [d]) (ty := .int .b 64)
    (dw := 64) (rw := rw) (Or.inl ⟨rfl, rfl⟩) rfl hreg hobj (by simpa using hin)
    (by simpa using ⟨hoff, halign⟩) (by simpa using h)
    (by rcases hrw with rfl | rfl <;> rfl)
  simpa [loadParamRegs, paramElem] using this

/-! ### Symbol moves -/

/-- `mov.b64 d, param` (or `.b32`): the parameter-space pointer to the parameter object. -/
theorem execLocal_mov_paramSym {k : IType} {w d : Nat} {name : String} (hw : w = 32 ∨ w = 64) :
    execLocal L g t (.move ⟨.scalar, .int k w, [some d], [.paramSym name]⟩) =
      .ok (next (setReg t d (.ptr w false (.param name) 0))) := by
  rcases hw with rfl | rfl <;>
    simp [execLocal_move, MoveInstr.rule, execMove, readValue, DType.width, Value.bytes, bind,
      Except.bind, pure, Except.pure]

/-- `mov.b32 d, smem` (or `.b64`): the window address of a `.shared` variable, as a number. -/
theorem execLocal_mov_sharedSym {k : IType} {w d off : Nat} (hw : w = 32 ∨ w = 64) :
    execLocal L g t (.move ⟨.scalar, .int k w, [some d], [.sharedSym off]⟩) =
      .ok (next (setReg t d (.bits w (truncBits w (BitVec.ofNat 64 (L.sharedBase + off)))))) := by
  rcases hw with rfl | rfl <;>
    simp [execLocal_move, MoveInstr.rule, execMove, readValue, readBits, DType.width,
      Value.bytes, bind, Except.bind, pure, Except.pure]

/-! ### `cvta` -/

/-- `cvta.param.u64 d, %r`: a parameter-space pointer becomes a generic one. -/
theorem execLocal_cvta_param_reg {d r : Nat} {name : String} {off : BitVec 64}
    (hr : t.regs r = some (.ptr 64 false (.param name) off)) :
    execLocal L g t (.addr (.cvta false .param 64 d (.reg r))) =
      .ok (next (setReg t d (.ptr 64 true (.param name) off))) := by
  rw [execLocal_cvta rfl]
  simp [execCvta, readValue, readReg, hr, bind, Except.bind, pure, Except.pure]

/-- `cvta.param.u64 d, param`: the generic pointer to the parameter object. -/
theorem execLocal_cvta_param_sym {d : Nat} {name : String} :
    execLocal L g t (.addr (.cvta false .param 64 d (.paramSym name))) =
      .ok (next (setReg t d (.ptr 64 true (.param name) 0))) := by
  rw [execLocal_cvta rfl]
  simp [execCvta, readValue, bind, Except.bind, pure, Except.pure]

/-- `cvta.to.global.u64 d, %r` (and `cvta.global.u64`): the 64-bit number. -/
theorem execLocal_cvta_global {toG : Bool} {d r w : Nat} {x : BitVec 64}
    (hr : t.regs r = some (.bits w x)) :
    execLocal L g t (.addr (.cvta toG .global 64 d (.reg r))) =
      .ok (next (setReg t d (.bits 64 x))) := by
  rw [execLocal_cvta (by cases toG <;> rfl), execCvta_global]
  simp [readBits, readReg, hr, exec_truncBits_64, bind, Except.bind, pure, Except.pure]

/-- `cvta.shared.u64 d, %r` of a `.shared::cta` window address `n < 2 ^ 32`: the generic pointer
to byte `n` of the executing CTA. -/
theorem execLocal_cvta_shared {d r w n : Nat} (hr : t.regs r = some (.bits w (BitVec.ofNat 64 n)))
    (hn : n < 2 ^ 32) (hg : g < L.threads) (hc : g / L.block < L.grid) :
    execLocal L g t (.addr (.cvta false (.shared .cta) 64 d (.reg r))) =
      .ok (next (setReg t d
        (.ptr 64 true (.shared (g / L.block) (g / L.block)) (BitVec.ofNat 64 n)))) := by
  have hn64 : n < 2 ^ 64 := by omega
  have hn' : n < 4294967296 := hn
  rw [execLocal_cvta rfl, execCvta_shared]
  simp [readSharedAddress, readValue, readReg, hr, exec_truncBits_64, exec_toNat_ofNat hn64, hg,
    hc, hn', bind, Except.bind, pure, Except.pure]

/-- `cvta.to.shared::cluster.u64 d, %r` of a generic shared pointer of the executing CTA's making:
the `.shared::cluster` pointer to the same byte. -/
theorem execLocal_cvta_to_sharedCluster {d r cta : Nat} {off : BitVec 64}
    (hr : t.regs r = some (.ptr 64 true (.shared (g / L.block) cta) off))
    (hg : g < L.threads) (hcta : cta < L.grid)
    (hcl : L.clusterOfCta cta = L.clusterOfCta (g / L.block)) (hoff : off.toNat < 2 ^ 32) :
    execLocal L g t (.addr (.cvta true (.shared .cluster) 64 d (.reg r))) =
      .ok (next (setReg t d
        (.ptr 64 false (.shared (g / L.block) cta) (BitVec.ofNat 64 off.toNat)))) := by
  have hoff' : off.toNat < 4294967296 := hoff
  rw [execLocal_cvta rfl, execCvta_shared]
  simp [readSharedAddress, readValue, readReg, hr, hg, hcta, hcl, hoff', bind, Except.bind,
    pure, Except.pure]

/-! ### `mapa` -/

/-- `mapa.shared::cluster.u32 d, %a, rank` of a `.shared::cta` window address `n < 2 ^ 32`: the
`.shared::cluster` pointer to byte `n` of the CTA of that rank in the executing CTA's cluster. -/
theorem execLocal_mapa_cluster {d ra w n peer : Nat} {rank : Opnd} {rb : BitVec 64}
    (hr : t.regs ra = some (.bits w (BitVec.ofNat 64 n))) (hn : n < 2 ^ 32)
    (hg : g < L.threads) (hc : g / L.block < L.grid)
    (hrank : readBits L g t 32 rank = .ok rb)
    (hpeer : L.peerCta (g / L.block) rb.toNat = some peer) :
    execLocal L g t (.addr (.mapa false 32 d (.reg ra) rank)) =
      .ok (next (setReg t d (.ptr 32 false (.shared (g / L.block) peer) (BitVec.ofNat 64 n)))) := by
  have hn64 : n < 2 ^ 64 := by omega
  have hn' : n < 4294967296 := hn
  have hloc : readSharedAddress L g t 32 false true (.reg ra) = .ok ⟨.shared, g / L.block, n⟩ := by
    simp [readSharedAddress, readValue, readReg, hr, exec_truncBits_ofNat hn (by decide),
      exec_toNat_ofNat hn64, hg, hc, hn', bind, Except.bind, pure, Except.pure]
  rw [execLocal_shared rfl]
  simp [execSharedAddress, hloc, hrank, Launch.mapShared, hc, hpeer, bind, Except.bind, pure,
    Except.pure]

/-- Rank 0 of a cluster that starts at the CTA itself (e.g. a unit cluster) is the CTA. -/
theorem peerCta_self_zero {L : Launch} {cta : Nat} (hc : cta < L.grid)
    (hstart : L.clusterStart (L.clusterOfCta cta) = cta) (hsz : 0 < L.clusterSizeOf cta) :
    L.peerCta cta 0 = some cta := by
  simp [Launch.peerCta, hstart, hc, hsz]

/-- `mapa.shared::cluster.u32 d, %a, 0` in a cluster starting at the executing CTA (a unit
cluster): the `.shared::cluster` pointer to the CTA's own byte `n`. -/
theorem execLocal_mapa_cluster_self {d ra w n : Nat}
    (hr : t.regs ra = some (.bits w (BitVec.ofNat 64 n))) (hn : n < 2 ^ 32)
    (hg : g < L.threads) (hc : g / L.block < L.grid)
    (hstart : L.clusterStart (L.clusterOfCta (g / L.block)) = g / L.block)
    (hsz : 0 < L.clusterSizeOf (g / L.block)) :
    execLocal L g t (.addr (.mapa false 32 d (.reg ra) (.imm 0))) =
      .ok (next (setReg t d
        (.ptr 32 false (.shared (g / L.block) (g / L.block)) (BitVec.ofNat 64 n)))) :=
  execLocal_mapa_cluster (rb := truncBits 32 (BitVec.ofInt 64 0)) hr hn hg hc rfl
    (by rw [show (truncBits 32 (BitVec.ofInt 64 0)).toNat = 0 by decide]
        exact peerCta_self_zero hc hstart hsz)

/-! ### `prefetch.tensormap` -/

/-- `prefetch.tensormap [a]` of a parameter-space pointer to a valid tensor-map parameter
object: the next instruction. -/
theorem execLocal_prefetchTensorMap {gen : Bool} {w base : Nat} {src : Opnd} {name : String}
    {decl : ParamObjectDecl} (hv : readValue L g t w src = .ok (.ptr w gen (.param name) 0))
    (hw : w = 32 ∨ w = 64) (hobj : L.paramObjects name = some (decl, base))
    (hdecl : decl.name = name) (hb : 0 < decl.bytes) (ha : 0 < decl.alignment)
    (hal : base % decl.alignment = 0) (hfit : base + decl.bytes ≤ 2 ^ w) :
    execLocal L g t (.prefetchTensorMap gen w src) = .ok (next t) := by
  show execTensorMapPrefetch L g t (.prefetchTensorMap gen w src) = _
  simp [execTensorMapPrefetch, hv, hw, hobj, hdecl, hb, ha, hal, hfit, bind, Except.bind, pure,
    Except.pure]

/-- `prefetch.tensormap [param]` of a by-value tensor-map parameter. -/
theorem execLocal_prefetchTensorMap_sym {w base : Nat} {name : String} {decl : ParamObjectDecl}
    (hw : w = 32 ∨ w = 64) (hobj : L.paramObjects name = some (decl, base))
    (hdecl : decl.name = name) (hb : 0 < decl.bytes) (ha : 0 < decl.alignment)
    (hal : base % decl.alignment = 0) (hfit : base + decl.bytes ≤ 2 ^ w) :
    execLocal L g t (.prefetchTensorMap false w (.paramSym name)) = .ok (next t) :=
  execLocal_prefetchTensorMap (by simp [readValue, hw, pure, Except.pure]) hw hobj hdecl hb ha
    hal hfit

/-- `prefetch.tensormap [%r]` of a register holding the pointer to a tensor-map parameter. -/
theorem execLocal_prefetchTensorMap_reg {gen : Bool} {w base r : Nat} {name : String}
    {decl : ParamObjectDecl} (hr : t.regs r = some (.ptr w gen (.param name) 0))
    (hw : w = 32 ∨ w = 64) (hobj : L.paramObjects name = some (decl, base))
    (hdecl : decl.name = name) (hb : 0 < decl.bytes) (ha : 0 < decl.alignment)
    (hal : base % decl.alignment = 0) (hfit : base + decl.bytes ≤ 2 ^ w) :
    execLocal L g t (.prefetchTensorMap gen w (.reg r)) = .ok (next t) :=
  execLocal_prefetchTensorMap (by simp [readValue, readReg, hr, pure, Except.pure]) hw hobj hdecl
    hb ha hal hfit

/-! ### Generic shared pointer arithmetic (`add.s64`) -/

/-- A generic shared pointer moved by `delta` bytes inside the window. -/
theorem offsetPointer_genericShared {o c : Nat} {off : BitVec 64} {delta : Int}
    (hoff : off.toNat < 2 ^ 32) (hlo : 0 ≤ (off.toNat : Int) + delta)
    (hhi : (off.toNat : Int) + delta < 2 ^ 32) :
    offsetPointer 64 (.ptr 64 true (.shared o c) off) delta =
      .ok (.ptr 64 true (.shared o c) (BitVec.ofInt 64 ((off.toNat : Int) + delta))) := by
  have hoff' : off.toNat < 4294967296 := hoff
  have hhi' : (off.toNat : Int) + delta < 4294967296 := hhi
  simp [offsetPointer, hoff', hlo, hhi', pure, Except.pure]

private theorem exec_toSigned_imm {w k : Nat} (hw : w = 32 ∨ w = 64) (hk : k < 2 ^ (w - 1)) :
    toSigned w (truncBits w (BitVec.ofInt 64 (k : Int))) = k := by
  rcases hw with rfl | rfl <;> (
    unfold toSigned
    simp only [BitVec.toNat_ofNat, truncBits, BitVec.toNat_ofInt]
    split_ifs <;> simp_all <;> omega)

/-- `add.s64 d, %r, k` of a generic shared pointer to byte `a`: the pointer to byte `a + k`. -/
theorem execLocal_add_genericSharedPtr {ik : IType} {d r o c a k : Nat}
    (hr : t.regs r = some (.ptr 64 true (.shared o c) (BitVec.ofNat 64 a)))
    (ha : a + k < 2 ^ 32) (hk : k < 2 ^ 63) (hik : ik ≠ .b := by decide) :
    execLocal L g t (.int ⟨.add, .int ik 64, false, [some d], [.reg r, .imm k]⟩) =
      .ok (next (setReg t d (.ptr 64 true (.shared o c) (BitVec.ofNat 64 (a + k))))) := by
  have hka : (BitVec.ofNat 64 a).toNat = a := exec_toNat_ofNat (by omega)
  have hs := exec_toSigned_imm (w := 64) (Or.inr rfl) hk
  have hv : BitVec.ofInt 64 ((a : Int) + k) = BitVec.ofNat 64 (a + k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    omega
  rw [execLocal_int (by cases ik <;> first | rfl | exact absurd rfl hik)]
  have hp : a < 4294967296 := by omega
  have hlo : (0 : Int) ≤ (a : Int) + k := by omega
  have hhi : (a : Int) + k < 2 ^ 32 := by omega
  simp only [execInt, DType.width, readValue, readReg, hr, bind, Except.bind, pure, Except.pure]
  simp only [readBits, offsetPointer, hka, hs, hv, hlo, hhi, bind, Except.bind, pure,
    Except.pure]
  simp [hp]

/-- `add.s64 d, %r, %s` of a generic shared pointer to byte `a` and a register holding `k`. -/
theorem execLocal_add_genericSharedPtr_reg {ik : IType} {d r s o c a k : Nat}
    (hr : t.regs r = some (.ptr 64 true (.shared o c) (BitVec.ofNat 64 a)))
    (hs : t.regs s = some (.bits 64 (BitVec.ofNat 64 k)))
    (ha : a + k < 2 ^ 32) (hk : k < 2 ^ 63) (hik : ik ≠ .b := by decide) :
    execLocal L g t (.int ⟨.add, .int ik 64, false, [some d], [.reg r, .reg s]⟩) =
      .ok (next (setReg t d (.ptr 64 true (.shared o c) (BitVec.ofNat 64 (a + k))))) := by
  have hka : (BitVec.ofNat 64 a).toNat = a := exec_toNat_ofNat (by omega)
  have hsg : toSigned 64 (truncBits 64 (BitVec.ofNat 64 k)) = k := by
    unfold toSigned
    simp only [BitVec.toNat_ofNat, truncBits]
    split_ifs <;> simp_all <;> omega
  have hv : BitVec.ofInt 64 ((a : Int) + k) = BitVec.ofNat 64 (a + k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    omega
  rw [execLocal_int (by cases ik <;> first | rfl | exact absurd rfl hik)]
  have hp : a < 4294967296 := by omega
  have hlo : (0 : Int) ≤ (a : Int) + k := by omega
  have hhi : (a : Int) + k < 2 ^ 32 := by omega
  simp only [execInt, DType.width, readValue, readReg, hr, hs, bind, Except.bind, pure,
    Except.pure]
  simp only [readBits, readReg, hs, offsetPointer, hka, hsg, hv, hlo, hhi, bind, Except.bind,
    pure, Except.pure]
  simp [hp]

/-! ### Swizzle<1,4,3> and SW128 (Swizzle<3,4,3>) address arithmetic

`shr.u64 s, a, 3; and.b64 m, s, M; xor.b64 a', m, a` swizzles a byte address: `M = 16` is
Swizzle<1,4,3> (bit 7 flips bit 4), `M = 112` is SW128 (bits 7–9 flip bits 4–6). On integer
addresses the steps compute the swizzle (`execLocal_shr_u64`, `execLocal_and_b64`,
`execLocal_xor_b64`), which stays in the address's 128-byte row (`swizzle143_div`,
`swizzleSW128_div`). On a generic shared pointer the integer steps have no Core rule (a symbolic
pointer has no bit pattern: `execLocal_shr_u64_ptr`, `execLocal_xor_b64_ptr_left/right`). -/

/-- Swizzle<1,4,3> of a byte address. -/
def swizzle143 (x : Nat) : Nat := x ^^^ ((x >>> 3) &&& 16)

/-- SW128 (Swizzle<3,4,3>) of a byte address. -/
def swizzleSW128 (x : Nat) : Nat := x ^^^ ((x >>> 3) &&& 112)

/-- Xor with a number below `2 ^ n` keeps the quotient by `2 ^ n`. -/
theorem xor_div_two_pow_of_lt {x m n : Nat} (h : m < 2 ^ n) : (x ^^^ m) / 2 ^ n = x / 2 ^ n := by
  rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt h, Nat.xor_zero]

/-- Swizzle<1,4,3> keeps the 128-byte row. -/
theorem swizzle143_div (x : Nat) : swizzle143 x / 128 = x / 128 :=
  xor_div_two_pow_of_lt (n := 7) (lt_of_le_of_lt Nat.and_le_right (by decide))

/-- SW128 keeps the 128-byte row. -/
theorem swizzleSW128_div (x : Nat) : swizzleSW128 x / 128 = x / 128 :=
  xor_div_two_pow_of_lt (n := 7) (lt_of_le_of_lt Nat.and_le_right (by decide))

/-- `shr.u64 d, %r, s` of a 64-bit integer. -/
theorem execLocal_shr_u64 {d r w s : Nat} {x : BitVec 64} (hr : t.regs r = some (.bits w x))
    (hs : s < 64) :
    execLocal L g t (.int ⟨.shr, .int .u 64, false, [some d], [.reg r, .imm s]⟩) =
      .ok (next (setReg t d (.bits 64 (x >>> s)))) := by
  have hs' : (truncBits 32 (BitVec.ofNat 64 s)).toNat = s := by
    simp [truncBits, BitVec.toNat_ofNat]
    omega
  have hs2 : ¬ 64 ≤ s := by omega
  rw [execLocal_int rfl]
  simp [execInt, DType.width, DType.kind?, readBits, readReg, hr, exec_truncBits_64, hs', hs2,
    bind, Except.bind, pure, Except.pure]

/-- `and.b64 d, %r, m` of a 64-bit integer. -/
theorem execLocal_and_b64 {d r w m : Nat} {x : BitVec 64} (hr : t.regs r = some (.bits w x)) :
    execLocal L g t (.int ⟨.and, .int .b 64, false, [some d], [.reg r, .imm m]⟩) =
      .ok (next (setReg t d (.bits 64 (x &&& BitVec.ofNat 64 m)))) := by
  rw [execLocal_int rfl]
  simp [execInt, DType.width, readBits, readReg, hr, exec_truncBits_64, bind, Except.bind, pure,
    Except.pure]

/-- `xor.b64 d, %a, %b` of two 64-bit integers. -/
theorem execLocal_xor_b64 {d a b wa wb : Nat} {x y : BitVec 64}
    (ha : t.regs a = some (.bits wa x)) (hb : t.regs b = some (.bits wb y)) :
    execLocal L g t (.int ⟨.xor, .int .b 64, false, [some d], [.reg a, .reg b]⟩) =
      .ok (next (setReg t d (.bits 64 (x ^^^ y)))) := by
  rw [execLocal_int rfl]
  simp [execInt, DType.width, readBits, readReg, ha, hb, exec_truncBits_64, bind, Except.bind, pure,
    Except.pure]

/-- `shr.u64` of a generic (symbolic) shared pointer has no Core rule. -/
theorem execLocal_shr_u64_ptr {d r o c s : Nat} {gen : Bool} {pw : Nat} {off : BitVec 64}
    (hr : t.regs r = some (.ptr pw gen (.shared o c) off)) :
    execLocal L g t (.int ⟨.shr, .int .u 64, false, [some d], [.reg r, .imm s]⟩) =
      .error .noRule := by
  rw [execLocal_int rfl]
  simp [execInt, readBits, readReg, hr, bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw, pure, Except.pure]

/-- `xor.b64` with a generic (symbolic) shared pointer first has no Core rule. -/
theorem execLocal_xor_b64_ptr_left {d a b o c : Nat} {gen : Bool} {pw : Nat} {off : BitVec 64}
    (ha : t.regs a = some (.ptr pw gen (.shared o c) off)) :
    execLocal L g t (.int ⟨.xor, .int .b 64, false, [some d], [.reg a, .reg b]⟩) =
      .error .noRule := by
  rw [execLocal_int rfl]
  simp [execInt, DType.width, readBits, readReg, ha, bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw, pure, Except.pure]

/-- `xor.b64` with a generic (symbolic) shared pointer second has no Core rule. -/
theorem execLocal_xor_b64_ptr_right {d a b wa o c : Nat} {gen : Bool} {pw : Nat}
    {x off : BitVec 64} (ha : t.regs a = some (.bits wa x))
    (hb : t.regs b = some (.ptr pw gen (.shared o c) off)) :
    execLocal L g t (.int ⟨.xor, .int .b 64, false, [some d], [.reg a, .reg b]⟩) =
      .error .noRule := by
  rw [execLocal_int rfl]
  simp [execInt, DType.width, readBits, readReg, ha, hb, bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw, pure, Except.pure]

/-! ### `mbarrier.arrive` state destination -/

@[simp] theorem mbarStateDest_none : mbarStateDest t none = t := rfl

theorem mbarStateDest_some {d : Nat} :
    mbarStateDest t (some d) = { t with regs := Function.update t.regs d none } := rfl

@[simp] theorem mbarStateDest_pc {o : Option Nat} : (mbarStateDest t o).pc = t.pc := by
  cases o <;> rfl

@[simp] theorem mbarStateDest_fault {o : Option Nat} : (mbarStateDest t o).fault = t.fault := by
  cases o <;> rfl

@[simp] theorem mbarStateDest_sub {o : Option Nat} : (mbarStateDest t o).sub = t.sub := by
  cases o <;> rfl

@[simp] theorem mbarStateDest_acc {o : Option Nat} : (mbarStateDest t o).acc = t.acc := by
  cases o <;> rfl

@[simp] theorem mbarStateDest_regs_self {d : Nat} : (mbarStateDest t (some d)).regs d = none := by
  simp [mbarStateDest_some]

/-- The state destination clears only its own register. -/
theorem mbarStateDest_regs_ne {o : Option Nat} {r : Nat} (h : o ≠ some r) :
    (mbarStateDest t o).regs r = t.regs r := by
  cases o with
  | none => rfl
  | some d =>
    have hd : r ≠ d := fun e => h (e ▸ rfl)
    simp [mbarStateDest_some, Function.update_of_ne hd]

end LocalExec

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

/-! ## 9. Segment-Free Tactics (Flow-free `hooks_off` / `seg_free` family)

`v5_hooks_off` proves `NoSegments A` / `NoCommitOrder A` for a written-out list element by
element by `rfl`; `v5_seg_free_elem` proves that one assumption takes no segment at a literal `pc`
(or off a literal site list): a `segmentExact` or `pairEvenAt` by evaluating its site list, any
other assumption by `rfl`; `v5_no_segments`, `v5_seg_free_pc`, `v5_seg_sites` and `v5_seg_free`
lift it to lists (`NoSegments`, `SegFreePc`, `SegSites`, and `SegFreePc A t.pc` from `t.pc = n`
or `At t n F`). They prove the `PTX.V5.Core` predicates; the `PTX.Assumption` ones of
`Lemmas.Flow.SegFree` are definitionally equal, so a hypothesis of either closes either goal. -/

/-- Proves that an assumption list written out in the goal selects no site of a hook: each
element by `rfl`. -/
macro "v5_hooks_off" : tactic => `(tactic| first
  | assumption
  | rfl
  | (simp only [PTX.V5.Core.NoSegments, PTX.V5.Core.NoCommitOrder, List.forall_mem_cons,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
     repeat' constructor
     all_goals (intros; rfl)))

open Lean Meta Elab Tactic in
/-- Proves that one assumption `a` takes no segment: `∀ L g t, t.pc = pc → a.segmentRule L g t =
none` for a literal `pc`, `∀ L g t, t.pc ∉ S → …` for a literal list `S`, or `∀ L g t, …`. -/
elab "v5_seg_free_elem" : tactic => withMainContext do
  let ty ← whnfR (← instantiateMVars (← getMainTarget))
  let a? ← forallTelescope ty fun _ body => do
    let some (_, lhs, _) := (← whnfR body).eq? | return none
    unless lhs.isAppOf ``PTX.Assumption.segmentRule do return none
    return lhs.getAppArgs[0]?
  let some a := a? |
    throwError "v5_seg_free_elem: expected ∀ L g t, t.pc = pc → a.segmentRule … = none"
  let mut e := a
  let mut kind := 0
  for _ in [0:8] do
    if e.isAppOf ``PTX.Assumption.segmentExact then kind := 1; break
    if e.isAppOf ``PTX.Assumption.pairEvenAt then kind := 2; break
    match ← delta? e with
    | some e' => e := e'.headBeta
    | none => break
  match kind with
  | 1 => evalTactic (← `(tactic| first
    | (refine PTX.V5.Core.segmentExact_segFreePc ?_; decide)
    | (refine PTX.V5.Core.segmentExact_segSites ?_; decide)))
  | 2 => evalTactic (← `(tactic| first
    | (refine PTX.V5.Core.pairEvenAt_segFreePc ?_; decide)
    | (refine PTX.V5.Core.pairEvenAt_segSites ?_; decide)))
  | _ => evalTactic (← `(tactic| (intros; rfl)))

/-- Proves `NoSegments A` for an assumption list written out in the goal (or a constant that
unfolds to one), element by element (`v5_seg_free_elem`). -/
macro "v5_no_segments" : tactic => `(tactic| first
  | assumption
  | (repeat' (first
      | exact PTX.V5.Core.noSegments_nil
      | refine PTX.V5.Core.NoSegments.cons ?_ ?_)
     all_goals v5_seg_free_elem))

/-- Proves `SegFreePc A pc` for a literal `pc`: from `NoSegments A`, or element by element. -/
macro "v5_seg_free_pc" : tactic => `(tactic| first
  | assumption
  | (refine PTX.V5.Core.NoSegments.segFreePc ?_; v5_no_segments)
  | (repeat' (first
      | exact PTX.V5.Core.SegFreePc.nil
      | refine PTX.V5.Core.SegFreePc.cons ?_ ?_)
     all_goals v5_seg_free_elem))

/-- Proves `SegSites A S` for a literal list `S`, element by element. -/
macro "v5_seg_sites" : tactic => `(tactic| first
  | assumption
  | (refine PTX.V5.Core.NoSegments.segSites ?_; v5_no_segments)
  | (repeat' (first
      | exact PTX.V5.Core.SegSites.nil
      | refine PTX.V5.Core.SegSites.cons ?_ ?_)
     all_goals v5_seg_free_elem))

/-- Proves `SegFreePc A pc` where `pc` need not be a literal (typically `t.pc`): by
`v5_seg_free_pc`, or at the position read from a hypothesis `pc = n` or `At t n F`. -/
macro "v5_seg_free" : tactic => `(tactic| first
  | v5_seg_free_pc
  | (refine PTX.V5.Core.SegFreePc.of_eq (by assumption) ?_; v5_seg_free_pc)
  | (refine PTX.V5.Core.SegFreePc.of_eq (And.left (by assumption)) ?_; v5_seg_free_pc))

/-! `PTX.Proof` was reached before through `Lemmas.Register.RegisterFrame`, which now sits above
this module (it imports `Lemmas.Assumption.Facts`, which imports this one). Declaring the
template-position lemma there keeps `open PTX.Proof` valid in the modules that import only this
one. -/
namespace PTX.Proof

/-- The event a template fires is at the template's position. -/
theorem fires_event_pc {pc : Nat} {m : Tmpl} {e : Event} {o : Option TState}
    (hf : Fires pc m e o) : e.pc = pc := by
  cases m <;> simp only [Fires] at hf <;> aesop

end PTX.Proof

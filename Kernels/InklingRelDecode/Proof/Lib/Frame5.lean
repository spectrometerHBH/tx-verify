-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Lemmas.V5.Frame
public import Lemmas.Order.OrderBaseCausality
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
public import Kernels.InklingRelDecode.Spec
public import Kernels.InklingRelDecode.Assumptions
public import Lemmas.V5.Core.Exec
import Lemmas.Isa.Tmpl
import Lemmas.Execution.NoTcCp
public import Lemmas.V5.Cert.StaticSafe
public import Lemmas.V5.Domain.Ops
public import Lemmas.Tensor.TensorMulticast
public import Lemmas.V5.Core.Values
public import Lemmas.V5.NotEvent
public import Lemmas.V5.Kernel.Descent
public import Lemmas.V5.Glue
public import Lemmas.Order.ElectOrdinal
public import Lemmas.Protocol.NamedBarPhaseKeys
public import Lemmas.V5.Kernel.Bound
import Lemmas.Execution.ShapeExecution
import Lemmas.Cluster.Unit
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
public import Lemmas.Register.RegisterFrame
public import Lemmas.V5.Domain.WarpUniform
public import Lemmas.V5.Cert.SymExec
import Lemmas.V5.Domain.Trace
import Kernels.InklingRelDecode.Proof.Common.Export.V5Ops
public import Lemmas.Order.GuardSnoc
public import Lemmas.Order.Order
public import Lemmas.Protocol.CountNth
import Lemmas.V5.Cert.StaticTc
import Kernels.InklingRelDecode.Proof.Ref.Softmax
public import Lemmas.Step.ExitLast

/-! ## Lib.Frame5 -/

section

public section

/-! # The thread frame tools of the kernel over V5 site machines

The generic tools the layers above the thread machines use, stated over deferred
`V5.SiteMachine`s and `PTX.V5.Frame` (no register-table machine in their closure):

* following by induction on a justification order (`Inductive`, `StepGood`, `Bad`,
  `followedAt_of_noBad`, `noBad`, `followed`, `tracked_of_followed`, `followedOn`, with base
  causality `inductive_causal` and the order by a measure `inductive_lex`);
* undefined behaviour is a thread's last event (`run_ub_last`, `ub_last`), and the prefix before
  an event has none (`NoUbBefore`, `noUbBefore_of_get`);
* a followed state at an ordinary event (`good_state`);
* role tables (`RoleTable`, its shape obligation `ShapeOk`, `RoleTable.ev_of_ne_ub`,
  `RoleTable.forall_kind`, `RoleTable.forall_at`, `RoleTable.ins`, `RoleTable.sites`);
* step maps between machine families (`StepMap`, `stateAt_map`, `stateAt_map_some`,
  `followedAt_map`, `StepMap.counted`);
* invariants and closed-form counts along a thread's states (`stateAt_inv`, `count_closed`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Frame5
open PTX PTX.V5 PTX.V5.Core PTX.V5.Frame

noncomputable section

variable {mode : SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0}
  {X : Execution}

/-- The continuation of a recorded run starts in the unique state returned by its prefix. -/
theorem run_after_prefix {g : Nat} {s u : TState} {before after : List Event}
    {o : Option TState} (hPrefix : Run K A L g s before (some u))
    (hRun : Run K A L g s (before ++ after) o) : Run K A L g u after o := by
  induction before generalizing s with
  | nil =>
    cases hPrefix
    exact hRun
  | cons e rest ih =>
    cases hPrefix with
    | step hLocal he hRest =>
      simp only [List.cons_append] at hRun
      generalize hTrace : rest ++ after = rem at hRun
      cases hRun with
      | step hLocal' he' hRest' =>
        have hSrc := stop_unique hLocal hLocal' (stops_of_estep he) (stops_of_estep he')
        subst hSrc
        obtain rfl := Option.some.inj (estep_det he he')
        exact ih hRest (hTrace.symm ▸ hRest')
      | last hLocal' he' =>
        have hSrc := stop_unique hLocal hLocal' (stops_of_estep he) (stops_of_estep he')
        subst hSrc
        cases estep_det he he'

/-- **In a complete execution a launched thread that was not canceled ends with an exit.** -/
theorem complete_exit_last {g : Nat} (hc : Complete L X) (hg : g < L.threads)
    (hcl : ¬ ClcCanceled L X g) :
    ∃ k pc, k + 1 = (X.tr g).length ∧ X.get (g, k) = some ⟨pc, .exit⟩ := by
  rcases hc.1 g hg with h | ⟨pc, hl⟩
  · exact absurd h hcl
  · have hne : X.tr g ≠ [] := fun h => by rw [h] at hl; cases hl
    have hpos : 0 < (X.tr g).length := List.length_pos_iff.mpr hne
    refine ⟨(X.tr g).length - 1, pc, by omega, ?_⟩
    change (X.tr g)[(X.tr g).length - 1]? = _
    rw [← List.getLast?_eq_getElem?, hl]

/-! ## Undefined behaviour is a thread's last event -/

/-- **A run ends with its undefined-behaviour event.** -/
theorem run_ub_last {g : Nat} {t : TState} {es : List Event} {o : Option TState}
    (h : Run K A L g t es o) {k pc : Nat} {f : Fault} (hk : es[k]? = some ⟨pc, .ub f⟩) :
    k + 1 = es.length := by
  induction h generalizing k with
  | nil => simp at hk
  | @step t t1 t2 e rest o _ hs _ ih =>
    cases k with
    | zero =>
      exfalso
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      obtain ⟨m, -, hf⟩ := hs
      obtain rfl := fires_ub hf rfl
      exact absurd hf.2 (by simp)
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      simp [← ih hk]
  | last =>
    cases k with
    | zero => rfl
    | succ k => simp at hk

/-- **No event of a thread follows its undefined-behaviour event.** -/
theorem ub_last (hX : Consistent L K A mem0 X) {g j k pc : Nat} {f : Fault} {e : Event}
    (hj : X.get (g, j) = some ⟨pc, .ub f⟩) (he : X.get (g, k) = some e) : k ≤ j := by
  have hg := lt_of_get hX he
  obtain ⟨o, hr⟩ := hX.thr g hg
  have h1 := run_ub_last hr hj
  have h2 := (List.getElem?_eq_some_iff.mp he).1
  change k < (X.tr g).length at h2
  omega

/-- Every event consumed by the prefix is an ordinary event. -/
@[expose] def NoUbBefore (X : Execution) (g k : Nat) : Prop :=
  ∀ j < k, ∀ e, X.get (g, j) = some e → ∀ f, e.kind ≠ .ub f

theorem noUbBefore_of_get {g k : Nat} {e : Event} (hX : Consistent L K A mem0 X)
    (he : X.get (g, k) = some e) : NoUbBefore X g k := by
  rintro j hj ⟨pc, kind⟩ h f rfl
  exact (Nat.not_le_of_lt hj) (ub_last hX h he)

/-! ## Following by induction on a justification order -/

/-- An induction principle on the events of `X` along `r`. -/
@[expose] def Inductive (X : Execution) (r : EvId → EvId → Prop) : Prop :=
  ∀ Q : EvId → Prop,
    (∀ i e, X.get i = some e → (∀ j e', X.get j = some e' → r j i → Q j) → Q i) →
    ∀ i e, X.get i = some e → Q i

/-- Base causality has an induction principle on the events of a consistent execution. -/
theorem inductive_causal (hX : Consistent L K A mem0 X) : Inductive X (baseCausality L X) := by
  intro Q step
  let Present := { i : EvId // ∃ e, X.get i = some e }
  let packed (i : Present) : Σ g : Fin L.threads, Fin (X.tr g.val).length :=
    ⟨⟨i.val.1, V5.Frame.lt_of_get hX i.property.choose_spec⟩,
      ⟨i.val.2, (List.getElem?_eq_some_iff.mp i.property.choose_spec).1⟩⟩
  have packed_inj : Function.Injective packed := by
    intro i j hij
    have hthread := congrArg (fun p : Σ g : Fin L.threads, Fin (X.tr g.val).length => p.1.val) hij
    have hindex := congrArg (fun p : Σ g : Fin L.threads, Fin (X.tr g.val).length => p.2.val) hij
    exact Subtype.ext (Prod.ext hthread hindex)
  let : Finite Present := Finite.of_injective packed packed_inj
  let before (i j : Present) := baseCausality L X i.val j.val
  let : IsTrans Present before := ⟨fun _ _ _ h1 h2 => h1.trans h2⟩
  let : Std.Irrefl before := ⟨fun _ => baseCausality_irrefl hX.object.cause⟩
  have wf : WellFounded before := Finite.wellFounded_of_trans_of_irrefl before
  have claim (i : Present) : Q i.val := by
    induction i using wf.induction with
    | h i ih =>
      obtain ⟨e, he⟩ := i.property
      exact step i.val e he fun j e' hj hc => ih ⟨j, e', hj⟩ hc
  exact fun i e he => claim ⟨i, e, he⟩

/-- The order by a measure, with the position in the trace as the tie-break. -/
@[expose] def lexOrder (μ : EvId → Nat) (j i : EvId) : Prop :=
  μ j < μ i ∨ (μ j = μ i ∧ j.2 < i.2)

theorem inductive_lex (μ : EvId → Nat) : Inductive X (lexOrder μ) := by
  intro Q step
  have wf : WellFounded (lexOrder μ) := by
    refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·)) fun i : EvId => (μ i, i.2))
      ?_ (InvImage.wf _ (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf))
    intro j i h
    rcases h with h | ⟨h1, h2⟩
    · exact Prod.Lex.left _ _ h
    · show Prod.Lex _ _ (μ j, j.2) (μ i, i.2)
      rw [h1]
      exact Prod.Lex.right _ h2
  intro i
  induction i using wf.induction with
  | h i ih => exact fun e he => step i e he fun j e' he' hr => ih j hr e' he'

/-- A smaller order inherits the induction principle. -/
theorem Inductive.mono {r r' : EvId → EvId → Prop} (h : Inductive X r)
    (hsub : ∀ j i, r' j i → r j i) : Inductive X r' :=
  fun Q step => h Q fun i e he ih => step i e he fun j e' he' hr => ih j e' he' (hsub j i hr)

section Followed

variable {C : (g : Nat) → SiteMachine mode K A L g}

/-- A good step: the machine does not stop, and the successor satisfies `J`. -/
@[expose] def StepGood (C : (g : Nat) → SiteMachine mode K A L g) (J : ∀ g, (C g).D → Prop)
    (g : Nat) (d : (C g).D) (e : Event) : Prop :=
  (C g).next d e ≠ some none ∧ ∀ d', (C g).next d e = some (some d') → J g d'

/-- A bad event: fired from a followed state that satisfies `J`, by a step that is not good. -/
@[expose] def Bad (C : (g : Nat) → SiteMachine mode K A L g) (J : ∀ g, (C g).D → Prop)
    (X : Execution) (i : EvId) : Prop :=
  ∃ d e, X.get i = some e ∧ stateAt C X i.1 i.2 = some (some d) ∧ J i.1 d ∧
    ¬ StepGood C J i.1 d e

variable {J : ∀ g, (C g).D → Prop}

/-- **A thread none of whose first `n` events is bad is followed before its `n`-th event.** -/
theorem followedAt_of_noBad {g : Nat} (h0 : J g (C g).init) :
    ∀ n, (∀ j < n, ¬ Bad C J X (g, j)) → FollowedAt C J X g n := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨by rw [stateAt_zero]; simp, fun d hd => ?_⟩
    rw [stateAt_zero] at hd
    cases hd
    exact h0
  | succ n ih =>
    intro hb
    have hn := ih fun j hj => hb j (by omega)
    by_cases hlen : n < (X.tr g).length
    · obtain ⟨e, he⟩ : ∃ e, (X.tr g)[n]? = some e := ⟨_, List.getElem?_eq_getElem hlen⟩
      unfold FollowedAt
      rw [stateAt_succ he]
      cases hσ : stateAt C X g n with
      | none =>
        simp only [Option.bind_none]
        exact ⟨(fun h => by cases h), (fun d hd => by cases hd)⟩
      | some σ =>
        cases σ with
        | none => exact absurd hσ hn.1
        | some d =>
          have hgood : StepGood C J g d e := by
            by_contra hbad
            exact hb n (Nat.lt_succ_self n) ⟨d, e, he, hσ, hn.2 d hσ, hbad⟩
          exact ⟨hgood.1, fun d' hd' => hgood.2 d' hd'⟩
    · unfold FollowedAt at hn ⊢
      rw [stateAt_of_le (by omega)]
      rw [stateAt_of_le (by omega)] at hn
      exact hn

/-- **No event is bad** when each event fired from a followed state that satisfies `J` makes a
good step once no `r`-predecessor is bad. -/
theorem noBad {r : EvId → EvId → Prop} (hr : Inductive X r)
    (step : ∀ g k d e, X.get (g, k) = some e → stateAt C X g k = some (some d) → J g d →
      (∀ j, r j (g, k) → ¬ Bad C J X j) → StepGood C J g d e) :
    ∀ i, ¬ Bad C J X i := by
  have claim := hr (fun i => ¬ Bad C J X i) fun i e he ih => by
    rintro ⟨d, e', he', hσ, hJ, hbad⟩
    refine hbad (step i.1 i.2 d e' he' hσ hJ fun j hj hB => ?_)
    obtain ⟨_, ej, hej, -⟩ := id hB
    exact ih j ej hej hj hB
  intro i hB
  obtain ⟨_, e, he, -⟩ := id hB
  exact claim i e he hB

/-- **Every machine is followed, at states that satisfy `J`.** -/
theorem followed {r : EvId → EvId → Prop} (hr : Inductive X r)
    (step : ∀ g k d e, X.get (g, k) = some e → stateAt C X g k = some (some d) → J g d →
      (∀ j, r j (g, k) → ¬ Bad C J X j) → StepGood C J g d e) {g : Nat}
    (h0 : J g (C g).init) (k : Nat) : FollowedAt C J X g k :=
  followedAt_of_noBad h0 k fun j _ => noBad hr step (g, j)

/-- The machines follow every launched thread. -/
theorem tracked_of_followed {r : EvId → EvId → Prop} (hr : Inductive X r)
    (h0 : ∀ g < L.threads, J g (C g).init)
    (step : ∀ g k d e, X.get (g, k) = some e → stateAt C X g k = some (some d) → J g d →
      (∀ j, r j (g, k) → ¬ Bad C J X j) → StepGood C J g d e) : Tracked C X :=
  fun g k hg => (followed hr step (h0 g hg) k).1

/-- **Every machine of a thread in `Q` is followed, at states that satisfy `J`**, when each
event of such a thread fired from a followed state that satisfies `J` makes a good step once no
`r`-predecessor in a thread of `Q` is bad. -/
theorem followedOn {Q : Nat → Prop} {r : EvId → EvId → Prop} (hr : Inductive X r)
    (h0 : ∀ g, Q g → J g (C g).init)
    (step : ∀ g k d e, Q g → X.get (g, k) = some e → stateAt C X g k = some (some d) → J g d →
      (∀ j, r j (g, k) → Q j.1 → ¬ Bad C J X j) → StepGood C J g d e)
    {g : Nat} (hg : Q g) (k : Nat) : FollowedAt C J X g k := by
  have claim := hr (fun i => Q i.1 → ¬ Bad C J X i) fun i e he ih hQ => by
    rintro ⟨d, e', he', hσ, hJ, hbad⟩
    refine hbad (step i.1 i.2 d e' hQ he' hσ hJ fun j hj hQj hB => ?_)
    obtain ⟨_, ej, hej, -⟩ := id hB
    exact ih j ej hej hj hQj hB
  refine followedAt_of_noBad (h0 g hg) k fun j _ hB => ?_
  obtain ⟨_, e, he, -⟩ := id hB
  exact claim (g, j) e he hg hB

end Followed

/-! ## Followed states of sound machines -/

section Sound

variable {C : (g : Nat) → SiteMachine mode K A L g}
  (hC : ∀ g < L.threads, (C g).Sound) (hX : Consistent L K A mem0 X)
include hC hX

/-- An ordinary event of a thread followed with `J` is fired from a state that satisfies `J`. -/
theorem good_state {g k : Nat} {J : ∀ g, (C g).D → Prop} {e : Event}
    (he : X.get (g, k) = some e) (hu : ∀ pc f, e ≠ ⟨pc, .ub f⟩)
    (hG : FollowedAt C J X g k) : ∃ d, stateAt C X g k = some (some d) ∧ J g d := by
  rcases fired hC hX he with ⟨σ, _, hs, _⟩ | ⟨_, pc, f, rfl⟩
  · cases σ with
    | none => exact absurd hs hG.1
    | some d => exact ⟨d, hs, hG.2 d hs⟩
  · exact absurd rfl (hu pc f)

/-- `good_state` under its register-table name. -/
theorem good_stateU {g k : Nat} {J : ∀ g, (C g).D → Prop} {e : Event}
    (he : X.get (g, k) = some e) (hu : ∀ pc f, e ≠ ⟨pc, .ub f⟩)
    (hG : FollowedAt C J X g k) : ∃ d, stateAt C X g k = some (some d) ∧ J g d :=
  good_state hC hX he hu hG

/-- An ordinary event fired from a followed state is the event of the state's instruction. -/
theorem fired_siteU {g k : Nat} {d : (C g).D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : stateAt C X g k = some (some d)) (hu : ∀ f, e.kind ≠ .ub f) :
    ∃ t ins o, (C g).AtD d t ∧ (C g).inv d ∧ K.code[(C g).pc d]? = some ins ∧
      Fires ((C g).pc d) (eventTmpl A L g t ins.op) e o :=
  fired_site hC hX he hσ (.inr fun _ f h => hu f (by rw [h]))

/-- An ordinary event is at its state's program counter. -/
theorem event_pcU {g k : Nat} {d : (C g).D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : stateAt C X g k = some (some d)) (hu : ∀ f, e.kind ≠ .ub f) : e.pc = (C g).pc d :=
  event_pc hC hX he hσ (.inr fun _ f h => hu f (by rw [h]))

/-- Each event fired from the state before it, or is undefined behaviour after a stop. -/
theorem firedU {g k : Nat} {e : Event} (he : X.get (g, k) = some e) :
    (∃ σ o, stateAt C X g k = some σ ∧ (C g).toMachine.Fired σ e o) ∨
      (stateAt C X g k = none ∧ ∃ pc f, e = ⟨pc, .ub f⟩) :=
  fired hC hX he

omit hX in
/-- The end of a run of a pending thread: a concrete state of the machine's last state, or
undefined behaviour. -/
theorem end_atU {g : Nat} (hg : g < L.threads) {t : TState} (hr : Run K A L g {} (X.tr g) (some t))
    {d : (C g).D} (hσ : stateAt C X g (X.tr g).length = some (some d)) :
    (∃ t1 ins, Relation.ReflTransGen (Tau K A L g) t t1 ∧ (C g).AtD d t1 ∧ (C g).inv d ∧
      K.code[(C g).pc d]? = some ins ∧ out K A L g t1 = .ev (eventTmpl A L g t1 ins.op)) ∨
    UbEnd K A L g t :=
  end_at_or_dead hC hg hr hσ

omit hX in
/-- A run along which the machine stopped ends in a dead state. -/
theorem end_deadU {g : Nat} (hg : g < L.threads) {t : TState}
    (hr : Run K A L g {} (X.tr g) (some t)) (hσ : stateAt C X g (X.tr g).length = none) :
    UbEnd K A L g t :=
  end_dead hC hg hr hσ

end Sound

/-- The state after `k` events depends only on the first `k` events. -/
theorem stateAt_congr {C : (g : Nat) → SiteMachine mode K A L g} {Y : Execution} {g k : Nat}
    (h : (Y.tr g).take k = (X.tr g).take k) : stateAt C Y g k = stateAt C X g k := by
  unfold stateAt
  rw [h]

/-! ## Role tables -/

/-- **A role table** of a machine family: the reference invariant of the role each state
belongs to, and the shape table of the events each state may fire. -/
structure RoleTable (C : (g : Nat) → SiteMachine mode K A L g) where
  J : ∀ g, (C g).D → Prop
  Ev : ∀ g, (C g).D → Event → Prop

section Table

variable {C : (g : Nat) → SiteMachine mode K A L g}

/-- **The shape obligation of a role table** for the threads `S`, at events that are no
undefined behaviour. -/
structure RoleTable.ShapeOk (T : RoleTable C) (S : Nat → Prop) : Prop where
  shape : ∀ g, S g → ∀ d t ins e o, T.J g d → (C g).AtD d t → (C g).inv d →
    K.code[(C g).pc d]? = some ins → Fires ((C g).pc d) (eventTmpl A L g t ins.op) e o →
    (∀ f, e.kind ≠ .ub f) → T.Ev g d e

/-- The threads `S` are followed with the table's invariant at every state. -/
@[expose] def RoleTable.Followed (T : RoleTable C) (X : Execution) (S : Nat → Prop) : Prop :=
  ∀ g, S g → ∀ k, FollowedAt C T.J X g k

variable {T : RoleTable C} {S : Nat → Prop}
  (hC : ∀ g < L.threads, (C g).Sound) (hX : Consistent L K A mem0 X) (hT : T.ShapeOk S)
  (hF : T.Followed X S)
include hC hX hT hF

/-- An event fired from a followed state of a thread of `S` has the state's shape. -/
theorem RoleTable.ev_at {g k : Nat} {d : (C g).D} {e : Event} (hg : S g)
    (he : X.get (g, k) = some e) (hσ : stateAt C X g k = some (some d))
    (hub : ∀ f, e.kind ≠ .ub f) :
    T.J g d ∧ (C g).inv d ∧ T.Ev g d e := by
  have hJ := (hF g hg k).2 d hσ
  obtain ⟨t, ins, o, hat, hi, hc, hf⟩ := fired_site hC hX he hσ
    (.inr fun pc f h => hub f (by rw [h]))
  exact ⟨hJ, hi, hT.shape g hg d t ins e o hJ hat hi hc hf hub⟩

/-- **An event of a thread of `S` that is no undefined behaviour is fired from a followed state,
with its shape.** -/
theorem RoleTable.ev_of_ne_ub {g k : Nat} {e : Event} (hg : S g) (he : X.get (g, k) = some e)
    (hub : ∀ f, e.kind ≠ .ub f) :
    ∃ d, stateAt C X g k = some (some d) ∧ T.J g d ∧ (C g).inv d ∧ T.Ev g d e := by
  rcases fired (C := C) hC hX he with ⟨σ, o, hσ, -⟩ | ⟨-, pc, f, rfl⟩
  · cases σ with
    | none => exact absurd hσ (hF g hg k).1
    | some d => exact ⟨d, hσ, RoleTable.ev_at hC hX hT hF hg he hσ hub⟩
  · exact absurd rfl (hub f)

/-- **A per-shape condition holds of every event of a thread of `S` of a kind `P` that excludes
undefined behaviour.** -/
theorem RoleTable.forall_kind {P : Event → Prop} {Q : Nat → Event → Prop}
    (hP : ∀ e, P e → ∀ f, e.kind ≠ .ub f)
    (hQ : ∀ g, S g → ∀ d e, T.J g d → (C g).inv d → T.Ev g d e → P e → Q g e) {g k : Nat}
    {e : Event} (hg : S g) (he : X.get (g, k) = some e) (hpe : P e) : Q g e := by
  obtain ⟨d, -, hJ, hi, hev⟩ := RoleTable.ev_of_ne_ub hC hX hT hF hg he (hP e hpe)
  exact hQ g hg d e hJ hi hev hpe

/-- **A per-state condition holds of every event of a thread of `S` of a kind `P` that excludes
undefined behaviour**, with the event's position. -/
theorem RoleTable.forall_at {P : Event → Prop} {Q : EvId → Event → Prop}
    (hP : ∀ e, P e → ∀ f, e.kind ≠ .ub f)
    (hQ : ∀ g k d e, S g → stateAt C X g k = some (some d) → T.J g d → (C g).inv d →
      T.Ev g d e → P e → Q (g, k) e)
    {g k : Nat} {e : Event} (hg : S g) (he : X.get (g, k) = some e) (hpe : P e) :
    Q (g, k) e := by
  obtain ⟨d, hσ, hJ, hi, hev⟩ := RoleTable.ev_of_ne_ub hC hX hT hF hg he (hP e hpe)
  exact hQ g k d e hg hσ hJ hi hev hpe

/-- **Every event of a thread of `S` that is no undefined behaviour is fired by the instruction
at its state's site.** -/
theorem RoleTable.ins {g k : Nat} {e : Event} (hg : S g) (he : X.get (g, k) = some e)
    (hub : ∀ f, e.kind ≠ .ub f) :
    ∃ d t ins o, T.J g d ∧ K.code[(C g).pc d]? = some ins ∧
      Fires ((C g).pc d) (eventTmpl A L g t ins.op) e o := by
  obtain ⟨d, hσ, hJ, -, -⟩ := RoleTable.ev_of_ne_ub hC hX hT hF hg he hub
  obtain ⟨t, ins, o, -, -, hc, hf⟩ := fired_site hC hX he hσ
    (.inr fun pc f h => hub f (by rw [h]))
  exact ⟨d, t, ins, o, hJ, hc, hf⟩

/-- **The sites check**: when every state satisfying `J` sits at a pc of `sites` and the
instruction at every such pc satisfies `p`, every event of a thread of `S` that is no undefined
behaviour is fired by an instruction satisfying `p`. -/
theorem RoleTable.sites (sites : List Nat) (p : Instr → Prop)
    (hpc : ∀ g, S g → ∀ d, T.J g d → (C g).pc d ∈ sites)
    (hp : ∀ pc ∈ sites, ∀ ins, K.code[pc]? = some ins → p ins) {g k : Nat} {e : Event}
    (hg : S g) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f) :
    ∃ pc t ins o, pc ∈ sites ∧ p ins ∧ K.code[pc]? = some ins ∧
      Fires pc (eventTmpl A L g t ins.op) e o := by
  obtain ⟨d, t, ins, o, hJ, hc, hf⟩ := RoleTable.ins hC hX hT hF hg he hub
  have hm := hpc g hg d hJ
  exact ⟨_, t, ins, o, hm, hp _ hm ins hc, hc, hf⟩

/-- The shape obligation under its register-table name. -/
abbrev RoleTable.ShapeOkU (T : RoleTable C) (S : Nat → Prop) : Prop := T.ShapeOk S

/-- **A predicate of the state and of a count of earlier events, kept by every step of a followed
thread, holds at all its states.** -/
theorem RoleTable.countInvU {g : Nat} (hg : S g) (c : Event → Bool)
    {P : (C g).D → Nat → Prop} (h0 : P (C g).init 0)
    (hstep : ∀ d e d' n, T.J g d → (C g).inv d → T.Ev g d e → P d n →
      (C g).next d e = some (some d') → T.J g d' → P d' (n + if c e then 1 else 0)) :
    ∀ k d, NoUbBefore X g k → stateAt C X g k = some (some d) →
      P d (((X.tr g).take k).countP c) := by
  intro k
  induction k with
  | zero =>
    intro d hu hd
    rw [stateAt_zero] at hd
    cases hd
    simpa using h0
  | succ k ih =>
    intro d hu hd
    by_cases hk : k < (X.tr g).length
    · obtain ⟨e, he⟩ : ∃ e, (X.tr g)[k]? = some e := ⟨_, List.getElem?_eq_getElem hk⟩
      have hd' := hd
      rw [stateAt_succ he] at hd
      cases hs : stateAt C X g k with
      | none => rw [hs] at hd; cases hd
      | some σ =>
        cases σ with
        | none => exact absurd hs (hF g hg k).1
        | some d0 =>
          rw [hs] at hd
          obtain ⟨hJ, hi, hev⟩ := RoleTable.ev_at hC hX hT hF hg (show X.get (g, k) = some e
            from he) hs (hu k (Nat.lt_succ_self k) e he)
          have hp := ih d0 (fun j hj => hu j (Nat.lt_succ_of_lt hj)) hs
          have h := hstep d0 e d _ hJ hi hev hp hd ((hF g hg (k + 1)).2 d hd')
          rw [List.take_add_one, he, List.countP_append]
          simpa [List.countP_cons] using h
    · rw [stateAt_of_le (by omega)] at hd
      have h := ih d (fun j hj => hu j (Nat.lt_succ_of_lt hj))
        (by rw [stateAt_of_le (by omega)]; exact hd)
      rw [List.take_of_length_le (by omega)] at h ⊢
      exact h

/-- **A state predicate kept by every step of a followed thread holds at all its states.** -/
theorem RoleTable.stateInvU {P : ∀ g, (C g).D → Prop} {g : Nat} (hg : S g)
    (h0 : P g (C g).init)
    (hstep : ∀ d e d', T.J g d → (C g).inv d → T.Ev g d e → P g d →
      (C g).next d e = some (some d') → T.J g d' → P g d') :
    ∀ k d, NoUbBefore X g k → stateAt C X g k = some (some d) → P g d :=
  RoleTable.countInvU hC hX hT hF hg (fun _ => false) (P := fun d _ => P g d) h0
    (fun d e d' _ => hstep d e d')

end Table

/-! ## Step maps between machine families -/

section StepMap

/-- **A step map** from the states of `C'` to those of `C`: the first state to the first state,
and every successor (a stop, a death or a state) to the corresponding one. -/
structure StepMap {mode' : SafetyMode} (C' : (g : Nat) → SiteMachine mode' K A L g)
    (C : (g : Nat) → SiteMachine mode K A L g) (φ : ∀ g, (C' g).D → (C g).D) : Prop where
  init : ∀ g, φ g (C' g).init = (C g).init
  next : ∀ g d e, ((C' g).next d e).map (Option.map (φ g)) = (C g).next (φ g d) e

variable {mode' : SafetyMode} {C' : (g : Nat) → SiteMachine mode' K A L g}
  {C : (g : Nat) → SiteMachine mode K A L g} {φ : ∀ g, (C' g).D → (C g).D}

theorem StepMap.after (h : StepMap C' C φ) (g : Nat) (σ : Option (C' g).D) (es : List Event) :
    ((C' g).toMachine.after σ es).map (Option.map (φ g)) =
      (C g).toMachine.after (σ.map (φ g)) es := by
  induction es generalizing σ with
  | nil => rfl
  | cons e es ih =>
    cases σ with
    | none =>
      change (((C' g).toMachine.next none e).bind fun σ' => (C' g).toMachine.after σ' es).map
          (Option.map (φ g)) =
        ((C g).toMachine.next none e).bind fun σ' => (C g).toMachine.after σ' es
      exact ih none
    | some d =>
      change (((C' g).next d e).bind fun σ' => (C' g).toMachine.after σ' es).map
          (Option.map (φ g)) =
        ((C g).next (φ g d) e).bind fun σ' => (C g).toMachine.after σ' es
      rw [← h.next g d e]
      cases (C' g).next d e with
      | none => rfl
      | some o => exact ih o

/-- **The state of `C` is the image of the state of `C'`** after every prefix of a trace. -/
theorem stateAt_map (h : StepMap C' C φ) (X : Execution) (g k : Nat) :
    (stateAt C' X g k).map (Option.map (φ g)) = stateAt C X g k := by
  unfold stateAt
  rw [h.after g (some (C' g).init)]
  change (C g).toMachine.after (some (φ g (C' g).init)) _ = _
  rw [h.init g]

/-- The image of a state of `C'` is the state of `C`. -/
theorem stateAt_map_some (h : StepMap C' C φ) {X : Execution} {g k : Nat} {d : (C' g).D}
    (hd : stateAt C' X g k = some (some d)) : stateAt C X g k = some (some (φ g d)) := by
  rw [← stateAt_map h X g k, hd]
  rfl

/-- **A thread followed by `C'` with `J'` is followed by `C` with the image of `J'`.** -/
theorem followedAt_map (h : StepMap C' C φ) {J' : ∀ g, (C' g).D → Prop} {X : Execution}
    {g k : Nat} (hf : FollowedAt C' J' X g k) :
    FollowedAt C (fun g d => ∃ d', φ g d' = d ∧ J' g d') X g k := by
  have hm := stateAt_map h X g k
  refine ⟨fun hn => ?_, fun d hd => ?_⟩
  · rw [hn] at hm
    cases hs : stateAt C' X g k with
    | none => rw [hs] at hm; cases hm
    | some o =>
      cases o with
      | none => exact hf.1 hs
      | some d' => rw [hs] at hm; cases hm
  · rw [hd] at hm
    cases hs : stateAt C' X g k with
    | none => rw [hs] at hm; cases hm
    | some o =>
      cases o with
      | none => rw [hs] at hm; cases hm
      | some d' =>
        rw [hs] at hm
        simp only [Option.map_some, Option.some.injEq] at hm
        exact ⟨d', hm, hf.2 d' hs⟩

end StepMap

/-- **Forgetting a ghost ledger is a step map** (`SiteMachine.counted`). -/
theorem StepMap.counted (C : (g : Nat) → SiteMachine mode K A L g) {κ : Type}
    (cls : Nat → κ → Event → Bool) :
    StepMap (fun g => (C g).counted (cls g)) C (fun _ d => d.1) where
  init _ := rfl
  next g d e := by
    change (((C g).next d.1 e).map (Option.map fun d' => (d', SiteMachine.bump (cls g) d.2 e))).map
      (Option.map Prod.fst) = _
    cases (C g).next d.1 e with
    | none => rfl
    | some o => cases o <;> rfl

/-! ## Invariants and closed-form counts along a thread's states -/

section Count

variable {C : (g : Nat) → SiteMachine mode K A L g} {g : Nat}

/-- One more event in a prefix adds its count. -/
theorem countP_take_succ_ite (P : Event → Bool) {l : List Event} {k : Nat} {e : Event}
    (he : l[k]? = some e) :
    (l.take (k + 1)).countP P = (l.take k).countP P + (if P e = true then 1 else 0) := by
  rw [List.take_add_one, he]
  simp [List.countP_append]

/-- **An invariant along the thread's states.** -/
theorem stateAt_inv (I : Nat → (C g).D → Prop) (h0 : I 0 (C g).init)
    (hs : ∀ k e s s', (X.tr g)[k]? = some e → stateAt C X g k = some (some s) → I k s →
      (C g).next s e = some (some s') → I (k + 1) s') :
    ∀ k s, k ≤ (X.tr g).length → stateAt C X g k = some (some s) → I k s := by
  intro k
  induction k with
  | zero =>
    intro s _ h
    rw [stateAt_zero] at h
    cases h
    exact h0
  | succ k ih =>
    intro s' hk h
    obtain ⟨e, he⟩ : ∃ e, (X.tr g)[k]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [stateAt_succ he] at h
    cases hσ : stateAt C X g k with
    | none => rw [hσ] at h; cases h
    | some o =>
      cases o with
      | none => rw [hσ] at h; cases h
      | some s =>
        rw [hσ] at h
        exact hs k e s s' he hσ (ih s (by omega) hσ) h

/-- **A count with a closed form**: the thread's events before a state that satisfy `P` number
`f` of the state. -/
theorem count_closed (P : Event → Bool) (f : (C g).D → Nat) (h0 : f (C g).init = 0)
    (hs : ∀ k e s s', (X.tr g)[k]? = some e → stateAt C X g k = some (some s) →
      ((X.tr g).take k).countP P = f s → (C g).next s e = some (some s') →
      f s' = f s + (if P e = true then 1 else 0)) :
    ∀ k s, stateAt C X g k = some (some s) → ((X.tr g).take k).countP P = f s := by
  have key := stateAt_inv (C := C) (X := X) (g := g)
    (fun k s => ((X.tr g).take k).countP P = f s) (by simp [h0]) (by
      intro k e s s' he hσ hI hn
      rw [countP_take_succ_ite P he, hI, hs k e s s' he hσ hI hn])
  intro k s h
  by_cases hk : k ≤ (X.tr g).length
  · exact key k s hk h
  · rw [stateAt_of_le (by omega)] at h
    rw [List.take_of_length_le (by omega), ← List.take_length (l := X.tr g)]
    exact key _ s le_rfl h

end Count

end

end PTX.Kernels.InklingRelDecode.Proof.Frame5

namespace PTX.Kernels.InklingRelDecode.Proof.Frame5
open PTX PTX.V5 PTX.V5.Core PTX.V5.Frame

noncomputable section

variable {mode : SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0}
  {C : ∀ g, SiteMachine mode K A L g} {J : ∀ g, (C g).D → Prop} {X : Execution}

/-- **A lane has no undefined-behaviour event**, from the strict steps along its prefixes, the
templates of the sites of strictly good states, and the machine's dying only at the exit. -/
theorem noUb_strict_lane (hC : ∀ g < L.threads, (C g).Sound)
    (hX : Consistent L K A mem0 X) {g : Nat}
    (hstart : ∃ t, Relation.ReflTransGen (Tau K A L g) {} t ∧
      (C g).AtD (C g).init t ∧ (C g).inv (C g).init)
    (hF : ∀ k, FollowedAt C J X g k)
    {R : (C g).D → Prop} {k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (strict : ∀ j dj ej, R dj → X.get (g, j) = some ej → stateAt C X g j = some (some dj) →
      NoUbBefore X g (j + 1) → (C g).StepFor dj ej)
    (safe : ∀ σ t ins, stateAt C X g k = some (some σ) → J g σ → e.pc = (C g).pc σ →
      (C g).AtD σ t ∧ (C g).inv σ → K.code[(C g).pc σ]? = some ins →
      ∀ f, eventTmpl A L g t ins.op ≠ .ub f)
    (live : ∀ i d v, R d → X.get (g, i) = some v → stateAt C X g i = some (some d) → J g d →
      NoUbBefore X g (i + 1) → (C g).next d v = none → v.kind = .exit)
    (hR : ∀ j d, j < k → stateAt C X g j = some (some d) → R d) (f : Fault) :
    e.kind ≠ .ub f := by
  intro hk
  have nu := noUbBefore_of_get hX he
  have hg := lt_of_get hX he
  cases hs : stateAt C X g k with
  | some o =>
    cases o with
    | some σ =>
      have hprev : ∀ j dj ej, j + 1 = k → (X.tr g)[j]? = some ej →
          stateAt C X g j = some (some dj) → (C g).next dj ej = some (some σ) →
          (C g).StepFor dj ej := by
        intro j dj ej hj hej hdj _
        subst hj
        exact strict j dj ej (hR j dj (by omega) hdj) hej hdj nu
      obtain ⟨t, o', ins, hat, hi, hc, hfire⟩ :=
        strict_site hC hX he hs (fun _ => hstart) hprev
      have hu := fires_ub hfire hk
      exact safe σ t ins hs ((hF k).2 σ hs) (EventFrame.fires_source_pc hfire) ⟨hat, hi⟩ hc f hu
    | none => exact (hF k).1 hs
  | none =>
    obtain ⟨i, hik, d, v, hi, hd, hn, -⟩ := first_stop_event (C := C) (g := g)
      (k := k) (.inl hs)
    have hn' : (C g).next d v = none :=
      next_none_of_stop hi hd hn (fun h => (hF (i + 1)).1 h)
    have hx := live i d v (hR i d hik hd) hi hd ((hF i).2 d hd) (fun u hu => nu u (by omega)) hn'
    obtain ⟨r, hr⟩ := hX.thr g hg
    have hl := run_end_last hr hi (.inr hx)
    have hk' : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    omega


/-- A run of a trace with a last event is a run of the rest, local steps and that event. -/
theorem run_unsnoc {g : Nat} : ∀ (l : List Event) (e : Event) {t : TState} {o : Option TState},
    Run K A L g t (l ++ [e]) o → ∃ u s, Run K A L g t l (some u) ∧
      Relation.ReflTransGen (Tau K A L g) u s ∧ EStep K A L g s e o
  | [], e, t, o, h => by
    generalize hx : ([] ++ [e] : List Event) = x at h
    cases h with
    | nil => simp at hx
    | step hl he hr =>
      simp only [List.nil_append, List.cons.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      cases hr
      exact ⟨t, _, .nil t, hl, he⟩
    | last hl he =>
      simp only [List.nil_append, List.cons.injEq, and_true] at hx
      subst hx
      exact ⟨t, _, .nil t, hl, he⟩
  | e0 :: rest, e, t, o, h => by
    generalize hx : (e0 :: rest) ++ [e] = x at h
    cases h with
    | nil => simp at hx
    | step hl he hr =>
      simp only [List.cons_append, List.cons.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      obtain ⟨u, s, h1, h2, h3⟩ := run_unsnoc rest e hr
      exact ⟨u, s, .step hl he h1, h2, h3⟩
    | last hl he =>
      simp only [List.cons_append, List.cons.injEq, List.append_eq_nil_iff, List.cons_ne_self,
        and_false] at hx

/-- **The state at which the event `k` fired** is the machine's state after `k` events. -/
theorem post_event (hC : ∀ g < L.threads, (C g).Sound) (hX : Consistent L K A mem0 X) {g k : Nat}
    {e : Event} (he : X.get (g, k) = some e) {t0 : TState} {d : (C g).D}
    (hr : Run K A L g {} ((X.tr g).take (k + 1)) (some t0))
    (hσ : stateAt C X g k = some (some d)) :
    ∃ s ins, (C g).AtD d s ∧ (C g).inv d ∧ K.code[(C g).pc d]? = some ins ∧
      EStep K A L g s e (some t0) := by
  have hg : g < L.threads := lt_of_get hX he
  have hk : (X.tr g)[k]? = some e := he
  rw [List.take_add_one, hk] at hr
  obtain ⟨u, s, hru, hs, hes⟩ := run_unsnoc _ e hr
  obtain ⟨s', hl, hgood⟩ := SiteMachine.end_good (hC g hg) hru hσ
  have hstop : Stops K A L g s := stops_of_estep hes
  cases mode with
  | inline =>
    obtain ⟨hat, hi⟩ := hgood
    obtain ⟨ins, hc, ho⟩ := SiteMachine.site_out (hC g hg) hat hi
    have : s' = s := stop_unique hl hs ⟨_, ho⟩ hstop
    subst this
    exact ⟨s', ins, hat, hi, hc, hes⟩
  | deferred =>
    rcases hgood with ⟨hat, hi⟩ | ⟨f, hf⟩
    · obtain ⟨ins, hc, ho⟩ := SiteMachine.site_out (hC g hg) hat hi
      have : s' = s := stop_unique hl hs ⟨_, ho⟩ hstop
      subst this
      exact ⟨s', ins, hat, hi, hc, hes⟩
    · have : s' = s := stop_unique hl hs ⟨_, hf⟩ hstop
      subst this
      obtain ⟨m, hm, hfire⟩ := hes
      rw [hf] at hm
      cases hm
      exact absurd hfire.2 (by simp)

end

end PTX.Kernels.InklingRelDecode.Proof.Frame5

end
end

/-! ## Lib.Geometry -/

section

public section

/-!
# Geometry and split arithmetic of the Inkling relative decode kernel

Facts about the specification's `Params` and `Pre` that the proof uses and that need no execution:
the tensor map is valid, the relative-logit column of a key is in range, the splits partition the
key blocks, the physical cache rows are inside the view, and the query tokens of the requests are
consecutive and inside the token count.
-/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX TensorDescriptor

/-- The tensor map of the cache view is valid. -/
theorem mapKv_valid {P : Params}
    (kvAlign : P.kvBase % 16 = 0) (slotStridePos : 0 < P.slotStride)
    (slotStrideAlign : P.slotStride % 8 = 0) (slotStrideRange : P.slotStride ≤ 2 ^ 31)
    (rowsPos : 0 < P.rows) (rowsRange : P.rows ≤ 2 ^ 31) :
    TensorDescriptor.Valid (mapKv P.kvBase P.slotStride P.rows P.kvClass) := by
  have hsw : TensorTile.swizzleWidth .b128 = 128 := by decide
  unfold TensorDescriptor.Valid mapKv
  refine ⟨by decide, kvAlign, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp <;> omega
  · intro i
    fin_cases i
    simp
    omega
  · intro i
    fin_cases i <;> simp
  · intro i
    fin_cases i <;> simp
  · simp [Format.bytes]
  · right
    simp [Format.bytes, hsw]
  · intro h
    simp at h
  · simp

/-- A request has at most `nBias r + 10` key blocks, so at most `REL_PAD = 1280` keys lie in the
blocks with relative logits. -/
theorem blocks_le_nBias {P : Params} {r : Nat} (hLe : P.qLen r ≤ 10)
    (hSeq : P.qLen r ≤ P.seqK r) : P.blocks r ≤ P.nBias r + 10 := by
  unfold Params.blocks Params.nBias Params.past
  omega

/-- The relative-logit column of a key in a block with relative logits is inside the row. -/
theorem relCol_range {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0)
    {r k : Nat} (hr : r < P.b) (hk : k < P.blocks r * 128) (hb : P.nBias r * 128 ≤ k) :
    0 ≤ relCol P r k ∧ relCol P r k < relPad := by
  have h := blocks_le_nBias (hpre.qLenLe r hr) (hpre.qLenSeq r hr)
  unfold relCol relPad
  omega

/-- Split `s` processes the blocks `s + i * splits` for `i < numIters`. -/
theorem numIters_spec {P : Params} {r s k : Nat} (hsp : 0 < P.splits) :
    P.inSplit r s k ↔ s ≤ k / 128 ∧ ∃ i < P.numIters r s, k / 128 = s + i * P.splits := by
  unfold Params.inSplit Params.numIters
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hi : (k / 128 - s) / P.splits * P.splits = k / 128 - s :=
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h2)
    refine ⟨h1, (k / 128 - s) / P.splits, ?_, by omega⟩
    refine Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hsp).2 ?_)
    rw [Nat.succ_mul]
    omega
  · rintro ⟨h1, i, hi, he⟩
    have h := (Nat.le_div_iff_mul_le hsp).1 (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at h
    refine ⟨h1, ?_, by omega⟩
    rw [he, Nat.add_sub_cancel_left]
    exact Nat.mul_mod_left _ _

/-- The tokens of request `r` end where those of request `r + 1` begin. -/
theorem qStart_le {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0)
    {r : Nat} (hr : r < P.b) : P.qStart r + P.qLen r ≤ P.qStart (r + 1) := by
  have := hpre.cuMono r hr
  unfold Params.qLen
  omega

/-- The first token of a request is monotone in the request. -/
theorem qStart_mono {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0)
    {r r' : Nat} (h : r ≤ r') (hr' : r' ≤ P.b) : P.qStart r ≤ P.qStart r' := by
  induction r', h using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ n hn ih =>
    exact Nat.le_trans (ih (by omega)) (hpre.cuMono n (by omega))

/-- The tokens of every request are inside the token count. -/
theorem token_lt {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0)
    {r tok : Nat} (hr : r < P.b) (htok : tok < P.qLen r) : P.qStart r + tok < P.nTok := by
  have h1 := qStart_le hpre hr
  have h2 := qStart_mono hpre (r := r + 1) (r' := P.b) (by omega) (Nat.le_refl _)
  have h3 := hpre.cuEnd
  omega

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.Segments -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

/-- No assumption of the kernel selects a segment at a program counter outside the software
`exp2` instances. -/
theorem segFree {pc : Nat} (h : Assumptions.emuSites.contains pc = false) :
    V5.Core.SegFreePc Assumptions.all pc := by
  intro a ha L g t htpc
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  rotate_right
  · rfl
  · rfl
  · rfl
  · show (if Assumptions.emuSites.contains t.pc ∧ t.sub = 0 ∧ t.acc.isEmpty then _ else none) = none
    rw [htpc, h]
    simp
  all_goals rfl

/-- A single-destination shuffle sends the source register and stores the received word. -/
theorem fires_shfl_register {A : List Assumption} {L : Launch} {g : Nat} {t u : TState}
    {mode : ShflMode} {d r : Nat} {b c mask : Opnd} {pc : Nat} {e : Event}
    {ty : Option DType}
    (hf : Fires pc (eventTmpl A L g t
      (.warp ⟨.shfl mode, ty, [some d], [.reg r, b, c], some mask⟩)) e (some u)) :
    ∃ v bv cv recv ok, t.regs r = some v ∧ e = ⟨pc, .shfl mode v bv cv recv ok⟩ ∧
      u = next (setReg t d recv) := by
  simp only [eventTmpl] at hf
  rcases warpTmpl_shfl (L := L) (g := g) (t := t) (mode := mode) (ty := ty) (d := d)
    (ps := []) (a := .reg r) (b := b) (c := c) (mask := mask) with h | h
  · rw [h] at hf
    cases hr : t.regs r with
    | none =>
      simp only [List.head?_nil, Option.join_none, shflTmpl, readValue, readReg, hr] at hf
      repeat' (split at hf)
      all_goals simp_all [Fires]
    | some v =>
      cases hm : readBits L g t 32 mask <;> cases hb : readBits L g t 32 b <;>
        cases hc : readBits L g t 32 c <;>
        simp only [List.head?_nil, Option.join_none, shflTmpl, readValue, readReg, hr,
          hm, hb, hc, pure, Except.pure] at hf
      all_goals try solve | cases hf.2
      split_ifs at hf
      · obtain ⟨recv, ok, rfl, hu⟩ := hf
        exact ⟨v, _, _, recv, ok, rfl, rfl, Option.some.inj hu⟩
      all_goals cases hf.2
  · rw [h] at hf
    cases hf.2

/-- An unguarded operation that splits a word into two registers. -/
@[expose] def unpackMove (w lo hi r : Nat) : Op :=
  .move ⟨.unpack, .int .b w, [some lo, some hi], [.reg r]⟩

/-- The local evaluator either writes both halves of an unpack or reports a width mismatch. -/
theorem execLocal_unpack {L : Launch} {g : Nat} {t : TState} {w lo hi r : Nat} {v : Value}
    (hRule : (unpackMove w lo hi r).rule = some .threadMove) (hr : t.regs r = some v) :
    execLocal L g t (unpackMove w lo hi r) =
      if v.bytes = w / 8 ∧
          (splitValue w v).1.bytes = w / 16 ∧ (splitValue w v).2.bytes = w / 16 then
        .ok (next (setReg (setReg t lo (splitValue w v).1) hi (splitValue w v).2))
      else .error .typeMismatch := by
  simp only [unpackMove] at hRule
  by_cases h8 : v.bytes = w / 8 <;>
    by_cases h4 : (splitValue w v).1.bytes = w / 16 ∧ (splitValue w v).2.bytes = w / 16 <;>
    simp [execLocal, hRule, unpackMove, execMove, DType.width, readValue, readReg,
      hr, h8, h4, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- A local step at a checked unguarded instruction has its evaluator's result. -/
theorem tau_eq_of_execLocal {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    {b t u : TState} {op : Op} (hc : K.code[b.pc]? = some ⟨none, op⟩)
    (hl : op.isLocal = true) (hx : execLocalA A L g b op = .ok u) (h : Tau K A L g b t) :
    t = u := by
  unfold Tau out at h
  cases hf : b.fault with
  | some f => simp [hf] at h
  | none =>
    simp only [hf, hc, guardHolds, hl, hx, pure, Except.pure, ↓reduceIte, Out.tau.injEq] at h
    exact h.symm

/-- An unguarded event instruction cannot perform a silent step. -/
theorem no_tau_at_event {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    {t u : TState} {op : Op} (hc : K.code[t.pc]? = some ⟨none, op⟩)
    (hl : op.isLocal = false) : ¬ Tau K A L g t u := by
  intro ht
  unfold Tau out at ht
  cases hf : t.fault <;> simp [hf, hc, guardHolds, hl, pure, Except.pure] at ht

end PTX.Kernels.InklingRelDecode.Proof

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX

theorem emu_lt {pc : Nat} (h : pc < 1913) : Assumptions.emuSites.contains pc = false := by
  rw [Bool.eq_false_iff]
  intro h'
  simp only [Assumptions.emuSites, List.contains_iff_mem, List.mem_map, List.mem_range] at h'
  obtain ⟨i, hi, he⟩ := h'
  omega

theorem segFreeLt {pc : Nat} (h : pc < 1913) : V5.Core.SegFreePc Assumptions.all pc :=
  Kernels.InklingRelDecode.Proof.segFree (emu_lt h)

/-- A pc of a run outside the software `exp2` sites and the single-instruction readings. -/
@[expose] def intPc (pc : Nat) : Bool := decide (pc < 1913 ∧ pc ≠ 600 ∧ pc ≠ 807)

theorem smSegFree {pc : Nat} (hp : intPc pc = true) :
    V5.Core.SegFreePc Assumptions.all pc :=
  segFreeLt ((of_decide_eq_true hp).1)

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

/-! ## Lib.NoEvents -/

section

public section

/-! Event kinds excluded by the kernel code or its assumptions. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof
open PTX.V5.Cert.Scan (clcOp)
open PTX.Kernels.InklingRelDecode

noncomputable section

variable {L : Launch} {mem0 : Mem0} {X : Execution}

private theorem kernel_noBulk : kernel.code.all (fun ins => !bulkOp ins.op) = true := by
  decide +kernel

private theorem kernel_noClc : kernel.code.all (fun ins => !clcOp ins.op) = true := by
  decide +kernel

private theorem kernel_noTensorStore :
    kernel.code.all (fun ins => !V5.Domain.tensorStoreOp ins.op) = true := by
  decide +kernel

private theorem kernel_noInval : kernel.code.all (fun ins => !invalOp ins.op) = true := by
  decide +kernel

private theorem kernel_noAsyncArrive :
    kernel.code.all (fun ins => !asyncArriveOp ins.op) = true := by
  decide +kernel

/-- **The kernel has no `mbarrier.inval`.** -/
theorem no_inval (hX : Consistent L kernel Assumptions.all mem0 X) :
    ∀ {i : EvId} {pc : Nat} {m : Loc}, X.get i ≠ some ⟨pc, .mbInval m⟩ :=
  fun he => PTX.V5.Cert.noMbarInval_of_scan hX kernel_noInval ⟨_, he⟩

/-- **The kernel has no `cp.async.mbarrier.arrive`.** -/
theorem no_asyncArrive (hX : Consistent L kernel Assumptions.all mem0 X) :
    ∀ {i : EvId} {pc : Nat} {m : Loc} {n : Bool}, X.get i ≠ some ⟨pc, .asyncArrive m n⟩ :=
  fun he => no_kind_of_code hX asyncArriveOp (fun k => ∃ m n, k = .asyncArrive m n)
    (fun _ ⟨_, _, h⟩ => by cases h) (fun hf ⟨_, _, hk⟩ => fires_asyncArrive_op hf hk)
    kernel_noAsyncArrive he ⟨_, _, rfl⟩

/-- **The kernel has no bulk copy.** -/
theorem no_copy (hX : Consistent L kernel Assumptions.all mem0 X) :
    ∀ {i : EvId} {pc : Nat} {s : AsyncCopy.Spec}, X.get i ≠ some ⟨pc, .copy s⟩ :=
  fun he => PTX.V5.Cert.noCopy_of_scan hX kernel_noBulk ⟨_, he⟩

/-- **The kernel has no cancellation request.** -/
theorem no_clc (hX : Consistent L kernel Assumptions.all mem0 X) :
    ∀ {i : EvId} {pc : Nat} {s : Clc.Spec} {t : List Nat},
      X.get i ≠ some ⟨pc, .clcIssue s t⟩ :=
  fun he => no_kind_of_code hX clcOp (fun k => ∃ s t, k = .clcIssue s t)
    (fun _ ⟨_, _, h⟩ => by cases h) (fun hf ⟨_, _, hk⟩ => fires_clcIssue_op hf hk)
    kernel_noClc he ⟨_, _, rfl⟩

/-- **The kernel has no tensor store.** -/
theorem no_tensorStore (hX : Consistent L kernel Assumptions.all mem0 X) :
    ∀ {i : EvId} {pc a : Nat} {s : TensorStore.Spec},
      X.get i ≠ some ⟨pc, .tensorStore a s⟩ :=
  fun he => no_kind_of_code hX V5.Domain.tensorStoreOp (fun k => ∃ a s, k = .tensorStore a s)
    (fun _ ⟨_, _, h⟩ => by cases h) (fun hf ⟨_, _, hk⟩ => V5.Domain.fires_tensorStore_op hf hk)
    kernel_noTensorStore he ⟨_, _, rfl⟩


private theorem kernel_noBulkPrefetch :
    kernel.code.all (fun ins => !bulkPrefetchOp ins.op) = true := by
  decide +kernel

/-- **The kernel has no bulk prefetch.** -/
theorem no_bulkPrefetch (hX : Consistent L kernel Assumptions.all mem0 X) :
    ∀ {i : EvId} {pc : Nat} {a : Acc}, X.get i ≠ some ⟨pc, .bulkPrefetch a⟩ :=
  fun he => no_kind_of_code hX bulkPrefetchOp (fun k => ∃ a, k = .bulkPrefetch a)
    (fun _ ⟨_, h⟩ => by cases h) (fun hf ⟨_, hk⟩ => fires_bulkPrefetch_op hf hk)
    kernel_noBulkPrefetch he ⟨_, rfl⟩

private theorem kernel_noTensorPrefetch :
    kernel.code.all (fun ins => !tensorPrefetchOp ins.op) = true := by decide +kernel

/-- **The kernel has no tensor prefetch.** -/
theorem no_tensorPrefetch (hX : Consistent L kernel Assumptions.all mem0 X) :
    ∀ {i : EvId} {pc a : Nat} {s : TensorPrefetch.Spec},
      X.get i ≠ some ⟨pc, .tensorPrefetch a s⟩ :=
  fun he => PTX.V5.Cert.noTensorPrefetch_of_scan hX kernel_noTensorPrefetch ⟨_, he⟩

/-- **The kernel has no non-coherent load**: no assumption of the kernel allows one at any
position (`Assumption.ncLoads`). -/
theorem no_nc (hX : Consistent L kernel Assumptions.all mem0 X) :
    ∀ {i : EvId} {pc : Nat} {a : Acc} {bs : List (Option Byte)},
      X.get i ≠ some ⟨pc, .nc a bs⟩ := by
  intro i pc a bs he
  rcases get_source hX he with ⟨f, hf⟩ | ⟨t, ins, o, htpc, -, hfire⟩
  · cases hf
  · exact fires_not_nc (by rw [htpc]; rfl) hfire rfl

private theorem kernel_noTcCp : kernel.NoTcCp = true := by decide +kernel

/-- **The kernel issues no `tcgen05.cp`.** -/
theorem no_cp (hX : Consistent L kernel Assumptions.all mem0 X) : ∀ i c, ¬ X.CpIssue i c :=
  noCp_of_consistent kernel_noTcCp hX
end
end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.TensorFires5 -/

section

public section

/-! # The issue event of a unicast tensor load

A firing unicast tensor load (whatever its cache policy) issues the copy `tensorLoadCopy`
computes (`fires_tensor_copy`, from a firing that may stop the thread), and a firing that goes on
is the issue event of that copy, with the completion barrier of its operands
(`fires_tensor_issue`). The copy's shared destination is the one its operands resolve to
(`tensor_copy_box`). A tensor map register holding a parameter pointer resolves to that
parameter's object (`tensor_map_param`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

/-- **The copy a firing tensor load issues** is the copy `tensorLoadCopy` computes. -/
theorem fires_tensor_copy {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {o : Option TState} {ca grp : Bool} {dst mb : Nat} {off moff : Int} {map : Opnd}
    {cs : List Opnd} {lm : TensorMode} {pol : Option Opnd} {pc : Nat} {e : Event}
    (hf : Fires pc (eventTmpl A L g t (.cpTensor ca grp dst off map cs mb moff none lm pol)) e o)
    {a : Nat} {s : TensorCopy.Spec} (hk : e.kind = .tensorIssue a s) :
    tensorLoadCopy L g t ca grp dst off map cs mb moff lm = .ok (a, s) := by
  have hf' : Fires pc (tensorTmpl L g t (.cpTensor ca grp dst off map cs mb moff none lm pol)) e
      o := hf
  simp only [tensorTmpl, ofExec, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at hf'
  rcases hp : cachePolicyRead L g t pol with f | ⟨⟩ <;> rw [hp] at hf'
  · simp only [Fires] at hf'
    rw [hf'.1] at hk
    cases hk
  · rcases hc : tensorLoadCopy L g t ca grp dst off map cs mb moff lm with f | ⟨a', s'⟩ <;>
      rw [hc] at hf'
    · simp only [Fires] at hf'
      rw [hf'.1] at hk
      cases hk
    · dsimp only at hf'
      split_ifs at hf'
      · simp only [Fires] at hf'
        rw [hf'.1] at hk
        cases hk
        rfl
      · simp only [Fires] at hf'
        rw [hf'.1] at hk
        cases hk

/-- **A firing tensor load that goes on** is the issue event of its copy. -/
theorem fires_tensor_issue {A : List Assumption} {L : Launch} {g : Nat} {t u : TState}
    {ca grp : Bool} {dst mb : Nat} {off moff : Int} {map : Opnd} {cs : List Opnd}
    {lm : TensorMode} {pol : Option Opnd} {pc : Nat} {e : Event}
    (hf : Fires pc (eventTmpl A L g t (.cpTensor ca grp dst off map cs mb moff none lm pol)) e
      (some u)) :
    ∃ a s, e = ⟨pc, .tensorIssue a s⟩ ∧ u = next t ∧
      (if ca then mbarClusterLoc L g t mb moff else mbarLoc L g t mb moff) = .ok s.mbar := by
  have hf' : Fires pc (tensorTmpl L g t (.cpTensor ca grp dst off map cs mb moff none lm pol)) e
      (some u) := hf
  simp only [tensorTmpl, ofExec, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at hf'
  rcases hp : cachePolicyRead L g t pol with f | ⟨⟩ <;> rw [hp] at hf'
  · simp [Fires] at hf'
  · rcases hc : tensorLoadCopy L g t ca grp dst off map cs mb moff lm with f | ⟨a, s⟩ <;>
      rw [hc] at hf'
    · simp [Fires] at hf'
    · dsimp only at hf'
      split_ifs at hf'
      · obtain ⟨he, hu⟩ := hf'
        exact ⟨a, s, he, Option.some.inj hu, (tensorLoadCopy_ok hc).2.1⟩
      · simp [Fires] at hf'

/-- **The copy a tensor load prepares**: its shared destination, addressing and group. -/
theorem tensor_copy_box {L : Launch} {g : Nat} {t : TState} {ca grp : Bool} {dst mb : Nat}
    {off moff : Int} {map : Opnd} {cs : List Opnd} {lm : TensorMode} {a : Nat}
    {s : TensorCopy.Spec} (h : tensorLoadCopy L g t ca grp dst off map cs mb moff lm = .ok (a, s)) :
    sharedEffAddr L g t ca dst off = .ok s.sharedBase ∧ s.clusterAddress = ca ∧
      s.group = (if grp then .two else .one) := by
  unfold tensorLoadCopy at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  rcases hm : tensorMap L g t map cs lm with f | ⟨a', outer, d⟩ <;> rw [hm] at h
  · cases h
  rcases hd : sharedEffAddr L g t ca dst off with f | dl <;> simp only [hd] at h
  · cases h
  repeat' (split at h <;> (try (cases h; done)))
  all_goals (cases h; refine ⟨rfl, rfl, ?_⟩; try simp_all)

/-- A tensor map register holding a parameter pointer resolves to that parameter's object. -/
theorem tensor_map_param {L : Launch} {g : Nat} {t : TState} {rm a : Nat} {name : String}
    (hr : t.regs rm = some (.ptr 64 true (.param name) 0))
    (h : tensorMapAddress L g t (.reg rm) = .ok a) :
    ∃ decl, L.paramObjects name = some (decl, a) := by
  simp only [tensorMapAddress, readValue, readReg, hr, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw, true_and] at h
  rcases ho : L.paramObjects name with _ | ⟨decl, base⟩ <;> simp only [ho] at h
  · cases h
  · split_ifs at h <;> (simp only [Except.ok.injEq] at h; subst h; exact ⟨decl, rfl⟩)

/-- The coordinates of a tensor load's origin are its coordinate operands' low 32 bits. -/
theorem tensorLoadCopy_origin_all {L : Launch} {g : Nat} {t : TState} {ca grp : Bool}
    {dst mb : Nat} {off moff : Int} {map : Opnd} {cs : List Opnd} {lm : TensorMode} {a : Nat}
    {s : TensorCopy.Spec} {vs : List (BitVec 64)}
    (h : tensorLoadCopy L g t ca grp dst off map cs mb moff lm = .ok (a, s))
    (hvs : cs.mapM (readBits L g t 32) = .ok vs) :
    ∀ i : Fin (s.outer + 1), s.origin i =
      (BitVec.ofNat 32 (vs.getD i.val 0).toNat).toInt := by
  unfold tensorLoadCopy at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
    hvs] at h
  rcases hm : tensorMap L g t map cs lm with f | ⟨a', outer, d⟩ <;> rw [hm] at h
  · cases h
  rcases hd : sharedEffAddr L g t ca dst off with f | dl <;> simp only [hd] at h
  · cases h
  all_goals repeat' (split at h <;> (try (cases h; done)))
  all_goals cases h
  all_goals intro i
  all_goals rfl

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.FreeEvents -/

section

public section

/-! # Instruction sources of events (Flow-free)

A `tcgen05.commit` fires a commit whose specification resolves over the issuing thread's CTA
(`tcCommit_resolves`, THREAD-TC-COMMIT-TARGETS), and only a `tcgen05.commit` fires a commit
(`fires_commit_op`). Only a tensor copy instruction fires a tensor copy (`fires_tensor_op`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.V5

noncomputable section

/-- A template whose commit, if it is one, resolves over CTA `issuer` with group `group`. -/
@[expose] def CommitResolves (L : Launch) (group : CtaGroup) (issuer : Nat) : Tmpl → Prop
  | .tc (.commit s) _ => ∃ m bits, TcCommit.resolve L group issuer m bits = some s
  | _ => True

theorem ofExec_commitResolves {L : Launch} {group : CtaGroup} {issuer : Nat} {r : Exec Tmpl}
    (h : PTX.EventFrame.AllOk (CommitResolves L group issuer) r) :
    CommitResolves L group issuer (ofExec r) := by
  cases r with
  | error => trivial
  | ok m => exact h

/-- A `tcgen05.commit` fires a commit whose specification resolves over the issuer's CTA. -/
theorem tcCommit_resolves {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {group : CtaGroup} {base : Nat} {off : Int} {mask : Option Opnd} {pc : Nat} {e : Event}
    {o : Option TState} {s : TcCommit.Spec}
    (hf : Fires pc (eventTmpl A L g t (.tcCommit group base off mask)) e o)
    (hk : e.kind = .tc (.commit s)) :
    ∃ m bits, TcCommit.resolve L group (g / L.block) m bits = some s := by
  have hr : CommitResolves L group (g / L.block) (eventTmpl A L g t (.tcCommit group base off mask))
    := by
    simp only [eventTmpl, tcCommitTmpl]
    repeat' first
      | trivial
      | (apply ofExec_commitResolves)
      | (apply PTX.EventFrame.allOk_bind; intro _)
      | exact ⟨_, _, ‹_›⟩
      | split
  generalize eventTmpl A L g t (.tcCommit group base off mask) = m at hf hr
  cases m <;> simp only [Fires] at hf <;> (try simp only [CommitResolves] at hr) <;>
    first
      | (obtain ⟨rfl, -⟩ := hf; cases hk; exact hr)
      | aesop

/-- Only a `tcgen05.commit` fires a commit. -/
theorem fires_commit_op {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    {pc : Nat} {e : Event} {o : Option TState} {s : TcCommit.Spec}
    (hf : Fires pc (eventTmpl A L g t op) e o) (hk : e.kind = .tc (.commit s)) :
    ∃ group base off mask, op = .tcCommit group base off mask := by
  have h := hk ▸ fires_eventClass hf
  have hc : opEventClass op = .tcCommit := by
    cases he : opEventClass op <;> simp_all [EventInClass]
  cases op <;> simp [opEventClass] at hc ⊢
  all_goals repeat' (split at hc <;> simp_all)

/-- Only a tensor copy instruction fires a tensor copy. -/
theorem fires_tensor_op {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    {pc : Nat} {e : Event} {o : Option TState} {a : Nat} {s : TensorCopy.Spec}
    (hf : Fires pc (eventTmpl A L g t op) e o) (hk : e.kind = .tensorIssue a s) :
    V5.Cert.Scan.tensorOp op = true := by
  have h := hk ▸ fires_eventClass hf
  have hc : opEventClass op = .tensorIssue := by
    cases he : opEventClass op <;> simp_all [EventInClass]
  cases op <;> simp [opEventClass, V5.Cert.Scan.tensorOp] at hc ⊢
  all_goals repeat' (split at hc <;> simp_all)

/-- Only a shuffle instruction records a shuffle. -/
theorem fires_shfl_op {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    {pc : Nat} {e : Event} {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) e o)
    (hs : Execution.isShfl e = true) : op.isShfl = true := by
  obtain ⟨epc, ek⟩ := e
  have h := fires_eventClass hf
  cases ek <;> simp [Execution.isShfl] at hs
  have hc : opEventClass op = .shfl := by
    cases he : opEventClass op <;> simp_all [EventInClass]
  cases op
  case warp w =>
    obtain ⟨k, _, _, _, _⟩ := w
    cases k <;> simp [Op.isShfl, opEventClass] at hc ⊢
    all_goals (rename_i m _; cases m <;> simp at hc)
  all_goals simp [opEventClass] at hc
  all_goals repeat' (split at hc <;> simp_all)

/-- Whether an instruction is a named barrier. -/
@[expose] def barOp : Op → Bool
  | .barSync .. | .barSyncN .. | .barArrive .. => true
  | _ => false

/-- Only a named barrier instruction fires a barrier arrival. -/
theorem fires_bar_op {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    {pc : Nat} {e : Event} {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) e o)
    {id : Nat} {c : Option Nat} {m : BarMode} (hk : e.kind = .bar id c m) : barOp op = true := by
  have h := hk ▸ fires_eventClass hf
  have hc : opEventClass op = .barSync ∨ opEventClass op = .barArrive := by
    cases m <;> cases he : opEventClass op <;> simp_all [EventInClass]
  cases op <;> simp [opEventClass, barOp] at hc ⊢
  all_goals repeat' (split at hc <;> simp_all)

/-- A `bar.sync id, n` with immediate operands, a count other than zero and the block size, fires
the arrival on `id` with count `n`. -/
theorem fires_barSyncN_imm {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {pc : Nat} {e : Event} {o : Option TState} {id n : Nat} {al : Bool} (hid : id < 16)
    (hn : n < 2 ^ 32) (hn32 : n % 32 = 0) (hn0 : n ≠ 0) (hnb : n ≠ L.block)
    (hf : Fires pc (eventTmpl A L g t (.barSyncN (.imm id) (.imm n) al)) e o) :
    e = ⟨pc, .bar id (some n) .sync⟩ := by
  have himm : ∀ x : Nat, x < 2 ^ 32 →
      readBits L g t 32 (Opnd.imm (x : Int)) = .ok (BitVec.ofNat 64 x) := by
    intro x hx
    simp only [readBits, truncBits]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat]
    omega
  simp only [eventTmpl, barTmpl, himm id (by omega), himm n hn, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show id < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
    show ¬ 16 ≤ id by omega, ↓reduceIte, hn32, hn0, hnb, or_self] at hf
  exact hf.1

/-- A register request is fired by the `setmaxnreg` instruction it names. -/
theorem fires_setMaxReg_op {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    {pc : Nat} {e : Event} {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) e o)
    {inc : Bool} {n inst : Nat} (hk : e.kind = .setMaxReg inc n inst) :
    op = .setMaxReg inc n := by
  have h := hk ▸ fires_eventClass hf
  have hc : opEventClass op = .setMaxReg := by
    cases he : opEventClass op <;> simp_all [EventInClass]
  cases op <;> simp [opEventClass] at hc
  all_goals try (repeat' (split at hc <;> simp_all))
  rename_i inc' n'
  simp only [eventTmpl, SetMaxNReg.tmpl] at hf
  split at hf
  · obtain ⟨inst', he, -⟩ := hf
    rw [he] at hk
    cases hk
    rfl
  · rw [hf.1] at hk
    cases hk

/-- A valid `setmaxnreg` fires its register request. -/
theorem fires_of_setMaxReg_op {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {o : Option TState} {inc : Bool} {n pc : Nat} {e : Event}
    (hv : SetMaxNReg.validCount n = true)
    (hf : Fires pc (eventTmpl A L g t (.setMaxReg inc n)) e o) :
    ∃ inst, e = ⟨pc, .setMaxReg inc n inst⟩ := by
  simp only [eventTmpl, SetMaxNReg.tmpl, hv, ite_true] at hf
  obtain ⟨inst, he, -⟩ := hf
  exact ⟨inst, he⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.FreeOrdinal -/

section

public section

/-! # The events of a class inside a wider class, by ordinal (Flow-free copy)

A proof tool. `ordEv X p q g n` says whether thread `g`'s event of class `p` with `n` earlier ones
is of class `q`. When `q` is inside `p`, the events of class `q` among a prefix of the trace are
those of its events of class `p` by ordinal (`countP_ordinal`), so two lanes whose events of class
`p` agree on `q` by ordinal count in the order of their events of class `p`
(`countP_le_of_ordinal`). Two shuffles of a thread with one ordinal are one event
(`shflK_eq_of_ord`). -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX
open PTX.V5.Core (nthEv nthEv_eq countP_take_mono)

noncomputable section

variable {X : Execution} {p q : Event → Bool}

/-- Whether thread `g`'s event of class `p` with `n` earlier ones is of class `q`. -/
@[expose] def ordEv (X : Execution) (p q : Event → Bool) (g n : Nat) : Bool :=
  match X.get (g, nthEv X p g n) with
  | some e => q e
  | none => false

theorem ordEv_eq {g j : Nat} {e : Event} (he : X.get (g, j) = some e) (hp : p e = true) :
    ordEv X p q g (((X.tr g).take j).countP p) = q e := by
  rw [ordEv, nthEv_eq he hp, he]

/-- **The events of class `q` of a prefix are those of its events of class `p` by ordinal.** -/
theorem countP_ordinal (hqp : ∀ e, q e = true → p e = true) (g j : Nat) :
    ((X.tr g).take j).countP q =
      (List.range (((X.tr g).take j).countP p)).countP (ordEv X p q g) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rcases Nat.lt_or_ge j (X.tr g).length with hj | hj
    · have he : X.get (g, j) = some (X.tr g)[j] := List.getElem?_eq_getElem hj
      rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
        List.countP_append, List.countP_append, ih]
      by_cases hv : p (X.tr g)[j] = true
      · simp only [List.countP_singleton, hv, ↓reduceIte, List.range_succ, List.countP_append]
        rw [ordEv_eq he hv]
      · have hnz : q (X.tr g)[j] = false := by
          rw [Bool.eq_false_iff]; exact fun h => hv (hqp _ h)
        simp [hv, hnz]
    · rw [List.take_of_length_le hj, List.take_of_length_le (by omega)] at *
      exact ih

/-- **Counts by ordinal are monotone**: a lane with at least as many events of class `p`, which
agree with the other lane's on `q` by ordinal, has at least as many of class `q`. -/
theorem countP_le_of_ordinal {g h j k : Nat} (hqp : ∀ e, q e = true → p e = true)
    (hle : ((X.tr g).take j).countP p ≤ ((X.tr h).take k).countP p)
    (heq : ∀ n < ((X.tr g).take j).countP p, ordEv X p q g n = ordEv X p q h n) :
    ((X.tr g).take j).countP q ≤ ((X.tr h).take k).countP q := by
  rw [countP_ordinal hqp, countP_ordinal hqp]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [hd, List.range_add, List.countP_append]
  refine Nat.le_add_right_of_le (le_of_eq (List.countP_congr fun n hn => ?_))
  rw [heq n (List.mem_range.mp hn)]

/-- The shuffle count grows by one over a shuffle. -/
theorem shfl_count_succ {X : Execution} {g a n : Nat} (h : X.ShflK (g, a) n) :
    ((X.tr g).take (a + 1)).countP Execution.isShfl = n + 1 := by
  obtain ⟨⟨pc, m, x, b, c, r, o, hs⟩, hk⟩ := h
  have hp : (X.tr g)[a]? = some ⟨pc, .shfl m x b c r o⟩ := hs
  rw [List.take_add_one, hp, Option.toList_some, List.countP_append]
  simp only at hk
  rw [hk]
  simp [Execution.isShfl]

/-- Two shuffles of one thread with one ordinal are one event. -/
theorem shflK_eq_of_ord {X : Execution} {g j a n : Nat} (hj : X.ShflK (g, j) n)
    (ha : X.ShflK (g, a) n) : j = a := by
  have mono : ∀ {x y nx ny}, X.ShflK (g, x) nx → X.ShflK (g, y) ny → x < y → nx < ny :=
    fun {x y _ _} hx hy hxy => by
      have h1 := shfl_count_succ hx
      have h2 := V5.Core.countP_take_mono Execution.isShfl (X.tr g) (show x + 1 ≤ y by omega)
      have h3 := hy.2
      simp only at h3
      omega
  rcases Nat.lt_trichotomy j a with hlt | rfl | hgt
  · exact absurd (mono hj ha hlt) (Nat.lt_irrefl _)
  · rfl
  · exact absurd (mono ha hj hgt) (Nat.lt_irrefl _)

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Lib.WeakAccess -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.WeakAccess
open PTX PTX.V5.Domain

variable {A : List Assumption} {L : Launch} {g : Nat} {t : TState}

/-- The instructions whose accesses may be strong: memory accesses with non-weak semantics. -/
@[expose] def strongOp : Op → Bool
  | .mem a => decide (a.sem ≠ .weak)
  | _ => false

private theorem not_strong_of {a : Acc} (h1 : a.acquire = false) (h2 : a.release = false)
    (h3 : a.relaxed = false) : ¬ a.Strong := by
  simp [Acc.Strong, h1, h2, h3]

private theorem bind_elemAcc_weak {r : Exec Loc} {n c j : Nat} {a : Acc}
    (h : (r >>= fun loc => elemAcc loc n c j) = .ok a) : ¬ a.Strong := by
  cases r with
  | error f => cases h
  | ok loc =>
    obtain ⟨h1, h2, h3⟩ := elemAcc_weak (show elemAcc loc n c j = .ok a from h)
    exact not_strong_of h1 h2 h3

/-- A weak access located by `accessLoc`, or a `st.bulk`, reads and writes weakly. -/
private theorem accessTmpl_weak {a : MemAccess} (hsem : a.sem = .weak) {acc : Acc}
    (h : (∃ k, accessTmpl A L g t a = .read acc k) ∨
      ∃ bs u, accessTmpl A L g t a = .write acc bs u) : ¬ acc.Strong := by
  have hacc : ∀ {acc0 : Acc}, accessAcc L g t a = .ok acc0 → ¬ acc0.Strong := fun hk =>
    have ⟨h1, h2, h3⟩ := accessAcc_weak hk hsem
    not_strong_of h1 h2 h3
  rcases h with ⟨k, h⟩ | ⟨bs, u, h⟩ <;> unfold accessTmpl at h <;> dsimp only at h <;>
    repeat' first
      | (simp only [Tmpl.read.injEq] at h; obtain ⟨rfl, -⟩ := h; exact hacc ‹_›)
      | (simp only [Tmpl.write.injEq] at h; obtain ⟨rfl, -, -⟩ := h
         first | exact hacc ‹_› | exact not_strong_of rfl rfl rfl)
      | cases h
      | split at h
      | (unfold bulkInitTmpl at h; dsimp only at h)

/-- A weak memory instruction reads and writes weakly. -/
private theorem memTmpl_weak {a : MemAccess} (hsem : a.sem = .weak) {acc : Acc}
    (h : (∃ k, memTmpl A L g t a = .read acc k) ∨
      ∃ bs u, memTmpl A L g t a = .write acc bs u) :
    ¬ acc.Strong := by
  have hacc := fun h' => accessTmpl_weak (A := A) (L := L) (g := g) (t := t) hsem (acc := acc) h'
  rcases h with ⟨k, h⟩ | ⟨bs, u, h⟩ <;> unfold memTmpl at h <;>
    repeat' first
      | exact hacc (.inl ⟨k, h⟩)
      | exact hacc (.inr ⟨bs, u, h⟩)
      | (simp only [hsem, reduceCtorEq] at *; done)
      | (simp only [Tmpl.read.injEq] at h; obtain ⟨rfl, -⟩ := h
         exact bind_elemAcc_weak ‹_›)
      | (simp only [Tmpl.write.injEq] at h; obtain ⟨rfl, -, -⟩ := h
         exact bind_elemAcc_weak ‹_›)
      | cases h
      | split at h
      | (unfold loadTmpl at h; dsimp only at h)
      | (unfold storeTmpl at h; dsimp only at h)
      | (unfold atomTmpl at h; dsimp only at h)

/-- A `ldmatrix` row read and a `stmatrix` row write have the default footprint. -/
private theorem matrixTmpl_weak {i : MatrixInstr} {acc : Acc}
    (h : (∃ k, matrixTmpl L g t i = .read acc k) ∨
      ∃ bs u, matrixTmpl L g t i = .write acc bs u) :
    ¬ acc.Strong := by
  rcases h with ⟨k, h⟩ | ⟨bs, u, h⟩ <;> unfold matrixTmpl at h <;>
    repeat' first
      | dsimp only at h
      | unfold matrixMoveTmpl at h
      | (simp only [Tmpl.read.injEq] at h; obtain ⟨rfl, -⟩ := h
         exact not_strong_of rfl rfl rfl)
      | (simp only [Tmpl.write.injEq] at h; obtain ⟨rfl, -, -⟩ := h
         exact not_strong_of rfl rfl rfl)
      | split at h
      | cases h

/-- **A read fired by an instruction outside `strongOp` is weak.** -/
theorem fires_read_weak {pc : Nat} {op : Op} {epc : Nat} {a : Acc} {bs : List (Option Byte)}
    {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) ⟨epc, .rd a bs⟩ o)
    (hop : strongOp op = false) : ¬ a.Strong := by
  obtain ⟨k, hm⟩ := fires_read_tmpl hf
  have cls := V5.fires_eventClass hf
  cases op <;> try exact cls.elim
  case warp w =>
    obtain ⟨kind, _, _, _, _⟩ := w
    cases kind <;> try exact cls.elim
    case vote mode _ => cases mode <;> exact cls.elim
  case fence f => cases f <;> exact cls.elim
  case mem ma =>
    exact memTmpl_weak (by simpa [strongOp] using hop) (.inl ⟨k, hm⟩)
  case matrix mi => exact matrixTmpl_weak (.inl ⟨k, hm⟩)

/-- **A write fired by an instruction outside `strongOp` is weak.** -/
theorem fires_write_weak {pc : Nat} {op : Op} {epc : Nat} {a : Acc} {bs : List Byte}
    {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) ⟨epc, .wr a bs⟩ o)
    (hop : strongOp op = false) : ¬ a.Strong := by
  rcases fires_write_tmpl hf with ⟨u, hm⟩ | ⟨u, -, ha⟩
  swap
  · rw [ha]; exact not_strong_of rfl rfl rfl
  have hw := fires_write_op hf rfl
  cases op <;> simp only [writeOp, Bool.false_eq_true] at hw
  case mem ma =>
    exact memTmpl_weak (by simpa [strongOp] using hop) (.inr ⟨bs, u, hm⟩)
  case matrix mi => exact matrixTmpl_weak (.inr ⟨bs, u, hm⟩)
  case tcAlloc group base off nc =>
    simp only [eventTmpl, tcTmpl, bind, Except.bind, pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw] at hm
    repeat' (first | split at hm | simp [ofExec] at hm)

end PTX.Kernels.InklingRelDecode.Proof.WeakAccess

end
end

/-! ## Lib.RoleInv5 -/

section

public section

/-! # One role of a branched, counted thread machine, over the V5 frame

`RoleTable.roleInvU` for a V5 `branch` of site machines with a ghost ledger: a predicate of role
`i`'s state and the ledger that holds when the role is entered and is
kept by the role's steps holds at every state of the role along a followed thread. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Frame5
open PTX PTX.V5 PTX.V5.Frame

noncomputable section

variable {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0} {X : Execution}
  {S : Nat → Prop}
  {P : (g : Nat) → SiteMachine .deferred K A L g} {ι : Type}
  {R : (g : Nat) → ι → SiteMachine .deferred K A L g}
  {ex : ∀ g, (P g).D → Option ι} {κ : Type} {cls : Nat → κ → Event → Bool}
  {T' : RoleTable (fun g => (SiteMachine.branch (P g) (R g) (ex g)).counted (cls g))}

/-- **A role fact** of a glued, counted machine along a followed thread. -/
theorem RoleTable.roleInvU
    (hC : ∀ g < L.threads,
      ((SiteMachine.branch (P g) (R g) (ex g)).counted (cls g)).Sound)
    (hX : Consistent L K A mem0 X) (hT : T'.ShapeOk S) (hF : T'.Followed X S) {g : Nat}
    (hg : S g) (i : ι) {I : (R g i).D → (κ → Nat) → Prop}
    (hinit : ex g (P g).init = some i → I (R g i).init (fun _ => 0))
    (hentry : ∀ s n e s', T'.J g (.inl s, n) → T'.Ev g (.inl s, n) e →
      (P g).next s e = some (some s') → ex g s' = some i →
      I (R g i).init (SiteMachine.bump (cls g) n e))
    (hstep : ∀ d n e d', T'.J g (.inr ⟨i, d⟩, n) → T'.Ev g (.inr ⟨i, d⟩, n) e → I d n →
      (R g i).next d e = some (some d') → T'.J g (.inr ⟨i, d'⟩, SiteMachine.bump (cls g) n e) →
      I d' (SiteMachine.bump (cls g) n e)) :
    ∀ k d n, NoUbBefore X g k →
      stateAt (fun g => (SiteMachine.branch (P g) (R g) (ex g)).counted (cls g)) X g k =
      some (some (.inr ⟨i, d⟩, n)) → I d n := by
  have key := RoleTable.stateInvU (T := T') hC hX hT hF
    (P := fun g' σ => ∀ (h : g' = g) d, h ▸ σ = ((Sum.inr ⟨i, d⟩, σ.2) :
      ((SiteMachine.branch (P g) (R g) (ex g)).counted (cls g)).D) → I d (h ▸ σ).2) hg ?_ ?_
  · intro k d n hu hk
    exact key k _ hu hk rfl d rfl
  · rintro (h : g = g) d hd
    simp only at hd
    change (SiteMachine.enter (P g) (R g) (ex g) (P g).init, fun _ => 0) = (Sum.inr ⟨i, d⟩, _)
      at hd
    simp only [Prod.mk.injEq] at hd
    obtain ⟨he, -⟩ := hd
    unfold SiteMachine.enter at he
    split at he
    · rename_i j hj
      simp only [Sum.inr.injEq, Sigma.mk.inj_iff] at he
      obtain ⟨rfl, hd⟩ := he
      cases eq_of_heq hd
      exact hinit hj
    · cases he
  · rintro ⟨σ1, n⟩ e ⟨σ1', n'⟩ hJ hi hev hI hn hJ' (h : g = g) d hd
    simp only at hd ⊢
    obtain ⟨h1, rfl⟩ :=
      SiteMachine.counted_next_some (C := SiteMachine.branch (P g) (R g) (ex g)) hn
    simp only [Prod.mk.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    rcases σ1 with s | ⟨j, d0⟩
    · simp only [SiteMachine.branch] at h1
      cases hs : (P g).next s e with
      | none => rw [hs] at h1; cases h1
      | some o =>
        cases o with
        | none => rw [hs] at h1; cases h1
        | some s' =>
          rw [hs] at h1
          simp only [Option.map_some, Option.some.injEq] at h1
          unfold SiteMachine.enter at h1
          split at h1
          · rename_i j hj
            simp only [Sum.inr.injEq, Sigma.mk.inj_iff] at h1
            obtain ⟨rfl, hd⟩ := h1
            cases eq_of_heq hd
            exact hentry s n e s' hJ hev hs hj
          · cases h1
    · simp only [SiteMachine.branch] at h1
      cases hr : (R g j).next d0 e with
      | none => rw [hr] at h1; cases h1
      | some o =>
        cases o with
        | none => rw [hr] at h1; cases h1
        | some d1 =>
          rw [hr] at h1
          simp only [Option.map_some, Option.some.injEq, Sum.inr.injEq, Sigma.mk.inj_iff] at h1
          obtain ⟨rfl, hd⟩ := h1
          cases eq_of_heq hd
          exact hstep d0 n e d1 hJ hev (hI rfl d0 rfl) hr hJ'

end

end PTX.Kernels.InklingRelDecode.Proof.Frame5

end
end

/-! ## Lib.CopyOk -/

section

public section

/-! # A K/V tensor copy into the CTA's window is not undefined behaviour

The loader's eight and the prologue's twelve copies have one form: the map is the parameter
`param_1` (register 1949), the destination and the box origin are 32-bit shared registers, no
multicast and no cache policy. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Core (readBits_b32)
open PTX.V5.Core (b32)
open PTX
open PTX.V5.Core (b32 readBits_b32 sharedEffAddr_b32)

noncomputable section
set_option maxRecDepth 100000

variable {A : List Assumption} {Q : Params} {L : Launch} {m : Mem0} {g : Nat} {t : TState}

theorem toInt_mul8 {c : Nat} (hc : c < 2 ^ 32) (h8 : c % 8 = 0) :
    (BitVec.ofNat 32 (BitVec.ofNat 64 c).toNat).toInt * 2 % 16 = 0 := by
  have h64 : (BitVec.ofNat 64 c).toNat = c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [h64, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  split <;> omega

/-- **A K/V tensor copy into the CTA's window is not undefined behaviour**: the map is the
parameter, the destination is 128-aligned, the barrier is a location of the CTA, the column is a
multiple of 8. -/
theorem cp_ok (hp : Pre Q L m) (hcta : g / L.block < L.grid) {dst mb rc rr dv cv rv bv : Nat}
    (hmap : t.regs 1949 = some (.ptr 64 true (.param (param "1")) 0))
    (hd : t.regs dst = some (b32 dv)) (hcr : t.regs rc = some (b32 cv))
    (hr : t.regs rr = some (b32 rv)) (hdv : dv < 2 ^ 32) (hcv : cv < 2 ^ 32) (hrv : rv < 2 ^ 32)
    (h128 : dv % 128 = 0) (hcol : cv % 8 = 0)
    (hmb : mbarLoc L g t mb 0 = .ok ⟨.shared, g / L.block, bv⟩) (f : Fault) :
    eventTmpl A L g t (.cpTensor false false dst 0 (.reg 1949) [.reg rc, .reg rr] mb 0 none
      .tile none) ≠ .ub f := by
  have hal := hp.mapAlignment
  have hrg := hp.mapRange
  have hma : tensorMapAddress L g t (.reg 1949) = .ok Q.kvMap := by
    simp only [tensorMapAddress, readValue, readReg, hmap, hp.paramKv, bind, Except.bind,
      pure, Except.pure]
    simp [mapParam, ParamObjectDecl.bytes]
    omega
  have hval := mapKv_valid hp.kvAlign hp.slotStridePos hp.slotStrideAlign
    hp.slotStrideRange hp.rowsPos hp.rowsRange
  have hm : tensorMap L g t (.reg 1949) [.reg rc, .reg rr] .tile =
      .ok (Q.kvMap, ⟨1, mapKv Q.kvBase Q.slotStride Q.rows Q.kvClass⟩) := by
    simp [tensorMap, hma, hp.mapKvBind, hval, bind, Except.bind, pure, Except.pure]
    omega
  have hsh : sharedEffAddr L g t false dst 0 = .ok ⟨.shared, g / L.block, dv⟩ :=
    sharedEffAddr_b32 hd hdv
  have hvs : [Opnd.reg rc, .reg rr].mapM (readBits L g t 32) =
      .ok [BitVec.ofNat 64 cv, BitVec.ofNat 64 rv] := by
    simp [readBits_b32 (L := L) (g := g) hcr hcv, readBits_b32 (L := L) (g := g) hr hrv, bind,
      Except.bind, pure, Except.pure]
  have hbox : requireBoxAligned (mapKv Q.kvBase Q.slotStride Q.rows Q.kvClass)
      (fun axis => (BitVec.ofNat 32 ([BitVec.ofNat 64 cv, BitVec.ofNat 64 rv].getD axis.val
        0).toNat).toInt) = .ok () := by
    refine (requireBoxAligned_eq_ok _ _).2 ?_
    unfold TensorDescriptor.BoxAligned
    exact toInt_mul8 hcv hcol
  have hin : CtaInCluster L (g / L.block) (g / L.block) := ⟨hcta, hcta, rfl⟩
  have hroute : TensorRoute L (g / L.block) false .one ⟨.shared, g / L.block, dv⟩
      ⟨.shared, g / L.block, bv⟩ := by
    refine ⟨hp.launchValid.1, rfl, rfl, hin, hin, fun _ => ⟨rfl, rfl⟩, ?_⟩
    rw [sameCtaGroup_iff]
    exact ⟨hin, rfl⟩
  have h128' : (⟨.shared, g / L.block, dv⟩ : Loc).addr % 128 = 0 := h128
  simp only [eventTmpl, tensorTmpl, cachePolicyRead, tensorLoadCopy, hm, hsh, hmb, hvs, hbox,
    h128', TensorMode.transfer, TensorMode.rowCoordinates, bind, Except.bind, pure, Except.pure,
    ↓reduceIte, Bool.false_eq_true]
  simp [hroute, ofExec]

end
end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.BarSync -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib

/-- The two alternatives for a thread's final full-CTA rendezvous. -/
@[expose] def finalSync (pc : Nat) : Bool := pc == 2850 || pc == 2853

/-- After that rendezvous a thread can only deallocate and return. -/
@[expose] def afterFinal (pc : Nat) : Nat := if pc=2851 ∨ pc=2854 ∨ pc=2855 then 1 else 0

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX
open PTX.V5.Domain (electOp)

@[expose] noncomputable def canElect (pc : Nat) := kernel.code[pc]?.any (fun ins => electOp ins.op)
@[expose] noncomputable def canShuffle (pc : Nat) := kernel.code[pc]?.any (fun ins => ins.op.isShfl)

structure CollectiveAt (pc : Nat) (ev : Event) : Prop where
  pc_eq : ev.pc=pc
  election : canElect pc=false → isElectEv ev=false
  shuffle : canShuffle pc=false → Execution.isShfl ev=false

theorem collective_at {L g pc t ins ev o} (fetch : kernel.code[pc]?=some ins)
    (fire : Fires pc (eventTmpl Assumptions.all L g t ins.op) ev o) : CollectiveAt pc ev := by
  refine ⟨EventFrame.fires_source_pc fire,?_,?_⟩
  · intro off
    simp only [canElect,fetch,Option.any_some] at off
    obtain ⟨p,k⟩ := ev
    cases k <;> try rfl
    obtain ⟨_, _, _, _, hop, -⟩ := V5.Domain.elect_op fire rfl
    simp [hop, electOp] at off
  · intro off
    simp only [canShuffle,fetch,Option.any_some] at off
    cases yes : Execution.isShfl ev
    · rfl
    · exact Bool.noConfusion (off.symm.trans (fires_shfl_op fire yes))

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

set_option maxRecDepth 100000 in
/-- The kernel has no `bar.arrive`. -/
theorem noBarArrive : kernel.NoBarArrive := by
  unfold Kernel.NoBarArrive
  decide +kernel

@[expose] instance : Fact kernel.NoBarArrive := ⟨noBarArrive⟩

end PTX.Kernels.InklingRelDecode.Proof
end

end

/-! ## Lib.ShuffleEvent -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

/-- A shuffle instruction records a shuffle, or an undefined-behaviour event. -/
private theorem fires_shfl_or {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {mode : ShflMode} {d : Nat} {p : Option Nat} {a b c mask : Opnd} {pc : Nat} {e : Event}
    {ty : Option DType} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t
      (.warp ⟨.shfl mode, ty, some d :: (p.map some).toList, [a, b, c], some mask⟩)) e o) :
    Execution.isShfl e=true ∨ ∃ f, e.kind=.ub f := by
  simp only [eventTmpl] at hf
  rcases warpTmpl_shfl (L := L) (g := g) (t := t) (mode := mode) (ty := ty) (d := d)
    (ps := (p.map some).toList) (a := a) (b := b) (c := c) (mask := mask) with h | h <;>
    rw [h] at hf
  swap
  · exact .inr ⟨_,by rw [hf.1]⟩
  have hp : (p.map some).toList.head?.join = p := by cases p <;> rfl
  rw [hp] at hf
  simp only [shflTmpl] at hf
  split at hf
  · split_ifs at hf
    · obtain ⟨recv, ok, rfl, _⟩ := hf
      exact .inl rfl
    all_goals exact .inr ⟨_,by rw [hf.1]⟩
  all_goals exact .inr ⟨_,by rw [hf.1]⟩

/-- The positions of the program's warp shuffles. -/
@[expose] def shflPcs : List Nat :=
  [17,202,244,286,1261,1838,2234,2242,2244,2246,2248,2253,2255,2464,2512,2603]

private def shflShape : Instr → Bool
  | ⟨none,.warp ⟨.shfl _,_,[some _],[_,_,_],some _⟩⟩ => true
  | _ => false

private theorem shapes : shflPcs.all (fun p => (kernel.code[p]?).any shflShape)=true := by
  decide +kernel

private theorem only : kernel.code.zipIdx.all
    (fun x => !Op.isShfl x.1.op || decide (x.2 ∈ shflPcs))=true := by
  decide +kernel

/-- Exactly the instructions at the listed positions record a shuffle. -/
theorem shfl_event {L m X i e} (hX : Consistent L kernel Assumptions.all m X)
    (get : X.get i=some e) (nu : ∀ f, e.kind≠.ub f) :
    Execution.isShfl e=decide (e.pc ∈ shflPcs) := by
  obtain ⟨f,bad⟩|⟨t,ins,o,_,code,fire⟩ := V5.Core.get_source hX get
  · exact (nu f bad).elim
  cases test : decide (e.pc ∈ shflPcs) with
  | false =>
    cases s : Execution.isShfl e with
    | false => rfl
    | true =>
      have op := fires_shfl_op fire s
      have h := List.all_eq_true.mp only (ins,e.pc) (List.mem_zipIdx_iff_getElem?.mpr code)
      simp only [op,Bool.not_true,Bool.false_or] at h
      exact absurd (of_decide_eq_true h) (of_decide_eq_false test)
  | true =>
    have hit := List.all_eq_true.mp shapes e.pc (of_decide_eq_true test)
    rw [code] at hit
    obtain ⟨g,op⟩ := ins
    change shflShape ⟨g,op⟩=true at hit
    unfold shflShape at hit
    split at hit <;> try contradiction
    rename_i mode ty d a b c mask heq
    cases heq
    rcases fires_shfl_or (p := none) fire with yes|⟨f,bad⟩
    · exact yes
    · exact (nu f bad).elim

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.StaticCode -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof

/-- All instructions that specify a Tensor Core CTA group use the same group. -/
theorem tcGroupUniform : kernel.TcGroupUniform := by
  unfold Kernel.TcGroupUniform
  decide +kernel

private theorem noMatrixCode : kernel.code.all (fun ins => !matrixOp ins.op) = true := by
  decide +kernel

/-- The frozen kernel has no warp-level matrix events. -/
theorem noMatrixEvent {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}
    (hX : Consistent l kernel A m X) {i : EvId} {e : Event}
    (he : X.get i = some e) : isMatrix e = false := by
  obtain ⟨pc, k⟩ := e
  cases k <;> try rfl
  exact (PTX.V5.Cert.noMatrix_of_scan hX noMatrixCode he).elim

/-- The kernel issues CTA-group tensor MMAs and no warp matrix instructions. -/
theorem noMatrixUnsafe {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}
    (hX : Consistent l kernel A m X) : ¬ MatrixUnsafe l A X :=
  not_matrixUnsafe_of_none l (fun _ _ h => noMatrixEvent hX h)

private theorem noClusterCode : kernel.code.all (fun ins => !clusterOp ins.op) = true := by
  decide +kernel

theorem noClusterEvent {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}
    (hX : Consistent l kernel A m X) {i : EvId} {pc : Nat} {op : ClusterOp}
    (he : X.get i = some ⟨pc, .cluster op⟩) : False :=
  PTX.V5.Cert.noClusterEvent_of_scan hX noClusterCode he

/-- An exit record can only fail with a malformed thread and no cluster collective is issued. -/
theorem noClusterFault {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}
    (hX : Consistent l kernel A m X) : ¬ ClusterFault l X :=
  PTX.V5.Cert.noClusterFault_of_scan hX noClusterCode

private def singleCommitOp : Op → Bool
  | .tcCommit group .. => group == .one
  | _ => true

private theorem singleCommitCode : kernel.code.all (fun i => singleCommitOp i.op) = true := by
  decide +kernel

/-- The resolved commit uses the frozen single-CTA qualifier. -/
theorem singleCommitResolved {A : List Assumption} {l : Launch} {m : Mem0}
    {X : Execution} (hX : Consistent l kernel A m X) {i : EvId} {s : TcCommit.Spec}
    (hi : X.Commit i s) :
    s.group = .one ∧ TcCommit.resolve l s.group (i.1 / l.block) s.mbar s.mask = some s := by
  obtain ⟨pc, he⟩ := hi
  rcases get_source hX he with ⟨_, hf⟩ | ⟨_, ins, _, _, hCode, hf⟩
  · cases hf
  obtain ⟨group, base, off, mask, hOp⟩ := fires_commit_op hf rfl
  have hSingle := List.all_eq_true.mp singleCommitCode ins (List.mem_of_getElem? hCode)
  simp only [hOp, singleCommitOp, beq_iff_eq] at hSingle
  rw [hOp, hSingle] at hf
  obtain ⟨bar, bits, hResolve⟩ := tcCommit_resolves hf rfl
  unfold TcCommit.resolve at hResolve
  split at hResolve
  · cases hResolve
    exact ⟨rfl, ite_eq_left ‹_›⟩
  · cases hResolve

/-- A Tensor Core commit resolves to the issuing CTA, which belongs to its own one-CTA group. -/
theorem noTcCommitUnsafe {p : Params} {l : Launch} {m : Mem0} {A : List Assumption}
    {X : Execution} (hp : Pre p l m) (hX : Consistent l kernel A m X) :
    ¬ TcCommitUnsafe l X := by
  rintro ⟨i, s, hi, hBad⟩
  obtain ⟨pc, he⟩ := hi
  have hg := PTX.Proof.event_thread_lt hX he
  have hCTA : i.1 / l.block < l.grid := by
    rw [Launch.threads, hp.block] at hg
    rw [hp.block]
    omega
  obtain ⟨hGroup, hResolve⟩ := singleCommitResolved hX ⟨pc, he⟩
  apply hBad
  refine ⟨hg, hResolve, ?_⟩
  have hs : ∀ k, (l.clusterPlaces k).shape = ⟨1, 1, 1⟩ := by
    intro k
    rw [hp.clusterPlaces, hp.clusterNctaid]
    rfl
  have hc : i.1 / l.block < l.nclusters := hp.nclusters ▸ hCTA
  rw [hGroup, Launch.ctaGroup_one, Launch.rankOfCta_unit hs hc, Launch.peerCta_unit hs hc hCTA]
  simp

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.Havoc -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open RegisterFacts (factsFrom factsFrom_keys foldl_update_other mem_factsFrom)
open LocalFacts (SegU)
open PTX PTX.Proof PTX.Assumption

variable {L : Launch} {g : Nat}

/-- A step that writes one destination of the instruction and continues at the next position
keeps the frame. -/
private theorem frame_next_setReg {op : Op} {t : TState} {d : Nat} {v : Value}
    (hpc : nextPc op t.pc = t.pc + 1) (hd : d ∈ writesRegs op) :
    LocalFrame op t (next (setReg t d v)) :=
  ⟨.inl hpc.symm, rfl, rfl, rfl, fun r hr =>
    Function.update_of_ne (fun e => hr (by subst e; exact hd)) _ _⟩

/-- Closes the frame of a kernel-local reading: one destination of a floating instruction or a
conversion, continuing at the next position. -/
local macro "rule_frame" : tactic => `(tactic| (
  repeat' (first | split_ifs at * | split at * | (simp only [bindRead] at *))
  all_goals first
    | (cases ‹_ = _›; done)
    | (simp only [Option.some.injEq, Except.ok.injEq, pure, Except.pure] at *
       subst_vars
       exact frame_next_setReg rfl (by simp_all [writesRegs]))
    | (simp_all; done)))

private theorem lg2_frame {t t' : TState} {op : Op}
    (h : Assumptions.lg2Exact.localRule L g t op = some (.ok t')) : LocalFrame op t t' := by
  simp only [Assumptions.lg2Exact] at h
  rule_frame

private theorem divFull_frame {t t' : TState} {op : Op}
    (h : Assumptions.divFullExact.localRule L g t op = some (.ok t')) : LocalFrame op t t' := by
  simp only [Assumptions.divFullExact] at h
  rule_frame

private theorem neg_frame {t t' : TState} {op : Op}
    (h : Assumptions.negExact.localRule L g t op = some (.ok t')) : LocalFrame op t t' := by
  simp only [Assumptions.negExact] at h
  rule_frame

private theorem bf16_frame {t t' : TState} {op : Op}
    (h : Assumptions.bf16Exact.localRule L g t op = some (.ok t')) : LocalFrame op t t' := by
  simp only [Assumptions.bf16Exact] at h
  rule_frame

/-- **Every local rule of the kernel's assumptions writes only its instruction's registers.** -/
theorem rulesFrame : RulesFrame Assumptions.all := by
  intro a ha
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  rotate_right
  · intro _ _ _ _ _ h; cases h
  · exact fun _ _ _ _ _ => idealReal_frame
  · exact fun _ _ _ _ _ => approxExact_frame
  · intro _ _ _ _ _ h; cases h
  · exact fun _ _ _ _ _ => lg2_frame
  · exact fun _ _ _ _ _ => divFull_frame
  · exact fun _ _ _ _ _ => neg_frame
  · exact fun _ _ _ _ _ => bf16_frame
  all_goals intro _ _ _ _ _ h; cases h

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open RegisterFacts (factsFrom factsFrom_keys foldl_update_other mem_factsFrom)
open LocalFacts (SegU)
open PTX PTX.Proof PTX.Assumption

/-- The template assignment determines the clobber set even when the input faults. -/
@[expose] def hooks (pc : Nat) : Option LocalFacts.Havoc.Hook := do
  guard (Assumptions.emuSites.contains pc)
  let asg ← Assumptions.matchEmu Assumptions.emuBody (kernel.code.drop pc) []
  return ⟨pc + 11, Assumptions.emuWrites.map (Assumptions.emuReg asg)⟩

private theorem execEmu_spec_Havoc {t u : TState} {asg : List (Assumptions.EmuSlot × Nat)}
    (h : Assumptions.execEmu asg t = some (.ok u)) :
    u.pc = t.pc + 11 ∧ u.sub = 0 ∧ u.acc = [] ∧ u.fault = t.fault ∧
      ∀ r, r ∉ Assumptions.emuWrites.map (Assumptions.emuReg asg) →
      u.regs r = t.regs r := by
  unfold Assumptions.execEmu bindRead at h
  split at h
  · cases h
  · cases h
  · simp only [Option.some.injEq] at h
    split_ifs at h
    all_goals cases h
    all_goals
      refine ⟨rfl,rfl,rfl,rfl,fun r hr => ?_⟩
      have hy : r ≠ Assumptions.emuReg asg .y := fun he => hr (List.mem_map.mpr
        ⟨.y, by simp [Assumptions.emuWrites], he.symm⟩)
      simp only
      rw [Function.update_of_ne hy]
      exact foldl_update_other (f := Assumptions.emuReg asg) (v := fun _ => none) _
        (fun s hs he => hr (List.mem_map.mpr ⟨s, hs, he⟩))

theorem hooks_ok {L : Launch} {g : Nat} : LocalFacts.Havoc.Hooks Assumptions.all L g hooks := by
  intro t a u hs ha hm h
  simp only [Assumptions.all,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try cases h
  change (if Assumptions.emuSites.contains t.pc ∧ t.sub = 0 ∧ t.acc.isEmpty then
    (Assumptions.matchEmu Assumptions.emuBody (kernel.code.drop t.pc) []).bind
      (Assumptions.execEmu · t) else none) = some (.ok u) at h
  split at h
  · rename_i active
    obtain ⟨asg,hm,he⟩ := Option.bind_eq_some_iff.mp h
    have hin : t.pc ∈ Assumptions.emuSites := by simpa using active.1
    exact ⟨⟨t.pc+11,Assumptions.emuWrites.map (Assumptions.emuReg asg)⟩,
      by simp [hooks,guard,hin,hm],
      execEmu_spec_Havoc he⟩
  · cases h

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open RegisterFacts (factsFrom factsFrom_keys foldl_update_other mem_factsFrom)
open LocalFacts (SegU)
open PTX

theorem bra_rule {L : Launch} {g target : Nat} {uni : Bool} (t : TState) (a : Assumption)
    (ha : a ∈ Assumptions.all) : a.localRule L g t (.bra target uni) = none := by
  simp only [Assumptions.all,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try rfl
  all_goals simp [Assumptions.lg2Exact,Assumptions.divFullExact,Assumptions.negExact]

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open RegisterFacts (factsFrom factsFrom_keys foldl_update_other mem_factsFrom)
open LocalFacts (SegU)
open PTX PTX.Proof

/-- Only the control facts live at the destination need to survive a silent instruction run. -/
@[expose] noncomputable def spanCheck (live : Nat → List Nat) (p start stop : Nat) : Bool :=
  (start≤stop && stop≤2856) && (live stop).isSublist (live p) &&
    LocalFacts.Havoc.check hooks (live stop) start stop ((kernel.code.drop start).take (stop-start))

theorem control_span {L g live p start stop V} (h : spanCheck live p start stop = true) :
    SegU kernel Assumptions.all L g start (factsFrom (live p) V)
      stop (factsFrom (live stop) V) := by
  obtain ⟨⟨⟨ord,bound⟩,sub⟩,ok⟩ := (by
    simpa only [spanCheck,Bool.and_eq_true,decide_eq_true_eq] using h :
    ((start≤stop ∧ stop≤2856) ∧ (live stop).isSublist (live p) = true) ∧ _)
  apply SegU.of_havoc rulesFrame hooks_ok ord (le_trans bound (by decide +kernel))
  · rwa [factsFrom_keys]
  · intro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    exact mem_factsFrom ((List.isSublist_iff_sublist.mp sub).subset hr)

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

end

/-! ## Lib.LocalLanding -/

section

public section

/-! # Local steps of the kernel land at the next position

The software `exp2` segment continues 11 positions after its first instruction, which is no
poll branch, and no other assumption takes a segment, so local steps land at the next position or
off the poll branches (`LocalLands`). A local step writes only the registers of its instruction
and, at a software `exp2` site, those of the instance (`localA_regs`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open RegisterFacts (foldl_update_other)
open PTX PTX.Proof PTX.Assumption
open PTX.V5.Domain (SegLandsAll SegLands LocalLands)

set_option maxRecDepth 100000

variable {L : Launch} {g : Nat}

/-- The slot-register assignment of the instance at `pc`. -/
@[expose] def emuAsg (pc : Nat) : List (Assumptions.EmuSlot × Nat) :=
  (Assumptions.matchEmu Assumptions.emuBody (kernel.code.drop pc) []).getD []

/-- The registers an instance writes (the temporaries and the output). -/
@[expose]
def emuW (pc : Nat) : List Nat := Assumptions.emuWrites.map (Assumptions.emuReg (emuAsg pc))

/-- No software `exp2` instance ends at a poll branch. -/
private theorem emu_end_ok :
    Assumptions.emuSites.all (fun pc => !V5.Domain.pollBranch kernel (pc + 11)) = true := by
  decide +kernel

private theorem swExp2_spec {t : TState} {r : Exec TState}
    (h : (Assumptions.swExp2 kernel).segmentRule L g t = some r) :
    Assumptions.emuSites.contains t.pc = true ∧
      Assumptions.matchEmu Assumptions.emuBody (kernel.code.drop t.pc) [] =
        some (emuAsg t.pc) ∧ Assumptions.execEmu (emuAsg t.pc) t = some r := by
  change (if Assumptions.emuSites.contains t.pc ∧ t.sub = 0 ∧ t.acc.isEmpty then
    (Assumptions.matchEmu Assumptions.emuBody (kernel.code.drop t.pc) []).bind
      (Assumptions.execEmu · t) else none) = some r at h
  split_ifs at h with hs
  obtain ⟨asg, hm, he⟩ := Option.bind_eq_some_iff.mp h
  have ha : emuAsg t.pc = asg := by simp [emuAsg, hm]
  rw [ha]
  exact ⟨hs.1, hm, he⟩

theorem execEmu_spec {t u : TState} {asg : List (Assumptions.EmuSlot × Nat)}
    (h : Assumptions.execEmu asg t = some (.ok u)) :
    u.pc = t.pc + 11 ∧ ∀ r, r ∉ Assumptions.emuWrites.map (Assumptions.emuReg asg) →
      u.regs r = t.regs r := by
  unfold Assumptions.execEmu bindRead at h
  split at h
  · cases h
  · cases h
  · simp only [Option.some.injEq] at h
    split_ifs at h
    all_goals cases h
    all_goals
      refine ⟨rfl, fun r hr => ?_⟩
      have hy : r ≠ Assumptions.emuReg asg .y := fun he => hr (List.mem_map.mpr
        ⟨.y, by simp [Assumptions.emuWrites], he.symm⟩)
      simp only
      rw [Function.update_of_ne hy]
      exact foldl_update_other (f := Assumptions.emuReg asg) (v := fun _ => none) _
        (fun s hs he => hr (List.mem_map.mpr ⟨s, hs, he⟩))

private theorem seg_swExp2 {t : TState} {r : Exec TState}
    (h : Assumptions.all.findSome? (fun a => a.segmentRule L g t) = some r) :
    (Assumptions.swExp2 kernel).segmentRule L g t = some r := by
  obtain ⟨a, ha, hr⟩ := List.exists_of_findSome?_eq_some h
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact hr | cases hr

/-- Every segment of the kernel's assumptions lands off the poll branches. -/
private theorem segLands : SegLandsAll kernel Assumptions.all := by
  intro a ha
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (exact SegLands.of_none fun _ _ _ => rfl)
    | (intro L g t t' h
       right
       obtain ⟨hs, -, he⟩ := swExp2_spec h
       rw [(execEmu_spec he).1]
       have := List.all_eq_true.mp emu_end_ok t.pc (by simpa using hs)
       simpa using this)

/-- **Local steps of the kernel land at the next position or off the poll branches.** -/
theorem localLands : LocalLands kernel Assumptions.all L :=
  LocalLands.of_rules rulesFrame segLands

/-- **A local step writes only the registers of its instruction**, and at a software `exp2`
site those of the instance. -/
theorem localA_regs {t u : TState} {op : Op}
    (h : execLocalA Assumptions.all L g t op = .ok u) :
    ∀ r, r ∉ writesRegs op → (Assumptions.emuSites.contains t.pc = true → r ∉ emuW t.pc) →
      u.regs r = t.regs r := by
  intro r hw he
  cases hf : Assumptions.all.findSome? (fun a => a.segmentRule L g t) with
  | some res =>
    unfold execLocalA at h
    rw [hf] at h
    subst h
    obtain ⟨hs, -, hx⟩ := swExp2_spec (seg_swExp2 hf)
    exact (execEmu_spec hx).2 r (he hs)
  | none =>
    rw [execLocalA_noSegment (List.findSome?_eq_none_iff.mp hf)] at h
    unfold execLocalRule at h
    cases hl : Assumptions.all.findSome? (fun a => a.localRule L g t op) with
    | none =>
      simp only [hl] at h
      exact (execLocal_frame h).regs r hw
    | some res =>
      simp only [hl] at h
      obtain ⟨a, ha, hr⟩ := List.exists_of_findSome?_eq_some hl
      rw [h] at hr
      exact (rulesFrame a ha L g t op u hr).regs r hw

/-- **A local step lands at the next position, at a target of a `brx.idx`, or after a software
`exp2` instance** (and then at one of its sites). -/
theorem localA_pc_emu {t u : TState} {op : Op}
    (h : execLocalA Assumptions.all L g t op = .ok u) :
    (u.pc = nextPc op t.pc ∨ BrxTarget op u.pc) ∨
      (u.pc = t.pc + 11 ∧ Assumptions.emuSites.contains t.pc = true) := by
  cases hf : Assumptions.all.findSome? (fun a => a.segmentRule L g t) with
  | some res =>
    unfold execLocalA at h
    rw [hf] at h
    subst h
    obtain ⟨hs, -, hx⟩ := swExp2_spec (seg_swExp2 hf)
    exact .inr ⟨(execEmu_spec hx).1, hs⟩
  | none =>
    rw [execLocalA_noSegment (List.findSome?_eq_none_iff.mp hf)] at h
    unfold execLocalRule at h
    cases hl : Assumptions.all.findSome? (fun a => a.localRule L g t op) with
    | none =>
      simp only [hl] at h
      exact .inl (execLocal_frame h).pc
    | some res =>
      simp only [hl] at h
      obtain ⟨a, ha, hr⟩ := List.exists_of_findSome?_eq_some hl
      rw [h] at hr
      exact .inl (rulesFrame a ha L g t op u hr).pc

/-- **A local step lands at the next position, at a target of a `brx.idx`, or after a software
`exp2` instance.** -/
theorem localA_pc {t u : TState} {op : Op}
    (h : execLocalA Assumptions.all L g t op = .ok u) :
    (u.pc = nextPc op t.pc ∨ BrxTarget op u.pc) ∨ u.pc = t.pc + 11 := by
  rcases localA_pc_emu h with h | ⟨h, -⟩
  · exact .inl h
  · exact .inr h

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.StaticPoll -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Cert (Holds)
open LocalFacts (SegU)
open PTX

@[expose] def pollSites : List Nat := [1257,2239,2374,2462,2510,2565]

private theorem sites :
    V5.Domain.OpPcsFast kernel.code (Export.OpClass.isClass .wait) pollSites = true := by
  decide +kernel

private def spin (K : Kernel) (pc : Nat) : Bool :=
  (K.spinExit? pc).isSome && (K.pollDst pc).any K.spinPred

private theorem spins : pollSites.all (spin kernel) = true := by decide +kernel

private theorem canonical {K : Kernel} {pc : Nat} (hx : spin K pc = true) :
    ∃ exit, K.CanonicalSpin pc exit := by
  unfold spin at hx
  cases he : K.spinExit? pc with
  | none => simp only [he,Option.isSome_none,Bool.false_and,Bool.false_eq_true] at hx
  | some ex =>
    cases hd : K.pollDst pc with
    | none => simp only [hd,Option.any_none,Bool.and_false,Bool.false_eq_true] at hx
    | some p =>
      simp only [he,hd,Option.isSome_some,Option.any_some,Bool.true_and] at hx
      exact ⟨ex,he,p,hd,hx⟩

theorem poll_site {L A m X i pc l q ok acq sc} (hX : Consistent L kernel A m X)
    (he : X.get i = some ⟨pc,.wait l q ok acq sc⟩) :
    pc ∈ pollSites ∧ ∃ exit, kernel.CanonicalSpin pc exit := by
  obtain ⟨_, bad⟩ | ⟨_, ins, _, _, hc, hf⟩ := V5.Core.get_source hX he
  · cases bad
  have hpc := V5.Domain.OpPcsFast.mem sites hc (Export.OpClass.wait_of hf rfl)
  exact ⟨hpc, canonical (List.all_eq_true.mp spins pc hpc)⟩

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # Guarded synchronization

The decoded program has no releasing store, no atomic and no thread fence (static scans, evaluated
once), and every poll spins (`poll_site`); so synchronization is guarded where no mbarrier record
faults (`guardedOfNoObjectFault`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Cert (Holds)
open LocalFacts (SegU)
open PTX PTX.V5.Cert

variable {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}

private theorem noReleaseCode : kernel.code.all (fun ins => !PTX.releaseOp ins.op) = true := by
  decide +kernel

/-- No write releases. -/
theorem noReleasingStore (hX : Consistent l kernel A m X) {i : EvId} {pc : Nat} {a : Acc}
    {bs : List Byte} (he : X.get i = some ⟨pc, .wr a bs⟩) : a.release = false :=
  noReleasingStore_of_scan hX noReleaseCode he

private theorem noAtomicCode : kernel.code.all (fun ins => !atomicOp ins.op) = true := by
  decide +kernel

/-- No event is an atomic. -/
theorem noAtomicEvent (hX : Consistent l kernel A m X) {i : EvId} {pc : Nat} {a : Acc}
    {old : List (Option Byte)} {new : Option (List Byte)}
    (he : X.get i = some ⟨pc, .rmw a old new⟩) : False :=
  noAtomicEvent_of_scan hX noAtomicCode he

private theorem noThreadFenceCode :
    kernel.code.all (fun ins => !threadFenceOp ins.op) = true := by
  decide +kernel

/-- No event is a thread fence. -/
theorem noThreadFence (hX : Consistent l kernel A m X) {i : EvId} {s : FenceSem}
    {scope : MbarScope} : ¬ X.ThreadFence i s scope :=
  noThreadFence_of_scan hX noThreadFenceCode

/-- **Fault-free object histories make synchronization guarded.** -/
theorem guardedOfNoObjectFault (hX : Consistent l kernel A m X)
    (hf : ∀ mb r, r ∈ X.objects mb → r.fault = none) : SyncGuarded l kernel X :=
  guarded_of_scans hX noReleaseCode noAtomicCode noThreadFenceCode
    (fun _ _ _ _ _ _ he => (poll_site hX he).2) hf

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # No strong operation

Every memory instruction of the decoded program is weak (a static scan, evaluated once), the
program has no atomic, no tensor store and no bulk copy: no operation is strong at any scope, so
the strong pairs that `Race` exempts are ordered vacuously. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Cert (Holds)
open LocalFacts (SegU)
open PTX

variable {l : Launch} {m : Mem0} {X : Execution}

private theorem noStrongCode : kernel.code.all (fun ins => !WeakAccess.strongOp ins.op) = true := by
  decide +kernel

/-- No thread access is strong. -/
theorem noStrongAccess (hX : Consistent l kernel Assumptions.all m X) {i : EvId} {a : Acc}
    {w : Bool} (h : X.Access i a w) : ¬ a.Strong := by
  have hop : ∀ ins ∈ kernel.code, WeakAccess.strongOp ins.op = false := fun _ hm => by
    simpa using List.all_eq_true.mp noStrongCode _ hm
  rcases h with ⟨bs, ⟨pc, he⟩, -⟩ | ⟨bs, ⟨pc, he⟩, -⟩ | ⟨old, new, ⟨pc, he⟩⟩
  · rcases V5.Core.get_source hX he with ⟨_, hu⟩ | ⟨_, ins, _, _, hc, hf⟩
    · cases hu
    exact WeakAccess.fires_read_weak hf (hop _ (List.mem_of_getElem? hc))
  · rcases V5.Core.get_source hX he with ⟨_, hu⟩ | ⟨_, ins, _, _, hc, hf⟩
    · cases hu
    exact WeakAccess.fires_write_weak hf (hop _ (List.mem_of_getElem? hc))
  · exact (noAtomicEvent hX he).elim

/-- No operation is strong at any scope. -/
theorem not_strongScoped (hX : Consistent l kernel Assumptions.all m X) (r : AsyncCopy.Ref)
    (a : Acc) (g : Nat) : ¬ StrongScoped l X r a g := by
  intro h
  unfold StrongScoped at h
  split at h
  · obtain ⟨⟨w, hw⟩, hs, -⟩ := h
    exact noStrongAccess hX hw hs
  all_goals first
    | (obtain ⟨⟨addr, s, op, ⟨pc, hi⟩, hr⟩, -⟩ := h; exact no_tensorStore hX hi)
    | (obtain ⟨s, -, -, ⟨pc, hc⟩, -⟩ := h; exact no_copy hX hc)
    | (obtain ⟨s, -, ⟨pc, hc⟩, -⟩ := h; exact no_copy hX hc)
    | exact h

/-- **The strong pairs are ordered**: there are none. -/
theorem strongOrdered (hX : Consistent l kernel Assumptions.all m X) : StrongOrdered l X :=
  fun e _ a _ _ _ _ _ ⟨h1, _⟩ => (not_strongScoped hX e a _ h1).elim

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Cert (Holds)
open LocalFacts (SegU)
open PTX PTX.Proof

/-- The retry branches are a single negated, uniform branch back to the poll. -/
theorem poll_branch {L g pc r target F} (pick : Bool)
    (hc : kernel.code[pc]? = some ⟨some (r,true),.bra target true⟩)
    (hs : Assumptions.emuSites.contains pc = false) :
    SegU kernel Assumptions.all L g pc ((r,.pred pick)::F) (if pick then pc+1 else target) F := by
  intro t ht
  obtain ⟨pc0, sub, acc, fault, hp, tail⟩ := ht
  obtain ⟨u, hrun, hu | ⟨f, hf⟩⟩ :=
    Ref.Softmax.seg_bra (L := L) (g := g)
      (P := fun R => R r = some (.pred pick) ∧ Holds R F)
      pick hc hs (fun _ h => h.1) t pc0 sub acc fault ⟨hp, tail⟩
  · obtain ⟨hpc, hsub, hacc, hft, -, htail⟩ := hu
    have hpc' : u.pc = (if pick then pc + 1 else target) := by cases pick <;> simpa using hpc
    exact .inl ⟨u, hrun, hpc', hsub, hacc, hft, htail⟩
  · exact .inr ⟨u, f, hrun, hf⟩

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Cert (Holds)
open LocalFacts (SegU)
open PTX PTX.V5.Progress

variable {K : Kernel} {A : List Assumption} {L : Launch} {m : Mem0}
  {X : Execution} {g pc q : Nat} {l : Loc} {sc : MbarScope}

private theorem wait_template {t : TState} {o : Option TState} {v : Tmpl}
    (hf : Fires t.pc v ⟨pc, .wait l q false true sc⟩ o) :
    ∃ k, t.pc = pc ∧ v = .wait l q k true sc := by
  cases v <;> simp_all [Fires]

/-- A witnessed next poll fixes its instruction, object, scope and parity for both
local outcomes, even when the witnessing execution changed other lanes. -/
public theorem next_poll_blocked {mode : V5.SafetyMode} {M : Timed mode K A L}
    (he : NextEv L K A m X g ⟨pc, .wait l q false true sc⟩) (hb : WaitBlk M X g l q) :
    PollBlocked M X g := by
  refine ⟨l, pc, q, ?_, hb⟩
  intro t ht ok
  obtain ⟨Y, hY, hpre, hget⟩ := he
  obtain ⟨o, hrun⟩ := hY.thr g (V5.Frame.lt_of_get hY hget)
  obtain ⟨hlt, hv⟩ := List.getElem?_eq_some_iff.mp hget
  have hs := List.take_append_drop (X.tr g).length (Y.tr g)
  rw [hpre, List.drop_eq_getElem_cons hlt, hv] at hs
  rw [← hs] at hrun
  have htail := Frame5.run_after_prefix ht hrun
  generalize (Y.tr g).drop ((X.tr g).length + 1) = rest at htail
  cases htail with
  | step hl ef _ =>
    obtain ⟨v, hout, hf⟩ := ef
    obtain ⟨k, hpc, rfl⟩ := wait_template hf
    exact ⟨_, k ok, sc, hl, _, hout, ok, by rw [hpc], rfl⟩
  | last hl ef =>
    obtain ⟨v, _, hf⟩ := ef
    obtain ⟨k, _, rfl⟩ := wait_template hf
    obtain ⟨_, _, h⟩ := hf
    cases h

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Cert (Holds)
open LocalFacts (SegU)
open PTX

/-- A bounded ordinal assigned injectively to each actual issue bounds the trace count. -/
theorem count_le_tags {α : Type} {es : List α} {p : α → Bool} {n : Nat} (tag : Nat → Nat)
    (bound : ∀ {k e}, es[k]?=some e → p e → tag k<n)
    (one : ∀ {k j e f}, es[k]?=some e → p e → es[j]?=some f → p f → tag k=tag j → k=j) :
    es.countP p≤n := by
  classical
  let ids := (Finset.range es.length).filter (fun k => es[k]?.any p = true)
  have present {k} (h : k∈ids) : ∃ e, es[k]?=some e ∧ p e := by
    have hit := (Finset.mem_filter.mp h).2
    cases get : es[k]? with
    | none => rw [get] at hit; cases hit
    | some e => exact ⟨e,rfl,by simpa only [get,Option.any_some] using hit⟩
  have size : ids.card≤(Finset.range n).card := by
    apply Finset.card_le_card_of_injOn tag
    · intro k h
      obtain ⟨_,get,hit⟩ := present h
      exact Finset.mem_range.mpr (bound get hit)
    · intro k a j b eq
      obtain ⟨_,get,hit⟩ := present a
      obtain ⟨_,other,use⟩ := present b
      exact one get hit other use eq
  dsimp only [ids] at size
  rwa [←MbarRing.Slot.countP_take_card,List.take_length,Finset.card_range] at size

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # The rendezvous schedule of a worker lane

A worker thread (warps 4 to 7) meets the CTA barriers at the two startup syncs (12, 14), the
dispatch round's publication sync (2338), the two syncs of its role (idle warps 4 and 5: 2334 and
2335; the loader, warp 6: the begin and end of its loop; the mma warp, 7: its two), the second
dispatch round's sync (2338) and the final sync (2853). `workerBar w t` is the pc of the `t`-th. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Cert (Holds)
open LocalFacts (SegU)

/-- The two rendezvous of the role of warp `w`. -/
@[expose] def workerMid (w : Nat) : List Nat :=
  if w < 6 then [2334, 2335] else if w = 6 then [2346, 2419] else [2424, 2554]

@[expose]
def workerBar (w t : Nat) : Nat := ([12, 14, 2338] ++ workerMid w ++ [2338, 2853]).getD t 0

theorem workerBar_fixed (w : Nat) : workerBar w 0 = 12 ∧ workerBar w 1 = 14 ∧
    workerBar w 2 = 2338 ∧ workerBar w 5 = 2338 ∧ workerBar w 6 = 2853 := by
  unfold workerBar workerMid
  split
  · simp
  · split <;> simp

theorem workerBar_idle {w : Nat} (h : w < 6) :
    workerBar w 3 = 2334 ∧ workerBar w 4 = 2335 := by
  simp [workerBar, workerMid, h]

theorem workerBar_loader : workerBar 6 3 = 2346 ∧ workerBar 6 4 = 2419 := by
  simp [workerBar, workerMid]

theorem workerBar_mma : workerBar 7 3 = 2424 ∧ workerBar 7 4 = 2554 := by
  simp [workerBar, workerMid]

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

end

/-! ## Lib.WindowFwd -/

section

public section

/-! # Local steps inside a straight window only move forward

In a window of pcs `[lo, hi)` without jumps, whose software `exp2` blocks end inside it, and
whose end `hi` holds an unguarded event, every local step moves the pc forward and stays in
`[lo, hi]`, and no local step leaves `hi`. So two states of one local path at the same pc of the
window are the same state (`rtg_fwd_unique`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof

variable {L : Launch} {g : Nat}

/-- A non-branching instruction continues at the next position. -/
@[expose] def followsNext : Op → Bool
  | .bra .. | .brx .. => false
  | _ => true

private theorem next_of_follows {op : Op} (h : followsNext op = true) (pc : Nat) :
    nextPc op pc = pc + 1 := by
  cases op <;> simp_all [followsNext, nextPc]

private theorem no_indexed_jump {op : Op} (h : followsNext op = true) (pc : Nat) :
    ¬ BrxTarget op pc := by
  cases op <;> simp_all [followsNext, BrxTarget]

/-- The window `[lo, hi)`: no jump in it, the software `exp2` blocks end inside it, and an
unguarded event at `hi`. -/
@[expose] def fwdWin (lo hi : Nat) : Bool :=
  ((kernel.code.drop lo).take (hi - lo)).all (fun ins => followsNext ins.op && ins.op.isLocal) &&
  Assumptions.emuSites.all (fun q => decide (q + 11 ≤ hi)) &&
  match kernel.code[hi]? with
  | some ins => ins.guard.isNone && !ins.op.isLocal
  | none => false

/-- The instruction at a pc of the window is a local non-jump. -/
theorem fwdWin_at {lo hi : Nat} (hw : fwdWin lo hi = true) {pc : Nat} (h1 : lo ≤ pc)
    (h2 : pc < hi) {ins : Instr} (hc : kernel.code[pc]? = some ins) :
    followsNext ins.op = true ∧ ins.op.isLocal = true := by
  simp only [fwdWin, Bool.and_eq_true, List.all_eq_true] at hw
  have hm : ins ∈ (kernel.code.drop lo).take (hi - lo) := by
    refine List.mem_of_getElem? (i := pc - lo) ?_
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, show lo + (pc - lo) = pc by omega]
    exact hc
  simpa using hw.1.1 ins hm

/-- **A local step in the window moves forward** and stays in it. -/
theorem tau_fwd {lo hi : Nat} (hw : fwdWin lo hi = true) {u u1 : TState}
    (ht : Tau kernel Assumptions.all L g u u1) (h1 : lo ≤ u.pc) (h2 : u.pc ≤ hi) :
    u.pc < hi ∧ u.pc < u1.pc ∧ u1.pc ≤ hi := by
  have hw' := hw
  simp only [fwdWin, Bool.and_eq_true, List.all_eq_true] at hw
  obtain ⟨⟨-, hemus⟩, hend⟩ := hw
  unfold Tau out at ht
  cases hf : u.fault with
  | some f => simp [hf] at ht
  | none =>
    simp only [hf] at ht
    cases hc : kernel.code[u.pc]? with
    | none => simp [hc] at ht
    | some ins =>
      simp only [hc] at ht
      have hlt : u.pc < hi := by
        by_contra hge
        obtain rfl : u.pc = hi := by omega
        rw [hc] at hend
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at hend
        obtain ⟨hg, hl⟩ := hend
        simp [hg, hl, guardHolds, pure, Except.pure] at ht
      obtain ⟨hnj, -⟩ := fwdWin_at hw' h1 hlt hc
      refine ⟨hlt, ?_⟩
      cases hg : guardHolds u ins.guard with
      | error e => simp [hg] at ht
      | ok b =>
        simp only [hg] at ht
        cases b with
        | false =>
          simp only [Out.tau.injEq] at ht
          subst ht
          simp only [skip]
          omega
        | true =>
          by_cases hl : ins.op.isLocal = true
          · simp only [hl, ↓reduceIte] at ht
            cases he : execLocalA Assumptions.all L g u ins.op with
            | error e => simp [he] at ht
            | ok t' =>
              simp only [he, Out.tau.injEq] at ht
              subst ht
              rcases localA_pc_emu he with (h | h) | ⟨h, hs⟩
              · rw [h, next_of_follows hnj] at *
                omega
              · exact absurd h (no_indexed_jump hnj _)
              · have := hemus u.pc (by simpa using hs)
                simp only [decide_eq_true_eq] at this
                omega
          · simp [hl] at ht

/-- Local steps in the window never go back. -/
theorem rtg_fwd {lo hi : Nat} (hw : fwdWin lo hi = true) {u v : TState}
    (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u v) (h1 : lo ≤ u.pc)
    (h2 : u.pc ≤ hi) : u.pc ≤ v.pc ∧ v.pc ≤ hi := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨le_rfl, h2⟩
  | head ht _ ih =>
    obtain ⟨-, a2, a3⟩ := tau_fwd hw ht h1 h2
    obtain ⟨b1, b2⟩ := ih (by omega) a3
    omega

/-- **Two states of a local path at one pc of the window are one state.** -/
theorem rtg_fwd_unique {lo hi : Nat} (hw : fwdWin lo hi = true) {u v : TState}
    (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u v) (h1 : lo ≤ u.pc)
    (h2 : u.pc ≤ hi) (e : v.pc = u.pc) : v = u := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨c, hc, hct⟩
  · rfl
  · obtain ⟨-, a2, a3⟩ := tau_fwd hw hc h1 h2
    obtain ⟨b1, -⟩ := rtg_fwd hw hct (by omega) a3
    omega

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.EpiNext -/

section

-- domain: complete
public section

/-! # The event after a state at pc 2562

The code at 2562 to 2564 is local without jumps and a wait follows at 2565, so a state of a
lane at pc 2562 of a complete execution is followed by an event of pc 2565, or by undefined
behaviour. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

variable {L : Launch} {g : Nat}

theorem win2562 : fwdWin 2562 2565 = true := by decide +kernel

theorem code_len : 2565 ≤ kernel.code.length := by decide +kernel

/-- An event fired from a local instruction is undefined behaviour. -/
theorem estep_local_ub {t : TState} {e : Event} {o : Option TState}
    (hes : EStep kernel Assumptions.all L g t e o) {ins : Instr}
    (hc : kernel.code[t.pc]? = some ins) (hl : ins.op.isLocal = true) : ∃ f, e.kind = .ub f := by
  obtain ⟨m, ho, hf⟩ := hes
  have ub : ∀ f, m = .ub f → ∃ f, e.kind = .ub f := fun f h => by
    subst h
    exact ⟨f, by simp only [Fires] at hf; rw [hf.1]⟩
  unfold out at ho
  split at ho
  · cases ho
    exact ub _ rfl
  · split at ho
    · cases ho
      exact ub _ rfl
    · rename_i ins' hc'
      obtain rfl : ins' = ins := Option.some.inj (hc'.symm.trans hc)
      split at ho
      · cases ho
        exact ub _ rfl
      · cases ho
      · simp only [hl, ↓reduceIte] at ho
        split at ho
        · cases ho
        · cases ho
          exact ub _ rfl

/-- **The state about to perform the next event** of a lane is reached by local steps. -/
theorem next_state {X : Execution} {m : Mem0} (hX : Consistent L kernel Assumptions.all m X)
    (hg : g < L.threads) {k : Nat} {t0 : TState} {ev : Event}
    (hr : Run kernel Assumptions.all L g {} ((X.tr g).take k) (some t0))
    (nxt : X.get (g, k) = some ev) : ∃ s o, Relation.ReflTransGen (Tau kernel Assumptions.all L g)
      t0 s ∧ EStep kernel Assumptions.all L g s ev o := by
  obtain ⟨o, hrun⟩ := hX.thr g hg
  have hs := List.take_append_drop k (X.tr g)
  rw [← hs] at hrun
  have tail := Frame5.run_after_prefix hr hrun
  have hd : (X.tr g).drop k = ev :: ((X.tr g).drop (k + 1)) := by
    rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp nxt).1]
    rw [(List.getElem?_eq_some_iff.mp nxt).2]
  rw [hd] at tail
  generalize (X.tr g).drop (k + 1) = rest at tail
  cases tail with
  | step h1 hes _ => exact ⟨_, _, h1, hes⟩
  | last h1 hes => exact ⟨_, _, h1, hes⟩

/-- **The next event after a state at 2562** is at pc 2565 or undefined behaviour. -/
theorem next_2562 {X : Execution} {m : Mem0} (hX : Consistent L kernel Assumptions.all m X)
    (hc : Complete L X) (hg : g < L.threads) (hcl : ¬ ClcCanceled L X g) {k : Nat}
    {t0 t : TState} (hr : Run kernel Assumptions.all L g {} ((X.tr g).take k) (some t0))
    (ht : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0 t) (hpc : t.pc = 2562) :
    ∃ e, (X.tr g)[k]? = some e ∧ (e.pc = 2565 ∨ ∃ f, e.kind = .ub f) := by
  obtain ⟨o, hrun⟩ := hX.thr g hg
  have hs := List.take_append_drop k (X.tr g)
  rw [← hs] at hrun
  have tail := Frame5.run_after_prefix hr hrun
  have go : ∀ {t1 : TState} {e : Event} {o' : Option TState},
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0 t1 → EStep kernel Assumptions.all
        L g t1 e o' → e.pc = 2565 ∨ ∃ f, e.kind = .ub f := by
    intro t1 e o' h1 hes
    have e1 := EventFrame.estep_source_pc hes
    have ord : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t1 := by
      rcases V5.Core.rtg_tau_total ht h1 with h | h
      · exact h
      · rcases Relation.ReflTransGen.cases_head h with rfl | ⟨_, hTau, _⟩
        · exact .refl
        · exact (V5.Core.not_tau_of_stops (V5.Core.stops_of_estep hes) hTau).elim
    obtain ⟨a1, a2⟩ := rtg_fwd win2562 ord (by omega) (by omega)
    by_cases h5 : t1.pc = 2565
    · exact .inl (by omega)
    · obtain ⟨ins, hci⟩ : ∃ ins, kernel.code[t1.pc]? = some ins :=
        ⟨_, List.getElem?_eq_getElem (lt_of_lt_of_le (by omega : t1.pc < 2565) code_len)⟩
      exact .inr (estep_local_ub hes hci (fwdWin_at win2562 (by omega) (by omega) hci).2)
  cases hd : (X.tr g).drop k with
  | nil =>
    rw [hd] at tail
    exfalso
    obtain ⟨j, pc, hj, he⟩ := Frame5.complete_exit_last hc hg hcl
    have hk : (X.tr g).length ≤ k := by simpa using hd
    have := Run.no_exit hr (j := j) (pc := pc)
    rw [List.getElem?_take_of_lt (by omega)] at this
    exact this he
  | cons e rest =>
    rw [hd] at tail
    refine ⟨e, ?_, ?_⟩
    · have := List.getElem?_drop (xs := X.tr g) (i := k) (j := 0)
      rw [hd] at this
      simpa using this.symm
    · cases tail with
      | step h1 hes _ => exact go h1 hes
      | last h1 hes => exact go h1 hes

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

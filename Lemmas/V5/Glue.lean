-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Machine

@[expose] public section

/-! # Orthogonal V5 Machine Composition Combinators (`Glue`)

Four orthogonal combinators over `PTX.V5.SiteMachine mode K A L g`, working uniformly for both
`SafetyMode.inline` and `SafetyMode.deferred` with zero `Lemmas/Flow` imports:

1. `SiteMachine.branch` (`branch_steps`, `branch_sound`): prologue `P` handing off at
   `exit : P.D → Option ι` to role machines `R i` (replaces `Lemmas/Flow/Glue.lean`).
2. `SiteMachine.sub` & `SubLens` (`sub_stepAt`, `sub_sound`): embed a reusable parametric
   sub-machine `S` (e.g., CLC work-stealing query or cluster exit) into a parent machine via a lens
   and `FrameInv` preserved across `S`.
3. `SiteMachine.loop` (`loop_steps`, `loop_sound`): cyclic dispatcher `P` whose roles `R i` may
   return to `P` via `back : (i : ι) → (R i).D → Option P.D` (replaces `Lemmas/Flow/LoopGlue.lean`).
4. `SiteMachine.refine` (`refine_stepAt`, `refine_sound`): layer `DataAt : C.D → TState → Prop` and
   `DataInv : C.D → Prop` on top of an already-sound control machine `C` requiring only the
   incremental `DataStep` (replaces `Ctl×Data` overlay files).
5. Per-state loop steps (`loop_stepAt_inl/inr`), strict-step lifts through `branch`/`loop`
   (`*_stepFor`, `*_stepForQ`), and erasure through them (`Erases.branch`, `Erases.loop`).
6. `SiteMachine.loop2` (`loop2_steps`, `loop2_sound`): two-level sub-role dispatch whose
   sub-roles hand back to their role via `SubExit.leave` (extends `Lemmas/Flow/LoopGlue.lean`). -/

namespace PTX.V5

open PTX PTX.V5.Core

noncomputable section

namespace SiteMachine

variable {mode : SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

/-! ## 1. `SiteMachine.branch` (Prologue → Role Dispatch) -/

/-- The state of the branched machine for a state of `P`: the role's initial state at an exit. -/
def enter (P : SiteMachine mode K A L g) {ι : Type} (R : ι → SiteMachine mode K A L g)
    (exit : P.D → Option ι) (d : P.D) : P.D ⊕ (Σ i, (R i).D) :=
  match exit d with
  | some i => .inr ⟨i, (R i).init⟩
  | none => .inl d

/-- One machine from a prologue `P` and role machines `R i` entered at `exit`. -/
@[reducible] def branch (P : SiteMachine mode K A L g) {ι : Type}
    (R : ι → SiteMachine mode K A L g) (exit : P.D → Option ι) : SiteMachine mode K A L g where
  D := P.D ⊕ (Σ i, (R i).D)
  init := enter P R exit P.init
  pc := fun | .inl d => P.pc d | .inr ⟨i, d⟩ => (R i).pc d
  sub := fun | .inl d => P.sub d | .inr ⟨i, d⟩ => (R i).sub d
  acc := fun | .inl d => P.acc d | .inr ⟨i, d⟩ => (R i).acc d
  AtD := fun | .inl d, t => P.AtD d t | .inr ⟨i, d⟩, t => (R i).AtD d t
  atD_pc := fun {d t} h => by
    cases d with | inl d => exact P.atD_pc h | inr s => exact (R s.1).atD_pc h
  atD_fault := fun {d t} h => by
    cases d with | inl d => exact P.atD_fault h | inr s => exact (R s.1).atD_fault h
  guardOk := fun | .inl d, gd => P.guardOk d gd | .inr ⟨i, d⟩, gd => (R i).guardOk d gd
  guardOk_sound := fun {d t gd} h hg => by
    cases d with
    | inl d => exact P.guardOk_sound h hg
    | inr s => exact (R s.1).guardOk_sound h hg
  inv := fun | .inl d => P.inv d ∧ exit d = none | .inr ⟨i, d⟩ => (R i).inv d
  next := fun
    | .inl d, e => (P.next d e).map (Option.map (enter P R exit))
    | .inr ⟨i, d⟩, e => ((R i).next d e).map (Option.map fun d' => .inr ⟨i, d'⟩)

section Branch

variable {P : SiteMachine mode K A L g} {ι : Type} {R : ι → SiteMachine mode K A L g}
  {exit : P.D → Option ι}

theorem enter_none {d : P.D} (h : exit d = none) : enter P R exit d = .inl d := by
  unfold enter; rw [h]

theorem enter_some {d : P.D} {i : ι} (h : exit d = some i) :
    enter P R exit d = .inr ⟨i, (R i).init⟩ := by
  unfold enter; rw [h]

/-- Hand-off at exits of `P`: a concrete state of an exit state is a concrete state of its role's
initial state. -/
def Handoff (P : SiteMachine mode K A L g) {ι : Type} (R : ι → SiteMachine mode K A L g)
    (exit : P.D → Option ι) : Prop :=
  ∀ d i t, exit d = some i → P.AtD d t → P.inv d → (R i).AtD (R i).init t ∧ (R i).inv (R i).init

theorem good_enter (hglue : Handoff P R exit) {d : P.D} {t : TState} (h : P.Good (some d) t) :
    (branch P R exit).Good (some (enter P R exit d)) t := by
  cases mode with
  | inline =>
    cases hx : exit d with
    | none =>
      rw [enter_none hx]
      exact ⟨h.1, h.2, hx⟩
    | some i =>
      rw [enter_some hx]
      exact hglue d i t hx h.1 h.2
  | deferred =>
    rcases h with ⟨ha, hi⟩ | hUb
    · cases hx : exit d with
      | none =>
        rw [enter_none hx]
        exact .inl ⟨ha, hi, hx⟩
      | some i =>
        rw [enter_some hx]
        exact .inl (hglue d i t hx ha hi)
    · exact .inr hUb

/-- Step obligations of the branched machine (uniform for `.inline` and `.deferred`). -/
theorem branch_steps (hP : ∀ d, exit d = none → P.StepAt d) (hR : ∀ i d, (R i).StepAt d)
    (hglue : Handoff P R exit) : ∀ d, (branch P R exit).StepAt d := by
  intro d
  cases d with
  | inl d =>
    by_cases hx : exit d = none
    · have hs := hP d hx
      refine ⟨fun hinv => hs.site hinv.1, ?_⟩
      intro t e u ins hat hinv hc hf
      rcases hs.step ins hat hinv.1 hc hf with (hn | ⟨d', t', hn, hl, hg⟩) | ⟨hn, hd⟩
      · exact .inl (.inl (by show (P.next d e).map _ = _; rw [hn]; rfl))
      · exact .inl (.inr ⟨enter P R exit d', t', by show (P.next d e).map _ = _; rw [hn]; rfl,
          hl, good_enter hglue hg⟩)
      · exact .inr ⟨by show (P.next d e).map _ = _; rw [hn]; rfl, hd⟩
    · exact ⟨fun hinv => absurd hinv.2 hx, fun _ _ hinv => absurd hinv.2 hx⟩
  | inr s =>
    obtain ⟨i, d⟩ := s
    have hs := hR i d
    refine ⟨hs.site, ?_⟩
    intro t e u ins hat hinv hc hf
    rcases hs.step ins hat hinv hc hf with (hn | ⟨d', t', hn, hl, hg⟩) | ⟨hn, hd⟩
    · exact .inl (.inl (by show ((R i).next d e).map _ = _; rw [hn]; rfl))
    · refine .inl (.inr ⟨.inr ⟨i, d'⟩, t', by show ((R i).next d e).map _ = _; rw [hn]; rfl,
        hl, ?_⟩)
      cases mode <;> exact hg
    · exact .inr ⟨by show ((R i).next d e).map _ = _; rw [hn]; rfl, hd⟩

/-- Soundness of the branched machine (uniform for `.inline` and `.deferred`). -/
theorem branch_sound
    (hstart : ∃ t, Relation.ReflTransGen (Tau K A L g) {} t ∧ P.Good (some P.init) t)
    (hP : ∀ d, exit d = none → P.StepAt d) (hR : ∀ i d, (R i).StepAt d)
    (hglue : Handoff P R exit) : (branch P R exit).Sound where
  start := by
    obtain ⟨t, hl, hg⟩ := hstart
    exact ⟨t, hl, good_enter hglue hg⟩
  steps := branch_steps hP hR hglue

theorem branch_fired {i : ι} {d : (R i).D} {e : Event} {o : Option TState} :
    (branch P R exit).toMachine.Fired (some (.inr ⟨i, d⟩)) e o ↔
      (R i).toMachine.Fired (some d) e o := by
  cases mode <;> rfl

theorem branch_next_inr (i : ι) (d : (R i).D) (e : Event) :
    (branch P R exit).next (.inr ⟨i, d⟩) e =
      ((R i).next d e).map (Option.map fun d' => .inr ⟨i, d'⟩) :=
  rfl

end Branch

/-! ## 2. `SiteMachine.withFrame` / `Glue.sub` & `SubLens` (Parametric Sub-Machine Embedding) -/

/-- Wrap a reusable sub-machine `S` with an additional frame predicate `FrameInv` and optional
abstract condition `FrameCond` preserved across `S`. -/
@[reducible] def withFrame (S : SiteMachine mode K A L g) (FrameInv : S.D → TState → Prop)
    (FrameCond : S.D → Prop := fun _ => True) : SiteMachine mode K A L g where
  D := S.D
  init := S.init
  pc := S.pc
  sub := S.sub
  acc := S.acc
  AtD := fun d t => S.AtD d t ∧ FrameInv d t
  atD_pc := fun h => S.atD_pc h.1
  atD_fault := fun h => S.atD_fault h.1
  guardOk := S.guardOk
  guardOk_sound := fun h hg => S.guardOk_sound h.1 hg
  inv := fun d => S.inv d ∧ FrameCond d
  next := S.next

/-- Frame-preservation obligation for `SiteMachine.withFrame` / `Glue.sub` at state `s`. -/
def FrameStep (S : SiteMachine mode K A L g) (FrameInv : S.D → TState → Prop)
    (FrameCond : S.D → Prop) (s : S.D) : Prop :=
  ∀ {t e u d' t'} ins, S.AtD s t → FrameInv s t → S.inv s → FrameCond s →
    K.code[S.pc s]? = some ins → Fires (S.pc s) (eventTmpl A L g t ins.op) e (some u) →
    S.next s e = some (some d') → Relation.ReflTransGen (Tau K A L g) u t' →
    S.AtD d' t' → S.inv d' → FrameInv d' t' ∧ FrameCond d'

theorem sub_stepAt_self {S : SiteMachine mode K A L g} {FrameInv : S.D → TState → Prop}
    {FrameCond : S.D → Prop} {s : S.D}
    (hS : S.StepAt s) (hF : FrameStep S FrameInv FrameCond s) :
    (S.withFrame FrameInv FrameCond).StepAt s where
  site := fun hinv => hS.site hinv.1
  step := by
    intro t e u ins hat hinv hc hf
    rcases hS.step ins hat.1 hinv.1 hc hf with (hn | ⟨d', t', hn, hl, hg⟩) | hd
    · exact .inl (.inl hn)
    · cases mode with
      | inline =>
        obtain ⟨ha', hi'⟩ := hg
        obtain ⟨hf', hc'⟩ := hF ins hat.1 hat.2 hinv.1 hinv.2 hc hf hn hl ha' hi'
        exact .inl (.inr ⟨d', t', hn, hl, ⟨ha', hf'⟩, ⟨hi', hc'⟩⟩)
      | deferred =>
        rcases hg with ⟨ha', hi'⟩ | hUb
        · obtain ⟨hf', hc'⟩ := hF ins hat.1 hat.2 hinv.1 hinv.2 hc hf hn hl ha' hi'
          exact .inl (.inr ⟨d', t', hn, hl, .inl ⟨⟨ha', hf'⟩, ⟨hi', hc'⟩⟩⟩)
        · exact .inl (.inr ⟨d', t', hn, hl, .inr hUb⟩)
    · exact .inr hd

theorem sub_sound {S : SiteMachine mode K A L g} {FrameInv : S.D → TState → Prop}
    {FrameCond : S.D → Prop} (hS : S.Sound)
    (hStart : ∀ t, Relation.ReflTransGen (Tau K A L g) {} t → S.AtD S.init t → S.inv S.init →
      FrameInv S.init t ∧ FrameCond S.init)
    (hF : ∀ s, FrameStep S FrameInv FrameCond s) :
    (S.withFrame FrameInv FrameCond).Sound where
  start := by
    obtain ⟨t, hl, hg⟩ := hS.start
    cases mode with
    | inline =>
      obtain ⟨hf', hc'⟩ := hStart t hl hg.1 hg.2
      exact ⟨t, hl, ⟨hg.1, hf'⟩, ⟨hg.2, hc'⟩⟩
    | deferred =>
      rcases hg with ⟨ha, hi⟩ | hUb
      · obtain ⟨hf', hc'⟩ := hStart t hl ha hi
        exact ⟨t, hl, .inl ⟨⟨ha, hf'⟩, ⟨hi, hc'⟩⟩⟩
      · exact ⟨t, hl, .inr hUb⟩
  steps := fun s => sub_stepAt_self (hS.steps s) (hF s)

/-- A lens embedding a reusable sub-machine `S` into an existing parent machine `M`, carrying a
frame predicate `FrameInv` on the parent's untouched state. -/
structure SubLens (S M : SiteMachine mode K A L g) where
  embed : S.D → M.D
  FrameInv : S.D → TState → Prop
  pc_eq : ∀ s, M.pc (embed s) = S.pc s
  guard_ok : ∀ s gd, S.guardOk s gd → M.guardOk (embed s) gd
  atD_to : ∀ s t, M.AtD (embed s) t → S.AtD s t ∧ FrameInv s t
  inv_to : ∀ s, M.inv (embed s) → S.inv s
  atD_from : ∀ s t, S.AtD s t → S.inv s → FrameInv s t → M.AtD (embed s) t ∧ M.inv (embed s)

/-- Lift `S.StepAt s` directly to `M.StepAt (L.embed s)` through a `SubLens` when `M.next` follows
`S.next` via `L.embed` and `L.FrameInv` is preserved across the crossing. -/
theorem sub_stepAt {S M : SiteMachine mode K A L g} (lens : SubLens S M) {s : S.D}
    (hS : S.StepAt s)
    (hNext : ∀ e, M.next (lens.embed s) e = (S.next s e).map (Option.map lens.embed))
    (hFrame : ∀ {t e u d' t'} ins, M.AtD (lens.embed s) t → M.inv (lens.embed s) →
      K.code[S.pc s]? = some ins → Fires (S.pc s) (eventTmpl A L g t ins.op) e (some u) →
      S.next s e = some (some d') → Relation.ReflTransGen (Tau K A L g) u t' →
      S.AtD d' t' → S.inv d' → lens.FrameInv d' t') :
    M.StepAt (lens.embed s) where
  site := fun hinv => by
    obtain ⟨ins, hc, hl, hg⟩ := hS.site (lens.inv_to s hinv)
    exact ⟨ins, (lens.pc_eq s).symm ▸ hc, hl, lens.guard_ok s ins.guard hg⟩
  step := by
    intro t e u ins hat hinv hc hf
    have hcS : K.code[S.pc s]? = some ins := by rw [← lens.pc_eq s]; exact hc
    have hfS : Fires (S.pc s) (eventTmpl A L g t ins.op) e (some u) := by
      rw [← lens.pc_eq s]; exact hf
    have hto := lens.atD_to s t hat
    have hiS := lens.inv_to s hinv
    rcases hS.step ins hto.1 hiS hcS hfS with (hn | ⟨d', t', hn, hl, hg⟩) | ⟨hn, hd⟩
    · exact .inl (.inl (by rw [hNext e, hn]; rfl))
    · cases mode with
      | inline =>
        obtain ⟨ha', hi'⟩ := hg
        have hfr := hFrame ins hat hinv hcS hfS hn hl ha' hi'
        exact .inl (.inr ⟨lens.embed d', t', by rw [hNext e, hn]; rfl, hl,
          lens.atD_from d' t' ha' hi' hfr⟩)
      | deferred =>
        rcases hg with ⟨ha', hi'⟩ | hUb
        · have hfr := hFrame ins hat hinv hcS hfS hn hl ha' hi'
          exact .inl (.inr ⟨lens.embed d', t', by rw [hNext e, hn]; rfl, hl,
            .inl (lens.atD_from d' t' ha' hi' hfr)⟩)
        · exact .inl (.inr ⟨lens.embed d', t', by rw [hNext e, hn]; rfl, hl, .inr hUb⟩)
    · exact .inr ⟨by rw [hNext e, hn]; rfl, hd⟩

/-! ## 3. `SiteMachine.loop` (Cyclic Dispatcher & Returning Roles) -/

/-- The state of the looped machine after a role state: the dispatcher state it returns to
(entered in turn), or the role state itself. -/
def backEnter (P : SiteMachine mode K A L g) {ι : Type} (R : ι → SiteMachine mode K A L g)
    (exit : P.D → Option ι) (back : (i : ι) → (R i).D → Option P.D) (i : ι) (d : (R i).D) :
    P.D ⊕ (Σ i, (R i).D) :=
  match back i d with
  | some p => enter P R exit p
  | none => .inr ⟨i, d⟩

/-- One machine from a dispatcher `P` and roles `R i` that may return to `P` via `back`. -/
@[reducible] def loop (P : SiteMachine mode K A L g) {ι : Type}
    (R : ι → SiteMachine mode K A L g) (exit : P.D → Option ι)
    (back : (i : ι) → (R i).D → Option P.D) : SiteMachine mode K A L g where
  D := P.D ⊕ (Σ i, (R i).D)
  init := enter P R exit P.init
  pc := fun | .inl d => P.pc d | .inr ⟨i, d⟩ => (R i).pc d
  sub := fun | .inl d => P.sub d | .inr ⟨i, d⟩ => (R i).sub d
  acc := fun | .inl d => P.acc d | .inr ⟨i, d⟩ => (R i).acc d
  AtD := fun | .inl d, t => P.AtD d t | .inr ⟨i, d⟩, t => (R i).AtD d t
  atD_pc := fun {d t} h => by
    cases d with | inl d => exact P.atD_pc h | inr s => exact (R s.1).atD_pc h
  atD_fault := fun {d t} h => by
    cases d with | inl d => exact P.atD_fault h | inr s => exact (R s.1).atD_fault h
  guardOk := fun | .inl d, gd => P.guardOk d gd | .inr ⟨i, d⟩, gd => (R i).guardOk d gd
  guardOk_sound := fun {d t gd} h hg => by
    cases d with
    | inl d => exact P.guardOk_sound h hg
    | inr s => exact (R s.1).guardOk_sound h hg
  inv := fun | .inl d => P.inv d ∧ exit d = none | .inr ⟨i, d⟩ => (R i).inv d ∧ back i d = none
  next := fun
    | .inl d, e => (P.next d e).map (Option.map (enter P R exit))
    | .inr ⟨i, d⟩, e => ((R i).next d e).map (Option.map (backEnter P R exit back i))

section Loop

variable {P : SiteMachine mode K A L g} {ι : Type} {R : ι → SiteMachine mode K A L g}
  {exit : P.D → Option ι} {back : (i : ι) → (R i).D → Option P.D}

/-- Hand-off at returns from roles back to dispatcher `P`. -/
def Back (P : SiteMachine mode K A L g) {ι : Type} (R : ι → SiteMachine mode K A L g)
    (back : (i : ι) → (R i).D → Option P.D) : Prop :=
  ∀ i d p t, back i d = some p → (R i).AtD d t → (R i).inv d → P.AtD p t ∧ P.inv p

theorem good_enter_loop (hglue : Handoff P R exit) (hinit : ∀ i, back i (R i).init = none)
    {d : P.D} {t : TState} (h : P.Good (some d) t) :
    (loop P R exit back).Good (some (enter P R exit d)) t := by
  cases mode with
  | inline =>
    cases hx : exit d with
    | none =>
      rw [enter_none hx]
      exact ⟨h.1, h.2, hx⟩
    | some i =>
      rw [enter_some hx]
      obtain ⟨h1, h2⟩ := hglue d i t hx h.1 h.2
      exact ⟨h1, h2, hinit i⟩
  | deferred =>
    rcases h with ⟨ha, hi⟩ | hUb
    · cases hx : exit d with
      | none =>
        rw [enter_none hx]
        exact .inl ⟨ha, hi, hx⟩
      | some i =>
        rw [enter_some hx]
        obtain ⟨h1, h2⟩ := hglue d i t hx ha hi
        exact .inl ⟨h1, h2, hinit i⟩
    · exact .inr hUb

theorem good_backEnter (hglue : Handoff P R exit) (hback : Back P R back)
    (hinit : ∀ i, back i (R i).init = none) {i : ι} {d : (R i).D} {t : TState}
    (h : (R i).Good (some d) t) :
    (loop P R exit back).Good (some (backEnter P R exit back i d)) t := by
  unfold backEnter
  cases mode with
  | inline =>
    cases hb : back i d with
    | none => exact ⟨h.1, h.2, hb⟩
    | some p => exact good_enter_loop hglue hinit (hback i d p t hb h.1 h.2)
  | deferred =>
    rcases h with ⟨ha, hi⟩ | hUb
    · cases hb : back i d with
      | none => exact .inl ⟨ha, hi, hb⟩
      | some p => exact good_enter_loop hglue hinit (.inl (hback i d p t hb ha hi))
    · cases back i d <;> exact .inr hUb

/-- Step obligations of the looped machine (uniform for `.inline` and `.deferred`). -/
theorem loop_steps (hP : ∀ d, exit d = none → P.StepAt d)
    (hR : ∀ i d, back i d = none → (R i).StepAt d) (hglue : Handoff P R exit)
    (hback : Back P R back) (hinit : ∀ i, back i (R i).init = none) :
    ∀ d, (loop P R exit back).StepAt d := by
  intro d
  cases d with
  | inl d =>
    by_cases hx : exit d = none
    · have hs := hP d hx
      refine ⟨fun hinv => hs.site hinv.1, ?_⟩
      intro t e u ins hat hinv hc hf
      rcases hs.step ins hat hinv.1 hc hf with (hn | ⟨d', t', hn, hl, hg⟩) | ⟨hn, hd⟩
      · exact .inl (.inl (by show (P.next d e).map _ = _; rw [hn]; rfl))
      · exact .inl (.inr ⟨enter P R exit d', t', by show (P.next d e).map _ = _; rw [hn]; rfl,
          hl, good_enter_loop hglue hinit hg⟩)
      · exact .inr ⟨by show (P.next d e).map _ = _; rw [hn]; rfl, hd⟩
    · exact ⟨fun hinv => absurd hinv.2 hx, fun _ _ hinv => absurd hinv.2 hx⟩
  | inr s =>
    obtain ⟨i, d⟩ := s
    by_cases hb : back i d = none
    · have hs := hR i d hb
      refine ⟨fun hinv => hs.site hinv.1, ?_⟩
      intro t e u ins hat hinv hc hf
      rcases hs.step ins hat hinv.1 hc hf with (hn | ⟨d', t', hn, hl, hg⟩) | ⟨hn, hd⟩
      · exact .inl (.inl (by show ((R i).next d e).map _ = _; rw [hn]; rfl))
      · exact .inl (.inr ⟨backEnter P R exit back i d', t',
          by show ((R i).next d e).map _ = _; rw [hn]; rfl, hl,
          good_backEnter hglue hback hinit hg⟩)
      · exact .inr ⟨by show ((R i).next d e).map _ = _; rw [hn]; rfl, hd⟩
    · exact ⟨fun hinv => absurd hinv.2 hb, fun _ _ hinv => absurd hinv.2 hb⟩

/-- Soundness of the looped machine (uniform for `.inline` and `.deferred`). -/
theorem loop_sound
    (hstart : ∃ t, Relation.ReflTransGen (Tau K A L g) {} t ∧ P.Good (some P.init) t)
    (hP : ∀ d, exit d = none → P.StepAt d) (hR : ∀ i d, back i d = none → (R i).StepAt d)
    (hglue : Handoff P R exit) (hback : Back P R back) (hinit : ∀ i, back i (R i).init = none) :
    (loop P R exit back).Sound where
  start := by
    obtain ⟨t, hl, hg⟩ := hstart
    exact ⟨t, hl, good_enter_loop hglue hinit hg⟩
  steps := loop_steps hP hR hglue hback hinit

theorem loop_next_inl (d : P.D) (e : Event) :
    (loop P R exit back).next (.inl d) e = (P.next d e).map (Option.map (enter P R exit)) :=
  rfl

theorem loop_next_inr (i : ι) (d : (R i).D) (e : Event) :
    (loop P R exit back).next (.inr ⟨i, d⟩) e =
      ((R i).next d e).map (Option.map (backEnter P R exit back i)) :=
  rfl

end Loop

/-! ## 4. `SiteMachine.refine` (Control × Data Layered Refinement) -/

/-- Layer a data predicate `DataAt` and abstract data invariant `DataInv` on top of an already-sound
control machine `C`, yielding `AtD' d t := C.AtD d t ∧ DataAt d t` and
`inv' d := C.inv d ∧ DataInv d`. -/
@[reducible] def refine (C : SiteMachine mode K A L g) (DataAt : C.D → TState → Prop)
    (DataInv : C.D → Prop) : SiteMachine mode K A L g where
  D := C.D
  init := C.init
  pc := C.pc
  sub := C.sub
  acc := C.acc
  AtD := fun d t => C.AtD d t ∧ DataAt d t
  atD_pc := fun h => C.atD_pc h.1
  atD_fault := fun h => C.atD_fault h.1
  guardOk := C.guardOk
  guardOk_sound := fun h hg => C.guardOk_sound h.1 hg
  inv := fun d => C.inv d ∧ DataInv d
  next := C.next

section Refine

variable {C : SiteMachine mode K A L g} {DataAt : C.D → TState → Prop} {DataInv : C.D → Prop}

/-- Incremental data-preservation obligation at control state `d`: given that `C` already crosses
from `d` to `d'` along `u →* t'`, prove only `DataAt d' t' ∧ DataInv d'`. -/
def DataStep (C : SiteMachine mode K A L g) (DataAt : C.D → TState → Prop)
    (DataInv : C.D → Prop) (d : C.D) : Prop :=
  ∀ {t e u d' t'} ins, C.AtD d t → DataAt d t → C.inv d → DataInv d →
    K.code[C.pc d]? = some ins → Fires (C.pc d) (eventTmpl A L g t ins.op) e (some u) →
    C.next d e = some (some d') → Relation.ReflTransGen (Tau K A L g) u t' →
    C.AtD d' t' → C.inv d' → DataAt d' t' ∧ DataInv d'

/-- Per-site refinement step (uniform for `.inline` and `.deferred`). -/
theorem refine_stepAt {d : C.D} (hC : C.StepAt d) (hData : DataStep C DataAt DataInv d) :
    (C.refine DataAt DataInv).StepAt d where
  site := fun hinv => hC.site hinv.1
  step := by
    intro t e u ins hat hinv hc hf
    rcases hC.step ins hat.1 hinv.1 hc hf with (hn | ⟨d', t', hn, hl, hg⟩) | hd
    · exact .inl (.inl hn)
    · cases mode with
      | inline =>
        obtain ⟨ha', hi'⟩ := hg
        obtain ⟨hdA, hdI⟩ := hData ins hat.1 hat.2 hinv.1 hinv.2 hc hf hn hl ha' hi'
        exact .inl (.inr ⟨d', t', hn, hl, ⟨ha', hdA⟩, ⟨hi', hdI⟩⟩)
      | deferred =>
        rcases hg with ⟨ha', hi'⟩ | hUb
        · obtain ⟨hdA, hdI⟩ := hData ins hat.1 hat.2 hinv.1 hinv.2 hc hf hn hl ha' hi'
          exact .inl (.inr ⟨d', t', hn, hl, .inl ⟨⟨ha', hdA⟩, ⟨hi', hdI⟩⟩⟩)
        · exact .inl (.inr ⟨d', t', hn, hl, .inr hUb⟩)
    · exact .inr hd

/-- Soundness of the refined machine, requiring only `hStart` and incremental `DataStep`
(uniform for `.inline` and `.deferred`). -/
theorem refine_sound (hC : C.Sound)
    (hStart : ∀ t, Relation.ReflTransGen (Tau K A L g) {} t → C.AtD C.init t → C.inv C.init →
      DataAt C.init t ∧ DataInv C.init)
    (hData : ∀ d, DataStep C DataAt DataInv d) :
    (C.refine DataAt DataInv).Sound where
  start := by
    obtain ⟨t, hl, hg⟩ := hC.start
    cases mode with
    | inline =>
      obtain ⟨hdA, hdI⟩ := hStart t hl hg.1 hg.2
      exact ⟨t, hl, ⟨hg.1, hdA⟩, ⟨hg.2, hdI⟩⟩
    | deferred =>
      rcases hg with ⟨ha, hi⟩ | hUb
      · obtain ⟨hdA, hdI⟩ := hStart t hl ha hi
        exact ⟨t, hl, .inl ⟨⟨ha, hdA⟩, ⟨hi, hdI⟩⟩⟩
      · exact ⟨t, hl, .inr hUb⟩
  steps := fun d => refine_stepAt (hC.steps d) (hData d)

/-- `after` of a refined machine is identical to `after` of its base control machine. -/
theorem refine_after (σ : Option C.D) (es : List Event) :
    (C.refine DataAt DataInv).toMachine.after σ es = C.toMachine.after σ es := by
  induction es generalizing σ with
  | nil => rfl
  | cons e es ih =>
    cases σ with
    | none => exact ih none
    | some d =>
      show (C.next d e).bind _ = (C.next d e).bind _
      cases C.next d e with
      | none => rfl
      | some σ' => exact ih σ'

end Refine

/-! ## 5. Per-State Loop Steps, Strict-Step Lifts, and Erasure through `branch` / `loop` -/

section Lifts

variable {P : SiteMachine mode K A L g} {ι : Type} {R : ι → SiteMachine mode K A L g}
  {exit : P.D → Option ι} {back : (i : ι) → (R i).D → Option P.D}

/-- A concrete state of a dispatcher state is a concrete state of its branched state. -/
theorem atD_enter (hglue : Handoff P R exit) {d : P.D} {t : TState} (ha : P.AtD d t)
    (hi : P.inv d) :
    (branch P R exit).AtD (enter P R exit d) t ∧ (branch P R exit).inv (enter P R exit d) := by
  cases hx : exit d with
  | none => rw [enter_none hx]; exact ⟨ha, hi, hx⟩
  | some i => rw [enter_some hx]; exact hglue d i t hx ha hi

/-- A concrete state of a dispatcher state is a concrete state of its looped state. -/
theorem atD_enter_loop (hglue : Handoff P R exit) (hinit : ∀ i, back i (R i).init = none)
    {d : P.D} {t : TState} (ha : P.AtD d t) (hi : P.inv d) :
    (loop P R exit back).AtD (enter P R exit d) t ∧
      (loop P R exit back).inv (enter P R exit d) := by
  cases hx : exit d with
  | none => rw [enter_none hx]; exact ⟨ha, hi, hx⟩
  | some i =>
    rw [enter_some hx]
    obtain ⟨h1, h2⟩ := hglue d i t hx ha hi
    exact ⟨h1, h2, hinit i⟩

/-- A concrete state of a role state is a concrete state of its looped state. -/
theorem atD_backEnter (hglue : Handoff P R exit) (hback : Back P R back)
    (hinit : ∀ i, back i (R i).init = none) {i : ι} {d : (R i).D} {t : TState}
    (ha : (R i).AtD d t) (hi : (R i).inv d) :
    (loop P R exit back).AtD (backEnter P R exit back i d) t ∧
      (loop P R exit back).inv (backEnter P R exit back i d) := by
  unfold backEnter
  cases hb : back i d with
  | none => exact ⟨ha, hi, hb⟩
  | some p =>
    obtain ⟨h1, h2⟩ := hback i d p t hb ha hi
    exact atD_enter_loop hglue hinit h1 h2

/-- The step obligation of a dispatcher state of the looped machine. -/
theorem loop_stepAt_inl {d : P.D} (hP : exit d = none → P.StepAt d) (hglue : Handoff P R exit)
    (hinit : ∀ i, back i (R i).init = none) : (loop P R exit back).StepAt (.inl d) := by
  by_cases hx : exit d = none
  · have hs := hP hx
    refine ⟨fun hinv => hs.site hinv.1, ?_⟩
    intro t e u ins hat hinv hc hf
    rcases hs.step ins hat hinv.1 hc hf with (hn | ⟨d', t', hn, hl, hg⟩) | ⟨hn, hd⟩
    · exact .inl (.inl (by show (P.next d e).map _ = _; rw [hn]; rfl))
    · exact .inl (.inr ⟨enter P R exit d', t', by show (P.next d e).map _ = _; rw [hn]; rfl,
        hl, good_enter_loop hglue hinit hg⟩)
    · exact .inr ⟨by show (P.next d e).map _ = _; rw [hn]; rfl, hd⟩
  · exact ⟨fun hinv => absurd hinv.2 hx, fun _ _ hinv => absurd hinv.2 hx⟩

/-- The step obligation of a role state of the looped machine. -/
theorem loop_stepAt_inr {i : ι} {d : (R i).D} (hR : back i d = none → (R i).StepAt d)
    (hglue : Handoff P R exit) (hback : Back P R back) (hinit : ∀ i, back i (R i).init = none) :
    (loop P R exit back).StepAt (.inr ⟨i, d⟩) := by
  by_cases hb : back i d = none
  · have hs := hR hb
    refine ⟨fun hinv => hs.site hinv.1, ?_⟩
    intro t e u ins hat hinv hc hf
    rcases hs.step ins hat hinv.1 hc hf with (hn | ⟨d', t', hn, hl, hg⟩) | ⟨hn, hd⟩
    · exact .inl (.inl (by show ((R i).next d e).map _ = _; rw [hn]; rfl))
    · exact .inl (.inr ⟨backEnter P R exit back i d', t',
        by show ((R i).next d e).map _ = _; rw [hn]; rfl, hl,
        good_backEnter hglue hback hinit hg⟩)
    · exact .inr ⟨by show ((R i).next d e).map _ = _; rw [hn]; rfl, hd⟩
  · exact ⟨fun hinv => absurd hinv.2 hb, fun _ _ hinv => absurd hinv.2 hb⟩

theorem branch_inl_stepFor {d : P.D} {e : Event} (hP : exit d = none → P.StepFor d e)
    (hglue : Handoff P R exit) : (branch P R exit).StepFor (.inl d) e := by
  intro t u ins hat hinv hc hf
  rcases hP hinv.2 ins hat hinv.1 hc hf with (hn | ⟨d', t', hn, hl, ha, hi⟩) | ⟨hn, hd⟩
  · exact .inl (.inl (by show (P.next d e).map _ = _; rw [hn]; rfl))
  · exact .inl (.inr ⟨enter P R exit d', t', by show (P.next d e).map _ = _; rw [hn]; rfl, hl,
      atD_enter hglue ha hi⟩)
  · exact .inr ⟨by show (P.next d e).map _ = _; rw [hn]; rfl, hd⟩

theorem branch_inr_stepFor {i : ι} {d : (R i).D} {e : Event} (h : (R i).StepFor d e) :
    (branch P R exit).StepFor (.inr ⟨i, d⟩) e := by
  intro t u ins hat hinv hc hf
  rcases h ins hat hinv hc hf with (hn | ⟨d', t', hn, hl, ha, hi⟩) | ⟨hn, hd⟩
  · exact .inl (.inl (by show ((R i).next d e).map _ = _; rw [hn]; rfl))
  · exact .inl (.inr ⟨.inr ⟨i, d'⟩, t', by show ((R i).next d e).map _ = _; rw [hn]; rfl, hl,
      ha, hi⟩)
  · exact .inr ⟨by show ((R i).next d e).map _ = _; rw [hn]; rfl, hd⟩

theorem branch_inl_stepForQ {Q : TState → Prop} {Wf : Event → Prop} {d : P.D} {e : Event}
    (hP : exit d = none → P.StepForQ Q Wf d e) (hglue : Handoff P R exit) :
    (branch P R exit).StepForQ Q Wf (.inl d) e := by
  intro t u ins hat hinv hc hq hw hf
  rcases hP hinv.2 ins hat hinv.1 hc hq hw hf with ⟨d', t', hn, hl, ha, hi, hq'⟩ | ⟨hn, hd⟩
  · obtain ⟨h1, h2⟩ := atD_enter hglue ha hi
    exact .inl ⟨enter P R exit d', t', by show (P.next d e).map _ = _; rw [hn]; rfl, hl,
      h1, h2, hq'⟩
  · exact .inr ⟨by show (P.next d e).map _ = _; rw [hn]; rfl, hd⟩

theorem branch_inr_stepForQ {Q : TState → Prop} {Wf : Event → Prop} {i : ι} {d : (R i).D}
    {e : Event} (h : (R i).StepForQ Q Wf d e) :
    (branch P R exit).StepForQ Q Wf (.inr ⟨i, d⟩) e := by
  intro t u ins hat hinv hc hq hw hf
  rcases h ins hat hinv hc hq hw hf with ⟨d', t', hn, hl, ha, hi, hq'⟩ | ⟨hn, hd⟩
  · exact .inl ⟨.inr ⟨i, d'⟩, t', by show ((R i).next d e).map _ = _; rw [hn]; rfl, hl,
      ha, hi, hq'⟩
  · exact .inr ⟨by show ((R i).next d e).map _ = _; rw [hn]; rfl, hd⟩

theorem loop_inl_stepFor {d : P.D} {e : Event} (hP : exit d = none → P.StepFor d e)
    (hglue : Handoff P R exit) (hinit : ∀ i, back i (R i).init = none) :
    (loop P R exit back).StepFor (.inl d) e := by
  intro t u ins hat hinv hc hf
  rcases hP hinv.2 ins hat hinv.1 hc hf with (hn | ⟨d', t', hn, hl, ha, hi⟩) | ⟨hn, hd⟩
  · exact .inl (.inl (by show (P.next d e).map _ = _; rw [hn]; rfl))
  · exact .inl (.inr ⟨enter P R exit d', t', by show (P.next d e).map _ = _; rw [hn]; rfl, hl,
      atD_enter_loop hglue hinit ha hi⟩)
  · exact .inr ⟨by show (P.next d e).map _ = _; rw [hn]; rfl, hd⟩

theorem loop_inr_stepFor {i : ι} {d : (R i).D} {e : Event}
    (hR : back i d = none → (R i).StepFor d e) (hglue : Handoff P R exit)
    (hback : Back P R back) (hinit : ∀ i, back i (R i).init = none) :
    (loop P R exit back).StepFor (.inr ⟨i, d⟩) e := by
  intro t u ins hat hinv hc hf
  rcases hR hinv.2 ins hat hinv.1 hc hf with (hn | ⟨d', t', hn, hl, ha, hi⟩) | ⟨hn, hd⟩
  · exact .inl (.inl (by show ((R i).next d e).map _ = _; rw [hn]; rfl))
  · exact .inl (.inr ⟨backEnter P R exit back i d', t',
      by show ((R i).next d e).map _ = _; rw [hn]; rfl, hl, atD_backEnter hglue hback hinit ha hi⟩)
  · exact .inr ⟨by show ((R i).next d e).map _ = _; rw [hn]; rfl, hd⟩

theorem loop_inl_stepForQ {Q : TState → Prop} {Wf : Event → Prop} {d : P.D} {e : Event}
    (hP : exit d = none → P.StepForQ Q Wf d e) (hglue : Handoff P R exit)
    (hinit : ∀ i, back i (R i).init = none) :
    (loop P R exit back).StepForQ Q Wf (.inl d) e := by
  intro t u ins hat hinv hc hq hw hf
  rcases hP hinv.2 ins hat hinv.1 hc hq hw hf with ⟨d', t', hn, hl, ha, hi, hq'⟩ | ⟨hn, hd⟩
  · obtain ⟨h1, h2⟩ := atD_enter_loop hglue hinit ha hi
    exact .inl ⟨enter P R exit d', t', by show (P.next d e).map _ = _; rw [hn]; rfl, hl,
      h1, h2, hq'⟩
  · exact .inr ⟨by show (P.next d e).map _ = _; rw [hn]; rfl, hd⟩

theorem loop_inr_stepForQ {Q : TState → Prop} {Wf : Event → Prop} {i : ι} {d : (R i).D}
    {e : Event} (hR : back i d = none → (R i).StepForQ Q Wf d e) (hglue : Handoff P R exit)
    (hback : Back P R back) (hinit : ∀ i, back i (R i).init = none) :
    (loop P R exit back).StepForQ Q Wf (.inr ⟨i, d⟩) e := by
  intro t u ins hat hinv hc hq hw hf
  rcases hR hinv.2 ins hat hinv.1 hc hq hw hf with ⟨d', t', hn, hl, ha, hi, hq'⟩ | ⟨hn, hd⟩
  · obtain ⟨h1, h2⟩ := atD_backEnter hglue hback hinit ha hi
    exact .inl ⟨backEnter P R exit back i d', t',
      by show ((R i).next d e).map _ = _; rw [hn]; rfl, hl, h1, h2, hq'⟩
  · exact .inr ⟨by show ((R i).next d e).map _ = _; rw [hn]; rfl, hd⟩

end Lifts

section EraseGlue

/-- The erasure of a dispatched state: the dispatcher's states stay, a role's state erases. -/
def eraseSum {P : SiteMachine mode K A L g} {ι : Type} {R' R : ι → SiteMachine mode K A L g}
    (er : ∀ i, (R' i).D → (R i).D) : P.D ⊕ (Σ i, (R' i).D) → P.D ⊕ (Σ i, (R i).D)
  | .inl d => .inl d
  | .inr ⟨i, d⟩ => .inr ⟨i, er i d⟩

variable {P : SiteMachine mode K A L g} {ι : Type} {R' R : ι → SiteMachine mode K A L g}
  {exit : P.D → Option ι} {er : ∀ i, (R' i).D → (R i).D}

theorem eraseSum_enter (h : ∀ i, Erases (R' i) (R i) (er i)) (d : P.D) :
    eraseSum er (enter P R' exit d) = enter P R exit d := by
  unfold enter
  cases exit d with
  | none => rfl
  | some i => simp only [eraseSum, (h i).init]

/-- **The branch keeps erasure**: the same dispatcher and exits, roles that erase. -/
theorem Erases.branch (h : ∀ i, Erases (R' i) (R i) (er i)) :
    Erases (SiteMachine.branch P R' exit) (SiteMachine.branch P R exit) (eraseSum er) := by
  refine ⟨eraseSum_enter h P.init, fun {d e d'} hn => ?_⟩
  cases d with
  | inl d =>
    change (P.next d e).map (Option.map (enter P R' exit)) = _ at hn
    change (P.next d e).map (Option.map (enter P R exit)) = _
    rcases hp : P.next d e with _ | _ | b
    · rw [hp] at hn; cases hn
    · rw [hp] at hn; cases hn
    · rw [hp] at hn
      simp only [Option.map_some, Option.some.injEq] at hn
      subst hn
      simp only [Option.map_some, eraseSum_enter h]
  | inr a =>
    obtain ⟨i, d⟩ := a
    change ((R' i).next d e).map
      (Option.map fun d' => (Sum.inr ⟨i, d'⟩ : P.D ⊕ (Σ i, (R' i).D))) = _ at hn
    change ((R i).next (er i d) e).map
      (Option.map fun d' => (Sum.inr ⟨i, d'⟩ : P.D ⊕ (Σ i, (R i).D))) = _
    rcases hp : (R' i).next d e with _ | _ | b
    · rw [hp] at hn; cases hn
    · rw [hp] at hn; cases hn
    · rw [hp] at hn
      simp only [Option.map_some, Option.some.injEq] at hn
      subst hn
      rw [(h i).next hp]
      rfl

/-- **The loop keeps erasure**: the same dispatcher and exits, roles that erase, and returns read
through the erasure. -/
theorem Erases.loop {back' : (i : ι) → (R' i).D → Option P.D}
    {back : (i : ι) → (R i).D → Option P.D} (h : ∀ i, Erases (R' i) (R i) (er i))
    (hb : ∀ i d, back' i d = back i (er i d)) :
    Erases (SiteMachine.loop P R' exit back') (SiteMachine.loop P R exit back) (eraseSum er) := by
  have hbe : ∀ i d, eraseSum er (backEnter P R' exit back' i d) =
      backEnter P R exit back i (er i d) := by
    intro i d
    unfold backEnter
    rw [hb]
    cases back i (er i d) with
    | none => rfl
    | some p => exact eraseSum_enter h p
  refine ⟨eraseSum_enter h P.init, fun {d e d'} hn => ?_⟩
  cases d with
  | inl d =>
    change (P.next d e).map (Option.map (enter P R' exit)) = _ at hn
    change (P.next d e).map (Option.map (enter P R exit)) = _
    rcases hp : P.next d e with _ | _ | b
    · rw [hp] at hn; cases hn
    · rw [hp] at hn; cases hn
    · rw [hp] at hn
      simp only [Option.map_some, Option.some.injEq] at hn
      subst hn
      simp only [Option.map_some, eraseSum_enter h]
  | inr a =>
    obtain ⟨i, d⟩ := a
    change ((R' i).next d e).map (Option.map (backEnter P R' exit back' i)) = _ at hn
    change ((R i).next (er i d) e).map (Option.map (backEnter P R exit back i)) = _
    rcases hp : (R' i).next d e with _ | _ | b
    · rw [hp] at hn; cases hn
    · rw [hp] at hn; cases hn
    · rw [hp] at hn
      simp only [Option.map_some, Option.some.injEq] at hn
      subst hn
      rw [(h i).next hp]
      simp only [Option.map_some, hbe]

end EraseGlue

/-! ## 6. `SiteMachine.loop2` (Two-Level Sub-Role Dispatch with `.leave` Hand-Back)

A dispatcher `P` selects roles `R i` at `exit`; a role `R i` selects sub-roles `S i j` at
`sexit i`; a sub-role state may `.leave` back to a state of its role (`leave i j`), and a role
state may return to the dispatcher (`back i`). The machine is two nested `loop`s, so its
soundness (`loop2_sound`) follows from per-level hand-offs. A role state that selects a sub-role
is entered as the sub-role (sub-dispatch takes precedence over a return at the same state). -/

/-- What a sub-role state does: `.stay` in the sub-role, or `.leave` to a state of its role. -/
inductive SubExit (α : Type) where
  | stay
  | leave (a : α)

/-- The role state a sub-role state leaves to, if any. -/
def SubExit.toOption {α : Type} : SubExit α → Option α
  | .stay => none
  | .leave a => some a

@[simp] theorem SubExit.toOption_stay {α : Type} : (SubExit.stay : SubExit α).toOption = none :=
  rfl

@[simp] theorem SubExit.toOption_leave {α : Type} (a : α) : (SubExit.leave a).toOption = some a :=
  rfl

/-- The return of an inner (role ⊕ sub-role) state to the dispatcher: only role states return. -/
def roleBack {X Y Z : Type} (b : X → Option Z) : X ⊕ Y → Option Z
  | .inl d => b d
  | .inr _ => none

/-- The role level of `loop2`: role `R i` with its sub-roles `S i j`. -/
@[reducible] def subLoop {ι : Type} (R : ι → SiteMachine mode K A L g) {κ : ι → Type}
    (S : (i : ι) → κ i → SiteMachine mode K A L g) (sexit : (i : ι) → (R i).D → Option (κ i))
    (leave : (i : ι) → (j : κ i) → (S i j).D → SubExit (R i).D) (i : ι) :
    SiteMachine mode K A L g :=
  loop (R i) (S i) (sexit i) (fun j s => (leave i j s).toOption)

/-- **Two-level dispatch**: dispatcher `P`, roles `R i`, sub-roles `S i j`, `.leave` hand-back
from sub-roles to roles and returns from roles to `P`. -/
@[reducible] def loop2 (P : SiteMachine mode K A L g) {ι : Type}
    (R : ι → SiteMachine mode K A L g) (exit : P.D → Option ι) {κ : ι → Type}
    (S : (i : ι) → κ i → SiteMachine mode K A L g) (sexit : (i : ι) → (R i).D → Option (κ i))
    (leave : (i : ι) → (j : κ i) → (S i j).D → SubExit (R i).D)
    (back : (i : ι) → (R i).D → Option P.D) : SiteMachine mode K A L g :=
  loop P (subLoop R S sexit leave) exit (fun i => roleBack (back i))

section Loop2

variable {P : SiteMachine mode K A L g} {ι : Type} {R : ι → SiteMachine mode K A L g}
  {exit : P.D → Option ι} {κ : ι → Type} {S : (i : ι) → κ i → SiteMachine mode K A L g}
  {sexit : (i : ι) → (R i).D → Option (κ i)}
  {leave : (i : ι) → (j : κ i) → (S i j).D → SubExit (R i).D}
  {back : (i : ι) → (R i).D → Option P.D}

/-- Hand-off at `.leave`: a concrete state of a leaving sub-role state is a concrete state of the
role state it leaves to. -/
def Leave (R : ι → SiteMachine mode K A L g) (S : (i : ι) → κ i → SiteMachine mode K A L g)
    (leave : (i : ι) → (j : κ i) → (S i j).D → SubExit (R i).D) : Prop :=
  ∀ i j s r t, leave i j s = .leave r → (S i j).AtD s t → (S i j).inv s →
    (R i).AtD r t ∧ (R i).inv r

theorem loop2_handoff (hglue : Handoff P R exit) (hglue2 : ∀ i, Handoff (R i) (S i) (sexit i))
    (hinit2 : ∀ i j, leave i j (S i j).init = .stay) :
    Handoff P (subLoop R S sexit leave) exit := by
  intro d i t hx ha hi
  obtain ⟨h1, h2⟩ := hglue d i t hx ha hi
  have := atD_enter_loop (P := R i) (R := S i) (exit := sexit i)
    (back := fun j s => (leave i j s).toOption) (hglue2 i)
    (fun j => by simp only [hinit2 i j, SubExit.toOption_stay]) h1 h2
  exact ⟨this.1, this.2⟩

theorem loop2_back (hback : Back P R back) :
    Back P (subLoop R S sexit leave) (fun i => roleBack (back i)) := by
  intro i x p t hb ha hi
  cases x with
  | inl d => exact hback i d p t hb ha hi.1
  | inr s => cases hb

theorem loop2_init (hinit : ∀ i, back i (R i).init = none) (i : ι) :
    roleBack (back i) (subLoop R S sexit leave i).init = none := by
  show roleBack (back i) (enter (R i) (S i) (sexit i) (R i).init) = none
  cases hx : sexit i (R i).init with
  | none => rw [enter_none hx]; exact hinit i
  | some j => rw [enter_some hx]; rfl

theorem loop2_leave (hleave : Leave R S leave) (i : ι) :
    Back (R i) (S i) (fun j s => (leave i j s).toOption) := by
  intro j s r t hb ha hi
  change (leave i j s).toOption = some r at hb
  cases hl : leave i j s with
  | stay => rw [hl] at hb; cases hb
  | leave r' =>
    rw [hl, SubExit.toOption_leave] at hb
    cases hb
    exact hleave i j s _ t hl ha hi

/-- Step obligations of the two-level machine. -/
theorem loop2_steps (hP : ∀ d, exit d = none → P.StepAt d)
    (hR : ∀ i d, sexit i d = none → back i d = none → (R i).StepAt d)
    (hS : ∀ i j s, leave i j s = .stay → (S i j).StepAt s)
    (hglue : Handoff P R exit) (hglue2 : ∀ i, Handoff (R i) (S i) (sexit i))
    (hback : Back P R back) (hleave : Leave R S leave)
    (hinit : ∀ i, back i (R i).init = none) (hinit2 : ∀ i j, leave i j (S i j).init = .stay) :
    ∀ d, (loop2 P R exit S sexit leave back).StepAt d := by
  have hinit2' : ∀ i j, (leave i j (S i j).init).toOption = none := fun i j => by
    simp only [hinit2 i j, SubExit.toOption_stay]
  intro d
  cases d with
  | inl d =>
    exact loop_stepAt_inl (back := fun i => roleBack (back i)) (hP d)
      (loop2_handoff hglue hglue2 hinit2) (loop2_init hinit)
  | inr x =>
    obtain ⟨i, x⟩ := x
    refine loop_stepAt_inr (back := fun i => roleBack (back i)) (fun hb => ?_)
      (loop2_handoff hglue hglue2 hinit2)
      (loop2_back hback) (loop2_init hinit)
    cases x with
    | inl d => exact loop_stepAt_inl (fun hx => hR i d hx hb) (hglue2 i) (hinit2' i)
    | inr y =>
      obtain ⟨j, s⟩ := y
      refine loop_stepAt_inr (fun hl => hS i j s ?_) (hglue2 i) (loop2_leave hleave i)
        (hinit2' i)
      cases h : leave i j s with
      | stay => rfl
      | leave r => rw [h] at hl; cases hl

/-- **Soundness of the two-level machine** (uniform for `.inline` and `.deferred`). -/
theorem loop2_sound
    (hstart : ∃ t, Relation.ReflTransGen (Tau K A L g) {} t ∧ P.Good (some P.init) t)
    (hP : ∀ d, exit d = none → P.StepAt d)
    (hR : ∀ i d, sexit i d = none → back i d = none → (R i).StepAt d)
    (hS : ∀ i j s, leave i j s = .stay → (S i j).StepAt s)
    (hglue : Handoff P R exit) (hglue2 : ∀ i, Handoff (R i) (S i) (sexit i))
    (hback : Back P R back) (hleave : Leave R S leave)
    (hinit : ∀ i, back i (R i).init = none) (hinit2 : ∀ i j, leave i j (S i j).init = .stay) :
    (loop2 P R exit S sexit leave back).Sound where
  start := by
    obtain ⟨t, hl, hg⟩ := hstart
    exact ⟨t, hl, good_enter_loop (loop2_handoff hglue hglue2 hinit2) (loop2_init hinit) hg⟩
  steps := loop2_steps hP hR hS hglue hglue2 hback hleave hinit hinit2

end Loop2

end SiteMachine

/-! ## 7. `PTX.V5.Glue` Convenience Aliases -/

namespace Glue

abbrev branch := @SiteMachine.branch
abbrev branch_steps := @SiteMachine.branch_steps
abbrev branch_sound := @SiteMachine.branch_sound
abbrev sub := @SiteMachine.withFrame
abbrev SubLens := @SiteMachine.SubLens
abbrev sub_stepAt := @SiteMachine.sub_stepAt
abbrev sub_sound := @SiteMachine.sub_sound
abbrev loop := @SiteMachine.loop
abbrev loop_steps := @SiteMachine.loop_steps
abbrev loop_sound := @SiteMachine.loop_sound
abbrev refine := @SiteMachine.refine
abbrev refine_stepAt := @SiteMachine.refine_stepAt
abbrev refine_sound := @SiteMachine.refine_sound
abbrev loop2 := @SiteMachine.loop2
abbrev loop2_steps := @SiteMachine.loop2_steps
abbrev loop2_sound := @SiteMachine.loop2_sound

end Glue

end

end PTX.V5

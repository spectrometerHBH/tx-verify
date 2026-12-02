-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Sound
public import Kernels.TmlFa4Fwd.Proof.Iface.Thread
import Kernels.TmlFa4Fwd.Proof.Ref.StartupV5
import Lemmas.V5.Domain.Ops

public section

/-! # Lifting the thread machine to traces (`Ref/Trace.lean`)

The API through which the thread-layer files (`Ref/Trace*.lean`, `Ref/Values*.lean`, `Ref/Time*`,
`Ref/Next*`, `Ref/Local`, `Ref/Bound`) read facts of a thread's events off the thread machines
`Thread.code` (value) and `Thread.ctl` (control) of `Ref/Machine.lean`.

Both machines are `SiteMachine.branch (Startup.code p L g) R (exit L g)` for a role family `R`
(`role p L g`, `roleCtl p L g`). Section 1 states the structural facts for any such branch:

* `step_of`: the state after an event is the machine's successor of the state before it;
* `inl_le`, `inr_entry`: the startup states form a prefix of the trace; a role state was entered
  from a startup state at one event (`entry`) and every state since is a state of that role;
* `lift`: **ledger induction along a role**: a property of a role state and the event index that
  holds at the role's entry and is preserved by the role machine's steps holds at every role state;
* `step_role`: the role machine's successor along an event.

Section 2 instantiates the soundness of `Ref/Sound.lean`:

* `fires` / `fires_code`: an event at a followed role state is its site instruction's event
  (`V5.Frame.fired_site`), from which the role's `shape` theorem gives its kind;
* `start_ev`: an event at a startup state has the startup's event shape (`Startup.Ev`);
* `ctl_of_code`: a followed value state erases to the control state (`Sound.erases`).

Section 3 proves the **startup words** (`startWords`): every followed startup state past the
shuffles holds the CTA's shared base in `x1` and the thread's warp index in `x3`. The words are
broadcast from lane 0 by `shfl.sync.idx` (`V5.Domain.nth_shfl_value`); no lane can have exited
before the startup's three shuffles. Hence **no thread ever enters a stub** (`no_stub`,
`no_stub_code`): a followed role state is in the role of the thread's warp.

Section 4: `role_at`, the entry point for a fact about an event of a role: under tracking
(`V5.Frame.Tracked`), an event that is not undefined behaviour is at a startup state or at a
state of the role of its warp; `posOf`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section

/-! ## 1. Structure of a branch of the startup -/

section Branch

variable {p : Params} {L : Launch} {X : Execution}
  {R : (g : Nat) → Role → SiteMachine .deferred kernel Assumptions.all L g}

/-- The branch of the startup into the role family `R`. -/
abbrev Br (p : Params) (L : Launch)
    (R : (g : Nat) → Role → SiteMachine .deferred kernel Assumptions.all L g) (g : Nat) :
    SiteMachine .deferred kernel Assumptions.all L g :=
  SiteMachine.branch (Startup.code p L g) (R g) (exit L g)

/-- The first state of every thread is the startup's first state. -/
theorem stateAt_zero_br (g : Nat) :
    Frame.stateAt (Br p L R) X g 0 = some (some (.inl (Startup.code p L g).init)) := by
  rw [Frame.stateAt_zero]
  rfl

/-- **The state after an event**: a followed state after position `k` is the successor of a
followed state at `k` along the thread's event `k`, or the trace has ended. -/
theorem step_of {C : (g : Nat) → SiteMachine .deferred kernel Assumptions.all L g} {g k : Nat}
    {d' : (C g).D} (h : Frame.stateAt C X g (k + 1) = some (some d')) :
    ((X.tr g).length ≤ k ∧ Frame.stateAt C X g k = some (some d')) ∨
      ∃ d e, Frame.stateAt C X g k = some (some d) ∧ X.get (g, k) = some e ∧
        (C g).next d e = some (some d') := by
  by_cases hk : k < (X.tr g).length
  · obtain ⟨e, he⟩ : ∃ e, (X.tr g)[k]? = some e := ⟨_, List.getElem?_eq_getElem hk⟩
    rw [Frame.stateAt_succ he] at h
    rcases hs : Frame.stateAt C X g k with _ | _ | d
    · rw [hs] at h; cases h
    · rw [hs] at h; cases h
    · rw [hs] at h
      exact .inr ⟨d, e, rfl, he, h⟩
  · refine .inl ⟨by omega, ?_⟩
    rw [Frame.stateAt_of_le (by omega)] at h ⊢
    exact h

/-- The branch's successor of a role state. -/
theorem br_next_inr {g : Nat} {i : Role} {d : (R g i).D} {e : Event} {o} :
    (Br p L R g).next (.inr ⟨i, d⟩) e = o ↔
      ((R g i).next d e).map (Option.map fun d' => .inr ⟨i, d'⟩) = o := Iff.rfl

/-- The branch's successor of a startup state. -/
theorem br_next_inl {g : Nat} {s : Startup.D} {e : Event} {o} :
    (Br p L R g).next (.inl s) e = o ↔
      ((Startup.code p L g).next s e).map
        (Option.map (SiteMachine.enter (Startup.code p L g) (R g) (exit L g))) = o := Iff.rfl

/-- A role state's successor is a state of the same role. -/
theorem br_next_inr_some {g : Nat} {i j : Role} {d : (R g i).D} {e : Event}
    {d' : (R g j).D} (h : (Br p L R g).next (.inr ⟨i, d⟩) e = some (some (.inr ⟨j, d'⟩))) :
    ∃ hij : i = j, (R g i).next d e = some (some (hij ▸ d')) := by
  rw [br_next_inr] at h
  rcases hn : (R g i).next d e with _ | _ | d0
  · rw [hn] at h; cases h
  · rw [hn] at h; cases h
  · rw [hn] at h
    simp only [Option.map_some, Option.some.injEq, Sum.inr.injEq] at h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp h
    cases h
    exact ⟨rfl, rfl⟩

/-- A role state's successor is never a startup state. -/
theorem br_next_inr_inl {g : Nat} {i : Role} {d : (R g i).D} {e : Event} {s : Startup.D}
    (h : (Br p L R g).next (.inr ⟨i, d⟩) e = some (some (.inl s))) : False := by
  rw [br_next_inr] at h
  rcases hn : (R g i).next d e with _ | _ | d0
  · rw [hn] at h; cases h
  · rw [hn] at h; cases h
  · rw [hn] at h; cases h

/-- A startup state's successor into a role is the role's first state, entered at an exit. -/
theorem br_next_inl_inr {g : Nat} {s : Startup.D} {e : Event} {i : Role} {d : (R g i).D}
    (h : (Br p L R g).next (.inl s) e = some (some (.inr ⟨i, d⟩))) :
    ∃ s', (Startup.code p L g).next s e = some (some s') ∧ exit L g s' = some i ∧
      HEq d (R g i).init := by
  rw [br_next_inl] at h
  rcases hn : (Startup.code p L g).next s e with _ | _ | s'
  · rw [hn] at h; cases h
  · rw [hn] at h; cases h
  · rw [hn] at h
    simp only [Option.map_some, Option.some.injEq] at h
    unfold SiteMachine.enter at h
    split at h
    · next i' hx =>
      simp only [Sum.inr.injEq] at h
      obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp h
      exact ⟨s', rfl, hx, h.symm⟩
    · cases h

/-- **The startup states form a prefix**: before a startup state every state is a startup
state. -/
theorem inl_le {g k j : Nat} {s : Startup.D}
    (h : Frame.stateAt (Br p L R) X g k = some (some (.inl s))) (hj : j ≤ k) :
    ∃ s', Frame.stateAt (Br p L R) X g j = some (some (.inl s')) := by
  induction k generalizing s with
  | zero => obtain rfl : j = 0 := by omega
            exact ⟨s, h⟩
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · exact ⟨s, h⟩
    rcases step_of h with ⟨-, h'⟩ | ⟨d, e, hd, -, hn⟩
    · exact ih h' (by omega)
    · cases d with
      | inl s0 => exact ih hd (by omega)
      | inr a =>
        obtain ⟨i, d⟩ := a
        exact (br_next_inr_inl hn).elim

/-- **The entry of a role**: a role state was entered from a startup state `s` at an event `k0`
into the role's first state, and every state since is a state of the same role. -/
theorem inr_entry {g k : Nat} {i : Role} {d : (R g i).D}
    (h : Frame.stateAt (Br p L R) X g k = some (some (.inr ⟨i, d⟩))) :
    ∃ k0 < k, ∃ s e, Frame.stateAt (Br p L R) X g k0 = some (some (.inl s)) ∧
      X.get (g, k0) = some e ∧
      Frame.stateAt (Br p L R) X g (k0 + 1) = some (some (.inr ⟨i, (R g i).init⟩)) ∧
      ∀ j, k0 < j → j ≤ k → ∃ d', Frame.stateAt (Br p L R) X g j = some (some (.inr ⟨i, d'⟩)) := by
  induction k generalizing d with
  | zero =>
    rw [stateAt_zero_br] at h
    simp at h
  | succ k ih =>
    rcases step_of h with ⟨-, h'⟩ | ⟨σ, e, hσ, he, hn⟩
    · obtain ⟨k0, hk0, s, e, h1, h2, h3, h4⟩ := ih h'
      refine ⟨k0, by omega, s, e, h1, h2, h3, fun j hj hjk => ?_⟩
      rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
      · exact ⟨d, h⟩
      · exact h4 j hj (by omega)
    · cases σ with
      | inl s =>
        obtain ⟨s', -, -, hd⟩ := br_next_inl_inr hn
        cases hd
        refine ⟨k, by omega, s, e, hσ, he, h, fun j hj hjk => ?_⟩
        obtain rfl : j = k + 1 := by omega
        exact ⟨_, h⟩
      | inr a =>
        obtain ⟨i0, d0⟩ := a
        obtain ⟨rfl, -⟩ := br_next_inr_some hn
        obtain ⟨k0, hk0, s, e', h1, h2, h3, h4⟩ := ih hσ
        refine ⟨k0, by omega, s, e', h1, h2, h3, fun j hj hjk => ?_⟩
        rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
        · exact ⟨d, h⟩
        · exact h4 j hj (by omega)

/-- **Ledger induction along a role.** A property `P` of a state of role `i` and the event index
that holds at the role's first state when the startup enters it after event `k`, and that the role
machine's steps preserve, holds at every role state of the trace. -/
theorem lift {g : Nat} {i : Role} (P : (R g i).D → Nat → Prop)
    (henter : ∀ k s e, Frame.stateAt (Br p L R) X g k = some (some (.inl s)) →
      X.get (g, k) = some e →
      Frame.stateAt (Br p L R) X g (k + 1) = some (some (.inr ⟨i, (R g i).init⟩)) →
      P (R g i).init (k + 1))
    (hstep : ∀ k d e d', Frame.stateAt (Br p L R) X g k = some (some (.inr ⟨i, d⟩)) →
      P d k → X.get (g, k) = some e → (R g i).next d e = some (some d') → P d' (k + 1)) :
    ∀ k d, k ≤ (X.tr g).length →
      Frame.stateAt (Br p L R) X g k = some (some (.inr ⟨i, d⟩)) → P d k := by
  intro k
  induction k with
  | zero =>
    intro d _ h
    rw [stateAt_zero_br] at h
    simp at h
  | succ k ih =>
    intro d hk h
    rcases step_of h with ⟨hl, -⟩ | ⟨σ, e, hσ, he, hn⟩
    · omega
    · cases σ with
      | inl s =>
        obtain ⟨s', -, -, hd⟩ := br_next_inl_inr hn
        cases hd
        exact henter k s e hσ he h
      | inr a =>
        obtain ⟨i0, d0⟩ := a
        obtain ⟨rfl, hn'⟩ := br_next_inr_some hn
        exact hstep k d0 e d hσ (ih d0 (by omega) hσ) he hn'

/-- The successor of a followed role state along the thread's event. -/
theorem step_role {g k : Nat} {i : Role} {d : (R g i).D} {e : Event}
    (hσ : Frame.stateAt (Br p L R) X g k = some (some (.inr ⟨i, d⟩)))
    (he : X.get (g, k) = some e) :
    Frame.stateAt (Br p L R) X g (k + 1) =
      ((R g i).next d e).map (Option.map fun d' => .inr ⟨i, d'⟩) := by
  rw [Frame.stateAt_succ he, hσ]
  rfl

end Branch

/-! ## 2. Events at followed states -/

section Fires

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The control machine of every launched thread is sound. -/
theorem ctlSound (hp : Pre p L m) : ∀ g < L.threads, (ctl p L g).Sound :=
  fun _ hg => ctl_sound hp hg

/-- The value machine of every launched thread is sound. -/
theorem codeSound (hp : Pre p L m) : ∀ g < L.threads, (code p L g).Sound :=
  fun _ hg => sound hp hg

/-- **An event at a followed role state of the control machine is its site instruction's
event.** The role's `shape` theorem turns this into the event's kind. -/
theorem fires (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    {e : Event} (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f) {i : Role}
    {d : (roleCtl p L g i).D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨i, d⟩))) :
    ∃ t ins o, (roleCtl p L g i).AtD d t ∧ (roleCtl p L g i).inv d ∧
      kernel.code[(roleCtl p L g i).pc d]? = some ins ∧
      Fires ((roleCtl p L g i).pc d) (eventTmpl Assumptions.all L g t ins.op) e o :=
  Frame.fired_site (ctlSound hp) hX he hσ (.inr fun pc f h => hub f (by rw [h]))

/-- **An event at a followed role state of the value machine is its site instruction's
event.** -/
theorem fires_code (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    {e : Event} (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f) {i : Role}
    {d : (role p L g i).D}
    (hσ : Frame.stateAt (code p L) X g k = some (some (.inr ⟨i, d⟩))) :
    ∃ t ins o, (role p L g i).AtD d t ∧ (role p L g i).inv d ∧
      kernel.code[(role p L g i).pc d]? = some ins ∧
      Fires ((role p L g i).pc d) (eventTmpl Assumptions.all L g t ins.op) e o :=
  Frame.fired_site (codeSound hp) hX he hσ (.inr fun pc f h => hub f (by rw [h]))

/-- An event at a followed startup state of a sound branch has the startup's event shape. -/
theorem start_ev_br {R : (g : Nat) → Role → SiteMachine .deferred kernel Assumptions.all L g}
    (hp : Pre p L m) (hC : ∀ g < L.threads, (Br p L R g).Sound)
    (hX : Consistent L kernel Assumptions.all m X) {g k : Nat} {e : Event}
    (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f) {s : Startup.D}
    (hσ : Frame.stateAt (Br p L R) X g k = some (some (.inl s))) : Startup.Ev L g s e := by
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ :=
    Frame.fired_site hC hX he hσ (.inr fun pc f h => hub f (by rw [h]))
  exact Startup.shape hp hat hc hf

/-- **An event at a followed startup state of the control machine has the startup's event
shape** (`Startup.Ev`). -/
theorem start_ev (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    {e : Event} (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f) {s : Startup.D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inl s))) : Startup.Ev L g s e :=
  start_ev_br hp (ctlSound hp) hX he hub hσ

/-- **A followed value state erases to the control state.** -/
theorem ctl_of_code {g k : Nat} {s : (code p L g).D}
    (hs : Frame.stateAt (code p L) X g k = some (some s)) :
    Frame.stateAt (ctl p L) X g k = some (some (erase p L g s)) :=
  Frame.stateAt_erase (C := ctl p L) (er := erase p L) (fun g => erases p L g) hs

/-- A followed role state of the value machine erases to a role state of the same role. -/
theorem ctl_of_code_inr {g k : Nat} {i : Role} {d : (role p L g i).D}
    (hs : Frame.stateAt (code p L) X g k = some (some (.inr ⟨i, d⟩))) :
    Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨i, roleErase p L g i d⟩)) :=
  ctl_of_code hs

end Fires

/-! ## 3. The startup words and the dispatch -/

section Words

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The operand of the startup's shuffle `j` in thread `h`: the shared base, the warp index as
the code computes it, and the warp index the first lane broadcast. -/
@[expose] def vOf (L : Launch) (h : Nat) : Nat → Value
  | 0 => b32 L.sharedBase
  | 1 => Startup.w32 (Startup.warpW L h)
  | _ => Startup.w32 (BitVec.ofNat 64 (warp L h))

/-- Thread `h`'s shuffle number `j` received `vOf L h j`. -/
@[expose] def RecvOk (X : Execution) (L : Launch) (h j : Nat) : Prop :=
  ∀ i pc md a b c recv ok, X.ShflK (h, i) j →
    X.get (h, i) = some ⟨pc, .shfl md a b c recv ok⟩ → recv = vOf L h j

private theorem pre_succ' {g k : Nat} {e : Event} (he : X.get (g, k) = some e) :
    (X.tr g).take (k + 1) = (X.tr g).take k ++ [e] := by
  rw [List.take_add_one]
  have he' : (X.tr g)[k]? = some e := he
  rw [he']
  rfl

theorem shfl_count_succ {g k : Nat} {pc : Nat} {md : ShflMode} {a : Value} {b c : Nat}
    {r : Value} {o : Bool} (he : X.get (g, k) = some ⟨pc, .shfl md a b c r o⟩) :
    ((X.tr g).take (k + 1)).countP Execution.isShfl =
      ((X.tr g).take k).countP Execution.isShfl + 1 := by
  rw [pre_succ' he, List.countP_append]
  simp [Execution.isShfl]

theorem not_last {g k : Nat} {e : Event} (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g, k) = some e) (hk : k + 1 < (X.tr g).length) : ∀ f, e.kind ≠ .ub f := by
  intro f hf
  obtain ⟨o, hr⟩ := hX.thr g (Frame.lt_of_get hX he)
  have := run_end_last hr he (.inl ⟨f, hf⟩)
  omega

theorem get_of_lt {g k : Nat} (hk : k < (X.tr g).length) : ∃ e, X.get (g, k) = some e :=
  ⟨_, List.getElem?_eq_getElem hk⟩

private theorem warpW_warp (hp : Pre p L m) (g : Nat) :
    Startup.warpW L g = BitVec.ofNat 64 (warp L g) :=
  Startup.warpW_eq hp g

/-- The startup's first state. -/
private theorem init_site (g : Nat) : (Startup.code p L g).init = ⟨.sh 0, 0, 0, 0⟩ := rfl

/-- The startup steps through its three shuffles. -/
private theorem sh0_next {L : Launch} {g : Nat} {s : Startup.D} (hs : s.site = .sh 0) {e : Event}
    {md : ShflMode} {a : Value} {b c : Nat} {ok : Bool}
    (hk : e.kind = .shfl md a b c (b32 L.sharedBase) ok) :
    Startup.succ L g s e =
      some (some { s with site := .sh 1, x1 := BitVec.ofNat 64 L.sharedBase }) := by
  unfold Startup.succ
  rw [hs, hk]
  rfl

private theorem sh1_next {L : Launch} {g : Nat} {s : Startup.D} (hs : s.site = .sh 1) {e : Event}
    {md : ShflMode} {a : Value} {b c : Nat} {ok : Bool} {x : BitVec 64}
    (hk : e.kind = .shfl md a b c (Startup.w32 x) ok) :
    Startup.succ L g s e = some (some { s with site := .sh 2, x2 := x }) := by
  unfold Startup.succ
  rw [hs, hk]
  rfl

private theorem sh2_next {L : Launch} {g : Nat} {s : Startup.D} (hs : s.site = .sh 2) {e : Event}
    {md : ShflMode} {a : Value} {b c : Nat} {ok : Bool} {x : BitVec 64}
    (hk : e.kind = .shfl md a b c (Startup.w32 x) ok) :
    Startup.succ L g s e = some (some
      (if scmpi .ne .b x 0 then { s with site := .fence, x3 := x }
        else { s with site := .elect 0, x3 := x })) := by
  unfold Startup.succ
  rw [hs, hk]
  rfl

/-- A startup state at a shuffle site does not leave the startup. -/
private theorem exit_sh {g : Nat} {s : Startup.D} {j : Fin 3} (hs : s.site = .sh j) :
    exit L g s = none := by
  unfold exit; rw [hs]

/-- The branch's successor of a startup state that does not leave the startup. -/
private theorem br_inl_step
    {R : (g : Nat) → Role → SiteMachine .deferred kernel Assumptions.all L g} {g : Nat}
    {s s' : Startup.D} {e : Event}
    (hn : (Startup.code p L g).next s e = some (some s')) (hx : exit L g s' = none) :
    (Br p L R g).next (.inl s) e = some (some (.inl s')) := by
  rw [br_next_inl, hn]
  simp only [Option.map_some]
  rw [SiteMachine.enter_none (P := Startup.code p L g) (R := R g) hx]

/-- The events of the startup's shuffle prefix of a launched thread, given the values its
earlier shuffles received. -/
private theorem shPrefix (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {h : Nat} :
    ∀ i (hi : i < 3), i < (X.tr h).length → (∀ j < i, RecvOk X L h j) →
      ∃ s : Startup.D, Frame.stateAt (ctl p L) X h i = some (some (.inl s)) ∧
        s.site = .sh ⟨i, hi⟩ ∧ (1 ≤ i → s.x1 = BitVec.ofNat 64 L.sharedBase) ∧
        (i = 2 → s.x2 = BitVec.ofNat 64 (warp L h)) ∧
        ((X.tr h).take i).countP Execution.isShfl = i ∧
        ∀ e, X.get (h, i) = some e → (∀ f, e.kind ≠ .ub f) →
          ∃ recv ok, e.kind = .shfl .idx (vOf L h i) 0 31 recv ok := by
  have hev : ∀ (i : Nat) (hi : i < 3) (s : Startup.D),
      Frame.stateAt (ctl p L) X h i = some (some (.inl s)) → s.site = .sh ⟨i, hi⟩ →
      (i = 2 → s.x2 = BitVec.ofNat 64 (warp L h)) →
      ∀ e, X.get (h, i) = some e → (∀ f, e.kind ≠ .ub f) →
        ∃ recv ok, e.kind = .shfl .idx (vOf L h i) 0 31 recv ok := by
    intro i hi s hσ hs hx2 e he hub
    have hE := start_ev hp hX he hub hσ
    unfold Startup.Ev at hE
    rw [hs] at hE
    obtain _ | _ | _ | i := i
    · exact hE
    · simp only [vOf]; rw [warpW_warp hp] at hE ⊢; exact hE
    · simp only [vOf]; rw [← hx2 rfl]; exact hE
    · omega
  intro i
  induction i with
  | zero =>
    intro hi _ _
    have h0 : Frame.stateAt (ctl p L) X h 0 = some (some (.inl ⟨.sh 0, 0, 0, 0⟩)) :=
      stateAt_zero_br (R := roleCtl p L) h
    exact ⟨_, h0, rfl, fun h => absurd h (by decide), fun h => absurd h (by decide), by simp,
      hev 0 hi _ h0 rfl fun h => absurd h (by decide)⟩
  | succ i ih =>
    intro hi hlen hR
    obtain ⟨s, hσ, hs, hx1, hx2, hc, hE⟩ := ih (by omega) (by omega) fun j hj => hR j (by omega)
    obtain ⟨e, he⟩ := get_of_lt (X := X) (g := h) (k := i) (by omega)
    obtain ⟨recv, ok, hk⟩ := hE e he (not_last hX he hlen)
    obtain ⟨pc, kd⟩ := e
    simp only at hk
    subst hk
    have hK : X.ShflK (h, i) i := ⟨⟨_, _, _, _, _, _, _, he⟩, hc⟩
    have hrecv := hR i (by omega) i pc _ _ _ _ recv ok hK he
    subst hrecv
    have hc' := shfl_count_succ he
    obtain _ | i := i
    · have hn := sh0_next (L := L) (g := h) hs
        (e := ⟨pc, .shfl .idx (vOf L h 0) 0 31 (vOf L h 0) ok⟩) rfl
      have hσ' : Frame.stateAt (ctl p L) X h 1 = some (some (.inl
          { s with site := .sh 1, x1 := BitVec.ofNat 64 L.sharedBase })) := by
        rw [Frame.stateAt_succ he, hσ]
        exact br_inl_step hn (exit_sh rfl)
      exact ⟨_, hσ', rfl, fun _ => rfl, fun h => absurd h (by decide), by omega,
        hev 1 hi _ hσ' rfl fun h => absurd h (by decide)⟩
    obtain _ | i := i
    · have hn := sh1_next (L := L) (g := h) hs (x := Startup.warpW L h)
        (e := ⟨pc, .shfl .idx (vOf L h 1) 0 31 (vOf L h 1) ok⟩) rfl
      have hσ' : Frame.stateAt (ctl p L) X h 2 = some (some (.inl
          { s with site := .sh 2, x2 := Startup.warpW L h })) := by
        rw [Frame.stateAt_succ he, hσ]
        exact br_inl_step hn (exit_sh rfl)
      refine ⟨_, hσ', rfl, fun _ => hx1 (by omega), fun _ => warpW_warp hp h, by omega,
        hev 2 hi _ hσ' rfl fun _ => warpW_warp hp h⟩
    · omega

/-- **Every launched thread's startup shuffles receive the broadcast words.** -/
theorem recvOk (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) :
    ∀ n < 3, ∀ h < L.threads, RecvOk X L h n := by
  have hpos : 0 < L.block := by rw [hp.block]; decide
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  -- the `n`-th shuffle of every launched thread is the startup's shuffle `n`
  have nth : ∀ h < L.threads, ∀ i pc md a b c r o, X.ShflK (h, i) n →
      X.get (h, i) = some ⟨pc, .shfl md a b c r o⟩ →
      i = n ∧ md = .idx ∧ a = vOf L h n ∧ b = 0 ∧ c = 31 := by
    intro h hh i pc md a b c r o hK he
    have hlen : i < (X.tr h).length := (List.getElem?_eq_some_iff.mp he).1
    have hR : ∀ j < n, RecvOk X L h j := fun j hj => ih j hj (by omega) h hh
    rcases Nat.lt_trichotomy i n with hlt | rfl | hgt
    · obtain ⟨-, -, -, -, -, hc, -⟩ := shPrefix hp hX i (by omega) hlen
        fun j hj => hR j (by omega)
      have := hK.2; simp only at this; omega
    · obtain ⟨-, -, -, -, -, -, hE⟩ := shPrefix hp hX i hn hlen hR
      obtain ⟨recv, ok, hk⟩ := hE _ he (fun f h => by cases h)
      simp only [Kind.shfl.injEq] at hk
      exact ⟨rfl, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1⟩
    · obtain ⟨-, -, -, -, -, hc, hE⟩ := shPrefix hp hX n hn (by omega) hR
      obtain ⟨e, he'⟩ := get_of_lt (X := X) (g := h) (k := n) (by omega)
      obtain ⟨recv, ok, hk⟩ := hE e he' (not_last hX he' (by omega))
      obtain ⟨pc', kd⟩ := e
      simp only at hk
      subst hk
      have h1 := shfl_count_succ he'
      have h2 := PTX.V5.Core.countP_take_mono Execution.isShfl (X.tr h)
        (show n + 1 ≤ i by omega)
      have h3 := hK.2; simp only at h3
      omega
  have hexit : ∀ h < L.threads, ¬ ShflExited X h n := by
    rintro h hh ⟨k, pc, he, hc⟩
    have hlen : k < (X.tr h).length := (List.getElem?_eq_some_iff.mp he).1
    have hR : ∀ j < n, RecvOk X L h j := fun j hj => ih j hj (by omega) h hh
    by_cases hkn : k ≤ n
    · obtain ⟨-, -, -, -, -, -, hE⟩ := shPrefix hp hX k (by omega) hlen
        fun j hj => hR j (by omega)
      obtain ⟨recv, ok, hk⟩ := hE _ he (fun f h => by cases h)
      cases hk
    · obtain ⟨-, -, -, -, -, hc', hE⟩ := shPrefix hp hX n hn (by omega) hR
      obtain ⟨e, he'⟩ := get_of_lt (X := X) (g := h) (k := n) (by omega)
      obtain ⟨recv, ok, hk⟩ := hE e he' (not_last hX he' (by omega))
      obtain ⟨pc', kd⟩ := e
      simp only at hk
      subst hk
      have h1 := shfl_count_succ he'
      have h2 := PTX.V5.Core.countP_take_mono Execution.isShfl (X.tr h)
        (show n + 1 ≤ k by omega)
      omega
  have hv : ∀ g h, SameWarp L g h → vOf L h n = vOf L g n := by
    intro g h hw
    have hw' : warp L h = warp L g := hw.2.symm
    obtain _ | _ | _ | n := n
    · rfl
    · simp only [vOf]; rw [warpW_warp hp, warpW_warp hp, hw']
    · simp only [vOf]; rw [hw']
    · omega
  intro g hg i pc md a b c recv ok hK he
  obtain ⟨-, rfl, rfl, rfl, rfl⟩ := nth g hg i pc md a b c recv ok hK he
  exact (V5.Domain.nth_shfl_value hX hpos (v := fun h => vOf L h n)
    (fun h hh i pc md a b c r o hK he => (nth h hh i pc md a b c r o hK he).2.2.1) hv hexit hg
    he hK).1


/-- A shuffle site. -/
private def isSh : Startup.Site → Bool
  | .sh _ => true
  | _ => false

/-- A dispatch site. -/
private def isEnter : Startup.Site → Bool
  | .enter _ => true
  | _ => false

private theorem isSh_false {s : Startup.Site} (h : isSh s = false) (j : Fin 3) : s ≠ .sh j := by
  rintro rfl; cases h

/-- **The startup words of a startup state** of thread `g` before its event `k`: the shared base
after the first shuffle, the warp index after the third, and the shuffle count at each shuffle
site. -/
@[expose] def Words (L : Launch) (X : Execution) (g k : Nat) (s : Startup.D) : Prop :=
  (s.site ≠ .sh 0 → s.x1 = BitVec.ofNat 64 L.sharedBase) ∧
  (s.site = .sh 2 → s.x2 = BitVec.ofNat 64 (warp L g)) ∧
  ((∀ j, s.site ≠ .sh j) → s.x3 = BitVec.ofNat 64 (warp L g)) ∧
  (∀ j : Fin 3, s.site = .sh j → ((X.tr g).take k).countP Execution.isShfl = j.val)

private theorem site_tables : (∀ j : Fin 16, isSh (Startup.nonzeroSite j) = false ∧
      isEnter (Startup.nonzeroSite j) = false ∧ isSh (Startup.afterSite j) = false ∧
      isEnter (Startup.afterSite j) = false ∧ isSh (Startup.firstInit j) = false ∧
      isEnter (Startup.firstInit j) = false) ∧
    ∀ n : Fin 34, isSh (Startup.initSucc n) = false ∧ isEnter (Startup.initSucc n) = false := by
  decide

private theorem afterBlock_words (s : Startup.D) (j : Fin 16) :
    (Startup.afterBlock s j).x1 = s.x1 ∧ (Startup.afterBlock s j).x3 = s.x3 ∧
      isSh (Startup.afterBlock s j).site = false ∧
      isEnter (Startup.afterBlock s j).site = false := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := site_tables.1 j
  unfold Startup.afterBlock
  split_ifs
  · exact ⟨rfl, rfl, h1, h2⟩
  · exact ⟨rfl, rfl, h3, h4⟩

private theorem enterOf_site_enter (s : Startup.D) : isSh (Startup.enterOf s).site = false := by
  unfold Startup.enterOf; split_ifs <;> rfl

/-- A startup step from a site other than a shuffle keeps the words, does not reach a shuffle
site, and reaches a dispatch site only from barrier 0, by `enterOf`. -/
private theorem step_nonsh {L : Launch} {g : Nat} {s s' : Startup.D} {e : Event}
    (hs : isSh s.site = false) (hn : Startup.succ L g s e = some (some s')) :
    s'.x1 = s.x1 ∧ s'.x3 = s.x3 ∧ isSh s'.site = false ∧
      ((s.site = .bar ∧ s' = Startup.enterOf s) ∨ isEnter s'.site = false) := by
  unfold Startup.succ at hn
  rcases s with ⟨site, x1, x2, x3⟩
  cases site with
  | sh j => cases hs
  | elect j =>
    simp only at hn
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      split_ifs
      · obtain ⟨-, -, -, -, h5, h6⟩ := site_tables.1 j
        exact ⟨rfl, rfl, h5, .inr h6⟩
      · obtain ⟨h1, h3, h4, h5⟩ := afterBlock_words ⟨.elect j, x1, x2, x3⟩ j
        exact ⟨h1, h3, h4, .inr h5⟩
    · cases hn
  | init n =>
    simp only at hn
    split at hn
    · next j hj =>
      simp only [Option.some.injEq] at hn
      subst hn
      obtain ⟨h1, h3, h4, h5⟩ := afterBlock_words ⟨.init n, x1, x2, x3⟩ j
      exact ⟨h1, h3, h4, .inr h5⟩
    · next s0 hs0 =>
      simp only [Option.some.injEq] at hn
      subst hn
      exact ⟨rfl, rfl, (site_tables.2 n).1, .inr (site_tables.2 n).2⟩
  | fence =>
    simp only [Option.some.injEq] at hn
    subst hn
    exact ⟨rfl, rfl, rfl, .inr rfl⟩
  | bar =>
    simp only [Option.some.injEq] at hn
    subst hn
    obtain ⟨h1, h3⟩ := enterOf_words ⟨.bar, x1, x2, x3⟩
    exact ⟨h1, h3, enterOf_site_enter _, .inl ⟨rfl, rfl⟩⟩
  | enter r => cases hn

/-- A startup step from a shuffle site is along a shuffle and does not reach a dispatch site. -/
private theorem step_sh {L : Launch} {g : Nat} {s s' : Startup.D} {e : Event} {j : Fin 3}
    (hs : s.site = .sh j) (hn : Startup.succ L g s e = some (some s')) :
    (∃ md a b c v ok, e.kind = .shfl md a b c v ok) ∧ isEnter s'.site = false := by
  unfold Startup.succ at hn
  rw [hs] at hn
  simp only at hn
  split at hn
  · next md a b c v ok hk =>
    refine ⟨⟨md, a, b, c, v, ok, hk⟩, ?_⟩
    unfold Startup.word32 at hn
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      fin_cases j
      · rfl
      · rfl
      · simp only; split_ifs <;> rfl
    · cases hn
  · cases hn

/-- **A branch step from a startup state to a startup state** is a startup step that does not
dispatch. -/
theorem br_next_inl_inl
    {R : (g : Nat) → Role → SiteMachine .deferred kernel Assumptions.all L g} {g : Nat}
    {s0 s : Startup.D} {e : Event}
    (h : (Br p L R g).next (.inl s0) e = some (some (.inl s))) :
    (Startup.code p L g).next s0 e = some (some s) ∧ exit L g s = none := by
  rw [br_next_inl] at h
  rcases hn : (Startup.code p L g).next s0 e with _ | _ | s'
  · rw [hn] at h; cases h
  · rw [hn] at h; cases h
  · rw [hn] at h
    simp only [Option.map_some, Option.some.injEq] at h
    unfold SiteMachine.enter at h
    split at h
    · cases h
    · next hx => cases h; exact ⟨rfl, hx⟩

/-- A followed startup state does not dispatch. -/
theorem inl_exit {R : (g : Nat) → Role → SiteMachine .deferred kernel Assumptions.all L g}
    {g : Nat} : ∀ {k : Nat} {s : Startup.D},
    Frame.stateAt (Br p L R) X g k = some (some (.inl s)) → exit L g s = none
  | 0, s, h => by
    rw [stateAt_zero_br] at h
    simp only [Option.some.injEq, Sum.inl.injEq] at h
    subst h; rfl
  | k + 1, s, h => by
    rcases step_of h with ⟨-, h'⟩ | ⟨σ, e, hσ, -, hn⟩
    · exact inl_exit h'
    · cases σ with
      | inl s0 => exact (br_next_inl_inl hn).2
      | inr a => exact (br_next_inr_inl (d := a.2) hn).elim

/-- **The startup words along the trace**: every followed startup state of a launched thread
holds the words of `Words`. -/
theorem words_br {R : (g : Nat) → Role → SiteMachine .deferred kernel Assumptions.all L g}
    (hp : Pre p L m) {g : Nat} (hR : ∀ j < 3, RecvOk X L g j) :
    ∀ k s, Frame.stateAt (Br p L R) X g k = some (some (.inl s)) → Words L X g k s := by
  intro k
  induction k with
  | zero =>
    intro s h
    rw [stateAt_zero_br] at h
    simp only [Option.some.injEq, Sum.inl.injEq] at h
    subst h
    unfold Words
    refine ⟨fun h => absurd rfl h, fun h => ?_, fun h => absurd rfl (h 0), fun j hj => ?_⟩
    · cases h
    · change Startup.Site.sh 0 = _ at hj
      cases hj
      simp
  | succ k ih =>
    intro s h
    rcases step_of h with ⟨hl, h'⟩ | ⟨σ, e, hσ, he, hn⟩
    · obtain ⟨h1, h2, h3, h4⟩ := ih s h'
      refine ⟨h1, h2, h3, fun j hj => ?_⟩
      rw [List.take_of_length_le (show (X.tr g).length ≤ k + 1 by omega),
        ← List.take_of_length_le hl]
      exact h4 j hj
    cases σ with
    | inr a =>
      obtain ⟨i, d⟩ := a
      exact (br_next_inr_inl hn).elim
    | inl s0 =>
    have hn' := (br_next_inl_inl hn).1
    obtain ⟨w1, w2, w3, w4⟩ := ih s0 hσ
    change Startup.succ L g s0 e = _ at hn'
    cases hsh : isSh s0.site with
    | false =>
      obtain ⟨h1, h3, h4, -⟩ := step_nonsh hsh hn'
      have hns := isSh_false hsh
      refine ⟨fun _ => h1.trans (w1 (hns 0)), fun h => absurd h (isSh_false h4 2),
        fun _ => h3.trans (w3 hns), fun j h => absurd h (isSh_false h4 j)⟩
    | true =>
    obtain ⟨site, x1, x2, x3⟩ := s0
    cases site with
    | sh j =>
      obtain ⟨⟨md, a, b, c, v, ok, hk⟩, -⟩ := step_sh (s := ⟨.sh j, x1, x2, x3⟩) rfl hn'
      obtain ⟨pc, kd⟩ := e
      simp only at hk
      subst hk
      have hcnt := w4 j rfl
      have hK : X.ShflK (g, k) j := ⟨⟨_, _, _, _, _, _, _, he⟩, hcnt⟩
      have hv := hR j j.isLt k pc md a b c v ok hK he
      subst hv
      have hc' := shfl_count_succ he
      rcases j with ⟨_ | _ | _ | j, hj⟩
      · have hn0 : Startup.succ L g ⟨.sh 0, x1, x2, x3⟩ ⟨pc, .shfl md a b c (vOf L g 0) ok⟩ = _ :=
          sh0_next rfl rfl
        have hs' := hn0.symm.trans hn'
        simp only [Option.some.injEq] at hs'
        subst hs'
        unfold Words
        refine ⟨fun _ => rfl, fun h => ?_, fun h => absurd rfl (h 1), fun j hj => ?_⟩
        · cases h
        · cases hj
          rw [hc', hcnt]; rfl
      · have hn1 : Startup.succ L g ⟨.sh 1, x1, x2, x3⟩ ⟨pc, .shfl md a b c (vOf L g 1) ok⟩ = _ :=
          sh1_next (x := Startup.warpW L g) rfl rfl
        have hs' := hn1.symm.trans hn'
        simp only [Option.some.injEq] at hs'
        subst hs'
        unfold Words
        refine ⟨fun _ => w1 (fun h => by cases h), fun _ => warpW_warp hp g,
          fun h => absurd rfl (h 2), fun j hj => ?_⟩
        cases hj
        rw [hc', hcnt]; rfl
      · have hn2 : Startup.succ L g ⟨.sh 2, x1, x2, x3⟩ ⟨pc, .shfl md a b c (vOf L g 2) ok⟩ = _ :=
          sh2_next (x := BitVec.ofNat 64 (warp L g)) rfl rfl
        have hs' := hn2.symm.trans hn'
        simp only [Option.some.injEq] at hs'
        have hx1 := w1 (fun h => by cases h)
        unfold Words
        split_ifs at hs' <;> subst hs' <;>
          refine ⟨fun _ => hx1, fun h => ?_, fun _ => rfl, fun j h => ?_⟩ <;> cases h
      · omega
    | _ => cases hsh

/-- A startup step into a dispatch site is the step of barrier 0, by `enterOf`. -/
private theorem dispatch_bar {L : Launch} {g : Nat} {s0 s' : Startup.D} {e : Event}
    (hn : Startup.succ L g s0 e = some (some s')) (hent : isEnter s'.site = true) :
    s0.site = .bar ∧ s' = Startup.enterOf s0 := by
  cases hsh : isSh s0.site with
  | true =>
    obtain ⟨site, x1, x2, x3⟩ := s0
    cases site with
    | sh j =>
      have := (step_sh (s := ⟨.sh j, x1, x2, x3⟩) rfl hn).2
      rw [hent] at this; cases this
    | _ => cases hsh
  | false =>
    rcases (step_nonsh hsh hn).2.2.2 with h | hne
    · exact h
    · rw [hent] at hne; cases hne

private theorem exit_enter {L : Launch} {g : Nat} {s : Startup.D} {i : Role}
    (hx : exit L g s = some i) : isEnter s.site = true := by
  unfold exit at hx
  split at hx
  · next r hr => rw [hr]; rfl
  · cases hx

/-- **A role state of a branch is in the role of the thread's warp**, given the values of the
startup's shuffles. -/
theorem no_stub_br {R : (g : Nat) → Role → SiteMachine .deferred kernel Assumptions.all L g}
    (hp : Pre p L m) {g : Nat} (hR : ∀ j < 3, RecvOk X L g j) {k : Nat} {i : Role}
    {d : (R g i).D} (h : Frame.stateAt (Br p L R) X g k = some (some (.inr ⟨i, d⟩))) :
    i = Role.ofWarp (warp L g) := by
  obtain ⟨k0, -, s0, e, h1, h2, h3, -⟩ := inr_entry h
  rw [Frame.stateAt_succ h2, h1] at h3
  obtain ⟨s', hn, hx, -⟩ := br_next_inl_inr h3
  change Startup.succ L g s0 e = _ at hn
  obtain ⟨hb, rfl⟩ := dispatch_bar hn (exit_enter hx)
  obtain ⟨w1, -, w3, -⟩ := words_br (R := R) hp hR k0 s0 h1
  have hns : ∀ j, s0.site ≠ .sh j := fun j h => by rw [hb] at h; cases h
  rw [exit_enterOf hp (w1 (hns 0)) (w3 hns)] at hx
  exact (Option.some.inj hx).symm

/-- **No thread enters a stub**: a followed role state of the control machine is in the role of
the thread's warp. -/
theorem no_stub (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    (hg : g < L.threads) {i : Role} {d : (roleCtl p L g i).D}
    (h : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨i, d⟩))) :
    i = Role.ofWarp (warp L g) :=
  no_stub_br (R := roleCtl p L) hp (fun j hj => recvOk hp hX j hj g hg) h

/-- **No thread enters a stub** (value machine). -/
theorem no_stub_code (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    (hg : g < L.threads) {i : Role} {d : (role p L g i).D}
    (h : Frame.stateAt (code p L) X g k = some (some (.inr ⟨i, d⟩))) :
    i = Role.ofWarp (warp L g) :=
  no_stub_br (R := role p L) hp (fun j hj => recvOk hp hX j hj g hg) h

/-- **The startup words of the control machine.** -/
theorem words (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    (hg : g < L.threads) {s : Startup.D}
    (h : Frame.stateAt (ctl p L) X g k = some (some (.inl s))) : Words L X g k s :=
  words_br (R := roleCtl p L) hp (fun j hj => recvOk hp hX j hj g hg) k s h

end Words

/-! ## 4. Events of a role -/

section Role

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Where an event fires**: under tracking, an event that is not undefined behaviour fires
from a startup state or from a state of the role `i` of the thread's warp. -/
theorem role_at (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hub : ∀ f, e.kind ≠ .ub f) {i : Role} (hi : Role.ofWarp (warp L g) = i) :
    (∃ s, Frame.stateAt (ctl p L) X g k = some (some (.inl s))) ∨
      ∃ d : (roleCtl p L g i).D, Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨i, d⟩)) := by
  have hg := Frame.lt_of_get hX he
  obtain ⟨σ, hσ⟩ :=
    Frame.event_state (ctlSound hp) hX ht he fun pc f h => hub f (by rw [h])
  cases σ with
  | inl s => exact .inl ⟨s, hσ⟩
  | inr a =>
    obtain ⟨j, d⟩ := a
    have hj := no_stub hp hX hg hσ
    subst hj hi
    exact .inr ⟨d, hσ⟩

/-- The value-machine version of `role_at`, under tracking of the value machine. -/
theorem role_at_code (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (code p L) X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hub : ∀ f, e.kind ≠ .ub f) {i : Role} (hi : Role.ofWarp (warp L g) = i) :
    (∃ s, Frame.stateAt (code p L) X g k = some (some (.inl s))) ∨
      ∃ d : (role p L g i).D, Frame.stateAt (code p L) X g k = some (some (.inr ⟨i, d⟩)) := by
  have hg := Frame.lt_of_get hX he
  obtain ⟨σ, hσ⟩ :=
    Frame.event_state (codeSound hp) hX ht he fun pc f h => hub f (by rw [h])
  cases σ with
  | inl s => exact .inl ⟨s, hσ⟩
  | inr a =>
    obtain ⟨j, d⟩ := a
    have hj := no_stub_code hp hX hg hσ
    subst hj hi
    exact .inr ⟨d, hσ⟩

end Role

/-! ## 5. Tracking -/

section Track

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The startup never gives up a thread** at a followed state with its words. -/
theorem start_keeps {g k : Nat} (hR : ∀ j < 3, RecvOk X L g j) {s : Startup.D}
    (hw : Words L X g k s) {e : Event} (he : X.get (g, k) = some e) :
    Startup.succ L g s e ≠ some none := by
  intro h
  obtain ⟨-, -, -, w4⟩ := hw
  unfold Startup.succ at h
  rcases s with ⟨site, x1, x2, x3⟩
  cases site with
  | sh j =>
    simp only at h
    split at h
    · next md a b c v ok hk =>
      obtain ⟨pc, kd⟩ := e
      simp only at hk
      subst hk
      have hK : X.ShflK (g, k) j := ⟨⟨_, _, _, _, _, _, _, he⟩, w4 j rfl⟩
      have hv := hR j j.isLt k pc md a b c v ok hK he
      subst hv
      unfold Startup.word32 at h
      rcases j with ⟨_ | _ | _ | j, hj⟩
      · simp [vOf, b32] at h
      · simp [vOf] at h
      · simp [vOf] at h
      · omega
    · cases h
  | elect j =>
    simp only at h
    split at h <;> cases h
  | init n =>
    simp only at h
    split at h <;> cases h
  | fence => cases h
  | bar => cases h
  | enter r => cases h

/-- Role `i`'s control machine never gives up thread `g` at a followed state of `X`. -/
@[expose] def Keeps (p : Params) (L : Launch) (X : Execution) (g : Nat) (i : Role) : Prop :=
  ∀ k (d : (roleCtl p L g i).D) e,
    Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨i, d⟩)) → X.get (g, k) = some e →
    (roleCtl p L g i).next d e ≠ some none

/-- **Tracking of the control machine from the roles'**: when the role of each launched
thread's warp never gives it up, the control machine follows every thread. -/
theorem ctl_tracked (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hk : ∀ g < L.threads, Keeps p L X g (Role.ofWarp (warp L g))) :
    Frame.Tracked (ctl p L) X := by
  refine Frame.tracked_of fun g k σ e hg he hσ => ?_
  cases σ with
  | inl s =>
    have hR : ∀ j < 3, RecvOk X L g j := fun j hj => recvOk hp hX j hj g hg
    have hs := start_keeps hR (words hp hX hg hσ) he
    intro h
    change ((Startup.code p L g).next s e).map _ = _ at h
    rcases hn : (Startup.code p L g).next s e with _ | _ | s'
    · rw [hn] at h; cases h
    · exact hs hn
    · rw [hn] at h; cases h
  | inr a =>
    obtain ⟨i, d⟩ := a
    have hi := no_stub hp hX hg hσ
    subst hi
    intro h
    rw [br_next_inr] at h
    rcases hn : (roleCtl p L g (Role.ofWarp (warp L g))).next d e with _ | _ | d'
    · rw [hn] at h; cases h
    · exact hk g hg k d e hσ he hn
    · rw [hn] at h; cases h

/-- Under tracking, every event that is not undefined behaviour fires from a followed state. -/
theorem followed (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hub : ∀ f, e.kind ≠ .ub f) : ∃ σ, Frame.stateAt (ctl p L) X g k = some (some σ) :=
  Frame.event_state (ctlSound hp) hX ht he fun pc f h => hub f (by rw [h])

/-- The source lane of thread `g`'s shuffle with mode `md` and operands `b`, `c`. -/
@[expose] def shflSrc (L : Launch) (g : Nat) (md : ShflMode) (b c : Nat) : Nat :=
  g - laneOf L g + (shflSource md (laneOf L g) b c).1

/-- **No shuffle's source lane exited before it** (the exit case of `ShflOk` never happens): the
warp-uniformity fact tracking needs. -/
@[expose] def NoShflExit (L : Launch) (X : Execution) : Prop :=
  ∀ g i n pc md a b c r o, g < L.threads → X.get (g, i) = some ⟨pc, .shfl md a b c r o⟩ →
    X.ShflK (g, i) n → ¬ ShflExited X (shflSrc L g md b c) n

/-- Role `r`'s control machine gives a thread up at a followed state only on a shuffle result
that is not a 32-bit word. -/
@[expose] def KeepsAt (p : Params) (L : Launch) (X : Execution) (g : Nat) (r : Role) : Prop :=
  ∀ k (d : (roleCtl p L g r).D) e,
    Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨r, d⟩)) → X.get (g, k) = some e →
    (∀ pc md a b c recv ok, e = ⟨pc, .shfl md a b c recv ok⟩ → ∃ x, recv = .bits 32 x) →
    (roleCtl p L g r).next d e ≠ some none

/-- Every shuffle at a followed state of role `r` shuffles a 32-bit word. -/
@[expose] def ShflOperand (p : Params) (L : Launch) (X : Execution) (g : Nat) (r : Role) :
    Prop :=
  ∀ k (d : (roleCtl p L g r).D) pc md a b c recv ok,
    Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨r, d⟩)) →
    X.get (g, k) = some ⟨pc, .shfl md a b c recv ok⟩ → ∃ x, a = .bits 32 x

/-- A shuffle at a followed state shuffles a 32-bit word. -/
theorem operand_word (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hO : ∀ g < L.threads, ShflOperand p L X g (Role.ofWarp (warp L g))) {g k : Nat}
    {σ : (ctl p L g).D} (hσ : Frame.stateAt (ctl p L) X g k = some (some σ)) {pc : Nat}
    {md : ShflMode} {a : Value} {b c : Nat} {recv : Value} {ok : Bool}
    (he : X.get (g, k) = some ⟨pc, .shfl md a b c recv ok⟩) : ∃ x, a = .bits 32 x := by
  have hg := Frame.lt_of_get hX he
  cases σ with
  | inl s =>
    have hE := start_ev hp hX he (fun f h => by cases h) hσ
    have hx := inl_exit (R := roleCtl p L) hσ
    unfold Startup.Ev at hE
    cases hs : s.site with
    | sh j =>
      rw [hs] at hE
      rcases j with ⟨_ | _ | _ | j, hj⟩
      · obtain ⟨r, o, h⟩ := hE; simp only [Kind.shfl.injEq] at h; exact ⟨_, h.2.1⟩
      · obtain ⟨r, o, h⟩ := hE; simp only [Kind.shfl.injEq] at h; exact ⟨_, h.2.1⟩
      · obtain ⟨r, o, h⟩ := hE; simp only [Kind.shfl.injEq] at h; exact ⟨_, h.2.1⟩
      · omega
    | elect j =>
      rw [hs] at hE; rcases hE with ⟨_, _, -, h⟩ | ⟨_, h⟩ <;> cases h
    | init n => rw [hs] at hE; rcases hE with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
    | fence => rw [hs] at hE; cases hE
    | bar => rw [hs] at hE; cases hE
    | enter r => unfold exit at hx; rw [hs] at hx; cases hx
  | inr a =>
    obtain ⟨i, d⟩ := a
    have hi := no_stub hp hX hg hσ
    subst hi
    exact hO g hg k d pc md a b c recv ok hσ he

/-- **Tracking of the control machine** from the roles' pointwise facts and `NoShflExit`, by
induction on the shuffle ordinal over all threads: a shuffle receives its source lane's operand
at the same ordinal, a 32-bit word at a followed state of the source. -/
theorem ctl_tracked_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hK : ∀ g < L.threads, KeepsAt p L X g (Role.ofWarp (warp L g)))
    (hO : ∀ g < L.threads, ShflOperand p L X g (Role.ofWarp (warp L g)))
    (hE : NoShflExit L X) : Frame.Tracked (ctl p L) X := by
  -- `Good n h`: thread `h` is followed before each event with at most `n` shuffles before it
  have main : ∀ n h, h < L.threads → ∀ k, ((X.tr h).take k).countP Execution.isShfl ≤ n →
      Frame.stateAt (ctl p L) X h k ≠ some none := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
    intro h hh k
    induction k with
    | zero => intro _; rw [Frame.stateAt_zero]; simp
    | succ k ihk =>
      intro hc
      have hc' : ((X.tr h).take k).countP Execution.isShfl ≤ n :=
        (countP_take_mono _ _ (Nat.le_succ k)).trans hc
      have hk := ihk hc'
      by_cases hl : k < (X.tr h).length
      swap
      · rw [Frame.stateAt_of_le (by omega)]
        rwa [Frame.stateAt_of_le (by omega)] at hk
      obtain ⟨e, he⟩ := get_of_lt (X := X) hl
      rw [Frame.stateAt_succ he]
      rcases hs : Frame.stateAt (ctl p L) X h k with _ | _ | σ
      · intro h; cases h
      · exact absurd hs hk
      simp only [Option.bind_some]
      change (ctl p L h).next σ e ≠ some none
      -- a shuffle receives a 32-bit word
      have hw : ∀ pc md a b c recv ok, e = ⟨pc, .shfl md a b c recv ok⟩ →
          ∃ x, recv = .bits 32 x := by
        rintro pc md a b c recv ok rfl
        have hK : X.ShflK (h, k) (((X.tr h).take k).countP Execution.isShfl) :=
          ⟨⟨_, _, _, _, _, _, _, he⟩, rfl⟩
        obtain ⟨-, hsrc⟩ := hX.shfl h k _ pc md a b c recv ok he hK
        rcases hsrc with ⟨j, pc', b', c', r', o', hKs, hes⟩ | hx
        · have hsg := Frame.lt_of_get hX hes
          have h1 := shfl_count_succ he
          have hlt : ((X.tr h).take k).countP Execution.isShfl < n := by omega
          have hfs := ihn _ hlt _ hsg j (le_of_eq hKs.2)
          rcases Frame.fired (ctlSound hp) hX hes with ⟨σ', o', hσ', -⟩ | ⟨-, pc'', f, hub⟩
          · cases σ' with
            | none => exact absurd hσ' hfs
            | some d' => exact operand_word hp hX hO hσ' hes
          · cases hub
        · exact absurd hx (hE h k _ pc md a b c recv ok hh he hK)
      cases σ with
      | inl s =>
        have hR : ∀ j < 3, RecvOk X L h j := fun j hj => recvOk hp hX j hj h hh
        have hst := start_keeps hR (words hp hX hh hs) he
        intro hn
        change ((Startup.code p L h).next s e).map _ = _ at hn
        rcases hn' : (Startup.code p L h).next s e with _ | _ | s'
        · rw [hn'] at hn; cases hn
        · exact hst hn'
        · rw [hn'] at hn; cases hn
      | inr a =>
        obtain ⟨i, d⟩ := a
        have hi := no_stub hp hX hh hs
        subst hi
        intro hn
        rw [br_next_inr] at hn
        rcases hn' : (roleCtl p L h (Role.ofWarp (warp L h))).next d e with _ | _ | d'
        · rw [hn'] at hn; cases hn
        · exact hK h hh k d e hs he hw hn'
        · rw [hn'] at hn; cases hn
  intro g k hg
  exact main _ g hg k le_rfl

end Track

/-! ## 6. Counting along the trace -/

section Count

variable {X : Execution}

/-- A trace prefix grows by the event. -/
theorem take_succ {g k : Nat} {e : Event} (he : X.get (g, k) = some e) :
    (X.tr g).take (k + 1) = (X.tr g).take k ++ [e] := by
  rw [List.take_add_one]
  have he' : (X.tr g)[k]? = some e := he
  rw [he']
  rfl

/-- **A count over a trace prefix grows by the event's contribution.** -/
theorem countP_succ {g k : Nat} {e : Event} (he : X.get (g, k) = some e) (f : Event → Bool) :
    ((X.tr g).take (k + 1)).countP f = ((X.tr g).take k).countP f + if f e then 1 else 0 := by
  rw [take_succ he, List.countP_append]
  cases hf : f e <;> simp [hf]

/-- A count over a trace prefix is monotone. -/
theorem countP_mono {g j k : Nat} (f : Event → Bool) (h : j ≤ k) :
    ((X.tr g).take j).countP f ≤ ((X.tr g).take k).countP f :=
  PTX.V5.Core.countP_take_mono f (X.tr g) h

/-- A count over a prefix none of whose events counts is zero. -/
theorem countP_zero {g k : Nat} (f : Event → Bool)
    (h : ∀ j < k, ∀ e, X.get (g, j) = some e → f e = false) :
    ((X.tr g).take k).countP f = 0 := by
  rw [List.countP_eq_zero]
  intro e he
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem he
  simp only [List.length_take] at hj
  have hjk : j < k := by omega
  have hget : X.get (g, j) = some e := by
    change (X.tr g)[j]? = some e
    rw [← hje, List.getElem_take]
    exact List.getElem?_eq_getElem _
  simp [h j hjk e hget]

end Count

/-! ## 7. The role rows: what each role proves of the events at its states

`Ref/Facts.lean` assembles `Iface.RingFacts` and the role-independent fields of the other bundles
from the startup's rows (`Ref/TraceStart.lean`) and one `RoleRows` per role, with
`Q := InRole p L X · · r`. -/

section Rows

open Iface

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- Thread `g` is at a startup state before its event `k`. -/
@[expose] def InStart (p : Params) (L : Launch) (X : Execution) (g k : Nat) : Prop :=
  ∃ s, Frame.stateAt (ctl p L) X g k = some (some (.inl s))

/-- Thread `g` runs role `r` (its warp's) and is at a state of it before its event `k`. -/
@[expose] def InRole (p : Params) (L : Launch) (X : Execution) (g k : Nat) (r : Role) : Prop :=
  Role.ofWarp (warp L g) = r ∧
    ∃ d : (roleCtl p L g r).D, Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨r, d⟩))

/-- **Where an event fires**, by name: under tracking, an event that is not undefined behaviour
fires at a startup state or at a state of the role of the thread's warp. -/
theorem start_or_role (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hub : ∀ f, e.kind ≠ .ub f) :
    InStart p L X g k ∨ InRole p L X g k (Role.ofWarp (warp L g)) := by
  rcases role_at hp hX ht he hub rfl with h | ⟨d, h⟩
  · exact .inl h
  · exact .inr ⟨rfl, d, h⟩

/-- **Every event at a role state follows the thread's `bar.sync 0`**: the dispatch is the step
of the startup's barrier. -/
theorem bar0_before (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    {e : Event} (he : X.get (g, k) = some e) {i : Role} {d : (roleCtl p L g i).D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨i, d⟩))) :
    ∃ j < k, ∃ pc, X.get (g, j) = some ⟨pc, .bar barStart none .sync⟩ := by
  obtain ⟨k0, hk0, s0, e0, h1, h2, h3, -⟩ := inr_entry (R := roleCtl p L) hσ
  rw [Frame.stateAt_succ h2, h1] at h3
  obtain ⟨s', hn, hx, -⟩ := br_next_inl_inr h3
  change Startup.succ L g s0 e0 = _ at hn
  obtain ⟨hb, -⟩ := dispatch_bar hn (exit_enter hx)
  have hlen : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hE := start_ev hp hX h2 (not_last hX h2 (by omega)) h1
  unfold Startup.Ev at hE
  rw [hb] at hE
  obtain ⟨pc, kd⟩ := e0
  simp only at hE
  subst hE
  exact ⟨k0, hk0, pc, h2⟩

/-- Whether warpgroup `wg`'s `setmaxnreg` increases (the softmax warpgroups 0 and 1). -/
@[expose] def regInc (wg : Nat) : Bool := decide (wg < 2)

/-- The register count of warpgroup `wg`'s `setmaxnreg`: 184 for the softmax warpgroups, 64 for
the correction warpgroup, 80 for the producer warpgroup (MMA, output and loader warps). -/
@[expose] def regN (wg : Nat) : Nat := if wg < 2 then 184 else if wg = 2 then 64 else 80

/-- **The facts each role proves of the events at its states** (`Q g k`): its mbarrier uses
(the fields of `Iface.RingFacts` other than the initializations and `after_bar0`), no
initialization, no Tensor Memory copy or shift, resource operations only on the MMA warp, and the
CTA-barrier counts. -/
structure RoleRows (L : Launch) (X : Execution) (Q : Nat → Nat → Prop) : Prop where
  own : ∀ {g k e m}, g < L.threads → Q g k → At X g k e → namedMbar e.kind = some m →
    ∃ b : Mb, m = b.loc L (cta L g)
  wait : ∀ {g k e} {b : Mb} {par : Nat} {ok acq : Bool} {sc : MbarScope}, g < L.threads →
    Q g k → At X g k e → e.kind = .wait (b.loc L (cta L g)) par ok acq sc →
    b.Poller L g ∧ acq = true ∧ par % 2 = (polls L X g k b + b.pollOffset) % 2
  arrive : ∀ {g k e} {b : Mb} {tx c : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
    Q g k → At X g k e → e.kind = .arrive (b.loc L (cta L g)) tx c rel sc →
    b.Arriver L g ∧ tx = b.txBytes ∧ c = 1 ∧ rel = true
  commit : ∀ {g k e} {sp : TcCommit.Spec}, g < L.threads → Q g k → At X g k e →
    e.kind = .tc (.commit sp) →
    ∃ b : Mb, sp.mbar = b.loc L (cta L g) ∧ b.Committer L g ∧
      ∀ r m, TcCommit.target sp r = some m → m = sp.mbar
  issue : ∀ {g k e a} {sp : TensorCopy.Spec}, g < L.threads → Q g k → At X g k e →
    e.kind = .tensorIssue a sp → ∃ b : Mb, sp.mbar = b.loc L (cta L g) ∧ b.Copier L g
  arriveOn : ∀ {g k e m} {noinc : Bool}, g < L.threads → Q g k → At X g k e →
    e.kind = .asyncArrive m noinc → noinc = true ∧ ∃ b : Mb, m = b.loc L (cta L g) ∧
      b.ArriverOn L g
  no_init : ∀ {g k e m c}, g < L.threads → Q g k → At X g k e → e.kind ≠ .mbInit m c
  no_inval : ∀ {g k e m}, g < L.threads → Q g k → At X g k e → e.kind ≠ .mbInval m
  elected : ∀ {g k e m} {b : Mb}, g < L.threads → Q g k → At X g k e →
    namedMbar e.kind = some m → m = b.loc L (cta L g) → b.elected = true →
    (∀ par ok acq sc, e.kind ≠ .wait m par ok acq sc) →
    ∃ j < k, ∃ pc inst, At X g j ⟨pc, .elect 4294967295 inst (lane L g)⟩
  no_cp : ∀ {g k e} (c : TcCopy.Spec), g < L.threads → Q g k → At X g k e →
    e.kind ≠ .tc (.cp c)
  no_shift : ∀ {g k e} (s : TcShift.Spec), g < L.threads → Q g k → At X g k e →
    e.kind ≠ .tc (.shift s)
  tmem_ops : ∀ {g k e grp dst} {r : Tmem.Request}, g < L.threads → Q g k → At X g k e →
    e.kind = .tc (.resource grp dst r) → IsMma L g
  bar_count : ∀ {g k e id cnt md}, g < L.threads → Q g k → At X g k e →
    e.kind = .bar id cnt md → cnt = barCount id
  no_bar0 : ∀ {g k e cnt md}, g < L.threads → Q g k → At X g k e →
    e.kind ≠ .bar barStart cnt md
  no_clc : ∀ {g k e} {sp : Clc.Spec} {tg : List Nat}, g < L.threads → Q g k → At X g k e →
    e.kind ≠ .clcIssue sp tg
  copy_group : ∀ {g k e} {s : AsyncCopy.Spec}, g < L.threads → Q g k → At X g k e →
    e.kind = .copy s → s.completion = .asyncGroup
  /-- A `setmaxnreg` is the role's first event, with its warpgroup's request. -/
  reg : ∀ {g k e inc n t}, g < L.threads → Q g k → At X g k e → e.kind = .setMaxReg inc n t →
    (∀ j < k, ¬ Q g j) ∧ inc = regInc (warp L g / 4) ∧ n = regN (warp L g / 4)
  commit_self : ∀ {g k e} {sp : TcCommit.Spec}, g < L.threads → Q g k → At X g k e →
    e.kind = .tc (.commit sp) → ∃ r, TcCommit.target sp r = some sp.mbar
  bar_group : ∀ {g k pc id cnt md}, g < L.threads → Q g k → At X g k ⟨pc, .bar id cnt md⟩ →
    warp L g ∈ barGroup id
  arrive_ids : ∀ {g k pc id cnt}, g < L.threads → Q g k → At X g k ⟨pc, .bar id cnt .arrive⟩ →
    id = barTmem ∨ ∃ st < 2, ∃ q < 4, id = statId st q
  bar2_last : ∀ {g i j pc cnt f}, g < L.threads → Q g i →
    At X g i ⟨pc, .bar barTmem cnt .arrive⟩ → i < j → At X g j f → isBarId barTmem f = false
  stat_mode : ∀ {g k pc cnt md} {st q : Nat}, g < L.threads → Q g k → st < 2 → q < 4 →
    At X g k ⟨pc, .bar (statId st q) cnt md⟩ →
    (warp L g = q + 4 * st ∧ md = .arrive) ∨ (warp L g = 8 + q ∧ md = .sync)
  bar_warp : ∀ {g k pc cnt md}, g < L.threads → Q g k → At X g k ⟨pc, .bar barTmem cnt md⟩ →
    warp L g < 13
  bar_sync : ∀ {g k pc cnt md}, g < L.threads → Q g k → At X g k ⟨pc, .bar barTmem cnt md⟩ →
    (IsMma L g ∨ bars X g k barTmem = 0) → md = .sync
  bar_exit : ∀ {g k pc}, g < L.threads → Q g k → warp L g < 13 → At X g k ⟨pc, .exit⟩ →
    2 ≤ bars X g k barTmem
  ldst : ∀ {g k e}, g < L.threads → Q g k → At X g k e → isLdSt e = true →
    (IsSoft L g ∨ IsCorr L g) ∧ bars X g k barTmem = 1
  ldst_shape : ∀ {g k pc a vals sh}, g < L.threads → Q g k →
    (At X g k ⟨pc, .tc (.ld a vals sh)⟩ ∨ At X g k ⟨pc, .tc (.st a vals sh)⟩) → sh = .s32x32b
  commit_rank : ∀ {g k e} {sp : TcCommit.Spec} {r : Fin 16} {l : Loc}, g < L.threads → Q g k →
    At X g k e → e.kind = .tc (.commit sp) → TcCommit.target sp r = some l → r.val = 0
  elect_full : ∀ {g k pc mask inst ld}, g < L.threads → Q g k →
    At X g k ⟨pc, .elect mask inst ld⟩ → mask = 4294967295
  /-- Only the MMA warp issues `tcgen05.mma` (CR-WP3-2). -/
  no_mma : ∀ {g k e}, g < L.threads → Q g k → At X g k e → isMmaEv e = true → IsMma L g

end Rows

end
end PTX.Kernels.TmlFa4Fwd.Proof.Thread

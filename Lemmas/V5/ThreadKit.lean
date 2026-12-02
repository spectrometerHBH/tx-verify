-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Core.Tmpl
public import Lemmas.V5.Cert.SymExec
public import Lemmas.V5.Frame
public import Lemmas.V5.Domain.Trace
public import Lemmas.V5.Kernel.Descent
public import Lemmas.V5.Kernel.Bound
public import Lemmas.Exec.Execution.NoTma
public import Lemmas.V5.SafetyKit

@[expose] public section

/-! # Thread-layer proof plumbing (`ThreadKit`)

Combinators for site refinement, frame tracking, bounds, and progress in kernel thread proofs. -/

namespace PTX.V5
open PTX PTX.V5.Core

noncomputable section

/-- From `k < (X.tr g).length` and `(X.tr g).take k = p`, recover `k = p.length` and elementwise
lookup for every `i < p.length`. -/
theorem take_eq {X : Execution} {g k : Nat} {p : List Event}
    (hk : k < (X.tr g).length) (h : (X.tr g).take k = p) :
    k = p.length ∧ ∀ i < p.length, X.get (g, i) = p[i]? := by
  have hl := congrArg List.length h
  simp only [List.length_take] at hl
  refine ⟨by omega, fun i hi => ?_⟩
  change (X.tr g)[i]? = _
  rw [← h]
  exact (List.getElem?_take_of_lt (by omega)).symm

/-- A failing `storeValue w v` implies `v.bytes ≠ w / 8`. -/
theorem storeValue_error_bytes {w : Nat} {v : Value} {f : Fault}
    (h : storeValue w v = .error f) : v.bytes ≠ w / 8 := fun hb => by
  rw [storeValue_of_bytes hb] at h
  cases h

/-- The 32-bit multiply-add computes the natural result modulo the word size. -/
theorem trunc_mad (a b c : Nat) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 a) * truncBits 32 (BitVec.ofNat 64 b) +
      truncBits 32 (BitVec.ofNat 64 c)) = BitVec.ofNat 64 ((a * b + c) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul]
  have h : (2:Nat) ^ 32 ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by decide)
  have h2 : (2:Nat) ^ 32 < 2 ^ 64 := by decide
  simp only [Nat.mod_mod_of_dvd _ h,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) h2.le)]
  rw [Nat.add_mod, Nat.mod_mod_of_dvd _ h, ← Nat.add_mod, Nat.add_mod (a * b), Nat.mul_mod a b,
    ← Nat.add_mod]
  rw [Nat.add_mod _ c, Nat.add_mod _ (c % 2 ^ 32), Nat.mod_mod]

/-- A scalar floating-point type. -/
abbrev ty1 (fmt : FloatFmt) : FTy := { fmt := fmt, lanes := 1 }

/-- Scalar floating addition without an explicit rounding modifier. -/
abbrev fadd (fmt : FloatFmt) (dst : Nat) (a b : Opnd) : Op :=
  .float { op := .add, ty := ty1 fmt, dsts := [some dst], srcs := [a, b] }

/-- Invalid operands propagate their fault through ideal scalar addition. -/
theorem exec_fadd_error {A : List Assumption} {L : Launch} {g : Nat}
    {t : TState} {ftz : Bool} {d a b : Nat}
    {va vb : Value} (hA : Assumption.IdealFor A (.add .f32)) (ha : t.regs a = some va)
    (hb : t.regs b = some vb)
    (hbad : (∃ f, Assumption.readEReal .f32 va = some (.error f)) ∨
      (∃ x : EReal, Assumption.readEReal .f32 va = some (.ok x)) ∧
        ∃ f, Assumption.readEReal .f32 vb = some (.error f)) :
    ∃ f, execLocalA A L g t (.float
      { op := .add, ty := FTy.mk .f32 1, ftz := ftz, dsts := [some d],
        srcs := [.reg a, .reg b] }) =
      .error f := by
  have hop := (by simp [Assumption.FloatForm.ofOp] : Assumption.FloatForm.ofOp (.float
    { op := .add, ty := FTy.mk .f32 1, ftz := ftz, dsts := [some d],
      srcs := [.reg a, .reg b] }) = some (.add .f32))
  rcases hbad with ⟨f, hf⟩ | ⟨⟨x, hx⟩, f, hf⟩
  · have hr : Assumption.readERealOpnd t .f32 (.reg a) = some (.error f) := by
      simpa [Assumption.readERealOpnd, readReg, ha, pure, Except.pure] using hf
    exact ⟨f, by
      have hex : Assumption.execIdealFloat L g t (.float
          { op := .add, ty := FTy.mk .f32 1, ftz := ftz, dsts := [some d],
            srcs := [.reg a, .reg b] }) = some (.error f) := by
        simp only [Assumption.execIdealFloat, hr, Assumption.bindRead]
      rw [hA L g t _ hop _ hex]⟩
  · have hi : Assumption.readERealOpnd t .f32 (.reg a) = some (.ok x) := by
      simpa [Assumption.readERealOpnd, readReg, ha, pure, Except.pure] using hx
    have hr : Assumption.readERealOpnd t .f32 (.reg b) = some (.error f) := by
      simpa [Assumption.readERealOpnd, readReg, hb, pure, Except.pure] using hf
    exact ⟨f, by
      have hex : Assumption.execIdealFloat L g t (.float
          { op := .add, ty := FTy.mk .f32 1, ftz := ftz, dsts := [some d],
            srcs := [.reg a, .reg b] }) = some (.error f) := by
        simp only [Assumption.execIdealFloat, hi, hr, Assumption.bindRead]
      rw [hA L g t _ hop _ hex]⟩

/-- Standard `event_at` disjunction combining `Frame.fired`, `Frame.Tracked`, an `Along` trace
invariant, and `Frame.fired_site`. -/
theorem event_at_of_along {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0}
    {C : (g : Nat) → SiteMachine .inline K A L g} {X : Execution}
    {Along : (g : Nat) → (C g).D → List Event → Prop}
    {SiteEvent : (g : Nat) → (C g).D → Event → Prop}
    (hC : ∀ g < L.threads, (C g).Sound)
    (htr : Frame.Tracked C X)
    (halong : ∀ g < L.threads, ∀ k s, Frame.stateAt C X g k = some (some s) →
      Along g s ((X.tr g).take k))
    (hshape : ∀ g < L.threads, ∀ {s t ins e o}, (C g).AtD s t → (C g).inv s →
      K.code[(C g).pc s]? = some ins →
      Fires ((C g).pc s) (eventTmpl A L g t ins.op) e o → SiteEvent g s e)
    (hX : Consistent L K A mem0 X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e) :
    (∃ s, Frame.stateAt C X g k = some (some s) ∧
      Along g s ((X.tr g).take k) ∧ SiteEvent g s e) ∨
    (Frame.stateAt C X g k = none ∧ ∃ pc f, e = ⟨pc, .ub f⟩) := by
  have hg : g < L.threads := Frame.lt_of_get hX he
  rcases Frame.fired hC hX he with ⟨σ, o, hσ, -⟩ | h
  · cases σ with
    | none => exact absurd hσ (htr g k hg)
    | some s =>
      have hJ := halong g hg k s hσ
      obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := Frame.fired_site hC hX he hσ (.inl rfl)
      exact .inl ⟨s, hσ, hJ, hshape g hg hat hinv hc hf⟩
  · exact .inr h

/-- A guard justified by the concrete register facts of a site. -/
theorem guardHolds_of_facts {t : TState} {facts : List (Nat × Value)}
    {guard : Option (Nat × Bool)} (h : Cert.Holds t.regs facts)
    (hg : Cert.SiteGuardTrue facts guard) : guardHolds t guard = .ok true := by
  cases guard with
  | none => rfl
  | some guard =>
    obtain ⟨p, neg⟩ := guard
    have hreg : t.regs p = some (.pred !neg) := by
      change (p, Value.pred !neg) ∈ facts at hg
      induction facts with
      | nil => cases hg
      | cons q facts ih =>
        obtain ⟨r, v⟩ := q
        rcases List.mem_cons.mp hg with he | hm
        · cases he
          exact h.1
        · exact ih h.2 hm
    simp [guardHolds, readReg, hreg, bind, Except.bind, pure, Except.pure]

/-- Every followed site has a template that excludes undefined behaviour. -/
def SiteMachine.TmplOk {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    (C : SiteMachine .inline K A L g) : Prop :=
  ∀ d t ins, C.AtD d t → C.inv d → K.code[C.pc d]? = some ins →
    ∀ f, eventTmpl A L g t ins.op ≠ .ub f

/-- In a tracked inline machine with defined templates, UB occurs only after a stop. -/
theorem ub_after_stop {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0}
    {C : (g : Nat) → SiteMachine .inline K A L g} {X : Execution}
    (hC : ∀ g < L.threads, (C g).Sound) (hX : Consistent L K A mem0 X)
    (ht : Frame.Tracked C X) {g k pc : Nat} {f : Fault} (hok : (C g).TmplOk)
    (he : X.get (g, k) = some ⟨pc, .ub f⟩) : Frame.stateAt C X g k = none := by
  rcases Frame.fired hC hX he with ⟨σ, _, hσ, -⟩ | ⟨hσ, -⟩
  · cases σ with
    | none => exact (ht g k (Frame.lt_of_get hX he) hσ).elim
    | some d =>
      obtain ⟨t, ins, _, hat, hinv, hc, hf⟩ := Frame.fired_site hC hX he hσ (.inl rfl)
      exact (hok d t ins hat hinv hc f (fires_ub hf rfl)).elim
  · exact hσ

/-- A site refinement relates expected events to the invariant after an event,
and rules out undefined behaviour at sites satisfying that invariant. -/
structure SiteRefinement {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    (C : SiteMachine .inline K A L g) (Ev Expect : C.D → Event → Prop)
    (Ref : C.D → Prop) : Prop where
  next : ∀ {d e}, C.inv d → Ref d → Expect d e → Ev d e →
    C.next d e ≠ some none ∧ (C.next d e = none → EventEnds e) ∧
      ∀ d', C.next d e = some (some d') → Ref d'
  safe : ∀ {d e}, C.inv d → Ref d → Ev d e → ∀ f, e.kind ≠ .ub f

/-- Expected events preserve the refinement until the requested event.
Only an exit can end the followed prefix, so the event cannot be UB. -/
theorem noUb_of_site_refinement {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0}
    {C : (g : Nat) → SiteMachine .inline K A L g} {X : Execution} {g k : Nat} {e : Event}
    {Ev Expect : (C g).D → Event → Prop} {Ref : (C g).D → Prop}
    (hC : ∀ g < L.threads, (C g).Sound) (hX : Consistent L K A mem0 X)
    (hshape : ∀ {d t ins e o}, (C g).AtD d t → (C g).inv d →
      K.code[(C g).pc d]? = some ins →
      Fires ((C g).pc d) (eventTmpl A L g t ins.op) e o → Ev d e)
    (hok : SiteRefinement (C g) Ev Expect Ref) (h0 : Ref (C g).init)
    (he : X.get (g, k) = some e)
    (hE : ∀ j < k + 1, ∀ d v, X.get (g, j) = some v →
      Frame.stateAt C X g j = some (some d) → Ref d → Expect d v)
    (f : Fault) : e.kind ≠ .ub f := by
  have shape {j d v} (hv : X.get (g, j) = some v)
      (hd : Frame.stateAt C X g j = some (some d)) : (C g).inv d ∧ Ev d v := by
    obtain ⟨_, _, _, hat, hi, hc, hf⟩ := Frame.fired_site hC hX hv hd (.inl rfl)
    exact ⟨hi, hshape hat hi hc hf⟩
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have ref_at (j : Nat) (hj : j ≤ k) :
      ∀ d, Frame.stateAt C X g j = some (some d) → Ref d := by
    induction j with
    | zero => simpa only [Frame.stateAt_zero, Option.some.injEq] using
        (fun d hd => hd ▸ h0 : ∀ d, (C g).init = d → Ref d)
    | succ j ih =>
      have hv := List.getElem?_eq_getElem (show j < (X.tr g).length by omega)
      intro d hd
      rw [Frame.stateAt_succ hv] at hd
      cases hs : Frame.stateAt C X g j with
      | none => simp [SiteMachine.toMachine, hs] at hd
      | some a =>
        cases a with
        | none => simp [SiteMachine.toMachine, hs] at hd
        | some a =>
          have ha := ih (by omega) a hs
          have ⟨hi, hev⟩ := shape hv hs
          rw [hs] at hd
          exact (hok.next hi ha (hE j (by omega) a _ hv hs ha) hev).2.2 d hd
  have stopped (hσ : Frame.stateAt C X g k = none ∨ Frame.stateAt C X g k = some none) :
      False := by
    obtain ⟨j, hj, d, v, hv, hd, hn, _⟩ := Frame.first_stop_event hσ
    have hr := ref_at j (by omega) d hd
    have ⟨hi, hev⟩ := shape hv hd
    have hstep := hok.next hi hr (hE j (by omega) d v hv hd hr) hev
    have hend := hstep.2.1 (hn.resolve_right hstep.1)
    obtain ⟨_, hrun⟩ := hX.thr g (Frame.lt_of_get hX he)
    have := run_end_last hrun hv hend
    omega
  cases hσ : Frame.stateAt C X g k with
  | none => exact (stopped (.inl hσ)).elim
  | some σ =>
    cases σ with
    | none => exact (stopped (.inr hσ)).elim
    | some d =>
      have ⟨hi, hev⟩ := shape he hσ
      exact hok.safe hi (ref_at k le_rfl d hσ) hev f

/-- One-call `BoundGoal` builder for non-TMA kernels via a decreasing rank on `C`. -/
theorem bound_of_noTma_rank {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0}
    {C : (g : Nat) → SiteMachine .inline K A L g}
    (hnoTma : K.NoTma)
    (hC : ∀ g < L.threads, (C g).Sound)
    (ht : ∀ X, Consistent L K A mem0 X → Frame.Tracked C X)
    (rank : (g : Nat) → (C g).D → Nat)
    (hdec : ∀ g < L.threads, ∀ d d' e, (C g).next d e = some (some d') →
      rank g d' + (if e.counts then 1 else 0) ≤ rank g d)
    (n : Nat) (hn : ∀ g < L.threads, rank g (C g).init ≤ n) :
    BoundGoal K A L mem0 :=
  Frame.bound_of_rank hC ht rank hdec n hn
    (fun _ hX _ _ hb => absurd hb (noTma_of_consistent hnoTma hX).not_copy)

/-- Concise `SafeGoal → ProgressGoal` builder for plain barrier-free kernels. -/
theorem progress_of_plain_simple {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0}
    {C : (g : Nat) → SiteMachine .inline K A L g}
    (hK : K.NoTma) (hS : K.NoShfl) (hR : K.NoAtomic)
    (hC : ∀ g < L.threads, (C g).Sound)
    (ht : ∀ X, Consistent L K A mem0 X → Frame.Tracked C X)
    (hnb : ∀ X, Consistent L K A mem0 X → ∀ e id count pc, ¬ X.IsBarrier e id count pc)
    (hinit : ∀ g < L.threads, ∀ ins, K.code[(C g).pc (C g).init]? = some ins →
      ins.op.isBar = false)
    (hwf : ∀ X g, Consistent L K A mem0 X → X.ExtWf A L mem0 g)
    (hsafe : SafeGoal K A L mem0) :
    ProgressGoal K A L mem0 :=
  Descent.progress_of_plain hK hS hR hC hsafe ht hnb hinit hwf

private theorem bar_flag_imp_not_isBar (op : Op)
    (h : (match op with | .barSync .. | .barSyncN .. | .barArrive .. => false | _ => true) = true) :
    op.isBar = false := by
  cases op <;> simp_all [Op.isBar]

/-- One-call `SafeGoal → ProgressGoal` builder using `(scanStaticFlags K.code).noBar = true`,
discharging both `¬ X.IsBarrier` and `ins.op.isBar = false` automatically. -/
theorem progress_of_plain_flags {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0}
    {C : (g : Nat) → SiteMachine .inline K A L g}
    (hK : K.NoTma) (hS : K.NoShfl) (hR : K.NoAtomic)
    (hnoBar : (PTX.V5.Cert.scanStaticFlags K.code).noBar = true)
    (hC : ∀ g < L.threads, (C g).Sound)
    (ht : ∀ X, Consistent L K A mem0 X → Frame.Tracked C X)
    (hwf : ∀ X g, Consistent L K A mem0 X → X.ExtWf A L mem0 g)
    (hsafe : SafeGoal K A L mem0) :
    ProgressGoal K A L mem0 :=
  Descent.progress_of_plain hK hS hR hC hsafe ht
    (fun _ hX => noBar_of_flags hX hnoBar)
    (fun _ _ ins hc => by
      have hall := PTX.V5.Cert.scanStaticFlags_mem
        (proj := PTX.V5.Cert.StaticFlags.noBar)
        (p := fun ins => match ins.op with
          | .barSync .. | .barSyncN .. | .barArrive .. => false | _ => true)
        (fun _ _ => rfl) rfl hnoBar
      exact bar_flag_imp_not_isBar ins.op (List.all_eq_true.mp hall ins (List.mem_of_getElem? hc)))
    hwf

end
end PTX.V5

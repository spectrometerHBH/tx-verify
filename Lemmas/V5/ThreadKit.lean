-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Core.Tmpl
public import Lemmas.Kernel.Frame
public import Lemmas.Kernel.Fragment
public import Lemmas.Kernel.Descent
public import Lemmas.Kernel.Bound
public import Lemmas.Execution.NoTma
public import Lemmas.V5.SafetyKit

@[expose] public section

/-! # Thread-layer proof plumbing (`ThreadKit`)

Upstreams the recurring `Frame` / `Fragment` / `Code.run_inv` / `Descent` / `Bound` combinators
shared across kernel `Ref/Thread.lean` files. -/

namespace PTX.V5
open PTX PTX.Proof PTX.Flow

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

/-- Standard `event_at` disjunction combining `Frame.fired`, `Frame.Tracked`, an `Along` trace
invariant, and `Frame.fired_site`. -/
theorem event_at_of_along {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0}
    {C : (g : Nat) → Code K A L g} {X : Execution}
    {Along : (g : Nat) → (C g).D → List Event → Prop}
    {SiteEvent : (g : Nat) → (C g).D → Event → Prop}
    (hC : ∀ g < L.threads, (C g).Sound)
    (htr : PTX.Frame.Tracked C X)
    (halong : ∀ g < L.threads, ∀ k s, PTX.Frame.stateAt C X g k = some (some s) →
      Along g s ((X.tr g).take k))
    (hshape : ∀ g < L.threads, ∀ {s t ins e o}, (C g).AtD s t → (C g).inv s →
      K.code[(C g).pc s]? = some ins →
      Fires ((C g).pc s) (eventTmpl A L g t ins.op) e o → SiteEvent g s e)
    (hX : Consistent L K A mem0 X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e) :
    (∃ s, PTX.Frame.stateAt C X g k = some (some s) ∧
      Along g s ((X.tr g).take k) ∧ SiteEvent g s e) ∨
    (PTX.Frame.stateAt C X g k = none ∧ ∃ pc f, e = ⟨pc, .ub f⟩) := by
  have hg : g < L.threads := PTX.Frame.lt_of_get hX he
  rcases PTX.Frame.fired hC hX he with ⟨σ, o, hσ, -⟩ | h
  · cases σ with
    | none => exact absurd hσ (htr g k hg)
    | some s =>
      have hJ := halong g hg k s hσ
      obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := PTX.Frame.fired_site hC hX he hσ
      exact .inl ⟨s, hσ, hJ, hshape g hg hat hinv hc hf⟩
  · exact .inr h

/-- Build `(Fragment.mk C Ev (fun _ => .any) Ref Expect).Ok` for an always-tracked site machine
without repeating `stop_iff` boilerplate. -/
theorem frag_ok_of_always_tracked {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    {C : Code K A L g} {Ev : C.D → Event → Prop} {Ref : C.D → Prop}
    {Expect : C.D → Event → Prop}
    (hsound : C.Sound)
    (hshape : ∀ {d t ins e o}, C.AtD d t → C.inv d → K.code[C.pc d]? = some ins →
      Fires (C.pc d) (eventTmpl A L g t ins.op) e o → Ev d e)
    (hnext : ∀ d e, C.next d e ≠ some none)
    (href_next : ∀ {d e}, C.inv d → Ref d → Expect d e → Ev d e →
      C.next d e ≠ some none ∧ (C.next d e = none → PTX.Flow.Ends e) ∧
        ∀ d', C.next d e = some (some d') → Ref d')
    (href_safe : ∀ {d e}, C.inv d → Ref d → Ev d e → ∀ f, e.kind ≠ .ub f) :
    (Fragment.mk C Ev (fun _ => .any) Ref Expect).Ok := fun d =>
  { step := hsound.steps d
    shape := fun hat hinv hc hf => hshape hat hinv hc hf
    stop_iff := fun {e} _ _ => iff_of_false (hnext d e) (not_not.mpr (RetKind.accepts_any e))
    ref_next := fun hinv hJ hE hev => href_next hinv hJ hE hev
    ref_safe := fun hinv hJ hev f => href_safe hinv hJ hev f }

/-- One-call `BoundGoal` builder for non-TMA kernels via a decreasing rank on `C`. -/
theorem bound_of_noTma_rank {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0}
    {C : (g : Nat) → Code K A L g}
    (hnoTma : K.NoTma)
    (hC : ∀ g < L.threads, (C g).Sound)
    (ht : ∀ X, Consistent L K A mem0 X → PTX.Frame.Tracked C X)
    (rank : (g : Nat) → (C g).D → Nat)
    (hdec : ∀ g < L.threads, ∀ d d' e, (C g).next d e = some (some d') →
      rank g d' + (if e.counts then 1 else 0) ≤ rank g d)
    (n : Nat) (hn : ∀ g < L.threads, rank g (C g).init ≤ n) :
    BoundGoal K A L mem0 :=
  PTX.Frame.bound_of_rank hC ht rank hdec n hn
    (fun _ hX _ _ hb => absurd hb (noTma_of_consistent hnoTma hX).not_copy)

/-- Concise `SafeGoal → ProgressGoal` builder for plain barrier-free kernels. -/
theorem progress_of_plain_simple {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0}
    {C : (g : Nat) → Code K A L g}
    (hK : K.NoTma) (hS : K.NoShfl) (hR : K.NoAtomic)
    (hC : ∀ g < L.threads, (C g).Sound)
    (ht : ∀ X, Consistent L K A mem0 X → PTX.Frame.Tracked C X)
    (hnb : ∀ X, Consistent L K A mem0 X → ∀ e id count pc, ¬ X.IsBarrier e id count pc)
    (hinit : ∀ g < L.threads, ∀ ins, K.code[(C g).pc (C g).init]? = some ins →
      ins.op.isBar = false)
    (hwf : ∀ X g, Consistent L K A mem0 X → X.ExtWf A L mem0 g)
    (hsafe : SafeGoal K A L mem0) :
    ProgressGoal K A L mem0 :=
  PTX.Descent.progress_of_plain hK hS hR hC hsafe ht hnb hinit hwf

private theorem bar_flag_imp_not_isBar (op : Op)
    (h : (match op with | .barSync .. | .barSyncN .. | .barArrive .. => false | _ => true) = true) :
    op.isBar = false := by
  cases op <;> simp_all [Op.isBar]

/-- One-call `SafeGoal → ProgressGoal` builder using `(scanStaticFlags K.code).noBar = true`,
discharging both `¬ X.IsBarrier` and `ins.op.isBar = false` automatically. -/
theorem progress_of_plain_flags {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0}
    {C : (g : Nat) → Code K A L g}
    (hK : K.NoTma) (hS : K.NoShfl) (hR : K.NoAtomic)
    (hnoBar : (PTX.V5.Cert.scanStaticFlags K.code).noBar = true)
    (hC : ∀ g < L.threads, (C g).Sound)
    (ht : ∀ X, Consistent L K A mem0 X → PTX.Frame.Tracked C X)
    (hwf : ∀ X g, Consistent L K A mem0 X → X.ExtWf A L mem0 g)
    (hsafe : SafeGoal K A L mem0) :
    ProgressGoal K A L mem0 :=
  PTX.Descent.progress_of_plain hK hS hR hC hsafe ht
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

-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.AssumptionRules
public import Lemmas.V5.Core.Exec
public import Lemmas.V5.Cert.SymExec
public import Lemmas.Kernel.CodeCheck

public section

/-! # No assumption of the kernel takes a segment

Every one of the kernel's eleven assumptions reads single instructions only: the numeric,
parameter-pointer and shared-pointer readings (with the dead packs of `Assumptions/DeadPack.lean`
and the peer-score packs of `Assumptions/PeerScores.lean`, which `sharedBits` folds in) are local
rules, and the others constrain executions. So no pc starts a segment (`noSegments`), and a step
lemma's segment-free side is `noSegments.segFreePc` at every pc. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

export PTX.V5.Core (b32)

export PTX.V5.Cert (Holds)

/-- Checkpoint facts can be read one register at a time. -/
theorem registerHolds_iff {R : Nat → Option Value} {F : List (Nat × Value)} :
    Holds R F ↔ ∀ p ∈ F, R p.1 = some p.2 := by
  induction F with
  | nil => simp [V5.Cert.Holds]
  | cons p rest ih =>
    obtain ⟨r, v⟩ := p
    rw [List.forall_mem_cons, ← ih]
    rfl

theorem holds_mem {R : Nat → Option Value} {F : List (Nat × Value)}
    {r : Nat} {v : Value} (h : Holds R F) (hr : (r, v) ∈ F) : R r = some v :=
  registerHolds_iff.mp h _ hr

@[simp]
theorem holds_append (R : Nat → Option Value) (F G : List (Nat × Value)) :
    Holds R (F ++ G) ↔ Holds R F ∧ Holds R G := by
  simp only [registerHolds_iff, List.forall_mem_append]

theorem holds_update {R : Nat → Option Value} {F : List (Nat × Value)} {r : Nat}
    {v : Option Value} (h : Holds R F) (hr : ∀ p ∈ F, p.1 ≠ r) :
    Holds (Function.update R r v) F :=
  registerHolds_iff.mpr fun p hp =>
    (Function.update_of_ne (hr p hp) v R).trans (registerHolds_iff.mp h p hp)

theorem holds_lookup {R : Nat → Option Value} {F : List (Nat × Value)} {r : Nat}
    {v : Value} (h : Holds R F) (hr : F.lookup r = some v) : R r = some v := by
  induction F with
  | nil => simp at hr
  | cons p rest ih =>
    obtain ⟨s, w⟩ := p
    by_cases he : r = s
    · subst s
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hr
      exact hr ▸ h.1
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr he] at hr
      exact ih h.2 hr

/-- Select the registers in a decoded liveness table. -/
@[expose]
def factsFrom (live : List Nat) (val : Nat → Value) : List (Nat × Value) :=
  live.map fun r => (r, val r)

theorem mem_factsFrom {live : List Nat} {val : Nat → Value} {r : Nat} (h : r ∈ live) :
    (r, val r) ∈ factsFrom live val :=
  List.mem_map_of_mem h

theorem not_mem_factsFrom {live : List Nat} {val : Nat → Value} {r : Nat}
    (h : r ∉ live) : ∀ p ∈ factsFrom live val, p.1 ≠ r := by
  intro p hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
  intro he
  exact h (he ▸ hx)

theorem holds_of_pointwise {R : Nat → Option Value} {live : List Nat} {val : Nat → Value}
    (h : ∀ r ∈ live, R r = some (val r)) : Holds R (factsFrom live val) :=
  registerHolds_iff.mpr fun _ hp => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    exact h r hr

theorem holds_factsFrom_mono {R : Nat → Option Value} {live live' : List Nat}
    {val : Nat → Value} (h : Holds R (factsFrom live val))
    (hsub : ∀ r ∈ live', r ∈ live) : Holds R (factsFrom live' val) :=
  holds_of_pointwise fun r hr => holds_mem h (mem_factsFrom (hsub r hr))

abbrev At := PTX.V5.Cert.At

namespace At

theorem mono {t : TState} {pc : Nat} {F G : List (Nat × Value)}
    (h : At t pc F) (hG : Holds t.regs G) : At t pc G :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hG⟩
theorem next {t : TState} {pc : Nat} {F : List (Nat × Value)}
    (h : At t pc F) : At (PTX.next t) (pc + 1) F :=
  ⟨congrArg (· + 1) h.1, h.2⟩
theorem set {t : TState} {pc r : Nat} {v : Value} {F : List (Nat × Value)}
    (h : At t pc F) (hr : ∀ p ∈ F, p.1 ≠ r) :
    At (PTX.next (setReg t r v)) (pc + 1) ((r, v) :: F) :=
  ⟨congrArg (· + 1) h.1, h.2.1, h.2.2.1, h.2.2.2.1, Function.update_self ..,
    holds_update h.2.2.2.2 hr⟩

end At

/-- Split a checkpoint's facts into equations on values. -/
theorem holds_cons_of {R : Nat → Option Value} {r : Nat} {v w : Value}
    {F : List (Nat × Value)} (h : R r = some v) (he : v = w) (hF : Holds R F) :
    Holds R ((r, w) :: F) :=
  ⟨he ▸ h, hF⟩

macro "cert_holds" : tactic => `(tactic| repeat' (first
  | exact trivial
  | (refine holds_cons_of rfl ?_ ?_; try with_reducible rfl)))

@[simp] theorem holds_nil (R : Nat → Option Value) : Holds R [] := trivial

@[simp] theorem holds_cons (R : Nat → Option Value) (r : Nat) (v : Value)
    (F : List (Nat × Value)) : Holds R ((r, v) :: F) ↔ R r = some v ∧ Holds R F :=
  Iff.rfl

/-- The decoded region of a role and the instructions where it may hand off. -/
structure SiteRegion where
  region : List (Nat × Nat)
  exits : List Nat

/-- Check that control stays within the declared region until an exit. -/
@[expose]
def SiteRegion.closed (K : Kernel) (r : SiteRegion) : Bool :=
  CodeCheck.closedFrom r.region r.exits 0 K.code

/-- The decoded event sites in program order. -/
@[expose]
def SiteRegion.sites (K : Kernel) (r : SiteRegion) : List Nat :=
  CodeCheck.sitesFrom r.region 0 K.code

/-- **The kernel's assumptions have no segments.** -/
theorem noSegments : PTX.V5.Core.NoSegments Assumptions.all :=
  fun a ha L g t => asms_segment_free L g t a ha

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

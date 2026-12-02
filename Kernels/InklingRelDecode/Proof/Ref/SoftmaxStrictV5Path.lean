-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.PccClose
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Tma
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.V5.SiteStep.Tc
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5Typed

/-! ## Ref.SoftmaxStrictV5Path -/

section

public section

/-! # The typed invariant along local runs of the softmax (pure V5)

`inv_path`: the invariant `Inv` survives the local steps of a run whose states have the lane
facts. `ub_event`: a state of the invariant whose outcome is undefined behaviour is at an event
instruction whose guard holds, and the event's template is the undefined behaviour (a local
instruction, a guard and a fault are never undefined behaviour there). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict
open PTX PTX.V5 PTX.V5.Core

noncomputable section

variable {L : Launch} {g : Nat}

/-- The lane facts of every state of the local runs from `u`. -/
@[expose] def TauLane (L : Launch) (g : Nat) (u : TState) : Prop :=
  ∀ v, Relation.ReflTransGen (Tau kernel Assumptions.all L g) u v → LaneR L g v

theorem TauLane.here {u : TState} (h : TauLane L g u) : LaneR L g u := h u .refl

theorem TauLane.trans {u v : TState} (h : TauLane L g u)
    (hv : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u v) : TauLane L g v :=
  fun w hw => h w (hv.trans hw)

/-- **The invariant along a local run** whose states have the lane facts. -/
theorem inv_path (hR : RulesOk L g) {u x : TState} (hi : Inv L u) (hP : TauLane L g u)
    (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u x) : Inv L x := by
  induction h with
  | refl => exact hi
  | tail hab hbc ih => exact tau_inv hR ih (hP _ hab) hbc

theorem code_inDom {pc : Nat} (h : inDom pc = true) : ∃ ins, kernel.code[pc]? = some ins := by
  have hlt : pc < kernel.code.length := by
    have hk : 2565 < kernel.code.length := by decide +kernel
    unfold inDom at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    omega
  exact ⟨_, List.getElem?_eq_getElem hlt⟩

/-- **Undefined behaviour at a state of the invariant is an event's**: the instruction is an
event whose guard holds and whose template is the undefined behaviour. -/
theorem ub_event (hR : RulesOk L g) {x : TState} (hi : Inv L x) (hl : LaneR L g x) {f : Fault}
    (hu : out kernel Assumptions.all L g x = .ev (.ub f)) :
    ∃ ins, kernel.code[x.pc]? = some ins ∧ ins.op.isLocal = false ∧
      guardHolds x ins.guard = .ok true ∧
      eventTmpl Assumptions.all L g x ins.op = .ub f := by
  obtain ⟨ins, hc⟩ := code_inDom hi.1
  have hf : x.fault = none := hi.2.1
  cases hloc : ins.op.isLocal with
  | true =>
    obtain ⟨u, hu'⟩ := tau_ok hR hi hl hc hloc
    rw [hu] at hu'
    cases hu'
  | false =>
    have hfa := okIns_of hc hi.1
    have hgd : ∃ b, guardHolds x ins.guard = .ok b := by
      unfold okIns at hfa
      simp only [hloc, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hfa
      rcases hfa with h25 | hev
      · have h0 : (kernel.code[2565]?).map (·.guard) = some none := by decide +kernel
        rw [← h25, hc] at h0
        simp only [Option.map_some, Option.some.injEq] at h0
        exact ⟨true, by rw [h0]; rfl⟩
      · simp only [okEvent, Bool.and_eq_true] at hev
        exact guard_ok hi.2.2.2.2.1 hev.1.1.1.1.2
    obtain ⟨b, hb⟩ := hgd
    cases b with
    | false => simp [out, hf, hc, hb] at hu
    | true =>
      refine ⟨ins, hc, hloc, hb, ?_⟩
      rw [out_event hf hc hb hloc] at hu
      exact Out.ev.inj hu

/-- The event of a state is safe: no instruction there has an undefined-behaviour template. -/
@[expose] def SafeAt (L : Launch) (g : Nat) (t : TState) : Prop :=
  ∀ ins, kernel.code[t.pc]? = some ins → ∀ f, eventTmpl Assumptions.all L g t ins.op ≠ .ub f

/-- **No undefined behaviour after `u`**: the local runs from a state of the invariant whose
stop state `t'` has a safe event reach no undefined behaviour. -/
theorem no_ub_from (hR : RulesOk L g) {u t' x : TState} (hi : Inv L u) (hP : TauLane L g u)
    (ht' : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t')
    (hs : Stops kernel Assumptions.all L g t') (hsafe : SafeAt L g t')
    (hx : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u x) {f : Fault}
    (hu : out kernel Assumptions.all L g x = .ev (.ub f)) : False := by
  obtain ⟨ins, hc, -, -, he⟩ := ub_event hR (inv_path hR hi hP hx) (hP x hx) hu
  obtain rfl := stop_unique hx ht' ⟨_, hu⟩ hs
  exact hsafe ins hc f he

theorem not_dead (hR : RulesOk L g) {u t' : TState} (hi : Inv L u) (hP : TauLane L g u)
    (ht' : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t')
    (hs : Stops kernel Assumptions.all L g t') (hsafe : SafeAt L g t') :
    ¬ Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
  rintro ⟨x, f, hx, hu⟩
  exact no_ub_from hR hi hP ht' hs hsafe hx hu

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict

end
end

-- SPDX-License-Identifier: Apache-2.0
module

import Lemmas.V5.Step.OutRun
public import Kernels.InklingRelDecode.Proof.Ref.PrologueV5
public import Kernels.InklingRelDecode.Proof.Ref.PrologueValsV5Base

/-! ## Ref.PrologueValsV5Cut -/

section

public section

/-! # The prologue's value machine: writes on the way to the next site (pure V5)

The data facts of the query sites are written by local instructions between two events: the zero
moves of the query halves whose loads are masked (pcs `387 + 2 k`) and the packs of the query
words (pcs `522 + 6 i + k`). Instead of walking the code between two sites, the data steps of the
query sites take the concrete state of the next site from the control machine's step
(`dataStep_ctl`) and find on the local run to it the state at the position of each write
(`rtg_cut`): from the run's start to that position every local step moves forward and stays at or
before it (`cutB`, a Boolean check of the code). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueVals
open PTX PTX.Proof PTX.V5 PTX.V5.Core
open Proof.Prologue Proof.Prologue.Data Ref.Prologue

noncomputable section

variable {Q : Params} {L : Launch} {g : Nat} {w : Value} {m : Mem0}

/-! ## Data steps at the control machine's next state -/

/-- **A data step at the control machine's next state**: the successor's data facts hold at the
concrete state of the successor that the control machine's step reaches. -/
theorem dataStep_ctl (_hp : Pre Q L m) {d : Data.D}
    (h : ∀ {t e u d' t''} ins, (machine Q L g w).AtD d t → inv L g d.c →
      kernel.code[Site.pc d.c.site]? = some ins →
      Fires (Site.pc d.c.site) (eventTmpl Assumptions.all L g t ins.op) e (some u) →
      succ Q L g d e = some (some d') →
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t'' →
      Ref.Prologue.AtD Q L g w d'.c t'' → inv L g d'.c → DataAt Q L g d' t'') :
    DataStepS Q L g w d := by
  intro t e u d' t' ins ha hi hc hf hn hr _ ha' hi'
  exact .inl (h ins ha hi hc hf hn hr ha' hi')

/-- **The data step of the value machine** from its strict form and the control machine's steps. -/
theorem DataStepS.toOver (hp : Pre Q L m) {d : Data.D} (hD : DataStepS Q L g w d) :
    SiteMachine.Over.DataStep (machine Q L g w) (DataAt Q L g) d := by
  classical
  intro t e u d' ins ha hi hc hf hn
  have hS := fun c => Ref.Prologue.stepAt_all (g := g) (w := w) hp c
  have hnc : Ref.Prologue.next Q L g d.c e = some (some d'.c) := (over Q L g w).next hn
  rcases (hS d.c).step ins ha.1 hi hc hf with (hx | ⟨d'', t'', hx, hr, hg⟩) | ⟨hx, hd⟩
  · change Ref.Prologue.next Q L g d.c e = _ at hx
    rw [hnc] at hx; cases hx
  · change Ref.Prologue.next Q L g d.c e = _ at hx
    rw [hnc] at hx
    obtain rfl := Option.some.inj (Option.some.inj hx)
    rcases hg with ⟨ha', hi'⟩ | ⟨f, hub⟩
    · have hs := SiteMachine.stops_of_atD hS ha' hi'
      rcases hD ins ha hi hc hf hn hr hs ha' hi' with hd' | ⟨s, hs1, hub⟩
      · refine .inl fun t' hr' hs' => ?_
        rw [stop_unique hr' hr hs' hs]
        exact hd'
      · obtain ⟨f, hf'⟩ := hub.ub
        exact .inr ⟨s, f, hs1, hf'⟩
    · exact .inr ⟨t'', f, hr, hub⟩
  · change Ref.Prologue.next Q L g d.c e = _ at hx
    rw [hnc] at hx; cases hx

/-! ## The position of a write on a local run -/

/-- Every local step from a position in `[lo, p)` moves forward to a position at most `p`: no
indexed jump, and every jump is forward to at most `p`. -/
@[expose] def cutB (K : Kernel) (lo p : Nat) : Bool :=
  (List.range (p - lo)).all fun i =>
    match K.code[lo + i]? with
    | none => false
    | some ins =>
      match ins.op with
      | .bra tgt _ => Nat.blt (lo + i) tgt && Nat.ble tgt p
      | .brx .. => false
      | _ => true

theorem cutB_at {K : Kernel} {lo p q : Nat} (h : cutB K lo p = true) (h1 : lo ≤ q) (h2 : q < p) :
    ∃ ins, K.code[q]? = some ins ∧ (match ins.op with
      | .bra tgt _ => Nat.blt q tgt && Nat.ble tgt p
      | .brx .. => false
      | _ => true) = true := by
  have := List.all_eq_true.mp h (q - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (q - lo) = q by omega] at this
  cases hc : K.code[q]? with
  | none => rw [hc] at this; cases this
  | some ins => rw [hc] at this; exact ⟨ins, rfl, this⟩

/-- **One local step before a cut** moves forward, to the cut at most. -/
theorem tau_cut {lo p : Nat} (hB : cutB kernel lo p = true) {s s1 : TState}
    (ht : Tau kernel Assumptions.all L g s s1) (h1 : lo ≤ s.pc) (h2 : s.pc < p)
    (h3 : 27 ≤ s.pc) (h4 : s.pc ≤ 574) : s.pc < s1.pc ∧ s1.pc ≤ p := by
  obtain ⟨ins, hc, hj⟩ := cutB_at hB h1 h2
  unfold Tau out at ht
  cases hf : s.fault with
  | some f => simp [hf] at ht
  | none =>
    simp only [hf, hc] at ht
    cases hg : guardHolds s ins.guard with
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
          cases he : execLocalA Assumptions.all L g s ins.op with
          | error e => simp [he] at ht
          | ok t' =>
            simp only [he, Out.tau.injEq] at ht
            subst ht
            have fr := execLocalA_frame rulesFrame he (segFree_range h3 h4)
            rcases fr.pc with hp | hp
            · rw [hp]
              cases hop : ins.op <;> rw [hop] at hj <;>
                simp only [nextPc, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hj ⊢ <;> omega
            · cases hop : ins.op <;> rw [hop] at hj hp <;> simp [BrxTarget] at hj hp
        · simp [hl] at ht

/-- **A local run past a cut** passes through the cut. -/
theorem rtg_cut {lo p : Nat} (hB : cutB kernel lo p = true) (h27 : 27 ≤ lo) (hp : p ≤ 574)
    {x y : TState} (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) x y)
    (hx : lo ≤ x.pc) (hxp : x.pc ≤ p) (hy : p < y.pc) :
    ∃ z, Relation.ReflTransGen (Tau kernel Assumptions.all L g) x z ∧ z.pc = p ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) z y := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => omega
  | @head x x1 ht hr ih =>
    by_cases he : x.pc = p
    · exact ⟨x, .refl, he, .head ht hr⟩
    · obtain ⟨a1, a2⟩ := tau_cut hB ht hx (by omega) (by omega) (by omega)
      obtain ⟨z, hz1, hz2, hz3⟩ := ih (by omega) a2
      exact ⟨z, .head ht hz1, hz2, hz3⟩

/-- A local step at an unguarded plain instruction runs it. -/
theorem tau_exec {z z1 : TState} {op : Op} (ht : Tau kernel Assumptions.all L g z z1)
    (hc : kernel.code[z.pc]? = some ⟨none, op⟩) (hp : plainAt z.pc ⟨none, op⟩ = true) :
    execLocal L g z op = .ok z1 := by
  simp only [plainAt, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hp
  unfold Tau out at ht
  cases hf : z.fault with
  | some f => simp [hf] at ht
  | none =>
    simp only [hf, hc] at ht
    have hg : guardHolds z none = .ok true := rfl
    simp only [hg] at ht
    by_cases hl : op.isLocal = true
    · simp only [hl, ↓reduceIte] at ht
      rw [execLocalA_plain hp.1 hp.2] at ht
      cases he : execLocal L g z op with
      | error e => simp [he] at ht
      | ok t' => simp only [he, Out.tau.injEq] at ht; rw [ht]
    · simp [hl] at ht

/-- **The state of a write on a local run**: a run from `x` to `y` past the position `p` of an
unguarded plain local instruction runs it at some state `z`, then goes on from its result. -/
theorem run_write {lo p : Nat} (hB : cutB kernel lo p = true) (h27 : 27 ≤ lo) (hp : p < 574)
    {op : Op} (hc : kernel.code[p]? = some ⟨none, op⟩) (hpl : plainAt p ⟨none, op⟩ = true)
    {x y : TState} (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) x y)
    (hx : lo ≤ x.pc) (hxp : x.pc ≤ p) (hy : p < y.pc) :
    ∃ z z1, Relation.ReflTransGen (Tau kernel Assumptions.all L g) x z ∧ z.pc = p ∧
      execLocal L g z op = .ok z1 ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) z1 y ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) z y := by
  obtain ⟨z, hz1, hz2, hz3⟩ := rtg_cut hB h27 hp.le h hx hxp hy
  rcases Relation.ReflTransGen.cases_head hz3 with rfl | ⟨z1, ht, hr⟩
  · omega
  · exact ⟨z, z1, hz1, hz2, tau_exec ht (hz2 ▸ hc) (hz2 ▸ hpl), hr, hz3⟩

/-- The data registers written before `lo` keep their values on a local run from `lo`. -/
theorem keep_run {T : List Tag} {lo : Nat} (h0 : 27 ≤ lo) (hT : ∀ τ ∈ T, tagPc τ < lo)
    {x y : TState} (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) x y)
    (hx : lo ≤ x.pc) (hx' : x.pc ≤ 574) : ∀ τ ∈ T, y.regs τ.reg = x.regs τ.reg := by
  intro τ hτ
  exact region_frame rulesFrame (region_tags h0 hT) (fun pc a b => segFree_range (by omega) b)
    h hx hx' τ.reg (List.mem_map_of_mem hτ)

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueVals

end

end

-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Cert.CodeCert
public import Lemmas.V5.Cert.SymExec

@[expose] public section

/-! # O(1) parameterized unrolled-loop certificate checker & `UnrollExec`

Compiler-unrolled PTX loops (such as 266 copies of a 4-instruction swizzle, 33 copies of a
correction load/store group, or 16 copies of a softmax exponent block) share one parametric
structure over `i : Fin N` or `r ∈ spec.rows`. Instead of emitting `N` copies of tactic proofs or
sharding into dozens of 45-line files, a kernel declares a compact metadata table, certifies all
`N` unrolled instances in ONE `O(N)` `extractAt` `kernel_rfl`, and proves one parametric theorem
across the table. -/

namespace PTX.V5.Cert
open PTX

/-! ## 1. Finite & List Table Checkers -/

/-- Check a Boolean predicate across every entry of a finite unroll table. -/
def checkAll {Row : Type} {N : Nat} (tbl : Fin N → Row) (p : Row → Bool) : Bool :=
  (List.finRange N).all fun i => p (tbl i)

theorem checkAll_sound {Row : Type} {N : Nat} {tbl : Fin N → Row} {p : Row → Bool}
    (h : checkAll tbl p = true) (i : Fin N) : p (tbl i) = true :=
  List.all_eq_true.mp h i (List.mem_finRange i)

/-- Lift a single parametric proof over `i : Fin N` from a checked unroll table. -/
theorem unroll_sound {Row : Type} {N : Nat} {tbl : Fin N → Row} {p : Row → Bool}
    {Q : Fin N → Row → Prop} (hchk : checkAll tbl p = true)
    (hstep : ∀ i : Fin N, p (tbl i) = true → Q i (tbl i)) (i : Fin N) :
    Q i (tbl i) :=
  hstep i (checkAll_sound hchk i)

/-- Check a Boolean predicate across a list table (for variable-length site/block tables). -/
def checkList {α : Type} (xs : List α) (p : α → Bool) : Bool :=
  xs.all p

theorem checkList_sound {α : Type} {xs : List α} {p : α → Bool}
    (h : checkList xs p = true) {x : α} (hx : x ∈ xs) : p x = true :=
  List.all_eq_true.mp h x hx

/-! ## 2. `UnrollExec`: One-Shot CodeCert + Parametric `SymExec` Chaining -/

/-- Specification of an unrolled family of code blocks parameterized by `Row`. -/
structure UnrollSpec (Row : Type) where
  tmpl : Row → List (Nat × Instr)
  rows : List Row

/-- Flattened `(pc, ins)` entries for all unrolled instances in `spec`. -/
def UnrollSpec.allEntries {Row : Type} (spec : UnrollSpec Row) : List (Nat × Instr) :=
  spec.rows.flatMap spec.tmpl

/-- Verify that every unrolled instance in `spec` matches `K.code`. -/
def checkUnrollCode {Row : Type} (K : Kernel) (spec : UnrollSpec Row) : Prop :=
  checkCodeTable K spec.allEntries

/-- Verify all `N` unrolled instances in ONE `O(N)` `extractAt` `kernel_rfl`. -/
theorem checkUnrollCode_of_extractAt {K : Kernel} {Row : Type} {spec : UnrollSpec Row}
    {pcs : List Nat} (h : extractAt 0 K.code pcs = spec.allEntries) :
    checkUnrollCode K spec :=
  checkCodeTable_of_extractAt h

/-- Verify all `N` unrolled instances inside a single role chunk in ONE `O(|ch|)` `kernel_rfl`. -/
theorem checkUnrollCode_of_chunk_extractAt {K : Kernel} {chunks : List (List Instr)}
    {Row : Type} {spec : UnrollSpec Row} (hpart : K.code = chunks.flatten)
    {idx lo : Nat} {ch : List Instr} (hch : chunks[idx]? = some ch)
    (hlo : chunkOffset chunks idx = lo) {pcs : List Nat}
    (hex : extractAt lo ch pcs = spec.allEntries) :
    checkUnrollCode K spec :=
  checkCodeTable_of_chunk_extractAt hpart hch hlo hex

private theorem checkCodeTable_of_mem {K : Kernel} :
    ∀ {entries : List (Nat × Instr)},
      (∀ pc ins, (pc, ins) ∈ entries → K.code[pc]? = some ins) →
      checkCodeTable K entries
  | [], _ => rfl
  | (pc, ins) :: rest, h => by
    simp only [checkCodeTable, List.map_cons, List.cons.injEq]
    exact ⟨h pc ins (by simp),
      checkCodeTable_of_mem fun _ _ hm => h _ _ (List.mem_cons_of_mem _ hm)⟩

/-- Project a whole-table `checkUnrollCode` certificate to any individual row `r ∈ spec.rows`. -/
theorem checkUnrollCode_row {K : Kernel} {Row : Type} {spec : UnrollSpec Row}
    (h : checkUnrollCode K spec) {r : Row} (hr : r ∈ spec.rows) :
    checkCodeTable K (spec.tmpl r) :=
  checkCodeTable_of_mem fun _ _ hm =>
    codeTable_getElem? h (List.mem_flatMap.mpr ⟨r, hr, hm⟩)

noncomputable section

/-- Lift ONE parametric `execPath` proof across every row `r ∈ spec.rows` into `run`. -/
theorem unroll_runPath_sound {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    {Row : Type} {spec : UnrollSpec Row} {P : Row → Prop} {init : Row → TState}
    {Q : Row → TState → Prop}
    (hcode : checkUnrollCode K spec)
    (hstep : ∀ r ∈ spec.rows, P r →
      ∃ t', execPath A L g (spec.tmpl r) (init r) = some t' ∧ Q r t')
    {r : Row} (hr : r ∈ spec.rows) (hp : P r) :
    ∃ t', run K A L g (spec.tmpl r).length (init r) = some t' ∧ Q r t' := by
  obtain ⟨t', hev, hq⟩ := hstep r hr hp
  exact ⟨t', runPath_generic (checkUnrollCode_row hcode hr) hev, hq⟩

/-- Chain `N` consecutive unrolled blocks (`init (row_i) -> ... -> init (row_{i+1})`) into a
single `Relation.ReflTransGen (Tau K A L g)` by induction over `rows`. -/
theorem unroll_chain_sound {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    {Row : Type} {tmpl : Row → List (Nat × Instr)} {init fin : Row → TState} :
    ∀ {rows : List Row},
      checkUnrollCode K ⟨tmpl, rows⟩ →
      (∀ r ∈ rows, execPath A L g (tmpl r) (init r) = some (fin r)) →
      (∀ i (hi : i + 1 < rows.length), fin rows[i] = init rows[i + 1]) →
      ∀ (hne : rows ≠ []),
        Relation.ReflTransGen (Tau K A L g) (init (rows.head hne)) (fin (rows.getLast hne))
  | [], _, _, _, hne => absurd rfl hne
  | [r], hcode, hstep, _, _ => by
    have hr : r ∈ [r] := by simp
    exact run_rtg (runPath_generic (checkUnrollCode_row hcode hr) (hstep r hr))
  | r0 :: r1 :: rest, hcode, hstep, hadj, _ => by
    have h0 : Relation.ReflTransGen (Tau K A L g) (init r0) (fin r0) :=
      run_rtg (runPath_generic (checkUnrollCode_row hcode (by simp)) (hstep r0 (by simp)))
    have hlink : fin r0 = init r1 := hadj 0 (by simp)
    have hcode' : checkUnrollCode K ⟨tmpl, r1 :: rest⟩ := by
      unfold checkUnrollCode UnrollSpec.allEntries at hcode ⊢
      exact checkCodeTable_of_mem fun _ _ hm =>
        codeTable_getElem? hcode (by
          dsimp only at hm ⊢
          rw [List.flatMap_cons]
          exact List.mem_append_right _ hm)
    have hstep' : ∀ r ∈ r1 :: rest, execPath A L g (tmpl r) (init r) = some (fin r) :=
      fun r hr => hstep r (List.mem_cons_of_mem _ hr)
    have hadj' : ∀ i (hi : i + 1 < (r1 :: rest).length),
        fin (r1 :: rest)[i] = init (r1 :: rest)[i + 1] :=
      fun i hi => hadj (i + 1) (by simp at hi ⊢; omega)
    have htail := unroll_chain_sound hcode' hstep' hadj' (List.cons_ne_nil _ _)
    rw [hlink] at h0
    simpa using h0.trans htail

/-- Invariant-preserving chain over `spec.rows`: threads any invariant `Inv` across all `N`
unrolled blocks into a single `Relation.ReflTransGen (Tau K A L g)`. -/
theorem unroll_chain_inv {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    {Row : Type} {tmpl : Row → List (Nat × Instr)} {Inv : TState → Prop} :
    ∀ {rows : List Row} {t0 : TState},
      checkUnrollCode K ⟨tmpl, rows⟩ →
      (∀ r ∈ rows, ∀ t, Inv t → ∃ t', execPath A L g (tmpl r) t = some t' ∧ Inv t') →
      Inv t0 →
      ∃ tEnd, Relation.ReflTransGen (Tau K A L g) t0 tEnd ∧ Inv tEnd
  | [], t0, _, _, h0 => ⟨t0, .refl, h0⟩
  | r :: rest, t0, hcode, hstep, h0 => by
    obtain ⟨t1, hev, h1⟩ := hstep r (by simp) t0 h0
    have hrtg : Relation.ReflTransGen (Tau K A L g) t0 t1 :=
      run_rtg (runPath_generic (checkUnrollCode_row hcode (by simp)) hev)
    have hcode' : checkUnrollCode K ⟨tmpl, rest⟩ := by
      unfold checkUnrollCode UnrollSpec.allEntries at hcode ⊢
      exact checkCodeTable_of_mem fun _ _ hm =>
        codeTable_getElem? hcode (by
          dsimp only at hm ⊢
          rw [List.flatMap_cons]
          exact List.mem_append_right _ hm)
    obtain ⟨tEnd, htail, hEnd⟩ :=
      unroll_chain_inv hcode' (fun r' hr' => hstep r' (List.mem_cons_of_mem _ hr')) h1
    exact ⟨tEnd, hrtg.trans htail, hEnd⟩

end
end PTX.V5.Cert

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
open PTX PTX.V5.Core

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

/-! ## 3. Symbolic Register Maps (`toRegsOver` over Parametric Register IDs)

Unrolled templates name registers by expressions such as `rWaitAddr b` (`b : Fin 8`) rather than
literals, so the sorted `insReg` cannot place them. A symbolic write is prepended instead
(`toRegsOver_insReg`), a read hits a syntactically equal key (`toRegsOver_cons_self`) and skips a
provably different one (`toRegsOver_cons_of_ne`). -/

theorem nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : (a == b) = false :=
  beq_eq_false_iff_ne.mpr h

theorem toRegsOver_cons_self (r : Nat) (v : Value) (rest : List (Nat × Value))
    (base : Nat → Option Value) : toRegsOver ((r, v) :: rest) base r = some v := by
  simp [toRegsOver]

theorem toRegsOver_cons_of_ne {r k : Nat} (h : (r == k) = false) (v : Value)
    (rest : List (Nat × Value)) (base : Nat → Option Value) :
    toRegsOver ((k, v) :: rest) base r = toRegsOver rest base r := by
  simp [toRegsOver, h]

theorem toRegs_cons_self (r : Nat) (v : Value) (rest : List (Nat × Value)) :
    toRegs ((r, v) :: rest) r = some v := by
  simp [toRegs]

theorem toRegs_cons_of_ne {r k : Nat} (h : (r == k) = false) (v : Value)
    (rest : List (Nat × Value)) : toRegs ((k, v) :: rest) r = toRegs rest r := by
  simp [toRegs, h]

theorem toRegsOver_hit_of_beq {r k : Nat} (h : (r == k) = true) (v : Value)
    (rest : List (Nat × Value)) (base : Nat → Option Value) :
    toRegsOver ((k, v) :: rest) base r = some v := by
  simp [toRegsOver, h]

theorem toRegsOver_miss_of_all_bne {m : List (Nat × Value)} {base : Nat → Option Value}
    {r : Nat} (h : (m.map Prod.fst).all (fun k => r != k) = true) :
    toRegsOver m base r = base r := by
  induction m with
  | nil => rfl
  | cons kv rest ih =>
    obtain ⟨k, v⟩ := kv
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    simp only [toRegsOver_cons, beq_eq_false_iff_ne.mpr h.1, Bool.false_eq_true, ↓reduceIte]
    exact ih h.2

/-- Sorted insert and prepend give the same overlay (prepend shadows every later entry). -/
theorem toRegsOver_insReg (r : Nat) (v : Value) (m : List (Nat × Value))
    (base : Nat → Option Value) :
    toRegsOver (insReg r v m) base = toRegsOver ((r, v) :: m) base := by
  rw [← update_toRegsOver]; funext x
  by_cases hx : x = r <;> simp [Function.update, toRegsOver, hx]

theorem toRegsOver_insReg_apply (r : Nat) (v : Value) (m : List (Nat × Value))
    (base : Nat → Option Value) (x : Nat) :
    toRegsOver (insReg r v m) base x = toRegsOver ((r, v) :: m) base x := by
  rw [toRegsOver_insReg]

private theorem toRegs_eq_over' (m : List (Nat × Value)) :
    toRegs m = toRegsOver m (fun _ => none) := by
  funext x; induction m with
  | nil => rfl
  | cons kv rest ih => obtain ⟨k, w⟩ := kv; simp [toRegs, toRegsOver, ih]

theorem toRegs_insReg (r : Nat) (v : Value) (m : List (Nat × Value)) :
    toRegs (insReg r v m) = toRegs ((r, v) :: m) := by
  simp only [toRegs_eq_over', toRegsOver_insReg]

theorem toRegs_insReg_apply (r : Nat) (v : Value) (m : List (Nat × Value)) (x : Nat) :
    toRegs (insReg r v m) x = toRegs ((r, v) :: m) x := by
  rw [toRegs_insReg]

theorem update_toRegsOver_cons (m : List (Nat × Value)) (base : Nat → Option Value)
    (r : Nat) (v : Value) :
    Function.update (toRegsOver m base) r (some v) = toRegsOver ((r, v) :: m) base := by
  rw [update_toRegsOver, toRegsOver_insReg]

theorem toRegsOver_append (m₁ m₂ : List (Nat × Value)) (base : Nat → Option Value) :
    toRegsOver (m₁ ++ m₂) base = toRegsOver m₁ (toRegsOver m₂ base) := by
  funext x; induction m₁ with
  | nil => rfl
  | cons kv rest ih => obtain ⟨k, w⟩ := kv; simp [toRegsOver, ih]

theorem toRegsOver_nil_eq (base : Nat → Option Value) : toRegsOver [] base = base := rfl

/-- Any thread state with no fault is a `toRegsOver []` overlay of its own register file. -/
theorem tstate_eq_over {t : TState} (hf : t.fault = none) :
    t = ⟨t.pc, toRegsOver [] t.regs, t.cf, t.sub, t.acc, none⟩ := by
  cases t; cases hf; rfl

/-- Start symbolic stepping of an arbitrary fault-free state from an empty overlay. -/
theorem execPath_over {A : List Assumption} {L : Launch} {g : Nat} {p : List (Nat × Instr)}
    {t : TState} (hf : t.fault = none) :
    execPath A L g p t = execPath A L g p ⟨t.pc, toRegsOver [] t.regs, t.cf, t.sub, t.acc, none⟩ :=
  congrArg _ (tstate_eq_over hf)

/-! ## 4. Disjointness Tables (`freshFrom`, `DisjointTable`)

One `decide +kernel` certificate per unrolled family replaces the per-kernel copies of
`freshFrom` / `fresh_ne` / `setReg_ne` / `toRegsOver_of_not_mem`. -/

/-- `r` differs from every register in `ws`. -/
def freshFrom (ws : List Nat) (r : Nat) : Bool := ws.all fun k => r != k

theorem freshFrom_nil (r : Nat) : freshFrom [] r = true := rfl

theorem freshFrom_cons {k r : Nat} {ws : List Nat} :
    freshFrom (k :: ws) r = ((r != k) && freshFrom ws r) := rfl

theorem fresh_ne {ws : List Nat} {r k : Nat} (h : freshFrom ws r = true) (hk : k ∈ ws) :
    r ≠ k := by
  have := List.all_eq_true.mp h k hk
  simpa [bne_iff_ne] using this

theorem fresh_ne' {ws : List Nat} {r k : Nat} (h : freshFrom ws r = true) (hk : k ∈ ws) :
    k ≠ r := (fresh_ne h hk).symm

theorem freshFrom_iff {ws : List Nat} {r : Nat} : freshFrom ws r = true ↔ r ∉ ws := by
  simp only [freshFrom, List.all_eq_true, bne_iff_ne, ne_eq]
  exact ⟨fun h hr => h r hr rfl, fun h k hk hrk => h (hrk ▸ hk)⟩

/-- Frame through an overlay whose keys avoid `r`. -/
theorem toRegsOver_of_fresh {m : List (Nat × Value)} {base : Nat → Option Value} {r : Nat}
    (h : freshFrom (m.map Prod.fst) r = true) : toRegsOver m base r = base r :=
  toRegsOver_miss_of_all_bne h

theorem toRegsOver_of_not_mem {m : List (Nat × Value)} {base : Nat → Option Value} {r : Nat}
    (h : r ∉ m.map Prod.fst) : toRegsOver m base r = base r :=
  toRegsOver_frame h

theorem setReg_ne {t : TState} {d r : Nat} {v : Value} (h : r ≠ d) :
    (setReg t d v).regs r = t.regs r := by
  simp [setReg, Function.update, h]

theorem setReg_eq {t : TState} {d : Nat} {v : Value} : (setReg t d v).regs d = some v := by
  simp [setReg]

theorem next_regs (t : TState) : (PTX.next t).regs = t.regs := rfl

theorem skip_regs (t : TState) : (skip t).regs = t.regs := rfl

/-- Row-indexed disjointness check: in every row `i`, each register of `keep i` is fresh from
`writes i`. -/
def disjointCheck {N : Nat} (writes keep : Fin N → List Nat) : Bool :=
  (List.finRange N).all fun i => (keep i).all (freshFrom (writes i))

/-- Row-indexed disjointness certificate (prove once by `decide +kernel`, then use
`tbl_ok.fresh` / `tbl_ok.ne` / `tbl_ok.frame`). -/
def DisjointTable {N : Nat} (writes keep : Fin N → List Nat) : Prop :=
  disjointCheck writes keep = true

instance {N : Nat} (writes keep : Fin N → List Nat) : Decidable (DisjointTable writes keep) :=
  inferInstanceAs (Decidable (_ = true))

theorem DisjointTable.fresh {N : Nat} {writes keep : Fin N → List Nat}
    (h : DisjointTable writes keep) (i : Fin N) {r : Nat} (hr : r ∈ keep i) :
    freshFrom (writes i) r = true :=
  List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i)) r hr

theorem DisjointTable.ne {N : Nat} {writes keep : Fin N → List Nat}
    (h : DisjointTable writes keep) (i : Fin N) {r k : Nat} (hr : r ∈ keep i)
    (hk : k ∈ writes i) : r ≠ k :=
  fresh_ne (DisjointTable.fresh h i hr) hk

theorem DisjointTable.frame {N : Nat} {writes keep : Fin N → List Nat}
    (h : DisjointTable writes keep) (i : Fin N) {m : List (Nat × Value)}
    (hm : m.map Prod.fst = writes i) {base : Nat → Option Value} {r : Nat}
    (hr : r ∈ keep i) : toRegsOver m base r = base r :=
  toRegsOver_of_fresh (hm ▸ DisjointTable.fresh h i hr)

/-- A Boolean property checked over all of `Fin N` holds at every index. -/
theorem fin_all_of_check {N : Nat} {p : Fin N → Bool}
    (h : (List.finRange N).all p = true) (i : Fin N) : p i = true :=
  List.all_eq_true.mp h i (List.mem_finRange i)

/-! ## 5. Guarded Instructions under a Symbolic Predicate

`@p op` with `t.regs p = some (.pred c)` for an unknown `c : Bool` steps without splitting
on `c`. -/

/-- A guarded local instruction under a symbolic predicate yields an `if` over the two states. -/
theorem execInstr_guarded_ite {A : List Assumption} {L : Launch} {g p : Nat} {neg : Bool}
    {op : Op} {t t1 : TState} {c : Bool}
    (hf : t.fault = none) (hr : t.regs p = some (.pred c)) (hloc : op.isLocal = true)
    (hex : execLocalA A L g t op = .ok t1) :
    execInstr A L g ⟨some (p, neg), op⟩ t = some (if (c != neg) = true then t1 else skip t) := by
  cases hb : (c != neg)
  · simpa using execInstr_guarded_false (A := A) (L := L) (g := g) (op := op) hf hr hb
  · simpa using execInstr_guarded_true hf hr hb hloc hex

/-- A guarded single-destination local instruction (`@p mov d, v`) under a symbolic predicate
writes `d` with `if c != neg then vNew else vOld` (no case split on `c`). -/
theorem execInstr_guarded_sym {A : List Assumption} {L : Launch} {g p : Nat} {neg : Bool}
    {op : Op} {t : TState} {c : Bool} {d : Nat} {vNew vOld : Value}
    (hf : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hr : t.regs p = some (.pred c)) (hloc : op.isLocal = true)
    (hex : execLocalA A L g t op = .ok (PTX.next (setReg t d vNew)))
    (hold : t.regs d = some vOld) :
    execInstr A L g ⟨some (p, neg), op⟩ t =
      some (PTX.next (setReg t d (if (c != neg) = true then vNew else vOld))) := by
  rw [execInstr_guarded_ite hf hr hloc hex]
  cases hb : (c != neg)
  · obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
    simp only at hsub hacc hold; subst hsub hacc
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    simp only [skip, PTX.next, setReg, TState.mk.injEq, true_and, and_true]
    funext x; by_cases hx : x = d
    · subst hx; simp [hold]
    · simp [Function.update, hx]
  · rfl

/-- Push a symbolic `if` through the `Value.bits` constructor (both arms are words). -/
theorem ite_bits {c : Prop} [Decidable c] {w : Nat} {x y : BitVec 64} :
    (if c then Value.bits w x else Value.bits w y) = Value.bits w (if c then x else y) := by
  split <;> rfl

/-- Push a symbolic `if` through the `Value.pred` constructor. -/
theorem ite_pred {c : Prop} [Decidable c] {x y : Bool} :
    (if c then Value.pred x else Value.pred y) = Value.pred (if c then x else y) := by
  split <;> rfl

/-- A head assumption whose local rule fires (and no assumption claims a segment) decides
`execLocalA` (custom kernel `localRule`s such as pointer-XOR `sharedBits` or `narrow`). -/
theorem execLocalA_cons_localRule {a : Assumption} {A : List Assumption} {L : Launch} {g : Nat}
    {t : TState} {op : Op} {r : Exec TState}
    (hseg : ∀ a' ∈ a :: A, a'.segmentRule L g t = none)
    (hloc : a.localRule L g t op = some r) :
    execLocalA (a :: A) L g t op = r := by
  rw [execLocalA_noSegment hseg]
  simp [execLocalRule, hloc]

/-- `execInstr_guarded_sym` on an explicit overlay state, in overlay normal form. -/
theorem execInstr_guarded_sym_mk {A : List Assumption} {L : Launch} {g p pc : Nat} {neg : Bool}
    {op : Op} {m : List (Nat × Value)} {base : Nat → Option Value} {cf : Option Bool}
    {c : Bool} {d : Nat} {vNew vOld : Value}
    (hr : toRegsOver m base p = some (.pred c)) (hloc : op.isLocal = true)
    (hex : execLocalA A L g ⟨pc, toRegsOver m base, cf, 0, [], none⟩ op =
      .ok (PTX.next (setReg ⟨pc, toRegsOver m base, cf, 0, [], none⟩ d vNew)))
    (hold : toRegsOver m base d = some vOld) :
    execInstr A L g ⟨some (p, neg), op⟩ ⟨pc, toRegsOver m base, cf, 0, [], none⟩ =
      some ⟨pc + 1, toRegsOver (insReg d (if (c != neg) = true then vNew else vOld) m) base,
        cf, 0, [], none⟩ := by
  rw [execInstr_guarded_sym rfl rfl rfl hr hloc hex hold]
  simp only [setReg_mk_toRegsOver, next_mk]

end PTX.V5.Cert

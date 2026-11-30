-- SPDX-License-Identifier: Apache-2.0
module

public import Core.Source.Instr
public import Lemmas.V5.Cert.CodeCert
public import Tactics.KernelRfl

@[expose] public section

/-! # Generic shard-local code and register lookup

A generated `Cert/Shard<k>.lean` proves `shardCode_ok : checkCodeSlice K base shardCode` once by
`kernel_rfl`. Every later code fact about a PC in `[base, base + shardCode.length)` reduces to a
lookup in `shardCode` alone, never in the whole `K.code`:

* a concrete PC: `shard_code shardCode_ok (by kernel_rfl) : K.code[pc]? = some ins`;
* a table of PCs: `shard_table shardCode_ok (by kernel_rfl) : checkCodeTable K entries`;
* a family `pc : Fin N → Nat` of unrolled copies:
  `shard_code_fin shardCode_ok (by kernel_rfl) i : K.code[pc i]? = some (ins i)`;
* the `k`-th destination register at a PC, concrete or over `Fin N`:
  `shard_reg_eq shardCode_ok (by kernel_rfl)` or
  `shard_reg_fin shardCode_ok (by revert i; decide +kernel)` (`Option Nat` is decidable, whereas
  `Instr` is not, so instruction families are checked as one list equation by `kernel_rfl`).

The tactics `shard_lookup` and `shard_lookup_fin` package the first and third forms. -/

namespace PTX.V5.Cert
open PTX

/-! ## 1. Shard-local lookup functions -/

/-- The instruction at absolute PC `pc` of a shard starting at `base`, if inside the shard. -/
def shardInstr (shard : List Instr) (base pc : Nat) : Option Instr :=
  if base ≤ pc then shard[pc - base]? else none

/-- The `k`-th destination register (`instrWrites`) of the instruction at absolute PC `pc`. -/
def shardReg (shard : List Instr) (base pc k : Nat) : Option Nat :=
  (shardInstr shard base pc).bind fun ins => (instrWrites ins)[k]?

/-- The `k`-th source register (`instrReads`, guard first) of the instruction at `pc`. -/
def shardSrcReg (shard : List Instr) (base pc k : Nat) : Option Nat :=
  (shardInstr shard base pc).bind fun ins => (instrReads ins)[k]?

/-- A sparse `(pc, ins)` table checked against the shard alone (one `kernel_rfl`). -/
def checkSliceAt (shard : List Instr) (base : Nat) (entries : List (Nat × Instr)) : Prop :=
  entries.map (fun e => shardInstr shard base e.1) = entries.map (fun e => some e.2)

/-- A `Fin N`-indexed family of unrolled instructions checked against the shard (one
`kernel_rfl`). -/
def checkSliceFin {N : Nat} (shard : List Instr) (base : Nat) (pc : Fin N → Nat)
    (ins : Fin N → Instr) : Prop :=
  (List.finRange N).map (fun i => shardInstr shard base (pc i)) =
    (List.finRange N).map (fun i => some (ins i))

/-! ## 2. Soundness against `checkCodeSlice` -/

variable {K : Kernel} {base : Nat} {shard : List Instr}

/-- A shard lookup is a lookup in the whole kernel. -/
theorem shard_code (hs : checkCodeSlice K base shard) {pc : Nat} {ins : Instr}
    (h : shardInstr shard base pc = some ins) : K.code[pc]? = some ins := by
  unfold shardInstr at h
  split at h
  · rename_i hle
    have hc := codeSlice_at hs h
    rwa [Nat.add_sub_cancel' hle] at hc
  · cases h

theorem shard_table (hs : checkCodeSlice K base shard) {entries : List (Nat × Instr)}
    (h : checkSliceAt shard base entries) : checkCodeTable K entries := by
  induction entries with
  | nil => rfl
  | cons e es ih =>
    simp only [checkSliceAt, List.map_cons, List.cons.injEq] at h
    simp only [checkCodeTable, List.map_cons, List.cons.injEq]
    exact ⟨shard_code hs h.1, ih h.2⟩

theorem shard_table_at (hs : checkCodeSlice K base shard) {entries : List (Nat × Instr)}
    (h : checkSliceAt shard base entries) {i pc : Nat} {ins : Instr}
    (hi : entries[i]? = some (pc, ins)) : K.code[pc]? = some ins :=
  codeTable_at (shard_table hs h) hi

theorem shardInstr_fin {N : Nat} {pc : Fin N → Nat} {ins : Fin N → Instr}
    (h : checkSliceFin shard base pc ins) (i : Fin N) :
    shardInstr shard base (pc i) = some (ins i) := by
  have hm := congrArg (·[(i : Nat)]?) h
  simpa [List.getElem?_map] using hm

/-- Every member of an unrolled family is a lookup in the whole kernel. -/
theorem shard_code_fin (hs : checkCodeSlice K base shard) {N : Nat} {pc : Fin N → Nat}
    {ins : Fin N → Instr} (h : checkSliceFin shard base pc ins) (i : Fin N) :
    K.code[pc i]? = some (ins i) :=
  shard_code hs (shardInstr_fin h i)

/-- The `k`-th destination register named in the shard is the one in the kernel. -/
theorem shard_reg_eq (hs : checkCodeSlice K base shard) {pc k r : Nat}
    (h : shardReg shard base pc k = some r) :
    ∃ ins, K.code[pc]? = some ins ∧ (instrWrites ins)[k]? = some r := by
  unfold shardReg at h
  cases hi : shardInstr shard base pc with
  | none => simp [hi] at h
  | some ins => exact ⟨ins, shard_code hs hi, by simpa [hi] using h⟩

theorem shard_src_reg_eq (hs : checkCodeSlice K base shard) {pc k r : Nat}
    (h : shardSrcReg shard base pc k = some r) :
    ∃ ins, K.code[pc]? = some ins ∧ (instrReads ins)[k]? = some r := by
  unfold shardSrcReg at h
  cases hi : shardInstr shard base pc with
  | none => simp [hi] at h
  | some ins => exact ⟨ins, shard_code hs hi, by simpa [hi] using h⟩

/-- Register facts over an unrolled family (decidable; prove `h` by `decide +kernel`). -/
theorem shard_reg_fin (hs : checkCodeSlice K base shard) {N : Nat} {pc : Fin N → Nat}
    {k : Nat} {r : Fin N → Nat} (h : ∀ i, shardReg shard base (pc i) k = some (r i))
    (i : Fin N) : ∃ ins, K.code[pc i]? = some ins ∧ (instrWrites ins)[k]? = some (r i) :=
  shard_reg_eq hs (h i)

/-- Pin the instruction at `pc` once its destination register is known. -/
theorem shard_reg_of_code {pc k r : Nat} {ins : Instr} (hc : shardInstr shard base pc = some ins)
    (hr : (instrWrites ins)[k]? = some r) : shardReg shard base pc k = some r := by
  simp [shardReg, hc, hr]

/-! ## 3. Tactics -/

/-- `shard_lookup h` closes `K.code[pc]? = some ins` from `h : checkCodeSlice K base shard`,
checking the shard lookup by one `kernel_rfl`. -/
macro "shard_lookup " h:term : tactic =>
  `(tactic| exact PTX.V5.Cert.shard_code $h (by kernel_rfl))

/-- `shard_lookup_fin h` closes `∀ i, K.code[pc i]? = some (ins i)` for a `Fin N` family by one
`kernel_rfl` over the whole family (`revert i` first if `i` is already introduced). -/
macro "shard_lookup_fin " h:term : tactic =>
  `(tactic| exact PTX.V5.Cert.shard_code_fin $h (by kernel_rfl))

end PTX.V5.Cert

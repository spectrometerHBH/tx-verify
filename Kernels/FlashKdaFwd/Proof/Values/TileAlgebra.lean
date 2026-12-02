-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.FlashKdaFwd.Proof.Values.Sites
public import Kernels.FlashKdaFwd.Proof.Ref.Thread_DataLib
public import Kernels.FlashKdaFwd.Math.Batches
public import Kernels.FlashKdaFwd.Math.Fragments
public import Kernels.FlashKdaFwd.Spec
public import Kernels.FlashKdaFwd.Proof.Values.Contract
import Lemmas.V5.SiteStep.Matrix

section

public section

/-!
# Register tables across runs of scalar instructions, and across tiles

`Forms.lean` moves a register table (`Table`: the data registers live at a program point, each
with its form) across one event. This file adds what the later phases of a tile need.

* **Runs.** After some events the thread machine executes a *run*: a straight piece of scalar
  instructions that it evaluates in one go. The generated run gives the registers it leaves as
  a list `F` of pairs (register, value) (`Run.r<pc>_facts<k>`), computed from the register file
  `V` before the run. `Table.Outs x w l F O` says the listed values satisfy the forms of the
  table `O`; `Table.run_step` then gives the table after the run from the table `M` before it:
  each entry of the new table is an output of the run or an entry of `M` at a register the run
  does not list (`Table.covers`: every listed register has an entry in `O`).
  `Table.holds_valueOf` reads the inputs of a run off a table: the machine's register file
  `valueOf d` agrees with the data slots `d.x` on *opaque* registers (`isOpaque`: the registers
  whose values the machine does not track as integers).
* **`Table.frame`**: a table is untouched by writes to registers it does not list.
* **`AllOf`**: a statement for each element of a literal list, as a conjunction that a generated
  proof builds element by element.
* **The next tile.** `Chain xs tiles` says the FP32 state that tile `b + 1` starts from is the
  state tile `b` ends with (`Math.Fragments.stateAfter`), for the tiles `b < tiles`; then a
  carry register that holds its updated entry for tile `b` (form `regC (nextState …)`) holds its
  carry for tile `b + 1` (form `carry …`): `carry_next`, and `Table.next_holds` for a whole table
  (`Table.nextOf` is the Boolean check that the second table is the first with the forms
  renamed).
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Values
open PTX PTX.PCC PTX.WarpMatrix
open PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Math.Fragments

noncomputable section

/-! ## The outputs of a run -/

/-- The run's result list `F` gives each register of `O` a value that satisfies its form. -/
@[expose]
def Table.Outs (x : Inputs) (w l : ℕ) (F : List (ℕ × Value)) : Table → Prop
  | [] => True
  | p :: O => (∃ v, F.lookup p.1 = some v ∧ p.2.Holds x w l v) ∧ Table.Outs x w l F O

theorem Table.Outs.mem {x : Inputs} {w l : ℕ} {F : List (ℕ × Value)} :
    ∀ {O : Table}, Table.Outs x w l F O →
      ∀ p ∈ O, ∃ v, F.lookup p.1 = some v ∧ p.2.Holds x w l v
  | [], _, p, hp => by cases hp
  | q :: O, h, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact h.1
    · exact Table.Outs.mem h.2 p hp'

theorem Table.Outs.nil {x : Inputs} {w l : ℕ} {F : List (ℕ × Value)} : Table.Outs x w l F [] :=
  trivial

theorem Table.Outs.cons {x : Inputs} {w l : ℕ} {F : List (ℕ × Value)} {r : ℕ} {f : Form}
    {O : Table} {v : Value} (hv : F.lookup r = some v) (hf : f.Holds x w l v)
    (hO : Table.Outs x w l F O) : Table.Outs x w l F ((r, f) :: O) :=
  ⟨⟨v, hv, hf⟩, hO⟩

/-- Every register of `ks` has an entry in `O`. -/
@[expose]
def Table.covers (O : Table) (ks : List ℕ) : Bool := ks.all fun r => O.any fun q => q.1 == r

/-- **A table across a run.** `val` is the slot file before the run (it satisfies `M`), `F` the
run's result list, whose registers are `ks`. The table `T'` holds afterwards when each of its
entries is an output of the run (an entry of `O`) or an entry of `M` at a register that is not
in `O`, and `O` covers `ks`. -/
theorem Table.run_step {T' M O : Table} {x : Inputs} {w l : ℕ} {val : ℕ → Value}
    {F : List (ℕ × Value)} (hM : M.Holds x w l val) (hO : Table.Outs x w l F O) {ks : List ℕ}
    (hks : F.map Prod.fst = ks) (hcov : O.covers ks = true)
    (hsub : Table.sub T' M O = true) : T'.Holds x w l (valueEx val F) := by
  intro p hp
  rcases Table.mem_of_sub hsub p hp with h | ⟨hk, h⟩
  · obtain ⟨v, hv, hf⟩ := hO.mem p h
    have hval : valueEx val F p.1 = v := by simp only [valueEx, hv, Option.getD_some]
    rw [hval]
    exact hf
  · have hk' : p.1 ∉ F.map Prod.fst := by
      rw [hks]
      intro hm
      obtain ⟨q, hq, hq1⟩ := List.any_eq_true.mp (List.all_eq_true.mp hcov _ hm)
      exact hk (List.mem_map.mpr ⟨q, hq, by simpa using hq1⟩)
    rw [Thread.valueEx_of_not_mem hk']
    exact hM p h

/-- Every entry of `I` is an entry of `M` at an opaque register. -/
@[expose]
def Table.readable (I M : Table) : Bool := I.all fun p => M.has p.1 p.2 && isOpaque p.1

/-- **The inputs of a run.** The register file of a state whose slots satisfy `M` satisfies
every table of opaque registers of `M`. -/
theorem Table.holds_valueOf {I M : Table} {x : Inputs} {w l : ℕ} {d : D}
    (hM : M.Holds x w l d.x) (hI : I.readable M = true) : I.Holds x w l (valueOf d) := by
  intro p hp
  have h := List.all_eq_true.mp hI p hp
  simp only [Bool.and_eq_true] at h
  rw [valueOf_opaque h.2]
  exact hM.get h.1

/-- **A table is untouched by writes to other registers.** -/
theorem Table.frame {T : Table} {x : Inputs} {w l : ℕ} {val : ℕ → Value}
    {E : List (ℕ × Value)} (hT : T.Holds x w l val) {ks : List ℕ} (hks : E.map Prod.fst = ks)
    (hd : (T.all fun p => !ks.contains p.1) = true) : T.Holds x w l (valueEx val E) := by
  intro p hp
  have h := List.all_eq_true.mp hd p hp
  have hk : p.1 ∉ E.map Prod.fst := by
    rw [hks]
    simpa using h
  rw [Thread.valueEx_of_not_mem hk]
  exact hT p hp

/-! ## A statement for each element of a literal list -/

/-- `P` holds of every element of the list, as a conjunction. -/
@[expose]
def AllOf {α : Type} (P : α → Prop) : List α → Prop
  | [] => True
  | a :: as => P a ∧ AllOf P as

theorem AllOf.mem {α : Type} {P : α → Prop} : ∀ {as : List α}, AllOf P as → ∀ a ∈ as, P a
  | [], _, a, ha => by cases ha
  | b :: as, h, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact h.1
    · exact AllOf.mem h.2 a ha'

/-! ## The carries of the next tile -/

/-- **The tiles form a chain**: the FP32 state that tile `b + 1` starts from is the state that
tile `b` ends with, for the 128 key features and the 128 value channels and each of the `tiles`
tiles of the sequence (the family's entry number `tiles` is then the final state). -/
@[expose]
def Chain (xs : ℕ → Inputs) (tiles : ℕ) : Prop :=
  ∀ b < tiles, ∀ k ch, k < 128 → ch < 128 → (xs (b + 1)).carry k ch = stateAfter (xs b) k ch

/-- A carry register after its fused multiply-add of the tile holds its carry of the next
tile. -/
theorem carry_next {x x' : Inputs}
    (h : ∀ k ch, k < 128 → ch < 128 → x'.carry k ch = stateAfter x k ch) {w l m bi q r : ℕ}
    (hw : w < 4) (hl : l < 32) (hm : m < 8) (hbi : bi < 2) (hq : q < 2) (hr : r < 4)
    {v : Value} (hv : (Form.regC (.nextState bi q m) r).Holds x w l v) :
    (Form.carry m bi q r).Holds x' w l v := by
  have e : v = Value.float .f32
      (nextState x (halfBase w bi q) m (cRow l r) (cCol l r)) := hv
  have hc : cRow l r < 16 := by unfold cRow; omega
  have hcc : cCol l r < 8 := by unfold cCol; omega
  have hb : halfBase w bi q = 16 * (2 * w + bi) + 8 * q := rfl
  have key := h (16 * m + cRow l r) (halfBase w bi q + cCol l r) (by omega) (by rw [hb]; omega)
  rw [stateAfter, show 8 * ((halfBase w bi q + cCol l r) / 8) = halfBase w bi q by rw [hb]; omega,
    show (16 * m + cRow l r) / 16 = m by omega,
    show (16 * m + cRow l r) % 16 = cRow l r by omega,
    show (halfBase w bi q + cCol l r) % 8 = cCol l r by rw [hb]; omega] at key
  change v = _
  rw [key]
  exact e

/-- The form of a register at the start of the next tile, for the registers that live across
the tile boundary: an updated carry becomes the carry of the next tile (with the index bounds
of a real carry register). -/
@[expose]
def Form.next : Form → Option Form
  | .regC (.nextState bi q m) r =>
    if m < 8 ∧ bi < 2 ∧ q < 2 ∧ r < 4 then some (.carry m bi q r) else none
  | _ => none

/-- Every entry of `T0` is an entry of `T` with the form of the next tile. -/
@[expose]
def Table.nextOf (T T0 : Table) : Bool :=
  T0.all fun p => T.any fun q => q.1 == p.1 && decide (q.2.next = some p.2)

/-- **A table at the start of the next tile.** -/
theorem Table.next_holds {T T0 : Table} {x x' : Inputs} {w l : ℕ} {val : ℕ → Value}
    (h : ∀ k ch, k < 128 → ch < 128 → x'.carry k ch = stateAfter x k ch) (hw : w < 4)
    (hl : l < 32) (hT : T.Holds x w l val) (hn : T.nextOf T0 = true) : T0.Holds x' w l val := by
  intro p hp
  obtain ⟨q, hq, hqp⟩ := List.any_eq_true.mp (List.all_eq_true.mp hn p hp)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hqp
  have hv := hT q hq
  rw [hqp.1] at hv
  obtain ⟨r, f⟩ := p
  obtain ⟨r', f'⟩ := q
  simp only at hqp hv ⊢
  cases f' with
  | regC M c =>
    cases M with
    | nextState bi q' m =>
      simp only [Form.next] at hqp
      split_ifs at hqp with hb
      · have e := Option.some.inj hqp.2
        rw [← e]
        exact carry_next h hw hl hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 hv
      · exact hqp.2.elim
    | _ => simp [Form.next] at hqp
  | _ => simp [Form.next] at hqp

end

end PTX.Kernels.FlashKdaFwd.Proof.Values

end

public section

/-!
# The real arrays of a tile, from the launch

The value induction speaks of the real arrays of each tile as a family
`xs : ℕ → Math.Fragments.Inputs`. This file defines the family that the kernel's precondition
(`Pre P L mem0`) determines for the thread block of sequence `s` and head `h`:
`tileInputs P mem0 s h b` for tile `b`.

* The six workspace arrays are the numbers `P.tile s h b` (zero outside their index ranges).
* `value` and `logit` are what launch memory holds at the rows the tile's tensor loads read:
  row `t` of the tile is the global token `firstToken P.length s + 16 * b + t`, and its element
  is the number of the bfloat16 bit pattern stored there (`bf16Num`), or zero when the load is
  past the end of its array: for `v` (token-major) when the token is past the end of the packed
  batch (`P.total`); for `beta` (a flat `[H, T_total]` array) when the flat index
  `h * P.total + token` is past `P.heads * P.total`, so that a padding row past the end of the
  batch reads the first tokens of the next head. For the tokens of the sequence these are
  `P.value s h (16 * b + t)` and `P.betaLogit s h (16 * b + t)`; the padding rows of a partial
  tile hold the numbers of the tokens that follow the sequence.
* `copy` and `carry`, the two views of the state before the tile, are both the real state after
  the tokens before the tile (`tileState`: `P.state` after `min (16 * b) (P.length s)` tokens;
  the bound makes tile number `tiles (P.length s)` the final state).
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Values
open PTX
open PTX.Kernels.FlashKdaFwd.Math.Fragments
open PTX.Kernels.FlashKdaFwd.Recurrence (firstToken)

noncomputable section

/-- The number of the finite bfloat16 bit pattern that launch memory holds at `l` (zero when
the two bytes there are no such pattern). -/
@[expose]
def bf16Num (m : Mem0) (l : Loc) : ℝ :=
  open Classical in if h : ∃ x : ℝ, bf16Bits m l x then h.choose else 0

/-- The state of sequence `s` and head `h` before tile `b`, as `[key feature][value channel]`
(zero outside the 128 × 128 entries). -/
@[expose]
def tileState (P : Params) (s h b : ℕ) (k ch : ℕ) : ℝ :=
  if hk : k < 128 ∧ ch < 128 then
    P.state s h ⟨ch, hk.2⟩ (min (16 * b) (P.length s)) ⟨k, hk.1⟩
  else 0

/-- **The real arrays of tile `b`** of sequence `s` and head `h`. -/
@[expose]
def tileInputs (P : Params) (mem0 : Mem0) (s h b : ℕ) : Inputs :=
  Inputs.ofTile (P.tile s h b)
    (fun t ch =>
      if hc : firstToken P.length s + 16 * b + t < P.total ∧ ch < 128 then
        bf16Num mem0 (P.valueLoc (firstToken P.length s + 16 * b + t) h ⟨ch, hc.2⟩)
      else 0)
    (fun t =>
      if h * P.total + (firstToken P.length s + 16 * b + t) < P.heads * P.total then
        bf16Num mem0 (P.logitLoc h (firstToken P.length s + 16 * b + t))
      else 0)
    (tileState P s h b) (tileState P s h b)

end

end PTX.Kernels.FlashKdaFwd.Proof.Values

/-!
# The real arrays of the tiles compute the specified result

Real numbers only: no machine state occurs here. From the kernel's
precondition `Pre P L mem0` (the launch `L` and the memory `mem0` before it, described by the
parameters `P`), `tileInputs P mem0 s h b` gives the real arrays read by tile `b` of sequence
`s` and head `h`. This file proves that these arrays are a chain of tiles whose outputs and final
state are the numbers the postcondition names.

Words. A *tile* is 16 consecutive tokens of one sequence, its *rows*. A sequence of
`P.length s` tokens has `tiles (P.length s)` tiles; row `t` of tile `b` is the token
`16 * b + t`. The row is *live* when that token exists (`16 * b + t < P.length s`) and a
*padding* row otherwise; `liveRows (P.length s) b` is the number of live rows of tile `b`. A
*key feature* is one of the 128 coordinates of a key and a *value channel* one of the 128
coordinates of a value; the state is a 128 × 128 array `[key feature][value channel]`.

Names of the specification (`Spec.lean`): `P.value`, `P.betaLogit` and `P.initial` are the
values, the gate logits and the initial state that the launch memory holds; `P.tile s h b` are
the numbers the workspace holds for tile `b`; `P.tokens s h v` is the token stream of value
channel `v`, `P.state s h v n` the state row of that channel after `n` tokens and
`P.output s h n v` the output of token `n`.

Names of `Math/Fragments.lean`: `Inputs` is the record of the real arrays of one tile, with the
fields `value` (`[row][value channel]`), `logit` (the gate logit of each row), `copy` and
`carry` (the two views of the state before the tile); `x.Holds w` says the six workspace arrays
of `x` are those of the tile `w`; `outputs x t ch` is the output the tile computes for row `t`
and channel `ch`, and `stateAfter x k ch` the state entry of key feature `k` and channel `ch`
that it leaves. `Recurrence.Tile.apply w` is the same computation for one channel: from the
state row, the values and the gate strengths of the 16 rows (`column`, `values` and
`strengths` of an `Inputs`) it gives the 16 outputs and the state row after the tile.
`Math.Run.carry` is the state row that enters each tile when `Tile.apply` is iterated from the
initial state.

## Results

* `bf16Num_eq`: `bf16Num m l`, the number of the bfloat16 bit pattern that `m` holds at `l`, is
  `x` when the precondition says the two bytes there are a pattern of `x` (`bf16Bits m l x`).
  The reason is `bf16Bits_unique`: two bytes hold one pattern.
* `tileInputs_holds`, `tileInputs_copy`: the workspace arrays are those of `P.tile s h b`, and
  the two views of the state are equal.
* `tileInputs_value`, `tileInputs_logit`: in a live row the value and the gate logit are the
  specification's `P.value` and `P.betaLogit` of the token.
* `tileInputs_first`, `tileInputs_last`: the state before tile `0` is the initial state
  `P.initial`, and the state before tile number `tiles (P.length s)`, which is no tile of the
  sequence, is the final state `P.state … (P.length s)`.
* `tileState_run`: the state before tile `b` (`tileState`, the specification's state after the
  tokens before the tile) is `Math.Run.carry` of the tiles `P.tile s h`. This is
  `Math.Run.carry_eq`, the theorem that a chain of prepared tiles follows the token-by-token
  recurrence; the field `prepared` of the precondition supplies its first hypothesis (the
  workspace numbers are what the preparation kernel computes from the tokens of the tile). Its
  other two hypotheses constrain the values and the gate strengths in the live rows only, so
  the numbers `tileInputs` has in the padding rows of a partial tile do not matter.
* `tileInputs_chain`: the family is a chain (`Chain` of `Tables.lean`): the state before tile
  `b + 1` is `stateAfter` of tile `b`.
* `tileInputs_output`: the output of a live row is the specification's `P.output`.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Values
open PTX
open PTX.Kernels.FlashKdaFwd.Math.Fragments
open PTX.Kernels.FlashKdaFwd.Recurrence (tiles firstToken liveRows cursor strength)

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {s h b t k ch : ℕ}

/-! ## The number of a stored bit pattern -/

/-- The two bytes at a location are the bfloat16 pattern of at most one number: byte 0 names the
16-bit integer it is a byte of, a pattern below `65536` is determined by that integer, and the
pattern determines the number. -/
theorem bf16Bits_unique {m : Mem0} {l : Loc} {x y : ℝ} (hx : bf16Bits m l x)
    (hy : bf16Bits m l y) : x = y := by
  obtain ⟨n, hn, q, hq, rfl, hb⟩ := hx
  obtain ⟨n', hn', q', hq', rfl, hb'⟩ := hy
  have h0 := (hb 0 (by norm_num)).symm.trans (hb' 0 (by norm_num))
  have hv : Value.bits 16 (BitVec.ofNat 64 n) = Value.bits 16 (BitVec.ofNat 64 n') :=
    (Prod.mk.inj (Option.some.inj (Option.some.inj h0))).1
  have hbv : BitVec.ofNat 64 n = BitVec.ofNat 64 n' := by injection hv
  have hnn : n = n' := by
    have e := congrArg BitVec.toNat hbv
    simp only [BitVec.toNat_ofNat] at e
    omega
  subst hnn
  rw [hq] at hq'
  rw [Option.some.inj hq']

/-- **The number of a stored pattern.** When the two bytes at `l` are the bfloat16 pattern of
`x`, the number `bf16Num m l` read off them is `x`. -/
theorem bf16Num_eq {m : Mem0} {l : Loc} {x : ℝ} (hx : bf16Bits m l x) : bf16Num m l = x := by
  have hex : ∃ y : ℝ, bf16Bits m l y := ⟨x, hx⟩
  rw [bf16Num, dite_eq_left hex]
  exact bf16Bits_unique hex.choose_spec hx

/-! ## The arrays of one tile -/

/-- The workspace arrays of `tileInputs P mem0 s h b` are those of the tile `P.tile s h b`. -/
theorem tileInputs_holds (P : Params) (mem0 : Mem0) (s h b : ℕ) :
    (tileInputs P mem0 s h b).Holds (P.tile s h b) :=
  Inputs.ofTile_holds ..

/-- The two views of the state before a tile are the same numbers. -/
theorem tileInputs_copy (P : Params) (mem0 : Mem0) (s h b : ℕ) :
    (tileInputs P mem0 s h b).copy = (tileInputs P mem0 s h b).carry :=
  rfl

/-- The state before tile `b`, at a key feature and a value channel below 128. -/
theorem tileState_eq (P : Params) (s h b : ℕ) (hk : k < 128) (hch : ch < 128) :
    tileState P s h b k ch = P.state s h ⟨ch, hch⟩ (min (16 * b) (P.length s)) ⟨k, hk⟩ :=
  dite_eq_left ⟨hk, hch⟩

/-- **The state before the first tile** is the initial state. -/
theorem tileInputs_first (P : Params) (mem0 : Mem0) (s h : ℕ) (hk : k < 128) (hch : ch < 128) :
    (tileInputs P mem0 s h 0).carry k ch = P.initial s h ⟨ch, hch⟩ ⟨k, hk⟩ := by
  change tileState P s h 0 k ch = _
  rw [tileState_eq P s h 0 hk hch, Nat.mul_zero, Nat.zero_min]
  rfl

/-- **The state after the last tile** (the carry of the family's entry number
`tiles (P.length s)`) is the state after all tokens of the sequence. -/
theorem tileInputs_last (P : Params) (mem0 : Mem0) (s h : ℕ) (hk : k < 128) (hch : ch < 128) :
    (tileInputs P mem0 s h (tiles (P.length s))).carry k ch =
      P.state s h ⟨ch, hch⟩ (P.length s) ⟨k, hk⟩ := by
  change tileState P s h (tiles (P.length s)) k ch = _
  rw [tileState_eq P s h _ hk hch, min_eq_right (by unfold tiles; omega)]

/-- A token of sequence `s` is a token of the packed batch. -/
theorem token_lt_total (hs : s < P.sequences) (ht : 16 * b + t < P.length s) :
    firstToken P.length s + 16 * b + t < P.total := by
  have e := Math.Batches.token_lt_end P.length hs ht
  change firstToken P.length s + 16 * b + t < firstToken P.length P.sequences
  omega

/-- **The values of a live row** are the specification's values of its token. -/
theorem tileInputs_value (hpre : Pre P L mem0) (hs : s < P.sequences) (hh : h < P.heads)
    (ht : 16 * b + t < P.length s) (hch : ch < 128) :
    (tileInputs P mem0 s h b).value t ch = P.value s h (16 * b + t) ⟨ch, hch⟩ := by
  change (if hc : firstToken P.length s + 16 * b + t < P.total ∧ ch < 128 then
    bf16Num mem0 (P.valueLoc (firstToken P.length s + 16 * b + t) h ⟨ch, hc.2⟩) else 0) = _
  rw [dite_eq_left ⟨token_lt_total hs ht, hch⟩]
  have e := hpre.values s hs h hh (16 * b + t) ht ⟨ch, hch⟩
  rw [← Nat.add_assoc] at e
  exact bf16Num_eq e

/-- **The gate logit of a live row** is the specification's gate logit of its token. -/
theorem tileInputs_logit (hpre : Pre P L mem0) (hs : s < P.sequences) (hh : h < P.heads)
    (ht : 16 * b + t < P.length s) :
    (tileInputs P mem0 s h b).logit t = P.betaLogit s h (16 * b + t) := by
  change (if h * P.total + (firstToken P.length s + 16 * b + t) < P.heads * P.total then
    bf16Num mem0 (P.logitLoc h (firstToken P.length s + 16 * b + t)) else 0) = _
  have hflat : h * P.total + (firstToken P.length s + 16 * b + t) < P.heads * P.total :=
    calc _ < h * P.total + P.total := by have := token_lt_total hs ht; omega
      _ = (h + 1) * P.total := (Nat.succ_mul _ _).symm
      _ ≤ P.heads * P.total := Nat.mul_le_mul_right _ hh
  rw [ite_eq_left hflat]
  have e := hpre.logits s hs h hh (16 * b + t) ht
  rw [← Nat.add_assoc] at e
  exact bf16Num_eq e

/-! ## The chain of tiles -/

/-- A row below the number of live rows of tile `b` is a token of the sequence. -/
theorem live_token {total : ℕ} (ht : t < liveRows total b) : 16 * b + t < total := by
  unfold liveRows cursor at ht
  omega

/-- In the live rows of every tile the values of channel `ch` are those of the token stream
`P.tokens s h ch`: the second hypothesis of the theorems of `Math/Run.lean`. -/
theorem tileInputs_values (hpre : Pre P L mem0) (hs : s < P.sequences) (hh : h < P.heads)
    (hch : ch < 128) (b : ℕ) (t : Fin 16) (ht : t.val < liveRows (P.length s) b) :
    values (tileInputs P mem0 s h b) ch t = (P.tokens s h ⟨ch, hch⟩).value (16 * b + t.val) :=
  tileInputs_value hpre hs hh (live_token ht) hch

/-- In the live rows of every tile the gate strengths are those of the token stream: the third
hypothesis of the theorems of `Math/Run.lean`. -/
theorem tileInputs_strengths (hpre : Pre P L mem0) (hs : s < P.sequences) (hh : h < P.heads)
    (v : Fin 128) (b : ℕ) (t : Fin 16) (ht : t.val < liveRows (P.length s) b) :
    strengths (tileInputs P mem0 s h b) t = (P.tokens s h v).strength (16 * b + t.val) :=
  congrArg strength (tileInputs_logit hpre hs hh (live_token ht))

/-- **The state before tile `b` is the carry of the chain of tiles.** For a value channel `ch`
and `b ≤ tiles (P.length s)`, the specification's state after the tokens before tile `b` is the
state `Math.Run.carry` that enters tile `b` when the tiles `P.tile s h` are applied in order to
the initial state, with the values and gate strengths of `tileInputs`. -/
theorem tileState_run (hpre : Pre P L mem0) (hs : s < P.sequences) (hh : h < P.heads)
    (hch : ch < 128) (hb : b ≤ tiles (P.length s)) :
    column (tileState P s h b) ch =
      Math.Run.carry (P.tile s h) (fun b => values (tileInputs P mem0 s h b) ch)
        (fun b => strengths (tileInputs P mem0 s h b)) (P.initial s h ⟨ch, hch⟩) b := by
  rw [Math.Run.carry_eq (fun b hb => hpre.prepared s hs h hh b hb ⟨ch, hch⟩)
    (tileInputs_values hpre hs hh hch) (tileInputs_strengths hpre hs hh ⟨ch, hch⟩) _ hb]
  funext k
  exact tileState_eq P s h b k.isLt hch

/-- **The tiles form a chain.** For every tile `b` of the sequence, the state before tile
`b + 1` is the state tile `b` leaves (`stateAfter`), at the 128 key features and the 128 value
channels. -/
theorem tileInputs_chain (hpre : Pre P L mem0) (hs : s < P.sequences) (hh : h < P.heads) :
    Chain (fun b => tileInputs P mem0 s h b) (tiles (P.length s)) := by
  intro b hb k ch hk hch
  have e : stateAfter (tileInputs P mem0 s h b) k ch = _ :=
    stateAfter_eq (tileInputs_holds P mem0 s h b) (ch := ch) (fun _ => rfl) ⟨k, hk⟩
  have h1 := congrFun (tileState_run (mem0 := mem0) hpre hs hh hch (Nat.succ_le_of_lt hb)) ⟨k, hk⟩
  have h0 := tileState_run (mem0 := mem0) hpre hs hh hch hb.le
  change column (tileState P s h (b + 1)) ch ⟨k, hk⟩ = stateAfter (tileInputs P mem0 s h b) k ch
  rw [e, h1]
  change ((P.tile s h b).apply (Math.Run.carry _ _ _ _ b) _ _).2 ⟨k, hk⟩ =
    ((P.tile s h b).apply (column (tileState P s h b) ch) _ _).2 ⟨k, hk⟩
  rw [h0]

/-- **The outputs of a tile.** For a live row `t` of tile `b` (a row `t < 16` whose token
`16 * b + t` is a token of the sequence) and a value channel `ch`, the output the tile computes
is the specification's output of that token. -/
theorem tileInputs_output (hpre : Pre P L mem0) (hs : s < P.sequences) (hh : h < P.heads)
    (ht : t < 16) (hlive : 16 * b + t < P.length s) (hch : ch < 128) :
    outputs (tileInputs P mem0 s h b) t ch = P.output s h (16 * b + t) ⟨ch, hch⟩ := by
  have hb : b < tiles (P.length s) := by unfold tiles; omega
  have e : outputs (tileInputs P mem0 s h b) t ch = _ :=
    outputs_eq (tileInputs_holds P mem0 s h b) (ch := ch) (fun _ => rfl) ⟨t, ht⟩
  rw [e]
  change ((P.tile s h b).apply (column (tileState P s h b) ch) _ _).1 ⟨t, ht⟩ = _
  rw [tileState_run (mem0 := mem0) hpre hs hh hch hb.le]
  exact Math.Run.tile_output (fun b hb => hpre.prepared s hs h hh b hb ⟨ch, hch⟩)
    (tileInputs_values hpre hs hh hch) (tileInputs_strengths hpre hs hh ⟨ch, hch⟩) _ ⟨t, ht⟩
    (by unfold liveRows cursor; change t < _; omega)

end

end PTX.Kernels.FlashKdaFwd.Proof.Values

end

end

section

public section

/-!
# Steps of the value induction, over the generated thread machine

The lemmas the generated per-site steps (`Proof/Values/Gen/Steps.lean`) apply. A compute warp
is given by its first thread `w0` (`laneOf L w0 = 0`); its lanes are the threads `w0 + l`,
`l < 32`. `N` is the number of matrix events a lane has made; the event it makes next is its
matrix event of ordinal `N` (`X.MatrixK (w0 + l, k) N`: position `k` of the lane's trace).

**The cross-lane closure** (`mma_event`, `load_event`). A matrix event that exists has returned,
so every lane of the warp has made its event of the same ordinal or has exited short of it
(`WarpMatrix.lanes_of_event`); a compute lane does not exit short (`ComputeRef.count`,
`no_short_exit`). Each lane's machine is, before that event, at the matrix site of the ordinal
(`ComputeRef.site`), where its event contributes the bytes of its source registers
(`mma_shape`) or of the row it read (`loadMx_shape`). When the registers of all 32 lanes hold
their forms, the contributions are those the library's value lemmas ask for, the 32 events are
the warp's instance, and each lane received the closed form (`WarpMatrix.mma_recv`,
`ld4_event`). The statements hold in every consistent execution, complete or not: they speak
only about the events that exist.

**The machine's successor** (`stateAt_next`, and the generated `next_<site>` equations): the
state after an event is `next L g d e`; at a matrix site it is alive exactly when the received
bytes rebuild into values (`matrixVals`), which the closed forms do
(`matrixVals_mma`, `LoadSrc.vals_ok`).
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Values
open PTX PTX.PCC PTX.Kernels.FlashKdaFwd.Frame PTX.WarpMatrix
open PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Math.Fragments

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The multiply-accumulate of the kernel is read by the ideal-real assumption `idealArith`,
the first of the list. -/
theorem idealMma : IdealMma Assumptions.all :=
  IdealMma.cons_idealReal _ _ (by simp [bfTypes]) _

/-! ## The machine along a trace -/

/-- The state after an event is the machine's successor of the state before it. -/
theorem stateAt_next {g k : ℕ} {e : Event} {d : D} (he : X.get (g, k) = some e)
    (hσ : stateAt (code L) X g k = some (some d)) :
    stateAt (code L) X g (k + 1) = Thread.next L g d e := by
  rw [stateAt_succ (C := code L) he, hσ]
  rfl

/-- A matrix event is not undefined behaviour. -/
theorem not_ub_of_isMatrix {e : Event} (h : isMatrix e = true) : ∀ pc f, e ≠ ⟨pc, .ub f⟩ := by
  rintro pc f rfl
  cases h

/-- Before a matrix event the machine follows the lane. -/
theorem state_of_matrixK (F : Followed L mem0 X) {g k N : ℕ} (hk : X.MatrixK (g, k) N) :
    ∃ e d, X.get (g, k) = some e ∧ isMatrix e = true ∧
      stateAt (code L) X g k = some (some d) := by
  obtain ⟨⟨e, he, hm⟩, -⟩ := id hk
  obtain ⟨d, hd⟩ := event_state F.sound F.consistent F.tracked he (not_ub_of_isMatrix hm)
  exact ⟨e, d, he, hm, hd⟩

/-! ## The warp -/

/-- A compute warp: its first thread has lane 0 and its 32 lanes are compute threads. -/
structure Warp (L : Launch) (w0 : ℕ) : Prop where
  lane0 : laneOf L w0 = 0
  compute : ∀ l < 32, (w0 + l) % L.block < 128

/-- The lanes of a warp are in one thread block. -/
theorem Warp.block (F : Followed L mem0 X) {w0 l l' : ℕ} (W : Warp L w0) (hl : l < 32)
    (hl' : l' < 32) (hg : w0 + l < L.threads) : (w0 + l) / L.block = (w0 + l') / L.block :=
  (sameWarp_lanes F.block W.lane0 hg hl hl').1.2.2

/-- **No lane of a compute warp exits short of a matrix event that one of them makes**: a lane
that exits has made all `182 * tiles` matrix events of its block's sequence, and the lane that
makes the event of ordinal `N` has `N` below that number. -/
theorem no_short_exit (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 l k N : ℕ}
    (W : Warp L w0) (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    ∀ l' < 32, ∀ j, ¬ X.ExitedShort isMatrix (w0 + l', j) N := by
  rintro l' hl' j ⟨⟨pc, hex⟩, hle⟩
  obtain ⟨⟨e, he, -⟩, -⟩ := id hk
  have hg : w0 + l < L.threads := lt_of_get F.consistent he
  have h1 := matrixK_lt_countP hk
  have h2 := (R.count (w0 + l) (W.compute l hl)).1
  have h3 := (R.count (w0 + l') (W.compute l' hl')).2 j pc hex
  have h4 : tileCount P L (w0 + l) = tileCount P L (w0 + l') := by
    unfold tileCount seqOf
    rw [W.block F hl hl' hg]
  simp only at hle
  omega

/-! ## The events of a lane at a matrix site -/

/-- **The event of a lane at an `mma.sync`**: a matrix event that contributes the bytes of the
ten source registers, when each holds four bytes. -/
theorem mma_shape (F : Followed L mem0 X) {g k : ℕ} {e : Event} {d : D}
    (he : X.get (g, k) = some e) (hσ : stateAt (code L) X g k = some (some d))
    {ins : Instr} {i : MatrixInstr} {s : MmaSpec} {rs : List ℕ}
    (hcode : kernel.code[d.site.pc]? = some ins) (hins : ins.op = .matrix i)
    (hop : i.op = .mma s) (hrule : i.rule = some .threadMma) (hsrcs : i.srcs = rs.map .reg)
    (ha : MmaSpec.regBits s.types.a = 32) (hc : MmaSpec.regBits s.types.c = 32)
    (hlive : ∀ r ∈ rs, r ∈ Ref.live d.site.pc) (hb4 : ∀ r ∈ rs, (valueOf d r).bytes = 4) :
    ∃ recv, e = ⟨d.site.pc, .matrix (.mma s) (ownBytes (rs.map (valueOf d))) recv⟩ := by
  obtain ⟨t, ins', o, hat, -, hc', hf⟩ := fired_site F.sound F.consistent he hσ
  have hi : ins' = ins := Option.some.inj (hc'.symm.trans hcode)
  subst hi
  have hreg : ∀ r ∈ rs, t.regs r = some (valueOf d r) :=
    fun r hr => PTX.Proof.holds_mem hat.2.2.2.2 (mem_factsFrom (hlive r hr))
  have hown : mmaOwn L g t s i.srcs = .ok (ownBytes (rs.map (valueOf d))) := by
    rw [hsrcs]
    exact V5.Step.mmaOwn_regs ha hc hreg hb4
  have hdecoded : kernel.code[d.site.pc]? = some ⟨ins'.guard, .matrix i⟩ := by
    rw [← hins]
    exact hcode
  have ⟨recv, heq, _⟩ :=
    V5.site_matrix_mma hcode hdecoded F.block hrule hop hown hf
  exact ⟨recv, heq⟩

/-- **The matrix event of a lane at an `ldmatrix`** (its second event): it contributes the
sixteen bytes of the row it read. -/
theorem loadMx_shape (F : Followed L mem0 X) {g k : ℕ} {e : Event} {d : D}
    (he : X.get (g, k) = some e) (hσ : stateAt (code L) X g k = some (some d))
    {ins : Instr} {i : MatrixInstr} {m : MatrixMove} {bs : List (Option Byte)}
    (hcode : kernel.code[d.site.pc]? = some ins) (hins : ins.op = .matrix i)
    (hop : i.op = .move m) (hrule : i.rule = some .threadMatrix) (hst : m.store = false)
    (hrows : m.num * m.rows = 32) (hsub : d.site.sub = 1) (hacc : d.site.acc = rowVals bs)
    (hall : bs.all Option.isSome = true) :
    ∃ recv, e = ⟨d.site.pc, .matrix (.move m) bs recv⟩ := by
  obtain ⟨t, ins', o, hat, -, hc', hf⟩ := fired_site F.sound F.consistent he hσ
  have hi : ins' = ins := Option.some.inj (hc'.symm.trans hcode)
  subst hi
  rw [hins] at hf
  have ht := hat.2.1.trans hsub
  have hsupp := V5.Step.laneOf_lt_rows (L := L) (g := g) (m := m) hrows
  have hbytes : ((rowVals bs).filterMap valueByte).map some = bs := V5.Step.rowVals_own hall
  simp only [eventTmpl, matrixTmpl, F.block, ↓reduceIte, hrule, hop, matrixMoveTmpl, hst, hsupp,
    ht, Nat.one_ne_zero, and_false, Bool.false_eq_true, hat.2.2.1.trans hacc] at hf
  obtain ⟨recv, heq, _⟩ := hf
  rw [hbytes] at heq
  exact ⟨recv, heq⟩

/-! ## What a lane receives -/

/-- **A multiply-accumulate across the warp.** `N` is an ordinal whose site is the `mma.sync` at
`pc` with the source registers `a0 … c3`. If, for every lane that is at its matrix event of
ordinal `N`, the registers hold the operands `Am`, `Bm` (packed pairs of bfloat16 payloads, in
the layout of the instruction) and `rc` (values that read as `Cm`), then a lane that makes the
event receives the bytes of `mmaReal Am Bm Cm` at its positions. -/
theorem mma_event (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 N pc : ℕ} (W : Warp L w0)
    {jj : Fin 104} (hord : ordSite (N % 182) = .mma jj) (hpc : (Site.warpMma jj).pc = pc)
    {ins : Instr} {i : MatrixInstr} (hcode : kernel.code[pc]? = some ins)
    (hins : ins.op = .matrix i) (hop : i.op = .mma mma16) (hrule : i.rule = some .threadMma)
    {a0 a1 a2 a3 b0 b1 c0 c1 c2 c3 : ℕ}
    (hsrcs : i.srcs = [a0, a1, a2, a3, b0, b1, c0, c1, c2, c3].map .reg)
    (hlive : ([a0, a1, a2, a3, b0, b1, c0, c1, c2, c3].all fun r =>
      (Ref.live pc).contains r) = true)
    {Am Bm Cm : ℕ → ℕ → ℝ} {rc : ℕ → ℕ → Value}
    (hops : Operands (regA Am) (regB Bm) rc Am Bm Cm)
    (hval : ∀ l < 32, ∀ k d, X.MatrixK (w0 + l, k) N →
      stateAt (code L) X (w0 + l) k = some (some d) → d.site = .warpMma jj →
      [a0, a1, a2, a3, b0, b1, c0, c1, c2, c3].map (valueOf d) =
        [regA Am l 0, regA Am l 1, regA Am l 2, regA Am l 3, regB Bm l 0, regB Bm l 1,
          rc l 0, rc l 1, rc l 2, rc l 3])
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    ∃ own, X.get (w0 + l, k) =
      some ⟨pc, .matrix (.mma mma16) own (outParts (mmaReal Am Bm Cm) l)⟩ := by
  have hshape : ∀ l' < 32, ∀ j, X.MatrixK (w0 + l', j) N → ∃ recv, X.get (w0 + l', j) =
      some ⟨pc, .matrix (.mma mma16) (mmaParts (regA Am) (regB Bm) rc l') recv⟩ := by
    intro l' hl' j hj
    obtain ⟨e, d, he, -, hσ⟩ := state_of_matrixK F hj
    have hs := R.site (w0 + l') j N d (W.compute l' hl') hj hσ
    rw [hord] at hs
    have hs' : d.site = .warpMma jj := hs
    have hv := hval l' hl' j d hj hσ hs'
    have hpc' : d.site.pc = pc := by rw [hs']; exact hpc
    have hb4 : ∀ r ∈ [a0, a1, a2, a3, b0, b1, c0, c1, c2, c3], (valueOf d r).bytes = 4 := by
      have hall : ∀ v ∈ [a0, a1, a2, a3, b0, b1, c0, c1, c2, c3].map (valueOf d),
          v.bytes = 4 := by
        rw [hv]
        intro v hv'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
        rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exact (hops.c l' hl' 0 (by omega)).bytes
        · exact (hops.c l' hl' 1 (by omega)).bytes
        · exact (hops.c l' hl' 2 (by omega)).bytes
        · exact (hops.c l' hl' 3 (by omega)).bytes
      exact fun r hr => hall _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
    have hlive' : ∀ r ∈ [a0, a1, a2, a3, b0, b1, c0, c1, c2, c3], r ∈ Ref.live d.site.pc := by
      intro r hr
      rw [hpc']
      simpa using List.all_eq_true.mp hlive r hr
    obtain ⟨recv, hrecv⟩ := mma_shape F he hσ (by rw [hpc']; exact hcode) hins hop hrule hsrcs
      rfl rfl hlive' hb4
    refine ⟨recv, ?_⟩
    rw [he, hrecv, hpc', hv]
    exact congrArg (fun own => some (⟨pc, .matrix (.mma mma16) own recv⟩ : Event))
      (ownBytes_mma (regA Am) (regB Bm) rc l')
  have hI := WarpInstance.of_lanes F.consistent F.block W.lane0 hl hk
    (no_short_exit F R W hl hk) hshape
  obtain ⟨recv, he⟩ := hshape l hl k hk
  have := mma_recv F.consistent idealMma F.block W.lane0 hI hops hl he hk
  exact ⟨_, this ▸ he⟩

/-- **A load across the warp.** `N` is an ordinal whose site is the `j`-th `ldmatrix`, with
the transposition flag `tr`. If every lane that is at its matrix event of ordinal `N` holds the
row `rowPart rows l` it read (all bytes known), then a lane that makes the event receives the
register bytes `ldByte tr rows l`. -/
theorem load_event (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 N : ℕ} (W : Warp L w0)
    {j : Fin 44} (hord : ordSite (N % 182) = .load j)
    {ins : Instr} {i : MatrixInstr} {tr : Bool}
    (hcode : kernel.code[(Site.matrixLoad j).pc]? = some ins) (hins : ins.op = .matrix i)
    (hop : i.op = .move (ld4 tr)) (hrule : i.rule = some .threadMatrix)
    {rows : ℕ → ℕ → Option Byte}
    (hrow : ∀ l < 32, ∀ k d row, X.MatrixK (w0 + l, k) N →
      stateAt (code L) X (w0 + l) k = some (some d) → d.site = .matrixLoadMx j row →
      row = rowPart rows l)
    (hall : ∀ l < 32, (rowPart rows l).all Option.isSome = true)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    ∃ own, X.get (w0 + l, k) = some ⟨(Site.matrixLoad j).pc,
      .matrix (.move (ld4 tr)) own (regPart (ldByte tr rows) l)⟩ := by
  have hshape : ∀ l' < 32, ∀ k', X.MatrixK (w0 + l', k') N → ∃ recv, X.get (w0 + l', k') =
      some ⟨(Site.matrixLoad j).pc, .matrix (.move (ld4 tr)) (rowPart rows l') recv⟩ := by
    intro l' hl' k' hk'
    obtain ⟨e, d, he, -, hσ⟩ := state_of_matrixK F hk'
    have hs := R.site (w0 + l') k' N d (W.compute l' hl') hk' hσ
    rw [hord] at hs
    obtain ⟨row, hs'⟩ : ∃ row, d.site = .matrixLoadMx j row := hs
    have hr := hrow l' hl' k' d row hk' hσ hs'
    have hpc' : d.site.pc = (Site.matrixLoad j).pc := by rw [hs']; rfl
    obtain ⟨recv, hrecv⟩ := loadMx_shape (bs := rowPart rows l') F he hσ
      (by rw [hpc']; exact hcode) hins hop hrule rfl rfl (by rw [hs']; rfl)
      (by rw [hs', hr]; rfl) (hall l' hl')
    exact ⟨recv, by rw [he, hrecv, hpc']⟩
  have hI := WarpInstance.of_lanes F.consistent F.block W.lane0 hl hk
    (no_short_exit F R W hl hk) hshape
  obtain ⟨recv, he⟩ := hshape l hl k hk
  have := ld4_event F.consistent F.block W.lane0 hI hl he hk
  exact ⟨_, this ▸ he⟩

/-! ## `movmatrix` and `stmatrix` across the warp -/

/-- **The event of a lane at a `movmatrix`**: a matrix event that contributes the four bytes of
its source register. -/
theorem move_shape (F : Followed L mem0 X) {g k : ℕ} {e : Event} {d : D}
    (he : X.get (g, k) = some e) (hσ : stateAt (code L) X g k = some (some d))
    {ins : Instr} {i : MatrixInstr} {dst src : ℕ}
    (hcode : kernel.code[d.site.pc]? = some ins) (hins : ins.op = .matrix i)
    (hop : i.op = .transpose) (hd : i.dsts = [dst]) (hs : i.srcs = [.reg src])
    (hlive : src ∈ Ref.live d.site.pc) (hb4 : (valueOf d src).bytes = 4) :
    ∃ recv, e = ⟨d.site.pc, .matrix .transpose (ownBytes [valueOf d src]) recv⟩ := by
  obtain ⟨t, ins', o, hat, -, hc', hf⟩ := fired_site F.sound F.consistent he hσ
  have hi : ins' = ins := Option.some.inj (hc'.symm.trans hcode)
  subst hi
  rw [hins] at hf
  have hreg : ∀ r ∈ [src], t.regs r = some (valueOf d r) := by
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact PTX.Proof.holds_mem hat.2.2.2.2 (mem_factsFrom hlive)
  have hown : regBytes L g t 32 [.reg src] = .ok (ownBytes [valueOf d src]) :=
    V5.Step.regBytes_regs (rs := [src]) hreg (by simpa using hb4)
  have hrule : i.rule = some .threadMatrix := by
    simp [MatrixInstr.rule, hop, hd, hs]
  simp only [eventTmpl, matrixTmpl, F.block, ↓reduceIte, hrule, hop, hd, hs, hown] at hf
  obtain ⟨recv, heq, _⟩ := hf
  exact ⟨recv, heq⟩

/-- **The matrix event of a lane at an `stmatrix`** (its first event): it contributes the bytes
of its four source registers. -/
theorem store_shape (F : Followed L mem0 X) {g k : ℕ} {e : Event} {d : D}
    (he : X.get (g, k) = some e) (hσ : stateAt (code L) X g k = some (some d))
    {ins : Instr} {i : MatrixInstr} {m : MatrixMove} {rs : List ℕ}
    (hcode : kernel.code[d.site.pc]? = some ins) (hins : ins.op = .matrix i)
    (hop : i.op = .move m) (hrule : i.rule = some .threadMatrix) (hst : m.store = true)
    (hsrcs : i.srcs = rs.map .reg) (hsub : d.site.sub = 0)
    (hlive : ∀ r ∈ rs, r ∈ Ref.live d.site.pc) (hb4 : ∀ r ∈ rs, (valueOf d r).bytes = 4) :
    ∃ recv, e = ⟨d.site.pc, .matrix (.move m) (ownBytes (rs.map (valueOf d))) recv⟩ := by
  obtain ⟨t, ins', o, hat, -, hc', hf⟩ := fired_site F.sound F.consistent he hσ
  have hi : ins' = ins := Option.some.inj (hc'.symm.trans hcode)
  subst hi
  rw [hins] at hf
  have hreg : ∀ r ∈ rs, t.regs r = some (valueOf d r) :=
    fun r hr => PTX.Proof.holds_mem hat.2.2.2.2 (mem_factsFrom (hlive r hr))
  have hown : regBytes L g t 32 i.srcs = .ok (ownBytes (rs.map (valueOf d))) := by
    rw [hsrcs]
    exact V5.Step.regBytes_regs hreg hb4
  simp only [eventTmpl, matrixTmpl, F.block, ↓reduceIte, hrule, hop, matrixMoveTmpl, hst,
    hat.2.1.trans hsub, hown] at hf
  obtain ⟨recv, heq, _⟩ := hf
  exact ⟨recv, heq⟩

/-- **A `movmatrix` across the warp.** If the source register of every lane that is at its
matrix event of ordinal `N` contributes the register bytes of the fragments of the 8 × 8 matrix
`S`, a lane that makes the event receives the register bytes of the transposed fragments. -/
theorem move_event (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 N pc : ℕ} (W : Warp L w0)
    {j : Fin 16} (hord : ordSite (N % 182) = .move j) (hpc : (Site.matrixMove j).pc = pc)
    {ins : Instr} {i : MatrixInstr} {dst src : ℕ} (hcode : kernel.code[pc]? = some ins)
    (hins : ins.op = .matrix i) (hop : i.op = .transpose) (hd : i.dsts = [dst])
    (hs : i.srcs = [.reg src]) (hlive : (Ref.live pc).contains src = true)
    {S : ℕ → ℕ → ℝ}
    (hval : ∀ l < 32, ∀ k d, X.MatrixK (w0 + l, k) N →
      stateAt (code L) X (w0 + l) k = some (some d) → d.site = .matrixMove j →
      ownBytes [valueOf d src] = reg1Part (fragReg1 bf16Enc (toFrag1 S)) l ∧
        (valueOf d src).bytes = 4)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    ∃ own, X.get (w0 + l, k) = some ⟨pc, .matrix .transpose own
      (reg1Part (movByte (fragReg1 bf16Enc (toFrag1 S))) l)⟩ := by
  have hshape : ∀ l' < 32, ∀ k', X.MatrixK (w0 + l', k') N → ∃ recv, X.get (w0 + l', k') =
      some ⟨pc, .matrix .transpose (reg1Part (fragReg1 bf16Enc (toFrag1 S)) l') recv⟩ := by
    intro l' hl' k' hk'
    obtain ⟨e, d, he, -, hσ⟩ := state_of_matrixK F hk'
    have hs' := R.site (w0 + l') k' N d (W.compute l' hl') hk' hσ
    rw [hord] at hs'
    have hs'' : d.site = .matrixMove j := hs'
    obtain ⟨hv, hb4⟩ := hval l' hl' k' d hk' hσ hs''
    have hpc' : d.site.pc = pc := by rw [hs'']; exact hpc
    obtain ⟨recv, hrecv⟩ := move_shape F he hσ (by rw [hpc']; exact hcode) hins hop hd hs
      (by rw [hpc']; simpa using hlive) hb4
    exact ⟨recv, by rw [he, hrecv, hpc', hv]⟩
  have hI := WarpInstance.of_lanes F.consistent F.block W.lane0 hl hk
    (no_short_exit F R W hl hk) hshape
  obtain ⟨recv, he⟩ := hshape l hl k hk
  have := mov_event F.consistent F.block W.lane0 hI hl he hk
  exact ⟨_, this ▸ he⟩

/-- **A store across the warp.** If the four source registers of every lane that is at its
matrix event of ordinal `N` contribute the register bytes `regPart regs l`, a lane that makes
the event receives the row bytes `stByte tr regs l` (which it then writes to its row). -/
theorem store_event (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 N pc : ℕ} (W : Warp L w0)
    {j : Fin 18} (hord : ordSite (N % 182) = .store j) (hpc : (Site.matrixStore j).pc = pc)
    {ins : Instr} {i : MatrixInstr} {tr : Bool} {rs : List ℕ}
    (hcode : kernel.code[pc]? = some ins) (hins : ins.op = .matrix i)
    (hop : i.op = .move (st4 tr)) (hrule : i.rule = some .threadMatrix)
    (hsrcs : i.srcs = rs.map .reg)
    (hlive : (rs.all fun r => (Ref.live pc).contains r) = true)
    {regs : ℕ → ℕ → ℕ → Option Byte}
    (hval : ∀ l < 32, ∀ k d, X.MatrixK (w0 + l, k) N →
      stateAt (code L) X (w0 + l) k = some (some d) → d.site = .matrixStore j →
      ownBytes (rs.map (valueOf d)) = regPart regs l ∧ ∀ r ∈ rs, (valueOf d r).bytes = 4)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    ∃ own, X.get (w0 + l, k) = some ⟨pc, .matrix (.move (st4 tr)) own
      (rowPart (stByte tr regs) l)⟩ := by
  have hshape : ∀ l' < 32, ∀ k', X.MatrixK (w0 + l', k') N → ∃ recv, X.get (w0 + l', k') =
      some ⟨pc, .matrix (.move (st4 tr)) (regPart regs l') recv⟩ := by
    intro l' hl' k' hk'
    obtain ⟨e, d, he, -, hσ⟩ := state_of_matrixK F hk'
    have hs' := R.site (w0 + l') k' N d (W.compute l' hl') hk' hσ
    rw [hord] at hs'
    have hs'' : d.site = .matrixStore j := hs'
    obtain ⟨hv, hb4⟩ := hval l' hl' k' d hk' hσ hs''
    have hpc' : d.site.pc = pc := by rw [hs'']; exact hpc
    obtain ⟨recv, hrecv⟩ := store_shape F he hσ (by rw [hpc']; exact hcode) hins hop hrule rfl
      hsrcs (by rw [hs'']; rfl)
      (fun r hr => by rw [hpc']; simpa using List.all_eq_true.mp hlive r hr) hb4
    exact ⟨recv, by rw [he, hrecv, hpc', hv]⟩
  have hI := WarpInstance.of_lanes F.consistent F.block W.lane0 hl hk
    (no_short_exit F R W hl hk) hshape
  obtain ⟨recv, he⟩ := hshape l hl k hk
  have := st4_event F.consistent F.block W.lane0 hI hl he hk
  exact ⟨_, this ▸ he⟩

/-! ## Reading the source registers of a multiply-accumulate off a table -/

/-- The source registers of a multiply-accumulate are listed in the table `T` with the forms of
its operands: the four A registers `regA A`, the two B registers `regB B`, and the four C
registers `regC C`, or, for a cleared accumulator (`C = none`), all the zero register 1168. All
listed registers are opaque. One Boolean check on literal tables. -/
@[expose]
def mmaCheck (T : Table) (srcs : List ℕ) (A B : Mat) (C : Option Mat) : Bool :=
  srcs.length == 10 &&
  ((List.range 4).all fun r => T.has (srcs.getD r 0) (.regA A r) && isOpaque (srcs.getD r 0)) &&
  ((List.range 2).all fun r =>
    T.has (srcs.getD (4 + r) 0) (.regB B r) && isOpaque (srcs.getD (4 + r) 0)) &&
  match C with
  | some Cm => (List.range 4).all fun r =>
      T.has (srcs.getD (6 + r) 0) (.regC Cm r) && isOpaque (srcs.getD (6 + r) 0)
  | none => (List.range 4).all fun r => srcs.getD (6 + r) 0 == 1168

/-- The real accumulator a C operand denotes: the matrix, or zero for a cleared accumulator. -/
@[expose]
def accEval (x : Inputs) (w : ℕ) : Option Mat → ℕ → ℕ → ℝ
  | some Cm => Cm.eval x w
  | none => fun _ _ => 0

/-- The values of the C registers: FP32 payloads, or the zero word. -/
@[expose]
def accRegs (x : Inputs) (w : ℕ) : Option Mat → ℕ → ℕ → Value
  | some Cm => regC (Cm.eval x w)
  | none => fun _ _ => .bits 32 (BitVec.ofNat 64 0)

/-- The registers hold the operands. -/
theorem accOperands (x : Inputs) (w : ℕ) (A B : Mat) (C : Option Mat) :
    Operands (regA (A.eval x w)) (regB (B.eval x w)) (accRegs x w C) (A.eval x w) (B.eval x w)
      (accEval x w C) := by
  cases C with
  | some Cm => exact operands_float _ _ _
  | none => exact operands_zero _ _

/-- The zero register's word, as a value. -/
theorem valueOf_zero {d : D} (h : d.w 1168 = Arith32.i32 0) :
    valueOf d 1168 = .bits 32 (BitVec.ofNat 64 0) := by
  have hk : valueOf d 1168 = .bits 32 (d.w 1168) := rfl
  rw [hk, h]
  rfl

/-- **The source values of a multiply-accumulate from the table**: with `mmaCheck`, a state
whose slots satisfy the table (and whose zero register holds zero) has the ten source values
the library's `Operands` asks for. -/
theorem mma_values {T : Table} {x : Inputs} {w l : ℕ} {d : D}
    {a0 a1 a2 a3 b0 b1 c0 c1 c2 c3 : ℕ} {A B : Mat} {C : Option Mat}
    (hchk : mmaCheck T [a0, a1, a2, a3, b0, b1, c0, c1, c2, c3] A B C = true)
    (hT : T.Holds x w l d.x) (hz : d.w 1168 = Arith32.i32 0) :
    [a0, a1, a2, a3, b0, b1, c0, c1, c2, c3].map (valueOf d) =
      [regA (A.eval x w) l 0, regA (A.eval x w) l 1, regA (A.eval x w) l 2,
        regA (A.eval x w) l 3, regB (B.eval x w) l 0, regB (B.eval x w) l 1,
        accRegs x w C l 0, accRegs x w C l 1, accRegs x w C l 2, accRegs x w C l 3] := by
  simp only [mmaCheck, List.length_cons, List.length_nil, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, beq_iff_eq] at hchk
  obtain ⟨⟨⟨-, hA⟩, hB⟩, hC⟩ := hchk
  have vo : ∀ {r : ℕ} {f : Form}, T.has r f = true → isOpaque r = true →
      f.Holds x w l (valueOf d r) := fun hm ho => by
    rw [valueOf_opaque ho]
    exact hT.get hm
  have a0' := vo (hA 0 (by omega)).1 (hA 0 (by omega)).2
  have a1' := vo (hA 1 (by omega)).1 (hA 1 (by omega)).2
  have a2' := vo (hA 2 (by omega)).1 (hA 2 (by omega)).2
  have a3' := vo (hA 3 (by omega)).1 (hA 3 (by omega)).2
  have b0' := vo (hB 0 (by omega)).1 (hB 0 (by omega)).2
  have b1' := vo (hB 1 (by omega)).1 (hB 1 (by omega)).2
  simp only [List.getD_cons_zero, List.getD_cons_succ, Form.Holds] at a0' a1' a2' a3' b0' b1'
  cases C with
  | some Cm =>
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at hC
    have c0' := vo (hC 0 (by omega)).1 (hC 0 (by omega)).2
    have c1' := vo (hC 1 (by omega)).1 (hC 1 (by omega)).2
    have c2' := vo (hC 2 (by omega)).1 (hC 2 (by omega)).2
    have c3' := vo (hC 3 (by omega)).1 (hC 3 (by omega)).2
    simp only [List.getD_cons_zero, List.getD_cons_succ, Form.Holds] at c0' c1' c2' c3'
    simp only [List.map_cons, List.map_nil, a0', a1', a2', a3', b0', b1', c0', c1', c2', c3',
      accRegs]
  | none =>
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hC
    have c0' := hC 0 (by omega)
    have c1' := hC 1 (by omega)
    have c2' := hC 2 (by omega)
    have c3' := hC 3 (by omega)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at c0' c1' c2' c3'
    subst c0' c1' c2' c3'
    simp only [List.map_cons, List.map_nil, a0', a1', a2', a3', b0', b1', valueOf_zero hz,
      accRegs]

/-! ## The destination registers of a multiply-accumulate -/

/-- The forms of the four destination registers of a multiply-accumulate with result `D`. -/
@[expose]
def accForms (D : Mat) : List Form := [.regC D 0, .regC D 1, .regC D 2, .regC D 3]

/-- The values the machine records for them satisfy the forms. -/
theorem accForms_hold {x : Inputs} {w l : ℕ} {D : Mat} {Dm : ℕ → ℕ → ℝ}
    (hD : D.eval x w = Dm) (r : ℕ) (h : r < 4) :
    ((accForms D)[r]'h).Holds x w l
      (((List.range 4).map fun r => Value.float .f32 (Dm (cRow l r) (cCol l r)))[r]'(by
        simpa using h)) := by
  subst hD
  interval_cases r <;> rfl

end

end PTX.Kernels.FlashKdaFwd.Proof.Values

end
end

section

public section

/-!
# What the induction over a tile assumes

The value induction (`Induction.lean`, `Tile.lean`) follows a compute lane through the tile
loop. Besides the three contracts of `Contract.lean` it takes the hypotheses of this file. Each
is about the lanes of one compute warp (first thread `w0`, warp number `w`) and the family `xs`
of the real arrays of each tile (`xs b : Math.Fragments.Inputs`). A *position* `k` of a lane's
trace is the index of an event; `stateAt (code L) X g k` is the state of the lane's machine
before that event, and `ordinal X g k` the number of warp matrix events before it (so
`ordinal / 182` is the tile the lane is in).

* `RowsRead`: the row a lane reads at the first event of an `ldmatrix` is the row of the load's
  source for the arrays of its tile (`LoadSrc.RowOk`).
* `ScalarsRead`: the bytes a lane reads at a scalar load of the tile loop (a gate logit or an
  entry of `g_total`; the machine's load sites 159 to 176) are those of its tile
  (`ScalarSrc.Bytes`).
  Both follow from the reference layer's footprints (`ComputeRef.loadRow`, `scalarLoad`,
  `polled`) and the protocol layer's read-back (`ReadBack`).
* `Base`: when a lane arrives at the first `ldmatrix` of the first tile, its 128 carry
  registers hold the initial FP32 state (the table of ordinal 0 on the arrays of tile 0). This
  is the base case, proved with the prologue of the kernel.
* `FirstLoad`: the machine reaches the second event of the first `ldmatrix` only from its first
  event (a fact about the transitions of the generated machine).
* `TileBound`: a lane at a read of the input stage (the first event of an `ldmatrix`, a scalar
  load) is in a tile of its sequence (from the reference layer of the Compute phase); it is
  used to read the workspace arrays of the tile off the launch precondition.
* `LoopExit`: a lane that is at the `bar.sync` after the exit branch of the tile loop
  (`Site.bar 7`) has made all `182 * tiles` matrix events of its sequence (from the reference
  layer of the Compute phase: the exit is taken when the tile counter reaches the tile count).

The file also names the generated lists as functions: `storeSrc`, `scalarSrc`, `pointsAt`.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Values
open PTX PTX.PCC PTX.Kernels.FlashKdaFwd.Frame PTX.WarpMatrix
open PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Math.Fragments

noncomputable section

variable {P : Params} {L : Launch} {X : Execution}

/-- What the `j`-th `stmatrix` of a tile writes. -/
@[expose]
def storeSrc (j : ℕ) : StoreSrc := Gen.storeSrcs.getD j (.out 0)

/-- What the scalar load at the machine's load site `i` (159 to 176) reads. -/
@[expose]
def scalarSrc (i : ℕ) : ScalarSrc := Gen.scalarSrcs.getD (i - 159) (.logit 0)

/-- The program points of a lane that has made `n` matrix events of its tile, each with the
table of its data registers (for `n = 0`: the two points of the first load only). -/
@[expose]
def pointsAt (n : ℕ) : List (Pt × Table) := Gen.points.getD n []

/-- **The rows the loads read**: the read event of a lane at the first event of the `j`-th
`ldmatrix` returns a row of the load's source, for the arrays of the lane's tile. -/
@[expose]
def RowsRead (xs : ℕ → Inputs) (w : ℕ) (X : Execution) (w0 : ℕ) : Prop :=
  ∀ l < 32, ∀ k d e (j : Fin 44),
    stateAt (code L) X (w0 + l) k = some (some d) → d.site = .matrixLoad j →
    X.get (w0 + l, k) = some e →
    ∃ pc a row, e = ⟨pc, .rd a row⟩ ∧
      (loadSrc j).RowOk (xs (ordinal X (w0 + l) k / 182)) w l row

/-- **The bytes the scalar loads read**: the read event of a lane at a scalar load of the tile
loop returns the bytes of the load's source, for the arrays of the lane's tile. -/
@[expose]
def ScalarsRead (xs : ℕ → Inputs) (X : Execution) (w0 : ℕ) : Prop :=
  ∀ l < 32, ∀ k d e (i : Fin 178), 159 ≤ i.val → i.val < 177 →
    stateAt (code L) X (w0 + l) k = some (some d) → d.site = .load i →
    X.get (w0 + l, k) = some e →
    ∃ pc a bs, e = ⟨pc, .rd a bs⟩ ∧
      (scalarSrc i).Bytes (xs (ordinal X (w0 + l) k / 182)) l bs

/-- **The base case**: at the first `ldmatrix` of the first tile the data registers of a lane
(its 128 carries) satisfy the table of ordinal 0 on the arrays of tile 0. -/
@[expose]
def Base (xs : ℕ → Inputs) (w : ℕ) (X : Execution) (w0 : ℕ) : Prop :=
  ∀ l < 32, ∀ k d, ordinal X (w0 + l) k = 0 →
    stateAt (code L) X (w0 + l) k = some (some d) → d.site = .matrixLoad 0 →
    (tableAt 0).Holds (xs 0) w l d.x

/-- **The second event of the first `ldmatrix` follows its first event**: when event `k` of a
lane exists and the state after it is at the second event of the first `ldmatrix`, the state
before it is at the first event. -/
@[expose]
def FirstLoad (X : Execution) (w0 : ℕ) : Prop :=
  ∀ l < 32, ∀ k e d row, X.get (w0 + l, k) = some e →
    stateAt (code L) X (w0 + l) (k + 1) = some (some d) → d.site = .matrixLoadMx 0 row →
    ∃ d0, stateAt (code L) X (w0 + l) k = some (some d0) ∧ d0.site = .matrixLoad 0

/-- **A read of the input stage is in a tile of the sequence**: at the first event of an
`ldmatrix` and at a scalar load of the tile loop the lane's tile is below the tile count (from
the reference layer of the Compute phase: the lane is inside the loop). -/
@[expose]
def TileBound (P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ g k d, g % L.block < 128 → stateAt (code L) X g k = some (some d) →
    ((∃ j : Fin 44, d.site = .matrixLoad j) ∨
      ∃ i : Fin 178, 159 ≤ i.val ∧ i.val < 177 ∧ d.site = .load i) →
    ordinal X g k / 182 < tileCount P L g

/-- **A lane that has left the tile loop has made all its matrix events.** -/
@[expose]
def LoopExit (P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ g k d, g % L.block < 128 → stateAt (code L) X g k = some (some d) → d.site = .bar 7 →
    ordinal X g k = 182 * tileCount P L g

end

end PTX.Kernels.FlashKdaFwd.Proof.Values

end

public section

/-!
# The invariant of the value induction and its steps

**The invariant.** For a compute warp with first thread `w0` and warp number `w`, and a family
`xs` of the real arrays of each tile (`xs b : Math.Fragments.Inputs`):

* A *program point* (`Pt`, `Sites.lean`) is a site of the thread machine at which a lane waits
  for an event of the tile's data path. `Pt.At x w l d pt` says the state `d` of lane `l` is at
  that point, and, at the second event of a load or a store, that the row it holds is the row
  of the arrays `x` (`LoadSrc.RowOk`, `StoreSrc.row`). `PtOk` adds the register table of the
  point: the data slots `d.x` satisfy it on `x`.
* `SiteOk x w l n d`: a lane that has made `n` matrix events of its tile is at one of the
  points of that count (`pointsAt n`) and satisfies it.
* Between the last store of a tile and the first load of the next, a lane is at the row write
  of that store or at a control site of the loop's tail (`TailSite`: the `bar.sync`, the fence,
  the two mbarrier arrivals and the two polls, and the `bar.sync` after the exit branch), and
  its carries already satisfy the table of ordinal 0 on the arrays of the next tile (`TailOk`).
* `Inv`: the invariant of one state, with the number `N` of matrix events the lane has made:
  `SiteOk` for tile `N / 182` and count `N % 182`; or, when `N % 182 = 0`, `TailOk`, or the lane
  has left the loop (`Left`: it was at the site after the exit branch at an earlier position
  with the same count), or, when `N = 0`, it has not entered the loop yet (`¬ Entered`).
* `ValAt` is `Inv` at a position of a lane's trace; `Val` is `ValAt` at every position of every
  lane of the warp with a given number of matrix events.

**The steps.** `val_zero` and `val_succ` reduce `Val` to the *matrix step* (the state of a lane
after its matrix event of ordinal `N`, which uses `Val` at `N` for all 32 lanes:
`ptOk_at_event`) and the *local step* (across an event that is no matrix event). The matrix
steps are `mma_step`, `load_step`, `move_step`, `store_step` (and `store_last` for the last
store of a tile); they also give that the lane is alive after the event. The local steps are
stated per point (`PtStep`: a lane at the point, with an event that is no matrix event, moves to
a point of the same count): `rd_local`, `ld_local`, `wr_local` are real steps, `mx_local`,
`mma_local`, `mov_local`, `st_local` say that only a matrix event occurs there; `local_step`
assembles them for a count. After an `mma.sync`, a scalar load or the row write of a store the
machine may evaluate a run of scalar instructions; these steps take the run's condition `Cd`
and a proof `hpost` that it holds on registers that satisfy the table before the run (from
`Gen/Runs.lean`), so "the lane is alive after the run" is proved, not assumed. The generated
file `Gen/Steps.lean` applies the steps to each ordinal.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Values
open PTX PTX.PCC PTX.Kernels.FlashKdaFwd.Frame PTX.WarpMatrix
open PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Math.Fragments

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-! ## Program points -/

/-- The machine's site is the site of the point (the row it holds is left open). -/
@[expose]
def Pt.Shape : Pt → Site → Prop
  | .rd j, s => s = .matrixLoad j
  | .mx j, s => ∃ row, s = .matrixLoadMx j row
  | .mma j, s => s = .warpMma j
  | .mov j, s => s = .matrixMove j
  | .st j, s => s = .matrixStore j
  | .wr j, s => ∃ row, s = .matrixStoreWr j row
  | .ld i, s => s = .load i

/-- **The state is at the point**, with the row of the arrays `x` at a second event. -/
@[expose]
def Pt.At (x : Inputs) (w l : ℕ) (d : D) : Pt → Prop
  | .rd j => d.site = .matrixLoad j
  | .mx j => ∃ row, d.site = .matrixLoadMx j row ∧ (loadSrc j).RowOk x w l row
  | .mma j => d.site = .warpMma j
  | .mov j => d.site = .matrixMove j
  | .st j => d.site = .matrixStore j
  | .wr j => ∃ row, d.site = .matrixStoreWr j row ∧ row = (storeSrc j).row x w l
  | .ld i => d.site = .load i

theorem Pt.At.shape {x : Inputs} {w l : ℕ} {d : D} {pt : Pt} (h : pt.At x w l d) :
    pt.Shape d.site := by
  cases pt with
  | mx j => obtain ⟨row, hs, -⟩ := h; exact ⟨row, hs⟩
  | wr j => obtain ⟨row, hs, -⟩ := h; exact ⟨row, hs⟩
  | _ => exact h

/-- A site is the site of one point only. -/
theorem Pt.shape_inj {p q : Pt} {s : Site} (hp : p.Shape s) (hq : q.Shape s) : p = q := by
  cases p <;> cases q <;>
    (first | (obtain rfl := hp) | (obtain ⟨_, rfl⟩ := hp)) <;>
    (first
      | (obtain ⟨_, hq'⟩ := hq; cases hq'; try rfl)
      | (cases hq; try rfl))

theorem Pt.ofMSite_shape {m : MSite} {s : Site} (h : m.At s) : (Pt.ofMSite m).Shape s := by
  cases m <;> exact h

/-- **The invariant at one point**: the state is at the point and its data slots satisfy the
point's table. -/
@[expose]
def PtOk (x : Inputs) (w l : ℕ) (q : Pt × Table) (d : D) : Prop :=
  q.1.At x w l d ∧ q.2.Holds x w l d.x

/-- **The invariant of a state inside a tile**: lane `l` of warp `w` has made `n` matrix events
of its tile, whose arrays are `x`; it is at one of the points of that count. -/
@[expose]
def SiteOk (x : Inputs) (w l n : ℕ) (d : D) : Prop := ∃ q ∈ pointsAt n, PtOk x w l q d

theorem pts_mem {n ip : ℕ} {q : Pt × Table} (h : (pointsAt n)[ip]? = some q) : q ∈ pointsAt n :=
  List.mem_of_getElem? h

/-- From `SiteOk` and the site of the state: the invariant at the point of that site (the
points of a count are distinct, `hnd`, and `(pt, T)` is one of them, `hT`). -/
theorem SiteOk.pick {x : Inputs} {w l n : ℕ} {d : D} (h : SiteOk x w l n d) {pt : Pt} {T : Table}
    {ip : ℕ} (hnd : ((pointsAt n).map Prod.fst).Nodup) (hT : (pointsAt n)[ip]? = some (pt, T))
    (hs : pt.Shape d.site) : PtOk x w l (pt, T) d := by
  obtain ⟨q, hq, hok⟩ := h
  have h1 : q.1 = pt := Pt.shape_inj hok.1.shape hs
  have hq' : q = (pt, T) := List.inj_on_of_nodup_map hnd hq (pts_mem hT) h1
  rw [← hq']
  exact hok

/-! ## The tail of a tile, the entry and the exit of the loop -/

/-- The control sites between the last store of a tile and the first load of the next, the
site after the exit branch of the loop, and the five traps that the checks of the tail branch
to (a thread at a trap has no further state; the reference layer shows they are not reached). -/
@[expose]
def TailSite (s : Site) : Prop :=
  s = .bar 6 ∨ s = .fenceProxy 2 ∨ s = .mbarArrive 4 ∨ s = .mbarArrive 5 ∨ s = .mbarWait 7 ∨
    s = .mbarWait 8 ∨ s = .bar 7 ∨ s = .trap 7 ∨ s = .trap 8 ∨ s = .trap 9 ∨ s = .trap 10 ∨
    s = .trap 11

/-- **The invariant between two tiles.** `xp` are the arrays of the tile that ended and `x`
those of the next: the lane is at the row write of the last store, holding the row of `xp`, or
at a control site of the tail, and its data slots satisfy the table of ordinal 0 on `x`. -/
@[expose]
def TailOk (xp x : Inputs) (w l : ℕ) (d : D) : Prop :=
  ((∃ row, d.site = .matrixStoreWr 17 row ∧ row = (storeSrc 17).row xp w l) ∨ TailSite d.site) ∧
    (tableAt 0).Holds x w l d.x

/-- The lane has been at the first `ldmatrix` of the tile loop at or before position `k`. -/
@[expose]
def Entered (X : Execution) (g k : ℕ) : Prop :=
  ∃ k' ≤ k, ∃ d, stateAt (code L) X g k' = some (some d) ∧
    (d.site = .matrixLoad 0 ∨ ∃ row, d.site = .matrixLoadMx 0 row)

/-- The lane was at the site after the exit branch of the tile loop at an earlier position,
with the number of matrix events it has now. -/
@[expose]
def Left (X : Execution) (g k : ℕ) : Prop :=
  ∃ k' < k, ordinal X g k' = ordinal X g k ∧
    ∃ d, stateAt (code L) X g k' = some (some d) ∧ d.site = .bar 7

/-- **The invariant of one state**: `d` is the state of lane `l` (thread `g`) before position
`k` of its trace, where it has made `N` matrix events. -/
@[expose]
def Inv (xs : ℕ → Inputs) (w l : ℕ) (X : Execution) (g k N : ℕ) (d : D) : Prop :=
  SiteOk (xs (N / 182)) w l (N % 182) d ∨
    (N % 182 = 0 ∧ 1 ≤ N / 182 ∧ TailOk (xs (N / 182 - 1)) (xs (N / 182)) w l d) ∨
    (N % 182 = 0 ∧ 1 ≤ N / 182 ∧ Left (L := L) X g k) ∨
    (N = 0 ∧ ¬ Entered (L := L) X g k)

/-- **The invariant at a position of a lane's trace.** -/
@[expose]
def ValAt (xs : ℕ → Inputs) (w : ℕ) (X : Execution) (w0 l k : ℕ) : Prop :=
  ∀ d, stateAt (code L) X (w0 + l) k = some (some d) →
    Inv (L := L) xs w l X (w0 + l) k (ordinal X (w0 + l) k) d

/-- **The invariant of the warp after `N` matrix events.** -/
@[expose]
def Val (xs : ℕ → Inputs) (w : ℕ) (X : Execution) (w0 N : ℕ) : Prop :=
  ∀ l < 32, ∀ k, ordinal X (w0 + l) k = N → ValAt (L := L) xs w X w0 l k

/-! ## The induction on the number of matrix events -/

/-- A position past the end of a lane's trace: the state and the count do not change. -/
theorem valAt_of_none {xs : ℕ → Inputs} {w w0 l k : ℕ} (he : X.get (w0 + l, k) = none)
    (ih : ValAt (L := L) xs w X w0 l k) :
    ordinal X (w0 + l) (k + 1) = ordinal X (w0 + l) k ∧ ValAt (L := L) xs w X w0 l (k + 1) := by
  have hlen : (X.tr (w0 + l)).length ≤ k := by
    by_contra hlt
    have : (X.tr (w0 + l))[k]? = none := he
    rw [List.getElem?_eq_none_iff] at this
    omega
  have htake : (X.tr (w0 + l)).take (k + 1) = (X.tr (w0 + l)).take k := by
    rw [List.take_of_length_le (by omega), List.take_of_length_le hlen]
  have hord : ordinal X (w0 + l) (k + 1) = ordinal X (w0 + l) k := by
    simp only [ordinal, htake]
  have hst : stateAt (code L) X (w0 + l) (k + 1) = stateAt (code L) X (w0 + l) k := by
    rw [Frame.stateAt_of_le (Nat.le_trans hlen (Nat.le_succ k)), Frame.stateAt_of_le hlen]
  refine ⟨hord, fun d hd => ?_⟩
  rw [hord]
  have := ih d (hst ▸ hd)
  rcases this with h | h | ⟨h0, h1, k', hk', ho, hd'⟩ | ⟨h0, hne⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨h0, h1, k', by omega, by rw [hord]; exact ho, hd'⟩))
  · refine .inr (.inr (.inr ⟨h0, fun ⟨k', hk', d', hd', hs'⟩ => ?_⟩))
    rcases Nat.lt_or_ge k' (k + 1) with hlt | hge
    · exact hne ⟨k', by omega, d', hd', hs'⟩
    · have hk1 : k' = k + 1 := by omega
      subst hk1
      exact hne ⟨k, le_rfl, d', hst ▸ hd', hs'⟩

/-- **`Val` at 0** from the first state of each lane and the local step. -/
theorem val_zero {xs : ℕ → Inputs} {w w0 : ℕ} (h0 : ∀ l < 32, ValAt (L := L) xs w X w0 l 0)
    (hloc : ∀ l < 32, ∀ k e, X.get (w0 + l, k) = some e → isMatrix e = false →
      ordinal X (w0 + l) k = 0 → ValAt (L := L) xs w X w0 l k →
      ValAt (L := L) xs w X w0 l (k + 1)) :
    Val (L := L) xs w X w0 0 := by
  intro l hl k
  induction k with
  | zero => exact fun _ => h0 l hl
  | succ k ih =>
    intro hk
    cases he : X.get (w0 + l, k) with
    | none =>
      have hord : ordinal X (w0 + l) (k + 1) = ordinal X (w0 + l) k := by
        have hlen : (X.tr (w0 + l)).length ≤ k := by
          by_contra hlt
          have : (X.tr (w0 + l))[k]? = none := he
          rw [List.getElem?_eq_none_iff] at this
          omega
        simp only [ordinal, List.take_of_length_le (show (X.tr (w0 + l)).length ≤ k + 1 by omega),
          List.take_of_length_le hlen]
      exact (valAt_of_none he (ih (hord ▸ hk))).2
    | some e =>
      cases hmx : isMatrix e
      · have hord := ordinal_succ_of_not_matrix he hmx
        exact hloc l hl k e he hmx (hord ▸ hk) (ih (hord ▸ hk))
      · have hK : X.MatrixK (w0 + l, k) (ordinal X (w0 + l) k) := ⟨⟨e, he, hmx⟩, rfl⟩
        have hord := ordinal_succ_of_matrixK hK
        omega

/-- **`Val` at `N + 1`** from the matrix step at `N` and the local step at `N + 1`. -/
theorem val_succ {xs : ℕ → Inputs} {w w0 N : ℕ}
    (hm : ∀ l < 32, ∀ k, X.MatrixK (w0 + l, k) N → ValAt (L := L) xs w X w0 l (k + 1))
    (hloc : ∀ l < 32, ∀ k e, X.get (w0 + l, k) = some e → isMatrix e = false →
      ordinal X (w0 + l) k = N + 1 → ValAt (L := L) xs w X w0 l k →
      ValAt (L := L) xs w X w0 l (k + 1)) :
    Val (L := L) xs w X w0 (N + 1) := by
  intro l hl k
  induction k with
  | zero =>
    intro h
    simp [ordinal] at h
  | succ k ih =>
    intro hk
    cases he : X.get (w0 + l, k) with
    | none =>
      have hord : ordinal X (w0 + l) (k + 1) = ordinal X (w0 + l) k := by
        have hlen : (X.tr (w0 + l)).length ≤ k := by
          by_contra hlt
          have : (X.tr (w0 + l))[k]? = none := he
          rw [List.getElem?_eq_none_iff] at this
          omega
        simp only [ordinal, List.take_of_length_le (show (X.tr (w0 + l)).length ≤ k + 1 by omega),
          List.take_of_length_le hlen]
      exact (valAt_of_none he (ih (hord ▸ hk))).2
    | some e =>
      cases hmx : isMatrix e
      · have hord := ordinal_succ_of_not_matrix he hmx
        exact hloc l hl k e he hmx (hord ▸ hk) (ih (hord ▸ hk))
      · have hK : X.MatrixK (w0 + l, k) (ordinal X (w0 + l) k) := ⟨⟨e, he, hmx⟩, rfl⟩
        have hord := ordinal_succ_of_matrixK hK
        have hN : ordinal X (w0 + l) k = N := by omega
        exact hm l hl k (hN ▸ hK)

/-! ## The state of a lane at its matrix event, from the invariant -/

/-- **A lane at its matrix event of ordinal `N` is at the point of that event**, by `Val` at
`N`: the reference layer gives the site (`ComputeRef.site`); a lane in the tail or before the
loop is at another site, and a lane that left the loop makes no matrix event (`LoopExit` and
the count of matrix events, `ComputeRef.count`). -/
theorem ptOk_at_event (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N n : ℕ} (W : Warp L w0) (hN : N % 182 = n) {xs : ℕ → Inputs}
    (IH : Val (L := L) xs w X w0 N) {pt : Pt} {T : Table} {ip : ℕ}
    (hpt : Pt.ofMSite (ordSite n) = pt) (hnd : ((pointsAt n).map Prod.fst).Nodup)
    (hT : (pointsAt n)[ip]? = some (pt, T)) {l k : ℕ} {d : D} (hl : l < 32)
    (hk : X.MatrixK (w0 + l, k) N) (hσ : stateAt (code L) X (w0 + l) k = some (some d)) :
    PtOk (xs (N / 182)) w l (pt, T) d := by
  have ho := matrixK_ordinal hk
  have hinv := IH l hl k ho d hσ
  rw [ho] at hinv
  have hsite := R.site (w0 + l) k N d (W.compute l hl) hk hσ
  rw [hN] at hsite
  have hshape : pt.Shape d.site := hpt ▸ Pt.ofMSite_shape hsite
  have hmx : N % 182 = 0 → ∃ row, d.site = .matrixLoadMx 0 row := by
    intro h0
    have hn0 : n = 0 := by omega
    subst hn0
    exact hsite
  rcases hinv with h | ⟨h0, -, ht, -⟩ | ⟨h0, -, k', hk', ho', d0, hσ0, hs0⟩ | ⟨h0, hne⟩
  · rw [hN] at h
    exact h.pick hnd hT hshape
  · exfalso
    obtain ⟨row, hs⟩ := hmx h0
    rcases ht with ⟨row', hs', -⟩ | hs'
    · rw [hs] at hs'
      cases hs'
    · rw [hs] at hs'
      rcases hs' with h | h | h | h | h | h | h | h | h | h | h | h <;> cases h
  · exfalso
    have h1 := E (w0 + l) k' d0 (W.compute l hl) hσ0 hs0
    have h2 := matrixK_lt_countP hk
    have h3 := (R.count (w0 + l) (W.compute l hl)).1
    omega
  · exfalso
    obtain ⟨row, hs⟩ := hmx (by omega)
    exact hne ⟨k, le_rfl, d, hσ, .inr ⟨row, hs⟩⟩

/-- The invariant after a matrix event of ordinal `N` (not the last of the tile) at a point of
the next count. -/
theorem valAt_after {xs : ℕ → Inputs} {w w0 N n l k : ℕ} (hN : N % 182 = n) (hn : n + 1 < 182)
    (hk : X.MatrixK (w0 + l, k) N) {d' : D}
    (hσ' : stateAt (code L) X (w0 + l) (k + 1) = some (some d')) {q' : Pt × Table}
    (hq' : q' ∈ pointsAt (n + 1)) (hok : PtOk (xs (N / 182)) w l q' d') :
    ValAt (L := L) xs w X w0 l (k + 1) := by
  intro d hd
  have ho := ordinal_succ_of_matrixK hk
  rw [ho]
  have h1 : (N + 1) / 182 = N / 182 := by omega
  have h2 : (N + 1) % 182 = n + 1 := by omega
  have hdd : d = d' := Option.some.inj (Option.some.inj (hd.symm.trans hσ'))
  refine .inl ?_
  rw [h1, h2, hdd]
  exact ⟨q', hq', hok⟩

/-- The end of a matrix step: the machine's transition gives the state after the event, which
is at a point of the next count. -/
theorem step_done {xs : ℕ → Inputs} {w w0 N n l k : ℕ} (hN : N % 182 = n) (hn : n + 1 < 182)
    (hk : X.MatrixK (w0 + l, k) N) {d d' : D} {e : Event} (he : X.get (w0 + l, k) = some e)
    (hσ : stateAt (code L) X (w0 + l) k = some (some d))
    (hnx : Thread.next L (w0 + l) d e = some (some d')) {q' : Pt × Table}
    (hq' : q' ∈ pointsAt (n + 1)) (hok : PtOk (xs (N / 182)) w l q' d') :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) := by
  have hσ' : stateAt (code L) X (w0 + l) (k + 1) = some (some d') := by
    rw [stateAt_next he hσ]
    exact hnx
  exact ⟨⟨_, hσ'⟩, valAt_after hN hn hk hσ' hq' hok⟩

/-! ## The matrix step of a multiply-accumulate -/

/-- **The step across a multiply-accumulate.** `n` is an ordinal whose site is the `mma.sync`
at `pc` with the source registers `a0 … c3` (forms `regA A`, `regB B` and `regC C` or the zero
register in the table `T` of its point: `hchk`) and the destination registers `ds`, whose
result is the matrix `Z` (`hD`, an equation of `Math/Fragments.lean`). `hnext` is the machine's
transition at the site: a successor `after` under the condition `Cd` of the run of scalar
instructions that follows (`True` when there is none). `M` is the table after the event
(`hsub`), and `hpost` says that on slots that satisfy `M` the condition holds and the successor
is at the point `q'` of the next count. Then, from `Val` at `N` (all 32 lanes), a lane that
makes the event is alive after it and satisfies the invariant. -/
theorem mma_step (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N n : ℕ} (W : Warp L w0) (hN : N % 182 = n) (hn : n + 1 < 182) {jj : Fin 104}
    (hord : ordSite n = .mma jj) {pc : ℕ} (hpc : (Site.warpMma jj).pc = pc) {ins : Instr}
    {i : MatrixInstr} (hcode : kernel.code[pc]? = some ins) (hins : ins.op = .matrix i)
    (hop : i.op = .mma mma16) (hrule : i.rule = some .threadMma)
    {a0 a1 a2 a3 b0 b1 c0 c1 c2 c3 : ℕ}
    (hsrcs : i.srcs = [a0, a1, a2, a3, b0, b1, c0, c1, c2, c3].map .reg)
    (hlive : ([a0, a1, a2, a3, b0, b1, c0, c1, c2, c3].all fun r =>
      (Ref.live pc).contains r) = true)
    {T : Table} {ip : ℕ} (hnd : ((pointsAt n).map Prod.fst).Nodup)
    (hT : (pointsAt n)[ip]? = some (.mma jj, T)) {A B Z : Mat} {C : Option Mat}
    (hchk : mmaCheck T [a0, a1, a2, a3, b0, b1, c0, c1, c2, c3] A B C = true)
    (hD : ∀ x w, Z.eval x w = mmaReal (A.eval x w) (B.eval x w) (accEval x w C))
    {ds : List ℕ} (hdn : ds.Nodup) (hdl : ds.length = 4) {Cd : D → List Value → Prop}
    {after : Launch → ℕ → D → List Value → D}
    (hnext : ∀ (g : ℕ) (d : D) (own recv : List (Option Byte)) (vs : List Value),
      d.site = .warpMma jj → matrixVals 32 4 recv = .ok vs →
      Thread.next L g d ⟨pc, .matrix (.mma mma16) own recv⟩ =
        across (Cd d vs) (after L g d vs))
    {M : Table} (hsub : Table.sub M T (ds.zip (accForms Z)) = true) {q' : Pt × Table}
    (hq' : q' ∈ pointsAt (n + 1))
    (hpost : ∀ x l g d vs, l < 32 → M.Holds x w l (valueEx d.x (ds.zip vs)) →
      Cd d vs ∧ PtOk x w l q' (after L g d vs))
    {xs : ℕ → Inputs} (IH : Val (L := L) xs w X w0 N) {l k : ℕ} (hl : l < 32)
    (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) := by
  have hordN : ordSite (N % 182) = .mma jj := by rw [hN]; exact hord
  have hgood : ∀ l' < 32, ∀ k' d', X.MatrixK (w0 + l', k') N →
      stateAt (code L) X (w0 + l') k' = some (some d') →
      d'.site = .warpMma jj ∧ T.Holds (xs (N / 182)) w l' d'.x := fun l' hl' k' d' hk' hσ' =>
    ptOk_at_event R E W hN IH (by rw [hord]; rfl) hnd hT hl' hk' hσ'
  obtain ⟨own, he⟩ := mma_event F R W hordN hpc hcode hins hop hrule hsrcs hlive
    (accOperands (xs (N / 182)) w A B C)
    (fun l' hl' k' d' hk' hσ' hs' => mma_values hchk (hgood l' hl' k' d' hk' hσ').2
      (R.zero _ _ _ _ (W.compute l' hl') hσ' hs'))
    hl hk
  obtain ⟨e, d, he', -, hσ⟩ := state_of_matrixK F hk
  obtain ⟨hs, hTd⟩ := hgood l hl k d hk hσ
  have hvs : matrixVals 32 4 _ = .ok ((List.range 4).map fun r => Value.float .f32
      (mmaReal (A.eval (xs (N / 182)) w) (B.eval (xs (N / 182)) w)
        (accEval (xs (N / 182)) w C) (cRow l r) (cCol l r))) := matrixVals_mma _ l
  have hM : M.Holds (xs (N / 182)) w l (valueEx d.x (ds.zip _)) :=
    Table.step hdn (by rw [hdl]; rfl) (by rw [hdl]; simp) hTd hsub fun r h =>
      accForms_hold (hD _ _) r (by rw [hdl] at h; exact h)
  obtain ⟨hc, hok⟩ := hpost _ l (w0 + l) d _ hl hM
  exact step_done hN hn hk he hσ ((hnext _ d _ _ _ hs hvs).trans (across_pos hc)) hq' hok

/-- **The event of a lane at a multiply-accumulate**: a lane at an `mma.sync` whose source
registers hold their forms makes the matrix event of the instruction, and contributes the
bytes of the registers of the real matrices `A`, `B` and `C`. -/
theorem mma_parts (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {jj : Fin 104} {pc : ℕ} (hpc : (Site.warpMma jj).pc = pc) {ins : Instr} {i : MatrixInstr}
    (hcode : kernel.code[pc]? = some ins) (hins : ins.op = .matrix i)
    (hop : i.op = .mma mma16) (hrule : i.rule = some .threadMma)
    {a0 a1 a2 a3 b0 b1 c0 c1 c2 c3 : ℕ}
    (hsrcs : i.srcs = [a0, a1, a2, a3, b0, b1, c0, c1, c2, c3].map .reg)
    (hlive : ([a0, a1, a2, a3, b0, b1, c0, c1, c2, c3].all fun r =>
      (Ref.live pc).contains r) = true)
    {T : Table} {A B : Mat} {C : Option Mat}
    (hchk : mmaCheck T [a0, a1, a2, a3, b0, b1, c0, c1, c2, c3] A B C = true)
    {x : Inputs} {l k : ℕ} (hl : l < 32) {d : D} {e : Event}
    (hσ : stateAt (code L) X (w0 + l) k = some (some d)) (he : X.get (w0 + l, k) = some e)
    (hok : PtOk x w l (.mma jj, T) d) :
    ∃ recv, e = ⟨pc, .matrix (.mma mma16)
      (mmaParts (regA (A.eval x w)) (regB (B.eval x w)) (accRegs x w C) l) recv⟩ := by
  obtain ⟨hs, hT⟩ := hok
  have hs : d.site = .warpMma jj := hs
  have hz := R.zero _ _ _ _ (W.compute l hl) hσ hs
  have hv := mma_values (x := x) (w := w) (l := l) hchk hT hz
  have hpc' : d.site.pc = pc := by rw [hs]; exact hpc
  have hops := accOperands x w A B C
  have hb4 : ∀ r ∈ [a0, a1, a2, a3, b0, b1, c0, c1, c2, c3], (valueOf d r).bytes = 4 := by
    have hall : ∀ v ∈ [a0, a1, a2, a3, b0, b1, c0, c1, c2, c3].map (valueOf d),
        v.bytes = 4 := by
      rw [hv]
      intro v hv'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
      rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact (hops.c l hl 0 (by omega)).bytes
      · exact (hops.c l hl 1 (by omega)).bytes
      · exact (hops.c l hl 2 (by omega)).bytes
      · exact (hops.c l hl 3 (by omega)).bytes
    exact fun r hr => hall _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
  have hlive' : ∀ r ∈ [a0, a1, a2, a3, b0, b1, c0, c1, c2, c3],
      r ∈ Ref.live d.site.pc := by
    intro r hr
    rw [hpc']
    simpa using List.all_eq_true.mp hlive r hr
  obtain ⟨recv, hrecv⟩ := mma_shape F he hσ (by rw [hpc']; exact hcode) hins hop hrule
    hsrcs rfl rfl hlive' hb4
  refine ⟨recv, ?_⟩
  rw [hrecv, hpc', hv]
  exact congrArg (fun own => (⟨pc, .matrix (.mma mma16) own recv⟩ : Event))
    (ownBytes_mma (regA (Mat.eval x w A)) (regB (Mat.eval x w B)) (accRegs x w C) l)

/-- **The local step at a multiply-accumulate**: a lane at an `mma.sync` whose source registers
hold their forms makes a matrix event next, so an event that is no matrix event does not occur
there. -/
theorem mma_local (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 w : ℕ} (W : Warp L w0)
    {jj : Fin 104} {pc : ℕ} (hpc : (Site.warpMma jj).pc = pc) {ins : Instr} {i : MatrixInstr}
    (hcode : kernel.code[pc]? = some ins) (hins : ins.op = .matrix i)
    (hop : i.op = .mma mma16) (hrule : i.rule = some .threadMma)
    {a0 a1 a2 a3 b0 b1 c0 c1 c2 c3 : ℕ}
    (hsrcs : i.srcs = [a0, a1, a2, a3, b0, b1, c0, c1, c2, c3].map .reg)
    (hlive : ([a0, a1, a2, a3, b0, b1, c0, c1, c2, c3].all fun r =>
      (Ref.live pc).contains r) = true)
    {T : Table} {A B : Mat} {C : Option Mat}
    (hchk : mmaCheck T [a0, a1, a2, a3, b0, b1, c0, c1, c2, c3] A B C = true)
    {x : Inputs} {l k : ℕ} (hl : l < 32) {d : D} {e : Event}
    (hσ : stateAt (code L) X (w0 + l) k = some (some d)) (he : X.get (w0 + l, k) = some e)
    (hok : PtOk x w l (.mma jj, T) d) : isMatrix e = true := by
  obtain ⟨recv, rfl⟩ :=
    mma_parts F R W hpc hcode hins hop hrule hsrcs hlive hchk hl hσ he hok
  rfl

/-- **The operands of the multiply-accumulates** of the warp, at ordinal `N`: an instance of
an `mma` (all 32 lanes at their matrix event of ordinal `N`) is the bf16 `m16n8k16` form and
its lanes contribute the registers of real matrices (the statement of
`DirectFacts.mmaOperands`, for one warp and one ordinal). -/
@[expose]
def MmaClaim (X : Execution) (w0 N : ℕ) : Prop :=
  ∀ pc s parts, WarpInstance X w0 N pc (.mma s) parts →
    s = mma16 ∧ ∃ ra rb rc a b c, Operands ra rb rc a b c ∧
      ∀ l < 32, parts l = mmaParts ra rb rc l

/-- `MmaClaim` at an ordinal of an `mma.sync`, from `Val`. -/
theorem mma_claim (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N n : ℕ} (W : Warp L w0) (hN : N % 182 = n) {jj : Fin 104}
    (hord : ordSite n = .mma jj) {pc : ℕ} (hpc : (Site.warpMma jj).pc = pc) {ins : Instr}
    {i : MatrixInstr} (hcode : kernel.code[pc]? = some ins) (hins : ins.op = .matrix i)
    (hop : i.op = .mma mma16) (hrule : i.rule = some .threadMma)
    {a0 a1 a2 a3 b0 b1 c0 c1 c2 c3 : ℕ}
    (hsrcs : i.srcs = [a0, a1, a2, a3, b0, b1, c0, c1, c2, c3].map .reg)
    (hlive : ([a0, a1, a2, a3, b0, b1, c0, c1, c2, c3].all fun r =>
      (Ref.live pc).contains r) = true)
    {T : Table} {ip : ℕ} (hnd : ((pointsAt n).map Prod.fst).Nodup)
    (hT : (pointsAt n)[ip]? = some (.mma jj, T)) {A B : Mat} {C : Option Mat}
    (hchk : mmaCheck T [a0, a1, a2, a3, b0, b1, c0, c1, c2, c3] A B C = true)
    {xs : ℕ → Inputs} (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N := by
  intro pc' s parts hI
  have key : ∀ l < 32, s = mma16 ∧ parts l = mmaParts (regA (A.eval (xs (N / 182)) w))
      (regB (B.eval (xs (N / 182)) w)) (accRegs (xs (N / 182)) w C) l := by
    intro l hl
    obtain ⟨j, recv, he, hk⟩ := hI l hl
    obtain ⟨e, d, -, -, hσ⟩ := state_of_matrixK F hk
    have hok := ptOk_at_event R E W hN IH (by rw [hord]; rfl) hnd hT hl hk hσ
    obtain ⟨recv', he'⟩ :=
      mma_parts F R W hpc hcode hins hop hrule hsrcs hlive hchk hl hσ he hok
    injection he' with h1 h2
    injection h2 with h3 h4 h5
    injection h3 with h6
    exact ⟨h6, h4⟩
  exact ⟨(key 0 (by omega)).1, _, _, _, _, _, _, accOperands (xs (N / 182)) w A B C,
    fun l hl => (key l hl).2⟩

/-! ## The steps of a load -/

/-- `e` is a warp matrix event of an operation that is no multiply-accumulate. -/
@[expose]
def MoveEv (e : Event) : Prop :=
  ∃ pc op own recv, e = ⟨pc, .matrix op own recv⟩ ∧ ∀ s, op ≠ .mma s

theorem MoveEv.isMatrix {e : Event} (h : MoveEv e) : isMatrix e = true := by
  obtain ⟨pc, op, own, recv, rfl, -⟩ := h
  rfl

/-- Two matrix events of a thread with the same ordinal are the same event. -/
theorem matrixK_pos_unique {g i j n : ℕ} (h : X.MatrixK (g, i) n) (h' : X.MatrixK (g, j) n) :
    i = j := by
  rcases Nat.lt_trichotomy i j with h1 | h1 | h1
  · exact absurd (matrixK_lt_of_lt h h' h1) (lt_irrefl _)
  · exact h1
  · exact absurd (matrixK_lt_of_lt h' h h1) (lt_irrefl _)

/-- A list of 16 optional bytes, read back entry by entry. -/
theorem rowPart_getElem {row : List (Option Byte)} (h : row.length = 16) (s : ℕ) :
    rowPart (fun (_ : ℕ) k => row[k]?.join) s = row := by
  apply List.ext_getElem?
  intro k
  unfold rowPart
  by_cases hk : k < 16
  · have hk' : k < row.length := by omega
    simp [List.getElem?_eq_getElem hk', hk]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem VRow.length {x : Inputs} {w bi l : ℕ} {row : List (Option Byte)}
    (h : VRow x w bi l row) : row.length = 16 := by
  rcases h with ⟨n, -, rfl⟩ | ⟨-, rfl⟩ <;> simp

/-- **The rows of the 32 lanes at the matrix event of a load, and the values a lane
receives.** When every lane that is at the event holds a row of the source `s` (`hgood`), there
is one family `rows` of the 32 rows that the lanes hold; all its bytes are known; and the bytes
lane `l` receives rebuild into four values that satisfy the forms of the source. For a source
of payloads the rows are those of the arrays; for `v` they are the rows the lanes read (every
lane has made the event when one has), whatever bit patterns they hold. -/
theorem load_rows (F : Followed L mem0 X) (R : ComputeRef P L X) {w0 N : ℕ} (W : Warp L w0)
    {j : Fin 44} (hordN : ordSite (N % 182) = .load j) {x : Inputs} {w : ℕ} (s : LoadSrc)
    (hgood : ∀ l' < 32, ∀ k' d' row, X.MatrixK (w0 + l', k') N →
      stateAt (code L) X (w0 + l') k' = some (some d') → d'.site = .matrixLoadMx j row →
      s.RowOk x w l' row)
    {l k : ℕ} (hl : l < 32) (hk : X.MatrixK (w0 + l, k) N) :
    ∃ rows : ℕ → ℕ → Option Byte,
      (∀ l' < 32, ∀ k' d' row, X.MatrixK (w0 + l', k') N →
        stateAt (code L) X (w0 + l') k' = some (some d') → d'.site = .matrixLoadMx j row →
        row = rowPart rows l') ∧
      (∀ l' < 32, (rowPart rows l').all Option.isSome = true) ∧
      ∃ vs : List Value, matrixVals 32 4 (regPart (ldByte s.trans rows) l) = .ok vs ∧
        vs.length = 4 ∧
        ∀ r (h1 : r < s.forms.length) (h2 : r < vs.length), (s.forms[r]).Holds x w l vs[r] := by
  by_cases hpay : s.payload = true
  · refine ⟨matRows bf16Enc (s.tiles x w), ?_, fun l' _ => s.row_all x w l', s.vals x w l,
      s.vals_ok x w hl, s.vals_length x w l, ?_⟩
    · intro l' hl' k' d' row hk' hσ' hs'
      exact (LoadSrc.rowOk_payload hpay).mp (hgood l' hl' k' d' row hk' hσ' hs')
    · intro r h1 h2
      exact s.forms_hold x w l hpay r (by rw [LoadSrc.forms_length] at h1; exact h1)
  · cases s with
    | values bi =>
      have hex : ∀ l' : ℕ, ∃ row : List (Option Byte), l' < 32 →
          (VRow x w bi l' row ∧ ∀ k' d' row', X.MatrixK (w0 + l', k') N →
            stateAt (code L) X (w0 + l') k' = some (some d') →
            d'.site = .matrixLoadMx j row' → row' = row) := by
        intro l'
        by_cases hl' : l' < 32
        · obtain ⟨k', hk'⟩ := lanes_of_event F.consistent F.block W.lane0 hl hk
            (no_short_exit F R W hl hk) hl'
          obtain ⟨e', d', he', -, hσ'⟩ := state_of_matrixK F hk'
          have hs := R.site (w0 + l') k' N d' (W.compute l' hl') hk' hσ'
          rw [hordN] at hs
          obtain ⟨row, hs'⟩ : ∃ row, d'.site = .matrixLoadMx j row := hs
          refine ⟨row, fun _ => ⟨hgood l' hl' k' d' row hk' hσ' hs', ?_⟩⟩
          intro k'' d'' row' hk'' hσ'' hs''
          have hkk : k'' = k' := matrixK_pos_unique hk'' hk'
          subst hkk
          have hdd : d'' = d' := Option.some.inj (Option.some.inj (hσ''.symm.trans hσ'))
          subst hdd
          rw [hs'] at hs''
          cases hs''
          rfl
        · exact ⟨[], fun h => absurd h hl'⟩
      choose rowL hrowL using hex
      have hpart : ∀ l' < 32, rowPart (fun l'' k => (rowL l'')[k]?.join) l' = rowL l' :=
        fun l' hl' => rowPart_getElem (hrowL l' hl').1.length l'
      obtain ⟨v0, v1, v2, v3, hmv, f0, f1, f2, f3⟩ :=
        raw_vals (rows := fun l'' k => (rowL l'')[k]?.join) (x := x) (w := w) (bi := bi)
          (fun s' hs' => by rw [hpart s' hs']; exact (hrowL s' hs').1) hl
      refine ⟨fun l'' k => (rowL l'')[k]?.join, ?_, ?_, [v0, v1, v2, v3], hmv, rfl, ?_⟩
      · intro l' hl' k' d' row hk' hσ' hs'
        rw [hpart l' hl']
        exact (hrowL l' hl').2 k' d' row hk' hσ' hs'
      · intro l' hl'
        rw [hpart l' hl']
        exact (hrowL l' hl').1.all
      · intro r h1 h2
        have hr : r < 4 := h2
        interval_cases r
        · exact f0
        · exact f1
        · exact f2
        · exact f3
    | tilesA M => exact absurd rfl hpay
    | state bi m => exact absurd rfl hpay
    | restored m => exact absurd rfl hpay

/-- **The step across the matrix event of an `ldmatrix`.** `n` is an ordinal whose site is the
`j`-th `ldmatrix` with destination registers `ds`. From `Val` at `N` (every lane at the event
holds a row of the source), a lane that makes the event receives registers that satisfy the
forms of the source, is alive after it and satisfies the invariant at the point `q'` of the
next count. -/
theorem load_step (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N n : ℕ} (W : Warp L w0) (hN : N % 182 = n) (hn : n + 1 < 182) {j : Fin 44}
    (hord : ordSite n = .load j) {ins : Instr} {i : MatrixInstr}
    (hcode : kernel.code[(Site.matrixLoad j).pc]? = some ins) (hins : ins.op = .matrix i)
    (hop : i.op = .move (ld4 (loadSrc j).trans)) (hrule : i.rule = some .threadMatrix)
    {T : Table} {ip : ℕ} (hnd : ((pointsAt n).map Prod.fst).Nodup)
    (hT : (pointsAt n)[ip]? = some (.mx j, T)) {ds : List ℕ} (hdn : ds.Nodup)
    (hdl : ds.length = 4) {after : Launch → ℕ → D → List Value → D}
    (hnext : ∀ (g : ℕ) (d : D) (row own recv : List (Option Byte)) (vs : List Value),
      d.site = .matrixLoadMx j row → matrixVals 32 4 recv = .ok vs →
      Thread.next L g d ⟨(Site.matrixLoad j).pc, .matrix (.move (ld4 (loadSrc j).trans)) own recv⟩
        = some (some (after L g d vs)))
    (hx : ∀ g d vs, (after L g d vs).x = valueEx d.x (ds.zip vs)) {q' : Pt × Table}
    (hq' : q' ∈ pointsAt (n + 1)) (hat : ∀ x l g d vs, q'.1.At x w l (after L g d vs))
    (hsub : Table.sub q'.2 T (ds.zip (loadSrc j).forms) = true)
    {xs : ℕ → Inputs} (IH : Val (L := L) xs w X w0 N) {l k : ℕ} (hl : l < 32)
    (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) := by
  have hordN : ordSite (N % 182) = .load j := by rw [hN]; exact hord
  have hgood : ∀ l' < 32, ∀ k' d' row, X.MatrixK (w0 + l', k') N →
      stateAt (code L) X (w0 + l') k' = some (some d') → d'.site = .matrixLoadMx j row →
      (loadSrc j).RowOk (xs (N / 182)) w l' row ∧ T.Holds (xs (N / 182)) w l' d'.x := by
    intro l' hl' k' d' row hk' hσ' hs'
    obtain ⟨⟨row', hs'', hr⟩, hTd⟩ :=
      ptOk_at_event R E W hN IH (by rw [hord]; rfl) hnd hT hl' hk' hσ'
    rw [hs'] at hs''
    cases hs''
    exact ⟨hr, hTd⟩
  obtain ⟨rows, hrows, hall, vs, hvs, hvl, hvf⟩ := load_rows F R W hordN (loadSrc j)
    (fun l' hl' k' d' row hk' hσ' hs' => (hgood l' hl' k' d' row hk' hσ' hs').1) hl hk
  obtain ⟨own, he⟩ := load_event F R W hordN hcode hins hop hrule hrows hall hl hk
  obtain ⟨e, d, he', -, hσ⟩ := state_of_matrixK F hk
  have hs := R.site (w0 + l) k N d (W.compute l hl) hk hσ
  rw [hordN] at hs
  obtain ⟨row, hs'⟩ : ∃ row, d.site = .matrixLoadMx j row := hs
  have hTd := (hgood l hl k d row hk hσ hs').2
  have hM : q'.2.Holds (xs (N / 182)) w l (valueEx d.x (ds.zip vs)) :=
    Table.step hdn (by rw [hdl, LoadSrc.forms_length]) (by rw [hdl, hvl]) hTd hsub
      fun r _ => hvf r _ _
  exact step_done hN hn hk he hσ (hnext _ d row _ _ _ hs' hvs) hq'
    ⟨hat _ _ _ _ _, by rw [hx]; exact hM⟩

/-! ## The statement of a local step, per point -/

/-- **The row a lane reads**, as a statement about one state `d` and its event `e`: if the state
is at the first event of an `ldmatrix`, the event is a read that returns a row of the load's
source for the arrays `x`. -/
@[expose]
def RowRead (x : Inputs) (w l : ℕ) (d : D) (e : Event) : Prop :=
  ∀ j : Fin 44, d.site = .matrixLoad j →
    ∃ pc a row, e = ⟨pc, .rd a row⟩ ∧ (loadSrc j).RowOk x w l row

/-- **The local step at a point.** A lane at the point `q` (of count `n`, in tile `N / 182`)
whose next event is no matrix event, and reads a row of its tile if it is a row read
(`RowRead`), is alive after it, at a point of the same count. -/
@[expose]
def PtStep (xs : ℕ → Inputs) (w : ℕ) (X : Execution) (w0 l k N n : ℕ) (q : Pt × Table) : Prop :=
  ∀ d e, stateAt (code L) X (w0 + l) k = some (some d) → X.get (w0 + l, k) = some e →
    isMatrix e = false → ordinal X (w0 + l) k = N → RowRead (xs (N / 182)) w l d e →
    PtOk (xs (N / 182)) w l q d →
    ∃ d', Thread.next L (w0 + l) d e = some (some d') ∧
      ∃ q' ∈ pointsAt n, PtOk (xs (N / 182)) w l q' d'

/-- The points at which a lane makes its matrix event. -/
@[expose]
def Pt.isMatrix : Pt → Bool
  | .mx _ | .mma _ | .mov _ | .st _ => true
  | _ => false

/-- **At a matrix point only a matrix event occurs**, and it is a multiply-accumulate only at
the point of an `mma.sync`. -/
@[expose]
def PtMatrix (xs : ℕ → Inputs) (w : ℕ) (X : Execution) (w0 l k N : ℕ) (q : Pt × Table) : Prop :=
  ∀ d e, stateAt (code L) X (w0 + l) k = some (some d) → X.get (w0 + l, k) = some e →
    PtOk (xs (N / 182)) w l q d →
    isMatrix e = true ∧
      ((∃ pc s own recv, e = ⟨pc, .matrix (.mma s) own recv⟩) → ∃ j, q.1 = .mma j)

/-- **What is proved at each point of a count**: the local step, and for a matrix point that
only its matrix event occurs there. -/
@[expose]
def PtLocal (xs : ℕ → Inputs) (w : ℕ) (X : Execution) (w0 l k N n : ℕ) (q : Pt × Table) : Prop :=
  PtStep (L := L) xs w X w0 l k N n q ∧
    (q.1.isMatrix = true → PtMatrix (L := L) xs w X w0 l k N q)

theorem PtLocal.of_step {xs : ℕ → Inputs} {w w0 l k N n : ℕ} {q : Pt × Table}
    (hq : q.1.isMatrix = false) (h : PtStep (L := L) xs w X w0 l k N n q) :
    PtLocal (L := L) xs w X w0 l k N n q :=
  ⟨h, fun hm => by rw [hq] at hm; cases hm⟩

theorem PtLocal.of_matrix {xs : ℕ → Inputs} {w w0 l k N n : ℕ} {q : Pt × Table}
    (h : PtMatrix (L := L) xs w X w0 l k N q) : PtLocal (L := L) xs w X w0 l k N n q :=
  ⟨fun d e hσ he hnm _ _ hok => absurd hnm (by rw [(h d e hσ he hok).1]; simp), fun _ => h⟩

/-- A point of an `mma.sync`, from "only a matrix event occurs there". -/
theorem PtLocal.of_mma {xs : ℕ → Inputs} {w w0 l k N n : ℕ} {j : Fin 104} {T : Table}
    (h : ∀ d e, stateAt (code L) X (w0 + l) k = some (some d) → X.get (w0 + l, k) = some e →
      PtOk (xs (N / 182)) w l (.mma j, T) d → isMatrix e = true) :
    PtLocal (L := L) xs w X w0 l k N n (.mma j, T) :=
  .of_matrix fun d e hσ he hok => ⟨h d e hσ he hok, fun _ => ⟨j, rfl⟩⟩

/-- A matrix point of a load, a `movmatrix` or a store, from the shape of its event. -/
theorem PtLocal.of_move {xs : ℕ → Inputs} {w w0 l k N n : ℕ} {q : Pt × Table}
    (h : ∀ d e, stateAt (code L) X (w0 + l) k = some (some d) → X.get (w0 + l, k) = some e →
      PtOk (xs (N / 182)) w l q d → MoveEv e) :
    PtLocal (L := L) xs w X w0 l k N n q :=
  .of_matrix fun d e hσ he hok => by
    obtain ⟨pc, op, own, recv, rfl, hop⟩ := h d e hσ he hok
    refine ⟨rfl, ?_⟩
    rintro ⟨pc', s, own', recv', h'⟩
    cases h'
    exact absurd rfl (hop s)

/-- **The local step of a count** (`n ≠ 0`), from what is proved at its points: across an
event that is no matrix event (a read of a row of the tile if it is a row read, `hrd`) the lane
is alive and the invariant is kept. -/
theorem local_step {xs : ℕ → Inputs} {w w0 N n l k : ℕ} (hN : N % 182 = n) (hn0 : n ≠ 0)
    {e : Event} (he : X.get (w0 + l, k) = some e) (hnm : isMatrix e = false)
    (hk : ordinal X (w0 + l) k = N)
    (hrd : ∀ d, stateAt (code L) X (w0 + l) k = some (some d) →
      RowRead (xs (N / 182)) w l d e)
    (hpts : AllOf (PtLocal (L := L) xs w X w0 l k N n) (pointsAt n))
    (IH : ValAt (L := L) xs w X w0 l k) :
    (∀ d, stateAt (code L) X (w0 + l) k = some (some d) →
        ∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) := by
  subst hN
  have hord' := ordinal_succ_of_not_matrix he hnm
  have key : ∀ d, stateAt (code L) X (w0 + l) k = some (some d) →
      ∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d') ∧
        Inv (L := L) xs w l X (w0 + l) (k + 1) N d' := by
    intro d hσ
    have hinv := IH d hσ
    rw [hk] at hinv
    rcases hinv with ⟨q, hq, hok⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
    · obtain ⟨d'', hnx, q', hq', hok'⟩ :=
        (hpts.mem q hq).1 d e hσ he hnm hk (hrd d hσ) hok
      exact ⟨d'', by rw [stateAt_next he hσ, hnx], .inl ⟨q', hq', hok'⟩⟩
    · exact absurd h0 hn0
    · exact absurd h0 hn0
    · exact absurd (by omega) hn0
  refine ⟨fun d hσ => (key d hσ).imp fun _ h => h.1, ?_⟩
  intro d' hd'
  cases hσ : stateAt (code L) X (w0 + l) k with
  | none => rw [stateAt_succ (C := code L) he, hσ] at hd'; cases hd'
  | some σ =>
    cases σ with
    | none => rw [stateAt_succ (C := code L) he, hσ] at hd'; cases hd'
    | some d =>
      obtain ⟨d'', hσ'', hinv⟩ := key d hσ
      have hdd : d' = d'' := Option.some.inj (Option.some.inj (hd'.symm.trans hσ''))
      rw [hord', hk, hdd]
      exact hinv

/-- **The row read of an `ldmatrix`**: the lane reads a row of the source (`RowRead`) and moves
to the second event with that row. `hnext` is the machine's transition. -/
theorem rd_local {w0 w n : ℕ} {j : Fin 44} {T : Table}
    (hnext : ∀ (g : ℕ) (d : D) (pc : ℕ) (a : Acc) (bs : List (Option Byte)),
      d.site = .matrixLoad j →
      Thread.next L g d ⟨pc, .rd a bs⟩ = ldRow d bs (.matrixLoadMx j))
    (hq' : (Pt.mx j, T) ∈ pointsAt n) {xs : ℕ → Inputs} {l k N : ℕ} :
    PtStep (L := L) xs w X w0 l k N n (.rd j, T) := by
  intro d e hσ he _ hk hrd ⟨hs, hT⟩
  have hs : d.site = .matrixLoad j := hs
  obtain ⟨pc, a, row, rfl, hr⟩ := hrd j hs
  refine ⟨⟨.matrixLoadMx j row, d.w, d.p, d.x⟩, ?_, _, hq', ⟨row, rfl, hr⟩, hT⟩
  rw [hnext _ d pc a row hs, ldRow, ite_eq_left hr.all]

/-- At the second event of an `ldmatrix` only its matrix event occurs. -/
theorem mx_event (F : Followed L mem0 X) {w0 w : ℕ} {j : Fin 44} {T : Table} {ins : Instr}
    {i : MatrixInstr} {m : MatrixMove}
    (hcode : kernel.code[(Site.matrixLoad j).pc]? = some ins) (hins : ins.op = .matrix i)
    (hop : i.op = .move m) (hrule : i.rule = some .threadMatrix) (hst : m.store = false)
    (hmr : m.num * m.rows = 32) {x : Inputs} {l k : ℕ} {d : D} {e : Event}
    (hσ : stateAt (code L) X (w0 + l) k = some (some d)) (he : X.get (w0 + l, k) = some e)
    (hok : PtOk x w l (.mx j, T) d) : MoveEv e := by
  obtain ⟨⟨row, hs, hr⟩, -⟩ := hok
  obtain ⟨recv, hrecv⟩ := loadMx_shape (bs := row) F he hσ
    (by rw [hs]; exact hcode) hins hop hrule hst hmr (by rw [hs]; rfl) (by rw [hs]; rfl) hr.all
  exact ⟨_, _, _, _, hrecv, fun s h => by cases h⟩

/-- **A scalar load of the tile loop**: the lane reads the bytes of the load's source
(`ScalarsRead`; `s` is the source), which rebuild into a value `v` with the form `f` (`hval`);
the machine writes it to register `r` and evaluates the run that follows under the condition
`Cd`. `M` is the table after the load, `hpost` as in `mma_step`. -/
theorem ld_local {w0 w n : ℕ} {i : Fin 178} (hi : 159 ≤ i.val) (hi' : i.val < 177) {T : Table}
    {r : ℕ} {f : Form} {ldf : List (Option Byte) → Exec Value} {s : ScalarSrc}
    (hsrc : scalarSrc i = s)
    (hval : ∀ x l bs, s.Bytes x l bs → ∃ v, ldf bs = .ok v ∧ f.Holds x w l v)
    {Cd : D → Value → Prop} {after : Launch → ℕ → D → Value → D}
    (hnext : ∀ (g : ℕ) (d : D) (pc : ℕ) (a : Acc) (bs : List (Option Byte)) (v : Value),
      d.site = .load i → ldf bs = .ok v →
      Thread.next L g d ⟨pc, .rd a bs⟩ = across (Cd d v) (after L g d v))
    {M : Table} (hsub : Table.sub M T [(r, f)] = true) {q' : Pt × Table}
    (hq' : q' ∈ pointsAt n)
    (hpost : ∀ x l g d v, l < 32 → M.Holds x w l (valueEx d.x [(r, v)]) →
      Cd d v ∧ PtOk x w l q' (after L g d v))
    {xs : ℕ → Inputs} (hsc : ScalarsRead (L := L) xs X w0) {l k N : ℕ} (hl : l < 32) :
    PtStep (L := L) xs w X w0 l k N n (.ld i, T) := by
  intro d e hσ he _ hk _ ⟨hs, hT⟩
  have hs : d.site = .load i := hs
  -- rewrite the source before naming the bytes: a hypothesis about `scalarSrc ↑i` with a
  -- variable `i` sends later weak-head normalisations into the table lookup
  have hread := hsc l hl k d e i hi hi' hσ hs he
  rw [hk, hsrc] at hread
  obtain ⟨pc, a, bs, rfl, hb⟩ := hread
  obtain ⟨v, hv, hf⟩ := hval (xs (N / 182)) l bs hb
  have hM : M.Holds (xs (N / 182)) w l (valueEx d.x [(r, v)]) :=
    Table.step (ds := [r]) (fs := [f]) (vs := [v]) (List.nodup_singleton r) rfl rfl hT hsub
      fun j hj => by
        have hj0 : j = 0 := by simpa using hj
        subst hj0
        exact hf
  obtain ⟨hc, hok⟩ := hpost _ l (w0 + l) d v hl hM
  exact ⟨_, (hnext _ d pc a bs v hs hv).trans (across_pos hc), q', hq', hok⟩

/-- **The row write of an `stmatrix`**: the lane writes its row (`ComputeRef.storeRow`) and the
machine evaluates the run that follows under the condition `Cd`; `hpost` as in `mma_step`, on
the table of the point (the write changes no register). -/
theorem wr_local (R : ComputeRef P L X) {w0 w n : ℕ} (W : Warp L w0) {j : Fin 18} {T : Table}
    {Cd : D → Prop} {after : Launch → ℕ → D → D}
    (hnext : ∀ (g : ℕ) (d : D) (row : List (Option Byte)) (pc : ℕ) (a : Acc) (bs : List Byte),
      d.site = .matrixStoreWr j row →
      Thread.next L g d ⟨pc, .wr a bs⟩ = across (Cd d) (after L g d))
    {q' : Pt × Table} (hq' : q' ∈ pointsAt n)
    (hpost : ∀ x l g d, l < 32 → T.Holds x w l d.x → Cd d ∧ PtOk x w l q' (after L g d))
    {xs : ℕ → Inputs} {l k N : ℕ} (hl : l < 32) :
    PtStep (L := L) xs w X w0 l k N n (.wr j, T) := by
  intro d e hσ he _ _ _ ⟨⟨row, hs, _⟩, hT⟩
  obtain ⟨a, rfl, -, -⟩ := R.storeRow (w0 + l) k d e j row (W.compute l hl) hσ hs he
  obtain ⟨hc, hok⟩ := hpost _ l (w0 + l) d hl hT
  exact ⟨_, (hnext _ d row _ a _ hs).trans (across_pos hc), q', hq', hok⟩

/-! ## `movmatrix` -/

/-- The source register of a `movmatrix`, read off the table. -/
theorem mov_source {T : Table} {x : Inputs} {w l : ℕ} {d : D} {src : ℕ} {M : Mat} {p : ℕ}
    (hsrc : (T.has src (.rowPair M p) && isOpaque src) = true) (hT : T.Holds x w l d.x) :
    (Form.rowPair M p).Holds x w l (valueOf d src) := by
  simp only [Bool.and_eq_true] at hsrc
  rw [valueOf_opaque hsrc.2]
  exact hT.get hsrc.1

/-- **The step across a `movmatrix`**: the source register holds a packed pair of rows of the
matrix `M` (form `rowPair M p`), the destination receives B register `p` of `M`. -/
theorem move_step (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N n : ℕ} (W : Warp L w0) (hN : N % 182 = n) (hn : n + 1 < 182) {j : Fin 16}
    (hord : ordSite n = .move j) {pc : ℕ} (hpc : (Site.matrixMove j).pc = pc) {ins : Instr}
    {i : MatrixInstr} {dst src : ℕ} (hcode : kernel.code[pc]? = some ins)
    (hins : ins.op = .matrix i) (hop : i.op = .transpose) (hd : i.dsts = [dst])
    (hs : i.srcs = [.reg src]) (hlive : (Ref.live pc).contains src = true)
    {T : Table} {ip : ℕ} (hnd : ((pointsAt n).map Prod.fst).Nodup)
    (hT : (pointsAt n)[ip]? = some (.mov j, T)) {M : Mat} {p : ℕ}
    (hsrc : (T.has src (.rowPair M p) && isOpaque src) = true)
    {after : Launch → ℕ → D → List Value → D}
    (hnext : ∀ (g : ℕ) (d : D) (own recv : List (Option Byte)) (vs : List Value),
      d.site = .matrixMove j → matrixVals 32 1 recv = .ok vs →
      Thread.next L g d ⟨pc, .matrix .transpose own recv⟩ = some (some (after L g d vs)))
    (hx : ∀ g d vs, (after L g d vs).x = valueEx d.x ([dst].zip vs)) {q' : Pt × Table}
    (hq' : q' ∈ pointsAt (n + 1)) (hat : ∀ x l g d vs, q'.1.At x w l (after L g d vs))
    (hsub : Table.sub q'.2 T [(dst, .regB M p)] = true)
    {xs : ℕ → Inputs} (IH : Val (L := L) xs w X w0 N) {l k : ℕ} (hl : l < 32)
    (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) := by
  have hordN : ordSite (N % 182) = .move j := by rw [hN]; exact hord
  have hgood : ∀ l' < 32, ∀ k' d', X.MatrixK (w0 + l', k') N →
      stateAt (code L) X (w0 + l') k' = some (some d') →
      d'.site = .matrixMove j ∧ T.Holds (xs (N / 182)) w l' d'.x := fun l' hl' k' d' hk' hσ' =>
    ptOk_at_event R E W hN IH (by rw [hord]; rfl) hnd hT hl' hk' hσ'
  obtain ⟨own, he⟩ := move_event F R W hordN hpc hcode hins hop hd hs hlive
    (S := rowTile (M.eval (xs (N / 182)) w) p)
    (fun l' hl' k' d' hk' hσ' _ =>
      ⟨rowPair_own (mov_source hsrc (hgood l' hl' k' d' hk' hσ').2),
        Form.bytes (mov_source hsrc (hgood l' hl' k' d' hk' hσ').2) rfl⟩) hl hk
  obtain ⟨e, d, he', -, hσ⟩ := state_of_matrixK F hk
  obtain ⟨hsd, hTd⟩ := hgood l hl k d hk hσ
  have hmv := mov_vals (xs (N / 182)) w M p hl
  have hM : q'.2.Holds (xs (N / 182)) w l
      (valueEx d.x ([dst].zip [regB (M.eval (xs (N / 182)) w) l p])) :=
    Table.step (ds := [dst]) (fs := [.regB M p]) (List.nodup_singleton dst) rfl rfl hTd hsub
      fun r hr => by
        have hr0 : r = 0 := by simpa using hr
        subst hr0
        exact rfl
  exact step_done hN hn hk he hσ (hnext _ d _ _ _ hsd hmv) hq'
    ⟨hat _ _ _ _ _, by rw [hx]; exact hM⟩

/-- At a `movmatrix` only its matrix event occurs. -/
theorem mov_event (F : Followed L mem0 X) {w0 w : ℕ} {j : Fin 16} {pc : ℕ}
    (hpc : (Site.matrixMove j).pc = pc) {ins : Instr} {i : MatrixInstr} {dst src : ℕ}
    (hcode : kernel.code[pc]? = some ins) (hins : ins.op = .matrix i) (hop : i.op = .transpose)
    (hd : i.dsts = [dst]) (hs : i.srcs = [.reg src])
    (hlive : (Ref.live pc).contains src = true) {T : Table} {M : Mat} {p : ℕ}
    (hsrc : (T.has src (.rowPair M p) && isOpaque src) = true) {x : Inputs} {l k : ℕ} {d : D}
    {e : Event} (hσ : stateAt (code L) X (w0 + l) k = some (some d))
    (he : X.get (w0 + l, k) = some e) (hok : PtOk x w l (.mov j, T) d) : MoveEv e := by
  obtain ⟨hsd, hT⟩ := hok
  have hsd : d.site = .matrixMove j := hsd
  have hpc' : d.site.pc = pc := by rw [hsd]; exact hpc
  obtain ⟨recv, hrecv⟩ := move_shape F he hσ (by rw [hpc']; exact hcode) hins hop hd hs
    (by rw [hpc']; simpa using hlive) (Form.bytes (mov_source hsrc hT) rfl)
  exact ⟨_, _, _, _, hrecv, fun s h => by cases h⟩

/-! ## `stmatrix` -/

/-- The Boolean check that the four source registers of a store have the forms of its source
in the table and are opaque. -/
@[expose]
def stCheck (T : Table) (rs : List ℕ) (s : StoreSrc) : Bool :=
  (List.range 4).all fun r =>
    T.has (rs.getD r 0) (s.forms.getD r (.logitZ 0)) && isOpaque (rs.getD r 0)

/-- **The source values of a store from the table**: the lane contributes the register bytes
of the store's fragments, four bytes per register. -/
theorem st_values {T : Table} {x : Inputs} {w l : ℕ} {d : D} {r0 r1 r2 r3 : ℕ} {s : StoreSrc}
    (hchk : stCheck T [r0, r1, r2, r3] s = true) (hT : T.Holds x w l d.x) :
    ownBytes ([r0, r1, r2, r3].map (valueOf d)) = regPart (fragRegs bf16Enc (s.frag x w)) l ∧
      ∀ r ∈ [r0, r1, r2, r3], (valueOf d r).bytes = 4 := by
  have get : ∀ r < 4, (s.forms.getD r (.logitZ 0)).Holds x w l
      (valueOf d ([r0, r1, r2, r3].getD r 0)) := by
    intro r hr
    have h := List.all_eq_true.mp hchk r (List.mem_range.mpr hr)
    simp only [Bool.and_eq_true] at h
    rw [valueOf_opaque h.2]
    exact hT.get h.1
  have h0 : (Form.rowPair (s.mat 0) 0).Holds x w l (valueOf d r0) := get 0 (by omega)
  have h1 : (Form.rowPair (s.mat 0) 1).Holds x w l (valueOf d r1) := get 1 (by omega)
  have h2 : (Form.rowPair (s.mat 1) 0).Holds x w l (valueOf d r2) := get 2 (by omega)
  have h3 : (Form.rowPair (s.mat 1) 1).Holds x w l (valueOf d r3) := get 3 (by omega)
  refine ⟨s.own h0 h1 h2 h3, ?_⟩
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Form.bytes h0 rfl
  · exact Form.bytes h1 rfl
  · exact Form.bytes h2 rfl
  · exact Form.bytes h3 rfl

/-- **The matrix event of an `stmatrix`**: from `Val` at `N` (every lane at the event holds the
four packed registers of the store's source), a lane that makes the event receives its row of
the arrays and moves to the row write with it; its data slots are unchanged. -/
theorem store_core (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N n : ℕ} (W : Warp L w0) (hN : N % 182 = n) {j : Fin 18}
    (hord : ordSite n = .store j) {pc : ℕ} (hpc : (Site.matrixStore j).pc = pc) {ins : Instr}
    {i : MatrixInstr} (hcode : kernel.code[pc]? = some ins) (hins : ins.op = .matrix i)
    (hop : i.op = .move (st4 (storeSrc j).trans)) (hrule : i.rule = some .threadMatrix)
    {r0 r1 r2 r3 : ℕ} (hsrcs : i.srcs = [r0, r1, r2, r3].map .reg)
    (hlive : ([r0, r1, r2, r3].all fun r => (Ref.live pc).contains r) = true)
    {T : Table} {ip : ℕ} (hnd : ((pointsAt n).map Prod.fst).Nodup)
    (hT : (pointsAt n)[ip]? = some (.st j, T))
    (hchk : stCheck T [r0, r1, r2, r3] (storeSrc j) = true)
    (hnext : ∀ (g : ℕ) (d : D) (own recv : List (Option Byte)), d.site = .matrixStore j →
      Thread.next L g d ⟨pc, .matrix (.move (st4 (storeSrc j).trans)) own recv⟩ =
        stRecv d recv (.matrixStoreWr j))
    {xs : ℕ → Inputs} (IH : Val (L := L) xs w X w0 N) {l k : ℕ} (hl : l < 32)
    (hk : X.MatrixK (w0 + l, k) N) :
    ∃ d e, X.get (w0 + l, k) = some e ∧ stateAt (code L) X (w0 + l) k = some (some d) ∧
      T.Holds (xs (N / 182)) w l d.x ∧
      Thread.next L (w0 + l) d e = some (some
        ⟨.matrixStoreWr j ((storeSrc j).row (xs (N / 182)) w l), d.w, d.p, d.x⟩) := by
  have hordN : ordSite (N % 182) = .store j := by rw [hN]; exact hord
  have hgood : ∀ l' < 32, ∀ k' d', X.MatrixK (w0 + l', k') N →
      stateAt (code L) X (w0 + l') k' = some (some d') →
      d'.site = .matrixStore j ∧ T.Holds (xs (N / 182)) w l' d'.x := fun l' hl' k' d' hk' hσ' =>
    ptOk_at_event R E W hN IH (by rw [hord]; rfl) hnd hT hl' hk' hσ'
  obtain ⟨own, he⟩ := store_event F R W hordN hpc hcode hins hop hrule hsrcs hlive
    (regs := fragRegs bf16Enc ((storeSrc j).frag (xs (N / 182)) w))
    (fun l' hl' k' d' hk' hσ' _ => st_values hchk (hgood l' hl' k' d' hk' hσ').2) hl hk
  obtain ⟨e, d, he', -, hσ⟩ := state_of_matrixK F hk
  obtain ⟨hsd, hTd⟩ := hgood l hl k d hk hσ
  refine ⟨d, _, he, hσ, hTd, ?_⟩
  rw [hnext _ d _ _ hsd, StoreSrc.recv, stRecv,
    ite_eq_left ⟨StoreSrc.row_length .., StoreSrc.row_all ..⟩]

/-- **The step across the matrix event of an `stmatrix`** (not the last of the tile): the lane
is alive after it, at the row write of the store. -/
theorem store_step (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N n : ℕ} (W : Warp L w0) (hN : N % 182 = n) (hn : n + 1 < 182) {j : Fin 18}
    (hord : ordSite n = .store j) {pc : ℕ} (hpc : (Site.matrixStore j).pc = pc) {ins : Instr}
    {i : MatrixInstr} (hcode : kernel.code[pc]? = some ins) (hins : ins.op = .matrix i)
    (hop : i.op = .move (st4 (storeSrc j).trans)) (hrule : i.rule = some .threadMatrix)
    {r0 r1 r2 r3 : ℕ} (hsrcs : i.srcs = [r0, r1, r2, r3].map .reg)
    (hlive : ([r0, r1, r2, r3].all fun r => (Ref.live pc).contains r) = true)
    {T : Table} {ip : ℕ} (hnd : ((pointsAt n).map Prod.fst).Nodup)
    (hT : (pointsAt n)[ip]? = some (.st j, T))
    (hchk : stCheck T [r0, r1, r2, r3] (storeSrc j) = true)
    (hnext : ∀ (g : ℕ) (d : D) (own recv : List (Option Byte)), d.site = .matrixStore j →
      Thread.next L g d ⟨pc, .matrix (.move (st4 (storeSrc j).trans)) own recv⟩ =
        stRecv d recv (.matrixStoreWr j))
    (hq' : (Pt.wr j, T) ∈ pointsAt (n + 1))
    {xs : ℕ → Inputs} (IH : Val (L := L) xs w X w0 N) {l k : ℕ} (hl : l < 32)
    (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) := by
  obtain ⟨d, e, he, hσ, hTd, hnx⟩ := store_core F R E W hN hord hpc hcode hins hop hrule hsrcs
    hlive hnd hT hchk hnext IH hl hk
  exact step_done hN hn hk he hσ hnx hq' ⟨⟨_, rfl, rfl⟩, hTd⟩

/-- **The step across the matrix event of the last `stmatrix` of a tile.** The lane is alive
after it, at the row write of the store; all its carries are updated, so with the chain of
tiles (`Chain`) its data slots satisfy the table of ordinal 0 on the arrays of the next tile:
the invariant between two tiles (`TailOk`). -/
theorem store_last (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N : ℕ} (W : Warp L w0) (hN : N % 182 = 181) {pc : ℕ}
    (hord : ordSite 181 = .store 17) (hpc : (Site.matrixStore 17).pc = pc) {ins : Instr}
    {i : MatrixInstr} (hcode : kernel.code[pc]? = some ins) (hins : ins.op = .matrix i)
    (hop : i.op = .move (st4 (storeSrc 17).trans)) (hrule : i.rule = some .threadMatrix)
    {r0 r1 r2 r3 : ℕ} (hsrcs : i.srcs = [r0, r1, r2, r3].map .reg)
    (hlive : ([r0, r1, r2, r3].all fun r => (Ref.live pc).contains r) = true)
    {T : Table} {ip : ℕ} (hnd : ((pointsAt 181).map Prod.fst).Nodup)
    (hT : (pointsAt 181)[ip]? = some (.st 17, T))
    (hchk : stCheck T [r0, r1, r2, r3] (storeSrc 17) = true)
    (hnext : ∀ (g : ℕ) (d : D) (own recv : List (Option Byte)), d.site = .matrixStore 17 →
      Thread.next L g d ⟨pc, .matrix (.move (st4 (storeSrc 17).trans)) own recv⟩ =
        stRecv d recv (.matrixStoreWr 17))
    (hnx0 : T.nextOf (tableAt 0) = true) (hw : w < 4)
    {xs : ℕ → Inputs} (hch : ∀ l < 32, Chain xs (tileCount P L (w0 + l)))
    (IH : Val (L := L) xs w X w0 N) {l k : ℕ} (hl : l < 32)
    (hk : X.MatrixK (w0 + l, k) N) :
    (∃ d', stateAt (code L) X (w0 + l) (k + 1) = some (some d')) ∧
      ValAt (L := L) xs w X w0 l (k + 1) := by
  obtain ⟨d, e, he, hσ, hTd, hnx⟩ := store_core F R E W hN hord hpc hcode hins hop hrule hsrcs
    hlive hnd hT hchk hnext IH hl hk
  have hσ' : stateAt (code L) X (w0 + l) (k + 1) = some (some
      ⟨.matrixStoreWr 17 ((storeSrc 17).row (xs (N / 182)) w l), d.w, d.p, d.x⟩) := by
    rw [stateAt_next he hσ]
    exact hnx
  refine ⟨⟨_, hσ'⟩, ?_⟩
  intro d' hd'
  have ho := ordinal_succ_of_matrixK hk
  have hdd : d' = _ := Option.some.inj (Option.some.inj (hd'.symm.trans hσ'))
  have hb : N / 182 < tileCount P L (w0 + l) := by
    have h2 := matrixK_lt_countP hk
    have h3 := (R.count (w0 + l) (W.compute l hl)).1
    omega
  have e1 : (N + 1) / 182 - 1 = N / 182 := by omega
  have e2 : (N + 1) / 182 = N / 182 + 1 := by omega
  rw [ho, hdd]
  refine .inr (.inl ⟨by omega, by omega, ?_⟩)
  rw [e1, e2]
  exact ⟨.inl ⟨_, rfl, rfl⟩, Table.next_holds (hch l hl (N / 182) hb) hw hl hTd hnx0⟩

/-- At the matrix event of an `stmatrix` only its matrix event occurs. -/
theorem st_event (F : Followed L mem0 X) {w0 w : ℕ} {j : Fin 18} {pc : ℕ}
    (hpc : (Site.matrixStore j).pc = pc) {ins : Instr} {i : MatrixInstr} {tr : Bool}
    (hcode : kernel.code[pc]? = some ins) (hins : ins.op = .matrix i)
    (hop : i.op = .move (st4 tr)) (hrule : i.rule = some .threadMatrix) {r0 r1 r2 r3 : ℕ}
    (hsrcs : i.srcs = [r0, r1, r2, r3].map .reg)
    (hlive : ([r0, r1, r2, r3].all fun r => (Ref.live pc).contains r) = true) {T : Table}
    {s : StoreSrc} (hchk : stCheck T [r0, r1, r2, r3] s = true) {x : Inputs} {l k : ℕ} {d : D}
    {e : Event} (hσ : stateAt (code L) X (w0 + l) k = some (some d))
    (he : X.get (w0 + l, k) = some e) (hok : PtOk x w l (.st j, T) d) : MoveEv e := by
  obtain ⟨hsd, hT⟩ := hok
  have hsd : d.site = .matrixStore j := hsd
  have hpc' : d.site.pc = pc := by rw [hsd]; exact hpc
  obtain ⟨recv, hrecv⟩ := store_shape F he hσ (by rw [hpc']; exact hcode) hins hop hrule rfl
    hsrcs (by rw [hsd]; rfl)
    (fun r hr => by rw [hpc']; simpa using List.all_eq_true.mp hlive r hr)
    (st_values hchk hT).2
  exact ⟨_, _, _, _, hrecv, fun s h => by cases h⟩

/-! ## No multiply-accumulate at the other matrix instructions -/

/-- `MmaClaim` at an ordinal of a load, a `movmatrix` or a store: no lane makes an `mma` event
there (`hev`: the event of a lane at the point of the ordinal), so there is no instance. -/
theorem move_claim (F : Followed L mem0 X) (R : ComputeRef P L X) (E : LoopExit P L X)
    {w0 w N n : ℕ} (W : Warp L w0) (hN : N % 182 = n) {pt : Pt} {T : Table} {ip : ℕ}
    (hpt : Pt.ofMSite (ordSite n) = pt) (hnd : ((pointsAt n).map Prod.fst).Nodup)
    (hT : (pointsAt n)[ip]? = some (pt, T)) {xs : ℕ → Inputs}
    (hev : ∀ (k : ℕ) (d : D) (e : Event), stateAt (code L) X (w0 + 0) k = some (some d) →
      X.get (w0 + 0, k) = some e → PtOk (xs (N / 182)) w 0 (pt, T) d → MoveEv e)
    (IH : Val (L := L) xs w X w0 N) : MmaClaim X w0 N := by
  intro pc s parts hI
  exfalso
  obtain ⟨j, recv, he, hk⟩ := hI 0 (by omega)
  obtain ⟨e, d, -, -, hσ⟩ := state_of_matrixK F hk
  have hok := ptOk_at_event R E W hN IH hpt hnd hT (by omega : 0 < 32) hk hσ
  obtain ⟨pc', op, own, recv', h, hop⟩ := hev j d _ hσ he hok
  injection h with h1 h2
  injection h2 with h3
  exact hop s h3.symm

end

end PTX.Kernels.FlashKdaFwd.Proof.Values

end

public section

/-!
# What a compute lane reads from the input stage

The value induction (`Hyps.lean`) assumes what a lane of a compute warp reads in the tile loop:
`ScalarsRead` for the eighteen scalar loads of a tile and `RowsRead` for the row reads of its
44 `ldmatrix` instructions. This file derives the first, and the part of the second whose rows
are in the input stage, from the three contracts of `Contract.lean` and the launch
precondition `Pre P L mem0` of `Spec.lean` (`P` are the parameters of the launch, `L` the
launch, `mem0` the memory before it; `X` is the execution).

Words and names used below.

* A *compute warp* of thread block `c` has the first thread `w0 = c * L.block + 32 * w`, with
  the warp number `w < 4`; its *lane* `l < 32` is the thread `w0 + l`. The block works on the
  sequence `c % P.sequences` and the head `c / P.sequences`. A *tile* is 16 consecutive tokens
  of the sequence, its *rows*; the tile of a position `k` of the lane's trace is
  `ordinal X (w0 + l) k / 182`, the number of warp matrix events before the position divided by
  the 182 matrix instructions of a tile.
* The *input stage* of tile `b` is the 18048-byte buffer of shared memory at offset
  `32768 + 18048 * (b % 3)` that the tile's tensor loads fill. `stageByte P mem0 s h b o` is
  its byte at offset `o` as a function of the launch memory (`Contract.lean`). Its parts are
  the values `v` (offset 0), the gate logits `beta` (4096), the workspace arrays `k_decayed`
  (4224), `q_decayed` (8320), `k_restored` (12416), `g_total` (16512), `INV` (17024) and `Mqk`
  (17536).
* `tileInputs P mem0 s h b` (`TileAlgebra.lean`) are the real arrays of tile `b` of sequence `s`
  and head `h`, read off the launch memory.
* `ComputeRef` gives the address of a read (`loadRow`, `scalarLoad`) and the number of
  successful polls of the stage's "full" mbarrier before it (`polled`); `ReadBack.stage` turns
  the two into the bytes `stageByte`; `TileBound` says the tile of the read is a tile of the
  sequence, so the precondition names what the workspace holds there (`Pre.workspace`).
* A *bit pattern* is a finite bfloat16 number stored as a raw 16-bit integer (the form of `v`
  and `beta` in launch memory, `bf16Bits`); a *payload* is a number stored as a float value
  (the form of the workspace arrays, `bf16At` and `f32At`). `bf16Num` is the number of the bit
  pattern at a location.

Results.

* `scalar_read_of`, `scalars_read_of`: one scalar load, and `ScalarsRead`, for every family
  `xs` of real arrays whose `g_total` is that of the workspace and whose gate logits are
  `stageLogit`, the logits the stage holds.
* `scalars_read`: `ScalarsRead` for the family `tileInputs`.
* `rows_read_stage`: the statement of `RowsRead` for the family `tileInputs`, for every
  `ldmatrix` whose source is not `state_acc` (the sources `tilesA`, `restored` and `values` of
  `Loads.lean`).

The gate logits of `tileInputs` are defined as the stage holds them (`stageLogit`): `beta` is
one array `[heads, tokens]` and a tile loads 32 consecutive elements of it, so for a head that
is not the last one the padding rows past the end of the batch hold the logits of the first
tokens of the next head, and payload zeros only past the end of the whole array.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Values
open PTX PTX.PCC PTX.Kernels.FlashKdaFwd.Frame PTX.WarpMatrix
open PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Math.Fragments
open PTX.Kernels.FlashKdaFwd.Recurrence (tiles firstToken)

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-! ## Bit patterns and small facts -/

private theorem loc_congr {sp : Space} {c x y : ℕ} (h : x = y) :
    (⟨sp, c, x⟩ : Loc) = ⟨sp, c, y⟩ := by rw [h]

private theorem map_range_two {α : Type} (f : ℕ → α) : (List.range 2).map f = [f 0, f 1] := rfl

/-! ## The bytes of a stage, by array

In each lemma the offset is split into the piece `p` of 256 bytes (eight features or channels),
the row `r` of the tile and the byte `i` of the row's 16 bytes in the piece. -/

section stage
variable (P) (mem0) (s h b : ℕ)

private theorem stageByte_values {p r i : ℕ} (hp : p < 16) (hr : r < 16) (hi : i < 16) :
    stageByte P mem0 s h b (256 * p + 16 * r + i) =
      if firstToken P.length s + 16 * b + r < P.total then
        (mem0 ⟨.global, 0, P.valuesBase +
          256 * ((firstToken P.length s + 16 * b + r) * P.heads + h) + 16 * p + i⟩).join
      else some ((Value.float .bf16 0).byteAt (i % 2)) := by
  have e1 : (256 * p + 16 * r + i) % 256 / 16 = r := by omega
  have e2 : (256 * p + 16 * r + i) / 256 = p := by omega
  have e3 : (256 * p + 16 * r + i) % 16 = i := by omega
  have e4 : (256 * p + 16 * r + i) % 2 = i % 2 := by omega
  simp only [stageByte]
  rw [ite_eq_left (by omega), e1, e2, e3, e4]

private theorem stageByte_logits {j : ℕ} (hj : j < 64) :
    stageByte P mem0 s h b (4096 + j) =
      if 8 * ((h * P.total + (firstToken P.length s + 16 * b)) / 8) + j / 2 <
          P.heads * P.total then
        (mem0 ⟨.global, 0, P.logitsBase +
          2 * (8 * ((h * P.total + (firstToken P.length s + 16 * b)) / 8) + j / 2) +
          j % 2⟩).join
      else some ((Value.float .bf16 0).byteAt (j % 2)) := by
  have e1 : (4096 + j - 4096) / 2 = j / 2 := by omega
  have e2 : (4096 + j) % 2 = j % 2 := by omega
  simp only [stageByte]
  rw [ite_eq_right (by omega), ite_eq_left (by omega), e1, e2]

/-- The arrays `k_decayed`, `q_decayed`, `k_restored` (`a` is 0, 1, 2): `base` is the offset of
the array in the stage and `off` its per-tile offset in the workspace. -/
private theorem stageByte_rows {a base off p r i : ℕ} (ha : a < 3)
    (hbase : base = 4224 + 4096 * a) (hoff : off = 4096 * a) (hp : p < 16) (hr : r < 16)
    (hi : i < 16) :
    stageByte P mem0 s h b (base + 256 * p + 16 * r + i) =
      (mem0 ⟨.global, 0, P.array off + 4096 * P.slot s h b + 256 * r + 16 * p + i⟩).join := by
  subst hbase hoff
  have e0 : (4224 + 4096 * a + 256 * p + 16 * r + i - 4224) / 4096 = a := by omega
  have e : (4224 + 4096 * a + 256 * p + 16 * r + i - 4224) % 4096 =
      256 * p + 16 * r + i := by omega
  have e1 : (256 * p + 16 * r + i) % 256 / 16 = r := by omega
  have e2 : (256 * p + 16 * r + i) / 256 = p := by omega
  have e3 : (256 * p + 16 * r + i) % 16 = i := by omega
  simp only [stageByte]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), e0, e, e1, e2, e3]

private theorem stageByte_decay {j : ℕ} (hj : j < 512) :
    stageByte P mem0 s h b (16512 + j) =
      (mem0 ⟨.global, 0, P.array 12288 + 512 * P.slot s h b + j⟩).join := by
  have e : 16512 + j - 16512 = j := by omega
  simp only [stageByte]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), e]

/-- The arrays `INV` and `Mqk` (`a` is 0, 1): `base` is the offset of the array in the stage
and `off` its per-tile offset in the workspace. -/
private theorem stageByte_squares {a base off p r i : ℕ} (ha : a < 2)
    (hbase : base = 17024 + 512 * a) (hoff : off = 12800 + 512 * a) (hp : p < 2) (hr : r < 16)
    (hi : i < 16) :
    stageByte P mem0 s h b (base + 256 * p + 16 * r + i) =
      (mem0 ⟨.global, 0, P.array off + 512 * P.slot s h b + 32 * r + 16 * p + i⟩).join := by
  subst hbase hoff
  have e0 : (17024 + 512 * a + 256 * p + 16 * r + i - 17024) / 512 = a := by omega
  have e : (17024 + 512 * a + 256 * p + 16 * r + i - 17024) % 512 =
      256 * p + 16 * r + i := by omega
  have e1 : (256 * p + 16 * r + i) % 256 / 16 = r := by omega
  have e2 : (256 * p + 16 * r + i) / 256 = p := by omega
  have e3 : (256 * p + 16 * r + i) % 16 = i := by omega
  simp only [stageByte]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), e0, e, e1, e2, e3]

/-- The two bytes of the gate logit of row `t`: the tile loads 32 elements of `beta` from the
index of its first token rounded down to 8, so row `t` is element
`(h * P.total + firstToken P.length s) % 8 + t` of the 32. -/
private theorem stageByte_logit {t k : ℕ} (ht : t < 16) (hk : k < 2) :
    stageByte P mem0 s h b
        (4096 + 2 * ((h * P.total + firstToken P.length s) % 8 + t) + k) =
      if h * P.total + (firstToken P.length s + 16 * b + t) < P.heads * P.total then
        (mem0 ((P.logitLoc h (firstToken P.length s + 16 * b + t)).at k)).join
      else some ((Value.float .bf16 0).byteAt k) := by
  have e1 : 8 * ((h * P.total + (firstToken P.length s + 16 * b)) / 8) +
      (2 * ((h * P.total + firstToken P.length s) % 8 + t) + k) / 2 =
      h * P.total + (firstToken P.length s + 16 * b + t) := by omega
  have e2 : (2 * ((h * P.total + firstToken P.length s) % 8 + t) + k) % 2 = k := by omega
  rw [Nat.add_assoc, stageByte_logits P mem0 s h b (by omega), e1, e2]
  rfl

end stage

/-! ## The thread-dependent part of an address

`bitsOff` (`Contract.lean`) is the sum of the weights of the set bits of the thread's index in
its block, here `32 * w + l`. -/

private theorem bitsOff_rows (w : ℕ) {l : ℕ} (hl : l < 32) :
    bitsOff [16, 32, 64, 128, 256, 0, 0] (32 * w + l) = 256 * (l / 16) + 16 * (l % 16) := by
  simp [bitsOff, List.zipIdx]
  omega

private theorem bitsOff_values {w l : ℕ} (hw : w < 4) (hl : l < 32) :
    bitsOff [16, 32, 64, 128, 256, 1024, 2048] (32 * w + l) =
      256 * (4 * w + l / 16) + 16 * (l % 16) := by
  simp [bitsOff, List.zipIdx]
  omega

private theorem bitsOff_restored (w : ℕ) {l : ℕ} (hl : l < 32) :
    bitsOff [16, 32, 64, 256, 128, 0, 0] (32 * w + l) =
      256 * (l / 8 % 2) + 16 * (l % 8 + 8 * (l / 16)) := by
  simp [bitsOff, List.zipIdx]
  omega

private theorem bitsOff_logit (w : ℕ) {l : ℕ} (hl : l < 32) :
    bitsOff [0, 0, 2, 4, 8, 0, 0] (32 * w + l) = 2 * (l / 4) := by
  simp [bitsOff, List.zipIdx]
  omega

private theorem bitsOff_decay (w : ℕ) {l : ℕ} (hl : l < 32) :
    bitsOff [0, 0, 4, 8, 16, 0, 0] (32 * w + l) = 4 * (l / 4) := by
  simp [bitsOff, List.zipIdx]
  omega

/-! ## What launch memory holds -/

/-- A byte of a `[slots, 16, 128]` workspace array of payloads: row `r`, feature
`f = 8 p + i / 2`. -/
private theorem rows_byte {m : Mem0} {off n : ℕ} {wt : Fin 16 → Recurrence.Row 128}
    (hst : ∀ t f, bf16At m (P.rowLoc off n t f) (wt t f)) {p r i f : ℕ} (hr : r < 16)
    (hf : f < 128) (e : f = 8 * p + i / 2) :
    (m ⟨.global, 0, P.array off + 4096 * n + 256 * r + 16 * p + i⟩).join =
      bf16Enc (wt ⟨r, hr⟩ ⟨f, hf⟩) (i % 2) := by
  have h := hst ⟨r, hr⟩ ⟨f, hf⟩ (i % 2) (by omega)
  have e' : (⟨.global, 0, P.array off + 4096 * n + 256 * r + 16 * p + i⟩ : Loc) =
      (P.rowLoc off n ⟨r, hr⟩ ⟨f, hf⟩).at (i % 2) :=
    loc_congr (by simp only [Params.rowLoc]; omega)
  rw [e', h]
  rfl

/-- A byte of a `[slots, 16, 16]` workspace array of payloads: row `r`, column
`f = 8 p + i / 2`. -/
private theorem squares_byte {m : Mem0} {off n : ℕ} {wt : Matrix (Fin 16) (Fin 16) ℝ}
    (hst : ∀ t j, bf16At m (P.squareLoc off n t j) (wt t j)) {p r i f : ℕ} (hr : r < 16)
    (hf : f < 16) (e : f = 8 * p + i / 2) :
    (m ⟨.global, 0, P.array off + 512 * n + 32 * r + 16 * p + i⟩).join =
      bf16Enc (wt ⟨r, hr⟩ ⟨f, hf⟩) (i % 2) := by
  have h := hst ⟨r, hr⟩ ⟨f, hf⟩ (i % 2) (by omega)
  have e' : (⟨.global, 0, P.array off + 512 * n + 32 * r + 16 * p + i⟩ : Loc) =
      (P.squareLoc off n ⟨r, hr⟩ ⟨f, hf⟩).at (i % 2) :=
    loc_congr (by simp only [Params.squareLoc]; omega)
  rw [e', h]
  rfl

/-- Byte `k` of entry `f` of `g_total`. -/
private theorem decay_byte {m : Mem0} {n : ℕ} {wt : Recurrence.Row 128}
    (hst : ∀ f, f32At m (P.totalDecayLoc n f) (wt f)) {f k : ℕ} (hf : f < 128) (hk : k < 4) :
    (m ⟨.global, 0, P.array 12288 + 512 * n + (4 * f + k)⟩).join =
      some ((Value.float .f32 (wt ⟨f, hf⟩)).byteAt k) := by
  have h := hst ⟨f, hf⟩ k hk
  have e : (⟨.global, 0, P.array 12288 + 512 * n + (4 * f + k)⟩ : Loc) =
      (P.totalDecayLoc n ⟨f, hf⟩).at k :=
    loc_congr (by simp only [Params.totalDecayLoc]; omega)
  rw [e, h]
  rfl

/-- Every element of `beta` is a bit pattern: the precondition names the elements by sequence
and token, and every token of the batch belongs to a sequence (`Math.Batches.token_owner`). -/
private theorem logit_bits (hpre : Pre P L mem0) {h tk : ℕ}
    (hlt : h * P.total + tk < P.heads * P.total) : ∃ x, bf16Bits mem0 (P.logitLoc h tk) x := by
  have hpos := hpre.totalPos
  have h1 : (h * P.total + tk) / P.total < P.heads :=
    Nat.div_lt_of_lt_mul (Nat.mul_comm P.heads P.total ▸ hlt)
  have h2 : (h * P.total + tk) % P.total < P.total := Nat.mod_lt _ hpos
  obtain ⟨s', hs', t', ht', e⟩ := Math.Batches.token_owner P.length h2
  have hb := hpre.logits s' hs' _ h1 t' ht'
  rw [← e] at hb
  have eloc : P.logitLoc ((h * P.total + tk) / P.total) ((h * P.total + tk) % P.total) =
      P.logitLoc h tk := by
    unfold Params.logitLoc
    rw [Nat.div_add_mod']
  rw [eloc] at hb
  exact ⟨_, hb⟩

/-- Every element of `v` is a bit pattern. -/
private theorem value_bits (hpre : Pre P L mem0) {h tk : ℕ} (hh : h < P.heads)
    (htk : tk < P.total) (v : Fin 128) : ∃ x, bf16Bits mem0 (P.valueLoc tk h v) x := by
  obtain ⟨s', hs', t', ht', e⟩ := Math.Batches.token_owner P.length htk
  have hb := hpre.values s' hs' h hh t' ht' v
  rw [← e] at hb
  exact ⟨_, hb⟩

/-! ## The lanes of a compute warp -/

/-- The thread `c * L.block + 32 * w + l` is in block `c`, where its index is `32 * w + l`; the
block works on sequence `c % P.sequences` and head `c / P.sequences`. -/
private theorem lane_facts (hpre : Pre P L mem0) {c w w0 l : ℕ} (hw : w < 4)
    (hw0 : w0 = c * L.block + 32 * w) (hl : l < 32) :
    (w0 + l) / L.block = c ∧ (w0 + l) % L.block = 32 * w + l ∧
      seqOf P L (w0 + l) = c % P.sequences ∧ headOf P L (w0 + l) = c / P.sequences := by
  have hblk := hpre.block
  have hdiv : (w0 + l) / L.block = c := by rw [hw0, hblk]; omega
  have hmod : (w0 + l) % L.block = 32 * w + l := by rw [hw0, hblk]; omega
  refine ⟨hdiv, hmod, ?_, ?_⟩
  · unfold seqOf
    rw [hdiv]
  · unfold headOf
    rw [hdiv]

/-! ## The scalar loads -/

/-- **The gate logit of row `t` of tile `b`** of sequence `s` and head `h`, as the input stage
holds it: the number of the bit pattern of `beta` at the token `firstToken P.length s + 16 * b
+ t` of head `h`, or zero when that element is past the end of the array `beta[heads, tokens]`.
For a row past the end of the batch that is not past the end of the array this is a logit of
the next head. -/
@[expose]
def stageLogit (P : Params) (mem0 : Mem0) (s h b t : ℕ) : ℝ :=
  if h * P.total + (firstToken P.length s + 16 * b + t) < P.heads * P.total then
    bf16Num mem0 (P.logitLoc h (firstToken P.length s + 16 * b + t))
  else 0

/-- The two classes of scalar loads of the tile loop, by load site: the sites 159 and 160 read
a gate logit and the sites 161 to 176 an entry of `g_total`; each with its entry of
`Gen.scalarForms` and its source. -/
private theorem scalar_site (i : Fin 178) (h1 : 159 ≤ i.val) (h2 : i.val < 177) :
    (i.val < 161 ∧
      ((Site.load i).pc, 2, 36864 + 16 * (i.val - 159), 2, [0, 0, 2, 4, 8, 0, 0]) ∈
        Gen.scalarForms ∧
      scalarSrc i.val = .logit (i.val - 159)) ∨
    (161 ≤ i.val ∧
      ((Site.load i).pc, 4, 49280 + 32 * (i.val - 161), 0, [0, 0, 4, 8, 16, 0, 0]) ∈
        Gen.scalarForms ∧
      scalarSrc i.val = .decay ((i.val - 161) / 2) ((i.val - 161) % 2)) := by
  obtain ⟨n, hn⟩ := i
  simp only at h1 h2
  interval_cases n <;> decide +revert

/-- **The bytes of one scalar load**, for a family `xs` of real arrays whose `g_total` is the
workspace's and whose gate logits are those of the stage (`stageLogit`): lane `l` of the
compute warp `w` of block `c`, at one of the eighteen scalar loads of a tile (the load sites
159 to 176), reads the bytes of the load's source for the arrays of its tile. -/
theorem scalar_read_of (hpre : Pre P L mem0) (F : Followed L mem0 X) (R : ComputeRef P L X)
    (B : ReadBack P L mem0 X) (hT : TileBound P L X) {c w w0 : ℕ} (hc : c < L.grid)
    (hw : w < 4) (hw0 : w0 = c * L.block + 32 * w) {xs : ℕ → Inputs}
    (hdecay : ∀ b < tiles (P.length (c % P.sequences)), ∀ f : Fin 128,
      (xs b).totalDecay f = (P.tile (c % P.sequences) (c / P.sequences) b).totalDecay f)
    (hlogit : ∀ b < tiles (P.length (c % P.sequences)), ∀ t < 16,
      (xs b).logit t = stageLogit P mem0 (c % P.sequences) (c / P.sequences) b t)
    {l k : ℕ} (hl : l < 32) {d : (code L (w0 + l)).D} {e : Event} {i : Fin 178}
    (hi : 159 ≤ i.val) (hi' : i.val < 177)
    (hσ : stateAt (code L) X (w0 + l) k = some (some d)) (hs : d.site = .load i)
    (he : X.get (w0 + l, k) = some e) :
    ∃ pc a bs, e = ⟨pc, .rd a bs⟩ ∧
      (scalarSrc i).Bytes (xs (ordinal X (w0 + l) k / 182)) l bs := by
  obtain ⟨hdiv, hmod, hseq, hhead⟩ := lane_facts hpre hw hw0 hl
  have hg : w0 + l < L.threads := lt_of_get F.consistent he
  have hcomp : (w0 + l) % L.block < 128 := by omega
  have hsS : c % P.sequences < P.sequences := Nat.mod_lt _ hpre.sequencesPos
  have hhH : c / P.sequences < P.heads := Nat.div_lt_of_lt_mul (hpre.grid ▸ hc)
  have hb : ordinal X (w0 + l) k / 182 < tiles (P.length (c % P.sequences)) := by
    have := hT (w0 + l) k d hcomp hσ (Or.inr ⟨i, hi, hi', hs⟩)
    rwa [tileCount, hseq] at this
  have hpc : d.site.pc = (Site.load i).pc := by rw [hs]
  rcases scalar_site i hi hi' with ⟨hlt161, hmem, hsrc⟩ | ⟨hge, hmem, hsrc⟩
  · -- a gate logit: two bytes of `beta`
    obtain ⟨a, bs, rfl, hsz, hloc⟩ :=
      R.scalarLoad (w0 + l) k d e _ _ _ _ _ hcomp hσ hmem hpc he
    have hpol := R.polled (w0 + l) k d _ hcomp hσ he (Or.inr ⟨_, _, _, _, hpc ▸ hmem⟩)
    have hG : gateOff P L (w0 + l) =
        ((c / P.sequences) * P.total + firstToken P.length (c % P.sequences)) % 8 := by
      unfold gateOff
      rw [hseq, hhead, Nat.mul_comm]
    rw [hG, hmod, bitsOff_logit w hl] at hloc
    have hbs := B.stage (w0 + l) k _ a bs _
      (4096 + 2 * (((c / P.sequences) * P.total + firstToken P.length (c % P.sequences)) % 8 +
        (l / 4 + 8 * (i.val - 159)))) hg hcomp he hpol
      (by rw [hloc]; exact loc_congr (by omega)) (Or.inl (by omega))
    rw [hsz, hseq, hhead, map_range_two] at hbs
    rw [stageByte_logit P mem0 _ _ _ (by omega) (by omega),
      stageByte_logit P mem0 _ _ _ (by omega) (by omega)] at hbs
    refine ⟨_, a, bs, rfl, ?_⟩
    rw [hsrc]
    have hx := hlogit _ hb (l / 4 + 8 * (i.val - 159)) (by omega)
    unfold stageLogit at hx
    show _ ∨ _
    by_cases hlt : (c / P.sequences) * P.total + (firstToken P.length (c % P.sequences) +
        16 * (ordinal X (w0 + l) k / 182) + (l / 4 + 8 * (i.val - 159))) < P.heads * P.total
    · rw [ite_eq_left hlt] at hx
      rw [ite_eq_left hlt, ite_eq_left hlt] at hbs
      obtain ⟨x, hbits⟩ := logit_bits hpre hlt
      rw [bf16Num_eq hbits] at hx
      obtain ⟨n, hn, q, hq, hqx, hm⟩ := hbits
      rw [hm 0 (by omega), hm 1 (by omega)] at hbs
      exact Or.inl ⟨n, hn, q, hq, hqx.trans hx.symm, hbs⟩
    · rw [ite_eq_right hlt] at hx
      rw [ite_eq_right hlt, ite_eq_right hlt] at hbs
      exact Or.inr ⟨hx, hbs⟩
  · -- an entry of `g_total`: four bytes of an FP32 payload
    obtain ⟨a, bs, rfl, hsz, hloc⟩ :=
      R.scalarLoad (w0 + l) k d e _ _ _ _ _ hcomp hσ hmem hpc he
    have hpol := R.polled (w0 + l) k d _ hcomp hσ he (Or.inr ⟨_, _, _, _, hpc ▸ hmem⟩)
    rw [hmod, bitsOff_decay w hl] at hloc
    have hf : 16 * ((i.val - 161) / 2) + l / 4 + 8 * ((i.val - 161) % 2) < 128 := by omega
    have hbs := B.stage (w0 + l) k _ a bs _
      (16512 + 4 * (16 * ((i.val - 161) / 2) + l / 4 + 8 * ((i.val - 161) % 2))) hg hcomp he hpol
      (by rw [hloc]; exact loc_congr (by omega)) (Or.inr (by omega))
    rw [hsz, hseq, hhead] at hbs
    refine ⟨_, a, bs, rfl, ?_⟩
    rw [hsrc]
    show bs = _
    have hst := (hpre.workspace _ hsS _ hhH _ hb).totalDecay
    rw [hbs, hdecay _ hb ⟨_, hf⟩]
    show _ = ((List.range 4).map _).map some
    rw [List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have hj' := List.mem_range.mp hj
    rw [Nat.add_assoc, stageByte_decay P mem0 _ _ _ (by omega), decay_byte hst hf hj']
    rfl

/-- **The bytes of the scalar loads**, for a family `xs` as in `scalar_read_of`: the hypothesis
`ScalarsRead` of the value induction for the compute warp `w` of block `c`. -/
theorem scalars_read_of (hpre : Pre P L mem0) (F : Followed L mem0 X) (R : ComputeRef P L X)
    (B : ReadBack P L mem0 X) (hT : TileBound P L X) {c w w0 : ℕ} (hc : c < L.grid)
    (hw : w < 4) (hw0 : w0 = c * L.block + 32 * w) {xs : ℕ → Inputs}
    (hdecay : ∀ b < tiles (P.length (c % P.sequences)), ∀ f : Fin 128,
      (xs b).totalDecay f = (P.tile (c % P.sequences) (c / P.sequences) b).totalDecay f)
    (hlogit : ∀ b < tiles (P.length (c % P.sequences)), ∀ t < 16,
      (xs b).logit t = stageLogit P mem0 (c % P.sequences) (c / P.sequences) b t) :
    ScalarsRead (L := L) xs X w0 := fun _ hl _ _ _ _ hi hi' hσ hs he =>
  scalar_read_of hpre F R B hT hc hw hw0 hdecay hlogit hl hi hi' hσ hs he

/-- **The bytes of the scalar loads, for the arrays of the launch** (`tileInputs`): the
hypothesis `ScalarsRead` of the value induction for the compute warp `w` of block `c`. The gate
logits of `tileInputs` are by definition what the stage holds (`stageLogit`). -/
theorem scalars_read (hpre : Pre P L mem0) (F : Followed L mem0 X) (R : ComputeRef P L X)
    (B : ReadBack P L mem0 X) (hT : TileBound P L X) {c w w0 : ℕ} (hc : c < L.grid)
    (hw : w < 4) (hw0 : w0 = c * L.block + 32 * w) :
    ScalarsRead (L := L)
      (fun b => tileInputs P mem0 (c % P.sequences) (c / P.sequences) b) X w0 :=
  scalars_read_of hpre F R B hT hc hw hw0 (fun _ _ f => dite_eq_left f.isLt)
    (fun _ _ _ _ => rfl)

/-! ## The row reads of the input stage -/

section rows
variable {s h b : ℕ}

/-- A byte of `k_decayed` in the stage: the payload of row `r` and feature `f = 8 p + i / 2`
of the arrays of the tile. -/
private theorem kd_byte (T : P.TileStored mem0 (P.slot s h b) (P.tile s h b)) {p r i f : ℕ}
    (hr : r < 16) (hf : f < 128) (hi : i < 16) (e : f = 8 * p + i / 2) :
    stageByte P mem0 s h b (4224 + 256 * p + 16 * r + i) =
      bf16Enc ((tileInputs P mem0 s h b).decayedKey r f) (i % 2) := by
  rw [stageByte_rows P mem0 s h b (a := 0) (base := 4224) (off := 0) (p := p) (by omega)
      (by omega) (by omega) (by omega) hr hi,
    rows_byte T.decayedKey hr hf e]
  have ht : (tileInputs P mem0 s h b).decayedKey r f =
      (P.tile s h b).decayedKey ⟨r, hr⟩ ⟨f, hf⟩ := dite_eq_left ⟨hr, hf⟩
  rw [ht]

/-- A byte of `q_decayed` in the stage. -/
private theorem qd_byte (T : P.TileStored mem0 (P.slot s h b) (P.tile s h b)) {p r i f : ℕ}
    (hr : r < 16) (hf : f < 128) (hi : i < 16) (e : f = 8 * p + i / 2) :
    stageByte P mem0 s h b (8320 + 256 * p + 16 * r + i) =
      bf16Enc ((tileInputs P mem0 s h b).decayedQuery r f) (i % 2) := by
  rw [stageByte_rows P mem0 s h b (a := 1) (base := 8320) (off := 4096) (p := p) (by omega)
      (by omega) (by omega) (by omega) hr hi,
    rows_byte T.decayedQuery hr hf e]
  have ht : (tileInputs P mem0 s h b).decayedQuery r f =
      (P.tile s h b).decayedQuery ⟨r, hr⟩ ⟨f, hf⟩ := dite_eq_left ⟨hr, hf⟩
  rw [ht]

/-- A byte of `k_restored` in the stage. -/
private theorem rk_byte (T : P.TileStored mem0 (P.slot s h b) (P.tile s h b)) {p r i f : ℕ}
    (hr : r < 16) (hf : f < 128) (hi : i < 16) (e : f = 8 * p + i / 2) :
    stageByte P mem0 s h b (12416 + 256 * p + 16 * r + i) =
      bf16Enc ((tileInputs P mem0 s h b).restoredKey r f) (i % 2) := by
  rw [stageByte_rows P mem0 s h b (a := 2) (base := 12416) (off := 8192) (p := p) (by omega)
      (by omega) (by omega) (by omega) hr hi,
    rows_byte T.restoredKey hr hf e]
  have ht : (tileInputs P mem0 s h b).restoredKey r f =
      (P.tile s h b).restoredKey ⟨r, hr⟩ ⟨f, hf⟩ := dite_eq_left ⟨hr, hf⟩
  rw [ht]

/-- A byte of `INV` in the stage: the payload of row `r` and column `f = 8 p + i / 2`. -/
private theorem inv_byte (T : P.TileStored mem0 (P.slot s h b) (P.tile s h b)) {p r i f : ℕ}
    (hr : r < 16) (hf : f < 16) (hi : i < 16) (e : f = 8 * p + i / 2) :
    stageByte P mem0 s h b (17024 + 256 * p + 16 * r + i) =
      bf16Enc ((tileInputs P mem0 s h b).inverse r f) (i % 2) := by
  rw [stageByte_squares P mem0 s h b (a := 0) (base := 17024) (off := 12800) (p := p)
      (by omega) (by omega) (by omega) (by omega) hr hi,
    squares_byte T.inverse hr hf e]
  have ht : (tileInputs P mem0 s h b).inverse r f =
      (P.tile s h b).inverse ⟨r, hr⟩ ⟨f, hf⟩ := dite_eq_left ⟨hr, hf⟩
  rw [ht]

/-- A byte of `Mqk` in the stage. -/
private theorem mqk_byte (T : P.TileStored mem0 (P.slot s h b) (P.tile s h b)) {p r i f : ℕ}
    (hr : r < 16) (hf : f < 16) (hi : i < 16) (e : f = 8 * p + i / 2) :
    stageByte P mem0 s h b (17536 + 256 * p + 16 * r + i) =
      bf16Enc ((tileInputs P mem0 s h b).score r f) (i % 2) := by
  rw [stageByte_squares P mem0 s h b (a := 1) (base := 17536) (off := 13312) (p := p)
      (by omega) (by omega) (by omega) (by omega) hr hi,
    squares_byte T.score hr hf e]
  have ht : (tileInputs P mem0 s h b).score r f =
      (P.tile s h b).score ⟨r, hr⟩ ⟨f, hf⟩ := dite_eq_left ⟨hr, hf⟩
  rw [ht]

/-- The value of row `t` and channel `ch` of the arrays of a tile. -/
private theorem ti_value (P : Params) (mem0 : Mem0) (s h b : ℕ) {t ch : ℕ} (hch : ch < 128) :
    (tileInputs P mem0 s h b).value t ch =
      if firstToken P.length s + 16 * b + t < P.total then
        bf16Num mem0 (P.valueLoc (firstToken P.length s + 16 * b + t) h ⟨ch, hch⟩)
      else 0 := by
  by_cases ht : firstToken P.length s + 16 * b + t < P.total
  · rw [ite_eq_left ht]
    exact dite_eq_left ⟨ht, hch⟩
  · rw [ite_eq_right ht]
    exact dite_eq_right fun hc => ht hc.1

/-- **The row of `v` a lane reads from the stage** (`VRow`): lane `l` of warp `w` reads, for the
value block `bi`, the sixteen bytes of row `l % 16` in the piece `2 bi + 4 w + l / 16`: eight
bit patterns of the token of that row, or eight payload zeros when the token is past the end of
the batch. -/
private theorem values_row (hpre : Pre P L mem0) (hh : h < P.heads) {w bi l : ℕ} (hw : w < 4)
    (hbi : bi < 2) (hl : l < 32) :
    VRow (tileInputs P mem0 s h b) w bi l ((List.range 16).map fun i =>
      stageByte P mem0 s h b (256 * (2 * bi + 4 * w + l / 16) + 16 * (l % 16) + i)) := by
  have hrow : rowOfLane l = l % 16 := by unfold rowOfLane; omega
  have hch : ∀ j < 8, halfBase w bi 0 + 8 * (l / 16) + j < 128 := by
    intro j hj
    rw [halfBase_zero]
    omega
  unfold VRow
  rw [hrow]
  by_cases hlt : firstToken P.length s + 16 * b + l % 16 < P.total
  · left
    have key : ∀ j : Fin 8, ∃ n : ℕ, n < 65536 ∧
        (∃ y : ℚ, FloatFmt.bf16.decode n = some y ∧ (y : ℝ) =
          (tileInputs P mem0 s h b).value (l % 16) (halfBase w bi 0 + 8 * (l / 16) + j)) ∧
        ∀ k < 2, mem0 ((P.valueLoc (firstToken P.length s + 16 * b + l % 16) h
          ⟨halfBase w bi 0 + 8 * (l / 16) + j, hch j j.isLt⟩).at k) =
            some (some ((Value.bits 16 (BitVec.ofNat 64 n)).byteAt k)) := by
      intro j
      obtain ⟨x, hx⟩ := value_bits hpre hh hlt ⟨_, hch j j.isLt⟩
      have hv := ti_value P mem0 s h b (t := l % 16) (hch j j.isLt)
      rw [ite_eq_left hlt, bf16Num_eq hx] at hv
      obtain ⟨n, hn, q, hq, hqx, hm⟩ := hx
      exact ⟨n, hn, ⟨q, hq, hqx.trans hv.symm⟩, hm⟩
    choose n hn hy hm using key
    obtain ⟨n', hn'⟩ : ∃ n' : ℕ → ℕ, ∀ j (hj : j < 8), n' j = n ⟨j, hj⟩ :=
      ⟨fun j => if hj : j < 8 then n ⟨j, hj⟩ else 0, fun j hj => dite_eq_left hj⟩
    refine ⟨n', fun j hj => ?_, ?_⟩
    · rw [hn' j hj]
      exact ⟨hn ⟨j, hj⟩, hy ⟨j, hj⟩⟩
    · refine List.map_congr_left fun i hi => ?_
      have hi' := List.mem_range.mp hi
      rw [stageByte_values P mem0 s h b (by omega) (by omega) hi', ite_eq_left hlt,
        hn' (i / 2) (by omega)]
      have e : (⟨.global, 0, P.valuesBase +
          256 * ((firstToken P.length s + 16 * b + l % 16) * P.heads + h) +
          16 * (2 * bi + 4 * w + l / 16) + i⟩ : Loc) =
          (P.valueLoc (firstToken P.length s + 16 * b + l % 16) h
            ⟨halfBase w bi 0 + 8 * (l / 16) + (⟨i / 2, by omega⟩ : Fin 8), hch _ (by omega)⟩).at
              (i % 2) :=
        loc_congr (by simp only [Params.valueLoc, halfBase_zero]; omega)
      rw [e, hm ⟨i / 2, by omega⟩ (i % 2) (by omega)]
      rfl
  · right
    refine ⟨fun j hj => ?_, List.map_congr_left fun i hi => ?_⟩
    · rw [ti_value P mem0 s h b (hch j hj), ite_eq_right hlt]
    · rw [stageByte_values P mem0 s h b (by omega) (by omega) (List.mem_range.mp hi),
        ite_eq_right hlt]
      rfl

end rows

/-- The address form of a load of the input stage, by its source: the constant, the
coefficient of the stage and the weights of the bits of the thread index (the entries of
`Gen.loadForms`, as a function of the source). -/
private def stageForm : LoadSrc → Option (ℕ × ℕ × List ℕ)
  | .tilesA (.keyBlock .kd m) => some (36992 + 512 * m, 18048, [16, 32, 64, 128, 256, 0, 0])
  | .tilesA (.keyBlock .qd m) => some (41088 + 512 * m, 18048, [16, 32, 64, 128, 256, 0, 0])
  | .tilesA .inv => some (49792, 18048, [16, 32, 64, 128, 256, 0, 0])
  | .tilesA .mqk => some (50304, 18048, [16, 32, 64, 128, 256, 0, 0])
  | .restored m => some (45184 + 512 * m, 18048, [16, 32, 64, 256, 128, 0, 0])
  | .values bi => some (32768 + 512 * bi, 18048, [16, 32, 64, 128, 256, 1024, 2048])
  | _ => none

/-- The indices of a source of the input stage are in range: a key block below 8, a value block
below 2. -/
private def srcOk : LoadSrc → Bool
  | .tilesA (.keyBlock _ m) => decide (m < 8)
  | .tilesA .inv => true
  | .tilesA .mqk => true
  | .restored m => decide (m < 8)
  | .values bi => decide (bi < 2)
  | _ => false

/-- The source is `state_acc`. -/
private def srcState : LoadSrc → Bool
  | .state _ _ => true
  | _ => false

/-- The generated lists agree with `stageForm`: each of the 44 loads reads `state_acc`, or has
a source of the stage with indices in range and the address form of that source. -/
private theorem load_check : ∀ j : Fin 44, srcState (loadSrc j.val) = true ∨
    (srcOk (loadSrc j.val) = true ∧ Gen.loadForms[j.val]? = stageForm (loadSrc j.val) ∧
      (stageForm (loadSrc j.val)).isSome = true) := by
  decide

private theorem load_form (j : Fin 44) (hns : ∀ bi m, loadSrc j ≠ .state bi m) :
    ∃ c0 st ws, Gen.loadForms[j.val]? = some (c0, st, ws) ∧ srcOk (loadSrc j) = true ∧
      stageForm (loadSrc j) = some (c0, st, ws) := by
  rcases load_check j with hst | ⟨hok, hf, hsome⟩
  · exfalso
    cases hsrc : loadSrc j.val with
    | state bi m => exact hns bi m hsrc
    | _ => simp [hsrc, srcState] at hst
  · obtain ⟨⟨c0, st, ws⟩, hv⟩ := Option.isSome_iff_exists.mp hsome
    exact ⟨c0, st, ws, hf.trans hv, hok, hv⟩

/-- **The row of a source of the input stage.** For a source with the address form
`(c0, st, ws)`, the row address of lane `l` of warp `w` in tile `b` is at an offset `o` of the
tile's stage, its sixteen bytes are inside one part of the stage that the tensor loads write,
and the bytes the stage holds there are the row of the source for the arrays of the tile. -/
private theorem stage_row (hpre : Pre P L mem0) {s h b w l : ℕ} (hs : s < P.sequences)
    (hh : h < P.heads) (hb : b < tiles (P.length s)) (hw : w < 4) (hl : l < 32) {src : LoadSrc}
    (hok : srcOk src = true) {c0 st : ℕ} {ws : List ℕ} (hf : stageForm src = some (c0, st, ws)) :
    ∃ o, c0 + st * (b % 3) + bitsOff ws (32 * w + l) = 32768 + 18048 * (b % 3) + o ∧
      (o + 16 ≤ 4160 ∨ 4224 ≤ o ∧ o + 16 ≤ 18048) ∧
      src.RowOk (tileInputs P mem0 s h b) w l
        ((List.range 16).map fun i => stageByte P mem0 s h b (o + i)) := by
  have T := hpre.workspace s hs h hh b hb
  cases src with
  | state bi m => simp [stageForm] at hf
  | tilesA M =>
    cases M with
    | keyBlock a m =>
      have hm : m < 8 := by simpa [srcOk] using hok
      cases a with
      | kd =>
        simp only [stageForm, Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl, rfl⟩ := hf
        refine ⟨4224 + 256 * (2 * m + l / 16) + 16 * (l % 8 + 8 * (l / 8 % 2)), ?_,
          Or.inr (by omega), ?_⟩
        · rw [bitsOff_rows w hl]
          omega
        · show (List.range 16).map _ = (List.range 16).map _
          refine List.map_congr_left fun i hi => ?_
          have hi' := List.mem_range.mp hi
          exact kd_byte T (by omega) (by omega) hi' (by omega)
      | qd =>
        simp only [stageForm, Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl, rfl⟩ := hf
        refine ⟨8320 + 256 * (2 * m + l / 16) + 16 * (l % 8 + 8 * (l / 8 % 2)), ?_,
          Or.inr (by omega), ?_⟩
        · rw [bitsOff_rows w hl]
          omega
        · show (List.range 16).map _ = (List.range 16).map _
          refine List.map_congr_left fun i hi => ?_
          have hi' := List.mem_range.mp hi
          exact qd_byte T (by omega) (by omega) hi' (by omega)
    | inv =>
      simp only [stageForm, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl, rfl⟩ := hf
      refine ⟨17024 + 256 * (l / 16) + 16 * (l % 8 + 8 * (l / 8 % 2)), ?_, Or.inr (by omega), ?_⟩
      · rw [bitsOff_rows w hl]
        omega
      · show (List.range 16).map _ = (List.range 16).map _
        refine List.map_congr_left fun i hi => ?_
        have hi' := List.mem_range.mp hi
        exact inv_byte T (by omega) (by omega) hi' (by omega)
    | mqk =>
      simp only [stageForm, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl, rfl⟩ := hf
      refine ⟨17536 + 256 * (l / 16) + 16 * (l % 8 + 8 * (l / 8 % 2)), ?_, Or.inr (by omega), ?_⟩
      · rw [bitsOff_rows w hl]
        omega
      · show (List.range 16).map _ = (List.range 16).map _
        refine List.map_congr_left fun i hi => ?_
        have hi' := List.mem_range.mp hi
        exact mqk_byte T (by omega) (by omega) hi' (by omega)
    | _ => simp [stageForm] at hf
  | restored m =>
    have hm : m < 8 := by simpa [srcOk] using hok
    simp only [stageForm, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl, rfl⟩ := hf
    refine ⟨12416 + 256 * (2 * m + l / 8 % 2) + 16 * (8 * (l / 8 / 2) + l % 8), ?_,
      Or.inr (by omega), ?_⟩
    · rw [bitsOff_restored w hl]
      omega
    · show (List.range 16).map _ = (List.range 16).map _
      refine List.map_congr_left fun i hi => ?_
      have hi' := List.mem_range.mp hi
      exact rk_byte T (by omega) (by omega) hi' (by omega)
  | values bi =>
    have hbi : bi < 2 := by simpa [srcOk] using hok
    simp only [stageForm, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl, rfl⟩ := hf
    refine ⟨256 * (2 * bi + 4 * w + l / 16) + 16 * (l % 16), ?_, Or.inl (by omega), ?_⟩
    · rw [bitsOff_values hw hl]
      omega
    · exact values_row hpre hh hw hbi hl

/-- **The rows the loads of the input stage read, for the arrays of the launch**
(`tileInputs`): the statement of `RowsRead` for the compute warp `w` of block `c`, for every
`ldmatrix` whose source is not `state_acc`. The lane's read event returns the row of the
load's source for the arrays of its tile: a row of payloads of `k_decayed`, `q_decayed`,
`k_restored`, `INV` or `Mqk`, or a row of `v` (`VRow`: bit patterns, or payload zeros for a
token past the end of the batch). -/
theorem rows_read_stage (hpre : Pre P L mem0) (F : Followed L mem0 X) (R : ComputeRef P L X)
    (B : ReadBack P L mem0 X) (hT : TileBound P L X) {c w w0 : ℕ} (hc : c < L.grid)
    (hw : w < 4) (hw0 : w0 = c * L.block + 32 * w) :
    ∀ l < 32, ∀ k d e (j : Fin 44), (∀ bi m, loadSrc j ≠ .state bi m) →
      stateAt (code L) X (w0 + l) k = some (some d) → d.site = .matrixLoad j →
      X.get (w0 + l, k) = some e →
      ∃ pc a row, e = ⟨pc, .rd a row⟩ ∧
        (loadSrc j).RowOk (tileInputs P mem0 (c % P.sequences) (c / P.sequences)
          (ordinal X (w0 + l) k / 182)) w l row := by
  intro l hl k d e j hns hσ hs he
  obtain ⟨hdiv, hmod, hseq, hhead⟩ := lane_facts hpre hw hw0 hl
  have hg : w0 + l < L.threads := lt_of_get F.consistent he
  have hcomp : (w0 + l) % L.block < 128 := by omega
  have hsS : c % P.sequences < P.sequences := Nat.mod_lt _ hpre.sequencesPos
  have hhH : c / P.sequences < P.heads := Nat.div_lt_of_lt_mul (hpre.grid ▸ hc)
  have hb : ordinal X (w0 + l) k / 182 < tiles (P.length (c % P.sequences)) := by
    have := hT (w0 + l) k d hcomp hσ (Or.inl ⟨j, hs⟩)
    rwa [tileCount, hseq] at this
  obtain ⟨a, bs, rfl, hsz, hloc⟩ := R.loadRow (w0 + l) k d e j hcomp hσ hs he
  have hpol := R.polled (w0 + l) k d _ hcomp hσ he (Or.inl ⟨j, hs⟩)
  obtain ⟨c0, st, ws, hform, hok, hsf⟩ := load_form j hns
  obtain ⟨o, ho, hrange, hrow⟩ := stage_row hpre hsS hhH hb hw hl hok hsf
  have hoff : loadOff j (ordinal X (w0 + l) k / 182) (32 * w + l) =
      32768 + 18048 * (ordinal X (w0 + l) k / 182 % 3) + o := by
    unfold loadOff
    rw [hform]
    exact ho
  rw [hmod, hoff] at hloc
  have hbs := B.stage (w0 + l) k _ a bs _ o hg hcomp he hpol hloc (by rw [hsz]; exact hrange)
  rw [hsz, hseq, hhead] at hbs
  exact ⟨_, a, bs, rfl, hbs ▸ hrow⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Values

end

end

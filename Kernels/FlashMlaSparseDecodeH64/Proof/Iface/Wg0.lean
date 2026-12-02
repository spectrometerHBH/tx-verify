-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Coord
public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Kernels.FlashMlaSparseDecodeH64.Spec
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.AssumptionRules
public import Lemmas.V5.Core.Values
public import Lemmas.Hw.Tcgen05.TmemWriters

section
-- iface: W0Words producer=W1 status=proved domain=consistent
-- iface: W0Valid producer=W1 status=proved domain=consistent
public section

/-! # Warpgroup 0's loop reads: the words a block's loads read

The vocabulary of the softmax value export (`Wg0/Export/Value.lean`). A lane's trace is cut into
blocks at its events at pc 1122 (the softmax-ready arrival, `w0ArrSPc`): `w0Scan l` is the list
of the finished blocks' events and the events of the block in progress. The words a block's loads
read ("reads as"): the low and high halves of the score words (the last Tensor Memory loads at pcs
280, 283 and 278, 285), the valid-mask word (pc 289), the sixteen peer elements (two reads at pc
`477 + 5 k`, the peer pair `k`), the peer's row maximum (pc 572) and the vote's result (pc 578),
each taken from the last load of its pcs in the block (`w0Words`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

/-- The pc of the softmax-ready arrival that closes a block. -/
@[expose]
def w0ArrSPc : Nat := 1122

/-- The finished blocks' events and the events of the block in progress. -/
@[expose]
def w0Scan (l : List Event) : List (List Event) × List Event :=
  l.foldl (fun s e => if e.pc = w0ArrSPc then (s.1 ++ [s.2], []) else (s.1, s.2 ++ [e])) ([], [])

/-- The words of a tensor load event (none for another event). -/
@[expose]
def w0TcVals (e : Event) : Option (List Value) :=
  match e.kind with
  | .tc (.ld _ vals _) => some vals
  | _ => none

/-- The value a generic read event delivers (none for another event). -/
@[expose]
def w0RdVal (e : Event) : Option Value :=
  match e.kind with
  | .rd _ bs => some ((rebuild 3 bs).toOption.getD (.pred false))
  | _ => none

/-- The first element of a peer pair, as the control machine keeps it. -/
@[expose]
def w0A0 (e : Event) : Value :=
  match e.kind with
  | .rd _ bs => (rebuild 3 bs).toOption.getD (.bits 64 0)
  | _ => .bits 64 0

/-- The result of a vote event. -/
@[expose]
def w0VoteOf (e : Event) : Option Bool :=
  match e.kind with
  | .voteMode _ _ _ r => some r
  | _ => none

/-- The last event of a block at one of the pcs that satisfies a reading `f`. -/
@[expose]
def w0Last {α : Type} (f : Event → Option α) (pcs : List Nat) (seg : List Event) : Option α :=
  (seg.filterMap fun e => if e.pc ∈ pcs then f e else none).getLast?

/-- The pairs of peer reads of one pc: the reads in pairs, the first element's raw value and the
second's. -/
@[expose]
def w0Peer (seg : List Event) (k : Nat) : Value × Value :=
  match lastN 2 ((seg.filter fun e => e.pc = 477 + 5 * k && (w0RdVal e).isSome).take
      (2 * ((seg.filter fun e => e.pc = 477 + 5 * k && (w0RdVal e).isSome).length / 2))) with
  | [e0, e1] => (w0A0 e0, (w0RdVal e1).getD (.pred false))
  | _ => (.pred false, .pred false)

/-- The words one block's loads read. -/
structure W0Words where
  lo : List Value
  hi : List Value
  mw : Value
  pw : Nat → Value × Value
  pm : Value
  vt : Bool

/-- **The words a block's loads read**, from the block's events. -/
@[expose]
def w0Words (seg : List Event) : W0Words where
  lo := (w0Last w0TcVals [280, 283] seg).getD []
  hi := (w0Last w0TcVals [278, 285] seg).getD []
  mw := (w0Last w0RdVal [289] seg).getD (.pred false)
  pw := fun k => if k < 8 then w0Peer seg k else (.pred false, .pred false)
  pm := (w0Last w0RdVal [572] seg).getD (.pred false)
  vt := (w0Last w0VoteOf [578] seg).getD false

/-! ### Valid data and the reference -/

/-- A value that reads as a finite `f32`. -/
@[expose]
def W0Fin (v : Value) : Prop := ∃ x : ℝ, valFloat .f32 v = .ok x

/-- The `f32` bits of negative infinity. -/
@[expose]
def w0NegInf : Value := .bits 32 (BitVec.ofNat 64 4286578688)

/-- The number a value reads as (`0` if it reads as none). -/
@[expose]
def w0F (v : Value) : ℝ := ((valFloat .f32 v).toOption).getD 0

/-- The extended number a value reads as: negative infinity for its bits. -/
@[expose]
def w0FE (v : Value) : EReal := if v = w0NegInf then ⊥ else (w0F v : EReal)

/-- Bit `i` of a mask word read. -/
@[expose]
def w0Bit (v : Value) (i : Nat) : Bool :=
  match v with
  | .bits 32 x => x.toNat.testBit i
  | _ => false

/-- Word `j` of the block's peer reads: the half (`j % 2`) of element `(j / 2) % 2` of pair
`j / 4`. -/
@[expose]
def w0PeerF (w : W0Words) (j : Nat) : ℝ :=
  let p := w.pw (j / 4)
  let v := if (j / 2) % 2 = 0 then p.1 else p.2
  w0F (if j % 2 = 0 then (splitValue 64 v).1 else (splitValue 64 v).2)

/-- **The score of column `i`** of a block: the high half's word if the mask selects the column,
plus the peer's word; negative infinity if the mask drops it. -/
@[expose]
def w0Score (w : W0Words) (i : Nat) : EReal :=
  if w0Bit w.mw i then ((w0F (w.hi.getD i (.pred false)) + w0PeerF w i : ℝ) : EReal) else ⊥

/-- The probability of column `i` (with the scale `sc` and the maximum `m`): `2 ^ (sc s - m)`;
zero for a dropped column. -/
@[expose]
def w0Prob (sc m : ℝ) (s : EReal) : ℝ := if s = ⊥ then 0 else (2 : ℝ) ^ (sc * s.toReal - m)

/-- The lane's own row maximum of a block, scaled (the code's `max` fold and `mul.ftz`). -/
@[expose]
def w0Loc (sc : ℝ) (w : W0Words) : EReal := (sc : EReal) * (Finset.range 32).sup (w0Score w)

/-- **The maximum after a block** from the carried one `m`: the code rescales lazily, the maximum
moves (to the larger of the lane's, the peer's and the carried one) only if the warp's vote saw
a rise above 6 (`vt`). -/
@[expose]
def w0Max (sc m : ℝ) (w : W0Words) : ℝ :=
  if w.vt then (max (max (w0Loc sc w) (w0FE w.pm)) (m : EReal)).toReal else m

/-- **The carried statistics after a block**: the maximum (`w0Max`) and the lane's partial row
sum, `l * 2 ^ (m - m') + Σ_i P_i`. -/
@[expose]
def w0Next (sc : ℝ) (ml : ℝ × ℝ) (w : W0Words) : ℝ × ℝ :=
  (w0Max sc ml.1 w, ml.2 * (2 : ℝ) ^ (ml.1 - w0Max sc ml.1 w) +
    ∑ i ∈ Finset.range 32, w0Prob sc (w0Max sc ml.1 w) (w0Score w i))

/-! ### The words of a valid block -/

/-- A peer pair of elements whose four half words each read as a finite number. -/
@[expose]
def W0PeerOk (p : Value × Value) : Prop :=
  W0Fin (splitValue 64 p.1).1 ∧ W0Fin (splitValue 64 p.1).2 ∧ W0Fin (splitValue 64 p.2).1 ∧
    W0Fin (splitValue 64 p.2).2

/-- **The words of a valid block** (valid rows) with the positive scale `sc`: the high score
words are 32 clean words that read as finite numbers, the mask word is a 32-bit word, the
peer elements read as finite numbers, and the peer's row maximum is a clean word that reads as
a finite number or is the pattern of negative infinity. -/
structure W0Ok (sc : ℝ) (w : W0Words) : Prop where
  scale : 0 < sc
  hiLen : w.hi.length = 32
  hi : ∀ c < 32,
    PTX.V5.Core.Clean (w.hi.getD c (.pred false)) ∧ W0Fin (w.hi.getD c (.pred false))
  loLen : w.lo.length = 32
  lo : ∀ c < 32, Kernels.FlashMlaSparseDecodeH64.Assumptions.scoreHalf
    (w.lo.getD c (.pred false))
  mask : ∃ n < 2 ^ 32, w.mw = .bits 32 (BitVec.ofNat 64 n)
  peer : ∀ k < 8, W0PeerOk (w.pw k)
  pm : PTX.V5.Core.Clean w.pm ∧ (W0Fin w.pm ∨ w.pm = w0NegInf)

/-! ### The statistics a block starts from and the valid trace -/

theorem w0Scan_snoc (l : List Event) (e : Event) :
    w0Scan (l ++ [e]) = if e.pc = w0ArrSPc then ((w0Scan l).1 ++ [(w0Scan l).2], [])
      else ((w0Scan l).1, (w0Scan l).2 ++ [e]) := by
  unfold w0Scan; rw [List.foldl_append]; rfl

/-- The pc of the arrival that ends the set-up (`arrL`): the loop's statistics start here. -/
@[expose]
def w0ArrLPc : Nat := 200

/-- The finished blocks since the lane's last arrival at pc `w0ArrLPc` (the statistics restart
there) and the events of the block in progress. -/
@[expose]
def w0Fin (l : List Event) : List (List Event) × List Event :=
  l.foldl (fun s e =>
    if e.pc = w0ArrSPc then (s.1 ++ [s.2], [])
    else if e.pc = w0ArrLPc then ([], s.2 ++ [e]) else (s.1, s.2 ++ [e])) ([], [])

theorem w0Fin_snoc (l : List Event) (e : Event) :
    w0Fin (l ++ [e]) =
      if e.pc = w0ArrSPc then ((w0Fin l).1 ++ [(w0Fin l).2], [])
      else if e.pc = w0ArrLPc then ([], (w0Fin l).2 ++ [e])
      else ((w0Fin l).1, (w0Fin l).2 ++ [e]) := by
  unfold w0Fin; rw [List.foldl_append]; rfl

theorem w0Fin_snd (l : List Event) : (w0Fin l).2 = (w0Scan l).2 := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l e ih =>
    rw [w0Fin_snoc, w0Scan_snoc]
    by_cases h1 : e.pc = w0ArrSPc
    · simp [h1]
    · have hne : ¬ (w0ArrLPc = w0ArrSPc) := by unfold w0ArrLPc w0ArrSPc; decide
      by_cases h2 : e.pc = w0ArrLPc <;> simp [h1, h2, ih, hne]

/-- The initial maximum (`-1e30`, the pattern `0fF149F2CA`) as a number. -/
@[expose]
def w0M0 : ℝ := w0F (.bits 32 (BitVec.ofNat 64 4048155338))

/-- **The statistics after finished blocks `bs`**: the blocks fold `w0Next` from the initial
maximum and the empty sum. -/
@[expose]
def w0Carry (sc : ℝ) (bs : List (List Event)) : ℝ × ℝ :=
  bs.foldl (fun ml seg => w0Next sc ml (w0Words seg)) (w0M0, 0)

theorem w0Carry_snoc (sc : ℝ) (bs : List (List Event)) (seg : List Event) :
    w0Carry sc (bs ++ [seg]) = w0Next sc (w0Carry sc bs) (w0Words seg) := by
  unfold w0Carry; rw [List.foldl_append]; rfl

/-- **The true running maximum after finished blocks `bs`** (scaled, `-inf` before the first): the
code's `mx` takes the larger of the lane's own maximum and the peer's word of every block. -/
@[expose]
def w0MxCarry (sc : ℝ) (bs : List (List Event)) : EReal :=
  bs.foldl (fun r seg => max r (max (w0Loc sc (w0Words seg)) (w0FE (w0Words seg).pm))) ⊥

theorem w0MxCarry_snoc (sc : ℝ) (bs : List (List Event)) (seg : List Event) :
    w0MxCarry sc (bs ++ [seg]) =
      max (w0MxCarry sc bs) (max (w0Loc sc (w0Words seg)) (w0FE (w0Words seg).pm)) := by
  unfold w0MxCarry; rw [List.foldl_append]; rfl

/-- The words of the blocks of a trace are valid at the trace's end: those of every finished
block since the arrival at pc `w0ArrLPc`, and those of the block in progress once it has voted
(pc 578). -/
@[expose]
def W0Now (sc : ℝ) (l : List Event) : Prop :=
  (∀ seg ∈ (w0Fin l).1, W0Ok sc (w0Words seg)) ∧
    ((∃ e ∈ (w0Fin l).2, e.pc = 578) → W0Ok sc (w0Words (w0Fin l).2))

/-- The words a block in progress has read so far are those of a valid block: some valid block
`w'` has the same low half, high half, mask word, peer pairs and exchange word wherever the
block in progress has read them (the others still have their defaults). It is what the runs
before the vote need: their words are not yet `W0Ok`. -/
@[expose]
def W0Early (sc : ℝ) (l : List Event) : Prop :=
  (w0Fin l).2 = [] ∨ ∃ w' : W0Words, W0Ok sc w' ∧
    ((w0Words (w0Fin l).2).lo = [] ∨ (w0Words (w0Fin l).2).lo = w'.lo) ∧
    ((w0Words (w0Fin l).2).hi = [] ∨ (w0Words (w0Fin l).2).hi = w'.hi) ∧
    ((w0Words (w0Fin l).2).mw = .pred false ∨ (w0Words (w0Fin l).2).mw = w'.mw) ∧
    (∀ k < 8, (w0Words (w0Fin l).2).pw k = (.pred false, .pred false) ∨
      (w0Words (w0Fin l).2).pw k = w'.pw k) ∧
    ((w0Words (w0Fin l).2).pm = .pred false ∨ (w0Words (w0Fin l).2).pm = w'.pm)

/-! ### Words read as extended reals -/

/-- A clean word that reads as `x`, a real or `-inf`. -/
@[expose]
def Rd (v : Value) (x : EReal) : Prop :=
  PTX.V5.Core.Clean v ∧ PTX.Assumption.readEReal .f32 v = some (.ok x) ∧
    ((∃ r : ℝ, x = r) ∨ x = ⊥)

theorem rd_lane {v : Value} {x : EReal} (h : Rd v x) :
    (∃ r : ℝ, x = r) ∨ x = ⊥ := h.2.2

theorem rd_read {v : Value} {x : EReal} (h : Rd v x) :
    PTX.Assumption.readEReal .f32 v = some (.ok x) := h.2.1

theorem rd_unique {v : Value} {x y : EReal} (hx : Rd v x) (hy : Rd v y) : x = y := by
  have h := hx.2.1.symm.trans hy.2.1
  simpa using h

/-! ### The epilogue's words -/

/-- The pcs of the loads of the accumulator words. -/
@[expose]
def w0OPcs : List Nat := [716, 817, 918, 1019, 1201, 1361, 1519, 1676]

/-- The peer's row-sum word a block read (the last read at pc 1157). -/
@[expose]
def w0EpiPe (seg : List Event) : Value := (w0Last w0RdVal [1157] seg).getD (.pred false)

/-- The accumulator words a block read (the last load at the pcs of `w0OPcs`). -/
@[expose]
def w0EpiO (seg : List Event) : List Value := (w0Last w0TcVals w0OPcs seg).getD []

/-- The sink word an event leaves: `-inf` at the `setmaxnreg`, the sink load's word at pc 156
scaled by the multiplier `0x3FB8AA3B`. -/
@[expose]
def w0SkOf (e : Event) : Option Value :=
  if e.pc = 103 then some (.bits 32 (BitVec.ofNat 64 4286578688))
  else if e.pc = 156 then
    match e.kind with
    | .nc _ bs => some (SinkScale.word ((rebuild 3 bs).toOption.getD (.pred false)))
    | _ => none
  else none

/-- The sink word after the events `l`. -/
@[expose]
def w0SkWord (l : List Event) : Value :=
  (l.filterMap w0SkOf).getLast?.getD (.bits 32 (BitVec.ofNat 64 4286578688))

/-- The word the sink load at pc 156 returns, unscaled. -/
@[expose]
def w0SkRawOf (e : Event) : Option Value :=
  if e.pc = 156 then
    match e.kind with
    | .nc _ bs => some ((rebuild 3 bs).toOption.getD (.pred false))
    | _ => none
  else none

/-- The raw sink word after the events `l`: the last sink load's word, if there was one. -/
@[expose]
def w0SkRaw (l : List Event) : Option Value := (l.filterMap w0SkRawOf).getLast?

/-- **The words the epilogue reads are valid** at the end of the events `l`: the sink word is
`-inf` or reads as a number, the peer's row-sum word of the block in progress is unread or reads as
a non-negative number (zero for a row without a kept column), the accumulator words of its
last output load are unread or are 64 words that read as numbers, and the raw word of the sink load
(pc 156, before the scaling) reads as a number (the sink input is a real float). -/
@[expose]
def W0EpiOk (sc : ℝ) (l : List Event) : Prop :=
  (w0SkWord l = w0NegInf ∨ ∃ sk, Rd (w0SkWord l) sk) ∧
    (w0EpiPe (w0Scan l).2 = .pred false ∨ ∃ p : ℝ, 0 ≤ p ∧ Rd (w0EpiPe (w0Scan l).2) p ∧
      (w0MxCarry sc (w0Fin l).1 = ⊥ → p = 0)) ∧
    (w0EpiO (w0Scan l).2 = [] ∨ ((w0EpiO (w0Scan l).2).length = 64 ∧
      ∃ O : Nat → ℝ, ∀ i < 64, Rd ((w0EpiO (w0Scan l).2).getD i (.pred false)) (O i))) ∧
    (∀ v, w0SkRaw l = some v → ∃ x, Rd v x)

/-- **A valid trace** (valid rows, the guard itself) with the positive scale `sc`: the words are
valid at the end of every prefix, and the words of the block in progress are those of a valid
block (`W0Early`), and the epilogue's words are valid (`W0EpiOk`). -/
@[expose]
def W0Valid (sc : ℝ) (l : List Event) : Prop :=
  (∀ j ≤ l.length, W0Now sc (l.take j)) ∧ (∀ j ≤ l.length, W0Early sc (l.take j)) ∧
    ∀ j ≤ l.length, W0EpiOk sc (l.take j)

theorem W0Valid.take {sc : ℝ} {l : List Event} (h : W0Valid sc l) {j : Nat} :
    W0Valid sc (l.take j) :=
  ⟨fun i hi => by
    rw [List.take_take]
    exact h.1 (min i j) (by simp at hi; omega),
   fun i hi => by
    rw [List.take_take]
    exact h.2.1 (min i j) (by simp at hi; omega),
   fun i hi => by
    rw [List.take_take]
    exact h.2.2 (min i j) (by simp at hi; omega)⟩

theorem W0Valid.now {sc : ℝ} {l : List Event} (h : W0Valid sc l) : W0Now sc l := by
  simpa using h.1 l.length le_rfl

theorem W0Valid.early {sc : ℝ} {l : List Event} (h : W0Valid sc l) : W0Early sc l := by
  simpa using h.2.1 l.length le_rfl

theorem W0Valid.epi {sc : ℝ} {l : List Event} (h : W0Valid sc l) : W0EpiOk sc l := by
  simpa using h.2.2 l.length le_rfl

/-- **The probability of column `i`** a lane stores in its block in progress after the events `l`:
`2 ^ (sc s_i - m')` with the new maximum `m'` of the block (`w0Max`) from the statistics after the
blocks finished since the arrival at pc `w0ArrLPc` (`w0Carry`). -/
@[expose]
def w0PWord (sc : ℝ) (l : List Event) (i : Nat) : ℝ :=
  w0Prob sc (w0Max sc (w0Carry sc (w0Fin l).1).1 (w0Words (w0Fin l).2))
    (w0Score (w0Words (w0Fin l).2) i)

/-- The sum the epilogue starts from: zero for a row without a kept column, else the carried one. -/
@[expose]
def w0ESum (r : EReal) (l : ℝ) : ℝ := if r = ⊥ then 0 else l

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
public section

/-! # Warpgroup 0's epilogue: the words a block read and the factor they give

The vocabulary of the epilogue value export (`Wg0/Export/EpiIface.lean`): the peer's row-sum word
(the last read at pc 1157, `w0EpiPe`), the accumulator words (`w0EpiO`) and the sink word the
trace left (`w0SkWord`) are in `Iface/W0Value.lean`; here are the numbers they give: the weight
of the sink `w0Sk2`, the factor of the output `w0Fac`, the maximum the epilogue uses `w0EMax`,
the LSE word `w0LseV`, and the two as the carried statistics of a trace give them (`w0EpiF`,
`w0EpiLse`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

/-- The maximum the epilogue uses: `-inf` for a row without a kept column, else the carried one. -/
@[expose]
def w0EMax (r : EReal) (m : ℝ) : EReal := if r = ⊥ then ⊥ else (m : EReal)

/-- The weight of the sink: `2 ^ (sk - m)`, zero for no sink. -/
@[expose]
def w0Sk2 (sk : EReal) (m : ℝ) : ℝ := if sk = ⊥ then 0 else (2 : ℝ) ^ (sk.toReal - m)

/-- **The factor of the output** for the sum `s`, the sink word `sk` and the maximum `m`: zero for
a zero sum, else `1 / (s + 2 ^ (sk - m))`. -/
@[expose]
def w0Fac (s : ℝ) (sk : EReal) (m : ℝ) : ℝ := if s = 0 then 0 else 1 / (s + w0Sk2 sk m)

/-- The value the LSE word holds: `+inf` for no kept column or a zero sum. -/
@[expose]
def w0LseV (s : ℝ) (M : EReal) : Value :=
  if s = 0 ∨ M = ⊥ then .bits 32 (BitVec.ofNat 64 2139095040)
  else .float .f32 (M.toReal * lseLog2Factor + Real.log s / Real.log 2 * lseLog2Factor)

/-- **The epilogue's factor**: `w0Fac (w0ESum r l + p) sk m` from the statistics `m`, `l`, the true
maximum `r` the finished blocks of the trace `tr` carry, the peer's word `p` and the sink `sk`. -/
@[expose]
def w0EpiF (sc : ℝ) (tr : List Event) (p : ℝ) (sk : EReal) : ℝ :=
  w0Fac (w0ESum (w0MxCarry sc (w0Fin tr).1) (w0Carry sc (w0Fin tr).1).2 + p) sk
    (w0Carry sc (w0Fin tr).1).1

/-- **The epilogue's LSE word** (`w0LseV`): `+inf` for a zero sum or no kept column, else
`(M + log2 s) ln 2` with the sum `s = l + p` and the maximum `M` the true maximum selects. -/
@[expose]
def w0EpiLse (sc : ℝ) (tr : List Event) (p : ℝ) : Value :=
  w0LseV (w0ESum (w0MxCarry sc (w0Fin tr).1) (w0Carry sc (w0Fin tr).1).2 + p)
    (w0EMax (w0MxCarry sc (w0Fin tr).1) (w0Carry sc (w0Fin tr).1).1)

/-- **A valid trace of lane `g`** (valid rows): the words of its blocks are valid at the end of
every prefix (`W0Valid`, scale `P.scale`). -/
@[expose]
def W0Trace (P : Params) (X : Execution) (g : Nat) : Prop := W0Valid P.scale (X.tr g)

namespace Wg0

/-- The four output chunks' first pcs of their eight staging stores. -/
@[expose]
def ost2Base (c : Fin 4) : Nat := [1331, 1491, 1649, 1806].getD c.val 0

end Wg0

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: valid-rows
-- iface: W0Rows producer=N status=proved domain=consistent
-- iface: ScoreRead producer=N status=proved domain=valid-rows
-- iface: MaskRead producer=N status=proved domain=valid-rows
-- iface: OutRead producer=N status=proved domain=valid-rows
public section

/-! # Warpgroup 0's loads "read as" the reference's numbers

Two links between the words a lane of warpgroup 0 read in its finished blocks and the Spec's
reference, each stated at the lane's row-sum read of the epilogue (pc 1157), where the lane's
finished blocks are all of its CTA's blocks (`w0Fin` of the prefix). A lane `g` is row
`(e, q, h)` = (`%ctaid.y`, `%ctaid.x`, `%tid.x % 64`), half `%tid.x / 64` (the half selects
columns `32 half + i` of each 64-column block).

* `ScoreRead`: the lane's score words of block `t` read as the QK product of Q and the dequantized
  K of the block's slot: where the mask keeps column `i`, the high score word plus the peer's word
  is `score`.
* `MaskRead`: the validity word's bit `i` is `slotValid` of the block's slot.

* `OutRead`: at a staging store of the output (pcs `ost2Base c + j`), the lane's accumulator words
  are 64, the sink word reads as the sink's exponent (`-inf` without a sink), and word `i` reads as
  the number `O` with `O 2 ^ m` the sum over the finished blocks and their 64 slots of weight times
  value of the output column `128 half + off c + i` (`m` the carried maximum).

"Valid rows": all three take `W0Rows`, the words of the lanes' blocks being finite numbers.
Both are stated, not proved: the word-level reads of the Tensor Memory loads and the index
lanes' values are another lane's. The block's cache tag and slot are those of the reference
(`blockExtra`, `blockSlot` of `Lib/Result/Run.lean`), written here in the Spec's terms. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

/-- The batch (`%ctaid.y`) of lane `g`. -/
@[expose]
def w0Batch (L : Launch) (g : Nat) : Nat := (L.ctaidOf (g / L.block)).y % 2 ^ 32

/-- The query (`%ctaid.x`) of lane `g`. -/
@[expose]
def w0Query (L : Launch) (g : Nat) : Nat := (L.ctaidOf (g / L.block)).x % 2 ^ 32

/-- The head of lane `g` (`%tid.x % 64`). -/
@[expose]
def w0Head (L : Launch) (g : Nat) : Nat := (L.tidOf g).x % 64

/-- The half of lane `g` (`%tid.x / 64`): its columns of a block are `32 half + i`. -/
@[expose]
def w0Half (L : Launch) (g : Nat) : Nat := (L.tidOf g).x / 64

/-- The main cache's block count of batch `e` (`orig_topk_padded / 64`, at least one). -/
@[expose]
def w0OrigBlocks (P : Params) (e : Nat) : Nat := max ((P.topkLen e + 63) / 64) 1

/-- The cache tag of block `t` of batch `e`: the extra cache after the main cache's blocks. -/
@[expose]
def w0BlockExtra (P : Params) (e t : Nat) : Bool := decide (w0OrigBlocks P e ≤ t)

/-- The position of column `j` of block `t` in its cache's index array. -/
@[expose]
def w0BlockSlot (P : Params) (e t j : Nat) : Nat :=
  if w0BlockExtra P e t then (t - w0OrigBlocks P e) * 64 + j else t * 64 + j

/-- **The valid rows**: the words of every lane of warpgroup 0 (`%tid.x < 128`) are valid
(`W0Trace`: finite numbers at the end of every prefix). The guard of `ScoreRead` and
`MaskRead`. -/
@[expose]
def W0Rows (P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ g, g < L.threads → (L.tidOf g).x < 128 → W0Trace P X g

/-- **The scores a lane read** (valid rows): at the lane's epilogue, every finished block `t`
keeps the column `i` that its mask word keeps, and there the high score word plus the peer's word
reads as the QK product `score` of the block's slot. -/
@[expose]
def ScoreRead (P : Params) (L : Launch) (X : Execution) (_hvalid : W0Rows P L X) : Prop :=
  ∀ g k e, g < L.threads → X.get (g, k) = some e → e.pc = 1157 →
    ∀ t seg, (w0Fin ((X.tr g).take k)).1[t]? = some seg → ∀ i < 32, w0Bit (w0Words seg).mw i →
      w0F ((w0Words seg).hi.getD i (.pred false)) + w0PeerF (w0Words seg) i =
        score P (w0Batch L g) (w0Query L g) (w0Head L g) (w0BlockExtra P (w0Batch L g) t)
          (w0BlockSlot P (w0Batch L g) t (32 * w0Half L g + i))

/-- **The masks a lane read** (valid rows): bit `i` of the mask word of every finished block `t`
is `slotValid` of the block's slot `32 half + i`. -/
@[expose]
def MaskRead (P : Params) (L : Launch) (X : Execution) (_hvalid : W0Rows P L X) : Prop :=
  ∀ g k e, g < L.threads → X.get (g, k) = some e → e.pc = 1157 →
    ∀ t seg, (w0Fin ((X.tr g).take k)).1[t]? = some seg → ∀ i < 32,
      (w0Bit (w0Words seg).mw i = true ↔
        slotValid P (w0Batch L g) (w0Query L g) (w0BlockExtra P (w0Batch L g) t)
          (w0BlockSlot P (w0Batch L g) t (32 * w0Half L g + i)))

/-- The sink word the reference gives head `h`: `s * sinkLog2Factor`, `-inf` for none. -/
@[expose]
def w0SinkE (P : Params) (h : Nat) : EReal :=
  match P.sink h with
  | some s => ((s * sinkLog2Factor : ℝ) : EReal)
  | none => ⊥

/-- **The output a lane staged** (valid rows): at every staging store `ost2 c j` of a lane, its
accumulator words (the last chunk load) are 64, the sink word reads as `w0SinkE`, and word `i`
reads as a number `O` with `O 2 ^ m` the sum over the finished blocks `t` and their 64 slots `j'`
of `weight * value` of the output column `128 half + [0, 64, 256, 320][c] + i`, where `m` is the
maximum the finished blocks carry. -/
@[expose]
def OutRead (P : Params) (L : Launch) (X : Execution) (_hvalid : W0Rows P L X) : Prop :=
  ∀ g k e (c : Fin 4) (j : Fin 8), g < L.threads → X.get (g, k) = some e →
    e.pc = Wg0.ost2Base c + j.val →
    (w0EpiO (w0Scan ((X.tr g).take k)).2).length = 64 ∧
    Rd (w0SkWord ((X.tr g).take k)) (w0SinkE P (w0Head L g)) ∧
    ∀ i < 64, ∃ O : ℝ,
      Rd ((w0EpiO (w0Scan ((X.tr g).take k)).2).getD i (.pred false)) (O : EReal) ∧
      O * (2 : ℝ) ^ (w0Carry P.scale (w0Fin ((X.tr g).take k)).1).1 =
        ∑ t ∈ Finset.range (w0Fin ((X.tr g).take k)).1.length, ∑ j' ∈ Finset.range 64,
          weight P (w0Batch L g) (w0Query L g) (w0Head L g) (w0BlockExtra P (w0Batch L g) t)
              (w0BlockSlot P (w0Batch L g) t j') *
            slotValue P (w0Batch L g) (w0Query L g) (w0BlockExtra P (w0Batch L g) t)
              (w0BlockSlot P (w0Batch L g) t j')
              (128 * w0Half L g + [0, 64, 256, 320].getD c.val 0 + i)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
section

-- domain: consistent
public section

/-! # The number of finished blocks of a trace

The finished blocks `(w0Fin l).1` of a trace are the blocks closed (pc 1122) since the last arrival
at pc 200. When no block is closed before an arrival at pc 200, their number is the number of events
at pc 1122 (`w0Fin_length`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

/-- The events of `l` at pc 1122 (the blocks closed so far). -/
@[expose]
def w0Closed (l : List Event) : Nat := l.countP fun e => e.pc = w0ArrSPc

/-- No block is closed before an arrival at pc 200. -/
@[expose]
def W0NoEarlyClose (l : List Event) : Prop :=
  ∀ i (hi : i < l.length), (l[i]'hi).pc = w0ArrLPc → w0Closed (l.take i) = 0

theorem W0NoEarlyClose.init {l : List Event} {e : Event} (h : W0NoEarlyClose (l ++ [e])) :
    W0NoEarlyClose l := by
  intro i hi hpc
  have := h i (by simp; omega) (by rw [List.getElem_append_left hi]; exact hpc)
  rwa [List.take_append_of_le_length hi.le] at this

/-- **The finished blocks of a trace are its closing events** (no block closed before pc 200). -/
theorem w0Fin_length {l : List Event} (h : W0NoEarlyClose l) :
    (w0Fin l).1.length = w0Closed l := by
  induction l using List.reverseRecOn with
  | nil => simp [w0Fin, w0Closed]
  | append_singleton l e ih =>
    have ih := ih h.init
    have hne : ¬ (w0ArrLPc = w0ArrSPc) := by unfold w0ArrLPc w0ArrSPc; decide
    unfold w0Closed at ih ⊢
    rw [w0Fin_snoc, List.countP_append]
    by_cases h1 : e.pc = w0ArrSPc
    · simp [h1, ih]
    · by_cases h2 : e.pc = w0ArrLPc
      · have := h l.length (by simp) (by simp [h2])
        simp only [List.take_left'] at this
        unfold w0Closed at this
        simp [h2, hne, this]
      · simp [h1, h2, ih]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # The input of warpgroup 0's rescale vote

The vote at pc 578 takes, per lane, the predicate `r21 - m > 6.0` where `r21` is the larger of the
lane's scaled row maximum and the peer's (`w0Loc`, `w0FE pm` of the block in progress) and `m` the
carried maximum (`ftz` comparison, extended reals). `w0VoteArg` is that bit from the block's words
and the carried maximum; `w0VoteIn` from a trace. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Assumption

noncomputable section

/-- The vote's predicate of a block with words `w`, scale `sc` and carried maximum `m`. -/
@[expose]
def w0VoteArg (sc : ℝ) (w : W0Words) (m : ℝ) : Bool :=
  erealCompare .gt (max (w0Loc sc w) (w0FE w.pm) + -(m : EReal)) ((6 : ℝ) : EReal)

/-- The vote's predicate depends on the words only through the larger of the two maxima. -/
theorem w0VoteArg_of_max {sc : ℝ} {w w' : W0Words} {m : ℝ}
    (h : max (w0Loc sc w) (w0FE w.pm) = max (w0Loc sc w') (w0FE w'.pm)) :
    w0VoteArg sc w m = w0VoteArg sc w' m := by
  unfold w0VoteArg
  rw [h]

/-- The vote's predicate at the end of the trace `l`: the block in progress against the maximum
the finished blocks carried. -/
@[expose]
def w0VoteIn (sc : ℝ) (l : List Event) : Bool :=
  w0VoteArg sc (w0Words (w0Fin l).2) (w0Carry sc (w0Fin l).1).1

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The words a block has loaded when its code reaches a site

`W0Loaded l p`: after the events `l` of a lane of warps 0 to 3, a lane whose next event is at the
pc `p` of the loop (`p` at most the softmax-ready arrival, pc 1122) has loaded the words the
code up to `p` reads: the score halves (pcs 278 to 285) before the mask word (pc 289), the mask
word before the peer pairs, each peer pair (two reads at pc `477 + 5 k`) before the next, the
peer's row maximum (pc 572) after them; in the epilogue the accumulator words (pcs of
`w0OPcs`) before the rescales and the output chunks, the peer's row-sum word before the factor
and the log-sum-exp store; the rescale's stores and the staging stores read the same words.
A loaded word is not the default of `w0Words`, which is what the prefix facts of `W0Valid`
(`W0Early`: a word read is that of a valid block, or unread) need to speak of it.

It is a statement about the lane's events only (no state, no `HasUb`): it holds of the lane's
prefix before every event of a lane of warps 0 to 3. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

/-- **The words loaded before the next event at pc `p`**, after the events `l` of the lane. -/
structure W0Loaded (l : List Event) (p : Nat) : Prop where
  /-- The score halves are loaded before the mask word. -/
  score : 289 ≤ p → p ≤ 1122 →
    (w0Words (w0Fin l).2).lo ≠ [] ∧ (w0Words (w0Fin l).2).hi ≠ []
  /-- The mask word is loaded before the peer pairs. -/
  mask : 289 < p → p ≤ 1122 → (w0Words (w0Fin l).2).mw ≠ .pred false
  /-- Each peer pair is loaded before the next site. -/
  pair : ∀ j < 8, 477 + 5 * j < p → p ≤ 1122 →
    (w0Words (w0Fin l).2).pw j ≠ (.pred false, .pred false)
  /-- The peer's row maximum is loaded before the vote. -/
  peerMax : 572 < p → p ≤ 1122 → (w0Words (w0Fin l).2).pm ≠ .pred false
  /-- The accumulator words are loaded before the rescales and the output chunks. -/
  acc : p ∈ [717, 814, 818, 915, 919, 1016, 1020, 1117, 1202, 1362, 1520, 1677,
      1331, 1332, 1333, 1334, 1335, 1336, 1337, 1338, 1491, 1492, 1493, 1494, 1495, 1496, 1497,
      1498, 1649, 1650, 1651, 1652, 1653, 1654, 1655, 1656, 1806, 1807, 1808, 1809, 1810, 1811,
      1812, 1813] → w0EpiO (w0Fin l).2 ≠ []
  /-- The peer's row-sum word is loaded before the factor and the log-sum-exp store. -/
  rowSum : p ∈ [1178, 1187, 1202, 1362, 1520, 1677,
      1331, 1332, 1333, 1334, 1335, 1336, 1337, 1338, 1491, 1492, 1493, 1494, 1495, 1496, 1497,
      1498, 1649, 1650, 1651, 1652, 1653, 1654, 1655, 1656, 1806, 1807, 1808, 1809, 1810, 1811,
      1812, 1813] → w0EpiPe (w0Fin l).2 ≠ .pred false

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # What warpgroup 0's reads deliver: the typing of the words

`W0Payloads P L X`: every event of a lane of warps 0 to 3 that delivers a word warpgroup 0 reads
carries a word of the right TYPE, and the one fact about the peer lane's statistics the epilogue
needs. It is event by event, in the vocabulary of the trace (`w0Words`, `Rd`, `W0Fin`), and is the
hypothesis of `wg0_noUb` (`Wg0/Export/NoUb.lean`): the strict steps of warpgroup 0's data machine
need these words to be numbers (the conditions of the arithmetic runs), and the words come from
other lanes' stores and from the Tensor Memory loads.

* the score loads: the high half's 32 words are clean finite numbers (pcs 278, 285), the low
  half's 32 words are score halves (pcs 280, 283);
* the validity word (pc 289) is a 32-bit word; a peer element (pcs `477 + 5 k`) has two half
  words that read as finite numbers; the peer's row maximum (pc 572) is a clean finite number or
  the pattern of negative infinity;
* the length loads (pcs 168, 181) read bytes that rebuild to a word;
* the sink load (pc 156) reads the bits of a finite `f32`;
* the peer's row-sum word (pc 1157) reads as `p` with `0 ≤ p`, and `p = 0` while the lane's
  carried maximum is still `-inf` (the partner stored its own sum, which is zero then);
* the accumulator loads (`w0OPcs`) are 64 words that read as numbers.

The scale `0 < P.scale` is a parameter fact, not a payload. A word is typed by how it READS
(`Rd`, `W0Fin`), never by its constructor. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

/-- **The typing of the word event `e` delivers**, after the events `l` of its lane (the scale
`sc` fixes the carried maximum the row-sum field speaks of). -/
@[expose]
def W0EvPayload (sc : ℝ) (l : List Event) (e : Event) : Prop :=
  (∀ vals, w0TcVals e = some vals → (e.pc = 278 ∨ e.pc = 285) →
    vals.length = 32 ∧ ∀ c < 32,
      PTX.V5.Core.Clean (vals.getD c (.pred false)) ∧ W0Fin (vals.getD c (.pred false))) ∧
  (∀ vals, w0TcVals e = some vals → (e.pc = 280 ∨ e.pc = 283) →
    vals.length = 32 ∧ ∀ c < 32,
      Kernels.FlashMlaSparseDecodeH64.Assumptions.scoreHalf (vals.getD c (.pred false))) ∧
  (∀ x bs, e.kind = .nc x bs → (e.pc = 168 ∨ e.pc = 181) → ∃ v, rebuild 3 bs = .ok v) ∧
  (∀ x bs, e.kind = .rd x bs → e.pc = 289 →
    ∃ n < 2 ^ 32, rebuild 3 bs = .ok (.bits 32 (BitVec.ofNat 64 n))) ∧
  (∀ x bs, e.kind = .rd x bs → (∃ k < 8, e.pc = 477 + 5 * k) →
    ∃ v, rebuild 3 bs = .ok v ∧ W0Fin (splitValue 64 v).1 ∧ W0Fin (splitValue 64 v).2) ∧
  (∀ x bs, e.kind = .rd x bs → e.pc = 572 →
    ∃ v, rebuild 3 bs = .ok v ∧ PTX.V5.Core.Clean v ∧ (W0Fin v ∨ v = w0NegInf)) ∧
  (∀ x bs, e.kind = .nc x bs → e.pc = 156 →
    ∃ (bits : Nat) (q : ℚ), bits < 2 ^ 32 ∧ f32Value bits = some q ∧
      rebuild 3 bs = .ok (PTX.V5.Core.b32 bits)) ∧
  (∀ x bs, e.kind = .rd x bs → e.pc = 1157 →
    ∃ (v : Value) (p : ℝ), rebuild 3 bs = .ok v ∧ 0 ≤ p ∧ Rd v p ∧
      (w0MxCarry sc (w0Fin l).1 = ⊥ → p = 0)) ∧
  (∀ vals, w0TcVals e = some vals → e.pc ∈ w0OPcs →
    vals.length = 64 ∧ ∃ O : Nat → ℝ, ∀ i < 64, Rd (vals.getD i (.pred false)) (O i))

/-- **The payloads of warpgroup 0**: every event of a lane of warps 0 to 3 (the startup's, the
warpgroup's) carries the typed words, given the events of its lane before it. -/
@[expose]
def W0Payloads (P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ g k e, g < L.threads → MbarRow.warp L g < 4 → X.get (g, k) = some e →
    W0EvPayload P.scale ((X.tr g).take k) e

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end
end
end
end
end
end

section
-- iface: RescaleStep producer=W1 status=proved domain=consistent
public section

/-! # A rescale store's words are the loaded words times the factor

The statement the Tensor Memory chain of the MMA lane needs from warpgroup 0 (`RescaleStep`): a
word a store of the warpgroup wrote to a cell is a number (a clean four-byte word that reads as
an `f32`) whenever every register of an earlier load of the same lane read such a word. The loaded
chunk is the accumulator's earlier MMA result (`Protocol/Values/MmaResults.lean`); the factor is
warpgroup 0's (`W0Valid`, `Iface/W0Value.lean`), a number on a valid trace. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

/-- A clean four-byte word whose finite float interpretation is `r`. -/
@[expose]
def FiniteF32 (v : Value) (r : ℝ) : Prop :=
  PTX.V5.Core.Clean v ∧ valFloat .f32 v = .ok r

/-- **A rescale store's word is a number when the words its lane loaded before are**: for every
word a store of the lane wrote to a cell there is a load of the same lane before the store such
that, if each register of the load read a number, the word is a number. -/
@[expose]
def RescaleStepAt (L : Launch) (X : Execution) (st : EvId) : Prop :=
  ∀ (cell : TcMma.Cell) (old : Value), TcMma.StoreValue L X st cell old →
    ∃ (e : EvId) (a : Nat) (vals : List Value) (sh : TcShape), X.TLd e a vals sh ∧
      e.1 = st.1 ∧ e.2 < st.2 ∧
      ((∀ v ∈ vals, ∃ r : ℝ, FiniteF32 v r) → ∃ r : ℝ, FiniteF32 old r)

/-- The rescale-step fact at every event. -/
@[expose]
def RescaleStep (L : Launch) (X : Execution) : Prop := ∀ st, RescaleStepAt L X st

/-- A four-byte float word is a number. -/
theorem okF_float (r : ℝ) : FiniteF32 (.float .f32 r) r :=
  ⟨PTX.V5.Core.clean_float r, rfl⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

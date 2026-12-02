-- SPDX-License-Identifier: Apache-2.0
module

public import Core.Assembly.Execution
public import Core.Tc.TcMmaOperands
public import Core.Tc.TcMmaResultLayout
public import Kernels.TmlFa4Fwd.Spec
public import Lemmas.Exec.Order.ElectOrdinal
public import Lemmas.Hw.Tcgen05.MmaOperandObservations
public import Lemmas.Hw.Tcgen05.TcDataCell
public import Lemmas.Hw.Tcgen05.TcMmaOperands
public import Lemmas.Hw.Tcgen05.TcMmaSingleLayout
public import Lemmas.Hw.Tcgen05.TcMmaSource
public import Lemmas.Hw.Tcgen05.TcSharedAddress
public import Lemmas.Hw.Tensor.BoxWrite
public import Lemmas.V5.Domain.Ops
public import Lemmas.V5.Domain.Trace
public import Lemmas.V5.Machine
import Mathlib.Tactic.IntervalCases

public section

/-! # Consolidated Tensor Memory and shared-memory layout lemmas (`TmlFa4Fwd`, Flow-free) -/

/-! ## From Lib/TmemRegion.lean -/
namespace PTX.Kernels.TmlFa4Fwd.Proof.Tm
open PTX PTX.V5 PTX.V5.Domain TcMma

noncomputable section

/-- The mbarrier object at shared offset `o` of CTA `c`. -/
abbrev bar (L : Launch) (c o : Nat) : Loc := ⟨.shared, c, L.sharedBase + o⟩

/-- Stage `st`'s S-full, P-full, second P-full and O-full objects in CTA `c`. -/
abbrev sFull (L : Launch) (c st : Nat) : Loc := bar L c (80 + 8 * st)
abbrev pFull (L : Launch) (c st : Nat) : Loc := bar L c (96 + 8 * st)
abbrev p2Full (L : Launch) (c st : Nat) : Loc := bar L c (112 + 8 * st)
abbrev oFull (L : Launch) (c st : Nat) : Loc := bar L c (144 + 8 * st)

/-- A Tensor Memory cell of stage `st`'s scores. -/
@[expose] def InS (st : Nat) (cell : Cell) : Prop :=
  128 * st ≤ cell.column ∧ cell.column < 128 * st + 128

/-- A Tensor Memory cell of stage `st`'s probabilities (the upper half of its scores). -/
@[expose] def InP (st : Nat) (cell : Cell) : Prop :=
  128 * st + 64 ≤ cell.column ∧ cell.column < 128 * st + 128

/-- A Tensor Memory cell of stage `st`'s output accumulator. -/
@[expose] def InO (st : Nat) (cell : Cell) : Prop :=
  256 + 128 * st ≤ cell.column ∧ cell.column < 384 + 128 * st

/-- A cell of the probabilities published through the second P-full object. -/
@[expose] def InPHigh (st : Nat) (cell : Cell) : Prop := 128 * st + 112 ≤ cell.column

/-- Commits of lane `g` to stage `st`'s S-full object before its event `i`. -/
@[expose] def sCommits (L : Launch) (X : Execution) (g st i : Nat) : Nat :=
  ((X.tr g).take i).countP (commitsTo (sFull L (g / L.block) st))

/-- Successful polls of lane `g` of stage `st`'s P-full object before event `i`. -/
@[expose] def pPolls (L : Launch) (X : Execution) (g st i : Nat) : Nat :=
  okPolls (pFull L (g / L.block) st) ((X.tr g).take i)

/-- The same for the second P-full object. -/
@[expose] def p2Polls (L : Launch) (X : Execution) (g st i : Nat) : Nat :=
  okPolls (p2Full L (g / L.block) st) ((X.tr g).take i)

/-- Successful polls of lane `g` of stage `st`'s S-full object before event `i`. -/
@[expose] def sPolls (L : Launch) (X : Execution) (g st i : Nat) : Nat :=
  okPolls (sFull L (g / L.block) st) ((X.tr g).take i)

/-- Arrivals of lane `g` on stage `st`'s P-full object before event `i`. -/
@[expose] def pArr (L : Launch) (X : Execution) (g st i : Nat) : Nat :=
  arrivals (pFull L (g / L.block) st) ((X.tr g).take i)

/-- Successful polls of lane `g` of the K/V ring's full objects before event `i`: the ring uses the
MMA lane has acquired. -/
@[expose] def kvPolls (L : Launch) (X : Execution) (g i : Nat) : Nat :=
  okPolls (bar L (g / L.block) 32) ((X.tr g).take i) +
    okPolls (bar L (g / L.block) 40) ((X.tr g).take i) +
    okPolls (bar L (g / L.block) 48) ((X.tr g).take i)

/-- Commits of lane `g` to the K/V ring's empty objects before event `i`: the ring uses the MMA
lane has released. -/
@[expose] def kvRels (L : Launch) (X : Execution) (g i : Nat) : Nat :=
  ((X.tr g).take i).countP (commitsTo (bar L (g / L.block) 56)) +
    ((X.tr g).take i).countP (commitsTo (bar L (g / L.block) 64)) +
    ((X.tr g).take i).countP (commitsTo (bar L (g / L.block) 72))

/-- A Tensor Memory store event. -/
@[expose] def isTcSt (e : Event) : Bool := match e.kind with | .tc (.st ..) => true | _ => false

/-- Tensor Memory stores of lane `g` before event `i`. -/
@[expose] def stN (X : Execution) (g i : Nat) : Nat := ((X.tr g).take i).countP isTcSt

/-- A count does not grow over events of no class. -/
theorem countP_take_eq {X : Execution} {g k w : Nat} {f : Event → Bool} (hkw : k ≤ w)
    (hw : w ≤ (X.tr g).length)
    (h : ∀ i e, k ≤ i → i < w → X.get (g, i) = some e → f e = false) :
    ((X.tr g).take w).countP f = ((X.tr g).take k).countP f := by
  induction w, hkw using Nat.le_induction with
  | base => rfl
  | succ w hkw ih =>
    have hlt : w < (X.tr g).length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.countP_append,
      ih (by omega) fun i e h1 h2 => h i e h1 (by omega)]
    have := h w _ hkw (Nat.lt_succ_self w) (List.getElem?_eq_getElem hlt)
    simp [this]

/-- Event `e` of lane `h` comes after its event `i` and is neither a `tcgen05` event nor
undefined behaviour. -/
@[expose] def NonTcAfter (X : Execution) (h i e : Nat) : Prop :=
  i < e ∧ ∃ ev, X.get (h, e) = some ev ∧
    (∀ tk, ev.kind ≠ .tc tk) ∧ ∀ f, ev.kind ≠ .ub f

/-- The instruction descriptor of the QK MMAs (`0x8200490`). -/
@[expose]
def qkDsc : Descriptor := ⟨.one, .f16 .bf16 .f32, 128, 128, false, false, false, false, false⟩

/-- The instruction descriptor of the PV MMAs (`0x8210490`): B is transposed. -/
@[expose]
def pvDsc : Descriptor := ⟨.one, .f16 .bf16 .f32, 128, 128, false, false, false, true, false⟩

/-- A K-major and an MN-major shared descriptor of a 128-byte-swizzled tile. -/
@[expose] def kDesc (a : Nat) : TcShared.Descriptor := ⟨a, 16, 1024, 0, false, false, .b128⟩
@[expose] def mnDesc (a : Nat) : TcShared.Descriptor := ⟨a, 16384, 1024, 0, false, false, .b128⟩

/-- The descriptor of step `j` of the Q stage `st`, of the K slot `n` and of the V slot `n`. -/
@[expose] def qkA (L : Launch) (st : Nat) (j : Fin 8) : TcShared.Descriptor :=
  kDesc (L.sharedBase + 3072 + 32768 * st + 16384 * (j.val / 4) + 32 * (j.val % 4))
@[expose] def qkB (L : Launch) (n : Nat) (j : Fin 8) : TcShared.Descriptor :=
  kDesc (L.sharedBase + 68608 + 32768 * n + 16384 * (j.val / 4) + 32 * (j.val % 4))
@[expose] def pvB (L : Launch) (n : Nat) (j : Fin 8) : TcShared.Descriptor :=
  mnDesc (L.sharedBase + 68608 + 32768 * n + 2048 * j.val)

/-- **The QK MMA `j` of score tile `u` of stage `st`** at event `k` of lane `g`: it writes stage
`st`'s scores, reads A and B from shared memory, accumulates except at `j = 0`, and follows the
`u`-th S-full commit and the P-full polls of the tiles before `u`. -/
structure Qk (L : Launch) (X : Execution) (g k st u : Nat) (j : Fin 8) : Prop where
  issue : ∃ pc da db, X.get (g, k) = some ⟨pc, .tc (.mma (128 * st)
    ⟨qkDsc, da, db, g / L.block, g / L.block, none, {}⟩ (j.val != 0) [0, 0, 0, 0])⟩
  /-- The operands: the Q stage, and the K slot of ring use `2 u`. -/
  descs : ∀ {d s acc mask}, X.MmaIssue (g, k) d s acc mask →
    s.a = qkA L st j ∧ s.b = qkB L (2 * u % 3) j
  com : sCommits L X g st k = u
  p : pPolls L X g st k = u
  p2 : p2Polls L X g st k = u
  /-- The K slot of ring use `2 u` is acquired and not released. -/
  kv : kvPolls L X g k = 2 * u + 1
  rel : kvRels L X g k ≤ 2 * u
  /-- The Q stage is acquired and not released. -/
  q : okPolls (bar L (g / L.block) (8 * st)) ((X.tr g).take k) = 1
  qrel : ((X.tr g).take k).countP (commitsTo (bar L (g / L.block) (16 + 8 * st))) = 0
  el : elections X g k + 1 = 8 * u + (if st = 0 then (if u = 0 then 2 else 0) else 4)

/-- **The PV MMA `j` of tile `u` of stage `st`** at event `k` of lane `g`: it reads A from stage
`st`'s probabilities, accumulates into the stage's output accumulator except at `u = j = 0`, and
follows the S-full commit of tile `u`, the P-full poll of tile `u` and, from `j = 6`, the second
P-full poll of tile `u`. -/
structure Pv (L : Launch) (X : Execution) (g k st u : Nat) (j : Fin 8) : Prop where
  issue : ∃ pc db, X.get (g, k) = some ⟨pc, .tc (.mma (256 + 128 * st)
    ⟨pvDsc, db, db, g / L.block, g / L.block, some (128 * st + 64 + 8 * j.val), {}⟩
    (j.val != 0 || u != 0) [0, 0, 0, 0])⟩
  /-- The B operand: the V slot of ring use `2 u + 1`. -/
  descs : ∀ {d s acc mask}, X.MmaIssue (g, k) d s acc mask → s.b = pvB L ((2 * u + 1) % 3) j
  com : sCommits L X g st k = u + 1
  p : pPolls L X g st k = u + 1
  p2 : p2Polls L X g st k = u + (if 5 < j.val then 1 else 0)
  /-- The V slot of ring use `2 u + 1` is acquired and not released. -/
  kv : 2 * u + 2 ≤ kvPolls L X g k ∧ kvPolls L X g k ≤ 2 * u + 2 + st
  rel : kvRels L X g k ≤ 2 * u + 1
  /-- The stage's final O commit is later. -/
  oc : ((X.tr g).take k).countP (commitsTo (oFull L (g / L.block) st)) = 0
  el : st = 1 → elections X g k = 8 * u + 9

end
end PTX.Kernels.TmlFa4Fwd.Proof.Tm

/-! ## From Lib/TmemCells.lean -/
namespace PTX.Kernels.TmlFa4Fwd.Proof.Tm
open PTX PTX.V5 TcMma

noncomputable section

theorem qkDsc_valid : Valid qkDsc := by decide
theorem pvDsc_valid : Valid pvDsc := by decide

/-- The operands of one CTA's 128 × 128 MMA. -/
structure Spec128 (s : OperandSpec) (c : Nat) : Prop where
  dsc : s.descriptor = qkDsc ∨ s.descriptor = pvDsc
  low : s.lowCta = c
  high : s.highCta = c

theorem resultCell_128 {s : OperandSpec} {c base row col : Nat} (hs : Spec128 s c)
    (hb : base + 128 ≤ 512) (hr : row < 128) (hc : col < 128) :
    resultCell s base row col = some ⟨c, row, base + col⟩ := by
  obtain ⟨hd, hl, hh⟩ := hs
  have e1 : base / 2 ^ 16 = 0 := by omega
  have e2 : base % 2 ^ 16 = base := by omega
  unfold resultCell
  simp only [e1, e2]
  rcases hd with hd | hd <;> rw [hd] <;>
    simp [qkDsc_valid, pvDsc_valid, LaneAligned, resultColumns, CtaGroup.size, hl, hh] <;>
    simp [qkDsc, pvDsc, hr, hc, hb]

theorem resultCell_128_iff {s : OperandSpec} {c base row col : Nat} {cell : Cell}
    (hs : Spec128 s c) (hb : base + 128 ≤ 512) (h : resultCell s base row col = some cell) :
    row < 128 ∧ col < 128 ∧ cell = ⟨c, row, base + col⟩ := by
  have hrc : row < 128 ∧ col < 128 := by
    unfold resultCell at h
    simp only at h
    split at h
    · rename_i hv
      obtain ⟨-, -, h1, h2, -⟩ := hv
      rcases hs.dsc with hd | hd <;> rw [hd] at h1 h2 <;> exact ⟨h1, h2⟩
    · cases h
  refine ⟨hrc.1, hrc.2, ?_⟩
  rw [resultCell_128 hs hb hrc.1 hrc.2] at h
  exact (Option.some.inj h).symm

theorem writeCell_zero {s : OperandSpec} {c base row col : Nat} (hs : Spec128 s c)
    (hb : base + 128 ≤ 512) :
    writeCell s base [0, 0, 0, 0] row col = resultCell s base row col := by
  have hm : OutputMaskValid s.descriptor.group [0, 0, 0, 0] := by
    rcases hs.dsc with hd | hd <;> rw [hd] <;> decide
  unfold writeCell
  simp only [hm, not_true_eq_false, ↓reduceIte]
  cases h : resultCell s base row col with
  | none => rfl
  | some cell =>
    obtain ⟨hr, hc, rfl⟩ := resultCell_128_iff hs hb h
    have hsz : row / (s.descriptor.m / s.descriptor.group.size) = 0 := by
      rcases hs.dsc with hd | hd <;> rw [hd] <;>
        exact Nat.div_eq_of_lt (by simpa [qkDsc, pvDsc, CtaGroup.size] using hr)
    simp only [Option.bind_eq_bind, Option.bind_some, hsz, Nat.zero_mul, Nat.zero_add]
    have hi : row / 32 < 4 := by omega
    have : ([0, 0, 0, 0] : List Nat)[row / 32]? = some 0 := by
      interval_cases row / 32 <;> rfl
    rw [this]
    simp

end
end PTX.Kernels.TmlFa4Fwd.Proof.Tm

/-! ## From Lib/SmemElements.lean -/
namespace PTX.Kernels.TmlFa4Fwd.Proof.Tm
open PTX PTX.V5 TcMma

noncomputable section

variable {L : Launch}

/-- **The K-major byte of a 128-row operand** at `base + 2 c`. -/
theorem k_byteAddress {base c y k z : Nat} (hb : base % 128 = 0) (hz : z < 2) :
    TcShared.byteAddress 2 .k (kDesc (base + 2 * c)) y k z =
      some (base + TensorSwizzle.offset .b128 base (128 * y + 2 * (c + k) + z)) :=
  TcShared.k128_tma_byte 2 base c 16 y k z hb hz

/-- **The MN-major byte** with 64 columns per 16384-byte tile: column `64 r + y` is in tile `r`. -/
theorem mn_byteAddress {base r y k z : Nat} (hb : base % 128 = 0) (hy : y < 64) (hz : z < 2) :
    TcShared.byteAddress 2 .mn (mnDesc base) (64 * r + y) k z =
      some (base + 16384 * r + TensorSwizzle.offset .b128 (base + 16384 * r)
        (128 * k + 2 * y + z)) := by
  simp only [TcShared.byteAddress, mnDesc, TcShared.linear, TcShared.Swizzle.sectors,
    TcShared.Swizzle.offset]
  simp only [reduceCtorEq, ↓reduceIte, hz, true_and, true_implies, false_implies,
    Nat.reduceEqDiff]
  rw [← TensorSwizzle.offset_add_base _ (base + 16384 * r) _ (by omega)]
  congr 2
  omega

/-- The decomposition of an operand index: row, contraction, byte. -/
theorem index_split {index : Nat} (h : index < 4096) :
    ∃ y k z, y < 128 ∧ k < 16 ∧ z < 2 ∧ index = 32 * y + 2 * k + z :=
  ⟨index / 32, index / 2 % 16, index % 2, by omega, by omega, by omega, by omega⟩

theorem opBytes {s : OperandSpec} {c : Nat} (hs : Spec128 s c) (op : Operand) :
    op.bytes s.descriptor = 4096 := by
  rcases hs.dsc with h | h <;> rw [h] <;> cases op <;> rfl

/-- **The bytes of a QK MMA's A operand**: in the 16384-byte box of its descriptor. -/
theorem qk_a_byteLoc {s : OperandSpec} {c : Nat} (hD : s.descriptor = qkDsc)
    (hl : s.lowCta = c) (haT : s.aTmem = none) {base j : Nat}
    (hs : s.a = kDesc (base + 32 * j)) (hj : j < 4) (hb : base % 128 = 0) {index : Nat}
    (hi : index < 4096) :
    ∃ off, off < 16384 ∧ s.byteLoc .a index = some ⟨.shared, c, base + off⟩ := by
  obtain ⟨y, k, z, hy, hk, hz, rfl⟩ := index_split hi
  refine ⟨TensorSwizzle.offset .b128 base (128 * y + 2 * (16 * j + k) + z),
    TensorCopy.box_offset_lt (R := 128) (by omega) hy hz, ?_⟩
  have haddr := k_byteAddress (base := base) (c := 16 * j) (y := y) (k := k) (z := z) hb hz
  rw [show 2 * (16 * j) = 32 * j by ring] at haddr
  have hdiv : (32 * y + 2 * k + z) / (16 * 2) = y := by omega
  have hkdiv : (32 * y + 2 * k + z) / 2 % 16 = k := by omega
  have hbmod : (32 * y + 2 * k + z) % 2 = z := by omega
  have hv := qkDsc_valid
  unfold OperandSpec.byteLoc
  simp only [hD, qkDsc, Kind.k, Kind.width, Operand.extent, CtaGroup.size, hdiv, Operand.major,
    hkdiv, hbmod, hs, haT, hl] at hv ⊢
  simp [hv, hy, Nat.mod_eq_of_lt hy, haddr]

/-- **The bytes of a QK MMA's B operand**. -/
theorem qk_b_byteLoc {s : OperandSpec} {c : Nat} (hD : s.descriptor = qkDsc)
    (hl : s.lowCta = c) {base j : Nat}
    (hs : s.b = kDesc (base + 32 * j)) (hj : j < 4) (hb : base % 128 = 0) {index : Nat}
    (hi : index < 4096) :
    ∃ off, off < 16384 ∧ s.byteLoc .b index = some ⟨.shared, c, base + off⟩ := by
  obtain ⟨y, k, z, hy, hk, hz, rfl⟩ := index_split hi
  refine ⟨TensorSwizzle.offset .b128 base (128 * y + 2 * (16 * j + k) + z),
    TensorCopy.box_offset_lt (R := 128) (by omega) hy hz, ?_⟩
  have haddr := k_byteAddress (base := base) (c := 16 * j) (y := y) (k := k) (z := z) hb hz
  rw [show 2 * (16 * j) = 32 * j by ring] at haddr
  have hdiv : (32 * y + 2 * k + z) / (16 * 2) = y := by omega
  have hkdiv : (32 * y + 2 * k + z) / 2 % 16 = k := by omega
  have hbmod : (32 * y + 2 * k + z) % 2 = z := by omega
  have hv := qkDsc_valid
  unfold OperandSpec.byteLoc
  simp only [hD, qkDsc, Kind.k, Kind.width, Operand.extent, CtaGroup.size, hdiv, Operand.major,
    hkdiv, hbmod, hs, hl] at hv ⊢
  simp [hv, hy, Nat.mod_eq_of_lt hy, haddr]

/-- **The bytes of a PV MMA's B operand**: in the 32768 bytes of its V slot. -/
theorem pv_b_byteLoc {s : OperandSpec} {c : Nat} (hD : s.descriptor = pvDsc)
    (hl : s.lowCta = c) {base j : Nat}
    (hs : s.b = mnDesc (base + 2048 * j)) (hj : j < 8) (hb : base % 128 = 0) {index : Nat}
    (hi : index < 4096) :
    ∃ off, off < 32768 ∧ s.byteLoc .b index = some ⟨.shared, c, base + off⟩ := by
  obtain ⟨y', k, z, hy', hk, hz, rfl⟩ := index_split hi
  obtain ⟨r, y, hr, hy, rfl⟩ : ∃ r y, r < 2 ∧ y < 64 ∧ y' = 64 * r + y :=
    ⟨y' / 64, y' % 64, by omega, Nat.mod_lt _ (by decide), by omega⟩
  have hoff : TensorSwizzle.offset .b128 (base + 16384 * r) (128 * (16 * j + k) + 2 * y + z) <
      16384 := TensorCopy.box_offset_lt (R := 128) hy (by omega) hz
  refine ⟨16384 * r + TensorSwizzle.offset .b128 (base + 16384 * r)
    (128 * (16 * j + k) + 2 * y + z), by omega, ?_⟩
  have haddr := mn_byteAddress (base := base + 2048 * j) (r := r) (y := y) (k := k) (z := z)
    (by omega) hy hz
  have e1 := TensorSwizzle.offset_add_base .b128 (base + 2048 * j + 16384 * r)
    (128 * k + 2 * y + z) (by omega)
  have e2 := TensorSwizzle.offset_add_base .b128 (base + 16384 * r)
    (128 * (16 * j + k) + 2 * y + z) (by omega)
  have e3 : base + 2048 * j + 16384 * r + (128 * k + 2 * y + z) =
      base + 16384 * r + (128 * (16 * j + k) + 2 * y + z) := by ring
  rw [← e1, e3, e2] at haddr
  have hdiv : (32 * (64 * r + y) + 2 * k + z) / (16 * 2) = 64 * r + y := by omega
  have hkdiv : (32 * (64 * r + y) + 2 * k + z) / 2 % 16 = k := by omega
  have hbmod : (32 * (64 * r + y) + 2 * k + z) % 2 = z := by omega
  have hext : 64 * r + y < 128 := by omega
  have hv := pvDsc_valid
  unfold OperandSpec.byteLoc
  simp only [hD, pvDsc, Kind.k, Kind.width, Operand.extent, CtaGroup.size, hdiv, Operand.major,
    hkdiv, hbmod, hs, hl] at hv ⊢
  simp [hv, hext, Nat.mod_eq_of_lt hext, haddr]
  omega

end
end PTX.Kernels.TmlFa4Fwd.Proof.Tm

/-! ## From Lib/SmemCover.lean -/
namespace PTX.Kernels.TmlFa4Fwd.Proof.Tm
open PTX PTX.V5 TcMma

/-- A byte of a 16384-byte box, by the swizzle's inverse. -/
theorem box_split {base off : Nat} (ho : off < 16384) : ∃ y c z, y < 128 ∧ c < 64 ∧ z < 2 ∧
    TensorSwizzle.offset .b128 base (128 * y + 2 * c + z) = off := by
  have hr := TensorSwizzle.offset_row .b128 base off
  have hi := TensorSwizzle.offset_involutive .b128 base off
  refine ⟨TensorSwizzle.offset .b128 base off / 128,
    TensorSwizzle.offset .b128 base off % 128 / 2, TensorSwizzle.offset .b128 base off % 2,
    by omega, by omega, by omega, ?_⟩
  rw [show 128 * (TensorSwizzle.offset .b128 base off / 128) +
    2 * (TensorSwizzle.offset .b128 base off % 128 / 2) + TensorSwizzle.offset .b128 base off % 2 =
    TensorSwizzle.offset .b128 base off by omega]
  exact hi

/-- **A byte of a QK MMA's box** is a byte of the A operand, and of the B operand, of one of its
four steps. -/
theorem qk_cover {base off : Nat} (hb : base % 128 = 0) (ho : off < 16384) :
    ∃ j < 4, ∃ index < 4096, ∀ (s : OperandSpec) (c : Nat), s.descriptor = qkDsc →
      s.lowCta = c → s.aTmem = none →
      (s.a = kDesc (base + 32 * j) → s.byteLoc .a index = some ⟨.shared, c, base + off⟩) ∧
      (s.b = kDesc (base + 32 * j) → s.byteLoc .b index = some ⟨.shared, c, base + off⟩) := by
  obtain ⟨y, cc, z, hy, hc, hz, he⟩ := box_split (base := base) ho
  refine ⟨cc / 16, by omega, 32 * y + 2 * (cc % 16) + z, by omega, fun s c hD hl haT => ?_⟩
  have hk : cc % 16 < 16 := Nat.mod_lt _ (by decide)
  generalize hkd : cc % 16 = k at hk
  generalize hjd : cc / 16 = j
  have hcc : cc = 16 * j + k := by omega
  subst hcc
  have haddr := k_byteAddress (base := base) (c := 16 * j) (y := y) (k := k) (z := z) hb hz
  rw [show 2 * (16 * j) = 32 * j by ring, he] at haddr
  have hdiv : (32 * y + 2 * k + z) / (16 * 2) = y := by omega
  have hkdiv : (32 * y + 2 * k + z) / 2 % 16 = k := by omega
  have hbmod : (32 * y + 2 * k + z) % 2 = z := by omega
  have hv := qkDsc_valid
  constructor <;> intro hs <;> unfold OperandSpec.byteLoc <;>
  · simp only [hD, qkDsc, Kind.k, Kind.width, Operand.extent, CtaGroup.size, hdiv, Operand.major,
      hkdiv, hbmod, hs, haT, hl] at hv ⊢
    simp [hv, hy, Nat.mod_eq_of_lt hy, haddr]

/-- **A byte of a V slot** is a byte of the B operand of one of the eight steps of a PV block. -/
theorem pv_cover {base off : Nat} (hb : base % 128 = 0) (ho : off < 32768) :
    ∃ j < 8, ∃ index < 4096, ∀ (s : OperandSpec) (c : Nat), s.descriptor = pvDsc →
      s.lowCta = c → s.b = mnDesc (base + 2048 * j) →
      s.byteLoc .b index = some ⟨.shared, c, base + off⟩ := by
  obtain ⟨rr, hr, o, ho', rfl⟩ : ∃ rr < 2, ∃ o < 16384, off = 16384 * rr + o :=
    ⟨off / 16384, by omega, off % 16384, Nat.mod_lt _ (by decide), by omega⟩
  obtain ⟨row, y, z, hrow, hy, hz, he⟩ := box_split (base := base + 16384 * rr) ho'
  refine ⟨row / 16, by omega, 32 * (64 * rr + y) + 2 * (row % 16) + z, by omega,
    fun s c hD hl hs => ?_⟩
  have hk : row % 16 < 16 := Nat.mod_lt _ (by decide)
  generalize hkd : row % 16 = k at hk
  generalize hjd : row / 16 = j at hs
  have hrr : row = 16 * j + k := by omega
  subst hrr
  have haddr := mn_byteAddress (base := base + 2048 * j) (r := rr) (y := y) (k := k) (z := z)
    (by omega) hy hz
  have e1 := TensorSwizzle.offset_add_base .b128 (base + 2048 * j + 16384 * rr)
    (128 * k + 2 * y + z) (by omega)
  have e2 := TensorSwizzle.offset_add_base .b128 (base + 16384 * rr)
    (128 * (16 * j + k) + 2 * y + z) (by omega)
  have e3 : base + 2048 * j + 16384 * rr + (128 * k + 2 * y + z) =
      base + 16384 * rr + (128 * (16 * j + k) + 2 * y + z) := by ring
  rw [← e1, e3, e2, he] at haddr
  have hdiv : (32 * (64 * rr + y) + 2 * k + z) / (16 * 2) = 64 * rr + y := by omega
  have hkdiv : (32 * (64 * rr + y) + 2 * k + z) / 2 % 16 = k := by omega
  have hbmod : (32 * (64 * rr + y) + 2 * k + z) % 2 = z := by omega
  have hext : 64 * rr + y < 128 := by omega
  have hv := pvDsc_valid
  unfold OperandSpec.byteLoc
  simp only [hD, pvDsc, Kind.k, Kind.width, Operand.extent, CtaGroup.size, hdiv, Operand.major,
    hkdiv, hbmod, hs, hl] at hv ⊢
  simp [hv, hext, Nat.mod_eq_of_lt hext, haddr]
  omega

end PTX.Kernels.TmlFa4Fwd.Proof.Tm

/-! ## From Lib/MmaLayout.lean -/
namespace PTX.Kernels.TmlFa4Fwd.Proof.Mma
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain PTX.EventFrame

noncomputable section

private def tcMmaOp : Op → Bool
  | .tcMma _ => true
  | _ => false

private theorem fires_tcMma_op {A : List Assumption} {L : Launch} {g pc : Nat}
    {t : TState} {op : Op} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t op) e o) {dst : Nat}
    {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (hk : e.kind = .tc (.mma dst s acc mask)) : tcMmaOp op = true := by
  have h := hk ▸ fires_eventClass hf
  have hc : opEventClass op = .tcMma := by
    cases he : opEventClass op <;> simp_all [EventInClass]
  cases op <;> simp [opEventClass, tcMmaOp] at hc ⊢
  all_goals repeat' (split at hc <;> simp_all)

private def hasMmaGroup (l : Launch) (cta : Nat) (group : CtaGroup) : Tmpl → Prop
  | .tc (.mma _ s _ _) _ => s.descriptor.group = group ∧ s.MatchesLaunch l cta
  | _ => True

private theorem operandsGroup {l : Launch} {cta bits : Nat} {group : CtaGroup}
    {ws : Bool} {kind : MmaKind} {d : TcMma.Descriptor} {a b : TcShared.Descriptor}
    {s : TcMma.OperandSpec} (hd : TcMma.decode group ws kind bits = some d)
    (hs : TcMma.makeOperands l cta d a b = some s) :
    s.descriptor.group = group ∧ s.MatchesLaunch l cta := by
  have hCtas := TcMma.makeOperands_matches hs
  unfold TcMma.makeOperands at hs
  obtain ⟨ctas, _, rest⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨low, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨high, _, hspec⟩ := Option.bind_eq_some_iff.mp rest
  have h : s = ⟨d, a, b, low, high, none, {}⟩ := by simpa using hspec.symm
  exact ⟨h.symm ▸ TcMma.decode_group hd, hCtas⟩

private theorem ofExec_hasMmaGroup {l : Launch} {cta : Nat} {group : CtaGroup} {r : Exec Tmpl}
    (h : AllOk (hasMmaGroup l cta group) r) : hasMmaGroup l cta group (ofExec r) := by
  cases r with
  | error => trivial
  | ok _ => exact h

private theorem fires_hasMmaGroup {l : Launch} {cta pc dst : Nat}
    {s : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} {group : CtaGroup} {tmpl : Tmpl} {o : Option TState}
    (hf : Fires pc tmpl ⟨pc, .tc (.mma dst s acc mask)⟩ o)
    (hg : hasMmaGroup l cta group tmpl) :
    s.descriptor.group = group ∧ s.MatchesLaunch l cta := by
  cases tmpl <;> simp [Fires] at hf
  case tc k _ =>
    rcases hf with ⟨rfl, _⟩
    exact hg

private theorem mmaTmplGroup (l : Launch) (g : Nat) (t : TState) (m : TcMmaInstr) :
    hasMmaGroup l (g / l.block) m.group (mmaTmpl l g t m) := by
  unfold mmaTmpl
  split
  · simp only [mmaSmemTmpl]
    apply ofExec_hasMmaGroup
    repeat' first | trivial | (apply allOk_bind; intro) | (apply allOk_ite) | split
    rename_i hspec
    have hGroup := operandsGroup (by assumption) hspec
    exact hGroup
  · simp only [mmaTmemTmpl]
    apply ofExec_hasMmaGroup
    repeat' first | trivial | (apply allOk_bind; intro) | (apply allOk_ite) | split
    rename_i hspec
    have hGroup := operandsGroup (by assumption) hspec
    exact hGroup
  · trivial

private def singleMmaOp : Op → Bool
  | .tcMma op => op.group == .one
  | _ => true

private theorem singleMmaCode : kernel.code.all (fun i => singleMmaOp i.op) = true := by
  decide +kernel

/-- All actual MMA operand descriptors have the CTA-group qualifier of the frozen instructions. -/
theorem actualMmaOwnership {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}
    (hX : Consistent l kernel A m X) {i : EvId} {dst : Nat} {s : TcMma.OperandSpec}
    {acc : Bool} {mask : List Nat} (hi : X.MmaIssue i dst s acc mask) :
    s.descriptor.group = .one ∧ s.MatchesLaunch l (i.1 / l.block) := by
  obtain ⟨pc, he⟩ := hi
  rcases Core.get_source hX he with ⟨_, hBad⟩ | ⟨t, ins, _, _, hc, hf⟩
  · cases hBad
  have hOp := fires_tcMma_op hf rfl
  have hSingle := List.all_eq_true.mp singleMmaCode ins (List.mem_of_getElem? hc)
  cases hInstr : ins.op <;> simp only [hInstr, tcMmaOp, Bool.false_eq_true] at hOp
  rename_i op
  have hGroup : op.group = .one := by simpa [hInstr, singleMmaOp] using hSingle
  rw [hInstr] at hf
  change Fires pc (mmaTmpl l i.1 t op) ⟨pc, .tc (.mma dst s acc mask)⟩ _ at hf
  obtain ⟨hD, hCtas⟩ := fires_hasMmaGroup hf (mmaTmplGroup l i.1 t op)
  exact ⟨hD.trans hGroup, hCtas⟩

/-- Every MMA uses the frozen single-CTA group. -/
theorem actualMmaGroup {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}
    (hX : Consistent l kernel A m X) {i : EvId} {dst : Nat} {s : TcMma.OperandSpec}
    {acc : Bool} {mask : List Nat} (hi : X.MmaIssue i dst s acc mask) :
    s.descriptor.group = .one :=
  (actualMmaOwnership hX hi).1

/-- The actual issue layouts are injective independently of operand or commit completion. -/
theorem actualMmaLayoutInjective {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}
    (hX : Consistent l kernel A m X) : TcMma.LayoutInjective X := by
  intro i dst s acc mask hi row col row' col' cell h h'
  exact TcMma.writeCell_one_injective (actualMmaGroup hX hi) h h'

end
end PTX.Kernels.TmlFa4Fwd.Proof.Mma

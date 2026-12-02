-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Iface.Contract
public import Assumption.IdealReal
public import Kernels.TmlFa4Fwd.Proof.Protocol.TmemOrder
public import Kernels.TmlFa4Fwd.Proof.Protocol.RingsLoadLife
public import Kernels.TmlFa4Fwd.Proof.Protocol.Staging
import Lemmas.Protocol.CpAsync
import Lemmas.Hw.Async.ReadReuse
import Lemmas.Hw.Tensor.TensorReadSources
import Lemmas.Hw.Tcgen05.MmaOperandObservations
import Lemmas.Hw.Async.ReadSources
import Lemmas.Hw.Tcgen05.TcMmaF16Pair

public section

/-! # The shared operand elements of the MMAs

A stage of Q, a K block and a V block have 128 rows of 128 columns. The operand elements of the
MMAs are elements of these blocks: element `(row, c)` of A of QK step `j` is element
`(row, 16 j + c)` of the Q stage, element `(col, c)` of its B is element `(col, 16 j + c)` of the
K block of its tile, and element `(col, c)` of B of PV step `j` is element `(16 j + c, col)` of
the V block of its tile. The blocks of a CTA (`Inputs`) are what its copies loaded; at the
tile's valid rows and in-range keys they are the specification's (`InputsAre`).

`OperandVals` is the interface the value chain (`Values/Score.lean`, `Values/Pv.lean`) uses. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Values
open PTX TcMma
open PTX.Kernels.TmlFa4Fwd.Proof.Iface

noncomputable section

/-- **The blocks a CTA's loader warps load**: `q st row d` (Q stage `st`), `k u col d` (the K
block of tile round `u`) and `v u key d` (the V block of tile round `u`). -/
structure Inputs where
  q : Nat → Nat → Nat → ℝ
  k : Nat → Nat → Nat → ℝ
  v : Nat → Nat → Nat → ℝ

/-- **The loaded blocks are the tile's inputs**, at the tile's valid rows and the request's
keys. -/
structure InputsAre (p : Params) (t : Tile) (I : Inputs) : Prop where
  q : ∀ st < 2, ∀ ρ < 128, t.Valid p st ρ → ∀ d < 128,
    I.q st ρ d = p.q (p.qOffset t.batch + t.rowOf st ρ) t.head d
  k : ∀ u < t.n, ∀ k < 128, t.key u k < p.kLength t.batch → ∀ d < 128,
    I.k u k d = p.k (p.page t.batch (t.key u k / 16)) (t.head / 6) (t.key u k % 16) d
  v : ∀ u < t.n, ∀ k < 128, t.key u k < p.kLength t.batch → ∀ d < 128,
    I.v u k d = p.v (p.page t.batch (t.key u k / 16)) (t.head / 6) (t.key u k % 16) d

/-- **The operand elements of the completed MMAs are the CTA's blocks.** -/
structure OperandVals (L : Launch) (X : Execution) (I : Nat → Inputs) : Prop where
  qk_a : ∀ {g k st u : Nat} {j : Fin 8} {d : Nat} {s : OperandSpec} {acc : Bool}
    {mask : List Nat} {ops : AsyncCopy.MmaOperands} {row c : Nat}, st < 2 →
    Tm.Qk L X g k st u j → X.MmaIssue (g, k) d s acc mask → X.async.mmaDone (g, k) = true →
    X.async.mmaOperands (g, k) = some ops → row < 128 → c < 16 →
    Assumption.idealMmaElement (.f16 .bf16 .f32) .a ops.a row c =
      .ok ((I (cta L g)).q st row (16 * j.val + c))
  qk_b : ∀ {g k st u : Nat} {j : Fin 8} {d : Nat} {s : OperandSpec} {acc : Bool}
    {mask : List Nat} {ops : AsyncCopy.MmaOperands} {col c : Nat}, st < 2 →
    Tm.Qk L X g k st u j → X.MmaIssue (g, k) d s acc mask → X.async.mmaDone (g, k) = true →
    X.async.mmaOperands (g, k) = some ops → col < 128 → c < 16 →
    Assumption.idealMmaElement (.f16 .bf16 .f32) .b ops.b col c =
      .ok ((I (cta L g)).k u col (16 * j.val + c))
  pv_b : ∀ {g k st u : Nat} {j : Fin 8} {d : Nat} {s : OperandSpec} {acc : Bool}
    {mask : List Nat} {ops : AsyncCopy.MmaOperands} {col c : Nat}, st < 2 →
    Tm.Pv L X g k st u j → X.MmaIssue (g, k) d s acc mask → X.async.mmaDone (g, k) = true →
    X.async.mmaOperands (g, k) = some ops → col < 128 → c < 16 →
    Assumption.idealMmaElement (.f16 .bf16 .f32) .b ops.b col c =
      .ok ((I (cta L g)).v u (16 * j.val + c) col)

/-! ## The shared locations of the operand elements -/

/-- Byte `z` of element `(r, d)` of Q stage `st` of CTA `c`: two 16384-byte boxes of 64 columns,
128-byte rows, with the 128-byte swizzle (as `kvSlotLoc`). -/
@[expose] def qElemLoc (L : Launch) (c st r d z : Nat) : Loc :=
  ⟨.shared, c, L.sharedBase + 3072 + 32768 * st + 16384 * (d / 64) + 128 * r +
    16 * (d % 64 / 8 ^^^ r % 8) + 2 * (d % 8) + z⟩

/-- Element `d` of row `r` of Q stage `st` of the tile: the input, zero past the packed rows
(the Q map's zero fill). -/
@[expose] def qIn (p : Params) (t : Tile) (st r d : Nat) : ℝ :=
  if p.qOffset t.batch + t.row + 128 * st + r < p.totalQ then
    p.q (p.qOffset t.batch + t.row + 128 * st + r) t.head d else 0

private theorem xor_lt8 : ∀ a < 8, ∀ b < 8, a ^^^ b < 8 := by decide

private theorem xor_cancel8 : ∀ a < 8, ∀ b < 8, ∀ c < 8, a ^^^ c = b ^^^ c → a = b := by decide

private theorem chunk_xor : ∀ c < 8, ∀ r < 8,
    (BitVec.ofNat 3 c ^^^ BitVec.ofNat 3 r : BitVec 3).toNat = c ^^^ r := by decide

/-- The 128-byte swizzle of a row at a 1024-aligned base. -/
theorem swz {base row w : Nat} (hb : base % 1024 = 0) (hw : w < 128) :
    TensorSwizzle.offset .b128 base (128 * row + w) =
      128 * row + 16 * (w / 16 ^^^ row % 8) + w % 16 := by
  have e1 : (128 * row + w) / 128 = row := by omega
  have e2 : (128 * row + w) % 16 = w % 16 := by omega
  have e3 : BitVec.ofNat 3 ((128 * row + w) / 16) = BitVec.ofNat 3 (w / 16) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  have e4 : TensorSwizzle.mask .b128 base row = BitVec.ofNat 3 (row % 8) := by
    unfold TensorSwizzle.mask TensorSwizzle.sectors
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  unfold TensorSwizzle.offset TensorSwizzle.chunk
  rw [e1, e2, e3, e4, chunk_xor _ (by omega) _ (by omega)]

/-- **A byte of A of a QK MMA**: of the Q stage's element `(row, 16 j + k)`. -/
theorem qk_a_loc (hsb : L.sharedBase % 1024 = 0) {st n c : Nat} {j : Fin 8} {row k z : Nat}
    (hrow : row < 128) (hk : k < 16) (hz : z < 2) :
    (⟨Tm.qkDsc, Tm.qkA L st j, Tm.qkB L n j, c, c, none, {}⟩ : OperandSpec).byteLoc .a
      (2 * (row * 16 + k) + z) = some (qElemLoc L c st row (16 * j.val + k) z) := by
  have hj := j.isLt
  have haddr := Tm.k_byteAddress (base := L.sharedBase + 3072 + 32768 * st + 16384 * (j.val / 4))
    (c := 16 * (j.val % 4)) (y := row) (k := k) (z := z) (by omega) hz
  have hA : Tm.qkA L st j = Tm.kDesc (L.sharedBase + 3072 + 32768 * st + 16384 * (j.val / 4) +
      2 * (16 * (j.val % 4))) := by
    unfold Tm.qkA
    congr 1
    omega
  have hdiv : (2 * (row * 16 + k) + z) / (16 * 2) = row := by omega
  have hkdiv : (2 * (row * 16 + k) + z) / 2 % 16 = k := by omega
  have hbmod : (2 * (row * 16 + k) + z) % 2 = z := by omega
  have hv := Tm.qkDsc_valid
  unfold OperandSpec.byteLoc
  simp only [Tm.qkDsc, Kind.k, Kind.width, Operand.extent, CtaGroup.size, hdiv, Operand.major,
    hkdiv, hbmod, hA] at hv ⊢
  simp [hv, hrow, Nat.mod_eq_of_lt hrow, haddr]
  rw [Nat.add_assoc (128 * row), swz (by omega) (by omega)]
  have e1 : (2 * (16 * (j.val % 4) + k) + z) / 16 = (16 * j.val + k) % 64 / 8 := by omega
  rw [e1]
  unfold qElemLoc
  congr 1
  omega

/-- **A byte of B of a QK MMA**: of element `(col, 16 j + k)` of the K slot. -/
theorem qk_b_loc (hsb : L.sharedBase % 1024 = 0) {st n c : Nat} {j : Fin 8} {col k z : Nat}
    (hcol : col < 128) (hk : k < 16) (hz : z < 2) :
    (⟨Tm.qkDsc, Tm.qkA L st j, Tm.qkB L (n % 3) j, c, c, none, {}⟩ : OperandSpec).byteLoc .b
      (2 * (col * 16 + k) + z) = some ((kvSlotLoc L c n col (16 * j.val + k)).at z) := by
  have hj := j.isLt
  have haddr := Tm.k_byteAddress
    (base := L.sharedBase + 68608 + 32768 * (n % 3) + 16384 * (j.val / 4))
    (c := 16 * (j.val % 4)) (y := col) (k := k) (z := z) (by omega) hz
  have hB : Tm.qkB L (n % 3) j = Tm.kDesc (L.sharedBase + 68608 + 32768 * (n % 3) +
      16384 * (j.val / 4) + 2 * (16 * (j.val % 4))) := by
    unfold Tm.qkB
    congr 1
    omega
  have hdiv : (2 * (col * 16 + k) + z) / (16 * 2) = col := by omega
  have hkdiv : (2 * (col * 16 + k) + z) / 2 % 16 = k := by omega
  have hbmod : (2 * (col * 16 + k) + z) % 2 = z := by omega
  have hv := Tm.qkDsc_valid
  unfold OperandSpec.byteLoc
  simp only [Tm.qkDsc, Kind.k, Kind.width, Operand.extent, CtaGroup.size, hdiv, Operand.major,
    hkdiv, hbmod, hB] at hv ⊢
  simp [hv, hcol, Nat.mod_eq_of_lt hcol, haddr]
  rw [Nat.add_assoc (128 * col), swz (by omega) (by omega)]
  have e1 : (2 * (16 * (j.val % 4) + k) + z) / 16 = (16 * j.val + k) % 64 / 8 := by omega
  rw [e1]
  unfold kvSlotLoc Loc.at Sh.base
  simp only [Loc.mk.injEq, true_and]
  omega

/-- **A byte of B of a PV MMA**: of element `(16 j + k, col)` of the V slot. -/
theorem pv_b_loc (hsb : L.sharedBase % 1024 = 0) {n c a : Nat} {j : Fin 8} {col k z : Nat}
    (hcol : col < 128) (hk : k < 16) (hz : z < 2) :
    (⟨Tm.pvDsc, Tm.pvB L (n % 3) j, Tm.pvB L (n % 3) j, c, c, some a, {}⟩ :
      OperandSpec).byteLoc .b (2 * (col * 16 + k) + z) =
        some ((kvSlotLoc L c n (16 * j.val + k) col).at z) := by
  have hj := j.isLt
  obtain ⟨r, y, hr, hy, rfl⟩ : ∃ r y, r < 2 ∧ y < 64 ∧ col = 64 * r + y :=
    ⟨col / 64, col % 64, by omega, Nat.mod_lt _ (by decide), by omega⟩
  obtain ⟨base, hbase⟩ : ∃ base, base = L.sharedBase + 68608 + 32768 * (n % 3) := ⟨_, rfl⟩
  have hb : base % 1024 = 0 := by omega
  have haddr := Tm.mn_byteAddress (base := base + 2048 * j.val) (r := r) (y := y) (k := k)
    (z := z) (by omega) hy hz
  have e1 := TensorSwizzle.offset_add_base .b128 (base + 2048 * j.val + 16384 * r)
    (128 * k + 2 * y + z) (by omega)
  have e2 := TensorSwizzle.offset_add_base .b128 (base + 16384 * r)
    (128 * (16 * j.val + k) + 2 * y + z) (by omega)
  have e3 : base + 2048 * j.val + 16384 * r + (128 * k + 2 * y + z) =
      base + 16384 * r + (128 * (16 * j.val + k) + 2 * y + z) := by ring
  rw [← e1, e3, e2] at haddr
  have hdiv : (2 * ((64 * r + y) * 16 + k) + z) / (16 * 2) = 64 * r + y := by omega
  have hkdiv : (2 * ((64 * r + y) * 16 + k) + z) / 2 % 16 = k := by omega
  have hbmod : (2 * ((64 * r + y) * 16 + k) + z) % 2 = z := by omega
  have hext : 64 * r + y < 128 := by omega
  have hv := Tm.pvDsc_valid
  unfold OperandSpec.byteLoc
  simp only [Tm.pvDsc, Kind.k, Kind.width, Operand.extent, CtaGroup.size, hdiv, Operand.major,
    hkdiv, hbmod, Tm.pvB, ← hbase] at hv ⊢
  simp [hv, hext, Nat.mod_eq_of_lt hext, haddr]
  rw [Nat.add_assoc (128 * (16 * j.val + k)), swz (by omega) (by omega)]
  have f1 : (2 * y + z) / 16 = (64 * r + y) % 64 / 8 := by omega
  rw [f1]
  unfold kvSlotLoc Loc.at Sh.base
  simp only [Loc.mk.injEq, true_and]
  omega

theorem kvSlotLoc_mod (L : Launch) (c n r d : Nat) :
    kvSlotLoc L c (n % 3) r d = kvSlotLoc L c n r d := by
  unfold kvSlotLoc Sh.base
  simp only [Nat.mod_mod]

/-- **A 16-byte copy of a slot chunk** covering byte `z` of element `(r, d)` is the element's
chunk: it starts at element `(r, 8 ⌊d / 8⌋)` and covers both bytes of the element. -/
theorem slot_cover {c n r d r' d' z : Nat} {a : Acc} (hr : r < 128) (hz : z < 2)
    (hr' : r' < 128) (h8 : d' % 8 = 0) (hsz : a.size = 16)
    (hl : a.loc = kvSlotLoc L c n r' d') (hc : a.Covers ((kvSlotLoc L c n r d).at z)) :
    r' = r ∧ d' = 8 * (d / 8) ∧ ∀ z' < 2, a.Covers ((kvSlotLoc L c n r d).at z') ∧
      ((kvSlotLoc L c n r d).at z').addr - a.loc.addr = 2 * (d % 8) + z' := by
  have hX := xor_lt8 (d % 64 / 8) (by omega) (r % 8) (by omega)
  have hX' := xor_lt8 (d' % 64 / 8) (by omega) (r' % 8) (by omega)
  obtain ⟨-, -, c3, c4⟩ := hc
  rw [hl] at c3 c4
  rw [hsz] at c4
  simp only [kvSlotLoc, Loc.at] at c3 c4
  have e1 : r' = r ∧ d' / 64 = d / 64 ∧
      (d' % 64 / 8 ^^^ r' % 8) = (d % 64 / 8 ^^^ r % 8) := by
    generalize (d' % 64 / 8 ^^^ r' % 8) = X' at hX' c3 c4
    generalize (d % 64 / 8 ^^^ r % 8) = X at hX c3 c4
    omega
  obtain ⟨rfl, e2, e3⟩ := e1
  have e4 := xor_cancel8 _ (by omega) _ (by omega) _ (by omega) e3
  have hd8 : d' = 8 * (d / 8) := by omega
  refine ⟨rfl, hd8, fun z' hz' => ⟨?_, ?_⟩⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hl] <;> simp only [kvSlotLoc, Loc.at, hsz, e4] <;> omega
  · rw [hl]
    simp only [kvSlotLoc, Loc.at, e4]
    omega

/-- **What the value chain takes from the load rings and the loader warps** (change requests
`WP9-A*`, `/tmp/tml_v5_iface_cr.md`):

* `q_rd`: the A byte of a completed QK MMA of stage `st` at element `(r, dd)` of the stage is
  that byte of the tile's Q element (`qIn`: the TMA's zero fill past the packed rows);
* `kv_rd`: the B byte of a completed MMA reading ring use `n` (`2 u` for QK, `2 u + 1` for PV) is
  the byte a loader copy of packet `n` of the CTA wrote there;
The other facts are interface fields: `TileFacts.mma_tile`, `LdValues.kv_any`,
`LdFacts.kv_unique`. -/
structure OperandExtra (p : Params) (L : Launch) (X : Execution) (T : TileMap) : Prop where
  q_rd : ∀ {g k st u : Nat} {j : Fin 8} {d : Nat} {s : OperandSpec} {acc : Bool}
    {mask : List Nat} {ops : AsyncCopy.MmaOperands} {idx r dd z : Nat} {t : Tile}, st < 2 →
    Tm.Qk L X g k st u j → X.MmaIssue (g, k) d s acc mask → X.async.mmaDone (g, k) = true →
    X.async.mmaOperands (g, k) = some ops → r < 128 → dd < 128 → z < 2 →
    s.byteLoc .a idx = some (qElemLoc L (cta L g) st r dd z) → T (cta L g) = some t →
    ops.a[idx]? = some (some ((Value.float .bf16 (qIn p t st r dd)).byteAt z))
  kv_rd : ∀ {g k d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat}
    {ops : AsyncCopy.MmaOperands} {idx n : Nat} {l : Loc}, X.MmaIssue (g, k) d s acc mask →
    X.async.mmaDone (g, k) = true → X.async.mmaOperands (g, k) = some ops →
    s.byteLoc .b idx = some l →
    (∃ st u, ∃ j : Fin 8, (Tm.Qk L X g k st u j ∧ n = 2 * u) ∨
      (Tm.Pv L X g k st u j ∧ n = 2 * u + 1)) →
    ∃ y jc pc sp bs, y < L.threads ∧ IsLd L y ∧ cta L y = cta L g ∧
      At X y jc ⟨pc, .copy sp⟩ ∧ kvPackets L X y jc = n ∧ sp.dst.Covers l ∧
      (X.async.copies (y, jc)).writeBytes = some bs ∧ ops.b[idx]? = some (wbyte sp.dst bs l)

/-- The two zero bytes are zero. -/
theorem rebuild_zero : (rebuild 1 [some AsyncCopy.zeroByte, some AsyncCopy.zeroByte] >>=
    valFloat .bf16) = .ok (0 : ℝ) := by
  have h : rebuild 1 [some AsyncCopy.zeroByte, some AsyncCopy.zeroByte] = .ok (.bits 16 0) := by
    simp [rebuild, rebuild.halves, AsyncCopy.zeroByte, Value.byteAt, Value.bytes, Value.toBytes,
      rebuildBits, intByte]
    rfl
  have hd : FloatFmt.bf16.decode 0 = some 0 := by decide +kernel
  rw [h]
  change bitsAsFloat .bf16 (.bits 16 0) = _
  rw [bitsAsFloat_eq (fun f => by simp)]
  simp [Value.bitPattern, Value.bytes, FloatFmt.bytes, hd]
  rfl

variable {p : Params} {m : Mem0} {T : TileMap} {D : Nat → RowData}

/-- Two bytes of the launch's value at a source. -/
private theorem initial_at {src : Acc} {v : Value} {n : Nat} {l : Loc} (hv : HasValue m l v)
    (hb : v.bytes = 2) (hn : n + 1 < src.size) (hl : src.loc.at n = l) {z : Nat} (hz : z < 2) :
    (initialBytes m X src)[n + z]? = some (v.byteAt z) := by
  have hlz : src.loc.at (n + z) = l.at z := by rw [← hl]; simp [Loc.at, Nat.add_assoc]
  simp only [initialBytes, List.getElem?_map]
  rw [List.getElem?_range (by omega), Option.map_some, hlz, hv z (by omega)]
  rfl

/-- The element of a cache row a copy reads. -/
private theorem src_at {lay : CacheLayout} {page h r d e : Nat} :
    (lay.loc page h r d).at (2 * e) = lay.loc page h r (d + e) := by
  simp only [CacheLayout.loc, globalLoc, Loc.at, Loc.mk.injEq, true_and]
  omega

/-- **Element `(r, d)` of ring use `n` of CTA `c` is `x`**: a loader copy of packet `n` wrote its
two bytes, which rebuild to `x`. -/
@[expose] def KvCopied (L : Launch) (X : Execution) (c n r d : Nat) (x : ℝ) : Prop :=
  ∃ y jc pc sp bs, y < L.threads ∧ IsLd L y ∧ cta L y = c ∧ At X y jc ⟨pc, .copy sp⟩ ∧
    kvPackets L X y jc = n ∧ sp.dst.Covers ((kvSlotLoc L c n r d).at 0) ∧
    (X.async.copies (y, jc)).writeBytes = some bs ∧
    (rebuild 1 [wbyte sp.dst bs ((kvSlotLoc L c n r d).at 0),
      wbyte sp.dst bs ((kvSlotLoc L c n r d).at 1)] >>= valFloat .bf16) = .ok x

open Classical in
/-- The element a copy wrote, `x` without one. -/
@[expose] def kvEl (L : Launch) (X : Execution) (c n r d : Nat) (x : ℝ) : ℝ :=
  if h : ∃ x, KvCopied L X c n r d x then h.choose else x

/-- The tile's K (`v = false`) or V element `d` of column `r` of round `u`. -/
@[expose] def kvSpec (p : Params) (t : Tile) (v : Bool) (u r d : Nat) : ℝ :=
  (if v then p.v else p.k) (p.page t.batch (t.key u r / 16)) (t.head / 6) (t.key u r % 16) d

/-- **The blocks of a CTA**: the tile's Q (with the zero fill), and the K/V elements its copies
wrote, the tile's where none did. -/
@[expose] def blocks (p : Params) (L : Launch) (X : Execution) (T : TileMap) (c : Nat) :
    Inputs where
  q st r d := ((T c).map fun t => qIn p t st r d).getD 0
  k u r d := kvEl L X c (2 * u) r d (((T c).map fun t => kvSpec p t false u r d).getD 0)
  v u r d := kvEl L X c (2 * u + 1) r d (((T c).map fun t => kvSpec p t true u r d).getD 0)

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (ha : AsyncFacts L m X)
  (hT : TileCover p L T) (hvl : LdValues p L X T)
  (hvt : TileFacts L X T) (htf : ThreadFacts L X)
  (hx : OperandExtra p L X T)
include hp hX ha hT hvl hvt htf hx

omit htf hx hvt in
/-- **The element a loader copy of packet `n` writes**: two bytes that rebuild to a number, the
cache's K (`n` even) or V (`n` odd) element when the key is in range. -/
theorem kv_bytes {y jc pc c n r d : Nat} {sp : AsyncCopy.Spec} {bs : List Byte} {t : Tile}
    (hy : y < L.threads) (hld : IsLd L y) (hyc : cta L y = c) (he : At X y jc ⟨pc, .copy sp⟩)
    (hn : kvPackets L X y jc = n) (hcov : sp.dst.Covers ((kvSlotLoc L c n r d).at 0))
    (hbs : (X.async.copies (y, jc)).writeBytes = some bs) (hr : r < 128) (hd : d < 128)
    (hTc : T c = some t) :
    sp.dst.Covers ((kvSlotLoc L c n r d).at 1) ∧
    ∃ x : ℝ, (rebuild 1 [wbyte sp.dst bs ((kvSlotLoc L c n r d).at 0),
        wbyte sp.dst bs ((kvSlotLoc L c n r d).at 1)] >>= valFloat .bf16) = .ok x ∧
      (t.key (n / 2) r < p.kLength t.batch →
        x = (if n % 2 = 0 then p.k else p.v) (p.page t.batch (t.key (n / 2) r / 16))
          (t.head / 6) (t.key (n / 2) r % 16) d) := by
  subst hyc
  obtain ⟨-, r', d', hr', hd', h8, hdsz, hdl, hsrc⟩ := hvl.kv_src hy hld he rfl t hTc
  rw [hn, kvSlotLoc_mod] at hdl
  rw [hn] at hsrc
  obtain ⟨hrr, rfl, hcz⟩ := slot_cover hr (by decide) hr' h8 hdsz hdl hcov
  rw [hrr] at hsrc hdl
  have hi : X.Copy (y, jc) sp := ⟨pc, he⟩
  obtain ⟨-, hw, hdn, -, -, hal, hnw⟩ := ha.cp _ _ hi
  have hb := AsyncCopy.whole_copy_write_initial hX hi hw hdn hbs hal hnw
  rw [hdsz] at hb
  have hwb : ∀ z < 2, wbyte sp.dst bs ((kvSlotLoc L (cta L y) n r d).at z) =
      bs[2 * (d % 8) + z]? := fun z hz => by
    unfold wbyte
    rw [(hcz z hz).2]
  refine ⟨(hcz 1 (by decide)).1, ?_⟩
  rw [hwb 0 (by decide), hwb 1 (by decide)]
  -- the value of a copy of 16 bytes of a cache row
  have hrow : ∀ {lay : CacheLayout} {page h r'' d'' : Nat} {x : ℝ}, sp.src.size = 16 →
      sp.src.loc = lay.loc page h r'' d'' →
      HasValue m ((lay.loc page h r'' (d'' + d % 8))) (.float .bf16 x) →
      (rebuild 1 [bs[2 * (d % 8) + 0]?, bs[2 * (d % 8) + 1]?] >>= valFloat .bf16) = .ok x := by
    intro lay page h r'' d'' x hz hl hval
    rw [hz] at hb
    simp only [Nat.sub_self, List.replicate_zero, List.append_nil] at hb
    have hl' : sp.src.loc.at (2 * (d % 8)) = lay.loc page h r'' (d'' + d % 8) := by
      rw [hl]
      exact src_at
    have h0 := initial_at (X := X) (n := 2 * (d % 8)) hval rfl (by omega) hl' (z := 0) (by decide)
    have h1 := initial_at (X := X) (n := 2 * (d % 8)) hval rfl (by omega) hl' (z := 1) (by decide)
    rw [hb, h0, h1]
    exact rebuild_number (.inr rfl) x
  obtain ⟨hbt, hht, -, -⟩ := (hT.ok _ _ hTc).2
  by_cases hkey : t.key (n / 2) r < p.kLength t.batch
  · obtain ⟨hsz, hsl⟩ := hsrc hkey
    obtain ⟨-, hpg⟩ := hp.pageTable t.batch hbt
    have hpage := (hpg (t.key (n / 2) r / 16) (by omega)).1
    have hhd : t.head / 6 < p.kvHeads := by unfold Params.heads at hht; omega
    obtain ⟨hk, hvv⟩ := hp.kvBytes _ hpage _ hhd _ (Nat.mod_lt _ (by decide)) d hd
    have hdd : 8 * (d / 8) + d % 8 = d := by omega
    refine ⟨_, ?_, fun _ => rfl⟩
    by_cases hpar : n % 2 = 0
    · simp only [hpar, ite_true] at hsl ⊢
      exact hrow hsz hsl (by rw [hdd]; exact hk)
    · simp only [hpar, ite_false] at hsl ⊢
      exact hrow hsz hsl (by rw [hdd]; exact hvv)
  · rcases hvl.kv_any hy hld he with hz |
      ⟨hsz, lay, page, h, r'', d'', hlay, hpg, hh, hr'', hd'', h8', hsl⟩
    · refine ⟨0, ?_, fun h' => absurd h' hkey⟩
      rw [hz] at hb
      have hz0 : ∀ i < 16, bs[i]? = some AsyncCopy.zeroByte := fun i hi => by
        rw [hb]
        simp only [initialBytes, hz, List.range_zero, List.map_nil, List.nil_append,
          Nat.sub_zero]
        rw [List.getElem?_replicate]
        simp [hi]
      rw [hz0 _ (by omega), hz0 _ (by omega)]
      exact rebuild_zero
    · have hlt : d'' + d % 8 < 128 := by omega
      obtain ⟨hk, hvv⟩ := hp.kvBytes page hpg h hh r'' hr'' _ hlt
      rcases hlay with rfl | rfl
      · exact ⟨_, hrow hsz hsl hk, fun h' => absurd h' hkey⟩
      · exact ⟨_, hrow hsz hsl hvv, fun h' => absurd h' hkey⟩

omit hp hX ha hT hvl hvt hx in
/-- **An element of a packet is one number.** -/
theorem kvCopied_unique {c n r d : Nat} {x x' : ℝ} (h : KvCopied L X c n r d x)
    (h' : KvCopied L X c n r d x') : x = x' := by
  obtain ⟨y, jc, pc, sp, bs, hy, hld, hyc, he, hn, hcov, hbs, hdec⟩ := h
  obtain ⟨y', jc', pc', sp', bs', hy', hld', hyc', he', hn', hcov', hbs', hdec'⟩ := h'
  have hyy := htf.ld.kv_unique hy hy' hld hld' (hyc.trans hyc'.symm) he he' (hn.trans hn'.symm)
    hcov hcov'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hyy
  obtain rfl : sp = sp' := Execution.Copy.unique ⟨pc, he⟩ ⟨pc', he'⟩
  rw [hbs] at hbs'
  obtain rfl := Option.some.inj hbs'
  rw [hdec] at hdec'
  exact Except.ok.inj hdec'

omit hp hX ha hT hvl hvt hx in
theorem kvEl_eq {c n r d : Nat} {x y : ℝ} (h : KvCopied L X c n r d x) :
    kvEl L X c n r d y = x := by
  have hh : ∃ x, KvCopied L X c n r d x := ⟨x, h⟩
  unfold kvEl
  rw [dite_eq_left hh]
  exact kvCopied_unique htf hh.choose_spec h

/-- **A B element of a completed MMA reading ring use `n`** is the element its copies wrote. -/
theorem kv_elem {g k d0 : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat}
    {ops : AsyncCopy.MmaOperands} {n r dd col kk : Nat} (hi : X.MmaIssue (g, k) d0 s acc mask)
    (hd : X.async.mmaDone (g, k) = true) (hops : X.async.mmaOperands (g, k) = some ops)
    (hrw : ∃ st u, ∃ j : Fin 8, (Tm.Qk L X g k st u j ∧ n = 2 * u) ∨
      (Tm.Pv L X g k st u j ∧ n = 2 * u + 1)) (hr : r < 128) (hdd : dd < 128)
    (hb : ∀ z < 2, s.byteLoc .b (2 * (col * 16 + kk) + z) =
      some ((kvSlotLoc L (cta L g) n r dd).at z)) (y : ℝ) :
    Assumption.idealMmaElement (.f16 .bf16 .f32) .b ops.b col kk =
      .ok (kvEl L X (cta L g) n r dd y) := by
  obtain ⟨t, hTc⟩ := hvt.mma_tile hi
  obtain ⟨y0, jc0, pc0, sp0, bs0, hy0, hld0, hyc0, he0, hn0, hc0, hbs0, hb0⟩ :=
    hx.kv_rd hi hd hops (hb 0 (by decide)) hrw
  obtain ⟨y1, jc1, pc1, sp1, bs1, hy1, hld1, hyc1, he1, hn1, hc1, hbs1, hb1⟩ :=
    hx.kv_rd hi hd hops (hb 1 (by decide)) hrw
  obtain ⟨hc01, x, hdec, -⟩ :=
    kv_bytes hp hX ha hT hvl hy0 hld0 hyc0 he0 hn0 hc0 hbs0 hr hdd
    (by rw [← hTc])
  rw [kvEl_eq htf ⟨y0, jc0, pc0, sp0, bs0, hy0, hld0, hyc0, he0, hn0, hc0, hbs0, hdec⟩]
  have hyy := htf.ld.kv_unique hy1 hy0 hld1 hld0 (hyc1.trans hyc0.symm) he1 he0
    (hn1.trans hn0.symm) hc1 hc01
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hyy
  obtain rfl : sp1 = sp0 := Execution.Copy.unique ⟨pc1, he1⟩ ⟨pc0, he0⟩
  rw [hbs0] at hbs1
  obtain rfl := Option.some.inj hbs1
  exact element_of_pair hb0 hb1 hdec

/-- **The operand elements of the completed MMAs are the CTA's blocks.** -/
theorem operandVals_blocks : OperandVals L X (blocks p L X T) where
  qk_a {g k st u j d s acc mask ops row c} hst hq hi hd hops hrow hc := by
    obtain ⟨t, hTc⟩ := hvt.mma_tile hi
    obtain ⟨-, -, -, rfl⟩ := Protocol.qk_spec_eq hq hi
    have hj := j.isLt
    have hsb : L.sharedBase % 1024 = 0 := hp.shared.1
    have hv' : (blocks p L X T (cta L g)).q st row (16 * j.val + c) =
        qIn p t st row (16 * j.val + c) := by
      simp only [blocks, hTc, Option.map_some, Option.getD_some]
    rw [hv']
    refine element_of_bytes (.inr rfl) fun z hz => ?_
    exact hx.q_rd hst hq hi hd hops hrow (by omega) hz
      (qk_a_loc (c := cta L g) hsb hrow hc hz) hTc
  qk_b {g k st u j d s acc mask ops col c} hst hq hi hd hops hcol hc := by
    obtain ⟨-, -, -, rfl⟩ := Protocol.qk_spec_eq hq hi
    have hj := j.isLt
    have hsb : L.sharedBase % 1024 = 0 := hp.shared.1
    exact kv_elem hp hX ha hT hvl hvt htf hx hi hd hops ⟨st, u, j, .inl ⟨hq, rfl⟩⟩ hcol
      (by omega)
      (fun z hz => qk_b_loc (c := cta L g) (n := 2 * u) hsb hcol hc hz) _
  pv_b {g k st u j d s acc mask ops col c} hst hq hi hd hops hcol hc := by
    obtain ⟨-, -, -, rfl⟩ := Protocol.pv_spec_eq hq hi
    have hj := j.isLt
    have hsb : L.sharedBase % 1024 = 0 := hp.shared.1
    exact kv_elem hp hX ha hT hvl hvt htf hx hi hd hops ⟨st, u, j, .inr ⟨hq, rfl⟩⟩ (by omega)
      hcol
      (fun z hz => pv_b_loc (c := cta L g) (n := 2 * u + 1) hsb hcol hc hz) _

omit hx hvt in
/-- The K/V elements of a CTA with a tile are the tile's at the in-range keys. -/
private theorem kvEl_spec {c n r d : Nat} {t : Tile} (hTc : T c = some t) (hr : r < 128)
    (hd : d < 128) (hk : t.key (n / 2) r < p.kLength t.batch) :
    kvEl L X c n r d (kvSpec p t (n % 2 = 1) (n / 2) r d) =
      (if n % 2 = 0 then p.k else p.v) (p.page t.batch (t.key (n / 2) r / 16)) (t.head / 6)
        (t.key (n / 2) r % 16) d := by
  by_cases hc : ∃ x, KvCopied L X c n r d x
  · obtain ⟨x, hxc⟩ := hc
    rw [kvEl_eq htf hxc]
    obtain ⟨y, jc, pc, sp, bs, hy, hld, hyc, he, hn, hcov, hbs, hdec⟩ := hxc
    obtain ⟨-, x', hdec', hx'⟩ := kv_bytes hp hX ha hT hvl hy hld hyc he hn hcov hbs hr hd
      hTc
    rw [hdec] at hdec'
    rw [Except.ok.inj hdec']
    exact hx' hk
  · unfold kvEl
    rw [dite_eq_right hc]
    unfold kvSpec
    by_cases hpar : n % 2 = 0
    · simp [hpar]
    · simp [show n % 2 = 1 by omega]

omit hx hvt in
/-- **The blocks of a CTA with a tile are the tile's inputs.** -/
theorem blocks_inputs {c : Nat} {t : Tile} (hTc : T c = some t) :
    InputsAre p t (blocks p L X T c) where
  q st hst ρ hρ hval d hd := by
    obtain ⟨hb, -, -, -⟩ := (hT.ok c t hTc).2
    have h1 := hp.qOffset_le_total (b := t.batch + 1) (by omega)
    have h2 := (hp.lengths t.batch hb).1
    simp only [blocks, hTc, Option.map_some, Option.getD_some, qIn]
    unfold Tile.Valid Tile.rowOf Params.qLength at hval
    unfold Tile.rowOf
    have hlt : p.qOffset t.batch + t.row + 128 * st + ρ < p.totalQ := by omega
    simp only [hlt, ite_true]
    congr 1
    omega
  k u hu r hr hk d hd := by
    have h := kvEl_spec hp hX ha hT hvl htf (n := 2 * u) hTc hr hd
      (by rwa [Nat.mul_div_cancel_left _ (by decide)])
    simp only [show 2 * u / 2 = u by omega, show 2 * u % 2 = 0 by omega] at h
    simpa [blocks, hTc, kvSpec] using h
  v u hu r hr hk d hd := by
    have h := kvEl_spec hp hX ha hT hvl htf (n := 2 * u + 1) hTc hr hd (by
      rwa [show (2 * u + 1) / 2 = u by omega])
    simp only [show (2 * u + 1) / 2 = u by omega, show (2 * u + 1) % 2 = 1 by omega] at h
    simpa [blocks, hTc, kvSpec] using h

/-- **The operand elements of the completed MMAs are the CTA's blocks, which are the tiles'
inputs.** -/
theorem operandVals : ∃ I : Nat → Inputs, OperandVals L X I ∧
    ∀ c t, T c = some t → InputsAre p t (I c) :=
  ⟨blocks p L X T, operandVals_blocks hp hX ha hT hvl hvt htf hx,
    fun _ _ h => blocks_inputs hp hX ha hT hvl htf h⟩

end

/-! ## The sources of the operand bytes (`OperandExtra`)

The Q stages: the MMA's first Q-full poll observes both boxes of its stage (`q_copy_exists`), the
Q map's box writes the tile's Q element at the swizzled stage location (`qbox_writeLoc`,
`qbox_written`), the copy is before the read (`Protocol.q_read`), and the only other writes of the
byte are the final O stores, after the read (`Protocol.mma_fst`): `q_rd_of`. The K/V slots: from
the ring's directional orders by packet number (`KvOrders`): `kv_rd_of`. -/

section OperandSources
open PTX.V5 PTX.V5.Domain PTX.MbarRing

variable {L : Launch} {X : Execution}

/-- **The shared byte a Q box writes**: element `(x, y)` of a box of the Q map at a 1024-aligned
base, with the 128-byte swizzle. -/
theorem qbox_writeLoc {sp : TensorCopy.Spec} {org : Fin 3 → Int} {base : Loc}
    (h : sp.toTensorBox = ⟨2, p.qMap, org, base, none⟩) (hb : base.addr % 1024 = 0) {x y z : Nat}
    (hx : x < 64) (hy : y < 128) (hz : z < 2) :
    TensorCopy.writeLoc sp x y z = some ⟨base.space, base.cta,
      base.addr + (128 * y + 16 * (x / 8 ^^^ y % 8) + 2 * (x % 8) + z)⟩ := by
  obtain ⟨⟨outer, desc, org', base', rows⟩, mbar, ca, grp⟩ := sp
  cases h
  unfold TensorCopy.writeLoc TensorTransfer.slotAt
  have h1 : TensorTile.count p.qMap.box 0 = 64 := by
    simp [Params.qMap, TensorTile.count, TensorTile.step]
  have h2 : TensorTile.rows p.qMap.box = 128 := by
    simp [Params.qMap, TensorTile.rows, TensorTile.rowsOf, TensorTile.count, TensorTile.step]
  have h3 : p.qMap.format.bytes = 2 := by simp [Params.qMap]; rfl
  simp only [h1, h2, h3, hx, hy, hz, dite_true, Option.map_some]
  simp only [TensorBox.sharedLoc, TensorTile.sharedByte, TensorTile.linearByte,
    TensorTile.rowBytes, h1, h3]
  have e : max (64 * 2) (TensorTile.swizzleWidth p.qMap.swizzle) = 128 := by
    simp [Params.qMap, TensorTile.swizzleWidth]
  have e' : p.qMap.swizzle = .b128 := by simp [Params.qMap]
  rw [e, e', show y * 128 + x * 2 + z = 128 * y + (2 * x + z) by ring, swz hb (by omega)]
  congr 3
  have e1 : (2 * x + z) / 16 = x / 8 := by omega
  rw [e1]
  omega

/-- The global address of a slot of a Q box at origin `(64 q, row0, h)`. -/
theorem qbox_global {q row0 h : Nat} (hq : q < 2) (hh : h < p.heads)
    (slot : TensorTransfer.Slot p.qMap) :
    TensorTransfer.globalAddress p.qMap ![((64 * q : Nat) : Int), ((row0 : Nat) : Int),
      ((h : Nat) : Int)] none slot =
      if row0 + slot.2.1.val < p.totalQ then
        some ((p.qLoc (row0 + slot.2.1.val) h (64 * q + slot.1.val)).addr + slot.2.2.val)
      else none := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ := slot
  have h1 : TensorTile.count p.qMap.box 0 = 64 := by
    simp [Params.qMap, TensorTile.count, TensorTile.step]
  have h2 : TensorTile.rows p.qMap.box = 128 := by
    simp [Params.qMap, TensorTile.rows, TensorTile.rowsOf, TensorTile.count, TensorTile.step]
  have h3 : p.qMap.format.bytes = 2 := by simp [Params.qMap]; rfl
  simp only [h1, h2, h3] at hx hy hz
  simp only
  have hc : TensorTile.coord p.qMap.box ![((64 * q : Nat) : Int), ((row0 : Nat) : Int),
      ((h : Nat) : Int)] (TensorTile.indexOf p.qMap.box x y) =
      ![((64 * q + x : Nat) : Int), ((row0 + y : Nat) : Int), ((h : Nat) : Int)] := by
    have hd : y / 128 = 0 := Nat.div_eq_of_lt hy
    funext axis
    fin_cases axis <;>
      simp [TensorTile.coord, TensorTile.indexOf, TensorTile.unflatten, TensorTile.count,
        TensorTile.step, Params.qMap, Nat.mod_eq_of_lt hy, hd] <;> rfl
  unfold TensorTransfer.globalAddress TensorAddress.lookup
  simp only [TensorTransfer.coord, TensorTransfer.index]
  simp only [hc]
  have hcond : ((∀ axis : Fin (2 + 1), 0 ≤ (![((64 * q + x : Nat) : Int), ((row0 + y : Nat) : Int),
      ((h : Nat) : Int)] : Fin 3 → Int) axis ∧ (![((64 * q + x : Nat) : Int),
      ((row0 + y : Nat) : Int), ((h : Nat) : Int)] : Fin 3 → Int) axis <
      ((TensorDescriptor.geometry p.qMap).extent axis : Int)) ∧
      z < (TensorDescriptor.geometry p.qMap).elementBytes) ↔ row0 + y < p.totalQ := by
    constructor
    · rintro ⟨hall, -⟩
      have := (hall 1).2
      simp [TensorDescriptor.geometry, Params.qMap] at this
      omega
    · intro hr
      refine ⟨fun axis => ?_, ?_⟩
      · fin_cases axis <;> simp [TensorDescriptor.geometry, Params.qMap] <;> omega
      · show z < p.qMap.format.bytes
        rw [h3]
        exact hz
  have haddr : TensorAddress.byteAddress (TensorDescriptor.geometry p.qMap)
      ![((64 * q + x : Nat) : Int), ((row0 + y : Nat) : Int), ((h : Nat) : Int)] z =
      (p.qLoc (row0 + y) h (64 * q + x)).addr + z := by
    unfold TensorAddress.byteAddress
    rw [Fin.sum_univ_three]
    simp [TensorDescriptor.geometry, Params.qMap, Params.qLoc, globalLoc]
    have e1 : (64 * (q : Int) + x).toNat = 64 * q + x := by omega
    have e2 : ((row0 : Int) + y).toNat = row0 + y := by omega
    have e3 : TensorDescriptor.Format.bf16.bytes = 2 := rfl
    have e4 : (Fin.cases 2 ![256 * p.heads, 256] (1 : Fin 3) : Nat) = 256 * p.heads := rfl
    have e5 : (Fin.cases 2 ![256 * p.heads, 256] (2 : Fin 3) : Nat) = 256 := rfl
    rw [e1, e2, e3, e4, e5]
    ring
  by_cases hr : row0 + y < p.totalQ
  · rw [ite_eq_left (hcond.mpr hr), ite_eq_left hr, haddr]
  · rw [ite_eq_right (fun h' => hr (hcond.mp h')), ite_eq_right hr]

/-- The coordinates of a slot of a Q box. -/
theorem qbox_slot {s : TensorCopy.Spec} {org : Fin 3 → Int} {base : Loc}
    (hbox : s.toTensorBox = ⟨2, p.qMap, org, base, none⟩)
    (slot : TensorTransfer.Slot s.descriptor) :
    slot.1.val < 64 ∧ slot.2.1.val < 128 ∧ slot.2.2.val < 2 := by
  obtain ⟨⟨outer, desc, org', base', rows⟩, mbar, ca, grp⟩ := s
  cases hbox
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ := slot
  have h1 : TensorTile.count p.qMap.box 0 = 64 := by
    simp [Params.qMap, TensorTile.count, TensorTile.step]
  have h2 : TensorTile.rows p.qMap.box = 128 := by
    simp [Params.qMap, TensorTile.rows, TensorTile.rowsOf, TensorTile.count, TensorTile.step]
  have h3 : p.qMap.format.bytes = 2 := by simp [Params.qMap]; rfl
  exact ⟨lt_of_lt_of_eq hx h1, lt_of_lt_of_eq hy h2, lt_of_lt_of_eq hz h3⟩

/-- The source of a slot of a Q box at origin `(64 q, row0, h)`. -/
theorem qbox_source {s : TensorCopy.Spec} {q row0 h : Nat} {base : Loc} (hq : q < 2)
    (hh : h < p.heads)
    (hbox : s.toTensorBox = ⟨2, p.qMap, ![((64 * q : Nat) : Int), ((row0 : Nat) : Int),
      ((h : Nat) : Int)], base, none⟩) (slot : TensorTransfer.Slot s.descriptor) :
    TensorCopy.source s slot = if row0 + slot.2.1.val < p.totalQ then
      .global ((p.qLoc (row0 + slot.2.1.val) h (64 * q + slot.1.val)).addr + slot.2.2.val)
    else .fill .zero .bf16 slot.2.2.val := by
  obtain ⟨⟨outer, desc, org, base', rows⟩, mbar, ca, grp⟩ := s
  cases hbox
  have hg := qbox_global (row0 := row0) hq hh slot
  unfold TensorCopy.source
  simp only [TensorBox.globalAddress]
  rw [hg]
  split_ifs <;> rfl

/-- **The bytes a notified Q box writes**: byte `z` of element `(x, y)` of a box of the Q map at
origin `(64 q, row0, h)` is that byte of the BF16 Q element, zero past the packed rows. -/
theorem qbox_written (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hts : TensorSources L m X) {i : EvId} {o : TensorCopy.Observation}
    (ho : X.tensor i = some o) (hn : o.effects.notified = true) {q row0 h : Nat} {base : Loc}
    (hq : q < 2) (hh : h < p.heads)
    (hbox : o.spec.toTensorBox = ⟨2, p.qMap, ![((64 * q : Nat) : Int), ((row0 : Nat) : Int),
      ((h : Nat) : Int)], base, none⟩) {x y z : Nat} {l : Loc}
    (hl : TensorCopy.writeLoc o.spec x y z = some l) :
    X.MemWrites (.async i (.write (.load x y z))) { loc := l, size := 1 }
      [(Value.float .bf16 (if row0 + y < p.totalQ then p.q (row0 + y) h (64 * q + x)
        else 0)).byteAt z] := by
  obtain ⟨⟨addr, hIssue⟩, hok, -⟩ := hX.tensor i o ho
  obtain ⟨slot, hslot, -⟩ := Option.map_eq_some_iff.mp hl
  obtain ⟨content, hcon⟩ := hok.complete hn slot
  have hf := hok.writes slot content hcon
  have hsrc := qbox_source hq hh hbox slot
  rw [hsrc] at hf
  obtain ⟨hx', hy', hz'⟩ := TensorCopy.slotAt_coordinates hslot
  obtain ⟨b1, -, b3⟩ := qbox_slot hbox slot
  have hwb : TensorCopy.writeByte o x y z = content.byte := by
    unfold TensorCopy.writeByte
    rw [hslot, Option.bind_some, hcon, Option.bind_some]
  subst hx' hy' hz'
  suffices hb : TensorCopy.writeByte o slot.1.val slot.2.1.val slot.2.2.val = some ((Value.float
      .bf16 (if row0 + slot.2.1.val < p.totalQ then p.q (row0 + slot.2.1.val) h
        (64 * q + slot.1.val) else 0)).byteAt slot.2.2.val) from
    ⟨o, addr, _, ho, hIssue, hl, hb, rfl, rfl, rfl, rfl, rfl, rfl⟩
  by_cases hr : row0 + slot.2.1.val < p.totalQ
  · rw [ite_eq_left hr] at hf hsrc
    obtain ⟨b, -, rfl⟩ := hf
    rw [ite_eq_left hr, hwb]
    obtain ⟨v, hm, hun⟩ := (hts i addr o.spec hIssue).2.2.2 slot _ hsrc
    have hrl : TensorCopy.readLoc o.spec slot.1.val slot.2.1.val slot.2.2.val = some ⟨.global, 0,
        (p.qLoc (row0 + slot.2.1.val) h (64 * q + slot.1.val)).addr + slot.2.2.val⟩ := by
      rw [TensorCopy.readLoc_source, hslot, Option.bind_some, hsrc]
    have hq' := hp.qBytes (row0 + slot.2.1.val) hr h hh (64 * q + slot.1.val) (by omega)
      slot.2.2.val (by simp only [Value.bytes, FloatFmt.bytes]; omega)
    have hqv : m ⟨.global, 0, (p.qLoc (row0 + slot.2.1.val) h (64 * q + slot.1.val)).addr +
        slot.2.2.val⟩ = some (some ((Value.float .bf16 (p.q (row0 + slot.2.1.val) h
          (64 * q + slot.1.val))).byteAt slot.2.2.val)) := by
      simpa [Params.qLoc, globalLoc, Loc.at] using hq'
    rw [hm] at hqv
    have := tensor_writeByte_of_initial hX ho hIssue hrl (by rw [hwb]; rfl) hm hun
    rw [this, Option.some.inj (Option.some.inj hqv)]
    rfl
  · rw [ite_eq_right hr] at hf
    rw [ite_eq_right hr, hwb, hf]
    rfl

/-- An MMA's operand read of a byte covers it. -/
private theorem op_covers {g k d : Nat} {sp : OperandSpec} {acc : Bool} {mask : List Nat}
    (hi : X.MmaIssue (g, k) d sp acc mask) {isB : Bool} {idx : Nat} {l : Loc}
    (hl : sp.byteLoc (if isB then .b else .a) idx = some l) :
    AsyncCovers X (g, k) (.mmaRead isB idx) l :=
  ⟨{ loc := l, size := 1 }, false, ⟨rfl, rfl, .inl ⟨d, sp, acc, mask, hi, hl⟩⟩,
    ⟨rfl, rfl, le_rfl, by simp⟩⟩

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
  (hspin : ∀ w pc l q ok acq sc, X.get w = some ⟨pc, .wait l q ok acq sc⟩ →
    ∃ exit, kernel.CanonicalSpin pc exit)
include hp hX ht hspin

/-- **The Q copies of a stage before a QK MMA**: box `q` of stage `st` was loaded by a notified
tensor copy of the CTA, the `q`-th on the stage's Q-full object. -/
theorem q_copy_exists {g k st u : Nat} {j : Fin 8} (hst : st < 2) (hR : Tm.Qk L X g k st u j)
    (q : Fin 2) : ∃ y i pc al sp o, At X y i ⟨pc, .tensorIssue al sp⟩ ∧ y < L.threads ∧
      cta L y = cta L g ∧ sp.mbar = (Mb.qFull ⟨st, hst⟩).loc L (cta L g) ∧
      issues L X y i (.qFull ⟨st, hst⟩) = q.val ∧ X.tensor (y, i) = some o ∧
      o.effects.notified = true := by
  obtain ⟨pcm, da, db, hme⟩ := hR.issue
  have hgm := Frame.lt_of_get hX hme
  set c := cta L g with hc
  have hwm : warp L g = 12 := ht.mma.mma_role hgm hme rfl
  obtain ⟨jm, -, pce, inst, hel⟩ := ht.mma.mma_elected hgm hme rfl
  have hgm' : g = Protocol.elLane L X c 12 := by rw [← hwm]; exact Protocol.elLane_eq hX hgm hel
  have hq := hR.q
  have hpl : 0 + 1 ≤ okPolls ((Mb.qFull ⟨st, hst⟩).loc L c) ((X.tr g).take k) := by
    have : (Mb.qFull ⟨st, hst⟩).loc L c = Tm.bar L (g / L.block) (8 * st) := rfl
    rw [this, hq]
  have hlt : 0 < okPolls ((Mb.qFull ⟨st, hst⟩).loc L c) (X.tr g) :=
    lt_of_lt_of_le hpl ((List.take_sublist _ _).countP_le)
  have hlt' : 0 < okPolls ((Mb.qFull ⟨st, hst⟩).loc L c) (X.tr (Protocol.elLane L X c 12)) :=
    hgm' ▸ hlt
  have hle := Protocol.loadExtra ht
  obtain ⟨hS, -⟩ := (Protocol.qRing hp hX ht hle hspin ⟨st, hst⟩ c).full_observes hX
    (b := 0) (u := 0) hlt' ⟨q.val + 1, by omega⟩
  obtain ⟨⟨kk, r, hrec, hid, -, -⟩, -, h1⟩ :=
    (Protocol.tmaObj hp hX ht hle (Protocol.tmaFam_q ⟨st, hst⟩) c).source hS
  obtain ⟨⟨pc, al, sp, hget, hm⟩, hcnt⟩ := h1 (by simp)
  have hc' : c < L.grid := Protocol.cta_lt' hgm
  obtain ⟨hy, hyc, hyw⟩ := Protocol.elLane_cta (X := X) hp hc' (w := 14) (by decide)
  set y := Protocol.elLane L X c 14 with hydef
  set i := (TmaUnits.op X ((Mb.qFull ⟨st, hst⟩).loc L c) y 2 ⟨q.val + 1, by omega⟩ 0).2 with hi
  have hop : TmaUnits.op X ((Mb.qFull ⟨st, hst⟩).loc L c) y 2 ⟨q.val + 1, by omega⟩ 0 = (y, i) :=
    rfl
  rw [hop] at hget
  have hpres := object_record_present hX.tma (List.mem_of_getElem? hrec)
  rw [hid] at hpres
  have hit : TmaUnits.it X ((Mb.qFull ⟨st, hst⟩).loc L c) y 2 ⟨q.val + 1, by omega⟩ 0 =
      .async (y, i) (.notify .load) := by simp [TmaUnits.it, hop]
  change X.RefPresent (TmaUnits.it X ((Mb.qFull ⟨st, hst⟩).loc L c) y 2 ⟨q.val + 1, by omega⟩ 0)
    at hpres
  rw [hit] at hpres
  obtain ⟨o, ho, hn⟩ := id hpres
  refine ⟨y, i, pc, al, sp, o, hget, hy, hyc, hm, ?_, ho, hn⟩
  unfold issues pre
  rw [hyc]
  simpa using hcnt

/-- **A Q operand byte is the tile's Q element's byte** (the Q-full hand-off: the stage's copies
are before the read, the only other writes of the byte are the final O stores, after the read). -/
theorem q_rd_core (hT : TileCover p L T) (hm : Protocol.MemFacts p L X)
    (hts : TensorSources L m X) (hld : LdValues p L X T) (hs : Protocol.StagingOrders L X)
    {g k st u : Nat} {j : Fin 8} {d : Nat} {s : OperandSpec} {acc : Bool}
    {mask : List Nat} {ops : AsyncCopy.MmaOperands} {idx r dd z : Nat} {t : Tile} (hst : st < 2)
    (hR : Tm.Qk L X g k st u j) (hi : X.MmaIssue (g, k) d s acc mask)
    (hops : X.async.mmaOperands (g, k) = some ops) (hr : r < 128) (hdd : dd < 128) (hz : z < 2)
    (hbl : s.byteLoc .a idx = some (qElemLoc L (cta L g) st r dd z))
    (hTc : T (cta L g) = some t) :
    ops.a[idx]? = some (some ((Value.float .bf16 (qIn p t st r dd)).byteAt z)) := by
  obtain ⟨y, i, pc, al, sp, o, hget, hy, hyc, hmb, hcnt, ho, hn⟩ :=
    q_copy_exists hp hX ht hspin hst hR ⟨dd / 64, by omega⟩
  obtain ⟨⟨addr, pci, hIssue⟩, -, -⟩ := hX.tensor (y, i) o ho
  have hos : o.spec = sp ∧ addr = al := by
    rw [hget] at hIssue
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tensorIssue.injEq] at hIssue
    exact ⟨hIssue.2.2.symm, hIssue.2.1.symm⟩
  obtain ⟨hos, -⟩ := hos
  have hmb' : sp.mbar = (Mb.qFull ⟨st, hst⟩).loc L (cta L y) := by rw [hyc]; exact hmb
  have hTy : T (cta L y) = some t := by rw [hyc]; exact hTc
  obtain ⟨q', hq', -, hbox⟩ := hld.q_box hy hget rfl hmb' t hTy
  rw [← hos] at hbox
  have hsb : L.sharedBase % 1024 = 0 := hp.shared.1
  have hqb : (qBoxLoc L (cta L y) (⟨st, hst⟩ : Fin 2).val q').addr = L.sharedBase + 3072 +
      32768 * st + 16384 * q' := by
    simp only [qBoxLoc, Sh.base, Nat.mod_eq_of_lt hst]
    omega
  have hbase : (qBoxLoc L (cta L y) (⟨st, hst⟩ : Fin 2).val q').addr % 1024 = 0 := by
    rw [hqb]; omega
  have hw0 := qbox_writeLoc hbox hbase (x := 0) (y := 0) (z := 0) (by decide) (by decide)
    (by decide)
  rw [hos] at hw0
  have hq0 := ht.ld.q_box hy hget hmb' hw0
  have hqq : (qBoxLoc L (cta L y) (⟨st, hst⟩ : Fin 2).val
      (issues L X y i (.qFull ⟨st, hst⟩))).addr = L.sharedBase + 3072 + 32768 * st +
      16384 * (dd / 64) := by
    simp only [qBoxLoc, Sh.base, Nat.mod_eq_of_lt hst, hcnt]
    omega
  rw [hqq] at hq0
  simp only [hqb] at hq0
  have hqe : q' = dd / 64 := by
    simp only [show (0 / 8 ^^^ 0 % 8 : Nat) = 0 from rfl] at hq0
    omega
  subst hqe
  have hwl := qbox_writeLoc hbox hbase (x := dd % 64) (y := r) (z := z) (by omega) hr hz
  have hloc : (⟨(qBoxLoc L (cta L y) (⟨st, hst⟩ : Fin 2).val (dd / 64)).space,
      (qBoxLoc L (cta L y) (⟨st, hst⟩ : Fin 2).val (dd / 64)).cta,
      (qBoxLoc L (cta L y) (⟨st, hst⟩ : Fin 2).val (dd / 64)).addr + (128 * r +
        16 * (dd % 64 / 8 ^^^ r % 8) + 2 * (dd % 64 % 8) + z)⟩ : Loc) =
      qElemLoc L (cta L g) st r dd z := by
    rw [hqb]
    simp only [qBoxLoc, qElemLoc, hyc, Loc.mk.injEq, true_and]
    omega
  rw [hloc] at hwl
  set l := qElemLoc L (cta L g) st r dd z with hl
  have hhd : t.head < p.heads := (hT.ok _ _ hTy).2.head
  have hwr := qbox_written hp hX hts ho hn (by omega) hhd hbox hwl
  have hval : (if p.qOffset t.batch + t.row + 128 * st + r < p.totalQ then
      p.q (p.qOffset t.batch + t.row + 128 * st + r) t.head (64 * (dd / 64) + dd % 64) else 0) =
      qIn p t st r dd := by
    rw [show 64 * (dd / 64) + dd % 64 = dd by omega]
    rfl
  rw [hval] at hwr
  obtain ⟨obs, hrd, hob⟩ := hX.mma_read_exists (isB := false) hi hops hbl
  simp only [Bool.false_eq_true, ↓reduceIte] at hob
  have hcov : AsyncCovers X (g, k) (.mmaRead false idx) l := op_covers (isB := false) hi hbl
  have hwls : TensorCopy.writeLoc sp (dd % 64) r z = some l := by rw [← hos]; exact hwl
  have hv := Protocol.q_read hp hX ht (Protocol.loadExtra ht) hspin (Protocol.loadPlaces ht)
    hget hwls hmb' (st := ⟨st, hst⟩) hR hcov rfl
  have hlo : L.sharedBase + 3072 + 32768 * st ≤ l.addr ∧
      l.addr < L.sharedBase + 3072 + 32768 * st + 32768 := by
    have hX8 : (dd % 64 / 8 ^^^ r % 8) < 8 := xor_lt8 _ (by omega) _ (by omega)
    simp only [hl, qElemLoc]
    constructor <;> omega
  have horder : ∀ w a bs, X.MemWrites w a bs → a.Covers l →
      w = .async (y, i) (.write (.load (dd % 64) r z)) ∨
      modelCausality L X l w (.async (y, i) (.write (.load (dd % 64) r z))) ∨
      modelCausality L X l (.async (g, k) (.mmaRead false idx)) w := by
    intro w a bs hw hc
    have hsp : a.loc.space = .shared := hc.1.symm
    obtain ⟨c1, c2, c3, c4⟩ := hc
    cases Protocol.sh_intent hp hX ht hm hw.intent hsp with
    | allocWr hw' h he =>
      exfalso
      obtain ⟨hz4, hs4⟩ := h
      rw [hs4] at c3 c4
      rw [hz4] at c4
      simp only at c3 c4
      omega
    | @statWr gg _ _ _ _ hw' h he =>
      exfalso
      obtain ⟨hz4, n, hn2, hs4⟩ := h
      have := Protocol.softStage_lt hw'
      have := Protocol.row_lt (L := L) gg
      rw [hs4] at c3 c4
      rw [hz4] at c4
      simp only [statLoc] at c3 c4
      omega
    | @fstWr h' i' pc' a' bs' hw' st' hf he =>
      right; right
      have hcta : cta L g = cta L h' := by
        obtain ⟨_, _, _, _, _, hloc'⟩ := hf
        rw [hloc'] at c2
        exact c2
      exact Protocol.mma_fst hX hs hw' he hf rfl ⟨c1, c2, c3, c4⟩ ⟨_, _, _, _, hi⟩ hcta hcov
    | @rowCp g' k' pc' sp' hw' he =>
      exfalso
      obtain ⟨-, -, h3, -⟩ := Protocol.contains_bounds (by nofun)
        (ht.ld.kv_dst (Frame.lt_of_get hX he) hw' he rfl l ⟨c1, c2, c3, c4⟩)
      simp only [Sh.base] at h3
      omega
    | @tmaWr g' k' pc' al' sp' x' y' z' a' hw' he hz1 hl' st' hb =>
      have hal : a.loc = l := Protocol.loc_of_one hz1 ⟨c1, c2, c3, c4⟩
      rw [hal] at hl'
      rcases hb with ⟨hm', -⟩ | ⟨-, hc'⟩
      · left
        exact Protocol.q_unique hX ht (Protocol.loadPlaces ht) he hget hl' hwls hm' hmb'
      · exfalso
        rw [hal] at hc'
        obtain ⟨-, -, h3, -⟩ := Protocol.contains_bounds (by nofun) hc'
        simp only [Sh.base] at h3
        have := st'.isLt
        omega
  have hrv := read_byte_of_ordered_reuse hX hrd.memReads (k := 0) (by exact Nat.zero_lt_succ 0)
    hwr (by simp [Acc.Covers, Loc.InRange, Loc.at])
    (by simpa only [Loc.at, Nat.add_zero] using hv)
    (by simpa only [Loc.at, Nat.add_zero] using horder)
  simp only [Loc.at, Nat.add_zero, List.getElem?_cons_zero, Option.some.injEq] at hrv
  rw [hob, hrv]
  simp [wbyte]

end

/-- **`OperandExtra.q_rd`**: the A byte of a completed QK MMA at a Q element is the tile's Q
element's byte. Uses the thread facts, the memory events, the async facts (`tensor`, `spin`), the
tile cover (heads in range), the loader values (`LdValues.q_box`) and the staging orders. -/
theorem q_rd_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (hmem : MemEvents p L X) (ha : AsyncFacts L m X)
    (hT : TileCover p L T) (hld : LdValues p L X T) (hs : Protocol.StagingOrders L X) :
    ∀ {g k st u : Nat} {j : Fin 8} {d : Nat} {s : OperandSpec} {acc : Bool}
      {mask : List Nat} {ops : AsyncCopy.MmaOperands} {idx r dd z : Nat} {t : Tile}, st < 2 →
      Tm.Qk L X g k st u j → X.MmaIssue (g, k) d s acc mask → X.async.mmaDone (g, k) = true →
      X.async.mmaOperands (g, k) = some ops → r < 128 → dd < 128 → z < 2 →
      s.byteLoc .a idx = some (qElemLoc L (cta L g) st r dd z) → T (cta L g) = some t →
      ops.a[idx]? = some (some ((Value.float .bf16 (qIn p t st r dd)).byteAt z)) :=
  fun hst hR hi _ hops hr hdd hz hbl hTc =>
    q_rd_core hp hX ht ha.spin hT (Protocol.memFacts ht hmem) ha.tensor hld hs hst hR hi hops hr
      hdd hz hbl hTc

/-! ## The K/V operand bytes -/

/-- MMA `(g, k)` reads ring use `n`: QK MMA of tile `u` (`n = 2 u`) or PV MMA of tile `u`
(`n = 2 u + 1`). -/
@[expose] def KvUse (L : Launch) (X : Execution) (g k n : Nat) : Prop :=
  ∃ st u, ∃ j : Fin 8, (Tm.Qk L X g k st u j ∧ n = 2 * u) ∨ (Tm.Pv L X g k st u j ∧ n = 2 * u + 1)

/-- **The directional orders of the K/V ring at a byte** (the K/V-full and K/V-empty hand-offs,
by packet number; the directional form of `LoadOrders.row_row` / `row_mma`):

* `exists_copy`: the B byte an MMA of ring use `n` reads was written by a completed loader copy of
  packet `n` of the CTA (the K/V-full poll observes the arrive-ons tracking the copies);
* `copy_copy`: a copy of a byte is before every copy of the byte of a later packet;
* `copy_read`: a copy of a byte of packet at most `n` is before an MMA read of use `n` of it;
* `read_copy`: an MMA read of use `n` of a byte is before every copy of it of a later packet. -/
structure KvOrders (L : Launch) (X : Execution) : Prop where
  exists_copy : ∀ {g k d s acc mask idx n l}, X.MmaIssue (g, k) d s acc mask →
    s.byteLoc .b idx = some l → KvUse L X g k n →
    ∃ y jc pc sp bs, y < L.threads ∧ IsLd L y ∧ cta L y = cta L g ∧ At X y jc ⟨pc, .copy sp⟩ ∧
      kvPackets L X y jc = n ∧ sp.dst.Covers l ∧ (X.async.copies (y, jc)).writeBytes = some bs
  copy_copy : ∀ {y jc pc sp y' jc' pc' sp' l}, IsLd L y → IsLd L y' →
    At X y jc ⟨pc, .copy sp⟩ → At X y' jc' ⟨pc', .copy sp'⟩ → sp.dst.Covers l →
    sp'.dst.Covers l → kvPackets L X y jc < kvPackets L X y' jc' →
    modelCausality L X l (.async (y, jc) (.write .copy)) (.async (y', jc') (.write .copy))
  copy_read : ∀ {y jc pc sp g k idx n l}, IsLd L y → At X y jc ⟨pc, .copy sp⟩ →
    sp.dst.Covers l → KvUse L X g k n → AsyncCovers X (g, k) (.mmaRead true idx) l →
    kvPackets L X y jc ≤ n →
    modelCausality L X l (.async (y, jc) (.write .copy)) (.async (g, k) (.mmaRead true idx))
  read_copy : ∀ {y jc pc sp g k idx n l}, IsLd L y → At X y jc ⟨pc, .copy sp⟩ →
    sp.dst.Covers l → KvUse L X g k n → AsyncCovers X (g, k) (.mmaRead true idx) l →
    n < kvPackets L X y jc →
    modelCausality L X l (.async (g, k) (.mmaRead true idx)) (.async (y, jc) (.write .copy))

/-- The bytes of a K/V slot are in the ring. -/
private theorem kv_bounds {c : Nat} {t : Fin 3} {l : Loc} (h : Sh.Contains L c (.kv t) l) :
    l.space = .shared ∧ l.cta = c ∧ L.sharedBase + 68608 ≤ l.addr ∧
      l.addr < L.sharedBase + 166912 := by
  obtain ⟨h1, h2, h3, h4⟩ := Protocol.contains_bounds (by nofun) h
  simp only [Sh.base, Sh.size] at h3 h4
  have := t.isLt
  exact ⟨h1, h2, by omega, by omega⟩

/-- **`OperandExtra.kv_rd` from the K/V orders**: the B byte of a completed MMA of ring use `n` is
the byte the loader copy of packet `n` wrote. -/
theorem kv_rd_core (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (hm : Protocol.MemFacts p L X) (hs : Protocol.StagingOrders L X)
    (hK : KvOrders L X) {g k d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat}
    {ops : AsyncCopy.MmaOperands} {idx n : Nat} {l : Loc} (hi : X.MmaIssue (g, k) d s acc mask)
    (hops : X.async.mmaOperands (g, k) = some ops) (hbl : s.byteLoc .b idx = some l)
    (hU : KvUse L X g k n) :
    ∃ y jc pc sp bs, y < L.threads ∧ IsLd L y ∧ cta L y = cta L g ∧
      At X y jc ⟨pc, .copy sp⟩ ∧ kvPackets L X y jc = n ∧ sp.dst.Covers l ∧
      (X.async.copies (y, jc)).writeBytes = some bs ∧ ops.b[idx]? = some (wbyte sp.dst bs l) := by
  obtain ⟨y, jc, pc, sp, bs, hy, hld, hyc, hget, hpk, hcov, hbs⟩ := hK.exists_copy hi hbl hU
  refine ⟨y, jc, pc, sp, bs, hy, hld, hyc, hget, hpk, hcov, hbs, ?_⟩
  obtain ⟨obs, hrd, hob⟩ := hX.mma_read_exists (isB := true) hi hops hbl
  simp only [↓reduceIte] at hob
  have hcovR : AsyncCovers X (g, k) (.mmaRead true idx) l := op_covers (isB := true) hi hbl
  have hwr : X.MemWrites (.async (y, jc) (.write .copy)) sp.dst bs :=
    ⟨sp, ⟨_, hget⟩, (actualCopyShape hX ⟨pc, hget⟩).whole, rfl, hbs⟩
  have hv := hK.copy_read hld hget hcov hU hcovR (le_of_eq hpk)
  obtain ⟨l1, l2, l3, l4⟩ := kv_bounds (ht.ld.kv_dst hy hld hget rfl l hcov)
  have horder : ∀ w a bs', X.MemWrites w a bs' → a.Covers l →
      w = .async (y, jc) (.write .copy) ∨
      modelCausality L X l w (.async (y, jc) (.write .copy)) ∨
      modelCausality L X l (.async (g, k) (.mmaRead true idx)) w := by
    intro w a bs' hw hc
    have hsp : a.loc.space = .shared := hc.1.symm.trans l1
    obtain ⟨c1, c2, c3, c4⟩ := hc
    cases Protocol.sh_intent hp hX ht hm hw.intent hsp with
    | allocWr hw' h he =>
      exfalso
      obtain ⟨hz4, hs4⟩ := h
      rw [hs4] at c3 c4
      rw [hz4] at c4
      simp only at c3 c4
      omega
    | @statWr gg _ _ _ _ hw' h he =>
      exfalso
      obtain ⟨hz4, n', hn2, hs4⟩ := h
      have := Protocol.softStage_lt hw'
      have := Protocol.row_lt (L := L) gg
      rw [hs4] at c3 c4
      rw [hz4] at c4
      simp only [statLoc] at c3 c4
      omega
    | @fstWr h' i' pc' a' bs'' hw' st' hf he =>
      right; right
      have hcta : cta L g = cta L h' := by
        obtain ⟨_, _, _, _, _, hloc'⟩ := hf
        rw [hloc'] at c2
        exact hyc.symm.trans (l2.symm.trans c2)
      exact Protocol.mma_fst hX hs hw' he hf l1 ⟨c1, c2, c3, c4⟩ ⟨_, _, _, _, hi⟩ hcta hcovR
    | @rowCp y' jc' pc' sp' hw' he =>
      have hy' := Frame.lt_of_get hX he
      rcases Nat.lt_trichotomy (kvPackets L X y' jc') n with hlt | heq | hgt
      · right; left
        exact hK.copy_copy hw' hld he hget ⟨c1, c2, c3, c4⟩ hcov (by omega)
      · left
        have hcc : cta L y' = cta L y := by
          obtain ⟨-, m2, -⟩ := kv_bounds (ht.ld.kv_dst hy' hw' he rfl l ⟨c1, c2, c3, c4⟩)
          rw [← m2, l2]
        have := ht.ld.kv_unique hy' hy hw' hld hcc he hget (by omega) ⟨c1, c2, c3, c4⟩ hcov
        rw [this]
      · right; right
        exact hK.read_copy hw' he ⟨c1, c2, c3, c4⟩ hU hcovR hgt
    | @tmaWr g' k' pc' al' sp' x' y'' z' a' hw' he hz1 hl' st' hb =>
      exfalso
      have hal : a.loc = l := Protocol.loc_of_one hz1 ⟨c1, c2, c3, c4⟩
      rcases hb with ⟨-, hc'⟩ | ⟨-, hc'⟩
      · rw [hal] at hc'
        obtain ⟨-, -, -, h4⟩ := Protocol.contains_bounds (by nofun) hc'
        simp only [Sh.base, Sh.size] at h4
        have := st'.isLt
        omega
      · rw [hal] at hc'
        obtain ⟨-, -, h3, -⟩ := Protocol.contains_bounds (by nofun) hc'
        simp only [Sh.base] at h3
        have := st'.isLt
        omega
  have hrv := read_byte_of_ordered_reuse hX hrd.memReads (k := 0) (by exact Nat.zero_lt_succ 0)
    hwr (by simpa only [Loc.at, Nat.add_zero] using hcov)
    (by simpa only [Loc.at, Nat.add_zero] using hv)
    (by simpa only [Loc.at, Nat.add_zero] using horder)
  simp only [Loc.at, Nat.add_zero, List.getElem?_cons_zero, Option.some.injEq] at hrv
  rw [hob, hrv]

/-- **`OperandExtra.kv_rd`** from the K/V ring's directional orders (`KvOrders`). Uses the thread
facts, the memory events and the staging orders. -/
theorem kv_rd_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (hmem : MemEvents p L X) (hs : Protocol.StagingOrders L X)
    (hK : KvOrders L X) :
    ∀ {g k d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat}
      {ops : AsyncCopy.MmaOperands} {idx n : Nat} {l : Loc}, X.MmaIssue (g, k) d s acc mask →
      X.async.mmaDone (g, k) = true → X.async.mmaOperands (g, k) = some ops →
      s.byteLoc .b idx = some l →
      (∃ st u, ∃ j : Fin 8, (Tm.Qk L X g k st u j ∧ n = 2 * u) ∨
        (Tm.Pv L X g k st u j ∧ n = 2 * u + 1)) →
      ∃ y jc pc sp bs, y < L.threads ∧ IsLd L y ∧ cta L y = cta L g ∧
        At X y jc ⟨pc, .copy sp⟩ ∧ kvPackets L X y jc = n ∧ sp.dst.Covers l ∧
        (X.async.copies (y, jc)).writeBytes = some bs ∧ ops.b[idx]? = some (wbyte sp.dst bs l) :=
  fun hi _ hops hbl hU =>
    kv_rd_core hp hX ht (Protocol.memFacts ht hmem) hs hK hi hops hbl hU

/-- **The operand premises of the value chain** (`OperandExtra`), from the thread facts, the
memory events, the async facts, the tile cover, the loader values, the staging orders and the
K/V ring's directional orders. -/
theorem operandExtra_of (hp : Pre p L m)
    (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
    (hmem : MemEvents p L X) (ha : AsyncFacts L m X) (hT : TileCover p L T)
    (hld : LdValues p L X T) (hs : Protocol.StagingOrders L X) (hK : KvOrders L X) :
    OperandExtra p L X T where
  q_rd := q_rd_of hp hX ht hmem ha hT hld hs
  kv_rd := kv_rd_of hp hX ht hmem hs hK

/-- The K/V use of an MMA reading a B byte. -/
theorem kvUse_of (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
    {g k idx : Nat} {l : Loc} (hm : IsMma L g)
    (hc : AsyncCovers X (g, k) (.mmaRead true idx) l) : ∃ n, KvUse L X g k n := by
  obtain ⟨a, w, ⟨-, -, ⟨d, s, acc, mask, ⟨pc, he⟩, -⟩ | ⟨c, _, _, ⟨pc, he⟩, -⟩⟩, -⟩ := hc
  · obtain ⟨st, -, u, j, h | h⟩ := ht.mma.mma (Frame.lt_of_get hX he) hm he rfl
    · exact ⟨2 * u, st, u, j, .inl ⟨h, rfl⟩⟩
    · exact ⟨2 * u + 1, st, u, j, .inr ⟨h, rfl⟩⟩
  · exact (ht.mma.no_cp c (Frame.lt_of_get hX he) he rfl).elim

/-- **`LoadOrdersRest.row_row`** from the K/V ring's directional orders. -/
theorem row_row_of (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
    (hK : KvOrders L X) {y jc pc sp y' jc' pc' sp' l} (hl : IsLd L y) (hl' : IsLd L y')
    (he : At X y jc ⟨pc, .copy sp⟩) (he' : At X y' jc' ⟨pc', .copy sp'⟩) (hc : sp.dst.Covers l)
    (hc' : sp'.dst.Covers l) (hne : (y, jc) ≠ (y', jc')) :
    modelCausality L X l (.async (y, jc) (.write .copy)) (.async (y', jc') (.write .copy)) ∨
      modelCausality L X l (.async (y', jc') (.write .copy)) (.async (y, jc) (.write .copy)) := by
  have hy := Frame.lt_of_get hX he
  have hy' := Frame.lt_of_get hX he'
  rcases Nat.lt_trichotomy (kvPackets L X y jc) (kvPackets L X y' jc') with h | h | h
  · exact .inl (hK.copy_copy hl hl' he he' hc hc' h)
  · exfalso
    obtain ⟨-, m1, -⟩ := kv_bounds (ht.ld.kv_dst hy hl he rfl l hc)
    obtain ⟨-, m2, -⟩ := kv_bounds (ht.ld.kv_dst hy' hl' he' rfl l hc')
    exact hne (ht.ld.kv_unique hy hy' hl hl' (m1.symm.trans m2) he he' h hc hc')
  · exact .inr (hK.copy_copy hl' hl he' he hc' hc h)

/-- **`LoadOrdersRest.row_mma`** from the K/V ring's directional orders. -/
theorem row_mma_of (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
    (hK : KvOrders L X) {y jc pc sp g k idx l} (hl : IsLd L y) (he : At X y jc ⟨pc, .copy sp⟩)
    (hc : sp.dst.Covers l) (hm : IsMma L g) (hr : AsyncCovers X (g, k) (.mmaRead true idx) l) :
    modelCausality L X l (.async (y, jc) (.write .copy)) (.async (g, k) (.mmaRead true idx)) ∨
      modelCausality L X l (.async (g, k) (.mmaRead true idx)) (.async (y, jc) (.write .copy)) := by
  obtain ⟨n, hU⟩ := kvUse_of hX ht hm hr
  rcases Nat.lt_or_ge n (kvPackets L X y jc) with h | h
  · exact .inr (hK.read_copy hl he hc hU hr h)
  · exact .inl (hK.copy_read hl he hc hU hr h)

end OperandSources

end
end PTX.Kernels.TmlFa4Fwd.Proof.Values

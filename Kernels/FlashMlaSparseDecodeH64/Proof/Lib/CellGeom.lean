-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.TmemCells
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.MmaFoot
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.DqTile

public section
-- Merged from TmemACell.lean
/-! # QK MMA `k`'s A cells are copy `k`'s cells

The A byte `index` of QK MMA `k` (A at column `256 + 8 k`, M 64, 128 rows of 32 bytes) is in the
cell that byte `index` of a `128x256b` copy to column `256 + 8 k` writes: lane `index / 32`,
column `256 + 8 k + index % 32 / 4`, in the issuing CTA. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmemRow
open PTX

noncomputable section

/-- **The A cell of a QK MMA is the cell of the copy** of the same column. -/
theorem qk_aCell_eq {L : Launch} {g : Nat} {s : TcMma.OperandSpec} {k index b cta : Nat}
    {cell : TcMma.Cell} (hk : k < 16) (hs : MmaOps L g s (some (256 + 8 * k)) qkIdesc)
    (hlo : s.lowCta = cta) (hhi : s.highCta = cta)
    (h : TcMma.aCell s index = some (cell, b)) :
    index < 4096 ∧ cell = TcCopy.cell .s128x256b (256 + 8 * k) cta (index / 32) index := by
  obtain ⟨hidx, rfl⟩ := qk_aCell_cell hk hs h
  refine ⟨hidx, ?_⟩
  have h1 : (256 + 8 * k) % 2 ^ 16 = 256 + 8 * k := Nat.mod_eq_of_lt (by omega)
  have h2 : (256 + 8 * k) / 2 ^ 16 = 0 := Nat.div_eq_of_lt (by omega)
  simp only [TcCopy.cell, TcCpShape.rowBytes, h1, h2, hlo, hhi, Nat.zero_add]
  split <;> rfl

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmemRow
end

public section
-- Merged from ProbAddr.lean
/-! # The address of a PV MMA's A byte

A byte of a PV MMA's A operand (the P tile, `probDesc B k`: K-major, no swizzle, leading offset
1024, stride 128, start `B + 2048 (k / 2)`) at element `(r, kk)`, `r < 128` the A row of the read
(`.ws` with M = 64: shared row `r % 64`), `kk < 16`, byte `z < 2`, is at
`B + 2048 (k / 2) + 16 (r % 64) + 1024 (kk / 8) + 2 (kk % 8) + z` (`prob_addr`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.MmaFoot
open PTX

/-- **The address of an A byte of a PV MMA.** -/
theorem prob_addr {s : TcMma.OperandSpec} (hD : s.descriptor = pvD) {B k : Nat}
    (hs : s.a = probDesc B k) (haT : s.aTmem = none) {r kk z : Nat} {l : Loc}
    (hkk : kk < 16) (hz : z < 2) (h : s.byteLoc .a (2 * (r * 16 + kk) + z) = some l) :
    l.addr = B + 2048 * (k / 2) + 16 * (r % 64) + 1024 * (kk / 8) + 2 * (kk % 8) + z := by
  unfold TcMma.OperandSpec.byteLoc at h
  simp only [hD, pvD, TcMma.Operand.extent, TcMma.Operand.major, CtaGroup.size, hs, haT,
    TcMma.Kind.k, TcMma.Kind.width] at h
  have hv := pvD_valid
  simp only [pvD] at hv
  simp [hv] at h
  obtain ⟨hrow, h⟩ := h
  obtain ⟨a, hba, h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := (Option.some.inj h).symm
  have h1 := TcShared.byteAddress_none_eq rfl hba
  simp only [TcShared.linear, TcShared.Swizzle.sectors, probDesc, ↓reduceIte] at h1
  show a = _
  rw [h1]
  omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.MmaFoot
end

public section
-- Merged from PvBTile.lean
/-! # The geometry of the value tile a PV MMA reads

B byte `32 col + 2 kk + z` of PV MMA `k'` (column `col < 256`, element `kk < 16`, byte `z < 2`) is
the swizzled linear byte of token `16 (k' / 2) + kk`, feature `256 (k' % 2) + col` of the tile at
`B` (`pv_b_loc`: MN-major, 128-byte swizzle, leading offset 8192, stride 1024, start
`B + 2048 (k' / 2) + 32768 (k' % 2)`: the layout of the key tile read the other way). Its place in
the dequantizer's chunks is `pv_b_addr`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.QueryTile
open PTX MmaFoot

/-- **The location of a PV MMA's B byte.** -/
theorem pv_b_loc {s : TcMma.OperandSpec} (hD : s.descriptor = pvD) {B k col kk z : Nat}
    (hs : s.b = valueDesc B k) (hc : col < 256) (hkk : kk < 16) (hz : z < 2) :
    s.byteLoc .b (32 * col + 2 * kk + z) =
      some ⟨.shared, s.lowCta, TensorSwizzle.offset .b128 0
        (linear B (16 * (k / 2) + kk) (256 * (k % 2) + col) z)⟩ := by
  have hv := pvD_valid
  unfold TcMma.OperandSpec.byteLoc
  simp only [hD, pvD, TcMma.Operand.extent, TcMma.Operand.major, CtaGroup.size, hs,
    TcMma.Kind.k, TcMma.Kind.width] at hv ⊢
  have h1 : (32 * col + 2 * kk + z) / 32 = col := by omega
  simp [hv, h1, TcShared.byteAddress, TcShared.linear, TcShared.Swizzle.sectors, valueDesc,
    linear, pvDelta, TcShared.Swizzle.offset]
  refine ⟨hc, ?_⟩
  have h2 : (32 * col + 2 * kk + z) % 2 ≤ 1 := by omega
  simp only [h2, hc, ↓reduceIte, Option.bind_some]
  congr 3
  omega

/-- **A PV MMA's B byte is a byte of a dequantizer chunk**: the byte `2 (F % 8) + z` of the chunk
`(ks, F / 64)` of lane `8 kk + F % 64 / 8`, `ks = k' / 2`, `F = 256 (k' % 2) + col` the feature. -/
theorem pv_b_addr {Bt k col kk z : Nat} (hB : Bt % 1024 = 0) (hkk : kk < 16) (hz : z < 2) :
    TensorSwizzle.offset .b128 0 (linear Bt (16 * (k / 2) + kk) (256 * (k % 2) + col) z) =
      Bt + MemRow.dqChunk (8 * kk + (256 * (k % 2) + col) % 64 / 8) (k / 2)
        ((256 * (k % 2) + col) / 64) + (2 * ((256 * (k % 2) + col) % 8) + z) := by
  have h := dq_swz (Bt := Bt) (y := 16 * (k / 2) + kk) (s := (256 * (k % 2) + col) / 64)
    (c := (256 * (k % 2) + col) % 64 / 8) (w := 2 * ((256 * (k % 2) + col) % 8) + z) hB
    (by omega) (by omega)
  rw [show 8 * ((16 * (k / 2) + kk) % 16) + (256 * (k % 2) + col) % 64 / 8 =
    8 * kk + (256 * (k % 2) + col) % 64 / 8 by omega,
    show (16 * (k / 2) + kk) / 16 = k / 2 by omega] at h
  rw [← h]
  congr 1
  simp only [linear]
  omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.QueryTile
end

public section
-- Merged from PvCellGeom.lean
/-! # The cell of a PV result

A written cell of a PV MMA (M 64, N 256, `.ws`, two column blocks, D at `128 b`, `b < 2`) for
output `(row, col)` is lane `row + 64 (col / 128)`, column `128 b + col % 128` (`pv_cell_geom`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.MmaFoot
open PTX

noncomputable section

/-- **The geometry of a PV result cell.** -/
theorem pv_cell_geom {s : TcMma.OperandSpec} (hD : s.descriptor = pvD) {b row col : Nat}
    (hb : b < 2) {cell : TcMma.Cell}
    (h : TcMma.writeCell s (128 * b) [0, 0, 0, 0] row col = some cell) :
    row < 64 ∧ col < 256 ∧ cell.lane = row + 64 * (col / 128) ∧
      cell.column = 128 * b + col % 128 := by
  have hr : TcMma.resultCell s (128 * b) row col = some cell := by
    simp only [TcMma.writeCell] at h
    split at h
    · cases h
    · cases hr : TcMma.resultCell s (128 * b) row col with
      | none => simp [hr] at h
      | some c =>
        simp only [hr, Option.bind_eq_bind, Option.bind_some] at h
        cases hw : ([0, 0, 0, 0] : List Nat)[((row / (s.descriptor.m /
          s.descriptor.group.size)) * 128 + c.lane) / 32]? <;>
          simp only [hw, Option.bind_none, Option.bind_some, reduceCtorEq] at h
        split at h
        · exact (Option.some.inj h) ▸ rfl
        · cases h
  simp only [TcMma.resultCell, hD, pvD] at hr
  split at hr
  · rename_i hok
    obtain ⟨-, -, hrow, hcol, -⟩ := hok
    simp only [TcMma.columnBlocks, TcMma.halfDatapath] at hr hrow hcol
    simp at hr hrow hcol
    have hs : (CtaGroup.one).size = 1 := rfl
    simp only [hs, show ¬ (64 = 128 * 1) by decide, ↓reduceIte, Nat.div_one,
      Option.some.injEq] at hr
    subst hr
    refine ⟨hrow, hcol, ?_, ?_⟩
    · simp only [show 128 / 64 = 2 by decide, Nat.mod_eq_of_lt hrow]
    · simp only [show 128 / 64 = 2 by decide]
      omega
  · cases hr

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.MmaFoot
end

public section
-- Merged from QkAEx.lean
/-! # Every A byte of a QK MMA has a Tensor Memory cell

QK MMA `k` (A at column `256 + 8 k`, M 64, `.ws`, 128 rows of 32 bytes) has for each byte
`index < 4096` of its A operand the cell of `qk_aCell_cell` and byte `index % 4` of its word. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmemRow
open PTX

/-- **The A cell of byte `index < 4096` of a QK MMA exists**, with byte position `index % 4`. -/
theorem qk_aCell_ex {L : Launch} {g : Nat} {s : TcMma.OperandSpec} {k index : Nat}
    (hk : k < 16) (hs : MmaOps L g s (some (256 + 8 * k)) qkIdesc) (hi : index < 4096) :
    ∃ cell, TcMma.aCell s index = some (cell, index % 4) := by
  obtain ⟨ha, hd, -⟩ := hs
  have hq := qk_desc
  have ho := qk_desc_ok
  rw [hd] at hq ho
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at hq ho
  obtain ⟨hm, hn, hg, hh, hb, hw, hrows⟩ := hq
  obtain ⟨hv, -, -⟩ := ho
  have h1 : (256 + 8 * k) % 2 ^ 16 = 256 + 8 * k := Nat.mod_eq_of_lt (by omega)
  have h2 : (256 + 8 * k) / 2 ^ 16 = 0 := Nat.div_eq_of_lt (by omega)
  simp only [TcMma.aCell, ha, Option.bind_some, hw, hm, hg, hh, hrows, Nat.div_one, h1, h2]
  split
  · exact ⟨_, by
      have : index % 32 % 4 = index % 4 := by omega
      rw [this]⟩
  · rename_i hn
    exfalso
    apply hn
    have hws : s.descriptor.ws = true := by rw [MmaFoot.qkD_eq hd]; rfl
    exact ⟨hv, by omega, by omega, .inr (.inr ⟨hws, by omega, trivial⟩)⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmemRow
end

public section
-- Merged from QkCellGeom.lean
/-! # The cell of a QK result

A written cell of a QK MMA (M 64, N 128, `.ws`, two column blocks, D at 400) for output
`(row, col)` is lane `row + 64 (col / 64)`, column `400 + col % 64`; the A row of the output is
that lane (`qk_cell_geom`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.MmaFoot
open PTX

noncomputable section

/-- **The geometry of a QK result cell.** -/
theorem qk_cell_geom {s : TcMma.OperandSpec} (hD : s.descriptor = qkD) {row col : Nat}
    {cell : TcMma.Cell} (h : TcMma.writeCell s 400 [0, 0, 0, 0] row col = some cell) :
    row < 64 ∧ col < 128 ∧ cell.lane = row + 64 * (col / 64) ∧ cell.column = 400 + col % 64 ∧
      TcMma.operandRow s.descriptor row col = cell.lane := by
  have hr : TcMma.resultCell s 400 row col = some cell := by
    simp only [TcMma.writeCell] at h
    split at h
    · cases h
    · cases hr : TcMma.resultCell s 400 row col with
      | none => simp [hr] at h
      | some c =>
        simp only [hr, Option.bind_eq_bind, Option.bind_some] at h
        cases hw : ([0, 0, 0, 0] : List Nat)[((row / (s.descriptor.m /
          s.descriptor.group.size)) * 128 + c.lane) / 32]? <;>
          simp only [hw, Option.bind_none, Option.bind_some, reduceCtorEq] at h
        split at h
        · exact (Option.some.inj h) ▸ rfl
        · cases h
  simp only [TcMma.resultCell, hD, qkD] at hr
  split at hr
  · rename_i hok
    obtain ⟨-, -, hrow, hcol, -⟩ := hok
    simp only [TcMma.columnBlocks, TcMma.halfDatapath] at hr hrow hcol
    simp at hr hrow hcol
    have hs : (CtaGroup.one).size = 1 := rfl
    simp only [hs, show ¬ (64 = 128 * 1) by decide, ↓reduceIte, Nat.div_one,
      Option.some.injEq] at hr
    subst hr
    refine ⟨hrow, hcol, ?_, rfl, ?_⟩
    · simp only [show 128 / 64 = 2 by decide, Nat.mod_eq_of_lt hrow]
    · simp only [hD, TcMma.operandRow, qkD, TcMma.columnBlocks, hs, Nat.div_one,
        Nat.mod_eq_of_lt hrow]
      simp
  · cases hr

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.MmaFoot
end

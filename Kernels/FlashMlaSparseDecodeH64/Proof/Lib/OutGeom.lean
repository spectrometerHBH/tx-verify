-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Spec
public import Kernels.FlashMlaSparseDecodeH64.Assumptions.Numerics
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MemRows.Wg0
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.TmemLoad
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.OutDest
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Origin
import Mathlib.Tactic.IntervalCases
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.OutBoxEq

public section
-- Merged from OutCol.lean
/-! # Columns of the output and the bytes of a staged pair

An output column `d < 512` is `128 w + off c + i` (warp `w < 2`, chunk `c < 4`, `i < 64`,
`off = [0, 64, 256, 320]`, `col_decomp`). The slot at column `i` and byte `z` reads byte
`(2 (i % 8) + z) % 4` of the staging word `(2 (i % 8) + z) / 4` of the 16-byte chunk `i / 8`; that
word holds the columns `2 (4 (i / 8) + el)` and the next (`col_word`), and the byte is the byte
`z` of the low column for an even `i` and of the high column for an odd one (`pair_byte`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

/-- **An output column** is a warp's, a chunk's and an index of the 64 columns. -/
theorem col_decomp {d : Nat} (hd : d < 512) :
    ∃ w c i, w < 2 ∧ c < 4 ∧ i < 64 ∧ d = 128 * w + [0, 64, 256, 320].getD c 0 + i := by
  rcases (by omega : d < 64 ∨ (64 ≤ d ∧ d < 128) ∨ (128 ≤ d ∧ d < 192) ∨ (192 ≤ d ∧ d < 256) ∨
      (256 ≤ d ∧ d < 320) ∨ (320 ≤ d ∧ d < 384) ∨ (384 ≤ d ∧ d < 448) ∨ 448 ≤ d) with
    h | h | h | h | h | h | h | h
  · exact ⟨0, 0, d, by omega, by omega, by omega, by simp⟩
  · exact ⟨0, 1, d - 64, by omega, by omega, by omega, by simp; omega⟩
  · exact ⟨1, 0, d - 128, by omega, by omega, by omega, by simp; omega⟩
  · exact ⟨1, 1, d - 192, by omega, by omega, by omega, by simp; omega⟩
  · exact ⟨0, 2, d - 256, by omega, by omega, by omega, by simp; omega⟩
  · exact ⟨0, 3, d - 320, by omega, by omega, by omega, by simp; omega⟩
  · exact ⟨1, 2, d - 384, by omega, by omega, by omega, by simp; omega⟩
  · exact ⟨1, 3, d - 448, by omega, by omega, by omega, by simp; omega⟩

/-- **The word of a slot's byte**: byte `z` of column `i` is byte `s` of the word `el` of the chunk
`i / 8`, whose low column is `i` (even `i`, `s = z`) or `i - 1` (odd `i`, `s = z + 2`). -/
theorem col_word {i z : Nat} (hz : z < 2) :
    ((2 * (i % 8) + z) % 4 = z ∧ i % 2 = 0 ∧ 2 * (4 * (i / 8) + (2 * (i % 8) + z) / 4) = i) ∨
    ((2 * (i % 8) + z) % 4 = z + 2 ∧ i % 2 = 1 ∧
      2 * (4 * (i / 8) + (2 * (i % 8) + z) / 4) + 1 = i) := by
  omega

/-- **A byte of a staged pair** (`bf16Pair`): bytes 0 and 1 of the low number, 2 and 3 of the
high one. -/
theorem pair_byte (x y : ℝ) {s : Nat} (hs : s < 4) :
    (Assumptions.bf16Pair x y).toBytes[s]? =
      some (if s < 2 then (Value.float .bf16 x, s) else (Value.float .bf16 y, s - 2)) := by
  interval_cases s <;>
    simp [Assumptions.bf16Pair, Value.toBytes, Value.bytes, Value.byteAt, FloatFmt.bytes]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from OutGeom.lean
/-! # An output slot's source byte is one staging store's word

The output tensor store of warp `w` and chunk `c` reads slot `(x, y, z)` (column, row, byte) at
`16384 w + wg0OutOff c + 128 y + 16 ((x / 8) ^^^ y % 8) + 2 (x % 8) + z` of the staging area; the
staging store `k`, element `el` of thread `t` writes the four bytes at
`16384 (t / 64) + 128 (t % 64) + 16 (k ^^^ t % 8) + wg0OutOff c' + 4 el`. When the byte `s` of the
word is the slot's byte, the thread is `64 w + y`, the chunk and the swizzled 16-byte chunk
agree, and the word is element `(2 (x % 8) + z) / 4` (`out_geom`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof

/-- **The staging word of a slot's byte.** -/
theorem out_geom {w c c' x y z t k el s : Nat} (hw : w < 2) (hc : c < 4) (hc' : c' < 4)
    (hx : x < 64) (hy : y < 64) (hz : z < 2) (ht : t < 128) (hk : k < 8) (hel : el < 4)
    (hs : s < 4)
    (h : 16384 * w + MemRow.wg0OutOff c + (128 * y + 16 * ((x / 8) ^^^ (y % 8)) +
        2 * (x % 8) + z) =
      16384 * (t / 64) + 128 * (t % 64) + 16 * (k ^^^ t % 8) + MemRow.wg0OutOff c' +
        4 * el + s) :
    t / 64 = w ∧ t % 64 = y ∧ c' = c ∧ k = x / 8 ∧ el = (2 * (x % 8) + z) / 4 ∧
      s = (2 * (x % 8) + z) % 4 := by
  have hA : (x / 8) ^^^ (y % 8) < 8 := MemRow.swz_lt (t := y) (by omega)
  have hB : k ^^^ t % 8 < 8 := MemRow.swz_lt hk
  have hcc : c' = c ∧ t / 64 = w := by
    interval_cases c <;> interval_cases c' <;> interval_cases w <;>
      simp only [MemRow.wg0OutOff, List.getD_cons_zero, List.getD_cons_succ] at h <;> omega
  obtain ⟨rfl, hw'⟩ := hcc
  have hty : t % 64 = y := by omega
  have hA' : (x / 8) ^^^ (y % 8) = k ^^^ t % 8 := by omega
  have hm : t % 8 = y % 8 := by omega
  rw [hm] at hA'
  have hk' : k = x / 8 := by
    have := congrArg (· ^^^ (y % 8)) hA'
    simpa [Nat.xor_assoc] using this.symm
  refine ⟨hw', hty, rfl, hk', ?_, ?_⟩ <;> omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from OutLdLen.lean
/-! # The output loads return 64 words

The four chunk loads of the epilogue (pcs 1201, 1361, 1519, 1676) are `.32x32b`, unreduced, of
64 registers, so their events return 64 words. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **Static check**: the epilogue's chunk loads are `.32x32b`, unreduced, of 64 registers. -/
theorem code_outLd : [1201, 1361, 1519, 1676].all (fun pc => match kernel.code[pc]? with
    | some ins => match ins.op with
      | .tcLd ds _ .s32x32b none => decide (ds.length = 64)
      | _ => false
    | none => false) = true := by
  decide +kernel

/-- **An epilogue chunk load returns 64 words.** -/
theorem outLdLen (hpre : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) {i : EvId} {e : Event}
    (he : X.get i = some e) {a : Nat} {vals : List Value} {sh : TcShape}
    (hk : e.kind = .tc (.ld a vals sh)) (hpc : e.pc ∈ [1201, 1361, 1519, 1676]) :
    vals.length = 64 := by
  have hb : L.block % 32 = 0 := by rw [hpre.block]
  obtain ⟨ins, ds, ta, sh', red, hc, hop, hl⟩ := Flow.get_tcLd_len hb hX he hk
  have h := List.all_eq_true.mp code_outLd e.pc hpc
  simp only [hc] at h
  rw [hop] at h
  cases sh' <;> cases red <;> simp at h
  rw [hl rfl (by intro s hs; cases hs)]
  exact h

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from OutWrite.lean
/-! # An in-range slot of an output store has a destination

A tile store through the output map with the origin `(x₀, 0, q, e)`, `x₀ + 64 ≤ 512`, `q < s_q`,
`e < b` (`tile_inBounds`) writes each slot `(x, y, z)` of its box (`x, y < 64`, `z < 2`):
`writeLoc` is a location (`out_writeLoc_some`), and `out_dest` names it. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX TensorDescriptor

/-- **Every in-range slot of an in-bounds output store has a destination.** -/
theorem out_writeLoc_some {s : TensorStore.Spec} {base sq b : Nat} {fill : Fill}
    {cls : AllocationClass}
    (hd : (⟨s.outer, s.descriptor⟩ : Σ n, Descriptor n) =
      ⟨3, mapO base 512 32768 (sq * 32768) sq b fill cls⟩)
    {x₀ q e : Nat} (ho : BoxOrigin s.origin [x₀, 0, q, e]) (hr : s.rows = none)
    (hx₀ : x₀ + 64 ≤ 512) (hq : q < sq) (he : e < b) {x y z : Nat} (hx : x < 64) (hy : y < 64)
    (hz : z < 2) : ∃ l, TensorStore.writeLoc s x y z = some l := by
  obtain ⟨⟨outer, desc, org, sb, rows⟩, red⟩ := s
  simp only at hd ho hr
  subst hr
  obtain ⟨slot, -, -, -, hsl⟩ := outDesc_slot hd hx hy hz
  have hob := tile_inBounds hd hx₀ hq he ho
  have hin : TensorAddress.InBounds (geometry desc) (TensorTransfer.coord desc org none slot) := by
    by_contra hn
    exact hob ⟨slot, hn⟩
  obtain ⟨rfl, hd'⟩ := Sigma.mk.inj_iff.mp hd
  cases hd'
  have hby : slot.2.2.val <
      (geometry (mapO base 512 32768 (sq * 32768) sq b fill cls)).elementBytes := by
    simp only [geometry, mapO, encodeTiled, Format.bytes]
    have := slot.2.2.isLt
    simpa [mapO, encodeTiled, Format.bytes] using this
  simp only [TensorStore.writeLoc, hsl, Option.bind_some, TensorStore.destination,
    TensorBox.globalAddress, TensorTransfer.globalAddress, TensorAddress.lookup, hby,
    and_true]
  split_ifs with hc
  · exact ⟨_, rfl⟩
  · exact absurd hin hc

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from RsLdLen.lean
/-! # The length of the rescale loads

The four chunk loads of the rescale arm (pcs 716, 817, 918, 1019) are `.32x32b`, unreduced, of 64
registers, so their events return 64 words (as the epilogue's, `outLdLen`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **Static check**: the rescale arm's chunk loads are `.32x32b`, unreduced, of 64 registers. -/
theorem code_rsLd : [716, 817, 918, 1019].all (fun pc => match kernel.code[pc]? with
    | some ins => match ins.op with
      | .tcLd ds _ .s32x32b none => decide (ds.length = 64)
      | _ => false
    | none => false) = true := by
  decide +kernel

/-- **A rescale chunk load returns 64 words.** -/
theorem rsLdLen (hpre : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) {i : EvId} {e : Event}
    (he : X.get i = some e) {a : Nat} {vals : List Value} {sh : TcShape}
    (hk : e.kind = .tc (.ld a vals sh)) (hpc : e.pc ∈ [716, 817, 918, 1019]) :
    vals.length = 64 := by
  have hb : L.block % 32 = 0 := by rw [hpre.block]
  obtain ⟨ins, ds, ta, sh', red, hc, hop, hl⟩ := Flow.get_tcLd_len hb hX he hk
  have h := List.all_eq_true.mp code_rsLd e.pc hpc
  simp only [hc] at h
  rw [hop] at h
  cases sh' <;> cases red <;> simp at h
  rw [hl rfl (by intro s hs; cases hs)]
  exact h

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

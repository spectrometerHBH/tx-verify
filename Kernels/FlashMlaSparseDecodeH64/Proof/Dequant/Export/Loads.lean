-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.DqValue
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Numeric.Dequant
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MbarRows.Dequant
import Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data.Trace
import Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data.ScaleVals
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.RoleView.Dequant
import Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Ev

public section
-- Merged from ScaleBytes.lean
/-! # The bytes of the scale word

The sixteen scale bytes of a row (`scaleWordOf`, element 0 lowest) are the bytes of the four words
the scale loads read: byte `4 w + b` is byte `b` of word `w` (`scaleWordOf_byte`). A 32-bit word
read is below `2 ^ 32` (`readWord_lt32`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX Numeric.Dequant

noncomputable section

/-- A 32-bit word a read event rebuilds to is below `2 ^ 32`. -/
theorem readWord_lt32 {e : Event} {y : Nat} (h : readWord 32 e = some y) : y < 2 ^ 32 :=
  Dequant.Data.bitsWord_lt (n := 32) (by rw [← Dequant.Data.readWord_eq]; exact h)

/-- **Byte `4 w + b` of the scale bytes of four loads is byte `b` of load `w`'s word.** -/
theorem scaleWordOf_byte {e0 e1 e2 e3 : Event} {y0 y1 y2 y3 : Nat}
    (h0 : readWord 32 e0 = some y0) (h1 : readWord 32 e1 = some y1)
    (h2 : readWord 32 e2 = some y2) (h3 : readWord 32 e3 = some y3) {w b : Nat} (hw : w < 4)
    (hb : b < 4) :
    byteAt (scaleWordOf [e0, e1, e2, e3]) (4 * w + b) = byteAt ([y0, y1, y2, y3].getD w 0) b := by
  have l0 := readWord_lt32 h0
  have l1 := readWord_lt32 h1
  have l2 := readWord_lt32 h2
  have hs : scaleWordOf [e0, e1, e2, e3] = Dequant.scWord y0 y1 y2 y3 := by
    simp only [scaleWordOf, h0, h1, h2, h3, Option.getD_some, Dequant.scWord]
  rw [hs]
  have h4 := Dequant.byteAt_scWord (w0 := y0) (w1 := y1) (w2 := y2) (w3 := y3) l0 l1 l2 b hb
  obtain ⟨c0, c1, c2, c3⟩ := h4
  interval_cases w
  · simpa using c0
  · rw [show 4 * 1 + b = 4 + b by omega]; simpa using c1
  · rw [show 4 * 2 + b = 4 + (4 + b) by omega]; simpa using c2
  · rw [show 4 * 3 + b = 4 + (4 + (4 + b)) by omega]; simpa using c3

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Loads.lean
/-! # The loads of warpgroup 2 by their pcs

An event of a lane at the pc of a raw load (`dqRawPc r s`, `ld.shared.b64`) is a read of eight
bytes, at the pc of a scale load (`dqScalePc r`, one of the four elements of a
`ld.shared.v4.b32`) a read of four bytes, unless it is an undefined-behaviour event; and the lane
is one of warps 8-11 (`dequant_loads`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow Dequant Dequant.Data

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- **A raw load by its pc**: an event of a lane at `dqRawPc r s` that is no undefined behaviour is
a read of eight bytes of a lane of warps 8-11. -/
theorem dequant_raw_load (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f) {r s : Nat}
    (hr : r < 4) (hs : s < 8) (hpc : e.pc = dqRawPc r s) :
    MbarRow.DequantAt L g e.pc ∧ ∃ a bs, e.kind = .rd a bs ∧ a.size = 8 := by
  have hrange : 2606 ≤ e.pc ∧ e.pc < 3611 := by rw [hpc]; unfold dqRawPc; split_ifs <;> omega
  obtain ⟨d, -, ⟨hpcd, hk⟩, hw1, hw2⟩ := RoleView.dequant_at hp hX hFw he hub hrange
  refine ⟨⟨hw1, hw2, hrange⟩, ?_⟩
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
  have hq : Site.pc site = dqRawPc r s := hpcd.symm.trans hpc
  cases site with
  | raw r' s' =>
    rcases hk with ⟨a, bs, hk, -, hsz⟩ | ⟨f, hk⟩
    · exact ⟨a, bs, hk, hsz⟩
    · exact absurd hk (hub f)
  | scale r' => exact absurd hq (scale_ne_raw r' ⟨r, hr⟩ ⟨s, hs⟩)
  | store r' s' => exact absurd hq (store_ne_raw r' ⟨r, hr⟩ s' ⟨s, hs⟩)
  | _ =>
    exfalso
    simp only [Site.pc] at hq
    unfold dqRawPc at hq
    split_ifs at hq <;> omega

/-- **A scale load by its pc**: an event of a lane at `dqScalePc r` that is no undefined behaviour
is a read of four bytes of a lane of warps 8-11. -/
theorem dequant_scale_load (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f) {r : Nat}
    (hr : r < 4) (hpc : e.pc = dqScalePc r) :
    MbarRow.DequantAt L g e.pc ∧ ∃ a bs, e.kind = .rd a bs ∧ a.size = 4 := by
  have hrange : 2606 ≤ e.pc ∧ e.pc < 3611 := by rw [hpc]; unfold dqScalePc; omega
  obtain ⟨d, -, ⟨hpcd, hk⟩, hw1, hw2⟩ := RoleView.dequant_at hp hX hFw he hub hrange
  refine ⟨⟨hw1, hw2, hrange⟩, ?_⟩
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
  have hq : Site.pc site = dqScalePc r := hpcd.symm.trans hpc
  cases site with
  | scale r' =>
    rcases hk with ⟨a, bs, hk, -, hsz⟩ | ⟨f, hk⟩
    · exact ⟨a, bs, hk, hsz⟩
    · exact absurd hk (hub f)
  | raw r' s' => exact absurd hq (raw_ne_scale r' ⟨r, hr⟩ s')
  | store r' s' => exact absurd hq (store_ne_scale r' ⟨r, hr⟩ s')
  | _ =>
    exfalso
    simp only [Site.pc] at hq
    unfold dqScalePc at hq
    omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

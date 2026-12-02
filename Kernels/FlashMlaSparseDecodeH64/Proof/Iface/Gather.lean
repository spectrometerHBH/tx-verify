-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Spec
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Coord
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Wg0

section

section
-- domain: consistent
public section

/-! # The cache maps, slot rows and stored coordinate words: vocabulary

The base, rows and bytes of the main and the extra cache, the map a gather of a cache has
(`gatherMap`), the physical row of a selected slot (`slotRow`), and `StoredWord`: the word an index
lane stores for position `pos` of its row is `-1` or the coordinate of the slot's row. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

/-- The number of rows (token rows of 528 bytes) of the main or extra cache. -/
@[expose]
def cacheRows (P : Params) (extra : Bool) : Nat :=
  if extra then P.extraNumBlocks * (P.extraBlockStride / 528)
  else P.numBlocks * (P.blockStride / 528)

/-- Byte `k` of row `r` of the main or extra cache, as `Pre` gives it. -/
@[expose]
def cacheByte (P : Params) (extra : Bool) (r k : Nat) : Nat :=
  if extra then (P.extraKvByte r k).val else (P.kvByte r k).val

/-- The map of the main cache (`extra = false`) or of the extra cache, with four rows. -/
@[expose]
def gatherMap (P : Params) (extra : Bool) : Σ n, TensorDescriptor.Descriptor n :=
  if extra then ⟨1, (encodeKv P.extraKvBase P.extraNumBlocks P.extraBlockStride
    P.extraKvClass).fourRows⟩
  else ⟨1, (encodeKv P.kvBase P.numBlocks P.blockStride P.kvClass).fourRows⟩

/-- The physical row of slot `j` of the main (`extra = false`) or extra cache. -/
@[expose]
def slotRow (P : Params) (e q : Nat) (extra : Bool) (j : Nat) : Nat :=
  if extra then tokenRow P.extraPage P.extraBlockStride (P.extraIdx e q j)
  else tokenRow P.page P.blockStride (P.idx e q j)

/-- A coordinate read of the TMA warp's code (a read at a pc of the role). -/
@[expose]
def tmaRd (e : Event) : Bool :=
  match e.kind with
  | .rd _ _ => decide (2165 ≤ e.pc ∧ e.pc ≤ 2330)
  | _ => false

/-- **A stored coordinate word** `z` for position `pos` of the row of query `(e, q)` of the main
(`extra = false`) or extra cache: `-1`, or the physical row of the selected slot. -/
@[expose]
def StoredWord (P : Params) (e q : Nat) (extra : Bool) (pos : Nat) (z : BitVec 64) : Prop :=
  wordInt (.bits 32 z) = -1 ∨
    (slotValid P e q extra pos ∧ wordInt (.bits 32 z) = (slotRow P e q extra pos : Int))

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- iface: GatherRowsGood producer=A status=proved domain=consistent
public section

/-! # The coordinate words of a gather

The TMA lane's gather4 loads take five coordinate words from registers it filled from the
coordinate ring (`Protocol/Shared/TmaCoord.lean`): the column origin and the four row words
(`TensorCopy.Spec.origin 0`, `TensorCopy.Spec.rows`). Which token a row word names is the
value link of the index lane's stores (the position's index word, the page arithmetic) to the
ring and to these registers, which no data machine of the tree proves yet.

`GatherRowsGood` is the exact statement of that link as the dequantizer's valid data needs it:
every gather has the column origin `0` and, for each of its four rows, either the word `-1`
(the zero fill) or the physical row of a selected slot of the cache the gather's map is. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

/-- **A good row word** of a gather `s`: `-1`, or the physical row of a selected slot of the
cache that is `s`'s map. -/
@[expose]
def GoodRow (P : Params) (s : TensorCopy.Spec) (y : Int) : Prop :=
  y = -1 ∨ ∃ e < P.b, ∃ q < P.s_q, ∃ extra j, slotValid P e q extra j ∧
    (⟨s.outer, s.descriptor⟩ : Σ n, TensorDescriptor.Descriptor n) = gatherMap P extra ∧
    y = (slotRow P e q extra j : Int)

/-- **The coordinate words of the gathers** (the leaf `noUb.dequant` is narrowed to): every
gather of a TMA lane has origin column `0` and four good row words. -/
@[expose]
def GatherRowsGood (P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g k pc a : Nat} {s : TensorCopy.Spec}, X.get (g, k) = some ⟨pc, .tensorIssue a s⟩ →
    MbarRow.TmaAt L g pc → s.origin 0 = 0 ∧
      ∃ ys : Fin 4 → Int, s.rows = some ys ∧ ∀ i, GoodRow P s (ys i)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- iface: GatherSlot producer=N status=proved domain=consistent
public section

/-! # The slot a gather row names

`GatherRowsGood` says a row word of a gather is `-1` or the row of SOME selected slot. `GatherSlot`
says which: the gather `q` of block `r` (the TMA lane's `64 r + ...` coordinate reads before it)
takes row `i` from the slot at position `4 q + i` of block `r` (`w0BlockSlot`) of the cache the
block has (`w0BlockExtra`), or is the zero fill `-1` (exactly when the slot is not selected). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

/-- **A row word of a block's slot**: `-1`, or the physical row of the slot, which is selected;
and the word of a selected slot is its row. -/
@[expose]
def SlotRowWord (P : Params) (e q : Nat) (extra : Bool) (pos : Nat) (y : Int) : Prop :=
  (y = -1 ∨ (slotValid P e q extra pos ∧ y = (slotRow P e q extra pos : Int))) ∧
    (slotValid P e q extra pos → y = (slotRow P e q extra pos : Int))

/-- **The slot of every gather row**: gather `q` of block `r` has column origin `0`, the map of the
block's cache, and four row words, row `i` of which is `-1` or the row of the selected slot at
position `4 q + i` of the block. -/
@[expose]
def GatherSlot (P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g k pc a : Nat} {s : TensorCopy.Spec}, X.get (g, k) = some ⟨pc, .tensorIssue a s⟩ →
    MbarRow.TmaAt L g pc → ∃ q < 16, ∃ r, pc = gatherPc q ∧
      ((X.tr g).take k).countP tmaRd = 64 * r + (if q = 15 then 64 else 4 * q + 8) ∧
      s.origin 0 = 0 ∧
      (⟨s.outer, s.descriptor⟩ : Σ n, TensorDescriptor.Descriptor n) =
        gatherMap P (w0BlockExtra P (w0Batch L g) r) ∧
      ∃ ys : Fin 4 → Int, s.rows = some ys ∧ ∀ i : Fin 4,
        SlotRowWord P (w0Batch L g) (w0Query L g) (w0BlockExtra P (w0Batch L g) r)
          (w0BlockSlot P (w0Batch L g) r (4 * q + i.val)) (ys i)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

end

section

public section

/-! # The stored coordinate word, with its converse

`StoredWord` says the word an index lane stores for a position is `-1` or the row of the selected
slot. `StoredWordFull` adds the converse: a selected slot's word is its row (not the zero fill
`-1`), which the value link of the scores needs. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

/-- **A stored coordinate word, exactly**: `StoredWord`, and the word of a selected slot is its
physical row. -/
@[expose]
def StoredWordFull (P : Params) (e q : Nat) (extra : Bool) (pos : Nat) (z : BitVec 64) : Prop :=
  StoredWord P e q extra pos z ∧
    (slotValid P e q extra pos → wordInt (.bits 32 z) = (slotRow P e q extra pos : Int))

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

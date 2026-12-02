-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Spec
public import Kernels.TmlFa4Fwd.Proof.Lib.Arith32
public import Lemmas.Arith.MixedRadix
public import Lemmas.Arith.WarpPrefix
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide.Normalize.BitVec

public section

/-! # Consolidated geometry, schedule, and tensor-map lemmas for `TmlFa4Fwd` (Flow-free) -/

/-! ## From Lib/InputMap.lean -/
namespace PTX.Kernels.TmlFa4Fwd

open TensorDescriptor
noncomputable section

/-- The rank-three input coordinates are column, absolute packed row and head. -/
@[expose]
def inputCoordinate (col row head : Nat) : Fin 3 → Int := ![(col : Int), (row : Int), (head : Int)]

private def packedInput (base cols rows heads : Nat) : TensorAddress.Geometry 3 :=
  ⟨base, 2, ![cols, rows, heads], ![2, 2 * cols * heads, 2 * cols]⟩

private theorem packedInput_lookup (base cols rows heads col row head byte : Nat) :
    TensorAddress.lookup (packedInput base cols rows heads) (inputCoordinate col row head) byte =
      if (col < cols ∧ row < rows ∧ head < heads) ∧ byte < 2 then
        some (base + 2 * ((row * heads + head) * cols + col) + byte)
      else none := by
  have hb : TensorAddress.InBounds (packedInput base cols rows heads)
      (inputCoordinate col row head) ↔ col < cols ∧ row < rows ∧ head < heads := by
    constructor
    · intro h
      exact ⟨by simpa [packedInput, inputCoordinate] using (h 0).2,
        by simpa [packedInput, inputCoordinate] using (h 1).2,
        by simpa [packedInput, inputCoordinate] using (h 2).2⟩
    · intro h axis
      fin_cases axis <;> simp [packedInput, inputCoordinate, h.1, h.2.1, h.2.2]
  have haddr :
      TensorAddress.byteAddress (packedInput base cols rows heads) (inputCoordinate col row head)
        byte = base + 2 * ((row * heads + head) * cols + col) + byte := by
    unfold TensorAddress.byteAddress
    rw [Fin.sum_univ_three]
    change base + ((col : Int).toNat * 2 + (row : Int).toNat * (2 * cols * heads) +
      (head : Int).toNat * (2 * cols)) + byte = _
    simp only [Int.toNat_natCast]
    ring
  unfold TensorAddress.lookup
  by_cases h : (col < cols ∧ row < rows ∧ head < heads) ∧ byte < 2
  · rw [ite_eq_left ⟨hb.mpr h.1, h.2⟩, ite_eq_left h, haddr]
  · rw [ite_eq_right (fun ht => h ⟨hb.mp ht.1, ht.2⟩), ite_eq_right h]

/-- Exact lookup for any nonnegative coordinates of the packed Q descriptor. -/
theorem qLookup_eq (p : Params) (col row head byte : Nat) :
    TensorAddress.lookup (geometry p.qMap) (inputCoordinate col row head) byte =
      if (col < 128 ∧ row < p.totalQ ∧ head < p.heads) ∧ byte < 2 then
        some ((p.qLoc row head col).at byte).addr else none :=
  packedInput_lookup p.qBase 128 p.totalQ p.heads col row head byte

/-- Exact lookup for the packed bias, including its 128 rows after the last packed query. -/
theorem biasLookup_eq (p : Params) (col row head byte : Nat) :
    TensorAddress.lookup (geometry p.biasMap) (inputCoordinate col row head) byte =
      if (col < 1280 ∧ row < p.totalQ + 128 ∧ head < p.heads) ∧ byte < 2 then
        some ((p.biasLoc row head col).at byte).addr else none :=
  packedInput_lookup p.biasBase 1280 (p.totalQ + 128) p.heads col row head byte

end
end PTX.Kernels.TmlFa4Fwd

/-! ## From Lib/OutputMap.lean -/
namespace PTX.Kernels.TmlFa4Fwd

open TensorDescriptor
noncomputable section

/-- Coordinates used by the rank-four output map after selecting one query sequence. -/
@[expose] def oCoordinate (p : Params) (batch head row d : Nat) : Fin 4 → Int :=
  ![(d : Int), (((2 ^ 30 - p.qLength batch : Nat) + row : Nat) : Int),
    (head : Int), (p.qOffset (batch + 1) : Int)]

theorem Pre.qOffset_mono {p : Params} {l : Launch} {m : Mem0} (hp : Pre p l m)
    {b b' : Nat} (hle : b ≤ b') (hb : b' ≤ p.batch) : p.qOffset b ≤ p.qOffset b' := by
  have h (n : Nat) (hn : b + n ≤ p.batch) : p.qOffset b ≤ p.qOffset (b + n) := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      exact Nat.le_trans (ih (by omega)) (hp.lengths (b + n) (by omega)).1
  simpa only [Nat.add_sub_of_le hle] using h (b' - b) (by omega)

theorem Pre.qOffset_le_total {p : Params} {l : Launch} {m : Mem0} (hp : Pre p l m)
    {b : Nat} (hb : b ≤ p.batch) : p.qOffset b ≤ p.totalQ :=
  hp.qOffset_mono hb (by rfl)

theorem Pre.qLength_fits {p : Params} {l : Launch} {m : Mem0} (hp : Pre p l m)
    {b : Nat} (hb : b < p.batch) : p.qLength b ≤ 2 ^ 30 := by
  have hEnd := hp.qOffset_le_total (b := b + 1) (by omega)
  obtain ⟨-, -, -, -, hTotal⟩ := hp.shape
  unfold Params.qLength
  omega

/-- A ragged-map coordinate in a valid query row reaches the ordinary packed O byte. -/
theorem outputLookup (p : Params) {batch head row d k : Nat}
    (hBase : 2 ^ 30 * (512 * p.heads) ≤ p.oBase)
    (hOffsets : p.qOffset batch ≤ p.qOffset (batch + 1))
    (hLength : p.qLength batch ≤ 2 ^ 30)
    (hEnd : p.qOffset (batch + 1) < 2 ^ 31 - 1)
    (hHead : head < p.heads) (hRow : row < p.qLength batch) (hD : d < 128) (hK : k < 4) :
    TensorAddress.lookup (geometry p.oMap) (oCoordinate p batch head row d) k =
      some ((p.oLoc (p.qOffset batch + row) head d).at k).addr := by
  have hIn : TensorAddress.InBounds (geometry p.oMap) (oCoordinate p batch head row d) := by
    intro axis
    fin_cases axis <;> simp [geometry, Params.oMap, oCoordinate] <;> omega
  unfold TensorAddress.lookup
  rw [ite_eq_left ⟨hIn, hK⟩]
  congr 1
  unfold TensorAddress.byteAddress
  rw [Fin.sum_univ_four]
  let stride := 512 * p.heads
  let shift := 2 ^ 30 - p.qLength batch + row
  let finish := p.qOffset (batch + 1)
  have hJoin : shift + finish = 2 ^ 30 + (p.qOffset batch + row) := by
    unfold shift finish Params.qLength at *
    omega
  change p.oBase - 2 ^ 30 * stride +
      ((d : Int).toNat * 4 + (shift : Int).toNat * stride +
        (head : Int).toNat * 512 + (finish : Int).toNat * stride) + k =
    p.oBase + 4 * (((p.qOffset batch + row) * p.heads + head) * 128 + d) + k
  simp only [Int.toNat_natCast]
  calc
    _ = (p.oBase - 2 ^ 30 * stride) + (shift + finish) * stride + head * 512 + d * 4 + k := by
      ring
    _ = p.oBase + (p.qOffset batch + row) * stride + head * 512 + d * 4 + k := by
      rw [hJoin, Nat.add_mul, ← Nat.add_assoc, Nat.sub_add_cancel hBase]
    _ = _ := by unfold stride; ring

/-- The shifted row reaches the ragged dimension's upper extent exactly at the end of a request.
A tail store has no destination, even when the next request has packed output rows. -/
theorem outputTailLookup (p : Params) {batch head row d k : Nat}
    (hLength : p.qLength batch ≤ 2 ^ 30) (hRow : p.qLength batch ≤ row) :
    TensorAddress.lookup (geometry p.oMap) (oCoordinate p batch head row d) k = none := by
  unfold TensorAddress.lookup
  apply ite_eq_right
  intro h
  have hAxis := (h.1 (1 : Fin 4)).2
  simp [geometry, Params.oMap, oCoordinate] at hAxis
  omega

theorem outputLookup_of_pre {p : Params} {l : Launch} {m : Mem0}
    (hp : Pre p l m) {batch head row d k : Nat} (hb : batch < p.batch)
    (hh : head < p.heads) (hr : row < p.qLength batch) (hd : d < 128) (hk : k < 4) :
    TensorAddress.lookup (geometry p.oMap) (oCoordinate p batch head row d) k =
      some ((p.oLoc (p.qOffset batch + row) head d).at k).addr := by
  have hEnd := hp.qOffset_le_total (b := batch + 1) (by omega)
  obtain ⟨-, -, -, -, hTotal⟩ := hp.shape
  exact outputLookup p hp.raggedBase (hp.lengths batch hb).1 (hp.qLength_fits hb)
    (by omega) hh hr hd hk

theorem outputTailLookup_of_pre {p : Params} {l : Launch} {m : Mem0}
    (hp : Pre p l m) {batch head row d k : Nat} (hb : batch < p.batch)
    (hr : p.qLength batch ≤ row) :
    TensorAddress.lookup (geometry p.oMap) (oCoordinate p batch head row d) k = none :=
  outputTailLookup p (hp.qLength_fits hb) hr

end
end PTX.Kernels.TmlFa4Fwd

/-! ## From Lib/OutputSlots.lean -/
namespace PTX.Kernels.TmlFa4Fwd.Epilogue
open PTX

noncomputable section

/-- Each output tile stage is issued as four 32-column subboxes. -/
@[expose] def storePc (stage : Fin 2) (subbox : Fin 4) : Nat :=
  if stage = 0 then 2963 + 2 * subbox.val else 2976 + subbox.val

@[expose] def sharedSlot (l : Launch) (g : Nat) (stage : Fin 2) (subbox : Fin 4) : Loc :=
  ⟨.shared, g / l.block, l.sharedBase + (3072 + 65536 * stage.val + 16384 * subbox.val)⟩

@[expose] def stageRow (tile : Nat) (stage : Fin 2) : Nat := 256 * tile + 128 * stage.val

/-- The specification of an output store: a subbox of a stage of a tile, through the O map. -/
@[expose] def writebackStoreSpec (p : Params) (l : Launch) (g batch head tile : Nat)
    (stage : Fin 2) (subbox : Fin 4) : TensorStore.Spec :=
  ⟨⟨3, p.oMap, oCoordinate p batch head (stageRow tile stage) (32 * subbox.val),
    sharedSlot l g stage subbox, none⟩, none⟩

end
end PTX.Kernels.TmlFa4Fwd.Epilogue

/-! ## From Lib/Schedule.lean -/
namespace PTX.Kernels.TmlFa4Fwd

/-- The number of dual-stage query tiles assigned to one request. -/
@[expose] def requestTiles (p : Params) (b : Nat) : Nat := (p.qLength b + 255) / 256

/-- Number of query tiles for requests preceding `b`, without head replication. -/
@[expose] def tilePrefix (p : Params) (b : Nat) : Nat := ∑ i ∈ Finset.range b, requestTiles p i

theorem requestTiles_mul_le (p : Params) (b : Nat) :
    requestTiles p b * 256 ≤ p.qLength b + 255 :=
  Nat.div_mul_le_self _ _

theorem requestTile_has_row {p : Params} {b tile : Nat} (ht : tile < requestTiles p b) :
    tile * 256 < p.qLength b := by
  have hm := requestTiles_mul_le p b
  omega

theorem row_in_requestTile {p : Params} {b row : Nat} (hr : row < p.qLength b) :
    row / 256 < requestTiles p b := by
  unfold requestTiles
  omega

theorem tilePrefix_succ (p : Params) (b : Nat) :
    tilePrefix p (b + 1) = tilePrefix p b + requestTiles p b := by
  exact Finset.sum_range_succ ..

/-- The cumulative Q array is the sum of its successive request lengths. -/
theorem Pre.sum_qLength {p : Params} {l : Launch} {m : Mem0} (hp : Pre p l m)
    {b : Nat} (hb : b ≤ p.batch) :
    (∑ i ∈ Finset.range b, p.qLength i) = p.qOffset b := by
  induction b with
  | zero =>
    obtain ⟨-, -, -, -, h, -⟩ := hp.shape
    simpa using h.symm
  | succ b ih =>
    rw [Finset.sum_range_succ, ih (by omega), Params.qLength,
      Nat.add_sub_of_le (hp.lengths b (by omega)).1]

/-- The padded launch grid has a CTA for every head of every valid query tile. -/
theorem Pre.tiles_fit_grid {p : Params} {l : Launch} {m : Mem0} (hp : Pre p l m) :
    tilePrefix p p.batch * p.heads ≤ l.grid := by
  have htiles : tilePrefix p p.batch * 256 ≤ p.totalQ + 255 * p.batch := by
    unfold tilePrefix
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ i ∈ Finset.range p.batch, (p.qLength i + 255) :=
        Finset.sum_le_sum fun i _ => requestTiles_mul_le p i
      _ = _ := by
        rw [Finset.sum_add_distrib, hp.sum_qLength (Nat.le_refl _)]
        simp [Params.totalQ, Nat.mul_comm]
  rw [hp.grid.2.1, Params.grid]
  exact Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le (by decide)).2 htiles)

theorem tilePrefix_mono (p : Params) : Monotone (tilePrefix p) := by
  intro a b hab
  unfold tilePrefix
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
    (fun i _ _ => Nat.zero_le (requestTiles p i))

/-- The scheduler's prefix intervals identify one request for every valid work item.
Requests with zero query rows have empty intervals. -/
theorem tileBatch_existsUnique (p : Params) {item : Nat}
    (hItem : item < tilePrefix p p.batch * p.heads) :
    ∃! b, b < p.batch ∧ tilePrefix p b * p.heads ≤ item ∧
      item < tilePrefix p (b + 1) * p.heads := by
  have existsBatch (n : Nat) (h : item < tilePrefix p n * p.heads) :
      ∃ b < n, tilePrefix p b * p.heads ≤ item ∧
        item < tilePrefix p (b + 1) * p.heads := by
    induction n with
    | zero => simp [tilePrefix] at h
    | succ n ih =>
      by_cases hh : item < tilePrefix p n * p.heads
      · obtain ⟨b, hb, hlo, hhi⟩ := ih hh
        exact ⟨b, by omega, hlo, hhi⟩
      · exact ⟨n, by omega, Nat.le_of_not_lt hh, h⟩
  obtain ⟨b, hb, hlo, hhi⟩ := existsBatch p.batch hItem
  refine ⟨b, ⟨hb, hlo, hhi⟩, ?_⟩
  intro b' hb'
  rcases Nat.lt_trichotomy b' b with h | h | h
  · have hle := Nat.mul_le_mul_right p.heads (tilePrefix_mono p (show b' + 1 ≤ b by omega))
    omega
  · exact h
  · have hle := Nat.mul_le_mul_right p.heads (tilePrefix_mono p (show b + 1 ≤ b' by omega))
    omega

/-- The LPT scheduler groups query heads by an L2 capacity of 800 key blocks.
A work tile contains two 128-row stages, so the scheduler estimates two key blocks per tile. -/
@[expose] def sectionWidth (tiles heads : Nat) : Nat :=
  min heads
    (if 32 * tiles ≤ 800 then 16 else if 16 * tiles ≤ 800 then 8
      else if 8 * tiles ≤ 800 then 4 else if 4 * tiles ≤ 800 then 2 else 1)

/-- Coordinates inside one request. Sections visit the last query tile first.
The final section uses the remaining head count as its stride. -/
@[expose] def sectionCoords (tiles heads width item : Nat) : Nat × Nat :=
  let sectionId := item / (width * tiles)
  let start := sectionId * width
  let count := min width (heads - start)
  let pos := item % (width * tiles)
  (tiles - 1 - pos / count, start + pos % count)

/-- Flat index within the request for one query tile and head. -/
@[expose] def sectionItem (tiles heads width tile head : Nat) : Nat :=
  let start := head / width * width
  let count := min width (heads - start)
  start * tiles + (tiles - 1 - tile) * count + head % width

/-- Each query tile and head belongs to the request and is recovered by the LPT decoder. -/
theorem sectionCoords_item {tiles heads width tile head : Nat}
    (hw : 0 < width) (ht : tile < tiles) (hh : head < heads) :
    sectionItem tiles heads width tile head < tiles * heads ∧
      sectionCoords tiles heads width (sectionItem tiles heads width tile head) = (tile, head) := by
  let sectionId := head / width
  let start := sectionId * width
  let count := min width (heads - start)
  let offset := head % width
  let back := tiles - 1 - tile
  have hHead : offset + start = head := Nat.mod_add_div' _ _
  have hStart : start ≤ head := by omega
  have hCount : offset < count := by
    exact Nat.lt_min.mpr ⟨Nat.mod_lt _ hw, by omega⟩
  have hCountW : count ≤ width := Nat.min_le_left _ _
  have hCountH : start + count ≤ heads := by
    have := Nat.min_le_right width (heads - start)
    omega
  have hBack : back + 1 ≤ tiles := by omega
  have hPos : back * count + offset < tiles * count := by
    have h := Nat.mul_le_mul_right count hBack
    rw [Nat.add_mul, Nat.one_mul] at h
    omega
  have hPosW : back * count + offset < width * tiles :=
    Nat.lt_of_lt_of_le hPos (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left tiles hCountW)
  have hItem : sectionItem tiles heads width tile head =
      sectionId * (width * tiles) + (back * count + offset) := by
    change (sectionId * width) * tiles + back * count + offset = _
    ring
  have hBound : sectionItem tiles heads width tile head < tiles * heads := by
    change start * tiles + back * count + offset < tiles * heads
    have h := Nat.mul_le_mul_right tiles hCountH
    rw [Nat.add_mul, Nat.mul_comm count, Nat.mul_comm heads] at h
    omega
  have ⟨hSection, hPosEq⟩ := Nat.digits_of_lt (q := sectionId) hPosW
  have ⟨hBackEq, hOffsetEq⟩ := Nat.digits_of_lt (q := back) hCount
  refine ⟨hBound, ?_⟩
  rw [hItem]
  simp only [sectionCoords, hSection, hPosEq]
  change (tiles - 1 - (back * count + offset) / count,
    start + (back * count + offset) % count) = (tile, head)
  rw [hBackEq, hOffsetEq]
  congr <;> omega

/-- Every in-range flat index decodes to an in-range coordinate and can be recovered from it. -/
theorem sectionItem_coords {tiles heads width item : Nat}
    (hw : 0 < width) (hi : item < tiles * heads) :
    let pos := sectionCoords tiles heads width item
    pos.1 < tiles ∧ pos.2 < heads ∧ sectionItem tiles heads width pos.1 pos.2 = item := by
  let sectionId := item / (width * tiles)
  let start := sectionId * width
  let count := min width (heads - start)
  let pos := item % (width * tiles)
  have ht : 0 < tiles := Nat.pos_of_ne_zero fun ht => by simp [ht] at hi
  have hwT : 0 < width * tiles := Nat.mul_pos hw ht
  have hJoin : pos + start * tiles = item := by
    simpa only [start, sectionId, pos, Nat.mul_assoc] using Nat.mod_add_div' item (width * tiles)
  have hStart : start < heads := by
    by_contra! hs
    have h := Nat.mul_le_mul_right tiles hs
    rw [Nat.mul_comm heads] at h
    omega
  have hCount : 0 < count := Nat.lt_min.mpr ⟨hw, by omega⟩
  have hPos : pos < count * tiles := by
    by_cases hWidth : width ≤ heads - start
    · rw [show count = width from Nat.min_eq_left hWidth]
      exact Nat.mod_lt _ hwT
    · have he : count + start = heads := by
        dsimp [count]
        rw [Nat.min_eq_right (by omega)]
        omega
      have h := congrArg (fun n => n * tiles) he
      rw [Nat.add_mul, Nat.mul_comm heads] at h
      omega
  let back := pos / count
  let offset := pos % count
  have hBack : back < tiles :=
    (Nat.div_lt_iff_lt_mul hCount).2 (by simpa only [Nat.mul_comm] using hPos)
  have hOffset : offset < count := Nat.mod_lt _ hCount
  have hWidth : count ≤ width := Nat.min_le_left _ _
  have hCountHead : count ≤ heads - start := Nat.min_le_right _ _
  have hOffsetWidth : offset < width := Nat.lt_of_lt_of_le hOffset hWidth
  have ⟨hSection, hHead⟩ := Nat.digits_of_lt (q := sectionId) hOffsetWidth
  change (tiles - 1 - back) < tiles ∧ start + offset < heads ∧
    sectionItem tiles heads width (tiles - 1 - back) (start + offset) = item
  refine ⟨Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega), by omega, ?_⟩
  unfold sectionItem
  change ((sectionId * width + offset) / width * width) * tiles +
    (tiles - 1 - (tiles - 1 - back)) *
      min width (heads - ((sectionId * width + offset) / width * width)) +
    (sectionId * width + offset) % width = item
  rw [hSection, hHead, Nat.sub_sub_self (Nat.le_sub_one_of_lt hBack)]
  change start * tiles + back * count + offset = item
  have h := Nat.mod_add_div' pos count
  change offset + back * count = pos at h
  omega

theorem sectionWidth_pos {tiles heads : Nat} (h : 0 < heads) :
    0 < sectionWidth tiles heads := by
  unfold sectionWidth
  apply Nat.lt_min.mpr
  refine ⟨h, ?_⟩
  split <;> try decide
  split <;> try decide
  split <;> try decide
  split <;> decide

/-- The CTA assigned to a query tile and head. -/
@[expose] def workItem (p : Params) (batch tile head : Nat) : Nat :=
  let tiles := requestTiles p batch
  tilePrefix p batch * p.heads +
    sectionItem tiles p.heads (sectionWidth tiles p.heads) tile head

/-- Every valid query row has a CTA whose scheduler coordinates select its tile and head. -/
theorem Pre.row_workItem {p : Params} {l : Launch} {m : Mem0} (hp : Pre p l m)
    {batch row head : Nat} (hb : batch < p.batch) (hr : row < p.qLength batch)
    (hh : head < p.heads) :
    let g := workItem p batch (row / 256) head
    g < l.grid ∧ tilePrefix p batch * p.heads ≤ g ∧
      g < tilePrefix p (batch + 1) * p.heads ∧
      sectionCoords (requestTiles p batch) p.heads
        (sectionWidth (requestTiles p batch) p.heads) (g - tilePrefix p batch * p.heads) =
        (row / 256, head) := by
  obtain ⟨hbound, hcoord⟩ :=
    sectionCoords_item (sectionWidth_pos (Nat.zero_lt_of_lt hh)) (row_in_requestTile hr) hh
  have hgt : workItem p batch (row / 256) head < tilePrefix p (batch + 1) * p.heads := by
    unfold workItem
    dsimp only
    rw [tilePrefix_succ, Nat.add_mul]
    exact Nat.add_lt_add_left hbound _
  have hG := Nat.mul_le_mul_right p.heads
    (tilePrefix_mono p (show batch + 1 ≤ p.batch by omega))
  refine ⟨lt_of_lt_of_le hgt (hG.trans hp.tiles_fit_grid), ?_, hgt, ?_⟩
  · exact Nat.le_add_right _ _
  · simpa [workItem] using hcoord

/-- Lane 31 carries the last request's ending offset, leaving 31 request counts per group. -/
@[expose] def groupLaneTiles (p : Params) (first lane : Nat) : Nat :=
  if lane < 31 ∧ first + lane < p.batch then requestTiles p (first + lane) else 0

/-- Prefix sums in a warp recover the batch prefix, clipping the final partial group. -/
theorem groupTiles_eq (p : Params) {first n : Nat}
    (hf : first ≤ p.batch) (hn : n ≤ 32) :
    tilePrefix p first + (∑ lane ∈ Finset.range n, groupLaneTiles p first lane) =
      tilePrefix p (min p.batch (first + min 31 n)) := by
  induction n with
  | zero => simp [Nat.min_eq_right hf]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← Nat.add_assoc, ih (by omega)]
    by_cases hLane : n < 31
    · have hm : min 31 n = n := Nat.min_eq_right (by omega)
      have hm' : min 31 (n + 1) = n + 1 := Nat.min_eq_right (by omega)
      by_cases hNext : first + n < p.batch
      · rw [hm, hm', Nat.min_eq_right (show first + n ≤ p.batch by omega),
          Nat.min_eq_right (show first + (n + 1) ≤ p.batch by omega)]
        simp [groupLaneTiles, hLane, hNext, ← Nat.add_assoc, tilePrefix_succ]
      · rw [hm, hm', Nat.min_eq_left (show p.batch ≤ first + n by omega),
          Nat.min_eq_left (show p.batch ≤ first + (n + 1) by omega)]
        simp [groupLaneTiles, hNext]
    · rw [Nat.min_eq_left (show 31 ≤ n by omega),
        Nat.min_eq_left (show 31 ≤ n + 1 by omega)]
      simp [groupLaneTiles, hLane]

theorem Pre.heads_signed {p : Params} {l : Launch} {m : Mem0} (hp : Pre p l m) :
    p.heads < 2 ^ 31 := by
  have hgrid := hp.grid.2.1
  have hGridPos := hp.grid.1
  unfold Params.grid at hgrid hGridPos
  set padded := (p.totalQ + 255 * p.batch) / 256
  have hPos : 0 < padded := Nat.pos_of_ne_zero fun h => by simp [h] at hGridPos
  have h := Nat.mul_le_mul_right p.heads (show 1 ≤ padded from hPos)
  rw [Nat.one_mul, ← hgrid] at h
  exact lt_of_le_of_lt h hp.grid.2.2

/-- All request-prefix offsets multiplied by the number of heads fit the signed scheduler word. -/
theorem Pre.prefixWork_signed {p : Params} {l : Launch} {m : Mem0} (hp : Pre p l m)
    {batch : Nat} (hb : batch ≤ p.batch) : tilePrefix p batch * p.heads < 2 ^ 31 := by
  have h := Nat.mul_le_mul_right p.heads (tilePrefix_mono p hb)
  exact lt_of_le_of_lt (h.trans hp.tiles_fit_grid) hp.grid.2.2

/-- No prefix intermediate exceeds the signed word range, including inactive lanes. -/
theorem Pre.groupWindow_signed {p : Params} {l : Launch} {m : Mem0} (hp : Pre p l m)
    {first lane : Nat} (hf : first ≤ p.batch) (hl : lane < 32) (width : Nat) :
    prefixWindow (groupLaneTiles p first) width lane < 2 ^ 31 := by
  have hsum := groupTiles_eq p hf (show (32 : Nat) ≤ 32 by decide)
  have hsigned := hp.prefixWork_signed (Nat.min_le_left p.batch (first + 31))
  have hPos : 1 ≤ p.heads := by
    have h := hp.shape.2.2.1
    simp [Params.heads]
    omega
  have h := Nat.mul_le_mul_left (tilePrefix p (min p.batch (first + 31))) hPos
  rw [Nat.mul_one] at h
  have hbound := prefixWindow_le_warp (groupLaneTiles p first) width hl
  change tilePrefix p first + (∑ lane ∈ Finset.range 32, groupLaneTiles p first lane) =
    tilePrefix p (min p.batch (first + 31)) at hsum
  omega

/-- Skipping a full group advances by 31; the clipped final group ends the scan. -/
theorem groupSkip_progress {first batch : Nat} (hf : first < batch) :
    first < min batch (first + 31) ∧ min batch (first + 31) ≤ batch := by
  exact ⟨Nat.lt_min.mpr ⟨hf, by omega⟩, Nat.min_le_left _ _⟩

/-- Passing the group-end test identifies a request inside the current group. -/
theorem groupContains_request (p : Params) {first item : Nat}
    (hLow : tilePrefix p first * p.heads ≤ item)
    (hHigh : item < tilePrefix p (min p.batch (first + 31)) * p.heads) :
    ∃! b, first ≤ b ∧ b < first + 31 ∧ b < p.batch ∧
      tilePrefix p b * p.heads ≤ item ∧ item < tilePrefix p (b + 1) * p.heads := by
  have hEnd := Nat.mul_le_mul_right p.heads (tilePrefix_mono p
    (show min p.batch (first + 31) ≤ p.batch from Nat.min_le_left _ _))
  obtain ⟨b, ⟨hb, hStart, hStop⟩, hUnique⟩ :=
    tileBatch_existsUnique p (lt_of_lt_of_le hHigh hEnd)
  have hf : first ≤ b := by
    by_contra! hn
    have h := Nat.mul_le_mul_right p.heads (tilePrefix_mono p (show b + 1 ≤ first by omega))
    omega
  have hg : b < first + 31 := by
    by_contra! hn
    have h := Nat.mul_le_mul_right p.heads (tilePrefix_mono p
      (Nat.le_trans (Nat.min_le_right p.batch (first + 31)) hn))
    omega
  exact ⟨b, ⟨hf, hg, hb, hStart, hStop⟩,
    fun b' ⟨_, _, h1, h2, h3⟩ => hUnique b' ⟨h1, h2, h3⟩⟩

/-- In the selected group, the ballot masks exactly the lanes before the selected batch. -/
theorem groupBallot_iff (p : Params) {first lane b item : Nat} (hf : first ≤ b)
    (hGroup : b < first + 31) (hb : b < p.batch) (hl : lane < 32)
    (hlo : tilePrefix p b * p.heads ≤ item)
    (hhi : item < tilePrefix p (b + 1) * p.heads) :
    (tilePrefix p first + (∑ i ∈ Finset.range (lane + 1), groupLaneTiles p first i)) *
      p.heads ≤ item ↔ first + lane < b := by
  rw [groupTiles_eq p (by omega) (by omega)]
  constructor
  · intro hEnd
    by_contra! hn
    have hi : b + 1 ≤ min p.batch (first + min 31 (lane + 1)) := by omega
    have hp := Nat.mul_le_mul_right p.heads (tilePrefix_mono p hi)
    omega
  · intro hLane
    have hi : min p.batch (first + min 31 (lane + 1)) ≤ b := by omega
    exact Nat.le_trans (Nat.mul_le_mul_right p.heads (tilePrefix_mono p hi)) hlo

end PTX.Kernels.TmlFa4Fwd

/-! ## From Lib/ScheduleCoords.lean -/
namespace PTX.Kernels.TmlFa4Fwd.Epilogue
open PTX

noncomputable section

@[expose] def sectionHead (tiles width work : Nat) : Nat := work / (width * tiles) * width

theorem sectionHead_lt {tiles heads width work : Nat} (hWork : work < tiles * heads) :
    sectionHead tiles width work < heads := by
  have hu := Nat.div_mul_le_self work (width * tiles)
  have hc : sectionHead tiles width work * tiles ≤ work := by
    simpa only [sectionHead, Nat.mul_assoc] using hu
  by_contra! h
  have H := Nat.mul_le_mul_right tiles h
  rw [Nat.mul_comm heads] at H
  omega

@[expose] def sectionStride (tiles heads width work : Nat) : Nat :=
  min width (heads - sectionHead tiles width work)

/-- The request-relative section mapping implemented by the scalar scheduler. -/
@[expose] def assignedCoordinates (p : Params) (batch item : Nat) : Nat × Nat :=
  sectionCoords (requestTiles p batch) p.heads (sectionWidth (requestTiles p batch) p.heads)
    (item - tilePrefix p batch * p.heads)

/-- The scheduler's coordinates of a CTA's work item are in range. -/
theorem assignedCoordinates_valid {p : Params} {l : Launch} {m : Mem0} (hp : Pre p l m)
    {batch item : Nat} (hLo : tilePrefix p batch * p.heads ≤ item)
    (hHi : item < tilePrefix p (batch + 1) * p.heads) :
    256 * (assignedCoordinates p batch item).1 < p.qLength batch ∧
      (assignedCoordinates p batch item).2 < p.heads := by
  have hHeads : 0 < p.heads := by
    unfold Params.heads
    have := hp.shape.2.2.1
    omega
  have hIn : item - tilePrefix p batch * p.heads < requestTiles p batch * p.heads := by
    rw [tilePrefix_succ, Nat.add_mul] at hHi
    omega
  have hPos := sectionItem_coords (sectionWidth_pos (tiles := requestTiles p batch) hHeads) hIn
  exact ⟨Nat.mul_comm _ _ ▸ requestTile_has_row hPos.1, hPos.2.1⟩

/-- Clearing the low byte of a 32-bit value rounds it down to a multiple of 256. -/
theorem lowByteMask {x : Nat} (hx : x < 2 ^ 32) :
    x &&& 4294967040 = x / 256 * 256 := by
  have hDiv : (x &&& 4294967040) / 256 = x / 256 := by
    rw [show 256 = 2 ^ 8 from rfl, Nat.and_div_two_pow]
    change x / 256 &&& (2 ^ 24 - 1) = x / 256
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)
  have hMod : (x &&& 4294967040) % 256 = 0 := by
    rw [show 256 = 2 ^ 8 from rfl, Nat.and_mod_two_pow]
    simp
  omega

end
end PTX.Kernels.TmlFa4Fwd.Epilogue

/-! ## From Lib/RowBias.lean -/
namespace PTX.Kernels.TmlFa4Fwd.Proof
open PTX
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32

theorem shl8_lt (x : BitVec 64) : (shl x 8).toNat < 2 ^ 32 := by
  unfold shl
  split
  · decide
  · simp [truncBits]; omega

/-- **A word from its sum with the row bias.** -/
theorem row_unbias {s : BitVec 64} {n : Nat} (hs : s.toNat < 2 ^ 32) (hn : n < 2 ^ 31)
    (h : addi s 1073741824 = W (2 ^ 30 + n)) : s = W n := by
  have hi : (i32 1073741824).toNat = 1073741824 := by decide
  have h2 := congrArg BitVec.toNat h
  simp only [addi] at h2
  have hr : r32 s = s := by
    apply BitVec.eq_of_toNat_eq
    simp [r32, truncBits]
    omega
  rw [toNat_W (by omega), show truncBits 32 (r32 s + i32 1073741824) =
    r32 (r32 s + i32 1073741824) from rfl, hr, toNat_r32, BitVec.toNat_add, hi] at h2
  have h3 : s.toNat = n := by omega
  exact (eq_W s).trans (congrArg W h3)

end PTX.Kernels.TmlFa4Fwd.Proof

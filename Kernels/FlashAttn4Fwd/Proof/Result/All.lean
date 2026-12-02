-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Interface.Thread
public import Kernels.FlashAttn4Fwd.Spec
public import Lemmas.Hw.Tensor.TensorAddress
public import Lemmas.Arith.MixedRadix
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Lemmas.Hw.TensorStore.StoreWrite
public import Lemmas.Exec.Execution.ShapeExecution
public import Lemmas.Kernel.IdenticalWrites
public import Lemmas.Hw.Tcgen05.MemFloat
public import Lemmas.Kernel.Goals
public import Kernels.FlashAttn4Fwd.Proof.Protocol.Handoffs

public section

/-! # The bytes of an output tensor store

A tensor store of half `hh` of stage `st` of an item (`oSpec`) has the slots `x < 64`, `y < 128`,
`k < 2` (`oSpec_slot`). Slot `(x, y, k)` reads the staging byte `stageLoc` (`oSpec_readLoc`) and,
when the item exists, writes byte `k` of O's element `(row tileRow + y, column 64 hh + x)` of
the item's batch and head (`oSpec_writeLoc`). An element byte of O lies in O (`element_in`), and
two element bytes in range are one byte only when their indices agree (`element_inj`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX TensorDescriptor PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Result

variable {P : Params} {L : Launch}

/-- **Two element bytes in range are one byte only when their indices agree.** -/
theorem element_inj {base rows b1 h1 r1 d1 k1 b2 h2 r2 d2 k2 : Nat} (hh1 : h1 < P.h)
    (hr1 : r1 < rows) (hd1 : d1 < 128) (hk1 : k1 < 2) (hh2 : h2 < P.h) (hr2 : r2 < rows)
    (hd2 : d2 < 128) (hk2 : k2 < 2)
    (he : (elementLoc P base rows b1 h1 r1 d1).at k1 = (elementLoc P base rows b2 h2 r2 d2).at k2) :
    b1 = b2 ∧ h1 = h2 ∧ r1 = r2 ∧ d1 = d2 ∧ k1 = k2 := by
  simp only [elementLoc, Loc.at, Loc.mk.injEq, true_and] at he
  generalize hq1 : (b1 * rows + r1) * P.h + h1 = q1 at he
  generalize hq2 : (b2 * rows + r2) * P.h + h2 = q2 at he
  obtain ⟨ha, rfl⟩ := Nat.digits_of_eq (n := 2) hk1 hk2 (by omega : (q1 * 128 + d1) * 2 + k1 =
    (q2 * 128 + d2) * 2 + k2)
  obtain ⟨hq, rfl⟩ := Nat.digits_of_eq hd1 hd2 ha
  subst hq
  obtain ⟨hr, rfl⟩ := Nat.digits_of_eq hh1 hh2 (hq1.trans hq2.symm)
  obtain ⟨rfl, rfl⟩ := Nat.digits_of_eq hr1 hr2 hr
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **An element byte of O lies in O.** -/
theorem element_in {batch head row d k : Nat} (hb : batch < P.b) (hh : head < P.h)
    (hr : row < P.sq) (hd : d < 128) (hk : k < 2) :
    P.oBase ≤ ((elementLoc P P.oBase P.sq batch head row d).at k).addr ∧
      ((elementLoc P P.oBase P.sq batch head row d).at k).addr < P.oBase + tensorBytes P P.sq := by
  simp only [elementLoc, Loc.at, tensorBytes]
  have h1 : ((batch * P.sq + row) * P.h + head) * 128 + d < P.b * P.sq * P.h * 128 := by
    have e1 : batch * P.sq + row < P.b * P.sq := by
      calc batch * P.sq + row < batch * P.sq + P.sq := by omega
        _ = (batch + 1) * P.sq := by ring
        _ ≤ P.b * P.sq := Nat.mul_le_mul_right _ hb
    have e2 : (batch * P.sq + row) * P.h + head < P.b * P.sq * P.h := by
      calc (batch * P.sq + row) * P.h + head < (batch * P.sq + row) * P.h + P.h := by omega
        _ = (batch * P.sq + row + 1) * P.h := by ring
        _ ≤ P.b * P.sq * P.h := Nat.mul_le_mul_right _ e1
    omega
  have e3 : 256 * P.b * P.h * P.sq = P.b * P.sq * P.h * 128 * 2 := by ring
  omega

/-- A store's box has 64 columns. -/
theorem oSpec_count {g j st hh : Nat} :
    TensorTile.count (oSpec P L g j st hh).descriptor.box 0 = 64 := by
  simp [TensorTile.count, TensorTile.step, oSpec, FlashAttn4Fwd.mapO, encodeTiled]

/-- A store's box has 128 rows. -/
theorem oSpec_rows {g j st hh : Nat} :
    TensorTile.rows (oSpec P L g j st hh).descriptor.box = 128 := by
  simp [TensorTile.rows, TensorTile.rowsOf, TensorTile.count, TensorTile.step, oSpec,
    FlashAttn4Fwd.mapO, encodeTiled]

/-- The element indices of column `x` of row `y` of the O map's box. -/
theorem oBox_indexOf {x y : Nat} (hy : y < 128) :
    TensorTile.indexOf oBox x y = ![x, y, 0, 0] := by
  funext a
  have : y / 128 = 0 := Nat.div_eq_of_lt hy
  fin_cases a <;> simp [TensorTile.indexOf, TensorTile.unflatten, TensorTile.count,
    TensorTile.step, oBox, Nat.mod_eq_of_lt hy, this] <;> rfl

/-- The slot of a store's selected byte `(x, y, k)`, which is in range. -/
theorem oSpec_slotAt {g j st hh x y k : Nat} (hx : x < 64) (hy : y < 128) (hk : k < 2) :
    TensorTransfer.slotAt (oSpec P L g j st hh).descriptor x y k =
      some ⟨⟨x, by rw [oSpec_count]; exact hx⟩, ⟨y, by rw [oSpec_rows]; exact hy⟩, ⟨k, hk⟩⟩ := by
  unfold TensorTransfer.slotAt
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd hk h3
  · exact absurd (by rw [oSpec_rows]; exact hy) h2
  · exact absurd (by rw [oSpec_count]; exact hx) h1

/-- The tensor coordinate of element `(x, y)` of a store's box. -/
theorem oOrigin_coord {g j st hh x y : Nat} (hy : y < 128) :
    TensorTile.coord oBox (oOrigin L g j st hh) (TensorTile.indexOf oBox x y) =
      ![((64 * hh + x : Nat) : Int), ((tileRow L g j st + y : Nat) : Int),
        ((tileHead L g j : Nat) : Int), ((tileBatch L g j : Nat) : Int)] := by
  rw [oBox_indexOf hy]
  funext a
  fin_cases a <;> simp [TensorTile.coord, TensorTile.step, oBox, oOrigin]

/-- The tensor coordinate of a store's slot `(x, y, k)`. -/
theorem oSpec_coord {g j st hh x y k : Nat} (hx : x < 64) (hy : y < 128) (hk : k < 2) :
    TensorTransfer.coord (oSpec P L g j st hh).descriptor (oSpec P L g j st hh).origin
        (oSpec P L g j st hh).rows
        ⟨⟨x, by rw [oSpec_count]; exact hx⟩, ⟨y, by rw [oSpec_rows]; exact hy⟩, ⟨k, hk⟩⟩ =
      ![((64 * hh + x : Nat) : Int), ((tileRow L g j st + y : Nat) : Int),
        ((tileHead L g j : Nat) : Int), ((tileBatch L g j : Nat) : Int)] := by
  simp only [TensorTransfer.coord, TensorTransfer.index]
  exact oOrigin_coord hy

/-- The O map's address of byte `k` of element `(batch, head, row, d)` in range. -/
theorem o_lookup {batch head row d k : Nat} (hb : batch < P.b) (hh : head < P.h)
    (hr : row < P.sq) (hd : d < 128) (hk : k < 2) :
    TensorAddress.lookup (geometry (FlashAttn4Fwd.mapO P.oBase P.sq P.h P.b P.oFill P.oClass))
      ![((d : Nat) : Int), ((row : Nat) : Int), ((head : Nat) : Int), ((batch : Nat) : Int)] k =
      some ((elementLoc P P.oBase P.sq batch head row d).at k).addr := by
  apply (TensorAddress.lookup_some_iff _ _ _ _).mpr
  refine ⟨fun axis => ?_, hk, ?_⟩
  · fin_cases axis <;> simp [geometry, FlashAttn4Fwd.mapO, encodeTiled] <;> omega
  · unfold TensorAddress.byteAddress
    rw [Fin.sum_univ_four]
    show _ = P.oBase + ((d : Int).toNat * 2 + (row : Int).toNat * (256 * P.h) +
      (head : Int).toNat * 256 + (batch : Int).toNat * (256 * P.h * P.sq)) + k
    simp only [Int.toNat_natCast, elementLoc, Loc.at]
    ring

/-- **The global byte a store's slot writes**: byte `k` of O's element `(tileRow + y, 64 hh + x)`
of the item's batch and head, when they are in range. -/
theorem oSpec_writeLoc {g j st hh x y k : Nat} (hx : x < 64) (hy : y < 128) (hk : k < 2)
    (hhh : hh < 2) (hrow : tileRow L g j st + y < P.sq) (hhead : tileHead L g j < P.h)
    (hbatch : tileBatch L g j < P.b) :
    TensorStore.writeLoc (oSpec P L g j st hh) x y k = some ((elementLoc P P.oBase P.sq
      (tileBatch L g j) (tileHead L g j) (tileRow L g j st + y) (64 * hh + x)).at k) := by
  unfold TensorStore.writeLoc
  rw [oSpec_slotAt hx hy hk]
  simp only [Option.bind_some, TensorStore.destination, TensorBox.globalAddress,
    TensorTransfer.globalAddress]
  erw [oSpec_coord hx hy hk]
  erw [o_lookup hbatch hhead hrow (by omega) hk]
  rfl

/-- **A store's selected bytes** are `x < 64`, `y < 128`, `k < 2`. -/
theorem oSpec_slot {g j st hh x y k : Nat} {l : Loc}
    (hl : TensorStore.writeLoc (oSpec P L g j st hh) x y k = some l) :
    x < 64 ∧ y < 128 ∧ k < 2 := by
  unfold TensorStore.writeLoc at hl
  obtain ⟨slot, hs, -⟩ := Option.bind_eq_some_iff.mp hl
  unfold TensorTransfer.slotAt at hs
  split_ifs at hs with h1 h2 h3
  rw [oSpec_count] at h1
  rw [oSpec_rows] at h2
  exact ⟨h1, h2, h3⟩

/-- **The staging byte a store's slot reads.** -/
theorem oSpec_readLoc {g j st hh x y k : Nat} (hx : x < 64) (hy : y < 128) (hk : k < 2) :
    TensorStore.readLoc (oSpec P L g j st hh) x y k =
      some (stageLoc L (ctaOf L g) st hh x y k) := by
  unfold TensorStore.readLoc
  rw [oSpec_slotAt hx hy hk]
  rfl

end Result

end

end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The output values are the attention

An online softmax of an output row (`SoftmaxRun`) over the `sk / 128` key blocks, visited last
first, ends with the base-2 softmax average of `V` over all `sk` keys (`Numeric.softmax_final`):
the ratio of its final accumulator and row sum is `attn` (`run_attn`), whatever reference
exponents the run used. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX

noncomputable section

namespace Result

variable {P : Params}

/-- **The ratio of a run's final accumulator and row sum is the attention output.** -/
theorem run_attn (hsk : 0 < P.sk) (hdiv : P.sk % 128 = 0) {batch head row : Nat}
    {c l : Nat → ℝ} {O : Nat → Nat → ℝ} (hr : SoftmaxRun P batch head row c l O) {d : Nat}
    (hd : d < 128) :
    O (kvBlocks P - 1) d / l (kvBlocks P - 1) = attn P batch head row d := by
  have hn : 0 < kvBlocks P := by
    unfold kvBlocks
    omega
  have hkeys : 128 * kvBlocks P = P.sk := by
    unfold kvBlocks
    omega
  have h := Numeric.softmax_final (n := kvBlocks P) (b := 128) (s := score P batch head row)
    (v := fun k => P.v batch head k d) (sc := P.scale) (c := c) (O := fun τ => O τ d) (l := l) hn
    (by simpa [visitKey] using hr.acc0 d hd) (fun τ hτ => hr.accStep τ hτ d hd)
    (by simpa [visitKey] using hr.sum0) hr.sumStep
  rw [hkeys] at h
  exact h

end Result

end

end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The writes of the output

Every write of a global byte is a tensor store's slot write (`WriteFacts.global`), and every
tensor store is a store lane's store of half `hh` of stage `st` of an existing item `j`
(`StoreFacts.spec`), whose slot `(x, y, k)` writes byte `k` of O's element
`(tileRow + y, 64 hh + x)` of the item's batch and head (`slot_write`). So every global write is
inside O (`writes_within_output`), and a global byte outside O has no writer (`frame`).

Each tile is written by the cluster and item the schedule assigns (`tile_store`): element
`(batch, head, row, d)` is in work item `w = (batch · h + head) · blocks + row / 512`, item
`w / G` of cluster `w % G`, stage `row % 512 / 256` of the CTA of rank `row % 256 / 128`; that
CTA's store lane 0 exited, so it issued the stage's store of half `d / 64` (`StoreFacts.issued`).
Every other write of the element's byte is the same slot of a store of the same item, stage
and half by a thread of the same CTA, with the same specification (`output_writers`): the
schedule's split is injective (`ItemCoords`, `element_inj`), so the writer's item, stage, half
and CTA are the tile's. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Result

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-! ### The tiles of the schedule -/

/-- The blocks of 512 query rows cover `sq`. -/
theorem blocks_mul (hpre : Pre P L mem0) : 512 * P.blocks = P.sq := by
  have := hpre.sqDiv512
  unfold Params.blocks
  omega

/-- **An existing item's tile is in range**: its batch, head and rows. -/
theorem tile_lt (hpre : Pre P L mem0) (hco : ItemCoords P L) {g j : Nat}
    (hj : workOf L g j < totOf L) :
    tileBatch L g j < P.b ∧ tileHead L g j < P.h ∧ tileBlock L g j < P.blocks := by
  obtain ⟨htot, -, hc⟩ := hco
  rw [htot] at hj
  have hB : 0 < P.blocks := by
    have := blocks_mul hpre
    have := hpre.sqPos
    omega
  simp only [tileBatch, tileHead, tileBlock, hc _ hj]
  exact TileDecomp.split_lt hB hpre.hPos hj

/-- The rows of a stage of an existing item are rows of O. -/
theorem row_lt (hpre : Pre P L mem0) (hco : ItemCoords P L) {g j st y : Nat}
    (hj : workOf L g j < totOf L) (hst : st < 2) (hy : y < 128) : tileRow L g j st + y < P.sq := by
  have hm := (tile_lt hpre hco hj).2.2
  have hb := blocks_mul hpre
  have hr : rankOf L g < 2 := by rw [rankOf_eq hpre]; exact Nat.mod_lt _ (by decide)
  unfold tileRow
  omega

/-- The four store sites are distinct instructions. -/
theorem tma_pc_inj : ∀ st hh st' hh' : Fin 2,
    Store.Site.pc (.tma st hh) = Store.Site.pc (.tma st' hh') → st = st' ∧ hh = hh' := by
  decide

/-- A store lane's tensor store depends on the lane only through its CTA. -/
theorem oSpec_cta {g g' : Nat} (h : ctaOf L g = ctaOf L g') (j st hh : Nat) :
    oSpec P L g j st hh = oSpec P L g' j st hh := by
  simp only [oSpec, oOrigin, tileRow, tileBlock, tileHead, tileBatch, workOf, clusterOf, rankOf, h]

/-! ### The global writes -/

/-- **A slot write of a tensor store**: the store is a store lane's store of half `hh` of stage
`st` of an existing item `j`, and the write is the one-byte write of byte `k` of O's element
`(tileRow + y, 64 hh + x)` of the item. -/
theorem slot_write (hpre : Pre P L mem0) (hco : ItemCoords P L)
    (hX : Consistent L kernel asms mem0 X) (hs : StoreFacts P L X) {i : EvId} {x y k : Nat}
    {a : Acc} {bs : List Byte} (hm : X.MemWrites (.async i (.write (.store x y k))) a bs) :
    ∃ pc j, ∃ st hh : Fin 2, i.1 < L.threads ∧
      X.get i = some ⟨pc, .tensorStore P.oMap (oSpec P L i.1 j st hh)⟩ ∧ warpOf L i.1 = 13 ∧
      StoreSrc L X i.1 i.2 pc (oSpec P L i.1 j st hh) st ∧ pc = Store.Site.pc (.tma st hh) ∧
      arrivals (freeBar L (ctaOf L i.1) st) ((X.tr i.1).take i.2) = j ∧
      workOf L i.1 j < totOf L ∧ x < 64 ∧ y < 128 ∧ k < 2 ∧ a.size = 1 ∧
      a.loc = (elementLoc P P.oBase P.sq (tileBatch L i.1 j) (tileHead L i.1 j)
        (tileRow L i.1 j st + y) (64 * hh + x)).at k := by
  obtain ⟨o, addr, b, -, ⟨pc, hget⟩, hloc, -, hsz, -⟩ := hm
  have hg := event_thread_lt hX hget
  obtain ⟨st, hh, h13, hsrc, hpc, rfl, hj, hspec⟩ := hs.spec hg hget
  rw [hspec] at hloc hget hsrc
  obtain ⟨hx, hy, hk⟩ := oSpec_slot hloc
  obtain ⟨hb, hhd, -⟩ := tile_lt hpre hco hj
  rw [oSpec_writeLoc hx hy hk hh.isLt (row_lt hpre hco hj st.isLt hy) hhd hb] at hloc
  exact ⟨pc, _, st, hh, hg, hget, h13, hsrc, hpc, rfl, hj, hx, hy, hk, hsz,
    (Option.some.inj hloc).symm⟩

/-- Every global write is a one-byte tensor-store slot write inside O. -/
@[expose] def WritesWithinOutput (P : Params) (X : Execution) : Prop :=
  ∀ w a bs, X.MemWrites w a bs → a.loc.space = .global →
    a.size = 1 ∧ a.loc.cta = 0 ∧ P.oBase ≤ a.loc.addr ∧
      a.loc.addr < P.oBase + tensorBytes P P.sq ∧ ∃ i x y k, w = .async i (.write (.store x y k))

/-- **Every global write is a tensor-store slot write inside O.** -/
theorem writes_within_output (hpre : Pre P L mem0) (hco : ItemCoords P L)
    (hX : Consistent L kernel asms mem0 X) (hs : StoreFacts P L X) (hw : WriteFacts L X) :
    WritesWithinOutput P X := by
  intro w a bs hm hsp
  obtain ⟨i, x, y, k, rfl⟩ := hw.global w a bs hm hsp
  obtain ⟨pc, j, st, hh, -, -, -, -, -, -, hj, hx, hy, hk, hsz, hloc⟩ :=
    slot_write hpre hco hX hs hm
  obtain ⟨hb, hhd, -⟩ := tile_lt hpre hco hj
  have hin := element_in (d := 64 * hh + x) hb hhd (row_lt hpre hco hj st.isLt hy) (by omega) hk
  rw [← hloc] at hin
  refine ⟨hsz, ?_, hin.1, hin.2, i, x, y, k, rfl⟩
  rw [hloc]
  rfl

/-- **A global byte outside O has no writer.** -/
theorem frame (hw : WritesWithinOutput P X) {l : Loc} (hs : l.space = .global)
    (hout : ¬ (l.cta = 0 ∧ P.oBase ≤ l.addr ∧ l.addr < P.oBase + tensorBytes P P.sq)) :
    ∀ w a bs, X.MemWrites w a bs → ¬ a.Covers l := by
  intro w a bs hm hc
  obtain ⟨hsp, hcta, hlo, hhi⟩ := hc
  obtain ⟨h1, h2, h3, h4, -⟩ := hw w a bs hm (hsp ▸ hs)
  rw [h1] at hhi
  exact hout ⟨hcta.trans h2, by omega, by omega⟩

/-! ### The tiles' stores -/

/-- The work item of a tile. -/
theorem tile_work (hpre : Pre P L mem0) {batch head row : Nat} (hb : batch < P.b)
    (hh : head < P.h) (hr : row < P.sq) :
    (batch * P.h + head) * P.blocks + row / 512 < P.items ∧
      ((batch * P.h + head) * P.blocks + row / 512) / P.blocks / P.h = batch ∧
      ((batch * P.h + head) * P.blocks + row / 512) / P.blocks % P.h = head ∧
      ((batch * P.h + head) * P.blocks + row / 512) % P.blocks = row / 512 := by
  have hb512 := blocks_mul hpre
  have hm : row / 512 < P.blocks := by omega
  obtain ⟨hq1, hq2⟩ := Nat.digits_of_lt (q := batch * P.h + head) hm
  obtain ⟨hh1, hh2⟩ := Nat.digits_of_lt (q := batch) hh
  refine ⟨?_, by rw [hq1, hh1], by rw [hq1, hh2], hq2⟩
  have e1 : batch * P.h + head + 1 ≤ P.b * P.h := by
    calc batch * P.h + head + 1 ≤ batch * P.h + P.h := by omega
      _ = (batch + 1) * P.h := by ring
      _ ≤ P.b * P.h := Nat.mul_le_mul_right _ hb
  calc (batch * P.h + head) * P.blocks + row / 512 < (batch * P.h + head + 1) * P.blocks := by
        have : (batch * P.h + head + 1) * P.blocks = (batch * P.h + head) * P.blocks + P.blocks :=
          by ring
        omega
    _ ≤ P.b * P.h * P.blocks := Nat.mul_le_mul_right _ e1
    _ = P.items := by unfold Params.items; ring

/-- The store lane 0 of the CTA of rank `r` of cluster `cl`. -/
theorem tile_lane (hpre : Pre P L mem0) {cl r : Nat} (hcl : cl < P.clusters) (hr : r < 2) :
    (2 * cl + r) * L.block + 416 < L.threads ∧ ctaOf L ((2 * cl + r) * L.block + 416) = 2 * cl + r ∧
      warpOf L ((2 * cl + r) * L.block + 416) = 13 ∧
      rankOf L ((2 * cl + r) * L.block + 416) = r ∧
      clusterOf L ((2 * cl + r) * L.block + 416) = cl := by
  have hblk := hpre.block
  have hcta : ctaOf L ((2 * cl + r) * L.block + 416) = 2 * cl + r := by
    simp only [ctaOf, hblk]; omega
  refine ⟨?_, hcta, ?_, ?_, ?_⟩
  · simp only [Launch.threads, hblk, hpre.grid]; omega
  · simp only [warpOf, hblk]; omega
  · rw [rankOf_eq hpre, hcta]; omega
  · rw [clusterOf_eq hpre, hcta]; omega
/-- **Each tile is written by the cluster and item the schedule assigns**: element `d` of row
`row` of head `head` of batch `batch` is slot `(x, y)` of the store of half `hh` of stage `st` of
item `j` that store lane `g` issued. -/
theorem tile_store (hpre : Pre P L mem0) (hco : ItemCoords P L)
    (hd : Complete L X) (hs : StoreFacts P L X)
    (hw : WriteFacts L X) {batch head row d : Nat} (hb : batch < P.b) (hh : head < P.h)
    (hr : row < P.sq) (hdd : d < 128) :
    ∃ g kk j, ∃ st hh : Fin 2, ∃ x y, g < L.threads ∧
      X.get (g, kk) = some ⟨Store.Site.pc (.tma st hh),
        .tensorStore P.oMap (oSpec P L g j st hh)⟩ ∧ warpOf L g = 13 ∧
      StoreSrc L X g kk (Store.Site.pc (.tma st hh)) (oSpec P L g j st hh) st ∧
      arrivals (freeBar L (ctaOf L g) st) ((X.tr g).take kk) = j ∧ workOf L g j < totOf L ∧
      x < 64 ∧ y < 128 ∧ tileBatch L g j = batch ∧ tileHead L g j = head ∧
      tileRow L g j st + y = row ∧ 64 * hh + x = d := by
  obtain ⟨htot, hG, hc⟩ := hco
  obtain ⟨hWlt, hWb, hWh, hWm⟩ := tile_work hpre hb hh hr
  generalize (batch * P.h + head) * P.blocks + row / 512 = W at hWlt hWb hWh hWm
  have hclW : W % P.clusters < P.clusters := Nat.mod_lt _ hpre.clustersPos
  obtain ⟨hgt, -, hwarp, hrank, hcl⟩ := tile_lane hpre hclW (r := row % 256 / 128) (by omega)
  generalize (2 * (W % P.clusters) + row % 256 / 128) * L.block + 416 = g at hgt hwarp hrank hcl
  have hwork : workOf L g (W / P.clusters) = W := by
    simp only [workOf, hcl, hG]
    exact Nat.mod_add_div' W P.clusters
  have hj : workOf L g (W / P.clusters) < totOf L := by rw [hwork, htot]; exact hWlt
  -- the lane exited, so it issued the store of the tile
  have hexit : ∃ pc, (X.tr g).getLast? = some ⟨pc, .exit⟩ :=
    (hd.1 g hgt).resolve_left (hw.started g hgt)
  obtain ⟨kk, a, s, hget, harr⟩ := hs.issued hgt hwarp hexit (W / P.clusters) hj
    ⟨row % 512 / 256, by omega⟩ ⟨d / 64, by omega⟩
  obtain ⟨st, hh', -, hsrc, hpc, rfl, -, hspec⟩ := hs.spec hgt hget
  obtain ⟨rfl, rfl⟩ := tma_pc_inj _ _ _ _ hpc.symm
  rw [harr] at hspec
  subst hspec
  have hcW := hc W hWlt
  refine ⟨g, kk, _, _, _, d % 64, row % 128, hgt, hget, hwarp, hsrc, harr, hj,
    Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), ?_, ?_, ?_, ?_⟩
  · simp only [tileBatch, hwork, hcW, hWb]
  · simp only [tileHead, hwork, hcW, hWh]
  · simp only [tileRow, tileBlock, hwork, hcW, hWm, hrank]
    omega
  · simp only
    omega

end Result

end

end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The memory after a complete execution

Byte `z` of output element `(batch, head, row, d)` is written by slot `(x, y, z)` of the store
that the tile's store lane issued (`tile_store`), and every write of it is that slot of a store of
the same item, stage and half by a lane of the same CTA, with the same specification
(`output_writers`). Each such store writes byte `z` of the half-precision attention output there
(`StoreValues`), so the writes are writes of the same bytes with the same value
(`SameValueWrites`), and the final memory holds the tile store's byte
(`IsFinal.of_identical_writers`), and the element reads as the attention output
(`memFloat_float`). A global byte outside O has no writer (`frame`), so the final memory holds its
launch content (`post_of`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Result

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A work item is determined by its coordinates. -/
theorem work_eq {B H w w' : Nat} (h1 : w / B / H = w' / B / H) (h2 : w / B % H = w' / B % H)
    (h3 : w % B = w' % B) : w = w' := by
  have e1 := Nat.div_add_mod w B
  have e2 := Nat.div_add_mod w' B
  have e3 := Nat.div_add_mod (w / B) H
  have e4 := Nat.div_add_mod (w' / B) H
  rw [h1, h2, e4] at e3
  rw [← e3, h3, e2] at e1
  exact e1.symm

/-- **Every write of an output byte is the same slot of a store of the tile's item**: of the
same stage and half, with the same specification, by a thread of the same CTA. -/
theorem output_writers (hpre : Pre P L mem0) (hco : ItemCoords P L)
    (hX : Consistent L kernel asms mem0 X) (hs : StoreFacts P L X) (hw : WriteFacts L X)
    {g j x y z : Nat} {st hh : Fin 2} (hgt : g < L.threads) (hj : workOf L g j < totOf L)
    (hx : x < 64) (hy : y < 128) (hz : z < 2) :
    ∀ w a bs, X.MemWrites w a bs → a.Covers ((elementLoc P P.oBase P.sq (tileBatch L g j)
        (tileHead L g j) (tileRow L g j st + y) (64 * hh + x)).at z) →
      ∃ g' kk', w = storeWrite (g', kk') x y z ∧ g' < L.threads ∧ ctaOf L g' = ctaOf L g ∧
        X.get (g', kk') = some ⟨Store.Site.pc (.tma st hh),
          .tensorStore P.oMap (oSpec P L g' j st hh)⟩ ∧
        arrivals (freeBar L (ctaOf L g') st) ((X.tr g').take kk') = j := by
  intro w a bs hm hc
  have hgl : a.loc.space = .global := hc.1.symm
  obtain ⟨i', x', y', z', rfl⟩ := hw.global w a bs hm hgl
  obtain ⟨pc', j', st', hh', hgt', hget', hwarp', hsrc', hpc', harr', hj', hx', hy', hz', hsz,
    hloc⟩ := slot_write hpre hco hX hs hm
  rw [Acc.loc_of_one hc hsz] at hloc
  obtain ⟨hb, hhd, -⟩ := tile_lt hpre hco hj
  obtain ⟨hb', hhd', -⟩ := tile_lt hpre hco hj'
  obtain ⟨e1, e2, e3, e4, rfl⟩ := element_inj hhd (row_lt hpre hco hj st.isLt hy) (by omega) hz
    hhd' (row_lt hpre hco hj' st'.isLt hy') (by omega) hz' hloc
  -- the work items agree
  obtain ⟨htot, hG, hcs⟩ := hco
  have hW := hcs _ (htot ▸ hj)
  have hW' := hcs _ (htot ▸ hj')
  simp only [tileBatch, tileHead, tileRow, tileBlock, hW, hW'] at e1 e2 e3
  have hr := rankOf_eq hpre g
  have hr' := rankOf_eq hpre i'.1
  have hrl : ctaOf L g % 2 < 2 := Nat.mod_lt _ (by decide)
  have hrl' : ctaOf L i'.1 % 2 < 2 := Nat.mod_lt _ (by decide)
  rw [hr] at e3
  rw [hr'] at e3
  generalize hmw : workOf L g j % P.blocks = m at e3
  generalize hmw' : workOf L i'.1 j' % P.blocks = m' at e3
  have hst : st = st' := Fin.ext (by omega)
  have hyy : y = y' := by omega
  have hrk : ctaOf L g % 2 = ctaOf L i'.1 % 2 := by omega
  have hmm : m = m' := by omega
  have hhh : hh = hh' := Fin.ext (by omega)
  have hxx : x = x' := by omega
  subst hst hyy hhh hxx
  have hww : workOf L g j = workOf L i'.1 j' := work_eq e1 e2 (by rw [hmw, hmw', hmm])
  -- the cluster, the item and the CTA agree
  have hcl := clusterOf_lt hpre hgt
  have hcl' := clusterOf_lt hpre hgt'
  simp only [workOf, hG] at hww
  obtain ⟨rfl, hcc⟩ := Nat.digits_of_eq hcl hcl' (by rw [Nat.add_comm, hww, Nat.add_comm])
  rw [clusterOf_eq hpre, clusterOf_eq hpre] at hcc
  have hcta : ctaOf L g = ctaOf L i'.1 := by omega
  subst hpc'
  exact ⟨i'.1, i'.2, rfl, hgt', hcta.symm, hget', harr'⟩

/-- **The final memory of a complete execution is the specified output**, from the output's
writes and their values (`StoreValues`). -/
theorem post_of (hpre : Pre P L mem0) (hco : ItemCoords P L)
    (hX : Consistent L kernel asms mem0 X) (hd : Complete L X) (hs : StoreFacts P L X)
    (hw : WriteFacts L X) (hv : StoreValues P L X) {m : FinalMem} (hf : IsFinal L mem0 X m) :
    Post P mem0 m := by
  refine ⟨fun batch hb head hh row hr d hdd => memFloat_float fun k hk => ?_,
    fun l hsp hout => hf.unwritten (frame (writes_within_output hpre hco hX hs hw) hsp hout)⟩
  have hk2 : k < 2 := hk
  obtain ⟨g, kk, j, st, hh', x, y, hgt, hget, -, -, harr, hj, hx, hy, hbat, hhead, hrow,
    hdx⟩ := tile_store hpre hco hd hs hw hb hh hr hdd
  obtain ⟨hb', hhd', -⟩ := tile_lt hpre hco hj
  have hl := oSpec_writeLoc hx hy hk2 hh'.isLt (row_lt hpre hco hj st.isLt hy) hhd' hb'
  obtain ⟨o, b, ho, hwb, hmw⟩ := Complete.store_write hX hd ⟨_, hget⟩ hl
  have hcov : (⟨_, 1, false, false, .cta, 0, false⟩ : Acc).Covers ((elementLoc P P.oBase P.sq
      (tileBatch L g j) (tileHead L g j) (tileRow L g j st + y) (64 * hh' + x)).at k) :=
    ⟨rfl, rfl, Nat.le_refl _, Nat.lt_succ_self _⟩
  have hall := output_writers (st := st) (hh := hh') hpre hco hX hs hw hgt hj hx hy hk2
  -- each writer writes the tile's byte of the attention output
  have hval : ∀ {g' kk' : Nat} {o' : TensorStore.Observation} {b' : Byte},
      ctaOf L g' = ctaOf L g → X.get (g', kk') = some ⟨Store.Site.pc (.tma st hh'),
        .tensorStore P.oMap (oSpec P L g' j st hh')⟩ →
      arrivals (freeBar L (ctaOf L g') st) ((X.tr g').take kk') = j →
      X.tensorStores (g', kk') = some o' → TensorStore.writeByte o' x y k = some b' →
      b' = (Value.float .f16 (attn P (tileBatch L g j) (tileHead L g j) (tileRow L g j st + y)
        (64 * hh' + x))).byteAt k := by
    intro g' kk' o' b' hcta hget' harr' ho' hwb'
    have h := hv hget' harr' st.isLt hh'.isLt hx hy hk2 ho' hwb'
    simpa only [tileBatch, tileHead, tileRow, tileBlock, workOf, clusterOf, rankOf, hcta] using h
  have hfin := IsFinal.of_identical_writers hf (ws := storeWrites L X x y k)
    (fun w a bs hm hc => by
      obtain ⟨g', kk', rfl, hg', -, hget', -⟩ := hall w a bs hm hc
      exact mem_storeWrites hg' (len_of_get hget'))
    hmw hcov fun w a' bs' hm hc => by
      obtain ⟨g', kk', rfl, -, hcta, hget', harr'⟩ := hall w a' bs' hm hc
      have hsz : a'.size = 1 := by
        obtain ⟨-, -, -, -, -, -, -, hsz, -⟩ := hm
        exact hsz
      refine .inr ⟨hmw.intent, hm.intent, ⟨(Acc.loc_of_one hc hsz).symm, hsz.symm⟩,
        fun bs1 bs2 hw1 hw2 => ?_⟩
      obtain ⟨o1, -, b1, ho1, -, -, hb1, -, rfl, -⟩ := hw1
      obtain ⟨o2, -, b2, ho2, -, -, hb2, -, rfl, -⟩ := hw2
      rw [hval rfl hget harr ho1 hb1, hval hcta hget' harr' ho2 hb2]
  have hval0 := hval rfl hget harr ho hwb
  rw [← hbat, ← hhead, ← hrow, ← hdx, hfin]
  simp [wbyte, hval0]
  rfl

end Result

end

end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # `ResultGoal`

This file sits at the top of the proof tree, outside the layer order: it instantiates the result
layer with the protocols' exports. The schedule gives the item coordinates (`itemCoords`). The
output staging ring (`Output.outputHandoff`, `stagingAsync`) gives every byte a tensor store
writes as the byte its slot's row thread last wrote at the slot's staging byte in the store's
item (`staged_byte`). With the values the correction threads stage (`OutputValues`), reduced to
the attention output by `Result.run_attn`, the stores write the attention output
(`store_values`), and the final memory of a complete execution is the specified output
(`result_goal_of`).

`ResultRemaining` holds, per consistent execution, the thread layer's exports this goal still
takes as premises (`ResultInputs`); `OutputValues` is the correction and softmax runs' export. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The thread layer's exports `ResultGoal` takes, for one execution. -/
structure ResultInputs (P : Params) (L : Launch) (X : Execution) : Prop where
  output : OutputFacts L X
  tmem : TmemFacts L X
  rings : RingFacts L X
  /-- Every MMA operand read is in a ring region. -/
  mmaReads : MmaReadsRings L X
  /-- Each output barrier's history starts with its only initialization. -/
  outputInit : Output.OutputInit L X
  /-- A successful wait is in a canonical spin (DEP-CANONICAL-SPIN). -/
  spin : ∀ w pc m q acq sc, X.get w = some ⟨pc, .wait m q true acq sc⟩ →
    ∃ exit, kernel.CanonicalSpin pc exit
  store : StoreFacts P L X
  writes : WriteFacts L X

/-- The thread layer's exports `ResultGoal` takes, for every consistent execution. -/
@[expose] def ResultRemaining (P : Params) (L : Launch) (mem0 : Mem0) : Prop :=
  ∀ X, Consistent L kernel asms mem0 X → ResultInputs P L X

/-- **The schedule's item coordinates.** -/
theorem itemCoords (hpre : Pre P L mem0) : ItemCoords P L :=
  ⟨Schedule.totOf_items hpre, Schedule.clusterCount_eq hpre, fun _ hw =>
    Schedule.coords_eq hpre (by have := hpre.scheduleRange; omega)⟩

/-- The tiles of item `j` depend on a thread only through its CTA. -/
theorem tile_cta {g g' : Nat} (h : ctaOf L g = ctaOf L g') (j st : Nat) :
    tileBatch L g j = tileBatch L g' j ∧ tileHead L g j = tileHead L g' j ∧
      tileRow L g j st = tileRow L g' j st := by
  simp [tileRow, tileBlock, tileHead, tileBatch, workOf, clusterOf, rankOf, h]

/-- **The byte a tensor store writes** at slot `(x, y, z)` of half `hh` of stage `st` of item `j`
is the byte that the slot's row thread wrote last at the slot's staging byte in item `j`. -/
theorem staged_byte (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : OutputFacts L X) (hH : Output.OutputHandoff L X)
    (hasync : ∀ i p a w l, X.Intent (.async i p) a w → a.Covers l → InStaging L l →
      ∃ x y k, p = .read (.store x y k))
    (hs : StoreFacts P L X) (htm : TmemFacts L X) {g k pc a j st hh x y z : Nat}
    {o : TensorStore.Observation}
    {b : Byte} (hget : X.get (g, k) = some ⟨pc, .tensorStore a (oSpec P L g j st hh)⟩)
    (harr : arrivals (freeBar L (ctaOf L g) st) ((X.tr g).take k) = j) (hst : st < 2)
    (hhh : hh < 2) (hx : x < 64) (hy : y < 128) (hz : z < 2) (ho : X.tensorStores (g, k) = some o)
    (hwb : TensorStore.writeByte o x y z = some b) :
    ∃ n dst bs, Output.gen L X (ctaOf L g) st j
        (Output.rowThread L (stageLoc L (ctaOf L g) st hh x y z), n) ∧
      X.Writes (Output.rowThread L (stageLoc L (ctaOf L g) st hh x y z), n) dst bs ∧
      dst.Covers (stageLoc L (ctaOf L g) st hh x y z) ∧
      some b = wbyte dst bs (stageLoc L (ctaOf L g) st hh x y z) := by
  have hg := event_thread_lt hX hget
  obtain ⟨st', hh', h13, hsrc, -, -, -, hspec⟩ := hs.spec hg hget
  -- the store's stage and half are the specification's
  have hbase := congrArg (fun s : TensorStore.Spec => s.sharedBase.addr) hspec
  simp only [oSpec, stageBase] at hbase
  have hst' : (st' : Nat) = st := by omega
  rw [hst'] at hsrc
  have hl := Result.oSpec_readLoc (P := P) (L := L) (g := g) (j := j) (st := st) (hh := hh) hx hy hz
  have hr : Output.rd L X (ctaOf L g) st j (g, k) (x, y, z) :=
    ⟨⟨hg, rfl, h13⟩, ⟨pc, a, _, hget, hsrc⟩, harr⟩
  obtain ⟨n, dst, bs, hgen, hwr, hso⟩ :=
    Output.item_source hpre hX ht hH hasync hst (hsrc.2.1 x y z _ hl) hr
  have hord := hso (g, k) x y z pc a _ hr hget hl
  have hred : o.spec.reduce = none := by
    obtain ⟨⟨addr', pc', hg'⟩, -⟩ := hX.store (g, k) o ho
    rw [hget] at hg'
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tensorStore.injEq] at hg'
    rw [← hg'.2.2]
    rfl
  have hspo : o.spec = oSpec P L g j st hh := by
    obtain ⟨⟨addr', pc', hg'⟩, -⟩ := hX.store (g, k) o ho
    rw [hget] at hg'
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tensorStore.injEq] at hg'
    exact hg'.2.2.symm
  have hwr' : X.Writes (Output.rowThread L (stageLoc L (ctaOf L g) st hh x y z), n) dst bs := by
    rcases hwr with hw | ⟨_, _, hm⟩
    · exact hw
    · exact (htm.no_rmw hm).elim
  exact ⟨n, dst, bs, hgen, hwr', hord.2.1,
    hX.store_read_byte ho hred hwb (by rw [hspo]; exact hl) hord⟩

/-- **The output values**: the bytes the stores write are the attention output, from the values
the correction threads stage (`OutputValues`) and the output staging ring. -/
theorem store_values (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : OutputFacts L X) (hH : Output.OutputHandoff L X)
    (hasync : ∀ i p a w l, X.Intent (.async i p) a w → a.Covers l → InStaging L l →
      ∃ x y k, p = .read (.store x y k))
    (hs : StoreFacts P L X) (htm : TmemFacts L X) (hv : OutputValues P L X) :
    StoreValues P L X := by
  intro g k pc a j st hh x y z o b hget harr hst hhh hx hy hz ho hwb
  obtain ⟨n, dst, bs, ⟨⟨hrt, hrc, h8, h12⟩, -, hrj⟩, hwr, hcov, hb⟩ :=
    staged_byte hpre hX ht hH hasync hs htm hget harr hst hhh hx hy hz ho hwb
  have hval := hv.staged hrt h8 h12 hwr hst hhh hx hy hz (by rw [hrc]; exact hcov)
  rw [hrc, hrj] at hval
  obtain ⟨c0, l0, O, hrun, hw⟩ := hval
  obtain ⟨e1, e2, e3⟩ := tile_cta hrc j st
  rw [e1, e2, e3] at hrun
  rw [hw, Result.run_attn hpre.skPos hpre.skDiv128 hrun (by omega)] at hb
  exact Option.some.inj hb

/-- **`ResultGoal`** from the thread layer's exports (`ResultRemaining`) and the values the
correction threads stage (`OutputValues`). -/
theorem result_goal_of (hpre : Pre P L mem0) (hR : ResultRemaining P L mem0)
    (hval : ∀ X, Consistent L kernel asms mem0 X → Complete L X → OutputValues P L X) :
    ResultGoal kernel asms L mem0 (Post P mem0) := fun X _ hX hd hf => by
  have hi := hR X hX
  have hH := Output.outputHandoff hpre hX hi.output hi.tmem hi.outputInit hi.spin
  have hsa := stagingAsync hX hi.rings hi.output hi.tmem hi.mmaReads
  exact Result.post_of hpre (itemCoords hpre) hX hd hi.store hi.writes
    (store_values hpre hX hi.output hH hsa hi.store hi.tmem (hval X hX hd)) hf

end

end PTX.Kernels.FlashAttn4Fwd.Proof

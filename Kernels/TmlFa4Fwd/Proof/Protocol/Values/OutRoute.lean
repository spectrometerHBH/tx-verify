-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Protocol.Values.Output
public import Kernels.TmlFa4Fwd.Proof.Protocol.Values.Stats
public import Kernels.TmlFa4Fwd.Proof.Protocol.Shared
public import Lemmas.Hw.TensorStore.SourceBytes
import Lemmas.Hw.TensorStore.StoreWrite
import Lemmas.Hw.Tensor.TensorSwizzle
import Mathlib.Tactic.FinCases

public section

/-! # The routes of the output bytes

The geometry of the output (`packedRow_lt`, `outputByte_in`, `lseByte_in`, `writebackWriteLoc`,
`store_readLoc`: an output box's byte slots are the packed O bytes of its tile's rows, read from
the staging words `stageLoc`), and from it, with the staging orders and the values of the final
stores (`FinalVals`):

* `outputValues`: a write of a valid row's O byte carries the row's attention;
* `lseValues`: a write of a valid row's LSE byte carries the row's log-sum-exp;
* `outputFrame`: in a complete execution every such byte is written, and only those are;
* `post_of_values`: the kernel's result.

The per-thread facts come from `Iface` (`TileCover.row_align`, `TileFacts`, `CorrFacts.fst_all`).
Ported from the old `Lib/OutputGeom.lean`, `Protocol/Values/{OutSource,Post}.lean`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Values
open PTX PTX.V5 TensorDescriptor
open PTX.Kernels.TmlFa4Fwd.Proof.Iface
open PTX.Kernels.TmlFa4Fwd.Epilogue (writebackStoreSpec stageRow sharedSlot)
open PTX.Kernels.TmlFa4Fwd.Proof.Protocol (MemFacts StagingOrders sh_region InMid MidAcc
  InAlloc InStat InBias contains_bounds corrLane corrLane_cta corrLane_corr readyHandoff PollerIn
  epiLane epiLane_cta epiLane_epi
  lt_len_of_at)

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {T : TileMap} {D : Nat → RowData}

/-! ## The geometry of the output -/

/-- A valid row in a request is in the packed query allocation. -/
theorem packedRow_lt (hp : Pre p L m) {b row : Nat} (hb : b < p.batch)
    (hr : row < p.qLength b) : p.qOffset b + row < p.totalQ := by
  have h := hp.qOffset_le_total (b := b + 1) (by omega)
  unfold Params.qLength at hr
  omega

/-- Every valid O byte lies in the packed output region. -/
theorem outputByte_in {q h d k : Nat} (hq : q < p.totalQ) (hh : h < p.heads) (hd : d < 128)
    (hk : k < 4) : p.oRegion.Contains ((p.oLoc q h d).at k) := by
  have hrow : q * p.heads + h < p.totalQ * p.heads := by
    have hmul := Nat.mul_le_mul_right p.heads (show q + 1 ≤ p.totalQ by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  change Space.global = Space.global ∧ 0 = 0 ∧
    p.oBase ≤ p.oBase + 4 * ((q * p.heads + h) * 128 + d) + k ∧
    p.oBase + 4 * ((q * p.heads + h) * 128 + d) + k <
      p.oBase + 512 * p.heads * p.totalQ
  rw [show 512 * p.heads * p.totalQ = 512 * (p.totalQ * p.heads) by ring]
  exact ⟨rfl, rfl, by omega, by omega⟩

/-- The LSE bytes of the packed rows lie in the LSE region. -/
theorem lseByte_in {q h k : Nat} (hq : q < p.totalQ) (hh : h < p.heads) (hk : k < 4) :
    p.lseRegion.Contains ((p.lseLoc q h).at k) := by
  have hmul := Nat.mul_le_mul_right p.lseStride (show h ≤ p.heads - 1 by omega)
  exact ⟨rfl, rfl, by simp only [Params.lseRegion, Params.lseLoc, globalLoc, Loc.at]; omega,
    by simp only [Params.lseRegion, Params.lseLoc, globalLoc, Loc.at]; omega⟩

theorem outputBoxWidthShared (p : Params) : TensorTile.count p.oMap.box 0 = 32 := by
  simp [TensorTile.count, TensorTile.step, Params.oMap]

theorem outputBoxRowsShared (p : Params) : TensorTile.rows p.oMap.box = 128 := by
  simp [TensorTile.rows, TensorTile.rowsOf, TensorTile.count, TensorTile.step, Params.oMap]

private def outputTile : TensorTile.Box 4 :=
  ⟨![32, 128, 1, 1], ![1, 1, 1, 1]⟩

private theorem outputTileIndex (x y : Nat) (hy : y < 128) :
    TensorTile.indexOf outputTile x y = ![x, y, 0, 0] := by
  have hd : y / 128 = 0 := Nat.div_eq_of_lt hy
  funext axis
  fin_cases axis <;>
    simp [TensorTile.indexOf, TensorTile.unflatten, TensorTile.count, TensorTile.step,
      outputTile, Nat.mod_eq_of_lt hy, hd] <;> rfl

private theorem outputTileCoordinate (p : Params) (batch row head col : Nat)
    (slot : TensorTransfer.Slot p.oMap) :
    TensorTransfer.coord p.oMap (oCoordinate p batch head row col) none slot =
      oCoordinate p batch head (row + slot.2.1.val) (col + slot.1.val) := by
  have hy : slot.2.1.val < 128 := outputBoxRowsShared p ▸ slot.2.1.isLt
  change TensorTile.coord outputTile (oCoordinate p batch head row col)
    (TensorTile.indexOf outputTile slot.1.val slot.2.1.val) = _
  rw [outputTileIndex _ _ hy]
  funext axis
  fin_cases axis <;> simp [TensorTile.coord, TensorTile.step, outputTile, oCoordinate,
    Int.add_assoc]

/-- A byte slot of a writeback subbox targets the packed output exactly when its query row
belongs to the selected request. -/
theorem writebackSlotDestination (hp : Pre p L m) {g batch head tile : Nat} (stage : Fin 2)
    (subbox : Fin 4) (slot : TensorTransfer.Slot p.oMap) (hb : batch < p.batch)
    (hh : head < p.heads) :
    TensorStore.destination (writebackStoreSpec p L g batch head tile stage subbox) slot =
      if stageRow tile stage + slot.2.1.val < p.qLength batch then
        some ((p.oLoc (p.qOffset batch + (stageRow tile stage + slot.2.1.val)) head
          (32 * subbox.val + slot.1.val)).at slot.2.2.val)
      else none := by
  have : slot.1.val < 32 := outputBoxWidthShared p ▸ slot.1.isLt
  have hk : slot.2.2.val < 4 := slot.2.2.isLt
  have hs := subbox.isLt
  change (TensorTransfer.globalAddress p.oMap (oCoordinate p batch head (stageRow tile stage)
    (32 * subbox.val)) none slot).map (fun addr => globalLoc addr) = _
  unfold TensorTransfer.globalAddress
  rw [outputTileCoordinate]
  change (TensorAddress.lookup (geometry p.oMap)
    (oCoordinate p batch head (stageRow tile stage + slot.2.1.val)
      (32 * subbox.val + slot.1.val)) slot.2.2.val).map globalLoc = _
  by_cases hr : stageRow tile stage + slot.2.1.val < p.qLength batch
  · rw [outputLookup_of_pre hp hb hh hr (by omega) hk, ite_eq_left hr]
    rfl
  · rw [outputTailLookup_of_pre hp hb (Nat.le_of_not_lt hr), ite_eq_right hr]
    rfl

/-- **The global byte a writeback store writes**: the packed O byte of the slot's row of its
request, when the row is valid. -/
theorem writebackWriteLoc (hp : Pre p L m) {g batch head tile : Nat} (stage : Fin 2)
    (subbox : Fin 4) (x y k : Nat) (hb : batch < p.batch) (hh : head < p.heads) :
    TensorStore.writeLoc (writebackStoreSpec p L g batch head tile stage subbox) x y k =
      if x < 32 ∧ y < 128 ∧ k < 4 ∧ stageRow tile stage + y < p.qLength batch then
        some ((p.oLoc (p.qOffset batch + (stageRow tile stage + y)) head
          (32 * subbox.val + x)).at k)
      else none := by
  let target (slot : TensorTransfer.Slot p.oMap) : Option Loc :=
    TensorStore.destination (writebackStoreSpec p L g batch head tile stage subbox) slot
  change (TensorTransfer.slotAt p.oMap x y k).bind target = _
  by_cases h : x < 32 ∧ y < 128 ∧ k < 4
  · obtain ⟨hx, hy, hk⟩ := h
    have hcx : x < TensorTile.count p.oMap.box 0 := (outputBoxWidthShared p).symm ▸ hx
    have hry : y < TensorTile.rows p.oMap.box := (outputBoxRowsShared p).symm ▸ hy
    let slot : TensorTransfer.Slot p.oMap := ⟨⟨x, hcx⟩, ⟨y, hry⟩, ⟨k, hk⟩⟩
    have hSlot : TensorTransfer.slotAt p.oMap x y k = some slot := by
      unfold TensorTransfer.slotAt
      have hck : k < p.oMap.format.bytes := hk
      rw [dite_eq_left hcx, dite_eq_left hry, dite_eq_left hck]
    rw [hSlot, Option.bind_some]
    simp only [hx, hy, hk, true_and]
    exact writebackSlotDestination hp stage subbox (g := g) (tile := tile) slot hb hh
  · have hSlot : TensorTransfer.slotAt p.oMap x y k = none := by
      unfold TensorTransfer.slotAt
      split
      · split
        · split
          · rename_i hcx hry hck
            exact (h ⟨outputBoxWidthShared p ▸ hcx, outputBoxRowsShared p ▸ hry, hck⟩).elim
          · rfl
        · rfl
      · rfl
    rw [hSlot, Option.bind_none]
    rw [ite_eq_right (fun hw => h ⟨hw.1, hw.2.1, hw.2.2.1⟩)]

private theorem chunk_xor : ∀ c < 8, ∀ r < 8,
    (BitVec.ofNat 3 c ^^^ BitVec.ofNat 3 r : BitVec 3).toNat = c ^^^ r := by decide

/-- The 128-byte swizzle of a row at a 1024-aligned base. -/
private theorem swz {base row w : Nat} (hb : base % 1024 = 0) (hw : w < 128) :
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

/-- **The staging byte a writeback store reads.** -/
theorem store_readLoc (hp : Pre p L m) {g b head tile x y k : Nat} {st : Fin 2} {bx : Fin 4}
    (hx : x < 32) (hy : y < 128) (hk : k < 4) :
    TensorStore.readLoc (writebackStoreSpec p L g b head tile st bx) x y k =
      some (stageLoc L (cta L g) st.val y (32 * bx.val + x) k) := by
  have hcx : x < TensorTile.count p.oMap.box 0 := (outputBoxWidthShared p).symm ▸ hx
  have hry : y < TensorTile.rows p.oMap.box := (outputBoxRowsShared p).symm ▸ hy
  have hck : k < p.oMap.format.bytes := hk
  have hslot : TensorTransfer.slotAt p.oMap x y k = some ⟨⟨x, hcx⟩, ⟨y, hry⟩, ⟨k, hck⟩⟩ := by
    unfold TensorTransfer.slotAt
    rw [dite_eq_left hcx, dite_eq_left hry, dite_eq_left hck]
  unfold TensorStore.readLoc
  rw [show TensorTransfer.slotAt (writebackStoreSpec p L g b head tile st
    bx).descriptor x y k = some ⟨⟨x, hcx⟩, ⟨y, hry⟩, ⟨k, hck⟩⟩ from hslot, Option.map_some]
  have hlin : TensorTile.linearByte p.oMap.box p.oMap.format.bytes p.oMap.swizzle x y k =
      128 * y + (4 * x + k) := by
    have hf : p.oMap.format.bytes = 4 := rfl
    have hs : p.oMap.swizzle = .b128 := rfl
    simp only [TensorTile.linearByte, TensorTile.rowBytes, outputBoxWidthShared, hf, hs,
      TensorTile.swizzleWidth]
    norm_num
    omega
  have hsb := hp.shared.1
  have hst := st.isLt
  have hbx := bx.isLt
  have hsw : p.oMap.swizzle = .b128 := rfl
  simp only [writebackStoreSpec, TensorBox.sharedLoc, TensorTile.sharedByte, sharedSlot]
  rw [hlin, hsw, swz (by omega) (by omega)]
  have hd : (32 * bx.val + x) / 32 = bx.val := by omega
  have hm : (32 * bx.val + x) % 32 = x := by omega
  simp only [stageLoc, cta, Sh.base, Nat.mod_eq_of_lt hst, hd, hm]
  have e1 : (4 * x + k) / 16 = x / 4 := by omega
  have e2 : (4 * x + k) % 16 = 4 * (x % 4) + k := by omega
  have e3 : (32 * bx.val + x) % 4 = x % 4 := by omega
  rw [e1, e2, e3]
  congr 2
  omega

/-! ## The staging words -/

private theorem xor_cancel8 : ∀ a < 8, ∀ b < 8, ∀ c < 8, a ^^^ c = b ^^^ c → a = b := by decide

private theorem xor_lt8 : ∀ a < 8, ∀ b < 8, a ^^^ b < 8 := by decide

/-- A staging word's byte `k` is byte `k` of the word. -/
theorem stageLoc_at (c st ρ d k : Nat) : stageLoc L c st ρ d k = (stageLoc L c st ρ d 0).at k := by
  simp [stageLoc, Loc.at]

/-- **A staging word covers only its own bytes**: a four-byte word at `stageLoc … d₁ 0` covering
byte `k` of `stageLoc … d` is that word. -/
theorem stage_cover {c c' st st' ρ ρ' d d' k : Nat} (hst : st < 2) (hst' : st' < 2)
    (hρ : ρ < 128) (hρ' : ρ' < 128) (hd : d < 128) (hd' : d' < 128) (hk : k < 4)
    {a : Acc} (ha : a.loc = stageLoc L c' st' ρ' d' 0) (hz : a.size = 4)
    (hc : a.Covers (stageLoc L c st ρ d k)) : c' = c ∧ st' = st ∧ ρ' = ρ ∧ d' = d := by
  obtain ⟨-, c2, c3, c4⟩ := hc
  rw [ha] at c2 c3 c4
  rw [hz] at c4
  simp only [stageLoc, Sh.base, Nat.mod_eq_of_lt hst, Nat.mod_eq_of_lt hst'] at c2 c3 c4
  have x1 := xor_lt8 (d % 32 / 4) (by omega) (ρ % 8) (by omega)
  have x2 := xor_lt8 (d' % 32 / 4) (by omega) (ρ' % 8) (by omega)
  have h1 : st' = st ∧ d' / 32 = d / 32 ∧ ρ' = ρ ∧
      (d' % 32 / 4 ^^^ ρ' % 8) = (d % 32 / 4 ^^^ ρ % 8) ∧ d' % 4 = d % 4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  obtain ⟨rfl, e2, rfl, e4, e5⟩ := h1
  have e6 := xor_cancel8 _ (by omega) _ (by omega) _ (by omega) e4
  exact ⟨c2.symm, rfl, rfl, by omega⟩

/-- The row of correction lane `a`. -/
theorem corrLane_row (hp : Pre p L m) (c : Nat) (a : Fin 128) : row L (corrLane L c a) = a.val := by
  have hb := hp.block
  have ha := a.isLt
  simp only [row, corrLane, hb]
  omega

/-- **The source of a staging byte a tensor store reads**: the last write of the byte by the
correction lane of the byte's row, a final store ordered with every other write of the byte. -/
theorem stage_source (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (hm : MemFacts p L X) (hs : StagingOrders L X)
    {o kt pc al b head tile x y k : Nat} {st : Fin 2} {bx : Fin 4}
    (ho : o < L.threads)
    (hiss : At X o kt ⟨pc, .tensorStore al (writebackStoreSpec p L o b head tile st bx)⟩)
    (hx32 : x < 32) (hy : y < 128) (hk : k < 4) :
    ∃ i pc' a bs, At X (corrLane L (cta L o) ⟨y, hy⟩) i ⟨pc', .wr a bs⟩ ∧
      SourceOrdered L X (.async (o, kt) (.read (.store x y k)))
        (stageLoc L (cta L o) st.val y (32 * bx.val + x) k)
        (.thread (corrLane L (cta L o) ⟨y, hy⟩, i)) a bs ∧
      ∀ j pc' a' bs', At X (corrLane L (cta L o) ⟨y, hy⟩) j ⟨pc', .wr a' bs'⟩ →
        a'.Covers (stageLoc L (cta L o) st.val y (32 * bx.val + x) k) → j ≤ i := by
  classical
  set l := stageLoc L (cta L o) st.val y (32 * bx.val + x) k with hl
  set hc := corrLane L (cta L o) ⟨y, hy⟩ with hhc
  have hbx := bx.isLt
  have hst := st.isLt
  have hsb := hp.shared.1
  have hr := store_readLoc hp (g := o) (b := b) (head := head) (tile := tile) (st := st)
    (bx := bx) hx32 hy hk
  have hepi : IsEpi L o := hm.store_epi ho hiss
  have hcl : hc < L.threads := Protocol.lane_lt hp ho (corrLane_cta hp _ _)
  have hcc : cta L hc = cta L o := corrLane_cta hp _ _
  have hcr : row L hc = y := corrLane_row hp _ _
  have hcw : IsCorr L hc := corrLane_corr hp _ _
  -- the stage of the store's ready poll
  obtain ⟨st', hin, hpl⟩ := ht.epi.store ho hepi hiss rfl
  have hst' : st' = st := by
    obtain ⟨-, -, h3, h4⟩ := contains_bounds (by nofun) (hin x y k l hr)
    simp only [hl, stageLoc, Sh.base, Sh.size, Nat.mod_eq_of_lt hst] at h3 h4
    have := xor_lt8 ((32 * bx.val + x) % 32 / 4) (by omega) (y % 8) (by omega)
    exact Fin.ext (by have := st'.isLt; omega)
  subst hst'
  -- the correction lane's ready arrival
  obtain ⟨j, pcj, par, acq, sc, hjk, hpoll, hq⟩ :=
    MbarRing.UnitHandoff.exists_poll (X := X) (m := (Mb.ready st').loc L (cta L o)) (h := o)
      (f := kt) (c := 0) (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hpl))
  obtain ⟨i, -, hsy⟩ := readyHandoff hp hX ht (cta L o) st' o j pcj par acq sc 0
    ⟨ho, rfl, hepi⟩ hpoll (by simpa [Mb.pollOffset] using hq) hc ⟨⟨y, hy⟩, rfl⟩
  obtain ⟨ev, hev, harr⟩ := hsy.arrives
  rw [← hcc] at harr
  obtain ⟨j0, -, pc0, a0, bs0, hw0, hl0, hz0⟩ :=
    ht.corr.fst_all hcl hcw hev harr (32 * bx.val + x) (by omega)
  have hcov0 : a0.Covers l := by
    rw [hcc, hcr] at hl0
    rw [hl, stageLoc_at, ← hl0, show a0 = { a0 with loc := a0.loc, size := 4 } by
      cases a0; simp_all]
    exact Acc.covers_at hk
  -- the lane's last write of the byte
  let Q : Nat → Prop := fun j => ∃ pc a bs, At X hc j ⟨pc, .wr a bs⟩ ∧ a.Covers l
  have hjs : j0 ≤ (X.tr hc).length := (lt_len_of_at hw0).le
  have hQ : Q (Nat.findGreatest Q (X.tr hc).length) :=
    Nat.findGreatest_spec (P := Q) hjs ⟨pc0, a0, bs0, hw0, hcov0⟩
  obtain ⟨pcw, a, bs, he, hcov⟩ := id hQ
  have hlast : ∀ j pc' a' bs', At X hc j ⟨pc', .wr a' bs'⟩ → a'.Covers l →
      j ≤ Nat.findGreatest Q (X.tr hc).length := fun j pc' a' bs' hj hcj => by
    by_contra hgt
    exact Nat.findGreatest_is_greatest (not_le.mp hgt) (lt_len_of_at hj).le ⟨pc', a', bs', hj, hcj⟩
  have hsp : l.space = .shared := rfl
  have hfst : ∃ st'', Protocol.FstAt L hc st'' a := by
    rcases hm.wr_sh hcl he (hcov.1.symm.trans hsp) with ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨h1, -⟩
    · simp only [IsSoft, IsCorr] at h1 hcw; omega
    · exact h2
    · simp only [IsMma, IsCorr] at h1 hcw; omega
  obtain ⟨st'', hfa⟩ := hfst
  refine ⟨_, pcw, a, bs, he, ⟨.inl ⟨pcw, he⟩, hcov,
    .direct (hs.fst_store hcw he hfa hcov hepi hiss hr), fun other fp bs' hw' hc' => ?_⟩, hlast⟩
  have hladdr : L.sharedBase + 3072 ≤ l.addr ∧ l.addr < L.sharedBase + 3072 + 131072 := by
    simp only [hl, stageLoc, Sh.base, Nat.mod_eq_of_lt hst]
    have := xor_lt8 ((32 * bx.val + x) % 32 / 4) (by omega) (y % 8) (by omega)
    constructor <;> omega
  rcases sh_region hp hX ht hm hw'.intent hc' hsp with hA | hA | hA | ⟨-, hM⟩
  · obtain ⟨-, b1, b2⟩ := hA; omega
  · obtain ⟨-, b1, b2⟩ := hA; omega
  · obtain ⟨-, b1, b2⟩ := hA; omega
  cases hM with
  | @fst h' j' pc' a' bs2 hw2 st2 hf2 hge hcta =>
    obtain rfl : h' = hc :=
      (Protocol.fst_lane hp hw2 hcw hf2 hfa hc' hcov)
    rcases Nat.lt_trichotomy j' (Nat.findGreatest Q (X.tr hc).length) with hlt | heq | hgt
    · right; left
      exact .direct (.of_base L (Values.po_before hge he rfl rfl hc' hcov hlt))
    · left
      rw [heq]
    · exact absurd (hlast _ _ _ _ hge hc') (not_le.mpr hgt)
  | row hw2 hcp hcta hlo =>
    exact .inr (.inl (hs.kv_copy_fst hw2 hcp hc' hcw he hfa hcov))
  | tma hw2 hce hz hwl st2 hmb hq =>
    rw [Protocol.loc_of_one hz hc'] at hwl
    exact .inr (.inl (hs.q_copy_fst hce hwl hmb hcw he hfa hcov))

/-! ## The global writes -/

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
  (hl : LocalSafety L m X) (hm : MemFacts p L X) (hT : TileCover p L T)
  (hv : ValueFacts p L X T D)

include hp hl hT hv in
/-- **A generic global write is a valid row's LSE word.** -/
theorem lse_word {g k pc : Nat} {a : Acc} {bs : List Byte} (hg : g < L.threads)
    (he : At X g k ⟨pc, .wr a bs⟩) (hs : a.loc.space = .global) :
    ∃ t st, T (cta L g) = some t ∧ st < 2 ∧ t.Valid p st (row L g) ∧ IsCorr L g ∧
      a.loc = p.lseLoc (p.qOffset t.batch + t.rowOf st (row L g)) t.head ∧ a.size = 4 ∧
      p.qOffset t.batch + t.rowOf st (row L g) < p.totalQ ∧ t.head < p.heads := by
  have hc := hl.globalWr hg he rfl hs
  obtain ⟨t, hTc⟩ := hv.tile.wr_tile hg he hs
  obtain ⟨st, hst, hval, hloc, hz, -⟩ := hv.corr.lse hg hc he rfl hs t hTc
  obtain ⟨-, hok⟩ := hT.ok _ _ hTc
  exact ⟨t, st, hTc, hst, hval, hc, hloc, hz, packedRow_lt hp hok.batch hval, hok.head⟩

include hp hT hv in
/-- A tensor store's write footprint is a byte of a valid output row. -/
private theorem store_destination {o kt x y z pc al : Nat} {sp : TensorStore.Spec} {l : Loc}
    (he : At X o kt ⟨pc, .tensorStore al sp⟩) (ho : o < L.threads) (hm : MemFacts p L X)
    (hw : TensorStore.writeLoc sp x y z = some l) :
    ∃ t, ∃ st : Fin 2, ∃ bx : Fin 4, T (cta L o) = some t ∧
      sp = writebackStoreSpec p L o t.batch t.head (t.row / 256) st bx ∧
      x < 32 ∧ y < 128 ∧ z < 4 ∧ stageRow (t.row / 256) st + y < p.qLength t.batch ∧
      l = (p.oLoc (p.qOffset t.batch + (stageRow (t.row / 256) st + y)) t.head
        (32 * bx.val + x)).at z := by
  obtain ⟨t, hTc⟩ := hv.tile.store_tile ho he
  obtain ⟨st, bx, hsp⟩ := hv.epi.store_spec ho (hm.store_epi ho he) he rfl t hTc
  obtain ⟨-, hok⟩ := hT.ok _ _ hTc
  rw [hsp, writebackWriteLoc hp st bx x y z hok.batch hok.head] at hw
  split at hw
  · rename_i hin
    obtain ⟨hx, hy, hz, hr⟩ := hin
    exact ⟨t, st, bx, hTc, hsp, hx, hy, hz, hr, (Option.some.inj hw).symm⟩
  · cases hw

include hp hT hv in
/-- **A tensor store's write is a valid row's O byte**, through its writeback box. -/
theorem store_word {o kt x y z : Nat} {a : Acc} {bs : List Byte}
    (hw : X.MemWrites (.async (o, kt) (.write (.store x y z))) a bs) (ho : o < L.threads)
    (hm : MemFacts p L X) :
    ∃ t, ∃ st : Fin 2, ∃ bx : Fin 4, ∃ pc al ob b, T (cta L o) = some t ∧
      At X o kt ⟨pc, .tensorStore al
        (writebackStoreSpec p L o t.batch t.head (t.row / 256) st bx)⟩ ∧
      x < 32 ∧ y < 128 ∧ z < 4 ∧ stageRow (t.row / 256) st + y < p.qLength t.batch ∧
      a.loc = (p.oLoc (p.qOffset t.batch + (stageRow (t.row / 256) st + y)) t.head
        (32 * bx.val + x)).at z ∧ a.size = 1 ∧ bs = [b] ∧ X.tensorStores (o, kt) = some ob ∧
      ob.spec = writebackStoreSpec p L o t.batch t.head (t.row / 256) st bx ∧
      TensorStore.writeByte ob x y z = some b := by
  obtain ⟨ob, addr, b, hob, ⟨pc, he⟩, hwl, hwb, hz, rfl, -⟩ := hw
  obtain ⟨t, st, bx, hTc, hsp, hx, hy, hz4, hr, hl⟩ :=
    store_destination hp hT hv he ho hm hwl
  rw [hsp] at he
  exact ⟨t, st, bx, pc, addr, ob, b, hTc, he, hx, hy, hz4, hr, hl, hz, rfl, hob, hsp, hwb⟩

end

/-- Two packed rows of the O array with equal bytes are equal: row, head and column. -/
private theorem oLoc_inj {q q' h h' d d' k k' : Nat} (hh : h < p.heads)
    (hh' : h' < p.heads) (hd : d < 128) (hd' : d' < 128) (hk : k < 4) (hk' : k' < 4)
    (he : (p.oLoc q h d).at k = (p.oLoc q' h' d').at k') : q = q' ∧ h = h' ∧ d = d' ∧ k = k' := by
  have ha := congrArg Loc.addr he
  simp only [Params.oLoc, globalLoc, Loc.at] at ha
  have h0 : 0 < p.heads := by omega
  have e1 : k = k' ∧ d = d' ∧ q * p.heads + h = q' * p.heads + h' := by
    refine ⟨?_, ?_, ?_⟩ <;> omega
  obtain ⟨rfl, rfl, e3⟩ := e1
  have d1 : (q * p.heads + h) / p.heads = q := by
    rw [Nat.mul_comm, Nat.mul_add_div h0, Nat.div_eq_of_lt hh, Nat.add_zero]
  have d2 : (q' * p.heads + h') / p.heads = q' := by
    rw [Nat.mul_comm, Nat.mul_add_div h0, Nat.div_eq_of_lt hh', Nat.add_zero]
  have hq : q = q' := by rw [← d1, e3, d2]
  subst hq
  exact ⟨rfl, by omega, rfl, rfl⟩

/-- An O byte is not an LSE word's byte. -/
private theorem o_not_lse (hp : Pre p L m) {q h d k q' h' : Nat} {a : Acc} (hq : q < p.totalQ)
    (hh : h < p.heads) (hd : d < 128) (hk : k < 4) (hq' : q' < p.totalQ) (hh' : h' < p.heads)
    (hal : a.loc = p.lseLoc q' h') (hz : a.size = 4) (hc : a.Covers ((p.oLoc q h d).at k)) :
    False := by
  have hO := outputByte_in hq hh hd hk
  obtain ⟨-, -, c3, c4⟩ := hc
  rw [hal] at c3 c4
  rw [hz] at c4
  obtain ⟨-, -, o1, o2⟩ := hO
  generalize ((p.oLoc q h d).at k).addr = A at c3 c4 o1 o2
  have hmul := Nat.mul_le_mul_right p.lseStride (show h' ≤ p.heads - 1 by omega)
  simp only [Params.lseLoc, globalLoc] at c3 c4
  rcases hp.separate.1 with h1 | h1 <;>
    simp only [Params.oRegion, Params.lseRegion] at h1 o1 o2 <;> omega

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
  (hl : LocalSafety L m X) (hm : MemFacts p L X) (hT : TileCover p L T)
  (hv : ValueFacts p L X T D) (hs : StagingOrders L X)
include hp hX ht hl hm hT hv hs

/-- **The values of the O writes**, from the values of the final staging stores. -/
theorem outputValues (hF : FinalVals p L X T) : OutputValues p X := by
  intro b hb hd hhd r hrow d hdd k hk w a bytes hw hc
  have hg : ((p.oLoc (p.qOffset b + r) hd d).at k).space = .global := rfl
  have hq1 := packedRow_lt hp hb hrow
  rcases Proof.globalWriteIntentSources hX hw.intent (hc.1.symm.trans hg) with
    ⟨i, pc, bs, rfl, -, he⟩ | ⟨i, x, y, z, pc, addr, spec, rfl, -, he, hloc, hz⟩
  · exfalso
    obtain ⟨g, j⟩ := i
    obtain ⟨t, st, -, -, -, -, hal, hz, hq', hh'⟩ :=
      lse_word hp hl hT hv (Frame.lt_of_get hX he) he (hc.1.symm.trans hg)
    exact o_not_lse hp hq1 hhd hdd hk hq' hh' hal hz hc
  obtain ⟨o, kt⟩ := i
  have ho := Frame.lt_of_get hX he
  obtain ⟨t, st, bx, pcs, al, ob, byte, hTc, hiss, hx32, hy, hz4, hr, hal, hz1, rfl, hob, hsp,
    hwb⟩ := store_word hp hT hv hw ho hm
  obtain ⟨-, hok⟩ := hT.ok _ _ hTc
  have hrow0 := hT.row_align hTc
  have hloc' : a.loc = (p.oLoc (p.qOffset b + r) hd d).at k := Protocol.loc_of_one hz1 hc
  rw [hal] at hloc'
  obtain ⟨e1, rfl, rfl, rfl⟩ := oLoc_inj hok.head hhd (by have := bx.isLt; omega) hdd hz4 hk
    hloc'
  have hpk := packedRow_lt hp hok.batch hr
  obtain ⟨rfl, hrw⟩ := packed_row_inj hp hok.batch hb hr hrow e1
  -- the staging source
  obtain ⟨i', pc', a', bs', hge, hsrc, -⟩ := stage_source hp hX ht hm hs ho hiss hx32 hy hz4
  have hread := hX.store_read_byte hob (by rw [hsp]; rfl) hwb
    (by rw [hsp]; exact store_readLoc hp hx32 hy hz4) hsrc
  set hc' := corrLane L (cta L o) ⟨y, hy⟩
  have hcl : hc' < L.threads := Protocol.lane_lt hp ho (corrLane_cta hp _ _)
  have hcc : cta L hc' = cta L o := corrLane_cta hp _ _
  have hcr : row L hc' = y := corrLane_row hp _ _
  have hcw : IsCorr L hc' := corrLane_corr hp _ _
  obtain ⟨-, hcov', -⟩ := hsrc
  obtain ⟨st2, d2, hst2, hd2, hal2, hz2, -⟩ :=
    hv.corr.final hcl hcw hge rfl (hcov'.1.symm.trans rfl)
  rw [hcc, hcr] at hal2
  obtain ⟨-, rfl, -, rfl⟩ := stage_cover (L := L) st.isLt hst2 hy hy
    (by have := bx.isLt; omega) hd2 hz4 hal2 hz2 hcov'
  have hrowOf : t.rowOf st.val y = stageRow (t.row / 256) st + y := by
    simp only [Tile.rowOf, stageRow]
    omega
  have hval : t.Valid p st.val y := by
    simp only [Tile.Valid]; rw [hrowOf]; exact hr
  have hbs := hF hcl hcw hge rfl (by rw [hcc, hcr]; exact hal2) st.isLt hd2
    (by rw [hcc]; exact hTc) (by rw [hcr]; exact hval)
  rw [hcr, hrowOf, hrw] at hbs
  have h1 : wbyte a [byte] ((p.oLoc (p.qOffset t.batch + r) t.head (32 * bx.val + x)).at z) =
      some byte := by
    simp only [wbyte, hal, hloc', Nat.sub_self]
    rfl
  rw [h1, hread, stageLoc_at, ← hal2, hbs]
  have hW : (Value.float .f32 (attention p t.batch t.head r (32 * bx.val + x))).bytes = 4 := rfl
  simp only [wbyte, Loc.at, Nat.add_sub_cancel_left, Value.toBytes, List.getElem?_map, hW,
    List.getElem?_range hz4, Option.map_some]

end

/-- Two LSE words of the packed rows that share a byte are one word. -/
private theorem lse_inj (hp : Pre p L m) {q q' h h' k : Nat} {a : Acc} (hq : q < p.totalQ)
    (hq' : q' < p.totalQ) (hk : k < 4) (hal : a.loc = p.lseLoc q' h') (hz : a.size = 4)
    (hc : a.Covers ((p.lseLoc q h).at k)) : q' = q ∧ h' = h := by
  obtain ⟨-, -, c3, c4⟩ := hc
  rw [hal] at c3 c4
  rw [hz] at c4
  simp only [Params.lseLoc, globalLoc, Loc.at] at c3 c4
  have hS := hp.lseStride
  have e : h' * p.lseStride + q' = h * p.lseStride + q := by omega
  have h0 : 0 < p.lseStride := by omega
  have d1 : (h' * p.lseStride + q') / p.lseStride = h' := by
    rw [Nat.mul_comm, Nat.mul_add_div h0, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have d2 : (h * p.lseStride + q) / p.lseStride = h := by
    rw [Nat.mul_comm, Nat.mul_add_div h0, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hh : h' = h := by rw [← d1, e, d2]
  subst hh
  exact ⟨by omega, rfl⟩

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
  (hl : LocalSafety L m X) (hm : MemFacts p L X) (hT : TileCover p L T)
  (hv : ValueFacts p L X T D) (hs : StagingOrders L X)

include hp hX hl hT hv in
/-- Two LSE writes that cover a common byte come from the same correction lane. -/
private theorem lse_write_lane {g i pc h j pc' : Nat} {a b : Acc} {bs bs' : List Byte} {l : Loc}
    (he : At X g i ⟨pc, .wr a bs⟩) (hf : At X h j ⟨pc', .wr b bs'⟩)
    (ha : a.Covers l) (hb : b.Covers l) (hg : l.space = .global) : g = h := by
  obtain ⟨t, st, htg, hs, hv1, hcg, hal, hza, hq, -⟩ :=
    lse_word hp hl hT hv (Frame.lt_of_get hX he) he (ha.1.symm.trans hg)
  obtain ⟨t', st', hth, hs', hv2, hch, hbl, hzb, hq', -⟩ :=
    lse_word hp hl hT hv (Frame.lt_of_get hX hf) hf (hb.1.symm.trans hg)
  obtain ⟨hsp, hcta, hlo, hhi⟩ := ha
  let z := l.addr - a.loc.addr
  have hz : z < 4 := by omega
  have hloc : a.loc.at z = l := by
    cases l
    simp only [Loc.at, Loc.mk.injEq]
    exact ⟨hsp.symm, hcta.symm, Nat.add_sub_of_le hlo⟩
  rw [← hloc, hal] at hb
  obtain ⟨hpack, hhead⟩ := lse_inj hp hq hq' hz hbl hzb hb
  have hbt := (hT.ok _ _ htg).2.batch
  have hbt' := (hT.ok _ _ hth).2.batch
  obtain ⟨hbatch, hrow⟩ := packed_row_inj hp hbt hbt' hv1 hv2 hpack.symm
  obtain ⟨hc, -, hr⟩ := hT.unique htg hth hs hs' (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) hv1 hbatch hhead.symm hrow
  have hblock := hp.block
  simp only [IsCorr, warp, cta, hblock] at hcg hch hc hr
  have eg := Nat.div_add_mod' g 512
  have eh := Nat.div_add_mod' h 512
  omega

include hp hX ht hm hT hv hs in
/-- Two tensor-store writes of the same byte read the same final staging write. -/
private theorem output_write_same {g i x y z h j x' y' z' : Nat} {a b : Acc} {l : Loc}
    (hg : g < L.threads) (hh : h < L.threads) (ha : a.Covers l) (hb : b.Covers l)
    {bs bs' : List Byte}
    (hw : X.MemWrites (.async (g, i) (.write (.store x y z))) a bs)
    (hw' : X.MemWrites (.async (h, j) (.write (.store x' y' z'))) b bs') : bs = bs' := by
  obtain ⟨t, st, bx, pc, al, ob, v, htg, he, hx, hy, hz, hv1, hal, hza, rfl, hob, hspec, hwb⟩ :=
    store_word hp hT hv hw hg hm
  obtain ⟨t', st', bx', pc', al', ob', v', hth, hf, hx', hy', hz', hv2, hbl, hzb,
    rfl, hob', hspec', hwb'⟩ := store_word hp hT hv hw' hh hm
  have hlc := (Protocol.loc_of_one hza ha).trans (Protocol.loc_of_one hzb hb).symm
  rw [hal, hbl] at hlc
  have hok := (hT.ok _ _ htg).2
  have hok' := (hT.ok _ _ hth).2
  have hbx := bx.isLt
  have hbx' := bx'.isLt
  obtain ⟨hpack, hhead, hcol, rfl⟩ :=
    oLoc_inj hok.head hok'.head (by omega) (by omega) hz hz' hlc
  obtain ⟨hbatch, hrow⟩ := packed_row_inj hp hok.batch hok'.batch hv1 hv2 hpack
  have hrow1 : t.rowOf st y = stageRow (t.row / 256) st + y := by
    have := hT.row_align htg
    simp only [Tile.rowOf, stageRow]
    omega
  have hrow2 : t'.rowOf st' y' = stageRow (t'.row / 256) st' + y' := by
    have := hT.row_align hth
    simp only [Tile.rowOf, stageRow]
    omega
  have hval : t.Valid p st y := by simpa only [Tile.Valid, hrow1] using hv1
  obtain ⟨hcta, hst, rfl⟩ :=
    hT.unique htg hth st.isLt st'.isLt hy hy' hval hbatch hhead
      (hrow1.trans (hrow.trans hrow2.symm))
  obtain rfl : st = st' := Fin.ext hst
  obtain rfl : bx = bx' := Fin.ext (by omega)
  obtain rfl : x = x' := by omega
  obtain ⟨k, _, _, _, hk, hsrc, hlast⟩ := stage_source hp hX ht hm hs hg he hx hy hz
  obtain ⟨k', _, _, _, hk', hsrc', hlast'⟩ := stage_source hp hX ht hm hs hh hf hx hy hz
  have hk'₁ := hlast' _ _ _ _ (by simpa only [hcta] using hk) (by
    simpa only [hcta] using hsrc.2.1)
  have hk₁ := hlast _ _ _ _ (by simpa only [hcta] using hk') (by
    simpa only [hcta] using hsrc'.2.1)
  obtain rfl : k = k' := le_antisymm hk'₁ hk₁
  rw [← hcta] at hk'
  have heq := hk.symm.trans hk'
  simp only [Option.some.injEq, Event.mk.injEq, Kind.wr.injEq] at heq
  obtain ⟨-, rfl, rfl⟩ := heq
  have hbyte := hX.store_read_byte hob (by rw [hspec]; rfl) hwb
    (by rw [hspec]; exact store_readLoc hp hx hy hz) hsrc
  have hbyte' := hX.store_read_byte hob' (by rw [hspec']; rfl) hwb'
    (by rw [hspec']; exact store_readLoc hp hx hy hz) hsrc'
  rw [← hcta] at hbyte'
  exact congrArg (fun b => [b]) (Option.some.inj (hbyte.trans hbyte'.symm))

include hp hX hl hm hT hv in
/-- A tensor store and a correction lane's LSE write cannot cover the same global byte. -/
private theorem output_lse_disjoint {g i pc h j pc' al x y z : Nat} {sp : TensorStore.Spec}
    {a b : Acc} {bs : List Byte} {l : Loc} (hg : l.space = .global)
    (he : At X g i ⟨pc, .tensorStore al sp⟩) (hf : At X h j ⟨pc', .wr b bs⟩)
    (hw : TensorStore.writeLoc sp x y z = some a.loc) (hsz : a.size = 1)
    (ha : a.Covers l) (hb : b.Covers l) : False := by
  obtain ⟨t, st, bx, hTc, -, hx, -, hz, hr, hloc⟩ :=
    store_destination hp hT hv he (Frame.lt_of_get hX he) hm hw
  obtain ⟨t', st', -, -, -, -, hbl, hzb, hq, hh⟩ :=
    lse_word hp hl hT hv (Frame.lt_of_get hX hf) hf (hb.1.symm.trans hg)
  have hok := (hT.ok _ _ hTc).2
  rw [← Protocol.loc_of_one hsz ha, hloc] at hb
  exact o_not_lse hp (packedRow_lt hp hok.batch hr) hok.head
    (by have := bx.isLt; omega) hz hq hh hbl hzb hb

include hp hX ht hl hm hT hv hs in
/-- Output writes sharing a byte are ordered by their lane or carry the same staging byte. -/
private theorem output_write_order {e f : AsyncCopy.Ref} {a b : Acc} {l : Loc}
    (he : X.Intent e a true) (hf : X.Intent f b true) (hne : e ≠ f)
    (ha : a.Covers l) (hb : b.Covers l) (hg : l.space = .global)
    (hval : ¬ SameValueWrites X e f a b) :
    ByteCausality L X l e f ∨ ByteCausality L X l f e := by
  rcases Proof.globalWriteIntentSources hX he (ha.1.symm.trans hg) with
    ⟨⟨g, i⟩, pc, bs, rfl, -, hge⟩ | ⟨⟨g, i⟩, x, y, z, pc, al, sp, rfl, -, hge, hwl, hza⟩
  · rcases Proof.globalWriteIntentSources hX hf (hb.1.symm.trans hg) with
      ⟨⟨h, j⟩, pc', bs', rfl, -, hgf⟩ | ⟨⟨h, j⟩, x, y, z, pc', al, sp, rfl, -, hgf, hwl, hzb⟩
    · obtain rfl := lse_write_lane hp hX hl hT hv hge hgf ha hb hg
      exact (Protocol.lane_order hge hgf rfl rfl ha hb (fun h => hne (by rw [h]))).imp
        (fun h => .direct (.of_base L h)) (fun h => .direct (.of_base L h))
    · exact (output_lse_disjoint hp hX hl hm hT hv hg hgf hge hwl hzb hb ha).elim
  · rcases Proof.globalWriteIntentSources hX hf (hb.1.symm.trans hg) with
      ⟨⟨h, j⟩, pc', bs', rfl, -, hgf⟩ | ⟨⟨h, j⟩, x', y', z', pc', al', sp', rfl, -, hgf, -, hzb⟩
    · exact (output_lse_disjoint hp hX hl hm hT hv hg hge hgf hwl hza ha hb).elim
    · exact (hval ⟨he, hf, ⟨(Protocol.loc_of_one hza ha).trans
        (Protocol.loc_of_one hzb hb).symm, hza.trans hzb.symm⟩,
        fun _ _ => output_write_same hp hX ht hm hT hv hs (Frame.lt_of_get hX hge)
          (Frame.lt_of_get hX hgf) ha hb⟩).elim

include hp hX ht hl hm hT hv hs in
/-- The output order follows from the staging protocol and the exclusion of reads. -/
theorem out_ordered (hr : ∀ {r : AsyncCopy.Ref} {a : Acc} {l : Loc}, X.Intent r a false →
    a.Covers l → (p.oRegion.Contains l ∨ p.lseRegion.Contains l) → False) :
    Protocol.OutOrdered p L X := by
  intro e f a b l hcon ha hb hreg hval
  obtain ⟨hne, we, wf, he, hf, hw, -⟩ := hcon
  have hg : l.space = .global := hreg.elim (·.1) (·.1)
  rcases hw with rfl | rfl
  · cases wf with
    | true => exact output_write_order hp hX ht hl hm hT hv hs he hf hne ha hb hg hval
    | false => exact (hr hf hb hreg).elim
  · cases we with
    | true => exact output_write_order hp hX ht hl hm hT hv hs he hf hne ha hb hg hval
    | false => exact (hr he ha hreg).elim

end

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
  (hl : LocalSafety L m X) (hm : MemFacts p L X) (hT : TileCover p L T)
  (hv : ValueFacts p L X T D)
  (hspin : ∀ w pc mb q ok acq sc, X.get w = some ⟨pc, .wait mb q ok acq sc⟩ →
    ∃ exit, kernel.CanonicalSpin pc exit)
include hp hX ht hl hm hT hv hspin

omit hl hT in
/-- The row-maximum read of a correction lane's final stage returns its softmax lane's maximum
word. -/
theorem max_bytes {g i ra st : Nat} {bs : List (Option Byte)} {t : Tile}
    (hg : g < L.threads) (hc : IsCorr L g) (hst : st < 2) (hTc : T (cta L g) = some t)
    (hr : At X g i ⟨ra, statRd L g st 1 bs⟩)
    (hb : bars X g i (statId st (warp L g - 8)) = t.n + 1) (hval : t.Valid p st (row L g)) :
    ReadsF32 bs (D (softLane L (cta L g) st (row L g))).rm := by
  obtain ⟨hh, hs, hss, hcta, hrow, -, hwk⟩ := partner hp hg hc hst
  have hid : statId (softStage L (softLane L (cta L g) st (row L g)))
      (warp L (softLane L (cta L g) st (row L g)) % 4) = statId st (warp L g - 8) := by
    rw [hss, hwk]
  have hloc : ∀ n, statLoc L (cta L (softLane L (cta L g) st (row L g)))
      (softStage L (softLane L (cta L g) st (row L g)))
      (row L (softLane L (cta L g) st (row L g))) n = statLoc L (cta L g) st (row L g) n :=
    fun n => by rw [hcta, hss, hrow]
  refine read_of_round hp hX ht hm hspin (statRounds ht) hg hc hst (by decide) hr hb (G0 := 0) _ rfl
    (fun i' pc hi hiu => ?_) (fun k pc a ws hw hla _ _ => ?_)
  · rw [← hid] at hi hiu
    obtain ⟨k, hk, pc', a, ws, hw, hla⟩ :=
      hv.stats.max_stored hh hs hi (by rw [hcta]; exact hTc) hiu
    rw [hloc] at hla
    exact ⟨k, hk, pc', a, ws, hw, hla, Nat.zero_le _⟩
  · rw [← hloc] at hla
    exact hv.stats.rowMax hh hs hw rfl hla t (by rw [hcta]; exact hTc)
      (by rw [hss, hrow]; exact hval)

/-- **The values of the LSE writes**, given that every valid row's softmax lane loads the
specification's scores. -/
theorem lseValues (hS : ScoresOf p L X T)
    (hB : ∀ c t st ρ, T c = some t → st < 2 → ρ < 128 → t.Valid p st ρ →
      BiasReads p L X t (softLane L c st ρ)) : LseValues p X := by
  intro b hb hd hhd r hr k hk w a bytes hw hc
  have hg : ((p.lseLoc (p.qOffset b + r) hd).at k).space = .global := rfl
  have hq1 := packedRow_lt hp hb hr
  rcases Proof.globalWriteIntentSources hX hw.intent (hc.1.symm.trans hg) with
    ⟨i, pc, bs, rfl, -, he⟩ | ⟨i, x, y, z, pc, addr, spec, rfl, -, he, hloc, hz⟩
  swap
  · exfalso
    obtain ⟨o, kt⟩ := i
    obtain ⟨t, st, bx, -, -, -, -, hTc, -, hx32, -, hz4, hrr, hal, hz1, -⟩ :=
      store_word hp hT hv hw (Frame.lt_of_get hX he) hm
    obtain ⟨-, hok⟩ := hT.ok _ _ hTc
    have hl1 := Protocol.loc_of_one hz1 hc
    rw [hal] at hl1
    have hA : (⟨p.lseLoc (p.qOffset b + r) hd, 4, false, false, .cta, 0, false⟩ : Acc).Covers
        ((p.oLoc (p.qOffset t.batch + (stageRow (t.row / 256) st + y)) t.head
          (32 * bx.val + x)).at z) := by
      rw [hl1]; exact Acc.covers_at hk
    exact o_not_lse hp (packedRow_lt hp hok.batch hrr) hok.head (by have := bx.isLt; omega)
      hz4 hq1 hhd rfl rfl hA
  obtain ⟨g, j⟩ := i
  have hgl := Frame.lt_of_get hX he
  have hbs : bytes = bs := by
    rcases hw with ⟨pc', hw⟩ | ⟨old, pc', h'⟩
    · rw [he] at hw; cases hw; rfl
    · rw [he] at h'; cases h'
  subst hbs
  have hsg : a.loc.space = .global := hc.1.symm.trans hg
  have hcw := hl.globalWr hgl he rfl hsg
  obtain ⟨t, hTc⟩ := hv.tile.wr_tile hgl he hsg
  obtain ⟨-, hok⟩ := hT.ok _ _ hTc
  obtain ⟨st, hst, hval, hloc, hz, i1, i2, ra1, ra2, bs1, bs2, rs, -, -, hr1, hr2, hb1, hb2, hrs,
    hbytes⟩ := hv.corr.lse hgl hcw he rfl hsg t hTc
  have hρ : row L g < 128 := by unfold row; omega
  obtain ⟨eq, rfl⟩ := lse_inj hp hq1 (packedRow_lt hp hok.batch hval) hk hloc hz hc
  obtain ⟨rfl, rfl⟩ := packed_row_inj hp hok.batch hb hval hr eq
  obtain ⟨S, hSa, hld⟩ := hS (cta L g) t st (row L g) hTc hst hρ hval
  have hrs' := sum_read hp hX ht hm hspin hv hT hgl hcw hst hTc hr1 hb1 hrs
  have hbr := hB _ t st _ hTc hst hρ hval
  have hms := maxStoredR_of hp hX ht hv.stats hgl hcw hst hTc hr2 hb2
  have hpos := row_rs_pos hp hT hv hTc hst hρ hval hSa hld hbr hms
  have hrm := max_bytes hp hX ht hm hv hspin hgl hcw hst hTc hr2 hb2 hval
  have h1 := hbytes _ hrm (by rw [hrs']; exact hpos.ne')
  rw [hrs', row_lse hp hT hv hTc hst hρ hval hSa hld hbr hms] at h1
  rw [h1]
  have hW : (Value.float .f32 (lse p t.batch t.head (t.rowOf st (row L g)))).bytes = 4 := rfl
  simp only [wbyte, hloc, Loc.at, Nat.add_sub_cancel_left, Value.toBytes, List.getElem?_map,
    hW, List.getElem?_range hk, Option.map_some]

end

/-! ## The written bytes and the frame -/

/-- **In a complete execution every launched thread exits.** -/
theorem exits (hX : Consistent L kernel Assumptions.all m X) (hd : Complete L X) {g : Nat}
    (hg : g < L.threads) : ∃ k pc, At X g k ⟨pc, .exit⟩ := by
  rcases hd.1 g hg with h | ⟨pc, hl⟩
  · exact (TmlFa4Fwd.noCanceled hX h).elim
  · have hne : X.tr g ≠ [] := fun h => by rw [h] at hl; cases hl
    have hpos : 0 < (X.tr g).length := List.length_pos_iff.mpr hne
    refine ⟨(X.tr g).length - 1, pc, ?_⟩
    change (X.tr g)[(X.tr g).length - 1]? = _
    rw [← List.getLast?_eq_getElem?, hl]

/-- The lane of CTA `c` at thread index `n < 512` is launched with the CTA. -/
private theorem lane_lt' (hp : Pre p L m) {c n : Nat} (hc : c < L.grid) (hn : n < 512) :
    c * L.block + n < L.threads := by
  have hb := hp.block
  unfold Launch.threads
  rw [hb]
  have := Nat.mul_le_mul_right 512 (show c + 1 ≤ L.grid by omega)
  omega

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
  (hl : LocalSafety L m X) (hm : MemFacts p L X) (hT : TileCover p L T)
  (hv : ValueFacts p L X T D)
include hp hX hl hm hT hv

/-- **The global writes of a complete execution**: every valid O byte and LSE byte is written,
and every written global byte is an O byte or an LSE byte. -/
theorem outputFrame (hd : Complete L X) : OutputFrame p X where
  written_o b hb h hh r hr d hdd k hk := by
    obtain ⟨c, t, st, ρ, hTc, rfl, rfl, hst, hρ, hrow⟩ := hT.cover b hb h hh r hr
    obtain ⟨hcg, hok⟩ := hT.ok c t hTc
    set g := epiLane L c 0
    have hgl : g < L.threads := lane_lt' hp hcg (by decide)
    have hgc : cta L g = c := epiLane_cta hp c 0
    have hge : IsEpi L g := epiLane_epi hp c 0
    obtain ⟨ke, pce, hex⟩ := exits hX hd hgl
    obtain ⟨j, -, pc', al, hst'⟩ := hv.epi.boxes_all hgl hge hex t (by rw [hgc]; exact hTc)
      ⟨st, hst⟩ ⟨d / 32, by omega⟩
    have hrow0 := hT.row_align hTc
    have hsr : stageRow (t.row / 256) ⟨st, hst⟩ + ρ = t.rowOf st ρ := by
      simp only [stageRow, Tile.rowOf]; omega
    have hwl := writebackWriteLoc hp (g := g) (tile := t.row / 256) ⟨st, hst⟩ ⟨d / 32, by omega⟩
      (d % 32) ρ k hok.batch hok.head
    rw [ite_eq_left ⟨by omega, hρ, hk, by rw [hsr, hrow]; exact hr⟩, hsr, hrow,
      show 32 * (d / 32) + d % 32 = d by omega] at hwl
    obtain ⟨o, byte, -, -, hw⟩ := Complete.store_write hX hd ⟨pc', hst'⟩ hwl
    exact ⟨_, _, _, hw, rfl, rfl, Nat.le_refl _, Nat.lt_succ_self _⟩
  written_lse b hb h hh r hr k hk := by
    obtain ⟨c, t, st, ρ, hTc, rfl, rfl, hst, hρ, hrow⟩ := hT.cover b hb h hh r hr
    obtain ⟨hcg, hok⟩ := hT.ok c t hTc
    set g := corrLane L c ⟨ρ, hρ⟩
    have hgl : g < L.threads := by
      have := lane_lt' hp hcg (n := 256 + ρ) (by omega)
      simp only [g, corrLane]; omega
    have hgc : cta L g = c := corrLane_cta hp c _
    have hgr : row L g = ρ := corrLane_row hp c _
    have hgw : IsCorr L g := corrLane_corr hp c _
    obtain ⟨ke, pce, hex⟩ := exits hX hd hgl
    obtain ⟨i, a, bs, pc', -, he, hloc, hz⟩ := hv.corr.lse_done t st hgl hgw hex
      (by rw [hgc]; exact hTc) hst (by rw [hgr]; simp only [Tile.Valid]; rw [hrow]; exact hr)
    rw [hgr, hrow] at hloc
    refine ⟨.thread (g, i), a, bs, Or.inl ⟨pc', he⟩, ?_⟩
    rw [← hloc]
    exact Acc.covers_at (by rw [hz]; exact hk)
  frame {w a bytes l} hw hc hg := by
    have hs : a.loc.space = .global := hc.1.symm.trans hg
    rcases Proof.globalWriteIntentSources hX hw.intent hs with
      ⟨i, pc, bs, rfl, -, he⟩ | ⟨i, x, y, z, pc, addr, spec, rfl, -, he, hloc, hz⟩
    · obtain ⟨g, j⟩ := i
      obtain ⟨t, st, -, -, -, -, hal, hz, hq, hh⟩ :=
        lse_word hp hl hT hv (Frame.lt_of_get hX he) he hs
      obtain ⟨c1, c2, c3, c4⟩ := hc
      rw [hal] at c2 c3 c4
      rw [hz] at c4
      refine .inr ⟨_, hq, _, hh, l.addr - (p.lseLoc (p.qOffset t.batch + t.rowOf st (row L g))
        t.head).addr, by omega, ?_⟩
      obtain ⟨ls, lc, la⟩ := l
      simp only [Params.lseLoc, globalLoc, Loc.at, Loc.mk.injEq] at c1 c2 c3 c4 ⊢
      exact ⟨hg, c2, by omega⟩
    · obtain ⟨o, kt⟩ := i
      obtain ⟨t, st, bx, -, -, -, -, hTc, -, hx32, -, hz4, hrr, hal, hz1, -⟩ :=
        store_word hp hT hv hw (Frame.lt_of_get hX he) hm
      obtain ⟨-, hok⟩ := hT.ok _ _ hTc
      left
      rw [← Protocol.loc_of_one hz1 hc, hal]
      exact outputByte_in (packedRow_lt hp hok.batch hrr) hok.head (by have := bx.isLt; omega)
        hz4

end

/-- **The kernel's result** of a complete execution, from the values of its final staging stores
(`Values/Pv.lean`) and the scores its softmax lanes load (`Values/Score.lean`). -/
theorem post_of_values (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (hl : LocalSafety L m X) (hm : MemFacts p L X) (hT : TileCover p L T)
    (hv : ValueFacts p L X T D) (hs : StagingOrders L X)
    (hspin : ∀ w pc mb q ok acq sc, X.get w = some ⟨pc, .wait mb q ok acq sc⟩ →
      ∃ exit, kernel.CanonicalSpin pc exit) (hd : Complete L X) (hF : FinalVals p L X T)
    (hS : ScoresOf p L X T)
    (hB : ∀ c t st ρ, T c = some t → st < 2 → ρ < 128 → t.Valid p st ρ →
      BiasReads p L X t (softLane L c st ρ)) {out : FinalMem}
    (hf : IsFinal L m X out) : Post p m out :=
  post_of_frame hX hf (outputValues hp hX ht hl hm hT hv hs hF)
    (lseValues hp hX ht hl hm hT hv hspin hS hB) (outputFrame hp hX hl hm hT hv hd)

end
end PTX.Kernels.TmlFa4Fwd.Proof.Values

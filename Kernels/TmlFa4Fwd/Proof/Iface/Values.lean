-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Iface.Thread
public import Kernels.TmlFa4Fwd.Proof.Math.Lse
public import Kernels.TmlFa4Fwd.Proof.Lib.Geom
public import Lemmas.Arith.Real.OnlineFold

public section

/-! # Per-thread value facts (milestone-2 interface)

The values the thread layer proves of each role's events, relative to a tile map `T` (the work
item of each CTA, `TileCover`) and the softmax lanes' row data `D` (`RowData`: the probabilities,
scales, factors, row sum and maximum the lane computed). The upper value chain
(`Protocol/Values/*.lean`) composes them with the protocol facts into `OutputValues` and
`LseValues`, and `Top/Result.lean` turns those into `Post`.

The shapes follow the old tree's `Protocol/Values/Links.lean` (`Tile`, `TileOk`, `InputsAre`,
`weightOf`, `RowData`, `SoftLink`) with one change: every role's contract mentions only values
its own events carry (loads, stores, reads, writes, copy and MMA specifications); the hand-offs
between roles (score reads, statistics reads) are protocol theorems, not thread facts. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Iface
open PTX PTX.V5 PTX.Numeric.OnlineFold

noncomputable section

/-! ## Tiles -/

/-- A CTA's work item: the batch, the head, the first query row of stage 0 and the number of
key blocks of 128 keys. -/
structure Tile where
  batch : Nat
  head : Nat
  row : Nat
  n : Nat

/-- The key of column `k` of round `u` (rounds go from the last key block down). -/
@[expose] def Tile.key (t : Tile) (u k : Nat) : Nat := 128 * (t.n - 1 - u) + k

/-- The query row (within the batch) of stage `st`'s row `ρ`. -/
@[expose] def Tile.rowOf (t : Tile) (st ρ : Nat) : Nat := t.row + 128 * st + ρ

/-- Stage `st`'s row `ρ` is a query row of the batch. -/
@[expose] def Tile.Valid (p : Params) (t : Tile) (st ρ : Nat) : Prop :=
  t.rowOf st ρ < p.qLength t.batch

/-- A tile within the parameters, whose key blocks cover every valid row's keys. -/
structure TileOk (p : Params) (t : Tile) : Prop where
  batch : t.batch < p.batch
  head : t.head < p.heads
  blocks : 0 < t.n
  keys : ∀ st < 2, ∀ ρ < 128, t.Valid p st ρ → p.keyCount t.batch (t.rowOf st ρ) ≤ 128 * t.n

/-- The work item of each CTA (`none`: the CTA finds no tile). -/
abbrev TileMap := Nat → Option Tile

/-- **The tile map covers the output once**: every query row of every head is stage `st`'s row
`ρ` of exactly one CTA's tile. Pure schedule arithmetic (`Lib/Geom.lean`). -/
structure TileCover (p : Params) (L : Launch) (T : TileMap) : Prop where
  ok : ∀ c t, T c = some t → c < L.grid ∧ TileOk p t
  cover : ∀ b < p.batch, ∀ h < p.heads, ∀ r < p.qLength b,
    ∃ c t st ρ, T c = some t ∧ t.batch = b ∧ t.head = h ∧ st < 2 ∧ ρ < 128 ∧ t.rowOf st ρ = r
  unique : ∀ {c c' t t' st st' ρ ρ'}, T c = some t → T c' = some t' → st < 2 → st' < 2 →
    ρ < 128 → ρ' < 128 → t.Valid p st ρ → t.batch = t'.batch → t.head = t'.head →
    t.rowOf st ρ = t'.rowOf st' ρ' → c = c' ∧ st = st' ∧ ρ = ρ'
  /-- A tile starts at a multiple of 256 rows (`t.row / 256` is the output tile index). -/
  row_align : ∀ {c t}, T c = some t → t.row % 256 = 0

/-- The Bias value of the tile's row at key `key` (zero outside the packed window). -/
@[expose] def biasAt (p : Params) (b h row key : Nat) : ℝ :=
  let col := p.biasColumn b row key
  if 0 ≤ col ∧ col < 1280 then (p.bias (p.qOffset b + row) h col.toNat).getD 0 else 0

/-- The weight of key column `k` of round `u` for query row `row`, from the round's scores
`S u k` (`dot` of Q and K): zero for a masked key. -/
@[expose] def weightOf (p : Params) (t : Tile) (row : Nat) (S : Nat → Nat → ℝ) (u k : Nat) : ℝ :=
  if t.key u k < p.keyCount t.batch row then
    (2 : ℝ) ^ (abiFloat p.scaleLog2Bits * (S u k + abiFloat p.invScaleBits *
      biasAt p t.batch t.head row (t.key u k)))
  else 0

/-- A softmax lane's row data: its probabilities `P u k`, scales `c u`, factors `f u`, final
row sum `rs` and row maximum `rm`. -/
structure RowData where
  P : Nat → Nat → ℝ
  c : Nat → ℝ
  f : Nat → ℝ
  rs : ℝ
  rm : ℝ

/-- Value `v` is the FP32 number `x`. -/
@[expose] def F32 (v : Value) (x : ℝ) : Prop := v = .float .f32 x

/-- The 4-byte word `v` packs the BF16 numbers `x` (low half) and `y` (high half). -/
@[expose] def Bf16Pair (v : Value) (x y : ℝ) : Prop :=
  v.bytes = 4 ∧ ∀ z < 2, v.byteAt z = (Value.float .bf16 x).byteAt z ∧
    v.byteAt (2 + z) = (Value.float .bf16 y).byteAt z

/-- Read bytes `bs` are the FP32 number `x`. -/
@[expose] def ReadsF32 (bs : List (Option Byte)) (x : ℝ) : Prop :=
  bs = ((Value.float .f32 x).toBytes).map some

/-- Read bytes `bs` are a rescale factor `f` as the correction lane uses it: the FP32 number `f`,
or the bit pattern of one (`0f3F800000`, `Correction.Sc.one`), read as `f = 1`. -/
@[expose] def ReadsScale (bs : List (Option Byte)) (f : ℝ) : Prop :=
  ReadsF32 bs f ∨ (f = 1 ∧ bs = ((Value.bits 32 (BitVec.ofNat 64 1065353216)).toBytes).map some)

/-- The Bias word holding columns `2 w`, `2 w + 1` (`w < 64`) of row `ρ` of stage `st`'s Bias
buffer in CTA `c`: two 16384-byte boxes of 64 columns, 128-byte rows, the 128-byte swizzle. -/
@[expose] def biasLoc (L : Launch) (c st ρ w : Nat) : Loc :=
  ⟨.shared, c, L.sharedBase + Sh.base (.bias ⟨st % 2, Nat.mod_lt _ (by decide)⟩) +
    16384 * (w / 32) + 128 * ρ + 16 * (w % 32 / 4 ^^^ ρ % 8) + 4 * (w % 4)⟩

/-- The Bias half the lane reads for key `key` of row `row`: the packed column's element (`none`
= the masked pattern) inside the 1280 packed columns, the TMA zero fill outside. -/
@[expose] def biasRd (p : Params) (b h row key : Nat) : Option ℝ :=
  let col := p.biasColumn b row key
  if 0 ≤ col ∧ col < 1280 then p.bias (p.qOffset b + row) h col.toNat else some 0

/-- Stage 0 of tile `t` has fewer key blocks than the tile (its causal end lies a block before
stage 1's; the loader's gap word `%r29` is `-1`). -/
@[expose] def Tile.short (t : Tile) (p : Params) : Bool :=
  decide (min ((p.kLength t.batch + 127) / 128)
    ((t.row + p.kLength t.batch - p.qLength t.batch + 255) / 128) < t.n)

/-- The first column of the `n`-th Bias copy of stage `st` of tile `t`: box `n % 2` of round
`n / 2` (key block `t.n - 1 - n / 2`) of the packed columns; a short stage 0's copies after its
first are a block to the right. -/
@[expose] def biasOrg (p : Params) (t : Tile) (st n : Nat) : Int :=
  1152 + 64 * ((n % 2 : Nat) : Int) - 128 * ((n / 2 : Nat) : Int) +
    if st = 0 ∧ n / 2 ≠ 0 ∧ t.short p = true then 128 else 0

/-- The shared base of box `q` (columns `64 q … 64 q + 63`) of Bias stage `st` of CTA `c`. -/
@[expose] def biasBoxLoc (L : Launch) (c st q : Nat) : Loc :=
  ⟨.shared, c, L.sharedBase + Sh.base (.bias ⟨st % 2, Nat.mod_lt _ (by decide)⟩) + 16384 * q⟩

/-! ## The roles' value contracts -/

/-- **The loader's copies**: what each copy reads and where it writes. The Q and Bias TMA copies
of CTA `c` fetch the tile's rows; the `n`-th K/V packet of the CTA copies key block
`t.n - 1 - n / 2` of K (`n` even) or V (`n` odd) through the page table into slot `n % 3`.
**[verify]** the packet numbering against `Ref/Loader.lean`. -/
structure LdValues (p : Params) (L : Launch) (X : Execution) (T : TileMap) : Prop where
  /-- Every `cp.async` of a loader lane belongs to packet `n := kvPackets L X g k` (block
  `n / 2` of the tile, K for even `n`, V for odd `n`): it writes the 16 bytes of elements
  `d … d + 7` of row `r` of ring slot `n % 3`, and, when the row's key is in range, reads them
  from the key's K or V row of the tile's head through the page table. Out-of-range rows are not
  stated: the copy's source size is decided per 8-row group, so a masked key may still be copied
  (16 bytes) or zero-filled. -/
  kv_src : ∀ {g k e} {s : AsyncCopy.Spec}, g < L.threads → IsLd L g → At X g k e →
    e.kind = .copy s → ∀ t, T (cta L g) = some t →
    kvPackets L X g k / 2 < t.n ∧ ∃ r d, r < 128 ∧ d < 128 ∧ d % 8 = 0 ∧ s.dst.size = 16 ∧
      s.dst.loc = kvSlotLoc L (cta L g) (kvPackets L X g k % 3) r d ∧
      (t.key (kvPackets L X g k / 2) r < p.kLength t.batch → s.src.size = 16 ∧
        s.src.loc = (if kvPackets L X g k % 2 = 0 then p.kLayout else p.vLayout).loc
          (p.page t.batch (t.key (kvPackets L X g k / 2) r / 16)) (t.head / 6)
          (t.key (kvPackets L X g k / 2) r % 16) d)
  /-- Every `cp.async` of a loader lane reads nothing (zero fill) or 16 bytes of a K or V cache
  row (masked keys of a partly valid 8-row group included). -/
  kv_any : ∀ {y jc pc} {sp : AsyncCopy.Spec}, y < L.threads → IsLd L y →
    At X y jc ⟨pc, .copy sp⟩ → sp.src.size = 0 ∨
      (sp.src.size = 16 ∧ ∃ lay : CacheLayout, ∃ page h r d, (lay = p.kLayout ∨ lay = p.vLayout) ∧
        page < p.pages ∧ h < p.kvHeads ∧ r < 16 ∧ d < 128 ∧ d % 8 = 0 ∧
        sp.src.loc = lay.loc page h r d)
  /-- The Q copies of stage `st` use the Q map; the Bias copies the Bias map. -/
  tma_map : ∀ {g k e a} {sp : TensorCopy.Spec}, g < L.threads → At X g k e →
    e.kind = .tensorIssue a sp → a = p.qMapAddress ∨ a = p.biasMapAddress
  /-- A tensor copy completing on Q-full object `st` is box `q < 2` of Q stage `st` of the
  tile (old `ld_q_origin`, `inputSpec`): the Q map at origin
  `(64 q, qOffset + row + 128 st, head)`, into the stage's box `q`. -/
  q_box : ∀ {g k e a} {sp : TensorCopy.Spec} {st : Fin 2}, g < L.threads → At X g k e →
    e.kind = .tensorIssue a sp → sp.mbar = (Mb.qFull st).loc L (cta L g) →
    ∀ t, T (cta L g) = some t → ∃ q < 2, a = p.qMapAddress ∧
      sp.toTensorBox = ⟨2, p.qMap, ![((64 * q : Nat) : Int),
        ((p.qOffset t.batch + t.row + 128 * st.val : Nat) : Int), ((t.head : Nat) : Int)],
        qBoxLoc L (cta L g) st.val q, none⟩
  /-- A tensor copy completing on Bias-full object `st` is the `n`-th of its lane on the object
  (`n` = `issues`) and loads round `n / 2 < t.n`: the Bias map's box at column `biasOrg p t st n`,
  the stage's first query row and the tile's head, into box `n % 2` of the stage's Bias buffer. -/
  bias_box : ∀ {g k e a} {sp : TensorCopy.Spec} {st : Fin 2}, g < L.threads → At X g k e →
    e.kind = .tensorIssue a sp → sp.mbar = (Mb.biasFull st).loc L (cta L g) →
    ∀ t, T (cta L g) = some t → a = p.biasMapAddress ∧
      issues L X g k (.biasFull st) / 2 < t.n ∧
      sp.toTensorBox = ⟨2, p.biasMap, ![biasOrg p t st.val (issues L X g k (.biasFull st)),
        ((p.qOffset t.batch + t.row + 128 * st.val : Nat) : Int), ((t.head : Nat) : Int)],
        biasBoxLoc L (cta L g) st.val (issues L X g k (.biasFull st) % 2), none⟩

/-- **The softmax lane's link** (old `SoftLink`): if every score load of round `u` returns the
round's scores `S u`, the lane's probability stores pack its row data's `P`, and, once the lane
stored its row maximum (after all its rounds), its row data is the online fold of the tile's
weights with last scale `2 ^ (-s · rm)`. -/
@[expose] def SoftLink (p : Params) (L : Launch) (X : Execution) (T : TileMap)
    (D : Nat → RowData) : Prop :=
  ∀ h < L.threads, IsSoft L h → ∀ S : Nat → Nat → ℝ,
    (∀ i a j u vals, X.TLd (h, i) a vals .s32x32b → j < vals.length →
      polls L X h i (.sFull ⟨softStage L h % 2, Nat.mod_lt _ (by decide)⟩) = u + 1 →
      vals[j]? = some (.float .f32 (S u ((tcDataCell32 L h a j).column - 128 * softStage L h)))) →
    (∀ i a vals j u x y, X.TSt (h, i) a vals .s32x32b → j < vals.length →
      polls L X h i (.sFull ⟨softStage L h % 2, Nat.mod_lt _ (by decide)⟩) = u + 1 →
      (tcDataCell32 L h a j).column = 128 * softStage L h + 64 + x →
      y = (D h).P u (2 * x) → ∃ v, vals[j]? = some v ∧ Bf16Pair v y ((D h).P u (2 * x + 1))) ∧
    ∀ t, T (cta L h) = some t → t.Valid p (softStage L h) (row L h) →
    (∃ k pc a bs, At X h k ⟨pc, .wr a bs⟩ ∧
      a.loc = statLoc L (cta L h) (softStage L h) (row L h) 1) →
    (∀ i pc a bs u w, At X h i ⟨pc, .rd a bs⟩ →
      a.loc = biasLoc L (cta L h) (softStage L h) (row L h) w →
      polls L X h i (.sFull ⟨softStage L h % 2, Nat.mod_lt _ (by decide)⟩) = u + 1 →
      (u ≠ 0 ∨ t.key u (2 * w) < p.keyCount t.batch (t.rowOf (softStage L h) (row L h))) →
      bs = ((biasValue (biasRd p t.batch t.head (t.rowOf (softStage L h) (row L h))
          (t.key u (2 * w)))).toBytes ++
        (biasValue (biasRd p t.batch t.head (t.rowOf (softStage L h) (row L h))
          (t.key u (2 * w + 1)))).toBytes).map some) →
      Fold t.n (weightOf p t (t.rowOf (softStage L h) (row L h)) S) (D h).P (D h).c (D h).f
        (D h).rs ∧
      (D h).c (t.n - 1) = (2 : ℝ) ^ (-(abiFloat p.scaleLog2Bits * (D h).rm))

/-- **The softmax lane's statistics stores**: word 0 holds the factor of round `u`
(`1 ≤ u < t.n`, stored in round `u`, after the lane's `u` statistics-barrier arrivals of rounds
`0 … u - 1`; when the lazy rescale keeps the maximum the stored word is the bit pattern of 1.0),
then the row sum (after all `t.n` round arrivals, before the final one); word 1 the row maximum
(for a valid row; a padding row may store `-∞`). -/
structure SoftStats (p : Params) (L : Launch) (X : Execution) (T : TileMap) (D : Nat → RowData) :
    Prop where
  factor : ∀ {h k e} {a : Acc} {bs : List Byte}, h < L.threads → IsSoft L h → At X h k e →
    e.kind = .wr a bs → a.loc = statLoc L (cta L h) (softStage L h) (row L h) 0 →
    ∀ t, T (cta L h) = some t → ∀ u, bars X h k (statId (softStage L h) (warp L h % 4)) = u →
      1 ≤ u ∧ u ≤ t.n ∧ (u < t.n → bs = (Value.float .f32 ((D h).f u)).toBytes ∨
        ((D h).f u = 1 ∧ bs = (Value.bits 32 (BitVec.ofNat 64 1065353216)).toBytes)) ∧
        (u = t.n → bs = (Value.float .f32 ((D h).rs)).toBytes)
  rowMax : ∀ {h k e} {a : Acc} {bs : List Byte}, h < L.threads → IsSoft L h → At X h k e →
    e.kind = .wr a bs → a.loc = statLoc L (cta L h) (softStage L h) (row L h) 1 →
    ∀ t, T (cta L h) = some t → t.Valid p (softStage L h) (row L h) →
    bs = (Value.float .f32 ((D h).rm)).toBytes
  /-- The statistics arrival of ordinal `t.n` (the final one) follows the row-maximum store. -/
  max_stored : ∀ {h i pc cnt md t}, h < L.threads → IsSoft L h →
    At X h i ⟨pc, .bar (statId (softStage L h) (warp L h % 4)) cnt md⟩ →
    T (cta L h) = some t → bars X h i (statId (softStage L h) (warp L h % 4)) = t.n →
    ∃ k < i, ∃ pc' a bs, At X h k ⟨pc', .wr a bs⟩ ∧
      a.loc = statLoc L (cta L h) (softStage L h) (row L h) 1

/-- The statistics word read of a correction lane (plain `ld.shared.f32`). -/
abbrev statRd (L : Launch) (g st n : Nat) (bs : List (Option Byte)) : Kind :=
  .rd ⟨statLoc L (cta L g) st (row L g) n, 4, false, false, .cta, 0, false⟩ bs

/-- **The correction lane's values**, for the tile map `T`. Rounds of stage `st`: the lane's
statistics-barrier syncs are one at the start, one per rescale round `u = 1 … t.n - 1`, and one
final, so a read after `u + 1` syncs reads what the softmax lane stored after `u` arrivals
(`SoftStats.factor`), and the final reads follow `t.n + 1` syncs.

* `rescale`: a rescale store of round `u` (after `u` P-full arrivals of its stage) is the loaded
  accumulator times the factor the lane read after `u + 1` syncs;
* `skip`: a round `1 ≤ u < t.n` that the lane completes (its `u + 1`-th P-full arrival) and in
  which it stores no rescale of a cell read a factor `≥ 1` (the warp's ballot of `f < 1` was
  empty);
* `final`: a staging write is the final accumulator over the row sum read after `t.n + 1` syncs;
* `lse`, `lse_done`: the LSE word of each valid row, from the row sum and maximum of the final
  reads. -/
structure CorrValues (p : Params) (L : Launch) (X : Execution) (T : TileMap) : Prop where
  rescale : ∀ {g k a vals j}, g < L.threads → IsCorr L g → X.TSt (g, k) a vals .s32x32b →
    j < vals.length → ∃ k' a' vals' x i ra bs f st u, k' < k ∧ X.TLd (g, k') a' vals' .s32x32b ∧
      tcDataCell32 L g a' j = tcDataCell32 L g a j ∧ vals'[j]? = some (.float .f32 x) ∧
      i < k ∧ At X g i ⟨ra, statRd L g st 0 bs⟩ ∧ ReadsScale bs f ∧
      vals[j]? = some (.float .f32 (x * f)) ∧ st < 2 ∧ Tm.InO st (tcDataCell32 L g a j) ∧
      bars X g i (statId st (warp L g - 8)) = u + 1 ∧
      arrs L X g k (.pFull ⟨st % 2, Nat.mod_lt _ (by decide)⟩) = u
  skip : ∀ {g st u i d ra bs f}, g < L.threads → IsCorr L g → st < 2 → d < 128 →
    At X g i ⟨ra, statRd L g st 0 bs⟩ → ReadsScale bs f →
    bars X g i (statId st (warp L g - 8)) = u + 1 → 1 ≤ u → (∀ t, T (cta L g) = some t → u < t.n) →
    (∃ k', u + 1 ≤ Tm.pArr L X g st k') →
    (¬ ∃ k a vals j, X.TSt (g, k) a vals .s32x32b ∧ j < vals.length ∧
      tcDataCell32 L g a j = ⟨cta L g, row L g, 256 + 128 * st + d⟩ ∧
      arrs L X g k (.pFull ⟨st % 2, Nat.mod_lt _ (by decide)⟩) = u) →
    1 ≤ f
  final : ∀ {g k e} {a : Acc} {bs : List Byte}, g < L.threads → IsCorr L g → At X g k e →
    e.kind = .wr a bs → a.loc.space = .shared → ∃ st d, st < 2 ∧ d < 128 ∧
      a.loc = stageLoc L (cta L g) st (row L g) d 0 ∧ a.size = 4 ∧
      ∃ i a' vals j x, i < k ∧ X.TLd (g, i) a' vals .s32x32b ∧ j < vals.length ∧
        tcDataCell32 L g a' j = ⟨cta L g, row L g, 256 + 128 * st + d⟩ ∧
        polls L X g i (.oFull ⟨st % 2, Nat.mod_lt _ (by decide)⟩) = 1 ∧
        vals[j]? = some (.float .f32 x) ∧
      ∃ i2 ra bs2 rs, i2 < k ∧ At X g i2 ⟨ra, statRd L g st 0 bs2⟩ ∧
        (∀ t, T (cta L g) = some t → bars X g i2 (statId st (warp L g - 8)) = t.n + 1) ∧
        ReadsF32 bs2 rs ∧ bs = (Value.float .f32 (x * (if rs ≠ 0 then rs⁻¹ else 1))).toBytes
  /-- `rescale` with the rescale's round through `Tm.pArr`, and its load of the same round. -/
  rescale_ld : ∀ {g k a vals j}, g < L.threads → IsCorr L g → X.TSt (g, k) a vals .s32x32b →
    j < vals.length → ∃ k' a' vals' x i ra bs f st, k' < k ∧ X.TLd (g, k') a' vals' .s32x32b ∧
      tcDataCell32 L g a' j = tcDataCell32 L g a j ∧ vals'[j]? = some (.float .f32 x) ∧
      i < k ∧ At X g i ⟨ra, statRd L g st 0 bs⟩ ∧ ReadsScale bs f ∧
      vals[j]? = some (.float .f32 (x * f)) ∧ st < 2 ∧ Tm.InO st (tcDataCell32 L g a j) ∧
      bars X g i (statId st (warp L g - 8)) = Tm.pArr L X g st k + 1 ∧
      Tm.pArr L X g st k' = Tm.pArr L X g st k
  /-- A load of stage `st` after the lane's O-full poll of the stage is of P-full count `t.n`. -/
  final_round : ∀ {g i a vals st t}, g < L.threads → IsCorr L g → X.TLd (g, i) a vals .s32x32b →
    (∀ j < vals.length, Tm.InO st (tcDataCell32 L g a j)) →
    polls L X g i (.oFull ⟨st % 2, Nat.mod_lt _ (by decide)⟩) = 1 → T (cta L g) = some t →
    Tm.pArr L X g st i = t.n
  /-- Before a final staging write of stage `st` the lane read the factor of every rescale round
  `1 ≤ u < t.n` (after `u + 1` statistics syncs). -/
  factor_rd : ∀ {g k e st ρ d t} {a : Acc} {bs : List Byte}, g < L.threads → IsCorr L g →
    At X g k e → e.kind = .wr a bs → a.loc = stageLoc L (cta L g) st ρ d 0 →
    T (cta L g) = some t → st < 2 → ∀ u, 1 ≤ u → u < t.n → ∃ i < k, ∃ ra bs',
      At X g i ⟨ra, statRd L g st 0 bs'⟩ ∧ bars X g i (statId st (warp L g - 8)) = u + 1
  /-- An LSE write is of a valid row, from the final reads of its row sum `rs` and maximum; the
  maximum word is stated through `ReadsF32` (the lane also accepts `-∞`), and the value only for
  `rs ≠ 0` (the lane writes `-∞` otherwise). -/
  lse : ∀ {g k e} {a : Acc} {bs : List Byte}, g < L.threads → IsCorr L g → At X g k e →
    e.kind = .wr a bs → a.loc.space = .global → ∀ t, T (cta L g) = some t →
    ∃ st < 2, t.Valid p st (row L g) ∧
      a.loc = p.lseLoc (p.qOffset t.batch + t.rowOf st (row L g)) t.head ∧ a.size = 4 ∧
      ∃ i1 i2 ra1 ra2 bs1 bs2 rs, i1 < k ∧ i2 < k ∧ At X g i1 ⟨ra1, statRd L g st 0 bs1⟩ ∧
        At X g i2 ⟨ra2, statRd L g st 1 bs2⟩ ∧
        bars X g i1 (statId st (warp L g - 8)) = t.n + 1 ∧
        bars X g i2 (statId st (warp L g - 8)) = t.n + 1 ∧ ReadsF32 bs1 rs ∧
        ∀ rm, ReadsF32 bs2 rm → rs ≠ 0 → bs = (Value.float .f32
          ((abiFloat p.scaleLog2Bits * rm + Real.logb 2 rs) * Math.ln2F)).toBytes
  /-- A correction lane that exits has written the LSE word of each valid row of its tile. -/
  lse_done : ∀ {g k pc} t st, g < L.threads → IsCorr L g → At X g k ⟨pc, .exit⟩ →
    T (cta L g) = some t → st < 2 → t.Valid p st (row L g) →
    ∃ i a bs pc', i < k ∧ At X g i ⟨pc', .wr a bs⟩ ∧
      a.loc = p.lseLoc (p.qOffset t.batch + t.rowOf st (row L g)) t.head ∧ a.size = 4

/-- **The output warp's stores**: every tensor store uses the O map and reads the staging bytes
of its stage. -/
structure EpiValues (p : Params) (L : Launch) (X : Execution) (T : TileMap) : Prop where
  map : ∀ {g k e a} {sp : TensorStore.Spec}, g < L.threads → IsEpi L g → At X g k e →
    e.kind = .tensorStore a sp → a = p.oMapAddress
  /-- A lane that exits has issued its tile's eight boxes (four per stage). -/
  boxes : ∀ {g k pc}, g < L.threads → IsEpi L g → At X g k ⟨pc, .exit⟩ → ∀ t,
    T (cta L g) = some t → lane L g = 0 →
    (pre X g k).countP (fun e => match e.kind with | .tensorStore .. => true | _ => false) = 8
  /-- Every tensor store of an output lane of a CTA with a tile is subbox `sub` of stage `st` of
  the tile through the O map (`Epilogue.writebackStoreSpec`). -/
  store_spec : ∀ {g k e a} {sp : TensorStore.Spec}, g < L.threads → IsEpi L g → At X g k e →
    e.kind = .tensorStore a sp → ∀ t, T (cta L g) = some t → ∃ (st : Fin 2) (sub : Fin 4),
      sp = Epilogue.writebackStoreSpec p L g t.batch t.head (t.row / 256) st sub
  /-- An output lane that exits, of a CTA with a tile, has issued every subbox of both stages. -/
  boxes_all : ∀ {g k pc}, g < L.threads → IsEpi L g → At X g k ⟨pc, .exit⟩ → ∀ t,
    T (cta L g) = some t → ∀ (st : Fin 2) (sub : Fin 4), ∃ j < k, ∃ pc' a,
      At X g j ⟨pc', .tensorStore a (Epilogue.writebackStoreSpec p L g t.batch t.head
        (t.row / 256) st sub)⟩

/-- **The work of the CTAs with a tile**: MMAs, generic global writes and tensor stores are made
only in CTAs with a tile (the roles' scheduler scans end with `T`). -/
structure TileFacts (L : Launch) (X : Execution) (T : TileMap) : Prop where
  mma_tile : ∀ {i d s acc mask}, X.MmaIssue i d s acc mask → ∃ t, T (cta L i.1) = some t
  wr_tile : ∀ {g k pc a bs}, g < L.threads → At X g k ⟨pc, .wr a bs⟩ →
    a.loc.space = .global → ∃ t, T (cta L g) = some t
  store_tile : ∀ {g k pc al sp}, g < L.threads → At X g k ⟨pc, .tensorStore al sp⟩ →
    ∃ t, T (cta L g) = some t

/-- **The value facts** of an execution, for the tile map `T` and the softmax row data `D`. -/
structure ValueFacts (p : Params) (L : Launch) (X : Execution) (T : TileMap)
    (D : Nat → RowData) : Prop where
  ld : LdValues p L X T
  soft : SoftLink p L X T D
  stats : SoftStats p L X T D
  corr : CorrValues p L X T
  epi : EpiValues p L X T
  tile : TileFacts L X T

end
end PTX.Kernels.TmlFa4Fwd.Proof.Iface

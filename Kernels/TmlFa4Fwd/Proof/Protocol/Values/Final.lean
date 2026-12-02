-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Math.Attention

public section

/-! # The final values of a row

The softmax lane of a tile's row (`softLane`) and what its row data gives once its score loads
return the specification's dot products (`ScoreLoads`, from `Values/Score.lean`):

* `row_fold`: the row data is the online fold of the specification's weights, with the last
  scale of the row maximum;
* `row_final`: an accumulator rescaled by the row's factors is, after the last round and over
  the row sum, the row's attention (also through the correction lane's guarded reciprocal);
* `row_lse`: the row sum and maximum give the row's log-sum-exp.

Ported from the old `Protocol/Values/Final.lean` (`softLane_spec`, `row_fold`, `final_attention`,
`row_lse`); the accumulator recursion (`acc`/`before`) is `Values/Pv.lean`'s. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Values
open PTX PTX.Numeric.OnlineFold
open PTX.Kernels.TmlFa4Fwd.Proof.Iface
open PTX.Kernels.TmlFa4Fwd.Proof.Math (specW ScoresAre ValuesAre numer)

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {T : TileMap}
  {D : Nat → RowData}

/-- The softmax lane of stage `st`'s row `ρ` of CTA `c`. -/
@[expose] def softLane (L : Launch) (c st ρ : Nat) : Nat := c * L.block + 128 * st + ρ

/-- The softmax lane of a row of a launched CTA. -/
theorem softLane_spec (hp : Pre p L m) {c st ρ : Nat} (hc : c < L.grid) (hst : st < 2)
    (hρ : ρ < 128) :
    softLane L c st ρ < L.threads ∧ IsSoft L (softLane L c st ρ) ∧
      softStage L (softLane L c st ρ) = st ∧ cta L (softLane L c st ρ) = c ∧
      row L (softLane L c st ρ) = ρ := by
  have hb := hp.block
  unfold softLane IsSoft softStage warp cta row Launch.threads
  rw [hb]
  have := Nat.mul_le_mul_right 512 (show c + 1 ≤ L.grid by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **The score loads of a softmax lane return `S`**: the premise of `Iface.SoftLink`. -/
@[expose] def ScoreLoads (L : Launch) (X : Execution) (h : Nat) (S : Nat → Nat → ℝ) : Prop :=
  ∀ i a j u vals, X.TLd (h, i) a vals .s32x32b → j < vals.length →
    polls L X h i (.sFull ⟨softStage L h % 2, Nat.mod_lt _ (by decide)⟩) = u + 1 →
    vals[j]? = some (.float .f32 (S u ((tcDataCell32 L h a j).column - 128 * softStage L h)))

/-- **The Bias reads of a softmax lane return the tile's Bias** (the Bias-read premise of
`Iface.SoftLink`): a read of Bias word `w` in round `u` holds the row's Bias at the keys of
columns `2 w` and `2 w + 1`, unless the key is masked in the first round (a short stage 0 loads
the Bias of earlier, attended keys there; the causal mask zeroes those weights). -/
@[expose] def BiasReads (p : Params) (L : Launch) (X : Execution) (t : Tile) (h : Nat) : Prop :=
  ∀ i pc a bs u w, At X h i ⟨pc, .rd a bs⟩ →
    a.loc = biasLoc L (cta L h) (softStage L h) (row L h) w →
    polls L X h i (.sFull ⟨softStage L h % 2, Nat.mod_lt _ (by decide)⟩) = u + 1 →
    (u ≠ 0 ∨ t.key u (2 * w) < p.keyCount t.batch (t.rowOf (softStage L h) (row L h))) →
    bs = ((biasValue (biasRd p t.batch t.head (t.rowOf (softStage L h) (row L h))
        (t.key u (2 * w)))).toBytes ++
      (biasValue (biasRd p t.batch t.head (t.rowOf (softStage L h) (row L h))
        (t.key u (2 * w + 1)))).toBytes).map some

/-- The softmax lane of row `ρ` of stage `st` of CTA `c` stored its row maximum. -/
@[expose] def MaxStoredAt (L : Launch) (X : Execution) (c st ρ : Nat) : Prop :=
  ∃ k pc a bs, At X (softLane L c st ρ) k ⟨pc, .wr a bs⟩ ∧ a.loc = statLoc L c st ρ 1

/-- A final statistics read of a correction lane (after `t.n + 1` syncs) follows its row's
softmax lane's row-maximum store. -/
@[expose] def MaxStoredR (L : Launch) (X : Execution) (T : TileMap) : Prop :=
  ∀ {g i ra st n : Nat} {bs : List (Option Byte)} {t : Tile}, g < L.threads → IsCorr L g →
    st < 2 → T (cta L g) = some t → At X g i ⟨ra, statRd L g st n bs⟩ →
    bars X g i (statId st (warp L g - 8)) = t.n + 1 → MaxStoredAt L X (cta L g) st (row L g)

/-- **Every valid row's softmax lane loads the specification's scores** (`Values/Score.lean`):
some scores `S` that are the dot products at the row's unmasked keys, and that its score loads
return. -/
@[expose] def ScoresOf (p : Params) (L : Launch) (X : Execution) (T : TileMap) : Prop :=
  ∀ c t st ρ, T c = some t → st < 2 → ρ < 128 → t.Valid p st ρ →
    ∃ S, ScoresAre p t (t.rowOf st ρ) S ∧ ScoreLoads L X (softLane L c st ρ) S

section
variable (hp : Pre p L m) (hT : TileCover p L T) (hv : ValueFacts p L X T D)
include hp hT hv

/-- **The running softmax of a valid row**, once its lane's score loads return the
specification's dot products. -/
theorem row_fold {c : Nat} {t : Tile} (hc : T c = some t) {st ρ : Nat} (hst : st < 2)
    (hρ : ρ < 128) (hval : t.Valid p st ρ) {S : Nat → Nat → ℝ}
    (hS : ScoresAre p t (t.rowOf st ρ) S) (hld : ScoreLoads L X (softLane L c st ρ) S)
    (hb : BiasReads p L X t (softLane L c st ρ)) (hms : MaxStoredAt L X c st ρ) :
    Fold t.n (specW p t (t.rowOf st ρ)) (D (softLane L c st ρ)).P (D (softLane L c st ρ)).c
      (D (softLane L c st ρ)).f (D (softLane L c st ρ)).rs ∧
    (D (softLane L c st ρ)).c (t.n - 1) =
      (2 : ℝ) ^ (-(abiFloat p.scaleLog2Bits * (D (softLane L c st ρ)).rm)) := by
  obtain ⟨hcg, -⟩ := hT.ok c t hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := softLane_spec hp hcg hst hρ
  obtain ⟨-, hf⟩ := hv.soft _ h1 h2 S hld
  obtain ⟨hF, hm⟩ := hf t (by rw [h4]; exact hc) (by rw [h3, h5]; exact hval)
    (by rw [h3, h4, h5]; exact hms) hb
  rw [h3, h5] at hF
  exact ⟨Math.fold_spec hS hF, hm⟩

/-- **The row sum of a valid row is positive.** -/
theorem row_rs_pos {c : Nat} {t : Tile} (hc : T c = some t) {st ρ : Nat} (hst : st < 2)
    (hρ : ρ < 128) (hval : t.Valid p st ρ) {S : Nat → Nat → ℝ}
    (hS : ScoresAre p t (t.rowOf st ρ) S) (hld : ScoreLoads L X (softLane L c st ρ) S)
    (hb : BiasReads p L X t (softLane L c st ρ)) (hms : MaxStoredAt L X c st ρ) :
    0 < (D (softLane L c st ρ)).rs := by
  obtain ⟨-, hok⟩ := hT.ok c t hc
  exact Math.rs_pos (row_fold hp hT hv hc hst hρ hval hS hld hb hms).1 hok.blocks
    (hok.keys st hst ρ hρ hval) (Math.mass_pos_row hp hok hval)

/-- **The final value of a valid row**: an accumulator of column `d` rescaled by the row's
factors, over the row sum (through the correction lane's guarded reciprocal), is the row's
attention. -/
theorem row_final {c : Nat} {t : Tile} (hc : T c = some t) {st ρ : Nat} (hst : st < 2)
    (hρ : ρ < 128) (hval : t.Valid p st ρ) {S : Nat → Nat → ℝ}
    (hS : ScoresAre p t (t.rowOf st ρ) S) (hld : ScoreLoads L X (softLane L c st ρ) S)
    (hb : BiasReads p L X t (softLane L c st ρ)) (hms : MaxStoredAt L X c st ρ)
    {d : Nat} {V : Nat → Nat → ℝ} (hV : ValuesAre p t (t.rowOf st ρ) d V) {a : Nat → ℝ}
    (h0 : a 0 = ∑ k ∈ Finset.range 128, (D (softLane L c st ρ)).P 0 k * V 0 k)
    (hs : ∀ u, u + 1 < t.n → a (u + 1) = a u * (D (softLane L c st ρ)).f (u + 1) +
      ∑ k ∈ Finset.range 128, (D (softLane L c st ρ)).P (u + 1) k * V (u + 1) k) :
    a (t.n - 1) * (if (D (softLane L c st ρ)).rs ≠ 0 then (D (softLane L c st ρ)).rs⁻¹
      else 1) = attention p t.batch t.head (t.rowOf st ρ) d := by
  obtain ⟨-, hok⟩ := hT.ok c t hc
  obtain ⟨hF, -⟩ := row_fold hp hT hv hc hst hρ hval hS hld hb hms
  have hkeys := hok.keys st hst ρ hρ hval
  rw [Math.final_div (row_rs_pos hp hT hv hc hst hρ hval hS hld hb hms)]
  exact Math.final_attention hF hok.blocks hkeys (Math.acc_final hF hok.blocks hkeys hV h0 hs)

/-- **The log-sum-exp of a valid row** from its row sum and maximum. -/
theorem row_lse {c : Nat} {t : Tile} (hc : T c = some t) {st ρ : Nat} (hst : st < 2)
    (hρ : ρ < 128) (hval : t.Valid p st ρ) {S : Nat → Nat → ℝ}
    (hS : ScoresAre p t (t.rowOf st ρ) S) (hld : ScoreLoads L X (softLane L c st ρ) S)
    (hb : BiasReads p L X t (softLane L c st ρ)) (hms : MaxStoredAt L X c st ρ) :
    (abiFloat p.scaleLog2Bits * (D (softLane L c st ρ)).rm +
        Real.logb 2 (D (softLane L c st ρ)).rs) * Math.ln2F =
      lse p t.batch t.head (t.rowOf st ρ) := by
  obtain ⟨-, hok⟩ := hT.ok c t hc
  obtain ⟨hF, hm⟩ := row_fold hp hT hv hc hst hρ hval hS hld hb hms
  exact Math.row_lse_ln2 hF hm (hok.keys st hst ρ hρ hval) (Math.mass_pos_row hp hok hval)

end

end
end PTX.Kernels.TmlFa4Fwd.Proof.Values

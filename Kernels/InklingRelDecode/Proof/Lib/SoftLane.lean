-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Spec
public import Lemmas.Flow.PollRounds
public import Kernels.InklingRelDecode.Proof.Lib.PvFold
import Lemmas.Cluster.Unit

public section

/-! # What a softmax lane works on

The thread `t` of a CTA takes the row `t % 16 + t / 32 % 4 * 16` of the score tile (token
`row / 6`, head `row % 6` of the CTA's head group) and the 64 columns from `t / 16 % 2 * 64` of each
block. In round `i` the block is `splits * i + x`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

/-- The row of the score tile of the thread `t` of a CTA. -/
@[expose] def softRow (t : Nat) : Nat := t % 16 + t / 32 % 4 * 16

/-- The key of the column `j` of the thread's half in round `i`. -/
@[expose] def laneKey (Q : Params) (L : Launch) (g i j : Nat) : Nat :=
  128 * (Q.splits * i + (L.ctaidOf (g / L.block)).get .x) + 64 * (g % L.block / 16 % 2) + j

/-- The head of the thread's row. -/
@[expose] def laneHead (L : Launch) (g : Nat) : Nat :=
  (L.ctaidOf (g / L.block)).get .y * 6 + softRow (g % L.block) % 6

/-- The specification's score of the thread's row and the key of column `j` in round `i`. -/
@[expose] noncomputable def laneScore (Q : Params) (L : Launch) (g i j : Nat) : ℝ :=
  score Q ((L.ctaidOf (g / L.block)).get .z) (softRow (g % L.block) / 6) (laneHead L g)
    (laneKey Q L g i j)

/-- The specification's bias of the same. -/
@[expose] noncomputable def laneBias (Q : Params) (L : Launch) (g i j : Nat) : ℝ :=
  bias Q ((L.ctaidOf (g / L.block)).get .z) (softRow (g % L.block) / 6) (laneHead L g)
    (laneKey Q L g i j)

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # What a query half is

Half `j` of lane `tid` is the element of the query tensor at the row `qTileRow tid (j / 16)` of
the tile (token `row / 6`, head `6 y + row % 6` of the CTA's head block) and the column `qDim`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib

/-- The tile row of the group `gp` of lane `tid`. -/
@[expose] def qTileRow (tid gp : Nat) : Nat := tid / 8 % 16 + 16 * gp

/-- The query element at tile row `row` and column `d` of the CTA `c`. -/
@[expose] noncomputable def qMat (Q : Params) (L : Launch) (c row d : Nat) : ℝ :=
  Q.q (Q.qStart ((L.ctaidOf c).get .z) + row / 6) ((L.ctaidOf c).get .y * 6 + row % 6) d

/-- The column of half `j` of lane `tid`. -/
@[expose] def qDim (tid j : Nat) : Nat := 8 * (tid % 8) + j % 16 % 8 + 64 * (j % 16 / 8)

/-- The element half `j` of thread `g` holds. -/
@[expose] noncomputable def qElem (Q : Params) (L : Launch) (g j : Nat) : ℝ :=
  qMat Q L (g / L.block) (qTileRow (g % L.block) (j / 16)) (qDim (g % L.block) j)

/-- **A row loads**: it is a row of the tile and its token is a valid token of the request. -/
@[expose] def QRowValid (Q : Params) (L : Launch) (c row : Nat) : Prop :=
  row < 60 ∧ row / 6 < Q.qLen ((L.ctaidOf c).get .z)

/-- **A row group loads.** -/
@[expose] def QValid (Q : Params) (L : Launch) (g gp : Nat) : Prop :=
  QRowValid Q L (g / L.block) (qTileRow (g % L.block) gp)

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # What the score loads of a lane return

The score load of the poll round `r + 1` returns, for a row that loads, the specification's scores
of the lane's row and the keys of its half of the block of round `r`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof

/-- **The score loads of thread `g` return the specification's scores.** -/
@[expose] def ScoreEv (Q : Params) (L : Launch) (g : Nat) (X : Execution) : Prop :=
  ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
    QRowValid Q L (g / L.block) (softRow (g % L.block)) → ∀ j < 64,
      vals[j]? = some (.float .f32 (laneScore Q L g (pollRound 1257 ((X.tr g).take k) - 1) j))

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # What the bias loads of a lane return

The bias load of column `j` of the preloads (pc `680 + 2 j`) returns the specification's bias of
the key of the round the polls of `s_ready` before it count, the loop's (pc `1124 + 2 j`) that of
the next round. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof

/-- **The bias loads of thread `g` return the specification's biases.** -/
@[expose] def BiasEv (Q : Params) (L : Launch) (g : Nat) (X : Execution) : Prop :=
  ∀ k pc a bs j, j < 64 → X.get (g, k) = some ⟨pc, .rd a bs⟩ →
    (pc = 680 + 2 * j → rebuild 3 bs =
      .ok (Value.float .bf16 (laneBias Q L g (pollRound 1257 ((X.tr g).take k)) j))) ∧
    (pc = 1124 + 2 * j → rebuild 3 bs =
      .ok (Value.float .bf16 (laneBias Q L g (pollRound 1257 ((X.tr g).take k) + 1) j)))

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # The fold of the lane's row

The fold's state after `n` blocks and the block of round `n` for the row of a thread, in the
kernel's domain. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

/-- The fold's state of the lane's row after `n` blocks. -/
@[expose] noncomputable def laneSt (Q : Params) (L : Launch) (g n : Nat) : Lib.SoftFold.St :=
  Lib.SoftRow.kSt Q ((L.ctaidOf (g / L.block)).get .z) ((L.ctaidOf (g / L.block)).get .x)
    (Lib.softRow (g % L.block) / 6) (Lib.laneHead L g) 0 n

/-- The lane's block of the round `n`. -/
@[expose] noncomputable def laneBlk (Q : Params) (L : Launch) (g n : Nat) : List (ℝ × ℝ) :=
  Lib.SoftRow.kBlk Q ((L.ctaidOf (g / L.block)).get .z) ((L.ctaidOf (g / L.block)).get .x)
    (Lib.softRow (g % L.block) / 6) (Lib.laneHead L g) 0 n

theorem laneSt_succ (Q : Params) (L : Launch) (g n : Nat) :
    laneSt Q L g (n + 1) =
      SoftFold.step (Q.scale * log2eF32) (laneBlk Q L g n) (laneSt Q L g n) :=
  Lib.SoftRow.kSt_succ _ _ _ _ _ _ _

theorem laneSt_zero (Q : Params) (L : Launch) (g : Nat) : (laneSt Q L g 0).m = ⊥ := rfl

/-- **The probability word of column `c` of the lane's half in round `i`**: the exponential of
the visible key's score relative to the maximum the round uses, zero for a key not seen. -/
@[expose] noncomputable def lanePw (Q : Params) (L : Launch) (g i c : Nat) : ℝ :=
  if laneKey Q L g i c ≤ Q.past ((L.ctaidOf (g / L.block)).get .z) + softRow (g % L.block) / 6 then
    pExp (Q.scale * log2eF32) (mUseOf (Q.scale * log2eF32) (laneBlk Q L g i) (laneSt Q L g i))
      (laneBias Q L g i c * (1 / Q.scale) + laneScore Q L g i c, 0)
  else 0

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

/-- Coordinates in the kernel's grid of unit clusters, numbered with request fastest. -/
theorem coordinates {Q L m} (hp : Pre Q L m) {c : Nat} (hc : c<L.grid) :
    L.ctaidOf c = ⟨c/(kvHeads*Q.b),c/Q.b%kvHeads,c%Q.b⟩ := by
  have hs : ∀ k, (L.clusterPlaces k).shape = ⟨1,1,1⟩ := by
    intro k
    rw [hp.clusterPlaces,hp.clusterNctaid]
    rfl
  have hcn : c<L.nclusters := hp.nclusters ▸ hc
  simp only [Launch.ctaidOf,Launch.placeOf,Launch.clusterCtaidOf,Launch.clusterOfCta_unit hs hcn,
    Launch.rankOfCta_unit hs hcn,hp.clusterPlaces,hp.clusterNctaid,hp.gridShape,
    ClusterPlace.uniform,Dim3.coord]
  simp

theorem coordinate_bounds {Q L m g} (hp : Pre Q L m) (hg : g<L.threads) :
    let co := L.ctaidOf (g/L.block)
    co.get .x < Q.splits ∧ co.get .y < kvHeads ∧ co.get .z < Q.b := by
  have hc : g/L.block<L.grid := Nat.div_lt_of_lt_mul (by
    simpa [Launch.threads,Nat.mul_comm] using hg)
  dsimp only
  rw [coordinates hp hc]
  refine ⟨Nat.div_lt_of_lt_mul ?_,Nat.mod_lt _ (by decide),Nat.mod_lt _ hp.bPos⟩
  simpa [hp.grid,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hc

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

abbrev row (T : Nat) : Nat := T % 16 + T / 32 % 4 * 16
abbrev tokOf (T : Nat) : Nat := row T * 43 / 256
abbrev remOf (T : Nat) : Nat := row T - tokOf T * 6
@[expose] def rowM (tid : Nat) : Nat := 16 * (tid / 32 % 4) + tid % 16
@[expose] def tokM (tid : Nat) : Nat := rowM tid / 6

theorem rowM_eq (T : Nat) : row T = rowM T := by
  unfold row rowM
  omega

theorem rowM_lt (T : Nat) : rowM T < 64 := by
  unfold rowM
  omega

theorem tokOf_eq (T : Nat) : tokOf T = tokM T := by
  have key : ∀ x : Nat, x < 64 → x * 43 / 256 = x / 6 := by decide
  unfold tokOf tokM
  rw [rowM_eq]
  exact key _ (rowM_lt T)

theorem remOf_eq (T : Nat) : remOf T = rowM T % 6 := by
  unfold remOf
  rw [tokOf_eq, rowM_eq]
  unfold tokM
  omega

variable {Q : Params}

theorem oLoc_range (s t h d : Nat) (hs : s < Q.splits) (ht : t < Q.nTok) (hh : h < heads)
    (hd : d < headDim) :
    Q.oBase ≤ (oLoc Q s t h d).addr ∧ (oLoc Q s t h d).addr + 4 ≤ Q.oBase + oBytes Q := by
  have h1 : s * Q.nTok + t + 1 ≤ Q.splits * Q.nTok := by
    have := Nat.mul_le_mul_right Q.nTok (show s + 1 ≤ Q.splits by omega)
    rw [Nat.succ_mul] at this
    omega
  have hh' : h < 12 := hh
  have hd' : d < 128 := hd
  have h2 : (s * Q.nTok + t) * 12 + h + 1 ≤ Q.splits * Q.nTok * 12 := by nlinarith
  have h3 : ((s * Q.nTok + t) * 12 + h) * 128 + d + 1 ≤ Q.splits * Q.nTok * 12 * 128 := by
    nlinarith
  simp only [oLoc, oBytes, heads, headDim]
  constructor
  · omega
  · have : 4 * Q.splits * Q.nTok * 12 * 128 = 4 * (Q.splits * Q.nTok * 12 * 128) := by ring
    omega

/-- The `LsePart` element is inside the array. -/
theorem lseLoc_range (s t h : Nat) (hs : s < Q.splits) (ht : t < Q.nTok) (hh : h < heads) :
    Q.lseBase ≤ (lseLoc Q s t h).addr ∧
      (lseLoc Q s t h).addr + 4 ≤ Q.lseBase + lseBytes Q := by
  have h1 : s * Q.nTok + t + 1 ≤ Q.splits * Q.nTok := by
    have := Nat.mul_le_mul_right Q.nTok (show s + 1 ≤ Q.splits by omega)
    rw [Nat.succ_mul] at this
    omega
  have hh' : h < 12 := hh
  have h2 : (s * Q.nTok + t) * 12 + h + 1 ≤ Q.splits * Q.nTok * 12 := by nlinarith
  simp only [lseLoc, lseBytes, heads]
  constructor
  · omega
  · have : 4 * Q.splits * Q.nTok * 12 = 4 * (Q.splits * Q.nTok * 12) := by ring
    omega
theorem blk_lt {Q : Params} {r s i : Nat} (hs : 0 < Q.splits)
    (h : i < Q.numIters r s) : s + i * Q.splits < Q.blocks r := by
  unfold Params.numIters at h
  have h1 := (Nat.le_div_iff_mul_le hs).mp (show i + 1 ≤ _ from h)
  have h2 : (i + 1) * Q.splits = i * Q.splits + Q.splits := by ring
  omega

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

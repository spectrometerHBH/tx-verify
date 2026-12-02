-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Epilogue
public import Kernels.TmlFa4Fwd.Proof.Ref.Tiles
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop

public section

/-! # The scheduler's scan in closed form (`Ref/TraceScan.lean`)

All five roles run the same persistent-scheduler scan: rounds of a cu_q word read, a `down`
shuffle, five `up` shuffles and a `total` shuffle, then a ballot (`vote`), a prefix read (`pre`)
and a tile-count read (`tiles`). This file gives the **warp-level ideal scan** of CTA `c` as pure
functions of `p c` (no execution), written in the machine's own 32-bit arithmetic
(`Ref/Epilogue.lean`'s `tilesOf`, `ps1`/`psk`, `batchOf`, …):

* round `r` of pass `late`: lane `ℓ`'s request `req`, word `wv`, next lane's word `dnv`, tile count
  `tlv`, the five partial sums `psum r k ℓ` (`psum r 5` the inclusive prefix), lane 31's total `T`,
  the work before the round's group `A`, the group start `G`;
* the scan goes on (`cont`), ends at `endR` (`End`), with last group `gxv` and work `curv`;
* the ballot predicate `predv`, the ideal ballot `balv`, the chosen request `chosenV`, its prefix
  `pvv` and tile count `ntv`.

**`scan_tile`**: the first pass ends with `Ref/Tiles.lean`'s `tileMap` — a CTA with work item `t`
picks request `t.batch` with the tile's row and head (`chosen_spec`, `pick_vals`), a CTA without
one ends at the batch. Ported (Flow-free) from the old `Epilogue/{Ideal,Reads,Select,WorkPicked}`.
-/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceScan
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.Arith32 PTX.Kernels.TmlFa4Fwd.Proof.Epilogue

noncomputable section

/-- The lane word of lane `ℓ` and the CTA word of CTA `c`. -/
abbrev lw (ℓ : Nat) : BitVec 64 := truncBits 32 (BitVec.ofNat 64 ℓ)
abbrev kw (c : Nat) : BitVec 64 := BitVec.ofNat 64 c

/-- The launch word of the cumulative query offsets at index `i`. -/
@[expose]
def qv (p : Params) (i : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (p.qOffset (r32 i).toNat)

variable (p : Params) (c : Nat) (late : Bool)

/-- The group start a loop round `r ≥ 1` holds (`grp`). -/
@[expose] def G : Nat → BitVec 64
  | 0 => 0
  | 1 => i32 0
  | r + 2 => min32 (addi (G (r + 1)) 31) (batchOf p late)

/-- The request lane `ℓ` reads in round `r`. -/
@[expose] def req (r ℓ : Nat) : BitVec 64 :=
  if r = 0 then lw ℓ else add32 (addi (G p late r) 31) (lw ℓ)

/-- Whether lane `ℓ` reads its request in round `r`. -/
@[expose] def reads (r ℓ : Nat) : Bool := !(scmp .gt .s (req p late r ℓ) (batchOf p late))

/-- Lane `ℓ`'s offset word, the next lane's, and its tile count in round `r`. -/
@[expose]
def wv (r ℓ : Nat) : BitVec 64 := if reads p late r ℓ then qv p (req p late r ℓ) else i32 0

@[expose] def dnv (r ℓ : Nat) : BitVec 64 := if ℓ < 31 then wv p late r (ℓ + 1) else wv p late r ℓ

@[expose] def skipv (r ℓ : Nat) : Bool :=
  if r = 0 then !(scmpi .ne .b (lw ℓ) 31 && scmp .lt .s (lw ℓ) (BitVec.ofNat 64 p.batch))
  else scmpi .eq .b (lw ℓ) 31 || scmp .ge .s (req p late r ℓ) (batchOf p late)

@[expose]
def tlv (r ℓ : Nat) : BitVec 64 := sel (skipv p late r ℓ) (i32 0) (tilesOf (dnv p late r ℓ)
  (wv p late r ℓ))

/-- The source lane of the `k`-th `up` shuffle (offset `2 ^ k`, clamp 0). -/
@[expose] def upSrc (k ℓ : Nat) : Nat := if 2 ^ k ≤ ℓ then ℓ - 2 ^ k else ℓ

/-- One `up` step: the first adds the received count below lane 0's, the others add the received
sum on the lanes above the offset. -/
@[expose] def upd (k : Nat) (lane prev recv : BitVec 64) : BitVec 64 :=
  if k = 0 then ps1 lane prev recv else psk lane prev recv (2 ^ k - 1)

/-- The partial sum of lane `ℓ` after `k` steps of the scan of round `r`. -/
@[expose] def psum (r : Nat) : Nat → Nat → BitVec 64
  | 0, ℓ => tlv p late r ℓ
  | k + 1, ℓ => upd k (lw ℓ) (psum r k ℓ) (psum r k (upSrc k ℓ))

/-- Lane 31's prefix: the round's tiles. -/
@[expose] def T (r : Nat) : BitVec 64 := psum p late r 5 31

/-- The heads word. -/
abbrev H : BitVec 64 := headsW p

/-- The work before loop round `r ≥ 1`'s group (`acc`). -/
@[expose] def A : Nat → BitVec 64
  | 0 => 0
  | 1 => mul32 (T p late 0) (H p)
  | r + 2 => mad32 (T p late (r + 1)) (H p) (A (r + 1))

/-- The scan goes on from round `r` to round `r + 1`. -/
@[expose] def cont : Nat → Bool
  | 0 => !(scmp .gt .s (mul32 (T p late 0) (H p)) (kw c)) &&
      !(scmp .ge .s (addi (G p late 1) 31) (batchOf p late))
  | r + 1 => scmp .le .s (mad32 (T p late (r + 1)) (H p) (A p late (r + 1))) (kw c) &&
      !(scmp .ge .s (addi (G p late (r + 2)) 31) (batchOf p late))

/-- Round `r` is reached. -/
@[expose] def Reached (r : Nat) : Prop := ∀ r' < r, cont p c late r' = true

/-- The scan ends after round `R`. -/
@[expose] def End (R : Nat) : Prop := Reached p c late R ∧ cont p c late R = false

/-- Whether the last round ended the scan at its total (the group holds the tile) rather than at
the next loop head. -/
@[expose] def atTotal : Nat → Bool
  | 0 => scmp .gt .s (mul32 (T p late 0) (H p)) (kw c)
  | r + 1 => !(scmp .le .s (mad32 (T p late (r + 1)) (H p) (A p late (r + 1))) (kw c))

/-- The last group's first request when the scan ends after round `R`. -/
@[expose] def gxv : Nat → BitVec 64
  | 0 => if atTotal p c late 0 then i32 0 else min32 (addi (G p late 1) 31) (batchOf p late)
  | r + 1 => if atTotal p c late (r + 1) then min32 (addi (G p late (r + 1)) 31) (batchOf p late)
      else min32 (addi (G p late (r + 2)) 31) (batchOf p late)

/-- The work through the last group when the scan ends after round `R`. -/
@[expose] def curv : Nat → BitVec 64
  | 0 => if atTotal p c late 0 then mul32 (T p late 0) (H p) else addi (kw c) 1
  | r + 1 => if atTotal p c late (r + 1) then mad32 (T p late (r + 1)) (H p) (A p late (r + 1))
      else addi (kw c) 1

/-- Lane `ℓ`'s ballot predicate after round `R`. -/
@[expose] def predv (R ℓ : Nat) : Bool :=
  scmp .le .s (mad32 (psum p late R 5 ℓ) (H p)
    (sub32 (curv p c late R) (mul32 (T p late R) (H p)))) (kw c)

/-- A ballot of the predicates after round `R`, as the machine holds it. -/
@[expose] def BalOf (R : Nat) (bal : BitVec 64) : Prop :=
  ∃ b : BitVec 32, (∀ ℓ < 32, b.getLsbD ℓ = predv p c late R ℓ) ∧ bal = BitVec.ofNat 64 b.toNat

/-- The chosen request's prefix (times the heads), read from the lane before the ballot's
count. -/
@[expose] def pvv (R : Nat) (bal : BitVec 64) : BitVec 64 :=
  if scmpi .eq .b bal 0 then i32 0
  else mul32 (psum p late R 5 ((addi (popc bal) (-1)).toNat % 32)) (H p)

/-- The chosen request's tile count, read from the lane the ballot's count names. -/
@[expose] def ntv (R : Nat) (bal : BitVec 64) : BitVec 64 := tlv p late R ((popc bal).toNat % 32)

/-! ### The states that hold the reference values -/

/-- The shuffles of a selection: the prefix read (when the ballot is not empty) and the tile count
read. -/
@[expose] def selN (bal : BitVec 64) : Nat := if scmpi .eq .b bal 0 then 1 else 2

/-- The reference state at the first pass's choice of a tile, after its scan ended at round `R`
with ballot `bal`. -/
@[expose] def chosenD (R : Nat) (bal : BitVec 64) : D :=
  { site := .q0, tot := T p false R, gx := gxv p c false R, cur := curv p c false R, bal := bal,
    pv := pvv p false R bal, nt := ntv p false R bal }

/-- The first pass picked a tile: its scan ended at round `R` with ballot `bal`, the group is a
request of the batch and the chosen request is one. (That the divisions of the tile's coordinates
have a rule follows, `Select.lean`; the warps that share the scan compute different
coordinates.) -/
@[expose] def Picked (R : Nat) (bal : BitVec 64) : Prop :=
  End p c false R ∧ BalOf p c false R bal ∧
    scmp .ge .s (gxv p c false R) (batchOf p false) = false ∧
    scmp .lt .s (chosen (chosenD p c R bal)) (paramW p.batch) = true

/-- The first three conjuncts of `Picked`: the scan ended at round `R` with ballot `bal` at a
group of the batch (that the chosen request is one follows, `Select.lean`, `picked_of_pre`). -/
@[expose] def PickedPre (R : Nat) (bal : BitVec 64) : Prop :=
  End p c false R ∧ BalOf p c false R bal ∧
    scmp .ge .s (gxv p c false R) (batchOf p false) = false

/-- A state holds the first pass's choice (round `R`, ballot `bal`) of CTA `c`. -/
@[expose] def ChosenAt (R : Nat) (bal : BitVec 64) (d : D) : Prop :=
  Picked p c R bal ∧ d.tot = T p false R ∧ d.gx = gxv p c false R ∧ d.cur = curv p c false R ∧
    d.bal = bal ∧ d.pv = pvv p false R bal ∧ d.nt = ntv p false R bal

theorem Picked.pre {R : Nat} {bal : BitVec 64} (h : Picked p c R bal) :
    PickedPre p c R bal := ⟨h.1, h.2.1, h.2.2.1⟩


/-! ### The scan's end and the pass starts are unique -/

variable {p c late}

theorem Reached.mono {r r' : Nat} (h : Reached p c late r) (hr : r' ≤ r) :
    Reached p c late r' := fun r'' hr'' => h r'' (by omega)

theorem Reached.le_end {r R : Nat} (h : Reached p c late r) (hE : End p c late R) : r ≤ R := by
  by_contra hn
  have := h R (by omega)
  rw [hE.2] at this
  cases this

theorem End.unique {R R' : Nat} (h : End p c late R) (h' : End p c late R') : R = R' :=
  Nat.le_antisymm (h.1.le_end h') (h'.1.le_end h)

theorem BalOf.unique {R : Nat} {b b' : BitVec 64} (h : BalOf p c late R b)
    (h' : BalOf p c late R b') : b = b' := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨y, hy, rfl⟩ := h'
  have : x = y := BitVec.eq_of_getLsbD_eq fun i hi => (hx i hi).trans (hy i hi).symm
  rw [this]

theorem Picked.unique {R R' : Nat} {b b' : BitVec 64} (h : Picked p c R b)
    (h' : Picked p c R' b') : R = R' ∧ b = b' := by
  obtain rfl := h.1.unique h'.1
  exact ⟨rfl, h.2.1.unique h'.2.1⟩

theorem selN_pos (b : BitVec 64) : 1 ≤ selN b ∧ selN b ≤ 2 := by
  unfold selN; split <;> omega


variable {L : Launch} {m : Mem0}

theorem batch_lt (hp : Pre p L m) : p.batch < 2 ^ 22 := by
  have := hp.shape; omega

theorem batchOf_W (hp : Pre p L m) (late : Bool) : batchOf p late = W p.batch := by
  have := batch_lt hp
  cases late
  · rfl
  · simp only [batchOf, ↓reduceIte, paramW]; exact r32_W (by omega)

theorem laneW_W (L : Launch) (g : Nat) : laneW L g = W (laneOf L g) := by
  have : laneOf L g < 32 := Nat.mod_lt _ (by decide)
  exact r32_W (by omega)

theorem lw_W {ℓ : Nat} (h : ℓ < 32) : lw ℓ = W ℓ := r32_W (by omega)

/-- **The group start of loop round `r ≥ 1`** is `31 (r - 1)` capped at the batch. -/
theorem G_W (hp : Pre p L m) (late : Bool) : ∀ r, 1 ≤ r →
    G p late r = W (min (31 * (r - 1)) p.batch)
  | 0, h => absurd h (by decide)
  | 1, _ => by simp [G, i32_zero]
  | r + 2, _ => by
    have hb := batch_lt hp
    have ih := G_W hp late (r + 1) (by omega)
    simp only [G, ih, batchOf_W hp]
    rw [addi31_W (by omega), min32_W (by omega) (by omega)]
    congr 1
    simp only [Nat.add_sub_cancel]
    omega

/-- The chosen request's group start is a request of the batch. -/
theorem gxv_W (hp : Pre p L m) (c : Nat) (late : Bool) (R : Nat) :
    ∃ x ≤ p.batch, gxv p c late R = W x := by
  have hb := batch_lt hp
  cases R with
  | zero =>
    simp only [gxv]
    split
    · exact ⟨0, by omega, i32_zero⟩
    · rw [G_W hp late 1 le_rfl, batchOf_W hp, addi31_W (by omega),
        min32_W (by omega) (by omega)]
      exact ⟨_, Nat.min_le_right _ _, rfl⟩
  | succ R =>
    simp only [gxv]
    split
    · rw [G_W hp late (R + 1) (by omega), batchOf_W hp, addi31_W (by omega),
        min32_W (by omega) (by omega)]
      exact ⟨_, Nat.min_le_right _ _, rfl⟩
    · rw [G_W hp late (R + 2) (by omega), batchOf_W hp, addi31_W (by omega),
        min32_W (by omega) (by omega)]
      exact ⟨_, Nat.min_le_right _ _, rfl⟩


/-- The request a lane reads in round `r`. -/
@[expose]
def reqN (p : Params) (r ℓ : Nat) : Nat := if r = 0 then ℓ else min (31 * (r - 1)) p.batch + 31 + ℓ

theorem req_W (hp : Pre p L m) (late : Bool) (r : Nat) {ℓ : Nat} (hℓ : ℓ < 32) :
    req p late r ℓ = W (reqN p r ℓ) := by
  have hb := batch_lt hp
  unfold req reqN
  split
  · exact lw_W hℓ
  · rw [G_W hp late r (by omega), addi31_W (by omega), lw_W hℓ, add32_W (by omega)]

theorem reqN_le (hp : Pre p L m) {late : Bool} {r ℓ : Nat} (hℓ : ℓ < 32)
    (h : reads p late r ℓ = true) : reqN p r ℓ ≤ p.batch := by
  have hb := batch_lt hp
  have hr : reqN p r ℓ < 2 ^ 31 := by unfold reqN; split <;> omega
  simp only [reads, req_W hp late r hℓ, batchOf_W hp,
    scmp_gt_W (b := p.batch) hr (by omega)] at h
  simpa using h

theorem andi_256_W {a : Nat} (ha : a < 2 ^ 32) : andi (W a) (-256) = W (a / 256 * 256) := by
  apply BitVec.eq_of_toNat_eq
  have hi : (i32 (-256)).toNat = 4294967040 := by decide
  have hr : (r32 (W a)).toNat = a := by rw [r32_W ha]; exact toNat_W (by omega)
  rw [andi, BitVec.toNat_and, hi, hr, PTX.Kernels.TmlFa4Fwd.Epilogue.lowByteMask ha,
    toNat_W (by omega)]

theorem tilesOf_W {a b : Nat} (hab : a ≤ b) (hb : b < 2 ^ 31) :
    tilesOf (W b) (W a) = W ((b - a + 255) / 256) := by
  have hr : b - a < 2 ^ 31 := by omega
  have h1 : sub32 (W b) (W a) = W (b - a) := sub32_W hab (by omega)
  have h2 : shrs (W (b - a)) 31 = W 0 := by
    rw [show (31 : Int) = ((31 : Nat) : Int) from rfl, toNat_shrs_W hr (by omega),
      Nat.div_eq_of_lt hr]
  have h3 : shru (W 0) 24 = W 0 := by decide
  have h4 : add32 (W (b - a)) (W 0) = W (b - a) := by rw [add32_W (by omega)]; rfl
  have h5 : shrs (W (b - a)) 8 = W ((b - a) / 256) := by
    rw [show (8 : Int) = ((8 : Nat) : Int) from rfl, toNat_shrs_W hr (by omega)]; rfl
  simp only [tilesOf, h1, h2, h3, h4, h5, andi_256_W (show b - a < 2 ^ 32 by omega),
    scmpi_gt_neg1_W hr, scmp_ne_b_W (show b - a < 2 ^ 32 by omega)
      (show (b - a) / 256 * 256 < 2 ^ 32 by omega), Bool.true_and, sel]
  split
  · rw [show i32 1 = W 1 from rfl, add32_W (by omega)]
    congr 1
    rename_i h
    simp only [decide_eq_true_eq] at h
    omega
  · rw [i32_zero, add32_W (by omega)]
    congr 1
    rename_i h
    simp only [decide_eq_true_eq, not_not] at h
    omega

/-! ### Tile counts -/

theorem qOffset_lt (hp : Pre p L m) {b : Nat} (hb : b ≤ p.batch) : p.qOffset b < 2 ^ 30 := by
  have := hp.qOffset_le_total hb
  obtain ⟨-, -, -, -, -, hsh⟩ := hp.shape
  omega

theorem qv_W (_hp : Pre p L m) {n : Nat} (hn : n < 2 ^ 32) : qv p (W n) = W (p.qOffset n) := by
  simp only [qv, r32_W hn, toNat_W (show n < 2 ^ 64 by omega)]

/-- The tile count of request `first + ℓ` of a group, for lanes below 31 inside the batch. -/
abbrev xs (p : Params) (first : Nat) : Nat → Nat := groupLaneTiles p first

theorem lw_eq_b {ℓ n : Nat} (hℓ : ℓ < 32) (hn : n < 2 ^ 31) :
    scmpi .eq .b (lw ℓ) (n : Int) = decide (ℓ = n) := by
  have hi : (i32 (n : Int)).toNat = n := by
    simp only [i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega
  simp only [scmpi, PTX.compare, lw_W hℓ, hi,
    toNat_W (show ℓ < 2 ^ 64 by omega)]
  simp

theorem lw_gt_u {ℓ n : Nat} (hℓ : ℓ < 32) (hn : n < 2 ^ 31) :
    scmpi .gt .u (lw ℓ) (n : Int) = decide (n < ℓ) := by
  have hi : (i32 (n : Int)).toNat = n := by
    simp only [i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega
  simp only [scmpi, PTX.compare, lw_W hℓ, hi,
    toNat_W (show ℓ < 2 ^ 64 by omega)]
  simp

theorem lw_ne_b {ℓ n : Nat} (hℓ : ℓ < 32) (hn : n < 2 ^ 31) :
    scmpi .ne .b (lw ℓ) (n : Int) = decide (ℓ ≠ n) := by
  have hi : (i32 (n : Int)).toNat = n := by
    simp only [i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega
  simp only [scmpi, PTX.compare, lw_W hℓ, hi,
    toNat_W (show ℓ < 2 ^ 64 by omega)]
  simp

theorem reqN_add (r ℓ : Nat) : reqN p r ℓ = reqN p r 0 + ℓ := by
  unfold reqN; split <;> omega

theorem reqN_lt (hp : Pre p L m) (r ℓ : Nat) (hℓ : ℓ < 32) : reqN p r ℓ < 2 ^ 31 := by
  have := batch_lt hp
  unfold reqN; split <;> omega

theorem reads_iff (hp : Pre p L m) {late : Bool} {r ℓ : Nat} (hℓ : ℓ < 32) :
    reads p late r ℓ = decide (reqN p r ℓ ≤ p.batch) := by
  have hb := batch_lt hp
  simp only [reads, req_W hp late r hℓ, batchOf_W hp,
    scmp_gt_W (reqN_lt hp r ℓ hℓ) (show p.batch < 2 ^ 31 by omega)]
  by_cases h : reqN p r ℓ ≤ p.batch
  · simp [h]
  · simp [h]; omega

theorem wv_W (hp : Pre p L m) {late : Bool} {r ℓ : Nat} (hℓ : ℓ < 32)
    (h : reqN p r ℓ ≤ p.batch) : wv p late r ℓ = W (p.qOffset (reqN p r ℓ)) := by
  simp only [wv, reads_iff hp hℓ, h, decide_true, ↓reduceIte, req_W hp late r hℓ]
  exact qv_W hp (by have := reqN_lt hp r ℓ hℓ; omega)

/-- **A lane's tile count**: lane `ℓ` of round `r` holds the tile count of request
`reqN r 0 + ℓ`, zero for lane 31 and past the batch. -/
theorem tlv_W (hp : Pre p L m) {late : Bool} {r ℓ : Nat} (hℓ : ℓ < 32) :
    tlv p late r ℓ = W (xs p (reqN p r 0) ℓ) := by
  have hb := batch_lt hp
  have hr := reqN_lt hp r ℓ hℓ
  have hskip : skipv p late r ℓ = !(decide (ℓ < 31 ∧ reqN p r 0 + ℓ < p.batch)) := by
    unfold skipv
    split
    · rename_i h0
      have hW : BitVec.ofNat 64 p.batch = W p.batch := rfl
      rw [show (31 : Int) = ((31 : Nat) : Int) from rfl, lw_ne_b hℓ (by decide), hW, lw_W hℓ,
        scmp_lt_W (by omega) (by omega)]
      simp only [reqN, h0, ↓reduceIte, Nat.zero_add]
      by_cases h1 : ℓ < 31 <;> by_cases h2 : ℓ < p.batch <;> simp [h1, h2] <;> omega
    · rw [show (31 : Int) = ((31 : Nat) : Int) from rfl, lw_eq_b hℓ (by decide),
        req_W hp late r hℓ, batchOf_W hp,
        scmp_ge_W hr (by omega), ← reqN_add]
      by_cases h1 : ℓ < 31 <;> by_cases h2 : reqN p r ℓ < p.batch <;> simp [h1, h2] <;> omega
  simp only [tlv, hskip, sel, xs, groupLaneTiles]
  by_cases hc : ℓ < 31 ∧ reqN p r 0 + ℓ < p.batch
  · simp only [hc, and_self, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hl1 : ℓ + 1 < 32 := by omega
    have e1 : reqN p r (ℓ + 1) = reqN p r 0 + ℓ + 1 := by rw [reqN_add]; omega
    have e0 : reqN p r ℓ = reqN p r 0 + ℓ := reqN_add r ℓ
    have hd : dnv p late r ℓ = W (p.qOffset (reqN p r 0 + ℓ + 1)) := by
      simp only [dnv, hc.1, ↓reduceIte]
      rw [wv_W hp hl1 (by omega), e1]
    rw [hd, wv_W hp hℓ (by omega), e0]
    have hmono := hp.qOffset_mono (show reqN p r 0 + ℓ ≤ reqN p r 0 + ℓ + 1 by omega)
      (show reqN p r 0 + ℓ + 1 ≤ p.batch by omega)
    have hq := qOffset_lt hp (show reqN p r 0 + ℓ + 1 ≤ p.batch by omega)
    rw [tilesOf_W hmono (by omega)]
    rfl
  · simp only [hc, decide_false, Bool.not_false, ↓reduceIte, i32_zero]

/-- **The prefix scan**: after `k` of its five steps, lane `ℓ` holds the sum of the last `2 ^ k`
tile counts up to its own. -/
theorem psum_W (hp : Pre p L m) {late : Bool} {r first : Nat} (hf : first ≤ p.batch)
    (htl : ∀ ℓ < 32, tlv p late r ℓ = W (xs p first ℓ)) :
    ∀ k ≤ 5, ∀ ℓ < 32, psum p late r k ℓ = W (prefixWindow (xs p first) (2 ^ k) ℓ) := by
  have hb (w ℓ : Nat) (hℓ : ℓ < 32) : prefixWindow (xs p first) w ℓ < 2 ^ 31 :=
    hp.groupWindow_signed hf hℓ w
  intro k
  induction k with
  | zero => intro _ ℓ hℓ; simp only [psum, htl ℓ hℓ, pow_zero, prefixWindow_one]
  | succ k ih =>
    intro hk ℓ hℓ
    have hw1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hw5 : 2 ^ k ≤ 16 :=
      calc 2 ^ k ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 16 := rfl
    have hsrc : upSrc k ℓ < 32 := by unfold upSrc; split <;> omega
    rw [psum, ih (by omega) ℓ hℓ, ih (by omega) _ hsrc, pow_succ, mul_comm,
      prefixWindow_double]
    have hs := hb (2 ^ k) ℓ hℓ
    have hs' := hb (2 ^ k) (ℓ - 2 ^ k) (by omega)
    unfold upd upSrc
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp only [↓reduceIte, ps1, sel, pow_zero] at hs hs' ⊢
      rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, lw_eq_b hℓ (by decide)]
      by_cases h0 : ℓ = 0
      · subst h0
        simp only [decide_true, ↓reduceIte, Nat.one_le_iff_ne_zero, ne_eq, not_true_eq_false]
        rw [show i32 ((0 : Nat) : Int) = W 0 from rfl, add32_W (by omega)]
        simp
      · have h1 : 1 ≤ ℓ := by omega
        simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, h1]
        rw [add32_W (by omega), Nat.add_comm]
    · have hne : k ≠ 0 := by omega
      have hpk : (2 : Int) ^ k - 1 = ((2 ^ k - 1 : Nat) : Int) := by
        push_cast [hw1]; ring
      simp only [hne, ↓reduceIte, psk, sel, hpk]
      rw [lw_gt_u hℓ (by omega)]
      by_cases hle : 2 ^ k ≤ ℓ
      · have : 2 ^ k - 1 < ℓ := by omega
        simp only [this, decide_true, ↓reduceIte, hle]
        rw [add32_W (by omega)]
      · have : ¬ 2 ^ k - 1 < ℓ := by omega
        simp only [this, decide_false, Bool.false_eq_true, ↓reduceIte, hle]
        rw [i32_zero, add32_W (by omega)]

/-! ### The rounds of a scan -/

theorem heads_lt (hp : Pre p L m) : p.heads < 2 ^ 31 := hp.heads_signed

theorem H_W (hp : Pre p L m) : H p = W p.heads := r32_W (by have := heads_lt hp; omega)

theorem kw_W (c : Nat) : kw c = W c := rfl

/-- The work before request `b` of the batch fits a signed word. -/
theorem work_lt (hp : Pre p L m) {b : Nat} (hb : b ≤ p.batch) :
    tilePrefix p b * p.heads < 2 ^ 31 := hp.prefixWork_signed hb

/-- **The tiles of a group**: lane 31's prefix is the tiles of the group's requests. -/
theorem T_W (hp : Pre p L m) {late : Bool} {r : Nat} (hf : reqN p r 0 ≤ p.batch) :
    T p late r = W (tilePrefix p (min p.batch (reqN p r 0 + 31)) - tilePrefix p (reqN p r 0)) := by
  have h1 : T p late r = psum p late r 5 31 := rfl
  have h := groupTiles_eq p hf (show 32 ≤ 32 by decide)
  have h2 : prefixWindow (xs p (reqN p r 0)) (2 ^ 5) 31 =
      tilePrefix p (min p.batch (reqN p r 0 + 31)) - tilePrefix p (reqN p r 0) := by
    rw [show (2 : Nat) ^ 5 = 32 from rfl, prefixWindow_warp _ (by decide)]
    rw [show min 31 32 = 31 from rfl] at h
    simp only [xs, Nat.reduceAdd]
    omega
  rw [h1, psum_W hp hf (fun ℓ hℓ => tlv_W hp hℓ) 5 le_rfl 31 (by decide), h2]

theorem heads_pos (hp : Pre p L m) : 1 ≤ p.heads := by
  have := hp.shape.2.2.1
  simp only [Params.heads]
  omega

theorem heads_small (hp : Pre p L m) : p.heads ≤ 2 ^ 25 := by
  have hO := hp.ranges p.oRegion (by simp)
  change p.oBase + 512 * p.heads * p.totalQ ≤ 2 ^ 64 at hO
  have hr := hp.raggedBase
  rw [← Nat.mul_assoc] at hr
  omega

theorem le_work (hp : Pre p L m) (a : Nat) : a ≤ a * p.heads :=
  Nat.le_mul_of_pos_right a (heads_pos hp)

/-- A reached loop round `r ≥ 1` reads the group starting at request `31 r`, inside the
batch. -/
theorem reached_first (hp : Pre p L m) {c : Nat} {late : Bool} {r : Nat}
    (hr : Reached p c late r) (h1 : 1 ≤ r) : 31 * r < p.batch ∧ reqN p r 0 = 31 * r := by
  have hb := batch_lt hp
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hc := hr r' (by omega)
  have hG : addi (G p late (r' + 1)) 31 = W (min (31 * r') p.batch + 31) := by
    rw [G_W hp late (r' + 1) h1, addi31_W (by omega)]
    simp
  have hlt : min (31 * r') p.batch + 31 < p.batch := by
    cases r' with
    | zero =>
      simp only [cont, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
      have h2 := hc.2
      rw [hG, batchOf_W hp, scmp_ge_W (by omega) (by omega)] at h2
      simpa using h2
    | succ r' =>
      simp only [cont, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
      have h2 := hc.2
      rw [hG, batchOf_W hp, scmp_ge_W (by omega) (by omega)] at h2
      simpa using h2
  constructor
  · omega
  · simp only [reqN, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; omega

/-- **The work before a reached round's group** is the tiles before its first request times the
heads. -/
theorem A_W (hp : Pre p L m) {c : Nat} {late : Bool} :
    ∀ r, Reached p c late r → A p late r = W (tilePrefix p (reqN p r 0) * p.heads)
  | 0, _ => by simp [A, reqN, tilePrefix]
  | 1, hr => by
    obtain ⟨hlt, hf⟩ := reached_first hp hr le_rfl
    have hf0 : reqN p 0 0 = 0 := rfl
    have hT := T_W hp (late := late) (r := 0) (by simp [hf0])
    rw [hf0, Nat.zero_add, Nat.min_eq_right (by omega)] at hT
    have hw := work_lt hp (show 31 ≤ p.batch by omega)
    have hhd := heads_lt hp
    have hl := le_work hp (tilePrefix p 31)
    rw [A, hT, H_W hp, hf, show tilePrefix p 0 = 0 from rfl, Nat.sub_zero,
      mul32_W (by omega) (by omega) (by omega)]
  | r + 2, hr => by
    obtain ⟨hlt, hf⟩ := reached_first hp hr (by omega)
    obtain ⟨hlt', hf'⟩ := reached_first hp (hr.mono (show r + 1 ≤ r + 2 by omega)) (by omega)
    have ih := A_W hp (r + 1) (hr.mono (by omega))
    have hT := T_W hp (late := late) (r := r + 1) (by omega)
    rw [hf', Nat.min_eq_right (by omega)] at hT
    have hmono := tilePrefix_mono p (show 31 * (r + 1) ≤ 31 * (r + 1) + 31 by omega)
    have hw := work_lt hp (show 31 * (r + 1) + 31 ≤ p.batch by omega)
    have hw' := work_lt hp (show 31 * (r + 1) ≤ p.batch by omega)
    have hhd := heads_lt hp
    have hl := le_work hp (tilePrefix p (31 * (r + 1) + 31) - tilePrefix p (31 * (r + 1)))
    have hl' := le_work hp (tilePrefix p (31 * (r + 1) + 31))
    rw [A, hT, H_W hp, ih, hf', hf]
    have hmul : (tilePrefix p (31 * (r + 1) + 31) - tilePrefix p (31 * (r + 1))) * p.heads +
        tilePrefix p (31 * (r + 1)) * p.heads = tilePrefix p (31 * (r + 2)) * p.heads := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hmono]
      congr 2
    have hle : (tilePrefix p (31 * (r + 1) + 31) - tilePrefix p (31 * (r + 1))) * p.heads ≤
        tilePrefix p (31 * (r + 1) + 31) * p.heads := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    rw [mad32_W (by omega) (by omega) (by omega), hmul]

theorem not_gt_eq_le (x y : BitVec 64) : (!scmp .gt .s x y) = scmp .le .s x y := by
  simp only [scmp, PTX.compare]
  by_cases h : toSigned 32 (r32 x) ≤ toSigned 32 (r32 y) <;> simp [h]
  omega

theorem cont_eq (c : Nat) (late : Bool) (r : Nat) :
    cont p c late r = (scmp .le .s (A p late (r + 1)) (kw c) &&
      !scmp .ge .s (addi (G p late (r + 1)) 31) (batchOf p late)) := by
  cases r with
  | zero => simp only [cont, not_gt_eq_le]; rfl
  | succ r => rfl

theorem atTotal_eq (c : Nat) (late : Bool) (r : Nat) :
    atTotal p c late r = !scmp .le .s (A p late (r + 1)) (kw c) := by
  cases r with
  | zero => simp only [atTotal, ← not_gt_eq_le, Bool.not_not]; rfl
  | succ r => rfl

/-- The work through a reached round's group. -/
theorem A_succ_W (hp : Pre p L m) {c : Nat} {late : Bool} {r : Nat} (hr : Reached p c late r)
    (hf : reqN p r 0 ≤ p.batch) :
    A p late (r + 1) = W (tilePrefix p (min p.batch (reqN p r 0 + 31)) * p.heads) := by
  have hT := T_W hp (late := late) hf
  have hmono := tilePrefix_mono p (show reqN p r 0 ≤ min p.batch (reqN p r 0 + 31) by omega)
  have hw := work_lt hp (show min p.batch (reqN p r 0 + 31) ≤ p.batch by omega)
  have hhd := heads_lt hp
  have hl := le_work hp (tilePrefix p (min p.batch (reqN p r 0 + 31)) - tilePrefix p (reqN p r 0))
  have hl' := le_work hp (tilePrefix p (min p.batch (reqN p r 0 + 31)))
  have hle : (tilePrefix p (min p.batch (reqN p r 0 + 31)) - tilePrefix p (reqN p r 0)) *
      p.heads ≤ tilePrefix p (min p.batch (reqN p r 0 + 31)) * p.heads :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hmul : (tilePrefix p (min p.batch (reqN p r 0 + 31)) - tilePrefix p (reqN p r 0)) *
      p.heads + tilePrefix p (reqN p r 0) * p.heads =
        tilePrefix p (min p.batch (reqN p r 0 + 31)) * p.heads := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hmono]
  cases r with
  | zero =>
    have h0 : tilePrefix p (reqN p 0 0) = 0 := rfl
    rw [h0, Nat.sub_zero] at hT
    rw [A, hT, H_W hp, mul32_W (by omega) (by omega) (by omega)]
  | succ r =>
    rw [A, hT, H_W hp, A_W hp (r + 1) hr, mad32_W (by omega) (by omega) (by omega), hmul]

theorem cta_lt (hp : Pre p L m) {c : Nat} (hc : c < L.grid) : c < 2 ^ 31 :=
  lt_trans hc hp.grid.2.2

/-- **The scan's end, when the first pass picks a tile**: the scan ended at the round whose group
holds the CTA's work item: the work before the group's first request `31 R` is at most the CTA
and the work through the group exceeds it. -/
theorem picked_group (hp : Pre p L m) {c R : Nat} {bal : BitVec 64} (hc : c < L.grid)
    (hP : PickedPre p c R bal) :
    31 * R < p.batch ∧ reqN p R 0 = 31 * R ∧
      tilePrefix p (31 * R) * p.heads ≤ c ∧
      c < tilePrefix p (min p.batch (31 * R + 31)) * p.heads ∧
      gxv p c false R = W (31 * R) ∧
      curv p c false R = W (tilePrefix p (min p.batch (31 * R + 31)) * p.heads) := by
  obtain ⟨⟨hReach, hcont⟩, -, hgx⟩ := hP
  have hb := batch_lt hp
  have hc := cta_lt hp hc
  have hfirst : 31 * R < p.batch ∧ reqN p R 0 = 31 * R := by
    rcases Nat.eq_zero_or_pos R with rfl | hR
    · exact ⟨by have := hp.shape.1; omega, rfl⟩
    · exact reached_first hp hReach hR
  obtain ⟨hlt, hf⟩ := hfirst
  have hA := A_W hp R hReach
  have hA1 := A_succ_W hp hReach (by omega)
  rw [hf] at hA hA1
  have hw := work_lt hp (show min p.batch (31 * R + 31) ≤ p.batch by omega)
  have hw' := work_lt hp (show 31 * R ≤ p.batch by omega)
  have hG1 : addi (G p false (R + 1)) 31 = W (31 * R + 31) := by
    rw [G_W hp false (R + 1) (by omega), addi31_W (by omega)]
    congr 1; simp only [Nat.add_sub_cancel]; omega
  have hle : scmp .le .s (A p false (R + 1)) (kw c) =
      decide (tilePrefix p (min p.batch (31 * R + 31)) * p.heads ≤ c) := by
    rw [hA1, kw_W, scmp_le_W hw hc]
  -- The low bound: the work before the group.
  have hlow : tilePrefix p (31 * R) * p.heads ≤ c := by
    rcases Nat.eq_zero_or_pos R with rfl | hR
    · simp [tilePrefix]
    · obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
      have hc' := hReach R' (by omega)
      rw [cont_eq] at hc'
      simp only [Bool.and_eq_true] at hc'
      have h1 := hc'.1
      rw [hA, kw_W, scmp_le_W hw' hc] at h1
      simpa using h1
  have hgx' := hgx
  rw [batchOf_W hp] at hgx'
  by_cases hT : tilePrefix p (min p.batch (31 * R + 31)) * p.heads ≤ c
  · -- The scan did not stop at the group's total: it ran out of groups, and its last group start
    -- is the batch.
    exfalso
    rw [cont_eq, hle, hG1, batchOf_W hp, scmp_ge_W (by omega) (by omega)] at hcont
    simp only [hT, decide_true, Bool.true_and, Bool.not_eq_eq_eq_not, Bool.not_false,
      decide_eq_true_eq] at hcont
    have hat : atTotal p c false R = false := by
      rw [atTotal_eq, hle]; simp [hT]
    have hgxe : gxv p c false R = W p.batch := by
      cases R with
      | zero =>
        simp only [gxv, hat, Bool.false_eq_true, ↓reduceIte]
        rw [hG1, batchOf_W hp, min32_W (by omega) (by omega), Nat.min_eq_right (by omega)]
      | succ R =>
        simp only [gxv, hat, Bool.false_eq_true, ↓reduceIte]
        rw [hG1, batchOf_W hp, min32_W (by omega) (by omega), Nat.min_eq_right (by omega)]
    rw [hgxe, scmp_ge_W (by omega) (by omega)] at hgx'
    simp at hgx'
  · have hat : atTotal p c false R = true := by
      rw [atTotal_eq, hle]; simp [hT]
    refine ⟨hlt, hf, hlow, by omega, ?_, ?_⟩
    · cases R with
      | zero => simp only [gxv, hat, ↓reduceIte]; rfl
      | succ R =>
        simp only [gxv, hat, ↓reduceIte]
        rw [G_W hp false (R + 1) (by omega), addi31_W (by omega), batchOf_W hp,
          min32_W (by omega) (by omega)]
        congr 1
        simp only [Nat.add_sub_cancel]
        omega
    · cases R with
      | zero => simp only [curv, hat, ↓reduceIte]; exact hA1
      | succ R => simp only [curv, hat, ↓reduceIte]; exact hA1

/-! ### The ballot and the chosen request -/

/-- Counting a ballot's initial set bits returns the number of lanes in that prefix. -/
theorem ballot_popc_prefix {word : BitVec 32} {n : Nat} (hn : n ≤ 32)
    (hBit : ∀ lane < 32, word.getLsbD lane = decide (lane < n)) :
    ((List.range 32).filter word.toNat.testBit).length = n := by
  have hFilter : (List.range 32).filter word.toNat.testBit =
      (List.range 32).filter (fun lane => decide (lane < n)) := by
    apply List.filter_congr
    intro lane hl
    exact hBit lane (List.mem_range.mp hl)
  rw [hFilter]
  have h (bound : Nat) :
      ((List.range bound).filter (fun lane => decide (lane < n))).length = min n bound := by
    induction bound with
    | zero => simp
    | succ bound ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih]
      by_cases hb : bound < n
      · simp [hb, Nat.min_eq_right (show bound ≤ n by omega)]
      · simp [hb, Nat.min_eq_left (show n ≤ bound by omega),
          Nat.min_eq_left (show n ≤ bound + 1 by omega)]
  rw [h, Nat.min_eq_left hn]

/-- The prefix sum of a lane of round `r` in numbers. -/
theorem psum5_W (hp : Pre p L m) {late : Bool} {r ℓ : Nat} (hf : reqN p r 0 ≤ p.batch)
    (hℓ : ℓ < 32) :
    psum p late r 5 ℓ = W (∑ i ∈ Finset.range (ℓ + 1), xs p (reqN p r 0) i) := by
  rw [psum_W hp hf (fun ℓ hℓ => tlv_W hp hℓ) 5 le_rfl ℓ hℓ, show (2 : Nat) ^ 5 = 32 from rfl,
    prefixWindow_warp _ hℓ]

/-- The selected request of a picked group, and the facts about it. -/
structure Sel (p : Params) (c first b : Nat) : Prop where
  first_le : first ≤ b
  lt_group : b < first + 31
  lt_batch : b < p.batch
  low : tilePrefix p b * p.heads ≤ c
  high : c < tilePrefix p (b + 1) * p.heads

/-- **The ballot's predicate**: a lane of the picked group votes when its request precedes the
selected request. -/
theorem predv_iff (hp : Pre p L m) {c R b : Nat} {bal : BitVec 64} (hc : c < L.grid)
    (hP : PickedPre p c R bal) (hS : Sel p c (31 * R) b) {ℓ : Nat} (hℓ : ℓ < 32) :
    predv p c false R ℓ = decide (31 * R + ℓ < b) := by
  obtain ⟨hlt, hf, hlow, hhigh, -, hcur⟩ := picked_group hp hc hP
  have hc := cta_lt hp hc
  have hT := T_W hp (late := false) (r := R) (by omega)
  rw [hf] at hT
  have hmono := tilePrefix_mono p (show 31 * R ≤ min p.batch (31 * R + 31) by omega)
  have hw := work_lt hp (show min p.batch (31 * R + 31) ≤ p.batch by omega)
  have hw' := work_lt hp (show 31 * R ≤ p.batch by omega)
  have hhd := heads_lt hp
  have hl := le_work hp (tilePrefix p (min p.batch (31 * R + 31)) - tilePrefix p (31 * R))
  have hl' := le_work hp (tilePrefix p (min p.batch (31 * R + 31)))
  have hle : (tilePrefix p (min p.batch (31 * R + 31)) - tilePrefix p (31 * R)) * p.heads ≤
      tilePrefix p (min p.batch (31 * R + 31)) * p.heads :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hsub : sub32 (curv p c false R) (mul32 (T p false R) (H p)) =
      W (tilePrefix p (31 * R) * p.heads) := by
    rw [hcur, hT, H_W hp, mul32_W (by omega) (by omega) (by omega), sub32_W hle (by omega)]
    congr 1
    rw [← Nat.sub_mul, Nat.sub_sub_self hmono]
  have hsum := groupTiles_eq p (show 31 * R ≤ p.batch by omega) (show ℓ + 1 ≤ 32 by omega)
  have hwin := hp.groupWindow_signed (show 31 * R ≤ p.batch by omega) hℓ 32
  rw [prefixWindow_warp _ hℓ] at hwin
  have hend := tilePrefix_mono p (show min p.batch (31 * R + min 31 (ℓ + 1)) ≤ p.batch by omega)
  have hwe := work_lt hp (show min p.batch (31 * R + min 31 (ℓ + 1)) ≤ p.batch by omega)
  have hle2 := le_work hp (∑ i ∈ Finset.range (ℓ + 1), groupLaneTiles p (31 * R) i)
  have hdist : (∑ i ∈ Finset.range (ℓ + 1), groupLaneTiles p (31 * R) i) * p.heads +
      tilePrefix p (31 * R) * p.heads =
        (tilePrefix p (31 * R) + ∑ i ∈ Finset.range (ℓ + 1), groupLaneTiles p (31 * R) i) *
          p.heads := by ring
  have hval : (tilePrefix p (31 * R) + ∑ i ∈ Finset.range (ℓ + 1), groupLaneTiles p (31 * R) i)
      * p.heads < 2 ^ 31 := by rw [hsum]; exact hwe
  rw [predv, psum5_W hp (by omega) hℓ, hf, hsub, H_W hp]
  simp only [xs]
  rw [mad32_W (by omega) (by omega) (by omega), hdist, kw_W, scmp_le_W hval hc]
  exact decide_eq_decide.mpr (groupBallot_iff p hS.first_le hS.lt_group hS.lt_batch hℓ hS.low
    hS.high)

/-- **The ballot counts the requests of the group before the selected one.** -/
theorem ballot (hp : Pre p L m) {c R b : Nat} {bal : BitVec 64} (hc : c < L.grid)
    (hP : PickedPre p c R bal) (hS : Sel p c (31 * R) b) :
    popc bal = W (b - 31 * R) ∧ scmpi .eq .b bal 0 = decide (b = 31 * R) := by
  obtain ⟨w, hw, rfl⟩ := hP.2.1
  have hbits : ∀ ℓ < 32, w.getLsbD ℓ = decide (ℓ < b - 31 * R) := by
    intro ℓ hℓ
    rw [hw ℓ hℓ, predv_iff hp hc hP hS hℓ]
    have := hS.first_le
    exact decide_eq_decide.mpr (by omega)
  have hwt : w.toNat < 2 ^ 32 := w.isLt
  have hr : r32 (BitVec.ofNat 64 w.toNat) = BitVec.ofNat 64 w.toNat := r32_W hwt
  have hn : (BitVec.ofNat 64 w.toNat).toNat = w.toNat := toNat_W (by omega)
  have hS' := hS
  constructor
  · simp only [popc, hr, hn]
    rw [ballot_popc_prefix (by have := hS.lt_group; have := hS.first_le; omega) hbits]
  · have hi : (i32 ((0 : Nat) : Int)).toNat = 0 := rfl
    simp only [scmpi, PTX.compare, hr, hn, show ((0 : Int)) = ((0 : Nat) : Int) from rfl, hi]
    by_cases h0 : b = 31 * R
    · have : w = 0 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [hbits i hi]
        simp [h0]
      subst this
      simp [h0]
    · have h1 := hbits 0 (by decide)
      have hpos : 0 < b - 31 * R := by have := hS.first_le; omega
      simp only [hpos, decide_true] at h1
      have : w.toNat ≠ 0 := by
        intro hz
        have : w = 0 := BitVec.eq_of_toNat_eq (by simpa using hz)
        subst this
        simp at h1
      simp [h0, this]

/-! ### The chosen request's coordinates -/

/-- The chosen request's work item inside the request, in numbers. -/
structure Coord (p : Params) (n item : Nat) : Prop where
  pos : 0 < n
  tiles : n * 256 < 2 ^ 30
  item_lt : item < n * p.heads
  work : n * p.heads < 2 ^ 31

set_option maxRecDepth 20000 in
/-- **The code's coordinates of a work item** are the scheduler's section coordinates. -/
theorem coords_W (hp : Pre p L m) {g : Nat} {d : D} {n item : Nat} (hC : Coord p n item)
    (hr : sub32 (ctaW L g) (add32 (sub32 d.cur (mul32 d.tot (headsW p))) d.pv) = W item)
    (hn : d.nt = W n) :
    let w := sectionWidth n p.heads
    let start := item / (w * n) * w
    let count := min w (p.heads - start)
    let pos := item % (w * n)
    coords p L g d = ⟨W (2 ^ 30 + 256 * (sectionCoords n p.heads w item).1),
      W (sectionCoords n p.heads w item).2, W item, W (w * n), W pos, W count⟩ ∧
    divOk (W item) (W (w * n)) = true ∧ divOk (W pos) (W count) = true := by
  intro w start count pos
  have ew : w = sectionWidth n p.heads := rfl
  have es : start = item / (w * n) * w := rfl
  have ec : count = min w (p.heads - start) := rfl
  have ep : pos = item % (w * n) := rfl
  obtain ⟨sid, esid⟩ : ∃ sid, sid = item / (w * n) := ⟨_, rfl⟩
  have hdm0 := Nat.mod_add_div item (w * n)
  rw [← ep, ← esid] at hdm0
  have hdm : pos + sid * (w * n) = item := by rw [Nat.mul_comm sid]; exact hdm0
  clear hdm0
  have hdv : sid * (w * n) ≤ item := by rw [esid]; exact Nat.div_mul_le_self _ _
  have hfinal : sectionCoords n p.heads w item = (n - 1 - pos / count, start + pos % count) := by
    simp only [sectionCoords, ← esid, ← ep]
    rw [← show start = sid * w by rw [es, esid], ← ec]
  have hq0 : ∀ (hi : item < 2 ^ 31) (hw : w * n < 2 ^ 31) (hw0 : 0 < w * n),
      fdiv (W item) (W (w * n)) = W sid := fun hi hw hw0 => by
    rw [esid]; exact fdiv_W hi hw hw0
  clear_value w start count pos
  rw [← esid] at es
  subst es
  clear esid
  have hhd := heads_lt hp
  have hh25 := heads_small hp
  have hh1 := heads_pos hp
  obtain ⟨hn0, hnt, hit, hwk⟩ := hC
  have hw1 : 1 ≤ w := ew ▸ sectionWidth_pos (by omega)
  have hw16 : w ≤ 16 := by rw [ew]; simp only [sectionWidth]; split_ifs <;> omega
  have hwh : w ≤ p.heads := ew ▸ Nat.min_le_left _ _
  have hwn : w * n ≤ 16 * n := Nat.mul_le_mul_right n hw16
  have hwn0 : 0 < w * n := Nat.mul_pos (by omega) hn0
  have hitem : item < 2 ^ 31 := by omega
  have hsn : sid * w * n = sid * (w * n) := by ring
  have hsidle : sid ≤ sid * (w * n) := Nat.le_mul_of_pos_right _ hwn0
  have hposlt : pos < w * n := by rw [ep]; exact Nat.mod_lt _ hwn0
  have hstart : sid * w < p.heads := by
    by_contra h
    have := Nat.mul_le_mul_right n (Nat.le_of_not_lt h)
    rw [Nat.mul_comm p.heads n] at this
    omega
  have hcount1 : 1 ≤ count := by rw [ec]; omega
  have hcountw : count ≤ w := by rw [ec]; exact Nat.min_le_left _ _
  have hposc : pos < count * n := by
    rw [ec]
    rcases Nat.le_total w (p.heads - sid * w) with h | h
    · rw [Nat.min_eq_left h]; exact hposlt
    · rw [Nat.min_eq_right h, Nat.sub_mul]
      have : n * p.heads = p.heads * n := Nat.mul_comm _ _
      omega
  have hqc : pos / count < n := by
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm]; exact hposc
  have hn256 : n * 256 < 2 ^ 32 := by omega
  have h256 : shl d.nt 8 = W (256 * n) := by rw [hn, shl8_W hn256]
  have hk : paramW 800 = W 800 := r32_W (by decide)
  have hsh (k : Nat) (hk : k ≤ 6) : shrs (W (256 * n)) (k : Int) = W (256 * n / 2 ^ k) :=
    toNat_shrs_W (by omega) (by omega)
  have s3 : shrs (W (256 * n)) 3 = W (32 * n) := by
    have := hsh 3 (by decide); rw [show 256 * n / 2 ^ 3 = 32 * n by omega] at this; exact this
  have s4 : shrs (W (256 * n)) 4 = W (16 * n) := by
    have := hsh 4 (by decide); rw [show 256 * n / 2 ^ 4 = 16 * n by omega] at this; exact this
  have s5 : shrs (W (256 * n)) 5 = W (8 * n) := by
    have := hsh 5 (by decide); rw [show 256 * n / 2 ^ 5 = 8 * n by omega] at this; exact this
  have s6 : shrs (W (256 * n)) 6 = W (4 * n) := by
    have := hsh 6 (by decide); rw [show 256 * n / 2 ^ 6 = 4 * n by omega] at this; exact this
  have hgt (x : Nat) (hx : x < 2 ^ 31) : scmp .gt .s (W x) (W 800) = decide (800 < x) :=
    scmp_gt_W hx (by decide)
  have hH : headsW p = W p.heads := H_W hp
  have hW : min32 (sel (scmp .gt .s (shrs (shl d.nt 8) 3) (paramW 800))
      (sel (scmp .gt .s (shrs (shl d.nt 8) 4) (paramW 800))
        (sel (scmp .gt .s (shrs (shl d.nt 8) 5) (paramW 800))
          (sel (scmp .gt .s (shrs (shl d.nt 8) 6) (paramW 800)) (i32 1) (i32 2)) (i32 4))
        (i32 8)) (i32 16)) (headsW p) = W w := by
    rw [h256, hk, s3, s4, s5, s6, hgt _ (by omega), hgt _ (by omega), hgt _ (by omega),
      hgt _ (by omega), hH]
    have i1 : i32 1 = W 1 := rfl
    have i2 : i32 2 = W 2 := rfl
    have i4 : i32 4 = W 4 := rfl
    have i8 : i32 8 = W 8 := rfl
    have i16 : i32 16 = W 16 := rfl
    by_cases c3 : 800 < 32 * n <;> by_cases c4 : 800 < 16 * n <;> by_cases c5 : 800 < 8 * n <;>
      by_cases c6 : 800 < 4 * n <;>
      simp only [sel, c3, c4, c5, c6, decide_true, decide_false, ↓reduceIte,
        Bool.false_eq_true, i1, i2, i4, i8, i16] <;>
      rw [min32_W (by decide) hhd] <;> congr 1 <;> rw [ew] <;> simp only [sectionWidth] <;>
      split_ifs <;> omega
  have hm1 : mul32 (W w) d.nt = W (w * n) := by
    rw [hn, mul32_W (by omega) (by omega) (by omega)]
  have hq : fdiv (W item) (W (w * n)) = W sid := hq0 hitem (by omega) hwn0
  have hpos : sub32 (W item) (mul32 (W sid) (W (w * n))) = W pos := by
    rw [mul32_W (by omega) (by omega) (by omega), sub32_W hdv (by omega)]
    congr 1; omega
  have hst : mul32 (W sid) (W w) = W (sid * w) := mul32_W (by omega) (by omega) (by omega)
  have hcnt : sel (scmp .gt .s (add32 (W (sid * w)) (W w)) (headsW p))
      (sub32 (headsW p) (W (sid * w))) (W w) = W count := by
    rw [add32_W (by omega), hH, scmp_gt_W (by omega) hhd, ec]
    by_cases h : p.heads < sid * w + w
    · simp only [h, decide_true, sel, ↓reduceIte]
      rw [sub32_W (by omega) (by omega)]
      congr 1; omega
    · simp only [h, decide_false, sel, Bool.false_eq_true, ↓reduceIte]
      congr 1; omega
  have hq2 : fdiv (W pos) (W count) = W (pos / count) := fdiv_W (by omega) (by omega) (by omega)
  have hpcd := Nat.mod_add_div pos count
  have hqle : pos / count ≤ pos := Nat.div_le_self _ _
  have hqm : count * (pos / count) ≤ pos := Nat.mul_div_le pos count
  have hrow : addi (shl (add32 d.nt (not32 (W (pos / count)))) 8) 1073741824 =
      W (2 ^ 30 + 256 * (n - 1 - pos / count)) := by
    rw [hn, not32_add_W hqc (by omega)]
    generalize pos / count = q at hqc ⊢
    have hb : n - 1 - q < 2 ^ 22 := by omega
    generalize n - 1 - q = r at hb ⊢
    rw [shl8_W (by omega), show (1073741824 : Int) = ((1073741824 : Nat) : Int) by norm_num,
      addi_W (by norm_num) (by omega)]
    congr 1
    omega
  have hhead : sub32 (add32 (W pos) (W (sid * w))) (mul32 (W (pos / count)) (W count)) =
      W (sid * w + pos % count) := by
    have hc : pos / count * count = count * (pos / count) := Nat.mul_comm _ _
    rw [add32_W (by omega), mul32_W (by omega) (by omega) (by omega),
      sub32_W (by omega) (by omega)]
    congr 1
    omega
  obtain ⟨-, hok1⟩ := sdiv_W hitem (show w * n < 2 ^ 31 by omega) hwn0
  obtain ⟨-, hok2⟩ := sdiv_W (show pos < 2 ^ 31 by omega) (show count < 2 ^ 31 by omega)
    (by omega)
  refine ⟨?_, hok1, hok2⟩
  rw [hfinal]
  simp only [coords]
  rw [hr, hW, hm1, hq, hpos, hst, hcnt, hq2, hrow, hhead]

/-- The chosen request's prefix of work. -/
theorem pvv_W (hp : Pre p L m) {c R b : Nat} {bal : BitVec 64} (hc : c < L.grid)
    (hP : PickedPre p c R bal) (hS : Sel p c (31 * R) b) :
    pvv p false R bal = W ((tilePrefix p b - tilePrefix p (31 * R)) * p.heads) := by
  obtain ⟨hlt, hf, hlow, hhigh, hgxv, hcurv⟩ := picked_group hp hc hP
  obtain ⟨hpopc, hzero⟩ := ballot hp hc hP hS
  have hb1 := hS.first_le
  have hb2 := hS.lt_group
  have hb3 := hS.lt_batch
  have hbb := batch_lt hp
  have hhd := heads_lt hp
  have hmono := tilePrefix_mono p (show 31 * R ≤ b by omega)
  have hwb := work_lt hp (show b ≤ p.batch by omega)
  rw [pvv, hzero]
  by_cases h0 : b = 31 * R
  · subst h0
    simp only [decide_true, ↓reduceIte, Nat.sub_self, Nat.zero_mul]
    exact i32_zero
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hlane : (addi (popc bal) (-1)).toNat % 32 = b - 31 * R - 1 := by
      have hn : (i32 (-1)).toNat = 2 ^ 32 - 1 := by
        show (truncBits 32 (BitVec.ofInt 64 (-1))).toNat = 2 ^ 32 - 1
        decide
      have hr : (r32 (W (b - 31 * R))).toNat = b - 31 * R := by
        rw [r32_W (by omega)]; exact toNat_W (by omega)
      rw [hpopc]
      show (BitVec.ofNat 64 ((r32 (W (b - 31 * R)) + i32 (-1)).toNat % 2 ^ 32)).toNat % 32 = _
      rw [BitVec.toNat_ofNat, BitVec.toNat_add, hr, hn]
      omega
    rw [hlane, psum5_W hp (by omega) (by omega), hf, H_W hp]
    have hsum := groupTiles_eq p (show 31 * R ≤ p.batch by omega)
      (show b - 31 * R - 1 + 1 ≤ 32 by omega)
    rw [show min 31 (b - 31 * R - 1 + 1) = b - 31 * R by omega,
      show 31 * R + (b - 31 * R) = b by omega, Nat.min_eq_right (by omega)] at hsum
    simp only [xs]
    have hle := le_work hp (tilePrefix p b - tilePrefix p (31 * R))
    have hle2 : (tilePrefix p b - tilePrefix p (31 * R)) * p.heads ≤ tilePrefix p b * p.heads :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    rw [show ∑ i ∈ Finset.range (b - 31 * R - 1 + 1), groupLaneTiles p (31 * R) i =
      tilePrefix p b - tilePrefix p (31 * R) by omega, mul32_W (by omega) (by omega) (by omega)]

/-- **A scan that ended at a group of the batch picked a request of the batch**: the CTA's work
item lies in the group (`picked_group`), so the ballot counts the requests before it
(`ballot`) and the chosen request is it, below the batch. -/
theorem picked_of_pre (hp : Pre p L m) {c R : Nat} {bal : BitVec 64} (hc : c < L.grid)
    (h : PickedPre p c R bal) : Picked p c R bal := by
  refine ⟨h.1, h.2.1, h.2.2, ?_⟩
  obtain ⟨hlt, hf, hlow, hhigh, hgxv, hcurv⟩ := picked_group hp hc h
  obtain ⟨b, ⟨hb1, hb2, hb3, hb4, hb5⟩, -⟩ := groupContains_request p hlow hhigh
  have hS : Sel p c (31 * R) b := ⟨hb1, hb2, hb3, hb4, hb5⟩
  obtain ⟨hpopc, hzero⟩ := ballot hp hc h hS
  have hbb := batch_lt hp
  have hchosen : chosen (chosenD p c R bal) = W b := by
    simp only [chosen, chosenD, hgxv, hpopc]
    rw [add32_W (by omega)]; congr 1; omega
  rw [hchosen, show paramW p.batch = W p.batch from r32_W (by omega),
    scmp_lt_W (by omega) (by omega)]
  exact decide_eq_true (by omega)


/-- **The scan of a CTA with a work item ends at a group of the batch.** -/
theorem end_of_work (hp : Pre p L m) {c R b : Nat} (hc : c < L.grid) (hb : b < p.batch)
    (hhi : c < tilePrefix p (b + 1) * p.heads) (hE : End p c false R) :
    scmp .ge .s (gxv p c false R) (batchOf p false) = false := by
  obtain ⟨hReach, hcont⟩ := hE
  have hbb := batch_lt hp
  have hc := cta_lt hp hc
  have hwork : c < tilePrefix p p.batch * p.heads :=
    hhi.trans_le (Nat.mul_le_mul_right _ (tilePrefix_mono p (by omega)))
  have hfirst : 31 * R < p.batch ∧ reqN p R 0 = 31 * R := by
    rcases Nat.eq_zero_or_pos R with rfl | hR
    · exact ⟨by omega, rfl⟩
    · exact reached_first hp hReach hR
  obtain ⟨hlt, hf⟩ := hfirst
  have hA1 := A_succ_W hp hReach (by omega)
  rw [hf] at hA1
  have hw := work_lt hp (show min p.batch (31 * R + 31) ≤ p.batch by omega)
  have hG1 : addi (G p false (R + 1)) 31 = W (31 * R + 31) := by
    rw [G_W hp false (R + 1) (by omega), addi31_W (by omega)]
    congr 1; simp only [Nat.add_sub_cancel]; omega
  have hle : scmp .le .s (A p false (R + 1)) (kw c) =
      decide (tilePrefix p (min p.batch (31 * R + 31)) * p.heads ≤ c) := by
    rw [hA1, kw_W, scmp_le_W hw hc]
  have hT : ¬ tilePrefix p (min p.batch (31 * R + 31)) * p.heads ≤ c := by
    intro hT
    rw [cont_eq, hle, hG1, batchOf_W hp, scmp_ge_W (by omega) (by omega)] at hcont
    simp only [hT, decide_true, Bool.true_and, Bool.not_eq_eq_eq_not, Bool.not_false,
      decide_eq_true_eq] at hcont
    rw [Nat.min_eq_left hcont] at hT
    omega
  have hat : atTotal p c false R = true := by
    rw [atTotal_eq, hle]; simp [hT]
  have hgx : gxv p c false R = W (31 * R) := by
    cases R with
    | zero => simp only [gxv, hat, ↓reduceIte]; rfl
    | succ R =>
      simp only [gxv, hat, ↓reduceIte]
      rw [G_W hp false (R + 1) (by omega), addi31_W (by omega), batchOf_W hp,
        min32_W (by omega) (by omega)]
      congr 1
      simp only [Nat.add_sub_cancel]
      omega
  rw [hgx, batchOf_W hp, scmp_ge_W (by omega) (by omega)]
  exact decide_eq_false (by omega)

/-! ### The scan's end, the ideal ballot, and the CTA's tile -/

section
variable (p : Params) (c : Nat) (late : Bool)

/-- The end round of the scan of pass `late`, searched from round `r` with fuel `f`. -/
@[expose] def endFrom : Nat → Nat → Nat
  | 0, r => r
  | f + 1, r => if cont p c late r then endFrom f (r + 1) else r

/-- **The round at which the scan of pass `late` of CTA `c` ends.** -/
@[expose] def endR : Nat := endFrom p c late (p.batch + 1) 0

/-- The ballot word of the 32 lanes' predicates `f`. -/
@[expose] def ballotOf (f : Nat → Bool) : BitVec 32 :=
  (BitVec.ofBoolListLE ((List.range 32).map f)).setWidth 32

/-- **The ideal ballot** of the scan of pass `late` ended at round `R`, as the machine holds it. -/
@[expose] def balv (R : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (ballotOf (predv p c late R)).toNat

/-- The chosen request of a pass ended at round `R` with ballot `bal`. -/
@[expose] def chosenV (R : Nat) (bal : BitVec 64) : BitVec 64 := add32 (popc bal) (gxv p c late R)

/-- The work before the chosen request's group, and the CTA's item inside the chosen request. -/
@[expose] def baseV (R : Nat) : BitVec 64 := sub32 (curv p c late R) (mul32 (T p late R) (H p))
@[expose] def itemV (R : Nat) (bal : BitVec 64) : BitVec 64 :=
  sub32 (kw c) (add32 (baseV p c late R) (pvv p late R bal))

end

variable {p : Params} {c : Nat} {late : Bool}

theorem ballotOf_getLsbD (f : Nat → Bool) {l : Nat} (hl : l < 32) :
    (ballotOf f).getLsbD l = f l := by
  rw [ballotOf, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE]
  simp [hl]

theorem balOf_balv (R : Nat) : BalOf p c late R (balv p c late R) :=
  ⟨_, fun _ h => ballotOf_getLsbD _ h, rfl⟩

/-- A reached round is at most the batch. -/
theorem reached_le (hp : Pre p L m) {r : Nat} (hr : Reached p c late r) : r ≤ p.batch := by
  rcases Nat.eq_zero_or_pos r with rfl | h
  · omega
  · have := (reached_first hp hr h).1; omega

theorem end_endFrom (hp : Pre p L m) :
    ∀ f r, Reached p c late r → p.batch + 1 ≤ r + f → End p c late (endFrom p c late f r) := by
  intro f
  induction f with
  | zero =>
    intro r hr hf
    refine ⟨hr, ?_⟩
    show cont p c late r = false
    cases h : cont p c late r
    · rfl
    · have h1 : Reached p c late (r + 1) := fun r' hr' => by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr') with h' | rfl
        · exact hr r' h'
        · exact h
      have := reached_le hp h1
      omega
  | succ f ih =>
    intro r hr hf
    unfold endFrom
    cases h : cont p c late r
    · exact ⟨hr, h⟩
    · simp only [ite_true]
      refine ih (r + 1) (fun r' hr' => ?_) (by omega)
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr') with h' | rfl
      · exact hr r' h'
      · exact h

/-- **The scan ends.** -/
theorem end_endR (hp : Pre p L m) : End p c late (endR p c late) :=
  end_endFrom hp _ 0 (fun _ h => absurd h (Nat.not_lt_zero _)) (by omega)

theorem endR_eq (hp : Pre p L m) {R : Nat} (h : End p c late R) : endR p c late = R :=
  (end_endR hp).unique h

/-- **A CTA past the batch's work runs out of groups**: its scan ends at the batch. -/
theorem idle_exit (hp : Pre p L m) {R : Nat} (hc : c < L.grid)
    (hW : tilePrefix p p.batch * p.heads ≤ c) (hE : End p c late R) :
    scmp .ge .s (gxv p c late R) (batchOf p late) = true := by
  obtain ⟨hReach, hcont⟩ := hE
  have hbb := batch_lt hp
  have hc := cta_lt hp hc
  have hfirst : 31 * R < p.batch ∧ reqN p R 0 = 31 * R := by
    rcases Nat.eq_zero_or_pos R with rfl | hR
    · exact ⟨by have := hp.shape.1; omega, rfl⟩
    · exact reached_first hp hReach hR
  obtain ⟨hlt, hf⟩ := hfirst
  have hA1 := A_succ_W hp hReach (by omega)
  rw [hf] at hA1
  have hw := work_lt hp (show min p.batch (31 * R + 31) ≤ p.batch by omega)
  have hG1 : addi (G p late (R + 1)) 31 = W (31 * R + 31) := by
    rw [G_W hp late (R + 1) (by omega), addi31_W (by omega)]
    congr 1; simp only [Nat.add_sub_cancel]; omega
  have hmono := Nat.mul_le_mul_right p.heads
    (tilePrefix_mono p (show min p.batch (31 * R + 31) ≤ p.batch by omega))
  have hle : scmp .le .s (A p late (R + 1)) (kw c) = true := by
    rw [hA1, kw_W, scmp_le_W hw hc]
    exact decide_eq_true (by omega)
  have hat : atTotal p c late R = false := by rw [atTotal_eq, hle]; rfl
  rw [cont_eq, hle, hG1, batchOf_W hp, scmp_ge_W (by omega) (by omega)] at hcont
  simp only [Bool.true_and, Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq] at hcont
  have hgx : gxv p c late R = W p.batch := by
    cases R with
    | zero =>
      simp only [gxv, hat, Bool.false_eq_true, ↓reduceIte]
      rw [hG1, batchOf_W hp, min32_W (by omega) (by omega), Nat.min_eq_right (by omega)]
    | succ R =>
      simp only [gxv, hat, Bool.false_eq_true, ↓reduceIte]
      rw [hG1, batchOf_W hp, min32_W (by omega) (by omega), Nat.min_eq_right (by omega)]
  rw [hgx, batchOf_W hp, scmp_ge_W (by omega) (by omega)]
  exact decide_eq_true (le_refl _)


/-- **The first pass's choice in numbers**: the request `b` whose work holds the CTA, its tile
count, and the CTA's item inside it. -/
theorem pick_vals (hp : Pre p L m) {R : Nat} {bal : BitVec 64} (hc : c < L.grid)
    (hP : PickedPre p c R bal) :
    ∃ b, Thread.Work p c b ∧ chosenV p c false R bal = W b ∧
      ntv p false R bal = W (requestTiles p b) ∧
      itemV p c false R bal = W (c - tilePrefix p b * p.heads) ∧
      baseV p c false R = W (tilePrefix p (31 * R) * p.heads) := by
  obtain ⟨hlt, hf, hlow, hhigh, hgxv, hcurv⟩ := picked_group hp hc hP
  obtain ⟨b, ⟨hb1, hb2, hb3, hb4, hb5⟩, -⟩ := groupContains_request p hlow hhigh
  have hS : Sel p c (31 * R) b := ⟨hb1, hb2, hb3, hb4, hb5⟩
  obtain ⟨hpopc, hzero⟩ := ballot hp hc hP hS
  have hc' := cta_lt hp hc
  have hbb := batch_lt hp
  have hhd := heads_lt hp
  have hchosen : chosenV p c false R bal = W b := by
    simp only [chosenV, hgxv, hpopc]
    rw [add32_W (by omega)]; congr 1; omega
  have hntv : ntv p false R bal = W (requestTiles p b) := by
    rw [ntv, hpopc, tlv_W hp (by rw [toNat_W (by omega)]; omega)]
    rw [toNat_W (by omega), Nat.mod_eq_of_lt (by omega), hf]
    simp only [xs, groupLaneTiles]
    split_ifs with h1
    · congr 2; omega
    · exact absurd ⟨by omega, by omega⟩ h1
  have hmono := tilePrefix_mono p (show 31 * R ≤ b by omega)
  have hmono' := tilePrefix_mono p (show b ≤ min p.batch (31 * R + 31) by omega)
  have hw := work_lt hp (show min p.batch (31 * R + 31) ≤ p.batch by omega)
  have hwb := work_lt hp (show b ≤ p.batch by omega)
  have hw' := work_lt hp (show 31 * R ≤ p.batch by omega)
  have hpvv := pvv_W hp hc hP hS
  have hT := T_W hp (late := false) (r := R) (by omega)
  rw [hf] at hT
  have hle := le_work hp (tilePrefix p (min p.batch (31 * R + 31)) - tilePrefix p (31 * R))
  have hle3 : (tilePrefix p (min p.batch (31 * R + 31)) - tilePrefix p (31 * R)) * p.heads ≤
      tilePrefix p (min p.batch (31 * R + 31)) * p.heads := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hbase : baseV p c false R = W (tilePrefix p (31 * R) * p.heads) := by
    rw [baseV, hcurv, hT, H_W hp, mul32_W (by omega) (by omega) (by omega),
      sub32_W hle3 (by omega)]
    congr 1
    rw [← Nat.sub_mul, Nat.sub_sub_self (hmono.trans hmono')]
  have hitem : itemV p c false R bal = W (c - tilePrefix p b * p.heads) := by
    have hle4 : (tilePrefix p b - tilePrefix p (31 * R)) * p.heads ≤ tilePrefix p b * p.heads :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have hsplit : tilePrefix p (31 * R) * p.heads +
        (tilePrefix p b - tilePrefix p (31 * R)) * p.heads = tilePrefix p b * p.heads := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' hmono]
    rw [itemV, hbase, hpvv, add32_W (by omega), hsplit, kw_W, sub32_W hb4 (by omega)]
  exact ⟨b, ⟨hb3, hb4, hb5⟩, hchosen, hntv, hitem, hbase⟩

/-- The work item of CTA `c` inside request `b`, in numbers. -/
theorem coord_of_work (hp : Pre p L m) {b : Nat} (hW : Thread.Work p c b) :
    Coord p (requestTiles p b) (c - tilePrefix p b * p.heads) := by
  obtain ⟨hb3, hb4, hb5⟩ := hW
  have hwb1 := work_lt hp (show b + 1 ≤ p.batch by omega)
  have hn1 := tilePrefix_succ p b
  have hrt := requestTiles_mul_le p b
  have hql : p.qLength b ≤ p.totalQ := by
    have := hp.qOffset_le_total (show b + 1 ≤ p.batch by omega)
    simp only [Params.qLength]; omega
  obtain ⟨hb0, -, -, -, -, htq⟩ := hp.shape
  have hm : tilePrefix p (b + 1) * p.heads =
      tilePrefix p b * p.heads + requestTiles p b * p.heads := by rw [hn1, Nat.add_mul]
  have ht1 : requestTiles p b * 256 < 2 ^ 30 := by
    have := hrt; have := hql; have := htq; have := hb0
    omega
  have hb5' := hb5
  rw [hm] at hb5'
  have hw1 := hwb1
  rw [hm] at hw1
  refine ⟨?_, ht1, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (requestTiles p b) with h | h
    · rw [h, Nat.zero_mul] at hb5'; omega
    · exact h
  · generalize requestTiles p b * p.heads = nh at hb5' ⊢; omega
  · generalize requestTiles p b * p.heads = nh at hw1 ⊢; omega

set_option maxRecDepth 20000 in
/-- **The output warp's coordinates of the first pass's choice** are the CTA's tile's, and their
two divisions have rules. -/
theorem chosen_spec (hp : Pre p L m) {g R : Nat} {bal : BitVec 64} {d : D} (hc : c < L.grid)
    (hgc : g / L.block = c) (hC : ChosenAt p c R bal d) :
    ∃ b, Thread.Work p c b ∧ chosen d = W b ∧
      (coords p L g d).row =
        W (2 ^ 30 + 256 * (PTX.Kernels.TmlFa4Fwd.Epilogue.assignedCoordinates p b c).1) ∧
      (coords p L g d).head = W (PTX.Kernels.TmlFa4Fwd.Epilogue.assignedCoordinates p b c).2 ∧
      divOk (coords p L g d).n1 (coords p L g d).d1 = true ∧
      divOk (coords p L g d).n2 (coords p L g d).d2 = true := by
  obtain ⟨hP, htot, hgx, hcur, hbal, hpv, hnt⟩ := hC
  obtain ⟨b, hW, hch, hntv, hitem, -⟩ := pick_vals hp hc hP.pre
  have hr : sub32 (ctaW L g) (add32 (sub32 d.cur (mul32 d.tot (headsW p))) d.pv) =
      W (c - tilePrefix p b * p.heads) := by
    rw [← hitem, itemV, baseV, htot, hcur, hpv, show ctaW L g = kw c by rw [← hgc]]
  obtain ⟨hco, h1, h2⟩ := coords_W hp (coord_of_work hp hW) hr (hnt.trans hntv)
  refine ⟨b, hW, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hch, chosen, chosenV, hbal, hgx]
  · rw [hco]; rfl
  · rw [hco]; rfl
  · rw [hco]; exact h1
  · rw [hco]; exact h2

/-- **The scan of CTA `c` ends with the CTA's tile** (`Ref/Tiles.lean`'s `tileMap`): a CTA with
work item `t` (request `t.batch`) picks request `t.batch` with the tile's first row and head; a
CTA without one ends its first pass at the batch (and returns). -/
theorem scan_tile (hp : Pre p L m) (hc : c < L.grid) :
    (∀ t, Thread.tileMap p L c = some t →
      Picked p c (endR p c false) (balv p c false (endR p c false)) ∧
      chosenV p c false (endR p c false) (balv p c false (endR p c false)) = W t.batch ∧
      Thread.Work p c t.batch ∧ t = Thread.workTile p c t.batch ∧
      ntv p false (endR p c false) (balv p c false (endR p c false)) =
        W (requestTiles p t.batch) ∧
      itemV p c false (endR p c false) (balv p c false (endR p c false)) =
        W (c - tilePrefix p t.batch * p.heads) ∧
      ∀ g, g / L.block = c →
        let d := chosenD p c (endR p c false) (balv p c false (endR p c false))
        (coords p L g d).row = W (2 ^ 30 + t.row) ∧ (coords p L g d).head = W t.head ∧
        divOk (coords p L g d).n1 (coords p L g d).d1 = true ∧
        divOk (coords p L g d).n2 (coords p L g d).d2 = true) ∧
    (Thread.tileMap p L c = none →
      scmp .ge .s (gxv p c false (endR p c false)) (batchOf p false) = true) := by
  have hE := end_endR (late := false) (c := c) hp
  constructor
  · intro t ht
    obtain ⟨-, b, hW, rfl⟩ := Thread.tileMap_some ht
    have hgx := end_of_work hp hc hW.1 hW.2.2 hE
    have hP := picked_of_pre hp hc ⟨hE, balOf_balv _, hgx⟩
    obtain ⟨b', hW', hch, hntv, hitem, -⟩ := pick_vals hp hc hP.pre
    obtain rfl := hW.unique hW'
    refine ⟨hP, hch, hW, rfl, hntv, hitem, fun g hgc => ?_⟩
    obtain ⟨b'', hW'', -, h1, h2, h3, h4⟩ :=
      chosen_spec (d := chosenD p c _ _) hp hc hgc ⟨hP, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain rfl := hW.unique hW''
    exact ⟨h1, h2, h3, h4⟩
  · intro ht
    refine idle_exit hp hc (Nat.le_of_not_lt fun hlt => ?_) hE
    obtain ⟨b, hb, -⟩ := tileBatch_existsUnique p hlt
    rw [Thread.tileMap_eq hc hb] at ht
    cases ht

/-! ## The scheduled collectives -/

/-- A scheduled collective: a shuffle of an operand, or a ballot of a predicate. -/
inductive Coll where
  | shfl (a : Value)
  | vote (b : Bool)

section
variable (p : Params) (c : Nat) (late : Bool)

/-- Collective `j < 7` of round `r` of lane `ℓ`: the `down` (the lane's word), the five `up` (the
partial sums), the `total` (the inclusive prefix). -/
@[expose] def roundColl (r j ℓ : Nat) : Coll :=
  if j = 0 then .shfl (w32 (wv p late r ℓ)) else .shfl (w32 (psum p late r (j - 1) ℓ))

/-- Pass `late` of CTA `c` ends at a group of the batch, and votes. -/
@[expose] def votes : Bool := !scmp .ge .s (gxv p c late (endR p c late)) (batchOf p late)

/-- The collectives of pass `late`: seven per round, then the ballot and one or two shuffles. -/
@[expose] def passLen : Nat :=
  7 * (endR p c late + 1) +
    if votes p c late then 1 + selN (balv p c late (endR p c late)) else 0

/-- Collective `o` of pass `late` of lane `ℓ`. -/
@[expose] def passColl (ℓ o : Nat) : Coll :=
  if o < 7 * (endR p c late + 1) then roundColl p late (o / 7) (o % 7) ℓ
  else if o = 7 * (endR p c late + 1) then .vote (predv p c late (endR p c late) ℓ)
  else if o = 7 * (endR p c late + 1) + 1 ∧
      scmpi .eq .b (balv p c late (endR p c late)) 0 = false then
    .shfl (w32 (psum p late (endR p c late) 5 ℓ))
  else .shfl (w32 (tlv p late (endR p c late) ℓ))

/-- The first pass picks a request of the batch (the warp writes its tile and runs pass 2). -/
@[expose] def picks : Bool :=
  votes p c false &&
    scmp .lt .s (chosenV p c false (endR p c false) (balv p c false (endR p c false)))
      (paramW p.batch)

end


/-! ### Positions in a pass -/

section Pos

theorem picked_eq (hp : Pre p L m) {R : Nat} {bal : BitVec 64} (h : Picked p c R bal) :
    R = endR p c false ∧ bal = balv p c false R ∧ picks p c = true := by
  obtain rfl := (endR_eq hp h.1).symm
  obtain rfl := h.2.1.unique (balOf_balv _)
  refine ⟨rfl, rfl, ?_⟩
  have h3 := h.2.2.1
  have h4 := h.2.2.2
  simp only [picks, votes, h3, Bool.not_false, Bool.true_and]
  exact h4

theorem end_reached (hp : Pre p L m) {r : Nat} (hR : Reached p c late r) : r ≤ endR p c late :=
  hR.le_end (end_endR hp)

/-- The collective of round `r`, step `j` of a pass. -/
theorem passColl_round (hp : Pre p L m) {r j l : Nat} (hR : Reached p c late r) (hj : j < 7) :
    7 * r + j < passLen p c late ∧ passColl p c late l (7 * r + j) = roundColl p late r j l := by
  have := end_reached hp hR
  constructor
  · unfold passLen; omega
  · unfold passColl
    split_ifs <;> first | omega | (congr 1 <;> omega)

theorem votes_of (hp : Pre p L m) {R : Nat} (hE : End p c late R)
    (hgx : scmp .ge .s (gxv p c late R) (batchOf p late) = false) : votes p c late = true := by
  obtain rfl := endR_eq hp hE
  simp [votes, hgx]

/-- The ballot's position of a pass. -/
theorem passColl_vote (hp : Pre p L m) {R l : Nat} (hE : End p c late R)
    (hgx : scmp .ge .s (gxv p c late R) (batchOf p late) = false) :
    7 * (R + 1) < passLen p c late ∧
      passColl p c late l (7 * (R + 1)) = .vote (predv p c late R l) := by
  have hv := votes_of hp hE hgx
  obtain rfl := endR_eq hp hE
  constructor
  · simp only [passLen, hv, ↓reduceIte]; omega
  · unfold passColl
    split_ifs <;> first | omega | rfl

/-- The prefix read's position of a pass (a non-empty ballot). -/
theorem passColl_pre (hp : Pre p L m) {R l : Nat} (hE : End p c late R)
    (hgx : scmp .ge .s (gxv p c late R) (batchOf p late) = false)
    (h0 : scmpi .eq .b (balv p c late R) 0 = false) :
    7 * (R + 1) + 1 < passLen p c late ∧
      passColl p c late l (7 * (R + 1) + 1) = .shfl (w32 (psum p late R 5 l)) := by
  have hv := votes_of hp hE hgx
  obtain rfl := endR_eq hp hE
  constructor
  · simp only [passLen, hv, ↓reduceIte, selN, h0, Bool.false_eq_true]; omega
  · unfold passColl
    split_ifs with h1 h2 h3 <;> first | omega | rfl | exact absurd ⟨rfl, h0⟩ h3

/-- The tile-count read's position of a pass. -/
theorem passColl_tiles (hp : Pre p L m) {R l : Nat} (hE : End p c late R)
    (hgx : scmp .ge .s (gxv p c late R) (batchOf p late) = false) :
    7 * (R + 1) + selN (balv p c late R) < passLen p c late ∧
      passColl p c late l (7 * (R + 1) + selN (balv p c late R)) =
        .shfl (w32 (tlv p late R l)) := by
  have hv := votes_of hp hE hgx
  obtain rfl := endR_eq hp hE
  have hs := selN_pos (balv p c late (endR p c late))
  constructor
  · simp only [passLen, hv, ↓reduceIte]; omega
  · unfold passColl
    split_ifs with h1 h2 h3
    · omega
    · omega
    · obtain ⟨h4, h0⟩ := h3
      simp only [selN, h0, Bool.false_eq_true, ↓reduceIte] at h4
      omega
    · rfl


end Pos

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceScan

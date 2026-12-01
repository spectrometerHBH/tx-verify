-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.ValueOps
public import Kernels.FlashAttn4Fwd.Proof.Ref.Defs
public import Kernels.FlashAttn4Fwd.Proof.Ref.Sites
public import Kernels.FlashAttn4Fwd.Proof.Contracts
public import Mathlib.Tactic.FinCases

public section

/-! # The softmax warps: Flow-free values and abstract machine

The softmax role's sites, states, computed values, outcome and read runs, register values and
the abstract machine (`next`, `Inv`), restated verbatim from the Flow-based thread layer
(`Ref/{SoftmaxSites, SoftmaxReals, SoftmaxRuns, SoftmaxReads, SoftmaxTable, Softmax}.lean`) over
`Ref/ValueOps` (`b32` is `PTX.V5.Core.b32`). The register table `valueOf` keeps only the floating
registers and the scale, maximum and sum registers the conditions read (`floatCtrl`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.V5.Core

noncomputable section
set_option maxRecDepth 100000

/-! ## The softmax warps: sites and states

Warps 0 to 7 of both CTAs (all lanes) run lines 1618-4514 of the PTX. Warp `w` serves stage
`st = w / 4` (the query rows `128 st …` of the CTA's 256-row half of the item) and, as the
`k = w % 4`-th warp of its stage, the Tensor Memory lanes `32 k … 32 k + 31`; its thread owns
row `ρ = tid % 128` of the stage. After the register increase and the start barrier
(`bar.sync 2, 416`) a thread walks the static schedule of its cluster (`Work`); for item `i`,
with `n` the number of key-value tiles:

* the first tile: the poll of its statistics barrier (`+240 + 8 st`, the credit of the
  correction warp), the poll of the score barrier (`+128 + 8 st`), four loads of 32 score
  columns, the row maximum, generation 0 of the named barrier `k + 3 + 4 st` (`bar.arrive`),
  the exponentials, the stores of the half-precision probabilities (`tcgen05.st`, columns
  `64 … 127` of the stage), the remote arrivals on the leader's P-ready barriers (`+144`, and
  by the elected lane `+160`), the second statistics poll and the row sum;
* `n - 1` loop trips `t`: the score poll and loads, the lazy rescale (`α`) stored to shared
  memory (`+332 + 512 st + 4 ρ`), a named-barrier generation, the exponentials and stores, the
  arrivals, the statistics poll and the rescaled row sum;
* the store of the row sum `l` and the last named-barrier generation.

After its items the thread polls the statistics barrier once more, arrives on the end barrier
(`bar.arrive 2, 416`) and leaves.

A state is the next event (`Site`), the item `i`, the loop trip `t`, the 128 words of the tile
loaded last as the loads returned them (`w`: a load may return any value), the reference
maximum (`m`, register `%r3597`) and the row sum (`l`, `%r3598`) as the values the code computed
(outcomes of the floating instructions on the loaded words, which need not be numbers). Every
register is a function of these (`SoftmaxTable`). The score of column `j` (`d.s j`) is the number
its half of the packed pair reads as (`0` where it does not read as one). -/

/-! ### Shape of the thread -/

/-- The shared-memory base address. -/
abbrev sb (L : Launch) : Nat := L.sharedBase
/-- The thread's index in the block. -/
abbrev tidOf (L : Launch) (g : Nat) : Nat := g % L.block
/-- The thread's stage (`w / 4`). -/
abbrev stOf (L : Launch) (g : Nat) : Nat := warpOf L g / 4
/-- The warp's index in its stage (`w % 4`). -/
abbrev kOf (L : Launch) (g : Nat) : Nat := warpOf L g % 4
/-- The number of key-value tiles of an item: `ceil (sk / 128)`. -/
abbrev trips (L : Launch) : Nat := Work.n L
/-- The number of work items of the thread's cluster. -/
abbrev items (L : Launch) (g : Nat) : Nat := Work.T L g

/-- The Tensor Memory address of the warp's lanes at column `col` of the stage. -/
abbrev tmem (L : Launch) (g : Nat) (col : Nat) : Nat :=
  2097152 * kOf L g + 128 * stOf L g + col

/-- The `mapa` of a barrier at offset `off` of the cluster's leader CTA. -/
@[expose] def leadPtr (L : Launch) (g : Nat) (off : Nat) : Value :=
  .ptr 32 false (.shared (ctaOf L g) (2 * (ctaOf L g / 2))) (BitVec.ofNat 64 (sb L + off))

/-- The bits of the scale parameter (`param_8`) as `ld.param.b32` reads them. -/
@[expose] def scaleV (L : Launch) : Value := .bits 32 (truncBits 32 ((L.params (param "8")).getD 0))

/-! ### Sites -/

theorem fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

theorem fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

theorem fin4_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x <;> simp

/-! `Site` is defined in `Contracts.lean` (`Softmax.Site`). -/

@[expose] def Site.pc : Site → Nat
  | .setMaxReg => Ref.Sites.setMaxReg_4 | .bar0 => Ref.Sites.bar_2
  | .statsW 0 => Ref.Sites.mbarWait_30 | .statsW 1 => Ref.Sites.mbarWait_32
  | .statsW 2 => Ref.Sites.mbarWait_34 | .statsW 3 => Ref.Sites.mbarWait_35
  | .sW false => Ref.Sites.mbarWait_31 | .sW true => Ref.Sites.mbarWait_33
  | .ld false c => Ref.Sites.tmemLoad.getD c.val 0
  | .ld true c => Ref.Sites.tmemLoad.getD (4 + c.val) 0
  | .ldW false c => Ref.Sites.tmemLoad.getD c.val 0
  | .ldW true c => Ref.Sites.tmemLoad.getD (4 + c.val) 0
  | .alphaSt => Ref.Sites.store_0
  | .gen 0 => Ref.Sites.barArrive_0 | .gen 1 => Ref.Sites.barArrive_1
  | .gen 2 => Ref.Sites.barArrive_2
  | .pst false c => Ref.Sites.tmemStore.getD c.val 0
  | .pst true c => Ref.Sites.tmemStore.getD (4 + c.val) 0
  | .pwait false h => Ref.Sites.tmemWait.getD h.val 0
  | .pwait true h => Ref.Sites.tmemWait.getD (2 + h.val) 0
  | .pArr false => Ref.Sites.mbarArrive_10 | .pArr true => Ref.Sites.mbarArrive_12
  | .warpBar false => Ref.Sites.warpBar_0 | .warpBar true => Ref.Sites.warpBar_1
  | .el false => Ref.Sites.elect_52 | .el true => Ref.Sites.elect_53
  | .p2Arr false => Ref.Sites.mbarArrive_11 | .p2Arr true => Ref.Sites.mbarArrive_13
  | .lSt => Ref.Sites.store_1 | .barEnd => Ref.Sites.barArrive_3 | .exit => Ref.Sites.exit_0

/-- The sub-step of the instruction the thread is at: `1` at the implicit `tcgen05.wait::ld`
after a load (ASM-TCLD-DATAFLOW). -/
@[expose] def Site.sub : Site → Nat
  | .ldW _ _ => 1
  | _ => 0

/-- Sites of the first tile of an item (up to its second statistics poll). -/
@[expose] def Site.tile0 : Site → Bool
  | .statsW 0 | .statsW 1 | .sW false | .ld false _ | .ldW false _ | .gen 0 | .pst false _
  | .pwait false _ | .pArr false | .warpBar false | .el false | .p2Arr false => true
  | _ => false

/-- Sites of a loop trip. -/
@[expose] def Site.inTrip : Site → Bool
  | .statsW 2 | .sW true | .ld true _ | .ldW true _ | .alphaSt | .gen 1 | .pst true _
  | .pwait true _ | .pArr true | .warpBar true | .el true | .p2Arr true => true
  | _ => false

/-- Sites inside an item. -/
@[expose] def Site.inItem : Site → Bool
  | .setMaxReg | .bar0 | .statsW 3 | .barEnd | .exit => false
  | _ => true

/-- A softmax state. -/
structure D where
  site : Site
  /-- The work item (the number of items done, at the tail). -/
  i : Nat := 0
  /-- The loop trip (`n - 1` after the loop). -/
  t : Nat := 0
  /-- The words of the tile loaded last, by column, as the loads returned them (after the first
  tile's row maximum, the halves it selected). -/
  w : Nat → Value := fun _ => b32 0
  /-- The value of the reference maximum (`%r3597`): the outcome of the `max.f32` tree, which a
  NaN, an infinite or a non-numeric score word may make other than a number. -/
  m : Value := b32 0
  /-- The value of the row sum (`%r3598`). -/
  l : Value := b32 0

/-- The words after the load of columns `32 c … 32 c + 31` with values `vals`. -/
@[expose] def loadW (w : Nat → Value) (c : Nat) (vals : List Value) : Nat → Value :=
  fun j => if j / 32 = c then vals.getD (j % 32) (b32 0) else w j

/-- Column `j`'s half of the pack of columns `2 k, 2 k + 1` (`mov.b64 d, {lo, hi}` then
`mov.b64 {lo, hi}, d`). -/
@[expose] def half (w : Nat → Value) (j : Nat) : Value :=
  if j % 2 = 0 then (splitValue 64 (joinValue (w j) (w (j + 1)))).1
  else (splitValue 64 (joinValue (w (j - 1)) (w j))).2

/-- The score of column `j`: the number its half reads as (`0` if it does not read as one). The
real readings of the computed values hold where the halves read as numbers. -/
abbrev D.s (d : D) (j : Nat) : ℝ := rd32 (half d.w j)

/-! ## The real numbers of a softmax row

The values the softmax code computes, as the exact terms of the ideal arithmetic
(`idealArith`, `approx`, `swExp2`) in code order, so that a segment's computed values are
these terms up to unfolding. With `s` the scores of a tile (by column), `sc` the scale:

* `rmax0 s`: the first tile's row maximum (the three-input `max.f32` tree);
* `mx m s`: a loop tile's row maximum, including the reference maximum `m`;
* `mN`, `alpha`: the lazy rescale. The reference maximum moves to `mx` only when
  `sc · (m - mx) < -8` (`setp.ge.f32 … 0fC1000000`), and then `α = 2 ^ (sc · (m - mx))`,
  else `α = 1`;
* `p0`, `p1`: the probabilities `2 ^ (s j · sc + (0 - sc · m))` of the first tile (with its
  own maximum) and of a loop tile (with `mN`);
* `lsum0`, `lsum1`: the row sums as the `add.rn.f32x2` trees compute them; a loop tile's
  starts from `l · α`.

These are the real-valued facts the Result layer reads: the probabilities stored to Tensor
Memory are `p0`/`p1` as half-precision values, `α` and `l` are stored to the statistics word.
Generated from the PTX (`Tools/value_table.py` walk, one term per register). -/

/-- The scale (`param_8`) as a real. -/
@[expose] def sc (L : Launch) : ℝ := rd32 (scaleV L)

/-- The negated scaled maximum `0 - sc · m` (`mul.f32`, `sub.f32` from `0f00000000`). -/
@[expose] def negM (L : Launch) (m : ℝ) : ℝ := 0 - sc L * m

/-- The first tile's row maximum. -/
@[expose] def rmax0 (s : Nat → ℝ) : ℝ :=
  max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max
                                        (max (max (max (max (max (max (max (max (max (max (max (max
                                                                (max (max (s 0) (s 1)) (s 8)) (s 9))
                                                              (s 16)) (s 17)) (s 24)) (s 25))
                                                      (s 32)) (s 33)) (s 40)) (s 41)) (s 48))
                                            (s 49)) (s 56)) (s 57)) (s 64)) (s 65)) (s 72)) (s 73))
                              (s 80)) (s 81)) (s 88)) (s 89)) (s 96)) (s 97)) (s 104)) (s 105))
              (s 112)) (s 113)) (s 120)) (s 121)) (max (max (max (max (max (max (max (max (max (max
                          (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max
                                                        (max (max (max (max
                                                                (max (max (s 2) (s 3)) (s 10))
                                                                (s 11)) (s 18)) (s 19)) (s 26))
                                                        (s 27)) (s 34)) (s 35)) (s 42)) (s 43))
                                              (s 50)) (s 51)) (s 58)) (s 59)) (s 66)) (s 67))
                                  (s 74)) (s 75)) (s 82)) (s 83)) (s 90)) (s 91)) (s 98)) (s 99))
                  (s 106)) (s 107)) (s 114)) (s 115)) (s 122)) (s 123))) (max (max (max (max (max
              (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max
                                                (max (max (max (max (max (max (max
                                                              (max (max (s 4) (s 5)) (s 12)) (s 13))
                                                            (s 20)) (s 21)) (s 28)) (s 29)) (s 36))
                                                  (s 37)) (s 44)) (s 45)) (s 52)) (s 53)) (s 60))
                                      (s 61)) (s 68)) (s 69)) (s 76)) (s 77)) (s 84)) (s 85))
                        (s 92)) (s 93)) (s 100)) (s 101)) (s 108)) (s 109)) (s 116)) (s 117))
        (s 124)) (s 125))) (max (max (max (max (max (max (max (max (max (max (max (max (max (max (
                                max (max (max (max (max (max (max (max (max (max (max (max (max (max
                                                          (max (max (max (s 6) (s 7)) (s 14))
                                                            (s 15)) (s 22)) (s 23)) (s 30)) (s 31))
                                                  (s 38)) (s 39)) (s 46)) (s 47)) (s 54)) (s 55))
                                      (s 62)) (s 63)) (s 70)) (s 71)) (s 78)) (s 79)) (s 86))
                        (s 87)) (s 94)) (s 95)) (s 102)) (s 103)) (s 110)) (s 111)) (s 118))
        (s 119)) (s 126)) (s 127))

/-- A loop tile's row maximum, with the reference maximum `m`. -/
@[expose] def mx (m : ℝ) (s : Nat → ℝ) : ℝ :=
  max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max
                                        (max (max (max (max (max (max (max (max (max (max (max (max
                                                                (max (max (max m (s 0)) (s 1))
                                                                  (s 8)) (s 9)) (s 16)) (s 17))
                                                          (s 24)) (s 25)) (s 32)) (s 33)) (s 40))
                                                (s 41)) (s 48)) (s 49)) (s 56)) (s 57)) (s 64))
                                    (s 65)) (s 72)) (s 73)) (s 80)) (s 81)) (s 88)) (s 89)) (s 96))
                    (s 97)) (s 104)) (s 105)) (s 112)) (s 113)) (s 120)) (s 121)) (max (max (max (
              max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max
                                              (max (max (max (max (max (max (max (max (max
                                                                (max (max (s 2) (s 3)) (s 10))
                                                                (s 11)) (s 18)) (s 19)) (s 26))
                                                        (s 27)) (s 34)) (s 35)) (s 42)) (s 43))
                                              (s 50)) (s 51)) (s 58)) (s 59)) (s 66)) (s 67))
                                  (s 74)) (s 75)) (s 82)) (s 83)) (s 90)) (s 91)) (s 98)) (s 99))
                  (s 106)) (s 107)) (s 114)) (s 115)) (s 122)) (s 123))) (max (max (max (max (max
              (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max
                                                (max (max (max (max (max (max (max
                                                              (max (max (s 4) (s 5)) (s 12)) (s 13))
                                                            (s 20)) (s 21)) (s 28)) (s 29)) (s 36))
                                                  (s 37)) (s 44)) (s 45)) (s 52)) (s 53)) (s 60))
                                      (s 61)) (s 68)) (s 69)) (s 76)) (s 77)) (s 84)) (s 85))
                        (s 92)) (s 93)) (s 100)) (s 101)) (s 108)) (s 109)) (s 116)) (s 117))
        (s 124)) (s 125))) (max (max (max (max (max (max (max (max (max (max (max (max (max (max (
                                max (max (max (max (max (max (max (max (max (max (max (max (max (max
                                                          (max (max (max (s 6) (s 7)) (s 14))
                                                            (s 15)) (s 22)) (s 23)) (s 30)) (s 31))
                                                  (s 38)) (s 39)) (s 46)) (s 47)) (s 54)) (s 55))
                                      (s 62)) (s 63)) (s 70)) (s 71)) (s 78)) (s 79)) (s 86))
                        (s 87)) (s 94)) (s 95)) (s 102)) (s 103)) (s 110)) (s 111)) (s 118))
        (s 119)) (s 126)) (s 127))

/-! ### The row maxima as computed values

The `max.f32` trees on the loaded words, as the read runs compute them (`ReadRun`, the outcome
`maxE` of each instruction): four chains over the column pairs `2 c, 2 c + 1` (mod 8) joined by a
two- and a three-input maximum. A loop tile's first chain starts from the reference maximum. On
halves that read as numbers they are the real maxima `rmax0`, `mx` (`rmax0V_read`, `mxV_read`). -/

/-- The value `max.f32 d, a, b` writes (`0` where it faults). -/
abbrev mx2 (a b : Value) : Value := okVal (.bits 32 0) (maxE [a, b])

/-- The value `max.f32 d, a, b, c` writes (`0` where it faults). -/
abbrev mx3 (a b c : Value) : Value := okVal (.bits 32 0) (maxE [a, b, c])

/-- Chain `c` of a row maximum on the halves `h`, from its first value, after `k` more column
pairs `8 k' + 2 c, 8 k' + 2 c + 1`. -/
@[expose] def maxChainV (h : Nat → Value) (c : Nat) (first : Value) : Nat → Value
  | 0 => first
  | k + 1 => mx3 (maxChainV h c first k) (h (8 * (k + 1) + 2 * c)) (h (8 * (k + 1) + 2 * c + 1))

/-- The same chain on numbers. -/
@[expose] def maxChainR (s : Nat → ℝ) (c : Nat) (first : ℝ) : Nat → ℝ
  | 0 => first
  | k + 1 => max (max (maxChainR s c first k) (s (8 * (k + 1) + 2 * c)))
      (s (8 * (k + 1) + 2 * c + 1))

/-- The first tile's row maximum as computed from the loaded words `w` (`%r3597` after the first
tile). -/
@[expose] def rmax0V (w : Nat → Value) : Value :=
  mx3 (mx2 (maxChainV (half w) 0 (mx2 (half w 0) (half w 1)) 15)
      (maxChainV (half w) 1 (mx2 (half w 2) (half w 3)) 15))
    (maxChainV (half w) 2 (mx2 (half w 4) (half w 5)) 15)
    (maxChainV (half w) 3 (mx2 (half w 6) (half w 7)) 15)

/-- A loop tile's row maximum as computed from the reference maximum `m` and the loaded words
`w` (`%r2386`). -/
@[expose] def mxV (m : Value) (w : Nat → Value) : Value :=
  mx3 (mx2 (maxChainV (half w) 0 (mx3 m (half w 0) (half w 1)) 15)
      (maxChainV (half w) 1 (mx2 (half w 2) (half w 3)) 15))
    (maxChainV (half w) 2 (mx2 (half w 4) (half w 5)) 15)
    (maxChainV (half w) 3 (mx2 (half w 6) (half w 7)) 15)

theorem rmax0_chains (s : Nat → ℝ) :
    rmax0 s = max (max (max (maxChainR s 0 (max (s 0) (s 1)) 15)
      (maxChainR s 1 (max (s 2) (s 3)) 15)) (maxChainR s 2 (max (s 4) (s 5)) 15))
      (maxChainR s 3 (max (s 6) (s 7)) 15) := by
  simp only [rmax0, maxChainR]

theorem mx_chains (m : ℝ) (s : Nat → ℝ) :
    mx m s = max (max (max (maxChainR s 0 (max (max m (s 0)) (s 1)) 15)
      (maxChainR s 1 (max (s 2) (s 3)) 15)) (maxChainR s 2 (max (s 4) (s 5)) 15))
      (maxChainR s 3 (max (s 6) (s 7)) 15) := by
  simp only [mx, maxChainR]

theorem mx2_read {a b : Value} {x y : ℝ} (ha : valFloat .f32 a = .ok x)
    (hb : valFloat .f32 b = .ok y) : mx2 a b = .float .f32 (max x y) :=
  okVal_of_ok (maxE_fin2 ha hb)

theorem mx3_read {a b c : Value} {x y z : ℝ} (ha : valFloat .f32 a = .ok x)
    (hb : valFloat .f32 b = .ok y) (hc : valFloat .f32 c = .ok z) :
    mx3 a b c = .float .f32 (max (max x y) z) :=
  okVal_of_ok (maxE_fin3 ha hb hc)

/-- A chain on halves that read as numbers is the chain on the numbers. -/
theorem maxChainV_read {h : Nat → Value} {s : Nat → ℝ}
    (hs : ∀ j < 128, valFloat .f32 (h j) = .ok (s j)) {c : Nat} (hc : c < 4) {first : Value}
    {x : ℝ} (hf : first = .float .f32 x) :
    ∀ k ≤ 15, maxChainV h c first k = .float .f32 (maxChainR s c x k)
  | 0, _ => hf
  | k + 1, hk => by
    rw [maxChainV, maxChainR, maxChainV_read hs hc hf k (by omega)]
    exact mx3_read valFloat_float (hs _ (by omega)) (hs _ (by omega))

/-- The scores of halves that read as numbers. -/
theorem half_read {w : Nat → Value} (hw : ∀ j < 128, ∃ x, valFloat .f32 (half w j) = .ok x) :
    ∀ j < 128, valFloat .f32 (half w j) = .ok (rd32 (half w j)) := by
  intro j hj
  obtain ⟨x, hx⟩ := hw j hj
  rw [hx, rd32, hx]
  rfl

/-- **The first tile's computed row maximum** is the real one when every half reads as a
number. -/
theorem rmax0V_read {w : Nat → Value}
    (hw : ∀ j < 128, ∃ x, valFloat .f32 (half w j) = .ok x) :
    rmax0V w = .float .f32 (rmax0 fun j => rd32 (half w j)) := by
  have hs := half_read hw
  have hc : ∀ c < 4, maxChainV (half w) c (mx2 (half w (2 * c)) (half w (2 * c + 1))) 15 =
      .float .f32 (maxChainR (fun j => rd32 (half w j)) c
        (max (rd32 (half w (2 * c))) (rd32 (half w (2 * c + 1)))) 15) := fun c hc =>
    maxChainV_read hs hc (mx2_read (hs _ (by omega)) (hs _ (by omega))) 15 le_rfl
  rw [rmax0V, rmax0_chains, hc 0 (by omega), hc 1 (by omega), hc 2 (by omega),
    hc 3 (by omega), mx2_read valFloat_float valFloat_float,
    mx3_read valFloat_float valFloat_float valFloat_float]

/-- **A loop tile's computed row maximum** is the real one when the reference maximum and every
half read as numbers. -/
theorem mxV_read {m : Value} {x : ℝ} (hm : valFloat .f32 m = .ok x) {w : Nat → Value}
    (hw : ∀ j < 128, ∃ x, valFloat .f32 (half w j) = .ok x) :
    mxV m w = .float .f32 (mx x fun j => rd32 (half w j)) := by
  have hs := half_read hw
  have hc : ∀ c < 4, maxChainV (half w) c (mx2 (half w (2 * c)) (half w (2 * c + 1))) 15 =
      .float .f32 (maxChainR (fun j => rd32 (half w j)) c
        (max (rd32 (half w (2 * c))) (rd32 (half w (2 * c + 1)))) 15) := fun c hc =>
    maxChainV_read hs hc (mx2_read (hs _ (by omega)) (hs _ (by omega))) 15 le_rfl
  have h0 := maxChainV_read hs (c := 0) (by omega)
    (mx3_read hm (hs 0 (by omega)) (hs 1 (by omega))) 15 le_rfl
  rw [mxV, mx_chains, h0, hc 1 (by omega), hc 2 (by omega), hc 3 (by omega),
    mx2_read valFloat_float valFloat_float,
    mx3_read valFloat_float valFloat_float valFloat_float]

/-! ### The computed values of a tile

The values the code computes from the loaded words, as the outcome runs write them (`OutRun`):
each floating instruction's outcome (the ideal value, or the Core rule's where the ideal rule
declines), with a default where it faults. The selections and comparisons read the outcomes of
`setp` (`okPred`). On halves that read as numbers they are the real terms above (the readings
below). -/

/-- The outcome of `add.rn.f32x2` (`0` where it faults). -/
abbrev add2V (a b : Value) : Value := okVal (.bits 64 0) (add2E a b)

/-- The outcome of `cvt.rn.f16x2.f32 d, a, b` (`0` where it faults). -/
abbrev cvtV (a b : Value) : Value := okVal (.bits 32 0) (V5.Domain.cvtPairE a b)

/-- The value of `%r1682` after the first tile's maximum: `selp.f32 r, m, 0f00000000, p` after
`setp.neu.f32 p, m, 0fFF800000`, that is `m` unless the comparison with `-∞` reads it as `-∞`
(then the bits of `+0`). -/
@[expose] def mSel (m : Value) : Value :=
  if okPred (setpE (.unord .ne) false m (.bits 32 (BitVec.ofNat 64 4286578688))) then m
  else .bits 32 (BitVec.ofNat 64 0)

theorem mSel_read {m : Value} {x : ℝ} (hm : valFloat .f32 m = .ok x) : mSel m = m := by
  have hinf : Assumption.readEReal .f32 (.bits 32 (BitVec.ofNat 64 4286578688)) =
      some (.ok ⊥) := by rfl
  have h : setpE (.unord .ne) false m (.bits 32 (BitVec.ofNat 64 4286578688)) = .ok true := by
    simp [setpE, idealSetp, fcmpBase, V5.Domain.readEReal_of_valFloat hm, hinf, Assumption.bindRead,
      Assumption.erealCompare, pure, Except.pure]
  simp [mSel, h, okPred]

/-- The negated scaled maximum `0 - sc · x` (`mul.f32`, then `sub.f32` from `0f00000000`). -/
@[expose] def negMV (L : Launch) (x : Value) : Value :=
  okVal (.bits 32 0) (subE false (.bits 32 (BitVec.ofNat 64 0))
    (okVal (.bits 32 0) (mulE false (scaleV L) x)))

/-- The exponent arguments of a pair of columns `u` (`fma.rn.f32x2` by the scale pair and the
pair of `negMV`). -/
@[expose] def argPairV (L : Launch) (x u : Value) : Value :=
  okVal (.bits 64 0) (fma2E u (joinValue (scaleV L) (scaleV L)) (joinValue (negMV L x) (negMV L x)))

/-- The exponent argument of column `j` of the words `w`, with the maximum `x`. -/
@[expose] def argV (L : Launch) (x : Value) (w : Nat → Value) (j : Nat) : Value :=
  if j % 2 = 0 then (splitValue 64 (argPairV L x (joinValue (w j) (w (j + 1))))).1
  else (splitValue 64 (argPairV L x (joinValue (w (j - 1)) (w j)))).2

/-- The columns whose exponential the software `exp2` computes (the others take
`ex2.approx.ftz.f32`). -/
@[expose] def swCols : List Nat :=
  [38, 39, 40, 41, 48, 49, 50, 51, 58, 59, 60, 61, 70, 71, 72, 73, 80, 81, 82, 83, 90, 91, 92, 93]

/-- The probability of column `j` of the words `w`, with the maximum `x`: the software
`exp2`'s exact `2 ^ x` of the argument's number, or the outcome of `ex2.approx.ftz.f32`. -/
@[expose] def pV (L : Launch) (x : Value) (w : Nat → Value) (j : Nat) : Value :=
  if swCols.contains j then .float .f32 (Assumption.cuteExp2.fn (rd32 (argV L x w j)))
  else okVal (.bits 32 0) (ex2E true (argV L x w j))

/-- The probability of column `j` of the first tile. -/
abbrev p0V (L : Launch) (d : D) (j : Nat) : Value := pV L (mSel d.m) d.w j

/-- The scaled distance of the reference maximum from a loop tile's maximum
(`sub.f32`, `mul.f32` by the scale). -/
@[expose] def gapV (L : Launch) (m : Value) (w : Nat → Value) : Value :=
  okVal (.bits 32 0) (mulE false (scaleV L) (okVal (.bits 32 0) (subE false m (mSel (mxV m w)))))

/-- The lazy rescale keeps the reference maximum: `setp.ge.f32 p, gap, 0fC1000000`. -/
@[expose] def keepV (L : Launch) (m : Value) (w : Nat → Value) : Bool :=
  okPred (setpE (.ord .ge) false (gapV L m w) (.bits 32 (BitVec.ofNat 64 3238002688)))

/-- The reference maximum after a loop tile (`%r177`). -/
@[expose] def mNV (L : Launch) (d : D) : Value := if keepV L d.m d.w then d.m else mxV d.m d.w

/-- The rescale factor of a loop tile (`%r178`): the bits `0f3F800000` of `1` when the maximum
stays, else the outcome of `ex2.approx.ftz.f32` of the gap. -/
@[expose] def alphaV (L : Launch) (d : D) : Value :=
  if keepV L d.m d.w then .bits 32 (BitVec.ofNat 64 1065353216)
  else okVal (.bits 32 0) (ex2E true (gapV L d.m d.w))

/-- The maximum a loop tile's exponents subtract (`%r2391`). -/
@[expose]
def mExpV (L : Launch) (d : D) : Value := if keepV L d.m d.w then d.m else mSel (mxV d.m d.w)

/-- The probability of column `j` of a loop tile. -/
abbrev p1V (L : Launch) (d : D) (j : Nat) : Value := pV L (mExpV L d) d.w j

/-- The first tile's row sum as the `add.rn.f32x2` tree computes it, as a pair of partial sums. -/
@[expose] def sum0PairV (L : Launch) (d : D) : Value :=
    (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V
    (add2V (add2V (add2V (add2V (joinValue (p0V L d 0) (p0V L d 1)) (joinValue (p0V L d 8) (p0V L d
    9))) (joinValue (p0V L d 16) (p0V L d 17))) (joinValue (p0V L d 24) (p0V L d 25))) (joinValue
    (p0V L d 32) (p0V L d 33))) (joinValue (p0V L d 40) (p0V L d 41))) (joinValue (p0V L d 48) (p0V
    L d 49))) (joinValue (p0V L d 56) (p0V L d 57))) (joinValue (p0V L d 64) (p0V L d 65)))
    (joinValue (p0V L d 72) (p0V L d 73))) (joinValue (p0V L d 80) (p0V L d 81))) (joinValue (p0V L
    d 88) (p0V L d 89))) (joinValue (p0V L d 96) (p0V L d 97))) (joinValue (p0V L d 104) (p0V L d
    105))) (joinValue (p0V L d 112) (p0V L d 113))) (joinValue (p0V L d 120) (p0V L d 121))) (add2V
    (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V
    (add2V (joinValue (p0V L d 2) (p0V L d 3)) (joinValue (p0V L d 10) (p0V L d 11))) (joinValue
    (p0V L d 18) (p0V L d 19))) (joinValue (p0V L d 26) (p0V L d 27))) (joinValue (p0V L d 34) (p0V
    L d 35))) (joinValue (p0V L d 42) (p0V L d 43))) (joinValue (p0V L d 50) (p0V L d 51)))
    (joinValue (p0V L d 58) (p0V L d 59))) (joinValue (p0V L d 66) (p0V L d 67))) (joinValue (p0V L
    d 74) (p0V L d 75))) (joinValue (p0V L d 82) (p0V L d 83))) (joinValue (p0V L d 90) (p0V L d
    91))) (joinValue (p0V L d 98) (p0V L d 99))) (joinValue (p0V L d 106) (p0V L d 107))) (joinValue
    (p0V L d 114) (p0V L d 115))) (joinValue (p0V L d 122) (p0V L d 123)))) (add2V (add2V (add2V
    (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V
    (joinValue (p0V L d 4) (p0V L d 5)) (joinValue (p0V L d 12) (p0V L d 13))) (joinValue (p0V L d
    20) (p0V L d 21))) (joinValue (p0V L d 28) (p0V L d 29))) (joinValue (p0V L d 36) (p0V L d 37)))
    (joinValue (p0V L d 44) (p0V L d 45))) (joinValue (p0V L d 52) (p0V L d 53))) (joinValue (p0V L
    d 60) (p0V L d 61))) (joinValue (p0V L d 68) (p0V L d 69))) (joinValue (p0V L d 76) (p0V L d
    77))) (joinValue (p0V L d 84) (p0V L d 85))) (joinValue (p0V L d 92) (p0V L d 93))) (joinValue
    (p0V L d 100) (p0V L d 101))) (joinValue (p0V L d 108) (p0V L d 109))) (joinValue (p0V L d 116)
    (p0V L d 117))) (joinValue (p0V L d 124) (p0V L d 125))) (add2V (add2V (add2V (add2V (add2V
    (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (joinValue (p0V L d 6)
    (p0V L d 7)) (joinValue (p0V L d 14) (p0V L d 15))) (joinValue (p0V L d 22) (p0V L d 23)))
    (joinValue (p0V L d 30) (p0V L d 31))) (joinValue (p0V L d 38) (p0V L d 39))) (joinValue (p0V L
    d 46) (p0V L d 47))) (joinValue (p0V L d 54) (p0V L d 55))) (joinValue (p0V L d 62) (p0V L d
    63))) (joinValue (p0V L d 70) (p0V L d 71))) (joinValue (p0V L d 78) (p0V L d 79))) (joinValue
    (p0V L d 86) (p0V L d 87))) (joinValue (p0V L d 94) (p0V L d 95))) (joinValue (p0V L d 102) (p0V
    L d 103))) (joinValue (p0V L d 110) (p0V L d 111))) (joinValue (p0V L d 118) (p0V L d 119)))
    (joinValue (p0V L d 126) (p0V L d 127)))))

/-- A loop tile's row sum as the `add.rn.f32x2` tree computes it, as a pair of partial sums. -/
@[expose] def sum1PairV (L : Launch) (d : D) : Value :=
    (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V
    (add2V (add2V (add2V (add2V (add2V (joinValue (okVal (.bits 32 0) (mulE false d.l (alphaV L d)))
    (.bits 32 (BitVec.ofNat 64 0))) (joinValue (p1V L d 0) (p1V L d 1))) (joinValue (p1V L d 8) (p1V
    L d 9))) (joinValue (p1V L d 16) (p1V L d 17))) (joinValue (p1V L d 24) (p1V L d 25)))
    (joinValue (p1V L d 32) (p1V L d 33))) (joinValue (p1V L d 40) (p1V L d 41))) (joinValue (p1V L
    d 48) (p1V L d 49))) (joinValue (p1V L d 56) (p1V L d 57))) (joinValue (p1V L d 64) (p1V L d
    65))) (joinValue (p1V L d 72) (p1V L d 73))) (joinValue (p1V L d 80) (p1V L d 81))) (joinValue
    (p1V L d 88) (p1V L d 89))) (joinValue (p1V L d 96) (p1V L d 97))) (joinValue (p1V L d 104) (p1V
    L d 105))) (joinValue (p1V L d 112) (p1V L d 113))) (joinValue (p1V L d 120) (p1V L d 121)))
    (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V
    (add2V (add2V (joinValue (p1V L d 2) (p1V L d 3)) (joinValue (p1V L d 10) (p1V L d 11)))
    (joinValue (p1V L d 18) (p1V L d 19))) (joinValue (p1V L d 26) (p1V L d 27))) (joinValue (p1V L
    d 34) (p1V L d 35))) (joinValue (p1V L d 42) (p1V L d 43))) (joinValue (p1V L d 50) (p1V L d
    51))) (joinValue (p1V L d 58) (p1V L d 59))) (joinValue (p1V L d 66) (p1V L d 67))) (joinValue
    (p1V L d 74) (p1V L d 75))) (joinValue (p1V L d 82) (p1V L d 83))) (joinValue (p1V L d 90) (p1V
    L d 91))) (joinValue (p1V L d 98) (p1V L d 99))) (joinValue (p1V L d 106) (p1V L d 107)))
    (joinValue (p1V L d 114) (p1V L d 115))) (joinValue (p1V L d 122) (p1V L d 123)))) (add2V (add2V
    (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V
    (add2V (joinValue (p1V L d 4) (p1V L d 5)) (joinValue (p1V L d 12) (p1V L d 13))) (joinValue
    (p1V L d 20) (p1V L d 21))) (joinValue (p1V L d 28) (p1V L d 29))) (joinValue (p1V L d 36) (p1V
    L d 37))) (joinValue (p1V L d 44) (p1V L d 45))) (joinValue (p1V L d 52) (p1V L d 53)))
    (joinValue (p1V L d 60) (p1V L d 61))) (joinValue (p1V L d 68) (p1V L d 69))) (joinValue (p1V L
    d 76) (p1V L d 77))) (joinValue (p1V L d 84) (p1V L d 85))) (joinValue (p1V L d 92) (p1V L d
    93))) (joinValue (p1V L d 100) (p1V L d 101))) (joinValue (p1V L d 108) (p1V L d 109)))
    (joinValue (p1V L d 116) (p1V L d 117))) (joinValue (p1V L d 124) (p1V L d 125))) (add2V (add2V
    (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V (add2V
    (joinValue (p1V L d 6) (p1V L d 7)) (joinValue (p1V L d 14) (p1V L d 15))) (joinValue (p1V L d
    22) (p1V L d 23))) (joinValue (p1V L d 30) (p1V L d 31))) (joinValue (p1V L d 38) (p1V L d 39)))
    (joinValue (p1V L d 46) (p1V L d 47))) (joinValue (p1V L d 54) (p1V L d 55))) (joinValue (p1V L
    d 62) (p1V L d 63))) (joinValue (p1V L d 70) (p1V L d 71))) (joinValue (p1V L d 78) (p1V L d
    79))) (joinValue (p1V L d 86) (p1V L d 87))) (joinValue (p1V L d 94) (p1V L d 95))) (joinValue
    (p1V L d 102) (p1V L d 103))) (joinValue (p1V L d 110) (p1V L d 111))) (joinValue (p1V L d 118)
    (p1V L d 119))) (joinValue (p1V L d 126) (p1V L d 127)))))

/-- The first tile's row sum (`add.f32` of the two partial sums). -/
@[expose] def lsum0V (L : Launch) (d : D) : Value :=
  okVal (.bits 32 0) (floatE (addI false)
    [(splitValue 64 (sum0PairV L d)).1, (splitValue 64 (sum0PairV L d)).2])

/-- The row sum after a loop tile. -/
@[expose] def lsum1V (L : Launch) (d : D) : Value :=
  okVal (.bits 32 0) (floatE (addI false)
    [(splitValue 64 (sum1PairV L d)).1, (splitValue 64 (sum1PairV L d)).2])

/-- An outcome of `add.f32` (`0` where it faults) has four bytes. -/
theorem okVal_add_bytes (fz : Bool) (vs : List Value) :
    (okVal (.bits 32 0) (floatE (addI fz) vs)).bytes = 4 := by
  cases h : floatE (addI fz) vs with
  | ok v => exact floatE_add_four fz vs v h
  | error e => rfl

theorem lsum0V_bytes (L : Launch) (d : D) : (lsum0V L d).bytes = 4 := okVal_add_bytes _ _

theorem lsum1V_bytes (L : Launch) (d : D) : (lsum1V L d).bytes = 4 := okVal_add_bytes _ _

/-- The real reading of the reference maximum. -/
abbrev D.mR (d : D) : ℝ := rd32 d.m

/-- The real reading of the row sum. -/
abbrev D.lR (d : D) : ℝ := rd32 d.l

/-- The scaled distance of the reference maximum from a loop tile's maximum. -/
@[expose] def gap (L : Launch) (d : D) : ℝ := sc L * (d.mR - mx d.mR d.s)

/-- The reference maximum after a loop tile. -/
@[expose] def mN (L : Launch) (d : D) : ℝ := if gap L d ≥ -8 then d.mR else mx d.mR d.s

/-- The rescale factor of a loop tile. -/
@[expose] def alpha (L : Launch) (d : D) : ℝ := if gap L d ≥ -8 then 1 else Real.rpow 2 (gap L d)

/-- The probability of column `j` of the first tile. -/
@[expose] def p0 (L : Launch) (d : D) (j : Nat) : ℝ := Real.rpow 2 (d.s j * sc L + negM L d.mR)

/-- The probability of column `j` of a loop tile. -/
@[expose] def p1 (L : Launch) (d : D) (j : Nat) : ℝ := Real.rpow 2 (d.s j * sc L + negM L (mN L d))

/-- The first tile's row sum. -/
@[expose] def lsum0 (L : Launch) (d : D) : ℝ :=
  ((((((((((((((((((p0 L d 0) + (p0 L d 8)) + (p0 L d 16)) + (p0 L d 24)) + (p0 L d 32)) +
                            (p0 L d 40)) + (p0 L d 48)) + (p0 L d 56)) + (p0 L d 64)) + (p0 L d 72))
                  + (p0 L d 80)) + (p0 L d 88)) + (p0 L d 96)) + (p0 L d 104)) + (p0 L d 112)) +
        (p0 L d 120)) + ((((((((((((((((p0 L d 2) + (p0 L d 10)) + (p0 L d 18)) + (p0 L d 26)) +
                              (p0 L d 34)) + (p0 L d 42)) + (p0 L d 50)) + (p0 L d 58)) +
                      (p0 L d 66)) + (p0 L d 74)) + (p0 L d 82)) + (p0 L d 90)) + (p0 L d 98)) +
            (p0 L d 106)) + (p0 L d 114)) + (p0 L d 122))) + (((((((((((((
                              ((((p0 L d 4) + (p0 L d 12)) + (p0 L d 20)) + (p0 L d 28)) +
                              (p0 L d 36)) + (p0 L d 44)) + (p0 L d 52)) + (p0 L d 60)) +
                      (p0 L d 68)) + (p0 L d 76)) + (p0 L d 84)) + (p0 L d 92)) + (p0 L d 100)) +
            (p0 L d 108)) + (p0 L d 116)) + (p0 L d 124)) + ((((((((((((
                              ((((p0 L d 6) + (p0 L d 14)) + (p0 L d 22)) + (p0 L d 30)) +
                              (p0 L d 38)) + (p0 L d 46)) + (p0 L d 54)) + (p0 L d 62)) +
                      (p0 L d 70)) + (p0 L d 78)) + (p0 L d 86)) + (p0 L d 94)) + (p0 L d 102)) +
            (p0 L d 110)) + (p0 L d 118)) + (p0 L d 126)))) + ((((((((((((((
                              ((((p0 L d 1) + (p0 L d 9)) + (p0 L d 17)) + (p0 L d 25)) +
                              (p0 L d 33)) + (p0 L d 41)) + (p0 L d 49)) + (p0 L d 57)) +
                      (p0 L d 65)) + (p0 L d 73)) + (p0 L d 81)) + (p0 L d 89)) + (p0 L d 97)) +
            (p0 L d 105)) + (p0 L d 113)) + (p0 L d 121)) + ((((((((((((
                              ((((p0 L d 3) + (p0 L d 11)) + (p0 L d 19)) + (p0 L d 27)) +
                              (p0 L d 35)) + (p0 L d 43)) + (p0 L d 51)) + (p0 L d 59)) +
                      (p0 L d 67)) + (p0 L d 75)) + (p0 L d 83)) + (p0 L d 91)) + (p0 L d 99)) +
            (p0 L d 107)) + (p0 L d 115)) + (p0 L d 123))) + (((((((((((((
                              ((((p0 L d 5) + (p0 L d 13)) + (p0 L d 21)) + (p0 L d 29)) +
                              (p0 L d 37)) + (p0 L d 45)) + (p0 L d 53)) + (p0 L d 61)) +
                      (p0 L d 69)) + (p0 L d 77)) + (p0 L d 85)) + (p0 L d 93)) + (p0 L d 101)) +
            (p0 L d 109)) + (p0 L d 117)) + (p0 L d 125)) + ((((((((((((
                              ((((p0 L d 7) + (p0 L d 15)) + (p0 L d 23)) + (p0 L d 31)) +
                              (p0 L d 39)) + (p0 L d 47)) + (p0 L d 55)) + (p0 L d 63)) +
                      (p0 L d 71)) + (p0 L d 79)) + (p0 L d 87)) + (p0 L d 95)) + (p0 L d 103)) +
            (p0 L d 111)) + (p0 L d 119)) + (p0 L d 127))))

/-- The row sum after a loop tile. -/
@[expose] def lsum1 (L : Launch) (d : D) : ℝ :=
  (((((((((((((((((((d.lR * alpha L d) + (p1 L d 0)) + (p1 L d 8)) + (p1 L d 16)) + (p1 L d 24)) +
                              (p1 L d 32)) + (p1 L d 40)) + (p1 L d 48)) + (p1 L d 56)) +
                      (p1 L d 64)) + (p1 L d 72)) + (p1 L d 80)) + (p1 L d 88)) + (p1 L d 96)) +
            (p1 L d 104)) + (p1 L d 112)) + (p1 L d 120)) + ((((((((((((
                              ((((p1 L d 2) + (p1 L d 10)) + (p1 L d 18)) + (p1 L d 26)) +
                              (p1 L d 34)) + (p1 L d 42)) + (p1 L d 50)) + (p1 L d 58)) +
                      (p1 L d 66)) + (p1 L d 74)) + (p1 L d 82)) + (p1 L d 90)) + (p1 L d 98)) +
            (p1 L d 106)) + (p1 L d 114)) + (p1 L d 122))) + (((((((((((((
                              ((((p1 L d 4) + (p1 L d 12)) + (p1 L d 20)) + (p1 L d 28)) +
                              (p1 L d 36)) + (p1 L d 44)) + (p1 L d 52)) + (p1 L d 60)) +
                      (p1 L d 68)) + (p1 L d 76)) + (p1 L d 84)) + (p1 L d 92)) + (p1 L d 100)) +
            (p1 L d 108)) + (p1 L d 116)) + (p1 L d 124)) + ((((((((((((
                              ((((p1 L d 6) + (p1 L d 14)) + (p1 L d 22)) + (p1 L d 30)) +
                              (p1 L d 38)) + (p1 L d 46)) + (p1 L d 54)) + (p1 L d 62)) +
                      (p1 L d 70)) + (p1 L d 78)) + (p1 L d 86)) + (p1 L d 94)) + (p1 L d 102)) +
            (p1 L d 110)) + (p1 L d 118)) + (p1 L d 126)))) + ((((((((((((((
                              ((((0 + (p1 L d 1)) + (p1 L d 9)) + (p1 L d 17)) + (p1 L d 25)) +
                              (p1 L d 33)) + (p1 L d 41)) + (p1 L d 49)) + (p1 L d 57)) +
                      (p1 L d 65)) + (p1 L d 73)) + (p1 L d 81)) + (p1 L d 89)) + (p1 L d 97)) +
            (p1 L d 105)) + (p1 L d 113)) + (p1 L d 121)) + ((((((((((((
                              ((((p1 L d 3) + (p1 L d 11)) + (p1 L d 19)) + (p1 L d 27)) +
                              (p1 L d 35)) + (p1 L d 43)) + (p1 L d 51)) + (p1 L d 59)) +
                      (p1 L d 67)) + (p1 L d 75)) + (p1 L d 83)) + (p1 L d 91)) + (p1 L d 99)) +
            (p1 L d 107)) + (p1 L d 115)) + (p1 L d 123))) + (((((((((((((
                              ((((p1 L d 5) + (p1 L d 13)) + (p1 L d 21)) + (p1 L d 29)) +
                              (p1 L d 37)) + (p1 L d 45)) + (p1 L d 53)) + (p1 L d 61)) +
                      (p1 L d 69)) + (p1 L d 77)) + (p1 L d 85)) + (p1 L d 93)) + (p1 L d 101)) +
            (p1 L d 109)) + (p1 L d 117)) + (p1 L d 125)) + ((((((((((((
                              ((((p1 L d 7) + (p1 L d 15)) + (p1 L d 23)) + (p1 L d 31)) +
                              (p1 L d 39)) + (p1 L d 47)) + (p1 L d 55)) + (p1 L d 63)) +
                      (p1 L d 71)) + (p1 L d 79)) + (p1 L d 87)) + (p1 L d 95)) + (p1 L d 103)) +
            (p1 L d 111)) + (p1 L d 119)) + (p1 L d 127))))

/-! ## The outcome runs of the softmax arithmetic

The floating code of a tile, as pieces (`Piece`): runs of instructions on any values
(`OutRun`'s items, generated from the PTX) and the instances of the software `exp2` template
(`Assumptions.swExp2`, with the registers of their slots). A list of pieces takes facts by a
value function `V` to facts by `chainV V ps`, under `chainCond V ps` (the condition of each
piece on the values before it: no instruction faults, the software `exp2`'s inputs read as
numbers); otherwise the thread is dead (`ArithBase`). The conditions of the machine's
transitions (`SoftmaxReads`) are these conditions on the table of the state. -/

/-! ### The software `exp2` instances -/

/-- The software `exp2` instance at `2121`. -/
@[expose] def m2121 : Assumption.SegMatch Assumption.CuteSlot where
  shape := Assumption.cuteExp2Define
  reg :=
    [(.y1, 1021), (.o1, 5479), (.xe1, 5478), (.fe1, 5477), (.xr1, 5476), (.y0, 1018), (.o0, 5475),
     (.xe0, 5474), (.fe0, 5473), (.xr0, 5472), (.q1, 1023), (.q0, 1020), (.p3, 4256), (.c0, 4255),
     (.k0, 1836), (.p2, 4254), (.c1, 4253), (.k1, 1835), (.p1, 4252), (.c3, 4251), (.k3, 1834),
     (.c2, 4250), (.k2, 1833), (.f, 4249), (.s, 4248), (.ri1, 1022), (.ri0, 1019), (.r, 4247),
     (.cM, 4246), (.kM, 1832), (.a, 4245), (.m1, 1831), (.x1, 1725), (.m0, 1830), (.x0, 1724)]
  stop := 2152

/-- The software `exp2` instance at `2152`. -/
@[expose] def m2152 : Assumption.SegMatch Assumption.CuteSlot where
  shape := Assumption.cuteExp2Reuse
  reg :=
    [(.y1, 1027), (.o1, 5487), (.xe1, 5486), (.fe1, 5485), (.xr1, 5484), (.y0, 1024), (.o0, 5483),
     (.xe0, 5482), (.fe0, 5481), (.xr0, 5480), (.q1, 1029), (.q0, 1026), (.p3, 4263), (.c0, 4255),
     (.p2, 4262), (.c1, 4253), (.p1, 4261), (.c2, 4250), (.c3, 4251), (.f, 4260), (.s, 4259),
     (.ri1, 1028), (.ri0, 1025), (.r, 4258), (.cM, 4246), (.a, 4257), (.m1, 1838), (.x1, 1727),
     (.m0, 1837), (.x0, 1726)]
  stop := 2173

/-- The software `exp2` instance at `2179`. -/
@[expose] def m2179 : Assumption.SegMatch Assumption.CuteSlot where
  shape := Assumption.cuteExp2Reuse
  reg :=
    [(.y1, 1033), (.o1, 5495), (.xe1, 5494), (.fe1, 5493), (.xr1, 5492), (.y0, 1030), (.o0, 5491),
     (.xe0, 5490), (.fe0, 5489), (.xr0, 5488), (.q1, 1035), (.q0, 1032), (.p3, 4270), (.c0, 4255),
     (.p2, 4269), (.c1, 4253), (.p1, 4268), (.c2, 4250), (.c3, 4251), (.f, 4267), (.s, 4266),
     (.ri1, 1034), (.ri0, 1031), (.r, 4265), (.cM, 4246), (.a, 4264), (.m1, 1840), (.x1, 1735),
     (.m0, 1839), (.x0, 1734)]
  stop := 2200

/-- The software `exp2` instance at `2200`. -/
@[expose] def m2200 : Assumption.SegMatch Assumption.CuteSlot where
  shape := Assumption.cuteExp2Reuse
  reg :=
    [(.y1, 1039), (.o1, 5503), (.xe1, 5502), (.fe1, 5501), (.xr1, 5500), (.y0, 1036), (.o0, 5499),
     (.xe0, 5498), (.fe0, 5497), (.xr0, 5496), (.q1, 1041), (.q0, 1038), (.p3, 4277), (.c0, 4255),
     (.p2, 4276), (.c1, 4253), (.p1, 4275), (.c2, 4250), (.c3, 4251), (.f, 4274), (.s, 4273),
     (.ri1, 1040), (.ri0, 1037), (.r, 4272), (.cM, 4246), (.a, 4271), (.m1, 1842), (.x1, 1737),
     (.m0, 1841), (.x0, 1736)]
  stop := 2221

/-- The software `exp2` instance at `2227`. -/
@[expose] def m2227 : Assumption.SegMatch Assumption.CuteSlot where
  shape := Assumption.cuteExp2Reuse
  reg :=
    [(.y1, 1045), (.o1, 5511), (.xe1, 5510), (.fe1, 5509), (.xr1, 5508), (.y0, 1042), (.o0, 5507),
     (.xe0, 5506), (.fe0, 5505), (.xr0, 5504), (.q1, 1047), (.q0, 1044), (.p3, 4284), (.c0, 4255),
     (.p2, 4283), (.c1, 4253), (.p1, 4282), (.c2, 4250), (.c3, 4251), (.f, 4281), (.s, 4280),
     (.ri1, 1046), (.ri0, 1043), (.r, 4279), (.cM, 4246), (.a, 4278), (.m1, 1844), (.x1, 1745),
     (.m0, 1843), (.x0, 1744)]
  stop := 2248

/-- The software `exp2` instance at `2248`. -/
@[expose] def m2248 : Assumption.SegMatch Assumption.CuteSlot where
  shape := Assumption.cuteExp2Reuse
  reg :=
    [(.y1, 1051), (.o1, 5519), (.xe1, 5518), (.fe1, 5517), (.xr1, 5516), (.y0, 1048), (.o0, 5515),
     (.xe0, 5514), (.fe0, 5513), (.xr0, 5512), (.q1, 1053), (.q0, 1050), (.p3, 4291), (.c0, 4255),
     (.p2, 4290), (.c1, 4253), (.p1, 4289), (.c2, 4250), (.c3, 4251), (.f, 4288), (.s, 4287),
     (.ri1, 1052), (.ri0, 1049), (.r, 4286), (.cM, 4246), (.a, 4285), (.m1, 1846), (.x1, 1747),
     (.m0, 1845), (.x0, 1746)]
  stop := 2269

/-- The software `exp2` instance at `2301`. -/
@[expose] def m2301 : Assumption.SegMatch Assumption.CuteSlot where
  shape := Assumption.cuteExp2Reuse
  reg :=
    [(.y1, 1057), (.o1, 5527), (.xe1, 5526), (.fe1, 5525), (.xr1, 5524), (.y0, 1054), (.o0, 5523),
     (.xe0, 5522), (.fe0, 5521), (.xr0, 5520), (.q1, 1059), (.q0, 1056), (.p3, 4306), (.c0, 4255),
     (.p2, 4305), (.c1, 4253), (.p1, 4304), (.c2, 4250), (.c3, 4251), (.f, 4303), (.s, 4302),
     (.ri1, 1058), (.ri0, 1055), (.r, 4301), (.cM, 4246), (.a, 4300), (.m1, 1864), (.x1, 1757),
     (.m0, 1863), (.x0, 1756)]
  stop := 2322

/-- The software `exp2` instance at `2322`. -/
@[expose] def m2322 : Assumption.SegMatch Assumption.CuteSlot where
  shape := Assumption.cuteExp2Reuse
  reg :=
    [(.y1, 1063), (.o1, 5535), (.xe1, 5534), (.fe1, 5533), (.xr1, 5532), (.y0, 1060), (.o0, 5531),
     (.xe0, 5530), (.fe0, 5529), (.xr0, 5528), (.q1, 1065), (.q0, 1062), (.p3, 4313), (.c0, 4255),
     (.p2, 4312), (.c1, 4253), (.p1, 4311), (.c2, 4250), (.c3, 4251), (.f, 4310), (.s, 4309),
     (.ri1, 1064), (.ri0, 1061), (.r, 4308), (.cM, 4246), (.a, 4307), (.m1, 1866), (.x1, 1759),
     (.m0, 1865), (.x0, 1758)]
  stop := 2343

/-- The software `exp2` instance at `2349`. -/
@[expose] def m2349 : Assumption.SegMatch Assumption.CuteSlot where
  shape := Assumption.cuteExp2Reuse
  reg :=
    [(.y1, 1069), (.o1, 5543), (.xe1, 5542), (.fe1, 5541), (.xr1, 5540), (.y0, 1066), (.o0, 5539),
     (.xe0, 5538), (.fe0, 5537), (.xr0, 5536), (.q1, 1071), (.q0, 1068), (.p3, 4320), (.c0, 4255),
     (.p2, 4319), (.c1, 4253), (.p1, 4318), (.c2, 4250), (.c3, 4251), (.f, 4317), (.s, 4316),
     (.ri1, 1070), (.ri0, 1067), (.r, 4315), (.cM, 4246), (.a, 4314), (.m1, 1868), (.x1, 1767),
     (.m0, 1867), (.x0, 1766)]
  stop := 2370

/-- The software `exp2` instance at `2370`. -/
@[expose] def m2370 : Assumption.SegMatch Assumption.CuteSlot where
  shape := Assumption.cuteExp2Reuse
  reg :=
    [(.y1, 1075), (.o1, 5551), (.xe1, 5550), (.fe1, 5549), (.xr1, 5548), (.y0, 1072), (.o0, 5547),
     (.xe0, 5546), (.fe0, 5545), (.xr0, 5544), (.q1, 1077), (.q0, 1074), (.p3, 4327), (.c0, 4255),
     (.p2, 4326), (.c1, 4253), (.p1, 4325), (.c2, 4250), (.c3, 4251), (.f, 4324), (.s, 4323),
     (.ri1, 1076), (.ri0, 1073), (.r, 4322), (.cM, 4246), (.a, 4321), (.m1, 1870), (.x1, 1769),
     (.m0, 1869), (.x0, 1768)]
  stop := 2391

/-- The software `exp2` instance at `2397`. -/
@[expose] def m2397 : Assumption.SegMatch Assumption.CuteSlot where
  shape := Assumption.cuteExp2Reuse
  reg :=
    [(.y1, 1081), (.o1, 5559), (.xe1, 5558), (.fe1, 5557), (.xr1, 5556), (.y0, 1078), (.o0, 5555),
     (.xe0, 5554), (.fe0, 5553), (.xr0, 5552), (.q1, 1083), (.q0, 1080), (.p3, 4334), (.c0, 4255),
     (.p2, 4333), (.c1, 4253), (.p1, 4332), (.c2, 4250), (.c3, 4251), (.f, 4331), (.s, 4330),
     (.ri1, 1082), (.ri0, 1079), (.r, 4329), (.cM, 4246), (.a, 4328), (.m1, 1872), (.x1, 1777),
     (.m0, 1871), (.x0, 1776)]
  stop := 2418

/-- The software `exp2` instance at `2418`. -/
@[expose] def m2418 : Assumption.SegMatch Assumption.CuteSlot where
  shape := Assumption.cuteExp2Reuse
  reg :=
    [(.y1, 1087), (.o1, 5567), (.xe1, 5566), (.fe1, 5565), (.xr1, 5564), (.y0, 1084), (.o0, 5563),
     (.xe0, 5562), (.fe0, 5561), (.xr0, 5560), (.q1, 1089), (.q0, 1086), (.p3, 4341), (.c0, 4255),
     (.p2, 4340), (.c1, 4253), (.p1, 4339), (.c2, 4250), (.c3, 4251), (.f, 4338), (.s, 4337),
     (.ri1, 1088), (.ri0, 1085), (.r, 4336), (.cM, 4246), (.a, 4335), (.m1, 1874), (.x1, 1779),
     (.m0, 1873), (.x0, 1778)]
  stop := 2439

/-- The software `exp2` instance at `3136`. -/
@[expose] def m3136 : Assumption.SegMatch Assumption.CuteSlot where
  shape := Assumption.cuteExp2Define
  reg :=
    [(.y1, 1984), (.o1, 5577), (.xe1, 5576), (.fe1, 5575), (.xr1, 5574), (.y0, 1981), (.o0, 5573),
     (.xe0, 5572), (.fe0, 5571), (.xr0, 5570), (.q1, 1986), (.q0, 1983), (.p3, 4574), (.c0, 4573),
     (.k0, 2549), (.p2, 4572), (.c1, 4571), (.k1, 2548), (.p1, 4570), (.c3, 4569), (.k3, 2547),
     (.c2, 4568), (.k2, 2546), (.f, 4567), (.s, 4566), (.ri1, 1985), (.ri0, 1982), (.r, 4565),
     (.cM, 4564), (.kM, 2545), (.a, 4563), (.m1, 2544), (.x1, 2438), (.m0, 2543), (.x0, 2437)]
  stop := 3167

/-- The software `exp2` instance at `3167`. -/
@[expose] def m3167 : Assumption.SegMatch Assumption.CuteSlot where
  shape := Assumption.cuteExp2Reuse
  reg :=
    [(.y1, 1990), (.o1, 5585), (.xe1, 5584), (.fe1, 5583), (.xr1, 5582), (.y0, 1987), (.o0, 5581),
     (.xe0, 5580), (.fe0, 5579), (.xr0, 5578), (.q1, 1992), (.q0, 1989), (.p3, 4581), (.c0, 4573),
     (.p2, 4580), (.c1, 4571), (.p1, 4579), (.c2, 4568), (.c3, 4569), (.f, 4578), (.s, 4577),
     (.ri1, 1991), (.ri0, 1988), (.r, 4576), (.cM, 4564), (.a, 4575), (.m1, 2551), (.x1, 2440),
     (.m0, 2550), (.x0, 2439)]
  stop := 3188

/-- The software `exp2` instance at `3194`. -/
@[expose] def m3194 : Assumption.SegMatch Assumption.CuteSlot where
  shape := Assumption.cuteExp2Reuse
  reg :=
    [(.y1, 1996), (.o1, 5593), (.xe1, 5592), (.fe1, 5591), (.xr1, 5590), (.y0, 1993), (.o0, 5589),
     (.xe0, 5588), (.fe0, 5587), (.xr0, 5586), (.q1, 1998), (.q0, 1995), (.p3, 4588), (.c0, 4573),
     (.p2, 4587), (.c1, 4571), (.p1, 4586), (.c2, 4568), (.c3, 4569), (.f, 4585), (.s, 4584),
     (.ri1, 1997), (.ri0, 1994), (.r, 4583), (.cM, 4564), (.a, 4582), (.m1, 2553), (.x1, 2448),
     (.m0, 2552), (.x0, 2447)]
  stop := 3215

/-- The software `exp2` instance at `3215`. -/
@[expose] def m3215 : Assumption.SegMatch Assumption.CuteSlot where
  shape := Assumption.cuteExp2Reuse
  reg :=
    [(.y1, 2002), (.o1, 5601), (.xe1, 5600), (.fe1, 5599), (.xr1, 5598), (.y0, 1999), (.o0, 5597),
     (.xe0, 5596), (.fe0, 5595), (.xr0, 5594), (.q1, 2004), (.q0, 2001), (.p3, 4595), (.c0, 4573),
     (.p2, 4594), (.c1, 4571), (.p1, 4593), (.c2, 4568), (.c3, 4569), (.f, 4592), (.s, 4591),
     (.ri1, 2003), (.ri0, 2000), (.r, 4590), (.cM, 4564), (.a, 4589), (.m1, 2555), (.x1, 2450),
     (.m0, 2554), (.x0, 2449)]
  stop := 3236

/-- The software `exp2` instance at `3242`. -/
@[expose] def m3242 : Assumption.SegMatch Assumption.CuteSlot where
  shape := Assumption.cuteExp2Reuse
  reg :=
    [(.y1, 2008), (.o1, 5609), (.xe1, 5608), (.fe1, 5607), (.xr1, 5606), (.y0, 2005), (.o0, 5605),
     (.xe0, 5604), (.fe0, 5603), (.xr0, 5602), (.q1, 2010), (.q0, 2007), (.p3, 4602), (.c0, 4573),
     (.p2, 4601), (.c1, 4571), (.p1, 4600), (.c2, 4568), (.c3, 4569), (.f, 4599), (.s, 4598),
     (.ri1, 2009), (.ri0, 2006), (.r, 4597), (.cM, 4564), (.a, 4596), (.m1, 2557), (.x1, 2458),
     (.m0, 2556), (.x0, 2457)]
  stop := 3263

/-- The software `exp2` instance at `3263`. -/
@[expose] def m3263 : Assumption.SegMatch Assumption.CuteSlot where
  shape := Assumption.cuteExp2Reuse
  reg :=
    [(.y1, 2014), (.o1, 5617), (.xe1, 5616), (.fe1, 5615), (.xr1, 5614), (.y0, 2011), (.o0, 5613),
     (.xe0, 5612), (.fe0, 5611), (.xr0, 5610), (.q1, 2016), (.q0, 2013), (.p3, 4609), (.c0, 4573),
     (.p2, 4608), (.c1, 4571), (.p1, 4607), (.c2, 4568), (.c3, 4569), (.f, 4606), (.s, 4605),
     (.ri1, 2015), (.ri0, 2012), (.r, 4604), (.cM, 4564), (.a, 4603), (.m1, 2559), (.x1, 2460),
     (.m0, 2558), (.x0, 2459)]
  stop := 3284

/-- The software `exp2` instance at `3316`. -/
@[expose] def m3316 : Assumption.SegMatch Assumption.CuteSlot where
  shape := Assumption.cuteExp2Reuse
  reg :=
    [(.y1, 2020), (.o1, 5625), (.xe1, 5624), (.fe1, 5623), (.xr1, 5622), (.y0, 2017), (.o0, 5621),
     (.xe0, 5620), (.fe0, 5619), (.xr0, 5618), (.q1, 2022), (.q0, 2019), (.p3, 4624), (.c0, 4573),
     (.p2, 4623), (.c1, 4571), (.p1, 4622), (.c2, 4568), (.c3, 4569), (.f, 4621), (.s, 4620),
     (.ri1, 2021), (.ri0, 2018), (.r, 4619), (.cM, 4564), (.a, 4618), (.m1, 2577), (.x1, 2470),
     (.m0, 2576), (.x0, 2469)]
  stop := 3337

/-- The software `exp2` instance at `3337`. -/
@[expose] def m3337 : Assumption.SegMatch Assumption.CuteSlot where
  shape := Assumption.cuteExp2Reuse
  reg :=
    [(.y1, 2026), (.o1, 5633), (.xe1, 5632), (.fe1, 5631), (.xr1, 5630), (.y0, 2023), (.o0, 5629),
     (.xe0, 5628), (.fe0, 5627), (.xr0, 5626), (.q1, 2028), (.q0, 2025), (.p3, 4631), (.c0, 4573),
     (.p2, 4630), (.c1, 4571), (.p1, 4629), (.c2, 4568), (.c3, 4569), (.f, 4628), (.s, 4627),
     (.ri1, 2027), (.ri0, 2024), (.r, 4626), (.cM, 4564), (.a, 4625), (.m1, 2579), (.x1, 2472),
     (.m0, 2578), (.x0, 2471)]
  stop := 3358

/-- The software `exp2` instance at `3364`. -/
@[expose] def m3364 : Assumption.SegMatch Assumption.CuteSlot where
  shape := Assumption.cuteExp2Reuse
  reg :=
    [(.y1, 2032), (.o1, 5641), (.xe1, 5640), (.fe1, 5639), (.xr1, 5638), (.y0, 2029), (.o0, 5637),
     (.xe0, 5636), (.fe0, 5635), (.xr0, 5634), (.q1, 2034), (.q0, 2031), (.p3, 4638), (.c0, 4573),
     (.p2, 4637), (.c1, 4571), (.p1, 4636), (.c2, 4568), (.c3, 4569), (.f, 4635), (.s, 4634),
     (.ri1, 2033), (.ri0, 2030), (.r, 4633), (.cM, 4564), (.a, 4632), (.m1, 2581), (.x1, 2480),
     (.m0, 2580), (.x0, 2479)]
  stop := 3385

/-- The software `exp2` instance at `3385`. -/
@[expose] def m3385 : Assumption.SegMatch Assumption.CuteSlot where
  shape := Assumption.cuteExp2Reuse
  reg :=
    [(.y1, 2038), (.o1, 5649), (.xe1, 5648), (.fe1, 5647), (.xr1, 5646), (.y0, 2035), (.o0, 5645),
     (.xe0, 5644), (.fe0, 5643), (.xr0, 5642), (.q1, 2040), (.q0, 2037), (.p3, 4645), (.c0, 4573),
     (.p2, 4644), (.c1, 4571), (.p1, 4643), (.c2, 4568), (.c3, 4569), (.f, 4642), (.s, 4641),
     (.ri1, 2039), (.ri0, 2036), (.r, 4640), (.cM, 4564), (.a, 4639), (.m1, 2583), (.x1, 2482),
     (.m0, 2582), (.x0, 2481)]
  stop := 3406

/-- The software `exp2` instance at `3412`. -/
@[expose] def m3412 : Assumption.SegMatch Assumption.CuteSlot where
  shape := Assumption.cuteExp2Reuse
  reg :=
    [(.y1, 2044), (.o1, 5657), (.xe1, 5656), (.fe1, 5655), (.xr1, 5654), (.y0, 2041), (.o0, 5653),
     (.xe0, 5652), (.fe0, 5651), (.xr0, 5650), (.q1, 2046), (.q0, 2043), (.p3, 4652), (.c0, 4573),
     (.p2, 4651), (.c1, 4571), (.p1, 4650), (.c2, 4568), (.c3, 4569), (.f, 4649), (.s, 4648),
     (.ri1, 2045), (.ri0, 2042), (.r, 4647), (.cM, 4564), (.a, 4646), (.m1, 2585), (.x1, 2490),
     (.m0, 2584), (.x0, 2489)]
  stop := 3433

/-- The software `exp2` instance at `3433`. -/
@[expose] def m3433 : Assumption.SegMatch Assumption.CuteSlot where
  shape := Assumption.cuteExp2Reuse
  reg :=
    [(.y1, 2050), (.o1, 5665), (.xe1, 5664), (.fe1, 5663), (.xr1, 5662), (.y0, 2047), (.o0, 5661),
     (.xe0, 5660), (.fe0, 5659), (.xr0, 5658), (.q1, 2052), (.q0, 2049), (.p3, 4659), (.c0, 4573),
     (.p2, 4658), (.c1, 4571), (.p1, 4657), (.c2, 4568), (.c3, 4569), (.f, 4656), (.s, 4655),
     (.ri1, 2051), (.ri0, 2048), (.r, 4654), (.cM, 4564), (.a, 4653), (.m1, 2587), (.x1, 2492),
     (.m0, 2586), (.x0, 2491)]
  stop := 3454

/-! ### Pieces -/

/-- A piece of an arithmetic segment: a run of items, or an instance of the software `exp2`. -/
inductive Piece where
  | run (items : List OItem)
  | sw (m : Assumption.SegMatch Assumption.CuteSlot)

/-- The values after a piece. -/
@[expose] def Piece.apply (V : Nat → Value) : Piece → Nat → Value
  | .run items => oFinal V items
  | .sw m => valueEx V (segVals m Assumption.cuteExp2.fn .y0 .y1 (rd32 (V (segReg m .x0)))
      (rd32 (V (segReg m .x1))))

/-- The condition of a piece: the run's, or the instance's inputs read as numbers. -/
@[expose] def Piece.cond (V : Nat → Value) : Piece → Prop
  | .run items => oCond V items
  | .sw m => (∃ x, valFloat .f32 (V (segReg m .x0)) = .ok x) ∧
      ∃ y, valFloat .f32 (V (segReg m .x1)) = .ok y

/-- The local steps of a piece. -/
@[expose] def Piece.len : Piece → Nat
  | .run items => items.length
  | .sw _ => 1

/-- The `pc` after a piece from `pc`. -/
@[expose] def Piece.stop (pc : Nat) : Piece → Nat
  | .run items => pc + items.length
  | .sw m => m.stop

/-- The values after a list of pieces. -/
@[expose] def chainV (V : Nat → Value) : List Piece → Nat → Value
  | [] => V
  | p :: ps => chainV (p.apply V) ps

/-- The condition of a list of pieces. -/
@[expose] def chainCond (V : Nat → Value) : List Piece → Prop
  | [] => True
  | p :: ps => p.cond V ∧ chainCond (p.apply V) ps

/-- The local steps of a list of pieces. -/
@[expose] def chainLen : List Piece → Nat
  | [] => 0
  | p :: ps => p.len + chainLen ps

/-- The `pc` after a list of pieces from `pc`. -/
@[expose] def chainStop (pc : Nat) : List Piece → Nat
  | [] => pc
  | p :: ps => chainStop (p.stop pc) ps

/-! ### The runs (generated from the PTX) -/

/-- The first tile's exponential run from `1863`. -/
@[expose] def exp0A_1863 : List OItem :=
  [.mul false 1683 3901 1682, .movImm 1684 0, .sub false 1685 1684 1683, .pack 4107 1685 1685,
   .pack 4108 1237 1239, .fma2 4110 4108 4109 4107, .unpack 1686 1687 4110, .pack 4111 1243 1245,
   .fma2 4112 4111 4109 4107, .unpack 1688 1689 4112, .pack 4113 1249 1251,
   .fma2 4114 4113 4109 4107, .unpack 1690 1691 4114, .pack 4115 1255 1257,
   .fma2 4116 4115 4109 4107, .unpack 1692 1693 4116, .pack 4117 1261 1263,
   .fma2 4118 4117 4109 4107, .unpack 1694 1695 4118, .pack 4119 1267 1269,
   .fma2 4120 4119 4109 4107, .unpack 1696 1697 4120, .pack 4121 1273 1275,
   .fma2 4122 4121 4109 4107, .unpack 1698 1699 4122, .pack 4123 1279 1281,
   .fma2 4124 4123 4109 4107, .unpack 1700 1701 4124, .pack 4125 1285 1287,
   .fma2 4126 4125 4109 4107, .unpack 1702 1703 4126, .pack 4127 1291 1293,
   .fma2 4128 4127 4109 4107, .unpack 1704 1705 4128, .pack 4129 1297 1299,
   .fma2 4130 4129 4109 4107, .unpack 1706 1707 4130, .pack 4131 1303 1305,
   .fma2 4132 4131 4109 4107, .unpack 1708 1709 4132, .pack 4133 1309 1311,
   .fma2 4134 4133 4109 4107, .unpack 1710 1711 4134, .pack 4135 1315 1317,
   .fma2 4136 4135 4109 4107, .unpack 1712 1713 4136, .pack 4137 1321 1323,
   .fma2 4138 4137 4109 4107, .unpack 1714 1715 4138, .pack 4139 1327 1328,
   .fma2 4140 4139 4109 4107, .unpack 1716 1717 4140, .pack 4141 1333 1335,
   .fma2 4142 4141 4109 4107, .unpack 1718 1719 4142, .pack 4143 1339 1341,
   .fma2 4144 4143 4109 4107, .unpack 1720 1721 4144, .pack 4145 1345 1347,
   .fma2 4146 4145 4109 4107, .unpack 1722 1723 4146, .pack 4147 1351 1353,
   .fma2 4148 4147 4109 4107, .unpack 1724 1725 4148, .pack 4149 1357 1359,
   .fma2 4150 4149 4109 4107, .unpack 1726 1727 4150, .pack 4151 1363 1365,
   .fma2 4152 4151 4109 4107, .unpack 1728 1729 4152, .pack 4153 1369 1371,
   .fma2 4154 4153 4109 4107, .unpack 1730 1731 4154, .pack 4155 1375 1377,
   .fma2 4156 4155 4109 4107, .unpack 1732 1733 4156, .pack 4157 1381 1383,
   .fma2 4158 4157 4109 4107, .unpack 1734 1735 4158, .pack 4159 1387 1389,
   .fma2 4160 4159 4109 4107, .unpack 1736 1737 4160, .pack 4161 1393 1395,
   .fma2 4162 4161 4109 4107, .unpack 1738 1739 4162, .pack 4163 1399 1401,
   .fma2 4164 4163 4109 4107, .unpack 1740 1741 4164, .pack 4165 1405 1407,
   .fma2 4166 4165 4109 4107, .unpack 1742 1743 4166, .pack 4167 1411 1413,
   .fma2 4168 4167 4109 4107, .unpack 1744 1745 4168, .pack 4169 1417 1419,
   .fma2 4170 4169 4109 4107, .unpack 1746 1747 4170, .pack 4171 1423 1424,
   .fma2 4172 4171 4109 4107, .unpack 1748 1749 4172, .pack 4173 1429 1431,
   .fma2 4174 4173 4109 4107, .unpack 1750 1751 4174, .pack 4175 1435 1437,
   .fma2 4176 4175 4109 4107, .unpack 1752 1753 4176, .pack 4177 1441 1443,
   .fma2 4178 4177 4109 4107, .unpack 1754 1755 4178, .pack 4179 1447 1449,
   .fma2 4180 4179 4109 4107, .unpack 1756 1757 4180, .pack 4181 1453 1455,
   .fma2 4182 4181 4109 4107, .unpack 1758 1759 4182, .pack 4183 1459 1461,
   .fma2 4184 4183 4109 4107, .unpack 1760 1761 4184, .pack 4185 1465 1467,
   .fma2 4186 4185 4109 4107, .unpack 1762 1763 4186, .pack 4187 1471 1473,
   .fma2 4188 4187 4109 4107, .unpack 1764 1765 4188, .pack 4189 1477 1479,
   .fma2 4190 4189 4109 4107, .unpack 1766 1767 4190, .pack 4191 1483 1485,
   .fma2 4192 4191 4109 4107, .unpack 1768 1769 4192, .pack 4193 1489 1491,
   .fma2 4194 4193 4109 4107, .unpack 1770 1771 4194, .pack 4195 1495 1497,
   .fma2 4196 4195 4109 4107, .unpack 1772 1773 4196, .pack 4197 1501 1503,
   .fma2 4198 4197 4109 4107, .unpack 1774 1775 4198, .pack 4199 1507 1509,
   .fma2 4200 4199 4109 4107, .unpack 1776 1777 4200, .pack 4201 1513 1515,
   .fma2 4202 4201 4109 4107, .unpack 1778 1779 4202, .pack 4203 1519 1520,
   .fma2 4204 4203 4109 4107, .unpack 1780 1781 4204, .pack 4205 1525 1527,
   .fma2 4206 4205 4109 4107, .unpack 1782 1783 4206, .pack 4207 1531 1533,
   .fma2 4208 4207 4109 4107, .unpack 1784 1785 4208, .pack 4209 1537 1539,
   .fma2 4210 4209 4109 4107, .unpack 1786 1787 4210, .pack 4211 1543 1545,
   .fma2 4212 4211 4109 4107, .unpack 1788 1789 4212, .pack 4213 1549 1551,
   .fma2 4214 4213 4109 4107, .unpack 1790 1791 4214, .pack 4215 1555 1557,
   .fma2 4216 4215 4109 4107, .unpack 1792 1793 4216, .pack 4217 1561 1563,
   .fma2 4218 4217 4109 4107, .unpack 1794 1795 4218, .pack 4219 1567 1569,
   .fma2 4220 4219 4109 4107, .unpack 1796 1797 4220, .pack 4221 1573 1575,
   .fma2 4222 4221 4109 4107, .unpack 1798 1799 4222, .pack 4223 1579 1581,
   .fma2 4224 4223 4109 4107, .unpack 1800 1801 4224, .pack 4225 1585 1587,
   .fma2 4226 4225 4109 4107, .unpack 1802 1803 4226, .pack 4227 1591 1593,
   .fma2 4228 4227 4109 4107, .unpack 1804 1805 4228, .pack 4229 1597 1599,
   .fma2 4230 4229 4109 4107, .unpack 1806 1807 4230, .pack 4231 1603 1605,
   .fma2 4232 4231 4109 4107, .unpack 1808 1809 4232, .pack 4233 1609 1611,
   .fma2 4234 4233 4109 4107, .unpack 1810 1811 4234, .pack 4235 1615 1616,
   .fma2 4236 4235 4109 4107, .unpack 1812 1813 4236, .ex2 true 408 1686, .ex2 true 409 1687,
   .ex2 true 410 1688, .ex2 true 411 1689, .ex2 true 412 1690, .ex2 true 413 1691,
   .ex2 true 414 1692, .ex2 true 415 1693, .ex2 true 416 1694, .ex2 true 417 1695,
   .ex2 true 418 1696, .ex2 true 419 1697, .ex2 true 420 1698, .ex2 true 421 1699,
   .ex2 true 422 1700, .ex2 true 423 1701, .ex2 true 424 1702, .ex2 true 425 1703,
   .ex2 true 426 1704, .ex2 true 427 1705, .ex2 true 428 1706, .ex2 true 429 1707,
   .ex2 true 430 1708, .ex2 true 431 1709, .ex2 true 432 1710, .ex2 true 433 1711,
   .ex2 true 434 1712, .ex2 true 435 1713, .ex2 true 436 1714, .ex2 true 437 1715,
   .ex2 true 438 1716, .ex2 true 439 1717, .cvt 1814 411 410, .cvt 1815 409 408,
   .pack 4237 1815 1814, .cvt 1816 415 414, .cvt 1817 413 412, .pack 4238 1817 1816,
   .cvt 1818 419 418, .cvt 1819 417 416, .pack 4239 1819 1818, .cvt 1820 423 422,
   .cvt 1821 421 420, .pack 4240 1821 1820, .cvt 1822 427 426, .cvt 1823 425 424,
   .pack 4241 1823 1822, .cvt 1824 431 430, .cvt 1825 429 428, .pack 4242 1825 1824,
   .cvt 1826 435 434, .cvt 1827 433 432, .pack 4243 1827 1826, .cvt 1828 439 438,
   .cvt 1829 437 436, .pack 4244 1829 1828, .ex2 true 440 1718, .ex2 true 441 1719,
   .ex2 true 442 1720, .ex2 true 443 1721, .ex2 true 444 1722, .ex2 true 445 1723]

/-- Part A of the first tile's exponentials. -/
@[expose] def exp0A : List Piece :=
  [.run exp0A_1863]

/-- The first tile's exponential run from `2173`. -/
@[expose] def exp0B_2173 : List OItem :=
  [.ex2 true 446 1728, .ex2 true 447 1729, .ex2 true 448 1730, .ex2 true 449 1731,
   .ex2 true 450 1732, .ex2 true 451 1733]

/-- The first tile's exponential run from `2221`. -/
@[expose] def exp0B_2221 : List OItem :=
  [.ex2 true 452 1738, .ex2 true 453 1739, .ex2 true 454 1740, .ex2 true 455 1741,
   .ex2 true 456 1742, .ex2 true 457 1743]

/-- Part B of the first tile's exponentials. -/
@[expose] def exp0B : List Piece :=
  [.sw m2121,
   .sw m2152,
   .run exp0B_2173,
   .sw m2179,
   .sw m2200,
   .run exp0B_2221,
   .sw m2227,
   .sw m2248]

/-- The first tile's exponential run from `2269`. -/
@[expose] def exp0C_2269 : List OItem :=
  [.ex2 true 458 1748, .ex2 true 459 1749, .cvt 1847 1039 1036, .cvt 1848 1033 1030,
   .pack 4292 1848 1847, .cvt 1849 1021 1018, .cvt 1850 445 444, .pack 4293 1850 1849,
   .cvt 1851 1027 1024, .cvt 1852 447 446, .pack 4294 1851 1852, .cvt 1853 1045 1042,
   .cvt 1854 457 456, .pack 4295 1854 1853, .cvt 1855 1051 1048, .cvt 1856 459 458,
   .pack 4296 1855 1856, .cvt 1857 443 442, .cvt 1858 441 440, .pack 4297 1858 1857,
   .cvt 1859 451 450, .cvt 1860 449 448, .pack 4298 1860 1859, .cvt 1861 455 454,
   .cvt 1862 453 452, .pack 4299 1862 1861, .ex2 true 460 1750, .ex2 true 461 1751,
   .ex2 true 462 1752, .ex2 true 463 1753, .ex2 true 464 1754, .ex2 true 465 1755]

/-- The first tile's exponential run from `2343`. -/
@[expose] def exp0C_2343 : List OItem :=
  [.ex2 true 466 1760, .ex2 true 467 1761, .ex2 true 468 1762, .ex2 true 469 1763,
   .ex2 true 470 1764, .ex2 true 471 1765]

/-- The first tile's exponential run from `2391`. -/
@[expose] def exp0C_2391 : List OItem :=
  [.ex2 true 472 1770, .ex2 true 473 1771, .ex2 true 474 1772, .ex2 true 475 1773,
   .ex2 true 476 1774, .ex2 true 477 1775]

/-- Part C of the first tile's exponentials. -/
@[expose] def exp0C : List Piece :=
  [.run exp0C_2269,
   .sw m2301,
   .sw m2322,
   .run exp0C_2343,
   .sw m2349,
   .sw m2370,
   .run exp0C_2391,
   .sw m2397,
   .sw m2418]

/-- The first tile's exponential run from `2439`. -/
@[expose] def exp0D_2439 : List OItem :=
  [.ex2 true 478 1780, .ex2 true 479 1781, .cvt 1875 1075 1072, .cvt 1876 1069 1066,
   .pack 4342 1876 1875, .cvt 1877 1057 1054, .cvt 1878 465 464, .pack 4343 1878 1877,
   .cvt 1879 1063 1060, .cvt 1880 467 466, .pack 4344 1879 1880, .cvt 1881 1081 1078,
   .cvt 1882 477 476, .pack 4345 1882 1881, .cvt 1883 1087 1084, .cvt 1884 479 478,
   .pack 4346 1883 1884, .cvt 1885 463 462, .cvt 1886 461 460, .pack 4347 1886 1885,
   .cvt 1887 471 470, .cvt 1888 469 468, .pack 4348 1888 1887, .cvt 1889 475 474,
   .cvt 1890 473 472, .pack 4349 1890 1889, .ex2 true 480 1782, .ex2 true 481 1783,
   .ex2 true 482 1784, .ex2 true 483 1785, .ex2 true 484 1786, .ex2 true 485 1787,
   .ex2 true 486 1788, .ex2 true 487 1789, .ex2 true 488 1790, .ex2 true 489 1791,
   .ex2 true 490 1792, .ex2 true 491 1793, .ex2 true 492 1794, .ex2 true 493 1795,
   .ex2 true 494 1796, .ex2 true 495 1797, .ex2 true 496 1798, .ex2 true 497 1799,
   .ex2 true 498 1800, .ex2 true 499 1801, .ex2 true 500 1802, .ex2 true 501 1803,
   .ex2 true 502 1804, .ex2 true 503 1805, .ex2 true 504 1806, .ex2 true 505 1807,
   .ex2 true 506 1808, .ex2 true 507 1809, .ex2 true 508 1810, .ex2 true 509 1811,
   .ex2 true 510 1812, .ex2 true 511 1813, .cvt 1891 483 482, .cvt 1892 481 480,
   .pack 4350 1892 1891, .cvt 1893 487 486, .cvt 1894 485 484, .pack 4351 1894 1893,
   .cvt 1895 491 490, .cvt 1896 489 488, .pack 4352 1896 1895, .cvt 1897 495 494,
   .cvt 1898 493 492, .pack 4353 1898 1897, .cvt 1899 499 498, .cvt 1900 497 496,
   .pack 4354 1900 1899, .cvt 1901 503 502, .cvt 1902 501 500, .pack 4355 1902 1901,
   .cvt 1903 507 506, .cvt 1904 505 504, .pack 4356 1904 1903, .cvt 1905 511 510,
   .cvt 1906 509 508, .pack 4357 1906 1905, .unpack 1907 1908 4244, .unpack 1909 1910 4243,
   .unpack 1911 1912 4242, .unpack 1913 1914 4241, .unpack 1915 1916 4240, .unpack 1917 1918 4239,
   .unpack 1919 1920 4238, .unpack 1921 1922 4237]

/-- Part D of the first tile's exponentials. -/
@[expose] def exp0D : List Piece :=
  [.run exp0D_2439]

/-- The loop tile's exponential run from `2941`. -/
@[expose] def exp1A_2941 : List OItem :=
  [.mul false 2396 3902 2391, .movImm 2397 0, .sub false 2398 2397 2396, .pack 4489 2398 2398,
   .pack 4490 3902 3902, .fma2 4491 4488 4490 4489, .unpack 2399 2400 4491,
   .fma2 4492 4487 4490 4489, .unpack 2401 2402 4492, .fma2 4493 4486 4490 4489,
   .unpack 2403 2404 4493, .fma2 4494 4485 4490 4489, .unpack 2405 2406 4494,
   .fma2 4495 4005 4490 4489, .unpack 2407 2408 4495, .fma2 4496 4006 4490 4489,
   .unpack 2409 2410 4496, .fma2 4497 4007 4490 4489, .unpack 2411 2412 4497,
   .fma2 4498 4008 4490 4489, .unpack 2413 2414 4498, .fma2 4499 4009 4490 4489,
   .unpack 2415 2416 4499, .fma2 4500 4010 4490 4489, .unpack 2417 2418 4500,
   .fma2 4501 4011 4490 4489, .unpack 2419 2420 4501, .fma2 4502 4012 4490 4489,
   .unpack 2421 2422 4502, .fma2 4503 4013 4490 4489, .unpack 2423 2424 4503,
   .fma2 4504 4014 4490 4489, .unpack 2425 2426 4504, .fma2 4505 4015 4490 4489,
   .unpack 2427 2428 4505, .fma2 4506 4016 4490 4489, .unpack 2429 2430 4506,
   .fma2 4507 4017 4490 4489, .unpack 2431 2432 4507, .fma2 4508 4018 4490 4489,
   .unpack 2433 2434 4508, .fma2 4509 4019 4490 4489, .unpack 2435 2436 4509,
   .fma2 4510 4020 4490 4489, .unpack 2437 2438 4510, .fma2 4511 4021 4490 4489,
   .unpack 2439 2440 4511, .fma2 4512 4022 4490 4489, .unpack 2441 2442 4512,
   .fma2 4513 4023 4490 4489, .unpack 2443 2444 4513, .fma2 4514 4024 4490 4489,
   .unpack 2445 2446 4514, .fma2 4515 4025 4490 4489, .unpack 2447 2448 4515,
   .fma2 4516 4026 4490 4489, .unpack 2449 2450 4516, .fma2 4517 4027 4490 4489,
   .unpack 2451 2452 4517, .fma2 4518 4028 4490 4489, .unpack 2453 2454 4518,
   .fma2 4519 4029 4490 4489, .unpack 2455 2456 4519, .fma2 4520 4030 4490 4489,
   .unpack 2457 2458 4520, .fma2 4521 4031 4490 4489, .unpack 2459 2460 4521,
   .fma2 4522 4032 4490 4489, .unpack 2461 2462 4522, .fma2 4523 4033 4490 4489,
   .unpack 2463 2464 4523, .fma2 4524 4034 4490 4489, .unpack 2465 2466 4524,
   .fma2 4525 4035 4490 4489, .unpack 2467 2468 4525, .fma2 4526 4036 4490 4489,
   .unpack 2469 2470 4526, .fma2 4527 4037 4490 4489, .unpack 2471 2472 4527,
   .fma2 4528 4038 4490 4489, .unpack 2473 2474 4528, .fma2 4529 4039 4490 4489,
   .unpack 2475 2476 4529, .fma2 4530 4040 4490 4489, .unpack 2477 2478 4530,
   .fma2 4531 4041 4490 4489, .unpack 2479 2480 4531, .fma2 4532 4042 4490 4489,
   .unpack 2481 2482 4532, .fma2 4533 4043 4490 4489, .unpack 2483 2484 4533,
   .fma2 4534 4044 4490 4489, .unpack 2485 2486 4534, .fma2 4535 4045 4490 4489,
   .unpack 2487 2488 4535, .fma2 4536 4046 4490 4489, .unpack 2489 2490 4536,
   .fma2 4537 4047 4490 4489, .unpack 2491 2492 4537, .fma2 4538 4048 4490 4489,
   .unpack 2493 2494 4538, .fma2 4539 4049 4490 4489, .unpack 2495 2496 4539,
   .fma2 4540 4050 4490 4489, .unpack 2497 2498 4540, .fma2 4541 4051 4490 4489,
   .unpack 2499 2500 4541, .fma2 4542 4052 4490 4489, .unpack 2501 2502 4542,
   .fma2 4543 4053 4490 4489, .unpack 2503 2504 4543, .fma2 4544 4054 4490 4489,
   .unpack 2505 2506 4544, .fma2 4545 4055 4490 4489, .unpack 2507 2508 4545,
   .fma2 4546 4056 4490 4489, .unpack 2509 2510 4546, .fma2 4547 4057 4490 4489,
   .unpack 2511 2512 4547, .fma2 4548 4058 4490 4489, .unpack 2513 2514 4548,
   .fma2 4549 4059 4490 4489, .unpack 2515 2516 4549, .fma2 4550 4060 4490 4489,
   .unpack 2517 2518 4550, .fma2 4551 4061 4490 4489, .unpack 2519 2520 4551,
   .fma2 4552 4062 4490 4489, .unpack 2521 2522 4552, .fma2 4553 4063 4490 4489,
   .unpack 2523 2524 4553, .fma2 4554 4064 4490 4489, .unpack 2525 2526 4554, .ex2 true 514 2399,
   .ex2 true 515 2400, .ex2 true 516 2401, .ex2 true 517 2402, .ex2 true 518 2403,
   .ex2 true 519 2404, .ex2 true 520 2405, .ex2 true 521 2406, .ex2 true 522 2407,
   .ex2 true 523 2408, .ex2 true 524 2409, .ex2 true 525 2410, .ex2 true 526 2411,
   .ex2 true 527 2412, .ex2 true 528 2413, .ex2 true 529 2414, .ex2 true 530 2415,
   .ex2 true 531 2416, .ex2 true 532 2417, .ex2 true 533 2418, .ex2 true 534 2419,
   .ex2 true 535 2420, .ex2 true 536 2421, .ex2 true 537 2422, .ex2 true 538 2423,
   .ex2 true 539 2424, .ex2 true 540 2425, .ex2 true 541 2426, .ex2 true 542 2427,
   .ex2 true 543 2428, .ex2 true 544 2429, .ex2 true 545 2430, .cvt 2527 517 516,
   .cvt 2528 515 514, .pack 4555 2528 2527, .cvt 2529 521 520, .cvt 2530 519 518,
   .pack 4556 2530 2529, .cvt 2531 525 524, .cvt 2532 523 522, .pack 4557 2532 2531,
   .cvt 2533 529 528, .cvt 2534 527 526, .pack 4558 2534 2533, .cvt 2535 533 532,
   .cvt 2536 531 530, .pack 4559 2536 2535, .cvt 2537 537 536, .cvt 2538 535 534,
   .pack 4560 2538 2537, .cvt 2539 541 540, .cvt 2540 539 538, .pack 4561 2540 2539,
   .cvt 2541 545 544, .cvt 2542 543 542, .pack 4562 2542 2541, .ex2 true 546 2431,
   .ex2 true 547 2432, .ex2 true 548 2433, .ex2 true 549 2434, .ex2 true 550 2435,
   .ex2 true 551 2436]

/-- Part A of the loop tile's exponentials. -/
@[expose] def exp1A : List Piece :=
  [.run exp1A_2941]

/-- The loop tile's exponential run from `3188`. -/
@[expose] def exp1B_3188 : List OItem :=
  [.ex2 true 552 2441, .ex2 true 553 2442, .ex2 true 554 2443, .ex2 true 555 2444,
   .ex2 true 556 2445, .ex2 true 557 2446]

/-- The loop tile's exponential run from `3236`. -/
@[expose] def exp1B_3236 : List OItem :=
  [.ex2 true 558 2451, .ex2 true 559 2452, .ex2 true 560 2453, .ex2 true 561 2454,
   .ex2 true 562 2455, .ex2 true 563 2456]

/-- Part B of the loop tile's exponentials. -/
@[expose] def exp1B : List Piece :=
  [.sw m3136,
   .sw m3167,
   .run exp1B_3188,
   .sw m3194,
   .sw m3215,
   .run exp1B_3236,
   .sw m3242,
   .sw m3263]

/-- The loop tile's exponential run from `3284`. -/
@[expose] def exp1C_3284 : List OItem :=
  [.ex2 true 564 2461, .ex2 true 565 2462, .cvt 2560 2002 1999, .cvt 2561 1996 1993,
   .pack 4610 2561 2560, .cvt 2562 1984 1981, .cvt 2563 551 550, .pack 4611 2563 2562,
   .cvt 2564 1990 1987, .cvt 2565 553 552, .pack 4612 2564 2565, .cvt 2566 2008 2005,
   .cvt 2567 563 562, .pack 4613 2567 2566, .cvt 2568 2014 2011, .cvt 2569 565 564,
   .pack 4614 2568 2569, .cvt 2570 549 548, .cvt 2571 547 546, .pack 4615 2571 2570,
   .cvt 2572 557 556, .cvt 2573 555 554, .pack 4616 2573 2572, .cvt 2574 561 560,
   .cvt 2575 559 558, .pack 4617 2575 2574, .ex2 true 566 2463, .ex2 true 567 2464,
   .ex2 true 568 2465, .ex2 true 569 2466, .ex2 true 570 2467, .ex2 true 571 2468]

/-- The loop tile's exponential run from `3358`. -/
@[expose] def exp1C_3358 : List OItem :=
  [.ex2 true 572 2473, .ex2 true 573 2474, .ex2 true 574 2475, .ex2 true 575 2476,
   .ex2 true 576 2477, .ex2 true 577 2478]

/-- The loop tile's exponential run from `3406`. -/
@[expose] def exp1C_3406 : List OItem :=
  [.ex2 true 578 2483, .ex2 true 579 2484, .ex2 true 580 2485, .ex2 true 581 2486,
   .ex2 true 582 2487, .ex2 true 583 2488]

/-- Part C of the loop tile's exponentials. -/
@[expose] def exp1C : List Piece :=
  [.run exp1C_3284,
   .sw m3316,
   .sw m3337,
   .run exp1C_3358,
   .sw m3364,
   .sw m3385,
   .run exp1C_3406,
   .sw m3412,
   .sw m3433]

/-- The loop tile's exponential run from `3454`. -/
@[expose] def exp1D_3454 : List OItem :=
  [.ex2 true 584 2493, .ex2 true 585 2494, .cvt 2588 2038 2035, .cvt 2589 2032 2029,
   .pack 4660 2589 2588, .cvt 2590 2020 2017, .cvt 2591 571 570, .pack 4661 2591 2590,
   .cvt 2592 2026 2023, .cvt 2593 573 572, .pack 4662 2592 2593, .cvt 2594 2044 2041,
   .cvt 2595 583 582, .pack 4663 2595 2594, .cvt 2596 2050 2047, .cvt 2597 585 584,
   .pack 4664 2596 2597, .cvt 2598 569 568, .cvt 2599 567 566, .pack 4665 2599 2598,
   .cvt 2600 577 576, .cvt 2601 575 574, .pack 4666 2601 2600, .cvt 2602 581 580,
   .cvt 2603 579 578, .pack 4667 2603 2602, .ex2 true 586 2495, .ex2 true 587 2496,
   .ex2 true 588 2497, .ex2 true 589 2498, .ex2 true 590 2499, .ex2 true 591 2500,
   .ex2 true 592 2501, .ex2 true 593 2502, .ex2 true 594 2503, .ex2 true 595 2504,
   .ex2 true 596 2505, .ex2 true 597 2506, .ex2 true 598 2507, .ex2 true 599 2508,
   .ex2 true 600 2509, .ex2 true 601 2510, .ex2 true 602 2511, .ex2 true 603 2512,
   .ex2 true 604 2513, .ex2 true 605 2514, .ex2 true 606 2515, .ex2 true 607 2516,
   .ex2 true 608 2517, .ex2 true 609 2518, .ex2 true 610 2519, .ex2 true 611 2520,
   .ex2 true 612 2521, .ex2 true 613 2522, .ex2 true 614 2523, .ex2 true 615 2524,
   .ex2 true 616 2525, .ex2 true 617 2526, .cvt 2604 589 588, .cvt 2605 587 586,
   .pack 4668 2605 2604, .cvt 2606 593 592, .cvt 2607 591 590, .pack 4669 2607 2606,
   .cvt 2608 597 596, .cvt 2609 595 594, .pack 4670 2609 2608, .cvt 2610 601 600,
   .cvt 2611 599 598, .pack 4671 2611 2610, .cvt 2612 605 604, .cvt 2613 603 602,
   .pack 4672 2613 2612, .cvt 2614 609 608, .cvt 2615 607 606, .pack 4673 2615 2614,
   .cvt 2616 613 612, .cvt 2617 611 610, .pack 4674 2617 2616, .cvt 2618 617 616,
   .cvt 2619 615 614, .pack 4675 2619 2618, .unpack 2620 2621 4562, .unpack 2622 2623 4561,
   .unpack 2624 2625 4560, .unpack 2626 2627 4559, .unpack 2628 2629 4558, .unpack 2630 2631 4557,
   .unpack 2632 2633 4556, .unpack 2634 2635 4555]

/-- Part D of the loop tile's exponentials. -/
@[expose] def exp1D : List Piece :=
  [.run exp1D_3454]

/-- The unpacks before the first tile's store 1. -/
@[expose] def pst0a : List OItem :=
  [.unpack 1923 1924 4292, .unpack 1925 1926 4296, .unpack 1927 1928 4295, .unpack 1929 1930 4294,
   .unpack 1931 1932 4293, .unpack 1933 1934 4299, .unpack 1935 1936 4298, .unpack 1937 1938 4297]

/-- The unpacks before the first tile's store 2. -/
@[expose] def pst0b : List OItem :=
  [.unpack 1939 1940 4342, .unpack 1941 1942 4346, .unpack 1943 1944 4345, .unpack 1945 1946 4344,
   .unpack 1947 1948 4343, .unpack 1949 1950 4349, .unpack 1951 1952 4348, .unpack 1953 1954 4347]

/-- The unpacks before the first tile's store 3. -/
@[expose] def pst0c : List OItem :=
  [.unpack 1956 1957 4357, .unpack 1958 1959 4356, .unpack 1960 1961 4355, .unpack 1962 1963 4354,
   .unpack 1964 1965 4353, .unpack 1966 1967 4352, .unpack 1968 1969 4351, .unpack 1970 1971 4350]

/-- The first tile's row sum (`add.rn.f32x2` tree, unpack, `add.f32`). -/
@[expose] def sum0Items : List OItem :=
  [.pack 4358 408 409, .pack 4359 410 411, .pack 4360 412 413, .pack 4361 414 415,
   .pack 4362 416 417, .add2 4363 4358 4362, .pack 4364 418 419, .add2 4365 4359 4364,
   .pack 4366 420 421, .add2 4367 4360 4366, .pack 4368 422 423, .add2 4369 4361 4368,
   .pack 4370 424 425, .add2 4371 4363 4370, .pack 4372 426 427, .add2 4373 4365 4372,
   .pack 4374 428 429, .add2 4375 4367 4374, .pack 4376 430 431, .add2 4377 4369 4376,
   .pack 4378 432 433, .add2 4379 4371 4378, .pack 4380 434 435, .add2 4381 4373 4380,
   .pack 4382 436 437, .add2 4383 4375 4382, .pack 4384 438 439, .add2 4385 4377 4384,
   .pack 4386 440 441, .add2 4387 4379 4386, .pack 4388 442 443, .add2 4389 4381 4388,
   .pack 4390 444 445, .add2 4391 4383 4390, .pack 4392 1018 1021, .add2 4393 4385 4392,
   .pack 4394 1024 1027, .add2 4395 4387 4394, .pack 4396 446 447, .add2 4397 4389 4396,
   .pack 4398 448 449, .add2 4399 4391 4398, .pack 4400 450 451, .add2 4401 4393 4400,
   .pack 4402 1030 1033, .add2 4403 4395 4402, .pack 4404 1036 1039, .add2 4405 4397 4404,
   .pack 4406 452 453, .add2 4407 4399 4406, .pack 4408 454 455, .add2 4409 4401 4408,
   .pack 4410 456 457, .add2 4411 4403 4410, .pack 4412 1042 1045, .add2 4413 4405 4412,
   .pack 4414 1048 1051, .add2 4415 4407 4414, .pack 4416 458 459, .add2 4417 4409 4416,
   .pack 4418 460 461, .add2 4419 4411 4418, .pack 4420 462 463, .add2 4421 4413 4420,
   .pack 4422 464 465, .add2 4423 4415 4422, .pack 4424 1054 1057, .add2 4425 4417 4424,
   .pack 4426 1060 1063, .add2 4427 4419 4426, .pack 4428 466 467, .add2 4429 4421 4428,
   .pack 4430 468 469, .add2 4431 4423 4430, .pack 4432 470 471, .add2 4433 4425 4432,
   .pack 4434 1066 1069, .add2 4435 4427 4434, .pack 4436 1072 1075, .add2 4437 4429 4436,
   .pack 4438 472 473, .add2 4439 4431 4438, .pack 4440 474 475, .add2 4441 4433 4440,
   .pack 4442 476 477, .add2 4443 4435 4442, .pack 4444 1078 1081, .add2 4445 4437 4444,
   .pack 4446 1084 1087, .add2 4447 4439 4446, .pack 4448 478 479, .add2 4449 4441 4448,
   .pack 4450 480 481, .add2 4451 4443 4450, .pack 4452 482 483, .add2 4453 4445 4452,
   .pack 4454 484 485, .add2 4455 4447 4454, .pack 4456 486 487, .add2 4457 4449 4456,
   .pack 4458 488 489, .add2 4459 4451 4458, .pack 4460 490 491, .add2 4461 4453 4460,
   .pack 4462 492 493, .add2 4463 4455 4462, .pack 4464 494 495, .add2 4465 4457 4464,
   .pack 4466 496 497, .add2 4467 4459 4466, .pack 4468 498 499, .add2 4469 4461 4468,
   .pack 4470 500 501, .add2 4471 4463 4470, .pack 4472 502 503, .add2 4473 4465 4472,
   .pack 4474 504 505, .add2 4475 4467 4474, .pack 4476 506 507, .add2 4477 4469 4476,
   .pack 4478 508 509, .add2 4479 4471 4478, .pack 4480 510 511, .add2 4481 4473 4480,
   .add2 4482 4475 4477, .add2 4483 4479 4481, .add2 4484 4482 4483, .unpack 1978 1979 4484,
   .add false 3933 1978 1979]

/-- A loop tile's lazy rescale: the test of the maximum against `-∞`, the gap, its exponential,
the comparison with `-8` and the selections. -/
@[expose] def max1T : List OItem :=
  [.setp (.unord .ne) false 281 2386 4286578688, .selp 2387 (.reg 2386) (.f32imm 0) 281,
   .sub false 2388 3932 2387, .mul false 2389 3902 2388, .ex2 true 2390 2389,
   .setp (.ord .ge) false 282 2389 3238002688, .selp 512 (.reg 3932) (.reg 2386) 282,
   .selp 2391 (.reg 3932) (.reg 2387) 282, .selp 513 (.f32imm 1065353216) (.reg 2390) 282]

/-- The unpacks before a loop tile's store 1. -/
@[expose] def pst1a : List OItem :=
  [.unpack 2636 2637 4610, .unpack 2638 2639 4614, .unpack 2640 2641 4613, .unpack 2642 2643 4612,
   .unpack 2644 2645 4611, .unpack 2646 2647 4617, .unpack 2648 2649 4616, .unpack 2650 2651 4615]

/-- The unpacks before a loop tile's store 2. -/
@[expose] def pst1b : List OItem :=
  [.unpack 2652 2653 4660, .unpack 2654 2655 4664, .unpack 2656 2657 4663, .unpack 2658 2659 4662,
   .unpack 2660 2661 4661, .unpack 2662 2663 4667, .unpack 2664 2665 4666, .unpack 2666 2667 4665]

/-- The unpacks before a loop tile's store 3. -/
@[expose] def pst1c : List OItem :=
  [.unpack 2669 2670 4675, .unpack 2671 2672 4674, .unpack 2673 2674 4673, .unpack 2675 2676 4672,
   .unpack 2677 2678 4671, .unpack 2679 2680 4670, .unpack 2681 2682 4669, .unpack 2683 2684 4668]

/-- A loop tile's row sum, from `l · α`. -/
@[expose] def sum1Items : List OItem :=
  [.mul false 2690 3933 513, .movImm 2691 0, .pack 4676 2690 2691, .pack 4677 514 515,
   .add2 4678 4676 4677, .pack 4679 516 517, .pack 4680 518 519, .pack 4681 520 521,
   .pack 4682 522 523, .add2 4683 4678 4682, .pack 4684 524 525, .add2 4685 4679 4684,
   .pack 4686 526 527, .add2 4687 4680 4686, .pack 4688 528 529, .add2 4689 4681 4688,
   .pack 4690 530 531, .add2 4691 4683 4690, .pack 4692 532 533, .add2 4693 4685 4692,
   .pack 4694 534 535, .add2 4695 4687 4694, .pack 4696 536 537, .add2 4697 4689 4696,
   .pack 4698 538 539, .add2 4699 4691 4698, .pack 4700 540 541, .add2 4701 4693 4700,
   .pack 4702 542 543, .add2 4703 4695 4702, .pack 4704 544 545, .add2 4705 4697 4704,
   .pack 4706 546 547, .add2 4707 4699 4706, .pack 4708 548 549, .add2 4709 4701 4708,
   .pack 4710 550 551, .add2 4711 4703 4710, .pack 4712 1981 1984, .add2 4713 4705 4712,
   .pack 4714 1987 1990, .add2 4715 4707 4714, .pack 4716 552 553, .add2 4717 4709 4716,
   .pack 4718 554 555, .add2 4719 4711 4718, .pack 4720 556 557, .add2 4721 4713 4720,
   .pack 4722 1993 1996, .add2 4723 4715 4722, .pack 4724 1999 2002, .add2 4725 4717 4724,
   .pack 4726 558 559, .add2 4727 4719 4726, .pack 4728 560 561, .add2 4729 4721 4728,
   .pack 4730 562 563, .add2 4731 4723 4730, .pack 4732 2005 2008, .add2 4733 4725 4732,
   .pack 4734 2011 2014, .add2 4735 4727 4734, .pack 4736 564 565, .add2 4737 4729 4736,
   .pack 4738 566 567, .add2 4739 4731 4738, .pack 4740 568 569, .add2 4741 4733 4740,
   .pack 4742 570 571, .add2 4743 4735 4742, .pack 4744 2017 2020, .add2 4745 4737 4744,
   .pack 4746 2023 2026, .add2 4747 4739 4746, .pack 4748 572 573, .add2 4749 4741 4748,
   .pack 4750 574 575, .add2 4751 4743 4750, .pack 4752 576 577, .add2 4753 4745 4752,
   .pack 4754 2029 2032, .add2 4755 4747 4754, .pack 4756 2035 2038, .add2 4757 4749 4756,
   .pack 4758 578 579, .add2 4759 4751 4758, .pack 4760 580 581, .add2 4761 4753 4760,
   .pack 4762 582 583, .add2 4763 4755 4762, .pack 4764 2041 2044, .add2 4765 4757 4764,
   .pack 4766 2047 2050, .add2 4767 4759 4766, .pack 4768 584 585, .add2 4769 4761 4768,
   .pack 4770 586 587, .add2 4771 4763 4770, .pack 4772 588 589, .add2 4773 4765 4772,
   .pack 4774 590 591, .add2 4775 4767 4774, .pack 4776 592 593, .add2 4777 4769 4776,
   .pack 4778 594 595, .add2 4779 4771 4778, .pack 4780 596 597, .add2 4781 4773 4780,
   .pack 4782 598 599, .add2 4783 4775 4782, .pack 4784 600 601, .add2 4785 4777 4784,
   .pack 4786 602 603, .add2 4787 4779 4786, .pack 4788 604 605, .add2 4789 4781 4788,
   .pack 4790 606 607, .add2 4791 4783 4790, .pack 4792 608 609, .add2 4793 4785 4792,
   .pack 4794 610 611, .add2 4795 4787 4794, .pack 4796 612 613, .add2 4797 4789 4796,
   .pack 4798 614 615, .add2 4799 4791 4798, .pack 4800 616 617, .add2 4801 4793 4800,
   .add2 4802 4795 4797, .add2 4803 4799 4801, .add2 4804 4802 4803, .unpack 2692 2693 4804,
   .add false 3933 2692 2693]

/-- The first tile's exponentials, from the named barrier to the first probability store. -/
@[expose] def exp0Pieces : List Piece := exp0A ++ (exp0B ++ (exp0C ++ exp0D))

/-- A loop tile's exponentials, from the named barrier to the first probability store. -/
@[expose] def exp1Pieces : List Piece := exp1A ++ (exp1B ++ (exp1C ++ exp1D))

/-- The first tile's maximum's test against `-∞` (`setp.neu.f32`, `selp.f32`). -/
@[expose] def max0T : List OItem :=
  [.setp (.unord .ne) false 275 3932 4286578688, .selp 1682 (.reg 3932) (.f32imm 0) 275]

/-- The update of the reference maximum at the end of a loop trip. -/
@[expose] def movM : List OItem := [.mov 3932 512]

/-! ## The registers of a softmax state

The floating registers the softmax conditions read are functions of the state (`valueOf`): the
floating table (`floatValues`: the words a load returned `d.w j`, their packs
`joinValue (d.w j) (d.w (j + 1))`, after the first tile's row maximum its selected halves (again
`d.w j`), and the values the code computes from them: the probabilities `p0V`/`p1V`, their
half-precision conversions and packs, the loop tile's new maximum `mNV`, rescale factor `alphaV`
and exponent maximum `mExpV`) and the scale, maximum and sum registers (`floatCtrl`). The two
loop-carried floating registers are the reference maximum `%r3597 = d.m` and the row sum
`%r3598 = d.l`. The schedule registers and addresses are not tabulated here: the V5 thread
refinement states them per site. -/

/-- The index of the statistics poll of the current trip: polls `(n + 1) i … (n + 1) i + n`
of item `i`; the register `%r3599` holds its parity offset by one (polls start at parity 1). -/
@[expose] def statsIdx (L : Launch) (d : D) : Nat := (trips L + 1) * d.i + 1 + d.t

/-- The index of the score tile of the state: `n i` for the first tile of item `i` (and at the
tail, after the items), then one per loop trip (`%r3600` holds its parity). -/
@[expose] def tileIdx (L : Launch) (d : D) : Nat :=
  trips L * d.i + if d.site.tile0 || d.site = .statsW 3 then 0 else d.t + 1

/-- The scale, reference-maximum and row-sum registers the softmax conditions read (the
floating part of the Flow layer's schedule table): the scale (registers `3901`, `3902`) and its
pair (`4109`), the reference maximum (`3932`, `%r3597`) and the row sum (`3933`, `%r3598`). -/
@[expose] def floatCtrl (L : Launch) (d : D) : List (Nat × Value) :=
  [(3901, scaleV L), (3902, scaleV L), (4109, joinValue (scaleV L) (scaleV L)),
   (3932, d.m), (3933, d.l)]

/-- The floating registers: the loaded words and their selected halves, and the values the
code computes from them (generated from the PTX by an outcome walk). -/
@[expose] def floatValues (L : Launch) (d : D) : List (Nat × Value) :=
  [(1102, d.w 0),
   (1103, d.w 1),
   (1104, d.w 2),
   (1105, d.w 3),
   (1106, d.w 4),
   (1107, d.w 5),
   (1108, d.w 6),
   (1109, d.w 7),
   (1110, d.w 8),
   (1111, d.w 9),
   (1112, d.w 10),
   (1113, d.w 11),
   (1114, d.w 12),
   (1115, d.w 13),
   (1116, d.w 14),
   (1117, d.w 15),
   (1118, d.w 16),
   (1119, d.w 17),
   (1120, d.w 18),
   (1121, d.w 19),
   (1122, d.w 20),
   (1123, d.w 21),
   (1124, d.w 22),
   (1125, d.w 23),
   (1126, d.w 24),
   (1127, d.w 25),
   (1128, d.w 26),
   (1129, d.w 27),
   (1130, d.w 28),
   (1131, d.w 29),
   (1132, d.w 30),
   (1133, d.w 31),
   (1134, d.w 32),
   (1135, d.w 33),
   (1136, d.w 34),
   (1137, d.w 35),
   (1138, d.w 36),
   (1139, d.w 37),
   (1140, d.w 38),
   (1141, d.w 39),
   (1142, d.w 40),
   (1143, d.w 41),
   (1144, d.w 42),
   (1145, d.w 43),
   (1146, d.w 44),
   (1147, d.w 45),
   (1148, d.w 46),
   (1149, d.w 47),
   (1150, d.w 48),
   (1151, d.w 49),
   (1152, d.w 50),
   (1153, d.w 51),
   (1154, d.w 52),
   (1155, d.w 53),
   (1156, d.w 54),
   (1157, d.w 55),
   (1158, d.w 56),
   (1159, d.w 57),
   (1160, d.w 58),
   (1161, d.w 59),
   (1162, d.w 60),
   (1163, d.w 61),
   (1164, d.w 62),
   (1165, d.w 63),
   (1166, d.w 64),
   (1167, d.w 65),
   (1168, d.w 66),
   (1169, d.w 67),
   (1170, d.w 68),
   (1171, d.w 69),
   (1172, d.w 70),
   (1173, d.w 71),
   (1174, d.w 72),
   (1175, d.w 73),
   (1176, d.w 74),
   (1177, d.w 75),
   (1178, d.w 76),
   (1179, d.w 77),
   (1180, d.w 78),
   (1181, d.w 79),
   (1182, d.w 80),
   (1183, d.w 81),
   (1184, d.w 82),
   (1185, d.w 83),
   (1186, d.w 84),
   (1187, d.w 85),
   (1188, d.w 86),
   (1189, d.w 87),
   (1190, d.w 88),
   (1191, d.w 89),
   (1192, d.w 90),
   (1193, d.w 91),
   (1194, d.w 92),
   (1195, d.w 93),
   (1196, d.w 94),
   (1197, d.w 95),
   (1198, d.w 96),
   (1199, d.w 97),
   (1200, d.w 98),
   (1201, d.w 99),
   (1202, d.w 100),
   (1203, d.w 101),
   (1204, d.w 102),
   (1205, d.w 103),
   (1206, d.w 104),
   (1207, d.w 105),
   (1208, d.w 106),
   (1209, d.w 107),
   (1210, d.w 108),
   (1211, d.w 109),
   (1212, d.w 110),
   (1213, d.w 111),
   (1214, d.w 112),
   (1215, d.w 113),
   (1216, d.w 114),
   (1217, d.w 115),
   (1218, d.w 116),
   (1219, d.w 117),
   (1220, d.w 118),
   (1221, d.w 119),
   (1222, d.w 120),
   (1223, d.w 121),
   (1224, d.w 122),
   (1225, d.w 123),
   (1226, d.w 124),
   (1227, d.w 125),
   (1228, d.w 126),
   (1229, d.w 127),
   (1237, d.w 0),
   (1239, d.w 1),
   (1243, d.w 2),
   (1245, d.w 3),
   (1249, d.w 4),
   (1251, d.w 5),
   (1255, d.w 6),
   (1257, d.w 7),
   (1261, d.w 8),
   (1263, d.w 9),
   (1267, d.w 10),
   (1269, d.w 11),
   (1273, d.w 12),
   (1275, d.w 13),
   (1279, d.w 14),
   (1281, d.w 15),
   (1285, d.w 16),
   (1287, d.w 17),
   (1291, d.w 18),
   (1293, d.w 19),
   (1297, d.w 20),
   (1299, d.w 21),
   (1303, d.w 22),
   (1305, d.w 23),
   (1309, d.w 24),
   (1311, d.w 25),
   (1315, d.w 26),
   (1317, d.w 27),
   (1321, d.w 28),
   (1323, d.w 29),
   (1327, d.w 30),
   (1328, d.w 31),
   (1333, d.w 32),
   (1335, d.w 33),
   (1339, d.w 34),
   (1341, d.w 35),
   (1345, d.w 36),
   (1347, d.w 37),
   (1351, d.w 38),
   (1353, d.w 39),
   (1357, d.w 40),
   (1359, d.w 41),
   (1363, d.w 42),
   (1365, d.w 43),
   (1369, d.w 44),
   (1371, d.w 45),
   (1375, d.w 46),
   (1377, d.w 47),
   (1381, d.w 48),
   (1383, d.w 49),
   (1387, d.w 50),
   (1389, d.w 51),
   (1393, d.w 52),
   (1395, d.w 53),
   (1399, d.w 54),
   (1401, d.w 55),
   (1405, d.w 56),
   (1407, d.w 57),
   (1411, d.w 58),
   (1413, d.w 59),
   (1417, d.w 60),
   (1419, d.w 61),
   (1423, d.w 62),
   (1424, d.w 63),
   (1429, d.w 64),
   (1431, d.w 65),
   (1435, d.w 66),
   (1437, d.w 67),
   (1441, d.w 68),
   (1443, d.w 69),
   (1447, d.w 70),
   (1449, d.w 71),
   (1453, d.w 72),
   (1455, d.w 73),
   (1459, d.w 74),
   (1461, d.w 75),
   (1465, d.w 76),
   (1467, d.w 77),
   (1471, d.w 78),
   (1473, d.w 79),
   (1477, d.w 80),
   (1479, d.w 81),
   (1483, d.w 82),
   (1485, d.w 83),
   (1489, d.w 84),
   (1491, d.w 85),
   (1495, d.w 86),
   (1497, d.w 87),
   (1501, d.w 88),
   (1503, d.w 89),
   (1507, d.w 90),
   (1509, d.w 91),
   (1513, d.w 92),
   (1515, d.w 93),
   (1519, d.w 94),
   (1520, d.w 95),
   (1525, d.w 96),
   (1527, d.w 97),
   (1531, d.w 98),
   (1533, d.w 99),
   (1537, d.w 100),
   (1539, d.w 101),
   (1543, d.w 102),
   (1545, d.w 103),
   (1549, d.w 104),
   (1551, d.w 105),
   (1555, d.w 106),
   (1557, d.w 107),
   (1561, d.w 108),
   (1563, d.w 109),
   (1567, d.w 110),
   (1569, d.w 111),
   (1573, d.w 112),
   (1575, d.w 113),
   (1579, d.w 114),
   (1581, d.w 115),
   (1585, d.w 116),
   (1587, d.w 117),
   (1591, d.w 118),
   (1593, d.w 119),
   (1597, d.w 120),
   (1599, d.w 121),
   (1603, d.w 122),
   (1605, d.w 123),
   (1609, d.w 124),
   (1611, d.w 125),
   (1615, d.w 126),
   (1616, d.w 127),
   (1682, mSel d.m),
   (2065, d.w 0),
   (2066, d.w 1),
   (2067, d.w 2),
   (2068, d.w 3),
   (2069, d.w 4),
   (2070, d.w 5),
   (2071, d.w 6),
   (2072, d.w 7),
   (2073, d.w 8),
   (2074, d.w 9),
   (2075, d.w 10),
   (2076, d.w 11),
   (2077, d.w 12),
   (2078, d.w 13),
   (2079, d.w 14),
   (2080, d.w 15),
   (2081, d.w 16),
   (2082, d.w 17),
   (2083, d.w 18),
   (2084, d.w 19),
   (2085, d.w 20),
   (2086, d.w 21),
   (2087, d.w 22),
   (2088, d.w 23),
   (2089, d.w 24),
   (2090, d.w 25),
   (2091, d.w 26),
   (2092, d.w 27),
   (2093, d.w 28),
   (2094, d.w 29),
   (2095, d.w 30),
   (2096, d.w 31),
   (2097, d.w 32),
   (2098, d.w 33),
   (2099, d.w 34),
   (2100, d.w 35),
   (2101, d.w 36),
   (2102, d.w 37),
   (2103, d.w 38),
   (2104, d.w 39),
   (2105, d.w 40),
   (2106, d.w 41),
   (2107, d.w 42),
   (2108, d.w 43),
   (2109, d.w 44),
   (2110, d.w 45),
   (2111, d.w 46),
   (2112, d.w 47),
   (2113, d.w 48),
   (2114, d.w 49),
   (2115, d.w 50),
   (2116, d.w 51),
   (2117, d.w 52),
   (2118, d.w 53),
   (2119, d.w 54),
   (2120, d.w 55),
   (2121, d.w 56),
   (2122, d.w 57),
   (2123, d.w 58),
   (2124, d.w 59),
   (2125, d.w 60),
   (2126, d.w 61),
   (2127, d.w 62),
   (2128, d.w 63),
   (2129, d.w 64),
   (2130, d.w 65),
   (2131, d.w 66),
   (2132, d.w 67),
   (2133, d.w 68),
   (2134, d.w 69),
   (2135, d.w 70),
   (2136, d.w 71),
   (2137, d.w 72),
   (2138, d.w 73),
   (2139, d.w 74),
   (2140, d.w 75),
   (2141, d.w 76),
   (2142, d.w 77),
   (2143, d.w 78),
   (2144, d.w 79),
   (2145, d.w 80),
   (2146, d.w 81),
   (2147, d.w 82),
   (2148, d.w 83),
   (2149, d.w 84),
   (2150, d.w 85),
   (2151, d.w 86),
   (2152, d.w 87),
   (2153, d.w 88),
   (2154, d.w 89),
   (2155, d.w 90),
   (2156, d.w 91),
   (2157, d.w 92),
   (2158, d.w 93),
   (2159, d.w 94),
   (2160, d.w 95),
   (2161, d.w 96),
   (2162, d.w 97),
   (2163, d.w 98),
   (2164, d.w 99),
   (2165, d.w 100),
   (2166, d.w 101),
   (2167, d.w 102),
   (2168, d.w 103),
   (2169, d.w 104),
   (2170, d.w 105),
   (2171, d.w 106),
   (2172, d.w 107),
   (2173, d.w 108),
   (2174, d.w 109),
   (2175, d.w 110),
   (2176, d.w 111),
   (2177, d.w 112),
   (2178, d.w 113),
   (2179, d.w 114),
   (2180, d.w 115),
   (2181, d.w 116),
   (2182, d.w 117),
   (2183, d.w 118),
   (2184, d.w 119),
   (2185, d.w 120),
   (2186, d.w 121),
   (2187, d.w 122),
   (2188, d.w 123),
   (2189, d.w 124),
   (2190, d.w 125),
   (2191, d.w 126),
   (2192, d.w 127),
   (3945, joinValue (d.w 8) (d.w 9)),
   (3946, joinValue (d.w 10) (d.w 11)),
   (3947, joinValue (d.w 12) (d.w 13)),
   (3948, joinValue (d.w 14) (d.w 15)),
   (3949, joinValue (d.w 16) (d.w 17)),
   (3950, joinValue (d.w 18) (d.w 19)),
   (3951, joinValue (d.w 20) (d.w 21)),
   (3952, joinValue (d.w 22) (d.w 23)),
   (3953, joinValue (d.w 24) (d.w 25)),
   (3954, joinValue (d.w 26) (d.w 27)),
   (3955, joinValue (d.w 28) (d.w 29)),
   (3956, joinValue (d.w 30) (d.w 31)),
   (3957, joinValue (d.w 32) (d.w 33)),
   (3958, joinValue (d.w 34) (d.w 35)),
   (3959, joinValue (d.w 36) (d.w 37)),
   (3960, joinValue (d.w 38) (d.w 39)),
   (3961, joinValue (d.w 40) (d.w 41)),
   (3962, joinValue (d.w 42) (d.w 43)),
   (3963, joinValue (d.w 44) (d.w 45)),
   (3964, joinValue (d.w 46) (d.w 47)),
   (3965, joinValue (d.w 48) (d.w 49)),
   (3966, joinValue (d.w 50) (d.w 51)),
   (3967, joinValue (d.w 52) (d.w 53)),
   (3968, joinValue (d.w 54) (d.w 55)),
   (3969, joinValue (d.w 56) (d.w 57)),
   (3970, joinValue (d.w 58) (d.w 59)),
   (3971, joinValue (d.w 60) (d.w 61)),
   (3972, joinValue (d.w 62) (d.w 63)),
   (3973, joinValue (d.w 64) (d.w 65)),
   (3974, joinValue (d.w 66) (d.w 67)),
   (3975, joinValue (d.w 68) (d.w 69)),
   (3976, joinValue (d.w 70) (d.w 71)),
   (3977, joinValue (d.w 72) (d.w 73)),
   (3978, joinValue (d.w 74) (d.w 75)),
   (3979, joinValue (d.w 76) (d.w 77)),
   (3980, joinValue (d.w 78) (d.w 79)),
   (3981, joinValue (d.w 80) (d.w 81)),
   (3982, joinValue (d.w 82) (d.w 83)),
   (3983, joinValue (d.w 84) (d.w 85)),
   (3984, joinValue (d.w 86) (d.w 87)),
   (3985, joinValue (d.w 88) (d.w 89)),
   (3986, joinValue (d.w 90) (d.w 91)),
   (3987, joinValue (d.w 92) (d.w 93)),
   (3988, joinValue (d.w 94) (d.w 95)),
   (4005, joinValue (d.w 8) (d.w 9)),
   (4006, joinValue (d.w 10) (d.w 11)),
   (4007, joinValue (d.w 12) (d.w 13)),
   (4008, joinValue (d.w 14) (d.w 15)),
   (4009, joinValue (d.w 16) (d.w 17)),
   (4010, joinValue (d.w 18) (d.w 19)),
   (4011, joinValue (d.w 20) (d.w 21)),
   (4012, joinValue (d.w 22) (d.w 23)),
   (4013, joinValue (d.w 24) (d.w 25)),
   (4014, joinValue (d.w 26) (d.w 27)),
   (4015, joinValue (d.w 28) (d.w 29)),
   (4016, joinValue (d.w 30) (d.w 31)),
   (4017, joinValue (d.w 32) (d.w 33)),
   (4018, joinValue (d.w 34) (d.w 35)),
   (4019, joinValue (d.w 36) (d.w 37)),
   (4020, joinValue (d.w 38) (d.w 39)),
   (4021, joinValue (d.w 40) (d.w 41)),
   (4022, joinValue (d.w 42) (d.w 43)),
   (4023, joinValue (d.w 44) (d.w 45)),
   (4024, joinValue (d.w 46) (d.w 47)),
   (4025, joinValue (d.w 48) (d.w 49)),
   (4026, joinValue (d.w 50) (d.w 51)),
   (4027, joinValue (d.w 52) (d.w 53)),
   (4028, joinValue (d.w 54) (d.w 55)),
   (4029, joinValue (d.w 56) (d.w 57)),
   (4030, joinValue (d.w 58) (d.w 59)),
   (4031, joinValue (d.w 60) (d.w 61)),
   (4032, joinValue (d.w 62) (d.w 63)),
   (4033, joinValue (d.w 64) (d.w 65)),
   (4034, joinValue (d.w 66) (d.w 67)),
   (4035, joinValue (d.w 68) (d.w 69)),
   (4036, joinValue (d.w 70) (d.w 71)),
   (4037, joinValue (d.w 72) (d.w 73)),
   (4038, joinValue (d.w 74) (d.w 75)),
   (4039, joinValue (d.w 76) (d.w 77)),
   (4040, joinValue (d.w 78) (d.w 79)),
   (4041, joinValue (d.w 80) (d.w 81)),
   (4042, joinValue (d.w 82) (d.w 83)),
   (4043, joinValue (d.w 84) (d.w 85)),
   (4044, joinValue (d.w 86) (d.w 87)),
   (4045, joinValue (d.w 88) (d.w 89)),
   (4046, joinValue (d.w 90) (d.w 91)),
   (4047, joinValue (d.w 92) (d.w 93)),
   (4048, joinValue (d.w 94) (d.w 95)),
   (4049, joinValue (d.w 96) (d.w 97)),
   (4050, joinValue (d.w 98) (d.w 99)),
   (4051, joinValue (d.w 100) (d.w 101)),
   (4052, joinValue (d.w 102) (d.w 103)),
   (4053, joinValue (d.w 104) (d.w 105)),
   (4054, joinValue (d.w 106) (d.w 107)),
   (4055, joinValue (d.w 108) (d.w 109)),
   (4056, joinValue (d.w 110) (d.w 111)),
   (4057, joinValue (d.w 112) (d.w 113)),
   (4058, joinValue (d.w 114) (d.w 115)),
   (4059, joinValue (d.w 116) (d.w 117)),
   (4060, joinValue (d.w 118) (d.w 119)),
   (4061, joinValue (d.w 120) (d.w 121)),
   (4062, joinValue (d.w 122) (d.w 123)),
   (4063, joinValue (d.w 124) (d.w 125)),
   (4064, joinValue (d.w 126) (d.w 127)),
   (4103, joinValue (d.w 6) (d.w 7)),
   (4104, joinValue (d.w 4) (d.w 5)),
   (4105, joinValue (d.w 2) (d.w 3)),
   (4106, joinValue (d.w 0) (d.w 1)),
   (4485, joinValue (d.w 6) (d.w 7)),
   (4486, joinValue (d.w 4) (d.w 5)),
   (4487, joinValue (d.w 2) (d.w 3)),
   (4488, joinValue (d.w 0) (d.w 1)),
   (408, (p0V L d 0)),
   (409, (p0V L d 1)),
   (410, (p0V L d 2)),
   (411, (p0V L d 3)),
   (412, (p0V L d 4)),
   (413, (p0V L d 5)),
   (414, (p0V L d 6)),
   (415, (p0V L d 7)),
   (416, (p0V L d 8)),
   (417, (p0V L d 9)),
   (418, (p0V L d 10)),
   (419, (p0V L d 11)),
   (420, (p0V L d 12)),
   (421, (p0V L d 13)),
   (422, (p0V L d 14)),
   (423, (p0V L d 15)),
   (424, (p0V L d 16)),
   (425, (p0V L d 17)),
   (426, (p0V L d 18)),
   (427, (p0V L d 19)),
   (428, (p0V L d 20)),
   (429, (p0V L d 21)),
   (430, (p0V L d 22)),
   (431, (p0V L d 23)),
   (432, (p0V L d 24)),
   (433, (p0V L d 25)),
   (434, (p0V L d 26)),
   (435, (p0V L d 27)),
   (436, (p0V L d 28)),
   (437, (p0V L d 29)),
   (438, (p0V L d 30)),
   (439, (p0V L d 31)),
   (440, (p0V L d 32)),
   (441, (p0V L d 33)),
   (442, (p0V L d 34)),
   (443, (p0V L d 35)),
   (444, (p0V L d 36)),
   (445, (p0V L d 37)),
   (446, (p0V L d 42)),
   (447, (p0V L d 43)),
   (448, (p0V L d 44)),
   (449, (p0V L d 45)),
   (450, (p0V L d 46)),
   (451, (p0V L d 47)),
   (452, (p0V L d 52)),
   (453, (p0V L d 53)),
   (454, (p0V L d 54)),
   (455, (p0V L d 55)),
   (456, (p0V L d 56)),
   (457, (p0V L d 57)),
   (458, (p0V L d 62)),
   (459, (p0V L d 63)),
   (460, (p0V L d 64)),
   (461, (p0V L d 65)),
   (462, (p0V L d 66)),
   (463, (p0V L d 67)),
   (464, (p0V L d 68)),
   (465, (p0V L d 69)),
   (466, (p0V L d 74)),
   (467, (p0V L d 75)),
   (468, (p0V L d 76)),
   (469, (p0V L d 77)),
   (470, (p0V L d 78)),
   (471, (p0V L d 79)),
   (472, (p0V L d 84)),
   (473, (p0V L d 85)),
   (474, (p0V L d 86)),
   (475, (p0V L d 87)),
   (476, (p0V L d 88)),
   (477, (p0V L d 89)),
   (478, (p0V L d 94)),
   (479, (p0V L d 95)),
   (480, (p0V L d 96)),
   (481, (p0V L d 97)),
   (482, (p0V L d 98)),
   (483, (p0V L d 99)),
   (484, (p0V L d 100)),
   (485, (p0V L d 101)),
   (486, (p0V L d 102)),
   (487, (p0V L d 103)),
   (488, (p0V L d 104)),
   (489, (p0V L d 105)),
   (490, (p0V L d 106)),
   (491, (p0V L d 107)),
   (492, (p0V L d 108)),
   (493, (p0V L d 109)),
   (494, (p0V L d 110)),
   (495, (p0V L d 111)),
   (496, (p0V L d 112)),
   (497, (p0V L d 113)),
   (498, (p0V L d 114)),
   (499, (p0V L d 115)),
   (500, (p0V L d 116)),
   (501, (p0V L d 117)),
   (502, (p0V L d 118)),
   (503, (p0V L d 119)),
   (504, (p0V L d 120)),
   (505, (p0V L d 121)),
   (506, (p0V L d 122)),
   (507, (p0V L d 123)),
   (508, (p0V L d 124)),
   (509, (p0V L d 125)),
   (510, (p0V L d 126)),
   (511, (p0V L d 127)),
   (512, (mNV L d)),
   (513, (alphaV L d)),
   (514, (p1V L d 0)),
   (515, (p1V L d 1)),
   (516, (p1V L d 2)),
   (517, (p1V L d 3)),
   (518, (p1V L d 4)),
   (519, (p1V L d 5)),
   (520, (p1V L d 6)),
   (521, (p1V L d 7)),
   (522, (p1V L d 8)),
   (523, (p1V L d 9)),
   (524, (p1V L d 10)),
   (525, (p1V L d 11)),
   (526, (p1V L d 12)),
   (527, (p1V L d 13)),
   (528, (p1V L d 14)),
   (529, (p1V L d 15)),
   (530, (p1V L d 16)),
   (531, (p1V L d 17)),
   (532, (p1V L d 18)),
   (533, (p1V L d 19)),
   (534, (p1V L d 20)),
   (535, (p1V L d 21)),
   (536, (p1V L d 22)),
   (537, (p1V L d 23)),
   (538, (p1V L d 24)),
   (539, (p1V L d 25)),
   (540, (p1V L d 26)),
   (541, (p1V L d 27)),
   (542, (p1V L d 28)),
   (543, (p1V L d 29)),
   (544, (p1V L d 30)),
   (545, (p1V L d 31)),
   (546, (p1V L d 32)),
   (547, (p1V L d 33)),
   (548, (p1V L d 34)),
   (549, (p1V L d 35)),
   (550, (p1V L d 36)),
   (551, (p1V L d 37)),
   (552, (p1V L d 42)),
   (553, (p1V L d 43)),
   (554, (p1V L d 44)),
   (555, (p1V L d 45)),
   (556, (p1V L d 46)),
   (557, (p1V L d 47)),
   (558, (p1V L d 52)),
   (559, (p1V L d 53)),
   (560, (p1V L d 54)),
   (561, (p1V L d 55)),
   (562, (p1V L d 56)),
   (563, (p1V L d 57)),
   (564, (p1V L d 62)),
   (565, (p1V L d 63)),
   (566, (p1V L d 64)),
   (567, (p1V L d 65)),
   (568, (p1V L d 66)),
   (569, (p1V L d 67)),
   (570, (p1V L d 68)),
   (571, (p1V L d 69)),
   (572, (p1V L d 74)),
   (573, (p1V L d 75)),
   (574, (p1V L d 76)),
   (575, (p1V L d 77)),
   (576, (p1V L d 78)),
   (577, (p1V L d 79)),
   (578, (p1V L d 84)),
   (579, (p1V L d 85)),
   (580, (p1V L d 86)),
   (581, (p1V L d 87)),
   (582, (p1V L d 88)),
   (583, (p1V L d 89)),
   (584, (p1V L d 94)),
   (585, (p1V L d 95)),
   (586, (p1V L d 96)),
   (587, (p1V L d 97)),
   (588, (p1V L d 98)),
   (589, (p1V L d 99)),
   (590, (p1V L d 100)),
   (591, (p1V L d 101)),
   (592, (p1V L d 102)),
   (593, (p1V L d 103)),
   (594, (p1V L d 104)),
   (595, (p1V L d 105)),
   (596, (p1V L d 106)),
   (597, (p1V L d 107)),
   (598, (p1V L d 108)),
   (599, (p1V L d 109)),
   (600, (p1V L d 110)),
   (601, (p1V L d 111)),
   (602, (p1V L d 112)),
   (603, (p1V L d 113)),
   (604, (p1V L d 114)),
   (605, (p1V L d 115)),
   (606, (p1V L d 116)),
   (607, (p1V L d 117)),
   (608, (p1V L d 118)),
   (609, (p1V L d 119)),
   (610, (p1V L d 120)),
   (611, (p1V L d 121)),
   (612, (p1V L d 122)),
   (613, (p1V L d 123)),
   (614, (p1V L d 124)),
   (615, (p1V L d 125)),
   (616, (p1V L d 126)),
   (617, (p1V L d 127)),
   (1018, (p0V L d 38)),
   (1021, (p0V L d 39)),
   (1024, (p0V L d 40)),
   (1027, (p0V L d 41)),
   (1030, (p0V L d 48)),
   (1033, (p0V L d 49)),
   (1036, (p0V L d 50)),
   (1039, (p0V L d 51)),
   (1042, (p0V L d 58)),
   (1045, (p0V L d 59)),
   (1048, (p0V L d 60)),
   (1051, (p0V L d 61)),
   (1054, (p0V L d 70)),
   (1057, (p0V L d 71)),
   (1060, (p0V L d 72)),
   (1063, (p0V L d 73)),
   (1066, (p0V L d 80)),
   (1069, (p0V L d 81)),
   (1072, (p0V L d 82)),
   (1075, (p0V L d 83)),
   (1078, (p0V L d 90)),
   (1081, (p0V L d 91)),
   (1084, (p0V L d 92)),
   (1087, (p0V L d 93)),
   (1907, (splitValue 64 (joinValue (cvtV (p0V L d 29) (p0V L d 28)) (cvtV (p0V L d 31) (p0V L d
     30)))).1),
   (1908, (splitValue 64 (joinValue (cvtV (p0V L d 29) (p0V L d 28)) (cvtV (p0V L d 31) (p0V L d
     30)))).2),
   (1909, (splitValue 64 (joinValue (cvtV (p0V L d 25) (p0V L d 24)) (cvtV (p0V L d 27) (p0V L d
     26)))).1),
   (1910, (splitValue 64 (joinValue (cvtV (p0V L d 25) (p0V L d 24)) (cvtV (p0V L d 27) (p0V L d
     26)))).2),
   (1911, (splitValue 64 (joinValue (cvtV (p0V L d 21) (p0V L d 20)) (cvtV (p0V L d 23) (p0V L d
     22)))).1),
   (1912, (splitValue 64 (joinValue (cvtV (p0V L d 21) (p0V L d 20)) (cvtV (p0V L d 23) (p0V L d
     22)))).2),
   (1913, (splitValue 64 (joinValue (cvtV (p0V L d 17) (p0V L d 16)) (cvtV (p0V L d 19) (p0V L d
     18)))).1),
   (1914, (splitValue 64 (joinValue (cvtV (p0V L d 17) (p0V L d 16)) (cvtV (p0V L d 19) (p0V L d
     18)))).2),
   (1915, (splitValue 64 (joinValue (cvtV (p0V L d 13) (p0V L d 12)) (cvtV (p0V L d 15) (p0V L d
     14)))).1),
   (1916, (splitValue 64 (joinValue (cvtV (p0V L d 13) (p0V L d 12)) (cvtV (p0V L d 15) (p0V L d
     14)))).2),
   (1917, (splitValue 64 (joinValue (cvtV (p0V L d 9) (p0V L d 8)) (cvtV (p0V L d 11) (p0V L d
     10)))).1),
   (1918, (splitValue 64 (joinValue (cvtV (p0V L d 9) (p0V L d 8)) (cvtV (p0V L d 11) (p0V L d
     10)))).2),
   (1919, (splitValue 64 (joinValue (cvtV (p0V L d 5) (p0V L d 4)) (cvtV (p0V L d 7) (p0V L d
     6)))).1),
   (1920, (splitValue 64 (joinValue (cvtV (p0V L d 5) (p0V L d 4)) (cvtV (p0V L d 7) (p0V L d
     6)))).2),
   (1921, (splitValue 64 (joinValue (cvtV (p0V L d 1) (p0V L d 0)) (cvtV (p0V L d 3) (p0V L d
     2)))).1),
   (1922, (splitValue 64 (joinValue (cvtV (p0V L d 1) (p0V L d 0)) (cvtV (p0V L d 3) (p0V L d
     2)))).2),
   (1923, (splitValue 64 (joinValue (cvtV (p0V L d 49) (p0V L d 48)) (cvtV (p0V L d 51) (p0V L d
     50)))).1),
   (1924, (splitValue 64 (joinValue (cvtV (p0V L d 49) (p0V L d 48)) (cvtV (p0V L d 51) (p0V L d
     50)))).2),
   (1925, (splitValue 64 (joinValue (cvtV (p0V L d 61) (p0V L d 60)) (cvtV (p0V L d 63) (p0V L d
     62)))).1),
   (1926, (splitValue 64 (joinValue (cvtV (p0V L d 61) (p0V L d 60)) (cvtV (p0V L d 63) (p0V L d
     62)))).2),
   (1927, (splitValue 64 (joinValue (cvtV (p0V L d 57) (p0V L d 56)) (cvtV (p0V L d 59) (p0V L d
     58)))).1),
   (1928, (splitValue 64 (joinValue (cvtV (p0V L d 57) (p0V L d 56)) (cvtV (p0V L d 59) (p0V L d
     58)))).2),
   (1929, (splitValue 64 (joinValue (cvtV (p0V L d 41) (p0V L d 40)) (cvtV (p0V L d 43) (p0V L d
     42)))).1),
   (1930, (splitValue 64 (joinValue (cvtV (p0V L d 41) (p0V L d 40)) (cvtV (p0V L d 43) (p0V L d
     42)))).2),
   (1931, (splitValue 64 (joinValue (cvtV (p0V L d 37) (p0V L d 36)) (cvtV (p0V L d 39) (p0V L d
     38)))).1),
   (1932, (splitValue 64 (joinValue (cvtV (p0V L d 37) (p0V L d 36)) (cvtV (p0V L d 39) (p0V L d
     38)))).2),
   (1933, (splitValue 64 (joinValue (cvtV (p0V L d 53) (p0V L d 52)) (cvtV (p0V L d 55) (p0V L d
     54)))).1),
   (1934, (splitValue 64 (joinValue (cvtV (p0V L d 53) (p0V L d 52)) (cvtV (p0V L d 55) (p0V L d
     54)))).2),
   (1935, (splitValue 64 (joinValue (cvtV (p0V L d 45) (p0V L d 44)) (cvtV (p0V L d 47) (p0V L d
     46)))).1),
   (1936, (splitValue 64 (joinValue (cvtV (p0V L d 45) (p0V L d 44)) (cvtV (p0V L d 47) (p0V L d
     46)))).2),
   (1937, (splitValue 64 (joinValue (cvtV (p0V L d 33) (p0V L d 32)) (cvtV (p0V L d 35) (p0V L d
     34)))).1),
   (1938, (splitValue 64 (joinValue (cvtV (p0V L d 33) (p0V L d 32)) (cvtV (p0V L d 35) (p0V L d
     34)))).2),
   (1939, (splitValue 64 (joinValue (cvtV (p0V L d 81) (p0V L d 80)) (cvtV (p0V L d 83) (p0V L d
     82)))).1),
   (1940, (splitValue 64 (joinValue (cvtV (p0V L d 81) (p0V L d 80)) (cvtV (p0V L d 83) (p0V L d
     82)))).2),
   (1941, (splitValue 64 (joinValue (cvtV (p0V L d 93) (p0V L d 92)) (cvtV (p0V L d 95) (p0V L d
     94)))).1),
   (1942, (splitValue 64 (joinValue (cvtV (p0V L d 93) (p0V L d 92)) (cvtV (p0V L d 95) (p0V L d
     94)))).2),
   (1943, (splitValue 64 (joinValue (cvtV (p0V L d 89) (p0V L d 88)) (cvtV (p0V L d 91) (p0V L d
     90)))).1),
   (1944, (splitValue 64 (joinValue (cvtV (p0V L d 89) (p0V L d 88)) (cvtV (p0V L d 91) (p0V L d
     90)))).2),
   (1945, (splitValue 64 (joinValue (cvtV (p0V L d 73) (p0V L d 72)) (cvtV (p0V L d 75) (p0V L d
     74)))).1),
   (1946, (splitValue 64 (joinValue (cvtV (p0V L d 73) (p0V L d 72)) (cvtV (p0V L d 75) (p0V L d
     74)))).2),
   (1947, (splitValue 64 (joinValue (cvtV (p0V L d 69) (p0V L d 68)) (cvtV (p0V L d 71) (p0V L d
     70)))).1),
   (1948, (splitValue 64 (joinValue (cvtV (p0V L d 69) (p0V L d 68)) (cvtV (p0V L d 71) (p0V L d
     70)))).2),
   (1949, (splitValue 64 (joinValue (cvtV (p0V L d 85) (p0V L d 84)) (cvtV (p0V L d 87) (p0V L d
     86)))).1),
   (1950, (splitValue 64 (joinValue (cvtV (p0V L d 85) (p0V L d 84)) (cvtV (p0V L d 87) (p0V L d
     86)))).2),
   (1951, (splitValue 64 (joinValue (cvtV (p0V L d 77) (p0V L d 76)) (cvtV (p0V L d 79) (p0V L d
     78)))).1),
   (1952, (splitValue 64 (joinValue (cvtV (p0V L d 77) (p0V L d 76)) (cvtV (p0V L d 79) (p0V L d
     78)))).2),
   (1953, (splitValue 64 (joinValue (cvtV (p0V L d 65) (p0V L d 64)) (cvtV (p0V L d 67) (p0V L d
     66)))).1),
   (1954, (splitValue 64 (joinValue (cvtV (p0V L d 65) (p0V L d 64)) (cvtV (p0V L d 67) (p0V L d
     66)))).2),
   (1956, (splitValue 64 (joinValue (cvtV (p0V L d 125) (p0V L d 124)) (cvtV (p0V L d 127) (p0V L
     d 126)))).1),
   (1957, (splitValue 64 (joinValue (cvtV (p0V L d 125) (p0V L d 124)) (cvtV (p0V L d 127) (p0V L
     d 126)))).2),
   (1958, (splitValue 64 (joinValue (cvtV (p0V L d 121) (p0V L d 120)) (cvtV (p0V L d 123) (p0V L
     d 122)))).1),
   (1959, (splitValue 64 (joinValue (cvtV (p0V L d 121) (p0V L d 120)) (cvtV (p0V L d 123) (p0V L
     d 122)))).2),
   (1960, (splitValue 64 (joinValue (cvtV (p0V L d 117) (p0V L d 116)) (cvtV (p0V L d 119) (p0V L
     d 118)))).1),
   (1961, (splitValue 64 (joinValue (cvtV (p0V L d 117) (p0V L d 116)) (cvtV (p0V L d 119) (p0V L
     d 118)))).2),
   (1962, (splitValue 64 (joinValue (cvtV (p0V L d 113) (p0V L d 112)) (cvtV (p0V L d 115) (p0V L
     d 114)))).1),
   (1963, (splitValue 64 (joinValue (cvtV (p0V L d 113) (p0V L d 112)) (cvtV (p0V L d 115) (p0V L
     d 114)))).2),
   (1964, (splitValue 64 (joinValue (cvtV (p0V L d 109) (p0V L d 108)) (cvtV (p0V L d 111) (p0V L
     d 110)))).1),
   (1965, (splitValue 64 (joinValue (cvtV (p0V L d 109) (p0V L d 108)) (cvtV (p0V L d 111) (p0V L
     d 110)))).2),
   (1966, (splitValue 64 (joinValue (cvtV (p0V L d 105) (p0V L d 104)) (cvtV (p0V L d 107) (p0V L
     d 106)))).1),
   (1967, (splitValue 64 (joinValue (cvtV (p0V L d 105) (p0V L d 104)) (cvtV (p0V L d 107) (p0V L
     d 106)))).2),
   (1968, (splitValue 64 (joinValue (cvtV (p0V L d 101) (p0V L d 100)) (cvtV (p0V L d 103) (p0V L
     d 102)))).1),
   (1969, (splitValue 64 (joinValue (cvtV (p0V L d 101) (p0V L d 100)) (cvtV (p0V L d 103) (p0V L
     d 102)))).2),
   (1970, (splitValue 64 (joinValue (cvtV (p0V L d 97) (p0V L d 96)) (cvtV (p0V L d 99) (p0V L d
     98)))).1),
   (1971, (splitValue 64 (joinValue (cvtV (p0V L d 97) (p0V L d 96)) (cvtV (p0V L d 99) (p0V L d
     98)))).2),
   (1981, (p1V L d 38)),
   (1984, (p1V L d 39)),
   (1987, (p1V L d 40)),
   (1990, (p1V L d 41)),
   (1993, (p1V L d 48)),
   (1996, (p1V L d 49)),
   (1999, (p1V L d 50)),
   (2002, (p1V L d 51)),
   (2005, (p1V L d 58)),
   (2008, (p1V L d 59)),
   (2011, (p1V L d 60)),
   (2014, (p1V L d 61)),
   (2017, (p1V L d 70)),
   (2020, (p1V L d 71)),
   (2023, (p1V L d 72)),
   (2026, (p1V L d 73)),
   (2029, (p1V L d 80)),
   (2032, (p1V L d 81)),
   (2035, (p1V L d 82)),
   (2038, (p1V L d 83)),
   (2041, (p1V L d 90)),
   (2044, (p1V L d 91)),
   (2047, (p1V L d 92)),
   (2050, (p1V L d 93)),
   (2391, (mExpV L d)),
   (2620, (splitValue 64 (joinValue (cvtV (p1V L d 29) (p1V L d 28)) (cvtV (p1V L d 31) (p1V L d
     30)))).1),
   (2621, (splitValue 64 (joinValue (cvtV (p1V L d 29) (p1V L d 28)) (cvtV (p1V L d 31) (p1V L d
     30)))).2),
   (2622, (splitValue 64 (joinValue (cvtV (p1V L d 25) (p1V L d 24)) (cvtV (p1V L d 27) (p1V L d
     26)))).1),
   (2623, (splitValue 64 (joinValue (cvtV (p1V L d 25) (p1V L d 24)) (cvtV (p1V L d 27) (p1V L d
     26)))).2),
   (2624, (splitValue 64 (joinValue (cvtV (p1V L d 21) (p1V L d 20)) (cvtV (p1V L d 23) (p1V L d
     22)))).1),
   (2625, (splitValue 64 (joinValue (cvtV (p1V L d 21) (p1V L d 20)) (cvtV (p1V L d 23) (p1V L d
     22)))).2),
   (2626, (splitValue 64 (joinValue (cvtV (p1V L d 17) (p1V L d 16)) (cvtV (p1V L d 19) (p1V L d
     18)))).1),
   (2627, (splitValue 64 (joinValue (cvtV (p1V L d 17) (p1V L d 16)) (cvtV (p1V L d 19) (p1V L d
     18)))).2),
   (2628, (splitValue 64 (joinValue (cvtV (p1V L d 13) (p1V L d 12)) (cvtV (p1V L d 15) (p1V L d
     14)))).1),
   (2629, (splitValue 64 (joinValue (cvtV (p1V L d 13) (p1V L d 12)) (cvtV (p1V L d 15) (p1V L d
     14)))).2),
   (2630, (splitValue 64 (joinValue (cvtV (p1V L d 9) (p1V L d 8)) (cvtV (p1V L d 11) (p1V L d
     10)))).1),
   (2631, (splitValue 64 (joinValue (cvtV (p1V L d 9) (p1V L d 8)) (cvtV (p1V L d 11) (p1V L d
     10)))).2),
   (2632, (splitValue 64 (joinValue (cvtV (p1V L d 5) (p1V L d 4)) (cvtV (p1V L d 7) (p1V L d
     6)))).1),
   (2633, (splitValue 64 (joinValue (cvtV (p1V L d 5) (p1V L d 4)) (cvtV (p1V L d 7) (p1V L d
     6)))).2),
   (2634, (splitValue 64 (joinValue (cvtV (p1V L d 1) (p1V L d 0)) (cvtV (p1V L d 3) (p1V L d
     2)))).1),
   (2635, (splitValue 64 (joinValue (cvtV (p1V L d 1) (p1V L d 0)) (cvtV (p1V L d 3) (p1V L d
     2)))).2),
   (2636, (splitValue 64 (joinValue (cvtV (p1V L d 49) (p1V L d 48)) (cvtV (p1V L d 51) (p1V L d
     50)))).1),
   (2637, (splitValue 64 (joinValue (cvtV (p1V L d 49) (p1V L d 48)) (cvtV (p1V L d 51) (p1V L d
     50)))).2),
   (2638, (splitValue 64 (joinValue (cvtV (p1V L d 61) (p1V L d 60)) (cvtV (p1V L d 63) (p1V L d
     62)))).1),
   (2639, (splitValue 64 (joinValue (cvtV (p1V L d 61) (p1V L d 60)) (cvtV (p1V L d 63) (p1V L d
     62)))).2),
   (2640, (splitValue 64 (joinValue (cvtV (p1V L d 57) (p1V L d 56)) (cvtV (p1V L d 59) (p1V L d
     58)))).1),
   (2641, (splitValue 64 (joinValue (cvtV (p1V L d 57) (p1V L d 56)) (cvtV (p1V L d 59) (p1V L d
     58)))).2),
   (2642, (splitValue 64 (joinValue (cvtV (p1V L d 41) (p1V L d 40)) (cvtV (p1V L d 43) (p1V L d
     42)))).1),
   (2643, (splitValue 64 (joinValue (cvtV (p1V L d 41) (p1V L d 40)) (cvtV (p1V L d 43) (p1V L d
     42)))).2),
   (2644, (splitValue 64 (joinValue (cvtV (p1V L d 37) (p1V L d 36)) (cvtV (p1V L d 39) (p1V L d
     38)))).1),
   (2645, (splitValue 64 (joinValue (cvtV (p1V L d 37) (p1V L d 36)) (cvtV (p1V L d 39) (p1V L d
     38)))).2),
   (2646, (splitValue 64 (joinValue (cvtV (p1V L d 53) (p1V L d 52)) (cvtV (p1V L d 55) (p1V L d
     54)))).1),
   (2647, (splitValue 64 (joinValue (cvtV (p1V L d 53) (p1V L d 52)) (cvtV (p1V L d 55) (p1V L d
     54)))).2),
   (2648, (splitValue 64 (joinValue (cvtV (p1V L d 45) (p1V L d 44)) (cvtV (p1V L d 47) (p1V L d
     46)))).1),
   (2649, (splitValue 64 (joinValue (cvtV (p1V L d 45) (p1V L d 44)) (cvtV (p1V L d 47) (p1V L d
     46)))).2),
   (2650, (splitValue 64 (joinValue (cvtV (p1V L d 33) (p1V L d 32)) (cvtV (p1V L d 35) (p1V L d
     34)))).1),
   (2651, (splitValue 64 (joinValue (cvtV (p1V L d 33) (p1V L d 32)) (cvtV (p1V L d 35) (p1V L d
     34)))).2),
   (2652, (splitValue 64 (joinValue (cvtV (p1V L d 81) (p1V L d 80)) (cvtV (p1V L d 83) (p1V L d
     82)))).1),
   (2653, (splitValue 64 (joinValue (cvtV (p1V L d 81) (p1V L d 80)) (cvtV (p1V L d 83) (p1V L d
     82)))).2),
   (2654, (splitValue 64 (joinValue (cvtV (p1V L d 93) (p1V L d 92)) (cvtV (p1V L d 95) (p1V L d
     94)))).1),
   (2655, (splitValue 64 (joinValue (cvtV (p1V L d 93) (p1V L d 92)) (cvtV (p1V L d 95) (p1V L d
     94)))).2),
   (2656, (splitValue 64 (joinValue (cvtV (p1V L d 89) (p1V L d 88)) (cvtV (p1V L d 91) (p1V L d
     90)))).1),
   (2657, (splitValue 64 (joinValue (cvtV (p1V L d 89) (p1V L d 88)) (cvtV (p1V L d 91) (p1V L d
     90)))).2),
   (2658, (splitValue 64 (joinValue (cvtV (p1V L d 73) (p1V L d 72)) (cvtV (p1V L d 75) (p1V L d
     74)))).1),
   (2659, (splitValue 64 (joinValue (cvtV (p1V L d 73) (p1V L d 72)) (cvtV (p1V L d 75) (p1V L d
     74)))).2),
   (2660, (splitValue 64 (joinValue (cvtV (p1V L d 69) (p1V L d 68)) (cvtV (p1V L d 71) (p1V L d
     70)))).1),
   (2661, (splitValue 64 (joinValue (cvtV (p1V L d 69) (p1V L d 68)) (cvtV (p1V L d 71) (p1V L d
     70)))).2),
   (2662, (splitValue 64 (joinValue (cvtV (p1V L d 85) (p1V L d 84)) (cvtV (p1V L d 87) (p1V L d
     86)))).1),
   (2663, (splitValue 64 (joinValue (cvtV (p1V L d 85) (p1V L d 84)) (cvtV (p1V L d 87) (p1V L d
     86)))).2),
   (2664, (splitValue 64 (joinValue (cvtV (p1V L d 77) (p1V L d 76)) (cvtV (p1V L d 79) (p1V L d
     78)))).1),
   (2665, (splitValue 64 (joinValue (cvtV (p1V L d 77) (p1V L d 76)) (cvtV (p1V L d 79) (p1V L d
     78)))).2),
   (2666, (splitValue 64 (joinValue (cvtV (p1V L d 65) (p1V L d 64)) (cvtV (p1V L d 67) (p1V L d
     66)))).1),
   (2667, (splitValue 64 (joinValue (cvtV (p1V L d 65) (p1V L d 64)) (cvtV (p1V L d 67) (p1V L d
     66)))).2),
   (2669, (splitValue 64 (joinValue (cvtV (p1V L d 125) (p1V L d 124)) (cvtV (p1V L d 127) (p1V L
     d 126)))).1),
   (2670, (splitValue 64 (joinValue (cvtV (p1V L d 125) (p1V L d 124)) (cvtV (p1V L d 127) (p1V L
     d 126)))).2),
   (2671, (splitValue 64 (joinValue (cvtV (p1V L d 121) (p1V L d 120)) (cvtV (p1V L d 123) (p1V L
     d 122)))).1),
   (2672, (splitValue 64 (joinValue (cvtV (p1V L d 121) (p1V L d 120)) (cvtV (p1V L d 123) (p1V L
     d 122)))).2),
   (2673, (splitValue 64 (joinValue (cvtV (p1V L d 117) (p1V L d 116)) (cvtV (p1V L d 119) (p1V L
     d 118)))).1),
   (2674, (splitValue 64 (joinValue (cvtV (p1V L d 117) (p1V L d 116)) (cvtV (p1V L d 119) (p1V L
     d 118)))).2),
   (2675, (splitValue 64 (joinValue (cvtV (p1V L d 113) (p1V L d 112)) (cvtV (p1V L d 115) (p1V L
     d 114)))).1),
   (2676, (splitValue 64 (joinValue (cvtV (p1V L d 113) (p1V L d 112)) (cvtV (p1V L d 115) (p1V L
     d 114)))).2),
   (2677, (splitValue 64 (joinValue (cvtV (p1V L d 109) (p1V L d 108)) (cvtV (p1V L d 111) (p1V L
     d 110)))).1),
   (2678, (splitValue 64 (joinValue (cvtV (p1V L d 109) (p1V L d 108)) (cvtV (p1V L d 111) (p1V L
     d 110)))).2),
   (2679, (splitValue 64 (joinValue (cvtV (p1V L d 105) (p1V L d 104)) (cvtV (p1V L d 107) (p1V L
     d 106)))).1),
   (2680, (splitValue 64 (joinValue (cvtV (p1V L d 105) (p1V L d 104)) (cvtV (p1V L d 107) (p1V L
     d 106)))).2),
   (2681, (splitValue 64 (joinValue (cvtV (p1V L d 101) (p1V L d 100)) (cvtV (p1V L d 103) (p1V L
     d 102)))).1),
   (2682, (splitValue 64 (joinValue (cvtV (p1V L d 101) (p1V L d 100)) (cvtV (p1V L d 103) (p1V L
     d 102)))).2),
   (2683, (splitValue 64 (joinValue (cvtV (p1V L d 97) (p1V L d 96)) (cvtV (p1V L d 99) (p1V L d
     98)))).1),
   (2684, (splitValue 64 (joinValue (cvtV (p1V L d 97) (p1V L d 96)) (cvtV (p1V L d 99) (p1V L d
     98)))).2),
   (4292, (joinValue (cvtV (p0V L d 49) (p0V L d 48)) (cvtV (p0V L d 51) (p0V L d 50)))),
   (4293, (joinValue (cvtV (p0V L d 37) (p0V L d 36)) (cvtV (p0V L d 39) (p0V L d 38)))),
   (4294, (joinValue (cvtV (p0V L d 41) (p0V L d 40)) (cvtV (p0V L d 43) (p0V L d 42)))),
   (4295, (joinValue (cvtV (p0V L d 57) (p0V L d 56)) (cvtV (p0V L d 59) (p0V L d 58)))),
   (4296, (joinValue (cvtV (p0V L d 61) (p0V L d 60)) (cvtV (p0V L d 63) (p0V L d 62)))),
   (4297, (joinValue (cvtV (p0V L d 33) (p0V L d 32)) (cvtV (p0V L d 35) (p0V L d 34)))),
   (4298, (joinValue (cvtV (p0V L d 45) (p0V L d 44)) (cvtV (p0V L d 47) (p0V L d 46)))),
   (4299, (joinValue (cvtV (p0V L d 53) (p0V L d 52)) (cvtV (p0V L d 55) (p0V L d 54)))),
   (4342, (joinValue (cvtV (p0V L d 81) (p0V L d 80)) (cvtV (p0V L d 83) (p0V L d 82)))),
   (4343, (joinValue (cvtV (p0V L d 69) (p0V L d 68)) (cvtV (p0V L d 71) (p0V L d 70)))),
   (4344, (joinValue (cvtV (p0V L d 73) (p0V L d 72)) (cvtV (p0V L d 75) (p0V L d 74)))),
   (4345, (joinValue (cvtV (p0V L d 89) (p0V L d 88)) (cvtV (p0V L d 91) (p0V L d 90)))),
   (4346, (joinValue (cvtV (p0V L d 93) (p0V L d 92)) (cvtV (p0V L d 95) (p0V L d 94)))),
   (4347, (joinValue (cvtV (p0V L d 65) (p0V L d 64)) (cvtV (p0V L d 67) (p0V L d 66)))),
   (4348, (joinValue (cvtV (p0V L d 77) (p0V L d 76)) (cvtV (p0V L d 79) (p0V L d 78)))),
   (4349, (joinValue (cvtV (p0V L d 85) (p0V L d 84)) (cvtV (p0V L d 87) (p0V L d 86)))),
   (4350, (joinValue (cvtV (p0V L d 97) (p0V L d 96)) (cvtV (p0V L d 99) (p0V L d 98)))),
   (4351, (joinValue (cvtV (p0V L d 101) (p0V L d 100)) (cvtV (p0V L d 103) (p0V L d 102)))),
   (4352, (joinValue (cvtV (p0V L d 105) (p0V L d 104)) (cvtV (p0V L d 107) (p0V L d 106)))),
   (4353, (joinValue (cvtV (p0V L d 109) (p0V L d 108)) (cvtV (p0V L d 111) (p0V L d 110)))),
   (4354, (joinValue (cvtV (p0V L d 113) (p0V L d 112)) (cvtV (p0V L d 115) (p0V L d 114)))),
   (4355, (joinValue (cvtV (p0V L d 117) (p0V L d 116)) (cvtV (p0V L d 119) (p0V L d 118)))),
   (4356, (joinValue (cvtV (p0V L d 121) (p0V L d 120)) (cvtV (p0V L d 123) (p0V L d 122)))),
   (4357, (joinValue (cvtV (p0V L d 125) (p0V L d 124)) (cvtV (p0V L d 127) (p0V L d 126)))),
   (4610, (joinValue (cvtV (p1V L d 49) (p1V L d 48)) (cvtV (p1V L d 51) (p1V L d 50)))),
   (4611, (joinValue (cvtV (p1V L d 37) (p1V L d 36)) (cvtV (p1V L d 39) (p1V L d 38)))),
   (4612, (joinValue (cvtV (p1V L d 41) (p1V L d 40)) (cvtV (p1V L d 43) (p1V L d 42)))),
   (4613, (joinValue (cvtV (p1V L d 57) (p1V L d 56)) (cvtV (p1V L d 59) (p1V L d 58)))),
   (4614, (joinValue (cvtV (p1V L d 61) (p1V L d 60)) (cvtV (p1V L d 63) (p1V L d 62)))),
   (4615, (joinValue (cvtV (p1V L d 33) (p1V L d 32)) (cvtV (p1V L d 35) (p1V L d 34)))),
   (4616, (joinValue (cvtV (p1V L d 45) (p1V L d 44)) (cvtV (p1V L d 47) (p1V L d 46)))),
   (4617, (joinValue (cvtV (p1V L d 53) (p1V L d 52)) (cvtV (p1V L d 55) (p1V L d 54)))),
   (4660, (joinValue (cvtV (p1V L d 81) (p1V L d 80)) (cvtV (p1V L d 83) (p1V L d 82)))),
   (4661, (joinValue (cvtV (p1V L d 69) (p1V L d 68)) (cvtV (p1V L d 71) (p1V L d 70)))),
   (4662, (joinValue (cvtV (p1V L d 73) (p1V L d 72)) (cvtV (p1V L d 75) (p1V L d 74)))),
   (4663, (joinValue (cvtV (p1V L d 89) (p1V L d 88)) (cvtV (p1V L d 91) (p1V L d 90)))),
   (4664, (joinValue (cvtV (p1V L d 93) (p1V L d 92)) (cvtV (p1V L d 95) (p1V L d 94)))),
   (4665, (joinValue (cvtV (p1V L d 65) (p1V L d 64)) (cvtV (p1V L d 67) (p1V L d 66)))),
   (4666, (joinValue (cvtV (p1V L d 77) (p1V L d 76)) (cvtV (p1V L d 79) (p1V L d 78)))),
   (4667, (joinValue (cvtV (p1V L d 85) (p1V L d 84)) (cvtV (p1V L d 87) (p1V L d 86)))),
   (4668, (joinValue (cvtV (p1V L d 97) (p1V L d 96)) (cvtV (p1V L d 99) (p1V L d 98)))),
   (4669, (joinValue (cvtV (p1V L d 101) (p1V L d 100)) (cvtV (p1V L d 103) (p1V L d 102)))),
   (4670, (joinValue (cvtV (p1V L d 105) (p1V L d 104)) (cvtV (p1V L d 107) (p1V L d 106)))),
   (4671, (joinValue (cvtV (p1V L d 109) (p1V L d 108)) (cvtV (p1V L d 111) (p1V L d 110)))),
   (4672, (joinValue (cvtV (p1V L d 113) (p1V L d 112)) (cvtV (p1V L d 115) (p1V L d 114)))),
   (4673, (joinValue (cvtV (p1V L d 117) (p1V L d 116)) (cvtV (p1V L d 119) (p1V L d 118)))),
   (4674, (joinValue (cvtV (p1V L d 121) (p1V L d 120)) (cvtV (p1V L d 123) (p1V L d 122)))),
   (4675, (joinValue (cvtV (p1V L d 125) (p1V L d 124)) (cvtV (p1V L d 127) (p1V L d 126))))]

/-- The destination registers of load `c` of the first tile (`lp = false`) or a loop tile. -/
@[expose] def ldRegs : Bool → Nat → List Nat
  | false, 0 => [1102, 1103, 1104, 1105, 1106, 1107, 1108, 1109, 1110, 1111, 1112, 1113, 1114, 1115,
    1116, 1117, 1118, 1119, 1120, 1121, 1122, 1123, 1124, 1125, 1126, 1127, 1128, 1129, 1130, 1131,
    1132, 1133]
  | false, 1 => [1134, 1135, 1136, 1137, 1138, 1139, 1140, 1141, 1142, 1143, 1144, 1145, 1146, 1147,
    1148, 1149, 1150, 1151, 1152, 1153, 1154, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163,
    1164, 1165]
  | false, 2 => [1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179,
    1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195,
    1196, 1197]
  | false, 3 => [1198, 1199, 1200, 1201, 1202, 1203, 1204, 1205, 1206, 1207, 1208, 1209, 1210, 1211,
    1212, 1213, 1214, 1215, 1216, 1217, 1218, 1219, 1220, 1221, 1222, 1223, 1224, 1225, 1226, 1227,
    1228, 1229]
  | true, 0 => [2065, 2066, 2067, 2068, 2069, 2070, 2071, 2072, 2073, 2074, 2075, 2076, 2077, 2078,
    2079, 2080, 2081, 2082, 2083, 2084, 2085, 2086, 2087, 2088, 2089, 2090, 2091, 2092, 2093, 2094,
    2095, 2096]
  | true, 1 => [2097, 2098, 2099, 2100, 2101, 2102, 2103, 2104, 2105, 2106, 2107, 2108, 2109, 2110,
    2111, 2112, 2113, 2114, 2115, 2116, 2117, 2118, 2119, 2120, 2121, 2122, 2123, 2124, 2125, 2126,
    2127, 2128]
  | true, 2 => [2129, 2130, 2131, 2132, 2133, 2134, 2135, 2136, 2137, 2138, 2139, 2140, 2141, 2142,
    2143, 2144, 2145, 2146, 2147, 2148, 2149, 2150, 2151, 2152, 2153, 2154, 2155, 2156, 2157, 2158,
    2159, 2160]
  | true, 3 => [2161, 2162, 2163, 2164, 2165, 2166, 2167, 2168, 2169, 2170, 2171, 2172, 2173, 2174,
    2175, 2176, 2177, 2178, 2179, 2180, 2181, 2182, 2183, 2184, 2185, 2186, 2187, 2188, 2189, 2190,
    2191, 2192]
  | _, _ => []

/-- The value of register `r` at state `d`: the floating table (`b32 0` for any other register;
the conditions read only these). -/
@[expose] def valueOf (L : Launch) (_g : Nat) (d : D) (r : Nat) : Value :=
  ((floatCtrl L d ++ floatValues L d).lookup r).getD (b32 0)

/-! ## The runs that read the loaded words

A load may return any values (`Softmax.D.w`). The local runs that read them decide whether the
thread continues; the machine continues exactly when they accept the words:

* after the implicit wait of load `c < 3`, the sixteen packs of its words (`ldPacks`) need four
  bytes per word (`packsOk`);
* after the last load's wait, its packs and the row maximum: the first tile's unpacks, column
  selections and `max.f32` tree (`readsMax0_*`, from the checkpoints `exMax0_*`) and the test of
  the maximum against `-∞` (`max0T`), a loop tile's unpacks and `max.f32` chain
  (`readsMax1_2796`) and lazy rescale (`max1T`), each accepting its operands (`rCond`, `oCond`):
  `Max0Ok`, `Max1Ok`;
* after the named barrier of a tile, the exponentials (`exp0Pieces`, `exp1Pieces`): no
  instruction faults and the software `exp2`'s inputs read as numbers: `ExpOk0`, `ExpOk1`;
* after a statistics poll ending a tile, the row sum (`sum0Items`, `sum1Items`) and, in a loop
  trip, the move of the new reference maximum: `SumOk0`, `SumOk1` (`StatsOk`).

The read runs' tables are written by hand from the PTX, the outcome runs generated from it
(`SoftmaxRuns`); the theorems below are proved about the decoded program. -/

/-- The packs after load `c` of the first tile (`lp = false`) or a loop tile: `(d, a, b)` for
`mov.b64 d, {a, b}`. -/
@[expose] def ldPacks : Bool → Nat → List (Nat × Nat × Nat)
  | false, 0 =>
    [(3956, 1132, 1133), (3955, 1130, 1131), (3954, 1128, 1129), (3953, 1126, 1127),
     (3952, 1124, 1125), (3951, 1122, 1123), (3950, 1120, 1121), (3949, 1118, 1119),
     (3948, 1116, 1117), (3947, 1114, 1115), (3946, 1112, 1113), (3945, 1110, 1111),
     (4103, 1108, 1109), (4104, 1106, 1107), (4105, 1104, 1105), (4106, 1102, 1103)]
  | false, 1 =>
    [(3972, 1164, 1165), (3971, 1162, 1163), (3970, 1160, 1161), (3969, 1158, 1159),
     (3968, 1156, 1157), (3967, 1154, 1155), (3966, 1152, 1153), (3965, 1150, 1151),
     (3964, 1148, 1149), (3963, 1146, 1147), (3962, 1144, 1145), (3961, 1142, 1143),
     (3960, 1140, 1141), (3959, 1138, 1139), (3958, 1136, 1137), (3957, 1134, 1135)]
  | false, 2 =>
    [(3988, 1196, 1197), (3987, 1194, 1195), (3986, 1192, 1193), (3985, 1190, 1191),
     (3984, 1188, 1189), (3983, 1186, 1187), (3982, 1184, 1185), (3981, 1182, 1183),
     (3980, 1180, 1181), (3979, 1178, 1179), (3978, 1176, 1177), (3977, 1174, 1175),
     (3976, 1172, 1173), (3975, 1170, 1171), (3974, 1168, 1169), (3973, 1166, 1167)]
  | false, 3 =>
    [(4004, 1228, 1229), (4003, 1226, 1227), (4002, 1224, 1225), (4001, 1222, 1223),
     (4000, 1220, 1221), (3999, 1218, 1219), (3998, 1216, 1217), (3997, 1214, 1215),
     (3996, 1212, 1213), (3995, 1210, 1211), (3994, 1208, 1209), (3993, 1206, 1207),
     (3992, 1204, 1205), (3991, 1202, 1203), (3990, 1200, 1201), (3989, 1198, 1199)]
  | true, 0 =>
    [(4016, 2095, 2096), (4015, 2093, 2094), (4014, 2091, 2092), (4013, 2089, 2090),
     (4012, 2087, 2088), (4011, 2085, 2086), (4010, 2083, 2084), (4009, 2081, 2082),
     (4008, 2079, 2080), (4007, 2077, 2078), (4006, 2075, 2076), (4005, 2073, 2074),
     (4485, 2071, 2072), (4486, 2069, 2070), (4487, 2067, 2068), (4488, 2065, 2066)]
  | true, 1 =>
    [(4032, 2127, 2128), (4031, 2125, 2126), (4030, 2123, 2124), (4029, 2121, 2122),
     (4028, 2119, 2120), (4027, 2117, 2118), (4026, 2115, 2116), (4025, 2113, 2114),
     (4024, 2111, 2112), (4023, 2109, 2110), (4022, 2107, 2108), (4021, 2105, 2106),
     (4020, 2103, 2104), (4019, 2101, 2102), (4018, 2099, 2100), (4017, 2097, 2098)]
  | true, 2 =>
    [(4048, 2159, 2160), (4047, 2157, 2158), (4046, 2155, 2156), (4045, 2153, 2154),
     (4044, 2151, 2152), (4043, 2149, 2150), (4042, 2147, 2148), (4041, 2145, 2146),
     (4040, 2143, 2144), (4039, 2141, 2142), (4038, 2139, 2140), (4037, 2137, 2138),
     (4036, 2135, 2136), (4035, 2133, 2134), (4034, 2131, 2132), (4033, 2129, 2130)]
  | true, 3 =>
    [(4064, 2191, 2192), (4063, 2189, 2190), (4062, 2187, 2188), (4061, 2185, 2186),
     (4060, 2183, 2184), (4059, 2181, 2182), (4058, 2179, 2180), (4057, 2177, 2178),
     (4056, 2175, 2176), (4055, 2173, 2174), (4054, 2171, 2172), (4053, 2169, 2170),
     (4052, 2167, 2168), (4051, 2165, 2166), (4050, 2163, 2164), (4049, 2161, 2162)]
  | _, _ => []

/-- The first tile's read run from `1341` to `1452`. -/
@[expose] def readsMax0_1341 : List RItem :=
  [.andImm 1234 1008 1, .setpImm .ne .b 147 1234 0, .unpack 1235 1236 4106,
   .selp 1237 (.reg 1235) (.f32imm 4286578688) 147, .andImm 1238 1008 2, .setpImm .eq .b 148 1238 0,
   .selp 1239 (.f32imm 4286578688) (.reg 1236) 148, .andImm 1240 1008 4, .setpImm .eq .b 149 1240 0,
   .unpack 1241 1242 4105, .selp 1243 (.f32imm 4286578688) (.reg 1241) 149, .andImm 1244 1008 8,
   .setpImm .eq .b 150 1244 0, .selp 1245 (.f32imm 4286578688) (.reg 1242) 150,
   .andImm 1246 1008 16, .setpImm .eq .b 151 1246 0, .unpack 1247 1248 4104,
   .selp 1249 (.f32imm 4286578688) (.reg 1247) 151, .andImm 1250 1008 32,
   .setpImm .eq .b 152 1250 0, .selp 1251 (.f32imm 4286578688) (.reg 1248) 152,
   .andImm 1252 1008 64, .setpImm .eq .b 153 1252 0, .unpack 1253 1254 4103,
   .selp 1255 (.f32imm 4286578688) (.reg 1253) 153, .andImm 1256 1008 128,
   .setpImm .eq .b 154 1256 0, .selp 1257 (.f32imm 4286578688) (.reg 1254) 154,
   .andImm 1258 1008 256, .setpImm .eq .b 155 1258 0, .unpack 1259 1260 3945,
   .selp 1261 (.f32imm 4286578688) (.reg 1259) 155, .andImm 1262 1008 512,
   .setpImm .eq .b 156 1262 0, .selp 1263 (.f32imm 4286578688) (.reg 1260) 156,
   .andImm 1264 1008 1024, .setpImm .eq .b 157 1264 0, .unpack 1265 1266 3946,
   .selp 1267 (.f32imm 4286578688) (.reg 1265) 157, .andImm 1268 1008 2048,
   .setpImm .eq .b 158 1268 0, .selp 1269 (.f32imm 4286578688) (.reg 1266) 158,
   .andImm 1270 1008 4096, .setpImm .eq .b 159 1270 0, .unpack 1271 1272 3947,
   .selp 1273 (.f32imm 4286578688) (.reg 1271) 159, .andImm 1274 1008 8192,
   .setpImm .eq .b 160 1274 0, .selp 1275 (.f32imm 4286578688) (.reg 1272) 160,
   .andImm 1276 1008 16384, .setpImm .eq .b 161 1276 0, .unpack 1277 1278 3948,
   .selp 1279 (.f32imm 4286578688) (.reg 1277) 161, .andImm 1280 1008 32768,
   .setpImm .eq .b 162 1280 0, .selp 1281 (.f32imm 4286578688) (.reg 1278) 162,
   .andImm 1282 1008 65536, .setpImm .eq .b 163 1282 0, .unpack 1283 1284 3949,
   .selp 1285 (.f32imm 4286578688) (.reg 1283) 163, .andImm 1286 1008 131072,
   .setpImm .eq .b 164 1286 0, .selp 1287 (.f32imm 4286578688) (.reg 1284) 164,
   .andImm 1288 1008 262144, .setpImm .eq .b 165 1288 0, .unpack 1289 1290 3950,
   .selp 1291 (.f32imm 4286578688) (.reg 1289) 165, .andImm 1292 1008 524288,
   .setpImm .eq .b 166 1292 0, .selp 1293 (.f32imm 4286578688) (.reg 1290) 166,
   .andImm 1294 1008 1048576, .setpImm .eq .b 167 1294 0, .unpack 1295 1296 3951,
   .selp 1297 (.f32imm 4286578688) (.reg 1295) 167, .andImm 1298 1008 2097152,
   .setpImm .eq .b 168 1298 0, .selp 1299 (.f32imm 4286578688) (.reg 1296) 168,
   .andImm 1300 1008 4194304, .setpImm .eq .b 169 1300 0, .unpack 1301 1302 3952,
   .selp 1303 (.f32imm 4286578688) (.reg 1301) 169, .andImm 1304 1008 8388608,
   .setpImm .eq .b 170 1304 0, .selp 1305 (.f32imm 4286578688) (.reg 1302) 170,
   .andImm 1306 1008 16777216, .setpImm .eq .b 171 1306 0, .unpack 1307 1308 3953,
   .selp 1309 (.f32imm 4286578688) (.reg 1307) 171, .andImm 1310 1008 33554432,
   .setpImm .eq .b 172 1310 0, .selp 1311 (.f32imm 4286578688) (.reg 1308) 172,
   .andImm 1312 1008 67108864, .setpImm .eq .b 173 1312 0, .unpack 1313 1314 3954,
   .selp 1315 (.f32imm 4286578688) (.reg 1313) 173, .andImm 1316 1008 134217728,
   .setpImm .eq .b 174 1316 0, .selp 1317 (.f32imm 4286578688) (.reg 1314) 174,
   .andImm 1318 1008 268435456, .setpImm .eq .b 175 1318 0, .unpack 1319 1320 3955,
   .selp 1321 (.f32imm 4286578688) (.reg 1319) 175, .andImm 1322 1008 536870912,
   .setpImm .eq .b 176 1322 0, .selp 1323 (.f32imm 4286578688) (.reg 1320) 176,
   .andImm 1324 1008 1073741824, .setpImm .eq .b 177 1324 0, .unpack 1325 1326 3956,
   .selp 1327 (.f32imm 4286578688) (.reg 1325) 177, .setpImm .gt .s 178 1008 (-1),
   .selp 1328 (.f32imm 4286578688) (.reg 1326) 178]

/-- The first tile's read run from `1455` to `1566`. -/
@[expose] def readsMax0_1455 : List RItem :=
  [.andImm 1330 1011 1, .setpImm .ne .b 179 1330 0, .unpack 1331 1332 3957,
   .selp 1333 (.reg 1331) (.f32imm 4286578688) 179, .andImm 1334 1011 2, .setpImm .eq .b 180 1334 0,
   .selp 1335 (.f32imm 4286578688) (.reg 1332) 180, .andImm 1336 1011 4, .setpImm .eq .b 181 1336 0,
   .unpack 1337 1338 3958, .selp 1339 (.f32imm 4286578688) (.reg 1337) 181, .andImm 1340 1011 8,
   .setpImm .eq .b 182 1340 0, .selp 1341 (.f32imm 4286578688) (.reg 1338) 182,
   .andImm 1342 1011 16, .setpImm .eq .b 183 1342 0, .unpack 1343 1344 3959,
   .selp 1345 (.f32imm 4286578688) (.reg 1343) 183, .andImm 1346 1011 32,
   .setpImm .eq .b 184 1346 0, .selp 1347 (.f32imm 4286578688) (.reg 1344) 184,
   .andImm 1348 1011 64, .setpImm .eq .b 185 1348 0, .unpack 1349 1350 3960,
   .selp 1351 (.f32imm 4286578688) (.reg 1349) 185, .andImm 1352 1011 128,
   .setpImm .eq .b 186 1352 0, .selp 1353 (.f32imm 4286578688) (.reg 1350) 186,
   .andImm 1354 1011 256, .setpImm .eq .b 187 1354 0, .unpack 1355 1356 3961,
   .selp 1357 (.f32imm 4286578688) (.reg 1355) 187, .andImm 1358 1011 512,
   .setpImm .eq .b 188 1358 0, .selp 1359 (.f32imm 4286578688) (.reg 1356) 188,
   .andImm 1360 1011 1024, .setpImm .eq .b 189 1360 0, .unpack 1361 1362 3962,
   .selp 1363 (.f32imm 4286578688) (.reg 1361) 189, .andImm 1364 1011 2048,
   .setpImm .eq .b 190 1364 0, .selp 1365 (.f32imm 4286578688) (.reg 1362) 190,
   .andImm 1366 1011 4096, .setpImm .eq .b 191 1366 0, .unpack 1367 1368 3963,
   .selp 1369 (.f32imm 4286578688) (.reg 1367) 191, .andImm 1370 1011 8192,
   .setpImm .eq .b 192 1370 0, .selp 1371 (.f32imm 4286578688) (.reg 1368) 192,
   .andImm 1372 1011 16384, .setpImm .eq .b 193 1372 0, .unpack 1373 1374 3964,
   .selp 1375 (.f32imm 4286578688) (.reg 1373) 193, .andImm 1376 1011 32768,
   .setpImm .eq .b 194 1376 0, .selp 1377 (.f32imm 4286578688) (.reg 1374) 194,
   .andImm 1378 1011 65536, .setpImm .eq .b 195 1378 0, .unpack 1379 1380 3965,
   .selp 1381 (.f32imm 4286578688) (.reg 1379) 195, .andImm 1382 1011 131072,
   .setpImm .eq .b 196 1382 0, .selp 1383 (.f32imm 4286578688) (.reg 1380) 196,
   .andImm 1384 1011 262144, .setpImm .eq .b 197 1384 0, .unpack 1385 1386 3966,
   .selp 1387 (.f32imm 4286578688) (.reg 1385) 197, .andImm 1388 1011 524288,
   .setpImm .eq .b 198 1388 0, .selp 1389 (.f32imm 4286578688) (.reg 1386) 198,
   .andImm 1390 1011 1048576, .setpImm .eq .b 199 1390 0, .unpack 1391 1392 3967,
   .selp 1393 (.f32imm 4286578688) (.reg 1391) 199, .andImm 1394 1011 2097152,
   .setpImm .eq .b 200 1394 0, .selp 1395 (.f32imm 4286578688) (.reg 1392) 200,
   .andImm 1396 1011 4194304, .setpImm .eq .b 201 1396 0, .unpack 1397 1398 3968,
   .selp 1399 (.f32imm 4286578688) (.reg 1397) 201, .andImm 1400 1011 8388608,
   .setpImm .eq .b 202 1400 0, .selp 1401 (.f32imm 4286578688) (.reg 1398) 202,
   .andImm 1402 1011 16777216, .setpImm .eq .b 203 1402 0, .unpack 1403 1404 3969,
   .selp 1405 (.f32imm 4286578688) (.reg 1403) 203, .andImm 1406 1011 33554432,
   .setpImm .eq .b 204 1406 0, .selp 1407 (.f32imm 4286578688) (.reg 1404) 204,
   .andImm 1408 1011 67108864, .setpImm .eq .b 205 1408 0, .unpack 1409 1410 3970,
   .selp 1411 (.f32imm 4286578688) (.reg 1409) 205, .andImm 1412 1011 134217728,
   .setpImm .eq .b 206 1412 0, .selp 1413 (.f32imm 4286578688) (.reg 1410) 206,
   .andImm 1414 1011 268435456, .setpImm .eq .b 207 1414 0, .unpack 1415 1416 3971,
   .selp 1417 (.f32imm 4286578688) (.reg 1415) 207, .andImm 1418 1011 536870912,
   .setpImm .eq .b 208 1418 0, .selp 1419 (.f32imm 4286578688) (.reg 1416) 208,
   .andImm 1420 1011 1073741824, .setpImm .eq .b 209 1420 0, .unpack 1421 1422 3972,
   .selp 1423 (.f32imm 4286578688) (.reg 1421) 209, .setpImm .gt .s 210 1011 (-1),
   .selp 1424 (.f32imm 4286578688) (.reg 1422) 210]

/-- The first tile's read run from `1569` to `1680`. -/
@[expose] def readsMax0_1569 : List RItem :=
  [.andImm 1426 1013 1, .setpImm .ne .b 211 1426 0, .unpack 1427 1428 3973,
   .selp 1429 (.reg 1427) (.f32imm 4286578688) 211, .andImm 1430 1013 2, .setpImm .eq .b 212 1430 0,
   .selp 1431 (.f32imm 4286578688) (.reg 1428) 212, .andImm 1432 1013 4, .setpImm .eq .b 213 1432 0,
   .unpack 1433 1434 3974, .selp 1435 (.f32imm 4286578688) (.reg 1433) 213, .andImm 1436 1013 8,
   .setpImm .eq .b 214 1436 0, .selp 1437 (.f32imm 4286578688) (.reg 1434) 214,
   .andImm 1438 1013 16, .setpImm .eq .b 215 1438 0, .unpack 1439 1440 3975,
   .selp 1441 (.f32imm 4286578688) (.reg 1439) 215, .andImm 1442 1013 32,
   .setpImm .eq .b 216 1442 0, .selp 1443 (.f32imm 4286578688) (.reg 1440) 216,
   .andImm 1444 1013 64, .setpImm .eq .b 217 1444 0, .unpack 1445 1446 3976,
   .selp 1447 (.f32imm 4286578688) (.reg 1445) 217, .andImm 1448 1013 128,
   .setpImm .eq .b 218 1448 0, .selp 1449 (.f32imm 4286578688) (.reg 1446) 218,
   .andImm 1450 1013 256, .setpImm .eq .b 219 1450 0, .unpack 1451 1452 3977,
   .selp 1453 (.f32imm 4286578688) (.reg 1451) 219, .andImm 1454 1013 512,
   .setpImm .eq .b 220 1454 0, .selp 1455 (.f32imm 4286578688) (.reg 1452) 220,
   .andImm 1456 1013 1024, .setpImm .eq .b 221 1456 0, .unpack 1457 1458 3978,
   .selp 1459 (.f32imm 4286578688) (.reg 1457) 221, .andImm 1460 1013 2048,
   .setpImm .eq .b 222 1460 0, .selp 1461 (.f32imm 4286578688) (.reg 1458) 222,
   .andImm 1462 1013 4096, .setpImm .eq .b 223 1462 0, .unpack 1463 1464 3979,
   .selp 1465 (.f32imm 4286578688) (.reg 1463) 223, .andImm 1466 1013 8192,
   .setpImm .eq .b 224 1466 0, .selp 1467 (.f32imm 4286578688) (.reg 1464) 224,
   .andImm 1468 1013 16384, .setpImm .eq .b 225 1468 0, .unpack 1469 1470 3980,
   .selp 1471 (.f32imm 4286578688) (.reg 1469) 225, .andImm 1472 1013 32768,
   .setpImm .eq .b 226 1472 0, .selp 1473 (.f32imm 4286578688) (.reg 1470) 226,
   .andImm 1474 1013 65536, .setpImm .eq .b 227 1474 0, .unpack 1475 1476 3981,
   .selp 1477 (.f32imm 4286578688) (.reg 1475) 227, .andImm 1478 1013 131072,
   .setpImm .eq .b 228 1478 0, .selp 1479 (.f32imm 4286578688) (.reg 1476) 228,
   .andImm 1480 1013 262144, .setpImm .eq .b 229 1480 0, .unpack 1481 1482 3982,
   .selp 1483 (.f32imm 4286578688) (.reg 1481) 229, .andImm 1484 1013 524288,
   .setpImm .eq .b 230 1484 0, .selp 1485 (.f32imm 4286578688) (.reg 1482) 230,
   .andImm 1486 1013 1048576, .setpImm .eq .b 231 1486 0, .unpack 1487 1488 3983,
   .selp 1489 (.f32imm 4286578688) (.reg 1487) 231, .andImm 1490 1013 2097152,
   .setpImm .eq .b 232 1490 0, .selp 1491 (.f32imm 4286578688) (.reg 1488) 232,
   .andImm 1492 1013 4194304, .setpImm .eq .b 233 1492 0, .unpack 1493 1494 3984,
   .selp 1495 (.f32imm 4286578688) (.reg 1493) 233, .andImm 1496 1013 8388608,
   .setpImm .eq .b 234 1496 0, .selp 1497 (.f32imm 4286578688) (.reg 1494) 234,
   .andImm 1498 1013 16777216, .setpImm .eq .b 235 1498 0, .unpack 1499 1500 3985,
   .selp 1501 (.f32imm 4286578688) (.reg 1499) 235, .andImm 1502 1013 33554432,
   .setpImm .eq .b 236 1502 0, .selp 1503 (.f32imm 4286578688) (.reg 1500) 236,
   .andImm 1504 1013 67108864, .setpImm .eq .b 237 1504 0, .unpack 1505 1506 3986,
   .selp 1507 (.f32imm 4286578688) (.reg 1505) 237, .andImm 1508 1013 134217728,
   .setpImm .eq .b 238 1508 0, .selp 1509 (.f32imm 4286578688) (.reg 1506) 238,
   .andImm 1510 1013 268435456, .setpImm .eq .b 239 1510 0, .unpack 1511 1512 3987,
   .selp 1513 (.f32imm 4286578688) (.reg 1511) 239, .andImm 1514 1013 536870912,
   .setpImm .eq .b 240 1514 0, .selp 1515 (.f32imm 4286578688) (.reg 1512) 240,
   .andImm 1516 1013 1073741824, .setpImm .eq .b 241 1516 0, .unpack 1517 1518 3988,
   .selp 1519 (.f32imm 4286578688) (.reg 1517) 241, .setpImm .gt .s 242 1013 (-1),
   .selp 1520 (.f32imm 4286578688) (.reg 1518) 242]

/-- The first tile's read run from `1683` to `1860`. -/
@[expose] def readsMax0_1683 : List RItem :=
  [.andImm 1522 1015 1, .setpImm .ne .b 243 1522 0, .unpack 1523 1524 3989,
   .selp 1525 (.reg 1523) (.f32imm 4286578688) 243, .andImm 1526 1015 2, .setpImm .eq .b 244 1526 0,
   .selp 1527 (.f32imm 4286578688) (.reg 1524) 244, .andImm 1528 1015 4, .setpImm .eq .b 245 1528 0,
   .unpack 1529 1530 3990, .selp 1531 (.f32imm 4286578688) (.reg 1529) 245, .andImm 1532 1015 8,
   .setpImm .eq .b 246 1532 0, .selp 1533 (.f32imm 4286578688) (.reg 1530) 246,
   .andImm 1534 1015 16, .setpImm .eq .b 247 1534 0, .unpack 1535 1536 3991,
   .selp 1537 (.f32imm 4286578688) (.reg 1535) 247, .andImm 1538 1015 32,
   .setpImm .eq .b 248 1538 0, .selp 1539 (.f32imm 4286578688) (.reg 1536) 248,
   .andImm 1540 1015 64, .setpImm .eq .b 249 1540 0, .unpack 1541 1542 3992,
   .selp 1543 (.f32imm 4286578688) (.reg 1541) 249, .andImm 1544 1015 128,
   .setpImm .eq .b 250 1544 0, .selp 1545 (.f32imm 4286578688) (.reg 1542) 250,
   .andImm 1546 1015 256, .setpImm .eq .b 251 1546 0, .unpack 1547 1548 3993,
   .selp 1549 (.f32imm 4286578688) (.reg 1547) 251, .andImm 1550 1015 512,
   .setpImm .eq .b 252 1550 0, .selp 1551 (.f32imm 4286578688) (.reg 1548) 252,
   .andImm 1552 1015 1024, .setpImm .eq .b 253 1552 0, .unpack 1553 1554 3994,
   .selp 1555 (.f32imm 4286578688) (.reg 1553) 253, .andImm 1556 1015 2048,
   .setpImm .eq .b 254 1556 0, .selp 1557 (.f32imm 4286578688) (.reg 1554) 254,
   .andImm 1558 1015 4096, .setpImm .eq .b 255 1558 0, .unpack 1559 1560 3995,
   .selp 1561 (.f32imm 4286578688) (.reg 1559) 255, .andImm 1562 1015 8192,
   .setpImm .eq .b 256 1562 0, .selp 1563 (.f32imm 4286578688) (.reg 1560) 256,
   .andImm 1564 1015 16384, .setpImm .eq .b 257 1564 0, .unpack 1565 1566 3996,
   .selp 1567 (.f32imm 4286578688) (.reg 1565) 257, .andImm 1568 1015 32768,
   .setpImm .eq .b 258 1568 0, .selp 1569 (.f32imm 4286578688) (.reg 1566) 258,
   .andImm 1570 1015 65536, .setpImm .eq .b 259 1570 0, .unpack 1571 1572 3997,
   .selp 1573 (.f32imm 4286578688) (.reg 1571) 259, .andImm 1574 1015 131072,
   .setpImm .eq .b 260 1574 0, .selp 1575 (.f32imm 4286578688) (.reg 1572) 260,
   .andImm 1576 1015 262144, .setpImm .eq .b 261 1576 0, .unpack 1577 1578 3998,
   .selp 1579 (.f32imm 4286578688) (.reg 1577) 261, .andImm 1580 1015 524288,
   .setpImm .eq .b 262 1580 0, .selp 1581 (.f32imm 4286578688) (.reg 1578) 262,
   .andImm 1582 1015 1048576, .setpImm .eq .b 263 1582 0, .unpack 1583 1584 3999,
   .selp 1585 (.f32imm 4286578688) (.reg 1583) 263, .andImm 1586 1015 2097152,
   .setpImm .eq .b 264 1586 0, .selp 1587 (.f32imm 4286578688) (.reg 1584) 264,
   .andImm 1588 1015 4194304, .setpImm .eq .b 265 1588 0, .unpack 1589 1590 4000,
   .selp 1591 (.f32imm 4286578688) (.reg 1589) 265, .andImm 1592 1015 8388608,
   .setpImm .eq .b 266 1592 0, .selp 1593 (.f32imm 4286578688) (.reg 1590) 266,
   .andImm 1594 1015 16777216, .setpImm .eq .b 267 1594 0, .unpack 1595 1596 4001,
   .selp 1597 (.f32imm 4286578688) (.reg 1595) 267, .andImm 1598 1015 33554432,
   .setpImm .eq .b 268 1598 0, .selp 1599 (.f32imm 4286578688) (.reg 1596) 268,
   .andImm 1600 1015 67108864, .setpImm .eq .b 269 1600 0, .unpack 1601 1602 4002,
   .selp 1603 (.f32imm 4286578688) (.reg 1601) 269, .andImm 1604 1015 134217728,
   .setpImm .eq .b 270 1604 0, .selp 1605 (.f32imm 4286578688) (.reg 1602) 270,
   .andImm 1606 1015 268435456, .setpImm .eq .b 271 1606 0, .unpack 1607 1608 4003,
   .selp 1609 (.f32imm 4286578688) (.reg 1607) 271, .andImm 1610 1015 536870912,
   .setpImm .eq .b 272 1610 0, .selp 1611 (.f32imm 4286578688) (.reg 1608) 272,
   .andImm 1612 1015 1073741824, .setpImm .eq .b 273 1612 0, .unpack 1613 1614 4004,
   .selp 1615 (.f32imm 4286578688) (.reg 1613) 273, .setpImm .gt .s 274 1015 (-1),
   .selp 1616 (.f32imm 4286578688) (.reg 1614) 274, .fmax 1617 1237 1239 none,
   .fmax 1618 1243 1245 none, .fmax 1619 1249 1251 none, .fmax 1620 1255 1257 none,
   .fmax 1621 1617 1261 (some 1263), .fmax 1622 1618 1267 (some 1269),
   .fmax 1623 1619 1273 (some 1275), .fmax 1624 1620 1279 (some 1281),
   .fmax 1625 1621 1285 (some 1287), .fmax 1626 1622 1291 (some 1293),
   .fmax 1627 1623 1297 (some 1299), .fmax 1628 1624 1303 (some 1305),
   .fmax 1629 1625 1309 (some 1311), .fmax 1630 1626 1315 (some 1317),
   .fmax 1631 1627 1321 (some 1323), .fmax 1632 1628 1327 (some 1328),
   .fmax 1633 1629 1333 (some 1335), .fmax 1634 1630 1339 (some 1341),
   .fmax 1635 1631 1345 (some 1347), .fmax 1636 1632 1351 (some 1353),
   .fmax 1637 1633 1357 (some 1359), .fmax 1638 1634 1363 (some 1365),
   .fmax 1639 1635 1369 (some 1371), .fmax 1640 1636 1375 (some 1377),
   .fmax 1641 1637 1381 (some 1383), .fmax 1642 1638 1387 (some 1389),
   .fmax 1643 1639 1393 (some 1395), .fmax 1644 1640 1399 (some 1401),
   .fmax 1645 1641 1405 (some 1407), .fmax 1646 1642 1411 (some 1413),
   .fmax 1647 1643 1417 (some 1419), .fmax 1648 1644 1423 (some 1424),
   .fmax 1649 1645 1429 (some 1431), .fmax 1650 1646 1435 (some 1437),
   .fmax 1651 1647 1441 (some 1443), .fmax 1652 1648 1447 (some 1449),
   .fmax 1653 1649 1453 (some 1455), .fmax 1654 1650 1459 (some 1461),
   .fmax 1655 1651 1465 (some 1467), .fmax 1656 1652 1471 (some 1473),
   .fmax 1657 1653 1477 (some 1479), .fmax 1658 1654 1483 (some 1485),
   .fmax 1659 1655 1489 (some 1491), .fmax 1660 1656 1495 (some 1497),
   .fmax 1661 1657 1501 (some 1503), .fmax 1662 1658 1507 (some 1509),
   .fmax 1663 1659 1513 (some 1515), .fmax 1664 1660 1519 (some 1520),
   .fmax 1665 1661 1525 (some 1527), .fmax 1666 1662 1531 (some 1533),
   .fmax 1667 1663 1537 (some 1539), .fmax 1668 1664 1543 (some 1545),
   .fmax 1669 1665 1549 (some 1551), .fmax 1670 1666 1555 (some 1557),
   .fmax 1671 1667 1561 (some 1563), .fmax 1672 1668 1567 (some 1569),
   .fmax 1673 1669 1573 (some 1575), .fmax 1674 1670 1579 (some 1581),
   .fmax 1675 1671 1585 (some 1587), .fmax 1676 1672 1591 (some 1593),
   .fmax 1677 1673 1597 (some 1599), .fmax 1678 1674 1603 (some 1605),
   .fmax 1679 1675 1609 (some 1611), .fmax 1680 1676 1615 (some 1616), .fmax 1681 1677 1678 none,
   .fmax 3932 1681 1679 (some 1680)]

/-- A loop tile's read run from `2796` to `2926`. -/
@[expose] def readsMax1_2796 : List RItem :=
  [.unpack 2193 2194 4488, .fmax 2195 3932 2193 (some 2194), .unpack 2196 2197 4487,
   .fmax 2198 2196 2197 none, .unpack 2199 2200 4486, .fmax 2201 2199 2200 none,
   .unpack 2202 2203 4485, .fmax 2204 2202 2203 none, .unpack 2205 2206 4005,
   .fmax 2207 2195 2205 (some 2206), .unpack 2208 2209 4006, .fmax 2210 2198 2208 (some 2209),
   .unpack 2211 2212 4007, .fmax 2213 2201 2211 (some 2212), .unpack 2214 2215 4008,
   .fmax 2216 2204 2214 (some 2215), .unpack 2217 2218 4009, .fmax 2219 2207 2217 (some 2218),
   .unpack 2220 2221 4010, .fmax 2222 2210 2220 (some 2221), .unpack 2223 2224 4011,
   .fmax 2225 2213 2223 (some 2224), .unpack 2226 2227 4012, .fmax 2228 2216 2226 (some 2227),
   .unpack 2229 2230 4013, .fmax 2231 2219 2229 (some 2230), .unpack 2232 2233 4014,
   .fmax 2234 2222 2232 (some 2233), .unpack 2235 2236 4015, .fmax 2237 2225 2235 (some 2236),
   .unpack 2238 2239 4016, .fmax 2240 2228 2238 (some 2239), .unpack 2241 2242 4017,
   .fmax 2243 2231 2241 (some 2242), .unpack 2244 2245 4018, .fmax 2246 2234 2244 (some 2245),
   .unpack 2247 2248 4019, .fmax 2249 2237 2247 (some 2248), .unpack 2250 2251 4020,
   .fmax 2252 2240 2250 (some 2251), .unpack 2253 2254 4021, .fmax 2255 2243 2253 (some 2254),
   .unpack 2256 2257 4022, .fmax 2258 2246 2256 (some 2257), .unpack 2259 2260 4023,
   .fmax 2261 2249 2259 (some 2260), .unpack 2262 2263 4024, .fmax 2264 2252 2262 (some 2263),
   .unpack 2265 2266 4025, .fmax 2267 2255 2265 (some 2266), .unpack 2268 2269 4026,
   .fmax 2270 2258 2268 (some 2269), .unpack 2271 2272 4027, .fmax 2273 2261 2271 (some 2272),
   .unpack 2274 2275 4028, .fmax 2276 2264 2274 (some 2275), .unpack 2277 2278 4029,
   .fmax 2279 2267 2277 (some 2278), .unpack 2280 2281 4030, .fmax 2282 2270 2280 (some 2281),
   .unpack 2283 2284 4031, .fmax 2285 2273 2283 (some 2284), .unpack 2286 2287 4032,
   .fmax 2288 2276 2286 (some 2287), .unpack 2289 2290 4033, .fmax 2291 2279 2289 (some 2290),
   .unpack 2292 2293 4034, .fmax 2294 2282 2292 (some 2293), .unpack 2295 2296 4035,
   .fmax 2297 2285 2295 (some 2296), .unpack 2298 2299 4036, .fmax 2300 2288 2298 (some 2299),
   .unpack 2301 2302 4037, .fmax 2303 2291 2301 (some 2302), .unpack 2304 2305 4038,
   .fmax 2306 2294 2304 (some 2305), .unpack 2307 2308 4039, .fmax 2309 2297 2307 (some 2308),
   .unpack 2310 2311 4040, .fmax 2312 2300 2310 (some 2311), .unpack 2313 2314 4041,
   .fmax 2315 2303 2313 (some 2314), .unpack 2316 2317 4042, .fmax 2318 2306 2316 (some 2317),
   .unpack 2319 2320 4043, .fmax 2321 2309 2319 (some 2320), .unpack 2322 2323 4044,
   .fmax 2324 2312 2322 (some 2323), .unpack 2325 2326 4045, .fmax 2327 2315 2325 (some 2326),
   .unpack 2328 2329 4046, .fmax 2330 2318 2328 (some 2329), .unpack 2331 2332 4047,
   .fmax 2333 2321 2331 (some 2332), .unpack 2334 2335 4048, .fmax 2336 2324 2334 (some 2335),
   .unpack 2337 2338 4049, .fmax 2339 2327 2337 (some 2338), .unpack 2340 2341 4050,
   .fmax 2342 2330 2340 (some 2341), .unpack 2343 2344 4051, .fmax 2345 2333 2343 (some 2344),
   .unpack 2346 2347 4052, .fmax 2348 2336 2346 (some 2347), .unpack 2349 2350 4053,
   .fmax 2351 2339 2349 (some 2350), .unpack 2352 2353 4054, .fmax 2354 2342 2352 (some 2353),
   .unpack 2355 2356 4055, .fmax 2357 2345 2355 (some 2356), .unpack 2358 2359 4056,
   .fmax 2360 2348 2358 (some 2359), .unpack 2361 2362 4057, .fmax 2363 2351 2361 (some 2362),
   .unpack 2364 2365 4058, .fmax 2366 2354 2364 (some 2365), .unpack 2367 2368 4059,
   .fmax 2369 2357 2367 (some 2368), .unpack 2370 2371 4060, .fmax 2372 2360 2370 (some 2371),
   .unpack 2373 2374 4061, .fmax 2375 2363 2373 (some 2374), .unpack 2376 2377 4062,
   .fmax 2378 2366 2376 (some 2377), .unpack 2379 2380 4063, .fmax 2381 2369 2379 (some 2380),
   .unpack 2382 2383 4064, .fmax 2384 2372 2382 (some 2383), .fmax 2385 2375 2378 none,
   .fmax 2386 2385 2381 (some 2384)]

/-- The all-ones word (`-1`) the integer tests of the first tile's maximum leave. -/
abbrev ones32 : Value := b32 4294967295

/-- The column count `128` of a tile. -/
abbrev cols128 : Value := b32 128

/-- The values at `1341` that are not the table's. -/
@[expose] def exMax0_1341 (_L : Launch) (d : D) : List (Nat × Value) :=
  [(1008, ones32), (1009, ones32), (1232, cols128),
   (3989, joinValue (d.w 96) (d.w 97)), (3990, joinValue (d.w 98) (d.w 99)),
   (3991, joinValue (d.w 100) (d.w 101)), (3992, joinValue (d.w 102) (d.w 103)),
   (3993, joinValue (d.w 104) (d.w 105)), (3994, joinValue (d.w 106) (d.w 107)),
   (3995, joinValue (d.w 108) (d.w 109)), (3996, joinValue (d.w 110) (d.w 111)),
   (3997, joinValue (d.w 112) (d.w 113)), (3998, joinValue (d.w 114) (d.w 115)),
   (3999, joinValue (d.w 116) (d.w 117)), (4000, joinValue (d.w 118) (d.w 119)),
   (4001, joinValue (d.w 120) (d.w 121)), (4002, joinValue (d.w 122) (d.w 123)),
   (4003, joinValue (d.w 124) (d.w 125)), (4004, joinValue (d.w 126) (d.w 127))]

/-- The values at `1455` that are not the table's. -/
@[expose] def exMax0_1455 (_L : Launch) (d : D) : List (Nat × Value) :=
  [(1009, ones32), (1011, ones32), (1232, cols128), (1237, half d.w 0),
   (1239, half d.w 1), (1243, half d.w 2), (1245, half d.w 3), (1249, half d.w 4),
   (1251, half d.w 5), (1255, half d.w 6), (1257, half d.w 7), (1261, half d.w 8),
   (1263, half d.w 9), (1267, half d.w 10), (1269, half d.w 11), (1273, half d.w 12),
   (1275, half d.w 13), (1279, half d.w 14), (1281, half d.w 15), (1285, half d.w 16),
   (1287, half d.w 17), (1291, half d.w 18), (1293, half d.w 19), (1297, half d.w 20),
   (1299, half d.w 21), (1303, half d.w 22), (1305, half d.w 23), (1309, half d.w 24),
   (1311, half d.w 25), (1315, half d.w 26), (1317, half d.w 27), (1321, half d.w 28),
   (1323, half d.w 29), (1327, half d.w 30), (1328, half d.w 31),
   (3989, joinValue (d.w 96) (d.w 97)), (3990, joinValue (d.w 98) (d.w 99)),
   (3991, joinValue (d.w 100) (d.w 101)), (3992, joinValue (d.w 102) (d.w 103)),
   (3993, joinValue (d.w 104) (d.w 105)), (3994, joinValue (d.w 106) (d.w 107)),
   (3995, joinValue (d.w 108) (d.w 109)), (3996, joinValue (d.w 110) (d.w 111)),
   (3997, joinValue (d.w 112) (d.w 113)), (3998, joinValue (d.w 114) (d.w 115)),
   (3999, joinValue (d.w 116) (d.w 117)), (4000, joinValue (d.w 118) (d.w 119)),
   (4001, joinValue (d.w 120) (d.w 121)), (4002, joinValue (d.w 122) (d.w 123)),
   (4003, joinValue (d.w 124) (d.w 125)), (4004, joinValue (d.w 126) (d.w 127))]

/-- The values at `1569` that are not the table's. -/
@[expose] def exMax0_1569 (_L : Launch) (d : D) : List (Nat × Value) :=
  [(1009, ones32), (1013, ones32), (1232, cols128), (1237, half d.w 0),
   (1239, half d.w 1), (1243, half d.w 2), (1245, half d.w 3), (1249, half d.w 4),
   (1251, half d.w 5), (1255, half d.w 6), (1257, half d.w 7), (1261, half d.w 8),
   (1263, half d.w 9), (1267, half d.w 10), (1269, half d.w 11), (1273, half d.w 12),
   (1275, half d.w 13), (1279, half d.w 14), (1281, half d.w 15), (1285, half d.w 16),
   (1287, half d.w 17), (1291, half d.w 18), (1293, half d.w 19), (1297, half d.w 20),
   (1299, half d.w 21), (1303, half d.w 22), (1305, half d.w 23), (1309, half d.w 24),
   (1311, half d.w 25), (1315, half d.w 26), (1317, half d.w 27), (1321, half d.w 28),
   (1323, half d.w 29), (1327, half d.w 30), (1328, half d.w 31), (1333, half d.w 32),
   (1335, half d.w 33), (1339, half d.w 34), (1341, half d.w 35), (1345, half d.w 36),
   (1347, half d.w 37), (1351, half d.w 38), (1353, half d.w 39), (1357, half d.w 40),
   (1359, half d.w 41), (1363, half d.w 42), (1365, half d.w 43), (1369, half d.w 44),
   (1371, half d.w 45), (1375, half d.w 46), (1377, half d.w 47), (1381, half d.w 48),
   (1383, half d.w 49), (1387, half d.w 50), (1389, half d.w 51), (1393, half d.w 52),
   (1395, half d.w 53), (1399, half d.w 54), (1401, half d.w 55), (1405, half d.w 56),
   (1407, half d.w 57), (1411, half d.w 58), (1413, half d.w 59), (1417, half d.w 60),
   (1419, half d.w 61), (1423, half d.w 62), (1424, half d.w 63),
   (3989, joinValue (d.w 96) (d.w 97)), (3990, joinValue (d.w 98) (d.w 99)),
   (3991, joinValue (d.w 100) (d.w 101)), (3992, joinValue (d.w 102) (d.w 103)),
   (3993, joinValue (d.w 104) (d.w 105)), (3994, joinValue (d.w 106) (d.w 107)),
   (3995, joinValue (d.w 108) (d.w 109)), (3996, joinValue (d.w 110) (d.w 111)),
   (3997, joinValue (d.w 112) (d.w 113)), (3998, joinValue (d.w 114) (d.w 115)),
   (3999, joinValue (d.w 116) (d.w 117)), (4000, joinValue (d.w 118) (d.w 119)),
   (4001, joinValue (d.w 120) (d.w 121)), (4002, joinValue (d.w 122) (d.w 123)),
   (4003, joinValue (d.w 124) (d.w 125)), (4004, joinValue (d.w 126) (d.w 127))]

/-- The values at `1683` that are not the table's. -/
@[expose] def exMax0_1683 (_L : Launch) (d : D) : List (Nat × Value) :=
  [(1015, ones32), (1237, half d.w 0), (1239, half d.w 1), (1243, half d.w 2),
   (1245, half d.w 3), (1249, half d.w 4), (1251, half d.w 5), (1255, half d.w 6),
   (1257, half d.w 7), (1261, half d.w 8), (1263, half d.w 9), (1267, half d.w 10),
   (1269, half d.w 11), (1273, half d.w 12), (1275, half d.w 13), (1279, half d.w 14),
   (1281, half d.w 15), (1285, half d.w 16), (1287, half d.w 17), (1291, half d.w 18),
   (1293, half d.w 19), (1297, half d.w 20), (1299, half d.w 21), (1303, half d.w 22),
   (1305, half d.w 23), (1309, half d.w 24), (1311, half d.w 25), (1315, half d.w 26),
   (1317, half d.w 27), (1321, half d.w 28), (1323, half d.w 29), (1327, half d.w 30),
   (1328, half d.w 31), (1333, half d.w 32), (1335, half d.w 33), (1339, half d.w 34),
   (1341, half d.w 35), (1345, half d.w 36), (1347, half d.w 37), (1351, half d.w 38),
   (1353, half d.w 39), (1357, half d.w 40), (1359, half d.w 41), (1363, half d.w 42),
   (1365, half d.w 43), (1369, half d.w 44), (1371, half d.w 45), (1375, half d.w 46),
   (1377, half d.w 47), (1381, half d.w 48), (1383, half d.w 49), (1387, half d.w 50),
   (1389, half d.w 51), (1393, half d.w 52), (1395, half d.w 53), (1399, half d.w 54),
   (1401, half d.w 55), (1405, half d.w 56), (1407, half d.w 57), (1411, half d.w 58),
   (1413, half d.w 59), (1417, half d.w 60), (1419, half d.w 61), (1423, half d.w 62),
   (1424, half d.w 63), (1429, half d.w 64), (1431, half d.w 65), (1435, half d.w 66),
   (1437, half d.w 67), (1441, half d.w 68), (1443, half d.w 69), (1447, half d.w 70),
   (1449, half d.w 71), (1453, half d.w 72), (1455, half d.w 73), (1459, half d.w 74),
   (1461, half d.w 75), (1465, half d.w 76), (1467, half d.w 77), (1471, half d.w 78),
   (1473, half d.w 79), (1477, half d.w 80), (1479, half d.w 81), (1483, half d.w 82),
   (1485, half d.w 83), (1489, half d.w 84), (1491, half d.w 85), (1495, half d.w 86),
   (1497, half d.w 87), (1501, half d.w 88), (1503, half d.w 89), (1507, half d.w 90),
   (1509, half d.w 91), (1513, half d.w 92), (1515, half d.w 93), (1519, half d.w 94),
   (1520, half d.w 95), (3989, joinValue (d.w 96) (d.w 97)), (3990, joinValue (d.w 98) (d.w 99)),
   (3991, joinValue (d.w 100) (d.w 101)), (3992, joinValue (d.w 102) (d.w 103)),
   (3993, joinValue (d.w 104) (d.w 105)), (3994, joinValue (d.w 106) (d.w 107)),
   (3995, joinValue (d.w 108) (d.w 109)), (3996, joinValue (d.w 110) (d.w 111)),
   (3997, joinValue (d.w 112) (d.w 113)), (3998, joinValue (d.w 114) (d.w 115)),
   (3999, joinValue (d.w 116) (d.w 117)), (4000, joinValue (d.w 118) (d.w 119)),
   (4001, joinValue (d.w 120) (d.w 121)), (4002, joinValue (d.w 122) (d.w 123)),
   (4003, joinValue (d.w 124) (d.w 125)), (4004, joinValue (d.w 126) (d.w 127))]

/-- The values at `1860` that are not the table's. -/
@[expose] def exMax0_1860 (_L : Launch) (d : D) : List (Nat × Value) :=
  [(1237, half d.w 0), (1239, half d.w 1), (1243, half d.w 2), (1245, half d.w 3),
   (1249, half d.w 4), (1251, half d.w 5), (1255, half d.w 6), (1257, half d.w 7),
   (1261, half d.w 8), (1263, half d.w 9), (1267, half d.w 10), (1269, half d.w 11),
   (1273, half d.w 12), (1275, half d.w 13), (1279, half d.w 14), (1281, half d.w 15),
   (1285, half d.w 16), (1287, half d.w 17), (1291, half d.w 18), (1293, half d.w 19),
   (1297, half d.w 20), (1299, half d.w 21), (1303, half d.w 22), (1305, half d.w 23),
   (1309, half d.w 24), (1311, half d.w 25), (1315, half d.w 26), (1317, half d.w 27),
   (1321, half d.w 28), (1323, half d.w 29), (1327, half d.w 30), (1328, half d.w 31),
   (1333, half d.w 32), (1335, half d.w 33), (1339, half d.w 34), (1341, half d.w 35),
   (1345, half d.w 36), (1347, half d.w 37), (1351, half d.w 38), (1353, half d.w 39),
   (1357, half d.w 40), (1359, half d.w 41), (1363, half d.w 42), (1365, half d.w 43),
   (1369, half d.w 44), (1371, half d.w 45), (1375, half d.w 46), (1377, half d.w 47),
   (1381, half d.w 48), (1383, half d.w 49), (1387, half d.w 50), (1389, half d.w 51),
   (1393, half d.w 52), (1395, half d.w 53), (1399, half d.w 54), (1401, half d.w 55),
   (1405, half d.w 56), (1407, half d.w 57), (1411, half d.w 58), (1413, half d.w 59),
   (1417, half d.w 60), (1419, half d.w 61), (1423, half d.w 62), (1424, half d.w 63),
   (1429, half d.w 64), (1431, half d.w 65), (1435, half d.w 66), (1437, half d.w 67),
   (1441, half d.w 68), (1443, half d.w 69), (1447, half d.w 70), (1449, half d.w 71),
   (1453, half d.w 72), (1455, half d.w 73), (1459, half d.w 74), (1461, half d.w 75),
   (1465, half d.w 76), (1467, half d.w 77), (1471, half d.w 78), (1473, half d.w 79),
   (1477, half d.w 80), (1479, half d.w 81), (1483, half d.w 82), (1485, half d.w 83),
   (1489, half d.w 84), (1491, half d.w 85), (1495, half d.w 86), (1497, half d.w 87),
   (1501, half d.w 88), (1503, half d.w 89), (1507, half d.w 90), (1509, half d.w 91),
   (1513, half d.w 92), (1515, half d.w 93), (1519, half d.w 94), (1520, half d.w 95),
   (1525, half d.w 96), (1527, half d.w 97), (1531, half d.w 98), (1533, half d.w 99),
   (1537, half d.w 100), (1539, half d.w 101), (1543, half d.w 102), (1545, half d.w 103),
   (1549, half d.w 104), (1551, half d.w 105), (1555, half d.w 106), (1557, half d.w 107),
   (1561, half d.w 108), (1563, half d.w 109), (1567, half d.w 110), (1569, half d.w 111),
   (1573, half d.w 112), (1575, half d.w 113), (1579, half d.w 114), (1581, half d.w 115),
   (1585, half d.w 116), (1587, half d.w 117), (1591, half d.w 118), (1593, half d.w 119),
   (1597, half d.w 120), (1599, half d.w 121), (1603, half d.w 122), (1605, half d.w 123),
   (1609, half d.w 124), (1611, half d.w 125), (1615, half d.w 126), (1616, half d.w 127),
   (3932, rmax0V d.w)]

/-- The values at `2926` that are not the table's. -/
@[expose] def exMax1_2926 (_L : Launch) (d : D) : List (Nat × Value) :=
  [(2386, mxV d.m d.w)]

/-- The packs after a load accept its words, or (after the last load) the packs, the row maximum
and its test against `-∞` accept them. -/
@[expose] def Max0Ok (L : Launch) (g : Nat) (d : D) : Prop :=
  packsOk (valueEx (valueOf L g d) []) (ldPacks false 3) = true ∧
    rCond (valueEx (valueOf L g d) (exMax0_1341 L d)) readsMax0_1341 ∧
    rCond (valueEx (valueOf L g d) (exMax0_1455 L d)) readsMax0_1455 ∧
    rCond (valueEx (valueOf L g d) (exMax0_1569 L d)) readsMax0_1569 ∧
    rCond (valueEx (valueOf L g d) (exMax0_1683 L d)) readsMax0_1683 ∧
    oCond (valueEx (valueOf L g d) (exMax0_1860 L d ++ exMax0_1683 L d)) max0T

/-- A loop tile's last packs, row maximum and lazy rescale accept the words. -/
@[expose] def Max1Ok (L : Launch) (g : Nat) (d : D) : Prop :=
  packsOk (valueEx (valueOf L g d) []) (ldPacks true 3) = true ∧
    rCond (valueEx (valueOf L g d) (packVals (valueEx (valueOf L g d) []) (ldPacks true 3) ++
      [])) readsMax1_2796 ∧
    oCond (valueEx (valueOf L g d) (exMax1_2926 L d ++
      (packVals (valueEx (valueOf L g d) []) (ldPacks true 3) ++ []))) max1T

/-- The run after the implicit wait of load `c` accepts the words. -/
@[expose] def WaitOk (L : Launch) (g : Nat) (lp : Bool) (c : Fin 4) (d : D) : Prop :=
  if c.val < 3 then packsOk (valueEx (valueOf L g d) []) (ldPacks lp c.val) = true
  else if lp then Max1Ok L g d else Max0Ok L g d

/-- The first tile's exponentials accept their arguments: no instruction faults and the software
`exp2`'s inputs read as numbers. -/
@[expose] def ExpOk0 (L : Launch) (g : Nat) (d : D) : Prop :=
  chainCond (valueOf L g d) exp0Pieces

/-- A loop tile's exponentials accept their arguments. -/
@[expose] def ExpOk1 (L : Launch) (g : Nat) (d : D) : Prop :=
  chainCond (valueOf L g d) exp1Pieces

/-- The first tile's row sum accepts the probabilities: no instruction faults (the last
`add.f32`, without a rounding modifier, faults where the ideal rule declines). -/
@[expose] def SumOk0 (L : Launch) (g : Nat) (d : D) : Prop :=
  oCond (valueOf L g d) sum0Items

/-- A loop tile's row sum accepts its operands, and the new reference maximum has four bytes
(`mov.b32 %r3597, %r177`). -/
@[expose] def SumOk1 (L : Launch) (g : Nat) (d : D) : Prop :=
  oCond (valueOf L g d) sum1Items ∧ (mNV L d).bytes = 4

/-- The run after a successful statistics poll accepts its operands. -/
@[expose] def StatsOk (L : Launch) (g : Nat) (w : Fin 4) (d : D) : Prop :=
  match w with
  | 1 => SumOk0 L g d
  | 2 => SumOk1 L g d
  | _ => True

theorem waitOk_lt {L : Launch} {g : Nat} {lp : Bool} {c : Fin 4} {d : D} (h : c.val < 3) :
    WaitOk L g lp c d ↔ packsOk (valueEx (valueOf L g d) []) (ldPacks lp c.val) = true := by
  unfold WaitOk
  simp only [h, ↓reduceIte]

theorem waitOk_max0 {L : Launch} {g : Nat} {d : D} : WaitOk L g false 3 d ↔ Max0Ok L g d := by
  unfold WaitOk
  simp only [show ¬ ((3 : Fin 4).val < 3) by decide, ↓reduceIte, Bool.false_eq_true]

theorem waitOk_max1 {L : Launch} {g : Nat} {d : D} : WaitOk L g true 3 d ↔ Max1Ok L g d := by
  unfold WaitOk
  simp only [show ¬ ((3 : Fin 4).val < 3) by decide, ↓reduceIte]

theorem expOk0_iff {L : Launch} {g : Nat} {d : D} :
    ExpOk0 L g d ↔ chainCond (valueOf L g d) exp0Pieces := by
  unfold ExpOk0
  rfl

theorem expOk1_iff {L : Launch} {g : Nat} {d : D} :
    ExpOk1 L g d ↔ chainCond (valueOf L g d) exp1Pieces := by
  unfold ExpOk1
  rfl

theorem statsOk_1 {L : Launch} {g : Nat} {d : D} : StatsOk L g 1 d ↔ SumOk0 L g d := Iff.rfl

theorem statsOk_2 {L : Launch} {g : Nat} {d : D} : StatsOk L g 2 d ↔ SumOk1 L g d := Iff.rfl

theorem statsOk_0 {L : Launch} {g : Nat} {d : D} : StatsOk L g 0 d := trivial

theorem statsOk_3 {L : Launch} {g : Nat} {d : D} : StatsOk L g 3 d := trivial

/- The conditions are opaque to evaluation: a proof uses them through these equations. -/
attribute [irreducible] WaitOk ExpOk0 ExpOk1 StatsOk

/-! ## The softmax warps as abstract states

The transitions of the softmax machine (`next`) and the invariant of a state (`Inv`). A load
may return any values: the state records the returned words (`loadW`), and the local run after
the implicit wait reads them. The machine continues when that run accepts them (`WaitOk`: the
packs, and after the last load the row maximum: no instruction faults) and the thread is dead
otherwise; likewise the exponentials after a tile's named barrier (`ExpOk0`, `ExpOk1`) and the
row sum after the statistics poll ending a tile (`StatsOk`). So the machine never gives up on a
thread. The values are those the code computes, which need not be numbers: the reference maximum
changes after the first tile's last load (to the value the `max.f32` tree computed, `rmax0V`, and
the words to the selected halves) and at the statistics poll ending a loop trip (to `mNV`), the
row sum at the second statistics poll of an item (`lsum0V`) and at the one ending a loop trip
(`lsum1V`): the code computes them in the segments that follow. -/

/-- The role's first state. -/
@[expose] def start : D := { site := .setMaxReg }

/-- After item `i`: the next item, or the tail. -/
@[expose] def nextItem (L : Launch) (g : Nat) (d : D) : D :=
  if d.i + 1 < items L g then { d with site := .statsW 0, i := d.i + 1, t := 0 }
  else { d with site := .statsW 3, i := d.i + 1, t := 0 }

/-- After a successful statistics poll. -/
@[expose] def afterStats (L : Launch) (d : D) : Fin 4 → D
  | 0 => { d with site := .sW false }
  | 1 => if trips L ≤ 1 then { d with site := .lSt, l := lsum0V L d }
    else { d with site := .sW true, l := lsum0V L d }
  | 2 =>
    let m' := mNV L d
    let l' := lsum1V L d
    if d.t + 2 < trips L then { d with site := .sW true, t := d.t + 1, m := m', l := l' }
    else { d with site := .lSt, t := d.t + 1, m := m', l := l' }
  | 3 => { d with site := .barEnd }

/-- The state after the implicit wait of load `c`. -/
@[expose] def afterLoad (lp : Bool) (c : Fin 4) (d : D) : D :=
  match c with
  | 0 => { d with site := .ld lp 1 }
  | 1 => { d with site := .ld lp 2 }
  | 2 => { d with site := .ld lp 3 }
  | 3 => if lp then { d with site := .alphaSt }
    else { d with site := .gen 0, w := half d.w, m := rmax0V d.w }

open Classical in
/-- The abstract successor after event `e`. -/
@[expose] def next (L : Launch) (g : Nat) (d : D) (e : Event) : Option (Option D) :=
  match d.site with
  | .setMaxReg => some (some { d with site := .bar0 })
  | .bar0 =>
    if 0 < items L g then some (some { d with site := .statsW 0, i := 0, t := 0 })
    else some (some { d with site := .statsW 3, i := 0, t := 0 })
  | .statsW w => match e.kind with
    | .wait _ _ ok _ _ =>
      if ok then (if StatsOk L g w d then some (some (afterStats L d w)) else none)
      else some (some d)
    | _ => none
  | .sW lp => match e.kind with
    | .wait _ _ ok _ _ => some (some (if ok then { d with site := .ld lp 0 } else d))
    | _ => none
  | .ld lp c => match e.kind with
    | .tc (.ld _ vals .s32x32b) =>
      some (some { d with site := .ldW lp c, w := loadW d.w c.val vals })
    | _ => none
  | .ldW lp c => if WaitOk L g lp c d then some (some (afterLoad lp c d)) else none
  | .alphaSt => some (some { d with site := .gen 1 })
  | .gen 0 => if ExpOk0 L g d then some (some { d with site := .pst false 0 }) else none
  | .gen 1 => if ExpOk1 L g d then some (some { d with site := .pst true 0 }) else none
  | .gen 2 => some (some (nextItem L g d))
  | .pst lp 0 => some (some { d with site := .pst lp 1 })
  | .pst lp 1 => some (some { d with site := .pst lp 2 })
  | .pst lp 2 => some (some { d with site := .pwait lp 0 })
  | .pst lp 3 => some (some { d with site := .pwait lp 1 })
  | .pwait lp 0 => some (some { d with site := .pArr lp })
  | .pwait lp 1 => some (some { d with site := .warpBar lp })
  | .pArr lp => some (some { d with site := .pst lp 3 })
  | .warpBar lp => some (some { d with site := .el lp })
  | .el lp => match e.kind with
    | .elect _ _ ld =>
      if laneOf L g = ld then some (some { d with site := .p2Arr lp })
      else some (some { d with site := .statsW (if lp then 2 else 1) })
    | _ => none
  | .p2Arr lp => some (some { d with site := .statsW (if lp then 2 else 1) })
  | .lSt => some (some { d with site := .gen 2 })
  | .barEnd => some (some { d with site := .exit })
  | .exit => none

/-- **The machine never gives up**: every successor is a state, or none (the thread is dead or
the event is not the site's). -/
theorem next_ne (L : Launch) (g : Nat) (d : D) (e : Event) : next L g d e ≠ some none := by
  intro h
  unfold next at h
  repeat' split at h
  all_goals simp_all

/-! ### The invariant of a state -/

structure Inv (L : Launch) (g : Nat) (d : D) : Prop where
  /-- The thread is a softmax thread. -/
  warp : warpOf L g < 8
  /-- An item site is in an item of the cluster; the tail is after all of them. -/
  item : d.site.inItem = true → d.i < items L g
  tail : d.site = .statsW 3 ∨ d.site = .barEnd ∨ d.site = .exit → d.i = items L g ∧ d.t = 0
  start : d.site = .setMaxReg ∨ d.site = .bar0 → d.i = 0 ∧ d.t = 0
  /-- The first tile is at trip `0`, a loop trip is one of the `n - 1`, the end of an item is
  after them. -/
  tile0 : d.site.tile0 = true → d.t = 0
  trip : d.site.inTrip = true → d.t + 1 < trips L
  last : d.site = .lSt ∨ d.site = .gen 2 → d.t + 1 = trips L
  /-- The row sum has four bytes (the start's `b32 0`, or an outcome of `add.f32`), so its store
  at `lSt` writes it unchanged. -/
  lBytes : d.l.bytes = 4

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

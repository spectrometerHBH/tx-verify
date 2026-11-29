-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.Sites
public import Kernels.FlashAttn4Fwd.Proof.Contracts
public import Kernels.FlashAttn4Fwd.Proof.Ref.LoaderWork
public import Lemmas.Flow.Widen
public import Mathlib.Tactic.FinCases

public section

/-! # The softmax warps: sites and states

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

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow

noncomputable section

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

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashKdaFwd.Proof.Ref.Assembly_DirectData
public import Kernels.FlashKdaFwd.Proof.Ref.Compute_Interface
public import Kernels.FlashKdaFwd.Proof.Ref.Chain
import Kernels.FlashKdaFwd.Proof.Ref.Compute_Reach
public import Kernels.FlashKdaFwd.Proof.Values.TileClaim
import Kernels.FlashKdaFwd.Proof.Ref.Store_Inv
public import Kernels.FlashKdaFwd.Proof.Ref.Startup_Shapes
public import Kernels.FlashKdaFwd.Proof.Ref.Producer_Loads
public import Kernels.FlashKdaFwd.Proof.Ref.Epilogue_Sites
public import Kernels.FlashKdaFwd.Proof.Ref.Kinds_Fires
import Kernels.FlashKdaFwd.Proof.Ref.Conversion_Inv
import Kernels.FlashKdaFwd.Proof.Ref.CarryLoad_Inv
public import Kernels.FlashKdaFwd.Proof.Protocol.UnionClass
import Kernels.FlashKdaFwd.Proof.Ref.Epilogue_Inv
public import Kernels.FlashKdaFwd.Proof.Ref.Source_Address
import Kernels.FlashKdaFwd.Proof.Ref.Assembly_DirectMem
public import Kernels.FlashKdaFwd.Proof.Values.Ends.Defs
public import Lemmas.Step.TensorDrain
public import Kernels.FlashKdaFwd.Proof.Contracts
import Kernels.FlashKdaFwd.Proof.Top.Safety
import Kernels.FlashKdaFwd.Proof.Schedule.Defs

open PTX.V5 (okPoll arrivesOn arrivals)

/-! # Proof assembly across tile phases -/

section

public section

/-!
# The tile loop's data half of "no undefined behaviour"

The two fields `matrixEv` and `tileNext` of `DataHalf` (`DirectData.lean`), for every consistent
execution under the launch precondition, from the conclusion of the induction over the tiles
(`Values.TileClaim`, `Proof/Values/TileClaim.lean`), which is taken as a hypothesis:

* `matrixEv`: the event of a compute thread at a followed state at a matrix site (the second
  event of an `ldmatrix`, an `mma.sync`, a `movmatrix`, the first event of an `stmatrix`) is not
  undefined behaviour;
* `tileNext`: after the event of a compute thread at a followed state at a site of the data path
  of the tile loop (`TileSite`: the matrix sites, the row read of an `ldmatrix`, the row write of
  an `stmatrix`, the eighteen scalar loads), the machine has a state again.

**Words.** A *compute thread* is a thread with index below 128 in its thread block; it is lane
`l` (below 32) of warp `w` (below 4) of block `c`, that is the thread
`c * L.block + 32 * w + l`. A *followed state* of thread `g` at position `k` is the state of
its machine before its `k`-th event (`Frame.stateAt (code L) X g k = some (some s)`, written
`At (code L) X g k s`). The *ordinal* `WarpMatrix.ordinal X g k` is the number of warp matrix
events among the first `k` events of the thread. A *position* of the Compute phase of the
reference layer (`Proof/Ref/Compute/Inv.lean`) is a pair of a tile `t` and an index `n < 268`
in the straight line of the tile's events: 0 and 1 are the two polls, 2 to 263 the events of
the data path, 264 to 267 the named barrier, the fence and the two arrivals. The *ledger* of
the phase is its count of the thread's earlier events by class; at position `n` of tile `t` it
has `182 * t + matOf n` matrix events and `t` named barriers (for `n < 265`).

**The proof.** The induction's invariant `Values.Val` puts a followed state of a compute lane
with `N` matrix events in one of four cases (`Values.Inv`). `tile_cases` shows that at a site
of the data path, before an event, only two of them occur, and these are exactly the two
premises of `TileClaim.alive`:

1. `SiteOk`: the lane is at a program point of count `N % 182` of tile `N / 182` and its data
   registers satisfy the table of that point. Then `TileClaim.matrix` gives that the event at a
   matrix site is a matrix event, and `TileClaim.alive` that the successor is followed.
2. `TailOk` (only when `N % 182 = 0` and `N / 182 ≥ 1`): the lane is in the tail of the tile
   before. A site of the tail that is a site of the data path is the row write of the last
   `stmatrix` (`matrixStoreWr 17 _`), which is the second premise of `TileClaim.alive`; it is no
   matrix site. The other sites of the tail are control sites (`not_tail`).
3. `Left`: the lane was at the site after the exit branch of the loop (`bar_7`, instruction
   3113) at an earlier position. Excluded by `not_left`: at that earlier position the chain
   (`Assembly.stage`, `Stage.of_pc_epilogue`) gives the exit ledger of the Compute phase, with
   one named barrier per tile of the sequence; at the present position it gives the ledger of
   a position of the data path of a tile `t` of the sequence (`tile_pos`), with `t` named
   barriers; a count of earlier events does not decrease along the trace.
4. `N = 0` and the lane has not been at the first `ldmatrix` (`¬ Entered`). Excluded by
   `entered`: the ledger of a position of the data path with no matrix event is that of one of
   the two events of the first `ldmatrix` of tile 0 (`first_table`), so the lane is there now.

No hypothesis remains besides the precondition, consistency and the claim. In particular the
phase facts `Values.LoopExit` and `Values.TileBound` are not needed: the count of named
barriers separates the tile loop from what follows it at every site of the data path, the row
write of the last `stmatrix` of the last tile included (where the count of matrix events does
not).

Everything except the two final theorems is in the namespace `Assembly.TileNoUb`.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly.TileNoUb
open PTX PTX.Proof PTX.Flow
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g k : Nat} {s : D}
  {e : Event}

/-! ### The sites of the data path -/

/-- A matrix site is a site of the data path of the tile loop. -/
theorem tile_of_matrix {site : Site} (h : MatrixSite site) : TileSite site := by
  cases site <;> first
    | exact False.elim h
    | trivial

/-- A matrix site, as the four alternatives of `TileClaim.matrix`. -/
theorem matrix_shape {site : Site} (h : MatrixSite site) :
    (∃ j row, site = .matrixLoadMx j row) ∨ (∃ j, site = .warpMma j) ∨
      (∃ j, site = .matrixMove j) ∨ ∃ j, site = .matrixStore j := by
  cases site with
  | matrixLoadMx j row => exact .inl ⟨j, row, rfl⟩
  | warpMma j => exact .inr (.inl ⟨j, rfl⟩)
  | matrixMove j => exact .inr (.inr (.inl ⟨j, rfl⟩))
  | matrixStore j => exact .inr (.inr (.inr ⟨j, rfl⟩))
  | _ => exact False.elim h

/-- The sites of the data path are instructions of the compute loop (2106 to 2944). -/
theorem tile_site_pc {site : Site} (h : TileSite site) : 2105 < site.pc ∧ site.pc ≤ 2944 := by
  have h1 : ∀ j : Fin 104, 2105 < (Site.warpMma j).pc ∧ (Site.warpMma j).pc ≤ 2944 := by
    decide +kernel
  have h2 : ∀ j : Fin 16, 2105 < (Site.matrixMove j).pc ∧ (Site.matrixMove j).pc ≤ 2944 := by
    decide +kernel
  have h3 : ∀ j : Fin 18, 2105 < (Site.matrixStore j).pc ∧ (Site.matrixStore j).pc ≤ 2944 := by
    decide +kernel
  have h4 : ∀ j : Fin 44, 2105 < (Site.matrixLoad j).pc ∧ (Site.matrixLoad j).pc ≤ 2944 := by
    decide +kernel
  have h5 : ∀ j : Fin 178, 159 ≤ j.val → j.val ≤ 176 →
      2105 < (Site.load j).pc ∧ (Site.load j).pc ≤ 2944 := by
    decide +kernel
  cases site with
  | warpMma j => exact h1 j
  | matrixMove j => exact h2 j
  | matrixStore j => exact h3 j
  | matrixStoreWr j row => exact h3 j
  | matrixLoad j => exact h4 j
  | matrixLoadMx j row => exact h4 j
  | load j => exact h5 j h.1 h.2
  | _ => exact False.elim h

/-- No site of the tail of a tile (`Values.TailSite`: the named barrier, the fence, the two
arrivals, the two polls, the barrier after the exit branch, five breakpoints) is a site of the
data path. -/
theorem not_tail {site : Site} (h : TileSite site) : ¬ Values.TailSite site := by
  rintro (r | r | r | r | r | r | r | r | r | r | r | r) <;>
    · rw [r] at h
      exact h

/-- The kinds of site (`Compute.SK`) of the data path of the tile loop. -/
@[expose]
def isBody : Compute.SK → Bool
  | .ld _ | .ldMx _ | .mma _ | .mv _ | .st _ | .stWr _ => true
  | .load j => decide (159 ≤ j.val) && decide (j.val ≤ 176)
  | _ => false

/-- The kind of a site of the data path is a kind of the data path. -/
theorem body_of_at {q : Compute.SK} {site : Site} (hat : q.At site) (h : TileSite site) :
    isBody q = true := by
  have hq := Compute.SK.at_iff.mp hat
  cases site <;> first
    | exact False.elim h
    | (simp only [Compute.SK.ofSite, Option.some.injEq] at hq
       subst hq
       first
         | rfl
         | (simp only [isBody, Bool.and_eq_true, decide_eq_true_eq]
            exact h))

/-- **The positions of the data path** of a tile are 2 to 263: after the two polls and before
the named barrier. -/
theorem body_table : ∀ n < 268, isBody (Compute.skOf n) = true → 2 ≤ n ∧ n < 264 := by
  decide +kernel

/-- **A position of the data path before the tile's first matrix event** is one of the two
events of the first `ldmatrix`. -/
theorem first_table : ∀ n < 268, isBody (Compute.skOf n) = true → Compute.matOf n = 0 →
    Compute.skOf n = .ld 0 ∨ Compute.skOf n = .ldMx 0 := by
  decide +kernel

/-! ### The position of a state at a site of the data path -/

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads)
include hpre hX hg

/-- **A followed state at a site of the data path is at a position of the data path** of a
tile `t` of the sequence, in the Compute phase of a compute thread: position `n` between 2 and
263, with that position's ledger. -/
theorem tile_pos (hk : k ≤ (X.tr g).length) (hσ : At (code L) X g k s)
    (hs : TileSite s.site) :
    tid g < 128 ∧ ∃ t n, 2 ≤ n ∧ n < 264 ∧ t < Compute.tilesOf P g ∧
      (Compute.skOf n).At s.site ∧
      Compute.ledOf L (g / L.block) ((X.tr g).take k) = Compute.led (.tile t n) := by
  obtain ⟨h1, h2⟩ := tile_site_pc hs
  obtain ⟨hr, j0, s0, -, -, -, hI⟩ := (stage hpre hX hg hk hσ).of_pc_compute h1 h2
  have hne : s.site ≠ .bar 5 := by
    intro h5
    rw [h5] at hs
    exact hs
  obtain ⟨t, n, hn, ht, -, hR, hled, -⟩ := Compute.Vals.tile_of hI hne
  have hat : (Compute.skOf n).At s.site := hR.site
  obtain ⟨hn2, hn264⟩ := body_table n hn (body_of_at hat hs)
  exact ⟨hr, t, n, hn2, hn264, ht, hat, hled⟩

/-- **A lane at a site of the data path has not left the tile loop**: it was not at the site
after the exit branch (`bar_7`) at an earlier position. At `bar_7` the thread has made one
named barrier per tile of its sequence (the exit ledger of the Compute phase, which the chain
keeps in the history record of the epilogue); at a position of the data path of tile `t` it
has made `t`, and `t` is below the number of tiles. -/
theorem not_left (he : X.get (g, k) = some e) (hσ : At (code L) X g k s)
    (hs : TileSite s.site) : ¬ Values.Left (L := L) X g k := by
  rintro ⟨k', hk', -, d', hσ', hs'⟩
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨hr, t, n, -, hn, ht, -, hled⟩ := tile_pos hpre hX hg hk.le hσ hs
  have hpc : d'.site.pc = 3113 := by
    rw [hs']
    rfl
  obtain ⟨j1, s1, hdone, hj1, -, -⟩ :=
    (stage hpre hX hg (by omega : k' ≤ (X.tr g).length) hσ').of_pc_epilogue (by omega)
      (.inl (noUb_of_lt hX (by omega)))
  obtain ⟨j0, s0, -, -, ⟨-, -, hO, -⟩ | ⟨hr4, -⟩ | ⟨hr5, -⟩⟩ := hdone.entry
  · have h1 : ((X.tr g).take j1).countP (Execution.isBarId 8) = Compute.tilesOf P g :=
      congrArg Compute.Led.bar8 hO.2.1
    have h2 : ((X.tr g).take k).countP (Execution.isBarId 8) = t + Compute.ind 265 n :=
      congrArg Compute.Led.bar8 hled
    have h3 := (List.take_sublist_take_left (l := X.tr g) (show j1 ≤ k by omega)).countP_le
      (p := Execution.isBarId 8)
    have h4 : Compute.ind 265 n = 0 := by
      unfold Compute.ind
      split
      · omega
      · rfl
    omega
  · unfold tid at hr
    unfold warp at hr4
    omega
  · unfold tid at hr
    unfold warp at hr5
    omega

/-- **A lane at a site of the data path that has made no matrix event is at the first
`ldmatrix`**, so it has entered the tile loop (`Values.Entered`). -/
theorem entered (hk : k ≤ (X.tr g).length) (hσ : At (code L) X g k s) (hs : TileSite s.site)
    (h0 : WarpMatrix.ordinal X g k = 0) : Values.Entered (L := L) X g k := by
  obtain ⟨-, t, n, -, hn, -, hat, hled⟩ := tile_pos hpre hX hg hk hσ hs
  have hm := Compute.Vals.mats_tile hled
  refine ⟨k, le_rfl, s, hσ, ?_⟩
  rcases first_table n (by omega) (body_of_at hat hs) (by omega) with h | h
  · rw [h] at hat
    exact .inl hat
  · rw [h] at hat
    exact .inr hat

end

/-! ### The cases of the induction's invariant at a site of the data path -/

/-- A launched compute thread is a lane of a compute warp of a thread block. -/
theorem lane_split (hg : g < L.threads) (hc : g % L.block < 128) :
    ∃ c w l, c < L.grid ∧ w < 4 ∧ l < 32 ∧ g = c * L.block + 32 * w + l := by
  refine ⟨g / L.block, g % L.block / 32, g % L.block % 32, ?_, by omega,
    Nat.mod_lt _ (by decide), ?_⟩
  · exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hg)
  · have h1 := Nat.div_add_mod g L.block
    rw [Nat.mul_comm] at h1
    omega

/-- **The state of a compute lane before an event at a site of the data path** satisfies one
of the two premises of `TileClaim.alive`: it is at a program point of its count with that
point's table (`Values.SiteOk`), or it is at the row write of the last `stmatrix` of a tile
with the carries of the next tile (`Values.TailOk`). The two other cases of the induction's
invariant, "the lane has left the loop" and "the lane has not entered it", do not occur at
such a site. -/
theorem tile_cases (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (T : Values.TileClaim P L mem0 X) {c w l : Nat} (hc : c < L.grid) (hw : w < 4)
    (hl : l < 32) (hgeq : g = c * L.block + 32 * w + l) (hg : g < L.threads)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (he : X.get (g, k) = some e)
    (hs : TileSite s.site) :
    Values.SiteOk (Values.blockInputs P mem0 c (WarpMatrix.ordinal X g k / 182)) w l
        (WarpMatrix.ordinal X g k % 182) s ∨
      (WarpMatrix.ordinal X g k % 182 = 0 ∧ 1 ≤ WarpMatrix.ordinal X g k / 182 ∧
        (∃ row, s.site = .matrixStoreWr 17 row) ∧
        Values.TailOk (Values.blockInputs P mem0 c (WarpMatrix.ordinal X g k / 182 - 1))
          (Values.blockInputs P mem0 c (WarpMatrix.ordinal X g k / 182)) w l s) := by
  subst hgeq
  have hk : k < (X.tr (c * L.block + 32 * w + l)).length :=
    (List.getElem?_eq_some_iff.mp he).1
  rcases T.val c w hc hw _ l hl k rfl s hσ with h | ⟨h0, h1, ht⟩ | ⟨-, -, hleft⟩ | ⟨h0, hne⟩
  · exact .inl h
  · rcases ht.1 with ⟨row, hrow, -⟩ | htail
    · exact .inr ⟨h0, h1, ⟨row, hrow⟩, ht⟩
    · exact (not_tail hs htail).elim
  · exact (not_left hpre hX hg he hσ hs hleft).elim
  · exact (hne (entered hpre hX hg hk.le hσ hs h0)).elim

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly.TileNoUb

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly
open PTX PTX.Flow
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **`DataHalf.matrixEv`**, verbatim: the event of a launched compute thread at a followed
state at a matrix site is not undefined behaviour. From the claim of the induction over the
tiles: the state satisfies the table of its program point, so the event is a matrix event. -/
theorem matrixEv (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (T : Values.TileClaim P L mem0 X) : ∀ g k s e, g < L.threads → g % L.block < 128 →
    Frame.stateAt (code L) X g k = some (some s) → MatrixSite s.site →
    X.get (g, k) = some e → ∀ pc f, e ≠ ⟨pc, .ub f⟩ := by
  intro g k s e hg hc hσ hs he pc f hub
  obtain ⟨c, w, l, hc', hw, hl, hgeq⟩ := TileNoUb.lane_split hg hc
  have hm : isMatrix e = true := by
    rcases TileNoUb.tile_cases hpre hX T hc' hw hl hgeq hg hσ he (TileNoUb.tile_of_matrix hs)
      with h | ⟨-, -, ⟨row, hrow⟩, -⟩
    · subst hgeq
      exact T.matrix c w hc' hw l hl k s e hσ he h (TileNoUb.matrix_shape hs)
    · rw [hrow] at hs
      exact hs.elim
  rw [hub] at hm
  cases hm

/-- **`DataHalf.tileNext`**, verbatim: after the event of a launched compute thread at a
followed state at a site of the data path of the tile loop, the machine has a state again. From
the claim of the induction over the tiles: the state satisfies the table of its program point,
or is at the row write of the last `stmatrix` of a tile with the carries of the next tile, and
in both cases no instruction up to the next event faults. -/
theorem tileNext (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (T : Values.TileClaim P L mem0 X) : ∀ g k s e, g < L.threads → g % L.block < 128 →
    Frame.stateAt (code L) X g k = some (some s) → TileSite s.site →
    X.get (g, k) = some e → ∃ s', Frame.stateAt (code L) X g (k + 1) = some (some s') := by
  intro g k s e hg hc hσ hs he
  obtain ⟨c, w, l, hc', hw, hl, hgeq⟩ := TileNoUb.lane_split hg hc
  have h := TileNoUb.tile_cases hpre hX T hc' hw hl hgeq hg hσ he hs
  subst hgeq
  exact T.alive c w hc' hw l hl k s e hσ he h

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly

end
end

section

public section

/-!
# The buffer region and the stores: owner functions and the tools of the assembly

`Buffers.lean` proves three contracts of the protocol layer for every consistent execution, by a
case split over the phase of the thread that makes an event (`Stage.lean`): the classification
of the accesses of the buffer region (`Protocol.UnionFacts`), the coverage of the source bytes of
the tensor stores (`Protocol.StoreCover`) and the shapes of the events that write global memory
(`Protocol.StoresIssued`). This file has what the three proofs share.

**Words.** A *block* is a thread block (a "CTA") of 192 threads; `tid g` is the index of thread
`g` in its block, `g / L.block` the block. A *compute thread* has `tid g < 128`; the *load
warp* is `warp g = 4`, the *store warp* `warp g = 5`; the *store leader* is thread 160 of its
block. The *buffer region* (the "union region" of the protocol layer, `InUnion L c`) is the
bytes at offsets 32768 to 98304 of a block's shared-memory window: the FP32 state buffer, whose
bytes are also the three input buffers and the two output buffers of the tile loop. A *followed
state* of thread `g` at position `k` is the state of the thread's machine before the thread's
`k`-th event (`At (code L) X g k s`). A *ledger* is a phase's count of the thread's earlier
events by class. An *mbarrier* is one of the eleven 8-byte synchronization objects of a block
(`Protocol.Bar`); a *poll* is an `mbarrier.try_wait`. *Undefined behaviour* is an event of kind
`.ub`.

## The owner functions

`owners P L : Protocol.Owners` names, for a byte, which of several concurrent writers writes it:

* `block l` (`Startup.stateBlock`): the index of the 4096-byte block of the FP32 state buffer
  that holds `l`: the one of the 16 tensor loads of the initial state that writes it;
* `piece l` (`Producer.pieceOf` of the offset of `l` in its input buffer): the position, among
  the 70 tensor loads of a tile, of the load that writes it;
* `out l` (`outOwner`): the compute thread that writes it in an output buffer: thread
  `32 * (x / 1024) + x % 512 / 16` for the byte at offset `x` of the buffer;
* `final l` (`Epilogue.finalOwner`): the compute thread that writes it in the final state.

## The share of the Compute phase

`Buffers.ComputeOwes P L X` states the four facts about the events of a compute thread in the
tile loop that the three contracts need (the classes `input` and `output` of an access, the
coverage of the output buffer at the arrival, the length and the frame of a row write). The
proofs of the contract fields take it as a hypothesis; `BuffersCompute.lean` proves it from the
Compute phase's invariant, so no hypothesis remains in `Buffers.lean`.

Everything here but `owners` is in the namespace `Assembly.Buffers`.

## The tools

* The history of a phase's entry (`left_startup`, …): a thread that has left the startup
  phase has polled the state mbarrier of its block (`polled_of_left`).
* `bars_*`: the number of `bar.sync 0` before a state of each phase (at most 3 in the startup,
  4 in the conversion loop, 5 at the carry loads, 6 in the tile loops).
* `fence_entry`, `event_entry`, `entry_bar_fence`: the sixth `bar.sync 0` (instruction 1402,
  the entry of the three tile loops) directly follows the proxy fence of instruction 1401.
* `kind_*`: the kinds of event of each phase, as a Boolean function of the kind (`convKind`,
  `carryKind`, `computeKind`, `prodKind`, `storeKind`, `epiKind`; the startup's is
  `Startup.phaseKind`), so that "this phase fires no such event" is `Bool.false_ne_true`.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly
open PTX PTX.Proof PTX.Flow
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Protocol (Owners Bar bar0Before bar0Pcs InUnion InInput InOutput
  InShared ThreadClass LoadClass StoreClass UnionFacts StoreCover StoresIssued storeLeader
  computeThread ctaTiles uses blockOf stageOf outByte outOff)

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-! ### The owner functions -/

namespace Buffers

/-- **The compute thread that writes a byte of an output buffer**: for the byte at offset `x`
of its 4096-byte buffer (the two buffers start at offset 86912 of the window), the thread with
index `32 * (x / 1024) + x % 512 / 16` in its block: warp `x / 1024`, lane `x % 512 / 16`. -/
@[expose]
def outOwner (P : Params) (l : Loc) : Nat :=
  32 * ((l.addr - (P.sharedBase + 86912)) % 4096 / 1024) +
    (l.addr - (P.sharedBase + 86912)) % 4096 % 512 / 16

end Buffers

/-- **The owner functions of the buffer region** (see the header). -/
@[expose]
def owners (P : Params) (L : Launch) : Owners where
  out := Buffers.outOwner P
  final := Epilogue.finalOwner P
  piece l := Producer.pieceOf ((l.addr - (L.sharedBase + 32768)) % 18048)
  block := Startup.stateBlock P

namespace Buffers

/-- The owner function `piece` in the form the Producer phase's export takes. -/
theorem owners_piece (P : Params) (L : Launch) (l : Loc) :
    (owners P L).piece l = Producer.pieceOf ((l.addr - (L.sharedBase + 32768)) % 18048) := by
  simp only [owners]

/-- The owner of a byte of an output buffer is one of the 128 compute threads. -/
theorem outOwner_lt (P : Params) (l : Loc) : outOwner P l < 128 := by
  unfold outOwner
  omega

/-! ### The share of the Compute phase, as a statement -/

/-- **The share of the Compute phase in the buffer contracts**: four facts about an event of a
compute thread `g` at a followed state `s` with the phase's invariant `Compute.Inv P L X g j0 k
s`, for a thread whose followed state `s0` at `j0` satisfied the entry condition `Compute.In`.
`BuffersCompute.lean` proves it (`computeOwes`). -/
structure ComputeOwes (P : Params) (L : Launch) (X : Execution) : Prop where
  /-- `UnionFacts.thread`, classes `input` and `output`: a thread access of a byte of the
  buffer region of a block `c` is of the thread's own block and is a read of the input buffer
  of its tile between the poll of `loadFull` and the arrival on `loadEmpty` of the stage, or
  a write of a byte the thread owns of the output buffer of its tile between the poll of
  `storeEmpty` and the arrival on `storeFull` of the stage; six `bar.sync 0` precede it. -/
  thread : ∀ {g j0 k c : Nat} {s0 s : D} {a : Acc} {w : Bool} {l : Loc} (O : Owners),
    O.out = outOwner P → g < L.threads → At (code L) X g j0 s0 → Compute.In P L X g j0 s0 →
    At (code L) X g k s → Compute.Inv P L X g j0 k s → X.Access (g, k) a w → a.Covers l →
    InUnion L c l → g / L.block = c ∧ ThreadClass L X O c g k w l
  /-- `StoreCover.out_cover`: at its arrival on `storeFull o` the thread has written, since its
  previous arrival on that mbarrier, every byte of output buffer `o` that it owns. -/
  out_cover : ∀ {g j0 k pc tx cnt : Nat} {s0 s : D} {rel : Bool} {sc : MbarScope} (o : Fin 2)
    {l : Loc}, g < L.threads → At (code L) X g j0 s0 → Compute.In P L X g j0 s0 →
    At (code L) X g k s → Compute.Inv P L X g j0 k s →
    X.get (g, k) = some ⟨pc, .arrive ((Bar.storeFull o).loc L (g / L.block)) tx cnt rel sc⟩ →
    InOutput L (g / L.block) o.val l → outOwner P l = g % L.block →
      ∃ i pcw aw bs, i < k ∧ X.get (g, i) = some ⟨pcw, .wr aw bs⟩ ∧ aw.Covers l ∧
        arrivals ((Bar.storeFull o).loc L (g / L.block)) ((X.tr g).take i) =
          arrivals ((Bar.storeFull o).loc L (g / L.block)) ((X.tr g).take k)
  /-- `StoreCover.matrix_len`: a write event of the phase (the second event of an `stmatrix`)
  carries as many bytes as its footprint. -/
  matrix_len : ∀ {g j0 k pc : Nat} {s0 s : D} {a : Acc} {bs : List Byte}, g < L.threads →
    At (code L) X g j0 s0 → Compute.In P L X g j0 s0 → At (code L) X g k s →
    Compute.Inv P L X g j0 k s → X.get (g, k) = some ⟨pc, .wr a bs⟩ → bs.length = a.size
  /-- The frame of the writes (`StoresIssued.elem`, `finalAsync`): a write event of the phase
  is in shared memory. -/
  wr_shared : ∀ {g j0 k pc : Nat} {s : D} {a : Acc} {bs : List Byte}, g < L.threads →
    At (code L) X g k s → Compute.Inv P L X g j0 k s → X.get (g, k) = some ⟨pc, .wr a bs⟩ →
      a.loc.space = .shared

/-! ### Counting `bar.sync 0` -/

/-- The number of `bar.sync 0` before a position does not decrease along the trace. -/
theorem bar0_mono (X : Execution) (g : Nat) {j k : Nat} (h : j ≤ k) :
    bar0Before X (g, j) ≤ bar0Before X (g, k) :=
  (List.take_sublist_take_left h).countP_le

/-! ### The history: the thread has left the startup phase -/

theorem left_startup {j k : Nat} {s : D} (h : StartupDone P L X g j s) (hjk : j ≤ k) :
    Startup.Left P L X g k := ⟨j, hjk, s, h.state, h.out.1⟩

theorem left_conversion {j k : Nat} {s : D} (h : ConversionDone P L X g j s)
    (hjk : j ≤ k) : Startup.Left P L X g k := by
  obtain ⟨j0, s0, h0, hlen, -⟩ := h.entry
  exact left_startup h0 (by omega)

theorem left_carry {j k : Nat} {s : D} (h : CarryLoadDone P L X g j s) (hjk : j ≤ k) :
    Startup.Left P L X g k := by
  obtain ⟨j0, s0, h0, hlen, -⟩ := h.entry
  exact left_conversion h0 (by omega)

theorem left_tile {j k : Nat} {s : D} (h : TileDone P L X g j s) (hjk : j ≤ k) :
    Startup.Left P L X g k := by
  obtain ⟨j0, s0, h0, hle, -⟩ := h.entry
  exact left_carry h0 (by omega)

/-- A thread that has left the startup phase has polled the state mbarrier of its block. -/
theorem polled_of_left (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hg : g < L.threads) {k : Nat} (h : Startup.Left P L X g k) :
    1 ≤ okPolls (Bar.state.loc L (g / L.block)) ((X.tr g).take k) :=
  Startup.Left.statePolled hpre hX hg h

/-! ### The number of `bar.sync 0` before a state of a phase -/

/-- At most three `bar.sync 0` precede a state of the startup phase. -/
theorem bars_startup {k : Nat} {s : D} (hI : Startup.InvE P X g k s) :
    bar0Before X (g, k) ≤ 3 := by
  obtain ⟨pos, -, hl, -⟩ := hI
  have h1 : bar0Before X (g, k) = (Startup.led g pos).bars := congrArg Startup.Led.bars hl
  rw [h1]
  by_contra h
  obtain rfl := Startup.led_bars3 (g := g) (pos := pos) (by omega)
  exact h (Nat.le_refl 3)

/-- At most four `bar.sync 0` precede a state of the Conversion phase. -/
theorem bars_conversion {j0 k : Nat} {s : D} (hI : Conversion.Inv P X g j0 k s) :
    bar0Before X (g, k) ≤ 4 := by
  obtain ⟨pos, -, hl, -⟩ := hI
  have h1 : bar0Before X (g, k) = (Conversion.led g pos).bars := congrArg Startup.Led.bars hl
  rw [h1]
  cases pos with
  | bar j =>
    have hj := j.isLt
    show 3 + j.val ≤ 4
    omega
  | _ => exact (by decide : (3 : Nat) ≤ 4)

/-- Five `bar.sync 0` precede a state of the CarryLoad phase. -/
theorem bars_carry {j0 k : Nat} {s : D} (hI : CarryLoad.Inv P X g j0 k s) :
    bar0Before X (g, k) = 5 := by
  obtain ⟨pos, -, hl, -⟩ := hI
  exact congrArg Startup.Led.bars hl

/-- Five `bar.sync 0` precede the exit of the CarryLoad phase (the entry of a tile loop). -/
theorem bars_entry {j : Nat} {s : D} (h : CarryLoadDone P L X g j s) :
    bar0Before X (g, j) = 5 := congrArg Startup.Led.bars h.out.2.1

/-- The event before the exit of the CarryLoad phase is the proxy fence of instruction 1401. -/
theorem fence_entry {j : Nat} {s : D} (h : CarryLoadDone P L X g j s) :
    0 < j ∧ X.get (g, j - 1) = some ⟨1401, .fenceProxy (.async (some (.shared .cta))) none⟩ :=
  h.out.2.2

/-- At most six `bar.sync 0` precede a state of the Compute phase. -/
theorem bars_compute {j0 k : Nat} {s : D} (hI : Compute.Inv P L X g j0 k s) :
    bar0Before X (g, k) ≤ 6 := by
  obtain ⟨pos, -, hl, -⟩ := hI
  have h1 : bar0Before X (g, k) = (Compute.led pos).bar0 := congrArg Compute.Led.bar0 hl
  rw [h1]
  cases pos with
  | entry => exact (by decide : (5 : Nat) ≤ 6)
  | tile t n => exact Nat.le_refl 6

/-- At most six `bar.sync 0` precede a state of the Producer phase. -/
theorem bars_producer {k : Nat} {s : D} (hI : Producer.Inv P L X g k s) :
    bar0Before X (g, k) ≤ 6 := by
  obtain ⟨pos, -, hl⟩ := hI
  have h1 : bar0Before X (g, k) = (Producer.led P g pos).bars := congrArg Producer.Led.bars hl
  rw [h1]
  cases pos with
  | entry => exact (by decide : (5 : Nat) ≤ 6)
  | _ => exact Nat.le_refl 6

/-- At most six `bar.sync 0` precede a state of the Store phase. -/
theorem bars_store {k : Nat} {s : D} (hI : Store.Inv P X g k s) : bar0Before X (g, k) ≤ 6 := by
  obtain ⟨pos, -, hl⟩ := hI
  have h1 : bar0Before X (g, k) = (Store.led (P.length (seqOf P g)) pos).bars :=
    congrArg Store.Led.bars hl
  rw [h1]
  by_cases hp : pos = .entry
  · subst hp
    exact (by decide : (5 : Nat) ≤ 6)
  · rw [Store.led_bars hp]

/-- Six `bar.sync 0` precede the entry of the epilogue. -/
theorem bars_tile {j : Nat} {s : D} (h : TileDone P L X g j s) : bar0Before X (g, j) = 6 :=
  h.into.2

/-- The thread entered the epilogue at the exit of its tile loop, in the form the epilogue's
exports take. -/
theorem entered_epilogue {j : Nat} {s : D} (h : TileDone P L X g j s) :
    Epilogue.Entered P L X g j := ⟨s, h.state, h.into⟩

/-! ### The entry of a tile loop: the sixth `bar.sync 0` -/

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
include hpre hX

/-- The event at the exit of the CarryLoad phase (the entry of a tile loop) is the `bar.sync 0`
of instruction 1402. -/
theorem event_entry {j : Nat} {s : D} (h : CarryLoadDone P L X g j s) {e : Event}
    (he : X.get (g, j) = some e) : e = ⟨1402, .bar 0 none .sync⟩ :=
  CarryLoad.exit_event hpre hX he h.state h.out.1

/-- Past the entry of a tile loop the thread has made its sixth `bar.sync 0`. -/
theorem bars_after {j k : Nat} {s : D} (h : CarryLoadDone P L X g j s)
    (hjk : j < k) (hk : k ≤ (X.tr g).length) : 6 ≤ bar0Before X (g, k) := by
  obtain ⟨e0, he0⟩ : ∃ e0, (X.tr g)[j]? = some e0 := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain rfl := event_entry hpre hX h he0
  have h1 : bar0Before X (g, j + 1) = bar0Before X (g, j) + 1 :=
    count_snoc (Execution.isBarId 0) he0
  have h2 := bar0_mono X g (show j + 1 ≤ k by omega)
  have h3 := bars_entry h
  omega

/-- **A `bar.sync 0` of a thread in a tile loop with five or seven earlier ones** is the one
at the loop's entry, and directly follows the proxy fence of instruction 1401: past the entry
the thread has made six, and (`hle`) a state of a tile loop has at most six before it. -/
theorem entry_bar_fence {j k : Nat} {s : D} (h : CarryLoadDone P L X g j s)
    (hjk : j ≤ k) (hk : k ≤ (X.tr g).length) (hle : bar0Before X (g, k) ≤ 6)
    (hb : bar0Before X (g, k) = 5 ∨ bar0Before X (g, k) = 7) :
    0 < k ∧ ∃ pcf, X.get (g, k - 1) =
      some ⟨pcf, .fenceProxy (.async (some (.shared .cta))) none⟩ := by
  rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
  · exact ⟨(fence_entry h).1, _, (fence_entry h).2⟩
  · have := bars_after hpre hX h hlt hk
    omega

end

/-! ### The kinds of event of each phase -/

/-- The kinds of event of the Conversion phase: reads, writes, the proxy fence, `bar.sync`,
and undefined behaviour (a store whose register does not convert). -/
@[expose]
def convKind : Kind → Bool
  | .rd .. | .wr .. | .ub .. | .fenceProxy .. | .bar .. => true
  | _ => false

/-- The kinds of event of the CarryLoad phase: reads and the proxy fence. -/
@[expose]
def carryKind : Kind → Bool
  | .rd .. | .fenceProxy .. => true
  | _ => false

/-- The kinds of event of the Compute phase: `bar.sync`, polls, arrivals, the proxy fence,
reads, writes, warp matrix events, and undefined behaviour. -/
@[expose]
def computeKind : Kind → Bool
  | .bar .. | .wait .. | .arrive .. | .fenceProxy .. | .rd .. | .wr .. | .matrix .. | .ub .. =>
    true
  | _ => false

/-- The kinds of site of the Compute phase. -/
@[expose]
def computeSite : SiteKind → Bool
  | .mbarWait | .matrixLoad | .matrixLoadMx | .warpMma | .matrixMove | .matrixStore
  | .matrixStoreWr | .load | .bar | .fenceProxy | .mbarArrive => true
  | _ => false

/-- The kinds of event of the Producer phase: `bar.sync`, polls, arrivals, tensor loads. -/
@[expose]
def prodKind : Kind → Bool
  | .bar .. | .wait .. | .arrive .. | .tensorIssue .. => true
  | _ => false

/-- The kinds of event of the Store phase: `bar.sync`, polls, arrivals, tensor stores, group
commits and waits, reads, writes, and undefined behaviour (a global store whose register does
not convert). -/
@[expose]
def storeKind : Kind → Bool
  | .bar .. | .wait .. | .arrive .. | .tensorStore .. | .bulkCommit | .bulkWait .. | .rd ..
  | .wr .. | .ub .. => true
  | _ => false

/-- The kinds of event of the epilogue: `bar.sync`, the proxy fence, writes, tensor stores, a
group commit and wait, the exit, and undefined behaviour (a store whose register does not
convert). -/
@[expose]
def epiKind : Kind → Bool
  | .bar .. | .fenceProxy .. | .wr .. | .tensorStore .. | .bulkCommit | .bulkWait .. | .exit
  | .ub .. => true
  | _ => false

/-- An event fired at a site of the Compute phase is of a kind of the Compute phase. -/
theorem computeKind_of_fired {kd : Kind} {κ : SiteKind} (hκ : computeSite κ = true)
    (h : firedAt kd κ = true) : computeKind kd = true := by
  cases κ <;> first | (cases hκ; done) | (cases kd <;> first | rfl | cases h)

/-- A state of the Compute phase is at a site of one of the phase's kinds. -/
theorem computeSite_of {pos : Compute.Pos} {s : D} (h : Compute.RefAt P L g pos s) :
    computeSite s.site.kind = true := by
  cases pos with
  | entry =>
    have hs : s.site = .bar 5 := h.site
    rw [hs]
    rfl
  | tile t n =>
    have hs : (Compute.skOf n).At s.site := h.site
    generalize Compute.skOf n = sk at hs
    cases sk with
    | ldMx j =>
      obtain ⟨row, hs⟩ := hs
      rw [hs]
      rfl
    | stWr j =>
      obtain ⟨row, hs⟩ := hs
      rw [hs]
      rfl
    | _ =>
      have hs' : s.site = _ := hs
      rw [hs']
      rfl

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads) {k : Nat} {s : D} {e : Event} (he : X.get (g, k) = some e)
  (hσ : At (code L) X g k s)
include hpre hX hg he hσ

/-- **The event at a state of the startup phase**, in closed form, with the position and the
ledger. -/
theorem ev_startup (hI : Startup.InvE P X g k s) :
    ∃ pos, Startup.RefAt P g pos s ∧
      Startup.ledOf ((X.tr g).take k) = Startup.led g pos ∧ Startup.Ev P L g pos e := by
  rcases Startup.event_at hpre hX hg he hσ with h | h
  · exact h
  · exact absurd h hI.inv.not_left

/-- The kind of an event at a state of the startup phase. -/
theorem kind_startup (hI : Startup.InvE P X g k s) : Startup.phaseKind e.kind = true := by
  obtain ⟨pos, -, -, hev⟩ := ev_startup hpre hX hg he hσ hI
  exact hev.phaseKind

/-- The kind of an event at a state of the Conversion phase. -/
theorem kind_conversion {j0 : Nat} (hI : Conversion.Inv P X g j0 k s) :
    convKind e.kind = true := by
  obtain ⟨pos, -, -, -, hev⟩ := Conversion.event_at hpre hX hg he hσ hI
  rcases hev.phaseKind with ⟨a, bs, h⟩ | ⟨a, bs, h⟩ | ⟨f, h⟩ | h | h <;> rw [h] <;> rfl

/-- The kind of an event at a state of the CarryLoad phase. -/
theorem kind_carry {j0 : Nat} (hI : CarryLoad.Inv P X g j0 k s) : carryKind e.kind = true := by
  obtain ⟨pos, -, hev, -⟩ := CarryLoad.event_at hpre hX hg he hσ hI
  rcases hev.kind_cases with ⟨a, bs, h, -⟩ | ⟨px, sc, h⟩ <;> rw [h] <;> rfl

omit hg in
/-- The kind of an event at a state of the Compute phase. -/
theorem kind_compute {j0 : Nat} (hI : Compute.Inv P L X g j0 k s) :
    computeKind e.kind = true := by
  obtain ⟨pos, hr, -⟩ := hI
  exact computeKind_of_fired (computeSite_of hr) (site_fires (sounds hpre) hX he hσ)

/-- **The event at a state of the Producer phase**, in closed form, with the position and the
ledger. -/
theorem ev_producer (hw : warp g = 4) (hI : Producer.Inv P L X g k s) :
    ∃ pos, Producer.RefAt P g pos s ∧
      Producer.ledOf L (g / L.block) ((X.tr g).take k) = Producer.led P g pos ∧
      Producer.Ev P L g pos e := by
  obtain ⟨pos, w, p, x, rfl, hr, hl, hev, -⟩ := Producer.producer_good hpre hX hg hw he hσ hI
  exact ⟨pos, hr, hl, hev⟩

/-- The kind of an event at a state of the Producer phase. -/
theorem kind_producer (hw : warp g = 4) (hI : Producer.Inv P L X g k s) :
    prodKind e.kind = true := by
  obtain ⟨pos, -, -, hev⟩ := ev_producer hpre hX hg he hσ hw hI
  cases pos with
  | entry => rw [show e = _ from hev]; rfl
  | poll c u => obtain ⟨ok, rfl⟩ := hev; rfl
  | arrive c u => rw [show e = _ from hev]; rfl
  | load c u i => rw [show e = _ from hev]; rfl
  | tail j => obtain ⟨ok, rfl⟩ := hev; rfl

/-- The kind of an event at a state of the Store phase. -/
theorem kind_store (hI : Store.Inv P X g k s) : storeKind e.kind = true := by
  obtain ⟨pos, -, -, hev, -⟩ := Store.store_good hpre hX hg he hσ hI
  cases pos with
  | entry => rw [show e = _ from hev]; rfl
  | wait t => obtain ⟨ok, rfl⟩ := hev; rfl
  | ts t i => rw [show e = _ from hev]; rfl
  | commit t => rw [show e = _ from hev]; rfl
  | ld0 t row c => obtain ⟨bs, -, rfl⟩ := hev; rfl
  | ld1 t row c v0 => obtain ⟨bs, -, rfl⟩ := hev; rfl
  | ld2 t row c v0 v1 => obtain ⟨bs, -, rfl⟩ := hev; rfl
  | ld3 t row c v0 v1 v2 => obtain ⟨bs, -, rfl⟩ := hev; rfl
  | gst t row c j => rcases hev with ⟨v, -, rfl⟩ | ⟨f, -, rfl⟩ <;> rfl
  | bwait t => rw [show e = _ from hev]; rfl
  | arrive t => rw [show e = _ from hev]; rfl

omit hσ in
/-- The kind of an event of a thread in the epilogue. -/
theorem kind_epilogue {j0 : Nat} {s0 : D} (past : TileDone P L X g j0 s0) (hj : j0 ≤ k) :
    epiKind e.kind = true := by
  rcases Epilogue.kind_in hpre hX hg (entered_epilogue past) hj he with
    ⟨f, h⟩ | ⟨a, bs, h⟩ | h | h | ⟨al, sp, h⟩ | h | h | h <;> rw [h] <;> rfl

end

/-! ### Accesses, roles, and the two result arrays -/

/-- **The event of a thread access**: a read, a write (then the access writes), or an atomic
read-modify-write of the access's footprint. -/
theorem access_event {k : Nat} {a : Acc} {w : Bool} (h : X.Access (g, k) a w) :
    ∃ e, X.get (g, k) = some e ∧ ((∃ bs, e.kind = .rd a bs) ∨
      (∃ bs, e.kind = .wr a bs ∧ w = true) ∨ ∃ o n, e.kind = .rmw a o n) := by
  rcases h with ⟨bs, ⟨pc, he⟩, -⟩ | ⟨bs, ⟨pc, he⟩, rfl⟩ | ⟨o, n, pc, he⟩
  · exact ⟨_, he, .inl ⟨bs, rfl⟩⟩
  · exact ⟨_, he, .inr (.inl ⟨bs, rfl, rfl⟩)⟩
  · exact ⟨_, he, .inr (.inr ⟨o, n, rfl⟩)⟩

/-- An event of the class "`bar.sync 0`" is a barrier event with barrier 0. -/
theorem bar0_of_isBarId {e : Event} (h : Execution.isBarId 0 e = true) :
    ∃ pc cnt mode, e = ⟨pc, .bar 0 cnt mode⟩ := by
  obtain ⟨pc, kd⟩ := e
  cases kd with
  | bar id cnt mode =>
    obtain rfl : id = 0 := by simpa [Execution.isBarId] using h
    exact ⟨pc, cnt, mode, rfl⟩
  | _ => cases h

/-- Compute thread `a` of block `c`: its block and its index in the block. -/
theorem computeThread_role (hpre : Pre P L mem0) (c : Nat) (a : Fin 128) :
    computeThread L c a / L.block = c ∧ computeThread L c a % L.block = a.val ∧
      tid (computeThread L c a) = a.val := by
  have h1 : computeThread L c a % L.block = a.val :=
    Protocol.thr_mod hpre.block (by have := a.isLt; omega)
  exact ⟨Protocol.computeThread_div hpre.block a, h1, (block_mod hpre).symm.trans h1⟩

/-- A compute thread is in neither the load warp nor the store warp. -/
theorem not_warp45 (ht : tid g < 128) : warp g ≠ 4 ∧ warp g ≠ 5 := by
  unfold tid at ht
  unfold warp
  omega

/-- The store leader of the block of sequence `sq` and head `h`: its block, its index in the
block (160: lane 0 of the store warp), its sequence and its head. -/
theorem storeLeader_role (hpre : Pre P L mem0) {sq h : Nat} (hs : sq < P.sequences) :
    storeLeader L (blockOf P sq h) / L.block = blockOf P sq h ∧
      tid (storeLeader L (blockOf P sq h)) = 160 ∧ warp (storeLeader L (blockOf P sq h)) = 5 ∧
      lane (storeLeader L (blockOf P sq h)) = 0 ∧
      seqOf P (storeLeader L (blockOf P sq h)) = sq ∧
      headOf P (storeLeader L (blockOf P sq h)) = h := by
  have hd : storeLeader L (blockOf P sq h) / L.block = blockOf P sq h :=
    Protocol.thr_div hpre.block (by decide)
  have hm : storeLeader L (blockOf P sq h) % L.block = 160 :=
    Protocol.thr_mod hpre.block (by decide)
  rw [hpre.block] at hd hm
  refine ⟨by rw [hpre.block]; exact hd, hm, ?_, ?_, ?_, ?_⟩
  · unfold warp; omega
  · unfold lane; omega
  · unfold seqOf
    rw [hd]
    exact Protocol.blockOf_mod hs
  · unfold headOf
    rw [hd]
    exact Protocol.blockOf_div hs

/-- **No byte is both an output byte and a final-state byte**: the two arrays are apart
(`Pre.outputApartFinal`). -/
theorem out_ne_state (hpre : Pre P L mem0) {l : Loc} (ho : P.OutputByte l)
    (hs : P.StateByte l) : False := by
  obtain ⟨k1, hk1, rfl⟩ := Top.outputByte_range ho
  obtain ⟨k2, hk2, h⟩ := Top.stateByte_range hs
  have hap := hpre.outputApartFinal
  simp only [Loc.mk.injEq, true_and] at h
  unfold Apart at hap
  omega

/-! ### Phase by phase: what the three contracts need beyond the phases' exports -/

/-- The entry of the CarryLoad phase in the form its exports take, from the history. -/
theorem entered_carry {j : Nat} {s : D} (h : ConversionDone P L X g j s) :
    ∃ j0, CarryLoad.Entered P L X g j0 j := by
  obtain ⟨j0, s0, hs, hlen, -⟩ := h.entry
  exact ⟨j0, hs.firstOut, hlen, s, h.state, h.out⟩

/-- Among the barrier sites, only the one of instruction 2913 is a position of a tile of the
Compute phase. -/
theorem bar_idx : ∀ j : Fin 10, Compute.skTab.idxOf (.bar j) < 268 → j = 6 := by
  decide +kernel

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
include hpre hX

/-- **A barrier event at a state of the Compute phase** is the `bar.sync 0` of the entry (five
`bar.sync 0` before it) or the named barrier 8 of a tile (instruction 2913). -/
theorem bar_compute {j0 k pc id : Nat} {cnt : Option Nat} {mode : BarMode} {s : D}
    (he : X.get (g, k) = some ⟨pc, .bar id cnt mode⟩) (hσ : At (code L) X g k s)
    (hI : Compute.Inv P L X g j0 k s) : bar0Before X (g, k) = 5 ∨ id = 8 := by
  obtain ⟨pos, hr, hl, -⟩ := hI
  cases pos with
  | entry => exact .inl (congrArg Compute.Led.bar0 hl)
  | tile t n =>
    right
    have hn : n < 268 := hr.facts.pos
    obtain ⟨j, hs⟩ := bar_site (sounds hpre) hX he hσ rfl
    have hat : (Compute.skOf n).At s.site := hr.site
    have hn' : n = Compute.skTab.idxOf (.bar j) :=
      Compute.pos_of_site hn hat (by rw [hs]; rfl)
    obtain rfl : j = 6 := bar_idx j (by omega)
    obtain rfl : n = 264 := hn'.trans (by decide +kernel)
    obtain ⟨site, w, p, x⟩ := s
    obtain rfl : site = .bar 6 := hs
    obtain ⟨tt, ins, o, hat', -, hc, hf⟩ := Frame.fired_site (sounds hpre) hX he hσ
    have h8 := Compute.ev_bar8 hpre hr.facts hat' hc hf
    cases h8
    rfl

/-- **A state of the Producer phase is not past the phase**: a thread that has left the load
loop is in the epilogue, at an instruction from 3113 on. -/
theorem producer_not_left (hg : g < L.threads) (hr : warp g = 4) {k : Nat} {s : D}
    (hk : k ≤ (X.tr g).length) (hσ : At (code L) X g k s) (hI : Producer.Inv P L X g k s) :
    ¬ Producer.Left P L X g k := by
  rintro ⟨j, hj, s1, hσ1, ho⟩
  have hW := Epilogue.epilogue_weak hpre hX hg hσ1 (Epilogue.in_of_producer hr ho) hj hk hσ
  have h1 := pc_epilogue hW
  have h2 := pc_producer hI
  omega

/-- **An event with seven or more `bar.sync 0` before it is an event of the epilogue**: the
thread's seventh `bar.sync 0` (the one with six before it) is the epilogue's first event. The
event itself may be of any kind, also undefined behaviour. -/
theorem epi_of_bars {k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hb : 7 ≤ bar0Before X (g, k)) : ∃ j0 s0, TileDone P L X g j0 s0 ∧ j0 < k := by
  have hg := Frame.lt_of_get hX he
  obtain ⟨j, ej, hjk, hej, hbar, hcnt⟩ := exists_nthEv (X := X) (p := Execution.isBarId 0)
    (g := g) (k := k) (n := 6) hb
  obtain ⟨pc, cnt, mode, rfl⟩ := bar0_of_isBarId hbar
  have hcnt' : bar0Before X (g, j) = 6 := hcnt
  obtain ⟨s, hσ, hst, hub⟩ := event_stage hpre hX hej (fun f h => by cases h)
  cases hst with
  | startup hI =>
    have := bars_startup hI
    omega
  | conversion past hj hI =>
    have := bars_conversion hI
    omega
  | carryLoad past hj hI =>
    have := bars_carry hI
    omega
  | compute hr past hj hin hI => rcases bar_compute hpre hX hej hσ hI with h | h <;> omega
  | producer hr past hj hen hI =>
    obtain ⟨pos, -, hl, hev⟩ := ev_producer hpre hX hg hej hσ hr hI
    have h5 : bar0Before X (g, j) = 5 := (Producer.bar_shape hl hev).2.2.2.2.2
    omega
  | store hr past hj hin hI hW =>
    have h5 := (Store.bar_store hpre hX hg hej hσ (hI hub)).2.2.2.2.2
    omega
  | epilogue past hj hW hI => exact ⟨_, _, past, by omega⟩

end

end Buffers

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly

end
end

section

public section

/-!
# The buffer region and the stores, for every consistent execution

Three contracts of the protocol layer, proved for every consistent execution of the FlashKDA
forward kernel from the exports of the seven phases of the reference layer:

    theorem unionFacts (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X) :
        UnionFacts L X (ctaTiles P) (owners P L)
    theorem storeCover (hpre) (hX) : StoreCover L X (owners P L)
    theorem storesIssued (hpre) (hX) : StoresIssued P L X

* `Protocol.UnionFacts` (`Proof/Protocol/UnionClass.lean`): every access of the buffer region
  (offsets 32768 to 98304 of a block's shared-memory window: the FP32 state buffer, whose bytes
  are also the input and output buffers of the tile loop) has its class;
* `Protocol.StoreCover` (`StoreCover.lean`): the bytes a tensor store reads have been written;
* `Protocol.StoresIssued` (`ResultGlue.lean`): what the events that write global memory are,
  and that the store leader has issued them all when it exits.

`owners P L` (`BuffersLib.lean`) are the owner functions: which load or which compute thread
writes a byte. The words used below (block, compute thread, store leader, followed state,
ledger, mbarrier, poll) are defined in the header of `BuffersLib.lean`.

## Method

Each field is about an event of one thread. `event_stage` (`Tracked.lean`) gives the followed
state before the event and the phase it is in (`Stage`: startup, Conversion, CarryLoad, one of
the three tile loops Compute / Producer / Store by the thread's role, epilogue), with the
phase's invariant and the history of the earlier phases. In each of the seven cases either the
phase's export for the field applies, or the phase fires no event of that kind (`kind_*`), or
the number of `bar.sync 0` before the event rules the phase out (`bars_*`). The proofs of the
single fields are in the namespace `Buffers`, one theorem per field, with the field's name.

* `UnionFacts.thread`: the Conversion and the CarryLoad phase (class `early`:
  `Conversion.union_early`, `CarryLoad.union_thread_carry`), the Compute phase (`input`,
  `output`: `ComputeOwes.thread`), the Store phase (`leader`: `Store.thread_store`), the
  epilogue (`final`: `Epilogue.wr_final`);
* `UnionFacts.load`: the startup (`init`: `Startup.union_load_startup`) and the Producer phase
  (`tile`: `Producer.unionLoad_producer`);
* `UnionFacts.store`, `StoreCover.store_in`: the Store phase (`tile`: `Store.store_store`) and
  the epilogue (`final`: `Epilogue.ts_final`);
* `UnionFacts.bar_fence`: the entry of a tile loop (the sixth `bar.sync 0`: the exit condition
  of the CarryLoad phase has the fence) and the epilogue (the eighth: `Epilogue.bar_fence`);
* `UnionFacts.store_bar_wait`: `Store.store_wait_after`, `Epilogue.store_bar_wait`;
* `UnionFacts.polled`: the exit ledger of the Compute phase, kept by `Epilogue.polls_in`;
* `StoreCover.out_cover`, `matrix_len`: the Compute phase (`ComputeOwes`);
* `StoreCover.final_cover`: `Epilogue.final_cover_bar`;
* `StoreCover.out_lt`, `final_lt`: `outOwner_lt`, `Epilogue.finalOwner_lt`;
* `StoresIssued.tile`, `elem`, `outIssued`: `Store.tile_store`, `elem_store`,
  `outIssued_store`;
* `StoresIssued.final`, `stateIssued`: `Epilogue.ts_state`, `state_issued`;
* `StoresIssued.finalAsync`: the frames of the write events of the phases.

Two facts are used across fields. An event with seven or more `bar.sync 0` before it is an
event of the epilogue, whatever its kind (`epi_of_bars`: through the thread's seventh
`bar.sync 0`, so the event itself may be undefined behaviour). A tensor store is issued in the
Store phase or in the epilogue (`store_cases`), a write event that covers a global byte in the
Store phase (`wr_global`), an exit in the epilogue (`exit_epilogue`). That a store of a tile
writes no byte of the final state and a store of the final state no byte of the output is the
precondition's "the two arrays are apart" (`out_ne_state`).

## Hypotheses

None beyond the precondition and consistency. The share of the Compute phase
(`Buffers.ComputeOwes P L X`: the classes `input` and `output`, the coverage of the output
buffer at the arrival, the length and the frame of a row write) is a hypothesis `hO` of the
theorems of the single fields and is proved in `BuffersCompute.lean` (`Buffers.computeOwes`).
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly
open PTX PTX.Proof PTX.Flow
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Protocol (Owners Bar bar0Before bar0Pcs InUnion InInput InOutput
  InShared ThreadClass LoadClass StoreClass UnionFacts StoreCover StoresIssued storeLeader
  computeThread ctaTiles uses blockOf stageOf outByte outOff stmatrixPcs)

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace Buffers

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
include hpre hX

/-! ### `UnionFacts` -/

/-- **`UnionFacts.thread`**: a thread access of a byte of the buffer region is of the thread's
own block, follows the thread's successful poll of the state mbarrier, and has one of the five
classes: `early` in the Conversion and the CarryLoad phase, `input` or `output` in the Compute
phase (its share `hO`), `leader` in the Store phase, `final` in the epilogue. The startup
phase only reads global memory and the Producer phase has no memory access. -/
theorem thread (hO : ComputeOwes P L X) {g i c : Nat} {a : Acc} {w : Bool} {l : Loc}
    (hacc : X.Access (g, i) a w) (hcov : a.Covers l) (hin : InUnion L c l) :
    g / L.block = c ∧ 1 ≤ okPolls (Bar.state.loc L c) ((X.tr g).take i) ∧
      ThreadClass L X (owners P L) c g i w l := by
  obtain ⟨e, he, hk⟩ := access_event hacc
  have hg := Frame.lt_of_get hX he
  obtain ⟨s, hσ, hst, hub⟩ := event_stage hpre hX he (fun f h => by
    rcases hk with ⟨bs, h'⟩ | ⟨bs, h', -⟩ | ⟨o, n, h'⟩ <;> rw [h'] at h <;> cases h)
  cases hst with
  | startup hI =>
    exfalso
    have hkd := kind_startup hpre hX hg he hσ hI
    rcases hk with ⟨bs, h⟩ | ⟨bs, h, -⟩ | ⟨o, n, h⟩
    · obtain ⟨pc, kd⟩ := e
      dsimp only at h
      subst h
      rcases Startup.read_startup hpre hX hg he hσ with ⟨j, -, rfl, -⟩ | hleft
      · have h1 : l.space = .global := hcov.1
        rw [hin.1] at h1
        cases h1
      · exact hI.inv.not_left hleft
    · rw [h] at hkd
      exact Bool.false_ne_true hkd
    · rw [h] at hkd
      exact Bool.false_ne_true hkd
  | conversion past hj hI =>
    exact Conversion.union_early hpre hX hg past.state past.conversion_in hj hσ hI hacc hcov hin
  | carryLoad past hj hI =>
    obtain ⟨j0, hen⟩ := entered_carry past
    exact CarryLoad.union_thread_carry hpre hX hg hen hσ hI hacc hcov hin
  | compute hr past hj hin' hI =>
    obtain ⟨rfl, hc⟩ := hO.thread (owners P L) rfl hg past.state hin' hσ hI hacc hcov hin
    exact ⟨rfl, polled_of_left hpre hX hg (left_carry past hj), hc⟩
  | producer hr past hj hen hI =>
    have hkd := kind_producer hpre hX hg he hσ hr hI
    rcases hk with ⟨bs, h⟩ | ⟨bs, h, -⟩ | ⟨o, n, h⟩ <;> rw [h] at hkd <;>
      exact (Bool.false_ne_true hkd).elim
  | store hr past hj hin' hI hW =>
    exact Store.thread_store hpre hX hg hacc hcov hin hσ (hI hub)
  | epilogue past hj hW hI =>
    have hkd := kind_epilogue hpre hX hg he past hj
    rcases hk with ⟨bs, h⟩ | ⟨bs, h, rfl⟩ | ⟨o, n, h⟩
    · rw [h] at hkd
      exact (Bool.false_ne_true hkd).elim
    · obtain ⟨pc, kd⟩ := e
      dsimp only at h
      subst h
      obtain ⟨ht, hb7, hu, hown⟩ :=
        Epilogue.wr_final hpre hX hg (entered_epilogue past) hj he hcov
      obtain rfl : g / L.block = c := hu.2.1.symm.trans hin.2.1
      exact ⟨rfl, polled_of_left hpre hX hg (left_tile past hj),
        .final ⟨g % L.block, ht⟩ (Protocol.thr_eq hpre.block g).symm rfl hb7 hown⟩
    · rw [h] at hkd
      exact (Bool.false_ne_true hkd).elim

/-- **`UnionFacts.load`**: a tensor load that writes a byte of the buffer region is a load of
the initial state (the startup phase: class `init`) or a load of a tile (the Producer phase:
class `tile`). No other phase issues a tensor load. -/
theorem load {g i pc al x y z c : Nat} {sp : TensorCopy.Spec} {l : Loc}
    (he : X.get (g, i) = some ⟨pc, .tensorIssue al sp⟩)
    (hw : TensorCopy.writeLoc sp x y z = some l) (hin : InUnion L c l) :
    LoadClass L X (owners P L) c g i sp l := by
  have hg := Frame.lt_of_get hX he
  have hlt : i < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨s, hσ, hst, hub⟩ := event_stage hpre hX he (fun f h => by cases h)
  cases hst with
  | startup hI =>
    rcases Startup.union_load_startup hpre hX hg (O := owners P L) rfl he hw hin hσ with h | h
    · exact h
    · exact absurd h hI.inv.not_left
  | conversion past hj hI => exact (Bool.false_ne_true (kind_conversion hpre hX hg he hσ hI)).elim
  | carryLoad past hj hI => exact (Bool.false_ne_true (kind_carry hpre hX hg he hσ hI)).elim
  | compute hr past hj hin' hI => exact (Bool.false_ne_true (kind_compute hpre hX he hσ hI)).elim
  | producer hr past hj hen hI =>
    rcases Producer.unionLoad_producer hpre hX hg hr hen hj (O := owners P L)
      (owners_piece P L) he hσ hw hin with h | h
    · exact h
    · exact absurd h (producer_not_left hpre hX hg hr hlt.le hσ hI)
  | store hr past hj hin' hI hW =>
    exact (Bool.false_ne_true (kind_store hpre hX hg he hσ (hI hub))).elim
  | epilogue past hj hW hI =>
    exact (Bool.false_ne_true (kind_epilogue hpre hX hg he past hj)).elim

/-- A tensor store is issued by a thread in the Store phase or in the epilogue: the two cases
of every statement about a tensor store. -/
theorem store_cases {g i pc al : Nat} {sp : TensorStore.Spec}
    (he : X.get (g, i) = some ⟨pc, .tensorStore al sp⟩) :
    (∃ s j0 s0, At (code L) X g i s ∧ CarryLoadDone P L X g j0 s0 ∧ j0 ≤ i ∧
      Store.In P X g j0 s0 ∧ Store.Inv P X g i s) ∨
    ∃ j0 s0, TileDone P L X g j0 s0 ∧ j0 ≤ i := by
  have hg := Frame.lt_of_get hX he
  obtain ⟨s, hσ, hst, hub⟩ := event_stage hpre hX he (fun f h => by cases h)
  cases hst with
  | startup hI => exact (Bool.false_ne_true (kind_startup hpre hX hg he hσ hI)).elim
  | conversion past hj hI => exact (Bool.false_ne_true (kind_conversion hpre hX hg he hσ hI)).elim
  | carryLoad past hj hI => exact (Bool.false_ne_true (kind_carry hpre hX hg he hσ hI)).elim
  | compute hr past hj hin' hI => exact (Bool.false_ne_true (kind_compute hpre hX he hσ hI)).elim
  | producer hr past hj hen hI =>
    exact (Bool.false_ne_true (kind_producer hpre hX hg he hσ hr hI)).elim
  | store hr past hj hin' hI hW => exact .inl ⟨s, _, _, hσ, past, hj, hin', hI hub⟩
  | epilogue past hj hW hI => exact .inr ⟨_, _, past, hj⟩

/-- **`UnionFacts.store`**: a tensor store that reads a byte of the buffer region is the store
leader's, after its poll of the state mbarrier: a store of a full tile (the Store phase: class
`tile`) or of the final state (the epilogue: class `final`). -/
theorem store {g i pc al x y z c : Nat} {sp : TensorStore.Spec} {l : Loc}
    (he : X.get (g, i) = some ⟨pc, .tensorStore al sp⟩)
    (hr : TensorStore.readLoc sp x y z = some l) (hin : InUnion L c l) :
    g = storeLeader L c ∧ 1 ≤ okPolls (Bar.state.loc L c) ((X.tr g).take i) ∧
      StoreClass L X c g i l := by
  have hg := Frame.lt_of_get hX he
  rcases store_cases hpre hX he with ⟨s, j0, s0, hσ, past, hj, hin', hI⟩ | ⟨j0, s0, past, hj⟩
  · obtain ⟨hu, h1, h2, h3⟩ := Store.store_store hpre hX hg he hr hσ hI
    obtain rfl : c = g / L.block := hin.2.1.symm.trans hu.2.1
    exact ⟨h1, h2, h3⟩
  · obtain ⟨h1, h8, hu⟩ := Epilogue.ts_final hpre hX hg (entered_epilogue past) hj he hr
    obtain rfl : c = g / L.block := hin.2.1.symm.trans hu.2.1
    exact ⟨h1, polled_of_left hpre hX hg (left_tile past hj), .final h8⟩

/-- **`UnionFacts.bar_fence`**: the sixth and the eighth `bar.sync 0` of a thread directly
follow a proxy fence. The sixth is the entry of the thread's tile loop, after the fence of
instruction 1401 that ends the CarryLoad phase; the eighth is the epilogue's, after the fence
of instruction 3774. -/
theorem bar_fence {g k pc : Nat} {cnt : Option Nat} {mode : BarMode}
    (he : X.get (g, k) = some ⟨pc, .bar 0 cnt mode⟩)
    (hb : bar0Before X (g, k) = 5 ∨ bar0Before X (g, k) = 7) :
    0 < k ∧ ∃ pcf, X.get (g, k - 1) =
      some ⟨pcf, .fenceProxy (.async (some (.shared .cta))) none⟩ := by
  have hg := Frame.lt_of_get hX he
  have hlt : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨s, hσ, hst, hub⟩ := event_stage hpre hX he (fun f h => by cases h)
  cases hst with
  | startup hI =>
    have := bars_startup hI
    omega
  | conversion past hj hI =>
    have := bars_conversion hI
    omega
  | carryLoad past hj hI => exact (Bool.false_ne_true (kind_carry hpre hX hg he hσ hI)).elim
  | compute hr past hj hin hI =>
    exact entry_bar_fence hpre hX past hj hlt.le (bars_compute hI) hb
  | producer hr past hj hen hI =>
    exact entry_bar_fence hpre hX past hj hlt.le (bars_producer hI) hb
  | store hr past hj hin hI hW =>
    exact entry_bar_fence hpre hX past hj hlt.le (bars_store (hI hub)) hb
  | epilogue past hj hW hI =>
    rcases hb with hb | hb
    · have := (Epilogue.bar_in hpre hX hg (entered_epilogue past) hj he).2.2.2.2.1
      omega
    · exact Epilogue.bar_fence hpre hX hg (entered_epilogue past) hj he hb

/-- **`UnionFacts.store_bar_wait`**: between a tensor store of a thread and a later
`bar.sync 0` of the thread, the thread executes a `.read` bulk-group wait that covers the store:
the wait of the store's tile (instruction 3093) for a store of the Store phase, the wait of
instruction 3833 for a store of the epilogue. (Stated for any thread; only the store leader
issues tensor stores.) -/
theorem store_bar_wait {g k e pc addr pce : Nat} {cnt : Option Nat} {mode : BarMode}
    {sp : TensorStore.Spec} (hk : X.get (g, k) = some ⟨pc, .tensorStore addr sp⟩) (hke : k < e)
    (he : X.get (g, e) = some ⟨pce, .bar 0 cnt mode⟩) :
    ∃ w, k < w ∧ w < e ∧ BulkWaitsFor X .read (g, k) (g, w) := by
  have hg := Frame.lt_of_get hX he
  rcases store_cases hpre hX hk with ⟨s, j0, s0, hσ, past, hj, hin', hI⟩ | ⟨j0, s0, past, hj⟩
  · obtain ⟨se, hσe, -, -⟩ := event_stage (P := P) hpre hX he (fun f h => by cases h)
    exact Store.store_wait_after hpre hX hg ⟨s0, past.state, hin'⟩ hj hk hσ hI hke he hσe
      (.inl ⟨_, _, _, rfl⟩)
  · exact Epilogue.store_bar_wait hpre hX hg (entered_epilogue past) hj hk hke he

/-- **`UnionFacts.polled`**: after the tile loop (seven `bar.sync 0`) a compute thread has
polled `loadFull s` successfully once for each use of stage `s`: the exit ledger of the Compute
phase, unchanged in the epilogue. -/
theorem polled {c e : Nat} {ev : Event} (s : Fin 3) (a : Fin 128)
    (he : X.get (computeThread L c a, e) = some ev)
    (hb : 7 ≤ bar0Before X (computeThread L c a, e)) :
    uses 3 (ctaTiles P c) s ≤
      okPolls ((Bar.loadFull s).loc L c) ((X.tr (computeThread L c a)).take e) := by
  obtain ⟨hdiv, -, htid⟩ := computeThread_role hpre c a
  generalize computeThread L c a = g at he hb hdiv htid ⊢
  subst hdiv
  have hg := Frame.lt_of_get hX he
  have hlt : e < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have ht : tid g < 128 := by
    have := a.isLt
    omega
  obtain ⟨j0, s0, past, hj⟩ := epi_of_bars hpre hX he hb
  rw [Epilogue.polls_in hpre hX hg (entered_epilogue past) hj.le hlt]
  obtain ⟨j1, s1, -, -, hrole⟩ := past.entry
  rcases hrole with ⟨-, -, hout, -⟩ | ⟨hw, -⟩ | ⟨hw, -⟩
  · obtain ⟨-, hl, -⟩ := hout
    have hT : ctaTiles P (g / L.block) = Compute.tilesOf P g := by
      rw [hpre.block]
      rfl
    rw [hT]
    fin_cases s
    · exact (congrArg Compute.Led.pf0 hl).ge
    · exact (congrArg Compute.Led.pf1 hl).ge
    · exact (congrArg Compute.Led.pf2 hl).ge
  · exact absurd hw (not_warp45 ht).1
  · exact absurd hw (not_warp45 ht).2

/-! ### `StoreCover` -/

/-- **`StoreCover.store_in`**: every byte a tensor store reads lies in the buffer region of
the issuer's block. -/
theorem store_in {g i pc al x y z : Nat} {sp : TensorStore.Spec} {l : Loc}
    (he : X.get (g, i) = some ⟨pc, .tensorStore al sp⟩)
    (hr : TensorStore.readLoc sp x y z = some l) : InUnion L (g / L.block) l := by
  have hg := Frame.lt_of_get hX he
  rcases store_cases hpre hX he with ⟨s, j0, s0, hσ, past, hj, hin', hI⟩ | ⟨j0, s0, past, hj⟩
  · exact (Store.store_store hpre hX hg he hr hσ hI).1
  · exact (Epilogue.ts_final hpre hX hg (entered_epilogue past) hj he hr).2.2

/-- **`StoreCover.out_cover`**: at its arrival on `storeFull o` a compute thread has written,
since its previous arrival on that mbarrier, every byte of output buffer `o` that it owns
(the share `hO` of the Compute phase; no other phase has such an arrival of a compute
thread). -/
theorem out_cover (hO : ComputeOwes P L X) {c e pce tx cnt : Nat} {rel : Bool} {sc : MbarScope}
    (a : Fin 128) (o : Fin 2) {l : Loc}
    (he : X.get (computeThread L c a, e) =
      some ⟨pce, .arrive ((Bar.storeFull o).loc L c) tx cnt rel sc⟩)
    (hl : InOutput L c o.val l) (hown : (owners P L).out l = a.val) :
    ∃ i pcw aw bs, i < e ∧ X.get (computeThread L c a, i) = some ⟨pcw, .wr aw bs⟩ ∧
      aw.Covers l ∧
      arrivals ((Bar.storeFull o).loc L c) ((X.tr (computeThread L c a)).take i) =
        arrivals ((Bar.storeFull o).loc L c) ((X.tr (computeThread L c a)).take e) := by
  obtain ⟨hdiv, hmod, htid⟩ := computeThread_role hpre c a
  generalize computeThread L c a = g at he hdiv hmod htid ⊢
  subst hdiv
  have hg := Frame.lt_of_get hX he
  have ht : tid g < 128 := by
    have := a.isLt
    omega
  obtain ⟨s, hσ, hst, hub⟩ := event_stage hpre hX he (fun f h => by cases h)
  cases hst with
  | startup hI =>
    rcases Startup.arrive_startup hpre hX hg he hσ with ⟨-, -, -, -, -, -, h128, -⟩ | hleft
    · omega
    · exact absurd hleft hI.inv.not_left
  | conversion past hj hI => exact (Bool.false_ne_true (kind_conversion hpre hX hg he hσ hI)).elim
  | carryLoad past hj hI => exact (Bool.false_ne_true (kind_carry hpre hX hg he hσ hI)).elim
  | compute hr past hj hin' hI =>
    exact hO.out_cover o hg past.state hin' hσ hI he hl (hown.trans hmod.symm)
  | producer hr past hj hen hI => exact absurd hr (not_warp45 ht).1
  | store hr past hj hin' hI hW => exact absurd hr (not_warp45 ht).2
  | epilogue past hj hW hI =>
    exact (Bool.false_ne_true (kind_epilogue hpre hX hg he past hj)).elim

/-- **`StoreCover.final_cover`**: at its eighth `bar.sync 0` a compute thread has written,
after its seventh, every byte of the buffer region that it owns in the final state (the 128
stores of the epilogue). -/
theorem final_cover {c e pce : Nat} {cnt : Option Nat} {mode : BarMode} (a : Fin 128) {l : Loc}
    (he : X.get (computeThread L c a, e) = some ⟨pce, .bar 0 cnt mode⟩)
    (hb : bar0Before X (computeThread L c a, e) = 7) (hl : InUnion L c l)
    (hown : (owners P L).final l = a.val) :
    ∃ i pcw aw bs, i < e ∧ X.get (computeThread L c a, i) = some ⟨pcw, .wr aw bs⟩ ∧
      aw.Covers l ∧ bar0Before X (computeThread L c a, i) = 7 := by
  obtain ⟨hdiv, hmod, -⟩ := computeThread_role hpre c a
  generalize computeThread L c a = g at he hb hdiv hmod ⊢
  subst hdiv
  have hg := Frame.lt_of_get hX he
  obtain ⟨j0, s0, past, hj⟩ := epi_of_bars hpre hX he hb.ge
  exact Epilogue.final_cover_bar hpre hX hg (entered_epilogue past) hj.le he hb
    (by have := a.isLt; omega) hl (hown.trans hmod.symm)

/-- **`StoreCover.matrix_len`**: the write event of an `stmatrix` lane carries as many bytes as
its footprint (the share `hO` of the Compute phase: the 18 `stmatrix` instructions are of the
tile loop of the compute threads, and no state of another phase is at one of them). -/
theorem matrix_len (hO : ComputeOwes P L X) {g i pc : Nat} {a : Acc} {bs : List Byte}
    (he : X.get (g, i) = some ⟨pc, .wr a bs⟩) (hpc : pc ∈ stmatrixPcs) : bs.length = a.size := by
  have hg := Frame.lt_of_get hX he
  have hrange : 2503 ≤ pc ∧ pc ≤ 2910 := by
    simp only [stmatrixPcs, List.mem_cons, List.mem_nil_iff, or_false] at hpc
    omega
  obtain ⟨s, hσ, hst, hub⟩ := event_stage hpre hX he (fun f h => by cases h)
  have hpcs : pc = s.site.pc := Frame.event_pc (sounds hpre) hX he hσ
  cases hst with
  | startup hI =>
    have := pc_startup hI.inv
    omega
  | conversion past hj hI =>
    have := pc_conversion hI
    omega
  | carryLoad past hj hI =>
    have := pc_carryLoad hI
    omega
  | compute hr past hj hin' hI => exact hO.matrix_len hg past.state hin' hσ hI he
  | producer hr past hj hen hI =>
    have := pc_producer hI
    omega
  | store hr past hj hin' hI hW =>
    have := pc_store_inv (hI hub)
    omega
  | epilogue past hj hW hI =>
    have := pc_epilogue hW
    omega

/-! ### `StoresIssued` -/

/-- **A write event of a thread that covers a byte of global memory** is fired at a state of
the Store phase: the writes of the other phases are in shared memory. -/
theorem wr_global (hO : ComputeOwes P L X) {g i pc : Nat} {a : Acc} {bs : List Byte} {l : Loc}
    (he : X.get (g, i) = some ⟨pc, .wr a bs⟩) (hcov : a.Covers l) (hgl : l.space = .global) :
    ∃ s, At (code L) X g i s ∧ Store.Inv P X g i s := by
  have hg := Frame.lt_of_get hX he
  have hsh : a.loc.space ≠ .shared := fun h => by
    have h1 : l.space = .shared := hcov.1.trans h
    rw [hgl] at h1
    cases h1
  obtain ⟨s, hσ, hst, hub⟩ := event_stage hpre hX he (fun f h => by cases h)
  cases hst with
  | startup hI => exact (Bool.false_ne_true (kind_startup hpre hX hg he hσ hI)).elim
  | conversion past hj hI =>
    exfalso
    rcases (Conversion.access_conversion hpre hX hg hσ hI (a := a) (w := true)
      (.inr (.inl ⟨bs, ⟨pc, he⟩, rfl⟩))).2 with ⟨hw, -⟩ | ⟨-, el, -, -, rfl⟩
    · cases hw
    · exact hsh rfl
  | carryLoad past hj hI => exact (Bool.false_ne_true (kind_carry hpre hX hg he hσ hI)).elim
  | compute hr past hj hin' hI => exact absurd (hO.wr_shared hg hσ hI he) hsh
  | producer hr past hj hen hI =>
    exact (Bool.false_ne_true (kind_producer hpre hX hg he hσ hr hI)).elim
  | store hr past hj hin' hI hW => exact ⟨s, hσ, hI hub⟩
  | epilogue past hj hW hI =>
    exact absurd (Epilogue.wr_frame hpre hX hg (entered_epilogue past) hj he).1 hsh

/-- **`StoresIssued.tile`**: a tensor store whose slot writes a byte of the output of a token
is a store of a full tile by the store leader of the token's block, in the Store phase (a
store of the epilogue writes a byte of the final state, and the two arrays are apart). -/
theorem tile {g i pc al x y z s h t k : Nat} {sp : TensorStore.Spec} {v : Fin 128}
    (hs : s < P.sequences) (hh : h < P.heads) (ht : t < P.length s) (hk : k < 2)
    (he : X.get (g, i) = some ⟨pc, .tensorStore al sp⟩)
    (hw : TensorStore.writeLoc sp x y z = some ((P.outLoc s h t v).at k)) :
    g = storeLeader L (blockOf P s h) ∧ bar0Before X (g, i) = 6 ∧
      okPolls ((Bar.storeFull (stageOf (t / 16))).loc L (blockOf P s h)) ((X.tr g).take i) =
        t / 16 / 2 + 1 ∧
      TensorStore.readLoc sp x y z =
        some (outByte L (blockOf P s h) (stageOf (t / 16)).val (outOff (t % 16) v k)) := by
  have hg := Frame.lt_of_get hX he
  rcases store_cases hpre hX he with ⟨d, j0, s0, hσ, past, hj, hin', hI⟩ | ⟨j0, s0, past, hj⟩
  · exact Store.tile_store hpre hX hg hs hh ht hk he hw hσ hI
  · exact (out_ne_state hpre ⟨s, hs, h, hh, t, ht, v, k, hk, rfl⟩
      (Epilogue.ts_writes_state hpre hX hg (entered_epilogue past) hj he hw)).elim

/-- **`StoresIssued.elem`**: a write event of a thread that covers a byte of the output of a
token is an event of the store leader of the token's block (a global store of the partial last
tile). -/
theorem elem (hO : ComputeOwes P L X) {g i pc s h t k : Nat} {a : Acc} {bs : List Byte}
    {v : Fin 128} (hs : s < P.sequences) (hh : h < P.heads) (ht : t < P.length s) (hk : k < 2)
    (he : X.get (g, i) = some ⟨pc, .wr a bs⟩) (hcov : a.Covers ((P.outLoc s h t v).at k)) :
    g = storeLeader L (blockOf P s h) := by
  have hg := Frame.lt_of_get hX he
  obtain ⟨d, hσ, hI⟩ := wr_global hpre hX hO he hcov rfl
  exact Store.elem_store hpre hX hg hs hh ht hk he hcov hσ hI

/-- **`StoresIssued.final`**: a tensor store whose slot writes a byte of the final state is a
store of the epilogue by the store leader of the byte's block, with eight `bar.sync 0` before
it (a store of the Store phase writes a byte of the output). -/
theorem final {g i pc al x y z s h b : Nat} {sp : TensorStore.Spec} {v k : Fin 128}
    (hs : s < P.sequences) (hh : h < P.heads) (hb : b < 4)
    (he : X.get (g, i) = some ⟨pc, .tensorStore al sp⟩)
    (hw : TensorStore.writeLoc sp x y z = some ((P.stateLoc s h v k).at b)) :
    g = storeLeader L (blockOf P s h) ∧ bar0Before X (g, i) = 8 := by
  have hg := Frame.lt_of_get hX he
  rcases store_cases hpre hX he with ⟨d, j0, s0, hσ, past, hj, hin', hI⟩ | ⟨j0, s0, past, hj⟩
  · exfalso
    obtain ⟨pos, hr, hl, hev, -⟩ := Store.store_good hpre hX hg he hσ hI
    obtain ⟨tt, j, rfl, -, rfl⟩ := Store.ev_ts_inv hev
    have hfull : 16 * tt + 16 ≤ P.length (seqOf P g) := hr.pos.2.1
    obtain ⟨hx, hy, hz⟩ := Store.tileSpec_lt (.inl hw)
    rw [(Store.tileSpec_slot hpre hg j.isLt hfull hx hy hz).1] at hw
    exact out_ne_state hpre
      ⟨_, seqOf_lt hpre g, _, headOf_lt hpre hg, 16 * tt + y, by omega, _, z, hz,
        (Option.some.inj hw).symm⟩
      ⟨s, hs, h, hh, v, k, b, hb, rfl⟩
  · obtain ⟨h1, h8, -⟩ := Epilogue.ts_state hpre hX hg (entered_epilogue past) hj hh hb he hw
    exact ⟨h1, h8⟩

/-- **`StoresIssued.finalAsync`**: no write event of a thread covers a byte of the final
state: the only writes of global memory are the global stores of the Store phase, which write
bytes of the output. -/
theorem finalAsync (hO : ComputeOwes P L X) {g i pc s h b : Nat} {a : Acc} {bs : List Byte}
    {v k : Fin 128} (hs : s < P.sequences) (hh : h < P.heads) (hb : b < 4)
    (he : X.get (g, i) = some ⟨pc, .wr a bs⟩) : ¬ a.Covers ((P.stateLoc s h v k).at b) := by
  intro hcov
  have hg := Frame.lt_of_get hX he
  obtain ⟨d, hσ, hI⟩ := wr_global hpre hX hO he hcov rfl
  obtain ⟨pos, hr, hl, hev, -⟩ := Store.store_good hpre hX hg he hσ hI
  obtain ⟨tt, row, c, j, rfl, -, rfl, -⟩ := Store.ev_wr_inv hev
  obtain ⟨hpart, hrow, hc, -⟩ := hr.pos.2
  have hj := j.isLt
  obtain ⟨-, -, h3, h4⟩ := hcov
  simp only [Store.wrAcc] at h3 h4
  refine out_ne_state hpre (l := (P.stateLoc s h v k).at b)
    ⟨_, seqOf_lt hpre g, _, headOf_lt hpre hg, 16 * tt + row, by omega,
      ⟨8 * c + j.val, by omega⟩,
      ((P.stateLoc s h v k).at b).addr -
        (P.outLoc (seqOf P g) (headOf P g) (16 * tt + row) ⟨8 * c + j.val, by omega⟩).addr,
      ?_, ?_⟩
    ⟨s, hs, h, hh, v, k, b, hb, rfl⟩
  · simp only [Params.outLoc]
    omega
  · simp only [Params.outLoc, Params.stateLoc, Loc.at, Loc.mk.injEq, true_and] at h3 h4 ⊢
    omega

/-- An exit event is fired by a thread in the epilogue. -/
theorem exit_epilogue {g e pce : Nat} (he : X.get (g, e) = some ⟨pce, .exit⟩) :
    ∃ j0 s0, TileDone P L X g j0 s0 ∧ j0 ≤ e := by
  have hg := Frame.lt_of_get hX he
  obtain ⟨s, hσ, hst, hub⟩ := event_stage hpre hX he (fun f h => by cases h)
  cases hst with
  | startup hI => exact (Bool.false_ne_true (kind_startup hpre hX hg he hσ hI)).elim
  | conversion past hj hI => exact (Bool.false_ne_true (kind_conversion hpre hX hg he hσ hI)).elim
  | carryLoad past hj hI => exact (Bool.false_ne_true (kind_carry hpre hX hg he hσ hI)).elim
  | compute hr past hj hin' hI => exact (Bool.false_ne_true (kind_compute hpre hX he hσ hI)).elim
  | producer hr past hj hen hI =>
    exact (Bool.false_ne_true (kind_producer hpre hX hg he hσ hr hI)).elim
  | store hr past hj hin' hI hW =>
    exact (Bool.false_ne_true (kind_store hpre hX hg he hσ (hI hub))).elim
  | epilogue past hj hW hI => exact ⟨_, _, past, hj⟩

/-- **`StoresIssued.outIssued`**: when the store leader of a block has exited, it has an event
for every byte of the output of every token of the block's sequence: a tensor store with a
slot that writes the byte, or a write event that covers it. They are events of its Store phase,
which it left before the epilogue. -/
theorem outIssued {s h e pce : Nat} (hs : s < P.sequences) (hh : h < P.heads)
    (he : X.get (storeLeader L (blockOf P s h), e) = some ⟨pce, .exit⟩) :
    ∀ t < P.length s, ∀ v : Fin 128, ∀ k < 2,
      (∃ i pc al sp x y z,
        X.get (storeLeader L (blockOf P s h), i) = some ⟨pc, .tensorStore al sp⟩ ∧
        TensorStore.writeLoc sp x y z = some ((P.outLoc s h t v).at k)) ∨
      (∃ i pc a bs, X.get (storeLeader L (blockOf P s h), i) = some ⟨pc, .wr a bs⟩ ∧
        a.Covers ((P.outLoc s h t v).at k)) := by
  intro t ht v k hk
  obtain ⟨-, htid, hwarp, hlane, hseq, hhead⟩ := storeLeader_role (L := L) hpre (h := h) hs
  generalize storeLeader L (blockOf P s h) = g at he htid hwarp hlane hseq hhead ⊢
  subst hseq hhead
  have hg := Frame.lt_of_get hX he
  obtain ⟨j0, s0, past, hj⟩ := exit_epilogue hpre hX he
  obtain ⟨j1, s1, hd, hle, hrole⟩ := past.entry
  have h128 : ¬ tid g < 128 := by omega
  rcases hrole with ⟨hc, -⟩ | ⟨hw4, -⟩ | ⟨-, hin, hout, -⟩
  · exact absurd hc h128
  · omega
  · rcases Store.outIssued_store hpre hX hg ⟨s1, hd.state, hin⟩ past.state hout hlane ht v hk
      with ⟨i, pc, al, sp, x, y, z, -, h1, h2⟩ | ⟨i, pc, a, bs, -, h1, h2⟩
    · exact .inl ⟨i, pc, al, sp, x, y, z, h1, h2⟩
    · exact .inr ⟨i, pc, a, bs, h1, h2⟩

/-- **`StoresIssued.stateIssued`**: when the store leader of a block has exited, it has issued
a tensor store with a slot that writes each byte of the final state of the block's sequence and
head (the 16 tensor stores of the epilogue). -/
theorem stateIssued {s h e pce : Nat} (hs : s < P.sequences) (hh : h < P.heads)
    (he : X.get (storeLeader L (blockOf P s h), e) = some ⟨pce, .exit⟩) :
    ∀ v k : Fin 128, ∀ b < 4, ∃ i pc al sp x y z,
      X.get (storeLeader L (blockOf P s h), i) = some ⟨pc, .tensorStore al sp⟩ ∧
      TensorStore.writeLoc sp x y z = some ((P.stateLoc s h v k).at b) := by
  intro v k b hb
  obtain ⟨-, htid, -, -, hseq, hhead⟩ := storeLeader_role (L := L) hpre (h := h) hs
  generalize storeLeader L (blockOf P s h) = g at he htid hseq hhead ⊢
  subst hseq hhead
  have hg := Frame.lt_of_get hX he
  obtain ⟨j0, s0, past, hj⟩ := exit_epilogue hpre hX he
  obtain ⟨i, pc, al, sp, x, y, z, -, h1, h2⟩ :=
    Epilogue.state_issued hpre hX hg (entered_epilogue past) hj he htid v k hb
  exact ⟨i, pc, al, sp, x, y, z, h1, h2⟩

end

private theorem computeOwes (hpre : Pre P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) : ComputeOwes P L X where
  thread _ hO _ _ _ hs hI hacc hcov hl :=
    let ⟨h1, _, h2⟩ := Compute.Proto.union_thread hpre hX hs hI hO hacc hcov hl
    ⟨h1, h2⟩
  out_cover o _ hg h0 hin hs hI he hl hown :=
    Compute.Proto.out_cover hpre hX hg h0 hin hs hI o he hl hown
  matrix_len hg h0 hin hs hI he :=
    Compute.Proto.matrix_len hpre hX hg h0 hin hs hI he
  wr_shared _ hs hI he := Compute.Proto.wr_shared hpre hX hs hI he

end Buffers

/-! ### The three contracts -/

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
include hpre hX

/-- **The classification of the accesses of the buffer region** (`Protocol.UnionFacts`) for
the owner functions `owners P L`, for every consistent execution. -/
theorem unionFacts : UnionFacts L X (ctaTiles P) (owners P L) where
  thread := Buffers.thread hpre hX (Buffers.computeOwes hpre hX)
  load := Buffers.load hpre hX
  store := Buffers.store hpre hX
  bar_fence := Buffers.bar_fence hpre hX
  store_bar_wait := Buffers.store_bar_wait hpre hX
  polled s a _ he hb := Buffers.polled hpre hX s a he hb

/-- **The source bytes of the tensor stores are written** (`Protocol.StoreCover`) for the owner
functions `owners P L`, for every consistent execution. -/
theorem storeCover : StoreCover L X (owners P L) where
  store_in := Buffers.store_in hpre hX
  out_cover := Buffers.out_cover hpre hX (Buffers.computeOwes hpre hX)
  final_cover := Buffers.final_cover hpre hX
  matrix_len := Buffers.matrix_len hpre hX (Buffers.computeOwes hpre hX)
  out_lt _ _ := Buffers.outOwner_lt P _
  final_lt _ := Epilogue.finalOwner_lt P _

/-- **The events that write global memory** (`Protocol.StoresIssued`), for every consistent
execution. -/
theorem storesIssued : StoresIssued P L X where
  tile := Buffers.tile hpre hX
  elem := Buffers.elem hpre hX (Buffers.computeOwes hpre hX)
  final := Buffers.final hpre hX
  finalAsync := Buffers.finalAsync hpre hX (Buffers.computeOwes hpre hX)
  outIssued := Buffers.outIssued hpre hX
  stateIssued := Buffers.stateIssued hpre hX

end

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly

end
end

section

public section

/-!
# The hypotheses of the induction over the tiles, for a whole execution

The value induction over the tile loop is the theorem `Values.tile_induction :
Values.TileInduction P L mem0 X` (`Proof/Values/Tile.lean`), where `Values.TileInduction P L
mem0 X` is `Values.TileHyps P L mem0 X → Values.TileClaim P L mem0 X`
(`Proof/Values/TileClaim.lean`): from a record of hypotheses about the other layers it derives
that every data register of every compute lane holds the real number the algebra says. This
file builds that record for every consistent execution under the launch precondition, from the
layers that proved its parts, and so turns the induction into its conclusion (`tileClaim`).

**Words.** A *followed state* of thread `g` at position `k` is the state `s` of the thread's
machine before the thread's `k`-th event (`Frame.stateAt (code L) X g k = some (some s)`,
written `At (code L) X g k s`); `s.site` is the event instruction the machine is at and
`s.site.pc` its index in the program. A *compute thread* (a *lane* of a *compute warp*) has
index `g % L.block` below 128 in its thread block. The *ordinal* `WarpMatrix.ordinal X g k` is
the number of warp matrix events among the first `k` events of thread `g`; a tile is 182 of
them. A *stage* (`Stage.lean`) is the phase of the thread's run that a followed state is in,
with that phase's invariant. *Undefined behaviour* is an event of kind `.ub`.

## The fields of `Values.TileHyps` and where each comes from

| field | here | from |
|---|---|---|
| `pre` | the hypothesis `hpre` | |
| `followed` | `TileHyps.followed` | `Thread.sound`, `tracked` (`Tracked.lean`) |
| `ref` | `TileHyps.computeRef` | the Compute phase's exports (`Ref/Compute/ExportsValues.lean`) |
| `back` | `TileHyps.readBack` | `stage`: `Ref/Source/Fit.lean`, `tileIssues`; `acc`: a hypothesis |
| `exit` | `TileHyps.loopExit` | `loopExit_out` and the epilogue's weak invariant |
| `bound` | `TileHyps.tileBound` | `tileBound_compute` |
| `warp` | `TileHyps.warp` | the launch shape |
| `first` | `TileHyps.firstLoad` | `firstLoad_compute` |
| `base` | a hypothesis | the carry loads (`TileEnds.lean: tileBase`) |
| `early` | `TileHyps.earlyWrites` | the closed-form events of the phases (`TileEarly.lean`) |

Every field of `Values.ComputeRef`, and `Values.TileBound`, `Values.LoopExit`, quantify over
EVERY followed state or event of a compute thread, while the Compute phase proved its share for
a state that carries the phase's invariant. The join is the case principle of the chain: the
instruction of a state decides the stage (`Stage.of_pc_compute`: an instruction of the tile
loop, 2106 to 2944, is in the Compute stage of a compute thread). Three points need more:

* a field without the premise "the thread is launched": a thread outside the launch has no
  event, and its only state is the initial one, which is at an instruction of the startup
  (`TileHyps.launched`);
* a field about a state without an event (`zero`, `TileBound`, `LoopExit`): the position may
  lie beyond the end of the trace, where the state and the counts are those of the last
  position (`stage_any`, `TileHyps.ordinal_min`);
* `ComputeRef.count`: there need not be a followed state after a thread's last event, so the
  bound is proved along the trace from the matrix events themselves (`TileHyps.ordinal_le`),
  and the equality at an exit from the epilogue's ledger (`Epilogue.matrix_exit`) and the exit
  ledger of the Compute phase.

## The tensor loads of a load leader, by their count

The read-back of the input stage (`Source.readBack_stage`, the field `stage` of
`Values.ReadBack`) and the reads before the tile loop (`Source.earlyRead_init`) take as
hypotheses which copy a tensor load of a block's load leader is, given the mbarrier it
completes on and the number of earlier loads on that mbarrier: `Source.TileIssues` (the seventy
loads of a tile) and `Source.StateIssues` (the sixteen loads of the initial state).
`TileHyps.tileIssues` and `TileHyps.stateIssues` prove both, with no hypothesis: a tensor load
is issued at an instruction of the startup or of the Producer phase (`TileHyps.issue_stage`),
the closed-form event of that phase gives the copy and the count, and the two families
complete on different mbarriers.

Helpers are in the namespace `Assembly.TileHyps`; the final theorems `tileHyps` and `tileClaim`
are in `Assembly`.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly
open PTX PTX.Proof PTX.Flow
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref
open PTX.Kernels.FlashKdaFwd.Protocol (Facts UnionFacts StoreCover Owners ctaTiles noEvents Bar
  loadLeader)

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

namespace TileHyps

/-! ### Instructions of the sites of the tile loop -/

/-- The first event of an `ldmatrix` (its row read) is at an instruction of the tile loop. -/
theorem ld_pc : ∀ j : Fin 44,
    2105 < (Site.matrixLoad j).pc ∧ (Site.matrixLoad j).pc ≤ 2944 := by decide +kernel

/-- The second event of an `ldmatrix` (its matrix event) is at the same instruction. -/
theorem ldMx_pc (j : Fin 44) (row : List (Option Byte)) :
    2105 < (Site.matrixLoadMx j row).pc ∧ (Site.matrixLoadMx j row).pc ≤ 2944 := ld_pc j

/-- An `mma.sync` is at an instruction of the tile loop. -/
theorem mma_pc : ∀ j : Fin 104,
    2105 < (Site.warpMma j).pc ∧ (Site.warpMma j).pc ≤ 2944 := by decide +kernel

/-- A `movmatrix` is at an instruction of the tile loop. -/
theorem mv_pc : ∀ j : Fin 16,
    2105 < (Site.matrixMove j).pc ∧ (Site.matrixMove j).pc ≤ 2944 := by decide +kernel

/-- The first event of an `stmatrix` (its matrix event) is at an instruction of the tile
loop. -/
theorem st_pc : ∀ j : Fin 18,
    2105 < (Site.matrixStore j).pc ∧ (Site.matrixStore j).pc ≤ 2944 := by decide +kernel

/-- The second event of an `stmatrix` (its row write) is at the same instruction. -/
theorem stWr_pc (j : Fin 18) (row : List (Option Byte)) :
    2105 < (Site.matrixStoreWr j row).pc ∧ (Site.matrixStoreWr j row).pc ≤ 2944 := st_pc j

/-- The eighteen scalar loads of a tile (the machine's load sites 159 to 176) are at
instructions of the tile loop. -/
theorem scalar_pc : ∀ i : Fin 178, 159 ≤ i.val → i.val < 177 →
    2105 < (Site.load i).pc ∧ (Site.load i).pc ≤ 2944 := by decide +kernel

/-- The instructions listed in the value layer's table of the scalar loads are instructions of
the tile loop. -/
theorem scalarForms_pc : ∀ q ∈ Values.Gen.scalarForms, 2105 < q.1 ∧ q.1 ≤ 2944 := by
  decide +kernel

/-- A site that fires a matrix event is at an instruction of the tile loop. -/
theorem matrix_kind_pc (s : Site) (h : s.kind ∈ matrixKinds) : 2105 < s.pc ∧ s.pc ≤ 2944 := by
  cases s with
  | warpMma j => exact mma_pc j
  | matrixMove j => exact mv_pc j
  | matrixStore j => exact st_pc j
  | matrixLoadMx j row => exact ldMx_pc j row
  | _ => simp [Site.kind, matrixKinds] at h

/-! ### From a state at an instruction of the tile loop to the invariant of the Compute phase -/

/-- **A followed state past the startup phase belongs to a launched thread**: a thread outside
the launch has no events, so its only state is the initial one, at an instruction of the
startup phase (at most 384). -/
theorem launched (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    {k : Nat} {s : D} (hσ : At (code L) X g k s) (hpc : 384 < s.site.pc) : g < L.threads := by
  by_contra hn
  have h0 : (X.tr g).length = 0 := by rw [hX.outside g (by omega)]; rfl
  rw [At, Frame.stateAt_of_le (by omega), h0, Frame.stateAt_zero] at hσ
  obtain rfl : (code L g).init = s := Option.some.inj (Option.some.inj hσ)
  obtain ⟨pos, hr, -⟩ := Startup.st_init (L := L) (g := g) hpre
  have h1 := startup_pos_pc pos
  rw [← hr.site] at h1
  have h2 : (Thread.init L g).site.pc = (code L g).init.site.pc := rfl
  omega

/-- The matrix events before a position beyond the end of the trace are those of the whole
trace. -/
theorem ordinal_min (X : Execution) (g k : Nat) :
    WarpMatrix.ordinal X g (min k (X.tr g).length) = WarpMatrix.ordinal X g k := by
  unfold WarpMatrix.ordinal
  rcases Nat.le_total k (X.tr g).length with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h, List.take_length, List.take_of_length_le h]

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
include hpre hX

/-- **A followed state at an instruction of the tile loop** (2106 to 2944) is a state of a
launched compute thread in the Compute phase: the thread entered the phase at a followed state
`s0` before its event `j0`, and the phase's invariant holds at the state, at its position cut
at the end of the trace. -/
theorem inv_any {k : Nat} {s : D} (hσ : At (code L) X g k s) (h1 : 2105 < s.site.pc)
    (h2 : s.site.pc ≤ 2944) :
    g < L.threads ∧ tid g < 128 ∧ ∃ j0 s0, At (code L) X g j0 s0 ∧ Compute.In P L X g j0 s0 ∧
      Compute.Inv P L X g j0 (min k (X.tr g).length) s := by
  have hg := launched hpre hX hσ (by omega)
  obtain ⟨hr, j0, s0, past, -, hin, hI⟩ := (stage_any hpre hX hg hσ).of_pc_compute h1 h2
  exact ⟨hg, hr, j0, s0, past.state, hin, hI⟩

/-- **The same before an event**: the invariant holds at the position of the event. -/
theorem inv_event {k : Nat} {s : D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : At (code L) X g k s) (h1 : 2105 < s.site.pc) (h2 : s.site.pc ≤ 2944) :
    g < L.threads ∧ tid g < 128 ∧ ∃ j0 s0, At (code L) X g j0 s0 ∧ Compute.In P L X g j0 s0 ∧
      Compute.Inv P L X g j0 k s := by
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have h := inv_any hpre hX hσ h1 h2
  rwa [Nat.min_eq_left hk.le] at h

/-- **A matrix event is fired at a state of the Compute phase** (a matrix event is fired only
at a matrix site, `Ref/Kinds`, and the matrix sites are instructions of the tile loop). -/
theorem inv_matrix {k : Nat} {s : D} {e : Event} (he : X.get (g, k) = some e)
    (hm : isMatrix e = true) (hσ : At (code L) X g k s) :
    g < L.threads ∧ tid g < 128 ∧ ∃ j0 s0, At (code L) X g j0 s0 ∧ Compute.In P L X g j0 s0 ∧
      Compute.Inv P L X g j0 k s := by
  have hkind : s.site.kind ∈ matrixKinds := by
    by_contra hκ
    rw [not_class_of_kind (sounds hpre) hX firedOnly_isMatrix he hσ hκ] at hm
    cases hm
  obtain ⟨h1, h2⟩ := matrix_kind_pc s.site hkind
  exact inv_event hpre hX he hσ h1 h2

/-! ### `ComputeRef.count` -/

/-- **A matrix event that is not undefined behaviour fires from a followed state.** -/
theorem matrix_state {k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hm : isMatrix e = true) : ∃ s, At (code L) X g k s := by
  refine followed_event hpre hX he fun pc f h => ?_
  subst h
  cases hm

/-- **At most 182 matrix events per tile, at every position of the trace.** By induction along
the trace: a matrix event is fired at a matrix position of a tile of the sequence, with fewer
than 182 matrix events of that tile before it (`Compute.Vals.matrix_pos`). No followed state
after the event is needed. -/
theorem ordinal_le : ∀ k, k ≤ (X.tr g).length →
    WarpMatrix.ordinal X g k ≤ 182 * Compute.tilesOf P g := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [WarpMatrix.ordinal]
  | succ k ih =>
    intro hk
    have hlt : k < (X.tr g).length := by omega
    obtain ⟨e, he⟩ : ∃ e, X.get (g, k) = some e := ⟨_, List.getElem?_eq_getElem hlt⟩
    have hs : WarpMatrix.ordinal X g (k + 1) =
        WarpMatrix.ordinal X g k + (if isMatrix e = true then 1 else 0) := count_snoc isMatrix he
    have hi := ih (by omega)
    by_cases hm : isMatrix e = true
    · obtain ⟨s, hσ⟩ := matrix_state hpre hX he hm
      obtain ⟨-, -, j0, s0, -, -, hI⟩ := inv_matrix hpre hX he hm hσ
      obtain ⟨op, own, recv, hq⟩ := Compute.Vals.isMatrix_kind hm
      obtain ⟨t, n, m, -, ht, -, -, -, hlt, -, hord⟩ :=
        Compute.Vals.matrix_pos hpre hX he hq hσ hI
      simp only [hm, ↓reduceIte] at hs
      have : 182 * (t + 1) ≤ 182 * Compute.tilesOf P g := Nat.mul_le_mul_left 182 ht
      omega
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hs
      omega

/-- **`ComputeRef.count`**: a compute lane makes at most 182 matrix events per tile of its
sequence, and exactly that many when it exits. An exit is fired at the last instruction, in
the epilogue; the epilogue makes no matrix event, and the lane entered it from the exit of the
Compute phase, whose ledger has 182 matrix events per tile. -/
theorem count (hc : g % L.block < 128) :
    (X.tr g).countP isMatrix ≤ 182 * Values.tileCount P L g ∧
      ∀ j pc, X.get (g, j) = some ⟨pc, .exit⟩ →
        (X.tr g).countP isMatrix = 182 * Values.tileCount P L g := by
  refine ⟨?_, ?_⟩
  · have h := ordinal_le (g := g) hpre hX (X.tr g).length le_rfl
    unfold WarpMatrix.ordinal at h
    rw [List.take_length] at h
    rw [Compute.Vals.tileCount_eq hpre]
    exact h
  · intro j pc he
    have hg := Frame.lt_of_get hX he
    obtain ⟨s, hσ⟩ := followed_event hpre hX he fun pc' f h => by cases h
    obtain ⟨hst, -⟩ := stage_event hpre hX hg he hσ
    obtain ⟨-, hpc⟩ := exit_site_pc (sounds hpre) hX he hσ rfl
    obtain ⟨j0, s0, past, hj, -, -⟩ := hst.of_pc_epilogue (by omega) (.inr (by omega))
    have hr : tid g < 128 := by rw [← block_mod hpre]; exact hc
    obtain ⟨j1, s1, -, -, ⟨-, -, hO, -⟩ | ⟨h4, -⟩ | ⟨h5, -⟩⟩ := past.entry
    · have h1 := Epilogue.matrix_exit hpre hX hg ⟨s0, past.state, past.into⟩ hj he
      rw [h1]
      exact Compute.Vals.loopExit_out hpre hO
    · have := (warp_eq4_iff g).mp h4
      omega
    · have := (warp_eq5_iff g).mp h5
      omega

/-! ### `Values.ComputeRef` for the whole execution -/

/-- **The reference layer of the Compute phase, for the whole execution**
(`Values.ComputeRef`, `Proof/Values/Contract.lean`): the seven fields, each from the phase's
export for a state with the invariant, which the instruction of the state supplies. -/
theorem computeRef : Values.ComputeRef P L X where
  site := by
    intro g k N d _ hN hσ
    obtain ⟨⟨e, he, hm⟩, -⟩ := id hN
    obtain ⟨-, -, j0, s0, -, -, hI⟩ := inv_matrix hpre hX he hm hσ
    exact Compute.Vals.site_compute hpre hX hN hσ hI
  count := fun g hc => count hpre hX hc
  zero := by
    intro g k d j _ hσ hs
    obtain ⟨-, -, j0, s0, -, -, hI⟩ :=
      inv_any hpre hX hσ (by rw [hs]; exact (mma_pc j).1) (by rw [hs]; exact (mma_pc j).2)
    exact Compute.Vals.zero_compute hI hs
  polled := by
    intro g k d e _ hσ he hs
    have hpc : 2105 < d.site.pc ∧ d.site.pc ≤ 2944 := by
      rcases hs with ⟨j, hj⟩ | ⟨sz, c, ck, ws, hq⟩
      · rw [hj]
        exact ld_pc j
      · exact scalarForms_pc _ hq
    obtain ⟨-, -, j0, s0, -, -, hI⟩ := inv_event hpre hX he hσ hpc.1 hpc.2
    exact Compute.Vals.polled_compute hI hs
  loadRow := by
    intro g k d e j _ hσ hs he
    obtain ⟨-, -, j0, s0, -, -, hI⟩ :=
      inv_event hpre hX he hσ (by rw [hs]; exact (ld_pc j).1) (by rw [hs]; exact (ld_pc j).2)
    exact Compute.Vals.loadRow_compute hpre hX he hσ hI hs
  storeRow := by
    intro g k d e j row _ hσ hs he
    obtain ⟨-, -, j0, s0, -, -, hI⟩ := inv_event hpre hX he hσ
      (by rw [hs]; exact (stWr_pc j row).1) (by rw [hs]; exact (stWr_pc j row).2)
    exact Compute.Vals.storeRow_compute hpre hX he hσ hI hs
  scalarLoad := by
    intro g k d e pc sz c ck ws _ hσ hq hpc he
    have hr := scalarForms_pc _ hq
    obtain ⟨-, -, j0, s0, -, -, hI⟩ :=
      inv_event hpre hX he hσ (by rw [hpc]; exact hr.1) (by rw [hpc]; exact hr.2)
    exact Compute.Vals.scalarLoad_compute hpre hX he hσ hI hq hpc

/-! ### `Values.TileBound`, `Values.LoopExit`, `Values.FirstLoad`, `Values.Followed` -/

/-- **`Values.TileBound`**: at the first event of an `ldmatrix` and at a scalar load of the
tile loop the lane's tile is below the tile count of its sequence. -/
theorem tileBound : Values.TileBound P L X := by
  intro g k d _ hσ hs
  have hpc : 2105 < d.site.pc ∧ d.site.pc ≤ 2944 := by
    rcases hs with ⟨j, hj⟩ | ⟨i, h1, h2, hi⟩
    · rw [hj]
      exact ld_pc j
    · rw [hi]
      exact scalar_pc i h1 h2
  obtain ⟨-, -, j0, s0, -, -, hI⟩ := inv_any hpre hX hσ hpc.1 hpc.2
  rw [← ordinal_min]
  exact Compute.Vals.tileBound_compute hpre hI hs

/-- **`Values.LoopExit`**: a compute lane at the barrier after the exit branch of the tile
loop (`Site.bar 7`, instruction 3113) has made 182 matrix events per tile of its sequence.
Such a state is the first position of the epilogue (the stage of a compute thread at that
instruction), so its position is the one at which the lane left the Compute phase, whose exit
ledger has that count. -/
theorem loopExit : Values.LoopExit P L X := by
  intro g k d hc hσ hs
  have hpc : d.site.pc = 3113 := by
    rw [hs]
    rfl
  have hg := launched hpre hX hσ (by omega)
  have hr : tid g < 128 := by
    rw [← block_mod hpre]
    exact hc
  have hst := stage_any hpre hX hg hσ
  rw [← ordinal_min]
  cases hst with
  | startup hI => have := pc_startup hI.inv; omega
  | conversion _ _ hI => have := pc_conversion hI; omega
  | carryLoad _ _ hI => have := pc_carryLoad hI; omega
  | compute _ _ _ _ hI => have := pc_compute hI; omega
  | producer h4 _ _ _ _ => have := (warp_eq4_iff g).mp h4; omega
  | store h5 _ _ _ _ _ => have := (warp_eq5_iff g).mp h5; omega
  | epilogue past hj hW _ =>
    obtain ⟨pos, hR, -, hk, -⟩ := hW
    have hpos : Epilogue.ord g pos = 0 := by
      have h := epilogue_pos_pc pos
      rw [← hR.site, hpc] at h
      rcases h with ⟨h6, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h⟩
      · cases pos <;> first | rfl | simp [Epilogue.bars] at h6
      · omega
      · omega
      · omega
    obtain ⟨j1, s1, -, -, ⟨-, -, hO, -⟩ | ⟨h4, -⟩ | ⟨h5, -⟩⟩ := past.entry
    · rw [hk, hpos, Nat.add_zero]
      exact Compute.Vals.loopExit_out hpre hO
    · have := (warp_eq4_iff g).mp h4
      omega
    · have := (warp_eq5_iff g).mp h5
      omega

/-- **`Values.FirstLoad`**, for the lanes `w0 + l` of any thread `w0`: when an event of a lane
exists and the state after it is at the second event of the first `ldmatrix`, the state before
it is at the first event. -/
theorem firstLoad (w0 : Nat) : Values.FirstLoad (L := L) X w0 := by
  intro l _ k e d row he hσ hs
  have hg := Frame.lt_of_get hX he
  have hk : k < (X.tr (w0 + l)).length := (List.getElem?_eq_some_iff.mp he).1
  have hp := ldMx_pc 0 row
  obtain ⟨-, j0, s0, past, -, hin, hI⟩ :=
    (stage hpre hX hg (Nat.succ_le_of_lt hk) hσ).of_pc_compute
      (by rw [hs]; exact hp.1) (by rw [hs]; exact hp.2)
  exact Compute.Vals.firstLoad_compute hpre hX hg past.state hin he hσ hI hs

/-- **The thread layer's contract** `Values.Followed`: the launch has thread blocks of whole
warps, the execution is consistent, every thread's machine is sound (`Thread.sound`) and no
machine gives up (`tracked`, `Tracked.lean`). -/
theorem followed : Values.Followed L mem0 X :=
  ⟨by rw [hpre.block], hX, sounds hpre, tracked hpre hX⟩

end

/-! ### The tensor loads of a load leader, by their count on an mbarrier -/

/-- A tensor load (the machine's tensor-copy sites below 226) is at an instruction of the
startup phase (the sixteen loads of the initial state) or of the Producer phase (the seventy
loads of a tile). -/
theorem load_copy_pc : ∀ j : Fin 258, j.val < firstStoreCopy →
    (Site.tensorCopy j).pc ≤ 384 ∨
      (1402 < (Site.tensorCopy j).pc ∧ (Site.tensorCopy j).pc ≤ 2105) := by decide +kernel

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
include hpre hX

/-- **Where a tensor load is issued**: at a followed state with the invariant of the startup
phase, or, for a thread of the load warp, with the invariant of the Producer phase, which the
thread entered at or before the issue. -/
theorem issue_stage {k pc al : Nat} {sp : TensorCopy.Spec}
    (he : X.get (g, k) = some ⟨pc, .tensorIssue al sp⟩) :
    ∃ s, At (code L) X g k s ∧
      (Startup.Inv P X g k s ∨
        (warp g = 4 ∧ ∃ j0 ≤ k, Producer.Entered P L X g j0 ∧ Producer.Inv P L X g k s)) := by
  obtain ⟨s, hσ, hst, -⟩ := event_stage hpre hX he (fun f h => by cases h)
  obtain ⟨j, hsite, hj⟩ := tensorIssue_site (sounds hpre) hX he hσ rfl
  rcases load_copy_pc j hj with h | ⟨h1, h2⟩
  · rw [← hsite] at h
    exact ⟨s, hσ, .inl (hst.of_pc_startup (by omega)).inv⟩
  · rw [← hsite] at h1 h2
    obtain ⟨hw, j0, s0, -, hj0, hen, hI⟩ := hst.of_pc_producer h1 h2
    exact ⟨s, hσ, .inr ⟨hw, j0, hj0, hen, hI⟩⟩

/-- **`Source.StateIssues`**: a tensor load of the load leader of block `c` that completes on
the state mbarrier, with `n` earlier loads on it, is the `n`-th load of the initial state, and
`n < 16`. Such a load is issued in the startup phase (`Source.stateIssues_of_startup`): a load
of the Producer phase completes on the "full" mbarrier of an input stage. -/
theorem stateIssues : Source.StateIssues P L X :=
  Source.stateIssues_of_startup hpre hX fun c i pc al sp hiss hm => by
    have hg := Frame.lt_of_get hX hiss
    obtain ⟨st, hσ, hI | ⟨hw, j0, -, -, hI⟩⟩ := issue_stage hpre hX hiss
    · exact ⟨⟨st, hσ⟩, hI.not_left⟩
    · exfalso
      obtain ⟨pos, w, p, x, -, hr, hl, hev, -⟩ :=
        Producer.producer_good hpre hX hg hw hiss hσ hI
      obtain ⟨tt, q, -, -, -, -, rfl, -⟩ := Producer.issue_shape hr hl hev
      have hmb : (Producer.tileLoad P L (loadLeader L c) tt q).mbar =
          (Bar.loadFull (Producer.stage tt)).loc L (loadLeader L c / L.block) := by
        rw [Producer.tileLoad, loadSpec_mbar, Producer.fullLoc_eq hpre]
      cases (Bar.loc_inj (hmb.symm.trans hm)).1

/-- **`Source.TileIssues`**: a tensor load of the load leader of block `c` that completes on
the "full" mbarrier of input stage `s`, with `n` earlier loads on that mbarrier, is the load at
position `n % 70` of tile `3 * (n / 70) + s`, a tile of the block's sequence. Such a load is
issued at a state of the Producer phase, whose ledger gives the count (the body of
`Source.tileIssues_of_producer`, with the invariant taken from the stage of the state); a
load of the startup phase completes on the state mbarrier. -/
theorem tileIssues : Source.TileIssues P L X := by
  intro c s i pc al sp hiss hm
  have hg := Frame.lt_of_get hX hiss
  obtain ⟨hdiv, -, -⟩ := Source.leader_block (P := P) hpre c
  obtain ⟨st, hσ, hI | ⟨hw, j0, -, -, hI⟩⟩ := issue_stage hpre hX hiss
  · exfalso
    rcases Startup.issue_startup hpre hX hg hiss hσ with ⟨j, -, -, rfl, -, -⟩ | hleft
    · have hmb : (Startup.stateSpec P L (loadLeader L c) j.val).mbar =
          Bar.state.loc L (loadLeader L c / L.block) := by
        simp only [Startup.stateSpec, loadSpec_mbar, Bar.loc, Bar.off, hpre.sharedBase]
      cases (Bar.loc_inj (hmb.symm.trans hm)).1
    · exact hI.not_left hleft
  · obtain ⟨pos, w, p, x, -, hr, hl, hev, -⟩ :=
      Producer.producer_good hpre hX hg hw hiss hσ hI
    obtain ⟨tt, q, htt, hq, -, -, rfl, -, hc, -⟩ := Producer.issue_shape hr hl hev
    rw [hdiv] at hc
    have hmb : (Producer.tileLoad P L (loadLeader L c) tt q).mbar =
        (Bar.loadFull (Producer.stage tt)).loc L c := by
      rw [Producer.tileLoad, loadSpec_mbar, Producer.fullLoc_eq hpre, hdiv]
    obtain rfl : Producer.stage tt = s := (Bar.loadFull.inj (Bar.loc_inj (hmb.symm.trans hm)).1)
    have hc' : ((X.tr (loadLeader L c)).take i).countP
        (issuesTo ((Bar.loadFull (Producer.stage tt)).loc L c)) = 70 * (tt / 3) + q := hc
    have h3 : (Producer.stage tt).val = tt % 3 := rfl
    rw [hc', show (70 * (tt / 3) + q) / 70 = tt / 3 by omega,
      show (70 * (tt / 3) + q) % 70 = q by omega, h3,
      show 3 * (tt / 3) + tt % 3 = tt by omega]
    exact ⟨htt, rfl⟩

end

/-- **Each compute warp is a warp**: the thread `c * L.block + 32 * w` of a compute warp
`w < 4` of block `c` has lane 0, and the 32 threads from it on are compute threads. -/
theorem warp (hpre : Pre P L mem0) {c w : Nat} (hw : w < 4) :
    Values.Warp L (c * L.block + 32 * w) where
  lane0 := by
    unfold laneOf
    rw [hpre.block]
    omega
  compute := by
    intro l hl
    rw [hpre.block]
    omega

/-! ### The named hypotheses that remain -/

/-- **The read-back of the bfloat16 state copy** (the field `acc` of `Values.ReadBack`,
verbatim): a 16-byte read by a compute thread `g` of a row of `state_acc` (window offsets 0 to
32767 of its block) returns the bytes of the thread's own last 16-byte write of that row, or,
when it has made no such write yet, the bytes the conversion loop left there
(`Values.accInitByte`). Proved by the assembly of the value ends
(`ValuesEndsAcc.lean: readBack_acc`). -/
@[expose]
def AccRead (P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ g k pc a bs o, g % L.block < 128 → X.get (g, k) = some ⟨pc, .rd a bs⟩ →
    a.loc = ⟨.shared, g / L.block, P.sharedBase + o⟩ → a.size = 16 → o + 16 ≤ 32768 →
    (∃ k' < k, ∃ pc' a' bs', X.get (g, k') = some ⟨pc', .wr a' bs'⟩ ∧ a'.loc = a.loc ∧
        a'.size = 16 ∧ bs = bs'.map some ∧
        ∀ k'', k' < k'' → k'' < k → ∀ pc'' a'' bs'',
          X.get (g, k'') = some ⟨pc'', .wr a'' bs''⟩ → a''.size = 16 → a''.loc ≠ a.loc) ∨
      ((∀ k' < k, ∀ pc' a' bs', X.get (g, k') = some ⟨pc', .wr a' bs'⟩ → a'.size = 16 →
          a'.loc ≠ a.loc) ∧
        bs = (List.range 16).map fun i =>
          Values.accInitByte P (Values.seqOf P L g) (Values.headOf P L g) (o + i))

/-- **The base case of the induction** (the field `base` of `Values.TileHyps`, verbatim): for
every compute warp `w < 4` of every block `c`, when a lane arrives at the first `ldmatrix` of
the first tile its 128 carry registers hold the initial state (`Values.Base`: the table of
ordinal 0 on the arrays of tile 0). Proved from the carry loads (`TileEnds.lean`). -/
@[expose]
def BaseCase (P : Params) (L : Launch) (mem0 : Mem0) (X : Execution) : Prop :=
  ∀ c w, c < L.grid → w < 4 →
    Values.Base (L := L) (Values.blockInputs P mem0 c) w X (c * L.block + 32 * w)

/-- **The protocol layer's read-back** `Values.ReadBack`: the field `stage` (a read of the
input stage of tile `b`, after `b / 3 + 1` successful polls of the stage's "full" mbarrier,
returns the bytes the tile's tensor loads wrote) from the content of the tile loads
(`Ref/Source/Fit.lean: readBack_stage`, with `tileIssues`) and the protocol contracts; the
field `acc` is the hypothesis `AccRead`. -/
theorem readBack (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    {O : Owners} (F : Facts P L X) (U : UnionFacts L X (ctaTiles P) O)
    (hW : Source.WriteFrame P X) (hacc : AccRead P L X) : Values.ReadBack P L mem0 X where
  stage := Source.readBack_stage hpre hX (tileIssues hpre hX) hW U F.life F.load F.store
    F.state F.init F.bars (noEvents hX) (F.syncGuarded hpre hX)
  acc := hacc

end TileHyps

/-! ### The record and the claim -/

/-- **The hypotheses of the induction over the tiles, for a consistent execution under the
launch precondition** (`Values.TileHyps`). What remains as hypotheses, and the theorem that
proves each (`Values.lean: Values.hyps` puts them in):

* `F`, `U`: the protocol contracts (`FactsB.lean: facts`, `Buffers.lean: unionFacts`);
* `hW : Source.WriteFrame P X` (every global write is to an output array):
  `Direct.lean: Direct.writeFrame`;
* `hacc : TileHyps.AccRead P L X`: `ValuesEnds.lean: readBack_acc`;
* `hbase : TileHyps.BaseCase P L mem0 X`: `TileEnds.lean: tileBase`. -/
theorem tileHyps (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    {O : Owners} (F : Facts P L X) (U : UnionFacts L X (ctaTiles P) O)
    (hW : Source.WriteFrame P X) (hacc : TileHyps.AccRead P L X)
    (hbase : TileHyps.BaseCase P L mem0 X) : Values.TileHyps P L mem0 X where
  pre := hpre
  followed := TileHyps.followed hpre hX
  ref := TileHyps.computeRef hpre hX
  back := TileHyps.readBack hpre hX F U hW hacc
  exit := TileHyps.loopExit hpre hX
  bound := TileHyps.tileBound hpre hX
  warp := fun _ _ _ hw => TileHyps.warp hpre hw
  base := hbase
  first := fun c w _ _ => TileHyps.firstLoad hpre hX (c * L.block + 32 * w)
  early := TileHyps.earlyWrites hpre hX

/-- **The conclusion of the induction over the tiles** (`Values.TileClaim`: the invariant of
the data registers of every compute lane, a matrix event at every matrix site, a followed
successor, real matrices as the operands of the multiply-accumulates), from the induction
(`Values.tile_induction`) and the hypotheses of `tileHyps`. -/
theorem tileClaim (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    {O : Owners} (F : Facts P L X) (U : UnionFacts L X (ctaTiles P) O)
    (hW : Source.WriteFrame P X) (hacc : TileHyps.AccRead P L X)
    (hbase : TileHyps.BaseCase P L mem0 X) : Values.TileClaim P L mem0 X :=
  Values.tile_induction (tileHyps hpre hX F U hW hacc hbase)

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly

end
end

section

public section

/-!
# The value side, collected for its two consumers

The value layers prove what the DATA of the kernel are: the tile value induction
(`Proof/Values/`) for the tile loop of the compute threads, and the value ends
(`Proof/Values/Ends/`) for the four stretches around it (the conversion loop, the carry loads,
the final stores, the store path of a partial last tile). Two structures of the layers above
consume the results:

* `Protocol.OutContent P L X O` (`Proof/Protocol/ResultGlue.lean`): what the compute threads
  wrote into the buffers that the store leader copies out. It is the value layer's share of
  the result facts (`Protocol.resultFacts_of_contracts`).
* `DataHalf P L mem0 X` (`DirectData.lean`): the data half of "no undefined-behaviour event"
  (per family of sites at which the outcome of an event depends on a data value) and the
  operands of the warp-level multiply-accumulates. It is what the assembly of the direct
  facts takes from the value side (`Direct.lean: direct`).

This file builds both, for every consistent execution under the launch precondition, from the
final theorems of the files that proved the fields:

| structure | field | from |
|---|---|---|
| `OutContent` | `stage` | `outContent_stage` (`TileOut.lean`), from the claim of the induction |
| | `elem` | `out_elem'` (`ValuesEnds.lean`) |
| | `final` | `out_final'` (`ValuesEnds.lean`), from the carries after the last tile |
| `DataHalf` | `convLoad`, `convStore`, `carryLoad` | `dataHalf_…` (`ValuesEnds.lean`) |
| | `matrixEv`, `tileNext` | `TileNoUb.lean`, from the claim of the induction |
| | `elemRead`, `elemStore` | `dataHalf_…` (`ValuesEnds.lean`), with `stage` above |
| | `finalStore` | `dataHalf_finalStore` (`ValuesEnds.lean`) |
| | `mmaOperands` | `mmaOperands` (`TileOutMma.lean`), from the claim of the induction |

**Words.** The *claim* is `Values.TileClaim P L mem0 X`, the conclusion of the induction over
the tiles (`Proof/Values/TileClaim.lean`); the *induction* is the theorem
`Values.tile_induction` (`Proof/Values/Tile.lean`: the hypotheses record `Values.TileHyps`
gives the claim). `Values.Ends.FinalCarries P L X` says that at the first final store the carry
registers of a compute thread hold the state after the last token of its sequence. `O : Owners`
are the four functions of the protocol layer that name the writer of a byte of the buffer
region; `owners P L` are the ones for which the classification of the buffer region is proved
(`Buffers.lean`).

**What is supplied here.** The hypotheses record of the induction (`TileHyps.lean: tileHyps`)
is completed with

* the protocol contracts `facts`, `unionFacts`, `storeCover` (`FactsB.lean`, `Buffers.lean`);
* the two facts about the sources of the tensor loads that the read-backs need:
  `TileHyps.stateIssues` (`TileHyps.lean`) and `Direct.writeFrame` (`Direct.lean`: every
  global write is to an output array);
* the read-back of the bfloat16 state copy `readBack_acc` (`ValuesEnds.lean`);
* the base case `tileBase` (`TileEnds.lean`), with the contracts of the carry loads `carryRef`
  and `ValuesEnds.earlyRead` (`ValuesEndsRef.lean`).

No hypothesis remains on `outContent` and `dataHalf` besides the precondition and consistency.

Helpers are in the namespace `Assembly.Values`; the final theorems `outContent` and `dataHalf`
are in `Assembly`.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly
open PTX PTX.Proof PTX.Flow
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Protocol (Facts UnionFacts StoreCover Owners ctaTiles OutContent)

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace Values

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
include hpre hX

/-! ### From the claim and the carries after the last tile -/

/-- **`OutContent` from the claim and the carries after the last tile**, for any owner
functions `O` (none of the three fields uses what `O` names). -/
theorem outContent_of (T : Values.TileClaim P L mem0 X)
    (hfin : Values.Ends.FinalCarries P L X) (O : Owners) : OutContent P L X O where
  stage := outContent_stage hpre hX T O
  elem := fun hs hh ht hk hw hc hread => out_elem' hpre hX hs hh ht hk hw hc hread
  final := fun hs hh hb hst hwl hrl ga iw aw bw hown hlast =>
    out_final' hpre hX hfin hs hh hb hst hwl hrl ga iw aw bw hown hlast

/-- **`DataHalf` from the claim and the carries after the last tile**, given the protocol
contracts for some owner functions `O` and the two facts about the sources of the loads. -/
theorem dataHalf_of (T : Values.TileClaim P L mem0 X)
    (hfin : Values.Ends.FinalCarries P L X) {O : Owners} (F : Facts P L X)
    (U : UnionFacts L X (ctaTiles P) O) (C : StoreCover L X O)
    (hSI : Source.StateIssues P L X) (hW : Source.WriteFrame P X) : DataHalf P L mem0 X :=
  have hrd : Values.Ends.LeaderReads P L X :=
    ValuesEnds.leaderReads hpre hX F U C
      (ValuesEnds.OutStage.of (outContent_of hpre hX T hfin O))
  { convLoad := dataHalf_convLoad hpre hX F U hSI hW
    convStore := dataHalf_convStore hpre hX F U hSI hW
    carryLoad := dataHalf_carryLoad hpre hX F U hSI hW
    matrixEv := matrixEv hpre hX T
    tileNext := tileNext hpre hX T
    elemRead := dataHalf_elemRead hpre hX hrd
    elemStore := dataHalf_elemStore hpre hX hrd
    finalStore := dataHalf_finalStore hpre hX hfin
    mmaOperands := mmaOperands hpre hX T }

/-! ### The induction, with its hypotheses supplied -/

/-- **What a read of the FP32 state buffer returns before the tile loop**
(`Values.Ends.EarlyRead`), with the protocol contracts and the sources' facts supplied. -/
theorem early : Values.Ends.EarlyRead P L X :=
  ValuesEnds.earlyRead hpre hX (facts hpre hX) (unionFacts hpre hX)
    (TileHyps.stateIssues hpre hX) (Direct.writeFrame hpre hX)

/-- **The hypotheses record of the induction over the tiles** (`Values.TileHyps`). -/
theorem hyps : Values.TileHyps P L mem0 X :=
  tileHyps hpre hX (facts hpre hX) (unionFacts hpre hX) (Direct.writeFrame hpre hX)
    (readBack_acc hpre hX (facts hpre hX) (unionFacts hpre hX) (storeCover hpre hX)
      (TileHyps.stateIssues hpre hX) (Direct.writeFrame hpre hX))
    (tileBase hpre hX (carryRef hpre hX) (early hpre hX))

/-- **The claim of the induction over the tiles**, for a consistent execution under the launch
precondition. -/
theorem claim : Values.TileClaim P L mem0 X :=
  Values.tile_induction (hyps hpre hX)

/-- **The carries after the last tile** (`Values.Ends.FinalCarries`), from the claim. -/
theorem carries : Values.Ends.FinalCarries P L X :=
  finalCarries hpre hX (carryRef hpre hX) (early hpre hX) (claim hpre hX)

end

end Values

/-! ### The two structures -/

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
include hpre hX

/-- **The content of the compute threads' writes** (`Protocol.OutContent`, the value layer's
share of the result facts), for any owner functions `O`, in particular for `owners P L`. -/
theorem outContent (O : Owners) : OutContent P L X O :=
  Values.outContent_of hpre hX (Values.claim hpre hX) (Values.carries hpre hX) O

/-- **The data half of "no undefined-behaviour event" and the operands of the
multiply-accumulates** (`DataHalf`, `DirectData.lean`). -/
theorem dataHalf : DataHalf P L mem0 X :=
  Values.dataHalf_of hpre hX (Values.claim hpre hX) (Values.carries hpre hX)
    (facts hpre hX) (unionFacts hpre hX) (storeCover hpre hX) (TileHyps.stateIssues hpre hX)
    (Direct.writeFrame hpre hX)

end

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly

end
end

section

public section

/-!
# Everything the reference layer and the value layer deliver

`Proof/Top/Layers.lean` reduces the kernel's theorem to one structure, `KernelContracts`: the
statements about every consistent execution (a partial run of the launch that the model
allows) that the layers below the protocols have to prove. This file fills it, one field from
each file of this directory:

* `facts` (`FactsA.lean`, `FactsB.lean`): the protocol layer's contract — barriers, the
  initialization of the eleven mbarriers, the two pipelines, the state mbarrier, the bfloat16
  state copy, the lifetimes of the asynchronous operations;
* `buffers` (`Buffers.lean`, `Values.lean`): for the owner functions `owners P L` (which piece
  of a load, or which thread, writes a byte of a staging buffer), the classification of every
  access of the buffer region, the coverage of the buffers before they are handed over, the
  shapes of the stores of the results, and the content of the bytes that are stored;
* `direct` (`Direct.lean`, with the value side of `Values.lean`): footprints, the schedule of
  the matrix instructions, and no undefined-behaviour event;
* `progress` and `bound`: the schedule proofs combine the thread ranks and the protocol facts.
  The tensor loads read launch memory that nobody writes, and `bound P` bounds every thread.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **The contracts of the reference and value layers hold on every launch that satisfies the
precondition.** -/
theorem contracts (hpre : Pre P L mem0) : KernelContracts P L mem0 := by
  have href X (hX : Consistent L kernel Assumptions.all mem0 X) :=
    refProgress hpre hX (Direct.noUb hpre hX (dataHalf hpre hX))
  exact
    { facts := fun _ hX => facts hpre hX
      buffers := fun _ hX =>
        ⟨owners P L, unionFacts hpre hX, storeCover hpre hX, storesIssued hpre hX,
          outContent hpre hX (owners P L)⟩
      direct := fun _ hX => direct hpre hX (dataHalf hpre hX)
      progress := Progress.progress_of_ref hpre (Progress.nums_tiles P L) href
        (fun _ hX => facts hpre hX)
        (fun _ hX => ⟨owners P L, unionFacts hpre hX, storeCover hpre hX⟩)
        (fun _ hX => Top.readsOrdered (Top.safetyFacts hpre hX (facts hpre hX)
          (unionFacts hpre hX) (direct hpre hX (dataHalf hpre hX))))
        (fun _ hmax => tensorSources hpre hmax)
      bound := Progress.terminates_of_ref hpre href (init hpre) }

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly

end
end

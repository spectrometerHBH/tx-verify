-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashKdaFwd.Proof.Ref.ParamNamesLaunch
public import Kernels.FlashKdaFwd.Proof.Ref.ParamBridge
public import Kernels.FlashKdaFwd.Proof.Protocol.Layout
public import Lemmas.Arith.Matrix.Instance
public import Kernels.FlashKdaFwd.Proof.Ref.Startup_Inv
public import Kernels.FlashKdaFwd.Proof.Ref.StartupTransitions
public import Kernels.FlashKdaFwd.Proof.Ref.ComputeTransitions
public import Kernels.FlashKdaFwd.Proof.Ref.StoreTransitions
import Kernels.FlashKdaFwd.Proof.Cert.Shard2
import Kernels.FlashKdaFwd.Proof.Cert.Shard4
import Kernels.FlashKdaFwd.Proof.Cert.Shard5
public import Lemmas.V5.Core.Values
import Lemmas.V5.Domain.Trace
import Kernels.FlashKdaFwd.Proof.Ref.InstructionLookup
import Kernels.FlashKdaFwd.Proof.Cert.Shard0
import Kernels.FlashKdaFwd.Proof.Cert.Shard1
import Kernels.FlashKdaFwd.Proof.Cert.Shard3
import Kernels.FlashKdaFwd.Proof.Cert.Shard6
import Kernels.FlashKdaFwd.Proof.Cert.Shard7

/-! # Compute phase invariant and local crossings -/

open PTX.V5 (okPoll arrivesOn arrivals)
open PTX.V5.Core (b32 readBits_b32 toNat_ofNat_lt)
open PTX.V5.Domain (mbarClusterLoc_ptr)
open PTX.V5.Step (rowVals_bytes matrixRowLoc_b32)

section

public section

/-! # The Compute phase of the reference layer: entry, exit and ledger (statements)

The Compute phase is the stretch of the program from instruction 2106 to 2944: the tile loop of
the 128 *compute threads* of a thread block (thread index below 128; warps 0 to 3). For each tile
of the block's sequence a compute thread polls two mbarriers, executes 182 warp matrix
instructions with 18 scalar loads between them, arrives on the named barrier `bar.sync 8, 128`,
executes a proxy fence and arrives on two mbarriers. Its boundary with the other phases:

* **entry**: the state at the site `bar_5` (instruction 1402, a `bar.sync 0` that every thread
  executes), *before* the barrier's event (`Entry`, `ledEntry`, `In`). The phases before it
  (startup, conversion, carry load) prove it. The registers are the control registers that are
  live at `bar_5` for a compute thread and that
  the phase reads: the thread index (`%r1`), three role flags (`%p83`, `%p84`, `%p85`, all false
  for a compute thread), the results of the scan of the offsets array (`%r8`: the number of
  tokens of the block's sequence, `%r9`: its number of tiles, `%rd2`: its first token), and the
  flag of the election at instruction 312 (`%r180`, which the phase only carries to its exit).
  The 128 carry registers and every other data register are opaque values of the thread machine:
  the reference layer says nothing about them.
* **exit**: the state at the site `bar_7` (instruction 3113, the first `bar.sync 0` of the
  epilogue), before its event (`Exit`, `ledExit`). A compute thread whose sequence has no token
  goes there directly from `bar_5`.

**The ledger** (`Led`) counts the events a thread has made, by the classes that the contracts of
the protocol, value and progress layers count for a compute thread: `bar.sync 0`, the named
barrier (barrier 8), successful polls of the state mbarrier, successful polls of each of the two
"empty" mbarriers of the output stages (`Bar.storeEmpty o`) and of each of the three "full"
mbarriers of the input stages (`Bar.loadFull s`), arrivals on each of the two "full" mbarriers
of the output stages (`Bar.storeFull o`) and on each of the three "empty" mbarriers of the input
stages (`Bar.loadEmpty s`), and warp matrix events. `ledOf L c es` is the ledger of the events
`es` of a thread of block `c`.

`ledAt a b n c d m` is the ledger of a compute thread in the tile loop that has polled
successfully the "empty" output mbarrier for `a` tiles and the "full" input mbarrier for `b`
tiles, made `n` named barriers, arrived on the "full" output mbarrier for `c` tiles and on the
"empty" input mbarrier for `d` tiles, and made `m` matrix events. Tile `t` uses output stage
`t % 2` and input stage `t % 3`, so the count of a stage's mbarrier is the number of the tiles
counted that use the stage (`Protocol.uses`). Every ledger of the phase after the entry is of
this form.

Abbreviations: `T = tilesOf P g` is the number of tiles of the sequence of the thread's block;
`W n` is the 64-bit word of the number `n`. A register is named by its id in the generated
thread machine (`%rN` is `306 + N`, `%rdN` is `2246 + N`, `%pN` is `N`); the comments give its
name in the PTX. An *mbarrier* is one of the eleven 8-byte synchronization objects of a block
(`Protocol.Bar`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Protocol (Bar uses)

noncomputable section

/-- The number of tiles of the sequence that the block of thread `g` works on. -/
abbrev tilesOf (P : Params) (g : Nat) : Nat := tiles (P.length (seqOf P g))

/-! ### The entry -/

/-- **The entry condition of the Compute phase**, for a compute thread: the state is at `bar_5`
(instruction 1402) and holds the thread index (`%r1`), the three role flags that the phase
reads (`%p83`, `%p84`, `%p85`: false in a compute thread), the number of tokens (`%r8`) and of
tiles (`%r9`) of the block's sequence, its first token (`%rd2`, a 64-bit word) and the flag of
the election at instruction 312 (`%r180`: 1 in lane 0 of a warp). -/
structure Entry (P : Params) (g : Nat) (d : D) : Prop where
  site : d.site = .bar 5
  compute : tid g < 128
  tid : d.w 307 = W (tid g)
  p83 : d.p 83 = false
  p84 : d.p 84 = false
  p85 : d.p 85 = false
  len : d.w 314 = W (P.length (seqOf P g))
  tiles : d.w 315 = W (tilesOf P g)
  first : d.w 2248 = W (firstToken P.length (seqOf P g))
  elected : d.w 486 = W (if lane g = 0 then 1 else 0)

/-! ### The exit -/

/-- **The exit condition of the Compute phase**, for a compute thread: the state is at `bar_7`
(instruction 3113) and holds the election flag (`%r180`), the thread index (`%r1736`, read
again at instruction 3111) and the flag "the thread index is above 127" (`%p77`, false): the
control registers live at `bar_7` for a compute thread. -/
structure Exit (P : Params) (g : Nat) (d : D) : Prop where
  site : d.site = .bar 7
  compute : tid g < 128
  elected : d.w 486 = W (if lane g = 0 then 1 else 0)
  tid : d.w 2042 = W (tid g)
  p77 : d.p 77 = false

/-! ### The ledger -/

/-- Counts of the classes of events the Compute phase accounts for. -/
structure Led where
  /-- `bar.sync 0` events. -/
  bar0 : Nat
  /-- Arrivals on the named barrier (barrier 8). -/
  bar8 : Nat
  /-- Successful polls of the state mbarrier. -/
  pollS : Nat
  /-- Successful polls of the "empty" mbarrier of output stage 0, 1. -/
  pe0 : Nat
  pe1 : Nat
  /-- Successful polls of the "full" mbarrier of input stage 0, 1, 2. -/
  pf0 : Nat
  pf1 : Nat
  pf2 : Nat
  /-- Arrivals on the "full" mbarrier of output stage 0, 1. -/
  af0 : Nat
  af1 : Nat
  /-- Arrivals on the "empty" mbarrier of input stage 0, 1, 2. -/
  ae0 : Nat
  ae1 : Nat
  ae2 : Nat
  /-- Warp matrix events. -/
  mats : Nat
@[expose] section
deriving instance DecidableEq for Led
end

instance : Add Led := ⟨fun a b =>
  ⟨a.bar0 + b.bar0, a.bar8 + b.bar8, a.pollS + b.pollS, a.pe0 + b.pe0, a.pe1 + b.pe1,
    a.pf0 + b.pf0, a.pf1 + b.pf1, a.pf2 + b.pf2, a.af0 + b.af0, a.af1 + b.af1,
    a.ae0 + b.ae0, a.ae1 + b.ae1, a.ae2 + b.ae2, a.mats + b.mats⟩⟩

theorem Led.add_def (a b : Led) : a + b =
    ⟨a.bar0 + b.bar0, a.bar8 + b.bar8, a.pollS + b.pollS, a.pe0 + b.pe0, a.pe1 + b.pe1,
      a.pf0 + b.pf0, a.pf1 + b.pf1, a.pf2 + b.pf2, a.af0 + b.af0, a.af1 + b.af1,
      a.ae0 + b.ae0, a.ae1 + b.ae1, a.ae2 + b.ae2, a.mats + b.mats⟩ := rfl

/-- The ledger of the events `es` of a thread of block `c`. -/
@[expose]
def ledOf (L : Launch) (c : Nat) (es : List Event) : Led :=
  ⟨es.countP (Execution.isBarId 0), es.countP (Execution.isBarId 8),
    okPolls (Bar.state.loc L c) es,
    okPolls ((Bar.storeEmpty 0).loc L c) es, okPolls ((Bar.storeEmpty 1).loc L c) es,
    okPolls ((Bar.loadFull 0).loc L c) es, okPolls ((Bar.loadFull 1).loc L c) es,
    okPolls ((Bar.loadFull 2).loc L c) es,
    arrivals ((Bar.storeFull 0).loc L c) es, arrivals ((Bar.storeFull 1).loc L c) es,
    arrivals ((Bar.loadEmpty 0).loc L c) es, arrivals ((Bar.loadEmpty 1).loc L c) es,
    arrivals ((Bar.loadEmpty 2).loc L c) es, es.countP isMatrix⟩

/-- The ledger of one event of a thread of block `c`. -/
@[expose]
def ledEv (L : Launch) (c : Nat) (e : Event) : Led :=
  ⟨if Execution.isBarId 0 e then 1 else 0, if Execution.isBarId 8 e then 1 else 0,
    if okPoll (Bar.state.loc L c) e then 1 else 0,
    if okPoll ((Bar.storeEmpty 0).loc L c) e then 1 else 0,
    if okPoll ((Bar.storeEmpty 1).loc L c) e then 1 else 0,
    if okPoll ((Bar.loadFull 0).loc L c) e then 1 else 0,
    if okPoll ((Bar.loadFull 1).loc L c) e then 1 else 0,
    if okPoll ((Bar.loadFull 2).loc L c) e then 1 else 0,
    if arrivesOn ((Bar.storeFull 0).loc L c) e then 1 else 0,
    if arrivesOn ((Bar.storeFull 1).loc L c) e then 1 else 0,
    if arrivesOn ((Bar.loadEmpty 0).loc L c) e then 1 else 0,
    if arrivesOn ((Bar.loadEmpty 1).loc L c) e then 1 else 0,
    if arrivesOn ((Bar.loadEmpty 2).loc L c) e then 1 else 0,
    if isMatrix e then 1 else 0⟩

/-- **The ledger at the entry**: five `bar.sync 0` (instructions 85, 110, 379, 620 and 621),
one successful poll of the state mbarrier (instruction 384) and no event of the other classes:
before the tile loop a compute thread polls and arrives on no mbarrier of the two pipelines and
executes no named barrier and no matrix instruction. -/
@[expose]
def ledEntry : Led := ⟨5, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- **The ledger of a compute thread in the tile loop** that has polled the "empty" output
mbarrier for `a` tiles and the "full" input mbarrier for `b` tiles, made `n` named barriers,
arrived on the "full" output mbarrier for `c` tiles and on the "empty" input mbarrier for `d`
tiles, and made `m` matrix events: six `bar.sync 0`, the poll of the state mbarrier, and per
stage the tiles counted that use it. -/
@[expose]
def ledAt (a b n c d m : Nat) : Led :=
  ⟨6, n, 1, uses 2 a 0, uses 2 a 1, uses 3 b 0, uses 3 b 1, uses 3 b 2,
    uses 2 c 0, uses 2 c 1, uses 3 d 0, uses 3 d 1, uses 3 d 2, m⟩

/-- **The ledger at the exit**: the thread has run its `T` tiles, each with its two polls, its
named barrier, its two arrivals and its 182 matrix events (with `T = 0`: only the sixth
`bar.sync 0`). -/
@[expose]
def ledExit (P : Params) (g : Nat) : Led :=
  ledAt (tilesOf P g) (tilesOf P g) (tilesOf P g) (tilesOf P g) (tilesOf P g)
    (182 * tilesOf P g)

variable (P : Params) (L : Launch) (X : Execution) (g : Nat)

/-- **The entry condition of the Compute phase** before the thread's event `k`: the state at
`bar_5` with the entry's registers, and the entry's ledger for the first `k` events. -/
@[expose]
def In (k : Nat) (d : D) : Prop :=
  Entry P g d ∧ ledOf L (g / L.block) ((X.tr g).take k) = ledEntry

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute

end
end

open PTX.V5 (okPoll arrivesOn arrivals)
open PTX.V5.Core (b32 readBits_b32 toNat_ofNat_lt)
open PTX.V5.Domain (mbarClusterLoc_ptr)
open PTX.V5.Step (rowVals_bytes matrixRowLoc_b32)

section

public section

/-! # The Compute phase: site kinds and the thread-dependent parts of the addresses

Vocabulary for the tables of the phase (`Tables.lean`, generated) and its invariant
(`Inv.lean`).

* `SK`: the kind of the site of a position of a tile, with the site's ordinal among the sites
  of its kind in the thread machine. A warp matrix load (`ldmatrix`) is two events and two
  sites: the read of the lane's 16-byte row (`ld`) and the matrix event (`ldMx`); a warp matrix
  store (`stmatrix`) is the matrix event (`st`) and the write of the row (`stWr`). The second
  site of each carries the bytes of the first event, so `SK.At k s` ("the site `s` is of kind
  `k`") is a predicate and not an equation.
* The parts of the shared addresses that depend on the thread's index `tid g` in its block
  (below 128 for a compute thread; `tid g % 32` is the lane, `tid g / 32` the warp), each named
  after the register that holds it:
  - `laneOff g = 16 * lane`: the lane's row in a 512-byte piece of an input array (`%r1637`);
  - `warpOff g = 1024 * warp`: the warp's part of `v` and of the output stage (`%r1639`);
  - `pairOff g` (`%r1629`) and `accOff g` (`%r1631`): the lane's first row in the bfloat16 state
    copy `state_acc` (rows of 16 bytes; the lanes of a block own disjoint rows);
  - `krOff g`: the lane's row of `k_restored`, which is read transposed (`%r1705`);
  - `gtOff g = 4 * (lane / 4)`: the lane's entry of the FP32 decay factors `g_total` (`%r1707`).
* `gate P g`: the position of the tile's first gate logit in the 32-element buffer `beta` of
  the input stage: the global index of the sequence's first token in the `[heads, tokens]`
  array, modulo 8 (the buffer is loaded from that index rounded down to a multiple of 8; the
  first token of a tile is a multiple of 16 after the sequence's, so the position does not
  depend on the tile). `gateOff P g` is the byte offset of the lane's logit pair (`%r1641`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute
open PTX PTX.Proof PTX.PCC
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

/-! ### Site kinds -/

/-- The kind of the site of a position of a tile, with the site's ordinal. -/
inductive SK where
  /-- An `mbarrier.try_wait` (a poll). -/
  | wait (j : Fin 10)
  /-- The row read of an `ldmatrix` (its first event). -/
  | ld (j : Fin 44)
  /-- The matrix event of an `ldmatrix` (its second event). -/
  | ldMx (j : Fin 44)
  /-- An `mma.sync`. -/
  | mma (j : Fin 104)
  /-- A `movmatrix`. -/
  | mv (j : Fin 16)
  /-- The matrix event of an `stmatrix` (its first event). -/
  | st (j : Fin 18)
  /-- The row write of an `stmatrix` (its second event). -/
  | stWr (j : Fin 18)
  /-- A scalar load. -/
  | load (j : Fin 178)
  /-- A `bar.sync`. -/
  | bar (j : Fin 10)
  /-- A `fence.proxy.async`. -/
  | fence (j : Fin 4)
  /-- An `mbarrier.arrive`. -/
  | arrive (j : Fin 7)
@[expose] section
deriving instance DecidableEq for SK
end

/-- The site `s` of the thread machine is of kind `k`. -/
@[expose]
def SK.At : SK → Site → Prop
  | .wait j, s => s = .mbarWait j
  | .ld j, s => s = .matrixLoad j
  | .ldMx j, s => ∃ row, s = .matrixLoadMx j row
  | .mma j, s => s = .warpMma j
  | .mv j, s => s = .matrixMove j
  | .st j, s => s = .matrixStore j
  | .stWr j, s => ∃ row, s = .matrixStoreWr j row
  | .load j, s => s = .load j
  | .bar j, s => s = .bar j
  | .fence j, s => s = .fenceProxy j
  | .arrive j, s => s = .mbarArrive j

/-! ### The thread-dependent parts of the addresses -/

/-- The lane's row in a 512-byte piece: `16 * lane`. -/
@[expose]
def laneOff (g : Nat) : Nat := 16 * (tid g % 32)

/-- The warp's 1024 bytes of `v` and of the output stage: `1024 * warp`. -/
@[expose]
def warpOff (g : Nat) : Nat := 1024 * (tid g / 32)

/-- Half the offset of the lane's first row of `state_acc` inside its warp's part. -/
@[expose]
def pairOff (g : Nat) : Nat := 8 * (tid g % 8) + 64 * (tid g / 16 % 2) + 1024 * (tid g / 8 % 2)

/-- The offset of the lane's first row of `state_acc`. -/
@[expose]
def accOff (g : Nat) : Nat :=
  512 * (tid g / 32) + 16 * (tid g % 8) + 128 * (tid g / 16 % 2) + 2048 * (tid g / 8 % 2)

/-- The lane's row of a piece of `k_restored`, which is read transposed. -/
@[expose]
def krOff (g : Nat) : Nat := 16 * (tid g % 8) + 256 * (tid g / 8 % 2) + 128 * (tid g / 16 % 2)

/-- The lane's entry of the FP32 decay factors: `4 * (lane / 4)`. -/
@[expose]
def gtOff (g : Nat) : Nat := 4 * (tid g / 4 % 8)

/-- The position of a tile's first gate logit in the 32-element buffer of its input stage. -/
@[expose]
def gate (P : Params) (g : Nat) : Nat :=
  (P.total * headOf P g + firstToken P.length (seqOf P g)) % 8

/-- The byte offset of the lane's pair of gate logits in the buffer. -/
@[expose]
def gateOff (P : Params) (g : Nat) : Nat := 2 * (gate P g + tid g / 4 % 8)

theorem laneOff_le (g : Nat) : laneOff g ≤ 496 := by unfold laneOff; omega
theorem warpOff_le {g : Nat} (h : tid g < 128) : warpOff g ≤ 3072 := by unfold warpOff; omega
theorem pairOff_le (g : Nat) : pairOff g ≤ 1144 := by unfold pairOff; omega
theorem accOff_le {g : Nat} (h : tid g < 128) : accOff g ≤ 3824 := by unfold accOff; omega
theorem krOff_le (g : Nat) : krOff g ≤ 496 := by unfold krOff; omega
theorem gtOff_le (g : Nat) : gtOff g ≤ 28 := by unfold gtOff; omega
theorem gate_lt (P : Params) (g : Nat) : gate P g < 8 := Nat.mod_lt _ (by decide)
theorem gateOff_le (P : Params) (g : Nat) : gateOff P g ≤ 28 := by
  have := gate_lt P g
  unfold gateOff; omega

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute

end
end

open PTX.V5 (okPoll arrivesOn arrivals)
open PTX.V5.Core (b32 readBits_b32 toNat_ofNat_lt)
open PTX.V5.Domain (mbarClusterLoc_ptr)
open PTX.V5.Step (rowVals_bytes matrixRowLoc_b32)

section

public section

/-! # The tables of the Compute phase (see `Inv.lean` for how they are used)

One tile of the compute threads' loop is a straight line of 268 events (*positions* 0 to 267).

* `skTab`: the kind of site (`SK`, `Forms.lean`) of each position, with the site's ordinal.
* `matTab`: the warp matrix events of the tile that a thread has made before each position.
* `regKeys`: the ids of the control registers that the code of a tile assigns, in program
  order (the first seven are carried around the loop: the loop counter, the two parities and
  the two stages, the gate offset and the election flag; the next two are written on the way to
  the tile's first poll).
* `cntTab`: for each position, how many registers of `regKeys` have been assigned when the
  thread is at the position (a prefix of `regKeys`).
* `regTab P g t`: the closed form of each register of `regKeys` in tile `t` of thread `g`, as
  a number (the register holds its 64-bit word).
* `addrTab`: for each position with a memory access (the row read of an `ldmatrix`, the row
  write of an `stmatrix`, a scalar load), the register that holds the address, the constant the
  instruction adds to it, and the size of the access in bytes (`(0, 0, 0)` elsewhere).
* `regVal P g t r`: the entry of `regTab` for register `r`; `rv_<r>` is its equation and the
  tactic `rv_simp` rewrites with all of them. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Ref

@[expose]
def skTab : List SK :=
  [.wait 7, .wait 8, .ld 0, .ldMx 0, .ld 1, .ldMx 1, .ld 2, .ldMx 2, .ld 3, .ldMx 3, .mma 0,
   .mma 1, .mma 2, .mma 3, .ld 4, .ldMx 4, .ld 5, .ldMx 5, .ld 6, .ldMx 6, .mma 4, .mma 5, .mma 6,
   .mma 7, .ld 7, .ldMx 7, .mma 8, .mma 9, .mma 10, .mma 11, .ld 8, .ldMx 8, .ld 9, .ldMx 9,
   .ld 10, .ldMx 10, .mma 12, .mma 13, .mma 14, .mma 15, .ld 11, .ldMx 11, .mma 16, .mma 17,
   .mma 18, .mma 19, .ld 12, .ldMx 12, .ld 13, .ldMx 13, .ld 14, .ldMx 14, .mma 20, .mma 21,
   .mma 22, .mma 23, .ld 15, .ldMx 15, .mma 24, .mma 25, .mma 26, .mma 27, .ld 16, .ldMx 16,
   .ld 17, .ldMx 17, .ld 18, .ldMx 18, .mma 28, .mma 29, .mma 30, .mma 31, .ld 19, .ldMx 19,
   .mma 32, .mma 33, .mma 34, .mma 35, .ld 20, .ldMx 20, .ld 21, .ldMx 21, .ld 22, .ldMx 22,
   .mma 36, .mma 37, .mma 38, .mma 39, .ld 23, .ldMx 23, .mma 40, .mma 41, .mma 42, .mma 43,
   .ld 24, .ldMx 24, .ld 25, .ldMx 25, .ld 26, .ldMx 26, .mma 44, .mma 45, .mma 46, .mma 47,
   .ld 27, .ldMx 27, .mma 48, .mma 49, .mma 50, .mma 51, .ld 28, .ldMx 28, .ld 29, .ldMx 29,
   .ld 30, .ldMx 30, .mma 52, .mma 53, .mma 54, .mma 55, .ld 31, .ldMx 31, .mma 56, .mma 57,
   .mma 58, .mma 59, .mma 60, .mma 61, .mma 62, .mma 63, .ld 32, .ldMx 32, .ld 33, .ldMx 33,
   .ld 34, .ldMx 34, .load 159, .load 160, .mv 0, .mv 1, .mv 2, .mv 3, .mma 64, .mma 65, .mv 4,
   .mv 5, .mv 6, .mv 7, .mma 66, .mma 67, .ld 35, .ldMx 35, .mv 8, .mv 9, .mv 10, .mv 11, .mma 68,
   .mma 69, .mv 12, .mv 13, .mv 14, .mv 15, .mma 70, .mma 71, .st 0, .stWr 0, .st 1, .stWr 1,
   .ld 36, .ldMx 36, .load 161, .load 162, .mma 72, .mma 73, .mma 74, .mma 75, .ld 37, .ldMx 37,
   .load 163, .load 164, .st 2, .stWr 2, .st 3, .stWr 3, .mma 76, .mma 77, .mma 78, .mma 79,
   .ld 38, .ldMx 38, .load 165, .load 166, .st 4, .stWr 4, .st 5, .stWr 5, .mma 80, .mma 81,
   .mma 82, .mma 83, .ld 39, .ldMx 39, .load 167, .load 168, .st 6, .stWr 6, .st 7, .stWr 7,
   .mma 84, .mma 85, .mma 86, .mma 87, .ld 40, .ldMx 40, .load 169, .load 170, .st 8, .stWr 8,
   .st 9, .stWr 9, .mma 88, .mma 89, .mma 90, .mma 91, .ld 41, .ldMx 41, .load 171, .load 172,
   .st 10, .stWr 10, .st 11, .stWr 11, .mma 92, .mma 93, .mma 94, .mma 95, .ld 42, .ldMx 42,
   .load 173, .load 174, .st 12, .stWr 12, .st 13, .stWr 13, .mma 96, .mma 97, .mma 98, .mma 99,
   .ld 43, .ldMx 43, .load 175, .load 176, .st 14, .stWr 14, .st 15, .stWr 15, .mma 100, .mma 101,
   .mma 102, .mma 103, .st 16, .stWr 16, .st 17, .stWr 17, .bar 6, .fence 2, .arrive 4, .arrive 5]

@[expose]
def matTab : List Nat :=
  [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 5, 6, 7, 8, 8, 9, 9, 10, 10, 11, 12, 13, 14, 15, 15, 16, 17,
   18, 19, 20, 20, 21, 21, 22, 22, 23, 24, 25, 26, 27, 27, 28, 29, 30, 31, 32, 32, 33, 33, 34, 34,
   35, 36, 37, 38, 39, 39, 40, 41, 42, 43, 44, 44, 45, 45, 46, 46, 47, 48, 49, 50, 51, 51, 52, 53,
   54, 55, 56, 56, 57, 57, 58, 58, 59, 60, 61, 62, 63, 63, 64, 65, 66, 67, 68, 68, 69, 69, 70, 70,
   71, 72, 73, 74, 75, 75, 76, 77, 78, 79, 80, 80, 81, 81, 82, 82, 83, 84, 85, 86, 87, 87, 88, 89,
   90, 91, 92, 93, 94, 95, 96, 96, 97, 97, 98, 98, 99, 99, 99, 100, 101, 102, 103, 104, 105, 106,
   107, 108, 109, 110, 111, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124,
   125, 125, 126, 126, 126, 127, 127, 127, 128, 129, 130, 131, 131, 132, 132, 132, 133, 133, 134,
   134, 135, 136, 137, 138, 138, 139, 139, 139, 140, 140, 141, 141, 142, 143, 144, 145, 145, 146,
   146, 146, 147, 147, 148, 148, 149, 150, 151, 152, 152, 153, 153, 153, 154, 154, 155, 155, 156,
   157, 158, 159, 159, 160, 160, 160, 161, 161, 162, 162, 163, 164, 165, 166, 166, 167, 167, 167,
   168, 168, 169, 169, 170, 171, 172, 173, 173, 174, 174, 174, 175, 175, 176, 176, 177, 178, 179,
   180, 181, 181, 182, 182, 182, 182, 182]

@[expose]
def regKeys : List Nat :=
  [2106, 2107, 2108, 2109, 2110, 1947, 486, 1151, 1152, 1923, 1924, 1932, 1935, 1938, 1160, 1916,
   1887, 1857, 1827, 1797, 1767, 1737, 1467, 1416, 1365, 1314, 1263, 1212, 1177, 1161, 1939, 1940,
   1156, 1157, 1941, 1943, 1944, 1158, 1159, 1168, 1175, 1176, 1210, 1211, 1261, 1262, 1312, 1313,
   1363, 1364, 1414, 1415, 1465, 1466, 1945, 1946, 1556, 1561, 1562, 1948, 1619, 2005, 2009, 1672,
   1677, 2012, 1682, 2014, 1703, 1732, 1762, 1792, 1822, 1852, 1882, 1921, 1922, 2031, 2034, 2035]

@[expose]
def cntTab : List Nat :=
  [9, 34, 38, 38, 39, 39, 39, 39, 39, 39, 40, 40, 40, 40, 41, 41, 42, 42, 42, 42, 42, 42, 42, 42,
   42, 42, 42, 42, 42, 42, 43, 43, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 45, 45,
   46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 48, 48, 48, 48, 48, 48, 48, 48,
   48, 48, 48, 48, 48, 48, 49, 49, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 51, 51,
   52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 53, 53, 54, 54, 54, 54, 54, 54, 54, 54,
   54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 57, 57, 58, 58, 59, 59, 60, 60, 60, 60, 60, 60, 60, 60,
   60, 60, 60, 60, 60, 60, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 64, 64, 65, 65,
   67, 67, 68, 68, 68, 68, 68, 68, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 70, 70, 70, 70,
   70, 70, 70, 70, 70, 70, 70, 70, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 72, 72, 72, 72,
   72, 72, 72, 72, 72, 72, 72, 72, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 74, 74, 74, 74,
   74, 74, 74, 74, 74, 74, 74, 74, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75,
   77, 77, 78, 80]

@[expose]
def regTab (P : Params) (g t : Nat) : List (Nat × Nat) :=
  [(2106, 4294967296 - (tilesOf P g - t)),
   (2107, t / 3 % 2),
   (2108, t % 3),
   (2109, (t / 2 + 1) % 2),
   (2110, t % 2),
   (1947, gateOff P g),
   (486, if lane g = 0 then 1 else 0),
   (1151, P.sharedBase + 8 * (t % 2) + 98368),
   (1152, 10000000),
   (1923, tid g),
   (1924, tid g / 32),
   (1932, tid g / 8 % 2),
   (1935, pairOff g),
   (1938, P.sharedBase),
   (1160, P.sharedBase + accOff g),
   (1916, P.sharedBase + accOff g + 28928),
   (1887, P.sharedBase + accOff g + 24832),
   (1857, P.sharedBase + accOff g + 20736),
   (1827, P.sharedBase + accOff g + 16640),
   (1797, P.sharedBase + accOff g + 12544),
   (1767, P.sharedBase + accOff g + 8448),
   (1737, P.sharedBase + accOff g + 4352),
   (1467, P.sharedBase + accOff g + 28672),
   (1416, P.sharedBase + accOff g + 24576),
   (1365, P.sharedBase + accOff g + 20480),
   (1314, P.sharedBase + accOff g + 16384),
   (1263, P.sharedBase + accOff g + 12288),
   (1212, P.sharedBase + accOff g + 8192),
   (1177, P.sharedBase + accOff g + 4096),
   (1161, P.sharedBase + accOff g + 256),
   (1939, 8 * (t % 3)),
   (1940, P.sharedBase + 8 * (t % 3)),
   (1156, P.sharedBase + 8 * (t % 3) + 98304),
   (1157, 10000000),
   (1941, P.sharedBase + 18048 * (t % 3)),
   (1943, laneOff g),
   (1944, P.sharedBase + 18048 * (t % 3) + laneOff g),
   (1158, P.sharedBase + 18048 * (t % 3) + laneOff g + 36992),
   (1159, P.sharedBase + 18048 * (t % 3) + laneOff g + 41088),
   (1168, 0),
   (1175, P.sharedBase + 18048 * (t % 3) + laneOff g + 37504),
   (1176, P.sharedBase + 18048 * (t % 3) + laneOff g + 41600),
   (1210, P.sharedBase + 18048 * (t % 3) + laneOff g + 38016),
   (1211, P.sharedBase + 18048 * (t % 3) + laneOff g + 42112),
   (1261, P.sharedBase + 18048 * (t % 3) + laneOff g + 38528),
   (1262, P.sharedBase + 18048 * (t % 3) + laneOff g + 42624),
   (1312, P.sharedBase + 18048 * (t % 3) + laneOff g + 39040),
   (1313, P.sharedBase + 18048 * (t % 3) + laneOff g + 43136),
   (1363, P.sharedBase + 18048 * (t % 3) + laneOff g + 39552),
   (1364, P.sharedBase + 18048 * (t % 3) + laneOff g + 43648),
   (1414, P.sharedBase + 18048 * (t % 3) + laneOff g + 40064),
   (1415, P.sharedBase + 18048 * (t % 3) + laneOff g + 44160),
   (1465, P.sharedBase + 18048 * (t % 3) + laneOff g + 40576),
   (1466, P.sharedBase + 18048 * (t % 3) + laneOff g + 44672),
   (1945, warpOff g),
   (1946, P.sharedBase + 18048 * (t % 3) + laneOff g + warpOff g),
   (1556, P.sharedBase + 18048 * (t % 3) + laneOff g + warpOff g + 32768),
   (1561, P.sharedBase + 18048 * (t % 3) + laneOff g + warpOff g + 33280),
   (1562, P.sharedBase + 18048 * (t % 3) + laneOff g + 49792),
   (1948, P.sharedBase + 18048 * (t % 3) + gateOff P g),
   (1619, P.sharedBase + 18048 * (t % 3) + laneOff g + 50304),
   (2005, 8 * (t % 2)),
   (2009, P.sharedBase + 4096 * (t % 2) + (warpOff g + laneOff g)),
   (1672, P.sharedBase + 4096 * (t % 2) + (warpOff g + laneOff g) + 86912),
   (1677, P.sharedBase + 4096 * (t % 2) + (warpOff g + laneOff g) + 87424),
   (2012, P.sharedBase + 18048 * (t % 3) + krOff g),
   (1682, P.sharedBase + 18048 * (t % 3) + krOff g + 45184),
   (2014, P.sharedBase + 18048 * (t % 3) + gtOff g),
   (1703, P.sharedBase + 18048 * (t % 3) + krOff g + 45696),
   (1732, P.sharedBase + 18048 * (t % 3) + krOff g + 46208),
   (1762, P.sharedBase + 18048 * (t % 3) + krOff g + 46720),
   (1792, P.sharedBase + 18048 * (t % 3) + krOff g + 47232),
   (1822, P.sharedBase + 18048 * (t % 3) + krOff g + 47744),
   (1852, P.sharedBase + 18048 * (t % 3) + krOff g + 48256),
   (1882, P.sharedBase + 18048 * (t % 3) + krOff g + 48768),
   (1921, 8),
   (1922, 128),
   (2031, P.sharedBase + 8 * (t % 2) + 98352),
   (2034, P.sharedBase + 8 * (t % 3) + 98328),
   (2035, 0)]

@[expose]
def addrTab : List (Nat × Nat × Nat) :=
  [(0, 0, 0), (0, 0, 0), (1158, 0, 16), (0, 0, 0), (1159, 0, 16), (0, 0, 0), (1160, 0, 16),
   (0, 0, 0), (1161, 0, 16), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1175, 0, 16),
   (0, 0, 0), (1176, 0, 16), (0, 0, 0), (1177, 0, 16), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
   (0, 0, 0), (1737, 0, 16), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1210, 0, 16),
   (0, 0, 0), (1211, 0, 16), (0, 0, 0), (1212, 0, 16), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
   (0, 0, 0), (1767, 0, 16), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1261, 0, 16),
   (0, 0, 0), (1262, 0, 16), (0, 0, 0), (1263, 0, 16), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
   (0, 0, 0), (1797, 0, 16), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1312, 0, 16),
   (0, 0, 0), (1313, 0, 16), (0, 0, 0), (1314, 0, 16), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
   (0, 0, 0), (1827, 0, 16), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1363, 0, 16),
   (0, 0, 0), (1364, 0, 16), (0, 0, 0), (1365, 0, 16), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
   (0, 0, 0), (1857, 0, 16), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1414, 0, 16),
   (0, 0, 0), (1415, 0, 16), (0, 0, 0), (1416, 0, 16), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
   (0, 0, 0), (1887, 0, 16), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1465, 0, 16),
   (0, 0, 0), (1466, 0, 16), (0, 0, 0), (1467, 0, 16), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
   (0, 0, 0), (1916, 0, 16), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
   (0, 0, 0), (0, 0, 0), (0, 0, 0), (1556, 0, 16), (0, 0, 0), (1561, 0, 16), (0, 0, 0),
   (1562, 0, 16), (0, 0, 0), (1948, 36864, 2), (1948, 36880, 2), (0, 0, 0), (0, 0, 0), (0, 0, 0),
   (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
   (0, 0, 0), (1619, 0, 16), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
   (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
   (1672, 0, 16), (0, 0, 0), (1677, 0, 16), (1682, 0, 16), (0, 0, 0), (2014, 49280, 4),
   (2014, 49312, 4), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1703, 0, 16), (0, 0, 0),
   (2014, 49344, 4), (2014, 49376, 4), (0, 0, 0), (1160, 0, 16), (0, 0, 0), (1161, 0, 16),
   (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1732, 0, 16), (0, 0, 0), (2014, 49408, 4),
   (2014, 49440, 4), (0, 0, 0), (1177, 0, 16), (0, 0, 0), (1737, 0, 16), (0, 0, 0), (0, 0, 0),
   (0, 0, 0), (0, 0, 0), (1762, 0, 16), (0, 0, 0), (2014, 49472, 4), (2014, 49504, 4), (0, 0, 0),
   (1212, 0, 16), (0, 0, 0), (1767, 0, 16), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
   (1792, 0, 16), (0, 0, 0), (2014, 49536, 4), (2014, 49568, 4), (0, 0, 0), (1263, 0, 16),
   (0, 0, 0), (1797, 0, 16), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1822, 0, 16), (0, 0, 0),
   (2014, 49600, 4), (2014, 49632, 4), (0, 0, 0), (1314, 0, 16), (0, 0, 0), (1827, 0, 16),
   (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1852, 0, 16), (0, 0, 0), (2014, 49664, 4),
   (2014, 49696, 4), (0, 0, 0), (1365, 0, 16), (0, 0, 0), (1857, 0, 16), (0, 0, 0), (0, 0, 0),
   (0, 0, 0), (0, 0, 0), (1882, 0, 16), (0, 0, 0), (2014, 49728, 4), (2014, 49760, 4), (0, 0, 0),
   (1416, 0, 16), (0, 0, 0), (1887, 0, 16), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
   (1467, 0, 16), (0, 0, 0), (1916, 0, 16), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)]

/-- The closed form of register `r` in tile `t`: the entry of `regTab` (0 for a register that
is not in the table). -/
@[expose]
def regVal (P : Params) (g t r : Nat) : Nat := ((regTab P g t).lookup r).getD 0

variable {P : Params} {g t : Nat}

/-! ### The entries of `regTab`, one equation per register (`rv_simp` rewrites with all) -/

theorem rv_2106 : regVal P g t 2106 =
    4294967296 - (tilesOf P g - t) := rfl
theorem rv_2107 : regVal P g t 2107 =
    t / 3 % 2 := rfl
theorem rv_2108 : regVal P g t 2108 =
    t % 3 := rfl
theorem rv_2109 : regVal P g t 2109 =
    (t / 2 + 1) % 2 := rfl
theorem rv_2110 : regVal P g t 2110 =
    t % 2 := rfl
theorem rv_1947 : regVal P g t 1947 =
    gateOff P g := rfl
theorem rv_486 : regVal P g t 486 =
    if lane g = 0 then 1 else 0 := rfl
theorem rv_1151 : regVal P g t 1151 =
    P.sharedBase + 8 * (t % 2) + 98368 := rfl
theorem rv_1152 : regVal P g t 1152 =
    10000000 := rfl
theorem rv_1923 : regVal P g t 1923 =
    tid g := rfl
theorem rv_1924 : regVal P g t 1924 =
    tid g / 32 := rfl
theorem rv_1932 : regVal P g t 1932 =
    tid g / 8 % 2 := rfl
theorem rv_1935 : regVal P g t 1935 =
    pairOff g := rfl
theorem rv_1938 : regVal P g t 1938 =
    P.sharedBase := rfl
theorem rv_1160 : regVal P g t 1160 =
    P.sharedBase + accOff g := rfl
theorem rv_1916 : regVal P g t 1916 =
    P.sharedBase + accOff g + 28928 := rfl
theorem rv_1887 : regVal P g t 1887 =
    P.sharedBase + accOff g + 24832 := rfl
theorem rv_1857 : regVal P g t 1857 =
    P.sharedBase + accOff g + 20736 := rfl
theorem rv_1827 : regVal P g t 1827 =
    P.sharedBase + accOff g + 16640 := rfl
theorem rv_1797 : regVal P g t 1797 =
    P.sharedBase + accOff g + 12544 := rfl
theorem rv_1767 : regVal P g t 1767 =
    P.sharedBase + accOff g + 8448 := rfl
theorem rv_1737 : regVal P g t 1737 =
    P.sharedBase + accOff g + 4352 := rfl
theorem rv_1467 : regVal P g t 1467 =
    P.sharedBase + accOff g + 28672 := rfl
theorem rv_1416 : regVal P g t 1416 =
    P.sharedBase + accOff g + 24576 := rfl
theorem rv_1365 : regVal P g t 1365 =
    P.sharedBase + accOff g + 20480 := rfl
theorem rv_1314 : regVal P g t 1314 =
    P.sharedBase + accOff g + 16384 := rfl
theorem rv_1263 : regVal P g t 1263 =
    P.sharedBase + accOff g + 12288 := rfl
theorem rv_1212 : regVal P g t 1212 =
    P.sharedBase + accOff g + 8192 := rfl
theorem rv_1177 : regVal P g t 1177 =
    P.sharedBase + accOff g + 4096 := rfl
theorem rv_1161 : regVal P g t 1161 =
    P.sharedBase + accOff g + 256 := rfl
theorem rv_1939 : regVal P g t 1939 =
    8 * (t % 3) := rfl
theorem rv_1940 : regVal P g t 1940 =
    P.sharedBase + 8 * (t % 3) := rfl
theorem rv_1156 : regVal P g t 1156 =
    P.sharedBase + 8 * (t % 3) + 98304 := rfl
theorem rv_1157 : regVal P g t 1157 =
    10000000 := rfl
theorem rv_1941 : regVal P g t 1941 =
    P.sharedBase + 18048 * (t % 3) := rfl
theorem rv_1943 : regVal P g t 1943 =
    laneOff g := rfl
theorem rv_1944 : regVal P g t 1944 =
    P.sharedBase + 18048 * (t % 3) + laneOff g := rfl
theorem rv_1158 : regVal P g t 1158 =
    P.sharedBase + 18048 * (t % 3) + laneOff g + 36992 := rfl
theorem rv_1159 : regVal P g t 1159 =
    P.sharedBase + 18048 * (t % 3) + laneOff g + 41088 := rfl
theorem rv_1168 : regVal P g t 1168 =
    0 := rfl
theorem rv_1175 : regVal P g t 1175 =
    P.sharedBase + 18048 * (t % 3) + laneOff g + 37504 := rfl
theorem rv_1176 : regVal P g t 1176 =
    P.sharedBase + 18048 * (t % 3) + laneOff g + 41600 := rfl
theorem rv_1210 : regVal P g t 1210 =
    P.sharedBase + 18048 * (t % 3) + laneOff g + 38016 := rfl
theorem rv_1211 : regVal P g t 1211 =
    P.sharedBase + 18048 * (t % 3) + laneOff g + 42112 := rfl
theorem rv_1261 : regVal P g t 1261 =
    P.sharedBase + 18048 * (t % 3) + laneOff g + 38528 := rfl
theorem rv_1262 : regVal P g t 1262 =
    P.sharedBase + 18048 * (t % 3) + laneOff g + 42624 := rfl
theorem rv_1312 : regVal P g t 1312 =
    P.sharedBase + 18048 * (t % 3) + laneOff g + 39040 := rfl
theorem rv_1313 : regVal P g t 1313 =
    P.sharedBase + 18048 * (t % 3) + laneOff g + 43136 := rfl
theorem rv_1363 : regVal P g t 1363 =
    P.sharedBase + 18048 * (t % 3) + laneOff g + 39552 := rfl
theorem rv_1364 : regVal P g t 1364 =
    P.sharedBase + 18048 * (t % 3) + laneOff g + 43648 := rfl
theorem rv_1414 : regVal P g t 1414 =
    P.sharedBase + 18048 * (t % 3) + laneOff g + 40064 := rfl
theorem rv_1415 : regVal P g t 1415 =
    P.sharedBase + 18048 * (t % 3) + laneOff g + 44160 := rfl
theorem rv_1465 : regVal P g t 1465 =
    P.sharedBase + 18048 * (t % 3) + laneOff g + 40576 := rfl
theorem rv_1466 : regVal P g t 1466 =
    P.sharedBase + 18048 * (t % 3) + laneOff g + 44672 := rfl
theorem rv_1945 : regVal P g t 1945 =
    warpOff g := rfl
theorem rv_1946 : regVal P g t 1946 =
    P.sharedBase + 18048 * (t % 3) + laneOff g + warpOff g := rfl
theorem rv_1556 : regVal P g t 1556 =
    P.sharedBase + 18048 * (t % 3) + laneOff g + warpOff g + 32768 := rfl
theorem rv_1561 : regVal P g t 1561 =
    P.sharedBase + 18048 * (t % 3) + laneOff g + warpOff g + 33280 := rfl
theorem rv_1562 : regVal P g t 1562 =
    P.sharedBase + 18048 * (t % 3) + laneOff g + 49792 := rfl
theorem rv_1948 : regVal P g t 1948 =
    P.sharedBase + 18048 * (t % 3) + gateOff P g := rfl
theorem rv_1619 : regVal P g t 1619 =
    P.sharedBase + 18048 * (t % 3) + laneOff g + 50304 := rfl
theorem rv_2005 : regVal P g t 2005 =
    8 * (t % 2) := rfl
theorem rv_2009 : regVal P g t 2009 =
    P.sharedBase + 4096 * (t % 2) + (warpOff g + laneOff g) := rfl
theorem rv_1672 : regVal P g t 1672 =
    P.sharedBase + 4096 * (t % 2) + (warpOff g + laneOff g) + 86912 := rfl
theorem rv_1677 : regVal P g t 1677 =
    P.sharedBase + 4096 * (t % 2) + (warpOff g + laneOff g) + 87424 := rfl
theorem rv_2012 : regVal P g t 2012 =
    P.sharedBase + 18048 * (t % 3) + krOff g := rfl
theorem rv_1682 : regVal P g t 1682 =
    P.sharedBase + 18048 * (t % 3) + krOff g + 45184 := rfl
theorem rv_2014 : regVal P g t 2014 =
    P.sharedBase + 18048 * (t % 3) + gtOff g := rfl
theorem rv_1703 : regVal P g t 1703 =
    P.sharedBase + 18048 * (t % 3) + krOff g + 45696 := rfl
theorem rv_1732 : regVal P g t 1732 =
    P.sharedBase + 18048 * (t % 3) + krOff g + 46208 := rfl
theorem rv_1762 : regVal P g t 1762 =
    P.sharedBase + 18048 * (t % 3) + krOff g + 46720 := rfl
theorem rv_1792 : regVal P g t 1792 =
    P.sharedBase + 18048 * (t % 3) + krOff g + 47232 := rfl
theorem rv_1822 : regVal P g t 1822 =
    P.sharedBase + 18048 * (t % 3) + krOff g + 47744 := rfl
theorem rv_1852 : regVal P g t 1852 =
    P.sharedBase + 18048 * (t % 3) + krOff g + 48256 := rfl
theorem rv_1882 : regVal P g t 1882 =
    P.sharedBase + 18048 * (t % 3) + krOff g + 48768 := rfl
theorem rv_1921 : regVal P g t 1921 =
    8 := rfl
theorem rv_1922 : regVal P g t 1922 =
    128 := rfl
theorem rv_2031 : regVal P g t 2031 =
    P.sharedBase + 8 * (t % 2) + 98352 := rfl
theorem rv_2034 : regVal P g t 2034 =
    P.sharedBase + 8 * (t % 3) + 98328 := rfl
theorem rv_2035 : regVal P g t 2035 =
    0 := rfl

/-- Rewrite `regVal P g t r`, for a literal register `r`, to its closed form. -/
macro "rv_simp" : tactic => `(tactic| simp only [
    rv_2106, rv_2107, rv_2108, rv_2109, rv_2110, rv_1947, rv_486, rv_1151, rv_1152, rv_1923,
    rv_1924, rv_1932, rv_1935, rv_1938, rv_1160, rv_1916, rv_1887, rv_1857, rv_1827, rv_1797,
    rv_1767, rv_1737, rv_1467, rv_1416, rv_1365, rv_1314, rv_1263, rv_1212, rv_1177, rv_1161,
    rv_1939, rv_1940, rv_1156, rv_1157, rv_1941, rv_1943, rv_1944, rv_1158, rv_1159, rv_1168,
    rv_1175, rv_1176, rv_1210, rv_1211, rv_1261, rv_1262, rv_1312, rv_1313, rv_1363, rv_1364,
    rv_1414, rv_1415, rv_1465, rv_1466, rv_1945, rv_1946, rv_1556, rv_1561, rv_1562, rv_1948,
    rv_1619, rv_2005, rv_2009, rv_1672, rv_1677, rv_2012, rv_1682, rv_2014, rv_1703, rv_1732,
    rv_1762, rv_1792, rv_1822, rv_1852, rv_1882, rv_1921, rv_1922, rv_2031, rv_2034, rv_2035])

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute

end
end

open PTX.V5 (okPoll arrivesOn arrivals)
open PTX.V5.Core (b32 readBits_b32 toNat_ofNat_lt)
open PTX.V5.Domain (mbarClusterLoc_ptr)
open PTX.V5.Step (rowVals_bytes matrixRowLoc_b32)

section

public section

/-! # The reference invariant of the Compute phase (instructions 2106 to 2944): statement

The phase is the tile loop of a compute thread (thread index below 128 in its block). For tile
`t` of the `T` tiles of the block's sequence the thread

* polls the "empty" mbarrier of output stage `t % 2` (instruction 2144) and the "full" mbarrier
  of input stage `t % 3` (2186) until each poll succeeds;
* executes 182 warp matrix instructions (44 `ldmatrix`, 104 `mma.sync`, 16 `movmatrix`,
  18 `stmatrix`) with 18 scalar loads between them: 262 events, because an `ldmatrix` is the read
  of the lane's row followed by the matrix event, and an `stmatrix` the matrix event followed by
  the write of the lane's row;
* arrives on the named barrier `bar.sync 8, 128` (2913), executes `fence.proxy.async` (2914),
  arrives on the "full" mbarrier of output stage `t % 2` (2920) and on the "empty" mbarrier of
  input stage `t % 3` (2928).

**Positions.** A position (`Pos`) is the phase's entry (the site `bar_5`) or a pair of a tile
`t` and an index `n < 268` in the straight line of the tile's 268 events: 0 and 1 are the two
polls, 2 to 263 the events of the matrix instructions and scalar loads in program order, 264 the
named barrier, 265 the fence, 266 and 267 the two arrivals. `skOf n` is the kind of the site of
position `n` (table `skTab`). A failed poll leaves the position unchanged. The five breakpoint
sites of the phase are no positions: no state of the invariant is at one of them.

**Register facts** (`Tile`). The code of a tile assigns each of its control registers once, so
the facts of a position are a prefix of one table: `regKeys` lists the registers in program
order, `regVal P g t r` is the closed form of register `r` in tile `t` (table `regTab`), and at
position `n` the first `cntOf n` registers hold the 64-bit words of their closed forms (`Regs`).
The first seven registers of the table are the ones carried around the loop: the loop counter
`%r1800` (the tile minus the number of tiles, as a 32-bit word), the parity `%r1801` and the
stage `%r1802` of the input pipeline, the parity `%r1803` and the stage `%r1804` of the output
pipeline, the gate offset `%r1641` and the election flag `%r180`. Besides the registers: the
role (`tid g < 128`), the tile is one of the sequence's (`t < T`), and the three flags that keep
the thread away from the breakpoints (`%p71`, `%p73`; `%p72` from the first poll's success on).
The data registers (the 128 carries and everything computed from memory) are opaque values of
the thread machine and have no fact; the one opaque slot with a fact is `remAddr32` at the last
position, the pointer `mapa` returns for the last arrival (`remPtr`).

**Ledger** (`led`): a function of the position, in the form `ledAt` of `Interface.lean`: at
position `n` of tile `t` the thread has polled the "empty" output mbarrier for `t` tiles and
once more if `n ≥ 1`, the "full" input mbarrier for `t` tiles and once more if `n ≥ 2`, made
`t` named barriers and one more if `n ≥ 265`, arrived on the "full" output mbarrier for `t`
tiles and once more if `n = 267`, arrived on the "empty" input mbarrier for `t` tiles, and made
`182 t + matOf n` matrix events.

**Counted events** (`Pos.idx`). An event *counts* (`Event.counts`) unless it is a failed poll.
The invariant also states how many counted events the thread has made since the entry:
`1 + 268 t + n` at position `n` of tile `t`. The number is strictly increasing along the
phase, so it identifies the position of every earlier event; the exports use it to find, for
an event of the thread, the earlier events that the contracts ask for (the fence between an
access and an arrival, the row writes before an arrival). The count is relative to the entry
(the trace position `j0` of the state at `bar_5`), so that the entry condition does not have to
state an absolute number.

Abbreviations: `T = tilesOf P g`, `S = P.sharedBase`, `W n` the 64-bit word of the number `n`.
Register ids are those of the generated thread machine (`%rN` is `306 + N`, `%pN` is `N`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section

/-! ### The tables as functions -/

/-- The kind of the site of position `n` of a tile. -/
@[expose]
def skOf (n : Nat) : SK := skTab.getD n (.wait 7)

/-- The matrix events of the tile made before position `n`. -/
@[expose]
def matOf (n : Nat) : Nat := matTab.getD n 0

/-- The number of registers of `regKeys` assigned when the thread is at position `n`. -/
@[expose]
def cntOf (n : Nat) : Nat := cntTab.getD n 0

/-! ### Positions -/

/-- The positions of the phase. -/
inductive Pos where
  /-- The entry: `bar_5` (instruction 1402), before its event. -/
  | entry
  /-- Position `n` (below 268) of tile `t`. -/
  | tile (t n : Nat)
@[expose] section
deriving instance DecidableEq for Pos
end

/-- The site of a state at a position. -/
@[expose]
def Pos.At : Pos → Site → Prop
  | .entry, s => s = .bar 5
  | .tile _ n, s => (skOf n).At s

/-- The counted events (all events but failed polls) between the entry and a position. -/
@[expose]
def Pos.idx : Pos → Nat
  | .entry => 0
  | .tile t n => 1 + 268 * t + n

/-! ### Register facts -/

/-- **The registers `keys` hold the words of their closed forms `val`.** -/
@[expose]
def Regs (keys : List Nat) (val : Nat → Nat) (w : Nat → BitVec 64) : Prop :=
  ∀ r ∈ keys, w r = W (val r)

/-- The pointer that `mapa` (instruction 2927) writes to the register `remAddr32` (opaque slot
3434) for the "empty" mbarrier of the input stage of tile `t`: a 32-bit shared pointer into the
thread's own block (a block is its own cluster). -/
@[expose]
def remPtr (P : Params) (L : Launch) (g t : Nat) : Value :=
  mapaVal L g ⟨.shared, g / L.block, P.sharedBase + 8 * (t % 3) + 98328⟩

/-- **The facts of position `n` of tile `t`**, about the word file `w`, the predicate file `p`
and the opaque slots `x` of the state: the thread is a compute thread, the tile is one of its
sequence's, the registers assigned so far hold their closed forms, the flags `%p71`
(`not %p83`), `%p73` (`not (%p84 or %p85)`) and, after the first poll, `%p72`
(`%tid.x < 128`) are true, and at the last position the slot of `remAddr32` holds the pointer
to the mbarrier of the last arrival. -/
structure Tile (P : Params) (L : Launch) (g t n : Nat) (w : Nat → BitVec 64) (p : Nat → Bool)
    (x : Nat → Value) : Prop where
  compute : tid g < 128
  lt : t < tilesOf P g
  pos : n < 268
  regs : Regs (regKeys.take (cntOf n)) (regVal P g t) w
  p71 : p 71 = true
  p73 : p 73 = true
  p72 : 1 ≤ n → p 72 = true
  rem : n = 267 → x 3434 = remPtr P L g t

/-- **The registers at a position.** -/
@[expose]
def AtPos (P : Params) (L : Launch) (g : Nat) : Pos → D → Prop
  | .entry, d => Entry P g d
  | .tile t n, d => Tile P L g t n d.w d.p d.x

/-- **The reference invariant of a state at a position.** -/
structure RefAt (P : Params) (L : Launch) (g : Nat) (pos : Pos) (d : D) : Prop where
  site : pos.At d.site
  facts : AtPos P L g pos d

/-! ### The ledger -/

/-- 1 from position `k` on, 0 before. -/
@[expose]
def ind (k n : Nat) : Nat := if k ≤ n then 1 else 0

/-- **The ledger before a position.** -/
@[expose]
def led : Pos → Led
  | .entry => ledEntry
  | .tile t n =>
    ledAt (t + ind 1 n) (t + ind 2 n) (t + ind 265 n) (t + ind 267 n) t (182 * t + matOf n)

variable (P : Params) (L : Launch) (X : Execution) (g : Nat)

/-- The counted events of thread `g` among its events `j0` to `k - 1`. -/
@[expose]
def counted (j0 k : Nat) : Nat := (((X.tr g).take k).drop j0).countP Event.counts

/-- **The invariant of the Compute phase** before the thread's event `k`, for a thread whose
state before its event `j0` was the phase's entry: the state is at a position with that
position's register facts, the ledger of the first `k` events is the position's, and the
counted events since the entry are the position's. -/
@[expose]
def Inv (j0 k : Nat) (d : D) : Prop :=
  ∃ pos, RefAt P L g pos d ∧ ledOf L (g / L.block) ((X.tr g).take k) = led pos ∧ j0 ≤ k ∧
    counted X g j0 k = pos.idx

/-- **The exit condition of the Compute phase** before the thread's event `k`: the state at
`bar_7` with the exit's registers, the exit's ledger, and `1 + 268 T` counted events since the
entry (the sixth `bar.sync 0` and 268 per tile). -/
@[expose]
def Out (j0 k : Nat) (d : D) : Prop :=
  Exit P g d ∧ ledOf L (g / L.block) ((X.tr g).take k) = ledExit P g ∧ j0 ≤ k ∧
    counted X g j0 k = 1 + 268 * tilesOf P g

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute

end
end

open PTX.V5 (okPoll arrivesOn arrivals)
open PTX.V5.Core (b32 readBits_b32 toNat_ofNat_lt)
open PTX.V5.Domain (mbarClusterLoc_ptr)
open PTX.V5.Step (rowVals_bytes matrixRowLoc_b32)

section

public section

/-! # The arithmetic of the Compute phase, in closed form

Each lemma states once what a group of integer instructions of the tile loop computes, as an
equation between the term of the generated thread machine (in the 32-bit vocabulary of
`Lemmas/Flow/Arith32.lean`) and the word `W n` of a number. The step lemmas of the phase
(`Steps*.lean`) rewrite with them.

* **Launch words**: the number of tokens of the batch as `ld.param.b32` reads it
  (`totalParam`), the gate offset (`gate_word`, `gateOff_word`: instructions 2117 to 2124 and
  2131), the loop counter (`counter_word`: instructions 2126 and 2127).
* **Thread-index words**: the parts of the addresses that depend on the thread's index in its
  block. The index is below 128, so each is one statement about the 128 numbers, checked by
  evaluation (`decide`): `warp_w`, `bit3_w`, `pair_w`, `acc_w`, `lane_w`, `warp10_w`,
  `warpLane_w`, `kr_w`, `gt_w`, `half_w`; `tid_*` are their instances at `tid g`.
* **Stage and parity words**: the mbarrier offsets `8 * stage` (`shl3_3`, `shl3_2`), the two
  stage bases (`mad18040`, `mad4088`), and the update of the stages, the parities and the loop
  counter at the end of a tile (`stage3_next`, `par3_next`, `stage2_next`, `par2_next`,
  `counter_next`, `counter_last`).
* **`mapa`**: with rank 0 it returns the address it is given (`mapaPeer_own`; a block is its
  own cluster).

`W n` is the 64-bit word of the number `n`; `T = tilesOf P g`. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {g t : Nat}

/-! ### Ranges -/

/-- The tokens of a thread's sequence are tokens of the batch. -/
theorem first_le (hpre : Pre P L mem0) (g : Nat) :
    firstToken P.length (seqOf P g) + P.length (seqOf P g) ≤ P.total := by
  have h := Startup.cu_succ P (seqOf P g)
  have h2 := Startup.cu_le P (i := seqOf P g + 1) (Startup.seq_lt hpre g)
  simp only [Startup.cu] at h h2
  omega

/-- The number of tiles of a sequence is below `2 ^ 27`. -/
theorem tiles_lt (hpre : Pre P L mem0) (g : Nat) : tilesOf P g < 2 ^ 27 := by
  have h1 := first_le hpre g
  have h2 := Startup.total_lt hpre
  simp only [tilesOf, tiles]
  omega

/-- A sequence with a token has a tile, and conversely. -/
theorem tiles_pos_iff (P : Params) (g : Nat) : 0 < tilesOf P g ↔ 0 < P.length (seqOf P g) := by
  simp only [tilesOf, tiles]
  omega

/-- The global index of the sequence's first token in the `[heads, tokens]` array. -/
theorem gateIdx_lt (hpre : Pre P L mem0) (hg : g < L.threads) :
    P.total * headOf P g + firstToken P.length (seqOf P g) < 2 ^ 31 := by
  have h1 := first_le hpre g
  have h3 := headOf_lt hpre hg
  have h4 : P.total * (headOf P g + 1) ≤ P.total * P.heads := Nat.mul_le_mul_left _ h3
  have h5 := hpre.headTokensRange
  rw [Nat.mul_comm P.heads] at h5
  rw [Nat.mul_add, Nat.mul_one] at h4
  omega

/-! ### Launch words -/

/-- Parameter 12 (the number of tokens of the batch), as `ld.param.b32` reads it. -/
theorem totalParam (hpre : Pre P L mem0) : r32 (paramBits L 12) = W P.total := by
  have h1 := Startup.total_lt hpre
  rw [paramBits, paramName_12, hpre.paramTokens]
  exact r32_W (by omega)

/-- **The gate position** (instructions 2117 to 2121): `(T_total * head + first token) & 7`. -/
theorem gate_word (hpre : Pre P L mem0) (hg : g < L.threads) :
    andi (mad32 (r32 (paramBits L 12)) (sreg ((L.ctaidOf (g / L.block)).get .y))
      (low32 (W (firstToken P.length (seqOf P g))))) 7 = W (gate P g) := by
  have h1 := gateIdx_lt hpre hg
  have h2 := Startup.total_lt hpre
  have h3 := headOf_lt hpre hg
  have h4 := hpre.headsLt
  have h5 := Startup.cu_r32 hpre (i := seqOf P g) (Startup.seq_lt hpre g).le
  simp only [Startup.cu] at h5
  rw [totalParam hpre, ctaidY hpre hg, h5,
    mad32_W (by omega) (by omega) (by omega), Startup.and7 (by omega)]
  rfl

/-- The shift and the mask of instructions 2122 to 2124 and 2131, for the 8 gate positions and
the 128 thread indices. -/
theorem half_w : ∀ k < 8, ∀ n < 128, shl (add32 (W k) (andi (shru (W n) 2) 7)) 1 =
    W (2 * (k + n / 4 % 8)) := by
  decide +kernel

/-- **The gate offset** `%r1641` (instructions 2122 to 2124 and 2131). -/
theorem gateOff_word (hc : tid g < 128) :
    shl (add32 (W (gate P g)) (andi (shru (W (tid g)) 2) 7)) 1 = W (gateOff P g) :=
  half_w _ (gate_lt P g) _ hc

/-- **The loop counter at the first tile** `%r1800` (instructions 2126 and 2127): minus the
number of tiles, as a 32-bit word. -/
theorem counter_word {T : Nat} (h1 : 1 ≤ T) (hT : T < 2 ^ 27) :
    neg32 (max32 (W T) (i32 1)) = W (4294967296 - (T - 0)) := by
  have e1 : (i32 1 : BitVec 64) = W 1 := rfl
  rw [e1, Ref.max_word (by omega) (by omega), Nat.max_eq_left h1, Ref.neg_word (by omega)]
  congr 1
  omega

/-! ### Thread-index words -/

theorem warp_w : ∀ n < 128, shru (W n) 5 = W (n / 32) := by decide +kernel

theorem bit3_w : ∀ n < 128, andi (shru (W n) 3) 1 = W (n / 8 % 2) := by decide +kernel

theorem pair_w : ∀ n < 128, or32 (or32 (andi (shl (W n) 3) 56) (andi (shl (W n) 2) 64))
    (andi (shl (W n) 7) 1024) = W (8 * (n % 8) + 64 * (n / 16 % 2) + 1024 * (n / 8 % 2)) := by
  decide +kernel

theorem acc_w : ∀ n < 128, shl (add32 (shl (W (n / 32)) 8)
    (W (8 * (n % 8) + 64 * (n / 16 % 2) + 1024 * (n / 8 % 2)))) 1 =
    W (512 * (n / 32) + 16 * (n % 8) + 128 * (n / 16 % 2) + 2048 * (n / 8 % 2)) := by
  decide +kernel

theorem lane_w : ∀ n < 128, andi (shl (W n) 4) 496 = W (16 * (n % 32)) := by decide +kernel

theorem warp10_w : ∀ n < 128, shl (W (n / 32)) 10 = W (1024 * (n / 32)) := by decide +kernel

theorem warpLane_w : ∀ n < 128, or32 (W (1024 * (n / 32))) (W (16 * (n % 32))) =
    W (1024 * (n / 32) + 16 * (n % 32)) := by
  decide +kernel

theorem kr_w : ∀ n < 128, shl (mad32 (W (n / 8 % 2)) (i32 (-896))
    (W (8 * (n % 8) + 64 * (n / 16 % 2) + 1024 * (n / 8 % 2)))) 1 =
    W (16 * (n % 8) + 256 * (n / 8 % 2) + 128 * (n / 16 % 2)) := by
  decide +kernel

theorem gt_w : ∀ n < 128, andi (W n) 28 = W (4 * (n / 4 % 8)) := by decide +kernel

/-- `%r1618 = %tid.x >> 5`: the warp. -/
theorem tid_warp (hc : tid g < 128) : shru (W (tid g)) 5 = W (tid g / 32) := warp_w _ hc

/-- `%r1626 = (%tid.x >> 3) & 1`. -/
theorem tid_bit3 (hc : tid g < 128) : andi (shru (W (tid g)) 3) 1 = W (tid g / 8 % 2) :=
  bit3_w _ hc

/-- `%r1629` (instructions 2152 to 2161). -/
theorem tid_pair (hc : tid g < 128) :
    or32 (or32 (andi (shl (W (tid g)) 3) 56) (andi (shl (W (tid g)) 2) 64))
      (andi (shl (W (tid g)) 7) 1024) = W (pairOff g) := pair_w _ hc

/-- `%r1631` (instructions 2151, 2162 and 2163): the offset of the lane's first row of the
bfloat16 state copy. -/
theorem tid_acc (hc : tid g < 128) :
    shl (add32 (shl (W (tid g / 32)) 8) (W (pairOff g))) 1 = W (accOff g) := acc_w _ hc

/-- `%r1637 = (%tid.x << 4) & 496`. -/
theorem tid_lane (hc : tid g < 128) : andi (shl (W (tid g)) 4) 496 = W (laneOff g) :=
  lane_w _ hc

/-- `%r1639 = %r1618 << 10`. -/
theorem tid_warp10 (hc : tid g < 128) : shl (W (tid g / 32)) 10 = W (warpOff g) :=
  warp10_w _ hc

/-- `%r1702 = %r1639 | %r1637`. -/
theorem tid_warpLane (hc : tid g < 128) :
    or32 (W (warpOff g)) (W (laneOff g)) = W (warpOff g + laneOff g) := warpLane_w _ hc

/-- `%r1705` (instructions 2506 and 2507): the lane's row of `k_restored`. -/
theorem tid_kr (hc : tid g < 128) :
    shl (mad32 (W (tid g / 8 % 2)) (i32 (-896)) (W (pairOff g))) 1 = W (krOff g) := kr_w _ hc

/-- `%r1707 = %tid.x & 28`. -/
theorem tid_gt (hc : tid g < 128) : andi (W (tid g)) 28 = W (gtOff g) := gt_w _ hc

/-! ### Stage and parity words -/

theorem shl3_small : ∀ a < 3, shl (W a) 3 = W (8 * a) := by decide +kernel

/-- `8 * stage` of an input stage (`shl.b32 %r1633, %r1802, 3`). -/
theorem shl3_3 (t : Nat) : shl (W (t % 3)) 3 = W (8 * (t % 3)) :=
  shl3_small _ (Nat.mod_lt _ (by decide))

/-- `8 * stage` of an output stage (`shl.b32 %r847, %r1804, 3`). -/
theorem shl3_2 (t : Nat) : shl (W (t % 2)) 3 = W (8 * (t % 2)) :=
  shl3_small _ (by omega)

/-- `i32` of a small literal is its word. -/
theorem i32_lit {n : Nat} (hn : n < 2 ^ 31) : i32 (n : Int) = W n := i32_W hn

/-- **The base of the input stage** `%r1635` (`mad.lo.s32 %r1635, %r1802, 18040, %r1634`). -/
theorem mad18040 {S : Nat} (hS : S + 98392 ≤ 2 ^ 18) (t : Nat) :
    mad32 (W (t % 3)) (i32 18040) (W (S + 8 * (t % 3))) = W (S + 18048 * (t % 3)) := by
  have e : (i32 18040 : BitVec 64) = W 18040 := rfl
  have h3 : t % 3 < 3 := Nat.mod_lt _ (by decide)
  rw [e, mad32_W (by omega) (by omega) (by omega)]
  congr 1
  omega

/-- **The base of the output stage** `%r1701` (`mad.lo.s32 %r1701, %r1804, 4088, %r1700`). -/
theorem mad4088 {S : Nat} (hS : S + 98392 ≤ 2 ^ 18) (t : Nat) :
    mad32 (W (t % 2)) (i32 4088) (W (S + 8 * (t % 2))) = W (S + 4096 * (t % 2)) := by
  have e : (i32 4088 : BitVec 64) = W 4088 := rfl
  have h3 : t % 2 < 2 := Nat.mod_lt _ (by decide)
  rw [e, mad32_W (by omega) (by omega) (by omega)]
  congr 1
  omega

theorem stage3_small : ∀ a < 3, sel (scmpi .eq .b (addi (W a) 1) 3) (i32 0) (addi (W a) 1) =
    W (if a = 2 then 0 else a + 1) := by decide +kernel

theorem par3_small : ∀ a < 3, ∀ b < 2,
    xor32 (W b) (sel (scmpi .eq .b (addi (W a) 1) 3) (i32 1) (i32 0)) =
      W (if a = 2 then 1 - b else b) := by decide +kernel

theorem stage2_small : ∀ a < 2, sel (scmpi .eq .b (addi (W a) 1) 2) (i32 0) (addi (W a) 1) =
    W (if a = 1 then 0 else a + 1) := by decide +kernel

theorem par2_small : ∀ a < 2, ∀ b < 2,
    xor32 (W b) (sel (scmpi .eq .b (addi (W a) 1) 2) (i32 1) (i32 0)) =
      W (if a = 1 then 1 - b else b) := by decide +kernel

/-- **The input stage of the next tile** (instructions 2931 to 2933). -/
theorem stage3_next (t : Nat) :
    sel (scmpi .eq .b (addi (W (t % 3)) 1) 3) (i32 0) (addi (W (t % 3)) 1) = W ((t + 1) % 3) := by
  rw [stage3_small _ (Nat.mod_lt _ (by decide))]
  congr 1
  split <;> omega

/-- **The parity of the next tile's poll of the input pipeline** (instructions 2934, 2935): it
flips when the stage wraps. -/
theorem par3_next (t : Nat) :
    xor32 (W (t / 3 % 2)) (sel (scmpi .eq .b (addi (W (t % 3)) 1) 3) (i32 1) (i32 0)) =
      W ((t + 1) / 3 % 2) := by
  rw [par3_small _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide))]
  congr 1
  split <;> omega

/-- **The output stage of the next tile** (instructions 2936 to 2938). -/
theorem stage2_next (t : Nat) :
    sel (scmpi .eq .b (addi (W (t % 2)) 1) 2) (i32 0) (addi (W (t % 2)) 1) = W ((t + 1) % 2) := by
  rw [stage2_small _ (Nat.mod_lt _ (by decide))]
  congr 1
  split <;> omega

/-- **The parity of the next tile's poll of the output pipeline** (instructions 2939, 2940). -/
theorem par2_next (t : Nat) :
    xor32 (W ((t / 2 + 1) % 2)) (sel (scmpi .eq .b (addi (W (t % 2)) 1) 2) (i32 1) (i32 0)) =
      W (((t + 1) / 2 + 1) % 2) := by
  rw [par2_small _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide))]
  congr 1
  split <;> omega

/-- **The loop counter of the next tile** (`add.s32 %r1800, %r1800, 1`), when a tile is left. -/
theorem counter_next {T t : Nat} (ht : t + 1 < T) (hT : T < 2 ^ 27) :
    addi (W (4294967296 - (T - t))) 1 = W (4294967296 - (T - (t + 1))) := by
  rw [addi1_W (by omega)]
  congr 1
  omega

/-- **The loop counter after the last tile** is zero. -/
theorem counter_last {T t : Nat} (ht : t + 1 = T) :
    addi (W (4294967296 - (T - t))) 1 = W 0 := by
  have e : 4294967296 - (T - t) = 4294967295 := by omega
  rw [e]
  decide +kernel

/-- The loop counter of a tile that is not the last is not zero. -/
theorem counter_ne {T t : Nat} (ht : t < T) (hT : T < 2 ^ 27) :
    scmpi .eq .b (W (4294967296 - (T - t))) 0 = false := by
  rw [Startup.cmp_eq0 (by omega)]
  exact decide_eq_false (by omega)

/-! ### `mapa` -/

/-- **`mapa` with rank 0 returns the address it is given**: a block is its own cluster. (The
Store phase has the same lemma in `Ref/Store/Arith.lean`; the two phases do not import each
other.) -/
theorem mapaPeer_own (hpre : Pre P L mem0) (hg : g < L.threads) {a : Nat} (ha : a < 2 ^ 32) :
    mapaPeer L g (W a) (W 0) = some ⟨.shared, g / L.block, a⟩ := by
  have hc : g / L.block < L.grid := by
    rw [block_div hpre, hpre.grid]
    exact cta_lt hpre hg
  have h0 : (truncBits 32 (W 0)).toNat = 0 := by decide
  have h1 : (truncBits 32 (W a)).toNat = a := by
    simp only [truncBits, W, BitVec.toNat_ofNat]; omega
  simp only [mapaPeer, hg, hc, and_self, ↓reduceIte, h0, h1, Launch.mapShared,
    Launch.peerCta_unit (unitClusters hpre) (cta_lt_nclusters hpre hg) hc, Option.map_some]

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute

end
end

open PTX.V5 (okPoll arrivesOn arrivals)
open PTX.V5.Core (b32 readBits_b32 toNat_ofNat_lt)
open PTX.V5.Domain (mbarClusterLoc_ptr)
open PTX.V5.Step (rowVals_bytes matrixRowLoc_b32)

section

public section

/-! # Tools for the steps of the Compute phase

A step of the phase's invariant goes from position `n` of a tile to position `n + 1`: the
transition function of the thread machine rewrites some registers (`setW l w`) and the facts of
the new position are those of the old one plus the closed forms of the registers written. This
file has the parts of such a step that do not depend on the position.

* `Regs.frame`: the facts of a list of registers survive a rewriting of other registers; the
  side condition is a check on two lists of register ids (closed, so `decide` proves it).
* `Tile.step`: a step that writes registers; `Tile.same`: a step that writes none.
* `Regs.one`, `Regs.cons`, `Regs.nil`: the facts of the registers written, one by one.
* `addi_step`: the most frequent assignment, `add.s32 r, base, constant` on a base register
  with a fact.
* `regVal_le`: every closed form of the table but the loop counter's is at most 10,000,000
  (the bound that the 32-bit additions need).
* The forms of the successor function at the sites of the phase, and what a successor that is
  a state says about the event and the next state (`mxNext_some`, `rowNext_some`, …). The
  equations `next L g ⟨site, w, p, x⟩ e = <form>` are the generated `Thread.next_<site>`; the
  forms here are the same `match` expressions, stated once with the site's part as a
  parameter, so that one inversion lemma serves a family of sites. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {g t : Nat}

/-! ### Register facts across a rewriting -/

/-- A register that the list `l` does not name is not rewritten. -/
theorem setW_of_not_mem {l : List (Nat × BitVec 64)} {w : Nat → BitVec 64} {r : Nat}
    (h : (l.map Prod.fst).contains r = false) : setW l w r = w r := by
  have hl : l.lookup r = none := by
    rw [List.lookup_eq_none_iff]
    intro a ha
    have hm : a.1 ∈ l.map Prod.fst := List.mem_map.mpr ⟨a, ha, rfl⟩
    have hne : r ≠ a.1 := by
      rintro rfl
      have hc : (l.map Prod.fst).contains a.1 = true := List.contains_iff_mem.mpr hm
      rw [h] at hc
      cases hc
    simpa using hne
  simp [setW, hl]

theorem Regs.nil {val : Nat → Nat} {w : Nat → BitVec 64} : Regs [] val w :=
  fun _ h => absurd h List.not_mem_nil

theorem Regs.cons {val : Nat → Nat} {w : Nat → BitVec 64} {r : Nat} {keys : List Nat}
    (h : w r = W (val r)) (hk : Regs keys val w) : Regs (r :: keys) val w := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h
  · exact hk q hq

theorem Regs.one {val : Nat → Nat} {w : Nat → BitVec 64} {r : Nat} (h : w r = W (val r)) :
    Regs [r] val w := Regs.cons h Regs.nil

theorem Regs.append {val : Nat → Nat} {w : Nat → BitVec 64} {a b : List Nat}
    (ha : Regs a val w) (hb : Regs b val w) : Regs (a ++ b) val w := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact ha q h
  · exact hb q h

/-- **The facts of the registers `keys` survive a rewriting of other registers.** -/
theorem Regs.frame {keys : List Nat} {val : Nat → Nat} {w : Nat → BitVec 64}
    (h : Regs keys val w) {l : List (Nat × BitVec 64)} {lk : List Nat}
    (hlk : l.map Prod.fst = lk) (hd : keys.all (fun r => !lk.contains r) = true) :
    Regs keys val (setW l w) := by
  intro r hr
  have h1 := List.all_eq_true.mp hd r hr
  rw [setW_of_not_mem (by rw [hlk]; simpa using h1)]
  exact h r hr

/-- A prefix of a list is a shorter prefix followed by the rest. -/
theorem take_split {α : Type} (l : List α) {k k' : Nat} (h : k ≤ k') :
    l.take k' = l.take k ++ (l.take k').drop k := by
  have h1 : (l.take k').take k = l.take k := by rw [List.take_take, Nat.min_eq_left h]
  rw [← h1, List.take_append_drop]

/-- **A step inside a tile that rewrites the registers `l`**: the old facts are kept (the
registers assigned so far are not among the ones written: `hd`) and the registers that become
known hold their closed forms (`hnew`). The step starts after the first poll (`hn`) and ends
before the last position (`hn'`). -/
theorem Tile.step {n n' : Nat} {w : Nat → BitVec 64} {p : Nat → Bool} {x x' : Nat → Value}
    (h : Tile P L g t n w p x) {l : List (Nat × BitVec 64)} {lk : List Nat}
    (hlk : l.map Prod.fst = lk) (hn : 1 ≤ n) (hn' : n' < 267) (hc : cntOf n ≤ cntOf n')
    (hd : (regKeys.take (cntOf n)).all (fun r => !lk.contains r) = true)
    (hnew : Regs ((regKeys.take (cntOf n')).drop (cntOf n)) (regVal P g t) (setW l w)) :
    Tile P L g t n' (setW l w) p x' where
  compute := h.compute
  lt := h.lt
  pos := by omega
  regs := by
    rw [take_split regKeys hc]
    exact (h.regs.frame hlk hd).append hnew
  p71 := h.p71
  p73 := h.p73
  p72 := fun _ => h.p72 hn
  rem := fun h267 => by omega

/-- **A step inside a tile that rewrites no register.** -/
theorem Tile.same {n n' : Nat} {w : Nat → BitVec 64} {p : Nat → Bool} {x x' : Nat → Value}
    (h : Tile P L g t n w p x) (hn : 1 ≤ n) (hn' : n' < 267) (hc : cntOf n' = cntOf n) :
    Tile P L g t n' w p x' where
  compute := h.compute
  lt := h.lt
  pos := by omega
  regs := by rw [hc]; exact h.regs
  p71 := h.p71
  p73 := h.p73
  p72 := fun _ => h.p72 hn
  rem := fun h267 => by omega

/-! ### Closed forms -/

/-- **Every closed form of the table, but the loop counter's, is at most 10,000,000.** -/
theorem regVal_le (hpre : Pre P L mem0) (hc : tid g < 128) {r : Nat} (hr : r ∈ regKeys)
    (h6 : r ≠ 2106) : regVal P g t r ≤ 10000000 := by
  have hs := shared_lt hpre
  have h1 := laneOff_le g
  have h2 := warpOff_le hc
  have h3 := accOff_le hc
  have h4 := krOff_le g
  have h5 := gtOff_le g
  have h7 := gateOff_le P g
  have h8 := pairOff_le g
  have h9 : tid g / 32 ≤ 3 := by omega
  simp only [regKeys, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl h6
    | (show (if lane g = 0 then 1 else 0) ≤ 10000000; split <;> omega)
    | (simp only [regVal, regTab, List.lookup, Nat.reduceBEq, Option.getD_some]; omega)

/-- **`add.s32 r, base, c`** on a base register that holds the word of a small number. -/
theorem addi_step {w : Nat → BitVec 64} {R a c : Nat} (hR : w R = W a) (ha : a ≤ 10000000)
    (hc : c ≤ 10000000) : addi (w R) (c : Int) = W (a + c) := by
  rw [hR]
  exact addi_W (by omega) (by omega)

/-! ### The forms of the successor function -/

variable {e : Event} {d' : D}

/-- The successor after a warp matrix event that returns `n` 32-bit registers: `f vs` for the
values `vs` received (dead on anything else). -/
@[expose]
def mxNext (n : Nat) (e : Event) (f : List Value → Option (Option D)) : Option (Option D) :=
  match e.kind with
  | .matrix _ _ recv =>
    match matrixVals 32 n recv with
    | .ok vs => f vs
    | .error _ => none
  | _ => none

theorem mxNext_some {n : Nat} {f : List Value → Option (Option D)}
    (h : mxNext n e f = some (some d')) :
    ∃ op own recv vs, e.kind = .matrix op own recv ∧ f vs = some (some d') := by
  unfold mxNext at h
  split at h
  · rename_i op own recv hk
    split at h
    · rename_i vs hv
      exact ⟨op, own, recv, vs, hk, h⟩
    · cases h
  · cases h

/-- The successor after the row read of an `ldmatrix` or after a scalar load: `f bs` for the
bytes read. -/
@[expose]
def rdNext (e : Event) (f : List (Option Byte) → Option (Option D)) : Option (Option D) :=
  match e.kind with
  | .rd _ bs => f bs
  | _ => none

theorem rdNext_some {f : List (Option Byte) → Option (Option D)}
    (h : rdNext e f = some (some d')) : ∃ a bs, e.kind = .rd a bs ∧ f bs = some (some d') := by
  unfold rdNext at h
  split at h
  · rename_i a bs hk
    exact ⟨a, bs, hk, h⟩
  · cases h

/-- The successor after the matrix event of an `stmatrix`: `f recv` for the bytes received. -/
@[expose]
def stNext (e : Event) (f : List (Option Byte) → Option (Option D)) : Option (Option D) :=
  match e.kind with
  | .matrix _ _ recv => f recv
  | _ => none

theorem stNext_some {f : List (Option Byte) → Option (Option D)}
    (h : stNext e f = some (some d')) :
    ∃ op own recv, e.kind = .matrix op own recv ∧ f recv = some (some d') := by
  unfold stNext at h
  split at h
  · rename_i op own recv hk
    exact ⟨op, own, recv, hk, h⟩
  · cases h

/-- The successor after the row write of an `stmatrix`. -/
@[expose]
def wrNext (e : Event) (o : Option (Option D)) : Option (Option D) :=
  match e.kind with
  | .wr _ _ => o
  | _ => none

theorem wrNext_some {o : Option (Option D)} (h : wrNext e o = some (some d')) :
    ∃ a bs, e.kind = .wr a bs ∧ o = some (some d') := by
  unfold wrNext at h
  split at h
  · rename_i a bs hk
    exact ⟨a, bs, hk, h⟩
  · cases h

/-- A successor across a data run that is a state is the state behind the run. -/
theorem across_some {C : Prop} {d : D} (h : across C d = some (some d')) : d' = d := by
  unfold across at h
  split at h
  · exact (Option.some.inj (Option.some.inj h)).symm
  · cases h

/-- The state after the row read of an `ldmatrix`, when it is a state. -/
theorem ldRow_some {d : D} {bs : List (Option Byte)} {s : List (Option Byte) → Site}
    (h : ldRow d bs s = some (some d')) : d' = ⟨s bs, d.w, d.p, d.x⟩ := by
  unfold ldRow at h
  split at h
  · exact (Option.some.inj (Option.some.inj h)).symm
  · cases h

/-- The state after the matrix event of an `stmatrix`, when it is a state. -/
theorem stRecv_some {d : D} {recv : List (Option Byte)} {s : List (Option Byte) → Site}
    (h : stRecv d recv s = some (some d')) : d' = ⟨s recv, d.w, d.p, d.x⟩ := by
  unfold stRecv at h
  split at h
  · exact (Option.some.inj (Option.some.inj h)).symm
  · cases h

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute

end
end

open PTX.V5 (okPoll arrivesOn arrivals)
open PTX.V5.Core (b32 readBits_b32 toNat_ofNat_lt)
open PTX.V5.Domain (mbarClusterLoc_ptr)
open PTX.V5.Step (rowVals_bytes matrixRowLoc_b32)

section

public section

/-! # The control steps of the Compute phase

The steps of the phase's invariant that are not a straight step inside a tile, each as a
statement about the transition function of the thread machine:

* `tl_entry`: from the entry (`bar_5`) a compute thread reaches the first poll of tile 0, or,
  when its sequence has no token, the exit (`bar_7`);
* `tl_pollE`: a successful poll of the "empty" output mbarrier (instruction 2144) leads to the
  second poll and assigns the thread-dependent registers of the tile;
* `tl_pollF`: a successful poll of the "full" input mbarrier (2186) leads to the first matrix
  instruction;
* `tl_fence`: the proxy fence (2914) leads to the first arrival;
* `tl_arriveF`: the arrival on the "full" output mbarrier (2920) leads to the second arrival
  through `mapa`, which returns the address it is given (`mapaPeer_own`), so the transition is a
  state and not the end of the thread;
* `tl_arriveE`: the arrival on the "empty" input mbarrier (2928) leads to the first poll of the
  next tile or, after the last tile, to the exit.

In every case the successor is not one of the five breakpoint sites of the phase (2138, 2148,
2916, 2922, 2930): the flags that guard them hold by the invariant. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxRecDepth 8000

variable {P : Params} {L : Launch} {mem0 : Mem0} {g t : Nat}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}

/-- A compute thread is outside the load warp, as instructions 1403 and 1404 test it. -/
theorem notLoadWarp (hc : tid g < 128) : scmpi .ne .b (andi (W (tid g)) 224) 128 = true := by
  rw [tid_and224]
  exact decide_eq_true (fun h => by have := (warp_eq4_iff g).mp h; omega)

theorem lt128 (hc : tid g < 128) : scmpi .lt .u (W (tid g)) 128 = true := by
  rw [tid_lt128]; exact decide_eq_true hc

theorem lt160 (hc : tid g < 128) : scmpi .lt .u (W (tid g)) 160 = true := by
  rw [tid_lt160]; exact decide_eq_true (by omega)

theorem gt127 (hc : tid g < 128) : scmpi .gt .u (W (tid g)) 127 = false := by
  rw [Ref.compare_u_word_imm .gt (by omega) (by decide) (by decide)]
  exact decide_eq_false (show ¬ 127 < tid g by omega)

/-- `setp.lt.s32 %p69, %r8, 1`: the sequence has no token. -/
theorem lenLt1 (hpre : Pre P L mem0) (g : Nat) :
    scmpi .lt .s (W (P.length (seqOf P g))) 1 = decide (P.length (seqOf P g) = 0) := by
  have h1 := first_le hpre g
  have h2 := Startup.total_lt hpre
  rw [Ref.compare_s_word_imm .lt (by decide) (by decide), scmp_lt_W (by omega) (by decide)]
  exact decide_eq_decide.mpr (by simp only [Int.reduceToNat]; omega)

set_option hygiene false in
/-- A register after the transition of `bar_5`, for a compute thread whose sequence has a
token (the facts and decided conditions are the caller's hypotheses). -/
macro "entry_reg" : tactic => `(tactic| (
  (try file_simp [after_bar_5, tail_2117, htid, hlen, htiles, hfirst, hel, c1, c2, c3, c4, e1,
    e2, e3, e4, e5, e6, Arith32.sel, cmpLit, ↓reduceIte, Bool.true_or, Bool.false_eq_true]) <;>
  (try word_norm) <;>
  first
    | (congr 1; omega)
    | rfl))

/-- **From the entry**: the transition of `bar_5` leads a compute thread whose sequence has no
token to the exit, and any other compute thread to the first poll of tile 0. -/
theorem tl_entry (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : Entry P g ⟨.bar 5, w, p, x⟩) :
    (tilesOf P g = 0 ∧ Exit P g (after_bar_5 L g ⟨.bar 5, w, p, x⟩)) ∨
    (0 < tilesOf P g ∧ (after_bar_5 L g ⟨.bar 5, w, p, x⟩).site = .mbarWait 7 ∧
      Tile P L g 0 0 (after_bar_5 L g ⟨.bar 5, w, p, x⟩).w (after_bar_5 L g ⟨.bar 5, w, p, x⟩).p
        (after_bar_5 L g ⟨.bar 5, w, p, x⟩).x) := by
  obtain ⟨-, hc, htid, h83, h84, h85, hlen, htiles, hfirst, hel⟩ := h
  dsimp only at htid h83 h84 h85 hlen htiles hfirst hel
  have hs := shared_lt hpre
  have e1 := tidWord (g := g) hpre
  have c1 := notLoadWarp hc
  have c2 := lt128 hc
  have c3 := lt160 hc
  have c4 := lenLt1 hpre g
  by_cases h0 : P.length (seqOf P g) = 0
  · left
    have hT : tilesOf P g = 0 := by simp only [tilesOf, tiles, h0]
    rw [decide_eq_true h0] at c4
    refine ⟨hT, ?_, hc, ?_, ?_, ?_⟩ <;>
      file_simp [after_bar_5, htid, hlen, c1, c2, c3, c4, e1, Arith32.sel, cmpLit, ↓reduceIte,
        Bool.true_or, Bool.false_eq_true, gt127 hc, hel]
  · right
    have hT : 0 < tilesOf P g := (tiles_pos_iff P g).mpr (by omega)
    have hTlt := tiles_lt hpre g
    rw [decide_eq_false h0] at c4
    have e2 := gate_word hpre hg (P := P)
    have e3 := gateOff_word (P := P) hc
    have e4 := counter_word hT hTlt
    have e5 := sharedWord hpre
    have e6 : shl (i32 0) 3 = W 0 := by decide
    have hsite : (after_bar_5 L g ⟨.bar 5, w, p, x⟩).site = .mbarWait 7 := by
      file_simp [after_bar_5, tail_2117, htid, hlen, c1, c2, c3, c4, e1, Arith32.sel, cmpLit,
        ↓reduceIte, Bool.true_or, Bool.false_eq_true]
    refine ⟨hT, hsite, hc, hT, by decide, ?_, ?_, ?_, fun h => by omega, fun h => by omega⟩
    · have hk : regKeys.take (cntOf 0) = [2106, 2107, 2108, 2109, 2110, 1947, 486, 1151, 1152] :=
        rfl
      rw [hk]
      have f1 : (after_bar_5 L g ⟨.bar 5, w, p, x⟩).w 2106 =
          W (4294967296 - (tilesOf P g - 0)) := by entry_reg
      have f2 : (after_bar_5 L g ⟨.bar 5, w, p, x⟩).w 2107 = W 0 := by entry_reg
      have f3 : (after_bar_5 L g ⟨.bar 5, w, p, x⟩).w 2108 = W 0 := by entry_reg
      have f4 : (after_bar_5 L g ⟨.bar 5, w, p, x⟩).w 2109 = W 1 := by entry_reg
      have f5 : (after_bar_5 L g ⟨.bar 5, w, p, x⟩).w 2110 = W 0 := by entry_reg
      have f6 : (after_bar_5 L g ⟨.bar 5, w, p, x⟩).w 1947 = W (gateOff P g) := by entry_reg
      have f7 : (after_bar_5 L g ⟨.bar 5, w, p, x⟩).w 486 = W (if lane g = 0 then 1 else 0) := by
        entry_reg
      have f8 : (after_bar_5 L g ⟨.bar 5, w, p, x⟩).w 1151 =
          W (P.sharedBase + 8 * (0 % 2) + 98368) := by
        have e7 : P.sharedBase + 8 * (0 % 2) + 98368 = P.sharedBase + 98368 := by omega
        rw [e7]
        entry_reg
      have f9 : (after_bar_5 L g ⟨.bar 5, w, p, x⟩).w 1152 = W 10000000 := by entry_reg
      exact Regs.cons f1 (Regs.cons f2 (Regs.cons f3 (Regs.cons f4 (Regs.cons f5 (Regs.cons f6
        (Regs.cons f7 (Regs.cons f8 (Regs.one f9))))))))
    · file_simp [after_bar_5, tail_2117, htid, hlen, c1, c2, c3, c4, e1, Arith32.sel, cmpLit,
        ↓reduceIte, Bool.true_or, Bool.false_eq_true, h83, Bool.not_false]
    · file_simp [after_bar_5, tail_2117, htid, hlen, c1, c2, c3, c4, e1, Arith32.sel, cmpLit,
        ↓reduceIte, Bool.true_or, Bool.false_eq_true, h84, h85, Bool.or_self, Bool.not_false]

/-! ### The two polls -/

/-- A failed poll leaves the state where it is. -/
theorem pollE_fail {s : Site} :
    after_mbarWait_7 L g ⟨s, w, p, x⟩ false = ⟨.mbarWait 7, w, p, x⟩ := rfl

theorem pollF_fail {s : Site} :
    after_mbarWait_8 L g ⟨s, w, p, x⟩ false = ⟨.mbarWait 8, w, p, x⟩ := rfl

/-- **The first poll succeeds** (instruction 2144): the code up to the second poll
(instructions 2149 to 2185) assigns the thread's own registers of the tile; the breakpoint at
2148 is not reached because `%p71` holds. -/
theorem tl_pollE (hpre : Pre P L mem0) {s : Site} (h : Tile P L g t 0 w p x) :
    (after_mbarWait_7 L g ⟨s, w, p, x⟩ true).site = .mbarWait 8 ∧
      Tile P L g t 1 (after_mbarWait_7 L g ⟨s, w, p, x⟩ true).w
        (after_mbarWait_7 L g ⟨s, w, p, x⟩ true).p (after_mbarWait_7 L g ⟨s, w, p, x⟩ true).x := by
  have hc := h.compute
  have hs := shared_lt hpre
  have h71 := h.p71
  have h73 := h.p73
  have h2108 : w 2108 = W (t % 3) := h.regs 2108 (by decide)
  have e1 := tidWord (g := g) hpre
  have e5 := sharedWord hpre
  have b1 := accOff_le hc
  have b2 : t % 3 < 3 := Nat.mod_lt _ (by decide)
  refine ⟨by file_simp [after_mbarWait_7, h71, ↓reduceIte], hc, h.lt, by decide, ?_, ?_, ?_, ?_,
    fun h => by omega⟩
  · rw [take_split regKeys (show cntOf 0 ≤ cntOf 1 by decide)]
    refine Regs.append ?_ ?_
    · intro r hr
      rw [← h.regs r hr]
      have hk : regKeys.take (cntOf 0) = [2106, 2107, 2108, 2109, 2110, 1947, 486, 1151, 1152] :=
        rfl
      rw [hk] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        file_simp [after_mbarWait_7, h71, ↓reduceIte]
    · have hk : (regKeys.take (cntOf 1)).drop (cntOf 0) = [1923, 1924, 1932, 1935, 1938, 1160,
          1916, 1887, 1857, 1827, 1797, 1767, 1737, 1467, 1416, 1365, 1314, 1263, 1212, 1177,
          1161, 1939, 1940, 1156, 1157] := rfl
      rw [hk]
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        rv_simp
        file_simp [after_mbarWait_7, h71, ↓reduceIte, e1, e5, h2108, tid_warp hc, tid_bit3 hc,
          tid_pair hc, tid_acc hc, shl3_3]
      all_goals (try word_norm)
      all_goals try (congr 1; omega)
  · file_simp [after_mbarWait_7, h71, ↓reduceIte]
  · file_simp [after_mbarWait_7, h71, ↓reduceIte, h73]
  · intro _
    file_simp [after_mbarWait_7, h71, ↓reduceIte, e1, lt128 hc]

/-- **The second poll succeeds** (instruction 2186): the code up to the first `ldmatrix`
(instructions 2189 to 2193) assigns the base of the input stage and the lane's row. -/
theorem tl_pollF (hpre : Pre P L mem0) {s : Site} (h : Tile P L g t 1 w p x) :
    (after_mbarWait_8 L g ⟨s, w, p, x⟩ true).site = .matrixLoad 0 ∧
      Tile P L g t 2 (after_mbarWait_8 L g ⟨s, w, p, x⟩ true).w
        (after_mbarWait_8 L g ⟨s, w, p, x⟩ true).p (after_mbarWait_8 L g ⟨s, w, p, x⟩ true).x := by
  have hc := h.compute
  have hs := shared_lt hpre
  have h2108 : w 2108 = W (t % 3) := h.regs 2108 (by decide)
  have h1940 : w 1940 = W (P.sharedBase + 8 * (t % 3)) := h.regs 1940 (by decide)
  have h1923 : w 1923 = W (tid g) := h.regs 1923 (by decide)
  have b1 := laneOff_le g
  have b2 : t % 3 < 3 := Nat.mod_lt _ (by decide)
  have e1 : mad32 (w 2108) (i32 18040) (w 1940) = W (P.sharedBase + 18048 * (t % 3)) := by
    rw [h2108, h1940]
    exact mad18040 hs t
  have e2 : andi (shl (w 1923) 4) 496 = W (laneOff g) := by rw [h1923]; exact tid_lane hc
  have e3 : add32 (mad32 (w 2108) (i32 18040) (w 1940)) (andi (shl (w 1923) 4) 496) =
      W (P.sharedBase + 18048 * (t % 3) + laneOff g) := by
    rw [e1, e2]
    exact add32_W (by omega)
  have e4 : addi (add32 (mad32 (w 2108) (i32 18040) (w 1940)) (andi (shl (w 1923) 4) 496)) 36992 =
      W (P.sharedBase + 18048 * (t % 3) + laneOff g + 36992) := by
    rw [e3]
    word_norm
  exact ⟨rfl, h.step (l := [(1941, _), (1943, _), (1944, _), (1158, _)])
    (lk := [1941, 1943, 1944, 1158]) rfl (by decide) (by decide) (by decide) (by decide)
    (Regs.cons e1 (Regs.cons e2 (Regs.cons e3 (Regs.one e4))))⟩

/-! ### The end of a tile -/

/-- **The proxy fence** (instruction 2914): the breakpoint at 2916 is not reached because
`%p72` holds, and the code up to the first arrival computes the address of the "full" mbarrier
of the tile's output stage. -/
theorem tl_fence (hpre : Pre P L mem0) {s : Site} (h : Tile P L g t 265 w p x) :
    (after_fenceProxy_2 L g ⟨s, w, p, x⟩).site = .mbarArrive 4 ∧
      Tile P L g t 266 (after_fenceProxy_2 L g ⟨s, w, p, x⟩).w
        (after_fenceProxy_2 L g ⟨s, w, p, x⟩).p (after_fenceProxy_2 L g ⟨s, w, p, x⟩).x := by
  have hs := shared_lt hpre
  have h72 := h.p72 (by decide)
  have h2005 : w 2005 = W (8 * (t % 2)) := h.regs 2005 (by decide)
  have b2 : t % 2 < 2 := Nat.mod_lt _ (by decide)
  have e5 := sharedWord hpre
  have e1 : addi (add32 (sreg L.sharedBase) (w 2005)) 98352 =
      W (P.sharedBase + 8 * (t % 2) + 98352) := by
    rw [e5, h2005]
    word_norm
  have ha : after_fenceProxy_2 L g ⟨s, w, p, x⟩ = ⟨.mbarArrive 4,
      setW [(2031, addi (add32 (sreg L.sharedBase) (w 2005)) 98352)] w, p, x⟩ := by
    simp only [after_fenceProxy_2, h72, ↓reduceIte]
  rw [ha]
  exact ⟨rfl, h.step (lk := [2031]) rfl (by decide) (by decide) (by decide) (by decide)
    (Regs.one e1)⟩

/-- **The arrival on the "full" output mbarrier** (instruction 2920): the breakpoint at 2922
is not reached because `%p71` holds; `mapa` (2927) returns the address of the "empty" mbarrier
of the tile's input stage, so the successor is the state at the second arrival. -/
theorem tl_arriveF (hpre : Pre P L mem0) (hg : g < L.threads) {s : Site}
    (h : Tile P L g t 266 w p x) :
    ∃ d', after_mbarArrive_4 L g ⟨s, w, p, x⟩ = some (some d') ∧ d'.site = .mbarArrive 5 ∧
      Tile P L g t 267 d'.w d'.p d'.x := by
  have hs := shared_lt hpre
  have h71 := h.p71
  have h1939 : w 1939 = W (8 * (t % 3)) := h.regs 1939 (by decide)
  have b2 : t % 3 < 3 := Nat.mod_lt _ (by decide)
  have e5 := sharedWord hpre
  have e1 : addi (add32 (sreg L.sharedBase) (w 1939)) 98328 =
      W (P.sharedBase + 8 * (t % 3) + 98328) := by
    rw [e5, h1939]
    word_norm
  have e2 : (i32 0 : BitVec 64) = W 0 := rfl
  have hm := mapaPeer_own hpre hg (a := P.sharedBase + 8 * (t % 3) + 98328) (by omega)
  refine ⟨⟨.mbarArrive 5, setW [(2034, addi (add32 (sreg L.sharedBase) (w 1939)) 98328),
    (2035, i32 0)] w, p, valueEx x [(3434, remPtr P L g t)]⟩, ?_, rfl, ?_⟩
  · simp only [after_mbarArrive_4, h71, ↓reduceIte, tail_2927, mapaThen, setW_apply, lookupLit,
      Option.getD_some, e1, e2, hm, remPtr]
  · refine ⟨h.compute, h.lt, by decide, ?_, h.p71, h.p73, fun _ => h.p72 (by decide), fun _ => rfl⟩
    rw [take_split regKeys (show cntOf 266 ≤ cntOf 267 by decide)]
    exact (h.regs.frame (lk := [2034, 2035]) rfl (by decide)).append
      (Regs.cons e1 (Regs.one e2))

/-- **The arrival on the "empty" input mbarrier** (instruction 2928): the breakpoint at 2930 is
not reached because `%p73` holds; the code after it advances the two stages, flips a parity
when its stage wraps, and counts the loop counter up. After the last tile the counter is zero
and the thread goes to the exit; otherwise it goes to the first poll of the next tile (the
breakpoint at 2138 is not reached: the thread index is below 128). -/
theorem tl_arriveE (hpre : Pre P L mem0) {s : Site} (h : Tile P L g t 267 w p x) :
    (t + 1 = tilesOf P g ∧ Exit P g (after_mbarArrive_5 L g ⟨s, w, p, x⟩)) ∨
    (t + 1 < tilesOf P g ∧ (after_mbarArrive_5 L g ⟨s, w, p, x⟩).site = .mbarWait 7 ∧
      Tile P L g (t + 1) 0 (after_mbarArrive_5 L g ⟨s, w, p, x⟩).w
        (after_mbarArrive_5 L g ⟨s, w, p, x⟩).p (after_mbarArrive_5 L g ⟨s, w, p, x⟩).x) := by
  have hc := h.compute
  have hs := shared_lt hpre
  have hT := tiles_lt hpre g (P := P)
  have hlt := h.lt
  have h71 := h.p71
  have h73 := h.p73
  have h2106 : w 2106 = W (4294967296 - (tilesOf P g - t)) := h.regs 2106 (by decide)
  have h2107 : w 2107 = W (t / 3 % 2) := h.regs 2107 (by decide)
  have h2108 : w 2108 = W (t % 3) := h.regs 2108 (by decide)
  have h2109 : w 2109 = W ((t / 2 + 1) % 2) := h.regs 2109 (by decide)
  have h2110 : w 2110 = W (t % 2) := h.regs 2110 (by decide)
  have h1947 : w 1947 = W (gateOff P g) := h.regs 1947 (by decide)
  have h486 : w 486 = W (if lane g = 0 then 1 else 0) := h.regs 486 (by decide)
  have e1 := tidWord (g := g) hpre
  have e5 := sharedWord hpre
  have c2 := lt128 hc
  have c3 := gt127 hc
  have b2 : (t + 1) % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases hlast : t + 1 = tilesOf P g
  · left
    have e6 := counter_last hlast
    have c6 : scmpi .eq .b (W 0) 0 = true := by decide
    refine ⟨hlast, ?_, hc, ?_, ?_, ?_⟩ <;>
      file_simp [after_mbarArrive_5, h73, ↓reduceIte, h2106, e6, c6, e1, c3, h486]
  · right
    have hnext : t + 1 < tilesOf P g := by omega
    have e6 := counter_next hnext hT
    have c6 := counter_ne hnext hT
    have e7 : (i32 10000000 : BitVec 64) = W 10000000 := rfl
    have hsite : (after_mbarArrive_5 L g ⟨s, w, p, x⟩).site = .mbarWait 7 := by
      file_simp [after_mbarArrive_5, h73, ↓reduceIte, h2106, e6, c6, e1, c2, Bool.false_eq_true]
    refine ⟨hnext, hsite, hc, hnext, by decide, ?_, ?_, ?_, fun h => by omega, fun h => by omega⟩
    · have hk : regKeys.take (cntOf 0) = [2106, 2107, 2108, 2109, 2110, 1947, 486, 1151, 1152] :=
        rfl
      rw [hk]
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        rv_simp
        file_simp [after_mbarArrive_5, h73, ↓reduceIte, h2106, h2107, h2108, h2109, h2110,
          h1947, h486, e6, c6, e1, c2, e5, e7, Bool.false_eq_true, stage3_next, par3_next,
          stage2_next, par2_next, shl3_2]
      all_goals (try word_norm)
      all_goals try (congr 1; omega)
    · file_simp [after_mbarArrive_5, h73, ↓reduceIte, h2106, e6, c6, e1, c2, Bool.false_eq_true,
        h71]
    · file_simp [after_mbarArrive_5, h73, ↓reduceIte, h2106, e6, c6, e1, c2, Bool.false_eq_true]

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute

end
end

open PTX.V5 (okPoll arrivesOn arrivals)
open PTX.V5.Core (b32 readBits_b32 toNat_ofNat_lt)
open PTX.V5.Domain (mbarClusterLoc_ptr)
open PTX.V5.Step (rowVals_bytes matrixRowLoc_b32)

section

public section

/-! # The steps inside a tile (positions 2 to 263)

For each transition function `after_<site>` of the thread machine between the second poll and
the named barrier: the facts of the next position (`Tile P L g t (n + 1)`) hold of the state
it returns when the facts of the position (`Tile P L g t n`) hold of its argument. A transition
that assigns no control register keeps the facts (`Tile.same`); one that assigns
`add.s32 r, base, constant` adds the closed form of `r` (`Tile.step` with `addi_step`); the
seven others (`mov` of a constant, the bases of `v`, of the output stage and of `k_restored`,
the addresses of the gate logits and of the decay factors) use the lemmas of `Arith.lean`.
The first events of `ldmatrix` and `stmatrix` have no transition function: the machine keeps
the register file and moves to the second event's site. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {g t : Nat}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}

theorem tl_matrixLoadMx_0 (hpre : Pre P L mem0) {s : Site} {vs : List Value}
    (h : Tile P L g t 3 w p x) :
    Tile P L g t 4 (after_matrixLoadMx_0 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_0 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_0 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.step (l := [(1159, addi (w 1944) 41088)]) (lk := [1159]) rfl (by decide) (by decide)
    (by decide) (by decide) (Regs.one (addi_step (h.regs 1944 (by decide))
      (regVal_le hpre h.compute (r := 1944) (t := t) (by decide) (by decide)) (by decide)))

theorem tl_matrixLoadMx_1 {s : Site} {vs : List Value}
    (h : Tile P L g t 5 w p x) :
    Tile P L g t 6 (after_matrixLoadMx_1 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_1 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_1 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixLoadMx_2 {s : Site} {vs : List Value}
    (h : Tile P L g t 7 w p x) :
    Tile P L g t 8 (after_matrixLoadMx_2 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_2 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_2 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixLoadMx_3 {s : Site} {vs : List Value}
    (h : Tile P L g t 9 w p x) :
    Tile P L g t 10 (after_matrixLoadMx_3 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_3 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_3 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.step (l := [(1168, i32 0)]) (lk := [1168]) rfl (by decide) (by decide) (by decide)
    (by decide) (Regs.one (rfl : (i32 0 : BitVec 64) = W 0))

theorem tl_warpMma_0 {s : Site} {vs : List Value}
    (h : Tile P L g t 10 w p x) :
    Tile P L g t 11 (after_warpMma_0 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_0 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_0 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_1 {s : Site} {vs : List Value}
    (h : Tile P L g t 11 w p x) :
    Tile P L g t 12 (after_warpMma_1 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_1 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_1 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_2 {s : Site} {vs : List Value}
    (h : Tile P L g t 12 w p x) :
    Tile P L g t 13 (after_warpMma_2 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_2 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_2 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_3 (hpre : Pre P L mem0) {s : Site} {vs : List Value}
    (h : Tile P L g t 13 w p x) :
    Tile P L g t 14 (after_warpMma_3 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_3 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_3 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.step (l := [(1175, addi (w 1944) 37504)]) (lk := [1175]) rfl (by decide) (by decide)
    (by decide) (by decide) (Regs.one (addi_step (h.regs 1944 (by decide))
      (regVal_le hpre h.compute (r := 1944) (t := t) (by decide) (by decide)) (by decide)))

theorem tl_matrixLoadMx_4 (hpre : Pre P L mem0) {s : Site} {vs : List Value}
    (h : Tile P L g t 15 w p x) :
    Tile P L g t 16 (after_matrixLoadMx_4 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_4 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_4 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.step (l := [(1176, addi (w 1944) 41600)]) (lk := [1176]) rfl (by decide) (by decide)
    (by decide) (by decide) (Regs.one (addi_step (h.regs 1944 (by decide))
      (regVal_le hpre h.compute (r := 1944) (t := t) (by decide) (by decide)) (by decide)))

theorem tl_matrixLoadMx_5 {s : Site} {vs : List Value}
    (h : Tile P L g t 17 w p x) :
    Tile P L g t 18 (after_matrixLoadMx_5 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_5 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_5 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixLoadMx_6 {s : Site} {vs : List Value}
    (h : Tile P L g t 19 w p x) :
    Tile P L g t 20 (after_matrixLoadMx_6 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_6 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_6 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_4 {s : Site} {vs : List Value}
    (h : Tile P L g t 20 w p x) :
    Tile P L g t 21 (after_warpMma_4 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_4 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_4 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_5 {s : Site} {vs : List Value}
    (h : Tile P L g t 21 w p x) :
    Tile P L g t 22 (after_warpMma_5 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_5 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_5 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_6 {s : Site} {vs : List Value}
    (h : Tile P L g t 22 w p x) :
    Tile P L g t 23 (after_warpMma_6 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_6 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_6 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_7 {s : Site} {vs : List Value}
    (h : Tile P L g t 23 w p x) :
    Tile P L g t 24 (after_warpMma_7 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_7 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_7 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixLoadMx_7 {s : Site} {vs : List Value}
    (h : Tile P L g t 25 w p x) :
    Tile P L g t 26 (after_matrixLoadMx_7 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_7 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_7 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_8 {s : Site} {vs : List Value}
    (h : Tile P L g t 26 w p x) :
    Tile P L g t 27 (after_warpMma_8 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_8 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_8 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_9 {s : Site} {vs : List Value}
    (h : Tile P L g t 27 w p x) :
    Tile P L g t 28 (after_warpMma_9 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_9 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_9 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_10 {s : Site} {vs : List Value}
    (h : Tile P L g t 28 w p x) :
    Tile P L g t 29 (after_warpMma_10 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_10 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_10 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_11 (hpre : Pre P L mem0) {s : Site} {vs : List Value}
    (h : Tile P L g t 29 w p x) :
    Tile P L g t 30 (after_warpMma_11 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_11 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_11 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.step (l := [(1210, addi (w 1944) 38016)]) (lk := [1210]) rfl (by decide) (by decide)
    (by decide) (by decide) (Regs.one (addi_step (h.regs 1944 (by decide))
      (regVal_le hpre h.compute (r := 1944) (t := t) (by decide) (by decide)) (by decide)))

theorem tl_matrixLoadMx_8 (hpre : Pre P L mem0) {s : Site} {vs : List Value}
    (h : Tile P L g t 31 w p x) :
    Tile P L g t 32 (after_matrixLoadMx_8 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_8 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_8 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.step (l := [(1211, addi (w 1944) 42112)]) (lk := [1211]) rfl (by decide) (by decide)
    (by decide) (by decide) (Regs.one (addi_step (h.regs 1944 (by decide))
      (regVal_le hpre h.compute (r := 1944) (t := t) (by decide) (by decide)) (by decide)))

theorem tl_matrixLoadMx_9 {s : Site} {vs : List Value}
    (h : Tile P L g t 33 w p x) :
    Tile P L g t 34 (after_matrixLoadMx_9 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_9 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_9 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixLoadMx_10 {s : Site} {vs : List Value}
    (h : Tile P L g t 35 w p x) :
    Tile P L g t 36 (after_matrixLoadMx_10 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_10 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_10 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_12 {s : Site} {vs : List Value}
    (h : Tile P L g t 36 w p x) :
    Tile P L g t 37 (after_warpMma_12 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_12 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_12 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_13 {s : Site} {vs : List Value}
    (h : Tile P L g t 37 w p x) :
    Tile P L g t 38 (after_warpMma_13 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_13 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_13 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_14 {s : Site} {vs : List Value}
    (h : Tile P L g t 38 w p x) :
    Tile P L g t 39 (after_warpMma_14 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_14 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_14 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_15 {s : Site} {vs : List Value}
    (h : Tile P L g t 39 w p x) :
    Tile P L g t 40 (after_warpMma_15 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_15 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_15 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixLoadMx_11 {s : Site} {vs : List Value}
    (h : Tile P L g t 41 w p x) :
    Tile P L g t 42 (after_matrixLoadMx_11 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_11 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_11 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_16 {s : Site} {vs : List Value}
    (h : Tile P L g t 42 w p x) :
    Tile P L g t 43 (after_warpMma_16 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_16 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_16 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_17 {s : Site} {vs : List Value}
    (h : Tile P L g t 43 w p x) :
    Tile P L g t 44 (after_warpMma_17 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_17 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_17 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_18 {s : Site} {vs : List Value}
    (h : Tile P L g t 44 w p x) :
    Tile P L g t 45 (after_warpMma_18 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_18 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_18 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_19 (hpre : Pre P L mem0) {s : Site} {vs : List Value}
    (h : Tile P L g t 45 w p x) :
    Tile P L g t 46 (after_warpMma_19 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_19 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_19 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.step (l := [(1261, addi (w 1944) 38528)]) (lk := [1261]) rfl (by decide) (by decide)
    (by decide) (by decide) (Regs.one (addi_step (h.regs 1944 (by decide))
      (regVal_le hpre h.compute (r := 1944) (t := t) (by decide) (by decide)) (by decide)))

theorem tl_matrixLoadMx_12 (hpre : Pre P L mem0) {s : Site} {vs : List Value}
    (h : Tile P L g t 47 w p x) :
    Tile P L g t 48 (after_matrixLoadMx_12 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_12 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_12 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.step (l := [(1262, addi (w 1944) 42624)]) (lk := [1262]) rfl (by decide) (by decide)
    (by decide) (by decide) (Regs.one (addi_step (h.regs 1944 (by decide))
      (regVal_le hpre h.compute (r := 1944) (t := t) (by decide) (by decide)) (by decide)))

theorem tl_matrixLoadMx_13 {s : Site} {vs : List Value}
    (h : Tile P L g t 49 w p x) :
    Tile P L g t 50 (after_matrixLoadMx_13 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_13 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_13 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixLoadMx_14 {s : Site} {vs : List Value}
    (h : Tile P L g t 51 w p x) :
    Tile P L g t 52 (after_matrixLoadMx_14 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_14 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_14 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_20 {s : Site} {vs : List Value}
    (h : Tile P L g t 52 w p x) :
    Tile P L g t 53 (after_warpMma_20 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_20 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_20 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_21 {s : Site} {vs : List Value}
    (h : Tile P L g t 53 w p x) :
    Tile P L g t 54 (after_warpMma_21 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_21 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_21 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_22 {s : Site} {vs : List Value}
    (h : Tile P L g t 54 w p x) :
    Tile P L g t 55 (after_warpMma_22 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_22 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_22 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_23 {s : Site} {vs : List Value}
    (h : Tile P L g t 55 w p x) :
    Tile P L g t 56 (after_warpMma_23 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_23 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_23 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixLoadMx_15 {s : Site} {vs : List Value}
    (h : Tile P L g t 57 w p x) :
    Tile P L g t 58 (after_matrixLoadMx_15 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_15 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_15 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_24 {s : Site} {vs : List Value}
    (h : Tile P L g t 58 w p x) :
    Tile P L g t 59 (after_warpMma_24 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_24 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_24 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_25 {s : Site} {vs : List Value}
    (h : Tile P L g t 59 w p x) :
    Tile P L g t 60 (after_warpMma_25 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_25 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_25 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_26 {s : Site} {vs : List Value}
    (h : Tile P L g t 60 w p x) :
    Tile P L g t 61 (after_warpMma_26 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_26 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_26 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_27 (hpre : Pre P L mem0) {s : Site} {vs : List Value}
    (h : Tile P L g t 61 w p x) :
    Tile P L g t 62 (after_warpMma_27 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_27 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_27 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.step (l := [(1312, addi (w 1944) 39040)]) (lk := [1312]) rfl (by decide) (by decide)
    (by decide) (by decide) (Regs.one (addi_step (h.regs 1944 (by decide))
      (regVal_le hpre h.compute (r := 1944) (t := t) (by decide) (by decide)) (by decide)))

theorem tl_matrixLoadMx_16 (hpre : Pre P L mem0) {s : Site} {vs : List Value}
    (h : Tile P L g t 63 w p x) :
    Tile P L g t 64 (after_matrixLoadMx_16 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_16 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_16 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.step (l := [(1313, addi (w 1944) 43136)]) (lk := [1313]) rfl (by decide) (by decide)
    (by decide) (by decide) (Regs.one (addi_step (h.regs 1944 (by decide))
      (regVal_le hpre h.compute (r := 1944) (t := t) (by decide) (by decide)) (by decide)))

theorem tl_matrixLoadMx_17 {s : Site} {vs : List Value}
    (h : Tile P L g t 65 w p x) :
    Tile P L g t 66 (after_matrixLoadMx_17 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_17 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_17 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixLoadMx_18 {s : Site} {vs : List Value}
    (h : Tile P L g t 67 w p x) :
    Tile P L g t 68 (after_matrixLoadMx_18 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_18 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_18 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_28 {s : Site} {vs : List Value}
    (h : Tile P L g t 68 w p x) :
    Tile P L g t 69 (after_warpMma_28 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_28 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_28 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_29 {s : Site} {vs : List Value}
    (h : Tile P L g t 69 w p x) :
    Tile P L g t 70 (after_warpMma_29 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_29 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_29 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_30 {s : Site} {vs : List Value}
    (h : Tile P L g t 70 w p x) :
    Tile P L g t 71 (after_warpMma_30 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_30 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_30 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_31 {s : Site} {vs : List Value}
    (h : Tile P L g t 71 w p x) :
    Tile P L g t 72 (after_warpMma_31 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_31 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_31 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixLoadMx_19 {s : Site} {vs : List Value}
    (h : Tile P L g t 73 w p x) :
    Tile P L g t 74 (after_matrixLoadMx_19 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_19 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_19 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_32 {s : Site} {vs : List Value}
    (h : Tile P L g t 74 w p x) :
    Tile P L g t 75 (after_warpMma_32 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_32 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_32 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_33 {s : Site} {vs : List Value}
    (h : Tile P L g t 75 w p x) :
    Tile P L g t 76 (after_warpMma_33 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_33 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_33 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_34 {s : Site} {vs : List Value}
    (h : Tile P L g t 76 w p x) :
    Tile P L g t 77 (after_warpMma_34 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_34 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_34 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_35 (hpre : Pre P L mem0) {s : Site} {vs : List Value}
    (h : Tile P L g t 77 w p x) :
    Tile P L g t 78 (after_warpMma_35 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_35 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_35 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.step (l := [(1363, addi (w 1944) 39552)]) (lk := [1363]) rfl (by decide) (by decide)
    (by decide) (by decide) (Regs.one (addi_step (h.regs 1944 (by decide))
      (regVal_le hpre h.compute (r := 1944) (t := t) (by decide) (by decide)) (by decide)))

theorem tl_matrixLoadMx_20 (hpre : Pre P L mem0) {s : Site} {vs : List Value}
    (h : Tile P L g t 79 w p x) :
    Tile P L g t 80 (after_matrixLoadMx_20 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_20 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_20 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.step (l := [(1364, addi (w 1944) 43648)]) (lk := [1364]) rfl (by decide) (by decide)
    (by decide) (by decide) (Regs.one (addi_step (h.regs 1944 (by decide))
      (regVal_le hpre h.compute (r := 1944) (t := t) (by decide) (by decide)) (by decide)))

theorem tl_matrixLoadMx_21 {s : Site} {vs : List Value}
    (h : Tile P L g t 81 w p x) :
    Tile P L g t 82 (after_matrixLoadMx_21 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_21 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_21 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixLoadMx_22 {s : Site} {vs : List Value}
    (h : Tile P L g t 83 w p x) :
    Tile P L g t 84 (after_matrixLoadMx_22 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_22 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_22 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_36 {s : Site} {vs : List Value}
    (h : Tile P L g t 84 w p x) :
    Tile P L g t 85 (after_warpMma_36 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_36 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_36 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_37 {s : Site} {vs : List Value}
    (h : Tile P L g t 85 w p x) :
    Tile P L g t 86 (after_warpMma_37 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_37 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_37 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_38 {s : Site} {vs : List Value}
    (h : Tile P L g t 86 w p x) :
    Tile P L g t 87 (after_warpMma_38 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_38 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_38 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_39 {s : Site} {vs : List Value}
    (h : Tile P L g t 87 w p x) :
    Tile P L g t 88 (after_warpMma_39 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_39 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_39 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixLoadMx_23 {s : Site} {vs : List Value}
    (h : Tile P L g t 89 w p x) :
    Tile P L g t 90 (after_matrixLoadMx_23 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_23 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_23 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_40 {s : Site} {vs : List Value}
    (h : Tile P L g t 90 w p x) :
    Tile P L g t 91 (after_warpMma_40 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_40 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_40 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_41 {s : Site} {vs : List Value}
    (h : Tile P L g t 91 w p x) :
    Tile P L g t 92 (after_warpMma_41 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_41 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_41 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_42 {s : Site} {vs : List Value}
    (h : Tile P L g t 92 w p x) :
    Tile P L g t 93 (after_warpMma_42 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_42 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_42 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_43 (hpre : Pre P L mem0) {s : Site} {vs : List Value}
    (h : Tile P L g t 93 w p x) :
    Tile P L g t 94 (after_warpMma_43 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_43 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_43 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.step (l := [(1414, addi (w 1944) 40064)]) (lk := [1414]) rfl (by decide) (by decide)
    (by decide) (by decide) (Regs.one (addi_step (h.regs 1944 (by decide))
      (regVal_le hpre h.compute (r := 1944) (t := t) (by decide) (by decide)) (by decide)))

theorem tl_matrixLoadMx_24 (hpre : Pre P L mem0) {s : Site} {vs : List Value}
    (h : Tile P L g t 95 w p x) :
    Tile P L g t 96 (after_matrixLoadMx_24 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_24 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_24 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.step (l := [(1415, addi (w 1944) 44160)]) (lk := [1415]) rfl (by decide) (by decide)
    (by decide) (by decide) (Regs.one (addi_step (h.regs 1944 (by decide))
      (regVal_le hpre h.compute (r := 1944) (t := t) (by decide) (by decide)) (by decide)))

theorem tl_matrixLoadMx_25 {s : Site} {vs : List Value}
    (h : Tile P L g t 97 w p x) :
    Tile P L g t 98 (after_matrixLoadMx_25 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_25 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_25 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixLoadMx_26 {s : Site} {vs : List Value}
    (h : Tile P L g t 99 w p x) :
    Tile P L g t 100 (after_matrixLoadMx_26 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_26 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_26 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_44 {s : Site} {vs : List Value}
    (h : Tile P L g t 100 w p x) :
    Tile P L g t 101 (after_warpMma_44 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_44 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_44 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_45 {s : Site} {vs : List Value}
    (h : Tile P L g t 101 w p x) :
    Tile P L g t 102 (after_warpMma_45 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_45 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_45 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_46 {s : Site} {vs : List Value}
    (h : Tile P L g t 102 w p x) :
    Tile P L g t 103 (after_warpMma_46 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_46 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_46 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_47 {s : Site} {vs : List Value}
    (h : Tile P L g t 103 w p x) :
    Tile P L g t 104 (after_warpMma_47 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_47 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_47 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixLoadMx_27 {s : Site} {vs : List Value}
    (h : Tile P L g t 105 w p x) :
    Tile P L g t 106 (after_matrixLoadMx_27 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_27 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_27 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_48 {s : Site} {vs : List Value}
    (h : Tile P L g t 106 w p x) :
    Tile P L g t 107 (after_warpMma_48 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_48 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_48 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_49 {s : Site} {vs : List Value}
    (h : Tile P L g t 107 w p x) :
    Tile P L g t 108 (after_warpMma_49 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_49 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_49 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_50 {s : Site} {vs : List Value}
    (h : Tile P L g t 108 w p x) :
    Tile P L g t 109 (after_warpMma_50 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_50 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_50 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_51 (hpre : Pre P L mem0) {s : Site} {vs : List Value}
    (h : Tile P L g t 109 w p x) :
    Tile P L g t 110 (after_warpMma_51 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_51 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_51 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.step (l := [(1465, addi (w 1944) 40576)]) (lk := [1465]) rfl (by decide) (by decide)
    (by decide) (by decide) (Regs.one (addi_step (h.regs 1944 (by decide))
      (regVal_le hpre h.compute (r := 1944) (t := t) (by decide) (by decide)) (by decide)))

theorem tl_matrixLoadMx_28 (hpre : Pre P L mem0) {s : Site} {vs : List Value}
    (h : Tile P L g t 111 w p x) :
    Tile P L g t 112 (after_matrixLoadMx_28 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_28 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_28 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.step (l := [(1466, addi (w 1944) 44672)]) (lk := [1466]) rfl (by decide) (by decide)
    (by decide) (by decide) (Regs.one (addi_step (h.regs 1944 (by decide))
      (regVal_le hpre h.compute (r := 1944) (t := t) (by decide) (by decide)) (by decide)))

theorem tl_matrixLoadMx_29 {s : Site} {vs : List Value}
    (h : Tile P L g t 113 w p x) :
    Tile P L g t 114 (after_matrixLoadMx_29 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_29 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_29 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixLoadMx_30 {s : Site} {vs : List Value}
    (h : Tile P L g t 115 w p x) :
    Tile P L g t 116 (after_matrixLoadMx_30 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_30 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_30 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_52 {s : Site} {vs : List Value}
    (h : Tile P L g t 116 w p x) :
    Tile P L g t 117 (after_warpMma_52 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_52 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_52 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_53 {s : Site} {vs : List Value}
    (h : Tile P L g t 117 w p x) :
    Tile P L g t 118 (after_warpMma_53 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_53 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_53 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_54 {s : Site} {vs : List Value}
    (h : Tile P L g t 118 w p x) :
    Tile P L g t 119 (after_warpMma_54 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_54 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_54 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_55 {s : Site} {vs : List Value}
    (h : Tile P L g t 119 w p x) :
    Tile P L g t 120 (after_warpMma_55 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_55 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_55 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixLoadMx_31 {s : Site} {vs : List Value}
    (h : Tile P L g t 121 w p x) :
    Tile P L g t 122 (after_matrixLoadMx_31 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_31 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_31 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_56 {s : Site} {vs : List Value}
    (h : Tile P L g t 122 w p x) :
    Tile P L g t 123 (after_warpMma_56 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_56 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_56 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_57 {s : Site} {vs : List Value}
    (h : Tile P L g t 123 w p x) :
    Tile P L g t 124 (after_warpMma_57 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_57 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_57 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_58 {s : Site} {vs : List Value}
    (h : Tile P L g t 124 w p x) :
    Tile P L g t 125 (after_warpMma_58 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_58 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_58 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_59 {s : Site} {vs : List Value}
    (h : Tile P L g t 125 w p x) :
    Tile P L g t 126 (after_warpMma_59 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_59 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_59 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_60 {s : Site} {vs : List Value}
    (h : Tile P L g t 126 w p x) :
    Tile P L g t 127 (after_warpMma_60 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_60 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_60 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_61 {s : Site} {vs : List Value}
    (h : Tile P L g t 127 w p x) :
    Tile P L g t 128 (after_warpMma_61 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_61 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_61 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_62 {s : Site} {vs : List Value}
    (h : Tile P L g t 128 w p x) :
    Tile P L g t 129 (after_warpMma_62 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_62 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_62 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_63 (hpre : Pre P L mem0) {s : Site} {vs : List Value}
    (h : Tile P L g t 129 w p x) :
    Tile P L g t 130 (after_warpMma_63 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_63 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_63 L g ⟨s, w, p, x⟩ vs).x := by
  have hs := shared_lt hpre
  have hc := h.compute
  have b1 := laneOff_le g
  have b2 := warpOff_le hc
  have b3 := krOff_le g
  have b4 := gtOff_le g
  have b5 := gateOff_le P g
  have b6 : t % 3 < 3 := Nat.mod_lt _ (by decide)
  have b7 : t % 2 < 2 := Nat.mod_lt _ (by decide)
  have h1944 : w 1944 = W (P.sharedBase + 18048 * (t % 3) + laneOff g) := h.regs 1944 (by decide)
  have h1924 : w 1924 = W (tid g / 32) := h.regs 1924 (by decide)
  have e1 : shl (w 1924) 10 = W (warpOff g) := by rw [h1924]; exact tid_warp10 hc
  have e2 : add32 (w 1944) (shl (w 1924) 10) =
      W (P.sharedBase + 18048 * (t % 3) + laneOff g + warpOff g) := by
    rw [e1, h1944]
    exact add32_W (by omega)
  have e3 : addi (add32 (w 1944) (shl (w 1924) 10)) 32768 =
      W (P.sharedBase + 18048 * (t % 3) + laneOff g + warpOff g + 32768) := by
    rw [e2]
    word_norm
  exact h.step (l := [(1945, _), (1946, _), (1556, _)]) (lk := [1945, 1946, 1556]) rfl
    (by decide) (by decide) (by decide) (by decide) (Regs.cons e1 (Regs.cons e2 (Regs.one e3)))

theorem tl_matrixLoadMx_32 (hpre : Pre P L mem0) {s : Site} {vs : List Value}
    (h : Tile P L g t 131 w p x) :
    Tile P L g t 132 (after_matrixLoadMx_32 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_32 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_32 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.step (l := [(1561, addi (w 1946) 33280)]) (lk := [1561]) rfl (by decide) (by decide)
    (by decide) (by decide) (Regs.one (addi_step (h.regs 1946 (by decide))
      (regVal_le hpre h.compute (r := 1946) (t := t) (by decide) (by decide)) (by decide)))

theorem tl_matrixLoadMx_33 (hpre : Pre P L mem0) {s : Site} {vs : List Value}
    (h : Tile P L g t 133 w p x) :
    Tile P L g t 134 (after_matrixLoadMx_33 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_33 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_33 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.step (l := [(1562, addi (w 1944) 49792)]) (lk := [1562]) rfl (by decide) (by decide)
    (by decide) (by decide) (Regs.one (addi_step (h.regs 1944 (by decide))
      (regVal_le hpre h.compute (r := 1944) (t := t) (by decide) (by decide)) (by decide)))

theorem tl_matrixLoadMx_34 (hpre : Pre P L mem0) {s : Site} {vs : List Value}
    (h : Tile P L g t 135 w p x) :
    Tile P L g t 136 (after_matrixLoadMx_34 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_34 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_34 L g ⟨s, w, p, x⟩ vs).x := by
  have hs := shared_lt hpre
  have hc := h.compute
  have b1 := laneOff_le g
  have b2 := warpOff_le hc
  have b3 := krOff_le g
  have b4 := gtOff_le g
  have b5 := gateOff_le P g
  have b6 : t % 3 < 3 := Nat.mod_lt _ (by decide)
  have b7 : t % 2 < 2 := Nat.mod_lt _ (by decide)
  have h1941 : w 1941 = W (P.sharedBase + 18048 * (t % 3)) := h.regs 1941 (by decide)
  have h1947 : w 1947 = W (gateOff P g) := h.regs 1947 (by decide)
  have e1 : add32 (w 1941) (w 1947) = W (P.sharedBase + 18048 * (t % 3) + gateOff P g) := by
    rw [h1941, h1947]
    exact add32_W (by omega)
  exact h.step (l := [(1948, _)]) (lk := [1948]) rfl (by decide) (by decide) (by decide)
    (by decide) (Regs.one e1)

theorem tl_load_159 {s : Site} {v : Value}
    (h : Tile P L g t 136 w p x) :
    Tile P L g t 137 (after_load_159 L g ⟨s, w, p, x⟩ v).w
      (after_load_159 L g ⟨s, w, p, x⟩ v).p
      (after_load_159 L g ⟨s, w, p, x⟩ v).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_load_160 {s : Site} {v : Value}
    (h : Tile P L g t 137 w p x) :
    Tile P L g t 138 (after_load_160 L g ⟨s, w, p, x⟩ v).w
      (after_load_160 L g ⟨s, w, p, x⟩ v).p
      (after_load_160 L g ⟨s, w, p, x⟩ v).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixMove_0 {s : Site} {vs : List Value}
    (h : Tile P L g t 138 w p x) :
    Tile P L g t 139 (after_matrixMove_0 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixMove_0 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixMove_0 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixMove_1 {s : Site} {vs : List Value}
    (h : Tile P L g t 139 w p x) :
    Tile P L g t 140 (after_matrixMove_1 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixMove_1 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixMove_1 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixMove_2 {s : Site} {vs : List Value}
    (h : Tile P L g t 140 w p x) :
    Tile P L g t 141 (after_matrixMove_2 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixMove_2 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixMove_2 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixMove_3 {s : Site} {vs : List Value}
    (h : Tile P L g t 141 w p x) :
    Tile P L g t 142 (after_matrixMove_3 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixMove_3 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixMove_3 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_64 {s : Site} {vs : List Value}
    (h : Tile P L g t 142 w p x) :
    Tile P L g t 143 (after_warpMma_64 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_64 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_64 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_65 {s : Site} {vs : List Value}
    (h : Tile P L g t 143 w p x) :
    Tile P L g t 144 (after_warpMma_65 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_65 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_65 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixMove_4 {s : Site} {vs : List Value}
    (h : Tile P L g t 144 w p x) :
    Tile P L g t 145 (after_matrixMove_4 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixMove_4 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixMove_4 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixMove_5 {s : Site} {vs : List Value}
    (h : Tile P L g t 145 w p x) :
    Tile P L g t 146 (after_matrixMove_5 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixMove_5 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixMove_5 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixMove_6 {s : Site} {vs : List Value}
    (h : Tile P L g t 146 w p x) :
    Tile P L g t 147 (after_matrixMove_6 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixMove_6 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixMove_6 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixMove_7 {s : Site} {vs : List Value}
    (h : Tile P L g t 147 w p x) :
    Tile P L g t 148 (after_matrixMove_7 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixMove_7 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixMove_7 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_66 {s : Site} {vs : List Value}
    (h : Tile P L g t 148 w p x) :
    Tile P L g t 149 (after_warpMma_66 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_66 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_66 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_67 (hpre : Pre P L mem0) {s : Site} {vs : List Value}
    (h : Tile P L g t 149 w p x) :
    Tile P L g t 150 (after_warpMma_67 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_67 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_67 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.step (l := [(1619, addi (w 1944) 50304)]) (lk := [1619]) rfl (by decide) (by decide)
    (by decide) (by decide) (Regs.one (addi_step (h.regs 1944 (by decide))
      (regVal_le hpre h.compute (r := 1944) (t := t) (by decide) (by decide)) (by decide)))

theorem tl_matrixLoadMx_35 {s : Site} {vs : List Value}
    (h : Tile P L g t 151 w p x) :
    Tile P L g t 152 (after_matrixLoadMx_35 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_35 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_35 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixMove_8 {s : Site} {vs : List Value}
    (h : Tile P L g t 152 w p x) :
    Tile P L g t 153 (after_matrixMove_8 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixMove_8 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixMove_8 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixMove_9 {s : Site} {vs : List Value}
    (h : Tile P L g t 153 w p x) :
    Tile P L g t 154 (after_matrixMove_9 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixMove_9 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixMove_9 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixMove_10 {s : Site} {vs : List Value}
    (h : Tile P L g t 154 w p x) :
    Tile P L g t 155 (after_matrixMove_10 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixMove_10 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixMove_10 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixMove_11 {s : Site} {vs : List Value}
    (h : Tile P L g t 155 w p x) :
    Tile P L g t 156 (after_matrixMove_11 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixMove_11 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixMove_11 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_68 {s : Site} {vs : List Value}
    (h : Tile P L g t 156 w p x) :
    Tile P L g t 157 (after_warpMma_68 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_68 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_68 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_69 {s : Site} {vs : List Value}
    (h : Tile P L g t 157 w p x) :
    Tile P L g t 158 (after_warpMma_69 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_69 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_69 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixMove_12 {s : Site} {vs : List Value}
    (h : Tile P L g t 158 w p x) :
    Tile P L g t 159 (after_matrixMove_12 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixMove_12 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixMove_12 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixMove_13 {s : Site} {vs : List Value}
    (h : Tile P L g t 159 w p x) :
    Tile P L g t 160 (after_matrixMove_13 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixMove_13 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixMove_13 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixMove_14 {s : Site} {vs : List Value}
    (h : Tile P L g t 160 w p x) :
    Tile P L g t 161 (after_matrixMove_14 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixMove_14 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixMove_14 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixMove_15 {s : Site} {vs : List Value}
    (h : Tile P L g t 161 w p x) :
    Tile P L g t 162 (after_matrixMove_15 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixMove_15 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixMove_15 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_70 {s : Site} {vs : List Value}
    (h : Tile P L g t 162 w p x) :
    Tile P L g t 163 (after_warpMma_70 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_70 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_70 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_71 (hpre : Pre P L mem0) {s : Site} {vs : List Value}
    (h : Tile P L g t 163 w p x) :
    Tile P L g t 164 (after_warpMma_71 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_71 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_71 L g ⟨s, w, p, x⟩ vs).x := by
  have hs := shared_lt hpre
  have hc := h.compute
  have b1 := laneOff_le g
  have b2 := warpOff_le hc
  have b3 := krOff_le g
  have b4 := gtOff_le g
  have b5 := gateOff_le P g
  have b6 : t % 3 < 3 := Nat.mod_lt _ (by decide)
  have b7 : t % 2 < 2 := Nat.mod_lt _ (by decide)
  have h2110 : w 2110 = W (t % 2) := h.regs 2110 (by decide)
  have h1938 : w 1938 = W P.sharedBase := h.regs 1938 (by decide)
  have h1945 : w 1945 = W (warpOff g) := h.regs 1945 (by decide)
  have h1943 : w 1943 = W (laneOff g) := h.regs 1943 (by decide)
  have e1 : shl (w 2110) 3 = W (8 * (t % 2)) := by rw [h2110]; exact shl3_2 t
  have e2 : add32 (mad32 (w 2110) (i32 4088) (add32 (w 1938) (shl (w 2110) 3)))
      (or32 (w 1945) (w 1943)) =
      W (P.sharedBase + 4096 * (t % 2) + (warpOff g + laneOff g)) := by
    rw [e1, h1938, add32_W (by omega), h2110, mad4088 hs t, h1945, h1943, tid_warpLane hc]
    exact add32_W (by omega)
  have e3 : addi (add32 (mad32 (w 2110) (i32 4088) (add32 (w 1938) (shl (w 2110) 3)))
      (or32 (w 1945) (w 1943))) 86912 =
      W (P.sharedBase + 4096 * (t % 2) + (warpOff g + laneOff g) + 86912) := by
    rw [e2]
    word_norm
  exact h.step (l := [(2005, _), (2009, _), (1672, _)]) (lk := [2005, 2009, 1672]) rfl
    (by decide) (by decide) (by decide) (by decide) (Regs.cons e1 (Regs.cons e2 (Regs.one e3)))

theorem tl_matrixStoreWr_0 (hpre : Pre P L mem0) {s : Site}
    (h : Tile P L g t 165 w p x) :
    Tile P L g t 166 (after_matrixStoreWr_0 L g ⟨s, w, p, x⟩).w
      (after_matrixStoreWr_0 L g ⟨s, w, p, x⟩).p
      (after_matrixStoreWr_0 L g ⟨s, w, p, x⟩).x := by
  exact h.step (l := [(1677, addi (w 2009) 87424)]) (lk := [1677]) rfl (by decide) (by decide)
    (by decide) (by decide) (Regs.one (addi_step (h.regs 2009 (by decide))
      (regVal_le hpre h.compute (r := 2009) (t := t) (by decide) (by decide)) (by decide)))

theorem tl_matrixStoreWr_1 (hpre : Pre P L mem0) {s : Site}
    (h : Tile P L g t 167 w p x) :
    Tile P L g t 168 (after_matrixStoreWr_1 L g ⟨s, w, p, x⟩).w
      (after_matrixStoreWr_1 L g ⟨s, w, p, x⟩).p
      (after_matrixStoreWr_1 L g ⟨s, w, p, x⟩).x := by
  have hs := shared_lt hpre
  have hc := h.compute
  have b1 := laneOff_le g
  have b2 := warpOff_le hc
  have b3 := krOff_le g
  have b4 := gtOff_le g
  have b5 := gateOff_le P g
  have b6 : t % 3 < 3 := Nat.mod_lt _ (by decide)
  have b7 : t % 2 < 2 := Nat.mod_lt _ (by decide)
  have h1941 : w 1941 = W (P.sharedBase + 18048 * (t % 3)) := h.regs 1941 (by decide)
  have h1932 : w 1932 = W (tid g / 8 % 2) := h.regs 1932 (by decide)
  have h1935 : w 1935 = W (pairOff g) := h.regs 1935 (by decide)
  have e1 : add32 (w 1941) (shl (mad32 (w 1932) (i32 (-896)) (w 1935)) 1) =
      W (P.sharedBase + 18048 * (t % 3) + krOff g) := by
    rw [h1932, h1935, tid_kr hc, h1941]
    exact add32_W (by omega)
  have e2 : addi (add32 (w 1941) (shl (mad32 (w 1932) (i32 (-896)) (w 1935)) 1)) 45184 =
      W (P.sharedBase + 18048 * (t % 3) + krOff g + 45184) := by
    rw [e1]
    word_norm
  exact h.step (l := [(2012, _), (1682, _)]) (lk := [2012, 1682]) rfl (by decide) (by decide)
    (by decide) (by decide) (Regs.cons e1 (Regs.one e2))

theorem tl_matrixLoadMx_36 (hpre : Pre P L mem0) {s : Site} {vs : List Value}
    (h : Tile P L g t 169 w p x) :
    Tile P L g t 170 (after_matrixLoadMx_36 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_36 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_36 L g ⟨s, w, p, x⟩ vs).x := by
  have hs := shared_lt hpre
  have hc := h.compute
  have b1 := laneOff_le g
  have b2 := warpOff_le hc
  have b3 := krOff_le g
  have b4 := gtOff_le g
  have b5 := gateOff_le P g
  have b6 : t % 3 < 3 := Nat.mod_lt _ (by decide)
  have b7 : t % 2 < 2 := Nat.mod_lt _ (by decide)
  have h1941 : w 1941 = W (P.sharedBase + 18048 * (t % 3)) := h.regs 1941 (by decide)
  have h1923 : w 1923 = W (tid g) := h.regs 1923 (by decide)
  have e1 : add32 (w 1941) (andi (w 1923) 28) = W (P.sharedBase + 18048 * (t % 3) + gtOff g) := by
    rw [h1923, tid_gt hc, h1941]
    exact add32_W (by omega)
  exact h.step (l := [(2014, _)]) (lk := [2014]) rfl (by decide) (by decide) (by decide)
    (by decide) (Regs.one e1)

theorem tl_load_161 {s : Site} {v : Value}
    (h : Tile P L g t 170 w p x) :
    Tile P L g t 171 (after_load_161 L g ⟨s, w, p, x⟩ v).w
      (after_load_161 L g ⟨s, w, p, x⟩ v).p
      (after_load_161 L g ⟨s, w, p, x⟩ v).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_load_162 {s : Site} {v : Value}
    (h : Tile P L g t 171 w p x) :
    Tile P L g t 172 (after_load_162 L g ⟨s, w, p, x⟩ v).w
      (after_load_162 L g ⟨s, w, p, x⟩ v).p
      (after_load_162 L g ⟨s, w, p, x⟩ v).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_72 {s : Site} {vs : List Value}
    (h : Tile P L g t 172 w p x) :
    Tile P L g t 173 (after_warpMma_72 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_72 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_72 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_73 {s : Site} {vs : List Value}
    (h : Tile P L g t 173 w p x) :
    Tile P L g t 174 (after_warpMma_73 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_73 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_73 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_74 {s : Site} {vs : List Value}
    (h : Tile P L g t 174 w p x) :
    Tile P L g t 175 (after_warpMma_74 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_74 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_74 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_75 (hpre : Pre P L mem0) {s : Site} {vs : List Value}
    (h : Tile P L g t 175 w p x) :
    Tile P L g t 176 (after_warpMma_75 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_75 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_75 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.step (l := [(1703, addi (w 2012) 45696)]) (lk := [1703]) rfl (by decide) (by decide)
    (by decide) (by decide) (Regs.one (addi_step (h.regs 2012 (by decide))
      (regVal_le hpre h.compute (r := 2012) (t := t) (by decide) (by decide)) (by decide)))

theorem tl_matrixLoadMx_37 {s : Site} {vs : List Value}
    (h : Tile P L g t 177 w p x) :
    Tile P L g t 178 (after_matrixLoadMx_37 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_37 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_37 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_load_163 {s : Site} {v : Value}
    (h : Tile P L g t 178 w p x) :
    Tile P L g t 179 (after_load_163 L g ⟨s, w, p, x⟩ v).w
      (after_load_163 L g ⟨s, w, p, x⟩ v).p
      (after_load_163 L g ⟨s, w, p, x⟩ v).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_load_164 {s : Site} {v : Value}
    (h : Tile P L g t 179 w p x) :
    Tile P L g t 180 (after_load_164 L g ⟨s, w, p, x⟩ v).w
      (after_load_164 L g ⟨s, w, p, x⟩ v).p
      (after_load_164 L g ⟨s, w, p, x⟩ v).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixStoreWr_2 {s : Site}
    (h : Tile P L g t 181 w p x) :
    Tile P L g t 182 (after_matrixStoreWr_2 L g ⟨s, w, p, x⟩).w
      (after_matrixStoreWr_2 L g ⟨s, w, p, x⟩).p
      (after_matrixStoreWr_2 L g ⟨s, w, p, x⟩).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixStoreWr_3 {s : Site}
    (h : Tile P L g t 183 w p x) :
    Tile P L g t 184 (after_matrixStoreWr_3 L g ⟨s, w, p, x⟩).w
      (after_matrixStoreWr_3 L g ⟨s, w, p, x⟩).p
      (after_matrixStoreWr_3 L g ⟨s, w, p, x⟩).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_76 {s : Site} {vs : List Value}
    (h : Tile P L g t 184 w p x) :
    Tile P L g t 185 (after_warpMma_76 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_76 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_76 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_77 {s : Site} {vs : List Value}
    (h : Tile P L g t 185 w p x) :
    Tile P L g t 186 (after_warpMma_77 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_77 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_77 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_78 {s : Site} {vs : List Value}
    (h : Tile P L g t 186 w p x) :
    Tile P L g t 187 (after_warpMma_78 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_78 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_78 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_79 (hpre : Pre P L mem0) {s : Site} {vs : List Value}
    (h : Tile P L g t 187 w p x) :
    Tile P L g t 188 (after_warpMma_79 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_79 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_79 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.step (l := [(1732, addi (w 2012) 46208)]) (lk := [1732]) rfl (by decide) (by decide)
    (by decide) (by decide) (Regs.one (addi_step (h.regs 2012 (by decide))
      (regVal_le hpre h.compute (r := 2012) (t := t) (by decide) (by decide)) (by decide)))

theorem tl_matrixLoadMx_38 {s : Site} {vs : List Value}
    (h : Tile P L g t 189 w p x) :
    Tile P L g t 190 (after_matrixLoadMx_38 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_38 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_38 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_load_165 {s : Site} {v : Value}
    (h : Tile P L g t 190 w p x) :
    Tile P L g t 191 (after_load_165 L g ⟨s, w, p, x⟩ v).w
      (after_load_165 L g ⟨s, w, p, x⟩ v).p
      (after_load_165 L g ⟨s, w, p, x⟩ v).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_load_166 {s : Site} {v : Value}
    (h : Tile P L g t 191 w p x) :
    Tile P L g t 192 (after_load_166 L g ⟨s, w, p, x⟩ v).w
      (after_load_166 L g ⟨s, w, p, x⟩ v).p
      (after_load_166 L g ⟨s, w, p, x⟩ v).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixStoreWr_4 {s : Site}
    (h : Tile P L g t 193 w p x) :
    Tile P L g t 194 (after_matrixStoreWr_4 L g ⟨s, w, p, x⟩).w
      (after_matrixStoreWr_4 L g ⟨s, w, p, x⟩).p
      (after_matrixStoreWr_4 L g ⟨s, w, p, x⟩).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixStoreWr_5 {s : Site}
    (h : Tile P L g t 195 w p x) :
    Tile P L g t 196 (after_matrixStoreWr_5 L g ⟨s, w, p, x⟩).w
      (after_matrixStoreWr_5 L g ⟨s, w, p, x⟩).p
      (after_matrixStoreWr_5 L g ⟨s, w, p, x⟩).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_80 {s : Site} {vs : List Value}
    (h : Tile P L g t 196 w p x) :
    Tile P L g t 197 (after_warpMma_80 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_80 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_80 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_81 {s : Site} {vs : List Value}
    (h : Tile P L g t 197 w p x) :
    Tile P L g t 198 (after_warpMma_81 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_81 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_81 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_82 {s : Site} {vs : List Value}
    (h : Tile P L g t 198 w p x) :
    Tile P L g t 199 (after_warpMma_82 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_82 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_82 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_83 (hpre : Pre P L mem0) {s : Site} {vs : List Value}
    (h : Tile P L g t 199 w p x) :
    Tile P L g t 200 (after_warpMma_83 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_83 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_83 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.step (l := [(1762, addi (w 2012) 46720)]) (lk := [1762]) rfl (by decide) (by decide)
    (by decide) (by decide) (Regs.one (addi_step (h.regs 2012 (by decide))
      (regVal_le hpre h.compute (r := 2012) (t := t) (by decide) (by decide)) (by decide)))

theorem tl_matrixLoadMx_39 {s : Site} {vs : List Value}
    (h : Tile P L g t 201 w p x) :
    Tile P L g t 202 (after_matrixLoadMx_39 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_39 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_39 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_load_167 {s : Site} {v : Value}
    (h : Tile P L g t 202 w p x) :
    Tile P L g t 203 (after_load_167 L g ⟨s, w, p, x⟩ v).w
      (after_load_167 L g ⟨s, w, p, x⟩ v).p
      (after_load_167 L g ⟨s, w, p, x⟩ v).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_load_168 {s : Site} {v : Value}
    (h : Tile P L g t 203 w p x) :
    Tile P L g t 204 (after_load_168 L g ⟨s, w, p, x⟩ v).w
      (after_load_168 L g ⟨s, w, p, x⟩ v).p
      (after_load_168 L g ⟨s, w, p, x⟩ v).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixStoreWr_6 {s : Site}
    (h : Tile P L g t 205 w p x) :
    Tile P L g t 206 (after_matrixStoreWr_6 L g ⟨s, w, p, x⟩).w
      (after_matrixStoreWr_6 L g ⟨s, w, p, x⟩).p
      (after_matrixStoreWr_6 L g ⟨s, w, p, x⟩).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixStoreWr_7 {s : Site}
    (h : Tile P L g t 207 w p x) :
    Tile P L g t 208 (after_matrixStoreWr_7 L g ⟨s, w, p, x⟩).w
      (after_matrixStoreWr_7 L g ⟨s, w, p, x⟩).p
      (after_matrixStoreWr_7 L g ⟨s, w, p, x⟩).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_84 {s : Site} {vs : List Value}
    (h : Tile P L g t 208 w p x) :
    Tile P L g t 209 (after_warpMma_84 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_84 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_84 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_85 {s : Site} {vs : List Value}
    (h : Tile P L g t 209 w p x) :
    Tile P L g t 210 (after_warpMma_85 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_85 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_85 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_86 {s : Site} {vs : List Value}
    (h : Tile P L g t 210 w p x) :
    Tile P L g t 211 (after_warpMma_86 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_86 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_86 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_87 (hpre : Pre P L mem0) {s : Site} {vs : List Value}
    (h : Tile P L g t 211 w p x) :
    Tile P L g t 212 (after_warpMma_87 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_87 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_87 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.step (l := [(1792, addi (w 2012) 47232)]) (lk := [1792]) rfl (by decide) (by decide)
    (by decide) (by decide) (Regs.one (addi_step (h.regs 2012 (by decide))
      (regVal_le hpre h.compute (r := 2012) (t := t) (by decide) (by decide)) (by decide)))

theorem tl_matrixLoadMx_40 {s : Site} {vs : List Value}
    (h : Tile P L g t 213 w p x) :
    Tile P L g t 214 (after_matrixLoadMx_40 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_40 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_40 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_load_169 {s : Site} {v : Value}
    (h : Tile P L g t 214 w p x) :
    Tile P L g t 215 (after_load_169 L g ⟨s, w, p, x⟩ v).w
      (after_load_169 L g ⟨s, w, p, x⟩ v).p
      (after_load_169 L g ⟨s, w, p, x⟩ v).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_load_170 {s : Site} {v : Value}
    (h : Tile P L g t 215 w p x) :
    Tile P L g t 216 (after_load_170 L g ⟨s, w, p, x⟩ v).w
      (after_load_170 L g ⟨s, w, p, x⟩ v).p
      (after_load_170 L g ⟨s, w, p, x⟩ v).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixStoreWr_8 {s : Site}
    (h : Tile P L g t 217 w p x) :
    Tile P L g t 218 (after_matrixStoreWr_8 L g ⟨s, w, p, x⟩).w
      (after_matrixStoreWr_8 L g ⟨s, w, p, x⟩).p
      (after_matrixStoreWr_8 L g ⟨s, w, p, x⟩).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixStoreWr_9 {s : Site}
    (h : Tile P L g t 219 w p x) :
    Tile P L g t 220 (after_matrixStoreWr_9 L g ⟨s, w, p, x⟩).w
      (after_matrixStoreWr_9 L g ⟨s, w, p, x⟩).p
      (after_matrixStoreWr_9 L g ⟨s, w, p, x⟩).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_88 {s : Site} {vs : List Value}
    (h : Tile P L g t 220 w p x) :
    Tile P L g t 221 (after_warpMma_88 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_88 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_88 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_89 {s : Site} {vs : List Value}
    (h : Tile P L g t 221 w p x) :
    Tile P L g t 222 (after_warpMma_89 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_89 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_89 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_90 {s : Site} {vs : List Value}
    (h : Tile P L g t 222 w p x) :
    Tile P L g t 223 (after_warpMma_90 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_90 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_90 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_91 (hpre : Pre P L mem0) {s : Site} {vs : List Value}
    (h : Tile P L g t 223 w p x) :
    Tile P L g t 224 (after_warpMma_91 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_91 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_91 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.step (l := [(1822, addi (w 2012) 47744)]) (lk := [1822]) rfl (by decide) (by decide)
    (by decide) (by decide) (Regs.one (addi_step (h.regs 2012 (by decide))
      (regVal_le hpre h.compute (r := 2012) (t := t) (by decide) (by decide)) (by decide)))

theorem tl_matrixLoadMx_41 {s : Site} {vs : List Value}
    (h : Tile P L g t 225 w p x) :
    Tile P L g t 226 (after_matrixLoadMx_41 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_41 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_41 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_load_171 {s : Site} {v : Value}
    (h : Tile P L g t 226 w p x) :
    Tile P L g t 227 (after_load_171 L g ⟨s, w, p, x⟩ v).w
      (after_load_171 L g ⟨s, w, p, x⟩ v).p
      (after_load_171 L g ⟨s, w, p, x⟩ v).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_load_172 {s : Site} {v : Value}
    (h : Tile P L g t 227 w p x) :
    Tile P L g t 228 (after_load_172 L g ⟨s, w, p, x⟩ v).w
      (after_load_172 L g ⟨s, w, p, x⟩ v).p
      (after_load_172 L g ⟨s, w, p, x⟩ v).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixStoreWr_10 {s : Site}
    (h : Tile P L g t 229 w p x) :
    Tile P L g t 230 (after_matrixStoreWr_10 L g ⟨s, w, p, x⟩).w
      (after_matrixStoreWr_10 L g ⟨s, w, p, x⟩).p
      (after_matrixStoreWr_10 L g ⟨s, w, p, x⟩).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixStoreWr_11 {s : Site}
    (h : Tile P L g t 231 w p x) :
    Tile P L g t 232 (after_matrixStoreWr_11 L g ⟨s, w, p, x⟩).w
      (after_matrixStoreWr_11 L g ⟨s, w, p, x⟩).p
      (after_matrixStoreWr_11 L g ⟨s, w, p, x⟩).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_92 {s : Site} {vs : List Value}
    (h : Tile P L g t 232 w p x) :
    Tile P L g t 233 (after_warpMma_92 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_92 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_92 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_93 {s : Site} {vs : List Value}
    (h : Tile P L g t 233 w p x) :
    Tile P L g t 234 (after_warpMma_93 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_93 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_93 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_94 {s : Site} {vs : List Value}
    (h : Tile P L g t 234 w p x) :
    Tile P L g t 235 (after_warpMma_94 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_94 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_94 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_95 (hpre : Pre P L mem0) {s : Site} {vs : List Value}
    (h : Tile P L g t 235 w p x) :
    Tile P L g t 236 (after_warpMma_95 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_95 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_95 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.step (l := [(1852, addi (w 2012) 48256)]) (lk := [1852]) rfl (by decide) (by decide)
    (by decide) (by decide) (Regs.one (addi_step (h.regs 2012 (by decide))
      (regVal_le hpre h.compute (r := 2012) (t := t) (by decide) (by decide)) (by decide)))

theorem tl_matrixLoadMx_42 {s : Site} {vs : List Value}
    (h : Tile P L g t 237 w p x) :
    Tile P L g t 238 (after_matrixLoadMx_42 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_42 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_42 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_load_173 {s : Site} {v : Value}
    (h : Tile P L g t 238 w p x) :
    Tile P L g t 239 (after_load_173 L g ⟨s, w, p, x⟩ v).w
      (after_load_173 L g ⟨s, w, p, x⟩ v).p
      (after_load_173 L g ⟨s, w, p, x⟩ v).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_load_174 {s : Site} {v : Value}
    (h : Tile P L g t 239 w p x) :
    Tile P L g t 240 (after_load_174 L g ⟨s, w, p, x⟩ v).w
      (after_load_174 L g ⟨s, w, p, x⟩ v).p
      (after_load_174 L g ⟨s, w, p, x⟩ v).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixStoreWr_12 {s : Site}
    (h : Tile P L g t 241 w p x) :
    Tile P L g t 242 (after_matrixStoreWr_12 L g ⟨s, w, p, x⟩).w
      (after_matrixStoreWr_12 L g ⟨s, w, p, x⟩).p
      (after_matrixStoreWr_12 L g ⟨s, w, p, x⟩).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixStoreWr_13 {s : Site}
    (h : Tile P L g t 243 w p x) :
    Tile P L g t 244 (after_matrixStoreWr_13 L g ⟨s, w, p, x⟩).w
      (after_matrixStoreWr_13 L g ⟨s, w, p, x⟩).p
      (after_matrixStoreWr_13 L g ⟨s, w, p, x⟩).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_96 {s : Site} {vs : List Value}
    (h : Tile P L g t 244 w p x) :
    Tile P L g t 245 (after_warpMma_96 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_96 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_96 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_97 {s : Site} {vs : List Value}
    (h : Tile P L g t 245 w p x) :
    Tile P L g t 246 (after_warpMma_97 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_97 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_97 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_98 {s : Site} {vs : List Value}
    (h : Tile P L g t 246 w p x) :
    Tile P L g t 247 (after_warpMma_98 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_98 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_98 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_99 (hpre : Pre P L mem0) {s : Site} {vs : List Value}
    (h : Tile P L g t 247 w p x) :
    Tile P L g t 248 (after_warpMma_99 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_99 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_99 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.step (l := [(1882, addi (w 2012) 48768)]) (lk := [1882]) rfl (by decide) (by decide)
    (by decide) (by decide) (Regs.one (addi_step (h.regs 2012 (by decide))
      (regVal_le hpre h.compute (r := 2012) (t := t) (by decide) (by decide)) (by decide)))

theorem tl_matrixLoadMx_43 {s : Site} {vs : List Value}
    (h : Tile P L g t 249 w p x) :
    Tile P L g t 250 (after_matrixLoadMx_43 L g ⟨s, w, p, x⟩ vs).w
      (after_matrixLoadMx_43 L g ⟨s, w, p, x⟩ vs).p
      (after_matrixLoadMx_43 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_load_175 {s : Site} {v : Value}
    (h : Tile P L g t 250 w p x) :
    Tile P L g t 251 (after_load_175 L g ⟨s, w, p, x⟩ v).w
      (after_load_175 L g ⟨s, w, p, x⟩ v).p
      (after_load_175 L g ⟨s, w, p, x⟩ v).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_load_176 {s : Site} {v : Value}
    (h : Tile P L g t 251 w p x) :
    Tile P L g t 252 (after_load_176 L g ⟨s, w, p, x⟩ v).w
      (after_load_176 L g ⟨s, w, p, x⟩ v).p
      (after_load_176 L g ⟨s, w, p, x⟩ v).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixStoreWr_14 {s : Site}
    (h : Tile P L g t 253 w p x) :
    Tile P L g t 254 (after_matrixStoreWr_14 L g ⟨s, w, p, x⟩).w
      (after_matrixStoreWr_14 L g ⟨s, w, p, x⟩).p
      (after_matrixStoreWr_14 L g ⟨s, w, p, x⟩).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixStoreWr_15 {s : Site}
    (h : Tile P L g t 255 w p x) :
    Tile P L g t 256 (after_matrixStoreWr_15 L g ⟨s, w, p, x⟩).w
      (after_matrixStoreWr_15 L g ⟨s, w, p, x⟩).p
      (after_matrixStoreWr_15 L g ⟨s, w, p, x⟩).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_100 {s : Site} {vs : List Value}
    (h : Tile P L g t 256 w p x) :
    Tile P L g t 257 (after_warpMma_100 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_100 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_100 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_101 {s : Site} {vs : List Value}
    (h : Tile P L g t 257 w p x) :
    Tile P L g t 258 (after_warpMma_101 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_101 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_101 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_102 {s : Site} {vs : List Value}
    (h : Tile P L g t 258 w p x) :
    Tile P L g t 259 (after_warpMma_102 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_102 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_102 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_warpMma_103 {s : Site} {vs : List Value}
    (h : Tile P L g t 259 w p x) :
    Tile P L g t 260 (after_warpMma_103 L g ⟨s, w, p, x⟩ vs).w
      (after_warpMma_103 L g ⟨s, w, p, x⟩ vs).p
      (after_warpMma_103 L g ⟨s, w, p, x⟩ vs).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixStoreWr_16 {s : Site}
    (h : Tile P L g t 261 w p x) :
    Tile P L g t 262 (after_matrixStoreWr_16 L g ⟨s, w, p, x⟩).w
      (after_matrixStoreWr_16 L g ⟨s, w, p, x⟩).p
      (after_matrixStoreWr_16 L g ⟨s, w, p, x⟩).x := by
  exact h.same (by decide) (by decide) rfl

theorem tl_matrixStoreWr_17 {s : Site}
    (h : Tile P L g t 263 w p x) :
    Tile P L g t 264 (after_matrixStoreWr_17 L g ⟨s, w, p, x⟩).w
      (after_matrixStoreWr_17 L g ⟨s, w, p, x⟩).p
      (after_matrixStoreWr_17 L g ⟨s, w, p, x⟩).x := by
  exact h.step (l := [(1921, i32 8), (1922, i32 128)]) (lk := [1921, 1922]) rfl (by decide)
    (by decide) (by decide) (by decide)
    (Regs.cons (rfl : (i32 8 : BitVec 64) = W 8) (Regs.one (rfl : (i32 128 : BitVec 64) = W 128)))

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute

end
end

open PTX.V5 (okPoll arrivesOn arrivals)
open PTX.V5.Core (b32 readBits_b32 toNat_ofNat_lt)
open PTX.V5.Domain (mbarClusterLoc_ptr)
open PTX.V5.Step (rowVals_bytes matrixRowLoc_b32)

section

public section

/-! # The control events of the Compute phase, in closed form

The seven events of the phase that are not memory accesses or matrix events, each as an
equation for the event, from the invariant's facts at the position (`Tile`), the concrete state
of the thread (`Code.AtD`: the registers hold the values of the machine's file) and the firing
fact of the site's instruction (`Fires`); these three are what `Frame.fired_site` gives for an
event at a followed state.

| position | instruction | event |
|---|---|---|
| entry | 1402 `bar.sync 0` | `.bar 0 none .sync` |
| 0 | 2144 `mbarrier.try_wait.parity` | a poll of `storeEmpty (t % 2)`, parity `(t / 2 + 1) % 2` |
| 1 | 2186 `mbarrier.try_wait.parity` | a poll of `loadFull (t % 3)` with parity `t / 3 % 2` |
| 264 | 2913 `bar.sync %r1615, %r1616` | `.bar 8 (some 128) .sync` |
| 265 | 2914 `fence.proxy.async.shared::cta` | `.fenceProxy (.async (some (.shared .cta))) none` |
| 266 | 2920 `mbarrier.arrive.shared::cta` | one release arrival on `storeFull (t % 2)` |
| 267 | 2928 `mbarrier.arrive.shared::cluster` | one release arrival on `loadEmpty (t % 3)` |

None of them is an undefined-behaviour event: each closed form is exact (the addresses are
aligned and in range, the barrier id is below 16 and its count 128 is a multiple of 32 other
than the block size, the pointer `mapa` returned names the thread's own block).

Then the **ledger of each event** (`ledEv`), as a closed form in the tile (`dPollE`, `dPollF`,
`dBar8`, `dArrF`, `dArrE`; zero for the fence), and the equations between the ledgers of
consecutive positions (`led_*`).

`stage2 t`, `stage3 t`: the output stage `t % 2` and the input stage `t % 3` of tile `t`, as
indices of the mbarriers of `Protocol.Bar`. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Protocol (Bar uses)

noncomputable section
set_option linter.unusedSimpArgs false

variable {P : Params} {L : Launch} {mem0 : Mem0} {g t : Nat}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}
  {tt : TState} {ins : Instr} {e : Event} {o : Option TState}

/-- The output stage of tile `t`. -/
abbrev stage2 (t : Nat) : Fin 2 := ⟨t % 2, Nat.mod_lt _ (by decide)⟩

/-- The input stage of tile `t`. -/
abbrev stage3 (t : Nat) : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by decide)⟩

/-- No assumption of the kernel widens the scope of an mbarrier instruction. -/
theorem noWiden (pc : Nat) : Assumptions.all.any (·.clusterScopeMbar pc) = false := rfl

/-! ### The locations of the four mbarriers of a tile -/

theorem loc_storeEmpty (hpre : Pre P L mem0) (t : Nat) :
    (⟨.shared, g / L.block, P.sharedBase + 8 * (t % 2) + 98368⟩ : Loc) =
      (Bar.storeEmpty (stage2 t)).loc L (g / L.block) := by
  simp only [Bar.loc, Bar.off, hpre.sharedBase, Loc.mk.injEq, true_and]
  omega

theorem loc_loadFull (hpre : Pre P L mem0) (t : Nat) :
    (⟨.shared, g / L.block, P.sharedBase + 8 * (t % 3) + 98304⟩ : Loc) =
      (Bar.loadFull (stage3 t)).loc L (g / L.block) := by
  simp only [Bar.loc, Bar.off, hpre.sharedBase, Loc.mk.injEq, true_and]
  omega

theorem loc_storeFull (hpre : Pre P L mem0) (t : Nat) :
    (⟨.shared, g / L.block, P.sharedBase + 8 * (t % 2) + 98352⟩ : Loc) =
      (Bar.storeFull (stage2 t)).loc L (g / L.block) := by
  simp only [Bar.loc, Bar.off, hpre.sharedBase, Loc.mk.injEq, true_and]
  omega

theorem loc_loadEmpty (hpre : Pre P L mem0) (t : Nat) :
    (⟨.shared, g / L.block, P.sharedBase + 8 * (t % 3) + 98328⟩ : Loc) =
      (Bar.loadEmpty (stage3 t)).loc L (g / L.block) := by
  simp only [Bar.loc, Bar.off, hpre.sharedBase, Loc.mk.injEq, true_and]
  omega

/-- The parity a poll reads from a register that holds 0 or 1. -/
theorem par_toNat {n : Nat} (h : n < 2) : (BitVec.ofNat 64 n).toNat % 2 = n := by
  rw [BitVec.toNat_ofNat]
  omega

/-! ### The events -/

/-- **The entry**: the sixth `bar.sync 0` of the thread. -/
theorem ev_entry (hc : kernel.code[(Site.bar 5).pc]? = some ins)
    (hf : Fires (Site.bar 5).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    e = ⟨1402, .bar 0 none .sync⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_bar_5)
  exact hf.1

/-- **The first poll**: of the "empty" mbarrier of the tile's output stage. -/
theorem ev_pollE (hpre : Pre P L mem0) (h : Tile P L g t 0 w p x)
    (hat : (code L g).AtD ⟨.mbarWait 7, w, p, x⟩ tt)
    (hc : kernel.code[(Site.mbarWait 7).pc]? = some ins)
    (hf : Fires (Site.mbarWait 7).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ ok, e = ⟨2144, .wait ((Bar.storeEmpty (stage2 t)).loc L (g / L.block))
      ((t / 2 + 1) % 2) ok true .cta⟩ := by
  have hs := shared_lt hpre
  have ha := hpre.sharedAlignment
  obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_mbarWait_7)
  simp only [Shard4.instr_mbarWait_7] at hf
  have r1 := reg_w hat (r := 1151) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 2109) (by lit_mem) (n := 32) rfl
  dsimp only at r1 r2
  rw [show w 1151 = W (P.sharedBase + 8 * (t % 2) + 98368) from h.regs 1151 (by decide)] at r1
  rw [show w 2109 = W ((t / 2 + 1) % 2) from h.regs 2109 (by decide)] at r2
  have hm := V5.Core.mbarLoc_b32 (L := L) (g := g) r1 (by omega) (by omega)
  rw [loc_storeEmpty hpre t] at hm
  have hpar := V5.Core.readBits_b32 (L := L) (g := g) r2 (by omega)
  simp only [eventTmpl, tmaTmpl, hm, hpar, bind, Except.bind, pure, Except.pure, ofExec,
    widenMbarScope, noWiden, Bool.false_eq_true, ↓reduceIte] at hf
  obtain ⟨ok, he, _⟩ := hf
  rw [par_toNat (n := (t / 2 + 1) % 2) (by omega)] at he
  exact ⟨ok, he⟩

/-- **The second poll**: of the "full" mbarrier of the tile's input stage. -/
theorem ev_pollF (hpre : Pre P L mem0) (h : Tile P L g t 1 w p x)
    (hat : (code L g).AtD ⟨.mbarWait 8, w, p, x⟩ tt)
    (hc : kernel.code[(Site.mbarWait 8).pc]? = some ins)
    (hf : Fires (Site.mbarWait 8).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ ok, e = ⟨2186, .wait ((Bar.loadFull (stage3 t)).loc L (g / L.block))
      (t / 3 % 2) ok true .cta⟩ := by
  have hs := shared_lt hpre
  have ha := hpre.sharedAlignment
  obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_mbarWait_8)
  simp only [Shard4.instr_mbarWait_8] at hf
  have r1 := reg_w hat (r := 1156) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 2107) (by lit_mem) (n := 32) rfl
  dsimp only at r1 r2
  rw [show w 1156 = W (P.sharedBase + 8 * (t % 3) + 98304) from h.regs 1156 (by decide)] at r1
  rw [show w 2107 = W (t / 3 % 2) from h.regs 2107 (by decide)] at r2
  have hm := V5.Core.mbarLoc_b32 (L := L) (g := g) r1 (by omega) (by omega)
  rw [loc_loadFull hpre t] at hm
  have hpar := V5.Core.readBits_b32 (L := L) (g := g) r2 (by omega)
  simp only [eventTmpl, tmaTmpl, hm, hpar, bind, Except.bind, pure, Except.pure, ofExec,
    widenMbarScope, noWiden, Bool.false_eq_true, ↓reduceIte] at hf
  obtain ⟨ok, he, _⟩ := hf
  rw [par_toNat (n := t / 3 % 2) (by omega)] at he
  exact ⟨ok, he⟩

/-- **The named barrier**: barrier 8 with thread count 128. -/
theorem ev_bar8 (hpre : Pre P L mem0) (h : Tile P L g t 264 w p x)
    (hat : (code L g).AtD ⟨.bar 6, w, p, x⟩ tt)
    (hc : kernel.code[(Site.bar 6).pc]? = some ins)
    (hf : Fires (Site.bar 6).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    e = ⟨2913, .bar 8 (some 128) .sync⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_bar_6)
  simp only [Shard5.instr_bar_6] at hf
  have r1 := reg_w hat (r := 1921) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 1922) (by lit_mem) (n := 32) rfl
  dsimp only at r1 r2
  rw [show w 1921 = W 8 from h.regs 1921 (by decide)] at r1
  rw [show w 1922 = W 128 from h.regs 1922 (by decide)] at r2
  have hb : (BitVec.ofNat 64 128).toNat ≠ L.block := by rw [hpre.block]; decide
  have hr1 := V5.Core.readBits_b32 (L := L) (g := g) r1 (by decide)
  have hr2 := V5.Core.readBits_b32 (L := L) (g := g) r2 (by decide)
  have hid : ¬ 16 ≤ (BitVec.ofNat 64 8).toNat := by decide
  have h32 : (BitVec.ofNat 64 128).toNat % 32 = 0 := by decide
  have h0 : (BitVec.ofNat 64 128).toNat ≠ 0 := by decide
  simp only [eventTmpl, barTmpl, hr1, hr2, hid, ↓reduceIte, h32, h0, hb, or_self] at hf
  exact hf.1

/-- **The proxy fence.** -/
theorem ev_fence (hc : kernel.code[(Site.fenceProxy 2).pc]? = some ins)
    (hf : Fires (Site.fenceProxy 2).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    e = ⟨2914, .fenceProxy (.async (some (.shared .cta))) none⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_fence_5)
  exact hf.1

/-- **The first arrival**: on the "full" mbarrier of the tile's output stage. -/
theorem ev_arriveF (hpre : Pre P L mem0) (h : Tile P L g t 266 w p x)
    (hat : (code L g).AtD ⟨.mbarArrive 4, w, p, x⟩ tt)
    (hc : kernel.code[(Site.mbarArrive 4).pc]? = some ins)
    (hf : Fires (Site.mbarArrive 4).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    e = ⟨2920, .arrive ((Bar.storeFull (stage2 t)).loc L (g / L.block)) 0 1 true .cta⟩ := by
  have hs := shared_lt hpre
  have ha := hpre.sharedAlignment
  obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_mbarArrive_4)
  simp only [Shard5.instr_mbarArrive_4] at hf
  have r1 := reg_w hat (r := 2031) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [show w 2031 = W (P.sharedBase + 8 * (t % 2) + 98352) from h.regs 2031 (by decide)] at r1
  have hm := V5.Core.mbarLoc_b32 (L := L) (g := g) r1 (by omega) (by omega)
  rw [loc_storeFull hpre t] at hm
  have hz : readBits L g tt 32 (.imm 0) = .ok 0 := rfl
  have hc : readBits L g tt 32 (.imm 1) = .ok 1 := rfl
  simp only [eventTmpl, tmaTmpl, hm, hz, hc, bind, Except.bind, pure, Except.pure, ofExec,
    widenMbarScope, noWiden, Bool.false_eq_true, ↓reduceIte] at hf
  exact hf.1

/-- An arrival through a `shared::cluster` address (the form of instruction 2928), at a site
where no assumption widens its scope: the object the address names, with the instruction's
byte count, arrival count, release flag and scope. -/
theorem fires_arrive_cluster {base pc : Nat} {off : Int} {tx count : Opnd} {rel : Bool}
    {sc : MbarScope} {st : Option Nat} {m : Loc} {b n : BitVec 64}
    (hm : mbarClusterLoc L g tt base off = .ok m) (hb : readBits L g tt 32 tx = .ok b)
    (hn : readBits L g tt 32 count = .ok n)
    (hf : Fires pc (eventTmpl Assumptions.all L g tt
      (.mbarArrive base off tx count true rel sc st)) e o) :
    e = ⟨pc, .arrive m b.toNat n.toNat rel sc⟩ := by
  simp only [eventTmpl, widenMbarScope, noWiden, Bool.false_eq_true, ↓reduceIte, tmaTmpl, hm, hb,
    hn, bind, Except.bind, pure, Except.pure, ofExec] at hf
  simp only [Fires] at hf
  exact hf.1

/-- An opaque register that is live at a state's site holds the file's slot. -/
theorem reg_x {d : D} (hat : (code L g).AtD d tt) {r : Nat} (hr : r ∈ Ref.live d.site.pc)
    (hk : isOpaque r = true) : tt.regs r = some (d.x r) := by
  have h := liveReg hat hr
  rw [h, valueOf_opaque hk]

/-- **The second arrival**: on the "empty" mbarrier of the tile's input stage, through the
pointer that `mapa` returned. -/
theorem ev_arriveE (hpre : Pre P L mem0) (hg : g < L.threads) (h : Tile P L g t 267 w p x)
    (hat : (code L g).AtD ⟨.mbarArrive 5, w, p, x⟩ tt)
    (hc : kernel.code[(Site.mbarArrive 5).pc]? = some ins)
    (hf : Fires (Site.mbarArrive 5).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    e = ⟨2928, .arrive ((Bar.loadEmpty (stage3 t)).loc L (g / L.block)) 0 1 true .cta⟩ := by
  have hs := shared_lt hpre
  have ha := hpre.sharedAlignment
  obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_mbarArrive_5)
  have r1 := reg_x hat (r := 3434) (by lit_mem) rfl
  dsimp only at r1
  rw [h.rem rfl] at r1
  have hcta : g / L.block < L.grid := by
    rw [block_div hpre, hpre.grid]
    exact cta_lt hpre hg
  have hm := mbarClusterLoc_ptr (L := L) (g := g) (t := tt) (base := 3434) (cta := g / L.block)
    (a := P.sharedBase + 8 * (t % 3) + 98328) r1 hg hcta rfl (by omega) (by omega)
  rw [loc_loadEmpty hpre t] at hm
  exact fires_arrive_cluster (b := truncBits 32 (BitVec.ofInt 64 0))
    (n := truncBits 32 (BitVec.ofInt 64 1)) hm rfl rfl hf

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute

end

public section

/-! # The ledger of the Compute phase along its steps

* The ledger of one event (`ledEv`) by the event's kind: a matrix event adds one matrix event
  (`dMat`), a read, a write and a fence add nothing (`dZero`), a `bar.sync 0` and the named
  barrier add one barrier (`dBar0`, `dBar8`), a successful poll of the mbarrier `b` adds one
  poll of `b` (`pollLed b`), an arrival on `b` one arrival (`arrLed b`), a failed poll nothing.
* The ledger of a position (`led`) along each step of the phase: `led_body` for the 262
  straight steps of a tile, and one lemma for each control step.
* The counted events of a position (`Pos.idx`) along a step.

`uses n t s` (`Protocol/Layout.lean`) is the number of tiles before `t` that use stage `s` of an
`n`-stage pipeline; tile `t` uses stage `t % n`, so the count of stage `s` grows by one exactly
when `t % n = s` (`uses_succ2`, `uses_succ3`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Protocol (Bar uses)

noncomputable section
set_option linter.unusedSimpArgs false

variable {P : Params} {L : Launch} {g t : Nat} {e : Event}

/-! ### The ledger of one event -/

/-- No event of the ledger's classes. -/
@[expose]
def dZero : Led := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
/-- One `bar.sync 0`. -/
@[expose]
def dBar0 : Led := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
/-- One arrival on the named barrier. -/
@[expose]
def dBar8 : Led := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
/-- One matrix event. -/
@[expose]
def dMat : Led := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩

/-- One successful poll of the mbarrier `b`. -/
@[expose]
def pollLed (b : Bar) : Led :=
  ⟨0, 0, if b = .state then 1 else 0, if b = .storeEmpty 0 then 1 else 0,
    if b = .storeEmpty 1 then 1 else 0, if b = .loadFull 0 then 1 else 0,
    if b = .loadFull 1 then 1 else 0, if b = .loadFull 2 then 1 else 0, 0, 0, 0, 0, 0, 0⟩

/-- One arrival on the mbarrier `b`. -/
@[expose]
def arrLed (b : Bar) : Led :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, if b = .storeFull 0 then 1 else 0, if b = .storeFull 1 then 1 else 0,
    if b = .loadEmpty 0 then 1 else 0, if b = .loadEmpty 1 then 1 else 0,
    if b = .loadEmpty 2 then 1 else 0, 0⟩

/-- Two mbarriers of a block are at one location only if they are the same mbarrier. -/
theorem loc_eq_iff {b b' : Bar} {c : Nat} : b.loc L c = b'.loc L c ↔ b = b' :=
  ⟨fun h => (Bar.loc_inj h).1, fun h => by rw [h]⟩

theorem ledEv_matrix {c : Nat} {op : MatrixOp} {own recv : List (Option Byte)}
    (hk : e.kind = .matrix op own recv) : ledEv L c e = dMat ∧ e.counts = true := by
  obtain ⟨pc, k⟩ := e
  simp only at hk
  subst hk
  exact ⟨rfl, rfl⟩

theorem ledEv_rd {c : Nat} {a : Acc} {bs : List (Option Byte)} (hk : e.kind = .rd a bs) :
    ledEv L c e = dZero ∧ e.counts = true := by
  obtain ⟨pc, k⟩ := e
  simp only at hk
  subst hk
  exact ⟨rfl, rfl⟩

theorem ledEv_wr {c : Nat} {a : Acc} {bs : List Byte} (hk : e.kind = .wr a bs) :
    ledEv L c e = dZero ∧ e.counts = true := by
  obtain ⟨pc, k⟩ := e
  simp only at hk
  subst hk
  exact ⟨rfl, rfl⟩

theorem ledEv_fence {c pc : Nat} {k : ProxyFence} {sc : Option MbarScope} :
    ledEv L c ⟨pc, .fenceProxy k sc⟩ = dZero := rfl

theorem ledEv_bar0 {c pc : Nat} : ledEv L c ⟨pc, .bar 0 none .sync⟩ = dBar0 := rfl

theorem ledEv_bar8 {c pc : Nat} : ledEv L c ⟨pc, .bar 8 (some 128) .sync⟩ = dBar8 := rfl

theorem ledEv_fail {c pc q : Nat} {m : Loc} {acq : Bool} {sc : MbarScope} :
    ledEv L c ⟨pc, .wait m q false acq sc⟩ = dZero := rfl

theorem ledEv_poll {c pc q : Nat} {b : Bar} {acq : Bool} {sc : MbarScope} :
    ledEv L c ⟨pc, .wait (b.loc L c) q true acq sc⟩ = pollLed b := by
  simp only [ledEv, pollLed, Execution.isBarId, okPoll, sourceWaitSuccess, arrivesOn,
    sourceArrive, isMatrix, loc_eq_iff, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]

theorem ledEv_arrive {c pc tx n : Nat} {b : Bar} {rel : Bool} {sc : MbarScope} :
    ledEv L c ⟨pc, .arrive (b.loc L c) tx n rel sc⟩ = arrLed b := by
  simp only [ledEv, arrLed, Execution.isBarId, okPoll, sourceWaitSuccess, arrivesOn,
    sourceArrive, isMatrix, loc_eq_iff, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]

/-! ### The ledger of a position along the steps -/

/-- Two ledgers with the same fourteen counts are equal. -/
theorem Led.ext' {a b : Led} (h0 : a.bar0 = b.bar0) (h1 : a.bar8 = b.bar8)
    (h2 : a.pollS = b.pollS) (h3 : a.pe0 = b.pe0) (h4 : a.pe1 = b.pe1) (h5 : a.pf0 = b.pf0)
    (h6 : a.pf1 = b.pf1) (h7 : a.pf2 = b.pf2) (h8 : a.af0 = b.af0) (h9 : a.af1 = b.af1)
    (h10 : a.ae0 = b.ae0) (h11 : a.ae1 = b.ae1) (h12 : a.ae2 = b.ae2) (h13 : a.mats = b.mats) :
    a = b := by
  cases a
  cases b
  simp only at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  rfl

/-- An equation between ledgers of the form `ledAt`, count by count. -/
macro "led_eq" : tactic => `(tactic| (
  apply Led.ext' <;> simp only [ledAt, Led.add_def, uses, dBar0, dBar8, dMat, dZero] <;>
    (try omega)))

theorem pollLed_e0 : pollLed (.storeEmpty 0) = ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  decide
theorem pollLed_e1 : pollLed (.storeEmpty 1) = ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  decide
theorem pollLed_f0 : pollLed (.loadFull 0) = ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  decide
theorem pollLed_f1 : pollLed (.loadFull 1) = ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩ := by
  decide
theorem pollLed_f2 : pollLed (.loadFull 2) = ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩ := by
  decide
theorem arrLed_f0 : arrLed (.storeFull 0) = ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩ := by
  decide
theorem arrLed_f1 : arrLed (.storeFull 1) = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩ := by
  decide
theorem arrLed_e0 : arrLed (.loadEmpty 0) = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩ := by
  decide
theorem arrLed_e1 : arrLed (.loadEmpty 1) = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0⟩ := by
  decide
theorem arrLed_e2 : arrLed (.loadEmpty 2) = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩ := by
  decide

/-- One more tile polled on the "empty" output mbarrier. -/
theorem ledAt_pollE (a b n c d m : Nat) :
    ledAt (a + 1) b n c d m = ledAt a b n c d m + pollLed (.storeEmpty (stage2 a)) := by
  obtain h0 | h1 : a % 2 = 0 ∨ a % 2 = 1 := by omega
  · rw [show stage2 a = 0 from Fin.ext h0, pollLed_e0]
    led_eq
  · rw [show stage2 a = 1 from Fin.ext h1, pollLed_e1]
    led_eq

/-- One more tile polled on the "full" input mbarrier. -/
theorem ledAt_pollF (a b n c d m : Nat) :
    ledAt a (b + 1) n c d m = ledAt a b n c d m + pollLed (.loadFull (stage3 b)) := by
  obtain h0 | h1 | h2 : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  · rw [show stage3 b = 0 from Fin.ext h0, pollLed_f0]
    led_eq
  · rw [show stage3 b = 1 from Fin.ext h1, pollLed_f1]
    led_eq
  · rw [show stage3 b = 2 from Fin.ext h2, pollLed_f2]
    led_eq

/-- One more arrival on the "full" output mbarrier. -/
theorem ledAt_arrF (a b n c d m : Nat) :
    ledAt a b n (c + 1) d m = ledAt a b n c d m + arrLed (.storeFull (stage2 c)) := by
  obtain h0 | h1 : c % 2 = 0 ∨ c % 2 = 1 := by omega
  · rw [show stage2 c = 0 from Fin.ext h0, arrLed_f0]
    led_eq
  · rw [show stage2 c = 1 from Fin.ext h1, arrLed_f1]
    led_eq

/-- One more arrival on the "empty" input mbarrier. -/
theorem ledAt_arrE (a b n c d m : Nat) :
    ledAt a b n c (d + 1) m = ledAt a b n c d m + arrLed (.loadEmpty (stage3 d)) := by
  obtain h0 | h1 | h2 : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
  · rw [show stage3 d = 0 from Fin.ext h0, arrLed_e0]
    led_eq
  · rw [show stage3 d = 1 from Fin.ext h1, arrLed_e1]
    led_eq
  · rw [show stage3 d = 2 from Fin.ext h2, arrLed_e2]
    led_eq

theorem led_tile (t n : Nat) : led (.tile t n) =
    ledAt (t + ind 1 n) (t + ind 2 n) (t + ind 265 n) (t + ind 267 n) t (182 * t + matOf n) :=
  rfl

/-- **A straight step of a tile**: no poll, barrier or arrival; `m` matrix events (0 or 1). -/
theorem led_body {n m : Nat} (t : Nat) (h1 : ind 1 (n + 1) = ind 1 n)
    (h2 : ind 2 (n + 1) = ind 2 n) (h3 : ind 265 (n + 1) = ind 265 n)
    (h4 : ind 267 (n + 1) = ind 267 n) (hm : matOf (n + 1) = matOf n + m) :
    led (.tile t (n + 1)) = led (.tile t n) + ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, m⟩ := by
  simp only [led_tile, h1, h2, h3, h4, hm]
  led_eq

/-- From the entry to the first poll of tile 0. -/
theorem led_entry : led (.tile 0 0) = led .entry + dBar0 := by decide

/-- From the entry to the exit, for a sequence without tiles. -/
theorem led_entry_exit (hT : tilesOf P g = 0) : ledExit P g = led .entry + dBar0 := by
  rw [ledExit, hT]
  decide

/-- The first poll succeeds. -/
theorem led_pollE (t : Nat) :
    led (.tile t 1) = led (.tile t 0) + pollLed (.storeEmpty (stage2 t)) :=
  ledAt_pollE t t t t t (182 * t)

/-- The second poll succeeds. -/
theorem led_pollF (t : Nat) :
    led (.tile t 2) = led (.tile t 1) + pollLed (.loadFull (stage3 t)) :=
  ledAt_pollF (t + 1) t t t t (182 * t)

/-- The named barrier. -/
theorem led_bar8 (t : Nat) : led (.tile t 265) = led (.tile t 264) + dBar8 := by
  show ledAt (t + 1) (t + 1) (t + 1) t t (182 * t + 182) =
    ledAt (t + 1) (t + 1) t t t (182 * t + 182) + dBar8
  led_eq

/-- The proxy fence. -/
theorem led_fence (t : Nat) : led (.tile t 266) = led (.tile t 265) + dZero :=
  led_body t rfl rfl rfl rfl rfl

/-- The first arrival. -/
theorem led_arriveF (t : Nat) :
    led (.tile t 267) = led (.tile t 266) + arrLed (.storeFull (stage2 t)) :=
  ledAt_arrF (t + 1) (t + 1) (t + 1) t t (182 * t + 182)

/-- The second arrival, to the first poll of the next tile. -/
theorem led_arriveE (t : Nat) :
    led (.tile (t + 1) 0) = led (.tile t 267) + arrLed (.loadEmpty (stage3 t)) := by
  have h := ledAt_arrE (t + 1) (t + 1) (t + 1) (t + 1) t (182 * t + 182)
  have e : 182 * (t + 1) = 182 * t + 182 := by omega
  show ledAt (t + 1) (t + 1) (t + 1) (t + 1) (t + 1) (182 * (t + 1)) = _
  rw [e]
  exact h

/-- The second arrival of the last tile, to the exit. -/
theorem led_exit (hT : t + 1 = tilesOf P g) :
    ledExit P g = led (.tile t 267) + arrLed (.loadEmpty (stage3 t)) := by
  rw [← led_arriveE, ledExit, ← hT]
  rfl

/-! ### The counted events of a position along the steps -/

theorem idx_succ (t n : Nat) : (Pos.tile t (n + 1)).idx = (Pos.tile t n).idx + 1 := by
  simp only [Pos.idx]
  omega

theorem idx_next (t : Nat) : (Pos.tile (t + 1) 0).idx = (Pos.tile t 267).idx + 1 := by
  simp only [Pos.idx]
  omega

theorem idx_first : (Pos.tile 0 0).idx = Pos.entry.idx + 1 := rfl

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute

end

end

open PTX.V5 (okPoll arrivesOn arrivals)
open PTX.V5.Core (b32 readBits_b32 toNat_ofNat_lt)
open PTX.V5.Domain (mbarClusterLoc_ptr)
open PTX.V5.Step (rowVals_bytes matrixRowLoc_b32)

section

public section

/-! # The memory accesses of the Compute phase, in closed form

A compute thread accesses memory at 80 positions of a tile: the row read of each of the 44
`ldmatrix` (16 bytes), the row write of each of the 18 `stmatrix` (16 bytes) and the 18 scalar
loads (2 bytes for the two gate logits, 4 bytes for the sixteen decay factors). Every address
is a 32-bit register of the invariant's table, plus a constant for the scalar loads.

* `accRegs`, `inRegs`, `outRegs`: the address registers of the row accesses, by region of the
  block's shared window: the bfloat16 state copy `state_acc` (bytes 0 to 32767), the input
  stage of the tile (the 18048 bytes from `32768 + 18048 * (t % 3)`), the output stage of the
  tile (the 4096 bytes from `86912 + 4096 * (t % 2)`); `acc_addr`, `in_addr`, `out_addr`: such
  a register holds a multiple of 16 and its 16 bytes lie in its region.
* `ev_row_rd`, `ev_row_wr`, `ev_scalar`, `ev_scalar16`: the event of a row read, a row write and
  a scalar load whose address register holds an aligned address: exactly a read or a write of
  that footprint (never undefined behaviour).
* `acc_<n>` (generated, one per accessing position `n`): the event at the position, with the
  region of its footprint. A row write carries the bytes the lane received at the matrix event
  before it (`row.reduceOption`, `row` being part of the site).

The closed forms are those of `Gen/Tables/matrix_table.json` (the generator's `--check`
compares them for the simulated threads); `Exports.lean` states them in the value layer's form
(`loadOff`, `storeOff`, `scalarForms`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option linter.unusedSimpArgs false

variable {P : Params} {L : Launch} {mem0 : Mem0} {g t : Nat}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}
  {tt : TState} {ins : Instr} {e : Event} {o : Option TState}

/-! ### The address registers by region -/

/-- The registers that hold the addresses of the lane's sixteen rows of `state_acc`. -/
@[expose]
def accRegs : List Nat :=
  [1160, 1161, 1177, 1737, 1212, 1767, 1263, 1797, 1314, 1827, 1365, 1857, 1416, 1887, 1467, 1916]

/-- The registers that hold the addresses of the lane's rows of the input stage. -/
@[expose]
def inRegs : List Nat :=
  [1158, 1159, 1175, 1176, 1210, 1211, 1261, 1262, 1312, 1313, 1363, 1364, 1414, 1415, 1465, 1466,
   1556, 1561, 1562, 1619, 1682, 1703, 1732, 1762, 1792, 1822, 1852, 1882]

/-- The registers that hold the addresses of the lane's two rows of the output stage. -/
@[expose]
def outRegs : List Nat := [1672, 1677]

set_option hygiene false in
/-- The side facts about the thread-dependent offsets, for `omega`. -/
macro "offs_facts" : tactic => `(tactic| (
  have hs := shared_lt hpre
  have ha := hpre.sharedAlignment
  have b0 : tid g / 32 ≤ 3 := by omega
  have b6 : t % 3 < 3 := Nat.mod_lt _ (by decide)
  have b7 : t % 2 < 2 := Nat.mod_lt _ (by decide)
  have b8 := gate_lt P g))

set_option hygiene false in
/-- A statement about every register of a list of the table: by cases. -/
macro "regs_cases" : tactic => `(tactic| (
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  repeat' (rcases hr with rfl | hr)
  all_goals
    subst_vars
    rv_simp
    simp only [laneOff, warpOff, accOff, krOff, gtOff, gateOff]
    omega))

/-- **A row of `state_acc`**: a multiple of 16 inside the first 32768 bytes of the window. -/
theorem acc_addr (hpre : Pre P L mem0) (hc : tid g < 128) {r : Nat} (hr : r ∈ accRegs) :
    regVal P g t r % 16 = 0 ∧ P.sharedBase ≤ regVal P g t r ∧
      regVal P g t r + 16 ≤ P.sharedBase + 32768 := by
  offs_facts
  unfold accRegs at hr
  regs_cases

/-- **A row of the input stage** of tile `t`. -/
theorem in_addr (hpre : Pre P L mem0) (hc : tid g < 128) {r : Nat} (hr : r ∈ inRegs) :
    regVal P g t r % 16 = 0 ∧ P.sharedBase + 32768 + 18048 * (t % 3) ≤ regVal P g t r ∧
      regVal P g t r + 16 ≤ P.sharedBase + 32768 + 18048 * (t % 3) + 18048 := by
  offs_facts
  unfold inRegs at hr
  regs_cases

/-- **A row of the output stage** of tile `t`. -/
theorem out_addr (hpre : Pre P L mem0) (hc : tid g < 128) {r : Nat} (hr : r ∈ outRegs) :
    regVal P g t r % 16 = 0 ∧ P.sharedBase + 86912 + 4096 * (t % 2) ≤ regVal P g t r ∧
      regVal P g t r + 16 ≤ P.sharedBase + 86912 + 4096 * (t % 2) + 4096 := by
  offs_facts
  unfold outRegs at hr
  regs_cases

/-- **The base of the gate logits** (`%r1642`): the two 2-byte loads at `+ 36864` and
`+ 36880` are aligned and inside the first 4160 bytes after the 4096 bytes of `v` in the input
stage. -/
theorem gate_addr (hpre : Pre P L mem0) (hc : tid g < 128) {c : Nat}
    (hcc : c = 36864 ∨ c = 36880) :
    (regVal P g t 1948 + c) % 2 = 0 ∧
      P.sharedBase + 32768 + 18048 * (t % 3) + 4096 ≤ regVal P g t 1948 + c ∧
      regVal P g t 1948 + c + 2 ≤ P.sharedBase + 32768 + 18048 * (t % 3) + 4160 := by
  offs_facts
  rv_simp
  simp only [gateOff]
  omega

/-- **The base of the decay factors** (`%r1708`): the sixteen 4-byte loads at `+ 49280 + 32 i`
are aligned and inside the 512 bytes of `g_total` in the input stage. -/
theorem decay_addr (hpre : Pre P L mem0) (hc : tid g < 128) {c : Nat}
    (hc1 : 49280 ≤ c) (hc2 : c ≤ 49760) (hc3 : c % 4 = 0) :
    (regVal P g t 2014 + c) % 4 = 0 ∧
      P.sharedBase + 32768 + 18048 * (t % 3) + 16512 ≤ regVal P g t 2014 + c ∧
      regVal P g t 2014 + c + 4 ≤ P.sharedBase + 32768 + 18048 * (t % 3) + 17024 := by
  offs_facts
  rv_simp
  simp only [gtOff]
  omega

/-! ### The three kinds of access -/

private theorem matrixTmpl_move {i : MatrixInstr} {m : MatrixMove} (hb : L.block % 32 = 0)
    (hr : i.rule = some .threadMatrix) (hop : i.op = .move m) :
    matrixTmpl L g tt i = matrixMoveTmpl L g tt i m := by
  obtain ⟨op, sp, ad, ds, srcs⟩ := i
  dsimp only at hop
  subst hop
  simp only [matrixTmpl, hb, ↓reduceIte, hr]

private theorem matrixMoveTmpl_load_rd {i : MatrixInstr} {m : MatrixMove} (hst : m.store = false)
    (hsup : laneOf L g < m.num * m.rows) (hs : tt.sub = 0) :
    matrixMoveTmpl L g tt i m = match matrixRowLoc L g tt i with
      | .error f => .ub f
      | .ok loc => .read { loc := loc, size := 16 } fun bs =>
          if bs.length = 16 ∧ bs.all Option.isSome then { tt with sub := 1, acc := rowVals bs }
          else { tt with fault := some .uninitialized } := by
  simp only [matrixMoveTmpl, hst, hsup, hs, Bool.false_eq_true, ↓reduceIte, and_self]
  rfl

private theorem matrixMoveTmpl_store_wr {i : MatrixInstr} {m : MatrixMove} (hst : m.store = true)
    (hs : tt.sub ≠ 0) :
    matrixMoveTmpl L g tt i m = match matrixRowLoc L g tt i with
      | .error f => .ub f
      | .ok loc => .write { loc := loc, size := 16 } (tt.acc.filterMap valueByte)
          (next { tt with sub := 0, acc := [] }) := by
  simp only [matrixMoveTmpl, hst, hs, ↓reduceIte]
  rfl

/-- **The row read of an `ldmatrix`** at `[r]`, the register holding the aligned shared address
`a`: exactly the read of the 16 bytes at `a` in the thread's own window. -/
theorem ev_row_rd {i : MatrixInstr} {m : MatrixMove} {win : SharedWindow} {r a pc : Nat}
    (hb : L.block % 32 = 0) (hrule : i.rule = some .threadMatrix) (hop : i.op = .move m)
    (hst : m.store = false) (hrows : m.num * m.rows = 32) (hsp : i.space = some (.shared win))
    (had : i.addr = some ⟨.reg r 32, 0⟩) (hr : tt.regs r = some (b32 a)) (ha : a < 2 ^ 32)
    (hal : a % 16 = 0) (hs : tt.sub = 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g tt (.matrix i)) e o) :
    ∃ bs, e = ⟨pc, .rd { loc := ⟨.shared, g / L.block, a⟩, size := 16 } bs⟩ := by
  have hf' : Fires pc (matrixTmpl L g tt i) e o := hf
  rw [matrixTmpl_move hb hrule hop, matrixMoveTmpl_load_rd hst (laneOf_lt_rows hrows) hs,
    matrixRowLoc_b32 hsp had hr ha hal] at hf'
  obtain ⟨bs, -, rfl, -⟩ := hf'
  exact ⟨bs, rfl⟩

/-- **The row write of an `stmatrix`** at `[r]`, at the second event of the instruction: exactly
the write of the bytes in the accumulator to the 16 bytes at `a`. -/
theorem ev_row_wr {i : MatrixInstr} {m : MatrixMove} {win : SharedWindow} {r a pc : Nat}
    (hb : L.block % 32 = 0) (hrule : i.rule = some .threadMatrix) (hop : i.op = .move m)
    (hst : m.store = true) (hsp : i.space = some (.shared win))
    (had : i.addr = some ⟨.reg r 32, 0⟩) (hr : tt.regs r = some (b32 a)) (ha : a < 2 ^ 32)
    (hal : a % 16 = 0) (hs : tt.sub ≠ 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g tt (.matrix i)) e o) :
    e = ⟨pc, .wr { loc := ⟨.shared, g / L.block, a⟩, size := 16 }
      (tt.acc.filterMap valueByte)⟩ := by
  have hf' : Fires pc (matrixTmpl L g tt i) e o := hf
  rw [matrixTmpl_move hb hrule hop, matrixMoveTmpl_store_wr hst hs,
    matrixRowLoc_b32 hsp had hr ha hal] at hf'
  exact hf'.1

/-- **A scalar load** of `wd / 8` bytes at `[r + c]` from shared memory, the register holding
`a` with `a + c` aligned: exactly the read of those bytes. -/
theorem ev_scalar {pc base a c wd d : Nat}
    (hf : Fires pc (loadTmpl Assumptions.all L g tt .shared false wd [d] base (c : Int)) e o)
    (hr : tt.regs base = some (b32 a)) (hs : tt.sub = 0) (ha : a + c < 2 ^ 32)
    (hw : wd / 8 ≠ 0) (hal : (a + c) % (wd / 8) = 0) :
    ∃ bs, e = ⟨pc, .rd { loc := ⟨.shared, g / L.block, a + c⟩, size := wd / 8 } bs⟩ := by
  refine loadEvent (P := fun e' => ∃ bs,
      e' = ⟨pc, .rd { loc := ⟨.shared, g / L.block, a + c⟩, size := wd / 8 } bs⟩) hf
    (V5.Core.effAddr_shared_off hr ha) hs (fun bs _ => ⟨bs, rfl⟩) (fun hm => ?_)
  exfalso
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.mul_one] at hm
  rcases hm with hm | hm
  · exact hw hm
  · exact hm hal

/-- A 32-bit address plus a small offset. -/
theorem wrapAddr_off {a c : Nat} (ha : a + c < 2 ^ 32) :
    wrapAddr 32 (BitVec.ofNat 64 a) (c : Int) = a + c := by
  have h64 : a + c < 18446744073709551616 := by omega
  simp only [wrapAddr, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
  have ho : ((c : Int) % ((2 ^ 64 : Nat) : Int)).toNat = c := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp
  rw [ho]
  omega

/-- **A zero-extending 16-bit scalar load** at `[r + c]` from shared memory (the form of the
two loads of the gate logits, `ld.shared.b16` into a 32-bit register): exactly the read of the
two bytes. -/
theorem ev_scalar16 {pc base a c d : Nat}
    (hf : Fires pc (eventTmpl Assumptions.all L g tt (.mem
      { kind := .load, space := some (.shared .cta), sem := .weak, elem := .int .b 16,
        ext := .zero 32, addr := { base := .reg base 32, off := (c : Int) },
        dsts := [some d] })) e o)
    (hr : tt.regs base = some (b32 a)) (hs : tt.sub = 0) (ha : a + c < 2 ^ 32)
    (hal : (a + c) % 2 = 0) :
    ∃ bs, e = ⟨pc, .rd { loc := ⟨.shared, g / L.block, a + c⟩, size := 2 } bs⟩ := by
  have hT : eventTmpl Assumptions.all L g tt (.mem
      { kind := .load, space := some (.shared .cta), sem := .weak, elem := .int .b 16,
        ext := .zero 32, addr := { base := .reg base 32, off := (c : Int) },
        dsts := [some d] }) = accessTmpl Assumptions.all L g tt
      { kind := .load, space := some (.shared .cta), sem := .weak, elem := .int .b 16,
        ext := .zero 32, addr := { base := .reg base 32, off := (c : Int) },
        dsts := [some d] } := rfl
  rw [hT] at hf
  have ha' : a < 2 ^ 32 := by omega
  have hb := readBits_b32 (L := L) (g := g) hr ha'
  have h64 : a < 2 ^ 64 := by omega
  have hacc : accessAcc L g tt
      { kind := .load, space := some (.shared .cta), sem := .weak, elem := .int .b 16,
        ext := .zero 32, addr := { base := .reg base 32, off := (c : Int) },
        dsts := [some d] } = .ok { loc := ⟨.shared, g / L.block, a + c⟩, size := 2 } := by
    rw [accessAcc_of_weak rfl]
    have ha2 : a < 4294967296 := ha'
    have hal2 : ¬ (a + c) % 2 = 1 := by omega
    simp [accessLoc, readReg, hr, b32, hb, wrapAddr_off ha, elemAcc, hs, Loc.at,
      toNat_ofNat_lt h64, ha2, hal2, bind, Except.bind, pure, Except.pure, DType.width]
  simp only [accessTmpl, hacc, Bool.false_eq_true, ↓reduceIte] at hf
  obtain ⟨bs, -, rfl, -⟩ := hf
  exact ⟨bs, rfl⟩

/-! ### The accessing positions (generated) -/

/-- Position 2: the row read of `ldmatrix` 0 (instruction 2194), a row of the input stage. -/
theorem acc_2 (hpre : Pre P L mem0) (h : Tile P L g t 2 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 0, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 0).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 0).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2194, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1158⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1158) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1158 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := in_addr hpre h.compute (t := t) (r := 1158) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 4: the row read of `ldmatrix` 1 (instruction 2196), a row of the input stage. -/
theorem acc_4 (hpre : Pre P L mem0) (h : Tile P L g t 4 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 1, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 1).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 1).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2196, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1159⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1159) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1159 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := in_addr hpre h.compute (t := t) (r := 1159) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 6: the row read of `ldmatrix` 2 (instruction 2197), a row of `state_acc`. -/
theorem acc_6 (hpre : Pre P L mem0) (h : Tile P L g t 6 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 2, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 2).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 2).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2197, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1160⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1160) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1160 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := acc_addr hpre h.compute (t := t) (r := 1160) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 8: the row read of `ldmatrix` 3 (instruction 2198), a row of `state_acc`. -/
theorem acc_8 (hpre : Pre P L mem0) (h : Tile P L g t 8 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 3, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 3).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 3).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2198, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1161⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1161) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1161 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := acc_addr hpre h.compute (t := t) (r := 1161) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 14: the row read of `ldmatrix` 4 (instruction 2205), a row of the input stage. -/
theorem acc_14 (hpre : Pre P L mem0) (h : Tile P L g t 14 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 4, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 4).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 4).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2205, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1175⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1175) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1175 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := in_addr hpre h.compute (t := t) (r := 1175) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 16: the row read of `ldmatrix` 5 (instruction 2207), a row of the input stage. -/
theorem acc_16 (hpre : Pre P L mem0) (h : Tile P L g t 16 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 5, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 5).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 5).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2207, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1176⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1176) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1176 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := in_addr hpre h.compute (t := t) (r := 1176) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 18: the row read of `ldmatrix` 6 (instruction 2208), a row of `state_acc`. -/
theorem acc_18 (hpre : Pre P L mem0) (h : Tile P L g t 18 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 6, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 6).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 6).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2208, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1177⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1177) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1177 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := acc_addr hpre h.compute (t := t) (r := 1177) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 24: the row read of `ldmatrix` 7 (instruction 2213), a row of `state_acc`. -/
theorem acc_24 (hpre : Pre P L mem0) (h : Tile P L g t 24 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 7, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 7).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 7).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2213, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1737⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1737) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1737 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := acc_addr hpre h.compute (t := t) (r := 1737) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 30: the row read of `ldmatrix` 8 (instruction 2219), a row of the input stage. -/
theorem acc_30 (hpre : Pre P L mem0) (h : Tile P L g t 30 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 8, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 8).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 8).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2219, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1210⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1210) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1210 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := in_addr hpre h.compute (t := t) (r := 1210) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 32: the row read of `ldmatrix` 9 (instruction 2221), a row of the input stage. -/
theorem acc_32 (hpre : Pre P L mem0) (h : Tile P L g t 32 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 9, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 9).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 9).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2221, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1211⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1211) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1211 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := in_addr hpre h.compute (t := t) (r := 1211) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 34: the row read of `ldmatrix` 10 (instruction 2222), a row of `state_acc`. -/
theorem acc_34 (hpre : Pre P L mem0) (h : Tile P L g t 34 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 10, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 10).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 10).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2222, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1212⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1212) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1212 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := acc_addr hpre h.compute (t := t) (r := 1212) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 40: the row read of `ldmatrix` 11 (instruction 2227), a row of `state_acc`. -/
theorem acc_40 (hpre : Pre P L mem0) (h : Tile P L g t 40 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 11, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 11).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 11).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2227, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1767⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1767) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1767 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := acc_addr hpre h.compute (t := t) (r := 1767) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 46: the row read of `ldmatrix` 12 (instruction 2233), a row of the input stage. -/
theorem acc_46 (hpre : Pre P L mem0) (h : Tile P L g t 46 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 12, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 12).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 12).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2233, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1261⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1261) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1261 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := in_addr hpre h.compute (t := t) (r := 1261) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 48: the row read of `ldmatrix` 13 (instruction 2235), a row of the input stage. -/
theorem acc_48 (hpre : Pre P L mem0) (h : Tile P L g t 48 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 13, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 13).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 13).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2235, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1262⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1262) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1262 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := in_addr hpre h.compute (t := t) (r := 1262) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 50: the row read of `ldmatrix` 14 (instruction 2236), a row of `state_acc`. -/
theorem acc_50 (hpre : Pre P L mem0) (h : Tile P L g t 50 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 14, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 14).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 14).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2236, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1263⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1263) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1263 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := acc_addr hpre h.compute (t := t) (r := 1263) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 56: the row read of `ldmatrix` 15 (instruction 2241), a row of `state_acc`. -/
theorem acc_56 (hpre : Pre P L mem0) (h : Tile P L g t 56 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 15, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 15).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 15).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2241, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1797⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1797) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1797 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := acc_addr hpre h.compute (t := t) (r := 1797) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 62: the row read of `ldmatrix` 16 (instruction 2247), a row of the input stage. -/
theorem acc_62 (hpre : Pre P L mem0) (h : Tile P L g t 62 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 16, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 16).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 16).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2247, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1312⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1312) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1312 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := in_addr hpre h.compute (t := t) (r := 1312) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 64: the row read of `ldmatrix` 17 (instruction 2249), a row of the input stage. -/
theorem acc_64 (hpre : Pre P L mem0) (h : Tile P L g t 64 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 17, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 17).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 17).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2249, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1313⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1313) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1313 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := in_addr hpre h.compute (t := t) (r := 1313) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 66: the row read of `ldmatrix` 18 (instruction 2250), a row of `state_acc`. -/
theorem acc_66 (hpre : Pre P L mem0) (h : Tile P L g t 66 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 18, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 18).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 18).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2250, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1314⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1314) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1314 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := acc_addr hpre h.compute (t := t) (r := 1314) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 72: the row read of `ldmatrix` 19 (instruction 2255), a row of `state_acc`. -/
theorem acc_72 (hpre : Pre P L mem0) (h : Tile P L g t 72 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 19, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 19).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 19).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2255, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1827⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1827) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1827 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := acc_addr hpre h.compute (t := t) (r := 1827) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 78: the row read of `ldmatrix` 20 (instruction 2261), a row of the input stage. -/
theorem acc_78 (hpre : Pre P L mem0) (h : Tile P L g t 78 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 20, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 20).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 20).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2261, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1363⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1363) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1363 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := in_addr hpre h.compute (t := t) (r := 1363) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 80: the row read of `ldmatrix` 21 (instruction 2263), a row of the input stage. -/
theorem acc_80 (hpre : Pre P L mem0) (h : Tile P L g t 80 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 21, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 21).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 21).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2263, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1364⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1364) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1364 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := in_addr hpre h.compute (t := t) (r := 1364) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 82: the row read of `ldmatrix` 22 (instruction 2264), a row of `state_acc`. -/
theorem acc_82 (hpre : Pre P L mem0) (h : Tile P L g t 82 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 22, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 22).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 22).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2264, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1365⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1365) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1365 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := acc_addr hpre h.compute (t := t) (r := 1365) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 88: the row read of `ldmatrix` 23 (instruction 2269), a row of `state_acc`. -/
theorem acc_88 (hpre : Pre P L mem0) (h : Tile P L g t 88 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 23, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 23).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 23).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2269, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1857⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1857) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1857 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := acc_addr hpre h.compute (t := t) (r := 1857) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 94: the row read of `ldmatrix` 24 (instruction 2275), a row of the input stage. -/
theorem acc_94 (hpre : Pre P L mem0) (h : Tile P L g t 94 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 24, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 24).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 24).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2275, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1414⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1414) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1414 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := in_addr hpre h.compute (t := t) (r := 1414) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 96: the row read of `ldmatrix` 25 (instruction 2277), a row of the input stage. -/
theorem acc_96 (hpre : Pre P L mem0) (h : Tile P L g t 96 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 25, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 25).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 25).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2277, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1415⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1415) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1415 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := in_addr hpre h.compute (t := t) (r := 1415) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 98: the row read of `ldmatrix` 26 (instruction 2278), a row of `state_acc`. -/
theorem acc_98 (hpre : Pre P L mem0) (h : Tile P L g t 98 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 26, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 26).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 26).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2278, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1416⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1416) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1416 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := acc_addr hpre h.compute (t := t) (r := 1416) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 104: the row read of `ldmatrix` 27 (instruction 2283), a row of `state_acc`. -/
theorem acc_104 (hpre : Pre P L mem0) (h : Tile P L g t 104 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 27, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 27).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 27).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2283, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1887⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1887) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1887 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := acc_addr hpre h.compute (t := t) (r := 1887) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 110: the row read of `ldmatrix` 28 (instruction 2289), a row of the input stage. -/
theorem acc_110 (hpre : Pre P L mem0) (h : Tile P L g t 110 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 28, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 28).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 28).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2289, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1465⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1465) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1465 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := in_addr hpre h.compute (t := t) (r := 1465) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 112: the row read of `ldmatrix` 29 (instruction 2291), a row of the input stage. -/
theorem acc_112 (hpre : Pre P L mem0) (h : Tile P L g t 112 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 29, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 29).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 29).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2291, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1466⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1466) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1466 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := in_addr hpre h.compute (t := t) (r := 1466) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 114: the row read of `ldmatrix` 30 (instruction 2292), a row of `state_acc`. -/
theorem acc_114 (hpre : Pre P L mem0) (h : Tile P L g t 114 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 30, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 30).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 30).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2292, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1467⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1467) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1467 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := acc_addr hpre h.compute (t := t) (r := 1467) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 120: the row read of `ldmatrix` 31 (instruction 2297), a row of `state_acc`. -/
theorem acc_120 (hpre : Pre P L mem0) (h : Tile P L g t 120 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 31, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 31).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 31).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2297, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1916⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1916) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1916 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := acc_addr hpre h.compute (t := t) (r := 1916) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 130: the row read of `ldmatrix` 32 (instruction 2309), a row of the input stage. -/
theorem acc_130 (hpre : Pre P L mem0) (h : Tile P L g t 130 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 32, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 32).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 32).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2309, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1556⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1556) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1556 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := in_addr hpre h.compute (t := t) (r := 1556) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 132: the row read of `ldmatrix` 33 (instruction 2311), a row of the input stage. -/
theorem acc_132 (hpre : Pre P L mem0) (h : Tile P L g t 132 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 33, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 33).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 33).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2311, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1561⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1561) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1561 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := in_addr hpre h.compute (t := t) (r := 1561) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 134: the row read of `ldmatrix` 34 (instruction 2313), a row of the input stage. -/
theorem acc_134 (hpre : Pre P L mem0) (h : Tile P L g t 134 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 34, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 34).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 34).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2313, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1562⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1562) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1562 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := in_addr hpre h.compute (t := t) (r := 1562) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 136: the scalar load 159 (instruction 2315), a gate logit. -/
theorem acc_136 (hpre : Pre P L mem0) (h : Tile P L g t 136 w p x)
    (hat : (code L g).AtD ⟨.load 159, w, p, x⟩ tt)
    (hc : kernel.code[(Site.load 159).pc]? = some ins)
    (hf : Fires (Site.load 159).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e =
      ⟨2315, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1948 + 36864⟩, size := 2 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1948) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1948 (by decide)] at r1
  have ⟨hal, hlo, hhi⟩ := gate_addr hpre h.compute (t := t) (c := 36864) (by decide)
  have hs := shared_lt hpre
  exact ev_scalar16 (c := 36864) hf r1 hat.2.1 (by omega) hal

/-- Position 137: the scalar load 160 (instruction 2321), a gate logit. -/
theorem acc_137 (hpre : Pre P L mem0) (h : Tile P L g t 137 w p x)
    (hat : (code L g).AtD ⟨.load 160, w, p, x⟩ tt)
    (hc : kernel.code[(Site.load 160).pc]? = some ins)
    (hf : Fires (Site.load 160).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e =
      ⟨2321, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1948 + 36880⟩, size := 2 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1948) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1948 (by decide)] at r1
  have ⟨hal, hlo, hhi⟩ := gate_addr hpre h.compute (t := t) (c := 36880) (by decide)
  have hs := shared_lt hpre
  exact ev_scalar16 (c := 36880) hf r1 hat.2.1 (by omega) hal

/-- Position 150: the row read of `ldmatrix` 35 (instruction 2460), a row of the input stage. -/
theorem acc_150 (hpre : Pre P L mem0) (h : Tile P L g t 150 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 35, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 35).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 35).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2460, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1619⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1619) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1619 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := in_addr hpre h.compute (t := t) (r := 1619) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 165: the row write of `stmatrix` 0 (instruction 2503), a row of the output stage. -/
theorem acc_165 (hpre : Pre P L mem0) {row : List (Option Byte)} (h : Tile P L g t 165 w p x)
    (hat : (code L g).AtD ⟨.matrixStoreWr 0 row, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixStoreWr 0 row).pc]? = some ins)
    (hf : Fires (Site.matrixStoreWr 0 row).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    e = ⟨2503, .wr { loc := ⟨.shared, g / L.block, regVal P g t 1672⟩, size := 16 }
      row.reduceOption⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1672) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1672 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := out_addr hpre h.compute (t := t) (r := 1672) (by decide)
  have hs := shared_lt hpre
  have hsub : tt.sub ≠ 0 := by rw [hat.2.1]; exact Nat.one_ne_zero
  have hacc : tt.acc.filterMap valueByte = row.reduceOption := by
    rw [hat.2.2.1]
    exact rowVals_bytes row
  rw [← hacc]
  exact ev_row_wr (by rw [hpre.block]) rfl rfl rfl rfl rfl r1 (by omega) h16 hsub hf

/-- Position 167: the row write of `stmatrix` 1 (instruction 2505), a row of the output stage. -/
theorem acc_167 (hpre : Pre P L mem0) {row : List (Option Byte)} (h : Tile P L g t 167 w p x)
    (hat : (code L g).AtD ⟨.matrixStoreWr 1 row, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixStoreWr 1 row).pc]? = some ins)
    (hf : Fires (Site.matrixStoreWr 1 row).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    e = ⟨2505, .wr { loc := ⟨.shared, g / L.block, regVal P g t 1677⟩, size := 16 }
      row.reduceOption⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1677) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1677 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := out_addr hpre h.compute (t := t) (r := 1677) (by decide)
  have hs := shared_lt hpre
  have hsub : tt.sub ≠ 0 := by rw [hat.2.1]; exact Nat.one_ne_zero
  have hacc : tt.acc.filterMap valueByte = row.reduceOption := by
    rw [hat.2.2.1]
    exact rowVals_bytes row
  rw [← hacc]
  exact ev_row_wr (by rw [hpre.block]) rfl rfl rfl rfl rfl r1 (by omega) h16 hsub hf

/-- Position 168: the row read of `ldmatrix` 36 (instruction 2510), a row of the input stage. -/
theorem acc_168 (hpre : Pre P L mem0) (h : Tile P L g t 168 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 36, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 36).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 36).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2510, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1682⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1682) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1682 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := in_addr hpre h.compute (t := t) (r := 1682) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 170: the scalar load 161 (instruction 2513), a decay factor. -/
theorem acc_170 (hpre : Pre P L mem0) (h : Tile P L g t 170 w p x)
    (hat : (code L g).AtD ⟨.load 161, w, p, x⟩ tt)
    (hc : kernel.code[(Site.load 161).pc]? = some ins)
    (hf : Fires (Site.load 161).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e =
      ⟨2513, .rd { loc := ⟨.shared, g / L.block, regVal P g t 2014 + 49280⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 2014) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 2014 (by decide)] at r1
  have ⟨hal, hlo, hhi⟩ := decay_addr hpre h.compute (t := t) (c := 49280) (by decide)
    (by decide) (by decide)
  have hs := shared_lt hpre
  rw [eventTmpl, memTmpl_direct_weakLoad rfl rfl rfl rfl rfl] at hf
  exact ev_scalar (wd := 32) hf r1 hat.2.1 (by omega) (by decide) hal

/-- Position 171: the scalar load 162 (instruction 2514), a decay factor. -/
theorem acc_171 (hpre : Pre P L mem0) (h : Tile P L g t 171 w p x)
    (hat : (code L g).AtD ⟨.load 162, w, p, x⟩ tt)
    (hc : kernel.code[(Site.load 162).pc]? = some ins)
    (hf : Fires (Site.load 162).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e =
      ⟨2514, .rd { loc := ⟨.shared, g / L.block, regVal P g t 2014 + 49312⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 2014) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 2014 (by decide)] at r1
  have ⟨hal, hlo, hhi⟩ := decay_addr hpre h.compute (t := t) (c := 49312) (by decide)
    (by decide) (by decide)
  have hs := shared_lt hpre
  rw [eventTmpl, memTmpl_direct_weakLoad rfl rfl rfl rfl rfl] at hf
  exact ev_scalar (wd := 32) hf r1 hat.2.1 (by omega) (by decide) hal

/-- Position 176: the row read of `ldmatrix` 37 (instruction 2520), a row of the input stage. -/
theorem acc_176 (hpre : Pre P L mem0) (h : Tile P L g t 176 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 37, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 37).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 37).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2520, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1703⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1703) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1703 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := in_addr hpre h.compute (t := t) (r := 1703) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 178: the scalar load 163 (instruction 2521), a decay factor. -/
theorem acc_178 (hpre : Pre P L mem0) (h : Tile P L g t 178 w p x)
    (hat : (code L g).AtD ⟨.load 163, w, p, x⟩ tt)
    (hc : kernel.code[(Site.load 163).pc]? = some ins)
    (hf : Fires (Site.load 163).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e =
      ⟨2521, .rd { loc := ⟨.shared, g / L.block, regVal P g t 2014 + 49344⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 2014) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 2014 (by decide)] at r1
  have ⟨hal, hlo, hhi⟩ := decay_addr hpre h.compute (t := t) (c := 49344) (by decide)
    (by decide) (by decide)
  have hs := shared_lt hpre
  rw [eventTmpl, memTmpl_direct_weakLoad rfl rfl rfl rfl rfl] at hf
  exact ev_scalar (wd := 32) hf r1 hat.2.1 (by omega) (by decide) hal

/-- Position 179: the scalar load 164 (instruction 2522), a decay factor. -/
theorem acc_179 (hpre : Pre P L mem0) (h : Tile P L g t 179 w p x)
    (hat : (code L g).AtD ⟨.load 164, w, p, x⟩ tt)
    (hc : kernel.code[(Site.load 164).pc]? = some ins)
    (hf : Fires (Site.load 164).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e =
      ⟨2522, .rd { loc := ⟨.shared, g / L.block, regVal P g t 2014 + 49376⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 2014) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 2014 (by decide)] at r1
  have ⟨hal, hlo, hhi⟩ := decay_addr hpre h.compute (t := t) (c := 49376) (by decide)
    (by decide) (by decide)
  have hs := shared_lt hpre
  rw [eventTmpl, memTmpl_direct_weakLoad rfl rfl rfl rfl rfl] at hf
  exact ev_scalar (wd := 32) hf r1 hat.2.1 (by omega) (by decide) hal

/-- Position 181: the row write of `stmatrix` 2 (instruction 2543), a row of `state_acc`. -/
theorem acc_181 (hpre : Pre P L mem0) {row : List (Option Byte)} (h : Tile P L g t 181 w p x)
    (hat : (code L g).AtD ⟨.matrixStoreWr 2 row, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixStoreWr 2 row).pc]? = some ins)
    (hf : Fires (Site.matrixStoreWr 2 row).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    e = ⟨2543, .wr { loc := ⟨.shared, g / L.block, regVal P g t 1160⟩, size := 16 }
      row.reduceOption⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1160) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1160 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := acc_addr hpre h.compute (t := t) (r := 1160) (by decide)
  have hs := shared_lt hpre
  have hsub : tt.sub ≠ 0 := by rw [hat.2.1]; exact Nat.one_ne_zero
  have hacc : tt.acc.filterMap valueByte = row.reduceOption := by
    rw [hat.2.2.1]
    exact rowVals_bytes row
  rw [← hacc]
  exact ev_row_wr (by rw [hpre.block]) rfl rfl rfl rfl rfl r1 (by omega) h16 hsub hf

/-- Position 183: the row write of `stmatrix` 3 (instruction 2564), a row of `state_acc`. -/
theorem acc_183 (hpre : Pre P L mem0) {row : List (Option Byte)} (h : Tile P L g t 183 w p x)
    (hat : (code L g).AtD ⟨.matrixStoreWr 3 row, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixStoreWr 3 row).pc]? = some ins)
    (hf : Fires (Site.matrixStoreWr 3 row).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    e = ⟨2564, .wr { loc := ⟨.shared, g / L.block, regVal P g t 1161⟩, size := 16 }
      row.reduceOption⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1161) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1161 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := acc_addr hpre h.compute (t := t) (r := 1161) (by decide)
  have hs := shared_lt hpre
  have hsub : tt.sub ≠ 0 := by rw [hat.2.1]; exact Nat.one_ne_zero
  have hacc : tt.acc.filterMap valueByte = row.reduceOption := by
    rw [hat.2.2.1]
    exact rowVals_bytes row
  rw [← hacc]
  exact ev_row_wr (by rw [hpre.block]) rfl rfl rfl rfl rfl r1 (by omega) h16 hsub hf

/-- Position 188: the row read of `ldmatrix` 38 (instruction 2570), a row of the input stage. -/
theorem acc_188 (hpre : Pre P L mem0) (h : Tile P L g t 188 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 38, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 38).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 38).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2570, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1732⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1732) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1732 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := in_addr hpre h.compute (t := t) (r := 1732) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 190: the scalar load 165 (instruction 2571), a decay factor. -/
theorem acc_190 (hpre : Pre P L mem0) (h : Tile P L g t 190 w p x)
    (hat : (code L g).AtD ⟨.load 165, w, p, x⟩ tt)
    (hc : kernel.code[(Site.load 165).pc]? = some ins)
    (hf : Fires (Site.load 165).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e =
      ⟨2571, .rd { loc := ⟨.shared, g / L.block, regVal P g t 2014 + 49408⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 2014) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 2014 (by decide)] at r1
  have ⟨hal, hlo, hhi⟩ := decay_addr hpre h.compute (t := t) (c := 49408) (by decide)
    (by decide) (by decide)
  have hs := shared_lt hpre
  rw [eventTmpl, memTmpl_direct_weakLoad rfl rfl rfl rfl rfl] at hf
  exact ev_scalar (wd := 32) hf r1 hat.2.1 (by omega) (by decide) hal

/-- Position 191: the scalar load 166 (instruction 2572), a decay factor. -/
theorem acc_191 (hpre : Pre P L mem0) (h : Tile P L g t 191 w p x)
    (hat : (code L g).AtD ⟨.load 166, w, p, x⟩ tt)
    (hc : kernel.code[(Site.load 166).pc]? = some ins)
    (hf : Fires (Site.load 166).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e =
      ⟨2572, .rd { loc := ⟨.shared, g / L.block, regVal P g t 2014 + 49440⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 2014) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 2014 (by decide)] at r1
  have ⟨hal, hlo, hhi⟩ := decay_addr hpre h.compute (t := t) (c := 49440) (by decide)
    (by decide) (by decide)
  have hs := shared_lt hpre
  rw [eventTmpl, memTmpl_direct_weakLoad rfl rfl rfl rfl rfl] at hf
  exact ev_scalar (wd := 32) hf r1 hat.2.1 (by omega) (by decide) hal

/-- Position 193: the row write of `stmatrix` 4 (instruction 2593), a row of `state_acc`. -/
theorem acc_193 (hpre : Pre P L mem0) {row : List (Option Byte)} (h : Tile P L g t 193 w p x)
    (hat : (code L g).AtD ⟨.matrixStoreWr 4 row, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixStoreWr 4 row).pc]? = some ins)
    (hf : Fires (Site.matrixStoreWr 4 row).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    e = ⟨2593, .wr { loc := ⟨.shared, g / L.block, regVal P g t 1177⟩, size := 16 }
      row.reduceOption⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1177) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1177 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := acc_addr hpre h.compute (t := t) (r := 1177) (by decide)
  have hs := shared_lt hpre
  have hsub : tt.sub ≠ 0 := by rw [hat.2.1]; exact Nat.one_ne_zero
  have hacc : tt.acc.filterMap valueByte = row.reduceOption := by
    rw [hat.2.2.1]
    exact rowVals_bytes row
  rw [← hacc]
  exact ev_row_wr (by rw [hpre.block]) rfl rfl rfl rfl rfl r1 (by omega) h16 hsub hf

/-- Position 195: the row write of `stmatrix` 5 (instruction 2614), a row of `state_acc`. -/
theorem acc_195 (hpre : Pre P L mem0) {row : List (Option Byte)} (h : Tile P L g t 195 w p x)
    (hat : (code L g).AtD ⟨.matrixStoreWr 5 row, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixStoreWr 5 row).pc]? = some ins)
    (hf : Fires (Site.matrixStoreWr 5 row).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    e = ⟨2614, .wr { loc := ⟨.shared, g / L.block, regVal P g t 1737⟩, size := 16 }
      row.reduceOption⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1737) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1737 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := acc_addr hpre h.compute (t := t) (r := 1737) (by decide)
  have hs := shared_lt hpre
  have hsub : tt.sub ≠ 0 := by rw [hat.2.1]; exact Nat.one_ne_zero
  have hacc : tt.acc.filterMap valueByte = row.reduceOption := by
    rw [hat.2.2.1]
    exact rowVals_bytes row
  rw [← hacc]
  exact ev_row_wr (by rw [hpre.block]) rfl rfl rfl rfl rfl r1 (by omega) h16 hsub hf

/-- Position 200: the row read of `ldmatrix` 39 (instruction 2620), a row of the input stage. -/
theorem acc_200 (hpre : Pre P L mem0) (h : Tile P L g t 200 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 39, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 39).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 39).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2620, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1762⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1762) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1762 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := in_addr hpre h.compute (t := t) (r := 1762) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 202: the scalar load 167 (instruction 2621), a decay factor. -/
theorem acc_202 (hpre : Pre P L mem0) (h : Tile P L g t 202 w p x)
    (hat : (code L g).AtD ⟨.load 167, w, p, x⟩ tt)
    (hc : kernel.code[(Site.load 167).pc]? = some ins)
    (hf : Fires (Site.load 167).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e =
      ⟨2621, .rd { loc := ⟨.shared, g / L.block, regVal P g t 2014 + 49472⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 2014) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 2014 (by decide)] at r1
  have ⟨hal, hlo, hhi⟩ := decay_addr hpre h.compute (t := t) (c := 49472) (by decide)
    (by decide) (by decide)
  have hs := shared_lt hpre
  rw [eventTmpl, memTmpl_direct_weakLoad rfl rfl rfl rfl rfl] at hf
  exact ev_scalar (wd := 32) hf r1 hat.2.1 (by omega) (by decide) hal

/-- Position 203: the scalar load 168 (instruction 2622), a decay factor. -/
theorem acc_203 (hpre : Pre P L mem0) (h : Tile P L g t 203 w p x)
    (hat : (code L g).AtD ⟨.load 168, w, p, x⟩ tt)
    (hc : kernel.code[(Site.load 168).pc]? = some ins)
    (hf : Fires (Site.load 168).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e =
      ⟨2622, .rd { loc := ⟨.shared, g / L.block, regVal P g t 2014 + 49504⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 2014) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 2014 (by decide)] at r1
  have ⟨hal, hlo, hhi⟩ := decay_addr hpre h.compute (t := t) (c := 49504) (by decide)
    (by decide) (by decide)
  have hs := shared_lt hpre
  rw [eventTmpl, memTmpl_direct_weakLoad rfl rfl rfl rfl rfl] at hf
  exact ev_scalar (wd := 32) hf r1 hat.2.1 (by omega) (by decide) hal

/-- Position 205: the row write of `stmatrix` 6 (instruction 2643), a row of `state_acc`. -/
theorem acc_205 (hpre : Pre P L mem0) {row : List (Option Byte)} (h : Tile P L g t 205 w p x)
    (hat : (code L g).AtD ⟨.matrixStoreWr 6 row, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixStoreWr 6 row).pc]? = some ins)
    (hf : Fires (Site.matrixStoreWr 6 row).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    e = ⟨2643, .wr { loc := ⟨.shared, g / L.block, regVal P g t 1212⟩, size := 16 }
      row.reduceOption⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1212) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1212 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := acc_addr hpre h.compute (t := t) (r := 1212) (by decide)
  have hs := shared_lt hpre
  have hsub : tt.sub ≠ 0 := by rw [hat.2.1]; exact Nat.one_ne_zero
  have hacc : tt.acc.filterMap valueByte = row.reduceOption := by
    rw [hat.2.2.1]
    exact rowVals_bytes row
  rw [← hacc]
  exact ev_row_wr (by rw [hpre.block]) rfl rfl rfl rfl rfl r1 (by omega) h16 hsub hf

/-- Position 207: the row write of `stmatrix` 7 (instruction 2664), a row of `state_acc`. -/
theorem acc_207 (hpre : Pre P L mem0) {row : List (Option Byte)} (h : Tile P L g t 207 w p x)
    (hat : (code L g).AtD ⟨.matrixStoreWr 7 row, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixStoreWr 7 row).pc]? = some ins)
    (hf : Fires (Site.matrixStoreWr 7 row).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    e = ⟨2664, .wr { loc := ⟨.shared, g / L.block, regVal P g t 1767⟩, size := 16 }
      row.reduceOption⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1767) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1767 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := acc_addr hpre h.compute (t := t) (r := 1767) (by decide)
  have hs := shared_lt hpre
  have hsub : tt.sub ≠ 0 := by rw [hat.2.1]; exact Nat.one_ne_zero
  have hacc : tt.acc.filterMap valueByte = row.reduceOption := by
    rw [hat.2.2.1]
    exact rowVals_bytes row
  rw [← hacc]
  exact ev_row_wr (by rw [hpre.block]) rfl rfl rfl rfl rfl r1 (by omega) h16 hsub hf

/-- Position 212: the row read of `ldmatrix` 40 (instruction 2670), a row of the input stage. -/
theorem acc_212 (hpre : Pre P L mem0) (h : Tile P L g t 212 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 40, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 40).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 40).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2670, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1792⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1792) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1792 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := in_addr hpre h.compute (t := t) (r := 1792) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 214: the scalar load 169 (instruction 2671), a decay factor. -/
theorem acc_214 (hpre : Pre P L mem0) (h : Tile P L g t 214 w p x)
    (hat : (code L g).AtD ⟨.load 169, w, p, x⟩ tt)
    (hc : kernel.code[(Site.load 169).pc]? = some ins)
    (hf : Fires (Site.load 169).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e =
      ⟨2671, .rd { loc := ⟨.shared, g / L.block, regVal P g t 2014 + 49536⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 2014) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 2014 (by decide)] at r1
  have ⟨hal, hlo, hhi⟩ := decay_addr hpre h.compute (t := t) (c := 49536) (by decide)
    (by decide) (by decide)
  have hs := shared_lt hpre
  rw [eventTmpl, memTmpl_direct_weakLoad rfl rfl rfl rfl rfl] at hf
  exact ev_scalar (wd := 32) hf r1 hat.2.1 (by omega) (by decide) hal

/-- Position 215: the scalar load 170 (instruction 2672), a decay factor. -/
theorem acc_215 (hpre : Pre P L mem0) (h : Tile P L g t 215 w p x)
    (hat : (code L g).AtD ⟨.load 170, w, p, x⟩ tt)
    (hc : kernel.code[(Site.load 170).pc]? = some ins)
    (hf : Fires (Site.load 170).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e =
      ⟨2672, .rd { loc := ⟨.shared, g / L.block, regVal P g t 2014 + 49568⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 2014) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 2014 (by decide)] at r1
  have ⟨hal, hlo, hhi⟩ := decay_addr hpre h.compute (t := t) (c := 49568) (by decide)
    (by decide) (by decide)
  have hs := shared_lt hpre
  rw [eventTmpl, memTmpl_direct_weakLoad rfl rfl rfl rfl rfl] at hf
  exact ev_scalar (wd := 32) hf r1 hat.2.1 (by omega) (by decide) hal

/-- Position 217: the row write of `stmatrix` 8 (instruction 2693), a row of `state_acc`. -/
theorem acc_217 (hpre : Pre P L mem0) {row : List (Option Byte)} (h : Tile P L g t 217 w p x)
    (hat : (code L g).AtD ⟨.matrixStoreWr 8 row, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixStoreWr 8 row).pc]? = some ins)
    (hf : Fires (Site.matrixStoreWr 8 row).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    e = ⟨2693, .wr { loc := ⟨.shared, g / L.block, regVal P g t 1263⟩, size := 16 }
      row.reduceOption⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1263) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1263 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := acc_addr hpre h.compute (t := t) (r := 1263) (by decide)
  have hs := shared_lt hpre
  have hsub : tt.sub ≠ 0 := by rw [hat.2.1]; exact Nat.one_ne_zero
  have hacc : tt.acc.filterMap valueByte = row.reduceOption := by
    rw [hat.2.2.1]
    exact rowVals_bytes row
  rw [← hacc]
  exact ev_row_wr (by rw [hpre.block]) rfl rfl rfl rfl rfl r1 (by omega) h16 hsub hf

/-- Position 219: the row write of `stmatrix` 9 (instruction 2714), a row of `state_acc`. -/
theorem acc_219 (hpre : Pre P L mem0) {row : List (Option Byte)} (h : Tile P L g t 219 w p x)
    (hat : (code L g).AtD ⟨.matrixStoreWr 9 row, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixStoreWr 9 row).pc]? = some ins)
    (hf : Fires (Site.matrixStoreWr 9 row).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    e = ⟨2714, .wr { loc := ⟨.shared, g / L.block, regVal P g t 1797⟩, size := 16 }
      row.reduceOption⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1797) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1797 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := acc_addr hpre h.compute (t := t) (r := 1797) (by decide)
  have hs := shared_lt hpre
  have hsub : tt.sub ≠ 0 := by rw [hat.2.1]; exact Nat.one_ne_zero
  have hacc : tt.acc.filterMap valueByte = row.reduceOption := by
    rw [hat.2.2.1]
    exact rowVals_bytes row
  rw [← hacc]
  exact ev_row_wr (by rw [hpre.block]) rfl rfl rfl rfl rfl r1 (by omega) h16 hsub hf

/-- Position 224: the row read of `ldmatrix` 41 (instruction 2720), a row of the input stage. -/
theorem acc_224 (hpre : Pre P L mem0) (h : Tile P L g t 224 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 41, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 41).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 41).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2720, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1822⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1822) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1822 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := in_addr hpre h.compute (t := t) (r := 1822) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 226: the scalar load 171 (instruction 2721), a decay factor. -/
theorem acc_226 (hpre : Pre P L mem0) (h : Tile P L g t 226 w p x)
    (hat : (code L g).AtD ⟨.load 171, w, p, x⟩ tt)
    (hc : kernel.code[(Site.load 171).pc]? = some ins)
    (hf : Fires (Site.load 171).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e =
      ⟨2721, .rd { loc := ⟨.shared, g / L.block, regVal P g t 2014 + 49600⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 2014) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 2014 (by decide)] at r1
  have ⟨hal, hlo, hhi⟩ := decay_addr hpre h.compute (t := t) (c := 49600) (by decide)
    (by decide) (by decide)
  have hs := shared_lt hpre
  rw [eventTmpl, memTmpl_direct_weakLoad rfl rfl rfl rfl rfl] at hf
  exact ev_scalar (wd := 32) hf r1 hat.2.1 (by omega) (by decide) hal

/-- Position 227: the scalar load 172 (instruction 2722), a decay factor. -/
theorem acc_227 (hpre : Pre P L mem0) (h : Tile P L g t 227 w p x)
    (hat : (code L g).AtD ⟨.load 172, w, p, x⟩ tt)
    (hc : kernel.code[(Site.load 172).pc]? = some ins)
    (hf : Fires (Site.load 172).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e =
      ⟨2722, .rd { loc := ⟨.shared, g / L.block, regVal P g t 2014 + 49632⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 2014) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 2014 (by decide)] at r1
  have ⟨hal, hlo, hhi⟩ := decay_addr hpre h.compute (t := t) (c := 49632) (by decide)
    (by decide) (by decide)
  have hs := shared_lt hpre
  rw [eventTmpl, memTmpl_direct_weakLoad rfl rfl rfl rfl rfl] at hf
  exact ev_scalar (wd := 32) hf r1 hat.2.1 (by omega) (by decide) hal

/-- Position 229: the row write of `stmatrix` 10 (instruction 2743), a row of `state_acc`. -/
theorem acc_229 (hpre : Pre P L mem0) {row : List (Option Byte)} (h : Tile P L g t 229 w p x)
    (hat : (code L g).AtD ⟨.matrixStoreWr 10 row, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixStoreWr 10 row).pc]? = some ins)
    (hf : Fires (Site.matrixStoreWr 10 row).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    e = ⟨2743, .wr { loc := ⟨.shared, g / L.block, regVal P g t 1314⟩, size := 16 }
      row.reduceOption⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1314) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1314 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := acc_addr hpre h.compute (t := t) (r := 1314) (by decide)
  have hs := shared_lt hpre
  have hsub : tt.sub ≠ 0 := by rw [hat.2.1]; exact Nat.one_ne_zero
  have hacc : tt.acc.filterMap valueByte = row.reduceOption := by
    rw [hat.2.2.1]
    exact rowVals_bytes row
  rw [← hacc]
  exact ev_row_wr (by rw [hpre.block]) rfl rfl rfl rfl rfl r1 (by omega) h16 hsub hf

/-- Position 231: the row write of `stmatrix` 11 (instruction 2764), a row of `state_acc`. -/
theorem acc_231 (hpre : Pre P L mem0) {row : List (Option Byte)} (h : Tile P L g t 231 w p x)
    (hat : (code L g).AtD ⟨.matrixStoreWr 11 row, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixStoreWr 11 row).pc]? = some ins)
    (hf : Fires (Site.matrixStoreWr 11 row).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    e = ⟨2764, .wr { loc := ⟨.shared, g / L.block, regVal P g t 1827⟩, size := 16 }
      row.reduceOption⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1827) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1827 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := acc_addr hpre h.compute (t := t) (r := 1827) (by decide)
  have hs := shared_lt hpre
  have hsub : tt.sub ≠ 0 := by rw [hat.2.1]; exact Nat.one_ne_zero
  have hacc : tt.acc.filterMap valueByte = row.reduceOption := by
    rw [hat.2.2.1]
    exact rowVals_bytes row
  rw [← hacc]
  exact ev_row_wr (by rw [hpre.block]) rfl rfl rfl rfl rfl r1 (by omega) h16 hsub hf

/-- Position 236: the row read of `ldmatrix` 42 (instruction 2770), a row of the input stage. -/
theorem acc_236 (hpre : Pre P L mem0) (h : Tile P L g t 236 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 42, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 42).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 42).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2770, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1852⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1852) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1852 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := in_addr hpre h.compute (t := t) (r := 1852) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 238: the scalar load 173 (instruction 2771), a decay factor. -/
theorem acc_238 (hpre : Pre P L mem0) (h : Tile P L g t 238 w p x)
    (hat : (code L g).AtD ⟨.load 173, w, p, x⟩ tt)
    (hc : kernel.code[(Site.load 173).pc]? = some ins)
    (hf : Fires (Site.load 173).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e =
      ⟨2771, .rd { loc := ⟨.shared, g / L.block, regVal P g t 2014 + 49664⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 2014) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 2014 (by decide)] at r1
  have ⟨hal, hlo, hhi⟩ := decay_addr hpre h.compute (t := t) (c := 49664) (by decide)
    (by decide) (by decide)
  have hs := shared_lt hpre
  rw [eventTmpl, memTmpl_direct_weakLoad rfl rfl rfl rfl rfl] at hf
  exact ev_scalar (wd := 32) hf r1 hat.2.1 (by omega) (by decide) hal

/-- Position 239: the scalar load 174 (instruction 2772), a decay factor. -/
theorem acc_239 (hpre : Pre P L mem0) (h : Tile P L g t 239 w p x)
    (hat : (code L g).AtD ⟨.load 174, w, p, x⟩ tt)
    (hc : kernel.code[(Site.load 174).pc]? = some ins)
    (hf : Fires (Site.load 174).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e =
      ⟨2772, .rd { loc := ⟨.shared, g / L.block, regVal P g t 2014 + 49696⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 2014) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 2014 (by decide)] at r1
  have ⟨hal, hlo, hhi⟩ := decay_addr hpre h.compute (t := t) (c := 49696) (by decide)
    (by decide) (by decide)
  have hs := shared_lt hpre
  rw [eventTmpl, memTmpl_direct_weakLoad rfl rfl rfl rfl rfl] at hf
  exact ev_scalar (wd := 32) hf r1 hat.2.1 (by omega) (by decide) hal

/-- Position 241: the row write of `stmatrix` 12 (instruction 2793), a row of `state_acc`. -/
theorem acc_241 (hpre : Pre P L mem0) {row : List (Option Byte)} (h : Tile P L g t 241 w p x)
    (hat : (code L g).AtD ⟨.matrixStoreWr 12 row, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixStoreWr 12 row).pc]? = some ins)
    (hf : Fires (Site.matrixStoreWr 12 row).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    e = ⟨2793, .wr { loc := ⟨.shared, g / L.block, regVal P g t 1365⟩, size := 16 }
      row.reduceOption⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1365) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1365 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := acc_addr hpre h.compute (t := t) (r := 1365) (by decide)
  have hs := shared_lt hpre
  have hsub : tt.sub ≠ 0 := by rw [hat.2.1]; exact Nat.one_ne_zero
  have hacc : tt.acc.filterMap valueByte = row.reduceOption := by
    rw [hat.2.2.1]
    exact rowVals_bytes row
  rw [← hacc]
  exact ev_row_wr (by rw [hpre.block]) rfl rfl rfl rfl rfl r1 (by omega) h16 hsub hf

/-- Position 243: the row write of `stmatrix` 13 (instruction 2814), a row of `state_acc`. -/
theorem acc_243 (hpre : Pre P L mem0) {row : List (Option Byte)} (h : Tile P L g t 243 w p x)
    (hat : (code L g).AtD ⟨.matrixStoreWr 13 row, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixStoreWr 13 row).pc]? = some ins)
    (hf : Fires (Site.matrixStoreWr 13 row).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    e = ⟨2814, .wr { loc := ⟨.shared, g / L.block, regVal P g t 1857⟩, size := 16 }
      row.reduceOption⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1857) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1857 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := acc_addr hpre h.compute (t := t) (r := 1857) (by decide)
  have hs := shared_lt hpre
  have hsub : tt.sub ≠ 0 := by rw [hat.2.1]; exact Nat.one_ne_zero
  have hacc : tt.acc.filterMap valueByte = row.reduceOption := by
    rw [hat.2.2.1]
    exact rowVals_bytes row
  rw [← hacc]
  exact ev_row_wr (by rw [hpre.block]) rfl rfl rfl rfl rfl r1 (by omega) h16 hsub hf

/-- Position 248: the row read of `ldmatrix` 43 (instruction 2820), a row of the input stage. -/
theorem acc_248 (hpre : Pre P L mem0) (h : Tile P L g t 248 w p x)
    (hat : (code L g).AtD ⟨.matrixLoad 43, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixLoad 43).pc]? = some ins)
    (hf : Fires (Site.matrixLoad 43).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e = ⟨2820, .rd { loc := ⟨.shared, g / L.block, regVal P g t 1882⟩, size := 16 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1882) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1882 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := in_addr hpre h.compute (t := t) (r := 1882) (by decide)
  have hs := shared_lt hpre
  exact ev_row_rd (by rw [hpre.block]) rfl rfl rfl rfl rfl rfl r1 (by omega) h16 hat.2.1 hf

/-- Position 250: the scalar load 175 (instruction 2821), a decay factor. -/
theorem acc_250 (hpre : Pre P L mem0) (h : Tile P L g t 250 w p x)
    (hat : (code L g).AtD ⟨.load 175, w, p, x⟩ tt)
    (hc : kernel.code[(Site.load 175).pc]? = some ins)
    (hf : Fires (Site.load 175).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e =
      ⟨2821, .rd { loc := ⟨.shared, g / L.block, regVal P g t 2014 + 49728⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 2014) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 2014 (by decide)] at r1
  have ⟨hal, hlo, hhi⟩ := decay_addr hpre h.compute (t := t) (c := 49728) (by decide)
    (by decide) (by decide)
  have hs := shared_lt hpre
  rw [eventTmpl, memTmpl_direct_weakLoad rfl rfl rfl rfl rfl] at hf
  exact ev_scalar (wd := 32) hf r1 hat.2.1 (by omega) (by decide) hal

/-- Position 251: the scalar load 176 (instruction 2822), a decay factor. -/
theorem acc_251 (hpre : Pre P L mem0) (h : Tile P L g t 251 w p x)
    (hat : (code L g).AtD ⟨.load 176, w, p, x⟩ tt)
    (hc : kernel.code[(Site.load 176).pc]? = some ins)
    (hf : Fires (Site.load 176).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ bs, e =
      ⟨2822, .rd { loc := ⟨.shared, g / L.block, regVal P g t 2014 + 49760⟩, size := 4 } bs⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 2014) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 2014 (by decide)] at r1
  have ⟨hal, hlo, hhi⟩ := decay_addr hpre h.compute (t := t) (c := 49760) (by decide)
    (by decide) (by decide)
  have hs := shared_lt hpre
  rw [eventTmpl, memTmpl_direct_weakLoad rfl rfl rfl rfl rfl] at hf
  exact ev_scalar (wd := 32) hf r1 hat.2.1 (by omega) (by decide) hal

/-- Position 253: the row write of `stmatrix` 14 (instruction 2843), a row of `state_acc`. -/
theorem acc_253 (hpre : Pre P L mem0) {row : List (Option Byte)} (h : Tile P L g t 253 w p x)
    (hat : (code L g).AtD ⟨.matrixStoreWr 14 row, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixStoreWr 14 row).pc]? = some ins)
    (hf : Fires (Site.matrixStoreWr 14 row).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    e = ⟨2843, .wr { loc := ⟨.shared, g / L.block, regVal P g t 1416⟩, size := 16 }
      row.reduceOption⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1416) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1416 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := acc_addr hpre h.compute (t := t) (r := 1416) (by decide)
  have hs := shared_lt hpre
  have hsub : tt.sub ≠ 0 := by rw [hat.2.1]; exact Nat.one_ne_zero
  have hacc : tt.acc.filterMap valueByte = row.reduceOption := by
    rw [hat.2.2.1]
    exact rowVals_bytes row
  rw [← hacc]
  exact ev_row_wr (by rw [hpre.block]) rfl rfl rfl rfl rfl r1 (by omega) h16 hsub hf

/-- Position 255: the row write of `stmatrix` 15 (instruction 2864), a row of `state_acc`. -/
theorem acc_255 (hpre : Pre P L mem0) {row : List (Option Byte)} (h : Tile P L g t 255 w p x)
    (hat : (code L g).AtD ⟨.matrixStoreWr 15 row, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixStoreWr 15 row).pc]? = some ins)
    (hf : Fires (Site.matrixStoreWr 15 row).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    e = ⟨2864, .wr { loc := ⟨.shared, g / L.block, regVal P g t 1887⟩, size := 16 }
      row.reduceOption⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1887) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1887 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := acc_addr hpre h.compute (t := t) (r := 1887) (by decide)
  have hs := shared_lt hpre
  have hsub : tt.sub ≠ 0 := by rw [hat.2.1]; exact Nat.one_ne_zero
  have hacc : tt.acc.filterMap valueByte = row.reduceOption := by
    rw [hat.2.2.1]
    exact rowVals_bytes row
  rw [← hacc]
  exact ev_row_wr (by rw [hpre.block]) rfl rfl rfl rfl rfl r1 (by omega) h16 hsub hf

/-- Position 261: the row write of `stmatrix` 16 (instruction 2889), a row of `state_acc`. -/
theorem acc_261 (hpre : Pre P L mem0) {row : List (Option Byte)} (h : Tile P L g t 261 w p x)
    (hat : (code L g).AtD ⟨.matrixStoreWr 16 row, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixStoreWr 16 row).pc]? = some ins)
    (hf : Fires (Site.matrixStoreWr 16 row).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    e = ⟨2889, .wr { loc := ⟨.shared, g / L.block, regVal P g t 1467⟩, size := 16 }
      row.reduceOption⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1467) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1467 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := acc_addr hpre h.compute (t := t) (r := 1467) (by decide)
  have hs := shared_lt hpre
  have hsub : tt.sub ≠ 0 := by rw [hat.2.1]; exact Nat.one_ne_zero
  have hacc : tt.acc.filterMap valueByte = row.reduceOption := by
    rw [hat.2.2.1]
    exact rowVals_bytes row
  rw [← hacc]
  exact ev_row_wr (by rw [hpre.block]) rfl rfl rfl rfl rfl r1 (by omega) h16 hsub hf

/-- Position 263: the row write of `stmatrix` 17 (instruction 2910), a row of `state_acc`. -/
theorem acc_263 (hpre : Pre P L mem0) {row : List (Option Byte)} (h : Tile P L g t 263 w p x)
    (hat : (code L g).AtD ⟨.matrixStoreWr 17 row, w, p, x⟩ tt)
    (hc : kernel.code[(Site.matrixStoreWr 17 row).pc]? = some ins)
    (hf : Fires (Site.matrixStoreWr 17 row).pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    e = ⟨2910, .wr { loc := ⟨.shared, g / L.block, regVal P g t 1916⟩, size := 16 }
      row.reduceOption⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1916) (by lit_mem) (n := 32) rfl
  dsimp only at r1
  rw [h.regs 1916 (by decide)] at r1
  have ⟨h16, hlo, hhi⟩ := acc_addr hpre h.compute (t := t) (r := 1916) (by decide)
  have hs := shared_lt hpre
  have hsub : tt.sub ≠ 0 := by rw [hat.2.1]; exact Nat.one_ne_zero
  have hacc : tt.acc.filterMap valueByte = row.reduceOption := by
    rw [hat.2.2.1]
    exact rowVals_bytes row
  rw [← hacc]
  exact ev_row_wr (by rw [hpre.block]) rfl rfl rfl rfl rfl r1 (by omega) h16 hsub hf

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute

end
end

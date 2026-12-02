-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashKdaFwd.Proof.Ref.Thread_Sound
import Kernels.FlashKdaFwd.Proof.Ref.ParamNamesObjects
public import Kernels.FlashKdaFwd.Proof.Ref.ParamBridge
public import Kernels.FlashKdaFwd.Proof.Ref.Chain
public import Kernels.FlashKdaFwd.Proof.Ref.TensorLoad
import Lemmas.V5.Core.Values
import Lemmas.V5.Domain.Ops
import Lemmas.V5.Domain.Trace
public import Kernels.FlashKdaFwd.Proof.Ref.Startup_Inv
public import Lemmas.Hw.Cluster.Unit
public import Kernels.FlashKdaFwd.Proof.Ref.StartupTransitions
public import Kernels.FlashKdaFwd.Proof.Ref.StoreTransitions
import Kernels.FlashKdaFwd.Proof.Ref.TransitionEquationsV5
import Kernels.FlashKdaFwd.Proof.Ref.InstructionLookup
import Kernels.FlashKdaFwd.Proof.Cert.Shard0
import Kernels.FlashKdaFwd.Proof.Cert.Shard1
import Kernels.FlashKdaFwd.Proof.Cert.Shard2
import Kernels.FlashKdaFwd.Proof.Cert.Shard3
import Kernels.FlashKdaFwd.Proof.Cert.Shard4
import Kernels.FlashKdaFwd.Proof.Cert.Shard5
import Kernels.FlashKdaFwd.Proof.Cert.Shard6
import Kernels.FlashKdaFwd.Proof.Cert.Shard7
import Kernels.FlashKdaFwd.Proof.Ref.Kinds_Fires
import Lemmas.V5.Core.Exec
public import Kernels.FlashKdaFwd.Proof.Protocol.UnionClass
public import Lemmas.Hw.Async.BulkCommitted

open PTX.V5 (okPoll arrivesOn arrivals okPoll_wait arrivesOn_arrive)
open PTX.V5.Core (b32 readBits_b32 mbarLoc_b32 mbarClusterLoc_b32 effAddr_b32)
open PTX.V5.Domain (mbarClusterLoc_ptr)

/-! # Store phase state, event shapes and trace facts -/

section

public section

/-! # Store phase: the ledger and the entry condition

The store phase is the loop of the store warp (thread indices 160 to 191 of a block) over the
tiles of its sequence, instructions 2945 to 3112. Its entry is the state at the site `bar_5`
(instruction 1402, a `bar.sync 0` that every thread executes), before that barrier's event: the
transition of `bar_5` leads a thread of the store warp into the phase or, when it is not the
elected lane or its sequence is empty, directly to the phase's exit.

This file states what the phase needs from the phases before it:

* `Keep P g d`: the registers the phase inherits, in closed form (`W n` is the 64-bit word of
  the number `n`): the thread index, the length and the number of tiles of the thread's
  sequence, the cluster rank, the election flag of instruction 312 and the first token of the
  sequence. The phase writes none of them, so they also hold at its exit;
* `Entry P g d`: `Keep` at the site `bar_5`;
* `Led`, `ledOf`: the **ledger** of the phase, counts of the thread's earlier events by the
  classes the protocol and safety contracts count: `bar.sync 0`, successful polls of the state
  mbarrier of the block (`stateBar`), successful polls of each of the two "store full"
  mbarriers (`fullBar`), arrivals on each of the two "store empty" mbarriers (`emptyBar`),
  tensor stores, bulk-group commits, bulk-group waits, and writes of global memory;
* `ledEntry`: the ledger at the entry: five `bar.sync 0` (instructions 85, 110, 379, 620 and
  621), one successful poll of the state mbarrier (instruction 384, the exit of the startup
  phase) and no event of the other classes;
* `In`: the two together, before the thread's event `k`. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Store
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section

/-- The state mbarrier of the thread's block (the layout's `Bar.state`): every thread polls it
once, successfully, at the end of the startup phase. -/
@[expose]
def stateBar (P : Params) (g : Nat) : Loc := ⟨.shared, cta g, P.sharedBase + 98384⟩

/-- The "store full" mbarrier of output stage `o` of the thread's block (the layout's
`Bar.storeFull o`): the store leader polls it before it stores the stage. -/
@[expose]
def fullBar (P : Params) (g o : Nat) : Loc := ⟨.shared, cta g, P.sharedBase + 98352 + 8 * o⟩

/-- The "store empty" mbarrier of output stage `o` of the thread's block (the layout's
`Bar.storeEmpty o`): the store leader arrives on it after the stage is stored. -/
@[expose]
def emptyBar (P : Params) (g o : Nat) : Loc := ⟨.shared, cta g, P.sharedBase + 98368 + 8 * o⟩

/-- Whether an event is the issue of a tensor store, a bulk-group commit, a bulk-group wait, a
write of global memory. -/
@[expose]
def isTStore (e : Event) : Bool := match e.kind with | .tensorStore .. => true | _ => false
@[expose]
def isCommit (e : Event) : Bool := match e.kind with | .bulkCommit => true | _ => false
@[expose]
def isBWait (e : Event) : Bool := match e.kind with | .bulkWait .. => true | _ => false
@[expose]
def isGWrite (e : Event) : Bool :=
  match e.kind with
  | .wr a _ => decide (a.loc.space = .global)
  | _ => false

/-- Counts of the classes of events the store phase accounts for. -/
structure Led where
  /-- `bar.sync 0` events. -/
  bars : Nat
  /-- Successful polls of the state mbarrier. -/
  pollS : Nat
  /-- Successful polls of the "store full" mbarrier of stage 0, of stage 1. -/
  pollF0 : Nat
  pollF1 : Nat
  /-- Arrivals on the "store empty" mbarrier of stage 0, of stage 1. -/
  arrE0 : Nat
  arrE1 : Nat
  /-- Tensor store issues. -/
  tstores : Nat
  /-- Bulk-group commits. -/
  commits : Nat
  /-- Bulk-group waits. -/
  waits : Nat
  /-- Writes of global memory. -/
  gstores : Nat
@[expose] section
deriving instance DecidableEq for Led
end

/-- The ledger of a list of events of thread `g`. -/
@[expose]
def ledOf (P : Params) (g : Nat) (es : List Event) : Led :=
  ⟨es.countP (Execution.isBarId 0), okPolls (stateBar P g) es, okPolls (fullBar P g 0) es,
    okPolls (fullBar P g 1) es, arrivals (emptyBar P g 0) es, arrivals (emptyBar P g 1) es,
    es.countP isTStore, es.countP isCommit, es.countP isBWait, es.countP isGWrite⟩

/-- **The registers the store phase inherits and keeps**, for a thread of the store warp:
`%r1` (the thread index), `%r8` and `%r9` (the length of the thread's sequence and its number
of tiles), `%r46` (`%cluster_ctarank`), `%r180` (the flag of the election at instruction 312: 1
in lane 0) and `%rd2` (the first token of the sequence, entry `seq` of the offsets array, a
64-bit word). -/
structure Keep (P : Params) (g : Nat) (d : D) : Prop where
  store : warp g = 5
  tid : d.w 307 = W (tid g)
  len : d.w 314 = W (P.length (seqOf P g))
  tiles : d.w 315 = W (tiles (P.length (seqOf P g)))
  rank : d.w 352 = W 0
  elected : d.w 486 = W (if lane g = 0 then 1 else 0)
  first : d.w 2248 = W (firstToken P.length (seqOf P g))

/-- **The state at the entry of the store phase**: the site `bar_5` (instruction 1402), before
its event, for a thread of the store warp. -/
structure Entry (P : Params) (g : Nat) (d : D) : Prop where
  site : d.site = .bar 5
  keep : Keep P g d

/-- The ledger at the entry: five `bar.sync 0`, one successful poll of the state mbarrier,
nothing else of the phase's classes (a thread of the store warp polls and arrives on no
mbarrier of the store pipeline, issues no tensor store and writes no global byte before the
phase). -/
@[expose]
def ledEntry : Led := ⟨5, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩

variable (P : Params) (X : Execution) (g : Nat)

/-- **The entry condition of the store phase** before the thread's event `k`. -/
@[expose]
def In (k : Nat) (d : D) : Prop :=
  Entry P g d ∧ ledOf P g ((X.tr g).take k) = ledEntry

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Store

end

public section

/-! # Store phase: positions, the invariant and the exit condition

The store leader (lane 0 of the store warp, thread index 160 of its block) runs one iteration
of the tile loop per tile `t` of its sequence (`t < tiles len`, `len` the sequence's length):

* it polls the "store full" mbarrier of output stage `t % 2` with parity `t / 2 % 2` until the
  poll succeeds (`Pos.wait`);
* a **full tile** (`16 * t + 16 ≤ len`) is written with 16 tensor stores through the tensor map
  `tma_store_out` (`Pos.ts t i`, one per block of 8 features) and a bulk-group commit
  (`Pos.commit`);
* a **partial tile** is written row by row (`row < len - 16 * t`) and, in a row, in 16 chunks
  of 8 features (`c < 16`): one vector load of four 32-bit words from the stage buffer (four
  element reads: `Pos.ld0` to `Pos.ld3`, which carry the values already read, as the machine's
  sites do) and eight 16-bit stores to the output array (`Pos.gst t row c j`);
* then it waits for its bulk group (`Pos.bwait`) and arrives on the "store empty" mbarrier of
  the stage (`Pos.arrive`).

A position is a site together with the ghost indices `t`, `row`, `c` of the loops; `Pos.entry`
is the entry of the phase (the site `bar_5`), which every thread of the store warp passes.

* `AtPos P g pos d`: the registers of the state `d` at the position, in closed form. `Tile`
  holds the registers of the tile loop: `%r20` (the number of tiles), `%r1805` (the tokens
  left, `len - 16 * t`), `%r1806` (`t`), `%r1807` (the poll parity), `%r1808` (the stage) and
  the fifteen feature coordinates `8, 16, …, 120` (`%r779` to `%r808`: products with the stride
  word of the tensor-map object, which the launch precondition fixes to 1).
* `led len pos`: the ledger before the position (`Interface.lean`), a function of the
  position.
* `Inv`, `Exit`, `Out`: the invariant before a thread's event, the state at the phase's exit
  (the site `bar_7`, instruction 3113) and the exit condition with its ledger. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Store
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section

/-- A position of the store phase: a site with the ghost loop indices (tile `t`, row `row` and
chunk `c` of a partial tile) and, inside a vector load, the elements already read. -/
inductive Pos where
  | entry
  | wait (t : Nat)
  | ts (t : Nat) (i : Fin 16)
  | commit (t : Nat)
  | ld0 (t row c : Nat)
  | ld1 (t row c : Nat) (v0 : Value)
  | ld2 (t row c : Nat) (v0 v1 : Value)
  | ld3 (t row c : Nat) (v0 v1 v2 : Value)
  | gst (t row c : Nat) (j : Fin 8)
  | bwait (t : Nat)
  | arrive (t : Nat)

/-- The site of a position. -/
@[expose]
def Pos.site : Pos → Site
  | .entry => .bar 5
  | .wait _ => .mbarWait 9
  | .ts _ i => .tensorCopy ⟨226 + i.val, by have := i.isLt; omega⟩
  | .commit _ => .bulkCommit 0
  | .ld0 .. => .load 177
  | .ld1 _ _ _ v0 => .loadEl1 0 v0
  | .ld2 _ _ _ v0 v1 => .loadEl2 0 v0 v1
  | .ld3 _ _ _ v0 v1 v2 => .loadEl3 0 v0 v1 v2
  | .gst _ _ _ j => .store ⟨10 + j.val, by have := j.isLt; omega⟩
  | .bwait _ => .bulkWait 0
  | .arrive _ => .mbarArrive 6

/-- The fifteen feature coordinates `8 * i` of the tensor stores 1 to 15 (`%r779`, `%r782`, …,
`%r808`). -/
@[expose]
def Mult (d : D) : Prop :=
  d.w 1085 = W 8 ∧ d.w 1088 = W 16 ∧ d.w 1090 = W 24 ∧ d.w 1092 = W 32 ∧ d.w 1094 = W 40 ∧
  d.w 1096 = W 48 ∧ d.w 1098 = W 56 ∧ d.w 1100 = W 64 ∧ d.w 1102 = W 72 ∧ d.w 1104 = W 80 ∧
  d.w 1106 = W 88 ∧ d.w 1108 = W 96 ∧ d.w 1110 = W 104 ∧ d.w 1112 = W 112 ∧ d.w 1114 = W 120

/-- **The registers of the tile loop** in iteration `t`, for the store leader: `%r20` (the
number of tiles), `%r1805` (the tokens left), `%r1806` (the tile), `%r1807` (the parity of the
next poll), `%r1808` (the output stage), and the feature coordinates. -/
@[expose]
def Tile (P : Params) (g t : Nat) (d : D) : Prop :=
  lane g = 0 ∧ t < tiles (P.length (seqOf P g)) ∧
  d.w 326 = W (tiles (P.length (seqOf P g))) ∧ d.w 2111 = W (P.length (seqOf P g) - 16 * t) ∧
  d.w 2112 = W t ∧ d.w 2113 = W (t / 2 % 2) ∧ d.w 2114 = W (t % 2) ∧ Mult d

/-- The register that holds the shared source address of tensor store `i` of a full tile
(`%r775`, `%r778`, …, `%r807`). -/
@[expose]
def tsSrc (i : Nat) : Nat :=
  [1081, 1084, 1087, 1089, 1091, 1093, 1095, 1097, 1099, 1101, 1103, 1105, 1107, 1109, 1111,
    1113].getD i 0

/-- The register that holds the feature coordinate of tensor store `i` (`%r776`, then the
fifteen registers of `Mult`). -/
@[expose]
def tsCoord (i : Nat) : Nat :=
  [1082, 1085, 1088, 1090, 1092, 1094, 1096, 1098, 1100, 1102, 1104, 1106, 1108, 1110, 1112,
    1114].getD i 0

/-- **A row of a partial tile** `t`, at chunk `c` of row `row`: the tile is partial, the row
counter `%r1809`, the shared address of the chunk `%r1810` (stage buffer `t % 2`, row `row`,
features `8 * c` to `8 * c + 7`: 16 bytes at offset `86912 + 4096 * (t % 2) + 16 * row +
256 * c` of the block's window), the feature counter `%r1811`, and `%rd1168`: the address of
feature `8 * c + 4` of the output row of token `16 * t + row` (the eight stores address it with
displacements `-8` to `6`). -/
@[expose]
def Row (P : Params) (g t row c : Nat) (d : D) : Prop :=
  P.length (seqOf P g) < 16 * t + 16 ∧ row < P.length (seqOf P g) - 16 * t ∧ c < 16 ∧
  d.w 2115 = W row ∧
  d.w 2116 = W (P.sharedBase + 4096 * (t % 2) + 16 * row + 86912 + 256 * c) ∧
  d.w 2117 = W (8 * c) ∧
  d.w 3414 = W (P.outputBase + 256 * ((firstToken P.length (seqOf P g) + (16 * t + row)) *
    P.heads + headOf P g) + 16 * c + 8)

/-- **The registers at a position**, in closed form. -/
@[expose]
def AtPos (P : Params) (g : Nat) : Pos → D → Prop
  | .entry, _ => True
  | .wait t, d => Tile P g t d ∧ d.w 1074 = W (P.sharedBase + 8 * (t % 2) + 98352) ∧
      d.w 1076 = W (8 * (t % 2))
  | .ts t i, d => Tile P g t d ∧ 16 * t + 16 ≤ P.length (seqOf P g) ∧
      d.w 1083 = W (16 * t + firstToken P.length (seqOf P g)) ∧ d.w 1086 = W (headOf P g) ∧
      d.w 1117 = W (P.sharedBase + 4096 * (t % 2)) ∧ d.w 1082 = W 0 ∧
      d.w (tsSrc i.val) = W (P.sharedBase + 4096 * (t % 2) + 86912 + 256 * i.val)
  | .commit t, d => Tile P g t d ∧ 16 * t + 16 ≤ P.length (seqOf P g)
  | .ld0 t row c, d => Tile P g t d ∧ Row P g t row c d
  | .ld1 t row c _, d => Tile P g t d ∧ Row P g t row c d
  | .ld2 t row c _ _, d => Tile P g t d ∧ Row P g t row c d
  | .ld3 t row c _ _ _, d => Tile P g t d ∧ Row P g t row c d
  | .gst t row c _, d => Tile P g t d ∧ Row P g t row c d
  | .bwait t, d => Tile P g t d ∧ d.p 66 = true
  | .arrive t, d => Tile P g t d ∧
      d.x 3436 = .ptr 32 false (.shared (cta g) (cta g))
        (W (P.sharedBase + 8 * (t % 2) + 98368))

/-- **The reference invariant of a state at a position.** -/
structure RefAt (P : Params) (g : Nat) (pos : Pos) (d : D) : Prop where
  site : d.site = pos.site
  keep : Keep P g d
  pos : AtPos P g pos d

/-- **The state at the exit of the store phase**: the site `bar_7` (instruction 3113, a
`bar.sync 0`), before its event, for a thread of the store warp: the inherited registers,
`%r1736` (the thread index, read again) and `%p77` (the thread is not a compute thread). -/
structure Exit (P : Params) (g : Nat) (d : D) : Prop where
  site : d.site = .bar 7
  keep : Keep P g d
  tid' : d.w 2042 = W (tid g)
  role : d.p 77 = true

/-! ### The ledger -/

instance : Add Led := ⟨fun a b =>
  ⟨a.bars + b.bars, a.pollS + b.pollS, a.pollF0 + b.pollF0, a.pollF1 + b.pollF1,
    a.arrE0 + b.arrE0, a.arrE1 + b.arrE1, a.tstores + b.tstores, a.commits + b.commits,
    a.waits + b.waits, a.gstores + b.gstores⟩⟩

theorem Led.add_def (a b : Led) : a + b =
    ⟨a.bars + b.bars, a.pollS + b.pollS, a.pollF0 + b.pollF0, a.pollF1 + b.pollF1,
      a.arrE0 + b.arrE0, a.arrE1 + b.arrE1, a.tstores + b.tstores, a.commits + b.commits,
      a.waits + b.waits, a.gstores + b.gstores⟩ := rfl

/-- The ledger of one event of thread `g`. -/
@[expose]
def ledEv (P : Params) (g : Nat) (e : Event) : Led :=
  ⟨if Execution.isBarId 0 e then 1 else 0, if okPoll (stateBar P g) e then 1 else 0,
    if okPoll (fullBar P g 0) e then 1 else 0, if okPoll (fullBar P g 1) e then 1 else 0,
    if arrivesOn (emptyBar P g 0) e then 1 else 0, if arrivesOn (emptyBar P g 1) e then 1 else 0,
    if isTStore e then 1 else 0, if isCommit e then 1 else 0, if isBWait e then 1 else 0,
    if isGWrite e then 1 else 0⟩

/-- The ledger of the store leader after the poll of tile `t` succeeded, with `ts` tensor
stores, `cm` commits, `wt` bulk-group waits and `gs` global writes made: six `bar.sync 0`, the
poll of the state mbarrier, the polls of the tiles `0` to `t` (the even tiles poll the "store
full" mbarrier of stage 0, the odd ones that of stage 1) and the arrivals of the tiles before
`t`. -/
@[expose]
def ledIn (t ts cm wt gs : Nat) : Led :=
  ⟨6, 1, (t + 2) / 2, (t + 1) / 2, (t + 1) / 2, t / 2, ts, cm, wt, gs⟩

/-- **The ledger before a position** (`len`: the length of the thread's sequence). The tiles
before `t` are full: each made 16 tensor stores, one commit and one bulk-group wait. -/
@[expose]
def led (len : Nat) : Pos → Led
  | .entry => ledEntry
  | .wait t => ⟨6, 1, (t + 1) / 2, t / 2, (t + 1) / 2, t / 2, 16 * t, t, t, 0⟩
  | .ts t i => ledIn t (16 * t + i.val) t t 0
  | .commit t => ledIn t (16 * t + 16) t t 0
  | .ld0 t row c => ledIn t (16 * t) t t (8 * (16 * row + c))
  | .ld1 t row c _ => ledIn t (16 * t) t t (8 * (16 * row + c))
  | .ld2 t row c _ _ => ledIn t (16 * t) t t (8 * (16 * row + c))
  | .ld3 t row c _ _ _ => ledIn t (16 * t) t t (8 * (16 * row + c))
  | .gst t row c j => ledIn t (16 * t) t t (8 * (16 * row + c) + j.val)
  | .bwait t => if 16 * t + 16 ≤ len then ledIn t (16 * t + 16) (t + 1) t 0
      else ledIn t (16 * t) t t (128 * (len - 16 * t))
  | .arrive t => if 16 * t + 16 ≤ len then ledIn t (16 * t + 16) (t + 1) (t + 1) 0
      else ledIn t (16 * t) t (t + 1) (128 * (len - 16 * t))

/-- **The ledger at the exit**: the store leader of a sequence of `len ≥ 1` tokens, with
`n = tiles len` tiles, has polled and arrived once per tile, stored the `len / 16` full tiles
by tensor stores and the `len % 16` rows of a partial last tile by `128` global writes each;
every other thread of the store warp (and the leader of an empty sequence) made only the sixth
`bar.sync 0`. -/
@[expose]
def ledExit (P : Params) (g : Nat) : Led :=
  if lane g = 0 ∧ 1 ≤ P.length (seqOf P g) then
    ⟨6, 1, (tiles (P.length (seqOf P g)) + 1) / 2, tiles (P.length (seqOf P g)) / 2,
      (tiles (P.length (seqOf P g)) + 1) / 2, tiles (P.length (seqOf P g)) / 2,
      16 * (P.length (seqOf P g) / 16), P.length (seqOf P g) / 16,
      tiles (P.length (seqOf P g)), 128 * (P.length (seqOf P g) % 16)⟩
  else ⟨6, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩

variable (P : Params) (X : Execution) (g : Nat)

/-- **The invariant of the store phase** before the thread's event `k`. -/
@[expose]
def Inv (k : Nat) (d : D) : Prop :=
  ∃ pos, RefAt P g pos d ∧ ledOf P g ((X.tr g).take k) = led (P.length (seqOf P g)) pos

/-- **The exit condition of the store phase** before the thread's event `k`. -/
@[expose]
def Out (k : Nat) (d : D) : Prop :=
  Exit P g d ∧ ledOf P g ((X.tr g).take k) = ledExit P g

/-- The entry condition is the invariant at the entry position. -/
theorem In.inv {k : Nat} {d : D} (h : In P X g k d) : Inv P X g k d :=
  ⟨.entry, ⟨h.1.site, h.1.keep, trivial⟩, h.2⟩

/-! ### What an event adds to the ledger -/

/-- Nothing counted. -/
@[expose]
def dZero : Led := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
/-- A `bar.sync 0`. -/
@[expose]
def dBar : Led := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
/-- A successful poll of the "store full" mbarrier of stage `o`. -/
@[expose]
def dPoll (o : Nat) : Led :=
  ⟨0, 0, if o = 0 then 1 else 0, if o = 0 then 0 else 1, 0, 0, 0, 0, 0, 0⟩
/-- An arrival on the "store empty" mbarrier of stage `o`. -/
@[expose]
def dArr (o : Nat) : Led :=
  ⟨0, 0, 0, 0, if o = 0 then 1 else 0, if o = 0 then 0 else 1, 0, 0, 0, 0⟩
/-- A tensor store, a bulk-group commit, a bulk-group wait, a global write. -/
@[expose]
def dTs : Led := ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩
@[expose]
def dCommit : Led := ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0⟩
@[expose]
def dWait : Led := ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩
@[expose]
def dGst : Led := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩

/-- **The successor relation of the positions** of a thread whose sequence has `len` tokens:
which position can follow which. After the entry, the poll of tile 0; a poll is repeated
(`retry`: it failed) or followed by the first tensor store of a full tile or by the vector load
of chunk 0 of row 0 of a partial tile; the sixteen tensor stores, the commit and the group
wait; the four element reads and the eight global stores of a chunk, then the next chunk of
the row, the next row, or (after the last live row) the group wait; the arrival; the poll of
the next tile. The exit of the phase is not a position (`Done`). -/
inductive Step (len : Nat) : Pos → Pos → Prop
  | entry : Step len .entry (.wait 0)
  | retry (t : Nat) : Step len (.wait t) (.wait t)
  | full (t : Nat) (h : 16 * t + 16 ≤ len) : Step len (.wait t) (.ts t 0)
  | part (t : Nat) (h : len < 16 * t + 16) : Step len (.wait t) (.ld0 t 0 0)
  | ts (t : Nat) (i i' : Fin 16) (h : i'.val = i.val + 1) : Step len (.ts t i) (.ts t i')
  | commit (t : Nat) : Step len (.ts t 15) (.commit t)
  | cwait (t : Nat) (h : 16 * t + 16 ≤ len) : Step len (.commit t) (.bwait t)
  | ld0 (t row c : Nat) (v : Value) : Step len (.ld0 t row c) (.ld1 t row c v)
  | ld1 (t row c : Nat) (v0 v : Value) : Step len (.ld1 t row c v0) (.ld2 t row c v0 v)
  | ld2 (t row c : Nat) (v0 v1 v : Value) :
    Step len (.ld2 t row c v0 v1) (.ld3 t row c v0 v1 v)
  | ld3 (t row c : Nat) (v0 v1 v2 : Value) : Step len (.ld3 t row c v0 v1 v2) (.gst t row c 0)
  | gst (t row c : Nat) (j j' : Fin 8) (h : j'.val = j.val + 1) :
    Step len (.gst t row c j) (.gst t row c j')
  | chunk (t row c : Nat) (h : c + 1 < 16) : Step len (.gst t row c 7) (.ld0 t row (c + 1))
  | row (t row c : Nat) (hc : c + 1 = 16) (h : row + 1 < len - 16 * t) :
    Step len (.gst t row c 7) (.ld0 t (row + 1) 0)
  | last (t row c : Nat) (hc : c + 1 = 16) (h : row + 1 = len - 16 * t)
    (hp : len < 16 * t + 16) : Step len (.gst t row c 7) (.bwait t)
  | bwait (t : Nat) : Step len (.bwait t) (.arrive t)
  | next (t : Nat) (h : t + 1 < tiles len) : Step len (.arrive t) (.wait (t + 1))

/-- **A successor inside the phase**: the state `d'` is at a position with its invariant, that
position's ledger is the ledger of `pos` plus `δ`, and it is a successor position of `pos`. -/
@[expose]
def Succ (P : Params) (g : Nat) (pos : Pos) (δ : Led) (d' : D) : Prop :=
  ∃ pos', RefAt P g pos' d' ∧
    led (P.length (seqOf P g)) pos' = led (P.length (seqOf P g)) pos + δ ∧
    Step (P.length (seqOf P g)) pos pos'

/-- **The exit as a successor**: the state `d'` is the exit state, and the exit ledger is the
ledger of `pos` plus `δ`. -/
@[expose]
def Done (P : Params) (g : Nat) (pos : Pos) (δ : Led) (d' : D) : Prop :=
  Exit P g d' ∧ ledExit P g = led (P.length (seqOf P g)) pos + δ

@[expose]
def phase (P : Params) (L : Launch) (X : Execution) (g : Nat) : Ref.Phase (code L) g where
  In := fun k d => In P X g k d
  Inv := fun _ k d => Inv P X g k d
  Out := fun _ k d => Out P X g k d

/-- The positions from which the phase can be left: the entry (a lane other than lane 0, or an
empty sequence) and the arrival of the last tile. -/
@[expose]
def Pos.canExit : Pos → Prop
  | .entry | .arrive _ => True
  | _ => False

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Store

end

end

section

public section

/-! # The event of a tensor store, in closed form

The kernel issues tensor stores (`cp.async.bulk.tensor.3d.global.shared::cta.bulk_group`) at two
places: the sixteen stores of a full output tile (tensor map `tma_store_out`, parameter object
10) and the sixteen stores of the final state (`tma_store_final_state`, parameter object 9).
Every one has the same operands: the tensor-map operand is a register that holds the generic
pointer to a by-value parameter object, three coordinate registers, and a 32-bit register with
the shared source address.

This file is the counterpart of `Ref/TensorLoad.lean` for stores and has its statement shape; it
takes the maps of the launch (`preMap`, `pre_object`, `pre_map`, `preMap_valid`, `objName`,
`mapBytes`) and the operand lemmas (`mapAddress`, `coords_read`, `coords_origin`,
`sharedByte_range`) from there. It is independent of the phase that uses it:

* `storeSpec P c i vs src`: the store through the map of parameter object `i` at the coordinates
  `vs`, from byte `src` of the shared window of block `c` (a tile store, no reduction);
* `tensorStore_tmpl`, `tensorStore_event`: the template of the instruction is the issue of
  `storeSpec` (so it is not undefined behaviour), and a firing store is exactly that event,
  from the values of its registers; there is no premise "the event is not undefined behaviour";
* `readLoc_range`: every shared byte the store reads is one of the `mapBytes i` bytes from
  `src` on, in block `c` (256 bytes for the output map, 4096 for the final-state map, whose
  32-byte swizzle permutes bytes only inside a 128-byte row);
* `noOob3_last`: a rank-3 box whose last selected element on every axis is inside the tensor
  selects no out-of-bounds element; `storeOut_noOob` and `storeFinal_noOob` are the two
  instances, in the form of the safety contract's `storeBounds`;
* `storeOut_writeLoc`, `storeOut_readLoc`: the global byte that the store of an output tile
  writes, and the shared byte it reads, for column `x`, row `y` and byte `k` of its box;
  `storeOut_slot`, `storeOut_writeLoc_lt`, `storeOut_readLoc_lt`: such a byte has `x < 8`,
  `y < 16`, `k < 2`.

The bulk group a store joins is the issuing thread's open group: the event carries no group
operand, and the group commit and wait events of the same thread delimit it. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Recurrence TensorDescriptor

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}

/-- **The specification of a tensor store** through map `i` at the coordinates `vs`, from byte
`src` of the shared window of block `c`: a tile store without reduction. -/
@[expose]
def storeSpec (P : Params) (c : Nat) (i : Fin 11) (vs : List Nat) (src : Nat) :
    TensorStore.Spec :=
  ⟨⟨(preMap P i).1, (preMap P i).2, fun axis => ((vs.getD axis.val 0 : Nat) : Int),
    ⟨.shared, c, src⟩, none⟩, none⟩

@[simp] theorem storeSpec_src (P : Params) (c : Nat) (i : Fin 11) (vs : List Nat) (src : Nat) :
    (storeSpec P c i vs src).sharedBase = ⟨.shared, c, src⟩ := rfl

/-- **The template of a tensor store of the kernel** is the issue of `storeSpec`, from the
values of its registers: `rm` holds the generic pointer to parameter object `i`, `rs` are the
coordinate registers and `vs` their values, `a` is the shared address in the source register. -/
theorem tensorStore_tmpl (hpre : Pre P L mem0) {A : List Assumption} {i : Fin 11}
    (hname : paramName i.val = param (objName i)) {src rm a : Nat} {rs vs : List Nat}
    (hrm : t.regs rm = some (.ptr 64 true (.param (paramName i.val)) 0))
    (hsrc : t.regs src = some (b32 a)) (ha : a < 2 ^ 32) (ha128 : a % 128 = 0)
    (hcs : List.Forall₂ (fun r v => t.regs r = some (b32 v) ∧ v < 2 ^ 31) rs vs)
    (hlen : rs.length = (preMap P i).1 + 1)
    (hbox : vs.getD 0 0 * (preMap P i).2.format.bytes % 16 = 0) :
    eventTmpl A L g t (.cpTensorStore (.reg rm) (rs.map Opnd.reg) src 0 none .tile none) =
      .tensorStore (P.objectBase i) (storeSpec P (g / L.block) i vs a) (next t) := by
  have hobj := hpre.objectAlign i
  have hmap : tensorMap L g t (.reg rm) (rs.map Opnd.reg) .tile =
      .ok (P.objectBase i, ⟨(preMap P i).1, (preMap P i).2⟩) := by
    simp only [tensorMap, mapAddress hpre hname hrm, bind, Except.bind, pure, Except.pure,
      pre_map hpre i, List.length_map, hlen, TensorMode.coordinates, preMap_valid hpre i,
      show P.objectBase i % 64 = 0 by omega, ↓reduceIte, true_or]
  have horigin : (fun axis : Fin ((preMap P i).1 + 1) =>
      (BitVec.ofNat 32 ((vs.map (BitVec.ofNat 64)).getD axis.val 0).toNat).toInt) =
      fun axis => ((vs.getD axis.val 0 : Nat) : Int) :=
    funext fun axis => coords_origin hcs axis.val
  have hpos : ∀ axis : Fin ((preMap P i).1 + 1),
      0 ≤ (BitVec.ofNat 32 ((vs.map (BitVec.ofNat 64)).getD axis.val 0).toNat).toInt := by
    intro axis
    rw [coords_origin hcs axis.val]
    exact Int.natCast_nonneg _
  have hbox' : requireBoxAligned (preMap P i).2
      (fun axis => ((vs.getD axis.val 0 : Nat) : Int)) = .ok () := by
    refine (requireBoxAligned_eq_ok _ _).2 ?_
    show ((vs.getD 0 0 : Nat) : Int) * ((preMap P i).2.format.bytes : Int) % 16 = 0
    exact_mod_cast hbox
  have hspec : tensorStoreSpec L g t (.reg rm) (rs.map Opnd.reg) src 0 none .tile none =
      .ok (P.objectBase i, storeSpec P (g / L.block) i vs a) := by
    simp only [tensorStoreSpec, bind, Except.bind, pure, Except.pure, hmap,
      V5.Core.sharedEffAddr_b32 hsrc ha, coords_read hcs, horigin, hpos, hbox', ha128,
      Option.all,
      cachePolicyRead, TensorMode.transfer, TensorMode.rowCoordinates, ↓reduceIte, storeSpec,
      implies_true, true_or]
  simp only [eventTmpl, tensorStoreTmpl, hspec, bind, Except.bind, pure, Except.pure, ofExec]

/-- **A tensor store of the kernel fires exactly its issue event**, and the thread continues. -/
theorem tensorStore_event (hpre : Pre P L mem0) {A : List Assumption} {i : Fin 11}
    (hname : paramName i.val = param (objName i)) {pc src rm a : Nat} {rs vs : List Nat}
    {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t
      (.cpTensorStore (.reg rm) (rs.map Opnd.reg) src 0 none .tile none)) e o)
    (hrm : t.regs rm = some (.ptr 64 true (.param (paramName i.val)) 0))
    (hsrc : t.regs src = some (b32 a)) (ha : a < 2 ^ 32) (ha128 : a % 128 = 0)
    (hcs : List.Forall₂ (fun r v => t.regs r = some (b32 v) ∧ v < 2 ^ 31) rs vs)
    (hlen : rs.length = (preMap P i).1 + 1)
    (hbox : vs.getD 0 0 * (preMap P i).2.format.bytes % 16 = 0) :
    e = ⟨pc, .tensorStore (P.objectBase i) (storeSpec P (g / L.block) i vs a)⟩ ∧
      o = some (next t) := by
  rw [tensorStore_tmpl hpre hname hrm hsrc ha ha128 hcs hlen hbox] at hf
  exact hf

/-! ### The shared bytes a store reads -/

/-- **The read footprint of a store**: every byte it reads is one of the `mapBytes i` bytes
from `src` on in the shared window of block `c`. -/
theorem readLoc_range {c : Nat} {i : Fin 11} {vs : List Nat} {src x y k : Nat} {l : Loc}
    (h : TensorStore.readLoc (storeSpec P c i vs src) x y k = some l) :
    l.space = .shared ∧ l.cta = c ∧ src ≤ l.addr ∧ l.addr < src + mapBytes i := by
  simp only [TensorStore.readLoc, Option.map_eq_some_iff] at h
  obtain ⟨⟨⟨x', hx⟩, ⟨y', hy⟩, ⟨k', hk⟩⟩, -, rfl⟩ := h
  refine ⟨rfl, rfl, ?_⟩
  refine sharedByte_range _ _ _ src x' y' k' (mapBytes i) ?_ ?_
  · revert hx hy hk
    fin_cases i <;>
      simp [storeSpec, preMap, mapBytes, TensorTile.linearByte, TensorTile.rowBytes,
        TensorTile.swizzleWidth, TensorTile.count, TensorTile.rows, TensorTile.rowsOf,
        TensorTile.step, mapV, mapBeta, mapKDecayed, mapQDecayed, mapKRestored, mapGTotal, mapInv,
        mapMqk, mapInitialState, mapFinalState, mapOut, tokenMap, logitMap, tileRowsMap,
        totalDecayMap, tileSquareMap, stateMap, Format.bytes] <;> omega
  · fin_cases i <;> simp [storeSpec, preMap_swizzle, mapBytes]

/-! ### No out-of-bounds element -/

/-- **A rank-3 box inside the tensor selects no out-of-bounds element**: on every axis the
origin is nonnegative and the last selected element is below the extent. -/
theorem noOob3_last {d : Descriptor 2} {origin : Fin 3 → Int}
    (h : ∀ axis, 0 ≤ origin axis ∧ origin axis +
      ((TensorTile.count d.box axis - 1) * TensorTile.step d.box axis : Nat) <
        (d.extent axis : Int))
    (h1 : 0 < TensorTile.count d.box 1) : ¬ TensorHasOob d origin none := by
  rintro ⟨⟨⟨col, hcol⟩, ⟨row, hrow⟩, byte⟩, hns⟩
  apply hns
  have hr : row < TensorTile.count d.box 1 * TensorTile.count d.box 2 := hrow
  have h2 : row / TensorTile.count d.box 1 < TensorTile.count d.box 2 :=
    Nat.div_lt_of_lt_mul hr
  have h3 : row % TensorTile.count d.box 1 < TensorTile.count d.box 1 := Nat.mod_lt _ h1
  have key : ∀ (axis : Fin 3) (i : Nat), i < TensorTile.count d.box axis →
      0 ≤ origin axis + ((i * TensorTile.step d.box axis : Nat) : Int) ∧
      origin axis + ((i * TensorTile.step d.box axis : Nat) : Int) < (d.extent axis : Int) := by
    intro axis i hi
    have hle : i * TensorTile.step d.box axis ≤
        (TensorTile.count d.box axis - 1) * TensorTile.step d.box axis :=
      Nat.mul_le_mul_right _ (by omega)
    have := h axis
    omega
  intro axis
  simp only [TensorTransfer.coord, TensorTile.coord, TensorTransfer.index, TensorTile.indexOf,
    TensorTile.unflatten, geometry]
  fin_cases axis
  · exact key 0 col hcol
  · exact key 1 _ h3
  · exact key 2 _ h2

/-! ### The two store maps of the kernel -/

/-- **A store of an output tile is in bounds**: 8 features from `x0`, 16 tokens from `x1`, head
`x2` of the `[T_total, H, 128]` output array. -/
theorem storeOut_noOob {c x0 x1 x2 src : Nat} (h0 : x0 + 8 ≤ 128) (h1 : x1 + 16 ≤ P.total)
    (h2 : x2 < P.heads) :
    ¬ TensorHasOob (storeSpec P c 10 [x0, x1, x2] src).descriptor
      (storeSpec P c 10 [x0, x1, x2] src).origin (storeSpec P c 10 [x0, x1, x2] src).rows := by
  refine noOob3_last (d := tokenMap P.outputBase P.total P.heads (P.allocation 10))
    (fun axis => ?_) (by simp [tokenMap, TensorTile.count, TensorTile.step])
  fin_cases axis <;>
    simp [storeSpec, tokenMap, TensorTile.count, TensorTile.step] <;> omega

/-- **A store of the final state is in bounds**: 8 key columns from `x0`, the 128 rows (`x1`
is 0) of plane `x2` of the `[N * H, 128, 128]` final-state array. -/
theorem storeFinal_noOob {c x0 x1 x2 src : Nat} (h0 : x0 + 8 ≤ 128) (h1 : x1 = 0)
    (h2 : x2 < P.sequences * P.heads) :
    ¬ TensorHasOob (storeSpec P c 9 [x0, x1, x2] src).descriptor
      (storeSpec P c 9 [x0, x1, x2] src).origin (storeSpec P c 9 [x0, x1, x2] src).rows := by
  refine noOob3_last (d := stateMap P.finalBase (P.sequences * P.heads) (P.allocation 9))
    (fun axis => ?_) (by simp [stateMap, TensorTile.count, TensorTile.step])
  fin_cases axis <;>
    simp [storeSpec, stateMap, TensorTile.count, TensorTile.step] <;> omega

/-- **The global byte a store of an output tile writes** for column `x`, row `y` and byte `k`
of its box: byte `k` of feature `x0 + x` of token `x1 + y`, head `x2`, in the layout of
`Params.outLoc`. -/
theorem storeOut_writeLoc {c x0 x1 x2 src x y k : Nat} (hx : x < 8) (hy : y < 16) (hk : k < 2)
    (h0 : x0 + 8 ≤ 128) (h1 : x1 + 16 ≤ P.total) (h2 : x2 < P.heads) :
    TensorStore.writeLoc (storeSpec P c 10 [x0, x1, x2] src) x y k =
      some ⟨.global, 0, P.outputBase + 256 * ((x1 + y) * P.heads + x2) + 2 * (x0 + x) + k⟩ := by
  have hc : TensorTile.count (storeSpec P c 10 [x0, x1, x2] src).descriptor.box 0 = 8 := by
    simp [storeSpec, preMap, mapOut, tokenMap, TensorTile.count, TensorTile.step]
  have hr : TensorTile.rows (storeSpec P c 10 [x0, x1, x2] src).descriptor.box = 16 := by
    simp [storeSpec, preMap, mapOut, tokenMap, TensorTile.count, TensorTile.step,
      TensorTile.rows, TensorTile.rowsOf]
  have hb : (storeSpec P c 10 [x0, x1, x2] src).descriptor.format.bytes = 2 := by
    simp [storeSpec, preMap, mapOut, tokenMap, Format.bytes]
  have hslot : TensorTransfer.slotAt (storeSpec P c 10 [x0, x1, x2] src).descriptor x y k =
      some ⟨⟨x, hc ▸ hx⟩, ⟨y, hr ▸ hy⟩, ⟨k, hb ▸ hk⟩⟩ := by
    simp only [TensorTransfer.slotAt]
    rw [dite_eq_left (hc ▸ hx), dite_eq_left (hr ▸ hy), dite_eq_left (hb ▸ hk)]
  simp only [TensorStore.writeLoc, hslot, Option.bind_some, TensorStore.destination,
    TensorBox.globalAddress, TensorTransfer.globalAddress]
  simp [storeSpec, preMap, mapOut, tokenMap, TensorAddress.lookup, TensorAddress.byteAddress,
    geometry, TensorTransfer.coord, TensorTile.coord, TensorTransfer.index, TensorTile.indexOf,
    TensorTile.unflatten, TensorTile.count, TensorTile.step, Format.bytes]
  have hy1 : y % 16 = y := Nat.mod_eq_of_lt hy
  have hy2 : y / 16 = 0 := Nat.div_eq_of_lt hy
  have e : ∀ a b : Nat, ((a : Int) + (b : Int)).toNat = a + b := fun a b => by omega
  simp [Fin.forall_fin_succ, hy1, hy2, e]
  refine ⟨⟨⟨by omega, by omega, h2⟩, by omega⟩, ?_⟩
  erw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Fin.val_succ]
  simp
  ring

/-- **The shared byte a store of an output tile reads** for column `x`, row `y` and byte `k` of
its box: the box is not swizzled, its rows are 16 bytes (8 bf16 features) apart. -/
theorem storeOut_readLoc {c x0 x1 x2 src x y k : Nat} (hx : x < 8) (hy : y < 16) (hk : k < 2) :
    TensorStore.readLoc (storeSpec P c 10 [x0, x1, x2] src) x y k =
      some ⟨.shared, c, src + 16 * y + 2 * x + k⟩ := by
  have hc : TensorTile.count (storeSpec P c 10 [x0, x1, x2] src).descriptor.box 0 = 8 := by
    simp [storeSpec, preMap, mapOut, tokenMap, TensorTile.count, TensorTile.step]
  have hr : TensorTile.rows (storeSpec P c 10 [x0, x1, x2] src).descriptor.box = 16 := by
    simp [storeSpec, preMap, mapOut, tokenMap, TensorTile.count, TensorTile.step,
      TensorTile.rows, TensorTile.rowsOf]
  have hb : (storeSpec P c 10 [x0, x1, x2] src).descriptor.format.bytes = 2 := by
    simp [storeSpec, preMap, mapOut, tokenMap, Format.bytes]
  have hslot : TensorTransfer.slotAt (storeSpec P c 10 [x0, x1, x2] src).descriptor x y k =
      some ⟨⟨x, hc ▸ hx⟩, ⟨y, hr ▸ hy⟩, ⟨k, hb ▸ hk⟩⟩ := by
    simp only [TensorTransfer.slotAt]
    rw [dite_eq_left (hc ▸ hx), dite_eq_left (hr ▸ hy), dite_eq_left (hb ▸ hk)]
  simp only [TensorStore.readLoc, hslot, Option.map_some, TensorBox.sharedLoc]
  simp [storeSpec, preMap, mapOut, tokenMap, TensorTile.sharedByte, TensorTile.linearByte,
    TensorTile.rowBytes, TensorTile.swizzleWidth, TensorTile.count, TensorTile.step,
    Format.bytes, TensorSwizzle.offset_none]
  omega

/-- **A slot of a store of an output tile**: its column is below 8, its row below 16 and its
byte below 2 (8 bf16 features of 16 tokens). -/
theorem storeOut_slot {c x0 x1 x2 src x y k : Nat}
    (h : (TensorTransfer.slotAt (storeSpec P c 10 [x0, x1, x2] src).descriptor x y k).isSome) :
    x < 8 ∧ y < 16 ∧ k < 2 := by
  have hc : TensorTile.count (storeSpec P c 10 [x0, x1, x2] src).descriptor.box 0 = 8 := by
    simp [storeSpec, preMap, mapOut, tokenMap, TensorTile.count, TensorTile.step]
  have hr : TensorTile.rows (storeSpec P c 10 [x0, x1, x2] src).descriptor.box = 16 := by
    simp [storeSpec, preMap, mapOut, tokenMap, TensorTile.count, TensorTile.step,
      TensorTile.rows, TensorTile.rowsOf]
  have hb : (storeSpec P c 10 [x0, x1, x2] src).descriptor.format.bytes = 2 := by
    simp [storeSpec, preMap, mapOut, tokenMap, Format.bytes]
  unfold TensorTransfer.slotAt at h
  split_ifs at h with h1 h2 h3
  · exact ⟨hc ▸ h1, hr ▸ h2, hb ▸ h3⟩
  all_goals simp at h

/-- A byte that a store of an output tile writes belongs to a slot of its box. -/
theorem storeOut_writeLoc_lt {c x0 x1 x2 src x y k : Nat} {l : Loc}
    (h : TensorStore.writeLoc (storeSpec P c 10 [x0, x1, x2] src) x y k = some l) :
    x < 8 ∧ y < 16 ∧ k < 2 := by
  refine storeOut_slot (P := P) (c := c) (x0 := x0) (x1 := x1) (x2 := x2) (src := src) ?_
  unfold TensorStore.writeLoc at h
  cases hs : TensorTransfer.slotAt (storeSpec P c 10 [x0, x1, x2] src).descriptor x y k with
  | none => simp [hs] at h
  | some slot => rfl

/-- A byte that a store of an output tile reads belongs to a slot of its box. -/
theorem storeOut_readLoc_lt {c x0 x1 x2 src x y k : Nat} {l : Loc}
    (h : TensorStore.readLoc (storeSpec P c 10 [x0, x1, x2] src) x y k = some l) :
    x < 8 ∧ y < 16 ∧ k < 2 := by
  refine storeOut_slot (P := P) (c := c) (x0 := x0) (x1 := x1) (x2 := x2) (src := src) ?_
  unfold TensorStore.readLoc at h
  cases hs : TensorTransfer.slotAt (storeSpec P c 10 [x0, x1, x2] src).descriptor x y k with
  | none => simp [hs] at h
  | some slot => rfl

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref

end
end

section

public section

/-! # Store phase: words, bounds and launch facts

The closed forms of the store phase are numbers; the machine computes on 64-bit words. This
file has what the step lemmas need to go from one to the other (`W n` is the word of `n`):

* words of the operations the phase uses that `Lemmas/Flow/Arith32Word.lean` does not cover: a
  left shift by a literal (`shl_W`), the signed maximum (`max32_W`), the low half of a 64-bit
  word (`low32_W`), the exclusive or of two bits (`xor_bit`), adding `-16` (`addi_neg16`), and
  the 64-bit operations of the output address (`r64_W`, `zext_W`, `sext_W`, `add64_W`,
  `mul64_W`, `shl64_8`, `mulWide_256`, `addi64_W`);
* launch facts: the stride word of the tensor-map object 10 is 1 (`scaleOut`), the output
  pointer (`outWord`), the block of a thread is its own cluster, so that `mapa` with rank 0
  returns the address it is given (`mapaPeer_own`);
* bounds from the precondition: the tokens of a sequence are tokens of the batch (`tok_le`),
  the output row of a token ends inside the output array (`out_le`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Store
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-! ### Words -/

/-- A left shift by a literal below 32 that does not overflow. -/
theorem shl_W {a : Nat} {n : Int} (h0 : 0 ≤ n) (hn : n < 32) (h : a * 2 ^ n.toNat < 2 ^ 32) :
    shl (W a) n = W (a * 2 ^ n.toNat) := by
  have hi : (i32 n).toNat = n.toNat := Ref.immediate_toNat h0 (by omega)
  have hp : 0 < 2 ^ n.toNat := Nat.pos_of_ne_zero (by positivity)
  have ha : a < 2 ^ 32 := lt_of_le_of_lt (Nat.le_mul_of_pos_right a hp) h
  simp only [shl, hi, show ¬ n.toNat ≥ 32 by omega, ↓reduceIte, r32_W ha]
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show a * 2 ^ n.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt h,
    Nat.mod_eq_of_lt (show a * 2 ^ n.toNat < 2 ^ 64 by omega)]

theorem shl3_W {a : Nat} (h : a * 8 < 2 ^ 32) : shl (W a) 3 = W (8 * a) := by
  rw [shl_W (by decide) (by decide) (by simpa using h)]
  apply congrArg W
  simp only [Int.reduceToNat, Nat.reducePow]
  omega

theorem shl4_W {a : Nat} (h : a * 16 < 2 ^ 32) : shl (W a) 4 = W (16 * a) := by
  rw [shl_W (by decide) (by decide) (by simpa using h)]
  apply congrArg W
  simp only [Int.reduceToNat, Nat.reducePow]
  omega

theorem shl12_W {a : Nat} (h : a * 4096 < 2 ^ 32) : shl (W a) 12 = W (4096 * a) := by
  rw [shl_W (by decide) (by decide) (by simpa using h)]
  apply congrArg W
  simp only [Int.reduceToNat, Nat.reducePow]
  omega

/-- The signed maximum of two small words. -/
theorem max32_W {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    max32 (W a) (W b) = W (max a b) := by
  have hl : PTX.compare .gt .s 32 (W a) (W b) = decide (b < a) := by
    have := scmp_gt_W ha hb
    simpa [scmp, r32_W (show a < 2 ^ 32 by omega), r32_W (show b < 2 ^ 32 by omega)] using this
  simp only [max32, r32_W (show a < 2 ^ 32 by omega), r32_W (show b < 2 ^ 32 by omega), hl]
  by_cases h : b < a
  · simp only [h, decide_true, ↓reduceIte, Nat.max_eq_left (Nat.le_of_lt h)]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte,
      Nat.max_eq_right (Nat.le_of_not_lt h)]

/-- The low 32 bits of a small 64-bit word. -/
theorem low32_W {a : Nat} (h : a < 2 ^ 32) : low32 (W a) = W a := by
  apply BitVec.eq_of_toNat_eq
  simp only [low32, truncBits, W, BitVec.toNat_ofNat]; omega

theorem r64_W (a : Nat) : r64 (W a) = W a := by
  apply BitVec.eq_of_toNat_eq
  simp only [r64, truncBits, W, BitVec.toNat_ofNat]; omega

theorem zext_W {a : Nat} (h : a < 2 ^ 32) : zext (W a) = W a := by
  apply BitVec.eq_of_toNat_eq
  simp only [zext, r32, truncBits, W, BitVec.toNat_ofNat]; omega

theorem add64_W {a b : Nat} (_h : a + b < 2 ^ 64) : add64 (W a) (W b) = W (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [add64, r64, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_add]; omega

theorem addi64_W {a : Nat} {n : Int} (h0 : 0 ≤ n) (_h : a + n.toNat < 2 ^ 64) :
    addi64 (W a) n = W (a + n.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [addi64, r64, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_ofInt]; omega

theorem mul64_W {a b : Nat} (h : a * b < 2 ^ 64) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    mul64 (W a) (W b) = W (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [mul64, r64, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_mul,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt h]

/-- `shl.b64` by 8 without overflow. -/
theorem shl64_8 {a : Nat} (_h : a * 256 < 2 ^ 64) : shl64 (W a) 8 = W (256 * a) := by
  have hi : (i32 (8 : Int)).toNat = 8 := by decide
  simp only [shl64]
  rw [hi]
  split_ifs with h8
  · exact absurd h8 (by decide)
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, r64, W, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft]
  rw [Nat.shiftLeft_eq]
  omega

/-- The sign extension of a nonnegative 32-bit word. -/
theorem sext_W {a : Nat} (h : a < 2 ^ 31) : sext (W a) = W a := by
  apply BitVec.eq_of_toNat_eq
  have hs : toSigned 32 (W a) = a := toSigned_W h
  simp only [sext, cvtIntBits, intBits, intSat, intOf, r32_W (show a < 2 ^ 32 by omega), hs,
    Bool.not_false, ↓reduceIte, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

/-- `mul.wide.u32` by 256. -/
theorem mulWide_256 {a : Nat} (h : a < 2 ^ 32) : mulWide .u (W a) 256 = W (256 * a) := by
  have hi : (i32 (256 : Int)).toNat = 256 := by
    rw [Ref.immediate_toNat (by omega) (by omega)]
    rfl
  have hk : ((some IType.u == some IType.s) = true) = False := by simp
  unfold mulWide
  simp only [hk, ↓reduceIte]
  rw [r32_W h, hi, toNat_W (show a < 2 ^ 64 by omega), Nat.mul_comm]

theorem imm_neg16 : i32 (-16 : Int) = W 4294967280 := by decide

/-- Adding `-16` to a word of at least 16. (The proof is cut into small steps on purpose: as
one `omega` call its certificate exceeds the kernel's recursion depth.) -/
theorem addi_neg16 {a : Nat} (h : 16 ≤ a) (ha : a < 2 ^ 32) : addi (W a) (-16) = W (a - 16) := by
  have e3 : (a + 4294967280) % 2 ^ 64 = a + 4294967280 := Nat.mod_eq_of_lt (by omega)
  have e4 : (a + 4294967280) % 2 ^ 32 = a - 16 := by omega
  have e5 : addi (W a) (-16) = truncBits 32 (W a + W 4294967280) := by
    simp only [addi, imm_neg16, r32_W ha]
  rw [e5]
  apply BitVec.eq_of_toNat_eq
  rw [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, toNat_W (show a < 2 ^ 64 by omega),
    toNat_W (show 4294967280 < 2 ^ 64 by omega), e3, e4,
    toNat_W (show a - 16 < 2 ^ 64 by omega)]
  exact Nat.mod_eq_of_lt (by omega)

/-- The exclusive or of two bits. -/
theorem xor_bit {a b : Nat} (ha : a < 2) (hb : b < 2) :
    xor32 (W a) (W b) = W ((a + b) % 2) := by
  have ha' : a = 0 ∨ a = 1 := by omega
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> rfl

/-! ### Launch facts -/

/-- The 32-bit word at offset 128 of parameter object 10 (the scale of the first coordinate of
the map of `out`) is 1. -/
theorem scaleOut (hpre : Pre P L mem0) : objField L 10 = W 1 := by
  have h := hpre.scaleOut
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  simp only [Nat.add_zero] at h0
  have e0 : (leByte 1 0).toNat = 1 := by decide
  have e1 : (leByte 1 1).toNat = 0 := by decide
  have e2 : (leByte 1 2).toNat = 0 := by decide
  have e3 : (leByte 1 3).toNat = 0 := by decide
  simp only [objField, paramName_10, V5.Core.paramNat, Nat.reduceDiv, h0, h1, h2, h3,
    Option.getD_some, e0, e1, e2, e3, Nat.reduceAdd, Nat.mul_zero, Nat.add_zero]

/-- The word of the output pointer (register `%rd1163`: `cvta.to.global.u64` of parameter 11). -/
theorem outWord (hpre : Pre P L mem0) : r64 (r64 (paramBits L 11)) = W P.outputBase := by
  rw [paramBits, paramName_11, hpre.paramOutput]
  apply BitVec.eq_of_toNat_eq
  simp [r64, truncBits, W]

/-- **`mapa` with rank 0 returns the address it is given**: a block is its own cluster. -/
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

/-! ### Bounds -/

/-- The tokens of a thread's sequence are tokens of the batch. -/
theorem tok_le (hpre : Pre P L mem0) (g : Nat) :
    firstToken P.length (seqOf P g) + P.length (seqOf P g) ≤ P.total := by
  have h := Startup.cu_succ P (seqOf P g)
  have h2 := Startup.cu_le P (i := seqOf P g + 1) (Startup.seq_lt hpre g)
  simp only [Startup.cu] at h h2
  omega

/-- The 256-byte output row of a token of the batch and a head ends inside the output array. -/
theorem out_le (hpre : Pre P L mem0) {tok h : Nat} (ht : tok < P.total) (hh : h < P.heads) :
    P.outputBase + 256 * (tok * P.heads + h) + 256 ≤ 2 ^ 64 := by
  have h1 : (tok + 1) * P.heads ≤ P.total * P.heads := Nat.mul_le_mul_right _ ht
  have h2 := hpre.outputRange
  simp only [Params.tokenBytes] at h2
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

theorem len_facts (hpre : Pre P L mem0) (g : Nat) :
    firstToken P.length (seqOf P g) + P.length (seqOf P g) + 15 < 2 ^ 31 ∧
      tiles (P.length (seqOf P g)) * 16 < P.length (seqOf P g) + 16 ∧
      P.length (seqOf P g) ≤ tiles (P.length (seqOf P g)) * 16 := by
  have h1 := tok_le hpre g
  have h2 := Startup.total_lt hpre
  unfold tiles
  omega

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Store

end
end

section

public section

/-! # Store phase: the reference invariant is kept

One lemma per site (`st_<position>`): from the invariant at the site (`RefAt`), the state that
the generated transition function gives is at a position of the phase with its invariant, the
ledger of that position is the ledger of the site plus what the site's event counts, and the
position is a successor position of the site's (`Succ`, with the explicit successor relation
`Step` of the positions); or it is the exit of the phase with the exit ledger (`Done`).

The transition functions of the phase share three pieces of local code, each with a lemma of
its own: the head of the tile loop (`head_at`: the role check and the address of the "store
full" mbarrier), the start of a chunk row of a partial tile (`tail_2997_at`: the shared and
global addresses of the row) and the role check before the bulk-group wait (`role66`).

Every proof first rewrites the branch conditions of the transition function to `true` or
`false` (from the closed forms of the registers they read), so that the `if`s are gone before
the register file is read (`file_simp` of `Ref/Lib.lean`); the registers of the successor are
then normalized from the code's 32-bit and 64-bit operations to words of numbers (`wn`), and
equalities of words are closed by `omega` on the numbers (`wfin`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Store
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}

theorem Keep.of_w {d d' : D} (hk : Keep P g d) (h1 : d'.w 307 = d.w 307)
    (h2 : d'.w 314 = d.w 314) (h3 : d'.w 315 = d.w 315) (h4 : d'.w 352 = d.w 352)
    (h5 : d'.w 486 = d.w 486) (h6 : d'.w 2248 = d.w 2248) : Keep P g d' :=
  ⟨hk.store, h1.trans hk.tid, h2.trans hk.len, h3.trans hk.tiles, h4.trans hk.rank,
    h5.trans hk.elected, h6.trans hk.first⟩

/-- `wn [lemmas]`: normalize the code's operations on words of numbers (`word_norm` with the
words of `Arith.lean`). -/
syntax "wn" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| wn $[$loc]?) => `(tactic| wn [] $[$loc]?)
  | `(tactic| wn [$ls,*] $[$loc]?) => `(tactic|
      word_norm [shl3_W, shl4_W, shl12_W, max32_W, low32_W, r64_W, zext_W, sext_W, add64_W,
        addi64_W, shl64_8, mulWide_256, addi_neg16, xor_bit, Nat.mul_zero, Nat.mul_one,
        Nat.zero_mod, $ls,*] $[$loc]?)

/-- `wfin`: close an equality of words by `omega` on the numbers, or a closed fact. -/
macro "wfin" : tactic => `(tactic| first
  | with_reducible rfl | with_reducible assumption | omega | (apply congrArg W; omega)
  | decide)

/-- `keep_of hk [lemmas]`: the inherited registers are not written. -/
syntax "keep_of " term:max " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| keep_of $hk [$ls,*]) => `(tactic| (
      refine Keep.of_w $hk ?_ ?_ ?_ ?_ ?_ ?_ <;>
        first | rfl | (file_simp [Bool.false_eq_true, ↓reduceIte, $ls,*]; done)))

/-! ### The role of the thread -/

theorem role_eq : scmpi .eq .b (i32 2) 2 = true := by decide
theorem role_gt : scmpi .gt .u (i32 2) 1 = true := by decide

/-- A thread of the store warp is no compute thread and no load thread. -/
theorem role63 (hpre : Pre P L mem0) (h : warp g = 5) :
    scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128 = false ∧
    scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160 = false ∧
    scmpi .gt .u (sreg ((L.tidOf g).get .x)) 127 = true := by
  have ht := (warp_eq5_iff g).mp h
  have hlt := tid_lt g
  rw [tidWord hpre, tid_lt128, tid_lt160,
    Ref.compare_u_word_imm .gt (by omega) (by decide) (by decide)]
  refine ⟨?_, ?_, decide_eq_true (show 127 < tid g by omega)⟩ <;> simp <;> omega

/-- `rd [lemmas]`: unfold a transition function and read the register file, with the branch
conditions and register facts given as `lemmas`. -/
syntax "rd" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| rd [$ls,*]) => `(tactic|
      file_simp [Bool.false_eq_true, ↓reduceIte, Arith32.sel, role_eq, role_gt, Pos.site,
        Bool.or_true, Bool.true_or, Bool.or_false, Bool.false_or, $ls,*])

/-! ### The entry: the transition of `bar_5` -/

/-- The local code from instruction 2949 leads the store leader of a nonempty sequence to the
poll of tile 0. -/
theorem tail_2949_at (hpre : Pre P L mem0) {d : D} (hk : Keep P g d) (hl : lane g = 0)
    (hlen : 1 ≤ P.length (seqOf P g)) : RefAt P g (.wait 0) (tail_2949 L g d) := by
  obtain ⟨r1, r2, -⟩ := role63 hpre hk.store
  obtain ⟨b1, b2, b3⟩ := len_facts hpre g
  have hs := shared_lt hpre
  have k314 := hk.len
  have k315 := hk.tiles
  refine ⟨?_, ?_, ?_⟩
  · rd [tail_2949, r1, r2]
  · keep_of hk [tail_2949, r1, r2, Arith32.sel, role_eq, role_gt]
  · simp only [AtPos, Tile, Mult]
    refine ⟨⟨hl, by omega, ?_⟩, ?_⟩ <;> (repeat' apply And.intro) <;>
      (rd [tail_2949, r1, r2, k314, k315, scaleOut hpre, sharedWord hpre]) <;>
      (try wn) <;> wfin

/-- **The entry**: after the fifth `bar.sync 0` the store leader of a nonempty sequence polls
for tile 0; every other thread of the store warp is at the exit. -/
theorem st_entry (hpre : Pre P L mem0) (h : RefAt P g .entry ⟨.bar 5, w, p, x⟩) :
    Succ P g .entry dBar (after_bar_5 L g ⟨.bar 5, w, p, x⟩) ∨
      Done P g .entry dBar (after_bar_5 L g ⟨.bar 5, w, p, x⟩) := by
  obtain ⟨-, hk, -⟩ := h
  have hw := hk.store
  have k307 : w 307 = W (tid g) := hk.tid
  have k314 : w 314 = W (P.length (seqOf P g)) := hk.len
  have k486 : w 486 = W (if lane g = 0 then 1 else 0) := hk.elected
  obtain ⟨r1, r2, r3⟩ := role63 hpre hw
  obtain ⟨b1, b2, b3⟩ := len_facts hpre g
  have c31 : scmpi .ne .b (andi (w 307) 224) 128 = true := by
    rw [k307, tid_and224]
    simp [hw]
  have c53 : scmpi .lt .s (w 314) 1 = decide (P.length (seqOf P g) < 1) := by
    rw [k314]
    wn
  have hexit : ∀ c52 c53' : Bool, (c52 || c53') = true →
      scmpi .eq .b (w 486) 0 = c52 → scmpi .lt .s (w 314) 1 = c53' →
      ¬ (lane g = 0 ∧ 1 ≤ P.length (seqOf P g)) →
      Done P g .entry dBar (after_bar_5 L g ⟨.bar 5, w, p, x⟩) := by
    intro c52 c53' hor h52 h53 hno
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rd [after_bar_5, c31, r1, r2, h52, h53, hor]
    · keep_of hk [after_bar_5, c31, r1, r2, h52, h53, hor, Arith32.sel, role_eq,
        Bool.true_or]
    · rd [after_bar_5, c31, r1, r2, h52, h53, hor]
      exact tidWord hpre
    · rd [after_bar_5, c31, r1, r2, h52, h53, hor, r3]
    · simp [ledExit, led, ledEntry, dBar, Led.add_def, hno]
  by_cases hl : lane g = 0
  · have c52 : scmpi .eq .b (w 486) 0 = false := by
      rw [k486]
      simp only [hl, ↓reduceIte]
      decide
    by_cases hlen : P.length (seqOf P g) < 1
    · exact .inr (hexit false true rfl c52 (by rw [c53]; simp [hlen]) (by omega))
    · have c53' : scmpi .lt .s (w 314) 1 = false := by
        rw [c53]
        simp [hlen]
      have e : after_bar_5 L g ⟨.bar 5, w, p, x⟩ = tail_2949 L g ⟨.bar 5, w, p, x⟩ := by
        rd [after_bar_5, c31, r1, r2, c52, c53']
      rw [e]
      exact .inl ⟨.wait 0, tail_2949_at hpre hk hl (by omega),
        (by simp [led, ledEntry, dBar, Led.add_def]), Step.entry⟩
  · have c52 : scmpi .eq .b (w 486) 0 = true := by
      rw [k486]
      simp only [hl, ↓reduceIte]
      decide
    exact .inr (hexit true (scmpi .lt .s (w 314) 1) (by simp) c52 rfl (by tauto))

/-! ### The poll and the start of a row -/

/-- The address `%rd1168` of an output row, from the words of its parts: the output pointer,
`256 * head`, and the product of the number of heads with the token `b`. -/
theorem rowAddr (hpre : Pre P L mem0) (hg : g < L.threads) {b tok : Nat}
    (hb : b = firstToken P.length (seqOf P g) + tok) (htok : tok < P.length (seqOf P g)) :
    addi64 (add64 (W (256 * headOf P g + P.outputBase))
      (shl64 (mul64 (W P.heads) (W b)) 8)) 8 =
    W (P.outputBase + 256 * ((firstToken P.length (seqOf P g) + tok) * P.heads + headOf P g)
      + 16 * 0 + 8) := by
  subst hb
  have h1 := tok_le hpre g
  have h2 := Startup.total_lt hpre
  have hh := headOf_lt hpre hg
  have hH := hpre.headsLt
  have ho := out_le hpre (tok := firstToken P.length (seqOf P g) + tok) (h := headOf P g)
    (by omega) hh
  have e1 : mul64 (W P.heads) (W (firstToken P.length (seqOf P g) + tok)) =
      W ((firstToken P.length (seqOf P g) + tok) * P.heads) := by
    rw [mul64_W (by rw [Nat.mul_comm]; omega) (by omega) (by omega), Nat.mul_comm]
  have h8 : (8 : Int).toNat = 8 := rfl
  rw [e1, shl64_8 (by omega), add64_W (by omega), addi64_W (by decide) (by omega)]
  apply congrArg W
  omega

/-- **The start of a chunk row**: the local code from instruction 2997 leads the store leader
to the vector load of chunk 0 of row `row` of the partial tile `t`. -/
theorem tail_2997_at (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {t row : Nat}
    (hk : Keep P g d) (hT : Tile P g t d) (hpart : P.length (seqOf P g) < 16 * t + 16)
    (hrow : row < P.length (seqOf P g) - 16 * t) (h2115 : d.w 2115 = W row) :
    RefAt P g (.ld0 t row 0) (tail_2997 L g d) := by
  have hT' := hT
  simp only [Tile, Mult] at hT'
  obtain ⟨b1, b2, b3⟩ := len_facts hpre g
  have hs := shared_lt hpre
  have k2248 := hk.first
  have hh := headOf_lt hpre hg
  have hH := hpre.headsLt
  have h1 := tok_le hpre g
  have ho := out_le hpre (tok := firstToken P.length (seqOf P g) + (16 * t + row))
    (h := headOf P g) (by omega) hh
  refine ⟨?_, ?_, ?_⟩
  · rd [tail_2997]
  · keep_of hk [tail_2997]
  · simp only [AtPos, Tile, Mult, Row]
    refine ⟨?_, hpart, hrow, by omega, ?_, ?_, ?_, ?_⟩
    · refine ⟨hT'.1, hT'.2.1, ?_⟩
      (repeat' apply And.intro) <;> rd [tail_2997, hT']
    · rd [tail_2997, h2115]
    · rd [tail_2997, h2115, hT', sharedWord hpre]
      wn
      try wfin
    · rd [tail_2997]
      wn
      try wfin
    · rd [tail_2997, h2115, hT', k2248, ctaidY hpre hg, outWord hpre, Startup.headsWord hpre]
      wn
      rw [rowAddr hpre hg (tok := 16 * t + row) (by omega) (by omega)]

/-- `pos_facts [unfold] [facts]`: the register facts of the successor position. One `rd` call
unfolds the transition function (with the decided branch conditions and the facts that are not
about registers, `unfold`) and reads the file for all facts at once; then the facts of the old
position and the launch words (`facts`) are rewritten, the words normalized, and what is left
is closed fact by fact. -/
syntax "pos_facts" " [" Lean.Parser.Tactic.simpLemma,* "]" " [" Lean.Parser.Tactic.simpLemma,* "]" :
  tactic
macro_rules
  | `(tactic| pos_facts [$us,*] [$fs,*]) => `(tactic| (
      simp only [AtPos, Tile, Mult, Row, tsSrc, finVal, getLit]
      rd [$us,*]
      (try simp only [and_self, and_true, true_and, $fs,*])
      (try wn)
      (try simp only [and_self, and_true, true_and])
      (try ((repeat' apply And.intro) <;> wfin))))

/-- `tile_of hT`: the registers of the tile loop are not written (the goal is `Tile` of a state
whose file is the file of `hT` with other registers rewritten). -/
syntax "tile_of " term:max (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| tile_of $hT) => `(tactic| tile_of $hT [])
  | `(tactic| tile_of $hT [$ls,*]) => `(tactic| (
      have hTile := $hT
      simp only [Tile, Mult] at hTile ⊢
      (try rd [$ls,*])
      exact hTile))

/-- The ledger equation of a step, after a case split on the stage of the tile. -/
syntax "led_of " term:max (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| led_of $t) => `(tactic| led_of $t [])
  | `(tactic| led_of $t [$ls,*]) => `(tactic| (
      rcases Nat.mod_two_eq_zero_or_one $t with h2 | h2 <;>
        simp [led, ledIn, ledEntry, ledExit, dZero, dBar, dPoll, dArr, dTs, dCommit, dWait,
          dGst, Led.add_def, h2, $ls,*] <;> omega))

/-- **The poll of a tile**: a failed poll is repeated; after a successful one the leader issues
the first tensor store of a full tile, or starts row 0 of a partial tile. -/
theorem st_wait (hpre : Pre P L mem0) (hg : g < L.threads) (t : Nat) (ok : Bool)
    (h : RefAt P g (.wait t) ⟨.mbarWait 9, w, p, x⟩) :
    Succ P g (.wait t) (if ok then dPoll (t % 2) else dZero)
      (after_mbarWait_9 L g ⟨.mbarWait 9, w, p, x⟩ ok) := by
  obtain ⟨-, hk, hp⟩ := h
  have hp' := hp
  simp only [AtPos, Tile, Mult] at hp'
  obtain ⟨⟨hl, ht, k326, k2111, k2112, k2113, k2114, hM⟩, k1074, k1076⟩ := hp'
  obtain ⟨b1, b2, b3⟩ := len_facts hpre g
  have hs := shared_lt hpre
  have k314 : w 314 = W (P.length (seqOf P g)) := hk.len
  have k2248 : w 2248 = W (firstToken P.length (seqOf P g)) := hk.first
  cases ok with
  | false =>
    have e : after_mbarWait_9 L g ⟨.mbarWait 9, w, p, x⟩ false = ⟨.mbarWait 9, w, p, x⟩ := by
      rd [after_mbarWait_9]
    rw [e]
    exact ⟨.wait t, ⟨rfl, hk, hp⟩, (by simp [led, dZero, Led.add_def]), Step.retry t⟩
  | true =>
    have c59 : scmpi .gt .s (sub32 (w 314) (shl (w 2112) 4)) 15 =
        decide (15 < P.length (seqOf P g) - 16 * t) := by
      rw [k314, k2112]
      wn
    have c60 : scmpi .lt .s (sub32 (w 314) (shl (w 2112) 4)) 1 = false := by
      rw [k314, k2112]
      wn
      simp
      omega
    by_cases hfull : 16 * t + 16 ≤ P.length (seqOf P g)
    · have c59' : scmpi .gt .s (sub32 (w 314) (shl (w 2112) 4)) 15 = true := by
        rw [c59]
        simp
        omega
      refine ⟨.ts t 0, ⟨?_, ?_, ?_⟩, (by led_of t), Step.full t hfull⟩
      · ref_site [after_mbarWait_9, c59']
      · keep_of hk [after_mbarWait_9, c59']
      · pos_facts [after_mbarWait_9, c59', hl, ht, hfull]
          [k326, k2111, k2112, k2113, k2114, hM, k1076, k314, k2248, sharedWord hpre,
            ctaidY hpre hg]
    · have c59' : scmpi .gt .s (sub32 (w 314) (shl (w 2112) 4)) 15 = false := by
        rw [c59]
        simp
        omega
      have e : after_mbarWait_9 L g ⟨.mbarWait 9, w, p, x⟩ true =
          tail_2997 L g ⟨.mbarWait 9, setW [(2115, i32 0)] w, p, x⟩ := by
        rd [after_mbarWait_9, c59', c60]
      rw [e]
      refine ⟨.ld0 t 0 0, tail_2997_at hpre hg (t := t) (row := 0) ?_ ?_ (by omega) (by omega)
        ?_, (by led_of t), Step.part t (by omega)⟩
      · keep_of hk []
      · tile_of hp.1
      · rfl

/-! ### The commit, the group wait and the arrival -/

/-- The role check before the bulk-group wait (instructions 3084 to 3092) is passed. -/
theorem role66 (hpre : Pre P L mem0) (h : warp g = 5) :
    scmpi .gt .u (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 1)
      (sel (scmpi .eq .b (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 0)
        (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))) 2) (i32 2)
        (i32 0))) 1 = true := by
  obtain ⟨r1, r2, -⟩ := role63 hpre h
  simp only [r1, r2, Arith32.sel, Bool.false_eq_true, ↓reduceIte, role_eq, role_gt]

theorem st_commit (hpre : Pre P L mem0) (t : Nat)
    (h : RefAt P g (.commit t) ⟨.bulkCommit 0, w, p, x⟩) :
    Succ P g (.commit t) dCommit (after_bulkCommit_0 L g ⟨.bulkCommit 0, w, p, x⟩) := by
  obtain ⟨-, hk, hp⟩ := h
  have hfull : 16 * t + 16 ≤ P.length (seqOf P g) := hp.2
  refine ⟨.bwait t, ⟨rfl, Keep.of_w hk rfl rfl rfl rfl rfl rfl, ⟨by tile_of hp.1, ?_⟩⟩,
    (by led_of t [hfull]), Step.cwait t hfull⟩
  rd [after_bulkCommit_0]
  exact role66 hpre hk.store

/-- **The bulk-group wait**: the leader maps the address of the "store empty" mbarrier of the
stage (`mapa` with rank 0: its own block) and is at the arrival. -/
theorem st_bwait (hpre : Pre P L mem0) (hg : g < L.threads) (t : Nat)
    (h : RefAt P g (.bwait t) ⟨.bulkWait 0, w, p, x⟩) :
    ∃ d', after_bulkWait_0 L g ⟨.bulkWait 0, w, p, x⟩ = some (some d') ∧
      Succ P g (.bwait t) dWait d' := by
  obtain ⟨-, hk, hp⟩ := h
  have hp' := hp
  simp only [AtPos, Tile, Mult] at hp'
  obtain ⟨⟨hl, ht, k326, k2111, k2112, k2113, k2114, hM⟩, k66⟩ := hp'
  have hs := shared_lt hpre
  have k352 : w 352 = W 0 := hk.rank
  have a1 : addi (add32 (sreg L.sharedBase) (shl (w 2114) 3)) 98368 =
      W (P.sharedBase + 8 * (t % 2) + 98368) := by
    rw [sharedWord hpre, k2114]
    wn
  have e : after_bulkWait_0 L g ⟨.bulkWait 0, w, p, x⟩ = some (some ⟨.mbarArrive 6,
      setW [(1137, W (P.sharedBase + 8 * (t % 2) + 98368))] w, p,
      valueEx x [(3436, mapaVal L g ⟨.shared, g / L.block,
        P.sharedBase + 8 * (t % 2) + 98368⟩)]⟩) := by
    rd [after_bulkWait_0, tail_3100, k66, a1, k352, mapaThen,
      mapaPeer_own hpre hg (a := P.sharedBase + 8 * (t % 2) + 98368) (by omega)]
  refine ⟨_, e, .arrive t, ⟨rfl, Keep.of_w hk rfl rfl rfl rfl rfl rfl, ⟨by tile_of hp.1, ?_⟩⟩,
    ?_, Step.bwait t⟩
  · rd [mapaVal, block_div hpre]
  · by_cases hfull : 16 * t + 16 ≤ P.length (seqOf P g) <;> led_of t [hfull]

/-- **The arrival on the "store empty" mbarrier**: the leader polls for the next tile, or, after
the last tile, is at the exit. -/
theorem st_arrive (hpre : Pre P L mem0) (t : Nat)
    (h : RefAt P g (.arrive t) ⟨.mbarArrive 6, w, p, x⟩) :
    Succ P g (.arrive t) (dArr (t % 2)) (after_mbarArrive_6 L g ⟨.mbarArrive 6, w, p, x⟩) ∨
      Done P g (.arrive t) (dArr (t % 2)) (after_mbarArrive_6 L g ⟨.mbarArrive 6, w, p, x⟩) := by
  obtain ⟨-, hk, hp⟩ := h
  have hp' := hp
  simp only [AtPos, Tile, Mult] at hp'
  obtain ⟨⟨hl, ht, k326, k2111, k2112, k2113, k2114, hM⟩, -⟩ := hp'
  obtain ⟨b1, b2, b3⟩ := len_facts hpre g
  obtain ⟨r1, r2, r3⟩ := role63 hpre hk.store
  have hs := shared_lt hpre
  have c68 : scmp .ne .b (addi (w 2112) 1) (w 326) =
      decide (t + 1 ≠ tiles (P.length (seqOf P g))) := by
    rw [k2112, k326]
    wn
  have c67 : scmpi .eq .b (addi (w 2114) 1) 2 = decide (t % 2 = 1) ∧
      (w 2114 = W 0 ∨ w 2114 = W 1) := by
    rw [k2114]
    rcases Nat.mod_two_eq_zero_or_one t with h2 | h2 <;> rw [h2] <;> simp <;> decide
  by_cases hlast : t + 1 = tiles (P.length (seqOf P g))
  · right
    have c68' : scmp .ne .b (addi (w 2112) 1) (w 326) = false := by
      rw [c68]
      simp [hlast]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · ref_site [after_mbarArrive_6, c68']
    · keep_of hk [after_mbarArrive_6, c68']
    · rd [after_mbarArrive_6, c68']
      exact tidWord hpre
    · rd [after_mbarArrive_6, c68', r3]
    · have hne : 1 ≤ P.length (seqOf P g) := by omega
      by_cases hfull : 16 * t + 16 ≤ P.length (seqOf P g) <;>
        led_of t [hfull, hl, hne, ← hlast]
  · left
    have c68' : scmp .ne .b (addi (w 2112) 1) (w 326) = true := by
      rw [c68]
      simp [hlast]
    refine ⟨.wait (t + 1), ⟨?_, ?_, ?_⟩, ?_, Step.next t (by omega)⟩
    · ref_site [after_mbarArrive_6, c68', r1, r2, Arith32.sel, role_eq, role_gt]
    · keep_of hk [after_mbarArrive_6, c68', r1, r2, Arith32.sel, role_eq, role_gt]
    · rcases Nat.mod_two_eq_zero_or_one t with h2 | h2
      · have k2114' : w 2114 = W 0 := by rw [k2114, h2]
        have c67' : scmpi .eq .b (addi (w 2114) 1) 2 = false := by rw [k2114']; decide
        pos_facts [after_mbarArrive_6, c68', c67', r1, r2, hl]
          [k326, k2111, k2112, k2113, k2114', hM, sharedWord hpre]
      · have k2114' : w 2114 = W 1 := by rw [k2114, h2]
        have c67' : scmpi .eq .b (addi (w 2114) 1) 2 = true := by rw [k2114']; decide
        pos_facts [after_mbarArrive_6, c68', c67', r1, r2, hl]
          [k326, k2111, k2112, k2113, k2114', hM, sharedWord hpre]
    · by_cases hfull : 16 * t + 16 ≤ P.length (seqOf P g) <;> led_of t [hfull]

/-! ### The chunk of a row: the vector load and the eight stores -/

/-- A state with the same register file as a state of a row is in the row (the positions of a
chunk differ in the site and in the values already loaded, not in the control registers). -/
theorem row_same {s s' : Site} {p' : Nat → Bool} {x' : Nat → Value} {t row c : Nat}
    (hk : Keep P g ⟨s, w, p, x⟩) (hp : Tile P g t ⟨s, w, p, x⟩ ∧ Row P g t row c ⟨s, w, p, x⟩) :
    Keep P g ⟨s', w, p', x'⟩ ∧ Tile P g t ⟨s', w, p', x'⟩ ∧ Row P g t row c ⟨s', w, p', x'⟩ :=
  ⟨Keep.of_w hk rfl rfl rfl rfl rfl rfl, hp.1, hp.2⟩

/-- **The last store of a chunk**: the next chunk of the row, the next row, or, after the last
row of the partial tile, the bulk-group wait. -/
theorem st_gst_7 (hpre : Pre P L mem0) (hg : g < L.threads) (t row c : Nat)
    (h : RefAt P g (.gst t row c 7) ⟨.store 17, w, p, x⟩) :
    Succ P g (.gst t row c 7) dGst (after_store_17 L g ⟨.store 17, w, p, x⟩) := by
  obtain ⟨-, hk, hp⟩ := h
  have hp' := hp
  simp only [AtPos, Tile, Mult, Row] at hp'
  obtain ⟨⟨hl, ht, k326, k2111, k2112, k2113, k2114, hM⟩, hpart, hrow, hc, k2115, k2116, k2117,
    k3414⟩ := hp'
  obtain ⟨b1, b2, b3⟩ := len_facts hpre g
  have hs := shared_lt hpre
  have h1 := tok_le hpre g
  have ho := out_le hpre (tok := firstToken P.length (seqOf P g) + (16 * t + row))
    (h := headOf P g) (by omega) (headOf_lt hpre hg)
  have c61 : scmpi .ne .b (addi (w 2117) 8) 128 = decide (8 * c + 8 ≠ 128) := by
    rw [k2117]
    wn
  have c62 : scmp .eq .b (addi (w 2115) 1) (min32 (max32 (w 2111) (i32 1)) (i32 16)) =
      decide (row + 1 = min (max (P.length (seqOf P g) - 16 * t) 1) 16) := by
    rw [k2115, k2111]
    wn
  by_cases hc' : c + 1 < 16
  · have c61' : scmpi .ne .b (addi (w 2117) 8) 128 = true := by
      rw [c61]
      simp
      omega
    refine ⟨.ld0 t row (c + 1), ⟨?_, ?_, ?_⟩, (by led_of t), Step.chunk t row c hc'⟩
    · ref_site [after_store_17, c61']
    · keep_of hk [after_store_17, c61']
    · pos_facts [after_store_17, c61', hl, ht, hpart, hrow, hc']
        [k326, k2111, k2112, k2113, k2114, hM, k2115, k2116, k2117, k3414]
  · have c61' : scmpi .ne .b (addi (w 2117) 8) 128 = false := by
      rw [c61]
      simp
      omega
    by_cases hr : row + 1 = P.length (seqOf P g) - 16 * t
    · have c62' : scmp .eq .b (addi (w 2115) 1) (min32 (max32 (w 2111) (i32 1)) (i32 16)) =
          true := by
        rw [c62]
        simp
        omega
      have hnf : ¬ 16 * t + 16 ≤ P.length (seqOf P g) := by omega
      refine ⟨.bwait t, ⟨?_, ?_, ⟨by tile_of hp.1 [after_store_17, c61', c62'], ?_⟩⟩,
        (by led_of t [hnf]), Step.last t row c (by omega) hr hpart⟩
      · ref_site [after_store_17, c61', c62']
      · keep_of hk [after_store_17, c61', c62']
      · rd [after_store_17, c61', c62']
        exact role66 hpre hk.store
    · have c62' : scmp .eq .b (addi (w 2115) 1) (min32 (max32 (w 2111) (i32 1)) (i32 16)) =
          false := by
        rw [c62]
        simp
        omega
      have e : after_store_17 L g ⟨.store 17, w, p, x⟩ =
          tail_2997 L g ⟨.store 17, setW [(2115, addi (w 2115) 1)] w, p, x⟩ := by
        rd [after_store_17, c61', c62']
      rw [e]
      refine ⟨.ld0 t (row + 1) 0, tail_2997_at hpre hg (t := t) (row := row + 1) ?_ ?_ hpart
        (by omega) ?_, (by led_of t), Step.row t row c (by omega) (by omega)⟩
      · keep_of hk []
      · tile_of hp.1
      · rd [k2115]
        wn

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Store

end
end

section

public section

/-! # Store phase: the step lemmas of the two families of sites

The sixteen tensor stores of a full tile (`st_ts_<i>`: store `i` computes the shared source
address of store `i + 1`, the last one leads to the group commit) and the first seven global
stores of a chunk (`st_gst_<j>`: nothing is computed between them). The irregular sites are in
`Steps.lean`. Every lemma names the successor position (`Step.ts`, `Step.commit`, `Step.gst`).
`step_ts`, `step_gst`: the same for a successor of the machine (`Thread.next`); `next_ts`,
`next_gst`: at these sites the machine has a successor state for every event. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Store
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}

theorem st_ts_0 (hpre : Pre P L mem0) (t : Nat)
    (h : RefAt P g (.ts t 0) ⟨.tensorCopy 226, w, p, x⟩) :
    Succ P g (.ts t 0) dTs (after_tensorCopy_226 L g ⟨.tensorCopy 226, w, p, x⟩) := by
  obtain ⟨-, hk, hp⟩ := h
  have hp' := hp
  simp only [AtPos, Tile, Mult, tsSrc, finVal, getLit] at hp'
  have hs := shared_lt hpre
  refine ⟨.ts t 1, ⟨rfl, ?_, ?_⟩, (by led_of t), Step.ts t 0 1 rfl⟩
  · keep_of hk [after_tensorCopy_226]
  · pos_facts [after_tensorCopy_226] [hp']

theorem st_ts_1 (hpre : Pre P L mem0) (t : Nat)
    (h : RefAt P g (.ts t 1) ⟨.tensorCopy 227, w, p, x⟩) :
    Succ P g (.ts t 1) dTs (after_tensorCopy_227 L g ⟨.tensorCopy 227, w, p, x⟩) := by
  obtain ⟨-, hk, hp⟩ := h
  have hp' := hp
  simp only [AtPos, Tile, Mult, tsSrc, finVal, getLit] at hp'
  have hs := shared_lt hpre
  refine ⟨.ts t 2, ⟨rfl, ?_, ?_⟩, (by led_of t), Step.ts t 1 2 rfl⟩
  · keep_of hk [after_tensorCopy_227]
  · pos_facts [after_tensorCopy_227] [hp']

theorem st_ts_2 (hpre : Pre P L mem0) (t : Nat)
    (h : RefAt P g (.ts t 2) ⟨.tensorCopy 228, w, p, x⟩) :
    Succ P g (.ts t 2) dTs (after_tensorCopy_228 L g ⟨.tensorCopy 228, w, p, x⟩) := by
  obtain ⟨-, hk, hp⟩ := h
  have hp' := hp
  simp only [AtPos, Tile, Mult, tsSrc, finVal, getLit] at hp'
  have hs := shared_lt hpre
  refine ⟨.ts t 3, ⟨rfl, ?_, ?_⟩, (by led_of t), Step.ts t 2 3 rfl⟩
  · keep_of hk [after_tensorCopy_228]
  · pos_facts [after_tensorCopy_228] [hp']

theorem st_ts_3 (hpre : Pre P L mem0) (t : Nat)
    (h : RefAt P g (.ts t 3) ⟨.tensorCopy 229, w, p, x⟩) :
    Succ P g (.ts t 3) dTs (after_tensorCopy_229 L g ⟨.tensorCopy 229, w, p, x⟩) := by
  obtain ⟨-, hk, hp⟩ := h
  have hp' := hp
  simp only [AtPos, Tile, Mult, tsSrc, finVal, getLit] at hp'
  have hs := shared_lt hpre
  refine ⟨.ts t 4, ⟨rfl, ?_, ?_⟩, (by led_of t), Step.ts t 3 4 rfl⟩
  · keep_of hk [after_tensorCopy_229]
  · pos_facts [after_tensorCopy_229] [hp']

theorem st_ts_4 (hpre : Pre P L mem0) (t : Nat)
    (h : RefAt P g (.ts t 4) ⟨.tensorCopy 230, w, p, x⟩) :
    Succ P g (.ts t 4) dTs (after_tensorCopy_230 L g ⟨.tensorCopy 230, w, p, x⟩) := by
  obtain ⟨-, hk, hp⟩ := h
  have hp' := hp
  simp only [AtPos, Tile, Mult, tsSrc, finVal, getLit] at hp'
  have hs := shared_lt hpre
  refine ⟨.ts t 5, ⟨rfl, ?_, ?_⟩, (by led_of t), Step.ts t 4 5 rfl⟩
  · keep_of hk [after_tensorCopy_230]
  · pos_facts [after_tensorCopy_230] [hp']

theorem st_ts_5 (hpre : Pre P L mem0) (t : Nat)
    (h : RefAt P g (.ts t 5) ⟨.tensorCopy 231, w, p, x⟩) :
    Succ P g (.ts t 5) dTs (after_tensorCopy_231 L g ⟨.tensorCopy 231, w, p, x⟩) := by
  obtain ⟨-, hk, hp⟩ := h
  have hp' := hp
  simp only [AtPos, Tile, Mult, tsSrc, finVal, getLit] at hp'
  have hs := shared_lt hpre
  refine ⟨.ts t 6, ⟨rfl, ?_, ?_⟩, (by led_of t), Step.ts t 5 6 rfl⟩
  · keep_of hk [after_tensorCopy_231]
  · pos_facts [after_tensorCopy_231] [hp']

theorem st_ts_6 (hpre : Pre P L mem0) (t : Nat)
    (h : RefAt P g (.ts t 6) ⟨.tensorCopy 232, w, p, x⟩) :
    Succ P g (.ts t 6) dTs (after_tensorCopy_232 L g ⟨.tensorCopy 232, w, p, x⟩) := by
  obtain ⟨-, hk, hp⟩ := h
  have hp' := hp
  simp only [AtPos, Tile, Mult, tsSrc, finVal, getLit] at hp'
  have hs := shared_lt hpre
  refine ⟨.ts t 7, ⟨rfl, ?_, ?_⟩, (by led_of t), Step.ts t 6 7 rfl⟩
  · keep_of hk [after_tensorCopy_232]
  · pos_facts [after_tensorCopy_232] [hp']

theorem st_ts_7 (hpre : Pre P L mem0) (t : Nat)
    (h : RefAt P g (.ts t 7) ⟨.tensorCopy 233, w, p, x⟩) :
    Succ P g (.ts t 7) dTs (after_tensorCopy_233 L g ⟨.tensorCopy 233, w, p, x⟩) := by
  obtain ⟨-, hk, hp⟩ := h
  have hp' := hp
  simp only [AtPos, Tile, Mult, tsSrc, finVal, getLit] at hp'
  have hs := shared_lt hpre
  refine ⟨.ts t 8, ⟨rfl, ?_, ?_⟩, (by led_of t), Step.ts t 7 8 rfl⟩
  · keep_of hk [after_tensorCopy_233]
  · pos_facts [after_tensorCopy_233] [hp']

theorem st_ts_8 (hpre : Pre P L mem0) (t : Nat)
    (h : RefAt P g (.ts t 8) ⟨.tensorCopy 234, w, p, x⟩) :
    Succ P g (.ts t 8) dTs (after_tensorCopy_234 L g ⟨.tensorCopy 234, w, p, x⟩) := by
  obtain ⟨-, hk, hp⟩ := h
  have hp' := hp
  simp only [AtPos, Tile, Mult, tsSrc, finVal, getLit] at hp'
  have hs := shared_lt hpre
  refine ⟨.ts t 9, ⟨rfl, ?_, ?_⟩, (by led_of t), Step.ts t 8 9 rfl⟩
  · keep_of hk [after_tensorCopy_234]
  · pos_facts [after_tensorCopy_234] [hp']

theorem st_ts_9 (hpre : Pre P L mem0) (t : Nat)
    (h : RefAt P g (.ts t 9) ⟨.tensorCopy 235, w, p, x⟩) :
    Succ P g (.ts t 9) dTs (after_tensorCopy_235 L g ⟨.tensorCopy 235, w, p, x⟩) := by
  obtain ⟨-, hk, hp⟩ := h
  have hp' := hp
  simp only [AtPos, Tile, Mult, tsSrc, finVal, getLit] at hp'
  have hs := shared_lt hpre
  refine ⟨.ts t 10, ⟨rfl, ?_, ?_⟩, (by led_of t), Step.ts t 9 10 rfl⟩
  · keep_of hk [after_tensorCopy_235]
  · pos_facts [after_tensorCopy_235] [hp']

theorem st_ts_10 (hpre : Pre P L mem0) (t : Nat)
    (h : RefAt P g (.ts t 10) ⟨.tensorCopy 236, w, p, x⟩) :
    Succ P g (.ts t 10) dTs (after_tensorCopy_236 L g ⟨.tensorCopy 236, w, p, x⟩) := by
  obtain ⟨-, hk, hp⟩ := h
  have hp' := hp
  simp only [AtPos, Tile, Mult, tsSrc, finVal, getLit] at hp'
  have hs := shared_lt hpre
  refine ⟨.ts t 11, ⟨rfl, ?_, ?_⟩, (by led_of t), Step.ts t 10 11 rfl⟩
  · keep_of hk [after_tensorCopy_236]
  · pos_facts [after_tensorCopy_236] [hp']

theorem st_ts_11 (hpre : Pre P L mem0) (t : Nat)
    (h : RefAt P g (.ts t 11) ⟨.tensorCopy 237, w, p, x⟩) :
    Succ P g (.ts t 11) dTs (after_tensorCopy_237 L g ⟨.tensorCopy 237, w, p, x⟩) := by
  obtain ⟨-, hk, hp⟩ := h
  have hp' := hp
  simp only [AtPos, Tile, Mult, tsSrc, finVal, getLit] at hp'
  have hs := shared_lt hpre
  refine ⟨.ts t 12, ⟨rfl, ?_, ?_⟩, (by led_of t), Step.ts t 11 12 rfl⟩
  · keep_of hk [after_tensorCopy_237]
  · pos_facts [after_tensorCopy_237] [hp']

theorem st_ts_12 (hpre : Pre P L mem0) (t : Nat)
    (h : RefAt P g (.ts t 12) ⟨.tensorCopy 238, w, p, x⟩) :
    Succ P g (.ts t 12) dTs (after_tensorCopy_238 L g ⟨.tensorCopy 238, w, p, x⟩) := by
  obtain ⟨-, hk, hp⟩ := h
  have hp' := hp
  simp only [AtPos, Tile, Mult, tsSrc, finVal, getLit] at hp'
  have hs := shared_lt hpre
  refine ⟨.ts t 13, ⟨rfl, ?_, ?_⟩, (by led_of t), Step.ts t 12 13 rfl⟩
  · keep_of hk [after_tensorCopy_238]
  · pos_facts [after_tensorCopy_238] [hp']

theorem st_ts_13 (hpre : Pre P L mem0) (t : Nat)
    (h : RefAt P g (.ts t 13) ⟨.tensorCopy 239, w, p, x⟩) :
    Succ P g (.ts t 13) dTs (after_tensorCopy_239 L g ⟨.tensorCopy 239, w, p, x⟩) := by
  obtain ⟨-, hk, hp⟩ := h
  have hp' := hp
  simp only [AtPos, Tile, Mult, tsSrc, finVal, getLit] at hp'
  have hs := shared_lt hpre
  refine ⟨.ts t 14, ⟨rfl, ?_, ?_⟩, (by led_of t), Step.ts t 13 14 rfl⟩
  · keep_of hk [after_tensorCopy_239]
  · pos_facts [after_tensorCopy_239] [hp']

theorem st_ts_14 (hpre : Pre P L mem0) (t : Nat)
    (h : RefAt P g (.ts t 14) ⟨.tensorCopy 240, w, p, x⟩) :
    Succ P g (.ts t 14) dTs (after_tensorCopy_240 L g ⟨.tensorCopy 240, w, p, x⟩) := by
  obtain ⟨-, hk, hp⟩ := h
  have hp' := hp
  simp only [AtPos, Tile, Mult, tsSrc, finVal, getLit] at hp'
  have hs := shared_lt hpre
  refine ⟨.ts t 15, ⟨rfl, ?_, ?_⟩, (by led_of t), Step.ts t 14 15 rfl⟩
  · keep_of hk [after_tensorCopy_240]
  · pos_facts [after_tensorCopy_240] [hp']

theorem st_ts_15 (hpre : Pre P L mem0) (t : Nat)
    (h : RefAt P g (.ts t 15) ⟨.tensorCopy 241, w, p, x⟩) :
    Succ P g (.ts t 15) dTs (after_tensorCopy_241 L g ⟨.tensorCopy 241, w, p, x⟩) :=
  ⟨.commit t, ⟨rfl, Keep.of_w h.keep rfl rfl rfl rfl rfl rfl, h.pos.1, h.pos.2.1⟩,
    (by led_of t), Step.commit t⟩

theorem st_gst_0 (t row c : Nat) (h : RefAt P g (.gst t row c 0) ⟨.store 10, w, p, x⟩) :
    Succ P g (.gst t row c 0) dGst (after_store_10 L g ⟨.store 10, w, p, x⟩) :=
  ⟨.gst t row c 1, ⟨rfl, (row_same h.keep h.pos).1, (row_same h.keep h.pos).2⟩,
    (by led_of t), Step.gst t row c 0 1 rfl⟩

theorem st_gst_1 (t row c : Nat) (h : RefAt P g (.gst t row c 1) ⟨.store 11, w, p, x⟩) :
    Succ P g (.gst t row c 1) dGst (after_store_11 L g ⟨.store 11, w, p, x⟩) :=
  ⟨.gst t row c 2, ⟨rfl, (row_same h.keep h.pos).1, (row_same h.keep h.pos).2⟩,
    (by led_of t), Step.gst t row c 1 2 rfl⟩

theorem st_gst_2 (t row c : Nat) (h : RefAt P g (.gst t row c 2) ⟨.store 12, w, p, x⟩) :
    Succ P g (.gst t row c 2) dGst (after_store_12 L g ⟨.store 12, w, p, x⟩) :=
  ⟨.gst t row c 3, ⟨rfl, (row_same h.keep h.pos).1, (row_same h.keep h.pos).2⟩,
    (by led_of t), Step.gst t row c 2 3 rfl⟩

theorem st_gst_3 (t row c : Nat) (h : RefAt P g (.gst t row c 3) ⟨.store 13, w, p, x⟩) :
    Succ P g (.gst t row c 3) dGst (after_store_13 L g ⟨.store 13, w, p, x⟩) :=
  ⟨.gst t row c 4, ⟨rfl, (row_same h.keep h.pos).1, (row_same h.keep h.pos).2⟩,
    (by led_of t), Step.gst t row c 3 4 rfl⟩

theorem st_gst_4 (t row c : Nat) (h : RefAt P g (.gst t row c 4) ⟨.store 14, w, p, x⟩) :
    Succ P g (.gst t row c 4) dGst (after_store_14 L g ⟨.store 14, w, p, x⟩) :=
  ⟨.gst t row c 5, ⟨rfl, (row_same h.keep h.pos).1, (row_same h.keep h.pos).2⟩,
    (by led_of t), Step.gst t row c 4 5 rfl⟩

theorem st_gst_5 (t row c : Nat) (h : RefAt P g (.gst t row c 5) ⟨.store 15, w, p, x⟩) :
    Succ P g (.gst t row c 5) dGst (after_store_15 L g ⟨.store 15, w, p, x⟩) :=
  ⟨.gst t row c 6, ⟨rfl, (row_same h.keep h.pos).1, (row_same h.keep h.pos).2⟩,
    (by led_of t), Step.gst t row c 5 6 rfl⟩

theorem st_gst_6 (t row c : Nat) (h : RefAt P g (.gst t row c 6) ⟨.store 16, w, p, x⟩) :
    Succ P g (.gst t row c 6) dGst (after_store_16 L g ⟨.store 16, w, p, x⟩) :=
  ⟨.gst t row c 7, ⟨rfl, (row_same h.keep h.pos).1, (row_same h.keep h.pos).2⟩,
    (by led_of t), Step.gst t row c 6 7 rfl⟩

/-- **A tensor store of a full tile**, for every `i`: the successor of the machine. -/
theorem step_ts (hpre : Pre P L mem0) (t : Nat) (i : Fin 16)
    (hr : RefAt P g (.ts t i) ⟨(Pos.ts t i).site, w, p, x⟩) {e : Event} {s' : D}
    (hn : Thread.next L g ⟨(Pos.ts t i).site, w, p, x⟩ e = some (some s')) :
    Succ P g (.ts t i) dTs s' := by
  fin_cases i
  · obtain rfl := Option.some.inj (Option.some.inj
      ((next_tensorCopy_226 (L := L) (g := g) _ _ _ _).symm.trans hn))
    exact st_ts_0 hpre t hr
  · obtain rfl := Option.some.inj (Option.some.inj
      ((next_tensorCopy_227 (L := L) (g := g) _ _ _ _).symm.trans hn))
    exact st_ts_1 hpre t hr
  · obtain rfl := Option.some.inj (Option.some.inj
      ((next_tensorCopy_228 (L := L) (g := g) _ _ _ _).symm.trans hn))
    exact st_ts_2 hpre t hr
  · obtain rfl := Option.some.inj (Option.some.inj
      ((next_tensorCopy_229 (L := L) (g := g) _ _ _ _).symm.trans hn))
    exact st_ts_3 hpre t hr
  · obtain rfl := Option.some.inj (Option.some.inj
      ((next_tensorCopy_230 (L := L) (g := g) _ _ _ _).symm.trans hn))
    exact st_ts_4 hpre t hr
  · obtain rfl := Option.some.inj (Option.some.inj
      ((next_tensorCopy_231 (L := L) (g := g) _ _ _ _).symm.trans hn))
    exact st_ts_5 hpre t hr
  · obtain rfl := Option.some.inj (Option.some.inj
      ((next_tensorCopy_232 (L := L) (g := g) _ _ _ _).symm.trans hn))
    exact st_ts_6 hpre t hr
  · obtain rfl := Option.some.inj (Option.some.inj
      ((next_tensorCopy_233 (L := L) (g := g) _ _ _ _).symm.trans hn))
    exact st_ts_7 hpre t hr
  · obtain rfl := Option.some.inj (Option.some.inj
      ((next_tensorCopy_234 (L := L) (g := g) _ _ _ _).symm.trans hn))
    exact st_ts_8 hpre t hr
  · obtain rfl := Option.some.inj (Option.some.inj
      ((next_tensorCopy_235 (L := L) (g := g) _ _ _ _).symm.trans hn))
    exact st_ts_9 hpre t hr
  · obtain rfl := Option.some.inj (Option.some.inj
      ((next_tensorCopy_236 (L := L) (g := g) _ _ _ _).symm.trans hn))
    exact st_ts_10 hpre t hr
  · obtain rfl := Option.some.inj (Option.some.inj
      ((next_tensorCopy_237 (L := L) (g := g) _ _ _ _).symm.trans hn))
    exact st_ts_11 hpre t hr
  · obtain rfl := Option.some.inj (Option.some.inj
      ((next_tensorCopy_238 (L := L) (g := g) _ _ _ _).symm.trans hn))
    exact st_ts_12 hpre t hr
  · obtain rfl := Option.some.inj (Option.some.inj
      ((next_tensorCopy_239 (L := L) (g := g) _ _ _ _).symm.trans hn))
    exact st_ts_13 hpre t hr
  · obtain rfl := Option.some.inj (Option.some.inj
      ((next_tensorCopy_240 (L := L) (g := g) _ _ _ _).symm.trans hn))
    exact st_ts_14 hpre t hr
  · obtain rfl := Option.some.inj (Option.some.inj
      ((next_tensorCopy_241 (L := L) (g := g) _ _ _ _).symm.trans hn))
    exact st_ts_15 hpre t hr

/-- **A global store of a chunk**, for every `j`: the successor of the machine. -/
theorem step_gst (hpre : Pre P L mem0) (hg : g < L.threads) (t row c : Nat) (j : Fin 8)
    (hr : RefAt P g (.gst t row c j) ⟨(Pos.gst t row c j).site, w, p, x⟩) {e : Event} {s' : D}
    (hn : Thread.next L g ⟨(Pos.gst t row c j).site, w, p, x⟩ e = some (some s')) :
    Succ P g (.gst t row c j) dGst s' := by
  fin_cases j
  · obtain rfl := Option.some.inj (Option.some.inj
      ((next_store_10 (L := L) (g := g) _ _ _ _).symm.trans hn))
    exact st_gst_0 t row c hr
  · obtain rfl := Option.some.inj (Option.some.inj
      ((next_store_11 (L := L) (g := g) _ _ _ _).symm.trans hn))
    exact st_gst_1 t row c hr
  · obtain rfl := Option.some.inj (Option.some.inj
      ((next_store_12 (L := L) (g := g) _ _ _ _).symm.trans hn))
    exact st_gst_2 t row c hr
  · obtain rfl := Option.some.inj (Option.some.inj
      ((next_store_13 (L := L) (g := g) _ _ _ _).symm.trans hn))
    exact st_gst_3 t row c hr
  · obtain rfl := Option.some.inj (Option.some.inj
      ((next_store_14 (L := L) (g := g) _ _ _ _).symm.trans hn))
    exact st_gst_4 t row c hr
  · obtain rfl := Option.some.inj (Option.some.inj
      ((next_store_15 (L := L) (g := g) _ _ _ _).symm.trans hn))
    exact st_gst_5 t row c hr
  · obtain rfl := Option.some.inj (Option.some.inj
      ((next_store_16 (L := L) (g := g) _ _ _ _).symm.trans hn))
    exact st_gst_6 t row c hr
  · obtain rfl := Option.some.inj (Option.some.inj
      ((next_store_17 (L := L) (g := g) _ _ _ _).symm.trans hn))
    exact st_gst_7 hpre hg t row c hr

/-- **The machine has a successor state at a tensor store**, whatever the event. -/
theorem next_ts (t : Nat) (i : Fin 16) (e : Event) :
    ∃ d', Thread.next L g ⟨(Pos.ts t i).site, w, p, x⟩ e = some (some d') := by
  fin_cases i
  · exact ⟨_, next_tensorCopy_226 (L := L) (g := g) _ _ _ _⟩
  · exact ⟨_, next_tensorCopy_227 (L := L) (g := g) _ _ _ _⟩
  · exact ⟨_, next_tensorCopy_228 (L := L) (g := g) _ _ _ _⟩
  · exact ⟨_, next_tensorCopy_229 (L := L) (g := g) _ _ _ _⟩
  · exact ⟨_, next_tensorCopy_230 (L := L) (g := g) _ _ _ _⟩
  · exact ⟨_, next_tensorCopy_231 (L := L) (g := g) _ _ _ _⟩
  · exact ⟨_, next_tensorCopy_232 (L := L) (g := g) _ _ _ _⟩
  · exact ⟨_, next_tensorCopy_233 (L := L) (g := g) _ _ _ _⟩
  · exact ⟨_, next_tensorCopy_234 (L := L) (g := g) _ _ _ _⟩
  · exact ⟨_, next_tensorCopy_235 (L := L) (g := g) _ _ _ _⟩
  · exact ⟨_, next_tensorCopy_236 (L := L) (g := g) _ _ _ _⟩
  · exact ⟨_, next_tensorCopy_237 (L := L) (g := g) _ _ _ _⟩
  · exact ⟨_, next_tensorCopy_238 (L := L) (g := g) _ _ _ _⟩
  · exact ⟨_, next_tensorCopy_239 (L := L) (g := g) _ _ _ _⟩
  · exact ⟨_, next_tensorCopy_240 (L := L) (g := g) _ _ _ _⟩
  · exact ⟨_, next_tensorCopy_241 (L := L) (g := g) _ _ _ _⟩

/-- **The machine has a successor state at a global store**, whatever the event. -/
theorem next_gst (t row c : Nat) (j : Fin 8) (e : Event) :
    ∃ d', Thread.next L g ⟨(Pos.gst t row c j).site, w, p, x⟩ e = some (some d') := by
  fin_cases j
  · exact ⟨_, next_store_10 (L := L) (g := g) _ _ _ _⟩
  · exact ⟨_, next_store_11 (L := L) (g := g) _ _ _ _⟩
  · exact ⟨_, next_store_12 (L := L) (g := g) _ _ _ _⟩
  · exact ⟨_, next_store_13 (L := L) (g := g) _ _ _ _⟩
  · exact ⟨_, next_store_14 (L := L) (g := g) _ _ _ _⟩
  · exact ⟨_, next_store_15 (L := L) (g := g) _ _ _ _⟩
  · exact ⟨_, next_store_16 (L := L) (g := g) _ _ _ _⟩
  · exact ⟨_, next_store_17 (L := L) (g := g) _ _ _ _⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Store

end
end

section

public section

/-! # Store phase: the events, in closed form

What a thread of the store warp fires at each position of the phase, from the reference
invariant at the position (`RefAt`), the concrete state (`Code.AtD`: the registers hold the
values of the machine's file) and the firing fact of the site's instruction (`Fires`). These
three are what `Frame.fired_site` gives for an event at a followed state.

* `Ev P g pos e`: **the closed-form event of a position**; no alternative of it is an
  undefined-behaviour event.

  | position | instruction | event |
  |---|---|---|
  | `entry` | 1402 `bar.sync 0` | `.bar 0 none .sync` |
  | `wait t` | 2987 `mbarrier.try_wait.parity` | a poll of `fullBar P g (t % 2)` |
  | `ts t i` | `3052 + 2 i` tensor store | the issue of `tileSpec P g t i` through object 10 |
  | `commit t` | 3083 | `.bulkCommit` |
  | `ld0` to `ld3` | 3020 `ld.shared.v4.b32` | the read of element `m` of the chunk (`rdAcc`) |
  | `gst t row c j` | `3025 + j` `st.global.b16` | a write of the two bytes at `wrAcc` |
  | `bwait t` | 3093 | `.bulkWait .read 0` |
  | `arrive t` | 3101 `mbarrier.arrive` | one release arrival on `emptyBar P g (t % 2)` |

* `EvX P g pos x e`: **the exact event** for a state with the opaque slots `x`. It is `Ev`
  at every position but a global store, and none of those events has a data operand: the
  barrier, the poll, the tensor store (`Ref/TensorStore.lean: tensorStore_event`: the map is the
  launch's output map, the source address a multiple of 128, the box aligned and inside the
  tensor), the commit, the four element reads (the address is a multiple of 16 inside the
  thread's own window), the group wait and the arrival (the pointer that `mapa` returned names
  an mbarrier of the thread's own block) are never undefined behaviour. At global store `j` it
  says what is written: with `v = x (gstSrc j)` the value of the 16-bit source register, the
  event is the write of the two bytes of `storeValue 16 v` at `wrAcc`, or the
  undefined-behaviour event with the fault of `storeValue 16 v` when the value cannot be stored
  in 16 bits. This is the only data condition on an event of the phase; the value layer
  discharges it (the source registers hold bfloat16 payloads).
* `ev_at`: **the exact event at every position**, with no premise "the event is not undefined
  behaviour".
* `EvX.ev`, `Ev.noUb`, `EvX.noUb`: an exact event that is not undefined behaviour is the
  closed-form event; a closed-form event is not undefined behaviour; an exact event is not
  undefined behaviour when the stored value is storable.
* `ledEv_ev`: **the ledger of a closed-form event** is what its position counts (`evDelta`).

The address of a global store: the register `%rd1168` holds the address of feature `8 c + 4` of
the output row of token `16 t + row` (`Row`), and store `j` has the displacement `2 j - 8`, so
it writes feature `8 c + j`: the two bytes of `P.outLoc seq head (16 t + row) ⟨8 c + j, _⟩`
(`wrAcc_loc`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Store
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

/-! ### The closed forms -/

/-- **The tensor store of block `i` of 8 features of the full tile `t`** by a thread `g`:
through the map of parameter object 10 (`tma_store_out`) at the coordinates (feature `8 i`,
token `16 t` of the sequence, head), from byte `86912 + 4096 (t % 2) + 256 i` of the shared
window of the thread's block (the `i`-th 256-byte box of output stage `t % 2`). -/
@[expose]
def tileSpec (P : Params) (g t i : Nat) : TensorStore.Spec :=
  storeSpec P (cta g) 10 [8 * i, 16 * t + firstToken P.length (seqOf P g), headOf P g]
    (P.sharedBase + 4096 * (t % 2) + 86912 + 256 * i)

/-- **The footprint of element `m` of the vector load of a chunk**: the four bytes at offset
`4 m` of the 16 bytes of row `row`, features `8 c` to `8 c + 7`, of output stage `t % 2` in the
shared window of the thread's block. -/
@[expose]
def rdAcc (P : Params) (g t row c m : Nat) : Acc :=
  { loc := ⟨.shared, cta g, P.sharedBase + 4096 * (t % 2) + 16 * row + 86912 + 256 * c + 4 * m⟩,
    size := 4, elem := m }

/-- **The footprint of global store `j` of a chunk**: the two bytes of feature `8 c + j` of the
output row of token `16 t + row` of the thread's sequence and head. -/
@[expose]
def wrAcc (P : Params) (g t row c j : Nat) : Acc :=
  { loc := ⟨.global, 0, P.outputBase + 256 * ((firstToken P.length (seqOf P g) + (16 * t + row)) *
      P.heads + headOf P g) + 2 * (8 * c + j)⟩, size := 2, elem := 0 }

/-- The 16-bit source register of global store `j` (`%rs23`, `%rs24`, `%rs21`, `%rs22`,
`%rs19`, `%rs20`, `%rs17`, `%rs18`): store `j` writes half `j % 2` of element `j / 2` of the
vector load. -/
@[expose]
def gstSrc (j : Nat) : Nat := [112, 113, 110, 111, 108, 109, 106, 107].getD j 0

/-- The footprint of a global store is the output location of its token and feature. -/
theorem wrAcc_loc (P : Params) (g t row : Nat) {c j : Nat} (hc : c < 16) (hj : j < 8) :
    (wrAcc P g t row c j).loc =
      P.outLoc (seqOf P g) (headOf P g) (16 * t + row) ⟨8 * c + j, by omega⟩ := rfl

/-- **The event of a position**, in closed form. -/
@[expose]
def Ev (P : Params) (g : Nat) : Pos → Event → Prop
  | .entry, e => e = ⟨1402, .bar 0 none .sync⟩
  | .wait t, e => ∃ ok, e = ⟨2987, .wait (fullBar P g (t % 2)) (t / 2 % 2) ok true .cta⟩
  | .ts t i, e =>
    e = ⟨(Pos.ts t i).site.pc, .tensorStore (P.objectBase 10) (tileSpec P g t i.val)⟩
  | .commit _, e => e = ⟨3083, .bulkCommit⟩
  | .ld0 t row c, e => ∃ bs, bs.length = 4 ∧ e = ⟨3020, .rd (rdAcc P g t row c 0) bs⟩
  | .ld1 t row c _, e => ∃ bs, bs.length = 4 ∧ e = ⟨3020, .rd (rdAcc P g t row c 1) bs⟩
  | .ld2 t row c _ _, e => ∃ bs, bs.length = 4 ∧ e = ⟨3020, .rd (rdAcc P g t row c 2) bs⟩
  | .ld3 t row c _ _ _, e => ∃ bs, bs.length = 4 ∧ e = ⟨3020, .rd (rdAcc P g t row c 3) bs⟩
  | .gst t row c j, e => ∃ bs, e = ⟨3025 + j.val, .wr (wrAcc P g t row c j.val) bs⟩
  | .bwait _, e => e = ⟨3093, .bulkWait .read 0⟩
  | .arrive t, e => e = ⟨3101, .arrive (emptyBar P g (t % 2)) 0 1 true .cta⟩

/-- **The exact event of a position**, given the opaque slots of the state: at a global store
the write of the stored form of the source register, or the undefined behaviour of a source
that cannot be stored in 16 bits; the closed-form event everywhere else. -/
@[expose]
def EvX (P : Params) (g : Nat) (pos : Pos) (x : Nat → Value) (e : Event) : Prop :=
  match pos with
  | .gst t row c j =>
    (∃ v, storeValue 16 (x (gstSrc j.val)) = .ok v ∧
      e = ⟨3025 + j.val, .wr (wrAcc P g t row c j.val) v.toBytes⟩) ∨
    ∃ f, storeValue 16 (x (gstSrc j.val)) = .error f ∧ e = ⟨3025 + j.val, .ub f⟩
  | pos => Ev P g pos e

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {site : Site}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}
  {t : TState} {ins : Instr} {e : Event} {o : Option TState}

/-- An exact event that is not undefined behaviour is the closed-form event. -/
theorem EvX.ev {pos : Pos} (h : EvX P g pos x e) (hub : ∀ pc f, e ≠ ⟨pc, .ub f⟩) :
    Ev P g pos e := by
  cases pos with
  | gst t row c j =>
    rcases h with ⟨v, -, rfl⟩ | ⟨f, -, rfl⟩
    · exact ⟨_, rfl⟩
    · exact absurd rfl (hub _ f)
  | _ => exact h

/-- **No closed-form event of the phase is undefined behaviour.** -/
theorem Ev.noUb {pos : Pos} (h : Ev P g pos e) : ∀ pc f, e ≠ ⟨pc, .ub f⟩ := by
  rintro pc f rfl
  cases pos <;>
    simp only [Ev, Event.mk.injEq, reduceCtorEq, and_false, exists_false, exists_const,
      false_and] at h

/-- **The event of a position is not undefined behaviour** when, at a global store, the source
register holds a value that a 16-bit store can write. -/
theorem EvX.noUb {pos : Pos} (h : EvX P g pos x e)
    (hv : ∀ t row c j, pos = .gst t row c j → ∃ v, storeValue 16 (x (gstSrc j.val)) = .ok v) :
    ∀ pc f, e ≠ ⟨pc, .ub f⟩ := by
  cases pos with
  | gst t row c j =>
    obtain ⟨v, hv⟩ := hv t row c j rfl
    rcases h with ⟨v', -, rfl⟩ | ⟨f, hf, -⟩
    · intro pc f h'
      cases h'
    · rw [hv] at hf
      cases hf
  | _ =>
    simp only [EvX] at h
    exact Ev.noUb h

/-! ### The mbarriers -/

/-- No assumption of the kernel widens the scope of an mbarrier instruction. -/
theorem noWiden (pc : Nat) : Assumptions.all.any (·.clusterScopeMbar pc) = false := rfl

/-- The parity a poll reads from a register that holds 0 or 1. -/
theorem par_toNat {n : Nat} (h : n < 2) : (W n).toNat % 2 = n := by
  rw [toNat_W (by omega)]
  omega

/-- **A poll** whose address register holds the "store full" mbarrier of stage `tt % 2` and
whose parity register holds `tt / 2 % 2`. -/
theorem ev_poll (hpre : Pre P L mem0) {pc pr r q tt : Nat}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mbarWait pr r 0 (.reg q) true .cta)) e o)
    (hr : t.regs r = some (.bits 32 (W (P.sharedBase + 8 * (tt % 2) + 98352))))
    (hq : t.regs q = some (.bits 32 (W (tt / 2 % 2)))) :
    ∃ ok, e = ⟨pc, .wait (fullBar P g (tt % 2)) (tt / 2 % 2) ok true .cta⟩ := by
  have hs := shared_lt hpre
  have ha := hpre.sharedAlignment
  have h2 : tt % 2 < 2 := Nat.mod_lt _ (by decide)
  have h3 : tt / 2 % 2 < 2 := Nat.mod_lt _ (by decide)
  have hm := mbarLoc_b32 (L := L) (g := g) hr (by omega) (by omega)
  have hl : (⟨.shared, g / L.block, P.sharedBase + 8 * (tt % 2) + 98352⟩ : Loc) =
      fullBar P g (tt % 2) := by
    simp only [fullBar, block_div hpre, Loc.mk.injEq, true_and]
    omega
  rw [hl] at hm
  exact waitEvent (P := fun e' => ∃ ok, e' =
      ⟨pc, .wait (fullBar P g (tt % 2)) (tt / 2 % 2) ok true .cta⟩) hf
    (V5.Core.readBits_b32 hq (by omega)) hm (fun ok => ⟨ok, by rw [par_toNat h3]⟩)

/-- An arrival through a `shared::cluster` address (the form of instruction 3101), at a site
where no assumption widens its scope: the object the address names, with the instruction's byte
count, arrival count, release flag and scope. -/
theorem fires_arrive_cluster {base pc : Nat} {off : Int} {tx count : Opnd} {rel : Bool}
    {sc : MbarScope} {st : Option Nat} {m : Loc} {b n : BitVec 64}
    (hm : mbarClusterLoc L g t base off = .ok m) (hb : readBits L g t 32 tx = .ok b)
    (hn : readBits L g t 32 count = .ok n)
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.mbarArrive base off tx count true rel sc st)) e o) :
    e = ⟨pc, .arrive m b.toNat n.toNat rel sc⟩ := by
  simp only [eventTmpl, widenMbarScope, noWiden, Bool.false_eq_true, ↓reduceIte, tmaTmpl, hm, hb,
    hn, bind, Except.bind, pure, Except.pure, ofExec] at hf
  simp only [Fires] at hf
  exact hf.1

/-- An opaque register that is live at a state's site holds the file's slot. -/
theorem reg_x {d : D} (hat : (code L g).AtD d t) {r : Nat} (hr : r ∈ Ref.live d.site.pc)
    (hk : isOpaque r = true) : t.regs r = some (d.x r) := by
  have h := liveReg hat hr
  rw [h, valueOf_opaque hk]

/-- **The arrival** through the pointer that `mapa` returned for the "store empty" mbarrier of
stage `tt % 2`. -/
theorem ev_arrive (hpre : Pre P L mem0) (hg : g < L.threads) {pc r tt : Nat}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.mbarArrive r 0 (.imm 0) (.imm 1) true true .cta none)) e o)
    (hr : t.regs r = some (.ptr 32 false (.shared (cta g) (cta g))
      (W (P.sharedBase + 8 * (tt % 2) + 98368)))) :
    e = ⟨pc, .arrive (emptyBar P g (tt % 2)) 0 1 true .cta⟩ := by
  have hs := shared_lt hpre
  have ha := hpre.sharedAlignment
  have h2 : tt % 2 < 2 := Nat.mod_lt _ (by decide)
  have hcta : g / L.block < L.grid := by
    rw [block_div hpre, hpre.grid]
    exact cta_lt hpre hg
  rw [← block_div hpre (L := L) (g := g)] at hr
  have hm := mbarClusterLoc_ptr (L := L) (g := g) (t := t) (base := r) (cta := g / L.block)
    (a := P.sharedBase + 8 * (tt % 2) + 98368) hr hg hcta rfl (by omega) (by omega)
  have hl : (⟨.shared, g / L.block, P.sharedBase + 8 * (tt % 2) + 98368⟩ : Loc) =
      emptyBar P g (tt % 2) := by
    simp only [emptyBar, block_div hpre, Loc.mk.injEq, true_and]
    omega
  rw [hl] at hm
  exact fires_arrive_cluster (b := truncBits 32 (BitVec.ofInt 64 0))
    (n := truncBits 32 (BitVec.ofInt 64 1)) hm rfl rfl hf

/-! ### A tensor store of a full tile -/

/-- **The event of tensor store `i` of tile `tt`**, from its registers: `src` holds the shared
source address, `rc` the feature coordinate, `%r777` (1083) the token and `%r780` (1086) the
head; the map register `%rd636` (2882) has the static kind "generic address of parameter object
10". It is the issue of `tileSpec`, never undefined behaviour. -/
theorem ev_ts (hpre : Pre P L mem0) (hg : g < L.threads) {i tt pc src rc : Nat} (hi : i < 16)
    (hfull : 16 * tt + 16 ≤ P.length (seqOf P g))
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.cpTensorStore (.reg 2882) [.reg rc, .reg 1083, .reg 1086] src 0 none .tile none)) e o)
    (hat : (code L g).AtD ⟨site, w, p, x⟩ t) (h2882 : 2882 ∈ Ref.live site.pc)
    (hsrc : t.regs src = some (.bits 32 (W (P.sharedBase + 4096 * (tt % 2) + 86912 + 256 * i))))
    (hc0 : t.regs rc = some (.bits 32 (W (8 * i))))
    (hc1 : t.regs 1083 = some (.bits 32 (W (16 * tt + firstToken P.length (seqOf P g)))))
    (hc2 : t.regs 1086 = some (.bits 32 (W (headOf P g)))) :
    e = ⟨pc, .tensorStore (P.objectBase 10) (tileSpec P g tt i)⟩ := by
  have hs := shared_lt hpre
  have ha := hpre.sharedAlignment
  have h2 : tt % 2 < 2 := Nat.mod_lt _ (by decide)
  have h1 := tok_le hpre g
  have h3 := Startup.total_lt hpre
  have hh := headOf_lt hpre hg
  have hH := hpre.headsLt
  have hrm := reg_g hat (r := 2882) h2882 (i := 10) rfl
  rw [tileSpec, ← block_div hpre (L := L) (g := g)]
  exact (tensorStore_event hpre (i := 10) Thread.paramName_10 (rs := [rc, 1083, 1086])
    (vs := [8 * i, 16 * tt + firstToken P.length (seqOf P g), headOf P g]) hf hrm hsrc
    (by omega) (by omega)
    (.cons ⟨hc0, by omega⟩ (.cons ⟨hc1, by omega⟩ (.cons ⟨hc2, by omega⟩ .nil))) rfl
    (show 8 * i * 2 % 16 = 0 by omega)).1

/-! ### The vector load and the global stores of a chunk -/

/-- **An element of the vector load of a chunk**: sub-step `m` of `ld.shared.v4.b32` through
the 32-bit register `r` that holds the chunk's address reads the four bytes of `rdAcc`; the
address is a multiple of 16, so the load is not undefined behaviour. -/
theorem ev_rd (hpre : Pre P L mem0) {pc r tt row c m : Nat} {ds : List Nat}
    (hf : Fires pc (loadTmpl Assumptions.all L g t .shared false 32 ds r 0) e o)
    (hr : t.regs r = some (.bits 32
      (W (P.sharedBase + 4096 * (tt % 2) + 16 * row + 86912 + 256 * c))))
    (hrow : row < 16) (hc : c < 16) (hs : t.sub = m) (hds : ds.length = 4) :
    ∃ bs, bs.length = 4 ∧ e = ⟨pc, .rd (rdAcc P g tt row c m) bs⟩ := by
  have hsh := shared_lt hpre
  have ha := hpre.sharedAlignment
  have h2 : tt % 2 < 2 := Nat.mod_lt _ (by decide)
  refine loadEvent (P := fun e' => ∃ bs, bs.length = 4 ∧
      e' = ⟨pc, .rd (rdAcc P g tt row c m) bs⟩) hf (effAddr_b32 hr (by omega)) hs
    (fun bs hbs => ⟨bs, hbs, ?_⟩) (fun hm => ?_)
  · simp only [rdAcc, Loc.at, block_div hpre, Nat.reduceDiv]
  · exfalso
    simp only [hds, Nat.reduceDiv, Nat.reduceMul] at hm
    omega

/-- **A global store of a chunk**: `st.global.b16` through the 64-bit register `r` that holds
the address of feature `8 c + 4` of the output row, with the displacement `2 j - 8`, of the
value `v` of its source register: the write of the two bytes of the value as a 16-bit store
writes it, or undefined behaviour when the value cannot be stored in 16 bits. The address is
even, so the store is not undefined behaviour because of its address. -/
theorem ev_gst (hpre : Pre P L mem0) (hg : g < L.threads) {pc r src tt row c j : Nat}
    {off : Int} {v : Value}
    (hf : Fires pc (storeTmpl L g t .global 16 r off [.reg src]) e o)
    (hr : t.regs r = some (.bits 64 (W (P.outputBase + 256 *
      ((firstToken P.length (seqOf P g) + (16 * tt + row)) * P.heads + headOf P g) +
      16 * c + 8))))
    (hv : t.regs src = some v) (hrow : 16 * tt + row < P.length (seqOf P g)) (hc : c < 16)
    (hj : j < 8) (hoff : off = (2 * j : Nat) - 8) (hs : t.sub = 0) :
    (∃ v', storeValue 16 v = .ok v' ∧ e = ⟨pc, .wr (wrAcc P g tt row c j) v'.toBytes⟩) ∨
    ∃ f, storeValue 16 v = .error f ∧ e = ⟨pc, .ub f⟩ := by
  have h1 := tok_le hpre g
  have ho := out_le hpre (tok := firstToken P.length (seqOf P g) + (16 * tt + row))
    (h := headOf P g) (by omega) (headOf_lt hpre hg)
  have hal := hpre.outputAlign
  subst hoff
  have hl : (truncBits 64 (W (P.outputBase + 256 *
      ((firstToken P.length (seqOf P g) + (16 * tt + row)) * P.heads + headOf P g) +
      16 * c + 8)) + BitVec.ofInt 64 ((2 * j : Nat) - 8)).toNat =
      P.outputBase + 256 * ((firstToken P.length (seqOf P g) + (16 * tt + row)) * P.heads +
        headOf P g) + 2 * (8 * c + j) := by
    simp only [truncBits, W, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    omega
  have hrv : readValue L g t 16 (.reg src) = .ok v := by
    simp [readValue, readReg, hv, pure, Except.pure]
  have hloc : effAddr L g t .global r ((2 * j : Nat) - 8) =
      .ok (wrAcc P g tt row c j).loc := by
    simp only [wrAcc]
    rw [← hl]
    simp [effAddr, readBits, readReg, hr, bind, Except.bind, pure, Except.pure]
  have align : (wrAcc P g tt row c j).loc.addr % (2 * 1) = 0 := by
    unfold wrAcc
    dsimp only
    omega
  simp only [storeTmpl, hloc, hs, bind, Except.bind, List.length_singleton, Nat.reduceDiv,
    V5.Core.elemAcc_ok (by decide) align, List.getElem?_cons_zero, hrv] at hf
  split at hf
  · rename_i f hval
    exact .inr ⟨f, hval, hf.1⟩
  · rename_i v' hval
    refine .inl ⟨v', hval, hf.1.trans ?_⟩
    simp only [wrAcc, Loc.at, Nat.mul_zero, Nat.add_zero]

/-! ### The event at every position -/

/-- `ts_ev i src rc`: the event of tensor store `i` of the current case, whose source register is
`src` and whose feature-coordinate register is `rc`. -/
syntax "ts_ev " num num num : tactic
set_option hygiene false in
macro_rules
  | `(tactic| ts_ev $i $src $rc) => `(tactic| (
      have r1 := reg_w hat (r := $src) (by lit_mem) (n := 32) rfl
      have r2 := reg_w hat (r := $rc) (by lit_mem) (n := 32) rfl
      have r3 := reg_w hat (r := 1083) (by lit_mem) (n := 32) rfl
      have r4 := reg_w hat (r := 1086) (by lit_mem) (n := 32) rfl
      dsimp only at r1 r2 r3 r4
      rw [hsrc] at r1
      rw [hco] at r2
      rw [h1083] at r3
      rw [h1086] at r4
      exact ev_ts hpre hg (i := $i) (by decide) hfull hf hat (by lit_mem) r1 r2 r3 r4))

/-- `gst_ev j src`: the event of global store `j` of the current case, whose source register is
`src`. -/
syntax "gst_ev " num num : tactic
set_option hygiene false in
macro_rules
  | `(tactic| gst_ev $j $src) => `(tactic| (
      have r1 := reg_w hat (r := 3414) (by lit_mem) (n := 64) rfl
      have r2 := reg_x hat (r := $src) (by lit_mem) rfl
      dsimp only at r1 r2
      rw [k3414] at r1
      rw [eventTmpl, memTmpl_direct_weakStore rfl rfl rfl rfl rfl] at hf
      dsimp only [PTX.DType.width] at hf
      exact ev_gst hpre hg (j := $j) hf r1 r2 (by omega) hc' (by decide) (by decide) hat.2.1))

/-- **The exact event at a position**: from the invariant at the position, the concrete state
and the firing fact of the site's instruction. There is no premise "the event is not undefined
behaviour". -/
theorem ev_at (hpre : Pre P L mem0) (hg : g < L.threads) (pos : Pos)
    (h : RefAt P g pos ⟨pos.site, w, p, x⟩)
    (hat : (code L g).AtD ⟨pos.site, w, p, x⟩ t) (hc : kernel.code[pos.site.pc]? = some ins)
    (hf : Fires pos.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    EvX P g pos x e := by
  obtain ⟨-, hk, h⟩ := h
  cases pos with
  | entry =>
    obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
    exact hf.1
  | wait tt =>
    simp only [AtPos, Tile, Mult] at h
    obtain ⟨⟨-, -, -, -, -, k2113, -, -⟩, k1074, -⟩ := h
    obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
    have r1 := reg_w hat (r := 1074) (by lit_mem) (n := 32) rfl
    have r2 := reg_w hat (r := 2113) (by lit_mem) (n := 32) rfl
    dsimp only at r1 r2
    rw [k1074] at r1
    rw [k2113] at r2
    exact ev_poll hpre hf r1 r2
  | ts tt i =>
    obtain ⟨hT, hfull, h1083, h1086, -, h1082, hsrc⟩ := h
    have hM := hT.2.2.2.2.2.2.2
    simp only [Mult] at hM
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15⟩ := hM
    dsimp only at h1083 h1086 h1082 hsrc
    fin_cases i <;> obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup)) <;>
      simp only [finVal, tsSrc, getLit] at hsrc
    · have hco := h1082
      ts_ev 0 1081 1082
    · have hco := m1
      ts_ev 1 1084 1085
    · have hco := m2
      ts_ev 2 1087 1088
    · have hco := m3
      ts_ev 3 1089 1090
    · have hco := m4
      ts_ev 4 1091 1092
    · have hco := m5
      ts_ev 5 1093 1094
    · have hco := m6
      ts_ev 6 1095 1096
    · have hco := m7
      ts_ev 7 1097 1098
    · have hco := m8
      ts_ev 8 1099 1100
    · have hco := m9
      ts_ev 9 1101 1102
    · have hco := m10
      ts_ev 10 1103 1104
    · have hco := m11
      ts_ev 11 1105 1106
    · have hco := m12
      ts_ev 12 1107 1108
    · have hco := m13
      ts_ev 13 1109 1110
    · have hco := m14
      ts_ev 14 1111 1112
    · have hco := m15
      ts_ev 15 1113 1114
  | commit tt =>
    obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
    exact V5.Domain.fires_bulkCommit hf
  | ld0 tt row c =>
    simp only [AtPos, Row] at h
    obtain ⟨-, hpart, hrow, hc', -, k2116, -, -⟩ := h
    obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
    have r1 := reg_w hat (r := 2116) (by lit_mem) (n := 32) rfl
    dsimp only at r1
    rw [k2116] at r1
    rw [eventTmpl, memTmpl_direct_weakLoad rfl rfl rfl rfl rfl] at hf
    dsimp only [PTX.DType.width] at hf
    exact ev_rd hpre hf r1 (by omega) hc' hat.2.1 rfl
  | ld1 tt row c v0 =>
    simp only [AtPos, Row] at h
    obtain ⟨-, hpart, hrow, hc', -, k2116, -, -⟩ := h
    obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
    have r1 := reg_w hat (r := 2116) (by lit_mem) (n := 32) rfl
    dsimp only at r1
    rw [k2116] at r1
    rw [eventTmpl, memTmpl_direct_weakLoad rfl rfl rfl rfl rfl] at hf
    dsimp only [PTX.DType.width] at hf
    exact ev_rd hpre hf r1 (by omega) hc' hat.2.1 rfl
  | ld2 tt row c v0 v1 =>
    simp only [AtPos, Row] at h
    obtain ⟨-, hpart, hrow, hc', -, k2116, -, -⟩ := h
    obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
    have r1 := reg_w hat (r := 2116) (by lit_mem) (n := 32) rfl
    dsimp only at r1
    rw [k2116] at r1
    rw [eventTmpl, memTmpl_direct_weakLoad rfl rfl rfl rfl rfl] at hf
    dsimp only [PTX.DType.width] at hf
    exact ev_rd hpre hf r1 (by omega) hc' hat.2.1 rfl
  | ld3 tt row c v0 v1 v2 =>
    simp only [AtPos, Row] at h
    obtain ⟨-, hpart, hrow, hc', -, k2116, -, -⟩ := h
    obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
    have r1 := reg_w hat (r := 2116) (by lit_mem) (n := 32) rfl
    dsimp only at r1
    rw [k2116] at r1
    rw [eventTmpl, memTmpl_direct_weakLoad rfl rfl rfl rfl rfl] at hf
    dsimp only [PTX.DType.width] at hf
    exact ev_rd hpre hf r1 (by omega) hc' hat.2.1 rfl
  | gst tt row c j =>
    simp only [AtPos, Row] at h
    obtain ⟨-, hpart, hrow, hc', -, -, -, k3414⟩ := h
    fin_cases j <;> obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
    · gst_ev 0 112
    · gst_ev 1 113
    · gst_ev 2 110
    · gst_ev 3 111
    · gst_ev 4 108
    · gst_ev 5 109
    · gst_ev 6 106
    · gst_ev 7 107
  | bwait tt =>
    obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
    exact hf.1
  | arrive tt =>
    simp only [AtPos] at h
    obtain ⟨-, k3436⟩ := h
    obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
    have r1 := reg_x hat (r := 3436) (by lit_mem) rfl
    dsimp only at r1
    rw [k3436] at r1
    exact ev_arrive hpre hg hf r1

/-! ### The ledger of an event -/

/-- **What the event of a position adds to the ledger**: the sixth `bar.sync 0` at the entry, a
successful poll of the stage's "store full" mbarrier, a tensor store, a commit, a global write,
a bulk-group wait, an arrival on the stage's "store empty" mbarrier; a failed poll and an
element read count nothing. -/
@[expose]
def evDelta : Pos → Event → Led
  | .entry, _ => dBar
  | .wait t, e =>
    match e.kind with
    | .wait _ _ true _ _ => dPoll (t % 2)
    | _ => dZero
  | .ts .., _ => dTs
  | .commit _, _ => dCommit
  | .ld0 .., _ => dZero
  | .ld1 .., _ => dZero
  | .ld2 .., _ => dZero
  | .ld3 .., _ => dZero
  | .gst .., _ => dGst
  | .bwait _, _ => dWait
  | .arrive t, _ => dArr (t % 2)

/-- **The ledger of a closed-form event is what its position counts.** The three mbarriers of
the ledger are distinct objects (offsets 98384, 98352 + 8 o and 98368 + 8 o of the window), so
a poll of "store full" of stage `t % 2` counts for that stage only, and likewise an arrival. -/
theorem ledEv_ev {pos : Pos} (h : Ev P g pos e) : ledEv P g e = evDelta pos e := by
  cases pos with
  | entry => rw [show e = _ from h]; rfl
  | wait tt =>
    obtain ⟨ok, rfl⟩ := h
    cases ok
    · rfl
    · rcases Nat.mod_two_eq_zero_or_one tt with h2 | h2 <;>
        simp [ledEv, evDelta, dPoll, okPoll, sourceWaitSuccess, arrivesOn, sourceArrive,
          Execution.isBarId, isTStore, isCommit, isBWait, isGWrite, fullBar, stateBar, h2]
  | ts tt i => rw [show e = _ from h]; rfl
  | commit tt => rw [show e = _ from h]; rfl
  | ld0 tt row c => obtain ⟨bs, -, rfl⟩ := h; rfl
  | ld1 tt row c v0 => obtain ⟨bs, -, rfl⟩ := h; rfl
  | ld2 tt row c v0 v1 => obtain ⟨bs, -, rfl⟩ := h; rfl
  | ld3 tt row c v0 v1 v2 => obtain ⟨bs, -, rfl⟩ := h; rfl
  | gst tt row c j =>
    obtain ⟨bs, rfl⟩ := h
    simp [ledEv, evDelta, dGst, okPoll, sourceWaitSuccess, arrivesOn, sourceArrive,
      Execution.isBarId, isTStore, isCommit, isBWait, isGWrite, wrAcc]
  | bwait tt => rw [show e = _ from h]; rfl
  | arrive tt =>
    rw [show e = _ from h]
    rcases Nat.mod_two_eq_zero_or_one tt with h2 | h2 <;>
      simp [ledEv, evDelta, dArr, okPoll, sourceWaitSuccess, arrivesOn, sourceArrive,
        Execution.isBarId, isTStore, isCommit, isBWait, isGWrite, emptyBar, h2]

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Store

end
end

section

public section

/-! # Store phase: the invariant along a thread's trace

* `step_at`: from the invariant at a position and a successor of the generated machine
  (`Thread.next … = some (some s')`), the successor is at a successor position of the phase
  (`Step`), or (from the entry or an arrival: `Pos.canExit`) at the exit, and its ledger is
  the old one plus `evDelta pos e`, what the position's event counts. It joins the step
  lemmas of `Steps.lean` and `Family.lean` with the machine's form equations
  (`Thread.next_<site>`); the four element reads of a vector load only change the site.
* `next_at`: **no dead control transition, no breakpoint**: at an invariant state the machine
  has a successor STATE for the event the position fires, except that it declares the thread
  dead after an element read whose bytes do not rebuild to a value, or after the fourth element
  read when the four loaded words do not unpack into pairs of 16-bit halves (`Pos.isRead`).
  These are conditions on the data that the reads returned; the value layer excludes them.
* `event_shape`: the exact event (`EvX`) of an event at a followed state with the invariant of a
  position; `store_good`: event, successor and ledger together.
* `store_inv`: **from a state that satisfies the entry condition `In` at index `k0`, every
  later followed state before an event satisfies `Inv`, or the thread has passed a state that
  satisfies `Out`.** Hypotheses: the precondition, consistency, and that the thread is launched.
  `traces` is the same statement as a link of the chain of phases (`Ref/Chain.lean`).
* `store_followed`: **the successor of an invariant state is followed** (the machine does not
  give up), for every event. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Store
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}

/-- One more event in the ledger. -/
theorem ledOf_snoc {k : Nat} {e : Event} (he : X.get (g, k) = some e) :
    ledOf P g ((X.tr g).take (k + 1)) = ledOf P g ((X.tr g).take k) + ledEv P g e := by
  simp only [ledOf, ledEv, Led.add_def, okPolls, V5.okPolls, arrivals, count_snoc _ he]

/-- The positions of the four element reads of a vector load. -/
@[expose]
def Pos.isRead : Pos → Prop
  | .ld0 .. | .ld1 .. | .ld2 .. | .ld3 .. => True
  | _ => False

/-- **The successor of an invariant state**: at a successor position, or (from the entry or an
arrival only) at the exit. -/
theorem step_at (hpre : Pre P L mem0) (hg : g < L.threads) (pos : Pos)
    (hr : RefAt P g pos ⟨pos.site, w, p, x⟩) {e : Event} {s' : D}
    (hn : Thread.next L g ⟨pos.site, w, p, x⟩ e = some (some s')) :
    Succ P g pos (evDelta pos e) s' ∨ (pos.canExit ∧ Done P g pos (evDelta pos e) s') := by
  cases pos with
  | entry =>
    obtain rfl := Option.some.inj (Option.some.inj
      ((next_bar_5 (L := L) (g := g) _ _ _ _).symm.trans hn))
    exact (st_entry hpre hr).imp_right fun h => ⟨trivial, h⟩
  | wait t =>
    have hn' := (next_mbarWait_9 (L := L) (g := g) _ _ _ _).symm.trans hn
    obtain ⟨pc, kd⟩ := e
    cases kd <;> (try (simp at hn'; done))
    rename_i l q ok acq sc
    obtain rfl := Option.some.inj (Option.some.inj hn')
    cases ok <;> exact .inl (st_wait hpre hg t _ hr)
  | ts t i => exact .inl (step_ts hpre t i hr hn)
  | commit t =>
    obtain rfl := Option.some.inj (Option.some.inj
      ((next_bulkCommit_0 (L := L) (g := g) _ _ _ _).symm.trans hn))
    exact .inl (st_commit hpre t hr)
  | ld0 t row c =>
    have hn' := (next_load_177 (L := L) (g := g) _ _ _ _).symm.trans hn
    obtain ⟨pc, kd⟩ := e
    cases kd <;> (try (simp at hn'; done))
    dsimp only at hn'
    split at hn'
    · obtain rfl := Option.some.inj (Option.some.inj hn')
      exact .inl ⟨.ld1 t row c _, ⟨rfl, (row_same hr.keep hr.pos).1,
        (row_same hr.keep hr.pos).2⟩, (by led_of t [evDelta]), Step.ld0 t row c _⟩
    · cases hn'
  | ld1 t row c v0 =>
    have hn' := (next_loadEl1_0 (L := L) (g := g) _ _ _ _ v0).symm.trans hn
    obtain ⟨pc, kd⟩ := e
    cases kd <;> (try (simp at hn'; done))
    dsimp only at hn'
    split at hn'
    · obtain rfl := Option.some.inj (Option.some.inj hn')
      exact .inl ⟨.ld2 t row c v0 _, ⟨rfl, (row_same hr.keep hr.pos).1,
        (row_same hr.keep hr.pos).2⟩, (by led_of t [evDelta]), Step.ld1 t row c v0 _⟩
    · cases hn'
  | ld2 t row c v0 v1 =>
    have hn' := (next_loadEl2_0 (L := L) (g := g) _ _ _ _ v0 v1).symm.trans hn
    obtain ⟨pc, kd⟩ := e
    cases kd <;> (try (simp at hn'; done))
    dsimp only at hn'
    split at hn'
    · obtain rfl := Option.some.inj (Option.some.inj hn')
      exact .inl ⟨.ld3 t row c v0 v1 _, ⟨rfl, (row_same hr.keep hr.pos).1,
        (row_same hr.keep hr.pos).2⟩, (by led_of t [evDelta]), Step.ld2 t row c v0 v1 _⟩
    · cases hn'
  | ld3 t row c v0 v1 v2 =>
    have hn' := (next_loadEl3_0 (L := L) (g := g) _ _ _ _ v0 v1 v2).symm.trans hn
    obtain ⟨pc, kd⟩ := e
    cases kd <;> (try (simp at hn'; done))
    dsimp only at hn'
    split at hn'
    · unfold across at hn'
      split_ifs at hn'
      obtain rfl := Option.some.inj (Option.some.inj hn')
      exact .inl ⟨.gst t row c 0, ⟨rfl, (row_same hr.keep hr.pos).1,
        (row_same hr.keep hr.pos).2⟩, (by led_of t [evDelta]), Step.ld3 t row c v0 v1 v2⟩
    · cases hn'
  | gst t row c j => exact .inl (step_gst hpre hg t row c j hr hn)
  | bwait t =>
    obtain ⟨d', e', hs⟩ := st_bwait hpre hg t hr
    have hn' := (next_bulkWait_0 (L := L) (g := g) _ _ _ _).symm.trans hn
    rw [e'] at hn'
    obtain rfl := Option.some.inj (Option.some.inj hn')
    exact .inl hs
  | arrive t =>
    obtain rfl := Option.some.inj (Option.some.inj
      ((next_mbarArrive_6 (L := L) (g := g) _ _ _ _).symm.trans hn))
    exact (st_arrive hpre t hr).imp_right fun h => ⟨trivial, h⟩

/-- **No dead control transition, no breakpoint**: at an invariant state, for the event the
position fires, the machine has a successor state; only after an element read may it declare
the thread dead (bytes that do not rebuild, or loaded words that do not unpack: data
conditions). In particular the breakpoints 2981 and 3095 are not reached. -/
theorem next_at (hpre : Pre P L mem0) (hg : g < L.threads) (pos : Pos)
    (hr : RefAt P g pos ⟨pos.site, w, p, x⟩) {e : Event} (hev : EvX P g pos x e) :
    (∃ d', Thread.next L g ⟨pos.site, w, p, x⟩ e = some (some d')) ∨
      (pos.isRead ∧ Thread.next L g ⟨pos.site, w, p, x⟩ e = none) := by
  cases pos with
  | entry => exact .inl ⟨_, next_bar_5 (L := L) (g := g) _ _ _ _⟩
  | wait t =>
    obtain ⟨ok, rfl⟩ := hev
    exact .inl ⟨_, next_mbarWait_9 (L := L) (g := g) _ _ _ _⟩
  | ts t i => exact .inl (next_ts t i e)
  | commit t => exact .inl ⟨_, next_bulkCommit_0 (L := L) (g := g) _ _ _ _⟩
  | ld0 t row c =>
    obtain ⟨bs, -, rfl⟩ := hev
    have hn := next_load_177 (L := L) (g := g) w p x ⟨3020, .rd (rdAcc P g t row c 0) bs⟩
    dsimp only at hn
    cases hv : rebuild 3 bs with
    | ok v =>
      rw [hv] at hn
      exact .inl ⟨_, hn⟩
    | error f =>
      rw [hv] at hn
      exact .inr ⟨trivial, hn⟩
  | ld1 t row c v0 =>
    obtain ⟨bs, -, rfl⟩ := hev
    have hn := next_loadEl1_0 (L := L) (g := g) w p x ⟨3020, .rd (rdAcc P g t row c 1) bs⟩ v0
    dsimp only at hn
    cases hv : rebuild 3 bs with
    | ok v =>
      rw [hv] at hn
      exact .inl ⟨_, hn⟩
    | error f =>
      rw [hv] at hn
      exact .inr ⟨trivial, hn⟩
  | ld2 t row c v0 v1 =>
    obtain ⟨bs, -, rfl⟩ := hev
    have hn := next_loadEl2_0 (L := L) (g := g) w p x ⟨3020, .rd (rdAcc P g t row c 2) bs⟩ v0 v1
    dsimp only at hn
    cases hv : rebuild 3 bs with
    | ok v =>
      rw [hv] at hn
      exact .inl ⟨_, hn⟩
    | error f =>
      rw [hv] at hn
      exact .inr ⟨trivial, hn⟩
  | ld3 t row c v0 v1 v2 =>
    obtain ⟨bs, -, rfl⟩ := hev
    have hn := next_loadEl3_0 (L := L) (g := g) w p x ⟨3020, .rd (rdAcc P g t row c 3) bs⟩
      v0 v1 v2
    dsimp only at hn
    cases hv : rebuild 3 bs with
    | ok v =>
      rw [hv] at hn
      dsimp only at hn
      unfold across at hn
      split_ifs at hn
      · exact .inl ⟨_, hn⟩
      · exact .inr ⟨trivial, hn⟩
    | error f =>
      rw [hv] at hn
      exact .inr ⟨trivial, hn⟩
  | gst t row c j => exact .inl (next_gst t row c j e)
  | bwait t =>
    obtain ⟨d', e', -⟩ := st_bwait hpre hg t hr
    exact .inl ⟨d', (next_bulkWait_0 (L := L) (g := g) _ _ _ _).trans e'⟩
  | arrive t => exact .inl ⟨_, next_mbarArrive_6 (L := L) (g := g) _ _ _ _⟩

/-- The machine does not give up at an invariant state, whatever the event. -/
theorem next_ne (hpre : Pre P L mem0) (hg : g < L.threads) (pos : Pos)
    (hr : RefAt P g pos ⟨pos.site, w, p, x⟩) (e : Event) :
    Thread.next L g ⟨pos.site, w, p, x⟩ e ≠ some none := by
  have some_ne : ∀ {o : Option (Option D)} {d' : D}, o = some (some d') → o ≠ some none := by
    rintro o d' rfl h
    cases h
  cases pos with
  | entry => exact some_ne (next_bar_5 (L := L) (g := g) _ _ _ _)
  | wait t =>
    rw [show Thread.next L g ⟨(Pos.wait t).site, w, p, x⟩ e = _ from
      next_mbarWait_9 (L := L) (g := g) w p x e]
    split <;> (intro h; cases h)
  | ts t i =>
    obtain ⟨d', h⟩ := next_ts (L := L) (g := g) (w := w) (p := p) (x := x) t i e
    exact some_ne h
  | commit t => exact some_ne (next_bulkCommit_0 (L := L) (g := g) _ _ _ _)
  | ld0 t row c =>
    rw [show Thread.next L g ⟨(Pos.ld0 t row c).site, w, p, x⟩ e = _ from
      next_load_177 (L := L) (g := g) w p x e]
    repeat' split
    all_goals (intro h; cases h)
  | ld1 t row c v0 =>
    rw [show Thread.next L g ⟨(Pos.ld1 t row c v0).site, w, p, x⟩ e = _ from
      next_loadEl1_0 (L := L) (g := g) w p x e v0]
    repeat' split
    all_goals (intro h; cases h)
  | ld2 t row c v0 v1 =>
    rw [show Thread.next L g ⟨(Pos.ld2 t row c v0 v1).site, w, p, x⟩ e = _ from
      next_loadEl2_0 (L := L) (g := g) w p x e v0 v1]
    repeat' split
    all_goals (intro h; cases h)
  | ld3 t row c v0 v1 v2 =>
    rw [show Thread.next L g ⟨(Pos.ld3 t row c v0 v1 v2).site, w, p, x⟩ e = _ from
      next_loadEl3_0 (L := L) (g := g) w p x e v0 v1 v2]
    split
    · split
      · exact across_ne _ _
      · intro h; cases h
    · intro h; cases h
  | gst t row c j =>
    obtain ⟨d', h⟩ := next_gst (L := L) (g := g) (w := w) (p := p) (x := x) t row c j e
    exact some_ne h
  | bwait t =>
    obtain ⟨d', e', -⟩ := st_bwait hpre hg t hr
    exact some_ne ((next_bulkWait_0 (L := L) (g := g) _ _ _ _).trans e')
  | arrive t => exact some_ne (next_mbarArrive_6 (L := L) (g := g) _ _ _ _)

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads)
include hpre hX hg

/-- **The exact event at a followed state** with the invariant of a position. -/
theorem event_shape {k : Nat} {e : Event} {s : D} {pos : Pos} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hr : RefAt P g pos s) :
    EvX P g pos s.x e := by
  obtain ⟨site, w, p, x⟩ := s
  obtain rfl : site = pos.site := hr.site
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ :=
    Frame.fired_site (fun g hg => Thread.sound hpre hg) hX he hσ
  exact ev_at hpre hg pos hr hat hc hf

/-- **An event at a state of the invariant**: the position with its register facts and ledger,
the exact event, and that the machine does not give up. -/
theorem store_good {k : Nat} {e : Event} {s : D} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k s) :
    ∃ pos, RefAt P g pos s ∧
      ledOf P g ((X.tr g).take k) = led (P.length (seqOf P g)) pos ∧ EvX P g pos s.x e ∧
      ((∃ d', Thread.next L g s e = some (some d')) ∨
        (pos.isRead ∧ Thread.next L g s e = none)) := by
  obtain ⟨pos, hr, hl⟩ := hI
  have hev := event_shape hpre hX hg he hσ hr
  obtain ⟨site, w, p, x⟩ := s
  obtain rfl : site = pos.site := hr.site
  exact ⟨pos, hr, hl, hev, next_at hpre hg pos hr hev⟩

omit hX in
/-- **The successor of an invariant state is followed**: the machine does not give up there,
for any event. -/
theorem store_followed {k : Nat} {e : Event} {s : D}
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k s) :
    Thread.next L g s e ≠ some none := by
  obtain ⟨pos, hr, -⟩ := hI
  obtain ⟨site, w, p, x⟩ := s
  obtain rfl : site = pos.site := hr.site
  exact next_ne hpre hg pos hr e

/-- **One step of the invariant**, with the successor relation of the positions: from an event
that is not undefined behaviour and a successor state of the machine. -/
theorem inv_step_at {k : Nat} {e : Event} {s s' : D} {pos : Pos} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hr : RefAt P g pos s)
    (hl : ledOf P g ((X.tr g).take k) = led (P.length (seqOf P g)) pos)
    (hub : ∀ pc f, e ≠ ⟨pc, .ub f⟩) (hn : Thread.next L g s e = some (some s')) :
    (∃ pos', RefAt P g pos' s' ∧
        ledOf P g ((X.tr g).take (k + 1)) = led (P.length (seqOf P g)) pos' ∧
        Step (P.length (seqOf P g)) pos pos') ∨ (pos.canExit ∧ Out P X g (k + 1) s') := by
  have hd := ledEv_ev ((event_shape hpre hX hg he hσ hr).ev hub)
  obtain ⟨site, w, p, x⟩ := s
  obtain rfl : site = pos.site := hr.site
  rcases step_at hpre hg pos hr hn with ⟨pos', h1, h2, h3⟩ | ⟨hc, h1, h2⟩
  · exact .inl ⟨pos', h1, by rw [ledOf_snoc he, hl, hd, h2], h3⟩
  · exact .inr ⟨hc, h1, by rw [ledOf_snoc he, hl, hd, h2]⟩

/-- **One step of the invariant.** -/
theorem inv_step {k : Nat} {e : Event} {s s' : D} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k s)
    (hub : ∀ pc f, e ≠ ⟨pc, .ub f⟩) (hn : Thread.next L g s e = some (some s')) :
    Inv P X g (k + 1) s' ∨ Out P X g (k + 1) s' := by
  obtain ⟨pos, hr, hl⟩ := hI
  rcases inv_step_at hpre hX hg he hσ hr hl hub hn with ⟨pos', h1, h2, -⟩ | ⟨-, h⟩
  · exact .inl ⟨pos', h1, h2⟩
  · exact .inr h

/-- **The invariant of the store phase along a trace**: after a state with the entry condition
at index `k0`, every followed state before an event has the invariant, or the thread has passed
the exit (at an index from `k0` on). -/
theorem store_inv {k0 : Nat} {s0 : D}
    (h0 : Frame.stateAt (code L) X g k0 = some (some s0)) (hin : In P X g k0 s0) {k : Nat}
    {s : D} (hk0 : k0 ≤ k) (hk : k < (X.tr g).length)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    Inv P X g k s ∨ ∃ j s1, k0 ≤ j ∧ j ≤ k ∧ Frame.stateAt (code L) X g j = some (some s1) ∧
      Out P X g j s1 := by
  have hpos : 0 < k0 := by
    rcases Nat.eq_zero_or_pos k0 with rfl | h
    · have := hin.2
      simp [ledOf, ledEntry] at this
    · exact h
  have key := phase_inv (C := code L) (fun g hg => Thread.sound hpre hg) hX
    (fun k s => k < k0 ∨ Inv P X g k s) (fun j s => k0 ≤ j ∧ Out P X g j s) (.inl hpos) (by
      intro k e s s' t ins o he hσ hI hat hc hf hub hn
      by_cases h1 : k + 1 < k0
      · exact .inl (.inl h1)
      · rcases hI with hlt | hI
        · have hσ' : Frame.stateAt (code L) X g (k + 1) = some (some s') := by
            rw [Frame.stateAt_succ he, hσ]
            exact hn
          obtain rfl : k + 1 = k0 := by omega
          obtain rfl : s' = s0 := Option.some.inj (Option.some.inj (hσ'.symm.trans h0))
          exact .inl (.inr hin.inv)
        · rcases inv_step hpre hX hg he hσ hI hub hn with h | h
          · exact .inl (.inr h)
          · exact .inr ⟨by omega, h⟩) k s hk hσ
  rcases key with (hlt | hI) | ⟨j, hj, s1, h1, h2, h3⟩
  · omega
  · exact .inl hI
  · exact .inr ⟨j, s1, h2, hj, h1, h3⟩

end

/-- **The store phase traces**: `store_inv` in the form of the chain. The entry condition
contains `warp g = 5`; there is no other hypothesis than the precondition, consistency and that
the thread is launched. -/
theorem traces (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hg : g < L.threads) : (phase P L X g).Traces X := by
  intro k0 s0 k s h0 hin hk0 hk hσ
  rcases store_inv hpre hX hg (Ref.at_iff.mp h0) hin hk0 hk (Ref.at_iff.mp hσ) with
    h | ⟨j, s1, h1, h2, h3, h4⟩
  · exact .inl h
  · exact .inr ⟨j, s1, h1, h2, Ref.at_iff.mpr h3, h4⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Store

end
end

section

public section

/-! # Store phase: from one trace position to its neighbours

The invariant `Inv` speaks about one trace position. Several contract fields relate two
positions of a thread ("the write is the fifth event after the vector load", "between the store
and the arrival there is a group wait"). This file has the tools for that, all from the
invariant, the explicit successor relation of the positions (`Step`, `Steps.lean`) and the
ledger; tracking (`Frame.Tracked`) is not assumed anywhere.

* `Entered P L X g k0`: the thread is at the entry of the phase before its event `k0` (the
  entry condition `In` at a followed state). `Left P L X g k0 k`: it has left the phase at a
  position between `k0` and `k` (the exit condition `Out` at a followed state).
* `Pos.tile`: the tile of a position (0 at the entry); `tile_of`, `lead_of`: a position other
  than the entry is a position of the store leader inside a tile of its sequence.
* `not_out`: **inside the phase means not past it**: a position with the invariant has no exit
  condition at or before it (the exit ledger has more `bar.sync 0` than the entry and more
  arrivals than any tile).
* `inv_before`: the invariant at a position gives the invariant at every earlier position from
  the entry on.
* `pos_unique`: **a state and a ledger determine the position.**
* `pred`: **one step back**: the state before a position other than the entry is at a
  predecessor position (`Step`), with its invariant.
* `succ`: **one step forward**: when a later event of the thread is not undefined behaviour,
  the state after an invariant state is at a successor position with its invariant, or it is
  the exit.
* `InChunk t row c n pos`: the position is the `n`-th of the twelve positions of the chunk
  `(t, row, c)` of a partial tile (four element reads, eight global stores).
* `chunk_back`: a state at the `n`-th position of a chunk was at the chunk's vector load `n`
  events earlier. `chunk_fwd`: from the vector load of a chunk, the state `n ≤ 11` events later
  is at the `n`-th position of the chunk, when an event exists there that is not undefined
  behaviour. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Store
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-! ### Positions -/

/-- **The tile of a position**: 0 at the entry, the tile being stored elsewhere. -/
@[expose]
def Pos.tile : Pos → Nat
  | .entry => 0
  | .wait t => t
  | .ts t _ => t
  | .commit t => t
  | .ld0 t _ _ => t
  | .ld1 t _ _ _ => t
  | .ld2 t _ _ _ _ => t
  | .ld3 t _ _ _ _ _ => t
  | .gst t _ _ _ => t
  | .bwait t => t
  | .arrive t => t

/-- A state at a position other than the entry has the registers of the tile loop. -/
theorem tile_of {pos : Pos} {d : D} (hr : RefAt P g pos d) (hp : pos ≠ .entry) :
    Tile P g pos.tile d := by
  have h := hr.pos
  cases pos with
  | entry => exact absurd rfl hp
  | _ => exact h.1

/-- **A position other than the entry is the store leader's, inside a tile of its sequence.** -/
theorem lead_of {pos : Pos} {d : D} (hr : RefAt P g pos d) (hp : pos ≠ .entry) :
    lane g = 0 ∧ pos.tile < tiles (P.length (seqOf P g)) :=
  ⟨(tile_of hr hp).1, (tile_of hr hp).2.1⟩

/-- No position of the phase is at the exit site. -/
theorem site_ne_exit (pos : Pos) : pos.site ≠ .bar 7 := by
  cases pos <;> simp [Pos.site]

/-! ### Projections of the ledger of a position -/

theorem led_bars {len : Nat} {pos : Pos} (hp : pos ≠ .entry) : (led len pos).bars = 6 := by
  cases pos <;> first
    | exact absurd rfl hp
    | rfl
    | (simp only [led]; split_ifs <;> rfl)

theorem led_pollS (len : Nat) (pos : Pos) : (led len pos).pollS = 1 := by
  cases pos <;> first
    | rfl
    | (simp only [led]; split_ifs <;> rfl)

/-- The arrivals on the two "store empty" mbarriers before a position: one per earlier tile. -/
theorem led_arr {len : Nat} {pos : Pos} (hp : pos ≠ .entry) :
    (led len pos).arrE0 = (pos.tile + 1) / 2 ∧ (led len pos).arrE1 = pos.tile / 2 := by
  cases pos <;> first
    | exact absurd rfl hp
    | exact ⟨rfl, rfl⟩
    | (simp only [led]; split_ifs <;> exact ⟨rfl, rfl⟩)

/-- The successful polls of the two "store full" mbarriers before a position: one per earlier
tile, and the tile's own after its poll. -/
theorem led_poll {len : Nat} {pos : Pos} (hp : pos ≠ .entry) :
    (led len pos).pollF0 + (led len pos).pollF1 =
      pos.tile + (match pos with | .wait _ => 0 | _ => 1) := by
  cases pos <;> first
    | exact absurd rfl hp
    | (simp only [led, ledIn, Pos.tile]; omega)
    | (simp only [led, ledIn, Pos.tile]; split_ifs <;> simp only [] <;> omega)

/-- The ledger of the exit of the store leader of a nonempty sequence. -/
theorem ledExit_lead (hl : lane g = 0) (hlen : 1 ≤ P.length (seqOf P g)) :
    ledExit P g = ⟨6, 1, (tiles (P.length (seqOf P g)) + 1) / 2,
      tiles (P.length (seqOf P g)) / 2, (tiles (P.length (seqOf P g)) + 1) / 2,
      tiles (P.length (seqOf P g)) / 2, 16 * (P.length (seqOf P g) / 16),
      P.length (seqOf P g) / 16, tiles (P.length (seqOf P g)),
      128 * (P.length (seqOf P g) % 16)⟩ := by
  simp only [ledExit, hl, hlen, and_self, ↓reduceIte]

theorem ledExit_bars (P : Params) (g : Nat) : (ledExit P g).bars = 6 := by
  unfold ledExit
  split_ifs <;> rfl

/-- A count over a shorter prefix is at most the count over a longer one. -/
theorem take_count_le (c : Event → Bool) {j k : Nat} (h : j ≤ k) :
    ((X.tr g).take j).countP c ≤ ((X.tr g).take k).countP c :=
  (List.take_sublist_take_left h).countP_le

/-! ### Inside the phase -/

/-- **The thread is at the entry of the store phase before its event `k0`**: the entry
condition `In` (`Interface.lean`) holds at a followed state. The phases before this one prove
it for every thread of the store warp. -/
@[expose]
def Entered (P : Params) (L : Launch) (X : Execution) (g k0 : Nat) : Prop :=
  ∃ s0, Frame.stateAt (code L) X g k0 = some (some s0) ∧ In P X g k0 s0

/-- **The thread has left the store phase** at a position between `k0` and `k`: the exit
condition `Out` held at a followed state there. -/
@[expose]
def Left (P : Params) (L : Launch) (X : Execution) (g k0 k : Nat) : Prop :=
  ∃ j s1, k0 ≤ j ∧ j ≤ k ∧ Frame.stateAt (code L) X g j = some (some s1) ∧ Out P X g j s1

/-- The entry is not the start of the trace: five `bar.sync 0` precede it. -/
theorem Entered.pos {k0 : Nat} (h : Entered P L X g k0) : 0 < k0 := by
  obtain ⟨s0, -, hin⟩ := h
  rcases Nat.eq_zero_or_pos k0 with rfl | h
  · have := hin.2
    simp [ledOf, ledEntry] at this
  · exact h

/-- **Inside the phase means not past it**: a position with its ledger excludes the exit
condition at the same or an earlier trace position. -/
theorem not_out {k j : Nat} {s s1 : D} {pos : Pos} (hr : RefAt P g pos s)
    (hl : ledOf P g ((X.tr g).take k) = led (P.length (seqOf P g)) pos)
    (ho : Out P X g j s1) (hj : j ≤ k) : False := by
  by_cases hp : pos = .entry
  · have h1 : ((X.tr g).take j).countP (Execution.isBarId 0) = 6 :=
      (congrArg Led.bars ho.2).trans (ledExit_bars P g)
    have h2 : ((X.tr g).take k).countP (Execution.isBarId 0) = 5 := by
      have := congrArg Led.bars hl
      rw [hp] at this
      exact this
    have := take_count_le (X := X) (g := g) (Execution.isBarId 0) hj
    omega
  · obtain ⟨hl0, ht⟩ := lead_of hr hp
    have hlen : 1 ≤ P.length (seqOf P g) := by
      unfold tiles at ht
      omega
    have he := ho.2
    rw [ledExit_lead hl0 hlen] at he
    have a0 : arrivals (emptyBar P g 0) ((X.tr g).take j) = _ := congrArg Led.arrE0 he
    have a1 : arrivals (emptyBar P g 1) ((X.tr g).take j) = _ := congrArg Led.arrE1 he
    have b0 : arrivals (emptyBar P g 0) ((X.tr g).take k) = _ :=
      (congrArg Led.arrE0 hl).trans (led_arr hp).1
    have b1 : arrivals (emptyBar P g 1) ((X.tr g).take k) = _ :=
      (congrArg Led.arrE1 hl).trans (led_arr hp).2
    have c0 := take_count_le (X := X) (g := g) (arrivesOn (emptyBar P g 0)) hj
    have c1 := take_count_le (X := X) (g := g) (arrivesOn (emptyBar P g 1)) hj
    simp only [arrivals] at a0 a1 b0 b1
    omega

/-- Two positions other than the entry with one ledger are in one tile. -/
theorem tile_eq {len : Nat} {pos pos' : Pos} (hp : pos ≠ .entry) (hp' : pos' ≠ .entry)
    (hl : led len pos = led len pos') : pos.tile = pos'.tile := by
  have a := led_arr (len := len) hp
  have b := led_arr (len := len) hp'
  rw [hl] at a
  have h0 := a.1.symm.trans b.1
  have h1 := a.2.symm.trans b.2
  omega

/-- **A state and a ledger determine the position**: two positions whose register facts hold
of one state and whose ledgers agree are one. -/
theorem pos_unique {pos pos' : Pos} {d : D} (h1 : RefAt P g pos d) (h2 : RefAt P g pos' d)
    (hl : led (P.length (seqOf P g)) pos = led (P.length (seqOf P g)) pos') : pos = pos' := by
  have hs : pos.site = pos'.site := h1.site.symm.trans h2.site
  have p1 := h1.pos
  have p2 := h2.pos
  have eg := congrArg Led.gstores hl
  cases pos with
  | entry => cases pos' <;> first | rfl | exact absurd hs (by simp [Pos.site])
  | wait t =>
    cases pos' with
    | wait t' =>
      have ht := tile_eq (by intro h; cases h) (by intro h; cases h) hl
      simp only [Pos.tile] at ht
      rw [ht]
    | _ => exact absurd hs (by simp [Pos.site])
  | ts t i =>
    cases pos' with
    | ts t' i' =>
      have ht := tile_eq (by intro h; cases h) (by intro h; cases h) hl
      simp only [Pos.tile] at ht
      have hi : i = i' := by
        simp only [Pos.site, Site.tensorCopy.injEq, Fin.mk.injEq] at hs
        exact Fin.ext (by omega)
      rw [ht, hi]
    | _ => exact absurd hs (by simp [Pos.site])
  | commit t =>
    cases pos' with
    | commit t' =>
      have ht := tile_eq (by intro h; cases h) (by intro h; cases h) hl
      simp only [Pos.tile] at ht
      rw [ht]
    | _ => exact absurd hs (by simp [Pos.site])
  | ld0 t r c =>
    cases pos' with
    | ld0 t' r' c' =>
      have ht := tile_eq (by intro h; cases h) (by intro h; cases h) hl
      simp only [Pos.tile] at ht
      have hc1 : c < 16 := p1.2.2.2.1
      have hc2 : c' < 16 := p2.2.2.2.1
      simp only [led, ledIn] at eg
      obtain ⟨rfl, rfl⟩ : r = r' ∧ c = c' := by constructor <;> omega
      rw [ht]
    | _ => exact absurd hs (by simp [Pos.site])
  | ld1 t r c v0 =>
    cases pos' with
    | ld1 t' r' c' v0' =>
      have ht := tile_eq (by intro h; cases h) (by intro h; cases h) hl
      simp only [Pos.tile] at ht
      have hc1 : c < 16 := p1.2.2.2.1
      have hc2 : c' < 16 := p2.2.2.2.1
      simp only [led, ledIn] at eg
      obtain ⟨rfl, rfl⟩ : r = r' ∧ c = c' := by constructor <;> omega
      simp only [Pos.site, Site.loadEl1.injEq, true_and] at hs
      rw [ht, hs]
    | _ => exact absurd hs (by simp [Pos.site])
  | ld2 t r c v0 v1 =>
    cases pos' with
    | ld2 t' r' c' v0' v1' =>
      have ht := tile_eq (by intro h; cases h) (by intro h; cases h) hl
      simp only [Pos.tile] at ht
      have hc1 : c < 16 := p1.2.2.2.1
      have hc2 : c' < 16 := p2.2.2.2.1
      simp only [led, ledIn] at eg
      obtain ⟨rfl, rfl⟩ : r = r' ∧ c = c' := by constructor <;> omega
      simp only [Pos.site, Site.loadEl2.injEq, true_and] at hs
      rw [ht, hs.1, hs.2]
    | _ => exact absurd hs (by simp [Pos.site])
  | ld3 t r c v0 v1 v2 =>
    cases pos' with
    | ld3 t' r' c' v0' v1' v2' =>
      have ht := tile_eq (by intro h; cases h) (by intro h; cases h) hl
      simp only [Pos.tile] at ht
      have hc1 : c < 16 := p1.2.2.2.1
      have hc2 : c' < 16 := p2.2.2.2.1
      simp only [led, ledIn] at eg
      obtain ⟨rfl, rfl⟩ : r = r' ∧ c = c' := by constructor <;> omega
      simp only [Pos.site, Site.loadEl3.injEq, true_and] at hs
      rw [ht, hs.1, hs.2.1, hs.2.2]
    | _ => exact absurd hs (by simp [Pos.site])
  | gst t r c j =>
    cases pos' with
    | gst t' r' c' j' =>
      have ht := tile_eq (by intro h; cases h) (by intro h; cases h) hl
      simp only [Pos.tile] at ht
      have hc1 : c < 16 := p1.2.2.2.1
      have hc2 : c' < 16 := p2.2.2.2.1
      have hj : j = j' := by
        simp only [Pos.site, Site.store.injEq, Fin.mk.injEq] at hs
        exact Fin.ext (by omega)
      subst hj
      simp only [led, ledIn] at eg
      obtain ⟨rfl, rfl⟩ : r = r' ∧ c = c' := by constructor <;> omega
      rw [ht]
    | _ => exact absurd hs (by simp [Pos.site])
  | bwait t =>
    cases pos' with
    | bwait t' =>
      have ht := tile_eq (by intro h; cases h) (by intro h; cases h) hl
      simp only [Pos.tile] at ht
      rw [ht]
    | _ => exact absurd hs (by simp [Pos.site])
  | arrive t =>
    cases pos' with
    | arrive t' =>
      have ht := tile_eq (by intro h; cases h) (by intro h; cases h) hl
      simp only [Pos.tile] at ht
      rw [ht]
    | _ => exact absurd hs (by simp [Pos.site])

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads)
include hpre hX hg

/-- **The invariant from the entry on**: `store_inv` for a thread that entered. -/
theorem inv_at {k0 k : Nat} {s : D} (hen : Entered P L X g k0) (hk0 : k0 ≤ k)
    (hk : k < (X.tr g).length) (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    Inv P X g k s ∨ Left P L X g k0 k := by
  obtain ⟨s0, h0, hin⟩ := hen
  exact store_inv hpre hX hg h0 hin hk0 hk hσ

/-- **The invariant at a position gives the invariant at every earlier position** from the
entry on. -/
theorem inv_before {k0 k k' : Nat} {s' : D} {pos' : Pos} (hen : Entered P L X g k0)
    (hk0 : k0 ≤ k) (hkk : k ≤ k') (hk : k < (X.tr g).length)
    (hσ' : Frame.stateAt (code L) X g k' = some (some s')) (hr' : RefAt P g pos' s')
    (hl' : ledOf P g ((X.tr g).take k') = led (P.length (seqOf P g)) pos') :
    ∃ s, Frame.stateAt (code L) X g k = some (some s) ∧ Inv P X g k s := by
  obtain ⟨s, hσ⟩ := followed_of_le hσ' hkk
  rcases inv_at hpre hX hg hen hk0 hk hσ with h | ⟨j, s1, -, hj, -, ho⟩
  · exact ⟨s, hσ, h⟩
  · exact (not_out hr' hl' ho (by omega)).elim

/-- **One step back**: the state before a position other than the entry is at a predecessor
position with its register facts and ledger. -/
theorem pred {k0 k : Nat} {s' : D} {pos' : Pos} (hen : Entered P L X g k0) (hk0 : k0 ≤ k)
    (hk : k < (X.tr g).length) (hσ' : Frame.stateAt (code L) X g k = some (some s'))
    (hr' : RefAt P g pos' s')
    (hl' : ledOf P g ((X.tr g).take k) = led (P.length (seqOf P g)) pos')
    (hne : pos' ≠ .entry) :
    0 < k ∧ k0 ≤ k - 1 ∧ ∃ s pos e, Frame.stateAt (code L) X g (k - 1) = some (some s) ∧
      X.get (g, k - 1) = some e ∧ RefAt P g pos s ∧
      ledOf P g ((X.tr g).take (k - 1)) = led (P.length (seqOf P g)) pos ∧
      Step (P.length (seqOf P g)) pos pos' := by
  have hpos := hen.pos
  have hkk : k ≠ k0 := by
    rintro rfl
    obtain ⟨s0, h0, hin⟩ := hen
    have h1 := congrArg Led.bars (hl'.symm.trans hin.2)
    rw [led_bars hne] at h1
    cases h1
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  refine ⟨by omega, by omega, ?_⟩
  obtain ⟨s, hσ, pos, hr, hl⟩ :=
    inv_before hpre hX hg hen (k := j) (by omega) (Nat.le_succ j) (by omega) hσ' hr' hl'
  obtain ⟨e, he⟩ : ∃ e, X.get (g, j) = some e :=
    ⟨_, List.getElem?_eq_getElem (show j < (X.tr g).length by omega)⟩
  obtain ⟨e', he'⟩ : ∃ e', X.get (g, j + 1) = some e' := ⟨_, List.getElem?_eq_getElem hk⟩
  have hub : ∀ pc f, e ≠ ⟨pc, .ub f⟩ := by
    rintro pc f rfl
    have := Ref.le_ub_index hX he he'
    omega
  have hn : Thread.next L g s e = some (some s') := by
    rw [Frame.stateAt_succ he, hσ] at hσ'
    exact hσ'
  rcases inv_step_at hpre hX hg he hσ hr hl hub hn with ⟨pos₁, h1, h2, h3⟩ | ⟨-, hE, -⟩
  · obtain rfl : pos₁ = pos' := pos_unique h1 hr' (h2.symm.trans hl')
    exact ⟨s, pos, e, hσ, he, hr, hl, h3⟩
  · exact absurd (hr'.site.symm.trans hE.site) (site_ne_exit pos')

omit hg in
/-- A later event that is not undefined behaviour keeps the machine from having stopped. -/
theorem alive {k j : Nat} {e' : Event} (he' : X.get (g, j) = some e')
    (hub' : ∀ pc f, e' ≠ ⟨pc, .ub f⟩) (hkj : k ≤ j) :
    Frame.stateAt (code L) X g k ≠ none := by
  intro h
  have hn := Frame.stateAt_none_mono h hkj
  rcases Frame.fired (fun g hg => Thread.sound hpre hg) hX he' with ⟨σ, o, hσ, -⟩ |
    ⟨-, pc, f, rfl⟩
  · rw [hn] at hσ
    cases hσ
  · exact hub' pc f rfl

/-- **One step forward**: when a later event of the thread exists and is not undefined
behaviour, the state after an invariant state is followed, and it is at a successor position
with its register facts and ledger, or it satisfies the exit condition. -/
theorem succ {k j : Nat} {s : D} {pos : Pos} {e e' : Event}
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hr : RefAt P g pos s)
    (hl : ledOf P g ((X.tr g).take k) = led (P.length (seqOf P g)) pos)
    (he : X.get (g, k) = some e) (he' : X.get (g, j) = some e')
    (hub' : ∀ pc f, e' ≠ ⟨pc, .ub f⟩) (hkj : k < j) :
    ∃ s', Frame.stateAt (code L) X g (k + 1) = some (some s') ∧
      Thread.next L g s e = some (some s') ∧
      ((∃ pos', RefAt P g pos' s' ∧
          ledOf P g ((X.tr g).take (k + 1)) = led (P.length (seqOf P g)) pos' ∧
          Step (P.length (seqOf P g)) pos pos') ∨ (pos.canExit ∧ Out P X g (k + 1) s')) := by
  have hub : ∀ pc f, e ≠ ⟨pc, .ub f⟩ := by
    rintro pc f rfl
    have := Ref.le_ub_index hX he he'
    omega
  have ha := alive hpre hX he' hub' (k := k + 1) (by omega)
  have hs := Frame.stateAt_succ (C := code L) he
  rw [hσ] at hs
  have hf := store_followed hpre hg (e := e) hσ ⟨pos, hr, hl⟩
  cases hn : Thread.next L g s e with
  | none =>
    exact absurd (hs.trans hn) ha
  | some o =>
    cases o with
    | none => exact absurd hn hf
    | some s' =>
      exact ⟨s', hs.trans hn, rfl, inv_step_at hpre hX hg he hσ hr hl hub hn⟩

end

/-! ### The twelve positions of a chunk -/

/-- **The position is the `n`-th of the chunk `(t, row, c)`**: the four element reads of the
vector load (`n` from 0 to 3), then the eight global stores (`n = 4 + j`). -/
@[expose]
def InChunk (t row c n : Nat) : Pos → Prop
  | .ld0 t' r' c' => t' = t ∧ r' = row ∧ c' = c ∧ n = 0
  | .ld1 t' r' c' _ => t' = t ∧ r' = row ∧ c' = c ∧ n = 1
  | .ld2 t' r' c' _ _ => t' = t ∧ r' = row ∧ c' = c ∧ n = 2
  | .ld3 t' r' c' _ _ _ => t' = t ∧ r' = row ∧ c' = c ∧ n = 3
  | .gst t' r' c' j => t' = t ∧ r' = row ∧ c' = c ∧ n = 4 + j.val
  | _ => False

variable {t row c n : Nat} {pos pos' : Pos}

theorem InChunk.ne_entry (h : InChunk t row c n pos) : pos ≠ .entry := by
  rintro rfl
  exact h

theorem InChunk.not_exit (h : InChunk t row c n pos) : ¬ pos.canExit := by
  cases pos <;> first | exact h.elim | exact fun h' => h'

/-- The first position of a chunk is its vector load. -/
theorem InChunk.zero (h : InChunk t row c 0 pos) : pos = .ld0 t row c := by
  cases pos <;> simp only [InChunk] at h <;> first
    | exact h.elim
    | (obtain ⟨rfl, rfl, rfl, h4⟩ := h; first | rfl | (exfalso; omega))

/-- The position `4 + j` of a chunk is its global store `j`. -/
theorem InChunk.gst {j : Fin 8} (h : InChunk t row c (4 + j.val) pos) : pos = .gst t row c j := by
  cases pos with
  | gst t' r' c' j' =>
    obtain ⟨rfl, rfl, rfl, h4⟩ := h
    obtain rfl : j = j' := Fin.ext (by omega)
    rfl
  | ld0 t' r' c' => exact absurd h.2.2.2 (by omega)
  | ld1 t' r' c' v0 => exact absurd h.2.2.2 (by omega)
  | ld2 t' r' c' v0 v1 => exact absurd h.2.2.2 (by omega)
  | ld3 t' r' c' v0 v1 v2 => exact absurd h.2.2.2 (by omega)
  | _ => exact False.elim h

/-- The successor of the `n`-th position of a chunk is its `(n + 1)`-th position. -/
theorem InChunk.step {len : Nat} (h : InChunk t row c n pos) (hn : n < 11)
    (hs : Step len pos pos') : InChunk t row c (n + 1) pos' := by
  cases hs <;> simp only [InChunk, finVal] at h ⊢ <;> first
    | exact h.elim
    | (obtain ⟨h1, h2, h3, h4⟩ := h
       first
        | exact ⟨h1, h2, h3, by omega⟩
        | (exfalso; omega))

/-- The predecessor of the `(n + 1)`-th position of a chunk is its `n`-th position. -/
theorem InChunk.pred {len : Nat} (h : InChunk t row c (n + 1) pos') (hs : Step len pos pos') :
    InChunk t row c n pos := by
  cases hs <;> simp only [InChunk, finVal] at h ⊢ <;> first
    | exact h.elim
    | (obtain ⟨h1, h2, h3, h4⟩ := h
       first
        | exact ⟨h1, h2, h3, by omega⟩
        | (exfalso; omega))

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads)
include hpre hX hg

/-- **Forward along a chunk**: from a state at the vector load of a chunk, the state `n ≤ 11`
events later is at the `n`-th position of the chunk, with its register facts and ledger, when
an event exists there that is not undefined behaviour. -/
theorem chunk_fwd {k : Nat} {s : D} (hσ : Frame.stateAt (code L) X g k = some (some s))
    (hr : RefAt P g pos s)
    (hl : ledOf P g ((X.tr g).take k) = led (P.length (seqOf P g)) pos)
    (hc : InChunk t row c 0 pos) (n : Nat) (hn : n ≤ 11) {e' : Event}
    (he' : X.get (g, k + n) = some e') (hub' : ∀ pc f, e' ≠ ⟨pc, .ub f⟩) :
    ∃ s' pos', Frame.stateAt (code L) X g (k + n) = some (some s') ∧ RefAt P g pos' s' ∧
      ledOf P g ((X.tr g).take (k + n)) = led (P.length (seqOf P g)) pos' ∧
      InChunk t row c n pos' := by
  induction n generalizing e' with
  | zero => exact ⟨s, pos, hσ, hr, hl, hc⟩
  | succ n ih =>
    have hlen : k + (n + 1) < (X.tr g).length := (List.getElem?_eq_some_iff.mp he').1
    obtain ⟨e, he⟩ : ∃ e, X.get (g, k + n) = some e :=
      ⟨_, List.getElem?_eq_getElem (show k + n < (X.tr g).length by omega)⟩
    have hub : ∀ pc f, e ≠ ⟨pc, .ub f⟩ := by
      rintro pc f rfl
      have := Ref.le_ub_index hX he he'
      omega
    obtain ⟨s1, pos1, hσ1, hr1, hl1, hc1⟩ := ih (by omega) he hub
    obtain ⟨s', hσ', -, hsucc⟩ :=
      succ hpre hX hg hσ1 hr1 hl1 he he' hub' (show k + n < k + (n + 1) by omega)
    rcases hsucc with ⟨pos', h1, h2, h3⟩ | ⟨hx, -⟩
    · exact ⟨s', pos', hσ', h1, h2, hc1.step (by omega) h3⟩
    · exact absurd hx hc1.not_exit

/-- **Back along a chunk**: a state at the `n`-th position of a chunk was at the chunk's vector
load `n` events earlier. -/
theorem chunk_back {k0 k : Nat} {s : D} (hen : Entered P L X g k0) (hk0 : k0 ≤ k)
    (hk : k < (X.tr g).length) (hσ : Frame.stateAt (code L) X g k = some (some s))
    (hr : RefAt P g pos s)
    (hl : ledOf P g ((X.tr g).take k) = led (P.length (seqOf P g)) pos)
    (hc : InChunk t row c n pos) :
    n ≤ k ∧ k0 ≤ k - n ∧ ∃ d0, Frame.stateAt (code L) X g (k - n) = some (some d0) ∧
      RefAt P g (.ld0 t row c) d0 ∧
      ledOf P g ((X.tr g).take (k - n)) = led (P.length (seqOf P g)) (.ld0 t row c) := by
  induction n generalizing k s pos with
  | zero =>
    obtain rfl := hc.zero
    exact ⟨Nat.zero_le _, hk0, s, hσ, hr, hl⟩
  | succ n ih =>
    obtain ⟨h1, h2, s1, pos1, e1, hσ1, -, hr1, hl1, hst⟩ :=
      pred hpre hX hg hen hk0 hk hσ hr hl hc.ne_entry
    obtain ⟨h3, h4, d0, h5, h6, h7⟩ := ih h2 (by omega) hσ1 hr1 hl1 (hc.pred hst)
    have e : k - (n + 1) = k - 1 - n := by omega
    rw [e]
    exact ⟨by omega, h4, d0, h5, h6, h7⟩

end

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Store

end
end

section

public section

/-! # Exports of the Store phase: the protocol layer's contracts

The shares of the Store phase (a thread of the store warp between its `bar.sync 0` at
instruction 1402 and the one at 3113) of the contracts of the protocol layer. Every theorem is
about an event of a thread `g` **at a followed state that satisfies the phase invariant**
(`he : X.get (g, k) = some …`, `hσ : Frame.stateAt (code L) X g k = some (some s)`,
`hI : Inv P X g k s`); the assembly supplies `Inv` from the chain of phases and joins the
shares of the phases by the site of the event. Hypotheses besides these: the precondition,
consistency and `g < L.threads`; the theorems that relate two trace positions also take
`Entered P L X g k0` (`Walk.lean`: the entry condition held at `k0`).

**Position level.** `ev_*_inv`: an exact event (`EvX`) of a given kind determines its position
and operands. `fullBar_eq`, `emptyBar_eq`, `stateBar_eq`: the three mbarriers of the ledger are
the protocol layer's `Bar.storeFull`, `Bar.storeEmpty`, `Bar.state` of the thread's block.
`counts_at`: the ledger in the protocol's terms, at a position other than the entry: six
`bar.sync 0`, one successful poll of the state mbarrier, `uses 2 (tile + polled) o` successful
polls of `storeFull o` and `uses 2 tile o` arrivals on `storeEmpty o` (`Pos.polled`: 0 at the
poll, 1 after it).

**Trace level**, by contract field (`Proof/Protocol/`):

| theorem | field |
|---|---|
| `full_poll_store` | `StoreFacts.full_poll`; progress `poll`, `pollStage` |
| `empty_arrive_store` | `StoreFacts.empty_arrive` |
| `no_issue_store` | `StoreFacts.no_tensor`, `LoadFacts.no_tensor_empty` (no tensor load here) |
| `store_wait_store` | `StoreFacts.store_wait` (from `store_covered`) |
| `store_wait_left`, `store_wait_after` | `LifeFacts.store_wait`, `UnionFacts.store_bar_wait` |
| `use_ev_store` | `InitFacts.use_ev`; `SafetyFacts.mbarFrame` |
| `bar_store` | `BarFacts` (the sixth `bar.sync 0`), `UnionFacts.bar_fence` (count 5) |
| `thread_store` | `UnionFacts.thread` (class `leader o`) |
| `store_store` | `UnionFacts.store` (class `tile o`), `StoreCover.store_in` |
| `tile_store` | `StoresIssued.tile` |
| `elem_store` | `StoresIssued.elem` |
| `outIssued_store` | `StoresIssued.outIssued` |

`phaseKind`, `ev_kind`: the nine kinds of events of the phase (a barrier arrival, a poll, a
tensor store, a group commit, a read, a write, a group wait, an mbarrier arrival, undefined
behaviour at a global store). `out_link`: the exit condition gives the entry condition of the
epilogue; `out_counts`: the counts on the mbarriers at the exit, in the protocol's terms.

A full tile is stored by sixteen tensor stores; store `i` copies the 256 bytes at offset
`256 i` of the output buffer (16 rows of 8 features) to the features `8 i` to `8 i + 7` of the
16 tokens of the tile (`tileSpec_writeLoc`, `tileSpec_readLoc`: slot `(x, y, z)` is byte `z` of
feature `8 i + x` of row `y`). A partial tile is stored by element stores (`wrAcc`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Store
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Protocol (Bar uses storeLeader bar0Before stageOf blockOf outByte
  outOff InUnion InOutput ThreadClass StoreClass Owners)

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-! ### An exact event of a given kind -/

section
variable {pos : Pos} {x : Nat → Value} {pc : Nat}

/-- A barrier event of the phase is the `bar.sync 0` of the entry. -/
theorem ev_bar_inv {id : Nat} {cnt : Option Nat} {mode : BarMode}
    (h : EvX P g pos x ⟨pc, .bar id cnt mode⟩) :
    pos = .entry ∧ pc = 1402 ∧ id = 0 ∧ cnt = none ∧ mode = .sync := by
  cases pos <;> simp only [EvX, Ev, Event.mk.injEq, Kind.bar.injEq, reduceCtorEq, and_false,
    false_and, exists_false, exists_const, or_false, false_or] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A poll of the phase is the poll of a tile. -/
theorem ev_wait_inv {m : Loc} {q : Nat} {ok acq : Bool} {sc : MbarScope}
    (h : EvX P g pos x ⟨pc, .wait m q ok acq sc⟩) :
    ∃ t, pos = .wait t ∧ pc = 2987 ∧ m = fullBar P g (t % 2) ∧ q = t / 2 % 2 ∧ acq = true ∧
      sc = .cta := by
  cases pos <;> simp only [EvX, Ev, Event.mk.injEq, Kind.wait.injEq, reduceCtorEq, and_false,
    false_and, exists_false, exists_const, or_false, false_or] at h
  rename_i t
  obtain ⟨ok', rfl, rfl, rfl, -, rfl, rfl⟩ := h
  exact ⟨t, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An arrival of the phase is the arrival of a tile. -/
theorem ev_arrive_inv {m : Loc} {tx cnt : Nat} {rel : Bool} {sc : MbarScope}
    (h : EvX P g pos x ⟨pc, .arrive m tx cnt rel sc⟩) :
    ∃ t, pos = .arrive t ∧ pc = 3101 ∧ m = emptyBar P g (t % 2) ∧ tx = 0 ∧ cnt = 1 ∧
      rel = true ∧ sc = .cta := by
  cases pos <;> simp only [EvX, Ev, Event.mk.injEq, Kind.arrive.injEq, reduceCtorEq, and_false,
    false_and, exists_false, exists_const, or_false, false_or] at h
  rename_i t
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨t, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A tensor store of the phase is one of the sixteen stores of a full tile. -/
theorem ev_ts_inv {al : Nat} {sp : TensorStore.Spec}
    (h : EvX P g pos x ⟨pc, .tensorStore al sp⟩) :
    ∃ t i, pos = .ts t i ∧ al = P.objectBase 10 ∧ sp = tileSpec P g t i.val := by
  cases pos <;> simp only [EvX, Ev, Event.mk.injEq, Kind.tensorStore.injEq, reduceCtorEq,
    and_false, false_and, exists_false, exists_const, or_false, false_or] at h
  rename_i t i
  obtain ⟨-, rfl, rfl⟩ := h
  exact ⟨t, i, rfl, rfl, rfl⟩

/-- A group commit of the phase. -/
theorem ev_commit_inv (h : EvX P g pos x ⟨pc, .bulkCommit⟩) : ∃ t, pos = .commit t := by
  cases pos <;> simp only [EvX, Ev, Event.mk.injEq, reduceCtorEq, and_false,
    false_and, exists_false, exists_const, or_false, false_or] at h
  exact ⟨_, rfl⟩

/-- A group wait of the phase is `wait_group.read 0`. -/
theorem ev_bwait_inv {md : BulkGroup.WaitMode} {n : Nat}
    (h : EvX P g pos x ⟨pc, .bulkWait md n⟩) : ∃ t, pos = .bwait t ∧ md = .read ∧ n = 0 := by
  cases pos <;> simp only [EvX, Ev, Event.mk.injEq, Kind.bulkWait.injEq, reduceCtorEq,
    and_false, false_and, exists_false, exists_const, or_false, false_or] at h
  obtain ⟨-, rfl, rfl⟩ := h
  exact ⟨_, rfl, rfl, rfl⟩

/-- A read of the phase is an element read of the vector load of a chunk. -/
theorem ev_rd_inv {a : Acc} {bs : List (Option Byte)} (h : EvX P g pos x ⟨pc, .rd a bs⟩) :
    ∃ t row c m, m < 4 ∧ InChunk t row c m pos ∧ pc = 3020 ∧ a = rdAcc P g t row c m ∧
      bs.length = 4 := by
  cases pos <;> simp only [EvX, Ev, Event.mk.injEq, Kind.rd.injEq, reduceCtorEq, and_false,
    false_and, exists_false, exists_const, or_false, false_or] at h
  all_goals obtain ⟨bs', hlen, rfl, rfl, rfl⟩ := h
  · exact ⟨_, _, _, 0, by decide, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, hlen⟩
  · exact ⟨_, _, _, 1, by decide, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, hlen⟩
  · exact ⟨_, _, _, 2, by decide, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, hlen⟩
  · exact ⟨_, _, _, 3, by decide, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, hlen⟩

/-- A write of the phase is a global store of a chunk, of the stored form of its source
register. -/
theorem ev_wr_inv {a : Acc} {bs : List Byte} (h : EvX P g pos x ⟨pc, .wr a bs⟩) :
    ∃ t row c j, pos = .gst t row c j ∧ pc = 3025 + j.val ∧ a = wrAcc P g t row c j.val ∧
      ∃ v, storeValue 16 (x (gstSrc j.val)) = .ok v ∧ bs = v.toBytes := by
  cases pos <;> simp only [EvX, Ev, Event.mk.injEq, Kind.wr.injEq, reduceCtorEq, and_false,
    false_and, exists_false, exists_const, or_false, false_or] at h
  rename_i t row c j
  obtain ⟨v, hv, rfl, rfl, rfl⟩ := h
  exact ⟨t, row, c, j, rfl, rfl, rfl, v, hv, rfl⟩

/-- **An undefined-behaviour event of the phase** is at a global store whose source register
does not convert to 16 bits: the only data condition on an event of the phase. -/
theorem ev_ub_inv {f : Fault} (h : EvX P g pos x ⟨pc, .ub f⟩) :
    ∃ t row c j, pos = .gst t row c j ∧ pc = 3025 + j.val ∧
      storeValue 16 (x (gstSrc j.val)) = .error f := by
  cases pos <;> simp only [EvX, Ev, Event.mk.injEq, Kind.ub.injEq, reduceCtorEq, and_false,
    false_and, exists_false, exists_const, or_false, false_or] at h
  rename_i t row c j
  obtain ⟨f', hf, rfl, rfl⟩ := h
  exact ⟨t, row, c, j, rfl, rfl, hf⟩

end

/-- The kinds of the events of the phase. -/
@[expose]
def phaseKind : Kind → Prop
  | .bar .. | .wait .. | .tensorStore .. | .bulkCommit | .rd .. | .wr .. | .bulkWait ..
  | .arrive .. | .ub _ => True
  | _ => False

/-- An exact event of the phase is a barrier arrival, a poll, a tensor store, a group commit,
a read, a write, a group wait, an mbarrier arrival or undefined behaviour. -/
theorem ev_kind {pos : Pos} {x : Nat → Value} {e : Event} (h : EvX P g pos x e) :
    phaseKind e.kind := by
  cases pos with
  | entry => cases h; trivial
  | wait t => obtain ⟨ok, rfl⟩ := h; trivial
  | ts t i => cases h; trivial
  | commit t => cases h; trivial
  | ld0 t row c => obtain ⟨bs, -, rfl⟩ := h; trivial
  | ld1 t row c v0 => obtain ⟨bs, -, rfl⟩ := h; trivial
  | ld2 t row c v0 v1 => obtain ⟨bs, -, rfl⟩ := h; trivial
  | ld3 t row c v0 v1 v2 => obtain ⟨bs, -, rfl⟩ := h; trivial
  | gst t row c j => rcases h with ⟨v, -, rfl⟩ | ⟨f, -, rfl⟩ <;> trivial
  | bwait t => cases h; trivial
  | arrive t => cases h; trivial

/-! ### The mbarriers and the ledger in the protocol layer's terms -/

/-- 0 at the entry and at the poll of a tile, 1 after the poll: whether the tile's poll of its
"store full" mbarrier has succeeded. -/
@[expose]
def Pos.polled : Pos → Nat
  | .entry | .wait _ => 0
  | _ => 1

theorem fullBar_eq (hpre : Pre P L mem0) (g : Nat) (o : Fin 2) :
    fullBar P g o.val = (Bar.storeFull o).loc L (g / L.block) := by
  simp only [fullBar, Bar.loc, Bar.off, hpre.sharedBase, block_div hpre, Nat.add_assoc]

theorem emptyBar_eq (hpre : Pre P L mem0) (g : Nat) (o : Fin 2) :
    emptyBar P g o.val = (Bar.storeEmpty o).loc L (g / L.block) := by
  simp only [emptyBar, Bar.loc, Bar.off, hpre.sharedBase, block_div hpre, Nat.add_assoc]

theorem stateBar_eq (hpre : Pre P L mem0) (g : Nat) :
    stateBar P g = Bar.state.loc L (g / L.block) := by
  simp only [stateBar, Bar.loc, Bar.off, hpre.sharedBase, block_div hpre]

/-- The successful polls of "store full" of the two stages before a position. -/
theorem led_pollF {len : Nat} {pos : Pos} (hp : pos ≠ .entry) :
    (led len pos).pollF0 = (pos.tile + pos.polled + 1) / 2 ∧
      (led len pos).pollF1 = (pos.tile + pos.polled) / 2 := by
  cases pos <;> first
    | exact absurd rfl hp
    | exact ⟨rfl, rfl⟩
    | (simp only [led]; split_ifs <;> exact ⟨rfl, rfl⟩)

/-- **The ledger of a position other than the entry, in the protocol layer's terms**: six
`bar.sync 0`; one successful poll of the state mbarrier; for each output stage `o`, one
successful poll of `storeFull o` per tile of the stage up to the current one (included once its
poll has succeeded) and one arrival on `storeEmpty o` per earlier tile of the stage. -/
theorem counts_at (hpre : Pre P L mem0) {es : List Event} {pos : Pos} (hp : pos ≠ .entry)
    (hl : ledOf P g es = led (P.length (seqOf P g)) pos) :
    es.countP (Execution.isBarId 0) = 6 ∧ okPolls (Bar.state.loc L (g / L.block)) es = 1 ∧
      ∀ o : Fin 2,
        okPolls ((Bar.storeFull o).loc L (g / L.block)) es =
          uses 2 (pos.tile + pos.polled) o.val ∧
        arrivals ((Bar.storeEmpty o).loc L (g / L.block)) es = uses 2 pos.tile o.val := by
  refine ⟨(congrArg Led.bars hl).trans (led_bars hp), ?_, fun o => ?_⟩
  · rw [← stateBar_eq hpre]
    exact (congrArg Led.pollS hl).trans (led_pollS _ _)
  · rw [← fullBar_eq hpre, ← emptyBar_eq hpre]
    have hf := led_pollF (len := P.length (seqOf P g)) hp
    have ha := led_arr (len := P.length (seqOf P g)) hp
    fin_cases o
    · have h1 : okPolls (fullBar P g 0) es = _ := (congrArg Led.pollF0 hl).trans hf.1
      have h2 : arrivals (emptyBar P g 0) es = _ := (congrArg Led.arrE0 hl).trans ha.1
      refine ⟨h1.trans ?_, h2.trans ?_⟩ <;> (simp only [uses]; omega)
    · have h1 : okPolls (fullBar P g 1) es = _ := (congrArg Led.pollF1 hl).trans hf.2
      have h2 : arrivals (emptyBar P g 1) es = _ := (congrArg Led.arrE1 hl).trans ha.2
      refine ⟨h1.trans ?_, h2.trans ?_⟩ <;> (simp only [uses]; omega)

/-- The thread of a position other than the entry is the store leader of its block. -/
theorem leader_at (hpre : Pre P L mem0) {pos : Pos} {d : D} (hr : RefAt P g pos d)
    (hp : pos ≠ .entry) : g = storeLeader L (g / L.block) := by
  have hw := hr.keep.store
  have hl := (lead_of hr hp).1
  simp only [storeLeader, Protocol.thr, hpre.block]
  unfold warp at hw
  unfold lane at hl
  omega

/-- The stage of a tile as a number. -/
theorem stageOf_val (t : Nat) : (stageOf t).val = t % 2 := rfl

/-- A state at a position of a chunk has the registers of the chunk's row. -/
theorem row_of {pos : Pos} {d : D} {t row c n : Nat} (hr : RefAt P g pos d)
    (hc : InChunk t row c n pos) : Row P g t row c d := by
  have h := hr.pos
  cases pos <;> first
    | exact False.elim hc
    | (obtain ⟨rfl, rfl, rfl, -⟩ := hc; exact h.2)

/-- The tile register of a state at a position other than the entry. -/
theorem tile_reg (hpre : Pre P L mem0) {pos : Pos} {d : D} (hr : RefAt P g pos d)
    (hp : pos ≠ .entry) : (d.w 2112).toNat = pos.tile := by
  have hT := tile_of hr hp
  obtain ⟨b1, b2, b3⟩ := len_facts hpre g
  rw [hT.2.2.2.2.1, toNat_W (by have := hT.2.1; omega)]

/-! ### Along the trace: the events of the phase, by contract field -/

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads)
include hpre hX hg

/-- **`BarFacts`, `UnionFacts.bar_fence`**: a barrier event at a state of the phase is the
`bar.sync 0` at instruction 1402, the thread's sixth (five before it), at the entry. -/
theorem bar_store {k pc id : Nat} {cnt : Option Nat} {mode : BarMode} {s : D}
    (he : X.get (g, k) = some ⟨pc, .bar id cnt mode⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k s) :
    s.site = .bar 5 ∧ pc = 1402 ∧ id = 0 ∧ cnt = none ∧ mode = .sync ∧
      bar0Before X (g, k) = 5 := by
  obtain ⟨pos, hr, hl, hev, -⟩ := store_good hpre hX hg he hσ hI
  obtain ⟨rfl, h1, h2, h3, h4⟩ := ev_bar_inv hev
  exact ⟨hr.site, h1, h2, h3, h4, congrArg Led.bars hl⟩

/-- **`StoreFacts.full_poll`** (and the progress fields `poll`, `pollStage`): a poll at a state
of the phase is the store leader's poll of `storeFull` of the stage of a tile `t` of its
sequence, at instruction 2987, acquiring, with the parity `t / 2 % 2`, which is the parity of
its `t / 2` earlier successful polls of that mbarrier (one per earlier tile of the stage). -/
theorem full_poll_store {k pc q : Nat} {m : Loc} {ok acq : Bool} {sc : MbarScope} {s : D}
    (he : X.get (g, k) = some ⟨pc, .wait m q ok acq sc⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k s) :
    ∃ t, RefAt P g (.wait t) s ∧ t < tiles (P.length (seqOf P g)) ∧ pc = 2987 ∧
      m = (Bar.storeFull (stageOf t)).loc L (g / L.block) ∧ g = storeLeader L (g / L.block) ∧
      acq = true ∧ sc = .cta ∧ q = t / 2 % 2 ∧
      okPolls m ((X.tr g).take k) = uses 2 t (t % 2) ∧
      q % 2 = okPolls m ((X.tr g).take k) % 2 ∧ bar0Before X (g, k) = 6 := by
  obtain ⟨pos, hr, hl, hev, -⟩ := store_good hpre hX hg he hσ hI
  obtain ⟨t, rfl, h1, rfl, rfl, h4, h5⟩ := ev_wait_inv hev
  have hp : Pos.wait t ≠ .entry := by intro h; cases h
  obtain ⟨hb, -, hc⟩ := counts_at hpre (L := L) hp hl
  have hpoll := (hc (stageOf t)).1
  simp only [Pos.tile, Pos.polled, Nat.add_zero, stageOf_val] at hpoll
  have hm : fullBar P g (t % 2) = (Bar.storeFull (stageOf t)).loc L (g / L.block) :=
    fullBar_eq hpre g (stageOf t)
  rw [hm]
  refine ⟨t, hr, (lead_of hr hp).2, h1, rfl, leader_at hpre hr hp, h4, h5, rfl, hpoll, ?_, hb⟩
  rw [hpoll]
  simp only [uses]
  omega

/-- **`StoreFacts.empty_arrive`**: an arrival at a state of the phase is the store leader's one
release arrival, without transaction bytes, on `storeEmpty` of the stage of a tile `t` of its
sequence, at instruction 3101; before it the leader has arrived `t / 2` times on that mbarrier
and polled `storeFull` of the stage successfully `t / 2 + 1` times. -/
theorem empty_arrive_store {k pc tx cnt : Nat} {m : Loc} {rel : Bool} {sc : MbarScope} {s : D}
    (he : X.get (g, k) = some ⟨pc, .arrive m tx cnt rel sc⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k s) :
    ∃ t, RefAt P g (.arrive t) s ∧ t < tiles (P.length (seqOf P g)) ∧ pc = 3101 ∧
      m = (Bar.storeEmpty (stageOf t)).loc L (g / L.block) ∧ g = storeLeader L (g / L.block) ∧
      tx = 0 ∧ cnt = 1 ∧ rel = true ∧ sc = .cta ∧
      arrivals m ((X.tr g).take k) = uses 2 t (t % 2) ∧
      arrivals m ((X.tr g).take k) + 1 ≤
        okPolls ((Bar.storeFull (stageOf t)).loc L (g / L.block)) ((X.tr g).take k) ∧
      bar0Before X (g, k) = 6 := by
  obtain ⟨pos, hr, hl, hev, -⟩ := store_good hpre hX hg he hσ hI
  obtain ⟨t, rfl, h1, rfl, h3, h4, h5, h6⟩ := ev_arrive_inv hev
  have hp : Pos.arrive t ≠ .entry := by intro h; cases h
  obtain ⟨hb, -, hc⟩ := counts_at hpre (L := L) hp hl
  obtain ⟨hpoll, harr⟩ := hc (stageOf t)
  simp only [Pos.tile, Pos.polled, stageOf_val] at hpoll harr
  have hm : emptyBar P g (t % 2) = (Bar.storeEmpty (stageOf t)).loc L (g / L.block) :=
    emptyBar_eq hpre g (stageOf t)
  rw [hm]
  refine ⟨t, hr, (lead_of hr hp).2, h1, rfl, leader_at hpre hr hp, h3, h4, h5, h6, harr, ?_, hb⟩
  rw [harr, hpoll]
  simp only [uses]
  omega

/-- **`StoreFacts.no_tensor`**: no event at a state of the phase is the issue of a tensor
load. -/
theorem no_issue_store {k pc al : Nat} {sp : TensorCopy.Spec} {s : D}
    (he : X.get (g, k) = some ⟨pc, .tensorIssue al sp⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k s) : False := by
  obtain ⟨pos, hr, hl, hev, -⟩ := store_good hpre hX hg he hσ hI
  cases pos <;> simp only [EvX, Ev, Event.mk.injEq, reduceCtorEq, and_false,
    false_and, exists_false, exists_const, or_false, false_or] at hev

/-- **`InitFacts.use_ev`** (and `SafetyFacts.mbarFrame`): an event at a state of the phase that
names an mbarrier names `storeFull` or `storeEmpty` of a stage, of the thread's own block,
after the `bar.sync 0` that publishes it (the second; the thread has made six). -/
theorem use_ev_store {k : Nat} {e : Event} {m : Loc} {s : D} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k s)
    (hm : Protocol.MbarOf e m) :
    ∃ b : Bar, m = b.loc L (g / L.block) ∧ b.gen + 1 ≤ bar0Before X (g, k) := by
  obtain ⟨pos, hr, hl, hev, -⟩ := store_good hpre hX hg he hσ hI
  cases pos with
  | entry => cases hev; exact hm.elim
  | wait t =>
    obtain ⟨ok, rfl⟩ := hev
    obtain rfl : m = fullBar P g (t % 2) := hm
    obtain ⟨hb, -, -⟩ := counts_at hpre (L := L) (pos := .wait t) (by intro h; cases h) hl
    exact ⟨.storeFull (stageOf t), fullBar_eq hpre g (stageOf t), by
      rw [show bar0Before X (g, k) = 6 from hb]; exact (by decide : 1 + 1 ≤ 6)⟩
  | ts t i => cases hev; exact hm.elim
  | commit t => cases hev; exact hm.elim
  | ld0 t row c => obtain ⟨bs, -, rfl⟩ := hev; exact hm.elim
  | ld1 t row c v0 => obtain ⟨bs, -, rfl⟩ := hev; exact hm.elim
  | ld2 t row c v0 v1 => obtain ⟨bs, -, rfl⟩ := hev; exact hm.elim
  | ld3 t row c v0 v1 v2 => obtain ⟨bs, -, rfl⟩ := hev; exact hm.elim
  | gst t row c j => rcases hev with ⟨v, -, rfl⟩ | ⟨f, -, rfl⟩ <;> exact hm.elim
  | bwait t => cases hev; exact hm.elim
  | arrive t =>
    cases hev
    obtain rfl : m = emptyBar P g (t % 2) := hm
    obtain ⟨hb, -, -⟩ := counts_at hpre (L := L) (pos := .arrive t) (by intro h; cases h) hl
    exact ⟨.storeEmpty (stageOf t), emptyBar_eq hpre g (stageOf t), by
      rw [show bar0Before X (g, k) = 6 from hb]; exact (by decide : 1 + 1 ≤ 6)⟩

/-- **`UnionFacts.thread`**: a thread access at a state of the phase of a byte of the union
region of a block `c` is the store leader's read of output buffer `t % 2` of its own block in
a (partial) tile `t` (class `leader`): six `bar.sync 0` and the poll of the state mbarrier
before it, between its poll of `storeFull` and its arrival on `storeEmpty` of the stage. -/
theorem thread_store {O : Owners} {k c : Nat} {a : Acc} {w : Bool} {l : Loc} {s : D}
    (hacc : X.Access (g, k) a w) (hcov : a.Covers l) (hin : InUnion L c l)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k s) :
    g / L.block = c ∧ 1 ≤ okPolls (Bar.state.loc L c) ((X.tr g).take k) ∧
      ThreadClass L X O c g k w l := by
  rcases hacc with ⟨bs, ⟨pc, he⟩, rfl⟩ | ⟨bs, ⟨pc, he⟩, rfl⟩ | ⟨old, new, pc, he⟩
  · obtain ⟨pos, hr, hl, hev, -⟩ := store_good hpre hX hg he hσ hI
    obtain ⟨t, row, cc, m, hm, hch, -, rfl, -⟩ := ev_rd_inv hev
    have hp := hch.ne_entry
    obtain ⟨hb, hps, hc⟩ := counts_at hpre (L := L) hp hl
    obtain ⟨hpoll, harr⟩ := hc (stageOf t)
    have htile : pos.tile = t := by
      cases pos <;> first | exact False.elim hch | exact hch.1
    have hpd : pos.polled = 1 := by
      cases pos <;> first | exact False.elim hch | rfl
    rw [htile, hpd] at hpoll
    rw [htile] at harr
    obtain ⟨hpart, hrow, hcc, -⟩ := row_of hr hch
    obtain ⟨h1, h2, h3, h4⟩ := hcov
    simp only [rdAcc] at h1 h2 h3 h4
    have hsb := hpre.sharedBase
    have h2' : t % 2 < 2 := Nat.mod_lt _ (by decide)
    obtain rfl : g / L.block = c := by
      rw [block_div hpre, ← h2]
      exact hin.2.1
    refine ⟨rfl, by rw [hps], .leader (stageOf t) (leader_at hpre hr hp) rfl hb ?_ ?_⟩
    · refine ⟨h1, by rw [h2, block_div hpre], ?_, ?_⟩ <;> (simp only [stageOf_val]; omega)
    · simp only [okPolls, V5.okPolls, arrivals] at harr hpoll ⊢
      rw [harr, hpoll]
      simp only [uses, stageOf_val]
      omega
  · obtain ⟨pos, hr, hl, hev, -⟩ := store_good hpre hX hg he hσ hI
    obtain ⟨t, row, cc, j, -, -, rfl, -⟩ := ev_wr_inv hev
    have h1 : l.space = .global := hcov.1
    rw [hin.1] at h1
    cases h1
  · obtain ⟨pos, hr, hl, hev, -⟩ := store_good hpre hX hg he hσ hI
    cases pos <;> simp only [EvX, Ev, Event.mk.injEq, reduceCtorEq, and_false,
      false_and, exists_false, exists_const, or_false, false_or] at hev

/-- **`UnionFacts.store`, `StoreCover.store_in`**: a tensor store at a state of the phase is
the store leader's store `i` of a full tile `t` of its sequence; every byte it reads is one of
the 256 bytes at offset `256 i` of output buffer `t % 2` of its own block (so a byte of the
union region), with six `bar.sync 0` and the poll of the state mbarrier before it, between the
poll of `storeFull` and the arrival on `storeEmpty` of the stage (class `tile`). -/
theorem store_store {k pc al x y z : Nat} {sp : TensorStore.Spec} {l : Loc} {s : D}
    (he : X.get (g, k) = some ⟨pc, .tensorStore al sp⟩)
    (hrl : TensorStore.readLoc sp x y z = some l)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k s) :
    InUnion L (g / L.block) l ∧ g = storeLeader L (g / L.block) ∧
      1 ≤ okPolls (Bar.state.loc L (g / L.block)) ((X.tr g).take k) ∧
      StoreClass L X (g / L.block) g k l := by
  obtain ⟨pos, hr, hl, hev, -⟩ := store_good hpre hX hg he hσ hI
  obtain ⟨t, i, rfl, -, rfl⟩ := ev_ts_inv hev
  have hp : Pos.ts t i ≠ .entry := by intro h; cases h
  obtain ⟨hb, hps, hc⟩ := counts_at hpre (L := L) hp hl
  obtain ⟨hpoll, harr⟩ := hc (stageOf t)
  simp only [Pos.tile, Pos.polled] at hpoll harr
  obtain ⟨h1, h2, h3, h4⟩ := readLoc_range hrl
  have h256 : mapBytes 10 = 256 := rfl
  rw [h256] at h4
  have hsb := hpre.sharedBase
  have h2' : t % 2 < 2 := Nat.mod_lt _ (by decide)
  have hi := i.isLt
  have hout : InOutput L (g / L.block) (stageOf t).val l := by
    refine ⟨h1, by rw [h2, block_div hpre], ?_, ?_⟩ <;> (simp only [stageOf_val]; omega)
  refine ⟨Protocol.InOutput.union (stageOf t).isLt hout, leader_at hpre hr hp, by rw [hps],
    .tile (stageOf t) hb hout ?_⟩
  simp only [okPolls, V5.okPolls, arrivals] at harr hpoll ⊢
  rw [harr, hpoll]
  simp only [uses, stageOf_val]
  omega

end

/-! ### A tensor store is covered by the group wait of its tile -/

/-- The ledger of a position, projected: tensor stores, commits, group waits. -/
theorem led_ts (len t : Nat) (i : Fin 16) :
    (led len (.ts t i)).tstores = 16 * t + i.val ∧ (led len (.ts t i)).commits = t ∧
      (led len (.ts t i)).waits = t := ⟨rfl, rfl, rfl⟩

theorem led_bwait (len t : Nat) :
    (led len (.bwait t)).waits = t ∧
      (16 * t + 16 ≤ len → (led len (.bwait t)).commits = t + 1) := by
  simp only [led]
  split_ifs with h
  · exact ⟨rfl, fun _ => rfl⟩
  · exact ⟨rfl, fun h' => absurd h' h⟩

theorem led_arrive (len t : Nat) :
    (led len (.arrive t)).waits = t + 1 ∧
      (led len (.arrive t)).tstores = (if 16 * t + 16 ≤ len then 16 * t + 16 else 16 * t) := by
  simp only [led]
  split_ifs <;> exact ⟨rfl, rfl⟩

/-- An event with one more earlier event of a class than a prefix has is not in the prefix. -/
theorem lt_of_count {c : Event → Bool} {k w n : Nat} {ew : Event}
    (hk : ((X.tr g).take k).countP c = n) (hew : X.get (g, w) = some ew) (hc : c ew = true)
    (hw : ((X.tr g).take w).countP c = n) : k ≤ w := by
  by_contra hlt
  have h1 := Frame.countP_take_succ_ite c (l := X.tr g) hew
  rw [hc] at h1
  have h2 := take_count_le (X := X) (g := g) c (show w + 1 ≤ k by omega)
  simp only [↓reduceIte] at h1
  omega

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads)
include hpre hX hg

/-- **A tensor store of the phase is covered by the `.read` group wait of its tile.** For a
tensor store at a state of the phase (trace position `k`) and a later followed state (position
`m`) before which the thread has made a group wait that the store did not have before it:
between them the thread executes a `cp.async.bulk.wait_group.read 0` that covers the store (the
commit of the tile lies between the store and that wait). -/
theorem store_covered {k0 k m pc al : Nat} {sp : TensorStore.Spec} {s sm : D}
    (hen : Entered P L X g k0) (hk0 : k0 ≤ k)
    (he : X.get (g, k) = some ⟨pc, .tensorStore al sp⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k s) (hkm : k < m)
    (hσm : Frame.stateAt (code L) X g m = some (some sm))
    (hw : ((X.tr g).take k).countP isBWait + 1 ≤ ((X.tr g).take m).countP isBWait) :
    ∃ w, k < w ∧ w < m ∧ BulkWaitsFor X .read (g, k) (g, w) := by
  obtain ⟨pos, hr, hl, hev, -⟩ := store_good hpre hX hg he hσ hI
  obtain ⟨t, i, rfl, -, rfl⟩ := ev_ts_inv hev
  have hp : Pos.ts t i ≠ .entry := by intro h; cases h
  obtain ⟨hl0, ht⟩ := lead_of hr hp
  have hfull : 16 * t + 16 ≤ P.length (seqOf P g) := hr.pos.2.1
  have hwk : ((X.tr g).take k).countP isBWait = t := congrArg Led.waits hl
  have hck : ((X.tr g).take k).countP Store.isCommit = t := congrArg Led.commits hl
  -- the group wait with `t` earlier ones
  obtain ⟨w, ew, hwm, hew, hpw, hcw⟩ := exists_nthEv (X := X) (p := isBWait) (g := g) (k := m)
    (n := t) (by omega)
  have hkw : k < w := by
    have h1 := lt_of_count hwk hew hpw hcw
    rcases Nat.eq_or_lt_of_le h1 with rfl | h
    · rw [he] at hew
      cases hew
      cases hpw
    · exact h
  have hwlen : w < (X.tr g).length := (List.getElem?_eq_some_iff.mp hew).1
  obtain ⟨sw, hσw⟩ := followed_of_le hσm (Nat.le_of_lt hwm)
  have hIw : Inv P X g w sw := by
    rcases inv_at hpre hX hg hen (by omega) hwlen hσw with h | ⟨j, s1, -, hj, -, ho⟩
    · exact h
    · exfalso
      have hlen : 1 ≤ P.length (seqOf P g) := by omega
      have h1 := congrArg Led.waits ho.2
      rw [ledExit_lead hl0 hlen] at h1
      have h2 := take_count_le (X := X) (g := g) isBWait hj
      have h3 : ((X.tr g).take j).countP isBWait = tiles (P.length (seqOf P g)) := h1
      simp only [Pos.tile] at ht
      omega
  obtain ⟨posw, hrw, hlw, hevw, -⟩ := store_good hpre hX hg hew hσw hIw
  obtain ⟨pcw, kdw⟩ := ew
  cases kdw <;> (try (simp [isBWait] at hpw; done))
  rename_i md nn
  obtain ⟨t', rfl, rfl, rfl⟩ := ev_bwait_inv hevw
  obtain rfl : t = t' :=
    (((led_bwait _ t').1.symm.trans (congrArg Led.waits hlw).symm).trans hcw).symm
  have hcw' : ((X.tr g).take w).countP Store.isCommit = t + 1 :=
    (congrArg Led.commits hlw).trans ((led_bwait _ t).2 hfull)
  -- the commit with `t` earlier ones
  obtain ⟨c, ec, hcw2, hec, hpc, hcc⟩ := exists_nthEv (X := X) (p := Store.isCommit) (g := g)
    (k := w) (n := t) (by omega)
  have hkc : k < c := by
    have h1 := lt_of_count hck hec hpc hcc
    rcases Nat.eq_or_lt_of_le h1 with rfl | h
    · rw [he] at hec
      cases hec
      cases hpc
    · exact h
  obtain ⟨pcc, kdc⟩ := ec
  cases kdc <;> (try (simp [Store.isCommit] at hpc; done))
  exact ⟨w, hkw, hwm, bulkWaitsFor_of_commit he hec hew hkc hcw2⟩

/-- **`StoreFacts.store_wait`**: between a tensor store at a state of the phase and a later
arrival at a state of the phase, the store leader executes a `.read` bulk-group wait that
covers the store. -/
theorem store_wait_store {k0 k e pc al pce tx cnt : Nat} {sp : TensorStore.Spec} {m : Loc}
    {rel : Bool} {sc : MbarScope} {s se : D} (hen : Entered P L X g k0) (hk0 : k0 ≤ k)
    (he : X.get (g, k) = some ⟨pc, .tensorStore al sp⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k s) (hke : k < e)
    (hee : X.get (g, e) = some ⟨pce, .arrive m tx cnt rel sc⟩)
    (hσe : Frame.stateAt (code L) X g e = some (some se)) (hIe : Inv P X g e se) :
    ∃ w, k < w ∧ w < e ∧ BulkWaitsFor X .read (g, k) (g, w) := by
  refine store_covered hpre hX hg hen hk0 he hσ hI hke hσe ?_
  obtain ⟨pos, hr, hl, hev, -⟩ := store_good hpre hX hg he hσ hI
  obtain ⟨t, i, rfl, -, rfl⟩ := ev_ts_inv hev
  obtain ⟨pose, hre, hle, heve, -⟩ := store_good hpre hX hg hee hσe hIe
  obtain ⟨t', rfl, -⟩ := ev_arrive_inv heve
  have hwk : ((X.tr g).take k).countP isBWait = t := congrArg Led.waits hl
  have hwe : ((X.tr g).take e).countP isBWait = t' + 1 :=
    (congrArg Led.waits hle).trans (led_arrive _ t').1
  have hsk : ((X.tr g).take k).countP isTStore = 16 * t + i.val := congrArg Led.tstores hl
  have hse : ((X.tr g).take e).countP isTStore = _ :=
    (congrArg Led.tstores hle).trans (led_arrive _ t').2
  have h1 := Frame.countP_take_succ_ite isTStore (l := X.tr g) he
  have h2 := take_count_le (X := X) (g := g) isTStore (show k + 1 ≤ e by omega)
  have h3 : isTStore ⟨pc, .tensorStore al (tileSpec P g t i.val)⟩ = true := rfl
  rw [h3] at h1
  simp only [↓reduceIte] at h1
  have hi := i.isLt
  split_ifs at hse <;> omega

/-- **`LifeFacts.store_wait`, `UnionFacts.store_bar_wait`**: a tensor store at a state of the
phase precedes every position at which the thread has left the phase, and between the two the
thread executes a `.read` bulk-group wait that covers the store. -/
theorem store_wait_left {k0 k j pc al : Nat} {sp : TensorStore.Spec} {s sj : D}
    (hen : Entered P L X g k0) (hk0 : k0 ≤ k)
    (he : X.get (g, k) = some ⟨pc, .tensorStore al sp⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k s)
    (hσj : Frame.stateAt (code L) X g j = some (some sj)) (ho : Out P X g j sj) :
    k < j ∧ ∃ w, k < w ∧ w < j ∧ BulkWaitsFor X .read (g, k) (g, w) := by
  obtain ⟨pos, hr, hl, hev, -⟩ := store_good hpre hX hg he hσ hI
  have hkj : k < j := by
    by_contra h
    exact not_out hr hl ho (by omega)
  refine ⟨hkj, store_covered hpre hX hg hen hk0 he hσ hI hkj hσj ?_⟩
  obtain ⟨t, i, rfl, -, rfl⟩ := ev_ts_inv hev
  have hp : Pos.ts t i ≠ .entry := by intro h; cases h
  obtain ⟨hl0, ht⟩ := lead_of hr hp
  have hfull : 16 * t + 16 ≤ P.length (seqOf P g) := hr.pos.2.1
  have hwk : ((X.tr g).take k).countP isBWait = t := congrArg Led.waits hl
  have h1 := congrArg Led.waits ho.2
  rw [ledExit_lead hl0 (by omega)] at h1
  have h3 : ((X.tr g).take j).countP isBWait = tiles (P.length (seqOf P g)) := h1
  simp only [Pos.tile] at ht
  omega

/-- **`LifeFacts.store_wait`, `UnionFacts.store_bar_wait`, in their own shape**: between a
tensor store at a state of the phase and a later `bar.sync` or exit of the thread (at a followed
state), the thread executes a `.read` bulk-group wait that covers the store. -/
theorem store_wait_after {k0 k j pc al : Nat} {sp : TensorStore.Spec} {s sj : D} {ej : Event}
    (hen : Entered P L X g k0) (hk0 : k0 ≤ k)
    (he : X.get (g, k) = some ⟨pc, .tensorStore al sp⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k s) (hkj : k < j)
    (hej : X.get (g, j) = some ej)
    (hσj : Frame.stateAt (code L) X g j = some (some sj))
    (hkind : (∃ id cnt mode, ej.kind = .bar id cnt mode) ∨ ej.kind = .exit) :
    ∃ w, k < w ∧ w < j ∧ BulkWaitsFor X .read (g, k) (g, w) := by
  have hjlen : j < (X.tr g).length := (List.getElem?_eq_some_iff.mp hej).1
  rcases inv_at hpre hX hg hen (by omega) hjlen hσj with hIj | ⟨j0, s0, -, hj0, hσ0, ho⟩
  · exfalso
    obtain ⟨posj, hrj, hlj, hevj, -⟩ := store_good hpre hX hg hej hσj hIj
    obtain ⟨pcj, kdj⟩ := ej
    rcases hkind with ⟨id, cnt, mode, hk⟩ | hk
    · dsimp only at hk
      subst hk
      obtain ⟨rfl, -⟩ := ev_bar_inv hevj
      obtain ⟨pos, hr, hl, hev, -⟩ := store_good hpre hX hg he hσ hI
      obtain ⟨t, i, rfl, -, rfl⟩ := ev_ts_inv hev
      have h1 : ((X.tr g).take k).countP (Execution.isBarId 0) = 6 := congrArg Led.bars hl
      have h2 : ((X.tr g).take j).countP (Execution.isBarId 0) = 5 := congrArg Led.bars hlj
      have h3 := take_count_le (X := X) (g := g) (Execution.isBarId 0) (Nat.le_of_lt hkj)
      omega
    · dsimp only at hk
      subst hk
      cases posj <;> simp only [EvX, Ev, Event.mk.injEq, reduceCtorEq, and_false,
        false_and, exists_false, exists_const, or_false, false_or] at hevj
  · obtain ⟨-, w, h1, h2, h3⟩ := store_wait_left hpre hX hg hen hk0 he hσ hI hσ0 ho
    exact ⟨w, h1, by omega, h3⟩

end

/-! ### The global bytes of the stores -/

/-- The block of a thread is the block of its sequence and head. -/
theorem blockOf_cta (hpre : Pre P L mem0) (g : Nat) :
    blockOf P (seqOf P g) (headOf P g) = g / L.block := by
  rw [block_div hpre]
  exact Protocol.blockOf_eq (cta g)

/-- **The bytes of a slot of a tensor store of a full tile**: slot `(x, y, z)` of store `i` of
tile `t` has `x < 8`, `y < 16`, `z < 2`; it writes byte `z` of the output of token
`16 t + y` and feature `8 i + x` of the thread's sequence and head, and reads the byte at
offset `256 i + 16 y + 2 x + z` of output buffer `t % 2` of the thread's block. -/
theorem tileSpec_slot (hpre : Pre P L mem0) (hg : g < L.threads) {t i x y z : Nat}
    (hi : i < 16) (hfull : 16 * t + 16 ≤ P.length (seqOf P g)) (hx : x < 8) (hy : y < 16)
    (hz : z < 2) :
    TensorStore.writeLoc (tileSpec P g t i) x y z =
        some ((P.outLoc (seqOf P g) (headOf P g) (16 * t + y) ⟨8 * i + x, by omega⟩).at z) ∧
      TensorStore.readLoc (tileSpec P g t i) x y z =
        some (outByte L (g / L.block) (t % 2) (256 * i + 16 * y + 2 * x + z)) := by
  have h1 := tok_le hpre g
  have hh := headOf_lt hpre hg
  refine ⟨?_, ?_⟩
  · rw [tileSpec, storeOut_writeLoc hx hy hz (by omega) (by omega) hh]
    simp only [Params.outLoc, Loc.at, Option.some.injEq, Loc.mk.injEq, true_and]
    rw [show 16 * t + firstToken P.length (seqOf P g) + y =
      firstToken P.length (seqOf P g) + (16 * t + y) by omega]
  · rw [tileSpec, storeOut_readLoc hx hy hz]
    simp only [outByte, hpre.sharedBase, block_div hpre, Option.some.injEq, Loc.mk.injEq,
      true_and]
    omega

/-- A byte that a tensor store of a full tile writes or reads belongs to a slot of its box. -/
theorem tileSpec_lt {t i x y z : Nat} {l : Loc}
    (h : TensorStore.writeLoc (tileSpec P g t i) x y z = some l ∨
      TensorStore.readLoc (tileSpec P g t i) x y z = some l) : x < 8 ∧ y < 16 ∧ z < 2 := by
  rcases h with h | h
  · exact storeOut_writeLoc_lt h
  · exact storeOut_readLoc_lt h

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads)
include hpre hX hg

/-- **`StoresIssued.tile`**: a tensor store at a state of the phase whose slot `(x, y, z)`
writes byte `k` of the output of token `t` and value channel `v` of `(sq, h)` is a store of
the store leader of the block of `(sq, h)`, with six `bar.sync 0` before it, after
`t / 16 / 2 + 1` successful polls of `storeFull` of the stage of tile `t / 16`, and the slot
reads the byte at offset `outOff (t % 16) v k` of that stage's output buffer. -/
theorem tile_store {i pc al x y z sq h t k : Nat} {sp : TensorStore.Spec} {v : Fin 128} {s : D}
    (hsq : sq < P.sequences) (hh : h < P.heads) (ht : t < P.length sq) (hk : k < 2)
    (he : X.get (g, i) = some ⟨pc, .tensorStore al sp⟩)
    (hwl : TensorStore.writeLoc sp x y z = some ((P.outLoc sq h t v).at k))
    (hσ : Frame.stateAt (code L) X g i = some (some s)) (hI : Inv P X g i s) :
    g = storeLeader L (blockOf P sq h) ∧ bar0Before X (g, i) = 6 ∧
      okPolls ((Bar.storeFull (stageOf (t / 16))).loc L (blockOf P sq h)) ((X.tr g).take i) =
        t / 16 / 2 + 1 ∧
      TensorStore.readLoc sp x y z =
        some (outByte L (blockOf P sq h) (stageOf (t / 16)).val (outOff (t % 16) v k)) := by
  obtain ⟨pos, hr, hl, hev, -⟩ := store_good hpre hX hg he hσ hI
  obtain ⟨tt, j, rfl, -, rfl⟩ := ev_ts_inv hev
  have hp : Pos.ts tt j ≠ .entry := by intro h'; cases h'
  have hfull : 16 * tt + 16 ≤ P.length (seqOf P g) := hr.pos.2.1
  obtain ⟨hx, hy, hz⟩ := tileSpec_lt (.inl hwl)
  obtain ⟨hw, hrd⟩ := tileSpec_slot hpre hg j.isLt hfull hx hy hz
  rw [hw] at hwl
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Protocol.outLoc_at_inj (headOf_lt hpre hg) hh
    (show 16 * tt + y < P.length (seqOf P g) by omega) ht hz hk (Option.some.inj hwl)
  obtain ⟨hb, -, hc⟩ := counts_at hpre (L := L) hp hl
  have hpoll := (hc (stageOf tt)).1
  simp only [Pos.tile, Pos.polled] at hpoll
  have e1 : (16 * tt + y) / 16 = tt := by omega
  have e2 : (16 * tt + y) % 16 = y := by omega
  rw [blockOf_cta hpre, e1, e2]
  refine ⟨leader_at hpre hr hp, hb, ?_, ?_⟩
  · rw [hpoll]
    simp only [uses, stageOf_val]
    omega
  · rw [hrd]
    simp only [outByte, outOff, stageOf_val, Option.some.injEq, Loc.mk.injEq, true_and]
    have hj := j.isLt
    omega

/-- **`StoresIssued.elem`**: a write event at a state of the phase that covers a byte of the
output of a token of `(sq, h)` is an event of the store leader of the block of `(sq, h)`. -/
theorem elem_store {i pc sq h t k : Nat} {a : Acc} {bs : List Byte} {v : Fin 128} {s : D}
    (hsq : sq < P.sequences) (hh : h < P.heads) (ht : t < P.length sq) (hk : k < 2)
    (he : X.get (g, i) = some ⟨pc, .wr a bs⟩) (hcov : a.Covers ((P.outLoc sq h t v).at k))
    (hσ : Frame.stateAt (code L) X g i = some (some s)) (hI : Inv P X g i s) :
    g = storeLeader L (blockOf P sq h) := by
  obtain ⟨pos, hr, hl, hev, -⟩ := store_good hpre hX hg he hσ hI
  obtain ⟨tt, row, c, j, rfl, -, rfl, -⟩ := ev_wr_inv hev
  have hp : Pos.gst tt row c j ≠ .entry := by intro h'; cases h'
  obtain ⟨hpart, hrow, hc, -⟩ := hr.pos.2
  have hj := j.isLt
  obtain ⟨-, -, h3, h4⟩ := hcov
  simp only [wrAcc, Params.outLoc, Loc.at] at h3 h4
  obtain ⟨z, hz, heq⟩ : ∃ z, z < 2 ∧
      (P.outLoc (seqOf P g) (headOf P g) (16 * tt + row) ⟨8 * c + j.val, by omega⟩).at z =
        (P.outLoc sq h t v).at k := by
    refine ⟨(P.outputBase + 256 * ((firstToken P.length sq + t) * P.heads + h) + 2 * v.val + k) -
      (P.outputBase + 256 * ((firstToken P.length (seqOf P g) + (16 * tt + row)) * P.heads +
        headOf P g) + 2 * (8 * c + j.val)), ?_, ?_⟩
    · omega
    · simp only [Params.outLoc, Loc.at, Loc.mk.injEq, true_and]
      omega
  obtain ⟨rfl, rfl, -⟩ := Protocol.outLoc_at_inj (headOf_lt hpre hg) hh
    (show 16 * tt + row < P.length (seqOf P g) by omega) ht hz hk heq
  rw [blockOf_cta hpre]
  exact leader_at hpre hr hp

end

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads)
include hpre hX hg

/-- **An event of a class with fewer earlier ones than the exit ledger has is an event of the
phase**: a class that has no event before the entry and more than `n` events at every exit has
its event with `n` earlier ones at a followed state with the invariant. -/
theorem inv_of_nth {k0 i0 n : Nat} {c : Event → Bool} {e0 : Event} (hen : Entered P L X g k0)
    {j : Nat} {sj : D} (hi0 : i0 < j) (hσj : Frame.stateAt (code L) X g j = some (some sj))
    (he0 : X.get (g, i0) = some e0) (hc0 : c e0 = true)
    (hcnt : ((X.tr g).take i0).countP c = n) (hentry : ((X.tr g).take k0).countP c = 0)
    (hexit : ∀ j' s', Out P X g j' s' → n < ((X.tr g).take j').countP c) :
    k0 ≤ i0 ∧ ∃ s0, Frame.stateAt (code L) X g i0 = some (some s0) ∧ Inv P X g i0 s0 := by
  have h1 := Frame.countP_take_succ_ite c (l := X.tr g) he0
  rw [hc0] at h1
  simp only [↓reduceIte] at h1
  have hk0 : k0 ≤ i0 := by
    by_contra hlt
    have h2 := take_count_le (X := X) (g := g) c (show i0 + 1 ≤ k0 by omega)
    omega
  obtain ⟨s0, hσ0⟩ := followed_of_le hσj (Nat.le_of_lt hi0)
  have hlen : i0 < (X.tr g).length := (List.getElem?_eq_some_iff.mp he0).1
  rcases inv_at hpre hX hg hen hk0 hlen hσ0 with h | ⟨j', s', -, hj', -, ho'⟩
  · exact ⟨hk0, s0, hσ0, h⟩
  · have h2 := hexit j' s' ho'
    have h3 := take_count_le (X := X) (g := g) c hj'
    omega

/-- **`StoresIssued.outIssued`**: when the store leader has left the phase (the exit condition
at a followed state at position `j`), it has an event before `j` for every byte of the output
of every token of its sequence: a tensor store with a slot that writes the byte (a token of a
full tile) or a write event that covers it (a token of the partial last tile). -/
theorem outIssued_store {k0 j : Nat} {sj : D} (hen : Entered P L X g k0)
    (hσj : Frame.stateAt (code L) X g j = some (some sj)) (ho : Out P X g j sj)
    (hl0 : lane g = 0) {t : Nat} (ht : t < P.length (seqOf P g)) (v : Fin 128) {k : Nat}
    (hk : k < 2) :
    (∃ i pc al sp x y z, i < j ∧ X.get (g, i) = some ⟨pc, .tensorStore al sp⟩ ∧
      TensorStore.writeLoc sp x y z =
        some ((P.outLoc (seqOf P g) (headOf P g) t v).at k)) ∨
    (∃ i pc a bs, i < j ∧ X.get (g, i) = some ⟨pc, .wr a bs⟩ ∧
      a.Covers ((P.outLoc (seqOf P g) (headOf P g) t v).at k)) := by
  have hlen : 1 ≤ P.length (seqOf P g) := by omega
  have hex := ho.2
  rw [ledExit_lead hl0 hlen] at hex
  have hin := hen
  obtain ⟨s0, -, -, hle⟩ := hin
  have hv := v.isLt
  by_cases hfull : t / 16 < P.length (seqOf P g) / 16
  · -- a token of a full tile: tensor store `v / 8` of tile `t / 16`
    left
    have hts : ((X.tr g).take j).countP isTStore = 16 * (P.length (seqOf P g) / 16) :=
      congrArg Led.tstores hex
    obtain ⟨i0, e0, hi0, he0, hc0, hcnt⟩ := exists_nthEv (X := X) (p := isTStore) (g := g)
      (k := j) (n := 16 * (t / 16) + v.val / 8) (by omega)
    obtain ⟨-, s1, hσ1, hI1⟩ := inv_of_nth hpre hX hg hen hi0 hσj he0 hc0 hcnt
      (congrArg Led.tstores hle) (fun j' s' ho' => by
        have h := ho'.2
        rw [ledExit_lead hl0 hlen] at h
        have h' : ((X.tr g).take j').countP isTStore = 16 * (P.length (seqOf P g) / 16) :=
          congrArg Led.tstores h
        omega)
    obtain ⟨pos, hr, hl, hev, -⟩ := store_good hpre hX hg he0 hσ1 hI1
    obtain ⟨pc0, kd0⟩ := e0
    cases kd0 <;> (try (simp [isTStore] at hc0; done))
    rename_i al sp
    obtain ⟨t', i', rfl, -, rfl⟩ := ev_ts_inv hev
    have hcnt' : ((X.tr g).take i0).countP isTStore = 16 * t' + i'.val := congrArg Led.tstores hl
    have hi' := i'.isLt
    obtain ⟨rfl, hiv⟩ : t' = t / 16 ∧ i'.val = v.val / 8 := by constructor <;> omega
    have hfull' : 16 * (t / 16) + 16 ≤ P.length (seqOf P g) := hr.pos.2.1
    obtain ⟨hw, -⟩ := tileSpec_slot hpre hg (x := v.val % 8) (y := t % 16) (z := k) hi' hfull'
      (by omega) (by omega) hk
    refine ⟨i0, pc0, _, _, v.val % 8, t % 16, k, hi0, he0, ?_⟩
    rw [hw]
    simp only [Params.outLoc, Loc.at, Option.some.injEq, Loc.mk.injEq, true_and]
    rw [show 16 * (t / 16) + t % 16 = t by omega]
    omega
  · -- a token of the partial last tile: global store `v % 8` of chunk `v / 8` of its row
    right
    have hgs : ((X.tr g).take j).countP isGWrite = 128 * (P.length (seqOf P g) % 16) :=
      congrArg Led.gstores hex
    obtain ⟨i0, e0, hi0, he0, hc0, hcnt⟩ := exists_nthEv (X := X) (p := isGWrite) (g := g)
      (k := j) (n := 8 * (16 * (t - 16 * (P.length (seqOf P g) / 16)) + v.val / 8) + v.val % 8)
      (by omega)
    obtain ⟨-, s1, hσ1, hI1⟩ := inv_of_nth hpre hX hg hen hi0 hσj he0 hc0 hcnt
      (congrArg Led.gstores hle) (fun j' s' ho' => by
        have h := ho'.2
        rw [ledExit_lead hl0 hlen] at h
        have h' : ((X.tr g).take j').countP isGWrite = 128 * (P.length (seqOf P g) % 16) :=
          congrArg Led.gstores h
        omega)
    obtain ⟨pos, hr, hl, hev, -⟩ := store_good hpre hX hg he0 hσ1 hI1
    obtain ⟨pc0, kd0⟩ := e0
    cases kd0 <;> (try (simp [isGWrite] at hc0; done))
    rename_i a bs
    obtain ⟨t', r', c', j', rfl, -, rfl, -⟩ := ev_wr_inv hev
    have hcnt' : ((X.tr g).take i0).countP isGWrite = 8 * (16 * r' + c') + j'.val :=
      congrArg Led.gstores hl
    obtain ⟨hpart, hrow, hc', -⟩ := hr.pos.2
    have hj' := j'.isLt
    obtain rfl : t = 16 * t' + r' := by omega
    have hv' : v.val = 8 * c' + j'.val := by omega
    refine ⟨i0, pc0, _, bs, hi0, he0, rfl, rfl, ?_, ?_⟩ <;>
      (simp only [wrAcc, Params.outLoc, Loc.at]; omega)

end

/-! ### The exit -/

/-- **The exit condition gives the entry condition of the epilogue**
(`Ref/Epilogue/Interface.lean: In`, through its `entry_of_store`): the thread is of the store
warp, at the site `bar_7` (instruction 3113), `%r1736` holds its index, `%p77` is true, `%r180`
is the election flag of its lane, and it has made six `bar.sync 0`. -/
theorem out_link {k : Nat} {d : D} (ho : Out P X g k d) :
    warp g = 5 ∧ d.site = .bar 7 ∧ d.w 2042 = W (tid g) ∧ d.p 77 = true ∧
      d.w 486 = W (if lane g = 0 then 1 else 0) ∧
      ((X.tr g).take k).countP (Execution.isBarId 0) = 6 :=
  ⟨ho.1.keep.store, ho.1.site, ho.1.tid', ho.1.role, ho.1.keep.elected,
    (congrArg Led.bars ho.2).trans (ledExit_bars P g)⟩

/-- **The counts at the exit, in the protocol layer's terms**: one successful poll of the state
mbarrier; and for the store leader (lane 0), per output stage `o`, one successful poll of
`storeFull o` and one arrival on `storeEmpty o` for each tile of the stage; for another lane
none. -/
theorem out_counts (hpre : Pre P L mem0) {k : Nat} {d : D} (ho : Out P X g k d) :
    okPolls (Bar.state.loc L (g / L.block)) ((X.tr g).take k) = 1 ∧
      ∀ o : Fin 2,
        okPolls ((Bar.storeFull o).loc L (g / L.block)) ((X.tr g).take k) =
          (if lane g = 0 then uses 2 (tiles (P.length (seqOf P g))) o.val else 0) ∧
        arrivals ((Bar.storeEmpty o).loc L (g / L.block)) ((X.tr g).take k) =
          (if lane g = 0 then uses 2 (tiles (P.length (seqOf P g))) o.val else 0) := by
  have hl := ho.2
  have hS : okPolls (stateBar P g) ((X.tr g).take k) = (ledExit P g).pollS :=
    congrArg Led.pollS hl
  have hF0 : okPolls (fullBar P g 0) ((X.tr g).take k) = (ledExit P g).pollF0 :=
    congrArg Led.pollF0 hl
  have hF1 : okPolls (fullBar P g 1) ((X.tr g).take k) = (ledExit P g).pollF1 :=
    congrArg Led.pollF1 hl
  have hE0 : arrivals (emptyBar P g 0) ((X.tr g).take k) = (ledExit P g).arrE0 :=
    congrArg Led.arrE0 hl
  have hE1 : arrivals (emptyBar P g 1) ((X.tr g).take k) = (ledExit P g).arrE1 :=
    congrArg Led.arrE1 hl
  have ht0 : tiles 0 = 0 := rfl
  refine ⟨?_, fun o => ?_⟩
  · rw [← stateBar_eq hpre, hS]
    unfold ledExit
    split_ifs <;> rfl
  · rw [← fullBar_eq hpre, ← emptyBar_eq hpre]
    fin_cases o
    · show okPolls (fullBar P g 0) _ = (if lane g = 0 then uses 2 _ 0 else 0) ∧
        arrivals (emptyBar P g 0) _ = (if lane g = 0 then uses 2 _ 0 else 0)
      rw [hF0, hE0]
      by_cases hlead : lane g = 0 ∧ 1 ≤ P.length (seqOf P g)
      · rw [ledExit_lead hlead.1 hlead.2]
        simp only [hlead.1, ↓reduceIte, uses]
        constructor <;> omega
      · have he : ledExit P g = ⟨6, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
          simp only [ledExit, hlead, ↓reduceIte]
        rw [he]
        by_cases h0 : lane g = 0
        · have h2 : P.length (seqOf P g) = 0 := by
            have : ¬ 1 ≤ P.length (seqOf P g) := fun h => hlead ⟨h0, h⟩
            omega
          simp only [h0, ↓reduceIte, uses, h2, ht0]
          first | trivial | exact ⟨rfl, rfl⟩ | (constructor <;> first | rfl | trivial)
        · simp only [h0, ↓reduceIte]
          first | trivial | exact ⟨rfl, rfl⟩ | (constructor <;> first | rfl | trivial)
    · show okPolls (fullBar P g 1) _ = (if lane g = 0 then uses 2 _ 1 else 0) ∧
        arrivals (emptyBar P g 1) _ = (if lane g = 0 then uses 2 _ 1 else 0)
      rw [hF1, hE1]
      by_cases hlead : lane g = 0 ∧ 1 ≤ P.length (seqOf P g)
      · rw [ledExit_lead hlead.1 hlead.2]
        simp only [hlead.1, ↓reduceIte, uses]
        constructor <;> omega
      · have he : ledExit P g = ⟨6, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
          simp only [ledExit, hlead, ↓reduceIte]
        rw [he]
        by_cases h0 : lane g = 0
        · have h2 : P.length (seqOf P g) = 0 := by
            have : ¬ 1 ≤ P.length (seqOf P g) := fun h => hlead ⟨h0, h⟩
            omega
          simp only [h0, ↓reduceIte, uses, h2, ht0]
          first | trivial | exact ⟨rfl, rfl⟩ | (constructor <;> first | rfl | trivial)
        · simp only [h0, ↓reduceIte]
          first | trivial | exact ⟨rfl, rfl⟩ | (constructor <;> first | rfl | trivial)

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Store

end
end

section

public section

/-! # The Store share of the progress contract

`Proof/Schedule/Defs.lean: RefProgress` is what the progress instance and the termination
bound need from the reference layer about a followed state `d` of a thread and the counts over
its earlier events. This file proves the share of the Store phase (a thread of the store warp
between its `bar.sync 0` at instruction 1402 and the one at 3113), in the pattern of
`Ref/Startup/Progress.lean` and `Ref/Producer/Progress.lean`: the statements do not import the
progress files; each is in the terms the field unfolds to (the field is named in the
docstring), for a state that satisfies the phase invariant `Inv`.

* `site_pc`, `region_store`: field `region` (a state of the phase is at instruction 1402 or at
  an instruction from 2945 to 3112, and the thread is of the store warp: `160 ≤ g % L.block`).
  A state of the phase is at the site of a position (`Pos.site`: a barrier, a poll, a tensor
  copy, a commit, a load, a store, a group wait, an arrival): never at an election, a shuffle, a
  matrix instruction or the exit (the vacuous cases of `collAt`, `tile_matrix`, `exitAt`).
* `tileOf`, `leftOf`: **the tile index and the counted events left as functions of the STATE**
  (its site and the registers `%r1806`, `%r1809`, `%r1811`), for the contract's `Nums.tile` and
  `Nums.left`; `tileOf_eq`, `leftOf_eq`: they are the position's `Pos.tile` and `leftAt`.
  `tilesOf_cta`: the tile count is the protocol layer's `ctaTiles P (g / L.block)`.
* `tileIdx_store`: fields `tile_le`, `tile_start`, `arrStoreEmpty`.
* `bar0_store`, `bar0_out`: field `bar0` (`bar0Of d.site.pc` unfolded).
* `poll_store`: fields `poll` and `pollStage` at the poll site 2987: the polled mbarrier is
  `Bar.storeFull` of the stage `tile % 2`, the thread is the store leader, `tile < tiles`, its
  successful polls of it are `uses 2 tile (tile % 2)` (= `roundOf (.storeFull o)` of the tile
  index), the instruction is past 1402, and every wait event the state can fire is on that
  mbarrier with the parity of those polls (`Bar.delta = 0`).
* `barStep_store`: field `barStep` for the one barrier of the phase (1402), by role: sub-step
  0, a later instruction; the successor is the poll of tile 0 (the store leader of a nonempty
  sequence: tile index 0) or the exit state at 3113 (the 31 other lanes and the leader of an
  empty sequence: there the tile index is the tile count, the field's "not smaller").
* `left_step`, `leftOf_dec`: field `left_dec`: a step of the machine from a state of the phase
  lowers `leftOf` by one, except a failed poll, which keeps it; at the exit nothing of the
  phase is left (`leftOf = 1` before the last event). The counted events of the phase: the
  barrier at 1402; per full tile 20 (the poll, 16 tensor stores, the commit, the group wait,
  the arrival); for a partial last tile with `R` live rows `3 + 192 R` (the poll, per row 16
  chunks of 4 reads and 8 stores, the group wait, the arrival).
* `inv_range`, `frame_store`: every class of events that no event of the phase belongs to keeps
  its count from the entry to every state of the phase (`quiet_of_kind`: a class that is false
  on the nine kinds of events of the phase): the fields `coll` (no warp collective) and the
  counts of the other roles' mbarriers. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Store
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Protocol (Bar uses storeLeader bar0Before bar0Pcs stageOf)

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-! ### Where the states of the phase are -/

/-- The sixteen tensor stores of a full tile are at the instructions 3052 to 3082. -/
theorem ts_pc (i : Fin 16) :
    (Site.tensorCopy ⟨226 + i.val, by have := i.isLt; omega⟩).pc = 3052 + 2 * i.val := by
  fin_cases i <;> rfl

/-- The eight global stores of a chunk are at the instructions 3025 to 3032. -/
theorem gst_pc (j : Fin 8) :
    (Site.store ⟨10 + j.val, by have := j.isLt; omega⟩).pc = 3025 + j.val := by
  fin_cases j <;> rfl

/-- **The instruction of a position**: 1402 at the entry, an instruction of the store leader's
loop (2945 to 3112) elsewhere. -/
theorem site_pc (pos : Pos) :
    (pos = .entry ∧ pos.site.pc = 1402) ∨ (pos ≠ .entry ∧ 2944 < pos.site.pc ∧
      pos.site.pc ≤ 3112) := by
  cases pos with
  | entry => exact .inl ⟨rfl, rfl⟩
  | ts t i =>
    refine .inr ⟨(by intro h; cases h), ?_⟩
    have := i.isLt
    rw [show (Pos.ts t i).site.pc = 3052 + 2 * i.val from ts_pc i]
    omega
  | gst t row c j =>
    refine .inr ⟨(by intro h; cases h), ?_⟩
    have := j.isLt
    rw [show (Pos.gst t row c j).site.pc = 3025 + j.val from gst_pc j]
    omega
  | wait t =>
    refine .inr ⟨(by intro h; cases h), ?_⟩
    rw [show (Pos.wait t).site.pc = 2987 from rfl]
    omega
  | commit t =>
    refine .inr ⟨(by intro h; cases h), ?_⟩
    rw [show (Pos.commit t).site.pc = 3083 from rfl]
    omega
  | ld0 t row c =>
    refine .inr ⟨(by intro h; cases h), ?_⟩
    rw [show (Pos.ld0 t row c).site.pc = 3020 from rfl]
    omega
  | ld1 t row c v0 =>
    refine .inr ⟨(by intro h; cases h), ?_⟩
    rw [show (Pos.ld1 t row c v0).site.pc = 3020 from rfl]
    omega
  | ld2 t row c v0 v1 =>
    refine .inr ⟨(by intro h; cases h), ?_⟩
    rw [show (Pos.ld2 t row c v0 v1).site.pc = 3020 from rfl]
    omega
  | ld3 t row c v0 v1 v2 =>
    refine .inr ⟨(by intro h; cases h), ?_⟩
    rw [show (Pos.ld3 t row c v0 v1 v2).site.pc = 3020 from rfl]
    omega
  | bwait t =>
    refine .inr ⟨(by intro h; cases h), ?_⟩
    rw [show (Pos.bwait t).site.pc = 3093 from rfl]
    omega
  | arrive t =>
    refine .inr ⟨(by intro h; cases h), ?_⟩
    rw [show (Pos.arrive t).site.pc = 3101 from rfl]
    omega

/-- The sub-step of the entry site. -/
theorem entry_sub : (Pos.entry).site.sub = 0 := rfl

/-- **Field `region`**: a state of the phase is at instruction 1402 or at an instruction of
the store leader's loop (2945 to 3112), and its thread is of the store warp. -/
theorem region_store (hpre : Pre P L mem0) {k : Nat} {s : D} (hI : Inv P X g k s) :
    (s.site.pc = 1402 ∨ (2944 < s.site.pc ∧ s.site.pc ≤ 3112)) ∧ 160 ≤ g % L.block := by
  obtain ⟨pos, hr, -⟩ := hI
  refine ⟨?_, ?_⟩
  · rw [hr.site]
    rcases site_pc pos with ⟨-, h⟩ | ⟨-, h⟩
    · exact .inl h
    · exact .inr h
  · rw [block_mod hpre]
    exact (warp_eq5_iff g).mp hr.keep.store

/-! ### The tile index and the counted events left, as functions of the state -/

/-- The tile count of the thread's block, in the protocol layer's form (`ctaTiles`). -/
theorem tilesOf_cta (hpre : Pre P L mem0) (g : Nat) :
    tiles (P.length (seqOf P g)) = tiles (P.length (g / L.block % P.sequences)) := by
  simp only [seqOf, hpre.block]

/-- **The tile index of a state of the phase, read off the state**: 0 at the barrier 1402, the
register `%r1806` (the tile counter of the store leader's loop) elsewhere. -/
@[expose]
def tileOf (d : D) : Nat :=
  match d.site with
  | .bar _ => 0
  | _ => (d.w 2112).toNat

/-- The counted events of a partial last tile of a sequence of `len` tokens: none when the
length is a multiple of 16, else the poll, 192 per live row, the group wait and the arrival. -/
@[expose]
def partEv (len : Nat) : Nat := if len % 16 = 0 then 0 else 3 + 192 * (len % 16)

/-- **The counted events left in the phase at a position** (`len` the length of the thread's
sequence, `lead` whether the thread is the store leader of a nonempty sequence). -/
@[expose]
def leftAt (len : Nat) (lead : Prop) [Decidable lead] : Pos → Nat
  | .entry => if lead then 1 + 20 * (len / 16) + partEv len else 1
  | .wait t => 20 * (len / 16 - t) + partEv len
  | .ts t i => 20 * (len / 16 - t) + partEv len - 1 - i.val
  | .commit t => 20 * (len / 16 - t) + partEv len - 17
  | .ld0 _ row c => 2 + 192 * (len % 16 - row) - 12 * c
  | .ld1 _ row c _ => 2 + 192 * (len % 16 - row) - 12 * c - 1
  | .ld2 _ row c _ _ => 2 + 192 * (len % 16 - row) - 12 * c - 2
  | .ld3 _ row c _ _ _ => 2 + 192 * (len % 16 - row) - 12 * c - 3
  | .gst _ row c j => 2 + 192 * (len % 16 - row) - 12 * c - 4 - j.val
  | .bwait t => if t < len / 16 then 20 * (len / 16 - t) + partEv len - 18 else 2
  | .arrive t => if t < len / 16 then 20 * (len / 16 - t) + partEv len - 19 else 1

/-- **The counted events left in the phase, read off the state**: the site gives the kind of
position and the index of a tensor store or of a global store; `%r1806` the tile, `%r1809` the
row and `%r1811` (8 times the chunk) the place in a partial tile. -/
@[expose]
def leftOf (P : Params) (g : Nat) (d : D) : Nat :=
  let len := P.length (seqOf P g)
  let t := (d.w 2112).toNat
  let row := (d.w 2115).toNat
  let c := (d.w 2117).toNat / 8
  match d.site with
  | .bar _ => if lane g = 0 ∧ 1 ≤ len then 1 + 20 * (len / 16) + partEv len else 1
  | .mbarWait _ => 20 * (len / 16 - t) + partEv len
  | .tensorCopy i => 20 * (len / 16 - t) + partEv len - 1 - (i.val - 226)
  | .bulkCommit _ => 20 * (len / 16 - t) + partEv len - 17
  | .load _ => 2 + 192 * (len % 16 - row) - 12 * c
  | .loadEl1 _ _ => 2 + 192 * (len % 16 - row) - 12 * c - 1
  | .loadEl2 _ _ _ => 2 + 192 * (len % 16 - row) - 12 * c - 2
  | .loadEl3 _ _ _ _ => 2 + 192 * (len % 16 - row) - 12 * c - 3
  | .store j => 2 + 192 * (len % 16 - row) - 12 * c - 4 - (j.val - 10)
  | .bulkWait _ => if t < len / 16 then 20 * (len / 16 - t) + partEv len - 18 else 2
  | .mbarArrive _ => if t < len / 16 then 20 * (len / 16 - t) + partEv len - 19 else 1
  | _ => 0

/-- **The tile index read off a state is the tile of its position.** -/
theorem tileOf_eq (hpre : Pre P L mem0) {pos : Pos} {d : D} (hr : RefAt P g pos d) :
    tileOf d = pos.tile := by
  obtain ⟨site, w, p, x⟩ := d
  have hs : site = pos.site := hr.site
  by_cases hp : pos = .entry
  · subst hp
    subst hs
    rfl
  · have h := tile_reg hpre hr hp
    subst hs
    cases pos <;> first | exact absurd rfl hp | exact h

/-- **The counted events left read off a state are those of its position.** -/
theorem leftOf_eq (hpre : Pre P L mem0) {pos : Pos} {d : D} (hr : RefAt P g pos d) :
    leftOf P g d = leftAt (P.length (seqOf P g)) (lane g = 0 ∧ 1 ≤ P.length (seqOf P g)) pos := by
  obtain ⟨site, w, p, x⟩ := d
  have hs : site = pos.site := hr.site
  by_cases hp : pos = .entry
  · subst hp
    subst hs
    rfl
  · have h := tile_reg hpre hr hp
    have hrow : ∀ {t row c n : Nat}, InChunk t row c n pos →
        (w 2115).toNat = row ∧ (w 2117).toNat / 8 = c := by
      intro t row c n hc
      obtain ⟨hpart, hrw, hcc, k2115, -, k2117, -⟩ := row_of hr hc
      dsimp only at k2115 k2117
      rw [k2115, k2117, toNat_W (by omega), toNat_W (by omega)]
      exact ⟨rfl, by omega⟩
    subst hs
    cases pos with
    | entry => exact absurd rfl hp
    | wait t => simp only [leftOf, leftAt, Pos.site, Pos.tile] at h ⊢; rw [h]
    | ts t i =>
      simp only [leftOf, leftAt, Pos.site, Pos.tile] at h ⊢
      rw [h, Nat.add_sub_cancel_left]
    | commit t => simp only [leftOf, leftAt, Pos.site, Pos.tile] at h ⊢; rw [h]
    | ld0 t row c =>
      obtain ⟨h1, h2⟩ := hrow (t := t) (row := row) (c := c) (n := 0) ⟨rfl, rfl, rfl, rfl⟩
      simp only [leftOf, leftAt, Pos.site] at h1 h2 ⊢
      rw [h1, h2]
    | ld1 t row c v0 =>
      obtain ⟨h1, h2⟩ := hrow (t := t) (row := row) (c := c) (n := 1) ⟨rfl, rfl, rfl, rfl⟩
      simp only [leftOf, leftAt, Pos.site] at h1 h2 ⊢
      rw [h1, h2]
    | ld2 t row c v0 v1 =>
      obtain ⟨h1, h2⟩ := hrow (t := t) (row := row) (c := c) (n := 2) ⟨rfl, rfl, rfl, rfl⟩
      simp only [leftOf, leftAt, Pos.site] at h1 h2 ⊢
      rw [h1, h2]
    | ld3 t row c v0 v1 v2 =>
      obtain ⟨h1, h2⟩ := hrow (t := t) (row := row) (c := c) (n := 3) ⟨rfl, rfl, rfl, rfl⟩
      simp only [leftOf, leftAt, Pos.site] at h1 h2 ⊢
      rw [h1, h2]
    | gst t row c j =>
      obtain ⟨h1, h2⟩ := hrow (t := t) (row := row) (c := c) (n := 4 + j.val)
        ⟨rfl, rfl, rfl, rfl⟩
      simp only [leftOf, leftAt, Pos.site] at h1 h2 ⊢
      rw [h1, h2, Nat.add_sub_cancel_left]
    | bwait t => simp only [leftOf, leftAt, Pos.site, Pos.tile] at h ⊢; rw [h]
    | arrive t => simp only [leftOf, leftAt, Pos.site, Pos.tile] at h ⊢; rw [h]

/-- **A step of the positions lowers the counted events left by one**, except the repetition of
a poll, which keeps them. -/
theorem left_step (hpre : Pre P L mem0) {pos pos' : Pos} {d d' : D}
    (hr : RefAt P g pos d) (hr' : RefAt P g pos' d')
    (hs : Step (P.length (seqOf P g)) pos pos') :
    leftAt (P.length (seqOf P g)) (lane g = 0 ∧ 1 ≤ P.length (seqOf P g)) pos' + 1 =
        leftAt (P.length (seqOf P g)) (lane g = 0 ∧ 1 ≤ P.length (seqOf P g)) pos ∨
      (pos' = pos ∧ ∃ t, pos = .wait t) := by
  obtain ⟨b1, b2, b3⟩ := len_facts hpre g
  have hp' : ∀ {t : Nat}, pos'.tile = t → pos' ≠ .entry → t < tiles (P.length (seqOf P g)) :=
    fun ht hne => ht ▸ (lead_of hr' hne).2
  cases hs with
  | entry =>
    left
    obtain ⟨hl, ht⟩ := lead_of hr' (by intro h; cases h)
    have hlen : 1 ≤ P.length (seqOf P g) := by
      simp only [Pos.tile] at ht
      omega
    simp only [leftAt, hl, hlen, and_self, ↓reduceIte]
    omega
  | retry t => exact .inr ⟨rfl, t, rfl⟩
  | full t h =>
    left
    simp only [leftAt, partEv, finVal]
    split_ifs <;> omega
  | part t h =>
    left
    have ht := (lead_of hr (by intro h; cases h)).2
    simp only [Pos.tile] at ht
    simp only [leftAt, partEv]
    split_ifs <;> omega
  | ts t i i' h =>
    left
    have hfull : 16 * t + 16 ≤ P.length (seqOf P g) := hr.pos.2.1
    have hi := i'.isLt
    simp only [leftAt, partEv]
    split_ifs <;> omega
  | commit t =>
    left
    have hfull : 16 * t + 16 ≤ P.length (seqOf P g) := hr.pos.2.1
    simp only [leftAt, partEv, finVal]
    split_ifs <;> omega
  | cwait t h =>
    left
    simp only [leftAt, partEv]
    split_ifs <;> omega
  | ld0 t row c v =>
    left
    obtain ⟨hpart, hrow, hc, -⟩ := hr.pos.2
    simp only [leftAt]
    omega
  | ld1 t row c v0 v =>
    left
    obtain ⟨hpart, hrow, hc, -⟩ := hr.pos.2
    simp only [leftAt]
    omega
  | ld2 t row c v0 v1 v =>
    left
    obtain ⟨hpart, hrow, hc, -⟩ := hr.pos.2
    simp only [leftAt]
    omega
  | ld3 t row c v0 v1 v2 =>
    left
    obtain ⟨hpart, hrow, hc, -⟩ := hr.pos.2
    simp only [leftAt, finVal]
    omega
  | gst t row c j j' h =>
    left
    obtain ⟨hpart, hrow, hc, -⟩ := hr.pos.2
    have hj := j'.isLt
    simp only [leftAt]
    omega
  | chunk t row c h =>
    left
    obtain ⟨hpart, hrow, hc, -⟩ := hr.pos.2
    simp only [leftAt, finVal]
    omega
  | row t row c hc h =>
    left
    obtain ⟨hpart, hrow, -, -⟩ := hr.pos.2
    simp only [leftAt, finVal]
    omega
  | last t row c hc h hp =>
    left
    simp only [leftAt, finVal]
    split_ifs <;> omega
  | bwait t =>
    left
    have ht := (lead_of hr (by intro h; cases h)).2
    simp only [Pos.tile] at ht
    simp only [leftAt, partEv]
    split_ifs <;> omega
  | next t h =>
    left
    simp only [leftAt, partEv]
    split_ifs <;> omega

/-- **At the exit nothing of the phase is left**: a position from which the phase is left has
one counted event left, its own. -/
theorem left_done {pos : Pos} {d d' : D} {δ : Led} (hr : RefAt P g pos d)
    (hx : pos.canExit) (hd : Done P g pos δ d')
    (hδ : δ = dBar ∨ ∃ o, δ = dArr o) :
    leftAt (P.length (seqOf P g)) (lane g = 0 ∧ 1 ≤ P.length (seqOf P g)) pos = 1 := by
  obtain ⟨-, hl⟩ := hd
  cases pos with
  | entry =>
    by_cases hlead : lane g = 0 ∧ 1 ≤ P.length (seqOf P g)
    · exfalso
      rw [ledExit_lead hlead.1 hlead.2] at hl
      have h0 := congrArg Led.pollF0 hl
      have hlen := hlead.2
      rcases hδ with rfl | ⟨o, rfl⟩ <;>
        simp only [led, ledEntry, dBar, dArr, Led.add_def, tiles] at h0 <;> omega
    · simp only [leftAt, hlead, ↓reduceIte]
  | arrive t =>
    have hp : Pos.arrive t ≠ .entry := by intro h; cases h
    obtain ⟨hl0, ht⟩ := lead_of hr hp
    simp only [Pos.tile] at ht
    have hlen : 1 ≤ P.length (seqOf P g) := by
      unfold tiles at ht
      omega
    rw [ledExit_lead hl0 hlen] at hl
    have h0 := congrArg Led.arrE0 hl
    have h1 := congrArg Led.arrE1 hl
    have ha := led_arr (len := P.length (seqOf P g)) hp
    simp only [Led.add_def, ha.1, ha.2, Pos.tile] at h0 h1
    have hsum : tiles (P.length (seqOf P g)) = t + 1 := by
      rcases hδ with rfl | ⟨o, rfl⟩
      · simp only [dBar] at h0 h1
        omega
      · simp only [dArr] at h0 h1
        split_ifs at h0 h1 <;> omega
    unfold tiles at hsum
    simp only [leftAt, partEv]
    split_ifs <;> omega
  | _ => exact hx.elim

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads)
include hpre hX hg

omit hX hg in
/-- **Fields `tile_le`, `tile_start`, `arrStoreEmpty`** at a state of the phase: the tile index
is at most the tile count, it is 0 at instruction 1402, and for each output stage the thread
has arrived on `storeEmpty` once per tile of the stage below the tile index. -/
theorem tileIdx_store {k : Nat} {s : D} (hI : Inv P X g k s) :
    tileOf s ≤ tiles (P.length (seqOf P g)) ∧ (s.site.pc ≤ 1402 → tileOf s = 0) ∧
      ∀ o : Fin 2, uses 2 (tileOf s) o.val ≤
        arrivals ((Bar.storeEmpty o).loc L (g / L.block)) ((X.tr g).take k) := by
  obtain ⟨pos, hr, hl⟩ := hI
  rw [tileOf_eq hpre hr]
  by_cases hp : pos = .entry
  · subst hp
    refine ⟨Nat.zero_le _, fun _ => rfl, fun o => ?_⟩
    have := o.isLt
    simp only [Pos.tile, uses]
    omega
  · refine ⟨Nat.le_of_lt (lead_of hr hp).2, fun h => ?_, fun o => ?_⟩
    · rw [hr.site] at h
      rcases site_pc pos with ⟨h1, -⟩ | ⟨-, h1, -⟩
      · exact absurd h1 hp
      · omega
    · rw [((counts_at hpre (L := L) hp hl).2.2 o).2]

omit hpre hX hg in
/-- **Field `bar0`** at a state of the phase: the thread's `bar.sync 0` so far are the
`bar.sync 0` instructions below its instruction (five at 1402, six in the loop). -/
theorem bar0_store {k : Nat} {s : D} (hI : Inv P X g k s) :
    ((X.tr g).take k).countP (Execution.isBarId 0) =
      (bar0Pcs.filter (· < s.site.pc)).length := by
  obtain ⟨pos, hr, hl⟩ := hI
  have hb : ((X.tr g).take k).countP (Execution.isBarId 0) = _ := congrArg Led.bars hl
  rw [hb, hr.site]
  rcases site_pc pos with ⟨rfl, -⟩ | ⟨hp, h1, h2⟩
  · rfl
  · rw [led_bars hp]
    have e1 : decide (85 < pos.site.pc) = true := decide_eq_true (by omega)
    have e2 : decide (110 < pos.site.pc) = true := decide_eq_true (by omega)
    have e3 : decide (379 < pos.site.pc) = true := decide_eq_true (by omega)
    have e4 : decide (620 < pos.site.pc) = true := decide_eq_true (by omega)
    have e5 : decide (621 < pos.site.pc) = true := decide_eq_true (by omega)
    have e6 : decide (1402 < pos.site.pc) = true := decide_eq_true (by omega)
    have e7 : decide (3113 < pos.site.pc) = false := decide_eq_false (by omega)
    have e8 : decide (3775 < pos.site.pc) = false := decide_eq_false (by omega)
    have e9 : decide (3834 < pos.site.pc) = false := decide_eq_false (by omega)
    simp [bar0Pcs, List.filter, e1, e2, e3, e4, e5, e6, e7, e8, e9]

omit hpre hX hg in
/-- **Field `bar0`** at the exit of the phase (instruction 3113): six `bar.sync 0`. -/
theorem bar0_out {k : Nat} {s : D} (ho : Out P X g k s) :
    ((X.tr g).take k).countP (Execution.isBarId 0) =
      (bar0Pcs.filter (· < s.site.pc)).length := by
  have hb : ((X.tr g).take k).countP (Execution.isBarId 0) = _ := congrArg Led.bars ho.2
  rw [hb, ledExit_bars, ho.1.site]
  rfl

omit hX in
/-- **Fields `poll` and `pollStage`** at a poll state of the phase: the tile `t` is below the
tile count; the polled mbarrier is `Bar.storeFull` of stage `t % 2` of the thread's block; the
thread is the store leader; its successful polls of that mbarrier are `uses 2 t (t % 2)`; the
instruction is past 1402; and every wait event that a concrete state of this state can fire is
on that mbarrier, with the parity of those polls. -/
theorem poll_store {k : Nat} {s : D} {j : Fin 10} (hI : Inv P X g k s)
    (hs : s.site = .mbarWait j) :
    ∃ t, RefAt P g (.wait t) s ∧ tileOf s = t ∧ t < tiles (P.length (seqOf P g)) ∧
      g = storeLeader L (g / L.block) ∧ 1402 < s.site.pc ∧
      okPolls ((Bar.storeFull (stageOf t)).loc L (g / L.block)) ((X.tr g).take k) =
        uses 2 t (stageOf t).val ∧
      ∀ {tt : TState} {ins : Instr} {e : Event} {o : Option TState},
        (code L g).AtD s tt → kernel.code[s.site.pc]? = some ins →
        Fires s.site.pc (eventTmpl Assumptions.all L g tt ins.op) e o →
        ∀ l q ok acq sc, e.kind = .wait l q ok acq sc →
          l = (Bar.storeFull (stageOf t)).loc L (g / L.block) ∧
            q % 2 = okPolls l ((X.tr g).take k) % 2 := by
  obtain ⟨pos, hr, hl⟩ := hI
  obtain ⟨t, rfl⟩ : ∃ t, pos = .wait t := by
    have h := hr.site.symm.trans hs
    cases pos <;> first | exact ⟨_, rfl⟩ | exact absurd h (by simp [Pos.site])
  have hp : Pos.wait t ≠ .entry := by intro h; cases h
  obtain ⟨-, -, hc⟩ := counts_at hpre (L := L) hp hl
  have hpoll := (hc (stageOf t)).1
  simp only [Pos.tile, Pos.polled, Nat.add_zero] at hpoll
  refine ⟨t, hr, tileOf_eq hpre hr, (lead_of hr hp).2, leader_at hpre hr hp, ?_, hpoll, ?_⟩
  · rw [hr.site]
    show (1402 : Nat) < (Site.mbarWait 9).pc
    decide
  · intro tt ins e o hat hcode hf l q ok acq sc hk
    obtain ⟨site, w, p, x⟩ := s
    obtain rfl : site = (Pos.wait t).site := hr.site
    obtain ⟨ok', rfl⟩ := ev_at hpre hg (.wait t) hr hat hcode hf
    cases hk
    have hm : fullBar P g (t % 2) = (Bar.storeFull (stageOf t)).loc L (g / L.block) :=
      fullBar_eq hpre g (stageOf t)
    rw [hm, hpoll]
    refine ⟨rfl, ?_⟩
    simp only [uses, stageOf_val]
    omega

/-- **Field `barStep`** for the one barrier of the phase: a barrier event at a state of the
phase is fired at the entry (instruction 1402, sub-step 0, tile index 0); the successor of the
machine is at a later instruction, and it is the poll of tile 0 (the store leader of a nonempty
sequence) or the exit state at instruction 3113 (every other thread of the store warp). -/
theorem barStep_store {k pc id : Nat} {cnt : Option Nat} {m : BarMode} {s s' : D}
    (he : X.get (g, k) = some ⟨pc, .bar id cnt m⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k s)
    (hn : Thread.next L g s ⟨pc, .bar id cnt m⟩ = some (some s')) :
    s.site.pc = 1402 ∧ s.site.sub = 0 ∧ tileOf s = 0 ∧ s.site.pc < s'.site.pc ∧
      ((RefAt P g (.wait 0) s' ∧ tileOf s' = 0) ∨
        (¬ (lane g = 0 ∧ 1 ≤ P.length (seqOf P g)) ∧ Exit P g s')) := by
  obtain ⟨pos, hr, hl, hev, -⟩ := store_good hpre hX hg he hσ hI
  obtain ⟨rfl, -⟩ := ev_bar_inv hev
  have ht0 := tileOf_eq hpre hr
  obtain ⟨site, w, p, x⟩ := s
  obtain rfl : site = (Pos.entry).site := hr.site
  refine ⟨rfl, rfl, ht0, ?_⟩
  rcases step_at hpre hg .entry hr hn with ⟨pos', h1, h2, h3⟩ | ⟨-, hE, hx⟩
  · cases h3
    refine ⟨?_, .inl ⟨h1, tileOf_eq hpre h1⟩⟩
    rw [h1.site]
    show (Site.bar 5).pc < (Site.mbarWait 9).pc
    decide
  · refine ⟨?_, .inr ⟨fun hlead => ?_, hE⟩⟩
    · rw [hE.site]
      show (Site.bar 5).pc < (Site.bar 7).pc
      decide
    · rw [ledExit_lead hlead.1 hlead.2] at hx
      have h0 := congrArg Led.pollF0 hx
      have hlen := hlead.2
      simp only [led, ledEntry, evDelta, dBar, Led.add_def, tiles] at h0
      omega

omit hX in
/-- **Field `left_dec`**: a step of the machine from a state of the phase lowers the counted
events left in the phase (`leftOf`) by the count of the event (1, or 0 for a failed poll); the
successor is a state of a position of the phase, or the exit state, before which exactly one
counted event of the phase was left. -/
theorem leftOf_dec {k : Nat} {s s' : D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k s)
    (hn : Thread.next L g s e = some (some s')) :
    ((∃ pos', RefAt P g pos' s') ∧
        leftOf P g s' + (if e.counts then 1 else 0) ≤ leftOf P g s) ∨
      (Exit P g s' ∧ leftOf P g s = 1) := by
  obtain ⟨pos, hr, hl⟩ := hI
  have hleft := leftOf_eq hpre hr
  obtain ⟨site, w, p, x⟩ := s
  obtain rfl : site = pos.site := hr.site
  rcases step_at hpre hg pos hr hn with ⟨pos', h1, h2, h3⟩ | ⟨hx, hd⟩
  · left
    refine ⟨⟨pos', h1⟩, ?_⟩
    rw [leftOf_eq hpre h1, hleft]
    rcases left_step hpre hr h1 h3 with h | ⟨rfl, t, rfl⟩
    · split_ifs <;> omega
    · -- a poll that leads back to itself has failed
      have hn' := (next_mbarWait_9 (L := L) (g := g) _ _ _ _).symm.trans hn
      obtain ⟨pc, kd⟩ := e
      cases kd <;> (try (simp at hn'; done))
      rename_i l q ok acq sc
      cases ok
      · simp [Event.counts]
      · exfalso
        have h0 := congrArg Led.pollF0 h2
        have h1' := congrArg Led.pollF1 h2
        simp only [led, evDelta, dPoll, Led.add_def] at h0 h1'
        split_ifs at h0 h1' <;> omega
  · right
    refine ⟨hd.1, ?_⟩
    rw [hleft]
    refine left_done hr hx hd ?_
    cases pos <;> first
      | exact hx.elim
      | exact .inl rfl
      | exact .inr ⟨_, rfl⟩

/-- **The states of the phase before a state of the phase**: the invariant holds at every
followed state from the entry up to a state with the invariant. -/
theorem inv_range {k0 k : Nat} {s : D} (hen : Entered P L X g k0)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k s) :
    ∀ i si, k0 ≤ i → i < k → Frame.stateAt (code L) X g i = some (some si) →
      Inv P X g i si := by
  intro i si hi hik hσi
  obtain ⟨pos, hr, hl⟩ := hI
  by_cases hlen : i < (X.tr g).length
  · obtain ⟨si', hσi', hI'⟩ :=
      inv_before hpre hX hg hen hi (Nat.le_of_lt hik) hlen hσ hr hl
    obtain rfl : si' = si := Option.some.inj (Option.some.inj (hσi'.symm.trans hσi))
    exact hI'
  · have e1 : (X.tr g).take i = (X.tr g).take k := by
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    have e2 : Frame.stateAt (code L) X g i = Frame.stateAt (code L) X g k := by
      rw [Frame.stateAt_of_le (by omega), Frame.stateAt_of_le (k := k) (by omega)]
    obtain rfl : s = si := Option.some.inj (Option.some.inj ((hσ.symm.trans e2.symm).trans hσi))
    exact ⟨pos, hr, by rw [e1]; exact hl⟩

omit hpre hX hg in
/-- A class that is false on the nine kinds of events of the phase is false on its events. -/
theorem quiet_of_kind {c : Event → Bool} (h : ∀ e, phaseKind e.kind → c e = false) :
    ∀ pos x e, EvX P g pos x e → c e = false :=
  fun _ _ e hev => h e (ev_kind hev)

/-- **The count of a class that the phase does not touch** is the same at a state of the phase
(or at its first exit) as at the entry: `hin` says that the followed states from `k0` up to `k`
have the invariant (`inv_range`, or the first exit of `Ref/Chain.lean: Phase.Traces.first`). -/
theorem frame_store {k0 k : Nat} {s : D} {c : Event → Bool} (hk0 : k0 ≤ k)
    (hσ : Frame.stateAt (code L) X g k = some (some s))
    (hin : ∀ i si, k0 ≤ i → i < k → Frame.stateAt (code L) X g i = some (some si) →
      Inv P X g i si)
    (hc : ∀ pos x e, EvX P g pos x e → c e = false) :
    ((X.tr g).take k).countP c = ((X.tr g).take k0).countP c := by
  refine countP_take_eq c hk0 fun i e hi hik he => ?_
  obtain ⟨si, hσi⟩ := followed_of_le hσ (Nat.le_of_lt hik)
  obtain ⟨pos, -, -, hev, -⟩ := store_good hpre hX hg he hσi (hin i si hi hik hσi)
  exact hc pos _ e hev

end

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Store

end
end

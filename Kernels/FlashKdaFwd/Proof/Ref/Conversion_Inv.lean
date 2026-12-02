-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
import Kernels.FlashKdaFwd.Proof.Ref.Thread_Sound
public import Kernels.FlashKdaFwd.Proof.Ref.Startup_Inv
public import Kernels.FlashKdaFwd.Proof.Ref.Chain
public import Kernels.FlashKdaFwd.Proof.Ref.Thread_DataLib
import Kernels.FlashKdaFwd.Proof.Ref.PointerRunProofsV5
import Kernels.FlashKdaFwd.Proof.Ref.ParamBridge
import Kernels.FlashKdaFwd.Proof.Ref.InstructionLookup
import Kernels.FlashKdaFwd.Proof.Cert.Shard0
import Kernels.FlashKdaFwd.Proof.Cert.Shard1
import Kernels.FlashKdaFwd.Proof.Cert.Shard2
import Kernels.FlashKdaFwd.Proof.Cert.Shard3
import Kernels.FlashKdaFwd.Proof.Cert.Shard4
import Kernels.FlashKdaFwd.Proof.Cert.Shard5
import Kernels.FlashKdaFwd.Proof.Cert.Shard6
import Kernels.FlashKdaFwd.Proof.Cert.Shard7
public import Kernels.FlashKdaFwd.Proof.Ref.StartupTransitions
import Kernels.FlashKdaFwd.Proof.Ref.TransitionEquationsV5
public import Lemmas.V5.Domain.Trace
import Kernels.FlashKdaFwd.Proof.Ref.Thread_Never
import Kernels.FlashKdaFwd.Proof.Ref.Startup_Shapes
import Kernels.FlashKdaFwd.Proof.Ref.Kinds_Fires
public import Kernels.FlashKdaFwd.Proof.Ref.Swizzle
public import Kernels.FlashKdaFwd.Proof.Contracts

open PTX.Kernels.FlashKdaFwd.Protocol (AccessOf AsyncOf)
open PTX.V5 (okPoll arrivesOn arrivals)

section

public section

/-! # The Conversion phase of the reference layer: entry and exit (statements)

The Conversion phase is the stretch of the program from instruction 387 to 621, executed by
all 192 threads of a block: the proxy fence at 387, the two loops in which a thread converts
its share of the 128 × 128 FP32 state to bfloat16 (per element one generic `ld.b32` through a
swizzled shared pointer, `cvt.rn.bf16.f32`, one `st.shared.b16` into the bfloat16 copy
`state_acc`), and the two `bar.sync 0` at 620 and 621. Its boundary with the other phases:

* **entry**: the exit of the startup phase (`Startup.Exit`, `Startup.Out`): the state at the
  site `fenceProxy_0` (instruction 387), before its event, with the ledger `Startup.ledExit`;
* **exit** (`Exit`, `Out`): the state after the transition of the second `bar.sync 0` (621),
  which is the first site of the CarryLoad phase: `load_31` (instruction 765) for a compute
  thread, `fenceProxy_1` (instruction 1401) for a thread of the load or the store warp. The
  local code in between (622 to 764) builds the base pointer of the carry loads and clears the
  128 carry registers.

**What a thread converts.** The state has 16384 elements; element `e` is the 2-byte slot at
offset `2 e` of `state_acc` (the first 32768 bytes of the block's shared window) and is read
from the FP32 buffer (offsets 32768 to 98304) at the *swizzled* address of offset `4 e`. A
thread of warp `w` and lane `l` converts the elements `slot0 g r` and `slot0 g r + 1` for the
*pairs* `r < pairs g`: pair `r` has the *pair index* `w + 6 r` (below 256), and
`slot0 g r = 1024 (i % 16) + 64 (i / 16) + 2 l` for the pair index `i`. A compute thread has 43
pairs (86 elements), a thread of the other two warps 42 (84 elements). The first `head g`
pairs (3 or 2) are converted by the first loop (instructions 406 to 452, one pair a round), the
other 40 by the second loop (453 to 618, four pairs a round).

**The swizzle.** The kernel computes the address of a generic access as
`p ^ ((p >> 3) & 16)` for the pointer `p` (the assumption `sharedBits` reads the three
instructions on the pointer's offset in the block's window): bit 4 of the address is flipped
when bit 7 is set. `swzN` is that function on numbers.

Abbreviations: `S` is the shared base `P.sharedBase`; `W n` is the 64-bit word of the number
`n`; a register is named by its id in the generated thread machine. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Conversion
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section

/-! ### The numbers of the phase -/

/-- The number of rounds of the first loop (one pair a round): 3 for a compute thread, 2 for a
thread of the load or the store warp. -/
@[expose]
def head (g : Nat) : Nat := if warp g < 4 then 3 else 2

/-- The number of pairs of elements a thread converts: 43 for a compute thread, 42 for a
thread of the other two warps. -/
@[expose]
def pairs (g : Nat) : Nat := head g + 40

/-- The pair index of the `r`-th pair of a thread (the loop variable `%r1795`): the warp index
plus six times the ordinal. -/
@[expose]
def pairIx (g r : Nat) : Nat := warp g + 6 * r

/-- The even element of the `r`-th pair of a thread (the index `%r245` of the code). -/
@[expose]
def slot0 (g r : Nat) : Nat :=
  1024 * (pairIx g r % 16) + 64 * (pairIx g r / 16) + 2 * lane g

/-- **The `i`-th element a thread converts**, for `i < 2 * pairs g`: the two elements of a pair
follow each other. -/
@[expose]
def slotOf (g i : Nat) : Nat := slot0 g (i / 2) + i % 2

/-- The swizzle of a shared address: bit 4 is flipped when bit 7 is set. -/
@[expose]
def swzN (n : Nat) : Nat := n ^^^ ((n >>> 3) &&& 16)

/-- **The address a thread reads element `e` from**: the swizzled address of offset `4 e` of
the FP32 buffer. -/
@[expose]
def rdAddr (P : Params) (e : Nat) : Nat := swzN (P.sharedBase + 32768 + 4 * e)

/-- **The address a thread writes element `e` to**: offset `2 e` of `state_acc`. -/
@[expose]
def wrAddr (P : Params) (e : Nat) : Nat := P.sharedBase + 2 * e

/-- The generic pointer to address `n` of the shared window of the thread's own block: what a
pointer register (an opaque slot of the thread machine) holds. -/
@[expose]
def sptr (g n : Nat) : Value := .ptr 64 true (.shared (cta g) (cta g)) (W n)

/-- **The base of the carry loads of a compute thread** (the pointer `%rd4`, built at the
instructions 622 to 631): the shared base plus `1024 w + 64 (l % 4) + 4 (l / 4)` for warp `w`
and lane `l`. The `j`-th carry load reads at the swizzled address of this base plus a constant
of the code. -/
@[expose]
def carryBase (P : Params) (g : Nat) : Nat :=
  P.sharedBase + (1024 * warp g + 64 * (lane g % 4) + 4 * (lane g / 4))

/-! ### The registers that the two phases carry -/

/-- **The registers of the startup phase's exit**, which the Conversion and CarryLoad phases
read but never write: the thread and warp index and the pointer to the offsets array
(`Startup.Base`: `%r1`, `%r2`, `%rd1`), the six role flags (`%p83` to `%p88`),
`%cluster_ctarank` (`%r46`), the results of the scan (`Startup.Scan`: `%r8`, `%r9`, `%r1793`,
`%rd2`) and the flag of the election at instruction 312 (`%r180`). -/
structure Keep (P : Params) (g : Nat) (d : D) : Prop where
  base : Startup.Base P g d
  flags : Startup.Flags g d.p
  rank : d.w 352 = W 0
  scan : Startup.Scan P g d
  elected : d.w 486 = W (if lane g = 0 then 1 else 0)

theorem Keep.of_exit {P : Params} {g : Nat} {d : D} (h : Startup.Exit P g d) : Keep P g d :=
  ⟨h.base, h.flags, h.rank, h.scan, h.elected⟩

/-! ### The entry -/

/-- **The entry condition of the Conversion phase**: the exit of the startup phase, the state
at the proxy fence of instruction 387 before its event. -/
abbrev Entry (P : Params) (g : Nat) (d : D) : Prop := Startup.Exit P g d

/-- The entry condition before the thread's event `k`, with the ledger. -/
abbrev In (P : Params) (X : Execution) (g k : Nat) (d : D) : Prop := Startup.Out P X g k d

/-! ### The exit -/

/-- **The state at the exit of the Conversion phase** (the entry of the CarryLoad phase): the
carried registers; a compute thread is at its first carry load (`load_31`, instruction 765)
with the base pointer of the carry loads in `%rd4` and the swizzled address of the first load
in `%rd116`; a thread of the load or the store warp is at the proxy fence of instruction
1401. -/
structure Exit (P : Params) (g : Nat) (d : D) : Prop where
  keep : Keep P g d
  site : d.site = if tid g < 128 then .load 31 else .fenceProxy 1
  base : tid g < 128 → d.x 2250 = sptr g (carryBase P g)
  first : tid g < 128 → d.x 2362 = sptr g (swzN (carryBase P g + 32768))

/-- The number of events of the Conversion phase of a thread: the proxy fence, a load and a
store per element, two `bar.sync 0`. -/
@[expose]
def len (g : Nat) : Nat := 3 + 4 * pairs g

/-- **The ledger at the exit**: the startup's, with five `bar.sync 0` (the phase adds no
mbarrier event, no tensor load and no shuffle). -/
@[expose]
def ledExit (g : Nat) : Startup.Led :=
  ⟨5, (Startup.ledExit g).inits, (Startup.ledExit g).arrs, (Startup.ledExit g).issues, 1, 3⟩

/-- **The exit condition of the Conversion phase** before the thread's event `k`. -/
@[expose]
def Out (P : Params) (X : Execution) (g k : Nat) (d : D) : Prop :=
  Exit P g d ∧ Startup.ledOf ((X.tr g).take k) = ledExit g

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Conversion

end

public section

/-! # The reference invariant of the Conversion phase (instructions 387 to 621): statement

**How the code is laid out.** A thread converts `pairs g` pairs of elements (43 or 42). The
first loop (instructions 406 to 452) converts one pair a round and runs `head g` rounds (3 or
2: the remainder of the pair count modulo 4, plus 2); the second loop (453 to 618) converts
four pairs a round and runs 10 rounds. Per element there are two sites: the generic load of
the FP32 entry and the store of the bfloat16 slot. So the phase has 23 sites: the proxy fence
(387), ten loads (`load_21` to `load_30`), ten stores (`store_0` to `store_9`) and the two
`bar.sync 0` (620, 621).

**Positions.** A position (`Pos`) is a site of the phase with a ghost index that says where
the loop is: `ld j u` and `st j u` are the load and the store number `j < 10` of the code
(`j < 2`: the two elements of the first loop's pair; `2 ≤ j`: the eight elements of the second
loop's four pairs), in the round whose first pair has the ordinal `u` among the thread's pairs
(`u < head g` in the first loop; `u = head g + 4 m` in round `m < 10` of the second). The
element at such a position is element `elemIx j u` of the thread (`slotOf g (elemIx j u)`).

**The invariant** (`Inv`) of a state before the thread's event `k`, for a thread whose
Conversion phase began at event `k0`: a position; the carried registers (`Keep`) and the
position's registers in closed form (`AtPos`), among them the opaque slots that hold generic
pointers (`sptr g a`: the pointer to address `a` of the block's window); the ledger of the
first `k` events (`led`: the startup's with the `bar.sync 0` of the phase); the number of
events since the entry (`k = k0 + done pos`), so that the position, and with it the element
that an event converts, is a function of the event's index; and at a store the link to the
load before it (`Link`: the stored register holds the narrowed value of what that load
returned).

Abbreviations: `S` is the shared base `P.sharedBase`, `W n` the 64-bit word of `n`. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Conversion
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section

/-! ### Positions -/

/-- The sites of the Conversion phase, with the ordinal `u` of the first pair of the current
round. -/
inductive Pos where
  | fence
  | ld (j : Fin 10) (u : Nat)
  | st (j : Fin 10) (u : Nat)
  | bar (j : Fin 2)
deriving instance @[expose] DecidableEq for Pos

/-- The site of a position. -/
@[expose]
def Pos.site : Pos → Site
  | .fence => .fenceProxy 0
  | .ld j _ => .load ⟨21 + j.val, by omega⟩
  | .st j _ => .store ⟨j.val, by omega⟩
  | .bar j => .bar ⟨3 + j.val, by omega⟩

/-- The pair of a round that load or store `j` of the code works on (0 in the first loop, 0 to
3 in the second). -/
@[expose]
def qOf (j : Nat) : Nat := [0, 0, 0, 0, 1, 1, 2, 2, 3, 3].getD j 0

/-- **The ordinal, among the elements the thread converts, of the element at load or store `j`
in the round whose first pair is `u`.** -/
@[expose]
def elemIx (j u : Nat) : Nat := 2 * (u + qOf j) + j % 2

/-- The opaque slot the loaded FP32 value of load `j` is written to (`%r233`, `%r234`, `%r258`
to `%r265`). -/
@[expose]
def ldReg (j : Nat) : Nat := [539, 540, 564, 565, 566, 567, 568, 569, 570, 571].getD j 0

/-- The opaque slot of the narrowed value that store `j` writes (`%rs7` to `%rs16`). -/
@[expose]
def nrReg (j : Nat) : Nat := [96, 97, 98, 99, 100, 101, 102, 103, 104, 105].getD j 0

/-! ### Facts -/

/-- The three words of the lane that both loops read (`%r10`, `%r11`, `%r12`): `2 l + 1`,
`l / 4` and `2 (l % 4)` for the lane `l`. -/
@[expose]
def LaneW (g : Nat) (d : D) : Prop :=
  d.w 316 = W (2 * lane g + 1) ∧ d.w 317 = W (lane g / 4) ∧ d.w 318 = W (2 * (lane g % 4))

/-- The word `%r13` of the first loop's exit test: the pair count modulo 4. -/
@[expose]
def rem4 (g : Nat) : Nat := if warp g < 4 then 1 else 0

/-- **A round of the first loop** whose pair has the ordinal `u`: the round counter
(`%r1794`), the word of the exit test (`%r13`) and the pair index (`%r1795`). -/
@[expose]
def First (g u : Nat) (d : D) : Prop :=
  u < head g ∧ d.w 2100 = W u ∧ d.w 319 = W (rem4 g) ∧ d.w 2101 = W (pairIx g u)

/-- **A round of the second loop** whose first pair has the ordinal `u`: the pair index of that
pair (`%r1795`). -/
@[expose]
def Second (g u : Nat) (d : D) : Prop :=
  (∃ m, m < 10 ∧ u = head g + 4 * m) ∧ d.w 2101 = W (pairIx g u)

/-- The word `%r242` (and its copies in the second loop) of the pair `r`: the part of the
element index that the second element of the pair is computed from. -/
@[expose]
def hiOf (g r : Nat) : Nat := 1024 * (pairIx g r % 16) + 256 * (lane g % 4)

/-- **The registers at a position.** At a load: the element index, the shared base and the
swizzled address (an opaque slot); at a store: the address of the slot. The base pointer of a
loop (`%rd48`, `%rd62`) and the words the next element is computed from are kept as long as
the code reads them. -/
@[expose]
def AtPos (P : Params) (g : Nat) : Pos → D → Prop
  | .fence, _ => True
  | .ld j u, d =>
    let S := P.sharedBase
    LaneW g d ∧
    match j.val with
    | 0 => First g u d ∧ d.w 548 = W (hiOf g u) ∧ d.w 551 = W (slot0 g u) ∧ d.w 552 = W S ∧
      d.x 2294 = sptr g S ∧ d.x 2299 = sptr g (rdAddr P (slot0 g u))
    | 1 => First g u d ∧ d.w 560 = W (slot0 g u + 1) ∧ d.w 552 = W S ∧
      d.x 2305 = sptr g (rdAddr P (slot0 g u + 1))
    | 2 => Second g u d ∧ d.w 579 = W (hiOf g u) ∧ d.w 582 = W (slot0 g u) ∧ d.w 583 = W S ∧
      d.x 2308 = sptr g S ∧ d.x 2313 = sptr g (rdAddr P (slot0 g u))
    | 3 => Second g u d ∧ d.w 591 = W (slot0 g u + 1) ∧ d.w 583 = W S ∧ d.x 2308 = sptr g S ∧
      d.x 2319 = sptr g (rdAddr P (slot0 g u + 1))
    | 4 => Second g u d ∧ d.w 594 = W (pairIx g (u + 1)) ∧ d.w 602 = W (hiOf g (u + 1)) ∧
      d.w 605 = W (slot0 g (u + 1)) ∧ d.w 583 = W S ∧ d.x 2308 = sptr g S ∧
      d.x 2325 = sptr g (rdAddr P (slot0 g (u + 1)))
    | 5 => Second g u d ∧ d.w 613 = W (slot0 g (u + 1) + 1) ∧ d.w 583 = W S ∧
      d.x 2308 = sptr g S ∧ d.x 2331 = sptr g (rdAddr P (slot0 g (u + 1) + 1))
    | 6 => Second g u d ∧ d.w 616 = W (pairIx g (u + 2)) ∧ d.w 624 = W (hiOf g (u + 2)) ∧
      d.w 627 = W (slot0 g (u + 2)) ∧ d.w 583 = W S ∧ d.x 2308 = sptr g S ∧
      d.x 2337 = sptr g (rdAddr P (slot0 g (u + 2)))
    | 7 => Second g u d ∧ d.w 635 = W (slot0 g (u + 2) + 1) ∧ d.w 583 = W S ∧
      d.x 2308 = sptr g S ∧ d.x 2343 = sptr g (rdAddr P (slot0 g (u + 2) + 1))
    | 8 => Second g u d ∧ d.w 638 = W (pairIx g (u + 3)) ∧ d.w 646 = W (hiOf g (u + 3)) ∧
      d.w 649 = W (slot0 g (u + 3)) ∧ d.w 583 = W S ∧ d.x 2308 = sptr g S ∧
      d.x 2349 = sptr g (rdAddr P (slot0 g (u + 3)))
    | _ => Second g u d ∧ d.w 657 = W (slot0 g (u + 3) + 1) ∧ d.w 583 = W S ∧
      d.x 2355 = sptr g (rdAddr P (slot0 g (u + 3) + 1))
  | .st j u, d =>
    let S := P.sharedBase
    LaneW g d ∧
    match j.val with
    | 0 => First g u d ∧ d.w 548 = W (hiOf g u) ∧ d.w 552 = W S ∧ d.x 2294 = sptr g S ∧
      d.w 554 = W (wrAddr P (slot0 g u))
    | 1 => First g u d ∧ d.w 562 = W (wrAddr P (slot0 g u + 1))
    | 2 => Second g u d ∧ d.w 579 = W (hiOf g u) ∧ d.w 583 = W S ∧ d.x 2308 = sptr g S ∧
      d.w 585 = W (wrAddr P (slot0 g u))
    | 3 => Second g u d ∧ d.w 583 = W S ∧ d.x 2308 = sptr g S ∧
      d.w 593 = W (wrAddr P (slot0 g u + 1))
    | 4 => Second g u d ∧ d.w 594 = W (pairIx g (u + 1)) ∧ d.w 602 = W (hiOf g (u + 1)) ∧
      d.w 583 = W S ∧ d.x 2308 = sptr g S ∧ d.w 607 = W (wrAddr P (slot0 g (u + 1)))
    | 5 => Second g u d ∧ d.w 583 = W S ∧ d.x 2308 = sptr g S ∧
      d.w 615 = W (wrAddr P (slot0 g (u + 1) + 1))
    | 6 => Second g u d ∧ d.w 616 = W (pairIx g (u + 2)) ∧ d.w 624 = W (hiOf g (u + 2)) ∧
      d.w 583 = W S ∧ d.x 2308 = sptr g S ∧ d.w 629 = W (wrAddr P (slot0 g (u + 2)))
    | 7 => Second g u d ∧ d.w 583 = W S ∧ d.x 2308 = sptr g S ∧
      d.w 637 = W (wrAddr P (slot0 g (u + 2) + 1))
    | 8 => Second g u d ∧ d.w 638 = W (pairIx g (u + 3)) ∧ d.w 646 = W (hiOf g (u + 3)) ∧
      d.w 583 = W S ∧ d.x 2308 = sptr g S ∧ d.w 651 = W (wrAddr P (slot0 g (u + 3)))
    | _ => Second g u d ∧ d.w 659 = W (wrAddr P (slot0 g (u + 3) + 1))
  | .bar _, d => d.w 317 = W (lane g / 4) ∧ d.p 30 = decide (127 < tid g)

/-- **The reference invariant of a state at a position.** -/
structure RefAt (P : Params) (g : Nat) (pos : Pos) (d : D) : Prop where
  site : d.site = pos.site
  keep : Keep P g d
  pos : AtPos P g pos d

/-! ### The ledger and the number of events -/

/-- **The ledger before a position**: the startup's exit ledger; the second `bar.sync 0` of
the phase has one more `bar.sync 0` before it. -/
@[expose]
def led (g : Nat) : Pos → Startup.Led
  | .bar j => ⟨3 + j.val, (Startup.ledExit g).inits, (Startup.ledExit g).arrs,
      (Startup.ledExit g).issues, 1, 3⟩
  | _ => Startup.ledExit g

/-- **The number of events of the phase before a position**: the proxy fence, then a load and
a store per element, in the order of the elements. -/
@[expose]
def done (g : Nat) : Pos → Nat
  | .fence => 0
  | .ld j u => 1 + 2 * elemIx j.val u
  | .st j u => 2 + 2 * elemIx j.val u
  | .bar j => 1 + 4 * pairs g + j.val

/-- **The link of a store to the load before it**: the event before a store position is the
load of the same element, of the four bytes at the element's swizzled address, and the
register that the store writes holds the narrowed value of what the load returned (`ldVal`:
the value of the four bytes; `Rules.narrowE`: the outcome of `cvt.rn.bf16.f32`). -/
@[expose]
def Link (P : Params) (X : Execution) (g k : Nat) : Pos → D → Prop
  | .st j u, d => ∃ bs v y, 0 < k ∧
      X.get (g, k - 1) = some ⟨(Pos.ld j u).site.pc,
        .rd { loc := ⟨.shared, cta g, rdAddr P (slotOf g (elemIx j.val u))⟩, size := 4 } bs⟩ ∧
      ldVal .same 32 bs = .ok v ∧ Rules.narrowE [v] = .ok y ∧ d.x (nrReg j.val) = y
  | _, _ => True

variable (P : Params) (X : Execution) (g : Nat)

/-- **The invariant of the Conversion phase** before the thread's event `k`, for a thread that
entered the phase at its event `k0`. -/
@[expose]
def Inv (k0 k : Nat) (d : D) : Prop :=
  ∃ pos, RefAt P g pos d ∧ Startup.ledOf ((X.tr g).take k) = led g pos ∧
    k = k0 + done g pos ∧ Link P X g k pos d

/-- The thread left the Conversion phase, which it entered at event `k0`, at or before its
event `k`: the exit condition held at event `k0 + len g`. -/
@[expose]
def Left (L : Launch) (k0 k : Nat) : Prop :=
  k0 + len g ≤ k ∧ ∃ s1, Frame.stateAt (code L) X g (k0 + len g) = some (some s1) ∧
    Out P X g (k0 + len g) s1

@[expose]
def phase (P : Params) (L : Launch) (X : Execution) (g : Nat) : Phase (code L) g where
  In k s := In P X g k s
  Inv k0 k s := Inv P X g k0 k s
  Out k0 j s := j = k0 + len g ∧ Out P X g j s

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Conversion

end

end

section

public section

/-! # Tools for the phases that read the state buffer through swizzled generic pointers

Generic lemmas of the Conversion and CarryLoad phases of the reference layer; nothing here
names a position of a phase (the Epilogue's 128 generic stores can use the pointer part as it
is).

* `phase_inv_from`: the induction of `Ref/Lib.lean: phase_inv` for a phase that a thread
  enters at an event `k0` of its trace (the exit of the phase before) instead of at its first
  state.
* `ldNext`, `ldNext0`: the two forms of the machine's successor at a 32-bit data load (with and
  without a data or pointer run behind the load), and their inversions.
* `reg_x`: an opaque register that is live at a state's site holds the file's slot.
* `gld`, `sst`, `ev_gld`, `ev_sst`, `ev_bar0`, `ev_fence`: the event of a generic `ld.b32`
  through a pointer into the own window (a read of four bytes at the pointer's address, never
  undefined behaviour when the address is a multiple of four), of a `st.shared.b16` (a write
  of two bytes, or undefined behaviour when the source value does not convert), of
  `bar.sync 0` and of `fence.proxy.async.shared::cta`.
* `swzN_eq`: the swizzle on numbers as arithmetic: bit 4 flips when bit 7 is set;
  `swzN_lo`, `swzN_hi`, `swzN_mod4`; `swz_W`: the machine's swizzle of a word is `swzN`.
* `movedBy_W`, `movedOff_W`: a pointer moved by a word or a constant, on numbers.
* `cvta_shared`, `word_run`, `const_run`: the three kinds of pointer code of these phases,
  evaluated on the pointer `sptr g a` (the generic pointer to address `a` of the thread's own
  window): `cvta.shared.u64` of the shared base; "move by a word, move by 32768, swizzle"; "move
  by a constant, swizzle". Each gives the run's condition (the thread is alive) and the
  pointer it leaves, `sptr g (swzN …)`. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Conversion
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}
  {t : TState} {e : Event} {o : Option TState} {d' : D}

/-! ### The induction of a phase that starts inside a trace -/

/-- **A phase invariant along a thread's states, from the entry of the phase.** The state
before the thread's event `k0` satisfies `I`; each step from a state with `I` leads to a state
with `I` or with the exit condition `E`. Then `I` holds before every later event until `E` held
at an earlier position. -/
theorem phase_inv_from {K : Kernel} {A : List Assumption} {C : (g : Nat) → PCC.Code K A L g}
    (hC : ∀ g < L.threads, (C g).Sound) (hX : Consistent L K A mem0 X) {k0 : Nat}
    {s0 : (C g).D} (hσ0 : Frame.stateAt C X g k0 = some (some s0))
    (I E : Nat → (C g).D → Prop) (h0 : I k0 s0)
    (hs : ∀ (k : Nat) (e : Event) (s s' : (C g).D) (t : TState) (ins : Instr)
      (o : Option TState), k0 ≤ k → X.get (g, k) = some e →
      Frame.stateAt C X g k = some (some s) →
      I k s → (C g).AtD s t → K.code[(C g).pc s]? = some ins →
      Fires ((C g).pc s) (eventTmpl A L g t ins.op) e o → (∀ pc f, e ≠ ⟨pc, .ub f⟩) →
      (C g).next s e = some (some s') → I (k + 1) s' ∨ E (k + 1) s') :
    ∀ k s, k0 ≤ k → k < (X.tr g).length → Frame.stateAt C X g k = some (some s) →
      I k s ∨ ∃ j, k0 ≤ j ∧ j ≤ k ∧ ∃ s1, Frame.stateAt C X g j = some (some s1) ∧ E j s1 := by
  have key := phase_inv (C := C) hC hX (fun k s => k0 ≤ k → I k s)
    (fun k s => k0 ≤ k ∧ E k s) (by
      intro h
      obtain rfl : k0 = 0 := by omega
      rw [Frame.stateAt_zero] at hσ0
      cases hσ0
      exact h0) (by
      intro k e s s' t ins o he hσ hI hat hc hf hub hn
      by_cases hk : k0 ≤ k
      · rcases hs k e s s' t ins o hk he hσ (hI hk) hat hc hf hub hn with h | h
        · exact .inl fun _ => h
        · exact .inr ⟨by omega, h⟩
      · refine .inl fun hk1 => ?_
        obtain rfl : k0 = k + 1 := by omega
        rw [Frame.stateAt_succ he, hσ] at hσ0
        have : s' = s0 := Option.some.inj (Option.some.inj (hn.symm.trans hσ0))
        rw [this]
        exact h0)
  intro k s hk0 hk hσ
  rcases key k s hk hσ with h | ⟨j, hj, s1, h1, h2, h3⟩
  · exact .inl (h hk0)
  · exact .inr ⟨j, h2, hj, s1, h1, h3⟩

/-! ### The successor at a 32-bit data load -/

/-- **The successor at a 32-bit load that a run follows**: the event is a read whose four
bytes have a value `v` (`ldVal`), the run behind the load continues under its condition
`c v`, and the next state is `f v`; otherwise the thread is dead. -/
@[expose]
def ldNext (e : Event) (c : Value → Prop) (f : Value → D) : Option (Option D) :=
  match e.kind with
  | .rd _ bs =>
    match ldVal .same 32 bs with
    | .ok v => across (c v) (f v)
    | .error _ => none
  | _ => none

/-- The successor at a 32-bit load with no run behind it. -/
@[expose]
def ldNext0 (e : Event) (f : Value → D) : Option (Option D) :=
  match e.kind with
  | .rd _ bs =>
    match ldVal .same 32 bs with
    | .ok v => some (some (f v))
    | .error _ => none
  | _ => none

theorem across_some {D : Type} {c : Prop} {d d' : D} (h : across c d = some (some d')) :
    c ∧ d' = d := by
  by_cases hc : c
  · rw [across_pos hc] at h
    exact ⟨hc, (Option.some.inj (Option.some.inj h)).symm⟩
  · rw [across_neg hc] at h
    cases h

theorem under_some {D : Type} {c : Prop} {o : Option (Option D)} {d' : D}
    (h : under c o = some (some d')) : c ∧ o = some (some d') := by
  by_cases hc : c
  · rw [under_pos hc] at h
    exact ⟨hc, h⟩
  · rw [under_neg hc] at h
    cases h

theorem ldNext_some {c : Value → Prop} {f : Value → D} (h : ldNext e c f = some (some d')) :
    ∃ a bs v, e.kind = .rd a bs ∧ ldVal .same 32 bs = .ok v ∧ c v ∧ d' = f v := by
  unfold ldNext at h
  split at h
  · rename_i a bs hk
    split at h
    · rename_i v hv
      obtain ⟨hc, rfl⟩ := across_some h
      exact ⟨a, bs, v, hk, hv, hc, rfl⟩
    · cases h
  · cases h

theorem ldNext_ok {c : Value → Prop} {f : Value → D} {a : Acc} {bs : List (Option Byte)}
    {v : Value} (hk : e.kind = .rd a bs) (hv : ldVal .same 32 bs = .ok v) (hc : c v) :
    ldNext e c f = some (some (f v)) := by
  obtain ⟨pc, k⟩ := e
  simp only at hk
  subst hk
  simp only [ldNext, hv, across_pos hc]

theorem ldNext0_some {f : Value → D} (h : ldNext0 e f = some (some d')) :
    ∃ a bs v, e.kind = .rd a bs ∧ ldVal .same 32 bs = .ok v ∧ d' = f v := by
  unfold ldNext0 at h
  split at h
  · rename_i a bs hk
    split at h
    · rename_i v hv
      exact ⟨a, bs, v, hk, hv, (Option.some.inj (Option.some.inj h)).symm⟩
    · cases h
  · cases h

theorem ldNext0_ok {f : Value → D} {a : Acc} {bs : List (Option Byte)} {v : Value}
    (hk : e.kind = .rd a bs) (hv : ldVal .same 32 bs = .ok v) :
    ldNext0 e f = some (some (f v)) := by
  obtain ⟨pc, k⟩ := e
  simp only at hk
  subst hk
  simp only [ldNext0, hv]

/-! ### Registers of a concrete state -/

/-- An opaque register that is live at a state's site holds the file's slot. -/
theorem reg_x {d : D} {t : TState} (hat : (code L g).AtD d t) {r : Nat}
    (hr : r ∈ Ref.live d.site.pc) (hk : isOpaque r = true) : t.regs r = some (d.x r) := by
  have h := liveReg hat hr
  rw [h, valueOf_opaque hk]

/-- A launched thread's block is in the grid. -/
theorem grid_of (hpre : Pre P L mem0) (hg : g < L.threads) : g / L.block < L.grid := by
  have := cta_lt_nclusters hpre hg
  rwa [hpre.nclusters] at this

/-! ### Events -/

/-- The generic load `ld.b32 d, [r]` through the 64-bit pointer register `r`. -/
@[expose]
def gld (r d : Nat) : MemAccess :=
  { kind := .load, space := none, sem := .weak, scope := none, elem := .int .b 32, vec := 1,
    ext := .same, nc := false, noftz := false,
    hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
    addr := { base := .reg r 64, off := 0 }, dsts := [some d], srcs := [], mmio := false }

/-- The store `st.shared.b16 [r], s` through the 32-bit address register `r`. -/
@[expose]
def sst (r s : Nat) : MemAccess :=
  { kind := .store, space := some (.shared .cta), sem := .weak, scope := none,
    elem := .int .b 16, vec := 1, ext := .same, nc := false, noftz := false,
    hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
    addr := { base := .reg r 32, off := 0 }, dsts := [], srcs := [.reg s], mmio := false }

/-- The footprint of a generic `ld.b32` through a generic pointer into the thread's own
shared window, at a multiple of four. -/
theorem accessAcc_gld {r d : Nat} {off : BitVec 64}
    (hr : t.regs r = some (.ptr 64 true (.shared (g / L.block) (g / L.block)) off))
    (hg : g < L.threads) (hc : g / L.block < L.grid) (ho : off.toNat < 2 ^ 32)
    (hal : off.toNat % 4 = 0) (hs : t.sub = 0) :
    accessAcc L g t (gld r d) =
      .ok { loc := ⟨.shared, g / L.block, off.toNat⟩, size := 4 } := by
  have ho' : off.toNat < 4294967296 := ho
  simp [accessAcc, accessLoc, gld, readReg, hr, readSharedAddress, readValue, hg, hc, ho', hal,
    hs, elemAcc, MemAccess.semAcc, MemAccess.strongLocOk, bind, Except.bind, pure, Except.pure,
    DType.width, Loc.at]

/-- **The event of a generic `ld.b32` through a pointer to address `a` of the own window**: a
read of the four bytes at `a`; it is not undefined behaviour. -/
theorem ev_gld (hpre : Pre P L mem0) (hg : g < L.threads) {pc r d a : Nat}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem (gld r d))) e o)
    (hr : t.regs r = some (sptr g a)) (ha : a < 2 ^ 32) (hal : a % 4 = 0) (hs : t.sub = 0) :
    ∃ bs, bs.length = 4 ∧ e = ⟨pc, .rd { loc := ⟨.shared, cta g, a⟩, size := 4 } bs⟩ := by
  have hw : (W a).toNat = a := toNat_W (by omega)
  rw [sptr, ← block_div hpre] at hr
  have hacc := accessAcc_gld (d := d) hr hg (grid_of hpre hg) (by rw [hw]; exact ha)
    (by rw [hw]; exact hal) hs
  rw [hw, block_div hpre] at hacc
  change Fires pc (accessTmpl Assumptions.all L g t (gld r d)) e o at hf
  simp only [accessTmpl, show (gld r d).kind = .load from rfl,
    show (gld r d).nc = false from rfl, hacc, Bool.false_eq_true, ↓reduceIte] at hf
  obtain ⟨bs, hbs, rfl, -⟩ := hf
  exact ⟨bs, hbs, rfl⟩

/-- **The event of a `st.shared.b16` to address `a` of the own window** from a register that
holds `v`: a write of the two bytes of the converted value (`storeValue`), or undefined
behaviour when the value does not convert. -/
theorem ev_sst (hpre : Pre P L mem0) {pc r s a : Nat} {v : Value}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem (sst r s))) e o)
    (hr : t.regs r = some (.bits 32 (W a))) (hv : t.regs s = some v) (ha : a < 2 ^ 32)
    (hal : a % 2 = 0) (hs : t.sub = 0) :
    (∃ v', storeValue 16 v = .ok v' ∧
      e = ⟨pc, .wr { loc := ⟨.shared, cta g, a⟩, size := 2 } v'.toBytes⟩) ∨
    (∃ f, storeValue 16 v = .error f ∧ e = ⟨pc, .ub f⟩) := by
  have hE : eventTmpl Assumptions.all L g t (.mem (sst r s)) =
      storeTmpl L g t .shared 16 r 0 [.reg s] := rfl
  rw [hE] at hf
  have hea := V5.Core.effAddr_b32 (L := L) (g := g) hr ha
  rw [block_div hpre] at hea
  have hacc := V5.Core.elemAcc_ok (loc := ⟨.shared, cta g, a⟩) (n := 2) (count := 1)
    (j := 0) (by decide) (by simpa using hal)
  have hread : readValue L g t 16 (.reg s) = .ok v := by
    simp only [readValue, readReg, hv]
    rfl
  simp only [storeTmpl, hea, hs, bind, Except.bind] at hf
  rw [show elemAcc ⟨.shared, cta g, a⟩ (16 / 8) [Opnd.reg s].length 0 =
    .ok { loc := (⟨.shared, cta g, a⟩ : Loc).at 0, size := 2, elem := 0 } from hacc] at hf
  simp only [show [Opnd.reg s][0]? = some (.reg s) from rfl, hread] at hf
  cases hvalue : storeValue 16 v with
  | error f =>
    rw [hvalue] at hf
    exact .inr ⟨f, rfl, hf.1⟩
  | ok v' =>
    rw [hvalue] at hf
    exact .inl ⟨v', rfl, hf.1⟩

/-- The event of `bar.sync 0`. -/
theorem ev_bar0 {pc : Nat}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.barSync (.imm 0) true)) e o) :
    e = ⟨pc, .bar 0 none .sync⟩ :=
  hf.1

/-- The event of `fence.proxy.async.shared::cta`. -/
theorem ev_fence {pc : Nat}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.fence (.proxy (.async (some (.shared .cta))) none none))) e o) :
    e = ⟨pc, .fenceProxy (.async (some (.shared .cta))) none⟩ :=
  hf.1

/-! ### The swizzle on numbers -/

theorem and16_eq (m : Nat) : m &&& 16 = 16 * (m / 16 % 2) := by
  have h1 : (m &&& 16) / 2 ^ 5 = 0 := by
    rw [Nat.and_div_two_pow]
    simp
  have h2 : (m &&& 16) % 2 ^ 5 = (m % 2 ^ 5) &&& (16 % 2 ^ 5) := Nat.and_mod_two_pow
  have h3 : ∀ b < 32, b &&& 16 = 16 * (b / 16 % 2) := by decide
  have h4 := h3 (m % 32) (Nat.mod_lt _ (by decide))
  norm_num at h1 h2
  omega

theorem xor16_eq (n : Nat) : n ^^^ 16 = if n / 16 % 2 = 1 then n - 16 else n + 16 := by
  have h1 : (n ^^^ 16) / 2 ^ 5 = n / 2 ^ 5 ^^^ 16 / 2 ^ 5 := Nat.xor_div_two_pow
  have h2 : (n ^^^ 16) % 2 ^ 5 = n % 2 ^ 5 ^^^ 16 % 2 ^ 5 := Nat.xor_mod_two_pow
  have h3 : ∀ b < 32, b ^^^ 16 = if b / 16 % 2 = 1 then b - 16 else b + 16 := by decide
  have h4 := h3 (n % 32) (Nat.mod_lt _ (by decide))
  norm_num at h1 h2
  split_ifs at h4 ⊢ <;> omega

/-- **The swizzle as arithmetic**: when bit 7 of the address is set, bit 4 is flipped. -/
theorem swzN_eq (n : Nat) :
    swzN n = if n / 128 % 2 = 1 then (if n / 16 % 2 = 1 then n - 16 else n + 16) else n := by
  unfold swzN
  rw [Nat.shiftRight_eq_div_pow, and16_eq]
  have e : n / 2 ^ 3 / 16 % 2 = n / 128 % 2 := by omega
  rw [e]
  by_cases h : n / 128 % 2 = 1
  · simp only [h, ↓reduceIte, Nat.mul_one]
    exact xor16_eq n
  · have h0 : n / 128 % 2 = 0 := by omega
    simp [h0]

/-- The swizzle stays in the 32-byte row of the address. -/
theorem swzN_row (n : Nat) : swzN n / 32 = n / 32 ∧ swzN n % 16 = n % 16 := by
  rw [swzN_eq]
  split_ifs <;> omega

/-- The swizzle of an address of a 128-byte-aligned region stays in the region. -/
theorem swzN_lo {n b : Nat} (hb : b % 32 = 0) (h : b ≤ n) : b ≤ swzN n := by
  have := swzN_row n
  omega

theorem swzN_hi {n b : Nat} (hb : b % 32 = 0) (hn : n % 4 = 0) (h : n < b) :
    swzN n + 4 ≤ b := by
  have := swzN_row n
  omega

theorem swzN_mod4 {n : Nat} (hn : n % 4 = 0) : swzN n % 4 = 0 := by
  have := swzN_row n
  omega

theorem swzN_lt {n : Nat} (hn : n + 16 < 2 ^ 32) : swzN n < 2 ^ 32 := by
  rw [swzN_eq]
  split_ifs <;> omega

/-- **The machine's swizzle of a word is the swizzle of its number.** -/
theorem swz_W {n : Nat} (h : n < 2 ^ 32) : Rules.swz (W n) = W (swzN n) := by
  have hs : swzN n < 2 ^ 64 := by
    rw [swzN_eq]
    split_ifs <;> omega
  apply BitVec.eq_of_toNat_eq
  rw [toNat_W hs]
  simp only [Rules.swz, swzN, BitVec.toNat_xor, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    toNat_W (show n < 2 ^ 64 by omega), BitVec.toNat_ofNat]

/-! ### Pointer moves on numbers -/

theorem W_ofInt (b : Nat) : W b = BitVec.ofInt 64 (b : Int) := (Rules.ofInt_natCast b).symm

/-- **A pointer at `a` moved by the word `b`** is at `a + b`, when that is in the window. -/
theorem movedBy_W {a b : Nat} (hb : b < 2 ^ 63) (h : a + b < 2 ^ 32) :
    Rules.movedBy (W a) (W b) = W (a + b) ∧ Rules.MoveOkW (W a) (W b) := by
  have h1 := Rules.movedOff_nat (off := W a) (k := b) hb (by
    rw [toNat_W (by omega)]; exact h)
  rw [toNat_W (show a < 2 ^ 64 by omega)] at h1
  rw [W_ofInt b]
  exact h1

/-- **A pointer at `a` moved by the constant `k`** is at `a + k`, when that is in the
window. -/
theorem movedOff_W {a : Nat} (k : Nat) (hk : k < 2 ^ 63) (h : a + k < 2 ^ 32) :
    Rules.movedOff (W a) (k : Int) = W (a + k) ∧ Rules.MoveOk (W a) (k : Int) := by
  have h1 := Rules.movedOff_nat (off := W a) (k := k) hk (by
    rw [toNat_W (by omega)]; exact h)
  rwa [toNat_W (show a < 2 ^ 64 by omega)] at h1

/-! ### The pointer code of the two phases, on `sptr` -/

/-- **`cvta.shared.u64` of the shared base** (a 64-bit word register `r` that holds the
address `a` of the window): for a launched thread the conversion's condition holds and it
writes the pointer `sptr g a`. -/
theorem cvta_shared (hpre : Pre P L mem0) (hg : g < L.threads) {V : Nat → Value} {r a : Nat}
    (hV : V r = .bits 64 (W a)) (ha : a < 2 ^ 32) :
    Rules.cvtaCond L g V r ∧ Rules.cvtaVal L g V r = sptr g a := by
  have ht : (truncBits 64 (W a)).toNat = a := by
    rw [Rules.truncBits_64, toNat_W (by omega)]
  have h := Rules.cvta_eval (L := L) (g := g) hV hg (grid_of hpre hg) (by rw [ht]; exact ha)
  rw [ht, block_div hpre] at h
  exact h

/-- **A pointer run "move by a word, move by 32768, swizzle"** (`hrun`: its lemma of
`Thread/RunPtr.lean`) from the base pointer `sptr g a` and the word `b`: the run's condition
holds and it leaves the pointer to the swizzled address of `a + b + 32768`. -/
theorem word_run {cond : (Nat → Value) → Prop} {facts : (Nat → Value) → List (Nat × Value)}
    {rb rw ro : Nat} {V : Nat → Value}
    (hrun : ∀ {o c : Nat} {off delta : BitVec 64} {n : Nat},
      V rb = .ptr 64 true (.shared o c) off → V rw = .bits n delta →
      Rules.MoveOkW off delta → Rules.MoveOk (Rules.movedBy off delta) 32768 →
      cond V ∧ facts V = [(ro, .ptr 64 true (.shared o c)
        (Rules.swz (Rules.movedOff (Rules.movedBy off delta) 32768)))])
    {a b : Nat} (hb : V rb = sptr g a) (hw : V rw = .bits 64 (W b))
    (hab : a + b + 32768 < 2 ^ 32) :
    cond V ∧ facts V = [(ro, sptr g (swzN (a + b + 32768)))] := by
  obtain ⟨e1, m1⟩ := movedBy_W (a := a) (b := b) (by omega) (by omega)
  obtain ⟨e2, m2⟩ := movedOff_W (a := a + b) 32768 (by norm_num) hab
  have h := hrun hb hw m1 (by rw [e1]; exact m2)
  rw [e1] at h
  have e3 : Rules.movedOff (W (a + b)) 32768 = W (a + b + 32768) := e2
  rw [e3, swz_W hab] at h
  exact h

/-- **A pointer run "move by the constant `k`, swizzle"** from the base pointer `sptr g a`:
the run's condition holds and it leaves the pointer to the swizzled address of `a + k`. -/
theorem const_run {cond : (Nat → Value) → Prop} {facts : (Nat → Value) → List (Nat × Value)}
    {rb ro : Nat} {V : Nat → Value} (k : Nat)
    (hrun : ∀ {o c : Nat} {off : BitVec 64},
      V rb = .ptr 64 true (.shared o c) off → Rules.MoveOk off (k : Int) →
      cond V ∧ facts V = [(ro, .ptr 64 true (.shared o c)
        (Rules.swz (Rules.movedOff off (k : Int))))])
    {a : Nat} (hb : V rb = sptr g a) (hak : a + k < 2 ^ 32) :
    cond V ∧ facts V = [(ro, sptr g (swzN (a + k)))] := by
  obtain ⟨e2, m2⟩ := movedOff_W (a := a) k (by omega) hak
  have h := hrun hb m2
  rw [e2, swz_W hak] at h
  exact h

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Conversion

end
end

section

public section

/-! # The arithmetic of the Conversion phase, in closed form

Each computation of the phase's code, proved once as an equation between the term of the
generated transition functions and the word of a number (`W n`):

* the three words of the lane (`lane_words`), the remainder word of the first loop and its
  16-bit test (`rem_word`, `rem_test`, `rem_zext`);
* the element index of a pair and of its second element (`PairWords`, `pair_words`): the code
  assembles them from the pair index and the lane with shifts, masks and `or`; the equations
  are checked by evaluation for every pair index below 256 and every lane (`elem_words`,
  8192 cases, decided by the kernel);
* the address of a slot of `state_acc` (`wr_word`) and the facts about the swizzled address of
  an FP32 entry (`rdAddr_frame`);
* the loop variables and the two loop tests (`pairIx_step`, `first_test`, `second_test`,
  `second_iff`);
* the base of the carry loads (`carry_word`).

The last part is about the elements themselves: every element of a thread is below 16384
(`slot0_lt`), and an element determines the thread that converts it (`convOwner`,
`slot0_owner`) and its ordinal (`slot_cover`): each of the 16384 elements of a block is
converted by exactly one thread, once. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Conversion
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-! ### Bounds -/

theorem head_eq (g : Nat) : head g = rem4 g + 2 := by
  unfold head rem4
  split_ifs <;> rfl

theorem head_le (g : Nat) : head g ≤ 3 ∧ 2 ≤ head g := by
  unfold head
  split_ifs <;> omega

/-- The pair index of every pair of a thread is below 256. -/
theorem pairIx_lt {u : Nat} (hu : u < pairs g) : pairIx g u < 256 := by
  have := warp_lt g
  unfold pairs head at hu
  unfold pairIx
  split_ifs at hu <;> omega

/-- Both elements of every pair of a thread are below 16384. -/
theorem slot0_lt {u : Nat} (hu : u < pairs g) : slot0 g u + 1 < 16384 := by
  have := pairIx_lt hu
  have := lane_lt g
  unfold slot0
  omega

/-! ### The words of the lane and of the first loop's test -/

theorem lane_words_all : ∀ t < 192,
    or32 (andi (shl (W t) 1) 62) (i32 1) = W (2 * (t % 32) + 1) ∧
    shru (andi (W t) 31) 2 = W (t % 32 / 4) ∧
    andi (shl (W t) 1) 6 = W (2 * (t % 32 % 4)) := by decide +kernel

/-- The three words of the lane (`%r10`, `%r11`, `%r12`, instructions 388 to 393). -/
theorem lane_words (g : Nat) :
    or32 (andi (shl (W (tid g)) 1) 62) (i32 1) = W (2 * lane g + 1) ∧
    shru (andi (W (tid g)) 31) 2 = W (lane g / 4) ∧
    andi (shl (W (tid g)) 1) 6 = W (2 * (lane g % 4)) :=
  lane_words_all (tid g) (tid_lt g)

theorem rem_word_all : ∀ w < 6,
    andi16 (shrui16 (muli16 (andi16 (isub16 (-7) (low16 (W w))) 255) 171) 10) 3 =
      W (if w < 4 then 1 else 0) := by decide +kernel

/-- The pair count modulo 4 (`%rs1`, the 16-bit code of instructions 394 to 399). -/
theorem rem_word (g : Nat) :
    andi16 (shrui16 (muli16 (andi16 (isub16 (-7) (low16 (W (warp g)))) 255) 171) 10) 3 =
      W (rem4 g) :=
  rem_word_all (warp g) (warp_lt g)

theorem rem_all : ∀ r < 2, scmpi16 .eq (W r) 2 = false ∧ zext16 (W r) = W r := by
  decide +kernel

theorem rem4_lt (g : Nat) : rem4 g < 2 := by
  unfold rem4
  split_ifs <;> omega

/-- The first loop is never skipped (`setp.eq.b16 %p27, %rs1, 2`, instruction 400). -/
theorem rem_test (g : Nat) : scmpi16 .eq (W (rem4 g)) 2 = false := (rem_all _ (rem4_lt g)).1

theorem rem_zext (g : Nat) : zext16 (W (rem4 g)) = W (rem4 g) := (rem_all _ (rem4_lt g)).2

/-! ### The element indices of a pair -/

theorem elem_words : ∀ i < 256, ∀ l < 32,
    shl (or32 (andi (shl (W i) 3) 120) (W (2 * (l % 4)))) 7 =
      W (1024 * (i % 16) + 256 * (l % 4)) ∧
    or32 (or32 (andi (W (1024 * (i % 16) + 256 * (l % 4))) 15360) (W (2 * (l % 4))))
        (shl (or32 (andi (shru (W i) 1) 120) (W (l / 4))) 3) =
      W (1024 * (i % 16) + 64 * (i / 16) + 2 * l) ∧
    or32 (or32 (W (2 * l + 1)) (andi (shl (W i) 2) 960))
        (andi (addi (W (1024 * (i % 16) + 256 * (l % 4))) 128) 15360) =
      W (1024 * (i % 16) + 64 * (i / 16) + 2 * l + 1) := by decide +kernel

theorem quad_word {e : Nat} (he : e < 16384) : mulWide .u (W e) 4 = W (4 * e) := by
  rw [Ref.mul_wide_imm (by omega) (by decide) (by decide)]
  show W (e * 4) = W (4 * e)
  rw [Nat.mul_comm]

/-- **The words the code computes for the pair `r`**: the upper part of the element index
(`%r242`), the index of the first element (`%r245`) and of the second (`%r254`), and the two
byte offsets in the FP32 buffer (`mul.wide.u32 …, 4`). -/
structure PairWords (g r : Nat) : Prop where
  hi : shl (or32 (andi (shl (W (pairIx g r)) 3) 120) (W (2 * (lane g % 4)))) 7 = W (hiOf g r)
  s0 : or32 (or32 (andi (W (hiOf g r)) 15360) (W (2 * (lane g % 4))))
      (shl (or32 (andi (shru (W (pairIx g r)) 1) 120) (W (lane g / 4))) 3) = W (slot0 g r)
  s1 : or32 (or32 (W (2 * lane g + 1)) (andi (shl (W (pairIx g r)) 2) 960))
      (andi (addi (W (hiOf g r)) 128) 15360) = W (slot0 g r + 1)
  q0 : mulWide .u (W (slot0 g r)) 4 = W (4 * slot0 g r)
  q1 : mulWide .u (W (slot0 g r + 1)) 4 = W (4 * (slot0 g r + 1))

theorem pair_words {r : Nat} (hr : r < pairs g) : PairWords g r := by
  obtain ⟨h1, h2, h3⟩ := elem_words _ (pairIx_lt hr) _ (lane_lt g)
  have := slot0_lt hr
  exact ⟨h1, h2, h3, quad_word (by omega), quad_word (by omega)⟩

/-- The address of the slot of element `e` (`shl.b32 …, 1` and `add.s32` on `shared_mem`). -/
theorem wr_word (hpre : Pre P L mem0) {e : Nat} (he : e < 16384) :
    add32 (W P.sharedBase) (shl (W e) 1) = W (wrAddr P e) := by
  have hs := shared_lt hpre
  have h1 : shl (W e) 1 = W (e * 2 ^ 1) := Ref.shl_word (k := 1) (by decide) (by omega)
  rw [h1, add32_W (by omega)]
  unfold wrAddr
  congr 1
  omega

/-- The shared base as a 64-bit word (`cvt.u64.u32`). -/
theorem zext_W {a : Nat} (ha : a < 2 ^ 32) : zext (W a) = W a := by
  show truncBits 64 (r32 (W a)) = W a
  rw [r32_W ha, Rules.truncBits_64]

/-! ### The loop variables and tests -/

theorem pairIx_step (g u k : Nat) : pairIx g u + 6 * k = pairIx g (u + k) := by
  unfold pairIx
  omega

/-- The pair index of the next pairs (`add.s32 …, %r1795, 6 k`). -/
theorem pairIx_words {u : Nat} (hu : u < pairs g) :
    addi (W (pairIx g u)) 6 = W (pairIx g (u + 1)) ∧
    addi (W (pairIx g u)) 12 = W (pairIx g (u + 2)) ∧
    addi (W (pairIx g u)) 18 = W (pairIx g (u + 3)) ∧
    addi (W (pairIx g u)) 24 = W (pairIx g (u + 4)) := by
  have h := pairIx_lt hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← pairIx_step g u 1]; exact addi_W (n := 6) (by decide) (by omega)
  · rw [← pairIx_step g u 2]; exact addi_W (n := 12) (by decide) (by omega)
  · rw [← pairIx_step g u 3]; exact addi_W (n := 18) (by decide) (by omega)
  · rw [← pairIx_step g u 4]; exact addi_W (n := 24) (by decide) (by omega)

theorem cnt_word {u : Nat} (hu : u < 3) : addi (W u) 1 = W (u + 1) :=
  addi_W (n := 1) (by decide) (by omega)

theorem first_test_all : ∀ r < 2, ∀ u < 3,
    scmpi .ne .b (xor32 (W (u + 1)) (W r)) 2 = decide (u + 1 ≠ r + 2) := by decide +kernel

/-- **The exit test of the first loop** (`xor.b32` with the remainder word, `setp.ne.b32 …,
2`): the loop continues until its round counter is `head g`. -/
theorem first_test {u : Nat} (hu : u < head g) :
    scmpi .ne .b (xor32 (W (u + 1)) (W (rem4 g))) 2 = decide (u + 1 ≠ head g) := by
  have h := first_test_all _ (rem4_lt g) u (by have := head_le g; omega)
  rw [h, head_eq]

/-- **The exit test of the second loop** (`setp.lt.u32 %p29, %r1795, 232`). -/
theorem second_test {u : Nat} (hu : u < pairs g) :
    scmpi .lt .u (W (pairIx g u)) 232 = decide (pairIx g u < 232) := by
  have := pairIx_lt hu
  rw [Ref.compare_u_word_imm .lt (by omega) (by decide) (by decide)]
  rfl

/-- The second loop continues exactly in its first nine rounds. -/
theorem second_iff {u m : Nat} (hm : m < 10) (hu : u = head g + 4 * m) :
    pairIx g u < 232 ↔ m < 9 := by
  have := warp_lt g
  subst hu
  unfold pairIx head
  split_ifs <;> omega

/-- `setp.gt.u32 %p30, %r1, 127` (instruction 619): the thread is no compute thread. -/
theorem tid_gt127 (g : Nat) : scmpi .gt .u (W (tid g)) 127 = decide (127 < tid g) := by
  have := tid_lt g
  rw [Ref.compare_u_word_imm .gt (by omega) (by decide) (by decide)]
  rfl

/-! ### The base of the carry loads -/

theorem carry_word_all : ∀ t < 192,
    or32 (or32 (andi (shl (W t) 4) 48) (W (t % 32 / 4))) (shl (W (t / 32)) 8) =
      W (256 * (t / 32) + 16 * (t % 32 % 4) + t % 32 / 4) := by decide +kernel

/-- The index `%r358` of a compute thread's block of carries (instructions 622 to 626). -/
theorem carry_word (g : Nat) :
    or32 (or32 (andi (shl (W (tid g)) 4) 48) (W (lane g / 4))) (shl (W (warp g)) 8) =
      W (256 * warp g + 16 * (lane g % 4) + lane g / 4) :=
  carry_word_all (tid g) (tid_lt g)

theorem carry_quad (g : Nat) :
    mulWide .u (W (256 * warp g + 16 * (lane g % 4) + lane g / 4)) 4 =
      W (1024 * warp g + 64 * (lane g % 4) + 4 * (lane g / 4)) := by
  have := warp_lt g
  have := lane_lt g
  rw [quad_word (by omega)]
  congr 1
  omega

/-! ### Addresses -/

/-- The address the pointer code leaves is the swizzled address of the element. -/
theorem rd_norm (P : Params) (e : Nat) : swzN (P.sharedBase + 4 * e + 32768) = rdAddr P e := by
  unfold rdAddr
  congr 1
  omega

/-- **The read of an element is four bytes of the FP32 buffer** (offsets 32768 to 98304 of
the window), at a multiple of four. -/
theorem rdAddr_frame (hpre : Pre P L mem0) {e : Nat} (he : e < 16384) :
    P.sharedBase + 32768 ≤ rdAddr P e ∧ rdAddr P e + 4 ≤ P.sharedBase + 98304 ∧
      rdAddr P e % 4 = 0 ∧ rdAddr P e < 2 ^ 32 := by
  have hs := shared_lt hpre
  have ha := hpre.sharedAlignment
  have h1 : P.sharedBase + 32768 ≤ rdAddr P e := swzN_lo (by omega) (by omega)
  have h2 : rdAddr P e + 4 ≤ P.sharedBase + 98304 := swzN_hi (by omega) (by omega) (by omega)
  have h3 : rdAddr P e % 4 = 0 := swzN_mod4 (by omega)
  exact ⟨h1, h2, h3, by omega⟩

/-- **The write of an element is two bytes of `state_acc`** (the first 32768 bytes of the
window), at an even address. -/
theorem wrAddr_frame (hpre : Pre P L mem0) {e : Nat} (he : e < 16384) :
    P.sharedBase ≤ wrAddr P e ∧ wrAddr P e + 2 ≤ P.sharedBase + 32768 ∧
      wrAddr P e % 2 = 0 ∧ wrAddr P e < 2 ^ 32 := by
  have hs := shared_lt hpre
  have ha := hpre.sharedAlignment
  unfold wrAddr
  omega

/-! ### Which thread converts which element -/

/-- **The thread (its index in the block) that converts element `e`**: the pair index is
`16 (e / 64 % 16) + e / 1024`, its remainder modulo 6 the warp, and the lane is
`e % 64 / 2`. -/
@[expose]
def convOwner (e : Nat) : Nat := 32 * ((16 * (e / 64 % 16) + e / 1024) % 6) + e % 64 / 2

/-- The ordinal, among the elements of its thread, of element `e`. -/
@[expose]
def convOrd (e : Nat) : Nat := 2 * ((16 * (e / 64 % 16) + e / 1024) / 6) + e % 2

/-- An element of a thread determines the thread and the element's ordinal. -/
theorem slotOf_owner {i : Nat} (hi : i < 2 * pairs g) :
    slotOf g i < 16384 ∧ convOwner (slotOf g i) = tid g ∧ convOrd (slotOf g i) = i := by
  have hp := pairIx_lt (g := g) (u := i / 2) (by omega)
  have hl := lane_lt g
  have ht := tid_eq g
  have hw := warp_lt g
  have hq' : pairIx g (i / 2) = warp g + 6 * (i / 2) := rfl
  generalize pairIx g (i / 2) = q at hp hq'
  have e0 : slotOf g i = 1024 * (q % 16) + 64 * (q / 16) + 2 * lane g + i % 2 := by
    unfold slotOf slot0 pairIx
    rw [← hq']
  have e1 : (1024 * (q % 16) + 64 * (q / 16) + 2 * lane g + i % 2) / 1024 = q % 16 := by omega
  have e2 : (1024 * (q % 16) + 64 * (q / 16) + 2 * lane g + i % 2) / 64 % 16 = q / 16 := by
    omega
  have e3 : (1024 * (q % 16) + 64 * (q / 16) + 2 * lane g + i % 2) % 64 / 2 = lane g := by
    omega
  have e4 : (1024 * (q % 16) + 64 * (q / 16) + 2 * lane g + i % 2) % 2 = i % 2 := by omega
  have e5 : 16 * (q / 16) + q % 16 = q := by omega
  rw [e0]
  unfold convOwner convOrd
  rw [e1, e2, e3, e4, e5]
  omega

/-- **Every element of a block is converted**: element `e` is element `convOrd e` of the
thread with index `convOwner e`. -/
theorem slot_cover {e : Nat} (he : e < 16384) (hg : tid g = convOwner e) :
    convOrd e < 2 * pairs g ∧ slotOf g (convOrd e) = e := by
  have hl := lane_lt g
  have ht := tid_eq g
  have hw := warp_lt g
  unfold convOwner at hg
  unfold convOrd
  obtain ⟨q, hq⟩ : ∃ q, q = 16 * (e / 64 % 16) + e / 1024 := ⟨_, rfl⟩
  rw [← hq] at hg ⊢
  have hq2 : q < 256 := by omega
  have hwq : warp g = q % 6 := by omega
  have hlq : lane g = e % 64 / 2 := by omega
  have e1 : (2 * (q / 6) + e % 2) / 2 = q / 6 := by omega
  have e2 : (2 * (q / 6) + e % 2) % 2 = e % 2 := by omega
  have e3 : pairIx g (q / 6) = q := by unfold pairIx; omega
  constructor
  · unfold pairs head
    split_ifs <;> omega
  · have e4 : q % 16 = e / 1024 := by omega
    have e5 : q / 16 = e / 64 % 16 := by omega
    simp only [slotOf, slot0, e1, e2, e3, e4, e5, hlq]
    omega

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Conversion

end
end

section

public section

/-! # The events of the Conversion phase, in closed form

`Ev P g pos d e`: what the event `e` fired at a state `d` of position `pos` is.

* `fence` (`fence.proxy.async.shared::cta`): the proxy fence;
* `ld j u` (the generic `ld.b32 %r, [%rd]`): a read of the four bytes at the swizzled address
  of the element (`rdAddr`), in the FP32 buffer of the thread's own block;
* `st j u` (`st.shared.b16 [%r], %rs`): a write of the two bytes of the element's slot of
  `state_acc` (`wrAddr`), whose bytes are `storeValue 16` of the narrowed value; or, when that
  value does not convert to 16 bits, undefined behaviour;
* `bar j` (`bar.sync 0`): the barrier arrival.

`ev_at`: the event fired at a state of the invariant is the position's. Three of the four
kinds are exact: at a fence, a load and a barrier the event is never undefined behaviour (the
load's address is a multiple of four inside the block's window: `rdAddr_frame`). At a store
the event is undefined behaviour exactly when `storeValue 16` of the stored register faults,
which is a condition on the data (the register holds the outcome of `cvt.rn.bf16.f32`): the
value layer excludes it.

The element at a position is `slotOf g (elemIx j u)`; `elem_lt` bounds it by 16384 and
`slotOf_elem` relates it to the form the invariant uses (`slot0 g (u + q)` and that plus
one). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Conversion
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}
  {t : TState} {ins : Instr} {e : Event} {o : Option TState}

/-! ### The element of a position -/

/-- The round condition of load or store `j`: a round of the first loop (`j < 2`) or of the
second. -/
@[expose]
def Round (g j u : Nat) : Prop :=
  if j < 2 then u < head g else ∃ m, m < 10 ∧ u = head g + 4 * m

/-- The opaque slot of the swizzled pointer of load `j` (`%rd53`, `%rd59`, `%rd67`, …). -/
@[expose]
def ptrReg (j : Nat) : Nat :=
  [2299, 2305, 2313, 2319, 2325, 2331, 2337, 2343, 2349, 2355].getD j 0

/-- The register of the address of store `j` (`%r248`, `%r256`, `%r279`, …). -/
@[expose]
def adrReg (j : Nat) : Nat := [554, 562, 585, 593, 607, 615, 629, 637, 651, 659].getD j 0

/-- The element at load or store `j` of a round, in the form of the invariant. -/
theorem slotOf_elem (g j u : Nat) : slotOf g (elemIx j u) = slot0 g (u + qOf j) + j % 2 := by
  unfold slotOf elemIx
  have e1 : (2 * (u + qOf j) + j % 2) / 2 = u + qOf j := by omega
  have e2 : (2 * (u + qOf j) + j % 2) % 2 = j % 2 := by omega
  rw [e1, e2]

theorem ld_round {j : Fin 10} {u : Nat} {d : D} (h : AtPos P g (.ld j u) d) :
    Round g j.val u := by
  fin_cases j <;> exact h.2.1.1

theorem st_round {j : Fin 10} {u : Nat} {d : D} (h : AtPos P g (.st j u) d) :
    Round g j.val u := by
  fin_cases j <;> exact h.2.1.1

/-- The pair of a position is one of the thread's pairs. -/
theorem round_lt {j u : Nat} (hj : j < 10) (h : Round g j u) : u + qOf j < pairs g := by
  have hhd := head_le g
  unfold Round at h
  unfold pairs
  have hq : qOf j ≤ 3 ∧ (j < 2 → qOf j = 0) := by
    interval_cases j <;> simp [qOf]
  split_ifs at h with h2
  · omega
  · obtain ⟨m, hm, rfl⟩ := h
    omega

/-- **The element of a position is below 16384.** -/
theorem elem_lt {j u : Nat} (hj : j < 10) (h : Round g j u) :
    slotOf g (elemIx j u) < 16384 := by
  rw [slotOf_elem]
  have := slot0_lt (round_lt hj h)
  omega

/-- The ordinal of the element of a position is one of the thread's. -/
theorem elemIx_lt {j u : Nat} (hj : j < 10) (h : Round g j u) : elemIx j u < 2 * pairs g := by
  have := round_lt hj h
  unfold elemIx
  omega

/-- The pointer of a load position: the swizzled address of the position's element. -/
theorem ld_ptr {j : Fin 10} {u : Nat} {d : D} (h : AtPos P g (.ld j u) d) :
    d.x (ptrReg j.val) = sptr g (rdAddr P (slotOf g (elemIx j.val u))) := by
  rw [slotOf_elem]
  fin_cases j <;>
    (simp only [AtPos, finVal] at h
     repeat (obtain ⟨-, h⟩ := h)
     exact h)

/-- The address register of a store position: the slot of the position's element. -/
theorem st_adr {j : Fin 10} {u : Nat} {d : D} (h : AtPos P g (.st j u) d) :
    d.w (adrReg j.val) = W (wrAddr P (slotOf g (elemIx j.val u))) := by
  rw [slotOf_elem]
  fin_cases j <;>
    (simp only [AtPos, finVal] at h
     repeat (obtain ⟨-, h⟩ := h)
     exact h)

/-! ### The events -/

/-- **The event of a position**, in closed form. -/
@[expose]
def Ev (P : Params) (g : Nat) : Pos → D → Event → Prop
  | .fence, _, e => e = ⟨387, .fenceProxy (.async (some (.shared .cta))) none⟩
  | .ld j u, _, e => ∃ bs, bs.length = 4 ∧ e = ⟨(Pos.ld j u).site.pc,
      .rd { loc := ⟨.shared, cta g, rdAddr P (slotOf g (elemIx j.val u))⟩, size := 4 } bs⟩
  | .st j u, d, e =>
    (∃ v', storeValue 16 (d.x (nrReg j.val)) = .ok v' ∧ e = ⟨(Pos.st j u).site.pc,
      .wr { loc := ⟨.shared, cta g, wrAddr P (slotOf g (elemIx j.val u))⟩, size := 2 }
        v'.toBytes⟩) ∨
    (∃ f, storeValue 16 (d.x (nrReg j.val)) = .error f ∧ e = ⟨(Pos.st j u).site.pc, .ub f⟩)
  | .bar j, _, e => e = ⟨(Pos.bar j).site.pc, .bar 0 none .sync⟩

/-- `ld_ev r d`: the event of the load through the pointer slot `r` into the slot `d`. -/
syntax "ld_ev " num num : tactic
set_option hygiene false in
macro_rules
  | `(tactic| ld_ev $r $d) => `(tactic| (
      obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
      have r1 := (reg_x hat (r := $r) (by lit_mem) rfl).trans (congrArg some hx)
      exact ev_gld hpre hg (d := $d) hf r1 f4 f3 hat.2.1))

/-- `st_ev r s`: the event of the store through the address register `r` of the slot `s`. -/
syntax "st_ev " num num : tactic
set_option hygiene false in
macro_rules
  | `(tactic| st_ev $r $s) => `(tactic| (
      obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
      have r1 := (reg_w hat (r := $r) (by lit_mem) (n := 32) rfl).trans
        (congrArg (fun z => some (Value.bits 32 z)) ha)
      have r2 := reg_x hat (r := $s) (by lit_mem) rfl
      exact ev_sst hpre hf r1 r2 f4 f3 hat.2.1))

set_option maxRecDepth 8000 in
/-- **The event of a state of the invariant is the position's.** -/
theorem ev_at (hpre : Pre P L mem0) (hg : g < L.threads) (pos : Pos)
    (h : RefAt P g pos ⟨pos.site, w, p, x⟩) (hat : (code L g).AtD ⟨pos.site, w, p, x⟩ t)
    (hc : kernel.code[pos.site.pc]? = some ins)
    (hf : Fires pos.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P g pos ⟨pos.site, w, p, x⟩ e := by
  cases pos with
  | fence =>
    obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
    exact ev_fence hf
  | ld j u =>
    have hx := ld_ptr h.pos
    obtain ⟨f1, f2, f3, f4⟩ := rdAddr_frame hpre (elem_lt j.isLt (ld_round h.pos))
    fin_cases j
    · ld_ev 2299 539
    · ld_ev 2305 540
    · ld_ev 2313 564
    · ld_ev 2319 565
    · ld_ev 2325 566
    · ld_ev 2331 567
    · ld_ev 2337 568
    · ld_ev 2343 569
    · ld_ev 2349 570
    · ld_ev 2355 571
  | st j u =>
    have ha := st_adr h.pos
    obtain ⟨f1, f2, f3, f4⟩ := wrAddr_frame hpre (elem_lt j.isLt (st_round h.pos))
    fin_cases j
    · st_ev 554 96
    · st_ev 562 97
    · st_ev 585 98
    · st_ev 593 99
    · st_ev 607 100
    · st_ev 615 101
    · st_ev 629 102
    · st_ev 637 103
    · st_ev 651 104
    · st_ev 659 105
  | bar j =>
    fin_cases j
    · obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
      exact ev_bar0 hf
    · obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
      exact ev_bar0 hf

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Conversion

end

public section

/-! # The reference invariant of the Conversion phase is kept: one lemma per site

For each of the 23 sites of the phase: from the invariant at the site (`RefAt`), the state
that the generated transition function gives is at a position of the phase with its invariant,
its ledger is the ledger of the site plus what the site's event counts, and it has one more
event of the phase behind it (`Succ`); for the second `bar.sync 0` the successor satisfies the
exit condition (`st_bar_1`).

* A **load** (`st_ld_j`): the transition takes the loaded value `v`; its successor is the store
  of the same element, whose address `shared_mem + 2 e` is computed here, and the register the
  store writes holds the narrowed value of `v` (the second part of the statement, which the
  invariant's `Link` records).
* A **store** (`st_st_j`): the successor is the next load. The local code computes the next
  element index (`pair_words`), and the pointer code moves the loop's base pointer by four
  times the index and by 32768 and swizzles it. The pointer code continues only under its
  condition; the lemmas `tail_<pc>_at` evaluate it on the base pointer `sptr g S`
  (`Lib.lean: word_run`, `cvta_shared`), so the statement is "the transition's outcome **is** a
  state": no pointer leaves the window, the thread is not dead.
* The two back edges: `st_st_1` (first loop: the exit test compares the round counter with
  `head g`) and `st_st_9` (second loop: the test `pair index < 232` holds in the first nine
  rounds); the first loop exits into the second, the second to the first `bar.sync 0`.
* `st_bar_1`: the local code after the second `bar.sync 0` builds the base pointer of the
  carry loads (`cvta.shared.u64`, one move by a word), clears the 128 carry registers (a run
  of 127 register moves, `r633_ok`) and, in a compute thread, computes the address of the
  first carry load. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Conversion
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value} {site : Site}

/-! ### Successors and the carried registers -/

/-- The ledger of an event that the ledger does not count. -/
abbrev led0 : Startup.Led := ⟨0, 0, 0, 0, 0, 0⟩

/-- The ledger of a `bar.sync 0`. -/
abbrev ledBar : Startup.Led := ⟨1, 0, 0, 0, 0, 0⟩

/-- **A successor inside the phase** of a position that is no load: the state `d'` is at a
position with its invariant, that position's ledger is the ledger of `pos` plus `δ`, it has
one more event before it, and it is no store (only a load leads to a store). -/
@[expose]
def Succ (P : Params) (g : Nat) (pos : Pos) (δ : Startup.Led) (d' : D) : Prop :=
  ∃ pos', RefAt P g pos' d' ∧ led g pos' = led g pos + δ ∧ done g pos' = done g pos + 1 ∧
    ∀ j u, pos' ≠ .st j u

/-- The word registers of `Keep` are the same in two files. -/
@[expose]
def SameW (w' w : Nat → BitVec 64) : Prop :=
  w' 307 = w 307 ∧ w' 308 = w 308 ∧ w' 2247 = w 2247 ∧ w' 352 = w 352 ∧ w' 314 = w 314 ∧
    w' 315 = w 315 ∧ w' 2099 = w 2099 ∧ w' 2248 = w 2248 ∧ w' 486 = w 486

/-- The six role flags are the same in two files. -/
@[expose]
def SameP (p' p : Nat → Bool) : Prop :=
  p' 83 = p 83 ∧ p' 84 = p 84 ∧ p' 85 = p 85 ∧ p' 86 = p 86 ∧ p' 87 = p 87 ∧ p' 88 = p 88

/-- The carried registers are kept by a transition that does not write them. -/
theorem Keep.of_frame {d d' : D} (h : Keep P g d) (hw : SameW d'.w d.w) (hp : SameP d'.p d.p) :
    Keep P g d' := by
  obtain ⟨⟨b1, b2, b3⟩, hf, hr, ⟨s1, s2, s3, s4⟩, he⟩ := h
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9⟩ := hw
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hp
  refine ⟨⟨w1.trans b1, w2.trans b2, w3.trans b3⟩, ?_, w4.trans hr,
    ⟨w5.trans s1, w6.trans s2, w7.trans s3, w8.trans s4⟩, w9.trans he⟩
  simp only [Startup.Flags, Startup.flagsOf, p1, p2, p3, p4, p5, p6] at hf ⊢
  exact hf

/-- `keep hk`: the carried registers of the successor, from those of the state (`hk`), when
the transition writes none of them. -/
macro "keep " hk:term : tactic => `(tactic|
  exact Keep.of_frame $hk ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- From the evaluated outcome of a transition to "the outcome is a state with `Q`". -/
theorem ex_of_eq {o : Option (Option D)} {d0 : D} {Q : D → Prop} (h : o = some (some d0))
    (hQ : Q d0) : ∃ d', o = some (some d') ∧ Q d' := ⟨d0, h, hQ⟩

/-! ### The pointer code behind the stores, evaluated -/

/-- `word_tail run tail rb rw`: the proof of a lemma `tail_<pc>_at` (the names `hx`, `hw`,
`hab` are the lemma's hypotheses): the pointer run `run` behind the cut point `tail`, from the
base pointer in slot `rb` and the word register `rw`. -/
syntax "word_tail " ident ident num num : tactic
set_option hygiene false in
macro_rules
  | `(tactic| word_tail $run $tail $rb $rw) => `(tactic| (
      have hV : valueOf ⟨site, w, p, x⟩ $rb = sptr g a := by rw [valueOf_opaque rfl]; exact hx
      have hW : valueOf ⟨site, w, p, x⟩ $rw = .bits 64 (W b) := by
        have hk : kind $rw = .word 64 := rfl
        simp only [valueOf, hk, hw]
      obtain ⟨hc, hf⟩ := word_run (fun h1 h2 h3 h4 => $run h1 h2 h3 h4) hV hW hab
      rw [$tail:ident, across_pos hc, hf]
      rfl))

variable {a b : Nat}

theorem tail_421_at (hx : x 2294 = sptr g a) (hw : w 2292 = W b)
    (hab : a + b + 32768 < 2 ^ 32) :
    tail_421 L g ⟨site, w, p, x⟩ =
      some (some ⟨.load 21, w, p, valueEx x [(2299, sptr g (swzN (a + b + 32768)))]⟩) := by
  word_tail r421_ptr tail_421 2294 2292

theorem tail_438_at (hx : x 2294 = sptr g a) (hw : w 2300 = W b)
    (hab : a + b + 32768 < 2 ^ 32) :
    tail_438 L g ⟨site, w, p, x⟩ =
      some (some ⟨.load 22, w, p, valueEx x [(2305, sptr g (swzN (a + b + 32768)))]⟩) := by
  word_tail r438_ptr tail_438 2294 2300

theorem tail_468_at (hx : x 2308 = sptr g a) (hw : w 2306 = W b)
    (hab : a + b + 32768 < 2 ^ 32) :
    tail_468 L g ⟨site, w, p, x⟩ =
      some (some ⟨.load 23, w, p, valueEx x [(2313, sptr g (swzN (a + b + 32768)))]⟩) := by
  word_tail r468_ptr tail_468 2308 2306

theorem tail_485_at (hx : x 2308 = sptr g a) (hw : w 2314 = W b)
    (hab : a + b + 32768 < 2 ^ 32) :
    tail_485 L g ⟨site, w, p, x⟩ =
      some (some ⟨.load 24, w, p, valueEx x [(2319, sptr g (swzN (a + b + 32768)))]⟩) := by
  word_tail r485_ptr tail_485 2308 2314

theorem tail_508_at (hx : x 2308 = sptr g a) (hw : w 2320 = W b)
    (hab : a + b + 32768 < 2 ^ 32) :
    tail_508 L g ⟨site, w, p, x⟩ =
      some (some ⟨.load 25, w, p, valueEx x [(2325, sptr g (swzN (a + b + 32768)))]⟩) := by
  word_tail r508_ptr tail_508 2308 2320

theorem tail_525_at (hx : x 2308 = sptr g a) (hw : w 2326 = W b)
    (hab : a + b + 32768 < 2 ^ 32) :
    tail_525 L g ⟨site, w, p, x⟩ =
      some (some ⟨.load 26, w, p, valueEx x [(2331, sptr g (swzN (a + b + 32768)))]⟩) := by
  word_tail r525_ptr tail_525 2308 2326

theorem tail_548_at (hx : x 2308 = sptr g a) (hw : w 2332 = W b)
    (hab : a + b + 32768 < 2 ^ 32) :
    tail_548 L g ⟨site, w, p, x⟩ =
      some (some ⟨.load 27, w, p, valueEx x [(2337, sptr g (swzN (a + b + 32768)))]⟩) := by
  word_tail r548_ptr tail_548 2308 2332

theorem tail_565_at (hx : x 2308 = sptr g a) (hw : w 2338 = W b)
    (hab : a + b + 32768 < 2 ^ 32) :
    tail_565 L g ⟨site, w, p, x⟩ =
      some (some ⟨.load 28, w, p, valueEx x [(2343, sptr g (swzN (a + b + 32768)))]⟩) := by
  word_tail r565_ptr tail_565 2308 2338

theorem tail_588_at (hx : x 2308 = sptr g a) (hw : w 2344 = W b)
    (hab : a + b + 32768 < 2 ^ 32) :
    tail_588 L g ⟨site, w, p, x⟩ =
      some (some ⟨.load 29, w, p, valueEx x [(2349, sptr g (swzN (a + b + 32768)))]⟩) := by
  word_tail r588_ptr tail_588 2308 2344

theorem tail_605_at (hx : x 2308 = sptr g a) (hw : w 2350 = W b)
    (hab : a + b + 32768 < 2 ^ 32) :
    tail_605 L g ⟨site, w, p, x⟩ =
      some (some ⟨.load 30, w, p, valueEx x [(2355, sptr g (swzN (a + b + 32768)))]⟩) := by
  word_tail r605_ptr tail_605 2308 2350

/-- The head of the first loop: `cvta.shared.u64` of the shared base (in the word register
`%rd47`), then the pointer run of the first load. -/
theorem tail_420_at (hpre : Pre P L mem0) (hg : g < L.threads) (hs : w 2293 = W a)
    (hw : w 2292 = W b) (hab : a + b + 32768 < 2 ^ 32) :
    tail_420 L g ⟨site, w, p, x⟩ =
      some (some ⟨.load 21, w, p,
        valueEx (valueEx x [(2294, sptr g a)]) [(2299, sptr g (swzN (a + b + 32768)))]⟩) := by
  have hV : valueOf ⟨site, w, p, x⟩ 2293 = .bits 64 (W a) := by
    have hk : kind 2293 = .word 64 := rfl
    simp only [valueOf, hk, hs]
  obtain ⟨hc, hv⟩ := cvta_shared hpre hg hV (by omega)
  rw [tail_420, under_pos hc, hv]
  exact tail_421_at rfl hw hab

/-- The head of the second loop (`%rd61`, `%rd62`). -/
theorem tail_467_at (hpre : Pre P L mem0) (hg : g < L.threads) (hs : w 2307 = W a)
    (hw : w 2306 = W b) (hab : a + b + 32768 < 2 ^ 32) :
    tail_467 L g ⟨site, w, p, x⟩ =
      some (some ⟨.load 23, w, p,
        valueEx (valueEx x [(2308, sptr g a)]) [(2313, sptr g (swzN (a + b + 32768)))]⟩) := by
  have hV : valueOf ⟨site, w, p, x⟩ 2307 = .bits 64 (W a) := by
    have hk : kind 2307 = .word 64 := rfl
    simp only [valueOf, hk, hs]
  obtain ⟨hc, hv⟩ := cvta_shared hpre hg hV (by omega)
  rw [tail_467, under_pos hc, hv]
  exact tail_468_at rfl hw hab

/-! ### The entry -/

/-- The state at the entry of the phase is at the position `fence`. -/
theorem st_fence (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g .fence ⟨.fenceProxy 0, w, p, x⟩) :
    ∃ d', after_fenceProxy_0 L g ⟨.fenceProxy 0, w, p, x⟩ = some (some d') ∧
      Succ P g .fence led0 d' := by
  obtain ⟨-, hk, -⟩ := h
  have hs := shared_lt hpre
  have h307 : w 307 = W (tid g) := hk.base.tid
  have h308 : w 308 = W (warp g) := hk.base.warp
  obtain ⟨l1, l2, l3⟩ := lane_words g
  have hhd := head_le g
  have hp0 : 0 < pairs g := by unfold pairs; omega
  have e0 : pairIx g 0 = warp g := by simp [pairIx]
  obtain ⟨q1, q2, q3, q4, q5⟩ := pair_words hp0
  rw [e0] at q1 q2
  have eS := sharedWord hpre
  have eZ := zext_W (a := P.sharedBase) (by omega)
  simp only [after_fenceProxy_0, h307, h308, l1, l2, l3, rem_word g, rem_test g, rem_zext g,
    Bool.false_eq_true, ↓reduceIte, q1, q2, q4, eS, eZ]
  refine ex_of_eq (tail_420_at (a := ?_) (b := ?_) hpre hg ?_ ?_ ?_) ?_
  rotate_left 2
  · rfl
  · rfl
  · have := slot0_lt hp0
    omega
  refine ⟨.ld 0 0, ⟨rfl, ?_, ?_⟩, rfl, ?_, nofun⟩
  · keep hk
  · simp only [AtPos, finVal, LaneW, First]
    refine ⟨⟨rfl, rfl, rfl⟩, ⟨by omega, (show i32 0 = W 0 by decide), rfl, ?_⟩, rfl, rfl, rfl,
      rfl, congrArg (sptr g) (rd_norm P _)⟩
    show W (warp g) = W (pairIx g 0)
    rw [e0]
  · simp only [done, elemIx, qOf, finVal, getLit]

/-! ### The loads -/

/-- `ld_fin`: the equation between the numbers of events before two positions. -/
syntax "ld_fin" : tactic
macro_rules
  | `(tactic| ld_fin) => `(tactic| (first
      | rfl
      | (simp only [done, elemIx, qOf, finVal, getLit]; omega)))

theorem st_ld_0 (hpre : Pre P L mem0) {u : Nat} (v : Value)
    (h : RefAt P g (.ld 0 u) ⟨.load 21, w, p, x⟩) :
    RefAt P g (.st 0 u) (after_load_21 L g ⟨.load 21, w, p, x⟩ v) ∧
      (after_load_21 L g ⟨.load 21, w, p, x⟩ v).x 96 =
        okVal (.bits 32 0) (Rules.narrowE [v]) := by
  obtain ⟨-, hk, h⟩ := h
  simp only [AtPos, finVal, LaneW, First] at h
  obtain ⟨hl, hf, h548, h551, h552, h2294, h2299⟩ := h
  have hhd := head_le g
  have hup : u < pairs g := by unfold pairs; omega
  have e1 := wr_word hpre (e := slot0 g u) (by have := slot0_lt hup; omega)
  refine ⟨⟨rfl, ?_, ?_⟩, rfl⟩
  · keep hk
  · simp only [AtPos, finVal, LaneW, First]
    refine ⟨hl, hf, h548, h552, h2294, ?_⟩
    show add32 (w 552) (shl (w 551) 1) = _
    rw [h552, h551]
    exact e1

theorem st_ld_1 (hpre : Pre P L mem0) {u : Nat} (v : Value)
    (h : RefAt P g (.ld 1 u) ⟨.load 22, w, p, x⟩) :
    RefAt P g (.st 1 u) (after_load_22 L g ⟨.load 22, w, p, x⟩ v) ∧
      (after_load_22 L g ⟨.load 22, w, p, x⟩ v).x 97 =
        okVal (.bits 32 0) (Rules.narrowE [v]) := by
  obtain ⟨-, hk, h⟩ := h
  simp only [AtPos, finVal, LaneW, First] at h
  obtain ⟨hl, hf, h560, h552, h2305⟩ := h
  have hhd := head_le g
  have hup : u < pairs g := by unfold pairs; omega
  have e1 := wr_word hpre (e := slot0 g u + 1) (slot0_lt hup)
  refine ⟨⟨rfl, ?_, ?_⟩, rfl⟩
  · keep hk
  · simp only [AtPos, finVal, LaneW, First]
    refine ⟨hl, hf, ?_⟩
    show add32 (w 552) (shl (w 560) 1) = _
    rw [h552, h560]
    exact e1

/-- A round of the second loop has its pairs among the thread's. -/
theorem second_lt {u : Nat} {d : D} (h : Second g u d) : u + 3 < pairs g := by
  obtain ⟨⟨m, hm, rfl⟩, -⟩ := h
  unfold pairs
  omega

theorem st_ld_2 (hpre : Pre P L mem0) {u : Nat} (v : Value)
    (h : RefAt P g (.ld 2 u) ⟨.load 23, w, p, x⟩) :
    RefAt P g (.st 2 u) (after_load_23 L g ⟨.load 23, w, p, x⟩ v) ∧
      (after_load_23 L g ⟨.load 23, w, p, x⟩ v).x 98 =
        okVal (.bits 32 0) (Rules.narrowE [v]) := by
  obtain ⟨-, hk, h⟩ := h
  simp only [AtPos, finVal, LaneW] at h
  obtain ⟨hl, hf, h579, h582, h583, h2308, h2313⟩ := h
  have hup := second_lt hf
  have e1 := wr_word hpre (e := slot0 g u)
    (by have := slot0_lt (g := g) (u := u) (by omega); omega)
  refine ⟨⟨rfl, ?_, ?_⟩, rfl⟩
  · keep hk
  · simp only [AtPos, finVal, LaneW]
    refine ⟨hl, hf, h579, h583, h2308, ?_⟩
    show add32 (w 583) (shl (w 582) 1) = _
    rw [h583, h582]
    exact e1

theorem st_ld_3 (hpre : Pre P L mem0) {u : Nat} (v : Value)
    (h : RefAt P g (.ld 3 u) ⟨.load 24, w, p, x⟩) :
    RefAt P g (.st 3 u) (after_load_24 L g ⟨.load 24, w, p, x⟩ v) ∧
      (after_load_24 L g ⟨.load 24, w, p, x⟩ v).x 99 =
        okVal (.bits 32 0) (Rules.narrowE [v]) := by
  obtain ⟨-, hk, h⟩ := h
  simp only [AtPos, finVal, LaneW] at h
  obtain ⟨hl, hf, h591, h583, h2308, h2319⟩ := h
  have hup := second_lt hf
  have e1 := wr_word hpre (e := slot0 g u + 1) (slot0_lt (by omega))
  refine ⟨⟨rfl, ?_, ?_⟩, rfl⟩
  · keep hk
  · simp only [AtPos, finVal, LaneW]
    refine ⟨hl, hf, h583, h2308, ?_⟩
    show add32 (w 583) (shl (w 591) 1) = _
    rw [h583, h591]
    exact e1

theorem st_ld_4 (hpre : Pre P L mem0) {u : Nat} (v : Value)
    (h : RefAt P g (.ld 4 u) ⟨.load 25, w, p, x⟩) :
    RefAt P g (.st 4 u) (after_load_25 L g ⟨.load 25, w, p, x⟩ v) ∧
      (after_load_25 L g ⟨.load 25, w, p, x⟩ v).x 100 =
        okVal (.bits 32 0) (Rules.narrowE [v]) := by
  obtain ⟨-, hk, h⟩ := h
  simp only [AtPos, finVal, LaneW] at h
  obtain ⟨hl, hf, h594, h602, h605, h583, h2308, h2325⟩ := h
  have hup := second_lt hf
  have e1 := wr_word hpre (e := slot0 g (u + 1))
    (by have := slot0_lt (g := g) (u := u + 1) (by omega); omega)
  refine ⟨⟨rfl, ?_, ?_⟩, rfl⟩
  · keep hk
  · simp only [AtPos, finVal, LaneW]
    refine ⟨hl, hf, h594, h602, h583, h2308, ?_⟩
    show add32 (w 583) (shl (w 605) 1) = _
    rw [h583, h605]
    exact e1

theorem st_ld_5 (hpre : Pre P L mem0) {u : Nat} (v : Value)
    (h : RefAt P g (.ld 5 u) ⟨.load 26, w, p, x⟩) :
    RefAt P g (.st 5 u) (after_load_26 L g ⟨.load 26, w, p, x⟩ v) ∧
      (after_load_26 L g ⟨.load 26, w, p, x⟩ v).x 101 =
        okVal (.bits 32 0) (Rules.narrowE [v]) := by
  obtain ⟨-, hk, h⟩ := h
  simp only [AtPos, finVal, LaneW] at h
  obtain ⟨hl, hf, h613, h583, h2308, h2331⟩ := h
  have hup := second_lt hf
  have e1 := wr_word hpre (e := slot0 g (u + 1) + 1) (slot0_lt (by omega))
  refine ⟨⟨rfl, ?_, ?_⟩, rfl⟩
  · keep hk
  · simp only [AtPos, finVal, LaneW]
    refine ⟨hl, hf, h583, h2308, ?_⟩
    show add32 (w 583) (shl (w 613) 1) = _
    rw [h583, h613]
    exact e1

theorem st_ld_6 (hpre : Pre P L mem0) {u : Nat} (v : Value)
    (h : RefAt P g (.ld 6 u) ⟨.load 27, w, p, x⟩) :
    RefAt P g (.st 6 u) (after_load_27 L g ⟨.load 27, w, p, x⟩ v) ∧
      (after_load_27 L g ⟨.load 27, w, p, x⟩ v).x 102 =
        okVal (.bits 32 0) (Rules.narrowE [v]) := by
  obtain ⟨-, hk, h⟩ := h
  simp only [AtPos, finVal, LaneW] at h
  obtain ⟨hl, hf, h616, h624, h627, h583, h2308, h2337⟩ := h
  have hup := second_lt hf
  have e1 := wr_word hpre (e := slot0 g (u + 2))
    (by have := slot0_lt (g := g) (u := u + 2) (by omega); omega)
  refine ⟨⟨rfl, ?_, ?_⟩, rfl⟩
  · keep hk
  · simp only [AtPos, finVal, LaneW]
    refine ⟨hl, hf, h616, h624, h583, h2308, ?_⟩
    show add32 (w 583) (shl (w 627) 1) = _
    rw [h583, h627]
    exact e1

theorem st_ld_7 (hpre : Pre P L mem0) {u : Nat} (v : Value)
    (h : RefAt P g (.ld 7 u) ⟨.load 28, w, p, x⟩) :
    RefAt P g (.st 7 u) (after_load_28 L g ⟨.load 28, w, p, x⟩ v) ∧
      (after_load_28 L g ⟨.load 28, w, p, x⟩ v).x 103 =
        okVal (.bits 32 0) (Rules.narrowE [v]) := by
  obtain ⟨-, hk, h⟩ := h
  simp only [AtPos, finVal, LaneW] at h
  obtain ⟨hl, hf, h635, h583, h2308, h2343⟩ := h
  have hup := second_lt hf
  have e1 := wr_word hpre (e := slot0 g (u + 2) + 1) (slot0_lt (by omega))
  refine ⟨⟨rfl, ?_, ?_⟩, rfl⟩
  · keep hk
  · simp only [AtPos, finVal, LaneW]
    refine ⟨hl, hf, h583, h2308, ?_⟩
    show add32 (w 583) (shl (w 635) 1) = _
    rw [h583, h635]
    exact e1

theorem st_ld_8 (hpre : Pre P L mem0) {u : Nat} (v : Value)
    (h : RefAt P g (.ld 8 u) ⟨.load 29, w, p, x⟩) :
    RefAt P g (.st 8 u) (after_load_29 L g ⟨.load 29, w, p, x⟩ v) ∧
      (after_load_29 L g ⟨.load 29, w, p, x⟩ v).x 104 =
        okVal (.bits 32 0) (Rules.narrowE [v]) := by
  obtain ⟨-, hk, h⟩ := h
  simp only [AtPos, finVal, LaneW] at h
  obtain ⟨hl, hf, h638, h646, h649, h583, h2308, h2349⟩ := h
  have hup := second_lt hf
  have e1 := wr_word hpre (e := slot0 g (u + 3))
    (by have := slot0_lt (g := g) (u := u + 3) (by omega); omega)
  refine ⟨⟨rfl, ?_, ?_⟩, rfl⟩
  · keep hk
  · simp only [AtPos, finVal, LaneW]
    refine ⟨hl, hf, h638, h646, h583, h2308, ?_⟩
    show add32 (w 583) (shl (w 649) 1) = _
    rw [h583, h649]
    exact e1

theorem st_ld_9 (hpre : Pre P L mem0) {u : Nat} (v : Value)
    (h : RefAt P g (.ld 9 u) ⟨.load 30, w, p, x⟩) :
    RefAt P g (.st 9 u) (after_load_30 L g ⟨.load 30, w, p, x⟩ v) ∧
      (after_load_30 L g ⟨.load 30, w, p, x⟩ v).x 105 =
        okVal (.bits 32 0) (Rules.narrowE [v]) := by
  obtain ⟨-, hk, h⟩ := h
  simp only [AtPos, finVal, LaneW] at h
  obtain ⟨hl, hf, h657, h583, h2355⟩ := h
  have hup := second_lt hf
  have e1 := wr_word hpre (e := slot0 g (u + 3) + 1) (slot0_lt (by omega))
  refine ⟨⟨rfl, ?_, ?_⟩, rfl⟩
  · keep hk
  · simp only [AtPos, finVal, LaneW]
    refine ⟨hl, hf, ?_⟩
    show add32 (w 583) (shl (w 657) 1) = _
    rw [h583, h657]
    exact e1

/-! ### The stores of the first loop -/

theorem st_st_0 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.st 0 u) ⟨.store 0, w, p, x⟩) :
    ∃ d', after_store_0 L g ⟨.store 0, w, p, x⟩ = some (some d') ∧
      Succ P g (.st 0 u) led0 d' := by
  obtain ⟨-, hk, h⟩ := h
  have hs := shared_lt hpre
  simp only [AtPos, finVal, LaneW, First] at h
  obtain ⟨⟨h316, h317, h318⟩, ⟨hu, h2100, h319, h2101⟩, h548, h552, h2294, h554⟩ := h
  have hhd := head_le g
  have hup : u < pairs g := by unfold pairs; omega
  obtain ⟨q1, q2, q3, q4, q5⟩ := pair_words hup
  simp only [after_store_0, h2101, h548, h316, q3, q5]
  refine ex_of_eq (tail_438_at (b := ?_) h2294 ?_ ?_) ?_
  rotate_left 1
  · rfl
  · have := slot0_lt hup
    omega
  refine ⟨.ld 1 u, ⟨rfl, ?_, ?_⟩, rfl, by ld_fin, nofun⟩
  · keep hk
  · simp only [AtPos, finVal, LaneW, First]
    exact ⟨⟨h316, h317, h318⟩, ⟨hu, h2100, h319, h2101⟩, rfl, h552,
      congrArg (sptr g) (rd_norm P _)⟩

theorem st_st_1 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.st 1 u) ⟨.store 1, w, p, x⟩) :
    ∃ d', after_store_1 L g ⟨.store 1, w, p, x⟩ = some (some d') ∧
      Succ P g (.st 1 u) led0 d' := by
  obtain ⟨-, hk, h⟩ := h
  have hs := shared_lt hpre
  simp only [AtPos, finVal, LaneW, First] at h
  obtain ⟨⟨h316, h317, h318⟩, ⟨hu, h2100, h319, h2101⟩, h562⟩ := h
  have hhd := head_le g
  have hup : u < pairs g := by unfold pairs; omega
  have hup1 : u + 1 < pairs g := by unfold pairs; omega
  obtain ⟨i1, -, -, -⟩ := pairIx_words hup
  have c1 := cnt_word (u := u) (by omega)
  have t1 := first_test hu
  obtain ⟨q1, q2, q3, q4, q5⟩ := pair_words hup1
  have eS := sharedWord hpre
  have eZ := zext_W (a := P.sharedBase) (by omega)
  have hsl := slot0_lt hup1
  by_cases hne : u + 1 ≠ head g
  · have t1' := t1.trans (decide_eq_true hne)
    simp only [after_store_1, h2101, h2100, h319, h318, h317, i1, c1, t1', ↓reduceIte, q1, q2,
      q4, eS, eZ]
    refine ex_of_eq (tail_420_at (a := ?_) (b := ?_) hpre hg ?_ ?_ ?_) ?_
    rotate_left 2
    · rfl
    · rfl
    · omega
    refine ⟨.ld 0 (u + 1), ⟨rfl, ?_, ?_⟩, rfl, by ld_fin, nofun⟩
    · keep hk
    · simp only [AtPos, finVal, LaneW, First]
      exact ⟨⟨h316, h317, h318⟩, ⟨by omega, rfl, h319, rfl⟩, rfl, rfl, rfl, rfl,
        congrArg (sptr g) (rd_norm P _)⟩
  · have t1' := t1.trans (decide_eq_false hne)
    simp only [after_store_1, h2101, h2100, h319, h318, h317, i1, c1, t1', Bool.false_eq_true,
      ↓reduceIte, q1, q2, q4, eS, eZ]
    refine ex_of_eq (tail_467_at (a := ?_) (b := ?_) hpre hg ?_ ?_ ?_) ?_
    rotate_left 2
    · rfl
    · rfl
    · omega
    refine ⟨.ld 2 (u + 1), ⟨rfl, ?_, ?_⟩, rfl, by ld_fin, nofun⟩
    · keep hk
    · simp only [AtPos, finVal, LaneW, Second]
      exact ⟨⟨h316, h317, h318⟩, ⟨⟨0, by decide, by omega⟩, rfl⟩, rfl, rfl, rfl, rfl,
        congrArg (sptr g) (rd_norm P _)⟩

/-! ### The stores of the second loop -/

theorem st_st_2 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.st 2 u) ⟨.store 2, w, p, x⟩) :
    ∃ d', after_store_2 L g ⟨.store 2, w, p, x⟩ = some (some d') ∧
      Succ P g (.st 2 u) led0 d' := by
  obtain ⟨-, hk, h⟩ := h
  have hs := shared_lt hpre
  simp only [AtPos, finVal, LaneW] at h
  obtain ⟨⟨h316, h317, h318⟩, hf, h579, h583, h2308, h585⟩ := h
  have hup := second_lt hf
  obtain ⟨q1, q2, q3, q4, q5⟩ := pair_words (g := g) (r := u) (by omega)
  have h2101 : w 2101 = W (pairIx g u) := hf.2
  simp only [after_store_2, h2101, h579, h316, q3, q5]
  refine ex_of_eq (tail_485_at (b := ?_) h2308 ?_ ?_) ?_
  rotate_left 1
  · rfl
  · have := slot0_lt (g := g) (u := u) (by omega)
    omega
  refine ⟨.ld 3 u, ⟨rfl, ?_, ?_⟩, rfl, by ld_fin, nofun⟩
  · keep hk
  · simp only [AtPos, finVal, LaneW]
    exact ⟨⟨h316, h317, h318⟩, hf, rfl, h583, h2308, congrArg (sptr g) (rd_norm P _)⟩

theorem st_st_3 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.st 3 u) ⟨.store 3, w, p, x⟩) :
    ∃ d', after_store_3 L g ⟨.store 3, w, p, x⟩ = some (some d') ∧
      Succ P g (.st 3 u) led0 d' := by
  obtain ⟨-, hk, h⟩ := h
  have hs := shared_lt hpre
  simp only [AtPos, finVal, LaneW] at h
  obtain ⟨⟨h316, h317, h318⟩, hf, h583, h2308, h593⟩ := h
  have hup := second_lt hf
  obtain ⟨i1, i2, i3, i4⟩ := pairIx_words (g := g) (u := u) (by omega)
  obtain ⟨q1, q2, q3, q4, q5⟩ := pair_words (g := g) (r := u + 1) (by omega)
  have h2101 : w 2101 = W (pairIx g u) := hf.2
  simp only [after_store_3, h2101, h318, h317, i1, q1, q2, q4]
  refine ex_of_eq (tail_508_at (b := ?_) h2308 ?_ ?_) ?_
  rotate_left 1
  · rfl
  · have := slot0_lt (g := g) (u := u + 1) (by omega)
    omega
  refine ⟨.ld 4 u, ⟨rfl, ?_, ?_⟩, rfl, by ld_fin, nofun⟩
  · keep hk
  · simp only [AtPos, finVal, LaneW]
    exact ⟨⟨h316, h317, h318⟩, hf, rfl, rfl, rfl, h583, h2308,
      congrArg (sptr g) (rd_norm P _)⟩

theorem st_st_4 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.st 4 u) ⟨.store 4, w, p, x⟩) :
    ∃ d', after_store_4 L g ⟨.store 4, w, p, x⟩ = some (some d') ∧
      Succ P g (.st 4 u) led0 d' := by
  obtain ⟨-, hk, h⟩ := h
  have hs := shared_lt hpre
  simp only [AtPos, finVal, LaneW] at h
  obtain ⟨⟨h316, h317, h318⟩, hf, h594, h602, h583, h2308, h607⟩ := h
  have hup := second_lt hf
  obtain ⟨q1, q2, q3, q4, q5⟩ := pair_words (g := g) (r := u + 1) (by omega)
  simp only [after_store_4, h594, h602, h316, q3, q5]
  refine ex_of_eq (tail_525_at (b := ?_) h2308 ?_ ?_) ?_
  rotate_left 1
  · rfl
  · have := slot0_lt (g := g) (u := u + 1) (by omega)
    omega
  refine ⟨.ld 5 u, ⟨rfl, ?_, ?_⟩, rfl, by ld_fin, nofun⟩
  · keep hk
  · simp only [AtPos, finVal, LaneW]
    exact ⟨⟨h316, h317, h318⟩, hf, rfl, h583, h2308, congrArg (sptr g) (rd_norm P _)⟩

theorem st_st_5 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.st 5 u) ⟨.store 5, w, p, x⟩) :
    ∃ d', after_store_5 L g ⟨.store 5, w, p, x⟩ = some (some d') ∧
      Succ P g (.st 5 u) led0 d' := by
  obtain ⟨-, hk, h⟩ := h
  have hs := shared_lt hpre
  simp only [AtPos, finVal, LaneW] at h
  obtain ⟨⟨h316, h317, h318⟩, hf, h583, h2308, h615⟩ := h
  have hup := second_lt hf
  obtain ⟨i1, i2, i3, i4⟩ := pairIx_words (g := g) (u := u) (by omega)
  obtain ⟨q1, q2, q3, q4, q5⟩ := pair_words (g := g) (r := u + 2) (by omega)
  have h2101 : w 2101 = W (pairIx g u) := hf.2
  simp only [after_store_5, h2101, h318, h317, i2, q1, q2, q4]
  refine ex_of_eq (tail_548_at (b := ?_) h2308 ?_ ?_) ?_
  rotate_left 1
  · rfl
  · have := slot0_lt (g := g) (u := u + 2) (by omega)
    omega
  refine ⟨.ld 6 u, ⟨rfl, ?_, ?_⟩, rfl, by ld_fin, nofun⟩
  · keep hk
  · simp only [AtPos, finVal, LaneW]
    exact ⟨⟨h316, h317, h318⟩, hf, rfl, rfl, rfl, h583, h2308,
      congrArg (sptr g) (rd_norm P _)⟩

theorem st_st_6 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.st 6 u) ⟨.store 6, w, p, x⟩) :
    ∃ d', after_store_6 L g ⟨.store 6, w, p, x⟩ = some (some d') ∧
      Succ P g (.st 6 u) led0 d' := by
  obtain ⟨-, hk, h⟩ := h
  have hs := shared_lt hpre
  simp only [AtPos, finVal, LaneW] at h
  obtain ⟨⟨h316, h317, h318⟩, hf, h616, h624, h583, h2308, h629⟩ := h
  have hup := second_lt hf
  obtain ⟨q1, q2, q3, q4, q5⟩ := pair_words (g := g) (r := u + 2) (by omega)
  simp only [after_store_6, h616, h624, h316, q3, q5]
  refine ex_of_eq (tail_565_at (b := ?_) h2308 ?_ ?_) ?_
  rotate_left 1
  · rfl
  · have := slot0_lt (g := g) (u := u + 2) (by omega)
    omega
  refine ⟨.ld 7 u, ⟨rfl, ?_, ?_⟩, rfl, by ld_fin, nofun⟩
  · keep hk
  · simp only [AtPos, finVal, LaneW]
    exact ⟨⟨h316, h317, h318⟩, hf, rfl, h583, h2308, congrArg (sptr g) (rd_norm P _)⟩

theorem st_st_7 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.st 7 u) ⟨.store 7, w, p, x⟩) :
    ∃ d', after_store_7 L g ⟨.store 7, w, p, x⟩ = some (some d') ∧
      Succ P g (.st 7 u) led0 d' := by
  obtain ⟨-, hk, h⟩ := h
  have hs := shared_lt hpre
  simp only [AtPos, finVal, LaneW] at h
  obtain ⟨⟨h316, h317, h318⟩, hf, h583, h2308, h637⟩ := h
  have hup := second_lt hf
  obtain ⟨i1, i2, i3, i4⟩ := pairIx_words (g := g) (u := u) (by omega)
  obtain ⟨q1, q2, q3, q4, q5⟩ := pair_words (g := g) (r := u + 3) (by omega)
  have h2101 : w 2101 = W (pairIx g u) := hf.2
  simp only [after_store_7, h2101, h318, h317, i3, q1, q2, q4]
  refine ex_of_eq (tail_588_at (b := ?_) h2308 ?_ ?_) ?_
  rotate_left 1
  · rfl
  · have := slot0_lt (g := g) (u := u + 3) (by omega)
    omega
  refine ⟨.ld 8 u, ⟨rfl, ?_, ?_⟩, rfl, by ld_fin, nofun⟩
  · keep hk
  · simp only [AtPos, finVal, LaneW]
    exact ⟨⟨h316, h317, h318⟩, hf, rfl, rfl, rfl, h583, h2308,
      congrArg (sptr g) (rd_norm P _)⟩

theorem st_st_8 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.st 8 u) ⟨.store 8, w, p, x⟩) :
    ∃ d', after_store_8 L g ⟨.store 8, w, p, x⟩ = some (some d') ∧
      Succ P g (.st 8 u) led0 d' := by
  obtain ⟨-, hk, h⟩ := h
  have hs := shared_lt hpre
  simp only [AtPos, finVal, LaneW] at h
  obtain ⟨⟨h316, h317, h318⟩, hf, h638, h646, h583, h2308, h651⟩ := h
  have hup := second_lt hf
  obtain ⟨q1, q2, q3, q4, q5⟩ := pair_words (g := g) (r := u + 3) (by omega)
  simp only [after_store_8, h638, h646, h316, q3, q5]
  refine ex_of_eq (tail_605_at (b := ?_) h2308 ?_ ?_) ?_
  rotate_left 1
  · rfl
  · have := slot0_lt (g := g) (u := u + 3) (by omega)
    omega
  refine ⟨.ld 9 u, ⟨rfl, ?_, ?_⟩, rfl, by ld_fin, nofun⟩
  · keep hk
  · simp only [AtPos, finVal, LaneW]
    exact ⟨⟨h316, h317, h318⟩, hf, rfl, h583, congrArg (sptr g) (rd_norm P _)⟩

set_option maxRecDepth 8000 in
theorem st_st_9 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.st 9 u) ⟨.store 9, w, p, x⟩) :
    ∃ d', after_store_9 L g ⟨.store 9, w, p, x⟩ = some (some d') ∧
      Succ P g (.st 9 u) led0 d' := by
  obtain ⟨-, hk, h⟩ := h
  have hs := shared_lt hpre
  simp only [AtPos, finVal, LaneW] at h
  obtain ⟨⟨h316, h317, h318⟩, hf, h659⟩ := h
  have hup := second_lt hf
  obtain ⟨⟨m, hm, hum⟩, h2101'⟩ := hf
  have h2101 : w 2101 = W (pairIx g u) := h2101'
  obtain ⟨i1, i2, i3, i4⟩ := pairIx_words (g := g) (u := u) (by omega)
  have t1 := second_test (g := g) (u := u) (by omega)
  have hiff := second_iff hm hum
  have eS := sharedWord hpre
  have eZ := zext_W (a := P.sharedBase) (by omega)
  have h307 : w 307 = W (tid g) := hk.base.tid
  by_cases hlt : m < 9
  · have t1' := t1.trans (decide_eq_true (hiff.mpr hlt))
    have hup4 : u + 4 < pairs g := by unfold pairs; omega
    obtain ⟨q1, q2, q3, q4, q5⟩ := pair_words hup4
    simp only [after_store_9, h2101, h318, h317, i4, t1', ↓reduceIte, q1, q2, q4, eS, eZ]
    refine ex_of_eq (tail_467_at (a := ?_) (b := ?_) hpre hg ?_ ?_ ?_) ?_
    rotate_left 2
    · rfl
    · rfl
    · have := slot0_lt hup4
      omega
    refine ⟨.ld 2 (u + 4), ⟨rfl, ?_, ?_⟩, rfl, by ld_fin, nofun⟩
    · keep hk
    · simp only [AtPos, finVal, LaneW, Second]
      exact ⟨⟨h316, h317, h318⟩, ⟨⟨m + 1, by omega, by omega⟩, rfl⟩, rfl, rfl, rfl, rfl,
        congrArg (sptr g) (rd_norm P _)⟩
  · have t1' := t1.trans (decide_eq_false (fun h => hlt (hiff.mp h)))
    simp only [after_store_9, h2101, h307, t1', Bool.false_eq_true, ↓reduceIte, tid_gt127 g]
    refine ⟨_, rfl, .bar 0, ⟨rfl, ?_, ?_⟩, rfl, ?_, nofun⟩
    · keep hk
    · simp only [AtPos]
      exact ⟨h317, rfl⟩
    · simp only [done, elemIx, qOf, finVal, getLit, pairs]
      omega

/-! ### The two `bar.sync 0` -/

theorem st_bar_0 (h : RefAt P g (.bar 0) ⟨.bar 3, w, p, x⟩) :
    Succ P g (.bar 0) ledBar (after_bar_3 L g ⟨.bar 3, w, p, x⟩) := by
  obtain ⟨-, hk, h⟩ := h
  refine ⟨.bar 1, ⟨rfl, ?_, h⟩, rfl, rfl, nofun⟩
  keep hk

/-- A run of moves from one register is no fault when the register holds a 4-byte value. -/
theorem mov_cond {s : Nat} : ∀ (ds : List Nat) (V : Nat → Value), s ∉ ds → (V s).bytes = 4 →
    Run.scalarCondition V (ds.map fun d => Run.ScalarStep.mov d s)
  | [], _, _, _ => trivial
  | d :: ds, V, hs, hV => by
    refine ⟨hV, mov_cond ds _ (fun h => hs (List.mem_cons_of_mem _ h)) ?_⟩
    have hd : s ≠ d := fun h => hs (h ▸ List.mem_cons_self ..)
    simp [Run.ScalarStep.update, Run.ScalarStep.mov, Function.update, hd, hV]

/-- **The clearing of the 128 carry registers** (`mov.b32 %r1812, 0f00000000` and the 127
moves of the instructions 633 to 759) is no fault. -/
theorem r633_ok {V : Nat → Value} (h : (V 2118).bytes = 4) : Run.r633_cond V := by
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact mov_cond (List.range' 2119 16) _ (by decide) h
  · exact mov_cond (List.range' 2135 16) _ (by decide) h
  · exact mov_cond (List.range' 2151 16) _ (by decide) h
  · exact mov_cond (List.range' 2167 16) _ (by decide) h
  · exact mov_cond (List.range' 2183 16) _ (by decide) h
  · exact mov_cond (List.range' 2199 16) _ (by decide) h
  · exact mov_cond (List.range' 2215 16) _ (by decide) h
  · exact mov_cond (List.range' 2231 15) _ (by decide) h

/-- The slots after the local code of the instructions 630 to 759: the pointer of
`cvta.shared.u64`, the base pointer of the carry loads, the cleared carry registers. -/
@[expose]
def clearX (site : Site) (g a b : Nat) (w : Nat → BitVec 64) (p : Nat → Bool)
    (x : Nat → Value) : Nat → Value :=
  let x3 := valueEx (valueEx (valueEx x [(2358, sptr g a)]) [(2250, sptr g (a + b))])
    [(2118, .bits 32 (BitVec.ofNat 64 0))]
  valueEx x3 (Run.r633_facts8 (valueOf ⟨site, w, p, x3⟩))

/-- The base pointer of the carry loads survives the clearing of the carry registers. -/
theorem clearX_base (site : Site) (g a b : Nat) (w : Nat → BitVec 64) (p : Nat → Bool)
    (x : Nat → Value) : clearX site g a b w p x 2250 = sptr g (a + b) := rfl

/-- The pointer run of the first carry load (instructions 761 to 764). -/
theorem tail_761_at (hx : x 2250 = sptr g a) (ha : a + 32768 < 2 ^ 32) :
    tail_761 L g ⟨site, w, p, x⟩ =
      some (some ⟨.load 31, w, p, valueEx x [(2362, sptr g (swzN (a + 32768)))]⟩) := by
  have hV : valueOf ⟨site, w, p, x⟩ 2250 = sptr g a := by rw [valueOf_opaque rfl]; exact hx
  obtain ⟨hc, hf⟩ := const_run 32768 (fun h1 h2 => r761_ptr h1 h2) hV ha
  rw [tail_761, across_pos hc, hf]
  rfl

/-- The clearing run (instructions 632 to 759), then the branch on `%p30`. -/
theorem tail_632_at :
    tail_632 L g ⟨site, w, p, x⟩ =
      tail_760 L g ⟨site, w, p, valueEx (valueEx x [(2118, .bits 32 (BitVec.ofNat 64 0))])
        (Run.r633_facts8 (valueOf ⟨site, w, p,
          valueEx x [(2118, .bits 32 (BitVec.ofNat 64 0))]⟩))⟩ := by
  have hc : Run.r633_cond (valueOf ⟨site, w, p,
      valueEx x [(2118, .bits 32 (BitVec.ofNat 64 0))]⟩) :=
    r633_ok (by rw [valueOf_opaque rfl]; rfl)
  rw [tail_632, tail_633, under_pos hc]

/-- The move of the pointer `%rd112` by the word `%rd110` (instruction 631). -/
theorem tail_631_at (hx : x 2358 = sptr g a) (hw : w 2356 = W b) (hab : a + b < 2 ^ 32) :
    tail_631 L g ⟨site, w, p, x⟩ =
      tail_632 L g ⟨site, w, p, valueEx x [(2250, sptr g (a + b))]⟩ := by
  have hV : valueOf ⟨site, w, p, x⟩ 2358 = sptr g a := by rw [valueOf_opaque rfl]; exact hx
  have hW : valueOf ⟨site, w, p, x⟩ 2356 = .bits 64 (W b) := by
    have hk : kind 2356 = .word 64 := rfl
    simp only [valueOf, hk, hw]
  obtain ⟨e1, m1⟩ := movedBy_W (a := a) (b := b) (by omega) hab
  obtain ⟨hc, hf⟩ := r631_ptr hV hW m1
  rw [e1] at hf
  rw [tail_631, under_pos hc, hf]
  rfl

/-- **The local code after the second `bar.sync 0`**, from the cut point at the
`cvta.shared.u64` (instruction 630): the base pointer `%rd4` at address `a + b` (the shared
base `a` in the word register `%rd111`, the offset `b` in `%rd110`), the clearing run, the
branch on "no compute thread" (`%p30`), and for a compute thread the address of the first
carry load. -/
theorem tail_630_at (hpre : Pre P L mem0) (hg : g < L.threads) (hs : w 2357 = W a)
    (hw : w 2356 = W b) (hab : a + b + 32768 < 2 ^ 32) :
    tail_630 L g ⟨site, w, p, x⟩ = some (some (if p 30 = true
      then ⟨.fenceProxy 1, w, p, clearX site g a b w p x⟩
      else ⟨.load 31, w, p,
        valueEx (clearX site g a b w p x) [(2362, sptr g (swzN (a + b + 32768)))]⟩)) := by
  have hV : valueOf ⟨site, w, p, x⟩ 2357 = .bits 64 (W a) := by
    have hk : kind 2357 = .word 64 := rfl
    simp only [valueOf, hk, hs]
  obtain ⟨hc, hv⟩ := cvta_shared hpre hg hV (by omega)
  rw [tail_630, under_pos hc, hv]
  refine (tail_631_at (a := a) (b := b) rfl hw (by omega)).trans (tail_632_at.trans ?_)
  show tail_760 L g ⟨site, w, p, clearX site g a b w p x⟩ = _
  by_cases hp : p 30 = true
  · simp only [tail_760, hp, ↓reduceIte]
  · simp only [tail_760, hp, Bool.false_eq_true, ↓reduceIte]
    exact tail_761_at (clearX_base site g a b w p x) hab

theorem st_bar_1 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.bar 1) ⟨.bar 4, w, p, x⟩) :
    ∃ d', after_bar_4 L g ⟨.bar 4, w, p, x⟩ = some (some d') ∧ Exit P g d' := by
  obtain ⟨-, hk, h⟩ := h
  have hs := shared_lt hpre
  simp only [AtPos] at h
  obtain ⟨h317, h30⟩ := h
  have h307 : w 307 = W (tid g) := hk.base.tid
  have h308 : w 308 = W (warp g) := hk.base.warp
  have eS := sharedWord hpre
  have eZ := zext_W (a := P.sharedBase) (by omega)
  have hw := warp_lt g
  have hl := lane_lt g
  simp only [after_bar_4, h307, h308, h317, carry_word g, carry_quad g, eS, eZ]
  refine ex_of_eq (tail_630_at (a := ?_) (b := ?_) hpre hg ?_ ?_ ?_) ?_
  rotate_left 2
  · rfl
  · rfl
  · omega
  by_cases hc : tid g < 128
  · have hp : p 30 = false := by rw [h30]; exact decide_eq_false (by omega)
    have hp' : setP ([] : List (Nat × Bool)) p 30 = false := hp
    simp only [hp, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, fun _ => rfl, fun _ => rfl⟩
    · keep hk
    · simp only [hc, ↓reduceIte]
  · have hp : p 30 = true := by rw [h30]; exact decide_eq_true (by omega)
    simp only [hp, ↓reduceIte]
    refine ⟨?_, ?_, fun h => absurd h hc, fun h => absurd h hc⟩
    · keep hk
    · simp only [hc, ↓reduceIte]

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Conversion

end

public section

/-! # The reference invariant of the Conversion phase along every thread

`conversion_inv`: in a consistent execution, for a launched thread whose startup phase ended
before its event `k0` (`In`: the startup's exit condition `Startup.Out` at `k0`), the state of
the thread's machine before each later event `k` satisfies the invariant of the Conversion
phase (`Inv P X g k0 k`: a position, its registers and pointer slots, the ledger, `k = k0 +`
the number of events of the position, and at a store the link to its load), or the thread has
left the phase (`Left`: the exit condition `Out` held at event `k0 + len g`).

`conversion_ok`: at a state of the invariant, under the **data condition** of the event
(`DataOk`), the event is not undefined behaviour and the machine's successor is a state (the
thread is not dead, the machine does not give up). The data condition is what the value layer
owes: at a load, the four bytes read have a value (`ldVal`) that `cvt.rn.bf16.f32` narrows
without a fault; at a store, the narrowed value converts to 16 bits (`storeValue`). Everything
else is proved here: addresses in range and aligned, every pointer condition, the clearing
run.

Hypotheses: the precondition `Pre`, consistency, the thread is launched. The soundness of the
machine is `Thread.sound`; tracking is not assumed.

The file ends with the phase in the form of `Ref/Chain.lean` (`phase`, `traces`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Conversion
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}
  {t : TState} {ins : Instr} {e : Event} {o : Option TState}

/-! ### The machine's successor at the ten loads, in the form `ldNext` -/

private theorem next_ld_0 : Thread.next L g ⟨.load 21, w, p, x⟩ e = ldNext e
    (fun v => Run.r427_cond (valueOf ⟨.load 21, w, p, valueEx x [(539, v)]⟩))
    (fun v => after_load_21 L g ⟨.load 21, w, p, x⟩ v) := by rfl

private theorem next_ld_1 : Thread.next L g ⟨.load 22, w, p, x⟩ e = ldNext e
    (fun v => Run.r444_cond (valueOf ⟨.load 22, w, p, valueEx x [(540, v)]⟩))
    (fun v => after_load_22 L g ⟨.load 22, w, p, x⟩ v) := by rfl

private theorem next_ld_2 : Thread.next L g ⟨.load 23, w, p, x⟩ e = ldNext e
    (fun v => Run.r474_cond (valueOf ⟨.load 23, w, p, valueEx x [(564, v)]⟩))
    (fun v => after_load_23 L g ⟨.load 23, w, p, x⟩ v) := by rfl

private theorem next_ld_3 : Thread.next L g ⟨.load 24, w, p, x⟩ e = ldNext e
    (fun v => Run.r491_cond (valueOf ⟨.load 24, w, p, valueEx x [(565, v)]⟩))
    (fun v => after_load_24 L g ⟨.load 24, w, p, x⟩ v) := by rfl

private theorem next_ld_4 : Thread.next L g ⟨.load 25, w, p, x⟩ e = ldNext e
    (fun v => Run.r514_cond (valueOf ⟨.load 25, w, p, valueEx x [(566, v)]⟩))
    (fun v => after_load_25 L g ⟨.load 25, w, p, x⟩ v) := by rfl

private theorem next_ld_5 : Thread.next L g ⟨.load 26, w, p, x⟩ e = ldNext e
    (fun v => Run.r531_cond (valueOf ⟨.load 26, w, p, valueEx x [(567, v)]⟩))
    (fun v => after_load_26 L g ⟨.load 26, w, p, x⟩ v) := by rfl

private theorem next_ld_6 : Thread.next L g ⟨.load 27, w, p, x⟩ e = ldNext e
    (fun v => Run.r554_cond (valueOf ⟨.load 27, w, p, valueEx x [(568, v)]⟩))
    (fun v => after_load_27 L g ⟨.load 27, w, p, x⟩ v) := by rfl

private theorem next_ld_7 : Thread.next L g ⟨.load 28, w, p, x⟩ e = ldNext e
    (fun v => Run.r571_cond (valueOf ⟨.load 28, w, p, valueEx x [(569, v)]⟩))
    (fun v => after_load_28 L g ⟨.load 28, w, p, x⟩ v) := by rfl

private theorem next_ld_8 : Thread.next L g ⟨.load 29, w, p, x⟩ e = ldNext e
    (fun v => Run.r594_cond (valueOf ⟨.load 29, w, p, valueEx x [(570, v)]⟩))
    (fun v => after_load_29 L g ⟨.load 29, w, p, x⟩ v) := by rfl

private theorem next_ld_9 : Thread.next L g ⟨.load 30, w, p, x⟩ e = ldNext e
    (fun v => Run.r611_cond (valueOf ⟨.load 30, w, p, valueEx x [(571, v)]⟩))
    (fun v => after_load_30 L g ⟨.load 30, w, p, x⟩ v) := by rfl

/-! ### One step -/

/-- **One step from a position** along the event `e` of trace position `k`: the successor is
at a position of the phase, with the ledger advanced by the event, one more event behind it
and, at a store, the link to the load; or it is the exit. -/
@[expose]
def Step (P : Params) (X : Execution) (g k : Nat) (pos : Pos) (e : Event) (d' : D) : Prop :=
  (∃ pos', RefAt P g pos' d' ∧ led g pos' = led g pos + Startup.ledEv e ∧
    done g pos' = done g pos + 1 ∧ (X.get (g, k) = some e → Link P X g (k + 1) pos' d')) ∨
  (Exit P g d' ∧ ledExit g = led g pos + Startup.ledEv e ∧ len g = done g pos + 1)

/-- **The data condition of the event `e` at a state `d`** of the phase: the bytes a load
returns have a value that `cvt.rn.bf16.f32` narrows without a fault, and the narrowed value
that a store writes converts to 16 bits. The value layer proves it; the reference layer needs
it only to say that the thread goes on. -/
@[expose]
def DataOk (d : D) (e : Event) : Prop :=
  (∀ a bs, e.kind = .rd a bs → ∃ v y, ldVal .same 32 bs = .ok v ∧ Rules.narrowE [v] = .ok y) ∧
  ∀ j : Fin 10, d.site = (Pos.st j 0).site → ∃ v', storeValue 16 (d.x (nrReg j.val)) = .ok v'

/-- A position that is no store has no link. -/
theorem link_of_ne {pos : Pos} {d : D} {k : Nat} (h : ∀ j u, pos ≠ .st j u) :
    Link P X g k pos d := by
  cases pos with
  | st j u => exact absurd rfl (h j u)
  | _ => trivial

variable {k : Nat} {pos : Pos} {d' : D}

private theorem step_of_succ {oo : Option (Option D)} {δ : Startup.Led}
    (hnx : Thread.next L g ⟨pos.site, w, p, x⟩ e = oo)
    (hs : ∃ d0, oo = some (some d0) ∧ Succ P g pos δ d0) (hδ : Startup.ledEv e = δ)
    (hn : Thread.next L g ⟨pos.site, w, p, x⟩ e = some (some d')) : Step P X g k pos e d' := by
  obtain ⟨d0, h1, pos', h2, h3, h4, h5⟩ := hs
  rw [hnx, h1] at hn
  obtain rfl := Option.some.inj (Option.some.inj hn)
  exact .inl ⟨pos', h2, by rw [h3, hδ], h4, fun _ => link_of_ne h5⟩

private theorem step_of_ld {j : Fin 10} {u : Nat} {c : Value → Prop} {f : Value → D}
    (hnx : Thread.next L g ⟨(Pos.ld j u).site, w, p, x⟩ e = ldNext e c f)
    (hev : Ev P g (.ld j u) ⟨(Pos.ld j u).site, w, p, x⟩ e)
    (hc : ∀ v, c v → ∃ y, Rules.narrowE [v] = .ok y)
    (hst : ∀ v, RefAt P g (.st j u) (f v) ∧
      (f v).x (nrReg j.val) = okVal (.bits 32 0) (Rules.narrowE [v]))
    (hn : Thread.next L g ⟨(Pos.ld j u).site, w, p, x⟩ e = some (some d')) :
    Step P X g k (.ld j u) e d' := by
  rw [hnx] at hn
  obtain ⟨a, bs, v, hk, hv, hcv, rfl⟩ := ldNext_some hn
  obtain ⟨y, hy⟩ := hc v hcv
  obtain ⟨bs', -, rfl⟩ := hev
  obtain rfl : bs' = bs := by
    simp only [Kind.rd.injEq] at hk
    exact hk.2
  refine .inl ⟨.st j u, (hst v).1, rfl, by simp only [done]; omega, fun he => ?_⟩
  exact ⟨bs', v, y, Nat.succ_pos k, he, hv, hy, (hst v).2.trans (okVal_of_ok hy)⟩

private theorem ledEv_wr {j : Fin 10} {u : Nat} {d : D} (hev : Ev P g (.st j u) d e) :
    Startup.ledEv e = led0 := by
  rcases hev with ⟨v', -, rfl⟩ | ⟨f, -, rfl⟩ <;> rfl

set_option maxRecDepth 8000 in
/-- **Every position of the phase keeps the invariant**: the machine's successor along the
event fired at a state of the invariant is a step of the phase. -/
theorem good_at (hpre : Pre P L mem0) (hg : g < L.threads) (pos : Pos)
    (h : RefAt P g pos ⟨pos.site, w, p, x⟩) (hat : (code L g).AtD ⟨pos.site, w, p, x⟩ t)
    (hc : kernel.code[pos.site.pc]? = some ins)
    (hf : Fires pos.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hn : Thread.next L g ⟨pos.site, w, p, x⟩ e = some (some d')) :
    Step P X g k pos e d' := by
  have hev := ev_at hpre hg pos h hat hc hf
  cases pos with
  | fence =>
    exact step_of_succ (Thread.next_fenceProxy_0 w p x _) (st_fence hpre hg h)
      (by rw [show e = _ from hev]; rfl) hn
  | ld j u =>
    fin_cases j
    · exact step_of_ld next_ld_0 hev (fun v hv => hv.1) (fun v => st_ld_0 hpre v h) hn
    · exact step_of_ld next_ld_1 hev (fun v hv => hv.1) (fun v => st_ld_1 hpre v h) hn
    · exact step_of_ld next_ld_2 hev (fun v hv => hv.1) (fun v => st_ld_2 hpre v h) hn
    · exact step_of_ld next_ld_3 hev (fun v hv => hv.1) (fun v => st_ld_3 hpre v h) hn
    · exact step_of_ld next_ld_4 hev (fun v hv => hv.1) (fun v => st_ld_4 hpre v h) hn
    · exact step_of_ld next_ld_5 hev (fun v hv => hv.1) (fun v => st_ld_5 hpre v h) hn
    · exact step_of_ld next_ld_6 hev (fun v hv => hv.1) (fun v => st_ld_6 hpre v h) hn
    · exact step_of_ld next_ld_7 hev (fun v hv => hv.1) (fun v => st_ld_7 hpre v h) hn
    · exact step_of_ld next_ld_8 hev (fun v hv => hv.1) (fun v => st_ld_8 hpre v h) hn
    · exact step_of_ld next_ld_9 hev (fun v hv => hv.1) (fun v => st_ld_9 hpre v h) hn
  | st j u =>
    have hδ := ledEv_wr hev
    fin_cases j
    · exact step_of_succ (Thread.next_store_0 w p x _) (st_st_0 hpre hg h) hδ hn
    · exact step_of_succ (Thread.next_store_1 w p x _) (st_st_1 hpre hg h) hδ hn
    · exact step_of_succ (Thread.next_store_2 w p x _) (st_st_2 hpre hg h) hδ hn
    · exact step_of_succ (Thread.next_store_3 w p x _) (st_st_3 hpre hg h) hδ hn
    · exact step_of_succ (Thread.next_store_4 w p x _) (st_st_4 hpre hg h) hδ hn
    · exact step_of_succ (Thread.next_store_5 w p x _) (st_st_5 hpre hg h) hδ hn
    · exact step_of_succ (Thread.next_store_6 w p x _) (st_st_6 hpre hg h) hδ hn
    · exact step_of_succ (Thread.next_store_7 w p x _) (st_st_7 hpre hg h) hδ hn
    · exact step_of_succ (Thread.next_store_8 w p x _) (st_st_8 hpre hg h) hδ hn
    · exact step_of_succ (Thread.next_store_9 w p x _) (st_st_9 hpre hg h) hδ hn
  | bar j =>
    fin_cases j
    · exact step_of_succ (Thread.next_bar_3 w p x _) ⟨_, rfl, st_bar_0 h⟩
        (by rw [show e = _ from hev]; rfl) hn
    · obtain ⟨d0, h1, hE⟩ := st_bar_1 hpre hg h
      have hn' := ((Thread.next_bar_4 w p x e).symm.trans hn).symm.trans h1
      obtain rfl := Option.some.inj (Option.some.inj hn')
      refine .inr ⟨hE, by rw [show e = _ from hev]; rfl, ?_⟩
      simp only [len, done, finVal]
      omega

set_option maxRecDepth 8000 in
/-- **Under the data condition the thread goes on**: the event is not undefined behaviour and
the machine's successor is a state. -/
theorem ok_at (hpre : Pre P L mem0) (hg : g < L.threads) (pos : Pos)
    (h : RefAt P g pos ⟨pos.site, w, p, x⟩) (hat : (code L g).AtD ⟨pos.site, w, p, x⟩ t)
    (hc : kernel.code[pos.site.pc]? = some ins)
    (hf : Fires pos.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hdata : DataOk ⟨pos.site, w, p, x⟩ e) :
    (∀ pc f, e ≠ ⟨pc, .ub f⟩) ∧ ∃ d', Thread.next L g ⟨pos.site, w, p, x⟩ e = some (some d') := by
  have hev := ev_at hpre hg pos h hat hc hf
  cases pos with
  | fence =>
    obtain ⟨d0, h1, -⟩ := st_fence hpre hg h
    refine ⟨(by rw [show e = _ from hev]; intro _ _ h'; cases h'), d0, ?_⟩
    exact (Thread.next_fenceProxy_0 w p x e).trans h1
  | ld j u =>
    obtain ⟨bs, -, rfl⟩ := hev
    obtain ⟨v, y, hv, hy⟩ := hdata.1 _ bs rfl
    refine ⟨(fun _ _ h' => by cases h'), ?_⟩
    fin_cases j
    · exact ⟨_, next_ld_0.trans (ldNext_ok rfl hv ⟨⟨y, hy⟩, trivial⟩)⟩
    · exact ⟨_, next_ld_1.trans (ldNext_ok rfl hv ⟨⟨y, hy⟩, trivial⟩)⟩
    · exact ⟨_, next_ld_2.trans (ldNext_ok rfl hv ⟨⟨y, hy⟩, trivial⟩)⟩
    · exact ⟨_, next_ld_3.trans (ldNext_ok rfl hv ⟨⟨y, hy⟩, trivial⟩)⟩
    · exact ⟨_, next_ld_4.trans (ldNext_ok rfl hv ⟨⟨y, hy⟩, trivial⟩)⟩
    · exact ⟨_, next_ld_5.trans (ldNext_ok rfl hv ⟨⟨y, hy⟩, trivial⟩)⟩
    · exact ⟨_, next_ld_6.trans (ldNext_ok rfl hv ⟨⟨y, hy⟩, trivial⟩)⟩
    · exact ⟨_, next_ld_7.trans (ldNext_ok rfl hv ⟨⟨y, hy⟩, trivial⟩)⟩
    · exact ⟨_, next_ld_8.trans (ldNext_ok rfl hv ⟨⟨y, hy⟩, trivial⟩)⟩
    · exact ⟨_, next_ld_9.trans (ldNext_ok rfl hv ⟨⟨y, hy⟩, trivial⟩)⟩
  | st j u =>
    obtain ⟨v', hv'⟩ := hdata.2 j rfl
    have hnu : ∀ pc f, e ≠ ⟨pc, .ub f⟩ := by
      rcases hev with ⟨v0, -, rfl⟩ | ⟨f, hf', -⟩
      · intro _ _ h'; cases h'
      · rw [hv'] at hf'; cases hf'
    refine ⟨hnu, ?_⟩
    fin_cases j
    · obtain ⟨d0, h1, -⟩ := st_st_0 hpre hg h
      exact ⟨d0, (Thread.next_store_0 w p x _).trans h1⟩
    · obtain ⟨d0, h1, -⟩ := st_st_1 hpre hg h
      exact ⟨d0, (Thread.next_store_1 w p x _).trans h1⟩
    · obtain ⟨d0, h1, -⟩ := st_st_2 hpre hg h
      exact ⟨d0, (Thread.next_store_2 w p x _).trans h1⟩
    · obtain ⟨d0, h1, -⟩ := st_st_3 hpre hg h
      exact ⟨d0, (Thread.next_store_3 w p x _).trans h1⟩
    · obtain ⟨d0, h1, -⟩ := st_st_4 hpre hg h
      exact ⟨d0, (Thread.next_store_4 w p x _).trans h1⟩
    · obtain ⟨d0, h1, -⟩ := st_st_5 hpre hg h
      exact ⟨d0, (Thread.next_store_5 w p x _).trans h1⟩
    · obtain ⟨d0, h1, -⟩ := st_st_6 hpre hg h
      exact ⟨d0, (Thread.next_store_6 w p x _).trans h1⟩
    · obtain ⟨d0, h1, -⟩ := st_st_7 hpre hg h
      exact ⟨d0, (Thread.next_store_7 w p x _).trans h1⟩
    · obtain ⟨d0, h1, -⟩ := st_st_8 hpre hg h
      exact ⟨d0, (Thread.next_store_8 w p x _).trans h1⟩
    · obtain ⟨d0, h1, -⟩ := st_st_9 hpre hg h
      exact ⟨d0, (Thread.next_store_9 w p x _).trans h1⟩
  | bar j =>
    refine ⟨(by rw [show e = _ from hev]; intro _ _ h'; cases h'), ?_⟩
    fin_cases j
    · exact ⟨_, Thread.next_bar_3 w p x _⟩
    · obtain ⟨d0, h1, -⟩ := st_bar_1 hpre hg h
      exact ⟨d0, (Thread.next_bar_4 w p x _).trans h1⟩

/-! ### Along the trace -/

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads)
include hpre hg

/-- The step of the phase's induction. -/
theorem inv_step {k0 k : Nat} {s s' : D} (he : X.get (g, k) = some e)
    (hI : Inv P X g k0 k s) (hat : (code L g).AtD s t)
    (hc : kernel.code[s.site.pc]? = some ins)
    (hf : Fires s.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hn : Thread.next L g s e = some (some s')) :
    Inv P X g k0 (k + 1) s' ∨ (k + 1 = k0 + len g ∧ Out P X g (k + 1) s') := by
  obtain ⟨pos, hr, hl, hd, -⟩ := hI
  obtain ⟨site, w, p, x⟩ := s
  obtain rfl : site = pos.site := hr.site
  have hled : Startup.ledOf ((X.tr g).take (k + 1)) =
      Startup.ledOf ((X.tr g).take k) + Startup.ledEv e := by
    simp only [Startup.ledOf, Startup.ledEv, Startup.Led.add_def, count_snoc _ he]
  rcases good_at (X := X) (k := k) hpre hg pos hr hat hc hf hn with
    ⟨pos', h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
  · exact .inl ⟨pos', h1, by rw [hled, hl, h2], by omega, h4 he⟩
  · exact .inr ⟨by omega, h1, by rw [hled, hl, h2]⟩

omit hpre hg in
theorem entry_at {d : D} (h : Entry P g d) : RefAt P g .fence d :=
  ⟨h.site, Keep.of_exit h, trivial⟩

include hX

/-- **The reference invariant of the Conversion phase**: for a thread that entered the phase
before its event `k0`, the state of its machine before each later event `k` is at a position of
the phase with the position's registers, ledger, event count and link, or the thread has left
the phase through its exit, which it reached before its event `k0 + len g`. -/
theorem conversion_inv {k0 : Nat} {s0 : D}
    (hσ0 : Frame.stateAt (code L) X g k0 = some (some s0)) (hin : In P X g k0 s0)
    {k : Nat} {s : D} (hk0 : k0 ≤ k) (hk : k < (X.tr g).length)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    Inv P X g k0 k s ∨ Left P X g L k0 k := by
  have h0 : Inv P X g k0 k0 s0 := ⟨.fence, entry_at hin.1, hin.2, rfl, trivial⟩
  rcases phase_inv_from (C := code L) (fun g hg => Thread.sound hpre hg) hX hσ0
      (fun k s => Inv P X g k0 k s) (fun k s => k = k0 + len g ∧ Out P X g k s) h0
      (fun k e s s' t ins o _ he _ hI hat hc hf _ hn => inv_step hpre hg he hI hat hc hf hn)
      k s hk0 hk hσ with h | ⟨j, -, hj, s1, h1, rfl, h2⟩
  · exact .inl h
  · exact .inr ⟨hj, s1, h1, h2⟩

/-- **Under the data condition the thread goes on** from a state of the invariant: the event
is not undefined behaviour and the machine's successor is a state. -/
theorem conversion_ok {k0 k : Nat} {s : D} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k0 k s)
    (hdata : DataOk s e) :
    (∀ pc f, e ≠ ⟨pc, .ub f⟩) ∧ ∃ s', Thread.next L g s e = some (some s') := by
  obtain ⟨pos, hr, -⟩ := hI
  obtain ⟨site, w, p, x⟩ := s
  obtain rfl : site = pos.site := hr.site
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Frame.fired_site (fun g hg => Thread.sound hpre hg) hX he hσ
  exact ok_at hpre hg pos hr hat hc hf hdata

end

/-! ### The phase, for the chain of the run -/

/-- **The Conversion phase of thread `g`** in the form of `Ref/Chain.lean`: the entry is the
exit of the startup phase; the exit is reached exactly `len g` events after the entry. -/
theorem traces (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hg : g < L.threads) : (phase P L X g).Traces X := by
  intro k0 s0 k s h0 hin hk0 hk hs
  rcases conversion_inv hpre hX hg (Ref.at_iff.mp h0) hin hk0 hk
      (Ref.at_iff.mp hs) with h | ⟨hj, s1, h1, h2⟩
  · exact .inl h
  · exact .inr ⟨k0 + len g, s1, Nat.le_add_right _ _, hj, Ref.at_iff.mpr h1, rfl, h2⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Conversion

end

end

section

public section

/-! # What the Conversion phase exports to the contracts

Every theorem is about an event of a launched thread `g` at a state of the phase's invariant
(`hI : Inv P X g k0 k s`: the thread entered the phase before its event `k0`, and `s` is the
followed state before its event `k`); `conversion_inv` / `traces` (`Trace.lean`) say that every
followed state from the entry to the exit of the phase is such a state. The assembly lifts the
statements to all events through the chain of the phases.

* **Events** (`event_at`): the position of the state and the closed form of its event.
* **Memory** (`Touch`, `touch_conversion`, `memTouches_conversion`): an operation of the phase
  touches either the four bytes of the FP32 buffer at the swizzled address of an element
  `el < 16384` (a load), or the two bytes of slot `el` of `state_acc`, for an element that the
  thread owns (a store: `convOwner el = tid g`). `memSpaces_conversion` and
  `sharedFrame_conversion` are the fields of `Top.DirectFacts` for these operations.
* **`state_acc`** (`Protocol.StateAccFacts`): `stateAcc_phase` (an access of a byte of
  `state_acc` is a write of the own block with three `bar.sync 0` before it) and
  `stateAcc_owner` (two such accesses of one byte belong to one thread). Asynchronous
  operations are not issued in the phase (`async_conversion`), which is the phase's share of
  `thread_only`.
* **The buffer region** (`Protocol.UnionFacts.thread`): `union_early`: an access of a byte of
  the buffer region is a read of the own block with three `bar.sync 0` before it, after the
  thread's successful poll of the state barrier: the class `early`.
* **The value layer's `ConvRef`** (`Values/Ends/Contract.lean`): `conv_load` (at the `j`-th
  load site the event is the read of the four bytes at the swizzled address of an element,
  with three `bar.sync 0` before it, and if the next event is a write it is the write of that
  element's slot) and `conv_store` (a write event of the phase is the event after a state at a
  load site). They are stated with `swzN`, which is the value layer's `swzAddr` by definition,
  and with `L.sharedBase`.
* **Progress and the bound** (`Progress.RefProgress`): `bar0_conversion` (the count of
  `bar.sync 0` is that of the instruction index), `barStep_conversion` (a barrier event leads
  to a later instruction), `doneOf` / `leftOf` (the events of the phase behind and ahead of a
  state, as functions of the state: its site and the pair-index register), `done_state`,
  `left_dec_conversion`.
* **No undefined behaviour, no dead state** (the control half): `conversion_ok`
  (`Trace.lean`), under the data condition `DataOk` of the value layer; `ub_conversion`: an
  undefined-behaviour event of the phase is a store whose register does not convert.
* **Coverage** (`conv_cover`, with `Arith.lean: slot_cover`, `slotOf_owner`): a thread that
  left the phase has made, for each of its elements, the read of the FP32 entry and the write
  of the slot, at event indices fixed by the element's ordinal; each of the 16384 slots of a
  block is element `convOrd e` of the thread `convOwner e`.
* **Counts the phase does not change** (`count_conversion`, `PhaseKind`, `class_…`): for the
  ledgers of the later phases, whose classes (polls and arrivals per mbarrier, tensor loads
  and stores, matrix events, the named barrier) have the same counts at the phase's exit as
  at its entry. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Conversion
open PTX.V5.Domain (isCommit isTensorStore)
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32 PTX.Kernels.FlashKdaFwd.Frame
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Protocol (bar0Before bar0Pcs InStateAcc InUnion InShared Bar)

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-! ### The position of an event -/

theorem Ev.rd {pos : Pos} {d : D} {pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (h : Ev P g pos d ⟨pc, .rd a bs⟩) :
    ∃ j u, pos = .ld j u ∧ pc = (Pos.ld j u).site.pc ∧
      a = { loc := ⟨.shared, cta g, rdAddr P (slotOf g (elemIx j.val u))⟩, size := 4 } := by
  cases pos with
  | fence => cases h
  | ld j u =>
    obtain ⟨bs', -, h⟩ := h
    cases h
    exact ⟨j, u, rfl, rfl, rfl⟩
  | st j u => rcases h with ⟨v', -, h⟩ | ⟨f, -, h⟩ <;> cases h
  | bar j => cases h

theorem Ev.wr {pos : Pos} {d : D} {pc : Nat} {a : Acc} {bs : List Byte}
    (h : Ev P g pos d ⟨pc, .wr a bs⟩) :
    ∃ j u, pos = .st j u ∧
      a = { loc := ⟨.shared, cta g, wrAddr P (slotOf g (elemIx j.val u))⟩, size := 2 } := by
  cases pos with
  | fence => cases h
  | ld j u =>
    obtain ⟨bs', -, h⟩ := h
    cases h
  | st j u =>
    rcases h with ⟨v', -, h⟩ | ⟨f, -, h⟩ <;> cases h
    exact ⟨j, u, rfl, rfl⟩
  | bar j => cases h

theorem Ev.bar {pos : Pos} {d : D} {pc id : Nat} {cnt : Option Nat} {m : BarMode}
    (h : Ev P g pos d ⟨pc, .bar id cnt m⟩) : ∃ j, pos = .bar j := by
  cases pos with
  | fence => cases h
  | ld j u =>
    obtain ⟨bs', -, h⟩ := h
    cases h
  | st j u => rcases h with ⟨v', -, h⟩ | ⟨f, -, h⟩ <;> cases h
  | bar j => exact ⟨j, rfl⟩

/-- The kinds of events the phase makes. -/
@[expose]
def PhaseKind (e : Event) : Prop :=
  (∃ a bs, e.kind = .rd a bs) ∨ (∃ a bs, e.kind = .wr a bs) ∨ (∃ f, e.kind = .ub f) ∨
    e.kind = .fenceProxy (.async (some (.shared .cta))) none ∨ e.kind = .bar 0 none .sync

theorem Ev.phaseKind {pos : Pos} {d : D} {e : Event} (h : Ev P g pos d e) : PhaseKind e := by
  cases pos with
  | fence => subst h; exact .inr (.inr (.inr (.inl rfl)))
  | ld j u =>
    obtain ⟨bs, -, rfl⟩ := h
    exact .inl ⟨_, _, rfl⟩
  | st j u =>
    rcases h with ⟨v', -, rfl⟩ | ⟨f, -, rfl⟩
    · exact .inr (.inl ⟨_, _, rfl⟩)
    · exact .inr (.inr (.inl ⟨_, rfl⟩))
  | bar j => subst h; exact .inr (.inr (.inr (.inr rfl)))

/-- `phase_class`: a class of events (a Boolean predicate defined by cases on the kind) that
contains none of the kinds of the phase's events. -/
macro "phase_class" : tactic => `(tactic| (
  rintro ⟨pc, kd⟩ h
  rcases h with ⟨a, bs, h⟩ | ⟨a, bs, h⟩ | ⟨f, h⟩ | h | h <;> (simp only at h; subst h; rfl)))

/-- The element of a load or store position, with its bound and its owner. -/
theorem elem_facts {j : Fin 10} {u : Nat} (h : Round g j.val u) :
    slotOf g (elemIx j.val u) < 16384 ∧ convOwner (slotOf g (elemIx j.val u)) = tid g :=
  ⟨elem_lt j.isLt h, (slotOf_owner (elemIx_lt j.isLt h)).2.1⟩

/-- No conversion load is one of the 21 loads of the offsets array (the only sites at which
the machine can give up). -/
theorem conv_no_offset : ∀ j : Fin 10, offsetLoads.contains (21 + j.val) = false := by decide

/-- The ten load sites are at ten instructions. -/
theorem load_pc_inj : ∀ j j' : Fin 10,
    (Pos.ld j 0).site.pc = (Pos.ld j' 0).site.pc → j = j' := by decide

/-- A state of the invariant at the `j`-th load site is at a position `ld j u`. -/
theorem pos_of_load {pos : Pos} {d : D} {j : Fin 10} (hr : RefAt P g pos d)
    (hs : d.site = .load ⟨21 + j.val, by omega⟩) : ∃ u, pos = .ld j u := by
  have h := hr.site.symm.trans hs
  cases pos with
  | ld j' u =>
    simp only [Pos.site, Site.load.injEq, Fin.mk.injEq] at h
    exact ⟨u, by rw [Fin.ext (show j'.val = j.val by omega)]⟩
  | fence => simp [Pos.site] at h
  | st j' u => simp [Pos.site] at h
  | bar j' => simp [Pos.site] at h

/-- A state of the invariant at the `j`-th store site is at a position `st j u`. -/
theorem pos_of_store {pos : Pos} {d : D} {j : Fin 10} (hr : RefAt P g pos d)
    (hs : d.site = .store ⟨j.val, by omega⟩) : ∃ u, pos = .st j u := by
  have h := hr.site.symm.trans hs
  cases pos with
  | st j' u =>
    simp only [Pos.site, Site.store.injEq, Fin.mk.injEq] at h
    exact ⟨u, by rw [Fin.ext h]⟩
  | fence => simp [Pos.site] at h
  | ld j' u => simp [Pos.site] at h
  | bar j' => simp [Pos.site] at h

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads)
include hpre hX hg

/-- **An event of the phase**: the position of the state before it, with the ledger and the
event count, and the event in closed form. -/
theorem event_at {k0 k : Nat} {s : D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k0 k s) :
    ∃ pos, RefAt P g pos s ∧ Startup.ledOf ((X.tr g).take k) = led g pos ∧
      k = k0 + done g pos ∧ Ev P g pos s e := by
  obtain ⟨pos, hr, hl, hd, -⟩ := hI
  obtain ⟨site, w, p, x⟩ := s
  obtain rfl : site = pos.site := hr.site
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ :=
    Frame.fired_site (fun g hg => Thread.sound hpre hg) hX he hσ
  exact ⟨pos, hr, hl, hd, ev_at hpre hg pos hr hat hc hf⟩

/-- **One step of the phase**: the machine's successor along the thread's event is the state
before the next event; it is in the phase, or it is the exit, `len g` events after the
entry. -/
theorem conversion_next {k0 k : Nat} {s s' : D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k0 k s)
    (hn : Thread.next L g s e = some (some s')) :
    Frame.stateAt (code L) X g (k + 1) = some (some s') ∧
      (Inv P X g k0 (k + 1) s' ∨ (k + 1 = k0 + len g ∧ Out P X g (k + 1) s')) := by
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ :=
    Frame.fired_site (fun g hg => Thread.sound hpre hg) hX he hσ
  refine ⟨?_, inv_step hpre hg he hI hat hc hf hn⟩
  rw [Frame.stateAt_succ he, hσ]
  exact hn

/-! ### Memory -/

/-- **What an operation of the phase touches**: the four bytes of the FP32 buffer at the
swizzled address of an element, or the two bytes of the slot of an element that the thread
owns. -/
@[expose]
def Touch (P : Params) (g : Nat) (a : Acc) : Prop :=
  (∃ el < 16384, a = { loc := ⟨.shared, cta g, rdAddr P el⟩, size := 4 }) ∨
    ∃ el < 16384, convOwner el = tid g ∧
      a = { loc := ⟨.shared, cta g, wrAddr P el⟩, size := 2 }

/-- **What an event of the phase accesses**; it issues no asynchronous operation. -/
theorem touch_conversion {k0 k : Nat} {e : Event} {a : Acc} {s : D}
    (he : X.get (g, k) = some e) (hσ : Frame.stateAt (code L) X g k = some (some s))
    (hI : Inv P X g k0 k s) (ha : AccessOf e a ∨ AsyncOf e a) : Touch P g a := by
  obtain ⟨pos, hr, -, -, hev⟩ := event_at hpre hX hg he hσ hI
  cases pos with
  | fence =>
    subst hev
    rcases ha with ha | ha <;> exact ha.elim
  | ld j u =>
    obtain ⟨bs, -, rfl⟩ := hev
    rcases ha with ha | ha
    · exact .inl ⟨_, (elem_facts (ld_round hr.pos)).1, ha⟩
    · exact ha.elim
  | st j u =>
    rcases hev with ⟨v', -, rfl⟩ | ⟨f, -, rfl⟩
    · rcases ha with ha | ha
      · obtain ⟨h1, h2⟩ := elem_facts (st_round hr.pos)
        exact .inr ⟨_, h1, h2, ha⟩
      · exact ha.elim
    · rcases ha with ha | ha <;> exact ha.elim
  | bar j =>
    subst hev
    rcases ha with ha | ha <;> exact ha.elim

/-- **The phase issues no asynchronous operation**: an operation whose issuing event is fired
at a state of the phase is the thread's own access. -/
theorem async_conversion {k0 k : Nat} {e : Event} {a : Acc} {s : D}
    (he : X.get (g, k) = some e) (hσ : Frame.stateAt (code L) X g k = some (some s))
    (hI : Inv P X g k0 k s) : ¬ AsyncOf e a := by
  intro ha
  obtain ⟨pos, hr, -, -, hev⟩ := event_at hpre hX hg he hσ hI
  cases pos with
  | fence => subst hev; exact ha.elim
  | ld j u => obtain ⟨bs, -, rfl⟩ := hev; exact ha.elim
  | st j u => rcases hev with ⟨v', -, rfl⟩ | ⟨f, -, rfl⟩ <;> exact ha.elim
  | bar j => subst hev; exact ha.elim

/-- **What a memory operation issued in the phase touches** (`Execution.MemTouches`). -/
theorem memTouches_conversion {r : AsyncCopy.Ref} {a : Acc} {k0 k : Nat} {s : D}
    (hr : r.issuer = (g, k)) (ht : X.MemTouches r a)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k0 k s) :
    Touch P g a := by
  rcases ht with ⟨w, hi⟩ | ⟨i, bs, hri, pc, hnc⟩
  · obtain ⟨e, he, ha⟩ := Protocol.intent_issuer hi
    rw [hr] at he
    exact touch_conversion hpre hX hg he hσ hI ha
  · subst hri
    have hi : i = (g, k) := hr
    subst hi
    exact touch_conversion hpre hX hg hnc hσ hI (.inl rfl)

/-- **`DirectFacts.memSpaces` for the Conversion phase.** -/
theorem memSpaces_conversion {r : AsyncCopy.Ref} {a : Acc} {k0 k : Nat} {s : D}
    (hr : r.issuer = (g, k)) (ht : X.MemTouches r a)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k0 k s) :
    a.loc.space = .shared ∨ a.loc.space = .global := by
  rcases memTouches_conversion hpre hX hg hr ht hσ hI with ⟨el, -, rfl⟩ | ⟨el, -, -, rfl⟩ <;>
    exact .inl rfl

/-- **`DirectFacts.sharedFrame` for the Conversion phase**: the phase touches bytes of the
data part of the window of the thread's own block. -/
theorem sharedFrame_conversion {r : AsyncCopy.Ref} {a : Acc} {k0 k : Nat} {s : D}
    (hr : r.issuer = (g, k)) (ht : X.MemTouches r a)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k0 k s) :
    a.loc.cta = g / L.block ∧ P.sharedBase ≤ a.loc.addr ∧
      a.loc.addr + a.size ≤ P.sharedBase + 98304 := by
  rcases memTouches_conversion hpre hX hg hr ht hσ hI with ⟨el, hel, rfl⟩ | ⟨el, hel, -, rfl⟩
  · obtain ⟨h1, h2, -, -⟩ := rdAddr_frame hpre hel
    exact ⟨(block_div hpre).symm, by simp only; omega, by simp only; omega⟩
  · obtain ⟨h1, h2, -, -⟩ := wrAddr_frame hpre hel
    exact ⟨(block_div hpre).symm, by simp only; omega, by simp only; omega⟩

/-! ### The accesses, by region -/

/-- **An access of the phase**: three `bar.sync 0` before it; a read of the four bytes at the
swizzled address of an element, or a write of the two bytes of the slot of an element that the
thread owns. -/
theorem access_conversion {k0 k : Nat} {a : Acc} {w : Bool} {s : D}
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k0 k s)
    (h : X.Access (g, k) a w) :
    bar0Before X (g, k) = 3 ∧
      ((w = false ∧ ∃ el < 16384, a = { loc := ⟨.shared, cta g, rdAddr P el⟩, size := 4 }) ∨
        (w = true ∧ ∃ el < 16384, convOwner el = tid g ∧
          a = { loc := ⟨.shared, cta g, wrAddr P el⟩, size := 2 })) := by
  have hb : ∀ pos : Pos, Startup.ledOf ((X.tr g).take k) = led g pos →
      (∀ j, pos ≠ .bar j) → bar0Before X (g, k) = 3 := by
    intro pos hl hne
    have h1 : bar0Before X (g, k) = (Startup.ledOf ((X.tr g).take k)).bars := rfl
    rw [h1, hl]
    cases pos with
    | bar j => exact absurd rfl (hne j)
    | _ => rfl
  rcases h with ⟨bs, ⟨pc, he⟩, rfl⟩ | ⟨bs, ⟨pc, he⟩, rfl⟩ | ⟨old, new, pc, he⟩
  · obtain ⟨pos, hr, hl, -, hev⟩ := event_at hpre hX hg he hσ hI
    obtain ⟨j, u, rfl, -, rfl⟩ := hev.rd
    exact ⟨hb _ hl nofun, .inl ⟨rfl, _, (elem_facts (ld_round hr.pos)).1, rfl⟩⟩
  · obtain ⟨pos, hr, hl, -, hev⟩ := event_at hpre hX hg he hσ hI
    obtain ⟨j, u, rfl, rfl⟩ := hev.wr
    obtain ⟨h1, h2⟩ := elem_facts (st_round hr.pos)
    exact ⟨hb _ hl nofun, .inr ⟨rfl, _, h1, h2, rfl⟩⟩
  · obtain ⟨pos, hr, hl, -, hev⟩ := event_at hpre hX hg he hσ hI
    exfalso
    cases pos with
    | fence => cases hev
    | ld j u =>
      obtain ⟨bs', -, h⟩ := hev
      cases h
    | st j u => rcases hev with ⟨v', -, h⟩ | ⟨f, -, h⟩ <;> cases h
    | bar j => cases hev

/-- **`StateAccFacts.phase` for the Conversion phase**: an access of a byte of `state_acc` is
a write, by a thread of the byte's block, with three `bar.sync 0` before it, of the slot of an
element that the thread owns. -/
theorem stateAcc_phase {k0 k c : Nat} {a : Acc} {w : Bool} {l : Loc} {s : D}
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k0 k s)
    (h : X.Access (g, k) a w) (hc : a.Covers l) (hl : InStateAcc L c l) :
    g < L.threads ∧ c = g / L.block ∧ bar0Before X (g, k) = 3 ∧ w = true ∧
      ∃ el < 16384, convOwner el = tid g ∧
        a = { loc := ⟨.shared, cta g, wrAddr P el⟩, size := 2 } := by
  obtain ⟨hb, hw⟩ := access_conversion hpre hX hg hσ hI h
  obtain ⟨h1, h2, h3, h4⟩ := hc
  obtain ⟨l1, l2, l3, l4⟩ := hl
  rw [hpre.sharedBase] at l3 l4
  rcases hw with ⟨-, el, hel, rfl⟩ | ⟨rfl, el, hel, ho, rfl⟩
  · have := (rdAddr_frame hpre hel).1
    simp only at h3
    omega
  · refine ⟨hg, ?_, hb, rfl, el, hel, ho, rfl⟩
    rw [block_div hpre, ← l2, h2]

/-- **`UnionFacts.thread` for the Conversion phase**: an access of a byte of the buffer region
is a read by a thread of the byte's block, after its successful poll of the state barrier,
with three `bar.sync 0` before it: the class `early`. -/
theorem union_early {O : Protocol.Owners} {k0 k c : Nat} {a : Acc} {w : Bool} {l : Loc}
    {s0 s : D} (hσ0 : Frame.stateAt (code L) X g k0 = some (some s0)) (hin : In P X g k0 s0)
    (hk0 : k0 ≤ k) (hσ : Frame.stateAt (code L) X g k = some (some s))
    (hI : Inv P X g k0 k s) (h : X.Access (g, k) a w) (hc : a.Covers l)
    (hl : InUnion L c l) :
    g / L.block = c ∧ 1 ≤ okPolls (Bar.state.loc L c) ((X.tr g).take k) ∧
      Protocol.ThreadClass L X O c g k w l := by
  obtain ⟨hb, hw⟩ := access_conversion hpre hX hg hσ hI h
  obtain ⟨h1, h2, h3, h4⟩ := hc
  obtain ⟨l1, l2, l3, l4⟩ := hl
  rw [hpre.sharedBase] at l3 l4
  have hleft : Startup.Left P L X g k := ⟨k0, hk0, s0, hσ0, hin⟩
  have hpoll := Startup.Left.statePolled hpre hX hg hleft
  rcases hw with ⟨rfl, el, hel, rfl⟩ | ⟨-, el, hel, -, rfl⟩
  · have hcg : g / L.block = c := by rw [block_div hpre, ← l2, h2]
    rw [hcg] at hpoll
    exact ⟨hcg, hpoll, .early rfl (by omega)⟩
  · have := (wrAddr_frame hpre hel).2.1
    simp only at h3 h4
    omega

/-! ### The value layer's `ConvRef` and `StoreCtl` -/

/-- **`ConvRef.load` for a state of the phase**: at the `j`-th load site the event is the read
of the four bytes at the swizzled address of an element `el`, with three `bar.sync 0` before
it; and if the thread's next event is a write, it is the write of the two bytes of slot `el`
of `state_acc`. (`swzN` is the value layer's `swzAddr`.) -/
theorem conv_load {k0 k : Nat} {s : D} {e : Event} (j : Fin 10) (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k0 k s)
    (hs : s.site = .load ⟨21 + j.val, by omega⟩) :
    ∃ el < 16384, ∃ a bs, e = ⟨s.site.pc, .rd a bs⟩ ∧ a.size = 4 ∧
      a.loc = ⟨.shared, g / L.block, swzN (L.sharedBase + 32768 + 4 * el)⟩ ∧
      bar0Before X (g, k) = 3 ∧
      ∀ pc' a' bs', X.get (g, k + 1) = some ⟨pc', .wr a' bs'⟩ →
        a'.size = 2 ∧ a'.loc = ⟨.shared, g / L.block, L.sharedBase + 2 * el⟩ := by
  obtain ⟨pos, hr, hl, hd, hev⟩ := event_at hpre hX hg he hσ hI
  obtain ⟨u, rfl⟩ := pos_of_load hr hs
  obtain ⟨bs, -, rfl⟩ := hev
  have hrd := ld_round hr.pos
  have hlt := (elem_facts hrd).1
  have hbar : bar0Before X (g, k) = 3 := by
    have h1 : bar0Before X (g, k) = (Startup.ledOf ((X.tr g).take k)).bars := rfl
    rw [h1, hl]
    rfl
  refine ⟨slotOf g (elemIx j.val u), hlt, _, bs, by rw [hr.site], rfl, ?_, hbar, ?_⟩
  · rw [block_div hpre, hpre.sharedBase]
    rfl
  · intro pc' a' bs' he'
    rcases Frame.fired (fun g hg => Thread.sound hpre hg) hX he' with
      ⟨σ, o, hσ', -⟩ | ⟨-, pc, f, h⟩
    swap
    · cases h
    rw [Frame.stateAt_succ he, hσ] at hσ'
    have hn : Thread.next L g s _ = some σ := hσ'
    cases σ with
    | none =>
      exfalso
      obtain ⟨j0, hj0, hc0, -⟩ := Thread.next_giveUp (L := L) (g := g) s _ hn
      rw [hs] at hj0
      cases hj0
      have hc1 : offsetLoads.contains (21 + j.val) = true := hc0
      rw [conv_no_offset j] at hc1
      cases hc1
    | some s' =>
      obtain ⟨hσ1, hstep⟩ := conversion_next hpre hX hg he hσ hI hn
      rcases hstep with hI' | ⟨hk1, -⟩
      · obtain ⟨pos', hr', hl', hd', hev'⟩ := event_at hpre hX hg he' hσ1 hI'
        obtain ⟨j', u', rfl, rfl⟩ := hev'.wr
        have hix : elemIx j'.val u' = elemIx j.val u := by
          simp only [done] at hd hd'
          omega
        rw [hix, block_div hpre, hpre.sharedBase]
        exact ⟨rfl, rfl⟩
      · exfalso
        have := elemIx_lt j.isLt hrd
        simp only [done, len] at hd hk1
        omega

/-- **The state before a store is the load of its element**: a state of the invariant at the
`j`-th store site is the successor of a followed state at the `j`-th load site. -/
theorem store_pred {k0 k : Nat} {s0 s : D} {j : Fin 10}
    (hσ0 : Frame.stateAt (code L) X g k0 = some (some s0)) (hin : In P X g k0 s0)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k0 k s)
    (hs : s.site = .store ⟨j.val, by omega⟩) :
    ∃ k1 d0, k = k1 + 1 ∧ Frame.stateAt (code L) X g k1 = some (some d0) ∧
      d0.site = .load ⟨21 + j.val, by omega⟩ := by
  obtain ⟨pos, hr, hl, hd, hlink⟩ := hI
  obtain ⟨u, rfl⟩ := pos_of_store hr hs
  obtain ⟨bs, v, y, hk, hget, -⟩ := hlink
  have hix := elemIx_lt j.isLt (st_round hr.pos)
  simp only [done] at hd
  obtain ⟨d0, hσ1⟩ := followed_of_le hσ (Nat.sub_le k 1)
  have hlen : k - 1 < (X.tr g).length := (List.getElem?_eq_some_iff.mp hget).1
  rcases conversion_inv hpre hX hg hσ0 hin (by omega) hlen hσ1 with hI1 | ⟨hle, -⟩
  · obtain ⟨pos1, hr1, -, -, hev1⟩ := event_at hpre hX hg hget hσ1 hI1
    obtain ⟨j', u', rfl, hpc, -⟩ := hev1.rd
    obtain rfl : j = j' := load_pc_inj j j' hpc
    exact ⟨k - 1, d0, by omega, hσ1, hr1.site⟩
  · exfalso
    simp only [len] at hle
    omega

/-- **`ConvRef.store` for a state of the phase**: a write event has three `bar.sync 0` before
it and is the event after a followed state at a load site. -/
theorem conv_store {k0 k pc : Nat} {s0 s : D} {a : Acc} {bs : List Byte}
    (hσ0 : Frame.stateAt (code L) X g k0 = some (some s0)) (hin : In P X g k0 s0)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k0 k s)
    (he : X.get (g, k) = some ⟨pc, .wr a bs⟩) :
    bar0Before X (g, k) = 3 ∧ ∃ k1 d, ∃ j : Fin 10, k = k1 + 1 ∧
      Frame.stateAt (code L) X g k1 = some (some d) ∧
      d.site = .load ⟨21 + j.val, by omega⟩ := by
  obtain ⟨pos, hr, hl, -, hev⟩ := event_at hpre hX hg he hσ hI
  obtain ⟨j, u, rfl, -⟩ := hev.wr
  have hbar : bar0Before X (g, k) = 3 := by
    have h1 : bar0Before X (g, k) = (Startup.ledOf ((X.tr g).take k)).bars := rfl
    rw [h1, hl]
    rfl
  obtain ⟨k1, d0, h1, h2, h3⟩ := store_pred hpre hX hg hσ0 hin hσ hI (j := j) hr.site
  exact ⟨hbar, k1, d0, j, h1, h2, h3⟩

/-- **`StoreCtl.conv` for a state of the phase** (the control half of a conversion store): a
state at the `j`-th store site is the successor of a followed state at the `j`-th load site,
and if the register it stores converts to a 16-bit value, the event is the write of that
value's bytes: the address does not fault. (`nrReg j` is the register `%rs(7 + j)`.) -/
theorem store_ctl {k0 k : Nat} {s0 s : D} {e : Event} (j : Fin 10)
    (hσ0 : Frame.stateAt (code L) X g k0 = some (some s0)) (hin : In P X g k0 s0)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k0 k s)
    (hs : s.site = .store ⟨j.val, by omega⟩) (he : X.get (g, k) = some e) :
    (∃ k1 d0, k = k1 + 1 ∧ Frame.stateAt (code L) X g k1 = some (some d0) ∧
      d0.site = .load ⟨21 + j.val, by omega⟩) ∧
    ∀ v', storeValue 16 (s.x (nrReg j.val)) = .ok v' →
      ∃ a, e = ⟨s.site.pc, .wr a v'.toBytes⟩ := by
  refine ⟨store_pred hpre hX hg hσ0 hin hσ hI hs, fun v' hv' => ?_⟩
  obtain ⟨pos, hr, -, -, hev⟩ := event_at hpre hX hg he hσ hI
  obtain ⟨u, rfl⟩ := pos_of_store hr hs
  rcases hev with ⟨v0, hv0, rfl⟩ | ⟨f, hf, -⟩
  · obtain rfl : v0 = v' := Except.ok.inj (hv0.symm.trans hv')
    exact ⟨_, by rw [hr.site]⟩
  · rw [hv'] at hf
    cases hf

/-! ### Undefined behaviour, and the counts the phase does not change -/

/-- **An undefined-behaviour event of the phase** is the event of a store whose register does
not convert to 16 bits (a data fault: the value layer excludes it). Loads, fences and barriers
of the phase are never undefined behaviour. -/
theorem ub_conversion {k0 k pc : Nat} {f : Fault} {s : D}
    (he : X.get (g, k) = some ⟨pc, .ub f⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k0 k s) :
    ∃ j : Fin 10, s.site = .store ⟨j.val, by omega⟩ ∧
      storeValue 16 (s.x (nrReg j.val)) = .error f := by
  obtain ⟨pos, hr, -, -, hev⟩ := event_at hpre hX hg he hσ hI
  cases pos with
  | fence => cases hev
  | ld j u =>
    obtain ⟨bs, -, h⟩ := hev
    cases h
  | st j u =>
    rcases hev with ⟨v', -, h⟩ | ⟨f', hf, h⟩
    · cases h
    · cases h
      exact ⟨j, hr.site, hf⟩
  | bar j => cases hev

/-- **Count transport through the phase**: a class of events that contains none of the kinds
of the phase's events (reads, writes, the proxy fence, `bar.sync 0`, undefined behaviour) has
the same count before any followed state of the phase, up to the exit, as at the entry. -/
theorem count_conversion (c : Event → Bool) (hc : ∀ e, PhaseKind e → c e = false)
    {k0 k : Nat} {s0 s : D} (hσ0 : Frame.stateAt (code L) X g k0 = some (some s0))
    (hin : In P X g k0 s0) (hk0 : k0 ≤ k) (hkl : k ≤ k0 + len g)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    ((X.tr g).take k).countP c = ((X.tr g).take k0).countP c := by
  refine countP_take_eq c hk0 fun i e hji hik he => ?_
  obtain ⟨d, hσi⟩ := followed_of_le hσ (show i ≤ k by omega)
  have hlen : i < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  rcases conversion_inv hpre hX hg hσ0 hin hji hlen hσi with hI | ⟨hle, -⟩
  · obtain ⟨pos, -, -, -, hev⟩ := event_at hpre hX hg he hσi hI
    exact hc e hev.phaseKind
  · omega

/-! ### Coverage: a thread that left the phase has converted all its elements -/

/-- **The events of a thread that left the phase.** For a thread that entered the phase before
its event `k0` and has left it, and for each `i` below the number of its elements: event
`k0 + 1 + 2 i` is the read of the four bytes at the swizzled address of its `i`-th element, and
event `k0 + 2 + 2 i` is the write of the two bytes of that element's slot of `state_acc`.
(With `slot_cover`: every slot of the block has a write by its owner before the owner's fourth
`bar.sync 0`.) -/
theorem conv_cover {k0 k : Nat} {s0 : D}
    (hσ0 : Frame.stateAt (code L) X g k0 = some (some s0)) (hin : In P X g k0 s0)
    (hleft : Left P X g L k0 k) (hk : k < (X.tr g).length) {i : Nat} (hi : i < 2 * pairs g) :
    (∃ pc bs, X.get (g, k0 + (1 + 2 * i)) = some ⟨pc,
      .rd { loc := ⟨.shared, cta g, rdAddr P (slotOf g i)⟩, size := 4 } bs⟩) ∧
    ∃ pc bs, X.get (g, k0 + (2 + 2 * i)) = some ⟨pc,
      .wr { loc := ⟨.shared, cta g, wrAddr P (slotOf g i)⟩, size := 2 } bs⟩ := by
  obtain ⟨hle, s1, hσ1, -⟩ := hleft
  have key : ∀ n, n < len g → ∃ d e, Frame.stateAt (code L) X g (k0 + n) = some (some d) ∧
      X.get (g, k0 + n) = some e ∧ Inv P X g k0 (k0 + n) d := by
    intro n hn
    obtain ⟨d, hd⟩ := followed_of_le hσ1 (show k0 + n ≤ k0 + len g by omega)
    have hl : k0 + n < (X.tr g).length := by omega
    obtain ⟨e, he⟩ : ∃ e, (X.tr g)[k0 + n]? = some e := ⟨_, List.getElem?_eq_getElem hl⟩
    rcases conversion_inv hpre hX hg hσ0 hin (Nat.le_add_right _ _) hl hd with hI | ⟨h, -⟩
    · exact ⟨d, e, hd, he, hI⟩
    · omega
  have hlen : len g = 3 + 4 * pairs g := rfl
  constructor
  · obtain ⟨d, e, hd, he, hI⟩ := key (1 + 2 * i) (by omega)
    obtain ⟨pos, hr, -, hdone, hev⟩ := event_at hpre hX hg he hd hI
    cases pos with
    | fence => simp only [done] at hdone; omega
    | ld j u =>
      simp only [done] at hdone
      obtain ⟨bs, -, rfl⟩ := hev
      have hix : elemIx j.val u = i := by omega
      rw [hix] at he
      exact ⟨_, bs, he⟩
    | st j u => simp only [done] at hdone; omega
    | bar j => simp only [done] at hdone; omega
  · obtain ⟨d, e, hd, he, hI⟩ := key (2 + 2 * i) (by omega)
    obtain ⟨pos, hr, -, hdone, hev⟩ := event_at hpre hX hg he hd hI
    cases pos with
    | fence => simp only [done] at hdone; omega
    | ld j u => simp only [done] at hdone; omega
    | st j u =>
      simp only [done] at hdone
      have hix : elemIx j.val u = i := by omega
      rcases hev with ⟨v', -, rfl⟩ | ⟨f, -, rfl⟩
      · rw [hix] at he
        exact ⟨_, _, he⟩
      · exfalso
        obtain ⟨e', he'⟩ : ∃ e', (X.tr g)[k0 + (2 + 2 * i) + 1]? = some e' :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        have := Ref.le_ub_index hX he he'
        omega
    | bar j =>
      have := j.isLt
      simp only [done] at hdone
      omega

/-! ### Progress and the bound -/

/-- **`RefProgress.barStep` for the two barriers of the phase** (instructions 620 and 621): a
barrier event is a `bar.sync 0`, fired at sub-step 0, and the next state is at a later
instruction. -/
theorem barStep_conversion {k0 k pc bid : Nat} {cnt : Option Nat} {m : BarMode} {s s' : D}
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k0 k s)
    (he : X.get (g, k) = some ⟨pc, .bar bid cnt m⟩)
    (hσ' : Frame.stateAt (code L) X g (k + 1) = some (some s')) :
    s.site.sub = 0 ∧ s.site.pc < s'.site.pc ∧ bid = 0 := by
  obtain ⟨pos, hr, -, -, hev⟩ := event_at hpre hX hg he hσ hI
  obtain ⟨j, rfl⟩ := hev.bar
  have hid : bid = 0 := by
    cases hev
    rfl
  have hn : Thread.next L g s ⟨pc, .bar bid cnt m⟩ = some (some s') := by
    rw [Frame.stateAt_succ he, hσ] at hσ'
    exact hσ'
  obtain ⟨site, w, p, x⟩ := s
  obtain rfl : site = (Pos.bar j).site := hr.site
  fin_cases j
  · have h1 := (Thread.next_bar_3 w p x _).symm.trans hn
    obtain rfl := Option.some.inj (Option.some.inj h1)
    exact ⟨rfl, (show (Site.bar 3).pc < (Site.bar 4).pc by decide), hid⟩
  · obtain ⟨d0, h1, hE⟩ := st_bar_1 hpre hg hr
    have h2 := ((Thread.next_bar_4 w p x _).symm.trans hn).symm.trans h1
    obtain rfl := Option.some.inj (Option.some.inj h2)
    refine ⟨rfl, ?_, hid⟩
    rw [hE.site]
    split_ifs
    · exact (show (Site.bar 4).pc < (Site.load 31).pc by decide)
    · exact (show (Site.bar 4).pc < (Site.fenceProxy 1).pc by decide)

end

/-! ### The events of the phase behind and ahead of a state, as functions of the state -/

/-- **`RefProgress.bar0` for the Conversion phase**: the number of `bar.sync 0` before a state
is the number of `bar.sync 0` instructions before its instruction. -/
theorem bar0_conversion {k0 k : Nat} {s : D} (hI : Inv P X g k0 k s) :
    ((X.tr g).take k).countP (Execution.isBarId 0) =
      (bar0Pcs.filter (· < s.site.pc)).length := by
  obtain ⟨pos, hr, hl, -⟩ := hI
  have h1 : ((X.tr g).take k).countP (Execution.isBarId 0) = (led g pos).bars :=
    congrArg Startup.Led.bars hl
  rw [h1, hr.site]
  cases pos with
  | fence => rfl
  | ld j u => fin_cases j <;> rfl
  | st j u => fin_cases j <;> rfl
  | bar j => fin_cases j <;> rfl

/-- The ordinal of the first pair of the current round, read off the pair-index register
`%r1795`. -/
@[expose]
def uOf (g : Nat) (d : D) : Nat := ((d.w 2101).toNat - warp g) / 6

/-- **The number of events of the phase behind a state**, as a function of the state (its site
and, at a load or a store, the pair-index register). -/
@[expose]
def doneOf (g : Nat) (d : D) : Nat :=
  match d.site with
  | .load j => 1 + 2 * elemIx (j.val - 21) (uOf g d)
  | .store j => 2 + 2 * elemIx j.val (uOf g d)
  | .bar j => 1 + 4 * pairs g + (j.val - 3)
  | _ => 0

/-- **The number of events of the phase ahead of a state** (to the phase's exit). -/
@[expose]
def leftOf (g : Nat) (d : D) : Nat := len g - doneOf g d

theorem ld_idx {j : Fin 10} {u : Nat} {d : D} (h : AtPos P g (.ld j u) d) :
    d.w 2101 = W (pairIx g u) := by
  fin_cases j <;> first | exact h.2.1.2.2.2 | exact h.2.1.2

theorem st_idx {j : Fin 10} {u : Nat} {d : D} (h : AtPos P g (.st j u) d) :
    d.w 2101 = W (pairIx g u) := by
  fin_cases j <;> first | exact h.2.1.2.2.2 | exact h.2.1.2

theorem uOf_eq {u : Nat} {d : D} (hw : d.w 2101 = W (pairIx g u)) (hu : u < 2 ^ 32) :
    uOf g d = u := by
  have hwp := warp_lt g
  unfold uOf
  rw [hw, toNat_W (by unfold pairIx; omega)]
  unfold pairIx
  omega

/-- At a state of the invariant the function of the state is the position's count. -/
theorem doneOf_eq {pos : Pos} {d : D} (hr : RefAt P g pos d) : doneOf g d = done g pos := by
  unfold doneOf
  rw [hr.site]
  cases pos with
  | fence => rfl
  | ld j u =>
    have hlt := round_lt j.isLt (ld_round hr.pos)
    have hu := uOf_eq (ld_idx hr.pos) (by unfold pairs head at hlt; split_ifs at hlt <;> omega)
    show 1 + 2 * elemIx (21 + j.val - 21) (uOf g d) = 1 + 2 * elemIx j.val u
    rw [Nat.add_sub_cancel_left, hu]
  | st j u =>
    have hlt := round_lt j.isLt (st_round hr.pos)
    have hu := uOf_eq (st_idx hr.pos) (by unfold pairs head at hlt; split_ifs at hlt <;> omega)
    show 2 + 2 * elemIx j.val (uOf g d) = 2 + 2 * elemIx j.val u
    rw [hu]
  | bar j =>
    show 1 + 4 * pairs g + (3 + j.val - 3) = 1 + 4 * pairs g + j.val
    rw [Nat.add_sub_cancel_left]

theorem done_lt {pos : Pos} {d : D} (hr : RefAt P g pos d) : done g pos < len g := by
  cases pos with
  | fence => simp only [done, len]; omega
  | ld j u =>
    have := elemIx_lt j.isLt (ld_round hr.pos)
    simp only [done, len]
    omega
  | st j u =>
    have := elemIx_lt j.isLt (st_round hr.pos)
    simp only [done, len]
    omega
  | bar j =>
    have := j.isLt
    simp only [done, len]
    omega

/-- **The position in the phase is a function of the state**: a state of the invariant before
event `k` has `doneOf g d` events of the phase behind it, fewer than the phase has. -/
theorem done_state {k0 k : Nat} {d : D} (hI : Inv P X g k0 k d) :
    k = k0 + doneOf g d ∧ doneOf g d < len g := by
  obtain ⟨pos, hr, -, hd, -⟩ := hI
  rw [doneOf_eq hr]
  exact ⟨hd, done_lt hr⟩

/-- **`RefProgress.left_dec` for the Conversion phase**: a step from a state of the invariant
leads to a state of the invariant with one event less ahead, or to the exit of the phase from
a state with one event ahead. -/
theorem left_dec_conversion (hpre : Pre P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hg : g < L.threads) {k0 k : Nat}
    {s s' : D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k0 k s)
    (hn : Thread.next L g s e = some (some s')) :
    (Inv P X g k0 (k + 1) s' ∧ leftOf g s' + 1 = leftOf g s) ∨
      (k + 1 = k0 + len g ∧ Out P X g (k + 1) s' ∧ leftOf g s = 1) := by
  obtain ⟨h1, h2⟩ := done_state hI
  rcases (conversion_next hpre hX hg he hσ hI hn).2 with hI' | ⟨hk, hout⟩
  · obtain ⟨h3, h4⟩ := done_state hI'
    refine .inl ⟨hI', ?_⟩
    unfold leftOf
    omega
  · refine .inr ⟨hk, hout, ?_⟩
    unfold leftOf
    omega

/-! ### One owner per slot -/

/-- **`StateAccFacts.owner` for the Conversion phase**: two accesses of one byte of
`state_acc`, each at a state of the invariant of its thread, belong to one thread (an element
has one converting thread, `convOwner`). -/
theorem stateAcc_owner (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    {h : Nat} (hg : g < L.threads) (hh : h < L.threads) {k0 k k0' k' c : Nat} {s s' : D}
    {a b : Acc} {w w' : Bool} {l : PTX.Loc}
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k0 k s)
    (hσ' : Frame.stateAt (code L) X h k' = some (some s')) (hI' : Inv P X h k0' k' s')
    (ha : X.Access (g, k) a w) (hb : X.Access (h, k') b w') (hca : a.Covers l)
    (hcb : b.Covers l) (hl : InStateAcc L c l) : g = h := by
  obtain ⟨-, -, -, -, el, hel, ho, rfl⟩ := stateAcc_phase hpre hX hg hσ hI ha hca hl
  obtain ⟨-, -, -, -, el', hel', ho', rfl⟩ := stateAcc_phase hpre hX hh hσ' hI' hb hcb hl
  obtain ⟨-, a2, a3, a4⟩ := hca
  obtain ⟨-, b2, b3, b4⟩ := hcb
  simp only [wrAddr] at a3 a4 b3 b4
  have he : el = el' := by omega
  subst he
  have hc : cta g = cta h := a2.symm.trans b2
  have ht : tid g = tid h := ho.symm.trans ho'
  unfold cta at hc
  unfold tid at ht
  omega

/-! ### Classes of events the phase does not make

For `count_conversion`: the phase makes no successful poll, no arrival on an mbarrier, no
tensor load issue, no matrix event, no arrival at a named barrier other than barrier 0, no
tensor store, no group commit and no shuffle. -/

theorem class_okPoll (m : PTX.Loc) : ∀ e, PhaseKind e → okPoll m e = false := by phase_class

theorem class_arrivesOn (m : PTX.Loc) : ∀ e, PhaseKind e → arrivesOn m e = false := by
  phase_class

theorem class_issuesTo (m : PTX.Loc) : ∀ e, PhaseKind e → issuesTo m e = false := by
  phase_class

theorem class_isMatrix : ∀ e, PhaseKind e → isMatrix e = false := by phase_class

theorem class_isBar8 : ∀ e, PhaseKind e → Execution.isBarId 8 e = false := by phase_class

theorem class_isTensorStore : ∀ e, PhaseKind e → isTensorStore e = false := by phase_class

theorem class_isCommit : ∀ e, PhaseKind e → isCommit e = false := by phase_class

theorem class_isShfl : ∀ e, PhaseKind e → Execution.isShfl e = false := by phase_class

/-- The swizzle of this phase is the reference layer's `swzAbs` (and the value layer's
`swzAddr`), by definition. -/
theorem swzN_eq_swzAbs : swzN = Ref.swzAbs := rfl

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Conversion

end
end

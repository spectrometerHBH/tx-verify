-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashKdaFwd.Proof.Ref.ParamNamesLaunch
public import Kernels.FlashKdaFwd.Proof.Ref.ParamBridge
public import Lemmas.V5.Progress.Warp
public import Kernels.FlashKdaFwd.Proof.Ref.StartupTransitions

/-! # Startup invariant and local transition proofs -/

section

public section

/-! # The reference invariant of the startup phase (instructions 0 to 387): statement

The startup phase of every thread: the role flags, three shuffles of the warp index and five
elections, the initialization of the ten pipeline mbarriers by the elected lane of warp 0
(before the first and the second `bar.sync 0`), the scan of the offsets array `cu_seqlens`
(21 loads) that computes the sequence's length, its number of tiles and its first tile, the
one-shot load of the initial state by the elected lane of warp 4 (an mbarrier initialization,
an arrival expecting 65536 bytes and 16 asynchronous loads, before the third `bar.sync 0`), and
the poll of that mbarrier by every thread. The phase ends when a thread's poll succeeds: its
next site is the proxy fence at instruction 387 (`Exit`).

**Form of the invariant.** A *position* (`Pos`) is a site of the phase. `AtPos P g pos d` states
the closed forms of the registers that matter at that site, over the launch, the thread index
and, at the sites of the scan loop, a ghost number `j` (the sequence index the loop has
reached). `RefAt P g pos d` adds the site of the state and the facts that hold from the entry on
(`Base`). `Led` is the ledger of a position: how many events of five classes the thread has
performed before it (`bar.sync 0`, mbarrier initializations, arrivals, asynchronous load
issues, successful polls, shuffles), a function of the position and of the thread's role.
`Inv` puts the
three together for a trace position `k`.

Abbreviations: `S` is the shared base `P.sharedBase`, `B` the address of the offsets array,
`s = seqOf P g` the sequence and `h = headOf P g` the head of the thread's block, `cu i` entry
`i` of the offsets array (the first token of sequence `i`), `ft i` the number of tiles of the
sequences before `i`. `W n` is the 64-bit word of the number `n`. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section

/-- Entry `i` of the offsets array: the first token of sequence `i`. -/
abbrev cu (P : Params) (i : Nat) : Nat := firstToken P.length i
/-- The number of tiles of the sequences before `i` (the kernel's `tile_base` for `i`). -/
abbrev ft (P : Params) (i : Nat) : Nat := firstTile P.length i

/-! ### Positions -/

/-- The sites of the startup phase. -/
inductive Pos where
  | elect (j : Fin 5)
  | shfl (j : Fin 3)
  | init (j : Fin 11)
  | fence (j : Fin 3)
  | bar (j : Fin 3)
  | load (j : Fin 21)
  | arrive
  | copy (j : Fin 16)
  | wait
@[expose] section
deriving instance DecidableEq for Pos
end

/-- The site of a position. -/
@[expose]
def Pos.site : Pos → Site
  | .elect j => .elect j
  | .shfl j => .shfl j
  | .init j => .mbarInit j
  | .fence j => .fenceMbarInit j
  | .bar j => .bar ⟨j.val, by omega⟩
  | .load j => .load ⟨j.val, by omega⟩
  | .arrive => .mbarArrive 0
  | .copy j => .tensorCopy ⟨j.val, by omega⟩
  | .wait => .mbarWait 0

/-! ### Facts -/

/-- **Facts that hold from the entry on**: the thread index, the warp index and the pointer
to the offsets array (registers `%r1`, `%r2`, `%rd1`). -/
structure Base (P : Params) (g : Nat) (d : D) : Prop where
  tid : d.w 307 = W (tid g)
  warp : d.w 308 = W (warp g)
  offs : d.w 2247 = W P.offsetsBase

/-- The six role flags `%p83` to `%p88` of a predicate file. -/
@[expose]
def flagsOf (p : Nat → Bool) : Bool × Bool × Bool × Bool × Bool × Bool :=
  (p 83, p 84, p 85, p 86, p 87, p 88)

/-- The role flags of a thread by its class: compute (`tid < 128`), load warp
(`128 ≤ tid < 160`, where `%p88` says "this lane is not the elected one"), store warp. -/
@[expose]
def roleFlags (g : Nat) : Bool × Bool × Bool × Bool × Bool × Bool :=
  if tid g < 128 then (false, false, false, true, true, true)
  else if tid g < 160 then (true, true, false, false, false, decide (lane g ≠ 0))
  else (true, false, true, false, true, true)

/-- **The role flags** `%p83` to `%p88`, set at the entry (and after the first election in the
load warp), hold the values of the thread's class. -/
@[expose]
def Flags (g : Nat) (p : Nat → Bool) : Prop := flagsOf p = roleFlags g

/-- The sequence and the head of the thread's block (registers `%r3`, `%r4`, from instruction
111 on). -/
@[expose]
def Cta (P : Params) (g : Nat) (d : D) : Prop :=
  d.w 309 = W (seqOf P g) ∧ d.w 310 = W (headOf P g)

/-- The two entries of the thread's own sequence, loaded at instructions 115 and 116
(registers `%rd2`, `%rd3`). -/
@[expose]
def Own (P : Params) (g : Nat) (d : D) : Prop :=
  d.w 2248 = W (cu P (seqOf P g)) ∧ d.w 2249 = W (cu P (seqOf P g + 1))

/-- **The results of the scan** (from instruction 312 on): the length of the sequence
(`%r8`), its number of tiles (`%r9`), its first tile (`%r1793`) and its first token (`%rd2`). -/
@[expose]
def Scan (P : Params) (g : Nat) (d : D) : Prop :=
  d.w 314 = W (P.length (seqOf P g)) ∧ d.w 315 = W (tiles (P.length (seqOf P g))) ∧
    d.w 2099 = W (ft P (seqOf P g)) ∧ d.w 2248 = W (cu P (seqOf P g))

/-- The 8-fold unrolled loop of the scan, at sequence index `j`: the loop variables `%r1791`
and the pointer `%rd20`, and the two words of the loop's bound (`%r5 = seq % 8`,
`%r6 = seq - seq % 8`). -/
@[expose]
def Loop8 (P : Params) (g : Nat) (d : D) (j : Nat) : Prop :=
  j % 8 = 0 ∧ j + 8 ≤ seqOf P g ∧ d.w 311 = W (seqOf P g % 8) ∧
    d.w 312 = W (seqOf P g - seqOf P g % 8) ∧ d.w 2097 = W j ∧
    d.w 2266 = W (P.offsetsBase + 8 * j)

/-- A site inside a block of the scan: the tile count of the sequences before `i` is in
register `acc`, and entry `i` in register `prev`. -/
@[expose]
def Mid (P : Params) (d : D) (prev acc i : Nat) : Prop :=
  d.w prev = W (cu P i) ∧ d.w acc = W (ft P i)

/-- The register that holds the destination address of the `j`-th load of the initial state
(`shared_mem + 32768 + 4096 j`). -/
@[expose]
def copyDst (j : Nat) : Nat :=
  [498, 501, 503, 505, 507, 509, 511, 513, 515, 517, 519, 521, 523, 525, 527, 529].getD j 0

/-- The register that holds the first coordinate `8 j` of the `j`-th load of the initial
state (for `j = 0` the register of the constant 0). -/
@[expose]
def copyCoord (j : Nat) : Nat :=
  [499, 502, 504, 506, 508, 510, 512, 514, 516, 518, 520, 522, 524, 526, 528, 530].getD j 0

/-- **The registers at a position.** -/
@[expose]
def AtPos (P : Params) (g : Nat) : Pos → D → Prop
  | .elect j, d =>
    match j.val with
    | 0 => warp g = 4 ∧ d.w 331 = i32 (-1) ∧ d.w 330 = W 0
    | 1 => Flags g d.p ∧ d.w 334 = i32 (-1)
    | 2 => Flags g d.p ∧ warp g = 0 ∧ d.w 339 = i32 (-1) ∧ d.w 338 = W 0
    | 3 => Flags g d.p ∧ d.w 352 = W 0 ∧ warp g = 0 ∧ d.w 356 = i32 (-1) ∧ d.w 355 = W 0
    | _ => Flags g d.p ∧ d.w 352 = W 0 ∧ Scan P g d ∧ Cta P g d ∧ d.w 487 = i32 (-1) ∧
      d.w 486 = W 0
  | .shfl j, d =>
    match j.val with
    | 2 => Flags g d.p ∧ d.w 352 = W 0
    | _ => Flags g d.p
  | .init j, d =>
    let S := P.sharedBase
    match j.val with
    | 0 => Flags g d.p ∧ tid g = 0 ∧ d.w 348 = W S ∧ d.w 341 = W (S + 98304) ∧ d.w 340 = W 1
    | 1 => Flags g d.p ∧ tid g = 0 ∧ d.w 348 = W S ∧ d.w 343 = W (S + 98328) ∧
      d.w 342 = W 128 ∧ d.w 340 = W 1
    | 2 => Flags g d.p ∧ tid g = 0 ∧ d.w 348 = W S ∧ d.w 344 = W (S + 98312) ∧
      d.w 340 = W 1 ∧ d.w 342 = W 128
    | 3 => Flags g d.p ∧ tid g = 0 ∧ d.w 348 = W S ∧ d.w 345 = W (S + 98336) ∧
      d.w 342 = W 128 ∧ d.w 340 = W 1
    | 4 => Flags g d.p ∧ tid g = 0 ∧ d.w 348 = W S ∧ d.w 346 = W (S + 98320) ∧
      d.w 340 = W 1 ∧ d.w 342 = W 128
    | 5 => Flags g d.p ∧ tid g = 0 ∧ d.w 347 = W (S + 98344) ∧ d.w 342 = W 128
    | 6 => Flags g d.p ∧ d.w 352 = W 0 ∧ tid g = 0 ∧ d.w 363 = W S ∧
      d.w 358 = W (S + 98352) ∧ d.w 357 = W 128
    | 7 => Flags g d.p ∧ d.w 352 = W 0 ∧ tid g = 0 ∧ d.w 363 = W S ∧
      d.w 360 = W (S + 98368) ∧ d.w 359 = W 1 ∧ d.w 357 = W 128
    | 8 => Flags g d.p ∧ d.w 352 = W 0 ∧ tid g = 0 ∧ d.w 363 = W S ∧
      d.w 361 = W (S + 98360) ∧ d.w 357 = W 128 ∧ d.w 359 = W 1
    | 9 => Flags g d.p ∧ d.w 352 = W 0 ∧ tid g = 0 ∧ d.w 362 = W (S + 98376) ∧ d.w 359 = W 1
    | _ => Flags g d.p ∧ d.w 352 = W 0 ∧ Scan P g d ∧ Cta P g d ∧ tid g = 128 ∧
      d.w 486 = W 1 ∧ d.w 531 = W S ∧ d.w 2093 = W P.heads ∧ d.w 496 = W (S + 98384) ∧
      d.w 495 = W 1
  | .fence j, d =>
    match j.val with
    | 0 => Flags g d.p
    | 1 => Flags g d.p ∧ d.w 352 = W 0
    | _ => Flags g d.p ∧ d.w 352 = W 0 ∧ Scan P g d ∧ Cta P g d ∧ tid g = 128 ∧
      d.w 486 = W 1 ∧ d.w 531 = W P.sharedBase ∧ d.w 2093 = W P.heads ∧
      d.w 496 = W (P.sharedBase + 98384)
  | .bar j, d =>
    match j.val with
    | 0 => Flags g d.p
    | 1 => Flags g d.p ∧ d.w 352 = W 0
    | _ => Flags g d.p ∧ d.w 352 = W 0 ∧ Scan P g d ∧
      d.w 486 = W (if lane g = 0 then 1 else 0)
  | .arrive, d =>
    Flags g d.p ∧ d.w 352 = W 0 ∧ Scan P g d ∧ Cta P g d ∧ tid g = 128 ∧ d.w 486 = W 1 ∧
      d.w 531 = W P.sharedBase ∧ d.w 2093 = W P.heads ∧ d.w 496 = W (P.sharedBase + 98384) ∧
      d.w 497 = W 65536
  | .copy j, d =>
    Flags g d.p ∧ d.w 352 = W 0 ∧ Scan P g d ∧ tid g = 128 ∧ d.w 486 = W 1 ∧
      d.w 531 = W P.sharedBase ∧ d.w 496 = W (P.sharedBase + 98384) ∧ d.w 499 = W 0 ∧
      d.w 500 = W (P.heads * seqOf P g + headOf P g) ∧
      d.w (copyDst j.val) = W (P.sharedBase + (32768 + 4096 * j.val)) ∧
      d.w (copyCoord j.val) = W (8 * j.val)
  | .wait, d =>
    Flags g d.p ∧ d.w 352 = W 0 ∧ Scan P g d ∧ d.w 486 = W (if lane g = 0 then 1 else 0) ∧
      d.w 532 = W (P.sharedBase + 98384) ∧ d.w 533 = W 0 ∧ d.w 534 = W 10000000
  | .load j, d =>
    let B := P.offsetsBase
    let s := seqOf P g
    Flags g d.p ∧ d.w 352 = W 0 ∧ Cta P g d ∧
    match j.val with
    | 0 => d.w 2264 = W (B + 8 * s)
    | 1 => d.w 2264 = W (B + 8 * s) ∧ d.w 2248 = W (cu P s)
    | 2 => Own P g d ∧ 8 ≤ s ∧ d.w 311 = W (s % 8) ∧ d.w 312 = W (s - s % 8) ∧ d.w 2099 = W 0
    | 3 => Own P g d ∧ ∃ i, Loop8 P g d i ∧ d.w 2098 = W i ∧ d.w 2099 = W (ft P i) ∧
      d.w 3412 = W (cu P i)
    | 4 => Own P g d ∧ ∃ i, Loop8 P g d i ∧ d.w 2098 = W i ∧ Mid P d 364 372 (i + 1)
    | 5 => Own P g d ∧ ∃ i, Loop8 P g d i ∧ d.w 2098 = W i ∧ Mid P d 373 380 (i + 2)
    | 6 => Own P g d ∧ ∃ i, Loop8 P g d i ∧ d.w 2098 = W i ∧ Mid P d 381 388 (i + 3)
    | 7 => Own P g d ∧ ∃ i, Loop8 P g d i ∧ d.w 2098 = W i ∧ Mid P d 389 396 (i + 4)
    | 8 => Own P g d ∧ ∃ i, Loop8 P g d i ∧ d.w 2098 = W i ∧ Mid P d 397 404 (i + 5)
    | 9 => Own P g d ∧ ∃ i, Loop8 P g d i ∧ d.w 2098 = W i ∧ Mid P d 405 412 (i + 6)
    | 10 => Own P g d ∧ ∃ i, Loop8 P g d i ∧ d.w 2098 = W (i + 8) ∧ Mid P d 413 420 (i + 7)
    -- the block of four: `i = s - s % 8`, entered when `4 ≤ s % 8`
    | 11 => Own P g d ∧ 4 ≤ s % 8 ∧ d.w 313 = W (s % 4) ∧ d.w 2275 = W (B + 8 * (s - s % 8)) ∧
      d.w 2098 = W (s - s % 8) ∧ d.w 2099 = W (ft P (s - s % 8))
    | 12 => Own P g d ∧ 4 ≤ s % 8 ∧ d.w 313 = W (s % 4) ∧ d.w 2275 = W (B + 8 * (s - s % 8)) ∧
      d.w 2098 = W (s - s % 8) ∧ d.w 2099 = W (ft P (s - s % 8)) ∧
      d.w 2276 = W (cu P (s - s % 8 + 1))
    | 13 => Own P g d ∧ 4 ≤ s % 8 ∧ d.w 313 = W (s % 4) ∧ d.w 2275 = W (B + 8 * (s - s % 8)) ∧
      d.w 2098 = W (s - s % 8) ∧ Mid P d 429 436 (s - s % 8 + 1)
    | 14 => Own P g d ∧ 4 ≤ s % 8 ∧ d.w 313 = W (s % 4) ∧ d.w 2275 = W (B + 8 * (s - s % 8)) ∧
      d.w 2098 = W (s - s % 8) ∧ Mid P d 437 444 (s - s % 8 + 2)
    | 15 => Own P g d ∧ 4 ≤ s % 8 ∧ d.w 313 = W (s % 4) ∧ d.w 2275 = W (B + 8 * (s - s % 8)) ∧
      d.w 2098 = W (s - s % 8 + 4) ∧ Mid P d 445 452 (s - s % 8 + 3)
    -- the single sequence left when `s % 4 = 1`
    | 16 => Own P g d ∧ s % 2 = 1 ∧ d.w 2286 = W (B + 8 * (s - 1)) ∧ d.w 2098 = W (s - 1) ∧
      d.w 2099 = W (ft P (s - 1))
    -- the block of two: `i = s - s % 4`, entered when `2 ≤ s % 4`
    | 17 => Own P g d ∧ 2 ≤ s % 4 ∧ d.w 2282 = W (B + 8 * (s - s % 4)) ∧
      d.w 2098 = W (s - s % 4) ∧ d.w 2099 = W (ft P (s - s % 4))
    | 18 => Own P g d ∧ 2 ≤ s % 4 ∧ d.w 2282 = W (B + 8 * (s - s % 4)) ∧
      d.w 2098 = W (s - s % 4) ∧ d.w 2099 = W (ft P (s - s % 4)) ∧
      d.w 2283 = W (cu P (s - s % 4 + 1))
    | 19 => Own P g d ∧ 2 ≤ s % 4 ∧ d.w 2282 = W (B + 8 * (s - s % 4)) ∧
      d.w 2098 = W (s - s % 4 + 2) ∧ Mid P d 461 468 (s - s % 4 + 1)
    | _ => Own P g d ∧ s % 2 = 1 ∧ d.w 2288 = W (B + 8 * (s - 1)) ∧
      d.w 2099 = W (ft P (s - 1)) ∧ d.w 3413 = W (cu P (s - 1))

/-- **The reference invariant of a state at a position.** -/
structure RefAt (P : Params) (g : Nat) (pos : Pos) (d : D) : Prop where
  site : d.site = pos.site
  base : Base P g d
  pos : AtPos P g pos d

/-- **The state at the exit of the phase**: the proxy fence at instruction 387, reached when
the thread's poll of the state barrier succeeded. These are the registers the later phases
read: the role flags, `%cluster_ctarank`, the results of the scan, and the flag of the election
at instruction 312 (`%r180`: 1 in lane 0 of each warp). -/
structure Exit (P : Params) (g : Nat) (d : D) : Prop where
  site : d.site = .fenceProxy 0
  base : Base P g d
  flags : Flags g d.p
  rank : d.w 352 = W 0
  scan : Scan P g d
  elected : d.w 486 = W (if lane g = 0 then 1 else 0)

/-! ### The ledger -/

/-- Counts of six classes of events. -/
structure Led where
  /-- `bar.sync 0` events. -/
  bars : Nat
  /-- `mbarrier.init` events. -/
  inits : Nat
  /-- `mbarrier.arrive` events. -/
  arrs : Nat
  /-- Asynchronous tensor load issues. -/
  issues : Nat
  /-- Successful polls of an mbarrier. -/
  polls : Nat
  /-- Shuffles. -/
  shfls : Nat
@[expose] section
deriving instance DecidableEq for Led
end

/-- Whether an event is an mbarrier initialization, an arrival, a tensor load issue, a
successful poll. -/
@[expose]
def isInit (e : Event) : Bool := match e.kind with | .mbInit .. => true | _ => false
@[expose]
def isArr (e : Event) : Bool := match e.kind with | .arrive .. => true | _ => false
@[expose]
def isIssue (e : Event) : Bool := match e.kind with | .tensorIssue .. => true | _ => false
@[expose]
def isOkPoll (e : Event) : Bool := match e.kind with | .wait _ _ true _ _ => true | _ => false

/-- The ledger of a list of events. -/
@[expose]
def ledOf (es : List Event) : Led :=
  ⟨es.countP (Execution.isBarId 0), es.countP isInit, es.countP isArr, es.countP isIssue,
    es.countP isOkPoll, es.countP Execution.isShfl⟩

/-- The ledger of one event. -/
@[expose]
def ledEv (e : Event) : Led :=
  ⟨if Execution.isBarId 0 e then 1 else 0, if isInit e then 1 else 0, if isArr e then 1 else 0,
    if isIssue e then 1 else 0, if isOkPoll e then 1 else 0,
    if Execution.isShfl e then 1 else 0⟩

instance : Add Led := ⟨fun a b =>
  ⟨a.bars + b.bars, a.inits + b.inits, a.arrs + b.arrs, a.issues + b.issues, a.polls + b.polls,
    a.shfls + b.shfls⟩⟩

theorem Led.add_def (a b : Led) : a + b =
    ⟨a.bars + b.bars, a.inits + b.inits, a.arrs + b.arrs, a.issues + b.issues,
      a.polls + b.polls, a.shfls + b.shfls⟩ := rfl

/-- **The ledger before a position**, by the thread's role: the init leader is thread 0 of its
block, the load leader thread 128. Every thread makes its three shuffles at the instructions
48, 55 and 87. -/
@[expose]
def led (g : Nat) : Pos → Led
  | .elect j => if j.val < 3 then ⟨0, 0, 0, 0, 0, j.val⟩
      else if j.val = 3 then ⟨1, if tid g = 0 then 6 else 0, 0, 0, 0, 3⟩
      else ⟨2, if tid g = 0 then 10 else 0, 0, 0, 0, 3⟩
  | .shfl j => if j.val < 2 then ⟨0, 0, 0, 0, 0, j.val⟩
      else ⟨1, if tid g = 0 then 6 else 0, 0, 0, 0, 2⟩
  | .init j => if j.val < 6 then ⟨0, j.val, 0, 0, 0, 2⟩
      else if j.val < 10 then ⟨1, j.val, 0, 0, 0, 3⟩ else ⟨2, 0, 0, 0, 0, 3⟩
  | .fence j => if j.val = 0 then ⟨0, if tid g = 0 then 6 else 0, 0, 0, 0, 2⟩
      else if j.val = 1 then ⟨1, if tid g = 0 then 10 else 0, 0, 0, 0, 3⟩
      else ⟨2, 1, 0, 0, 0, 3⟩
  | .bar j => if j.val = 0 then ⟨0, if tid g = 0 then 6 else 0, 0, 0, 0, 2⟩
      else if j.val = 1 then ⟨1, if tid g = 0 then 10 else 0, 0, 0, 0, 3⟩
      else ⟨2, if tid g = 0 then 10 else if tid g = 128 then 1 else 0,
        if tid g = 128 then 1 else 0, if tid g = 128 then 16 else 0, 0, 3⟩
  | .load _ => ⟨2, if tid g = 0 then 10 else 0, 0, 0, 0, 3⟩
  | .arrive => ⟨2, 1, 0, 0, 0, 3⟩
  | .copy j => ⟨2, 1, 1, j.val, 0, 3⟩
  | .wait => ⟨3, if tid g = 0 then 10 else if tid g = 128 then 1 else 0,
      if tid g = 128 then 1 else 0, if tid g = 128 then 16 else 0, 0, 3⟩

/-- The ledger at the exit. -/
@[expose]
def ledExit (g : Nat) : Led :=
  ⟨3, if tid g = 0 then 10 else if tid g = 128 then 1 else 0, if tid g = 128 then 1 else 0,
    if tid g = 128 then 16 else 0, 1, 3⟩

variable (P : Params) (L : Launch) (X : Execution) (g : Nat)

/-- **The invariant of the startup phase** before the thread's event `k`. -/
@[expose]
def Inv (k : Nat) (d : D) : Prop :=
  ∃ pos, RefAt P g pos d ∧ ledOf ((X.tr g).take k) = led g pos

/-- **The exit condition of the startup phase** before the thread's event `k`. -/
@[expose]
def Out (k : Nat) (d : D) : Prop :=
  Exit P g d ∧ ledOf ((X.tr g).take k) = ledExit g

/-- 1 in warp 0 (threads 0 to 31 of a block), 0 elsewhere. -/
@[expose]
def w0 (g : Nat) : Nat := if tid g < 32 then 1 else 0

/-- 1 in the load warp (threads 128 to 159 of a block), 0 elsewhere. -/
@[expose]
def w4 (g : Nat) : Nat := if 128 ≤ tid g ∧ tid g < 160 then 1 else 0

theorem w0_cases (g : Nat) : (tid g < 32 ∧ w0 g = 1) ∨ (¬ tid g < 32 ∧ w0 g = 0) := by
  unfold w0
  split_ifs with h
  · exact .inl ⟨h, rfl⟩
  · exact .inr ⟨h, rfl⟩

theorem w4_cases (g : Nat) :
    ((128 ≤ tid g ∧ tid g < 160) ∧ w4 g = 1) ∨ (¬ (128 ≤ tid g ∧ tid g < 160) ∧ w4 g = 0) := by
  unfold w4
  split_ifs with h
  · exact .inl ⟨h, rfl⟩
  · exact .inr ⟨h, rfl⟩

/-- **The elections a thread has made before a position.** -/
@[expose]
def elects (g : Nat) : Pos → Nat
  | .elect j =>
    match j.val with
    | 0 => 0
    | 1 => w4 g
    | 2 => w4 g + 1
    | 3 => w4 g + 1 + w0 g
    | _ => w4 g + 1 + 2 * w0 g
  | .shfl j =>
    match j.val with
    | 0 => w4 g
    | 1 => w4 g + 1
    | _ => w4 g + 1 + w0 g
  | .init j =>
    match j.val with
    | 0 | 1 | 2 | 3 | 4 | 5 => w4 g + 2
    | 6 | 7 | 8 | 9 => w4 g + 2 + w0 g
    | _ => w4 g + 2 + 2 * w0 g
  | .fence j =>
    match j.val with
    | 0 => w4 g + 1 + w0 g
    | 1 => w4 g + 1 + 2 * w0 g
    | _ => w4 g + 2 + 2 * w0 g
  | .bar j =>
    match j.val with
    | 0 => w4 g + 1 + w0 g
    | 1 => w4 g + 1 + 2 * w0 g
    | _ => w4 g + 2 + 2 * w0 g
  | .load _ => w4 g + 1 + 2 * w0 g
  | .arrive => w4 g + 2 + 2 * w0 g
  | .copy _ => w4 g + 2 + 2 * w0 g
  | .wait => w4 g + 2 + 2 * w0 g

/-- The elections a thread has made when it leaves the phase. -/
@[expose]
def electsExit (g : Nat) : Nat := w4 g + 2 + 2 * w0 g

/-- **The invariant with the count of warp collectives.** -/
@[expose]
def InvE (P : Params) (X : Execution) (g k : Nat) (d : D) : Prop :=
  ∃ pos, RefAt P g pos d ∧ ledOf ((X.tr g).take k) = led g pos ∧
    ((X.tr g).take k).countP V5.Progress.isWarpColl =
      (led g pos).shfls + elects g pos

/-- **The exit condition with the count of warp collectives.** -/
@[expose]
def OutE (P : Params) (X : Execution) (g k : Nat) (d : D) : Prop :=
  Out P X g k d ∧
    ((X.tr g).take k).countP V5.Progress.isWarpColl = 3 + electsExit g

theorem InvE.inv {P : Params} {X : Execution} {g k : Nat} {d : D} (h : InvE P X g k d) :
    Inv P X g k d :=
  let ⟨pos, h1, h2, _⟩ := h
  ⟨pos, h1, h2⟩

/-- The thread left the startup phase at or before its event `k`: the exit condition `Out` held
at an earlier position. -/
@[expose]
def Left (P : Params) (L : Launch) (X : Execution) (g k : Nat) : Prop :=
  ∃ j ≤ k, ∃ s0, Frame.stateAt (code L) X g j = some (some s0) ∧ Out P X g j s0

/-- **What the startup phase needs from the later phases** (for tracking only): a followed
state of a launched thread that has left the startup phase is at no site of the startup
phase. -/
@[expose]
def Later (P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ g k s, g < L.threads → Left P L X g k → Frame.stateAt (code L) X g k = some (some s) →
    ∀ pos : Pos, s.site ≠ pos.site

/-- The thread left the startup phase at or before its event `k`, with the count of its warp
collectives at the exit (`OutE`). -/
@[expose]
def LeftE (P : Params) (L : Launch) (X : Execution) (g k : Nat) : Prop :=
  ∃ j ≤ k, ∃ s0, Frame.stateAt (code L) X g j = some (some s0) ∧ OutE P X g j s0

theorem LeftE.left {P : Params} {L : Launch} {X : Execution} {g k : Nat} (h : LeftE P L X g k) :
    Left P L X g k :=
  let ⟨j, hj, s0, h1, h2⟩ := h
  ⟨j, hj, s0, h1, h2.1⟩

theorem Left.mono {P : Params} {L : Launch} {X : Execution} {g j k : Nat} (h : Left P L X g j)
    (hjk : j ≤ k) : Left P L X g k :=
  let ⟨i, hi, s0, h1, h2⟩ := h
  ⟨i, by omega, s0, h1, h2⟩

/-- **The first exit from the startup phase.** -/
@[expose]
def FirstOut (P : Params) (L : Launch) (X : Execution) (g j : Nat) : Prop :=
  ∃ s0, Frame.stateAt (code L) X g j = some (some s0) ∧ Out P X g j s0 ∧
    ∀ i < j, ∀ si, Frame.stateAt (code L) X g i = some (some si) → Inv P X g i si

theorem FirstOut.left {P : Params} {L : Launch} {X : Execution} {g j : Nat}
    (h : FirstOut P L X g j) : Left P L X g j :=
  let ⟨s0, h1, h2, _⟩ := h
  ⟨j, le_rfl, s0, h1, h2⟩

/-- 1 at an election position: the elections of the event fired there. -/
@[expose]
def elOf : Pos → Nat
  | .elect _ => 1
  | _ => 0

/-- The instruction index of a position (`pos.site.pc`, as a table of numbers). -/
@[expose]
def pcOf : Pos → Nat
  | .elect j => [32, 52, 61, 93, 312].getD j.val 0
  | .shfl j => [48, 55, 87].getD j.val 0
  | .init j => [69, 72, 74, 76, 78, 80, 101, 104, 106, 108, 324].getD j.val 0
  | .fence j => [81, 109, 325].getD j.val 0
  | .bar j => [85, 110, 379].getD j.val 0
  | .load j => [115, 116, 126, 131, 141, 150, 159, 168, 177, 186, 196, 215, 216, 226, 235, 245,
      260, 264, 265, 276, 291].getD j.val 0
  | .arrive => 327
  | .copy j => 333 + 3 * j.val
  | .wait => 384

/-- The sequences the scan's loop of eight still has to scan, seen from a position. -/
@[expose]
def loopOf (P : Params) (g : Nat) : Pos → (Nat → BitVec 64) → Nat
  | .load j, w =>
    match j.val with
    | 0 | 1 | 2 => seqOf P g - seqOf P g % 8
    | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => seqOf P g - seqOf P g % 8 - (w 2097).toNat
    | _ => 0
  | .elect j, _ =>
    match j.val with
    | 4 => 0
    | _ => seqOf P g - seqOf P g % 8
  | .shfl _, _ => seqOf P g - seqOf P g % 8
  | .init j, _ =>
    match j.val with
    | 10 => 0
    | _ => seqOf P g - seqOf P g % 8
  | .fence j, _ =>
    match j.val with
    | 2 => 0
    | _ => seqOf P g - seqOf P g % 8
  | .bar j, _ =>
    match j.val with
    | 2 => 0
    | _ => seqOf P g - seqOf P g % 8
  | .arrive, _ => 0
  | .copy _, _ => 0
  | .wait, _ => 0

/-- **The counted events a thread at a position still makes in the phase, at most.** -/
@[expose]
def leftP (P : Params) (g : Nat) (pos : Pos) (w : Nat → BitVec 64) : Nat :=
  (400 - pcOf pos) + 100 * loopOf P g pos w

/-- **A successor inside the phase**: the state `d'` is at a position with its invariant, and
that position's ledger is the ledger of `pos` plus `δ`. -/
@[expose]
def Succ (P : Params) (g : Nat) (pos : Pos) (w : Nat → BitVec 64) (δ : Led) (d' : D) :
    Prop :=
  ∃ pos', RefAt P g pos' d' ∧ led g pos' = led g pos + δ ∧
    elects g pos' = elects g pos + elOf pos ∧ leftP P g pos' d'.w + 1 ≤ leftP P g pos w

/-- **A load of the scan**: it reads entry `b + k` through the pointer register `ptr`, and the
transition `aft` on that entry keeps the invariant. -/
@[expose]
def LoadOK (P : Params) (g : Nat) (j : Fin 21) (ptr k : Nat) (w : Nat → BitVec 64)
    (aft : BitVec 64 → D) : Prop :=
  ∃ b, w ptr = W (P.offsetsBase + 8 * b) ∧ b + k ≤ P.sequences ∧
    Succ P g (.load j) w ⟨0, 0, 0, 0, 0, 0⟩ (aft (W (cu P (b + k))))

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup

end
end

section

public section

/-! # The arithmetic of the scan of the offsets array

The scan (instructions 113 to 311) computes, in signed 32-bit arithmetic on the low words of
the loaded 64-bit entries, the number of tiles of each sequence before the thread's own and
adds them up. This file has the closed forms the invariant needs, each proved once:

* `tile_word`: the five instructions `sub.s32`, `add.s32 15`, `shr.s32 31`, `shr.u32 28`,
  `add.s32`, `shr.s32 4` (a signed division by 16 that rounds towards zero) on two entries
  `a ≤ b` give `tiles (b - a) = (b - a + 15) / 16`;
* `cu_succ`, `ft_succ`, `cu_mono`, `cu_le`, `ft_le`: entry `i + 1` is entry `i` plus the
  length of sequence `i`, the tile counts add up, and under `Pre` every entry is at most
  `P.total` and every partial tile count at most `P.totalTiles` (both below `2 ^ 31`);
* `step_word`: one step of the sum, as the code computes it;
* `ptr_word`: the pointer `cu_seqlens + 8 * j` (`mul.wide.u32` and `add.s64`);
* `and7`, `and3`, `and1`, `and8`: the masks of the sequence index (`%r5 = seq & 7`,
  `%r7 = seq & 3`, `seq & 1`, `%r6 = seq & 0x7ffffff8`).

The bounds come from `Pre`: `tokensRange` (`P.total + 15 < 2 ^ 31`), `slotsRange` with
`headsPos` (`P.totalTiles < 2 ^ 31`), `tilesFit`, `offsetsRange`. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-- **The tile count of a sequence from its two entries**, as the code computes it. -/
theorem tile_word {a b : Nat} (hab : a ≤ b) (hb : b + 15 < 2 ^ 31) :
    shrs (add32 (addi (sub32 (W b) (W a)) 15)
      (shru (shrs (addi (sub32 (W b) (W a)) 15) 31) 28)) 4 = W (tiles (b - a)) := by
  have h1 : (b - a + 15) / 2147483648 = 0 := Nat.div_eq_of_lt (by omega)
  word_norm [h1]
  rfl

theorem cu_succ (P : Params) (i : Nat) : cu P (i + 1) = cu P i + P.length i := by
  simp [cu, firstToken, Finset.sum_range_succ]

theorem ft_succ (P : Params) (i : Nat) : ft P (i + 1) = ft P i + tiles (P.length i) := by
  simp [ft, firstTile, Finset.sum_range_succ]

theorem cu_mono (P : Params) {i j : Nat} (h : i ≤ j) : cu P i ≤ cu P j :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem ft_mono (P : Params) {i j : Nat} (h : i ≤ j) : ft P i ≤ ft P j :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- Every entry of the offsets array is at most the number of tokens. -/
theorem cu_le (P : Params) {i : Nat} (h : i ≤ P.sequences) : cu P i ≤ P.total := cu_mono P h

/-- The number of tokens, padded, fits a signed 32-bit number. -/
theorem total_lt (hpre : Pre P L mem0) : P.total + 15 < 2 ^ 31 := hpre.tokensRange

/-- The tile counts fit a signed 32-bit number. -/
theorem ft_lt (hpre : Pre P L mem0) {i : Nat} (h : i ≤ P.sequences) : ft P i < 2 ^ 31 := by
  have h1 := ft_mono P h
  have h2 := hpre.tilesFit
  have h3 := hpre.slotsRange
  have h4 := hpre.headsPos
  have h5 : P.totalTiles ≤ P.heads * P.totalTiles := Nat.le_mul_of_pos_left _ h4
  simp only [ft] at h1 ⊢
  omega

/-- The sequence index of the thread's block and its successor are entries of the array. -/
theorem seq_lt (hpre : Pre P L mem0) (g : Nat) : seqOf P g < P.sequences := seqOf_lt hpre g

/-- **One step of the sum**: with the tile count of the sequences before `i` in `acc`, the
code's sum over the entries `i` and `j = i + 1` is the tile count of the sequences before
`j`. -/
theorem step_word (hpre : Pre P L mem0) {i j : Nat} (hj : j = i + 1) (hi : i < P.sequences) :
    add32 (shrs (add32 (addi (sub32 (W (cu P j)) (W (cu P i))) 15)
      (shru (shrs (addi (sub32 (W (cu P j)) (W (cu P i))) 15) 31) 28)) 4) (W (ft P i)) =
      W (ft P j) := by
  subst hj
  have h1 := cu_le P (show i + 1 ≤ P.sequences by omega)
  have h2 := total_lt hpre
  have h3 := ft_lt hpre (show i + 1 ≤ P.sequences by omega)
  rw [tile_word (cu_mono P (Nat.le_add_right i 1)) (by omega), cu_succ, Nat.add_sub_cancel_left,
    ft_succ] at *
  rw [add32_W (by omega), Nat.add_comm]

/-- The length of the thread's sequence, from its two entries. -/
theorem len_word (hpre : Pre P L mem0) {i : Nat} (hi : i < P.sequences) :
    sub32 (W (cu P (i + 1))) (W (cu P i)) = W (P.length i) := by
  have h1 := cu_le P (show i + 1 ≤ P.sequences by omega)
  have h2 := total_lt hpre
  rw [sub32_W (cu_mono P (Nat.le_add_right i 1)) (by omega), cu_succ, Nat.add_sub_cancel_left]

/-- The number of tiles of the thread's sequence, as the code computes it from the length. -/
theorem tiles_word (hpre : Pre P L mem0) {i : Nat} (hi : i < P.sequences) :
    shrs (add32 (addi (W (P.length i)) 15) (shru (shrs (addi (W (P.length i)) 15) 31) 28)) 4 =
      W (tiles (P.length i)) := by
  have h := tile_word (cu_mono P (Nat.le_add_right i 1)) (by
    have h1 := cu_le P (show i + 1 ≤ P.sequences by omega)
    have h2 := total_lt hpre
    omega)
  rwa [len_word hpre hi, cu_succ, Nat.add_sub_cancel_left] at h

/-- The low word of an entry is the entry (`cvt.u32.u64` of a loaded 64-bit entry). -/
theorem cu_r32 (hpre : Pre P L mem0) {i : Nat} (hi : i ≤ P.sequences) :
    low32 (W (cu P i)) = W (cu P i) := by
  have h1 := cu_le P hi
  have h2 := total_lt hpre
  have h64 : truncBits 64 (W (cu P i)) = W (cu P i) := by
    apply BitVec.eq_of_toNat_eq
    simp [truncBits, W]
  show truncBits 32 (truncBits 64 (W (cu P i))) = _
  rw [h64]
  exact r32_W (by omega)

/-- **The address of entry `j`**: `mul.wide.u32 %rd, j, 8` and `add.s64` to the pointer. -/
theorem ptr_word (hpre : Pre P L mem0) {j : Nat} (hj : j ≤ P.sequences) :
    add64 (W P.offsetsBase) (mulWide .u (W j) 8) = W (P.offsetsBase + 8 * j) := by
  have h1 := hpre.sequencesLt
  rw [Ref.mul_wide_imm (by omega) (by decide) (by decide), Ref.add_word64]
  congr 1
  simp only [Int.reduceToNat]
  omega

/-- The scalar parameter 13 (the number of heads), as `ld.param.b32` reads it. -/
theorem headsWord (hpre : Pre P L mem0) : r32 (paramBits L 13) = W P.heads := by
  rw [paramBits, paramName_13, hpre.paramHeads]
  exact r32_W (by have := hpre.headsLt; omega)

/-- The plane `H * seq + head` of the state arrays (`mad.lo.s32` at instruction 328). -/
theorem plane_word (hpre : Pre P L mem0) (hg : g < L.threads) :
    mad32 (W P.heads) (W (seqOf P g)) (W (headOf P g)) =
      W (P.heads * seqOf P g + headOf P g) := by
  have h1 := plane_lt hpre hg
  have h2 := hpre.planesRange
  have h3 := hpre.headsLt
  have h4 := hpre.sequencesLt
  have h5 := seqOf_lt hpre g
  exact mad32_W (by omega) (by omega) (by omega)

theorem ft_zero (P : Params) : ft P 0 = 0 := by simp [ft, firstTile]

theorem and7 {s : Nat} (hs : s < 2 ^ 32) : andi (W s) 7 = W (s % 8) := by
  rw [Ref.and_word hs (show i32 7 = W (2 ^ 3 - 1) from rfl),
    Nat.and_two_pow_sub_one_eq_mod]

theorem and3 {s : Nat} (hs : s < 2 ^ 32) : andi (W s) 3 = W (s % 4) := by
  rw [Ref.and_word hs (show i32 3 = W (2 ^ 2 - 1) from rfl),
    Nat.and_two_pow_sub_one_eq_mod]

theorem and1 {s : Nat} (hs : s < 2 ^ 32) : andi (W s) 1 = W (s % 2) := by
  rw [Ref.and_word hs (show i32 1 = W (2 ^ 1 - 1) from rfl),
    Nat.and_two_pow_sub_one_eq_mod]

/-- `and.b32 %r6, %r3, 2147483640`: the sequence index rounded down to a multiple of 8. -/
theorem and8 {s : Nat} (hs : s < 2 ^ 31) : andi (W s) 2147483640 = W (s - s % 8) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : s &&& 2147483640 = s - s % 8 := by
    have h2 : s &&& 2147483647 = s := by
      rw [show 2147483647 = 2 ^ 31 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt hs]
    have h3 := Ref.and_clear (a := s) (k := 3) (by omega) (by norm_num)
    have h4 : (2147483647 : Nat) &&& (2 ^ 32 - 2 ^ 3) = 2147483640 := by decide
    rw [← h4, ← Nat.and_assoc, h2, h3]
    norm_num
  have h5 : s - s % 8 < 2 ^ 64 := by omega
  have hi : (i32 2147483640).toNat = 2147483640 := by decide
  simp only [andi, BitVec.toNat_and, r32_W (show s < 2 ^ 32 by omega), hi,
    toNat_W (show s < 2 ^ 64 by omega), toNat_W h5, h1]

/-! ### The branch conditions of the scan, as decided propositions -/

theorem cmp_eq0 {a : Nat} (ha : a < 2 ^ 32) : scmpi .eq .b (W a) 0 = decide (a = 0) := by
  rw [Ref.compare_b_word_imm .eq ha (by decide) (by decide)]; rfl

theorem cmp_ne0 {a : Nat} (ha : a < 2 ^ 32) : scmpi .ne .b (W a) 0 = decide (a ≠ 0) := by
  rw [Ref.compare_b_word_imm .ne ha (by decide) (by decide)]; rfl

theorem cmp_ne1 {a : Nat} (ha : a < 2 ^ 32) : scmpi .ne .b (W a) 1 = decide (a ≠ 1) := by
  rw [Ref.compare_b_word_imm .ne ha (by decide) (by decide)]; rfl

theorem cmp_lt8 {a : Nat} (ha : a < 2 ^ 32) : scmpi .lt .u (W a) 8 = decide (a < 8) := by
  rw [Ref.compare_u_word_imm .lt ha (by decide) (by decide)]; rfl

theorem cmp_lt4 {a : Nat} (ha : a < 2 ^ 32) : scmpi .lt .u (W a) 4 = decide (a < 4) := by
  rw [Ref.compare_u_word_imm .lt ha (by decide) (by decide)]; rfl

theorem cmp_ne {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    scmp .ne .b (W a) (W b) = decide (a ≠ b) := scmp_ne_b_W ha hb

/-- `add.s32 %r, %r, 8` (and 4, 2) on a small word: the steps of the scan's index. -/
theorem addi8 {a : Nat} (h : a + 8 < 2 ^ 32) : addi (W a) 8 = W (a + 8) :=
  addi_W (n := 8) (by decide) h

theorem addi4 {a : Nat} (h : a + 4 < 2 ^ 32) : addi (W a) 4 = W (a + 4) :=
  addi_W (n := 4) (by decide) h

theorem addi2 {a : Nat} (h : a + 2 < 2 ^ 32) : addi (W a) 2 = W (a + 2) :=
  addi_W (n := 2) (by decide) h

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup

end
end

section

public section

/-! # The reference invariant of the startup phase is kept: the sites outside the scan

One lemma per site: from the invariant at the site (`RefAt`), the state that the generated
transition function gives is at a position of the phase with its invariant, and the ledger of
that position is the ledger of the site plus what the site's event counts (`Succ`), or it is
the exit of the phase (`st_wait`).

Every proof has the same four parts (`ref_at pos [lemmas]`): the site of the successor, the
facts that hold from the entry on (`Base.of_w`: the transition leaves three registers alone),
the registers of the new position, and the ledger. Each part is one `simp only` that unfolds
the transition function, reads the rewritten file at the literal registers (`file_simp`),
rewrites with the facts of the old position and the closed forms of `Common` and `Arith`, and
normalizes the 32-bit arithmetic on words (`word_norm`, bounds by `omega` from the context).

A transition with branches is proved after a case split on the closed form of each branch
condition (the thread's warp, whether its lane was elected): in each case the conditions of the
transition function are rewritten to `true` or `false` first, so that the `if`s are gone before
the file is read. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

/-! ### The elections of a thread, by position

The ledger `Led` counts shuffles but not elections (an election changes no field of it). The
progress contract counts both (`RefProgress.coll`), so every step lemma also proves how the
number of elections changes: `elects g pos` is the number of elections a thread of the role of
`g` has made before position `pos`, and a step from `pos` adds `elOf pos` (1 at an election).
The first election (instruction 32) is made by the load warp only, the third and the fourth
(61, 93) by warp 0 only. -/

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}

theorem Base.of_w {d d' : D} (hb : Base P g d) (h1 : d'.w 307 = d.w 307)
    (h2 : d'.w 308 = d.w 308) (h3 : d'.w 2247 = d.w 2247) : Base P g d' :=
  ⟨h1.trans hb.tid, h2.trans hb.warp, h3.trans hb.offs⟩

/-- `ref_base [lemmas]`: the facts from the entry on, from those of the predecessor `hb`. -/
syntax "ref_base" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| ref_base [$ls,*]) => `(tactic| (
      refine Base.of_w hb ?_ ?_ ?_ <;>
        first | rfl | (file_simp [Bool.false_eq_true, ↓reduceIte, $ls,*]; done)))

/-- `ref_pos [lemmas]`: register facts of the successor (a conjunction of closed forms):
`ref_facts` of `Ref/Lib.lean` with the predicates of this phase. -/
syntax "ref_pos" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| ref_pos [$ls,*]) => `(tactic|
      ref_facts [AtPos, copyDst, copyCoord, Flags, flagsOf, Scan, Cta, Own, Loop8, Mid, $ls,*])

/-- `ref_led`: the ledger equation, by the role facts in context. -/
macro "ref_led" : tactic => `(tactic| (first
  | (simp (disch := omega) [led, finVal, Led.add_def]; done)
  | (simp (disch := omega) [led, finVal, Led.add_def, *]; done)
  | (simp (disch := omega) [led, finVal, Led.add_def] <;> omega)))

set_option hygiene false in
/-- `ref_el`: the election count of the successor, by the role facts in context. -/
macro "ref_el" : tactic => `(tactic| (first
  | rfl
  | (simp only [elects, elOf, electsExit, finVal]; done)
  | (simp only [elects, elOf, electsExit, finVal]
     have e0' := w0_cases g
     have e4' := w4_cases g
     have et' := tid_eq g
     have el' := lane_lt g
     omega)))

/-- `ref_left`: the measure of the successor is lower (for a successor outside the loop of
eight, whose measure does not read the register file). -/
macro "ref_left" : tactic => `(tactic| (
  simp only [leftP, loopOf, pcOf, PTX.Kernels.FlashKdaFwd.Proof.Ref.finVal,
    PTX.Kernels.FlashKdaFwd.Proof.Ref.getLit]
  omega))

/-- `ref_at pos [lemmas]`: the successor is at `pos`. -/
syntax "ref_at " term:max " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| ref_at $pos [$ls,*]) => `(tactic| (
      refine ⟨$pos, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · ref_site [$ls,*]
      · ref_base [$ls,*]
      · ref_pos [$ls,*]
      · ref_led
      · ref_el
      · ref_left))

/-! ### The entry -/

/-! ### Elections and shuffles before the scan -/

theorem st_elect_0 (hpre : Pre P L mem0) (h : RefAt P g (.elect 0) ⟨.elect 0, w, p, x⟩) :
    Succ P g (.elect 0) w ⟨0, 0, 0, 0, 0, 0⟩
      (after_elect_0 L g (scope_elect_0 ⟨.elect 0, w, p, x⟩ 0 (decide (lane g = 0)))) := by
  obtain ⟨-, hb, h⟩ := h
  simp only [AtPos, finVal] at h
  have h1 : ¬ tid g < 128 := by have := (warp_eq4_iff g).mp h.1; omega
  have h2 : tid g < 160 := ((warp_eq4_iff g).mp h.1).2
  by_cases hl : lane g = 0 <;>
    ref_at (.shfl 0) [after_elect_0, scope_elect_0, roleFlags, h, hl, h1, h2, Arith32.sel,
      cmpLit, decide_true, decide_false, ne_eq, not_true_eq_false, not_false_eq_true]

theorem st_shfl_0 (hpre : Pre P L mem0) (ok : Bool)
    (h : RefAt P g (.shfl 0) ⟨.shfl 0, w, p, x⟩) :
    Succ P g (.shfl 0) w ⟨0, 0, 0, 0, 0, 1⟩ (after_shfl_0 L g ⟨.shfl 0, w, p, x⟩ 0 ok) := by
  obtain ⟨-, hb, h⟩ := h
  simp only [AtPos, finVal, Flags, flagsOf] at h
  ref_at (.elect 1) [after_shfl_0, h]

theorem st_elect_1 (hpre : Pre P L mem0) (h : RefAt P g (.elect 1) ⟨.elect 1, w, p, x⟩) :
    Succ P g (.elect 1) w ⟨0, 0, 0, 0, 0, 0⟩
      (after_elect_1 L g (scope_elect_1 ⟨.elect 1, w, p, x⟩ 0 (decide (lane g = 0)))) := by
  obtain ⟨-, hb, h⟩ := h
  simp only [AtPos, finVal, Flags, flagsOf] at h
  ref_at (.shfl 1) [after_elect_1, scope_elect_1, h]

/-- A thread outside warp 0 is not the init leader. -/
theorem tid_ne_zero_of_warp {g : Nat} (h : warp g ≠ 0) : tid g ≠ 0 := by
  unfold warp tid at *; omega

/-- Lane 0 of warp 0 is thread 0. -/
theorem tid_zero_of {g : Nat} (h1 : warp g = 0) (h2 : lane g = 0) : tid g = 0 := by
  unfold warp tid lane at *; omega

theorem tid_ne_zero_of_lane {g : Nat} (h : lane g ≠ 0) : tid g ≠ 0 := by
  unfold tid lane at *; omega

/-- The comparison `setp.ne.b32 %p, %r, 0` of the received warp index. -/
theorem warp_ne0 {g : Nat} : scmpi .ne .b (W (warp g)) 0 = decide (warp g ≠ 0) := by
  have := warp_lt g
  rw [Ref.compare_b_word_imm .ne (by omega) (by decide) (by decide)]
  rfl

theorem st_shfl_1 (hpre : Pre P L mem0) (ok : Bool)
    (h : RefAt P g (.shfl 1) ⟨.shfl 1, w, p, x⟩) :
    Succ P g (.shfl 1) w ⟨0, 0, 0, 0, 0, 1⟩
      (after_shfl_1 L g ⟨.shfl 1, w, p, x⟩ (W (warp g)) ok) := by
  obtain ⟨-, hb, h⟩ := h
  simp only [AtPos, finVal, Flags, flagsOf] at h
  by_cases h0 : warp g = 0
  · ref_at (.elect 2) [after_shfl_1, warp_ne0, h, h0, cmpLit, decide_false, ne_eq,
      not_true_eq_false]
  · have ht := tid_ne_zero_of_warp h0
    ref_at (.fence 0) [after_shfl_1, warp_ne0, h, h0, ht, decide_true, ne_eq,
      not_false_eq_true]

theorem st_elect_2 (hpre : Pre P L mem0) (h : RefAt P g (.elect 2) ⟨.elect 2, w, p, x⟩) :
    Succ P g (.elect 2) w ⟨0, 0, 0, 0, 0, 0⟩
      (after_elect_2 L g (scope_elect_2 ⟨.elect 2, w, p, x⟩ 0 (decide (lane g = 0)))) := by
  obtain ⟨-, hb, h⟩ := h
  have hs := shared_lt hpre
  have e1 := sharedWord hpre
  simp only [AtPos, finVal, Flags, flagsOf] at h
  by_cases hl : lane g = 0
  · have ht := tid_zero_of h.2.1 hl
    ref_at (.init 0) [after_elect_2, scope_elect_2, h, hl, ht, e1, Arith32.sel, cmpLit,
      decide_true]
  · have ht := tid_ne_zero_of_lane hl
    ref_at (.fence 0) [after_elect_2, scope_elect_2, h, hl, ht, Arith32.sel, cmpLit,
      decide_false]

theorem st_shfl_2 (hpre : Pre P L mem0) (ok : Bool)
    (h : RefAt P g (.shfl 2) ⟨.shfl 2, w, p, x⟩) :
    Succ P g (.shfl 2) w ⟨0, 0, 0, 0, 0, 1⟩
      (after_shfl_2 L g ⟨.shfl 2, w, p, x⟩ (W (warp g)) ok) := by
  obtain ⟨-, hb, h⟩ := h
  simp only [AtPos, finVal, Flags, flagsOf] at h
  by_cases h0 : warp g = 0
  · ref_at (.elect 3) [after_shfl_2, warp_ne0, h, h0, cmpLit, decide_false, ne_eq,
      not_true_eq_false]
  · have ht := tid_ne_zero_of_warp h0
    ref_at (.fence 1) [after_shfl_2, warp_ne0, h, h0, ht, decide_true, ne_eq,
      not_false_eq_true]

theorem st_elect_3 (hpre : Pre P L mem0) (h : RefAt P g (.elect 3) ⟨.elect 3, w, p, x⟩) :
    Succ P g (.elect 3) w ⟨0, 0, 0, 0, 0, 0⟩
      (after_elect_3 L g (scope_elect_3 ⟨.elect 3, w, p, x⟩ 0 (decide (lane g = 0)))) := by
  obtain ⟨-, hb, h⟩ := h
  have hs := shared_lt hpre
  have e1 := sharedWord hpre
  simp only [AtPos, finVal, Flags, flagsOf] at h
  by_cases hl : lane g = 0
  · have ht := tid_zero_of h.2.2.1 hl
    ref_at (.init 6) [after_elect_3, scope_elect_3, h, hl, ht, e1, Arith32.sel, cmpLit,
      decide_true]
  · have ht := tid_ne_zero_of_lane hl
    ref_at (.fence 1) [after_elect_3, scope_elect_3, h, hl, ht, Arith32.sel, cmpLit,
      decide_false]

/-! ### The ten pipeline barriers, the fences and the first two `bar.sync 0` -/

/-- `plain A B δ after`: the transition `after` leads from position `A` to position `B`. -/
syntax "plain " term:max term:max " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| plain $a $b [$ls,*]) => `(tactic| (
      obtain ⟨-, hb, h⟩ := h
      have hs := shared_lt hpre
      simp only [AtPos, finVal, copyDst, copyCoord, getLit, Flags, flagsOf, Scan, Cta] at h
      ref_at $b [$ls,*, h]))

theorem st_init_0 (hpre : Pre P L mem0) (h : RefAt P g (.init 0) ⟨.mbarInit 0, w, p, x⟩) :
    Succ P g (.init 0) w ⟨0, 1, 0, 0, 0, 0⟩ (after_mbarInit_0 L g ⟨.mbarInit 0, w, p, x⟩) := by
  plain (.init 0) (.init 1) [after_mbarInit_0]

theorem st_init_1 (hpre : Pre P L mem0) (h : RefAt P g (.init 1) ⟨.mbarInit 1, w, p, x⟩) :
    Succ P g (.init 1) w ⟨0, 1, 0, 0, 0, 0⟩ (after_mbarInit_1 L g ⟨.mbarInit 1, w, p, x⟩) := by
  plain (.init 1) (.init 2) [after_mbarInit_1]

theorem st_init_2 (hpre : Pre P L mem0) (h : RefAt P g (.init 2) ⟨.mbarInit 2, w, p, x⟩) :
    Succ P g (.init 2) w ⟨0, 1, 0, 0, 0, 0⟩ (after_mbarInit_2 L g ⟨.mbarInit 2, w, p, x⟩) := by
  plain (.init 2) (.init 3) [after_mbarInit_2]

theorem st_init_3 (hpre : Pre P L mem0) (h : RefAt P g (.init 3) ⟨.mbarInit 3, w, p, x⟩) :
    Succ P g (.init 3) w ⟨0, 1, 0, 0, 0, 0⟩ (after_mbarInit_3 L g ⟨.mbarInit 3, w, p, x⟩) := by
  plain (.init 3) (.init 4) [after_mbarInit_3]

theorem st_init_4 (hpre : Pre P L mem0) (h : RefAt P g (.init 4) ⟨.mbarInit 4, w, p, x⟩) :
    Succ P g (.init 4) w ⟨0, 1, 0, 0, 0, 0⟩ (after_mbarInit_4 L g ⟨.mbarInit 4, w, p, x⟩) := by
  plain (.init 4) (.init 5) [after_mbarInit_4]

theorem st_init_5 (hpre : Pre P L mem0) (h : RefAt P g (.init 5) ⟨.mbarInit 5, w, p, x⟩) :
    Succ P g (.init 5) w ⟨0, 1, 0, 0, 0, 0⟩ (after_mbarInit_5 L g ⟨.mbarInit 5, w, p, x⟩) := by
  plain (.init 5) (.fence 0) [after_mbarInit_5]

theorem st_fence_0 (hpre : Pre P L mem0) (h : RefAt P g (.fence 0) ⟨.fenceMbarInit 0, w, p, x⟩) :
    Succ P g (.fence 0) w ⟨0, 0, 0, 0, 0, 0⟩
      (after_fenceMbarInit_0 L g ⟨.fenceMbarInit 0, w, p, x⟩) := by
  plain (.fence 0) (.bar 0) [after_fenceMbarInit_0]

theorem st_bar_0 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.bar 0) ⟨.bar 0, w, p, x⟩) :
    Succ P g (.bar 0) w ⟨1, 0, 0, 0, 0, 0⟩ (after_bar_0 L g ⟨.bar 0, w, p, x⟩) := by
  have e1 := clusterRank hpre hg
  plain (.bar 0) (.shfl 2) [after_bar_0, e1]

theorem st_init_6 (hpre : Pre P L mem0) (h : RefAt P g (.init 6) ⟨.mbarInit 6, w, p, x⟩) :
    Succ P g (.init 6) w ⟨0, 1, 0, 0, 0, 0⟩ (after_mbarInit_6 L g ⟨.mbarInit 6, w, p, x⟩) := by
  plain (.init 6) (.init 7) [after_mbarInit_6]

theorem st_init_7 (hpre : Pre P L mem0) (h : RefAt P g (.init 7) ⟨.mbarInit 7, w, p, x⟩) :
    Succ P g (.init 7) w ⟨0, 1, 0, 0, 0, 0⟩ (after_mbarInit_7 L g ⟨.mbarInit 7, w, p, x⟩) := by
  plain (.init 7) (.init 8) [after_mbarInit_7]

theorem st_init_8 (hpre : Pre P L mem0) (h : RefAt P g (.init 8) ⟨.mbarInit 8, w, p, x⟩) :
    Succ P g (.init 8) w ⟨0, 1, 0, 0, 0, 0⟩ (after_mbarInit_8 L g ⟨.mbarInit 8, w, p, x⟩) := by
  plain (.init 8) (.init 9) [after_mbarInit_8]

theorem st_init_9 (hpre : Pre P L mem0) (h : RefAt P g (.init 9) ⟨.mbarInit 9, w, p, x⟩) :
    Succ P g (.init 9) w ⟨0, 1, 0, 0, 0, 0⟩ (after_mbarInit_9 L g ⟨.mbarInit 9, w, p, x⟩) := by
  plain (.init 9) (.fence 1) [after_mbarInit_9]

theorem st_fence_1 (hpre : Pre P L mem0) (h : RefAt P g (.fence 1) ⟨.fenceMbarInit 1, w, p, x⟩) :
    Succ P g (.fence 1) w ⟨0, 0, 0, 0, 0, 0⟩
      (after_fenceMbarInit_1 L g ⟨.fenceMbarInit 1, w, p, x⟩) := by
  plain (.fence 1) (.bar 1) [after_fenceMbarInit_1]

theorem st_bar_1 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.bar 1) ⟨.bar 1, w, p, x⟩) :
    Succ P g (.bar 1) w ⟨1, 0, 0, 0, 0, 0⟩ (after_bar_1 L g ⟨.bar 1, w, p, x⟩) := by
  have e1 := ctaidX hpre hg
  have e2 := ctaidY hpre hg
  have e3 := ptr_word hpre (Nat.le_of_lt (seq_lt hpre g))
  have e4 := h.base.offs
  dsimp only at e4
  plain (.bar 1) (.load 0) [after_bar_1, e1, e2, e3, e4]

/-! ### The state barrier: the load leader's initialization, arrival and sixteen loads -/

/-- The load leader is lane 0 of warp 4. -/
theorem tid_128_iff {g : Nat} : tid g = 128 ↔ warp g = 4 ∧ lane g = 0 := by
  unfold warp tid lane; omega

theorem st_elect_4 (hpre : Pre P L mem0) (h : RefAt P g (.elect 4) ⟨.elect 4, w, p, x⟩) :
    Succ P g (.elect 4) w ⟨0, 0, 0, 0, 0, 0⟩
      (after_elect_4 L g (scope_elect_4 ⟨.elect 4, w, p, x⟩ 0
        (decide (lane g = 0)))) := by
  have e0 := h.base.tid
  dsimp only at e0
  obtain ⟨-, hb, h⟩ := h
  have hs := shared_lt hpre
  have e1 := sharedWord hpre
  have e2 := headsWord hpre
  simp only [AtPos, finVal, Flags, flagsOf, Scan, Cta] at h
  by_cases hl : lane g = 0
  · by_cases hw : warp g = 4
    · have ht : tid g = 128 := tid_128_iff.mpr ⟨hw, hl⟩
      ref_at (.init 10) [after_elect_4, scope_elect_4, tail_320, e0, tid_and224, h, hw, hl, ht,
        e1, e2, Arith32.sel, cmpLit, decide_true, decide_false, ne_eq, not_true_eq_false,
        Bool.or_self, Bool.or_false, Bool.false_or]
    · have ht : tid g ≠ 128 := fun h' => hw (tid_128_iff.mp h').1
      ref_at (.bar 2) [after_elect_4, scope_elect_4, tail_320, e0, tid_and224, h, hw, hl, ht,
        Arith32.sel, cmpLit, decide_true, decide_false, ne_eq, not_false_eq_true, Bool.true_or,
        Bool.or_true]
  · have ht : tid g ≠ 128 := fun h' => hl (tid_128_iff.mp h').2
    ref_at (.bar 2) [after_elect_4, scope_elect_4, tail_320, e0, tid_and224, h, hl, ht,
      Arith32.sel, cmpLit, decide_true, decide_false, ne_eq, not_false_eq_true, Bool.true_or,
      Bool.or_true]

theorem st_init_10 (hpre : Pre P L mem0) (h : RefAt P g (.init 10) ⟨.mbarInit 10, w, p, x⟩) :
    Succ P g (.init 10) w ⟨0, 1, 0, 0, 0, 0⟩ (after_mbarInit_10 L g ⟨.mbarInit 10, w, p, x⟩) := by
  plain (.init 10) (.fence 2) [after_mbarInit_10]

theorem st_fence_2 (hpre : Pre P L mem0) (h : RefAt P g (.fence 2) ⟨.fenceMbarInit 2, w, p, x⟩) :
    Succ P g (.fence 2) w ⟨0, 0, 0, 0, 0, 0⟩
      (after_fenceMbarInit_2 L g ⟨.fenceMbarInit 2, w, p, x⟩) := by
  plain (.fence 2) (.arrive) [after_fenceMbarInit_2]

theorem st_arrive (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g .arrive ⟨.mbarArrive 0, w, p, x⟩) :
    Succ P g .arrive w ⟨0, 0, 1, 0, 0, 0⟩ (after_mbarArrive_0 L g ⟨.mbarArrive 0, w, p, x⟩) := by
  have e1 := plane_word hpre hg
  plain (.arrive) (.copy 0) [after_mbarArrive_0, e1, Nat.reduceMul, Nat.reduceAdd]

theorem st_copy_0 (hpre : Pre P L mem0) (h : RefAt P g (.copy 0) ⟨.tensorCopy 0, w, p, x⟩) :
    Succ P g (.copy 0) w ⟨0, 0, 0, 1, 0, 0⟩ (after_tensorCopy_0 L g ⟨.tensorCopy 0, w, p, x⟩) := by
  plain (.copy 0) (.copy 1) [after_tensorCopy_0, Nat.reduceMul, Nat.reduceAdd]

theorem st_copy_1 (hpre : Pre P L mem0) (h : RefAt P g (.copy 1) ⟨.tensorCopy 1, w, p, x⟩) :
    Succ P g (.copy 1) w ⟨0, 0, 0, 1, 0, 0⟩ (after_tensorCopy_1 L g ⟨.tensorCopy 1, w, p, x⟩) := by
  plain (.copy 1) (.copy 2) [after_tensorCopy_1, Nat.reduceMul, Nat.reduceAdd]

theorem st_copy_2 (hpre : Pre P L mem0) (h : RefAt P g (.copy 2) ⟨.tensorCopy 2, w, p, x⟩) :
    Succ P g (.copy 2) w ⟨0, 0, 0, 1, 0, 0⟩ (after_tensorCopy_2 L g ⟨.tensorCopy 2, w, p, x⟩) := by
  plain (.copy 2) (.copy 3) [after_tensorCopy_2, Nat.reduceMul, Nat.reduceAdd]

theorem st_copy_3 (hpre : Pre P L mem0) (h : RefAt P g (.copy 3) ⟨.tensorCopy 3, w, p, x⟩) :
    Succ P g (.copy 3) w ⟨0, 0, 0, 1, 0, 0⟩ (after_tensorCopy_3 L g ⟨.tensorCopy 3, w, p, x⟩) := by
  plain (.copy 3) (.copy 4) [after_tensorCopy_3, Nat.reduceMul, Nat.reduceAdd]

theorem st_copy_4 (hpre : Pre P L mem0) (h : RefAt P g (.copy 4) ⟨.tensorCopy 4, w, p, x⟩) :
    Succ P g (.copy 4) w ⟨0, 0, 0, 1, 0, 0⟩ (after_tensorCopy_4 L g ⟨.tensorCopy 4, w, p, x⟩) := by
  plain (.copy 4) (.copy 5) [after_tensorCopy_4, Nat.reduceMul, Nat.reduceAdd]

theorem st_copy_5 (hpre : Pre P L mem0) (h : RefAt P g (.copy 5) ⟨.tensorCopy 5, w, p, x⟩) :
    Succ P g (.copy 5) w ⟨0, 0, 0, 1, 0, 0⟩ (after_tensorCopy_5 L g ⟨.tensorCopy 5, w, p, x⟩) := by
  plain (.copy 5) (.copy 6) [after_tensorCopy_5, Nat.reduceMul, Nat.reduceAdd]

theorem st_copy_6 (hpre : Pre P L mem0) (h : RefAt P g (.copy 6) ⟨.tensorCopy 6, w, p, x⟩) :
    Succ P g (.copy 6) w ⟨0, 0, 0, 1, 0, 0⟩ (after_tensorCopy_6 L g ⟨.tensorCopy 6, w, p, x⟩) := by
  plain (.copy 6) (.copy 7) [after_tensorCopy_6, Nat.reduceMul, Nat.reduceAdd]

theorem st_copy_7 (hpre : Pre P L mem0) (h : RefAt P g (.copy 7) ⟨.tensorCopy 7, w, p, x⟩) :
    Succ P g (.copy 7) w ⟨0, 0, 0, 1, 0, 0⟩ (after_tensorCopy_7 L g ⟨.tensorCopy 7, w, p, x⟩) := by
  plain (.copy 7) (.copy 8) [after_tensorCopy_7, Nat.reduceMul, Nat.reduceAdd]

theorem st_copy_8 (hpre : Pre P L mem0) (h : RefAt P g (.copy 8) ⟨.tensorCopy 8, w, p, x⟩) :
    Succ P g (.copy 8) w ⟨0, 0, 0, 1, 0, 0⟩ (after_tensorCopy_8 L g ⟨.tensorCopy 8, w, p, x⟩) := by
  plain (.copy 8) (.copy 9) [after_tensorCopy_8, Nat.reduceMul, Nat.reduceAdd]

theorem st_copy_9 (hpre : Pre P L mem0) (h : RefAt P g (.copy 9) ⟨.tensorCopy 9, w, p, x⟩) :
    Succ P g (.copy 9) w ⟨0, 0, 0, 1, 0, 0⟩ (after_tensorCopy_9 L g ⟨.tensorCopy 9, w, p, x⟩) := by
  plain (.copy 9) (.copy 10) [after_tensorCopy_9, Nat.reduceMul, Nat.reduceAdd]

theorem st_copy_10 (hpre : Pre P L mem0) (h : RefAt P g (.copy 10) ⟨.tensorCopy 10, w, p, x⟩) :
    Succ P g (.copy 10) w ⟨0, 0, 0, 1, 0, 0⟩
      (after_tensorCopy_10 L g ⟨.tensorCopy 10, w, p, x⟩) := by
  plain (.copy 10) (.copy 11) [after_tensorCopy_10, Nat.reduceMul, Nat.reduceAdd]

theorem st_copy_11 (hpre : Pre P L mem0) (h : RefAt P g (.copy 11) ⟨.tensorCopy 11, w, p, x⟩) :
    Succ P g (.copy 11) w ⟨0, 0, 0, 1, 0, 0⟩
      (after_tensorCopy_11 L g ⟨.tensorCopy 11, w, p, x⟩) := by
  plain (.copy 11) (.copy 12) [after_tensorCopy_11, Nat.reduceMul, Nat.reduceAdd]

theorem st_copy_12 (hpre : Pre P L mem0) (h : RefAt P g (.copy 12) ⟨.tensorCopy 12, w, p, x⟩) :
    Succ P g (.copy 12) w ⟨0, 0, 0, 1, 0, 0⟩
      (after_tensorCopy_12 L g ⟨.tensorCopy 12, w, p, x⟩) := by
  plain (.copy 12) (.copy 13) [after_tensorCopy_12, Nat.reduceMul, Nat.reduceAdd]

theorem st_copy_13 (hpre : Pre P L mem0) (h : RefAt P g (.copy 13) ⟨.tensorCopy 13, w, p, x⟩) :
    Succ P g (.copy 13) w ⟨0, 0, 0, 1, 0, 0⟩
      (after_tensorCopy_13 L g ⟨.tensorCopy 13, w, p, x⟩) := by
  plain (.copy 13) (.copy 14) [after_tensorCopy_13, Nat.reduceMul, Nat.reduceAdd]

theorem st_copy_14 (hpre : Pre P L mem0) (h : RefAt P g (.copy 14) ⟨.tensorCopy 14, w, p, x⟩) :
    Succ P g (.copy 14) w ⟨0, 0, 0, 1, 0, 0⟩
      (after_tensorCopy_14 L g ⟨.tensorCopy 14, w, p, x⟩) := by
  plain (.copy 14) (.copy 15) [after_tensorCopy_14, Nat.reduceMul, Nat.reduceAdd]

theorem st_copy_15 (hpre : Pre P L mem0) (h : RefAt P g (.copy 15) ⟨.tensorCopy 15, w, p, x⟩) :
    Succ P g (.copy 15) w ⟨0, 0, 0, 1, 0, 0⟩
      (after_tensorCopy_15 L g ⟨.tensorCopy 15, w, p, x⟩) := by
  have hl : lane g = 0 := (tid_128_iff.mp h.pos.2.2.2.1).2
  plain (.copy 15) (.bar 2) [after_tensorCopy_15, Nat.reduceMul, Nat.reduceAdd, hl]

theorem st_bar_2 (hpre : Pre P L mem0) (h : RefAt P g (.bar 2) ⟨.bar 2, w, p, x⟩) :
    Succ P g (.bar 2) w ⟨1, 0, 0, 0, 0, 0⟩ (after_bar_2 L g ⟨.bar 2, w, p, x⟩) := by
  have e1 := sharedWord hpre
  plain (.bar 2) (.wait) [after_bar_2, e1]

/-- A failed poll stays at the poll. -/
theorem st_wait_no (hpre : Pre P L mem0) (h : RefAt P g .wait ⟨.mbarWait 0, w, p, x⟩) :
    ∃ pos', RefAt P g pos' (after_mbarWait_0 L g ⟨.mbarWait 0, w, p, x⟩ false) ∧
      led g pos' = led g .wait + ⟨0, 0, 0, 0, 0, 0⟩ ∧
      elects g pos' = elects g .wait + elOf .wait ∧
      leftP P g pos' (after_mbarWait_0 L g ⟨.mbarWait 0, w, p, x⟩ false).w ≤
        leftP P g .wait w :=
  ⟨.wait, ⟨rfl, h.base, h.pos⟩, by simp [led, Led.add_def], rfl, le_refl _⟩

/-- **A successful poll leaves the phase.** -/
theorem st_wait_ok (hpre : Pre P L mem0) (h : RefAt P g .wait ⟨.mbarWait 0, w, p, x⟩) :
    Exit P g (after_mbarWait_0 L g ⟨.mbarWait 0, w, p, x⟩ true) ∧
      ledExit g = led g .wait + ⟨0, 0, 0, 0, 1, 0⟩ ∧
      electsExit g = elects g .wait + elOf .wait ∧ 13 + 1 ≤ leftP P g .wait w := by
  obtain ⟨-, hb, h⟩ := h
  simp only [AtPos] at h
  exact ⟨⟨rfl, ⟨hb.tid, hb.warp, hb.offs⟩, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩,
    by simp [led, ledExit, Led.add_def], rfl, by simp only [leftP, loopOf, pcOf]; omega⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup

end
end

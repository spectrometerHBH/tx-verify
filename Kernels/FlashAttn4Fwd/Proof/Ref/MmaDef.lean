-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.Defs
public import Lemmas.V5.Machine
public import Kernels.FlashAttn4Fwd.Proof.Bars
public import Kernels.FlashAttn4Fwd.Proof.SupportNot
import Kernels.FlashAttn4Fwd.Proof.Cert.Regs

public section

/-! # The MMA warp (warp 12) as abstract states (V5)

On each CTA of a cluster, warp 12 allocates the 512 Tensor Memory columns of the CTA pair
(`tcgen05.alloc.cta_group::2`), publishes the address with `bar.sync 2` and reads it back. On the
leader CTA (rank 0) it then runs the cluster's work items `i` (item `c + i·G` while below the
item count): per item it waits for the two Q stages and the `2 n` K/V uses of the six-slot ring
(`n` KV trips), issues the S = Q Kᵀ MMAs (A and B from shared-memory descriptors) and the
O += P V MMAs (A = P from Tensor Memory), waits for softmax's P-ready barriers, and commits with
multicast to the S-full, KV-empty, Q-empty and O-full barriers of both CTAs. On the odd CTA the
item loop performs no event. Both CTAs then relinquish the allocation permit, synchronize at
`bar.sync 2`, hand off on the peer's `+320` barrier, wait on their own, and deallocate.

All 32 lanes run the role. Eight inline-assembly blocks elect one lane (`elect.sync
_|leader_thread`) and guard their MMAs with the election; the other lanes skip them as local
steps. The commit elections are the same: the elected lane commits, the others skip.

A state is the next event with the item `i`, the trip `t` (loop trips done, `n - 1` after the
loop) and the Tensor Memory address read back after the allocation (`base`). The definitions are
those of the Flow-based thread layer restated over `Lemmas.V5`; the prologue's registers are no
longer carried in the state (the concrete state predicate `AtD` states them through
`Prologue.Base`). The concrete registers of a state are stated by `RegsHold` over a list of named
registers and their values, per site group (`regTbl`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Mma
open PTX PTX.Proof PTX.V5.Core

noncomputable section

/-! ### The shape as the code reads it -/

/-- The KV trips of an item, `n = ⌈sk / 128⌉`. -/
@[expose] def trips (L : Launch) : Nat := (skOf L + 127) / 128

/-- The number of clusters (`%nclusterid.x`). -/
@[expose] def clusters (L : Launch) : Nat := L.grid / L.clusterSize.val

/-- The thread's CTA rank in its pair (`%ctaid.x & 1`). -/
@[expose] def rank (L : Launch) (g : Nat) : Nat := g / L.block % 2

/-- Item `i` of the thread's cluster. -/
@[expose] def work (L : Launch) (g i : Nat) : Nat := clusterOf L g + i * clusters L

/-- The ring use number of the first use of item `i` (`2 n` uses per item). -/
@[expose] def kvBase (L : Launch) (i : Nat) : Nat := 2 * trips L * i

/-- The ring use number of use `u` of item `i`. -/
@[expose] def kvUse (L : Launch) (i u : Nat) : Nat := kvBase L i + u

/-- The slot and the full-barrier parity of a ring use. -/
@[expose] def kvSlot (L : Launch) (i u : Nat) : Nat := kvUse L i u % 6
@[expose] def kvPar (L : Launch) (i u : Nat) : Nat := kvUse L i u / 6 % 2

/-- The P-ready handshakes of the items before item `i` (one per trip). -/
@[expose] def pBase (L : Launch) (i : Nat) : Nat := trips L * i

/-- The parity of the P-ready and S/P handshake barriers at trip `t` of item `i`. -/
@[expose] def pPar (L : Launch) (i t : Nat) : Nat := (pBase L i + t) % 2

/-- The CTA the `+320` hand-off targets: the other CTA of the pair. -/
@[expose] def peer (L : Launch) (g : Nat) : Nat := clusterOf L g * 2 + (1 - rank L g)

/-! ### Descriptors -/

/-- The fixed high word of every shared-memory descriptor (`0x40004040`). -/
abbrev descHi : Nat := 1073758272

/-- A 64-bit shared-memory descriptor with low word `lo`. -/
@[expose] def desc (lo : Nat) : Value := b64 (lo + descHi * 2 ^ 32)

/-- The low descriptor word of the Q tile of stage 1 (`low = false`) or stage 0. -/
@[expose] def qLo (L : Launch) (low : Bool) : Nat :=
  (L.sharedBase + 101376) / 16 + 65536 - (if low then 2048 else 0)

/-- The low descriptor words of a KV slot read as K (K-major) and as V (MN-major). -/
@[expose] def kLo (L : Launch) (s : Nat) : Nat := (L.sharedBase + 134144 + 16384 * s) / 16 + 65536
@[expose] def vLo (L : Launch) (s : Nat) : Nat := (L.sharedBase + 134144 + 16384 * s) / 16

/-- The instruction descriptors of the QK and PV MMAs. -/
abbrev qkIdesc : Nat := 270532624
abbrev pvIdesc : Nat := 270598160

/-! ### Sites -/

inductive Site where
  /-- `setmaxnreg`, the pair allocation (request, then lane 0's address store), `bar.sync 2`,
  the read-back of the address and the broadcast of the Q descriptor. -/
  | setMaxReg | alloc | allocWrite | bar0 | ldBase | shflQ
  /-- Q-full polls of stages 0 and 1. -/
  | qWait (k : Fin 2)
  /-- KV-full polls: the item's first K, a loop V, a loop K, the last V. -/
  | kvWait (k : Fin 4)
  /-- P-ready polls (`+144`/`+152`) before a PV block: loop stage 0, 1, last stage 0, 1. -/
  | pWait (k : Fin 4)
  /-- The second P-ready poll (`+160`/`+168`) inside PV block `k`, of the elected lane or not. -/
  | p2Wait (k : Fin 4) (lead : Bool)
  /-- The constant broadcasts `shfl_6` … `shfl_19`. -/
  | shfl (k : Fin 14)
  /-- The election of asm block `b` and its eight MMAs. Blocks: S0 and S1 of the item's first
  K, PV0, S0, PV1, S1 of a trip, PV0 and PV1 of the last V. -/
  | elM (b : Fin 8)
  | mma (b : Fin 8) (j : Fin 8)
  /-- The twelve commit elections and commits. -/
  | elC (c : Fin 12)
  | commit (c : Fin 12)
  /-- The end: permit relinquish, `bar.sync 2`, the hand-off arrival on the peer, the wait on
  the own barrier, the deallocation, the exit. -/
  | relinquish | bar1 | arrivePeer | waitDealloc | dealloc | exit
  deriving DecidableEq

@[expose] def qWaitPc : Fin 2 → Nat
  | 0 => Ref.Sites.mbarWait_13 | 1 => Ref.Sites.mbarWait_15

@[expose] def kvWaitPc : Fin 4 → Nat
  | 0 => Ref.Sites.mbarWait_14 | 1 => Ref.Sites.mbarWait_16 | 2 => Ref.Sites.mbarWait_19
  | 3 => Ref.Sites.mbarWait_22

@[expose] def pWaitPc : Fin 4 → Nat
  | 0 => Ref.Sites.mbarWait_17 | 1 => Ref.Sites.mbarWait_20 | 2 => Ref.Sites.mbarWait_23
  | 3 => Ref.Sites.mbarWait_25

@[expose] def p2WaitPc : Fin 4 → Nat
  | 0 => Ref.Sites.mbarWait_18 | 1 => Ref.Sites.mbarWait_21 | 2 => Ref.Sites.mbarWait_24
  | 3 => Ref.Sites.mbarWait_26

@[expose] def elMPc : Fin 8 → Nat
  | 0 => Ref.Sites.elect_32 | 1 => Ref.Sites.elect_34 | 2 => Ref.Sites.elect_37
  | 3 => Ref.Sites.elect_38
  | 4 => Ref.Sites.elect_40 | 5 => Ref.Sites.elect_42 | 6 => Ref.Sites.elect_47
  | 7 => Ref.Sites.elect_49

@[expose] def elCPc : Fin 12 → Nat
  | 0 => Ref.Sites.elect_33 | 1 => Ref.Sites.elect_35 | 2 => Ref.Sites.elect_36
  | 3 => Ref.Sites.elect_39
  | 4 => Ref.Sites.elect_41 | 5 => Ref.Sites.elect_43 | 6 => Ref.Sites.elect_44
  | 7 => Ref.Sites.elect_45
  | 8 => Ref.Sites.elect_46 | 9 => Ref.Sites.elect_48 | 10 => Ref.Sites.elect_50
  | 11 => Ref.Sites.elect_51

@[expose] def Site.pc : Site → Nat
  | .setMaxReg => Ref.Sites.setMaxReg_2
  | .alloc => Ref.Sites.tmemAlloc_0 | .allocWrite => Ref.Sites.tmemAlloc_0
  | .bar0 => Ref.Sites.bar_0 | .ldBase => Ref.Sites.load_0 | .shflQ => Ref.Sites.shfl_5
  | .qWait k => qWaitPc k | .kvWait k => kvWaitPc k | .pWait k => pWaitPc k
  | .p2Wait k _ => p2WaitPc k
  | .shfl k => Ref.Sites.shfl.getD (6 + k.val) 0
  | .elM b => elMPc b
  | .mma b j => Ref.Sites.mma.getD (8 * b.val + j.val) 0
  | .elC c => elCPc c
  | .commit c => Ref.Sites.tcCommit.getD c.val 0
  | .relinquish => Ref.Sites.tmemRelinquish_0 | .bar1 => Ref.Sites.bar_1
  | .arrivePeer => Ref.Sites.mbarArrive_7 | .waitDealloc => Ref.Sites.mbarWait_27
  | .dealloc => Ref.Sites.tmemDealloc_0 | .exit => Ref.Sites.exit_0

/-- The address store of the allocation is the second event of its instruction. -/
@[expose] def Site.sub : Site → Nat
  | .allocWrite => 1
  | _ => 0

/-- The PV blocks. -/
@[expose] def isPv (b : Fin 8) : Bool := b = 2 || b = 4 || b = 6 || b = 7

/-- The index of a PV block among the four, and the PV block of an index. -/
@[expose] def pvIdx : Fin 8 → Fin 4
  | 4 => 1 | 6 => 2 | 7 => 3 | _ => 0

@[expose] def pvGrp : Fin 4 → Fin 8
  | 0 => 2 | 1 => 4 | 2 => 6 | 3 => 7

/-- Whether the Q descriptors hold stage 0 (between an S0 block and the next S1 block). -/
@[expose] def qLow : Site → Bool
  | .mma b _ => b = 0 || b = 3 || b = 4
  | .elM b => b = 1 || b = 4 || b = 5
  | .elC c | .commit c => c = 0 || c = 3 || c = 4
  | .qWait 1 | .shfl 2 | .shfl 7 | .shfl 8 | .pWait 1 | .p2Wait 1 _ => true
  | _ => false

/-! ### Abstract states -/

structure D where
  site : Site
  /-- The item. -/
  i : Nat
  /-- The trip: KV trips done in the loop (`n - 1` after it). -/
  t : Nat
  /-- The Tensor Memory address read back after the allocation. -/
  base : Value

/-- The shared-memory pointer of the peer's `+320` barrier (`mapa`). -/
@[expose] def peerPtr (L : Launch) (g : Nat) : Value :=
  .ptr 32 false (.shared (g / L.block) (peer L g)) (BitVec.ofNat 64 (L.sharedBase + 320))

/-- The lane's election in the asm block of a site: true at the MMAs (only the elected lane
reaches them) and as recorded at the inner P-ready polls. -/
@[expose] def leadOf : Site → Bool
  | .mma _ _ => true
  | .p2Wait _ lead => lead
  | _ => false

/-- The MMA of a PV block a site is at or after: `j` at MMA `j`, 5 at the inner poll. -/
@[expose] def jOf : Site → Nat
  | .mma _ j => j.val
  | .p2Wait _ _ => 5
  | _ => 0

/-- The sites from the item's Q poll to its last commit. -/
@[expose] def ItemSite : Site → Prop
  | .setMaxReg | .alloc | .allocWrite | .bar0 | .ldBase | .shflQ | .relinquish | .bar1
  | .arrivePeer | .waitDealloc | .dealloc | .exit => False
  | _ => True

/-- The part of an item a site is in: before the trip loop (1), in it (2), after it (3). -/
@[expose] def region : Site → Nat
  | .qWait _ | .kvWait 0 | .shfl 0 | .shfl 1 | .shfl 2 | .elM 0 | .elM 1 | .mma 0 _ | .mma 1 _
  | .elC 0 | .elC 1 | .elC 2 | .commit 0 | .commit 1 | .commit 2 => 1
  | .kvWait 1 | .kvWait 2 | .pWait 0 | .pWait 1 | .p2Wait 0 _ | .p2Wait 1 _ | .shfl 3 | .shfl 4
  | .shfl 5 | .shfl 6 | .shfl 7 | .shfl 8 | .elM 2 | .elM 3 | .elM 4 | .elM 5 | .mma 2 _
  | .mma 3 _ | .mma 4 _ | .mma 5 _ | .elC 3 | .elC 4 | .elC 5 | .elC 6 | .commit 3
  | .commit 4 | .commit 5 | .commit 6 => 2
  | .kvWait 3 | .pWait 2 | .pWait 3 | .p2Wait 2 _ | .p2Wait 3 _ | .shfl 9 | .shfl 10
  | .shfl 11 | .shfl 12 | .shfl 13 | .elM 6 | .elM 7 | .mma 6 _ | .mma 7 _ | .elC 7 | .elC 8
  | .elC 9 | .elC 10 | .elC 11 | .commit 7 | .commit 8 | .commit 9 | .commit 10
  | .commit 11 => 3
  | _ => 0

/-- The trip of a state against its part of the item: 0 before the loop, a loop trip in it,
`n - 1` after it. -/
@[expose] def TripOk (L : Launch) (d : D) : Prop :=
  match region d.site with
  | 1 => d.t = 0
  | 2 => d.t + 1 < trips L
  | 3 => d.t + 1 = trips L
  | _ => True

structure Inv (L : Launch) (g : Nat) (d : D) : Prop where
  t : d.t = 0 ∨ d.t < trips L
  i : ItemSite d.site → work L g d.i < totOf L ∧ rank L g = 0
  trip : TripOk L d

/-- The bits a register holding `v` reads as before truncation (none for a pointer or a value
without a bit pattern): the deallocation reads the carried address this way. -/
@[expose] def bitsOf : Value → Option (BitVec 64)
  | .bits _ x => some x
  | .ptr .. => none
  | v => v.bitPattern.map (BitVec.ofNat 64)

/-- The carried address is a bit value at the deallocation. -/
@[expose] def BaseOk (d : D) : Prop := d.site = .dealloc → (bitsOf d.base).isSome = true

/-! ### Transitions -/

/-- The site after asm block `b` for the lane that issued its MMAs. -/
@[expose] def afterGrp : Fin 8 → Site
  | 0 => .elC 0 | 1 => .elC 1 | 2 => .kvWait 2 | 3 => .elC 3 | 4 => .elC 4 | 5 => .elC 5
  | 6 => .elC 9 | 7 => .elC 10

/-- The site after the election of block `b` for a lane that was not elected: past the
block, or the poll inside a PV block. -/
@[expose] def skipGrp (b : Fin 8) : Site := if isPv b then .p2Wait (pvIdx b) false else afterGrp b

/-- The site after MMA `j` of block `b`. -/
@[expose] def mmaNext (b j : Fin 8) : Site :=
  if h : j.val + 1 < 8 then
    if isPv b ∧ j.val = 5 then .p2Wait (pvIdx b) true else .mma b ⟨j.val + 1, h⟩
  else afterGrp b

/-- The site after the constant broadcast `k`. -/
@[expose] def shflNext : Fin 14 → Site
  | 0 => .shfl 1 | 1 => .elM 0 | 2 => .elM 1 | 3 => .shfl 4 | 4 => .shfl 5 | 5 => .elM 2
  | 6 => .elM 3 | 7 => .shfl 8 | 8 => .elM 4 | 9 => .shfl 10 | 10 => .shfl 11 | 11 => .elM 6
  | 12 => .shfl 13 | 13 => .elM 7

/-- The value lane 0 broadcasts at `shfl k`. -/
@[expose] def shflVal (L : Launch) (d : D) : Fin 14 → Value
  | 0 => b32 (kLo L (kvSlot L d.i 0)) | 1 => b32 0 | 2 => b32 128
  | 3 => b32 64 | 4 => b32 (vLo L (kvSlot L d.i (1 + 2 * d.t))) | 5 => b32 256
  | 6 => b32 (kLo L (kvSlot L d.i (2 + 2 * d.t))) | 7 => b32 192 | 8 => b32 384
  | 9 => b32 64 | 10 => b32 (vLo L (kvSlot L d.i (1 + 2 * d.t))) | 11 => b32 256
  | 12 => b32 192 | 13 => b32 384

/-- The state after commit election `c` (with or without the commit). -/
@[expose] def afterCommit (L : Launch) (g : Nat) (d : D) (c : Fin 12) : D :=
  match c with
  | 0 => { d with site := .qWait 1 }
  | 1 => { d with site := .elC 2 }
  | 2 => if trips L - 1 < 1 then { d with site := .elC 7 } else { d with site := .kvWait 1 }
  | 3 => { d with site := .pWait 1 }
  | 4 => { d with site := .elM 5 }
  | 5 => { d with site := .elC 6 }
  | 6 =>
    if d.t + 1 < trips L - 1 then { d with site := .kvWait 1, t := d.t + 1 }
    else { d with site := .elC 7, t := d.t + 1 }
  | 7 => { d with site := .elC 8 }
  | 8 => { d with site := .kvWait 3 }
  | 9 => { d with site := .pWait 3 }
  | 10 => { d with site := .elC 11 }
  | 11 =>
    if work L g (d.i + 1) < totOf L then { d with site := .qWait 0, i := d.i + 1, t := 0 }
    else { d with site := .relinquish, i := d.i + 1, t := 0 }

/-- The site after a successful KV poll. -/
@[expose] def kvNext : Fin 4 → Site
  | 0 => .shfl 0 | 1 => .pWait 0 | 2 => .shfl 6 | 3 => .pWait 2

/-- The site after a successful P-ready poll. -/
@[expose] def pNext : Fin 4 → Site
  | 0 => .shfl 3 | 1 => .shfl 7 | 2 => .shfl 9 | 3 => .shfl 12

/-- The site after a successful second P-ready poll: the elected lane's last two MMAs, or past
the block. -/
@[expose] def p2Next (k : Fin 4) (lead : Bool) : Site :=
  if lead then .mma (pvGrp k) 6 else afterGrp (pvGrp k)

/-- The state after the broadcast of the Q descriptor: the first item on the leader CTA, or
the end (no item, or the odd CTA, whose item loop performs no event). This is the old tree's
`Mma.start L g d`. -/
@[expose] def firstItem (L : Launch) (g : Nat) (d : D) : D :=
  if rank L g = 0 ∧ work L g 0 < totOf L then { d with site := .qWait 0, i := 0, t := 0 }
  else { d with site := .relinquish, i := 0, t := 0 }

/-- The abstract successor after event `e`; `some none` after an event the role does not
follow (a broadcast value other than lane 0's); `none` after an unreadable address word, and
after the hand-off poll when the carried address is no bit value (`bitsOf`), whose
deallocation would then be undefined behaviour. -/
@[expose] def next (L : Launch) (g : Nat) (d : D) (e : Event) : Option (Option D) :=
  match d.site with
  | .setMaxReg => some (some { d with site := .alloc })
  | .alloc =>
    if laneOf L g = 0 then some (some { d with site := .allocWrite })
    else some (some { d with site := .bar0 })
  | .allocWrite => some (some { d with site := .bar0 })
  | .bar0 => some (some { d with site := .ldBase })
  | .ldBase =>
    match e.kind with
    | .rd _ bs =>
      match rebuild 3 bs with
      | .ok v => some (some { d with site := .shflQ, base := v })
      | .error _ => none
    | _ => none
  | .shflQ =>
    match e.kind with
    | .shfl _ _ _ _ v _ =>
      if v = b32 (qLo L false) then some (some (firstItem L g d)) else some none
    | _ => none
  | .qWait k =>
    match e.kind with
    | .wait _ _ ok _ _ =>
      if ok then some (some { d with site := if k = 0 then .kvWait 0 else .shfl 2 })
      else some (some d)
    | _ => none
  | .kvWait k =>
    match e.kind with
    | .wait _ _ ok _ _ => some (some (if ok then { d with site := kvNext k } else d))
    | _ => none
  | .pWait k =>
    match e.kind with
    | .wait _ _ ok _ _ => some (some (if ok then { d with site := pNext k } else d))
    | _ => none
  | .p2Wait k lead =>
    match e.kind with
    | .wait _ _ ok _ _ => some (some (if ok then { d with site := p2Next k lead } else d))
    | _ => none
  | .shfl k =>
    match e.kind with
    | .shfl _ _ _ _ v _ =>
      if v = shflVal L d k then some (some { d with site := shflNext k }) else some none
    | _ => none
  | .elM b =>
    match e.kind with
    | .elect _ _ ld =>
      some (some { d with site := if laneOf L g = ld then .mma b 0 else skipGrp b })
    | _ => none
  | .mma b j => some (some { d with site := mmaNext b j })
  | .elC c =>
    match e.kind with
    | .elect _ _ ld =>
      if laneOf L g = ld then some (some { d with site := .commit c })
      else some (some (afterCommit L g d c))
    | _ => none
  | .commit c => some (some (afterCommit L g d c))
  | .relinquish => some (some { d with site := .bar1 })
  | .bar1 => some (some { d with site := .arrivePeer })
  | .arrivePeer => some (some { d with site := .waitDealloc })
  | .waitDealloc =>
    match e.kind with
    | .wait _ _ ok _ _ =>
      if ok then (if (bitsOf d.base).isSome then some (some { d with site := .dealloc }) else none)
      else some (some d)
    | _ => none
  | .dealloc => some (some { d with site := .exit })
  | .exit => none

/-- The role's first state, at its `setmaxnreg`. -/
@[expose] def start : D := ⟨.setMaxReg, 0, 0, b32 0⟩

/-! ### The barriers of the sites -/

/-- The ring slot of use `u` of item `i`. -/
@[expose] def slotOf (L : Launch) (i u : Nat) : Fin 6 := ⟨kvSlot L i u, Nat.mod_lt _ (by decide)⟩

/-- The ring use of the item that KV poll `k` of trip `t` waits for: the first K, a loop V, a
loop K, the last V (`t = n - 1` there). -/
@[expose] def kvU : Fin 4 → Nat → Nat
  | 0, _ => 0
  | 1, t => 1 + 2 * t
  | 2, t => 2 + 2 * t
  | 3, t => 1 + 2 * t

/-- The stage of P-ready poll `k` (`+144`/`+152`, `+160`/`+168`). -/
@[expose] def stOf (k : Fin 4) : Fin 2 := ⟨k.val % 2, Nat.mod_lt _ (by decide)⟩

/-- The barrier commit `c` notifies: S-full of stage 0 or 1, the KV-empty slot of the use it
releases, Q-empty, O-full. -/
@[expose] def cBar (L : Launch) (d : D) : Fin 12 → FBar
  | 0 | 3 => .sFull 0
  | 1 | 5 => .sFull 1
  | 2 => .kvEmpty (slotOf L d.i 0)
  | 4 | 11 => .kvEmpty (slotOf L d.i (1 + 2 * d.t))
  | 6 => .kvEmpty (slotOf L d.i (2 + 2 * d.t))
  | 7 => .qEmpty 0
  | 8 => .qEmpty 1
  | 9 => .oFull 0
  | 10 => .oFull 1

/-- The barrier a site polls. -/
@[expose] def pollBar (L : Launch) (d : D) : Option FBar :=
  match d.site with
  | .qWait k => some (.qFull k)
  | .kvWait k => some (.kvFull (slotOf L d.i (kvU k d.t)))
  | .pWait k => some (.pReady (stOf k))
  | .p2Wait k _ => some (.pReady2 (stOf k))
  | .waitDealloc => some .dealloc
  | _ => none

/-- The barrier a site commits to. -/
@[expose] def commitBar (L : Launch) (d : D) : Option FBar :=
  match d.site with
  | .commit c => some (cBar L d c)
  | _ => none

/-! ### The events of the sites -/

/-- Barrier `b` of the thread's CTA. -/
abbrev bar (L : Launch) (g : Nat) (b : FBar) : Loc := b.loc L (g / L.block)

/-- The commit specification on barrier `m` of the thread's CTA: mask 3, both CTAs of the
pair. -/
@[expose] def cSpec (L : Launch) (g : Nat) (m : Loc) : TcCommit.Spec :=
  ⟨.two, m, 3, g / L.block / 2 * 2, 2⟩

/-- Whether `e` is a Tensor Core MMA. -/
@[expose] def isMma (e : Event) : Bool := match e.kind with
  | .tc (.mma ..) => true
  | _ => false

/-- The event of a state's site: the polls name their barrier in the thread's CTA and their
parity, the commits notify one barrier of both CTAs of the pair (`cSpec`), the hand-off arrives
on the peer CTA's `+320` barrier, an MMA site fires an MMA, and every other site's event uses
no mbarrier object and is no MMA. -/
@[expose] def Ev (L : Launch) (g : Nat) (d : D) (e : Event) : Prop :=
  match d.site with
  | .qWait k => ∃ ok acq sc, e.kind = .wait (bar L g (.qFull k)) (d.i % 2) ok acq sc
  | .kvWait k => ∃ ok acq sc, e.kind =
      .wait (bar L g (.kvFull (slotOf L d.i (kvU k d.t)))) (kvPar L d.i (kvU k d.t)) ok acq sc
  | .pWait k => ∃ ok acq sc, e.kind = .wait (bar L g (.pReady (stOf k))) (pPar L d.i d.t) ok acq sc
  | .p2Wait k _ =>
    ∃ ok acq sc, e.kind = .wait (bar L g (.pReady2 (stOf k))) (pPar L d.i d.t) ok acq sc
  | .waitDealloc => ∃ ok acq sc, e.kind = .wait (bar L g .dealloc) 0 ok acq sc
  | .arrivePeer => ∃ rel sc, e.kind = .arrive (FBar.loc L (peer L g) .dealloc) 0 1 rel sc
  | .commit c => e.kind = .tc (.commit (cSpec L g (bar L g (cBar L d c))))
  | .mma _ _ => isMma e = true
  | _ => ¬ PTX.Flow.ObjectKind e.kind ∧ isMma e = false

/-! ### Registers

The registers are named after the instruction operands that read them (`Cert.Regs` anchors,
checked in `anchors_match_cert`). -/

/-- The item count (`param_13`), loaded by the dispatch. -/
abbrev rTot : Nat := 3904
/-- The allocation's column count and the Tensor Memory address read back. -/
abbrev rCols : Nat := 861
abbrev rBase : Nat := 379
/-- The Q descriptor's low word before its broadcast. -/
abbrev rQSrc : Nat := 865
/-- Commit targets and poll barriers of an item. -/
abbrev rB136 : Nat := 380
abbrev rTripsM1 : Nat := 381
abbrev rB200 : Nat := 382
abbrev rB24 : Nat := 383
abbrev rClusters : Nat := 384
abbrev rB8 : Nat := 883
abbrev rB152 : Nat := 945
abbrev rB168 : Nat := 949
abbrev rB144 : Nat := 932
/-- The QK instruction descriptor and the Q descriptors (A operands of the QK MMAs). -/
abbrev rQkIdesc : Nat := 5351
abbrev rQDesc (k : Fin 8) : Nat := 5343 + k.val
/-- The loop state: item index, Q parity, P parity, first K slot and its parity, trip, the
accumulate flag, the V slot and its parity. -/
abbrev rWork : Nat := 3916
abbrev rQPar : Nat := 3922
abbrev rPPar : Nat := 3918
abbrev rS0 : Nat := 3923
abbrev rS0Par : Nat := 3924
abbrev rTrip : Nat := 3917
abbrev rAccum : Nat := 3919
abbrev rSV : Nat := 3920
abbrev rVPar : Nat := 3921
/-- Ring barrier addresses: the first K's (`+0`, full at `+32`), a loop V's, a loop K's (with
its slot and parity), the last V's. -/
abbrev rS0Bar : Nat := 385
abbrev rS0Full : Nat := 873
abbrev rVBar : Nat := 386
abbrev rVFull : Nat := 891
abbrev rSK : Nat := 387
abbrev rKBar : Nat := 388
abbrev rKFull : Nat := 894
abbrev rKPar : Nat := 895
abbrev rLBar : Nat := 389
abbrev rLFull : Nat := 931
/-- The sources (`shflSrc k`) and destinations (`shflDst k`) of the constant broadcasts. -/
@[expose] def shflSrc : Fin 14 → Nat
  | 0 => 881 | 1 => 874 | 2 => 886 | 3 => 904 | 4 => 903 | 5 => 905 | 6 => 914 | 7 => 919
  | 8 => 920 | 9 => 942 | 10 => 941 | 11 => 943 | 12 => 950 | 13 => 951
@[expose] def shflDst : Fin 14 → Nat
  | 0 => 884 | 1 => 897 | 2 => 924 | 3 => 892 | 4 => 917 | 5 => 893 | 6 => 922 | 7 => 916
  | 8 => 918 | 9 => 933 | 10 => 947 | 11 => 934 | 12 => 946 | 13 => 948
/-- The zero words the QK blocks' accumulate predicates test. -/
abbrev rZero0 : Nat := 874
abbrev rZero1 : Nat := 885
abbrev rZero3 : Nat := 896
abbrev rZero5 : Nat := 923
/-- The commit masks of the commits that load their own (`commit 0, 1, 3, 5, 9, 10`). -/
@[expose] def rCMask : Fin 12 → Nat
  | 0 => 323 | 1 => 324 | 3 => 325 | 5 => 326 | 9 => 327 | 10 => 328 | _ => 308
/-- The end: peer rank, peer pointer, arrival count, deallocated columns. -/
abbrev rPeer : Nat := 958
abbrev rOne : Nat := 959
abbrev rDeCols : Nat := 960
/-- The asm block bases: the election predicate (`B`); QK blocks: the accumulator column
(`B + 2`) and the eight B descriptors (`B + 8 + k`); PV blocks: the accumulate predicate
(`B + 1`), the instruction descriptor, the accumulator and P columns, the V descriptor's start,
current low word, high word and the descriptor (`B + 2` … `B + 8`). -/
@[expose] def blk : Fin 8 → Nat
  | 0 => 5355 | 1 => 5372 | 2 => 5390 | 3 => 5401 | 4 => 5418 | 5 => 5428 | 6 => 5446
  | 7 => 5457

private theorem anchors_match_cert :
    rBase = Cert.Regs.reg_load_0_dst ∧
    rQSrc = Cert.Regs.reg_shfl_5_val ∧ rCols = Cert.Regs.reg_tc_0_val ∧
    rQPar = Cert.Regs.reg_mbarWait_13_val ∧ rS0Full = Cert.Regs.reg_mbarWait_14_addr ∧
    rS0Par = Cert.Regs.reg_mbarWait_14_val ∧ rB8 = Cert.Regs.reg_mbarWait_15_addr ∧
    rVFull = Cert.Regs.reg_mbarWait_16_addr ∧ rVPar = Cert.Regs.reg_mbarWait_16_val ∧
    rB144 = Cert.Regs.reg_mbarWait_17_addr ∧ rPPar = Cert.Regs.reg_mbarWait_17_val ∧
    rKFull = Cert.Regs.reg_mbarWait_19_addr ∧ rKPar = Cert.Regs.reg_mbarWait_19_val ∧
    rS0Bar = Cert.Regs.reg_tc_3_addr ∧ rB136 = Cert.Regs.reg_tc_2_addr ∧
    shflSrc 0 = Cert.Regs.reg_shfl_6_val ∧ shflDst 0 = Cert.Regs.reg_shfl_6_dst ∧
    shflSrc 1 = Cert.Regs.reg_shfl_7_val ∧ shflDst 1 = Cert.Regs.reg_shfl_7_dst ∧
    shflSrc 2 = Cert.Regs.reg_shfl_8_val ∧ shflDst 2 = Cert.Regs.reg_shfl_8_dst ∧
    shflSrc 3 = Cert.Regs.reg_shfl_9_val ∧ shflDst 3 = Cert.Regs.reg_shfl_9_dst ∧
    shflSrc 4 = Cert.Regs.reg_shfl_10_val ∧ shflDst 4 = Cert.Regs.reg_shfl_10_dst ∧
    shflSrc 5 = Cert.Regs.reg_shfl_11_val ∧ shflDst 5 = Cert.Regs.reg_shfl_11_dst ∧
    blk 0 = Cert.Regs.reg_mma_0_guard ∧ rQDesc 0 = Cert.Regs.reg_mma_0_src1 ∧
    rQkIdesc = Cert.Regs.reg_mma_0_src3 ∧ blk 2 = Cert.Regs.reg_mma_16_guard ∧
    rCMask 0 = Cert.Regs.reg_tc_1_val ∧ rCMask 1 = Cert.Regs.reg_tc_2_val := by
  decide

/-- The registers `t` holds: each listed register holds its listed value. -/
@[expose] def RegsHold (t : TState) : List (Nat × Value) → Prop
  | [] => True
  | (r, v) :: l => t.regs r = some v ∧ RegsHold t l

/-- The Q descriptors of stage 0 (`low`) or stage 1. -/
@[expose] def qTbl (L : Launch) (low : Bool) : List (Nat × Value) :=
  let q := qLo L low
  [(rQDesc 0, desc q), (rQDesc 1, desc (q + 2)), (rQDesc 2, desc (q + 4)),
    (rQDesc 3, desc (q + 6)), (rQDesc 4, desc (q + 1024)), (rQDesc 5, desc (q + 1026)),
    (rQDesc 6, desc (q + 1028)), (rQDesc 7, desc (q + 1030))]

/-- The registers of every item site: the carried address, the item's constants, the loop's
item index and parities, the first K slot, and the Q descriptors. -/
@[expose] def itemTbl (L : Launch) (g : Nat) (d : D) : List (Nat × Value) :=
  let sb := L.sharedBase
  [(rTot, b32 (totOf L)), (rBase, d.base), (rB136, b32 (sb + 136)),
    (rTripsM1, b32 (trips L - 1)), (rB200, b32 (sb + 200)), (rB24, b32 (sb + 24)),
    (rClusters, b32 (clusters L)), (rB8, b32 (sb + 8)), (rB152, b32 (sb + 152)),
    (rB168, b32 (sb + 168)), (rQkIdesc, b32 qkIdesc), (rWork, b32 (work L g d.i)),
    (rQPar, b32 (d.i % 2)), (rPPar, b32 (pPar L d.i d.t)), (rS0, b32 (kvSlot L d.i 0)),
    (rS0Par, b32 (kvPar L d.i 0))] ++ qTbl L (qLow d.site)

/-- The first K's barrier (from its poll on). -/
@[expose] def s0Tbl (L : Launch) (d : D) : List (Nat × Value) :=
  [(rS0Bar, b32 (L.sharedBase + 8 * kvSlot L d.i 0))]

/-- The broadcast zero and `128` columns (from the first and second QK blocks on). -/
@[expose] def col0Tbl : List (Nat × Value) := [(shflDst 1, b32 0)]
@[expose] def col128Tbl : List (Nat × Value) := [(shflDst 2, b32 128)]

/-- The trip loop and the tail: the P barrier, the accumulate flag, the V slot, its parity. -/
@[expose] def vTbl (L : Launch) (d : D) : List (Nat × Value) :=
  [(rB144, b32 (L.sharedBase + 144)), (rAccum, b32 (if d.t = 0 then 0 else 1)),
    (rSV, b32 (kvSlot L d.i (1 + 2 * d.t))), (rVPar, b32 (kvPar L d.i (1 + 2 * d.t)))]

/-- A loop trip: its index and the V barrier. -/
@[expose] def tripTbl (L : Launch) (d : D) : List (Nat × Value) :=
  [(rTrip, b32 d.t), (rVBar, b32 (L.sharedBase + 8 * kvSlot L d.i (1 + 2 * d.t))),
    (rVFull, b32 (L.sharedBase + 8 * kvSlot L d.i (1 + 2 * d.t) + 32))]

/-- A loop trip after its PV0 block: the K slot, its barrier and parity. -/
@[expose] def kTbl (L : Launch) (d : D) : List (Nat × Value) :=
  [(rSK, b32 (kvSlot L d.i (2 + 2 * d.t))),
    (rKBar, b32 (L.sharedBase + 8 * kvSlot L d.i (2 + 2 * d.t))),
    (rKFull, b32 (L.sharedBase + 8 * kvSlot L d.i (2 + 2 * d.t) + 32)),
    (rKPar, b32 (kvPar L d.i (2 + 2 * d.t)))]

/-- The tail's V barrier. -/
@[expose] def lastTbl (L : Launch) (d : D) : List (Nat × Value) :=
  [(rLBar, b32 (L.sharedBase + 8 * kvSlot L d.i (1 + 2 * d.t))),
    (rLFull, b32 (L.sharedBase + 8 * kvSlot L d.i (1 + 2 * d.t) + 32))]

/-- The registers of QK block `b` at MMA `j`: the election, the accumulator column, the B
descriptors from the K low word `kl`. -/
@[expose] def qkTbl (b : Fin 8) (col kl : Nat) : List (Nat × Value) :=
  let B := blk b
  [(B, .pred true), (B + 2, b32 col), (B + 8, desc kl), (B + 9, desc (kl + 2)),
    (B + 10, desc (kl + 4)), (B + 11, desc (kl + 6)), (B + 12, desc (kl + 512)),
    (B + 13, desc (kl + 514)), (B + 14, desc (kl + 516)), (B + 15, desc (kl + 518))]

/-- The registers of PV block `b` with the lane's election `ld`, at MMA `j` (`j = 5` at the
inner poll): accumulator column `acc`, P column `a`, V low word `vl`. -/
@[expose] def pvTbl (b : Fin 8) (ld : Bool) (j acc a vl : Nat) (d : D) :
    List (Nat × Value) :=
  let B := blk b
  [(B, .pred ld), (B + 1, .pred (decide (d.t ≠ 0))), (B + 2, b32 pvIdesc), (B + 3, b32 acc),
    (B + 4, b32 a), (B + 5, b32 vl), (B + 7, b32 descHi), (B + 8, desc (vl + 128 * j))] ++
  (if j = 0 then [] else [(B + 6, b32 (vl + 128 * j))])

/-- The extra registers of an item site. -/
@[expose] def siteTbl (L : Launch) (d : D) : List (Nat × Value) :=
  let sb := L.sharedBase
  let s0 := kvSlot L d.i 0
  let sV := kvSlot L d.i (1 + 2 * d.t)
  let sK := kvSlot L d.i (2 + 2 * d.t)
  let k0 := s0Tbl L d
  let c0 := col0Tbl
  let c1 := col128Tbl
  let v := vTbl L d
  let tr := tripTbl L d
  let k := kTbl L d
  let lt := lastTbl L d
  match d.site with
  | .qWait 0 => []
  | .kvWait 0 => k0 ++ [(rS0Full, b32 (sb + 8 * s0 + 32))]
  | .shfl 0 => k0 ++ [(shflSrc 0, b32 (kLo L s0))]
  | .shfl 1 => k0 ++ [(shflDst 0, b32 (kLo L s0)), (rZero0, b32 0)]
  | .elM 0 => k0 ++ c0 ++ [(shflDst 0, b32 (kLo L s0)), (rZero0, b32 0)]
  | .mma 0 _ => k0 ++ c0 ++ [(shflDst 0, b32 (kLo L s0))] ++ qkTbl 0 0 (kLo L s0)
  | .elC 0 => k0 ++ c0 ++ [(shflDst 0, b32 (kLo L s0))]
  | .commit 0 => k0 ++ c0 ++
      [(shflDst 0, b32 (kLo L s0)), (rCMask 0, .bits 16 (BitVec.ofNat 64 3))]
  | .qWait 1 => k0 ++ c0 ++ [(shflDst 0, b32 (kLo L s0))]
  | .shfl 2 => k0 ++ c0 ++ [(shflDst 0, b32 (kLo L s0)), (shflSrc 2, b32 128)]
  | .elM 1 => k0 ++ c0 ++ c1 ++ [(shflDst 0, b32 (kLo L s0)), (rZero1, b32 0)]
  | .mma 1 _ => k0 ++ c0 ++ c1 ++ qkTbl 1 128 (kLo L s0)
  | .elC 1 | .elC 2 | .commit 2 => k0 ++ c0 ++ c1
  | .commit 1 => k0 ++ c0 ++ c1 ++ [(rCMask 1, .bits 16 (BitVec.ofNat 64 3))]
  | .kvWait 1 | .pWait 0 => k0 ++ c0 ++ c1 ++ v ++ tr
  | .shfl 3 => k0 ++ c0 ++ c1 ++ v ++ tr ++ [(shflSrc 3, b32 64), (shflSrc 4, b32 (vLo L sV))]
  | .shfl 4 => k0 ++ c0 ++ c1 ++ v ++ tr ++ [(shflDst 3, b32 64), (shflSrc 4, b32 (vLo L sV))]
  | .shfl 5 =>
    k0 ++ c0 ++ c1 ++ v ++ tr ++
      [(shflDst 3, b32 64), (shflDst 4, b32 (vLo L sV)), (shflSrc 5, b32 256)]
  | .elM 2 =>
    k0 ++ c0 ++ c1 ++ v ++ tr ++
      [(shflDst 3, b32 64), (shflDst 4, b32 (vLo L sV)), (shflDst 5, b32 256)]
  | .mma 2 j => k0 ++ c0 ++ c1 ++ v ++ tr ++ [(shflDst 4, b32 (vLo L sV))] ++
      pvTbl 2 true j.val 256 64 (vLo L sV) d
  | .p2Wait 0 ld => k0 ++ c0 ++ c1 ++ v ++ tr ++ [(shflDst 4, b32 (vLo L sV))] ++
      pvTbl 2 ld 5 256 64 (vLo L sV) d
  | .kvWait 2 => k0 ++ c0 ++ c1 ++ v ++ tr ++ k ++ [(shflDst 4, b32 (vLo L sV))]
  | .shfl 6 => k0 ++ c0 ++ c1 ++ v ++ tr ++ k ++
      [(shflDst 4, b32 (vLo L sV)), (shflSrc 6, b32 (kLo L sK))]
  | .elM 3 => k0 ++ c0 ++ c1 ++ v ++ tr ++ k ++
      [(shflDst 4, b32 (vLo L sV)), (shflDst 6, b32 (kLo L sK)), (rZero3, b32 0)]
  | .mma 3 _ => k0 ++ c0 ++ c1 ++ v ++ tr ++ k ++
      [(shflDst 4, b32 (vLo L sV)), (shflDst 6, b32 (kLo L sK))] ++ qkTbl 3 0 (kLo L sK)
  | .elC 3 | .pWait 1 => k0 ++ c0 ++ c1 ++ v ++ tr ++ k ++
      [(shflDst 4, b32 (vLo L sV)), (shflDst 6, b32 (kLo L sK))]
  | .commit 3 => k0 ++ c0 ++ c1 ++ v ++ tr ++ k ++
      [(shflDst 4, b32 (vLo L sV)), (shflDst 6, b32 (kLo L sK)),
        (rCMask 3, .bits 16 (BitVec.ofNat 64 3))]
  | .shfl 7 => k0 ++ c0 ++ c1 ++ v ++ tr ++ k ++
      [(shflDst 4, b32 (vLo L sV)), (shflDst 6, b32 (kLo L sK)), (shflSrc 7, b32 192)]
  | .shfl 8 => k0 ++ c0 ++ c1 ++ v ++ tr ++ k ++
      [(shflDst 4, b32 (vLo L sV)), (shflDst 6, b32 (kLo L sK)), (shflDst 7, b32 192),
        (shflSrc 8, b32 384)]
  | .elM 4 => k0 ++ c0 ++ c1 ++ v ++ tr ++ k ++
      [(shflDst 4, b32 (vLo L sV)), (shflDst 6, b32 (kLo L sK)), (shflDst 7, b32 192),
        (shflDst 8, b32 384)]
  | .mma 4 j => k0 ++ c0 ++ c1 ++ v ++ tr ++ k ++
      [(shflDst 4, b32 (vLo L sV)), (shflDst 6, b32 (kLo L sK))] ++
      pvTbl 4 true j.val 384 192 (vLo L sV) d
  | .p2Wait 1 ld => k0 ++ c0 ++ c1 ++ v ++ tr ++ k ++
      [(shflDst 4, b32 (vLo L sV)), (shflDst 6, b32 (kLo L sK))] ++
      pvTbl 4 ld 5 384 192 (vLo L sV) d
  | .elC 4 | .commit 4 => k0 ++ c0 ++ c1 ++ v ++ tr ++ k ++ [(shflDst 6, b32 (kLo L sK))]
  | .elM 5 => k0 ++ c0 ++ c1 ++ v ++ tr ++ k ++ [(shflDst 6, b32 (kLo L sK)), (rZero5, b32 0)]
  | .mma 5 _ => k0 ++ c0 ++ c1 ++ v ++ tr ++ k ++ qkTbl 5 128 (kLo L sK)
  | .elC 5 | .elC 6 | .commit 6 => k0 ++ c0 ++ c1 ++ v ++ tr ++ k
  | .commit 5 => k0 ++ c0 ++ c1 ++ v ++ tr ++ k ++ [(rCMask 5, .bits 16 (BitVec.ofNat 64 3))]
  | .elC 7 | .commit 7 | .elC 8 | .commit 8 => k0 ++ c0 ++ c1 ++ v
  | .kvWait 3 | .pWait 2 => k0 ++ c0 ++ c1 ++ v ++ lt
  | .shfl 9 => k0 ++ c0 ++ c1 ++ v ++ lt ++ [(shflSrc 9, b32 64), (shflSrc 10, b32 (vLo L sV))]
  | .shfl 10 => k0 ++ c0 ++ c1 ++ v ++ lt ++ [(shflDst 9, b32 64), (shflSrc 10, b32 (vLo L sV))]
  | .shfl 11 => k0 ++ c0 ++ c1 ++ v ++ lt ++
      [(shflDst 9, b32 64), (shflDst 10, b32 (vLo L sV)), (shflSrc 11, b32 256)]
  | .elM 6 => k0 ++ c0 ++ c1 ++ v ++ lt ++
      [(shflDst 9, b32 64), (shflDst 10, b32 (vLo L sV)), (shflDst 11, b32 256)]
  | .mma 6 j => k0 ++ c0 ++ c1 ++ v ++ lt ++ [(shflDst 10, b32 (vLo L sV))] ++
      pvTbl 6 true j.val 256 64 (vLo L sV) d
  | .p2Wait 2 ld => k0 ++ c0 ++ c1 ++ v ++ lt ++ [(shflDst 10, b32 (vLo L sV))] ++
      pvTbl 6 ld 5 256 64 (vLo L sV) d
  | .elC 9 | .pWait 3 => k0 ++ c0 ++ c1 ++ v ++ lt ++ [(shflDst 10, b32 (vLo L sV))]
  | .commit 9 => k0 ++ c0 ++ c1 ++ v ++ lt ++
      [(shflDst 10, b32 (vLo L sV)), (rCMask 9, .bits 16 (BitVec.ofNat 64 3))]
  | .shfl 12 => k0 ++ c0 ++ c1 ++ v ++ lt ++ [(shflDst 10, b32 (vLo L sV)), (shflSrc 12, b32 192)]
  | .shfl 13 => k0 ++ c0 ++ c1 ++ v ++ lt ++
      [(shflDst 10, b32 (vLo L sV)), (shflDst 12, b32 192), (shflSrc 13, b32 384)]
  | .elM 7 => k0 ++ c0 ++ c1 ++ v ++ lt ++
      [(shflDst 10, b32 (vLo L sV)), (shflDst 12, b32 192), (shflDst 13, b32 384)]
  | .mma 7 j => k0 ++ c0 ++ c1 ++ v ++ lt ++ pvTbl 7 true j.val 384 192 (vLo L sV) d
  | .p2Wait 3 ld => k0 ++ c0 ++ c1 ++ v ++ lt ++ pvTbl 7 ld 5 384 192 (vLo L sV) d
  | .elC 10 | .elC 11 | .commit 11 => k0 ++ c0 ++ c1 ++ v ++ lt
  | .commit 10 => k0 ++ c0 ++ c1 ++ v ++ lt ++ [(rCMask 10, .bits 16 (BitVec.ofNat 64 3))]
  | _ => []

/-- The registers the MMA warp holds at a state, besides the prologue's hand-off
(`Prologue.Base`): before the item loop the item count (and the column count at the
allocation and its address store, the address and the Q descriptor word at the broadcast), in
an item the item's registers and the site's, at the end the carried address (and the peer
pointer and the arrival count at the hand-off arrival, the column count at the deallocation). -/
@[expose] def regTbl (L : Launch) (g : Nat) (d : D) : List (Nat × Value) :=
  match d.site with
  | .setMaxReg | .bar0 | .ldBase => [(rTot, b32 (totOf L))]
  | .alloc | .allocWrite => [(rTot, b32 (totOf L)), (rCols, b32 512)]
  | .shflQ => [(rTot, b32 (totOf L)), (rBase, d.base), (rQSrc, b32 (qLo L false))]
  | .relinquish | .bar1 | .waitDealloc => [(rBase, d.base)]
  | .arrivePeer => [(rBase, d.base), (rPeer, peerPtr L g), (rOne, b32 1)]
  | .dealloc => [(rBase, d.base), (rDeCols, b32 512)]
  | .exit => []
  | _ => itemTbl L g d ++ siteTbl L d

/-- The concrete state of an MMA state: at its site (and sub-step), with no pending access, no
fault, the prologue's hand-off registers of warp 12 and the state's registers (`regTbl`). -/
@[expose] def AtD (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  t.pc = d.site.pc ∧ t.sub = d.site.sub ∧ t.acc = [] ∧ t.fault = none ∧
    Prologue.Base L g 12 (rankOf L g) t ∧ RegsHold t (regTbl L g d)

theorem atD_pc {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.pc = d.site.pc := h.1

theorem atD_sub {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.sub = d.site.sub := h.2.1

theorem atD_acc {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.acc = [] := h.2.2.1

theorem atD_fault {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.fault = none := h.2.2.2.1

theorem atD_base {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    Prologue.Base L g 12 (rankOf L g) t := h.2.2.2.2.1

theorem atD_regs {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    RegsHold t (regTbl L g d) := h.2.2.2.2.2

/-- A listed register holds its value. -/
theorem RegsHold.mem {t : TState} : ∀ {l : List (Nat × Value)} {r : Nat} {v : Value},
    RegsHold t l → (r, v) ∈ l → t.regs r = some v
  | [], _, _, _, h => absurd h List.not_mem_nil
  | (r', v') :: l, r, v, ⟨h1, h2⟩, hm => by
    rcases List.mem_cons.mp hm with h | h
    · cases h; exact h1
    · exact RegsHold.mem h2 h

/-- The MMA warp as a site machine. -/
@[expose, reducible] def machine (L : Launch) (g : Nat) :
    PTX.V5.SiteMachine .inline kernel asms L g where
  D := D
  init := start
  pc := (·.site.pc)
  sub := (·.site.sub)
  AtD := AtD L g
  atD_pc := atD_pc
  atD_fault := atD_fault
  guardOk := fun d gd => ∀ t, AtD L g d t → guardHolds t gd = .ok true
  guardOk_sound := fun ha hg => hg _ ha
  inv := fun d => Inv L g d ∧ BaseOk d
  next := next L g

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Mma

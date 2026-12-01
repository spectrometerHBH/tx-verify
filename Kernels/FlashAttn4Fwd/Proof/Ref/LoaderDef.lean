-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.Defs
public import Lemmas.V5.Cert.CodeCert
public import Lemmas.V5.Machine

public section

/-! # The loader as abstract states (V5)

Warp 14 of both CTAs (all 32 lanes) walks the static schedule of its cluster (`Work`). For
item `i` (`n` KV tiles) it loads, in order, the last K tile into the KV ring (`k0`), the two
query halves of the two softmax stages (`q0`, `q1`: Q ring, one slot per stage), the last V tile
(`v0`) and, for the trips `t < n - 1`, the K and V tiles `n - 2 - t` (`k`, `v`). Every use
first waits for its slot's empty barrier; on the leader CTA of the pair one elected lane then
arrives on the slot's full barrier expecting the transaction bytes of both CTAs' copies
(`elA`, `arrive`); on both CTAs one elected lane issues the `cta_group::2` copies (`elC`,
`copy`), two per use except one for a V tile. After its last item the loader waits for each
KV slot and the second Q slot to be empty (`drain`, `drainQ`) and the leader CTA's elected
lane arrives once more on the second Q slot's full barrier (`elTail`, `arriveTail`).

A state is the next event with the item `i`, the trip `t` and the three ring registers the
code carries: the KV slot `s` of the next K use, its empty-barrier parity `ph` and the Q empty
parity `qp`. The concrete-state predicate `AtD` states, per site, the registers the role still
reads, as semantic functions of the state (register indices named after the instructions that
write or read them). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Loader
open PTX PTX.Proof PTX.V5.Core PTX.V5.Cert Work
open Prologue (sb)

noncomputable section

/-- The six uses of an item's loop body: the last K and V tiles, the two Q halves, and a
trip's K and V tiles. -/
inductive UseK where
  | k0 | q0 | q1 | v0 | k | v
  deriving DecidableEq

/-- The number of copies of a use: one for a V tile, two otherwise. -/
@[expose] def UseK.copies : UseK → Nat
  | .v0 | .v => 1
  | _ => 2

/-- The loader's next event. -/
inductive Site where
  | setMaxReg
  /-- The broadcast of the CTA's rank at an item's start (`shfl_4`). -/
  | head
  | wait (u : UseK)
  | elA (u : UseK)
  | arrive (u : UseK)
  | elC (u : UseK) (j : Fin 2)
  | copy (u : UseK) (j : Fin 2)
  | drain (k : Fin 6)
  | drainQ
  | elTail
  | arriveTail
  | exit
  deriving DecidableEq

@[expose] def Site.pc : Site → Nat
  | .setMaxReg => Ref.Sites.setMaxReg_1
  | .head => Ref.Sites.shfl_4
  | .wait .k0 => Ref.Sites.mbarWait_0 | .wait .q0 => Ref.Sites.mbarWait_1
  | .wait .q1 => Ref.Sites.mbarWait_2
  | .wait .v0 => Ref.Sites.mbarWait_3 | .wait .k => Ref.Sites.mbarWait_4
  | .wait .v => Ref.Sites.mbarWait_5
  | .elA .k0 => Ref.Sites.elect_15 | .elA .q0 => Ref.Sites.elect_18 | .elA .q1 => Ref.Sites.elect_21
  | .elA .v0 => Ref.Sites.elect_24 | .elA .k => Ref.Sites.elect_26 | .elA .v => Ref.Sites.elect_29
  | .arrive .k0 => Ref.Sites.mbarArrive_0 | .arrive .q0 => Ref.Sites.mbarArrive_1
  | .arrive .q1 => Ref.Sites.mbarArrive_2 | .arrive .v0 => Ref.Sites.mbarArrive_3
  | .arrive .k => Ref.Sites.mbarArrive_4 | .arrive .v => Ref.Sites.mbarArrive_5
  | .elC .k0 0 => Ref.Sites.elect_16 | .elC .k0 1 => Ref.Sites.elect_17
  | .elC .q0 0 => Ref.Sites.elect_19 | .elC .q0 1 => Ref.Sites.elect_20
  | .elC .q1 0 => Ref.Sites.elect_22 | .elC .q1 1 => Ref.Sites.elect_23
  | .elC .v0 _ => Ref.Sites.elect_25
  | .elC .k 0 => Ref.Sites.elect_27 | .elC .k 1 => Ref.Sites.elect_28
  | .elC .v _ => Ref.Sites.elect_30
  | .copy .k0 0 => Ref.Sites.tensorCopy_0 | .copy .k0 1 => Ref.Sites.tensorCopy_1
  | .copy .q0 0 => Ref.Sites.tensorCopy_2 | .copy .q0 1 => Ref.Sites.tensorCopy_3
  | .copy .q1 0 => Ref.Sites.tensorCopy_4 | .copy .q1 1 => Ref.Sites.tensorCopy_5
  | .copy .v0 _ => Ref.Sites.tensorCopy_6
  | .copy .k 0 => Ref.Sites.tensorCopy_7 | .copy .k 1 => Ref.Sites.tensorCopy_8
  | .copy .v _ => Ref.Sites.tensorCopy_9
  | .drain 0 => Ref.Sites.mbarWait_6 | .drain 1 => Ref.Sites.mbarWait_7
  | .drain 2 => Ref.Sites.mbarWait_8
  | .drain 3 => Ref.Sites.mbarWait_9 | .drain 4 => Ref.Sites.mbarWait_10
  | .drain 5 => Ref.Sites.mbarWait_11
  | .drainQ => Ref.Sites.mbarWait_12
  | .elTail => Ref.Sites.elect_31
  | .arriveTail => Ref.Sites.mbarArrive_6
  | .exit => Ref.Sites.exit_0

/-- A loader state: the next event, the item, the trip and the ring registers. -/
structure D where
  site : Site
  i : Nat
  t : Nat
  s : Nat
  ph : Nat
  qp : Nat

/-- The KV slot after slot `s` and the empty parity after `(s, p)`, as the code's `add 1`,
`setp.eq 6`, `selp` and `xor` compute them. -/
@[expose] def snext (s : Nat) : Nat := if s + 1 = 6 then 0 else s + 1
@[expose] def pnext (s p : Nat) : Nat := if s + 1 = 6 then 1 - p else p

/-- The KV slot and parity `k` uses after `(s, p)`. -/
@[expose] def sAfter : Nat → Nat → Nat
  | 0, s => s
  | k + 1, s => snext (sAfter k s)
@[expose] def pAfter : Nat → Nat → Nat → Nat
  | 0, _, p => p
  | k + 1, s, p => pnext (sAfter k s) (pAfter k s p)

/-- A 64-bit zero moved from a literal (the copies' cache-policy operands). -/
@[expose] def zero64 : Value := .bits 64 (truncBits 64 (BitVec.ofInt 64 0))

/-- The copies' mbarrier operand computed from the address `sb + k` by
`and.b32 …, -16777217` under the peer-bit assumption (`Assumptions.peerBit`): the
`.shared::cluster` address of the same byte in the even CTA of the pair. -/
@[expose] def peerV (L : Launch) (g k : Nat) : Value :=
  .ptr 32 false (.shared (ctaOf L g) (2 * (ctaOf L g / 2))) (BitVec.ofNat 64 (L.sharedBase + k))

/-- The CTA's `.shared::cluster` window address of `sb + k` (`cvta.to.shared::cluster`). -/
@[expose] def win (L : Launch) (g k : Nat) : Value :=
  .ptr 32 false (.shared (ctaOf L g) (ctaOf L g)) (BitVec.ofNat 64 (L.sharedBase + k))

/-- The query row of the CTA's half of item `i` as the code computes it: the rank shifted by
7, plus the query block shifted by 9. -/
@[expose] def qRowW (L : Launch) (g i : Nat) : BitVec 64 :=
  addW (shlW (BitVec.ofNat 64 (rank L g)) (BitVec.ofInt 64 7))
    (shlW (mblkW L g i) (BitVec.ofInt 64 9))

/-- The K/V row of the CTA's half of trip `t`. -/
@[expose] def kRow (L : Launch) (g : Nat) (t : Nat) : Nat := 128 * (n L - 2 - t) + 64 * rank L g

/-- A tensor map parameter as `cvta.param` makes it generic. -/
@[expose] def mapP (k : String) : Value := .ptr 64 true (.param (param k)) 0

/-- A tensor map parameter address as the prologue loads it. -/
@[expose] def mapA (k : String) : Value := .ptr 64 false (.param (param k)) 0

/-- Whether a site belongs to an item (not the start, the drain or the exit). -/
@[expose] def Site.inItem : Site → Bool
  | .setMaxReg | .drain _ | .drainQ | .elTail | .arriveTail | .exit => false
  | _ => true

/-- Whether a site belongs to a trip of the KV loop. -/
@[expose] def Site.inTrip : Site → Bool
  | .wait .k | .wait .v | .elA .k | .elA .v | .arrive .k | .arrive .v
  | .elC .k _ | .elC .v _ | .copy .k _ | .copy .v _ => true
  | _ => false

/-- Whether a site is an arrival or its election: the leader CTA of the pair only. -/
@[expose] def Site.leadOnly : Site → Bool
  | .elA _ | .arrive _ | .elTail | .arriveTail => true
  | _ => false

/-- Bounds of the loader's states. -/
structure Inv (L : Launch) (g : Nat) (d : D) : Prop where
  s : d.s < 6
  ph : d.ph < 2
  qp : d.qp < 2
  item : d.site.inItem = true → d.i < T L g
  trip : d.site.inTrip = true → d.t + 2 ≤ n L
  lead : d.site.leadOnly = true → rank L g = 0
  one : ∀ u j, (d.site = .elC u j ∨ d.site = .copy u j) → j.val < u.copies

/-- After the last copy of a use: the next use, the next trip or the end of the item. The
ring registers move as the code moves them: the Q parity flips after the second Q half, the
KV slot moves by two after the V tile of the item's start and after each trip's V tile. -/
@[expose] def afterUse (L : Launch) (g : Nat) (d : D) (u : UseK) : D :=
  match u with
  | .k0 => { d with site := .wait .q0 }
  | .q0 => { d with site := .wait .q1 }
  | .q1 => { d with site := .wait .v0, qp := 1 - d.qp }
  | .v0 =>
    let d' := { d with s := sAfter 2 d.s, ph := pAfter 2 d.s d.ph }
    if 2 ≤ n L then { d' with site := .wait .k, t := 0 } else itemEndOf L g d'
  | .k => { d with site := .wait .v }
  | .v =>
    let d' := { d with s := sAfter 2 d.s, ph := pAfter 2 d.s d.ph, t := d.t + 1 }
    if d.t + 1 + 1 < n L then { d' with site := .wait .k } else itemEndOf L g d'
where
  /-- The end of an item: the next item, or the drain. -/
  itemEndOf (L : Launch) (g : Nat) (d : D) : D :=
    if d.i + 1 < T L g then { d with site := .head, i := d.i + 1, t := 0 }
    else { d with site := .drain 0 }

/-- After copy `j` of use `u` (or its skipped election): the next copy, or the next use. -/
@[expose] def afterCopy (L : Launch) (g : Nat) (d : D) (u : UseK) (j : Fin 2) : D :=
  if j.val + 1 < u.copies then { d with site := .elC u 1 } else afterUse L g d u

/-- The abstract successor after event `e`. Elections compare the leader with the thread's
lane; the item's rank broadcast must return the CTA's rank (the protocol layer shows it
does: every lane of the warp holds it); a site whose event is counted moves on only with an
event of its kind. -/
@[expose] def next (L : Launch) (g : Nat) (d : D) (e : Event) : Option (Option D) :=
  match d.site with
  | .setMaxReg =>
    some (some (if 0 < T L g then ⟨.head, 0, 0, 0, 1, 1⟩ else ⟨.drain 0, 0, 0, 0, 1, 1⟩))
  | .head =>
    match e.kind with
    | .shfl _ _ _ _ (.bits _ v) _ =>
      if v = BitVec.ofNat 64 (rank L g) then some (some { d with site := .wait .k0 })
      else some none
    | .shfl .. => some none
    | _ => none
  | .wait u =>
    match e.kind with
    | .wait _ _ ok _ _ =>
      some (some (if ok then (if rank L g = 0 then { d with site := .elA u }
        else { d with site := .elC u 0 }) else d))
    | _ => none
  | .elA u =>
    match e.kind with
    | .elect _ _ ld =>
      some (some { d with site := if laneOf L g = ld then .arrive u else .elC u 0 })
    | _ => none
  | .arrive u =>
    match e.kind with
    | .arrive _ _ _ _ _ => some (some { d with site := .elC u 0 })
    | _ => none
  | .elC u j =>
    match e.kind with
    | .elect _ _ ld =>
      some (some (if laneOf L g = ld then { d with site := .copy u j } else afterCopy L g d u j))
    | _ => none
  | .copy u j =>
    match e.kind with
    | .tensorIssue _ _ => some (some (afterCopy L g d u j))
    | _ => none
  | .drain k =>
    match e.kind with
    | .wait _ _ ok _ _ =>
      some (some (if ok then (if h : k.val + 1 < 6 then { d with site := .drain ⟨k.val + 1, h⟩ }
        else { d with site := .drainQ }) else d))
    | _ => none
  | .drainQ =>
    match e.kind with
    | .wait _ _ ok _ _ =>
      some (some (if ok then (if rank L g = 0 then { d with site := .elTail }
        else { d with site := .exit }) else d))
    | _ => none
  | .elTail =>
    match e.kind with
    | .elect _ _ ld =>
      some (some { d with site := if laneOf L g = ld then .arriveTail else .exit })
    | _ => none
  | .arriveTail =>
    match e.kind with
    | .arrive _ _ _ _ _ => some (some { d with site := .exit })
    | _ => none
  | .exit => none

/-- The role's first state, at its `setmaxnreg`. -/
@[expose] def start : D := ⟨.setMaxReg, 0, 0, 0, 1, 1⟩

/-! ## Register names, read off the decoded instructions -/

/-- The instruction at `pc`. -/
abbrev instrAt (pc : Nat) : Instr := kernel.code[pc]?.getD ⟨none, .ret⟩

/-- The register the local instruction at `pc` writes. -/
abbrev dstAt (pc : Nat) : Nat := (instrWrites (instrAt pc)).headD 0

/-- The `k`-th register the local instruction at `pc` reads. -/
abbrev srcAt (pc k : Nat) : Nat := (instrReads (instrAt pc)).getD k 0

/-- The address register of the `mbarrier` instruction at `pc`. -/
abbrev mbarAt (pc : Nat) : Nat :=
  match (instrAt pc).op with
  | .mbarWait _ r _ _ _ _ => r
  | .mbarArrive r _ _ _ _ _ _ _ => r
  | _ => 0

/-- The parity register of the `mbarrier.try_wait` at `pc`. -/
abbrev parAt (pc : Nat) : Nat :=
  match (instrAt pc).op with
  | .mbarWait _ _ _ (.reg r) _ _ => r
  | _ => 0

/-- The transaction-byte register of the `mbarrier.arrive` at `pc`. -/
abbrev txAt (pc : Nat) : Nat :=
  match (instrAt pc).op with
  | .mbarArrive _ _ (.reg r) _ _ _ _ _ => r
  | _ => 0

/-- The destination, map, `k`-th coordinate, mbarrier and policy registers of the copy at
`pc`. -/
abbrev cpDstAt (pc : Nat) : Nat :=
  match (instrAt pc).op with
  | .cpTensor _ _ r _ _ _ _ _ _ _ _ => r
  | _ => 0
abbrev cpMapAt (pc : Nat) : Nat :=
  match (instrAt pc).op with
  | .cpTensor _ _ _ _ (.reg r) _ _ _ _ _ _ => r
  | _ => 0
abbrev cpCoordAt (pc k : Nat) : Nat :=
  match (instrAt pc).op with
  | .cpTensor _ _ _ _ _ cs _ _ _ _ _ => match cs.getD k (.imm 0) with | .reg r => r | _ => 0
  | _ => 0
abbrev cpBarAt (pc : Nat) : Nat :=
  match (instrAt pc).op with
  | .cpTensor _ _ _ _ _ _ r _ _ _ _ => r
  | _ => 0
abbrev cpPolAt (pc : Nat) : Nat :=
  match (instrAt pc).op with
  | .cpTensor _ _ _ _ _ _ _ _ _ _ (some (.reg r)) => r
  | _ => 0

/-- The source register of the rank broadcast. -/
abbrev shflSrcAt (pc : Nat) : Nat :=
  match (instrAt pc).op with
  | .warp w => match w.srcs with | .reg r :: _ => r | _ => 0
  | _ => 0

/-! ### The launch constants (written before the item loop) -/

/-- The warp index (the rank broadcast's role dispatch reads it on the way to the exit). -/
abbrev rWarp : Nat := srcAt (Ref.Sites.mbarArrive_6 + 1) 0
/-- The shared base, the CTA's parity, the item count. -/
abbrev rSmem : Nat := mbarAt (Site.pc (.arrive .q0))
abbrev rRank : Nat := shflSrcAt Ref.Sites.shfl_4
abbrev rTot : Nat := srcAt (Ref.Sites.shfl_4 - 23) 1
abbrev rCluster : Nat := srcAt (Ref.Sites.setMaxReg_1 + 3) 1
/-- The divisor parameters (`FastDivmod` of the query blocks and the heads). -/
abbrev rSk : Nat := srcAt (Ref.Sites.setMaxReg_1 + 16) 0
abbrev rNb : Nat := srcAt (Ref.Sites.setMaxReg_1 + 8) 1
abbrev rNbMul : Nat := srcAt (Ref.Sites.setMaxReg_1 + 3) 0
abbrev rHeads : Nat := srcAt (Ref.Sites.setMaxReg_1 + 47) 1
abbrev rHMul : Nat := srcAt (Ref.Sites.setMaxReg_1 + 11) 1
abbrev rS16NbA : Nat := srcAt (Ref.Sites.setMaxReg_1 + 1) 0
abbrev rS16NbB : Nat := srcAt (Ref.Sites.setMaxReg_1 + 2) 0
abbrev rS16HA : Nat := srcAt (Ref.Sites.setMaxReg_1 + 9) 0
abbrev rS16HB : Nat := srcAt (Ref.Sites.setMaxReg_1 + 10) 0
abbrev rNbS1 : Nat := dstAt (Ref.Sites.setMaxReg_1 + 1)
abbrev rNbS2 : Nat := dstAt (Ref.Sites.setMaxReg_1 + 2)
abbrev rHS1 : Nat := dstAt (Ref.Sites.setMaxReg_1 + 9)
abbrev rHS2 : Nat := dstAt (Ref.Sites.setMaxReg_1 + 10)
/-- The KV tile count, minus one, the last K row block, minus two. -/
abbrev rN : Nat := dstAt (Ref.Sites.setMaxReg_1 + 25)
abbrev rNm1 : Nat := dstAt (Ref.Sites.setMaxReg_1 + 26)
abbrev rKLast : Nat := dstAt (Ref.Sites.setMaxReg_1 + 27)
abbrev rNm2 : Nat := dstAt (Ref.Sites.setMaxReg_1 + 46)
/-- The Q full barriers (as the even CTA's) and the Q empty barriers. -/
abbrev rQFull0 : Nat := dstAt (Ref.Sites.setMaxReg_1 + 28)
abbrev rQEmpty1 : Nat := dstAt (Ref.Sites.setMaxReg_1 + 29)
abbrev rQFull1L : Nat := dstAt (Ref.Sites.setMaxReg_1 + 30)
abbrev rQFull1 : Nat := dstAt (Ref.Sites.setMaxReg_1 + 31)
abbrev rQEmpty0 : Nat := mbarAt Ref.Sites.mbarWait_1
/-- The CTA's window and the four Q destinations in it; the number of clusters. -/
abbrev rWin : Nat := dstAt (Ref.Sites.setMaxReg_1 + 40)
abbrev rWinQ (k : Fin 4) : Nat := dstAt (Ref.Sites.setMaxReg_1 + 41 + k.val)
abbrev rGrid : Nat := dstAt (Ref.Sites.setMaxReg_1 + 45)
/-- The tensor maps of K, Q and V. -/
abbrev rMapK : Nat := srcAt (Site.pc (.copy .k0 0) - 4) 0
abbrev rMapQ : Nat := srcAt (Site.pc (.copy .q0 0) - 4) 0
abbrev rMapV : Nat := srcAt (Site.pc (.copy .v0 0) - 3) 0
/-- The predicate `rank ≠ 0` of the item loop. -/
abbrev rNotLead : Nat := dstAt (Ref.Sites.shfl_4 - 1)

/-! ### The item registers -/

abbrev rWork : Nat := dstAt (Ref.Sites.shfl_4 - 3)
abbrev rBatch : Nat := dstAt (Ref.Sites.setMaxReg_1 + 15)
abbrev rHead : Nat := dstAt (Ref.Sites.setMaxReg_1 + 48)
abbrev rMblk : Nat := dstAt (Ref.Sites.setMaxReg_1 + 49)
abbrev rTrip : Nat := dstAt (Site.pc (.wait .k) - 4)
abbrev rSlot : Nat := dstAt (Ref.Sites.setMaxReg_1 + 50)
abbrev rPar : Nat := dstAt (Ref.Sites.setMaxReg_1 + 51)
abbrev rQPar : Nat := dstAt (Ref.Sites.shfl_4 - 2)
abbrev rKCol : Nat := dstAt (Ref.Sites.shfl_4 + 5)
abbrev rQRow : Nat := dstAt (Ref.Sites.shfl_4 + 8)

/-! ### The registers of the uses -/

abbrev rK0Bar : Nat := mbarAt (Site.pc (.arrive .k0))
abbrev rK0Wait : Nat := mbarAt (Site.pc (.wait .k0))
abbrev rK0Tx : Nat := txAt (Site.pc (.arrive .k0))
abbrev rK0Row : Nat := cpCoordAt (Site.pc (.copy .k0 0)) 1
abbrev rK0Full : Nat := cpBarAt (Site.pc (.copy .k0 0))
abbrev rK0Off : Nat := dstAt (Site.pc (.elC .k0 0) - 4)
abbrev rK0Dst : Nat := cpDstAt (Site.pc (.copy .k0 0))
abbrev rQ0Tx : Nat := txAt (Site.pc (.arrive .q0))
abbrev rQ1Slot : Nat := dstAt (Site.pc (.wait .q1) - 3)
abbrev rQ1Par : Nat := parAt (Site.pc (.wait .q1) + 30)
abbrev rQ1Tx : Nat := txAt (Site.pc (.arrive .q1))
abbrev rQ1Row : Nat := cpCoordAt (Site.pc (.copy .q1 0)) 1
abbrev rV0Bar : Nat := mbarAt (Site.pc (.arrive .v0))
abbrev rV0Wait : Nat := mbarAt (Site.pc (.wait .v0))
abbrev rV0Tx : Nat := txAt (Site.pc (.arrive .v0))
abbrev rV0Full : Nat := cpBarAt (Site.pc (.copy .v0 0))
abbrev rV0Dst : Nat := cpDstAt (Site.pc (.copy .v0 0))
abbrev rKBar : Nat := mbarAt (Site.pc (.arrive .k))
abbrev rKWait : Nat := mbarAt (Site.pc (.wait .k))
abbrev rKTx : Nat := txAt (Site.pc (.arrive .k))
abbrev rKOff : Nat := dstAt (Site.pc (.arrive .k) + 1)
abbrev rKTile : Nat := dstAt (Site.pc (.arrive .k) + 3)
abbrev rKRow : Nat := cpCoordAt (Site.pc (.copy .k 0)) 1
abbrev rKFull : Nat := cpBarAt (Site.pc (.copy .k 0))
abbrev rKDst : Nat := cpDstAt (Site.pc (.copy .k 0))
abbrev rVSlot : Nat := dstAt (Site.pc (.wait .v) - 6)
abbrev rVPar : Nat := parAt (Site.pc (.wait .v))
abbrev rVBar : Nat := mbarAt (Site.pc (.arrive .v))
abbrev rVWait : Nat := mbarAt (Site.pc (.wait .v))
abbrev rVTx : Nat := txAt (Site.pc (.arrive .v))
abbrev rVFull : Nat := cpBarAt (Site.pc (.copy .v 0))
abbrev rVDst : Nat := cpDstAt (Site.pc (.copy .v 0))
/-- The first coordinate, map and policy registers of copy `j` of a use's copy site. -/
abbrev rCol (u : UseK) (j : Fin 2) : Nat := cpCoordAt (Site.pc (.copy u j)) 0
abbrev rMap (u : UseK) (j : Fin 2) : Nat := cpMapAt (Site.pc (.copy u j))
abbrev rPol (u : UseK) (j : Fin 2) : Nat := cpPolAt (Site.pc (.copy u j))

/-! ### The drain -/

abbrev rNotLead2 : Nat := dstAt (Site.pc (.drain 0) - 4)
abbrev rDrainAddr (k : Fin 6) : Nat := mbarAt (Site.pc (.drain k))
abbrev rDrainPar (k : Fin 6) : Nat := parAt (Site.pc (.drain k))
/-- The KV slot register of drain `k` (`k < 5`; the ring register at `k = 0`). -/
abbrev rDrainSlot (k : Fin 6) : Nat :=
  if k.val = 0 then rSlot else dstAt (Site.pc (.drain k) - 6)
abbrev rTailTx : Nat := txAt (Site.pc .arriveTail)

/-! ## The concrete states -/

/-- The registers of the start (the prologue's hand-off the loader reads). -/
@[expose] def StartRegs (L : Launch) (g : Nat) (t : TState) : Prop :=
  t.regs rWarp = some (b32 14) ∧ t.regs rSmem = some (sb L 0) ∧
  t.regs rRank = some (b32 (rank L g)) ∧ t.regs rTot = some (b32 (totOf L)) ∧
  t.regs rCluster = some (b32 (cid L g)) ∧ t.regs rSk = some (b32 (skOf L)) ∧
  t.regs rNb = some (b32 (nb L)) ∧ t.regs rNbMul = some (b32 (nbMul L)) ∧
  t.regs rHeads = some (b32 (heads L)) ∧ t.regs rHMul = some (b32 (hMul L)) ∧
  t.regs rS16NbA = some (.bits 16 (BitVec.ofNat 64 (nbS1 L))) ∧
  t.regs rS16NbB = some (.bits 16 (BitVec.ofNat 64 (nbS2 L))) ∧
  t.regs rS16HA = some (.bits 16 (BitVec.ofNat 64 (hS1 L))) ∧
  t.regs rS16HB = some (.bits 16 (BitVec.ofNat 64 (hS2 L))) ∧
  t.regs rQEmpty0 = some (sb L 16) ∧
  t.regs rMapK = some (mapA "5") ∧ t.regs rMapQ = some (mapA "4") ∧
  t.regs rMapV = some (mapA "6")

/-- The launch constants the item loop reads. -/
@[expose] def LoopRegs (L : Launch) (g : Nat) (t : TState) : Prop :=
  t.regs rWarp = some (b32 14) ∧ t.regs rSmem = some (sb L 0) ∧
  t.regs rRank = some (b32 (rank L g)) ∧ t.regs rTot = some (b32 (totOf L)) ∧
  t.regs rNotLead = some (.pred (decide (rank L g ≠ 0))) ∧
  t.regs rNb = some (b32 (nb L)) ∧ t.regs rNbMul = some (b32 (nbMul L)) ∧
  t.regs rHeads = some (b32 (heads L)) ∧ t.regs rHMul = some (b32 (hMul L)) ∧
  t.regs rNbS1 = some (.bits 32 (nbS1W L)) ∧ t.regs rNbS2 = some (.bits 32 (nbS2W L)) ∧
  t.regs rHS1 = some (.bits 32 (hS1W L)) ∧ t.regs rHS2 = some (.bits 32 (hS2W L)) ∧
  t.regs rN = some (b32 (n L)) ∧ t.regs rNm1 = some (b32 (n L - 1)) ∧
  t.regs rKLast = some (b32 (128 * (n L - 1))) ∧
  t.regs rNm2 = some (b32 ((n L + 4294967294) % 4294967296)) ∧
  t.regs rQFull0 = some (peerV L g 0) ∧ t.regs rQFull1L = some (sb L 8) ∧
  t.regs rQFull1 = some (peerV L g 8) ∧ t.regs rQEmpty0 = some (sb L 16) ∧
  t.regs rQEmpty1 = some (sb L 24) ∧ t.regs rWin = some (win L g 0) ∧
  t.regs (rWinQ 0) = some (win L g 68608) ∧ t.regs (rWinQ 1) = some (win L g 84992) ∧
  t.regs (rWinQ 2) = some (win L g 101376) ∧ t.regs (rWinQ 3) = some (win L g 117760) ∧
  t.regs rGrid = some (.bits 32 (GW L)) ∧
  t.regs rMapK = some (mapA "5") ∧ t.regs rMapQ = some (mapA "4") ∧
  t.regs rMapV = some (mapA "6")

/-- The registers of item `i` with the Q parity. -/
@[expose] def ItemRegs (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  LoopRegs L g t ∧ t.regs rWork = some (.bits 32 (workW L g d.i)) ∧
  t.regs rBatch = some (.bits 32 (batchW L g d.i)) ∧
  t.regs rHead = some (.bits 32 (headW L g d.i)) ∧ t.regs rQPar = some (b32 d.qp)

/-- The registers of an item's body, after the rank broadcast: the K column and Q row. -/
@[expose] def BodyRegs (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  ItemRegs L g d t ∧ t.regs rKCol = some (b32 (64 * rank L g)) ∧
  t.regs rQRow = some (.bits 32 (qRowW L g d.i))

/-- The ring registers: the KV slot and its parity. -/
@[expose] def RingRegs (d : D) (t : TState) : Prop :=
  t.regs rSlot = some (b32 d.s) ∧ t.regs rPar = some (b32 d.ph)

/-- The ring after the K tile of the item's start: the next slot and its parity. -/
@[expose] def Ring1Regs (d : D) (t : TState) : Prop :=
  t.regs rQ1Slot = some (b32 (snext d.s)) ∧ t.regs rQ1Par = some (b32 (pnext d.s d.ph))

/-- The ring of a trip's V tile, with the trip and the K tile's row block. -/
@[expose] def TripVRegs (L : Launch) (d : D) (t : TState) : Prop :=
  t.regs rTrip = some (b32 d.t) ∧ t.regs rVSlot = some (b32 (snext d.s)) ∧
  t.regs rVPar = some (b32 (pnext d.s d.ph)) ∧
  t.regs rKTile = some (b32 (128 * (n L - 2 - d.t)))

/-- The registers of a drain (and of its second-Q wait). -/
@[expose] def DrainRegs (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  t.regs rWarp = some (b32 14) ∧ t.regs rSmem = some (sb L 0) ∧
  t.regs rQFull1L = some (sb L 8) ∧ t.regs rQEmpty1 = some (sb L 24) ∧
  t.regs rNotLead2 = some (.pred (decide (rank L g ≠ 0))) ∧ t.regs rQPar = some (b32 d.qp)

/-- The registers of a site. -/
@[expose] def SiteRegs (L : Launch) (g : Nat) (d : D) (t : TState) : Site → Prop
  | .setMaxReg => StartRegs L g t
  | .head => ItemRegs L g d t ∧ t.regs rMblk = some (.bits 32 (mblkW L g d.i)) ∧ RingRegs d t
  | .wait .k0 => BodyRegs L g d t ∧ RingRegs d t ∧
      t.regs rK0Bar = some (sb L (8 * d.s)) ∧ t.regs rK0Wait = some (sb L (80 + 8 * d.s))
  | .elA .k0 => BodyRegs L g d t ∧ RingRegs d t ∧ t.regs rK0Bar = some (sb L (8 * d.s))
  | .arrive .k0 => BodyRegs L g d t ∧ RingRegs d t ∧ t.regs rK0Bar = some (sb L (8 * d.s)) ∧
      t.regs rK0Tx = some (b32 32768)
  | .elC .k0 j => BodyRegs L g d t ∧ RingRegs d t ∧
      t.regs rK0Row = some (b32 (128 * (n L - 1) + 64 * rank L g)) ∧
      t.regs rK0Full = some (peerV L g (32 + 8 * d.s)) ∧
      (j.val = 0 → t.regs rK0Off = some (b32 (16384 * d.s))) ∧
      (j.val = 1 → t.regs rK0Dst = some (win L g (16384 * d.s)))
  | .copy .k0 j => BodyRegs L g d t ∧ RingRegs d t ∧
      t.regs rK0Row = some (b32 (128 * (n L - 1) + 64 * rank L g)) ∧
      t.regs rK0Full = some (peerV L g (32 + 8 * d.s)) ∧
      t.regs rK0Dst = some (win L g (16384 * d.s)) ∧
      t.regs (rCol .k0 j) = some (b32 (64 * j.val)) ∧ t.regs (rMap .k0 j) = some (mapP "5") ∧
      t.regs (rPol .k0 j) = some zero64
  | .wait .q0 | .elA .q0 | .elC .q0 _ => BodyRegs L g d t ∧ RingRegs d t
  | .arrive .q0 => BodyRegs L g d t ∧ RingRegs d t ∧ t.regs rQ0Tx = some (b32 65536)
  | .copy .q0 j => BodyRegs L g d t ∧ RingRegs d t ∧
      t.regs (rCol .q0 j) = some (b32 (64 * j.val)) ∧ t.regs (rMap .q0 j) = some (mapP "4") ∧
      t.regs (rPol .q0 j) = some zero64
  | .wait .q1 | .elA .q1 => BodyRegs L g d t ∧ Ring1Regs d t
  | .arrive .q1 => BodyRegs L g d t ∧ Ring1Regs d t ∧ t.regs rQ1Tx = some (b32 65536)
  | .elC .q1 _ => BodyRegs L g d t ∧ Ring1Regs d t ∧
      t.regs rQ1Row = some (.bits 32 (addW (qRowW L g d.i) (BitVec.ofInt 64 256)))
  | .copy .q1 j => BodyRegs L g d t ∧ Ring1Regs d t ∧
      t.regs rQ1Row = some (.bits 32 (addW (qRowW L g d.i) (BitVec.ofInt 64 256))) ∧
      t.regs (rCol .q1 j) = some (b32 (64 * j.val)) ∧ t.regs (rMap .q1 j) = some (mapP "4") ∧
      t.regs (rPol .q1 j) = some zero64
  | .wait .v0 => BodyRegs L g d t ∧ Ring1Regs d t ∧
      t.regs rV0Bar = some (sb L (8 * snext d.s)) ∧
      t.regs rV0Wait = some (sb L (80 + 8 * snext d.s))
  | .elA .v0 | .elC .v0 _ => BodyRegs L g d t ∧ Ring1Regs d t ∧
      t.regs rV0Bar = some (sb L (8 * snext d.s))
  | .arrive .v0 => BodyRegs L g d t ∧ Ring1Regs d t ∧
      t.regs rV0Bar = some (sb L (8 * snext d.s)) ∧ t.regs rV0Tx = some (b32 32768)
  | .copy .v0 _ => BodyRegs L g d t ∧ Ring1Regs d t ∧
      t.regs rV0Full = some (peerV L g (32 + 8 * snext d.s)) ∧
      t.regs rV0Dst = some (win L g (16384 * snext d.s)) ∧
      t.regs (rMap .v0 0) = some (mapP "6") ∧ t.regs (rPol .v0 0) = some zero64
  | .wait .k => BodyRegs L g d t ∧ RingRegs d t ∧ t.regs rTrip = some (b32 d.t) ∧
      t.regs rKBar = some (sb L (8 * d.s)) ∧ t.regs rKWait = some (sb L (80 + 8 * d.s))
  | .elA .k => BodyRegs L g d t ∧ RingRegs d t ∧ t.regs rTrip = some (b32 d.t) ∧
      t.regs rKBar = some (sb L (8 * d.s))
  | .arrive .k => BodyRegs L g d t ∧ RingRegs d t ∧ t.regs rTrip = some (b32 d.t) ∧
      t.regs rKBar = some (sb L (8 * d.s)) ∧ t.regs rKTx = some (b32 32768)
  | .elC .k j => BodyRegs L g d t ∧ RingRegs d t ∧ t.regs rTrip = some (b32 d.t) ∧
      t.regs rKTile = some (b32 (128 * (n L - 2 - d.t))) ∧
      t.regs rKRow = some (b32 (kRow L g d.t)) ∧
      t.regs rKFull = some (peerV L g (32 + 8 * d.s)) ∧
      (j.val = 0 → t.regs rKOff = some (b32 (16384 * d.s))) ∧
      (j.val = 1 → t.regs rKDst = some (win L g (16384 * d.s)))
  | .copy .k j => BodyRegs L g d t ∧ RingRegs d t ∧ t.regs rTrip = some (b32 d.t) ∧
      t.regs rKTile = some (b32 (128 * (n L - 2 - d.t))) ∧
      t.regs rKRow = some (b32 (kRow L g d.t)) ∧
      t.regs rKFull = some (peerV L g (32 + 8 * d.s)) ∧
      t.regs rKDst = some (win L g (16384 * d.s)) ∧
      t.regs (rCol .k j) = some (b32 (64 * j.val)) ∧ t.regs (rMap .k j) = some (mapP "5") ∧
      t.regs (rPol .k j) = some zero64
  | .wait .v => BodyRegs L g d t ∧ TripVRegs L d t ∧
      t.regs rVBar = some (sb L (8 * snext d.s)) ∧
      t.regs rVWait = some (sb L (80 + 8 * snext d.s))
  | .elA .v | .elC .v _ => BodyRegs L g d t ∧ TripVRegs L d t ∧
      t.regs rVBar = some (sb L (8 * snext d.s))
  | .arrive .v => BodyRegs L g d t ∧ TripVRegs L d t ∧
      t.regs rVBar = some (sb L (8 * snext d.s)) ∧ t.regs rVTx = some (b32 32768)
  | .copy .v _ => BodyRegs L g d t ∧ TripVRegs L d t ∧
      t.regs rVFull = some (peerV L g (32 + 8 * snext d.s)) ∧
      t.regs rVDst = some (win L g (16384 * snext d.s)) ∧
      t.regs (rMap .v 0) = some (mapP "6") ∧ t.regs (rPol .v 0) = some zero64
  | .drain k => DrainRegs L g d t ∧
      t.regs (rDrainAddr k) = some (sb L (80 + 8 * sAfter k.val d.s)) ∧
      t.regs (rDrainPar k) = some (b32 (pAfter k.val d.s d.ph)) ∧
      (k.val < 5 → t.regs (rDrainSlot k) = some (b32 (sAfter k.val d.s)))
  | .drainQ => DrainRegs L g d t
  | .elTail => t.regs rWarp = some (b32 14) ∧ t.regs rQFull1L = some (sb L 8)
  | .arriveTail => t.regs rWarp = some (b32 14) ∧ t.regs rQFull1L = some (sb L 8) ∧
      t.regs rTailTx = some (b32 65536)
  | .exit => True

/-- A concrete state of the loader at abstract state `d`. -/
@[expose] def AtD (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  t.pc = d.site.pc ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧ SiteRegs L g d t d.site

theorem atD_pc {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.pc = d.site.pc := h.1

theorem atD_sub {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.sub = 0 := h.2.1

theorem atD_acc {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.acc = [] := h.2.2.1

theorem atD_fault {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.fault = none := h.2.2.2.1

/-- The loader of thread `g` as a V5 site machine. -/
@[expose, reducible] def machine (L : Launch) (g : Nat) :
    PTX.V5.SiteMachine .inline kernel asms L g where
  D := D
  init := start
  pc := (·.site.pc)
  sub := fun _ => 0
  AtD := AtD L g
  atD_pc := atD_pc
  atD_fault := atD_fault
  guardOk := fun d gd => ∀ t, AtD L g d t → guardHolds t gd = .ok true
  guardOk_sound := fun ha hg => hg _ ha
  inv := Inv L g
  next := next L g


/-! ## The events by site -/

theorem fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 :=
  match x with
  | 0 => .inl rfl
  | 1 => .inr rfl

/-- The bounds the segments use: the shared window, `seqlen_k` and the KV tile count. -/
theorem shape {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0) :
    L.sharedBase + 232448 ≤ 2 ^ 18 ∧ skOf L % 128 = 0 ∧ 0 < skOf L ∧ skOf L < 2 ^ 31 ∧
      n L = skOf L / 128 ∧ 1 ≤ n L ∧ n L ≤ 2 ^ 24 := by
  have hb := hpre.sharedRange
  unfold sharedBytes at hb
  have hs : skOf L = P.sk := skOf_eq hpre
  have h1 := hpre.skDiv128
  have h2 := hpre.skPos
  have h3 := hpre.skRange
  refine ⟨hb, by omega, by omega, by omega, ?_, ?_, ?_⟩ <;> unfold n sk <;> omega

theorem snext_lt {s : Nat} (hs : s < 6) : snext s < 6 := by
  unfold snext; split <;> omega

theorem sAfter_lt {s : Nat} (hs : s < 6) : ∀ k, sAfter k s < 6
  | 0 => hs
  | k + 1 => snext_lt (sAfter_lt hs k)

theorem ring_next {s ph B : Nat} (hs : s = B % 6) (hp : ph = (B / 6 + 1) % 2) :
    snext s = (B + 1) % 6 ∧ pnext s ph = ((B + 1) / 6 + 1) % 2 := by
  subst hs hp
  unfold snext pnext
  split <;> omega

theorem ring_after {s ph B : Nat} (hs : s = B % 6) (hp : ph = (B / 6 + 1) % 2) :
    ∀ k, sAfter k s = (B + k) % 6 ∧ pAfter k s ph = ((B + k) / 6 + 1) % 2
  | 0 => ⟨hs, hp⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := ring_after hs hp k
    obtain ⟨h3, h4⟩ := ring_next h1 h2
    exact ⟨h3, h4⟩

/-- A poll of the barrier at `sb + k` of the thread's CTA with the parity `p`. -/
@[expose] def PollIs (L : Launch) (g k p : Nat) (e : Event) : Prop :=
  ∃ ok acq sc, e.kind = .wait ⟨.shared, ctaOf L g, L.sharedBase + k⟩ (p % 2) ok acq sc

/-- An arrival of one unit on the barrier at `sb + k` of the thread's CTA, expecting `tx`
bytes. -/
@[expose] def ArriveIs (L : Launch) (g k tx : Nat) (e : Event) : Prop :=
  ∃ rel sc, e.kind = .arrive ⟨.shared, ctaOf L g, L.sharedBase + k⟩ tx 1 rel sc

/-- The tensor copy `(a, sp)` of thread `g` as its operands name it: it reads the map parameter
`name` (of rank 4), from the origin of the 32-bit coordinate words `ws`, into the thread's own
CTA's window at `sb + dst`, completing on the even CTA's barrier at `sb + bar`, with `bytes`
bytes, as a tile-mode `cta_group::2` copy addressing its barrier through the cluster window. -/
structure CopyAt (L : Launch) (g : Nat) (name : String) (ws : List (BitVec 64))
    (dst bar bytes a : Nat) (sp : TensorCopy.Spec) : Prop where
  map : ∃ decl, L.paramObjects name = some (decl, a)
  outer : sp.outer = 3
  origin : ∀ k : Fin (sp.outer + 1),
    sp.origin k = (BitVec.ofNat 32 (ws.getD k.val 0).toNat).toInt
  dst : sp.sharedBase = ⟨.shared, ctaOf L g, L.sharedBase + dst⟩
  mbar : sp.mbar = ⟨.shared, 2 * (ctaOf L g / 2), L.sharedBase + bar⟩
  bytes : TensorTransfer.bytes sp.descriptor = bytes
  desc : L.tensorMaps a = some ⟨sp.outer, sp.descriptor⟩
  rows : sp.rows = none
  cluster : sp.clusterAddress = true
  group : sp.group = .two

/-- The coordinate words of a copy: the column, the row, and the item's head and batch, as the
copy reads them. -/
@[expose] def copyWords (L : Launch) (g i : Nat) (col row : BitVec 64) : List (BitVec 64) :=
  [truncBits 32 col, truncBits 32 row, truncBits 32 (headW L g i), truncBits 32 (batchW L g i)]

/-- The copy of a copy site, from its use, the copy `j`, the item, the trip and the ring
registers: the map, the coordinates, the destination in the CTA's window, the full barrier and
the bytes. -/
@[expose] def CopyOf (L : Launch) (g : Nat) (d : D) (u : UseK) (j : Fin 2) (a : Nat)
    (sp : TensorCopy.Spec) : Prop :=
  match u with
  | .k0 => CopyAt L g (param "5") (copyWords L g d.i (BitVec.ofNat 64 (64 * j.val))
      (BitVec.ofNat 64 (128 * (n L - 1) + 64 * rank L g)))
      (134144 + 16384 * d.s + 8192 * j.val) (32 + 8 * d.s) 8192 a sp
  | .q0 => CopyAt L g (param "4") (copyWords L g d.i (BitVec.ofNat 64 (64 * j.val)) (qRowW L g d.i))
      (68608 + 16384 * j.val) 0 16384 a sp
  | .q1 => CopyAt L g (param "4") (copyWords L g d.i (BitVec.ofNat 64 (64 * j.val))
      (addW (qRowW L g d.i) (BitVec.ofInt 64 256))) (101376 + 16384 * j.val) 8 16384 a sp
  | .v0 => CopyAt L g (param "6") (copyWords L g d.i (BitVec.ofNat 64 (64 * rank L g))
      (BitVec.ofNat 64 (128 * (n L - 1)))) (134144 + 16384 * snext d.s) (32 + 8 * snext d.s)
      16384 a sp
  | .k => CopyAt L g (param "5") (copyWords L g d.i (BitVec.ofNat 64 (64 * j.val))
      (BitVec.ofNat 64 (kRow L g d.t)))
      (134144 + 16384 * d.s + 8192 * j.val) (32 + 8 * d.s) 8192 a sp
  | .v => CopyAt L g (param "6") (copyWords L g d.i (BitVec.ofNat 64 (64 * rank L g))
      (BitVec.ofNat 64 (128 * (n L - 2 - d.t)))) (134144 + 16384 * snext d.s)
      (32 + 8 * snext d.s) 16384 a sp

/-- **The event of a loader state's site**, from its ring registers: the KV polls and
arrivals are on the slot `s` of the state's K use, or the next slot for a V use, the drain's
`k`-th poll on the slot `k` uses on; the Q polls and arrivals on the stage's barriers; a copy
is the copy `CopyOf` its operands name (its use, item, trip and ring registers). -/
@[expose] def Ev (L : Launch) (g : Nat) (d : D) (e : Event) : Prop :=
  match d.site with
  | .setMaxReg => ∃ inc n inst, e.kind = .setMaxReg inc n inst
  | .head => ∃ m a b c recv ok, e.kind = .shfl m a b c recv ok
  | .wait .q0 => PollIs L g 16 d.qp e
  | .wait .q1 | .drainQ => PollIs L g 24 d.qp e
  | .wait .v0 | .wait .v => PollIs L g (80 + 8 * snext d.s) (pnext d.s d.ph) e
  | .wait _ => PollIs L g (80 + 8 * d.s) d.ph e
  | .drain k => PollIs L g (80 + 8 * sAfter k d.s) (pAfter k d.s d.ph) e
  | .elA _ | .elC _ _ | .elTail => ∃ mask inst ld, e.kind = .elect mask inst ld
  | .arrive .q0 => ArriveIs L g 0 65536 e
  | .arrive .q1 | .arriveTail => ArriveIs L g 8 65536 e
  | .arrive .v0 | .arrive .v => ArriveIs L g (32 + 8 * snext d.s) 32768 e
  | .arrive _ => ArriveIs L g (32 + 8 * d.s) 32768 e
  | .copy u j => ∃ a sp, e.kind = .tensorIssue a sp ∧ CopyOf L g d u j a sp
  | .exit => e.kind = .exit

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Loader

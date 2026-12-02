-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Contracts
public import Lemmas.V5.Core.Values
public import Kernels.InklingRelDecode.Assumptions
public import Lemmas.V5.Machine
import Tactics.KernelRfl
public import Kernels.InklingRelDecode.Proof.Ref.Softmax
public import Lemmas.Execution.EventFrameBase
public import Lemmas.Execution.EventFrameSource
public import Kernels.InklingRelDecode.Proof.Ref.PrologueKit
import Kernels.InklingRelDecode.Proof.Cert.Shard0
import Kernels.InklingRelDecode.Proof.Cert.Paths0
import Mathlib.Tactic.FinCases
public import Tactics.PccClose
import Kernels.InklingRelDecode.Proof.Cert.Shard1
import Kernels.InklingRelDecode.Proof.Cert.Shard2
import Kernels.InklingRelDecode.Proof.Cert.Shard3
import Kernels.InklingRelDecode.Proof.Cert.Shard4
import Kernels.InklingRelDecode.Proof.Cert.Shard5
public import Lemmas.V5.Cert.ShardLookup

/-! ## Ref.Loader -/

section

public section

/-! # Pure-PCC V5 loader state predicate (`Ref/Loader.lean`)

The loader is warp 6 of an Inkling CTA. The worker dispatch loop (`Dispatch.Site.loaderEntry`)
branches to pc 2344 for it; it loads the paged key-value cache with `cp.async.bulk.tensor.2d`
through the tensor map `kv_desc`, one 128-key block (two 64-row pages) per round, into a ring of
three 32 KiB slots guarded by the `kv_empty` (wait) and `kv_ready` (arrive, expect-tx)
mbarriers, and branches back to the dispatch head at pc 2337.

This module is Flow-free: it defines the loader's abstract states `D`, the transition `next`
(the same transition system as the legacy `Proof.Loader.code`), the invariant `inv`, and a
semantic concrete-state predicate `AtD` whose registers are named by anchors read from
`Decoded.kernel` (no raw register numbers, no register tables).

## Entry contract (pc 2344, `Dispatch.Site.loaderEntry`)

The machine is parameterised by the register file `R0` the dispatch hands over. `Entry Q L g R0`
states what the dispatch must provide (the same values as the legacy `Loader.inputs`):

* `rTid` (`%tid.x`, the source of the lane computation at pc 2354): `g % L.block`;
* `rSplits7` (the counter stride of the slab index, pc 2416): `num_splits * 128` (32 bits);
* `rStrideBt`, `rPageRows`, `rHeadRows`, `rHeadCols`, `rSplits` (the `u32` parameter words
  `stride_bt`, `page_rows`, `head_rows`, `head_cols`, `num_splits`): their values mod `2 ^ 32`;
* `rBt` (the block-table pointer, pc 2353): `btBase` (64 bits);
* `rMap` (the tensor-map operand of every copy): the generic pointer to `param_1` (`kv_desc`).

At the entry state `AtD (.dec)` asks only `t.pc = 2344`, no pending vector access, no fault,
and the frame `Frame R0 t` (every register the loader never writes holds its `R0` value).

## Exit contract (pc 2337, the dispatch head)

At `.dispatch` (`next` returns `some none` there) the thread is at pc 2337 with no pending
access or fault and `Frame R0 t`: every register outside `loaderWrites` (the destinations of the
loader's instructions, pcs 2344 to 2420) still holds the value the dispatch handed over, in
particular `%r3`/`%r4` style dispatch words, the shared base word and the inputs above.
-/

namespace PTX.Kernels.InklingRelDecode.Proof.Loader
open PTX PTX.V5.Core

/-- Abstract loader state: the site, the loop counter and limit words (the two words of the
`ld.shared.v2` at pc 2345) and the two block-table words of the current round. -/
structure D where
  site : Site := .dec
  counter : Value := b32 0
  limit : Value := b32 0
  page0 : Value := b32 0
  page1 : Value := b32 0

end PTX.Kernels.InklingRelDecode.Proof.Loader

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Loader
open PTX PTX.V5.Core PTX.V5

noncomputable section

/-- The loader sites (`Proof.Loader.Site`, Flow-free in `Contracts.lean`). -/
abbrev Site := Proof.Loader.Site

/-! ## Sites, states and transitions (mirroring the legacy `Proof.Loader.code`) -/

/-- The pc of each loader site. -/
@[expose] def Site.pc : Site → Nat
  | .dec => 2344 | .first | .second => 2345 | .beginBar => 2346
  | .poll => 2374 | .readyBar => 2377 | .arrive => 2378
  | .page false => 2382 | .page true => 2399
  | .warpBar p => [2387, 2392, 2401, 2407][p.val]!
  | .elect p => [2388, 2393, 2403, 2409][p.val]!
  | .copy p s => [2389, 2394, 2404, 2410][p.val]! + (if s then 2 else 0)
  | .endBar => 2419 | .inc => 2420 | .dispatch => 2337

abbrev D := Proof.Loader.D

/-- The 64-bit pattern a register holding `v` reads as before truncation (none for a pointer or
a value without a bit pattern). -/
@[expose] def wordOf : Value → Option (BitVec 64)
  | .bits _ x => some x
  | .ptr .. => none
  | v => v.bitPattern.map (BitVec.ofNat 64)

/-- The pattern of `v`, zero when it has none. -/
@[expose] def wordD (v : Value) : BitVec 64 := (wordOf v).getD 0

/-- The 32-bit word a register holding `v` reads as. -/
@[expose] def bits (v : Value) : BitVec 64 := truncBits 32 (wordD v)

/-- The state after the pair of copies `p`: the next warp barrier, the second page, or the next
round (or the closing barrier when the incremented counter meets the limit). -/
@[expose] def finishPair (d : D) (p : Fin 4) : D :=
  match p.val with
  | 0 => {d with site := .warpBar 1}
  | 1 => {d with site := .page true}
  | 2 => {d with site := .warpBar 3}
  | _ =>
    let i := truncBits 32 (bits d.counter + 1)
    {d with counter := .bits 32 i, site := if i = bits d.limit then .endBar else .poll}

/-- The value a read returns, when its bytes rebuild one. -/
@[expose] def readResult (e : Event) (f : Value → D) : Option (Option D) := do
  let .rd _ bs := e.kind | none
  let v ← (rebuild 3 bs).toOption
  pure (some (f v))

/-- The loader's transition (identical to the legacy `Proof.Loader.next`). -/
@[expose] def next (L : Launch) (g : Nat) (d : D) (e : Event) : Option (Option D) :=
  let go := fun s => some (some {d with site := s})
  match d.site with
  | .dec => go .first
  | .first => readResult e fun v => {d with counter := v, site := .second}
  | .second => readResult e fun v => {d with limit := v, site := .beginBar}
  | .beginBar => go (if toSigned 32 (bits d.limit) ≤ toSigned 32 (bits d.counter)
      then .endBar else .poll)
  | .poll => match e.kind with
    | .wait _ _ ok _ _ => go (if ok then .readyBar else .poll)
    | _ => none
  | .readyBar => go (if laneOf L g = 0 then .arrive else .page false)
  | .arrive => go (.page false)
  | .page false => readResult e fun v => {d with page0 := v, site := .warpBar 0}
  | .page true => readResult e fun v => {d with page1 := v, site := .warpBar 2}
  | .warpBar p => go (.elect p)
  | .elect p => match e.kind with
    | .elect _ _ lead =>
      if laneOf L g = lead then go (.copy p false) else some (some (finishPair d p))
    | _ => none
  | .copy p false => go (.copy p true)
  | .copy p true => some (some (finishPair d p))
  | .endBar => go .inc
  | .inc => go .dispatch
  | .dispatch => some none

/-- The initial state: the entry at pc 2344. -/
@[expose] def init : D := {}

/-- The invariant: only lane 0 arrives on `kv_ready`. -/
@[expose] def inv (L : Launch) (g : Nat) (d : D) : Prop := d.site = .arrive → laneOf L g = 0

/-- The element of the pending vector read (`ld.shared.v2` at pc 2345). -/
@[expose] def subOf (d : D) : Nat := if d.site = .second then 1 else 0

/-- The values the pending vector read has returned. -/
@[expose] def accOf (d : D) : List Value := if d.site = .second then [d.counter] else []

/-! ## Anchors in the decoded program -/

/-- The instruction at `pc`. -/
@[expose] def instrAt (pc : Nat) : Instr := kernel.code[pc]?.getD ⟨none, .ret⟩

/-- The registers an operation writes. -/
@[expose] def writesOf : Op → List Nat
  | .int i => i.dsts.filterMap id
  | .move m => m.dsts.filterMap id
  | .mem a => a.dsts.filterMap id
  | .warp w => w.dsts.filterMap id
  | .mbarWait p _ _ _ _ _ => [p]
  | _ => []

/-- The `k`-th register the instruction at `pc` writes. -/
@[expose] def dstAt (pc k : Nat) : Nat := ((writesOf (instrAt pc).op)[k]?).getD 0

/-- The `k`-th source register of an integer instruction at `pc`. -/
@[expose] def srcAt (pc k : Nat) : Nat :=
  match (instrAt pc).op with
  | .int i => match i.srcs[k]? with | some (.reg r) => r | _ => 0
  | _ => 0

/-- The guard register of the instruction at `pc`. -/
@[expose] def guardAt (pc : Nat) : Nat := ((instrAt pc).guard.map Prod.fst).getD 0

/-- The address register of the load at `pc`. -/
@[expose] def loadBaseAt (pc : Nat) : Nat :=
  match (instrAt pc).op with
  | .mem a => match a.addr.base with | .reg r _ => r | _ => 0
  | _ => 0

/-- The address and parity registers of the `mbarrier.try_wait` at `pc`. -/
@[expose] def waitAddrAt (pc : Nat) : Nat :=
  match (instrAt pc).op with | .mbarWait _ r _ _ _ _ => r | _ => 0

@[expose] def waitParAt (pc : Nat) : Nat :=
  match (instrAt pc).op with | .mbarWait _ _ _ (.reg r) _ _ => r | _ => 0

/-- The mbarrier address register of the `mbarrier.arrive` at `pc`. -/
@[expose] def arriveAddrAt (pc : Nat) : Nat :=
  match (instrAt pc).op with | .mbarArrive r _ _ _ _ _ _ _ => r | _ => 0

/-- The destination, tensor-map and coordinate registers of the tensor copy at `pc`. -/
@[expose] def copyDstAt (pc : Nat) : Nat :=
  match (instrAt pc).op with | .cpTensor _ _ r _ _ _ _ _ _ _ _ => r | _ => 0

@[expose] def copyMapAt (pc : Nat) : Nat :=
  match (instrAt pc).op with | .cpTensor _ _ _ _ (.reg r) _ _ _ _ _ _ => r | _ => 0

@[expose] def copyCoordAt (pc k : Nat) : Nat :=
  match (instrAt pc).op with
  | .cpTensor _ _ _ _ _ cs _ _ _ _ _ => match cs[k]? with | some (.reg r) => r | _ => 0
  | _ => 0

/-- The registers the loader writes (pcs 2344 to 2420). -/
@[expose] def loaderWrites : List Nat :=
  (List.range' (Site.pc .dec) 77).flatMap fun pc => writesOf (instrAt pc).op

/-! ## Named loader registers -/

section Regs
/-- The two words of the `ld.shared.v2` at `.first`: the loop counter and its limit. -/
abbrev rCounter : Nat := dstAt (Site.pc .first) 0
abbrev rLimit : Nat := dstAt (Site.pc .first) 1
/-- Inputs read from the dispatch (see the entry contract). -/
abbrev rTid : Nat := srcAt (Site.pc .beginBar + 8) 0
abbrev rStrideBt : Nat := srcAt (Site.pc .beginBar + 6) 0
abbrev rBt : Nat := srcAt (Site.pc .beginBar + 7) 2
abbrev rHeadRows : Nat := srcAt (Site.pc .beginBar + 9) 0
abbrev rHeadCols : Nat := srcAt (Site.pc .beginBar + 10) 0
abbrev rSplits : Nat := srcAt (Site.pc .beginBar + 16) 0
abbrev rPageRows : Nat := srcAt (Site.pc (.page false) + 1) 1
abbrev rSplits7 : Nat := srcAt (Site.pc .endBar - 3) 1
abbrev rMap : Nat := copyMapAt (Site.pc (.copy 0 false))
/-- Loop-invariant registers computed at pcs 2349 to 2364. -/
abbrev rLane0 : Nat := guardAt (Site.pc .arrive)
abbrev rBtReq : Nat := dstAt (Site.pc .beginBar + 7) 0
abbrev rRow : Nat := dstAt (Site.pc .beginBar + 9) 0
abbrev rCol : Nat := dstAt (Site.pc .beginBar + 10) 0
abbrev rCol64 : Nat := dstAt (Site.pc .beginBar + 11) 0
abbrev rCol128 : Nat := dstAt (Site.pc .beginBar + 12) 0
abbrev rCol192 : Nat := dstAt (Site.pc .beginBar + 13) 0
abbrev rSh3 : Nat := dstAt (Site.pc .beginBar + 14) 0
abbrev rSh15 : Nat := dstAt (Site.pc .beginBar + 15) 0
abbrev rSlab : Nat := dstAt (Site.pc .beginBar + 17) 0
/-- Per-round registers of the ring head (pcs 2365 to 2373, 2376). -/
abbrev rQ : Nat := dstAt (Site.pc .poll - 7) 0
abbrev rBase : Nat := dstAt (Site.pc .poll - 4) 0
abbrev rBar : Nat := dstAt (Site.pc .poll - 3) 0
abbrev rEmpty : Nat := waitAddrAt (Site.pc .poll)
abbrev rPar : Nat := waitParAt (Site.pc .poll)
abbrev rFull : Nat := arriveAddrAt (Site.pc .arrive)
/-- The block-table reads and the copy operands derived from them. -/
abbrev rAddr0 : Nat := loadBaseAt (Site.pc (.page false))
abbrev rAddr1 : Nat := loadBaseAt (Site.pc (.page true))
abbrev rRow0 : Nat := dstAt (Site.pc (.page false) + 1) 0
abbrev rRow1 : Nat := dstAt (Site.pc (.page true) + 1) 0
abbrev rTile : Nat := dstAt (Site.pc (.page false) + 3) 0
/-- The destination register of copy `(p, s)` and the election predicate of pair `p`. -/
abbrev rDst (p : Fin 4) (s : Bool) : Nat := copyDstAt (Site.pc (.copy p s))
abbrev rElect (p : Fin 4) : Nat := guardAt (Site.pc (.copy p false))
end Regs

/-! ## Register values (the 32-bit arithmetic of the code) -/

section Values
abbrev W := BitVec 64

/-- A 32-bit immediate. -/
@[expose] def imm (k : Int) : W := truncBits 32 (BitVec.ofInt 64 k)
@[expose] def addW (x y : W) : W := truncBits 32 (truncBits 32 x + truncBits 32 y)
@[expose] def mulW (x y : W) : W := truncBits 32 (truncBits 32 x * truncBits 32 y)
@[expose] def madW (x y z : W) : W :=
  truncBits 32 (truncBits 32 x * truncBits 32 y + truncBits 32 z)
@[expose] def shlW (x : W) (k : Nat) : W := truncBits 32 (truncBits 32 x <<< k)
@[expose] def mulHiW (x y : W) : W :=
  truncBits 32
    (BitVec.ofInt 64 (toSigned 32 (truncBits 32 x) * toSigned 32 (truncBits 32 y) / 2 ^ 32))
@[expose] def shrUW (x : W) (k : Nat) : W := truncBits 32 x >>> k
@[expose] def shrSW (x : W) (k : Nat) : W :=
  truncBits 32 (BitVec.ofInt 64 (toSigned 32 (truncBits 32 x) / 2 ^ min k 32))
@[expose] def notW (x : W) : W := truncBits 32 (~~~ truncBits 32 x)
@[expose] def andW (x y : W) : W := truncBits 32 x &&& truncBits 32 y
@[expose] def madWideW (x y z : W) : W :=
  intBits 64
    (intOf .s 32 (truncBits 32 x) * intOf .s 32 (truncBits 32 y) + intOf .s 64 (truncBits 64 z))
@[expose] def add64W (x y : W) : W := truncBits 64 (truncBits 64 x + truncBits 64 y)

/-- The word of a `u32` launch parameter. -/
@[expose] def inW (n : Nat) : W := BitVec.ofNat 64 (n % 2 ^ 32)
/-- `%ctaid` of the thread's CTA. -/
@[expose] def ctaW (L : Launch) (g : Nat) (dim : Dim) : W :=
  truncBits 32 (BitVec.ofNat 64 ((L.ctaidOf (g / L.block)).get dim))
/-- The shared window base word (`mov.b32 %r, global_smem`). -/
@[expose] def baseW (L : Launch) : W := truncBits 32 (BitVec.ofNat 64 (L.sharedBase + 0))

/-- The 64-bit address of the request's block-table row. -/
@[expose] def btReqW (Q : Params) (L : Launch) (g : Nat) : W :=
  madWideW (mulW (inW Q.strideBt) (ctaW L g .z)) (imm 4) (BitVec.ofNat 64 Q.btBase)
/-- The head's row offset and column of the key-value cache. -/
@[expose] def rowW (Q : Params) (L : Launch) (g : Nat) : W := mulW (inW Q.headRows) (ctaW L g .y)
@[expose] def colW (Q : Params) (L : Launch) (g : Nat) : W := mulW (inW Q.headCols) (ctaW L g .y)
/-- The column of the copies of half `k` (0, 64, 128, 192). -/
@[expose] def colK (Q : Params) (L : Launch) (g : Nat) (k : Nat) : W :=
  if k = 0 then colW Q L g else addW (colW Q L g) (imm k)
/-- `8 * i`, `32768 * i` and the slab index `(splits * i + ctaid.x) * 128` of counter `i`. -/
@[expose] def sh3W (i : W) : W := shlW i 3
@[expose] def sh15W (i : W) : W := shlW i 15
@[expose] def slabW (Q : Params) (L : Launch) (g : Nat) (i : W) : W :=
  shlW (madW (inW Q.splits) i (ctaW L g .x)) 7
/-- `i / 3` (signed) as computed at pcs 2365 to 2367. -/
@[expose] def qW (i : W) : W :=
  addW (mulHiW i (imm 1431655766)) (shrUW (mulHiW i (imm 1431655766)) 31)
/-- The ring slot's barrier offset, the `kv_empty` and `kv_ready` addresses, the poll parity. -/
@[expose] def barW (L : Launch) (i : W) : W := addW (baseW L) (madW (qW i) (imm (-24)) (sh3W i))
@[expose] def emptyW (L : Launch) (i : W) : W := addW (barW L i) (imm 213248)
@[expose] def fullW (L : Launch) (i : W) : W := addW (barW L i) (imm 213216)
@[expose] def parW (i : W) : W := andW (notW (qW i)) (imm 1)
/-- The block-table addresses of the round's two pages. -/
@[expose] def addr0W (Q : Params) (L : Launch) (g : Nat) (i : W) : W :=
  madWideW (shrSW (slabW Q L g i) 6) (imm 4) (btReqW Q L g)
@[expose] def addr1W (Q : Params) (L : Launch) (g : Nat) (i : W) : W :=
  add64W (addr0W Q L g i) (BitVec.ofInt 64 4)
/-- The cache row of a page word `p`. -/
@[expose] def pageRowW (Q : Params) (L : Launch) (g : Nat) (p : W) : W :=
  madW p (inW Q.pageRows) (rowW Q L g)
/-- The ring slot's tile. -/
@[expose] def tileW (L : Launch) (i : W) : W :=
  addW (baseW L) (madW (qW i) (imm (-98304)) (sh15W i))
/-- The byte offset of copy `(p, s)` in its tile. -/
@[expose] def boxOff : Fin 4 → Bool → Nat
  | 0, s => if s then 16384 else 0
  | 1, s => if s then 114688 else 98304
  | 2, s => if s then 24576 else 8192
  | 3, s => if s then 122880 else 106496
/-- The destination word of copy `(p, s)`. -/
@[expose] def dstW (L : Launch) (i : W) (p : Fin 4) (s : Bool) : W :=
  if boxOff p s = 0 then tileW L i else addW (tileW L i) (imm (boxOff p s))
/-- The column offset of copy `(p, s)` from the head's column. -/
@[expose] def colOf : Fin 4 → Bool → Nat
  | 0, s => if s then 64 else 0
  | 1, s => if s then 192 else 128
  | 2, s => if s then 64 else 0
  | 3, s => if s then 192 else 128
end Values

/-! ## Contracts and the state predicate -/

/-- **Entry contract**: the registers the dispatch provides at pc 2344. -/
structure Entry (Q : Params) (L : Launch) (g : Nat) (R0 : Nat → Option Value) : Prop where
  tid : R0 rTid = some (b32 (g % L.block))
  splits7 : R0 rSplits7 = some (b32 (Q.splits * 128 % 2 ^ 32))
  strideBt : R0 rStrideBt = some (b32 (Q.strideBt % 2 ^ 32))
  pageRows : R0 rPageRows = some (b32 (Q.pageRows % 2 ^ 32))
  headRows : R0 rHeadRows = some (b32 (Q.headRows % 2 ^ 32))
  headCols : R0 rHeadCols = some (b32 (Q.headCols % 2 ^ 32))
  splits : R0 rSplits = some (b32 (Q.splits % 2 ^ 32))
  bt : R0 rBt = some (b64 Q.btBase)
  map : R0 rMap = some (.ptr 64 true (.param (param "1")) 0)

/-- **Frame**: every register the loader does not write holds its dispatch value. -/
@[expose] def Frame (R0 : Nat → Option Value) (t : TState) : Prop :=
  ∀ r, r ∉ loaderWrites → t.regs r = R0 r

/-- The loop-carried registers of a round with counter word `i`. -/
@[expose] def LoopRegs (Q : Params) (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  t.regs rCounter = some d.counter ∧ t.regs rLimit = some d.limit ∧
  (wordOf d.counter).isSome ∧ (wordOf d.limit).isSome ∧
  t.regs rLane0 = some (.pred (decide (laneOf L g = 0))) ∧
  t.regs rSh3 = some (.bits 32 (sh3W (bits d.counter))) ∧
  t.regs rSh15 = some (.bits 32 (sh15W (bits d.counter))) ∧
  t.regs rSlab = some (.bits 32 (slabW Q L g (bits d.counter))) ∧
  t.regs rBtReq = some (.bits 64 (btReqW Q L g)) ∧
  t.regs rRow = some (.bits 32 (rowW Q L g)) ∧
  t.regs rCol = some (.bits 32 (colK Q L g 0)) ∧
  t.regs rCol64 = some (.bits 32 (colK Q L g 64)) ∧
  t.regs rCol128 = some (.bits 32 (colK Q L g 128)) ∧
  t.regs rCol192 = some (.bits 32 (colK Q L g 192))

/-- The ring head of the round: quotient, shared base, the `kv_empty` poll operands. -/
@[expose] def HeadRegs (L : Launch) (d : D) (t : TState) : Prop :=
  t.regs rQ = some (.bits 32 (qW (bits d.counter))) ∧
  t.regs rBase = some (.bits 32 (baseW L))

/-- The `kv_ready` barrier of the round. -/
@[expose] def FullReg (L : Launch) (d : D) (t : TState) : Prop :=
  t.regs rFull = some (.bits 32 (fullW L (bits d.counter)))

/-- The copies of the first page: its row, the tile, and the second page's table address. -/
@[expose] def Page0Regs (Q : Params) (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  FullReg L d t ∧
  t.regs rAddr0 = some (.bits 64 (addr0W Q L g (bits d.counter))) ∧
  t.regs rRow0 = some (.bits 32 (pageRowW Q L g (bits d.page0))) ∧
  t.regs rTile = some (.bits 32 (tileW L (bits d.counter))) ∧
  t.regs (rDst 1 false) = some (.bits 32 (dstW L (bits d.counter) 1 false))

/-- The copies of the second page. -/
@[expose] def Page1Regs (Q : Params) (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  FullReg L d t ∧
  t.regs rRow1 = some (.bits 32 (pageRowW Q L g (bits d.page1))) ∧
  t.regs rTile = some (.bits 32 (tileW L (bits d.counter)))

/-- The operands a copy `(p, s)` site reads beyond its page's registers. -/
@[expose] def CopyRegs (L : Launch) (d : D) (p : Fin 4) (s : Bool) (t : TState) : Prop :=
  t.regs (rElect p) = some (.pred true) ∧
  t.regs (rDst p s) = some (.bits 32 (dstW L (bits d.counter) p s))

/-- The page registers a site of pair `p` carries. -/
@[expose] def PairRegs (Q : Params) (L : Launch) (g : Nat) (d : D) (p : Fin 4) (t : TState) :
    Prop :=
  if p.val < 2 then Page0Regs Q L g d t else Page1Regs Q L g d t

/-- The destination prepared before the election of pair `p` (pairs 2 and 3 compute their first
destination ahead of the election). -/
@[expose] def PreElect (L : Launch) (d : D) (p : Fin 4) (t : TState) : Prop :=
  p.val < 2 ∨ t.regs (rDst p false) = some (.bits 32 (dstW L (bits d.counter) p false))

/-- **The loader state predicate.** -/
@[expose] def AtD (Q : Params) (L : Launch) (g : Nat) (R0 : Nat → Option Value) (d : D)
    (t : TState) : Prop :=
  t.pc = Site.pc d.site ∧ t.sub = subOf d ∧ t.acc = accOf d ∧ t.fault = none ∧
  Frame R0 t ∧
  match d.site with
  | .dec | .first | .second | .endBar | .inc | .dispatch => True
  | .beginBar => t.regs rCounter = some d.counter ∧ t.regs rLimit = some d.limit
  | .poll =>
    LoopRegs Q L g d t ∧ HeadRegs L d t ∧
    t.regs rBar = some (.bits 32 (barW L (bits d.counter))) ∧
    t.regs rEmpty = some (.bits 32 (emptyW L (bits d.counter))) ∧
    t.regs rPar = some (.bits 32 (parW (bits d.counter)))
  | .readyBar => LoopRegs Q L g d t ∧ HeadRegs L d t ∧ FullReg L d t
  | .arrive => LoopRegs Q L g d t ∧ HeadRegs L d t ∧ FullReg L d t ∧ laneOf L g = 0
  | .page false =>
    LoopRegs Q L g d t ∧ HeadRegs L d t ∧ FullReg L d t ∧
    t.regs rAddr0 = some (.bits 64 (addr0W Q L g (bits d.counter)))
  | .page true =>
    LoopRegs Q L g d t ∧ FullReg L d t ∧
    t.regs rAddr1 = some (.bits 64 (addr1W Q L g (bits d.counter))) ∧
    t.regs rTile = some (.bits 32 (tileW L (bits d.counter)))
  | .warpBar p => LoopRegs Q L g d t ∧ PairRegs Q L g d p t
  | .elect p => LoopRegs Q L g d t ∧ PairRegs Q L g d p t ∧ PreElect L d p t
  | .copy p s => LoopRegs Q L g d t ∧ PairRegs Q L g d p t ∧ CopyRegs L d p s t

theorem atD_pc {Q : Params} {L : Launch} {g : Nat} {R0 : Nat → Option Value} {d : D}
    {t : TState} (h : AtD Q L g R0 d t) : t.pc = Site.pc d.site := h.1

theorem atD_fault {Q : Params} {L : Launch} {g : Nat} {R0 : Nat → Option Value} {d : D}
    {t : TState} (h : AtD Q L g R0 d t) : t.fault = none := h.2.2.2.1

theorem atD_frame {Q : Params} {L : Launch} {g : Nat} {R0 : Nat → Option Value} {d : D}
    {t : TState} (h : AtD Q L g R0 d t) : Frame R0 t := h.2.2.2.2.1

/-- The guard a site's instruction may carry. -/
@[expose] def guardOk (d : D) (gd : Option (Nat × Bool)) : Prop :=
  gd = (instrAt (Site.pc d.site)).guard

/-! ## The machine -/

/-- The guards of the loader's sites: the arrival is guarded by the lane-0 predicate, the copies
by their pair's election predicate, every other site is unguarded. -/
private theorem site_guard (s : Site) :
    (instrAt (Site.pc s)).guard =
      match s with
      | .arrive => some (rLane0, false)
      | .copy p _ => some (rElect p, false)
      | _ => none := by
  cases s with
  | page u => revert u; decide +kernel
  | warpBar p => revert p; decide +kernel
  | elect p => revert p; decide +kernel
  | copy p b => revert p b; decide +kernel
  | _ => kernel_rfl

theorem guardOk_sound {Q : Params} {L : Launch} {g : Nat} {R0 : Nat → Option Value} {d : D}
    {t : TState} {gd : Option (Nat × Bool)} (h : AtD Q L g R0 d t) (hg : guardOk d gd) :
    guardHolds t gd = .ok true := by
  simp only [guardOk, site_guard] at hg
  subst hg
  obtain ⟨-, -, -, -, -, hs⟩ := h
  rcases d with ⟨s, c, n, a, b⟩
  cases s with
  | arrive =>
    obtain ⟨hl, -, -, h0⟩ := hs
    have hr := hl.2.2.2.2.1
    simp only [h0, decide_true] at hr
    simp [guardHolds, readReg, hr, bind, Except.bind, pure, Except.pure]
  | copy p s =>
    obtain ⟨-, -, hr, -⟩ := hs
    simp [guardHolds, readReg, hr, bind, Except.bind, pure, Except.pure]
  | _ => rfl

/-- **The loader machine** for thread `g`, handed the register file `R0` by the dispatch. -/
@[expose, reducible] def machine (Q : Params) (L : Launch) (g : Nat) (R0 : Nat → Option Value) :
    SiteMachine .deferred kernel Assumptions.all L g where
  D := Ref.Loader.D
  init := init
  pc d := Site.pc d.site
  sub := subOf
  acc := accOf
  AtD := AtD Q L g R0
  atD_pc h := atD_pc h
  atD_fault h := atD_fault h
  guardOk := guardOk
  guardOk_sound h hg := guardOk_sound h hg
  inv := inv L g
  next := next L g

/-- The loader can remember the entry file existentially when only a predicate of it is known. -/
@[expose, reducible] def machineFor (Q : Params) (L : Launch) (g : Nat)
    (P : (Nat → Option Value) → Prop) : SiteMachine .deferred kernel Assumptions.all L g where
  D := D
  init := init
  pc d := Site.pc d.site
  sub := subOf
  acc := accOf
  AtD d t := ∃ R, P R ∧ AtD Q L g R d t
  atD_pc h := by obtain ⟨_, _, ha⟩ := h; exact atD_pc ha
  atD_fault h := by obtain ⟨_, _, ha⟩ := h; exact atD_fault ha
  guardOk := guardOk
  guardOk_sound h hg := by obtain ⟨_, _, ha⟩ := h; exact guardOk_sound ha hg
  inv := inv L g
  next := next L g

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Loader

end
end

/-! ## Ref.SoftmaxV5Ev -/

section

public section

/-! # The continuations of the softmax events (`Ref/SoftmaxV5Ev.lean`)

A site event of the softmax code either records undefined behaviour in the state it continues
with (a load whose bytes do not rebuild a value), or continues at the next pc with no pending
access and with every register outside the instruction's writes unchanged (`EvPost`). This holds
for every event kind of the softmax sites whatever their operands are, so the deferred machine
needs no address registers to cross a site. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax
open PTX PTX.V5 PTX.V5.Core PTX.EventFrame

noncomputable section

variable {L : Launch} {g : Nat}

/-- The continuation of a site event. -/
@[expose] def EvPost (t : TState) (W : List Nat) (u : TState) : Prop :=
  (∃ f, u.fault = some f) ∨
    (u.pc = t.pc + 1 ∧ u.sub = 0 ∧ u.acc = [] ∧ u.fault = none ∧
      ∀ r, r ∉ W → u.regs r = t.regs r)

/-- A plain scalar boundary: no pending access and no fault. -/
@[expose] def Plain (t : TState) : Prop := t.sub = 0 ∧ t.acc = [] ∧ t.fault = none

theorem setRegs_fields (t : TState) :
    ∀ (ds : List Nat) (vs : List Value), (setRegs t ds vs).pc = t.pc ∧
      (setRegs t ds vs).sub = t.sub ∧ (setRegs t ds vs).acc = t.acc ∧
      (setRegs t ds vs).fault = t.fault ∧
      ∀ r, r ∉ ds → (setRegs t ds vs).regs r = t.regs r
  | [], _ => ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | _ :: _, [] => ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | d :: ds, v :: vs => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := setRegs_fields (setReg t d v) ds vs
    refine ⟨h1, h2, h3, h4, fun r hr => ?_⟩
    change (setRegs (setReg t d v) ds vs).regs r = t.regs r
    rw [h5 r (fun h => hr (List.mem_cons_of_mem _ h))]
    exact Function.update_of_ne (by intro h; subst h; exact hr List.mem_cons_self) _ _

theorem evPost_next {t : TState} {W : List Nat} (hp : Plain t) : EvPost t W (PTX.next t) :=
  .inr ⟨rfl, hp.1, hp.2.1, hp.2.2, fun _ _ => rfl⟩

theorem evPost_next_setRegs {t : TState} {W ds : List Nat} {vs : List Value} (hp : Plain t)
    (hd : ∀ r ∈ ds, r ∈ W) : EvPost t W (setRegs (PTX.next t) ds vs) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := setRegs_fields (PTX.next t) ds vs
  exact .inr ⟨h1, h2.trans hp.1, h3.trans hp.2.1, h4.trans hp.2.2,
    fun r hr => (h5 r (fun h => hr (hd r h))).trans rfl⟩

theorem evPost_next_setReg {t : TState} {W : List Nat} {d : Nat} {v : Value} (hp : Plain t)
    (hd : d ∈ W) : EvPost t W (PTX.next (setReg t d v)) :=
  .inr ⟨rfl, hp.1, hp.2.1, hp.2.2, fun r hr =>
    Function.update_of_ne (by intro h; subst h; exact hr hd) _ _⟩

/-! ## Event kinds -/

theorem frame_widen {P : TState → Prop} {A : List Assumption} {pc : Nat} {m : Tmpl}
    (h : CallbackFrame P m) : CallbackFrame P (widenMbarScope A pc m) := by
  unfold widenMbarScope
  split
  · cases m
    all_goals try exact h
    case arrive m tx t count release scope =>
      cases release <;> cases scope <;> exact h
    case wait m parity k acquire scope =>
      cases acquire <;> cases scope <;> exact h
  · exact h

theorem frame_setMaxReg {t : TState} {W : List Nat} {inc : Bool} {n : Nat} (hp : Plain t) :
    CallbackFrame (EvPost t W) (SetMaxNReg.tmpl t inc n) := by
  unfold SetMaxNReg.tmpl
  split
  · exact evPost_next hp
  · trivial

theorem frame_bar {t : TState} {W : List Nat} {a : Opnd} {n : Option Opnd} {mode : BarMode}
    (hp : Plain t) : CallbackFrame (EvPost t W) (barTmpl L g t a n mode) := by
  unfold barTmpl
  repeat' split
  all_goals first | trivial | exact evPost_next hp

theorem frame_shfl {t : TState} {W : List Nat} {mode : ShflMode} {d : Nat} {p : Option Nat}
    {a b c mask : Opnd} (hp : Plain t) (hd : d ∈ W) (hpw : ∀ q, p = some q → q ∈ W) :
    CallbackFrame (EvPost t W) (shflTmpl L g t mode d p a b c mask) := by
  cases p with
  | none =>
    unfold shflTmpl
    repeat' split
    all_goals first | trivial | exact fun _ _ => evPost_next_setReg hp hd
  | some q =>
    have hq := hpw q rfl
    unfold shflTmpl
    repeat' split
    all_goals try trivial
    intro recv ok
    refine .inr ⟨rfl, hp.1, hp.2.1, hp.2.2, fun r hr => ?_⟩
    have h1 : r ≠ q := fun h => hr (h ▸ hq)
    have h2 : r ≠ d := fun h => hr (h ▸ hd)
    simp only [Option.some.injEq] at *
    subst_vars
    simp only [PTX.next, setReg]
    rw [Function.update_of_ne h1, Function.update_of_ne h2]

theorem frame_load {A : List Assumption} {t : TState} {W : List Nat} {sp : Space} {nc : Bool}
    {w base : Nat} {off : Int} {d : Nat} (hp : Plain t) (hd : d ∈ W) :
    CallbackFrame (EvPost t W) (loadTmpl A L g t sp nc w [d] base off) := by
  have key : ∀ bs, EvPost t W (afterLoad t [d] bs) := by
    intro bs
    unfold afterLoad
    split
    · exact .inl ⟨_, rfl⟩
    · rename_i v _
      have hs : ¬ (t.sub + 1 < [d].length) := by simp [hp.1]
      simp only [hs, ↓reduceIte]
      obtain ⟨h1, -, -, h4, h5⟩ := setRegs_fields t [d] (t.acc ++ [v])
      exact .inr ⟨by simp, rfl, rfl, by simp [h4, hp.2.2], fun r hr => by
        simp only; exact h5 r (by simp only [List.mem_singleton]; intro h; subst h; exact hr hd)⟩
  unfold loadTmpl
  repeat' split
  all_goals trivial

theorem frame_store {t : TState} {W : List Nat} {sp : Space} {w base : Nat} {off : Int}
    {o : Opnd} (hp : Plain t) :
    CallbackFrame (EvPost t W) (storeTmpl L g t sp w base off [o]) := by
  have hs : ¬ (t.sub + 1 < [o].length) := by simp [hp.1]
  have key : EvPost t W (afterStore t [o]) := by
    unfold afterStore
    simp only [hs, ↓reduceIte]
    exact .inr ⟨rfl, rfl, hp.2.1, hp.2.2, fun _ _ => rfl⟩
  unfold storeTmpl
  repeat' split
  all_goals trivial

theorem frame_wait {A : List Assumption} {t : TState} {W : List Nat} {p base : Nat} {off : Int}
    {par : Opnd} {acq : Bool} {sc : MbarScope} (hp : Plain t) (hd : p ∈ W) :
    CallbackFrame (EvPost t W)
      (widenMbarScope A t.pc (tmaTmpl L g t (.mbarWait p base off par acq sc))) := by
  have inner : CallbackFrame (EvPost t W) (tmaTmpl L g t (.mbarWait p base off par acq sc)) := by
    simp only [tmaTmpl]
    apply ofExec_frame
    apply allOk_bind; intro m
    apply allOk_bind; intro q
    exact fun ok => evPost_next_setReg hp hd
  exact frame_widen inner

theorem frame_arrive {A : List Assumption} {t : TState} {W : List Nat} {base : Nat} {off : Int}
    {tx count : Opnd} {cl rel : Bool} {sc : MbarScope} (hp : Plain t) :
    CallbackFrame (EvPost t W)
      (widenMbarScope A t.pc (tmaTmpl L g t (.mbarArrive base off tx count cl rel sc none))) := by
  have inner : CallbackFrame (EvPost t W)
      (tmaTmpl L g t (.mbarArrive base off tx count cl rel sc none)) := by
    simp only [tmaTmpl]
    apply ofExec_frame
    split <;>
    · apply allOk_bind; intro m
      apply allOk_bind; intro x
      apply allOk_bind; intro n
      exact evPost_next hp
  exact frame_widen inner

theorem frame_tcLd {t : TState} {W ds : List Nat} {ta : Nat} {sh : TcShape} (hp : Plain t)
    (hd : ∀ r ∈ ds, r ∈ W) :
    CallbackFrame (EvPost t W) (tcTmpl L g t (.tcLd ds ta sh none)) := by
  cases sh with
  | packed16 s =>
    simp only [tcTmpl]
    apply ofExec_frame
    repeat' first
      | (apply allOk_bind; intro _)
      | (intro _; exact evPost_next_setRegs hp hd)
      | split
  | _ =>
    simp only [tcTmpl]
    apply ofExec_frame
    repeat' first
      | (apply allOk_bind; intro _)
      | (intro _; exact evPost_next_setRegs hp hd)
      | split

theorem frame_tcWaitLd {t : TState} {W : List Nat} (hp : Plain t) :
    CallbackFrame (EvPost t W) (tcTmpl L g t .tcWaitLd) := by
  simp only [tcTmpl]
  apply ofExec_frame
  repeat' first | (apply allOk_bind; intro _) | split | exact evPost_next hp

theorem frame_tcWaitSt {t : TState} {W : List Nat} (hp : Plain t) :
    CallbackFrame (EvPost t W) (tcTmpl L g t .tcWaitSt) := by
  simp only [tcTmpl]
  apply ofExec_frame
  repeat' first | (apply allOk_bind; intro _) | split | exact evPost_next hp

theorem frame_tcSt {t : TState} {W : List Nat} {ta : Nat} {ss : List Opnd} {sh : TcShape}
    (hp : Plain t) : CallbackFrame (EvPost t W) (tcTmpl L g t (.tcSt ta ss sh)) := by
  cases sh with
  | packed16 s =>
    simp only [tcTmpl]
    apply ofExec_frame
    repeat' first | (apply allOk_bind; intro _) | split | exact evPost_next hp
  | _ =>
    simp only [tcTmpl]
    apply ofExec_frame
    repeat' first | (apply allOk_bind; intro _) | split | exact evPost_next hp

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax

end
end

/-! ## Ref.SoftmaxV5Base -/

section

public section

/-! # The softmax machine's registers and site steps (`Ref/SoftmaxV5Base.lean`)

The register anchors of `Ref/Softmax.lean` as numbers, the write set of the softmax code, the
register part `AtR` of the state predicate, and the combinator `stepAt_of` that turns a site
event and a crossing to the successor into the machine's step obligation. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax
open PTX PTX.V5 PTX.V5.Core PTX.EventFrame PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

noncomputable section

/-! ## Anchors -/

theorem regs_in : rTid = 462 ∧ rQlen = 481 ∧ rSplit = 478 ∧ rNbias = 483 ∧ rBlocks = 486 ∧
    rLimitW = 487 ∧ rSplits = 532 ∧ rHead = 490 ∧ rLead = 177 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

theorem regs_early : rTok = 496 ∧ rHeadRow = 497 ∧ rValid = 175 ∧ rCol = 1956 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> kernel_rfl

theorem regs_loop : rBlk = 1958 ∧ rLim = 1959 ∧ rI = 2446 ∧ rN = 1913 ∧ rN1 = 502 ∧
    rI1 = 1993 ∧ rSkip = 173 ∧ rPar0 = 1760 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

/-- Rewrite the register anchors to numbers. -/
macro "soft_regs" : tactic => `(tactic|
  simp only [regs_in, regs_early, regs_loop] at *)

/-! ## The write set -/

theorem mem_writes {pc r : Nat} (hpc : pc ∈ regionPcs) (hr : r ∈ writesOf (instrAt pc).op) :
    r ∈ softmaxWrites :=
  List.mem_flatMap.mpr ⟨pc, hpc, hr⟩

theorem mem_region {pc : Nat} (h : (574 ≤ pc ∧ pc < 2332) ∨ (2560 ≤ pc ∧ pc < 2566)) :
    pc ∈ regionPcs := by
  simp only [regionPcs, List.mem_append, List.mem_range'_1]
  omega

/-- The local writes of a stretch of the softmax code are softmax writes. -/
theorem writes_of {a b : Nat} (h : (574 ≤ a ∧ b ≤ 2332) ∨ (2560 ≤ a ∧ b ≤ 2566)) :
    ∀ pc, a ≤ pc → pc < b → ∀ r ∈ Proof.writesRegs (instrAt pc).op, r ∈ softmaxWrites :=
  fun _ h1 h2 _ hr => mem_writes (mem_region (by omega)) (List.mem_append_left _ hr)

/-- The writes of a site event are softmax writes. -/
theorem event_writes {pc : Nat} (h : (574 ≤ pc ∧ pc < 2332) ∨ (2560 ≤ pc ∧ pc < 2566)) :
    ∀ r ∈ writesOf (instrAt pc).op, r ∈ softmaxWrites :=
  fun _ hr => mem_writes (mem_region h) hr

/-! ## The register part of the state predicate -/

/-- The register part of `AtD`. -/
@[expose] def AtR (e : Entry) (L : Launch) (g : Nat) (R0 : Nat → Option Value) (d : D)
    (R : Nat → Option Value) : Prop :=
  Frame R0 { regs := R } ∧ Ctl e L g d { regs := R } ∧
    (Guarded d.site → R (guardAt (Site.pc d.site)) = some (.pred true))

theorem atD_of {e : Entry} {L : Launch} {g : Nat} {R0 : Nat → Option Value} {d : D}
    {t : TState} (hpc : t.pc = Site.pc d.site) (hs : t.sub = 0) (ha : t.acc = [])
    (hf : t.fault = none) (h : AtR e L g R0 d t.regs) : AtD e L g R0 d t :=
  ⟨hpc, hs, ha, hf, h⟩

theorem atR_of {e : Entry} {L : Launch} {g : Nat} {R0 : Nat → Option Value} {d : D}
    {t : TState} (h : AtD e L g R0 d t) : AtR e L g R0 d t.regs :=
  h.2.2.2.2

/-! ## Site steps -/

section Steps
variable {e : Entry} {L : Launch} {g : Nat} {R0 : Nat → Option Value}

/-- **The strict post of a site**: every continuing firing of the site instruction stops the
machine or reaches its successor's state predicate, or a state whose undefined behaviour is local
(`LocUb`), never a site event. -/
@[expose] def PostL (e : Entry) (L : Launch) (g : Nat) (R0 : Nat → Option Value) (d : D) :
    Prop :=
  ∀ {t ev u} (ins : Instr), AtD e L g R0 d t → Inv e (g % L.block) d →
    kernel.code[Site.pc d.site]? = some ins →
    Fires (Site.pc d.site) (eventTmpl Assumptions.all L g t ins.op) ev (some u) →
    Proof.Softmax.Control.next e L g d ev = some none ∨
    ∃ d', Proof.Softmax.Control.next e L g d ev = some (some d') ∧ Inv e (g % L.block) d' ∧
      ∃ u', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u u' ∧
        (AtD e L g R0 d' u' ∨ ∃ f, out kernel Assumptions.all L g u' = .ev (.ub f) ∧ LocUb u')

/-- The machine's step obligation at a site together with its strict post. -/
@[expose] def StepAtL (e : Entry) (L : Launch) (g : Nat) (R0 : Nat → Option Value) (d : D) :
    Prop :=
  (machine e L g R0).StepAt d ∧ PostL e L g R0 d

/-- **The site combinator**: a non-local site whose every continuing firing stops the machine or
reaches its successor's registers. -/
theorem stepAt_of {d : D} {ins : Instr} (hcode : kernel.code[Site.pc d.site]? = some ins)
    (hloc : ins.op.isLocal = false) (hg : guardOk d ins.guard)
    (hpost : ∀ {t ev u}, AtD e L g R0 d t → Inv e (g % L.block) d →
      Fires (Site.pc d.site) (eventTmpl Assumptions.all L g t ins.op) ev (some u) →
      Proof.Softmax.Control.next e L g d ev = some none ∨
      ∃ d', Proof.Softmax.Control.next e L g d ev = some (some d') ∧ Inv e (g % L.block) d' ∧
        ReachesL L g u (Site.pc d'.site) (AtR e L g R0 d')) :
    StepAtL e L g R0 d := by
  refine ⟨⟨fun _ => ⟨ins, hcode, hloc, hg⟩, ?_⟩, ?_⟩
  · intro t ev u ins' ha hi hc hf
    obtain rfl : ins' = ins := Option.some.inj (hc.symm.trans hcode)
    rcases hpost ha hi hf with hn | ⟨d', hn, hi', u', hu, hr⟩
    · exact .inl (.inl hn)
    · refine .inl (.inr ⟨d', u', hn, hu, ?_⟩)
      rcases hr with ⟨h1, h2, h3, h4, h5⟩ | ⟨f, hub, -⟩
      · exact .inl ⟨atD_of h1 h2 h3 h4 h5, hi'⟩
      · exact .inr ⟨f, hub⟩
  · intro t ev u ins' ha hi hc hf
    obtain rfl : ins' = ins := Option.some.inj (hc.symm.trans hcode)
    rcases hpost ha hi hf with hn | ⟨d', hn, hi', u', hu, hr⟩
    · exact .inl hn
    · refine .inr ⟨d', hn, hi', u', hu, ?_⟩
      rcases hr with ⟨h1, h2, h3, h4, h5⟩ | hub
      · exact .inl (atD_of h1 h2 h3 h4 h5)
      · exact .inr hub

/-- The continuation of a site event either faults or keeps the registers outside the event's
writes. -/
theorem event_post {d : D} {ins : Instr} {t u : TState} {evt : Event}
    (hframe : CallbackFrame (EvPost t (writesOf ins.op))
      (eventTmpl Assumptions.all L g t ins.op))
    (hf : Fires (Site.pc d.site) (eventTmpl Assumptions.all L g t ins.op) evt (some u)) :
    EvPost t (writesOf ins.op) u :=
  callbackFrame_fires hframe hf

/-- From a site event's continuation, a crossing from the next pc reaches the successor. -/
theorem reaches_of_post {t u : TState} {W : List Nat} {b : Nat}
    {P Q : (Nat → Option Value) → Prop} (hev : EvPost t W u)
    (hP : ∀ R, (∀ r, r ∉ W → R r = t.regs r) → P R) (hseg : SegL L g (t.pc + 1) b P Q) :
    ReachesL L g u b Q := by
  rcases hev with ⟨f, hf⟩ | ⟨h1, h2, h3, h4, h5⟩
  · exact reachesL_fault hf
  · exact hseg u h1 h2 h3 h4 (hP _ h5)

end Steps

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax

end
end

/-! ## Ref.PrologueV5Init -/

section

public section

/-! # The prologue's V5 steps: the twelve elections and mbarrier initializations

Warp 0 initializes the twelve mbarriers: before mbarrier `j` the four data warps elect a lane
(`elect.sync`, `Site.el j`), `p = (warp == 0) && elected` guards the `mbarrier.init` (`Site.init j`)
of the address `global_smem + mbarOff j`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Prologue
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open Proof.Prologue
open Proof.Prologue.Control (D)

noncomputable section
set_option maxRecDepth 8192

variable {Q : Params} {L : Launch} {g : Nat} {w : Value} {m : Mem0}

/-! ## The code of the elections -/

/-- The election's lane register (`%r204`, `%r206`, ..., `%r216`). -/
private def elDst (j : Fin 12) : Nat := if j.val = 0 then 665 else 666 + j.val

private def elIns : Fin 12 → Instr
  | 0 => Cert.Shard0.instr_elect_0 | 1 => Cert.Shard0.instr_elect_1
  | 2 => Cert.Shard0.instr_elect_2 | 3 => Cert.Shard0.instr_elect_3
  | 4 => Cert.Shard0.instr_elect_4 | 5 => Cert.Shard0.instr_elect_5
  | 6 => Cert.Shard0.instr_elect_6 | 7 => Cert.Shard0.instr_elect_7
  | 8 => Cert.Shard0.instr_elect_8 | 9 => Cert.Shard0.instr_elect_9
  | 10 => Cert.Shard0.instr_elect_10 | 11 => Cert.Shard0.instr_elect_11

private theorem el_code : ∀ j : Fin 12, kernel.code[Site.pc (.el j)]? = some (elIns j)
  | 0 => Cert.Shard0.code_elect_0 | 1 => Cert.Shard0.code_elect_1
  | 2 => Cert.Shard0.code_elect_2 | 3 => Cert.Shard0.code_elect_3
  | 4 => Cert.Shard0.code_elect_4 | 5 => Cert.Shard0.code_elect_5
  | 6 => Cert.Shard0.code_elect_6 | 7 => Cert.Shard0.code_elect_7
  | 8 => Cert.Shard0.code_elect_8 | 9 => Cert.Shard0.code_elect_9
  | 10 => Cert.Shard0.code_elect_10 | 11 => Cert.Shard0.code_elect_11

private theorem el_op (j : Fin 12) :
    (elIns j).op = .warp ⟨.elect, none, [some (elDst j), some (41 + j.val)], [],
      some (.imm (-1))⟩ := by
  fin_cases j <;> rfl

private def initIns : Fin 12 → Instr
  | 0 => Cert.Shard0.instr_mbarInit_0 | 1 => Cert.Shard0.instr_mbarInit_1
  | 2 => Cert.Shard0.instr_mbarInit_2 | 3 => Cert.Shard0.instr_mbarInit_3
  | 4 => Cert.Shard0.instr_mbarInit_4 | 5 => Cert.Shard0.instr_mbarInit_5
  | 6 => Cert.Shard0.instr_mbarInit_6 | 7 => Cert.Shard0.instr_mbarInit_7
  | 8 => Cert.Shard0.instr_mbarInit_8 | 9 => Cert.Shard0.instr_mbarInit_9
  | 10 => Cert.Shard0.instr_mbarInit_10 | 11 => Cert.Shard0.instr_mbarInit_11

private theorem init_code : ∀ j : Fin 12, kernel.code[Site.pc (.init j)]? = some (initIns j)
  | 0 => Cert.Shard0.code_mbarInit_0 | 1 => Cert.Shard0.code_mbarInit_1
  | 2 => Cert.Shard0.code_mbarInit_2 | 3 => Cert.Shard0.code_mbarInit_3
  | 4 => Cert.Shard0.code_mbarInit_4 | 5 => Cert.Shard0.code_mbarInit_5
  | 6 => Cert.Shard0.code_mbarInit_6 | 7 => Cert.Shard0.code_mbarInit_7
  | 8 => Cert.Shard0.code_mbarInit_8 | 9 => Cert.Shard0.code_mbarInit_9
  | 10 => Cert.Shard0.code_mbarInit_10 | 11 => Cert.Shard0.code_mbarInit_11

private theorem init_ins (j : Fin 12) :
    initIns j = ⟨some (26 + j.val, false), .mbarInit (613 + j.val) 0 (.imm 1)⟩ := by
  fin_cases j <;> rfl

/-- The local instructions from election `j` to the guarded initialization. -/
private def elPath : Fin 12 → List (Nat × Instr)
  | 0 => Cert.Paths0.path_entry_8 | 1 => Cert.Paths0.path_entry_9
  | 2 => Cert.Paths0.path_entry_10 | 3 => Cert.Paths0.path_entry_11
  | 4 => Cert.Paths0.path_entry_12 | 5 => Cert.Paths0.path_entry_13
  | 6 => Cert.Paths0.path_entry_14 | 7 => Cert.Paths0.path_entry_15
  | 8 => Cert.Paths0.path_entry_16 | 9 => Cert.Paths0.path_entry_17
  | 10 => Cert.Paths0.path_entry_18 | 11 => Cert.Paths0.path_entry_19

private theorem elPath_ok : ∀ j : Fin 12, checkCodeTable kernel (elPath j)
  | 0 => Cert.Paths0.path_entry_8_ok | 1 => Cert.Paths0.path_entry_9_ok
  | 2 => Cert.Paths0.path_entry_10_ok | 3 => Cert.Paths0.path_entry_11_ok
  | 4 => Cert.Paths0.path_entry_12_ok | 5 => Cert.Paths0.path_entry_13_ok
  | 6 => Cert.Paths0.path_entry_14_ok | 7 => Cert.Paths0.path_entry_15_ok
  | 8 => Cert.Paths0.path_entry_16_ok | 9 => Cert.Paths0.path_entry_17_ok
  | 10 => Cert.Paths0.path_entry_18_ok | 11 => Cert.Paths0.path_entry_19_ok

/-- The guarded initialization of mbarrier `j`, skipped. -/
private theorem initSkip (j : Fin 12) :
    checkCodeTable kernel (elPath j ++ [(Site.pc (.init j), initIns j)]) :=
  Step.checkCodeTable_append (elPath_ok j) (Step.checkCodeTable_cons (init_code j)
    Step.checkCodeTable_nil)

/-! ## The election steps -/

private theorem el_next_init {j : Fin 12} {a b c : Value} {e : Bool} {f : Value} {mask inst : Nat}
    {leader : Nat} (hw : (decide (g % L.block < 32) && (laneOf L g == leader)) = true) :
    next Q L g ⟨.el j, a, b, c, e, f⟩ ⟨Site.pc (.el j), .elect mask inst leader⟩ =
      some (some ⟨.init j, a, b, c, laneOf L g == leader, f⟩) := by
  simp [next, hw]

private theorem el_next_skip {j : Fin 12} {a b c : Value} {e : Bool} {f : Value} {mask inst : Nat}
    {leader : Nat} (hw : (decide (g % L.block < 32) && (laneOf L g == leader)) = false) :
    next Q L g ⟨.el j, a, b, c, e, f⟩ ⟨Site.pc (.el j), .elect mask inst leader⟩ =
      some (some ⟨afterInit j, a, b, c, laneOf L g == leader, f⟩) := by
  simp [next, hw]

set_option hygiene false in
/-- The walk from election `j` to its guarded initialization, and the concrete state there. -/
local macro "el_init" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  dsimp only [elPath, Cert.Paths0.path_entry_8, Cert.Paths0.path_entry_9,
    Cert.Paths0.path_entry_10, Cert.Paths0.path_entry_11, Cert.Paths0.path_entry_12,
    Cert.Paths0.path_entry_13, Cert.Paths0.path_entry_14, Cert.Paths0.path_entry_15,
    Cert.Paths0.path_entry_16, Cert.Paths0.path_entry_17, Cert.Paths0.path_entry_18,
    Cert.Paths0.path_entry_19]
  pwalk [h40, $ts,*]
  apply walk_nil
  refine ⟨⟨R0, rfl, rfl, rfl, rfl, hR, by pframe hF, ?_⟩, ?_⟩
  · refine ⟨coords_keep hco (by pkeep), request_keep hrq (by pkeep), ?_, ?_⟩
    · refine mbars_succ (by decide) hmb ?_ ?_ ?_
      · pval [$ts,*]
      · pword [mbarOff, $ts,*]
      · pkeepm
    · simp only [rInitG]
      pval []
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
    exact ⟨(show Inv _ _ from ⟨hw.1, by simp [hw.2]⟩), payload_keep hpay h130 rfl rfl⟩))

set_option hygiene false in
/-- The walk from election `j` over its skipped initialization to the next site. -/
local macro "el_skip" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  dsimp only [elPath, initIns, Cert.Paths0.path_entry_8, Cert.Paths0.path_entry_9,
    Cert.Paths0.path_entry_10, Cert.Paths0.path_entry_11, Cert.Paths0.path_entry_12,
    Cert.Paths0.path_entry_13, Cert.Paths0.path_entry_14, Cert.Paths0.path_entry_15,
    Cert.Paths0.path_entry_16, Cert.Paths0.path_entry_17, Cert.Paths0.path_entry_18,
    Cert.Paths0.path_entry_19, Cert.Shard0.instr_mbarInit_0, Cert.Shard0.instr_mbarInit_1,
    Cert.Shard0.instr_mbarInit_2, Cert.Shard0.instr_mbarInit_3, Cert.Shard0.instr_mbarInit_4,
    Cert.Shard0.instr_mbarInit_5, Cert.Shard0.instr_mbarInit_6, Cert.Shard0.instr_mbarInit_7,
    Cert.Shard0.instr_mbarInit_8, Cert.Shard0.instr_mbarInit_9, Cert.Shard0.instr_mbarInit_10,
    Cert.Shard0.instr_mbarInit_11, List.cons_append, List.nil_append]
  pwalk [h40, hw, $ts,*]
  apply walk_nil
  refine ⟨⟨R0, rfl, rfl, rfl, rfl, hR, by pframe hF, ?_⟩, ?_⟩
  · simp only [afterInit, Regs, Fin.isValue, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte]
    refine ⟨coords_keep hco (by pkeep), request_keep hrq (by pkeep), ?_⟩
    first
      | exact fun _ => mbars_succ (by decide) hmb (by pval [$ts,*]) (by pword [mbarOff, $ts,*])
          (by pkeepm)
      | exact mbars_succ (by decide) hmb (by pval [$ts,*]) (by pword [mbarOff, $ts,*])
          (by pkeepm)
  · exact ⟨by simp [Inv, afterInit], payload_keep hpay h130 rfl rfl⟩))

/-- The walks after election `j`, from the state the election leaves. -/
private def ElWalk (Q : Params) (L : Launch) (g : Nat) (w : Value) (j : Fin 12) : Prop :=
  ∀ {R0 regs : Nat → Option Value} {cf : Option Bool} {leader : Nat} {a b c : Value} {e : Bool}
    {f : Value}, Entry Q L g w R0 →
    Frame R0 ⟨Site.pc (.el j), regs, cf, 0, [], none⟩ →
    Coords L g ⟨Site.pc (.el j), regs, cf, 0, [], none⟩ →
    Request Q L g ⟨.el j, a, b, c, e, f⟩ ⟨Site.pc (.el j), regs, cf, 0, [], none⟩ →
    (j.val ≠ 0 → Mbars L j.val ⟨Site.pc (.el j), regs, cf, 0, [], none⟩) →
    (j.val ≠ 0 → regs 666 = some (u32 L.sharedBase)) →
    regs 40 = some (.pred (decide (tidOf L g < 32))) →
    Payload ⟨.el j, a, b, c, e, f⟩ → 130 ≤ Site.pc (.el j) →
    ((decide (g % L.block < 32) && (laneOf L g == leader)) = true →
      Walk L g (elPath j) ⟨Site.pc (.el j) + 1, toRegsOver [(41 + j.val,
        .pred (laneOf L g == leader)), (elDst j, .bits 32 (BitVec.ofNat 64 leader))] regs, cf, 0,
        [], none⟩ (fun t' => AtD Q L g w ⟨.init j, a, b, c, laneOf L g == leader, f⟩ t' ∧
          inv L g ⟨.init j, a, b, c, laneOf L g == leader, f⟩)) ∧
    ((decide (g % L.block < 32) && (laneOf L g == leader)) = false →
      Walk L g (elPath j ++ [(Site.pc (.init j), initIns j)]) ⟨Site.pc (.el j) + 1,
        toRegsOver [(41 + j.val, .pred (laneOf L g == leader)),
          (elDst j, .bits 32 (BitVec.ofNat 64 leader))] regs, cf, 0, [], none⟩
        (fun t' => AtD Q L g w ⟨afterInit j, a, b, c, laneOf L g == leader, f⟩ t' ∧
          inv L g ⟨afterInit j, a, b, c, laneOf L g == leader, f⟩))

private theorem elWalk0 : ElWalk Q L g w 0 := by
  intro R0 regs cf leader a b c e f hR hF hco hrq hmb hmb' h40 hpay h130
  constructor
  · intro hw
    el_init []
  · intro hw
    el_skip []

private theorem elWalk1 : ElWalk Q L g w 1 := by
  intro R0 regs cf leader a b c e f hR hF hco hrq hmb hmb' h40 hpay h130
  constructor
  · intro hw
    have h666 := hmb' (by decide)
    el_init [h666]
  · intro hw
    have h666 := hmb' (by decide)
    el_skip [h666]

private theorem elWalk2 : ElWalk Q L g w 2 := by
  intro R0 regs cf leader a b c e f hR hF hco hrq hmb hmb' h40 hpay h130
  constructor
  · intro hw
    have h666 := hmb' (by decide)
    el_init [h666]
  · intro hw
    have h666 := hmb' (by decide)
    el_skip [h666]

private theorem elWalk3 : ElWalk Q L g w 3 := by
  intro R0 regs cf leader a b c e f hR hF hco hrq hmb hmb' h40 hpay h130
  constructor
  · intro hw
    have h666 := hmb' (by decide)
    el_init [h666]
  · intro hw
    have h666 := hmb' (by decide)
    el_skip [h666]

private theorem elWalk4 : ElWalk Q L g w 4 := by
  intro R0 regs cf leader a b c e f hR hF hco hrq hmb hmb' h40 hpay h130
  constructor
  · intro hw
    have h666 := hmb' (by decide)
    el_init [h666]
  · intro hw
    have h666 := hmb' (by decide)
    el_skip [h666]

private theorem elWalk5 : ElWalk Q L g w 5 := by
  intro R0 regs cf leader a b c e f hR hF hco hrq hmb hmb' h40 hpay h130
  constructor
  · intro hw
    have h666 := hmb' (by decide)
    el_init [h666]
  · intro hw
    have h666 := hmb' (by decide)
    el_skip [h666]

private theorem elWalk6 : ElWalk Q L g w 6 := by
  intro R0 regs cf leader a b c e f hR hF hco hrq hmb hmb' h40 hpay h130
  constructor
  · intro hw
    have h666 := hmb' (by decide)
    el_init [h666]
  · intro hw
    have h666 := hmb' (by decide)
    el_skip [h666]

private theorem elWalk7 : ElWalk Q L g w 7 := by
  intro R0 regs cf leader a b c e f hR hF hco hrq hmb hmb' h40 hpay h130
  constructor
  · intro hw
    have h666 := hmb' (by decide)
    el_init [h666]
  · intro hw
    have h666 := hmb' (by decide)
    el_skip [h666]

private theorem elWalk8 : ElWalk Q L g w 8 := by
  intro R0 regs cf leader a b c e f hR hF hco hrq hmb hmb' h40 hpay h130
  constructor
  · intro hw
    have h666 := hmb' (by decide)
    el_init [h666]
  · intro hw
    have h666 := hmb' (by decide)
    el_skip [h666]

private theorem elWalk9 : ElWalk Q L g w 9 := by
  intro R0 regs cf leader a b c e f hR hF hco hrq hmb hmb' h40 hpay h130
  constructor
  · intro hw
    have h666 := hmb' (by decide)
    el_init [h666]
  · intro hw
    have h666 := hmb' (by decide)
    el_skip [h666]

private theorem elWalk10 : ElWalk Q L g w 10 := by
  intro R0 regs cf leader a b c e f hR hF hco hrq hmb hmb' h40 hpay h130
  constructor
  · intro hw
    have h666 := hmb' (by decide)
    el_init [h666]
  · intro hw
    have h666 := hmb' (by decide)
    el_skip [h666]

private theorem elWalk11 : ElWalk Q L g w 11 := by
  intro R0 regs cf leader a b c e f hR hF hco hrq hmb hmb' h40 hpay h130
  constructor
  · intro hw
    have h666 := hmb' (by decide)
    el_init [h666]
  · intro hw
    have h666 := hmb' (by decide)
    el_skip [h666]

private theorem elWalk_all : ∀ j : Fin 12, ElWalk Q L g w j
  | 0 => elWalk0
  | 1 => elWalk1
  | 2 => elWalk2
  | 3 => elWalk3
  | 4 => elWalk4
  | 5 => elWalk5
  | 6 => elWalk6
  | 7 => elWalk7
  | 8 => elWalk8
  | 9 => elWalk9
  | 10 => elWalk10
  | 11 => elWalk11

/-- **Election `j`**: the elected lane of warp 0 goes to the initialization of mbarrier `j`, the
others skip it. -/
theorem step_el (j : Fin 12) (a b c : Value) (e : Bool) (f : Value) :
    StepAtR Q L g w ⟨.el j, a, b, c, e, f⟩ := by
  refine stepAt_reach (el_code j) (by rw [el_op]; rfl) (fun _ => .inl (by fin_cases j <;> rfl))
    ?_
  intro t ev u ha hi hf
  rw [el_op] at hf
  obtain ⟨mask, inst, leader, rfl, rfl⟩ := elect_fires hf
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hco, hrq, hmb⟩ := ha
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain rfl : pc = Site.pc (.el j) := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h40, -⟩ := request_iff.mp hrq
  have hmb' : j.val ≠ 0 → regs 666 = some (u32 L.sharedBase) := fun h =>
    (mbars_iff.mp (hmb h)).1
  rw [next_setReg2_over]
  have h130 : 130 ≤ Site.pc (.el j) := by fin_cases j <;> decide
  obtain ⟨hinit, hskip⟩ := elWalk_all j hR hF hco hrq hmb hmb' h40 hi.2 h130
    (leader := leader)
  by_cases hw : (decide (g % L.block < 32) && (laneOf L g == leader)) = true
  · exact post_walk (el_next_init hw) (elPath_ok j) (hinit hw)
  · simp only [Bool.not_eq_true] at hw
    exact post_walk (el_next_skip hw) (initSkip j) (hskip hw)

/-- **Initialization `j`** (warp 0's elected lane): the next election, or the fence. -/
theorem step_init (j : Fin 12) (a b c : Value) (e : Bool) (f : Value) :
    StepAtR Q L g w ⟨.init j, a, b, c, e, f⟩ := by
  refine stepAt_reach (init_code j) (by rw [init_ins]; rfl) (fun hi => .inr ⟨rfl, ?_, ?_⟩) ?_
  · show (initIns j).guard = some (regInitG j, false)
    rw [init_ins, rInitG]
  · obtain ⟨⟨h1, h2⟩, -⟩ := hi
    have h2' : e = true := h2
    simp only [guardVal, decide_eq_true h1, h2', Bool.and_self]
  intro t ev u ha hi hf
  rw [init_ins] at hf
  obtain rfl := init_fires hf
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hco, hrq, hmb, -⟩ := ha
  have h130 : 130 ≤ Site.pc (.init j) := by fin_cases j <;> decide
  refine .inr (.inl ⟨⟨afterInit j, a, b, c, e, f⟩, rfl, reach_here ⟨⟨R0, ?_, ?_, hacc,
    hfl, hR, hF, ?_⟩, ?_, payload_keep hi.2 h130 rfl rfl⟩⟩)
  · show t.pc + 1 = _
    rw [hpc]
    fin_cases j <;> rfl
  · show t.sub = _
    rw [hsub]
    fin_cases j <;> rfl
  · fin_cases j <;> first
      | exact ⟨hco, hrq, fun _ => hmb⟩
      | exact ⟨hco, hrq, hmb⟩
  · fin_cases j <;> exact trivial

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.Prologue

end

end

/-! ## Ref.SoftmaxV5Cross -/

section

public section

/-! # Crossing tools of the softmax code (`Ref/SoftmaxV5Cross.lean`)

The register predicates the crossings carry, their stability across havoc stretches, the frame of
an evaluated path, and the hand-off inputs read from the frame. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

noncomputable section

variable {L : Launch} {g : Nat}

/-! ## Stability -/

theorem stable_frame {keep : List Nat} {R0 : Nat → Option Value} :
    Stable keep softmaxWrites (fun R => Frame R0 { regs := R }) :=
  fun _ _ _ hW hF r hr => (hW r hr).trans (hF r hr)

theorem stable_and {keep W : List Nat} {P Q : (Nat → Option Value) → Prop}
    (hP : Stable keep W P) (hQ : Stable keep W Q) : Stable keep W (fun R => P R ∧ Q R) :=
  fun R R' hk hW h => ⟨hP R R' hk hW h.1, hQ R R' hk hW h.2⟩

theorem stable_reg {keep W : List Nat} {r : Nat} {v : Value} (hr : r ∈ keep) :
    Stable keep W (fun R => R r = some v) :=
  fun _ _ hk _ h => (hk r hr).trans h

theorem stable_true {keep W : List Nat} : Stable keep W (fun _ => True) :=
  fun _ _ _ _ _ => trivial

/-! ## The frame of an evaluated path -/

/-- The registers a path may write. -/
@[expose] def pathWrites (p : List (Nat × Instr)) : List Nat :=
  p.flatMap fun e => Proof.writesRegs e.2.op

/-- An evaluated path changes no register outside its writes. -/
theorem execPath_frame : ∀ {p : List (Nat × Instr)} {t u : TState},
    execPath [] L g p t = some u → ∀ r, r ∉ pathWrites p → u.regs r = t.regs r
  | [], t, u, h, r, _ => by simp only [execPath, Option.some.injEq] at h; subst h; rfl
  | (pc, ins) :: rest, t, u, h, r, hr => by
    simp only [pathWrites, List.flatMap_cons, List.mem_append, not_or] at hr
    simp only [execPath] at h
    split_ifs at h with hpc
    cases h1 : execInstr [] L g ins t with
    | none => simp [h1] at h
    | some t1 =>
      simp only [h1, Option.bind_some] at h
      rw [execPath_frame h r hr.2]
      unfold execInstr at h1
      split at h1
      · cases h1
      · split at h1
        · cases h1
        · simp only [Option.some.injEq] at h1; subst h1; rfl
        · split at h1
          · split at h1
            · rename_i t' hex
              simp only [Option.some.injEq] at h1; subst h1
              rw [execLocalA_nil] at hex
              exact (Proof.execLocal_frame hex).regs r hr.1
            · cases h1
          · cases h1

/-- The writes of a certified path inside the softmax code are softmax writes. -/
theorem pathWrites_sub {p : List (Nat × Instr)} (htab : checkCodeTable kernel p)
    (hreg : ∀ e ∈ p, e.1 ∈ regionPcs) : ∀ r ∈ pathWrites p, r ∈ softmaxWrites := by
  intro r hr
  obtain ⟨⟨pc, ins⟩, he, hw⟩ := List.mem_flatMap.mp hr
  have hc : kernel.code[pc]? = some ins := codeTable_getElem? htab he
  have hi : instrAt pc = ins := by simp [instrAt, hc]
  exact mem_writes (hreg _ he) (by rw [hi]; exact List.mem_append_left _ hw)

/-- **A crossing by an evaluated path**: the frame and the stable facts of `keep` survive, and the
evaluation proves the new facts. -/
theorem seg_eval {a b : Nat} {p : List (Nat × Instr)} {keep : List Nat}
    {C Q : (Nat → Option Value) → Prop} {R0 : Nat → Option Value}
    (htab : checkCodeTable kernel p)
    (hplain : p.all (fun e => !(Assumptions.emuSites.contains e.1) && plainOp e.2.op) = true)
    (hreg : ∀ e ∈ p, e.1 ∈ regionPcs)
    (hkeep : ∀ r ∈ keep, r ∉ pathWrites p) (hC : Stable keep softmaxWrites C)
    (h : ∀ t : TState, t.pc = a → t.sub = 0 → t.acc = [] → t.fault = none →
      Frame R0 t → C t.regs →
      ∃ u, execPath [] L g p t = some u ∧ u.pc = b ∧ u.sub = 0 ∧ u.acc = [] ∧
        u.fault = none ∧ Q u.regs) :
    SegL L g a b (fun R => Frame R0 { regs := R } ∧ C R)
      (fun R => Frame R0 { regs := R } ∧ C R ∧ Q R) := by
  apply seg_pathL htab hplain
  intro t hpc hs ha hf ⟨hF, hc⟩
  obtain ⟨u, hx, h1, h2, h3, h4, hq⟩ := h t hpc hs ha hf hF hc
  have fr := execPath_frame hx
  have sub := pathWrites_sub htab hreg
  refine ⟨u, hx, h1, h2, h3, h4, ?_, ?_, hq⟩
  · intro r hr
    rw [fr r (fun hm => hr (sub r hm))]
    exact hF r hr
  · exact hC _ _ (fun r hr => fr r (hkeep r hr))
      (fun r hr => fr r (fun hm => hr (sub r hm))) hc

/-! ## The hand-off inputs -/

/-- The prologue's registers the softmax code reads are never written by it. -/
theorem inputs_fresh :
    [462, 481, 478, 483, 486, 487, 532, 490, 177, 463, 491, 666, 623].all
      (fun r => !softmaxWrites.contains r) = true := by
  decide +kernel

theorem input_fresh {r : Nat} (hr : r ∈ [462, 481, 478, 483, 486, 487, 532, 490, 177, 463, 491,
    666, 623]) : r ∉ softmaxWrites := by
  intro hm
  have := List.all_eq_true.mp inputs_fresh r hr
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
  rw [List.contains_iff_mem.mpr hm] at this
  cases this

theorem input_regs {e : Entry} {R0 : Nat → Option Value} {R : Nat → Option Value}
    (hE : EntryRegs e L g R0) (hF : Frame R0 { regs := R }) :
    R 462 = some (b32 (g % L.block)) ∧ R 481 = some (b32 e.qlen) ∧
    R 478 = some (b32 e.split) ∧ R 483 = some (b32 e.nbias) ∧
    R 486 = some (b32 e.blocks) ∧ R 487 = some (b32 e.limit) ∧
    R 532 = some (b32 e.splits) ∧ R 490 = some (b32 e.head) ∧
    R 177 = some (.pred (decide (g % L.block % 128 = 0))) := by
  have hw : ∀ r ∈ [462, 481, 478, 483, 486, 487, 532, 490, 177], r ∉ softmaxWrites :=
    fun r hr => input_fresh (by simp at hr ⊢; omega)
  have e1 := hE.tid; have e2 := hE.qlen; have e3 := hE.split; have e4 := hE.nbias
  have e5 := hE.blocks; have e6 := hE.limit; have e7 := hE.splits; have e8 := hE.head
  have e9 := hE.lead
  soft_regs
  exact ⟨(hF _ (hw _ (by simp))).trans e1, (hF _ (hw _ (by simp))).trans e2,
    (hF _ (hw _ (by simp))).trans e3, (hF _ (hw _ (by simp))).trans e4,
    (hF _ (hw _ (by simp))).trans e5, (hF _ (hw _ (by simp))).trans e6,
    (hF _ (hw _ (by simp))).trans e7, (hF _ (hw _ (by simp))).trans e8,
    (hF _ (hw _ (by simp))).trans e9⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax

end
end

/-! ## Ref.SoftmaxV5Num -/

section

public section

/-! # Word arithmetic of the softmax control code (`Ref/SoftmaxV5Num.lean`)

Every integer value the evaluation of a control path produces is rewritten to
`BitVec.ofNat 64 e` with `e` a natural-number expression (`nf_*`); an equation of two words is
then an equation modulo `2 ^ 64` for `omega`. Words that depend only on the thread index are
checked for each of the 256 threads (`forall_tid`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert

/-! ## Paths of the code shards -/

/-- The instruction at `pc` in the decoded softmax slices. -/
@[expose] def slook (pc : Nat) : Option Instr :=
  if pc < 1024 then
    shardInstr (
      Decoded.code16 ++ Decoded.code17 ++ Decoded.code18 ++ Decoded.code19 ++
      Decoded.code20 ++ Decoded.code21 ++ Decoded.code22 ++ Decoded.code23 ++
      Decoded.code24 ++ Decoded.code25 ++ Decoded.code26 ++ Decoded.code27 ++
      Decoded.code28 ++ Decoded.code29 ++ Decoded.code30 ++ Decoded.code31) 512 pc
  else if pc < 1536 then
    shardInstr (
      Decoded.code32 ++ Decoded.code33 ++ Decoded.code34 ++ Decoded.code35 ++
      Decoded.code36 ++ Decoded.code37 ++ Decoded.code38 ++ Decoded.code39 ++
      Decoded.code40 ++ Decoded.code41 ++ Decoded.code42 ++ Decoded.code43 ++
      Decoded.code44 ++ Decoded.code45 ++ Decoded.code46 ++ Decoded.code47) 1024 pc
  else if pc < 2048 then
    shardInstr (
      Decoded.code48 ++ Decoded.code49 ++ Decoded.code50 ++ Decoded.code51 ++
      Decoded.code52 ++ Decoded.code53 ++ Decoded.code54 ++ Decoded.code55 ++
      Decoded.code56 ++ Decoded.code57 ++ Decoded.code58 ++ Decoded.code59 ++
      Decoded.code60 ++ Decoded.code61 ++ Decoded.code62 ++ Decoded.code63) 1536 pc
  else if pc < 2560 then
    shardInstr (
      Decoded.code64 ++ Decoded.code65 ++ Decoded.code66 ++ Decoded.code67 ++
      Decoded.code68 ++ Decoded.code69 ++ Decoded.code70 ++ Decoded.code71 ++
      Decoded.code72 ++ Decoded.code73 ++ Decoded.code74 ++ Decoded.code75 ++
      Decoded.code76 ++ Decoded.code77 ++ Decoded.code78 ++ Decoded.code79) 2048 pc
  else
    shardInstr (
      Decoded.code80 ++ Decoded.code81 ++ Decoded.code82 ++ Decoded.code83 ++
      Decoded.code84 ++ Decoded.code85 ++ Decoded.code86 ++ Decoded.code87 ++
      Decoded.code88 ++ Decoded.code89) 2560 pc

/-- The path through the given pcs. -/
@[expose] def spath (pcs : List Nat) : List (Nat × Instr) :=
  pcs.map fun pc => (pc, (slook pc).getD ⟨none, .ret⟩)

open Lean Meta in
dsimproc_decl reduceSPath (spath _) := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  return .done (← withTransparency .all (reduce e))

theorem slook_code {pc : Nat} {ins : Instr} (h : slook pc = some ins) :
    kernel.code[pc]? = some ins := by
  unfold slook at h
  split at h
  · exact shard_code Cert.Shard1.shardCode_ok h
  split at h
  · exact shard_code Cert.Shard2.shardCode_ok h
  split at h
  · exact shard_code Cert.Shard3.shardCode_ok h
  split at h
  · exact shard_code Cert.Shard4.shardCode_ok h
  · exact shard_code Cert.Shard5.shardCode_ok h

/-- A path through pcs of the shards is certified. -/
theorem spath_table {pcs : List Nat} (h : (pcs.all fun pc => (slook pc).isSome) = true) :
    checkCodeTable kernel (spath pcs) := by
  induction pcs with
  | nil => rfl
  | cons pc pcs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨ins, hi⟩ := Option.isSome_iff_exists.mp h.1
    simp only [spath, List.map_cons, checkCodeTable, List.cons.injEq, hi, Option.getD_some]
    exact ⟨slook_code hi, ih h.2⟩

/-- The instruction at a pc of the shards. -/
theorem code_at {pc : Nat} (h : (slook pc).isSome = true) :
    kernel.code[pc]? = some ((slook pc).getD ⟨none, .ret⟩) := by
  obtain ⟨ins, hi⟩ := Option.isSome_iff_exists.mp h
  rw [slook_code hi, hi]; rfl

/-- The pcs of a path lie in the softmax code. -/
theorem spath_region {pcs : List Nat}
    (h : (pcs.all fun pc => decide (574 ≤ pc ∧ pc < 2332) || decide (2560 ≤ pc ∧ pc < 2566)) =
      true) : ∀ e ∈ spath pcs, e.1 ∈ regionPcs := by
  intro e he
  obtain ⟨pc, hm, rfl⟩ := List.mem_map.mp he
  have := List.all_eq_true.mp h pc hm
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  exact mem_region this

theorem nf_ofInt (i : Int) :
    BitVec.ofInt 64 i = BitVec.ofNat 64 (i % 18446744073709551616).toNat := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega
theorem nf_trunc (w a : Nat) :
    truncBits w (BitVec.ofNat 64 a) = BitVec.ofNat 64 (a % 18446744073709551616 % 2 ^ w) := by
  rw [truncBits, BitVec.toNat_ofNat]
theorem nf_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]; omega
theorem nf_mul (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, ← Nat.mul_mod]
theorem nf_toNat (w a : Nat) : (BitVec.ofNat w a).toNat = a % 2 ^ w := by
  rw [BitVec.toNat_ofNat]
theorem nf_zero : (0 : BitVec 64) = BitVec.ofNat 64 0 := rfl
theorem nf_mod64_32 (a : Nat) : a % 18446744073709551616 % 4294967296 = a % 4294967296 :=
  Nat.mod_mod_of_dvd a (by decide)
theorem nf_mod32_64 (a : Nat) : a % 4294967296 % 18446744073709551616 = a % 4294967296 :=
  Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt a (by decide)) (by decide))
theorem nf_eq (a b : Nat) : BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔
    a % 18446744073709551616 = b % 18446744073709551616 := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
  · intro h; apply BitVec.eq_of_toNat_eq; rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat]

/-- The signed value of a word below `2 ^ 31`. -/
theorem toSigned_small {a : Nat} (h : a < 2 ^ 31) :
    toSigned 32 (truncBits 32 (BitVec.ofNat 64 a)) = a := by
  unfold toSigned truncBits
  simp only [BitVec.toNat_ofNat]
  split <;> omega

/-- The signed value of a word below `2 ^ 32`: negative from `2 ^ 31`. -/
theorem toSigned_word {a : Nat} (h : a < 2 ^ 32) :
    toSigned 32 (truncBits 32 (BitVec.ofNat 64 a)) =
      if a < 2 ^ 31 then (a : Int) else a - 2 ^ 32 := by
  unfold toSigned truncBits
  simp only [BitVec.toNat_ofNat]
  split <;> split <;> omega

theorem ofInt_ofNat64 (k : Nat) : BitVec.ofInt 64 (Int.ofNat k) = BitVec.ofNat 64 k :=
  BitVec.ofInt_natCast 64 k

/-- A statement about every thread index of the 256 threads of a CTA, checked one by one. -/
theorem forall_tid {P : Nat → Prop} (h : ∀ k : Fin 256, P k.val) : ∀ n, n < 256 → P n :=
  fun n hn => h ⟨n, hn⟩

set_option hygiene false in
/-- Normalize words and signed readings, read the Boolean predicates as propositions, unfold
the row functions `ts`, then close by `omega`. Unhygienic: with hygiene the final `omega` fails
on goals that the same tactic sequence closes when written out at the use site. -/
macro "nf_close" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [Option.some.injEq, Value.pred.injEq, Value.bits.injEq, b32, b64, u32, true_and,
    BitVec.ofInt_natCast, BitVec.ofInt_ofNat, ofInt_ofNat64, nf_trunc, nf_add, nf_mul, nf_eq,
    BitVec.toNat_ofNat, toSigned, Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.add_sub_cancel,
    Nat.reducePow, Nat.reduceSub, Nat.reduceMod, $ts,*]
  all_goals (try simp (disch := omega) only [Nat.mod_eq_of_lt])
  all_goals (try simp only [validRow, tokenFits, preEnabled, nextEnabled])
  all_goals (try rw [Bool.eq_iff_iff])
  all_goals (try simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq])
  all_goals (try simp only [Nat.reducePow, Nat.reduceSub, Nat.reduceMod, $ts,*])
  all_goals (try split_ifs)
  all_goals (try simp (disch := omega) only [Nat.mod_eq_of_lt])
  all_goals (first | omega | (constructor <;> intro <;> omega))))

end PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax

end
end

/-! ## Ref.SoftmaxV5Sites -/

section

public section

/-! # Site steps of the softmax machine (`Ref/SoftmaxV5Sites.lean`)

The event frames of the softmax site instructions under the kernel's assumptions, the register
predicates of the body sites, and `step_cross`: a site whose successor site is fixed and whose
crossing only depends on the round. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.EventFrame
open PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

noncomputable section

variable {L : Launch} {g : Nat}

/-! ## Event frames under the kernel's assumptions -/

theorem no_tcLdWait (pc : Nat) : Assumptions.all.any (·.tcLdWait pc) = false := rfl
theorem no_tcStWait (pc : Nat) : Assumptions.all.any (·.tcStWaitLd pc) = false := rfl

theorem ev_setMaxReg {t : TState} {inc : Bool} {n : Nat} (hp : Plain t) :
    CallbackFrame (EvPost t (writesOf (.setMaxReg inc n)))
      (eventTmpl Assumptions.all L g t (.setMaxReg inc n)) :=
  frame_setMaxReg hp

theorem ev_bar {t : TState} {a : Opnd} {al : Bool} (hp : Plain t) :
    CallbackFrame (EvPost t (writesOf (.barSync a al)))
      (eventTmpl Assumptions.all L g t (.barSync a al)) := by
  change CallbackFrame _ (barTmpl L g t a none .sync)
  exact frame_bar hp

theorem ev_barN {t : TState} {a b : Opnd} {al : Bool} (hp : Plain t) :
    CallbackFrame (EvPost t (writesOf (.barSyncN a b al)))
      (eventTmpl Assumptions.all L g t (.barSyncN a b al)) := by
  change CallbackFrame _ (barTmpl L g t a (some b) .sync)
  exact frame_bar hp

theorem ev_wait {t : TState} {p base : Nat} {off : Int} {par : Opnd} {acq : Bool}
    {sc : MbarScope} (hp : Plain t) :
    CallbackFrame (EvPost t (writesOf (.mbarWait p base off par acq sc)))
      (eventTmpl Assumptions.all L g t (.mbarWait p base off par acq sc)) :=
  frame_wait hp (by simp [writesOf])

theorem ev_arrive {t : TState} {base : Nat} {off : Int} {tx count : Opnd} {rel : Bool}
    {sc : MbarScope} (hp : Plain t) :
    CallbackFrame (EvPost t (writesOf (.mbarArrive base off tx count false rel sc none)))
      (eventTmpl Assumptions.all L g t (.mbarArrive base off tx count false rel sc none)) :=
  frame_arrive hp

theorem ev_tcLd {t : TState} {ds : List Nat} {ta : Nat} {sh : TcShape} (hp : Plain t) :
    CallbackFrame (EvPost t (writesOf (.tcLd ds ta sh none)))
      (eventTmpl Assumptions.all L g t (.tcLd ds ta sh none)) := by
  rw [eventTmpl_tcLd_noWait (no_tcLdWait t.pc)]
  exact frame_tcLd hp (fun r hr => by simp [writesOf, hr])

theorem ev_tcWaitLd {t : TState} (hp : Plain t) :
    CallbackFrame (EvPost t (writesOf .tcWaitLd)) (eventTmpl Assumptions.all L g t .tcWaitLd) :=
  frame_tcWaitLd (L := L) (g := g) hp

theorem ev_tcWaitSt {t : TState} (hp : Plain t) :
    CallbackFrame (EvPost t (writesOf .tcWaitSt)) (eventTmpl Assumptions.all L g t .tcWaitSt) :=
  frame_tcWaitSt (L := L) (g := g) hp

theorem ev_tcSt {t : TState} {ta : Nat} {ss : List Opnd} {sh : TcShape} (hp : Plain t) :
    CallbackFrame (EvPost t (writesOf (.tcSt ta ss sh)))
      (eventTmpl Assumptions.all L g t (.tcSt ta ss sh)) := by
  rw [eventTmpl_tcSt_noWait (no_tcStWait t.pc)]
  exact frame_tcSt hp

/-- A weak scalar load of one register. -/
theorem ev_load {t : TState} {a : MemAccess} {sp : Space} {base w d : Nat}
    (hr : a.rule = some .threadAccess) (hl : a.locSpace? = some sp)
    (hb : a.addr.base = .reg base w) (hk : a.kind = .load) (hs : a.sem = .weak)
    (hd : a.regs = [d]) (hp : Plain t) :
    CallbackFrame (EvPost t (writesOf (.mem a))) (eventTmpl Assumptions.all L g t (.mem a)) := by
  change CallbackFrame _ (memTmpl Assumptions.all L g t a)
  rw [memTmpl_direct_weakLoad hr hl hb hk hs, hd]
  exact frame_load hp (by simp [writesOf, Proof.writesRegs, hd])

/-- A weak scalar store of one operand. -/
theorem ev_store {t : TState} {a : MemAccess} {sp : Space} {base w : Nat} {o : Opnd}
    (hr : a.rule = some .threadAccess) (hl : a.locSpace? = some sp)
    (hb : a.addr.base = .reg base w) (hk : a.kind = .store) (hs : a.sem = .weak)
    (ho : a.srcs = [o]) (hp : Plain t) :
    CallbackFrame (EvPost t (writesOf (.mem a))) (eventTmpl Assumptions.all L g t (.mem a)) := by
  change CallbackFrame _ (memTmpl Assumptions.all L g t a)
  rw [memTmpl_direct_weakStore hr hl hb hk hs, ho]
  exact frame_store hp

/-- A full-mask shuffle of one register without a validity predicate. -/
theorem ev_shfl {t : TState} {w : WarpInstr} {m : ShflMode} {d : Nat} {a b c mask : Opnd}
    (hw : warpTmpl L g t w = shflTmpl L g t m d none a b c mask) (hd : d ∈ writesOf (.warp w))
    (hp : Plain t) :
    CallbackFrame (EvPost t (writesOf (.warp w))) (eventTmpl Assumptions.all L g t (.warp w)) := by
  change CallbackFrame _ (warpTmpl L g t w)
  rw [hw]
  exact frame_shfl hp hd (fun _ h => by cases h)

/-! ## Body predicates -/

/-- The registers a loop site carries. -/
@[expose] def BodyR (e : Entry) (L : Launch) (g : Nat) (R0 : Nat → Option Value) (i : Nat)
    (R : Nat → Option Value) : Prop :=
  Frame R0 { regs := R } ∧ Early e (g % L.block) { regs := R } ∧ LoopRegs e i { regs := R }

/-- The registers of the row words and the loop. -/
abbrev keepBody : List Nat := [496, 497, 175, 1956, 1958, 1959, 2446, 1913, 1993, 502]

theorem stable_body {e : Entry} {R0 : Nat → Option Value} {i : Nat} {keep : List Nat}
    (hk : ∀ r ∈ keepBody, r ∈ keep) : Stable keep softmaxWrites (BodyR e L g R0 i) := by
  intro R R' hkr hW ⟨hF, hE, hL⟩
  have k : ∀ r ∈ keepBody, R' r = R r := fun r hr => hkr r (hk r hr)
  refine ⟨stable_frame R R' hkr hW hF, ?_, ?_⟩
  · simp only [Early] at hE ⊢
    soft_regs
    obtain ⟨h1, h2, h3, h4⟩ := hE
    exact ⟨(k 496 (by decide)).trans h1, (k 497 (by decide)).trans h2,
      (k 175 (by decide)).trans h3, (k 1956 (by decide)).trans h4⟩
  · simp only [LoopRegs] at hL ⊢
    soft_regs
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hL
    exact ⟨(k 1958 (by decide)).trans h1, (k 1959 (by decide)).trans h2,
      (k 2446 (by decide)).trans h3, (k 1913 (by decide)).trans h4,
      (k 1993 (by decide)).trans h5, (k 502 (by decide)).trans h6⟩

/-- The registers of the round and of the site-specific words, beyond `keepBody`. -/
abbrev keepSite : List Nat := keepBody ++ [504, 874, 875, 506, 1676, 943, 1611, 1532]

/-- The registers a body site carries: the loop registers, those of the round and the
site-specific words. -/
@[expose] def SiteR (e : Entry) (L : Launch) (g : Nat) (R0 : Nat → Option Value) (d : D)
    (R : Nat → Option Value) : Prop :=
  BodyR e L g R0 d.i R ∧ RoundRegs L d.i R ∧ Late e d R

theorem stable_round {keep : List Nat} {i : Nat} (hk : ∀ r ∈ [504, 874, 875], r ∈ keep) :
    Stable keep softmaxWrites (RoundRegs L i) :=
  fun _ _ k _ h => ⟨(k 504 (hk _ (by simp))).trans h.1, (k 874 (hk _ (by simp))).trans h.2.1,
    (k 875 (hk _ (by simp))).trans h.2.2⟩

private theorem mid_congr {e : Entry} {d : D} {R R' : Nat → Option Value}
    (k : ∀ r ∈ keepSite, R' r = R r) (h : MidRegs e d R) : MidRegs e d R' :=
  ⟨(k 506 (by decide)).trans h.1, fun hb => (k 1676 (by decide)).trans (h.2 hb)⟩

theorem stable_mid {e : Entry} {d : D} {keep : List Nat} (hk : ∀ r ∈ [506, 1676], r ∈ keep) :
    Stable keep softmaxWrites (MidRegs e d) :=
  fun _ _ k _ h => ⟨(k 506 (hk _ (by simp))).trans h.1,
    fun hb => (k 1676 (hk _ (by simp))).trans (h.2 hb)⟩

theorem stable_site {e : Entry} {R0 : Nat → Option Value} {d : D} {keep : List Nat}
    (hk : ∀ r ∈ keepSite, r ∈ keep) : Stable keep softmaxWrites (SiteR e L g R0 d) := by
  intro R R' hkr hW ⟨hB, hR, hL⟩
  have k : ∀ r ∈ keepSite, R' r = R r := fun r hr => hkr r (hk r hr)
  refine ⟨stable_body (fun r hr => hk r (List.mem_append_left _ hr)) R R' hkr hW hB, ?_, ?_⟩
  · exact ⟨(k 504 (by decide)).trans hR.1, (k 874 (by decide)).trans hR.2.1,
      (k 875 (by decide)).trans hR.2.2⟩
  · obtain ⟨s, i, v⟩ := d
    cases s <;> first
      | exact trivial
      | exact mid_congr k hL
      | exact ⟨mid_congr k hL.1, (k 1532 (by decide)).trans hL.2⟩
      | exact ⟨mid_congr k hL.1, fun hb => (k 1611 (by decide)).trans (hL.2 hb)⟩
      | exact fun hb => (k 943 (by decide)).trans (hL hb)

/-- A stable predicate survives the writes of an event that avoid its registers. -/
theorem transfer {keep W : List Nat} {P : (Nat → Option Value) → Prop}
    {R R' : Nat → Option Value} (hS : Stable keep softmaxWrites P)
    (hW : ∀ r ∈ W, r ∈ softmaxWrites ∧ r ∉ keep) (hP : P R) (h : ∀ r, r ∉ W → R' r = R r) :
    P R' :=
  hS R R' (fun r hr => h r (fun hm => (hW r hm).2 hr))
    (fun r hr => h r (fun hm => hr (hW r hm).1)) hP

/-- A body site's registers. -/
theorem site_of {e : Entry} {R0 : Nat → Option Value} {d : D} {t : TState}
    (ha : AtD e L g R0 d t) (hs : SiteBody d.site) : SiteR e L g R0 d t.regs := by
  obtain ⟨-, -, -, -, hF, hC, -⟩ := ha
  obtain ⟨s, i, v⟩ := d
  cases s <;> first | (cases hs; done) | exact ⟨⟨hF, hC.1, hC.2.1⟩, hC.2.2.1, hC.2.2.2⟩

/-- A body site's loop registers. -/
theorem body_of {e : Entry} {R0 : Nat → Option Value} {d : D} {t : TState}
    (ha : AtD e L g R0 d t) (hs : SiteBody d.site) : BodyR e L g R0 d.i t.regs :=
  (site_of ha hs).1

/-- A body site's register predicate from `SiteR`. -/
theorem atR_body {e : Entry} {R0 : Nat → Option Value} {s : Site} {i : Nat} {v : Carry}
    {R : Nat → Option Value} (hs : SiteBody s) (hg : ¬ Guarded s)
    (h : SiteR e L g R0 ⟨s, i, v⟩ R) : AtR e L g R0 ⟨s, i, v⟩ R := by
  obtain ⟨⟨hF, hE, hL⟩, hR, hT⟩ := h
  refine ⟨hF, ?_, fun hg' => absurd hg' hg⟩
  cases s <;> first | (cases hs; done) | exact ⟨hE, hL, hR, hT⟩

/-- The register predicate of a state only reads the broadcast word of its carry. -/
theorem atR_congr {e : Entry} {R0 : Nat → Option Value} {s : Site} {i : Nat} {v v' : Carry}
    {R : Nat → Option Value} (hb : v'.base = v.base) (h : AtR e L g R0 ⟨s, i, v⟩ R) :
    AtR e L g R0 ⟨s, i, v'⟩ R := by
  obtain ⟨b, w, p⟩ := v
  obtain ⟨b', w', p'⟩ := v'
  obtain rfl : b' = b := hb
  cases s <;> exact h

/-! ## Fixed-successor sites -/

section Cross
variable {e : Entry} {R0 : Nat → Option Value}

/-- **A site with a fixed successor site in the same round.** -/
theorem step_cross {s s' : Site} {i : Nat} {v : Carry} {ins : Instr}
    (hcode : kernel.code[Site.pc s]? = some ins) (hloc : ins.op.isLocal = false)
    (hg : guardOk ⟨s, i, v⟩ ins.guard)
    (hfr : ∀ t, Plain t → CallbackFrame (EvPost t (writesOf ins.op))
      (eventTmpl Assumptions.all L g t ins.op))
    (hn : ∀ {t ev u}, Fires (Site.pc s) (eventTmpl Assumptions.all L g t ins.op) ev (some u) →
      ∃ v', Proof.Softmax.Control.next e L g ⟨s, i, v⟩ ev = some (some ⟨s', i, v'⟩) ∧
        v'.base = v.base)
    (hinv : ∀ v', Inv e (g % L.block) ⟨s, i, v⟩ → Inv e (g % L.block) ⟨s', i, v'⟩)
    {P : (Nat → Option Value) → Prop}
    (hP : ∀ (t : TState) R, AtD e L g R0 ⟨s, i, v⟩ t →
      (∀ r, r ∉ writesOf ins.op → R r = t.regs r) → P R)
    (hseg : Inv e (g % L.block) ⟨s, i, v⟩ →
      SegL L g (Site.pc s + 1) (Site.pc s') P (AtR e L g R0 ⟨s', i, v⟩)) :
    StepAtL e L g R0 ⟨s, i, v⟩ := by
  refine stepAt_of hcode hloc hg ?_
  intro t ev u ha hi hf
  obtain ⟨v', hv, hb⟩ := hn hf
  refine .inr ⟨⟨s', i, v'⟩, hv, hinv v' hi, ?_⟩
  have hev : EvPost t (writesOf ins.op) u :=
    callbackFrame_fires (hfr t ⟨ha.2.1, ha.2.2.1, ha.2.2.2.1⟩) hf
  have hpc : t.pc = Site.pc s := ha.1
  rw [← hpc] at hseg
  exact reaches_of_post hev (fun R h => hP t R ha h)
    ((hseg hi).mono (fun _ h => h) (fun _ h => atR_congr hb h))

end Cross

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax

end
end

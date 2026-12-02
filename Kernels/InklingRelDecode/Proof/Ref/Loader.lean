-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
import Tactics.PccClose
public import Lemmas.V5.Step.Combinators
public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Proof.Contracts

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

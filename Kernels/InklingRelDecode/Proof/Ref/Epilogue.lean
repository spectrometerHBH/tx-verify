-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Cert.TypedRun
public import Lemmas.V5.Core.Values
public import Lemmas.V5.Machine
import Tactics.KernelRfl
public import Lemmas.V5.Step.Combinators
public import Lemmas.Hw.Register.RegisterFrame
import Tactics.PccClose
import Lemmas.Hw.Isa.Rule
public import Lemmas.Hw.Register.EventRegFrame
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tma
import Lemmas.V5.SiteStep.Mem
import Mathlib.Tactic.FinCases
public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Proof.Contracts
public import Kernels.InklingRelDecode.Spec

/-! ## Ref.Epilogue -/

section

public section

/-! # The epilogue of the Inkling decode kernel: register-table-free definitions
(`Ref/Epilogue.lean`)

The epilogue is the tail of the four softmax warps (threads 0 to 127 of the CTA). It waits for
the last `o_final` commit of the MMA warp (pc 2565), broadcasts the row's TMEM lane word (pc 2603),
loads the O tile row from tensor memory (pcs 2607 and 2608), normalizes it, stores the row's LSE
word (pc 2682, lanes with `lead`) and the 64 output words (`storePc k`), and closes the CTA: the
named barrier, the register increase, the role word, the two CTA barriers, the TMEM release of
warp 0 (pc 2851) and the exit (pc 2855).

The transition system (`Site.pc`, `D`, `next`, `Inv`, `Entry`) is the one of the legacy
register-table machine `Proof.Epilogue.Control.code`, which imports it from here. The
concrete-state predicate `Ref.Epilogue.AtD` states explicit register equalities through anchors
that read the register numbers out of `Decoded.kernel`; the floating payload (the O values, the
row sum and its reciprocal, the packed and normalized words) is not tracked: a step that faults on
it ends the run in undefined behaviour, which a `.deferred` machine accepts.

**Entry contract (pc 2565, `Site.wait`).** `AtD e L g ⟨.wait, _⟩ t`: the thread is at pc 2565 with
no sub-step, accumulator or fault, and `EntryRegs e L g t.regs`: the registers the softmax hands
over hold the values of the legacy `scalarValue e L g` (the lane flags, the TMEM base, the token
and head words of the row, the address bases and the `o_final` poll operands).

**Exit (pc 2855, `Site.exit`).** `AtD e L g ⟨.exit, _⟩ t` says only that the thread is at the
`ret` with no sub-step, accumulator or fault; `next` stops there.
-/

namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue

/-- The pc of the `k`-th output word store (an unpack precedes each even word). -/
@[expose] def storePc (k : Nat) := 2751+k+k/2

/-- The pc of each epilogue site. -/
@[expose] def Site.pc : Site → Nat
  | .wait => 2565 | .shfl => 2603 | .load => 2607 | .waitLd => 2608 | .lse => 2682
  | .store k => storePc k | .join => 2846 | .setMax => 2847 | .roleWord => 2848
  | .sync1 => 2849 | .sync0 => 2850 | .dealloc => 2851 | .exit => 2855

end PTX.Kernels.InklingRelDecode.Proof.Epilogue

namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue.Control
open PTX PTX.V5.Core

/-- The 64-bit pattern a register holding `v` reads as before truncation (none for a pointer or
a value without a bit pattern). -/
@[expose] noncomputable def bitsOf : Value → Option (BitVec 64)
  | .bits _ x => some x
  | .ptr .. => none
  | v => v.bitPattern.map (BitVec.ofNat 64)

/-- The numbers the store addresses are built from, with what the handoff proves of them: the
first token is read as integer bits and the token index fits a signed word. -/
structure Addr where
  split : Nat
  head : Nat
  tokens : Nat
  firstWord : Value
  outBase : Nat
  lseBase : Nat
  good : (bitsOf firstWord).isSome ∧ tokens * split + 11 < 2^31

structure Entry where
  base : Value
  skip : Bool
  valid : Bool
  addr : Addr

abbrev Entry.split (e : Entry) := e.addr.split
abbrev Entry.head (e : Entry) := e.addr.head
abbrev Entry.tokens (e : Entry) := e.addr.tokens
abbrev Entry.firstWord (e : Entry) := e.addr.firstWord
abbrev Entry.outBase (e : Entry) := e.addr.outBase
abbrev Entry.lseBase (e : Entry) := e.addr.lseBase

@[expose] def row (t : Nat) := t % 16 + t / 32 % 4 * 16
@[expose] def token (t : Nat) := row t * 43 / 256
@[expose] def headInGroup (t : Nat) := row t - token t * 6

structure D where
  site : Site := .wait
  received : Value := b32 0

/-- The lanes that store the LSE word: bit 4 of the thread index is clear (the code's
`and.b32 %r, %tid, 16; setp.eq.b32 %p, %r, 0`). -/
@[expose] def lead (t : Nat) : Bool :=
  compare .eq .b 32
    (truncBits 32 (truncBits 32 (BitVec.ofNat 64 t) &&& truncBits 32 (BitVec.ofInt 64 16)))
    (truncBits 32 (BitVec.ofInt 64 0))

@[expose]
def firstStore (v lead : Bool) : Site := if v then (if lead then .lse else .store 0) else .join

@[expose] def storeAt (n : Nat) : Site := if h : n<64 then .store ⟨n,h⟩ else .join

@[expose] def next (e : Entry) (L : Launch) (g : Nat) (d : D) (ev : Event) : Option (Option D) :=
  let t := g%L.block
  let go := fun s => some (some {d with site := s})
  match d.site with
  | .wait => match ev.kind with
    | .wait _ _ ok _ _ => if ok then go (if e.skip then firstStore e.valid (lead t) else .shfl)
      else some (some d)
    | _ => none
  | .shfl => match ev.kind with
    | .shfl _ _ _ _ x _ => some (some ⟨.load,x⟩)
    | _ => none
  | .load => go .waitLd
  | .waitLd => go (firstStore e.valid (lead t))
  | .lse => go (.store 0)
  | .store j => go (storeAt (j.val+1))
  | .join => go .setMax | .setMax => go .roleWord | .roleWord => go .sync1 | .sync1 => go .sync0
  | .sync0 => go (if t<32 then .dealloc else .exit)
  | .dealloc => go .exit | .exit => none

@[expose] def Inv (e : Entry) (t : Nat) (d : D) : Prop := match d.site with
  | .lse => e.valid=true ∧ lead t=true
  | .store _ => e.valid=true
  | .dealloc => t<32
  | _ => True

end PTX.Kernels.InklingRelDecode.Proof.Epilogue.Control

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Epilogue
open PTX PTX.V5.Core PTX.V5

noncomputable section

abbrev Site := Proof.Epilogue.Site
abbrev D := Proof.Epilogue.Control.D
abbrev Entry := Proof.Epilogue.Control.Entry

/-! ## Anchors in the decoded program -/

/-- The instruction at `pc`. -/
@[expose] def instrAt (pc : Nat) : Instr := kernel.code[pc]?.getD ⟨none, .ret⟩

/-- The `k`-th destination register of an integer or warp instruction at `pc`. -/
@[expose] def dstAt (pc k : Nat) : Nat :=
  match (instrAt pc).op with
  | .int i => ((i.dsts.filterMap id)[k]?).getD 0
  | .warp w => ((w.dsts.filterMap id)[k]?).getD 0
  | _ => 0

/-- The `k`-th register source of an integer or warp instruction at `pc`. -/
@[expose] def srcAt (pc k : Nat) : Nat :=
  match (instrAt pc).op with
  | .int i => match i.srcs[k]? with | some (.reg r) => r | _ => 0
  | .warp w => match w.srcs[k]? with | some (.reg r) => r | _ => 0
  | _ => 0

/-- The guard register of the instruction at `pc`. -/
@[expose] def guardAt (pc : Nat) : Nat := ((instrAt pc).guard.map Prod.fst).getD 0

/-- The address register of the memory access at `pc`. -/
@[expose] def storeAddrAt (pc : Nat) : Nat :=
  match (instrAt pc).op with
  | .mem a => match a.addr.base with | .reg r _ => r | _ => 0
  | _ => 0

/-- The address and parity registers of the `mbarrier.try_wait` at `pc`. -/
@[expose] def waitAddrAt (pc : Nat) : Nat :=
  match (instrAt pc).op with | .mbarWait _ r _ _ _ _ => r | _ => 0

@[expose] def waitParAt (pc : Nat) : Nat :=
  match (instrAt pc).op with | .mbarWait _ _ _ (.reg r) _ _ => r | _ => 0

/-- The TMEM address register of the `tcgen05.dealloc` at `pc`. -/
@[expose] def deallocAt (pc : Nat) : Nat :=
  match (instrAt pc).op with | .tcDealloc _ (.reg r) _ => r | _ => 0

/-! ## Named epilogue registers -/

section Regs
open Proof.Epilogue
/-- The warp-0 predicate `t < 32` that guards the TMEM release. -/
abbrev rLow : Nat := guardAt (Site.pc .dealloc)
/-- The TMEM base word, released at the end. -/
abbrev rBase : Nat := deallocAt (Site.pc .dealloc)
/-- The skip flag (`num_iters = 0`) of the branch at pc 2600 to the store gate. -/
abbrev rSkip : Nat := guardAt (Site.pc .shfl - 3)
/-- The row-valid predicate that guards the 64 output stores. -/
abbrev rValid : Nat := guardAt (Site.pc (.store 0))
/-- The LSE-store predicate `lead && valid` and the lane predicate `lead` it is built from. -/
abbrev rLead : Nat := guardAt (Site.pc .lse)
abbrev rLaneT : Nat := srcAt (Site.pc .lse - 1) 0
/-- The completion predicate of the `o_final` poll, read by the loop branch. -/
abbrev rPoll : Nat := guardAt (Site.pc .wait + 1)
/-- The warp word broadcast at pc 2603 and the word it receives. -/
abbrev rWarp : Nat := srcAt (Site.pc .shfl) 0
abbrev rRecv : Nat := dstAt (Site.pc .shfl) 0
/-- The `o_final` mbarrier address and the parity of its poll. -/
abbrev rFinal : Nat := waitAddrAt (Site.pc .wait)
abbrev rZero : Nat := waitParAt (Site.pc .wait)
/-- The TMEM column base `base + 256` of the O tile (pc 2606). -/
abbrev rTmBase : Nat := srcAt (Site.pc .load - 1) 1
/-- The words of the output row index (pcs 2674 to 2677). -/
abbrev rTokens : Nat := srcAt (Site.pc .lse - 8) 0
abbrev rSplit : Nat := srcAt (Site.pc .lse - 8) 1
abbrev rToken : Nat := srcAt (Site.pc .lse - 8) 2
abbrev rFirst : Nat := srcAt (Site.pc .lse - 7) 1
abbrev rHead : Nat := srcAt (Site.pc .lse - 6) 2
abbrev rLseBase : Nat := srcAt (Site.pc .lse - 5) 2
/-- The thread index read by the lane test (pc 2678). -/
abbrev rTid : Nat := srcAt (Site.pc .lse - 4) 0
/-- The row index word and the operands of the output row address (pcs 2683 to 2685). -/
abbrev rTile : Nat := srcAt (Site.pc .lse + 1) 0
abbrev rOut : Nat := srcAt (Site.pc .lse + 2) 2
abbrev rHalf : Nat := srcAt (Site.pc .lse + 3) 0
/-- The address of the LSE store and of the `k`-th output word store. -/
abbrev rLseAddr : Nat := storeAddrAt (Site.pc .lse)
abbrev rAddr (k : Fin 64) : Nat := storeAddrAt (Site.pc (.store k))
end Regs

/-! ## Register values -/

section Values
open Proof.Epilogue.Control

abbrev W := BitVec 64

/-- The thread's index in the CTA. -/
abbrev tidOf (L : Launch) (g : Nat) : Nat := g % L.block

/-- The 32-bit word a register holding `v` reads as. -/
@[expose] def word (v : Value) : W := truncBits 32 ((bitsOf v).getD 0)

/-- A TMEM address word plus a column offset (`Lib.addBase` of the legacy machine). -/
@[expose] def addBase (v : Value) (δ : Nat) : Value :=
  match v with
  | .ptr _ gen target off => .ptr 32 gen target (BitVec.ofInt 64 ((off.toNat : Int) + δ))
  | _ => b32 (((word v).toNat + δ) % 2^32)

/-- The byte offset of the `o_final` mbarrier in the shared window. -/
@[expose] def oFinal : Nat := 213328

/-- A 32-bit operand read from `b32 n`, and a 32-bit immediate. -/
@[expose] def w32 (n : Nat) : W := truncBits 32 (BitVec.ofNat 64 n)
@[expose] def imm32 (k : Int) : W := truncBits 32 (BitVec.ofInt 64 k)
/-- The first token, as the 32-bit word the code adds. -/
@[expose] def firstW (e : Entry) : W := word e.firstWord

/-- `tokens * split + token` (pc 2674, `mad.lo.s32`). -/
@[expose] def rowW (e : Entry) (t : Nat) : W :=
  truncBits 32 (w32 e.tokens * w32 e.split + w32 (token t))
/-- `first + tokens * split + token` (pc 2675, `add.s32`). -/
@[expose] def tokW (e : Entry) (t : Nat) : W := truncBits 32 (truncBits 32 (rowW e t) + firstW e)
/-- The tile index `(first + tokens * split + token) * 12 + head` (pc 2676, `mad.lo.s32`). -/
@[expose] def tileW (e : Entry) (t : Nat) : W :=
  truncBits 32 (truncBits 32 (tokW e t) * imm32 12 + w32 ((e.head + headInGroup t) % 2^32))
/-- `mad.wide.s32 d, x, k, base`: the sign-extended product plus a 64-bit base. -/
@[expose] def madWide (x : W) (k : Int) (base : W) : W :=
  intBits 64 (intOf .s 32 (truncBits 32 x) * intOf .s 32 (imm32 k) + intOf .s 64 base)
/-- The LSE address (pc 2677). -/
@[expose] def lseAddrW (e : Entry) (t : Nat) : W :=
  madWide (tileW e t) 4 (BitVec.ofNat 64 e.lseBase)
/-- The first word of the output row (pcs 2683 to 2686): `out + 4 * (128 * tile) + half`. -/
@[expose] def rowAddrW (e : Entry) (t : Nat) : W :=
  truncBits 64 (truncBits 64 (madWide (truncBits 32 (truncBits 32 (tileW e t) <<< 7)) 4
      (BitVec.ofNat 64 e.outBase)) +
    truncBits 64 (truncBits 64 (BitVec.ofNat 64 (t / 16 % 2 * 64)) <<< 2))
/-- The address of the `k`-th output word (pcs 2686 to 2749). -/
@[expose] def addrW (e : Entry) (t : Nat) (k : Nat) : W :=
  if k = 0 then rowAddrW e t
  else truncBits 64 (truncBits 64 (rowAddrW e t) + truncBits 64 (BitVec.ofInt 64 (4 * k)))

end Values

/-! ## The state predicate -/

section Pred
open Proof.Epilogue Proof.Epilogue.Control

/-- The registers kept from the hand-off to the store gate (pc 2674). -/
@[expose] def Keep (e : Entry) (L : Launch) (g : Nat) (regs : Nat → Option Value) : Prop :=
  regs rLow = some (.pred (decide (tidOf L g < 32))) ∧
  regs rBase = some e.base ∧
  regs rValid = some (.pred e.valid) ∧
  regs rTid = some (b32 (tidOf L g)) ∧
  regs rWarp = some (b32 (tidOf L g / 32)) ∧
  regs rTmBase = some (addBase e.base 256) ∧
  regs rTokens = some (b32 e.tokens) ∧
  regs rSplit = some (b32 e.split) ∧
  regs rToken = some (b32 (token (tidOf L g))) ∧
  regs rHead = some (b32 ((e.head + headInGroup (tidOf L g)) % 2^32)) ∧
  regs rFirst = some e.firstWord ∧
  regs rLseBase = some (b64 e.lseBase) ∧
  regs rOut = some (b64 e.outBase) ∧
  regs rHalf = some (b64 (tidOf L g / 16 % 2 * 64))

/-- **The entry registers** (pc 2565): `Keep`, the skip flag and the `o_final` poll operands. -/
@[expose] def EntryRegs (e : Entry) (L : Launch) (g : Nat) (regs : Nat → Option Value) : Prop :=
  Keep e L g regs ∧
  regs rSkip = some (.pred e.skip) ∧
  regs rFinal = some (b32 ((L.sharedBase + oFinal) % 2^32)) ∧
  regs rZero = some (b32 0)

/-- The registers kept to the end: the warp-0 predicate and the TMEM base. -/
@[expose] def TailRegs (e : Entry) (L : Launch) (g : Nat) (regs : Nat → Option Value) : Prop :=
  regs rLow = some (.pred (decide (tidOf L g < 32))) ∧ regs rBase = some e.base

/-- The registers at the LSE store: its guard, the row index word, the operands of the output
row address and the LSE address. -/
@[expose] def LseRegs (e : Entry) (L : Launch) (g : Nat) (regs : Nat → Option Value) : Prop :=
  TailRegs e L g regs ∧
  regs rValid = some (.pred e.valid) ∧
  regs rLead = some (.pred (lead (tidOf L g) && e.valid)) ∧
  regs rTile = some (.bits 32 (tileW e (tidOf L g))) ∧
  regs rOut = some (b64 e.outBase) ∧
  regs rHalf = some (b64 (tidOf L g / 16 % 2 * 64)) ∧
  regs rLseAddr = some (.bits 64 (lseAddrW e (tidOf L g)))

/-- The registers at the `j`-th output store: the valid flag and the addresses of the words
`j` to 63. -/
@[expose] def StoreRegs (e : Entry) (L : Launch) (g : Nat) (j : Nat)
    (regs : Nat → Option Value) : Prop :=
  TailRegs e L g regs ∧
  regs rValid = some (.pred e.valid) ∧
  ∀ k : Fin 64, j ≤ k.val → regs (rAddr k) = some (.bits 64 (addrW e (tidOf L g) k.val))

/-- The registers each site reads or hands on. -/
@[expose] def SiteRegs (e : Entry) (L : Launch) (g : Nat) (d : D)
    (regs : Nat → Option Value) : Prop :=
  match d.site with
  | .wait => EntryRegs e L g regs
  | .shfl | .waitLd => Keep e L g regs
  | .load => Keep e L g regs ∧ regs rRecv = some d.received
  | .lse => LseRegs e L g regs ∧ e.valid = true ∧ lead (tidOf L g) = true
  | .store j => StoreRegs e L g j.val regs ∧ e.valid = true
  | .join | .setMax | .roleWord | .sync1 | .sync0 => TailRegs e L g regs
  | .dealloc => TailRegs e L g regs ∧ tidOf L g < 32
  | .exit => True

/-- **The epilogue state predicate.** -/
@[expose] def AtD (e : Entry) (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  t.pc = Site.pc d.site ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧ SiteRegs e L g d t.regs

theorem atD_pc {e : Entry} {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD e L g d t) :
    t.pc = Site.pc d.site := h.1

theorem atD_fault {e : Entry} {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD e L g d t) :
    t.fault = none := h.2.2.2.1

/-- The guard a site's instruction may carry. -/
@[expose] def guardOk (d : D) (gd : Option (Nat × Bool)) : Prop :=
  gd = (instrAt (Site.pc d.site)).guard

/-- The guards of the sites: the LSE store, the output stores and the TMEM release are guarded,
every other site is not. -/
@[expose] def siteGuard : Site → Option (Nat × Bool)
  | .lse => some (rLead, false)
  | .store _ => some (rValid, false)
  | .dealloc => some (rLow, false)
  | _ => none

/-- The guards of the instructions at the sites. -/
theorem site_guard (s : Site) : (instrAt (Site.pc s)).guard = siteGuard s := by
  cases s with
  | store k => revert k; decide +kernel
  | _ => kernel_rfl

private theorem guard_pred {t : TState} {p : Nat} (h : t.regs p = some (.pred true)) :
    guardHolds t (some (p, false)) = .ok true := by
  simp [guardHolds, readReg, h, bind, Except.bind, pure, Except.pure]

theorem guardOk_sound {e : Entry} {L : Launch} {g : Nat} {d : D} {t : TState}
    {gd : Option (Nat × Bool)} (h : AtD e L g d t) (hg : guardOk d gd) :
    guardHolds t gd = .ok true := by
  simp only [guardOk, site_guard] at hg
  subst hg
  obtain ⟨-, -, -, -, hs⟩ := h
  rcases d with ⟨s, v⟩
  cases s with
  | lse =>
    obtain ⟨⟨-, -, hl, -⟩, hv, hd⟩ := hs
    rw [hv, hd] at hl
    exact guard_pred hl
  | store j =>
    obtain ⟨⟨-, hv, -⟩, hval⟩ := hs
    rw [hval] at hv
    exact guard_pred hv
  | dealloc =>
    obtain ⟨⟨hl, -⟩, hlt⟩ := hs
    rw [decide_eq_true hlt] at hl
    exact guard_pred hl
  | _ => rfl

end Pred

/-! ## The machine -/

/-- **The epilogue machine** of thread `g` for the hand-off `e` of its softmax role. -/
@[expose, reducible] def machine (e : Entry) (L : Launch) (g : Nat) :
    SiteMachine .deferred kernel Assumptions.all L g where
  D := D
  init := {}
  pc d := Proof.Epilogue.Site.pc d.site
  AtD := AtD e L g
  atD_pc h := atD_pc h
  atD_fault h := atD_fault h
  guardOk := guardOk
  guardOk_sound h hg := guardOk_sound h hg
  inv := Proof.Epilogue.Control.Inv e (g % L.block)
  next := Proof.Epilogue.Control.next e L g

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Epilogue

end
end

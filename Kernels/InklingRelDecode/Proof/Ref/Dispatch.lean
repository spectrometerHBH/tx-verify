-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Cert.TypedRun
public import Lemmas.V5.Machine
public import Lemmas.Hw.Register.EventRegFrame
public import Lemmas.V5.Step.OutRun
public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Proof.Contracts

/-! ## Ref.Dispatch -/

section

public section

/-! # Pure-PCC dispatch loop of the worker warps (`Ref/Dispatch.lean`)

Flow-free, Cert-free public definitions of the worker warps' (warps 4 to 7) dispatch loop: the
loop head `setmaxnreg.inc 256` (pc 2337), the named barrier `bar.sync 1` (2338), the address add
(2339) and the role byte's `ld.shared.u8` (2340), whose value selects (2341 to 2343) the loader
entry (2344), the MMA entry (2422), the idle round (2333 to 2336), the exit (2853 to 2855) or the
bad-byte rendezvous (2557, 2558). The transition system (`Site.pc`, `target`, `readTarget`, `D`,
`next`, `Inv`, `init`) is the legacy `Proof.Dispatch` one; `AtD` replaces its register table by
explicit semantic register equalities.

Registers are named by semantic anchors read off `Decoded.kernel`:
* `regLow`: the guard predicate of the `tcgen05.dealloc` at 2854 (`tid < 32`);
* `regWarpWord`, `regSmemBase`: the operands of the address add at 2339 (the warp word `x` that
  the startup shuffle broadcast, and the shared window base);
* `regRoleAddr`: the destination of that add (the role byte's address register at 2340);
* `regRole`: the destination of the role byte load at 2340;
* `regBad`: the predicate the compare at 2341 writes.

**Entry contract** (at the loop head, pc 2337, `AtD Keep L g x ⟨.head, n⟩ t`): `t.pc = 2337`,
`t.sub = 0`, `t.acc = []`, `t.fault = none`, `Keep t.regs`, `regLow = .pred (tid < 32)`,
`regWarpWord = b32 x` and `regSmemBase = b32 L.sharedBase`.

**Exit contract** (at the loader entry 2344 and the MMA entry 2422, where `next` returns
`some none` once the entry's `setmaxnreg.dec` fires): the same equalities as at the head, at
`t.pc = 2344` or `t.pc = 2422`, with `Keep t.regs`. `Keep` is any predicate on the register file
that the three registers the loop writes (`dispatchWrites`) do not disturb (`KeepStable`); the
callers use it to carry the startup's registers that the loader and the MMA warp read. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Dispatch
open PTX PTX.V5

noncomputable section

/-- The sites of the dispatch loop (the enumeration of `Contracts.lean`). -/
abbrev Site := Proof.Dispatch.Site

@[expose] def Site.pc : Site → Nat
  | .head => 2337 | .sync => 2338 | .read => 2340
  | .idleDec => 2333 | .idleSync => 2334 | .idleSyncAgain => 2335 | .idleInc => 2336
  | .badSync => 2557 | .badSyncAgain => 2558
  | .loaderEntry => 2344 | .mmaEntry => 2422
  | .exitSync => 2853 | .exitDealloc => 2854 | .ret => 2855

/-- The byte is the index of the branch table at PC 2343. Larger indices take the
guarded branch at PC 2342 and rendezvous twice before retrying dispatch. -/
@[expose] def target : Nat → Site
  | 0 => .loaderEntry | 1 => .mmaEntry | 2 => .idleDec | 3 => .exitSync
  | _ => .badSync

@[expose] def readTarget (bs : List (Option Byte)) : Option Site := do
  let v ← (rebuild 3 bs).toOption
  let .bits 32 r ← (extendLoaded (.zero 32) 8 v).toOption | none
  pure (target (truncBits 32 r).toNat)

structure D where
  site : Site
  round : Nat

@[expose] def next (L : Launch) (g : Nat) (d : D) (e : Event) : Option (Option D) :=
  let go := fun s => some (some {d with site := s})
  let again := some (some ⟨.head, d.round + 1⟩)
  match d.site with
  | .head => go .sync
  | .sync => go .read
  | .read =>
    match e.kind with
    | .rd _ bs => (readTarget bs).map fun s => some {d with site := s}
    | _ => none
  | .idleDec => go .idleSync
  | .idleSync => go .idleSyncAgain
  | .idleSyncAgain => go .idleInc
  | .idleInc | .badSyncAgain => again
  | .badSync => go .badSyncAgain
  | .exitSync => go (if g % L.block < 32 then .exitDealloc else .ret)
  | .exitDealloc => go .ret
  | .ret => none
  | .loaderEntry | .mmaEntry => some none

/-- Only warp 0 deallocates. -/
@[expose] def Inv (L : Launch) (g : Nat) (d : D) : Prop := d.site = .exitDealloc → g % L.block < 32

/-- The first state of round `round`: the loop head. -/
@[expose] def init (round : Nat) : D := ⟨.head, round⟩

/-! ### Semantic register anchors extracted from `Decoded.kernel` -/

/-- Destination register of the integer instruction at `pc`. -/
@[expose] def intDstAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins => match ins.op with
    | .int i => match i.dsts with | some r :: _ => r | _ => 0
    | _ => 0
  | none => 0

/-- Register source `k` of the integer instruction at `pc`. -/
@[expose] def intSrcAt (pc k : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins => match ins.op with
    | .int i => match i.srcs[k]? with | some (.reg r) => r | _ => 0
    | _ => 0
  | none => 0

/-- Destination register of the memory instruction at `pc`. -/
@[expose] def memDstAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins => match ins.op with
    | .mem a => match a.dsts with | some r :: _ => r | _ => 0
    | _ => 0
  | none => 0

/-- Guard predicate register of the instruction at `pc`. -/
@[expose] def guardRegAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins => match ins.guard with | some (p, _) => p | none => 0
  | none => 0

/-- `tid < 32`: the guard of the deallocation at 2854. -/
abbrev regLow : Nat := guardRegAt 2854
/-- The warp word `x` the startup shuffle broadcast. -/
abbrev regWarpWord : Nat := intSrcAt 2339 1
/-- The shared window base word. -/
abbrev regSmemBase : Nat := intSrcAt 2339 0
/-- The role byte's address register (`regSmemBase + regWarpWord`). -/
abbrev regRoleAddr : Nat := intDstAt 2339
/-- The role byte. -/
abbrev regRole : Nat := memDstAt 2340
/-- The predicate `role > 3`. -/
abbrev regBad : Nat := intDstAt 2341

/-- The registers the dispatch loop writes. -/
@[expose] def dispatchWrites : List Nat := [regRoleAddr, regRole, regBad]

/-- A predicate on the register file that the dispatch loop's writes do not disturb. -/
@[expose] def KeepStable (Keep : (Nat → Option Value) → Prop) : Prop :=
  ∀ regs r v, r ∈ dispatchWrites → Keep regs → Keep (Function.update regs r (some v))

/-- The register equalities the dispatch code itself reads at a site. -/
@[expose] def RegsAt (L : Launch) (g x : Nat) (s : Site) (t : TState) : Prop :=
  match s with
  | .ret => True
  | .exitSync => t.regs regLow = some (.pred (decide (g % L.block < 32)))
  | .exitDealloc => t.regs regLow = some (.pred true)
  | .read =>
    t.regs regLow = some (.pred (decide (g % L.block < 32))) ∧
    t.regs regWarpWord = some (V5.Core.b32 x) ∧
    t.regs regSmemBase = some (V5.Core.b32 L.sharedBase) ∧
    t.regs regRoleAddr = some (V5.Core.b32 ((L.sharedBase + x) % 2 ^ 32))
  | _ =>
    t.regs regLow = some (.pred (decide (g % L.block < 32))) ∧
    t.regs regWarpWord = some (V5.Core.b32 x) ∧
    t.regs regSmemBase = some (V5.Core.b32 L.sharedBase)

/-- **The concrete state of a dispatch state** `d` of a thread whose warp word is `x`. -/
@[expose] def AtD (Keep : (Nat → Option Value) → Prop) (L : Launch) (g x : Nat) (d : D)
    (t : TState) : Prop :=
  t.pc = d.site.pc ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧ Keep t.regs ∧
    RegsAt L g x d.site t

/-- The guard of a site: only the deallocation is guarded (by `regLow`). -/
@[expose] def guardOf : Site → Option (Nat × Bool)
  | .exitDealloc => some (regLow, false)
  | _ => none

/-! ### The machine -/

theorem guardOk_sound {Keep : (Nat → Option Value) → Prop} {L : Launch} {g x : Nat} {d : D}
    {t : TState} {gd : Option (Nat × Bool)} (h : AtD Keep L g x d t) (hg : gd = guardOf d.site) :
    guardHolds t gd = .ok true := by
  subst hg
  obtain ⟨s, n⟩ := d
  cases s
  case exitDealloc =>
    have hr : t.regs regLow = some (.pred true) := h.2.2.2.2.2
    simp [guardOf, guardHolds, readReg, hr, bind, Except.bind, pure, Except.pure]
  all_goals rfl

/-- **The dispatch loop as a V5 site machine**, starting at the loop head of `round`. -/
@[expose, reducible]
def machine (Keep : (Nat → Option Value) → Prop) (L : Launch) (g x round : Nat) :
    SiteMachine .deferred kernel Assumptions.all L g where
  D := D
  init := init round
  pc := fun d => d.site.pc
  AtD := AtD Keep L g x
  atD_pc h := h.1
  atD_fault h := h.2.2.2.1
  guardOk := fun d gd => gd = guardOf d.site
  guardOk_sound h hg := guardOk_sound h hg
  inv := Inv L g
  next := next L g

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Dispatch

end
end

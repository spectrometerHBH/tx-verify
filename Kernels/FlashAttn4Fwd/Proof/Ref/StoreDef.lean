-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.Defs
public import Lemmas.V5.Machine

public section

/-! # The idle warp and the epilogue store warp as abstract states (V5)

**Idle.** Warp 15 lowers its register count (`setmaxnreg.dec 72`), passes every later role test
and returns.

**Store.** Warp 13 of both CTAs (all 32 lanes) walks the static schedule of its cluster
(`Work`). For item `i` it handles the two output stages `st = 0, 1`: it waits for the correction
warps to have staged the stage (`+256 + 8 st`, parity `i % 2`), issues the stage's two TMA stores
(one per 64-column half `h`), commits them as a bulk group; after both stages it waits until at
most one group still reads shared memory, frees stage 0 (`+272`), waits for the last group and
frees stage 1 (`+280`). Then it moves to the next item or leaves.

The concrete-state predicates `AtD` state, per site, the registers the role still reads, as
semantic functions of the state (register indices named after the PTX registers they hold). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Idle
open PTX PTX.Proof PTX.V5.Core

noncomputable section

inductive Site where
  | setMaxReg | exit
  deriving DecidableEq

@[expose] def Site.pc : Site → Nat
  | .setMaxReg => Ref.Sites.setMaxReg_0
  | .exit => Ref.Sites.exit_0

/-- An idle state: the next event. -/
structure D where
  site : Site

/-- The idle warp's first state. -/
@[expose] def start : D := ⟨.setMaxReg⟩

/-- The idle warp is warp 15. -/
@[expose] def Inv (L : Launch) (g : Nat) (_ : D) : Prop := warpOf L g = 15

@[expose] def next (d : D) (_ : Event) : Option (Option D) :=
  match d.site with
  | .setMaxReg => some (some ⟨.exit⟩)
  | .exit => none

/-- `%r1`: the warp index the role tests read. -/
abbrev rWarp : Nat := 336

/-- **An idle thread at state `d`**: at the site, and before the role tests the warp index. -/
@[expose] def AtD (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  t.pc = d.site.pc ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧
    match d.site with
    | .setMaxReg => t.regs rWarp = some (b32 (warpOf L g))
    | .exit => True

theorem atD_pc {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.pc = d.site.pc := h.1

theorem atD_sub {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.sub = 0 := h.2.1

theorem atD_acc {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.acc = [] := h.2.2.1

theorem atD_fault {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.fault = none := h.2.2.2.1

/-- The idle warp as a site machine. -/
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
  next := fun d e => next d e

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Idle

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Store
open PTX PTX.Proof PTX.V5.Core Work
open Prologue (sb)

noncomputable section

/-- The store warp's next event. -/
inductive Site where
  /-- `setmaxnreg.dec 72`, the role's first instruction. -/
  | setMaxReg
  /-- The poll of stage `st`'s staged barrier. -/
  | wait (st : Fin 2)
  /-- The TMA store of half `h` of stage `st`. -/
  | tma (st h : Fin 2)
  /-- The bulk-group commit of stage `st`. -/
  | commit (st : Fin 2)
  /-- `cp.async.bulk.wait_group.read 1` (`r = 0`) and `… 0` (`r = 1`). -/
  | drain (r : Fin 2)
  /-- The arrival freeing stage `st`. -/
  | free (st : Fin 2)
  /-- The common exit. -/
  | exit
  deriving DecidableEq

@[expose] def Site.pc : Site → Nat
  | .setMaxReg => Ref.Sites.setMaxReg_3
  | .wait 0 => Ref.Sites.mbarWait_28 | .wait 1 => Ref.Sites.mbarWait_29
  | .tma 0 0 => Ref.Sites.tensorCopy_10 | .tma 0 1 => Ref.Sites.tensorCopy_11
  | .tma 1 0 => Ref.Sites.tensorCopy_12 | .tma 1 1 => Ref.Sites.tensorCopy_13
  | .commit 0 => Ref.Sites.bulkCommit_0 | .commit 1 => Ref.Sites.bulkCommit_1
  | .drain 0 => Ref.Sites.bulkWait_0 | .drain 1 => Ref.Sites.bulkWait_1
  | .free 0 => Ref.Sites.mbarArrive_8 | .free 1 => Ref.Sites.mbarArrive_9
  | .exit => Ref.Sites.exit_0

/-- A store state: the next event and the index of the current item. -/
structure D where
  site : Site
  i : Nat

/-- The role's first state, at its `setmaxnreg`. -/
@[expose] def start : D := ⟨.setMaxReg, 0⟩

/-- Outside the exit, the current item is one of the cluster's items. -/
@[expose] def Inv (L : Launch) (g : Nat) (d : D) : Prop := d.site ≠ .exit → d.i < Work.T L g

/-- After item `i`: the next item, or the exit. -/
@[expose] def itemEnd (L : Launch) (g : Nat) (d : D) : D :=
  if d.i + 1 < Work.T L g then ⟨.wait 0, d.i + 1⟩ else ⟨.exit, d.i⟩

/-- The abstract successor after event `e`. A site whose event is counted moves on only with
an event of its kind (an undefined behaviour stops the machine). -/
@[expose] def next (L : Launch) (g : Nat) (d : D) (e : Event) : Option (Option D) :=
  match d.site with
  | .setMaxReg => some (some (if 0 < Work.T L g then ⟨.wait 0, 0⟩ else ⟨.exit, 0⟩))
  | .wait st =>
    match e.kind with
    | .wait _ _ ok _ _ => some (some { d with site := if ok then .tma st 0 else .wait st })
    | _ => none
  | .tma st h =>
    match e.kind with
    | .tensorStore _ _ => some (some { d with site := if h = 0 then .tma st 1 else .commit st })
    | _ => none
  | .commit st =>
    match e.kind with
    | .bulkCommit => some (some { d with site := if st = 0 then .wait 1 else .drain 0 })
    | _ => none
  | .drain r =>
    match e.kind with
    | .bulkWait _ _ => some (some { d with site := .free r })
    | _ => none
  | .free st =>
    match e.kind with
    | .arrive _ _ _ _ _ =>
      some (some (if st = 0 then { d with site := .drain 1 } else itemEnd L g d))
    | _ => none
  | .exit => none

/-- The output row of item `i` of this CTA as the code computes it: the query block shifted
by 9 (`shl.b32`), `or` the CTA's 128-row half (`%r402 = %r3 << 7`). -/
@[expose] def orowW (L : Launch) (g i : Nat) : BitVec 64 :=
  orW (shlW (mblkW L g i) (BitVec.ofInt 64 9))
    (shlW (BitVec.ofNat 64 (rank L g)) (BitVec.ofInt 64 7))

/-- Stage `st`'s staged barrier (`+256 + 8 st`, polled) and free barrier (`+272 + 8 st`,
arrived on) in the thread's CTA. -/
@[expose] def stagedAt (L : Launch) (g st : Nat) : Loc :=
  ⟨.shared, g / L.block, L.sharedBase + 256 + 8 * st⟩
@[expose] def freeAt (L : Launch) (g st : Nat) : Loc :=
  ⟨.shared, g / L.block, L.sharedBase + 272 + 8 * st⟩

/-! ### Register names -/

/-- `%r1`, `%r2`, `%r3`: the warp index, the shared base, the CTA's parity. -/
abbrev rWarp : Nat := 336
abbrev rSmem : Nat := 337
abbrev rPar : Nat := 338
/-- `%r3601`: the cluster index; `param_13`'s item count. -/
abbrev rCluster : Nat := 3936
abbrev rTot : Nat := 3905
/-- `%r331 .. %r334`: the divisors and multipliers. -/
abbrev rNb : Nat := 666
abbrev rNbMul : Nat := 667
abbrev rH : Nat := 668
abbrev rHMul : Nat := 669
/-- `%rs2 .. %rs5`: the 16-bit shift bytes. -/
abbrev rNbS1h : Nat := 309
abbrev rNbS2h : Nat := 310
abbrev rHS1h : Nat := 311
abbrev rHS2h : Nat := 312
/-- The shift bytes converted to 32 bits. -/
abbrev rNbS1 : Nat := 390
abbrev rNbS2 : Nat := 391
abbrev rHS1 : Nat := 394
abbrev rHS2 : Nat := 395
/-- The staging buffers of stage `st`, half `h` (`+3072`, `+19456`, `+35840`, `+52224`). -/
abbrev rSrc00 : Nat := 399
abbrev rSrc01 : Nat := 396
abbrev rSrc10 : Nat := 397
abbrev rSrc11 : Nat := 398
/-- `%nclusterid.x`, the free barrier of stage 1 (`+280`), the CTA's row half (`%r3 << 7`). -/
abbrev rGrid : Nat := 400
abbrev rFree1 : Nat := 401
abbrev rRowHi : Nat := 402
/-- The staged barriers (`+256`, `+264`), the free barrier of stage 0 (`+272`). -/
abbrev rStaged0 : Nat := 970
abbrev rStaged1 : Nat := 971
abbrev rFree0 : Nat := 3251
/-- `%rd1`: the O map's parameter address. -/
abbrev rMapA : Nat := 3941
/-- The item registers: the work index, batch, head, query block, stage parity. -/
abbrev rWork : Nat := 3925
abbrev rBatch : Nat := 3926
abbrev rHead : Nat := 3927
abbrev rMblk : Nat := 3928
abbrev rPhase : Nat := 3929
/-- The output rows of stage 0 and stage 1. -/
abbrev rRow : Nat := 973
abbrev rRow1 : Nat := 976
/-- The generic O map, the cache policy, the column coordinates `0` and `64`, the count `1`. -/
abbrev rMap : Nat := 4099
abbrev rPolicy : Nat := 4100
abbrev rCol0 : Nat := 974
abbrev rCol1 : Nat := 975
abbrev rOne : Nat := 977

/-! ### The concrete states -/

/-- The registers of the start (the prologue's hand-off the store warp reads). -/
@[expose] def StartRegs (L : Launch) (g : Nat) (t : TState) : Prop :=
  t.regs rWarp = some (b32 13) ∧ t.regs rSmem = some (sb L 0) ∧
  t.regs rPar = some (b32 (rank L g)) ∧ t.regs rCluster = some (b32 (cid L g)) ∧
  t.regs rTot = some (b32 (totOf L)) ∧
  t.regs rNb = some (b32 (nb L)) ∧ t.regs rNbMul = some (b32 (nbMul L)) ∧
  t.regs rH = some (b32 (heads L)) ∧ t.regs rHMul = some (b32 (hMul L)) ∧
  t.regs rNbS1h = some (.bits 16 (BitVec.ofNat 64 (nbS1 L))) ∧
  t.regs rNbS2h = some (.bits 16 (BitVec.ofNat 64 (nbS2 L))) ∧
  t.regs rHS1h = some (.bits 16 (BitVec.ofNat 64 (hS1 L))) ∧
  t.regs rHS2h = some (.bits 16 (BitVec.ofNat 64 (hS2 L))) ∧
  t.regs rStaged0 = some (sb L 256) ∧ t.regs rFree0 = some (sb L 272) ∧
  t.regs rMapA = some (.ptr 64 false (.param (param "7")) 0)

/-- The launch constants the item loop reads. -/
@[expose] def LoopRegs (L : Launch) (g : Nat) (t : TState) : Prop :=
  t.regs rWarp = some (b32 13) ∧ t.regs rTot = some (b32 (totOf L)) ∧
  t.regs rNb = some (b32 (nb L)) ∧ t.regs rNbMul = some (b32 (nbMul L)) ∧
  t.regs rH = some (b32 (heads L)) ∧ t.regs rHMul = some (b32 (hMul L)) ∧
  t.regs rNbS1 = some (.bits 32 (nbS1W L)) ∧ t.regs rNbS2 = some (.bits 32 (nbS2W L)) ∧
  t.regs rHS1 = some (.bits 32 (hS1W L)) ∧ t.regs rHS2 = some (.bits 32 (hS2W L)) ∧
  t.regs rSrc00 = some (sb L 3072) ∧ t.regs rSrc01 = some (sb L 19456) ∧
  t.regs rSrc10 = some (sb L 35840) ∧ t.regs rSrc11 = some (sb L 52224) ∧
  t.regs rGrid = some (.bits 32 (GW L)) ∧ t.regs rFree1 = some (sb L 280) ∧
  t.regs rRowHi = some (.bits 32 (shlW (BitVec.ofNat 64 (rank L g)) (BitVec.ofInt 64 7))) ∧
  t.regs rStaged0 = some (sb L 256) ∧ t.regs rStaged1 = some (sb L 264) ∧
  t.regs rFree0 = some (sb L 272) ∧
  t.regs rMapA = some (.ptr 64 false (.param (param "7")) 0)

/-- The registers of item `i`. -/
@[expose] def ItemRegs (L : Launch) (g i : Nat) (t : TState) : Prop :=
  t.regs rWork = some (.bits 32 (workW L g i)) ∧ t.regs rBatch = some (.bits 32 (batchW L g i)) ∧
  t.regs rHead = some (.bits 32 (headW L g i)) ∧ t.regs rPhase = some (.bits 32 (phaseW i))

/-- The registers of the TMA stores of stage 0: the row, the map, the policy, column `0`. -/
@[expose] def TmaRegs (L : Launch) (g i : Nat) (t : TState) : Prop :=
  t.regs rRow = some (.bits 32 (orowW L g i)) ∧
  t.regs rMap = some (.ptr 64 true (.param (param "7")) 0) ∧
  t.regs rPolicy = some (.bits 64 (truncBits 64 (BitVec.ofInt 64 0))) ∧
  t.regs rCol0 = some (.bits 32 (immW 0))

/-- `TmaRegs` with column `64`. -/
@[expose] def Tma1Regs (L : Launch) (g i : Nat) (t : TState) : Prop :=
  TmaRegs L g i t ∧ t.regs rCol1 = some (.bits 32 (immW 64))

/-- The registers a store site reads. -/
@[expose] def Regs (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  match d.site with
  | .setMaxReg => StartRegs L g t
  | .wait 0 => LoopRegs L g t ∧ ItemRegs L g d.i t ∧ t.regs rRow = some (.bits 32 (orowW L g d.i))
  | .tma 0 0 => LoopRegs L g t ∧ ItemRegs L g d.i t ∧ TmaRegs L g d.i t
  | .tma 0 1 | .commit 0 | .wait 1 => LoopRegs L g t ∧ ItemRegs L g d.i t ∧ Tma1Regs L g d.i t
  | .tma 1 _ => LoopRegs L g t ∧ ItemRegs L g d.i t ∧ Tma1Regs L g d.i t ∧
    t.regs rRow1 = some (.bits 32 (orW (orowW L g d.i) (BitVec.ofInt 64 256)))
  | .commit 1 | .drain 0 => LoopRegs L g t ∧ ItemRegs L g d.i t
  | .free _ | .drain 1 => LoopRegs L g t ∧ ItemRegs L g d.i t ∧
    t.regs rOne = some (.bits 32 (immW 1))
  | .exit => True

/-- **A store thread at state `d`**: at the site's instruction, no pending sub-step, and the
registers the rest of the role reads. -/
@[expose] def AtD (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  t.pc = d.site.pc ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧ Regs L g d t

theorem atD_pc {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.pc = d.site.pc := h.1

theorem atD_sub {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.sub = 0 := h.2.1

theorem atD_acc {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.acc = [] := h.2.2.1

theorem atD_fault {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.fault = none := h.2.2.2.1

/-- The store warp as a site machine. -/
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
  inv := fun d => d.site = .setMaxReg ∨ Inv L g d
  next := next L g

/-- The event-shape table of the store warp. A tensor store site fires a tensor store (or its
undefined behaviour); its map and box are not stated here. -/
@[expose] def Ev (_P : Params) (L : Launch) (g : Nat) (d : D) (e : Event) : Prop :=
  match d.site with
  | .setMaxReg => ∃ inc n inst, e.kind = .setMaxReg inc n inst
  | .wait st => ∃ ok, e.kind = .wait (stagedAt L g st) (d.i % 2) ok true .cta
  | .tma _ _ => (∃ a sp, e.kind = .tensorStore a sp) ∨ ∃ f, e.kind = .ub f
  | .commit _ => e.kind = .bulkCommit
  | .drain r => e.kind = .bulkWait .read (if r = 0 then 1 else 0)
  | .free st => e.kind = .arrive (freeAt L g st) 0 1 true .cta
  | .exit => e.kind = .exit

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Store

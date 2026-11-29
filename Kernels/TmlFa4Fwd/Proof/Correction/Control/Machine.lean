-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Correction.Data.Machine
public import Kernels.TmlFa4Fwd.Proof.Correction.Data.State
public import Lemmas.Flow.CodeU

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Correction.Control
open PTX.Proof PTX.Flow
open Epilogue (i32 sub32 shl)

/-- Bitsets of the retained register ids, in blocks of 256. -/
@[expose] def controlReg (r : Nat) : Bool :=
  let bits : Nat := match r / 256 with
    | 2 => 0x7c11f0000000004f820020000000000000000000000000000000000000000000
    | 3 => 0x2
    | 4 => 0x204000000000
    | 6 => 0x5407ffffffadf0000000000000000000
    | 9 => 0x8000000000000000000000000000000000004000000000000000000000
    | 22 => 0x9240100000000000000000000000000000000000000000000000000000000000
    | 23 => 0x40080000000000004124800
    | 24 => 0x100000000000000000000000
    | 25 => 0x200010000800042001840030800610000915fc00000000000000000000000
    | 26 => 0x100008000420018400308006100000002000100008000400020001000080004
    | 27 => 0x4300c009024900124800200002000100008000400020001000080004000200
    | 28 => 0xaffaf8000000000000000000000000
    | 29 => 0x4f0080000000000000000
    | 35 => 0x3d0000000
    | 37 => 0x2000000000000000002800000000000000
    | _ => 0
  bits.testBit (r % 256)

/-- Both scheduler passes, request selection and the role exit retain their strict facts. -/
@[expose] def schedulerSite : Site → Bool
  | .setmax | .bar1 | .arr _ | .word _ | .down _ | .up _ _ | .total _ | .vote _
  | .pre _ | .tiles _ | .q0 | .q1 | .uk | .nb _ | .free | .wend _ | .barEnd _ | .exit _ => true
  | _ => false

noncomputable section

@[expose] def liveAt (site : Site) : List Nat :=
  let pc := match site with
    | .rldw .. => site.pc + 1
    | _ => site.pc
  if schedulerSite site then Flow.live pc else (Flow.live pc).filter controlReg

/-- Scheduler words, the trip counter and the two ballot results. -/
structure V where
  sc : Epilogue.D := { site := .start }
  ukw : BitVec 64 := 0
  trip : BitVec 64 := 0
  b0 : BitVec 64 := 0
  b1 : BitVec 64 := 0

structure D where
  site : Site
  v : V
  k : Fin 4 := 0

/-- Supply the common scheduler arithmetic with its control inputs. -/
@[expose] def V.scheduler (v : V) : Correction.V :=
  { sc := v.sc, ukw := v.ukw, trip := v.trip, b0 := v.b0, b1 := v.b1 }

@[expose] def D.scheduler (d : D) : Correction.D := ⟨d.site, d.v.scheduler, d.k⟩

/-- Reuse scheduler calculations and site tables on the retained control fields. -/
instance : Coe D Correction.D := ⟨D.scheduler⟩

@[expose] def erase (d : Correction.D) : D :=
  ⟨d.site, ⟨d.v.sc, d.v.ukw, d.v.trip, d.v.b0, d.v.b1⟩, d.k⟩

abbrev live (d : D) := liveAt d.site

@[expose] def values (p : Params) (L : Launch) (g : Nat) (d : D) : List (Nat × Value) :=
  let v := d.v.scheduler
  match d.site with
  | .rbar _ | .rscale _ | .rvote _ | .rwait _ | .rarr _ _ | .rld _ _ | .rldw _ _ | .rst _ _ =>
    valuesRound v L g ++ valuesTile p L g v
  | .farr0 | .fbar _ | .fsum _ | .fmax _ | .farr _ | .fw _ _ | .fence _ | .fdone _ _
  | .fld _ _ | .fwl _ _ | .fst _ _ _ =>
    finalControlRegs L g ++ fAddrs L g 0 ++ fAddrs L g 1 ++ valuesTile p L g v
  | .lse _ =>
    [(7491, .bits 64 (lseAddr p L g v)), (7077, .bits 32
      (sub32 (sub32 v.sc.c1 v.sc.c0) (shl (rowOff p L g v.sc) 8)))] ++
      finalControlRegs L g ++ valuesTile p L g v
  | _ => Correction.values p L g d.scheduler

@[expose] def valueOf (p : Params) (L : Launch) (g : Nat) (d : D) (r : Nat) : Value :=
  ((values p L g d).lookup r).getD (((valuesRole p L g).lookup r).getD
    (((valuesStart p L g).lookup r).getD (.pred false)))

abbrev facts (p : Params) (L : Launch) (g : Nat) (d : D) :=
  factsFrom (live d) (valueOf p L g d)

@[expose] def succ (p : Params) (L : Launch) (g : Nat) (d : D) (e : Event) : Option (Option D) :=
  match d.site with
  | .rscale st => match e.kind with
    | .rd .. => some (some ⟨.rvote st, d.v, 0⟩)
    | _ => none
  | .fsum st => match e.kind with
    | .rd .. => some (some ⟨.fmax st, d.v, 0⟩)
    | _ => none
  | .fmax st => match e.kind with
    | .rd .. => some (some ⟨.farr st, d.v, 0⟩)
    | _ => none
  | .rld st c => match e.kind with
    | .tc (.ld ..) => some (some ⟨.rldw st c, d.v, 1⟩)
    | _ => none
  | .fld st j => match e.kind with
    | .tc (.ld ..) => some (some ⟨.fwl st j, d.v, 0⟩)
    | _ => none
  | .fdone 1 1 => some (some (erase (afterFinal p L g d.scheduler)))
  | .lse 0 => some (some (erase (afterLse p L g d.scheduler 0)))
  | _ => (Correction.succ p L g d.scheduler e).map (Option.map erase)

@[expose, reducible]
def code (p : Params) (L : Launch) (g : Nat) : Code kernel Assumptions.all L g where
  D := D
  init := ⟨.setmax, {}, 0⟩
  pc := (·.site.pc)
  sub := (·.k.val)
  inv := fun d => d.k = 0 ∨ d.site.midOk d.k
  facts := facts p L g
  next := succ p L g

end
end PTX.Kernels.TmlFa4Fwd.Proof.Correction.Control

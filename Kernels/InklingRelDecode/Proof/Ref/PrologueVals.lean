-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Cert.TypedRun
public import Lemmas.V5.Step.Combinators
import Tactics.PccClose
public import Lemmas.Hw.Register.EventRegFrame
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tma
import Lemmas.V5.SiteStep.Mem
public import Kernels.InklingRelDecode.Proof.Ref.Prologue

/-! ## Ref.PrologueVals -/

section

public section

/-! # The prologue as a value machine: states and data facts (pure V5)

The value states of the prologue (`Prologue.Data.D`): a control state (`Prologue.Control.D`, the
state of `Ref.Prologue.machine`) with the words its loads returned (`Prologue.Data.Vals`: the
block-table words of the preload and the query halves). The legacy Flow value machine
(`Proof/Prologue/Data/Machine.lean`) imports these definitions, so that both machines have one
state type and one vocabulary of data facts (`Tag`, `Tag.reg`, `tags`).

The data facts of a state are registers named by a `Tag` (`tags`) that hold the scale constant,
the launch strides, the head's row and column offsets, the row and column of each loaded page,
the zero half and the loaded and packed query halves. `Ref.PrologueVals.machine` is the native
value machine: the native control machine (`Ref.Prologue.machine`) on `D.c`, with the data
predicate `DataAt` (the registers of `tags` hold their values `tval`) and the successor `succ`
(the control successor, with the words of a load). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open PTX

/-- The destination of query load `i`. -/
@[expose] def qDst (i : Fin 64) : Nat := if i.val = 0 then 198 else 199 + i.val

end PTX.Kernels.InklingRelDecode.Proof.Prologue

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Data
open PTX PTX.V5.Core

noncomputable section

/-- The words a value event returned. -/
structure Vals where
  /-- The block-table word of preload block `b`, half `h`. -/
  pay : Fin 3 → Fin 2 → Value := fun _ _ => b32 0
  /-- The half a query load returned (the zero half until the load). -/
  q : Fin 64 → Value := fun _ => .bits 16 0

structure D where
  c : Control.D := {}
  v : Vals := {}

/-- The value the bytes of a load rebuild to. -/
@[expose] def loadVal (bs : List (Option Byte)) : Value := (rebuild 3 bs).toOption.getD (b32 0)

/-- The words after the control step on `e` from `d`. -/
@[expose] def record (d : D) (e : Event) : Vals :=
  match d.c.site, e.kind with
  | .lb b h, .rd _ bs =>
    ⟨Function.update d.v.pay b (Function.update (d.v.pay b) h (loadVal bs)), d.v.q⟩
  | .ldq j, .rd _ bs => ⟨d.v.pay, Function.update d.v.q j (loadVal bs)⟩
  | _, _ => d.v

/-- The register of a data fact. -/
@[expose] def Tag.reg : Tag → Nat
  | .scale => 525 | .stride => 529 | .rows => 530 | .cols => 531 | .oy => 494 | .ox => 495
  | .row b h => [684, 704, 726].getD b 0 + 5 * h.val
  | .col b h => [683, 703, 725].getD b 0 + 3 * h.val
  | .zero => 199 | .qh k => Prologue.qDst k | .qw i k => 747 + 5 * i.val + k.val

/-- The scale constant of the launch (parameter 15), held from the startup to the exit. -/
@[expose]
def scaleVal (L : Launch) : Value := .bits 32 (truncBits 32 ((L.params (param "15")).getD 0))

/-- Position `(b, k)` of a site in the sites of its preload block, in instruction order. -/
@[expose] def pos : Site → Option (Fin 3 × Nat)
  | .pb b j => some (b, [0, 3, 7, 11, 14].getD j 0)
  | .arr b => some (b, 1)
  | .lb b h => some (b, 2 + 8 * h.val)
  | .psh b => some (b, 4)
  | .pel b j => some (b, [5, 8, 12, 15].getD j 0)
  | .ptc b j => some (b, [6, 9, 13, 16].getD j 0)
  | _ => none

/-- The sites before the preload blocks that keep the stride words. -/
@[expose] def early : Site → Bool
  | .sMax | .ld _ | .el _ | .init _ | .fnc0 | .bar2 => true
  | _ => false

/-- The facts of the query halves from `lo` below `hi`. -/
@[expose] def qhs (lo hi : Nat) : List Tag :=
  ((List.finRange 64).filter fun k => lo ≤ k.val ∧ k.val < hi).map .qh

/-- The data facts of a site: from the launch before the first loaded row, then the head's origin
and a block's rows and columns while its copies read them. -/
@[expose] def oldTags (s : Site) : List Tag :=
  .scale :: match pos s with
  | none => if early s then [.stride, .rows, .cols] else []
  | some (b, k) =>
    (if b = 0 ∧ k ≤ 2 then [.rows, .cols] else [.oy, .ox]) ++ [.stride] ++
    (if 3 ≤ k ∧ k ≤ 9 then [.row b 0] else []) ++ (if 6 ≤ k then [.col b 0] else []) ++
    (if 9 ≤ k then [.col b 1] else []) ++ (if 11 ≤ k then [.row b 1] else [])

/-- The scale fact the Softmax entry takes over. -/
@[expose] def scaleFact (L : Launch) : Nat × Value := (525, scaleVal L)

/-- The data facts of the query sites: the zero half and the loaded halves, then the packed words
not yet stored and the halves not yet packed. -/
@[expose] def qTags : Site → List Tag
  | .ldq j => [.zero] ++ qhs 0 j.val
  | .stq i j => ((List.finRange 4).filter (j.val ≤ ·.val)).map (.qw i) ++ qhs (8 * (i.val + 1)) 64
  | _ => []

/-- The data facts of a site. -/
@[expose] def tags (s : Site) : List Tag := oldTags s ++ qTags s

end

end PTX.Kernels.InklingRelDecode.Proof.Prologue.Data

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueVals
open PTX PTX.V5.Core
open Proof.Prologue Proof.Prologue.Data Ref.Prologue

noncomputable section

/-- **The successor**: the native control successor, with the words of a load. -/
@[expose] def succ (Q : Params) (L : Launch) (g : Nat) (d : Data.D) (e : Event) :
    Option (Option Data.D) :=
  (Ref.Prologue.next Q L g d.c e).map (Option.map fun c => ⟨c, record d e⟩)

/-- The row of the box of a page word: the word times the page stride plus the head's rows. -/
@[expose] def rowVal (Q : Params) (L : Launch) (g : Nat) (pay : Value) : Value :=
  u32 ((word pay).toNat * Q.pageRows + Q.headRows * ctaY L g)

/-- The column of half `h` of a tile: the broadcast bit, the head's column offset, 128 a half. -/
@[expose] def colVal (Q : Params) (L : Launch) (g : Nat) (bc : Value) (h : Fin 2) : Value :=
  u32 (64 * ((word bc).toNat % 2) + 128 * h.val + Q.headCols * ctaY L g)

/-- A query half: what its load returned, or the zero half of a group whose loads are masked. -/
@[expose] def qv (L : Launch) (g : Nat) (d : Data.D) (k : Fin 64) : Value :=
  if queryOn (g % L.block) (k.val / 16) d.c = true then d.v.q k else .bits 16 0

/-- The value of a data fact at a state. -/
@[expose] def tval (Q : Params) (L : Launch) (g : Nat) (d : Data.D) : Tag → Value
  | .scale => scaleVal L
  | .stride => u32 Q.pageRows | .rows => u32 Q.headRows | .cols => u32 Q.headCols
  | .oy => u32 (Q.headRows * ctaY L g)
  | .ox => u32 (Q.headCols * ctaY L g)
  | .row b h => rowVal Q L g (d.v.pay b h)
  | .col _ h => colVal Q L g d.c.broadcast h
  | .zero => .bits 16 0 | .qh k => qv L g d k
  | .qw i k => joinValue (qv L g d ⟨8 * i.val + 2 * k.val, by omega⟩)
      (qv L g d ⟨8 * i.val + 2 * k.val + 1, by omega⟩)

/-- **The data predicate**: the register of every data fact of the site holds its value. -/
@[expose] def DataAt (Q : Params) (L : Launch) (g : Nat) (d : Data.D) (t : TState) : Prop :=
  ∀ τ ∈ tags d.c.site, t.regs τ.reg = some (tval Q L g d τ)

/-- **The prologue as a native value machine** (for data thread `g` with TMEM base word `w`): the
native control machine on `D.c`, with the data predicate `DataAt`. -/
@[expose, reducible] def machine (Q : Params) (L : Launch) (g : Nat) (w : Value) :
    V5.SiteMachine .deferred kernel Assumptions.all L g where
  D := Data.D
  init := {}
  pc d := Site.pc d.c.site
  sub d := Site.sub d.c.site
  AtD d t := Ref.Prologue.AtD Q L g w d.c t ∧ DataAt Q L g d t
  atD_pc h := atD_pc h.1
  atD_fault h := atD_fault h.1
  guardOk d := guardOk L g d.c
  guardOk_sound h hg := guardOk_sound h.1 hg
  inv d := inv L g d.c
  next := succ Q L g

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueVals

end

end

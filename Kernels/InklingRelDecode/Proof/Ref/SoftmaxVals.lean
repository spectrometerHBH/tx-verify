-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.Softmax
public import Kernels.InklingRelDecode.Spec
public import Kernels.InklingRelDecode.Proof.Contracts
public import Assumption.IdealReal
public import Kernels.InklingRelDecode.Proof.Ref.PrologueKit
import Kernels.InklingRelDecode.Proof.Cert.Shard0
public import Mathlib.Tactic.FinCases
public import Lemmas.V5.Cert.CodeCert
import Kernels.InklingRelDecode.Proof.Cert.Paths0

/-! ## Ref.SoftmaxVals -/

section

public section

/-! # The softmax value machine: Flow-free definitions (`Ref/SoftmaxVals.lean`)

The words the softmax value machine carries over the control machine (`Ref/Softmax.lean`), with
no `Lemmas/Flow` import:

* **Outcomes** (`Ref.Vals`): the outcomes of the floating instructions of the rescale factor on
  any source values (`maxE`, `setpE`, `subE`, `mulE`, `ex2E`, `floatE`), restated verbatim from
  the Flow libraries (`Lemmas/Flow/{FloatOutcome, MaxCore, SetpCore, ArithCore, Ex2Core,
  ReadRun, OutRun, Widen}`); `okVal` takes an outcome's value with a default.
* **Words** (`Lib`): the scale word, the new maximum, the rescale factor's registers, the running
  maximum and sum after a round, and the round's row sum. The legacy layer proves them equal to
  its run forms (`Lib/Alpha.lean`).
* **States** (`Softmax.Data`): the carried words `Vals`, the value states `D`, the record of an
  event `record` and the successor `succ`, shared with the legacy `Softmax.Data.code`.
* **The machine** (`Ref.SoftmaxVals`): the data facts `dF` of a state, the data predicate
  `DataAt` and the site machine `machine e L g R0`, the control machine
  `Ref.Softmax.machine e L g R0` with the data facts.

## Entry and exit contracts

At `.setMaxReg` (pc 574) the data facts are the scale parameter in register 525 (`entryFact`,
`scaleVal L`); at `.epilogue` there are none: the value machine hands the epilogue what the
control machine does. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Vals
open PTX PTX.Assumption PTX.V5.Core

noncomputable section

/-- The value of an outcome, `dflt` where it faults. -/
@[expose] def okVal (dflt : Value) : Exec Value → Value
  | .ok v => v
  | .error _ => dflt

/-- The truth of a comparison outcome (`false` where it faults). -/
@[expose] def okPred : Exec Bool → Bool
  | .ok b => b
  | .error _ => false

/-- The truth of a predicate value (`false` for any other). -/
@[expose] def predOf : Value → Bool
  | .pred b => b
  | _ => false

/-- The value of a register or `0f` operand. -/
@[expose] def opndVal (V : Nat → Value) : Opnd → Value
  | .reg r => V r
  | .f32imm b => .bits 32 (BitVec.ofNat 64 b)
  | _ => .pred false

/-- One `.f32` lane. -/
abbrev ty1 (fmt : FloatFmt) : FTy := { fmt := fmt, lanes := 1 }

/-- `max.f32`. -/
abbrev maxI : FloatInstr := { op := .max, ty := ty1 .f32, dsts := [], srcs := [] }
/-- `mul{.ftz}.f32`. -/
abbrev mulI (fz : Bool) : FloatInstr :=
  { op := .mul, ty := ty1 .f32, ftz := fz, dsts := [], srcs := [] }
/-- `sub{.ftz}.f32`. -/
abbrev subI (fz : Bool) : FloatInstr :=
  { op := .sub, ty := ty1 .f32, ftz := fz, dsts := [], srcs := [] }
/-- `add{.ftz}.f32`. -/
abbrev addI (fz : Bool) : FloatInstr :=
  { op := .add, ty := ty1 .f32, ftz := fz, dsts := [], srcs := [] }
/-- `fma.rnd{.ftz}.f32`. -/
abbrev fmaI (rnd : FloatRound) (fz : Bool) : FloatInstr :=
  { op := .fma, ty := ty1 .f32, rnd := some rnd, ftz := fz, dsts := [], srcs := [] }
/-- `setp.c{.ftz}.f32`. -/
abbrev setpI (c : FCmp) (fz : Bool) : FloatInstr :=
  { op := .setp c none, ty := ty1 .f32, ftz := fz, dsts := [], srcs := [] }
/-- `ex2.approx{.ftz}.f32`. -/
abbrev ex2I (fz : Bool) : FloatInstr :=
  { op := .ex2, ty := ty1 .f32, mode := .approx, ftz := fz, dsts := [], srcs := [] }

/-- The value the Core rule (THREAD-FLOAT) writes for a one-destination floating instruction. -/
@[expose] def coreFloat (f : FloatInstr) (vs : List Value) : Exec Value := do
  let outs ← (List.range f.ty.lanes).mapM fun j => do
    let xs ← vs.mapM fun v => classify f.ty.fmt (floatLane f.ty v j)
    match f.lane xs with
    | some o => pure o
    | none => throw .noRule
  match outs with
  | [.val v] => pure (v.toValue f.ty.fmt)
  | [.val v0, .val v1] => pure (.pair (v0.toValue f.ty.fmt) (v1.toValue f.ty.fmt))
  | _ => throw .noRule

/-- The two `.f32` elements of a pair value in the extended reals. -/
@[expose] def pairRead (v : Value) : Option (Exec (EReal × EReal)) :=
  match Assumption.readEReal .f32 (splitValue 64 v).1,
    Assumption.readEReal .f32 (splitValue 64 v).2 with
  | some (.ok x0), some (.ok x1) => some (pure (x0, x1))
  | some (.error e), _ => some (.error e)
  | some (.ok _), some (.error e) => some (.error e)
  | _, _ => none

/-- The ideal-real outcome (ASM-IDEAL) of `fma`, `add` and `mul`. -/
@[expose] def idealVal (f : FloatInstr) (vs : List Value) : Option (Exec Value) :=
  let fmt := f.ty.fmt
  match f.op, f.ty.lanes, vs with
  | .add, 1, [a, b] => bindRead (readEReal fmt a) fun x => bindRead (readEReal fmt b) fun y =>
      (addEReal x y).map fun r => pure (erealValue fmt r)
  | .fma, 1, [a, b, c] => bindRead (readEReal fmt a) fun x => bindRead (readEReal fmt b) fun y =>
      bindRead (readEReal fmt c) fun z =>
        ((mulEReal x y).bind fun p => addEReal p z).map fun r => pure (erealValue fmt r)
  | .mul, 2, [a, b] => bindRead (pairRead a) fun (x0, x1) => bindRead (pairRead b) fun (y0, y1) =>
      match mulEReal x0 y0, mulEReal x1 y1 with
      | some r0, some r1 => some (pure (.pair (erealValue .f32 r0) (erealValue .f32 r1)))
      | _, _ => none
  | _, _, _ => some (throw .noRule)

/-- **The outcome of a floating instruction** under the ideal-real reading. -/
@[expose, irreducible] def floatE (f : FloatInstr) (vs : List Value) : Exec Value :=
  match idealVal f vs with
  | some r => r
  | none => coreFloat f vs

/-- The ideal-real outcome of `max.f32` on two or three source values. -/
@[expose] def idealMax : List Value → Option (Exec Value)
  | [a, b] => bindRead (readEReal .f32 a) fun x => bindRead (readEReal .f32 b) fun y =>
      some (pure (erealValue .f32 (max x y)))
  | [a, b, c] => bindRead (readEReal .f32 a) fun x => bindRead (readEReal .f32 b) fun y =>
      bindRead (readEReal .f32 c) fun z => some (pure (erealValue .f32 (max (max x y) z)))
  | _ => some (throw .noRule)

/-- **The outcome of `max.f32`**. -/
@[expose, irreducible] def maxE (vs : List Value) : Exec Value :=
  match idealMax vs with
  | some r => r
  | none => coreFloat maxI vs

/-- The Boolean the Core rule of a one-lane comparison writes. -/
@[expose] def coreSetp (f : FloatInstr) (va vb : Value) : Exec Bool := do
  let xa ← classify f.ty.fmt va
  let xb ← classify f.ty.fmt vb
  match f.lane [xa, xb] with
  | some (.pred r) => pure r
  | _ => throw .noRule

/-- The comparison operator of an ordered or unordered floating comparison. -/
@[expose] def fcmpBase : FCmp → Option Cmp
  | .ord c | .unord c => some c
  | _ => none

/-- The ideal-real outcome of a comparison. -/
@[expose] def idealSetp (c : FCmp) (va vb : Value) : Option (Exec Bool) :=
  match fcmpBase c with
  | some cmp => bindRead (readEReal .f32 va) fun x => bindRead (readEReal .f32 vb) fun y =>
      some (pure (erealCompare cmp x y))
  | none => some (throw .noRule)

/-- **The outcome of a comparison**. -/
@[expose, irreducible] def setpE (c : FCmp) (fz : Bool) (va vb : Value) : Exec Bool :=
  match idealSetp c va vb with
  | some r => r
  | none => coreSetp (setpI c fz) va vb

/-- The ideal-real outcome of `mul.f32`. -/
@[expose] def idealMul (va vb : Value) : Option (Exec Value) :=
  bindRead (readEReal .f32 va) fun x => bindRead (readEReal .f32 vb) fun y =>
    (mulEReal x y).map fun r => pure (erealValue .f32 r)

/-- The ideal-real outcome of `sub.f32`. -/
@[expose] def idealSub (va vb : Value) : Option (Exec Value) :=
  bindRead (readEReal .f32 va) fun x => bindRead (readEReal .f32 vb) fun y =>
    (addEReal x (-y)).map fun r => pure (erealValue .f32 r)

/-- **The outcome of `mul.f32`**. -/
@[expose, irreducible] def mulE (fz : Bool) (va vb : Value) : Exec Value :=
  match idealMul va vb with
  | some r => r
  | none => coreFloat (mulI fz) [va, vb]

/-- **The outcome of `sub.f32`**. -/
@[expose, irreducible] def subE (fz : Bool) (va vb : Value) : Exec Value :=
  match idealSub va vb with
  | some r => r
  | none => coreFloat (subI fz) [va, vb]

/-- A finite operand of an approximation as a real; `none` for an infinite or NaN one. -/
@[expose] def finiteVal (v : Value) : Option (Exec ℝ) :=
  bindRead (readEReal .f32 v) fun x => if x = ⊤ ∨ x = ⊥ then none else some (pure x.toReal)

/-- The exact power of two of a finite operand (ASM-APPROX). -/
@[expose] def ex2Val (va : Value) : Option (Exec Value) :=
  bindRead (finiteVal va) fun x => some (pure (.float .f32 (Real.rpow 2 x)))

/-- **The outcome of an approximate power of two** read as its exact function. -/
@[expose, irreducible] def ex2E (fz : Bool) (va : Value) : Exec Value :=
  match ex2Val va with
  | some r => r
  | none => coreFloat (ex2I fz) [va]

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Vals

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.V5.Core PTX.Kernels.InklingRelDecode.Proof.Ref.Vals

noncomputable section

/-- The scale word `%r498 = %r525 * log2(e)` of pc 601. -/
@[expose] def scaleWord (s : Value) : Value :=
  okVal (.bits 32 0) (mulE false s (.bits 32 (BitVec.ofNat 64 1069066811)))

/-- The value of `%r1522` after the maximum of the carried maximum, the row's own and the
partner half's maximum (pc 1839). -/
@[expose] def mxWord (m a b : Value) : Value := okVal (.bits 32 0) (maxE [m, a, b])

/-- The registers the rescale factor's run reads, as a value function. -/
@[expose] def alphaIn (c m mx : Value) (r : Nat) : Value :=
  if r = 1914 then m else if r = 498 then c else if r = 1522 then mx else b32 0

/-- The registers after the rescale factor (pcs 1840 to 1846): `%r507`, with the test `%p168`.
-/
@[expose] def alphaVal (c m mx : Value) : Nat → Value :=
  let V0 := alphaIn c m mx
  let V1 := Function.update V0 167 (.pred (okPred (setpE (.ord .eq) false (V0 1522)
    (.bits 32 (BitVec.ofNat 64 4286578688)))))
  let V2 := Function.update V1 1523
    (if predOf (V1 167) then opndVal V1 (.f32imm 0) else opndVal V1 (.reg 1522))
  let V3 := Function.update V2 1524 (okVal (.bits 32 0) (subE false (V2 1914) (V2 1523)))
  let V4 := Function.update V3 1270 (okVal (.bits 32 0) (mulE false (V3 498) (V3 1524)))
  let V5 := Function.update V4 168 (.pred (okPred (setpE (.ord .ge) false (V4 1270)
    (.bits 32 (BitVec.ofNat 64 3238002688)))))
  let V6 := Function.update V5 1269 (okVal (.bits 32 0) (ex2E true (V5 1270)))
  Function.update V6 507
    (if predOf (V6 168) then opndVal V6 (.f32imm 1065353216) else opndVal V6 (.reg 1269))

/-- The running maximum after the round (the selection of pc 949). -/
@[expose] def mNext (c m mx : Value) : Value :=
  if predOf (alphaVal c m mx 168) then opndVal (alphaVal c m mx) (.reg 1914)
  else opndVal (alphaVal c m mx) (.reg 1522)

/-- The row sum of a round (register 1531, pc 2235): the lane's sum and its partner's. -/
@[expose] def psWord (s r : Value) : Value := okVal (b32 0) (floatE (addI false) [s, r])

/-- The running sum after a round (pc 950): the old sum, the factor and the round's row sum. -/
@[expose] def lStep (l f ps : Value) : Value := okVal (b32 0) (floatE (fmaI .rn false) [l, f, ps])

end
end PTX.Kernels.InklingRelDecode.Proof.Lib

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX

noncomputable section

/-- `mov.b32 d, {a, b}`. -/
@[expose] def pack32Op (d : Nat) (s : List Nat) : Op :=
  .move ⟨.pack, .int .b 32, [some d], [.reg (s.getD 0 0), .reg (s.getD 1 0)]⟩

/-- The outcome: the join of two halves of two bytes. -/
@[expose] def pack32E : List Value → Exec Value
  | [x, y] => if x.bytes = 2 ∧ y.bytes = 2 then .ok (joinValue x y) else .error .typeMismatch
  | _ => .error .noRule

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.V5.Core Control

noncomputable section

/-- The softmax scale parameter, as the startup left it in register 525. -/
@[expose] def scaleVal (L : Launch) : Value :=
  .bits 32 (truncBits 32 ((L.params (param "15")).getD 0))

/-- The scale word `%r498` of pc 601. -/
@[expose] def scaleW (L : Launch) : Value := Lib.scaleWord (scaleVal L)

/-- The bias word of a block that has none (a 16-bit zero). -/
@[expose] def dflt : Value := .bits 16 0

/-- The words the events and the straight code between them returned. -/
structure Vals where
  /-- The running maximum, register 1914. -/
  m : Value := b32 4286578688
  /-- The new maximum of the round, register 1522. -/
  mx : Value := b32 0
  /-- The running maximum the last round started from (`m` before the update of pc 949). -/
  mp : Value := b32 4286578688
  /-- The running sum, register 1915 (zero from pc 944, updated at pc 950). -/
  l : Value := b32 0
  /-- The round's row sum, register 1531 (set at pc 2235 from the shuffle of pc 2234). -/
  ps : Value := b32 0
  /-- The words the accumulator load of pc 2260 returned. -/
  ov : List Value := []
  /-- The 64 words the score load of pc 1265 returned. -/
  s : List Value := []
  /-- The bias words the loads of the phase in progress (preloads, loop) returned, by index. -/
  ld : Nat → Value := fun _ => dflt
  /-- The bias words the packs of registers 1916 to 1947 hold. -/
  cur : Nat → Value := fun _ => dflt

/-- The value states: a control state and the carried words. -/
structure D where
  c : Control.D := {}
  v : Vals := {}

/-- The data fact the prologue hands over at the softmax entry. -/
@[expose] def entryFact (L : Launch) : Nat × Value := (525, scaleVal L)

/-- The sites on a path between the shuffle of pc 1838 and the update of pc 949. -/
@[expose] def inRound : Site → Bool
  | .shfl6 | .waitO | .bar22 | .shfl7 | .shfl8 | .shfl9 | .shfl10 | .store10 | .bar23 | .ldL
  | .shfl11 | .shfl12 | .ldO | .waitLdO | .bar24 | .stO | .waitStO => true
  | _ => false

/-- The sites after the first code: the loop's loads, its poll and the exit. -/
abbrev loopB (s : Site) : Prop := s = .waitS ∨ s = .nxt 0 ∨ s = .epilogue

/-- The round's row sum after an event: the shuffle of pc 2234 sets it. -/
@[expose] def psOf (k : Kind) (old : Value) : Value :=
  match k with
  | .shfl _ sent _ _ recv _ => Lib.psWord sent recv
  | _ => old

/-- The words after the control step from `d` on `e` to the site `s`. -/
@[expose] def record (L : Launch) (d : D) (e : Event) (s : Site) : Vals :=
  match d.c.site, e.kind with
  | .shfl5, .shfl _ sent _ _ recv _ => {d.v with mx := Lib.mxWord d.v.m sent recv}
  | .shfl6, _ | .shfl12, _ | .waitStO, _ =>
    let q := if d.c.site = .shfl6 then psOf e.kind d.v.ps else d.v.ps
    if s = .bar20 then
      {d.v with
        m := Lib.mNext (scaleW L) d.v.m d.v.mx, mp := d.v.m, ps := q,
        l := Lib.lStep d.v.l (Lib.alphaVal (scaleW L) d.v.m d.v.mx 507) q}
    else {d.v with ps := q}
  | .ldO, .tc (.ld _ vals _) => {d.v with ov := vals}
  | .ldS, .tc (.ld _ vals _) => {d.v with s := vals}
  | .bar0, _ =>
    if loopB s then
      {d.v with m := b32 4286578688, l := b32 0, cur := fun _ => dflt, ld := fun _ => dflt}
    else {d.v with ld := fun _ => dflt}
  | .pre j, .rd _ bs =>
    let ld := Function.update d.v.ld j.val (Lib.loadWord bs)
    if loopB s then {d.v with m := b32 4286578688, l := b32 0, cur := ld, ld := fun _ => dflt}
    else {d.v with ld := ld}
  | .nxt j, .rd _ bs => {d.v with ld := Function.update d.v.ld j.val (Lib.loadWord bs)}
  | .bar21, _ | .arrive, _ =>
    if s = .arrive then d.v else {d.v with cur := d.v.ld, ld := fun _ => dflt}
  | _, _ => d.v

/-- **The successor**: the control successor, with the words. -/
@[expose] def succ (e : Entry) (L : Launch) (g : Nat) (d : D) (ev : Event) : Option (Option D) :=
  (Control.next e L g d.c ev).map (Option.map fun c => ⟨c, record L d ev c.site⟩)

theorem succ_inv {e : Entry} {L : Launch} {g : Nat} {d d' : D} {ev : Event}
    (h : succ e L g d ev = some (some d')) :
    ∃ c', Control.next e L g d.c ev = some (some c') ∧ d' = ⟨c', record L d ev c'.site⟩ := by
  unfold succ at h
  cases hn : Control.next e L g d.c ev with
  | none => rw [hn] at h; cases h
  | some o =>
    cases o with
    | none => rw [hn] at h; cases h
    | some c => rw [hn] at h; exact ⟨c, rfl, (Option.some.inj (Option.some.inj h)).symm⟩

/-- The running maximum the round started from: the update of pc 949 keeps the old one. -/
@[expose] def m0 (d : D) : Value := if d.c.site = .bar20 ∨ d.c.site = .tmemSt then d.v.mp else d.v.m

/-- The words the exponent window's inputs are made of: the running maximum the round started
from, the round's maximum, the round, the bias words and the scores. -/
@[expose] def xKey (d : D) : Value × Value × Nat × (Nat → Value) × (Nat → Value) × List Value :=
  (m0 d, d.v.mx, d.c.i, d.v.cur, d.v.ld, d.v.s)

/-- The registers of the exponent window that the later code reads (the exponentials, the
row sum and the selected singles). -/
@[expose] def xKeys5 : List Nat :=
  (List.range 16).map (508 + ·) ++ [1529] ++ (List.range 24).map (1994 + ·)

/-- The rescale factor's registers: the new maximum, the test and the factor. -/
@[expose] def alphaFacts (L : Launch) (v : Vals) : List (Nat × Value) :=
  [(1522, v.mx), (168, Lib.alphaVal (scaleW L) v.m v.mx 168),
   (507, Lib.alphaVal (scaleW L) v.m v.mx 507)]

/-- The registers before the rescale run: the round's words and the loaded accumulator words
(registers 1547 and on). -/
@[expose] def rsV (L : Launch) (v : Vals) (r : Nat) : Value :=
  if 1547 ≤ r ∧ r < 1611 then v.ov.getD (r - 1547) (b32 0)
  else Lib.alphaVal (scaleW L) v.m v.mx r

/-- The words of the rescale chain (the data facts' words) of two states agree. -/
@[expose] def Vals.main (v w : Vals) : Prop := v.m = w.m ∧ v.mx = w.mx ∧ v.ov = w.ov

/-- The sites between the row sum's addition (pc 2235) and the update of the running sum
(pc 950). -/
@[expose] def psB : Site → Bool
  | .waitO | .bar22 | .shfl7 | .shfl8 | .shfl9 | .shfl10 | .store10 | .bar23 | .ldL | .shfl11
  | .shfl12 | .ldO | .waitLdO | .bar24 | .stO | .waitStO => true
  | _ => false

/-- **The running sum's facts** at a site: the sum (register 1915, zero from pc 944) at every
site of the loop, and the round's row sum (register 1531) from its addition to the update. -/
@[expose] def lFS (s : Site) (v : Vals) : List (Nat × Value) :=
  match s with
  | .setMaxReg | .bar0 | .pre _ | .epilogue => []
  | s => (1915, v.l) :: if psB s then [(1531, v.ps)] else []

/-- The running sum's facts of a state. -/
@[expose] def lF (d : D) : List (Nat × Value) := lFS d.c.site d.v


/-! ## The bias words and their packs -/

/-- `mov.u16 d, s`. -/
@[expose] def mv16Op (d s : Nat) : Op := .move ⟨.scalar, .int .u 16, [some d], [.reg s]⟩
/-- `mov.b16 d, 0`. -/
@[expose] def mi16Op (d : Nat) : Op := .move ⟨.scalar, .int .b 16, [some d], [.imm 0]⟩

/-- The outcome of a 16-bit move: the word itself. -/
@[expose] def mv16E : List Value → Exec Value
  | [x] => if x.bytes = 2 then .ok x else .error .typeMismatch
  | _ => .error .noRule

@[expose] def preReg (k : Nat) : Nat := 263 + k
@[expose] def nxtReg (k : Nat) : Nat := if k = 0 then 332 else 333 + k

/-- The facts of the first `n` words: register `reg k` holds word `k` (a zero past the loaded). -/
@[expose] def wordF (reg : Nat → Nat) (ws : Nat → Value) (n : Nat) : List (Nat × Value) :=
  (List.range n).map fun k => (reg k, ws k)

/-- The value of the pack of two halves. -/
@[expose] def packV (x y : Value) : Value := Ref.Vals.okVal (.bits 32 0) (pack32E [x, y])

/-- **The packs**: register `1916 + m` holds the pack of words `2m` and `2m + 1`. -/
@[expose] def packF (ws : Nat → Value) : List (Nat × Value) :=
  (List.range 32).map fun m => (1916 + m, packV (ws (2 * m)) (ws (2 * m + 1)))

/-- The registers of the packs and of the loop's words. -/
@[expose] def packK : List Nat := (List.range 32).map (1916 + ·)
@[expose] def nwK : List Nat := (List.range 64).map nxtReg

/-- The sites that hold the packs of the words of the round before. -/
@[expose] def wP : Site → Bool
  | .nxt _ | .waitS | .shfl4 | .ldS | .waitLd => true
  | _ => false

/-- The number of the loop's words the registers hold at a site. -/
@[expose] def wN : Site → Nat
  | .nxt j => j.val
  | .setMaxReg | .bar0 | .pre _ | .epilogue => 0
  | _ => 64

/-- **The facts of the bias words** at a site. -/
@[expose] def wFS (s : Site) (v : Vals) : List (Nat × Value) :=
  match s with
  | .pre j => wordF preReg v.ld j
  | s => (if wP s then packF v.cur else []) ++ wordF nxtReg v.ld (wN s)

@[expose] def wF (d : D) : List (Nat × Value) := wFS d.c.site d.v

/-- The sites whose step keeps (a part of) the words: not the preloads, the loop's loads, the
barrier of the entry and the two sites that pack. -/
@[expose] def midB : Site → Bool
  | .setMaxReg | .bar0 | .pre _ | .nxt _ | .bar21 | .arrive | .epilogue => false
  | _ => true


/-- The number of the preloads' defaults, the packs of a run from `a` and the loop's defaults
set before a position. -/
@[expose] def preCnt (pc : Nat) : Nat := min 64 ((pc - 678) / 2)
@[expose] def pkCnt (a pc : Nat) : Nat := min 32 (pc - a)
@[expose] def nxtCnt (pc : Nat) : Nat := min 64 ((pc - 1122) / 2)

/-- The registers whose facts hold at a position of the path. -/
@[expose] def wKeys (k : WK) (pc : Nat) : List Nat :=
  if 2560 ≤ pc then [] else
    (if k ≠ .b then (if pc < 848 then 199 :: (List.range (preCnt pc)).map preReg else []) ++
        (List.range (pkCnt 816 pc)).map (1916 + ·)
      else (if pc < 1046 then nwK else []) ++ (List.range (pkCnt 1014 pc)).map (1947 - ·)) ++
    (if 1123 ≤ pc then 333 :: (List.range (nxtCnt pc)).map nxtReg else [])

/-- The loop's words are set to their defaults from pc 1123 (the epilogue has no facts). -/
@[expose] def wPost (pc : Nat) : Bool := decide (1123 ≤ pc ∧ pc < 2560)

/-- The values of the table before the loop's defaults: the 64 words (of the preloads or of the
loop's loads), their packs and the 16-bit zero. -/
@[expose] def wV1 (ws : Nat → Value) (r : Nat) : Value :=
  if 263 ≤ r ∧ r < 327 then ws (r - 263)
  else if 1916 ≤ r ∧ r < 1948 then packV (ws (2 * (r - 1916))) (ws (2 * (r - 1916) + 1))
  else if r = 332 then ws 0
  else if 334 ≤ r ∧ r < 397 then ws (r - 333)
  else dflt

/-- The values after them: the loop's words are zero. -/
@[expose] def wV2 (ws : Nat → Value) (r : Nat) : Value :=
  if r = 332 ∨ (334 ≤ r ∧ r < 397) then dflt else wV1 ws r

/-- The moves of a path: a default, a zero, a pack. -/
inductive WSp where
  | mv (d s : Nat)
  | mi (d : Nat)
  | pk (d a b : Nat)

/-- The moves by position: the preloads' defaults (pc 679 + 2k), the packs of the preloads' words
(816 + m) and of the loop's (1014 + i), the zero (1122) and the loop's defaults (1123 + 2k). -/
@[expose] def wSpec (pc : Nat) : Option WSp :=
  if 679 ≤ pc ∧ pc < 807 ∧ (pc - 679) % 2 = 0 then some (.mv (263 + (pc - 679) / 2) 199)
  else if 816 ≤ pc ∧ pc < 848 then
    some (.pk (1916 + (pc - 816)) (263 + 2 * (pc - 816)) (264 + 2 * (pc - 816)))
  else if 1014 ≤ pc ∧ pc < 1046 then
    some (.pk (1947 - (pc - 1014)) (nxtReg (2 * (31 - (pc - 1014))))
      (nxtReg (2 * (31 - (pc - 1014)) + 1)))
  else if pc = 1122 then some (.mi 333)
  else if 1123 ≤ pc ∧ pc < 1251 ∧ (pc - 1123) % 2 = 0 then
    some (.mv (nxtReg ((pc - 1123) / 2)) 333)
  else none

@[expose] def wSpecB (pc : Nat) : Bool := (wSpec pc).isSome

/-- The code of the paths. -/
@[expose] def wIvs : WK → List (Nat × Nat)
  | .a => [(576, 423), (1049, 208), (2560, 5)]
  | .p => [(807, 192), (1049, 208), (2560, 5)]
  | .b => [(1013, 244), (2560, 5)]

/-- The instruction of a move. -/
@[expose] def WSp.op : WSp → Op
  | .mv d s => mv16Op d s
  | .mi d => mi16Op d
  | .pk d a b => pack32Op d [a, b]

/-- The register a move writes. -/
@[expose] def WSp.dst : WSp → Nat
  | .mv d _ => d
  | .mi d => d
  | .pk d _ _ => d

/-- The registers a move reads. -/
@[expose] def WSp.srcs : WSp → List Nat
  | .mv _ s => [s]
  | .mi _ => []
  | .pk _ a b => [a, b]

/-- The outcome of a move on the values of its sources. -/
@[expose] def WSp.out : WSp → (Nat → Value) → Exec Value
  | .mv _ s, V => mv16E [V s]
  | .mi _, _ => .ok dflt
  | .pk _ a b, V => pack32E [V a, V b]

set_option maxRecDepth 100000 in
theorem wV1_pre (ws : Nat → Value) {i : Nat} (h : i < 64) : wV1 ws (263 + i) = ws i := by
  simp only [wV1]
  split_ifs <;> first | omega | (congr 1; omega)

set_option maxRecDepth 100000 in
theorem wV1_pack (ws : Nat → Value) {m : Nat} (h : m < 32) :
    wV1 ws (1916 + m) = packV (ws (2 * m)) (ws (2 * m + 1)) := by
  simp only [wV1]
  split_ifs <;> first | omega | (congr 2 <;> omega)

set_option maxRecDepth 100000 in
theorem wV1_nxt (ws : Nat → Value) {i : Nat} (h : i < 64) : wV1 ws (nxtReg i) = ws i := by
  simp only [wV1, nxtReg]
  split_ifs <;> first | omega | (congr 1; omega)

set_option maxRecDepth 100000 in
theorem wV2_nxt (ws : Nat → Value) {i : Nat} (h : i < 64) : wV2 ws (nxtReg i) = dflt := by
  simp only [wV2, nxtReg]
  split_ifs <;> first | rfl | omega

theorem dflt_bytes : dflt.bytes = 2 := rfl

theorem wV1_199 (ws : Nat → Value) : wV1 ws 199 = dflt := by simp [wV1]

theorem wV2_333 (ws : Nat → Value) : wV2 ws 333 = dflt := by simp [wV2, wV1]

theorem wV2_of (ws : Nat → Value) {r : Nat} (h : ¬(r = 332 ∨ 334 ≤ r ∧ r < 397)) :
    wV2 ws r = wV1 ws r := by simp [wV2, h]

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.InklingRelDecode.Proof.Ref.Vals
open PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

noncomputable section

/-- The softmax sites. -/
abbrev Site := Proof.Softmax.Site
/-- The value states, shared with the legacy value machine. -/
abbrev D := Proof.Softmax.Data.D
/-- The control hand-off record. -/
abbrev Entry := Proof.Softmax.Control.Entry

/-- The facts before the rescale run (pc 2262): the round's registers and the accumulator words
the load of pc 2260 returned. -/
@[expose] def rsFacts0 (V : Nat → Value) : List (Nat × Value) :=
  ([168, 498, 507, 1522] ++ (List.range 64).map (1547 + ·) ++ [1914]).map fun r => (r, V r)

/-- The product of the factor and the `j`-th accumulator word (pc `2262 + j`). -/
@[expose] def rsP (V : Nat → Value) (j : Nat) : Value :=
  okVal (.bits 32 0) (mulE false (V 507) (V (1547 + j)))

/-- The facts after the rescale run (pc 2326): the round's registers and the products. -/
@[expose] def rsFacts2 (V : Nat → Value) : List (Nat × Value) :=
  [(168, V 168), (498, V 498), (507, V 507), (1522, V 1522)] ++
    (List.range 64).map (fun j => (1612 + j, rsP V j)) ++ [(1914, V 1914)]

/-- **The data facts** of a site, with the words of the state. -/
@[expose] def dFS (L : Launch) (s : Site) (v : Vals) : List (Nat × Value) :=
  match s with
  | .setMaxReg | .bar0 => [entryFact L]
  | .pre _ => [entryFact L, (498, scaleW L)]
  | .epilogue => []
  | .waitLdO => rsFacts0 (rsV L v)
  | .bar24 | .stO => rsFacts2 (rsV L v)
  | s => [(498, scaleW L), (1914, v.m)] ++ if inRound s then alphaFacts L v else []

/-- **The data facts** of a state. -/
@[expose] def dF (L : Launch) (d : D) : List (Nat × Value) := dFS L d.c.site d.v

/-- **The data predicate**: every data fact of the state holds in the registers. -/
@[expose] def DataAt (L : Launch) (d : D) (t : TState) : Prop :=
  ∀ p ∈ dF L d, t.regs p.1 = some p.2

/-- The score pairs produced before the wait at pc 1298. -/
@[expose] def ScorePairs (d : D) (R : Nat → Option Value) : Prop :=
  d.c.site = .waitLd → ∀ i < 32, R (2447 + i) =
    some (joinValue (d.v.s.getD (2 * i) (b32 0)) (d.v.s.getD (2 * i + 1) (b32 0)))

/-- **The running sum's facts** of a state hold in the registers (`lF`). -/
@[expose] def SumAt (d : D) (R : Nat → Option Value) : Prop := ∀ p ∈ lF d, R p.1 = some p.2

/-- **The bias words' facts** of a state hold in the registers (`wF`). -/
@[expose] def WordsAt (d : D) (R : Nat → Option Value) : Prop := ∀ p ∈ wF d, R p.1 = some p.2

/-! ### The derived constants, by the runs that compute them

The code after the entry barrier derives the mask's constants from the thread index, the query
length, the words past and the scale (registers 462, 481, 482, 525): the preloads keep
`derPreKeys`, the loop keeps `derLoopKeys`. A state holds them as the registers of the first stop
of a local run from the barrier (`BarStart`), or from the last preload (pc 807) over the
registers of the first preload's stop (`PreSnap`, `LoopSnap`). -/

/-- The derived registers the preloads keep. -/
@[expose] def derPreKeys : List Nat := [1956, 1, 2, 496, 798, 482, 498, 805]

/-- The derived registers the loop keeps. -/
@[expose] def derLoopKeys : List Nat := [1, 2, 1956, 499] ++ (List.range 33).map (1960 + ·)

/-- The state after the entry barrier (pc 576) with the run's inputs. -/
@[expose] def BarStart (e : Entry) (L : Launch) (g : Nat) (s : TState) : Prop :=
  s.pc = 576 ∧ s.sub = 0 ∧ s.acc = [] ∧ s.fault = none ∧
  s.regs 462 = some (b32 (g % L.block)) ∧ s.regs 481 = some (b32 e.qlen) ∧
  s.regs 482 = some e.prior ∧ s.regs 525 = some (scaleVal L)

/-- A local run to a stop whose event is no undefined behaviour. -/
@[expose] def RunTo (L : Launch) (g : Nat) (s0 s1 : TState) : Prop :=
  Relation.ReflTransGen (Tau kernel Assumptions.all L g) s0 s1 ∧
    Stops kernel Assumptions.all L g s1 ∧ ∀ f, out kernel Assumptions.all L g s1 ≠ .ev (.ub f)

/-- The derived registers of the preloads: those of the first preload's stop (pc 680). -/
@[expose] def PreSnap (e : Entry) (L : Launch) (g : Nat) (R : Nat → Option Value) : Prop :=
  ∃ s0 s1, BarStart e L g s0 ∧ RunTo L g s0 s1 ∧ s1.pc = 680 ∧
    ∀ r ∈ derPreKeys, R r = s1.regs r

/-- A start of the loop's derived constants: the entry barrier, or the last preload (pc 807). -/
@[expose] def LoopStart (e : Entry) (L : Launch) (g : Nat) (s : TState) : Prop :=
  BarStart e L g s ∨ (s.pc = 807 ∧ s.sub = 0 ∧ s.acc = [] ∧ s.fault = none ∧ PreSnap e L g s.regs)

/-- The derived registers of the loop: those of the loop's first stop. -/
@[expose] def LoopSnap (e : Entry) (L : Launch) (g : Nat) (R : Nat → Option Value) : Prop :=
  ∃ s0 s1, LoopStart e L g s0 ∧ RunTo L g s0 s1 ∧ 848 < s1.pc ∧
    ∀ r ∈ derLoopKeys, R r = s1.regs r

/-- **The derived constants** of a state: none before the preloads and at the end. -/
@[expose] def DerAt (e : Entry) (L : Launch) (g : Nat) (d : D) (R : Nat → Option Value) : Prop :=
  match d.c.site with
  | .setMaxReg | .bar0 | .epilogue => True
  | .pre _ => PreSnap e L g R
  | _ => LoopSnap e L g R

/-! ### The round's key column -/

/-- The relations between the words of the key column. -/
inductive BA where
  /-- The split `%r478`, the split count `%r532` and the first column `%r1912 = split * 128` of
  the prologue. -/
  | k0
  /-- The split count `%r532` and the column stride `%r501 = splits * 128`. -/
  | s
  /-- The column `%r1912` is the key block `%r1913` times 128. -/
  | kn
  /-- The next column `%r503` is the next key block `%r502` times 128. -/
  | kn1
  /-- The key block `%r1913` is the next key block `%r502` (pc 1047). -/
  | eq
  /-- The column is the key block times 128 and the next key block is `splits` past it. -/
  | n1
  deriving DecidableEq

/-- The relation of an atom on a register file. -/
@[expose] def BA.holds (e : Entry) : BA → (Nat → Option Value) → Prop
  | .k0, R => R 478 = some (b32 e.split) ∧ R 532 = some (b32 e.splits) ∧
      R 1912 = some (Ref.Softmax.u32 (e.split * 128))
  | .s, R => R 532 = some (b32 e.splits) ∧ R 501 = some (Ref.Softmax.u32 (e.splits * 128))
  | .kn, R => ∃ x, R 1913 = some (Ref.Softmax.u32 x) ∧ R 1912 = some (Ref.Softmax.u32 (x * 128))
  | .kn1, R => ∃ x, R 502 = some (Ref.Softmax.u32 x) ∧ R 503 = some (Ref.Softmax.u32 (x * 128))
  | .eq, R => R 1913 = R 502
  | .n1, R => ∃ x, R 1913 = some (Ref.Softmax.u32 x) ∧ R 1912 = some (Ref.Softmax.u32 (x * 128)) ∧
      R 502 = some (Ref.Softmax.u32 (e.splits + x))

/-- **The atoms at a pc.** -/
@[expose] def bkAt (pc : Nat) : List BA :=
  if pc < 944 then [.k0]
  else if pc < 948 then [.k0, .s]
  else if pc = 948 then [.s, .kn]
  else if pc < 1047 then [.s, .kn, .kn1]
  else if pc = 1047 then [.s, .kn1, .eq]
  else if pc = 1048 then [.s, .kn, .kn1]
  else if pc < 1052 then [.s, .kn]
  else if pc < 1058 then [.s, .n1]
  else if pc < 2332 then [.s, .kn, .kn1]
  else []

/-- **The key column's facts** of a state: the table at its site's pc. -/
@[expose] def BlkAt (e : Entry) (d : D) (R : Nat → Option Value) : Prop :=
  ∀ a ∈ bkAt (Ref.Softmax.Site.pc d.c.site), a.holds e R

/-- **The softmax value machine** for thread `g`, handed the register file `R0` by the prologue:
the control machine `Ref.Softmax.machine e L g R0` on the control part, with the data facts. -/
@[expose] def machine (e : Entry) (L : Launch) (g : Nat) (R0 : Nat → Option Value) :
    SiteMachine .deferred kernel Assumptions.all L g where
  D := D
  init := {}
  pc d := Ref.Softmax.Site.pc d.c.site
  AtD d t := Ref.Softmax.AtD e L g R0 d.c t ∧ DataAt L d t
  atD_pc h := Ref.Softmax.atD_pc h.1
  atD_fault h := Ref.Softmax.atD_fault h.1
  guardOk d := Ref.Softmax.guardOk d.c
  guardOk_sound h hg := Ref.Softmax.guardOk_sound h.1 hg
  inv d := Proof.Softmax.Control.Inv e (g % L.block) d.c
  next := succ e L g

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

end
end

/-! ## Ref.SoftmaxValsAdr -/

section

public section

/-! # The softmax's address words: Flow-free definitions (`Ref/SoftmaxValsAdr.lean`)

The address words the softmax value machine carries in a pc-indexed table of register relations
(the atoms `AA`): the scratch store address `%r1533` and the scratch read address `%r500` the
setup computes from the thread index (pcs 577 to 811), and the `p_ready` arrival address
`%r1709` of round `i` (pc 1011), computed from the round index `%r2446` at the round's start
(pcs 1251 to 1254). `adAt pc` lists the atoms that hold at `pc`; the facts `AdrAt` of a state
are the table's at its site's pc.

The bias addresses: the row words of the thread index (`.tw`, pcs 576 to 597), the hand-off
inputs (`.inp`), the row pointer `%r1957 = bbN e t` (pcs 598 to 610), and the addresses
`%r(2141+j)` of the first block's bias loads (pcs 615 to 678) and `%r(2211+j)` of the next
block's (pcs 1058 to 1121), relative to the columns `%r1912` and `%r503`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX PTX.V5.Core PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax (u32 sx)
open PTX.Kernels.InklingRelDecode.Proof.Softmax.Control (row token headInGroup bitsOf)

/-! ## The bias addresses' values -/

/-- The row words of thread `t` the setup computes (pcs 576 to 596). -/
@[expose] def twV : Nat → Nat → Value
  | 793, t => b32 (t % 16)
  | 795, t => b32 (t / 32 % 4 * 16)
  | 796, t => b32 (row t)
  | 327, t => .bits 16 (BitVec.ofNat 64 (row t))
  | 328, t => .bits 16 (BitVec.ofNat 64 (row t * 43))
  | 329, t => .bits 16 (BitVec.ofNat 64 (token t))
  | 496, t => b32 (token t)
  | 330, t => .bits 16 (BitVec.ofNat 64 (token t * 6))
  | 331, t => .bits 16 (BitVec.ofNat 64 (headInGroup t))
  | 801, t => b32 (headInGroup t)
  | 802, t => b32 (headInGroup t)
  | 798, t => b32 (t / 16 % 2 * 64)
  | _, _ => b32 0

/-- The row words and the pcs where they hold. -/
@[expose] def twR : List (Nat × Nat × Nat) :=
  [(793, 577, 579), (795, 579, 579), (796, 580, 580), (327, 581, 594), (328, 582, 582),
    (329, 583, 593), (496, 584, 598), (330, 594, 594), (331, 595, 595), (801, 596, 596),
    (802, 597, 597), (798, 589, 610)]

/-- The first token's word (`%r610`, its low 32 bits read). -/
@[expose] noncomputable def fwN (e : Softmax.Control.Entry) : Nat :=
  ((bitsOf e.firstWord).getD 0).toNat

/-- `%r2206`: the token's row offset in `Rel`, a signed wide product. -/
@[expose] noncomputable def v2206 (e : Softmax.Control.Entry) (t : Nat) : Nat :=
  sx (fwN e + token t) * sx e.stride

/-- `%r2208`: the row's base. -/
@[expose] noncomputable def v2208 (e : Softmax.Control.Entry) (t : Nat) : Nat :=
  e.rel + v2206 e t * 2

/-- `%r2209`: plus the head's row. -/
@[expose] noncomputable def v2209 (e : Softmax.Control.Entry) (t : Nat) : Nat :=
  (e.head + headInGroup t) * 1280 % 2 ^ 32 * 2 + v2208 e t

/-- `%r2210`: minus the bias offset. -/
@[expose] noncomputable def v2210 (e : Softmax.Control.Entry) (t : Nat) : Nat :=
  sx (1280 + 2 ^ 32 - e.biasOffset % 2 ^ 32) * 2 + v2209 e t

/-- **The row pointer `%r1957`** of thread `t` (pc 610): plus the column half. -/
@[expose] noncomputable def bbN (e : Softmax.Control.Entry) (t : Nat) : Nat :=
  t / 16 % 2 * 64 * 2 + v2210 e t

/-- The atoms of the address table. -/
inductive AA where
  /-- The thread index (below 256), the shared base and the scratch base `%r792`. -/
  | base
  /-- The setup's words of the thread index (pcs 577, 587, 808, 810). -/
  | w794 | w797 | w808 | w809
  /-- The scratch store address (pc 809) and the scratch read address (pc 811). -/
  | a1533 | a500
  /-- The round's words from the round index `%r2446` (pcs 1251 to 1254 and 1011). -/
  | c940 | c504 | c941 | c505 | c1709
  /-- The round index `%r2446` (pcs 946, 1048) and its successor `%r1993` (pc 1053) are words. -/
  | k2446 | k1993
  /-- A row word of the thread index (`twV`). -/
  | tw (r : Nat)
  /-- The hand-off inputs of the row pointer and the split count. -/
  | inp
  /-- The head row `%r497` (pc 597). -/
  | h497
  /-- The row pointer's words (pcs 598 to 610). -/
  | c803 | c2206 | c2207 | c2208 | c806 | c2209 | c807 | c2210 | c1957
  /-- The columns `%r1912`, `%r501` and `%r503` are 32-bit words. -/
  | u1912 | u501 | u503
  /-- The address of the first block's bias load `j` (pc `615 + j`). -/
  | pre (j : Nat)
  /-- The address of the next block's bias load `j` (pc `1058 + j`). -/
  | nxt (j : Nat)

/-- The atoms as pairs of numbers (a tag and a parameter). -/
@[expose] def AA.code : AA → Nat × Nat
  | .base => (0, 0)
  | .w794 => (1, 0)
  | .w797 => (2, 0)
  | .w808 => (3, 0)
  | .w809 => (4, 0)
  | .a1533 => (5, 0)
  | .a500 => (6, 0)
  | .c940 => (7, 0)
  | .c504 => (8, 0)
  | .c941 => (9, 0)
  | .c505 => (10, 0)
  | .c1709 => (11, 0)
  | .k2446 => (12, 0)
  | .k1993 => (13, 0)
  | .inp => (14, 0)
  | .h497 => (15, 0)
  | .c803 => (16, 0)
  | .c2206 => (17, 0)
  | .c2207 => (18, 0)
  | .c2208 => (19, 0)
  | .c806 => (20, 0)
  | .c2209 => (21, 0)
  | .c807 => (22, 0)
  | .c2210 => (23, 0)
  | .c1957 => (24, 0)
  | .u1912 => (25, 0)
  | .u501 => (26, 0)
  | .u503 => (27, 0)
  | .tw r => (28, r)
  | .pre r => (29, r)
  | .nxt r => (30, r)

/-- The atom of a code. -/
@[expose] def AA.ofCode : Nat × Nat → AA
  | (0, _) => .base
  | (1, _) => .w794
  | (2, _) => .w797
  | (3, _) => .w808
  | (4, _) => .w809
  | (5, _) => .a1533
  | (6, _) => .a500
  | (7, _) => .c940
  | (8, _) => .c504
  | (9, _) => .c941
  | (10, _) => .c505
  | (11, _) => .c1709
  | (12, _) => .k2446
  | (13, _) => .k1993
  | (14, _) => .inp
  | (15, _) => .h497
  | (16, _) => .c803
  | (17, _) => .c2206
  | (18, _) => .c2207
  | (19, _) => .c2208
  | (20, _) => .c806
  | (21, _) => .c2209
  | (22, _) => .c807
  | (23, _) => .c2210
  | (24, _) => .c1957
  | (25, _) => .u1912
  | (26, _) => .u501
  | (27, _) => .u503
  | (28, r) => .tw r
  | (29, r) => .pre r
  | (30, r) => .nxt r
  | _ => .base

theorem AA.ofCode_code (a : AA) : AA.ofCode a.code = a := by
  cases a <;> rfl

instance : DecidableEq AA := fun a b =>
  if h : a.code = b.code then
    isTrue (by rw [← AA.ofCode_code a, ← AA.ofCode_code b, h])
  else isFalse (fun hab => h (hab ▸ rfl))

/-- The registers an atom reads. -/
@[expose] def AA.regs : AA → List Nat
  | .base => [462, 666, 792]
  | .w794 => [794]
  | .w797 => [797]
  | .w808 => [808]
  | .w809 => [809]
  | .a1533 => [1533]
  | .a500 => [500]
  | .c940 => [2446, 940]
  | .c504 => [2446, 504]
  | .c941 => [2446, 941]
  | .c505 => [2446, 505]
  | .c1709 => [2446, 1709]
  | .k2446 => [2446]
  | .k1993 => [1993]
  | .tw r => [r]
  | .inp => [610, 527, 2019, 485, 490, 532]
  | .h497 => [497]
  | .c803 => [803]
  | .c2206 => [2206]
  | .c2207 => [2207]
  | .c2208 => [2208]
  | .c806 => [806]
  | .c2209 => [2209]
  | .c807 => [807]
  | .c2210 => [2210]
  | .c1957 => [1957]
  | .u1912 => [1912]
  | .u501 => [501]
  | .u503 => [503]
  | .pre j => [1912, 1957, 2141 + j]
  | .nxt j => [503, 1957, 2211 + j]

/-- The relation of an atom on a register file. -/
@[expose] def AA.holds (e : Softmax.Control.Entry) (L : Launch) (g : Nat) :
    AA → (Nat → Option Value) → Prop
  | .base, R => g % L.block < 256 ∧ R 462 = some (b32 (g % L.block)) ∧
      R 666 = some (u32 L.sharedBase) ∧ R 792 = some (u32 (L.sharedBase + 212992))
  | .w794, R => R 794 = some (b32 (g % L.block / 32 % 4 * 32))
  | .w797, R => R 797 = some (b32 (g % L.block * 4))
  | .w808, R => R 808 = some (b32 (g % L.block / 32 % 4 * 4))
  | .w809, R => R 809 = some (b32 (g % L.block % 4 * 4))
  | .a1533, R => R 1533 = some (u32 (L.sharedBase + 212992 + g % L.block / 32 % 4 * 4))
  | .a500, R => R 500 = some (u32 (L.sharedBase + g % L.block % 4 * 4))
  | .c940, R => ∃ x, x < 2 ^ 64 ∧ R 2446 = some (b64 x) ∧ R 940 = some (b32 (x % 2 ^ 32))
  | .c504, R => ∃ x, x < 2 ^ 64 ∧ R 2446 = some (b64 x) ∧ R 504 = some (b32 (x % 2))
  | .c941, R => ∃ x, x < 2 ^ 64 ∧ R 2446 = some (b64 x) ∧ R 941 = some (b32 (x % 2 * 8))
  | .c505, R => ∃ x, x < 2 ^ 64 ∧ R 2446 = some (b64 x) ∧
      R 505 = some (u32 (L.sharedBase + x % 2 * 8))
  | .c1709, R => ∃ x, x < 2 ^ 64 ∧ R 2446 = some (b64 x) ∧
      R 1709 = some (u32 (L.sharedBase + x % 2 * 8 + 213296))
  | .k2446, R => ∃ x, x < 2 ^ 64 ∧ R 2446 = some (b64 x)
  | .k1993, R => ∃ x, x < 2 ^ 64 ∧ R 1993 = some (b64 x)
  | .tw r, R => R r = some (twV r (g % L.block))
  | .inp, R => R 610 = some e.firstWord ∧ (bitsOf e.firstWord).isSome ∧
      R 527 = some (b32 e.stride) ∧ R 2019 = some (b64 e.rel) ∧
      R 485 = some (b32 e.biasOffset) ∧ R 490 = some (b32 e.head) ∧ R 532 = some (b32 e.splits)
  | .h497, R => R 497 = some (u32 (e.head + headInGroup (g % L.block)))
  | .c803, R => R 803 = some (u32 (fwN e + token (g % L.block)))
  | .c2206, R => R 2206 = some (b64 (v2206 e (g % L.block)))
  | .c2207, R => R 2207 = some (b64 (v2206 e (g % L.block) * 2))
  | .c2208, R => R 2208 = some (b64 (v2208 e (g % L.block)))
  | .c806, R => R 806 = some (u32 ((e.head + headInGroup (g % L.block)) * 1280))
  | .c2209, R => R 2209 = some (b64 (v2209 e (g % L.block)))
  | .c807, R => R 807 = some (u32 (1280 + 2 ^ 32 - e.biasOffset % 2 ^ 32))
  | .c2210, R => R 2210 = some (b64 (v2210 e (g % L.block)))
  | .c1957, R => R 1957 = some (b64 (bbN e (g % L.block)))
  | .u1912, R => ∃ x, R 1912 = some (u32 x)
  | .u501, R => ∃ x, R 501 = some (u32 x)
  | .u503, R => ∃ x, R 503 = some (u32 x)
  | .pre j, R => ∃ x b, R 1912 = some (u32 x) ∧ R 1957 = some (b64 b) ∧
      R (2141 + j) = some (b64 (sx x * 2 + b + 2 * j))
  | .nxt j, R => ∃ x b, R 503 = some (u32 x) ∧ R 1957 = some (b64 b) ∧
      R (2211 + j) = some (b64 (sx x * 2 + b + 2 * j))

/-- The pcs of the softmax code and its exit. -/
@[expose] def inReg (pc : Nat) : Bool :=
  (574 ≤ pc && pc < 2331) || (2560 ≤ pc && pc < 2566)

/-- The round's atom at a pc. -/
@[expose] def roundAt (pc : Nat) : List AA :=
  if pc = 1252 then [.c940]
  else if pc = 1253 then [.c504]
  else if pc = 1254 then [.c941]
  else if (1255 ≤ pc ∧ pc < 2331) ∨ (949 ≤ pc ∧ pc < 1012) then [.c505]
  else if 1012 ≤ pc ∧ pc < 1049 then [.c1709]
  else []

/-- A range of pcs, both ends included. -/
@[expose] def inR (lo hi pc : Nat) : Bool := lo ≤ pc && pc ≤ hi

/-- The bias addresses' atoms at a pc of the softmax code. -/
@[expose] def biasAt (pc : Nat) : List AA :=
  [.inp, .u1912] ++ (twR.filter fun x => inR x.2.1 x.2.2 pc).map (fun x => .tw x.1) ++
    (if inR 598 605 pc then [.h497] else []) ++ (if inR 599 602 pc then [.c803] else []) ++
    (if pc = 603 then [.c2206] else []) ++ (if pc = 604 then [.c2207] else []) ++
    (if inR 605 606 pc then [.c2208] else []) ++ (if pc = 606 then [.c806] else []) ++
    (if inR 607 608 pc then [.c2209] else []) ++ (if pc = 608 then [.c807] else []) ++
    (if inR 609 610 pc then [.c2210] else []) ++ (if 611 ≤ pc then [.c1957] else []) ++
    (if 944 ≤ pc then [.u501] else []) ++
    (if inR 1058 2330 pc || inR 949 1048 pc then [.u503] else []) ++
    (if inR 616 806 pc then ((List.range 64).filter fun j => 616 + j ≤ pc).map .pre else []) ++
    (if inR 1059 1250 pc then ((List.range 64).filter fun j => 1059 + j ≤ pc).map .nxt else [])

/-- **The atoms at a pc.** -/
@[expose] def adAt (pc : Nat) : List AA :=
  if inReg pc then
    [.base] ++ biasAt pc ++ (if 578 ≤ pc then [.w794] else []) ++
      (if 588 ≤ pc then [.w797] else []) ++
      (if 809 ≤ pc then [.w808] else []) ++ (if 810 ≤ pc then [.a1533] else []) ++
      (if 811 ≤ pc then [.w809] else []) ++ (if 812 ≤ pc then [.a500] else []) ++
      (if 947 ≤ pc then [.k2446] else []) ++
      (if (1054 ≤ pc ∧ pc < 2331) ∨ (949 ≤ pc ∧ pc < 1049) then [.k1993] else []) ++
      roundAt pc
  else []

/-- **The address words' facts** of a state: the table at its site's pc. -/
@[expose] def AdrAt (e : Softmax.Control.Entry) (L : Launch) (g : Nat) (d : Softmax.Data.D)
    (R : Nat → Option Value) : Prop :=
  ∀ a ∈ adAt (Ref.Softmax.Site.pc d.c.site), a.holds e L g R

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

end
end

/-! ## Ref.PrologueV5PreloadCode -/

section

public section

/-! # The code of the prologue's preload blocks and the preload state across sites -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Prologue
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open Proof.Prologue
open Proof.Prologue.Control (D)

noncomputable section

variable {Q : Params} {L : Launch} {g : Nat}

/-! ## Event instructions -/

theorem pl_pb_code : ∀ (b : Fin 3) (j : Fin 5),
    kernel.code[Site.pc (.pb b j)]? = some ⟨none, .barSyncN (.imm 0) (.imm 128) true⟩
  | 0, 0 => Cert.Shard0.code_bar_3 | 0, 1 => Cert.Shard0.code_bar_4
  | 0, 2 => Cert.Shard0.code_bar_5 | 0, 3 => Cert.Shard0.code_bar_6
  | 0, 4 => Cert.Shard0.code_bar_7 | 1, 0 => Cert.Shard0.code_bar_8
  | 1, 1 => Cert.Shard0.code_bar_9 | 1, 2 => Cert.Shard0.code_bar_10
  | 1, 3 => Cert.Shard0.code_bar_11 | 1, 4 => Cert.Shard0.code_bar_12
  | 2, 0 => Cert.Shard0.code_bar_13 | 2, 1 => Cert.Shard0.code_bar_14
  | 2, 2 => Cert.Shard0.code_bar_15 | 2, 3 => Cert.Shard0.code_bar_16
  | 2, 4 => Cert.Shard0.code_bar_17

/-- The arrive of block `b` (`@%p177 mbarrier.arrive.expect_tx [mbar], 65536`). -/
@[expose] def plArrIns (b : Fin 3) : Instr :=
  ⟨some (177, false), .mbarArrive (613 + 2 * b.val) 0 (.imm 65536) (.imm 1) false true .cta none⟩

theorem pl_arr_code : ∀ b : Fin 3, kernel.code[Site.pc (.arr b)]? = some (plArrIns b)
  | 0 => Cert.Shard0.code_mbarArrive_0 | 1 => Cert.Shard0.code_mbarArrive_1
  | 2 => Cert.Shard0.code_mbarArrive_2

@[expose] def plLbIns : Fin 3 → Fin 2 → Instr
  | 0, 0 => Decoded.code6[5]'(by decide)
  | 0, 1 => Decoded.code6[28]'(by decide)
  | 1, 0 => Decoded.code7[17]'(by decide)
  | 1, 1 => Decoded.code8[6]'(by decide)
  | 2, 0 => Decoded.code8[27]'(by decide)
  | 2, 1 => Decoded.code9[16]'(by decide)

theorem pl_lb_code : ∀ (b : Fin 3) (h : Fin 2), kernel.code[Site.pc (.lb b h)]? = some (plLbIns b h)
  | 0, 0 => Cert.Shard0.code_load_4 | 0, 1 => Cert.Shard0.code_load_5
  | 1, 0 => Cert.Shard0.code_load_6 | 1, 1 => Cert.Shard0.code_load_7
  | 2, 0 => Cert.Shard0.code_load_8 | 2, 1 => Cert.Shard0.code_load_9

@[expose] def plShflIns : Fin 3 → Instr
  | 0 => Decoded.code6[10]'(by decide) | 1 => Decoded.code7[20]'(by decide)
  | 2 => Decoded.code8[30]'(by decide)

theorem pl_psh_code : ∀ b : Fin 3, kernel.code[Site.pc (.psh b)]? = some (plShflIns b)
  | 0 => Cert.Shard0.code_shfl_1 | 1 => Cert.Shard0.code_shfl_2 | 2 => Cert.Shard0.code_shfl_3

@[expose] def plElIns : Fin 3 → Fin 4 → Instr
  | 0, 0 => Decoded.code6[11]'(by decide)
  | 0, 1 => Decoded.code6[21]'(by decide)
  | 0, 2 => Decoded.code6[31]'(by decide)
  | 0, 3 => Decoded.code7[4]'(by decide)
  | 1, 0 => Decoded.code7[21]'(by decide)
  | 1, 1 => Decoded.code7[31]'(by decide)
  | 1, 2 => Decoded.code8[9]'(by decide)
  | 1, 3 => Decoded.code8[14]'(by decide)
  | 2, 0 => Decoded.code8[31]'(by decide)
  | 2, 1 => Decoded.code9[9]'(by decide)
  | 2, 2 => Decoded.code9[19]'(by decide)
  | 2, 3 => Decoded.code9[24]'(by decide)

theorem pl_pel_code : ∀ (b : Fin 3) (j : Fin 4),
    kernel.code[Site.pc (.pel b j)]? = some (plElIns b j)
  | 0, 0 => Cert.Shard0.code_elect_12 | 0, 1 => Cert.Shard0.code_elect_13
  | 0, 2 => Cert.Shard0.code_elect_14 | 0, 3 => Cert.Shard0.code_elect_15
  | 1, 0 => Cert.Shard0.code_elect_16 | 1, 1 => Cert.Shard0.code_elect_17
  | 1, 2 => Cert.Shard0.code_elect_18 | 1, 3 => Cert.Shard0.code_elect_19
  | 2, 0 => Cert.Shard0.code_elect_20 | 2, 1 => Cert.Shard0.code_elect_21
  | 2, 2 => Cert.Shard0.code_elect_22 | 2, 3 => Cert.Shard0.code_elect_23

@[expose] def plCpIns : Fin 3 → Fin 4 → Instr
  | 0, 0 => Decoded.code6[19]'(by decide)
  | 0, 1 => Decoded.code6[25]'(by decide)
  | 0, 2 => Decoded.code7[2]'(by decide)
  | 0, 3 => Decoded.code7[7]'(by decide)
  | 1, 0 => Decoded.code7[29]'(by decide)
  | 1, 1 => Decoded.code8[3]'(by decide)
  | 1, 2 => Decoded.code8[12]'(by decide)
  | 1, 3 => Decoded.code8[17]'(by decide)
  | 2, 0 => Decoded.code9[7]'(by decide)
  | 2, 1 => Decoded.code9[13]'(by decide)
  | 2, 2 => Decoded.code9[22]'(by decide)
  | 2, 3 => Decoded.code9[27]'(by decide)

theorem pl_ptc_code : ∀ (b : Fin 3) (j : Fin 4),
    kernel.code[Site.pc (.ptc b j)]? = some (plCpIns b j)
  | 0, 0 => Cert.Shard0.code_bulkCopy_0 | 0, 1 => Cert.Shard0.code_bulkCopy_1
  | 0, 2 => Cert.Shard0.code_bulkCopy_2 | 0, 3 => Cert.Shard0.code_bulkCopy_3
  | 1, 0 => Cert.Shard0.code_bulkCopy_4 | 1, 1 => Cert.Shard0.code_bulkCopy_5
  | 1, 2 => Cert.Shard0.code_bulkCopy_6 | 1, 3 => Cert.Shard0.code_bulkCopy_7
  | 2, 0 => Cert.Shard0.code_bulkCopy_8 | 2, 1 => Cert.Shard0.code_bulkCopy_9
  | 2, 2 => Cert.Shard0.code_bulkCopy_10 | 2, 3 => Cert.Shard0.code_bulkCopy_11

/-! ## The preload state across sites -/

/-- The address keys. -/
@[expose] def AKey.all : List AKey :=
  [.bt, .off 0, .off 1, .off 2, .blk 0 0, .blk 0 1, .blk 1 0, .blk 1 1, .blk 2 0, .blk 2 1, .cb 0,
    .cb 1, .cb 2, .bc 0, .bc 1, .bc 2]

theorem AKey.mem_all (k : AKey) : k ∈ AKey.all := by
  cases k with
  | bt => simp [AKey.all]
  | off b => fin_cases b <;> simp [AKey.all]
  | blk b h => fin_cases b <;> fin_cases h <;> simp [AKey.all]
  | cb b => fin_cases b <;> simp [AKey.all]
  | bc b => fin_cases b <;> simp [AKey.all]

theorem AKey.code_inj {k k' : AKey} (h : k.code = k'.code) : k = k' := by
  cases k <;> cases k' <;> simp only [AKey.code, AKey.off.injEq, AKey.blk.injEq,
    AKey.cb.injEq, AKey.bc.injEq, reduceCtorEq] at h ⊢ <;> omega

/-- Whether the key `k` is among `new`. -/
@[expose] def AKey.isIn (k : AKey) (new : List AKey) : Bool := new.any fun k' => k'.code == k.code

theorem AKey.mem_of_isIn {k : AKey} {new : List AKey} (h : k.isIn new = true) : k ∈ new := by
  obtain ⟨k', hk', he⟩ := List.any_eq_true.mp h
  rw [← AKey.code_inj (beq_iff_eq.mp he)]
  exact hk'

/-- The register of an address key, as a number. -/
@[expose] def AKey.regN : AKey → Nat
  | .bt => 1955
  | .off b => [1912, 712, 734].getD b.val 0
  | .blk b h => 2071 + 2 * b.val + h.val
  | .cb b => [682, 718, 740].getD b.val 0
  | .bc b => [693, 714, 736].getD b.val 0

theorem AKey.reg_eq (k : AKey) : k.reg = k.regN := by
  cases k with
  | bt => exact rBtRow
  | off b => exact rOff b
  | blk b h => exact rBlk b h
  | cb b => exact rCb b
  | bc b => exact rBc b

/-- The registers of the address keys a site of pc `p` names, but for the new keys `new`. -/
@[expose] def keepRegs (p : Nat) (new : List AKey) : List Nat :=
  (AKey.all.filter fun k => k.live p && !k.isIn new).map AKey.regN

/-- A step from pc `p` to pc `p'` that writes the keys `new` and keeps the others. -/
@[expose] def stepOk (p p' : Nat) (new : List AKey) : Bool :=
  AKey.all.all fun k => !k.live p' || k.isIn new || k.live p

theorem stepOk_refl (p : Nat) : stepOk p p [] = true := by
  simp [stepOk, AKey.isIn]

/-- The address keys are not named before pc 188. -/
theorem preAddr_early {d : D} {t : TState} (h : Site.pc d.site ≤ 187) : PreAddr Q L g d t := by
  intro k hk
  exfalso
  cases k with
  | bt => simp [AKey.live] at hk; omega
  | off b => fin_cases b <;> simp [AKey.live, offPc] at hk <;> omega
  | blk b h => fin_cases b <;> fin_cases h <;> simp [AKey.live, blkPc] at hk <;> omega
  | cb b => fin_cases b <;> simp [AKey.live, cbLive, cbPc] at hk <;> omega
  | bc b => fin_cases b <;> simp [AKey.live, pshPc] at hk <;> omega

/-- Whether the key's value depends on the broadcast word. -/
@[expose] def AKey.dep : AKey → Bool
  | .cb _ | .bc _ => true
  | _ => false

/-- No key whose value depends on the broadcast word is named at pc `p` but for the new keys. -/
@[expose] def bcFree (p : Nat) (new : List AKey) : Bool :=
  AKey.all.all fun k => !k.dep || !k.live p || k.isIn new

/-- **The address registers across a step**: the keys the step writes have their values, the
others the later site names the earlier one names, with their registers unchanged. -/
theorem preAddr_step {d d' : D} {t t' : TState} (h : PreAddr Q L g d t) (new : List AKey)
    (hm : stepOk (Site.pc d.site) (Site.pc d'.site) new = true)
    (hb : d'.broadcast = d.broadcast ∨ bcFree (Site.pc d'.site) new = true)
    (hk : ∀ r ∈ keepRegs (Site.pc d'.site) new, t'.regs r = t.regs r)
    (hn : ∀ k ∈ new, t'.regs k.regN = some (k.val Q L g d')) : PreAddr Q L g d' t' := by
  intro k hl
  by_cases hc : k.isIn new = true
  · rw [AKey.reg_eq]; exact hn k (AKey.mem_of_isIn hc)
  · have hc' : k.isIn new = false := by simpa using hc
    have hlive : k.live (Site.pc d.site) = true := by
      have := List.all_eq_true.mp hm k (AKey.mem_all k)
      simpa [hl, hc'] using this
    have hr : k.regN ∈ keepRegs (Site.pc d'.site) new :=
      List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨AKey.mem_all k, by simp [hl, hc']⟩, rfl⟩
    have hk' := hk _ hr
    rw [← AKey.reg_eq] at hk'
    rw [hk', h k hlive]
    have hdep : k.dep = true → d'.broadcast = d.broadcast := fun hd => by
      rcases hb with hb | hb
      · exact hb
      · have := List.all_eq_true.mp hb k (AKey.mem_all k)
        simp [hd, hl, hc'] at this
    cases k with
    | cb b => simp only [AKey.val, copyBaseN, hdep rfl]
    | bc b => simp only [AKey.val, hdep rfl]
    | _ => rfl

/-- The registers of `Pre5`. -/
@[expose] def preRegs : List Nat :=
  [478, 479, 480, 610, 481, 482, 483, 484, 485, 636, 486, 487, 488, 490, 40, 81, 82, 83, 84,
    666, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624, 492, 493, 1912, 177, 489,
    1951, 1952, 1953, 1954, 59, 1955, 712, 734, 2071, 2072, 2073, 2074, 2075, 2076, 682, 718, 740,
    693, 714, 736]

theorem keepRegs_sub (p : Nat) (r : Nat) (hr : r ∈ keepRegs p []) : r ∈ preRegs := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hr
  cases k with
  | bt => decide +kernel
  | off b => fin_cases b <;> decide +kernel
  | blk b h => fin_cases b <;> fin_cases h <;> decide +kernel
  | cb b => fin_cases b <;> decide +kernel
  | bc b => fin_cases b <;> decide +kernel

/-- The preload state carries over when its registers are unchanged. -/
theorem pre5_keep {s s' : Site} {a b c : Value} {e e' : Bool} {f f' : Value} {t t' : TState}
    (h : Pre5 Q L g ⟨s, a, b, c, e, f⟩ t) (hl : lowSet s' = true → lowSet s = true)
    (hm : stepOk (Site.pc s) (Site.pc s') [] = true) (hb : f' = f ∨ bcFree (Site.pc s') [] = true)
    (hk : ∀ r ∈ preRegs, t'.regs r = t.regs r) : Pre5 Q L g ⟨s', a, b, c, e', f'⟩ t' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have k : ∀ l : List Nat, (∀ r ∈ l, r ∈ preRegs) → ∀ r ∈ l, t'.regs r = t.regs r :=
    fun l hl r hr => hk r (hl r hr)
  exact ⟨coords_keep h1 (k _ (by decide)), request_keep h2 (k _ (by decide)),
    mbars_keep h3 (k _ (by decide)), preload_keep h4 (k _ (by decide)),
    fun hs => low64_keep (h5 (hl hs)) (k _ (by decide)),
    preAddr_step (d' := ⟨s', a, b, c, e', f'⟩) h6 [] hm hb
      (fun r hr => hk r (keepRegs_sub _ r hr)) (by simp)⟩

/-- The preload state with new address registers, when its other registers are unchanged. -/
theorem pre5_upd {s s' : Site} {a b c : Value} {e e' : Bool} {f f' : Value} {t t' : TState}
    (h : Pre5 Q L g ⟨s, a, b, c, e, f⟩ t) (hl : lowSet s' = true → lowSet s = true)
    (new : List AKey) (hm : stepOk (Site.pc s) (Site.pc s') new = true)
    (hb : f' = f ∨ bcFree (Site.pc s') new = true)
    (hk : ∀ r ∈ preRegs.take 42 ++ keepRegs (Site.pc s') new, t'.regs r = t.regs r)
    (hn : ∀ k ∈ new, t'.regs k.regN = some (k.val Q L g ⟨s', a, b, c, e', f'⟩)) :
    Pre5 Q L g ⟨s', a, b, c, e', f'⟩ t' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have k : ∀ l : List Nat, (∀ r ∈ l, r ∈ preRegs.take 42) → ∀ r ∈ l,
      t'.regs r = t.regs r :=
    fun l hl r hr => hk r (List.mem_append_left _ (hl r hr))
  exact ⟨coords_keep h1 (k _ (by decide)), request_keep h2 (k _ (by decide)),
    mbars_keep h3 (k _ (by decide)), preload_keep h4 (k _ (by decide)),
    fun hs => low64_keep (h5 (hl hs)) (k _ (by decide)),
    preAddr_step (d' := ⟨s', a, b, c, e', f'⟩) h6 new hm hb
      (fun r hr => hk r (List.mem_append_right _ hr)) hn⟩

/-- The preload state gains `tid % 128 < 64` and new address registers when its other registers
are unchanged. -/
theorem pre5_low {s s' : Site} {a b c : Value} {e e' : Bool} {f f' : Value} {t t' : TState}
    (h : Pre5 Q L g ⟨s, a, b, c, e, f⟩ t) (hlow : Low64 L g t')
    (new : List AKey) (hm : stepOk (Site.pc s) (Site.pc s') new = true)
    (hb : f' = f ∨ bcFree (Site.pc s') new = true)
    (hk : ∀ r ∈ preRegs.take 41 ++ keepRegs (Site.pc s') new, t'.regs r = t.regs r)
    (hn : ∀ k ∈ new, t'.regs k.regN = some (k.val Q L g ⟨s', a, b, c, e', f'⟩)) :
    Pre5 Q L g ⟨s', a, b, c, e', f'⟩ t' := by
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := h
  have k : ∀ l : List Nat, (∀ r ∈ l, r ∈ preRegs.take 41) → ∀ r ∈ l,
      t'.regs r = t.regs r := fun l hl r hr => hk r (List.mem_append_left _ (hl r hr))
  exact ⟨coords_keep h1 (k _ (by decide)), request_keep h2 (k _ (by decide)),
    mbars_keep h3 (k _ (by decide)), preload_keep h4 (k _ (by decide)), fun _ => hlow,
    preAddr_step (d' := ⟨s', a, b, c, e', f'⟩) h6 new hm hb
      (fun r hr => hk r (List.mem_append_right _ hr)) hn⟩

/-- A live address key of a preload state. -/
theorem pre5_key {s : Site} {a b c : Value} {e : Bool} {f : Value} {t : TState}
    (h : Pre5 Q L g ⟨s, a, b, c, e, f⟩ t) (k : AKey) (hl : k.live (Site.pc s) = true) :
    t.regs k.regN = some (k.val Q L g ⟨s, a, b, c, e, f⟩) := by
  rw [← AKey.reg_eq]; exact h.2.2.2.2.2 k hl

theorem pre5_regs {s : Site} {a b c : Value} {e : Bool} {f : Value} {t : TState}
    (h : Pre5 Q L g ⟨s, a, b, c, e, f⟩ t) :
    Preload Q L g ⟨s, a, b, c, e, f⟩ t := h.2.2.2.1

/-- The preload count is a 32-bit word. -/
theorem preN_lt (Q : Params) (L : Launch) (g : Nat) (d : D) : preN Q L g d < 2 ^ 32 := by
  simp only [preN, preload, min32]
  split <;> exact (by simp only [r32, truncBits, BitVec.toNat_ofNat]; omega)

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.Prologue

end

end

/-! ## Ref.PrologueV5Preload -/

section

public section

/-! # The prologue's V5 steps: the preload gate and the preload blocks

After the barrier of pc 180 (`Site.bar2`) the data threads compute the number of blocks to preload
(pcs 181 to 188) and skip to pc 316 when there is none. Each preloaded block `b` runs five
`bar.sync 0, 128` (`Site.pb b j`), a guarded `kv_ready` arrive (`Site.arr b`), two block-table
loads (`Site.lb b h`), a broadcast of the warp index (`Site.psh b`) and four elections
(`Site.pel b j`), each followed by a guarded tensor copy (`Site.ptc b j`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Prologue
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open Proof.Prologue
open Proof.Prologue.Control (D)

noncomputable section
set_option maxRecDepth 65536

variable {Q : Params} {L : Launch} {g : Nat} {w : Value} {m : Mem0}

/-! ## Simple walks between preload sites -/

/-- A walk of local instructions between two preload sites whose registers it does not touch. -/
private def PWalk (Q : Params) (L : Launch) (g : Nat) (w : Value) (path : List (Nat × Instr))
    (pc : Nat) (s s' : Site) : Prop :=
  ∀ {R0 regs : Nat → Option Value} {cf : Option Bool} {x y z : Value} {e : Bool} {f : Value},
    Entry Q L g w R0 → (∀ r, r ∉ prologueWrites → regs r = R0 r) →
    Pre5 Q L g ⟨s, x, y, z, e, f⟩ ⟨pc, regs, cf, 0, [], none⟩ →
    Walk L g path ⟨pc, toRegsOver [] regs, cf, 0, [], none⟩
      (fun t' => AtD Q L g w ⟨s', x, y, z, e, f⟩ t')

/-- Read a register through an overlay and match the evaluation lemma's operand. -/
local macro "prd" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (pread [$ts,*] <;> try exact rfl))

set_option hygiene false in
/-- A 32-bit or 64-bit word equation of the preload's addresses, by the numbers. -/
local macro "p32" : tactic => `(tactic| (
  try simp only [u32, b32, b64, Option.some.injEq, Value.bits.injEq, true_and]
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, blkOff, copyBaseN, copyOff, ctaX, Nat.reducePow,
    Int.reduceMod, Int.reduceToNat, Nat.reduceMod, Nat.reduceLeDiff, ↓reduceIte,
    Nat.cast_ofNat, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceDiv]
  omega))

set_option hygiene false in
/-- The value of a new address key through an overlay. -/
local macro "pnew" : tactic => `(tactic| (
  intro k hk
  obtain rfl := List.mem_singleton.mp hk
  simp only [AKey.regN, AKey.val, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    List.getD_cons_succ, List.getD_cons_zero, Nat.reduceMul, Nat.reduceAdd]
  pread []
  rfl))

set_option hygiene false in
/-- The value of a new 32-bit address key through an overlay, by the numbers. -/
local macro "pnew32" : tactic => `(tactic| (
  intro k hk
  obtain rfl := List.mem_singleton.mp hk
  simp only [AKey.regN, AKey.val, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    List.getD_cons_succ, List.getD_cons_zero, Nat.reduceMul, Nat.reduceAdd]
  pread []
  p32))

set_option hygiene false in
local macro "pw_close" p:ident : tactic => `(tactic| (
  intro R0 regs cf x y z e f hR hF hp5
  dsimp only [$p:ident]
  pwalk []
  apply walk_nil
  exact ⟨R0, rfl, rfl, rfl, rfl, hR, by pframe hF,
    pre5_keep hp5 (by decide) (by decide +kernel) (.inl rfl) (by pkeep)⟩))

set_option hygiene false in
/-- The walk from the arrive of block `b` to its first block-table load: the table address. -/
local macro "pw_blk0" p:ident b:num : tactic => `(tactic| (
  intro R0 regs cf x y z e f hR hF hp5
  have hbt := pre5_key hp5 .bt (by decide)
  have hoff := pre5_key hp5 (.off $b) (by decide)
  simp only [AKey.regN, AKey.val, List.getD_cons_succ, List.getD_cons_zero, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two] at hbt hoff
  dsimp only [$p:ident]
  pex_step (ex_shrs (by prd [hoff, u32, b32]))
  pex_step (ex_madws (by prd []) (by prd [hbt, b64]) (by decide))
  pwalk []
  apply walk_nil
  refine ⟨R0, rfl, rfl, rfl, rfl, hR, by pframe hF,
    pre5_upd hp5 (by decide) [.blk $b 0] (by decide +kernel) (.inl rfl) (by pkeep) ?_⟩
  pnew))

set_option hygiene false in
/-- The walk from copy 1 of block `b` to its second block-table load: the table address. -/
local macro "pw_blk1" p:ident b:num : tactic => `(tactic| (
  intro R0 regs cf x y z e f hR hF hp5
  have hblk := pre5_key hp5 (.blk $b 0) (by decide)
  simp only [AKey.regN, AKey.val, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.reduceMul, Nat.reduceAdd] at hblk
  dsimp only [$p:ident]
  pex_step (ex_add64i (k := 4) (by prd [hblk, b64]))
  pwalk []
  apply walk_nil
  refine ⟨R0, rfl, rfl, rfl, rfl, hR, by pframe hF,
    pre5_upd hp5 (by decide) [.blk $b 1] (by decide +kernel) (.inl rfl) (by pkeep) ?_⟩
  pnew))

set_option linter.unusedSimpArgs false

private theorem pw22 : PWalk Q L g w Cert.Paths0.path_entry_22 194 (.arr 0) (.lb 0 0) := by
  pw_blk0 Cert.Paths0.path_entry_22 0
private theorem pw32 : PWalk Q L g w Cert.Paths0.path_entry_32 238 (.arr 1) (.lb 1 0) := by
  pw_blk0 Cert.Paths0.path_entry_32 1
private theorem pw42 : PWalk Q L g w Cert.Paths0.path_entry_42 280 (.arr 2) (.lb 2 0) := by
  pw_blk0 Cert.Paths0.path_entry_42 2
private theorem pw23 : PWalk Q L g w Cert.Paths0.path_entry_23 198 (.lb 0 0) (.pb 0 1) := by
  pw_close Cert.Paths0.path_entry_23
private theorem pw33 : PWalk Q L g w Cert.Paths0.path_entry_33 242 (.lb 1 0) (.pb 1 1) := by
  pw_close Cert.Paths0.path_entry_33
private theorem pw43 : PWalk Q L g w Cert.Paths0.path_entry_43 284 (.lb 2 0) (.pb 2 1) := by
  pw_close Cert.Paths0.path_entry_43
private theorem pw27 : PWalk Q L g w Cert.Paths0.path_entry_27 221 (.lb 0 1) (.pb 0 3) := by
  pw_close Cert.Paths0.path_entry_27
private theorem pw37 : PWalk Q L g w Cert.Paths0.path_entry_37 263 (.lb 1 1) (.pb 1 3) := by
  pw_close Cert.Paths0.path_entry_37
private theorem pw47 : PWalk Q L g w Cert.Paths0.path_entry_47 305 (.lb 2 1) (.pb 2 3) := by
  pw_close Cert.Paths0.path_entry_47
private theorem pw26 : PWalk Q L g w Cert.Paths0.path_entry_26 218 (.ptc 0 1) (.lb 0 1) := by
  pw_blk1 Cert.Paths0.path_entry_26 0
private theorem pw36 : PWalk Q L g w Cert.Paths0.path_entry_36 260 (.ptc 1 1) (.lb 1 1) := by
  pw_blk1 Cert.Paths0.path_entry_36 1
private theorem pw46 : PWalk Q L g w Cert.Paths0.path_entry_46 302 (.ptc 2 1) (.lb 2 1) := by
  pw_blk1 Cert.Paths0.path_entry_46 2

/-- The walk from the arrive of block `k` to its first block-table load. -/
private def arrPath : Fin 3 → List (Nat × Instr)
  | 0 => Cert.Paths0.path_entry_22 | 1 => Cert.Paths0.path_entry_32
  | 2 => Cert.Paths0.path_entry_42

private theorem arrPath_ok : ∀ k : Fin 3, checkCodeTable kernel (arrPath k)
  | 0 => Cert.Paths0.path_entry_22_ok | 1 => Cert.Paths0.path_entry_32_ok
  | 2 => Cert.Paths0.path_entry_42_ok

private theorem arrPath_walk : ∀ k : Fin 3,
    PWalk Q L g w (arrPath k) (Site.pc (.arr k) + 1) (.arr k) (.lb k 0)
  | 0 => pw22 | 1 => pw32 | 2 => pw42

/-- The walk after block-table load `h` of block `k`. -/
private def lbPath : Fin 3 → Fin 2 → List (Nat × Instr)
  | 0, 0 => Cert.Paths0.path_entry_23 | 1, 0 => Cert.Paths0.path_entry_33
  | 2, 0 => Cert.Paths0.path_entry_43 | 0, 1 => Cert.Paths0.path_entry_27
  | 1, 1 => Cert.Paths0.path_entry_37 | 2, 1 => Cert.Paths0.path_entry_47

private theorem lbPath_ok : ∀ (k : Fin 3) (h : Fin 2), checkCodeTable kernel (lbPath k h)
  | 0, 0 => Cert.Paths0.path_entry_23_ok | 1, 0 => Cert.Paths0.path_entry_33_ok
  | 2, 0 => Cert.Paths0.path_entry_43_ok | 0, 1 => Cert.Paths0.path_entry_27_ok
  | 1, 1 => Cert.Paths0.path_entry_37_ok | 2, 1 => Cert.Paths0.path_entry_47_ok

/-- The site after block-table load `h`. -/
private def afterLb (k : Fin 3) (h : Fin 2) : Site := if h.val = 0 then .pb k 1 else .pb k 3

private theorem lbPath_walk : ∀ (k : Fin 3) (h : Fin 2),
    PWalk Q L g w (lbPath k h) (Site.pc (.lb k h) + 1) (.lb k h) (afterLb k h)
  | 0, 0 => pw23 | 1, 0 => pw33 | 2, 0 => pw43
  | 0, 1 => pw27 | 1, 1 => pw37 | 2, 1 => pw47

/-! ## The barriers -/

private theorem pb_fires {k : Fin 3} {j : Fin 5} {t u : TState} {e : Event}
    (hf : Fires (Site.pc (.pb k j)) (eventTmpl Assumptions.all L g t
      (.barSyncN (.imm 0) (.imm 128) true)) e (some u)) : u = PTX.next t := by
  have hc := pl_pb_code k j
  rw [show (Op.barSyncN (.imm 0) (.imm 128) true) =
    (⟨none, .barSyncN (.imm 0) (.imm 128) true⟩ : Instr).op from rfl,
    tmpl_bar_sync_n hc hc (readBits_imm (n := 0) (by decide)) (by decide)
      (readBits_imm (n := 128) (by decide)) (by decide)] at hf
  exact Option.some.inj hf.2

/-- **Barrier `j` of block `k`**: the arrive (or the first block-table load), the broadcast, or
the next election. -/
theorem step_pb (_hp : Pre Q L m) (k : Fin 3) (j : Fin 5) (a b c : Value) (e : Bool)
    (f : Value) : StepAtR Q L g w ⟨.pb k j, a, b, c, e, f⟩ := by
  refine stepAt_reach (pl_pb_code k j) rfl (fun _ => .inl rfl) ?_
  intro t ev u ha hi hf
  obtain rfl := pb_fires hf
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hr⟩ := ha
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain rfl : pc = Site.pc (.pb k j) := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  have hp5 : Pre5 Q L g ⟨.pb k j, a, b, c, e, f⟩ ⟨Site.pc (.pb k j), regs, cf, 0, [], none⟩ := hr
  have h130 : 130 ≤ Site.pc (.pb k j) := by fin_cases k <;> fin_cases j <;> decide
  have hone : ∀ s : Site, (lowSet s = true → lowSet (.pb k j) = true) →
      Site.pc s = Site.pc (.pb k j) + 1 → Site.sub s = 0 →
      (∀ t, Pre5 Q L g ⟨s, a, b, c, e, f⟩ t → Regs Q L g w ⟨s, a, b, c, e, f⟩ t) →
      Inv (g % L.block) ⟨s, a, b, c, e, f⟩ →
      Reach L g (PTX.next ⟨Site.pc (.pb k j), regs, cf, 0, [], none⟩)
        (fun t' => AtD Q L g w ⟨s, a, b, c, e, f⟩ t' ∧ inv L g ⟨s, a, b, c, e, f⟩) :=
    fun s hl hs hs0 hreg hinv => reach_here ⟨⟨R0, hs.symm, hs0.symm, rfl, rfl, hR, hF,
      hreg _ (pre5_keep hp5 hl (by rw [hs]; fin_cases k <;> fin_cases j <;> decide +kernel)
        (.inl rfl) (fun _ _ => rfl))⟩, hinv, payload_keep hi.2 h130 rfl rfl⟩
  fin_cases j
  · by_cases h0 : g % L.block % 128 = 0
    · refine .inr (.inl ⟨⟨.arr k, a, b, c, e, f⟩, by simp [next, h0],
        hone _ ?_ ?_ rfl (fun _ h => h) h0⟩)
      · fin_cases k <;> decide
      · fin_cases k <;> rfl
    · refine .inr (.inl ⟨⟨.lb k 0, a, b, c, e, f⟩, by simp [next, h0], ?_⟩)
      have h177 : regs 177 = some (.pred false) := by
        have := (preload_iff.mp (pre5_regs hp5)).2.2.2
        simpa [h0] using this
      refine reach_mono (fun t' h' => ⟨h', trivial, payload_keep hi.2 h130 rfl rfl⟩)
        (walk_reach (path := (Site.pc (.arr k), plArrIns k) :: arrPath k)
          (Step.checkCodeTable_cons (pl_arr_code k) (arrPath_ok k)) ?_)
      refine walk_skip (by fin_cases k <;> rfl) rfl h177 rfl ?_
      simp only [PTX.skip, PTX.next]
      rw [regs_over' regs]
      fin_cases k <;> exact arrPath_walk _ hR hF (pre5_keep hp5 (by decide) (by decide +kernel)
        (.inl rfl) (fun _ _ => rfl))
  · exact .inr (.inl ⟨_, rfl, hone (.psh k) (by fin_cases k <;> decide)
      (by fin_cases k <;> rfl) rfl (fun _ h => h) trivial⟩)
  · exact .inr (.inl ⟨_, rfl, hone (.pel k 1) (by fin_cases k <;> decide)
      (by fin_cases k <;> rfl) rfl (fun _ h => h) trivial⟩)
  · exact .inr (.inl ⟨_, rfl, hone (.pel k 2) (by fin_cases k <;> decide)
      (by fin_cases k <;> rfl) rfl (fun _ h => h) trivial⟩)
  · exact .inr (.inl ⟨_, rfl, hone (.pel k 3) (by fin_cases k <;> decide)
      (by fin_cases k <;> rfl) rfl (fun _ h => h) trivial⟩)

/-! ## The arrive, the block-table loads and the broadcast -/

/-- **The `kv_ready` arrive of block `k`** (thread 0 of the data warps): the first block-table
load follows. -/
theorem step_arr (_hp : Pre Q L m) (k : Fin 3) (a b c : Value) (e : Bool) (f : Value) :
    StepAtR Q L g w ⟨.arr k, a, b, c, e, f⟩ := by
  refine stepAt_reach (pl_arr_code k) rfl (fun hi => .inr ⟨rfl, ?_, ?_⟩) ?_
  · show some (177, false) = some (guardAt (Site.pc (.arr k)), false)
    rw [guard_arr, rArrG]
  · simp only [guardVal, decide_eq_true_eq]
    exact hi.1
  intro t ev u ha hi hf
  have hf' : Fires (Site.pc (.arr k)) (eventTmpl Assumptions.all L g t
      (.mbarArrive (613 + 2 * k.val) 0 (.imm 65536) (.imm 1) false true .cta none)) ev
      (some u) := hf
  obtain rfl := arrive_fires hf'
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hr⟩ := ha
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain rfl : pc = Site.pc (.arr k) := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  have h130 : 130 ≤ Site.pc (.arr k) := by fin_cases k <;> decide
  refine .inr (.inl ⟨⟨.lb k 0, a, b, c, e, f⟩, rfl, ?_⟩)
  refine reach_mono (fun t' h' => ⟨h', trivial, payload_keep hi.2 h130 rfl rfl⟩)
    (walk_reach (arrPath_ok k) ?_)
  simp only [PTX.next]
  rw [regs_over' regs]
  exact arrPath_walk k hR hF hr

/-- The destination of block-table load `h` of block `k`. -/
private def lbDst : Fin 3 → Fin 2 → Nat
  | 0, 0 => 681 | 0, 1 => 687 | 1, 0 => 701 | 1, 1 => 707 | 2, 0 => 723 | 2, 1 => 729

private theorem lb_shape (k : Fin 3) (h : Fin 2) :
    ∃ a base, plLbIns k h = ⟨none, .mem a⟩ ∧ a.rule = some .threadAccess ∧
      a.locSpace? = some .global ∧ a.addr.base = .reg base 64 ∧ a.kind = .load ∧
      a.sem = .weak ∧ a.nc = false ∧ a.regs = [lbDst k h] ∧ (Op.mem a).isLocal = false := by
  fin_cases k <;> fin_cases h <;> exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem lbDst_np (k : Fin 3) (h : Fin 2) : lbDst k h ∉ preRegs := by
  fin_cases k <;> fin_cases h <;> decide

private theorem lbDst_w (k : Fin 3) (h : Fin 2) : lbDst k h ∈ prologueWrites := by
  rw [writes_eq]; fin_cases k <;> fin_cases h <;> decide

/-- **Block-table load `h` of block `k`**: a barrier follows. -/
theorem step_lb (_hp : Pre Q L m) (k : Fin 3) (h : Fin 2) (a b c : Value) (e : Bool)
    (f : Value) : StepAtR Q L g w ⟨.lb k h, a, b, c, e, f⟩ := by
  obtain ⟨mm, base, hins, hr, hl, hb, hk, hs, hnc, hregs, hloc⟩ := lb_shape k h
  refine stepAt_reach (ins := ⟨none, .mem mm⟩) (hins ▸ pl_lb_code k h) hloc
    (fun _ => .inl rfl) ?_
  intro t ev u ha hi hf
  obtain ⟨acc, bs, rfl, rfl⟩ := load_fires hr hl hb hk hs hnc hf
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hr5⟩ := ha
  obtain ⟨pc, regs, cf, sub, acc', fault⟩ := t
  obtain rfl : pc = Site.pc (.lb k h) := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc' = [] := hacc
  obtain rfl : fault = none := hfl
  have h130 : 130 ≤ Site.pc (.lb k h) := by fin_cases k <;> fin_cases h <;> decide
  have hn : next Q L g ⟨.lb k h, a, b, c, e, f⟩ ⟨Site.pc (.lb k h), .rd acc bs⟩ =
      some (some ⟨afterLb k h, a, b, c, e, f⟩) := by fin_cases h <;> rfl
  rw [hregs]
  cases hv : rebuild 3 bs with
  | error f' => exact post_fault hn (afterLoad_fault hv)
  | ok v =>
    rw [afterLoad_over hv]
    refine post_walk hn (lbPath_ok k h) ?_
    rw [regs_over' (toRegsOver _ regs)]
    refine fun ht => reach_mono (fun t' h' => ⟨h', ?_, payload_keep hi.2 h130 rfl rfl⟩)
      (lbPath_walk k h (regs := toRegsOver [(lbDst k h, v)] regs) hR
        (frame_over hF (by simp [lbDst_w]))
        (pre5_keep hr5 (by fin_cases k <;> fin_cases h <;> decide)
          (by fin_cases k <;> fin_cases h <;> decide +kernel) (.inl rfl) fun r hr =>
          toRegsOver_of_fresh (by
            rw [freshFrom_iff]
            simp only [List.map_cons, List.map_nil, List.mem_singleton]
            rintro rfl
            exact lbDst_np k h hr)) ht)
    fin_cases h <;> trivial

private theorem psh_shape : ∀ k : Fin 3, plShflIns k = ⟨none, .warp ⟨.shfl .idx,
    some (.int .b 32), some (AKey.regN (.bc k)) :: ((none : Option Nat).map some).toList,
    [.reg 464, .imm 0, .imm 31], some (.imm (-1))⟩⟩ ∧ AKey.regN (.bc k) ∈ prologueWrites ∧
    AKey.regN (.bc k) ∉ preRegs.take 42 ++ keepRegs (Site.pc (.pel k 0)) [.bc k]
  | 0 => ⟨rfl, by rw [writes_eq]; decide, by decide +kernel⟩
  | 1 => ⟨rfl, by rw [writes_eq]; decide, by decide +kernel⟩
  | 2 => ⟨rfl, by rw [writes_eq]; decide, by decide +kernel⟩

/-- **The broadcast of block `k`**: the first election follows. -/
theorem step_psh (hp : Pre Q L m) (k : Fin 3) (a b c : Value) (e : Bool) (f : Value) :
    StepAtR Q L g w ⟨.psh k, a, b, c, e, f⟩ := by
  obtain ⟨hins, hdw, hdp⟩ := psh_shape k
  set dd := AKey.regN (.bc k) with hdd
  have hc : kernel.code[Site.pc (.psh k)]? = some ⟨none, .warp ⟨.shfl .idx,
      some (.int .b 32), some dd :: ((none : Option Nat).map some).toList,
      [.reg 464, .imm 0, .imm 31], some (.imm (-1))⟩⟩ := hins ▸ pl_psh_code k
  refine stepAt_reach hc rfl (fun _ => .inl rfl) ?_
  intro t ev u ha hi hf
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hr5⟩ := ha
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain rfl : pc = Site.pc (.psh k) := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  replace hF : ∀ r, r ∉ prologueWrites → regs r = R0 r := hF
  obtain ⟨-, -, -, h464, -⟩ := entry_regs (regs := regs) hR hF
  have hm : readBits L g ⟨Site.pc (.psh k), regs, cf, 0, [], none⟩ 32 (.imm (-1)) =
      .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
    simp only [readBits, pure, Except.pure, Except.ok.injEq]
    decide
  have ha : readValue L g ⟨Site.pc (.psh k), regs, cf, 0, [], none⟩ 32 (.reg 464) =
      .ok (b32 (g % L.block / 32)) := by
    simp [readValue, readReg, h464, pure, Except.pure]
  obtain ⟨recv, ok, rfl, hu⟩ := site_shfl_idx (p := none) hc hc hm (by decide)
    (by rw [hp.block]) ha rfl (readBits_imm (n := 0) (by decide))
    (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  have h130 : 130 ≤ Site.pc (.psh k) := by fin_cases k <;> decide
  refine .inr (.inl ⟨⟨.pel k 0, a, b, c, e, recv⟩, rfl, reach_here ⟨⟨R0, ?_, rfl, rfl, rfl, hR,
    ?_, ?_⟩, trivial, payload_keep hi.2 h130 rfl rfl⟩⟩)
  · show Site.pc (.psh k) + 1 = _
    fin_cases k <;> rfl
  · intro r hrw
    show Function.update regs dd (some recv) r = R0 r
    rw [Function.update_of_ne (by rintro rfl; exact hrw hdw)]
    exact hF r hrw
  · show Pre5 Q L g ⟨.pel k 0, a, b, c, e, recv⟩ ⟨_, Function.update regs dd (some recv), _, _,
      _, _⟩
    have hk : ∀ r ∈ preRegs.take 42 ++ keepRegs (Site.pc (.pel k 0)) [.bc k],
        Function.update regs dd (some recv) r = regs r := fun r hr =>
      Function.update_of_ne (by rintro rfl; exact hdp hr) _ _
    refine pre5_upd hr5 (by fin_cases k <;> decide) [.bc k] (by fin_cases k <;> decide +kernel)
      (.inr (by fin_cases k <;> decide +kernel)) hk ?_
    intro k' hk'
    obtain rfl := List.mem_singleton.mp hk'
    show Function.update regs dd (some recv) dd = some recv
    simp

/-! ## Determined comparisons and minima -/

section Gate
variable {L : Launch} {g : Nat}

private theorem exec_min_rr {t : TState} {d a b w1 w2 : Nat} {x y : BitVec 64}
    (ha : t.regs a = some (.bits w1 x)) (hb : t.regs b = some (.bits w2 y)) :
    execLocal L g t (.int ⟨.min false, .int .s 32, false, [some d], [.reg a, .reg b]⟩) =
      .ok (PTX.next (setReg t d (.bits 32 (if PTX.compare .lt .s 32 (truncBits 32 x)
        (truncBits 32 y) then truncBits 32 x else truncBits 32 y)))) := by
  have hrule : (Op.int ⟨.min false, .int .s 32, false, [some d], [.reg a, .reg b]⟩).rule =
      some .threadInt := rfl
  have hne : (IntOp.min false == IntOp.max false) = false := by simp
  simp only [execLocal, hrule, execInt, readBits, readReg, ha, hb, bind, Except.bind, pure,
    Except.pure, DType.width, hne, Bool.false_eq_true, ↓reduceIte, DType.kind?, beq_self_eq_true]

private theorem exec_min_rr_eq {t : TState} {d a b w1 w2 : Nat} {x y v : BitVec 64}
    (ha : t.regs a = some (.bits w1 x)) (hb : t.regs b = some (.bits w2 y))
    (hv : (if PTX.compare .lt .s 32 (truncBits 32 x) (truncBits 32 y) then truncBits 32 x
      else truncBits 32 y) = v) :
    execLocal L g t (.int ⟨.min false, .int .s 32, false, [some d], [.reg a, .reg b]⟩) =
      .ok (PTX.next (setReg t d (.bits 32 v))) := by
  rw [exec_min_rr ha hb, hv]

private theorem exec_min_ri {t : TState} {d a w1 : Nat} {x : BitVec 64} {k : Int}
    (ha : t.regs a = some (.bits w1 x)) :
    execLocal L g t (.int ⟨.min false, .int .u 32, false, [some d], [.reg a, .imm k]⟩) =
      .ok (PTX.next (setReg t d (.bits 32 (if PTX.compare .lt .u 32 (truncBits 32 x) (i32 k)
        then truncBits 32 x else i32 k)))) := by
  have hrule : (Op.int ⟨.min false, .int .u 32, false, [some d], [.reg a, .imm k]⟩).rule =
      some .threadInt := rfl
  have hne : (IntOp.min false == IntOp.max false) = false := by simp
  simp only [execLocal, hrule, execInt, readBits, readReg, ha, bind, Except.bind, pure,
    Except.pure, DType.width, hne, Bool.false_eq_true, ↓reduceIte, DType.kind?]
  rfl

private theorem exec_setp_ne {t : TState} {d a w1 : Nat} {x : BitVec 64} {i : Int}
    (ha : t.regs a = some (.bits w1 x)) :
    execLocal L g t (.int ⟨.setp .ne none, .int .b 32, false, [some d], [.reg a, .imm i]⟩) =
      .ok (PTX.next (setReg t d (.pred (PTX.compare .ne .b 32 (truncBits 32 x) (i32 i))))) := by
  have hrule : (Op.int ⟨.setp .ne none, .int .b 32, false, [some d], [.reg a, .imm i]⟩).rule =
      some .threadInt := rfl
  simp only [execLocal, hrule, execInt, readBits, readReg, ha, bind, Except.bind, pure,
    Except.pure, DType.width, DType.kind?, Option.getD]

private theorem exec_setp_eq {t : TState} {d a w1 : Nat} {x : BitVec 64} {i : Int}
    (ha : t.regs a = some (.bits w1 x)) :
    execLocal L g t (.int ⟨.setp .eq none, .int .b 32, false, [some d], [.reg a, .imm i]⟩) =
      .ok (PTX.next (setReg t d (.pred (PTX.compare .eq .b 32 (truncBits 32 x) (i32 i))))) := by
  have hrule : (Op.int ⟨.setp .eq none, .int .b 32, false, [some d], [.reg a, .imm i]⟩).rule =
      some .threadInt := rfl
  simp only [execLocal, hrule, execInt, readBits, readReg, ha, bind, Except.bind, pure,
    Except.pure, DType.width, DType.kind?, Option.getD]

private theorem exec_shl7 {t : TState} {d a X : Nat} (ha : t.regs a = some (u32 X)) :
    execLocal L g t (.int ⟨.shl, .int .b 32, false, [some d], [.reg a, .imm 7]⟩) =
      .ok (PTX.next (setReg t d (u32 (X * 128)))) := by
  have hrule : (Op.int ⟨.shl, .int .b 32, false, [some d], [.reg a, .imm 7]⟩).rule =
      some .threadInt := rfl
  simp only [execLocal, hrule, execInt, readBits, readReg, ha, bind, Except.bind, pure,
    Except.pure, DType.width, u32, b32]
  rw [show (truncBits 32 (BitVec.ofInt 64 7)).toNat = 7 from rfl]
  simp only [show ¬ (7 ≥ 32) by decide, ↓reduceIte]
  congr 4
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

private theorem exec_setp_lt {t : TState} {d a w1 : Nat} {x : BitVec 64} {i : Int}
    (ha : t.regs a = some (.bits w1 x)) :
    execLocal L g t (.int ⟨.setp .lt none, .int .u 32, false, [some d], [.reg a, .imm i]⟩) =
      .ok (PTX.next (setReg t d (.pred (PTX.compare .lt .u 32 (truncBits 32 x) (i32 i))))) := by
  have hrule : (Op.int ⟨.setp .lt none, .int .u 32, false, [some d], [.reg a, .imm i]⟩).rule =
      some .threadInt := rfl
  simp only [execLocal, hrule, execInt, readBits, readReg, ha, bind, Except.bind, pure,
    Except.pure, DType.width, DType.kind?, Option.getD]

private theorem cmp_ne0 {n : Nat} (hn : n < 2 ^ 32) :
    PTX.compare .ne .b 32 (truncBits 32 (BitVec.ofNat 64 n)) (i32 0) = decide (n ≠ 0) := by
  simp only [PTX.compare, truncBits, i32, BitVec.toNat_ofNat, BitVec.toNat_ofInt,
    decide_eq_decide]
  omega

private theorem cmp_eq0 {n : Nat} (hn : n < 2 ^ 32) :
    PTX.compare .eq .b 32 (truncBits 32 (BitVec.ofNat 64 n)) (i32 0) = decide (n = 0) := by
  simp only [PTX.compare, truncBits, i32, BitVec.toNat_ofNat, BitVec.toNat_ofInt,
    decide_eq_decide]
  omega

private theorem cmp_eq1 {n : Nat} (hn : n < 2 ^ 32) :
    PTX.compare .eq .b 32 (truncBits 32 (BitVec.ofNat 64 n)) (i32 1) = decide (n = 1) := by
  simp only [PTX.compare, truncBits, i32, BitVec.toNat_ofNat, BitVec.toNat_ofInt,
    decide_eq_decide]
  omega

private theorem cmp_lt3 {n : Nat} (hn : n < 2 ^ 32) :
    PTX.compare .lt .u 32 (truncBits 32 (BitVec.ofNat 64 n)) (i32 3) = decide (n < 3) := by
  simp only [PTX.compare, truncBits, i32, BitVec.toNat_ofNat, BitVec.toNat_ofInt,
    decide_eq_decide]
  omega

private theorem cmp_lt64 {n : Nat} (hn : n < 2 ^ 32) :
    PTX.compare .lt .u 32 (truncBits 32 (BitVec.ofNat 64 n)) (i32 64) = decide (n < 64) := by
  simp only [PTX.compare, truncBits, i32, BitVec.toNat_ofNat, BitVec.toNat_ofInt,
    decide_eq_decide]
  omega

private theorem min3_eq {n : Nat} (hn : n < 2 ^ 32) :
    (if PTX.compare .lt .u 32 (truncBits 32 (BitVec.ofNat 64 n)) (i32 3) then
      truncBits 32 (BitVec.ofNat 64 n) else i32 3) = BitVec.ofNat 64 (min 3 n) := by
  have h3 : (i32 3 : BitVec 64) = BitVec.ofNat 64 3 := rfl
  have htn : truncBits 32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [truncBits, BitVec.toNat_ofNat]
    omega
  rw [h3, htn]
  by_cases h : n < 3
  · have : PTX.compare .lt .u 32 (BitVec.ofNat 64 n) (BitVec.ofNat 64 3) = true := by
      simp only [PTX.compare, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
    simp only [this, ↓reduceIte]
    rw [Nat.min_eq_right (by omega)]
  · have : PTX.compare .lt .u 32 (BitVec.ofNat 64 n) (BitVec.ofNat 64 3) = false := by
      simp only [PTX.compare, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.min_eq_left (by omega)]

/-- Two frames in a row. -/
private theorem frame2 {m : List (Nat × Value)} {r1 regs R0 : Nat → Option Value}
    {W1 W2 : List Nat} (hm : (m.map Prod.fst).all (fun k => decide (k ∈ W2)) = true)
    (f1 : ∀ r, r ∉ W1 → r1 r = regs r) (hF : ∀ r, r ∉ prologueWrites → regs r = R0 r)
    (hW : (W1 ++ W2).all (fun k => decide (k ∈ prologueWrites)) = true := by
      rw [writes_eq]; decide) :
    ∀ r, r ∉ prologueWrites → toRegsOver m r1 r = R0 r := by
  intro r hr
  have h : ∀ k ∈ W1 ++ W2, k ≠ r := fun k hk hkr => hr (by
    have := List.all_eq_true.mp hW k hk
    simp only [decide_eq_true_eq] at this
    exact hkr ▸ this)
  rw [over_frame hm r (fun h2 => h r (List.mem_append_right _ h2) rfl),
    f1 r (fun h1 => h r (List.mem_append_left _ h1) rfl)]
  exact hF r hr

/-- Registers kept through two frames. -/
private theorem keep2 {m : List (Nat × Value)} {r1 regs : Nat → Option Value}
    {W1 W2 : List Nat} (hm : (m.map Prod.fst).all (fun k => decide (k ∈ W2)) = true)
    (f1 : ∀ r, r ∉ W1 → r1 r = regs r) (l : List Nat)
    (hl : ∀ r ∈ l, r ∉ W1 ∧ r ∉ W2) : ∀ r ∈ l, toRegsOver m r1 r = regs r :=
  fun r hr => (over_frame hm r (hl r hr).2).trans (f1 r (hl r hr).1)

end Gate

/-! ## After a copy -/

private theorem afterCopy_congr {s s' : Site} {a b c : Value} {e e' : Bool} {f f' : Value}
    {tid n : Nat} {k : Fin 3} {j : Fin 4} :
    afterCopy ⟨s, a, b, c, e, f⟩ tid n k j = afterCopy ⟨s', a, b, c, e', f'⟩ tid n k j := rfl

private theorem preN_congr {s s' : Site} {a b c : Value} {e e' : Bool} {f f' : Value} :
    preN Q L g ⟨s, a, b, c, e, f⟩ = preN Q L g ⟨s', a, b, c, e', f'⟩ := rfl

/-- From the pc after copy `j` of block `k`, the site after the copy. -/
private def CopyCont (Q : Params) (L : Launch) (g : Nat) (w : Value) (k : Fin 3) (j : Fin 4) :
    Prop :=
  ∀ {R0 regs : Nat → Option Value} {cf : Option Bool} {s : Site} {a b c : Value} {e : Bool}
    {f : Value}, Entry Q L g w R0 → (∀ r, r ∉ prologueWrites → regs r = R0 r) →
    Pre5 Q L g ⟨s, a, b, c, e, f⟩ ⟨Site.pc (.ptc k j) + 1, regs, cf, 0, [], none⟩ →
    Site.pc s = Site.pc (.ptc k j) → lowSet s = true → Payload ⟨s, a, b, c, e, f⟩ →
    130 ≤ Site.pc s →
    Reach L g ⟨Site.pc (.ptc k j) + 1, regs, cf, 0, [], none⟩ (fun t' =>
      AtD Q L g w ⟨afterCopy ⟨s, a, b, c, e, f⟩ (g % L.block) (preN Q L g ⟨s, a, b, c, e, f⟩)
        k j, a, b, c, e, f⟩ t' ∧
      inv L g ⟨afterCopy ⟨s, a, b, c, e, f⟩ (g % L.block) (preN Q L g ⟨s, a, b, c, e, f⟩) k j,
        a, b, c, e, f⟩)

set_option hygiene false in
/-- The copies after which the next barrier directly follows. -/
local macro "cc_direct" : tactic => `(tactic| (
  intro R0 regs cf s a b c e f hR hF hp5 hs hl hpay h130
  exact reach_here ⟨⟨R0, rfl, rfl, rfl, rfl, hR, hF,
    pre5_keep hp5 (fun _ => hl) (by rw [hs]; rfl) (.inl rfl)
      (fun _ _ => rfl)⟩, trivial, payload_keep hpay h130 rfl rfl⟩))

private theorem cc_00 : CopyCont Q L g w 0 0 := by cc_direct
private theorem cc_10 : CopyCont Q L g w 1 0 := by cc_direct
private theorem cc_20 : CopyCont Q L g w 2 0 := by cc_direct
private theorem cc_02 : CopyCont Q L g w 0 2 := by cc_direct
private theorem cc_12 : CopyCont Q L g w 1 2 := by cc_direct
private theorem cc_22 : CopyCont Q L g w 2 2 := by cc_direct

set_option hygiene false in
/-- The copy after which the second block-table load follows. -/
local macro "cc_lb" pw:ident p:ident : tactic => `(tactic| (
  intro R0 regs cf s a b c e f hR hF hp5 hs hl hpay h130
  refine reach_mono (fun t' h' => ⟨h', trivial, payload_keep hpay h130 rfl rfl⟩)
    (walk_reach $p ?_)
  rw [regs_over' regs]
  exact $pw hR hF (pre5_keep hp5 (fun _ => hl) (by rw [hs]; decide +kernel) (.inl rfl)
    (fun _ _ => rfl))))

private theorem cc_01 : CopyCont Q L g w 0 1 := by
  cc_lb pw26 Cert.Paths0.path_entry_26_ok
private theorem cc_11 : CopyCont Q L g w 1 1 := by
  cc_lb pw36 Cert.Paths0.path_entry_36_ok
private theorem cc_21 : CopyCont Q L g w 2 1 := by
  cc_lb pw46 Cert.Paths0.path_entry_46_ok

/-- The end of the preload (pc 316), from a preload state. -/
private theorem to_query (hp : Pre Q L m) {R0 regs : Nat → Option Value} {cf : Option Bool}
    {d : D} (hR : Entry Q L g w R0) (hF : ∀ r, r ∉ prologueWrites → regs r = R0 r)
    (hp5 : Pre5 Q L g d ⟨316, regs, cf, 0, [], none⟩) (hpay : Payload d)
    (h130 : 130 ≤ d.site.pc) :
    Reach L g ⟨316, regs, cf, 0, [], none⟩ (fun t' =>
      AtD Q L g w {d with site := querySite (g % L.block) d 0} t' ∧
        inv L g {d with site := querySite (g % L.block) d 0}) :=
  reach_query hp ⟨rfl, rfl, rfl, rfl, hR, hF, hp5.1, hp5.2.1, hp5.2.2.1, hp5.2.2.2.1⟩ hpay h130

private theorem cc_23 (hp : Pre Q L m) : CopyCont Q L g w 2 3 := by
  intro R0 regs cf s a b c e f hR hF hp5 _ _ hpay h130
  exact to_query (d := ⟨s, a, b, c, e, f⟩) hp hR hF hp5 hpay h130

private theorem cc_03 (hp : Pre Q L m) : CopyCont Q L g w 0 3 := by
  intro R0 regs cf s a b c e f hR hF hp5 hs hl hpay h130
  have h492 : regs 492 = some (b32 (preN Q L g ⟨s, a, b, c, e, f⟩)) :=
    (preload_iff.mp hp5.2.2.2.1).1
  by_cases hn1 : preN Q L g ⟨s, a, b, c, e, f⟩ = 1
  · have hdec : decide (preN Q L g ⟨s, a, b, c, e, f⟩ = 1) = true := by simp [hn1]
    have hq : afterCopy ⟨s, a, b, c, e, f⟩ (g % L.block) (preN Q L g ⟨s, a, b, c, e, f⟩) 0 3 =
        querySite (g % L.block) ⟨s, a, b, c, e, f⟩ 0 := by simp [afterCopy, hn1]
    rw [hq]
    refine walk_reach Cert.Paths0.path_entry_30_ok (walk_then ?_)
    rw [regs_over' regs]
    dsimp only [Cert.Paths0.path_entry_30]
    refine walk_det (PTX.next (setReg _ 63 (.pred (decide (preN Q L g ⟨s, a, b, c, e, f⟩ = 1)))))
      rfl (by decide) rfl rfl (fun u1 hu => by
        rw [exec_setp_eq (by pread [h492, b32]; exact rfl), cmp_eq1 (preN_lt Q L g _)] at hu
        exact (Except.ok.inj hu).symm) ?_
    pnorm
    pwalk [hdec]
    apply walk_nil
    exact to_query (d := ⟨s, a, b, c, e, f⟩) hp hR (by pframe hF)
      (pre5_keep hp5 (fun _ => hl) (stepOk_refl _) (.inl rfl) (by pkeep)) hpay h130
  · have hdec : decide (preN Q L g ⟨s, a, b, c, e, f⟩ = 1) = false := by simp [hn1]
    have hq : afterCopy ⟨s, a, b, c, e, f⟩ (g % L.block) (preN Q L g ⟨s, a, b, c, e, f⟩) 0 3 =
        .pb 1 0 := by simp [afterCopy, hn1]
    rw [hq]
    refine reach_mono (fun t' h' => ⟨h', trivial, payload_keep hpay h130 rfl rfl⟩)
      (walk_reach (Step.checkCodeTable_append Cert.Paths0.path_entry_30_ok
        Cert.Paths0.path_entry_31_ok) ?_)
    rw [regs_over' regs]
    dsimp only [Cert.Paths0.path_entry_30, Cert.Paths0.path_entry_31, List.cons_append,
      List.nil_append]
    refine walk_det (PTX.next (setReg _ 63 (.pred (decide (preN Q L g ⟨s, a, b, c, e, f⟩ = 1)))))
      rfl (by decide) rfl rfl (fun u1 hu => by
        rw [exec_setp_eq (by pread [h492, b32]; exact rfl), cmp_eq1 (preN_lt Q L g _)] at hu
        exact (Except.ok.inj hu).symm) ?_
    pnorm
    have h532 := (entry_regs (regs := regs) hR hF).2.2.2.2.1
    have h478 : regs 478 = some (u32 (ctaX L g)) := (coords_iff.mp hp5.1).1
    pwalk [hdec, h532, h478]
    apply walk_nil
    refine ⟨R0, rfl, rfl, rfl, rfl, hR, by pframe hF, pre5_upd hp5 (fun _ => hl) [.off 1]
      (by rw [hs]; decide +kernel) (.inl rfl) (by pkeep) ?_⟩
    pnew32

private theorem cc_13 (hp : Pre Q L m) : CopyCont Q L g w 1 3 := by
  intro R0 regs cf s a b c e f hR hF hp5 hs hl hpay h130
  have h492 : regs 492 = some (b32 (preN Q L g ⟨s, a, b, c, e, f⟩)) :=
    (preload_iff.mp hp5.2.2.2.1).1
  by_cases hn3 : preN Q L g ⟨s, a, b, c, e, f⟩ < 3
  · have hdec : decide (preN Q L g ⟨s, a, b, c, e, f⟩ < 3) = true := by simp [hn3]
    have hq : afterCopy ⟨s, a, b, c, e, f⟩ (g % L.block) (preN Q L g ⟨s, a, b, c, e, f⟩) 1 3 =
        querySite (g % L.block) ⟨s, a, b, c, e, f⟩ 0 := by simp [afterCopy, hn3]
    rw [hq]
    refine walk_reach Cert.Paths0.path_entry_40_ok (walk_then ?_)
    rw [regs_over' regs]
    dsimp only [Cert.Paths0.path_entry_40]
    refine walk_det (PTX.next (setReg _ 72 (.pred (decide (preN Q L g ⟨s, a, b, c, e, f⟩ < 3)))))
      rfl (by decide) rfl rfl (fun u1 hu => by
        rw [exec_setp_lt (by pread [h492, b32]; exact rfl), cmp_lt3 (preN_lt Q L g _)] at hu
        exact (Except.ok.inj hu).symm) ?_
    pnorm
    pwalk [hdec]
    apply walk_nil
    exact to_query (d := ⟨s, a, b, c, e, f⟩) hp hR (by pframe hF)
      (pre5_keep hp5 (fun _ => hl) (stepOk_refl _) (.inl rfl) (by pkeep)) hpay h130
  · have hdec : decide (preN Q L g ⟨s, a, b, c, e, f⟩ < 3) = false := by simp [hn3]
    have hq : afterCopy ⟨s, a, b, c, e, f⟩ (g % L.block) (preN Q L g ⟨s, a, b, c, e, f⟩) 1 3 =
        .pb 2 0 := by simp [afterCopy, hn3]
    rw [hq]
    refine reach_mono (fun t' h' => ⟨h', trivial, payload_keep hpay h130 rfl rfl⟩)
      (walk_reach (Step.checkCodeTable_append Cert.Paths0.path_entry_40_ok
        Cert.Paths0.path_entry_41_ok) ?_)
    rw [regs_over' regs]
    dsimp only [Cert.Paths0.path_entry_40, Cert.Paths0.path_entry_41, List.cons_append,
      List.nil_append]
    refine walk_det (PTX.next (setReg _ 72 (.pred (decide (preN Q L g ⟨s, a, b, c, e, f⟩ < 3)))))
      rfl (by decide) rfl rfl (fun u1 hu => by
        rw [exec_setp_lt (by pread [h492, b32]; exact rfl), cmp_lt3 (preN_lt Q L g _)] at hu
        exact (Except.ok.inj hu).symm) ?_
    pnorm
    have h532 := (entry_regs (regs := regs) hR hF).2.2.2.2.1
    have h1912 : regs 1912 = some (u32 (ctaX L g * 128)) :=
      (preload_iff.mp hp5.2.2.2.1).2.2.1
    pwalk [hdec, h532, h1912]
    apply walk_nil
    refine ⟨R0, rfl, rfl, rfl, rfl, hR, by pframe hF, pre5_upd hp5 (fun _ => hl) [.off 2]
      (by rw [hs]; decide +kernel) (.inl rfl) (by pkeep) ?_⟩
    pnew32

private theorem copyCont (hp : Pre Q L m) : ∀ (k : Fin 3) (j : Fin 4), CopyCont Q L g w k j
  | 0, 0 => cc_00 | 1, 0 => cc_10 | 2, 0 => cc_20
  | 0, 1 => cc_01 | 1, 1 => cc_11 | 2, 1 => cc_21
  | 0, 2 => cc_02 | 1, 2 => cc_12 | 2, 2 => cc_22
  | 0, 3 => cc_03 hp
  | 1, 3 => cc_13 hp
  | 2, 3 => cc_23 hp

/-! ## The copies -/

/-- **Copy `j` of block `k`** (an elected lane of warps 0 and 1). -/
theorem step_ptc (hp : Pre Q L m) (k : Fin 3) (j : Fin 4) (a b c : Value) (e : Bool)
    (f : Value) : StepAtR Q L g w ⟨.ptc k j, a, b, c, e, f⟩ := by
  refine stepAt_reach (pl_ptc_code k j) (by fin_cases k <;> fin_cases j <;> rfl)
    (fun hi => .inr ⟨rfl, ?_, ?_⟩) ?_
  · show (plCpIns k j).guard = some (regCopyG k j, false)
    rw [rCopyG]
    fin_cases k <;> fin_cases j <;> rfl
  · obtain ⟨h1, h2⟩ := hi.1
    have h2' : e = true := h2
    subst h2'
    simpa [guardVal] using h1
  intro t ev u ha hi hf
  obtain rfl : u = PTX.next t := by
    fin_cases k <;> fin_cases j <;> exact copy_fires hf
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hr5, -⟩ := ha
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain rfl : pc = Site.pc (.ptc k j) := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  exact .inr (.inl ⟨_, rfl, copyCont hp k j hR hF hr5 rfl rfl hi.2
    (by fin_cases k <;> fin_cases j <;> decide)⟩)

/-! ## The elections of the copies -/

private def pelLane : Fin 3 → Fin 4 → Nat
  | 0, 0 => 694 | 0, 1 => 698 | 0, 2 => 699 | 0, 3 => 700
  | 1, 0 => 715 | 1, 1 => 720 | 1, 2 => 721 | 1, 3 => 722
  | 2, 0 => 737 | 2, 1 => 742 | 2, 2 => 743 | 2, 3 => 744

private def pelPred : Fin 3 → Fin 4 → Nat
  | 0, 0 => 58 | 0, 1 => 60 | 0, 2 => 61 | 0, 3 => 62
  | 1, 0 => 68 | 1, 1 => 69 | 1, 2 => 70 | 1, 3 => 71
  | 2, 0 => 77 | 2, 1 => 78 | 2, 2 => 79 | 2, 3 => 80

private theorem pel_op (k : Fin 3) (j : Fin 4) :
    (plElIns k j).op = .warp ⟨.elect, none, [some (pelLane k j), some (pelPred k j)], [],
      some (.imm (-1))⟩ := by
  fin_cases k <;> fin_cases j <;> rfl

private theorem pel_guard (k : Fin 3) (j : Fin 4) : (plElIns k j).guard = none := by
  fin_cases k <;> fin_cases j <;> rfl

/-- The local instructions between election `j` of block `k` and its copy. -/
private def pelPath : Fin 3 → Fin 4 → List (Nat × Instr)
  | 0, 0 => Cert.Paths0.path_entry_24 | 0, 1 => Cert.Paths0.path_entry_25
  | 0, 2 => Cert.Paths0.path_entry_28 | 0, 3 => Cert.Paths0.path_entry_29
  | 1, 0 => Cert.Paths0.path_entry_34 | 1, 1 => Cert.Paths0.path_entry_35
  | 1, 2 => Cert.Paths0.path_entry_38 | 1, 3 => Cert.Paths0.path_entry_39
  | 2, 0 => Cert.Paths0.path_entry_44 | 2, 1 => Cert.Paths0.path_entry_45
  | 2, 2 => Cert.Paths0.path_entry_48 | 2, 3 => Cert.Paths0.path_entry_49

private theorem pelPath_ok : ∀ (k : Fin 3) (j : Fin 4), checkCodeTable kernel (pelPath k j)
  | 0, 0 => Cert.Paths0.path_entry_24_ok | 0, 1 => Cert.Paths0.path_entry_25_ok
  | 0, 2 => Cert.Paths0.path_entry_28_ok | 0, 3 => Cert.Paths0.path_entry_29_ok
  | 1, 0 => Cert.Paths0.path_entry_34_ok | 1, 1 => Cert.Paths0.path_entry_35_ok
  | 1, 2 => Cert.Paths0.path_entry_38_ok | 1, 3 => Cert.Paths0.path_entry_39_ok
  | 2, 0 => Cert.Paths0.path_entry_44_ok | 2, 1 => Cert.Paths0.path_entry_45_ok
  | 2, 2 => Cert.Paths0.path_entry_48_ok | 2, 3 => Cert.Paths0.path_entry_49_ok

/-- The walks after election `j` of block `k`: to the copy, or over the skipped copy. -/
private def PelWalk (Q : Params) (L : Launch) (g : Nat) (w : Value) (k : Fin 3) (j : Fin 4) :
    Prop :=
  ∀ {R0 regs : Nat → Option Value} {cf : Option Bool} {leader : Nat} {a b c : Value} {e : Bool}
    {f : Value}, Entry Q L g w R0 → (∀ r, r ∉ prologueWrites → regs r = R0 r) →
    Pre5 Q L g ⟨.pel k j, a, b, c, e, f⟩ ⟨Site.pc (.pel k j), regs, cf, 0, [], none⟩ →
    Payload ⟨.pel k j, a, b, c, e, f⟩ →
    ((decide (g % L.block % 128 < 64) && (laneOf L g == leader)) = true →
      Walk L g (pelPath k j) ⟨Site.pc (.pel k j) + 1, toRegsOver [(pelPred k j,
        .pred (laneOf L g == leader)), (pelLane k j, .bits 32 (BitVec.ofNat 64 leader))] regs,
        cf, 0, [], none⟩
        (fun t' => AtD Q L g w ⟨.ptc k j, a, b, c, laneOf L g == leader, f⟩ t' ∧
          inv L g ⟨.ptc k j, a, b, c, laneOf L g == leader, f⟩)) ∧
    ((decide (g % L.block % 128 < 64) && (laneOf L g == leader)) = false →
      Walk L g (pelPath k j ++ [(Site.pc (.ptc k j), plCpIns k j)]) ⟨Site.pc (.pel k j) + 1,
        toRegsOver [(pelPred k j, .pred (laneOf L g == leader)),
          (pelLane k j, .bits 32 (BitVec.ofNat 64 leader))] regs, cf, 0, [], none⟩
        (fun t' => Reach L g t' (fun t'' =>
          AtD Q L g w ⟨afterCopy ⟨.pel k j, a, b, c, e, f⟩ (g % L.block)
            (preN Q L g ⟨.pel k j, a, b, c, e, f⟩) k j, a, b, c, laneOf L g == leader, f⟩ t'' ∧
          inv L g ⟨afterCopy ⟨.pel k j, a, b, c, e, f⟩ (g % L.block)
            (preN Q L g ⟨.pel k j, a, b, c, e, f⟩) k j, a, b, c, laneOf L g == leader, f⟩)))

set_option hygiene false in
/-- An election walk after the first of its block: the copy's destination. -/
local macro "pel_walk" p:ident k:num j:num : tactic => `(tactic| (
  intro R0 regs cf leader a b c e f hR hF hp5 hpay
  have h59 : regs 59 = some (.pred (decide (g % L.block % 128 < 64))) :=
    low64_iff.mp (hp5.2.2.2.2.1 rfl)
  have hcb := pre5_key hp5 (.cb $k) (by decide)
  simp only [AKey.regN, AKey.val, List.getD_cons_succ, List.getD_cons_zero, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two] at hcb
  constructor
  · intro hw
    dsimp only [pelPath, $p:ident]
    pwalk [h59, hcb, u32]
    apply walk_nil
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    refine ⟨⟨R0, rfl, rfl, rfl, rfl, hR, by pframe hF,
      pre5_keep hp5 (by decide) (by decide +kernel) (.inl rfl) (by pkeep), ?_, ?_⟩,
      ⟨hw.1, hw.2⟩, payload_keep hpay (by dsimp only [Site.pc]; decide) rfl rfl⟩
    · rw [rCopyG]
      pval [h59]
    · rw [rDst]
      simp only [List.getD_cons_succ, List.getD_cons_zero, Fin.isValue, Fin.val_zero,
        Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
      pval []
      p32
  · intro hw
    dsimp only [pelPath, $p:ident, List.cons_append, List.nil_append]
    pwalk [h59, hcb, u32]
    refine walk_skip rfl rfl (by pread [h59, hw]; exact rfl) rfl ?_
    simp only [PTX.skip]
    apply walk_nil
    rw [afterCopy_congr (s' := .ptc $k $j) (e' := laneOf L g == leader),
      preN_congr (s' := .ptc $k $j) (e' := laneOf L g == leader)]
    refine copyCont (s := .ptc $k $j) hp $k $j hR ?_ ?_ rfl rfl
      (payload_keep hpay (by dsimp only [Site.pc]; decide) rfl rfl) (by decide)
    · pframe hF
    · exact pre5_keep hp5 (by decide) (by decide +kernel) (.inl rfl) (by pkeep)))

set_option hygiene false in
/-- The first election walk of block `k > 0`: the copy base from the broadcast word. -/
local macro "pel_walk0" p:ident k:num : tactic => `(tactic| (
  intro R0 regs cf leader a b c e f hR hF hp5 hpay
  have h59 : regs 59 = some (.pred (decide (g % L.block % 128 < 64))) :=
    low64_iff.mp (hp5.2.2.2.2.1 rfl)
  have h666 : regs 666 = some (u32 L.sharedBase) := (mbars_iff.mp hp5.2.2.1).1
  have hbc := pre5_key hp5 (.bc $k) (by decide)
  simp only [AKey.regN, AKey.val, List.getD_cons_succ, List.getD_cons_zero, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two] at hbc
  constructor
  · intro hw
    dsimp only [pelPath, $p:ident]
    pwalk_step [h59]
    refine walk_local rfl (by decide) rfl rfl fun u1 hu => ?_
    obtain rfl := ex_and1 (by prd [hbc]) hu
    pnorm
    pwalk [h666, u32]
    apply walk_nil
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    refine ⟨⟨R0, rfl, rfl, rfl, rfl, hR, by pframe hF,
      pre5_upd hp5 (by decide) [.cb $k] (by decide +kernel) (.inl rfl) (by pkeep) ?_,
      ?_, ?_⟩, ⟨hw.1, hw.2⟩, payload_keep hpay (by dsimp only [Site.pc]; decide) rfl rfl⟩
    · pnew32
    · rw [rCopyG]
      pval [h59]
    · rw [rDst]
      simp only [List.getD_cons_succ, List.getD_cons_zero, Fin.isValue, Fin.val_zero,
        Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
      pval []
      p32
  · intro hw
    dsimp only [pelPath, $p:ident, List.cons_append, List.nil_append]
    pwalk_step [h59]
    refine walk_local rfl (by decide) rfl rfl fun u1 hu => ?_
    obtain rfl := ex_and1 (by prd [hbc]) hu
    pnorm
    pwalk [h666, u32]
    refine walk_skip rfl rfl (by pread [h59, hw]; exact rfl) rfl ?_
    simp only [PTX.skip]
    apply walk_nil
    rw [afterCopy_congr (s' := .ptc $k 0) (e' := laneOf L g == leader),
      preN_congr (s' := .ptc $k 0) (e' := laneOf L g == leader)]
    refine copyCont (s := .ptc $k 0) hp $k 0 hR ?_ ?_ rfl rfl
      (payload_keep hpay (by dsimp only [Site.pc]; decide) rfl rfl) (by decide)
    · pframe hF
    · refine pre5_upd hp5 (by decide) [.cb $k] (by decide +kernel) (.inl rfl) (by pkeep) ?_
      pnew32))

private theorem pelW01 (hp : Pre Q L m) : PelWalk Q L g w 0 1 := by
  pel_walk Cert.Paths0.path_entry_25 0 1
private theorem pelW02 (hp : Pre Q L m) : PelWalk Q L g w 0 2 := by
  pel_walk Cert.Paths0.path_entry_28 0 2
private theorem pelW03 (hp : Pre Q L m) : PelWalk Q L g w 0 3 := by
  pel_walk Cert.Paths0.path_entry_29 0 3
private theorem pelW10 (hp : Pre Q L m) : PelWalk Q L g w 1 0 := by
  pel_walk0 Cert.Paths0.path_entry_34 1
private theorem pelW11 (hp : Pre Q L m) : PelWalk Q L g w 1 1 := by
  pel_walk Cert.Paths0.path_entry_35 1 1
private theorem pelW12 (hp : Pre Q L m) : PelWalk Q L g w 1 2 := by
  pel_walk Cert.Paths0.path_entry_38 1 2
private theorem pelW13 (hp : Pre Q L m) : PelWalk Q L g w 1 3 := by
  pel_walk Cert.Paths0.path_entry_39 1 3
private theorem pelW20 (hp : Pre Q L m) : PelWalk Q L g w 2 0 := by
  pel_walk0 Cert.Paths0.path_entry_44 2
private theorem pelW21 (hp : Pre Q L m) : PelWalk Q L g w 2 1 := by
  pel_walk Cert.Paths0.path_entry_45 2 1
private theorem pelW22 (hp : Pre Q L m) : PelWalk Q L g w 2 2 := by
  pel_walk Cert.Paths0.path_entry_48 2 2
private theorem pelW23 (hp : Pre Q L m) : PelWalk Q L g w 2 3 := by
  pel_walk Cert.Paths0.path_entry_49 2 3

private abbrev firstPreloadElectionReg : Nat := dstAt (Site.pc (.pel 0 0)) 1

private theorem firstPreloadElectionReg_eq : firstPreloadElectionReg = 58 := by kernel_rfl

/-- The first election of block 0 also computes `tid % 128 < 64` (pc 204). -/
private theorem pelW00 (hp : Pre Q L m) : PelWalk Q L g w 0 0 := by
  intro R0 regs cf leader a b c e f hR hF hp5 hpay
  have h488 : regs 488 = some (b32 (g % L.block % 128)) :=
    (request_iff.mp hp5.2.1).2.2.2.2.2.2.2.2.2.1
  have h666 : regs 666 = some (u32 L.sharedBase) := (mbars_iff.mp hp5.2.2.1).1
  have hbc := pre5_key hp5 (.bc 0) (by decide)
  simp only [AKey.regN, AKey.val, List.getD_cons_zero, Fin.isValue, Fin.val_zero] at hbc
  have s204 : ∀ {P : TState → Prop} (rest : List (Nat × Instr)),
      Walk L g rest ⟨205, toRegsOver [(regLow64, .pred (decide (g % L.block % 128 < 64))),
        (firstPreloadElectionReg, .pred (laneOf L g == leader)),
        (694, .bits 32 (BitVec.ofNat 64 leader))] regs, cf, 0, [], none⟩ P →
      Walk L g ((204, ⟨none, .int ⟨.setp .lt none, .int .u 32, false, [some 59],
        [.reg 488, .imm 64]⟩⟩) :: rest) ⟨204, toRegsOver
        [(firstPreloadElectionReg, .pred (laneOf L g == leader)),
          (694, .bits 32 (BitVec.ofNat 64 leader))] regs, cf, 0, [], none⟩ P := by
    intro P rest hw
    rw [firstPreloadElectionReg_eq, rLow64] at hw
    rw [firstPreloadElectionReg_eq]
    refine walk_det _ rfl (by decide) rfl rfl (fun u1 hu => by
      rw [exec_setp_lt (by pread [h488, b32]; exact rfl), cmp_lt64 (by omega)] at hu
      exact (Except.ok.inj hu).symm) ?_
    pnorm
    exact hw
  constructor
  · intro hw
    dsimp only [pelPath, Cert.Paths0.path_entry_24]
    refine s204 _ ?_
    rw [firstPreloadElectionReg_eq, rLow64]
    pwalk_step []
    refine walk_local rfl (by decide) rfl rfl fun u1 hu => ?_
    obtain rfl := ex_and1 (by prd [hbc]) hu
    pnorm
    pwalk [h666, u32]
    apply walk_nil
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    refine ⟨⟨R0, rfl, rfl, rfl, rfl, hR, by pframe hF,
      pre5_low hp5 (low64_iff.mpr (by pval [])) [.cb 0] (by decide +kernel) (.inl rfl)
        (by pkeep) ?_, ?_, ?_⟩, ⟨hw.1, hw.2⟩,
      payload_keep hpay (by dsimp only [Site.pc]; decide) rfl rfl⟩
    · pnew32
    · rw [rCopyG]
      pval []
    · rw [rDst]
      simp only [List.getD_cons_zero, Fin.isValue, Fin.val_zero]
      pval []
      p32
  · intro hw
    dsimp only [pelPath, Cert.Paths0.path_entry_24, List.cons_append, List.nil_append]
    refine s204 _ ?_
    rw [firstPreloadElectionReg_eq, rLow64]
    pwalk_step []
    refine walk_local rfl (by decide) rfl rfl fun u1 hu => ?_
    obtain rfl := ex_and1 (by prd [hbc]) hu
    pnorm
    pwalk [h666, u32]
    refine walk_skip rfl rfl (by pread [hw]; exact rfl) rfl ?_
    simp only [PTX.skip]
    apply walk_nil
    rw [afterCopy_congr (s' := .ptc 0 0) (e' := laneOf L g == leader),
      preN_congr (s' := .ptc 0 0) (e' := laneOf L g == leader)]
    refine copyCont (s := .ptc 0 0) hp 0 0 hR ?_ ?_ rfl rfl
      (payload_keep hpay (by dsimp only [Site.pc]; decide) rfl rfl) (by decide)
    · pframe hF
    · refine pre5_low hp5 (low64_iff.mpr (by pval [])) [.cb 0] (by decide +kernel) (.inl rfl)
        (by pkeep) ?_
      pnew32

private theorem pelWalk (hp : Pre Q L m) : ∀ (k : Fin 3) (j : Fin 4), PelWalk Q L g w k j
  | 0, 0 => pelW00 hp | 0, 1 => pelW01 hp | 0, 2 => pelW02 hp | 0, 3 => pelW03 hp
  | 1, 0 => pelW10 hp | 1, 1 => pelW11 hp | 1, 2 => pelW12 hp | 1, 3 => pelW13 hp
  | 2, 0 => pelW20 hp | 2, 1 => pelW21 hp | 2, 2 => pelW22 hp | 2, 3 => pelW23 hp

/-- **Election `j` of block `k`**: the elected lane of warps 0 and 1 copies, the others skip. -/
theorem step_pel (hp : Pre Q L m) (k : Fin 3) (j : Fin 4) (a b c : Value) (e : Bool)
    (f : Value) : StepAtR Q L g w ⟨.pel k j, a, b, c, e, f⟩ := by
  refine stepAt_reach (pl_pel_code k j) (by rw [pel_op]; rfl)
    (fun _ => .inl (pel_guard k j)) ?_
  intro t ev u ha hi hf
  rw [pel_op] at hf
  obtain ⟨mask, inst, leader, rfl, rfl⟩ := elect_fires hf
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hr5⟩ := ha
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain rfl : pc = Site.pc (.pel k j) := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  rw [next_setReg2_over]
  obtain ⟨hT, hFl⟩ := pelWalk hp k j (leader := leader) hR hF hr5 hi.2
  by_cases hw : (decide (g % L.block % 128 < 64) && (laneOf L g == leader)) = true
  · refine post_walk ?_ (pelPath_ok k j) (hT hw)
    simp [next, hw]
  · simp only [Bool.not_eq_true] at hw
    refine .inr (.inl ⟨_, ?_, walk_reach (Step.checkCodeTable_append (pelPath_ok k j)
      (Step.checkCodeTable_cons (pl_ptc_code k j) Step.checkCodeTable_nil)) (walk_then (hFl hw))⟩)
    simp [next, hw]

/-- **The gate barrier** (pc 180) and the preload count: the first preloaded block, or the
query loads when the CTA preloads no block. -/
theorem step_bar2 (hp : Pre Q L m) (a b c : Value) (e : Bool) (f : Value) :
    StepAtR Q L g w ⟨.bar2, a, b, c, e, f⟩ := by
  refine stepAt_reach (ins := Cert.Shard0.instr_bar_2) Cert.Shard0.code_bar_2 rfl
    (fun _ => .inl rfl) ?_
  intro t ev u ha hi hf
  rw [tmpl_bar_sync_n Cert.Shard0.code_bar_2 Cert.Shard0.code_bar_2
    (readBits_imm (n := 0) (by decide)) (by decide) (readBits_imm (n := 128) (by decide))
    (by decide)] at hf
  obtain rfl := Option.some.inj hf.2
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hco, hrq, hmb⟩ := ha
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain rfl : pc = 180 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  replace hF : ∀ r, r ∉ prologueWrites → regs r = R0 r := hF
  obtain ⟨-, -, -, -, h532, -⟩ := entry_regs (regs := regs) hR hF
  have h478 : regs 478 = some (u32 (ctaX L g)) := (coords_iff.mp hco).1
  obtain ⟨-, -, -, -, h484, -, h636, -, h487, h488, -⟩ := request_iff.mp hrq
  replace h484 : regs 484 = some (.bits 32 (div128 (word (priorV ⟨.bar2, a, b, c, e, f⟩)))) :=
    h484
  replace h636 : regs 636 = some (.bits 32 (shiftW Q L g)) := h636
  replace h487 : regs 487 = some (.bits 32 (positive (numW Q L g ⟨.bar2, a, b, c, e, f⟩))) :=
    h487
  replace h488 : regs 488 = some (b32 (g % L.block % 128)) := h488
  have hnl := preN_lt Q L g ⟨.bar2, a, b, c, e, f⟩
  have htl : g % L.block % 128 < 2 ^ 32 := by omega
  have h130 : 130 ≤ Site.pc .bar2 := by decide
  -- the shared prefix: pcs 181 to 188
  have pre : ∀ {P : TState → Prop}, (∀ regs' : Nat → Option Value,
      regs' 492 = some (b32 (preN Q L g ⟨.bar2, a, b, c, e, f⟩)) →
      regs' 493 = some (b32 (min 3 (preN Q L g ⟨.bar2, a, b, c, e, f⟩))) →
      regs' 53 = some (.pred (decide (preN Q L g ⟨.bar2, a, b, c, e, f⟩ ≠ 0))) →
      regs' 1912 = some (u32 (ctaX L g * 128)) →
      regs' 177 = some (.pred (decide (g % L.block % 128 = 0))) →
      (∀ r, r ∉ [678, 679, 680, 492, 493, 53, 1912, 177] → regs' r = regs r) →
      Walk L g (Cert.Paths0.path_entry_20.drop 8) ⟨189, regs', cf, 0, [], none⟩ P) →
      Walk L g Cert.Paths0.path_entry_20 ⟨181, toRegsOver [] regs, cf, 0, [], none⟩ P := by
    intro P k
    dsimp only [Cert.Paths0.path_entry_20, List.drop_succ_cons, List.drop_zero] at k ⊢
    pwalk_step [h636, h484]
    refine walk_det _ rfl (by decide) rfl rfl (fun u1 hu => exec_div (n := Q.splits)
      (by pread []; exact rfl) (by pread [h532]) hu) ?_
    pnorm
    refine walk_det _ rfl (by decide) rfl rfl (fun u1 hu => by
      rw [exec_max (by pread []; exact rfl)] at hu
      exact (Except.ok.inj hu).symm) ?_
    pnorm
    refine walk_det _ rfl (by decide) rfl rfl (fun u1 hu => by
        rw [exec_min_rr_eq (v := BitVec.ofNat 64 (preN Q L g ⟨.bar2, a, b, c, e, f⟩))
          (by pread []; exact rfl) (by pread [h487]; exact rfl) (by
            simp only [preN, preload, min32, positive, iters, scmpi, r32, i32, trunc0, add32,
              past, priorV, lenV, numW, seq127, shiftW, not32, BitVec.ofNat_toNat,
              BitVec.setWidth_eq, truncBits_idem])] at hu
        exact (Except.ok.inj hu).symm) ?_
    pnorm
    refine walk_det (PTX.next (setReg _ 493 (b32 (min 3 (preN Q L g ⟨.bar2, a, b, c, e, f⟩)))))
      rfl (by decide) rfl rfl (fun u1 hu => by
        rw [exec_min_ri (by pread []; exact rfl), min3_eq hnl] at hu
        exact (Except.ok.inj hu).symm) ?_
    pnorm
    refine walk_det (PTX.next (setReg _ 53
      (.pred (decide (preN Q L g ⟨.bar2, a, b, c, e, f⟩ ≠ 0))))) rfl (by decide) rfl rfl
      (fun u1 hu => by
        rw [exec_setp_ne (by pread []; exact rfl), cmp_ne0 hnl] at hu
        exact (Except.ok.inj hu).symm) ?_
    pnorm
    refine walk_det _ rfl (by decide) rfl rfl (fun u1 hu => by
      rw [exec_shl7 (by pread [h478]; exact rfl)] at hu
      exact (Except.ok.inj hu).symm) ?_
    pnorm
    refine walk_det (PTX.next (setReg _ 177 (.pred (decide (g % L.block % 128 = 0)))))
      rfl (by decide) rfl rfl (fun u1 hu => by
        rw [exec_setp_eq (by pread [h488, b32]; exact rfl), cmp_eq0 htl] at hu
        exact (Except.ok.inj hu).symm) ?_
    pnorm
    exact k _ (by pval []) (by pval []) (by pval []) (by pval []) (by pval [])
      fun r hr => (over_frame rfl r hr).trans rfl
  by_cases hn0 : preN Q L g ⟨.bar2, a, b, c, e, f⟩ = 0
  · have hdec : decide (preN Q L g ⟨.bar2, a, b, c, e, f⟩ ≠ 0) = false := by simp [hn0]
    refine .inr (.inl ⟨⟨querySite (g % L.block) ⟨.bar2, a, b, c, e, f⟩ 0, a, b, c, e, f⟩,
      by simp [next, hn0], ?_⟩)
    refine walk_reach Cert.Paths0.path_entry_20_ok (walk_then ?_)
    simp only [PTX.next]
    rw [regs_over' regs]
    refine pre fun r1 h492 h493 h53 h1912 h177 f1 => ?_
    dsimp only [Cert.Paths0.path_entry_20, List.drop_succ_cons, List.drop_zero]
    rw [regs_over' r1]
    pwalk [h53, hdec]
    apply walk_nil
    exact to_query (d := ⟨.bar2, a, b, c, e, f⟩) hp hR (frame2 (W2 := []) rfl f1 hF)
      ⟨coords_keep hco (keep2 (W2 := []) rfl f1 _ (by decide)),
        request_keep hrq (keep2 (W2 := []) rfl f1 _ (by decide)),
        mbars_keep hmb (keep2 (W2 := []) rfl f1 _ (by decide)),
        preload_iff.mpr ⟨h492, h493, h1912, h177⟩, fun h => absurd h (by simp [lowSet]),
        preAddr_early (by show 180 ≤ 187; decide)⟩
      (payload_keep hi.2 h130 rfl rfl) h130
  · have hdec : decide (preN Q L g ⟨.bar2, a, b, c, e, f⟩ ≠ 0) = true := by simp [hn0]
    refine .inr (.inl ⟨⟨.pb 0 0, a, b, c, e, f⟩, by simp [next, hn0], ?_⟩)
    refine reach_mono (fun t' h' => ⟨h', trivial, payload_keep hi.2 h130 rfl rfl⟩)
      (walk_reach (Step.checkCodeTable_append Cert.Paths0.path_entry_20_ok
        Cert.Paths0.path_entry_21_ok) ?_)
    simp only [PTX.next]
    rw [regs_over' regs]
    refine walk_append (pre fun r1 h492 h493 h53 h1912 h177 f1 => ?_)
    dsimp only [Cert.Paths0.path_entry_20, List.drop_succ_cons, List.drop_zero]
    rw [regs_over' r1]
    pwalk [h53, hdec]
    apply walk_nil
    dsimp only [Cert.Paths0.path_entry_21]
    have h528 : r1 528 = some (b32 Q.strideBt) :=
      (f1 528 (by decide)).trans (entry_regs (regs := regs) hR hF).2.2.2.2.2.2.2.2.1
    have h2020 : r1 2020 = some (b64 Q.btBase) :=
      (f1 2020 (by decide)).trans (entry_regs (regs := regs) hR hF).2.2.2.2.2.2.2.2.2.1
    have h480 : r1 480 = some (u32 (ctaZ L g)) := (f1 480 (by decide)).trans (coords_iff.mp hco).2.2
    pex_step (ex_mullo (by prd [h528, b32]) (by prd [h480, u32, b32]))
    pex_step (ex_madws (by prd [u32, b32]) (by prd [h2020, b64]) (by decide))
    apply walk_nil
    have hp5 : Pre5 Q L g ⟨.bar2, a, b, c, e, f⟩ ⟨180, r1, cf, 0, [], none⟩ :=
      ⟨coords_keep hco (fun r hr => f1 r (by revert r hr; decide)),
        request_keep hrq (fun r hr => f1 r (by revert r hr; decide)),
        mbars_keep hmb (fun r hr => f1 r (by revert r hr; decide)),
        preload_iff.mpr ⟨h492, h493, h1912, h177⟩, fun h => absurd h (by simp [lowSet]),
        preAddr_early (by show 180 ≤ 187; decide)⟩
    refine ⟨R0, rfl, rfl, rfl, rfl, hR, frame2 (W2 := [691, 1955]) rfl f1 hF,
      pre5_upd hp5 (fun h => absurd h (by simp [lowSet])) [.bt, .off 0] (by decide +kernel)
        (.inl rfl) (by pkeep) ?_⟩
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · simp only [AKey.regN, AKey.val]
      pread []
      simp only [BitVec.toNat_ofNat, sx_mod64, btRowN, reqOf]
    · simp only [AKey.regN, AKey.val, List.getD_cons_zero, Fin.isValue, Fin.val_zero]
      pread [h1912]
      rfl

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.Prologue

end

end

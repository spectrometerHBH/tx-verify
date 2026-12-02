-- SPDX-License-Identifier: Apache-2.0
module

public import Assumption.IdealReal
public import Mathlib.Tactic.FinCases
public import Lemmas.V5.Cert.CodeCert
public import Kernels.InklingRelDecode.Proof.Contracts
public import Kernels.InklingRelDecode.Spec
public import Kernels.InklingRelDecode.Proof.Ref.Softmax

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

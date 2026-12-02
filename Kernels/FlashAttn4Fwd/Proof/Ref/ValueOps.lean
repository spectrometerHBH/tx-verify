-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Domain.Ops
public import Lemmas.V5.Step.OutRun
public import Lemmas.Exec.Assumption.Facts

public section

/-! # Flow-free value primitives of the FA4 floating code

The value-level definitions the softmax and correction roles state their conditions and computed
values with, restated verbatim from the Flow libraries (`Lemmas/Flow/{FloatOutcome, MaxCore,
SetpCore, ArithCore, FmaPairCore, Ex2Core, Widen, FloatRun, PackMul, SegDead, ReadRun, OutRun}`)
over Core and `Lemmas.V5` only:

* **Outcomes** of a floating instruction on any source values (`floatE`, `maxE`, `setpE`,
  `mulE`, `subE`, `add2E`, `fma2E`, `ex2E`; the conversion `PTX.V5.Domain.cvtPairE`): the ideal
  (or approximate-as-exact) result, the Core rule's where that reading declines, a fault exactly
  where the instruction faults. `okVal` takes an outcome's value with a default, `okPred` a
  comparison's truth.
* **Value maps**: `valueEx` (explicit values over a base), `packVals` (the joined pairs of a run
  of packs), `segVals` (the outputs of a two-lane segment instance), `packsOk`.
* **Read runs** (`RItem`, `rCond`, `rReq`, `rFinal`): straight-line runs over raw loaded words.
* **Outcome runs** (`OItem`, `XItem`, `oCond`, `oReq`, `oFinal`, `xCond`, ...): straight-line
  floating runs on any operand values.

Only definitions and the cheap value-level lemmas live here; the execution (soundness) lemmas of
the runs are in `ValueOpsRun`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Assumption PTX.V5.Core

noncomputable section

/-! ### Outcomes and their values -/

/-- The value of an outcome, `dflt` where it faults. -/
@[expose] def okVal (dflt : Value) : Exec Value → Value
  | .ok v => v
  | .error _ => dflt

theorem okVal_of_ok {dflt v : Value} {e : Exec Value} (h : e = .ok v) : okVal dflt e = v := by
  rw [h]; rfl

@[simp] theorem okVal_ok (dflt v : Value) : okVal dflt (.ok v) = v := rfl

@[simp] theorem okVal_error (dflt : Value) (f : Fault) : okVal dflt (.error f) = dflt := rfl

/-- The truth of a comparison outcome (`false` where it faults). -/
@[expose] def okPred : Exec Bool → Bool
  | .ok b => b
  | .error _ => false

@[simp] theorem okPred_ok (b : Bool) : okPred (.ok b) = b := rfl

@[simp] theorem okPred_error (f : Fault) : okPred (.error f) = false := rfl

/-- The real an `f32` operand reads as (`0` if it does not read). -/
@[expose] def rd32 (v : Value) : ℝ := (valFloat .f32 v).toOption.getD 0

/-- The value the Core rule (THREAD-FLOAT) writes for a one-destination floating instruction `f`
that is no comparison, from the values `vs` of its sources: each lane's datum in the destination
format, the pair of the two lanes' data for a packed form. -/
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

/-- `add{.ftz}.f32` without a rounding modifier. -/
abbrev addI (fz : Bool) : FloatInstr :=
  { op := .add, ty := ⟨.f32, 1⟩, ftz := fz, dsts := [], srcs := [] }

/-- `fma.rnd{.ftz}.f32`. -/
abbrev fmaI (rnd : FloatRound) (fz : Bool) : FloatInstr :=
  { op := .fma, ty := ⟨.f32, 1⟩, rnd := some rnd, ftz := fz, dsts := [], srcs := [] }

/-- `mul.rnd{.ftz}.f32x2`. -/
abbrev mul2I (rnd : FloatRound) (fz : Bool) : FloatInstr :=
  { op := .mul, ty := ⟨.f32, 2⟩, rnd := some rnd, ftz := fz, dsts := [], srcs := [] }

/-- `max.f32` (no `.ftz`, `.NaN`, `.xorsign` or `.abs`). -/
abbrev maxI : FloatInstr := { op := .max, ty := ⟨.f32, 1⟩, dsts := [], srcs := [] }

/-- `setp.c{.ftz}.f32` with one destination and no Boolean operation. -/
abbrev setpI (c : FCmp) (fz : Bool) : FloatInstr :=
  { op := .setp c none, ty := ⟨.f32, 1⟩, ftz := fz, dsts := [], srcs := [] }

/-- `mul{.ftz}.f32` without a rounding modifier. -/
abbrev mulI (fz : Bool) : FloatInstr :=
  { op := .mul, ty := ⟨.f32, 1⟩, ftz := fz, dsts := [], srcs := [] }

/-- `sub{.ftz}.f32` without a rounding modifier. -/
abbrev subI (fz : Bool) : FloatInstr :=
  { op := .sub, ty := ⟨.f32, 1⟩, ftz := fz, dsts := [], srcs := [] }

/-- `add.rn.f32x2`. -/
abbrev add2I : FloatInstr :=
  { op := .add, ty := ⟨.f32, 2⟩, rnd := some .rn, dsts := [], srcs := [] }

/-- `fma.rn.f32x2`. -/
abbrev fma2I : FloatInstr :=
  { op := .fma, ty := ⟨.f32, 2⟩, rnd := some .rn, dsts := [], srcs := [] }

/-- `ex2.approx{.ftz}.f32`. -/
abbrev ex2I (fz : Bool) : FloatInstr :=
  { op := .ex2, ty := ⟨.f32, 1⟩, mode := .approx, ftz := fz, dsts := [], srcs := [] }

/-- `max.f32 d, srcs` on registers. -/
abbrev maxOp (d : Nat) (srcs : List Nat) : Op :=
  .float { op := .max, ty := FTy.mk .f32 1, dsts := [some d], srcs := srcs.map .reg }

/-- The two `.f32` elements of a pair value in the extended reals, as the ideal rule reads the
register that holds it: low half first, `none` when either is a NaN (the rule declines it and the
Core rule then applies), and the fault of the first element that has no value. -/
@[expose] def pairRead (v : Value) : Option (Exec (EReal × EReal)) :=
  match Assumption.readEReal .f32 (splitValue 64 v).1,
    Assumption.readEReal .f32 (splitValue 64 v).2 with
  | some (.ok x0), some (.ok x1) => some (pure (x0, x1))
  | some (.error e), _ => some (.error e)
  | some (.ok _), some (.error e) => some (.error e)
  | _, _ => none

/-- A finite operand of an approximation as a real; `none` for an infinite or NaN one. -/
@[expose] def finiteVal (v : Value) : Option (Exec ℝ) :=
  bindRead (readEReal .f32 v) fun x => if x = ⊤ ∨ x = ⊥ then none else some (pure x.toReal)

/-- The ideal-real outcome (ASM-IDEAL) of `fma`, `add` and `mul` of one lane and of `mul` of
`.f32x2` on source values, as `execIdealFloat` computes it for operands that hold them; `none`
where the rule declines (a NaN, `∞ - ∞`, `0 · ∞`). -/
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

/-- **The outcome of a floating instruction** under an ideal-real assumption that leaves its
declines to the Core rule: the ideal outcome, or the Core rule's where the ideal rule declines. -/
@[expose, irreducible] def floatE (f : FloatInstr) (vs : List Value) : Exec Value :=
  match idealVal f vs with
  | some r => r
  | none => coreFloat f vs

/-- The ideal-real outcome of `max.f32` on two or three source values, as `execIdealFloat`
computes it for registers that hold them; `none` where the rule declines (a NaN). -/
@[expose] def idealMax : List Value → Option (Exec Value)
  | [a, b] => bindRead (readEReal .f32 a) fun x => bindRead (readEReal .f32 b) fun y =>
      some (pure (erealValue .f32 (max x y)))
  | [a, b, c] => bindRead (readEReal .f32 a) fun x => bindRead (readEReal .f32 b) fun y =>
      bindRead (readEReal .f32 c) fun z => some (pure (erealValue .f32 (max (max x y) z)))
  | _ => some (throw .noRule)

/-- **The outcome of `max.f32`**: the ideal outcome, or the Core rule's where the ideal rule
declines. -/
@[expose, irreducible] def maxE (vs : List Value) : Exec Value :=
  match idealMax vs with
  | some r => r
  | none => coreFloat maxI vs

/-- The Boolean the Core rule (THREAD-FLOAT) of a one-lane comparison `f` writes, from the values
`va`, `vb` of its sources: the comparison of their data. -/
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

/-- The ideal-real outcome (ASM-IDEAL) of the comparison `c` on source values, as
`execIdealFloat` computes it for operands that hold them; `none` where the rule declines (a NaN
operand). -/
@[expose] def idealSetp (c : FCmp) (va vb : Value) : Option (Exec Bool) :=
  match fcmpBase c with
  | some cmp => bindRead (readEReal .f32 va) fun x => bindRead (readEReal .f32 vb) fun y =>
      some (pure (erealCompare cmp x y))
  | none => some (throw .noRule)

/-- **The outcome of a comparison** under an ideal-real assumption that leaves its declines to
the Core rule: the ideal outcome, or the Core rule's where the ideal rule declines. -/
@[expose, irreducible] def setpE (c : FCmp) (fz : Bool) (va vb : Value) : Exec Bool :=
  match idealSetp c va vb with
  | some r => r
  | none => coreSetp (setpI c fz) va vb

/-- The ideal-real outcome of `mul.f32` on source values; `none` where the rule declines. -/
@[expose] def idealMul (va vb : Value) : Option (Exec Value) :=
  bindRead (readEReal .f32 va) fun x => bindRead (readEReal .f32 vb) fun y =>
    (mulEReal x y).map fun r => pure (erealValue .f32 r)

/-- The ideal-real outcome of `sub.f32` on source values; `none` where the rule declines. -/
@[expose] def idealSub (va vb : Value) : Option (Exec Value) :=
  bindRead (readEReal .f32 va) fun x => bindRead (readEReal .f32 vb) fun y =>
    (addEReal x (-y)).map fun r => pure (erealValue .f32 r)

/-- The ideal-real outcome of `add.rn.f32x2` on source values; `none` where the rule declines in
a lane. -/
@[expose] def idealAdd2 (va vb : Value) : Option (Exec Value) :=
  bindRead (pairRead va) fun (x0, x1) => bindRead (pairRead vb) fun (y0, y1) =>
    match addEReal x0 y0, addEReal x1 y1 with
    | some r0, some r1 => some (pure (.pair (erealValue .f32 r0) (erealValue .f32 r1)))
    | _, _ => none

/-- **The outcome of `mul.f32`**: the ideal outcome, or the Core rule's where it declines. -/
@[expose, irreducible] def mulE (fz : Bool) (va vb : Value) : Exec Value :=
  match idealMul va vb with
  | some r => r
  | none => coreFloat (mulI fz) [va, vb]

/-- **The outcome of `sub.f32`**: the ideal outcome, or the Core rule's where it declines. -/
@[expose, irreducible] def subE (fz : Bool) (va vb : Value) : Exec Value :=
  match idealSub va vb with
  | some r => r
  | none => coreFloat (subI fz) [va, vb]

/-- **The outcome of `add.rn.f32x2`**: the ideal outcome, or the Core rule's where it declines. -/
@[expose, irreducible] def add2E (va vb : Value) : Exec Value :=
  match idealAdd2 va vb with
  | some r => r
  | none => coreFloat add2I [va, vb]

/-- The ideal-real outcome of `fma.rn.f32x2` on source values, as `execIdealFloat` computes it for
registers that hold them; `none` where the rule declines in a lane. -/
@[expose] def idealFma2 (va vb vc : Value) : Option (Exec Value) :=
  bindRead (pairRead va) fun (x0, x1) => bindRead (pairRead vb) fun (y0, y1) =>
    bindRead (pairRead vc) fun (z0, z1) =>
      match (mulEReal x0 y0).bind (addEReal · z0), (mulEReal x1 y1).bind (addEReal · z1) with
      | some r0, some r1 => some (pure (.pair (erealValue .f32 r0) (erealValue .f32 r1)))
      | _, _ => none

/-- **The outcome of `fma.rn.f32x2`**: the ideal outcome, or the Core rule's where the ideal rule
declines. -/
@[expose, irreducible] def fma2E (va vb vc : Value) : Exec Value :=
  match idealFma2 va vb vc with
  | some r => r
  | none => coreFloat fma2I [va, vb, vc]

/-- The exact power of two of a finite operand (ASM-APPROX), `none` where the operand is infinite
or NaN. -/
@[expose] def ex2Val (va : Value) : Option (Exec Value) :=
  bindRead (finiteVal va) fun x => some (pure (.float .f32 (Real.rpow 2 x)))

/-- **The outcome of an approximate power of two** read as its exact function: the exact value,
or the Core table's where the rule declines. -/
@[expose, irreducible] def ex2E (fz : Bool) (va : Value) : Exec Value :=
  match ex2Val va with
  | some r => r
  | none => coreFloat (ex2I fz) [va]

/-! ### Widths and readings of outcomes -/

/-- Every value of the outcome has four bytes. -/
@[expose] def Four (E : Exec Value) : Prop := ∀ v, E = .ok v → v.bytes = 4

theorem toValue_f32_bytes (x : FVal) : (x.toValue .f32).bytes = 4 := by
  rcases x with neg | q | neg | p
  · cases neg <;> rfl
  · rfl
  · rfl
  · cases p <;> rfl

theorem erealValue_f32_bytes (x : EReal) : (erealValue .f32 x).bytes = 4 := by
  unfold erealValue
  split_ifs <;> rfl

theorem erealValue_coe (fmt : FloatFmt) (x : ℝ) : erealValue fmt (x : EReal) = .float fmt x := by
  unfold erealValue
  rw [ite_eq_right (EReal.coe_ne_top x), ite_eq_right (EReal.coe_ne_bot x)]
  rfl

theorem okVal_bytes {E : Exec Value} (h : Four E) : (okVal (b32 0) E).bytes = 4 := by
  rcases hE : E with e | v
  · rfl
  · exact h v hE

theorem coreFloat_four {f : FloatInstr} (h1 : f.ty = ⟨.f32, 1⟩) (vs : List Value) :
    Four (coreFloat f vs) := by
  intro v hv
  simp only [coreFloat, h1, show List.range 1 = [0] from rfl, List.mapM_cons,
    List.mapM_nil, bind, Except.bind, pure, Except.pure] at hv
  generalize (List.mapM (m := Exec) _ vs : Exec (List FVal)) = M at hv
  rcases M with e | xs
  · cases hv
  dsimp only at hv
  generalize f.lane xs = o at hv
  rcases o with _ | (_ | v0) <;> simp [throw, throwThe, MonadExceptOf.throw] at hv
  subst hv; exact toValue_f32_bytes _

theorem bindRead_ok {α β : Type} {x : Option (Exec α)} {k : α → Option (Exec β)} {v : β}
    (h : bindRead x k = some (.ok v)) : ∃ a, x = some (.ok a) ∧ k a = some (.ok v) := by
  rcases x with _ | (e | a)
  · cases h
  · cases h
  · exact ⟨a, rfl, h⟩

theorem map_pure_ok {α : Type} {o : Option α} {F : α → Value} {v : Value}
    (h : o.map (fun r => (pure (F r) : Exec Value)) = some (.ok v)) : ∃ r, v = F r := by
  rcases o with _ | r
  · cases h
  · simp only [Option.map_some, Option.some.injEq, pure, Except.pure, Except.ok.injEq] at h
    exact ⟨r, h.symm⟩

/-- Every value of an `add.f32` outcome has four bytes. -/
theorem floatE_add_four (fz : Bool) (vs : List Value) : Four (floatE (addI fz) vs) := by
  intro v hv
  unfold floatE at hv
  split at hv
  · rename_i r hr
    subst hv
    rcases vs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [idealVal, throw, throwThe,
      MonadExceptOf.throw] at hr
    obtain ⟨x, -, hr⟩ := bindRead_ok hr
    obtain ⟨y, -, hr⟩ := bindRead_ok hr
    obtain ⟨r, rfl⟩ := map_pure_ok hr
    exact erealValue_f32_bytes r
  · exact coreFloat_four rfl vs v hv

/-- A maximum of two numbers as extended reals is the maximum of the numbers. -/
theorem coe_max {x y : ℝ} : max (x : EReal) (y : EReal) = ((max x y : ℝ) : EReal) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe h)]
  · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe h)]

/-- On operands that read as numbers the outcome is the number of their maximum. -/
theorem maxE_fin2 {va vb : Value} {x y : ℝ} (hx : valFloat .f32 va = .ok x)
    (hy : valFloat .f32 vb = .ok y) : maxE [va, vb] = .ok (.float .f32 (max x y)) := by
  unfold maxE
  simp only [idealMax, V5.Domain.readEReal_of_valFloat hx, V5.Domain.readEReal_of_valFloat hy,
    bindRead, coe_max, erealValue_coe .f32, pure, Except.pure]

theorem maxE_fin3 {va vb vc : Value} {x y z : ℝ} (hx : valFloat .f32 va = .ok x)
    (hy : valFloat .f32 vb = .ok y) (hz : valFloat .f32 vc = .ok z) :
    maxE [va, vb, vc] = .ok (.float .f32 (max (max x y) z)) := by
  unfold maxE
  simp only [idealMax, V5.Domain.readEReal_of_valFloat hx, V5.Domain.readEReal_of_valFloat hy,
    V5.Domain.readEReal_of_valFloat hz, bindRead, coe_max, erealValue_coe .f32, pure,
    Except.pure]

/-! ### Value maps -/

/-- The value of `r`: its first explicit value in `ex`, else its value in `base`. -/
@[expose] def valueEx (base : Nat → Value) (ex : List (Nat × Value)) (r : Nat) : Value :=
  (ex.lookup r).getD (base r)

@[simp] theorem valueEx_nil (base : Nat → Value) : valueEx base [] = base := rfl

/-- Every source word of the packs has four bytes. -/
@[expose] def packsOk (v : Nat → Value) (ps : List (Nat × Nat × Nat)) : Bool :=
  ps.all fun p => (v p.2.1).bytes == 4 && (v p.2.2).bytes == 4

/-- The packs' destinations with their joined pairs, the last pack first. -/
@[expose] def packVals (v : Nat → Value) : List (Nat × Nat × Nat) → List (Nat × Value)
  | [] => []
  | p :: ps => packVals v ps ++ [(p.1, joinValue (v p.2.1) (v p.2.2))]

/-- The register of a slot of a segment instance (the Flow library's `SegMatch.regOf`, a field
notation this Flow-free layer cannot add to `Assumption.SegMatch` without clashing with it). -/
abbrev segReg {σ : Type} [DecidableEq σ] (m : SegMatch σ) (s : σ) : Nat :=
  (m.reg.lookup s).getD 0

/-- The registers a two-lane instance writes with their values: the outputs, then the
constants a defining shape sets. -/
@[expose] def segVals {σ : Type} [DecidableEq σ] (m : SegMatch σ) (fn : ℝ → ℝ) (o₀ o₁ : σ)
    (x₀ x₁ : ℝ) : List (Nat × Value) :=
  [(segReg m o₀, .float .f32 (fn x₀)), (segReg m o₁, .float .f32 (fn x₁))] ++
    (if m.shape.defines then m.shape.consts.map fun p => (segReg m p.1, p.2) else [])

/-- The registers of `segVals`. -/
@[expose] def segKeys {σ : Type} [DecidableEq σ] (m : SegMatch σ) (o₀ o₁ : σ) : List Nat :=
  [segReg m o₀, segReg m o₁] ++
    (if m.shape.defines then m.shape.consts.map fun p => segReg m p.1 else [])

/-! ### Read runs -/

/-- One instruction of a read run. -/
inductive RItem where
  /-- `and.b32 d, a, k`. -/
  | andImm (d a : Nat) (k : Int)
  /-- `setp.cmp.ty32 p, a, k`. -/
  | setpImm (cmp : Cmp) (ty : IType) (p a : Nat) (k : Int)
  /-- `mov.b64 {lo, hi}, a`. -/
  | unpack (lo hi a : Nat)
  /-- `selp.f32 d, a, b, p`. -/
  | selp (d : Nat) (a b : Opnd) (p : Nat)
  /-- `max.f32 d, a, b` or `max.f32 d, a, b, c`. -/
  | fmax (d a b : Nat) (c : Option Nat)

/-- The register an operand names, if any. -/
@[expose] def opndRegs : Opnd → List Nat
  | .reg r => [r]
  | _ => []

/-- The bits of an integer value (`0` for any other). -/
@[expose] def bitsOf : Value → BitVec 64
  | .bits _ x => x
  | _ => 0

/-- Whether a value is an integer. -/
@[expose] def isBits : Value → Bool
  | .bits _ _ => true
  | _ => false

/-- The truth of a predicate value (`false` for any other). -/
@[expose] def predOf : Value → Bool
  | .pred b => b
  | _ => false

/-- Whether a value is a predicate. -/
@[expose] def isPred : Value → Bool
  | .pred _ => true
  | _ => false

/-- Whether an operand is a register or a `0f` constant. -/
@[expose] def isRegOrF32 : Opnd → Bool
  | .reg _ | .f32imm _ => true
  | _ => false

/-- The value of a register or `0f` operand. -/
@[expose] def opndVal (V : Nat → Value) : Opnd → Value
  | .reg r => V r
  | .f32imm b => .bits 32 (BitVec.ofNat 64 b)
  | _ => .pred false

namespace RItem

/-- The instruction. -/
@[expose] def op : RItem → Op
  | andImm d a k => .int ⟨.and, .int .b 32, false, [some d], [.reg a, .imm k]⟩
  | setpImm cmp ty p a k =>
    .int ⟨.setp cmp none, .int ty 32, false, [some p], [.reg a, .imm k]⟩
  | unpack lo hi a => .move ⟨.unpack, .int .b 64, [some lo, some hi], [.reg a]⟩
  | selp d a b p => .int ⟨.selp, .float .f32, false, [some d], [a, b, .reg p]⟩
  | fmax d a b c => maxOp d (a :: b :: c.toList)

/-- Whether the item is a `max.f32`, whose local rule the ideal-real assumption gives. -/
@[expose] def isMax : RItem → Bool
  | fmax .. => true
  | _ => false

/-- The source values of a `max.f32` item. -/
@[expose] def maxSrcs (V : Nat → Value) (a b : Nat) (c : Option Nat) : List Value :=
  V a :: V b :: c.toList.map V

/-- The registers the item reads. -/
@[expose] def reads : RItem → List Nat
  | andImm _ a _ => [a]
  | setpImm _ _ _ a _ => [a]
  | unpack _ _ a => [a]
  | selp _ a b p => p :: (opndRegs a ++ opndRegs b)
  | fmax _ a b c => a :: b :: c.toList

/-- The registers the item writes. -/
@[expose] def writes : RItem → List Nat
  | andImm d _ _ => [d]
  | setpImm _ _ p _ _ => [p]
  | unpack lo hi _ => [lo, hi]
  | selp d _ _ _ => [d]
  | fmax d _ _ _ => [d]

/-- The values the item writes, in the order it writes them. -/
@[expose] def vals (V : Nat → Value) : RItem → List (Nat × Value)
  | andImm d a k =>
    [(d, .bits 32 (truncBits 32 (bitsOf (V a)) &&& truncBits 32 (BitVec.ofInt 64 k)))]
  | setpImm cmp ty p a k =>
    [(p, .pred (compare cmp ty 32 (truncBits 32 (bitsOf (V a)))
      (truncBits 32 (BitVec.ofInt 64 k))))]
  | unpack lo hi a => [(lo, (splitValue 64 (V a)).1), (hi, (splitValue 64 (V a)).2)]
  | selp d a b p => [(d, opndVal V (if predOf (V p) then a else b))]
  | fmax d a b c => [(d, okVal (.bits 32 0) (maxE (maxSrcs V a b c)))]

/-- The requirement, decided. -/
@[expose] def req (V : Nat → Value) : RItem → Bool
  | andImm _ a _ => isBits (V a)
  | setpImm cmp ty p a k => isBits (V a) &&
      (IntInstr.rule ⟨.setp cmp none, .int ty 32, false, [some p], [.reg a, .imm k]⟩ ==
        some .threadInt)
  | unpack .. => true
  | selp _ a b p => isPred (V p) && isRegOrF32 (if predOf (V p) then a else b)
  | fmax .. => true

/-- The condition under which the instruction accepts its operands. -/
@[expose] def cond (V : Nat → Value) : RItem → Prop
  | andImm .. => True
  | setpImm .. => True
  | unpack _ _ a => (V a).bytes = 8 ∧ (splitValue 64 (V a)).1.bytes = 4 ∧
      (splitValue 64 (V a)).2.bytes = 4
  | selp _ a b p => (opndVal V (if predOf (V p) then a else b)).bytes = 4
  | fmax _ a b c => ∃ v, maxE (maxSrcs V a b c) = .ok v

/-- The values after the item. -/
@[expose] def upd (V : Nat → Value) (it : RItem) : Nat → Value :=
  (it.vals V).foldl (fun (V : Nat → Value) (p : Nat × Value) => Function.update V p.1 p.2) V

/-- The state after the item. -/
@[expose] def post (V : Nat → Value) (it : RItem) (t : TState) : TState :=
  PTX.next ((it.vals V).foldl (fun t p => setReg t p.1 p.2) t)

/-- The item's instruction is at `pc`. -/
@[expose] def codeB (K : Kernel) (pc : Nat) : RItem → Bool
  | andImm d a k => match K.code[pc]? with
    | some ⟨none, .int ⟨.and, .int .b 32, false, [some d'], [.reg a', .imm k']⟩⟩ =>
      d == d' && a == a' && k == k'
    | _ => false
  | setpImm cmp ty p a k => match K.code[pc]? with
    | some ⟨none, .int ⟨.setp cmp' none, .int ty' 32, false, [some p'],
        [.reg a', .imm k']⟩⟩ =>
      cmp == cmp' && ty == ty' && p == p' && a == a' && k == k'
    | _ => false
  | unpack lo hi a => match K.code[pc]? with
    | some ⟨none, .move ⟨.unpack, .int .b 64, [some lo', some hi'], [.reg a']⟩⟩ =>
      lo == lo' && hi == hi' && a == a'
    | _ => false
  | selp d a b p => match K.code[pc]? with
    | some ⟨none, .int ⟨.selp, .float .f32, false, [some d'], [a', b', .reg p']⟩⟩ =>
      d == d' && a == a' && b == b' && p == p'
    | _ => false
  | fmax d a b none => match K.code[pc]? with
    | some ⟨none, (.float {
        op := .max, ty := FTy.mk .f32 1, srcTys := [], cmpTy := none, rnd := none,
        mode := .ieee, ftz := false, sat := false, relu := false, oob := false, nanMod := false,
        xorsign := false, absMod := false, dsts := [some d'], srcs := [.reg a', .reg b'] })⟩ =>
      d == d' && a == a' && b == b'
    | _ => false
  | fmax d a b (some c) => match K.code[pc]? with
    | some ⟨none, (.float {
        op := .max, ty := FTy.mk .f32 1, srcTys := [], cmpTy := none, rnd := none,
        mode := .ieee, ftz := false, sat := false, relu := false, oob := false, nanMod := false,
        xorsign := false, absMod := false, dsts := [some d'],
        srcs := [.reg a', .reg b', .reg c'] })⟩ =>
      d == d' && a == a' && b == b' && c == c'
    | _ => false

end RItem

/-- The condition of a run: each item's, on the values before it. -/
@[expose] def rCond (V : Nat → Value) : List RItem → Prop
  | [] => True
  | it :: its => it.cond V ∧ rCond (it.upd V) its

/-- The requirements of a run, decided. -/
@[expose] def rReq (V : Nat → Value) : List RItem → Bool
  | [] => true
  | it :: its => it.req V && rReq (it.upd V) its

/-- The values after a run. -/
@[expose] def rFinal (V : Nat → Value) : List RItem → Nat → Value
  | [] => V
  | it :: its => rFinal (it.upd V) its

/-- No assumption of `A` takes a local rule for any item's instruction other than a `max.f32`:
at every state the local step of such an item is the Core rule's. -/
@[expose] def NoItemRule (A : List Assumption) (items : List RItem) : Prop :=
  ∀ it ∈ items, it.isMax = false →
    ∀ (L : Launch) (g : Nat) (t : TState), ∀ a ∈ A, a.localRule L g t it.op = none

/-- No item's instruction reads a special register whose value changes while the thread runs. -/
@[expose] def rVaryingB : List RItem → Bool
  | [] => true
  | it :: its => (it.op.varyingSregs == []) && rVaryingB its

/-- Each item reads registers of `dom` or written before it. -/
@[expose] def rReadsB (dom : List Nat) : List RItem → Bool
  | [] => true
  | it :: its => it.reads.all (· ∈ dom) && rReadsB (it.writes ++ dom) its

/-- The items' instructions follow each other from `pc`. -/
@[expose] def rCodeB (K : Kernel) : Nat → List RItem → Bool
  | _, [] => true
  | pc, it :: its => it.codeB K pc && rCodeB K (pc + 1) its

/-- The registers a run writes. -/
@[expose] def rWrites (items : List RItem) : List Nat := items.flatMap RItem.writes

/-! ### Outcome runs -/

/-- One instruction of an outcome run. -/
inductive OItem where
  /-- `mov.b32 d, 0f…` with the bits `b`. -/
  | movImm (d b : Nat)
  /-- `mov.b32 d, a`. -/
  | mov (d a : Nat)
  /-- `mov.b64 d, {a, b}`. -/
  | pack (d a b : Nat)
  /-- `mov.b64 {lo, hi}, a`. -/
  | unpack (lo hi a : Nat)
  /-- `fma.rn.f32x2 d, a, b, c`. -/
  | fma2 (d a b c : Nat)
  /-- `add.rn.f32x2 d, a, b`. -/
  | add2 (d a b : Nat)
  /-- `ex2.approx{.ftz}.f32 d, a`. -/
  | ex2 (fz : Bool) (d a : Nat)
  /-- `cvt.rn.f16x2.f32 d, a, b`. -/
  | cvt (d a b : Nat)
  /-- `mul{.ftz}.f32 d, a, b`. -/
  | mul (fz : Bool) (d a b : Nat)
  /-- `sub{.ftz}.f32 d, a, b`. -/
  | sub (fz : Bool) (d a b : Nat)
  /-- `add{.ftz}.f32 d, a, b`. -/
  | add (fz : Bool) (d a b : Nat)
  /-- `selp.f32 d, a, b, p`. -/
  | selp (d : Nat) (a b : Opnd) (p : Nat)
  /-- `setp.c{.ftz}.f32 p, a, 0f…` with the bits `k`. -/
  | setp (c : FCmp) (fz : Bool) (p a k : Nat)

/-- The floating form a comparison against the `0f` constant `k` has. -/
@[expose] def setpForm (k : Nat) : FloatForm :=
  if isInfConst (.f32imm k) then .setpInf .f32 else .setp .f32

namespace OItem

/-- The instruction. -/
@[expose] def op : OItem → Op
  | movImm d b => .move ⟨.scalar, .int .b 32, [some d], [.f32imm b]⟩
  | mov d a => .move ⟨.scalar, .int .b 32, [some d], [.reg a]⟩
  | pack d a b => .move ⟨.pack, .int .b 64, [some d], [.reg a, .reg b]⟩
  | unpack lo hi a => .move ⟨.unpack, .int .b 64, [some lo, some hi], [.reg a]⟩
  | fma2 d a b c => .float { fma2I with dsts := [some d], srcs := [.reg a, .reg b, .reg c] }
  | add2 d a b => .float { add2I with dsts := [some d], srcs := [.reg a, .reg b] }
  | ex2 fz d a => .float { ex2I fz with dsts := [some d], srcs := [.reg a] }
  | cvt d a b => .cvt (V5.Domain.cvtPairInstr d a b)
  | mul fz d a b => .float { mulI fz with dsts := [some d], srcs := [.reg a, .reg b] }
  | sub fz d a b => .float { subI fz with dsts := [some d], srcs := [.reg a, .reg b] }
  | add fz d a b => .float { addI fz with dsts := [some d], srcs := [.reg a, .reg b] }
  | selp d a b p => .int ⟨.selp, .float .f32, false, [some d], [a, b, .reg p]⟩
  | setp c fz p a k => .float { setpI c fz with dsts := [some p], srcs := [.reg a, .f32imm k] }

/-- The registers the item reads. -/
@[expose] def reads : OItem → List Nat
  | movImm .. => []
  | mov _ a => [a]
  | pack _ a b => [a, b]
  | unpack _ _ a => [a]
  | fma2 _ a b c => [a, b, c]
  | add2 _ a b => [a, b]
  | ex2 _ _ a => [a]
  | cvt _ a b => [a, b]
  | mul _ _ a b => [a, b]
  | sub _ _ a b => [a, b]
  | add _ _ a b => [a, b]
  | selp _ a b p => p :: (opndRegs a ++ opndRegs b)
  | setp _ _ _ a _ => [a]

/-- The registers the item writes. -/
@[expose] def writes : OItem → List Nat
  | movImm d _ => [d]
  | mov d _ => [d]
  | pack d .. => [d]
  | unpack lo hi _ => [lo, hi]
  | fma2 d .. => [d]
  | add2 d .. => [d]
  | ex2 _ d _ => [d]
  | cvt d .. => [d]
  | mul _ d .. => [d]
  | sub _ d .. => [d]
  | add _ d .. => [d]
  | selp d .. => [d]
  | setp _ _ p .. => [p]

/-- The values the item writes, in the order it writes them. -/
@[expose] def vals (V : Nat → Value) : OItem → List (Nat × Value)
  | movImm d b => [(d, .bits 32 (BitVec.ofNat 64 b))]
  | mov d a => [(d, V a)]
  | pack d a b => [(d, joinValue (V a) (V b))]
  | unpack lo hi a => [(lo, (splitValue 64 (V a)).1), (hi, (splitValue 64 (V a)).2)]
  | fma2 d a b c => [(d, okVal (.bits 64 0) (fma2E (V a) (V b) (V c)))]
  | add2 d a b => [(d, okVal (.bits 64 0) (add2E (V a) (V b)))]
  | ex2 fz d a => [(d, okVal (.bits 32 0) (ex2E fz (V a)))]
  | cvt d a b => [(d, okVal (.bits 32 0) (V5.Domain.cvtPairE (V a) (V b)))]
  | mul fz d a b => [(d, okVal (.bits 32 0) (mulE fz (V a) (V b)))]
  | sub fz d a b => [(d, okVal (.bits 32 0) (subE fz (V a) (V b)))]
  | add fz d a b => [(d, okVal (.bits 32 0) (floatE (addI fz) [V a, V b]))]
  | selp d a b p => [(d, if predOf (V p) then opndVal V a else opndVal V b)]
  | setp c fz p a k => [(p, .pred (okPred (setpE c fz (V a) (.bits 32 (BitVec.ofNat 64 k)))))]

/-- The requirement, decided. -/
@[expose] def req (V : Nat → Value) : OItem → Bool
  | selp _ a b p => isPred (V p) && (isRegOrF32 a && isRegOrF32 b)
  | setp c .. => (fcmpBase c).isSome
  | _ => true

/-- The condition under which the instruction accepts its operands. -/
@[expose] def cond (V : Nat → Value) : OItem → Prop
  | movImm .. => True
  | mov _ a => (V a).bytes = 4
  | pack _ a b => (V a).bytes = 4 ∧ (V b).bytes = 4
  | unpack _ _ a => (V a).bytes = 8 ∧ (splitValue 64 (V a)).1.bytes = 4 ∧
      (splitValue 64 (V a)).2.bytes = 4
  | fma2 _ a b c => ∃ v, fma2E (V a) (V b) (V c) = .ok v
  | add2 _ a b => ∃ v, add2E (V a) (V b) = .ok v
  | ex2 fz _ a => ∃ v, ex2E fz (V a) = .ok v
  | cvt _ a b => ∃ v, V5.Domain.cvtPairE (V a) (V b) = .ok v
  | mul fz _ a b => ∃ v, mulE fz (V a) (V b) = .ok v
  | sub fz _ a b => ∃ v, subE fz (V a) (V b) = .ok v
  | add fz _ a b => ∃ v, floatE (addI fz) [V a, V b] = .ok v
  | selp _ a b p => (if predOf (V p) then opndVal V a else opndVal V b).bytes = 4
  | setp c fz _ a k => ∃ r, setpE c fz (V a) (.bits 32 (BitVec.ofNat 64 k)) = .ok r

/-- What the assumptions do with the item's instruction at a state: the ideal (or approximate)
reading of its floating form, with the declines left to the Core rule, or no local rule for a
move or a selection. -/
@[expose] def Rule (A : List Assumption) (L : Launch) (g : Nat) (t : TState) : OItem → Prop
  | fma2 .. => IdealAt A .fmaRnF32x2 L g t ∧ V5.Step.DeclineAt A .fmaRnF32x2 L g t
  | add2 .. => IdealAt A .addRnF32x2 L g t ∧ V5.Step.DeclineAt A .addRnF32x2 L g t
  | ex2 .. => V5.Step.ApproxAt A (.ex2 .f32) L g t ∧ V5.Step.ApproxDeclineAt A (.ex2 .f32) L g t
  | cvt .. => IdealAt A .cvtRnF16x2F32 L g t ∧ V5.Step.DeclineAt A .cvtRnF16x2F32 L g t
  | mul .. => IdealAt A (.mul .f32) L g t ∧ V5.Step.DeclineAt A (.mul .f32) L g t
  | sub .. => IdealAt A (.subRn .f32) L g t ∧ V5.Step.DeclineAt A (.subRn .f32) L g t
  | add .. => IdealAt A (.add .f32) L g t ∧ V5.Step.DeclineAt A (.add .f32) L g t
  | setp _ _ _ _ k => IdealAt A (setpForm k) L g t ∧ V5.Step.DeclineAt A (setpForm k) L g t
  | movImm d b => ∀ a ∈ A, a.localRule L g t (movImm d b).op = none
  | mov d a => ∀ a' ∈ A, a'.localRule L g t (mov d a).op = none
  | pack d a b => ∀ a' ∈ A, a'.localRule L g t (pack d a b).op = none
  | unpack lo hi a => ∀ a' ∈ A, a'.localRule L g t (unpack lo hi a).op = none
  | selp d a b p => ∀ a' ∈ A, a'.localRule L g t (selp d a b p).op = none

/-- The values after the item. -/
@[expose] def upd (V : Nat → Value) (it : OItem) : Nat → Value :=
  (it.vals V).foldl (fun (V : Nat → Value) (p : Nat × Value) => Function.update V p.1 p.2) V

/-- The state after the item. -/
@[expose] def post (V : Nat → Value) (it : OItem) (t : TState) : TState :=
  PTX.next ((it.vals V).foldl (fun t p => setReg t p.1 p.2) t)

/-- The instruction `op` is at `pc` (`i` the code at `pc`). -/
@[expose] def instrB : Option Instr → Op → Bool
  | some ⟨none, .float f⟩, .float f' => decide (f = f')
  | some ⟨none, .move m⟩, .move m' => decide (m = m')
  | some ⟨none, .int i⟩, .int i' => decide (i = i')
  | some ⟨none, .cvt c⟩, .cvt c' => decide (c = c')
  | _, _ => false

/-- The item's instruction is at `pc`. -/
@[expose] def codeB (K : Kernel) (pc : Nat) (it : OItem) : Bool := instrB K.code[pc]? it.op

/-- The item's instruction is local (no operand is a special register that changes while the
thread runs). -/
@[expose] def localB (it : OItem) : Bool := it.op.isLocal

end OItem

/-- An item of a run: an `OItem`, or (`fn`) a local instruction `op` writing `d` from the
registers `srcs` whose outcome on their values the assumptions give as `f`. -/
inductive XItem where
  | base (it : OItem)
  | fn (op : Op) (d : Nat) (srcs : List Nat) (f : List Value → Exec Value)

namespace XItem

/-- The instruction. -/
@[expose] def op : XItem → Op
  | base it => it.op
  | fn op .. => op

/-- The registers the item reads. -/
@[expose] def reads : XItem → List Nat
  | base it => it.reads
  | fn _ _ srcs _ => srcs

/-- The registers the item writes. -/
@[expose] def writes : XItem → List Nat
  | base it => it.writes
  | fn _ d .. => [d]

/-- The values the item writes. -/
@[expose] def vals (V : Nat → Value) : XItem → List (Nat × Value)
  | base it => it.vals V
  | fn _ d srcs f => [(d, okVal (.bits 32 0) (f (srcs.map V)))]

/-- The requirement, decided. -/
@[expose] def req (V : Nat → Value) : XItem → Bool
  | base it => it.req V
  | fn .. => true

/-- The condition under which the instruction accepts its operands. -/
@[expose] def cond (V : Nat → Value) : XItem → Prop
  | base it => it.cond V
  | fn _ _ srcs f => ∃ v, f (srcs.map V) = .ok v

/-- What the assumptions do with the item's instruction at a state: `OItem.Rule`, or for `fn`
the outcome function on any values of its sources. -/
@[expose] def Rule (A : List Assumption) (L : Launch) (g : Nat) (t : TState) : XItem → Prop
  | base it => it.Rule A L g t
  | fn op d srcs f => ∀ W : Nat → Value, (∀ r ∈ srcs, t.regs r = some (W r)) →
      execLocalA A L g t op = (f (srcs.map W)).map fun v => PTX.next (setReg t d v)

/-- The values after the item. -/
@[expose] def upd (V : Nat → Value) (it : XItem) : Nat → Value :=
  (it.vals V).foldl (fun (V : Nat → Value) (p : Nat × Value) => Function.update V p.1 p.2) V

/-- The state after the item. -/
@[expose] def post (V : Nat → Value) (it : XItem) (t : TState) : TState :=
  PTX.next ((it.vals V).foldl (fun t p => setReg t p.1 p.2) t)

/-- The item's instruction is at `pc`. -/
@[expose] def codeB (K : Kernel) (pc : Nat) (it : XItem) : Bool := OItem.instrB K.code[pc]? it.op

/-- The item's instruction is local. -/
@[expose] def localB (it : XItem) : Bool := it.op.isLocal

end XItem

/-- The condition of a run: each item's, on the values before it. -/
@[expose] def oCond (V : Nat → Value) : List OItem → Prop
  | [] => True
  | it :: its => it.cond V ∧ oCond (it.upd V) its

/-- The requirements of a run, decided. -/
@[expose] def oReq (V : Nat → Value) : List OItem → Bool
  | [] => true
  | it :: its => it.req V && oReq (it.upd V) its

/-- The values after a run. -/
@[expose] def oFinal (V : Nat → Value) : List OItem → Nat → Value
  | [] => V
  | it :: its => oFinal (it.upd V) its

/-- Each item reads registers of `dom` or written before it. -/
@[expose] def oReadsB (dom : List Nat) : List OItem → Bool
  | [] => true
  | it :: its => it.reads.all (· ∈ dom) && oReadsB (it.writes ++ dom) its

/-- The items' instructions follow each other from `pc`. -/
@[expose] def oCodeB (K : Kernel) : Nat → List OItem → Bool
  | _, [] => true
  | pc, it :: its => it.codeB K pc && oCodeB K (pc + 1) its

/-- Every item's instruction is local. -/
@[expose] def oLocalB : List OItem → Bool
  | [] => true
  | it :: its => it.localB && oLocalB its

/-- The registers a run writes. -/
@[expose] def oWrites (items : List OItem) : List Nat := items.flatMap OItem.writes

/-- At each item's `pc` no assumption takes a segment, and the assumptions do with the item's
instruction what `OItem.Rule` says. -/
@[expose] def ORules (A : List Assumption) (L : Launch) (g : Nat) : Nat → List OItem → Prop
  | _, [] => True
  | pc, it :: its => (SegFreePc A pc ∧ ∀ s : TState, s.pc = pc → it.Rule A L g s) ∧
      ORules A L g (pc + 1) its

/-- The condition of a run of `XItem`s. -/
@[expose] def xCond (V : Nat → Value) : List XItem → Prop
  | [] => True
  | it :: its => it.cond V ∧ xCond (it.upd V) its

/-- The requirements of a run of `XItem`s, decided. -/
@[expose] def xReq (V : Nat → Value) : List XItem → Bool
  | [] => true
  | it :: its => it.req V && xReq (it.upd V) its

/-- The values after a run of `XItem`s. -/
@[expose] def xFinal (V : Nat → Value) : List XItem → Nat → Value
  | [] => V
  | it :: its => xFinal (it.upd V) its

/-- Each `XItem` reads registers of `dom` or written before it. -/
@[expose] def xReadsB (dom : List Nat) : List XItem → Bool
  | [] => true
  | it :: its => it.reads.all (· ∈ dom) && xReadsB (it.writes ++ dom) its

/-- The `XItem`s' instructions follow each other from `pc`. -/
@[expose] def xCodeB (K : Kernel) : Nat → List XItem → Bool
  | _, [] => true
  | pc, it :: its => it.codeB K pc && xCodeB K (pc + 1) its

/-- Every `XItem`'s instruction is local. -/
@[expose] def xLocalB : List XItem → Bool
  | [] => true
  | it :: its => it.localB && xLocalB its

/-- The registers a run of `XItem`s writes. -/
@[expose] def xWrites (items : List XItem) : List Nat := items.flatMap XItem.writes

/-- `ORules` for a run of `XItem`s. -/
@[expose] def XRules (A : List Assumption) (L : Launch) (g : Nat) : Nat → List XItem → Prop
  | _, [] => True
  | pc, it :: its => (SegFreePc A pc ∧ ∀ s : TState, s.pc = pc → it.Rule A L g s) ∧
      XRules A L g (pc + 1) its

/-! ### Unfolding equations of the runs -/

@[simp] theorem rCond_nil (V : Nat → Value) : rCond V [] = True := rfl
@[simp] theorem rCond_cons (V : Nat → Value) (it : RItem) (its : List RItem) :
    rCond V (it :: its) = (it.cond V ∧ rCond (it.upd V) its) := rfl
@[simp] theorem rFinal_nil (V : Nat → Value) : rFinal V [] = V := rfl
@[simp] theorem rFinal_cons (V : Nat → Value) (it : RItem) (its : List RItem) :
    rFinal V (it :: its) = rFinal (it.upd V) its := rfl
@[simp] theorem oCond_nil (V : Nat → Value) : oCond V [] = True := rfl
@[simp] theorem oCond_cons (V : Nat → Value) (it : OItem) (its : List OItem) :
    oCond V (it :: its) = (it.cond V ∧ oCond (it.upd V) its) := rfl
@[simp] theorem oFinal_nil (V : Nat → Value) : oFinal V [] = V := rfl
@[simp] theorem oFinal_cons (V : Nat → Value) (it : OItem) (its : List OItem) :
    oFinal V (it :: its) = oFinal (it.upd V) its := rfl
@[simp] theorem xCond_nil (V : Nat → Value) : xCond V [] = True := rfl
@[simp] theorem xCond_cons (V : Nat → Value) (it : XItem) (its : List XItem) :
    xCond V (it :: its) = (it.cond V ∧ xCond (it.upd V) its) := rfl
@[simp] theorem xFinal_nil (V : Nat → Value) : xFinal V [] = V := rfl
@[simp] theorem xFinal_cons (V : Nat → Value) (it : XItem) (its : List XItem) :
    xFinal V (it :: its) = xFinal (it.upd V) its := rfl

end
end PTX.Kernels.FlashAttn4Fwd.Proof

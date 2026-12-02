-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Domain.Ops
public import Lemmas.V5.Step.OutRun
public import Lemmas.Exec.Assumption.Facts
public import Kernels.TmlFa4Fwd.Assumptions

public section

/-! # Value primitives of the softmax floating code (`Ref/SoftOps.lean`)

Definitions only (no code tables, no Cert shards), so that the role definitions can state
register values with them. Ported from FA4's `Ref/ValueOps.lean` (V5, Flow-free) and adapted to
TmlFa4Fwd's assumptions (`Assumptions.all`):

* **Outcomes** of an instruction on source values (`maxE`, `setpE`, `mulE`, `subE`, `floatE`,
  `add2E`, `fma2E`, `ex2E`, `negE`; the conversions `widenE` (`cvt.f32.bf16`, the
  `bf16Convert` widening reading) and `cvtPE` (`cvt.rn.bf16x2.f32`, the `bf16Convert` pair
  reading: the first source in the high half)): the assumption's reading, or the Core rule's
  where it declines, a fault exactly where the instruction faults.
* **Items** (`Item`): one instruction of a straight-line run, with the values it writes
  (`Item.out`, `Item.vals`, `Item.upd`); `opq ws` is an instruction whose values are not
  followed (it writes only registers of `ws`).
* **Pieces** (`Piece`): a run of items, a software `exp2` instance (`swExp2`), an unconditional
  branch; their values (`Piece.apply`) and chains (`chainV`, `chainDom`, `chainStop`).

The execution side (soundness under `Assumptions.all`) is `Ref/SoftOpsRun.lean`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open PTX PTX.Proof PTX.Assumption PTX.V5.Core

noncomputable section

/-! ## Outcomes and their values -/

/-- The value of an outcome, `dflt` where it faults. -/
@[expose] def okVal (dflt : Value) : Exec Value → Value
  | .ok v => v
  | .error _ => dflt

@[simp] theorem okVal_ok (dflt v : Value) : okVal dflt (.ok v) = v := rfl

@[simp] theorem okVal_error (dflt : Value) (f : Fault) : okVal dflt (.error f) = dflt := rfl

/-- The truth of a comparison outcome (`false` where it faults). -/
@[expose] def okPred : Exec Bool → Bool
  | .ok b => b
  | .error _ => false

/-- The real an `f32` operand reads as (`0` if it does not read). -/
@[expose] def rd32 (v : Value) : ℝ := (valFloat .f32 v).toOption.getD 0

/-- The value the Core rule (THREAD-FLOAT) writes for a one-destination floating instruction `f`
that is no comparison, from the values `vs` of its sources. -/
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

/-- `add.f32` (no rounding modifier). -/
abbrev addI : FloatInstr := { op := .add, ty := ⟨.f32, 1⟩, dsts := [], srcs := [] }

/-- `mul.f32`. -/
abbrev mulI : FloatInstr := { op := .mul, ty := ⟨.f32, 1⟩, dsts := [], srcs := [] }

/-- `sub.f32`. -/
abbrev subI : FloatInstr := { op := .sub, ty := ⟨.f32, 1⟩, dsts := [], srcs := [] }

/-- `neg.f32`. -/
abbrev negI : FloatInstr := { op := .neg, ty := ⟨.f32, 1⟩, dsts := [], srcs := [] }

/-- `max.f32`. -/
abbrev maxI : FloatInstr := { op := .max, ty := ⟨.f32, 1⟩, dsts := [], srcs := [] }

/-- `setp.c.f32` with one destination and no Boolean operation. -/
abbrev setpI (c : FCmp) : FloatInstr :=
  { op := .setp c none, ty := ⟨.f32, 1⟩, dsts := [], srcs := [] }

/-- `add.rn.f32x2`. -/
abbrev add2I : FloatInstr :=
  { op := .add, ty := ⟨.f32, 2⟩, rnd := some .rn, dsts := [], srcs := [] }

/-- `fma.rn.f32x2`. -/
abbrev fma2I : FloatInstr :=
  { op := .fma, ty := ⟨.f32, 2⟩, rnd := some .rn, dsts := [], srcs := [] }

/-- `ex2.approx{.ftz}.f32`. -/
abbrev ex2I (fz : Bool) : FloatInstr :=
  { op := .ex2, ty := ⟨.f32, 1⟩, mode := .approx, ftz := fz, dsts := [], srcs := [] }

/-- `cvt.f32.bf16 d, a`. -/
abbrev widenC (d a : Nat) : CvtInstr :=
  { dst := .float .f32, src := .float .bf16, rnd := none, d := d, srcs := [.reg a] }

/-- `cvt.rn.bf16x2.f32 d, a, b`. -/
abbrev cvtPC (d a b : Nat) : CvtInstr :=
  { dst := .packed (.float .bf16) 2, src := .float .f32, rnd := some .rn, d := d,
    srcs := [.reg a, .reg b] }

/-- The two `.f32` elements of a pair value in the extended reals, as the ideal rule reads the
register that holds it. -/
@[expose] def pairRead (v : Value) : Option (Exec (EReal × EReal)) :=
  match Assumption.readEReal .f32 (splitValue 64 v).1,
    Assumption.readEReal .f32 (splitValue 64 v).2 with
  | some (.ok x0), some (.ok x1) => some (pure (x0, x1))
  | some (.error e), _ => some (.error e)
  | some (.ok _), some (.error e) => some (.error e)
  | _, _ => none

/-- A finite operand of format `fmt` as a real; `none` for an infinite or NaN one. -/
@[expose] def finiteVal (fmt : FloatFmt) (v : Value) : Option (Exec ℝ) :=
  bindRead (readEReal fmt v) fun x => if x = ⊤ ∨ x = ⊥ then none else some (pure x.toReal)

/-- The ideal-real outcome of `add.f32`. -/
@[expose] def idealAdd (va vb : Value) : Option (Exec Value) :=
  bindRead (readEReal .f32 va) fun x => bindRead (readEReal .f32 vb) fun y =>
    (addEReal x y).map fun r => pure (erealValue .f32 r)

/-- **The outcome of `add.f32`**. -/
@[expose, irreducible] def addE (va vb : Value) : Exec Value :=
  match idealAdd va vb with
  | some r => r
  | none => coreFloat addI [va, vb]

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

/-- The ideal-real outcome of the comparison `c`. -/
@[expose] def idealSetp (c : FCmp) (va vb : Value) : Option (Exec Bool) :=
  match fcmpBase c with
  | some cmp => bindRead (readEReal .f32 va) fun x => bindRead (readEReal .f32 vb) fun y =>
      some (pure (erealCompare cmp x y))
  | none => some (throw .noRule)

/-- **The outcome of a comparison**. -/
@[expose, irreducible] def setpE (c : FCmp) (va vb : Value) : Exec Bool :=
  match idealSetp c va vb with
  | some r => r
  | none => coreSetp (setpI c) va vb

/-- The ideal-real outcome of `mul.f32`. -/
@[expose] def idealMul (va vb : Value) : Option (Exec Value) :=
  bindRead (readEReal .f32 va) fun x => bindRead (readEReal .f32 vb) fun y =>
    (mulEReal x y).map fun r => pure (erealValue .f32 r)

/-- The ideal-real outcome of `sub.f32`. -/
@[expose] def idealSub (va vb : Value) : Option (Exec Value) :=
  bindRead (readEReal .f32 va) fun x => bindRead (readEReal .f32 vb) fun y =>
    (addEReal x (-y)).map fun r => pure (erealValue .f32 r)

/-- The ideal-real outcome of `add.rn.f32x2`. -/
@[expose] def idealAdd2 (va vb : Value) : Option (Exec Value) :=
  bindRead (pairRead va) fun (x0, x1) => bindRead (pairRead vb) fun (y0, y1) =>
    match addEReal x0 y0, addEReal x1 y1 with
    | some r0, some r1 => some (pure (.pair (erealValue .f32 r0) (erealValue .f32 r1)))
    | _, _ => none

/-- **The outcome of `mul.f32`**. -/
@[expose, irreducible] def mulE (va vb : Value) : Exec Value :=
  match idealMul va vb with
  | some r => r
  | none => coreFloat mulI [va, vb]

/-- **The outcome of `sub.f32`**. -/
@[expose, irreducible] def subE (va vb : Value) : Exec Value :=
  match idealSub va vb with
  | some r => r
  | none => coreFloat subI [va, vb]

/-- **The outcome of `neg.f32`** (the Core rule: no assumption reads it). -/
@[expose] def negE (va : Value) : Exec Value := coreFloat negI [va]

/-- **The outcome of `add.rn.f32x2`**. -/
@[expose, irreducible] def add2E (va vb : Value) : Exec Value :=
  match idealAdd2 va vb with
  | some r => r
  | none => coreFloat add2I [va, vb]

/-- The ideal-real outcome of `fma.rn.f32x2`. -/
@[expose] def idealFma2 (va vb vc : Value) : Option (Exec Value) :=
  bindRead (pairRead va) fun (x0, x1) => bindRead (pairRead vb) fun (y0, y1) =>
    bindRead (pairRead vc) fun (z0, z1) =>
      match (mulEReal x0 y0).bind (addEReal · z0), (mulEReal x1 y1).bind (addEReal · z1) with
      | some r0, some r1 => some (pure (.pair (erealValue .f32 r0) (erealValue .f32 r1)))
      | _, _ => none

/-- **The outcome of `fma.rn.f32x2`**. -/
@[expose, irreducible] def fma2E (va vb vc : Value) : Exec Value :=
  match idealFma2 va vb vc with
  | some r => r
  | none => coreFloat fma2I [va, vb, vc]

/-- The exact power of two of a finite operand, `none` where it is infinite or NaN. -/
@[expose] def ex2Val (va : Value) : Option (Exec Value) :=
  bindRead (finiteVal .f32 va) fun x => some (pure (.float .f32 (Real.rpow 2 x)))

/-- **The outcome of `ex2.approx{.ftz}.f32`** read as its exact function. -/
@[expose, irreducible] def ex2E (fz : Bool) (va : Value) : Exec Value :=
  match ex2Val va with
  | some r => r
  | none => coreFloat (ex2I fz) [va]

/-- The value the Core rule of `cvt.f32.bf16` writes. -/
@[expose] def coreWiden (va : Value) : Exec Value := do
  let x ← classify .bf16 va
  let y ← widenElem (widenC 0 0) (.f32) FloatFmt.f32.layout false x
  pure (y.toValue .f32)

/-- **The outcome of `cvt.f32.bf16`** at a widening site of `bf16Convert`: a finite BF16
payload as itself, else the Core rule (the masked pattern widens to `-∞`). -/
@[expose, irreducible] def widenE (va : Value) : Exec Value :=
  match finiteVal .bf16 va with
  | some r => r.map fun x => .float .f32 x
  | none => coreWiden va

/-- The pair the Core rule of `cvt.rn.bf16x2.f32 d, a, b` writes. -/
@[expose] def coreCvtP (va vb : Value) : Exec Value := do
  let xa ← classify .f32 va
  let xb ← classify .f32 vb
  let hi ← cvtNum (cvtPC 0 0 0) .bf16 FloatFmt.bf16.layout .rn false 1 xa
  let lo ← cvtNum (cvtPC 0 0 0) .bf16 FloatFmt.bf16.layout .rn false 1 xb
  pure (.pair (lo.toValue .bf16) (hi.toValue .bf16))

/-- **The outcome of `cvt.rn.bf16x2.f32 d, a, b`** at a probability-pack site of
`bf16Convert`: two finite reals as the pair with `b` low and `a` high, else the Core rule. -/
@[expose, irreducible] def cvtPE (va vb : Value) : Exec Value :=
  match bindRead (finiteVal .f32 va) fun x => bindRead (finiteVal .f32 vb) fun y =>
      some (pure (Value.pair (.float .bf16 y) (.float .bf16 x))) with
  | some r => r
  | none => coreCvtP va vb

/-- The real lane result of the software `exp2` on a register value (`0` where it faults). -/
@[expose] def swLane (v : Value) : ℝ :=
  match Assumptions.swExp2Lane v with
  | .ok x => x
  | .error _ => 0

/-! ## Operand helpers -/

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

/-- The 32-bit word a register or integer operand reads as (`0` for any other). -/
@[expose] def opBits (V : Nat → Value) : Opnd → BitVec 64
  | .reg r => truncBits 32 (bitsOf (V r))
  | .imm k => truncBits 32 (BitVec.ofInt 64 k)
  | _ => 0

/-- Whether an operand is a register holding bits or an integer constant. -/
@[expose] def bitsOpnd (V : Nat → Value) : Opnd → Bool
  | .reg r => isBits (V r)
  | .imm _ => true
  | _ => false

/-- The 32-bit result of a two-operand integer instruction (as `execInt` computes it on words
`x`, `y`; `signed` for an `.s32` type). -/
@[expose] def ibinVal (op : IntOp) (signed : Bool) (x y : BitVec 64) : BitVec 64 :=
  match op with
  | .add => truncBits 32 (x + y)
  | .sub => truncBits 32 (x - y)
  | .and => x &&& y
  | .or => x ||| y
  | .xor => x ^^^ y
  | .min false => if compare .lt (if signed then .s else .u) 32 x y then x else y
  | .max false => if compare .gt (if signed then .s else .u) 32 x y then x else y
  | .shl => if y.toNat ≥ 32 then 0 else truncBits 32 (x <<< y.toNat)
  | .shr => if signed then truncBits 32 (BitVec.ofInt 64 (toSigned 32 x / 2 ^ min y.toNat 32))
      else if y.toNat ≥ 32 then 0 else x >>> y.toNat
  | _ => 0

/-- The two-operand integer forms `ibin` items cover. -/
@[expose] def ibinOp : IntOp → Bool
  | .add | .sub | .and | .or | .xor | .min false | .max false | .shl | .shr => true
  | _ => false

/-! ## Items -/

/-- One instruction of a straight-line run. -/
inductive Item where
  /-- `mov.b32 d, 0f…` with the bits `b`. -/
  | movImm (d b : Nat)
  /-- `mov.b32 d, a`. -/
  | mov (d a : Nat)
  /-- `mov.b64 d, {a, b}`. -/
  | pack (d a b : Nat)
  /-- `mov.b64 {lo, hi}, a`. -/
  | unpack (lo hi a : Nat)
  /-- `mov.b64 {lo, _}, a` (the high half to the sink). -/
  | unpackLo (lo a : Nat)
  /-- `fma.rn.f32x2 d, a, b, c`. -/
  | fma2 (d a b c : Nat)
  /-- `add.rn.f32x2 d, a, b`. -/
  | add2 (d a b : Nat)
  /-- `ex2.approx{.ftz}.f32 d, a`. -/
  | ex2 (fz : Bool) (d a : Nat)
  /-- `cvt.rn.bf16x2.f32 d, a, b` (a probability-pack site). -/
  | cvtP (d a b : Nat)
  /-- `cvt.f32.bf16 d, a` (a bias-widening site). -/
  | widen (d a : Nat)
  /-- `mul.f32 d, a, b`. -/
  | mul (d a b : Nat)
  /-- `sub.f32 d, a, b`. -/
  | sub (d a b : Nat)
  /-- `add.f32 d, a, b`. -/
  | add (d a b : Nat)
  /-- `neg.f32 d, a`. -/
  | neg (d a : Nat)
  /-- `max.f32 d, a, b` or `max.f32 d, a, b, c`. -/
  | max (d a b : Nat) (c : Option Nat)
  /-- `selp.f32 d, a, b, p` (register or `0f` operands). -/
  | selp (d : Nat) (a b : Opnd) (p : Nat)
  /-- `setp.c.f32 p, a, 0f…` with the bits `k`. -/
  | setp (c : FCmp) (p a k : Nat)
  /-- `and.b32 d, a, k`. -/
  | andImm (d a : Nat) (k : Int)
  /-- `setp.cmp.ty32 p, a, k`. -/
  | setpImm (cmp : Cmp) (ty : IType) (p a : Nat) (k : Int)
  /-- A two-operand 32-bit integer instruction `op.ty32 d, a, b` (register or integer operands,
  `ibinOp op`). -/
  | ibin (op : IntOp) (ty : IType) (d : Nat) (a b : Opnd)
  /-- `mov.b32 d, k` (an integer constant). -/
  | movI (d : Nat) (k : Int)
  /-- `mov.u32 d, %s` of a special register whose value is `v` (a premise of the run). -/
  | movS (d : Nat) (sr : SReg) (v : Nat)
  /-- A local instruction `op` writing `d` from `srcs` with the outcome `f` (its soundness is a
  premise of the run, `Item.FnOk`). -/
  | fn (op : Op) (d : Nat) (srcs : List Nat) (f : List Value → Exec Value)
  /-- A Core instruction whose values are not followed; it writes only registers of `ws`. -/
  | opq (ws : List Nat)

namespace Item

/-- The instruction (`none` for an opaque item). -/
@[expose] def op? : Item → Option Op
  | movImm d b => some (.move ⟨.scalar, .int .b 32, [some d], [.f32imm b]⟩)
  | mov d a => some (.move ⟨.scalar, .int .b 32, [some d], [.reg a]⟩)
  | pack d a b => some (.move ⟨.pack, .int .b 64, [some d], [.reg a, .reg b]⟩)
  | unpack lo hi a => some (.move ⟨.unpack, .int .b 64, [some lo, some hi], [.reg a]⟩)
  | unpackLo lo a => some (.move ⟨.unpack, .int .b 64, [some lo, none], [.reg a]⟩)
  | fma2 d a b c =>
    some (.float { fma2I with dsts := [some d], srcs := [.reg a, .reg b, .reg c] })
  | add2 d a b => some (.float { add2I with dsts := [some d], srcs := [.reg a, .reg b] })
  | ex2 fz d a => some (.float { ex2I fz with dsts := [some d], srcs := [.reg a] })
  | cvtP d a b => some (.cvt (cvtPC d a b))
  | widen d a => some (.cvt (widenC d a))
  | mul d a b => some (.float { mulI with dsts := [some d], srcs := [.reg a, .reg b] })
  | sub d a b => some (.float { subI with dsts := [some d], srcs := [.reg a, .reg b] })
  | add d a b => some (.float { addI with dsts := [some d], srcs := [.reg a, .reg b] })
  | neg d a => some (.float { negI with dsts := [some d], srcs := [.reg a] })
  | max d a b c =>
    some (.float { maxI with dsts := [some d], srcs := (a :: b :: c.toList).map .reg })
  | selp d a b p => some (.int ⟨.selp, .float .f32, false, [some d], [a, b, .reg p]⟩)
  | setp c p a k => some (.float { setpI c with dsts := [some p], srcs := [.reg a, .f32imm k] })
  | andImm d a k => some (.int ⟨.and, .int .b 32, false, [some d], [.reg a, .imm k]⟩)
  | setpImm cmp ty p a k =>
    some (.int ⟨.setp cmp none, .int ty 32, false, [some p], [.reg a, .imm k]⟩)
  | ibin op ty d a b => some (.int ⟨op, .int ty 32, false, [some d], [a, b]⟩)
  | movI d k => some (.move ⟨.scalar, .int .b 32, [some d], [.imm k]⟩)
  | movS d sr _ => some (.move ⟨.scalar, .int .u 32, [some d], [.sreg sr]⟩)
  | fn op .. => some op
  | opq _ => none

/-- The registers the item reads. -/
@[expose] def reads : Item → List Nat
  | movImm .. => []
  | mov _ a => [a]
  | pack _ a b => [a, b]
  | unpack _ _ a => [a]
  | unpackLo _ a => [a]
  | fma2 _ a b c => [a, b, c]
  | add2 _ a b => [a, b]
  | ex2 _ _ a => [a]
  | cvtP _ a b => [a, b]
  | widen _ a => [a]
  | mul _ a b => [a, b]
  | sub _ a b => [a, b]
  | add _ a b => [a, b]
  | neg _ a => [a]
  | max _ a b c => a :: b :: c.toList
  | selp _ a b p => p :: (opndRegs a ++ opndRegs b)
  | setp _ _ a _ => [a]
  | andImm _ a _ => [a]
  | setpImm _ _ _ a _ => [a]
  | ibin _ _ _ a b => opndRegs a ++ opndRegs b
  | movI .. | movS .. => []
  | fn _ _ srcs _ => srcs
  | opq _ => []

/-- The registers the item writes. -/
@[expose] def writes : Item → List Nat
  | movImm d _ => [d]
  | mov d _ => [d]
  | pack d .. => [d]
  | unpack lo hi _ => [lo, hi]
  | unpackLo lo _ => [lo]
  | fma2 d .. => [d]
  | add2 d .. => [d]
  | ex2 _ d _ => [d]
  | cvtP d .. => [d]
  | widen d _ => [d]
  | mul d .. => [d]
  | sub d .. => [d]
  | add d .. => [d]
  | neg d _ => [d]
  | max d .. => [d]
  | selp d .. => [d]
  | setp _ p .. => [p]
  | andImm d .. => [d]
  | setpImm _ _ p .. => [p]
  | ibin _ _ d .. => [d]
  | movI d _ => [d]
  | movS d .. => [d]
  | fn _ d .. => [d]
  | opq ws => ws

/-- One written register with an outcome. -/
@[expose] def one (d : Nat) (E : Exec Value) : Exec (List (Nat × Value)) := E.map fun v => [(d, v)]

/-- **The outcome of the item**: the registers it writes with their values, or its fault. -/
@[expose] def out (V : Nat → Value) : Item → Exec (List (Nat × Value))
  | movImm d b => .ok [(d, .bits 32 (BitVec.ofNat 64 b))]
  | mov d a => if (V a).bytes = 4 then .ok [(d, V a)] else .error .typeMismatch
  | pack d a b => if (V a).bytes = 4 ∧ (V b).bytes = 4 then .ok [(d, joinValue (V a) (V b))]
      else .error .typeMismatch
  | unpack lo hi a =>
    if (V a).bytes = 8 ∧ (splitValue 64 (V a)).1.bytes = 4 ∧ (splitValue 64 (V a)).2.bytes = 4
    then .ok [(lo, (splitValue 64 (V a)).1), (hi, (splitValue 64 (V a)).2)]
    else .error .typeMismatch
  | unpackLo lo a =>
    if (V a).bytes = 8 ∧ (splitValue 64 (V a)).1.bytes = 4 ∧ (splitValue 64 (V a)).2.bytes = 4
    then .ok [(lo, (splitValue 64 (V a)).1)]
    else .error .typeMismatch
  | fma2 d a b c => one d (fma2E (V a) (V b) (V c))
  | add2 d a b => one d (add2E (V a) (V b))
  | ex2 fz d a => one d (ex2E fz (V a))
  | cvtP d a b => one d (cvtPE (V a) (V b))
  | widen d a => one d (widenE (V a))
  | mul d a b => one d (mulE (V a) (V b))
  | sub d a b => one d (subE (V a) (V b))
  | add d a b => one d (addE (V a) (V b))
  | neg d a => one d (negE (V a))
  | max d a b c => one d (maxE (V a :: V b :: c.toList.map V))
  | selp d a b p => match V p with
    | .pred pick =>
      if (opndVal V (if pick then a else b)).bytes = 4 then
        .ok [(d, opndVal V (if pick then a else b))]
      else .error .typeMismatch
    | _ => .error .typeMismatch
  | setp c p a k => (setpE c (V a) (.bits 32 (BitVec.ofNat 64 k))).map fun r => [(p, .pred r)]
  | andImm d a k =>
    .ok [(d, .bits 32 (truncBits 32 (bitsOf (V a)) &&& truncBits 32 (BitVec.ofInt 64 k)))]
  | setpImm cmp ty p a k =>
    .ok [(p, .pred (compare cmp ty 32 (truncBits 32 (bitsOf (V a)))
      (truncBits 32 (BitVec.ofInt 64 k))))]
  | ibin op ty d a b => .ok [(d, .bits 32 (ibinVal op (ty == .s) (opBits V a) (opBits V b)))]
  | movI d k => .ok [(d, .bits 32 (truncBits 32 (BitVec.ofInt 64 k)))]
  | movS d _ v => .ok [(d, .bits 32 (truncBits 32 (BitVec.ofNat 64 v)))]
  | fn _ d srcs f => one d (f (srcs.map V))
  | opq _ => .ok []

/-- The values the item writes (its outcome's values; a default where it faults, the thread is
then dead). -/
@[expose] def vals (V : Nat → Value) : Item → List (Nat × Value)
  | movImm d b => [(d, .bits 32 (BitVec.ofNat 64 b))]
  | mov d a => [(d, V a)]
  | pack d a b => [(d, joinValue (V a) (V b))]
  | unpack lo hi a => [(lo, (splitValue 64 (V a)).1), (hi, (splitValue 64 (V a)).2)]
  | unpackLo lo a => [(lo, (splitValue 64 (V a)).1)]
  | fma2 d a b c => [(d, okVal (.bits 64 0) (fma2E (V a) (V b) (V c)))]
  | add2 d a b => [(d, okVal (.bits 64 0) (add2E (V a) (V b)))]
  | ex2 fz d a => [(d, okVal (.bits 32 0) (ex2E fz (V a)))]
  | cvtP d a b => [(d, okVal (.bits 32 0) (cvtPE (V a) (V b)))]
  | widen d a => [(d, okVal (.bits 32 0) (widenE (V a)))]
  | mul d a b => [(d, okVal (.bits 32 0) (mulE (V a) (V b)))]
  | sub d a b => [(d, okVal (.bits 32 0) (subE (V a) (V b)))]
  | add d a b => [(d, okVal (.bits 32 0) (addE (V a) (V b)))]
  | neg d a => [(d, okVal (.bits 32 0) (negE (V a)))]
  | max d a b c => [(d, okVal (.bits 32 0) (maxE (V a :: V b :: c.toList.map V)))]
  | selp d a b p => [(d, match V p with
      | .pred pick => if pick then opndVal V a else opndVal V b
      | _ => .bits 32 0)]
  | setp c p a k => [(p, .pred (okPred (setpE c (V a) (.bits 32 (BitVec.ofNat 64 k)))))]
  | andImm d a k =>
    [(d, .bits 32 (truncBits 32 (bitsOf (V a)) &&& truncBits 32 (BitVec.ofInt 64 k)))]
  | setpImm cmp ty p a k =>
    [(p, .pred (compare cmp ty 32 (truncBits 32 (bitsOf (V a)))
      (truncBits 32 (BitVec.ofInt 64 k))))]
  | ibin op ty d a b => [(d, .bits 32 (ibinVal op (ty == .s) (opBits V a) (opBits V b)))]
  | movI d k => [(d, .bits 32 (truncBits 32 (BitVec.ofInt 64 k)))]
  | movS d _ v => [(d, .bits 32 (truncBits 32 (BitVec.ofNat 64 v)))]
  | fn _ d srcs f => [(d, okVal (.bits 32 0) (f (srcs.map V)))]
  | opq _ => []

/-- The values after the item (unchanged after an opaque one). -/
@[expose] def upd (V : Nat → Value) (it : Item) : Nat → Value :=
  (it.vals V).foldl (fun (V : Nat → Value) (p : Nat × Value) => Function.update V p.1 p.2) V

/-- The registers held after the item: its writes and the earlier ones, or (opaque) the earlier
ones it does not write. -/
@[expose] def dom (dm : List Nat) : Item → List Nat
  | opq ws => dm.filter fun r => !ws.contains r
  | it => it.writes ++ dm

/-- The decided requirement of an item on its values: a selection's predicate is a predicate of
a register or `0f` operand, a comparison is ordered or unordered, the integer sources are bits. -/
@[expose] def req (V : Nat → Value) : Item → Bool
  | selp _ a b p => isPred (V p) && isRegOrF32 a && isRegOrF32 b
  | setp c .. => (fcmpBase c).isSome
  | andImm _ a _ => isBits (V a)
  | setpImm cmp ty p a k => isBits (V a) &&
      (IntInstr.rule ⟨.setp cmp none, .int ty 32, false, [some p], [.reg a, .imm k]⟩ ==
        some .threadInt)
  | ibin op ty d a b => ibinOp op && bitsOpnd V a && bitsOpnd V b &&
      (IntInstr.rule ⟨op, .int ty 32, false, [some d], [a, b]⟩ == some .threadInt)
  | movS _ sr _ => sr.width != 1
  | _ => true

end Item

/-! ## Runs of items -/

/-- The values after a run. -/
@[expose] def runV (V : Nat → Value) : List Item → Nat → Value
  | [] => V
  | it :: its => runV (it.upd V) its

/-- The registers held after a run. -/
@[expose] def runDom (dm : List Nat) : List Item → List Nat
  | [] => dm
  | it :: its => runDom (it.dom dm) its

/-- The registers a run writes. -/
@[expose] def runW (items : List Item) : List Nat := items.flatMap Item.writes

/-- The requirements of a run on its values, decided. -/
@[expose] def runReq (V : Nat → Value) : List Item → Bool
  | [] => true
  | it :: its => it.req V && runReq (it.upd V) its

@[simp] theorem runV_nil (V : Nat → Value) : runV V [] = V := rfl
@[simp] theorem runV_cons (V : Nat → Value) (it : Item) (its : List Item) :
    runV V (it :: its) = runV (it.upd V) its := rfl

/-! ## Software `exp2` instances -/

/-- The register of a slot of a segment instance. -/
abbrev segReg (m : SegMatch CuteSlot) (sl : CuteSlot) : Nat := (m.reg.lookup sl).getD 0

/-- The registers a software `exp2` instance writes with their values: the outputs (the lane
result of each input), then the constants a defining shape sets. -/
@[expose] def segVals (m : SegMatch CuteSlot) (V : Nat → Value) : List (Nat × Value) :=
  m.shape.io.map (fun io => (segReg m io.2, .float .f32 (swLane (V (segReg m io.1))))) ++
    (if m.shape.defines then m.shape.consts.map fun p => (segReg m p.1, p.2) else [])

/-- The registers of `segVals`. -/
@[expose] def segKeys (m : SegMatch CuteSlot) : List Nat :=
  m.shape.io.map (fun io => segReg m io.2) ++
    (if m.shape.defines then m.shape.consts.map fun p => segReg m p.1 else [])

/-- The registers an instance may change. -/
@[expose] def segW (m : SegMatch CuteSlot) : List Nat :=
  segKeys m ++ m.shape.writes.map (segReg m)

/-- The value of `r`: its first explicit value in `ex`, else its value in `base`. -/
@[expose] def valueEx (base : Nat → Value) (ex : List (Nat × Value)) (r : Nat) : Value :=
  (ex.lookup r).getD (base r)

/-! ## The software `exp2` instances of the softmax code -/

/-- The software `exp2` instance at pc 6059. -/
@[expose] def m6059 : SegMatch CuteSlot where
  shape := cuteExp2Define
  reg := [(.y1, 4671), (.o1, 9763), (.xe1, 9762), (.fe1, 9761), (.xr1, 9760), (.y0, 4668),
    (.o0, 9759), (.xe0, 9758), (.fe0, 9757), (.xr0, 9756), (.q1, 4673), (.q0, 4670), (.p3, 8521),
    (.c0, 8520), (.k0, 4765), (.p2, 8519), (.c1, 8518), (.k1, 4764), (.p1, 8517), (.c3, 8516),
    (.k3, 4763), (.c2, 8515), (.k2, 4762), (.f, 8514), (.s, 8513), (.ri1, 4672), (.ri0, 4669),
    (.r, 8512), (.cM, 8511), (.kM, 4761), (.a, 8510), (.m1, 4760), (.x1, 1408), (.m0, 4759),
    (.x0, 1407)]
  stop := 6090

/-- The software `exp2` instance at pc 6091. -/
@[expose] def m6091 : SegMatch CuteSlot where
  shape := cuteExp2Reuse
  reg := [(.y1, 4677), (.o1, 9771), (.xe1, 9770), (.fe1, 9769), (.xr1, 9768), (.y0, 4674),
    (.o0, 9767), (.xe0, 9766), (.fe0, 9765), (.xr0, 9764), (.q1, 4679), (.q0, 4676), (.p3, 8528),
    (.c0, 8520), (.p2, 8527), (.c1, 8518), (.p1, 8526), (.c2, 8515), (.c3, 8516), (.f, 8525),
    (.s, 8524), (.ri1, 4678), (.ri0, 4675), (.r, 8523), (.cM, 8511), (.a, 8522), (.m1, 4767),
    (.x1, 1410), (.m0, 4766), (.x0, 1409)]
  stop := 6112

/-- The software `exp2` instance at pc 6131. -/
@[expose] def m6131 : SegMatch CuteSlot where
  shape := cuteExp2Reuse
  reg := [(.y1, 4683), (.o1, 9779), (.xe1, 9778), (.fe1, 9777), (.xr1, 9776), (.y0, 4680),
    (.o0, 9775), (.xe0, 9774), (.fe0, 9773), (.xr0, 9772), (.q1, 4685), (.q0, 4682), (.p3, 8535),
    (.c0, 8520), (.p2, 8534), (.c1, 8518), (.p1, 8533), (.c2, 8515), (.c3, 8516), (.f, 8532),
    (.s, 8531), (.ri1, 4684), (.ri0, 4681), (.r, 8530), (.cM, 8511), (.a, 8529), (.m1, 4781),
    (.x1, 1424), (.m0, 4780), (.x0, 1423)]
  stop := 6152

/-- The software `exp2` instance at pc 6153. -/
@[expose] def m6153 : SegMatch CuteSlot where
  shape := cuteExp2Reuse
  reg := [(.y1, 4689), (.o1, 9787), (.xe1, 9786), (.fe1, 9785), (.xr1, 9784), (.y0, 4686),
    (.o0, 9783), (.xe0, 9782), (.fe0, 9781), (.xr0, 9780), (.q1, 4691), (.q0, 4688), (.p3, 8542),
    (.c0, 8520), (.p2, 8541), (.c1, 8518), (.p1, 8540), (.c2, 8515), (.c3, 8516), (.f, 8539),
    (.s, 8538), (.ri1, 4690), (.ri0, 4687), (.r, 8537), (.cM, 8511), (.a, 8536), (.m1, 4783),
    (.x1, 1426), (.m0, 4782), (.x0, 1425)]
  stop := 6174

/-- The software `exp2` instance at pc 6193. -/
@[expose] def m6193 : SegMatch CuteSlot where
  shape := cuteExp2Reuse
  reg := [(.y1, 4695), (.o1, 9795), (.xe1, 9794), (.fe1, 9793), (.xr1, 9792), (.y0, 4692),
    (.o0, 9791), (.xe0, 9790), (.fe0, 9789), (.xr0, 9788), (.q1, 4697), (.q0, 4694), (.p3, 8549),
    (.c0, 8520), (.p2, 8548), (.c1, 8518), (.p1, 8547), (.c2, 8515), (.c3, 8516), (.f, 8546),
    (.s, 8545), (.ri1, 4696), (.ri0, 4693), (.r, 8544), (.cM, 8511), (.a, 8543), (.m1, 4797),
    (.x1, 1440), (.m0, 4796), (.x0, 1439)]
  stop := 6214

/-- The software `exp2` instance at pc 6215. -/
@[expose] def m6215 : SegMatch CuteSlot where
  shape := cuteExp2Reuse
  reg := [(.y1, 4701), (.o1, 9803), (.xe1, 9802), (.fe1, 9801), (.xr1, 9800), (.y0, 4698),
    (.o0, 9799), (.xe0, 9798), (.fe0, 9797), (.xr0, 9796), (.q1, 4703), (.q0, 4700), (.p3, 8556),
    (.c0, 8520), (.p2, 8555), (.c1, 8518), (.p1, 8554), (.c2, 8515), (.c3, 8516), (.f, 8553),
    (.s, 8552), (.ri1, 4702), (.ri0, 4699), (.r, 8551), (.cM, 8511), (.a, 8550), (.m1, 4799),
    (.x1, 1442), (.m0, 4798), (.x0, 1441)]
  stop := 6236

/-- The software `exp2` instance at pc 6255. -/
@[expose] def m6255 : SegMatch CuteSlot where
  shape := cuteExp2Reuse
  reg := [(.y1, 4707), (.o1, 9811), (.xe1, 9810), (.fe1, 9809), (.xr1, 9808), (.y0, 4704),
    (.o0, 9807), (.xe0, 9806), (.fe0, 9805), (.xr0, 9804), (.q1, 4709), (.q0, 4706), (.p3, 8563),
    (.c0, 8520), (.p2, 8562), (.c1, 8518), (.p1, 8561), (.c2, 8515), (.c3, 8516), (.f, 8560),
    (.s, 8559), (.ri1, 4708), (.ri0, 4705), (.r, 8558), (.cM, 8511), (.a, 8557), (.m1, 4813),
    (.x1, 1456), (.m0, 4812), (.x0, 1455)]
  stop := 6276

/-- The software `exp2` instance at pc 6277. -/
@[expose] def m6277 : SegMatch CuteSlot where
  shape := cuteExp2Reuse
  reg := [(.y1, 7252), (.o1, 9819), (.xe1, 9818), (.fe1, 9817), (.xr1, 9816), (.y0, 4710),
    (.o0, 9815), (.xe0, 9814), (.fe0, 9813), (.xr0, 9812), (.q1, 4714), (.q0, 4712), (.p3, 8570),
    (.c0, 8520), (.p2, 8569), (.c1, 8518), (.p1, 8568), (.c2, 8515), (.c3, 8516), (.f, 8567),
    (.s, 8566), (.ri1, 4713), (.ri0, 4711), (.r, 8565), (.cM, 8511), (.a, 8564), (.m1, 4815),
    (.x1, 1458), (.m0, 4814), (.x0, 1457)]
  stop := 6298

/-- The software `exp2` instance at pc 7090. -/
@[expose] def m7090 : SegMatch CuteSlot where
  shape := cuteExp2Define
  reg := [(.y1, 5131), (.o1, 9829), (.xe1, 9828), (.fe1, 9827), (.xr1, 9826), (.y0, 5128),
    (.o0, 9825), (.xe0, 9824), (.fe0, 9823), (.xr0, 9822), (.q1, 5133), (.q0, 5130), (.p3, 8776),
    (.c0, 8775), (.k0, 5670), (.p2, 8774), (.c1, 8773), (.k1, 5669), (.p1, 8772), (.c3, 8771),
    (.k3, 5668), (.c2, 8770), (.k2, 5667), (.f, 8769), (.s, 8768), (.ri1, 5132), (.ri0, 5129),
    (.r, 8767), (.cM, 8766), (.kM, 5666), (.a, 8765), (.m1, 5665), (.x1, 5565), (.m0, 5664),
    (.x0, 5564)]
  stop := 7121

/-- The software `exp2` instance at pc 7121. -/
@[expose] def m7121 : SegMatch CuteSlot where
  shape := cuteExp2Reuse
  reg := [(.y1, 5137), (.o1, 9837), (.xe1, 9836), (.fe1, 9835), (.xr1, 9834), (.y0, 5134),
    (.o0, 9833), (.xe0, 9832), (.fe0, 9831), (.xr0, 9830), (.q1, 5139), (.q0, 5136), (.p3, 8783),
    (.c0, 8775), (.p2, 8782), (.c1, 8773), (.p1, 8781), (.c2, 8770), (.c3, 8771), (.f, 8780),
    (.s, 8779), (.ri1, 5138), (.ri0, 5135), (.r, 8778), (.cM, 8766), (.a, 8777), (.m1, 5672),
    (.x1, 5567), (.m0, 5671), (.x0, 5566)]
  stop := 7142

/-- The software `exp2` instance at pc 7154. -/
@[expose] def m7154 : SegMatch CuteSlot where
  shape := cuteExp2Reuse
  reg := [(.y1, 5143), (.o1, 9845), (.xe1, 9844), (.fe1, 9843), (.xr1, 9842), (.y0, 5140),
    (.o0, 9841), (.xe0, 9840), (.fe0, 9839), (.xr0, 9838), (.q1, 5145), (.q0, 5142), (.p3, 8790),
    (.c0, 8775), (.p2, 8789), (.c1, 8773), (.p1, 8788), (.c2, 8770), (.c3, 8771), (.f, 8787),
    (.s, 8786), (.ri1, 5144), (.ri0, 5141), (.r, 8785), (.cM, 8766), (.a, 8784), (.m1, 5674),
    (.x1, 5581), (.m0, 5673), (.x0, 5580)]
  stop := 7175

/-- The software `exp2` instance at pc 7175. -/
@[expose] def m7175 : SegMatch CuteSlot where
  shape := cuteExp2Reuse
  reg := [(.y1, 5149), (.o1, 9853), (.xe1, 9852), (.fe1, 9851), (.xr1, 9850), (.y0, 5146),
    (.o0, 9849), (.xe0, 9848), (.fe0, 9847), (.xr0, 9846), (.q1, 5151), (.q0, 5148), (.p3, 8797),
    (.c0, 8775), (.p2, 8796), (.c1, 8773), (.p1, 8795), (.c2, 8770), (.c3, 8771), (.f, 8794),
    (.s, 8793), (.ri1, 5150), (.ri0, 5147), (.r, 8792), (.cM, 8766), (.a, 8791), (.m1, 5676),
    (.x1, 5583), (.m0, 5675), (.x0, 5582)]
  stop := 7196

/-- The software `exp2` instance at pc 7232. -/
@[expose] def m7232 : SegMatch CuteSlot where
  shape := cuteExp2Reuse
  reg := [(.y1, 5155), (.o1, 9861), (.xe1, 9860), (.fe1, 9859), (.xr1, 9858), (.y0, 5152),
    (.o0, 9857), (.xe0, 9856), (.fe0, 9855), (.xr0, 9854), (.q1, 5157), (.q0, 5154), (.p3, 8812),
    (.c0, 8775), (.p2, 8811), (.c1, 8773), (.p1, 8810), (.c2, 8770), (.c3, 8771), (.f, 8809),
    (.s, 8808), (.ri1, 5156), (.ri0, 5153), (.r, 8807), (.cM, 8766), (.a, 8806), (.m1, 5694),
    (.x1, 5597), (.m0, 5693), (.x0, 5596)]
  stop := 7253

/-- The software `exp2` instance at pc 7253. -/
@[expose] def m7253 : SegMatch CuteSlot where
  shape := cuteExp2Reuse
  reg := [(.y1, 5161), (.o1, 9869), (.xe1, 9868), (.fe1, 9867), (.xr1, 9866), (.y0, 5158),
    (.o0, 9865), (.xe0, 9864), (.fe0, 9863), (.xr0, 9862), (.q1, 5163), (.q0, 5160), (.p3, 8819),
    (.c0, 8775), (.p2, 8818), (.c1, 8773), (.p1, 8817), (.c2, 8770), (.c3, 8771), (.f, 8816),
    (.s, 8815), (.ri1, 5162), (.ri0, 5159), (.r, 8814), (.cM, 8766), (.a, 8813), (.m1, 5696),
    (.x1, 5599), (.m0, 5695), (.x0, 5598)]
  stop := 7274

/-- The software `exp2` instance at pc 7286. -/
@[expose] def m7286 : SegMatch CuteSlot where
  shape := cuteExp2Reuse
  reg := [(.y1, 5167), (.o1, 9877), (.xe1, 9876), (.fe1, 9875), (.xr1, 9874), (.y0, 5164),
    (.o0, 9873), (.xe0, 9872), (.fe0, 9871), (.xr0, 9870), (.q1, 5169), (.q0, 5166), (.p3, 8826),
    (.c0, 8775), (.p2, 8825), (.c1, 8773), (.p1, 8824), (.c2, 8770), (.c3, 8771), (.f, 8823),
    (.s, 8822), (.ri1, 5168), (.ri0, 5165), (.r, 8821), (.cM, 8766), (.a, 8820), (.m1, 5698),
    (.x1, 5613), (.m0, 5697), (.x0, 5612)]
  stop := 7307

/-- The software `exp2` instance at pc 7307. -/
@[expose] def m7307 : SegMatch CuteSlot where
  shape := cuteExp2Reuse
  reg := [(.y1, 5173), (.o1, 9885), (.xe1, 9884), (.fe1, 9883), (.xr1, 9882), (.y0, 5170),
    (.o0, 9881), (.xe0, 9880), (.fe0, 9879), (.xr0, 9878), (.q1, 5175), (.q0, 5172), (.p3, 8833),
    (.c0, 8775), (.p2, 8832), (.c1, 8773), (.p1, 8831), (.c2, 8770), (.c3, 8771), (.f, 8830),
    (.s, 8829), (.ri1, 5174), (.ri0, 5171), (.r, 8828), (.cM, 8766), (.a, 8827), (.m1, 5700),
    (.x1, 5615), (.m0, 5699), (.x0, 5614)]
  stop := 7328

/-! ## Pieces and chains -/

/-- A piece of a stretch: a run of items, a software `exp2` instance, or an unconditional
branch to `tgt`. -/
inductive Piece where
  | run (items : List Item)
  | sw (m : SegMatch CuteSlot)
  | jump (tgt : Nat)
  /-- A guarded branch `@{!}p bra tgt` whose guard is known: `taken` picks the side. -/
  | br (p : Nat) (neg : Bool) (tgt : Nat) (taken : Bool)

namespace Piece

/-- The values after a piece. -/
@[expose] def apply (V : Nat → Value) : Piece → Nat → Value
  | run items => runV V items
  | sw m => valueEx V (segVals m V)
  | jump _ | br .. => V

/-- The registers held after a piece. -/
@[expose] def dom (dm : List Nat) : Piece → List Nat
  | run items => runDom dm items
  | sw m => segKeys m ++ dm.filter fun r => !(segW m).contains r
  | jump _ | br .. => dm

/-- The registers a piece may change. -/
@[expose] def writes : Piece → List Nat
  | run items => runW items
  | sw m => segW m
  | jump _ | br .. => []

/-- The `pc` after a piece from `pc`. -/
@[expose] def stop (pc : Nat) : Piece → Nat
  | run items => pc + items.length
  | sw m => m.stop
  | jump tgt => tgt
  | br _ _ tgt taken => if taken then tgt else pc + 1

/-- The decided requirement of a piece on its values. -/
@[expose] def req (V : Nat → Value) : Piece → Bool
  | run items => runReq V items
  | _ => true

end Piece

/-- The values after a chain of pieces. -/
@[expose] def chainV (V : Nat → Value) : List Piece → Nat → Value
  | [] => V
  | p :: ps => chainV (p.apply V) ps

/-- The registers held after a chain. -/
@[expose] def chainDom (dm : List Nat) : List Piece → List Nat
  | [] => dm
  | p :: ps => chainDom (p.dom dm) ps

/-- The registers a chain may change. -/
@[expose] def chainW : List Piece → List Nat
  | [] => []
  | p :: ps => p.writes ++ chainW ps

/-- The `pc` after a chain from `pc`. -/
@[expose] def chainStop (pc : Nat) : List Piece → Nat
  | [] => pc
  | p :: ps => chainStop (p.stop pc) ps

/-- The requirements of a chain, decided. -/
@[expose] def chainReq (V : Nat → Value) : List Piece → Bool
  | [] => true
  | p :: ps => p.req V && chainReq (p.apply V) ps

@[simp] theorem chainV_nil (V : Nat → Value) : chainV V [] = V := rfl
@[simp] theorem chainV_cons (V : Nat → Value) (p : Piece) (ps : List Piece) :
    chainV V (p :: ps) = chainV (p.apply V) ps := rfl

/-! ## Value lemmas -/

theorem erealValue_coe (fmt : FloatFmt) (x : ℝ) : erealValue fmt (x : EReal) = .float fmt x := by
  unfold erealValue
  rw [ite_eq_right (EReal.coe_ne_top x), ite_eq_right (EReal.coe_ne_bot x)]
  rfl

/-- A maximum of two numbers as extended reals is the maximum of the numbers. -/
theorem coe_max {x y : ℝ} : max (x : EReal) (y : EReal) = ((max x y : ℝ) : EReal) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe h)]
  · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe h)]

/-- On operands that read as numbers `max.f32` is the number of their maximum. -/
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

/-- The value of a joined pair splits back into its halves. -/
theorem split_join_pair (a b : Value) : splitValue 64 (.pair a b) = (a, b) := rfl

/-- `cvt.rn.bf16x2.f32` of two reals is the pair with the second low and the first high. -/
theorem cvtPE_fin {va vb : Value} {x y : ℝ} (hx : valFloat .f32 va = .ok x)
    (hy : valFloat .f32 vb = .ok y) :
    cvtPE va vb = .ok (.pair (.float .bf16 y) (.float .bf16 x)) := by
  unfold cvtPE
  simp [finiteVal, V5.Domain.readEReal_of_valFloat hx, V5.Domain.readEReal_of_valFloat hy,
    bindRead, pure, Except.pure]

/-- `ex2.approx` of a real is its exact power of two. -/
theorem ex2E_fin {fz : Bool} {va : Value} {x : ℝ} (hx : valFloat .f32 va = .ok x) :
    ex2E fz va = .ok (.float .f32 (Real.rpow 2 x)) := by
  unfold ex2E
  simp [ex2Val, finiteVal, V5.Domain.readEReal_of_valFloat hx, bindRead, pure, Except.pure]

end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftOps


/-! # The softmax data stretches as pieces (generated)

Generated from `Data/Decoded.lean` (`/tmp/tml_scratch/wp4b/gen_data.py`): the straight-line
stretches of the softmax rounds that compute data registers, as `SoftOps.Piece` lists (`pcsX`),
with the registers each reads first (`domX`). First round (`F*`): the products, mask and
maximum (`FA`), the exponentials and packs (`FB`), the unpacks before the P stores (`FU*`), the
row sum (`FE`). Bias rounds (`B*`): products, maximum and factor (`BA`), the exponent stretch
before the path branch (`BB`), the hardware and software paths (`BpA`, `BpB`), the common tail
(`BC`), unpacks (`BU*`), the rescaled row sum (`BE`). Plain rounds (`P*`) likewise. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.Kernels.TmlFa4Fwd.Proof.SoftOps

noncomputable section

/-- Pieces of the stretch `FA` (pcs 3593 to 4397). -/
@[expose] def pcsFA (sregv : Nat) : List Piece :=
  [
    .run [
      .widen 3088 793,
      .widen 3089 792,
      .pack 7895 3088 3089,
      .pack 7896 7135 7135,
      .fma2 7897 7895 7896 7303,
      .widen 3090 791,
      .widen 3091 790,
      .pack 7898 3090 3091,
      .fma2 7899 7898 7896 7304,
      .widen 3092 789,
      .widen 3093 788,
      .pack 7900 3092 3093,
      .fma2 7901 7900 7896 7305,
      .widen 3094 787,
      .widen 3095 786,
      .pack 7902 3094 3095,
      .fma2 7903 7902 7896 7306,
      .widen 3096 801,
      .widen 3097 800,
      .pack 7904 3096 3097,
      .fma2 7905 7904 7896 7307,
      .widen 3098 799,
      .widen 3099 798,
      .pack 7906 3098 3099,
      .fma2 7907 7906 7896 7308,
      .widen 3100 797,
      .widen 3101 796,
      .pack 7908 3100 3101,
      .fma2 7909 7908 7896 7309,
      .widen 3102 795,
      .widen 3103 794,
      .pack 7910 3102 3103,
      .fma2 7911 7910 7896 7310,
      .widen 3104 809,
      .widen 3105 808,
      .pack 7912 3104 3105,
      .fma2 7913 7912 7896 7311,
      .widen 3106 807,
      .widen 3107 806,
      .pack 7914 3106 3107,
      .fma2 7915 7914 7896 7312,
      .widen 3108 805,
      .widen 3109 804,
      .pack 7916 3108 3109,
      .fma2 7917 7916 7896 7313,
      .widen 3110 803,
      .widen 3111 802,
      .pack 7918 3110 3111,
      .fma2 7919 7918 7896 7314,
      .widen 3112 817,
      .widen 3113 816,
      .pack 7920 3112 3113,
      .fma2 7921 7920 7896 7315,
      .widen 3114 815,
      .widen 3115 814,
      .pack 7922 3114 3115,
      .fma2 7923 7922 7896 7316,
      .widen 3116 813,
      .widen 3117 812,
      .pack 7924 3116 3117,
      .fma2 7925 7924 7896 7317,
      .widen 3118 811,
      .widen 3119 810,
      .pack 7926 3118 3119,
      .fma2 7927 7926 7896 7318,
      .widen 3120 825,
      .widen 3121 824,
      .pack 7928 3120 3121,
      .fma2 7929 7928 7896 7319,
      .widen 3122 823,
      .widen 3123 822,
      .pack 7930 3122 3123,
      .fma2 7931 7930 7896 7320,
      .widen 3124 821,
      .widen 3125 820,
      .pack 7932 3124 3125,
      .fma2 7933 7932 7896 7321,
      .widen 3126 819,
      .widen 3127 818,
      .pack 7934 3126 3127,
      .fma2 7935 7934 7896 7322,
      .widen 3128 833,
      .widen 3129 832,
      .pack 7936 3128 3129,
      .fma2 7937 7936 7896 7323,
      .widen 3130 831,
      .widen 3131 830,
      .pack 7938 3130 3131,
      .fma2 7939 7938 7896 7324,
      .widen 3132 829,
      .widen 3133 828,
      .pack 7940 3132 3133,
      .fma2 7941 7940 7896 7325,
      .widen 3134 827,
      .widen 3135 826,
      .pack 7942 3134 3135,
      .fma2 7943 7942 7896 7326,
      .widen 3136 841,
      .widen 3137 840,
      .pack 7944 3136 3137,
      .fma2 7945 7944 7896 7327,
      .widen 3138 839,
      .widen 3139 838,
      .pack 7946 3138 3139,
      .fma2 7947 7946 7896 7328,
      .widen 3140 837,
      .widen 3141 836,
      .pack 7948 3140 3141,
      .fma2 7949 7948 7896 7329,
      .widen 3142 835,
      .widen 3143 834,
      .pack 7950 3142 3143,
      .fma2 7951 7950 7896 7330,
      .widen 3144 849,
      .widen 3145 848,
      .pack 7952 3144 3145,
      .fma2 7953 7952 7896 7331,
      .widen 3146 847,
      .widen 3147 846,
      .pack 7954 3146 3147,
      .fma2 7955 7954 7896 7332,
      .widen 3148 845,
      .widen 3149 844,
      .pack 7956 3148 3149,
      .fma2 7957 7956 7896 7333,
      .widen 3150 843,
      .widen 3151 842,
      .pack 7958 3150 3151,
      .fma2 7959 7958 7896 7334,
      .widen 3152 857,
      .widen 3153 856,
      .pack 7960 3152 3153,
      .fma2 7961 7960 7896 7335,
      .widen 3154 855,
      .widen 3155 854,
      .pack 7962 3154 3155,
      .fma2 7963 7962 7896 7336,
      .widen 3156 853,
      .widen 3157 852,
      .pack 7964 3156 3157,
      .fma2 7965 7964 7896 7337,
      .widen 3158 851,
      .widen 3159 850,
      .pack 7966 3158 3159,
      .fma2 7967 7966 7896 7338,
      .widen 3160 865,
      .widen 3161 864,
      .pack 7968 3160 3161,
      .fma2 7969 7968 7896 7339,
      .widen 3162 863,
      .widen 3163 862,
      .pack 7970 3162 3163,
      .fma2 7971 7970 7896 7340,
      .widen 3164 861,
      .widen 3165 860,
      .pack 7972 3164 3165,
      .fma2 7973 7972 7896 7341,
      .widen 3166 859,
      .widen 3167 858,
      .pack 7974 3166 3167,
      .fma2 7975 7974 7896 7342,
      .widen 3168 873,
      .widen 3169 872,
      .pack 7976 3168 3169,
      .fma2 7977 7976 7896 7343,
      .widen 3170 871,
      .widen 3171 870,
      .pack 7978 3170 3171,
      .fma2 7979 7978 7896 7344,
      .widen 3172 869,
      .widen 3173 868,
      .pack 7980 3172 3173,
      .fma2 7981 7980 7896 7345,
      .widen 3174 867,
      .widen 3175 866,
      .pack 7982 3174 3175,
      .fma2 7983 7982 7896 7346,
      .widen 3176 881,
      .widen 3177 880,
      .pack 7984 3176 3177,
      .fma2 7985 7984 7896 7347,
      .widen 3178 879,
      .widen 3179 878,
      .pack 7986 3178 3179,
      .fma2 7987 7986 7896 7348,
      .widen 3180 877,
      .widen 3181 876,
      .pack 7988 3180 3181,
      .fma2 7989 7988 7896 7349,
      .widen 3182 875,
      .widen 3183 874,
      .pack 7990 3182 3183,
      .fma2 7991 7990 7896 7350,
      .widen 3184 889,
      .widen 3185 888,
      .pack 7992 3184 3185,
      .fma2 7993 7992 7896 7351,
      .widen 3186 887,
      .widen 3187 886,
      .pack 7994 3186 3187,
      .fma2 7995 7994 7896 7352,
      .widen 3188 885,
      .widen 3189 884,
      .pack 7996 3188 3189,
      .fma2 7997 7996 7896 7353,
      .widen 3190 883,
      .widen 3191 882,
      .pack 7998 3190 3191,
      .fma2 7999 7998 7896 7354,
      .widen 3192 897,
      .widen 3193 896,
      .pack 8000 3192 3193,
      .fma2 8001 8000 7896 7355,
      .widen 3194 895,
      .widen 3195 894,
      .pack 8002 3194 3195,
      .fma2 8003 8002 7896 7356,
      .widen 3196 893,
      .widen 3197 892,
      .pack 8004 3196 3197,
      .fma2 8005 8004 7896 7357,
      .widen 3198 891,
      .widen 3199 890,
      .pack 8006 3198 3199,
      .fma2 8007 8006 7896 7358,
      .widen 3200 905,
      .widen 3201 904,
      .pack 8008 3200 3201,
      .fma2 8009 8008 7896 7359,
      .widen 3202 903,
      .widen 3203 902,
      .pack 8010 3202 3203,
      .fma2 8011 8010 7896 7360,
      .widen 3204 901,
      .widen 3205 900,
      .pack 8012 3204 3205,
      .fma2 8013 8012 7896 7361,
      .widen 3206 899,
      .widen 3207 898,
      .pack 8014 3206 3207,
      .fma2 8015 8014 7896 7362,
      .widen 3208 913,
      .widen 3209 912,
      .pack 8016 3208 3209,
      .fma2 8017 8016 7896 7363,
      .widen 3210 911,
      .widen 3211 910,
      .pack 8018 3210 3211,
      .fma2 8019 8018 7896 7364,
      .widen 3212 909,
      .widen 3213 908,
      .pack 8020 3212 3213,
      .fma2 8021 8020 7896 7365,
      .widen 3214 907,
      .widen 3215 906,
      .pack 8022 3214 3215,
      .fma2 8023 8022 7896 7366,
      .setpImm .gt .s 493 1062 (3),
      .opq [1047],
      .opq [3216],
      .opq [3217],
      .opq [3218],
      .movS 3219 ⟨.tid, (some .x)⟩ sregv,
      .ibin .shl .b 3220 (.reg 3219) (.imm (16)),
      .andImm 3221 3220 (6291456),
      .opq [3222],
      .opq [3223],
      .opq [3224],
      .opq [3225],
      .opq [3226],
      .ibin (.max false) .s 3227 (.reg 1229) (.imm (0)),
      .ibin .shl .b 3228 (.reg 3227) (.imm (7)),
      .ibin .sub .s 3229 (.reg 1224) (.reg 3228),
      .andImm 3230 3219 (127),
      .ibin .or .b 3231 (.reg 3230) (.reg 2868),
      .ibin .add .s 3232 (.reg 3231) (.reg 1223),
      .ibin .add .s 3233 (.reg 3232) (.reg 3229),
      .ibin .add .s 3234 (.reg 3233) (.imm (1)),
      .ibin (.min false) .s 3235 (.reg 3234) (.reg 3229),
      .ibin .sub .s 3236 (.imm (32)) (.reg 3235),
      .ibin (.max false) .s 3081 (.reg 3236) (.imm (0)),
      .movI 3080 (-1),
      .ibin .shr .u 3079 (.reg 3080) (.reg 3081),
      .andImm 3237 3079 (1),
      .setpImm .ne .b 494 3237 (0),
      .unpack 3238 3239 7897,
      .selp 3240 (.reg 3238) (.f32imm 4286578688) 494,
      .andImm 3241 3079 (2),
      .setpImm .eq .b 495 3241 (0),
      .selp 3242 (.f32imm 4286578688) (.reg 3239) 495,
      .andImm 3243 3079 (4),
      .setpImm .eq .b 496 3243 (0),
      .unpack 3244 3245 7899,
      .selp 3246 (.f32imm 4286578688) (.reg 3244) 496,
      .andImm 3247 3079 (8),
      .setpImm .eq .b 497 3247 (0),
      .selp 3248 (.f32imm 4286578688) (.reg 3245) 497,
      .andImm 3249 3079 (16),
      .setpImm .eq .b 498 3249 (0),
      .unpack 3250 3251 7901,
      .selp 3252 (.f32imm 4286578688) (.reg 3250) 498,
      .andImm 3253 3079 (32),
      .setpImm .eq .b 499 3253 (0),
      .selp 3254 (.f32imm 4286578688) (.reg 3251) 499,
      .andImm 3255 3079 (64),
      .setpImm .eq .b 500 3255 (0),
      .unpack 3256 3257 7903,
      .selp 3258 (.f32imm 4286578688) (.reg 3256) 500,
      .andImm 3259 3079 (128),
      .setpImm .eq .b 501 3259 (0),
      .selp 3260 (.f32imm 4286578688) (.reg 3257) 501,
      .andImm 3261 3079 (256),
      .setpImm .eq .b 502 3261 (0),
      .unpack 3262 3263 7905,
      .selp 3264 (.f32imm 4286578688) (.reg 3262) 502,
      .andImm 3265 3079 (512),
      .setpImm .eq .b 503 3265 (0),
      .selp 3266 (.f32imm 4286578688) (.reg 3263) 503,
      .andImm 3267 3079 (1024),
      .setpImm .eq .b 504 3267 (0),
      .unpack 3268 3269 7907,
      .selp 3270 (.f32imm 4286578688) (.reg 3268) 504,
      .andImm 3271 3079 (2048),
      .setpImm .eq .b 505 3271 (0),
      .selp 3272 (.f32imm 4286578688) (.reg 3269) 505,
      .andImm 3273 3079 (4096),
      .setpImm .eq .b 506 3273 (0),
      .unpack 3274 3275 7909,
      .selp 3276 (.f32imm 4286578688) (.reg 3274) 506,
      .andImm 3277 3079 (8192),
      .setpImm .eq .b 507 3277 (0),
      .selp 3278 (.f32imm 4286578688) (.reg 3275) 507,
      .andImm 3279 3079 (16384),
      .setpImm .eq .b 508 3279 (0),
      .unpack 3280 3281 7911,
      .selp 3282 (.f32imm 4286578688) (.reg 3280) 508,
      .andImm 3283 3079 (32768),
      .setpImm .eq .b 509 3283 (0),
      .selp 3284 (.f32imm 4286578688) (.reg 3281) 509,
      .andImm 3285 3079 (65536),
      .setpImm .eq .b 510 3285 (0),
      .unpack 3286 3287 7913,
      .selp 3288 (.f32imm 4286578688) (.reg 3286) 510,
      .andImm 3289 3079 (131072),
      .setpImm .eq .b 511 3289 (0),
      .selp 3290 (.f32imm 4286578688) (.reg 3287) 511,
      .andImm 3291 3079 (262144),
      .setpImm .eq .b 512 3291 (0),
      .unpack 3292 3293 7915,
      .selp 3294 (.f32imm 4286578688) (.reg 3292) 512,
      .andImm 3295 3079 (524288),
      .setpImm .eq .b 513 3295 (0),
      .selp 3296 (.f32imm 4286578688) (.reg 3293) 513,
      .andImm 3297 3079 (1048576),
      .setpImm .eq .b 514 3297 (0),
      .unpack 3298 3299 7917,
      .selp 3300 (.f32imm 4286578688) (.reg 3298) 514,
      .andImm 3301 3079 (2097152),
      .setpImm .eq .b 515 3301 (0),
      .selp 3302 (.f32imm 4286578688) (.reg 3299) 515,
      .andImm 3303 3079 (4194304),
      .setpImm .eq .b 516 3303 (0),
      .unpack 3304 3305 7919,
      .selp 3306 (.f32imm 4286578688) (.reg 3304) 516,
      .andImm 3307 3079 (8388608),
      .setpImm .eq .b 517 3307 (0),
      .selp 3308 (.f32imm 4286578688) (.reg 3305) 517,
      .andImm 3309 3079 (16777216),
      .setpImm .eq .b 518 3309 (0),
      .unpack 3310 3311 7921,
      .selp 3312 (.f32imm 4286578688) (.reg 3310) 518,
      .andImm 3313 3079 (33554432),
      .setpImm .eq .b 519 3313 (0),
      .selp 3314 (.f32imm 4286578688) (.reg 3311) 519,
      .andImm 3315 3079 (67108864),
      .setpImm .eq .b 520 3315 (0),
      .unpack 3316 3317 7923,
      .selp 3318 (.f32imm 4286578688) (.reg 3316) 520,
      .andImm 3319 3079 (134217728),
      .setpImm .eq .b 521 3319 (0),
      .selp 3320 (.f32imm 4286578688) (.reg 3317) 521,
      .andImm 3321 3079 (268435456),
      .setpImm .eq .b 522 3321 (0),
      .unpack 3322 3323 7925,
      .selp 3324 (.f32imm 4286578688) (.reg 3322) 522,
      .andImm 3325 3079 (536870912),
      .setpImm .eq .b 523 3325 (0),
      .selp 3326 (.f32imm 4286578688) (.reg 3323) 523,
      .andImm 3327 3079 (1073741824),
      .setpImm .eq .b 524 3327 (0),
      .unpack 3328 3329 7927,
      .selp 3330 (.f32imm 4286578688) (.reg 3328) 524,
      .setpImm .gt .s 525 3079 (-1),
      .selp 3331 (.f32imm 4286578688) (.reg 3329) 525,
      .ibin .sub .s 3332 (.imm (64)) (.reg 3235),
      .ibin (.max false) .s 3083 (.reg 3332) (.imm (0)),
      .ibin .shr .u 3082 (.reg 3080) (.reg 3083),
      .andImm 3333 3082 (1),
      .setpImm .ne .b 526 3333 (0),
      .unpack 3334 3335 7929,
      .selp 3336 (.reg 3334) (.f32imm 4286578688) 526,
      .andImm 3337 3082 (2),
      .setpImm .eq .b 527 3337 (0),
      .selp 3338 (.f32imm 4286578688) (.reg 3335) 527,
      .andImm 3339 3082 (4),
      .setpImm .eq .b 528 3339 (0),
      .unpack 3340 3341 7931,
      .selp 3342 (.f32imm 4286578688) (.reg 3340) 528,
      .andImm 3343 3082 (8),
      .setpImm .eq .b 529 3343 (0),
      .selp 3344 (.f32imm 4286578688) (.reg 3341) 529,
      .andImm 3345 3082 (16),
      .setpImm .eq .b 530 3345 (0),
      .unpack 3346 3347 7933,
      .selp 3348 (.f32imm 4286578688) (.reg 3346) 530,
      .andImm 3349 3082 (32),
      .setpImm .eq .b 531 3349 (0),
      .selp 3350 (.f32imm 4286578688) (.reg 3347) 531,
      .andImm 3351 3082 (64),
      .setpImm .eq .b 532 3351 (0),
      .unpack 3352 3353 7935,
      .selp 3354 (.f32imm 4286578688) (.reg 3352) 532,
      .andImm 3355 3082 (128),
      .setpImm .eq .b 533 3355 (0),
      .selp 3356 (.f32imm 4286578688) (.reg 3353) 533,
      .andImm 3357 3082 (256),
      .setpImm .eq .b 534 3357 (0),
      .unpack 3358 3359 7937,
      .selp 3360 (.f32imm 4286578688) (.reg 3358) 534,
      .andImm 3361 3082 (512),
      .setpImm .eq .b 535 3361 (0),
      .selp 3362 (.f32imm 4286578688) (.reg 3359) 535,
      .andImm 3363 3082 (1024),
      .setpImm .eq .b 536 3363 (0),
      .unpack 3364 3365 7939,
      .selp 3366 (.f32imm 4286578688) (.reg 3364) 536,
      .andImm 3367 3082 (2048),
      .setpImm .eq .b 537 3367 (0),
      .selp 3368 (.f32imm 4286578688) (.reg 3365) 537,
      .andImm 3369 3082 (4096),
      .setpImm .eq .b 538 3369 (0),
      .unpack 3370 3371 7941,
      .selp 3372 (.f32imm 4286578688) (.reg 3370) 538,
      .andImm 3373 3082 (8192),
      .setpImm .eq .b 539 3373 (0),
      .selp 3374 (.f32imm 4286578688) (.reg 3371) 539,
      .andImm 3375 3082 (16384),
      .setpImm .eq .b 540 3375 (0),
      .unpack 3376 3377 7943,
      .selp 3378 (.f32imm 4286578688) (.reg 3376) 540,
      .andImm 3379 3082 (32768),
      .setpImm .eq .b 541 3379 (0),
      .selp 3380 (.f32imm 4286578688) (.reg 3377) 541,
      .andImm 3381 3082 (65536),
      .setpImm .eq .b 542 3381 (0),
      .unpack 3382 3383 7945,
      .selp 3384 (.f32imm 4286578688) (.reg 3382) 542,
      .andImm 3385 3082 (131072),
      .setpImm .eq .b 543 3385 (0),
      .selp 3386 (.f32imm 4286578688) (.reg 3383) 543,
      .andImm 3387 3082 (262144),
      .setpImm .eq .b 544 3387 (0),
      .unpack 3388 3389 7947,
      .selp 3390 (.f32imm 4286578688) (.reg 3388) 544,
      .andImm 3391 3082 (524288),
      .setpImm .eq .b 545 3391 (0),
      .selp 3392 (.f32imm 4286578688) (.reg 3389) 545,
      .andImm 3393 3082 (1048576),
      .setpImm .eq .b 546 3393 (0),
      .unpack 3394 3395 7949,
      .selp 3396 (.f32imm 4286578688) (.reg 3394) 546,
      .andImm 3397 3082 (2097152),
      .setpImm .eq .b 547 3397 (0),
      .selp 3398 (.f32imm 4286578688) (.reg 3395) 547,
      .andImm 3399 3082 (4194304),
      .setpImm .eq .b 548 3399 (0),
      .unpack 3400 3401 7951,
      .selp 3402 (.f32imm 4286578688) (.reg 3400) 548,
      .andImm 3403 3082 (8388608),
      .setpImm .eq .b 549 3403 (0),
      .selp 3404 (.f32imm 4286578688) (.reg 3401) 549,
      .andImm 3405 3082 (16777216),
      .setpImm .eq .b 550 3405 (0),
      .unpack 3406 3407 7953,
      .selp 3408 (.f32imm 4286578688) (.reg 3406) 550,
      .andImm 3409 3082 (33554432),
      .setpImm .eq .b 551 3409 (0),
      .selp 3410 (.f32imm 4286578688) (.reg 3407) 551,
      .andImm 3411 3082 (67108864),
      .setpImm .eq .b 552 3411 (0),
      .unpack 3412 3413 7955,
      .selp 3414 (.f32imm 4286578688) (.reg 3412) 552,
      .andImm 3415 3082 (134217728),
      .setpImm .eq .b 553 3415 (0),
      .selp 3416 (.f32imm 4286578688) (.reg 3413) 553,
      .andImm 3417 3082 (268435456),
      .setpImm .eq .b 554 3417 (0),
      .unpack 3418 3419 7957,
      .selp 3420 (.f32imm 4286578688) (.reg 3418) 554,
      .andImm 3421 3082 (536870912),
      .setpImm .eq .b 555 3421 (0),
      .selp 3422 (.f32imm 4286578688) (.reg 3419) 555,
      .andImm 3423 3082 (1073741824),
      .setpImm .eq .b 556 3423 (0),
      .unpack 3424 3425 7959,
      .selp 3426 (.f32imm 4286578688) (.reg 3424) 556,
      .setpImm .gt .s 557 3082 (-1),
      .selp 3427 (.f32imm 4286578688) (.reg 3425) 557,
      .ibin .sub .s 3428 (.imm (96)) (.reg 3235),
      .ibin (.max false) .s 3085 (.reg 3428) (.imm (0)),
      .ibin .shr .u 3084 (.reg 3080) (.reg 3085),
      .andImm 3429 3084 (1),
      .setpImm .ne .b 558 3429 (0),
      .unpack 3430 3431 7961,
      .selp 3432 (.reg 3430) (.f32imm 4286578688) 558,
      .andImm 3433 3084 (2),
      .setpImm .eq .b 559 3433 (0),
      .selp 3434 (.f32imm 4286578688) (.reg 3431) 559,
      .andImm 3435 3084 (4),
      .setpImm .eq .b 560 3435 (0),
      .unpack 3436 3437 7963,
      .selp 3438 (.f32imm 4286578688) (.reg 3436) 560,
      .andImm 3439 3084 (8),
      .setpImm .eq .b 561 3439 (0),
      .selp 3440 (.f32imm 4286578688) (.reg 3437) 561,
      .andImm 3441 3084 (16),
      .setpImm .eq .b 562 3441 (0),
      .unpack 3442 3443 7965,
      .selp 3444 (.f32imm 4286578688) (.reg 3442) 562,
      .andImm 3445 3084 (32),
      .setpImm .eq .b 563 3445 (0),
      .selp 3446 (.f32imm 4286578688) (.reg 3443) 563,
      .andImm 3447 3084 (64),
      .setpImm .eq .b 564 3447 (0),
      .unpack 3448 3449 7967,
      .selp 3450 (.f32imm 4286578688) (.reg 3448) 564,
      .andImm 3451 3084 (128),
      .setpImm .eq .b 565 3451 (0),
      .selp 3452 (.f32imm 4286578688) (.reg 3449) 565,
      .andImm 3453 3084 (256),
      .setpImm .eq .b 566 3453 (0),
      .unpack 3454 3455 7969,
      .selp 3456 (.f32imm 4286578688) (.reg 3454) 566,
      .andImm 3457 3084 (512),
      .setpImm .eq .b 567 3457 (0),
      .selp 3458 (.f32imm 4286578688) (.reg 3455) 567,
      .andImm 3459 3084 (1024),
      .setpImm .eq .b 568 3459 (0),
      .unpack 3460 3461 7971,
      .selp 3462 (.f32imm 4286578688) (.reg 3460) 568,
      .andImm 3463 3084 (2048),
      .setpImm .eq .b 569 3463 (0),
      .selp 3464 (.f32imm 4286578688) (.reg 3461) 569,
      .andImm 3465 3084 (4096),
      .setpImm .eq .b 570 3465 (0),
      .unpack 3466 3467 7973,
      .selp 3468 (.f32imm 4286578688) (.reg 3466) 570,
      .andImm 3469 3084 (8192),
      .setpImm .eq .b 571 3469 (0),
      .selp 3470 (.f32imm 4286578688) (.reg 3467) 571,
      .andImm 3471 3084 (16384),
      .setpImm .eq .b 572 3471 (0),
      .unpack 3472 3473 7975,
      .selp 3474 (.f32imm 4286578688) (.reg 3472) 572,
      .andImm 3475 3084 (32768),
      .setpImm .eq .b 573 3475 (0),
      .selp 3476 (.f32imm 4286578688) (.reg 3473) 573,
      .andImm 3477 3084 (65536),
      .setpImm .eq .b 574 3477 (0),
      .unpack 3478 3479 7977,
      .selp 3480 (.f32imm 4286578688) (.reg 3478) 574,
      .andImm 3481 3084 (131072),
      .setpImm .eq .b 575 3481 (0),
      .selp 3482 (.f32imm 4286578688) (.reg 3479) 575,
      .andImm 3483 3084 (262144),
      .setpImm .eq .b 576 3483 (0),
      .unpack 3484 3485 7979,
      .selp 3486 (.f32imm 4286578688) (.reg 3484) 576,
      .andImm 3487 3084 (524288),
      .setpImm .eq .b 577 3487 (0),
      .selp 3488 (.f32imm 4286578688) (.reg 3485) 577,
      .andImm 3489 3084 (1048576),
      .setpImm .eq .b 578 3489 (0),
      .unpack 3490 3491 7981,
      .selp 3492 (.f32imm 4286578688) (.reg 3490) 578,
      .andImm 3493 3084 (2097152),
      .setpImm .eq .b 579 3493 (0),
      .selp 3494 (.f32imm 4286578688) (.reg 3491) 579,
      .andImm 3495 3084 (4194304),
      .setpImm .eq .b 580 3495 (0),
      .unpack 3496 3497 7983,
      .selp 3498 (.f32imm 4286578688) (.reg 3496) 580,
      .andImm 3499 3084 (8388608),
      .setpImm .eq .b 581 3499 (0),
      .selp 3500 (.f32imm 4286578688) (.reg 3497) 581,
      .andImm 3501 3084 (16777216),
      .setpImm .eq .b 582 3501 (0),
      .unpack 3502 3503 7985,
      .selp 3504 (.f32imm 4286578688) (.reg 3502) 582,
      .andImm 3505 3084 (33554432),
      .setpImm .eq .b 583 3505 (0),
      .selp 3506 (.f32imm 4286578688) (.reg 3503) 583,
      .andImm 3507 3084 (67108864),
      .setpImm .eq .b 584 3507 (0),
      .unpack 3508 3509 7987,
      .selp 3510 (.f32imm 4286578688) (.reg 3508) 584,
      .andImm 3511 3084 (134217728),
      .setpImm .eq .b 585 3511 (0),
      .selp 3512 (.f32imm 4286578688) (.reg 3509) 585,
      .andImm 3513 3084 (268435456),
      .setpImm .eq .b 586 3513 (0),
      .unpack 3514 3515 7989,
      .selp 3516 (.f32imm 4286578688) (.reg 3514) 586,
      .andImm 3517 3084 (536870912),
      .setpImm .eq .b 587 3517 (0),
      .selp 3518 (.f32imm 4286578688) (.reg 3515) 587,
      .andImm 3519 3084 (1073741824),
      .setpImm .eq .b 588 3519 (0),
      .unpack 3520 3521 7991,
      .selp 3522 (.f32imm 4286578688) (.reg 3520) 588,
      .setpImm .gt .s 589 3084 (-1),
      .selp 3523 (.f32imm 4286578688) (.reg 3521) 589,
      .ibin .sub .s 3524 (.imm (128)) (.reg 3235),
      .ibin (.max false) .s 3087 (.reg 3524) (.imm (0)),
      .ibin .shr .u 3086 (.reg 3080) (.reg 3087),
      .andImm 3525 3086 (1),
      .setpImm .ne .b 590 3525 (0),
      .unpack 3526 3527 7993,
      .selp 3528 (.reg 3526) (.f32imm 4286578688) 590,
      .andImm 3529 3086 (2),
      .setpImm .eq .b 591 3529 (0),
      .selp 3530 (.f32imm 4286578688) (.reg 3527) 591,
      .andImm 3531 3086 (4),
      .setpImm .eq .b 592 3531 (0),
      .unpack 3532 3533 7995,
      .selp 3534 (.f32imm 4286578688) (.reg 3532) 592,
      .andImm 3535 3086 (8),
      .setpImm .eq .b 593 3535 (0),
      .selp 3536 (.f32imm 4286578688) (.reg 3533) 593,
      .andImm 3537 3086 (16),
      .setpImm .eq .b 594 3537 (0),
      .unpack 3538 3539 7997,
      .selp 3540 (.f32imm 4286578688) (.reg 3538) 594,
      .andImm 3541 3086 (32),
      .setpImm .eq .b 595 3541 (0),
      .selp 3542 (.f32imm 4286578688) (.reg 3539) 595,
      .andImm 3543 3086 (64),
      .setpImm .eq .b 596 3543 (0),
      .unpack 3544 3545 7999,
      .selp 3546 (.f32imm 4286578688) (.reg 3544) 596,
      .andImm 3547 3086 (128),
      .setpImm .eq .b 597 3547 (0),
      .selp 3548 (.f32imm 4286578688) (.reg 3545) 597,
      .andImm 3549 3086 (256),
      .setpImm .eq .b 598 3549 (0),
      .unpack 3550 3551 8001,
      .selp 3552 (.f32imm 4286578688) (.reg 3550) 598,
      .andImm 3553 3086 (512),
      .setpImm .eq .b 599 3553 (0),
      .selp 3554 (.f32imm 4286578688) (.reg 3551) 599,
      .andImm 3555 3086 (1024),
      .setpImm .eq .b 600 3555 (0),
      .unpack 3556 3557 8003,
      .selp 3558 (.f32imm 4286578688) (.reg 3556) 600,
      .andImm 3559 3086 (2048),
      .setpImm .eq .b 601 3559 (0),
      .selp 3560 (.f32imm 4286578688) (.reg 3557) 601,
      .andImm 3561 3086 (4096),
      .setpImm .eq .b 602 3561 (0),
      .unpack 3562 3563 8005,
      .selp 3564 (.f32imm 4286578688) (.reg 3562) 602,
      .andImm 3565 3086 (8192),
      .setpImm .eq .b 603 3565 (0),
      .selp 3566 (.f32imm 4286578688) (.reg 3563) 603,
      .andImm 3567 3086 (16384),
      .setpImm .eq .b 604 3567 (0),
      .unpack 3568 3569 8007,
      .selp 3570 (.f32imm 4286578688) (.reg 3568) 604,
      .andImm 3571 3086 (32768),
      .setpImm .eq .b 605 3571 (0),
      .selp 3572 (.f32imm 4286578688) (.reg 3569) 605,
      .andImm 3573 3086 (65536),
      .setpImm .eq .b 606 3573 (0),
      .unpack 3574 3575 8009,
      .selp 3576 (.f32imm 4286578688) (.reg 3574) 606,
      .andImm 3577 3086 (131072),
      .setpImm .eq .b 607 3577 (0),
      .selp 3578 (.f32imm 4286578688) (.reg 3575) 607,
      .andImm 3579 3086 (262144),
      .setpImm .eq .b 608 3579 (0),
      .unpack 3580 3581 8011,
      .selp 3582 (.f32imm 4286578688) (.reg 3580) 608,
      .andImm 3583 3086 (524288),
      .setpImm .eq .b 609 3583 (0),
      .selp 3584 (.f32imm 4286578688) (.reg 3581) 609,
      .andImm 3585 3086 (1048576),
      .setpImm .eq .b 610 3585 (0),
      .unpack 3586 3587 8013,
      .selp 3588 (.f32imm 4286578688) (.reg 3586) 610,
      .andImm 3589 3086 (2097152),
      .setpImm .eq .b 611 3589 (0),
      .selp 3590 (.f32imm 4286578688) (.reg 3587) 611,
      .andImm 3591 3086 (4194304),
      .setpImm .eq .b 612 3591 (0),
      .unpack 3592 3593 8015,
      .selp 3594 (.f32imm 4286578688) (.reg 3592) 612,
      .andImm 3595 3086 (8388608),
      .setpImm .eq .b 613 3595 (0),
      .selp 3596 (.f32imm 4286578688) (.reg 3593) 613,
      .andImm 3597 3086 (16777216),
      .setpImm .eq .b 614 3597 (0),
      .unpack 3598 3599 8017,
      .selp 3600 (.f32imm 4286578688) (.reg 3598) 614,
      .andImm 3601 3086 (33554432),
      .setpImm .eq .b 615 3601 (0),
      .selp 3602 (.f32imm 4286578688) (.reg 3599) 615,
      .andImm 3603 3086 (67108864),
      .setpImm .eq .b 616 3603 (0),
      .unpack 3604 3605 8019,
      .selp 3606 (.f32imm 4286578688) (.reg 3604) 616,
      .andImm 3607 3086 (134217728),
      .setpImm .eq .b 617 3607 (0),
      .selp 3608 (.f32imm 4286578688) (.reg 3605) 617,
      .andImm 3609 3086 (268435456),
      .setpImm .eq .b 618 3609 (0),
      .unpack 3610 3611 8021,
      .selp 3612 (.f32imm 4286578688) (.reg 3610) 618,
      .andImm 3613 3086 (536870912),
      .setpImm .eq .b 619 3613 (0),
      .selp 3614 (.f32imm 4286578688) (.reg 3611) 619,
      .andImm 3615 3086 (1073741824),
      .setpImm .eq .b 620 3615 (0),
      .unpack 3616 3617 8023,
      .selp 3618 (.f32imm 4286578688) (.reg 3616) 620,
      .setpImm .gt .s 621 3086 (-1),
      .selp 3619 (.f32imm 4286578688) (.reg 3617) 621,
      .max 3620 3240 3242 none,
      .max 3621 3246 3248 none,
      .max 3622 3252 3254 none,
      .max 3623 3258 3260 none,
      .max 3624 3620 3264 (some 3266),
      .max 3625 3621 3270 (some 3272),
      .max 3626 3622 3276 (some 3278),
      .max 3627 3623 3282 (some 3284),
      .max 3628 3624 3288 (some 3290),
      .max 3629 3625 3294 (some 3296),
      .max 3630 3626 3300 (some 3302),
      .max 3631 3627 3306 (some 3308),
      .max 3632 3628 3312 (some 3314),
      .max 3633 3629 3318 (some 3320),
      .max 3634 3630 3324 (some 3326),
      .max 3635 3631 3330 (some 3331),
      .max 3636 3632 3336 (some 3338),
      .max 3637 3633 3342 (some 3344),
      .max 3638 3634 3348 (some 3350),
      .max 3639 3635 3354 (some 3356),
      .max 3640 3636 3360 (some 3362),
      .max 3641 3637 3366 (some 3368),
      .max 3642 3638 3372 (some 3374),
      .max 3643 3639 3378 (some 3380),
      .max 3644 3640 3384 (some 3386),
      .max 3645 3641 3390 (some 3392),
      .max 3646 3642 3396 (some 3398),
      .max 3647 3643 3402 (some 3404),
      .max 3648 3644 3408 (some 3410),
      .max 3649 3645 3414 (some 3416),
      .max 3650 3646 3420 (some 3422),
      .max 3651 3647 3426 (some 3427),
      .max 3652 3648 3432 (some 3434),
      .max 3653 3649 3438 (some 3440),
      .max 3654 3650 3444 (some 3446),
      .max 3655 3651 3450 (some 3452),
      .max 3656 3652 3456 (some 3458),
      .max 3657 3653 3462 (some 3464),
      .max 3658 3654 3468 (some 3470),
      .max 3659 3655 3474 (some 3476),
      .max 3660 3656 3480 (some 3482),
      .max 3661 3657 3486 (some 3488),
      .max 3662 3658 3492 (some 3494),
      .max 3663 3659 3498 (some 3500),
      .max 3664 3660 3504 (some 3506),
      .max 3665 3661 3510 (some 3512),
      .max 3666 3662 3516 (some 3518),
      .max 3667 3663 3522 (some 3523),
      .max 3668 3664 3528 (some 3530),
      .max 3669 3665 3534 (some 3536),
      .max 3670 3666 3540 (some 3542),
      .max 3671 3667 3546 (some 3548),
      .max 3672 3668 3552 (some 3554),
      .max 3673 3669 3558 (some 3560),
      .max 3674 3670 3564 (some 3566),
      .max 3675 3671 3570 (some 3572),
      .max 3676 3672 3576 (some 3578),
      .max 3677 3673 3582 (some 3584),
      .max 3678 3674 3588 (some 3590),
      .max 3679 3675 3594 (some 3596),
      .max 3680 3676 3600 (some 3602),
      .max 3681 3677 3606 (some 3608),
      .max 3682 3678 3612 (some 3614),
      .max 3683 3679 3618 (some 3619),
      .max 3684 3680 3681 none,
      .max 7256 3684 3682 (some 3683),
      .setp (.unord .ne) 622 7256 4286578688,
      .selp 3685 (.reg 7256) (.f32imm 0) 622
    ]
  ]

/-- The registers `pcsFA` reads first. -/
@[expose] def domFA : List Nat :=
  [786, 787, 788, 789, 790, 791, 792, 793, 794, 795, 796, 797, 798, 799,
   800, 801, 802, 803, 804, 805, 806, 807, 808, 809, 810, 811, 812, 813,
   814, 815, 816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827,
   828, 829, 830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 840, 841,
   842, 843, 844, 845, 846, 847, 848, 849, 850, 851, 852, 853, 854, 855,
   856, 857, 858, 859, 860, 861, 862, 863, 864, 865, 866, 867, 868, 869,
   870, 871, 872, 873, 874, 875, 876, 877, 878, 879, 880, 881, 882, 883,
   884, 885, 886, 887, 888, 889, 890, 891, 892, 893, 894, 895, 896, 897,
   898, 899, 900, 901, 902, 903, 904, 905, 906, 907, 908, 909, 910, 911,
   912, 913, 1062, 1223, 1224, 1229, 2868, 7135, 7303, 7304, 7305, 7306, 7307, 7308,
   7309, 7310, 7311, 7312, 7313, 7314, 7315, 7316, 7317, 7318, 7319, 7320, 7321, 7322,
   7323, 7324, 7325, 7326, 7327, 7328, 7329, 7330, 7331, 7332, 7333, 7334, 7335, 7336,
   7337, 7338, 7339, 7340, 7341, 7342, 7343, 7344, 7345, 7346, 7347, 7348, 7349, 7350,
   7351, 7352, 7353, 7354, 7355, 7356, 7357, 7358, 7359, 7360, 7361, 7362, 7363, 7364,
   7365, 7366]

/-- Pieces of the stretch `FB` (pcs 4398 to 4826). -/
@[expose] def pcsFB : List Piece :=
  [
    .run [
      .neg 1230 7132,
      .mul 3686 3685 1230,
      .pack 8024 3686 3686,
      .pack 8025 3240 3242,
      .pack 8026 7132 7132,
      .fma2 8027 8025 8026 8024,
      .unpack 3687 3688 8027,
      .pack 8028 3246 3248,
      .fma2 8029 8028 8026 8024,
      .unpack 3689 3690 8029,
      .pack 8030 3252 3254,
      .fma2 8031 8030 8026 8024,
      .unpack 3691 3692 8031,
      .pack 8032 3258 3260,
      .fma2 8033 8032 8026 8024,
      .unpack 3693 3694 8033,
      .pack 8034 3264 3266,
      .fma2 8035 8034 8026 8024,
      .unpack 3695 3696 8035,
      .pack 8036 3270 3272,
      .fma2 8037 8036 8026 8024,
      .unpack 3697 3698 8037,
      .pack 8038 3276 3278,
      .fma2 8039 8038 8026 8024,
      .unpack 3699 3700 8039,
      .pack 8040 3282 3284,
      .fma2 8041 8040 8026 8024,
      .unpack 3701 3702 8041,
      .pack 8042 3288 3290,
      .fma2 8043 8042 8026 8024,
      .unpack 3703 3704 8043,
      .pack 8044 3294 3296,
      .fma2 8045 8044 8026 8024,
      .unpack 3705 3706 8045,
      .pack 8046 3300 3302,
      .fma2 8047 8046 8026 8024,
      .unpack 3707 3708 8047,
      .pack 8048 3306 3308,
      .fma2 8049 8048 8026 8024,
      .unpack 3709 3710 8049,
      .pack 8050 3312 3314,
      .fma2 8051 8050 8026 8024,
      .unpack 3711 3712 8051,
      .pack 8052 3318 3320,
      .fma2 8053 8052 8026 8024,
      .unpack 3713 3714 8053,
      .pack 8054 3324 3326,
      .fma2 8055 8054 8026 8024,
      .unpack 3715 3716 8055,
      .pack 8056 3330 3331,
      .fma2 8057 8056 8026 8024,
      .unpack 3717 3718 8057,
      .pack 8058 3336 3338,
      .fma2 8059 8058 8026 8024,
      .unpack 3719 3720 8059,
      .pack 8060 3342 3344,
      .fma2 8061 8060 8026 8024,
      .unpack 3721 3722 8061,
      .pack 8062 3348 3350,
      .fma2 8063 8062 8026 8024,
      .unpack 3723 3724 8063,
      .pack 8064 3354 3356,
      .fma2 8065 8064 8026 8024,
      .unpack 3725 3726 8065,
      .pack 8066 3360 3362,
      .fma2 8067 8066 8026 8024,
      .unpack 3727 3728 8067,
      .pack 8068 3366 3368,
      .fma2 8069 8068 8026 8024,
      .unpack 3729 3730 8069,
      .pack 8070 3372 3374,
      .fma2 8071 8070 8026 8024,
      .unpack 3731 3732 8071,
      .pack 8072 3378 3380,
      .fma2 8073 8072 8026 8024,
      .unpack 3733 3734 8073,
      .pack 8074 3384 3386,
      .fma2 8075 8074 8026 8024,
      .unpack 3735 3736 8075,
      .pack 8076 3390 3392,
      .fma2 8077 8076 8026 8024,
      .unpack 3737 3738 8077,
      .pack 8078 3396 3398,
      .fma2 8079 8078 8026 8024,
      .unpack 3739 3740 8079,
      .pack 8080 3402 3404,
      .fma2 8081 8080 8026 8024,
      .unpack 3741 3742 8081,
      .pack 8082 3408 3410,
      .fma2 8083 8082 8026 8024,
      .unpack 3743 3744 8083,
      .pack 8084 3414 3416,
      .fma2 8085 8084 8026 8024,
      .unpack 3745 3746 8085,
      .pack 8086 3420 3422,
      .fma2 8087 8086 8026 8024,
      .unpack 3747 3748 8087,
      .pack 8088 3426 3427,
      .fma2 8089 8088 8026 8024,
      .unpack 3749 3750 8089,
      .pack 8090 3432 3434,
      .fma2 8091 8090 8026 8024,
      .unpack 3751 3752 8091,
      .pack 8092 3438 3440,
      .fma2 8093 8092 8026 8024,
      .unpack 3753 3754 8093,
      .pack 8094 3444 3446,
      .fma2 8095 8094 8026 8024,
      .unpack 3755 3756 8095,
      .pack 8096 3450 3452,
      .fma2 8097 8096 8026 8024,
      .unpack 3757 3758 8097,
      .pack 8098 3456 3458,
      .fma2 8099 8098 8026 8024,
      .unpack 3759 3760 8099,
      .pack 8100 3462 3464,
      .fma2 8101 8100 8026 8024,
      .unpack 3761 3762 8101,
      .pack 8102 3468 3470,
      .fma2 8103 8102 8026 8024,
      .unpack 3763 3764 8103,
      .pack 8104 3474 3476,
      .fma2 8105 8104 8026 8024,
      .unpack 3765 3766 8105,
      .pack 8106 3480 3482,
      .fma2 8107 8106 8026 8024,
      .unpack 3767 3768 8107,
      .pack 8108 3486 3488,
      .fma2 8109 8108 8026 8024,
      .unpack 3769 3770 8109,
      .pack 8110 3492 3494,
      .fma2 8111 8110 8026 8024,
      .unpack 3771 3772 8111,
      .pack 8112 3498 3500,
      .fma2 8113 8112 8026 8024,
      .unpack 3773 3774 8113,
      .pack 8114 3504 3506,
      .fma2 8115 8114 8026 8024,
      .unpack 3775 3776 8115,
      .pack 8116 3510 3512,
      .fma2 8117 8116 8026 8024,
      .unpack 3777 3778 8117,
      .pack 8118 3516 3518,
      .fma2 8119 8118 8026 8024,
      .unpack 3779 3780 8119,
      .pack 8120 3522 3523,
      .fma2 8121 8120 8026 8024,
      .unpack 3781 3782 8121,
      .pack 8122 3528 3530,
      .fma2 8123 8122 8026 8024,
      .unpack 3783 3784 8123,
      .pack 8124 3534 3536,
      .fma2 8125 8124 8026 8024,
      .unpack 3785 3786 8125,
      .pack 8126 3540 3542,
      .fma2 8127 8126 8026 8024,
      .unpack 3787 3788 8127,
      .pack 8128 3546 3548,
      .fma2 8129 8128 8026 8024,
      .unpack 3789 3790 8129,
      .pack 8130 3552 3554,
      .fma2 8131 8130 8026 8024,
      .unpack 3791 3792 8131,
      .pack 8132 3558 3560,
      .fma2 8133 8132 8026 8024,
      .unpack 3793 3794 8133,
      .pack 8134 3564 3566,
      .fma2 8135 8134 8026 8024,
      .unpack 3795 3796 8135,
      .pack 8136 3570 3572,
      .fma2 8137 8136 8026 8024,
      .unpack 3797 3798 8137,
      .pack 8138 3576 3578,
      .fma2 8139 8138 8026 8024,
      .unpack 3799 3800 8139,
      .pack 8140 3582 3584,
      .fma2 8141 8140 8026 8024,
      .unpack 3801 3802 8141,
      .pack 8142 3588 3590,
      .fma2 8143 8142 8026 8024,
      .unpack 3803 3804 8143,
      .pack 8144 3594 3596,
      .fma2 8145 8144 8026 8024,
      .unpack 3805 3806 8145,
      .pack 8146 3600 3602,
      .fma2 8147 8146 8026 8024,
      .unpack 3807 3808 8147,
      .pack 8148 3606 3608,
      .fma2 8149 8148 8026 8024,
      .unpack 3809 3810 8149,
      .pack 8150 3612 3614,
      .fma2 8151 8150 8026 8024,
      .unpack 3811 3812 8151,
      .pack 8152 3618 3619,
      .fma2 8153 8152 8026 8024,
      .unpack 3813 3814 8153,
      .ex2 true 1231 3687,
      .ex2 true 1232 3688,
      .ex2 true 1233 3689,
      .ex2 true 1234 3690,
      .ex2 true 1235 3691,
      .ex2 true 1236 3692,
      .ex2 true 1237 3693,
      .ex2 true 1238 3694,
      .ex2 true 1239 3695,
      .ex2 true 1240 3696,
      .ex2 true 1241 3697,
      .ex2 true 1242 3698,
      .ex2 true 1243 3699,
      .ex2 true 1244 3700,
      .ex2 true 1245 3701,
      .ex2 true 1246 3702,
      .ex2 true 1247 3703,
      .ex2 true 1248 3704,
      .ex2 true 1249 3705,
      .ex2 true 1250 3706,
      .ex2 true 1251 3707,
      .ex2 true 1252 3708,
      .ex2 true 1253 3709,
      .ex2 true 1254 3710,
      .ex2 true 1255 3711,
      .ex2 true 1256 3712,
      .ex2 true 1257 3713,
      .ex2 true 1258 3714,
      .ex2 true 1259 3715,
      .ex2 true 1260 3716,
      .ex2 true 1261 3717,
      .ex2 true 1262 3718,
      .cvtP 3815 1234 1233,
      .cvtP 3816 1232 1231,
      .pack 8154 3816 3815,
      .cvtP 3817 1238 1237,
      .cvtP 3818 1236 1235,
      .pack 8155 3818 3817,
      .cvtP 3819 1242 1241,
      .cvtP 3820 1240 1239,
      .pack 8156 3820 3819,
      .cvtP 3821 1246 1245,
      .cvtP 3822 1244 1243,
      .pack 8157 3822 3821,
      .cvtP 3823 1250 1249,
      .cvtP 3824 1248 1247,
      .pack 8158 3824 3823,
      .cvtP 3825 1254 1253,
      .cvtP 3826 1252 1251,
      .pack 8159 3826 3825,
      .cvtP 3827 1258 1257,
      .cvtP 3828 1256 1255,
      .pack 8160 3828 3827,
      .cvtP 3829 1262 1261,
      .cvtP 3830 1260 1259,
      .pack 8161 3830 3829,
      .ex2 true 1263 3719,
      .ex2 true 1264 3720,
      .ex2 true 1265 3721,
      .ex2 true 1266 3722,
      .ex2 true 1267 3723,
      .ex2 true 1268 3724,
      .ex2 true 1269 3725,
      .ex2 true 1270 3726,
      .ex2 true 1271 3727,
      .ex2 true 1272 3728,
      .ex2 true 1273 3729,
      .ex2 true 1274 3730,
      .ex2 true 1275 3731,
      .ex2 true 1276 3732,
      .ex2 true 1277 3733,
      .ex2 true 1278 3734,
      .ex2 true 1279 3735,
      .ex2 true 1280 3736,
      .ex2 true 1281 3737,
      .ex2 true 1282 3738,
      .ex2 true 1283 3739,
      .ex2 true 1284 3740,
      .ex2 true 1285 3741,
      .ex2 true 1286 3742,
      .ex2 true 1287 3743,
      .ex2 true 1288 3744,
      .ex2 true 1289 3745,
      .ex2 true 1290 3746,
      .ex2 true 1291 3747,
      .ex2 true 1292 3748,
      .ex2 true 1293 3749,
      .ex2 true 1294 3750,
      .cvtP 3831 1266 1265,
      .cvtP 3832 1264 1263,
      .pack 8162 3832 3831,
      .cvtP 3833 1270 1269,
      .cvtP 3834 1268 1267,
      .pack 8163 3834 3833,
      .cvtP 3835 1274 1273,
      .cvtP 3836 1272 1271,
      .pack 8164 3836 3835,
      .cvtP 3837 1278 1277,
      .cvtP 3838 1276 1275,
      .pack 8165 3838 3837,
      .cvtP 3839 1282 1281,
      .cvtP 3840 1280 1279,
      .pack 8166 3840 3839,
      .cvtP 3841 1286 1285,
      .cvtP 3842 1284 1283,
      .pack 8167 3842 3841,
      .cvtP 3843 1290 1289,
      .cvtP 3844 1288 1287,
      .pack 8168 3844 3843,
      .cvtP 3845 1294 1293,
      .cvtP 3846 1292 1291,
      .pack 8169 3846 3845,
      .ex2 true 1295 3751,
      .ex2 true 1296 3752,
      .ex2 true 1297 3753,
      .ex2 true 1298 3754,
      .ex2 true 1299 3755,
      .ex2 true 1300 3756,
      .ex2 true 1301 3757,
      .ex2 true 1302 3758,
      .ex2 true 1303 3759,
      .ex2 true 1304 3760,
      .ex2 true 1305 3761,
      .ex2 true 1306 3762,
      .ex2 true 1307 3763,
      .ex2 true 1308 3764,
      .ex2 true 1309 3765,
      .ex2 true 1310 3766,
      .ex2 true 1311 3767,
      .ex2 true 1312 3768,
      .ex2 true 1313 3769,
      .ex2 true 1314 3770,
      .ex2 true 1315 3771,
      .ex2 true 1316 3772,
      .ex2 true 1317 3773,
      .ex2 true 1318 3774,
      .ex2 true 1319 3775,
      .ex2 true 1320 3776,
      .ex2 true 1321 3777,
      .ex2 true 1322 3778,
      .ex2 true 1323 3779,
      .ex2 true 1324 3780,
      .ex2 true 1325 3781,
      .ex2 true 1326 3782,
      .cvtP 3847 1298 1297,
      .cvtP 3848 1296 1295,
      .pack 8170 3848 3847,
      .cvtP 3849 1302 1301,
      .cvtP 3850 1300 1299,
      .pack 8171 3850 3849,
      .cvtP 3851 1306 1305,
      .cvtP 3852 1304 1303,
      .pack 8172 3852 3851,
      .cvtP 3853 1310 1309,
      .cvtP 3854 1308 1307,
      .pack 8173 3854 3853,
      .cvtP 3855 1314 1313,
      .cvtP 3856 1312 1311,
      .pack 8174 3856 3855,
      .cvtP 3857 1318 1317,
      .cvtP 3858 1316 1315,
      .pack 8175 3858 3857,
      .cvtP 3859 1322 1321,
      .cvtP 3860 1320 1319,
      .pack 8176 3860 3859,
      .cvtP 3861 1326 1325,
      .cvtP 3862 1324 1323,
      .pack 8177 3862 3861,
      .ex2 true 1327 3783,
      .ex2 true 1328 3784,
      .ex2 true 1329 3785,
      .ex2 true 1330 3786,
      .ex2 true 1331 3787,
      .ex2 true 1332 3788,
      .ex2 true 1333 3789,
      .ex2 true 1334 3790,
      .ex2 true 1335 3791,
      .ex2 true 1336 3792,
      .ex2 true 1337 3793,
      .ex2 true 1338 3794,
      .ex2 true 1339 3795,
      .ex2 true 1340 3796,
      .ex2 true 1341 3797,
      .ex2 true 1342 3798,
      .ex2 true 1343 3799,
      .ex2 true 1344 3800,
      .ex2 true 1345 3801,
      .ex2 true 1346 3802,
      .ex2 true 1347 3803,
      .ex2 true 1348 3804,
      .ex2 true 1349 3805,
      .ex2 true 1350 3806,
      .ex2 true 1351 3807,
      .ex2 true 1352 3808,
      .ex2 true 1353 3809,
      .ex2 true 1354 3810,
      .ex2 true 1355 3811,
      .ex2 true 1356 3812,
      .ex2 true 1357 3813,
      .ex2 true 1358 3814,
      .cvtP 3863 1330 1329,
      .cvtP 3864 1328 1327,
      .pack 8178 3864 3863,
      .cvtP 3865 1334 1333,
      .cvtP 3866 1332 1331,
      .pack 8179 3866 3865,
      .cvtP 3867 1338 1337,
      .cvtP 3868 1336 1335,
      .pack 8180 3868 3867,
      .cvtP 3869 1342 1341,
      .cvtP 3870 1340 1339,
      .pack 8181 3870 3869,
      .cvtP 3871 1346 1345,
      .cvtP 3872 1344 1343,
      .pack 8182 3872 3871,
      .cvtP 3873 1350 1349,
      .cvtP 3874 1348 1347,
      .pack 8183 3874 3873,
      .cvtP 3875 1354 1353,
      .cvtP 3876 1352 1351,
      .pack 8184 3876 3875,
      .cvtP 3877 1358 1357,
      .cvtP 3878 1356 1355,
      .pack 8185 3878 3877,
      .unpack 3879 3880 8161,
      .unpack 3881 3882 8160,
      .unpack 3883 3884 8159,
      .unpack 3885 3886 8158,
      .unpack 3887 3888 8157,
      .unpack 3889 3890 8156,
      .unpack 3891 3892 8155,
      .unpack 3893 3894 8154
    ]
  ]

/-- The registers `pcsFB` reads first. -/
@[expose] def domFB : List Nat :=
  [3240, 3242, 3246, 3248, 3252, 3254, 3258, 3260, 3264, 3266, 3270, 3272, 3276, 3278,
   3282, 3284, 3288, 3290, 3294, 3296, 3300, 3302, 3306, 3308, 3312, 3314, 3318, 3320,
   3324, 3326, 3330, 3331, 3336, 3338, 3342, 3344, 3348, 3350, 3354, 3356, 3360, 3362,
   3366, 3368, 3372, 3374, 3378, 3380, 3384, 3386, 3390, 3392, 3396, 3398, 3402, 3404,
   3408, 3410, 3414, 3416, 3420, 3422, 3426, 3427, 3432, 3434, 3438, 3440, 3444, 3446,
   3450, 3452, 3456, 3458, 3462, 3464, 3468, 3470, 3474, 3476, 3480, 3482, 3486, 3488,
   3492, 3494, 3498, 3500, 3504, 3506, 3510, 3512, 3516, 3518, 3522, 3523, 3528, 3530,
   3534, 3536, 3540, 3542, 3546, 3548, 3552, 3554, 3558, 3560, 3564, 3566, 3570, 3572,
   3576, 3578, 3582, 3584, 3588, 3590, 3594, 3596, 3600, 3602, 3606, 3608, 3612, 3614,
   3618, 3619, 3685, 7132]

/-- Pieces of the stretch `FU1` (pcs 4827 to 4835). -/
@[expose] def pcsFU1 : List Piece :=
  [
    .run [
      .unpack 3895 3896 8169,
      .unpack 3897 3898 8168,
      .unpack 3899 3900 8167,
      .unpack 3901 3902 8166,
      .unpack 3903 3904 8165,
      .unpack 3905 3906 8164,
      .unpack 3907 3908 8163,
      .unpack 3909 3910 8162
    ]
  ]

/-- The registers `pcsFU1` reads first. -/
@[expose] def domFU1 : List Nat :=
  [8162, 8163, 8164, 8165, 8166, 8167, 8168, 8169]

/-- Pieces of the stretch `FU2` (pcs 4836 to 4844). -/
@[expose] def pcsFU2 : List Piece :=
  [
    .run [
      .unpack 3911 3912 8177,
      .unpack 3913 3914 8176,
      .unpack 3915 3916 8175,
      .unpack 3917 3918 8174,
      .unpack 3919 3920 8173,
      .unpack 3921 3922 8172,
      .unpack 3923 3924 8171,
      .unpack 3925 3926 8170
    ]
  ]

/-- The registers `pcsFU2` reads first. -/
@[expose] def domFU2 : List Nat :=
  [8170, 8171, 8172, 8173, 8174, 8175, 8176, 8177]

/-- Pieces of the stretch `FU3` (pcs 4848 to 4856). -/
@[expose] def pcsFU3 : List Piece :=
  [
    .run [
      .unpack 3928 3929 8185,
      .unpack 3930 3931 8184,
      .unpack 3932 3933 8183,
      .unpack 3934 3935 8182,
      .unpack 3936 3937 8181,
      .unpack 3938 3939 8180,
      .unpack 3940 3941 8179,
      .unpack 3942 3943 8178
    ]
  ]

/-- The registers `pcsFU3` reads first. -/
@[expose] def domFU3 : List Nat :=
  [8178, 8179, 8180, 8181, 8182, 8183, 8184, 8185]

/-- Pieces of the stretch `FE` (pcs 4877 to 5024). -/
@[expose] def pcsFE : List Piece :=
  [
    .run [
      .pack 8188 1231 1232,
      .pack 8189 1233 1234,
      .pack 8190 1235 1236,
      .pack 8191 1237 1238,
      .pack 8192 1239 1240,
      .add2 8193 8188 8192,
      .pack 8194 1241 1242,
      .add2 8195 8189 8194,
      .pack 8196 1243 1244,
      .add2 8197 8190 8196,
      .pack 8198 1245 1246,
      .add2 8199 8191 8198,
      .pack 8200 1247 1248,
      .add2 8201 8193 8200,
      .pack 8202 1249 1250,
      .add2 8203 8195 8202,
      .pack 8204 1251 1252,
      .add2 8205 8197 8204,
      .pack 8206 1253 1254,
      .add2 8207 8199 8206,
      .pack 8208 1255 1256,
      .add2 8209 8201 8208,
      .pack 8210 1257 1258,
      .add2 8211 8203 8210,
      .pack 8212 1259 1260,
      .add2 8213 8205 8212,
      .pack 8214 1261 1262,
      .add2 8215 8207 8214,
      .pack 8216 1263 1264,
      .add2 8217 8209 8216,
      .pack 8218 1265 1266,
      .add2 8219 8211 8218,
      .pack 8220 1267 1268,
      .add2 8221 8213 8220,
      .pack 8222 1269 1270,
      .add2 8223 8215 8222,
      .pack 8224 1271 1272,
      .add2 8225 8217 8224,
      .pack 8226 1273 1274,
      .add2 8227 8219 8226,
      .pack 8228 1275 1276,
      .add2 8229 8221 8228,
      .pack 8230 1277 1278,
      .add2 8231 8223 8230,
      .pack 8232 1279 1280,
      .add2 8233 8225 8232,
      .pack 8234 1281 1282,
      .add2 8235 8227 8234,
      .pack 8236 1283 1284,
      .add2 8237 8229 8236,
      .pack 8238 1285 1286,
      .add2 8239 8231 8238,
      .pack 8240 1287 1288,
      .add2 8241 8233 8240,
      .pack 8242 1289 1290,
      .add2 8243 8235 8242,
      .pack 8244 1291 1292,
      .add2 8245 8237 8244,
      .pack 8246 1293 1294,
      .add2 8247 8239 8246,
      .pack 8248 1295 1296,
      .add2 8249 8241 8248,
      .pack 8250 1297 1298,
      .add2 8251 8243 8250,
      .pack 8252 1299 1300,
      .add2 8253 8245 8252,
      .pack 8254 1301 1302,
      .add2 8255 8247 8254,
      .pack 8256 1303 1304,
      .add2 8257 8249 8256,
      .pack 8258 1305 1306,
      .add2 8259 8251 8258,
      .pack 8260 1307 1308,
      .add2 8261 8253 8260,
      .pack 8262 1309 1310,
      .add2 8263 8255 8262,
      .pack 8264 1311 1312,
      .add2 8265 8257 8264,
      .pack 8266 1313 1314,
      .add2 8267 8259 8266,
      .pack 8268 1315 1316,
      .add2 8269 8261 8268,
      .pack 8270 1317 1318,
      .add2 8271 8263 8270,
      .pack 8272 1319 1320,
      .add2 8273 8265 8272,
      .pack 8274 1321 1322,
      .add2 8275 8267 8274,
      .pack 8276 1323 1324,
      .add2 8277 8269 8276,
      .pack 8278 1325 1326,
      .add2 8279 8271 8278,
      .pack 8280 1327 1328,
      .add2 8281 8273 8280,
      .pack 8282 1329 1330,
      .add2 8283 8275 8282,
      .pack 8284 1331 1332,
      .add2 8285 8277 8284,
      .pack 8286 1333 1334,
      .add2 8287 8279 8286,
      .pack 8288 1335 1336,
      .add2 8289 8281 8288,
      .pack 8290 1337 1338,
      .add2 8291 8283 8290,
      .pack 8292 1339 1340,
      .add2 8293 8285 8292,
      .pack 8294 1341 1342,
      .add2 8295 8287 8294,
      .pack 8296 1343 1344,
      .add2 8297 8289 8296,
      .pack 8298 1345 1346,
      .add2 8299 8291 8298,
      .pack 8300 1347 1348,
      .add2 8301 8293 8300,
      .pack 8302 1349 1350,
      .add2 8303 8295 8302,
      .pack 8304 1351 1352,
      .add2 8305 8297 8304,
      .pack 8306 1353 1354,
      .add2 8307 8299 8306,
      .pack 8308 1355 1356,
      .add2 8309 8301 8308,
      .pack 8310 1357 1358,
      .add2 8311 8303 8310,
      .add2 8312 8305 8307,
      .add2 8313 8309 8311,
      .add2 8314 8312 8313,
      .unpack 3952 3953 8314,
      .add 7257 3952 3953,
      .opq [3954],
      .opq [3955],
      .opq [1359],
      .opq [3956],
      .opq [3957],
      .opq [3958],
      .opq [3959],
      .opq [3960],
      .opq [3961],
      .opq [627],
      .setpImm .lt .s 628 3956 (0),
      .opq [629],
      .opq [3962],
      .opq [1360],
      .opq [3963],
      .setpImm .lt .s 630 3963 (1),
      .movI 7258 (1),
      .mov 7253 7258
    ]
  ]

/-- The registers `pcsFE` reads first. -/
@[expose] def domFE : List Nat :=
  [1231, 1232, 1233, 1234, 1235, 1236, 1237, 1238, 1239, 1240, 1241, 1242, 1243, 1244,
   1245, 1246, 1247, 1248, 1249, 1250, 1251, 1252, 1253, 1254, 1255, 1256, 1257, 1258,
   1259, 1260, 1261, 1262, 1263, 1264, 1265, 1266, 1267, 1268, 1269, 1270, 1271, 1272,
   1273, 1274, 1275, 1276, 1277, 1278, 1279, 1280, 1281, 1282, 1283, 1284, 1285, 1286,
   1287, 1288, 1289, 1290, 1291, 1292, 1293, 1294, 1295, 1296, 1297, 1298, 1299, 1300,
   1301, 1302, 1303, 1304, 1305, 1306, 1307, 1308, 1309, 1310, 1311, 1312, 1313, 1314,
   1315, 1316, 1317, 1318, 1319, 1320, 1321, 1322, 1323, 1324, 1325, 1326, 1327, 1328,
   1329, 1330, 1331, 1332, 1333, 1334, 1335, 1336, 1337, 1338, 1339, 1340, 1341, 1342,
   1343, 1344, 1345, 1346, 1347, 1348, 1349, 1350, 1351, 1352, 1353, 1354, 1355, 1356,
   1357, 1358]

/-- Pieces of the stretch `BA` (pcs 5279 to 5682). -/
@[expose] def pcsBA (sregv : Nat) : List Piece :=
  [
    .run [
      .widen 4239 921,
      .widen 4240 920,
      .pack 8316 4239 4240,
      .fma2 8317 8316 7896 7367,
      .widen 4241 919,
      .widen 4242 918,
      .pack 8318 4241 4242,
      .fma2 8319 8318 7896 7368,
      .widen 4243 917,
      .widen 4244 916,
      .pack 8320 4243 4244,
      .fma2 8321 8320 7896 7369,
      .widen 4245 915,
      .widen 4246 914,
      .pack 8322 4245 4246,
      .fma2 8323 8322 7896 7370,
      .widen 4247 929,
      .widen 4248 928,
      .pack 8324 4247 4248,
      .fma2 8325 8324 7896 7371,
      .widen 4249 927,
      .widen 4250 926,
      .pack 8326 4249 4250,
      .fma2 8327 8326 7896 7372,
      .widen 4251 925,
      .widen 4252 924,
      .pack 8328 4251 4252,
      .fma2 8329 8328 7896 7373,
      .widen 4253 923,
      .widen 4254 922,
      .pack 8330 4253 4254,
      .fma2 8331 8330 7896 7374,
      .widen 4255 937,
      .widen 4256 936,
      .pack 8332 4255 4256,
      .fma2 8333 8332 7896 7375,
      .widen 4257 935,
      .widen 4258 934,
      .pack 8334 4257 4258,
      .fma2 8335 8334 7896 7376,
      .widen 4259 933,
      .widen 4260 932,
      .pack 8336 4259 4260,
      .fma2 8337 8336 7896 7377,
      .widen 4261 931,
      .widen 4262 930,
      .pack 8338 4261 4262,
      .fma2 8339 8338 7896 7378,
      .widen 4263 945,
      .widen 4264 944,
      .pack 8340 4263 4264,
      .fma2 8341 8340 7896 7379,
      .widen 4265 943,
      .widen 4266 942,
      .pack 8342 4265 4266,
      .fma2 8343 8342 7896 7380,
      .widen 4267 941,
      .widen 4268 940,
      .pack 8344 4267 4268,
      .fma2 8345 8344 7896 7381,
      .widen 4269 939,
      .widen 4270 938,
      .pack 8346 4269 4270,
      .fma2 8347 8346 7896 7382,
      .widen 4271 953,
      .widen 4272 952,
      .pack 8348 4271 4272,
      .fma2 8349 8348 7896 7383,
      .widen 4273 951,
      .widen 4274 950,
      .pack 8350 4273 4274,
      .fma2 8351 8350 7896 7384,
      .widen 4275 949,
      .widen 4276 948,
      .pack 8352 4275 4276,
      .fma2 8353 8352 7896 7385,
      .widen 4277 947,
      .widen 4278 946,
      .pack 8354 4277 4278,
      .fma2 8355 8354 7896 7386,
      .widen 4279 961,
      .widen 4280 960,
      .pack 8356 4279 4280,
      .fma2 8357 8356 7896 7387,
      .widen 4281 959,
      .widen 4282 958,
      .pack 8358 4281 4282,
      .fma2 8359 8358 7896 7388,
      .widen 4283 957,
      .widen 4284 956,
      .pack 8360 4283 4284,
      .fma2 8361 8360 7896 7389,
      .widen 4285 955,
      .widen 4286 954,
      .pack 8362 4285 4286,
      .fma2 8363 8362 7896 7390,
      .widen 4287 969,
      .widen 4288 968,
      .pack 8364 4287 4288,
      .fma2 8365 8364 7896 7391,
      .widen 4289 967,
      .widen 4290 966,
      .pack 8366 4289 4290,
      .fma2 8367 8366 7896 7392,
      .widen 4291 965,
      .widen 4292 964,
      .pack 8368 4291 4292,
      .fma2 8369 8368 7896 7393,
      .widen 4293 963,
      .widen 4294 962,
      .pack 8370 4293 4294,
      .fma2 8371 8370 7896 7394,
      .widen 4295 977,
      .widen 4296 976,
      .pack 8372 4295 4296,
      .fma2 8373 8372 7896 7395,
      .widen 4297 975,
      .widen 4298 974,
      .pack 8374 4297 4298,
      .fma2 8375 8374 7896 7396,
      .widen 4299 973,
      .widen 4300 972,
      .pack 8376 4299 4300,
      .fma2 8377 8376 7896 7397,
      .widen 4301 971,
      .widen 4302 970,
      .pack 8378 4301 4302,
      .fma2 8379 8378 7896 7398,
      .widen 4303 985,
      .widen 4304 984,
      .pack 8380 4303 4304,
      .fma2 8381 8380 7896 7399,
      .widen 4305 983,
      .widen 4306 982,
      .pack 8382 4305 4306,
      .fma2 8383 8382 7896 7400,
      .widen 4307 981,
      .widen 4308 980,
      .pack 8384 4307 4308,
      .fma2 8385 8384 7896 7401,
      .widen 4309 979,
      .widen 4310 978,
      .pack 8386 4309 4310,
      .fma2 8387 8386 7896 7402,
      .widen 4311 993,
      .widen 4312 992,
      .pack 8388 4311 4312,
      .fma2 8389 8388 7896 7403,
      .widen 4313 991,
      .widen 4314 990,
      .pack 8390 4313 4314,
      .fma2 8391 8390 7896 7404,
      .widen 4315 989,
      .widen 4316 988,
      .pack 8392 4315 4316,
      .fma2 8393 8392 7896 7405,
      .widen 4317 987,
      .widen 4318 986,
      .pack 8394 4317 4318,
      .fma2 8395 8394 7896 7406,
      .widen 4319 1001,
      .widen 4320 1000,
      .pack 8396 4319 4320,
      .fma2 8397 8396 7896 7407,
      .widen 4321 999,
      .widen 4322 998,
      .pack 8398 4321 4322,
      .fma2 8399 8398 7896 7408,
      .widen 4323 997,
      .widen 4324 996,
      .pack 8400 4323 4324,
      .fma2 8401 8400 7896 7409,
      .widen 4325 995,
      .widen 4326 994,
      .pack 8402 4325 4326,
      .fma2 8403 8402 7896 7410,
      .widen 4327 1009,
      .widen 4328 1008,
      .pack 8404 4327 4328,
      .fma2 8405 8404 7896 7411,
      .widen 4329 1007,
      .widen 4330 1006,
      .pack 8406 4329 4330,
      .fma2 8407 8406 7896 7412,
      .widen 4331 1005,
      .widen 4332 1004,
      .pack 8408 4331 4332,
      .fma2 8409 8408 7896 7413,
      .widen 4333 1003,
      .widen 4334 1002,
      .pack 8410 4333 4334,
      .fma2 8411 8410 7896 7414,
      .widen 4335 1017,
      .widen 4336 1016,
      .pack 8412 4335 4336,
      .fma2 8413 8412 7896 7415,
      .widen 4337 1015,
      .widen 4338 1014,
      .pack 8414 4337 4338,
      .fma2 8415 8414 7896 7416,
      .widen 4339 1013,
      .widen 4340 1012,
      .pack 8416 4339 4340,
      .fma2 8417 8416 7896 7417,
      .widen 4341 1011,
      .widen 4342 1010,
      .pack 8418 4341 4342,
      .fma2 8419 8418 7896 7418,
      .widen 4343 1025,
      .widen 4344 1024,
      .pack 8420 4343 4344,
      .fma2 8421 8420 7896 7419,
      .widen 4345 1023,
      .widen 4346 1022,
      .pack 8422 4345 4346,
      .fma2 8423 8422 7896 7420,
      .widen 4347 1021,
      .widen 4348 1020,
      .pack 8424 4347 4348,
      .fma2 8425 8424 7896 7421,
      .widen 4349 1019,
      .widen 4350 1018,
      .pack 8426 4349 4350,
      .fma2 8427 8426 7896 7422,
      .widen 4351 1033,
      .widen 4352 1032,
      .pack 8428 4351 4352,
      .fma2 8429 8428 7896 7423,
      .widen 4353 1031,
      .widen 4354 1030,
      .pack 8430 4353 4354,
      .fma2 8431 8430 7896 7424,
      .widen 4355 1029,
      .widen 4356 1028,
      .pack 8432 4355 4356,
      .fma2 8433 8432 7896 7425,
      .widen 4357 1027,
      .widen 4358 1026,
      .pack 8434 4357 4358,
      .fma2 8435 8434 7896 7426,
      .widen 4359 1041,
      .widen 4360 1040,
      .pack 8436 4359 4360,
      .fma2 8437 8436 7896 7427,
      .widen 4361 1039,
      .widen 4362 1038,
      .pack 8438 4361 4362,
      .fma2 8439 8438 7896 7428,
      .widen 4363 1037,
      .widen 4364 1036,
      .pack 8440 4363 4364,
      .fma2 8441 8440 7896 7429,
      .widen 4365 1035,
      .widen 4366 1034,
      .pack 8442 4365 4366,
      .fma2 8443 8442 7896 7430,
      .opq [634],
      .unpack 4367 4368 8317,
      .max 4369 7251 4367 (some 4368),
      .unpack 4370 4371 8319,
      .max 4372 4370 4371 none,
      .unpack 4373 4374 8321,
      .max 4375 4373 4374 none,
      .unpack 4376 4377 8323,
      .max 4378 4376 4377 none,
      .unpack 4379 4380 8325,
      .max 4381 4369 4379 (some 4380),
      .unpack 4382 4383 8327,
      .max 4384 4372 4382 (some 4383),
      .unpack 4385 4386 8329,
      .max 4387 4375 4385 (some 4386),
      .unpack 4388 4389 8331,
      .max 4390 4378 4388 (some 4389),
      .unpack 4391 4392 8333,
      .max 4393 4381 4391 (some 4392),
      .unpack 4394 4395 8335,
      .max 4396 4384 4394 (some 4395),
      .unpack 4397 4398 8337,
      .max 4399 4387 4397 (some 4398),
      .unpack 4400 4401 8339,
      .max 4402 4390 4400 (some 4401),
      .unpack 4403 4404 8341,
      .max 4405 4393 4403 (some 4404),
      .unpack 4406 4407 8343,
      .max 4408 4396 4406 (some 4407),
      .unpack 4409 4410 8345,
      .max 4411 4399 4409 (some 4410),
      .unpack 4412 4413 8347,
      .max 4414 4402 4412 (some 4413),
      .unpack 4415 4416 8349,
      .max 4417 4405 4415 (some 4416),
      .unpack 4418 4419 8351,
      .max 4420 4408 4418 (some 4419),
      .unpack 4421 4422 8353,
      .max 4423 4411 4421 (some 4422),
      .unpack 4424 4425 8355,
      .max 4426 4414 4424 (some 4425),
      .unpack 4427 4428 8357,
      .max 4429 4417 4427 (some 4428),
      .unpack 4430 4431 8359,
      .max 4432 4420 4430 (some 4431),
      .unpack 4433 4434 8361,
      .max 4435 4423 4433 (some 4434),
      .unpack 4436 4437 8363,
      .max 4438 4426 4436 (some 4437),
      .unpack 4439 4440 8365,
      .max 4441 4429 4439 (some 4440),
      .unpack 4442 4443 8367,
      .max 4444 4432 4442 (some 4443),
      .unpack 4445 4446 8369,
      .max 4447 4435 4445 (some 4446),
      .unpack 4448 4449 8371,
      .max 4450 4438 4448 (some 4449),
      .unpack 4451 4452 8373,
      .max 4453 4441 4451 (some 4452),
      .unpack 4454 4455 8375,
      .max 4456 4444 4454 (some 4455),
      .unpack 4457 4458 8377,
      .max 4459 4447 4457 (some 4458),
      .unpack 4460 4461 8379,
      .max 4462 4450 4460 (some 4461),
      .unpack 4463 4464 8381,
      .max 4465 4453 4463 (some 4464),
      .unpack 4466 4467 8383,
      .max 4468 4456 4466 (some 4467),
      .unpack 4469 4470 8385,
      .max 4471 4459 4469 (some 4470),
      .unpack 4472 4473 8387,
      .max 4474 4462 4472 (some 4473),
      .unpack 4475 4476 8389,
      .max 4477 4465 4475 (some 4476),
      .unpack 4478 4479 8391,
      .max 4480 4468 4478 (some 4479),
      .unpack 4481 4482 8393,
      .max 4483 4471 4481 (some 4482),
      .unpack 4484 4485 8395,
      .max 4486 4474 4484 (some 4485),
      .unpack 4487 4488 8397,
      .max 4489 4477 4487 (some 4488),
      .unpack 4490 4491 8399,
      .max 4492 4480 4490 (some 4491),
      .unpack 4493 4494 8401,
      .max 4495 4483 4493 (some 4494),
      .unpack 4496 4497 8403,
      .max 4498 4486 4496 (some 4497),
      .unpack 4499 4500 8405,
      .max 4501 4489 4499 (some 4500),
      .unpack 4502 4503 8407,
      .max 4504 4492 4502 (some 4503),
      .unpack 4505 4506 8409,
      .max 4507 4495 4505 (some 4506),
      .unpack 4508 4509 8411,
      .max 4510 4498 4508 (some 4509),
      .unpack 4511 4512 8413,
      .max 4513 4501 4511 (some 4512),
      .unpack 4514 4515 8415,
      .max 4516 4504 4514 (some 4515),
      .unpack 4517 4518 8417,
      .max 4519 4507 4517 (some 4518),
      .unpack 4520 4521 8419,
      .max 4522 4510 4520 (some 4521),
      .unpack 4523 4524 8421,
      .max 4525 4513 4523 (some 4524),
      .unpack 4526 4527 8423,
      .max 4528 4516 4526 (some 4527),
      .unpack 4529 4530 8425,
      .max 4531 4519 4529 (some 4530),
      .unpack 4532 4533 8427,
      .max 4534 4522 4532 (some 4533),
      .unpack 4535 4536 8429,
      .max 4537 4525 4535 (some 4536),
      .unpack 4538 4539 8431,
      .max 4540 4528 4538 (some 4539),
      .unpack 4541 4542 8433,
      .max 4543 4531 4541 (some 4542),
      .unpack 4544 4545 8435,
      .max 4546 4534 4544 (some 4545),
      .unpack 4547 4548 8437,
      .max 4549 4537 4547 (some 4548),
      .unpack 4550 4551 8439,
      .max 4552 4540 4550 (some 4551),
      .unpack 4553 4554 8441,
      .max 4555 4543 4553 (some 4554),
      .unpack 4556 4557 8443,
      .max 4558 4546 4556 (some 4557),
      .max 4559 4549 4552 none,
      .max 4560 4559 4555 (some 4558),
      .setp (.unord .ne) 635 4560 4286578688,
      .selp 4561 (.reg 4560) (.f32imm 0) 635,
      .sub 4562 7251 4561,
      .mul 4563 7132 4562,
      .ex2 true 4564 4563,
      .setp (.ord .ge) 636 4563 3238002688,
      .selp 7256 (.reg 7251) (.reg 4560) 636,
      .selp 4565 (.reg 7251) (.reg 4561) 636,
      .selp 1362 (.f32imm 1065353216) (.reg 4564) 636,
      .setpImm .gt .s 637 1062 (3),
      .opq [4566],
      .movS 4567 ⟨.tid, (some .x)⟩ sregv,
      .andImm 4568 4567 (127),
      .opq [4569],
      .opq [4570],
      .opq [4571]
    ]
  ]

/-- The registers `pcsBA` reads first. -/
@[expose] def domBA : List Nat :=
  [914, 915, 916, 917, 918, 919, 920, 921, 922, 923, 924, 925, 926, 927,
   928, 929, 930, 931, 932, 933, 934, 935, 936, 937, 938, 939, 940, 941,
   942, 943, 944, 945, 946, 947, 948, 949, 950, 951, 952, 953, 954, 955,
   956, 957, 958, 959, 960, 961, 962, 963, 964, 965, 966, 967, 968, 969,
   970, 971, 972, 973, 974, 975, 976, 977, 978, 979, 980, 981, 982, 983,
   984, 985, 986, 987, 988, 989, 990, 991, 992, 993, 994, 995, 996, 997,
   998, 999, 1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011,
   1012, 1013, 1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023, 1024, 1025,
   1026, 1027, 1028, 1029, 1030, 1031, 1032, 1033, 1034, 1035, 1036, 1037, 1038, 1039,
   1040, 1041, 1062, 7132, 7251, 7367, 7368, 7369, 7370, 7371, 7372, 7373, 7374, 7375,
   7376, 7377, 7378, 7379, 7380, 7381, 7382, 7383, 7384, 7385, 7386, 7387, 7388, 7389,
   7390, 7391, 7392, 7393, 7394, 7395, 7396, 7397, 7398, 7399, 7400, 7401, 7402, 7403,
   7404, 7405, 7406, 7407, 7408, 7409, 7410, 7411, 7412, 7413, 7414, 7415, 7416, 7417,
   7418, 7419, 7420, 7421, 7422, 7423, 7424, 7425, 7426, 7427, 7428, 7429, 7430, 7896]

/-- Pieces of the stretch `BB` (pcs 5684 to 5815). -/
@[expose] def pcsBB : List Piece :=
  [
    .run [
      .mul 4572 4565 1230,
      .pack 8444 4572 4572,
      .pack 8445 7132 7132,
      .fma2 8446 8317 8445 8444,
      .unpack 1363 1364 8446,
      .fma2 8447 8319 8445 8444,
      .unpack 1365 1366 8447,
      .fma2 8448 8321 8445 8444,
      .unpack 1367 1368 8448,
      .fma2 8449 8323 8445 8444,
      .unpack 1369 1370 8449,
      .fma2 8450 8325 8445 8444,
      .unpack 1371 1372 8450,
      .fma2 8451 8327 8445 8444,
      .unpack 1373 1374 8451,
      .fma2 8452 8329 8445 8444,
      .unpack 1375 1376 8452,
      .fma2 8453 8331 8445 8444,
      .unpack 1377 1378 8453,
      .fma2 8454 8333 8445 8444,
      .unpack 1379 1380 8454,
      .fma2 8455 8335 8445 8444,
      .unpack 1381 1382 8455,
      .fma2 8456 8337 8445 8444,
      .unpack 1383 1384 8456,
      .fma2 8457 8339 8445 8444,
      .unpack 1385 1386 8457,
      .fma2 8458 8341 8445 8444,
      .unpack 1387 1388 8458,
      .fma2 8459 8343 8445 8444,
      .unpack 1389 1390 8459,
      .fma2 8460 8345 8445 8444,
      .unpack 1391 1392 8460,
      .fma2 8461 8347 8445 8444,
      .unpack 1393 1394 8461,
      .fma2 8462 8349 8445 8444,
      .unpack 1395 1396 8462,
      .fma2 8463 8351 8445 8444,
      .unpack 1397 1398 8463,
      .fma2 8464 8353 8445 8444,
      .unpack 1399 1400 8464,
      .fma2 8465 8355 8445 8444,
      .unpack 1401 1402 8465,
      .fma2 8466 8357 8445 8444,
      .unpack 1403 1404 8466,
      .fma2 8467 8359 8445 8444,
      .unpack 1405 1406 8467,
      .fma2 8468 8361 8445 8444,
      .unpack 1407 1408 8468,
      .fma2 8469 8363 8445 8444,
      .unpack 1409 1410 8469,
      .fma2 8470 8365 8445 8444,
      .unpack 1411 1412 8470,
      .fma2 8471 8367 8445 8444,
      .unpack 1413 1414 8471,
      .fma2 8472 8369 8445 8444,
      .unpack 1415 1416 8472,
      .fma2 8473 8371 8445 8444,
      .unpack 1417 1418 8473,
      .fma2 8474 8373 8445 8444,
      .unpack 1419 1420 8474,
      .fma2 8475 8375 8445 8444,
      .unpack 1421 1422 8475,
      .fma2 8476 8377 8445 8444,
      .unpack 1423 1424 8476,
      .fma2 8477 8379 8445 8444,
      .unpack 1425 1426 8477,
      .fma2 8478 8381 8445 8444,
      .unpack 1427 1428 8478,
      .fma2 8479 8383 8445 8444,
      .unpack 1429 1430 8479,
      .fma2 8480 8385 8445 8444,
      .unpack 1431 1432 8480,
      .fma2 8481 8387 8445 8444,
      .unpack 1433 1434 8481,
      .fma2 8482 8389 8445 8444,
      .unpack 1435 1436 8482,
      .fma2 8483 8391 8445 8444,
      .unpack 1437 1438 8483,
      .fma2 8484 8393 8445 8444,
      .unpack 1439 1440 8484,
      .fma2 8485 8395 8445 8444,
      .unpack 1441 1442 8485,
      .fma2 8486 8397 8445 8444,
      .unpack 1443 1444 8486,
      .fma2 8487 8399 8445 8444,
      .unpack 1445 1446 8487,
      .fma2 8488 8401 8445 8444,
      .unpack 1447 1448 8488,
      .fma2 8489 8403 8445 8444,
      .unpack 1449 1450 8489,
      .fma2 8490 8405 8445 8444,
      .unpack 1451 1452 8490,
      .fma2 8491 8407 8445 8444,
      .unpack 1453 1454 8491,
      .fma2 8492 8409 8445 8444,
      .unpack 1455 1456 8492,
      .fma2 8493 8411 8445 8444,
      .unpack 1457 1458 8493,
      .fma2 8494 8413 8445 8444,
      .unpack 1459 1460 8494,
      .fma2 8495 8415 8445 8444,
      .unpack 1461 1462 8495,
      .fma2 8496 8417 8445 8444,
      .unpack 1463 1464 8496,
      .fma2 8497 8419 8445 8444,
      .unpack 1465 1466 8497,
      .fma2 8498 8421 8445 8444,
      .unpack 1467 1468 8498,
      .fma2 8499 8423 8445 8444,
      .unpack 1469 1470 8499,
      .fma2 8500 8425 8445 8444,
      .unpack 1471 1472 8500,
      .fma2 8501 8427 8445 8444,
      .unpack 1473 1474 8501,
      .fma2 8502 8429 8445 8444,
      .unpack 1475 1476 8502,
      .fma2 8503 8431 8445 8444,
      .unpack 1477 1478 8503,
      .fma2 8504 8433 8445 8444,
      .unpack 1479 1480 8504,
      .fma2 8505 8435 8445 8444,
      .unpack 1481 1482 8505,
      .fma2 8506 8437 8445 8444,
      .unpack 1483 1484 8506,
      .fma2 8507 8439 8445 8444,
      .unpack 1485 1486 8507,
      .fma2 8508 8441 8445 8444,
      .unpack 1487 1488 8508,
      .fma2 8509 8443 8445 8444,
      .unpack 1489 1490 8509
    ]
  ]

/-- The registers `pcsBB` reads first. -/
@[expose] def domBB : List Nat :=
  [1230, 4565, 7132, 8317, 8319, 8321, 8323, 8325, 8327, 8329, 8331, 8333, 8335, 8337,
   8339, 8341, 8343, 8345, 8347, 8349, 8351, 8353, 8355, 8357, 8359, 8361, 8363, 8365,
   8367, 8369, 8371, 8373, 8375, 8377, 8379, 8381, 8383, 8385, 8387, 8389, 8391, 8393,
   8395, 8397, 8399, 8401, 8403, 8405, 8407, 8409, 8411, 8413, 8415, 8417, 8419, 8421,
   8423, 8425, 8427, 8429, 8431, 8433, 8435, 8437, 8439, 8441, 8443]

/-- Pieces of the stretch `BpA` (pcs 5816 to 5976). -/
@[expose] def pcsBpA : List Piece :=
  [
    .run [
      .ex2 true 4573 1363,
      .ex2 true 4574 1364,
      .ex2 true 4575 1365,
      .ex2 true 4576 1366,
      .ex2 true 4577 1367,
      .ex2 true 4578 1368,
      .ex2 true 4579 1369,
      .ex2 true 4580 1370,
      .ex2 true 4581 1371,
      .ex2 true 4582 1372,
      .ex2 true 4583 1373,
      .ex2 true 4584 1374,
      .ex2 true 4585 1375,
      .ex2 true 4586 1376,
      .ex2 true 4587 1377,
      .ex2 true 4588 1378,
      .ex2 true 4589 1379,
      .ex2 true 4590 1380,
      .ex2 true 4591 1381,
      .ex2 true 4592 1382,
      .ex2 true 4593 1383,
      .ex2 true 4594 1384,
      .ex2 true 4595 1385,
      .ex2 true 4596 1386,
      .ex2 true 4597 1387,
      .ex2 true 4598 1388,
      .ex2 true 4599 1389,
      .ex2 true 4600 1390,
      .ex2 true 4601 1391,
      .ex2 true 4602 1392,
      .ex2 true 4603 1393,
      .ex2 true 4604 1394,
      .pack 9572 1489 1490,
      .pack 9571 1487 1488,
      .pack 9570 1485 1486,
      .pack 9569 1483 1484,
      .pack 9568 1481 1482,
      .pack 9567 1479 1480,
      .pack 9566 1477 1478,
      .pack 9565 1475 1476,
      .pack 9564 1473 1474,
      .pack 9563 1471 1472,
      .pack 9562 1469 1470,
      .pack 9561 1467 1468,
      .pack 9560 1465 1466,
      .pack 9559 1463 1464,
      .pack 9558 1461 1462,
      .pack 9557 1459 1460,
      .pack 9588 4603 4604,
      .pack 9587 4601 4602,
      .pack 9586 4599 4600,
      .pack 9585 4597 4598,
      .pack 9584 4595 4596,
      .pack 9583 4593 4594,
      .pack 9582 4591 4592,
      .pack 9581 4589 4590,
      .pack 9580 4587 4588,
      .pack 9579 4585 4586,
      .pack 9578 4583 4584,
      .pack 9577 4581 4582,
      .pack 9576 4579 4580,
      .pack 9575 4577 4578,
      .pack 9574 4575 4576,
      .pack 9573 4573 4574,
      .ex2 true 4605 1395,
      .ex2 true 4606 1396,
      .pack 9589 4605 4606,
      .ex2 true 4607 1397,
      .ex2 true 4608 1398,
      .pack 9590 4607 4608,
      .ex2 true 4609 1399,
      .ex2 true 4610 1400,
      .pack 9591 4609 4610,
      .ex2 true 4611 1401,
      .ex2 true 4612 1402,
      .pack 9592 4611 4612,
      .ex2 true 4613 1403,
      .ex2 true 4614 1404,
      .pack 9593 4613 4614,
      .ex2 true 4615 1405,
      .ex2 true 4616 1406,
      .pack 9594 4615 4616,
      .ex2 true 4617 1407,
      .ex2 true 4618 1408,
      .pack 9595 4617 4618,
      .ex2 true 4619 1409,
      .ex2 true 4620 1410,
      .pack 9596 4619 4620,
      .ex2 true 4621 1411,
      .ex2 true 4622 1412,
      .pack 9597 4621 4622,
      .ex2 true 4623 1413,
      .ex2 true 4624 1414,
      .pack 9598 4623 4624,
      .ex2 true 4625 1415,
      .ex2 true 4626 1416,
      .pack 9599 4625 4626,
      .ex2 true 4627 1417,
      .ex2 true 4628 1418,
      .pack 9600 4627 4628,
      .ex2 true 4629 1419,
      .ex2 true 4630 1420,
      .pack 9601 4629 4630,
      .ex2 true 4631 1421,
      .ex2 true 4632 1422,
      .pack 9602 4631 4632,
      .ex2 true 4633 1423,
      .ex2 true 4634 1424,
      .pack 9603 4633 4634,
      .ex2 true 4635 1425,
      .ex2 true 4636 1426,
      .pack 9604 4635 4636,
      .ex2 true 4637 1427,
      .ex2 true 4638 1428,
      .pack 9541 4637 4638,
      .ex2 true 4639 1429,
      .ex2 true 4640 1430,
      .pack 9542 4639 4640,
      .ex2 true 4641 1431,
      .ex2 true 4642 1432,
      .pack 9543 4641 4642,
      .ex2 true 4643 1433,
      .ex2 true 4644 1434,
      .pack 9544 4643 4644,
      .ex2 true 4645 1435,
      .ex2 true 4646 1436,
      .pack 9545 4645 4646,
      .ex2 true 4647 1437,
      .ex2 true 4648 1438,
      .pack 9546 4647 4648,
      .ex2 true 4649 1439,
      .ex2 true 4650 1440,
      .pack 9547 4649 4650,
      .ex2 true 4651 1441,
      .ex2 true 4652 1442,
      .pack 9548 4651 4652,
      .ex2 true 4653 1443,
      .ex2 true 4654 1444,
      .pack 9549 4653 4654,
      .ex2 true 4655 1445,
      .ex2 true 4656 1446,
      .pack 9550 4655 4656,
      .ex2 true 4657 1447,
      .ex2 true 4658 1448,
      .pack 9551 4657 4658,
      .ex2 true 4659 1449,
      .ex2 true 4660 1450,
      .pack 9552 4659 4660,
      .ex2 true 4661 1451,
      .ex2 true 4662 1452,
      .pack 9553 4661 4662,
      .ex2 true 4663 1453,
      .ex2 true 4664 1454,
      .pack 9554 4663 4664,
      .ex2 true 4665 1455,
      .ex2 true 4666 1456,
      .pack 9555 4665 4666,
      .ex2 true 4667 1457,
      .ex2 true 7252 1458,
      .pack 9556 4667 1458
    ]
  ]

/-- The registers `pcsBpA` reads first. -/
@[expose] def domBpA : List Nat :=
  [1363, 1364, 1365, 1366, 1367, 1368, 1369, 1370, 1371, 1372, 1373, 1374, 1375, 1376,
   1377, 1378, 1379, 1380, 1381, 1382, 1383, 1384, 1385, 1386, 1387, 1388, 1389, 1390,
   1391, 1392, 1393, 1394, 1395, 1396, 1397, 1398, 1399, 1400, 1401, 1402, 1403, 1404,
   1405, 1406, 1407, 1408, 1409, 1410, 1411, 1412, 1413, 1414, 1415, 1416, 1417, 1418,
   1419, 1420, 1421, 1422, 1423, 1424, 1425, 1426, 1427, 1428, 1429, 1430, 1431, 1432,
   1433, 1434, 1435, 1436, 1437, 1438, 1439, 1440, 1441, 1442, 1443, 1444, 1445, 1446,
   1447, 1448, 1449, 1450, 1451, 1452, 1453, 1454, 1455, 1456, 1457, 1458, 1459, 1460,
   1461, 1462, 1463, 1464, 1465, 1466, 1467, 1468, 1469, 1470, 1471, 1472, 1473, 1474,
   1475, 1476, 1477, 1478, 1479, 1480, 1481, 1482, 1483, 1484, 1485, 1486, 1487, 1488,
   1489, 1490]

/-- Pieces of the stretch `BpB` (pcs 5977 to 6299). -/
@[expose] def pcsBpB : List Piece :=
  [
    .run [
      .ex2 true 4715 1363,
      .ex2 true 4716 1364,
      .ex2 true 4717 1365,
      .ex2 true 4718 1366,
      .ex2 true 4719 1367,
      .ex2 true 4720 1368,
      .ex2 true 4721 1369,
      .ex2 true 4722 1370,
      .ex2 true 4723 1371,
      .ex2 true 4724 1372,
      .ex2 true 4725 1373,
      .ex2 true 4726 1374,
      .ex2 true 4727 1375,
      .ex2 true 4728 1376,
      .ex2 true 4729 1377,
      .ex2 true 4730 1378,
      .ex2 true 4731 1379,
      .ex2 true 4732 1380,
      .ex2 true 4733 1381,
      .ex2 true 4734 1382,
      .ex2 true 4735 1383,
      .ex2 true 4736 1384,
      .ex2 true 4737 1385,
      .ex2 true 4738 1386,
      .ex2 true 4739 1387,
      .ex2 true 4740 1388,
      .ex2 true 4741 1389,
      .ex2 true 4742 1390,
      .ex2 true 4743 1391,
      .ex2 true 4744 1392,
      .ex2 true 4745 1393,
      .ex2 true 4746 1394,
      .pack 9572 1489 1490,
      .pack 9571 1487 1488,
      .pack 9570 1485 1486,
      .pack 9569 1483 1484,
      .pack 9568 1481 1482,
      .pack 9567 1479 1480,
      .pack 9566 1477 1478,
      .pack 9565 1475 1476,
      .pack 9564 1473 1474,
      .pack 9563 1471 1472,
      .pack 9562 1469 1470,
      .pack 9561 1467 1468,
      .pack 9560 1465 1466,
      .pack 9559 1463 1464,
      .pack 9558 1461 1462,
      .pack 9557 1459 1460,
      .pack 9588 4745 4746,
      .pack 9587 4743 4744,
      .pack 9586 4741 4742,
      .pack 9585 4739 4740,
      .pack 9584 4737 4738,
      .pack 9583 4735 4736,
      .pack 9582 4733 4734,
      .pack 9581 4731 4732,
      .pack 9580 4729 4730,
      .pack 9579 4727 4728,
      .pack 9578 4725 4726,
      .pack 9577 4723 4724,
      .pack 9576 4721 4722,
      .pack 9575 4719 4720,
      .pack 9574 4717 4718,
      .pack 9573 4715 4716,
      .ex2 true 4747 1395,
      .ex2 true 4748 1396,
      .pack 9589 4747 4748,
      .ex2 true 4749 1397,
      .ex2 true 4750 1398,
      .pack 9590 4749 4750,
      .ex2 true 4751 1399,
      .ex2 true 4752 1400,
      .pack 9591 4751 4752,
      .ex2 true 4753 1401,
      .ex2 true 4754 1402,
      .pack 9592 4753 4754,
      .ex2 true 4755 1403,
      .ex2 true 4756 1404,
      .pack 9593 4755 4756,
      .ex2 true 4757 1405,
      .ex2 true 4758 1406,
      .pack 9594 4757 4758
    ],
    .sw m6059,
    .run [
      .pack 9595 4668 4671
    ],
    .sw m6091,
    .run [
      .pack 9596 4674 4677,
      .ex2 true 4768 1411,
      .ex2 true 4769 1412,
      .pack 9597 4768 4769,
      .ex2 true 4770 1413,
      .ex2 true 4771 1414,
      .pack 9598 4770 4771,
      .ex2 true 4772 1415,
      .ex2 true 4773 1416,
      .pack 9599 4772 4773,
      .ex2 true 4774 1417,
      .ex2 true 4775 1418,
      .pack 9600 4774 4775,
      .ex2 true 4776 1419,
      .ex2 true 4777 1420,
      .pack 9601 4776 4777,
      .ex2 true 4778 1421,
      .ex2 true 4779 1422,
      .pack 9602 4778 4779
    ],
    .sw m6131,
    .run [
      .pack 9603 4680 4683
    ],
    .sw m6153,
    .run [
      .pack 9604 4686 4689,
      .ex2 true 4784 1427,
      .ex2 true 4785 1428,
      .pack 9541 4784 4785,
      .ex2 true 4786 1429,
      .ex2 true 4787 1430,
      .pack 9542 4786 4787,
      .ex2 true 4788 1431,
      .ex2 true 4789 1432,
      .pack 9543 4788 4789,
      .ex2 true 4790 1433,
      .ex2 true 4791 1434,
      .pack 9544 4790 4791,
      .ex2 true 4792 1435,
      .ex2 true 4793 1436,
      .pack 9545 4792 4793,
      .ex2 true 4794 1437,
      .ex2 true 4795 1438,
      .pack 9546 4794 4795
    ],
    .sw m6193,
    .run [
      .pack 9547 4692 4695
    ],
    .sw m6215,
    .run [
      .pack 9548 4698 4701,
      .ex2 true 4800 1443,
      .ex2 true 4801 1444,
      .pack 9549 4800 4801,
      .ex2 true 4802 1445,
      .ex2 true 4803 1446,
      .pack 9550 4802 4803,
      .ex2 true 4804 1447,
      .ex2 true 4805 1448,
      .pack 9551 4804 4805,
      .ex2 true 4806 1449,
      .ex2 true 4807 1450,
      .pack 9552 4806 4807,
      .ex2 true 4808 1451,
      .ex2 true 4809 1452,
      .pack 9553 4808 4809,
      .ex2 true 4810 1453,
      .ex2 true 4811 1454,
      .pack 9554 4810 4811
    ],
    .sw m6255,
    .run [
      .pack 9555 4704 4707
    ],
    .sw m6277,
    .run [
      .pack 9556 4710 1458
    ]
  ]

/-- The registers `pcsBpB` reads first. -/
@[expose] def domBpB : List Nat :=
  [1363, 1364, 1365, 1366, 1367, 1368, 1369, 1370, 1371, 1372, 1373, 1374, 1375, 1376,
   1377, 1378, 1379, 1380, 1381, 1382, 1383, 1384, 1385, 1386, 1387, 1388, 1389, 1390,
   1391, 1392, 1393, 1394, 1395, 1396, 1397, 1398, 1399, 1400, 1401, 1402, 1403, 1404,
   1405, 1406, 1411, 1412, 1413, 1414, 1415, 1416, 1417, 1418, 1419, 1420, 1421, 1422,
   1427, 1428, 1429, 1430, 1431, 1432, 1433, 1434, 1435, 1436, 1437, 1438, 1443, 1444,
   1445, 1446, 1447, 1448, 1449, 1450, 1451, 1452, 1453, 1454, 1458, 1459, 1460, 1461,
   1462, 1463, 1464, 1465, 1466, 1467, 1468, 1469, 1470, 1471, 1472, 1473, 1474, 1475,
   1476, 1477, 1478, 1479, 1480, 1481, 1482, 1483, 1484, 1485, 1486, 1487, 1488, 1489,
   1490, 4668, 4671, 4674, 4677, 4680, 4683, 4686, 4689, 4692, 4695, 4698, 4701, 4704,
   4707, 4710]

/-- Pieces of the stretch `BC` (pcs 6299 to 6508). -/
@[expose] def pcsBC (sregv : Nat) : List Piece :=
  [
    .run [
      .opq [4816],
      .movS 4817 ⟨.tid, (some .x)⟩ sregv,
      .ibin .shl .b 4818 (.reg 4817) (.imm (16)),
      .andImm 4819 4818 (6291456),
      .opq [4820],
      .opq [4821],
      .opq [4822],
      .opq [4823],
      .opq [4824],
      .unpack 4825 4826 9557,
      .ex2 true 4827 4825,
      .ex2 true 4828 4826,
      .unpack 4829 4830 9558,
      .ex2 true 4831 4829,
      .ex2 true 4832 4830,
      .unpack 4833 4834 9559,
      .ex2 true 4835 4833,
      .ex2 true 4836 4834,
      .unpack 4837 4838 9560,
      .ex2 true 4839 4837,
      .ex2 true 4840 4838,
      .unpack 4841 4842 9561,
      .ex2 true 4843 4841,
      .ex2 true 4844 4842,
      .unpack 4845 4846 9562,
      .ex2 true 4847 4845,
      .ex2 true 4848 4846,
      .unpack 4849 4850 9563,
      .ex2 true 4851 4849,
      .ex2 true 4852 4850,
      .unpack 4853 4854 9564,
      .ex2 true 4855 4853,
      .ex2 true 4856 4854,
      .unpack 4857 4858 9565,
      .ex2 true 4859 4857,
      .ex2 true 4860 4858,
      .unpack 4861 4862 9566,
      .ex2 true 4863 4861,
      .ex2 true 4864 4862,
      .unpack 4865 4866 9567,
      .ex2 true 4867 4865,
      .ex2 true 4868 4866,
      .unpack 4869 4870 9568,
      .ex2 true 4871 4869,
      .ex2 true 4872 4870,
      .unpack 4873 4874 9569,
      .ex2 true 4875 4873,
      .ex2 true 4876 4874,
      .unpack 4877 4878 9570,
      .ex2 true 4879 4877,
      .ex2 true 4880 4878,
      .unpack 4881 4882 9571,
      .ex2 true 4883 4881,
      .ex2 true 4884 4882,
      .unpack 4885 4886 9572,
      .ex2 true 4887 4885,
      .ex2 true 4888 4886,
      .cvtP 4889 4884 4883,
      .cvtP 4890 4888 4887,
      .pack 8571 4889 4890,
      .cvtP 4891 4876 4875,
      .cvtP 4892 4880 4879,
      .pack 8572 4891 4892,
      .cvtP 4893 4868 4867,
      .cvtP 4894 4872 4871,
      .pack 8573 4893 4894,
      .cvtP 4895 4860 4859,
      .cvtP 4896 4864 4863,
      .pack 8574 4895 4896,
      .cvtP 4897 4852 4851,
      .cvtP 4898 4856 4855,
      .pack 8575 4897 4898,
      .cvtP 4899 4844 4843,
      .cvtP 4900 4848 4847,
      .pack 8576 4899 4900,
      .cvtP 4901 4836 4835,
      .cvtP 4902 4840 4839,
      .pack 8577 4901 4902,
      .cvtP 4903 4828 4827,
      .cvtP 4904 4832 4831,
      .pack 8578 4903 4904,
      .unpackLo 4905 9556,
      .cvtP 4906 7252 4905,
      .unpack 4907 4908 9555,
      .cvtP 4909 4908 4907,
      .pack 8579 4909 4906,
      .unpack 4910 4911 9553,
      .cvtP 4912 4911 4910,
      .unpack 4913 4914 9554,
      .cvtP 4915 4914 4913,
      .pack 8580 4912 4915,
      .unpack 4916 4917 9551,
      .cvtP 4918 4917 4916,
      .unpack 4919 4920 9552,
      .cvtP 4921 4920 4919,
      .pack 8581 4918 4921,
      .unpack 4922 4923 9549,
      .cvtP 4924 4923 4922,
      .unpack 4925 4926 9550,
      .cvtP 4927 4926 4925,
      .pack 8582 4924 4927,
      .unpack 4928 4929 9547,
      .cvtP 4930 4929 4928,
      .unpack 4931 4932 9548,
      .cvtP 4933 4932 4931,
      .pack 8583 4930 4933,
      .unpack 4934 4935 9545,
      .cvtP 4936 4935 4934,
      .unpack 4937 4938 9546,
      .cvtP 4939 4938 4937,
      .pack 8584 4936 4939,
      .unpack 4940 4941 9543,
      .cvtP 4942 4941 4940,
      .unpack 4943 4944 9544,
      .cvtP 4945 4944 4943,
      .pack 8585 4942 4945,
      .unpack 4946 4947 9541,
      .cvtP 4948 4947 4946,
      .unpack 4949 4950 9542,
      .cvtP 4951 4950 4949,
      .pack 8586 4948 4951,
      .unpack 4952 4953 9603,
      .cvtP 4954 4953 4952,
      .unpack 4955 4956 9604,
      .cvtP 4957 4956 4955,
      .pack 8587 4954 4957,
      .unpack 4958 4959 9601,
      .cvtP 4960 4959 4958,
      .unpack 4961 4962 9602,
      .cvtP 4963 4962 4961,
      .pack 8588 4960 4963,
      .unpack 4964 4965 9599,
      .cvtP 4966 4965 4964,
      .unpack 4967 4968 9600,
      .cvtP 4969 4968 4967,
      .pack 8589 4966 4969,
      .unpack 4970 4971 9597,
      .cvtP 4972 4971 4970,
      .unpack 4973 4974 9598,
      .cvtP 4975 4974 4973,
      .pack 8590 4972 4975,
      .unpack 4976 4977 9595,
      .cvtP 4978 4977 4976,
      .unpack 4979 4980 9596,
      .cvtP 4981 4980 4979,
      .pack 8591 4978 4981,
      .unpack 4982 4983 9593,
      .cvtP 4984 4983 4982,
      .unpack 4985 4986 9594,
      .cvtP 4987 4986 4985,
      .pack 8592 4984 4987,
      .unpack 4988 4989 9591,
      .cvtP 4990 4989 4988,
      .unpack 4991 4992 9592,
      .cvtP 4993 4992 4991,
      .pack 8593 4990 4993,
      .unpack 4994 4995 9589,
      .cvtP 4996 4995 4994,
      .unpack 4997 4998 9590,
      .cvtP 4999 4998 4997,
      .pack 8594 4996 4999,
      .unpack 5000 5001 9587,
      .cvtP 5002 5001 5000,
      .unpack 5003 5004 9588,
      .cvtP 5005 5004 5003,
      .pack 8595 5002 5005,
      .unpack 5006 5007 9585,
      .cvtP 5008 5007 5006,
      .unpack 5009 5010 9586,
      .cvtP 5011 5010 5009,
      .pack 8596 5008 5011,
      .unpack 5012 5013 9583,
      .cvtP 5014 5013 5012,
      .unpack 5015 5016 9584,
      .cvtP 5017 5016 5015,
      .pack 8597 5014 5017,
      .unpack 5018 5019 9581,
      .cvtP 5020 5019 5018,
      .unpack 5021 5022 9582,
      .cvtP 5023 5022 5021,
      .pack 8598 5020 5023,
      .unpack 5024 5025 9579,
      .cvtP 5026 5025 5024,
      .unpack 5027 5028 9580,
      .cvtP 5029 5028 5027,
      .pack 8599 5026 5029,
      .unpack 5030 5031 9577,
      .cvtP 5032 5031 5030,
      .unpack 5033 5034 9578,
      .cvtP 5035 5034 5033,
      .pack 8600 5032 5035,
      .unpack 5036 5037 9575,
      .cvtP 5038 5037 5036,
      .unpack 5039 5040 9576,
      .cvtP 5041 5040 5039,
      .pack 8601 5038 5041,
      .unpack 5042 5043 9573,
      .cvtP 5044 5043 5042,
      .unpack 5045 5046 9574,
      .cvtP 5047 5046 5045,
      .pack 8602 5044 5047,
      .unpack 5048 5049 8602,
      .unpack 5050 5051 8601,
      .unpack 5052 5053 8600,
      .unpack 5054 5055 8599,
      .unpack 5056 5057 8598,
      .unpack 5058 5059 8597,
      .unpack 5060 5061 8596,
      .unpack 5062 5063 8595
    ]
  ]

/-- The registers `pcsBC` reads first. -/
@[expose] def domBC : List Nat :=
  [7252, 9541, 9542, 9543, 9544, 9545, 9546, 9547, 9548, 9549, 9550, 9551, 9552, 9553,
   9554, 9555, 9556, 9557, 9558, 9559, 9560, 9561, 9562, 9563, 9564, 9565, 9566, 9567,
   9568, 9569, 9570, 9571, 9572, 9573, 9574, 9575, 9576, 9577, 9578, 9579, 9580, 9581,
   9582, 9583, 9584, 9585, 9586, 9587, 9588, 9589, 9590, 9591, 9592, 9593, 9594, 9595,
   9596, 9597, 9598, 9599, 9600, 9601, 9602, 9603, 9604]

/-- Pieces of the stretch `BU1` (pcs 6509 to 6517). -/
@[expose] def pcsBU1 : List Piece :=
  [
    .run [
      .unpack 5064 5065 8594,
      .unpack 5066 5067 8593,
      .unpack 5068 5069 8592,
      .unpack 5070 5071 8591,
      .unpack 5072 5073 8590,
      .unpack 5074 5075 8589,
      .unpack 5076 5077 8588,
      .unpack 5078 5079 8587
    ]
  ]

/-- The registers `pcsBU1` reads first. -/
@[expose] def domBU1 : List Nat :=
  [8587, 8588, 8589, 8590, 8591, 8592, 8593, 8594]

/-- Pieces of the stretch `BU2` (pcs 6518 to 6526). -/
@[expose] def pcsBU2 : List Piece :=
  [
    .run [
      .unpack 5080 5081 8586,
      .unpack 5082 5083 8585,
      .unpack 5084 5085 8584,
      .unpack 5086 5087 8583,
      .unpack 5088 5089 8582,
      .unpack 5090 5091 8581,
      .unpack 5092 5093 8580,
      .unpack 5094 5095 8579
    ]
  ]

/-- The registers `pcsBU2` reads first. -/
@[expose] def domBU2 : List Nat :=
  [8579, 8580, 8581, 8582, 8583, 8584, 8585, 8586]

/-- Pieces of the stretch `BU3` (pcs 6533 to 6541). -/
@[expose] def pcsBU3 : List Piece :=
  [
    .run [
      .unpack 5099 5100 8578,
      .unpack 5101 5102 8577,
      .unpack 5103 5104 8576,
      .unpack 5105 5106 8575,
      .unpack 5107 5108 8574,
      .unpack 5109 5110 8573,
      .unpack 5111 5112 8572,
      .unpack 5113 5114 8571
    ]
  ]

/-- The registers `pcsBU3` reads first. -/
@[expose] def domBU3 : List Nat :=
  [8571, 8572, 8573, 8574, 8575, 8576, 8577, 8578]

/-- Pieces of the stretch `BE` (pcs 6561 to 6653). -/
@[expose] def pcsBE : List Piece :=
  [
    .run [
      .mul 5122 7257 1362,
      .movImm 5123 0,
      .pack 8605 5122 5123,
      .add2 8606 8605 9573,
      .add2 8607 8606 9577,
      .add2 8608 9574 9578,
      .add2 8609 9575 9579,
      .add2 8610 9576 9580,
      .add2 8611 8607 9581,
      .add2 8612 8608 9582,
      .add2 8613 8609 9583,
      .add2 8614 8610 9584,
      .add2 8615 8611 9585,
      .add2 8616 8612 9586,
      .add2 8617 8613 9587,
      .add2 8618 8614 9588,
      .add2 8619 8615 9589,
      .add2 8620 8616 9590,
      .add2 8621 8617 9591,
      .add2 8622 8618 9592,
      .add2 8623 8619 9593,
      .add2 8624 8620 9594,
      .add2 8625 8621 9595,
      .add2 8626 8622 9596,
      .add2 8627 8623 9597,
      .add2 8628 8624 9598,
      .add2 8629 8625 9599,
      .add2 8630 8626 9600,
      .add2 8631 8627 9601,
      .add2 8632 8628 9602,
      .add2 8633 8629 9603,
      .add2 8634 8630 9604,
      .add2 8635 8631 9541,
      .add2 8636 8632 9542,
      .add2 8637 8633 9543,
      .add2 8638 8634 9544,
      .add2 8639 8635 9545,
      .add2 8640 8636 9546,
      .add2 8641 8637 9547,
      .add2 8642 8638 9548,
      .add2 8643 8639 9549,
      .add2 8644 8640 9550,
      .add2 8645 8641 9551,
      .add2 8646 8642 9552,
      .add2 8647 8643 9553,
      .add2 8648 8644 9554,
      .add2 8649 8645 9555,
      .pack 8650 4905 7252,
      .add2 8651 8646 8650,
      .pack 8652 4827 4828,
      .add2 8653 8647 8652,
      .pack 8654 4831 4832,
      .add2 8655 8648 8654,
      .pack 8656 4835 4836,
      .add2 8657 8649 8656,
      .pack 8658 4839 4840,
      .add2 8659 8651 8658,
      .pack 8660 4843 4844,
      .add2 8661 8653 8660,
      .pack 8662 4847 4848,
      .add2 8663 8655 8662,
      .pack 8664 4851 4852,
      .add2 8665 8657 8664,
      .pack 8666 4855 4856,
      .add2 8667 8659 8666,
      .pack 8668 4859 4860,
      .add2 8669 8661 8668,
      .pack 8670 4863 4864,
      .add2 8671 8663 8670,
      .pack 8672 4867 4868,
      .add2 8673 8665 8672,
      .pack 8674 4871 4872,
      .add2 8675 8667 8674,
      .pack 8676 4875 4876,
      .add2 8677 8669 8676,
      .pack 8678 4879 4880,
      .add2 8679 8671 8678,
      .pack 8680 4883 4884,
      .add2 8681 8673 8680,
      .pack 8682 4887 4888,
      .add2 8683 8675 8682,
      .add2 8684 8677 8679,
      .add2 8685 8681 8683,
      .add2 8686 8684 8685,
      .unpack 5124 5125 8686,
      .add 7257 5124 5125,
      .opq [7258],
      .opq [7250],
      .opq [7253],
      .opq [7248],
      .setpImm .ne .b 642 7248 (-1),
      .mov 7251 7256
    ]
  ]

/-- The registers `pcsBE` reads first. -/
@[expose] def domBE : List Nat :=
  [1362, 4827, 4828, 4831, 4832, 4835, 4836, 4839, 4840, 4843, 4844, 4847, 4848, 4851,
   4852, 4855, 4856, 4859, 4860, 4863, 4864, 4867, 4868, 4871, 4872, 4875, 4876, 4879,
   4880, 4883, 4884, 4887, 4888, 4905, 7252, 7256, 7257, 9541, 9542, 9543, 9544, 9545,
   9546, 9547, 9548, 9549, 9550, 9551, 9552, 9553, 9554, 9555, 9573, 9574, 9575, 9576,
   9577, 9578, 9579, 9580, 9581, 9582, 9583, 9584, 9585, 9586, 9587, 9588, 9589, 9590,
   9591, 9592, 9593, 9594, 9595, 9596, 9597, 9598, 9599, 9600, 9601, 9602, 9603, 9604]

/-- Pieces of the stretch `PA` (pcs 6731 to 6890). -/
@[expose] def pcsPA : List Piece :=
  [
    .run [
      .pack 7490 5314 5315,
      .pack 7489 5312 5313,
      .pack 7488 5310 5311,
      .pack 7487 5308 5309,
      .pack 7486 5306 5307,
      .pack 7485 5304 5305,
      .pack 7484 5302 5303,
      .pack 7483 5300 5301,
      .pack 7482 5298 5299,
      .pack 7481 5296 5297,
      .pack 7480 5294 5295,
      .pack 7479 5292 5293,
      .pack 7478 5290 5291,
      .pack 7477 5288 5289,
      .pack 7476 5286 5287,
      .pack 7475 5284 5285,
      .unpack 5316 5317 8690,
      .max 5318 7255 5316 (some 5317),
      .unpack 5319 5320 8689,
      .max 5321 5319 5320 none,
      .unpack 5322 5323 8688,
      .max 5324 5322 5323 none,
      .unpack 5325 5326 8687,
      .max 5327 5325 5326 none,
      .unpack 5328 5329 7431,
      .max 5330 5318 5328 (some 5329),
      .unpack 5331 5332 7432,
      .max 5333 5321 5331 (some 5332),
      .unpack 5334 5335 7433,
      .max 5336 5324 5334 (some 5335),
      .unpack 5337 5338 7434,
      .max 5339 5327 5337 (some 5338),
      .unpack 5340 5341 7435,
      .max 5342 5330 5340 (some 5341),
      .unpack 5343 5344 7436,
      .max 5345 5333 5343 (some 5344),
      .unpack 5346 5347 7437,
      .max 5348 5336 5346 (some 5347),
      .unpack 5349 5350 7438,
      .max 5351 5339 5349 (some 5350),
      .unpack 5352 5353 7439,
      .max 5354 5342 5352 (some 5353),
      .unpack 5355 5356 7440,
      .max 5357 5345 5355 (some 5356),
      .unpack 5358 5359 7441,
      .max 5360 5348 5358 (some 5359),
      .unpack 5361 5362 7442,
      .max 5363 5351 5361 (some 5362),
      .unpack 5364 5365 7443,
      .max 5366 5354 5364 (some 5365),
      .unpack 5367 5368 7444,
      .max 5369 5357 5367 (some 5368),
      .unpack 5370 5371 7445,
      .max 5372 5360 5370 (some 5371),
      .unpack 5373 5374 7446,
      .max 5375 5363 5373 (some 5374),
      .unpack 5376 5377 7447,
      .max 5378 5366 5376 (some 5377),
      .unpack 5379 5380 7448,
      .max 5381 5369 5379 (some 5380),
      .unpack 5382 5383 7449,
      .max 5384 5372 5382 (some 5383),
      .unpack 5385 5386 7450,
      .max 5387 5375 5385 (some 5386),
      .unpack 5388 5389 7451,
      .max 5390 5378 5388 (some 5389),
      .unpack 5391 5392 7452,
      .max 5393 5381 5391 (some 5392),
      .unpack 5394 5395 7453,
      .max 5396 5384 5394 (some 5395),
      .unpack 5397 5398 7454,
      .max 5399 5387 5397 (some 5398),
      .unpack 5400 5401 7455,
      .max 5402 5390 5400 (some 5401),
      .unpack 5403 5404 7456,
      .max 5405 5393 5403 (some 5404),
      .unpack 5406 5407 7457,
      .max 5408 5396 5406 (some 5407),
      .unpack 5409 5410 7458,
      .max 5411 5399 5409 (some 5410),
      .unpack 5412 5413 7459,
      .max 5414 5402 5412 (some 5413),
      .unpack 5415 5416 7460,
      .max 5417 5405 5415 (some 5416),
      .unpack 5418 5419 7461,
      .max 5420 5408 5418 (some 5419),
      .unpack 5421 5422 7462,
      .max 5423 5411 5421 (some 5422),
      .unpack 5424 5425 7463,
      .max 5426 5414 5424 (some 5425),
      .unpack 5427 5428 7464,
      .max 5429 5417 5427 (some 5428),
      .unpack 5430 5431 7465,
      .max 5432 5420 5430 (some 5431),
      .unpack 5433 5434 7466,
      .max 5435 5423 5433 (some 5434),
      .unpack 5436 5437 7467,
      .max 5438 5426 5436 (some 5437),
      .unpack 5439 5440 7468,
      .max 5441 5429 5439 (some 5440),
      .unpack 5442 5443 7469,
      .max 5444 5432 5442 (some 5443),
      .unpack 5445 5446 7470,
      .max 5447 5435 5445 (some 5446),
      .unpack 5448 5449 7471,
      .max 5450 5438 5448 (some 5449),
      .unpack 5451 5452 7472,
      .max 5453 5441 5451 (some 5452),
      .unpack 5454 5455 7473,
      .max 5456 5444 5454 (some 5455),
      .unpack 5457 5458 7474,
      .max 5459 5447 5457 (some 5458),
      .unpack 5460 5461 7475,
      .max 5462 5450 5460 (some 5461),
      .unpack 5463 5464 7476,
      .max 5465 5453 5463 (some 5464),
      .unpack 5466 5467 7477,
      .max 5468 5456 5466 (some 5467),
      .unpack 5469 5470 7478,
      .max 5471 5459 5469 (some 5470),
      .unpack 5472 5473 7479,
      .max 5474 5462 5472 (some 5473),
      .unpack 5475 5476 7480,
      .max 5477 5465 5475 (some 5476),
      .unpack 5478 5479 7481,
      .max 5480 5468 5478 (some 5479),
      .unpack 5481 5482 7482,
      .max 5483 5471 5481 (some 5482),
      .unpack 5484 5485 7483,
      .max 5486 5474 5484 (some 5485),
      .unpack 5487 5488 7484,
      .max 5489 5477 5487 (some 5488),
      .unpack 5490 5491 7485,
      .max 5492 5480 5490 (some 5491),
      .unpack 5493 5494 7486,
      .max 5495 5483 5493 (some 5494),
      .unpack 5496 5497 7487,
      .max 5498 5486 5496 (some 5497),
      .unpack 5499 5500 7488,
      .max 5501 5489 5499 (some 5500),
      .unpack 5502 5503 7489,
      .max 5504 5492 5502 (some 5503),
      .unpack 5505 5506 7490,
      .max 5507 5495 5505 (some 5506),
      .max 5508 5498 5501 none,
      .max 5509 5508 5504 (some 5507),
      .setp (.unord .ne) 645 5509 4286578688,
      .selp 5510 (.reg 5509) (.f32imm 0) 645,
      .sub 5511 7255 5510,
      .mul 5512 7133 5511,
      .ex2 true 5513 5512,
      .setp (.ord .ge) 646 5512 3238002688,
      .selp 7256 (.reg 7255) (.reg 5509) 646,
      .selp 5514 (.reg 7255) (.reg 5510) 646,
      .selp 1492 (.f32imm 1065353216) (.reg 5513) 646,
      .opq [5515],
      .opq [5516],
      .opq [5517],
      .opq [5518]
    ]
  ]

/-- The registers `pcsPA` reads first. -/
@[expose] def domPA : List Nat :=
  [5284, 5285, 5286, 5287, 5288, 5289, 5290, 5291, 5292, 5293, 5294, 5295, 5296, 5297,
   5298, 5299, 5300, 5301, 5302, 5303, 5304, 5305, 5306, 5307, 5308, 5309, 5310, 5311,
   5312, 5313, 5314, 5315, 7133, 7255, 7431, 7432, 7433, 7434, 7435, 7436, 7437, 7438,
   7439, 7440, 7441, 7442, 7443, 7444, 7445, 7446, 7447, 7448, 7449, 7450, 7451, 7452,
   7453, 7454, 7455, 7456, 7457, 7458, 7459, 7460, 7461, 7462, 7463, 7464, 7465, 7466,
   7467, 7468, 7469, 7470, 7471, 7472, 7473, 7474, 8687, 8688, 8689, 8690]

/-- Pieces of the stretch `PB` (pcs 6892 to 7416). -/
@[expose] def pcsPB : List Piece :=
  [
    .run [
      .mul 5519 5514 1230,
      .pack 8691 5519 5519,
      .fma2 8693 8690 8692 8691,
      .unpack 5520 5521 8693,
      .fma2 8694 8689 8692 8691,
      .unpack 5522 5523 8694,
      .fma2 8695 8688 8692 8691,
      .unpack 5524 5525 8695,
      .fma2 8696 8687 8692 8691,
      .unpack 5526 5527 8696,
      .fma2 8697 7431 8692 8691,
      .unpack 5528 5529 8697,
      .fma2 8698 7432 8692 8691,
      .unpack 5530 5531 8698,
      .fma2 8699 7433 8692 8691,
      .unpack 5532 5533 8699,
      .fma2 8700 7434 8692 8691,
      .unpack 5534 5535 8700,
      .fma2 8701 7435 8692 8691,
      .unpack 5536 5537 8701,
      .fma2 8702 7436 8692 8691,
      .unpack 5538 5539 8702,
      .fma2 8703 7437 8692 8691,
      .unpack 5540 5541 8703,
      .fma2 8704 7438 8692 8691,
      .unpack 5542 5543 8704,
      .fma2 8705 7439 8692 8691,
      .unpack 5544 5545 8705,
      .fma2 8706 7440 8692 8691,
      .unpack 5546 5547 8706,
      .fma2 8707 7441 8692 8691,
      .unpack 5548 5549 8707,
      .fma2 8708 7442 8692 8691,
      .unpack 5550 5551 8708,
      .fma2 8709 7443 8692 8691,
      .unpack 5552 5553 8709,
      .fma2 8710 7444 8692 8691,
      .unpack 5554 5555 8710,
      .fma2 8711 7445 8692 8691,
      .unpack 5556 5557 8711,
      .fma2 8712 7446 8692 8691,
      .unpack 5558 5559 8712,
      .fma2 8713 7447 8692 8691,
      .unpack 5560 5561 8713,
      .fma2 8714 7448 8692 8691,
      .unpack 5562 5563 8714,
      .fma2 8715 7449 8692 8691,
      .unpack 5564 5565 8715,
      .fma2 8716 7450 8692 8691,
      .unpack 5566 5567 8716,
      .fma2 8717 7451 8692 8691,
      .unpack 5568 5569 8717,
      .fma2 8718 7452 8692 8691,
      .unpack 5570 5571 8718,
      .fma2 8719 7453 8692 8691,
      .unpack 5572 5573 8719,
      .fma2 8720 7454 8692 8691,
      .unpack 5574 5575 8720,
      .fma2 8721 7455 8692 8691,
      .unpack 5576 5577 8721,
      .fma2 8722 7456 8692 8691,
      .unpack 5578 5579 8722,
      .fma2 8723 7457 8692 8691,
      .unpack 5580 5581 8723,
      .fma2 8724 7458 8692 8691,
      .unpack 5582 5583 8724,
      .fma2 8725 7459 8692 8691,
      .unpack 5584 5585 8725,
      .fma2 8726 7460 8692 8691,
      .unpack 5586 5587 8726,
      .fma2 8727 7461 8692 8691,
      .unpack 5588 5589 8727,
      .fma2 8728 7462 8692 8691,
      .unpack 5590 5591 8728,
      .fma2 8729 7463 8692 8691,
      .unpack 5592 5593 8729,
      .fma2 8730 7464 8692 8691,
      .unpack 5594 5595 8730,
      .fma2 8731 7465 8692 8691,
      .unpack 5596 5597 8731,
      .fma2 8732 7466 8692 8691,
      .unpack 5598 5599 8732,
      .fma2 8733 7467 8692 8691,
      .unpack 5600 5601 8733,
      .fma2 8734 7468 8692 8691,
      .unpack 5602 5603 8734,
      .fma2 8735 7469 8692 8691,
      .unpack 5604 5605 8735,
      .fma2 8736 7470 8692 8691,
      .unpack 5606 5607 8736,
      .fma2 8737 7471 8692 8691,
      .unpack 5608 5609 8737,
      .fma2 8738 7472 8692 8691,
      .unpack 5610 5611 8738,
      .fma2 8739 7473 8692 8691,
      .unpack 5612 5613 8739,
      .fma2 8740 7474 8692 8691,
      .unpack 5614 5615 8740,
      .fma2 8741 7475 8692 8691,
      .unpack 5616 5617 8741,
      .fma2 8742 7476 8692 8691,
      .unpack 5618 5619 8742,
      .fma2 8743 7477 8692 8691,
      .unpack 5620 5621 8743,
      .fma2 8744 7478 8692 8691,
      .unpack 5622 5623 8744,
      .fma2 8745 7479 8692 8691,
      .unpack 5624 5625 8745,
      .fma2 8746 7480 8692 8691,
      .unpack 5626 5627 8746,
      .fma2 8747 7481 8692 8691,
      .unpack 5628 5629 8747,
      .fma2 8748 7482 8692 8691,
      .unpack 5630 5631 8748,
      .fma2 8749 7483 8692 8691,
      .unpack 5632 5633 8749,
      .fma2 8750 7484 8692 8691,
      .unpack 5634 5635 8750,
      .fma2 8751 7485 8692 8691,
      .unpack 5636 5637 8751,
      .fma2 8752 7486 8692 8691,
      .unpack 5638 5639 8752,
      .fma2 8753 7487 8692 8691,
      .unpack 5640 5641 8753,
      .fma2 8754 7488 8692 8691,
      .unpack 5642 5643 8754,
      .fma2 8755 7489 8692 8691,
      .unpack 5644 5645 8755,
      .fma2 8756 7490 8692 8691,
      .unpack 5646 5647 8756,
      .ex2 true 1493 5520,
      .ex2 true 1494 5521,
      .ex2 true 1495 5522,
      .ex2 true 1496 5523,
      .ex2 true 1497 5524,
      .ex2 true 1498 5525,
      .ex2 true 1499 5526,
      .ex2 true 1500 5527,
      .ex2 true 1501 5528,
      .ex2 true 1502 5529,
      .ex2 true 1503 5530,
      .ex2 true 1504 5531,
      .ex2 true 1505 5532,
      .ex2 true 1506 5533,
      .ex2 true 1507 5534,
      .ex2 true 1508 5535,
      .ex2 true 1509 5536,
      .ex2 true 1510 5537,
      .ex2 true 1511 5538,
      .ex2 true 1512 5539,
      .ex2 true 1513 5540,
      .ex2 true 1514 5541,
      .ex2 true 1515 5542,
      .ex2 true 1516 5543,
      .ex2 true 1517 5544,
      .ex2 true 1518 5545,
      .ex2 true 1519 5546,
      .ex2 true 1520 5547,
      .ex2 true 1521 5548,
      .ex2 true 1522 5549,
      .ex2 true 1523 5550,
      .ex2 true 1524 5551,
      .cvtP 5648 1496 1495,
      .cvtP 5649 1494 1493,
      .pack 8757 5649 5648,
      .cvtP 5650 1500 1499,
      .cvtP 5651 1498 1497,
      .pack 8758 5651 5650,
      .cvtP 5652 1504 1503,
      .cvtP 5653 1502 1501,
      .pack 8759 5653 5652,
      .cvtP 5654 1508 1507,
      .cvtP 5655 1506 1505,
      .pack 8760 5655 5654,
      .cvtP 5656 1512 1511,
      .cvtP 5657 1510 1509,
      .pack 8761 5657 5656,
      .cvtP 5658 1516 1515,
      .cvtP 5659 1514 1513,
      .pack 8762 5659 5658,
      .cvtP 5660 1520 1519,
      .cvtP 5661 1518 1517,
      .pack 8763 5661 5660,
      .cvtP 5662 1524 1523,
      .cvtP 5663 1522 1521,
      .pack 8764 5663 5662,
      .ex2 true 1525 5552,
      .ex2 true 1526 5553,
      .ex2 true 1527 5554,
      .ex2 true 1528 5555,
      .ex2 true 1529 5556,
      .ex2 true 1530 5557,
      .ex2 true 1531 5558,
      .ex2 true 1532 5559,
      .ex2 true 1533 5560,
      .ex2 true 1534 5561,
      .ex2 true 1535 5562,
      .ex2 true 1536 5563
    ],
    .sw m7090,
    .sw m7121,
    .run [
      .ex2 true 1537 5568,
      .ex2 true 1538 5569,
      .ex2 true 1539 5570,
      .ex2 true 1540 5571,
      .ex2 true 1541 5572,
      .ex2 true 1542 5573,
      .ex2 true 1543 5574,
      .ex2 true 1544 5575,
      .ex2 true 1545 5576,
      .ex2 true 1546 5577,
      .ex2 true 1547 5578,
      .ex2 true 1548 5579
    ],
    .sw m7154,
    .sw m7175,
    .run [
      .cvtP 5677 5137 5134,
      .cvtP 5678 5131 5128,
      .pack 8798 5678 5677,
      .cvtP 5679 5149 5146,
      .cvtP 5680 5143 5140,
      .pack 8799 5680 5679,
      .cvtP 5681 1528 1527,
      .cvtP 5682 1526 1525,
      .pack 8800 5682 5681,
      .cvtP 5683 1532 1531,
      .cvtP 5684 1530 1529,
      .pack 8801 5684 5683,
      .cvtP 5685 1536 1535,
      .cvtP 5686 1534 1533,
      .pack 8802 5686 5685,
      .cvtP 5687 1540 1539,
      .cvtP 5688 1538 1537,
      .pack 8803 5688 5687,
      .cvtP 5689 1544 1543,
      .cvtP 5690 1542 1541,
      .pack 8804 5690 5689,
      .cvtP 5691 1548 1547,
      .cvtP 5692 1546 1545,
      .pack 8805 5692 5691,
      .ex2 true 1549 5584,
      .ex2 true 1550 5585,
      .ex2 true 1551 5586,
      .ex2 true 1552 5587,
      .ex2 true 1553 5588,
      .ex2 true 1554 5589,
      .ex2 true 1555 5590,
      .ex2 true 1556 5591,
      .ex2 true 1557 5592,
      .ex2 true 1558 5593,
      .ex2 true 1559 5594,
      .ex2 true 1560 5595
    ],
    .sw m7232,
    .sw m7253,
    .run [
      .ex2 true 1561 5600,
      .ex2 true 1562 5601,
      .ex2 true 1563 5602,
      .ex2 true 1564 5603,
      .ex2 true 1565 5604,
      .ex2 true 1566 5605,
      .ex2 true 1567 5606,
      .ex2 true 1568 5607,
      .ex2 true 1569 5608,
      .ex2 true 1570 5609,
      .ex2 true 1571 5610,
      .ex2 true 1572 5611
    ],
    .sw m7286,
    .sw m7307,
    .run [
      .cvtP 5701 5161 5158,
      .cvtP 5702 5155 5152,
      .pack 8834 5702 5701,
      .cvtP 5703 5173 5170,
      .cvtP 5704 5167 5164,
      .pack 8835 5704 5703,
      .cvtP 5705 1552 1551,
      .cvtP 5706 1550 1549,
      .pack 8836 5706 5705,
      .cvtP 5707 1556 1555,
      .cvtP 5708 1554 1553,
      .pack 8837 5708 5707,
      .cvtP 5709 1560 1559,
      .cvtP 5710 1558 1557,
      .pack 8838 5710 5709,
      .cvtP 5711 1564 1563,
      .cvtP 5712 1562 1561,
      .pack 8839 5712 5711,
      .cvtP 5713 1568 1567,
      .cvtP 5714 1566 1565,
      .pack 8840 5714 5713,
      .cvtP 5715 1572 1571,
      .cvtP 5716 1570 1569,
      .pack 8841 5716 5715,
      .ex2 true 1573 5616,
      .ex2 true 1574 5617,
      .ex2 true 1575 5618,
      .ex2 true 1576 5619,
      .ex2 true 1577 5620,
      .ex2 true 1578 5621,
      .ex2 true 1579 5622,
      .ex2 true 1580 5623,
      .ex2 true 1581 5624,
      .ex2 true 1582 5625,
      .ex2 true 1583 5626,
      .ex2 true 1584 5627,
      .ex2 true 1585 5628,
      .ex2 true 1586 5629,
      .ex2 true 1587 5630,
      .ex2 true 1588 5631,
      .ex2 true 1589 5632,
      .ex2 true 1590 5633,
      .ex2 true 1591 5634,
      .ex2 true 1592 5635,
      .ex2 true 1593 5636,
      .ex2 true 1594 5637,
      .ex2 true 1595 5638,
      .ex2 true 1596 5639,
      .ex2 true 1597 5640,
      .ex2 true 1598 5641,
      .ex2 true 1599 5642,
      .ex2 true 1600 5643,
      .ex2 true 1601 5644,
      .ex2 true 1602 5645,
      .ex2 true 1603 5646,
      .ex2 true 1604 5647,
      .cvtP 5717 1576 1575,
      .cvtP 5718 1574 1573,
      .pack 8842 5718 5717,
      .cvtP 5719 1580 1579,
      .cvtP 5720 1578 1577,
      .pack 8843 5720 5719,
      .cvtP 5721 1584 1583,
      .cvtP 5722 1582 1581,
      .pack 8844 5722 5721,
      .cvtP 5723 1588 1587,
      .cvtP 5724 1586 1585,
      .pack 8845 5724 5723,
      .cvtP 5725 1592 1591,
      .cvtP 5726 1590 1589,
      .pack 8846 5726 5725,
      .cvtP 5727 1596 1595,
      .cvtP 5728 1594 1593,
      .pack 8847 5728 5727,
      .cvtP 5729 1600 1599,
      .cvtP 5730 1598 1597,
      .pack 8848 5730 5729,
      .cvtP 5731 1604 1603,
      .cvtP 5732 1602 1601,
      .pack 8849 5732 5731,
      .unpack 5733 5734 8764,
      .unpack 5735 5736 8763,
      .unpack 5737 5738 8762,
      .unpack 5739 5740 8761,
      .unpack 5741 5742 8760,
      .unpack 5743 5744 8759,
      .unpack 5745 5746 8758,
      .unpack 5747 5748 8757
    ]
  ]

/-- The registers `pcsPB` reads first. -/
@[expose] def domPB : List Nat :=
  [1230, 5128, 5131, 5134, 5137, 5140, 5143, 5146, 5149, 5152, 5155, 5158, 5161, 5164,
   5167, 5170, 5173, 5514, 7431, 7432, 7433, 7434, 7435, 7436, 7437, 7438, 7439, 7440,
   7441, 7442, 7443, 7444, 7445, 7446, 7447, 7448, 7449, 7450, 7451, 7452, 7453, 7454,
   7455, 7456, 7457, 7458, 7459, 7460, 7461, 7462, 7463, 7464, 7465, 7466, 7467, 7468,
   7469, 7470, 7471, 7472, 7473, 7474, 7475, 7476, 7477, 7478, 7479, 7480, 7481, 7482,
   7483, 7484, 7485, 7486, 7487, 7488, 7489, 7490, 8687, 8688, 8689, 8690, 8692]

/-- Pieces of the stretch `PU1` (pcs 7417 to 7425). -/
@[expose] def pcsPU1 : List Piece :=
  [
    .run [
      .unpack 5749 5750 8799,
      .unpack 5751 5752 8798,
      .unpack 5753 5754 8805,
      .unpack 5755 5756 8804,
      .unpack 5757 5758 8803,
      .unpack 5759 5760 8802,
      .unpack 5761 5762 8801,
      .unpack 5763 5764 8800
    ]
  ]

/-- The registers `pcsPU1` reads first. -/
@[expose] def domPU1 : List Nat :=
  [8798, 8799, 8800, 8801, 8802, 8803, 8804, 8805]

/-- Pieces of the stretch `PU2` (pcs 7426 to 7434). -/
@[expose] def pcsPU2 : List Piece :=
  [
    .run [
      .unpack 5765 5766 8835,
      .unpack 5767 5768 8834,
      .unpack 5769 5770 8841,
      .unpack 5771 5772 8840,
      .unpack 5773 5774 8839,
      .unpack 5775 5776 8838,
      .unpack 5777 5778 8837,
      .unpack 5779 5780 8836
    ]
  ]

/-- The registers `pcsPU2` reads first. -/
@[expose] def domPU2 : List Nat :=
  [8834, 8835, 8836, 8837, 8838, 8839, 8840, 8841]

/-- Pieces of the stretch `PU3` (pcs 7438 to 7446). -/
@[expose] def pcsPU3 : List Piece :=
  [
    .run [
      .unpack 5782 5783 8849,
      .unpack 5784 5785 8848,
      .unpack 5786 5787 8847,
      .unpack 5788 5789 8846,
      .unpack 5790 5791 8845,
      .unpack 5792 5793 8844,
      .unpack 5794 5795 8843,
      .unpack 5796 5797 8842
    ]
  ]

/-- The registers `pcsPU3` reads first. -/
@[expose] def domPU3 : List Nat :=
  [8842, 8843, 8844, 8845, 8846, 8847, 8848, 8849]

/-- Pieces of the stretch `PE` (pcs 7466 to 7604). -/
@[expose] def pcsPE : List Piece :=
  [
    .run [
      .mul 5805 7257 1492,
      .movImm 5806 0,
      .pack 8852 5805 5806,
      .pack 8853 1493 1494,
      .add2 8854 8852 8853,
      .pack 8855 1495 1496,
      .pack 8856 1497 1498,
      .pack 8857 1499 1500,
      .pack 8858 1501 1502,
      .add2 8859 8854 8858,
      .pack 8860 1503 1504,
      .add2 8861 8855 8860,
      .pack 8862 1505 1506,
      .add2 8863 8856 8862,
      .pack 8864 1507 1508,
      .add2 8865 8857 8864,
      .pack 8866 1509 1510,
      .add2 8867 8859 8866,
      .pack 8868 1511 1512,
      .add2 8869 8861 8868,
      .pack 8870 1513 1514,
      .add2 8871 8863 8870,
      .pack 8872 1515 1516,
      .add2 8873 8865 8872,
      .pack 8874 1517 1518,
      .add2 8875 8867 8874,
      .pack 8876 1519 1520,
      .add2 8877 8869 8876,
      .pack 8878 1521 1522,
      .add2 8879 8871 8878,
      .pack 8880 1523 1524,
      .add2 8881 8873 8880,
      .pack 8882 1525 1526,
      .add2 8883 8875 8882,
      .pack 8884 1527 1528,
      .add2 8885 8877 8884,
      .pack 8886 1529 1530,
      .add2 8887 8879 8886,
      .pack 8888 1531 1532,
      .add2 8889 8881 8888,
      .pack 8890 1533 1534,
      .add2 8891 8883 8890,
      .pack 8892 1535 1536,
      .add2 8893 8885 8892,
      .pack 8894 5128 5131,
      .add2 8895 8887 8894,
      .pack 8896 5134 5137,
      .add2 8897 8889 8896,
      .pack 8898 1537 1538,
      .add2 8899 8891 8898,
      .pack 8900 1539 1540,
      .add2 8901 8893 8900,
      .pack 8902 1541 1542,
      .add2 8903 8895 8902,
      .pack 8904 1543 1544,
      .add2 8905 8897 8904,
      .pack 8906 1545 1546,
      .add2 8907 8899 8906,
      .pack 8908 1547 1548,
      .add2 8909 8901 8908,
      .pack 8910 5140 5143,
      .add2 8911 8903 8910,
      .pack 8912 5146 5149,
      .add2 8913 8905 8912,
      .pack 8914 1549 1550,
      .add2 8915 8907 8914,
      .pack 8916 1551 1552,
      .add2 8917 8909 8916,
      .pack 8918 1553 1554,
      .add2 8919 8911 8918,
      .pack 8920 1555 1556,
      .add2 8921 8913 8920,
      .pack 8922 1557 1558,
      .add2 8923 8915 8922,
      .pack 8924 1559 1560,
      .add2 8925 8917 8924,
      .pack 8926 5152 5155,
      .add2 8927 8919 8926,
      .pack 8928 5158 5161,
      .add2 8929 8921 8928,
      .pack 8930 1561 1562,
      .add2 8931 8923 8930,
      .pack 8932 1563 1564,
      .add2 8933 8925 8932,
      .pack 8934 1565 1566,
      .add2 8935 8927 8934,
      .pack 8936 1567 1568,
      .add2 8937 8929 8936,
      .pack 8938 1569 1570,
      .add2 8939 8931 8938,
      .pack 8940 1571 1572,
      .add2 8941 8933 8940,
      .pack 8942 5164 5167,
      .add2 8943 8935 8942,
      .pack 8944 5170 5173,
      .add2 8945 8937 8944,
      .pack 8946 1573 1574,
      .add2 8947 8939 8946,
      .pack 8948 1575 1576,
      .add2 8949 8941 8948,
      .pack 8950 1577 1578,
      .add2 8951 8943 8950,
      .pack 8952 1579 1580,
      .add2 8953 8945 8952,
      .pack 8954 1581 1582,
      .add2 8955 8947 8954,
      .pack 8956 1583 1584,
      .add2 8957 8949 8956,
      .pack 8958 1585 1586,
      .add2 8959 8951 8958,
      .pack 8960 1587 1588,
      .add2 8961 8953 8960,
      .pack 8962 1589 1590,
      .add2 8963 8955 8962,
      .pack 8964 1591 1592,
      .add2 8965 8957 8964,
      .pack 8966 1593 1594,
      .add2 8967 8959 8966,
      .pack 8968 1595 1596,
      .add2 8969 8961 8968,
      .pack 8970 1597 1598,
      .add2 8971 8963 8970,
      .pack 8972 1599 1600,
      .add2 8973 8965 8972,
      .pack 8974 1601 1602,
      .add2 8975 8967 8974,
      .pack 8976 1603 1604,
      .add2 8977 8969 8976,
      .add2 8978 8971 8973,
      .add2 8979 8975 8977,
      .add2 8980 8978 8979,
      .unpack 5807 5808 8980,
      .add 7257 5807 5808,
      .opq [7253],
      .opq [7258],
      .opq [7254],
      .opq [651],
      .mov 7255 7256
    ]
  ]

/-- The registers `pcsPE` reads first. -/
@[expose] def domPE : List Nat :=
  [1492, 1493, 1494, 1495, 1496, 1497, 1498, 1499, 1500, 1501, 1502, 1503, 1504, 1505,
   1506, 1507, 1508, 1509, 1510, 1511, 1512, 1513, 1514, 1515, 1516, 1517, 1518, 1519,
   1520, 1521, 1522, 1523, 1524, 1525, 1526, 1527, 1528, 1529, 1530, 1531, 1532, 1533,
   1534, 1535, 1536, 1537, 1538, 1539, 1540, 1541, 1542, 1543, 1544, 1545, 1546, 1547,
   1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555, 1556, 1557, 1558, 1559, 1560, 1561,
   1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575,
   1576, 1577, 1578, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589,
   1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 1600, 1601, 1602, 1603,
   1604, 5128, 5131, 5134, 5137, 5140, 5143, 5146, 5149, 5152, 5155, 5158, 5161, 5164,
   5167, 5170, 5173, 7256, 7257]

/-- Tracked data registers `trkNF`. -/
@[expose] def trkNF : List Nat :=
  [3240, 3242, 3246, 3248, 3252, 3254, 3258, 3260, 3264, 3266, 3270, 3272, 3276, 3278,
   3282, 3284, 3288, 3290, 3294, 3296, 3300, 3302, 3306, 3308, 3312, 3314, 3318, 3320,
   3324, 3326, 3330, 3331, 3336, 3338, 3342, 3344, 3348, 3350, 3354, 3356, 3360, 3362,
   3366, 3368, 3372, 3374, 3378, 3380, 3384, 3386, 3390, 3392, 3396, 3398, 3402, 3404,
   3408, 3410, 3414, 3416, 3420, 3422, 3426, 3427, 3432, 3434, 3438, 3440, 3444, 3446,
   3450, 3452, 3456, 3458, 3462, 3464, 3468, 3470, 3474, 3476, 3480, 3482, 3486, 3488,
   3492, 3494, 3498, 3500, 3504, 3506, 3510, 3512, 3516, 3518, 3522, 3523, 3528, 3530,
   3534, 3536, 3540, 3542, 3546, 3548, 3552, 3554, 3558, 3560, 3564, 3566, 3570, 3572,
   3576, 3578, 3582, 3584, 3588, 3590, 3594, 3596, 3600, 3602, 3606, 3608, 3612, 3614,
   3618, 3619, 3685, 7256]

/-- Tracked data registers `trkPF`. -/
@[expose] def trkPF : List Nat :=
  [1231, 1232, 1233, 1234, 1235, 1236, 1237, 1238, 1239, 1240, 1241, 1242, 1243, 1244,
   1245, 1246, 1247, 1248, 1249, 1250, 1251, 1252, 1253, 1254, 1255, 1256, 1257, 1258,
   1259, 1260, 1261, 1262, 1263, 1264, 1265, 1266, 1267, 1268, 1269, 1270, 1271, 1272,
   1273, 1274, 1275, 1276, 1277, 1278, 1279, 1280, 1281, 1282, 1283, 1284, 1285, 1286,
   1287, 1288, 1289, 1290, 1291, 1292, 1293, 1294, 1295, 1296, 1297, 1298, 1299, 1300,
   1301, 1302, 1303, 1304, 1305, 1306, 1307, 1308, 1309, 1310, 1311, 1312, 1313, 1314,
   1315, 1316, 1317, 1318, 1319, 1320, 1321, 1322, 1323, 1324, 1325, 1326, 1327, 1328,
   1329, 1330, 1331, 1332, 1333, 1334, 1335, 1336, 1337, 1338, 1339, 1340, 1341, 1342,
   1343, 1344, 1345, 1346, 1347, 1348, 1349, 1350, 1351, 1352, 1353, 1354, 1355, 1356,
   1357, 1358, 7256, 8162, 8163, 8164, 8165, 8166, 8167, 8168, 8169, 8170, 8171, 8172,
   8173, 8174, 8175, 8176, 8177, 8178, 8179, 8180, 8181, 8182, 8183, 8184, 8185]

/-- Tracked data registers `trkSB`. -/
@[expose] def trkSB : List Nat :=
  [1362, 4565, 7256, 7257, 8317, 8319, 8321, 8323, 8325, 8327, 8329, 8331, 8333, 8335,
   8337, 8339, 8341, 8343, 8345, 8347, 8349, 8351, 8353, 8355, 8357, 8359, 8361, 8363,
   8365, 8367, 8369, 8371, 8373, 8375, 8377, 8379, 8381, 8383, 8385, 8387, 8389, 8391,
   8393, 8395, 8397, 8399, 8401, 8403, 8405, 8407, 8409, 8411, 8413, 8415, 8417, 8419,
   8421, 8423, 8425, 8427, 8429, 8431, 8433, 8435, 8437, 8439, 8441, 8443]

/-- Tracked data registers `trkPB`. -/
@[expose] def trkPB : List Nat :=
  [1362, 4827, 4828, 4831, 4832, 4835, 4836, 4839, 4840, 4843, 4844, 4847, 4848, 4851,
   4852, 4855, 4856, 4859, 4860, 4863, 4864, 4867, 4868, 4871, 4872, 4875, 4876, 4879,
   4880, 4883, 4884, 4887, 4888, 4905, 7252, 7256, 7257, 8571, 8572, 8573, 8574, 8575,
   8576, 8577, 8578, 8579, 8580, 8581, 8582, 8583, 8584, 8585, 8586, 8587, 8588, 8589,
   8590, 8591, 8592, 8593, 8594, 9541, 9542, 9543, 9544, 9545, 9546, 9547, 9548, 9549,
   9550, 9551, 9552, 9553, 9554, 9555, 9573, 9574, 9575, 9576, 9577, 9578, 9579, 9580,
   9581, 9582, 9583, 9584, 9585, 9586, 9587, 9588, 9589, 9590, 9591, 9592, 9593, 9594,
   9595, 9596, 9597, 9598, 9599, 9600, 9601, 9602, 9603, 9604]

/-- Tracked data registers `trkSP`. -/
@[expose] def trkSP : List Nat :=
  [1492, 5514, 7256, 7257, 7431, 7432, 7433, 7434, 7435, 7436, 7437, 7438, 7439, 7440, 7441, 7442,
   7443, 7444, 7445, 7446, 7447, 7448, 7449, 7450, 7451, 7452, 7453, 7454, 7455, 7456, 7457, 7458,
   7459, 7460, 7461, 7462, 7463, 7464, 7465, 7466, 7467, 7468, 7469, 7470, 7471, 7472, 7473, 7474,
   7475, 7476, 7477, 7478, 7479, 7480, 7481, 7482, 7483, 7484, 7485, 7486, 7487, 7488, 7489, 7490,
   8687, 8688, 8689, 8690]

/-- Tracked data registers `trkPP`. -/
@[expose] def trkPP : List Nat :=
  [1492, 1493, 1494, 1495, 1496, 1497, 1498, 1499, 1500, 1501, 1502, 1503, 1504, 1505,
   1506, 1507, 1508, 1509, 1510, 1511, 1512, 1513, 1514, 1515, 1516, 1517, 1518, 1519,
   1520, 1521, 1522, 1523, 1524, 1525, 1526, 1527, 1528, 1529, 1530, 1531, 1532, 1533,
   1534, 1535, 1536, 1537, 1538, 1539, 1540, 1541, 1542, 1543, 1544, 1545, 1546, 1547,
   1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555, 1556, 1557, 1558, 1559, 1560, 1561,
   1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575,
   1576, 1577, 1578, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589,
   1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 1600, 1601, 1602, 1603,
   1604, 5128, 5131, 5134, 5137, 5140, 5143, 5146, 5149, 5152, 5155, 5158, 5161, 5164,
   5167, 5170, 5173, 7256, 7257, 8798, 8799, 8800, 8801, 8802, 8803, 8804, 8805, 8834,
   8835, 8836, 8837, 8838, 8839, 8840, 8841, 8842, 8843, 8844, 8845, 8846, 8847, 8848,
   8849]

/-- Source registers of P store 0 (`F`). -/
@[expose] def stF0 : List Nat :=
  [3879, 3880, 3881, 3882, 3883, 3884, 3885, 3886, 3887, 3888, 3889, 3890, 3891, 3892,
   3893, 3894]

/-- Source registers of P store 1 (`F`). -/
@[expose] def stF1 : List Nat :=
  [3895, 3896, 3897, 3898, 3899, 3900, 3901, 3902, 3903, 3904, 3905, 3906, 3907, 3908,
   3909, 3910]

/-- Source registers of P store 2 (`F`). -/
@[expose] def stF2 : List Nat :=
  [3911, 3912, 3913, 3914, 3915, 3916, 3917, 3918, 3919, 3920, 3921, 3922, 3923, 3924,
   3925, 3926]

/-- Source registers of P store 3 (`F`). -/
@[expose] def stF3 : List Nat :=
  [3928, 3929, 3930, 3931, 3932, 3933, 3934, 3935, 3936, 3937, 3938, 3939, 3940, 3941,
   3942, 3943]

/-- Source registers of P store 0 (`B`). -/
@[expose] def stB0 : List Nat :=
  [5048, 5049, 5050, 5051, 5052, 5053, 5054, 5055, 5056, 5057, 5058, 5059, 5060, 5061,
   5062, 5063]

/-- Source registers of P store 1 (`B`). -/
@[expose] def stB1 : List Nat :=
  [5064, 5065, 5066, 5067, 5068, 5069, 5070, 5071, 5072, 5073, 5074, 5075, 5076, 5077,
   5078, 5079]

/-- Source registers of P store 2 (`B`). -/
@[expose] def stB2 : List Nat :=
  [5080, 5081, 5082, 5083, 5084, 5085, 5086, 5087, 5088, 5089, 5090, 5091, 5092, 5093,
   5094, 5095]

/-- Source registers of P store 3 (`B`). -/
@[expose] def stB3 : List Nat :=
  [5099, 5100, 5101, 5102, 5103, 5104, 5105, 5106, 5107, 5108, 5109, 5110, 5111, 5112,
   5113, 5114]

/-- Source registers of P store 0 (`P`). -/
@[expose] def stP0 : List Nat :=
  [5733, 5734, 5735, 5736, 5737, 5738, 5739, 5740, 5741, 5742, 5743, 5744, 5745, 5746,
   5747, 5748]

/-- Source registers of P store 1 (`P`). -/
@[expose] def stP1 : List Nat :=
  [5749, 5750, 5751, 5752, 5753, 5754, 5755, 5756, 5757, 5758, 5759, 5760, 5761, 5762,
   5763, 5764]

/-- Source registers of P store 2 (`P`). -/
@[expose] def stP2 : List Nat :=
  [5765, 5766, 5767, 5768, 5769, 5770, 5771, 5772, 5773, 5774, 5775, 5776, 5777, 5778,
   5779, 5780]

/-- Source registers of P store 3 (`P`). -/
@[expose] def stP3 : List Nat :=
  [5782, 5783, 5784, 5785, 5786, 5787, 5788, 5789, 5790, 5791, 5792, 5793, 5794, 5795,
   5796, 5797]

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data

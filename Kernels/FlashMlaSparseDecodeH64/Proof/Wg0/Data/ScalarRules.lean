-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Step.OutRun
public import Lemmas.V5.Core.Values
public import Lemmas.V5.Cert.CodeCert

public section

/-! Scalar instruction outcomes used by warpgroup zero's register windows. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Assumption

/-- A score lane is finite or masked with negative infinity. -/
abbrev ScoreLane (x : EReal) : Prop := (∃ r : ℝ, x = r) ∨ x = ⊥

/-- A score word has a clean finite reading or the negative infinity bit pattern. -/
abbrev ScoreWord (v : Value) : Prop :=
  (V5.Core.Clean v ∧ ∃ r : ℝ, readEReal .f32 v = some (.ok (r : EReal))) ∨
    v = V5.Core.negInf32

theorem scoreWord_clean {v : Value} (h : ScoreWord v) : V5.Core.Clean v := by
  rcases h with ⟨h, _⟩ | rfl
  · exact h
  · exact V5.Core.clean_negInf

/-- Writing a score lane gives its word in the native value representation. -/
theorem scoreWord_written {x : EReal} (h : ScoreLane x) : ScoreWord (erealValue .f32 x) := by
  rcases h with ⟨r, rfl⟩ | rfl
  · rw [V5.Step.erealValue_coe]
    exact .inl ⟨V5.Core.clean_float r, r, V5.Core.readEReal_float r⟩
  · rw [V5.Step.erealValue_bot]
    exact .inr rfl

theorem scoreLane_max {x y : EReal} (hx : ScoreLane x) (hy : ScoreLane y) :
    ScoreLane (max x y) := by
  rcases hx with ⟨r, rfl⟩ | rfl
  · rcases hy with ⟨s, rfl⟩ | rfl
    · rcases le_total r s with h | h
      · exact .inl ⟨s, max_eq_right (EReal.coe_le_coe h)⟩
      · exact .inl ⟨r, max_eq_left (EReal.coe_le_coe h)⟩
    · exact .inl ⟨r, max_eq_left bot_le⟩
  · rwa [max_eq_right bot_le]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
/-- The first listed value of a window register, with a zero default. -/
@[expose]
def lookupD (F : List (Nat × Value)) (r : Nat) : Value := (F.lookup r).getD (.bits 32 0)

/-- The truth of a predicate value (`false` for any other). -/
@[expose]
def predOf : Value → Bool
  | .pred b => b
  | _ => false

/-- Whether a value is a predicate. -/
@[expose]
def isPred : Value → Bool
  | .pred _ => true
  | _ => false

/-- Whether an operand is a register or a `0f` constant. -/
@[expose]
def isRegOrF32 : Opnd → Bool
  | .reg _ | .f32imm _ => true
  | _ => false

/-- The value of a register or `0f` operand. -/
@[expose]
def opndVal (V : Nat → Value) : Opnd → Value
  | .reg r => V r
  | .f32imm b => .bits 32 (BitVec.ofNat 64 b)
  | _ => .pred false

/-- A register or `0f` operand reads as its value. -/
private theorem readValue_sel {L : Launch} {g : Nat} {V : Nat → Value}
    {t : TState} {o : Opnd} (hk : isRegOrF32 o = true)
    (hr : ∀ r, o = .reg r → t.regs r = some (V r)) :
    readValue L g t 32 o = .ok (opndVal V o) := by
  cases o <;> simp only [isRegOrF32, Bool.false_eq_true] at hk
  · rename_i r
    simp [readValue, readReg, opndVal, hr r rfl, pure, Except.pure]
  · simp [readValue, readBits, opndVal, bind, Except.bind, pure, Except.pure]

export V5.Core (Clean clean_float clean_negInf)
export V5.Step (addEReal_bot_coe)

/-- The machine word encoding a masked score. -/
abbrev negInf32 : Value := .bits 32 (BitVec.ofNat 64 4286578688)

theorem erealValue_bot : Assumption.erealValue .f32 ⊥ = negInf32 :=
  V5.Step.erealValue_bot

theorem readEReal_negInf : Assumption.readEReal .f32 negInf32 = some (.ok ⊥) :=
  V5.Core.readEReal_negInf

/-- A scalar value containing a real reads as that real. -/
theorem readEReal_float (r : ℝ) :
    Assumption.readEReal .f32 (Value.float .f32 r) = some (.ok (r : EReal)) :=
  V5.Core.readEReal_float r

/-! ## Scalar and packed outcomes with exact readings and Core fallback -/

noncomputable section

open PTX PTX.Assumption
variable {A : List Assumption} {L : Launch} {g : Nat}



/-- The extended-real readings of the low and high lanes. -/
abbrev pairRead := V5.Step.readPairV

abbrev ty1 (fmt : FloatFmt) : FTy := ⟨fmt, 1⟩

/-- The value of an outcome, `dflt` where it faults. -/
@[expose] def okVal (dflt : Value) : Exec Value → Value
  | .ok v => v
  | .error _ => dflt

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

/-- The operand `o` of a 32-bit floating source reads as `v`, for data movement and as the ideal
rule reads it. -/
def OpndIs (L : Launch) (g : Nat) (t : TState) (o : Opnd) (v : Value) : Prop :=
  readValue L g t 32 o = .ok v ∧ readERealOpnd t .f32 o = readEReal .f32 v

theorem OpndIs.reg {t : TState} {r : Nat} {v : Value} (h : t.regs r = some v) :
    OpndIs L g t (.reg r) v :=
  ⟨by simp [readValue, readReg, h, pure, Except.pure], V5.Step.readERealOpnd_reg h⟩

theorem OpndIs.imm {t : TState} {b : Nat} :
    OpndIs L g t (.f32imm b) (.bits 32 (BitVec.ofNat 64 b)) :=
  ⟨rfl, rfl⟩

/-- `fma.rnd{.ftz}.f32`. -/
abbrev fmaI (rnd : FloatRound) (fz : Bool) : FloatInstr :=
  { op := .fma, ty := ty1 .f32, rnd := some rnd, ftz := fz, dsts := [], srcs := [] }

/-- `add{.ftz}.f32` without a rounding modifier. -/
abbrev addI (fz : Bool) : FloatInstr :=
  { op := .add, ty := ty1 .f32, ftz := fz, dsts := [], srcs := [] }

/-- `div.approx{.ftz}.f32`. -/
abbrev divI (fz : Bool) : FloatInstr :=
  { op := .div, ty := ty1 .f32, mode := .approx, ftz := fz, dsts := [], srcs := [] }

/-- The steps of the Core rules below: read the sources' data, then the lane rule. -/
macro "core_float" : tactic => `(tactic|
  simp [execLocal, Op.rule, FloatInstr.rule, execFloat, boolCombine, coreFloat, ty1,
    FloatFmt.bytes, floatLane, bind, Except.bind, Except.map, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw, *])

/-- `core_float` for register sources. -/
macro "core_float_reg" : tactic => `(tactic|
  simp [execLocal, Op.rule, FloatInstr.rule, execFloat, boolCombine, coreFloat, ty1,
    FloatFmt.bytes, floatLane, readValue, readReg, bind, Except.bind, Except.map, pure,
    Except.pure, throw, throwThe, MonadExceptOf.throw, *])

/-- `lg2.approx{.ftz}.f32`. -/
abbrev lg2I (fz : Bool) : FloatInstr :=
  { op := .lg2, ty := ty1 .f32, mode := .approx, ftz := fz, dsts := [], srcs := [] }

theorem execLocal_lg2_core {t : TState} {fz : Bool} {d : Nat} {a : Opnd} {va : Value}
    (ha : OpndIs L g t a va) :
    execLocal L g t (.float { lg2I fz with dsts := [some d], srcs := [a] }) =
      (coreFloat (lg2I fz) [va]).map fun v => PTX.next (setReg t d v) := by
  have hl : FloatInstr.lane { lg2I fz with dsts := [some d], srcs := [a] } =
      FloatInstr.lane (lg2I fz) := rfl
  obtain ⟨ha, -⟩ := ha
  cases hxa : classify .f32 va with
  | error e => core_float
  | ok xa =>
  cases hlane : FloatInstr.lane (lg2I fz) [xa] with
  | none => core_float
  | some o => cases o <;> core_float

/-- A zero payload classifies as `+0`. -/
theorem classify_f32_zero : classify .f32 (.float .f32 0) = .ok (.zero false) := by
  obtain ⟨q, hq, h⟩ := classify_float_repr (fmt := .f32) (x := 0)
    ⟨0, 0, rfl, by simp⟩
  rw [h]
  have : q = 0 := by exact_mod_cast hq
  subst this
  rfl

/-- **Core's `lg2.approx.f32` of `+0` is `f32` negative infinity.** -/
theorem coreFloat_lg2_zero (fz : Bool) :
    coreFloat (lg2I fz) [.float .f32 0] = .ok (.bits 32 (BitVec.ofNat 64 0xFF800000)) := by
  simp only [coreFloat, floatLane, List.range, List.range.loop, List.mapM_cons,
    List.mapM_nil, ite_true, classify_f32_zero, bind, Except.bind, pure, Except.pure]
  cases fz <;> rfl

theorem execLocal_fma_core {t : TState} {rnd : FloatRound} {fz : Bool} {d : Nat}
    {a b c : Opnd} {va vb vc : Value}
    (ha : OpndIs L g t a va) (hb : OpndIs L g t b vb) (hc : OpndIs L g t c vc) :
    execLocal L g t (.float { fmaI rnd fz with dsts := [some d], srcs := [a, b, c] }) =
      (coreFloat (fmaI rnd fz) [va, vb, vc]).map fun v => PTX.next (setReg t d v) := by
  have hl : FloatInstr.lane { fmaI rnd fz with dsts := [some d], srcs := [a, b, c] } =
      FloatInstr.lane (fmaI rnd fz) := rfl
  obtain ⟨ha, -⟩ := ha; obtain ⟨hb, -⟩ := hb; obtain ⟨hc, -⟩ := hc
  cases hxa : classify .f32 va with
  | error e => core_float
  | ok xa =>
  cases hxb : classify .f32 vb with
  | error e => core_float
  | ok xb =>
  cases hxc : classify .f32 vc with
  | error e => core_float
  | ok xc =>
  cases hlane : FloatInstr.lane (fmaI rnd fz) [xa, xb, xc] with
  | none => core_float
  | some o => cases o <;> core_float

theorem execLocal_add_core {t : TState} {fz : Bool} {d : Nat} {a b : Opnd} {va vb : Value}
    (ha : OpndIs L g t a va) (hb : OpndIs L g t b vb) :
    execLocal L g t (.float { addI fz with dsts := [some d], srcs := [a, b] }) =
      (coreFloat (addI fz) [va, vb]).map fun v => PTX.next (setReg t d v) := by
  have hl : FloatInstr.lane { addI fz with dsts := [some d], srcs := [a, b] } =
      FloatInstr.lane (addI fz) := rfl
  obtain ⟨ha, -⟩ := ha; obtain ⟨hb, -⟩ := hb
  cases hxa : classify .f32 va with
  | error e => core_float
  | ok xa =>
  cases hxb : classify .f32 vb with
  | error e => core_float
  | ok xb =>
  cases hlane : FloatInstr.lane (addI fz) [xa, xb] with
  | none => core_float
  | some o => cases o <;> core_float

theorem execLocal_div_core {t : TState} {fz : Bool} {d : Nat} {a b : Opnd} {va vb : Value}
    (ha : OpndIs L g t a va) (hb : OpndIs L g t b vb) :
    execLocal L g t (.float { divI fz with dsts := [some d], srcs := [a, b] }) =
      (coreFloat (divI fz) [va, vb]).map fun v => PTX.next (setReg t d v) := by
  have hl : FloatInstr.lane { divI fz with dsts := [some d], srcs := [a, b] } =
      FloatInstr.lane (divI fz) := rfl
  obtain ⟨ha, -⟩ := ha; obtain ⟨hb, -⟩ := hb
  cases hxa : classify .f32 va with
  | error e => core_float
  | ok xa =>
  cases hxb : classify .f32 vb with
  | error e => core_float
  | ok xb =>
  cases hlane : FloatInstr.lane (divI fz) [xa, xb] with
  | none => core_float
  | some o => cases o <;> core_float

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
  V5.Step.idealOr (idealVal f vs) (coreFloat f vs)

/-- A finite operand of an approximation as a real; `none` for an infinite or NaN one. -/
def finiteVal (v : Value) : Option (Exec ℝ) :=
  bindRead (readEReal .f32 v) fun x => if x = ⊤ ∨ x = ⊥ then none else some (pure x.toReal)

/-- The exact function of `div.approx.f32` and `rsqrt.approx.f32` on source values (ASM-APPROX),
`none` where an operand is infinite or NaN. -/
def approxVal (f : FloatInstr) (vs : List Value) : Option (Exec Value) :=
  match f.op, vs with
  | .div, [a, b] => bindRead (finiteVal a) fun x => bindRead (finiteVal b) fun y =>
      some (if y = 0 then throw .badValue else pure (.float .f32 (x / y)))
  | .rsqrt, [a] => bindRead (finiteVal a) fun x =>
      some (if x ≤ 0 then throw .badValue else pure (.float .f32 (1 / Real.sqrt x)))
  | _, _ => some (throw .noRule)

/-- **The outcome of an approximation** read as its exact function: the exact value, or the Core
table's where the rule declines. -/
@[irreducible] def approxE (f : FloatInstr) (vs : List Value) : Exec Value :=
  V5.Step.idealOr (approxVal f vs) (coreFloat f vs)

private theorem finiteVal_of {v : Value} {x : ℝ} (h : valFloat .f32 v = .ok x) :
    finiteVal v = some (.ok x) := by
  simp [finiteVal, V5.Step.readEReal_of_valFloat h, bindRead, pure, Except.pure]

theorem approxE_div_fin {fz : Bool} {va vb : Value} {x y : ℝ} (hx : valFloat .f32 va = .ok x)
    (hy : valFloat .f32 vb = .ok y) (hy0 : y ≠ 0) :
    approxE (divI fz) [va, vb] = .ok (.float .f32 (x / y)) := by
  simp [approxE, approxVal, finiteVal_of hx, finiteVal_of hy, bindRead, hy0,
    V5.Step.idealOr, pure, Except.pure]

theorem readFinite_of {t : TState} {a : Opnd} {v : Value}
    (h : readERealOpnd t .f32 a = readEReal .f32 v) : readFinite t .f32 a = finiteVal v := by
  simp only [readFinite, finiteVal, h]

/-- `setp.c{.ftz}.f32` with one destination and no Boolean operation. -/
abbrev setpI (c : FCmp) (fz : Bool) : FloatInstr :=
  { op := .setp c none, ty := ty1 .f32, ftz := fz, dsts := [], srcs := [] }

/-- The Boolean the Core rule (THREAD-FLOAT) of a one-lane comparison `f` writes, from the values
`va`, `vb` of its sources: the comparison of their data. -/
def coreSetp (f : FloatInstr) (va vb : Value) : Exec Bool := do
  let xa ← classify f.ty.fmt va
  let xb ← classify f.ty.fmt vb
  match f.lane [xa, xb] with
  | some (.pred r) => pure r
  | _ => throw .noRule

theorem execLocal_setp_core {t : TState} {c : FCmp} {fz : Bool} {p : Nat} {a b : Opnd}
    {va vb : Value} (ha : OpndIs L g t a va) (hb : OpndIs L g t b vb) :
    execLocal L g t (.float { setpI c fz with dsts := [some p], srcs := [a, b] }) =
      (coreSetp (setpI c fz) va vb).map fun r => PTX.next (setReg t p (.pred r)) := by
  have hl : FloatInstr.lane { setpI c fz with dsts := [some p], srcs := [a, b] } =
      FloatInstr.lane (setpI c fz) := rfl
  obtain ⟨ha, -⟩ := ha; obtain ⟨hb, -⟩ := hb
  unfold coreSetp
  cases hxa : classify .f32 va with
  | error e => core_float
  | ok xa =>
  cases hxb : classify .f32 vb with
  | error e => core_float
  | ok xb =>
  cases hlane : FloatInstr.lane (setpI c fz) [xa, xb] with
  | none => core_float
  | some o =>
    cases o with
    | pred r => core_float
    | val v => simp [FloatInstr.lane, FloatInstr.rule] at hlane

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

/-- **The local step of a comparison** with operands that hold `va` and `vb` and no infinite
constant operand: it writes the outcome `setpE` or faults. -/
theorem exec_setpE {t : TState} (hA : IdealAt A (.setp .f32) L g t)
    (hD : V5.Step.DeclineAt A (.setp .f32) L g t) {c : FCmp} {cmp : Cmp} {fz : Bool} {p : Nat}
    {a b : Opnd} {va vb : Value} (hc : c = .ord cmp ∨ c = .unord cmp)
    (hinfa : isInfConst a = false) (hinfb : isInfConst b = false)
    (ha : OpndIs L g t a va) (hb : OpndIs L g t b vb) :
    execLocalA A L g t (.float { setpI c fz with dsts := [some p], srcs := [a, b] }) =
      (setpE c fz va vb).map fun r => PTX.next (setReg t p (.pred r)) := by
  have hf : FloatForm.ofOp (.float { setpI c fz with dsts := [some p], srcs := [a, b] }) =
      some (.setp .f32) := by
    rcases hc with rfl | rfl <;> simp [FloatForm.ofOp, hinfa, hinfb]
  have hbase : fcmpBase c = some cmp := by rcases hc with rfl | rfl <;> rfl
  have hI : execIdealFloat L g t (.float { setpI c fz with dsts := [some p], srcs := [a, b] }) =
      (idealSetp c va vb).map (Except.map fun r => PTX.next (setReg t p (.pred r))) := by
    rw [idealSetp, hbase]
    rcases hc with rfl | rfl <;>
    · simp only [execIdealFloat, ha.2, hb.2, V5.Step.bindRead_map]
      rcases readEReal .f32 va with _ | (e | x)
      · rfl
      · rfl
      rcases readEReal .f32 vb with _ | (e | y) <;> rfl
  unfold setpE
  cases hv : idealSetp c va vb with
  | none => rw [hD _ hf (by rw [hI, hv]; rfl), execLocal_setp_core ha hb]
  | some r => rw [hA _ hf _ (by rw [hI, hv]; rfl)]

/-- `mul{.ftz}.f32` without a rounding modifier. -/
abbrev mulI (fz : Bool) : FloatInstr :=
  { op := .mul, ty := ty1 .f32, ftz := fz, dsts := [], srcs := [] }

/-- `sub{.ftz}.f32` without a rounding modifier. -/
abbrev subI (fz : Bool) : FloatInstr :=
  { op := .sub, ty := ty1 .f32, ftz := fz, dsts := [], srcs := [] }

theorem execLocal_mul_core {t : TState} {fz : Bool} {d : Nat} {a b : Opnd} {va vb : Value}
    (ha : OpndIs L g t a va) (hb : OpndIs L g t b vb) :
    execLocal L g t (.float { mulI fz with dsts := [some d], srcs := [a, b] }) =
      (coreFloat (mulI fz) [va, vb]).map fun v => PTX.next (setReg t d v) := by
  have hl : FloatInstr.lane { mulI fz with dsts := [some d], srcs := [a, b] } =
      FloatInstr.lane (mulI fz) := rfl
  obtain ⟨ha, -⟩ := ha; obtain ⟨hb, -⟩ := hb
  cases hxa : classify .f32 va with
  | error e => core_float
  | ok xa =>
  cases hxb : classify .f32 vb with
  | error e => core_float
  | ok xb =>
  cases hlane : FloatInstr.lane (mulI fz) [xa, xb] with
  | none => core_float
  | some o => cases o <;> core_float

theorem execLocal_sub_core {t : TState} {fz : Bool} {d : Nat} {a b : Opnd} {va vb : Value}
    (ha : OpndIs L g t a va) (hb : OpndIs L g t b vb) :
    execLocal L g t (.float { subI fz with dsts := [some d], srcs := [a, b] }) =
      (coreFloat (subI fz) [va, vb]).map fun v => PTX.next (setReg t d v) := by
  have hl : FloatInstr.lane { subI fz with dsts := [some d], srcs := [a, b] } =
      FloatInstr.lane (subI fz) := rfl
  obtain ⟨ha, -⟩ := ha; obtain ⟨hb, -⟩ := hb
  cases hxa : classify .f32 va with
  | error e => core_float
  | ok xa =>
  cases hxb : classify .f32 vb with
  | error e => core_float
  | ok xb =>
  cases hlane : FloatInstr.lane (subI fz) [xa, xb] with
  | none => core_float
  | some o => cases o <;> core_float

/-- The ideal-real outcome of `mul.f32` on source values; `none` where the rule declines. -/
abbrev idealMul := V5.Step.idealBin mulEReal

/-- The ideal-real outcome of `sub.f32` on source values; `none` where the rule declines. -/
abbrev idealSub := V5.Step.idealBin (fun x y => addEReal x (-y))

/-- **The outcome of `mul.f32`**: the ideal outcome, or the Core rule's where it declines. -/
@[expose, irreducible] def mulE (fz : Bool) (va vb : Value) : Exec Value :=
  V5.Step.idealOr (idealMul va vb) (coreFloat (mulI fz) [va, vb])

/-- **The outcome of `sub.f32`**: the ideal outcome, or the Core rule's where it declines. -/
@[expose, irreducible] def subE (fz : Bool) (va vb : Value) : Exec Value :=
  V5.Step.idealOr (idealSub va vb) (coreFloat (subI fz) [va, vb])

/-- **The local step of `mul.f32 d, a, b`** writes the outcome's value or faults. -/
theorem exec_mulE {t : TState} (hI : IdealAt A (.mul .f32) L g t)
    (hD : V5.Step.DeclineAt A (.mul .f32) L g t) {fz : Bool} {d : Nat} {a b : Opnd} {va vb : Value}
    (ha : OpndIs L g t a va) (hb : OpndIs L g t b vb) :
    execLocalA A L g t (.float { mulI fz with dsts := [some d], srcs := [a, b] }) =
      (mulE fz va vb).map fun v => PTX.next (setReg t d v) := by
  have hf : FloatForm.ofOp (.float { mulI fz with dsts := [some d], srcs := [a, b] }) =
      some (.mul .f32) := by simp [FloatForm.ofOp]
  have hi : execIdealFloat L g t (.float { mulI fz with dsts := [some d], srcs := [a, b] }) =
      (idealMul va vb).map (Except.map fun v => PTX.next (setReg t d v)) := by
    simp only [execIdealFloat, idealMul, V5.Step.idealBin, ha.2, hb.2,
      V5.Step.bindRead_map, Option.map_map, Function.comp_def, Except.map, pure, Except.pure]
  unfold mulE
  exact V5.Step.execLocalA_idealOr hf hI hD hi (execLocal_mul_core ha hb)

/-- **The local step of `sub.f32 d, a, b`** writes the outcome's value or faults. -/
theorem exec_subE {t : TState} (hI : IdealAt A (.subRn .f32) L g t)
    (hD : V5.Step.DeclineAt A (.subRn .f32) L g t) {fz : Bool} {d : Nat}
    {a b : Opnd} {va vb : Value}
    (ha : OpndIs L g t a va) (hb : OpndIs L g t b vb) :
    execLocalA A L g t (.float { subI fz with dsts := [some d], srcs := [a, b] }) =
      (subE fz va vb).map fun v => PTX.next (setReg t d v) := by
  have hf : FloatForm.ofOp (.float { subI fz with dsts := [some d], srcs := [a, b] }) =
      some (.subRn .f32) := by simp [FloatForm.ofOp]
  have hi : execIdealFloat L g t (.float { subI fz with dsts := [some d], srcs := [a, b] }) =
      (idealSub va vb).map (Except.map fun v => PTX.next (setReg t d v)) := by
    simp only [execIdealFloat, idealSub, V5.Step.idealBin, ha.2, hb.2,
      V5.Step.bindRead_map, Option.map_map, Function.comp_def, Except.map, pure, Except.pure]
  unfold subE
  exact V5.Step.execLocalA_idealOr hf hI hD hi (execLocal_sub_core ha hb)

/-- **The local step of `add.f32 d, a, b`** at a state writes the outcome's value or faults. -/
theorem exec_addE_at {t : TState} (hI : IdealAt A (.add .f32) L g t)
    (hD : V5.Step.DeclineAt A (.add .f32) L g t) {fz : Bool} {d : Nat} {a b : Opnd} {va vb : Value}
    (ha : OpndIs L g t a va) (hb : OpndIs L g t b vb) :
    execLocalA A L g t (.float { addI fz with dsts := [some d], srcs := [a, b] }) =
      (floatE (addI fz) [va, vb]).map fun v => PTX.next (setReg t d v) := by
  have hf : FloatForm.ofOp (.float { addI fz with dsts := [some d], srcs := [a, b] }) =
      some (.add .f32) := by simp [FloatForm.ofOp]
  have hi : execIdealFloat L g t (.float { addI fz with dsts := [some d], srcs := [a, b] }) =
      (idealVal (addI fz) [va, vb]).map (Except.map fun v => PTX.next (setReg t d v)) := by
    simp only [execIdealFloat, idealVal, ha.2, hb.2,
      V5.Step.bindRead_map, Option.map_map, Function.comp_def, Except.map, pure, Except.pure]
  unfold floatE
  exact V5.Step.execLocalA_idealOr hf hI hD hi (execLocal_add_core ha hb)

/-- **The local step of a comparison with an infinite constant operand** (the form `setpInf`)
writes the outcome `setpE` or faults. -/
theorem exec_setpInfE {t : TState} (hA : IdealAt A (.setpInf .f32) L g t)
    (hD : V5.Step.DeclineAt A (.setpInf .f32) L g t) {c : FCmp} {cmp : Cmp} {fz : Bool} {p : Nat}
    {a b : Opnd} {va vb : Value} (hc : c = .ord cmp ∨ c = .unord cmp)
    (hinf : (isInfConst a || isInfConst b) = true)
    (ha : OpndIs L g t a va) (hb : OpndIs L g t b vb) :
    execLocalA A L g t (.float { setpI c fz with dsts := [some p], srcs := [a, b] }) =
      (setpE c fz va vb).map fun r => PTX.next (setReg t p (.pred r)) := by
  have hf : FloatForm.ofOp (.float { setpI c fz with dsts := [some p], srcs := [a, b] }) =
      some (.setpInf .f32) := by
    rcases hc with rfl | rfl <;> simp [FloatForm.ofOp, hinf]
  have hbase : fcmpBase c = some cmp := by rcases hc with rfl | rfl <;> rfl
  have hI : execIdealFloat L g t (.float { setpI c fz with dsts := [some p], srcs := [a, b] }) =
      (idealSetp c va vb).map (Except.map fun r => PTX.next (setReg t p (.pred r))) := by
    rw [idealSetp, hbase]
    rcases hc with rfl | rfl <;>
    · simp only [execIdealFloat, ha.2, hb.2, V5.Step.bindRead_map]
      rcases readEReal .f32 va with _ | (e | x)
      · rfl
      · rfl
      rcases readEReal .f32 vb with _ | (e | y) <;> rfl
  unfold setpE
  cases hv : idealSetp c va vb with
  | none => rw [hD _ hf (by rw [hI, hv]; rfl), execLocal_setp_core ha hb]
  | some r => rw [hA _ hf _ (by rw [hI, hv]; rfl)]

/-- `ex2.approx{.ftz}.f32`. -/
abbrev ex2I (fz : Bool) : FloatInstr :=
  { op := .ex2, ty := ty1 .f32, mode := .approx, ftz := fz, dsts := [], srcs := [] }

theorem execLocal_ex2_core {t : TState} {fz : Bool} {d : Nat} {a : Opnd} {va : Value}
    (ha : OpndIs L g t a va) :
    execLocal L g t (.float { ex2I fz with dsts := [some d], srcs := [a] }) =
      (coreFloat (ex2I fz) [va]).map fun v => PTX.next (setReg t d v) := by
  have hl : FloatInstr.lane { ex2I fz with dsts := [some d], srcs := [a] } =
      FloatInstr.lane (ex2I fz) := rfl
  obtain ⟨ha, -⟩ := ha
  cases hxa : classify .f32 va with
  | error e => core_float
  | ok xa =>
  cases hlane : FloatInstr.lane (ex2I fz) [xa] with
  | none => core_float
  | some o => cases o <;> core_float

/-- The exact power of two of a finite operand (ASM-APPROX), `none` where the operand is infinite
or NaN. -/
def ex2Val (va : Value) : Option (Exec Value) :=
  bindRead (finiteVal va) fun x => some (pure (.float .f32 (Real.rpow 2 x)))

/-- **The outcome of an approximate power of two** read as its exact function: the exact value,
or the Core table's where the rule declines. -/
@[irreducible] def ex2E (fz : Bool) (va : Value) : Exec Value :=
  V5.Step.idealOr (ex2Val va) (coreFloat (ex2I fz) [va])

/-- **The local step of an approximate power of two** writes the outcome `ex2E` or faults. -/
theorem exec_ex2E {t : TState} (hA : V5.Step.ApproxAt A (.ex2 .f32) L g t)
    (hD : V5.Step.ApproxDeclineAt A (.ex2 .f32) L g t) {fz : Bool} {d : Nat} {a : Opnd} {va : Value}
    (ha : OpndIs L g t a va) :
    execLocalA A L g t (.float { ex2I fz with dsts := [some d], srcs := [a] }) =
      (ex2E fz va).map fun v => PTX.next (setReg t d v) := by
  have hf : ApproxForm.ofOp (.float { ex2I fz with dsts := [some d], srcs := [a] }) =
      some (.ex2 .f32) := by simp [ApproxForm.ofOp]
  have hI : execApproxExact t (.float { ex2I fz with dsts := [some d], srcs := [a] }) =
      (ex2Val va).map (Except.map fun v => PTX.next (setReg t d v)) := by
    simp only [execApproxExact, ex2Val, readFinite_of ha.2, V5.Step.bindRead_map]
    rcases finiteVal va with _ | (e | x)
    · rfl
    · rfl
    rfl
  unfold ex2E
  exact V5.Step.execLocalA_approxOr hf hA hD hI (execLocal_ex2_core ha)

/-- `fma.rn.f32x2 d, a, b, e`: the elementwise product-sum of the pairs `a · b + e`. -/
@[expose] def fma2Op (d a b e : Nat) : Op :=
  .float { op := .fma, ty := ⟨.f32, 2⟩, rnd := some .rn, dsts := [some d],
           srcs := [.reg a, .reg b, .reg e] }

/-- `fma.rn.f32x2`. -/
abbrev fma2I : FloatInstr :=
  { op := .fma, ty := ⟨.f32, 2⟩, rnd := some .rn, dsts := [], srcs := [] }

/-- The ideal-real outcome of `fma.rn.f32x2` on source values, as `execIdealFloat` computes it for
registers that hold them; `none` where the rule declines in a lane. -/
def idealFma2 (va vb vc : Value) : Option (Exec Value) :=
  bindRead (pairRead va) fun (x0, x1) => bindRead (pairRead vb) fun (y0, y1) =>
    bindRead (pairRead vc) fun (z0, z1) =>
      match (mulEReal x0 y0).bind (addEReal · z0), (mulEReal x1 y1).bind (addEReal · z1) with
      | some r0, some r1 => some (pure (.pair (erealValue .f32 r0) (erealValue .f32 r1)))
      | _, _ => none

/-- **The outcome of `fma.rn.f32x2`**: the ideal outcome, or the Core rule's where the ideal rule
declines. -/
@[irreducible] def fma2E (va vb vc : Value) : Exec Value :=
  V5.Step.idealOr (idealFma2 va vb vc) (coreFloat fma2I [va, vb, vc])

theorem fma2Op_eq (d a b c : Nat) :
    fma2Op d a b c = .float { fma2I with dsts := [some d], srcs := [.reg a, .reg b, .reg c] } :=
  rfl

theorem fma2Op_form (d a b c : Nat) :
    FloatForm.ofOp (fma2Op d a b c) = some .fmaRnF32x2 := by
  simp [fma2Op, FloatForm.ofOp]

theorem execLocal_fma2_core {t : TState} {d a b c : Nat} {va vb vc : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) (hc : t.regs c = some vc) :
    execLocal L g t (fma2Op d a b c) =
      (coreFloat fma2I [va, vb, vc]).map fun v => PTX.next (setReg t d v) := by
  rw [fma2Op_eq]
  have hl : FloatInstr.lane { fma2I with dsts := [some d], srcs := [.reg a, .reg b, .reg c] } =
      FloatInstr.lane fma2I := rfl
  have h2 : List.range 2 = [0, 1] := rfl
  cases hxa : classify .f32 (splitValue 64 va).1 with
  | error e => core_float_reg
  | ok xa =>
  cases hxb : classify .f32 (splitValue 64 vb).1 with
  | error e => core_float_reg
  | ok xb =>
  cases hxc : classify .f32 (splitValue 64 vc).1 with
  | error e => core_float_reg
  | ok xc =>
  cases hl0 : FloatInstr.lane fma2I [xa, xb, xc] with
  | none => core_float_reg
  | some o =>
  cases hya : classify .f32 (splitValue 64 va).2 with
  | error e => core_float_reg
  | ok ya =>
  cases hyb : classify .f32 (splitValue 64 vb).2 with
  | error e => core_float_reg
  | ok yb =>
  cases hyc : classify .f32 (splitValue 64 vc).2 with
  | error e => core_float_reg
  | ok yc =>
  cases hl1 : FloatInstr.lane fma2I [ya, yb, yc] with
  | none => core_float_reg
  | some o' => cases o <;> cases o' <;> core_float_reg

theorem execIdeal_fma2 {t : TState} {d a b c : Nat} {va vb vc : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) (hc : t.regs c = some vc) :
    execIdealFloat L g t (fma2Op d a b c) =
      (idealFma2 va vb vc).map (Except.map fun v => PTX.next (setReg t d v)) := by
  simp only [fma2Op, execIdealFloat, idealFma2, pairRead,
    V5.Step.readERealPair_reg (L := L) (g := g) ha,
    V5.Step.readERealPair_reg (L := L) (g := g) hb, V5.Step.readERealPair_reg (L := L) (g := g) hc,
    V5.Step.bindRead_map]
  rcases V5.Step.readPairV va with _ | (e | ⟨x0, x1⟩)
  · rfl
  · rfl
  rcases V5.Step.readPairV vb with _ | (e | ⟨y0, y1⟩)
  · rfl
  · rfl
  rcases V5.Step.readPairV vc with _ | (e | ⟨z0, z1⟩)
  · rfl
  · rfl
  simp only [bindRead]
  rcases (mulEReal x0 y0).bind (addEReal · z0) with _ | r0 <;>
    rcases (mulEReal x1 y1).bind (addEReal · z1) with _ | r1 <;> rfl

/-- **The local step of `fma.rn.f32x2 d, a, b, c`** writes the outcome's value or faults. -/
theorem exec_fma2E {t : TState} (hI : IdealAt A .fmaRnF32x2 L g t)
    (hD : V5.Step.DeclineAt A .fmaRnF32x2 L g t) {d a b c : Nat} {va vb vc : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) (hc : t.regs c = some vc) :
    execLocalA A L g t (fma2Op d a b c) =
      (fma2E va vb vc).map fun v => PTX.next (setReg t d v) := by
  have hi := execIdeal_fma2 (L := L) (g := g) (d := d) ha hb hc
  unfold fma2E
  exact V5.Step.execLocalA_idealOr (fma2Op_form d a b c) hI hD hi
    (execLocal_fma2_core ha hb hc)

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Assumption

noncomputable section

section
variable {A : List Assumption} {L : Launch} {g : Nat}

/-- The scalar maximum in the softmax update. -/
abbrev maxFI : FloatInstr :=
  { op := .max, ty := ty1 .f32, ftz := true, dsts := [], srcs := [] }

/-- The two packed lane additions in the mask and output windows. -/
abbrev add2NI : FloatInstr :=
  { op := .add, ty := ⟨.f32, 2⟩, dsts := [], srcs := [] }

/-- The maximum uses the ideal reading when both inputs have one. -/
@[expose, irreducible]
def maxFE (va vb : Value) : Exec Value :=
  V5.Step.idealOr (V5.Step.idealBin V5.Step.maxOp va vb) (coreFloat maxFI [va, vb])

/-- The packed sum uses the ideal operation on each pair of lanes. -/
@[expose, irreducible]
def add2NE (va vb : Value) : Exec Value :=
  V5.Step.idealOr (V5.Step.idealPair addEReal va vb) (coreFloat add2NI [va, vb])

private theorem coreMaximum {t : TState} {d : Nat} {a b : Opnd} {va vb : Value}
    (ha : OpndIs L g t a va) (hb : OpndIs L g t b vb) :
    execLocal L g t (.float { maxFI with dsts := [some d], srcs := [a, b] }) =
      (coreFloat maxFI [va, vb]).map fun v => PTX.next (setReg t d v) := by
  have hl : FloatInstr.lane { maxFI with dsts := [some d], srcs := [a, b] } =
      FloatInstr.lane maxFI := rfl
  obtain ⟨ha, -⟩ := ha
  obtain ⟨hb, -⟩ := hb
  cases hxa : classify .f32 va with
  | error e => core_float
  | ok xa =>
    cases hxb : classify .f32 vb with
    | error e => core_float
    | ok xb =>
      cases hres : FloatInstr.lane maxFI [xa, xb] with
      | none => core_float
      | some result => cases result <;> core_float

/-- The maximum step writes the value returned by the local scalar rule. -/
theorem exec_maxFE {t : TState} (hA : IdealAt A (.max .f32) L g t)
    (hD : V5.Step.DeclineAt A (.max .f32) L g t) {d : Nat} {a b : Opnd} {va vb : Value}
    (ha : OpndIs L g t a va) (hb : OpndIs L g t b vb) :
    execLocalA A L g t (.float { maxFI with dsts := [some d], srcs := [a, b] }) =
      (maxFE va vb).map fun v => PTX.next (setReg t d v) := by
  have hf : FloatForm.ofOp (.float { maxFI with dsts := [some d], srcs := [a, b] }) =
      some (.max .f32) := by simp [FloatForm.ofOp]
  have hI : execIdealFloat L g t (.float { maxFI with dsts := [some d], srcs := [a, b] }) =
      (V5.Step.idealBin V5.Step.maxOp va vb).map
        (Except.map fun v => PTX.next (setReg t d v)) := by
    simp only [execIdealFloat, V5.Step.idealBin, V5.Step.maxOp, ha.2, hb.2, V5.Step.bindRead_map,
      Option.map_map]
    rfl
  unfold maxFE
  exact V5.Step.execLocalA_idealOr hf hA hD hI (coreMaximum ha hb)

/-- The local rule of the fused multiply-add has the same ideal and fallback values. -/
theorem exec_floatE_fma_at {t : TState} (hA : IdealAt A (.fma .f32) L g t)
    (hD : V5.Step.DeclineAt A (.fma .f32) L g t) {rnd : FloatRound} {fz : Bool} {d : Nat}
    {a b c : Opnd} {va vb vc : Value}
    (ha : OpndIs L g t a va) (hb : OpndIs L g t b vb) (hc : OpndIs L g t c vc) :
    execLocalA A L g t (.float { fmaI rnd fz with dsts := [some d], srcs := [a, b, c] }) =
      (floatE (fmaI rnd fz) [va, vb, vc]).map fun v => PTX.next (setReg t d v) := by
  have hf : FloatForm.ofOp (.float { fmaI rnd fz with dsts := [some d], srcs := [a, b, c] }) =
      some (.fma .f32) := by simp [FloatForm.ofOp]
  have hI : execIdealFloat L g t (.float { fmaI rnd fz with dsts := [some d], srcs := [a, b, c] }) =
      (idealVal (fmaI rnd fz) [va, vb, vc]).map
        (Except.map fun v => PTX.next (setReg t d v)) := by
    simp only [execIdealFloat, idealVal, ha.2, hb.2, hc.2, V5.Step.bindRead_map, Option.map_map,
      Function.comp_def, Except.map, pure, Except.pure]
  have h := V5.Step.execLocalA_idealOr hf hA hD hI (execLocal_fma_core ha hb hc)
  unfold floatE
  cases hi : idealVal (fmaI rnd fz) [va, vb, vc] <;>
    simpa only [V5.Step.idealOr, hi, Option.getD] using h

/-- The ideal maximum reads two extended reals. -/
theorem maxFE_reads {va vb : Value} {x y : EReal}
    (hx : readEReal .f32 va = some (.ok x)) (hy : readEReal .f32 vb = some (.ok y)) :
    maxFE va vb = .ok (erealValue .f32 (max x y)) := by
  unfold maxFE
  rw [V5.Step.idealBin_of hx hy rfl]
  rfl

/-- The packed addition reads both lanes and writes their sums. -/
theorem add2NE_reads {va vb : Value} {x0 x1 y0 y1 z0 z1 : EReal}
    (hx : pairRead va = some (.ok (x0, x1))) (hy : pairRead vb = some (.ok (y0, y1)))
    (hz0 : addEReal x0 y0 = some z0) (hz1 : addEReal x1 y1 = some z1) :
    add2NE va vb = .ok (.pair (erealValue .f32 z0) (erealValue .f32 z1)) := by
  change V5.Step.readPairV va = _ at hx
  change V5.Step.readPairV vb = _ at hy
  simp only [add2NE, V5.Step.idealPair, V5.Step.idealOr, hx, hy, bindRead, hz0, hz1, Option.getD]

/-- The bit pattern written for a finite or masked real reads as that real. -/
theorem readEReal_erealValue {x : EReal} (h : x ≠ ⊤) :
    readEReal .f32 (erealValue .f32 x) = some (.ok x) := by
  induction x using EReal.rec with
  | bot => simpa only [V5.Step.erealValue_bot] using V5.Core.readEReal_negInf
  | coe r => simpa only [V5.Step.erealValue_coe] using V5.Core.readEReal_float r
  | top => exact (h rfl).elim

/-- The ideal product has the given extended-real outcome on the two read operands. -/
theorem mulE_reads {fz : Bool} {va vb : Value} {x y z : EReal}
    (hx : readEReal .f32 va = some (.ok x)) (hy : readEReal .f32 vb = some (.ok y))
    (hz : mulEReal x y = some z) : mulE fz va vb = .ok (erealValue .f32 z) := by
  have h : idealMul va vb = V5.Step.idealBin mulEReal va vb := rfl
  unfold mulE
  rw [h, V5.Step.idealBin_of hx hy hz]
  rfl

/-- The ideal difference has the given extended-real outcome. -/
theorem subE_reads {fz : Bool} {va vb : Value} {x y z : EReal}
    (hx : readEReal .f32 va = some (.ok x)) (hy : readEReal .f32 vb = some (.ok y))
    (hz : addEReal x (-y) = some z) : subE fz va vb = .ok (erealValue .f32 z) := by
  have h : idealSub va vb = V5.Step.idealBin (fun x y => addEReal x (-y)) va vb := rfl
  unfold subE
  rw [h, V5.Step.idealBin_of hx hy hz]
  rfl

/-- The scalar sum reads both sources before applying the extended-real addition. -/
theorem addE_reads {fz : Bool} {va vb : Value} {x y z : EReal}
    (hx : readEReal .f32 va = some (.ok x)) (hy : readEReal .f32 vb = some (.ok y))
    (hz : addEReal x y = some z) : floatE (addI fz) [va, vb] = .ok (erealValue .f32 z) := by
  have h : idealVal (addI fz) [va, vb] = V5.Step.idealBin addEReal va vb := rfl
  unfold floatE
  rw [h, V5.Step.idealBin_of hx hy hz]
  rfl

theorem pairRead_of_reads {v : Value} {x0 x1 : EReal}
    (h0 : readEReal .f32 (splitValue 64 v).1 = some (.ok x0))
    (h1 : readEReal .f32 (splitValue 64 v).2 = some (.ok x1)) :
    pairRead v = some (.ok (x0, x1)) := by
  change V5.Step.readPairV v = _
  simp only [V5.Step.readPairV, h0, h1, pure, Except.pure]

theorem fma2E_reads {va vb vc : Value} {x0 x1 y0 y1 z0 z1 w0 w1 : EReal}
    (hx : pairRead va = some (.ok (x0, x1))) (hy : pairRead vb = some (.ok (y0, y1)))
    (hz : pairRead vc = some (.ok (z0, z1)))
    (hw0 : (mulEReal x0 y0).bind (addEReal · z0) = some w0)
    (hw1 : (mulEReal x1 y1).bind (addEReal · z1) = some w1) :
    fma2E va vb vc = .ok (.pair (erealValue .f32 w0) (erealValue .f32 w1)) := by
  simp only [fma2E, idealFma2, hx, hy, hz, bindRead, hw0, hw1,
    pure, Except.pure, V5.Step.idealOr, Option.getD]

theorem ex2E_real {fz : Bool} {v : Value} {r : ℝ}
    (h : readEReal .f32 v = some (.ok (r : EReal))) :
    ex2E fz v = .ok (.float .f32 (Real.rpow 2 r)) := by
  simp only [ex2E, ex2Val, finiteVal, h, bindRead, EReal.coe_ne_top, EReal.coe_ne_bot, or_self,
    ↓reduceIte, EReal.toReal_coe, pure, Except.pure, V5.Step.idealOr, Option.getD]

theorem ex2E_negInf (fz : Bool) : ex2E fz negInf32 = .ok (.float .f32 0) := by
  have h : ex2Val negInf32 = none := by
    simp [ex2Val, finiteVal, readEReal_negInf, bindRead]
  have hc : coreFloat (ex2I fz) [negInf32] = .ok (FVal.toValue .f32 (.zero false)) := by
    cases fz <;> rfl
  unfold ex2E
  rw [h]
  exact hc

private theorem truncBits32_toNat (x : BitVec 64) : (truncBits 32 x).toNat = x.toNat % 2 ^ 32 := by
  simp only [truncBits, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))

private theorem toNat_or_shl32_lo {a b : BitVec 64} :
    (a ||| b <<< 32).toNat % 2 ^ 32 = a.toNat % 2 ^ 32 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_mod_two_pow, BitVec.testBit_toNat, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft]
  by_cases hi : i < 32 <;> simp [hi]

private theorem toNat_or_shl32_hi {a b : BitVec 64} (ha : a.toNat < 2 ^ 32) :
    (a ||| b <<< 32).toNat / 2 ^ 32 % 2 ^ 32 = b.toNat % 2 ^ 32 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, BitVec.testBit_toNat,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases hi : i < 32
  · have : a.getLsbD (i + 32) = false := by
      rw [← BitVec.testBit_toNat]
      exact Nat.testBit_lt_two_pow
        (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hi, this]; omega
  · simp [hi]

/-- A pair of two clean values splits back into them. -/
theorem split_join_clean {a b : Value} (ha : Clean a) (hb : Clean b) :
    splitValue 64 (joinValue a b) = (a, b) := by
  obtain ⟨ha4, has, hab⟩ := ha
  obtain ⟨hb4, hbs, hbb⟩ := hb
  cases a with
  | slice w o n => exact absurd rfl (has w o n)
  | bits w x =>
    cases b with
    | bits w' y =>
      simp only [Value.bytes] at ha4 hb4
      have hx := hab w x rfl
      have hy := hbb w' y rfl
      unfold joinValue
      by_cases hw : w = w' ∧ 2 * w ≤ 64
      · obtain ⟨rfl, hw2⟩ := hw
        have h32 : w = 32 := by omega
        subst h32
        simp only [and_self, Nat.reduceMul, Nat.reduceLeDiff, ↓reduceIte, splitValue,
          Nat.reduceDiv, Prod.mk.injEq, Value.bits.injEq, true_and]
        constructor
        · apply BitVec.eq_of_toNat_eq
          rw [truncBits32_toNat, toNat_or_shl32_lo, Nat.mod_eq_of_lt hx]
        · apply BitVec.eq_of_toNat_eq
          rw [truncBits32_toNat, BitVec.toNat_ofNat,
            Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), toNat_or_shl32_hi hx,
            Nat.mod_eq_of_lt hy]
      · simp only [hw, ↓reduceIte, splitValue]
    | _ => rfl
  | _ =>
    cases b with
    | slice w o n =>
      simp only [joinValue]
      all_goals rfl
    | _ => rfl

theorem fmaE_reads {fz : Bool} {va vb vc : Value} {x y z w : EReal}
    (hx : readEReal .f32 va = some (.ok x)) (hy : readEReal .f32 vb = some (.ok y))
    (hz : readEReal .f32 vc = some (.ok z)) (hw : (mulEReal x y).bind (addEReal · z) = some w) :
    floatE (fmaI .rn fz) [va, vb, vc] = .ok (erealValue .f32 w) := by
  simp only [floatE, idealVal, hx, hy, hz, bindRead, hw, Option.map_some,
    pure, Except.pure, V5.Step.idealOr, Option.getD]

/-- The built-in register operations of a warpgroup zero window. -/
inductive RegisterOp where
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
  /-- `ex2.approx{.ftz}.f32 d, a`. -/
  | ex2 (fz : Bool) (d a : Nat)
  /-- `sub{.ftz}.f32 d, a, b`. -/
  | sub (fz : Bool) (d a b : Nat)
  /-- `add{.ftz}.f32 d, a, b`. -/
  | add (fz : Bool) (d a b : Nat)
  /-- `selp.f32 d, a, b, p`. -/
  | selp (d : Nat) (a b : Opnd) (p : Nat)
  /-- `setp.c{.ftz}.f32 p, a, 0f…` with the bits `k`. -/
  | setp (c : FCmp) (fz : Bool) (p a k : Nat)

/-- The truth of a comparison outcome (`false` where it faults). -/
@[expose]
def okPred : Exec Bool → Bool
  | .ok b => b
  | .error _ => false

/-- The floating form a comparison against the `0f` constant `k` has. -/
@[expose]
def setpForm (k : Nat) : FloatForm :=
  if isInfConst (.f32imm k) then .setpInf .f32 else .setp .f32

namespace RegisterOp

/-- The instruction. -/
@[expose]
def op : RegisterOp → Op
  | movImm d b => .move ⟨.scalar, .int .b 32, [some d], [.f32imm b]⟩
  | mov d a => .move ⟨.scalar, .int .b 32, [some d], [.reg a]⟩
  | pack d a b => .move ⟨.pack, .int .b 64, [some d], [.reg a, .reg b]⟩
  | unpack lo hi a => .move ⟨.unpack, .int .b 64, [some lo, some hi], [.reg a]⟩
  | fma2 d a b c => .float { fma2I with dsts := [some d], srcs := [.reg a, .reg b, .reg c] }
  | ex2 fz d a => .float { ex2I fz with dsts := [some d], srcs := [.reg a] }
  | sub fz d a b => .float { subI fz with dsts := [some d], srcs := [.reg a, .reg b] }
  | add fz d a b => .float { addI fz with dsts := [some d], srcs := [.reg a, .reg b] }
  | selp d a b p => .int ⟨.selp, .float .f32, false, [some d], [a, b, .reg p]⟩
  | setp c fz p a k => .float { setpI c fz with dsts := [some p], srcs := [.reg a, .f32imm k] }

/-- The registers the item reads. -/
@[expose]
def reads : RegisterOp → List Nat
  | movImm .. => []
  | mov _ a => [a]
  | pack _ a b => [a, b]
  | unpack _ _ a => [a]
  | fma2 _ a b c => [a, b, c]
  | ex2 _ _ a => [a]
  | sub _ _ a b => [a, b]
  | add _ _ a b => [a, b]
  | selp _ a b p => p :: (V5.Cert.opndRegs a ++ V5.Cert.opndRegs b)
  | setp _ _ _ a _ => [a]

/-- The registers the item writes. -/
@[expose]
def writes : RegisterOp → List Nat
  | movImm d _ => [d]
  | mov d _ => [d]
  | pack d .. => [d]
  | unpack lo hi _ => [lo, hi]
  | fma2 d .. => [d]
  | ex2 _ d _ => [d]
  | sub _ d .. => [d]
  | add _ d .. => [d]
  | selp d .. => [d]
  | setp _ _ p .. => [p]

/-- The values the item writes, in the order it writes them. -/
@[expose]
def vals (V : Nat → Value) : RegisterOp → List (Nat × Value)
  | movImm d b => [(d, .bits 32 (BitVec.ofNat 64 b))]
  | mov d a => [(d, V a)]
  | pack d a b => [(d, joinValue (V a) (V b))]
  | unpack lo hi a => [(lo, (splitValue 64 (V a)).1), (hi, (splitValue 64 (V a)).2)]
  | fma2 d a b c => [(d, okVal (.bits 64 0) (fma2E (V a) (V b) (V c)))]
  | ex2 fz d a => [(d, okVal (.bits 32 0) (ex2E fz (V a)))]
  | sub fz d a b => [(d, okVal (.bits 32 0) (subE fz (V a) (V b)))]
  | add fz d a b => [(d, okVal (.bits 32 0) (floatE (addI fz) [V a, V b]))]
  | selp d a b p => [(d, if predOf (V p) then opndVal V a else opndVal V b)]
  | setp c fz p a k => [(p, .pred (okPred (setpE c fz (V a) (.bits 32 (BitVec.ofNat 64 k)))))]

/-- The requirement, decided. -/
@[expose]
def req (V : Nat → Value) : RegisterOp → Bool
  | selp _ a b p => isPred (V p) && (isRegOrF32 a && isRegOrF32 b)
  | setp c .. => (fcmpBase c).isSome
  | _ => true

/-- The condition under which the instruction accepts its operands. -/
@[expose]
def cond (V : Nat → Value) : RegisterOp → Prop
  | movImm .. => True
  | mov _ a => (V a).bytes = 4
  | pack _ a b => (V a).bytes = 4 ∧ (V b).bytes = 4
  | unpack _ _ a => (V a).bytes = 8 ∧ (splitValue 64 (V a)).1.bytes = 4 ∧
      (splitValue 64 (V a)).2.bytes = 4
  | fma2 _ a b c => ∃ v, fma2E (V a) (V b) (V c) = .ok v
  | ex2 fz _ a => ∃ v, ex2E fz (V a) = .ok v
  | sub fz _ a b => ∃ v, subE fz (V a) (V b) = .ok v
  | add fz _ a b => ∃ v, floatE (addI fz) [V a, V b] = .ok v
  | selp _ a b p => (if predOf (V p) then opndVal V a else opndVal V b).bytes = 4
  | setp c fz _ a k => ∃ r, setpE c fz (V a) (.bits 32 (BitVec.ofNat 64 k)) = .ok r

/-- What the assumptions do with the item's instruction at a state: the ideal (or approximate)
reading of its floating form, with the declines left to the Core rule, or no local rule for a
move or a selection. -/
@[expose]
def Rule (A : List Assumption) (L : Launch) (g : Nat) (t : TState) : RegisterOp → Prop
  | fma2 .. => IdealAt A .fmaRnF32x2 L g t ∧ V5.Step.DeclineAt A .fmaRnF32x2 L g t
  | ex2 .. => V5.Step.ApproxAt A (.ex2 .f32) L g t ∧ V5.Step.ApproxDeclineAt A (.ex2 .f32) L g t
  | sub .. => IdealAt A (.subRn .f32) L g t ∧ V5.Step.DeclineAt A (.subRn .f32) L g t
  | add .. => IdealAt A (.add .f32) L g t ∧ V5.Step.DeclineAt A (.add .f32) L g t
  | setp _ _ _ _ k => IdealAt A (setpForm k) L g t ∧ V5.Step.DeclineAt A (setpForm k) L g t
  | movImm d b => ∀ a ∈ A, a.localRule L g t (movImm d b).op = none
  | mov d a => ∀ a' ∈ A, a'.localRule L g t (mov d a).op = none
  | pack d a b => ∀ a' ∈ A, a'.localRule L g t (pack d a b).op = none
  | unpack lo hi a => ∀ a' ∈ A, a'.localRule L g t (unpack lo hi a).op = none
  | selp d a b p => ∀ a' ∈ A, a'.localRule L g t (selp d a b p).op = none

@[expose]
def post (V : Nat → Value) (it : RegisterOp) (t : TState) : TState :=
  PTX.next ((it.vals V).foldl (fun t p => setReg t p.1 p.2) t)

/-- The instruction `op` is at `pc` (`i` the code at `pc`). -/
@[expose]
def instrB : Option Instr → Op → Bool
  | some ⟨none, .float f⟩, .float f' => decide (f = f')
  | some ⟨none, .move m⟩, .move m' => decide (m = m')
  | some ⟨none, .int i⟩, .int i' => decide (i = i')
  | some ⟨none, .cvt c⟩, .cvt c' => decide (c = c')
  | _, _ => false

theorem vals_keys (V : Nat → Value) (it : RegisterOp) : (it.vals V).map Prod.fst = it.writes := by
  cases it <;> rfl

end RegisterOp

section
variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

theorem windowFcmpCases {c : FCmp} {cmp : Cmp} (h : fcmpBase c = some cmp) :
    c = .ord cmp ∨ c = .unord cmp := by
  cases c <;> simp_all [fcmpBase]

/-- A step of an outcome `E` writing one register. -/
theorem registerPost (V : Nat → Value) (it : RegisterOp) {d : Nat} {E : Exec Value} {dflt : Value}
    {t : TState} (hv : it.vals V = [(d, okVal dflt E)]) :
    (∃ v, E = .ok v) → E.map (fun v => PTX.next (setReg t d v)) = .ok (it.post V t) := by
  rintro ⟨v, hE⟩
  simp [RegisterOp.post, hv, hE, okVal, Except.map]

theorem windowFault {E : Exec Value} {F : Value → TState} (h : ¬ ∃ v, E = .ok v) :
    ∃ f, E.map F = .error f := by
  rcases hE : E with f | v
  · exact ⟨f, rfl⟩
  · exact absurd ⟨v, hE⟩ h

/-- **One item**: under its condition the instruction steps to `post`; otherwise it fails. -/
theorem RegisterOp.exec (it : RegisterOp) {V : Nat → Value} {t : TState}
    (hS : V5.Core.SegFreePc A t.pc) (hR : it.Rule A L g t)
    (hr : ∀ r ∈ it.reads, t.regs r = some (V r)) (hq : it.req V = true) :
    (it.cond V → execLocalA A L g t it.op = .ok (it.post V t)) ∧
      (¬ it.cond V → ∃ f, execLocalA A L g t it.op = .error f) := by
  have hfree : V5.Core.SegFreeAt A L g t := fun a ha => hS a ha L g t rfl
  cases it with
  | movImm d b =>
    refine ⟨fun _ => ?_, fun h => absurd trivial h⟩
    simp only [RegisterOp.Rule, RegisterOp.op] at hR
    simp [RegisterOp.op, RegisterOp.post, RegisterOp.vals,
      V5.Core.execLocalA_of_noSeg_noRule hfree hR,
      execLocal_move (m := ⟨.scalar, .int .b 32, [some d], [.f32imm b]⟩) rfl, execMove,
      DType.width, readValue, readBits, Value.bytes, bind, Except.bind, pure, Except.pure]
  | mov d a =>
    have ha := hr a (by simp [RegisterOp.reads])
    simp only [RegisterOp.Rule, RegisterOp.op] at hR
    have he : execLocalA A L g t (RegisterOp.mov d a).op =
        (if (V a).bytes = 4 then .ok (PTX.next (setReg t d (V a))) else .error .typeMismatch) := by
      simp only [V5.Core.execLocalA_of_noSeg_noRule hfree hR, RegisterOp.op, execLocal, Op.rule,
        MoveInstr.rule, execMove, readValue, readReg]
      by_cases h : (V a).bytes = 4 <;>
        simp [h, ha, DType.width, bind, Except.bind, pure, Except.pure, throw, throwThe,
          MonadExceptOf.throw]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [RegisterOp.cond] at h
      rw [he]
      simp [h, RegisterOp.post, RegisterOp.vals]
    · simp only [RegisterOp.cond] at h
      rw [he]
      simp only [h, ↓reduceIte]
      exact ⟨_, rfl⟩
  | pack d a b =>
    have ha := hr a (by simp [RegisterOp.reads])
    have hb := hr b (by simp [RegisterOp.reads])
    simp only [RegisterOp.Rule, RegisterOp.op] at hR
    have he : execLocalA A L g t (RegisterOp.pack d a b).op =
        (if (V a).bytes = 4 ∧ (V b).bytes = 4 then
          .ok (PTX.next (setReg t d (joinValue (V a) (V b)))) else .error .typeMismatch) := by
      simp only [V5.Core.execLocalA_of_noSeg_noRule hfree hR, RegisterOp.op, execLocal, Op.rule,
        MoveInstr.rule, execMove, readValue, readReg]
      by_cases h : (V a).bytes = 4 ∧ (V b).bytes = 4 <;>
        simp [h, ha, hb, DType.width, bind, Except.bind, pure, Except.pure, throw, throwThe,
          MonadExceptOf.throw]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [RegisterOp.cond] at h
      rw [he]
      simp [h, RegisterOp.post, RegisterOp.vals]
    · simp only [RegisterOp.cond] at h
      rw [he]
      simp only [h, ↓reduceIte]
      exact ⟨_, rfl⟩
  | unpack lo hi a =>
    have ha := hr a (by simp [RegisterOp.reads])
    have he : execLocalA A L g t (RegisterOp.unpack lo hi a).op =
        (if (V a).bytes = 8 then
          (if (splitValue 64 (V a)).1.bytes = 4 ∧ (splitValue 64 (V a)).2.bytes = 4 then
            .ok (PTX.next (setReg (setReg t lo (splitValue 64 (V a)).1) hi
              (splitValue 64 (V a)).2))
          else .error .typeMismatch)
        else .error .typeMismatch) := by
      simp only [RegisterOp.Rule, RegisterOp.op] at hR
      simp only [RegisterOp.op, V5.Core.execLocalA_of_noSeg_noRule hfree hR,
        execLocal_move (m := ⟨.unpack, .int .b 64, [some lo, some hi], [.reg a]⟩) rfl, execMove,
        DType.width, readValue, readReg, ha]
      by_cases h8 : (V a).bytes = 8 <;>
        by_cases h4 : (splitValue 64 (V a)).1.bytes = 4 ∧ (splitValue 64 (V a)).2.bytes = 4 <;>
        simp [h8, h4, bind, Except.bind, pure, Except.pure, throw, throwThe,
          MonadExceptOf.throw]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨h8, h4⟩ := h
      rw [he]
      simp [h8, h4, RegisterOp.post, RegisterOp.vals]
    · simp only [RegisterOp.cond] at h
      rw [he]
      by_cases h8 : (V a).bytes = 8
      · simp only [h8, ↓reduceIte, ite_eq_right (fun h4 => h ⟨h8, h4⟩)]
        exact ⟨_, rfl⟩
      · simp only [h8, ↓reduceIte]
        exact ⟨_, rfl⟩
  | fma2 d a b c =>
    have he := exec_fma2E (d := d) hR.1 hR.2 (hr a (by simp [RegisterOp.reads]))
      (hr b (by simp [RegisterOp.reads])) (hr c (by simp [RegisterOp.reads]))
    rw [fma2Op_eq] at he
    exact ⟨fun h => he.trans (registerPost V _ rfl h), fun h => he ▸ windowFault h⟩
  | ex2 fz d a =>
    have he := exec_ex2E (fz := fz) (d := d) hR.1 hR.2
      (OpndIs.reg (hr a (by simp [RegisterOp.reads])))
    exact ⟨fun h => he.trans (registerPost V _ rfl h), fun h => he ▸ windowFault h⟩
  | sub fz d a b =>
    have he := exec_subE (fz := fz) (d := d) hR.1 hR.2
      (OpndIs.reg (hr a (by simp [RegisterOp.reads])))
      (OpndIs.reg (hr b (by simp [RegisterOp.reads])))
    exact ⟨fun h => he.trans (registerPost V _ rfl h), fun h => he ▸ windowFault h⟩
  | add fz d a b =>
    have he := exec_addE_at (fz := fz) (d := d) hR.1 hR.2
      (OpndIs.reg (hr a (by simp [RegisterOp.reads])))
      (OpndIs.reg (hr b (by simp [RegisterOp.reads])))
    exact ⟨fun h => he.trans (registerPost V _ rfl h), fun h => he ▸ windowFault h⟩
  | selp d a b p =>
    simp only [RegisterOp.req, Bool.and_eq_true] at hq
    obtain ⟨hp, hka, hkb⟩ := hq
    have hpr := hr p (by simp [RegisterOp.reads])
    generalize hv : V p = vp at hpr hp
    cases vp <;> simp only [isPred, Bool.false_eq_true] at hp
    rename_i pick
    have hk : isRegOrF32 (if pick then a else b) = true := by cases pick <;> assumption
    have hsel : readValue L g t 32 (if pick then a else b) =
        .ok (opndVal V (if pick then a else b)) := by
      refine readValue_sel hk fun r hr' => hr r ?_
      cases pick <;> simp only [Bool.false_eq_true, ↓reduceIte] at hr' <;>
        simp [RegisterOp.reads, V5.Cert.opndRegs, hr']
    have he : execLocalA A L g t (RegisterOp.selp d a b p).op =
        (if (opndVal V (if pick then a else b)).bytes = 4 then
          .ok (PTX.next (setReg t d (opndVal V (if pick then a else b))))
        else .error .typeMismatch) := by
      simp only [RegisterOp.Rule, RegisterOp.op] at hR
      simp only [RegisterOp.op, V5.Core.execLocalA_of_noSeg_noRule hfree hR,
        execLocal_selp (i := ⟨.selp, .float .f32, false, [some d], [a, b, .reg p]⟩) rfl, execMove,
        DType.width, readReg, hpr]
      simp only [bind, Except.bind, pure, Except.pure]
      rw [hsel]
      by_cases h4 : (opndVal V (if pick then a else b)).bytes = 4 <;>
        simp [h4, throw, throwThe, MonadExceptOf.throw]
    have hsel' : opndVal V (if pick then a else b) =
        if pick then opndVal V a else opndVal V b := by cases pick <;> rfl
    rw [hsel'] at he
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [RegisterOp.cond, hv, predOf] at h
      rw [he]
      simp [h, RegisterOp.post, RegisterOp.vals, hv, predOf]
    · simp only [RegisterOp.cond, hv, predOf] at h
      rw [he]
      simp only [h, ↓reduceIte]
      exact ⟨_, rfl⟩
  | setp c fz p a k =>
    simp only [RegisterOp.req, Option.isSome_iff_exists] at hq
    obtain ⟨cmp, hcmp⟩ := hq
    have hc := windowFcmpCases hcmp
    have ha := OpndIs.reg (L := L) (g := g) (hr a (by simp [RegisterOp.reads]))
    have hk : OpndIs L g t (.f32imm k) (.bits 32 (BitVec.ofNat 64 k)) := OpndIs.imm
    have he : execLocalA A L g t (RegisterOp.setp c fz p a k).op =
        (setpE c fz (V a) (.bits 32 (BitVec.ofNat 64 k))).map
          fun r => PTX.next (setReg t p (.pred r)) := by
      simp only [RegisterOp.Rule, setpForm] at hR
      simp only [RegisterOp.op]
      by_cases hinf : isInfConst (.f32imm k) = true
      · simp only [hinf, ↓reduceIte] at hR
        exact exec_setpInfE hR.1 hR.2 hc (by simp [hinf]) ha hk
      · simp only [hinf, Bool.false_eq_true, ↓reduceIte] at hR
        exact exec_setpE hR.1 hR.2 hc rfl (by simpa using hinf) ha hk
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨r, hE⟩ := h
      rw [he, hE]
      simp [RegisterOp.post, RegisterOp.vals, hE, okPred, Except.map]
    · rw [he]
      rcases hE : setpE c fz (V a) (.bits 32 (BitVec.ofNat 64 k)) with f | r
      · exact ⟨f, rfl⟩
      · exact absurd ⟨r, hE⟩ h

/-- A register window uses one of the built-in operations or a kernel rule for one result. -/
inductive WindowStep where
  | base (it : RegisterOp)
  | fn (op : Op) (d : Nat) (srcs : List Nat) (f : List Value → Exec Value)

namespace WindowStep

@[expose]
def op : WindowStep → Op
  | base it => it.op
  | fn op .. => op

@[expose]
def reads : WindowStep → List Nat
  | base it => it.reads
  | fn _ _ srcs _ => srcs

@[expose]
def writes : WindowStep → List Nat
  | base it => it.writes
  | fn _ d .. => [d]

@[expose]
def vals (V : Nat → Value) : WindowStep → List (Nat × Value)
  | base it => it.vals V
  | fn _ d srcs f => [(d, okVal (.bits 32 0) (f (srcs.map V)))]

@[expose]
def req (V : Nat → Value) : WindowStep → Bool
  | base it => it.req V
  | fn .. => true

@[expose]
def cond (V : Nat → Value) : WindowStep → Prop
  | base it => it.cond V
  | fn _ _ srcs f => ∃ v, f (srcs.map V) = .ok v

/-- What the assumptions do with the item's instruction at a state: `RegisterOp.Rule`, or for `fn`
the outcome function on any values of its sources. -/
@[expose]
def Rule (A : List Assumption) (L : Launch) (g : Nat) (t : TState) : WindowStep → Prop
  | base it => it.Rule A L g t
  | fn op d srcs f => ∀ W : Nat → Value, (∀ r ∈ srcs, t.regs r = some (W r)) →
      execLocalA A L g t op = (f (srcs.map W)).map fun v => PTX.next (setReg t d v)

@[expose]
def upd (V : Nat → Value) (it : WindowStep) : Nat → Value :=
  (it.vals V).foldl (fun (V : Nat → Value) (p : Nat × Value) => Function.update V p.1 p.2) V

@[expose]
def post (V : Nat → Value) (it : WindowStep) (t : TState) : TState :=
  PTX.next ((it.vals V).foldl (fun t p => setReg t p.1 p.2) t)

@[expose]
def codeB (K : Kernel) (pc : Nat) (it : WindowStep) : Bool := RegisterOp.instrB K.code[pc]? it.op

@[expose]
def localB (it : WindowStep) : Bool := it.op.isLocal

theorem vals_keys (V : Nat → Value) (it : WindowStep) : (it.vals V).map Prod.fst = it.writes := by
  cases it with
  | base it => exact RegisterOp.vals_keys V it
  | fn => rfl

/-- **One item**: under its condition the instruction steps to `post`; otherwise it fails. -/
theorem exec (it : WindowStep) {V : Nat → Value} {t : TState}
    (hS : V5.Core.SegFreePc A t.pc) (hR : it.Rule A L g t)
    (hr : ∀ r ∈ it.reads, t.regs r = some (V r)) (hq : it.req V = true) :
    (it.cond V → execLocalA A L g t it.op = .ok (it.post V t)) ∧
      (¬ it.cond V → ∃ f, execLocalA A L g t it.op = .error f) := by
  cases it with
  | base it => exact it.exec hS hR hr hq
  | fn op d srcs f =>
    have he := hR V hr
    refine ⟨fun ⟨v, hE⟩ => he.trans ?_, fun h => he ▸ windowFault h⟩
    simp [WindowStep.post, WindowStep.vals, hE, okVal, Except.map]

theorem codeB_of {pc : Nat} {i : Instr} {it : WindowStep} (h : K.code[pc]? = some i)
    (hb : RegisterOp.instrB (some i) it.op = true) : it.codeB K pc = true := by
  simp only [WindowStep.codeB, h, hb]

end WindowStep

/-- The condition of a run of `WindowStep`s. -/
@[expose]
def windowCond (V : Nat → Value) : List WindowStep → Prop
  | [] => True
  | it :: its => it.cond V ∧ windowCond (it.upd V) its

@[expose]
def windowReq (V : Nat → Value) : List WindowStep → Bool
  | [] => true
  | it :: its => it.req V && windowReq (it.upd V) its

/-- The values after a run of `WindowStep`s. -/
@[expose]
def windowValues (V : Nat → Value) : List WindowStep → Nat → Value
  | [] => V
  | it :: its => windowValues (it.upd V) its

@[expose]
def windowReads (dom : List Nat) : List WindowStep → Bool
  | [] => true
  | it :: its => it.reads.all (· ∈ dom) && windowReads (it.writes ++ dom) its

@[expose]
def windowLocal : List WindowStep → Bool
  | [] => true
  | it :: its => it.localB && windowLocal its

@[expose]
def windowWrites (items : List WindowStep) : List Nat := items.flatMap WindowStep.writes

@[expose]
def WindowRules (A : List Assumption) (L : Launch) (g : Nat) : Nat → List WindowStep → Prop
  | _, [] => True
  | pc, it :: its => (V5.Core.SegFreePc A pc ∧ ∀ s : TState, s.pc = pc → it.Rule A L g s) ∧
      WindowRules A L g (pc + 1) its

end

theorem upd_one (V : Nat → Value) (it : WindowStep) {d : Nat} {v : Value}
    (h : it.vals V = [(d, v)]) :
    it.upd V = Function.update V d v := by
  simp only [WindowStep.upd, h, List.foldl_cons, List.foldl_nil]

theorem okVal_ok {dflt v : Value} {E : Exec Value} (h : E = .ok v) : okVal dflt E = v := by
  rw [h]; rfl

end

/-! ### Operands read from register values -/

/-- A register, integer-immediate or `0f` operand. -/
@[expose]
def plainB : Opnd → Bool
  | .reg _ | .imm _ | .f32imm _ => true
  | _ => false

/-- The register of an operand, if any. -/
@[expose]
def regOf : Opnd → List Nat
  | .reg r => [r]
  | _ => []

/-- The source registers of a list of operands. -/
@[expose]
def regsOf (os : List Opnd) : List Nat := os.flatMap regOf

/-- The value of register `r` in the values `vs` of the registers `srcs`. -/
@[expose]
def lk (srcs : List Nat) (vs : List Value) (r : Nat) : Value :=
  ((srcs.zip vs).lookup r).getD (.bits 32 0)

theorem lk_map {W : Nat → Value} : ∀ {srcs : List Nat} {r : Nat}, r ∈ srcs →
    lk srcs (srcs.map W) r = W r
  | [], _, h => by simp at h
  | q :: srcs, r, h => by
    by_cases e : r = q
    · subst e
      simp [lk]
    · have hb : (r == q) = false := by simpa using e
      have h' : r ∈ srcs := by simpa [e] using h
      have := lk_map (W := W) h'
      simp only [lk, List.map_cons, List.zip_cons_cons, List.lookup, hb] at this ⊢
      exact this

/-- `readBits` of a register holding `W r`, or of a literal. -/
@[expose]
def oBits (W : Nat → Value) (w : Nat) : Opnd → Exec (BitVec 64)
  | .reg r => match W r with
    | .bits _ x => pure (truncBits w x)
    | .ptr .. | .policy => throw .noRule
    | v => match v.bitPattern with
      | some n => pure (truncBits w (BitVec.ofNat 64 n))
      | none => throw .typeMismatch
  | .imm v => pure (truncBits w (BitVec.ofInt 64 v))
  | .f32imm b => if w = 32 then pure (BitVec.ofNat 64 b) else throw .typeMismatch
  | _ => throw .noRule

/-- `readValue` of a register holding `W r`, or of a literal. -/
@[expose]
def oVal (W : Nat → Value) (w : Nat) : Opnd → Exec Value
  | .reg r => pure (W r)
  | o => return .bits w (← oBits W w o)

/-- `readPred` of a register holding `W r`. -/
@[expose]
def oPred (W : Nat → Value) : Opnd → Exec Bool
  | .reg r => match W r with
    | .pred b => pure b
    | _ => throw .typeMismatch
  | .imm v => pure (v ≠ 0)
  | _ => throw .typeMismatch

/-- `readCvtFloat` of a register holding `W r`. -/
@[expose]
def oCvt (W : Nat → Value) (wide : Bool) (fmt : FloatFmt) : Opnd → Exec FVal
  | .reg r =>
    if wide ∧ fmt.bytes < (W r).bytes then do classify fmt (← lowValue fmt.bytes (W r))
    else classify fmt (W r)
  | _ => throw .typeMismatch

section
variable {L : Launch} {g : Nat} {t : TState} {W : Nat → Value} {o : Opnd}

theorem readBits_oBits {w : Nat} (hp : plainB o = true)
    (hW : ∀ r, o = .reg r → t.regs r = some (W r)) : readBits L g t w o = oBits W w o := by
  cases o <;> simp [plainB] at hp
  · rename_i r
    simp only [readBits, readReg, hW r rfl, oBits, bind, Except.bind, pure, Except.pure]
    cases W r <;> rfl
  · rfl
  · rfl

theorem readValue_oVal {w : Nat} (hp : plainB o = true)
    (hW : ∀ r, o = .reg r → t.regs r = some (W r)) : readValue L g t w o = oVal W w o := by
  cases o <;> simp [plainB] at hp
  · rename_i r
    simp [readValue, readReg, hW r rfl, oVal, pure, Except.pure]
  · rfl
  · rfl

theorem readPred_oPred (hp : plainB o = true)
    (hW : ∀ r, o = .reg r → t.regs r = some (W r)) : readPred L g t o = oPred W o := by
  cases o <;> simp [plainB] at hp
  · rename_i r
    simp only [readPred, readReg, hW r rfl, oPred, bind, Except.bind, pure, Except.pure]
    cases W r <;> rfl
  · rfl
  · rfl

theorem readCvtFloat_oCvt {wide : Bool} {fmt : FloatFmt} {r : Nat}
    (hW : t.regs r = some (W r)) : readCvtFloat wide t fmt (.reg r) = oCvt W wide fmt (.reg r) := by
  simp only [readCvtFloat, readReg, hW, oCvt, bind, Except.bind, pure, Except.pure]

end

/-! ### Core's values of the forms -/

/-- `add` of a scalar integer type, with Core's symbolic-pointer arms. -/
@[expose]
def addW (W : Nat → Value) (w : Nat) (a b : Opnd) : Exec Value := do
  let va ← oVal W w a
  let vb ← oVal W w b
  match va, vb with
  | .ptr _ _ (.shared ..) _, .bits _ _ | .ptr _ _ (.local _) _, .bits _ _
  | .ptr _ _ .const _, .bits _ _ =>
    let delta ← oBits W w b
    offsetPointer w va (toSigned w delta)
  | .bits _ _, .ptr _ _ (.shared ..) _ | .bits _ _, .ptr _ _ (.local _) _
  | .bits _ _, .ptr _ _ .const _ =>
    let delta ← oBits W w a
    offsetPointer w vb (toSigned w delta)
  | _, _ =>
    let x ← oBits W w a; let y ← oBits W w b
    pure (.bits w (truncBits w (x + y)))

/-- `sub` of a scalar integer type, with Core's symbolic-pointer arm. -/
@[expose]
def subW (W : Nat → Value) (w : Nat) (a b : Opnd) : Exec Value := do
  let va ← oVal W w a
  match va with
  | .ptr _ _ (.shared ..) _ | .ptr _ _ (.local _) _ | .ptr _ _ .const _ =>
    let delta ← oBits W w b
    offsetPointer w va (-(toSigned w delta))
  | _ =>
    let x ← oBits W w a; let y ← oBits W w b
    pure (.bits w (truncBits w (x - y)))

/-- A logic operation of bits, or of predicates at width 1. -/
@[expose]
def logicW (W : Nat → Value) (w : Nat) (fb : BitVec 64 → BitVec 64 → BitVec 64)
    (fp : Bool → Bool → Bool) (a b : Opnd) : Exec Value :=
  if w = 1 then do
    let x ← oPred W a; let y ← oPred W b
    pure (.pred (fp x y))
  else do
    let x ← oBits W w a; let y ← oBits W w b
    pure (.bits w (fb x y))

/-- `cvt` from an integer to an integer, or from a float to a float. -/
@[expose]
def cvtW (W : Nat → Value) (c : CvtInstr) : Exec Value :=
  match c.dst, c.src, c.srcs with
  | .int dk dw, .int sk sw, [a] => do
    let v ← oVal W sw a
    match v with
    | .ptr w generic sp off =>
      let narrows : Bool := match sp with
        | .shared .. => true
        | _ => false
      if sk = .u ∧ dk = .u ∧ c.sat = false ∧ c.ext = .same ∧ w = sw ∧
          (dw = sw ∨ (generic = false ∧ (dw = 32 ∨ dw = 64) ∧ (sw ≤ dw ∨ narrows))) then
        pure (.ptr dw generic sp off)
      else throw .noRule
    | _ => do
      let x ← oBits W sw a
      match c.sat, sk, c.ext with
      | false, .u, .same => pure (.bits dw (truncBits dw x))
      | sat, sk, ext => pure (ext.extendBits dw (cvtIntBits sat dk dw sk sw x))
  | .float df, .float sf, [a] => do
    let some dfmt := df.fmt? | throw .noRule
    let some sfmt := sf.fmt? | throw .noRule
    let x ← oCvt W (sf != .bf16) sfmt a
    let x := if c.ftz ∧ sfmt = .f32 then sfmt.layout.flush x else x
    let ftz := c.ftz && dfmt == .f32
    let y ← match c.rnd with
      | none => widenElem c df dfmt.layout ftz x
      | some r => match r.mode? with
        | some m => cvtNum c df dfmt.layout m ftz 1 x
        | none => roundIntElem c r dfmt.layout ftz x
    pure (cvtFloatDst c.ext (y.toValue dfmt))
  | _, _, _ => throw .noRule

/-- **Core's value of an instruction of the forms above**, from the register values `W`. -/
@[expose]
def coreW (W : Nat → Value) : Op → Exec Value
  | .int ⟨.setp cmp none, ty, _, [some _], [a, b]⟩ => do
    let x ← oBits W ty.width a; let y ← oBits W ty.width b
    pure (.pred (compare cmp (ty.kind?.getD .b) ty.width x y))
  | .int ⟨.add, .int k w, false, [some _], [a, b]⟩ => addW W (DType.int k w).width a b
  | .int ⟨.sub, .int k w, false, [some _], [a, b]⟩ => subW W (DType.int k w).width a b
  | .int ⟨.mul .lo, ty, _, [some _], [a, b]⟩ => do
    let x ← oBits W ty.width a; let y ← oBits W ty.width b
    pure (.bits ty.width (truncBits ty.width (x * y)))
  | .int ⟨.prmt mode, _, _, [some _], [a, b, c]⟩ => do
    let x ← oBits W 32 a; let y ← oBits W 32 b; let z ← oBits W 32 c
    pure (.bits 32 (BitVec.ofNat 64 (prmtBits mode x.toNat y.toNat z.toNat)))
  | .int ⟨.selp, ty, _, [some _], [a, b, .reg p]⟩ => do
    let .pred pick := W p | throw .typeMismatch
    let v ← oVal W ty.width (if pick then a else b)
    unless v.bytes = ty.width / 8 do throw .typeMismatch
    pure v
  | .int ⟨.shl, ty, _, [some _], [a, b]⟩ => do
    let x ← oBits W ty.width a; let s ← oBits W 32 b
    pure (.bits ty.width (if s.toNat ≥ ty.width then 0 else truncBits ty.width (x <<< s.toNat)))
  | .int ⟨.shr, ty, _, [some _], [a, b]⟩ => do
    let x ← oBits W ty.width a; let s ← oBits W 32 b
    if ty.kind? == some .s then
      pure (.bits ty.width (truncBits ty.width
        (BitVec.ofInt 64 (toSigned ty.width x / 2 ^ min s.toNat ty.width))))
    else pure (.bits ty.width (if s.toNat ≥ ty.width then 0 else x >>> s.toNat))
  | .int ⟨.and, ty, _, [some _], [a, b]⟩ => logicW W ty.width (· &&& ·) (· && ·) a b
  | .int ⟨.or, ty, _, [some _], [a, b]⟩ => logicW W ty.width (· ||| ·) (· || ·) a b
  | .move ⟨.scalar, ty, [some _], [a]⟩ =>
    if ty = .pred then do pure (.pred (← oPred W a))
    else do
      let v ← oVal W ty.width a
      unless v.bytes = ty.width / 8 do throw .typeMismatch
      pure v
  | .move ⟨.pack, ty, [some _], [a, b]⟩ => do
    let x ← oVal W (ty.width / 2) a; let y ← oVal W (ty.width / 2) b
    unless x.bytes = ty.width / 16 ∧ y.bytes = ty.width / 16 do throw .typeMismatch
    pure (joinValue x y)
  | .cvt c => cvtW W c
  | _ => throw .noRule

/-- The outcome function of a `fn` item of Core's forms with source registers `srcs`. -/
@[expose]
def coreF (op : Op) (srcs : List Nat) (vs : List Value) : Exec Value := coreW (lk srcs vs) op

/-- No assumption has a local rule for `op` at `pc`. -/
@[expose]
def NoLocalRule (A : List Assumption) (L : Launch) (g pc : Nat) (op : Op) : Prop :=
  ∀ s : TState, s.pc = pc → ∀ a ∈ A, a.localRule L g s op = none

/-! ### The rules -/

/-- The closing tactic of the Core equations: the two sides are the same computation, the left
one ending in the state update. -/
syntax "wg0_core_close" : tactic
macro_rules
  | `(tactic| wg0_core_close) =>
    `(tactic| (simp_all only [bind, Except.bind, Except.map, pure, Except.pure] <;>
      repeat' (split <;> simp_all only [bind, Except.bind, Except.map, pure, Except.pure]) <;>
      (try (split_ifs <;> simp only [throw, throwThe, MonadExceptOf.throw, Except.map]))))

/-- Check an unguarded two-operand item's Core rule and operand forms. -/
abbrev Ok2 (op : Op) (rule : RuleId) (a b : Opnd) : Bool :=
  op.rule == some rule && plainB a && plainB b

section
variable {A : List Assumption} {L : Launch} {g : Nat}

theorem reg_of_mem {os : List Opnd} {o : Opnd} (ho : o ∈ os) {W : Nat → Value} {t : TState}
    (h : ∀ r ∈ regsOf os, t.regs r = some (W r)) :
    ∀ r, o = .reg r → t.regs r = some (W r) := by
  rintro r rfl
  exact h r (List.mem_flatMap.mpr ⟨_, ho, by simp [regOf]⟩)

/-- **A `fn` item of Core's forms reads Core's value**, from Core's equation at every state whose
source registers hold `W`. -/
theorem item_core_of {pc d : Nat} {op : Op} {srcs : List Nat} (hS : V5.Core.SegFreePc A pc)
    (hn : NoLocalRule A L g pc op)
    (hc : ∀ (t : TState) (W : Nat → Value), (∀ r ∈ srcs, t.regs r = some (W r)) →
      execLocal L g t op = (coreW W op).map fun v => PTX.next (setReg t d v)) :
    ∀ s : TState, s.pc = pc → (WindowStep.fn op d srcs (coreF op srcs)).Rule A L g s := by
  intro s hs W hW
  rw [hS.exec hs, execLocalRule_of_none (hn s hs),
    hc s (lk srcs (srcs.map W)) (fun r hr => by rw [lk_map hr]; exact hW r hr)]
  rfl

end

variable {A : List Assumption} {L : Launch} {g : Nat}

/-! ### Floating items with literal operands -/

/-- A floating operand of a generated item: a register or a `0f` constant. -/
@[expose]
def fPlain : Opnd → Bool
  | .reg _ | .f32imm _ => true
  | _ => false

/-- The value of a floating operand: the register's, or the constant's bits. -/
@[expose]
def fOpnd (W : Nat → Value) : Opnd → Value
  | .reg r => W r
  | .f32imm b => .bits 32 (BitVec.ofNat 64 b)
  | _ => .bits 32 0

/-- The floating instruction `f` with destination `d` and operands `os`. -/
@[expose]
def fOp (f : FloatInstr) (d : Nat) (os : List Opnd) : Op :=
  .float { f with dsts := [some d], srcs := os }

/-- The outcome function of a floating item: `E` on the operands' values, a register's taken
from the source values `vs` in the order of `regsOf os`. -/
@[expose]
def fF (E : List Value → Exec Value) (os : List Opnd) (vs : List Value) : Exec Value :=
  E (os.map (fOpnd (lk (regsOf os) vs)))

theorem opndIs_of {t : TState} {W : Nat → Value} {o : Opnd} (hp : fPlain o = true)
    (hW : ∀ r ∈ regOf o, t.regs r = some (W r)) : OpndIs L g t o (fOpnd W o) := by
  cases o <;> simp [fPlain] at hp
  · exact OpndIs.reg (hW _ (by simp [regOf]))
  · exact OpndIs.imm

theorem fF_map {E : List Value → Exec Value} {os : List Opnd} {W : Nat → Value} :
    fF E os ((regsOf os).map W) = E (os.map (fOpnd W)) := by
  unfold fF
  congr 1
  apply List.map_congr_left
  intro o ho
  cases o <;> simp only [fOpnd]
  exact lk_map (List.mem_flatMap.mpr ⟨_, ho, by simp [regOf]⟩)

/-- **A floating item's rule** from its step on operands that hold their values. -/
theorem item_float_rule {t : TState} {E : List Value → Exec Value} {f : FloatInstr} {d : Nat}
    {os : List Opnd} (hp : os.all fPlain = true)
    (hx : ∀ W : Nat → Value, (∀ o ∈ os, OpndIs L g t o (fOpnd W o)) →
      execLocalA A L g t (fOp f d os) =
        (E (os.map (fOpnd W))).map fun v => PTX.next (setReg t d v)) :
    (WindowStep.fn (fOp f d os) d (regsOf os) (fF E os)).Rule A L g t := by
  intro W hW
  rw [fF_map]
  exact hx W fun o ho => opndIs_of (List.all_eq_true.mp hp o ho)
    fun r hr => hW r (List.mem_flatMap.mpr ⟨o, ho, hr⟩)

/-- `max.ftz.f32` on a list of two values. -/
@[expose]
def maxFL : List Value → Exec Value
  | [a, b] => maxFE a b
  | _ => .error .noRule

/-- `add.f32x2` on a list of two values. -/
@[expose]
def add2NL : List Value → Exec Value
  | [a, b] => add2NE a b
  | _ => .error .noRule

/-- `mul{.ftz}.f32` on a list of two values. -/
@[expose]
def mulL (fz : Bool) : List Value → Exec Value
  | [a, b] => mulE fz a b
  | _ => .error .noRule

theorem item_maxF_rule {t : TState} (hI : IdealAt A (.max .f32) L g t)
    (hD : V5.Step.DeclineAt A (.max .f32) L g t) {d : Nat} {a b : Opnd}
    (hp : [a, b].all fPlain = true) :
    (WindowStep.fn (fOp maxFI d [a, b]) d (regsOf [a, b]) (fF maxFL [a, b])).Rule A L g t :=
  item_float_rule hp fun _ hW => exec_maxFE hI hD (hW a (by simp)) (hW b (by simp))

theorem item_mul_rule {t : TState} (hI : IdealAt A (.mul .f32) L g t)
    (hD : V5.Step.DeclineAt A (.mul .f32) L g t) {fz : Bool} {d : Nat} {a b : Opnd}
    (hp : [a, b].all fPlain = true) :
    (WindowStep.fn (fOp (mulI fz) d [a, b]) d (regsOf [a, b]) (fF (mulL fz) [a, b])).Rule A L g t :=
  item_float_rule hp fun _ hW => exec_mulE hI hD (hW a (by simp)) (hW b (by simp))

theorem item_fma_rule {t : TState} (hI : IdealAt A (.fma .f32) L g t)
    (hD : V5.Step.DeclineAt A (.fma .f32) L g t) {rnd : FloatRound} {fz : Bool} {d : Nat}
    {a b c : Opnd} (hp : [a, b, c].all fPlain = true) :
    (WindowStep.fn (fOp (fmaI rnd fz) d [a, b, c]) d (regsOf [a, b, c])
      (fF (floatE (fmaI rnd fz)) [a, b, c])).Rule A L g t :=
  item_float_rule hp fun _ hW =>
    exec_floatE_fma_at hI hD (hW a (by simp)) (hW b (by simp)) (hW c (by simp))

/-! ### `mul.f32x2` without a rounding modifier -/

/-- `mul.f32x2` (no rounding modifier). -/
abbrev mul2NI : FloatInstr := { op := .mul, ty := ⟨.f32, 2⟩, dsts := [], srcs := [] }

private theorem execLocal_pair_core (op : FOp) (hop : op = .mul ∨ op = .add)
    {t : TState} {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    execLocal L g t (.float { mul2NI with op := op, dsts := [some d], srcs := [.reg a, .reg b] }) =
      (coreFloat { mul2NI with op := op } [va, vb]).map fun v => PTX.next (setReg t d v) := by
  have hl : FloatInstr.lane { mul2NI with op := op, dsts := [some d], srcs := [.reg a, .reg b] } =
      FloatInstr.lane { mul2NI with op := op } := rfl
  have h2 : List.range 2 = [0, 1] := rfl
  cases hxa : classify .f32 (splitValue 64 va).1 with
  | error e => rcases hop with h | h <;> simp only [h] at * <;> core_float_reg
  | ok xa =>
  cases hxb : classify .f32 (splitValue 64 vb).1 with
  | error e => rcases hop with h | h <;> simp only [h] at * <;> core_float_reg
  | ok xb =>
  cases hl0 : FloatInstr.lane { mul2NI with op := op } [xa, xb] with
  | none => rcases hop with h | h <;> simp only [h] at * <;> core_float_reg
  | some o =>
  cases hya : classify .f32 (splitValue 64 va).2 with
  | error e => rcases hop with h | h <;> simp only [h] at * <;> core_float_reg
  | ok ya =>
  cases hyb : classify .f32 (splitValue 64 vb).2 with
  | error e => rcases hop with h | h <;> simp only [h] at * <;> core_float_reg
  | ok yb =>
  cases hl1 : FloatInstr.lane { mul2NI with op := op } [ya, yb] with
  | none => rcases hop with h | h <;> simp only [h] at * <;> core_float_reg
  | some o' =>
    cases o <;> cases o' <;> (rcases hop with h | h <;> simp only [h] at * <;> core_float_reg)

theorem execLocal_mul2N_core {t : TState} {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    execLocal L g t (.float { mul2NI with dsts := [some d], srcs := [.reg a, .reg b] }) =
      (coreFloat mul2NI [va, vb]).map fun v => PTX.next (setReg t d v) :=
  execLocal_pair_core .mul (.inl rfl) ha hb

theorem execLocal_add2N_core {t : TState} {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    execLocal L g t (.float { add2NI with dsts := [some d], srcs := [.reg a, .reg b] }) =
      (coreFloat add2NI [va, vb]).map fun v => PTX.next (setReg t d v) :=
  execLocal_pair_core .add (.inr rfl) ha hb

/-- `mul.f32x2` on a list of two values. -/
@[expose]
def mul2NL : List Value → Exec Value
  | [a, b] => floatE mul2NI [a, b]
  | _ => .error .noRule

/-! ### `neg{.ftz}.f32` -/

/-- `neg{.ftz}.f32`. -/
abbrev negI (fz : Bool) : FloatInstr :=
  { op := .neg, ty := ty1 .f32, ftz := fz, dsts := [], srcs := [] }

theorem execLocal_neg_core {t : TState} {fz : Bool} {d : Nat} {a : Opnd} {va : Value}
    (ha : OpndIs L g t a va) :
    execLocal L g t (.float { negI fz with dsts := [some d], srcs := [a] }) =
      (coreFloat (negI fz) [va]).map fun v => PTX.next (setReg t d v) := by
  have hl : FloatInstr.lane { negI fz with dsts := [some d], srcs := [a] } =
      FloatInstr.lane (negI fz) := rfl
  obtain ⟨ha, -⟩ := ha
  cases hxa : classify .f32 va with
  | error e => core_float
  | ok xa =>
  cases hlane : FloatInstr.lane (negI fz) [xa] with
  | none => core_float
  | some o => cases o <;> core_float

/-- The ideal-real outcome of `neg.f32` on a source value; `none` where the rule declines. -/
@[expose]
def idealNeg (va : Value) : Option (Exec Value) :=
  bindRead (readEReal .f32 va) fun x => some (pure (erealValue .f32 (-x)))

/-- **The outcome of `neg{.ftz}.f32`**: the ideal outcome, or the Core rule's where it
declines. -/
@[expose, irreducible]
def negE (fz : Bool) (va : Value) : Exec Value :=
  V5.Step.idealOr (idealNeg va) (coreFloat (negI fz) [va])

theorem exec_negE {t : TState} (hA : IdealAt A (.neg .f32) L g t)
    (hD : V5.Step.DeclineAt A (.neg .f32) L g t) {fz : Bool} {d : Nat} {a : Opnd} {va : Value}
    (ha : OpndIs L g t a va) :
    execLocalA A L g t (.float { negI fz with dsts := [some d], srcs := [a] }) =
      (negE fz va).map fun v => PTX.next (setReg t d v) := by
  have hf : FloatForm.ofOp (.float { negI fz with dsts := [some d], srcs := [a] }) =
      some (.neg .f32) := by simp [FloatForm.ofOp]
  have hI : execIdealFloat L g t (.float { negI fz with dsts := [some d], srcs := [a] }) =
      (idealNeg va).map (Except.map fun v => PTX.next (setReg t d v)) := by
    simp only [execIdealFloat, idealNeg, ha.2, V5.Step.bindRead_map]
    rcases readEReal .f32 va with _ | (e | x) <;> rfl
  unfold negE
  exact V5.Step.execLocalA_idealOr hf hA hD hI (execLocal_neg_core ha)

theorem negE_reads {fz : Bool} {va : Value} {x : EReal} (hx : readEReal .f32 va = some (.ok x)) :
    negE fz va = .ok (erealValue .f32 (-x)) := by
  simp only [negE, V5.Step.idealOr, idealNeg, hx, bindRead, pure, Except.pure, Option.getD]

/-- `neg{.ftz}.f32` on a list of one value. -/
@[expose]
def negL (fz : Bool) : List Value → Exec Value
  | [a] => negE fz a
  | _ => .error .noRule

theorem item_neg_rule {t : TState} (hI : IdealAt A (.neg .f32) L g t)
    (hD : V5.Step.DeclineAt A (.neg .f32) L g t) {fz : Bool} {d : Nat} {a : Opnd}
    (hp : [a].all fPlain = true) :
    (WindowStep.fn (fOp (negI fz) d [a]) d (regsOf [a]) (fF (negL fz) [a])).Rule A L g t :=
  item_float_rule hp fun _ hW => exec_negE hI hD (hW a (by simp))

/-! ### `div.approx{.ftz}.f32` at a state -/

theorem exec_divE_at {t : TState} (hA : V5.Step.ApproxAt A (.div .f32) L g t)
    (hD : V5.Step.ApproxDeclineAt A (.div .f32) L g t) {fz : Bool} {d : Nat} {a b : Opnd}
    {va vb : Value} (ha : OpndIs L g t a va) (hb : OpndIs L g t b vb) :
    execLocalA A L g t (.float { divI fz with dsts := [some d], srcs := [a, b] }) =
      (approxE (divI fz) [va, vb]).map fun v => PTX.next (setReg t d v) := by
  have hf : ApproxForm.ofOp (.float { divI fz with dsts := [some d], srcs := [a, b] }) =
      some (.div .f32) := by simp [ApproxForm.ofOp]
  have hI : execApproxExact t (.float { divI fz with dsts := [some d], srcs := [a, b] }) =
      (approxVal (divI fz) [va, vb]).map (Except.map fun v => PTX.next (setReg t d v)) := by
    simp only [execApproxExact, approxVal, readFinite_of ha.2, readFinite_of hb.2,
      V5.Step.bindRead_map]
    rcases finiteVal va with _ | (e | x)
    · rfl
    · rfl
    rcases finiteVal vb with _ | (e | y)
    · rfl
    · rfl
    simp only [bindRead]
    split_ifs <;> rfl
  unfold approxE
  have h := V5.Step.execLocalA_approxOr hf hA hD hI (execLocal_div_core ha hb)
  cases hv : approxVal (divI fz) [va, vb] <;>
    simp only [V5.Step.idealOr, hv, Option.getD] at h ⊢ <;> exact h

theorem item_div_rule {t : TState} (hA : V5.Step.ApproxAt A (.div .f32) L g t)
    (hD : V5.Step.ApproxDeclineAt A (.div .f32) L g t) {fz : Bool} {d : Nat} {a b : Opnd}
    (hp : [a, b].all fPlain = true) :
    (WindowStep.fn (fOp (divI fz) d [a, b]) d (regsOf [a, b])
      (fF (approxE (divI fz)) [a, b])).Rule A L g t :=
  item_float_rule hp fun _ hW => exec_divE_at hA hD (hW a (by simp)) (hW b (by simp))

/-! ### Two Core forms with an outcome function of their own -/

/-- **A `fn` item reads Core's value `F`**, from Core's equation at every state whose source
registers hold `W`. -/
theorem item_local_of {pc d : Nat} {op : Op} {srcs : List Nat}
    {F : (Nat → Value) → Exec Value} (hS : V5.Core.SegFreePc A pc) (hn : NoLocalRule A L g pc op)
    (hc : ∀ (t : TState) (W : Nat → Value), (∀ r ∈ srcs, t.regs r = some (W r)) →
      execLocal L g t op = (F W).map fun v => PTX.next (setReg t d v)) :
    ∀ s : TState, s.pc = pc →
      (WindowStep.fn op d srcs (fun vs => F (lk srcs vs))).Rule A L g s := by
  intro s hs W hW
  rw [hS.exec hs, execLocalRule_of_none (hn s hs),
    hc s (lk srcs (srcs.map W)) (fun r hr => by rw [lk_map hr]; exact hW r hr)]

/-- Core's value of `bfe.<k><w> d, a, b, c` from the register values `W`. -/
@[expose]
def bfeW (k : IType) (w : Nat) (a b c : Opnd) (W : Nat → Value) : Exec Value := do
  let x := (← oBits W w a).toNat
  let pos := (← oBits W 32 b).toNat % 256
  let len := (← oBits W 32 c).toNat % 256
  pure (.bits w (BitVec.ofNat 64 (bfeBits k w x pos len)))

/-- `bfe.<k><w> d, a, b, c`. -/
@[expose]
def bfeOp (k : IType) (w d : Nat) (a b c : Opnd) : Op :=
  .int { op := .bfe, ty := .int k w, sat := false, dsts := [some d], srcs := [a, b, c] }

theorem item_core_bfe {pc d w : Nat} {k : IType} {a b c : Opnd} (hS : V5.Core.SegFreePc A pc)
    (hn : NoLocalRule A L g pc (bfeOp k w d a b c))
    (hr : (bfeOp k w d a b c).rule = some .threadInt)
    (hp : (plainB a && plainB b && plainB c) = true) :
    ∀ s : TState, s.pc = pc → (WindowStep.fn (bfeOp k w d a b c) d (regsOf [a, b, c])
      (fun vs => bfeW k w a b c (lk (regsOf [a, b, c]) vs))).Rule A L g s := by
  simp only [Bool.and_eq_true] at hp
  obtain ⟨⟨ha, hb⟩, hc⟩ := hp
  refine item_local_of hS hn fun t W hW => ?_
  simp only [execLocal, hr]
  simp only [bfeOp, execInt, intResult,
    readBits_oBits ha (reg_of_mem (by simp) hW), readBits_oBits hb (reg_of_mem (by simp) hW),
    readBits_oBits hc (reg_of_mem (by simp) hW), bfeW, DType.intLanes?, DType.width]
  cases oBits W w a <;> cases oBits W 32 b <;> cases oBits W 32 c <;> rfl

/-- Core's value of the kept half of `mov.b<w> {lo, _}, a` (`lo := true`) or
`mov.b<w> {_, hi}, a`. -/
@[expose]
def sinkW (w : Nat) (lo : Bool) (a : Nat) (W : Nat → Value) : Exec Value :=
  if (W a).bytes = w / 8 then
    if (splitValue w (W a)).1.bytes = w / 16 ∧ (splitValue w (W a)).2.bytes = w / 16 then
      .ok (if lo then (splitValue w (W a)).1 else (splitValue w (W a)).2)
    else .error .typeMismatch
  else .error .typeMismatch

/-- `mov.b<w> {d, _}, a` (`lo := true`) or `mov.b<w> {_, d}, a`. -/
@[expose]
def sinkOp (w : Nat) (lo : Bool) (d a : Nat) : Op :=
  .move
    { kind := .unpack
      ty := DType.int .b w
      dsts := if lo then [some d, none] else [none, some d]
      srcs := [.reg a] }

theorem item_core_sink {pc w d a : Nat} {lo : Bool} (hS : V5.Core.SegFreePc A pc)
    (hn : NoLocalRule A L g pc (sinkOp w lo d a))
    (hr : (sinkOp w lo d a).rule = some .threadMove) :
    ∀ s : TState, s.pc = pc →
      (WindowStep.fn (sinkOp w lo d a) d [a] (fun vs => sinkW w lo a (lk [a] vs))).Rule A L g s :=
    by
  refine item_local_of hS hn fun t W hW => ?_
  have ha := hW a (by simp)
  simp only [execLocal, hr]
  cases lo <;>
    simp only [sinkOp, execMove, readValue, readReg, ha, sinkW, Bool.false_eq_true,
      ↓reduceIte, bind, Except.bind, pure, Except.pure, DType.width] <;>
    by_cases h1 : (W a).bytes = w / 8 <;>
    by_cases h2 : (splitValue w (W a)).1.bytes = w / 16 ∧
        (splitValue w (W a)).2.bytes = w / 16 <;>
    simp [h1, h2, setDst, throw, throwThe, MonadExceptOf.throw, Except.map]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

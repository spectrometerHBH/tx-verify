-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Cert.SymExec
public import Lemmas.Hw.Isa.Rule

@[expose] public section

/-! # Value-computing outcome steps for fallible floating code

Combinators over `execPathOutcome` for straight-line local code whose floating operations may
fault on the values a site machine does not constrain:

* `execPathOutcome_local`, `execPathOutcome_write`: one unguarded local step, as the written
  value (`writeThen`) or the fault that ends the run; `outcome_ok`, `outcome_dead` turn a computed
  outcome into local steps or `Machine.Dead`.
* `localStep_or_dead`, `segStep_or_dead`: one local step (in particular a `segmentExact`
  instance such as a software `ex2`) either steps or makes the thread dead.
* `DeclineAt`, `ApproxAt`, `ApproxDeclineAt`, `idealOr`, `execLocalA_idealOr`,
  `execLocalA_approxOr`: a form the assumptions read ideally, its declines left to Core.
* Ideal outcomes on register values: scalar `add`/`sub`/`mul`/`max` of `.f32` (`idealBin`) and
  packed `add`/`mul` of `.f32x2` (`idealPair`), with their values on numbers and `-∞`.
* `-∞`-aware arithmetic (`addEReal_bot_coe`, `max_bot_coe`, `setpNeu_bot`), selection
  (`execLocal_selp_reg`), the safe-zero reciprocal (`recipV`, `exec_rcp_fin`), `lg2` of zero by
  the Core table (`execLocal_lg2_zero`) and of a positive operand by an assumption
  (`exec_lg2_pos`), and the `cvt.rn.bf16x2.f32` pair outcome (`cvtBfE`, `execLocal_cvtBf`). -/

namespace PTX.V5.Step
open PTX PTX.V5.Core PTX.V5.Cert

noncomputable section

variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

/-! ## 1. Generic outcome steps -/

/-- Continue with a written value, or end the run at its fault. -/
def writeThen (r : Exec Value) (k : Value → Option PathOutcome) : Option PathOutcome :=
  match r with
  | .ok v => k v
  | .error f => some (.ub f)

@[simp] theorem writeThen_ok (v : Value) (k : Value → Option PathOutcome) :
    writeThen (.ok v) k = k v := rfl

@[simp] theorem writeThen_error (f : Fault) (k : Value → Option PathOutcome) :
    writeThen (.error f) k = some (.ub f) := rfl

/-- One unguarded local step of a path. -/
theorem execPathOutcome_local {pc : Nat} {op : Op} {rest : List (Nat × Instr)} {t : TState}
    (hpc : t.pc = pc) (hf : t.fault = none) (hl : op.isLocal = true) :
    execPathOutcome A L g ((pc, ⟨none, op⟩) :: rest) t =
      match execLocalA A L g t op with
      | .ok t1 => execPathOutcome A L g rest t1
      | .error f => some (.ub f) := by
  simp only [execPathOutcome, hpc, ↓reduceIte, execInstrOutcome, hf, guardHolds, pure,
    Except.pure, hl]
  cases execLocalA A L g t op <;> rfl

/-- One unguarded local step that writes the fallible value `r` to `d`. -/
theorem execPathOutcome_write {pc d : Nat} {op : Op} {rest : List (Nat × Instr)} {t : TState}
    {r : Exec Value} (hpc : t.pc = pc) (hf : t.fault = none) (hl : op.isLocal = true)
    (he : execLocalA A L g t op = r.map fun v => PTX.next (setReg t d v)) :
    execPathOutcome A L g ((pc, ⟨none, op⟩) :: rest) t =
      writeThen r fun v => execPathOutcome A L g rest (PTX.next (setReg t d v)) := by
  rw [execPathOutcome_local hpc hf hl, he]
  cases r <;> rfl

/-- A path outcome `.ok` is reached by local steps. -/
theorem outcome_ok {path : List (Nat × Instr)} {t t' : TState}
    (hc : checkCodeTable K path) (h : execPathOutcome A L g path t = some (.ok t')) :
    Relation.ReflTransGen (Tau K A L g) t t' :=
  runPathOutcome_sound hc h

/-- A path outcome `.ub` makes the thread dead. -/
theorem outcome_dead {path : List (Nat × Instr)} {t : TState} {f : Fault}
    (hc : checkCodeTable K path) (h : execPathOutcome A L g path t = some (.ub f)) :
    Machine.Dead (K := K) (A := A) (L := L) (g := g) t := by
  obtain ⟨u, hu, ho⟩ := runPathOutcome_sound hc h
  exact ⟨u, f, hu, ho⟩

/-- **One local step either steps or makes the thread dead.** -/
theorem localStep_or_dead {pc : Nat} {op : Op} {t : TState}
    (hc : K.code[pc]? = some ⟨none, op⟩) (hpc : t.pc = pc) (hf : t.fault = none)
    (hl : op.isLocal = true) :
    match execLocalA A L g t op with
    | .ok u => Tau K A L g t u
    | .error _ => Machine.Dead (K := K) (A := A) (L := L) (g := g) t := by
  cases he : execLocalA A L g t op with
  | ok u =>
    have h1 : execInstrOutcome A L g ⟨none, op⟩ t = some (.ok u) := by
      simp [execInstrOutcome, hf, guardHolds, pure, Except.pure, hl, he]
    have hs := tauStep_of_execInstrOutcome_ok hc hpc h1
    unfold tauStep at hs
    cases ho : out K A L g t with
    | tau w => simp only [ho, Option.some.injEq] at hs; subst hs; exact ho
    | ev _ => simp [ho] at hs
  | error f =>
    have h1 : execInstrOutcome A L g ⟨none, op⟩ t = some (.ub f) := by
      simp [execInstrOutcome, hf, guardHolds, pure, Except.pure, hl, he]
    exact Machine.dead_of_ub (out_of_execInstrOutcome_ub hc hpc h1)

/-- **A selected segment** (a `segmentExact` instance, such as a software `ex2`) either takes
its one local step or makes the thread dead. -/
theorem segStep_or_dead {pc : Nat} {op : Op} {t : TState} {r : Exec TState}
    (hc : K.code[pc]? = some ⟨none, op⟩) (hpc : t.pc = pc) (hf : t.fault = none)
    (hl : op.isLocal = true) (hseg : A.findSome? (fun a => a.segmentRule L g t) = some r) :
    match r with
    | .ok u => Tau K A L g t u
    | .error _ => Machine.Dead (K := K) (A := A) (L := L) (g := g) t := by
  have he : execLocalA A L g t op = r := by simp [execLocalA, hseg]
  have h := localStep_or_dead (A := A) (L := L) (g := g) hc hpc hf hl
  rw [he] at h
  cases r <;> exact h

/-! ## 2. Ideal readings with their declines left to Core -/

/-- At a state, `A` leaves an operation of the floating form `f` whose operands make the ideal
rule decline to the Core rule. -/
def DeclineAt (A : List Assumption) (f : Assumption.FloatForm) (L : Launch) (g : Nat)
    (t : TState) : Prop :=
  ∀ op, Assumption.FloatForm.ofOp op = some f → Assumption.execIdealFloat L g t op = none →
    execLocalA A L g t op = execLocal L g t op

/-- `A` reads the approximate form `f` as its exact function at the state `t`. -/
def ApproxAt (A : List Assumption) (f : Assumption.ApproxForm) (L : Launch) (g : Nat)
    (t : TState) : Prop :=
  ∀ op, Assumption.ApproxForm.ofOp op = some f → ∀ e,
    Assumption.execApproxExact t op = some e →
    execLocalA A L g t op = e

/-- `A` leaves an approximation of the form `f` that declines to the Core rule at `t`. -/
def ApproxDeclineAt (A : List Assumption) (f : Assumption.ApproxForm) (L : Launch) (g : Nat)
    (t : TState) : Prop :=
  ∀ op, Assumption.ApproxForm.ofOp op = some f → Assumption.execApproxExact t op = none →
    execLocalA A L g t op = execLocal L g t op

/-- The outcome of a reading that may decline: its own, or the Core rule's. -/
def idealOr (i : Option (Exec Value)) (c : Exec Value) : Exec Value := i.getD c

/-- **An ideal form with Core declines** writes the outcome `idealOr` of the two readings. -/
theorem execLocalA_idealOr {t : TState} {op : Op} {f : Assumption.FloatForm} {d : Nat}
    {i : Option (Exec Value)} {c : Exec Value} (hf : Assumption.FloatForm.ofOp op = some f)
    (hI : Assumption.IdealAt A f L g t) (hD : DeclineAt A f L g t)
    (hi : Assumption.execIdealFloat L g t op =
      i.map (Except.map fun v => PTX.next (setReg t d v)))
    (hc : execLocal L g t op = c.map fun v => PTX.next (setReg t d v)) :
    execLocalA A L g t op = (idealOr i c).map fun v => PTX.next (setReg t d v) := by
  cases hv : i with
  | none => rw [hD op hf (by rw [hi, hv]; rfl), hc]; rfl
  | some r => rw [hI op hf _ (by rw [hi, hv]; rfl)]; rfl

/-- **An approximate form with Core declines** writes the outcome `idealOr` of the readings. -/
theorem execLocalA_approxOr {t : TState} {op : Op} {f : Assumption.ApproxForm} {d : Nat}
    {i : Option (Exec Value)} {c : Exec Value} (hf : Assumption.ApproxForm.ofOp op = some f)
    (hI : ApproxAt A f L g t) (hD : ApproxDeclineAt A f L g t)
    (hi : Assumption.execApproxExact t op =
      i.map (Except.map fun v => PTX.next (setReg t d v)))
    (hc : execLocal L g t op = c.map fun v => PTX.next (setReg t d v)) :
    execLocalA A L g t op = (idealOr i c).map fun v => PTX.next (setReg t d v) := by
  cases hv : i with
  | none => rw [hD op hf (by rw [hi, hv]; rfl), hc]; rfl
  | some r => rw [hI op hf _ (by rw [hi, hv]; rfl)]; rfl

theorem bindRead_map {α β γ : Type} (x : Option (Exec α)) (k : α → Option (Exec β))
    (φ : β → γ) :
    (Assumption.bindRead x k).map (Except.map φ) =
      Assumption.bindRead x fun a => (k a).map (Except.map φ) := by
  rcases x with _ | (e | a) <;> rfl

theorem readERealOpnd_reg {t : TState} {fmt : FloatFmt} {r : Nat} {v : Value}
    (h : t.regs r = some v) :
    Assumption.readERealOpnd t fmt (.reg r) = Assumption.readEReal fmt v := by
  simp [Assumption.readERealOpnd, readReg, h, pure, Except.pure]

private theorem readEReal_ofDatum_finite {f : FVal} {x : ℝ} (h : f.finite = .ok x) :
    Assumption.readEReal.ofDatum (.ok f) = some (.ok (x : EReal)) := by
  cases f with
  | zero neg => cases h; simp [Assumption.readEReal.ofDatum, pure, Except.pure]
  | fin q => cases h; simp [Assumption.readEReal.ofDatum, pure, Except.pure]
  | inf neg => cases h
  | nan n => cases h

private theorem readEReal_of_classify {fmt : FloatFmt} {v : Value} {x : ℝ}
    (h : (classify fmt v).bind FVal.finite = .ok x) :
    Assumption.readEReal.ofDatum (classify fmt v) = some (.ok (x : EReal)) := by
  cases hc : classify fmt v with
  | error e => rw [hc] at h; cases h
  | ok f =>
    rw [hc] at h
    simp only [Except.bind] at h
    exact readEReal_ofDatum_finite h

/-- A value that reads as a number is that number as an extended real. -/
theorem readEReal_of_valFloat {fmt : FloatFmt} {v : Value} {x : ℝ}
    (h : valFloat fmt v = .ok x) : Assumption.readEReal fmt v = some (.ok (x : EReal)) := by
  cases v with
  | float f y =>
    by_cases hf : f = fmt
    · subst hf
      simp [valFloat, pure, Except.pure] at h
      subst h
      simp [Assumption.readEReal, pure, Except.pure]
    · simp only [valFloat, hf, ↓reduceIte, bitsAsFloat, Assumption.readEReal] at h ⊢
      exact readEReal_of_classify h
  | nan f =>
    by_cases hf : f = fmt <;>
      simp [valFloat, bitsAsFloat, classify, hf, FVal.finite, bind, Except.bind, pure,
        Except.pure] at h
  | _ =>
    simp only [valFloat, bitsAsFloat] at h
    exact readEReal_of_classify h

/-! ## 3. Ideal scalar and packed outcomes on register values -/

/-- The ideal outcome of a two-source scalar `.f32` operation on the sources' values; `none`
where the ideal rule declines. -/
def idealBin (op : EReal → EReal → Option EReal) (va vb : Value) : Option (Exec Value) :=
  Assumption.bindRead (Assumption.readEReal .f32 va) fun x =>
    Assumption.bindRead (Assumption.readEReal .f32 vb) fun y =>
      (op x y).map fun r => .ok (Assumption.erealValue .f32 r)

/-- The extended-real maximum as an operation that never declines. -/
def maxOp (x y : EReal) : Option EReal := some (max x y)

theorem execIdeal_add {t : TState} {f : FloatInstr} {d a b : Nat} {va vb : Value}
    (hop : f.op = .add) (hty : f.ty = ⟨.f32, 1⟩) (hd : f.dsts = [some d])
    (hs : f.srcs = [.reg a, .reg b]) (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    Assumption.execIdealFloat L g t (.float f) =
      (idealBin Assumption.addEReal va vb).map
        (Except.map fun v => PTX.next (setReg t d v)) := by
  simp only [Assumption.execIdealFloat, hop, hty, hd, hs, readERealOpnd_reg ha,
    readERealOpnd_reg hb, idealBin, bindRead_map, Option.map_map]
  rfl

theorem execIdeal_sub {t : TState} {f : FloatInstr} {d a b : Nat} {va vb : Value}
    (hop : f.op = .sub) (hty : f.ty = ⟨.f32, 1⟩) (hd : f.dsts = [some d])
    (hs : f.srcs = [.reg a, .reg b]) (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    Assumption.execIdealFloat L g t (.float f) =
      (idealBin (fun x y => Assumption.addEReal x (-y)) va vb).map
        (Except.map fun v => PTX.next (setReg t d v)) := by
  simp only [Assumption.execIdealFloat, hop, hty, hd, hs, readERealOpnd_reg ha,
    readERealOpnd_reg hb, idealBin, bindRead_map, Option.map_map]
  rfl

theorem execIdeal_mul {t : TState} {f : FloatInstr} {d a b : Nat} {va vb : Value}
    (hop : f.op = .mul) (hty : f.ty = ⟨.f32, 1⟩) (hd : f.dsts = [some d])
    (hs : f.srcs = [.reg a, .reg b]) (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    Assumption.execIdealFloat L g t (.float f) =
      (idealBin Assumption.mulEReal va vb).map
        (Except.map fun v => PTX.next (setReg t d v)) := by
  simp only [Assumption.execIdealFloat, hop, hty, hd, hs, readERealOpnd_reg ha,
    readERealOpnd_reg hb, idealBin, bindRead_map, Option.map_map]
  rfl

theorem execIdeal_max {t : TState} {f : FloatInstr} {d a b : Nat} {va vb : Value}
    (hop : f.op = .max) (hty : f.ty = ⟨.f32, 1⟩) (hd : f.dsts = [some d])
    (hs : f.srcs = [.reg a, .reg b]) (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    Assumption.execIdealFloat L g t (.float f) =
      (idealBin maxOp va vb).map (Except.map fun v => PTX.next (setReg t d v)) := by
  simp only [Assumption.execIdealFloat, hop, hty, hd, hs, readERealOpnd_reg ha,
    readERealOpnd_reg hb, idealBin, bindRead_map, Option.map_map]
  rfl

/-- On two read operands the ideal outcome is the operation's value. -/
theorem idealBin_of {op : EReal → EReal → Option EReal} {va vb : Value} {x y r : EReal}
    (hx : Assumption.readEReal .f32 va = some (.ok x))
    (hy : Assumption.readEReal .f32 vb = some (.ok y)) (hr : op x y = some r) :
    idealBin op va vb = some (.ok (Assumption.erealValue .f32 r)) := by
  simp [idealBin, hx, hy, hr, Assumption.bindRead]

/-! ### The extended reals at `-∞` -/

theorem erealValue_coe (x : ℝ) : Assumption.erealValue .f32 (x : EReal) = f32 x := by
  simp [Assumption.erealValue, EReal.coe_ne_top, EReal.coe_ne_bot, f32]

theorem erealValue_bot : Assumption.erealValue .f32 ⊥ = negInf32 := by
  unfold Assumption.erealValue
  simp only [bot_ne_top, ↓reduceIte]
  rfl

theorem addEReal_coe (x y : ℝ) :
    Assumption.addEReal (x : EReal) (y : EReal) = some ((x + y : ℝ) : EReal) := by
  simp [Assumption.addEReal, EReal.coe_ne_top, EReal.coe_ne_bot, EReal.coe_add]

theorem mulEReal_coe (x y : ℝ) :
    Assumption.mulEReal (x : EReal) (y : EReal) = some ((x * y : ℝ) : EReal) := by
  simp [Assumption.mulEReal, EReal.coe_ne_top, EReal.coe_ne_bot, EReal.coe_mul]

/-- `-∞ + y = -∞` for a real `y`. -/
theorem addEReal_bot_coe (y : ℝ) : Assumption.addEReal ⊥ (y : EReal) = some ⊥ := by
  simp [Assumption.addEReal, EReal.coe_ne_top, EReal.coe_ne_bot]

/-- `x + -∞ = -∞` for a real `x`. -/
theorem addEReal_coe_bot (x : ℝ) : Assumption.addEReal (x : EReal) ⊥ = some ⊥ := by
  simp [Assumption.addEReal, EReal.coe_ne_top, EReal.coe_ne_bot]

theorem maxOp_coe (x y : ℝ) : maxOp (x : EReal) (y : EReal) = some ((max x y : ℝ) : EReal) := by
  rcases le_total x y with h | h
  · simp [maxOp, max_eq_right h, max_eq_right (EReal.coe_le_coe h)]
  · simp [maxOp, max_eq_left h, max_eq_left (EReal.coe_le_coe h)]

/-- The maximum with `-∞` is the other operand. -/
theorem maxOp_bot_left (x : EReal) : maxOp ⊥ x = some x := by
  simp [maxOp]

theorem maxOp_bot_right (x : EReal) : maxOp x ⊥ = some x := by
  simp [maxOp]

/-- `setp.neu` against `-∞` holds on every real (it detects a row that is not masked out). -/
theorem setpNe_coe_bot (x : ℝ) : Assumption.erealCompare .ne (x : EReal) ⊥ = true := by
  simp [Assumption.erealCompare, EReal.coe_ne_bot]

theorem setpNe_bot_bot : Assumption.erealCompare .ne (⊥ : EReal) ⊥ = false := by
  simp [Assumption.erealCompare]

/-- **The ideal sum of two numbers** is their sum. -/
theorem idealBin_add_float (x y : ℝ) :
    idealBin Assumption.addEReal (f32 x) (f32 y) = some (.ok (f32 (x + y))) := by
  rw [idealBin_of (readEReal_float x) (readEReal_float y) (addEReal_coe x y), erealValue_coe]

/-- **The ideal sum of `-∞` and a number** is `-∞`. -/
theorem idealBin_add_negInf (y : ℝ) :
    idealBin Assumption.addEReal negInf32 (f32 y) = some (.ok negInf32) := by
  rw [idealBin_of readEReal_negInf (readEReal_float y) (addEReal_bot_coe y), erealValue_bot]

theorem idealBin_mul_float (x y : ℝ) :
    idealBin Assumption.mulEReal (f32 x) (f32 y) = some (.ok (f32 (x * y))) := by
  rw [idealBin_of (readEReal_float x) (readEReal_float y) (mulEReal_coe x y), erealValue_coe]

theorem idealBin_max_float (x y : ℝ) :
    idealBin maxOp (f32 x) (f32 y) = some (.ok (f32 (max x y))) := by
  rw [idealBin_of (readEReal_float x) (readEReal_float y) (maxOp_coe x y), erealValue_coe]

/-- **The maximum of `-∞` and a number** is the number. -/
theorem idealBin_max_negInf (y : ℝ) : idealBin maxOp negInf32 (f32 y) = some (.ok (f32 y)) := by
  rw [idealBin_of readEReal_negInf (readEReal_float y) (maxOp_bot_left _), erealValue_coe]

theorem idealBin_max_negInf_negInf :
    idealBin maxOp negInf32 negInf32 = some (.ok negInf32) := by
  rw [idealBin_of readEReal_negInf readEReal_negInf (maxOp_bot_left _), erealValue_bot]

/-! ### Packed `.f32x2` outcomes -/

/-- The two `.f32` elements of a packed value in the extended reals (`readERealPair`). -/
def readPairV (v : Value) : Option (Exec (EReal × EReal)) :=
  match Assumption.readEReal .f32 (splitValue 64 v).1,
    Assumption.readEReal .f32 (splitValue 64 v).2 with
  | some (.ok x0), some (.ok x1) => some (pure (x0, x1))
  | some (.error e), _ => some (.error e)
  | some (.ok _), some (.error e) => some (.error e)
  | _, _ => none

theorem readERealPair_reg {t : TState} {a : Nat} {va : Value} (ha : t.regs a = some va) :
    Assumption.readERealPair L g t (.reg a) = readPairV va := by
  simp only [Assumption.readERealPair, readValue, readReg, ha, readPairV]
  rfl

/-- The ideal outcome of a packed two-source `.f32x2` operation on the sources' values. -/
def idealPair (op : EReal → EReal → Option EReal) (va vb : Value) : Option (Exec Value) :=
  Assumption.bindRead (readPairV va) fun (x0, x1) =>
    Assumption.bindRead (readPairV vb) fun (y0, y1) =>
      match op x0 y0, op x1 y1 with
      | some r0, some r1 =>
        some (.ok (.pair (Assumption.erealValue .f32 r0) (Assumption.erealValue .f32 r1)))
      | _, _ => none

theorem execIdeal_add2 {t : TState} {f : FloatInstr} {d a b : Nat} {va vb : Value}
    (hop : f.op = .add) (hty : f.ty = ⟨.f32, 2⟩) (hd : f.dsts = [some d])
    (hs : f.srcs = [.reg a, .reg b]) (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    Assumption.execIdealFloat L g t (.float f) =
      (idealPair Assumption.addEReal va vb).map
        (Except.map fun v => PTX.next (setReg t d v)) := by
  simp only [Assumption.execIdealFloat, hop, hty, hd, hs, readERealPair_reg ha,
    readERealPair_reg hb, idealPair, bindRead_map]
  congr 1; funext p; congr 1; funext q
  rcases Assumption.addEReal p.1 q.1 with _ | r0 <;>
    rcases Assumption.addEReal p.2 q.2 with _ | r1 <;> rfl

theorem execIdeal_mul2 {t : TState} {f : FloatInstr} {d a b : Nat} {va vb : Value}
    (hop : f.op = .mul) (hty : f.ty = ⟨.f32, 2⟩) (hd : f.dsts = [some d])
    (hs : f.srcs = [.reg a, .reg b]) (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    Assumption.execIdealFloat L g t (.float f) =
      (idealPair Assumption.mulEReal va vb).map
        (Except.map fun v => PTX.next (setReg t d v)) := by
  simp only [Assumption.execIdealFloat, hop, hty, hd, hs, readERealPair_reg ha,
    readERealPair_reg hb, idealPair, bindRead_map]
  congr 1; funext p; congr 1; funext q
  rcases Assumption.mulEReal p.1 q.1 with _ | r0 <;>
    rcases Assumption.mulEReal p.2 q.2 with _ | r1 <;> rfl

/-- **The ideal packed sum of two pairs of numbers.** -/
theorem idealPair_add_float (x0 x1 y0 y1 : ℝ) :
    idealPair Assumption.addEReal (.pair (f32 x0) (f32 x1)) (.pair (f32 y0) (f32 y1)) =
      some (.ok (.pair (f32 (x0 + y0)) (f32 (x1 + y1)))) := by
  simp only [idealPair, readPairV, splitValue, readEReal_float, Assumption.bindRead, pure,
    Except.pure, addEReal_coe, erealValue_coe]

/-- **The ideal packed product of two pairs of numbers.** -/
theorem idealPair_mul_float (x0 x1 y0 y1 : ℝ) :
    idealPair Assumption.mulEReal (.pair (f32 x0) (f32 x1)) (.pair (f32 y0) (f32 y1)) =
      some (.ok (.pair (f32 (x0 * y0)) (f32 (x1 * y1)))) := by
  simp only [idealPair, readPairV, splitValue, readEReal_float, Assumption.bindRead, pure,
    Except.pure, mulEReal_coe, erealValue_coe]

/-! ## 4. Selection, reciprocal and logarithm -/

/-- **`selp` writes the selected operand's value** (a register or a `0f` constant such as
`-∞`), when the selector is a predicate and both operands have the width. -/
theorem execLocal_selp_of {t : TState} {ty : DType} {d p : Nat} {a b : Opnd} {va vb : Value}
    {c : Bool} (hp : t.regs p = some (.pred c))
    (ha : readValue L g t ty.width a = .ok va) (hb : readValue L g t ty.width b = .ok vb)
    (hwa : va.bytes = ty.width / 8) (hwb : vb.bytes = ty.width / 8) :
    execLocal L g t (.int ⟨.selp, ty, false, [some d], [a, b, .reg p]⟩) =
      .ok (PTX.next (setReg t d (if c then va else vb))) := by
  rw [execLocal_selp rfl]
  cases c <;> simp [execMove, readReg, hp, ha, hb, hwa, hwb, bind, Except.bind, pure,
    Except.pure]

theorem readValue_reg {t : TState} {w r : Nat} {v : Value} (h : t.regs r = some v) :
    readValue L g t w (.reg r) = .ok v := by
  simp [readValue, readReg, h, pure, Except.pure]

/-- The divisor the safe-zero reciprocal takes: `1` in place of `0`. -/
def recipV (x : ℝ) : ℝ := if x = 0 then 1 else x

theorem recipV_ne_zero (x : ℝ) : recipV x ≠ 0 := by
  unfold recipV; split_ifs with h <;> simp [h]

theorem recipV_of_ne {x : ℝ} (h : x ≠ 0) : recipV x = x := by simp [recipV, h]

/-- `rcp.approx{.ftz}.f32 d, a`. -/
abbrev rcpInstr (fz : Bool) (d a : Nat) : FloatInstr :=
  { op := .rcp, ty := ⟨.f32, 1⟩, mode := .approx, ftz := fz, dsts := [some d],
    srcs := [.reg a] }

/-- **The exact reciprocal of a nonzero number** (ASM-APPROX). -/
theorem exec_rcp_fin {t : TState} (hA : ApproxAt A (.rcp .f32) L g t) {fz : Bool} {d a : Nat}
    {va : Value} {x : ℝ} (ha : t.regs a = some va) (hx : valFloat .f32 va = .ok x)
    (h0 : x ≠ 0) :
    execLocalA A L g t (.float (rcpInstr fz d a)) =
      .ok (PTX.next (setReg t d (f32 (1 / x)))) := by
  apply hA _ (by simp [Assumption.ApproxForm.ofOp])
  simp [Assumption.execApproxExact, Assumption.readFinite, readERealOpnd_reg ha,
    readEReal_of_valFloat hx, Assumption.bindRead, EReal.coe_ne_top,
    EReal.coe_ne_bot, h0, f32, pure, Except.pure]

/-- **The safe-zero reciprocal**: the selected divisor `recipV x` is never zero. -/
theorem exec_rcp_recipV {t : TState} (hA : ApproxAt A (.rcp .f32) L g t) {fz : Bool}
    {d a : Nat} {x : ℝ} (ha : t.regs a = some (f32 (recipV x))) :
    execLocalA A L g t (.float (rcpInstr fz d a)) =
      .ok (PTX.next (setReg t d (f32 (1 / recipV x)))) :=
  exec_rcp_fin hA ha (valFloat_fl _) (recipV_ne_zero x)

/-- `lg2.approx{.ftz}.f32 d, a`. -/
abbrev lg2Instr (fz : Bool) (d a : Nat) : FloatInstr :=
  { op := .lg2, ty := ⟨.f32, 1⟩, mode := .approx, ftz := fz, dsts := [some d],
    srcs := [.reg a] }

/-- A zero payload classifies as `+0`. -/
theorem classify_f32_zero : classify .f32 (.float .f32 0) = .ok (.zero false) := by
  obtain ⟨q, hq, h⟩ := classify_float_repr (fmt := .f32) (x := 0) ⟨0, 0, rfl, by simp⟩
  rw [h]
  have : q = 0 := by exact_mod_cast hq
  subst this
  rfl

/-- **Core's `lg2.approx.f32` of `+0` is `-∞`** (THREAD-FLOAT-APPROX). -/
theorem execLocal_lg2_zero {t : TState} {fz : Bool} {d a : Nat}
    (ha : t.regs a = some (f32 0)) :
    execLocal L g t (.float (lg2Instr fz d a)) = .ok (PTX.next (setReg t d negInf32)) := by
  simp only [f32] at ha
  cases fz <;> simp [execLocal, Op.rule, FloatInstr.rule, execFloat, boolCombine,
    FloatFmt.bytes, floatLane, readValue, readReg, ha, classify_f32_zero, bind, Except.bind,
    pure, Except.pure] <;> rfl

/-- The logarithm a softmax row sum takes: `-∞` at zero, the kernel's reading `lg` of a positive
operand (the exact `log₂` under its assumption) above. -/
def lg2V (lg : ℝ → ℝ) (x : ℝ) : Value := if x = 0 then negInf32 else f32 (lg x)

/-- **`lg2` of a nonnegative number**: the kernel's exact reading on a positive operand and
the Core table on zero. -/
theorem exec_lg2_nonneg {t : TState} {fz : Bool} {d a : Nat} {x : ℝ} {lg : ℝ → ℝ}
    (ha : t.regs a = some (f32 x))
    (hpos : 0 < x → execLocalA A L g t (.float (lg2Instr fz d a)) =
      .ok (PTX.next (setReg t d (f32 (lg x)))))
    (hzero : x = 0 → execLocalA A L g t (.float (lg2Instr fz d a)) =
      execLocal L g t (.float (lg2Instr fz d a)))
    (hx : 0 ≤ x) :
    execLocalA A L g t (.float (lg2Instr fz d a)) = .ok (PTX.next (setReg t d (lg2V lg x))) := by
  rcases hx.eq_or_lt with h | h
  · subst h
    rw [hzero rfl, execLocal_lg2_zero ha]
    simp [lg2V]
  · rw [hpos h]
    simp [lg2V, h.ne']

/-! ## 5. Conversion to a pair of `bf16` -/

/-- `cvt.rn.bf16x2.f32 d, a, b`. -/
abbrev bf2Instr (d a b : Nat) : CvtInstr :=
  { dst := .packed (.float .bf16) 2, src := .float .f32, rnd := some .rn, d := d,
    srcs := [.reg a, .reg b] }

/-- The pair the Core rule of `cvt.rn.bf16x2.f32 d, a, b` writes: each operand's datum rounded
to the nearest `.bf16`, `b`'s in the low half. -/
def coreBf2 (va vb : Value) : Exec Value := do
  let xa ← classify .f32 va
  let xb ← classify .f32 vb
  let hi ← cvtNum (bf2Instr 0 0 0) .bf16 FloatFmt.bf16.layout .rn false 1 xa
  let lo ← cvtNum (bf2Instr 0 0 0) .bf16 FloatFmt.bf16.layout .rn false 1 xb
  pure (.pair (lo.toValue .bf16) (hi.toValue .bf16))

/-- **The Core rule of a conversion to a pair of `bf16`.** -/
theorem execLocal_bf2 {t : TState} {d a b : Nat} {va vb : Value} (ha : t.regs a = some va)
    (hb : t.regs b = some vb) :
    execLocal L g t (.cvt (bf2Instr d a b)) =
      (coreBf2 va vb).map fun v => PTX.next (setReg t d v) := by
  have hr : (Op.cvt (bf2Instr d a b)).rule = some .threadCvt := by
    simp [Op.rule, CvtInstr.rule, CvtInstr.exact]
  have hc : cvtNum (bf2Instr d a b) = cvtNum (bf2Instr 0 0 0) := rfl
  simp only [execLocal, hr]
  simp [execCvt, readCvtFloat, readReg, ha, hb, cvtScales, FType.layout?, FType.fmt?, cvtPack,
    CvtRnd.mode?, hc, coreBf2]
  generalize classify .f32 va = ca
  generalize classify .f32 vb = cb
  rcases ca with _ | xa
  · rfl
  rcases cb with _ | xb
  · rfl
  simp only [bind, Except.bind, Except.map, Functor.map]
  generalize cvtNum (bf2Instr 0 0 0) .bf16 FloatFmt.bf16.layout .rn false 1 xa = ya
  generalize cvtNum (bf2Instr 0 0 0) .bf16 FloatFmt.bf16.layout .rn false 1 xb = yb
  rcases ya with _ | ya <;> rcases yb with _ | yb <;> rfl

/-- The outcome of `cvt.rn.bf16x2.f32` under a reading of both operands as extended reals: the
pair of their `bf16` values, the reading's fault, or Core's pair where it declines a NaN. -/
def bf2E (va vb : Value) : Exec Value :=
  match Assumption.readEReal .f32 va with
  | some (.error e) => .error e
  | some (.ok x) => match Assumption.readEReal .f32 vb with
    | some (.error e) => .error e
    | some (.ok y) => .ok (.pair (Assumption.erealValue .bf16 y) (Assumption.erealValue .bf16 x))
    | none => coreBf2 va vb
  | none => coreBf2 va vb

theorem erealValue_bf16_coe (z : ℝ) :
    Assumption.erealValue .bf16 (z : EReal) = .float .bf16 z := by
  simp [Assumption.erealValue, EReal.coe_ne_top, EReal.coe_ne_bot]

/-- **Two numbers convert to the pair of their `bf16` payloads**, the second in the low half. -/
theorem bf2E_float (x y : ℝ) :
    bf2E (f32 x) (f32 y) = .ok (.pair (.float .bf16 y) (.float .bf16 x)) := by
  simp [bf2E, readEReal_float, erealValue_bf16_coe]

theorem toValue_bf16_bytes (x : FVal) : (x.toValue .bf16).bytes = 2 := by
  rcases x with neg | q | neg | p
  · cases neg <;> rfl
  · rfl
  · rfl
  · cases p <;> rfl

theorem erealValue_bf16_bytes (x : EReal) : (Assumption.erealValue .bf16 x).bytes = 2 := by
  unfold Assumption.erealValue
  split_ifs <;> rfl

/-- **A converted pair has four bytes.** -/
theorem bf2E_four {va vb v : Value} (h : bf2E va vb = .ok v) : v.bytes = 4 := by
  have hc : ∀ w, coreBf2 va vb = .ok w → w.bytes = 4 := by
    intro w hw
    simp only [coreBf2, bind, Except.bind, pure, Except.pure] at hw
    repeat' split at hw
    all_goals first
      | (cases hw; simp [Value.bytes, toValue_bf16_bytes])
      | cases hw
  unfold bf2E at h
  repeat' split at h
  all_goals first
    | exact hc v h
    | (cases h
       show (Assumption.erealValue .bf16 _).bytes + (Assumption.erealValue .bf16 _).bytes = 4
       rw [erealValue_bf16_bytes, erealValue_bf16_bytes])
    | cases h

/-- **The step of `cvt.rn.bf16x2.f32`** under an assumption that reads it as `bf2E` where its
reading applies and leaves NaN operands to Core. -/
theorem exec_bf2 {t : TState} {d a b : Nat} {va vb : Value} (ha : t.regs a = some va)
    (hb : t.regs b = some vb)
    (hI : ∀ v, (∃ x y, Assumption.readEReal .f32 va = some (.ok x) ∧
        Assumption.readEReal .f32 vb = some (.ok y) ∧
        v = .pair (Assumption.erealValue .bf16 y) (Assumption.erealValue .bf16 x)) →
      execLocalA A L g t (.cvt (bf2Instr d a b)) = .ok (PTX.next (setReg t d v)))
    (hE : ∀ e, ((Assumption.readEReal .f32 va = some (.error e)) ∨
        (∃ x, Assumption.readEReal .f32 va = some (.ok x) ∧
          Assumption.readEReal .f32 vb = some (.error e))) →
      execLocalA A L g t (.cvt (bf2Instr d a b)) = .error e)
    (hD : (Assumption.readEReal .f32 va = none ∨ ∃ x, Assumption.readEReal .f32 va =
        some (.ok x) ∧ Assumption.readEReal .f32 vb = none) →
      execLocalA A L g t (.cvt (bf2Instr d a b)) = execLocal L g t (.cvt (bf2Instr d a b))) :
    execLocalA A L g t (.cvt (bf2Instr d a b)) =
      (bf2E va vb).map fun v => PTX.next (setReg t d v) := by
  unfold bf2E
  rcases hx : Assumption.readEReal .f32 va with _ | (e | x)
  · rw [hD (.inl hx), execLocal_bf2 ha hb]
  · rw [hE e (.inl hx)]; rfl
  · rcases hy : Assumption.readEReal .f32 vb with _ | (e | y)
    · rw [hD (.inr ⟨x, hx, hy⟩), execLocal_bf2 ha hb]
    · rw [hE e (.inr ⟨x, hx, hy⟩)]; rfl
    · rw [hI _ ⟨x, y, hx, hy, rfl⟩]; rfl

end
end PTX.V5.Step

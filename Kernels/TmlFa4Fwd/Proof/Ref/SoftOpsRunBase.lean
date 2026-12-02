-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.SoftOps
public import Kernels.TmlFa4Fwd.Assumptions.Transparency
public import Lemmas.Hw.Register.RegisterFrame
public import Lemmas.Hw.Isa.Rule
import Tactics.KernelRfl
public import Kernels.TmlFa4Fwd.Proof.Ref.Softmax
import Kernels.TmlFa4Fwd.Proof.Cert.Shard3
import Kernels.TmlFa4Fwd.Proof.Cert.Shard4
import Kernels.TmlFa4Fwd.Proof.Cert.Shard5
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.SiteStep.Sync
import Tactics.PccClose
import Mathlib.Tactic.FinCases

public section

/-! # Execution of the softmax value runs (`Ref/SoftOpsRun.lean`)

The soundness side of `Ref/SoftOps.lean` under `Assumptions.all`, ported from FA4's
`Ref/ValueOpsRun.lean` in the disjunctive form the data steps need (`StepsTo`: the stop with the
values, or a dead thread):

* **Dispatch** (§1): away from the software `exp2` sites the local step is the first local rule
  of `Assumptions.numeric`, else Core (`execA_eq`).
* **Items** (§2): `Item.exec`: the local step of an item is its outcome (`Item.out`).
* **Stretches** (§3): `StepsTo`, `StepsTo.comp`, `of_dom`, `weaken`, `branch`; runs of items
  (`run_steps`, side conditions decided by `runOk`), software `exp2` instances (`sw_steps`),
  jumps (`jump_steps`), chains (`chain_steps`).
* **The data step** (§4): `StepsTo.data`: a stretch to a non-local instruction gives the
  data predicate at the first state that performs an event, or a dead thread. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open PTX PTX.Proof PTX.Assumption PTX.V5 PTX.V5.Core

noncomputable section

variable {L : Launch} {g : Nat}

/-! ## 1. Dispatch of `Assumptions.all` away from the software `exp2` sites -/

theorem execA_eq {t : TState} (hpc : t.pc ∉ Assumptions.swExp2Sites) (op : Op) :
    execLocalA Assumptions.all L g t op =
      (Assumptions.numeric.findSome? fun a => a.localRule L g t op).getD
        (execLocal L g t op) := by
  rw [Assumptions.execLocalA_all_eq_numeric,
    ((Assumptions.numeric_segSites.pc hpc).at (L := L) (g := g) rfl).exec]
  unfold execLocalRule
  cases Assumptions.numeric.findSome? fun a => a.localRule L g t op <;> simp

/-- A Core instruction form takes the Core rule. -/
theorem execA_core {t : TState} (hpc : t.pc ∉ Assumptions.swExp2Sites) {op : Op}
    (hop : Assumptions.coreOp op = true) :
    execLocalA Assumptions.all L g t op = execLocal L g t op := by
  rw [Assumptions.execLocalA_all_eq_numeric, Assumptions.execLocalA_eq_nil hpc hop,
    execLocalA_nil]

/-- The local rules of the numeric assumptions, written out. -/
theorem findSome_numeric (t : TState) (op : Op) :
    (Assumptions.numeric.findSome? fun a => a.localRule L g t op) =
      ((Assumptions.idealArith.localRule L g t op).or
        ((Assumptions.approx.localRule L g t op).or
          ((Assumptions.lg2.localRule L g t op).or
            ((Assumptions.bf16Convert.localRule L g t op).or
              (Assumptions.swExp2.localRule L g t op))))) := by
  simp only [Assumptions.numeric, List.findSome?_cons, List.findSome?_nil]
  cases Assumptions.idealArith.localRule L g t op <;>
    cases Assumptions.approx.localRule L g t op <;>
    cases Assumptions.lg2.localRule L g t op <;>
    cases Assumptions.bf16Convert.localRule L g t op <;>
    cases Assumptions.swExp2.localRule L g t op <;> rfl

theorem swExp2_localRule (t : TState) (op : Op) :
    Assumptions.swExp2.localRule L g t op = none := rfl

theorem floatForm_none_of_approx {op : Op} {f : ApproxForm}
    (h : ApproxForm.ofOp op = some f) : FloatForm.ofOp op = none := by
  cases op with
  | float fi =>
    simp only [ApproxForm.ofOp] at h
    split_ifs at h
    rcases hop : fi.op <;> simp [hop] at h <;> simp [FloatForm.ofOp, hop]
  | _ => simp [ApproxForm.ofOp] at h

/-- A floating op of an ideal form of `arithScope`: the ideal reading, or Core where it
declines. -/
theorem execA_ideal {t : TState} (hpc : t.pc ∉ Assumptions.swExp2Sites) {fi : FloatInstr}
    {f : FloatForm} (hf : FloatForm.ofOp (.float fi) = some f)
    (hs : f ∈ Assumptions.arithScope.float) (hl : Assumptions.lg2Operands (.float fi) = none) :
    execLocalA Assumptions.all L g t (.float fi) =
      (execIdealFloat L g t (.float fi)).getD (execLocal L g t (.float fi)) := by
  rw [execA_eq hpc, findSome_numeric]
  have h1 : Assumptions.idealArith.localRule L g t (.float fi) =
      execIdealFloat L g t (.float fi) := by
    simp [Assumptions.idealArith, idealReal, hf, hs]
  have hA : ApproxForm.ofOp (.float fi) = none := by
    cases hA' : ApproxForm.ofOp (.float fi) with
    | none => rfl
    | some a => rw [floatForm_none_of_approx hA'] at hf; cases hf
  have h2 : Assumptions.approx.localRule L g t (.float fi) = none := by
    simp [Assumptions.approx, approxExact, hA]
  have h3 : Assumptions.lg2.localRule L g t (.float fi) = none := by
    simp [Assumptions.lg2, hl]
  have h4 : Assumptions.bf16Convert.localRule L g t (.float fi) = none := by
    simp [Assumptions.bf16Convert, Assumptions.biasWidenOperands, Assumptions.probPackOperands]
  rw [h1, h2, h3, h4, swExp2_localRule]
  cases execIdealFloat L g t (.float fi) <;> rfl

/-- `ex2.approx`: the exact function, or Core where it declines. -/
theorem execA_ex2 {t : TState} (hpc : t.pc ∉ Assumptions.swExp2Sites) {fz : Bool} {d a : Nat} :
    execLocalA Assumptions.all L g t (.float { ex2I fz with dsts := [some d], srcs := [.reg a] }) =
      (execApproxExact t (.float { ex2I fz with dsts := [some d], srcs := [.reg a] })).getD
        (execLocal L g t (.float { ex2I fz with dsts := [some d], srcs := [.reg a] })) := by
  rw [execA_eq hpc, findSome_numeric]
  have h1 : Assumptions.idealArith.localRule L g t
      (.float { ex2I fz with dsts := [some d], srcs := [.reg a] }) = none := by
    simp [Assumptions.idealArith, idealReal, FloatForm.ofOp]
  have h2 : Assumptions.approx.localRule L g t
      (.float { ex2I fz with dsts := [some d], srcs := [.reg a] }) =
      execApproxExact t (.float { ex2I fz with dsts := [some d], srcs := [.reg a] }) :=
    approxExact_localRule_of (f := .ex2 .f32) (by simp [ApproxForm.ofOp]) (by decide)
  rw [h1, h2]
  cases execApproxExact t (.float { ex2I fz with dsts := [some d], srcs := [.reg a] }) <;> rfl

/-- `neg.f32`: no assumption reads it. -/
theorem execA_neg {t : TState} (hpc : t.pc ∉ Assumptions.swExp2Sites) {d a : Nat} :
    execLocalA Assumptions.all L g t (.float { negI with dsts := [some d], srcs := [.reg a] }) =
      execLocal L g t (.float { negI with dsts := [some d], srcs := [.reg a] }) := by
  rw [execA_eq hpc, findSome_numeric]
  have h1 : Assumptions.idealArith.localRule L g t
      (.float { negI with dsts := [some d], srcs := [.reg a] }) = none := by
    simp [Assumptions.idealArith, idealReal, FloatForm.ofOp, Assumptions.arithScope]
  rw [h1]
  rfl

/-- A conversion: the `bf16Convert` reading, or Core where it declines. -/
theorem execA_cvt {t : TState} (hpc : t.pc ∉ Assumptions.swExp2Sites) {c : CvtInstr}
    (hw : c.widenF16? = none) (hp : c.packF16? = none) :
    execLocalA Assumptions.all L g t (.cvt c) =
      (Assumptions.bf16Convert.localRule L g t (.cvt c)).getD (execLocal L g t (.cvt c)) := by
  rw [execA_eq hpc, findSome_numeric]
  have h1 : Assumptions.idealArith.localRule L g t (.cvt c) = none := by
    simp [Assumptions.idealArith, idealReal, FloatForm.ofOp, hw, hp]
  rw [h1]
  cases Assumptions.bf16Convert.localRule L g t (.cvt c) <;> rfl


/-! ## 2. The local step of an item -/

/-- The state after writing `ws`. -/
@[expose] def postOf (ws : List (Nat × Value)) (t : TState) : TState :=
  PTX.next (ws.foldl (fun t p => setReg t p.1 p.2) t)

/-- The steps of the Core floating rules: read the sources' data, then the lane rule. -/
macro "core_float" : tactic => `(tactic|
  simp [execLocal, Op.rule, FloatInstr.rule, execFloat, boolCombine, coreFloat,
    FloatFmt.bytes, floatLane, readValue, readReg, readBits, bind, Except.bind, Except.map,
    pure, Except.pure, throw, throwThe, MonadExceptOf.throw, *])

theorem bindRead_map' {α β γ : Type} (x : Option (Exec α)) (k : α → Option (Exec β))
    (F : β → γ) :
    (bindRead x k).map (Except.map F) = bindRead x fun a => (k a).map (Except.map F) := by
  rcases x with _ | (e | a) <;> rfl

theorem readERealPair_reg_val {t : TState} {r : Nat} {v : Value} (h : t.regs r = some v) :
    readERealPair L g t (.reg r) = pairRead v := by
  simp only [readERealPair, pairRead, readValue, readReg, h, pure, Except.pure]
  rfl

theorem one_map (d : Nat) (E : Exec Value) (t : TState) :
    (Item.one d E).map (fun ws => postOf ws t) = E.map fun v => PTX.next (setReg t d v) := by
  cases E <;> rfl


section Prim
variable {t : TState}

/-- `max.f32 d, a, b` on registers. -/
abbrev maxOp (d : Nat) (srcs : List Nat) : Op :=
  .float { maxI with dsts := [some d], srcs := srcs.map .reg }

theorem execLocal_max2_core {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    execLocal L g t (maxOp d [a, b]) =
      (coreFloat maxI [va, vb]).map fun v => PTX.next (setReg t d v) := by
  have hl : ∀ xs, FloatInstr.lane
      { maxI with dsts := [some d], srcs := [.reg a, .reg b] } xs =
      FloatInstr.lane maxI xs := fun _ => rfl
  cases hxa : classify .f32 va with
  | error e => core_float
  | ok xa =>
  cases hxb : classify .f32 vb with
  | error e => core_float
  | ok xb =>
  cases hlane : FloatInstr.lane maxI [xa, xb] with
  | none => core_float
  | some o => cases o <;> core_float

theorem execLocal_max3_core {d a b c : Nat} {va vb vc : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) (hc : t.regs c = some vc) :
    execLocal L g t (maxOp d [a, b, c]) =
      (coreFloat maxI [va, vb, vc]).map fun v => PTX.next (setReg t d v) := by
  have hl : ∀ xs, FloatInstr.lane
      { maxI with dsts := [some d], srcs := [.reg a, .reg b, .reg c] } xs =
      FloatInstr.lane maxI xs := fun _ => rfl
  cases hxa : classify .f32 va with
  | error e => core_float
  | ok xa =>
  cases hxb : classify .f32 vb with
  | error e => core_float
  | ok xb =>
  cases hxc : classify .f32 vc with
  | error e => core_float
  | ok xc =>
  cases hlane : FloatInstr.lane maxI [xa, xb, xc] with
  | none => core_float
  | some o => cases o <;> core_float

theorem exec_max2 (hpc : t.pc ∉ Assumptions.swExp2Sites) {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    execLocalA Assumptions.all L g t (maxOp d [a, b]) =
      (maxE [va, vb]).map fun v => PTX.next (setReg t d v) := by
  have hi : execIdealFloat L g t (maxOp d [a, b]) =
      (idealMax [va, vb]).map (Except.map fun v => PTX.next (setReg t d v)) := by
    simp only [List.map_cons, List.map_nil, execIdealFloat, idealMax,
      V5.Domain.readERealOpnd_reg ha, V5.Domain.readERealOpnd_reg hb, bindRead_map',
      beq_self_eq_true, ↓reduceIte, Option.map_some, Except.map, pure, Except.pure]
  rw [execA_ideal hpc (f := .max .f32) (by simp [FloatForm.ofOp]) (by decide) rfl, hi]
  unfold maxE
  cases idealMax [va, vb] with
  | none => simp only [Option.map_none, Option.getD_none]; exact execLocal_max2_core ha hb
  | some r => rfl

theorem exec_max3 (hpc : t.pc ∉ Assumptions.swExp2Sites) {d a b c : Nat} {va vb vc : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) (hc : t.regs c = some vc) :
    execLocalA Assumptions.all L g t (maxOp d [a, b, c]) =
      (maxE [va, vb, vc]).map fun v => PTX.next (setReg t d v) := by
  have hi : execIdealFloat L g t (maxOp d [a, b, c]) =
      (idealMax [va, vb, vc]).map (Except.map fun v => PTX.next (setReg t d v)) := by
    simp only [List.map_cons, List.map_nil, execIdealFloat, idealMax,
      V5.Domain.readERealOpnd_reg ha, V5.Domain.readERealOpnd_reg hb,
      V5.Domain.readERealOpnd_reg hc, bindRead_map', beq_self_eq_true, ↓reduceIte,
      Option.map_some, Except.map, pure, Except.pure]
  rw [execA_ideal hpc (f := .max .f32) (by simp [FloatForm.ofOp]) (by decide) rfl, hi]
  unfold maxE
  cases idealMax [va, vb, vc] with
  | none => simp only [Option.map_none, Option.getD_none]; exact execLocal_max3_core ha hb hc
  | some r => rfl

theorem execLocal_mul_core {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    execLocal L g t (.float { mulI with dsts := [some d], srcs := [.reg a, .reg b] }) =
      (coreFloat mulI [va, vb]).map fun v => PTX.next (setReg t d v) := by
  have hl : FloatInstr.lane { mulI with dsts := [some d], srcs := [.reg a, .reg b] } =
      FloatInstr.lane mulI := rfl
  cases hxa : classify .f32 va with
  | error e => core_float
  | ok xa =>
  cases hxb : classify .f32 vb with
  | error e => core_float
  | ok xb =>
  cases hlane : FloatInstr.lane mulI [xa, xb] with
  | none => core_float
  | some o => cases o <;> core_float

theorem exec_mul (hpc : t.pc ∉ Assumptions.swExp2Sites) {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    execLocalA Assumptions.all L g t
        (.float { mulI with dsts := [some d], srcs := [.reg a, .reg b] }) =
      (mulE va vb).map fun v => PTX.next (setReg t d v) := by
  have hi : execIdealFloat L g t (.float { mulI with dsts := [some d], srcs := [.reg a, .reg b] })
      = (idealMul va vb).map (Except.map fun v => PTX.next (setReg t d v)) := by
    simp only [execIdealFloat, idealMul, V5.Domain.readERealOpnd_reg ha,
      V5.Domain.readERealOpnd_reg hb, bindRead_map', Option.map_map, Function.comp_def,
      Except.map, pure, Except.pure]
  rw [execA_ideal hpc (f := .mul .f32) (by simp [FloatForm.ofOp]) (by decide) rfl, hi]
  unfold mulE
  cases idealMul va vb with
  | none => simp only [Option.map_none, Option.getD_none]; exact execLocal_mul_core ha hb
  | some r => rfl

theorem execLocal_sub_core {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    execLocal L g t (.float { subI with dsts := [some d], srcs := [.reg a, .reg b] }) =
      (coreFloat subI [va, vb]).map fun v => PTX.next (setReg t d v) := by
  have hl : FloatInstr.lane { subI with dsts := [some d], srcs := [.reg a, .reg b] } =
      FloatInstr.lane subI := rfl
  cases hxa : classify .f32 va with
  | error e => core_float
  | ok xa =>
  cases hxb : classify .f32 vb with
  | error e => core_float
  | ok xb =>
  cases hlane : FloatInstr.lane subI [xa, xb] with
  | none => core_float
  | some o => cases o <;> core_float

theorem exec_sub (hpc : t.pc ∉ Assumptions.swExp2Sites) {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    execLocalA Assumptions.all L g t
        (.float { subI with dsts := [some d], srcs := [.reg a, .reg b] }) =
      (subE va vb).map fun v => PTX.next (setReg t d v) := by
  have hi : execIdealFloat L g t (.float { subI with dsts := [some d], srcs := [.reg a, .reg b] })
      = (idealSub va vb).map (Except.map fun v => PTX.next (setReg t d v)) := by
    simp only [execIdealFloat, idealSub, V5.Domain.readERealOpnd_reg ha,
      V5.Domain.readERealOpnd_reg hb, bindRead_map', Option.map_map, Function.comp_def,
      Except.map, pure, Except.pure]
  rw [execA_ideal hpc (f := .subRn .f32) (by simp [FloatForm.ofOp]) (by decide) rfl, hi]
  unfold subE
  cases idealSub va vb with
  | none => simp only [Option.map_none, Option.getD_none]; exact execLocal_sub_core ha hb
  | some r => rfl

theorem execLocal_add_core {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    execLocal L g t (.float { addI with dsts := [some d], srcs := [.reg a, .reg b] }) =
      (coreFloat addI [va, vb]).map fun v => PTX.next (setReg t d v) := by
  have hl : FloatInstr.lane { addI with dsts := [some d], srcs := [.reg a, .reg b] } =
      FloatInstr.lane addI := rfl
  cases hxa : classify .f32 va with
  | error e => core_float
  | ok xa =>
  cases hxb : classify .f32 vb with
  | error e => core_float
  | ok xb =>
  cases hlane : FloatInstr.lane addI [xa, xb] with
  | none => core_float
  | some o => cases o <;> core_float

theorem exec_add (hpc : t.pc ∉ Assumptions.swExp2Sites) {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    execLocalA Assumptions.all L g t
        (.float { addI with dsts := [some d], srcs := [.reg a, .reg b] }) =
      (addE va vb).map fun v => PTX.next (setReg t d v) := by
  have hi : execIdealFloat L g t (.float { addI with dsts := [some d], srcs := [.reg a, .reg b] })
      = (idealAdd va vb).map (Except.map fun v => PTX.next (setReg t d v)) := by
    simp only [execIdealFloat, idealAdd, V5.Domain.readERealOpnd_reg ha,
      V5.Domain.readERealOpnd_reg hb, bindRead_map', Option.map_map, Function.comp_def,
      Except.map, pure, Except.pure]
  rw [execA_ideal hpc (f := .add .f32) (by simp [FloatForm.ofOp]) (by decide) rfl, hi]
  unfold addE
  cases idealAdd va vb with
  | none => simp only [Option.map_none, Option.getD_none]; exact execLocal_add_core ha hb
  | some r => rfl

theorem exec_neg (hpc : t.pc ∉ Assumptions.swExp2Sites) {d a : Nat} {va : Value}
    (ha : t.regs a = some va) :
    execLocalA Assumptions.all L g t (.float { negI with dsts := [some d], srcs := [.reg a] }) =
      (negE va).map fun v => PTX.next (setReg t d v) := by
  rw [execA_neg hpc]
  have hl : FloatInstr.lane { negI with dsts := [some d], srcs := [.reg a] } =
      FloatInstr.lane negI := rfl
  unfold negE
  cases hxa : classify .f32 va with
  | error e => core_float
  | ok xa =>
  cases hlane : FloatInstr.lane negI [xa] with
  | none => core_float
  | some o => cases o <;> core_float

theorem exec_ex2 (hpc : t.pc ∉ Assumptions.swExp2Sites) {fz : Bool} {d a : Nat} {va : Value}
    (ha : t.regs a = some va) :
    execLocalA Assumptions.all L g t (.float { ex2I fz with dsts := [some d], srcs := [.reg a] }) =
      (ex2E fz va).map fun v => PTX.next (setReg t d v) := by
  rw [execA_ex2 hpc]
  have hI : execApproxExact t (.float { ex2I fz with dsts := [some d], srcs := [.reg a] }) =
      (ex2Val va).map (Except.map fun v => PTX.next (setReg t d v)) := by
    have hr : readFinite t .f32 (.reg a) = finiteVal .f32 va := by
      simp only [readFinite, finiteVal, V5.Domain.readERealOpnd_reg ha]
    simp only [execApproxExact, ex2Val, hr, bindRead_map']
    rcases finiteVal .f32 va with _ | (e | x)
    · rfl
    · rfl
    rfl
  rw [hI]
  have hl : FloatInstr.lane { ex2I fz with dsts := [some d], srcs := [.reg a] } =
      FloatInstr.lane (ex2I fz) := rfl
  unfold ex2E
  cases ex2Val va with
  | some r => rfl
  | none =>
    simp only [Option.map_none, Option.getD_none]
    cases hxa : classify .f32 va with
    | error e => core_float
    | ok xa =>
    cases hlane : FloatInstr.lane (ex2I fz) [xa] with
    | none => core_float
    | some o => cases o <;> core_float

theorem execLocal_add2_core {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    execLocal L g t (.float { add2I with dsts := [some d], srcs := [.reg a, .reg b] }) =
      (coreFloat add2I [va, vb]).map fun v => PTX.next (setReg t d v) := by
  have hl : FloatInstr.lane { add2I with dsts := [some d], srcs := [.reg a, .reg b] } =
      FloatInstr.lane add2I := rfl
  have h2 : List.range 2 = [0, 1] := rfl
  cases hxa : classify .f32 (splitValue 64 va).1 with
  | error e => core_float
  | ok xa =>
  cases hxb : classify .f32 (splitValue 64 vb).1 with
  | error e => core_float
  | ok xb =>
  cases hl0 : FloatInstr.lane add2I [xa, xb] with
  | none => core_float
  | some o =>
  cases hya : classify .f32 (splitValue 64 va).2 with
  | error e => core_float
  | ok ya =>
  cases hyb : classify .f32 (splitValue 64 vb).2 with
  | error e => core_float
  | ok yb =>
  cases hl1 : FloatInstr.lane add2I [ya, yb] with
  | none => core_float
  | some o' => cases o <;> cases o' <;> core_float

theorem exec_add2 (hpc : t.pc ∉ Assumptions.swExp2Sites) {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    execLocalA Assumptions.all L g t
        (.float { add2I with dsts := [some d], srcs := [.reg a, .reg b] }) =
      (add2E va vb).map fun v => PTX.next (setReg t d v) := by
  have hi : execIdealFloat L g t
      (.float { add2I with dsts := [some d], srcs := [.reg a, .reg b] }) =
      (idealAdd2 va vb).map (Except.map fun v => PTX.next (setReg t d v)) := by
    simp only [execIdealFloat, idealAdd2, readERealPair_reg_val (L := L) (g := g) ha,
      readERealPair_reg_val (L := L) (g := g) hb, bindRead_map']
    rcases pairRead va with _ | (e | ⟨x0, x1⟩)
    · rfl
    · rfl
    rcases pairRead vb with _ | (e | ⟨y0, y1⟩)
    · rfl
    · rfl
    simp only [bindRead]
    rcases addEReal x0 y0 with _ | r0 <;> rcases addEReal x1 y1 with _ | r1 <;> rfl
  rw [execA_ideal hpc (f := .addRnF32x2) (by simp [FloatForm.ofOp]) (by decide) rfl, hi]
  unfold add2E
  cases idealAdd2 va vb with
  | none => simp only [Option.map_none, Option.getD_none]; exact execLocal_add2_core ha hb
  | some r => rfl

/-- `fma.rn.f32x2 d, a, b, c`. -/
abbrev fma2Op (d a b c : Nat) : Op :=
  .float { fma2I with dsts := [some d], srcs := [.reg a, .reg b, .reg c] }

theorem execLocal_fma2_core {d a b c : Nat} {va vb vc : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) (hc : t.regs c = some vc) :
    execLocal L g t (fma2Op d a b c) =
      (coreFloat fma2I [va, vb, vc]).map fun v => PTX.next (setReg t d v) := by
  have hl : FloatInstr.lane { fma2I with dsts := [some d], srcs := [.reg a, .reg b, .reg c] } =
      FloatInstr.lane fma2I := rfl
  have h2 : List.range 2 = [0, 1] := rfl
  cases hxa : classify .f32 (splitValue 64 va).1 with
  | error e => core_float
  | ok xa =>
  cases hxb : classify .f32 (splitValue 64 vb).1 with
  | error e => core_float
  | ok xb =>
  cases hxc : classify .f32 (splitValue 64 vc).1 with
  | error e => core_float
  | ok xc =>
  cases hl0 : FloatInstr.lane fma2I [xa, xb, xc] with
  | none => core_float
  | some o =>
  cases hya : classify .f32 (splitValue 64 va).2 with
  | error e => core_float
  | ok ya =>
  cases hyb : classify .f32 (splitValue 64 vb).2 with
  | error e => core_float
  | ok yb =>
  cases hyc : classify .f32 (splitValue 64 vc).2 with
  | error e => core_float
  | ok yc =>
  cases hl1 : FloatInstr.lane fma2I [ya, yb, yc] with
  | none => core_float
  | some o' => cases o <;> cases o' <;> core_float

theorem exec_fma2 (hpc : t.pc ∉ Assumptions.swExp2Sites) {d a b c : Nat} {va vb vc : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) (hc : t.regs c = some vc) :
    execLocalA Assumptions.all L g t (fma2Op d a b c) =
      (fma2E va vb vc).map fun v => PTX.next (setReg t d v) := by
  have hi : execIdealFloat L g t (fma2Op d a b c) =
      (idealFma2 va vb vc).map (Except.map fun v => PTX.next (setReg t d v)) := by
    simp only [execIdealFloat, idealFma2, readERealPair_reg_val (L := L) (g := g) ha,
      readERealPair_reg_val (L := L) (g := g) hb, readERealPair_reg_val (L := L) (g := g) hc,
      bindRead_map']
    rcases pairRead va with _ | (e | ⟨x0, x1⟩)
    · rfl
    · rfl
    rcases pairRead vb with _ | (e | ⟨y0, y1⟩)
    · rfl
    · rfl
    rcases pairRead vc with _ | (e | ⟨z0, z1⟩)
    · rfl
    · rfl
    simp only [bindRead]
    rcases (mulEReal x0 y0).bind (addEReal · z0) with _ | r0 <;>
      rcases (mulEReal x1 y1).bind (addEReal · z1) with _ | r1 <;> rfl
  rw [execA_ideal hpc (f := .fmaRnF32x2) (by simp [FloatForm.ofOp]) (by decide) rfl, hi]
  unfold fma2E
  cases idealFma2 va vb vc with
  | none => simp only [Option.map_none, Option.getD_none]; exact execLocal_fma2_core ha hb hc
  | some r => rfl

theorem bindRead_map_bool {α : Type} (x : Option (Exec α)) (k : α → Option (Exec Bool))
    (F : Bool → TState) :
    (bindRead x k).map (Except.map F) = bindRead x fun a => (k a).map (Except.map F) := by
  rcases x with _ | (e | a) <;> rfl

/-- `setp.c.f32 p, a, 0f…` (ordered or unordered `c`). -/
theorem exec_setp (hpc : t.pc ∉ Assumptions.swExp2Sites) {c : FCmp} {cmp : Cmp}
    (hc : c = .ord cmp ∨ c = .unord cmp) {p a k : Nat} {va : Value} (ha : t.regs a = some va) :
    execLocalA Assumptions.all L g t
        (.float { setpI c with dsts := [some p], srcs := [.reg a, .f32imm k] }) =
      (setpE c va (.bits 32 (BitVec.ofNat 64 k))).map fun r => PTX.next (setReg t p (.pred r)) := by
  have hbase : fcmpBase c = some cmp := by rcases hc with rfl | rfl <;> rfl
  have hk : readERealOpnd t .f32 (.f32imm k) = readEReal .f32 (.bits 32 (BitVec.ofNat 64 k)) :=
    rfl
  have hi : execIdealFloat L g t
      (.float { setpI c with dsts := [some p], srcs := [.reg a, .f32imm k] }) =
      (idealSetp c va (.bits 32 (BitVec.ofNat 64 k))).map
        (Except.map fun r => PTX.next (setReg t p (.pred r))) := by
    rw [idealSetp, hbase]
    rcases hc with rfl | rfl <;>
    · simp only [execIdealFloat, V5.Domain.readERealOpnd_reg ha, hk, bindRead_map_bool]
      rcases readEReal .f32 va with _ | (e | x)
      · rfl
      · rfl
      rcases readEReal .f32 (.bits 32 (BitVec.ofNat 64 k)) with _ | (e | y) <;> rfl
  have hf : ∃ f, FloatForm.ofOp
      (.float { setpI c with dsts := [some p], srcs := [.reg a, .f32imm k] }) = some f ∧
      f ∈ Assumptions.arithScope.float := by
    rcases hc with rfl | rfl <;> simp only [FloatForm.ofOp] <;> split <;>
      simp_all [Assumptions.arithScope]
  obtain ⟨f, hf, hs⟩ := hf
  rw [execA_ideal hpc hf hs rfl, hi]
  have hl : FloatInstr.lane { setpI c with dsts := [some p], srcs := [.reg a, .f32imm k] } =
      FloatInstr.lane (setpI c) := rfl
  unfold setpE coreSetp
  cases idealSetp c va (.bits 32 (BitVec.ofNat 64 k)) with
  | some r => rfl
  | none =>
    simp only [Option.map_none, Option.getD_none]
    cases hxa : classify .f32 va with
    | error e => core_float
    | ok xa =>
    cases hxb : classify .f32 (.bits 32 (BitVec.ofNat 64 k)) with
    | error e => core_float
    | ok xb =>
    cases hlane : FloatInstr.lane (setpI c) [xa, xb] with
    | none => core_float
    | some o =>
      cases o with
      | pred r => core_float
      | val v => simp [FloatInstr.lane, FloatInstr.rule] at hlane

theorem execLocal_widen_core {d a : Nat} {va : Value} (ha : t.regs a = some va) :
    execLocal L g t (.cvt (widenC d a)) =
      (coreWiden va).map fun v => PTX.next (setReg t d v) := by
  have hr : (Op.cvt (widenC d a)).rule = some .threadCvt := by
    simp [Op.rule, CvtInstr.rule, CvtInstr.exact, CvtInstr.widens]
  have hc : widenElem (widenC d a) = widenElem (widenC 0 0) := rfl
  simp only [execLocal, hr]
  simp [execCvt, readCvtFloat, readReg, ha, coreWiden, hc, FType.fmt?]
  generalize classify .bf16 va = ca
  rcases ca with _ | xa
  · rfl
  simp only [bind, Except.bind, Except.map, Functor.map]
  generalize widenElem (widenC 0 0) (.f32) FloatFmt.f32.layout false xa = ya
  rcases ya with _ | ya <;> rfl

theorem exec_widen (hpc : t.pc ∉ Assumptions.swExp2Sites)
    (hs : Assumptions.biasWidenSites.contains t.pc = true) {d a : Nat} {va : Value}
    (ha : t.regs a = some va) :
    execLocalA Assumptions.all L g t (.cvt (widenC d a)) =
      (widenE va).map fun v => PTX.next (setReg t d v) := by
  rw [execA_cvt hpc rfl rfl]
  have hrf : readFinite t .bf16 (.reg a) = finiteVal .bf16 va := by
    simp only [readFinite, finiteVal, V5.Domain.readERealOpnd_reg ha]
  have hb : Assumptions.bf16Convert.localRule L g t (.cvt (widenC d a)) =
      bindRead (finiteVal .bf16 va) fun x =>
        some (pure (PTX.next (setReg t d (.float .f32 x)))) := by
    have hm : t.pc ∈ Assumptions.biasWidenSites := by simpa using hs
    simp [Assumptions.bf16Convert, Assumptions.biasWidenOperands, CvtInstr.plain, hm, hrf]
  rw [hb]
  unfold widenE
  rcases finiteVal .bf16 va with _ | (e | x)
  · exact execLocal_widen_core (L := L) (g := g) ha
  · rfl
  · rfl

theorem execLocal_cvtP_core {d a b : Nat} {va vb : Value} (ha : t.regs a = some va)
    (hb : t.regs b = some vb) :
    execLocal L g t (.cvt (cvtPC d a b)) =
      (coreCvtP va vb).map fun v => PTX.next (setReg t d v) := by
  have hr : (Op.cvt (cvtPC d a b)).rule = some .threadCvt := by
    simp [Op.rule, CvtInstr.rule, CvtInstr.exact]
  have hc : cvtNum (cvtPC d a b) = cvtNum (cvtPC 0 0 0) := rfl
  simp only [execLocal, hr]
  simp [execCvt, readCvtFloat, readReg, ha, hb, cvtScales, FType.layout?, FType.fmt?, cvtPack,
    CvtRnd.mode?, hc, coreCvtP]
  generalize classify .f32 va = ca
  generalize classify .f32 vb = cb
  rcases ca with _ | xa
  · rfl
  rcases cb with _ | xb
  · rfl
  simp only [bind, Except.bind, Except.map, Functor.map]
  generalize cvtNum (cvtPC 0 0 0) .bf16 FloatFmt.bf16.layout .rn false 1 xa = ya
  generalize cvtNum (cvtPC 0 0 0) .bf16 FloatFmt.bf16.layout .rn false 1 xb = yb
  rcases ya with _ | ya <;> rcases yb with _ | yb <;> rfl

theorem exec_cvtP (hpc : t.pc ∉ Assumptions.swExp2Sites)
    (hs : Assumptions.probPackSites.contains t.pc = true) {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    execLocalA Assumptions.all L g t (.cvt (cvtPC d a b)) =
      (cvtPE va vb).map fun v => PTX.next (setReg t d v) := by
  rw [execA_cvt hpc rfl rfl]
  have hra : readFinite t .f32 (.reg a) = finiteVal .f32 va := by
    simp only [readFinite, finiteVal, V5.Domain.readERealOpnd_reg ha]
  have hrb : readFinite t .f32 (.reg b) = finiteVal .f32 vb := by
    simp only [readFinite, finiteVal, V5.Domain.readERealOpnd_reg hb]
  have hB : Assumptions.bf16Convert.localRule L g t (.cvt (cvtPC d a b)) =
      bindRead (finiteVal .f32 va) fun x => bindRead (finiteVal .f32 vb) fun y =>
        some (pure (PTX.next (setReg t d (.pair (.float .bf16 y) (.float .bf16 x))))) := by
    have hm : t.pc ∈ Assumptions.probPackSites := by simpa using hs
    simp [Assumptions.bf16Convert, Assumptions.biasWidenOperands, Assumptions.probPackOperands,
      CvtInstr.plain, hm, hra, hrb]
  rw [hB]
  unfold cvtPE
  rcases finiteVal .f32 va with _ | (e | x)
  · exact execLocal_cvtP_core (L := L) (g := g) ha hb
  · rfl
  · simp only [bindRead]
    rcases finiteVal .f32 vb with _ | (e | y)
    · exact execLocal_cvtP_core (L := L) (g := g) ha hb
    · rfl
    · rfl

/-- **`mov.b32 d, 0f…`** writes the constant's bits. -/
theorem exec_movImm (hpc : t.pc ∉ Assumptions.swExp2Sites) {d b : Nat} :
    execLocalA Assumptions.all L g t (.move ⟨.scalar, .int .b 32, [some d], [.f32imm b]⟩) =
      .ok (PTX.next (setReg t d (.bits 32 (BitVec.ofNat 64 b)))) := by
  rw [execA_core hpc rfl]
  simp [execLocal_move (m := ⟨.scalar, .int .b 32, [some d], [.f32imm b]⟩) rfl, execMove,
    DType.width, readValue, readBits, Value.bytes, bind, Except.bind, pure, Except.pure]

/-- **`mov.b32 d, a`** copies a four-byte value and faults on any other. -/
theorem exec_mov (hpc : t.pc ∉ Assumptions.swExp2Sites) {d a : Nat} {va : Value}
    (ha : t.regs a = some va) :
    execLocalA Assumptions.all L g t (.move ⟨.scalar, .int .b 32, [some d], [.reg a]⟩) =
      if va.bytes = 4 then .ok (PTX.next (setReg t d va)) else .error .typeMismatch := by
  rw [execA_core hpc rfl]
  simp only [execLocal, Op.rule, MoveInstr.rule, execMove, readValue, readReg]
  by_cases h : va.bytes = 4 <;>
    simp [h, ha, DType.width, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw]

/-- **`mov.b64 d, {a, b}`** joins two four-byte values and faults on any other. -/
theorem exec_pack (hpc : t.pc ∉ Assumptions.swExp2Sites) {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    execLocalA Assumptions.all L g t (.move ⟨.pack, .int .b 64, [some d], [.reg a, .reg b]⟩) =
      if va.bytes = 4 ∧ vb.bytes = 4 then .ok (PTX.next (setReg t d (joinValue va vb)))
      else .error .typeMismatch := by
  rw [execA_core hpc rfl]
  simp only [execLocal, Op.rule, MoveInstr.rule, execMove, readValue, readReg]
  by_cases h : va.bytes = 4 ∧ vb.bytes = 4 <;>
    simp [h, ha, hb, DType.width, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw]

/-- **`mov.b64 {lo, hi}, a`** splits an eight-byte value of two four-byte halves. -/
theorem exec_unpack (hpc : t.pc ∉ Assumptions.swExp2Sites) {lo hi a : Nat} {va : Value}
    (ha : t.regs a = some va) :
    execLocalA Assumptions.all L g t (.move ⟨.unpack, .int .b 64, [some lo, some hi], [.reg a]⟩) =
      if va.bytes = 8 ∧ (splitValue 64 va).1.bytes = 4 ∧ (splitValue 64 va).2.bytes = 4 then
        .ok (PTX.next (setReg (setReg t lo (splitValue 64 va).1) hi (splitValue 64 va).2))
      else .error .typeMismatch := by
  rw [execA_core hpc rfl]
  simp only [execLocal_move (m := ⟨.unpack, .int .b 64, [some lo, some hi], [.reg a]⟩) rfl,
    execMove, DType.width, readValue, readReg, ha]
  by_cases h8 : va.bytes = 8 <;>
    by_cases h4 : (splitValue 64 va).1.bytes = 4 ∧ (splitValue 64 va).2.bytes = 4 <;>
    simp [h8, h4, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- **`mov.b64 {lo, _}, a`** keeps the low half of an eight-byte value of two four-byte halves. -/
theorem exec_unpackLo (hpc : t.pc ∉ Assumptions.swExp2Sites) {lo a : Nat} {va : Value}
    (ha : t.regs a = some va) :
    execLocalA Assumptions.all L g t (.move ⟨.unpack, .int .b 64, [some lo, none], [.reg a]⟩) =
      if va.bytes = 8 ∧ (splitValue 64 va).1.bytes = 4 ∧ (splitValue 64 va).2.bytes = 4 then
        .ok (PTX.next (setReg t lo (splitValue 64 va).1))
      else .error .typeMismatch := by
  rw [execA_core hpc rfl]
  simp only [execLocal_move (m := ⟨.unpack, .int .b 64, [some lo, none], [.reg a]⟩) rfl,
    execMove, DType.width, readValue, readReg, ha]
  by_cases h8 : va.bytes = 8 <;>
    by_cases h4 : (splitValue 64 va).1.bytes = 4 ∧ (splitValue 64 va).2.bytes = 4 <;>
    simp [h8, h4, setDst, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw]

/-- A register or `0f` operand reads as its value. -/
theorem readValue_sel {V : Nat → Value} {o : Opnd} (hk : isRegOrF32 o = true)
    (hr : ∀ r, o = .reg r → t.regs r = some (V r)) :
    readValue L g t 32 o = .ok (opndVal V o) := by
  cases o <;> simp only [isRegOrF32, Bool.false_eq_true] at hk
  · rename_i r
    simp [readValue, readReg, opndVal, hr r rfl, pure, Except.pure]
  · simp [readValue, readBits, opndVal, bind, Except.bind, pure, Except.pure]

/-- **`selp.f32 d, a, b, p`** on a predicate selects the operand's value. -/
theorem exec_selp (hpc : t.pc ∉ Assumptions.swExp2Sites) {V : Nat → Value} {d p : Nat}
    {a b : Opnd} {pick : Bool} (hp : t.regs p = some (.pred pick))
    (hk : isRegOrF32 (if pick then a else b) = true)
    (hr : ∀ r, (if pick then a else b) = .reg r → t.regs r = some (V r)) :
    execLocalA Assumptions.all L g t (.int ⟨.selp, .float .f32, false, [some d], [a, b, .reg p]⟩) =
      if (opndVal V (if pick then a else b)).bytes = 4 then
        .ok (PTX.next (setReg t d (opndVal V (if pick then a else b))))
      else .error .typeMismatch := by
  have hsel := readValue_sel (L := L) (g := g) hk hr
  rw [execA_core hpc rfl]
  simp only [execLocal_selp (i := ⟨.selp, .float .f32, false, [some d], [a, b, .reg p]⟩) rfl,
    execMove, DType.width, readReg, hp]
  simp only [bind, Except.bind, pure, Except.pure]
  rw [hsel]
  by_cases h4 : (opndVal V (if pick then a else b)).bytes = 4 <;>
    simp [h4, throw, throwThe, MonadExceptOf.throw]

/-- **`and.b32 d, a, k`** on bits. -/
theorem exec_andImm (hpc : t.pc ∉ Assumptions.swExp2Sites) {d a : Nat} {k : Int} {w : Nat}
    {x : BitVec 64} (ha : t.regs a = some (.bits w x)) :
    execLocalA Assumptions.all L g t (.int ⟨.and, .int .b 32, false, [some d], [.reg a, .imm k]⟩) =
      .ok (PTX.next (setReg t d
        (.bits 32 (truncBits 32 x &&& truncBits 32 (BitVec.ofInt 64 k))))) := by
  rw [execA_core hpc rfl]
  simp [execLocal_int (i := ⟨.and, .int .b 32, false, [some d], [.reg a, .imm k]⟩) rfl, execInt,
    DType.width, readBits, readReg, ha, bind, Except.bind, pure, Except.pure]

/-- **`setp.cmp.ty32 p, a, k`** on bits. -/
theorem exec_setpImm (hpc : t.pc ∉ Assumptions.swExp2Sites) {cmp : Cmp} {ty : IType} {p a : Nat}
    {k : Int} {w : Nat} {x : BitVec 64} (ha : t.regs a = some (.bits w x))
    (hrule : IntInstr.rule ⟨.setp cmp none, .int ty 32, false, [some p], [.reg a, .imm k]⟩ =
      some .threadInt) :
    execLocalA Assumptions.all L g t
        (.int ⟨.setp cmp none, .int ty 32, false, [some p], [.reg a, .imm k]⟩) =
      .ok (PTX.next (setReg t p (.pred (compare cmp ty 32 (truncBits 32 x)
        (truncBits 32 (BitVec.ofInt 64 k)))))) := by
  rw [execA_core hpc rfl]
  simp [execLocal_int hrule, execInt, DType.width, DType.kind?, readBits, readReg, ha, bind,
    Except.bind, pure, Except.pure]

theorem readBits_op {V : Nat → Value} {o : Opnd} (hb : bitsOpnd V o = true)
    (hr : ∀ r, o = .reg r → t.regs r = some (V r)) :
    readBits L g t 32 o = .ok (opBits V o) := by
  cases o <;> simp only [bitsOpnd, Bool.false_eq_true] at hb
  · rename_i r
    have h := hr r rfl
    generalize hv : V r = v at h hb
    cases v <;> simp only [isBits, Bool.false_eq_true] at hb
    simp [readBits, readReg, h, opBits, hv, bitsOf, bind, Except.bind, pure, Except.pure]
  · simp [readBits, opBits, pure, Except.pure]

theorem readValue_op {V : Nat → Value} {o : Opnd} (hb : bitsOpnd V o = true)
    (hr : ∀ r, o = .reg r → t.regs r = some (V r)) :
    ∃ w x, readValue L g t 32 o = .ok (.bits w x) := by
  cases o <;> simp only [bitsOpnd, Bool.false_eq_true] at hb
  · rename_i r
    have h := hr r rfl
    generalize hv : V r = v at h hb
    cases v <;> simp only [isBits, Bool.false_eq_true] at hb
    rename_i w x
    exact ⟨w, x, by simp [readValue, readReg, h, pure, Except.pure]⟩
  · rename_i k
    exact ⟨32, truncBits 32 (BitVec.ofInt 64 k), by
      simp [readValue, readBits, bind, Except.bind, pure, Except.pure]⟩

/-- **A two-operand integer instruction** on bits writes `ibinVal`. -/
theorem exec_ibin (hpc : t.pc ∉ Assumptions.swExp2Sites) {V : Nat → Value} {op : IntOp}
    {ty : IType} {d : Nat} {a b : Opnd} (hop : ibinOp op = true)
    (hrule : IntInstr.rule ⟨op, .int ty 32, false, [some d], [a, b]⟩ = some .threadInt)
    (hba : bitsOpnd V a = true) (hbb : bitsOpnd V b = true)
    (hra : ∀ r, a = .reg r → t.regs r = some (V r))
    (hrb : ∀ r, b = .reg r → t.regs r = some (V r)) :
    execLocalA Assumptions.all L g t (.int ⟨op, .int ty 32, false, [some d], [a, b]⟩) =
      .ok (PTX.next (setReg t d
        (.bits 32 (ibinVal op (ty == .s) (opBits V a) (opBits V b))))) := by
  rw [execA_core hpc rfl, execLocal_int hrule]
  have ha := readBits_op (L := L) (g := g) hba hra
  have hb := readBits_op (L := L) (g := g) hbb hrb
  obtain ⟨wa, xa, hva⟩ := readValue_op (L := L) (g := g) hba hra
  obtain ⟨wb, xb, hvb⟩ := readValue_op (L := L) (g := g) hbb hrb
  have hs : ((DType.int ty 32).kind? == some IType.s) = (ty == .s) := by
    cases ty <;> rfl
  cases op
  all_goals try (rename_i rl; cases rl)
  all_goals simp only [ibinOp, Bool.false_eq_true] at hop
  all_goals
    simp [execInt, ha, hb, hva, hvb, ibinVal, hs, DType.width, bind, Except.bind, pure,
      Except.pure]
  all_goals by_cases hty : ty = IType.s <;> simp [hty]

/-- **`mov.b32 d, k`** writes the constant's bits. -/
theorem exec_movI (hpc : t.pc ∉ Assumptions.swExp2Sites) {d : Nat} {k : Int} :
    execLocalA Assumptions.all L g t (.move ⟨.scalar, .int .b 32, [some d], [.imm k]⟩) =
      .ok (PTX.next (setReg t d (.bits 32 (truncBits 32 (BitVec.ofInt 64 k))))) := by
  rw [execA_core hpc rfl]
  simp [execLocal_move (m := ⟨.scalar, .int .b 32, [some d], [.imm k]⟩) rfl, execMove,
    DType.width, readValue, readBits, Value.bytes, bind, Except.bind, pure, Except.pure]

/-- **`mov.u32 d, %s`** of a special register of value `v`. -/
theorem exec_movS (hpc : t.pc ∉ Assumptions.swExp2Sites) {d v : Nat} {sr : SReg}
    (hw : sr.width ≠ 1) (hv : sregValue L g sr = some v) :
    execLocalA Assumptions.all L g t (.move ⟨.scalar, .int .u 32, [some d], [.sreg sr]⟩) =
      .ok (PTX.next (setReg t d (.bits 32 (truncBits 32 (BitVec.ofNat 64 v))))) := by
  rw [execA_core hpc rfl]
  simp [execLocal_move (m := ⟨.scalar, .int .u 32, [some d], [.sreg sr]⟩) rfl, execMove,
    DType.width, readValue, readBits, hw, hv, Value.bytes, bind, Except.bind, pure, Except.pure]

end Prim

/-! ### Items -/

/-- The site condition of an item: a conversion is at a site of its `bf16Convert` list. -/
@[expose] def Item.siteOk (pc : Nat) : Item → Bool
  | .widen .. => Assumptions.biasWidenSites.contains pc
  | .cvtP .. => Assumptions.probPackSites.contains pc
  | _ => true

/-- The premise of a `fn` item at `pc`: its outcome function is the local step. -/
@[expose] def Item.FnOk (L : Launch) (g pc : Nat) : Item → Prop
  | .fn op d srcs f => ∀ t : TState, t.pc = pc → ∀ W : Nat → Value,
      (∀ r ∈ srcs, t.regs r = some (W r)) →
      execLocalA Assumptions.all L g t op = (f (srcs.map W)).map fun v => PTX.next (setReg t d v)
  | .movS _ sr v => sregValue L g sr = some v
  | _ => True

theorem foldl_setReg_one (t : TState) (d : Nat) (v : Value) :
    [(d, v)].foldl (fun t p => setReg t p.1 p.2) t = setReg t d v := rfl

/-- **The local step of an item** is its outcome. -/
theorem Item.exec (it : Item) {op : Op} (hop : it.op? = some op) {V : Nat → Value} {t : TState}
    (hpc : t.pc ∉ Assumptions.swExp2Sites) (hs : it.siteOk t.pc = true)
    (hr : ∀ r ∈ it.reads, t.regs r = some (V r)) (hq : it.req V = true)
    (hfn : it.FnOk L g t.pc) :
    execLocalA Assumptions.all L g t op = (it.out V).map fun ws => postOf ws t := by
  cases it with
  | opq ws => cases hop
  | movImm d b =>
    cases hop; rw [exec_movImm hpc]; rfl
  | mov d a =>
    cases hop; rw [exec_mov hpc (hr a (by simp [Item.reads]))]
    simp only [Item.out]; split <;> rfl
  | pack d a b =>
    cases hop
    rw [exec_pack hpc (hr a (by simp [Item.reads])) (hr b (by simp [Item.reads]))]
    simp only [Item.out]; split <;> rfl
  | unpack lo hi a =>
    cases hop; rw [exec_unpack hpc (hr a (by simp [Item.reads]))]
    simp only [Item.out]; split <;> rfl
  | unpackLo lo a =>
    cases hop; rw [exec_unpackLo hpc (hr a (by simp [Item.reads]))]
    simp only [Item.out]; split <;> rfl
  | fma2 d a b c =>
    cases hop
    rw [exec_fma2 hpc (hr a (by simp [Item.reads])) (hr b (by simp [Item.reads]))
      (hr c (by simp [Item.reads])), Item.out, one_map]
  | add2 d a b =>
    cases hop
    rw [exec_add2 hpc (hr a (by simp [Item.reads])) (hr b (by simp [Item.reads])), Item.out,
      one_map]
  | ex2 fz d a =>
    cases hop; rw [exec_ex2 hpc (hr a (by simp [Item.reads])), Item.out, one_map]
  | cvtP d a b =>
    cases hop
    rw [exec_cvtP hpc hs (hr a (by simp [Item.reads])) (hr b (by simp [Item.reads])), Item.out,
      one_map]
  | widen d a =>
    cases hop; rw [exec_widen hpc hs (hr a (by simp [Item.reads])), Item.out, one_map]
  | mul d a b =>
    cases hop
    rw [exec_mul hpc (hr a (by simp [Item.reads])) (hr b (by simp [Item.reads])), Item.out,
      one_map]
  | sub d a b =>
    cases hop
    rw [exec_sub hpc (hr a (by simp [Item.reads])) (hr b (by simp [Item.reads])), Item.out,
      one_map]
  | add d a b =>
    cases hop
    rw [exec_add hpc (hr a (by simp [Item.reads])) (hr b (by simp [Item.reads])), Item.out,
      one_map]
  | neg d a =>
    cases hop; rw [exec_neg hpc (hr a (by simp [Item.reads])), Item.out, one_map]
  | max d a b c =>
    cases hop
    cases c with
    | none =>
      exact (exec_max2 hpc (hr a (by simp [Item.reads])) (hr b (by simp [Item.reads]))).trans
        (one_map _ _ _).symm
    | some c =>
      exact (exec_max3 hpc (hr a (by simp [Item.reads])) (hr b (by simp [Item.reads]))
        (hr c (by simp [Item.reads]))).trans (one_map _ _ _).symm
  | selp d a b p =>
    cases hop
    simp only [Item.req, Bool.and_eq_true] at hq
    obtain ⟨⟨hp, hka⟩, hkb⟩ := hq
    have hpr := hr p (by simp [Item.reads])
    generalize hv : V p = vp at hpr hp
    cases vp <;> simp only [isPred, Bool.false_eq_true] at hp
    rename_i pick
    have hk : isRegOrF32 (if pick then a else b) = true := by cases pick <;> simpa
    rw [exec_selp (V := V) (d := d) hpc hpr hk (fun r hr' => hr r (by
      cases pick <;> simp only [Bool.false_eq_true, ↓reduceIte] at hr' <;>
        simp [Item.reads, opndRegs, hr']))]
    simp only [Item.out, hv]
    split <;> split <;> rfl
  | setp c p a k =>
    cases hop
    simp only [Item.req, Option.isSome_iff_exists] at hq
    obtain ⟨cmp, hcmp⟩ := hq
    have hc : c = .ord cmp ∨ c = .unord cmp := by
      cases c <;> simp_all [fcmpBase]
    rw [exec_setp hpc hc (hr a (by simp [Item.reads]))]
    simp only [Item.out]
    cases setpE c (V a) (.bits 32 (BitVec.ofNat 64 k)) <;> rfl
  | andImm d a k =>
    cases hop
    have ha := hr a (by simp [Item.reads])
    simp only [Item.req] at hq
    generalize hv : V a = va at ha hq
    cases va <;> simp only [isBits, Bool.false_eq_true] at hq
    rw [exec_andImm hpc ha]
    simp [Item.out, hv, bitsOf, postOf, Except.map]
  | setpImm cmp ty p a k =>
    cases hop
    have ha := hr a (by simp [Item.reads])
    simp only [Item.req, Bool.and_eq_true, beq_iff_eq] at hq
    obtain ⟨hq, hrule⟩ := hq
    generalize hv : V a = va at ha hq
    cases va <;> simp only [isBits, Bool.false_eq_true] at hq
    rw [exec_setpImm hpc ha hrule]
    simp [Item.out, hv, bitsOf, postOf, Except.map]
  | ibin op ty d a b =>
    cases hop
    simp only [Item.req, Bool.and_eq_true, beq_iff_eq] at hq
    obtain ⟨⟨⟨hop', hba⟩, hbb⟩, hrule⟩ := hq
    rw [exec_ibin hpc hop' hrule hba hbb
      (fun r h => hr r (by subst h; simp [Item.reads, opndRegs]))
      (fun r h => hr r (by subst h; simp [Item.reads, opndRegs]))]
    rfl
  | movI d k =>
    cases hop; rw [exec_movI hpc]; rfl
  | movS d sr v =>
    cases hop
    simp only [Item.req, bne_iff_ne, ne_eq] at hq
    rw [exec_movS hpc hq hfn]
    rfl
  | fn op' d srcs f =>
    cases hop
    rw [hfn t rfl V (fun r hm => hr r hm)]
    simp only [Item.out, one_map]

/-! ## 3. Stretches -/

/-- **A stretch of local steps** from `pc` to `stop`: from every state at `pc` between
instructions (no fault) that holds `V r` at each register of `dom`, the local steps reach a state
at `stop` between instructions with no fault, keeping every register outside `W` and holding
`V' r` at each register of `dom'`; or the thread is dead. -/
@[expose] def StepsTo (L : Launch) (g pc stop : Nat) (dom : List Nat) (V : Nat → Value)
    (dom' W : List Nat) (V' : Nat → Value) : Prop :=
  ∀ t : TState, t.pc = pc → t.sub = 0 → t.acc = [] → t.fault = none →
    (∀ r ∈ dom, t.regs r = some (V r)) →
    (∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧ t'.pc = stop ∧
      t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧ (∀ r, r ∉ W → t'.regs r = t.regs r) ∧
      ∀ r ∈ dom', t'.regs r = some (V' r)) ∨
    Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t

namespace StepsTo

/-- No step. -/
theorem nil (pc : Nat) (dom : List Nat) (V : Nat → Value) :
    StepsTo L g pc pc dom V dom [] V :=
  fun t hpc hsub hacc hf hd => .inl ⟨t, .refl, hpc, hsub, hacc, hf, fun _ _ => rfl, hd⟩

/-- **Composition**. -/
theorem comp {pc mid stop : Nat} {dom dom₁ dom₂ W₁ W₂ : List Nat} {V V₁ V₂ : Nat → Value}
    (h₁ : StepsTo L g pc mid dom V dom₁ W₁ V₁) (h₂ : StepsTo L g mid stop dom₁ V₁ dom₂ W₂ V₂) :
    StepsTo L g pc stop dom V dom₂ (W₁ ++ W₂) V₂ := by
  intro t hpc hsub hacc hf hd
  rcases h₁ t hpc hsub hacc hf hd with ⟨t₁, hr₁, hpc₁, hsub₁, hacc₁, hf₁, hfr₁, hd₁⟩ | hdead
  · rcases h₂ t₁ hpc₁ hsub₁ hacc₁ hf₁ hd₁ with ⟨t₂, hr₂, hpc₂, hsub₂, hacc₂, hf₂, hfr₂, hd₂⟩ |
      hdead
    · refine .inl ⟨t₂, hr₁.trans hr₂, hpc₂, hsub₂, hacc₂, hf₂, fun r hr => ?_, hd₂⟩
      simp only [List.mem_append, not_or] at hr
      rw [hfr₂ r hr.2, hfr₁ r hr.1]
    · obtain ⟨u, f, hu, ho⟩ := hdead
      exact .inr ⟨u, f, hr₁.trans hu, ho⟩
  · exact .inr hdead

/-- A stretch from a smaller domain holds from a larger one. -/
theorem of_dom {pc stop : Nat} {dom₀ dom dom' W : List Nat} {V V' : Nat → Value}
    (h : StepsTo L g pc stop dom V dom' W V') (hs : ∀ r ∈ dom, r ∈ dom₀) :
    StepsTo L g pc stop dom₀ V dom' W V' :=
  fun t hpc hsub hacc hf hd => h t hpc hsub hacc hf fun r hr => hd r (hs r hr)

/-- A stretch to a smaller domain, with values that agree there and more written registers. -/
theorem weaken {pc stop : Nat} {dom dom' dom'' W W' : List Nat} {V V' V'' : Nat → Value}
    (h : StepsTo L g pc stop dom V dom' W V') (hd : ∀ r ∈ dom'', r ∈ dom' ∧ V' r = V'' r)
    (hW : ∀ r ∈ W, r ∈ W') : StepsTo L g pc stop dom V dom'' W' V'' := by
  intro t hpc hsub hacc hf hd₀
  rcases h t hpc hsub hacc hf hd₀ with ⟨t', hr, hpc', hsub', hacc', hf', hfr, hdom⟩ | hdead
  · exact .inl ⟨t', hr, hpc', hsub', hacc', hf', fun r hr' => hfr r fun hm => hr' (hW r hm),
      fun r hr' => by rw [hdom r (hd r hr').1, (hd r hr').2]⟩
  · exact .inr hdead

/-- Values that agree on the domain. -/
theorem congr {pc stop : Nat} {dom dom' W : List Nat} {V₀ V V' : Nat → Value}
    (h : StepsTo L g pc stop dom V dom' W V') (hV : ∀ r ∈ dom, V₀ r = V r) :
    StepsTo L g pc stop dom V₀ dom' W V' :=
  fun t hpc hsub hacc hf hd => h t hpc hsub hacc hf fun r hr => by rw [hd r hr, hV r hr]

end StepsTo

/-! ### Register writes -/

theorem foldl_setReg_regs (t : TState) : ∀ (l : List (Nat × Value)),
    (l.foldl (fun t p => setReg t p.1 p.2) t).regs =
      l.foldl (fun (R : Nat → Option Value) (p : Nat × Value) =>
        Function.update R p.1 (some p.2)) t.regs
  | [] => rfl
  | p :: l => by
    simp only [List.foldl_cons]
    rw [foldl_setReg_regs (setReg t p.1 p.2) l]
    rfl

theorem foldl_setReg_skel (t : TState) : ∀ (l : List (Nat × Value)),
    (l.foldl (fun t p => setReg t p.1 p.2) t).pc = t.pc ∧
      (l.foldl (fun t p => setReg t p.1 p.2) t).sub = t.sub ∧
      (l.foldl (fun t p => setReg t p.1 p.2) t).acc = t.acc ∧
      (l.foldl (fun t p => setReg t p.1 p.2) t).fault = t.fault
  | [] => ⟨rfl, rfl, rfl, rfl⟩
  | p :: l => by
    simp only [List.foldl_cons]
    exact foldl_setReg_skel (setReg t p.1 p.2) l

theorem foldl_update_some {R : Nat → Option Value} {V : Nat → Value} {r : Nat} :
    ∀ (l : List (Nat × Value)), R r = some (V r) →
      (l.foldl (fun (R : Nat → Option Value) (p : Nat × Value) =>
        Function.update R p.1 (some p.2)) R) r =
      some ((l.foldl (fun (V : Nat → Value) (p : Nat × Value) => Function.update V p.1 p.2) V) r)
  | [], h => h
  | p :: l, h => by
    simp only [List.foldl_cons]
    refine foldl_update_some l ?_
    by_cases hr : r = p.1
    · subst hr; simp
    · simp [Function.update_of_ne hr, h]

theorem foldl_update_other {R : Nat → Option Value} {r : Nat} :
    ∀ (l : List (Nat × Value)), r ∉ l.map Prod.fst →
      (l.foldl (fun (R : Nat → Option Value) (p : Nat × Value) =>
        Function.update R p.1 (some p.2)) R) r = R r
  | [], _ => rfl
  | p :: l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.foldl_cons]
    rw [foldl_update_other l h.2, Function.update_of_ne h.1]

theorem foldl_update_mem {R : Nat → Option Value} {V : Nat → Value} {r : Nat} :
    ∀ (l : List (Nat × Value)), r ∈ l.map Prod.fst →
      (l.foldl (fun (R : Nat → Option Value) (p : Nat × Value) =>
        Function.update R p.1 (some p.2)) R) r =
      some ((l.foldl (fun (V : Nat → Value) (p : Nat × Value) => Function.update V p.1 p.2) V) r)
  | [], h => by simp at h
  | p :: l, h => by
    simp only [List.foldl_cons]
    by_cases hl : r ∈ l.map Prod.fst
    · exact foldl_update_mem l hl
    · have hr : r = p.1 := by simpa [hl] using h
      subst hr
      refine foldl_update_some l ?_
      simp

theorem foldl_updateV_other {V : Nat → Value} {r : Nat} :
    ∀ (l : List (Nat × Value)), r ∉ l.map Prod.fst →
      (l.foldl (fun (V : Nat → Value) (p : Nat × Value) => Function.update V p.1 p.2) V) r = V r
  | [], _ => rfl
  | p :: l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.foldl_cons]
    rw [foldl_updateV_other l h.2, Function.update_of_ne h.1]

theorem one_keys {d : Nat} {E : Exec Value} {ws : List (Nat × Value)}
    (h : Item.one d E = .ok ws) : ws.map Prod.fst = [d] := by
  cases E with
  | error => cases h
  | ok v => cases h; rfl

theorem Item.out_keys {it : Item} {V : Nat → Value} {ws : List (Nat × Value)}
    (h : it.out V = .ok ws) (hne : ∀ ws, it ≠ .opq ws) : ws.map Prod.fst = it.writes := by
  cases it
  case opq ws' => exact absurd rfl (hne ws')
  case selp d a b p =>
    simp only [Item.out] at h
    revert h
    generalize V p = vp
    cases vp
    case pred pick =>
      intro h
      by_cases hb : (opndVal V (if pick then a else b)).bytes = 4
      · simp only [hb, ↓reduceIte, Except.ok.injEq] at h; subst h; rfl
      · simp only [hb, ↓reduceIte, reduceCtorEq] at h
    all_goals intro h; cases h
  all_goals first
    | exact one_keys h
    | (cases h; rfl)
    | (simp only [Item.out] at h
       split at h
       · cases h; rfl
       · cases h)
    | (simp only [Item.out] at h
       revert h
       generalize (setpE _ _ _) = E
       cases E <;> intro h <;> cases h
       rfl)

theorem one_vals {d : Nat} {E : Exec Value} {ws : List (Nat × Value)} (dflt : Value)
    (h : Item.one d E = .ok ws) : [(d, okVal dflt E)] = ws := by
  cases E with
  | error => cases h
  | ok v => cases h; rfl

theorem Item.vals_of_ok {it : Item} {V : Nat → Value} {ws : List (Nat × Value)}
    (h : it.out V = .ok ws) : it.vals V = ws := by
  cases it
  case selp d a b p =>
    simp only [Item.out] at h
    simp only [Item.vals]
    revert h
    generalize V p = vp
    cases vp
    case pred pick =>
      intro h
      by_cases hb : (opndVal V (if pick then a else b)).bytes = 4
      · simp only [hb, ↓reduceIte, Except.ok.injEq] at h; subst h; cases pick <;> rfl
      · simp only [hb, ↓reduceIte, reduceCtorEq] at h
    all_goals intro h; cases h
  case setp c p a k =>
    simp only [Item.out] at h
    simp only [Item.vals]
    revert h
    generalize (setpE _ _ _) = E
    cases E <;> intro h <;> cases h
    rfl
  all_goals first
    | exact one_vals _ h
    | (cases h; rfl)
    | (simp only [Item.out] at h
       split at h
       · cases h; rfl
       · cases h)

/-- **One value item** as a one-step stretch. -/
theorem item_steps {code : Nat → Option Instr}
    (hcode : ∀ pc ins, code pc = some ins → kernel.code[pc]? = some ins) {pc : Nat} {op : Op}
    {it : Item} (hop : it.op? = some op) (hc : code pc = some ⟨none, op⟩)
    (hl : op.isLocal = true) (hpc : pc ∉ Assumptions.swExp2Sites) (hs : it.siteOk pc = true)
    {dom : List Nat} (hrd : ∀ r ∈ it.reads, r ∈ dom) {V : Nat → Value} (hq : it.req V = true)
    (hfn : it.FnOk L g pc) (hne : ∀ ws, it ≠ .opq ws) :
    StepsTo L g pc (pc + 1) dom V (it.dom dom) it.writes (it.upd V) := by
  intro t htp hsub hacc hf hd
  have hk := hcode pc _ hc
  subst htp
  have he := Item.exec it hop (L := L) (g := g) (V := V) hpc hs (fun r hr => hd r (hrd r hr)) hq
    hfn
  have hstep := V5.Step.localStep_or_dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) hk
    rfl
    hf hl
  rw [he] at hstep
  cases hout : it.out V with
  | error f => rw [hout] at hstep; exact .inr hstep
  | ok ws =>
    rw [hout] at hstep
    have hkeys := Item.out_keys hout hne
    have hvals := Item.vals_of_ok hout
    obtain ⟨h1, h2, h3, h4⟩ := foldl_setReg_skel t ws
    have hdom : it.dom dom = it.writes ++ dom := by
      cases it <;> first | rfl | exact absurd rfl (hne _)
    refine .inl ⟨postOf ws t, .single hstep, by simp [postOf, PTX.next, h1], by
      simp [postOf, PTX.next, h2, hsub], by simp [postOf, PTX.next, h3, hacc], by
      simp [postOf, PTX.next, h4, hf], fun r hr => ?_, fun r hr => ?_⟩
    · simp only [postOf, PTX.next]
      rw [foldl_setReg_regs]
      exact foldl_update_other ws (by rw [hkeys]; exact hr)
    · simp only [postOf, PTX.next]
      rw [foldl_setReg_regs, Item.upd, hvals]
      by_cases hw : r ∈ ws.map Prod.fst
      · exact foldl_update_mem ws hw
      · rw [hdom] at hr
        have hr' : r ∈ dom := by
          rcases List.mem_append.mp hr with h | h
          · rw [← hkeys] at h; exact absurd h hw
          · exact h
        rw [foldl_update_other ws hw, foldl_updateV_other ws hw]
        exact hd r hr'

/-- An instruction is no branch. -/
@[expose] def noBr : Op → Bool
  | .bra .. | .brx .. => false
  | _ => true

/-- **One opaque item** as a one-step stretch. -/
theorem opq_steps {code : Nat → Option Instr}
    (hcode : ∀ pc ins, code pc = some ins → kernel.code[pc]? = some ins) {pc : Nat} {op : Op}
    (hc : code pc = some ⟨none, op⟩) (hl : op.isLocal = true)
    (hcore : Assumptions.coreOp op = true) (hb : noBr op = true)
    (hpc : pc ∉ Assumptions.swExp2Sites) {ws : List Nat}
    (hw : ∀ r ∈ PTX.Proof.writesRegs op, r ∈ ws) {dom : List Nat} {V : Nat → Value} :
    StepsTo L g pc (pc + 1) dom V ((Item.opq ws).dom dom) ws V := by
  intro t htp hsub hacc hf hd
  have hk := hcode pc _ hc
  subst htp
  have hstep := V5.Step.localStep_or_dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) hk
    rfl
    hf hl
  rw [execA_core hpc hcore] at hstep
  cases he : execLocal L g t op with
  | error f => rw [he] at hstep; exact .inr hstep
  | ok t1 =>
    rw [he] at hstep
    have hfr := PTX.Proof.execLocal_frame he
    have hpc1 : t1.pc = t.pc + 1 := by
      rcases hfr.pc with h | h
      · rw [h]; cases op <;> simp_all [noBr, PTX.Proof.nextPc]
      · cases op <;> simp_all [noBr, PTX.Proof.BrxTarget]
    refine .inl ⟨t1, .single hstep, hpc1, hfr.sub.trans hsub, hfr.acc.trans hacc,
      hfr.fault.trans hf, fun r hr => hfr.regs r fun hm => hr (hw r hm), fun r hr => ?_⟩
    simp only [Item.dom, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
      List.contains_eq_mem, decide_eq_false_iff_not] at hr
    rw [hfr.regs r fun hm => hr.2 (hw r hm)]
    exact hd r hr.1

/-! ### Runs of items -/

/-- The instruction at a code position is `op` (unguarded), decided per family. -/
@[expose] def instrB : Option Instr → Op → Bool
  | some ⟨none, .float f⟩, .float f' => decide (f = f')
  | some ⟨none, .move m⟩, .move m' => decide (m = m')
  | some ⟨none, .int i⟩, .int i' => decide (i = i')
  | some ⟨none, .cvt c⟩, .cvt c' => decide (c = c')
  | some ⟨none, .mem c⟩, .mem c' => decide (c = c')
  | _, _ => false

theorem instrB_eq {i : Option Instr} {op : Op} (h : instrB i op = true) :
    i = some ⟨none, op⟩ := by
  unfold instrB at h
  split at h <;> simp_all

/-- The decided side conditions of an item at `pc` with the registers `dm` held: no software
`exp2` site, its reads held, its conversion site, and its instruction at `pc` (an opaque one: an
unguarded local Core instruction, no branch, writing only registers of its list). -/
@[expose] def itemOk (code : Nat → Option Instr) (pc : Nat) (dm : List Nat) (it : Item) : Bool :=
  !Assumptions.swExp2Sites.contains pc && it.reads.all (fun r => dm.contains r) &&
    it.siteOk pc &&
    match it with
    | .opq ws => match code pc with
      | some ⟨none, op⟩ => Assumptions.coreOp op && op.isLocal && noBr op &&
          (PTX.Proof.writesRegs op).all ws.contains
      | _ => false
    | it => match it.op? with
      | some op => instrB (code pc) op && op.isLocal
      | none => false

/-- The decided side conditions of a run. -/
@[expose] def runOk (code : Nat → Option Instr) : Nat → List Nat → List Item → Bool
  | _, _, [] => true
  | pc, dm, it :: its => itemOk code pc dm it && runOk code (pc + 1) (it.dom dm) its

/-- The premises of the `fn` items of a run. -/
@[expose] def RunFn (L : Launch) (g : Nat) : Nat → List Item → Prop
  | _, [] => True
  | pc, it :: its => it.FnOk L g pc ∧ RunFn L g (pc + 1) its

theorem upd_opq (V : Nat → Value) (ws : List Nat) : (Item.opq ws).upd V = V := rfl

/-- **One item** of a run as a one-step stretch. -/
theorem itemOk_steps {code : Nat → Option Instr}
    (hcode : ∀ pc ins, code pc = some ins → kernel.code[pc]? = some ins) {pc : Nat}
    {dom : List Nat} {it : Item} (hok : itemOk code pc dom it = true) {V : Nat → Value}
    (hq : it.req V = true) (hfn : it.FnOk L g pc) :
    StepsTo L g pc (pc + 1) dom V (it.dom dom) it.writes (it.upd V) := by
  cases it
  case opq ws =>
    simp only [itemOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
      List.contains_eq_mem, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hpc, -⟩, -⟩, hm⟩ := hok
    have hpc' : pc ∉ Assumptions.swExp2Sites := by simpa using hpc
    split at hm
    · rename_i op hc
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem,
        decide_eq_true_eq] at hm
      obtain ⟨⟨⟨hcore, hl⟩, hb⟩, hw⟩ := hm
      exact opq_steps hcode hc hl hcore hb hpc' hw
    · cases hm
  all_goals
    simp only [itemOk, Item.op?, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
      List.contains_eq_mem, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hpc, hrd⟩, hs⟩, hm, hl⟩ := hok
    have hpc' : pc ∉ Assumptions.swExp2Sites := by simpa using hpc
    exact item_steps hcode rfl (instrB_eq hm) hl hpc' hs hrd hq hfn (fun ws h => by cases h)

theorem run_steps {code : Nat → Option Instr}
    (hcode : ∀ pc ins, code pc = some ins → kernel.code[pc]? = some ins) :
    ∀ (items : List Item) (pc : Nat) (dom : List Nat) (V : Nat → Value),
      runOk code pc dom items = true → runReq V items = true → RunFn L g pc items →
      StepsTo L g pc (pc + items.length) dom V (runDom dom items) (runW items) (runV V items)
  | [], pc, dom, V, _, _, _ => StepsTo.nil pc dom V
  | it :: its, pc, dom, V, hok, hq, hfn => by
    simp only [runOk, runReq, Bool.and_eq_true] at hok hq
    have h₁ := itemOk_steps (L := L) (g := g) hcode hok.1 hq.1 hfn.1
    have h₂ := run_steps hcode its (pc + 1) (it.dom dom) (it.upd V) hok.2 hq.2 hfn.2
    have h := StepsTo.comp h₁ h₂
    rw [show pc + 1 + its.length = pc + (it :: its).length by simp; omega] at h
    exact h

/-- No item of the run is a `fn` item. -/
@[expose] def noFn : List Item → Bool
  | [] => true
  | .fn .. :: _ => false
  | .movS .. :: _ => false
  | _ :: its => noFn its

theorem runFn_of_noFn : ∀ (pc : Nat) (items : List Item), noFn items = true → RunFn L g pc items
  | _, [], _ => trivial
  | pc, it :: its, h => by
    cases it <;> simp only [noFn, Bool.false_eq_true] at h
    all_goals exact ⟨trivial, runFn_of_noFn (pc + 1) its h⟩

/-- The item's requirement holds on any values (no selection, comparison or integer item). -/
@[expose] def reqFree : Item → Bool
  | .selp .. | .setp .. | .andImm .. | .setpImm .. | .ibin .. | .movS .. => false
  | _ => true

theorem runReq_of_free (V : Nat → Value) : ∀ (items : List Item),
    items.all reqFree = true → runReq V items = true
  | [], _ => rfl
  | it :: its, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have h1 : it.req V = true := by cases it <;> simp_all [reqFree, Item.req]
    simp only [runReq, h1, runReq_of_free _ its h.2, Bool.and_self]

/-! ### Software `exp2` instances -/

theorem segRule_all {t : TState} {m : SegMatch CuteSlot}
    (hs : Assumptions.swExp2Sites.contains t.pc = true) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hm : cuteExp2.matchAt kernel t.pc = some m) :
    (Assumptions.all.findSome? fun a => a.segmentRule L g t) =
      some (Assumptions.execSwExp2 m t) := by
  have hsw : Assumptions.swExp2.segmentRule L g t = some (Assumptions.execSwExp2 m t) := by
    have hm' : t.pc ∈ Assumptions.swExp2Sites := by simpa using hs
    simp [Assumptions.swExp2, Assumption.segmentExact, hm', hsub, hacc, hm]
  simp only [Assumptions.all, Assumptions.numeric, List.cons_append, List.findSome?_cons]
  rw [hsw]
  rfl

/-- The lane outputs of an instance, as `execSwExp2` collects them. -/
theorem sw_outs {m : SegMatch CuteSlot} {t : TState} {V : Nat → Value} :
    ∀ (io : List (CuteSlot × CuteSlot)), (∀ p ∈ io, t.regs (segReg m p.1) = some (V (segReg m p.1)))
      → ∀ outs, io.mapM (m := Except Fault) (fun p => do
          let v ← readReg t ((m.reg.lookup p.1).getD 0)
          let w ← Assumptions.swExp2Lane v
          pure ((m.reg.lookup p.2).getD 0, Value.float .f32 w)) = .ok outs →
        outs = io.map fun p => (segReg m p.2, .float .f32 (swLane (V (segReg m p.1))))
  | [], _, outs, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | p :: io, hr, outs, h => by
    have hp := hr p (by simp)
    simp only [List.mapM_cons, readReg, hp] at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases hl : Assumptions.swExp2Lane (V ((m.reg.lookup p.1).getD 0)) with
    | error f => rw [hl] at h; cases h
    | ok w =>
      rw [hl] at h
      simp only at h
      generalize hR : List.mapM (m := Except Fault) _ io = R at h
      cases R with
      | error f => cases h
      | ok rest =>
        simp only [Except.ok.injEq] at h
        subst h
        rw [sw_outs io (fun q hq => hr q (by simp [hq])) rest (by rw [← hR]; rfl)]
        simp [swLane, hl, segReg]

theorem foldlF_other {α : Type} {R : Nat → Option Value} {r : Nat} {k : α → Nat}
    {val : α → Option Value} : ∀ (l : List α), r ∉ l.map k →
      (l.foldl (fun rs x => Function.update rs (k x) (val x)) R) r = R r
  | [], _ => rfl
  | p :: l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.foldl_cons]
    rw [foldlF_other l h.2, Function.update_of_ne h.1]

theorem foldlF_mem {α : Type} {R : Nat → Option Value} {k : α → Nat}
    {val : α → Option Value} : ∀ (l : List α), (l.map k).Nodup → ∀ x ∈ l,
      (l.foldl (fun rs x => Function.update rs (k x) (val x)) R) (k x) = val x
  | [], _, _, h => by cases h
  | p :: l, hn, x, hx => by
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [foldlF_other l hn.1]; simp
    · exact foldlF_mem l hn.2 x hx

theorem lookup_map_mem {α : Type} {k : α → Nat} {w : α → Value} :
    ∀ (l : List α), (l.map k).Nodup → ∀ x ∈ l,
      (l.map fun x => (k x, w x)).lookup (k x) = some (w x)
  | [], _, _, h => by cases h
  | p :: l, hn, x, hx => by
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.map_cons, List.lookup_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · have hne : k x ≠ k p := fun h => hn.1 (h ▸ List.mem_map_of_mem hx)
      have hb : (k x == k p) = false := by simpa using hne
      rw [hb]
      exact lookup_map_mem l hn.2 x hx

theorem lookup_map_none {α : Type} {k : α → Nat} {w : α → Value} {r : Nat} :
    ∀ (l : List α), r ∉ l.map k → (l.map fun x => (k x, w x)).lookup r = none
  | [], _ => rfl
  | p :: l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hb : (r == k p) = false := by simpa using h.1
    simp only [List.map_cons, List.lookup_cons, hb]
    exact lookup_map_none l h.2

theorem lookup_append_none {l₁ l₂ : List (Nat × Value)} {r : Nat} (h : l₁.lookup r = none) :
    (l₁ ++ l₂).lookup r = l₂.lookup r := by
  induction l₁ with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨k, w⟩ := p
    simp only [List.cons_append, List.lookup] at h ⊢
    cases hb : (r == k) <;> simp only [hb] at h ⊢
    · exact ih h
    · cases h

theorem lookup_append_some {l₁ l₂ : List (Nat × Value)} {r : Nat} {v : Value}
    (h : l₁.lookup r = some v) : (l₁ ++ l₂).lookup r = some v := by
  induction l₁ with
  | nil => cases h
  | cons p l ih =>
    obtain ⟨k, w⟩ := p
    simp only [List.cons_append, List.lookup] at h ⊢
    cases hb : (r == k) <;> simp only [hb] at h ⊢
    · exact ih h
    · exact h

/-- **A software `exp2` instance** as a stretch: one local step to the instance's end with the
lane outputs and the constants of a defining shape. -/
theorem sw_steps {code : Nat → Option Instr}
    (hcode : ∀ pc ins, code pc = some ins → kernel.code[pc]? = some ins) {pc : Nat} {op : Op}
    (hc : code pc = some ⟨none, op⟩) (hl : op.isLocal = true)
    (hs : Assumptions.swExp2Sites.contains pc = true) {m : SegMatch CuteSlot}
    (hm : cuteExp2.matchAt kernel pc = some m) {dom : List Nat}
    (hin : ∀ p ∈ m.shape.io, segReg m p.1 ∈ dom)
    (hno : (m.shape.io.map fun p => segReg m p.2).Nodup)
    (hnc : (m.shape.consts.map fun p => segReg m p.1).Nodup) {V : Nat → Value} :
    StepsTo L g pc m.stop dom V ((Piece.sw m).dom dom) (segW m) (valueEx V (segVals m V)) := by
  intro t htp hsub hacc hf hd
  have hk := hcode pc _ hc
  subst htp
  have hseg := segRule_all (L := L) (g := g) hs hsub hacc hm
  cases he : Assumptions.execSwExp2 m t with
  | error f =>
    rw [he] at hseg
    exact .inr (V5.Step.segStep_or_dead (K := kernel) (A := Assumptions.all) (L := L) (g := g)
      hk rfl hf hl hseg)
  | ok u =>
    rw [he] at hseg
    have hstep := V5.Step.segStep_or_dead (K := kernel) (A := Assumptions.all) (L := L)
      (g := g) hk rfl hf hl hseg
    unfold Assumptions.execSwExp2 at he
    simp only [bind, Except.bind, pure, Except.pure] at he
    split at he
    all_goals try cases he
    generalize hO : List.mapM (m := Except Fault) _ m.shape.io = O at he
    rcases O with f | outs
    · cases he
    have houts := hO
    simp only [Except.ok.injEq] at he
    subst he
    have hout := sw_outs m.shape.io (fun p hp => hd _ (hin p hp)) outs houts
    subst hout
    refine .inl ⟨_, .single hstep, rfl, rfl, rfl, hf, fun r hr => ?_, fun r hr => ?_⟩
    · simp only [segW, segKeys, List.mem_append, not_or] at hr
      obtain ⟨⟨h1, h2⟩, h3⟩ := hr
      simp only
      rw [List.foldl_map]
      refine (foldlF_other (k := fun p : CuteSlot × CuteSlot => segReg m p.2)
        (val := fun p => some (Value.float .f32 (swLane (V (segReg m p.1))))) _ h1).trans ?_
      have hw := foldlF_other (R := t.regs) (k := segReg m) (val := fun _ => none) _ h3
      split
      · rename_i hdef
        refine (foldlF_other (k := fun p : CuteSlot × Value => segReg m p.1)
          (val := fun p => some p.2) _ (by simpa [hdef] using h2)).trans hw
      · exact hw
    · have hsk : ∀ x ∈ m.shape.io, ((m.shape.io.map fun io =>
          (segReg m io.2, Value.float .f32 (swLane (V (segReg m io.1)))))).lookup (segReg m x.2) =
          some (.float .f32 (swLane (V (segReg m x.1)))) :=
        fun x hx => lookup_map_mem (k := fun io : CuteSlot × CuteSlot => segReg m io.2)
          (w := fun io => Value.float .f32 (swLane (V (segReg m io.1)))) _ hno x hx
      simp only
      rw [List.foldl_map]
      simp only [Piece.dom, segKeys, List.mem_append, List.mem_map, List.mem_filter] at hr
      by_cases hio : r ∈ m.shape.io.map fun p => segReg m p.2
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hio
        rw [foldlF_mem (k := fun p : CuteSlot × CuteSlot => segReg m p.2)
          (val := fun p => some (Value.float .f32 (swLane (V (segReg m p.1))))) _ hno x hx]
        simp only [valueEx, segVals, lookup_append_some (hsk x hx), Option.getD_some]
      · rw [foldlF_other (k := fun p : CuteSlot × CuteSlot => segReg m p.2)
          (val := fun p => some (Value.float .f32 (swLane (V (segReg m p.1))))) _ hio]
        have hl0 := lookup_map_none (k := fun io : CuteSlot × CuteSlot => segReg m io.2)
          (w := fun io => Value.float .f32 (swLane (V (segReg m io.1)))) _ hio
        simp only [valueEx, segVals, lookup_append_none hl0]
        by_cases hcs : m.shape.defines = true ∧ r ∈ m.shape.consts.map fun p => segReg m p.1
        · obtain ⟨hdef, hcr⟩ := hcs
          obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hcr
          simp only [hdef, ↓reduceIte]
          rw [foldlF_mem (k := fun p : CuteSlot × Value => segReg m p.1)
            (val := fun p => some p.2) _ hnc c hcm,
            lookup_map_mem (k := fun p : CuteSlot × Value => segReg m p.1) (w := Prod.snd) _ hnc
              c hcm]
          rfl
        · have hdom : r ∈ dom ∧ r ∉ segW m := by
            rcases hr with ((⟨x, hx, rfl⟩ | hr) | ⟨hr1, hr2⟩)
            · exact absurd (List.mem_map_of_mem (f := fun p => segReg m p.2) hx) hio
            · split at hr
              · rename_i hdef; exact absurd ⟨hdef, hr⟩ hcs
              · cases hr
            · exact ⟨hr1, by simpa using hr2⟩
          simp only [segW, segKeys, List.mem_append, not_or] at hdom
          obtain ⟨hdm, ⟨-, h2⟩, h3⟩ := hdom
          have hw := foldlF_other (R := t.regs) (k := segReg m) (val := fun _ => none) _ h3
          split
          · rename_i hdef
            have hnc' : r ∉ m.shape.consts.map fun p => segReg m p.1 := fun h => hcs ⟨hdef, h⟩
            rw [foldlF_other (k := fun p : CuteSlot × Value => segReg m p.1)
              (val := fun p => some p.2) _ hnc', hw,
              lookup_map_none (k := fun p : CuteSlot × Value => segReg m p.1) (w := Prod.snd) _
                hnc']
            exact hd r hdm
          · rw [hw]
            simp only [List.lookup]
            exact hd r hdm


/-- The software exponent sites match their certified instances. -/
theorem swMatch_6059 : cuteExp2.matchAt kernel 6059 = some m6059 := by kernel_rfl
theorem swMatch_6091 : cuteExp2.matchAt kernel 6091 = some m6091 := by kernel_rfl
theorem swMatch_6131 : cuteExp2.matchAt kernel 6131 = some m6131 := by kernel_rfl
theorem swMatch_6153 : cuteExp2.matchAt kernel 6153 = some m6153 := by kernel_rfl
theorem swMatch_6193 : cuteExp2.matchAt kernel 6193 = some m6193 := by kernel_rfl
theorem swMatch_6215 : cuteExp2.matchAt kernel 6215 = some m6215 := by kernel_rfl
theorem swMatch_6255 : cuteExp2.matchAt kernel 6255 = some m6255 := by kernel_rfl
theorem swMatch_6277 : cuteExp2.matchAt kernel 6277 = some m6277 := by kernel_rfl
theorem swMatch_7090 : cuteExp2.matchAt kernel 7090 = some m7090 := by kernel_rfl
theorem swMatch_7121 : cuteExp2.matchAt kernel 7121 = some m7121 := by kernel_rfl
theorem swMatch_7154 : cuteExp2.matchAt kernel 7154 = some m7154 := by kernel_rfl
theorem swMatch_7175 : cuteExp2.matchAt kernel 7175 = some m7175 := by kernel_rfl
theorem swMatch_7232 : cuteExp2.matchAt kernel 7232 = some m7232 := by kernel_rfl
theorem swMatch_7253 : cuteExp2.matchAt kernel 7253 = some m7253 := by kernel_rfl
theorem swMatch_7286 : cuteExp2.matchAt kernel 7286 = some m7286 := by kernel_rfl
theorem swMatch_7307 : cuteExp2.matchAt kernel 7307 = some m7307 := by kernel_rfl

/-! ### Branches -/

/-- **An unconditional branch** as a stretch to its target. -/
theorem jump_steps {code : Nat → Option Instr}
    (hcode : ∀ pc ins, code pc = some ins → kernel.code[pc]? = some ins) {pc tgt : Nat}
    {uni : Bool} (hc : code pc = some ⟨none, .bra tgt uni⟩) (hpc : pc ∉ Assumptions.swExp2Sites)
    {dom : List Nat} {V : Nat → Value} : StepsTo L g pc tgt dom V dom [] V := by
  intro t htp hsub hacc hf hd
  have hk := hcode pc _ hc
  subst htp
  have hstep := V5.Step.localStep_or_dead (K := kernel) (A := Assumptions.all) (L := L) (g := g)
    hk rfl hf rfl
  rw [execA_core hpc rfl, V5.Cert.execLocal_bra] at hstep
  exact .inl ⟨_, .single hstep, rfl, hsub, hacc, hf, fun _ _ => rfl, hd⟩

/-- **A guarded branch**: both continuations reach `stop` with the same values. -/
theorem branch_steps {code : Nat → Option Instr}
    (hcode : ∀ pc ins, code pc = some ins → kernel.code[pc]? = some ins) {pc tgt stop p : Nat}
    {neg uni : Bool} (hc : code pc = some ⟨some (p, neg), .bra tgt uni⟩)
    (hpc : pc ∉ Assumptions.swExp2Sites) {dom dom' W : List Nat} {V V' : Nat → Value}
    (hfall : StepsTo L g (pc + 1) stop dom V dom' W V')
    (htake : StepsTo L g tgt stop dom V dom' W V') : StepsTo L g pc stop dom V dom' W V' := by
  intro t htp hsub hacc hf hd
  have hk := hcode pc _ hc
  subst htp
  cases hg : guardHolds t (some (p, neg)) with
  | error f =>
    exact .inr (Machine.dead_of_ub (f := f) (by simp [out, hf, hk, hg]))
  | ok b =>
    cases b with
    | false =>
      have ht : Tau kernel Assumptions.all L g t (skip t) := by
        simp [Tau, out, hf, hk, hg]
      rcases hfall (skip t) rfl rfl rfl hf hd with ⟨t', hr, h1, h2, h3, h4, h5, h6⟩ | hdead
      · exact .inl ⟨t', .head ht hr, h1, h2, h3, h4, fun r hr' => (h5 r hr').trans rfl, h6⟩
      · obtain ⟨u, f, hu, ho⟩ := hdead
        exact .inr ⟨u, f, .head ht hu, ho⟩
    | true =>
      have ht : Tau kernel Assumptions.all L g t { t with pc := tgt } := by
        simp only [Tau, out, hf, hk, hg]
        simp [execA_core hpc (op := .bra tgt uni) rfl, V5.Cert.execLocal_bra, Op.isLocal, pure,
          Except.pure, hf]
      rcases htake { t with pc := tgt } rfl hsub hacc hf hd with
        ⟨t', hr, h1, h2, h3, h4, h5, h6⟩ | hdead
      · exact .inl ⟨t', .head ht hr, h1, h2, h3, h4, h5, h6⟩
      · obtain ⟨u, f, hu, ho⟩ := hdead
        exact .inr ⟨u, f, .head ht hu, ho⟩

/-! ### Chains of pieces -/

/-- The decided facts of a software `exp2` instance of a chain. -/
@[expose] def swOk (code : Nat → Option Instr) (pc : Nat) (dm : List Nat)
    (m : SegMatch CuteSlot) : Bool :=
  (match code pc with
    | some ⟨none, op⟩ => op.isLocal
    | _ => false) &&
  Assumptions.swExp2Sites.contains pc && m.shape.io.all (fun p => dm.contains (segReg m p.1)) &&
  decide (m.shape.io.map fun p => segReg m p.2).Nodup &&
  decide (m.shape.consts.map fun p => segReg m p.1).Nodup

/-- The decided facts of a jump of a chain. -/
@[expose] def jumpOk (code : Nat → Option Instr) (pc tgt : Nat) : Bool :=
  !Assumptions.swExp2Sites.contains pc &&
  match code pc with
  | some ⟨none, .bra tgt' _⟩ => tgt' == tgt
  | _ => false

/-- The decided facts of a known-guard branch of a chain. -/
@[expose] def brOk (code : Nat → Option Instr) (pc p : Nat) (neg : Bool) (tgt : Nat)
    (dm : List Nat) : Bool :=
  !Assumptions.swExp2Sites.contains pc && dm.contains p &&
  match code pc with
  | some ⟨some (p', neg'), .bra tgt' _⟩ => p' == p && neg' == neg && tgt' == tgt
  | _ => false

/-- **A guarded branch whose guard holds a known predicate**: one step to the taken side. -/
theorem br_steps {code : Nat → Option Instr}
    (hcode : ∀ pc ins, code pc = some ins → kernel.code[pc]? = some ins) {pc p tgt : Nat}
    {neg uni taken : Bool} (hc : code pc = some ⟨some (p, neg), .bra tgt uni⟩)
    (hpc : pc ∉ Assumptions.swExp2Sites) {dom : List Nat} (hp : p ∈ dom) {V : Nat → Value}
    (hv : V p = .pred (taken != neg)) :
    StepsTo L g pc (if taken then tgt else pc + 1) dom V dom [] V := by
  intro t htp hsub hacc hf hd
  have hk := hcode pc _ hc
  subst htp
  have hg : guardHolds t (some (p, neg)) = .ok taken := by
    have := hd p hp
    rw [hv] at this
    cases taken <;> cases neg <;> simp [guardHolds, readReg, this, bind, Except.bind, pure,
      Except.pure]
  cases taken with
  | false =>
    have ht : Tau kernel Assumptions.all L g t (skip t) := by
      simp [Tau, out, hf, hk, hg]
    exact .inl ⟨skip t, .single ht, rfl, rfl, rfl, hf, fun _ _ => rfl, hd⟩
  | true =>
    have ht : Tau kernel Assumptions.all L g t { t with pc := tgt } := by
      simp only [Tau, out, hf, hk, hg]
      simp [execA_core hpc (op := .bra tgt uni) rfl, V5.Cert.execLocal_bra, Op.isLocal, pure,
        Except.pure, hf]
    exact .inl ⟨_, .single ht, rfl, hsub, hacc, hf, fun _ _ => rfl, hd⟩

/-- The premises of one piece. -/
@[expose] def PieceOk (code : Nat → Option Instr) (L : Launch) (g pc : Nat) (dm : List Nat)
    (V : Nat → Value) : Piece → Prop
  | .run items => runOk code pc dm items = true ∧ runReq V items = true ∧ RunFn L g pc items
  | .sw m => swOk code pc dm m = true ∧ cuteExp2.matchAt kernel pc = some m
  | .jump tgt => jumpOk code pc tgt = true
  | .br p neg tgt taken => brOk code pc p neg tgt dm = true ∧ V p = .pred (taken != neg)

/-- The premises of a chain: each piece's, from the end, domain and values before it. -/
@[expose] def ChainOk (code : Nat → Option Instr) (L : Launch) (g : Nat) :
    Nat → List Nat → (Nat → Value) → List Piece → Prop
  | _, _, _, [] => True
  | pc, dm, V, p :: ps => PieceOk code L g pc dm V p ∧ ChainOk code L g (p.stop pc) (p.dom dm)
      (p.apply V) ps

theorem piece_steps {code : Nat → Option Instr}
    (hcode : ∀ pc ins, code pc = some ins → kernel.code[pc]? = some ins) {pc : Nat}
    {dm : List Nat} {V : Nat → Value} {p : Piece} (h : PieceOk code L g pc dm V p) :
    StepsTo L g pc (p.stop pc) dm V (p.dom dm) p.writes (p.apply V) := by
  cases p with
  | run items => exact run_steps hcode items pc dm V h.1 h.2.1 h.2.2
  | sw m =>
    obtain ⟨hok, hm⟩ := h
    simp only [swOk, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem,
      decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hc, hs⟩, hin⟩, hno⟩, hnc⟩ := hok
    split at hc
    · rename_i op hcp
      exact sw_steps hcode hcp hc (by simpa using hs) hm hin hno hnc
    · cases hc
  | jump tgt =>
    simp only [PieceOk, jumpOk, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hpc, hc⟩ := h
    split at hc
    · rename_i tgt' uni hcp
      simp only [beq_iff_eq] at hc
      subst hc
      exact jump_steps hcode hcp (by simpa using hpc)
    · cases hc
  | br p neg tgt taken =>
    obtain ⟨hok, hv⟩ := h
    simp only [brOk, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_true_eq] at hok
    obtain ⟨⟨hpc, hp⟩, hc⟩ := hok
    split at hc
    · rename_i p' neg' tgt' uni hcp
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc
      exact br_steps hcode hcp (by simpa using hpc) hp hv
    · cases hc

/-- **A chain of pieces is a stretch.** -/
theorem chain_steps {code : Nat → Option Instr}
    (hcode : ∀ pc ins, code pc = some ins → kernel.code[pc]? = some ins) :
    ∀ (ps : List Piece) (pc : Nat) (dm : List Nat) (V : Nat → Value),
      ChainOk code L g pc dm V ps →
      StepsTo L g pc (chainStop pc ps) dm V (chainDom dm ps) (chainW ps) (chainV V ps)
  | [], pc, dm, V, _ => StepsTo.nil pc dm V
  | _ :: ps, _, _, _, ⟨h₁, h₂⟩ =>
    StepsTo.comp (piece_steps hcode h₁) (chain_steps hcode ps _ _ _ h₂)

/-! ## 4. The data step -/

/-- **A stretch to an event instruction** gives a predicate of its stop state at every state the
local steps reach that performs an event, or a dead thread. -/
theorem StepsTo.data {pc stop : Nat} {dom dom' W : List Nat} {V V' : Nat → Value}
    (h : StepsTo L g pc stop dom V dom' W V') {op : Op}
    (hstop : kernel.code[stop]? = some ⟨none, op⟩) (hloc : op.isLocal = false) {u : TState}
    (hpc : u.pc = pc) (hsub : u.sub = 0) (hacc : u.acc = []) (hf : u.fault = none)
    (hd : ∀ r ∈ dom, u.regs r = some (V r)) {P : TState → Prop}
    (hP : ∀ t', t'.pc = stop → t'.sub = 0 → t'.acc = [] → t'.fault = none →
      (∀ r, r ∉ W → t'.regs r = u.regs r) → (∀ r ∈ dom', t'.regs r = some (V' r)) → P t') :
    (∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
      Stops kernel Assumptions.all L g t' → P t') ∨
      Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
  rcases h u hpc hsub hacc hf hd with ⟨t'', hr, h1, h2, h3, h4, h5, h6⟩ | hdead
  · refine .inl fun t' hr' hs' => ?_
    have hs'' : Stops kernel Assumptions.all L g t'' :=
      ⟨eventTmpl Assumptions.all L g t'' op,
        by simp [out, h4, h1, hstop, guardHolds, pure, Except.pure, hloc]⟩
    rw [stop_unique hr' hr hs' hs'']
    exact hP t'' h1 h2 h3 h4 h5 h6
  · exact .inr hdead

end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftOps


/-! # Runs depend only on the registers they read

`runV` from two value functions that agree on the held registers agrees on the registers held
after the run (`runV_congr`): a closed-form check can restart from a shallow function at a cut. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open PTX

noncomputable section

theorem opndVal_congr {V V' : Nat → Value} {o : Opnd} (h : ∀ r ∈ opndRegs o, V r = V' r) :
    opndVal V o = opndVal V' o := by
  cases o <;> simp_all [opndVal, opndRegs]

theorem opBits_congr {V V' : Nat → Value} {o : Opnd} (h : ∀ r ∈ opndRegs o, V r = V' r) :
    opBits V o = opBits V' o := by
  cases o <;> simp_all [opBits, opndRegs]

theorem Item.vals_congr {it : Item} {V V' : Nat → Value} (h : ∀ r ∈ it.reads, V r = V' r) :
    it.vals V = it.vals V' := by
  cases it <;> simp only [Item.reads, List.mem_cons, List.mem_append, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq] at h <;> simp only [Item.vals]
  all_goals try simp only [h]
  case max d a b c =>
    obtain ⟨-, -, hc⟩ := h
    rw [List.map_congr_left hc]
  case selp d a b p =>
    obtain ⟨-, hab⟩ := h
    rw [opndVal_congr (fun r hr => hab r (.inl hr)),
      opndVal_congr (fun r hr => hab r (.inr hr))]
  case ibin op ty d a b =>
    rw [opBits_congr (fun r hr => h r (.inl hr)), opBits_congr (fun r hr => h r (.inr hr))]
  case fn op d srcs f =>
    rw [List.map_congr_left h]

theorem foldl_upd_congr : ∀ (ws : List (Nat × Value)) (V V' : Nat → Value) (r : Nat),
    (r ∉ ws.map Prod.fst → V r = V' r) →
    ws.foldl (fun (V : Nat → Value) (p : Nat × Value) => Function.update V p.1 p.2) V r =
      ws.foldl (fun (V : Nat → Value) (p : Nat × Value) => Function.update V p.1 p.2) V' r
  | [], _, _, _, h => h (by simp)
  | w :: ws, V, V', r, h => by
    simp only [List.foldl_cons]
    refine foldl_upd_congr ws _ _ r fun hr => ?_
    by_cases hw : r = w.1
    · subst hw; simp
    · rw [Function.update_of_ne hw, Function.update_of_ne hw]
      exact h (by simp [hr, hw])

theorem Item.vals_keys (it : Item) (V : Nat → Value) (h : ∀ ws, it ≠ .opq ws) :
    (it.vals V).map Prod.fst = it.writes := by
  cases it <;> first | rfl | exact absurd rfl (h _)

theorem upd_congr {it : Item} {V V' : Nat → Value} {dm : List Nat}
    (hr : ∀ r ∈ it.reads, r ∈ dm) (h : ∀ r ∈ dm, V r = V' r) :
    ∀ r ∈ it.dom dm, it.upd V r = it.upd V' r := by
  have hv := Item.vals_congr (it := it) fun r hr' => h r (hr r hr')
  intro r hr'
  cases it
  case opq ws =>
    simp only [Item.dom, List.mem_filter] at hr'
    exact h r hr'.1
  all_goals
    unfold Item.upd
    rw [hv]
    refine foldl_upd_congr _ _ _ r fun hn => h r ?_
    rw [Item.vals_keys _ _ (fun _ h => by cases h)] at hn
    simp_all [Item.dom, Item.writes]

theorem runV_congr {code : Nat → Option Instr} : ∀ (items : List Item) (pc : Nat)
    (dm : List Nat) (V V' : Nat → Value), runOk code pc dm items = true →
    (∀ r ∈ dm, V r = V' r) → ∀ r ∈ runDom dm items, runV V items r = runV V' items r
  | [], _, _, _, _, _, h => h
  | it :: its, pc, dm, V, V', hok, h => by
    simp only [runOk, Bool.and_eq_true] at hok
    have hrd : ∀ r ∈ it.reads, r ∈ dm := by
      have := hok.1
      simp only [itemOk, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem,
        decide_eq_true_eq] at this
      exact this.1.1.2
    exact runV_congr its (pc + 1) _ _ _ hok.2 (upd_congr hrd h)

theorem runV_append (V : Nat → Value) (a b : List Item) :
    runV V (a ++ b) = runV (runV V a) b := by
  induction a generalizing V with
  | nil => rfl
  | cons it its ih => exact ih _

end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftOps

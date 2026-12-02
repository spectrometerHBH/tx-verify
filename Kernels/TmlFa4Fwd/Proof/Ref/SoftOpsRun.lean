-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.SoftOps
public import Kernels.TmlFa4Fwd.Assumptions.Transparency
public import Lemmas.Register.RegisterFrame
public import Lemmas.Isa.Rule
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

/-- The software `exp2` sites match their instances (`m<pc>`). -/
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


/-! # The first softmax round's tracked registers (`TrkStep`) -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section
set_option maxRecDepth 8192

namespace RoundFirst

/-! ## Shard lookup -/

private def sAtX (pc : Nat) : Option Instr :=
  if Shard6.basePc ≤ pc then shardInstr Shard6.shardCode Shard6.basePc pc
  else if Shard5.basePc ≤ pc then shardInstr Shard5.shardCode Shard5.basePc pc
  else if Shard4.basePc ≤ pc then shardInstr Shard4.shardCode Shard4.basePc pc
  else shardInstr Shard3.shardCode Shard3.basePc pc

private theorem sAtX_kernel : ∀ pc ins, sAtX pc = some ins → kernel.code[pc]? = some ins := by
  intro pc ins h
  unfold sAtX at h
  split_ifs at h
  · exact shard_code Shard6.shardCode_ok h
  · exact shard_code Shard5.shardCode_ok h
  · exact shard_code Shard4.shardCode_ok h
  · exact shard_code Shard3.shardCode_ok h

/-! ## Event continuations -/

private theorem fires_barArrive_cont {L : Launch} {g pc : Nat} {idOp nOp : Opnd} {al : Bool}
    {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.barArrive idOp nOp al)) e (some u)) :
    u = PTX.next t := by
  simp only [eventTmpl, barTmpl] at hf
  cases h1 : readBits L g t 32 idOp with
  | error f => rw [h1] at hf; dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
  | ok id =>
    rw [h1] at hf; dsimp only at hf
    split_ifs at hf
    · dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
    · cases h2 : readBits L g t 32 nOp with
      | error f => rw [h2] at hf; dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
      | ok n =>
        rw [h2] at hf; dsimp only at hf
        split_ifs at hf
        · dsimp only [Fires] at hf; exact Option.some.inj hf.2
        · dsimp only [Fires] at hf; exact Option.some.inj hf.2
        · dsimp only [Fires] at hf; exact absurd hf.2 (by simp)

private theorem tcTmpl_st_shape {L : Launch} {g ta : Nat} {ss : List Opnd} {sh : TcShape}
    {t : TState} :
    (∃ a vals, tcTmpl L g t (.tcSt ta ss sh) = .tc (.st a vals sh) (PTX.next t)) ∨
    ∃ f, tcTmpl L g t (.tcSt ta ss sh) = .ub f := by
  cases sh <;> simp only [tcTmpl, ofExec, bind, Except.bind, pure, Except.pure] <;>
    (split_ifs <;> try (exact .inr ⟨_, rfl⟩)) <;>
    (cases readBits L g t 32 (.reg ta) with
     | error _ => exact .inr ⟨_, rfl⟩
     | ok a =>
       dsimp only; split_ifs <;> try (exact .inr ⟨_, rfl⟩)
       cases ss.mapM (readValue L g t 32) with
       | error _ => exact .inr ⟨_, rfl⟩
       | ok vals =>
         dsimp only; split_ifs <;> first | exact .inl ⟨_, _, rfl⟩ | exact .inr ⟨_, rfl⟩)

private theorem fires_tcSt_cont {L : Launch} {g pc ta : Nat} {ss : List Opnd} {sh : TcShape}
    {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcSt ta ss sh)) e (some u)) :
    if Assumptions.all.any (·.tcStWaitLd t.pc) && t.sub == 0 then
      e = ⟨pc, .tc .waitLd⟩ ∧ u = { t with sub := 1 }
    else
      (∃ a vals, e = ⟨pc, .tc (.st a vals sh)⟩) ∧
        u = (if Assumptions.all.any (·.tcStWaitLd t.pc) then { PTX.next t with sub := 0 }
             else PTX.next t) := by
  have hbody := tcTmpl_st_shape (L := L) (g := g) (ta := ta) (ss := ss) (sh := sh) (t := t)
  simp only [eventTmpl, tcStTmpl] at hf
  split at hf
  · rename_i hwt
    split at hf
    · rename_i hsub0
      simp only [hwt, hsub0, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hf ⊢
      by_cases hb : L.block % 32 = 0
      · simp only [hb, ↓reduceIte, Fires] at hf; exact ⟨hf.1, Option.some.inj hf.2⟩
      · simp only [hb, ↓reduceIte, Fires] at hf; exact absurd hf.2 (by simp)
    · rename_i hsubne
      have hbeq : (t.sub == 0) = false := beq_false_of_ne hsubne
      simp only [hwt, hbeq, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have hbody' := tcTmpl_st_shape (L := L) (g := g) (ta := ta) (ss := ss) (sh := sh)
        (t := { t with sub := 0 })
      rcases hbody' with ⟨a, vals, h⟩ | ⟨f, h⟩
      · rw [h] at hf
        exact ⟨⟨a, vals, hf.1⟩, by simpa [hwt, PTX.next] using Option.some.inj hf.2⟩
      · rw [h] at hf; simp [Fires] at hf
  · rename_i hwn
    have hwf : Assumptions.all.any (·.tcStWaitLd t.pc) = false := Bool.eq_false_iff.mpr hwn
    simp only [hwf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rcases hbody with ⟨a, vals, h⟩ | ⟨f, h⟩
    · rw [h] at hf; exact ⟨⟨a, vals, hf.1⟩, Option.some.inj hf.2⟩
    · rw [h] at hf; simp [Fires] at hf

private theorem fires_widen_ub {pc tpc : Nat} {f : Fault} {e : Event} {u : TState}
    (hf : Fires pc (widenMbarScope Assumptions.all tpc (.ub f)) e (some u)) : False := by
  unfold widenMbarScope at hf
  split_ifs at hf <;> (dsimp only [Fires] at hf; exact absurd hf.2 (by simp))

private theorem fires_mbarArrive_cont {L : Launch} {g pc base : Nat} {off : Int}
    {tx count : Opnd} {cl rel : Bool} {sc : MbarScope} {st : Option Nat}
    {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.mbarArrive base off tx count cl rel sc st)) e (some u)) :
    u = PTX.next (mbarStateDest t st) := by
  simp only [eventTmpl, tmaTmpl, bind, Except.bind, pure, Except.pure, ofExec] at hf
  cases cl <;> simp only [↓reduceIte, Bool.false_eq_true] at hf
  · cases h1 : mbarLoc L g t base off with
    | error f => rw [h1] at hf; exact (fires_widen_ub hf).elim
    | ok m =>
      rw [h1] at hf
      cases h2 : readBits L g t 32 tx with
      | error f => rw [h2] at hf; exact (fires_widen_ub hf).elim
      | ok bt =>
        rw [h2] at hf
        cases h3 : readBits L g t 32 count with
        | error f => rw [h3] at hf; exact (fires_widen_ub hf).elim
        | ok bc =>
          rw [h3] at hf; dsimp only at hf; unfold widenMbarScope at hf
          cases rel <;> cases sc <;> split_ifs at hf <;>
            (dsimp only [Fires] at hf; exact Option.some.inj hf.2)
  · cases h1 : mbarClusterLoc L g t base off with
    | error f => rw [h1] at hf; exact (fires_widen_ub hf).elim
    | ok m =>
      rw [h1] at hf
      cases h2 : readBits L g t 32 tx with
      | error f => rw [h2] at hf; exact (fires_widen_ub hf).elim
      | ok bt =>
        rw [h2] at hf
        cases h3 : readBits L g t 32 count with
        | error f => rw [h3] at hf; exact (fires_widen_ub hf).elim
        | ok bc =>
          rw [h3] at hf; dsimp only at hf; unfold widenMbarScope at hf
          cases rel <;> cases sc <;> split_ifs at hf <;>
            (dsimp only [Fires] at hf; exact Option.some.inj hf.2)

private theorem fires_mbarWait_cont {L : Launch} {g pc p base : Nat} {off : Int}
    {par : Opnd} {acq : Bool} {sc : MbarScope} {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.mbarWait p base off par acq sc)) e (some u)) :
    ∃ m q ok acq' sc', e = ⟨pc, .wait m q ok acq' sc'⟩ ∧
      u = PTX.next (setReg t p (.pred ok)) := by
  simp only [eventTmpl, tmaTmpl, bind, Except.bind, pure, Except.pure, ofExec] at hf
  cases h1 : mbarLoc L g t base off with
  | error f => rw [h1] at hf; exact (fires_widen_ub hf).elim
  | ok m =>
    rw [h1] at hf
    cases h2 : readBits L g t 32 par with
    | error f => rw [h2] at hf; exact (fires_widen_ub hf).elim
    | ok bv =>
      rw [h2] at hf; dsimp only at hf
      unfold widenMbarScope at hf
      cases acq <;> cases sc <;> split_ifs at hf <;>
        (dsimp only [Fires] at hf; obtain ⟨ok, he, hu⟩ := hf
         exact ⟨_, _, ok, _, _, he, Option.some.inj hu⟩)

private theorem fires_barSyncN_cont {L : Launch} {g pc : Nat} {idOp nOp : Opnd} {al : Bool}
    {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.barSyncN idOp nOp al)) e (some u)) :
    u = PTX.next t := by
  simp only [eventTmpl, barTmpl] at hf
  cases h1 : readBits L g t 32 idOp with
  | error f => rw [h1] at hf; dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
  | ok id =>
    rw [h1] at hf; dsimp only at hf
    split_ifs at hf
    · dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
    · cases h2 : readBits L g t 32 nOp with
      | error f => rw [h2] at hf; dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
      | ok n =>
        rw [h2] at hf; dsimp only at hf
        split_ifs at hf
        · dsimp only [Fires] at hf; exact Option.some.inj hf.2
        · dsimp only [Fires] at hf; exact Option.some.inj hf.2
        · dsimp only [Fires] at hf; exact absurd hf.2 (by simp)

/-! ## Decided chains -/

/-- A chain of runs whose items need no value premise, and jumps, decided. -/
@[expose] def plainOkB (code : Nat → Option Instr) : Nat → List Nat → List Piece → Bool
  | _, _, [] => true
  | pc, dm, .run items :: ps => runOk code pc dm items && items.all reqFree && noFn items &&
      plainOkB code (pc + items.length) (runDom dm items) ps
  | pc, dm, .jump tgt :: ps => jumpOk code pc tgt && plainOkB code tgt dm ps
  | _, _, _ => false

theorem chainOk_of_plain {code : Nat → Option Instr} {L : Launch} {g : Nat} :
    ∀ (pc : Nat) (dm : List Nat) (V : Nat → Value) (ps : List Piece),
      plainOkB code pc dm ps = true → ChainOk code L g pc dm V ps
  | _, _, _, [], _ => trivial
  | pc, dm, V, .run items :: ps, h => by
    simp only [plainOkB, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    exact ⟨⟨h1, runReq_of_free V items h2, runFn_of_noFn pc items h3⟩,
      chainOk_of_plain _ _ _ ps h4⟩
  | pc, dm, V, .jump tgt :: ps, h => by
    simp only [plainOkB, Bool.and_eq_true] at h
    exact ⟨h.1, chainOk_of_plain _ _ _ ps h.2⟩
  | _, _, _, .sw _ :: _, h => by simp [plainOkB] at h
  | _, _, _, .br .. :: _, h => by simp [plainOkB] at h

/-! ## Generic tracked steps -/

/-- A state at an event instruction has no local step. -/
theorem rtg_stuck {L : Launch} {g : Nat} {u t' : TState} {op : Op}
    (hc : kernel.code[u.pc]? = some ⟨none, op⟩) (hl : op.isLocal = false)
    (hf : u.fault = none) (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t') :
    t' = u := by
  rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨x, hx, -⟩
  · rfl
  · exfalso
    unfold Tau out at hx
    simp [hf, hc, guardHolds, pure, Except.pure, hl] at hx

/-- An event instruction at `pc` (decided on the shards). -/
private theorem evAt {pc : Nat}
    (h : (sAtX pc).map (fun i => (i.guard.isNone, i.op.isLocal)) = some (true, false)) :
    ∃ op, kernel.code[pc]? = some ⟨none, op⟩ ∧ op.isLocal = false := by
  cases hs : sAtX pc with
  | none => rw [hs] at h; cases h
  | some ins =>
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨gd, op⟩ := ins
    simp only [Option.isNone_iff_eq_none] at h
    obtain ⟨rfl, hl⟩ := h
    exact ⟨op, sAtX_kernel _ _ hs, hl⟩

/-- **A tracked step without local steps**: the successor's tracked registers are tracked at
the source with the same values, and the post-event state is at an event instruction. -/
theorem trk_stay {p : Params} {L : Launch} {g : Nat} {d d' : D} {t u : TState} {op : Op}
    (hc : kernel.code[u.pc]? = some ⟨none, op⟩) (hl : op.isLocal = false)
    (hf : u.fault = none) (hreg : u.regs = t.regs) (ht : Trk p L g d t)
    (hsub : ∀ r ∈ trk d'.site,
      r ∈ trk d.site ∧ tbl p L g d'.site d'.v r = tbl p L g d.site d.v r) :
    ∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
      Stops kernel Assumptions.all L g t' → Trk p L g d' t' := by
  intro t' hr _ r hr'
  rw [rtg_stuck hc hl hf hr, hreg, (hsub r hr').2]
  exact ht r (hsub r hr').1

/-- **A tracked step along a decided chain** from the source's tracked registers. -/
private theorem trk_chain {p : Params} {L : Launch} {g : Nat} {d d' : D} {u : TState}
    {pc stop : Nat}
    {ps : List Piece} (hok : plainOkB sAtX pc (trk d.site) ps = true)
    (hstop : chainStop pc ps = stop)
    (hev : ∃ op, kernel.code[stop]? = some ⟨none, op⟩ ∧ op.isLocal = false)
    (hdom : (trk d'.site).all (chainDom (trk d.site) ps).contains = true)
    (htbl : ∀ r, tbl p L g d'.site d'.v r = chainV (tbl p L g d.site d.v) ps r)
    (hpc : u.pc = pc) (hsub : u.sub = 0) (hacc : u.acc = []) (hf : u.fault = none)
    (hd : ∀ r ∈ trk d.site, u.regs r = some (tbl p L g d.site d.v r)) :
    (∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
      Stops kernel Assumptions.all L g t' → Trk p L g d' t') ∨
      Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
  have hst := chain_steps (L := L) (g := g) sAtX_kernel ps pc (trk d.site)
    (tbl p L g d.site d.v) (chainOk_of_plain _ _ _ _ hok)
  rw [hstop] at hst
  obtain ⟨op, hop, hloc⟩ := hev
  exact hst.data hop hloc hpc hsub hacc hf hd (P := Trk p L g d')
    (fun t' _ _ _ _ _ hdm r hr => by
      rw [htbl]; exact hdm r (List.contains_iff_mem.mp (List.all_eq_true.mp hdom r hr)))

/-! ## The exponent stretch (`narr .first` to `pst .first 0`) -/

/-- The registers the exponent stretch starts from. -/
@[expose] def domNF : List Nat := trkNF ++ [7132]

private theorem fb_ok : plainOkB sAtX 4398 domNF pcsFB = true := by decide +kernel

private theorem fb_stop : chainStop 4398 pcsFB = 4826 := by decide +kernel

private theorem fb_dom : (trk (.pst .first 0)).all (chainDom domNF pcsFB).contains = true := by
  decide +kernel

private theorem nf_1230 : (trkNF.contains 1230) = false := by decide +kernel

private theorem dst3592 : dstAt 3592 = 7132 := by decide +kernel

private theorem vFA_7132 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vFA p L g v 7132 = w32 (paramW p.scaleLog2Bits) := by kernel_rfl

private theorem ev4826 :
    ∃ op, kernel.code[4826]? = some ⟨none, op⟩ ∧ op.isLocal = false := by
  have h : (sAtX 4826).map (fun i => (i.guard.isNone, i.op.isLocal)) = some (true, false) := by
    decide +kernel
  cases hs : sAtX 4826 with
  | none => rw [hs] at h; cases h
  | some ins =>
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨gd, op⟩ := ins
    simp only [Option.isNone_iff_eq_none] at h
    obtain ⟨rfl, hl⟩ := h
    exact ⟨op, sAtX_kernel _ _ hs, hl⟩

/-- **`narr .first`**: the exponent stretch `FB` to the first P store. -/
theorem trkStep_narrF {p : Params} {L : Launch} {g : Nat} (v : V) (k : Fin 4)
    (acc : List Value) : TrkStep p L g ⟨.narr .first, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_bar_5)
  obtain rfl := fires_barArrive_cont hf
  simp only [code, succ, dataTag, Control.succ, erase, Option.map_some, Option.some.injEq] at hn
  subst hn
  have hpc : t.pc = 4397 := hat.1.1
  rcases hi with ⟨hk, hacc0, -⟩ | hmid
  swap; · simp [Control.midOk, erase] at hmid
  have hsub : t.sub = 0 := by rw [hat.1.2.2.1]; simp only [erase] at hk ⊢; rw [hk]; rfl
  have hacc : t.acc = [] := by rw [hat.1.2.2.2.1]; exact hacc0
  have hsr := hat.1.2.2.2.2.2
  simp only [Control.SiteRegs] at hsr
  obtain ⟨-, -, -, hti, -⟩ := hsr
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h3592⟩ := hti
  have h7132 : t.regs 7132 = some (w32 (paramW p.scaleLog2Bits)) := by
    rw [← dst3592]; exact h3592 (by show 3592 < 4397; decide)
  have htrk := hat.2.2
  let V : Nat → Value := fun r => if r = 1230 then negS p else vFA p L g v r
  have hd : ∀ r ∈ domNF, (PTX.next t).regs r = some (V r) := by
    intro r hr
    simp only [domNF, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · have h1 : r ≠ 1230 := fun h => by
        subst h; have h2 := List.contains_iff_mem.mpr hr; rw [nf_1230] at h2; cases h2
      simp only [V, h1, ↓reduceIte]
      exact htrk r hr
    · simp only [V, show (7132 : Nat) ≠ 1230 by decide, ↓reduceIte, vFA_7132]
      exact h7132
  have hst := chain_steps (L := L) (g := g) sAtX_kernel pcsFB 4398 domNF V
    (chainOk_of_plain _ _ _ _ fb_ok)
  rw [fb_stop] at hst
  obtain ⟨op, hop, hloc⟩ := ev4826
  rcases hst.data (u := PTX.next t) hop hloc (show t.pc + 1 = 4398 by omega) hsub hacc
    hat.1.2.1 hd
    (P := Trk p L g ⟨.pst .first 0, v, 0, []⟩)
    (fun t' _ _ _ _ _ hdom r hr => hdom r (List.contains_iff_mem.mp
      (List.all_eq_true.mp fb_dom r hr))) with h | h
  · exact .inl fun t' hr hs _ => h t' hr hs
  · exact .inr h

/-! ## The P part of the first round -/

private theorem hook (pc : Nat) :
    Assumptions.all.any (·.tcStWaitLd pc) = Assumptions.delayedTmemSites.contains pc :=
  Assumptions.all_tcStWaitLd pc

private theorem fu1_ok : plainOkB sAtX 4827 (trk (.pst .first 0)) pcsFU1 = true := by
  decide +kernel
private theorem fu1_stop : chainStop 4827 pcsFU1 = 4835 := by decide +kernel
private theorem fu1_dom :
    (trk (.pst .first 1)).all (chainDom (trk (.pst .first 0)) pcsFU1).contains = true := by
  decide +kernel
private theorem fu2_ok : plainOkB sAtX 4836 (trk (.pst .first 1)) pcsFU2 = true := by
  decide +kernel
private theorem fu2_stop : chainStop 4836 pcsFU2 = 4844 := by decide +kernel
private theorem fu2_dom :
    (trk (.pst .first 2)).all (chainDom (trk (.pst .first 1)) pcsFU2).contains = true := by
  decide +kernel
private theorem fu3_ok : plainOkB sAtX 4848 (trk (.parr .first)) pcsFU3 = true := by
  decide +kernel
private theorem fu3_stop : chainStop 4848 pcsFU3 = 4856 := by decide +kernel
private theorem fu3_dom :
    (trk (.pst .first 3)).all (chainDom (trk (.parr .first)) pcsFU3).contains = true := by
  decide +kernel
private theorem ev4835 :
    ∃ op, kernel.code[4835]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAt (by decide +kernel)
private theorem ev4844 :
    ∃ op, kernel.code[4844]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAt (by decide +kernel)
private theorem ev4845 :
    ∃ op, kernel.code[4845]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAt (by decide +kernel)
private theorem ev4856 :
    ∃ op, kernel.code[4856]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAt (by decide +kernel)
private theorem ev4857 :
    ∃ op, kernel.code[4857]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAt (by decide +kernel)
private theorem hk4826 : Assumptions.delayedTmemSites.contains 4826 = true := by decide +kernel
private theorem hk4835 : Assumptions.delayedTmemSites.contains 4835 = false := by decide +kernel
private theorem hk4844 : Assumptions.delayedTmemSites.contains 4844 = false := by decide +kernel
private theorem hk4856 : Assumptions.delayedTmemSites.contains 4856 = false := by decide +kernel

theorem liftCtl_mk (d : D) (s : Site) :
    liftCtl d (Control.D.mk' s d.v.ctl) = D.mk' s d.v := rfl

private theorem tbl_F1 {p : Params} {L : Launch} {g : Nat} (w : V) (r : Nat) :
    tbl p L g (.pst .first 1) w r = chainV (tbl p L g (.pst .first 0) w) pcsFU1 r := rfl
private theorem tbl_F2 {p : Params} {L : Launch} {g : Nat} (w : V) (r : Nat) :
    tbl p L g (.pst .first 2) w r = chainV (tbl p L g (.pst .first 1) w) pcsFU2 r := rfl
private theorem tbl_F3 {p : Params} {L : Launch} {g : Nat} (w : V) (r : Nat) :
    tbl p L g (.pst .first 3) w r = chainV (tbl p L g (.parr .first) w) pcsFU3 r := rfl

private theorem pstF0 {p : Params} {L : Launch} {g : Nat} (v : V) (k : Fin 4)
    (acc : List Value) : TrkStep p L g ⟨.pst .first 0, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_19)
  have hcont := fires_tcSt_cont hf
  have hpc : t.pc = 4826 := hat.1.1
  have hsub : t.sub = k.val := hat.1.2.2.1
  have hacc0 : acc = [] := by
    rcases hi with ⟨-, h, -⟩ | h
    · simpa [erase] using h
    · simp only [erase, Control.midOk] at h; exact h.2
  have hacc : t.acc = [] := by rw [hat.1.2.2.2.1]; exact hacc0
  rw [hpc, hook, hk4826] at hcont
  simp only [Bool.true_and, ↓reduceIte] at hcont
  simp only [code, succ, dataTag, Control.succ, erase] at hn
  by_cases hk : k = 0
  · subst hk
    simp only [hsub] at hcont
    obtain ⟨-, hu⟩ := hcont
    simp only [↓reduceIte, Option.map_some, Option.some.injEq] at hn
    subst hn
    obtain ⟨op, hop, hl⟩ := ev4826
    exact .inl fun t' hr hs _ => trk_stay (u := u) (t := t) (by rw [hu]; exact hop) hl
      (by rw [hu]; exact hat.1.2.1) (by rw [hu]) hat.2.2 (fun r hr => ⟨hr, rfl⟩) t' hr hs
  · have hk' : (t.sub == 0) = false := by
      rw [hsub]; exact beq_false_of_ne (fun h => hk (Fin.ext h))
    simp only [hk', Bool.false_eq_true, ↓reduceIte] at hcont
    obtain ⟨-, rfl⟩ := hcont
    simp only [hk, ↓reduceIte, Option.map_some, Option.some.injEq] at hn
    subst hn
    rw [liftCtl_mk ⟨.pst .first 0, v, k, acc⟩]
    rcases trk_chain (d := ⟨.pst .first 0, v, k, acc⟩) (d' := D.mk' (.pst .first 1) v)
      fu1_ok fu1_stop ev4835 fu1_dom (tbl_F1 v)
      (u := { PTX.next t with sub := 0 }) (by simp only [PTX.next]; omega) rfl
      (by simp only [PTX.next]; exact hacc) hat.1.2.1 (fun r hr => hat.2.2 r hr) with h | h
    · exact .inl fun t' hr hs _ => h t' hr hs
    · exact .inr h

private theorem pstF1 {p : Params} {L : Launch} {g : Nat} (v : V) (k : Fin 4)
    (acc : List Value) : TrkStep p L g ⟨.pst .first 1, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_20)
  have hcont := fires_tcSt_cont hf
  have hpc : t.pc = 4835 := hat.1.1
  have hm : ∀ k acc, Control.midOk (.pst .first 1) k acc = False := fun _ _ => rfl
  have hacc : t.acc = [] := by
    rw [hat.1.2.2.2.1]
    rcases hi with ⟨-, h, -⟩ | h
    · exact h
    · simp only [erase, hm] at h
  have hsub : t.sub = 0 := by
    rw [hat.1.2.2.1]
    rcases hi with ⟨h, -⟩ | h
    · simp only [erase] at h; rw [h]; rfl
    · simp only [erase, hm] at h
  rw [hpc, hook, hk4835] at hcont
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hcont
  obtain ⟨-, rfl⟩ := hcont
  simp only [code, succ, dataTag, Control.succ, erase, pstNext, Option.map_some,
    Option.some.injEq] at hn
  subst hn
  rw [liftCtl_mk ⟨.pst .first 1, v, k, acc⟩]
  rcases trk_chain (d := ⟨.pst .first 1, v, k, acc⟩) (d' := D.mk' (.pst .first 2) v)
    fu2_ok fu2_stop ev4844 fu2_dom (tbl_F2 v) (u := PTX.next t) (by simp only [PTX.next]; omega)
    hsub hacc hat.1.2.1 (fun r hr => hat.2.2 r hr) with h | h
  · exact .inl fun t' hr hs _ => h t' hr hs
  · exact .inr h

private theorem pstF23 {p : Params} {L : Launch} {g : Nat} (q : Fin 4) (hq : 2 ≤ q.val)
    (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.pst .first q, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  have hk : ∀ pc, Assumptions.delayedTmemSites.contains pc = false →
      (if Assumptions.all.any (·.tcStWaitLd pc) && t.sub == 0 then
        e = ⟨pc, .tc .waitLd⟩ ∧ u = { t with sub := 1 }
      else (∃ a vals, e = ⟨pc, .tc (.st a vals .s32x32b)⟩) ∧
        u = (if Assumptions.all.any (·.tcStWaitLd pc) then { PTX.next t with sub := 0 }
             else PTX.next t)) → u = PTX.next t := by
    intro pc h0 h
    rw [hook, h0] at h
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
    exact h.2
  have hq' : q = 2 ∨ q = 3 := by omega
  rcases hq' with rfl | rfl
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_21)
    have hcont := fires_tcSt_cont hf
    have hpc : t.pc = 4844 := hat.1.1
    rw [hpc] at hcont
    obtain rfl := hk _ hk4844 hcont
    simp only [code, succ, dataTag, Control.succ, erase, pstNext, Option.map_some,
      Option.some.injEq] at hn
    subst hn
    obtain ⟨op, hop, hl⟩ := ev4845
    rw [liftCtl_mk ⟨.pst .first 2, v, k, acc⟩]
    exact .inl fun t' hr hs _ => trk_stay (u := PTX.next t) (t := t)
      (d := ⟨.pst .first 2, v, k, acc⟩) (d' := D.mk' (.pwst .first 0) v)
      (by simp only [PTX.next, hpc]; exact hop) hl hat.1.2.1 rfl hat.2.2
      (fun r hr => ⟨List.mem_append_left _ hr, rfl⟩) t' hr hs
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_23)
    have hcont := fires_tcSt_cont hf
    have hpc : t.pc = 4856 := hat.1.1
    rw [hpc] at hcont
    obtain rfl := hk _ hk4856 hcont
    simp only [code, succ, dataTag, Control.succ, erase, pstNext, Option.map_some,
      Option.some.injEq] at hn
    subst hn
    obtain ⟨op, hop, hl⟩ := ev4857
    rw [liftCtl_mk ⟨.pst .first 3, v, k, acc⟩]
    exact .inl fun t' hr hs _ => trk_stay (u := PTX.next t) (t := t)
      (d := ⟨.pst .first 3, v, k, acc⟩) (d' := D.mk' (.pwst .first 1) v)
      (by simp only [PTX.next, hpc]; exact hop) hl hat.1.2.1 rfl hat.2.2
      (fun r hr => ⟨List.mem_append_left _ hr, rfl⟩) t' hr hs

private theorem pf_8186 : (trkPF.contains 8186) = false := by decide +kernel

private theorem parrF {p : Params} {L : Launch} {g : Nat} (v : V) (k : Fin 4)
    (acc : List Value) : TrkStep p L g ⟨.parr .first, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_mbarArrive_11)
  obtain rfl := fires_mbarArrive_cont hf
  have hpc : t.pc = 4847 := hat.1.1
  have hm : ∀ k acc, Control.midOk (.parr .first) k acc = False := fun _ _ => rfl
  have hacc : t.acc = [] := by
    rw [hat.1.2.2.2.1]
    rcases hi with ⟨-, h, -⟩ | h
    · exact h
    · simp only [erase, hm] at h
  have hsub : t.sub = 0 := by
    rw [hat.1.2.2.1]
    rcases hi with ⟨h, -⟩ | h
    · simp only [erase] at h; rw [h]; rfl
    · simp only [erase, hm] at h
  simp only [code, succ, dataTag, Control.succ, erase, Option.map_some,
    Option.some.injEq] at hn
  subst hn
  rw [liftCtl_mk ⟨.parr .first, v, k, acc⟩]
  have hd : ∀ r ∈ trk (Site.parr .first),
      (PTX.next (mbarStateDest t (some 8186))).regs r =
        some (tbl p L g (Site.parr .first) v r) := by
    intro r hr
    have hne : r ≠ 8186 := fun h => by
      subst h; have h2 := List.contains_iff_mem.mpr hr
      change trkPF.contains 8186 = true at h2
      rw [pf_8186] at h2; cases h2
    simp only [PTX.next, mbarStateDest]
    rw [Function.update_of_ne hne]
    exact hat.2.2 r hr
  rcases trk_chain (d := ⟨.parr .first, v, k, acc⟩) (d' := D.mk' (.pst .first 3) v)
    fu3_ok fu3_stop ev4856 fu3_dom (tbl_F3 v) (u := PTX.next (mbarStateDest t (some 8186)))
    (by simp only [PTX.next, mbarStateDest]; omega) hsub hacc hat.1.2.1 hd with h | h
  · exact .inl fun t' hr hs _ => h t' hr hs
  · exact .inr h

/-! ## Local runs with a predicate of their stop states -/

/-- The post-event conclusion of a tracked step: every stopped state the local steps reach
satisfies `P`, or the thread is dead. -/
abbrev Post (L : Launch) (g : Nat) (P : TState → Prop) (u : TState) : Prop :=
  (∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
    Stops kernel Assumptions.all L g t' → P t') ∨
    Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u

theorem post_tau {L : Launch} {g : Nat} {P : TState → Prop} {u x : TState}
    (h : Tau kernel Assumptions.all L g u x) (hx : Post L g P x) : Post L g P u := by
  rcases hx with hx | ⟨s, f, hs, ho⟩
  · refine .inl fun t' hr hs' => ?_
    rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨y, hy, hr'⟩
    · exact absurd h (not_tau_of_stops hs')
    · rw [tau_det hy h] at hr'
      exact hx t' hr' hs'
  · exact .inr ⟨s, f, .head h hs, ho⟩

/-- **A guarded branch with an unknown guard**: both sides give `P`. -/
theorem post_branch {L : Launch} {g pc tgt p : Nat} {neg uni : Bool}
    (hc : kernel.code[pc]? = some ⟨some (p, neg), .bra tgt uni⟩)
    (hpc : pc ∉ Assumptions.swExp2Sites) {u : TState} (hu : u.pc = pc) (hf : u.fault = none)
    {P : TState → Prop} (hfall : Post L g P (skip u)) (htake : Post L g P { u with pc := tgt }) :
    Post L g P u := by
  subst hu
  cases hg : guardHolds u (some (p, neg)) with
  | error f => exact .inr (Core.Machine.dead_of_ub (f := f) (by simp [out, hf, hc, hg]))
  | ok b =>
    cases b with
    | false => exact post_tau (by simp [Tau, out, hf, hc, hg]) hfall
    | true =>
      refine post_tau ?_ htake
      simp only [Tau, out, hf, hc, hg]
      simp [execA_core hpc (op := .bra tgt uni) rfl, V5.Cert.execLocal_bra, Op.isLocal, pure,
        Except.pure, hf]

/-- **A stretch followed by more local steps**. -/
theorem post_steps {L : Launch} {g pc mid : Nat} {dom dom' W : List Nat} {V V' : Nat → Value}
    (h : StepsTo L g pc mid dom V dom' W V') {u : TState} (hpc : u.pc = pc) (hsub : u.sub = 0)
    (hacc : u.acc = []) (hf : u.fault = none) (hd : ∀ r ∈ dom, u.regs r = some (V r))
    {P : TState → Prop}
    (hk : ∀ t1, Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t1 → t1.pc = mid →
      t1.sub = 0 → t1.acc = [] → t1.fault = none → (∀ r, r ∉ W → t1.regs r = u.regs r) →
      (∀ r ∈ dom', t1.regs r = some (V' r)) → Post L g P t1) : Post L g P u := by
  rcases h u hpc hsub hacc hf hd with ⟨t1, hr, h1, h2, h3, h4, h5, h6⟩ | hdead
  · rcases hk t1 hr h1 h2 h3 h4 h5 h6 with hk' | ⟨s, f, hs, ho⟩
    · refine .inl fun t' hr' hs' => hk' t' ?_ hs'
      rcases rtg_tau_total hr hr' with h | h
      · exact h
      · rcases Relation.ReflTransGen.cases_head h with rfl | ⟨y, hy, -⟩
        · exact .refl
        · exact absurd hy (not_tau_of_stops hs')
    · exact .inr ⟨s, f, hr.trans hs, ho⟩
  · exact .inr hdead

/-! ## The maximum stretch (`bsync false`, `barr false` to `narr .first`) -/

private def opAt (pc : Nat) : Op := match sAtX pc with | some i => i.op | none => .bra 0 false

private def itsOf : List Piece → List Item
  | [.run its] => its
  | _ => []

private def setT (s : Nat) : Item → Item
  | .movS d sr _ => .movS d sr s
  | it => it

private def okT : Item → Bool
  | .fn .. => false
  | .movS _ sr _ => decide (sr = ⟨.tid, some .x⟩)
  | _ => true

private theorem itemOk_setT (code : Nat → Option Instr) (pc : Nat) (dm : List Nat) (s : Nat)
    (it : Item) : itemOk code pc dm (setT s it) = itemOk code pc dm it := by
  cases it <;> rfl

private theorem dom_setT (dm : List Nat) (s : Nat) (it : Item) :
    (setT s it).dom dm = it.dom dm := by
  cases it <;> rfl

private theorem runOk_setT (code : Nat → Option Instr) (s : Nat) :
    ∀ (its : List Item) (pc : Nat) (dm : List Nat),
      runOk code pc dm (its.map (setT s)) = runOk code pc dm its
  | [], _, _ => rfl
  | it :: its, pc, dm => by
    simp only [List.map_cons, runOk, itemOk_setT, dom_setT, runOk_setT code s its]

private theorem runDom_setT (s : Nat) : ∀ (its : List Item) (dm : List Nat),
    runDom dm (its.map (setT s)) = runDom dm its
  | [], _ => rfl
  | it :: its, dm => by simp only [List.map_cons, runDom, dom_setT, runDom_setT s its]

private theorem runFn_setT {L : Launch} {g : Nat} :
    ∀ (its : List Item) (pc : Nat), its.all okT = true →
      RunFn L g pc (its.map (setT (tidX L g)))
  | [], _, _ => trivial
  | it :: its, pc, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    refine ⟨?_, runFn_setT its (pc + 1) h.2⟩
    cases it <;> simp_all [okT, setT, Item.FnOk]
    rfl

private abbrev wInv (p : Params) : Value := w32 (paramW p.invScaleBits)

private def ldIt (w : Value) : List Item :=
  [.fn (opAt 3591) 7135 [] (fun _ => .ok w), .opq [7132]]

private def domF0 : List Nat := domFA.erase 7135

private def itsFA (p : Params) (s : Nat) : List Item :=
  (ldIt (wInv p) ++ itsOf (pcsFA 0)).map (setT s)

private theorem okFA0 : runOk sAtX 3591 domF0 (ldIt (.bits 32 0) ++ itsOf (pcsFA 0)) = true := by
  decide +kernel

private theorem okFA (w : Value) :
    runOk sAtX 3591 domF0 (ldIt w ++ itsOf (pcsFA 0)) = true := by
  rw [← okFA0]; rfl

private theorem lenFA0 : (itsOf (pcsFA 0)).length = 804 := by decide +kernel

private theorem okTFA : (itsOf (pcsFA 0)).all okT = true := by decide +kernel

private theorem pcsFA_eqT (s : Nat) : pcsFA s = [.run ((itsOf (pcsFA 0)).map (setT s))] := by
  rfl

private theorem nfDom0 :
    trkNF.all (runDom domF0 (ldIt (.bits 32 0) ++ itsOf (pcsFA 0))).contains = true := by
  decide +kernel

private theorem core3591 : Assumptions.coreOp (opAt 3591) = true := by decide +kernel

private theorem kernelName : kernel.name =
    "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
    ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16\
    gmemalign16o1i64div8_0" := rfl

private theorem param_at {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m)
    (i val : Nat) (s : String) (hs : param i = s) (hm : (i, val) ∈ p.scalarWords) :
    L.params s = some val := by
  rw [← hs]; exact (hp.values (i, val) hm).2

private theorem dec14 : toString (14 : Nat) = "14" := by
  rw [Nat.toString_eq_repr, Nat.repr_eq_repr_append_repr (by decide)]
  simp only [show (14 / 10 : Nat) = 1 by decide, show (14 % 10 : Nat) = 4 by decide,
    Nat.repr_of_lt (n := 1) (by decide), Nat.repr_of_lt (n := 4) (by decide),
    Nat.digitChar_eq_one.mpr rfl, Nat.digitChar_eq_four.mpr rfl]; rfl

private theorem param14_eq {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16\
      gmemalign16o1i64div8_0_param_14" = some p.invScaleBits :=
  param_at hp 14 p.invScaleBits _ (by rw [param, kernelName, dec14]; rfl)
    (by simp [Params.scalarWords])

private theorem op3591 : opAt 3591 = PTX.Op.mem
    { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
      scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
      nc := false, noftz := false,
      hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
      addr :=
        { base := PTX.AddrBase.param
            "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
            ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorp\
            trbf16gmemalign16o1i64div8_0_param_14" false, off := 0 }, dsts := [some 7135],
      srcs := [], mmio := false } := by kernel_rfl

/-- The scale word's `ld.param` (pc 3591) as a value item. -/
private theorem fnOk3591 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) :
    (Item.fn (opAt 3591) 7135 [] (fun _ => .ok (wInv p))).FnOk L g 3591 := by
  intro t ht W _
  rw [execA_core (by rw [ht]; decide +kernel) core3591]
  have hrule : (opAt 3591).rule = some .threadMove := by kernel_rfl
  unfold execLocal
  rw [hrule]
  dsimp only
  rw [op3591]
  simp [execMove, param14_eq hp, MemAccess.regs]
  rfl

private theorem runV_FA (p : Params) (L : Launch) (g : Nat) (v : V) (s : Nat) :
    runV (inF p L g v) (itsFA p s) = runV (inF p L g v) ((itsOf (pcsFA 0)).map (setT s)) := by
  have h : Function.update (inF p L g v) 7135 (wInv p) = inF p L g v := by
    rw [show wInv p = inF p L g v 7135 by simp [inF]]
    exact Function.update_eq_self _ _
  show runV (Function.update (inF p L g v) 7135 (wInv p)) _ = _
  rw [h]
  rfl

private theorem stepsFA {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) (v : V) :
    StepsTo L g 3591 4397 domF0 (inF p L g v) (runDom domF0 (itsFA p (tidX L g)))
      (runW (itsFA p (tidX L g))) (vFA p L g v) := by
  have hfn : RunFn L g 3591 (itsFA p (tidX L g)) :=
    ⟨fnOk3591 hp, trivial, runFn_setT _ 3593 okTFA⟩
  have h := run_steps (L := L) (g := g) sAtX_kernel (itsFA p (tidX L g)) 3591 domF0
    (inF p L g v) (by unfold itsFA; rw [runOk_setT]; exact okFA _) (by kernel_rfl) hfn
  have hl : 3591 + (itsFA p (tidX L g)).length = 4397 := by
    simp only [itsFA, List.length_map, List.length_append, lenFA0]; rfl
  rw [hl, runV_FA] at h
  unfold vFA
  rw [pcsFA_eqT]
  exact h

private theorem nfDom (p : Params) (s : Nat) :
    ∀ r ∈ trkNF, r ∈ runDom domF0 (itsFA p s) := by
  intro r hr
  have h : runDom domF0 (itsFA p s) = runDom domF0 (ldIt (.bits 32 0) ++ itsOf (pcsFA 0)) := by
    unfold itsFA; rw [runDom_setT]; rfl
  rw [h]
  exact List.contains_iff_mem.mp (List.all_eq_true.mp nfDom0 r hr)

private theorem pairF_reg : ∀ c : Fin 4, ∀ j : Fin 16,
    rScorePair .first c j = 7303 + 16 * c.val + j.val := by decide +kernel

private theorem halfF_reg : ∀ c : Fin 16, ∀ h : Fin 8,
    rBiasHalf false c h = 786 + 8 * c.val + 7 - h.val := by decide +kernel

private theorem dstF : dstAt 35 = 1062 ∧ dstAt 3371 = 1223 ∧ dstAt 3373 = 1224 ∧
    dstAt 3423 = 1229 ∧ dstAt 3401 = 2868 := by decide +kernel

private theorem memF0 : ∀ r ∈ domF0, (7303 ≤ r ∧ r < 7367) ∨ (786 ≤ r ∧ r < 914) ∨
    r = 1062 ∨ r = 1223 ∨ r = 1224 ∨ r = 1229 ∨ r = 2868 := by decide +kernel

private theorem pairsF_of {v : V} {t : TState} (hP : ScorePairsPrefix .first v 4 t) {r : Nat}
    (h1 : 7303 ≤ r) (h2 : r < 7367) : t.regs r = some (pairV v (r - 7303)) := by
  have hc : (r - 7303) / 16 < 4 := by omega
  have hj : (r - 7303) % 16 < 16 := Nat.mod_lt _ (by decide)
  have h := hP ⟨_, hc⟩ hc ⟨_, hj⟩
  rw [pairF_reg] at h
  have hr : 7303 + 16 * ((r - 7303) / 16) + (r - 7303) % 16 = r := by omega
  simp only [hr] at h
  rw [h]
  unfold pairV
  have he : (⟨(r - 7303) / 16 % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = ⟨_, hc⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hc)
  rw [he]

private theorem halvesF_of {v : V} {t : TState} (hH : BiasHalvesPrefix false v 16 t) {r : Nat}
    (h1 : 786 ≤ r) (h2 : r < 914) :
    t.regs r = some (halfV v ((r - 786) / 8) (7 - (r - 786) % 8)) := by
  have hc : (r - 786) / 8 < 16 := by omega
  have hh : 7 - (r - 786) % 8 < 8 := by omega
  have h := hH ⟨_, hc⟩ hc ⟨_, hh⟩
  rw [halfF_reg] at h
  have hr : 786 + 8 * ((r - 786) / 8) + 7 - (7 - (r - 786) % 8) = r := by omega
  simp only [hr] at h
  rw [h]
  unfold halfV
  have he : (⟨(r - 786) / 8 % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = ⟨_, hc⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hc)
  rw [he]

private theorem inF_of {p : Params} {L : Launch} {g : Nat} {v : V} {t : TState}
    (hP : ScorePairsPrefix .first v 4 t) (hH : BiasHalvesPrefix false v 16 t)
    (h1062 : t.regs 1062 = some (b32 (g % L.block / 32)))
    (h1223 : t.regs 1223 = some (w32 (sub32 v.sc.c0 v.sc.c1)))
    (h1224 : t.regs 1224 = some (w32 v.ukw))
    (h1229 : t.regs 1229 = some (w32 (Control.r169 p L g v.ctl)))
    (h2868 : t.regs 2868 = some (w32 (Control.r1808 p L g v.ctl))) :
    ∀ r ∈ domF0, t.regs r = some (inF p L g v r) := by
  intro r hr
  rcases memF0 r hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl | rfl | rfl | rfl | rfl
  · rw [pairsF_of hP h1 h2]; unfold inF; simp [h1, h2]
  · rw [halvesF_of hH h1 h2]; unfold inF
    have : ¬ (7303 ≤ r ∧ r < 7367) := by omega
    simp [this, h1, h2]
  all_goals first
    | (rw [h1062]; rfl) | (rw [h1223]; rfl) | (rw [h1224]; rfl) | (rw [h1229]; rfl)
    | (rw [h2868]; rfl)

/-- The maximum stretch's inputs at the first round's barrier sites. -/
private theorem barF_in {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {acc : List Value} {t : TState} {site : Site} (hs : site = .bsync false ∨ site = .barr false)
    (hat : (code p L g).AtD ⟨site, v, k, acc⟩ t) :
    ∀ r ∈ domF0, t.regs r = some (inF p L g v r) := by
  obtain ⟨d35, d3371, d3373, d3423, d3401⟩ := dstF
  rcases hs with rfl | rfl
  all_goals
    obtain ⟨⟨-, -, -, -, hst, hsr⟩, ⟨hP, hH, -⟩, -⟩ := hat
    obtain ⟨-, -, -, hti⟩ := hsr
    obtain ⟨h1, h2, -, -, -, h6, -, -, h9, -⟩ := hti
    have h1062 := hst.1
    rw [d35] at h1062
    rw [d3371] at h1
    rw [d3373] at h2
    rw [d3401] at h6
    have h1229 :=
      (h9 (by first | (show 3424 < 3583; decide) | (show 3424 < 3590; decide))).1
    rw [d3423] at h1229
    exact inF_of hP hH h1062 h1 h2 h1229 h6

private theorem inv_firstF {s : Site} {v : V} {k : Fin 4} {acc : List Value}
    (hb : ∀ b c, s ≠ .bld b c) (hm : ∀ k acc, ¬ Control.midOk s k acc)
    (hi : Control.Inv (erase ⟨s, v, k, acc⟩)) : k = 0 ∧ acc = [] := by
  unfold Control.Inv erase at hi
  split at hi
  · rename_i b c h; exact absurd h (hb b c)
  · rcases hi with ⟨h1, h2, -⟩ | h
    · exact ⟨h1, h2⟩
    · exact absurd h (hm _ _)

private theorem stop4397 :
    ∃ op, kernel.code[4397]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  ⟨_, Shard4.code_bar_5, rfl⟩

/-- A state at pc 3591 with the maximum stretch's inputs reaches `narr .first` with its tracked
registers. -/
private theorem trk_narrF {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (v : V) {u : TState} (hpc : u.pc = 3591) (hsub : u.sub = 0) (hacc : u.acc = [])
    (hf : u.fault = none) (hd : ∀ r ∈ domF0, u.regs r = some (inF p L g v r)) :
    Post L g (Trk p L g (D.mk' (.narr .first) v)) u := by
  obtain ⟨op, hstop, hloc⟩ := stop4397
  refine (stepsFA hp v).data hstop hloc hpc hsub hacc hf hd ?_
  intro t' _ _ _ _ _ hdom' r hr
  exact hdom' r (nfDom p (tidX L g) r hr)

private theorem barrF {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) (v : V)
    (k : Fin 4) (acc : List Value) : TrkStep p L g ⟨.barr false, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_mbarArrive_10)
  obtain rfl := fires_mbarArrive_cont hf
  simp only [code, succ, dataTag, Control.succ, erase, Option.map_some, Option.some.injEq] at hn
  subst hn
  obtain ⟨rfl, rfl⟩ := inv_firstF (s := .barr false) (v := v) (fun _ _ h => by cases h)
    (fun _ _ h => by simp [Control.midOk] at h) hi
  have hd := barF_in (.inr rfl) hat
  obtain ⟨⟨hpc, hfl, hsub, hacc, -⟩, -⟩ := hat
  have hpc' : t.pc = 3590 := hpc
  refine (trk_narrF hp v (u := PTX.next (mbarStateDest t (some 7894)))
    (by simp [PTX.next, hpc'])
    (by simpa [PTX.next, mbarStateDest, erase] using hsub)
    (by simpa [PTX.next, mbarStateDest, erase] using hacc)
    (by simpa [PTX.next, mbarStateDest] using hfl) ?_).imp (fun h t' hr hs _ => h t' hr hs) id
  intro r hr
  have hne : r ≠ 7894 := by
    intro h; subst h; revert hr; decide +kernel
  simp only [PTX.next, mbarStateDest, Function.update_of_ne hne]
  exact hd r hr

private def itsSk : List Item :=
  [.opq [492], .opq [1046], .opq [3076], .opq [3077], .opq [3078]]

private theorem okSk : runOk sAtX 3585 [] itsSk = true := by decide +kernel

private theorem br3584 : sAtX 3584 = some ⟨some (482, false), .bra 3591 false⟩ := by rfl

private theorem bsyncF {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) (v : V)
    (k : Fin 4) (acc : List Value) : TrkStep p L g ⟨.bsync false, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_bar_4)
  obtain rfl := fires_barSyncN_cont hf
  obtain ⟨rfl, rfl⟩ := inv_firstF (s := .bsync false) (v := v) (fun _ _ h => by cases h)
    (fun _ _ h => by simp [Control.midOk] at h) hi
  have hsite : (d'.site = .narr .first ∧ d'.v = v) ∨ d'.site = .barr false := by
    simp only [code, succ, dataTag, Control.succ, erase, Option.map_some,
      Option.some.injEq] at hn
    subst hn
    unfold Control.D.ite
    split
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr rfl
  have hd := barF_in (.inl rfl) hat
  obtain ⟨⟨hpc, hfl, hsub, hacc, -⟩, -⟩ := hat
  have hpc' : t.pc = 3583 := hpc
  have hsub' : t.sub = 0 := by simpa [erase] using hsub
  have hacc' : t.acc = [] := by simpa [erase] using hacc
  refine post_branch (sAtX_kernel _ _ br3584) (by decide +kernel) (u := PTX.next t)
    (by simp [PTX.next, hpc']) (by simpa [PTX.next] using hfl) ?_ ?_
  · -- lane 0: the arrive at `barr false`
    have hst := run_steps (L := L) (g := g) sAtX_kernel itsSk 3585 [] (fun _ => .bits 32 0)
      okSk rfl (runFn_of_noFn _ _ rfl)
    refine hst.data (u := skip (PTX.next t)) Shard4.code_mbarArrive_10 rfl
      (by simp [skip, PTX.next, hpc']) rfl rfl (by simpa [skip, PTX.next] using hfl)
      (fun _ h => by cases h) ?_
    intro t' h1 _ _ _ _ _ hA r hr
    rcases hsite with ⟨hs, -⟩ | hs
    · have h2 := hA.1
      change t'.pc = d'.site.pc at h2
      rw [hs, h1] at h2
      exact absurd h2 (by decide)
    · rw [hs] at hr; cases hr
  · refine (trk_narrF hp v (u := { PTX.next t with pc := 3591 }) rfl
      (by simpa [PTX.next] using hsub') (by simpa [PTX.next] using hacc')
      (by simpa [PTX.next] using hfl) (fun r hr => by simpa [PTX.next] using hd r hr)).imp
      (fun h t' hr hs _ => ?_) id
    intro r hr'
    rcases hsite with ⟨hse, hv⟩ | hse
    · have := h t' hr hs r (by rw [← hse]; exact hr')
      change t'.regs r = some (tbl p L g d'.site d'.v r)
      rw [hse, hv]; exact this
    · rw [hse] at hr'; cases hr'


/-! ## The round end (`pwend .first`) -/

private theorem upd_other {it : Item} {V : Nat → Value} {r : Nat} (h : r ∉ it.writes) :
    it.upd V r = V r := by
  cases it
  case opq ws => rfl
  all_goals
    unfold Item.upd
    exact foldl_updateV_other _ (by rw [Item.vals_keys _ _ (fun _ h => by cases h)]; exact h)

private theorem runV_other {r : Nat} :
    ∀ (items : List Item) (V : Nat → Value), r ∉ runW items → runV V items r = V r
  | [], _, _ => rfl
  | it :: its, V, h => by
    simp only [runW, List.flatMap_cons, List.mem_append, not_or] at h
    show runV (it.upd V) its r = V r
    rw [runV_other its _ (by simpa [runW] using h.2), upd_other h.1]

private theorem chainV_run_other {V : Nat → Value} {ps : List Piece} {r : Nat}
    (hp : ps = [.run (itsOf ps)]) (h : r ∉ runW (itsOf ps)) : chainV V ps r = V r := by
  rw [hp]; exact runV_other _ V h

private theorem vF3_7256 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vF3 p L g v 7256 = vFA p L g v 7256 := by
  unfold vF3 vF2 vF1 vF0
  rw [chainV_run_other rfl (by decide +kernel), chainV_run_other rfl (by decide +kernel),
    chainV_run_other rfl (by decide +kernel), chainV_run_other rfl (by decide +kernel)]
  rfl

private def feA : List Item := (itsOf pcsFE).take 139

private def itsFB' : List Item :=
  [.opq [628], .opq [629], .opq [3962], .opq [1360], .opq [3963], .opq [630], .opq [7258],
   .opq [7253]]

private theorem okFEa : runOk sAtX 4877 trkPF feA = true := by decide +kernel
private theorem freeFEa : feA.all reqFree = true ∧ noFn feA = true := by decide +kernel
private theorem lenFEa : 4877 + feA.length = 5016 := by decide +kernel
private theorem domFEa : 7257 ∈ runDom trkPF feA := by decide +kernel
private theorem wFEa : 7256 ∉ runW feA := by decide +kernel
private theorem wFEb : 7257 ∉ runW ((itsOf pcsFE).drop 139) := by decide +kernel
private theorem okFB' : runOk sAtX 5016 [] itsFB' = true := by decide +kernel

private theorem vFE_7257 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vFE p L g v 7257 = runV (vF3 p L g v) feA 7257 := by
  have e : itsOf pcsFE = (itsOf pcsFE).take 139 ++ (itsOf pcsFE).drop 139 :=
    (List.take_append_drop _ _).symm
  calc vFE p L g v 7257 = runV (vF3 p L g v) (itsOf pcsFE) 7257 := rfl
    _ = runV (runV (vF3 p L g v) feA) ((itsOf pcsFE).drop 139) 7257 := by
        rw [feA, ← runV_append, ← e]
    _ = _ := runV_other _ _ wFEb

private def itsB1 : List Item :=
  [.opq [7248], .opq [1361], .opq [7253], .opq [7249], .opq [7250], .opq [7258], .mov 7251 7256,
   .opq [631], .opq [3966], .opq [3967], .opq [3968], .opq [3969], .opq [3970], .opq [3971],
   .opq [3972], .opq [3973], .opq [3974], .opq [3975], .opq [3976], .opq [3977], .opq [3978],
   .opq [3979], .opq [3980], .opq [3981], .opq [3982], .opq [3983], .opq [3984], .opq [3985],
   .opq [3986], .opq [3987], .opq [3988], .opq [3989], .opq [3990], .opq [3991], .opq [3992],
   .opq [3993], .opq [3994], .opq [3995], .opq [3996], .opq [3997], .opq [3998], .opq [3999],
   .opq [4000], .opq [4001], .opq [4002], .opq [4003], .opq [4004], .opq [4005], .opq [4006],
   .opq [4007], .opq [4008], .opq [4009], .opq [4010], .opq [4011], .opq [4012], .opq [4013],
   .opq [4014], .opq [4015], .opq [4016], .opq [4017], .opq [4018], .opq [4019], .opq [4020],
   .opq [4021], .opq [4022], .opq [4023], .opq [4024], .opq [4025], .opq [4026], .opq [4027],
   .opq [4028], .opq [4029], .opq [4030], .opq [4031], .opq [4032], .opq [4033], .opq [4034],
   .opq [4035], .opq [632], .opq [7249], .opq [1050], .opq [4036], .opq [4037], .opq [3964]]

private def itsP0 : List Item :=
  [.opq [1491], .opq [643]]

private def itsP1 : List Item :=
  [.opq [7254], .opq [7133], .opq [8692], .mov 7255 7256, .opq [644], .opq [5176], .opq [5177],
   .opq [5178], .opq [5179], .opq [5180], .opq [5181], .opq [5182], .opq [5183], .opq [5184],
   .opq [5185], .opq [1055], .opq [5186], .opq [5187], .opq [5126]]

private def itsP2 : List Item :=
  [.opq [7151], .opq [652], .opq [653], .opq [5809], .opq [5810], .opq [5811], .opq [5812],
   .opq [5813], .opq [5814]]


private theorem okB1 : runOk sAtX 5025 [7256] itsB1 = true := by decide +kernel
private theorem okP0 : runOk sAtX 6654 [] itsP0 = true := by decide +kernel
private theorem okP1 : runOk sAtX 6657 [7256] itsP1 = true := by decide +kernel
private theorem okP2 : runOk sAtX 7605 [] itsP2 = true := by decide +kernel
private theorem lenB1 : 5025 + itsB1.length = 5109 := by decide +kernel
private theorem lenP1 : 6657 + itsP1.length = 6676 := by decide +kernel
private theorem lenP2 : 7605 + itsP2.length = 7614 := by decide +kernel
private theorem freeB1 : itsB1.all reqFree = true ∧ noFn itsB1 = true := by decide +kernel
private theorem freeP1 : itsP1.all reqFree = true ∧ noFn itsP1 = true := by decide +kernel
private theorem freeP2 : itsP2.all reqFree = true ∧ noFn itsP2 = true := by decide +kernel
private theorem freeP0 : itsP0.all reqFree = true ∧ noFn itsP0 = true := by decide +kernel
private theorem wB1 :
    7256 ∉ runW itsB1 ∧ 7257 ∉ runW itsB1 ∧ 7251 ∈ runDom [7256] itsB1 := by
  decide +kernel
private theorem wP0 : 7256 ∉ runW itsP0 ∧ 7257 ∉ runW itsP0 := by decide +kernel
private theorem wP1 :
    7256 ∉ runW itsP1 ∧ 7257 ∉ runW itsP1 ∧ 7255 ∈ runDom [7256] itsP1 := by
  decide +kernel
private theorem wP2 : 7256 ∉ runW itsP2 ∧ 7257 ∉ runW itsP2 := by decide +kernel
private theorem wFB' : 7256 ∉ runW itsFB' ∧ 7257 ∉ runW itsFB' := by decide +kernel

private theorem br4875 : sAtX 4875 = some ⟨some (9753, false), .bra 4877 true⟩ := by rfl
private theorem jmp4876 : sAtX 4876 = some ⟨none, .bra 4874 true⟩ := by rfl
private theorem br5024 : sAtX 5024 = some ⟨some (630, false), .bra 6654 false⟩ := by rfl
private theorem br6656 : sAtX 6656 = some ⟨some (643, false), .bra 7605 false⟩ := by rfl

private theorem round_site {p : Params} {L : Launch} {g : Nat} (d : D) (r : Rd) :
    (afterRound p L g d r).site = (Control.afterRound p L g (erase d) r).site := by
  unfold afterRound
  generalize Control.afterRound p L g (erase d) r = c
  rfl

private theorem ite2_site (b1 b2 : Bool) (v1 v2 v3 : Control.V) :
    (Control.D.ite b1 (Control.D.ite b2 (Control.D.mk' (.fin 0) v1)
      (Control.D.mk' (.ws .plain) v2)) (Control.D.mk' (.ws .bias) v3)).site = .ws .bias ∨
    (Control.D.ite b1 (Control.D.ite b2 (Control.D.mk' (.fin 0) v1)
      (Control.D.mk' (.ws .plain) v2)) (Control.D.mk' (.ws .bias) v3)).site = .ws .plain ∨
    (Control.D.ite b1 (Control.D.ite b2 (Control.D.mk' (.fin 0) v1)
      (Control.D.mk' (.ws .plain) v2)) (Control.D.mk' (.ws .bias) v3)).site = .fin 0 := by
  cases b1 <;> cases b2 <;>
    first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)

private theorem afterFirst_eq {p : Params} {L : Launch} {g : Nat} (c : Control.D) :
    ∃ b1 b2 v1 v2 v3, Control.afterRound p L g c .first = Control.D.ite b1 (Control.D.ite b2
      (Control.D.mk' (.fin 0) v1) (Control.D.mk' (.ws .plain) v2))
      (Control.D.mk' (.ws .bias) v3) := by
  simp only [Control.afterRound]
  unfold Control.afterFirst Control.plainEntry
  dsimp only
  exact ⟨_, _, _, _, _, rfl⟩

/-- The sites the first round ends at. -/
private theorem afterFirst_site {p : Params} {L : Launch} {g : Nat} (d : D) :
    (afterRound p L g d .first).site = .ws .bias ∨ (afterRound p L g d .first).site = .ws .plain ∨
      (afterRound p L g d .first).site = .fin 0 := by
  rw [round_site]
  obtain ⟨b1, b2, v1, v2, v3, h⟩ := afterFirst_eq (p := p) (L := L) (g := g) (erase d)
  rw [h]
  exact ite2_site _ _ _ _ _

/-- The tracked registers at the site after a round, from the maximum `c`, the row sum `l` and
the copies the path to the site makes. -/
private theorem trk_end {p : Params} {L : Launch} {g : Nat} {d : D} {t' : TState}
    (hA : Control.AtD p L g (erase d) t')
    (hs : d.site = .ws .bias ∨ d.site = .ws .plain ∨ d.site = .fin 0)
    {c l : Value} (hm : d.v.m = c) (hl : d.v.l = l)
    (h56 : t'.regs 7256 = some c) (h57 : t'.regs 7257 = some l)
    (h51 : t'.pc = 5109 → t'.regs 7251 = some c)
    (h55 : t'.pc = 6676 → t'.regs 7255 = some c) : Trk p L g d t' := by
  have hpc : t'.pc = d.site.pc := hA.1
  intro r hr
  rcases hs with hs | hs | hs <;> rw [hs] at hr hpc ⊢ <;>
    simp only [trk, List.mem_cons, List.not_mem_nil, or_false] at hr
  · rcases hr with rfl | rfl | rfl
    · show _ = some (if (7251 : Nat) = 7257 then d.v.l else d.v.m)
      rw [show (if (7251 : Nat) = 7257 then d.v.l else d.v.m) = d.v.m from rfl, hm]; exact h51 hpc
    · show _ = some (if (7256 : Nat) = 7257 then d.v.l else d.v.m)
      rw [show (if (7256 : Nat) = 7257 then d.v.l else d.v.m) = d.v.m from rfl, hm]; exact h56
    · show _ = some (if (7257 : Nat) = 7257 then d.v.l else d.v.m)
      rw [show (if (7257 : Nat) = 7257 then d.v.l else d.v.m) = d.v.l from rfl, hl]; exact h57
  · rcases hr with rfl | rfl | rfl
    · show _ = some (if (7255 : Nat) = 7257 then d.v.l else d.v.m)
      rw [show (if (7255 : Nat) = 7257 then d.v.l else d.v.m) = d.v.m from rfl, hm]; exact h55 hpc
    · show _ = some (if (7256 : Nat) = 7257 then d.v.l else d.v.m)
      rw [show (if (7256 : Nat) = 7257 then d.v.l else d.v.m) = d.v.m from rfl, hm]; exact h56
    · show _ = some (if (7257 : Nat) = 7257 then d.v.l else d.v.m)
      rw [show (if (7257 : Nat) = 7257 then d.v.l else d.v.m) = d.v.l from rfl, hl]; exact h57
  · rcases hr with rfl | rfl
    · show _ = some (if (7256 : Nat) = 7257 then d.v.l else d.v.m)
      rw [show (if (7256 : Nat) = 7257 then d.v.l else d.v.m) = d.v.m from rfl, hm]; exact h56
    · show _ = some (if (7257 : Nat) = 7257 then d.v.l else d.v.m)
      rw [show (if (7257 : Nat) = 7257 then d.v.l else d.v.m) = d.v.l from rfl, hl]; exact h57

private theorem endF_m (p : Params) (L : Launch) (g : Nat) (v : V) (k : Fin 4)
    (acc : List Value) :
    (afterRound p L g ⟨.pwend .first, v, k, acc⟩ .first).v.m = vFA p L g v 7256 := by
  dsimp only [afterRound, endM]

private theorem endF_l (p : Params) (L : Launch) (g : Nat) (v : V) (k : Fin 4)
    (acc : List Value) :
    (afterRound p L g ⟨.pwend .first, v, k, acc⟩ .first).v.l = vFE p L g v 7257 := by
  dsimp only [afterRound, endL]

set_option maxRecDepth 100000 in
private theorem runV_B1 (c : Value) : runV (fun _ => c) itsB1 7251 = c := rfl

set_option maxRecDepth 100000 in
private theorem runV_P1 (c : Value) : runV (fun _ => c) itsP1 7255 = c := rfl

private theorem stopW (pc : Nat) (h : (sAtX pc).map (fun i => (i.guard.isNone, i.op.isLocal)) =
    some (true, false)) : ∃ op, kernel.code[pc]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAt h

private theorem pwendF {p : Params} {L : Launch} {g : Nat} (v : V) (k : Fin 4)
    (acc : List Value) : TrkStep p L g ⟨.pwend .first, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_mbarWait_36)
  obtain ⟨mb, q, ok, acq, sc, rfl, rfl⟩ := fires_mbarWait_cont hf
  obtain ⟨rfl, rfl⟩ := inv_firstF (s := .pwend .first) (v := v) (fun _ _ h => by cases h)
    (fun _ _ h => by simp [Control.midOk] at h) hi
  have htrk : ∀ r ∈ trkPF, t.regs r = some (vF3 p L g v r) := hat.2.2
  obtain ⟨⟨hpc, hfl, hsub, hacc, -⟩, -⟩ := hat
  have hpc' : t.pc = 4874 := hpc
  have hsub' : t.sub = 0 := by simpa [erase] using hsub
  have hacc' : t.acc = [] := by simpa [erase] using hacc
  have hn' : (if ok then afterRound p L g ⟨.pwend .first, v, 0, []⟩ .first
      else ⟨.pwend .first, v, 0, []⟩) = d' := by
    simpa [code, succ, dataTag] using hn
  subst hn'
  have h9 : ∀ r ∈ trkPF, r ≠ 9753 := by decide +kernel
  have hreg : ∀ r, r ≠ 9753 → (PTX.next (setReg t 9753 (.pred ok))).regs r = t.regs r := by
    intro r hr; simp [PTX.next, setReg, Function.update_of_ne hr]
  have h9753 : (PTX.next (setReg t 9753 (.pred ok))).regs 9753 = some (.pred ok) := by
    simp [PTX.next, setReg]
  have hupc : (PTX.next (setReg t 9753 (.pred ok))).pc = 4875 := by
    simp [PTX.next, setReg, hpc']
  have husub : (PTX.next (setReg t 9753 (.pred ok))).sub = 0 := by
    simpa [PTX.next, setReg] using hsub'
  have huacc : (PTX.next (setReg t 9753 (.pred ok))).acc = [] := by
    simpa [PTX.next, setReg] using hacc'
  have hufl : (PTX.next (setReg t 9753 (.pred ok))).fault = none := by
    simpa [PTX.next, setReg] using hfl
  generalize PTX.next (setReg t 9753 (.pred ok)) = u at *
  have hV0 : ∀ r ∈ 9753 :: trkPF,
      u.regs r = some (Function.update (vF3 p L g v) 9753 (.pred ok) r) := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · simp [h9753]
    · rw [hreg r (h9 r hr), htrk r hr, Function.update_of_ne (h9 r hr)]
  cases ok
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hst := chain_steps (L := L) (g := g) sAtX_kernel [.br 9753 false 4877 false, .jump 4874]
      4875 (9753 :: trkPF) (Function.update (vF3 p L g v) 9753 (.pred false))
      ⟨⟨show brOk sAtX 4875 9753 false 4877 (9753 :: trkPF) = true by decide +kernel,
        by simp⟩, ⟨show jumpOk sAtX 4876 4874 = true by decide +kernel, trivial⟩⟩
    obtain ⟨op, hop, hl⟩ := stopW 4874 (by decide +kernel)
    refine (hst.data (u := u) hop hl hupc husub huacc hufl hV0 ?_).imp
      (fun h t' hr hs _ => h t' hr hs) id
    intro t' _ _ _ _ _ hdom r hr
    rw [hdom r (List.mem_cons_of_mem _ hr)]
    simp only [chainV, Piece.apply, Function.update_of_ne (h9 r hr)]
    rfl
  · simp only [↓reduceIte]
    have S1 : StepsTo L g 4875 4877 (9753 :: trkPF)
        (Function.update (vF3 p L g v) 9753 (.pred true)) (9753 :: trkPF) []
        (Function.update (vF3 p L g v) 9753 (.pred true)) :=
      br_steps (dom := 9753 :: trkPF) (V := Function.update (vF3 p L g v) 9753 (.pred true))
        (taken := true) sAtX_kernel br4875 (by decide +kernel) (by simp) (by simp)
    have S2 := run_steps (L := L) (g := g) sAtX_kernel feA 4877 trkPF (vF3 p L g v) okFEa
      (runReq_of_free _ _ freeFEa.1) (runFn_of_noFn _ _ freeFEa.2)
    rw [lenFEa] at S2
    have S2' := (S2.congr (V₀ := Function.update (vF3 p L g v) 9753 (.pred true))
      (fun r hr => Function.update_of_ne (h9 r hr) _ _)).of_dom (dom₀ := 9753 :: trkPF)
      (fun r hr => List.mem_cons_of_mem _ hr)
    refine post_steps (S1.comp S2') hupc husub huacc hufl hV0 ?_
    intro t1 _ h1 h2 h3 h4 h5 hd1
    have t1_57 : t1.regs 7257 = some (vFE p L g v 7257) := by
      rw [vFE_7257]; exact hd1 7257 domFEa
    have t1_56 : t1.regs 7256 = some (vFA p L g v 7256) := by
      rw [h5 7256 (by simpa using wFEa), hreg 7256 (by decide), htrk 7256 (by decide +kernel),
        vF3_7256]
    have S3 := run_steps (L := L) (g := g) sAtX_kernel itsFB' 5016 [] (fun _ => .bits 32 0)
      okFB' (runReq_of_free _ _ (by decide +kernel)) (runFn_of_noFn _ _ (by decide +kernel))
    rw [show 5016 + itsFB'.length = 5024 by decide +kernel] at S3
    refine post_steps S3 h1 h2 h3 h4 (fun _ h => by cases h) ?_
    intro t2 _ g1 g2 g3 g4 g5 _
    have t2_56 : t2.regs 7256 = some (vFA p L g v 7256) := by rw [g5 7256 wFB'.1]; exact t1_56
    have t2_57 : t2.regs 7257 = some (vFE p L g v 7257) := by rw [g5 7257 wFB'.2]; exact t1_57
    refine post_branch (sAtX_kernel _ _ br5024) (by decide +kernel) g1 g4 ?_ ?_
    · have hst := run_steps (L := L) (g := g) sAtX_kernel itsB1 5025 [7256]
        (fun _ => vFA p L g v 7256) okB1 (runReq_of_free _ _ freeB1.1)
        (runFn_of_noFn _ _ freeB1.2)
      rw [lenB1] at hst
      obtain ⟨op, hop, hl⟩ := stopW 5109 (by decide +kernel)
      refine hst.data (u := skip t2) hop hl (by simp [skip, g1]) rfl rfl
        (by simpa [skip] using g4) (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr; exact t2_56) ?_
      intro t' h1' _ _ _ hfr hdom hA
      exact trk_end hA (afterFirst_site _) (endF_m ..) (endF_l ..)
        (by rw [hfr 7256 wB1.1]; exact t2_56) (by rw [hfr 7257 wB1.2.1]; exact t2_57)
        (fun _ => (hdom 7251 wB1.2.2).trans (by rw [runV_B1]))
        (fun h => absurd (h1'.symm.trans h) (by decide))
    · have S4 := run_steps (L := L) (g := g) sAtX_kernel itsP0 6654 [] (fun _ => .bits 32 0)
        okP0 (runReq_of_free _ _ freeP0.1) (runFn_of_noFn _ _ freeP0.2)
      rw [show 6654 + itsP0.length = 6656 by decide +kernel] at S4
      refine post_steps S4 (u := { t2 with pc := 6654 }) rfl g2 g3 g4 (fun _ h => by cases h) ?_
      intro t3 _ k1 k2 k3 k4 k5 _
      have t3_56 : t3.regs 7256 = some (vFA p L g v 7256) := by rw [k5 7256 wP0.1]; exact t2_56
      have t3_57 : t3.regs 7257 = some (vFE p L g v 7257) := by rw [k5 7257 wP0.2]; exact t2_57
      refine post_branch (sAtX_kernel _ _ br6656) (by decide +kernel) k1 k4 ?_ ?_
      · have hst := run_steps (L := L) (g := g) sAtX_kernel itsP1 6657 [7256]
          (fun _ => vFA p L g v 7256) okP1 (runReq_of_free _ _ freeP1.1)
          (runFn_of_noFn _ _ freeP1.2)
        rw [lenP1] at hst
        obtain ⟨op, hop, hl⟩ := stopW 6676 (by decide +kernel)
        refine hst.data (u := skip t3) hop hl (by simp [skip, k1]) rfl rfl
          (by simpa [skip] using k4) (fun r hr => by
            simp only [List.mem_singleton] at hr; subst hr; exact t3_56) ?_
        intro t' h1' _ _ _ hfr hdom hA
        exact trk_end hA (afterFirst_site _) (endF_m ..) (endF_l ..)
          (by rw [hfr 7256 wP1.1]; exact t3_56)
          (by rw [hfr 7257 wP1.2.1]; exact t3_57) (fun h => absurd (h1'.symm.trans h) (by decide))
          (fun _ => (hdom 7255 wP1.2.2).trans (by rw [runV_P1]))
      · have hst := run_steps (L := L) (g := g) sAtX_kernel itsP2 7605 []
          (fun _ => .bits 32 0) okP2 (runReq_of_free _ _ freeP2.1) (runFn_of_noFn _ _ freeP2.2)
        rw [lenP2] at hst
        obtain ⟨op, hop, hl⟩ := stopW 7614 (by decide +kernel)
        refine hst.data (u := { t3 with pc := 7605 }) hop hl rfl k2 k3 k4
          (fun _ h => by cases h) ?_
        intro t' h1' _ _ _ hfr _ hA
        exact trk_end hA (afterFirst_site _) (endF_m ..) (endF_l ..)
          (by rw [hfr 7256 wP2.1]; exact t3_56)
          (by rw [hfr 7257 wP2.2]; exact t3_57) (fun h => absurd (h1'.symm.trans h) (by decide))
          (fun h => absurd (h1'.symm.trans h) (by decide))

end RoundFirst

open RoundFirst
section Exports
variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

theorem trkStep_narr_first (_hp : Pre p L m) (_hg : g < L.threads)
    (_hw : g % L.block / 32 < 8) (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.narr .first, v, k, acc⟩ := @trkStep_narrF p L g v k acc

theorem trkStep_pst_first (_hp : Pre p L m) (_hg : g < L.threads)
    (_hw : g % L.block / 32 < 8) (q : Fin 4) (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.pst .first q, v, k, acc⟩ := by
  match q with
  | 0 => exact @pstF0 p L g v k acc
  | 1 => exact @pstF1 p L g v k acc
  | 2 => exact @pstF23 p L g 2 (by decide) v k acc
  | 3 => exact @pstF23 p L g 3 (by decide) v k acc

theorem trkStep_bsync_false (hp : Pre p L m) (_hg : g < L.threads)
    (_hw : g % L.block / 32 < 8) (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.bsync false, v, k, acc⟩ := @bsyncF p L m g hp v k acc

theorem trkStep_barr_false (hp : Pre p L m) (_hg : g < L.threads)
    (_hw : g % L.block / 32 < 8) (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.barr false, v, k, acc⟩ := @barrF p L m g hp v k acc

theorem trkStep_pwend_first (_hp : Pre p L m) (_hg : g < L.threads)
    (_hw : g % L.block / 32 < 8) (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.pwend .first, v, k, acc⟩ := @pwendF p L g v k acc

theorem trkStep_parr_first (_hp : Pre p L m) (_hg : g < L.threads)
    (_hw : g % L.block / 32 < 8) (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.parr .first, v, k, acc⟩ := @parrF p L g v k acc

end Exports

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data


/-! # The Bias rounds' tracked registers (`TrkStep`)

The tracked-register steps of the Bias round's sites whose successors need a data stretch: the
products, maximum and factor (`pcsBA`), the exponent stretch with its path branch (`pcsBB`,
`pcsBpA`/`pcsBpB`, `pcsBC`), the unpacks before the P stores (`pcsBU*`) and the rescaled row sum
with the round-end branches (`pcsBE`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open Cert

noncomputable section
set_option maxRecDepth 8192

namespace RoundBias

/-! ## Event continuations (from `Ref/SoftmaxDataV5.lean`) -/

private theorem tcTmpl_st_shape {L : Launch} {g ta : Nat} {ss : List Opnd} {sh : TcShape}
    {t : TState} :
    (∃ a vals, tcTmpl L g t (.tcSt ta ss sh) = .tc (.st a vals sh) (PTX.next t)) ∨
    ∃ f, tcTmpl L g t (.tcSt ta ss sh) = .ub f := by
  cases sh <;> simp only [tcTmpl, ofExec, bind, Except.bind, pure, Except.pure] <;>
    (split_ifs <;> try (exact .inr ⟨_, rfl⟩)) <;>
    (cases readBits L g t 32 (.reg ta) with
     | error _ => exact .inr ⟨_, rfl⟩
     | ok a =>
       dsimp only; split_ifs <;> try (exact .inr ⟨_, rfl⟩)
       cases ss.mapM (readValue L g t 32) with
       | error _ => exact .inr ⟨_, rfl⟩
       | ok vals => dsimp only; split_ifs <;> first | exact .inl ⟨_, _, rfl⟩ | exact .inr ⟨_, rfl⟩)


private theorem fires_mem_store_cont {L : Launch} {g pc base w : Nat} {sp : Space}
    {a : MemAccess} {t u : TState} {e : Event}
    (hr : a.rule = some .threadAccess) (hl : a.locSpace? = some sp)
    (hb : a.addr.base = .reg base w) (hk : a.kind = .store) (hs : a.sem = .weak)
    (hlen : a.srcs.length = 1) (hsub : t.sub = 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e (some u)) :
    (∃ acc bs, e = ⟨pc, .wr acc bs⟩) ∧ u = PTX.next t := by
  change Fires pc (memTmpl Assumptions.all L g t a) e (some u) at hf
  rw [memTmpl_direct_weakStore hr hl hb hk hs] at hf
  unfold storeTmpl at hf
  cases h1 : (effAddr L g t sp base a.addr.off >>= fun loc =>
      elemAcc loc (a.elem.width / 8) a.srcs.length t.sub) with
  | error f => simp [h1, Fires] at hf
  | ok acc =>
    simp only [h1] at hf
    cases h2 : a.srcs[t.sub]? with
    | none => simp [h2, Fires] at hf
    | some o =>
      simp only [h2] at hf
      cases h3 : (readValue L g t a.elem.width o >>= storeValue a.elem.width) with
      | error f => simp [h3, Fires] at hf
      | ok v =>
        simp only [h3, Fires, afterStore, hlen, hsub, Nat.zero_add, Nat.lt_irrefl, ↓reduceIte] at hf
        exact ⟨⟨acc, v.toBytes, hf.1⟩, by cases t; simp_all [PTX.next]⟩


private theorem fires_tcWaitSt_cont {L : Launch} {g pc : Nat} {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t .tcWaitSt) e (some u)) :
    e = ⟨pc, .tc .waitSt⟩ ∧ u = PTX.next t := by
  simp only [eventTmpl, tcTmpl, ofExec, bind, Except.bind, pure, Except.pure] at hf
  by_cases hb : L.block % 32 = 0
  · simp only [hb, ↓reduceIte, Fires] at hf
    exact ⟨hf.1, Option.some.inj hf.2⟩
  · simp only [hb, ↓reduceIte, Fires] at hf; exact absurd hf.2 (by simp)

private theorem fires_tcSt_cont {L : Launch} {g pc ta : Nat} {ss : List Opnd} {sh : TcShape}
    {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcSt ta ss sh)) e (some u)) :
    if Assumptions.all.any (·.tcStWaitLd t.pc) && t.sub == 0 then
      e = ⟨pc, .tc .waitLd⟩ ∧ u = { t with sub := 1 }
    else
      (∃ a vals, e = ⟨pc, .tc (.st a vals sh)⟩) ∧
        u = (if Assumptions.all.any (·.tcStWaitLd t.pc) then { PTX.next t with sub := 0 }
             else PTX.next t) := by
  have hbody := tcTmpl_st_shape (L := L) (g := g) (ta := ta) (ss := ss) (sh := sh) (t := t)
  simp only [eventTmpl, tcStTmpl] at hf
  split at hf
  · rename_i hwt
    split at hf
    · rename_i hsub0
      simp only [hwt, hsub0, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hf ⊢
      by_cases hb : L.block % 32 = 0
      · simp only [hb, ↓reduceIte, Fires] at hf; exact ⟨hf.1, Option.some.inj hf.2⟩
      · simp only [hb, ↓reduceIte, Fires] at hf; exact absurd hf.2 (by simp)
    · rename_i hsubne
      have hbeq : (t.sub == 0) = false := beq_false_of_ne hsubne
      simp only [hwt, hbeq, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have hbody' := tcTmpl_st_shape (L := L) (g := g) (ta := ta) (ss := ss) (sh := sh)
        (t := { t with sub := 0 })
      rcases hbody' with ⟨a, vals, h⟩ | ⟨f, h⟩
      · rw [h] at hf
        exact ⟨⟨a, vals, hf.1⟩, by simpa [hwt, PTX.next] using Option.some.inj hf.2⟩
      · rw [h] at hf; simp [Fires] at hf
  · rename_i hwn
    have hwf : Assumptions.all.any (·.tcStWaitLd t.pc) = false := Bool.eq_false_iff.mpr hwn
    simp only [hwf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rcases hbody with ⟨a, vals, h⟩ | ⟨f, h⟩
    · rw [h] at hf; exact ⟨⟨a, vals, hf.1⟩, Option.some.inj hf.2⟩
    · rw [h] at hf; simp [Fires] at hf


private theorem fires_widen_ub {pc tpc : Nat} {f : Fault} {e : Event} {u : TState}
    (hf : Fires pc (widenMbarScope Assumptions.all tpc (.ub f)) e (some u)) : False := by
  unfold widenMbarScope at hf
  split_ifs at hf <;> (dsimp only [Fires] at hf; exact absurd hf.2 (by simp))

private theorem fires_mbarArrive_cont {L : Launch} {g pc base : Nat} {off : Int}
    {tx count : Opnd} {cl rel : Bool} {sc : MbarScope} {st : Option Nat}
    {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.mbarArrive base off tx count cl rel sc st)) e (some u)) :
    u = PTX.next (mbarStateDest t st) := by
  simp only [eventTmpl, tmaTmpl, bind, Except.bind, pure, Except.pure, ofExec] at hf
  cases cl <;> simp only [↓reduceIte, Bool.false_eq_true] at hf
  · cases h1 : mbarLoc L g t base off with
    | error f => rw [h1] at hf; exact (fires_widen_ub hf).elim
    | ok m =>
      rw [h1] at hf
      cases h2 : readBits L g t 32 tx with
      | error f => rw [h2] at hf; exact (fires_widen_ub hf).elim
      | ok bt =>
        rw [h2] at hf
        cases h3 : readBits L g t 32 count with
        | error f => rw [h3] at hf; exact (fires_widen_ub hf).elim
        | ok bc =>
          rw [h3] at hf; dsimp only at hf; unfold widenMbarScope at hf
          cases rel <;> cases sc <;> split_ifs at hf <;>
            (dsimp only [Fires] at hf; exact Option.some.inj hf.2)
  · cases h1 : mbarClusterLoc L g t base off with
    | error f => rw [h1] at hf; exact (fires_widen_ub hf).elim
    | ok m =>
      rw [h1] at hf
      cases h2 : readBits L g t 32 tx with
      | error f => rw [h2] at hf; exact (fires_widen_ub hf).elim
      | ok bt =>
        rw [h2] at hf
        cases h3 : readBits L g t 32 count with
        | error f => rw [h3] at hf; exact (fires_widen_ub hf).elim
        | ok bc =>
          rw [h3] at hf; dsimp only at hf; unfold widenMbarScope at hf
          cases rel <;> cases sc <;> split_ifs at hf <;>
            (dsimp only [Fires] at hf; exact Option.some.inj hf.2)

private theorem fires_mbarWait_cont {L : Launch} {g pc p base : Nat} {off : Int}
    {par : Opnd} {acq : Bool} {sc : MbarScope} {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.mbarWait p base off par acq sc)) e (some u)) :
    ∃ m q ok acq' sc', e = ⟨pc, .wait m q ok acq' sc'⟩ ∧
      u = PTX.next (setReg t p (.pred ok)) := by
  simp only [eventTmpl, tmaTmpl, bind, Except.bind, pure, Except.pure, ofExec] at hf
  cases h1 : mbarLoc L g t base off with
  | error f => rw [h1] at hf; exact (fires_widen_ub hf).elim
  | ok m =>
    rw [h1] at hf
    cases h2 : readBits L g t 32 par with
    | error f => rw [h2] at hf; exact (fires_widen_ub hf).elim
    | ok bv =>
      rw [h2] at hf; dsimp only at hf
      unfold widenMbarScope at hf
      cases acq <;> cases sc <;> split_ifs at hf <;>
        (dsimp only [Fires] at hf; obtain ⟨ok, he, hu⟩ := hf
         exact ⟨_, _, ok, _, _, he, Option.some.inj hu⟩)

private theorem fires_barSyncN_cont {L : Launch} {g pc : Nat} {idOp nOp : Opnd} {al : Bool}
    {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.barSyncN idOp nOp al)) e (some u)) :
    u = PTX.next t := by
  simp only [eventTmpl, barTmpl] at hf
  cases h1 : readBits L g t 32 idOp with
  | error f => rw [h1] at hf; dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
  | ok id =>
    rw [h1] at hf; dsimp only at hf
    split_ifs at hf
    · dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
    · cases h2 : readBits L g t 32 nOp with
      | error f => rw [h2] at hf; dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
      | ok n =>
        rw [h2] at hf; dsimp only at hf
        split_ifs at hf
        · dsimp only [Fires] at hf; exact Option.some.inj hf.2
        · dsimp only [Fires] at hf; exact Option.some.inj hf.2
        · dsimp only [Fires] at hf; exact absurd hf.2 (by simp)

private theorem fires_barArrive_cont {L : Launch} {g pc : Nat} {idOp nOp : Opnd} {al : Bool}
    {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.barArrive idOp nOp al)) e (some u)) :
    u = PTX.next t := by
  simp only [eventTmpl, barTmpl] at hf
  cases h1 : readBits L g t 32 idOp with
  | error f => rw [h1] at hf; dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
  | ok id =>
    rw [h1] at hf; dsimp only at hf
    split_ifs at hf
    · dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
    · cases h2 : readBits L g t 32 nOp with
      | error f => rw [h2] at hf; dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
      | ok n =>
        rw [h2] at hf; dsimp only at hf
        split_ifs at hf
        · dsimp only [Fires] at hf; exact Option.some.inj hf.2
        · dsimp only [Fires] at hf; exact Option.some.inj hf.2
        · dsimp only [Fires] at hf; exact absurd hf.2 (by simp)


/-! ## Shard lookup -/

private def sAt (pc : Nat) : Option Instr :=
  if Shard6.basePc ≤ pc then shardInstr Shard6.shardCode Shard6.basePc pc
  else if Shard5.basePc ≤ pc then shardInstr Shard5.shardCode Shard5.basePc pc
  else if Shard4.basePc ≤ pc then shardInstr Shard4.shardCode Shard4.basePc pc
  else shardInstr Shard3.shardCode Shard3.basePc pc

private theorem sAt_kernel {pc : Nat} {ins : Instr} (h : sAt pc = some ins) :
    kernel.code[pc]? = some ins := by
  unfold sAt at h
  split_ifs at h
  · exact shard_code Shard6.shardCode_ok h
  · exact shard_code Shard5.shardCode_ok h
  · exact shard_code Shard4.shardCode_ok h
  · exact shard_code Shard3.shardCode_ok h

/-! ## Register anchors -/

private theorem pairB_reg : ∀ c : Fin 4, ∀ j : Fin 16,
    rScorePair .bias c j = 7367 + 16 * c.val + j.val := by decide +kernel

private theorem halfB_reg : ∀ c : Fin 16, ∀ h : Fin 8,
    rBiasHalf true c h = 914 + 8 * c.val + 7 - h.val := by decide +kernel

private theorem dst_regs : dstAt 35 = 1062 ∧ dstAt 3592 = 7132 ∧ dstAt 3596 = 7896 ∧
    dstAt 5535 = 634 ∧ dstAt 5103 = 632 ∧ dstAt 4398 = 1230 := by decide +kernel


/-! ## Runs with the `%tid.x` move -/

/-- The items of a one-run chain. -/
private def runItems : List Piece → List Item
  | [.run its] => its
  | _ => []

/-- The item with its `%tid.x` value set to `s`. -/
private def setS (s : Nat) : Item → Item
  | .movS d sr _ => .movS d sr s
  | it => it

/-- No `fn` item; every special-register move reads `%tid.x`. -/
private def okS : Item → Bool
  | .fn .. => false
  | .movS _ sr _ => decide (sr = ⟨.tid, some .x⟩)
  | _ => true

private theorem itemOk_setS (code : Nat → Option Instr) (pc : Nat) (dm : List Nat) (s : Nat)
    (it : Item) : itemOk code pc dm (setS s it) = itemOk code pc dm it := by
  cases it <;> rfl

private theorem dom_setS (dm : List Nat) (s : Nat) (it : Item) :
    (setS s it).dom dm = it.dom dm := by
  cases it <;> rfl

private theorem runOk_setS (code : Nat → Option Instr) (s : Nat) :
    ∀ (its : List Item) (pc : Nat) (dm : List Nat),
      runOk code pc dm (its.map (setS s)) = runOk code pc dm its
  | [], _, _ => rfl
  | it :: its, pc, dm => by
    simp only [List.map_cons, runOk, itemOk_setS, dom_setS, runOk_setS code s its]

private theorem runFn_setS {L : Launch} {g : Nat} :
    ∀ (its : List Item) (pc : Nat), its.all okS = true →
      RunFn L g pc (its.map (setS (tidX L g)))
  | [], _, _ => trivial
  | it :: its, pc, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    refine ⟨?_, runFn_setS its (pc + 1) h.2⟩
    cases it <;> simp_all [okS, setS, Item.FnOk]
    rfl

/-- `pcsBA s` is one run, its `%tid.x` move reading `s`. -/
private theorem pcsBA_eq (s : Nat) : pcsBA s = [.run ((runItems (pcsBA 0)).map (setS s))] := by
  rfl

private theorem okBA : runOk sAt 5279 (7257 :: domBA) (runItems (pcsBA 0)) = true := by
  decide +kernel
private theorem okSBA : (runItems (pcsBA 0)).all okS = true := by decide +kernel
private theorem lenBA : 5279 + (runItems (pcsBA 0)).length = 5682 := by decide +kernel

/-- **The products, maximum and factor stretch** (pcs 5279 to 5682). -/
private theorem stepsBA {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepsTo L g 5279 5682 (7257 :: domBA) (inB p L g v)
      (runDom (7257 :: domBA) ((runItems (pcsBA 0)).map (setS (tidX L g))))
      (runW ((runItems (pcsBA 0)).map (setS (tidX L g)))) (vBA p L g v) := by
  have h := run_steps (L := L) (g := g) (fun _ _ h => sAt_kernel h)
    ((runItems (pcsBA 0)).map (setS (tidX L g))) 5279 (7257 :: domBA) (inB p L g v)
    (by rw [runOk_setS]; exact okBA) (by kernel_rfl) (runFn_setS _ _ okSBA)
  rw [List.length_map, lenBA] at h
  unfold vBA
  rw [pcsBA_eq]
  exact h


/-! ## The inputs of the Bias round's maximum stretch -/

private theorem memBA : ∀ r ∈ domBA, (7367 ≤ r ∧ r < 7431) ∨ (914 ≤ r ∧ r < 1042) ∨
    r = 1062 ∨ r = 7132 ∨ r = 7896 ∨ r = 7251 ∨ r = 7257 := by decide +kernel

private theorem pairs_of {v : V} {t : TState} (hP : ScorePairsPrefix .bias v 4 t) {r : Nat}
    (h1 : 7367 ≤ r) (h2 : r < 7431) : t.regs r = some (pairV v (r - 7367)) := by
  have hc : (r - 7367) / 16 < 4 := by omega
  have hj : (r - 7367) % 16 < 16 := Nat.mod_lt _ (by decide)
  have h := hP ⟨_, hc⟩ hc ⟨_, hj⟩
  rw [pairB_reg] at h
  have hr : 7367 + 16 * ((r - 7367) / 16) + (r - 7367) % 16 = r := by omega
  simp only [hr] at h
  rw [h]
  unfold pairV
  have he : (⟨(r - 7367) / 16 % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = ⟨_, hc⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hc)
  rw [he]

private theorem halves_of {v : V} {t : TState} (hH : BiasHalvesPrefix true v 16 t) {r : Nat}
    (h1 : 914 ≤ r) (h2 : r < 1042) :
    t.regs r = some (halfV v ((r - 914) / 8) (7 - (r - 914) % 8)) := by
  have hc : (r - 914) / 8 < 16 := by omega
  have hh : 7 - (r - 914) % 8 < 8 := by omega
  have h := hH ⟨_, hc⟩ hc ⟨_, hh⟩
  rw [halfB_reg] at h
  have hr : 914 + 8 * ((r - 914) / 8) + 7 - (7 - (r - 914) % 8) = r := by omega
  simp only [hr] at h
  rw [h]
  unfold halfV
  have he : (⟨(r - 914) / 8 % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = ⟨_, hc⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hc)
  rw [he]

private theorem inB_of {p : Params} {L : Launch} {g : Nat} {v : V} {t : TState}
    (hP : ScorePairsPrefix .bias v 4 t) (hH : BiasHalvesPrefix true v 16 t)
    (h1062 : t.regs 1062 = some (b32 (g % L.block / 32)))
    (h7132 : t.regs 7132 = some (w32 (paramW p.scaleLog2Bits)))
    (h7896 : t.regs 7896 =
      some (joinValue (w32 (paramW p.invScaleBits)) (w32 (paramW p.invScaleBits))))
    (h7251 : t.regs 7251 = some v.m) (h7257 : t.regs 7257 = some v.l) :
    ∀ r ∈ domBA, t.regs r = some (inB p L g v r) := by
  intro r hr
  rcases memBA r hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl | rfl | rfl | rfl | rfl
  · rw [pairs_of hP h1 h2]; unfold inB; simp [h1, h2]
  · rw [halves_of hH h1 h2]; unfold inB
    have : ¬ (7367 ≤ r ∧ r < 7431) := by omega
    simp [this, h1, h2]
  all_goals first
    | (rw [h1062]; rfl) | (rw [h7132]; rfl) | (rw [h7896]; rfl) | (rw [h7251]; rfl)
    | (rw [h7257]; rfl)


/-! ## `barr true` → `stat false` -/

private theorem trkSB_dom : ∀ r ∈ trkSB, r ∈ runDom (7257 :: domBA) (runItems (pcsBA 0)) := by
  decide +kernel

private theorem runDom_setS (s : Nat) : ∀ (its : List Item) (dm : List Nat),
    runDom dm (its.map (setS s)) = runDom dm its
  | [], _ => rfl
  | it :: its, dm => by simp only [List.map_cons, runDom, dom_setS, runDom_setS s its]

private theorem stop5682 : ∃ op, kernel.code[5682]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  ⟨_, Shard5.code_store_12, rfl⟩

/-- A stretch to `stat false` (pc 5682) ending with the maximum stretch's values gives the
tracked registers of `stat false`. -/
private theorem trk_statB {p : Params} {L : Launch} {g : Nat} {v : V} {pc : Nat}
    {dom dom' W : List Nat} {V0 : Nat → Value}
    (h : StepsTo L g pc 5682 dom V0 dom' W (vBA p L g v)) (hdom : ∀ r ∈ trkSB, r ∈ dom')
    {u : TState} (hpc : u.pc = pc) (hsub : u.sub = 0) (hacc : u.acc = []) (hf : u.fault = none)
    (hd : ∀ r ∈ dom, u.regs r = some (V0 r)) :
    (∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
      Stops kernel Assumptions.all L g t' → Trk p L g (D.mk' (.stat false) v) t') ∨
      Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
  obtain ⟨op, hstop, hloc⟩ := stop5682
  refine StepsTo.data h hstop hloc hpc hsub hacc hf hd ?_
  intro t' _ _ _ _ _ hdom' r hr
  exact hdom' r (hdom r hr)

private theorem stepsBA_dom : ∀ r ∈ trkSB,
    r ∈ runDom (7257 :: domBA) ((runItems (pcsBA 0)).map (setS s)) := by
  intro r hr; rw [runDom_setS]; exact trkSB_dom r hr

/-- The facts at a Bias round's barrier states: the maximum stretch's inputs, the lane-0 test,
the tracked registers. -/
private theorem barB_facts {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {acc : List Value} {t : TState} {site : Site} (hs : site = .bsync true ∨ site = .barr true)
    (hat : (code p L g).AtD ⟨site, v, k, acc⟩ t) :
    (∀ r ∈ 7257 :: domBA, t.regs r = some (inB p L g v r)) ∧
    t.regs 632 = some (.pred (scmpi .ne .b (andi (tidW L g) 31) 0)) ∧
    t.regs 7251 = some v.m ∧ t.regs 7256 = some v.m ∧ t.regs 7257 = some v.l := by
  rcases hs with rfl | rfl
  all_goals
    obtain ⟨⟨-, -, -, -, hst, hsr⟩, ⟨hP, hH, -⟩, htr⟩ := hat
    obtain ⟨-, -, -, -, -, hb⟩ := hsr
    obtain ⟨-, h5103, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h3592, h3596, -⟩ := hb
    obtain ⟨h35, h3592', h3596', -, h5103', -⟩ := dst_regs
    have h1062 := hst.1
    rw [h35] at h1062
    rw [h3592'] at h3592
    rw [h3596'] at h3596
    rw [h5103'] at h5103
    have h7251 : t.regs 7251 = some v.m := htr 7251 (by simp [trk])
    have h7256 : t.regs 7256 = some v.m := htr 7256 (by simp [trk])
    have h7257 : t.regs 7257 = some v.l := htr 7257 (by simp [trk])
    refine ⟨?_, h5103, h7251, h7256, h7257⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · rw [h7257]; rfl
    · exact inB_of hP hH h1062 h3592 h3596 h7251 h7257 r hr

private theorem inv_first {s : Site} {v : V} {k : Fin 4} {acc : List Value}
    (hb : ∀ b c, s ≠ .bld b c) (hm : ∀ k acc, ¬ Control.midOk s k acc)
    (hi : Control.Inv (erase ⟨s, v, k, acc⟩)) : k = 0 ∧ acc = [] := by
  unfold Control.Inv erase at hi
  split at hi
  · rename_i b c h; exact absurd h (hb b c)
  · rcases hi with ⟨h1, h2, -⟩ | h
    · exact ⟨h1, h2⟩
    · exact absurd h (hm _ _)

private theorem trkStep_barr_true {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    (_hg : g < L.threads) (_hw : g % L.block / 32 < 8) (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.barr true, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_mbarArrive_13)
  obtain rfl := fires_mbarArrive_cont hf
  simp only [code, succ, dataTag, Control.succ, erase, Option.map_some, Option.some.injEq] at hn
  subst hn
  obtain ⟨rfl, rfl⟩ := inv_first (s := .barr true) (v := v) (fun _ _ h => by cases h)
    (fun _ _ h => by simp [Control.midOk] at h) hi
  obtain ⟨hd, -⟩ := barB_facts (.inr rfl) hat
  obtain ⟨⟨hpc, hfl, hsub, hacc, -⟩, -⟩ := hat
  have hpc' : t.pc = 5278 := hpc
  refine (trk_statB (stepsBA (p := p) v) stepsBA_dom
    (u := PTX.next (mbarStateDest t (some 8315))) (by simp [PTX.next, hpc'])
    (by simpa [PTX.next, mbarStateDest, erase] using hsub)
    (by simpa [PTX.next, mbarStateDest, erase] using hacc)
    (by simpa [PTX.next, mbarStateDest] using hfl) ?_).imp (fun h t' hr hs _ => h t' hr hs) id
  intro r hr
  have hne : r ≠ 8315 := by
    intro h; subst h; revert hr; decide +kernel
  simp only [PTX.next, mbarStateDest, Function.update_of_ne hne]
  exact hd r hr

/-! ## `bsync true` -/

private theorem br5272 :
    sAt 5272 = some ⟨some (632, false), .bra 5279 false⟩ := by rfl


private def itB5273 : List Item := [.opq [633], .opq [1051], .opq [4236], .opq [4237], .opq [4238]]

private theorem okB5273 : runOk sAt 5273 [632, 7251, 7256, 7257] itB5273 = true := by
  decide +kernel

private theorem stop5278 : ∃ op, kernel.code[5278]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  ⟨_, Shard4.code_mbarArrive_13, rfl⟩

private theorem notMem632 : ∀ r ∈ 7257 :: domBA, r ≠ 632 := by decide +kernel

private theorem trkStep_bsync_true {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    (_hg : g < L.threads) (_hw : g % L.block / 32 < 8) (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.bsync true, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_bar_7)
  obtain rfl := fires_barSyncN_cont hf
  obtain ⟨rfl, rfl⟩ := inv_first (s := .bsync true) (v := v) (fun _ _ h => by cases h)
    (fun _ _ h => by simp [Control.midOk] at h) hi
  obtain ⟨hd, h632, h7251, h7256, h7257⟩ := barB_facts (.inl rfl) hat
  obtain ⟨⟨hpc, hfl, hsub, hacc, -⟩, -⟩ := hat
  have hpc' : t.pc = 5271 := hpc
  have hsub' : t.sub = 0 := by simpa [erase] using hsub
  have hacc' : t.acc = [] := by simpa [erase] using hacc
  simp only [code, succ, dataTag, Control.succ, erase, Option.map_some, Option.some.injEq] at hn
  subst hn
  have hcode := fun pc ins (h : sAt pc = some ins) => sAt_kernel h
  by_cases hl : scmpi .ne .b (andi (tidW L g) 31) 0 = true
  · simp only [Control.D.ite, hl, ↓reduceIte]
    let V' : Nat → Value := fun r => if r = 632 then .pred true else inB p L g v r
    have h1 : StepsTo L g 5272 5279 (632 :: 7257 :: domBA) V' (632 :: 7257 :: domBA) [] V' :=
      br_steps (taken := true) hcode br5272 (by decide) List.mem_cons_self (by simp [V'])
    have h2 := ((stepsBA (p := p) (L := L) (g := g) v).congr (V₀ := V')
      (fun r hr => ite_eq_right_iff.mpr fun h => absurd h (notMem632 r hr))).of_dom
      (dom₀ := 632 :: 7257 :: domBA) (fun r hr => List.mem_cons_of_mem 632 hr)
    refine (trk_statB (h1.comp h2) stepsBA_dom (u := PTX.next t) (by simp [PTX.next, hpc'])
      hsub' hacc' hfl ?_).imp (fun h t' hr hs _ => h t' hr hs) id
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · simp only [PTX.next, V', ↓reduceIte, h632, hl]
    · simp only [PTX.next, V', notMem632 r hr, ↓reduceIte]; exact hd r hr
  · simp only [Control.D.ite, hl, Bool.false_eq_true, ↓reduceIte]
    have hl' : scmpi .ne .b (andi (tidW L g) 31) 0 = false := by simpa using hl
    let V' : Nat → Value := fun r => if r = 632 then .pred false
      else if r = 7257 then v.l else v.m
    have h1 : StepsTo L g 5272 5273 [632, 7251, 7256, 7257] V' [632, 7251, 7256, 7257] [] V' :=
      br_steps (taken := false) hcode br5272 (by decide) (by simp) (by simp [V'])
    have h2 := run_steps (L := L) (g := g) hcode itB5273 5273 _ V' okB5273 rfl
      (runFn_of_noFn _ _ rfl)
    obtain ⟨op, hstop, hloc⟩ := stop5278
    refine (StepsTo.data (h1.comp h2) hstop hloc (u := PTX.next t) (by simp [PTX.next, hpc'])
      hsub' hacc' hfl ?_ ?_).imp (fun h t' hr hs _ => h t' hr hs) id
    · intro r hr
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · simp only [PTX.next, V', ↓reduceIte, h632, hl']
      all_goals simp [PTX.next, V', h7251, h7256, h7257]
    · intro t' _ _ _ _ _ hdom r hr
      have hr' : r ∈ [7251, 7256, 7257] := hr
      have hm : r ∈ runDom [632, 7251, 7256, 7257] itB5273 :=
        (show ∀ r ∈ [7251, 7256, 7257], r ∈ runDom [632, 7251, 7256, 7257] itB5273 by
          decide +kernel) r hr'
      rw [hdom r hm]
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr'
      rcases hr' with rfl | rfl | rfl <;> rfl


/-! ## Chains of pieces: appends and decided chains -/

open PTX.Assumption (SegMatch CuteSlot)

private theorem chainV_append (V : Nat → Value) : ∀ (a b : List Piece),
    chainV V (a ++ b) = chainV (chainV V a) b
  | [], _ => rfl
  | p :: a, b => chainV_append (p.apply V) a b

private theorem chainOk_append {code : Nat → Option Instr} {L : Launch} {g : Nat} :
    ∀ (a b : List Piece) (pc : Nat) (dm : List Nat) (V : Nat → Value),
      ChainOk code L g pc dm V a →
      ChainOk code L g (chainStop pc a) (chainDom dm a) (chainV V a) b →
      ChainOk code L g pc dm V (a ++ b)
  | [], _, _, _, _, _, h => h
  | _ :: a, b, _, _, _, ⟨h1, h2⟩, h => ⟨h1, chainOk_append a b _ _ _ h2 h⟩

/-- A chain of runs whose items need no value premise, software `exp2` instances and jumps,
decided (the instances' matches are a separate premise, `swList`). -/
private def okB2 (code : Nat → Option Instr) : Nat → List Nat → List Piece → Bool
  | _, _, [] => true
  | pc, dm, .run items :: ps => runOk code pc dm items && items.all reqFree && noFn items &&
      okB2 code (pc + items.length) (runDom dm items) ps
  | pc, dm, .jump tgt :: ps => jumpOk code pc tgt && okB2 code tgt dm ps
  | pc, dm, .sw m :: ps => swOk code pc dm m && okB2 code m.stop ((Piece.sw m).dom dm) ps
  | _, _, .br .. :: _ => false

/-- The software `exp2` instances of a chain with their `pc`s. -/
private def swList : Nat → List Piece → List (Nat × SegMatch CuteSlot)
  | _, [] => []
  | pc, .sw m :: ps => (pc, m) :: swList m.stop ps
  | pc, .run items :: ps => swList (pc + items.length) ps
  | _, .jump tgt :: ps => swList tgt ps
  | pc, .br p n tgt tk :: ps => swList ((Piece.br p n tgt tk).stop pc) ps

private theorem chainOk_of_okB2 {code : Nat → Option Instr} {L : Launch} {g : Nat} :
    ∀ (pc : Nat) (dm : List Nat) (V : Nat → Value) (ps : List Piece),
      okB2 code pc dm ps = true →
      (∀ q ∈ swList pc ps, PTX.Assumption.cuteExp2.matchAt kernel q.1 = some q.2) →
      ChainOk code L g pc dm V ps
  | _, _, _, [], _, _ => trivial
  | pc, dm, V, .run items :: ps, h, hm => by
    simp only [okB2, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    exact ⟨⟨h1, runReq_of_free V items h2, runFn_of_noFn pc items h3⟩,
      chainOk_of_okB2 _ _ _ ps h4 hm⟩
  | pc, dm, V, .jump tgt :: ps, h, hm => by
    simp only [okB2, Bool.and_eq_true] at h
    exact ⟨h.1, chainOk_of_okB2 _ _ _ ps h.2 hm⟩
  | pc, dm, V, .sw m :: ps, h, hm => by
    simp only [okB2, Bool.and_eq_true] at h
    exact ⟨⟨h.1, hm (pc, m) List.mem_cons_self⟩,
      chainOk_of_okB2 _ _ _ ps h.2 fun q hq => hm q (List.mem_cons_of_mem _ hq)⟩
  | _, _, _, .br .. :: _, h, _ => by simp [okB2] at h

/-- A chain without software `exp2` instances. -/
private theorem chainOk_of_okB {code : Nat → Option Instr} {L : Launch} {g : Nat} {pc : Nat}
    {dm : List Nat} {V : Nat → Value} {ps : List Piece} (h : okB2 code pc dm ps = true)
    (hs : swList pc ps = []) : ChainOk code L g pc dm V ps :=
  chainOk_of_okB2 pc dm V ps h fun q hq => by rw [hs] at hq; cases hq

/-! ## `narr .bias` → `pst .bias 0`: the exponent stretch -/

/-- The registers the exponent stretch starts from. -/
private def domNB : List Nat := 7132 :: 1230 :: 634 :: trkSB

/-- The exponent stretch with its path. -/
private def psB (s : Nat) (b : Bool) : List Piece :=
  if b then pcsBB ++ .br 634 false 5977 true :: (pcsBpB ++ pcsBC s)
  else pcsBB ++ .br 634 false 5977 false :: ((pcsBpA ++ [.jump 6299]) ++ pcsBC s)

private theorem vB0_eq (p : Params) (L : Launch) (g : Nat) (v : V) (b : Bool)
    (hb : bPath p L g v = b) : vB0 p L g v = chainV (inBB p L g v) (psB (tidX L g) b) := by
  unfold vB0 psB
  rw [hb]
  cases b <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.cons_append,
      List.nil_append]

private theorem pcsBC_eq (s : Nat) : pcsBC s = [.run ((runItems (pcsBC 0)).map (setS s))] := by
  rfl

private theorem bb_ok : okB2 sAt 5684 domNB pcsBB = true := by decide +kernel
private theorem bb_sw : swList 5684 pcsBB = [] := by decide +kernel
private theorem bb_stop : chainStop 5684 pcsBB = 5815 := by decide +kernel
private theorem br_okF : brOk sAt 5815 634 false 5977 (chainDom domNB pcsBB) = true := by
  decide +kernel
private theorem bpA_ok : okB2 sAt 5816 (chainDom domNB pcsBB) (pcsBpA ++ [.jump 6299]) =
    true := by decide +kernel
private theorem bpA_sw : swList 5816 (pcsBpA ++ [.jump 6299]) = [] := by decide +kernel
private theorem bpA_stop : chainStop 5816 (pcsBpA ++ [.jump 6299]) = 6299 := by decide +kernel
private theorem bpB_ok : okB2 sAt 5977 (chainDom domNB pcsBB) pcsBpB = true := by decide +kernel
private theorem bpB_stop : chainStop 5977 pcsBpB = 6299 := by decide +kernel
private theorem bc_okF : runOk sAt 6299 (chainDom (chainDom domNB pcsBB)
    (pcsBpA ++ [.jump 6299])) (runItems (pcsBC 0)) = true := by decide +kernel
private theorem bc_okT : runOk sAt 6299 (chainDom (chainDom domNB pcsBB) pcsBpB)
    (runItems (pcsBC 0)) = true := by decide +kernel
private theorem bc_okS : (runItems (pcsBC 0)).all okS = true := by decide +kernel
private theorem stopF : chainStop 5684 (psB 0 false) = 6508 := by decide +kernel
private theorem stopT : chainStop 5684 (psB 0 true) = 6508 := by decide +kernel
private theorem domF : (trk (.pst .bias 0)).all (chainDom domNB (psB 0 false)).contains = true :=
  by decide +kernel
private theorem domT : (trk (.pst .bias 0)).all (chainDom domNB (psB 0 true)).contains = true :=
  by decide +kernel

private theorem bpB_sw : ∀ q ∈ swList 5977 pcsBpB,
    PTX.Assumption.cuteExp2.matchAt kernel q.1 = some q.2 := by
  have h : swList 5977 pcsBpB = [(6059, m6059), (6091, m6091), (6131, m6131), (6153, m6153),
      (6193, m6193), (6215, m6215), (6255, m6255), (6277, m6277)] := rfl
  intro q hq
  rw [h] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [swMatch_6059, swMatch_6091, swMatch_6131, swMatch_6153, swMatch_6193, swMatch_6215,
    swMatch_6255, swMatch_6277]

private theorem vBA_7132 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 7132 = w32 (paramW p.scaleLog2Bits) := by kernel_rfl

private theorem bb_634 (p : Params) (L : Launch) (g : Nat) (v : V) :
    chainV (inBB p L g v) pcsBB 634 = .pred (bPath p L g v) := by kernel_rfl

private theorem trkSB_ne : ∀ r ∈ trkSB, r ≠ 1230 ∧ r ≠ 634 := by decide +kernel

private theorem bc_chain {L : Launch} {g : Nat} {V : Nat → Value} {dm : List Nat}
    (hok : runOk sAt 6299 dm (runItems (pcsBC 0)) = true) :
    ChainOk sAt L g 6299 dm V (pcsBC (tidX L g)) := by
  rw [pcsBC_eq]
  exact ⟨⟨by rw [runOk_setS]; exact hok, by kernel_rfl, runFn_setS _ _ bc_okS⟩, trivial⟩

private theorem tailF {L : Launch} {g : Nat} (V : Nat → Value) :
    ChainOk sAt L g 5816 (chainDom domNB pcsBB) V ((pcsBpA ++ [.jump 6299]) ++ pcsBC (tidX L g)) :=
  chainOk_append _ _ _ _ _ (chainOk_of_okB bpA_ok bpA_sw) (by rw [bpA_stop]; exact bc_chain bc_okF)

private theorem tailT {L : Launch} {g : Nat} (V : Nat → Value) :
    ChainOk sAt L g 5977 (chainDom domNB pcsBB) V (pcsBpB ++ pcsBC (tidX L g)) :=
  chainOk_append _ _ _ _ _ (chainOk_of_okB2 _ _ _ _ bpB_ok bpB_sw)
    (by rw [bpB_stop]; exact bc_chain bc_okT)

private theorem chainOk_B (p : Params) (L : Launch) (g : Nat) (v : V) (b : Bool)
    (hb : chainV (inBB p L g v) pcsBB 634 = .pred b) :
    ChainOk sAt L g 5684 domNB (inBB p L g v) (psB (tidX L g) b) := by
  cases b
  · refine chainOk_append _ _ _ _ _ (chainOk_of_okB bb_ok bb_sw) ?_
    rw [bb_stop]
    exact ⟨⟨br_okF, by rw [hb]; rfl⟩, tailF _⟩
  · refine chainOk_append _ _ _ _ _ (chainOk_of_okB bb_ok bb_sw) ?_
    rw [bb_stop]
    exact ⟨⟨br_okF, by rw [hb]; rfl⟩, tailT _⟩

private theorem stop6508 : ∃ op, kernel.code[6508]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  ⟨_, Shard5.code_tc_29, rfl⟩

private theorem stopB (s : Nat) (b : Bool) : chainStop 5684 (psB s b) = 6508 := by
  cases b
  · exact stopF
  · exact stopT

private theorem domB (s : Nat) (b : Bool) :
    (trk (.pst .bias 0)).all (chainDom domNB (psB s b)).contains = true := by
  cases b
  · exact domF
  · exact domT


private theorem rtg_stuckP {L : Launch} {g : Nat} {u t' : TState} {op : Op}
    (hc : kernel.code[u.pc]? = some ⟨none, op⟩) (hl : op.isLocal = false)
    (hf : u.fault = none) (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t') :
    t' = u := by
  rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨x, hx, -⟩
  · rfl
  · exfalso
    unfold Tau out at hx
    simp [hf, hc, guardHolds, pure, Except.pure, hl] at hx

private theorem evAtP {pc : Nat}
    (h : (sAt pc).map (fun i => (i.guard.isNone, i.op.isLocal)) = some (true, false)) :
    ∃ op, kernel.code[pc]? = some ⟨none, op⟩ ∧ op.isLocal = false := by
  cases hs : sAt pc with
  | none => rw [hs] at h; cases h
  | some ins =>
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨gd, op⟩ := ins
    simp only [Option.isNone_iff_eq_none] at h
    obtain ⟨rfl, hl⟩ := h
    exact ⟨op, sAt_kernel hs, hl⟩

/-! ## Runs: appends and frames -/

private theorem runV_appendB (V : Nat → Value) : ∀ (a b : List Item),
    runV V (a ++ b) = runV (runV V a) b
  | [], _ => rfl
  | it :: a, b => runV_appendB (it.upd V) a b

/-- The row-sum stretch before the round-end test (pcs 6561 to 6650). -/
private def preBE : List Item := (runItems pcsBE).take 90

/-- The row-sum stretch with the round-end test's predicate opaque. -/
private def itsBE : List Item := preBE ++ [.opq [642], .mov 7251 7256]

private theorem dropBE (X : Nat → Value) : runV X ((runItems pcsBE).drop 90) 7257 = X 7257 := by
  kernel_rfl

private theorem vBE_run (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBE p L g v = runV (vB3 p L g v) (runItems pcsBE) := rfl

private theorem vBE_7257 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBE p L g v 7257 = runV (vB3 p L g v) preBE 7257 := by
  rw [vBE_run, ← List.take_append_drop 90 (runItems pcsBE), runV_appendB, dropBE]
  rfl

private theorem preBE_7256 (W : Nat → Value) : runV W preBE 7256 = W 7256 := by kernel_rfl

private theorem itsBE_7257 (W : Nat → Value) : runV W itsBE 7257 = runV W preBE 7257 := by
  unfold itsBE; rw [runV_appendB]; rfl
private theorem itsBE_7256 (W : Nat → Value) : runV W itsBE 7256 = W 7256 := by
  unfold itsBE; rw [runV_appendB, ← preBE_7256 W]; rfl
private theorem itsBE_7251 (W : Nat → Value) : runV W itsBE 7251 = W 7256 := by
  unfold itsBE; rw [runV_appendB, ← preBE_7256 W]; rfl

private theorem bu1_7256 (W : Nat → Value) : chainV W pcsBU1 7256 = W 7256 := by kernel_rfl
private theorem bu2_7256 (W : Nat → Value) : chainV W pcsBU2 7256 = W 7256 := by kernel_rfl
private theorem bu3_7256 (W : Nat → Value) : chainV W pcsBU3 7256 = W 7256 := by kernel_rfl
private theorem psBT_7256 (W : Nat → Value) (s : Nat) : chainV W (psB s true) 7256 = W 7256 := by
  kernel_rfl
private theorem psBF_7256 (W : Nat → Value) (s : Nat) : chainV W (psB s false) 7256 = W 7256 := by
  kernel_rfl

private theorem vB3_def (p : Params) (L : Launch) (g : Nat) (v : V) :
    vB3 p L g v = chainV (vB2 p L g v) pcsBU3 := by
  unfold vB3; rfl
private theorem vB2_def (p : Params) (L : Launch) (g : Nat) (v : V) :
    vB2 p L g v = chainV (vB1 p L g v) pcsBU2 := by
  unfold vB2; rfl
private theorem vB1_def (p : Params) (L : Launch) (g : Nat) (v : V) :
    vB1 p L g v = chainV (vB0 p L g v) pcsBU1 := by
  unfold vB1; rfl

private theorem vB3_7256 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vB3 p L g v 7256 = vBA p L g v 7256 := by
  rw [vB3_def, bu3_7256, vB2_def, bu2_7256, vB1_def, bu1_7256]
  obtain ⟨b, hb⟩ : ∃ b, bPath p L g v = b := ⟨_, rfl⟩
  rw [vB0_eq p L g v b hb]
  have h : inBB p L g v 7256 = vBA p L g v 7256 := by simp [inBB]
  cases b
  · rw [psBF_7256, h]
  · rw [psBT_7256, h]

/-! ## The round end -/

private theorem rtg_after {L : Launch} {g : Nat} {a b c : TState}
    (hab : Relation.ReflTransGen (Tau kernel Assumptions.all L g) a b)
    (hac : Relation.ReflTransGen (Tau kernel Assumptions.all L g) a c)
    (hc : Stops kernel Assumptions.all L g c) :
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) b c := by
  rcases rtg_tau_total hab hac with h | h
  · exact h
  · rcases Relation.ReflTransGen.cases_head h with rfl | ⟨d, hd, -⟩
    · exact .refl
    · exact absurd hd (not_tau_of_stops hc)

private theorem dead_mono {L : Launch} {g : Nat} {a b : TState}
    (hab : Relation.ReflTransGen (Tau kernel Assumptions.all L g) a b)
    (hd : Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) b) :
    Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) a := by
  obtain ⟨u, f, hu, ho⟩ := hd
  exact ⟨u, f, hab.trans hu, ho⟩

/-- A guarded branch steps to its target or the next instruction (or the thread is dead). -/
private theorem bra_tau {L : Launch} {g : Nat} {t : TState} {p tgt : Nat} {neg uni : Bool}
    (hk : kernel.code[t.pc]? = some ⟨some (p, neg), .bra tgt uni⟩)
    (hpc : t.pc ∉ Assumptions.swExp2Sites) (hf : t.fault = none) (hsub : t.sub = 0)
    (hacc : t.acc = []) :
    (Tau kernel Assumptions.all L g t { t with pc := tgt }) ∨
      (Tau kernel Assumptions.all L g t { t with pc := t.pc + 1 }) ∨
      Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t := by
  cases hg : guardHolds t (some (p, neg)) with
  | error f =>
    exact .inr (.inr (Machine.dead_of_ub (f := f) (by simp [out, hf, hk, hg])))
  | ok b =>
    cases b with
    | false =>
      have ht : Tau kernel Assumptions.all L g t (skip t) := by
        simp [Tau, out, hf, hk, hg]
      refine .inr (.inl ?_)
      have : skip t = { t with pc := t.pc + 1 } := by
        simp only [skip, hsub, hacc]
      rwa [this] at ht
    | true =>
      refine .inl ?_
      simp only [Tau, out, hf, hk, hg]
      simp [execA_core hpc (op := .bra tgt uni) rfl, V5.Cert.execLocal_bra, Op.isLocal, pure,
        Except.pure, hf]

/-- The successor of a state with a local step on the way to a stop. -/
private theorem rtg_next {L : Launch} {g : Nat} {a x c : TState}
    (hax : Tau kernel Assumptions.all L g a x)
    (hac : Relation.ReflTransGen (Tau kernel Assumptions.all L g) a c)
    (hc : Stops kernel Assumptions.all L g c) :
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) x c :=
  rtg_after (.single hax) hac hc

private theorem code6653 : sAt 6653 = some ⟨some (642, false), .bra 5032 false⟩ := by rfl
private theorem code6656 : sAt 6656 = some ⟨some (643, false), .bra 7605 false⟩ := by rfl
private theorem nsw6653 : 6653 ∉ Assumptions.swExp2Sites := by decide +kernel
private theorem nsw6656 : 6656 ∉ Assumptions.swExp2Sites := by decide +kernel
private theorem ev5109 : ∃ op, kernel.code[5109]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAtP (by decide +kernel)
private theorem ev7614 : ∃ op, kernel.code[7614]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAtP (by decide +kernel)
private theorem ev6676 : ∃ op, kernel.code[6676]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAtP (by decide +kernel)

private def itsT1 : List Item := [.opq [1491], .opq [643]]
private def itsT2 : List Item := [.opq [7254], .opq [7133], .opq [8692], .mov 7255 7256,
  .opq [644], .opq [5176], .opq [5177], .opq [5178], .opq [5179], .opq [5180], .opq [5181],
  .opq [5182], .opq [5183], .opq [5184], .opq [5185], .opq [1055], .opq [5186], .opq [5187],
  .opq [5126]]
private def itsA : List Item := [.opq [631], .opq [3966], .opq [3967], .opq [3968],
  .opq [3969], .opq [3970], .opq [3971], .opq [3972], .opq [3973], .opq [3974], .opq [3975],
  .opq [3976], .opq [3977], .opq [3978], .opq [3979], .opq [3980], .opq [3981], .opq [3982],
  .opq [3983], .opq [3984], .opq [3985], .opq [3986], .opq [3987], .opq [3988], .opq [3989],
  .opq [3990], .opq [3991], .opq [3992], .opq [3993], .opq [3994], .opq [3995], .opq [3996],
  .opq [3997], .opq [3998], .opq [3999], .opq [4000], .opq [4001], .opq [4002], .opq [4003],
  .opq [4004], .opq [4005], .opq [4006], .opq [4007], .opq [4008], .opq [4009], .opq [4010],
  .opq [4011], .opq [4012], .opq [4013], .opq [4014], .opq [4015], .opq [4016], .opq [4017],
  .opq [4018], .opq [4019], .opq [4020], .opq [4021], .opq [4022], .opq [4023], .opq [4024],
  .opq [4025], .opq [4026], .opq [4027], .opq [4028], .opq [4029], .opq [4030], .opq [4031],
  .opq [4032], .opq [4033], .opq [4034], .opq [4035], .opq [632], .opq [7249], .opq [1050],
  .opq [4036], .opq [4037], .opq [3964]]
private def itsC : List Item := [.opq [7151], .opq [652], .opq [653], .opq [5809], .opq [5810],
  .opq [5811], .opq [5812], .opq [5813], .opq [5814]]
private theorem tA_ok : runOk sAt 5032 [7251, 7256, 7257] itsA = true := by decide +kernel
private theorem tC_ok : runOk sAt 7605 [7251, 7256, 7257] itsC = true := by decide +kernel
private theorem tA_dom : runDom [7251, 7256, 7257] itsA = [7251, 7256, 7257] := by decide +kernel
private theorem tC_dom : runDom [7251, 7256, 7257] itsC = [7251, 7256, 7257] := by decide +kernel
private theorem t1_ok : runOk sAt 6654 [7251, 7256, 7257] itsT1 = true := by decide +kernel
private theorem t2_ok : runOk sAt 6657 [7251, 7256, 7257] itsT2 = true := by decide +kernel
private theorem t1_dom : runDom [7251, 7256, 7257] itsT1 = [7251, 7256, 7257] := by decide +kernel
private theorem t2_dom : ∀ r ∈ [7255, 7256, 7257], r ∈ runDom [7251, 7256, 7257] itsT2 := by
  decide +kernel

/-- The registers of the round end. -/
private def endV (a c : Value) (r : Nat) : Value := if r = 7257 then c else a

/-- **The round end** (pc 6653): the branch back to the Bias rounds (5109), to the final
statistics (7614) or through the plain-round entry (6676, copying `%r6196` to `%r6195`). -/
private theorem tailB {L : Launch} {g : Nat} {u t1 t' : TState} {a c : Value}
    (hD : ¬ Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u)
    (h1 : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t1) (hpc : t1.pc = 6653)
    (hsub : t1.sub = 0) (hacc : t1.acc = []) (hf : t1.fault = none)
    (h7251 : t1.regs 7251 = some a) (h7256 : t1.regs 7256 = some a)
    (h7257 : t1.regs 7257 = some c)
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t')
    (hs : Stops kernel Assumptions.all L g t') :
    (t'.pc = 5109 ∨ t'.pc = 7614 ∨ t'.pc = 6676) ∧
      (∀ r ∈ [7251, 7256, 7257], t'.pc ≠ 6676 → t'.regs r = some (endV a c r)) ∧
      (∀ r ∈ [7255, 7256, 7257], t'.pc = 6676 → t'.regs r = some (endV a c r)) := by
  have h1t := rtg_after h1 hr hs
  have hk : kernel.code[t1.pc]? = some ⟨some (642, false), .bra 5032 false⟩ := by
    rw [hpc]; exact sAt_kernel code6653
  have hd1 : ∀ r ∈ [7251, 7256, 7257], t1.regs r = some (endV a c r) := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact h7251
    · exact h7256
    · exact h7257
  rcases bra_tau hk (by rw [hpc]; exact nsw6653) hf hsub hacc with ht | ht | hdd
  · -- back to the Bias rounds
    have hx := rtg_next ht h1t hs
    have hstA := run_steps (code := sAt) (L := L) (g := g) (fun _ _ h => sAt_kernel h) itsA
      5032 [7251, 7256, 7257] (endV a c) tA_ok rfl (runFn_of_noFn _ _ rfl)
    rcases hstA { t1 with pc := 5032 } rfl hsub hacc hf (fun r hr => hd1 r hr) with
      ⟨x2, hr2, hpc2, -, -, hf2, -, hd2⟩ | hdd
    swap
    · exact absurd (dead_mono (h1.tail ht) hdd) hD
    have hx2 := rtg_after hr2 hx hs
    have hpc2' : x2.pc = 5109 := hpc2
    rw [tA_dom] at hd2
    obtain ⟨op, hop, hl⟩ := ev5109
    obtain rfl := rtg_stuckP (u := x2) (by rw [hpc2']; exact hop) hl hf2 hx2
    exact ⟨.inl hpc2', fun r hr _ => hd2 r hr, fun _ _ h => by rw [hpc2'] at h; cases h⟩
  · have hx := rtg_next ht h1t hs
    set x1 : TState := { t1 with pc := t1.pc + 1 }
    let V : Nat → Value := endV a c
    have hst := run_steps (code := sAt) (L := L) (g := g) (fun _ _ h => sAt_kernel h) itsT1
      6654 [7251, 7256, 7257] V t1_ok rfl (runFn_of_noFn _ _ rfl)
    rcases hst x1 (by simp [x1, hpc]) hsub hacc hf (fun r hr => hd1 r hr) with
      ⟨x2, hr2, hpc2, hsub2, hacc2, hf2, -, hd2⟩ | hdd
    swap
    · exact absurd (dead_mono (h1.tail ht) hdd) hD
    have hx2 := rtg_after hr2 hx hs
    have hpc2' : x2.pc = 6656 := hpc2
    rw [t1_dom] at hd2
    have hk2 : kernel.code[x2.pc]? = some ⟨some (643, false), .bra 7605 false⟩ := by
      rw [hpc2']; exact sAt_kernel code6656
    rcases bra_tau hk2 (by rw [hpc2']; exact nsw6656) hf2 hsub2 hacc2 with ht2 | ht2 | hdd
    · have hx3 := rtg_next ht2 hx2 hs
      have hstC := run_steps (code := sAt) (L := L) (g := g) (fun _ _ h => sAt_kernel h) itsC
        7605 [7251, 7256, 7257] (endV a c) tC_ok rfl (runFn_of_noFn _ _ rfl)
      rcases hstC { x2 with pc := 7605 } rfl hsub2 hacc2 hf2 (fun r hr => hd2 r hr) with
        ⟨x4, hr4, hpc4, -, -, hf4, -, hd4⟩ | hdd
      swap
      · exact absurd (dead_mono ((h1.tail ht).trans (hr2.tail ht2)) hdd) hD
      have hx4 := rtg_after hr4 hx3 hs
      have hpc4' : x4.pc = 7614 := hpc4
      rw [tC_dom] at hd4
      obtain ⟨op, hop, hl⟩ := ev7614
      obtain rfl := rtg_stuckP (u := x4) (by rw [hpc4']; exact hop) hl hf4 hx4
      exact ⟨.inr (.inl hpc4'), fun r hr _ => hd4 r hr, fun _ _ h => by rw [hpc4'] at h; cases h⟩
    · have hx3 := rtg_next ht2 hx2 hs
      have hst2 := run_steps (code := sAt) (L := L) (g := g) (fun _ _ h => sAt_kernel h) itsT2
        6657 [7251, 7256, 7257] V t2_ok rfl (runFn_of_noFn _ _ rfl)
      rcases hst2 { x2 with pc := x2.pc + 1 } (by simp [hpc2']) hsub2 hacc2 hf2
        (fun r hr => hd2 r hr) with ⟨x4, hr4, hpc4, -, -, hf4, -, hd4⟩ | hdd
      swap
      · exact absurd (dead_mono ((h1.tail ht).trans (hr2.tail ht2)) hdd) hD
      have hx4 := rtg_after hr4 hx3 hs
      have hpc4' : x4.pc = 6676 := hpc4
      obtain ⟨op, hop, hl⟩ := ev6676
      obtain rfl := rtg_stuckP (u := x4) (by rw [hpc4']; exact hop) hl hf4 hx4
      refine ⟨.inr (.inr hpc4'), fun _ _ h => absurd hpc4' h, fun r hr _ => ?_⟩
      rw [hd4 r (t2_dom r hr)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> rfl
    · exact absurd (dead_mono ((h1.tail ht).trans hr2) hdd) hD
  · exact absurd (dead_mono h1 hdd) hD



private theorem tblB0 (p : Params) (L : Launch) (g : Nat) (w : V) :
    tbl p L g (.pst .bias 0) w = vB0 p L g w :=
  funext fun _ => by simp only [tbl.eq_def]
private theorem tblB1 (p : Params) (L : Launch) (g : Nat) (w : V) :
    tbl p L g (.pst .bias 1) w = vB1 p L g w := rfl
private theorem tblB2 (p : Params) (L : Launch) (g : Nat) (w : V) :
    tbl p L g (.pst .bias 2) w = vB2 p L g w := rfl

/-- The exponent stretch as a stretch. -/
private theorem stepsNB (p : Params) (L : Launch) (g : Nat) (v : V) (b : Bool)
    (hb : bPath p L g v = b) :
    StepsTo L g 5684 6508 domNB (inBB p L g v) (chainDom domNB (psB (tidX L g) b))
      (chainW (psB (tidX L g) b)) (vB0 p L g v) := by
  have h := chain_steps (code := sAt) (L := L) (g := g) (fun _ _ h => sAt_kernel h) _ _ _ _
    (chainOk_B p L g v b (by rw [bb_634, hb]))
  rw [stopB, ← vB0_eq p L g v b hb] at h
  exact h

/-- **`narr .bias`**: the exponent stretch (with its path branch) to the first P store. -/
private theorem trkStep_narr_bias {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    (_hg : g < L.threads) (_hw : g % L.block / 32 < 8) (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.narr .bias, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_bar_8)
  obtain rfl := fires_barArrive_cont hf
  simp only [code, succ, dataTag, Control.succ, erase, Option.map_some, Option.some.injEq] at hn
  subst hn
  obtain ⟨rfl, rfl⟩ := inv_first (s := .narr .bias) (v := v) (fun _ _ h => by cases h)
    (fun _ _ h => by simp [Control.midOk] at h) hi
  obtain ⟨⟨hpc, hfl, hsub, hacc, -, hsr⟩, hneg, htr⟩ := hat
  obtain ⟨-, -, -, -, -, hb⟩ := hsr
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h3592, -, -, -, -, -, -, h5535,
    -⟩ := hb
  obtain ⟨-, h3592', -, h5535', -, h4398⟩ := dst_regs
  rw [h3592'] at h3592
  rw [h5535'] at h5535
  have hpc' : t.pc = 5683 := hpc
  have h634 := h5535 (show 5535 < 5683 by decide)
  have hneg' : t.regs 1230 = some (negS p) := by
    have h : t.regs rNegScale = some (negS p) := hneg
    rwa [rNegScale, h4398] at h
  have hd : ∀ r ∈ domNB, (PTX.next t).regs r = some (inBB p L g v r) := by
    intro r hr
    simp only [domNB, List.mem_cons] at hr
    rcases hr with rfl | rfl | rfl | hr
    · rw [show (PTX.next t).regs 7132 = t.regs 7132 from rfl, h3592]
      simp only [inBB, show (7132 : Nat) ≠ 1230 by decide, show (7132 : Nat) ≠ 634 by decide,
        ↓reduceIte, vBA_7132]
    · exact hneg'
    · rw [show (PTX.next t).regs 634 = t.regs 634 from rfl, h634]; rfl
    · obtain ⟨h1, h2⟩ := trkSB_ne r hr
      simp only [inBB, h1, h2, ↓reduceIte]
      exact htr r hr
  have hst := stepsNB p L g v _ rfl
  obtain ⟨op, hop, hloc⟩ := stop6508
  have hsub' : (PTX.next t).sub = 0 := hsub
  have hacc' : (PTX.next t).acc = [] := hacc
  have hpcn : (PTX.next t).pc = 5684 := by
    rw [show (PTX.next t).pc = t.pc + 1 from rfl, hpc']
  refine (hst.data hop hloc hpcn hsub' hacc' hfl hd (P := Trk p L g (D.mk' (.pst .bias 0) v))
    (fun t' _ _ _ _ _ hdom r hr => ?_)).imp (fun h t' hr hs _ => h t' hr hs) id
  show t'.regs r = some (tbl p L g (.pst .bias 0) v r)
  rw [tblB0]
  exact hdom r (List.contains_iff_mem.mp (List.all_eq_true.mp (domB _ _) r hr))


/-! ## Generic tracked steps -/

/-- A state at an event instruction has no local step. -/
private theorem rtg_stuckB {L : Launch} {g : Nat} {u t' : TState} {op : Op}
    (hc : kernel.code[u.pc]? = some ⟨none, op⟩) (hl : op.isLocal = false)
    (hf : u.fault = none) (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t') :
    t' = u := by
  rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨x, hx, -⟩
  · rfl
  · exfalso
    unfold Tau out at hx
    simp [hf, hc, guardHolds, pure, Except.pure, hl] at hx

/-- An event instruction at `pc` (decided on the shards). -/
private theorem evAtB {pc : Nat}
    (h : (sAt pc).map (fun i => (i.guard.isNone, i.op.isLocal)) = some (true, false)) :
    ∃ op, kernel.code[pc]? = some ⟨none, op⟩ ∧ op.isLocal = false := by
  cases hs : sAt pc with
  | none => rw [hs] at h; cases h
  | some ins =>
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨gd, op⟩ := ins
    simp only [Option.isNone_iff_eq_none] at h
    obtain ⟨rfl, hl⟩ := h
    exact ⟨op, sAt_kernel hs, hl⟩

/-- A tracked step without local steps. -/
private theorem trk_stayB {p : Params} {L : Launch} {g : Nat} {d d' : D} {t u : TState} {op : Op}
    (hc : kernel.code[u.pc]? = some ⟨none, op⟩) (hl : op.isLocal = false)
    (hf : u.fault = none) (hreg : u.regs = t.regs) (ht : Trk p L g d t)
    (hsub : ∀ r ∈ trk d'.site, r ∈ trk d.site ∧ tbl p L g d'.site d'.v r = tbl p L g d.site d.v r) :
    ∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
      Stops kernel Assumptions.all L g t' → Trk p L g d' t' := by
  intro t' hr _ r hr'
  rw [rtg_stuckB hc hl hf hr, hreg, (hsub r hr').2]
  exact ht r (hsub r hr').1

/-- A tracked step along a decided chain from the source's tracked registers. -/
private theorem trk_chainB {p : Params} {L : Launch} {g : Nat} {d d' : D} {u : TState}
    {pc stop : Nat} {ps : List Piece} (hok : okB2 sAt pc (trk d.site) ps = true)
    (hsw : swList pc ps = []) (hstop : chainStop pc ps = stop)
    (hev : ∃ op, kernel.code[stop]? = some ⟨none, op⟩ ∧ op.isLocal = false)
    (hdom : (trk d'.site).all (chainDom (trk d.site) ps).contains = true)
    (htbl : ∀ r, tbl p L g d'.site d'.v r = chainV (tbl p L g d.site d.v) ps r)
    (hpc : u.pc = pc) (hsub : u.sub = 0) (hacc : u.acc = []) (hf : u.fault = none)
    (hd : ∀ r ∈ trk d.site, u.regs r = some (tbl p L g d.site d.v r)) :
    (∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
      Stops kernel Assumptions.all L g t' → Trk p L g d' t') ∨
      Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
  have hst := chain_steps (code := sAt) (L := L) (g := g) (fun _ _ h => sAt_kernel h) ps pc
    (trk d.site) (tbl p L g d.site d.v) (chainOk_of_okB hok hsw)
  rw [hstop] at hst
  obtain ⟨op, hop, hloc⟩ := hev
  exact hst.data hop hloc hpc hsub hacc hf hd (P := Trk p L g d')
    (fun t' _ _ _ _ _ hdm r hr => by
      rw [htbl]; exact hdm r (List.contains_iff_mem.mp (List.all_eq_true.mp hdom r hr)))

private theorem liftCtl_mkB (d : D) (s : Site) :
    liftCtl d (Control.D.mk' s d.v.ctl) = D.mk' s d.v := rfl

/-! ## The P part of the Bias round -/

private theorem hookB (pc : Nat) :
    Assumptions.all.any (·.tcStWaitLd pc) = Assumptions.delayedTmemSites.contains pc :=
  Assumptions.all_tcStWaitLd pc

private theorem bu1_ok : okB2 sAt 6509 (trk (.pst .bias 0)) pcsBU1 = true := by decide +kernel
private theorem bu2_ok : okB2 sAt 6518 (trk (.pst .bias 1)) pcsBU2 = true := by decide +kernel
private theorem bu3_ok : okB2 sAt 6533 (trk (.parr .bias)) pcsBU3 = true := by decide +kernel
private theorem bu1_sw : swList 6509 pcsBU1 = [] := by decide +kernel
private theorem bu2_sw : swList 6518 pcsBU2 = [] := by decide +kernel
private theorem bu3_sw : swList 6533 pcsBU3 = [] := by decide +kernel
private theorem bu1_stop : chainStop 6509 pcsBU1 = 6517 := by decide +kernel
private theorem bu2_stop : chainStop 6518 pcsBU2 = 6526 := by decide +kernel
private theorem bu3_stop : chainStop 6533 pcsBU3 = 6541 := by decide +kernel
private theorem bu1_dom :
    (trk (.pst .bias 1)).all (chainDom (trk (.pst .bias 0)) pcsBU1).contains = true := by
  decide +kernel
private theorem bu2_dom :
    (trk (.pst .bias 2)).all (chainDom (trk (.pst .bias 1)) pcsBU2).contains = true := by
  decide +kernel
private theorem bu3_dom :
    (trk (.pst .bias 3)).all (chainDom (trk (.parr .bias)) pcsBU3).contains = true := by
  decide +kernel
private theorem ev6517 : ∃ op, kernel.code[6517]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAtB (by decide +kernel)
private theorem ev6526 : ∃ op, kernel.code[6526]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAtB (by decide +kernel)
private theorem ev6527 : ∃ op, kernel.code[6527]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAtB (by decide +kernel)
private theorem ev6541 : ∃ op, kernel.code[6541]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAtB (by decide +kernel)
private theorem ev6542 : ∃ op, kernel.code[6542]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAtB (by decide +kernel)
private theorem hk6508 : Assumptions.delayedTmemSites.contains 6508 = true := by decide +kernel
private theorem hk6517 : Assumptions.delayedTmemSites.contains 6517 = false := by decide +kernel
private theorem hk6526 : Assumptions.delayedTmemSites.contains 6526 = false := by decide +kernel
private theorem hk6541 : Assumptions.delayedTmemSites.contains 6541 = false := by decide +kernel

private theorem pstB0 {p : Params} {L : Launch} {g : Nat} (v : V) (k : Fin 4)
    (acc : List Value) : TrkStep p L g ⟨.pst .bias 0, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_29)
  have hcont := fires_tcSt_cont hf
  have hpc : t.pc = 6508 := hat.1.1
  have hsub : t.sub = k.val := hat.1.2.2.1
  have hacc0 : acc = [] := by
    rcases hi with ⟨-, h, -⟩ | h
    · simpa [erase] using h
    · simp only [erase, Control.midOk] at h; exact h.2
  have hacc : t.acc = [] := by rw [hat.1.2.2.2.1]; exact hacc0
  rw [hpc, hookB, hk6508] at hcont
  simp only [Bool.true_and, ↓reduceIte] at hcont
  simp only [code, succ, dataTag, Control.succ, erase] at hn
  by_cases hk : k = 0
  · subst hk
    simp only [hsub] at hcont
    obtain ⟨-, hu⟩ := hcont
    simp only [↓reduceIte, Option.map_some, Option.some.injEq] at hn
    subst hn
    obtain ⟨op, hop, hl⟩ := stop6508
    exact .inl fun t' hr hs _ => trk_stayB (u := u) (t := t) (by rw [hu]; exact hop) hl
      (by rw [hu]; exact hat.1.2.1) (by rw [hu]) hat.2.2 (fun r hr => ⟨hr, rfl⟩) t' hr hs
  · have hk' : (t.sub == 0) = false := by
      rw [hsub]; exact beq_false_of_ne (fun h => hk (Fin.ext h))
    simp only [hk', Bool.false_eq_true, ↓reduceIte] at hcont
    obtain ⟨-, rfl⟩ := hcont
    simp only [hk, ↓reduceIte, Option.map_some, Option.some.injEq] at hn
    subst hn
    rw [liftCtl_mkB ⟨.pst .bias 0, v, k, acc⟩]
    rcases trk_chainB (d := ⟨.pst .bias 0, v, k, acc⟩) (d' := D.mk' (.pst .bias 1) v)
      bu1_ok bu1_sw bu1_stop ev6517 bu1_dom
      (fun r => by
        show tbl p L g (.pst .bias 1) v r = chainV (tbl p L g (.pst .bias 0) v) pcsBU1 r
        rw [tblB1, vB1_def, tblB0])
      (u := { PTX.next t with sub := 0 }) (by simp only [PTX.next]; omega) rfl
      (by simp only [PTX.next]; exact hacc) hat.1.2.1 (fun r hr => hat.2.2 r hr) with h | h
    · exact .inl fun t' hr hs _ => h t' hr hs
    · exact .inr h

private theorem pstB1 {p : Params} {L : Launch} {g : Nat} (v : V) (k : Fin 4)
    (acc : List Value) : TrkStep p L g ⟨.pst .bias 1, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_30)
  have hcont := fires_tcSt_cont hf
  have hpc : t.pc = 6517 := hat.1.1
  have hm : ∀ k acc, Control.midOk (.pst .bias 1) k acc = False := fun _ _ => rfl
  have hacc : t.acc = [] := by
    rw [hat.1.2.2.2.1]
    rcases hi with ⟨-, h, -⟩ | h
    · exact h
    · simp only [erase, hm] at h
  have hsub : t.sub = 0 := by
    rw [hat.1.2.2.1]
    rcases hi with ⟨h, -⟩ | h
    · simp only [erase] at h; rw [h]; rfl
    · simp only [erase, hm] at h
  rw [hpc, hookB, hk6517] at hcont
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hcont
  obtain ⟨-, rfl⟩ := hcont
  simp only [code, succ, dataTag, Control.succ, erase, pstNext, Option.map_some,
    Option.some.injEq] at hn
  subst hn
  rw [liftCtl_mkB ⟨.pst .bias 1, v, k, acc⟩]
  rcases trk_chainB (d := ⟨.pst .bias 1, v, k, acc⟩) (d' := D.mk' (.pst .bias 2) v)
    bu2_ok bu2_sw bu2_stop ev6526 bu2_dom
    (fun r => by
      show tbl p L g (.pst .bias 2) v r = chainV (tbl p L g (.pst .bias 1) v) pcsBU2 r
      rw [tblB2, vB2_def, tblB1]) (u := PTX.next t)
    (by simp only [PTX.next]; omega) hsub hacc hat.1.2.1 (fun r hr => hat.2.2 r hr) with h | h
  · exact .inl fun t' hr hs _ => h t' hr hs
  · exact .inr h

private theorem pstB23 {p : Params} {L : Launch} {g : Nat} (q : Fin 4) (hq : 2 ≤ q.val)
    (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.pst .bias q, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  have hk : ∀ pc, Assumptions.delayedTmemSites.contains pc = false →
      (if Assumptions.all.any (·.tcStWaitLd pc) && t.sub == 0 then
        e = ⟨pc, .tc .waitLd⟩ ∧ u = { t with sub := 1 }
      else (∃ a vals, e = ⟨pc, .tc (.st a vals .s32x32b)⟩) ∧
        u = (if Assumptions.all.any (·.tcStWaitLd pc) then { PTX.next t with sub := 0 }
             else PTX.next t)) → u = PTX.next t := by
    intro pc h0 h
    rw [hookB, h0] at h
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
    exact h.2
  have hq' : q = 2 ∨ q = 3 := by omega
  rcases hq' with rfl | rfl
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_31)
    have hcont := fires_tcSt_cont hf
    have hpc : t.pc = 6526 := hat.1.1
    rw [hpc] at hcont
    obtain rfl := hk _ hk6526 hcont
    simp only [code, succ, dataTag, Control.succ, erase, pstNext, Option.map_some,
      Option.some.injEq] at hn
    subst hn
    obtain ⟨op, hop, hl⟩ := ev6527
    rw [liftCtl_mkB ⟨.pst .bias 2, v, k, acc⟩]
    exact .inl fun t' hr hs _ => trk_stayB (u := PTX.next t) (t := t)
      (d := ⟨.pst .bias 2, v, k, acc⟩) (d' := D.mk' (.pwst .bias 0) v)
      (by simp only [PTX.next, hpc]; exact hop) hl hat.1.2.1 rfl hat.2.2
      (fun r hr => ⟨List.mem_append_left _ hr, rfl⟩) t' hr hs
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_33)
    have hcont := fires_tcSt_cont hf
    have hpc : t.pc = 6541 := hat.1.1
    rw [hpc] at hcont
    obtain rfl := hk _ hk6541 hcont
    simp only [code, succ, dataTag, Control.succ, erase, pstNext, Option.map_some,
      Option.some.injEq] at hn
    subst hn
    obtain ⟨op, hop, hl⟩ := ev6542
    rw [liftCtl_mkB ⟨.pst .bias 3, v, k, acc⟩]
    exact .inl fun t' hr hs _ => trk_stayB (u := PTX.next t) (t := t)
      (d := ⟨.pst .bias 3, v, k, acc⟩) (d' := D.mk' (.pwst .bias 1) v)
      (by simp only [PTX.next, hpc]; exact hop) hl hat.1.2.1 rfl hat.2.2
      (fun r hr => ⟨List.mem_append_left _ hr, rfl⟩) t' hr hs

/-- **`pst .bias q`**: the unpacks before the next P stores. -/
private theorem trkStep_pst_bias {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    (_hg : g < L.threads) (_hw : g % L.block / 32 < 8) (q : Fin 4) (v : V) (k : Fin 4)
    (acc : List Value) : TrkStep p L g ⟨.pst .bias q, v, k, acc⟩ := by
  match q with
  | 0 => exact @pstB0 p L g v k acc
  | 1 => exact @pstB1 p L g v k acc
  | 2 => exact @pstB23 p L g 2 (by decide) v k acc
  | 3 => exact @pstB23 p L g 3 (by decide) v k acc

/-- **`parr .bias`**: the unpacks before the fourth P store. -/
private theorem trkStep_parr_bias {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    (_hg : g < L.threads) (_hw : g % L.block / 32 < 8) (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.parr .bias, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_mbarArrive_14)
  obtain rfl := fires_mbarArrive_cont hf
  simp only [code, succ, dataTag, Control.succ, erase, Option.map_some, Option.some.injEq] at hn
  subst hn
  obtain ⟨rfl, rfl⟩ := inv_first (s := .parr .bias) (v := v) (fun _ _ h => by cases h)
    (fun _ _ h => by simp [Control.midOk] at h) hi
  obtain ⟨⟨hpc, hfl, hsub, hacc, -⟩, -, htr⟩ := hat
  have hpc' : t.pc = 6532 := hpc
  rw [liftCtl_mkB ⟨.parr .bias, v, 0, []⟩]
  rcases trk_chainB (d := ⟨.parr .bias, v, 0, []⟩) (d' := D.mk' (.pst .bias 3) v)
    bu3_ok bu3_sw bu3_stop ev6541 bu3_dom (fun _ => rfl)
    (u := PTX.next (mbarStateDest t (some 8603))) (by simp [PTX.next, hpc'])
    (by simpa [PTX.next, mbarStateDest, erase] using hsub)
    (by simpa [PTX.next, mbarStateDest, erase] using hacc)
    (by simpa [PTX.next, mbarStateDest] using hfl)
    (by
      intro r hr
      have hne : r ≠ 8603 := by
        have hr' : r ∈ trkPB := hr
        intro h; subst h; revert hr'; decide +kernel
      simp only [PTX.next, mbarStateDest, Function.update_of_ne hne]
      exact htr r hr) with h | h
  · exact .inl fun t' hr hs _ => h t' hr hs
  · exact .inr h


private theorem brT_ok : brOk sAt 6559 9820 false 6561 (9820 :: trk (.pwend .bias)) = true := by
  decide +kernel
private theorem jmp_ok : jumpOk sAt 6560 6558 = true := by decide +kernel

private theorem pw_okF {L : Launch} {g : Nat} {W : Nat → Value} :
    ChainOk sAt L g 6559 (9820 :: trk (.pwend .bias)) W
    [.br 9820 false 6561 false, .jump 6558] ↔ W 9820 = .pred false := by
  constructor
  · intro h; exact h.1.2
  · intro h; exact ⟨⟨brT_ok, h⟩, ⟨jmp_ok, trivial⟩⟩

private theorem be_ok : runOk sAt 6561 (trk (.pwend .bias)) itsBE = true := by decide +kernel
private theorem be_free : itsBE.all reqFree = true := by decide +kernel
private theorem be_noFn : noFn itsBE = true := by decide +kernel
private theorem be_len : 6561 + itsBE.length = 6653 := by decide +kernel
private theorem be_dom : ∀ r ∈ [7251, 7256, 7257], r ∈ runDom (trk (.pwend .bias)) itsBE := by
  decide +kernel
private theorem pwB_9820 : ∀ r ∈ trk (.pwend .bias), r ≠ 9820 := by decide +kernel
private theorem stop6558 : ∃ op, kernel.code[6558]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  ⟨_, Shard5.code_mbarWait_39, rfl⟩

private theorem afterB_site (p : Params) (L : Launch) (g : Nat) (d : D) :
    (afterRound p L g d .bias).site = .ws .bias ∨ (afterRound p L g d .bias).site = .fin 0 ∨
      (afterRound p L g d .bias).site = .ws .plain := by
  simp only [afterRound, liftCtl, Control.afterRound, Control.afterBias, Control.plainEntry,
    Control.D.ite]
  split_ifs <;> simp

private theorem trk_end {s : Site} (hs : s = .ws .bias ∨ s = .fin 0 ∨ s = .ws .plain) (w : V)
    (r : Nat) :
    tbl p L g s w r = endV w.m w.l r := by
  rcases hs with rfl | rfl | rfl <;> rfl

/-- **`pwend .bias`**: a failed poll stays; the round end computes the row sum, copies the
maximum and branches to the next round, the plain rounds or the final statistics. -/
private theorem trkStep_pwend_bias {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    (_hg : g < L.threads) (_hw : g % L.block / 32 < 8) (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.pwend .bias, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_mbarWait_39)
  obtain ⟨mq, q, ok, acq, sc, rfl, rfl⟩ := fires_mbarWait_cont hf
  obtain ⟨rfl, rfl⟩ := inv_first (s := .pwend .bias) (v := v) (fun _ _ h => by cases h)
    (fun _ _ h => by simp [Control.midOk] at h) hi
  obtain ⟨⟨hpc, hfl, hsub, hacc, -⟩, -, htr⟩ := hat
  have hpc' : t.pc = 6558 := hpc
  have hsub' : t.sub = 0 := hsub
  have hacc' : t.acc = [] := hacc
  simp only [code, succ, dataTag, Option.some.injEq] at hn
  subst hn
  have hcode := fun pc ins (h : sAt pc = some ins) => sAt_kernel h
  have hreg : ∀ r ∈ trk (.pwend .bias), (PTX.next (setReg t 9820 (.pred ok))).regs r =
      some (vB3 p L g v r) := by
    intro r hr
    simp only [PTX.next, setReg, Function.update_of_ne (pwB_9820 r hr)]
    exact htr r hr
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    let V : Nat → Value := fun r => if r = 9820 then .pred false else vB3 p L g v r
    have hst := chain_steps (code := sAt) (L := L) (g := g) hcode
      [.br 9820 false 6561 false, .jump 6558] 6559 (9820 :: trk (.pwend .bias)) V
      ((pw_okF (L := L) (g := g)).mpr (by simp [V]))
    obtain ⟨op, hop, hloc⟩ := stop6558
    refine (hst.data hop hloc (u := PTX.next (setReg t 9820 (.pred false)))
      (by simp [PTX.next, setReg, hpc']) (by simpa [PTX.next, setReg] using hsub')
      (by simpa [PTX.next, setReg] using hacc') (by simpa [PTX.next, setReg] using hfl) ?_
      (P := Trk p L g ⟨.pwend .bias, v, 0, []⟩) ?_).imp (fun h t' hr hs _ => h t' hr hs) id
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · simp [V, PTX.next, setReg]
      · simp only [V, pwB_9820 r hr, ↓reduceIte]; exact hreg r hr
    · intro t' _ _ _ _ _ hdom r hr
      rw [hdom r (List.mem_cons_of_mem _ hr)]
      show some (V r) = _
      simp only [V, pwB_9820 r hr, ↓reduceIte]
      rfl
  | true =>
    simp only [↓reduceIte]
    by_cases hD : Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g)
      (PTX.next (setReg t 9820 (.pred true)))
    · exact .inr hD
    refine .inl fun t' hr hs hctl => ?_
    let V : Nat → Value := fun r => if r = 9820 then .pred true else vB3 p L g v r
    have h1 : StepsTo L g 6559 6561 (9820 :: trk (.pwend .bias)) V
        (9820 :: trk (.pwend .bias)) [] V :=
      chain_steps (code := sAt) (L := L) (g := g) hcode [.br 9820 false 6561 true] 6559
        (9820 :: trk (.pwend .bias)) V ⟨⟨brT_ok, by simp [V]⟩, trivial⟩
    have h2 := run_steps (code := sAt) (L := L) (g := g) hcode itsBE 6561 (trk (.pwend .bias))
      (vB3 p L g v) be_ok (runReq_of_free _ _ be_free) (runFn_of_noFn _ _ be_noFn)
    rw [be_len] at h2
    have h2' := (h2.congr (V₀ := V)
      (fun r hr => by simp only [V, pwB_9820 r hr, ↓reduceIte])).of_dom
      (dom₀ := 9820 :: trk (.pwend .bias)) (fun r hr => List.mem_cons_of_mem _ hr)
    rcases (h1.comp h2') (PTX.next (setReg t 9820 (.pred true)))
      (by simp [PTX.next, setReg, hpc']) (by simpa [PTX.next, setReg] using hsub')
      (by simpa [PTX.next, setReg] using hacc') (by simpa [PTX.next, setReg] using hfl)
      (by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · simp [V, PTX.next, setReg]
        · simp only [V, pwB_9820 r hr, ↓reduceIte]; exact hreg r hr) with
      ⟨t1, hr1, hpc1, hsub1, hacc1, hf1, -, hd1⟩ | hdd
    swap
    · exact absurd hdd hD
    have e51 := hd1 7251 (be_dom 7251 (by simp))
    have e56 := hd1 7256 (be_dom 7256 (by simp))
    have e57 := hd1 7257 (be_dom 7257 (by simp))
    rw [itsBE_7251, vB3_7256] at e51
    rw [itsBE_7256, vB3_7256] at e56
    rw [itsBE_7257, ← vBE_7257] at e57
    obtain ⟨hpcs, hk, hp⟩ := tailB hD hr1 hpc1 hsub1 hacc1 hf1 e51 e56 e57 hr hs
    have hsite := afterB_site p L g ⟨.pwend .bias, v, 0, []⟩
    have hpcd : t'.pc = (afterRound p L g ⟨.pwend .bias, v, 0, []⟩ .bias).site.pc := hctl.1
    intro r hr
    rw [trk_end hsite]
    show t'.regs r = some (endV (vBA p L g v 7256) (vBE p L g v 7257) r)
    rcases hsite with h | h | h <;> rw [h] at hr hpcd
    · exact hk r hr (by rw [hpcd]; decide)
    · exact hk r (by simp only [trk] at hr; simp_all) (by rw [hpcd]; decide)
    · exact hp r hr hpcd


end RoundBias

/-! ## The exported tracked steps of the Bias round -/

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

theorem trkStep_bsync_true (hp : Pre p L m) (hg : g < L.threads) (hw : g % L.block / 32 < 8)
    (v : V) (k : Fin 4) (acc : List Value) : TrkStep p L g ⟨.bsync true, v, k, acc⟩ :=
  RoundBias.trkStep_bsync_true hp hg hw v k acc

theorem trkStep_barr_true (hp : Pre p L m) (hg : g < L.threads) (hw : g % L.block / 32 < 8)
    (v : V) (k : Fin 4) (acc : List Value) : TrkStep p L g ⟨.barr true, v, k, acc⟩ :=
  RoundBias.trkStep_barr_true hp hg hw v k acc

theorem trkStep_narr_bias (hp : Pre p L m) (hg : g < L.threads) (hw : g % L.block / 32 < 8)
    (v : V) (k : Fin 4) (acc : List Value) : TrkStep p L g ⟨.narr .bias, v, k, acc⟩ :=
  RoundBias.trkStep_narr_bias hp hg hw v k acc

theorem trkStep_pst_bias (hp : Pre p L m) (hg : g < L.threads) (hw : g % L.block / 32 < 8)
    (q : Fin 4) (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.pst .bias q, v, k, acc⟩ :=
  RoundBias.trkStep_pst_bias hp hg hw q v k acc

theorem trkStep_parr_bias (hp : Pre p L m) (hg : g < L.threads) (hw : g % L.block / 32 < 8)
    (v : V) (k : Fin 4) (acc : List Value) : TrkStep p L g ⟨.parr .bias, v, k, acc⟩ :=
  RoundBias.trkStep_parr_bias hp hg hw v k acc

theorem trkStep_pwend_bias (hp : Pre p L m) (hg : g < L.threads) (hw : g % L.block / 32 < 8)
    (v : V) (k : Fin 4) (acc : List Value) : TrkStep p L g ⟨.pwend .bias, v, k, acc⟩ :=
  RoundBias.trkStep_pwend_bias hp hg hw v k acc

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data


/-! # The plain rounds' tracked registers (`TrkStep`)

The tracked-register steps of the plain round's sites whose successors need a data stretch: the
packs between the score loads (kept registers), the products, maximum and factor (`pcsPA`, after
the fourth load's wait), the exponent stretch (`pcsPB`, with its software `exp2` instances), the
unpacks before the P stores (`pcsPU*`), and the rescaled row sum (`pcsPE`) with the round-end
branch to the next plain round or to the final statistics. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open PTX.Kernels.TmlFa4Fwd.Proof.Cert

noncomputable section
set_option maxRecDepth 8192

namespace RoundPlain

/-! ## Shard lookup -/

private def sAt (pc : Nat) : Option Instr :=
  if Shard6.basePc ≤ pc then shardInstr Shard6.shardCode Shard6.basePc pc
  else if Shard5.basePc ≤ pc then shardInstr Shard5.shardCode Shard5.basePc pc
  else if Shard4.basePc ≤ pc then shardInstr Shard4.shardCode Shard4.basePc pc
  else shardInstr Shard3.shardCode Shard3.basePc pc

private theorem sAt_kernel : ∀ pc ins, sAt pc = some ins → kernel.code[pc]? = some ins := by
  intro pc ins h
  unfold sAt at h
  split_ifs at h
  · exact shard_code Shard6.shardCode_ok h
  · exact shard_code Shard5.shardCode_ok h
  · exact shard_code Shard4.shardCode_ok h
  · exact shard_code Shard3.shardCode_ok h

/-- An event instruction at `pc` (decided on the shards). -/
private theorem evAt {pc : Nat}
    (h : (sAt pc).map (fun i => (i.guard.isNone, i.op.isLocal)) = some (true, false)) :
    ∃ op, kernel.code[pc]? = some ⟨none, op⟩ ∧ op.isLocal = false := by
  cases hs : sAt pc with
  | none => rw [hs] at h; cases h
  | some ins =>
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨gd, op⟩ := ins
    simp only [Option.isNone_iff_eq_none] at h
    obtain ⟨rfl, hl⟩ := h
    exact ⟨op, sAt_kernel _ _ hs, hl⟩

/-! ## Event continuations -/

private theorem tcTmpl_st_shape {L : Launch} {g ta : Nat} {ss : List Opnd} {sh : TcShape}
    {t : TState} :
    (∃ a vals, tcTmpl L g t (.tcSt ta ss sh) = .tc (.st a vals sh) (PTX.next t)) ∨
    ∃ f, tcTmpl L g t (.tcSt ta ss sh) = .ub f := by
  cases sh <;> simp only [tcTmpl, ofExec, bind, Except.bind, pure, Except.pure] <;>
    (split_ifs <;> try (exact .inr ⟨_, rfl⟩)) <;>
    (cases readBits L g t 32 (.reg ta) with
     | error _ => exact .inr ⟨_, rfl⟩
     | ok a =>
       dsimp only; split_ifs <;> try (exact .inr ⟨_, rfl⟩)
       cases ss.mapM (readValue L g t 32) with
       | error _ => exact .inr ⟨_, rfl⟩
       | ok vals => dsimp only; split_ifs <;> first | exact .inl ⟨_, _, rfl⟩ | exact .inr ⟨_, rfl⟩)

/-- A P store at a site without the delayed wait continues at the next instruction. -/
private theorem fires_tcSt_next {L : Launch} {g pc ta : Nat} {ss : List Opnd} {sh : TcShape}
    {t u : TState} {e : Event} (hd : Assumptions.delayedTmemSites.contains t.pc = false)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcSt ta ss sh)) e (some u)) :
    u = PTX.next t := by
  have hbody := tcTmpl_st_shape (L := L) (g := g) (ta := ta) (ss := ss) (sh := sh) (t := t)
  have hwf : Assumptions.all.any (·.tcStWaitLd t.pc) = false := by
    rw [Assumptions.all_tcStWaitLd, hd]
  simp only [eventTmpl, tcStTmpl, hwf, Bool.false_eq_true, ↓reduceIte] at hf
  rcases hbody with ⟨a, vals, h⟩ | ⟨f, h⟩
  · rw [h] at hf; exact Option.some.inj hf.2
  · rw [h] at hf; simp [Fires] at hf

private theorem fires_widen_ub {pc tpc : Nat} {f : Fault} {e : Event} {u : TState}
    (hf : Fires pc (widenMbarScope Assumptions.all tpc (.ub f)) e (some u)) : False := by
  unfold widenMbarScope at hf
  split_ifs at hf <;> (dsimp only [Fires] at hf; exact absurd hf.2 (by simp))

private theorem fires_mbarArrive_cont {L : Launch} {g pc base : Nat} {off : Int}
    {tx count : Opnd} {cl rel : Bool} {sc : MbarScope} {st : Option Nat}
    {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.mbarArrive base off tx count cl rel sc st)) e (some u)) :
    u = PTX.next (mbarStateDest t st) := by
  simp only [eventTmpl, tmaTmpl, bind, Except.bind, pure, Except.pure, ofExec] at hf
  cases cl <;> simp only [↓reduceIte, Bool.false_eq_true] at hf
  · cases h1 : mbarLoc L g t base off with
    | error f => rw [h1] at hf; exact (fires_widen_ub hf).elim
    | ok m =>
      rw [h1] at hf
      cases h2 : readBits L g t 32 tx with
      | error f => rw [h2] at hf; exact (fires_widen_ub hf).elim
      | ok bt =>
        rw [h2] at hf
        cases h3 : readBits L g t 32 count with
        | error f => rw [h3] at hf; exact (fires_widen_ub hf).elim
        | ok bc =>
          rw [h3] at hf; dsimp only at hf; unfold widenMbarScope at hf
          cases rel <;> cases sc <;> split_ifs at hf <;>
            (dsimp only [Fires] at hf; exact Option.some.inj hf.2)
  · cases h1 : mbarClusterLoc L g t base off with
    | error f => rw [h1] at hf; exact (fires_widen_ub hf).elim
    | ok m =>
      rw [h1] at hf
      cases h2 : readBits L g t 32 tx with
      | error f => rw [h2] at hf; exact (fires_widen_ub hf).elim
      | ok bt =>
        rw [h2] at hf
        cases h3 : readBits L g t 32 count with
        | error f => rw [h3] at hf; exact (fires_widen_ub hf).elim
        | ok bc =>
          rw [h3] at hf; dsimp only at hf; unfold widenMbarScope at hf
          cases rel <;> cases sc <;> split_ifs at hf <;>
            (dsimp only [Fires] at hf; exact Option.some.inj hf.2)

private theorem fires_mbarWait_cont {L : Launch} {g pc p base : Nat} {off : Int}
    {par : Opnd} {acq : Bool} {sc : MbarScope} {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.mbarWait p base off par acq sc)) e (some u)) :
    ∃ m q ok acq' sc', e = ⟨pc, .wait m q ok acq' sc'⟩ ∧
      u = PTX.next (setReg t p (.pred ok)) := by
  simp only [eventTmpl, tmaTmpl, bind, Except.bind, pure, Except.pure, ofExec] at hf
  cases h1 : mbarLoc L g t base off with
  | error f => rw [h1] at hf; exact (fires_widen_ub hf).elim
  | ok m =>
    rw [h1] at hf
    cases h2 : readBits L g t 32 par with
    | error f => rw [h2] at hf; exact (fires_widen_ub hf).elim
    | ok bv =>
      rw [h2] at hf; dsimp only at hf
      unfold widenMbarScope at hf
      cases acq <;> cases sc <;> split_ifs at hf <;>
        (dsimp only [Fires] at hf; obtain ⟨ok, he, hu⟩ := hf
         exact ⟨_, _, ok, _, _, he, Option.some.inj hu⟩)

private theorem fires_barArrive_cont {L : Launch} {g pc : Nat} {idOp nOp : Opnd} {al : Bool}
    {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.barArrive idOp nOp al)) e (some u)) :
    u = PTX.next t := by
  simp only [eventTmpl, barTmpl] at hf
  cases h1 : readBits L g t 32 idOp with
  | error f => rw [h1] at hf; dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
  | ok id =>
    rw [h1] at hf; dsimp only at hf
    split_ifs at hf
    · dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
    · cases h2 : readBits L g t 32 nOp with
      | error f => rw [h2] at hf; dsimp only [Fires] at hf; exact absurd hf.2 (by simp)
      | ok n =>
        rw [h2] at hf; dsimp only at hf
        split_ifs at hf
        · dsimp only [Fires] at hf; exact Option.some.inj hf.2
        · dsimp only [Fires] at hf; exact Option.some.inj hf.2
        · dsimp only [Fires] at hf; exact absurd hf.2 (by simp)

/-- The wait half of a score load (`sub = 1` at a waiting load) continues at the next
instruction. -/
private theorem fires_waitLd {L : Launch} {g pc ta : Nat} {ds : List Nat} {sh : TcShape}
    {t u : TState} {e : Event} (hw : Assumptions.all.any (·.tcLdWait t.pc) = true)
    (hs : t.sub ≠ 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcLd ds ta sh none)) e (some u)) :
    u = { PTX.next t with sub := 0 } := by
  simp only [eventTmpl, tcLdTmpl, hw, ↓reduceIte, hs] at hf
  exact Option.some.inj hf.2

/-! ## Tracked steps from stretches -/

/-- **A stretch to an event instruction** gives the successor's tracked registers. -/
private theorem trk_steps {p : Params} {L : Launch} {g : Nat} {d' : D} {u : TState}
    {pc stop : Nat} {dom dom' W : List Nat} {V V' : Nat → Value}
    (h : StepsTo L g pc stop dom V dom' W V')
    (hev : ∃ op, kernel.code[stop]? = some ⟨none, op⟩ ∧ op.isLocal = false)
    (hdom : (trk d'.site).all dom'.contains = true)
    (htbl : ∀ r ∈ trk d'.site, V' r = tbl p L g d'.site d'.v r)
    (hpc : u.pc = pc) (hsub : u.sub = 0) (hacc : u.acc = []) (hf : u.fault = none)
    (hd : ∀ r ∈ dom, u.regs r = some (V r)) :
    (∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
      Stops kernel Assumptions.all L g t' → Trk p L g d' t') ∨
      Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
  obtain ⟨op, hop, hl⟩ := hev
  exact h.data hop hl hpc hsub hacc hf hd (fun t' _ _ _ _ _ hdm r hr => by
    rw [← htbl r hr]
    exact hdm r (List.contains_iff_mem.mp (List.all_eq_true.mp hdom r hr)))

/-- A state at an event instruction has no local step. -/
private theorem rtg_stuck {L : Launch} {g : Nat} {u t' : TState} {op : Op}
    (hc : kernel.code[u.pc]? = some ⟨none, op⟩) (hl : op.isLocal = false)
    (hf : u.fault = none) (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t') :
    t' = u := by
  rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨x, hx, -⟩
  · rfl
  · exfalso
    unfold Tau out at hx
    simp [hf, hc, guardHolds, pure, Except.pure, hl] at hx

/-- **A tracked step without local steps**: the successor's tracked registers are tracked at
the source with the same values. -/
private theorem trk_stay {p : Params} {L : Launch} {g : Nat} {d d' : D} {t u : TState} {op : Op}
    (hc : kernel.code[u.pc]? = some ⟨none, op⟩) (hl : op.isLocal = false)
    (hf : u.fault = none) (hreg : ∀ r ∈ trk d.site, u.regs r = t.regs r) (ht : Trk p L g d t)
    (hsub : ∀ r ∈ trk d'.site,
      r ∈ trk d.site ∧ tbl p L g d'.site d'.v r = tbl p L g d.site d.v r) :
    ∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
      Stops kernel Assumptions.all L g t' → Trk p L g d' t' := by
  intro t' hr _ r hr'
  rw [rtg_stuck hc hl hf hr, hreg r (hsub r hr').1, (hsub r hr').2]
  exact ht r (hsub r hr').1

theorem liftCtl_mk (d : D) (s : Site) :
    liftCtl d (Control.D.mk' s d.v.ctl) = D.mk' s d.v := rfl

/-- The invariant of a site that is no mid-step site. -/
private theorem inv_plain {s : Site} {v : V} {k : Fin 4} {acc : List Value}
    (hb : ∀ b c, s ≠ .bld b c) (hm : ∀ k acc, ¬ Control.midOk s k acc)
    (hi : Control.Inv (erase ⟨s, v, k, acc⟩)) : k = 0 ∧ acc = [] := by
  unfold Control.Inv erase at hi
  split at hi
  · rename_i b c h; exact absurd h (hb b c)
  · rcases hi with ⟨h1, h2, -⟩ | h
    · exact ⟨h1, h2⟩
    · exact absurd h (hm _ _)

/-! ## Decided chains (runs, software `exp2` instances, jumps) -/

/-- A chain of runs whose items need no value premise, software `exp2` instances and jumps,
decided. -/
@[expose] def okB (code : Nat → Option Instr) : Nat → List Nat → List Piece → Bool
  | _, _, [] => true
  | pc, dm, .run items :: ps => runOk code pc dm items && items.all reqFree && noFn items &&
      okB code (pc + items.length) (runDom dm items) ps
  | pc, dm, .sw m :: ps => swOk code pc dm m && okB code m.stop ((Piece.sw m).dom dm) ps
  | pc, dm, .jump tgt :: ps => jumpOk code pc tgt && okB code tgt dm ps
  | _, _, .br .. :: _ => false

/-- The software `exp2` matches of a chain. -/
@[expose] def SwM : Nat → List Piece → Prop
  | _, [] => True
  | pc, .run items :: ps => SwM (pc + items.length) ps
  | pc, .sw m :: ps => PTX.Assumption.cuteExp2.matchAt kernel pc = some m ∧ SwM m.stop ps
  | _, .jump tgt :: ps => SwM tgt ps
  | _, .br .. :: _ => True

private theorem chainOk_of {code : Nat → Option Instr} {L : Launch} {g : Nat} :
    ∀ (pc : Nat) (dm : List Nat) (V : Nat → Value) (ps : List Piece),
      okB code pc dm ps = true → SwM pc ps → ChainOk code L g pc dm V ps
  | _, _, _, [], _, _ => trivial
  | pc, dm, V, .run items :: ps, h, hm => by
    simp only [okB, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    exact ⟨⟨h1, runReq_of_free V items h2, runFn_of_noFn pc items h3⟩,
      chainOk_of _ _ _ ps h4 hm⟩
  | pc, dm, V, .sw m :: ps, h, hm => by
    simp only [okB, Bool.and_eq_true] at h
    exact ⟨⟨h.1, hm.1⟩, chainOk_of _ _ _ ps h.2 hm.2⟩
  | pc, dm, V, .jump tgt :: ps, h, hm => by
    simp only [okB, Bool.and_eq_true] at h
    exact ⟨h.1, chainOk_of _ _ _ ps h.2 hm⟩
  | _, _, _, .br .. :: _, h, _ => by simp [okB] at h

/-! ## The packs between the score loads (`sldw c`, `c < 3`) -/

/-- The score-pair registers the packs of the plain loads write. -/
@[expose] def pairW : List Nat := (List.range 60).map (7431 + ·) ++ [8687, 8688, 8689, 8690]

/-- The sixteen packs after a load's wait. -/
@[expose] def packs : List Item := List.replicate 16 (.opq pairW)

private def trkW : List Nat := [7255, 7256, 7257]

private theorem packs_ok : ∀ c : Fin 3,
    runOk sAt ((Site.sldw ⟨c.val, by omega⟩).pc + 1) trkW packs = true ∧
      (Site.sldw ⟨c.val, by omega⟩).pc + 1 + packs.length =
        (Site.sld .plain ⟨c.val + 1, by omega⟩).pc ∧
      runDom trkW packs = trkW := by
  decide +kernel

private theorem ev_sld : ∀ c : Fin 4,
    ∃ op, kernel.code[(Site.sld .plain c).pc]? = some ⟨none, op⟩ ∧ op.isLocal = false := by
  intro c; fin_cases c <;> exact evAt (by decide +kernel)

private theorem runV_packs (V : Nat → Value) : runV V packs = V := rfl

private theorem tcLdWait_sldw (c : Fin 4) :
    Assumptions.all.any (·.tcLdWait (Site.sldw c).pc) = true := by
  rw [Assumptions.all_tcLdWait]
  fin_cases c <;> kernel_rfl

private def sldwInstr (c : Fin 4) : Instr :=
  match c.val with
  | 0 => Shard5.instr_tc_35 | 1 => Shard5.instr_tc_36 | 2 => Shard5.instr_tc_37
  | _ => Shard5.instr_tc_38

private theorem sldwInstr_code (c : Fin 4) :
    kernel.code[(Site.sldw c).pc]? = some (sldwInstr c) := by
  fin_cases c
  · exact Shard5.code_tc_35
  · exact Shard5.code_tc_36
  · exact Shard5.code_tc_37
  · exact Shard5.code_tc_38

private theorem sldwInstr_ld (c : Fin 4) :
    ∃ ds ta sh, sldwInstr c = ⟨none, .tcLd ds ta sh none⟩ := by
  fin_cases c <;> exact ⟨_, _, _, rfl⟩

/-! ## The products, maximum and factor (`sldw 3` to `stat true`, pcs 6731 to 6890) -/

/-- The items of `pcsPA`. -/
@[expose] def itPA : List Item :=
  match pcsPA with
  | [.run its] => its
  | _ => []

private theorem pcsPA_eq : pcsPA = [.run itPA] := rfl

private theorem okPA : runOk sAt 6731 (7257 :: domPA) itPA = true := by decide +kernel
private theorem noFnPA : noFn itPA = true := by decide +kernel
private theorem lenPA : 6731 + itPA.length = 6890 := by decide +kernel
private theorem domPA_trk :
    (trk (.stat true)).all (runDom (7257 :: domPA) itPA).contains = true := by
  decide +kernel

private theorem stepsPA {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepsTo L g 6731 6890 (7257 :: domPA) (inP p L g v)
      (runDom (7257 :: domPA) itPA) (runW itPA) (vPA p L g v) := by
  have h := run_steps (L := L) (g := g) sAt_kernel itPA 6731 (7257 :: domPA) (inP p L g v)
    okPA (by kernel_rfl) (runFn_of_noFn _ _ noFnPA)
  rw [lenPA] at h
  exact h

private theorem memPA : ∀ r ∈ domPA, r ∈ plainPairs ∨ (5284 ≤ r ∧ r < 5316) ∨ r = 7133 ∨
    r = 7255 := by decide +kernel

private theorem pairs_idx : ∀ r ∈ plainPairs,
    plainPairs.idxOf r / 16 < 3 ∧
      rScorePair .plain ⟨plainPairs.idxOf r / 16 % 4, Nat.mod_lt _ (by decide)⟩
        ⟨plainPairs.idxOf r % 16, Nat.mod_lt _ (by decide)⟩ = r := by
  decide +kernel

private theorem n7133 : 7133 ∉ plainPairs := by decide +kernel
private theorem n7255 : 7255 ∉ plainPairs := by decide +kernel

private theorem loaded_reg : ∀ i : Fin 32, rLoaded 3 i = 5284 + i.val := by decide +kernel

private theorem loaded_notPair : ∀ i : Fin 32, (5284 + i.val) ∉ plainPairs := by
  decide +kernel

private theorem regs_PA : dstAt 6658 = 7133 ∧ dstAt 6659 = 8692 ∧ rNegScale = 1230 := by
  decide +kernel

private theorem inP_of {p : Params} {L : Launch} {g : Nat} {v : V} {t : TState}
    (hP : ScorePairsPrefix .plain v 3 t) (hL : LoadedChunk v 3 t)
    (h7133 : t.regs 7133 = some (w32 (paramW p.scaleLog2Bits)))
    (h7255 : t.regs 7255 = some v.m) (h7257 : t.regs 7257 = some v.l) :
    ∀ r ∈ 7257 :: domPA, t.regs r = some (inP p L g v r) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · rw [h7257]; rfl
  rcases memPA r hr with hm | ⟨h1, h2⟩ | rfl | rfl
  · obtain ⟨hi, hreg⟩ := pairs_idx r hm
    have h := hP ⟨plainPairs.idxOf r / 16 % 4, Nat.mod_lt _ (by decide)⟩
      (by show _ % 4 < 3; omega) ⟨plainPairs.idxOf r % 16, Nat.mod_lt _ (by decide)⟩
    rw [hreg] at h
    rw [h]
    unfold inP
    simp only [hm, ↓reduceIte]
    rfl
  · have h := hL ⟨r - 5284, by omega⟩
    rw [loaded_reg] at h
    simp only [show 5284 + (r - 5284) = r by omega] at h
    rw [h]
    have hn := loaded_notPair ⟨r - 5284, by omega⟩
    simp only [show 5284 + (r - 5284) = r by omega] at hn
    unfold inP
    simp [hn, h1, h2]
  · rw [h7133]; unfold inP; simp [n7133]
  · rw [h7255]; unfold inP; simp [n7255]

private theorem ev6890 : ∃ op, kernel.code[6890]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAt (by decide +kernel)

/-! ## The exponent stretch (`narr .plain` to `pst .plain 0`, pcs 6892 to 7416) -/

/-- The registers the exponent stretch starts from. -/
@[expose] def domNP : List Nat := 1230 :: 8692 :: trkSP

private theorem okPB : okB sAt 6892 domNP pcsPB = true := by decide +kernel

private theorem swPB : SwM 6892 pcsPB :=
  ⟨swMatch_7090, swMatch_7121, swMatch_7154, swMatch_7175, swMatch_7232, swMatch_7253,
    swMatch_7286, swMatch_7307, trivial⟩

private theorem stopPB : chainStop 6892 pcsPB = 7416 := by decide +kernel

private theorem domPB_trk :
    (trk (.pst .plain 0)).all (chainDom domNP pcsPB).contains = true := by decide +kernel

private theorem trkSP_ne : ∀ r ∈ trkSP, r ≠ 1230 ∧ r ≠ 8692 := by decide +kernel

private theorem ev7416 : ∃ op, kernel.code[7416]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAt (by decide +kernel)

/-! ## The P part (`pst .plain q`, `parr .plain`) -/

private theorem okU1 : okB sAt 7417 (trk (.pst .plain 0)) pcsPU1 = true := by decide +kernel
private theorem stopU1 : chainStop 7417 pcsPU1 = 7425 := by decide +kernel
private theorem domU1 :
    (trk (.pst .plain 1)).all (chainDom (trk (.pst .plain 0)) pcsPU1).contains = true := by
  decide +kernel
private theorem okU2 : okB sAt 7426 (trk (.pst .plain 1)) pcsPU2 = true := by decide +kernel
private theorem stopU2 : chainStop 7426 pcsPU2 = 7434 := by decide +kernel
private theorem domU2 :
    (trk (.pst .plain 2)).all (chainDom (trk (.pst .plain 1)) pcsPU2).contains = true := by
  decide +kernel
private theorem okU3 : okB sAt 7438 (trk (.parr .plain)) pcsPU3 = true := by decide +kernel
private theorem stopU3 : chainStop 7438 pcsPU3 = 7446 := by decide +kernel
private theorem domU3 :
    (trk (.pst .plain 3)).all (chainDom (trk (.parr .plain)) pcsPU3).contains = true := by
  decide +kernel

private theorem ev7425 : ∃ op, kernel.code[7425]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAt (by decide +kernel)
private theorem ev7434 : ∃ op, kernel.code[7434]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAt (by decide +kernel)
private theorem ev7435 : ∃ op, kernel.code[7435]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAt (by decide +kernel)
private theorem ev7446 : ∃ op, kernel.code[7446]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAt (by decide +kernel)
private theorem ev7447 : ∃ op, kernel.code[7447]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAt (by decide +kernel)

private theorem notDelayed : ∀ q : Fin 4,
    Assumptions.delayedTmemSites.contains (Site.pst .plain q).pc = false := by decide +kernel

private def pstInstr (q : Fin 4) : Instr :=
  match q.val with
  | 0 => Shard5.instr_tc_39 | 1 => Shard5.instr_tc_40 | 2 => Shard5.instr_tc_41
  | _ => Shard5.instr_tc_43

private theorem pstInstr_code (q : Fin 4) :
    kernel.code[(Site.pst .plain q).pc]? = some (pstInstr q) := by
  fin_cases q
  · exact Shard5.code_tc_39
  · exact Shard5.code_tc_40
  · exact Shard5.code_tc_41
  · exact Shard5.code_tc_43

private theorem pstInstr_st (q : Fin 4) :
    ∃ ta ss sh, pstInstr q = ⟨none, .tcSt ta ss sh⟩ := by
  fin_cases q <;> exact ⟨_, _, _, rfl⟩

private theorem n8850 : (trk (.parr .plain)).contains 8850 = false := by decide +kernel

/-! ## The round end (`pwend .plain`) -/

private theorem br7464 : sAt 7464 = some ⟨some (9886, false), .bra 7466 true⟩ := rfl
private theorem jmp7465 : sAt 7465 = some ⟨none, .bra 7463 true⟩ := rfl
private theorem br7604 : sAt 7604 = some ⟨some (651, false), .bra 6661 false⟩ := rfl
private theorem nsw : (7464 ∉ Assumptions.swExp2Sites) ∧ (7465 ∉ Assumptions.swExp2Sites) ∧
    (7604 ∉ Assumptions.swExp2Sites) := by decide +kernel

private theorem okPE : okB sAt 7466 (trk (.pwend .plain)) pcsPE = true := by decide +kernel
private theorem stopPE : chainStop 7466 pcsPE = 7604 := by decide +kernel
private theorem domPE_end : ∀ r ∈ trkW, r ∈ chainDom (trk (.pwend .plain)) pcsPE := by
  decide +kernel
private theorem n9886 : (trk (.pwend .plain)).contains 9886 = false := by decide +kernel

/-- The registers the round end's branches write. -/
@[expose] def endW : List Nat :=
  [7151, 652, 653, 5809, 5810, 5811, 5812, 5813, 5814, 644, 5176, 5177, 5178, 5179, 5180,
    5181, 5182, 5183, 5184, 5185, 1055, 5186, 5187, 5126]

/-- The fall-through of the round end (pcs 7605 to 7614, to the final statistics). -/
@[expose] def fallIt : List Item := List.replicate 9 (.opq endW)
/-- The taken side of the round end (pcs 6661 to 6676, to the next round's wait). -/
@[expose] def takeIt : List Item := List.replicate 15 (.opq endW)

private theorem okFall : runOk sAt 7605 trkW fallIt = true ∧ 7605 + fallIt.length = 7614 ∧
    runDom trkW fallIt = trkW := by decide +kernel
private theorem okTake : runOk sAt 6661 trkW takeIt = true ∧ 6661 + takeIt.length = 6676 ∧
    runDom trkW takeIt = trkW := by decide +kernel

private theorem ev7614 : ∃ op, kernel.code[7614]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAt (by decide +kernel)
private theorem ev6676 : ∃ op, kernel.code[6676]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAt (by decide +kernel)
private theorem ev7463 : ∃ op, kernel.code[7463]? = some ⟨none, op⟩ ∧ op.isLocal = false :=
  evAt (by decide +kernel)

/-- The maximum and its copy after the row sum are the round's maximum. -/
private theorem vE_7256 (p : Params) (L : Launch) (g : Nat) (v : V) :
    chainV (vP3 p L g v) pcsPE 7256 = vPA p L g v 7256 := by kernel_rfl
private theorem vE_7255 (p : Params) (L : Launch) (g : Nat) (v : V) :
    chainV (vP3 p L g v) pcsPE 7255 = vPA p L g v 7256 := by kernel_rfl

/-- **A guarded branch with an unknown guard** to two stretches with different stops. -/
private theorem branch2 {L : Launch} {g pc tgt p s1 s2 : Nat} {neg uni : Bool}
    {dom dom1 dom2 W1 W2 : List Nat} {V V1 V2 : Nat → Value}
    (hc : sAt pc = some ⟨some (p, neg), .bra tgt uni⟩) (hpc : pc ∉ Assumptions.swExp2Sites)
    (h1 : StepsTo L g (pc + 1) s1 dom V dom1 W1 V1) (h2 : StepsTo L g tgt s2 dom V dom2 W2 V2)
    (t : TState) (htp : t.pc = pc) (hsub : t.sub = 0) (hacc : t.acc = []) (hf : t.fault = none)
    (hd : ∀ r ∈ dom, t.regs r = some (V r)) :
    (∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧ t'.fault = none ∧
      ((t'.pc = s1 ∧ ∀ r ∈ dom1, t'.regs r = some (V1 r)) ∨
        (t'.pc = s2 ∧ ∀ r ∈ dom2, t'.regs r = some (V2 r)))) ∨
      Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t := by
  have hk := sAt_kernel pc _ hc
  subst htp
  cases hg : guardHolds t (some (p, neg)) with
  | error f =>
    exact .inr (Core.Machine.dead_of_ub (f := f) (by simp [out, hf, hk, hg]))
  | ok b =>
    cases b with
    | false =>
      have ht : Tau kernel Assumptions.all L g t (skip t) := by
        simp [Tau, out, hf, hk, hg]
      rcases h1 (skip t) rfl rfl rfl hf hd with ⟨t', hr, h1, -, -, h4, -, h6⟩ | hdead
      · exact .inl ⟨t', .head ht hr, h4, .inl ⟨h1, h6⟩⟩
      · obtain ⟨u, f, hu, ho⟩ := hdead
        exact .inr ⟨u, f, .head ht hu, ho⟩
    | true =>
      have ht : Tau kernel Assumptions.all L g t { t with pc := tgt } := by
        simp only [Tau, out, hf, hk, hg]
        simp [execA_core hpc (op := .bra tgt uni) rfl, V5.Cert.execLocal_bra, Op.isLocal, pure,
          Except.pure, hf]
      rcases h2 { t with pc := tgt } rfl hsub hacc hf hd with
        ⟨t', hr, h1, -, -, h4, -, h6⟩ | hdead
      · exact .inl ⟨t', .head ht hr, h4, .inr ⟨h1, h6⟩⟩
      · obtain ⟨u, f, hu, ho⟩ := hdead
        exact .inr ⟨u, f, .head ht hu, ho⟩

private theorem stops_at {L : Launch} {g : Nat} {t : TState} {pc : Nat}
    (hev : ∃ op, kernel.code[pc]? = some ⟨none, op⟩ ∧ op.isLocal = false) (hpc : t.pc = pc)
    (hf : t.fault = none) : Stops kernel Assumptions.all L g t := by
  obtain ⟨op, hop, hl⟩ := hev
  exact ⟨eventTmpl Assumptions.all L g t op,
    by simp [out, hf, hpc, hop, guardHolds, pure, Except.pure, hl]⟩

/-- The tracked registers of the state after a plain round. -/
private theorem trk_end {p : Params} {L : Launch} {g : Nat} {d' : D} {t : TState}
    {M Lv : Value} (hs : d'.site = .ws .plain ∨ d'.site = .fin 0) (hm : d'.v.m = M)
    (hl : d'.v.l = Lv) (h : ∀ r ∈ trkW, t.regs r = some (if r = 7257 then Lv else M)) :
    Trk p L g d' t := by
  intro r hr
  rcases d' with ⟨site, w, k, acc⟩
  simp only at hs hm hl hr ⊢
  subst hm hl
  rcases hs with rfl | rfl
  · exact h r hr
  · exact h r (by simp only [trk, List.mem_cons, List.mem_nil_iff, or_false] at hr
                  simp only [trkW, List.mem_cons, List.mem_nil_iff, or_false]; omega)

end RoundPlain

open RoundPlain

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

/-! ## `sldw c` -/

theorem trkStep_sldw (_hp : Pre p L m) (_hg : g < L.threads) (_hw : g % L.block / 32 < 8)
    (c : Fin 4) (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.sldw c, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  have hk1 : k = 1 ∧ acc = [] := by
    have hi' : Control.Inv (erase ⟨.sldw c, v, k, acc⟩) := hi
    unfold Control.Inv erase at hi'
    revert hi'
    simp only [Site.first, Bool.false_eq_true, and_false, false_or, Control.midOk]
    exact id
  obtain ⟨rfl, rfl⟩ := hk1
  obtain rfl := Option.some.inj (hc.symm.trans (sldwInstr_code c))
  obtain ⟨ds, ta, sh, hI⟩ := sldwInstr_ld c
  rw [hI] at hf
  have hpc : t.pc = (Site.sldw c).pc := hat.1.1
  have hsub : t.sub = 1 := hat.1.2.2.1
  have hacc : t.acc = [] := hat.1.2.2.2.1
  obtain rfl := fires_waitLd (by rw [hpc]; exact tcLdWait_sldw c) (by omega) hf
  simp only [code, succ, dataTag, Control.succ, erase, ↓reduceIte, Option.map_some,
    Option.some.injEq] at hn
  subst hn
  have htrk := hat.2.2
  by_cases h3 : c.val = 3
  · -- the products, maximum and factor stretch
    simp only [h3, ↓reduceIte]
    rw [liftCtl_mk ⟨.sldw c, v, 1, []⟩]
    obtain ⟨hL, hP, -⟩ := hat.2.1
    have hc3 : c = 3 := Fin.ext h3
    subst hc3
    have hsr := hat.1.2.2.2.2.2
    simp only [Control.SiteRegs] at hsr
    obtain ⟨-, -, -, hpl⟩ := hsr
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h6658, -⟩ := hpl
    rw [regs_PA.1] at h6658
    have h7255 : t.regs 7255 = some v.m := htrk 7255 (by simp [trk])
    have h7257 : t.regs 7257 = some v.l := htrk 7257 (by simp [trk])
    refine (trk_steps (d' := D.mk' (.stat true) v) (stepsPA (p := p) (L := L) (g := g) v)
      ev6890 domPA_trk (fun _ _ => rfl) (u := { PTX.next t with sub := 0 })
      (by simp only [PTX.next, hpc]; rfl) rfl (by simpa [PTX.next] using hacc)
      (by simpa [PTX.next] using hat.1.2.1) ?_).imp (fun h t' hr hs _ => h t' hr hs) id
    exact inP_of hP hL h6658 h7255 h7257
  · -- the packs between two loads
    have hc3 : c.val < 3 := by omega
    obtain ⟨hok, hlen, hdom⟩ := packs_ok ⟨c.val, hc3⟩
    have hcc : (⟨c.val, by omega⟩ : Fin 4) = c := rfl
    rw [hcc] at hok hlen
    have hst := run_steps (L := L) (g := g) sAt_kernel packs _ trkW (tbl p L g (.sldw c) v) hok
      (runReq_of_free _ _ (by decide +kernel)) (runFn_of_noFn _ _ (by decide +kernel))
    rw [hlen, hdom, runV_packs] at hst
    simp only [h3, ↓reduceIte]
    rw [liftCtl_mk ⟨.sldw c, v, 1, []⟩]
    refine (trk_steps (d' := D.mk' (.sld .plain (c + 1)) v) hst ?_ ?_ ?_
      (u := { PTX.next t with sub := 0 }) (by simp only [PTX.next, hpc]) rfl
      (by simpa [PTX.next] using hacc) (by simpa [PTX.next] using hat.1.2.1)
      (fun r hr => htrk r hr)).imp (fun h t' hr hs _ => h t' hr hs) id
    · exact ev_sld _
    · rfl
    · intro r _; rfl

/-! ## `narr .plain` -/

theorem trkStep_narr_plain (_hp : Pre p L m) (_hg : g < L.threads) (_hw : g % L.block / 32 < 8)
    (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.narr .plain, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_bar_10)
  obtain rfl := fires_barArrive_cont hf
  obtain ⟨rfl, rfl⟩ := inv_plain (s := .narr .plain) (v := v) (fun _ _ h => by cases h)
    (fun _ _ h => by simp [Control.midOk] at h) hi
  simp only [code, succ, dataTag, Control.succ, erase, Option.map_some,
    Option.some.injEq] at hn
  subst hn
  rw [liftCtl_mk ⟨.narr .plain, v, 0, []⟩]
  have hpc : t.pc = 6891 := hat.1.1
  have hsub : t.sub = 0 := hat.1.2.2.1
  have hacc : t.acc = [] := hat.1.2.2.2.1
  have hsr := hat.1.2.2.2.2.2
  simp only [Control.SiteRegs] at hsr
  obtain ⟨-, -, -, hpl⟩ := hsr
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h6659, -⟩ := hpl
  rw [regs_PA.2.1] at h6659
  have h1230 : t.regs 1230 = some (negS p) := by
    have h := hat.2.1
    simp only [DataAt0] at h
    rw [regs_PA.2.2] at h
    exact h
  have htrk := hat.2.2
  let V0 : Nat → Value := fun r => if r = 1230 then negS p
    else if r = 8692 then
      joinValue (w32 (paramW p.scaleLog2Bits)) (w32 (paramW p.scaleLog2Bits))
    else vPA p L g v r
  have hst := chain_steps (L := L) (g := g) sAt_kernel pcsPB 6892 domNP V0
    (chainOk_of _ _ _ _ okPB swPB)
  rw [stopPB] at hst
  refine (trk_steps (d' := D.mk' (.pst .plain 0) v) hst ev7416 domPB_trk (fun _ _ => rfl)
    (u := PTX.next t) (by simp only [PTX.next, hpc]) hsub hacc hat.1.2.1 ?_).imp
    (fun h t' hr hs _ => h t' hr hs) id
  intro r hr
  simp only [domNP, List.mem_cons] at hr
  rcases hr with rfl | rfl | hr
  · simpa [V0, PTX.next] using h1230
  · simpa [V0, PTX.next] using h6659
  · obtain ⟨h1, h2⟩ := trkSP_ne r hr
    simp only [V0, h1, h2, ↓reduceIte, PTX.next]
    exact htrk r hr

/-! ## `pst .plain q` -/

theorem trkStep_pst_plain (_hp : Pre p L m) (_hg : g < L.threads) (_hw : g % L.block / 32 < 8)
    (q : Fin 4) (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.pst .plain q, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain ⟨rfl, rfl⟩ := inv_plain (s := .pst .plain q) (v := v) (fun _ _ h => by cases h)
    (fun _ _ h => by simp [Control.midOk] at h) hi
  obtain rfl := Option.some.inj (hc.symm.trans (pstInstr_code q))
  obtain ⟨ta, ss, sh, hI⟩ := pstInstr_st q
  rw [hI] at hf
  have hpc : t.pc = (Site.pst .plain q).pc := hat.1.1
  have hsub : t.sub = 0 := hat.1.2.2.1
  have hacc : t.acc = [] := hat.1.2.2.2.1
  obtain rfl := fires_tcSt_next (by rw [hpc]; exact notDelayed q) hf
  simp only [code, succ, dataTag, Control.succ, erase, Option.map_some,
    Option.some.injEq] at hn
  subst hn
  have htrk := hat.2.2
  fin_cases q
  · simp only [pstNext]
    have hst := chain_steps (L := L) (g := g) sAt_kernel pcsPU1 7417 (trk (.pst .plain 0))
      (tbl p L g (.pst .plain 0) v) (chainOk_of _ _ _ _ okU1 trivial)
    rw [stopU1] at hst
    refine (trk_steps (d' := D.mk' (.pst .plain 1) v) hst ev7425 domU1 (fun _ _ => rfl)
      (u := PTX.next t) (by simp only [PTX.next, hpc]; rfl) hsub hacc hat.1.2.1
      htrk).imp (fun h t' hr hs _ => h t' hr hs) id
  · simp only [pstNext]
    have hst := chain_steps (L := L) (g := g) sAt_kernel pcsPU2 7426 (trk (.pst .plain 1))
      (tbl p L g (.pst .plain 1) v) (chainOk_of _ _ _ _ okU2 trivial)
    rw [stopU2] at hst
    refine (trk_steps (d' := D.mk' (.pst .plain 2) v) hst ev7434 domU2 (fun _ _ => rfl)
      (u := PTX.next t) (by simp only [PTX.next, hpc]; rfl) hsub hacc hat.1.2.1
      htrk).imp (fun h t' hr hs _ => h t' hr hs) id
  · simp only [pstNext]
    obtain ⟨op, hop, hl⟩ := ev7435
    exact .inl fun t' hr hs _ => trk_stay (u := PTX.next t) (t := t)
      (d := ⟨.pst .plain 2, v, 0, []⟩) (d' := D.mk' (.pwst .plain 0) v)
      (by simp only [PTX.next, hpc]; exact hop) hl hat.1.2.1 (fun _ _ => rfl) htrk
      (fun r hr => ⟨List.mem_append_left _ hr, rfl⟩) t' hr hs
  · simp only [pstNext]
    obtain ⟨op, hop, hl⟩ := ev7447
    exact .inl fun t' hr hs _ => trk_stay (u := PTX.next t) (t := t)
      (d := ⟨.pst .plain 3, v, 0, []⟩) (d' := D.mk' (.pwst .plain 1) v)
      (by simp only [PTX.next, hpc]; exact hop) hl hat.1.2.1 (fun _ _ => rfl) htrk
      (fun r hr => ⟨List.mem_append_left _ hr, rfl⟩) t' hr hs

/-! ## `parr .plain` -/

theorem trkStep_parr_plain (_hp : Pre p L m) (_hg : g < L.threads) (_hw : g % L.block / 32 < 8)
    (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.parr .plain, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain ⟨rfl, rfl⟩ := inv_plain (s := .parr .plain) (v := v) (fun _ _ h => by cases h)
    (fun _ _ h => by simp [Control.midOk] at h) hi
  obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_mbarArrive_16)
  obtain rfl := fires_mbarArrive_cont hf
  simp only [code, succ, dataTag, Control.succ, erase, Option.map_some,
    Option.some.injEq] at hn
  subst hn
  rw [liftCtl_mk ⟨.parr .plain, v, 0, []⟩]
  have hpc : t.pc = 7437 := hat.1.1
  have hsub : t.sub = 0 := hat.1.2.2.1
  have hacc : t.acc = [] := hat.1.2.2.2.1
  have htrk := hat.2.2
  have hst := chain_steps (L := L) (g := g) sAt_kernel pcsPU3 7438 (trk (.parr .plain))
    (tbl p L g (.parr .plain) v) (chainOk_of _ _ _ _ okU3 trivial)
  rw [stopU3] at hst
  refine (trk_steps (d' := D.mk' (.pst .plain 3) v) hst ev7446 domU3 (fun _ _ => rfl)
    (u := PTX.next (mbarStateDest t (some 8850))) (by simp [PTX.next, mbarStateDest, hpc])
    (by simpa [PTX.next, mbarStateDest] using hsub)
    (by simpa [PTX.next, mbarStateDest] using hacc)
    (by simpa [PTX.next, mbarStateDest] using hat.1.2.1) ?_).imp
    (fun h t' hr hs _ => h t' hr hs) id
  intro r hr
  have hne : r ≠ 8850 := by
    rintro rfl; have h := n8850; rw [List.contains_iff_mem.mpr hr] at h; cases h
  simp only [PTX.next, mbarStateDest, Function.update_of_ne hne]
  exact htrk r hr

/-! ## `pwend .plain` -/

theorem trkStep_pwend_plain (_hp : Pre p L m) (_hg : g < L.threads) (_hw : g % L.block / 32 < 8)
    (v : V) (k : Fin 4) (acc : List Value) :
    TrkStep p L g ⟨.pwend .plain, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain ⟨rfl, rfl⟩ := inv_plain (s := .pwend .plain) (v := v) (fun _ _ h => by cases h)
    (fun _ _ h => by simp [Control.midOk] at h) hi
  obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_mbarWait_41)
  obtain ⟨mb, q, ok, acq', sc', rfl, rfl⟩ := fires_mbarWait_cont hf
  simp only [code, succ, dataTag, Option.some.injEq] at hn
  subst hn
  have hpc : t.pc = 7463 := hat.1.1
  have hsub : t.sub = 0 := hat.1.2.2.1
  have hacc : t.acc = [] := hat.1.2.2.2.1
  have htrk := hat.2.2
  have hcode := fun pc ins (h : sAt pc = some ins) => sAt_kernel pc ins h
  let V0 : Nat → Value := fun r => if r = 9886 then .pred ok else vP3 p L g v r
  have hd0 : ∀ r ∈ 9886 :: trk (.pwend .plain),
      (PTX.next (setReg t 9886 (.pred ok))).regs r = some (V0 r) := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · simp [PTX.next, setReg, V0]
    · have hne : r ≠ 9886 := by
        rintro rfl; have h := n9886; rw [List.contains_iff_mem.mpr hr] at h; cases h
      simp only [PTX.next, setReg, Function.update_of_ne hne, V0, hne, ↓reduceIte]
      exact htrk r hr
  have hupc : (PTX.next (setReg t 9886 (.pred ok))).pc = 7464 := by
    simp [PTX.next, setReg, hpc]
  have husub : (PTX.next (setReg t 9886 (.pred ok))).sub = 0 := by
    simpa [PTX.next, setReg] using hsub
  have huacc : (PTX.next (setReg t 9886 (.pred ok))).acc = [] := by
    simpa [PTX.next, setReg] using hacc
  have huf : (PTX.next (setReg t 9886 (.pred ok))).fault = none := by
    simpa [PTX.next, setReg] using hat.1.2.1
  cases ok
  · -- the wait failed: back to the wait
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 : StepsTo L g 7464 7465 (9886 :: trk (.pwend .plain)) V0
        (9886 :: trk (.pwend .plain)) [] V0 :=
      br_steps (taken := false) hcode br7464 nsw.1 List.mem_cons_self (by simp [V0])
    have h2 : StepsTo L g 7465 7463 (9886 :: trk (.pwend .plain)) V0
        (9886 :: trk (.pwend .plain)) [] V0 := jump_steps hcode jmp7465 nsw.2.1
    refine (trk_steps (d' := ⟨.pwend .plain, v, 0, []⟩) (h1.comp h2) ev7463 ?_ ?_ hupc husub
      huacc huf hd0).imp (fun h t' hr hs _ => h t' hr hs) id
    · show (trk (.pwend .plain)).all (9886 :: trk (.pwend .plain)).contains = true
      decide +kernel
    · intro r hr
      have hne : r ≠ 9886 := by
        rintro rfl; have h := n9886; rw [List.contains_iff_mem.mpr hr] at h; cases h
      simp only [V0, hne, ↓reduceIte]; rfl
  · -- the wait succeeded: the row sum, then the next round or the final statistics
    simp only [↓reduceIte]
    have h1 : StepsTo L g 7464 7466 (9886 :: trk (.pwend .plain)) V0
        (9886 :: trk (.pwend .plain)) [] V0 :=
      br_steps (taken := true) hcode br7464 nsw.1 List.mem_cons_self (by simp [V0])
    have h2 := ((chain_steps (L := L) (g := g) sAt_kernel pcsPE 7466 (trk (.pwend .plain))
      (vP3 p L g v) (chainOk_of _ _ _ _ okPE trivial)).congr (V₀ := V0) (fun r hr => by
        have hne : r ≠ 9886 := by
          rintro rfl; have h := n9886; rw [List.contains_iff_mem.mpr hr] at h; cases h
        simp only [V0, hne, ↓reduceIte])).of_dom (dom₀ := 9886 :: trk (.pwend .plain))
      (fun r hr => List.mem_cons_of_mem _ hr)
    rw [stopPE] at h2
    let Ve : Nat → Value := fun r => if r = 7257 then vPE p L g v 7257 else vPA p L g v 7256
    have hst := (h1.comp h2).weaken (dom'' := trkW) (V'' := Ve) (W' := [] ++ chainW pcsPE)
      (fun r hr => ⟨domPE_end r hr, by
        simp only [trkW, List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact vE_7255 p L g v
        · exact vE_7256 p L g v
        · rfl⟩) (fun _ h => h)
    have hfall := run_steps (L := L) (g := g) sAt_kernel fallIt 7605 trkW Ve okFall.1
      (runReq_of_free _ _ (by decide +kernel)) (runFn_of_noFn _ _ (by decide +kernel))
    rw [okFall.2.1, okFall.2.2] at hfall
    have htake := run_steps (L := L) (g := g) sAt_kernel takeIt 6661 trkW Ve okTake.1
      (runReq_of_free _ _ (by decide +kernel)) (runFn_of_noFn _ _ (by decide +kernel))
    rw [okTake.2.1, okTake.2.2] at htake
    have hsite : (afterRound p L g ⟨.pwend .plain, v, 0, []⟩ .plain).site = .ws .plain ∨
        (afterRound p L g ⟨.pwend .plain, v, 0, []⟩ .plain).site = .fin 0 := by
      simp only [afterRound, Control.afterRound, Control.afterPlain, liftCtl, Control.D.ite]
      split <;> simp
    rcases hst _ hupc husub huacc huf hd0 with ⟨t1, hr1, hpc1, hsub1, hacc1, hf1, -, hd1⟩ | hdd
    · rcases branch2 br7604 nsw.2.2 hfall htake t1 hpc1 hsub1 hacc1 hf1 hd1 with
        ⟨t2, hr2, hf2, hcase⟩ | hdd
      · refine .inl fun t' hr' hs' _ => ?_
        have hs2 : Stops kernel Assumptions.all L g t2 := by
          rcases hcase with ⟨h, -⟩ | ⟨h, -⟩
          · exact stops_at ev7614 h hf2
          · exact stops_at ev6676 h hf2
        obtain rfl := stop_unique hr' (hr1.trans hr2) hs' hs2
        refine trk_end hsite rfl rfl fun r hr => ?_
        rcases hcase with ⟨-, h⟩ | ⟨-, h⟩
        · exact h r hr
        · exact h r hr
      · obtain ⟨w, f, hw, ho⟩ := hdd
        exact .inr ⟨w, f, hr1.trans hw, ho⟩
    · exact .inr hdd

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data

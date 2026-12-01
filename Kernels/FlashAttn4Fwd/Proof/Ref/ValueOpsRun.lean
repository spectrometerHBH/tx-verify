-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.ValueOps
public import Kernels.FlashAttn4Fwd.Proof.Contracts

public section

/-! # Execution soundness of the FA4 value layer

The soundness theorems of the value primitives of `Ref/ValueOps`, restated over the V5 core
(`PTX.V5.Core.run`, `Tau`, `Core.Machine.Dead`, `execLocalA`) from the Flow libraries
(`Lemmas/Flow/{FloatOutcome, MaxCore, SetpCore, ArithCore, FmaPairCore, Ex2Core, MulPairCore,
SegTwoDead, SegFree, ReadRun, OutRun, SegChain}`) and the old `Ref/SoftmaxStepArithBase`:

* **Primitive steps** (§1): under an ideal (or approximate-as-exact) reading of its form that
  leaves its declines to the Core rule, one floating instruction writes its outcome
  (`exec_maxE2`, `exec_maxE3`, `exec_setpE`, `exec_setpInfE`, `exec_mulE`, `exec_subE`,
  `exec_addE`, `exec_add2E`, `exec_fma2E`, `exec_ex2E`, `exec_cvtE`); the moves and `selp` take
  the Core rule (`exec_mov`, `exec_movImm`, `exec_pack`, `exec_unpack`, `exec_selp`).
* **Runs** (§2): `RItem.exec`, `OItem.exec`, `XItem.exec` (one item's local step) and `rRun`,
  `oRun`, `xRun` (a straight-line run: under its condition `run` reaches the end with every
  written register at its value after the run and every other register kept; otherwise the
  thread is dead).
* **Segments** (§3): a two-lane `segmentExact` instance (`segTwo_run`) either jumps to its end
  with the template's exact values or faults.
* **Pieces** (§4): `StepsTo` (a stretch of local steps from a `pc` between register values, with
  its acceptance condition), its composition, and the generic chain `PieceSpec.chain_steps`.
* **The kernel's assumptions** (§5): outside the software `exp2` and peer-bit sites, `asms` reads
  every form as `OItem.Rule` says (`orules_asms`, `rule_pc`, ...); the runs and the software
  `exp2` instances under `asms` as `StepsTo` (`stepsTo_orun`, `stepsTo_rrun`, `stepsTo_sw`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Assumption PTX.V5.Core

noncomputable section

variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

/-! ## 0. Local steps and dead threads -/

/-- A local step that succeeds is one step of `run`. -/
theorem tauStep_of_ok {t t1 : TState} {op : Op} (hc : K.code[t.pc]? = some ⟨none, op⟩)
    (hl : op.isLocal = true) (hf : t.fault = none) (he : execLocalA A L g t op = .ok t1) :
    tauStep K A L g t = some t1 := by
  simp [tauStep, out_tau (ins := ⟨none, op⟩) hf hc (by simp [guardHolds, pure, Except.pure]) hl
    he]

/-- A local step that fails makes the thread dead. -/
theorem dead_of_error {t : TState} {op : Op} {f : Fault} (hc : K.code[t.pc]? = some ⟨none, op⟩)
    (hl : op.isLocal = true) (hf : t.fault = none) (he : execLocalA A L g t op = .error f) :
    Machine.Dead (K := K) (A := A) (L := L) (g := g) t :=
  Machine.dead_of_ub (out_ub (ins := ⟨none, op⟩) hf hc (by simp [guardHolds, pure, Except.pure])
    hl he)

/-- A thread whose local steps reach a dead thread is dead. -/
theorem dead_of_rtg {t t1 : TState} (h : Relation.ReflTransGen (Tau K A L g) t t1)
    (hd : Machine.Dead (K := K) (A := A) (L := L) (g := g) t1) :
    Machine.Dead (K := K) (A := A) (L := L) (g := g) t := by
  obtain ⟨u, f, hu, ho⟩ := hd
  exact ⟨u, f, h.trans hu, ho⟩

theorem dead_of_run {n : Nat} {t t1 : TState} (h : run K A L g n t = some t1)
    (hd : Machine.Dead (K := K) (A := A) (L := L) (g := g) t1) :
    Machine.Dead (K := K) (A := A) (L := L) (g := g) t :=
  dead_of_rtg (run_rtg h) hd

/-- The step of an outcome that is no value fails. -/
theorem err_map {E : Exec Value} {F : Value → TState} (h : ¬ ∃ v, E = .ok v) :
    ∃ f, E.map F = .error f := by
  rcases hE : E with f | v
  · exact ⟨f, rfl⟩
  · exact absurd ⟨v, hE⟩ h

/-! ### Folds of register writes -/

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

theorem foldl_update_other {R : Nat → Option Value} {r : Nat} :
    ∀ (l : List (Nat × Value)), r ∉ l.map Prod.fst →
      (l.foldl (fun (R : Nat → Option Value) (p : Nat × Value) =>
        Function.update R p.1 (some p.2)) R) r = R r
  | [], _ => rfl
  | p :: l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.foldl_cons]
    rw [foldl_update_other l h.2, Function.update_of_ne h.1]

/-! ## 1. Primitive steps -/

/-- The steps of the Core rules below: read the sources' data, then the lane rule. -/
macro "core_float" : tactic => `(tactic|
  simp [execLocal, Op.rule, FloatInstr.rule, execFloat, boolCombine, coreFloat,
    FloatFmt.bytes, floatLane, readValue, readReg, bind, Except.bind, Except.map, pure,
    Except.pure, throw, throwThe, MonadExceptOf.throw, *])

/-- `core_float` for operands given by `OpndIs`. -/
macro "core_float_op" : tactic => `(tactic|
  simp [execLocal, Op.rule, FloatInstr.rule, execFloat, boolCombine, coreFloat,
    FloatFmt.bytes, floatLane, bind, Except.bind, Except.map, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw, *])

theorem bindRead_map' {α β γ : Type} (x : Option (Exec α)) (k : α → Option (Exec β))
    (F : β → γ) :
    (bindRead x k).map (Except.map F) = bindRead x fun a => (k a).map (Except.map F) := by
  rcases x with _ | (e | a) <;> rfl

theorem readERealPair_reg_val {t : TState} {r : Nat} {v : Value} (h : t.regs r = some v) :
    readERealPair L g t (.reg r) = pairRead v := by
  simp only [readERealPair, pairRead, readValue, readReg, h, pure, Except.pure]
  rfl

theorem finiteVal_of {v : Value} {x : ℝ} (h : valFloat .f32 v = .ok x) :
    finiteVal v = some (.ok x) := by
  simp [finiteVal, V5.Domain.readEReal_of_valFloat h, bindRead, pure, Except.pure]

/-! ### `max.f32` -/

theorem maxOp_form (d : Nat) (srcs : List Nat) :
    FloatForm.ofOp (maxOp d srcs) = some (.max .f32) := by
  simp [FloatForm.ofOp]

theorem execLocal_max2_core {t : TState} {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    execLocal L g t (maxOp d [a, b]) =
      (coreFloat maxI [va, vb]).map fun v => PTX.next (setReg t d v) := by
  have hl : ∀ xs, FloatInstr.lane
      { op := .max, ty := FTy.mk .f32 1, dsts := [some d], srcs := [.reg a, .reg b] } xs =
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

theorem execLocal_max3_core {t : TState} {d a b c : Nat} {va vb vc : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) (hc : t.regs c = some vc) :
    execLocal L g t (maxOp d [a, b, c]) =
      (coreFloat maxI [va, vb, vc]).map fun v => PTX.next (setReg t d v) := by
  have hl : ∀ xs, FloatInstr.lane
      { op := .max, ty := FTy.mk .f32 1, dsts := [some d], srcs := [.reg a, .reg b, .reg c] }
        xs = FloatInstr.lane maxI xs := fun _ => rfl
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

theorem execIdeal_max2 {t : TState} {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    execIdealFloat L g t (maxOp d [a, b]) =
      (idealMax [va, vb]).map (Except.map fun v => PTX.next (setReg t d v)) := by
  simp only [List.map_cons, List.map_nil, execIdealFloat, idealMax,
    V5.Domain.readERealOpnd_reg ha, V5.Domain.readERealOpnd_reg hb, bindRead_map',
    beq_self_eq_true, ↓reduceIte, Option.map_some, Except.map, pure, Except.pure]

theorem execIdeal_max3 {t : TState} {d a b c : Nat} {va vb vc : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) (hc : t.regs c = some vc) :
    execIdealFloat L g t (maxOp d [a, b, c]) =
      (idealMax [va, vb, vc]).map (Except.map fun v => PTX.next (setReg t d v)) := by
  simp only [List.map_cons, List.map_nil, execIdealFloat, idealMax,
    V5.Domain.readERealOpnd_reg ha, V5.Domain.readERealOpnd_reg hb,
    V5.Domain.readERealOpnd_reg hc, bindRead_map', beq_self_eq_true, ↓reduceIte,
    Option.map_some, Except.map, pure, Except.pure]

/-- **The local step of `max.f32 d, a, b`** writes the outcome `maxE` or faults. -/
theorem exec_maxE2 {t : TState} (hI : IdealAt A (.max .f32) L g t)
    (hD : V5.Step.DeclineAt A (.max .f32) L g t) {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    execLocalA A L g t (maxOp d [a, b]) =
      (maxE [va, vb]).map fun v => PTX.next (setReg t d v) := by
  have hi := execIdeal_max2 (L := L) (g := g) (d := d) ha hb
  unfold maxE
  cases hv : idealMax [va, vb] with
  | none => rw [hD _ (maxOp_form d [a, b]) (by rw [hi, hv]; rfl), execLocal_max2_core ha hb]
  | some r => rw [hI _ (maxOp_form d [a, b]) _ (by rw [hi, hv]; rfl)]

/-- **The local step of `max.f32 d, a, b, c`** writes the outcome `maxE` or faults. -/
theorem exec_maxE3 {t : TState} (hI : IdealAt A (.max .f32) L g t)
    (hD : V5.Step.DeclineAt A (.max .f32) L g t) {d a b c : Nat} {va vb vc : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) (hc : t.regs c = some vc) :
    execLocalA A L g t (maxOp d [a, b, c]) =
      (maxE [va, vb, vc]).map fun v => PTX.next (setReg t d v) := by
  have hi := execIdeal_max3 (L := L) (g := g) (d := d) ha hb hc
  unfold maxE
  cases hv : idealMax [va, vb, vc] with
  | none =>
    rw [hD _ (maxOp_form d [a, b, c]) (by rw [hi, hv]; rfl), execLocal_max3_core ha hb hc]
  | some r => rw [hI _ (maxOp_form d [a, b, c]) _ (by rw [hi, hv]; rfl)]

/-! ### Operands that read as a value -/

/-- The operand `o` of a 32-bit floating source reads as `v`, for data movement and as the ideal
rule reads it. -/
@[expose] def OpndIs (L : Launch) (g : Nat) (t : TState) (o : Opnd) (v : Value) : Prop :=
  readValue L g t 32 o = .ok v ∧ readERealOpnd t .f32 o = readEReal .f32 v

theorem OpndIs.reg {t : TState} {r : Nat} {v : Value} (h : t.regs r = some v) :
    OpndIs L g t (.reg r) v :=
  ⟨by simp [readValue, readReg, h, pure, Except.pure], V5.Domain.readERealOpnd_reg h⟩

theorem OpndIs.imm {t : TState} {b : Nat} :
    OpndIs L g t (.f32imm b) (.bits 32 (BitVec.ofNat 64 b)) :=
  ⟨rfl, rfl⟩

/-! ### Comparisons -/

theorem execLocal_setp_core {t : TState} {c : FCmp} {fz : Bool} {p : Nat} {a b : Opnd}
    {va vb : Value} (ha : OpndIs L g t a va) (hb : OpndIs L g t b vb) :
    execLocal L g t (.float { setpI c fz with dsts := [some p], srcs := [a, b] }) =
      (coreSetp (setpI c fz) va vb).map fun r => PTX.next (setReg t p (.pred r)) := by
  have hl : FloatInstr.lane { setpI c fz with dsts := [some p], srcs := [a, b] } =
      FloatInstr.lane (setpI c fz) := rfl
  obtain ⟨ha, -⟩ := ha; obtain ⟨hb, -⟩ := hb
  unfold coreSetp
  cases hxa : classify .f32 va with
  | error e => core_float_op
  | ok xa =>
  cases hxb : classify .f32 vb with
  | error e => core_float_op
  | ok xb =>
  cases hlane : FloatInstr.lane (setpI c fz) [xa, xb] with
  | none => core_float_op
  | some o =>
    cases o with
    | pred r => core_float_op
    | val v => simp [FloatInstr.lane, FloatInstr.rule] at hlane

theorem bindRead_map_bool {α : Type} (x : Option (Exec α)) (k : α → Option (Exec Bool))
    (F : Bool → TState) :
    (bindRead x k).map (Except.map F) = bindRead x fun a => (k a).map (Except.map F) := by
  rcases x with _ | (e | a) <;> rfl

theorem execIdeal_setp {t : TState} {c : FCmp} {cmp : Cmp} {fz : Bool} {p : Nat}
    {a b : Opnd} {va vb : Value} (hc : c = .ord cmp ∨ c = .unord cmp)
    (ha : OpndIs L g t a va) (hb : OpndIs L g t b vb) :
    execIdealFloat L g t (.float { setpI c fz with dsts := [some p], srcs := [a, b] }) =
      (idealSetp c va vb).map (Except.map fun r => PTX.next (setReg t p (.pred r))) := by
  have hbase : fcmpBase c = some cmp := by rcases hc with rfl | rfl <;> rfl
  rw [idealSetp, hbase]
  rcases hc with rfl | rfl <;>
  · simp only [execIdealFloat, ha.2, hb.2, bindRead_map_bool]
    rcases readEReal .f32 va with _ | (e | x)
    · rfl
    · rfl
    rcases readEReal .f32 vb with _ | (e | y) <;> rfl

/-- **The local step of a comparison** with no infinite constant operand writes the outcome
`setpE` or faults. -/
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
  have hI := execIdeal_setp (fz := fz) (p := p) hc ha hb
  unfold setpE
  cases hv : idealSetp c va vb with
  | none => rw [hD _ hf (by rw [hI, hv]; rfl), execLocal_setp_core ha hb]
  | some r => rw [hA _ hf _ (by rw [hI, hv]; rfl)]

/-- **The local step of a comparison with an infinite constant operand** (the form `setpInf`)
writes the outcome `setpE` or faults. -/
theorem exec_setpInfE {t : TState} (hA : IdealAt A (.setpInf .f32) L g t)
    (hD : V5.Step.DeclineAt A (.setpInf .f32) L g t) {c : FCmp} {cmp : Cmp} {fz : Bool}
    {p : Nat} {a b : Opnd} {va vb : Value} (hc : c = .ord cmp ∨ c = .unord cmp)
    (hinf : (isInfConst a || isInfConst b) = true)
    (ha : OpndIs L g t a va) (hb : OpndIs L g t b vb) :
    execLocalA A L g t (.float { setpI c fz with dsts := [some p], srcs := [a, b] }) =
      (setpE c fz va vb).map fun r => PTX.next (setReg t p (.pred r)) := by
  have hf : FloatForm.ofOp (.float { setpI c fz with dsts := [some p], srcs := [a, b] }) =
      some (.setpInf .f32) := by
    rcases hc with rfl | rfl <;> simp [FloatForm.ofOp, hinf]
  have hI := execIdeal_setp (fz := fz) (p := p) hc ha hb
  unfold setpE
  cases hv : idealSetp c va vb with
  | none => rw [hD _ hf (by rw [hI, hv]; rfl), execLocal_setp_core ha hb]
  | some r => rw [hA _ hf _ (by rw [hI, hv]; rfl)]

/-! ### Scalar arithmetic -/

theorem execLocal_mul_core {t : TState} {fz : Bool} {d : Nat} {a b : Opnd} {va vb : Value}
    (ha : OpndIs L g t a va) (hb : OpndIs L g t b vb) :
    execLocal L g t (.float { mulI fz with dsts := [some d], srcs := [a, b] }) =
      (coreFloat (mulI fz) [va, vb]).map fun v => PTX.next (setReg t d v) := by
  have hl : FloatInstr.lane { mulI fz with dsts := [some d], srcs := [a, b] } =
      FloatInstr.lane (mulI fz) := rfl
  obtain ⟨ha, -⟩ := ha; obtain ⟨hb, -⟩ := hb
  cases hxa : classify .f32 va with
  | error e => core_float_op
  | ok xa =>
  cases hxb : classify .f32 vb with
  | error e => core_float_op
  | ok xb =>
  cases hlane : FloatInstr.lane (mulI fz) [xa, xb] with
  | none => core_float_op
  | some o => cases o <;> core_float_op

theorem execLocal_sub_core {t : TState} {fz : Bool} {d : Nat} {a b : Opnd} {va vb : Value}
    (ha : OpndIs L g t a va) (hb : OpndIs L g t b vb) :
    execLocal L g t (.float { subI fz with dsts := [some d], srcs := [a, b] }) =
      (coreFloat (subI fz) [va, vb]).map fun v => PTX.next (setReg t d v) := by
  have hl : FloatInstr.lane { subI fz with dsts := [some d], srcs := [a, b] } =
      FloatInstr.lane (subI fz) := rfl
  obtain ⟨ha, -⟩ := ha; obtain ⟨hb, -⟩ := hb
  cases hxa : classify .f32 va with
  | error e => core_float_op
  | ok xa =>
  cases hxb : classify .f32 vb with
  | error e => core_float_op
  | ok xb =>
  cases hlane : FloatInstr.lane (subI fz) [xa, xb] with
  | none => core_float_op
  | some o => cases o <;> core_float_op

theorem execLocal_add_core {t : TState} {fz : Bool} {d : Nat} {a b : Opnd} {va vb : Value}
    (ha : OpndIs L g t a va) (hb : OpndIs L g t b vb) :
    execLocal L g t (.float { addI fz with dsts := [some d], srcs := [a, b] }) =
      (coreFloat (addI fz) [va, vb]).map fun v => PTX.next (setReg t d v) := by
  have hl : FloatInstr.lane { addI fz with dsts := [some d], srcs := [a, b] } =
      FloatInstr.lane (addI fz) := rfl
  obtain ⟨ha, -⟩ := ha; obtain ⟨hb, -⟩ := hb
  cases hxa : classify .f32 va with
  | error e => core_float_op
  | ok xa =>
  cases hxb : classify .f32 vb with
  | error e => core_float_op
  | ok xb =>
  cases hlane : FloatInstr.lane (addI fz) [xa, xb] with
  | none => core_float_op
  | some o => cases o <;> core_float_op

/-- **The local step of `mul{.ftz}.f32 d, a, b`** writes the outcome `mulE` or faults. -/
theorem exec_mulE {t : TState} (hI : IdealAt A (.mul .f32) L g t)
    (hD : V5.Step.DeclineAt A (.mul .f32) L g t) {fz : Bool} {d : Nat} {a b : Opnd}
    {va vb : Value} (ha : OpndIs L g t a va) (hb : OpndIs L g t b vb) :
    execLocalA A L g t (.float { mulI fz with dsts := [some d], srcs := [a, b] }) =
      (mulE fz va vb).map fun v => PTX.next (setReg t d v) := by
  have hf : FloatForm.ofOp (.float { mulI fz with dsts := [some d], srcs := [a, b] }) =
      some (.mul .f32) := by simp [FloatForm.ofOp]
  have hi : execIdealFloat L g t (.float { mulI fz with dsts := [some d], srcs := [a, b] }) =
      (idealMul va vb).map (Except.map fun v => PTX.next (setReg t d v)) := by
    simp only [execIdealFloat, idealMul, ha.2, hb.2, bindRead_map', Option.map_map,
      Function.comp_def, Except.map, pure, Except.pure]
  unfold mulE
  cases hv : idealMul va vb with
  | none => rw [hD _ hf (by rw [hi, hv]; rfl), execLocal_mul_core ha hb]
  | some r => rw [hI _ hf _ (by rw [hi, hv]; rfl)]

/-- **The local step of `sub{.ftz}.f32 d, a, b`** writes the outcome `subE` or faults. -/
theorem exec_subE {t : TState} (hI : IdealAt A (.subRn .f32) L g t)
    (hD : V5.Step.DeclineAt A (.subRn .f32) L g t) {fz : Bool} {d : Nat} {a b : Opnd}
    {va vb : Value} (ha : OpndIs L g t a va) (hb : OpndIs L g t b vb) :
    execLocalA A L g t (.float { subI fz with dsts := [some d], srcs := [a, b] }) =
      (subE fz va vb).map fun v => PTX.next (setReg t d v) := by
  have hf : FloatForm.ofOp (.float { subI fz with dsts := [some d], srcs := [a, b] }) =
      some (.subRn .f32) := by simp [FloatForm.ofOp]
  have hi : execIdealFloat L g t (.float { subI fz with dsts := [some d], srcs := [a, b] }) =
      (idealSub va vb).map (Except.map fun v => PTX.next (setReg t d v)) := by
    simp only [execIdealFloat, idealSub, ha.2, hb.2, bindRead_map', Option.map_map,
      Function.comp_def, Except.map, pure, Except.pure]
  unfold subE
  cases hv : idealSub va vb with
  | none => rw [hD _ hf (by rw [hi, hv]; rfl), execLocal_sub_core ha hb]
  | some r => rw [hI _ hf _ (by rw [hi, hv]; rfl)]

/-- **The local step of `add{.ftz}.f32 d, a, b`** writes the outcome `floatE (addI fz)` or
faults. -/
theorem exec_addE {t : TState} (hI : IdealAt A (.add .f32) L g t)
    (hD : V5.Step.DeclineAt A (.add .f32) L g t) {fz : Bool} {d : Nat} {a b : Opnd}
    {va vb : Value} (ha : OpndIs L g t a va) (hb : OpndIs L g t b vb) :
    execLocalA A L g t (.float { addI fz with dsts := [some d], srcs := [a, b] }) =
      (floatE (addI fz) [va, vb]).map fun v => PTX.next (setReg t d v) := by
  have hf : FloatForm.ofOp (.float { addI fz with dsts := [some d], srcs := [a, b] }) =
      some (.add .f32) := by simp [FloatForm.ofOp]
  have hi : execIdealFloat L g t (.float { addI fz with dsts := [some d], srcs := [a, b] }) =
      (idealVal (addI fz) [va, vb]).map (Except.map fun v => PTX.next (setReg t d v)) := by
    simp only [execIdealFloat, idealVal, ha.2, hb.2, bindRead_map', Option.map_map,
      Function.comp_def, Except.map, pure, Except.pure]
  unfold floatE
  cases hv : idealVal (addI fz) [va, vb] with
  | none => rw [hD _ hf (by rw [hi, hv]; rfl), execLocal_add_core ha hb]
  | some r => rw [hI _ hf _ (by rw [hi, hv]; rfl)]

/-! ### Packed arithmetic -/

theorem execLocal_add2_core {t : TState} {d a b : Nat} {va vb : Value}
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

/-- **The local step of `add.rn.f32x2 d, a, b`** writes the outcome `add2E` or faults. -/
theorem exec_add2E {t : TState} (hI : IdealAt A .addRnF32x2 L g t)
    (hD : V5.Step.DeclineAt A .addRnF32x2 L g t) {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    execLocalA A L g t (.float { add2I with dsts := [some d], srcs := [.reg a, .reg b] }) =
      (add2E va vb).map fun v => PTX.next (setReg t d v) := by
  have hf : FloatForm.ofOp (.float { add2I with dsts := [some d], srcs := [.reg a, .reg b] }) =
      some .addRnF32x2 := by simp [FloatForm.ofOp]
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
  unfold add2E
  cases hv : idealAdd2 va vb with
  | none => rw [hD _ hf (by rw [hi, hv]; rfl), execLocal_add2_core ha hb]
  | some r => rw [hI _ hf _ (by rw [hi, hv]; rfl)]

/-- `fma.rn.f32x2 d, a, b, c`. -/
abbrev fma2Op (d a b c : Nat) : Op :=
  .float { fma2I with dsts := [some d], srcs := [.reg a, .reg b, .reg c] }

theorem fma2Op_form (d a b c : Nat) :
    FloatForm.ofOp (fma2Op d a b c) = some .fmaRnF32x2 := by
  simp [FloatForm.ofOp]

theorem execLocal_fma2_core {t : TState} {d a b c : Nat} {va vb vc : Value}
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

theorem execIdeal_fma2 {t : TState} {d a b c : Nat} {va vb vc : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) (hc : t.regs c = some vc) :
    execIdealFloat L g t (fma2Op d a b c) =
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

/-- **The local step of `fma.rn.f32x2 d, a, b, c`** writes the outcome `fma2E` or faults. -/
theorem exec_fma2E {t : TState} (hI : IdealAt A .fmaRnF32x2 L g t)
    (hD : V5.Step.DeclineAt A .fmaRnF32x2 L g t) {d a b c : Nat} {va vb vc : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) (hc : t.regs c = some vc) :
    execLocalA A L g t (fma2Op d a b c) =
      (fma2E va vb vc).map fun v => PTX.next (setReg t d v) := by
  have hi := execIdeal_fma2 (L := L) (g := g) (d := d) ha hb hc
  unfold fma2E
  cases hv : idealFma2 va vb vc with
  | none => rw [hD _ (fma2Op_form d a b c) (by rw [hi, hv]; rfl), execLocal_fma2_core ha hb hc]
  | some r => rw [hI _ (fma2Op_form d a b c) _ (by rw [hi, hv]; rfl)]

/-! ### The approximate power of two and the conversion -/

theorem execLocal_ex2_core {t : TState} {fz : Bool} {d : Nat} {a : Opnd} {va : Value}
    (ha : OpndIs L g t a va) :
    execLocal L g t (.float { ex2I fz with dsts := [some d], srcs := [a] }) =
      (coreFloat (ex2I fz) [va]).map fun v => PTX.next (setReg t d v) := by
  have hl : FloatInstr.lane { ex2I fz with dsts := [some d], srcs := [a] } =
      FloatInstr.lane (ex2I fz) := rfl
  obtain ⟨ha, -⟩ := ha
  cases hxa : classify .f32 va with
  | error e => core_float_op
  | ok xa =>
  cases hlane : FloatInstr.lane (ex2I fz) [xa] with
  | none => core_float_op
  | some o => cases o <;> core_float_op

/-- **The local step of `ex2.approx{.ftz}.f32 d, a`** writes the outcome `ex2E` or faults. -/
theorem exec_ex2E {t : TState} (hA : V5.Step.ApproxAt A (.ex2 .f32) L g t)
    (hD : V5.Step.ApproxDeclineAt A (.ex2 .f32) L g t) {fz : Bool} {d : Nat} {a : Opnd}
    {va : Value} (ha : OpndIs L g t a va) :
    execLocalA A L g t (.float { ex2I fz with dsts := [some d], srcs := [a] }) =
      (ex2E fz va).map fun v => PTX.next (setReg t d v) := by
  have hf : ApproxForm.ofOp (.float { ex2I fz with dsts := [some d], srcs := [a] }) =
      some (.ex2 .f32) := by simp [ApproxForm.ofOp]
  have hI : execApproxExact t (.float { ex2I fz with dsts := [some d], srcs := [a] }) =
      (ex2Val va).map (Except.map fun v => PTX.next (setReg t d v)) := by
    have hr : readFinite t .f32 a = finiteVal va := by simp only [readFinite, finiteVal, ha.2]
    simp only [execApproxExact, ex2Val, hr, bindRead_map']
    rcases finiteVal va with _ | (e | x)
    · rfl
    · rfl
    rfl
  unfold ex2E
  cases hv : ex2Val va with
  | none => rw [hD _ hf (by rw [hI, hv]; rfl), execLocal_ex2_core ha]
  | some r => rw [hA _ hf _ (by rw [hI, hv]; rfl)]

/-- **The local step of `cvt.rn.f16x2.f32 d, a, b`** writes the outcome `cvtPairE` or faults. -/
theorem exec_cvtE {t : TState} (hA : IdealAt A .cvtRnF16x2F32 L g t)
    (hD : V5.Step.DeclineAt A .cvtRnF16x2F32 L g t) {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    execLocalA A L g t (.cvt (V5.Domain.cvtPairInstr d a b)) =
      (V5.Domain.cvtPairE va vb).map fun v => PTX.next (setReg t d v) := by
  have hf : FloatForm.ofOp (.cvt (V5.Domain.cvtPairInstr d a b)) = some .cvtRnF16x2F32 := by
    simp [FloatForm.ofOp, CvtInstr.widenF16?, CvtInstr.packF16?, CvtInstr.plain]
  have hra := V5.Domain.readERealOpnd_reg (fmt := .f32) ha
  have hrb := V5.Domain.readERealOpnd_reg (fmt := .f32) hb
  have hI : execIdealFloat L g t (.cvt (V5.Domain.cvtPairInstr d a b)) =
      bindRead (readEReal .f32 va) fun x => bindRead (readEReal .f32 vb) fun y =>
        some (pure (PTX.next (setReg t d (.pair (erealValue .f16 y) (erealValue .f16 x))))) := by
    simp [execIdealFloat, CvtInstr.widenF16?, CvtInstr.packF16?, CvtInstr.plain, hra, hrb]
  unfold V5.Domain.cvtPairE
  rcases hx : readEReal .f32 va with _ | (e | x)
  · rw [hD _ hf (by rw [hI, hx]; rfl), V5.Domain.execLocal_cvtPair ha hb]
  · rw [hA _ hf _ (by rw [hI, hx]; rfl)]; rfl
  · rcases hy : readEReal .f32 vb with _ | (e | y)
    · rw [hD _ hf (by rw [hI, hx, hy]; rfl), V5.Domain.execLocal_cvtPair ha hb]
    · rw [hA _ hf _ (by rw [hI, hx, hy]; rfl)]; rfl
    · rw [hA _ hf _ (by rw [hI, hx, hy]; rfl)]; rfl

/-! ### Moves and selection (the Core rule) -/

section Moves
variable {t : TState}

/-- **`mov.b32 d, 0f…`** writes the constant's bits. -/
theorem exec_movImm {d b : Nat} (hS : SegFreePc A t.pc)
    (hR : ∀ a ∈ A, a.localRule L g t (.move ⟨.scalar, .int .b 32, [some d], [.f32imm b]⟩) = none) :
    execLocalA A L g t (.move ⟨.scalar, .int .b 32, [some d], [.f32imm b]⟩) =
      .ok (PTX.next (setReg t d (.bits 32 (BitVec.ofNat 64 b)))) := by
  simp [hS.exec rfl, execLocalRule_of_none hR,
    execLocal_move (m := ⟨.scalar, .int .b 32, [some d], [.f32imm b]⟩) rfl, execMove,
    DType.width, readValue, readBits, Value.bytes, bind, Except.bind, pure, Except.pure]

/-- **`mov.b32 d, a`** copies a four-byte value and faults on any other. -/
theorem exec_mov {d a : Nat} {va : Value} (hS : SegFreePc A t.pc) (ha : t.regs a = some va)
    (hR : ∀ x ∈ A, x.localRule L g t (.move ⟨.scalar, .int .b 32, [some d], [.reg a]⟩) = none) :
    execLocalA A L g t (.move ⟨.scalar, .int .b 32, [some d], [.reg a]⟩) =
      if va.bytes = 4 then .ok (PTX.next (setReg t d va)) else .error .typeMismatch := by
  simp only [hS.exec rfl, execLocalRule_of_none hR, execLocal, Op.rule, MoveInstr.rule, execMove,
    readValue, readReg]
  by_cases h : va.bytes = 4 <;>
    simp [h, ha, DType.width, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw]

/-- **`mov.b64 d, {a, b}`** joins two four-byte values and faults on any other. -/
theorem exec_pack {d a b : Nat} {va vb : Value} (hS : SegFreePc A t.pc) (ha : t.regs a = some va)
    (hb : t.regs b = some vb)
    (hR : ∀ x ∈ A,
      x.localRule L g t (.move ⟨.pack, .int .b 64, [some d], [.reg a, .reg b]⟩) = none) :
    execLocalA A L g t (.move ⟨.pack, .int .b 64, [some d], [.reg a, .reg b]⟩) =
      if va.bytes = 4 ∧ vb.bytes = 4 then .ok (PTX.next (setReg t d (joinValue va vb)))
      else .error .typeMismatch := by
  simp only [hS.exec rfl, execLocalRule_of_none hR, execLocal, Op.rule, MoveInstr.rule, execMove,
    readValue, readReg]
  by_cases h : va.bytes = 4 ∧ vb.bytes = 4 <;>
    simp [h, ha, hb, DType.width, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw]

/-- **`mov.b64 {lo, hi}, a`** splits an eight-byte value of two four-byte halves and faults on
any other. -/
theorem exec_unpack {lo hi a : Nat} {va : Value} (hS : SegFreePc A t.pc) (ha : t.regs a = some va)
    (hR : ∀ x ∈ A,
      x.localRule L g t (.move ⟨.unpack, .int .b 64, [some lo, some hi], [.reg a]⟩) = none) :
    execLocalA A L g t (.move ⟨.unpack, .int .b 64, [some lo, some hi], [.reg a]⟩) =
      if va.bytes = 8 ∧ (splitValue 64 va).1.bytes = 4 ∧ (splitValue 64 va).2.bytes = 4 then
        .ok (PTX.next (setReg (setReg t lo (splitValue 64 va).1) hi (splitValue 64 va).2))
      else .error .typeMismatch := by
  simp only [hS.exec rfl, execLocalRule_of_none hR,
    execLocal_move (m := ⟨.unpack, .int .b 64, [some lo, some hi], [.reg a]⟩) rfl, execMove,
    DType.width, readValue, readReg, ha]
  by_cases h8 : va.bytes = 8 <;>
    by_cases h4 : (splitValue 64 va).1.bytes = 4 ∧ (splitValue 64 va).2.bytes = 4 <;>
    simp [h8, h4, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- A register or `0f` operand reads as its value. -/
theorem readValue_sel {V : Nat → Value} {o : Opnd} (hk : isRegOrF32 o = true)
    (hr : ∀ r, o = .reg r → t.regs r = some (V r)) :
    readValue L g t 32 o = .ok (opndVal V o) := by
  cases o <;> simp only [isRegOrF32, Bool.false_eq_true] at hk
  · rename_i r
    simp [readValue, readReg, opndVal, hr r rfl, pure, Except.pure]
  · simp [readValue, readBits, opndVal, bind, Except.bind, pure, Except.pure]

/-- **`selp.f32 d, a, b, p`** on a predicate selects the register or `0f` operand's value and
faults on one that has no four bytes. -/
theorem exec_selp {V : Nat → Value} {d p : Nat} {a b : Opnd} {pick : Bool} (hS : SegFreePc A t.pc)
    (hp : t.regs p = some (.pred pick)) (hk : isRegOrF32 (if pick then a else b) = true)
    (hr : ∀ r, (if pick then a else b) = .reg r → t.regs r = some (V r))
    (hR : ∀ x ∈ A,
      x.localRule L g t (.int ⟨.selp, .float .f32, false, [some d], [a, b, .reg p]⟩) = none) :
    execLocalA A L g t (.int ⟨.selp, .float .f32, false, [some d], [a, b, .reg p]⟩) =
      if (opndVal V (if pick then a else b)).bytes = 4 then
        .ok (PTX.next (setReg t d (opndVal V (if pick then a else b))))
      else .error .typeMismatch := by
  have hsel := readValue_sel (L := L) (g := g) hk hr
  simp only [hS.exec rfl, execLocalRule_of_none hR,
    execLocal_selp (i := ⟨.selp, .float .f32, false, [some d], [a, b, .reg p]⟩) rfl, execMove,
    DType.width, readReg, hp]
  simp only [bind, Except.bind, pure, Except.pure]
  rw [hsel]
  by_cases h4 : (opndVal V (if pick then a else b)).bytes = 4 <;>
    simp [h4, throw, throwThe, MonadExceptOf.throw]

end Moves

/-! ## 2. Straight-line runs -/

/-! ### Read runs -/

namespace RItem

theorem code_of {pc : Nat} {it : RItem} (h : it.codeB K pc = true) :
    K.code[pc]? = some ⟨none, it.op⟩ := by
  cases it with
  | fmax d a b c =>
    cases c <;> simp only [codeB] at h <;> split at h <;>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    · obtain ⟨⟨h1, h2⟩, h3⟩ := h; subst h1 h2 h3; rename_i hc; exact hc
    · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h; subst h1 h2 h3 h4; rename_i hc; exact hc
  | _ =>
    simp only [codeB] at h
    split at h <;> simp only [Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    all_goals first
      | (obtain ⟨⟨h1, h2⟩, h3⟩ := h; subst h1 h2 h3; rename_i hc; exact hc)
      | (obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h; subst h1 h2 h3 h4 h5; rename_i hc; exact hc)
      | (obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h; subst h1 h2 h3 h4; rename_i hc; exact hc)

theorem op_isLocal (it : RItem) (hv : it.op.varyingSregs = []) : it.op.isLocal = true := by
  cases it with
  | fmax d a b c => rfl
  | andImm d a k => simp only [op] at hv ⊢; simp [Op.isLocal, hv]
  | setpImm cmp ty p a k => simp only [op] at hv ⊢; simp [Op.isLocal, hv]
  | unpack lo hi a => simp only [op] at hv ⊢; simp [Op.isLocal, hv]
  | selp d a b p => simp only [op] at hv ⊢; simp [Op.isLocal, hv]

/-- Only a `max.f32` item is a floating form of the ideal-real assumption. -/
theorem floatForm_none (it : RItem) (h : it.isMax = false) : FloatForm.ofOp it.op = none := by
  cases it <;> simp_all [isMax, op, FloatForm.ofOp]

/-- No item is an approximate form. -/
theorem approxForm_none (it : RItem) : ApproxForm.ofOp it.op = none := by
  cases it <;> simp [op, ApproxForm.ofOp]

theorem vals_keys (V : Nat → Value) (it : RItem) : (it.vals V).map Prod.fst = it.writes := by
  cases it <;> rfl

/-- **One item**: under its condition the instruction steps to `post`; otherwise it fails. A
`max.f32` takes the ideal rule, or the Core rule where the ideal rule declines (`hI`, `hD`);
every other item the Core rule (`hL`). -/
theorem exec (it : RItem) {V : Nat → Value} {t : TState}
    (hS : SegFreePc A t.pc) (hI : IdealAt A (.max .f32) L g t)
    (hD : V5.Step.DeclineAt A (.max .f32) L g t)
    (hr : ∀ r ∈ it.reads, t.regs r = some (V r)) (hq : it.req V = true)
    (hL : it.isMax = false → ∀ a ∈ A, a.localRule L g t it.op = none) :
    (it.cond V → execLocalA A L g t it.op = .ok (it.post V t)) ∧
      (¬ it.cond V → ∃ f, execLocalA A L g t it.op = .error f) := by
  cases it with
  | andImm d a k =>
    have ha := hr a (by simp [reads])
    simp only [req] at hq
    generalize hv : V a = va at ha hq
    cases va <;> simp only [isBits, Bool.false_eq_true] at hq
    replace hL := hL rfl
    refine ⟨fun _ => ?_, fun h => absurd trivial h⟩
    simp only [op] at hL ⊢
    simp [post, vals, hv, hS.exec rfl, execLocalRule_of_none hL,
      execLocal_int (i := ⟨.and, .int .b 32, false, [some d], [.reg a, .imm k]⟩) rfl, execInt,
      DType.width, readBits, readReg, ha, bitsOf, bind, Except.bind, pure, Except.pure]
  | setpImm cmp ty p a k =>
    have ha := hr a (by simp [reads])
    simp only [req, Bool.and_eq_true, beq_iff_eq] at hq
    obtain ⟨hq, hrule⟩ := hq
    generalize hv : V a = va at ha hq
    cases va <;> simp only [isBits, Bool.false_eq_true] at hq
    replace hL := hL rfl
    refine ⟨fun _ => ?_, fun h => absurd trivial h⟩
    simp only [op] at hL ⊢
    simp [post, vals, hv, hS.exec rfl, execLocalRule_of_none hL, execLocal_int hrule, execInt,
      DType.width, DType.kind?, readBits, readReg, ha, bitsOf, bind, Except.bind, pure,
      Except.pure]
  | unpack lo hi a =>
    have ha := hr a (by simp [reads])
    have he := exec_unpack (lo := lo) (hi := hi) hS ha (hL rfl)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨h8, h4⟩ := h
      simp only [op]
      rw [he]
      simp [h8, h4, post, vals]
    · simp only [cond] at h
      simp only [op]
      rw [he]; simp only [h, ↓reduceIte]
      exact ⟨_, rfl⟩
  | selp d a b p =>
    simp only [req, Bool.and_eq_true] at hq
    obtain ⟨hp, hk⟩ := hq
    have hpr := hr p (by simp [reads])
    generalize hv : V p = vp at hpr hp hk
    cases vp <;> simp only [isPred, Bool.false_eq_true] at hp
    rename_i pick
    simp only [predOf] at hk
    have he := exec_selp (V := V) (d := d) hS hpr hk (fun r hr' => hr r (by
      cases pick <;> simp only [Bool.false_eq_true, ↓reduceIte] at hr' <;>
        simp [reads, opndRegs, hr'])) (hL rfl)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [cond, hv, predOf] at h
      simp only [op]
      rw [he]
      simp [h, post, vals, hv, predOf]
    · simp only [cond, hv, predOf] at h
      simp only [op]
      rw [he]
      simp only [h, ↓reduceIte]
      exact ⟨_, rfl⟩
  | fmax d a b c =>
    have ha := hr a (by simp [reads])
    have hb := hr b (by simp [reads])
    have he : execLocalA A L g t (fmax d a b c).op =
        (maxE (maxSrcs V a b c)).map fun v => PTX.next (setReg t d v) := by
      cases c with
      | none => exact exec_maxE2 hI hD ha hb
      | some c => exact exec_maxE3 hI hD ha hb (hr c (by simp [reads]))
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨v, hv⟩ := h
      rw [he, hv]
      simp [post, vals, hv, okVal, Except.map]
    · rw [he]
      cases hv : maxE (maxSrcs V a b c) with
      | ok v => exact absurd ⟨v, hv⟩ h
      | error f => exact ⟨f, rfl⟩

/-- **One item**, at the state level: under its condition one local step writes its values and
keeps every register it does not write; otherwise the thread is dead. -/
theorem step (it : RItem) {V : Nat → Value} {dom : List Nat} {t : TState}
    (hc : it.codeB K t.pc = true) (hf : t.fault = none)
    (hd : ∀ r ∈ dom, t.regs r = some (V r)) (hrd : ∀ r ∈ it.reads, r ∈ dom)
    (hq : it.req V = true) (hv : it.op.varyingSregs = [])
    (hS : SegFreePc A t.pc) (hI : IdealAt A (.max .f32) L g t)
    (hD : V5.Step.DeclineAt A (.max .f32) L g t)
    (hL : it.isMax = false → ∀ a ∈ A, a.localRule L g t it.op = none) :
    (it.cond V → run K A L g 1 t = some (it.post V t) ∧ (it.post V t).pc = t.pc + 1 ∧
      (it.post V t).sub = t.sub ∧ (it.post V t).acc = t.acc ∧
      (it.post V t).fault = t.fault ∧
      (∀ r, r ∉ it.writes → (it.post V t).regs r = t.regs r) ∧
      ∀ r ∈ it.writes ++ dom, (it.post V t).regs r = some (it.upd V r)) ∧
    (¬ it.cond V → Machine.Dead (K := K) (A := A) (L := L) (g := g) t) := by
  have hcode := code_of hc
  have hex := it.exec hS hI hD (fun r hr => hd r (hrd r hr)) hq hL
  obtain ⟨h1, h2, h3, h4⟩ := foldl_setReg_skel t (it.vals V)
  have hregs : (it.post V t).regs = (it.vals V).foldl (fun (R : Nat → Option Value)
      (p : Nat × Value) => Function.update R p.1 (some p.2)) t.regs := by
    simp only [post, PTX.next]
    exact foldl_setReg_regs t (it.vals V)
  refine ⟨fun hc' => ⟨?_, ?_, ?_, ?_, ?_, fun r hr => ?_, fun r hr => ?_⟩, fun hc' => ?_⟩
  · simp only [run, tauStep_of_ok hcode (it.op_isLocal hv) hf (hex.1 hc')]
    rfl
  · simp [post, PTX.next, h1]
  · simp [post, PTX.next, h2]
  · simp [post, PTX.next, h3]
  · simp [post, PTX.next, h4]
  · rw [hregs, foldl_update_other _ (by rw [vals_keys]; exact hr)]
  · rw [hregs]
    rcases List.mem_append.mp hr with hw | hw
    · exact foldl_update_mem _ (by rw [vals_keys]; exact hw)
    · exact foldl_update_some _ (hd r hw)
  · obtain ⟨f, he⟩ := hex.2 hc'
    exact dead_of_error hcode (it.op_isLocal hv) hf he

end RItem

/-- **A read run**: under `rCond` local steps write each register the run writes with its
value after the run and keep every other register; otherwise the thread is dead. -/
theorem rRun : ∀ (items : List RItem) (V : Nat → Value) (dom : List Nat) (t : TState),
    rCodeB K t.pc items = true → t.fault = none → (∀ r ∈ dom, t.regs r = some (V r)) →
    rReadsB dom items = true → rReq V items = true → rVaryingB items = true →
    NoItemRule A items → (∀ k < items.length, SegFreePc A (t.pc + k)) →
    (∀ k < items.length, ∀ s : TState, s.pc = t.pc + k → IdealAt A (.max .f32) L g s) →
    (∀ k < items.length, ∀ s : TState, s.pc = t.pc + k →
      V5.Step.DeclineAt A (.max .f32) L g s) →
    (rCond V items → ∃ t', run K A L g items.length t = some t' ∧
      t'.pc = t.pc + items.length ∧ t'.sub = t.sub ∧ t'.acc = t.acc ∧ t'.fault = t.fault ∧
      (∀ r, r ∉ rWrites items → t'.regs r = t.regs r) ∧
      ∀ r ∈ rWrites items ++ dom, t'.regs r = some (rFinal V items r)) ∧
    (¬ rCond V items → Machine.Dead (K := K) (A := A) (L := L) (g := g) t)
  | [], V, dom, t, _, _, hd, _, _, _, _, _, _, _ =>
    ⟨fun _ => ⟨t, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl,
      fun r hr => hd r (by simpa [rWrites] using hr)⟩, fun h => absurd trivial h⟩
  | it :: its, V, dom, t, hc, hf, hd, hrd, hq, hvb, hN, hS, hI, hDc => by
    simp only [rCodeB, Bool.and_eq_true] at hc
    simp only [rVaryingB, Bool.and_eq_true, beq_iff_eq] at hvb
    simp only [rReadsB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hrd
    simp only [rReq, Bool.and_eq_true] at hq
    have hst := it.step hc.1 hf hd hrd.1 hq.1 hvb.1 (by simpa using hS 0 (by simp))
      (hI 0 (by simp) t (by simp)) (hDc 0 (by simp) t (by simp))
      (fun hm => hN it (by simp) hm L g t)
    by_cases hok : it.cond V
    · obtain ⟨hr1, hpc1, hsub1, hacc1, hf1, hfr1, hw1⟩ := hst.1 hok
      have ih := rRun its (it.upd V) (it.writes ++ dom) (it.post V t) (by rw [hpc1]; exact hc.2)
        (hf1.trans hf) hw1 hrd.2 hq.2 hvb.2 (fun it' h' => hN it' (by simp [h']))
        (fun k hk => by rw [hpc1, Nat.add_assoc, Nat.add_comm 1 k]; exact hS _ (by simp; omega))
        (fun k hk s hs => hI (k + 1) (by simp; omega) s (by rw [hs, hpc1]; omega))
        (fun k hk s hs => hDc (k + 1) (by simp; omega) s (by rw [hs, hpc1]; omega))
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨t', hr', hpc', hsub', hacc', hf', hfr', hw'⟩ := ih.1 h.2
        refine ⟨t', ?_, by rw [hpc', hpc1, List.length_cons]; omega, hsub'.trans hsub1,
          hacc'.trans hacc1, hf'.trans hf1, fun r hr => ?_, fun r hr => ?_⟩
        · rw [List.length_cons, Nat.add_comm]
          exact run_comp hr1 hr'
        · simp only [rWrites, List.flatMap_cons, List.mem_append, not_or] at hr
          rw [hfr' r hr.2, hfr1 r hr.1]
        · refine hw' r ?_
          simp only [rWrites, List.flatMap_cons, List.mem_append] at hr ⊢
          tauto
      · exact dead_of_run hr1 (ih.2 fun h' => h ⟨hok, h'⟩)
    · exact ⟨fun h => absurd h.1 hok, fun _ => hst.2 hok⟩

/-! ### Outcome runs -/

namespace OItem

theorem instrB_eq {i : Option Instr} {op : Op} (h : instrB i op = true) :
    i = some ⟨none, op⟩ := by
  unfold instrB at h
  split at h <;> simp_all

theorem code_of {pc : Nat} {it : OItem} (h : it.codeB K pc = true) :
    K.code[pc]? = some ⟨none, it.op⟩ :=
  instrB_eq h

theorem vals_keys (V : Nat → Value) (it : OItem) : (it.vals V).map Prod.fst = it.writes := by
  cases it <;> rfl

end OItem

theorem fcmpBase_cases {c : FCmp} {cmp : Cmp} (h : fcmpBase c = some cmp) :
    c = .ord cmp ∨ c = .unord cmp := by
  cases c <;> simp_all [fcmpBase]

/-- A step of an outcome `E` writing one register. -/
theorem post_one (V : Nat → Value) (it : OItem) {d : Nat} {E : Exec Value} {dflt : Value}
    {t : TState} (hv : it.vals V = [(d, okVal dflt E)]) :
    (∃ v, E = .ok v) → E.map (fun v => PTX.next (setReg t d v)) = .ok (it.post V t) := by
  rintro ⟨v, hE⟩
  simp [OItem.post, hv, hE, okVal, Except.map]

/-- **One outcome item**: under its condition the instruction steps to `post`; otherwise it
fails. -/
theorem OItem.exec (it : OItem) {V : Nat → Value} {t : TState}
    (hS : SegFreePc A t.pc) (hR : it.Rule A L g t)
    (hr : ∀ r ∈ it.reads, t.regs r = some (V r)) (hq : it.req V = true) :
    (it.cond V → execLocalA A L g t it.op = .ok (it.post V t)) ∧
      (¬ it.cond V → ∃ f, execLocalA A L g t it.op = .error f) := by
  cases it with
  | movImm d b =>
    refine ⟨fun _ => ?_, fun h => absurd trivial h⟩
    simp only [OItem.Rule, OItem.op] at hR ⊢
    rw [exec_movImm hS hR]
    rfl
  | mov d a =>
    have he := exec_mov (d := d) hS (hr a (by simp [OItem.reads])) hR
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [OItem.cond] at h
      simp only [OItem.op]
      rw [he]; simp only [h, ↓reduceIte]
      rfl
    · simp only [OItem.cond] at h
      simp only [OItem.op]
      rw [he]; simp only [h, ↓reduceIte]
      exact ⟨_, rfl⟩
  | pack d a b =>
    have he := exec_pack (d := d) hS (hr a (by simp [OItem.reads]))
      (hr b (by simp [OItem.reads])) hR
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [OItem.cond] at h
      simp only [OItem.op]
      rw [he]; simp only [h]
      rfl
    · simp only [OItem.cond] at h
      simp only [OItem.op]
      rw [he]; simp only [h, ↓reduceIte]
      exact ⟨_, rfl⟩
  | unpack lo hi a =>
    have he := exec_unpack (lo := lo) (hi := hi) hS (hr a (by simp [OItem.reads])) hR
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [OItem.cond] at h
      simp only [OItem.op]
      rw [he]; simp only [h]
      rfl
    · simp only [OItem.cond] at h
      simp only [OItem.op]
      rw [he]; simp only [h, ↓reduceIte]
      exact ⟨_, rfl⟩
  | fma2 d a b c =>
    have he := exec_fma2E (d := d) hR.1 hR.2 (hr a (by simp [OItem.reads]))
      (hr b (by simp [OItem.reads])) (hr c (by simp [OItem.reads]))
    exact ⟨fun h => he.trans (post_one V _ rfl h), fun h => he ▸ err_map h⟩
  | add2 d a b =>
    have he := exec_add2E (d := d) hR.1 hR.2 (hr a (by simp [OItem.reads]))
      (hr b (by simp [OItem.reads]))
    exact ⟨fun h => he.trans (post_one V _ rfl h), fun h => he ▸ err_map h⟩
  | ex2 fz d a =>
    have he := exec_ex2E (fz := fz) (d := d) hR.1 hR.2
      (OpndIs.reg (hr a (by simp [OItem.reads])))
    exact ⟨fun h => he.trans (post_one V _ rfl h), fun h => he ▸ err_map h⟩
  | cvt d a b =>
    have he := exec_cvtE (d := d) hR.1 hR.2 (hr a (by simp [OItem.reads]))
      (hr b (by simp [OItem.reads]))
    exact ⟨fun h => he.trans (post_one V _ rfl h), fun h => he ▸ err_map h⟩
  | mul fz d a b =>
    have he := exec_mulE (fz := fz) (d := d) hR.1 hR.2
      (OpndIs.reg (hr a (by simp [OItem.reads]))) (OpndIs.reg (hr b (by simp [OItem.reads])))
    exact ⟨fun h => he.trans (post_one V _ rfl h), fun h => he ▸ err_map h⟩
  | sub fz d a b =>
    have he := exec_subE (fz := fz) (d := d) hR.1 hR.2
      (OpndIs.reg (hr a (by simp [OItem.reads]))) (OpndIs.reg (hr b (by simp [OItem.reads])))
    exact ⟨fun h => he.trans (post_one V _ rfl h), fun h => he ▸ err_map h⟩
  | add fz d a b =>
    have he := exec_addE (fz := fz) (d := d) hR.1 hR.2
      (OpndIs.reg (hr a (by simp [OItem.reads]))) (OpndIs.reg (hr b (by simp [OItem.reads])))
    exact ⟨fun h => he.trans (post_one V _ rfl h), fun h => he ▸ err_map h⟩
  | selp d a b p =>
    simp only [OItem.req, Bool.and_eq_true] at hq
    obtain ⟨hp, hka, hkb⟩ := hq
    have hpr := hr p (by simp [OItem.reads])
    generalize hv : V p = vp at hpr hp
    cases vp <;> simp only [isPred, Bool.false_eq_true] at hp
    rename_i pick
    have hk : isRegOrF32 (if pick then a else b) = true := by cases pick <;> assumption
    have he := exec_selp (V := V) (d := d) hS hpr hk (fun r hr' => hr r (by
      cases pick <;> simp only [Bool.false_eq_true, ↓reduceIte] at hr' <;>
        simp [OItem.reads, opndRegs, hr'])) hR
    have hsel' : opndVal V (if pick then a else b) =
        if pick then opndVal V a else opndVal V b := by cases pick <;> rfl
    rw [hsel'] at he
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [OItem.cond, hv, predOf] at h
      simp only [OItem.op]
      rw [he]
      simp [h, OItem.post, OItem.vals, hv, predOf]
    · simp only [OItem.cond, hv, predOf] at h
      simp only [OItem.op]
      rw [he]
      simp only [h, ↓reduceIte]
      exact ⟨_, rfl⟩
  | setp c fz p a k =>
    simp only [OItem.req, Option.isSome_iff_exists] at hq
    obtain ⟨cmp, hcmp⟩ := hq
    have hc := fcmpBase_cases hcmp
    have ha := OpndIs.reg (L := L) (g := g) (hr a (by simp [OItem.reads]))
    have hk : OpndIs L g t (.f32imm k) (.bits 32 (BitVec.ofNat 64 k)) := OpndIs.imm
    have he : execLocalA A L g t (OItem.setp c fz p a k).op =
        (setpE c fz (V a) (.bits 32 (BitVec.ofNat 64 k))).map
          fun r => PTX.next (setReg t p (.pred r)) := by
      simp only [OItem.Rule, setpForm] at hR
      simp only [OItem.op]
      by_cases hinf : isInfConst (.f32imm k) = true
      · simp only [hinf, ↓reduceIte] at hR
        exact exec_setpInfE hR.1 hR.2 hc (by simp [hinf]) ha hk
      · simp only [hinf, Bool.false_eq_true, ↓reduceIte] at hR
        exact exec_setpE hR.1 hR.2 hc rfl (by simpa using hinf) ha hk
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨r, hE⟩ := h
      rw [he, hE]
      simp [OItem.post, OItem.vals, hE, okPred, Except.map]
    · rw [he]
      rcases hE : setpE c fz (V a) (.bits 32 (BitVec.ofNat 64 k)) with f | r
      · exact ⟨f, rfl⟩
      · exact absurd ⟨r, hE⟩ h

namespace XItem

theorem vals_keys (V : Nat → Value) (it : XItem) : (it.vals V).map Prod.fst = it.writes := by
  cases it with
  | base it => exact OItem.vals_keys V it
  | fn => rfl

/-- **One item**: under its condition the instruction steps to `post`; otherwise it fails. -/
theorem exec (it : XItem) {V : Nat → Value} {t : TState}
    (hS : SegFreePc A t.pc) (hR : it.Rule A L g t)
    (hr : ∀ r ∈ it.reads, t.regs r = some (V r)) (hq : it.req V = true) :
    (it.cond V → execLocalA A L g t it.op = .ok (it.post V t)) ∧
      (¬ it.cond V → ∃ f, execLocalA A L g t it.op = .error f) := by
  cases it with
  | base it => exact it.exec hS hR hr hq
  | fn op d srcs f =>
    have he := hR V hr
    refine ⟨fun ⟨v, hE⟩ => he.trans ?_, fun h => he ▸ err_map h⟩
    simp [XItem.post, XItem.vals, hE, okVal, Except.map]

/-- **`max.f32` of two sources as a run item** (`fn` with `maxE`). -/
theorem max2_rule {t : TState} {d a b : Nat} (hI : IdealAt A (.max .f32) L g t)
    (hD : V5.Step.DeclineAt A (.max .f32) L g t) :
    (fn (maxOp d [a, b]) d [a, b] maxE).Rule A L g t :=
  fun _ hW => exec_maxE2 hI hD (hW a (by simp)) (hW b (by simp))

/-- **`max.f32` of three sources as a run item** (`fn` with `maxE`). -/
theorem max3_rule {t : TState} {d a b c : Nat} (hI : IdealAt A (.max .f32) L g t)
    (hD : V5.Step.DeclineAt A (.max .f32) L g t) :
    (fn (maxOp d [a, b, c]) d [a, b, c] maxE).Rule A L g t :=
  fun _ hW => exec_maxE3 hI hD (hW a (by simp)) (hW b (by simp)) (hW c (by simp))

/-- **One item**, at the state level: under its condition one local step writes its values and
keeps every register it does not write; otherwise the thread is dead. -/
theorem step (it : XItem) {V : Nat → Value} {dom : List Nat} {t : TState}
    (hc : it.codeB K t.pc = true) (hf : t.fault = none)
    (hd : ∀ r ∈ dom, t.regs r = some (V r)) (hrd : ∀ r ∈ it.reads, r ∈ dom)
    (hq : it.req V = true) (hl : it.localB = true) (hS : SegFreePc A t.pc)
    (hR : it.Rule A L g t) :
    (it.cond V → run K A L g 1 t = some (it.post V t) ∧ (it.post V t).pc = t.pc + 1 ∧
      (it.post V t).sub = t.sub ∧ (it.post V t).acc = t.acc ∧
      (it.post V t).fault = t.fault ∧
      (∀ r, r ∉ it.writes → (it.post V t).regs r = t.regs r) ∧
      ∀ r ∈ it.writes ++ dom, (it.post V t).regs r = some (it.upd V r)) ∧
    (¬ it.cond V → Machine.Dead (K := K) (A := A) (L := L) (g := g) t) := by
  have hcode := OItem.instrB_eq hc
  have hex := it.exec hS hR (fun r hr => hd r (hrd r hr)) hq
  obtain ⟨h1, h2, h3, h4⟩ := foldl_setReg_skel t (it.vals V)
  have hregs : (it.post V t).regs = (it.vals V).foldl (fun (R : Nat → Option Value)
      (p : Nat × Value) => Function.update R p.1 (some p.2)) t.regs := by
    simp only [XItem.post, PTX.next]
    exact foldl_setReg_regs t (it.vals V)
  refine ⟨fun hc' => ⟨?_, ?_, ?_, ?_, ?_, fun r hr => ?_, fun r hr => ?_⟩, fun hc' => ?_⟩
  · simp only [run, tauStep_of_ok hcode hl hf (hex.1 hc')]
    rfl
  · simp [XItem.post, PTX.next, h1]
  · simp [XItem.post, PTX.next, h2]
  · simp [XItem.post, PTX.next, h3]
  · simp [XItem.post, PTX.next, h4]
  · rw [hregs, foldl_update_other _ (by rw [vals_keys]; exact hr)]
  · rw [hregs]
    rcases List.mem_append.mp hr with hw | hw
    · exact foldl_update_mem _ (by rw [vals_keys]; exact hw)
    · exact foldl_update_some _ (hd r hw)
  · obtain ⟨f, he⟩ := hex.2 hc'
    exact dead_of_error hcode hl hf he

end XItem

/-- **A run of `XItem`s**: under `xCond` local steps write each register the run writes with its
value after the run and keep every other register; otherwise the thread is dead. -/
theorem xRun : ∀ (items : List XItem) (V : Nat → Value) (dom : List Nat) (t : TState),
    xCodeB K t.pc items = true → t.fault = none → (∀ r ∈ dom, t.regs r = some (V r)) →
    xReadsB dom items = true → xReq V items = true → xLocalB items = true →
    XRules A L g t.pc items →
    (xCond V items → ∃ t', run K A L g items.length t = some t' ∧
      t'.pc = t.pc + items.length ∧ t'.sub = t.sub ∧ t'.acc = t.acc ∧ t'.fault = t.fault ∧
      (∀ r, r ∉ xWrites items → t'.regs r = t.regs r) ∧
      ∀ r ∈ xWrites items ++ dom, t'.regs r = some (xFinal V items r)) ∧
    (¬ xCond V items → Machine.Dead (K := K) (A := A) (L := L) (g := g) t)
  | [], V, dom, t, _, _, hd, _, _, _, _ =>
    ⟨fun _ => ⟨t, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl,
      fun r hr => hd r (by simpa [xWrites] using hr)⟩, fun h => absurd trivial h⟩
  | it :: its, V, dom, t, hc, hf, hd, hrd, hq, hl, hR => by
    simp only [xCodeB, Bool.and_eq_true] at hc
    simp only [xLocalB, Bool.and_eq_true] at hl
    simp only [xReadsB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hrd
    simp only [xReq, Bool.and_eq_true] at hq
    simp only [XRules] at hR
    have hst := it.step hc.1 hf hd hrd.1 hq.1 hl.1 hR.1.1 (hR.1.2 t rfl)
    by_cases hok : it.cond V
    · obtain ⟨hr1, hpc1, hsub1, hacc1, hf1, hfr1, hw1⟩ := hst.1 hok
      have ih := xRun its (it.upd V) (it.writes ++ dom) (it.post V t) (by rw [hpc1]; exact hc.2)
        (hf1.trans hf) hw1 hrd.2 hq.2 hl.2 (by rw [hpc1]; exact hR.2)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨t', hr', hpc', hsub', hacc', hf', hfr', hw'⟩ := ih.1 h.2
        refine ⟨t', ?_, by rw [hpc', hpc1, List.length_cons]; omega, hsub'.trans hsub1,
          hacc'.trans hacc1, hf'.trans hf1, fun r hr => ?_, fun r hr => ?_⟩
        · rw [List.length_cons, Nat.add_comm]
          exact run_comp hr1 hr'
        · simp only [xWrites, List.flatMap_cons, List.mem_append, not_or] at hr
          rw [hfr' r hr.2, hfr1 r hr.1]
        · refine hw' r ?_
          simp only [xWrites, List.flatMap_cons, List.mem_append] at hr ⊢
          tauto
      · exact dead_of_run hr1 (ih.2 fun h' => h ⟨hok, h'⟩)
    · exact ⟨fun h => absurd h.1 hok, fun _ => hst.2 hok⟩

theorem xCodeB_base (K : Kernel) : ∀ (pc : Nat) (items : List OItem),
    xCodeB K pc (items.map .base) = oCodeB K pc items
  | _, [] => rfl
  | pc, it :: its => congrArg (it.codeB K pc && ·) (xCodeB_base K (pc + 1) its)

theorem xReadsB_base : ∀ (dom : List Nat) (items : List OItem),
    xReadsB dom (items.map .base) = oReadsB dom items
  | _, [] => rfl
  | dom, it :: its => congrArg (it.reads.all (· ∈ dom) && ·) (xReadsB_base _ its)

theorem xReq_base : ∀ (V : Nat → Value) (items : List OItem),
    xReq V (items.map .base) = oReq V items
  | _, [] => rfl
  | V, it :: its => congrArg (it.req V && ·) (xReq_base (it.upd V) its)

theorem xLocalB_base : ∀ items : List OItem, xLocalB (items.map .base) = oLocalB items
  | [] => rfl
  | it :: its => congrArg (it.localB && ·) (xLocalB_base its)

theorem xCond_base : ∀ (V : Nat → Value) (items : List OItem),
    xCond V (items.map .base) = oCond V items
  | _, [] => rfl
  | V, it :: its => congrArg (it.cond V ∧ ·) (xCond_base (it.upd V) its)

theorem xFinal_base : ∀ (V : Nat → Value) (items : List OItem),
    xFinal V (items.map .base) = oFinal V items
  | _, [] => rfl
  | V, it :: its => xFinal_base (it.upd V) its

theorem xWrites_base : ∀ items : List OItem, xWrites (items.map .base) = oWrites items
  | [] => rfl
  | it :: its => congrArg (it.writes ++ ·) (xWrites_base its)

theorem xRules_base : ∀ (pc : Nat) (items : List OItem),
    XRules A L g pc (items.map .base) = ORules A L g pc items
  | _, [] => rfl
  | pc, _ :: its => congrArg (_ ∧ ·) (xRules_base (pc + 1) its)

/-- **A run of `OItem`s**: under `oCond` local steps write each register the run writes with its
value after the run and keep every other register; otherwise the thread is dead. -/
theorem oRun (items : List OItem) (V : Nat → Value) (dom : List Nat) (t : TState)
    (hc : oCodeB K t.pc items = true) (hf : t.fault = none)
    (hd : ∀ r ∈ dom, t.regs r = some (V r)) (hrd : oReadsB dom items = true)
    (hq : oReq V items = true) (hl : oLocalB items = true) (hR : ORules A L g t.pc items) :
    (oCond V items → ∃ t', run K A L g items.length t = some t' ∧
      t'.pc = t.pc + items.length ∧ t'.sub = t.sub ∧ t'.acc = t.acc ∧ t'.fault = t.fault ∧
      (∀ r, r ∉ oWrites items → t'.regs r = t.regs r) ∧
      ∀ r ∈ oWrites items ++ dom, t'.regs r = some (oFinal V items r)) ∧
    (¬ oCond V items → Machine.Dead (K := K) (A := A) (L := L) (g := g) t) := by
  have h := xRun (K := K) (A := A) (L := L) (g := g) (items.map .base) V dom t
    (by rw [xCodeB_base]; exact hc) hf hd (by rw [xReadsB_base]; exact hrd)
    (by rw [xReq_base]; exact hq) (by rw [xLocalB_base]; exact hl) (by rw [xRules_base]; exact hR)
  rw [xCond_base, xWrites_base, xFinal_base, List.length_map] at h
  exact h

/-! ### Runs of unpacks -/

/-- A register an item does not write keeps its value. -/
theorem OItem.upd_other {V : Nat → Value} {it : OItem} {r : Nat} (h : r ∉ it.writes) :
    it.upd V r = V r := by
  unfold OItem.upd
  rw [← OItem.vals_keys V it] at h
  generalize it.vals V = l at h
  induction l generalizing V with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.foldl_cons]
    rw [ih h.2, Function.update_of_ne h.1]

/-- A value that `mov.b64 {lo, hi}, a` accepts. -/
@[expose] def UnpackOk (v : Value) : Prop :=
  v.bytes = 8 ∧ (splitValue 64 v).1.bytes = 4 ∧ (splitValue 64 v).2.bytes = 4

/-- **A run of unpacks** whose sources no item writes and hold values the unpack accepts meets
its condition. -/
theorem oCond_unpacks {V : Nat → Value} :
    ∀ items : List OItem, (∀ it ∈ items, ∃ lo hi a, it = .unpack lo hi a ∧ a ∉ oWrites items ∧
      UnpackOk (V a)) → oCond V items
  | [], _ => trivial
  | it :: its, h => by
    obtain ⟨lo, hi, a, rfl, ha, hok⟩ := h it (by simp)
    refine ⟨hok, oCond_unpacks its fun it' hit' => ?_⟩
    obtain ⟨lo', hi', a', rfl, ha', hok'⟩ := h it' (by simp [hit'])
    refine ⟨lo', hi', a', rfl, fun hm => ha' ?_, ?_⟩
    · simp only [oWrites, List.flatMap_cons, List.mem_append] at hm ⊢
      exact .inr hm
    · rw [OItem.upd_other]
      · exact hok'
      · intro hm
        exact ha' (by simp only [oWrites, List.flatMap_cons, List.mem_append]; exact .inl hm)

/-- A pack of two four-byte values, the first no slice, is accepted by the unpack. -/
theorem unpackOk_join {x y : Value} (hx : x.bytes = 4) (hy : y.bytes = 4)
    (hns : ∀ w o n, x ≠ .slice w o n) : UnpackOk (joinValue x y) := by
  unfold UnpackOk joinValue
  split
  · exact absurd rfl (hns _ _ _)
  · rename_i w x' w' y'
    simp only [Value.bytes] at hx hy
    split_ifs with hw
    · obtain ⟨rfl, hw⟩ := hw
      exact ⟨by simp only [Value.bytes]; omega, rfl, rfl⟩
    · simp only [splitValue, Value.bytes]
      omega
  · simp [splitValue, Value.bytes, hx, hy]

/-! ## 3. Two-lane segment instances -/

section Segment
variable {σ : Type} [DecidableEq σ]

/-- The registers after a step of the instance `m` from `t` with outputs `outs`: the written
registers cleared, the constants of a defining shape set, then the outputs. -/
@[expose] def segRegs (m : SegMatch σ) (t : TState) (outs : List (Nat × Value)) :
    Nat → Option Value :=
  let cleared := m.shape.writes.foldl (fun rs s => Function.update rs (segReg m s) none) t.regs
  let consts := if m.shape.defines then
      m.shape.consts.foldl (fun rs p => Function.update rs (segReg m p.1) (some p.2)) cleared
    else cleared
  outs.foldl (fun rs p => Function.update rs p.1 (some p.2)) consts

/-- A value that reads as a number reads as its `rd32`. -/
theorem valFloat_rd32 {v : Value} {x : ℝ} (h : valFloat .f32 v = .ok x) : rd32 v = x := by
  rw [rd32, h]
  rfl

/-- **The step of a two-lane template** on inputs that hold `f32` numbers. -/
theorem execSegment_two {fn : ℝ → ℝ} {m : SegMatch σ} {i₀ o₀ i₁ o₁ : σ} {v₀ v₁ : Value}
    {x₀ x₁ : ℝ} {t : TState} (hio : m.shape.io = [(i₀, o₀), (i₁, o₁)])
    (hc : m.shape.defines ∨ ∀ p ∈ m.shape.consts, t.regs (segReg m p.1) = some p.2)
    (h₀ : t.regs (segReg m i₀) = some v₀) (hx₀ : valFloat .f32 v₀ = .ok x₀)
    (h₁ : t.regs (segReg m i₁) = some v₁) (hx₁ : valFloat .f32 v₁ = .ok x₁) :
    execSegment fn m t = .ok { t with
      regs := segRegs m t [(segReg m o₀, .float .f32 (fn x₀)), (segReg m o₁, .float .f32 (fn x₁))],
      pc := m.stop, sub := 0, acc := [] } := by
  unfold execSegment
  simp only [hio, List.mapM_cons, List.mapM_nil, readReg, h₀, h₁, hx₀, hx₁, bind, Except.bind,
    pure, Except.pure]
  simp only [hc, ↓reduceIte]
  rfl

/-- **A two-lane instance faults** when an input holds no number. -/
theorem execSegment_two_error {fn : ℝ → ℝ} {m : SegMatch σ} {i₀ o₀ i₁ o₁ : σ} {v₀ v₁ : Value}
    {t : TState} (hio : m.shape.io = [(i₀, o₀), (i₁, o₁)])
    (hc : m.shape.defines ∨ ∀ p ∈ m.shape.consts, t.regs (segReg m p.1) = some p.2)
    (h₀ : t.regs (segReg m i₀) = some v₀) (h₁ : t.regs (segReg m i₁) = some v₁)
    (hno : ¬ ((∃ x, valFloat .f32 v₀ = .ok x) ∧ ∃ y, valFloat .f32 v₁ = .ok y)) :
    ∃ f, execSegment fn m t = .error f := by
  unfold execSegment
  simp only [hio, List.mapM_cons, List.mapM_nil, readReg, h₀, h₁, bind, Except.bind, pure,
    Except.pure]
  simp only [hc, ↓reduceIte]
  cases hx : valFloat .f32 v₀ with
  | error f => exact ⟨f, rfl⟩
  | ok x =>
    cases hy : valFloat .f32 v₁ with
    | error f => exact ⟨f, rfl⟩
    | ok y => exact absurd ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ hno

/-- At a site of a `segmentExact` where the template matches, between instructions, the
assumption selects the template's step. -/
theorem segmentExact_select {name why : String} {T : SegTemplate σ} {sites : List Nat}
    {m : SegMatch σ} {t : TState} (hs : sites.contains t.pc = true) (hsub : t.sub = 0)
    (hacc : t.acc = []) (hm : T.matchAt K t.pc = some m) :
    (segmentExact K name T sites why).segmentRule L g t = some (execSegment T.fn m t) := by
  have hs' : t.pc ∈ sites := by simpa using hs
  simp [segmentExact, hs', hsub, hacc, hm]

theorem foldlG_other {β : Type} {f : β → Nat} {v : β → Option Value}
    {rs : Nat → Option Value} {r : Nat} :
    ∀ l : List β, (∀ x ∈ l, f x ≠ r) →
      (l.foldl (fun rs x => Function.update rs (f x) (v x)) rs) r = rs r
  | [], _ => rfl
  | x :: l, h => by
    rw [List.foldl_cons, foldlG_other l (fun y hy => h y (List.mem_cons_of_mem _ hy)),
      Function.update_of_ne (h x (by simp)).symm]

theorem foldlG_get {β : Type} {f : β → Nat} {v : β → Value} :
    ∀ (l : List β) (rs : Nat → Option Value) {x : β}, (l.map f).Nodup → x ∈ l →
      (l.foldl (fun rs y => Function.update rs (f y) (some (v y))) rs) (f x) = some (v x)
  | [], _, _, _, hx => by cases hx
  | y :: l, rs, x, hnd, hx => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [foldlG_other l (fun z hz he => hnd.1 z hz he), Function.update_self]
    · exact foldlG_get l _ hnd.2 hx

theorem lookup_map_get {β : Type} {f : β → Nat} {v : β → Value} :
    ∀ (l : List β) {x : β}, (l.map f).Nodup → x ∈ l →
      (l.map fun y => (f y, v y)).lookup (f x) = some (v x)
  | [], _, _, hx => by cases hx
  | y :: l, x, hnd, hx => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    simp only [List.map_cons, List.lookup]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · have hne : f x ≠ f y := fun he => hnd.1 x hx he
      rw [beq_false_of_ne hne]
      exact lookup_map_get l hnd.2 hx

/-- A register no slot writes, no output names and (for a defining shape) no constant names
keeps its value. -/
theorem segRegs_keep {m : SegMatch σ} {t : TState} {outs : List (Nat × Value)} {r : Nat}
    (hw : ∀ s ∈ m.shape.writes, segReg m s ≠ r) (ho : ∀ p ∈ outs, p.1 ≠ r)
    (hk : m.shape.defines → ∀ p ∈ m.shape.consts, segReg m p.1 ≠ r) :
    segRegs m t outs r = t.regs r := by
  unfold segRegs
  rw [foldlG_other (f := Prod.fst) (v := fun p => some p.2) outs ho]
  split
  · rename_i hd
    refine (foldlG_other (β := σ × Value) (f := fun p => segReg m p.1)
      (v := fun p => some p.2) _ (hk hd)).trans ?_
    exact foldlG_other (f := segReg m) (v := fun _ => none) _ hw
  · exact foldlG_other (f := segReg m) (v := fun _ => none) _ hw

/-- The constants a defining shape sets. -/
theorem segRegs_const {m : SegMatch σ} {t : TState} {outs : List (Nat × Value)}
    {p : σ × Value} (hd : m.shape.defines = true) (hp : p ∈ m.shape.consts)
    (hnd : (m.shape.consts.map fun p => segReg m p.1).Nodup)
    (ho : ∀ q ∈ outs, q.1 ≠ segReg m p.1) : segRegs m t outs (segReg m p.1) = some p.2 := by
  unfold segRegs
  simp only [hd, ↓reduceIte]
  rw [foldlG_other (f := Prod.fst) (v := fun p => some p.2) outs ho]
  exact foldlG_get (f := fun p => segReg m p.1) (v := Prod.snd) _ _ hnd hp

theorem segVals_keys {m : SegMatch σ} {fn : ℝ → ℝ} {o₀ o₁ : σ} {x₀ x₁ : ℝ} :
    (segVals m fn o₀ o₁ x₀ x₁).map Prod.fst = segKeys m o₀ o₁ := by
  unfold segVals segKeys
  split <;> simp

/-- **The registers of a two-lane step**: each key holds its value of `segVals`. -/
theorem segRegs_keys {m : SegMatch σ} {fn : ℝ → ℝ} {o₀ o₁ : σ} {x₀ x₁ : ℝ} {t : TState}
    (hnd : (segKeys m o₀ o₁).Nodup) {r : Nat} (hr : r ∈ segKeys m o₀ o₁) :
    segRegs m t [(segReg m o₀, .float .f32 (fn x₀)), (segReg m o₁, .float .f32 (fn x₁))] r =
      (segVals m fn o₀ o₁ x₀ x₁).lookup r := by
  simp only [segKeys, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    not_or] at hnd
  have hne : segReg m o₀ ≠ segReg m o₁ := hnd.1.1
  simp only [segKeys, List.cons_append, List.nil_append, List.mem_cons] at hr
  rcases hr with rfl | rfl | hr
  · simp [segRegs, segVals, Function.update_of_ne hne]
  · simp [segRegs, segVals, List.lookup, beq_false_of_ne (Ne.symm hne)]
  · split at hr
    · rename_i hd
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      simp only [hd, ↓reduceIte] at hnd
      have h0 : segReg m p.1 ≠ segReg m o₀ := fun he =>
        hnd.1.2 (he ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
      have h1 : segReg m p.1 ≠ segReg m o₁ := fun he =>
        hnd.2.1 (he ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
      rw [segRegs_const hd hp hnd.2.2 (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact Ne.symm h0
        · exact Ne.symm h1)]
      simp only [segVals, hd, ↓reduceIte, List.cons_append, List.nil_append, List.lookup,
        beq_false_of_ne h0, beq_false_of_ne h1]
      exact (lookup_map_get (f := fun p => segReg m p.1) (v := Prod.snd) _ hnd.2.2 hp).symm
    · cases hr

theorem valueEx_of_lookup {base : Nat → Value} {ex : List (Nat × Value)} {r : Nat} {v : Value}
    (h : ex.lookup r = some v) : valueEx base ex r = v := by
  simp [valueEx, h]

theorem lookup_isSome_of_mem {ex : List (Nat × Value)} {r : Nat} (h : r ∈ ex.map Prod.fst) :
    ∃ v, ex.lookup r = some v := by
  induction ex with
  | nil => cases h
  | cons p ex ih =>
    obtain ⟨k, v⟩ := p
    by_cases hk : r = k
    · subst hk; exact ⟨v, by simp [List.lookup]⟩
    · simp only [List.map_cons, List.mem_cons, hk, false_or] at h
      obtain ⟨w, hw⟩ := ih h
      exact ⟨w, by simp [List.lookup, beq_false_of_ne hk, hw]⟩

/-- **A two-lane instance of a `segmentExact` template on any input values**: when both
inputs read as numbers, one step jumps to the instance's end, each key (the outputs, and the
constants of a defining shape) holds its `segVals` value of the inputs' `rd32`, and every
register the instance does not write is kept; otherwise the thread is dead. -/
theorem segTwo_run {name why : String} {T : SegTemplate σ} {sites : List Nat}
    {A₁ A₂ : List Assumption} {m : SegMatch σ} {pc : Nat} {op : Op} {i₀ o₀ i₁ o₁ : σ}
    {V : Nat → Value} {dom : List Nat} {t : TState}
    (hc : K.code[pc]? = some ⟨none, op⟩) (hl : op.isLocal = true)
    (hs : sites.contains pc = true) (hm : T.matchAt K pc = some m)
    (hio : m.shape.io = [(i₀, o₀), (i₁, o₁)])
    (hcst : m.shape.defines = true ∨ ((∀ p ∈ m.shape.consts, segReg m p.1 ∈ dom) ∧
      m.shape.consts.map (fun p => V (segReg m p.1)) = m.shape.consts.map Prod.snd))
    (hi₀ : segReg m i₀ ∈ dom) (hi₁ : segReg m i₁ ∈ dom) (hnd : (segKeys m o₀ o₁).Nodup)
    (hA₁ : SegFreePc A₁ pc) (hpc : t.pc = pc) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hf : t.fault = none) (hd : ∀ r ∈ dom, t.regs r = some (V r)) :
    (((∃ x, valFloat .f32 (V (segReg m i₀)) = .ok x) ∧
        ∃ y, valFloat .f32 (V (segReg m i₁)) = .ok y) →
      ∃ t', run K (A₁ ++ segmentExact K name T sites why :: A₂) L g 1 t = some t' ∧
        t'.pc = m.stop ∧ t'.sub = t.sub ∧ t'.acc = t.acc ∧ t'.fault = t.fault ∧
        (∀ r, r ∉ segKeys m o₀ o₁ ++ m.shape.writes.map (segReg m) → t'.regs r = t.regs r) ∧
        ∀ r ∈ segKeys m o₀ o₁, t'.regs r = some (valueEx V (segVals m T.fn o₀ o₁
          (rd32 (V (segReg m i₀))) (rd32 (V (segReg m i₁)))) r)) ∧
    (¬ ((∃ x, valFloat .f32 (V (segReg m i₀)) = .ok x) ∧
        ∃ y, valFloat .f32 (V (segReg m i₁)) = .ok y) →
      Machine.Dead (K := K) (A := A₁ ++ segmentExact K name T sites why :: A₂) (L := L)
        (g := g) t) := by
  subst hpc
  have hcst' : m.shape.defines ∨ ∀ p ∈ m.shape.consts, t.regs (segReg m p.1) = some p.2 := by
    rcases hcst with hd' | ⟨hin, heq⟩
    · exact .inl hd'
    · refine .inr fun p hp => ?_
      rw [hd _ (hin p hp)]
      have := congrArg (fun l => l[m.shape.consts.idxOf p]?) heq
      simp only [List.getElem?_map, List.getElem?_idxOf hp, Option.map_some] at this
      exact congrArg some (Option.some.inj this)
  have h₀ := hd _ hi₀
  have h₁ := hd _ hi₁
  have hsel := segmentExact_select (K := K) (name := name) (why := why) (L := L) (g := g)
    (T := T) hs hsub hacc hm
  refine ⟨fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ => ?_, fun hno => ?_⟩
  · rw [execSegment_two hio hcst' h₀ hx h₁ hy] at hsel
    have he := execLocalA_select (A₂ := A₂) (hA₁.at rfl) hsel (op := op)
    refine ⟨{ t with regs := segRegs m t [(segReg m o₀, .float .f32 (T.fn x)),
        (segReg m o₁, .float .f32 (T.fn y))], pc := m.stop, sub := 0, acc := [] },
      by simp only [run, tauStep_of_ok hc hl hf he]; rfl, rfl, hsub.symm,
      hacc.symm, rfl, fun r hr => ?_, fun r hr => ?_⟩
    · simp only [List.mem_append, not_or, List.mem_map, not_exists, not_and] at hr
      refine segRegs_keep (fun s hs he => hr.2 s hs he) (fun q hq => ?_)
        (fun hdf q hq he => hr.1 ?_)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact fun he => hr.1 (by simp only at he; simp [segKeys, ← he])
        · exact fun he => hr.1 (by simp only at he; simp [segKeys, ← he])
      · simp only [segKeys, hdf, ↓reduceIte, List.mem_append, List.mem_map]
        exact .inr ⟨q, hq, he⟩
    · show segRegs m t _ r = _
      rw [segRegs_keys hnd hr, valFloat_rd32 hx, valFloat_rd32 hy]
      obtain ⟨v, hv⟩ := lookup_isSome_of_mem (ex := segVals m T.fn o₀ o₁ x y)
        (by rw [segVals_keys]; exact hr)
      rw [hv, valueEx_of_lookup hv]
  · obtain ⟨f, hf'⟩ := execSegment_two_error (fn := T.fn) hio hcst' h₀ h₁ hno
    rw [hf'] at hsel
    exact dead_of_error hc hl hf (execLocalA_select (A₂ := A₂) (hA₁.at rfl) hsel)

end Segment

/-! ## 4. Stretches of local steps and their chains -/

/-- **A stretch of local steps** from `pc` to `stop`: from every state at `pc` between
instructions (`sub = 0`, `acc = []`, no fault) that holds `V r` at each register of `dom`,
under `C` the `n` local steps of `run` reach a state at `stop` between instructions with no
fault, keeping every register outside `W` and holding `V' r` at each register of `dom'`;
without `C` the thread is dead. -/
@[expose] def StepsTo (K : Kernel) (A : List Assumption) (L : Launch) (g n pc stop : Nat)
    (dom : List Nat) (V : Nat → Value) (dom' W : List Nat) (V' : Nat → Value) (C : Prop) :
    Prop :=
  ∀ t : TState, t.pc = pc → t.sub = 0 → t.acc = [] → t.fault = none →
    (∀ r ∈ dom, t.regs r = some (V r)) →
    (C → ∃ t', run K A L g n t = some t' ∧ t'.pc = stop ∧ t'.sub = 0 ∧ t'.acc = [] ∧
      t'.fault = none ∧ (∀ r, r ∉ W → t'.regs r = t.regs r) ∧
      ∀ r ∈ dom', t'.regs r = some (V' r)) ∧
    (¬ C → Machine.Dead (K := K) (A := A) (L := L) (g := g) t)

namespace StepsTo

/-- No step. -/
theorem nil (pc : Nat) (dom : List Nat) (V : Nat → Value) :
    StepsTo K A L g 0 pc pc dom V dom [] V True :=
  fun t hpc hsub hacc hf hd =>
    ⟨fun _ => ⟨t, rfl, hpc, hsub, hacc, hf, fun _ _ => rfl, hd⟩, fun h => absurd trivial h⟩

/-- **Composition**: one stretch, then a stretch from its end and its values. -/
theorem comp {n₁ n₂ pc mid stop : Nat} {dom dom₁ dom₂ W₁ W₂ : List Nat}
    {V V₁ V₂ : Nat → Value} {C₁ C₂ : Prop}
    (h₁ : StepsTo K A L g n₁ pc mid dom V dom₁ W₁ V₁ C₁)
    (h₂ : StepsTo K A L g n₂ mid stop dom₁ V₁ dom₂ W₂ V₂ C₂) :
    StepsTo K A L g (n₁ + n₂) pc stop dom V dom₂ (W₁ ++ W₂) V₂ (C₁ ∧ C₂) := by
  intro t hpc hsub hacc hf hd
  have e₁ := h₁ t hpc hsub hacc hf hd
  by_cases hc₁ : C₁
  · obtain ⟨t₁, hr₁, hpc₁, hsub₁, hacc₁, hf₁, hfr₁, hd₁⟩ := e₁.1 hc₁
    have e₂ := h₂ t₁ hpc₁ hsub₁ hacc₁ hf₁ hd₁
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · obtain ⟨t₂, hr₂, hpc₂, hsub₂, hacc₂, hf₂, hfr₂, hd₂⟩ := e₂.1 hc.2
      refine ⟨t₂, run_comp hr₁ hr₂, hpc₂, hsub₂, hacc₂, hf₂, fun r hr => ?_, hd₂⟩
      simp only [List.mem_append, not_or] at hr
      rw [hfr₂ r hr.2, hfr₁ r hr.1]
    · exact dead_of_run hr₁ (e₂.2 fun h => hc ⟨hc₁, h⟩)
  · exact ⟨fun hc => absurd hc.1 hc₁, fun _ => e₁.2 hc₁⟩

/-- A stretch from a smaller domain holds from a larger one. -/
theorem of_dom {n pc stop : Nat} {dom₀ dom dom' W : List Nat} {V V' : Nat → Value} {C : Prop}
    (h : StepsTo K A L g n pc stop dom V dom' W V' C) (hs : ∀ r ∈ dom, r ∈ dom₀) :
    StepsTo K A L g n pc stop dom₀ V dom' W V' C :=
  fun t hpc hsub hacc hf hd => h t hpc hsub hacc hf fun r hr => hd r (hs r hr)

/-- A stretch to a smaller domain, with values that agree there, more written registers and an
equivalent condition. -/
theorem weaken {n pc stop : Nat} {dom dom' dom'' W W' : List Nat} {V V' V'' : Nat → Value}
    {C C' : Prop} (h : StepsTo K A L g n pc stop dom V dom' W V' C)
    (hd : ∀ r ∈ dom'', r ∈ dom' ∧ V' r = V'' r) (hW : ∀ r ∈ W, r ∈ W') (hC : C' ↔ C) :
    StepsTo K A L g n pc stop dom V dom'' W' V'' C' := by
  intro t hpc hsub hacc hf hd₀
  have e := h t hpc hsub hacc hf hd₀
  refine ⟨fun hc => ?_, fun hc => e.2 fun h' => hc (hC.mpr h')⟩
  obtain ⟨t', hr, hpc', hsub', hacc', hf', hfr, hdom⟩ := e.1 (hC.mp hc)
  exact ⟨t', hr, hpc', hsub', hacc', hf', fun r hr' => hfr r fun hm => hr' (hW r hm),
    fun r hr' => by rw [hdom r (hd r hr').1, (hd r hr').2]⟩

end StepsTo

/-- A run of `XItem`s as a stretch. -/
theorem stepsTo_xrun {pc : Nat} {dom : List Nat} {V : Nat → Value} {items : List XItem}
    (hc : xCodeB K pc items = true) (hrd : xReadsB dom items = true)
    (hq : xReq V items = true) (hl : xLocalB items = true) (hR : XRules A L g pc items) :
    StepsTo K A L g items.length pc (pc + items.length) dom V (xWrites items ++ dom)
      (xWrites items) (xFinal V items) (xCond V items) := by
  intro t hpc hsub hacc hf hd
  subst hpc
  have h := xRun items V dom t hc hf hd hrd hq hl hR
  refine ⟨fun hc' => ?_, h.2⟩
  obtain ⟨t', hr, hpc', hsub', hacc', hf', hfr, hw⟩ := h.1 hc'
  exact ⟨t', hr, hpc', hsub'.trans hsub, hacc'.trans hacc, hf'.trans hf, hfr, hw⟩

/-- A run of `OItem`s as a stretch. -/
theorem stepsTo_orun {pc : Nat} {dom : List Nat} {V : Nat → Value} {items : List OItem}
    (hc : oCodeB K pc items = true) (hrd : oReadsB dom items = true)
    (hq : oReq V items = true) (hl : oLocalB items = true) (hR : ORules A L g pc items) :
    StepsTo K A L g items.length pc (pc + items.length) dom V (oWrites items ++ dom)
      (oWrites items) (oFinal V items) (oCond V items) := by
  intro t hpc hsub hacc hf hd
  subst hpc
  have h := oRun items V dom t hc hf hd hrd hq hl hR
  refine ⟨fun hc' => ?_, h.2⟩
  obtain ⟨t', hr, hpc', hsub', hacc', hf', hfr, hw⟩ := h.1 hc'
  exact ⟨t', hr, hpc', hsub'.trans hsub, hacc'.trans hacc, hf'.trans hf, hfr, hw⟩

/-- A read run as a stretch. -/
theorem stepsTo_rrun {pc : Nat} {dom : List Nat} {V : Nat → Value} {items : List RItem}
    (hc : rCodeB K pc items = true) (hrd : rReadsB dom items = true)
    (hq : rReq V items = true) (hvb : rVaryingB items = true) (hN : NoItemRule A items)
    (hS : ∀ k < items.length, SegFreePc A (pc + k))
    (hI : ∀ k < items.length, ∀ s : TState, s.pc = pc + k → IdealAt A (.max .f32) L g s)
    (hD : ∀ k < items.length, ∀ s : TState, s.pc = pc + k →
      V5.Step.DeclineAt A (.max .f32) L g s) :
    StepsTo K A L g items.length pc (pc + items.length) dom V (rWrites items ++ dom)
      (rWrites items) (rFinal V items) (rCond V items) := by
  intro t hpc hsub hacc hf hd
  subst hpc
  have h := rRun items V dom t hc hf hd hrd hq hvb hN hS hI hD
  refine ⟨fun hc' => ?_, h.2⟩
  obtain ⟨t', hr, hpc', hsub', hacc', hf', hfr, hw⟩ := h.1 hc'
  exact ⟨t', hr, hpc', hsub'.trans hsub, hacc'.trans hacc, hf'.trans hf, hfr, hw⟩

theorem lookup_none_of_not_mem {ex : List (Nat × Value)} {r : Nat} (h : r ∉ ex.map Prod.fst) :
    ex.lookup r = none := by
  induction ex with
  | nil => rfl
  | cons p ex ih =>
    obtain ⟨k, v⟩ := p
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [List.lookup, beq_false_of_ne h.1, ih h.2]

/-- The registers a two-lane instance holds after its step: its keys, then the registers of
`dom` it does not write. -/
@[expose] def segDom {σ : Type} [DecidableEq σ] (m : SegMatch σ) (o₀ o₁ : σ) (dom : List Nat) :
    List Nat :=
  segKeys m o₀ o₁ ++
    dom.filter fun r => !(segKeys m o₀ o₁ ++ m.shape.writes.map (segReg m)).contains r

/-- **A two-lane instance of a `segmentExact` template as a stretch.** -/
theorem stepsTo_segTwo {σ : Type} [DecidableEq σ] {name why : String} {T : SegTemplate σ}
    {sites : List Nat} {A₁ A₂ : List Assumption} {m : SegMatch σ} {pc : Nat} {op : Op}
    {i₀ o₀ i₁ o₁ : σ} {V : Nat → Value} {dom : List Nat}
    (hc : K.code[pc]? = some ⟨none, op⟩) (hl : op.isLocal = true)
    (hs : sites.contains pc = true) (hm : T.matchAt K pc = some m)
    (hio : m.shape.io = [(i₀, o₀), (i₁, o₁)])
    (hcst : m.shape.defines = true ∨ ((∀ p ∈ m.shape.consts, segReg m p.1 ∈ dom) ∧
      m.shape.consts.map (fun p => V (segReg m p.1)) = m.shape.consts.map Prod.snd))
    (hi₀ : segReg m i₀ ∈ dom) (hi₁ : segReg m i₁ ∈ dom) (hnd : (segKeys m o₀ o₁).Nodup)
    (hA₁ : SegFreePc A₁ pc) :
    StepsTo K (A₁ ++ segmentExact K name T sites why :: A₂) L g 1 pc m.stop dom V
      (segDom m o₀ o₁ dom) (segKeys m o₀ o₁ ++ m.shape.writes.map (segReg m))
      (valueEx V (segVals m T.fn o₀ o₁ (rd32 (V (segReg m i₀))) (rd32 (V (segReg m i₁)))))
      ((∃ x, valFloat .f32 (V (segReg m i₀)) = .ok x) ∧
        ∃ y, valFloat .f32 (V (segReg m i₁)) = .ok y) := by
  intro t hpc hsub hacc hf hd
  have h := segTwo_run (L := L) (g := g) (A₂ := A₂) (name := name) (why := why) hc hl hs hm hio
    hcst hi₀ hi₁ hnd
    hA₁ hpc hsub hacc hf hd
  refine ⟨fun hc' => ?_, h.2⟩
  obtain ⟨t', hr, hpc', hsub', hacc', hf', hfr, hw⟩ := h.1 hc'
  refine ⟨t', hr, hpc', hsub'.trans hsub, hacc'.trans hacc, hf'.trans hf, hfr, fun r hr' => ?_⟩
  rcases List.mem_append.mp hr' with hk | hk
  · exact hw r hk
  · simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true, List.contains_eq_mem,
      decide_eq_false_iff_not] at hk
    rw [hfr r hk.2, hd r hk.1]
    have hnk : r ∉ segKeys m o₀ o₁ := fun hm' => hk.2 (List.mem_append_left _ hm')
    rw [valueEx, lookup_none_of_not_mem (by rw [segVals_keys]; exact hnk)]
    rfl

/-! ### Chains of pieces -/

/-- The data of a kind of piece (a run of items, a segment instance, ...): the values after it,
its condition, its local steps, its end, the registers it holds after it and the registers it
writes. -/
structure PieceSpec (P : Type) where
  apply : (Nat → Value) → P → Nat → Value
  cond : (Nat → Value) → P → Prop
  len : P → Nat
  stop : Nat → P → Nat
  dom : List Nat → P → List Nat
  writes : P → List Nat

namespace PieceSpec
variable {P : Type} (S : PieceSpec P)

/-- The values after a list of pieces. -/
@[expose] def chainV (V : Nat → Value) : List P → Nat → Value
  | [] => V
  | p :: ps => chainV (S.apply V p) ps

/-- The condition of a list of pieces: each piece's, on the values before it. -/
@[expose] def chainCond (V : Nat → Value) : List P → Prop
  | [] => True
  | p :: ps => S.cond V p ∧ chainCond (S.apply V p) ps

/-- The local steps of a list of pieces. -/
@[expose] def chainLen : List P → Nat
  | [] => 0
  | p :: ps => S.len p + chainLen ps

/-- The `pc` after a list of pieces from `pc`. -/
@[expose] def chainStop (pc : Nat) : List P → Nat
  | [] => pc
  | p :: ps => chainStop (S.stop pc p) ps

/-- The registers held after a list of pieces. -/
@[expose] def chainDom (dom : List Nat) : List P → List Nat
  | [] => dom
  | p :: ps => chainDom (S.dom dom p) ps

/-- The registers a list of pieces writes. -/
@[expose] def chainWrites : List P → List Nat
  | [] => []
  | p :: ps => S.writes p ++ chainWrites ps

/-- Each piece of a list is a stretch from the end, the domain and the values of the pieces
before it. -/
@[expose] def ChainOk (K : Kernel) (A : List Assumption) (L : Launch) (g : Nat) :
    Nat → List Nat → (Nat → Value) → List P → Prop
  | _, _, _, [] => True
  | pc, dom, V, p :: ps =>
    StepsTo K A L g (S.len p) pc (S.stop pc p) dom V (S.dom dom p) (S.writes p) (S.apply V p)
      (S.cond V p) ∧ ChainOk K A L g (S.stop pc p) (S.dom dom p) (S.apply V p) ps

/-- **A chain of pieces is a stretch**, under the conjunction of the pieces' conditions. -/
theorem chain_steps : ∀ (ps : List P) (pc : Nat) (dom : List Nat) (V : Nat → Value),
    S.ChainOk K A L g pc dom V ps →
    StepsTo K A L g (S.chainLen ps) pc (S.chainStop pc ps) dom V (S.chainDom dom ps)
      (S.chainWrites ps) (S.chainV V ps) (S.chainCond V ps)
  | [], pc, dom, V, _ => by
    simpa [chainLen, chainStop, chainDom, chainWrites, chainV, chainCond] using
      StepsTo.nil (K := K) (A := A) (L := L) (g := g) pc dom V
  | p :: ps, pc, dom, V, ⟨h₁, h₂⟩ =>
    StepsTo.comp h₁ (chain_steps ps (S.stop pc p) (S.dom dom p) (S.apply V p) h₂)

theorem chainOk_append : ∀ (ps qs : List P) (pc : Nat) (dom : List Nat) (V : Nat → Value),
    S.ChainOk K A L g pc dom V ps →
    S.ChainOk K A L g (S.chainStop pc ps) (S.chainDom dom ps) (S.chainV V ps) qs →
    S.ChainOk K A L g pc dom V (ps ++ qs)
  | [], _, _, _, _, _, h => h
  | _ :: ps, qs, _, _, _, ⟨h₁, h₂⟩, h => ⟨h₁, chainOk_append ps qs _ _ _ h₂ h⟩

end PieceSpec

end
end PTX.Kernels.FlashAttn4Fwd.Proof

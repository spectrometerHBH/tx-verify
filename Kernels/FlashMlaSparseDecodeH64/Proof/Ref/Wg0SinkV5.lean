-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Lemmas.V5.Core.Exec
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard0
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.AssumptionRules
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Regs
import Lemmas.V5.Cert.SymExec
import Lemmas.V5.Step.OutRun

public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0SinkV5
open PTX PTX.V5 PTX.V5.Cert PTX.V5.Step

noncomputable section

private abbrev sinkInstr : FloatInstr :=
  { op := .mul, ty := ⟨.f32, 1⟩, ftz := true, dsts := [some 2880],
    srcs := [.reg Regs.reg_load_1_dst0, .f32imm 1069066811] }

private theorem execCore {L : Launch} {g : Nat} {t : TState} {v : Value}
    (hr : t.regs Regs.reg_load_1_dst0 = some v) :
    execLocal L g t (.float sinkInstr) =
      (SinkScale.core v).map fun w => PTX.next (setReg t 2880 w) := by
  have hs : readValue L g t 32 (.reg Regs.reg_load_1_dst0) = .ok v := by
    simp [readValue, readReg, hr, pure, Except.pure]
  have hm : readValue L g t 32 (.f32imm 1069066811) = .ok SinkScale.factorWord := rfl
  have h := show (Op.float sinkInstr).rule = some .threadFloat from rfl
  have eval :
      execFloat L g t sinkInstr =
        (SinkScale.core v).map fun w => PTX.next (setReg t 2880 w) := by
    unfold execFloat SinkScale.core
    simp only [sinkInstr, boolCombine, List.isEmpty_nil, List.map_cons, List.map_nil,
      List.length_cons, List.length_nil, FloatFmt.bytes, pure, Except.pure,
      Except.bind, bind, ↓reduceIte,
      List.range_succ, List.range_zero, List.nil_append]
    rcases hx : classify .f32 v with f | x
    · simp [hs, hm, List.mapM, List.mapM.loop, floatLane, hx, bind, Except.bind,
        Except.map, pure, Except.pure]
    · rcases hy : classify .f32 SinkScale.factorWord with f | y
      · simp [hs, hm, List.mapM, List.mapM.loop, floatLane, hx, hy, bind, Except.bind,
          Except.map, pure, Except.pure]
      · have hlane : sinkInstr.lane [x, y] = (sinkInstr.ieee [x, y]).map FOut.val := rfl
        have hcore : ({ op := .mul, ty := ⟨.f32, 1⟩, ftz := true, dsts := [], srcs := [] }
            : FloatInstr).ieee [x, y] = sinkInstr.ieee [x, y] := rfl
        cases hval : sinkInstr.ieee [x, y] <;>
          simp [hs, hm, List.mapM, List.mapM.loop, floatLane, hx, hy, bind, Except.bind,
            Except.map, pure, Except.pure, hlane, hcore, hval,
            throw, throwThe, MonadExceptOf.throw]
  simpa only [execLocal, h] using eval

private theorem execScale {L : Launch} {g : Nat} {t : TState} {v : Value}
    (hp : t.pc = 157) (hr : t.regs Regs.reg_load_1_dst0 = some v) :
    execLocalA Assumptions.all L g t (.float sinkInstr) =
      (SinkScale.outcome v).map fun w => PTX.next (setReg t 2880 w) := by
  have ha : execLocalA Assumptions.all L g t (.float sinkInstr) =
      (Assumption.execIdealFloat L g t (.float sinkInstr)).getD
        (execLocal L g t (.float sinkInstr)) := by
    have hh : Assumptions.idealArith.localRule L g t (.float sinkInstr) =
        Assumption.execIdealFloat L g t (.float sinkInstr) := rfl
    have hs : Assumptions.all.findSome? (fun a => a.segmentRule L g t) = none := rfl
    rw [execLocalA, hs, execLocalRule, Assumptions.all, List.findSome?_cons, hh]
    cases Assumption.execIdealFloat L g t (.float sinkInstr) with
    | some e => rfl
    | none =>
      obtain ⟨pc, _, _, _, _, _⟩ := t
      change pc = 157 at hp
      subst pc
      rfl
  have hi : Assumption.execIdealFloat L g t (.float sinkInstr) =
      (SinkScale.ideal v).map
        (Except.map fun w => PTX.next (setReg t 2880 w)) := by
    simp only [Assumption.execIdealFloat, readERealOpnd_reg hr, SinkScale.ideal, bindRead_map,
      Option.map_map]
    rfl
  rw [ha, hi, execCore hr]
  unfold SinkScale.outcome
  cases SinkScale.ideal v <;> rfl

/-- A continuing sink load supplies the bytes used by the scaling instruction. -/
theorem loadNext {L : Launch} {g : Nat} {t u : TState} {ins : Instr} {e : Event}
    (hc : kernel.code[156]? = some ins)
    (hf : Fires 156 (eventTmpl Assumptions.all L g t ins.op) e (some u)) :
    ∃ a bs, e = ⟨156, .nc a bs⟩ ∧ u = afterLoad t [932] bs := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_load_1)
  change Fires 156 (loadTmpl Assumptions.all L g t .global true 32 [932] 3138 0) e (some u) at hf
  unfold loadTmpl at hf
  split at hf
  · cases hf.2
  · simp only [↓reduceIte] at hf
    split at hf
    · obtain ⟨bs, _, rfl, hu⟩ := hf
      exact ⟨_, bs, rfl, Option.some.inj hu⟩
    · cases hf.2

/-- The certified instruction either writes the scaled bias or reaches its local fault. -/
theorem runScale {L : Launch} {g : Nat} {t : TState} {v : Value}
    (hp : t.pc = 157) (hf : t.fault = none) (hr : t.regs 932 = some v) :
    match SinkScale.outcome v with
    | .ok w => Core.run kernel Assumptions.all L g 1 t = some (PTX.next (setReg t 2880 w))
    | .error _ => Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t := by
  have he := execScale (L := L) (g := g) hp hr
  cases h : SinkScale.outcome v with
  | ok w =>
    rw [h] at he
    exact runPath_generic Paths0.path_entry_38_ok
      (execPath_step hp (execInstr_unguarded hf rfl he) rfl)
  | error f =>
    apply outcome_dead Paths0.path_entry_38_ok (f := f)
    rw [show Paths0.path_entry_38 = [(157, ⟨none, .float sinkInstr⟩)] from rfl,
      execPathOutcome_write hp hf rfl he, h]
    rfl

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0SinkV5

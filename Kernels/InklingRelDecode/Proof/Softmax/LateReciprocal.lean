-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Lib.LeafMiscB
import Kernels.InklingRelDecode.Proof.Ref.EpiFloatExecV5
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5Seg
public import Kernels.InklingRelDecode.Proof.Softmax.Data.DerivedProof
import Kernels.InklingRelDecode.Proof.Cert.Shard5

/-! ## Softmax.Export.RcpLate -/

section

/-! # The operand of the reciprocal is not a zero

The epilogue sets `p178` to `l == 0 or NaN` (`setp.equ`, pc 2568) and selects `1.0` or the row sum
`l` by it (`selp`, pc 2601): the reciprocal's operand is `1.0`, or a number the comparison found
different from zero. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.Proof PTX.Assumption Data Lib
open PTX.V5.Step (readEReal_of_valFloat)
open Ref.Vals (setpE idealSetp fcmpBase coreSetp)

variable {L : Launch} {g : Nat}

set_option maxRecDepth 100000

/-- A local step performed the instruction's execution. -/
private theorem exec_of_tau {b t : TState} {op : Op} (hc : kernel.code[b.pc]? = some ⟨none, op⟩)
    (hl : op.isLocal = true) (h : Tau kernel Assumptions.all L g b t) :
    execLocalA Assumptions.all L g b op = .ok t := by
  unfold Tau out at h
  cases hf : b.fault with
  | some f => simp [hf] at h
  | none =>
    simp only [hf, hc, guardHolds, hl, pure, Except.pure, ↓reduceIte] at h
    cases hx : execLocalA Assumptions.all L g b op with
    | error f => simp [hx] at h
    | ok u =>
      simp only [hx, Out.tau.injEq] at h
      rw [h]

private theorem ofDatum_none {d : Exec FVal} (h : readEReal.ofDatum d = none) :
    ∃ b, d = .ok (.nan b) := by
  rcases d with e | c
  · simp [readEReal.ofDatum] at h
  · rcases c with n | q | n | b <;> simp [readEReal.ofDatum, pure, Except.pure] at h ⊢

private theorem readEReal_none_nan {v : Value} (h : readEReal .f32 v = none) :
    ∃ b, classify .f32 v = .ok (.nan b) := by
  cases v with
  | float f x =>
    by_cases hf : f = .f32
    · simp [readEReal, hf, pure, Except.pure] at h
    · simp only [readEReal, hf, ↓reduceIte] at h
      exact ofDatum_none h
  | _ => exact ofDatum_none (by simpa [readEReal] using h)

/-- **A comparison with zero that is false** reads a number (no NaN, no fault). -/
private theorem setp_false_real {v : Value} {fz : Bool}
    (h : setpE (.unord .eq) fz v (.bits 32 (BitVec.ofNat 64 0)) = .ok false) :
    ∃ x : EReal, readEReal .f32 v = some (.ok x) := by
  rcases hv : readEReal .f32 v with _ | e | x
  · exfalso
    obtain ⟨b, hb⟩ := readEReal_none_nan hv
    unfold setpE idealSetp at h
    simp only [fcmpBase, hv, bindRead] at h
    unfold coreSetp at h
    simp [hb, bind, Except.bind] at h
    have hz : classify .f32 (.bits 32 (BitVec.ofNat 64 0)) = .ok (.zero false) := by rfl
    rw [hz] at h
    cases fz <;> cases b <;> simp [FloatInstr.lane, FloatInstr.rule, FloatInstr.compare,
      FloatInstr.flushIn, FCmp.eval, FVal.isNaN, FloatInstr.srcFmt, Layout.flush, pure,
      Except.pure] at h
  · exfalso
    unfold setpE idealSetp at h
    simp [fcmpBase, hv, bindRead] at h
  · exact ⟨x, rfl⟩

/-- **A comparison with zero that is false** reads a number other than zero. -/
private theorem setp_false_ne {v : Value} {x : EReal}
    (h : setpE (.unord .eq) false v (.bits 32 (BitVec.ofNat 64 0)) = .ok false)
    (hx : readEReal .f32 v = some (.ok x)) : x ≠ 0 := by
  have hz : readEReal .f32 (.bits 32 (BitVec.ofNat 64 0)) = some (.ok 0) := by rfl
  unfold setpE idealSetp at h
  simp only [fcmpBase, hx, hz, bindRead] at h
  intro h0
  subst h0
  simp [erealCompare, pure, Except.pure] at h

private abbrev selectRcp : IntInstr :=
  ⟨.selp, .float .f32, false, [some 1762], [.f32imm 1065353216, .reg 1915, .reg 178]⟩

public abbrev sumCompareOp : FloatInstr :=
  { op := .setp (.unord .eq) none, ty := ⟨.f32, 1⟩, dsts := [some 178],
    srcs := [.reg 1915, .f32imm 0] }

/-- The decoded comparison writes the V5 comparison result, including its Core NaN case. -/
public theorem sumCompare {t : TState} {v : Value} (hpc : t.pc = 2568)
    (hr : t.regs 1915 = some v) :
    execLocalA Assumptions.all L g t (.float sumCompareOp) =
      (Ref.Vals.setpE (.unord .eq) false v (.bits 32 (BitVec.ofNat 64 0))).map
        fun r => PTX.next (setReg t 178 (.pred r)) := by
  change execLocalA Assumptions.all L g t (.float Ref.Epilogue.setpF) = _
  have hform : FloatForm.ofOp (.float Ref.Epilogue.setpF) = some (.setp .f32) := rfl
  rw [Ref.Epilogue.execLocalA_split (by rw [hpc]; decide) (by omega) (by omega) (by omega)
    (fun _ h => Op.noConfusion h)]
  have hi : Assumptions.idealArith.localRule L g t (.float Ref.Epilogue.setpF) =
      execIdealFloat L g t (.float Ref.Epilogue.setpF) := by
    simp [Assumptions.idealArith, idealReal, hform]
  have ha : Assumptions.approx.localRule L g t (.float Ref.Epilogue.setpF) = none := rfl
  rw [hi, ha]
  have hx : execIdealFloat L g t (.float Ref.Epilogue.setpF) =
      (idealSetp (.unord .eq) v (.bits 32 (BitVec.ofNat 64 0))).map
        (Except.map fun r => PTX.next (setReg t 178 (.pred r))) := by
    simp only [execIdealFloat, idealSetp, fcmpBase, readERealOpnd,
      readReg, hr, Ref.Epilogue.zero32, V5.Step.bindRead_map, pure, Except.pure]
    rfl
  rw [hx]
  unfold setpE
  cases h : idealSetp (.unord .eq) v (.bits 32 (BitVec.ofNat 64 0)) with
  | some r => rfl
  | none =>
    simp only [Option.map_none, Option.getD_none]
    rw [V5.Cert.execLocal_float rfl]
    simp [execFloat, Ref.Epilogue.setpF, Ref.Vals.setpI, Ref.Vals.ty1, coreSetp, boolCombine,
      readValue, readReg, readBits, hr, FloatFmt.bytes, floatLane, Ref.Epilogue.classify_zero32,
      pure, Except.pure, bind, Except.bind]
    cases classify .f32 v with
    | error e => rfl
    | ok x =>
      dsimp only
      rw [show Ref.Epilogue.setpF.lane [x, .zero false] =
        (Ref.Vals.setpI (.unord .eq) false).lane [x, .zero false] from rfl]
      obtain ⟨r, hr⟩ := Ref.Epilogue.setpF_lane x
      rw [show (Ref.Vals.setpI (.unord .eq) false).lane [x, .zero false] =
        some (.pred r) from hr]
      rfl

/-- **The selection of pc 2601** picks `1.0` or the row sum by the predicate. -/
private theorem selp_tau {b t : TState} (hpc : b.pc = 2601)
    (hc : kernel.code[b.pc]? =
      some ⟨none, .int selectRcp⟩)
    (h : Tau kernel Assumptions.all L g b t) :
    ∃ pick, b.regs 178 = some (.pred pick) ∧
      (pick = true → t.regs 1762 = some (.bits 32 (BitVec.ofNat 64 1065353216))) ∧
      (pick = false → ∃ v, b.regs 1915 = some v ∧ t.regs 1762 = some v) := by
  have hx := exec_of_tau hc rfl h
  have hemu : Assumptions.emuSites.contains b.pc = false := by rw [hpc]; decide
  rw [Ref.Softmax.execLocalA_plain hemu rfl] at hx
  simp only [selectRcp, execLocal, Op.rule, IntInstr.rule, execMove, readReg] at hx
  cases hp : b.regs 178 with
  | none => simp [hp, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hx
  | some pv =>
    cases pv with
    | pred pick =>
      refine ⟨pick, rfl, fun hq => ?_, fun hq => ?_⟩
      · subst hq
        simp [hp, readValue, readBits, DType.width, bind, Except.bind,
          pure, Except.pure, Value.bytes] at hx
        subst hx
        simp [next, setReg]
      · subst hq
        cases hq' : b.regs 1915 with
        | none => simp [hp, hq', readValue, readReg, bind, Except.bind, pure, Except.pure,
            throw, throwThe, MonadExceptOf.throw] at hx
        | some v =>
          simp [hp, hq', readValue, readReg, DType.width, bind, Except.bind, pure, Except.pure,
            throw, throwThe, MonadExceptOf.throw] at hx
          by_cases h4 : v.bytes = 4
          · simp only [h4, ↓reduceIte] at hx
            have e : next (setReg b 1762 v) = t := Except.ok.inj hx
            subst e
            exact ⟨v, rfl, by simp [next, setReg]⟩
          · simp only [h4, ↓reduceIte] at hx
            cases hx
    | _ => simp [hp, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure,
        Except.pure] at hx

/-- **The comparison of pc 2568** writes its outcome, when the row sum is defined. -/
private theorem setp_tau {c w : TState} (hpc : c.pc = 2568)
    (hc : kernel.code[c.pc]? = some ⟨none, .float Ref.Epilogue.setpF⟩)
    (hd : ∃ v, c.regs 1915 = some v) (h : Tau kernel Assumptions.all L g c w) :
    ∃ v, c.regs 1915 = some v ∧ ∃ r, setpE (.unord .eq) false v (.bits 32 (BitVec.ofNat 64 0)) =
      .ok r ∧ w.regs 178 = some (.pred r) := by
  obtain ⟨v, hv⟩ := hd
  have hx := exec_of_tau hc rfl h
  rw [sumCompare hpc hv] at hx
  cases hr : setpE (.unord .eq) false v (.bits 32 (BitVec.ofNat 64 0)) with
  | error f => simp [hr, Except.map] at hx
  | ok r =>
    simp only [hr, Except.map, Except.ok.injEq] at hx
    subst w
    exact ⟨v, hv, r, hr, by simp [next, setReg]⟩

private def rLo : List (Nat × Nat) := [(576, 948), (1013, 1261), (2560, 2565)]
private def rHi : List (Nat × Nat) := [(2603, 2603), (2609, 2846)]
private def rP : List (Nat × Nat) := [(2569, 2602)]
private def rS : List (Nat × Nat) := [(2569, 2603), (2674, 2846)]

private theorem rlo_fwd : fwdOk rLo [] = true := by decide +kernel
private theorem rhi_fwd : fwdOk rHi [] = true := by decide +kernel
private theorem rp_enter : enterOk rP 2569 = true := by decide +kernel
private theorem rs_fwd : fwdOk rS [178, 1915] = true := by decide +kernel
private theorem ce_late : ∀ q ∈ entryEvents ceWin, q ≤ 2565 ∨ 2603 ≤ q := by decide +kernel
private theorem code_2568 : kernel.code[2568]? =
    some ⟨none, .float Ref.Epilogue.setpF⟩ :=
  code_at% 2568
private theorem code_2601 : kernel.code[2601]? =
    some ⟨none, .int selectRcp⟩ :=
  code_at% 2601
private theorem no_write : 1915 ∉ writesRegs (.float Ref.Epilogue.setpF) := by
  decide +kernel

private theorem pred_scan : scanCode (fun pc ins =>
    ((Lib.succs pc ins.op) ++ (if ins.guard.isSome then [pc + 1] else [])).all fun q =>
      !(q == 2569 || q == 2602 || q == 2603) || (pc + 1 == q)) kernel.code 0 = true := by
  decide +kernel

private theorem pred_pc {b t : TState} (h : Tau kernel Assumptions.all L g b t)
    (hq : t.pc = 2569 ∨ t.pc = 2602 ∨ t.pc = 2603) : b.pc + 1 = t.pc := by
  obtain ⟨ins, hc, -, hk⟩ := win_cases h
  have hsc := scanCode_get pred_scan hc
  rw [Nat.zero_add] at hsc
  rcases hk with ⟨-, hp, -⟩ | ⟨-, hp, -⟩
  · omega
  · have := List.all_eq_true.mp hsc t.pc (by simp [hp])
    simp at this
    omega

/-- **The operand of the reciprocal at pc 2602 reads as a number other than zero.** -/
public theorem rcp_late_ex {X : Execution} {t : TState} (hl : Iface.LaneState L X g t)
    (hpc : t.pc = 2602) :
    ∃ y : EReal, readERealOpnd t .f32 (.reg 1762) = some (.ok y) ∧ y ≠ 0 := by
  have hin : inS ceWin t.pc = true := by simp [inS, ceWin, hpc]
  obtain ⟨k, e, t0, hk, hr1, ⟨s, hes⟩, hev, hin0, hrt, -⟩ := lane_set ce_fwd ce_enter ce_zero hl hin
  have hpost := post_pc hes
  have hspc := EventFrame.estep_source_pc hes
  simp only [inS, ceWin, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    decide_eq_true_eq] at hin0
  have h65 : e.pc = 2565 := by
    rcases ce_late e.pc hev with h | h
    · by_contra hne
      have h1 : inS rLo t0.pc = true := by simp only [inS, rLo]; simp; omega
      have := (win_keep rlo_fwd hrt h1).1
      simp only [inS, rLo] at this; simp at this; omega
    · exfalso
      have h1 : inS rHi t0.pc = true := by simp only [inS, rHi]; simp; omega
      have := (win_keep rhi_fwd hrt h1).1
      simp only [inS, rHi] at this; simp at this; omega
  have ht0 : t0.pc = 2566 := by
    rcases (by omega : t0.pc = 2565 ∨ t0.pc = 2566) with h | h
    · exfalso
      rcases Relation.ReflTransGen.cases_head hrt with h0 | ⟨c, hc, -⟩
      · subst h0; omega
      · exact PhaseFacts.no_tau_evAt (by rw [h]; decide +kernel) hc
    · exact h
  have hu : inS rP t0.pc = false := by simp [inS, rP]; omega
  have hv : inS rP t.pc = true := by simp [inS, rP, hpc]
  obtain ⟨w, hw1, hw2, hwpc, hwin⟩ := first_entry rp_enter hrt hu hv
  rcases Relation.ReflTransGen.cases_tail hw1 with h0 | ⟨c, hc1, hcw⟩
  · subst h0; omega
  rcases Relation.ReflTransGen.cases_tail hw2 with h0 | ⟨b, hb1, hbt⟩
  · subst h0; omega
  have hcpc : c.pc = 2568 := by have := pred_pc hcw (Or.inl hwpc); omega
  have hbpc : b.pc = 2601 := by have := pred_pc hbt (Or.inr (Or.inl hpc)); omega
  have hw' : inS rS w.pc = true := by simp [inS, rS, hwpc]
  obtain ⟨-, hkeep⟩ := win_keep rs_fwd hb1 hw'
  have hb178 : b.regs 178 = w.regs 178 := hkeep 178 (by simp)
  have hb1915 : b.regs 1915 = w.regs 1915 := hkeep 1915 (by simp)
  have hc2568 : kernel.code[c.pc]? =
      some ⟨none, .float Ref.Epilogue.setpF⟩ := by
    rw [hcpc]; exact code_2568
  have hb2601 : kernel.code[b.pc]? = some ⟨none, .int selectRcp⟩ := by
    rw [hbpc]; exact code_2601
  obtain ⟨pick, hpick, hT, hF⟩ := selp_tau hbpc hb2601 hbt
  rw [hb178] at hpick
  have hcw1915 : w.regs 1915 = c.regs 1915 := by
    obtain ⟨ins, hci, -, hk⟩ := win_cases hcw
    obtain rfl : ins = ⟨none, .float Ref.Epilogue.setpF⟩ :=
      Option.some.inj (hci.symm.trans hc2568)
    rcases hk with ⟨hg, -⟩ | ⟨-, -, hk'⟩
    · simp at hg
    · exact hk' 1915 no_write (fun h => by rw [show c.pc = 2568 from hcpc] at h; cases h)
  cases pick with
  | true =>
    have h1 := hT rfl
    have h2 : readEReal .f32 (.bits 32 (BitVec.ofNat 64 1065353216)) = some (.ok 1) :=
      readEReal_of_valFloat floatWordOne
    refine ⟨1, ?_, one_ne_zero⟩
    simp only [readERealOpnd, readReg, h1, pure, Except.pure, h2]
  | false =>
    obtain ⟨v, hv, ht⟩ := hF rfl
    have hcv : c.regs 1915 = some v := by rw [← hcw1915, ← hb1915]; exact hv
    obtain ⟨v', hv', r, hr, hw178⟩ := setp_tau hcpc hc2568 ⟨v, hcv⟩ hcw
    rw [hcv] at hv'
    obtain rfl := Option.some.inj hv'
    rw [hpick] at hw178
    obtain rfl : false = r := Value.pred.inj (Option.some.inj hw178)
    obtain ⟨x, hx⟩ := setp_false_real hr
    refine ⟨x, ?_, setp_false_ne hr hx⟩
    simp only [readERealOpnd, readReg, ht, pure, Except.pure, hx]

/-- **The operand of the reciprocal at pc 2602 is not a zero** (`Iface.LateValues.rcp`). -/
public theorem rcp_late {X : Execution} {t : TState} (hl : Iface.LaneState L X g t)
    (hpc : t.pc = 2602) :
    ∀ x : EReal, readERealOpnd t .f32 (.reg 1762) = some (.ok x) → x ≠ 0 := fun x hx => by
  obtain ⟨y, hy, h0⟩ := rcp_late_ex hl hpc
  obtain rfl := Except.ok.inj (Option.some.inj (hy.symm.trans hx))
  exact h0

/-- **The state at pc 2603 comes from the state at pc 2602 by a local step.** -/
public theorem rcp_pred {X : Execution} {t : TState} (hl : Iface.LaneState L X g t)
    (hpc : t.pc = 2603) :
    ∃ c, Iface.LaneState L X g c ∧ c.pc = 2602 ∧ Tau kernel Assumptions.all L g c t := by
  have hin : inS ceWin t.pc = true := by simp [inS, ceWin, hpc]
  obtain ⟨k, e, t0, hk, hr1, ⟨s, hes⟩, hev, hin0, hrt, -⟩ := lane_set ce_fwd ce_enter ce_zero hl hin
  rcases Relation.ReflTransGen.cases_tail hrt with h0 | ⟨c, hc1, hct⟩
  · exfalso
    subst h0
    have hpost := post_pc hes
    have hspc := EventFrame.estep_source_pc hes
    have h3 : s.pc = 2603 := by
      rcases ce_late e.pc (by simpa [entryEvents] using hev) with h | h <;> omega
    obtain ⟨ins, hci, -, hf⟩ := EventFrame.estep_event_source hes
    rw [h3, (show kernel.code[2603]? = _ from (code_at% 2603))] at hci
    obtain rfl := (Option.some.inj hci).symm
    obtain ⟨_, _, _, _, _, -, -, ht⟩ := fires_shfl_register hf
    have := congrArg TState.pc ht
    simp [PTX.next, setReg, h3, hpc] at this
  · exact ⟨c, ⟨k + 1, t0, hr1, hc1⟩, by have := pred_pc hct (Or.inr (Or.inr hpc)); omega, hct⟩

/-- A zero reads as a number. -/
private theorem sk_fl_zero (b : Bool) : SK.fl.Has ((FVal.zero b).toValue .f32) := by
  cases b
  · exact ⟨V5.Core.clean_float 0, 0, V5.Core.readEReal_float 0⟩
  · have e : (FVal.zero true).toValue .f32 = .bits 32 (BitVec.ofNat 64 0x80000000) := rfl
    rw [e]
    have hz : classify .f32 (.bits 32 (BitVec.ofNat 64 0x80000000)) = .ok (.zero true) :=
      classify_bits (fmt := .f32) (n := 0x80000000) (x := .zero true) (by decide)
        (by decide)
    have hc : V5.Core.Clean (.bits 32 (BitVec.ofNat 64 0x80000000)) := by
      refine ⟨rfl, ?_, ?_⟩
      · intro _ _ _ h; cases h
      · intro _ _ h; cases h; decide
    refine ⟨hc, 0, ?_⟩
    change readEReal.ofDatum (classify .f32 (.bits 32 (BitVec.ofNat 64 0x80000000))) = _
    rw [hz]
    rfl

private theorem classify_inf {va : Value} {x : EReal} (hx : readEReal .f32 va = some (.ok x))
    (h : x = ⊤ ∨ x = ⊥) : ∃ n, classify .f32 va = .ok (.inf n) := by
  have h' : readEReal.ofDatum (classify .f32 va) = some (.ok x) := by
    cases va with
    | float f r =>
      by_cases hf : f = .f32
      · subst hf
        simp only [readEReal, ↓reduceIte, pure, Except.pure, Option.some.injEq,
          Except.ok.injEq] at hx
        subst hx
        rcases h with h | h <;> simp at h
      · simpa [readEReal, hf] using hx
    | _ => simpa [readEReal] using hx
  revert h'
  rcases hc : classify .f32 va with e | c
  · simp [readEReal.ofDatum]
  · cases c <;> simp [readEReal.ofDatum, pure, Except.pure]
    all_goals (rcases h with rfl | rfl <;> simp)

/-- **The reciprocal at pc 2602 is a number**: at pc 2603 the register 1761 holds one. -/
public theorem rcp_word {X : Execution} {t : TState} (hl : Iface.LaneState L X g t)
    (hpc : t.pc = 2603) : ∃ v, t.regs 1761 = some v ∧ SK.fl.Has v := by
  obtain ⟨c, hlc, hcpc, hT⟩ := rcp_pred hl hpc
  obtain ⟨y, hy, hy0⟩ := rcp_late_ex hlc hcpc
  obtain ⟨va, hva⟩ : ∃ va, c.regs 1762 = some va := by
    cases hr : c.regs 1762 with
    | none => simp [readERealOpnd, readReg, hr, throw, throwThe, MonadExceptOf.throw] at hy
    | some va => exact ⟨va, rfl⟩
  have hy' : readEReal .f32 va = some (.ok y) := by
    simpa [readERealOpnd, readReg, hva, pure, Except.pure] using hy
  have hc : kernel.code[c.pc]? = some ⟨none, .float Ref.Epilogue.rcpF⟩ := by
    rw [hcpc]; exact (code_at% 2602)
  have hx := exec_of_tau hc rfl hT
  obtain ⟨hA, hD⟩ := Lib.approx_2602 (L := L) (g := g) hcpc
  have hform : ApproxForm.ofOp (.float Ref.Epilogue.rcpF) = some (.rcp .f32) := rfl
  by_cases hb : y = ⊤ ∨ y = ⊥
  · obtain ⟨n, hn⟩ := classify_inf hy' hb
    have hdecline : execApproxExact c (.float Ref.Epilogue.rcpF) = none := by
      simp [execApproxExact, readFinite, hy, hb, bindRead]
    obtain ⟨b, hLane⟩ : ∃ b, Ref.Epilogue.rcpF.lane [.inf n] = some (.val (.zero b)) := by
      cases n <;> first | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩
    rw [hD _ hform hdecline, Ref.Epilogue.core_rcp hva hn hLane] at hx
    obtain rfl := Except.ok.inj hx
    exact ⟨_, by simp [PTX.next, setReg], sk_fl_zero b⟩
  · have hz : y.toReal ≠ 0 := fun h => by
      rcases EReal.toReal_eq_zero_iff.mp h with h | h | h
      exacts [hy0 h, hb (.inl h), hb (.inr h)]
    have hApprox : execApproxExact c (.float Ref.Epilogue.rcpF) =
        some (.ok (PTX.next (setReg c 1761 (.float .f32 (1 / y.toReal))))) := by
      simp [execApproxExact, readFinite, hy, hb, bindRead, hz,
        pure, Except.pure]
    rw [hA _ hform _ hApprox] at hx
    obtain rfl := Except.ok.inj hx
    exact ⟨.float .f32 (1 / y.toReal), by simp [PTX.next, setReg], Proof.has_float_fl _⟩

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

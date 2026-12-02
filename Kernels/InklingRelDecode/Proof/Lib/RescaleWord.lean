-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Lemmas.V5.Step.Matrix
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
import Kernels.InklingRelDecode.Proof.Ref.EpiFloatExecV5
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5Havoc

/-! ## Lib.RescaleWord -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof PTX.Assumption
open Ref.Softmax (coreMin minV minI)

noncomputable section

/-- The value register 1544 holds after the first minimum of the rescale decision. -/
@[expose] def minWord (x y : Value) : Value := (minV x y).toOption.getD (V5.Core.b32 0)

private theorem lane_min (x y : FVal) :
    minI.lane [x, y] = some (.val (FVal.minMax false false x y)) := by
  simp [FloatInstr.lane, FloatInstr.rule, FloatInstr.ieee, FloatInstr.flushIn, minMaxOp]

private theorem coreMin_eval (a b : Value) : coreMin a b = (do
    let x ← classify .f32 a
    let y ← classify .f32 b
    pure ((FVal.minMax false false x y).toValue .f32)) := by
  simp only [coreMin, floatLane, ite_true]
  cases classify .f32 a <;> cases classify .f32 b <;>
    simp [bind, Except.bind, lane_min]

private theorem rebuild_scalar {v : Value} (hv : v.bytes = 4)
    (h : (∃ w x, v = .bits w x) ∨ (∃ f x, v = .float f x) ∨ ∃ f, v = .nan f) :
    rebuild 3 (v.toBytes.map some) = .ok v := by
  have e : v.toBytes = [(v, 0), (v, 1), (v, 2), (v, 3)] := by
    rcases h with ⟨w, x, rfl⟩ | ⟨f, x, rfl⟩ | ⟨f, rfl⟩ <;>
      simp_all [Value.toBytes, Value.byteAt, List.range_succ]
  simp [rebuild, hv, e]
  rfl

private theorem rebuild_datum (c : FVal) :
    rebuild 3 ((c.toValue .f32).toBytes.map some) = .ok (c.toValue .f32) := by
  apply rebuild_scalar (Ref.Epilogue.d32_toValue c).2.1
  rcases c with s | r | s | p
  · cases s <;> simp [FVal.toValue]
  · simp [FVal.toValue]
  · cases s <;> simp [FVal.toValue]
  · cases p <;> simp [FVal.toValue]

private theorem rebuild_real (r : EReal) :
    rebuild 3 ((erealValue .f32 r).toBytes.map some) = .ok (erealValue .f32 r) := by
  unfold erealValue
  split_ifs
  · exact rebuild_datum _
  · exact rebuild_datum _
  · exact rebuild_scalar rfl (.inr (.inl ⟨_, _, rfl⟩))

/-- A minimum of scalar data is stored and rebuilt as a single scalar datum. -/
theorem minWord_rebuild {a b : Value} (ha : Ref.Epilogue.D32 a) (hb : Ref.Epilogue.D32 b) :
    Ref.Epilogue.D32 (minWord a b) ∧
      rebuild 3 ((minWord a b).toBytes.map some) = .ok (minWord a b) := by
  have core (h : V5.Step.idealBin (fun x y => some (min x y)) a b = none) :
      Ref.Epilogue.D32 (minWord a b) ∧
        rebuild 3 ((minWord a b).toBytes.map some) = .ok (minWord a b) := by
    obtain ⟨x, hx⟩ := ha.1
    obtain ⟨y, hy⟩ := hb.1
    rw [minWord, minV, V5.Step.idealOr, h, Option.getD_none, coreMin_eval]
    simp only [hx, hy, bind, Except.bind, pure, Except.pure, Except.toOption, Option.getD_some]
    exact ⟨Ref.Epilogue.d32_toValue _, rebuild_datum _⟩
  rcases Ref.Epilogue.readEReal_d32 ha.1 with hx | ⟨x, hx⟩
  · exact core (by simp [V5.Step.idealBin, hx, bindRead])
  rcases Ref.Epilogue.readEReal_d32 hb.1 with hy | ⟨y, hy⟩
  · exact core (by simp [V5.Step.idealBin, hx, hy, bindRead])
  rw [minWord, minV]
  simp only [V5.Step.idealOr, V5.Step.idealBin, hx, hy, bindRead, Option.map_some,
    Option.getD_some, Except.toOption]
  exact ⟨Ref.Epilogue.d32_erealValue _, rebuild_real _⟩

theorem minWord_dat {a b : Value} (ha : Ref.Epilogue.D32 a) (hb : Ref.Epilogue.D32 b) :
    Ref.Epilogue.D32 (minWord a b) := (minWord_rebuild ha hb).1

private theorem classify_of_read_error {v : Value} {e : Fault}
    (h : readEReal .f32 v = some (.error e)) : classify .f32 v = .error e := by
  unfold readEReal at h
  split at h
  · split_ifs at h
    · simp [pure, Except.pure] at h
    · simp only [readEReal.ofDatum] at h
      split at h <;> simp_all [pure, Except.pure]
  · simp only [readEReal.ofDatum] at h
    split at h <;> simp_all [pure, Except.pure]

private theorem classify_nan_of_read {a : Value} {x : FVal} (h : readEReal .f32 a = none)
    (hc : classify .f32 a = .ok x) : x.isNaN = true := by
  unfold readEReal at h
  split at h
  · split_ifs at h
    rw [hc] at h
    cases x <;> simp_all [FVal.isNaN, readEReal.ofDatum]
  · rw [hc] at h
    cases x <;> simp_all [FVal.isNaN, readEReal.ofDatum]

private theorem coreMin_swap (a b : Value)
    (h : readEReal .f32 a = none ∨ readEReal .f32 b = none) :
    (coreMin a b).toOption = (coreMin b a).toOption := by
  rw [coreMin_eval, coreMin_eval]
  rcases ha : classify .f32 a with f | x <;> rcases hb : classify .f32 b with f' | y <;>
    simp only [bind, Except.bind, pure, Except.pure, Except.toOption]
  case ok.ok =>
    have hn : x.isNaN = true ∨ y.isNaN = true := by
      rcases h with h | h
      · exact .inl (classify_nan_of_read h ha)
      · exact .inr (classify_nan_of_read h hb)
    cases hx : x.isNaN <;> cases hy : y.isNaN <;> simp_all [FVal.minMax]

private theorem coreMin_error_second (a b : Value) {f : Fault}
    (h : classify .f32 b = .error f) : (coreMin a b).toOption = none := by
  rw [coreMin_eval, h]
  cases classify .f32 a <;> rfl

/-- The native minimum has the same outcome in either order when read as an optional value. -/
theorem minV_swap (a b : Value) : (minV a b).toOption = (minV b a).toOption := by
  unfold minV V5.Step.idealOr V5.Step.idealBin
  rcases ha : readEReal .f32 a with _ | (ea | x) <;>
    rcases hb : readEReal .f32 b with _ | (eb | y) <;>
    simp only [bindRead, Option.map_some, Option.getD_none, Option.getD_some, Except.toOption]
  all_goals first
    | exact coreMin_swap a b (.inl ha)
    | exact coreMin_swap a b (.inr hb)
    | simp only [min_comm _ _]
    | exact (coreMin_error_second b a (classify_of_read_error ha)).symm
    | exact coreMin_error_second a b (classify_of_read_error hb)

end
end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

-- SPDX-License-Identifier: Apache-2.0
module

public import Core.Sync.Matrix

@[expose] public section

/-! # Register values and their bytes for matrix instructions -/

namespace PTX.MatrixValues

noncomputable section

/-- The 32-bit packed register value holding bf16 payloads `lo` (low half) and `hi`. -/
def bf16Pair (lo hi : ℝ) : Value := .pair (.float .bf16 lo) (.float .bf16 hi)

/-- Four bytes of two bf16 payloads rebuild to their packed pair. -/
theorem rebuild_bf16Pair (lo hi : ℝ) :
    rebuild 3 [some (.float .bf16 lo, 0), some (.float .bf16 lo, 1),
      some (.float .bf16 hi, 0), some (.float .bf16 hi, 1)] = .ok (bf16Pair lo hi) := by
  simp [rebuild, rebuild.halves, bf16Pair, Value.bytes, FloatFmt.bytes, Value.toBytes,
    Value.byteAt, intByte, List.range_succ, bind, Except.bind, pure, Except.pure]

private def regStep (L : Launch) (g : Nat) (t : TState) (w : Nat) (acc : List (Option Byte))
    (o : Opnd) : Exec (List (Option Byte)) := do
  let v ← readValue L g t w o
  unless v.bytes = w / 8 do throw .typeMismatch
  pure (acc ++ v.toBytes.map some)

private theorem regStep_ok {L : Launch} {g : Nat} {t : TState} {w : Nat}
    {acc : List (Option Byte)} {o : Opnd} {v : Value}
    (h1 : readValue L g t w o = .ok v) (h2 : v.bytes = w / 8) :
    regStep L g t w acc o = .ok (acc ++ v.toBytes.map some) := by
  simp [regStep, h1, h2, bind, Except.bind, pure, Except.pure]

private theorem regBytes_fold {L : Launch} {g : Nat} {t : TState} {w : Nat} :
    ∀ {os : List Opnd} {vs : List Value} (acc0 : List (Option Byte)),
    List.Forall₂ (fun o v => readValue L g t w o = .ok v ∧ v.bytes = w / 8) os vs →
    os.foldlM (regStep L g t w) acc0 = Except.ok (acc0 ++ ((vs.flatMap Value.toBytes).map some))
  | [], _, acc0, h => by
    cases h
    simp [pure, Except.pure]
  | o :: os, _, acc0, h => by
    cases h with
    | cons h1 h2 =>
      rename_i v vs
      rw [List.foldlM_cons, regStep_ok h1.1 h1.2]
      refine (regBytes_fold (acc0 ++ v.toBytes.map some) h2).trans ?_
      simp [List.append_assoc]

/-- Source operands reading as `vs` (each of `w / 8` bytes) contribute their bytes. -/
theorem regBytes_ok {L : Launch} {g : Nat} {t : TState} {w : Nat} {os : List Opnd}
    {vs : List Value}
    (h : List.Forall₂ (fun o v => readValue L g t w o = .ok v ∧ v.bytes = w / 8) os vs) :
    regBytes L g t w os = .ok (((vs.flatMap Value.toBytes).map some)) := by
  have := regBytes_fold (L := L) (g := g) (t := t) [] h
  rw [List.nil_append] at this
  exact this

end

end PTX.MatrixValues

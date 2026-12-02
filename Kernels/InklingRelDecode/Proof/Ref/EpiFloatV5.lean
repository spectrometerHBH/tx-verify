-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.Epilogue
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip

public section

/-! # The floating data steps of the epilogue (`Ref/EpiFloatV5.lean`)

The epilogue moves the row's floating data through selections, packs and unpacks, which only
check byte widths: `D32` and `D64` (`Lib/EpiData5.lean`) are kept by them (`exec_pack`,
`exec_selp`, `exec_move64`, `exec_unpack`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Epilogue
open PTX PTX.V5 PTX.V5.Core PTX.Proof

noncomputable section

theorem D64.bytes {x : Value} (h : D64 x) : x.bytes = 8 := by
  rcases h with ⟨y, rfl⟩ | ⟨lo, hi, rfl, hl, hh⟩
  · rfl
  · simp [Value.bytes, hl.2.1, hh.2.1]

/-- Two words of four bytes that are no slices pack to a 64-bit datum. -/
theorem join_d64 {x y : Value} (hx : D32 x ∨ ∃ a, x = .bits 32 a)
    (hy : D32 y ∨ ∃ b, y = .bits 32 b) (hxy : (∃ a, x = .bits 32 a) ↔ ∃ b, y = .bits 32 b) :
    D64 (joinValue x y) ∨ ∃ z, joinValue x y = .bits 64 z := by
  by_cases hb : ∃ a, x = .bits 32 a
  · obtain ⟨a, rfl⟩ := hb
    obtain ⟨b, rfl⟩ := hxy.mp ⟨a, rfl⟩
    exact .inr ⟨a ||| b <<< 32, by simp [joinValue]⟩
  · have hy' : ¬ ∃ b, y = .bits 32 b := fun h => hb (hxy.mpr h)
    have hx' := hx.resolve_right hb
    have hy'' := hy.resolve_right hy'
    refine .inl (.inr ⟨x, y, ?_, hx', hy''⟩)
    unfold joinValue
    split
    · exact absurd rfl (hx'.2.2 _ _ _)
    · rename_i w a w' b
      have h4 : w / 8 = 4 := by simpa [Value.bytes] using hx'.2.1
      split_ifs with hc
      · exact absurd ⟨a, by rw [show w = 32 by omega]⟩ hb
      · rfl
    · rfl

/-- The halves of a 64-bit datum have four bytes. -/
theorem split_bytes {x : Value} (h : D64 x) :
    (splitValue 64 x).1.bytes = 4 ∧ (splitValue 64 x).2.bytes = 4 := by
  rcases h with ⟨y, rfl⟩ | ⟨lo, hi, rfl, hl, hh⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨hl.2.1, hh.2.1⟩

/-! ## The byte-checked moves -/

variable {L : Launch} {g : Nat}

/-- The 64-bit pack `mov.b64 d, {a, b}` of two four-byte registers. -/
theorem exec_pack {t : TState} {m : MoveInstr} {d a b : Nat} {x y : Value}
    (hr : m.rule = some .threadMove) (hk : m.kind = .pack) (hd : m.dsts = [some d])
    (hs : m.srcs = [.reg a, .reg b]) (hw : m.ty.width = 64) (ha : t.regs a = some x)
    (hb : t.regs b = some y) (hx : x.bytes = 4) (hy : y.bytes = 4) :
    execLocal L g t (.move m) = .ok (PTX.next (setReg t d (joinValue x y))) := by
  simp [execLocal, Op.rule, hr, execMove, hk, hd, hs, hw, readValue, readReg, ha, hb, hx, hy,
    bind, Except.bind, pure, Except.pure]

/-- The 64-bit unpack `mov.b64 {lo, hi}, a` of a 64-bit datum. -/
theorem exec_unpack {t : TState} {m : MoveInstr} {lo hi a : Nat} {x : Value}
    (hr : m.rule = some .threadMove) (hk : m.kind = .unpack) (hd : m.dsts = [some lo, some hi])
    (hs : m.srcs = [.reg a]) (hw : m.ty.width = 64) (ha : t.regs a = some x) (hx : D64 x) :
    execLocal L g t (.move m) =
      .ok (PTX.next (setReg (setReg t lo (splitValue 64 x).1) hi (splitValue 64 x).2)) := by
  obtain ⟨h1, h2⟩ := split_bytes hx
  simp [execLocal, Op.rule, hr, execMove, hk, hd, hs, hw, readValue, readReg, ha, hx.bytes, h1,
    h2, bind, Except.bind, pure, Except.pure]

/-- The 64-bit copy `mov.b64 d, a` of a register of eight bytes. -/
theorem exec_move64 {t : TState} {m : MoveInstr} {d a : Nat} {x : Value}
    (hr : m.rule = some .threadMove) (hk : m.kind = .scalar) (hd : m.dsts = [some d])
    (hs : m.srcs = [.reg a]) (hty : m.ty = .int .b 64) (ha : t.regs a = some x)
    (hx : x.bytes = 8) :
    execLocal L g t (.move m) = .ok (PTX.next (setReg t d x)) := by
  simp [execLocal, Op.rule, hr, execMove, hk, hd, hs, hty, readValue, readReg, ha, hx,
    DType.width, bind, Except.bind, pure, Except.pure]

/-- The 32-bit selection `selp d, a, b, p` of an operand of four bytes. -/
theorem exec_selp {t : TState} {i : IntInstr} {d p : Nat} {a b : Opnd} {pick : Bool} {v : Value}
    (hr : i.rule = some .threadMove) (hk : i.op = .selp) (hd : i.dsts = [some d])
    (hs : i.srcs = [a, b, .reg p]) (hw : i.ty.width = 32) (hp : t.regs p = some (.pred pick))
    (hv : readValue L g t 32 (if pick then a else b) = .ok v) (hb : v.bytes = 4) :
    execLocal L g t (.int i) = .ok (PTX.next (setReg t d v)) := by
  simp [execLocal, Op.rule, hr, execMove, hk, hd, hs, hw, readReg, hp, hv, hb, bind,
    Except.bind, pure, Except.pure]


end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Epilogue

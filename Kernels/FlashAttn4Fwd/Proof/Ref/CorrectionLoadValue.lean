-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.Correction
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases

public section

/-! # The value table at the destinations of a load

Destination `p` of each rescale and final load holds value `p` of the chunk `o`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000

private theorem rld_value_c (c : Nat) (L : Launch) (g : Nat) (d : D) (p : Nat) (hp : p < 16)
    (hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) :
    valueOf L g d ((rldRegs c).getD p 0) = d.o.getD p (b32 0) := by
  rcases hc with rfl | rfl | rfl | rfl <;> interval_cases p <;>
    simp only [rldRegs, List.getD_cons_zero, List.getD_cons_succ, valueOf, chunkValues,
      loadValues, PTX.Flow.lookupLit, Option.getD_some]

private theorem rld_value_c2 (c : Nat) (L : Launch) (g : Nat) (d : D) (p : Nat) (hp : p < 16)
    (hc : c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7) :
    valueOf L g d ((rldRegs c).getD p 0) = d.o.getD p (b32 0) := by
  rcases hc with rfl | rfl | rfl | rfl <;> interval_cases p <;>
    simp only [rldRegs, List.getD_cons_zero, List.getD_cons_succ, valueOf, chunkValues,
      loadValues, PTX.Flow.lookupLit, Option.getD_some]

private theorem rld_value_c3 (c : Nat) (L : Launch) (g : Nat) (d : D) (p : Nat) (hp : p < 16)
    (hc : c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11) :
    valueOf L g d ((rldRegs c).getD p 0) = d.o.getD p (b32 0) := by
  rcases hc with rfl | rfl | rfl | rfl <;> interval_cases p <;>
    simp only [rldRegs, List.getD_cons_zero, List.getD_cons_succ, valueOf, chunkValues,
      loadValues, PTX.Flow.lookupLit, Option.getD_some]

private theorem rld_value_c4 (c : Nat) (L : Launch) (g : Nat) (d : D) (p : Nat) (hp : p < 16)
    (hc : c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15) :
    valueOf L g d ((rldRegs c).getD p 0) = d.o.getD p (b32 0) := by
  rcases hc with rfl | rfl | rfl | rfl <;> interval_cases p <;>
    simp only [rldRegs, List.getD_cons_zero, List.getD_cons_succ, valueOf, chunkValues,
      loadValues, PTX.Flow.lookupLit, Option.getD_some]

theorem rld_value (L : Launch) (g : Nat) (d : D) (c : Fin 16) (p : Nat) (hp : p < 16) :
    valueOf L g d ((rldRegs c.val).getD p 0) = d.o.getD p (b32 0) := by
  have hc := c.isLt
  by_cases h1 : c.val < 4
  · exact rld_value_c c.val L g d p hp (by omega)
  · by_cases h2 : c.val < 8
    · exact rld_value_c2 c.val L g d p hp (by omega)
    · by_cases h3 : c.val < 12
      · exact rld_value_c3 c.val L g d p hp (by omega)
      · exact rld_value_c4 c.val L g d p hp (by omega)

private theorem fld_value_c (c : Nat) (L : Launch) (g : Nat) (d : D) (p : Nat) (hp : p < 16)
    (hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) :
    valueOf L g d ((fldRegs c).getD p 0) = d.o.getD p (b32 0) := by
  rcases hc with rfl | rfl | rfl | rfl <;> interval_cases p <;>
    simp only [fldRegs, List.getD_cons_zero, List.getD_cons_succ, valueOf, chunkValues,
      loadValues, PTX.Flow.lookupLit, Option.getD_some]

private theorem fld_value_c2 (c : Nat) (L : Launch) (g : Nat) (d : D) (p : Nat) (hp : p < 16)
    (hc : c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7) :
    valueOf L g d ((fldRegs c).getD p 0) = d.o.getD p (b32 0) := by
  rcases hc with rfl | rfl | rfl | rfl <;> interval_cases p <;>
    simp only [fldRegs, List.getD_cons_zero, List.getD_cons_succ, valueOf, chunkValues,
      loadValues, PTX.Flow.lookupLit, Option.getD_some]

private theorem fld_value_c3 (c : Nat) (L : Launch) (g : Nat) (d : D) (p : Nat) (hp : p < 16)
    (hc : c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11) :
    valueOf L g d ((fldRegs c).getD p 0) = d.o.getD p (b32 0) := by
  rcases hc with rfl | rfl | rfl | rfl <;> interval_cases p <;>
    simp only [fldRegs, List.getD_cons_zero, List.getD_cons_succ, valueOf, chunkValues,
      loadValues, PTX.Flow.lookupLit, Option.getD_some]

private theorem fld_value_c4 (c : Nat) (L : Launch) (g : Nat) (d : D) (p : Nat) (hp : p < 16)
    (hc : c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15) :
    valueOf L g d ((fldRegs c).getD p 0) = d.o.getD p (b32 0) := by
  rcases hc with rfl | rfl | rfl | rfl <;> interval_cases p <;>
    simp only [fldRegs, List.getD_cons_zero, List.getD_cons_succ, valueOf, chunkValues,
      loadValues, PTX.Flow.lookupLit, Option.getD_some]

theorem fld_value (L : Launch) (g : Nat) (d : D) (c : Fin 16) (p : Nat) (hp : p < 16) :
    valueOf L g d ((fldRegs c.val).getD p 0) = d.o.getD p (b32 0) := by
  have hc := c.isLt
  by_cases h1 : c.val < 4
  · exact fld_value_c c.val L g d p hp (by omega)
  · by_cases h2 : c.val < 8
    · exact fld_value_c2 c.val L g d p hp (by omega)
    · by_cases h3 : c.val < 12
      · exact fld_value_c3 c.val L g d p hp (by omega)
      · exact fld_value_c4 c.val L g d p hp (by omega)

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction

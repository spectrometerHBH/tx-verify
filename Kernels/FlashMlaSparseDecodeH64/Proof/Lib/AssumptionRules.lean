-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Assumptions

public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

/-- The assumptions every machine is evaluated under. -/
noncomputable abbrev asms : List Assumption := Assumptions.all

/-- No assumption takes a segment at any state. -/
theorem asms_segment_free (L : Launch) (g : Nat) (t : TState) :
    ∀ a ∈ asms, a.segmentRule L g t = none := by
  intro a ha
  simp only [asms, Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- No assumption reads a branch. -/
theorem bra_rule {target : Nat} {uni : Bool} (t : TState) (a : Assumption)
    (ha : a ∈ Assumptions.all) : a.localRule L g t (.bra target uni) = none := by
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | (simp only [Assumptions.sharedBits, Assumptions.deadPackRule,
        Assumptions.peerPackRule_bra]; split <;> rfl)
    | (simp only [Assumptions.paramPointers]; split <;> simp only [ite_self])

namespace SinkScale

noncomputable section

abbrev factorWord : Value := .bits 32 1069066811

/-- The ideal-real product used for the sink bias. -/
@[expose]
def ideal (v : Value) : Option (Exec Value) :=
  Assumption.bindRead (Assumption.readEReal .f32 v) fun x =>
    Assumption.bindRead (Assumption.readEReal .f32 factorWord) fun y =>
      (Assumption.mulEReal x y).map fun z => .ok (Assumption.erealValue .f32 z)

/-- The single-lane IEEE outcome when the ideal rule declines. -/
@[expose]
def core (v : Value) : Exec Value := do
  let x ← classify .f32 v
  let y ← classify .f32 factorWord
  let f : FloatInstr := { op := .mul, ty := ⟨.f32, 1⟩, ftz := true, dsts := [], srcs := [] }
  let some z := f.ieee [x, y] | throw .noRule
  pure (z.toValue .f32)

@[expose]
def outcome (v : Value) : Exec Value := (ideal v).getD (core v)

@[expose]
def word (v : Value) : Value := (outcome v).toOption.getD (.bits 32 0)

theorem outcome_eq_product {v : Value} {x y z : EReal}
    (hv : Assumption.readEReal .f32 v = some (.ok x))
    (hy : Assumption.readEReal .f32 factorWord = some (.ok y))
    (hxy : Assumption.mulEReal x y = some z) :
    outcome v = .ok (Assumption.erealValue .f32 z) := by
  unfold outcome ideal
  rw [hv, hy]
  change ((Assumption.mulEReal x y).map (fun r => .ok (Assumption.erealValue .f32 r))).getD
    (core v) = _
  rw [hxy]
  rfl

end
end SinkScale

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

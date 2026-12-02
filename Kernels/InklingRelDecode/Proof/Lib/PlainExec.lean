-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Assumptions
public import Lemmas.V5.Core.Exec

/-! # Local instructions with no kernel assumption rule -/

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Prologue
open PTX PTX.V5 PTX.V5.Core

/-- The operations without an assumption rule: everything but floating arithmetic and floating
conversions. -/
@[expose] def plainOp : Op → Bool
  | .float _ => false
  | .cvt c => match c.dst, c.src with
    | .int _ _, .int _ _ => true
    | _, _ => false
  | _ => true

theorem segFree_all {L : Launch} {g : Nat} {t : TState}
    (hpc : Assumptions.emuSites.contains t.pc = false) :
    ∀ a ∈ Assumptions.all, a.segmentRule L g t = none := by
  intro a ha
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | (have hn : t.pc ∉ Assumptions.emuSites := by simpa using hpc
       simp [Assumptions.swExp2, hn])

theorem localRule_all {L : Launch} {g : Nat} {t : TState} {op : Op}
    (hop : plainOp op = true) : ∀ a ∈ Assumptions.all, a.localRule L g t op = none := by
  have h1 : Assumption.FloatForm.ofOp op = none := by
    cases op with
    | cvt c =>
      obtain ⟨dst, src⟩ := c
      cases dst <;> cases src <;>
        simp_all [plainOp, Assumption.FloatForm.ofOp, CvtInstr.widenF16?, CvtInstr.packF16?]
    | _ => simp_all [plainOp, Assumption.FloatForm.ofOp]
  have h2 : Assumption.ApproxForm.ofOp op = none := by
    cases op <;> simp_all [plainOp, Assumption.ApproxForm.ofOp]
  intro a ha
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [Assumptions.idealArith, Assumption.idealReal, h1]
  · simp [Assumptions.approx, Assumption.approxExact, h2]
  · rfl
  · simp only [Assumptions.lg2Exact]; split_ifs
    · cases op <;> simp_all [plainOp]
    · rfl
  · simp only [Assumptions.divFullExact]; split_ifs
    · cases op <;> simp_all [plainOp]
    · rfl
  · simp only [Assumptions.negExact]; split_ifs
    · cases op <;> simp_all [plainOp]
    · rfl
  · simp only [Assumptions.bf16Exact]
    cases op with
    | cvt c =>
      obtain ⟨dst, src⟩ := c
      cases dst <;> cases src <;> simp_all [plainOp]
    | _ => simp_all [plainOp]
  all_goals rfl

/-- A plain local instruction runs by Core's rule. -/
@[expose] def plainAt (pc : Nat) (ins : Instr) : Bool :=
  !(Assumptions.emuSites.contains pc) && plainOp ins.op

theorem execLocalA_plain {L : Launch} {g : Nat} {t : TState} {op : Op}
    (hpc : Assumptions.emuSites.contains t.pc = false) (hop : plainOp op = true) :
    execLocalA Assumptions.all L g t op = execLocal L g t op :=
  Core.execLocalA_of_noSeg_noRule (segFree_all hpc) (localRule_all hop)

end PTX.Kernels.InklingRelDecode.Proof.Ref.Prologue

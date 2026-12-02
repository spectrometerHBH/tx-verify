-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5RulesCD

/-! ## Ref.SoftmaxStrictV5RulesE -/

section

public section

/-! # The scan of the softmax's instructions against the transfer shapes (pure V5)

`scanIns pc ins`: an instruction with a transfer (`ruleAt`) is at a software `exp2` site, is the
instruction of its single reading at pcs 600, 807 and 2562, or is at `fpackPcs`, has a transfer
of 64-bit data (`p64Rule`) or one of the shapes of `RulesC`/`RulesD` (`shapeB`); one without a
transfer is at none of the first four pcs and no bf16 conversion (`bfFree`). `scan_ok` checks
every instruction of the domain (`scanIns_of`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict
open PTX PTX.Assumption PTX.V5.Cert PTX.V5.Core

noncomputable section

/-! ## The shapes -/

/-- The instructions of the transfers outside the special pcs. -/
@[expose] def shapeB : Instr → Bool
  | ⟨none, .float f⟩ =>
    match f.dsts, f.srcs with
    | [some d], [a, b] =>
      ((f == decl1F .add d a b || f == decl1F .sub d a b || f == decl1F .mul d a b) &&
        okOpnd a && okOpnd b) ||
      (match a, b with
        | .reg a, .reg b => f == decl2F d a b
        | _, _ => false)
    | [some d], [.reg a] => f == ex2F d a
    | _, _ => false
  | ⟨none, .cvt c⟩ =>
    match c.srcs with
    | [.reg a, .reg b] => c == bf16PackInstr c.d a b
    | [.reg a] => c == bf16Widen c.d (.reg a)
    | _ => false
  | ⟨none, .move m⟩ =>
    match m.dsts, m.srcs with
    | [some lo, some hj], [.reg a] => m == unpack32 lo hj a
    | [some d], [.reg a, .reg b] => m == pack32 d a b
    | _, _ => false
  | _ => false

/-- The instruction is the unguarded floating instruction `f`. -/
@[expose] def isF (ins : Instr) (f : FloatInstr) : Bool :=
  match ins with
  | ⟨none, .float f'⟩ => f' == f
  | _ => false

theorem isF_eq {ins : Instr} {f : FloatInstr} (h : isF ins f = true) : ins = ⟨none, .float f⟩ := by
  unfold isF at h
  split at h
  · rw [beq_iff_eq.mp h]
  · cases h

/-- The check of one instruction of the domain. -/
@[expose] def scanIns (pc : Nat) (ins : Instr) : Bool :=
  match ruleAt pc ins.op with
  | none => !Assumptions.emuSites.contains pc && pc != 600 && pc != 807 && pc != 2562 &&
      bfFree ins.op
  | some _ =>
    if Assumptions.emuSites.contains pc then true
    else if pc == 600 then isF ins div600
    else if pc == 807 then isF ins neg807
    else if pc == 2562 then isF ins (lg2F 1759 1915)
    else fpackPcs.contains pc || (p64Rule (shAt · pc) ins.op).isSome || shapeB ins

/-- The check of the code from position `pc` on. -/
@[expose] def scanFrom : Nat → List Instr → Bool
  | _, [] => true
  | pc, ins :: rest => (!inDom pc || scanIns pc ins) && (Nat.blt 2565 pc || scanFrom (pc + 1) rest)

set_option maxRecDepth 100000 in
theorem scan_ok : scanFrom 574 (kernel.code.drop 574) = true := by decide +kernel

private theorem scanFrom_at : ∀ {pc : Nat} {l : List Instr}, scanFrom pc l = true →
    ∀ (k : Nat) (ins : Instr), l[k]? = some ins → inDom (pc + k) = true → pc + k ≤ 2565 →
      scanIns (pc + k) ins = true
  | _, [], _, _, _, h, _, _ => by simp at h
  | pc, i :: l, h, k, ins, hk, hd, hle => by
    simp only [scanFrom, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true, Nat.blt_eq] at h
    obtain ⟨h1, h2⟩ := h
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      rw [Nat.add_zero] at hd ⊢
      rcases h1 with h1 | h1
      · rw [h1] at hd; cases hd
      · exact h1
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      rcases h2 with h2 | h2
      · omega
      · have := scanFrom_at h2 k ins hk
          (by rw [show pc + 1 + k = pc + (k + 1) by omega]; exact hd) (by omega)
        rwa [show pc + 1 + k = pc + (k + 1) by omega] at this

/-- The positions of the domain. -/
theorem inDom_range {pc : Nat} (hd : inDom pc = true) :
    (574 ≤ pc ∧ pc < 2331) ∨ (2560 ≤ pc ∧ pc ≤ 2565) := by
  simp only [inDom, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at hd
  omega

/-- **Every instruction of the domain passes the scan.** -/
theorem scanIns_of {pc : Nat} {ins : Instr} (hc : kernel.code[pc]? = some ins)
    (hd : inDom pc = true) : scanIns pc ins = true := by
  have h1 : 574 ≤ pc ∧ pc ≤ 2565 := by have := inDom_range hd; omega
  have he : 574 + (pc - 574) = pc := by omega
  have hk : (kernel.code.drop 574)[pc - 574]? = some ins := by
    rw [List.getElem?_drop, he]; exact hc
  have := scanFrom_at scan_ok (pc - 574) ins hk (by rw [he]; exact hd) (by omega)
  rwa [he] at this

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict

end
end

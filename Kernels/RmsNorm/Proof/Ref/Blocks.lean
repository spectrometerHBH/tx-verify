-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.RmsNorm.Proof.Ref.Pieces

public section

/-! # Framed existential block combinators (`Ref/Blocks.lean`)

Wraps the primitives in `Ref/Pieces` with opaque existential output states `t'` and explicit
write-set frames `∀ r, r ∉ ws → t'.regs r = t.regs r`, plus `holds_frame` to preserve live
register tables in one `by decide` check without building deep `setReg` terms. -/

namespace PTX.Kernels.RmsNorm.Proof.Ref
open PTX PTX.Proof PTX.V5.Core PTX.V5.Cert
open PTX.V5.Domain (cvtPairE cvtPairInstr cvtPairV)
open PTX.Kernels.RmsNorm.Proof

noncomputable section

local notation "Prod" => [Assumptions.idealArith, Assumptions.exactApprox]

variable {L : Launch} {g : Nat}

theorem holds_frame {R R' : Nat → Option Value} {xs : List (Nat × Value)} {ws : List Nat}
    (h : Holds R xs) (hfr : ∀ r, r ∉ ws → R' r = R r)
    (hdisj : (xs.all fun p => !ws.contains p.1) = true) : Holds R' xs := by
  induction xs with
  | nil => trivial
  | cons p xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hdisj
    have hnm : p.1 ∉ ws := by
      intro hm
      have : ws.contains p.1 = true := List.elem_eq_true_of_mem hm
      rw [hdisj.1] at this; cases this
    exact ⟨(hfr p.1 hnm).trans h.1, ih h.2 hdisj.2⟩

theorem frame_trans {R0 R1 R2 : Nat → Option Value} {ws1 ws2 : List Nat}
    (h1 : ∀ r, r ∉ ws1 → R1 r = R0 r) (h2 : ∀ r, r ∉ ws2 → R2 r = R1 r) :
    ∀ r, r ∉ ws1 ++ ws2 → R2 r = R0 r := by
  intro r hr
  simp only [List.mem_append, not_or] at hr
  exact (h2 r hr.2).trans (h1 r hr.1)

/-- Framed 3-instruction `unpack32 + widen + widen`. -/
theorem block_unpack_widen2 {t : TState} {pc lo hi w d0 d1 : Nat} {vw : Value}
    (hpc : t.pc = pc) (hf : t.fault = none) (hw : t.regs w = some vw)
    (hc0 : kernel.code[pc]? = some (Instr.mk none
      (.move ⟨.unpack, .int .b 32, [some lo, some hi], [.reg w]⟩)))
    (hc1 : kernel.code[pc + 1]? = some (Instr.mk none (.cvt (widenC d0 (.reg lo)))))
    (hc2 : kernel.code[pc + 2]? = some (Instr.mk none (.cvt (widenC d1 (.reg hi)))))
    (hne0 : lo ≠ hi) (hne1 : d0 ≠ hi) (hne2 : d0 ≠ d1) :
    ∃ t', RunD L g t t'
        (((unpackE 32 vw).toBool = true ∧ (widenE (splitValue 32 vw).1).toBool = true) ∧
          (widenE (splitValue 32 vw).2).toBool = true) ∧
      t'.pc = pc + 3 ∧ t'.sub = t.sub ∧ t'.acc = t.acc ∧ t'.fault = none ∧
      t'.regs d0 = some (okVal (b32 0) (widenE (splitValue 32 vw).1)) ∧
      t'.regs d1 = some (okVal (b32 0) (widenE (splitValue 32 vw).2)) ∧
      ∀ r, r ∉ [lo, hi, d0, d1] → t'.regs r = t.regs r := by
  refine ⟨_, run_unpack_widen2 hpc hf hw hc0 hc1 hc2 hne0 hne1,
    by simp [PTX.next, setReg, hpc, Nat.add_assoc],
    by simp [PTX.next, setReg], by simp [PTX.next, setReg], by simp [PTX.next, setReg, hf],
    by simp [PTX.next, setReg, Function.update_of_ne hne2],
    by simp [PTX.next, setReg], ?_⟩
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [PTX.next, setReg, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
    Function.update_of_ne hr.2.2.1, Function.update_of_ne hr.2.2.2]

/-- Framed 2-instruction `fma(0f0) + mov`. -/
theorem block_fma_imm_mov {t : TState} {pc dd a mv : Nat} {va : Value}
    (hpc : t.pc = pc) (hf : t.fault = none) (ha : t.regs a = some va) (hba : va.bytes = 4)
    (hc0 : kernel.code[pc]? = some (Instr.mk none
      (.float { fmaI .rn true with dsts := [some dd], srcs := [.reg a, .reg a, .f32imm 0] })))
    (hc1 : kernel.code[pc + 1]? = some (Instr.mk none
      (.move ⟨.scalar, .int .b 32, [some mv], [.reg a]⟩)))
    (hne : dd ≠ a) (hne2 : dd ≠ mv) :
    ∃ t', RunD L g t t' ((floatE (fmaI .rn true) [va, va, z0]).toBool = true) ∧
      t'.pc = pc + 2 ∧ t'.sub = t.sub ∧ t'.acc = t.acc ∧ t'.fault = none ∧
      t'.regs dd = some (fmaV va z0) ∧ t'.regs mv = some va ∧
      ∀ r, r ∉ [dd, mv] → t'.regs r = t.regs r := by
  refine ⟨_, run_fma_imm_mov hpc hf ha hba hc0 hc1 hne,
    by simp [PTX.next, setReg, hpc, Nat.add_assoc],
    by simp [PTX.next, setReg], by simp [PTX.next, setReg], by simp [PTX.next, setReg, hf],
    by simp [PTX.next, setReg, Function.update_of_ne hne2],
    by simp [PTX.next, setReg], ?_⟩
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [PTX.next, setReg, Function.update_of_ne hr.1, Function.update_of_ne hr.2]

/-- Framed 2-instruction `fma + mov`. -/
theorem block_fma_mov {t : TState} {pc dd a c mv : Nat} {va vc : Value}
    (hpc : t.pc = pc) (hf : t.fault = none) (ha : t.regs a = some va) (hba : va.bytes = 4)
    (hrc : t.regs c = some vc)
    (hc0 : kernel.code[pc]? = some (Instr.mk none
      (.float { fmaI .rn true with dsts := [some dd], srcs := [.reg a, .reg a, .reg c] })))
    (hc1 : kernel.code[pc + 1]? = some (Instr.mk none
      (.move ⟨.scalar, .int .b 32, [some mv], [.reg a]⟩)))
    (hne : dd ≠ a) (hne2 : dd ≠ mv) :
    ∃ t', RunD L g t t' ((floatE (fmaI .rn true) [va, va, vc]).toBool = true) ∧
      t'.pc = pc + 2 ∧ t'.sub = t.sub ∧ t'.acc = t.acc ∧ t'.fault = none ∧
      t'.regs dd = some (fmaV va vc) ∧ t'.regs mv = some va ∧
      ∀ r, r ∉ [dd, mv] → t'.regs r = t.regs r := by
  refine ⟨_, run_fma_mov hpc hf ha hba hrc hc0 hc1 hne,
    by simp [PTX.next, setReg, hpc, Nat.add_assoc],
    by simp [PTX.next, setReg], by simp [PTX.next, setReg], by simp [PTX.next, setReg, hf],
    by simp [PTX.next, setReg, Function.update_of_ne hne2],
    by simp [PTX.next, setReg], ?_⟩
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [PTX.next, setReg, Function.update_of_ne hr.1, Function.update_of_ne hr.2]

/-- Framed 5-instruction `pack + mul2 + unpack64 + mov + mov`. -/
theorem block_pack_mul_unpack {t : TState} {pc p a b q c u0 u1 m0 m1 : Nat} {va vb vc : Value}
    (hpc : t.pc = pc) (hf : t.fault = none)
    (ha : t.regs a = some va) (hb : t.regs b = some vb) (hrc : t.regs c = some vc)
    (hc0 : kernel.code[pc]? = some (Instr.mk none
      (.move ⟨.pack, .int .b 64, [some p], [.reg a, .reg b]⟩)))
    (hc1 : kernel.code[pc + 1]? = some (Instr.mk none
      (.float { mul2I .rz true with dsts := [some q], srcs := [.reg p, .reg c] })))
    (hc2 : kernel.code[pc + 2]? = some (Instr.mk none
      (.move ⟨.unpack, .int .b 64, [some u0, some u1], [.reg q]⟩)))
    (hc3 : kernel.code[pc + 3]? = some (Instr.mk none
      (.move ⟨.scalar, .int .b 32, [some m0], [.reg u0]⟩)))
    (hc4 : kernel.code[pc + 4]? = some (Instr.mk none
      (.move ⟨.scalar, .int .b 32, [some m1], [.reg u1]⟩)))
    (hnp : p ≠ c) (hnu : u0 ≠ u1) (hnm : m0 ≠ u1) (hnm2 : m0 ≠ m1) :
    ∃ t', RunD L g t t'
        ((packE va vb).toBool = true ∧
          (floatE (mul2I .rz true) [joinValue va vb, vc]).toBool = true) ∧
      t'.pc = pc + 5 ∧ t'.sub = t.sub ∧ t'.acc = t.acc ∧ t'.fault = none ∧
      t'.regs m0 = some (splitValue 64 (mulV (joinValue va vb) vc)).1 ∧
      t'.regs m1 = some (splitValue 64 (mulV (joinValue va vb) vc)).2 ∧
      ∀ r, r ∉ [p, q, u0, u1, m0, m1] → t'.regs r = t.regs r := by
  refine ⟨_, run_pack_mul_unpack hpc hf ha hb hrc hc0 hc1 hc2 hc3 hc4 hnp hnu hnm,
    by simp [PTX.next, setReg, hpc, Nat.add_assoc],
    by simp [PTX.next, setReg], by simp [PTX.next, setReg], by simp [PTX.next, setReg, hf],
    by simp [PTX.next, setReg, Function.update_of_ne hnm2],
    by simp [PTX.next, setReg], ?_⟩
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [PTX.next, setReg, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
    Function.update_of_ne hr.2.2.1, Function.update_of_ne hr.2.2.2.1,
    Function.update_of_ne hr.2.2.2.2.1, Function.update_of_ne hr.2.2.2.2.2]

/-- Framed 6-instruction `pack + pack + mul2 + unpack64 + mov + mov`. -/
theorem block_pack2_mul_unpack {t : TState} {pc p1 a b p2 c d q u0 u1 m0 m1 : Nat}
    {va vb vc vd : Value}
    (hpc : t.pc = pc) (hf : t.fault = none)
    (ha : t.regs a = some va) (hb : t.regs b = some vb)
    (hrc : t.regs c = some vc) (hrd : t.regs d = some vd)
    (hba : va.bytes = 4) (hbb : vb.bytes = 4) (hbc : vc.bytes = 4) (hbd : vd.bytes = 4)
    (hc0 : kernel.code[pc]? = some (Instr.mk none
      (.move ⟨.pack, .int .b 64, [some p1], [.reg a, .reg b]⟩)))
    (hc1 : kernel.code[pc + 1]? = some (Instr.mk none
      (.move ⟨.pack, .int .b 64, [some p2], [.reg c, .reg d]⟩)))
    (hc2 : kernel.code[pc + 2]? = some (Instr.mk none
      (.float { mul2I .rz true with dsts := [some q], srcs := [.reg p1, .reg p2] })))
    (hc3 : kernel.code[pc + 3]? = some (Instr.mk none
      (.move ⟨.unpack, .int .b 64, [some u0, some u1], [.reg q]⟩)))
    (hc4 : kernel.code[pc + 4]? = some (Instr.mk none
      (.move ⟨.scalar, .int .b 32, [some m0], [.reg u0]⟩)))
    (hc5 : kernel.code[pc + 5]? = some (Instr.mk none
      (.move ⟨.scalar, .int .b 32, [some m1], [.reg u1]⟩)))
    (hn1c : p1 ≠ c) (hn1d : p1 ≠ d) (hn12 : p1 ≠ p2)
    (hnu : u0 ≠ u1) (hnm : m0 ≠ u1) (hnm2 : m0 ≠ m1) :
    ∃ t', RunD L g t t'
        ((floatE (mul2I .rz true) [joinValue va vb, joinValue vc vd]).toBool = true) ∧
      t'.pc = pc + 6 ∧ t'.sub = t.sub ∧ t'.acc = t.acc ∧ t'.fault = none ∧
      t'.regs m0 = some (splitValue 64 (mulV (joinValue va vb) (joinValue vc vd))).1 ∧
      t'.regs m1 = some (splitValue 64 (mulV (joinValue va vb) (joinValue vc vd))).2 ∧
      ∀ r, r ∉ [p1, p2, q, u0, u1, m0, m1] → t'.regs r = t.regs r := by
  refine ⟨_, run_pack2_mul_unpack hpc hf ha hb hrc hrd hba hbb hbc hbd
      hc0 hc1 hc2 hc3 hc4 hc5 hn1c hn1d hn12 hnu hnm,
    by simp [PTX.next, setReg, hpc, Nat.add_assoc],
    by simp [PTX.next, setReg], by simp [PTX.next, setReg], by simp [PTX.next, setReg, hf],
    by simp [PTX.next, setReg, Function.update_of_ne hnm2],
    by simp [PTX.next, setReg], ?_⟩
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [PTX.next, setReg, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
    Function.update_of_ne hr.2.2.1, Function.update_of_ne hr.2.2.2.1,
    Function.update_of_ne hr.2.2.2.2.1, Function.update_of_ne hr.2.2.2.2.2.1,
    Function.update_of_ne hr.2.2.2.2.2.2]

/-- Framed 1-instruction `cvt.rn.f16x2.f32`. -/
theorem block_cvtPair {t : TState} {pc dd a b : Nat} {va vb : Value}
    (hpc : t.pc = pc) (hf : t.fault = none)
    (ha : t.regs a = some va) (hb : t.regs b = some vb)
    (hc0 : kernel.code[pc]? = some (Instr.mk none (.cvt (cvtPairInstr dd a b)))) :
    ∃ t', RunD L g t t' ((cvtPairE va vb).toBool = true) ∧
      t'.pc = pc + 1 ∧ t'.sub = t.sub ∧ t'.acc = t.acc ∧ t'.fault = none ∧
      t'.regs dd = some (cvtPairV va vb) ∧
      ∀ r, r ≠ dd → t'.regs r = t.regs r :=
  ⟨_, stepD_cvtPair (hpc ▸ hc0) hf ha hb,
    by simp [PTX.next, setReg, hpc], by simp [PTX.next, setReg], by simp [PTX.next, setReg],
    by simp [PTX.next, setReg, hf], by simp [PTX.next, setReg],
    fun _ hr => by simp [PTX.next, setReg, Function.update_of_ne hr]⟩

end
end PTX.Kernels.RmsNorm.Proof.Ref

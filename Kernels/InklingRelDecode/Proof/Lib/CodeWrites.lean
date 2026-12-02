-- SPDX-License-Identifier: Apache-2.0
module

public import Core.Source.Instr

/-! # Checks of register writes in contiguous code intervals -/

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

/-- Scan the code once to check that the interval preserves every register in `regs`. -/
@[expose] def writesOutside (K : Kernel) (writes : Op → List Nat) (regs : List Nat)
    (start len : Nat) : Bool :=
  ((K.code.drop start).take len).all fun ins =>
    (writes ins.op).all fun r => !regs.contains r

theorem not_mem_writes {K : Kernel} {writes : Op → List Nat} {regs : List Nat}
    {lo len r : Nat} (h : writesOutside K writes regs lo len = true)
    (hcode : lo + len ≤ K.code.length) (hr : r ∈ regs) :
    r ∉ (List.range' lo len).flatMap fun pc => writes (K.code[pc]?.getD ⟨none, .ret⟩).op := by
  intro hw
  obtain ⟨pc, hpc, hrw⟩ := List.mem_flatMap.mp hw
  obtain ⟨hl, hh⟩ := List.mem_range'_1.mp hpc
  have hp : pc < K.code.length := Nat.lt_of_lt_of_le hh hcode
  have hins : K.code[pc]?.getD ⟨none, .ret⟩ ∈ (K.code.drop lo).take len := by
    apply List.mem_of_getElem? (i := pc - lo)
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_of_le hl]
    simp only [List.getElem?_eq_getElem hp, Option.getD_some]
  have hn := List.all_eq_true.mp (List.all_eq_true.mp h _ hins) r hrw
  have hin : regs.contains r = true := List.contains_iff_mem.mpr hr
  simp only [hin, Bool.not_true, Bool.false_eq_true] at hn

end PTX.Kernels.InklingRelDecode.Proof.Lib

-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
import Lemmas.V5.Cert.ShardLookup
import Kernels.InklingRelDecode.Proof.Cert.Shard5
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5Seg

/-! ## Ref.EpiPack -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Epilogue

open PTX PTX.V5.Cert
open PTX.V5.Core (tau_det out_tau)

noncomputable section

/-- The reciprocal and the words returned by the accumulator load. -/
@[expose] def PackInput (r : Nat) : Prop := r = 1761 ∨ (1763 ≤ r ∧ r < 1827)

/-- The 32 accumulator pairs followed by the two copies of the reciprocal. -/
@[expose] def packSources (j : Nat) : Nat × Nat :=
  if j < 32 then (1763 + 2 * j, 1764 + 2 * j) else (1761, 1761)

theorem packSources_input (j : Nat) :
    PackInput (packSources j).1 ∧ PackInput (packSources j).2 := by
  unfold packSources PackInput
  split
  · simp
    omega
  · simp

@[expose] def packValue (V : Nat → Value) (j : Nat) : Value :=
  joinValue (V (packSources j).1) (V (packSources j).2)

private def packOp (j : Nat) : Op :=
  .move ⟨.pack, .int .b 64, [some (2346 + j)], [.reg (packSources j).1, .reg (packSources j).2]⟩

private theorem packFetch (j : Fin 33) :
    kernel.code[2609 + j.val]? = some ⟨none, packOp j.val⟩ :=
  shard_code_fin Cert.Shard5.shardCode_ok
    (pc := fun j : Fin 33 => 2609 + j.val) (ins := fun j => ⟨none, packOp j.val⟩)
    (by kernel_rfl) j

theorem afterLoad_noSegment {pc : Nat} (hp : 2609 ≤ pc) :
    Assumptions.emuSites.contains pc = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [List.contains_iff_mem, Assumptions.emuSites, List.mem_map, List.mem_range] at h
  obtain ⟨i, hi, eq⟩ := h
  omega

private theorem packStep {L : Launch} {g : Nat} {t : TState} {V : Nat → Value}
    {j : Nat} (hj : j < 33) (hp : t.pc = 2609 + j) (hf : t.fault = none)
    (hr : ∀ r, PackInput r → t.regs r = some (V r))
    (hw : ∀ r, PackInput r → (V r).bytes = 4) :
    Tau kernel Assumptions.all L g t (next (setReg t (2346 + j) (packValue V j))) := by
  have hc := packFetch ⟨j, hj⟩
  have he := afterLoad_noSegment (pc := t.pc) (by omega)
  refine out_tau hf (hp ▸ hc) rfl rfl ?_
  rw [Softmax.execLocalA_plain he rfl]
  have ha := (packSources_input j).1
  have hb := (packSources_input j).2
  simp [packOp, packValue, execLocal, Op.rule, MoveInstr.rule, execMove, DType.width, readValue,
    readReg, hr _ ha, hr _ hb, hw _ ha, hw _ hb, bind, Except.bind, pure, Except.pure]

private theorem packPrefix {L : Launch} {g : Nat} {t z : TState} {V : Nat → Value}
    (hp : t.pc = 2609) (hf : t.fault = none)
    (hr : ∀ r, PackInput r → t.regs r = some (V r))
    (hw : ∀ r, PackInput r → (V r).bytes = 4)
    (path : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t z) :
    ∀ n ≤ 33, 2609 + n ≤ z.pc →
      ∃ u, u.pc = 2609 + n ∧ u.fault = none ∧
        (∀ r, PackInput r → u.regs r = some (V r)) ∧
        (∀ j < n, u.regs (2346 + j) = some (packValue V j)) ∧
        Relation.ReflTransGen (Tau kernel Assumptions.all L g) u z := by
  intro n
  induction n with
  | zero =>
    intro _ _
    exact ⟨t, hp, hf, hr, fun j hj => (Nat.not_lt_zero j hj).elim, path⟩
  | succ n ih =>
    intro hn hz
    obtain ⟨u, hpc, hft, hR, hpack, htail⟩ := ih (by omega) (by omega)
    have hs := packStep (L := L) (g := g) (by omega : n < 33) hpc hft hR hw
    rcases Relation.ReflTransGen.cases_head htail with rfl | ⟨w, huw, hwz⟩
    · omega
    · obtain rfl := tau_det huw hs
      refine ⟨_, by simp [next, setReg, hpc, Nat.add_assoc],
        by simpa [next, setReg] using hft, ?_, ?_, hwz⟩
      · intro r h
        have hne : r ≠ 2346 + n := by unfold PackInput at h; omega
        simpa [next, setReg, Function.update_of_ne hne] using hR r h
      · intro j hj
        by_cases h : j = n
        · subst j
          simp [next, setReg]
        · have hne : 2346 + j ≠ 2346 + n := by omega
          simpa [next, setReg, Function.update_of_ne hne] using hpack j (by omega)

/-- Along any local path that reaches the products, the packs have written all 33 pairs. -/
theorem packBefore {L : Launch} {g : Nat} {t z : TState} {V : Nat → Value}
    (hp : t.pc = 2609) (hf : t.fault = none)
    (hr : ∀ r, PackInput r → t.regs r = some (V r))
    (hw : ∀ r, PackInput r → (V r).bytes = 4)
    (path : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t z) (hz : 2642 ≤ z.pc) :
    ∃ u, u.pc = 2642 ∧ u.fault = none ∧
      (∀ j < 33, u.regs (2346 + j) = some (packValue V j)) ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) u z := by
  obtain ⟨u, hpc, hft, -, hout, htail⟩ := packPrefix hp hf hr hw path 33 le_rfl hz
  exact ⟨u, hpc, hft, hout, htail⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Epilogue

end
end

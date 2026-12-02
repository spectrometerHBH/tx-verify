-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Tactics.KernelRfl
import Kernels.InklingRelDecode.Proof.Cert.Shard5
public import Kernels.InklingRelDecode.Proof.Lib.WindowTrace
public import Kernels.InklingRelDecode.Proof.Ref.EpiPack

/-! ## Epilogue.Export.EpiProd -/

section

public section

/-! # The epilogue's packed products

The 33 packs produce pairs of the returned output words and the repeated reciprocal.
The 32 products read those pairs in reverse register order. Their instruction families
are checked against shard 5. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX.V5.Core (tau_det)
open PTX PTX.V5.Cert PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Core (out_tau tau_det)
open Ref.Epilogue (PackInput packBefore packSources packValue afterLoad_noSegment)

noncomputable section

private def mulInstr (j : Nat) : FloatInstr :=
  { op := .mul, ty := ⟨.f32, 2⟩, dsts := [some (2510 - j)],
    srcs := [.reg 2378, .reg (2377 - j)] }

private def mulOp (j : Nat) : Op := .float (mulInstr j)

private theorem mulCode (j : Fin 32) :
    kernel.code[2642 + j.val]? = some ⟨none, mulOp j.val⟩ :=
  shard_code_fin Cert.Shard5.shardCode_ok
    (pc := fun i : Fin 32 => 2642 + i.val) (ins := fun i => ⟨none, mulOp i.val⟩)
    (by kernel_rfl) j

private theorem fwd_ep : fwdAll 2567 = true := by decide +kernel

private def pairFloat (a b : ℝ) : Value := .pair (.float .f32 a) (.float .f32 b)

private def product (s : ℝ) (o : Nat → ℝ) (m : Nat) : Value :=
  pairFloat (s * o (2 * m)) (s * o (2 * m + 1))

private theorem mulStep {L : Launch} {g : Nat} {u : TState} {j : Nat} (hj : j < 32)
    (hpc : u.pc = 2642 + j) (hf : u.fault = none) {s : ℝ} {o : Nat → ℝ}
    (hs : u.regs 2378 = some (pairFloat s s))
    (ho : u.regs (2377 - j) = some (pairFloat (o (2 * (31 - j))) (o (2 * (31 - j) + 1)))) :
    Tau kernel Assumptions.all L g u (next (setReg u (2510 - j) (product s o (31 - j)))) := by
  refine out_tau hf (hpc ▸ mulCode ⟨j, hj⟩) rfl rfl ?_
  have hi : Assumption.IdealAt Assumptions.all .mulF32x2 L g u := by
    show Assumption.IdealAt (Assumption.idealReal _ _ _ :: _) .mulF32x2 L g u
    refine Assumption.idealAt_head (by decide) ?_
    intro a ha L' g' t hp
    exact Ref.Softmax.segFree_all
      (afterLoad_noSegment (pc := t.pc) (by omega)) a (List.mem_cons_of_mem _ ha)
  apply hi (mulOp j) rfl
  have h := V5.Step.execIdeal_mul2 (L := L) (g := g) (f := mulInstr j) rfl rfl rfl rfl hs ho
  have hmul := V5.Step.idealPair_mul_float s s (o (2 * (31 - j))) (o (2 * (31 - j) + 1))
  change V5.Step.idealPair Assumption.mulEReal (pairFloat s s)
      (pairFloat (o (2 * (31 - j))) (o (2 * (31 - j) + 1))) = some (.ok (product s o (31 - j)))
    at hmul
  rw [hmul] at h
  exact h

private theorem productsBefore {L : Launch} {g : Nat} {t c : TState}
    {s : ℝ} {o : Nat → ℝ} (hpc : t.pc = 2642) (hf : t.fault = none)
    (hs : t.regs 2378 = some (pairFloat s s))
    (hp : ∀ j < 32, t.regs (2346 + j) = some (pairFloat (o (2 * j)) (o (2 * j + 1))))
    (path : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t c) :
    ∀ n ≤ 32, 2642 + n ≤ c.pc →
      ∃ u, u.pc = 2642 + n ∧ u.fault = none ∧ u.regs 2378 = some (pairFloat s s) ∧
        (∀ j < 32, u.regs (2346 + j) = some (pairFloat (o (2 * j)) (o (2 * j + 1)))) ∧
        (∀ j < n, u.regs (2510 - j) = some (product s o (31 - j))) ∧
        Relation.ReflTransGen (Tau kernel Assumptions.all L g) u c := by
  intro n
  induction n with
  | zero =>
    intro _ _
    exact ⟨t, hpc, hf, hs, hp, fun j hj => (Nat.not_lt_zero j hj).elim, path⟩
  | succ n ih =>
    intro hn hpc'
    obtain ⟨u, hpU, hfU, hsU, hpairs, hout, htail⟩ := ih (by omega) (by omega)
    have hm := hpairs (31 - n) (by omega)
    rw [show 2346 + (31 - n) = 2377 - n by omega] at hm
    have hstep := mulStep (L := L) (g := g) (by omega : n < 32) hpU hfU hsU hm
    rcases Relation.ReflTransGen.cases_head htail with rfl | ⟨v, huv, hvc⟩
    · omega
    · obtain rfl := tau_det huv hstep
      refine ⟨next (setReg u (2510 - n) (product s o (31 - n))),
        by simp [next, setReg, hpU, Nat.add_assoc], hfU, ?_, ?_, ?_, hvc⟩
      · have hne : 2378 ≠ 2510 - n := by omega
        simpa [next, setReg, Function.update_of_ne hne] using hsU
      · intro j hj
        have hne : 2346 + j ≠ 2510 - n := by omega
        simpa [next, setReg, Function.update_of_ne hne] using hpairs j hj
      · intro j hj
        by_cases h : j = n
        · subst j
          simp [next, setReg]
        · have hne : 2510 - j ≠ 2510 - n := by omega
          simpa [next, setReg, Function.update_of_ne hne] using hout j (by omega)

/-- At pc 2674 each pair is the product of two accumulator words with the reciprocal. -/
theorem prod_run {L : Launch} {g : Nat} {w c : TState} {s : ℝ} {o : Nat → ℝ}
    (hpc : w.pc = 2609) (hf : w.fault = none) (h61 : w.regs 1761 = some (.float .f32 s))
    (hw : ∀ j < 64, w.regs (1763 + j) = some (.float .f32 (o j)))
    (path : Relation.ReflTransGen (Tau kernel Assumptions.all L g) w c) (hc : c.pc = 2674) :
    ∀ m < 32, c.regs (2479 + m) =
      some (.pair (.float .f32 (s * o (2 * m))) (.float .f32 (s * o (2 * m + 1)))) := by
  let V : Nat → Value := fun r => (w.regs r).getD (.bits 32 0)
  have input : ∀ r, PackInput r → w.regs r = some (V r) ∧ (V r).bytes = 4 := by
    intro r h
    rcases h with rfl | ⟨hr, hlt⟩
    · simp [V, h61, Value.bytes, FloatFmt.bytes]
    · rw [show r = 1763 + (r - 1763) by omega]
      have hr' := hw (r - 1763) (by omega)
      simp [V, hr', Value.bytes, FloatFmt.bytes]
  obtain ⟨t, ht, hft, pairs, htail⟩ := packBefore hpc hf
    (fun r hr => (input r hr).1) (fun r hr => (input r hr).2) path (by omega)
  have hs : t.regs 2378 = some (pairFloat s s) := by
    rw [show (2378 : Nat) = 2346 + 32 by decide, pairs 32 (by decide)]
    simp [packValue, packSources, V, h61, pairFloat, joinValue]
  have hp : ∀ j < 32, t.regs (2346 + j) =
      some (pairFloat (o (2 * j)) (o (2 * j + 1))) := by
    intro j hj
    rw [pairs j (by omega)]
    have a1 := hw (2 * j) (by omega)
    have a2 := hw (2 * j + 1) (by omega)
    rw [show 1763 + (2 * j + 1) = 1764 + 2 * j by omega] at a2
    simp [packValue, packSources, hj, V, a1, a2, pairFloat, joinValue]
  obtain ⟨u, hu, _, _, _, outputs, hc'⟩ :=
    productsBefore ht hft hs hp htail 32 le_rfl (by omega)
  obtain rfl : u = c := tau_same fwd_ep (by omega) hc' (by omega)
  intro m hm
  have h := outputs (31 - m) (by omega)
  rwa [show 2510 - (31 - m) = 2479 + m by omega, show 31 - (31 - m) = m by omega] at h

end
end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

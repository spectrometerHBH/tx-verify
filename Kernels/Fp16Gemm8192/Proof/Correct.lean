-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
public import Kernels.Fp16Gemm8192.Spec
public import Kernels.Fp16Gemm8192.Assumptions
public import Lemmas.Kernel.Goals
import Kernels.Fp16Gemm8192.Proof.SafeFacts
import Kernels.Fp16Gemm8192.Proof.Safety.Memory
import Kernels.Fp16Gemm8192.Proof.Protocol.ClcRing.Tasks
import Kernels.Fp16Gemm8192.Proof.Result
import Kernels.Fp16Gemm8192.Proof.Ref.Facts
import Kernels.Fp16Gemm8192.Proof.Region
import Kernels.Fp16Gemm8192.Proof.Protocol.ClcRing.Observes
import Lemmas.Kernel.Correct
import Kernels.Fp16Gemm8192.Proof.Protocol.Core
import Kernels.Fp16Gemm8192.Proof.Protocol.OutputRing.Values
import Kernels.Fp16Gemm8192.Proof.Protocol.TmemRing.Sources
import Kernels.Fp16Gemm8192.Proof.Safety.TcInstr
import Kernels.Fp16Gemm8192.Proof.Protocol.InputRing.Ring
import Kernels.Fp16Gemm8192.Proof.Protocol.InputRing.Sources
import Lemmas.Hw.Tcgen05.MmaOperandObservations
import Kernels.Fp16Gemm8192.Proof.Support
import Lemmas.Hw.Tcgen05.MmaReadSources
import Kernels.Fp16Gemm8192.Proof.ProgressFacts

public section

section
/-! # The write structure of `ResultGoal`

In a complete execution every byte of `D` has exactly one writer, a consumer's TMA store slot
(`output_writes_of`): from the thread facts (`threadFacts`), the CLC responses (`readerValues`,
`allResponsesAgree`), the global writes (`Safety.Memory.global_writes`), the tiles' coverage
(`ClcRing.outputCover`, without undefined behaviour by `no_ub`) and their distinct slots
(`ClcRing.outputUnique`). With the values those slots write (`OutputValues`), the final memory is
the specified output (`result_goal_of`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof
noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **Every output byte has exactly one writer** in a complete execution. -/
theorem output_writes_of (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hd : Complete L X) : OutputWrites P L X := by
  have ht := threadFacts hpre hX
  have hrw := Region.responseWriters hpre hX ht
  have hv := ClcRing.readerValues hpre hX ht hrw
  have hag := ClcRing.allResponsesAgree hpre hX ht hrw
  exact Result.output_writes hX hd (ClcRing.outputCover hpre hX ht hv hag hd (no_ub hpre hX))
    (ClcRing.outputUnique hpre hX ht hv) (Safety.Memory.global_writes hpre hX ht)

/-- **`ResultGoal` from the output values**: a complete execution whose TMA store slots write their
elements' dot products leaves the specified output. -/
theorem result_goal_of (hpre : Pre P L mem0)
    (hval : ∀ X, Consistent L kernel Prod mem0 X → Complete L X → OutputValues P L X) :
    ResultGoal kernel Prod L mem0 (Post P mem0) := fun X _ hX hd hf =>
  Result.post_of (Safety.Memory.global_writes hpre hX (threadFacts hpre hX))
    (output_writes_of hpre hX hd) (hval X hX hd) hf

end
end PTX.Kernels.Fp16Gemm8192.Proof
end

section
/-! # The values of `ResultGoal`

This file sits at the top of the proof tree, outside the layer order (as `TcLoadFacts.lean` does):
it supplies the value half of `ResultGoal` (`output_values_of`) with the sources of the output's
values, all from the thread facts (`threadFacts`): the staging bytes the TMA stores read
(`OutputRing.staging_value`, over the region layer's staging accessors and the CLC responses'
agreement), the MMA the Tensor Memory loads read (`TmemRing.load_last`), the accumulators' sources
(`Safety.mmaAccSources`) and the MMAs' operand elements (`operand_values`: the copy of each
operand element, `InputRing.pair_copy`, copies its matrix element, `Safety.copy_value`). With the
write structure (`result_goal_of`), `ResultGoal` holds (`result_goal`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **The MMAs' operand elements** (`OperandValues`). -/
private theorem operand_values (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) :
    OperandValues P L X := by
  have ht := threadFacts hpre hX
  have hacc := Region.inputAccessors hpre hX ht
  intro g km pc dst sp acc mask m s jj ops he hσ hs hops isB row kk hrow hkk
  obtain ⟨copy, o, x, y, hobs, ⟨mm, s', jj', lw, bw, jw, pcw, alw, hσ', hs', hget, hσw, hlsite,
    hslot, hjw, hcta, hcnt, hx, hy⟩, hz⟩ :=
    InputRing.pair_copy hpre hX ht hacc ⟨pc, he⟩ isB (m := row * 16 + kk) (by omega)
  rw [hσ] at hσ'
  simp only [Option.some.injEq, Sum.inr.injEq, Prologue.Role.mma.injEq] at hσ'
  subst hσ'
  rw [hs] at hs'
  simp only [Mma.Site.mma.injEq] at hs'
  obtain ⟨rfl, rfl⟩ := hs'
  obtain ⟨gw, kw⟩ := copy
  simp only at hget hσw hcta hcnt
  refine ⟨gw, kw, pcw, alw, o.spec, lw, bw, jw, hget, hσw, hlsite, by omega, hslot, hjw, hcnt, ?_⟩
  -- the two bytes of the element
  have hb : ∀ z, z < 2 → (if isB then ops.b else ops.a)[2 * (row * 16 + kk) + z]? =
      some (some ((Value.float .f16 ((if isB then P.b else P.a) ((o.spec.origin 1).toNat + y)
        ((o.spec.origin 0).toNat + x))).byteAt z)) := by
    intro z hz'
    obtain ⟨l, hbl, hwl, ⟨v, hv⟩, hvis, hord⟩ := hz z hz'
    obtain ⟨observed, hr, hgetb⟩ := hX.tma.2.1.mma_read_exists ⟨pc, he⟩ hops hbl
    obtain ⟨addr, hTI⟩ := (hX.tensor (gw, kw) o hobs).1
    rw [hgetb, mma_read_of_tensor_write hX hr hobs hTI hwl hv hvis hord,
      Safety.copy_value hpre hX ht hobs hget hσw hlsite hz' hv]
    congr 4
    cases isB
    · simp only [Bool.false_eq_true, ↓reduceIte] at hjw ⊢
      simp only [show jw.val < 2 by omega, ↓reduceIte]
    · simp only [↓reduceIte] at hjw ⊢
      simp only [show ¬ jw.val < 2 by omega, ↓reduceIte]
  refine idealMmaElement_of_bytes ?_
  have hl := Safety.take_two (hb 0 (by decide)) (hb 1 (by decide))
  simp only [Nat.add_zero] at hl
  rw [hl, hx, hy, show (row * 16 + kk) % 16 = kk by omega, show (row * 16 + kk) / 16 % 128 =
    row % 128
    by omega]
  simp [Value.toBytes, Value.bytes, FloatFmt.bytes, List.range_succ]

/-- **The output values** (`OutputValues`) of a consistent execution. -/
private theorem output_values_of (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) :
    OutputValues P L X := by
  have ht := threadFacts hpre hX
  have hub : ∀ g j pc f, X.get (g, j) ≠ some ⟨pc, .ub f⟩ :=
    fun g j pc f h => no_ub hpre hX ⟨(g, j), pc, f, h⟩
  have hag := ClcRing.allResponsesAgree hpre hX ht (Region.responseWriters hpre hX ht)
  have hins := Classical.not_not.mp (no_instructionUnsafe hpre hX)
  exact Result.output_values hpre hX ht hub
    (fun h k pc a sp c s x y z o v he hσ hs hx hy hz ho hv =>
      OutputRing.staging_value hpre hX ht hag
        (Region.stagingAccessors hpre hX ht) hub he hσ hs hx hy hz ho hv)
    (fun _ _ _ _ _ _ hld hj => TmemRing.load_last hpre hX ht hins (tmem_live hpre hX) hld hj)
    (Safety.mmaAccSources hpre hX ht (mmaReleased hpre hX)) (operand_values hpre hX) hag
    (TmemRing.tmemWords hX ht) (sync_guarded hpre hX) (load_words hpre hX)

/-- **`ResultGoal`**: a complete execution leaves the specified output. -/
theorem result_goal (hpre : Pre P L mem0) : ResultGoal kernel Prod L mem0 (Post P mem0) :=
  result_goal_of hpre fun _ hX _ => output_values_of hpre hX

end

end PTX.Kernels.Fp16Gemm8192.Proof
end

section
/-! # The kernel's correctness

The four conclusions, each from the launch's precondition alone: no consistent execution is
unsafe (`safe_goal`), every maximal execution is complete (`progress_goal`), consistent executions
have bounded size (`bound_goal`), and a complete execution leaves the specified output
(`result_goal`). Together they are `Correct` (`PTX.correct_of`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof

/-- The launches `Pre` describes are ones the kernel's declarations admit (CORRECT-LAUNCH). -/
theorem valid {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0) :
    L.Valid kernel := by
  refine ⟨Launch.oneDimLaunch_clusterGridValid hpre.oneDimLaunch, fun n h => ?_, fun n h => ?_,
    fun name p v h => ?_⟩
  · have hk : kernel.maxThreads = some 384 := rfl
    rw [hk, Option.some.injEq] at h
    rw [hpre.block, ← h]
  all_goals first
    | (have hk : kernel.reqThreads = none := rfl; rw [hk] at h; cases h)
    | (have hk : kernel.ptrParams = [] := rfl; rw [hk] at h; cases h)

/-- **The kernel is correct** on every launch that satisfies its precondition. -/
theorem correct {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0) :
    Correct kernel Prod L mem0 (Post P mem0) :=
  correct_of (safe_goal hpre) (progress_goal hpre) (bound_goal hpre) (result_goal hpre)

end PTX.Kernels.Fp16Gemm8192.Proof
end

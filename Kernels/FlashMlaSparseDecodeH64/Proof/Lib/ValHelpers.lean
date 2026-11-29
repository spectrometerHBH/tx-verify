-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.W0Value
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.MmaFoot
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.TensorIn
public import Kernels.FlashMlaSparseDecodeH64.Spec

public section
-- Merged from W0Sum.lean
/-! # The carried sum is the sum of the weights

The statistics a lane carries (`w0Carry`: the maximum `m` and the partial row sum `l`) keep the
invariant `l * 2 ^ m = Σ weights` of the columns the lane saw: a block rescales the old sum by
`2 ^ (m - m')` and adds its probabilities `2 ^ (sc s - m')`, whatever the new maximum `m'` is. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

/-- The weight of a score: `2 ^ (sc s)`, zero for a dropped column. -/
@[expose]
def w0Wt (sc : ℝ) (s : EReal) : ℝ := if s = ⊥ then 0 else (2 : ℝ) ^ (sc * s.toReal)

/-- The weights of the 32 columns of a block. -/
@[expose]
def w0BlockWt (sc : ℝ) (seg : List Event) : ℝ :=
  ∑ i ∈ Finset.range 32, w0Wt sc (w0Score (w0Words seg) i)

/-- The weights of the columns of finished blocks. -/
@[expose]
def w0SumWt (sc : ℝ) (bs : List (List Event)) : ℝ := (bs.map (w0BlockWt sc)).sum

theorem w0Prob_mul (sc m : ℝ) (s : EReal) : w0Prob sc m s * (2 : ℝ) ^ m = w0Wt sc s := by
  unfold w0Prob w0Wt
  split_ifs
  · simp
  · rw [← Real.rpow_add (by norm_num)]
    congr 1
    ring

theorem w0Next_wt (sc : ℝ) (ml : ℝ × ℝ) (w : W0Words) :
    (w0Next sc ml w).2 * (2 : ℝ) ^ (w0Next sc ml w).1 =
      ml.2 * (2 : ℝ) ^ ml.1 + ∑ i ∈ Finset.range 32, w0Wt sc (w0Score w i) := by
  unfold w0Next
  simp only
  rw [add_mul, mul_assoc, ← Real.rpow_add (by norm_num), Finset.sum_mul]
  have h : ml.1 - w0Max sc ml.1 w + w0Max sc ml.1 w = ml.1 := by ring
  rw [h]
  congr 1
  exact Finset.sum_congr rfl fun i _ => w0Prob_mul _ _ _

/-- **The carried-sum invariant**: `l * 2 ^ m` is the sum of the weights of the finished blocks. -/
theorem w0Carry_sum (sc : ℝ) (bs : List (List Event)) :
    (w0Carry sc bs).2 * (2 : ℝ) ^ (w0Carry sc bs).1 = w0SumWt sc bs := by
  induction bs using List.reverseRecOn with
  | nil => simp [w0Carry, w0SumWt]
  | append_singleton bs seg ih =>
    rw [w0Carry_snoc, w0Next_wt, ih]
    simp [w0SumWt, w0BlockWt]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from W0Bot.lean
/-! # No true maximum, no weight

A lane whose true maximum (`w0MxCarry`) is still `-inf` after some blocks has kept no column in
any of them: the maximum takes the larger of every block's own maximum, and a block's own maximum
is `-inf` only if every one of its scores is. So the weights of those blocks are all zero. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

theorem w0Loc_bot {sc : ℝ} (hsc : 0 < sc) {w : W0Words} (h : w0Loc sc w = ⊥) :
    ∀ i < 32, w0Score w i = ⊥ := by
  intro i hi
  have hs : (Finset.range 32).sup (w0Score w) = ⊥ := by
    unfold w0Loc at h
    generalize (Finset.range 32).sup (w0Score w) = S at h
    induction S using EReal.rec with
    | bot => rfl
    | top => rw [EReal.coe_mul_top_of_pos hsc] at h; exact absurd h (by simp)
    | coe x => rw [← EReal.coe_mul] at h; exact absurd h (EReal.coe_ne_bot _)
  have hle : w0Score w i ≤ (Finset.range 32).sup (w0Score w) :=
    Finset.le_sup (f := w0Score w) (Finset.mem_range.mpr hi)
  rw [hs] at hle
  exact le_bot_iff.mp hle

theorem w0MxCarry_bot {sc : ℝ} (hsc : 0 < sc) (bs : List (List Event))
    (h : w0MxCarry sc bs = ⊥) : w0SumWt sc bs = 0 := by
  induction bs using List.reverseRecOn with
  | nil => simp [w0SumWt]
  | append_singleton bs seg ih =>
    rw [w0MxCarry_snoc, max_eq_bot] at h
    have h0 := ih h.1
    have h1 := w0Loc_bot hsc (max_eq_bot.mp h.2).1
    have h2 : w0BlockWt sc seg = 0 :=
      Finset.sum_eq_zero fun i hi => by
        simp [w0Wt, h1 i (Finset.mem_range.mp hi)]
    simp [w0SumWt, h2] at h0 ⊢
    exact h0

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from CopyByte.lean
/-! # Every source byte of a query copy has a location

A copy `keyDesc B k` of shape `128x256b` has `4096` source bytes, and each has a shared location
(`copy_byteLoc`): the descriptor is a valid K-major 128-byte-swizzled one. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.MmaFoot
open PTX

/-- **Source byte `idx < 4096` of copy `k` has a location in CTA `cta`.** -/
theorem copy_byteLoc {B k cta idx : Nat} (hidx : idx < 4096) :
    ∃ l, TcCopy.byteLoc .s128x256b (keyDesc B k) cta idx = some l := by
  have hlt : idx < TcCpShape.s128x256b.sourceBytes := by
    simp only [TcCpShape.sourceBytes, TcCpShape.rows, TcCpShape.rowBytes]; omega
  unfold TcCopy.byteLoc TcShared.byteAddress
  simp [keyDesc, hlt]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.MmaFoot
end

public section
-- Merged from KvMapAt.lean
/-! # The cache map a gather names

`KvMapAt P x y`: the map `y` is the main cache's when the gather's parameter slot is `+ 768`
and the extra cache's (which is on) when it is `+ 896`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX TensorDescriptor

/-- **The cache map of parameter slot `x`**. -/
@[expose]
def KvMapAt (P : Params) (x : Nat) (y : Σ n, Descriptor n) : Prop :=
  (x = 768 ∧ y = ⟨1, mapKv P.kvBase P.numBlocks P.blockStride P.kvClass⟩) ∨
    (x = 896 ∧ P.extra_topk ≠ 0 ∧
      y = ⟨1, mapExtraKv P.extraKvBase P.extraNumBlocks P.extraBlockStride P.extraKvClass⟩)

theorem KvMapAt.kvMap {P : Params} {x : Nat} {y : Σ n, Descriptor n} (h : KvMapAt P x y) :
    KvMap P y := by
  rcases h with ⟨-, h⟩ | ⟨-, h1, h2⟩
  · exact .inl h
  · exact .inr ⟨h1, h2⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from ParamName.lean
/-! # The names of the two kernel parameters

The code names a parameter by its mangled symbol (`mov.b64 %rd2, <kernel>_param_0`); the Spec
names it `param i`. The two are the same string; the check reads `kernel.name` and compares the
two symbols character by character, once here. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

/-- The symbol of parameter 0 is `param "0"`. -/
theorem param0_lit : param "0" =
      "_ZN5sm1006decode6sparse6head6439flash_fwd_splitkv_mla_fp8_sparse_kernelINS2_14Ke\
      rnelTemplateIXtlNS2_6ConfigEL9ModelType0ELS6_0ELb0EEEEENS7_9TmaParamsIN4cute5tupl\
      eIJiiiiEEENS9_9TiledCopyINS9_9Copy_AtomIJNS9_11Copy_TraitsINS9_13SM90_TMA_LOADEJN\
      S9_1CILi65536EEENS9_12AuxTmaParamsINSA_IJNS9_11ScaledBasisINSG_ILi1EEEJLi1EEEENSJ\
      _ISK_JLi0EEEENSJ_ISK_JLi2EEEENSJ_ISK_JLi3EEEEEEERKNS9_6LayoutINSA_IJNSG_ILi64EEES\
      R_SK_SK_EEESP_EERKNS9_7SwizzleILi3ELi4ELi3EEEEEEEEN7cutlass10bfloat16_tEEEENSQ_IN\
      SA_IJSK_NSA_IJNSA_IJNSA_IJSR_SR_EEENSG_ILi8EEEEEEEEEEEENSA_IJNSG_ILi0EEENSA_IJNSA\
      _IJNSA_IJSR_SK_EEENSG_ILi4096EEEEEEEEEEEEEENSA_IJSR_NSG_ILi512EEEEEEEESB_NSC_INSD\
      _IJNSE_INS9_14SM90_TMA_STOREEJSH_S10_EEES13_EEENSQ_INSA_IJSK_NSA_IJNSA_IJS15_SK_E\
      EEEEEEEENSA_IJS1A_NSA_IJNSA_IJS1B_S1A_EEEEEEEEEEES15_EEEEEEv22SparseAttnDecodePar\
      amsT0__param_0"
    := by decide +kernel

/-- The symbol of parameter 1 is `param "1"`. -/
theorem param1_lit : param "1" =
      "_ZN5sm1006decode6sparse6head6439flash_fwd_splitkv_mla_fp8_sparse_kernelINS2_14Ke\
      rnelTemplateIXtlNS2_6ConfigEL9ModelType0ELS6_0ELb0EEEEENS7_9TmaParamsIN4cute5tupl\
      eIJiiiiEEENS9_9TiledCopyINS9_9Copy_AtomIJNS9_11Copy_TraitsINS9_13SM90_TMA_LOADEJN\
      S9_1CILi65536EEENS9_12AuxTmaParamsINSA_IJNS9_11ScaledBasisINSG_ILi1EEEJLi1EEEENSJ\
      _ISK_JLi0EEEENSJ_ISK_JLi2EEEENSJ_ISK_JLi3EEEEEEERKNS9_6LayoutINSA_IJNSG_ILi64EEES\
      R_SK_SK_EEESP_EERKNS9_7SwizzleILi3ELi4ELi3EEEEEEEEN7cutlass10bfloat16_tEEEENSQ_IN\
      SA_IJSK_NSA_IJNSA_IJNSA_IJSR_SR_EEENSG_ILi8EEEEEEEEEEEENSA_IJNSG_ILi0EEENSA_IJNSA\
      _IJNSA_IJSR_SK_EEENSG_ILi4096EEEEEEEEEEEEEENSA_IJSR_NSG_ILi512EEEEEEEESB_NSC_INSD\
      _IJNSE_INS9_14SM90_TMA_STOREEJSH_S10_EEES13_EEENSQ_INSA_IJSK_NSA_IJNSA_IJS15_SK_E\
      EEEEEEEENSA_IJS1A_NSA_IJNSA_IJS1B_S1A_EEEEEEEEEEES15_EEEEEEv22SparseAttnDecodePar\
      amsT0__param_1"
    := by decide +kernel

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.Flow.W0Reads
public import Kernels.InklingRelDecode.Proof.Lib.Alpha
public import Kernels.InklingRelDecode.Proof.Lib.SoftFold
public import Lemmas.Flow.OutKinds
public import Kernels.InklingRelDecode.Proof.Lib.SoftRow
public import Kernels.InklingRelDecode.Proof.Lib.SoftScale

public section

/-! # Words that are the exact value of an extended real

`Ev v x`: the word `v` is `erealValue .f32 x` (`.float .f32 r` for a real, the `-inf` pattern for
`⊥`) and `x` is no `+inf`. `Rd v x`: the word reads as `x`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow PTX.Proof PTX.Assumption

noncomputable section

/-- The word is the `f32` word of the extended real `x`, which is no `+inf`. -/
@[expose] def Ev (v : Value) (x : EReal) : Prop := v = erealValue .f32 x ∧ x ≠ ⊤

theorem Ev.read {v : Value} {x : EReal} (h : Ev v x) : readEReal .f32 v = some (.ok x) := by
  rw [h.1]; exact readEReal_erealValue h.2

/-- The word reads as `x`. -/
@[expose] def Rd (v : Value) (x : EReal) : Prop := readEReal .f32 v = some (.ok x)

end
end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # The words of a row's rounds

The carried maximum (register 1914) and sum (register 1915) after a round, as functions of the
words the round brought: the halves' maxima (pc 1838), the lane's and its partner's sums (pc 2234)
and the words before (`lmAfter`). A round's words are exact (`RoundOk`) when they are the exact
words of the fold's block relative to the state before. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow PTX.Proof PTX.Assumption Lib.SoftFold Classical

noncomputable section

/-- The words of a round: the maxima of the two halves and the two halves' sums. -/
structure Rw where
  a : Value
  b : Value
  s : Value
  r : Value

/-- The running sum after a round (pcs 2235 and 950). -/
@[expose] def lNext (l f s r : Value) : Value := lStep l f (psWord s r)

/-- The carried maximum and sum after a round. -/
@[expose] def lmNext (c : Value) (p : Value × Value) (w : Rw) : Value × Value :=
  (Lib.mNext c p.1 (Lib.mxWord p.1 w.a w.b),
    lNext p.2 (Lib.alphaVal c p.1 (Lib.mxWord p.1 w.a w.b) 507) w.s w.r)

/-- The carried maximum and sum after the rounds. -/
@[expose] def lmAfter (c : Value) (rs : List Rw) : Value × Value :=
  rs.foldl (lmNext c) (b32 4286578688, b32 0)

/-- The exponent of a key relative to the maximum used. -/
@[expose] def pExp (sl mUse : ℝ) (q : ℝ × ℝ) : ℝ := (2 : ℝ) ^ (sl * q.1 - mUse * sl)

/-- The maximum a block's exponents are taken relative to (`SoftFold.step`'s `mUse`). -/
@[expose] def mUseOf (sl : ℝ) (blk : List (ℝ × ℝ)) (st : St) : ℝ :=
  if Keep (alphaLog2 sl st.m (max st.m (blockMax blk))) then st.m.toReal
  else mSafe (max st.m (blockMax blk))

theorem step_l (sl : ℝ) (blk : List (ℝ × ℝ)) (st : St) :
    (step sl blk st).l = st.l * (if Keep (alphaLog2 sl st.m (max st.m (blockMax blk))) then 1
      else pow2 (alphaLog2 sl st.m (max st.m (blockMax blk)))) +
      (blk.map (pExp sl (mUseOf sl blk st))).sum := rfl

/-- **A round's words are exact**: the halves' maxima, and sums that add up to the block's. -/
@[expose] def RoundOk (sl : ℝ) (st : St) (w : Rw) (blk : List (ℝ × ℝ)) : Prop :=
  ∃ (aE bE : EReal) (u v : ℝ), Ev w.a aE ∧ Ev w.b bE ∧ max aE bE = blockMax blk ∧
    Ev w.s (u : EReal) ∧ Ev w.r (v : EReal) ∧
    u + v = (blk.map (pExp sl (mUseOf sl blk st))).sum


end
end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-!
# The row's state in the kernel's domain

`kBlocks` are the row's blocks with the scores divided by `scale` (the kernel's `S + bias / scale`);
`rowState` is the scaled `SoftFold.run` of them with the constant `scale * log2e`, so `l` and `o`
are the kernel's and the maximum is `scale` times the kernel's.
-/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib.SoftRow

open SoftFold

/-- The row's blocks in the kernel's domain. -/
@[expose] noncomputable def kBlocks (P : Params) (r s tok h d : Nat) : List (List (ℝ × ℝ)) :=
  (rowBlocks P r s tok h d).map fun blk => blk.map fun q => (q.1 / P.scale, q.2)

/-- The kernel's final state of a row, in its own domain. -/
@[expose] noncomputable def kState (P : Params) (r s tok h d : Nat) : St :=
  SoftFold.run (P.scale * log2eF32) (kBlocks P r s tok h d)

theorem rowState_eq (P : Params) {r s tok h d : Nat} (hs : 0 < P.scale) :
    rowState P r s tok h d = scaleSt P.scale (kState P r s tok h d) := by
  have hl : 0 < log2eF32 := by norm_num [log2eF32]
  unfold rowState kState kBlocks
  rw [← run_scale hs hl, List.map_map]
  congr 1
  conv_lhs => rw [← List.map_id (rowBlocks P r s tok h d)]
  refine List.map_congr_left fun blk _ => ?_
  simp only [scaleBlk, Function.comp, List.map_map, id]
  refine ((List.map_congr_left fun q _ => ?_).trans (List.map_id' blk)).symm
  simp [mul_div_cancel₀ _ hs.ne']

theorem oPart_kernel (P : Params) (hsp : 0 < P.splits) (hs : 0 < P.scale) (r s tok h d : Nat) :
    oPart P r s tok h d = (kState P r s tok h d).o / (kState P r s tok h d).l := by
  rw [oPart_eq P hsp, rowState_eq P hs]
  rfl

theorem rowSum_kernel (P : Params) (hsp : 0 < P.splits) (hs : 0 < P.scale) (r s tok h d : Nat) :
    rowSum P r s tok h = 0 ↔ (kState P r s tok h d).l = 0 := by
  rw [rowSum_zero_iff P hsp r s tok h d, rowState_eq P hs]
  rfl

theorem lsePart_kernel (P : Params) (hsp : 0 < P.splits) (hs : 0 < P.scale) {r s tok h : Nat}
    (d : Nat) (nz : rowSum P r s tok h ≠ 0) :
    lsePart P r s tok h = (kState P r s tok h d).m.toReal * (P.scale * log2eF32) +
      Real.logb 2 (kState P r s tok h d).l := by
  rw [lsePart_eq P hsp r s tok h d nz, rowState_eq P hs]
  simp only [scaleSt, toReal_cmul hs]
  ring

end PTX.Kernels.InklingRelDecode.Proof.Lib.SoftRow
end

public section

/-! # The epilogue's words as functions of the row's state

The epilogue stores `o * rcp l` for the accumulator word `o` (the operand of `rcp` is `1.0` when
`l = 0`) and `scale * log2e * m + log2 l` (the `-inf` pattern when `l = 0`). With the kernel's
state `kState` (sum `l`, maximum `m`) and the accumulator word of `rowState` these are the
specification's words. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow PTX.Proof Lib.SoftRow Lib.SoftFold

noncomputable section

/-- The word the epilogue stores for an accumulator word `o` and the row sum `l`. -/
@[expose] def epiOutWord (o l : ℝ) : Value := .float .f32 (o * (1 / if l = 0 then 1 else l))

/-- The log2 normalizer the epilogue stores for the carried maximum `m` and sum `l`. -/
@[expose] def epiLseWord (sc : ℝ) (m : EReal) (l : ℝ) : Value :=
  if l = 0 then (FVal.inf true).toValue .f32 else .float .f32 (sc * m.toReal + Real.logb 2 l)

theorem epiOut_eq (P : Params) (hsp : 0 < P.splits) (hs : 0 < P.scale) (r s tok h d : Nat) :
    epiOutWord (rowState P r s tok h d).o (kState P r s tok h d).l =
      .float .f32 (oPart P r s tok h d) := by
  have key := oPart_kernel P hsp hs r s tok h d
  have ho : (rowState P r s tok h d).o = (kState P r s tok h d).o := by rw [rowState_eq P hs]; rfl
  unfold epiOutWord
  by_cases hl : (kState P r s tok h d).l = 0
  · have hz : rowSum P r s tok h = 0 := (rowSum_kernel P hsp hs r s tok h d).2 hl
    have hrs : (rowState P r s tok h d).l = 0 := (rowSum_zero_iff P hsp r s tok h d).1 hz
    have hflat : (rowBlocks P r s tok h d).flatten = [] := by
      by_contra e
      exact (fold_normalized _ log2e_pos _ e).2.ne' hrs
    have h0 := (fold_empty _ log2e_pos _ hflat).2.1
    have : (rowState P r s tok h d).o = 0 := h0
    simp [hl, this, oPart, hz]
  · simp only [hl, ↓reduceIte, ho, key]
    congr 1
    field_simp

theorem epiLse_eq (P : Params) (hsp : 0 < P.splits) (hs : 0 < P.scale) (r s tok h d : Nat) :
    epiLseWord (P.scale * log2eF32) (kState P r s tok h d).m (kState P r s tok h d).l =
      if rowSum P r s tok h = 0 then (FVal.inf true).toValue .f32
      else .float .f32 (lsePart P r s tok h) := by
  by_cases hz : rowSum P r s tok h = 0
  · simp [epiLseWord, hz, (rowSum_kernel P hsp hs r s tok h d).1 hz]
  · have hl : (kState P r s tok h d).l ≠ 0 := fun e => hz ((rowSum_kernel P hsp hs r s tok h d).2 e)
    simp only [epiLseWord, hl, hz, ↓reduceIte, lsePart_kernel P hsp hs d hz]
    congr 2
    ring

end
end PTX.Kernels.InklingRelDecode.Proof.Lib
end

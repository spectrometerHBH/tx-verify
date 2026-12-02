-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Kernels.FlashMlaSparseDecodeH64.Spec
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.DequantWords
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.TcSteps
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Shared.Reads
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Bar
public import Lemmas.Exec.Order.GuardOrder
public import Lemmas.Hw.Tmem.AccessCp
public import Lemmas.Hw.Tmem.Tmem1Protocol
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Index
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Values.Inputs
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Wg0
import Lemmas.Hw.Tcgen05.AccumulateStored
import Lemmas.Hw.Tcgen05.ValuesByTcOrder
public import Lemmas.Hw.Tcgen05.TcFence
import Lemmas.Exec.Order.OrderBaseCausality
import Lemmas.Hw.Tcgen05.MmaOperandObservations
import Lemmas.Hw.Tcgen05.TcMmaIdealEval
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.TmemRows
import Kernels.FlashMlaSparseDecodeH64.Proof.Mma.Export
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
public import Lemmas.Hw.Tcgen05.MmaSources
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.Collective
import Lemmas.Hw.Async.ReadReuse
import Lemmas.Arith.Kit.CpWord
import Lemmas.Hw.Tensor.TensorReadSources
public import Core.Tc.TcMmaValue
public import Core.Tc.TmemStore
public import Core.Thread.Local
public import Mathlib.Basic.Real.Basic
import Lemmas.Hw.Tcgen05.TcMmaResultLayout
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Coord
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MemRows
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Numeric.Dequant
public import Core.Data.AsyncTypes
public import Core.Data.Types
public import Core.Data.Value
public import Core.Tc.TcMmaResultLayout

section
-- domain: consistent
public section

/-! # Every completed MMA has its result, by induction on the tcgen05 order

A completed MMA read its operands, so its ideal arithmetic gives a single-precision number at every
cell it writes when its operand elements decode to numbers (`MmaElements`) and, when it accumulates,
its old value does. The old value is the result of an earlier done MMA, or a store's word.
`tmem_values` proves both claims together, by induction on the tcgen05 order (`TcStep` paths,
well founded: `Frame.values_by_tcStep`): a store's word is a number when the words its lane loaded
before are (`RescaleStep`, `Iface/RescaleStep.lean`), and each of those is the word of its read
source, a done MMA (`ld_src_kind`) or a store, both ordered before the load, so before the MMA. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

/-- **The operand elements of a completed MMA are numbers**: every contraction element of the A row
(the datapath row of the output row) and the B column of a result cell decodes (`valFloat` of the
rebuilt bytes). -/
@[expose]
def MmaElemAt (X : Execution) (i : EvId) : Prop :=
  ∀ d s acc mask ops row col cell, X.MmaIssue i d s acc mask → X.async.mmaDone i = true →
    X.async.mmaOperands i = some ops → TcMma.writeCell s d mask row col = some cell →
    (∀ k < 16, ∃ x, Assumption.idealMmaElement (.f16 .bf16 .f32) .a ops.a
      (TcMma.operandRow s.descriptor row col) k = .ok x) ∧
    (∀ k < 16, ∃ y, Assumption.idealMmaElement (.f16 .bf16 .f32) .b ops.b col k = .ok y)

/-- **The operand elements of every completed MMA are numbers.** -/
@[expose]
def MmaElements (X : Execution) : Prop := ∀ i, MmaElemAt X i

/-- **The operand elements of the QK MMAs** (the MMAs into column 400) are numbers. -/
@[expose]
def QkElements (X : Execution) : Prop :=
  ∀ g i pc s acc mask, X.get (g, i) = some ⟨pc, .tc (.mma 400 s acc mask)⟩ → MmaElemAt X (g, i)

theorem MmaElements.qk {X : Execution} (h : MmaElements X) : QkElements X :=
  fun g i _ _ _ _ _ => h (g, i)

namespace TmRace

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The MMA descriptors of the two instruction words are `kind::f16` bf16 with an f32 D and no
operand negation. -/
theorem desc_bf16 {i : Nat} (hi : i = TmemRow.qkIdesc ∨ i = TmemRow.pvIdesc)
    {d : TcMma.Descriptor} (h : TcMma.decode .one true .f16 i = some d) :
    d.kind = .f16 .bf16 .f32 ∧ d.negateA = false ∧ d.negateB = false := by
  rcases hi with rfl | rfl
  · have h' : TcMma.decode .one true .f16 69207184 = some d := h
    simp only [TcMma.decode, TcMma.decodeKind] at h'
    split at h'
    · simp_all
    · simp_all
      obtain ⟨-, rfl⟩ := h'
      exact ⟨rfl, rfl, rfl⟩
  · have h' : TcMma.decode .one true .f16 71369872 = some d := h
    simp only [TcMma.decode, TcMma.decodeKind] at h'
    split at h'
    · simp_all
    · simp_all
      obtain ⟨-, rfl⟩ := h'
      exact ⟨rfl, rfl, rfl⟩

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hT : TmemRows P L X)
  (hO : MmaOne L X)
include hp hX hT hO

/-- **The source MMA of an accumulator read is of the same lane and earlier**: ordered before the
read, so it is not a later event of the lane (`tcStep_acyclic`). -/
theorem acc_mma_prev (hG : SyncGuarded L kernel X) {i src : EvId} {cell : TcMma.Cell}
    (hr : X.MmaReadCell i cell) (hs : TcMma.ReadSource L X .acc src i cell)
    (hm : X.MmaCell src cell) : src.1 = i.1 ∧ src.2 < i.2 := by
  have hw := acc_write hX hT hr
  obtain ⟨d0, s0, a0, m0, row0, col0, ⟨pcx, hxg⟩, -⟩ := id hm
  obtain ⟨d, s, mask, row, col, ⟨pci, hig⟩, -⟩ := id hr
  obtain ⟨hon, hct, -⟩ := mma_class hp hX hT hxg hs.2.1
  obtain ⟨hon', hct', -⟩ := mma_class hp hX hT hig hw
  have hthr : src.1 = i.1 := mma_same hO hxg hig hon hon' (hct.symm.trans hct')
  refine ⟨hthr, ?_⟩
  rcases Nat.lt_trichotomy src.2 i.2 with h | h | h
  · exact h
  · exact absurd (Prod.ext hthr h) hs.1
  · have hlen : src.2 < (X.tr src.1).length := (List.getElem?_eq_some_iff.mp hxg).1
    exact (TcMma.tcStep_acyclic hX hG _ (hs.2.2.1.tcStep.tail (.inl (.single (.inl
      (po_of_not_access (e := i) (f := src) hthr.symm h hlen (by rw [hxg]; rfl))))))).elim

end

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hT : TmemRows P L X) (hO : MmaOne L X) (hPS : PvStoreOrder L X)
  (hG : SyncGuarded L kernel X) (ht : Tmem.One.Tmem1Facts L X 0)
  (hmd : Tmem.AccessCp.AsyncDoneDealloc L X) (hR : MbarRows P L X) (hI : InitRows L X)
  (hB : Bar0Rows L X) (hnu : ¬ HasUb X) (hN : DequantInputs L X) (hBr : BarRows P L X)
include hp hX hFw hT hO hPS hG ht hmd hR hI hB hN hBr

/-- **The words of an event**: every cell of a done MMA has a single-precision result, and every
word a store writes is a number. -/
@[expose]
def TmClaim (L : Launch) (X : Execution) (w : EvId) : Prop :=
  (∀ d s acc mask row col cell, X.MmaIssue w d s acc mask → X.async.mmaDone w = true →
      TcMma.writeCell s d mask row col = some cell →
      ∃ r, TcMma.Result L Assumptions.all X w cell (.float .f32 r)) ∧
    (∀ cell old, TcMma.StoreValue L X w cell old → ∃ r : ℝ, OkF old r)

/-- **One step of the induction on the tcgen05 order**: the words of the event `w` are numbers when
those of the events with a `TcStep` path to it are (`ih`), the operand elements of `w` decode when
it is an MMA (`hEw`), and a store's word is a number when the words its lane loaded before are
(`hSw`, `RescaleStepAt`). The old value of an accumulating MMA is the result of an earlier done MMA
or a store's word, both before `w`. -/
theorem tm_step {w : EvId}
    (ih : ∀ j e', X.get j = some e' → Relation.TransGen (TcMma.TcStep L X) j w → TmClaim L X j)
    (hEw : MmaElemAt X w) (hSw : RescaleStepAt L X w) : TmClaim L X w := by

  refine ⟨?_, ?_⟩
  · obtain ⟨g, k⟩ := w
    intro d s acc mask row col cell hi hd hpos
    have hc : X.MmaCell (g, k) cell := ⟨_, _, _, _, _, _, hi, hpos⟩
    obtain ⟨ops, hops⟩ : ∃ ops, X.async.mmaOperands (g, k) = some ops := by
      have hst := hX.tma.2.1.2 _ hd
      cases h : X.async.mmaOperands (g, k) with
      | none => simp [AsyncCopy.Snapshot.mmaStarted, h] at hst
      | some ops => exact ⟨ops, rfl⟩
    obtain ⟨hv, hla, hlb⟩ := hX.mma_observation_shape hi hops
    obtain ⟨pc, he⟩ := id hi
    obtain ⟨-, -, -, aT, idc, hcol, hmo⟩ := mma_class hp hX hT he (.inl hc)
    obtain ⟨hk, hna, hnb⟩ : s.descriptor.kind = .f16 .bf16 .f32 ∧ s.descriptor.negateA = false ∧
        s.descriptor.negateB = false := by
      obtain ⟨-, hdec, -⟩ := hmo
      refine desc_bf16 ?_ hdec
      rcases hcol with ⟨h1, -⟩ | ⟨h1, -⟩
      exacts [.inl h1, .inr h1]
    obtain ⟨hrow, hcl⟩ := TcMma.resultCell_rowcol (TcMma.writeCell_resultCell hpos)
    obtain ⟨hAe, hBe⟩ := hEw d s acc mask ops row col cell hi hd hops hpos
    choose! x hx using hAe
    choose! y hy using hBe
    have heval : ∀ {old : Option Value} {prev : ℝ},
        Assumption.idealMmaAccumulator .f32 acc old = .ok prev →
        ∃ r, TcMma.eval Assumptions.all s.descriptor acc ops.a ops.b old row col =
          .ok (.float .f32 r) := fun hprev =>
      ⟨_, Result.bf16Mma_sum hk hv hna hnb (by rw [hla]; simp [TcMma.Operand.bytes,
        TcMma.Operand.rows, TcMma.Operand.extent]) (by rw [hlb]; simp [TcMma.Operand.bytes,
        TcMma.Operand.rows, TcMma.Operand.extent]) hrow hcl hx hy hprev⟩
    cases acc
    · obtain ⟨r, hr⟩ := heval (old := none) (prev := 0) rfl
      exact ⟨r, .overwrite hi hpos hops hr⟩
    have hrd : X.MmaReadCell (g, k) cell :=
      ⟨d, s, mask, row, col, hi, TcMma.writeCell_resultCell hpos⟩
    obtain ⟨src, hsrc⟩ := acc_source hp hX hFw hT hO hPS hG ht hmd hrd
    have hdep : Relation.TransGen (TcMma.TcStep L X) src (g, k) := hsrc.2.2.1.tcStep
    rcases hsrc.2.1 with hm | ⟨a, vals, sh, j, hst, hj, hceq⟩ | hcp | ⟨sp, ⟨pc', he'⟩, -⟩
    · have hds := acc_mma_done hp hX hT hO hG hd hrd hsrc hm
      obtain ⟨dK, sK, aK, mK, rowK, colK, hiK, hposK⟩ := id hm
      obtain ⟨pcK, heK⟩ := id hiK
      obtain ⟨r', hr'⟩ := (ih src _ heK hdep).1 dK sK aK mK rowK colK cell hiK hds hposK
      obtain ⟨r, hr⟩ := heval (old := some (.float .f32 r')) (prev := r') rfl
      exact ⟨r, .accumulate hi hpos hops hr' hsrc hr⟩
    · have hsv : TcMma.StoreValue L X src cell vals[j] :=
        ⟨a, vals, sh, j, hst, List.getElem?_eq_getElem hj, hceq⟩
      obtain ⟨pcS, heS⟩ := id hst
      obtain ⟨r', hr'⟩ := (ih src _ heS hdep).2 cell vals[j] hsv
      obtain ⟨r, hr⟩ := heval (old := some vals[j]) (prev := r') hr'.2
      exact ⟨r, .accumulateStored hi hpos hops hsv hsrc hr⟩
    · exact (acc_no_cp hp hX hT hrd hcp).elim
    · exact absurd rfl (V5.Cert.no_shift_of_code hX code_noShift he' sp)
  · intro cell old hsv
    obtain ⟨e', a, vals, sh, hld, hg', hlt, himp⟩ := hSw cell old hsv
    obtain ⟨address, valsS, shapeS, jS, hstS, -, -⟩ := id hsv
    obtain ⟨pcS, hgetS⟩ := id hstS
    refine himp fun v hv => ?_
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    have hlc : TcMma.LoadCell L X e' j (tcDataCell L e'.1 sh a j) := ⟨a, vals, sh, hld, hj, rfl⟩
    obtain ⟨src, hs⟩ := ld_source hp hX hFw hR hI hB hN hBr hPS hG ht hlc
      (ld_write hp hX hFw hR hI hB hN hld hj rfl)
    have hpo : po X e' w := po_of_not_access hg' hlt (len_of_get hgetS)
      (by rw [hgetS]; rfl)
    have hdep : Relation.TransGen (TcMma.TcStep L X) src w :=
      hs.2.2.1.tcStep.tail (.inl (.single (.inl hpo)))
    have hword : ∀ {value : Value} {r : ℝ}, OkF value r → TcMma.Wrote L Assumptions.all X src
        (tcDataCell L e'.1 sh a j) value → ∃ r', OkF vals[j] r' := by
      intro value r hok hw
      obtain ⟨word, hwd, hcont⟩ := TcMma.load_word hX.tcRead.1 hld hlc hs hw
      have hwj : vals[j] = word := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hwd)
      rcases hcont with ⟨-, rfl⟩ | ⟨h2, -⟩
      · exact ⟨r, hwj ▸ hok⟩
      · exact absurd hok.1.1 (by omega)
    rcases ld_src_kind hp hX hFw hld hj rfl hs with ⟨hm, hds⟩ | hstc
    · obtain ⟨dK, sK, aK, mK, rowK, colK, hiK, hposK⟩ := id hm
      obtain ⟨pcK, heK⟩ := id hiK
      obtain ⟨r', hr'⟩ := (ih src _ heK hdep).1 dK sK aK mK rowK colK _ hiK hds hposK
      exact hword (okF_float r') (.inl hr')
    · obtain ⟨a', vals', sh', j', hst', hjl, hceq⟩ := id hstc
      have hsv' : TcMma.StoreValue L X src (tcDataCell L e'.1 sh a j) vals'[j'] :=
        ⟨a', vals', sh', j', hst', List.getElem?_eq_getElem hjl, hceq⟩
      obtain ⟨pcT, heT⟩ := id hst'
      obtain ⟨r', hr'⟩ := (ih src _ heT hdep).2 _ _ hsv'
      exact hword hr' (.inr (.inl hsv'))

/-- **Every Tensor Memory word of the MMA lane is a number**, by induction on the tcgen05 order,
given the operand elements and the rescale step at every event. -/
theorem tmem_values (hE : MmaElements X) (hS : RescaleStep L X) :
    ∀ w e, X.get w = some e → TmClaim L X w :=
  Frame.values_by_tcStep hX hG _ fun w _ _ ih => tm_step hp hX hFw hT hO hPS hG ht hmd hR hI
    hB hN hBr ih (hE w) (hS w)

/-- **`TcMma.CompletedValues`**: the unmasked result of a completed MMA is defined. -/
theorem completed_values (hE : MmaElements X) (hS : RescaleStep L X) {i : EvId} {d : Nat}
    {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat} (_hi : X.MmaIssue i d s acc mask) :
    TcMma.CompletedValues L Assumptions.all X i := by
  intro hd cell ⟨d', s', acc', mask', row, col, hi', hpos⟩
  obtain ⟨pc, he⟩ := id hi'
  obtain ⟨r, h⟩ := (tmem_values hp hX hFw hT hO hPS hG ht hmd hR hI hB hN hBr hE hS i _
    he).1 d' s' acc' mask' row col cell hi' hd hpos
  exact ⟨_, h⟩

end

end TmRace
end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: consistent
public section

/-! # The value of an MMA result: the sixteen products and the old value

`mma_result_sum`: a done MMA's result at a cell (`TcMma.Result`) is the single-precision number
`Σ_{k<16} x_k y_k + prev` (the ideal arithmetic is exact: no rounding), where `x_k` is the
element `k` of the A row of the output (`operandRow`) and `y_k` that of the B column, as the
operand bytes decode (`MmaElements`), and `prev` is `0` (no accumulation) or the number the
accumulator source's word reads as: an MMA result or a store. The QK chain's score and the
operand elements' bytes are built on it. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

namespace TmRace

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The value of a result**: the sixteen products of the decoded operand elements plus the
number the accumulator source's word reads as (`0` for an overwrite). -/
theorem mma_result_sum (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hT : TmemRows P L X) (hO : MmaOne L X) (hG : SyncGuarded L kernel X)
    {i : EvId} (hE : MmaElemAt X i) {cell : TcMma.Cell} {v : Value}
    (hold : ∀ src old, Relation.TransGen (TcMma.TcStep L X) src i →
      ((X.async.mmaDone src = true ∧ TcMma.Result L Assumptions.all X src cell old) ∨
        TcMma.StoreValue L X src cell old) → ∃ r : ℝ, valFloat .f32 old = .ok r)
    (hd : X.async.mmaDone i = true) (hr : TcMma.Result L Assumptions.all X i cell v) :
    ∃ (d : Nat) (s : TcMma.OperandSpec) (acc : Bool) (mask : List Nat) (row col : Nat)
      (ops : AsyncCopy.MmaOperands) (x y : Nat → ℝ) (prev : ℝ),
      X.MmaIssue i d s acc mask ∧ TcMma.writeCell s d mask row col = some cell ∧
      X.async.mmaOperands i = some ops ∧
      (∀ k < 16, Assumption.idealMmaElement (.f16 .bf16 .f32) .a ops.a
        (TcMma.operandRow s.descriptor row col) k = .ok (x k)) ∧
      (∀ k < 16, Assumption.idealMmaElement (.f16 .bf16 .f32) .b ops.b col k = .ok (y k)) ∧
      v = .float .f32 ((∑ k ∈ Finset.range 16, x k * y k) + prev) ∧
      ((acc = false ∧ prev = 0) ∨ (acc = true ∧ ∃ src old,
        TcMma.ReadSource L X .acc src i cell ∧
          (TcMma.Result L Assumptions.all X src cell old ∨ TcMma.StoreValue L X src cell old) ∧
          valFloat .f32 old = .ok prev)) := by
  have key : ∀ {d : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat} {row col : Nat}
      {ops : AsyncCopy.MmaOperands} {old : Option Value} {prev : ℝ},
      X.MmaIssue i d s acc mask → TcMma.writeCell s d mask row col = some cell →
      X.async.mmaOperands i = some ops →
      Assumption.idealMmaAccumulator .f32 acc old = .ok prev →
      TcMma.eval Assumptions.all s.descriptor acc ops.a ops.b old row col = .ok v →
      ∃ x y : Nat → ℝ,
        (∀ k < 16, Assumption.idealMmaElement (.f16 .bf16 .f32) .a ops.a
          (TcMma.operandRow s.descriptor row col) k = .ok (x k)) ∧
        (∀ k < 16, Assumption.idealMmaElement (.f16 .bf16 .f32) .b ops.b col k = .ok (y k)) ∧
        v = .float .f32 ((∑ k ∈ Finset.range 16, x k * y k) + prev) := by
    intro d s acc mask row col ops old prev hi hpos hops hprev heq
    obtain ⟨hv, hla, hlb⟩ := hX.mma_observation_shape hi hops
    obtain ⟨pc, he⟩ := id hi
    have hc : TcMma.TmemWrite L X i cell := .inl ⟨d, s, acc, mask, row, col, hi, hpos⟩
    obtain ⟨-, -, -, aT, idc, hcol, hmo⟩ := mma_class hp hX hT he hc
    obtain ⟨hk, hna, hnb⟩ : s.descriptor.kind = .f16 .bf16 .f32 ∧ s.descriptor.negateA = false ∧
        s.descriptor.negateB = false := by
      obtain ⟨-, hdec, -⟩ := hmo
      refine desc_bf16 ?_ hdec
      rcases hcol with ⟨h1, -⟩ | ⟨h1, -⟩
      exacts [.inl h1, .inr h1]
    obtain ⟨hrow, hcl⟩ := TcMma.resultCell_rowcol (TcMma.writeCell_resultCell hpos)
    obtain ⟨hAe, hBe⟩ := hE d s acc mask ops row col cell hi hd hops hpos
    choose! x hx using hAe
    choose! y hy using hBe
    have hsum := Result.bf16Mma_sum hk hv hna hnb (by rw [hla]; simp [TcMma.Operand.bytes,
      TcMma.Operand.rows, TcMma.Operand.extent]) (by rw [hlb]; simp [TcMma.Operand.bytes,
      TcMma.Operand.rows, TcMma.Operand.extent]) hrow hcl hx hy hprev
    rw [hsum] at heq
    exact ⟨x, y, hx, hy, (Except.ok.inj heq).symm⟩
  cases hr with
  | overwrite hi hpos hops harith =>
    obtain ⟨x, y, hx, hy, hv⟩ := key hi hpos hops (old := none) (prev := 0) rfl harith
    exact ⟨_, _, _, _, _, _, _, x, y, 0, hi, hpos, hops, hx, hy, hv, .inl ⟨rfl, rfl⟩⟩
  | @accumulate _ _ _ _ row col _ _ _ source _ hi hpos hops hprev hprov harith =>
    have hmc : X.MmaCell source cell := by
      cases hprev with
      | overwrite hi' hp' _ _ => exact ⟨_, _, _, _, _, _, hi', hp'⟩
      | accumulate hi' hp' _ _ _ _ => exact ⟨_, _, _, _, _, _, hi', hp'⟩
      | accumulateStored hi' hp' _ _ _ _ => exact ⟨_, _, _, _, _, _, hi', hp'⟩
    have hdK := acc_mma_done hp hX hT hO hG hd ⟨_, _, _, row, col, hi,
      TcMma.writeCell_resultCell hpos⟩ hprov hmc
    obtain ⟨r, hrr⟩ := hold _ _ hprov.2.2.1.tcStep (.inl ⟨hdK, hprev⟩)
    obtain ⟨x, y, hx, hy, hv⟩ := key hi hpos hops (old := some _) (prev := r)
      (by simp [Assumption.idealMmaAccumulator, hrr]) harith
    exact ⟨_, _, _, _, _, _, _, x, y, r, hi, hpos, hops, hx, hy, hv,
      .inr ⟨rfl, _, _, hprov, .inl hprev, hrr⟩⟩
  | accumulateStored hi hpos hops hprev hprov harith =>
    obtain ⟨r, hrr⟩ := hold _ _ hprov.2.2.1.tcStep (.inr hprev)
    obtain ⟨x, y, hx, hy, hv⟩ := key hi hpos hops (old := some _) (prev := r)
      (by simp [Assumption.idealMmaAccumulator, hrr]) harith
    exact ⟨_, _, _, _, _, _, _, x, y, r, hi, hpos, hops, hx, hy, hv,
      .inr ⟨rfl, _, _, hprov, .inr hprev, hrr⟩⟩

end TmRace
end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
section

-- domain: consistent
public section

/-! # The accumulator source of QK MMA `k` is QK MMA `k - 1` of its block

A QK MMA (D at column 400) is at `qkPc k` for a `k < 16` (`qk_pc`); the writers of the cells of
columns `[400, 464)` are QK MMAs only (`qk_writer`). QK MMA `k ≥ 1` accumulates; the MMA lane's
previous MMA is QK MMA `k - 1`, with no MMA between (`mma_qkPrev`). It writes the cell the read
reads and is ordered before the read by the lane's program order, so it is the latest write ordered
before the read: the read source is it (`acc_source_qk`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
open PTX MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A QK MMA is at `qkPc k`**, accumulating iff `k ≠ 0`. -/
theorem qk_pc (hR : TmemRows P L X) (hX : Consistent L kernel Assumptions.all m X)
    {g i pc : Nat} {s : TcMma.OperandSpec} {a : Bool} {mask : List Nat}
    (he : X.get (g, i) = some ⟨pc, .tc (.mma 400 s a mask)⟩) :
    ∃ k, k < 16 ∧ pc = TmemRow.qkPc k ∧ a = (k != 0) ∧ mask = [0, 0, 0, 0] ∧ MmaOn L g pc ∧
      TmemRow.MmaOps L g s (some (256 + 8 * k)) TmemRow.qkIdesc := by
  have hg := V5.Frame.lt_of_get hX he
  rcases tc_role hR hg he rfl with ⟨-, hW⟩ | ⟨hat, hM⟩ | ⟨_, _, _, hc'⟩
  · rcases hW with h | h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨-, _, _, h⟩ <;> cases h
  · rcases hM with h | ⟨_, _, -, -, h, -⟩ | ⟨_, h, -⟩ | ⟨_, k, hk, hpc, h, hops⟩ |
      ⟨_, _, k, hk, hpc, h, -, hops⟩ <;> simp only [Kind.tc.injEq, TcKind.mma.injEq] at h
    · cases h
    · cases h
    · cases h
    · obtain ⟨-, rfl, rfl, rfl⟩ := h
      refine ⟨k, hk, hpc, rfl, rfl, ⟨hat, ?_⟩, hops⟩
      simp only [TmemRow.qkPc] at hpc
      split at hpc <;> omega
    · obtain ⟨h1, -⟩ := h
      omega
  · cases hc'

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hR : TmemRows P L X)
include hp hX hR

/-- **A write of a score-column cell is a QK MMA**: its column is in `[400, 464)` and the
writer is an MMA at `qkPc k` with D at 400. -/
theorem qk_writer {x : EvId} {cell : TcMma.Cell} (hw : TcMma.TmemWrite L X x cell)
    (hc : 400 ≤ cell.column) : ∃ g i k pc s a mask, x = (g, i) ∧ k < 16 ∧ pc = TmemRow.qkPc k ∧
      X.get x = some ⟨pc, .tc (.mma 400 s a mask)⟩ ∧ cell.column < 464 := by
  obtain ⟨-, hcl⟩ := writer_cases hp hX hR hw
  rcases hcl with ⟨k, ⟨pc, s, hk, he, hon, hops⟩, h1, h2⟩ | ⟨b, ⟨pc, s, acc, he, -⟩, hb, -, -, h2⟩ |
    ⟨k, ⟨-, -, hk, -⟩, h1, h2⟩ | ⟨-, h1, -⟩
  · obtain ⟨g, i⟩ := x
    obtain ⟨k', hk', hpc, -⟩ := qk_pc hR hX he
    exact ⟨g, i, k', pc, s, _, _, rfl, hk', hpc, he, h2⟩
  · omega
  · omega
  · omega

/-- **A write of an MMA with D at 400 is in the score columns.** -/
theorem qk_col {x : EvId} {cell : TcMma.Cell} {pc : Nat} {s : TcMma.OperandSpec} {a : Bool}
    {mask : List Nat} (he : X.get x = some ⟨pc, .tc (.mma 400 s a mask)⟩)
    (hw : TcMma.TmemWrite L X x cell) : 400 ≤ cell.column := by
  obtain ⟨-, hcl⟩ := writer_cases hp hX hR hw
  rcases hcl with ⟨k, -, h1, h2⟩ | ⟨b, ⟨pc', s', acc, he', -⟩, hb, -, -, h2⟩ |
    ⟨k, ⟨pc', c, hk, he', -⟩, -, -⟩ | ⟨⟨pc', a', vals, he', -⟩, -, -⟩
  · exact h1
  · rw [he] at he'
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he'
    omega
  · cases get_tc_inj he he'
  · cases get_tc_inj he he'

end

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hT : TmemRows P L X) (hO : MmaOne L X) (hPS : PvStoreOrder L X)
  (hG : SyncGuarded L kernel X) (ht : Tmem.One.Tmem1Facts L X 0)
  (hmd : Tmem.AccessCp.AsyncDoneDealloc L X)
include hp hX hFw hT hO hPS hG ht hmd

/-- **The accumulator source of QK MMA `k ≥ 1`**: QK MMA `k - 1` of the lane. -/
theorem acc_source_qk {g i k : Nat} {s : TcMma.OperandSpec} {mask : List Nat} {cell : TcMma.Cell}
    (he : X.get (g, i) = some ⟨TmemRow.qkPc k, .tc (.mma 400 s true mask)⟩)
    (hk1 : 1 ≤ k) (hk : k < 16) (hr : X.MmaReadCell (g, i) cell) :
    ∃ j < i, (∃ s' acc' mask', X.get (g, j) =
        some ⟨TmemRow.qkPc (k - 1), .tc (.mma 400 s' acc' mask')⟩) ∧
      (∃ r, mmaIssues ((X.tr g).take i) = 24 * r + k ∧
        mmaIssues ((X.tr g).take j) = 24 * r + (k - 1)) ∧
      X.MmaCell (g, j) cell ∧ TcMma.ReadSource L X .acc (g, j) (g, i) cell := by
  obtain ⟨j, hji, ⟨s', a', m', hj⟩, hrr, hbt⟩ := mma_qkPrev hp hX hFw he hk1 hk
  obtain ⟨src, hsrc⟩ := acc_source hp hX hFw hT hO hPS hG ht hmd hr
  have hwr := acc_write hX hT hr
  have hc400 := qk_col hp hX hT he hwr
  obtain ⟨g2, i2, k2, pc2, s2, a2, m2, hgi, hk2, hpc2, he2, -⟩ :=
    qk_writer hp hX hT hsrc.2.1 hc400
  subst hgi
  have hm : X.MmaCell (g2, i2) cell := by
    rcases hsrc.2.1 with hm | ⟨a, vals, sh, jj, ⟨pcs, hst⟩, hjj, hceq⟩ | hcp |
      ⟨sp, ⟨pc', hsh⟩, -⟩
    · exact hm
    · cases get_tc_inj he2 hst
    · obtain ⟨c, cta, index, lane, ⟨pcc, hcg⟩, -⟩ := id hcp
      cases get_tc_inj he2 hcg
    · exact absurd rfl (V5.Cert.no_shift_of_code hX code_noShift hsh sp)
  obtain ⟨hsg, hlt⟩ := acc_mma_prev hp hX hT hO hG hr hsrc hm
  simp only at hsg hlt
  subst hsg
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨d, s0, mask0, row, col, ⟨pc0, he0⟩, hc⟩ := hr
  rw [he] at he0
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he0
  obtain ⟨-, rfl, rfl, -, rfl⟩ := he0
  obtain ⟨kj, hkj, hpcj, -, hmj, -, hopsj⟩ := qk_pc hT hX hj
  subst hmj
  obtain ⟨ki, hki, hpci, -, -, -, hopsi⟩ := qk_pc hT hX he
  have hdd : s.descriptor = s'.descriptor := by
    obtain ⟨-, hd1, -⟩ := hopsi
    obtain ⟨-, hd2, -⟩ := hopsj
    exact Option.some.inj (hd1.symm.trans hd2)
  obtain ⟨hl, hh⟩ := ops_cta hp hg (.inl rfl) hopsi
  obtain ⟨hl', hh'⟩ := ops_cta hp hg (.inl rfl) hopsj
  have hcell : TcMma.resultCell s' 400 row col = some cell := by
    have hlo : s.lowCta = s'.lowCta := hl.trans hl'.symm
    have hhi : s.highCta = s'.highCta := hh.trans hh'.symm
    rw [← hc]
    unfold TcMma.resultCell
    rw [hdd, hlo, hhi]
  have hW : TcMma.TmemWrite L X (g2, j) cell :=
    .inl ⟨400, s', a', [0, 0, 0, 0], row, col, ⟨_, hj⟩,
      writeCell_zeroMask (ops_group (.inl rfl) hopsj) (ops_m64 (.inl rfl) hopsj) hcell⟩
  have hB : TcMma.WriteBefore L X (g2, j) (g2, i) :=
    .inl (TcMma.Before.of_mma_po ⟨_, hj⟩ ⟨_, he⟩ hg rfl hji
      ⟨rfl, by rw [hdd], by rw [hdd], by rw [hl, hl'], by rw [hh, hh']⟩)
  obtain ⟨-, -, -, hlatest, -⟩ := TcMma.readSource_acc.mp hsrc
  have hij : i2 = j := by
    rcases Nat.lt_trichotomy i2 j with h | h | h
    · exfalso
      have hpo : po X (g2, i2) (g2, j) :=
        po_of_not_access rfl h (len_of_get hj) (by rw [hj]; rfl)
      rcases hlatest (g2, j) hW with h1 | h1 | h1 | h1
      · exact absurd (congrArg Prod.snd h1) (by simp only; omega)
      · exact absurd (congrArg Prod.snd h1) (by simp only; omega)
      · exact TcMma.tcStep_acyclic hX hG _ (h1.tcStep.tail (.inl (.single (.inl hpo))))
      · have hB' : TcMma.WriteBefore L X (g2, i) (g2, j) := .inl h1
        exact TcMma.tcStep_acyclic hX hG _ (hB.tcStep.trans hB'.tcStep)
    · exact h
    · exfalso
      have hr2 : 1853 ≤ pc2 ∧ pc2 ≤ 2160 := by
        subst hpc2
        simp only [TmemRow.qkPc]
        split <;> omega
      exact hbt i2 h hlt _ he2 ⟨hr2.1, hr2.2, _, _, _, _, rfl⟩
  subst hij
  exact ⟨i2, hlt, ⟨s', a', [0, 0, 0, 0], hj⟩, hrr, hm, hsrc⟩

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace

end

section

-- domain: consistent
public section

/-! # The A elements of a QK MMA are the query values

Element `t` of row `r` of the A operand of a done QK MMA `k` decodes (`idealMmaElement`) to the
number `q e q h f` of `Pre`'s query tensor, head `h = r % 64`, feature
`f = 128 (k / 4) + 64 (r / 64) + 16 (k % 4) + t`, of the MMA's CTA (`qk_a_elem`): lane `h` of
the Tensor Memory copy holds the features `128 (k / 4) + 16 (k % 4) + t`, lane `64 + h` those
`64` higher. -/

/-! # The A operand bytes of a QK MMA are the query bytes

The A byte `32 r + 2 t + z` of QK MMA `k` (row `r < 128`, element `t < 16`, byte `z < 2`) is the
byte `z` of the bf16 value of head `r % 64` and feature `128 (k / 4) + 64 (r / 64) + 16 (k % 4) +
t` of the query of its CTA (`qk_a_byte`). The byte is the one of the word its read source wrote
(`AReadOk`), the word of copy `k` (the only writer of the cell, `writer_cases`), which is four
bytes of the query tile (`word_byteAt`, `cp_q_byte`). -/

/-! # The bytes a query copy reads are the query values

Source byte `32 r + 2 t + z` of copy `k` (row `r < 128` of the 128-lane copy, element `t < 16`,
byte `z < 2`) is the byte `z` of the bf16 value `q e q h f` of head `h = r % 64` and feature
`f = 128 (k / 4) + 64 (r / 64) + 16 (k % 4) + t` (`cp_q_byte`): the byte of the query tensor load
that wrote it (`q_tload_byte`), once the copy has read it. -/

/-! # The bytes a query load writes

A notified query load `a` of the MMA lane (`mma_qLoad_spec`) has written, for each slot
`(x, y, z)` (feature `x < 64` of head `y < 64`, byte `z < 2`), the byte `z` of the bf16 value
`q (ctaid.y) (ctaid.x) y (64 a + x)` of `Pre`'s query tensor (`q_tload_byte`): the global byte
is in bounds, `Pre` initializes it and no write covers it (`load_source`). Its shared byte is
the swizzled linear byte of that head and feature (`QueryTile.linear`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX TensorDescriptor

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A query load's slot byte**: for a slot `(x, y, z)` the load writes (`writeLoc` is some
location `l`) with the recorded byte `b`, the load's index `a`, the swizzled shared byte of head
`y`, feature `64 a + x`, and `b` is byte `z` of the query value there. -/
theorem q_tload_byte (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : NoUbInner L X) {g k pc al : Nat} {s : TensorCopy.Spec}
    {o : TensorCopy.Observation} (he : X.get (g, k) = some ⟨pc, .tensorIssue al s⟩)
    (hat : MbarRow.MmaAt L g pc) (ho : X.tensor (g, k) = some o) {x y z : Nat} {l : Loc} {b : Byte}
    (hl : TensorCopy.writeLoc s x y z = some l) (hb : TensorCopy.writeByte o x y z = some b) :
    ∃ a < 8, x < 64 ∧ y < 64 ∧ z < 2 ∧
      l = ⟨.shared, g / L.block,
        TensorSwizzle.offset .b128 0 (QueryTile.linear L.sharedBase y (64 * a + x) z)⟩ ∧
      b = (Value.float .bf16 (P.q (ctaidY L g) (ctaidX L g) y (64 * a + x))).byteAt z := by
  obtain ⟨a, ha, hmap, hsb, hrows, horg⟩ := mma_qLoad_spec hp hX hFw he hat
  obtain ⟨⟨addr, pc', hiss⟩, -, -⟩ := hX.tensor _ o ho
  rw [he] at hiss
  obtain ⟨-, hk⟩ := Event.mk.inj (Option.some.inj hiss)
  obtain ⟨hal, hs⟩ := Kind.tensorIssue.inj hk
  subst hal hs
  have hissue : X.TensorIssue (g, k) al o.spec := ⟨pc, he⟩
  obtain ⟨hcx, hcy⟩ := ctaid_lt hp g
  obtain ⟨hx, hy, hz⟩ := QueryTile.q_bounds hmap hl
  have hwl := QueryTile.q_writeLoc (cta := g / L.block) hmap hsb (shared_base_128 hp) hx hy hz
  have hrl := QueryTile.q_readLoc hcx hcy ha hmap horg hrows hx hy hz
  refine ⟨a, ha, hx, hy, hz, (Option.some.inj (hl.symm.trans hwl)), ?_⟩
  have hin := hp.qInput (ctaidY L g) hcy (ctaidX L g) hcx y hy (64 * a + x) (by omega) z hz
  have hsl : ∃ slot, TensorTransfer.slotAt o.spec.descriptor x y z = some slot ∧
      TensorCopy.source o.spec slot = .global
        (P.qBase + 2 * (((ctaidY L g * P.s_q + ctaidX L g) * 64 + y) * 512 + (64 * a + x)) +
          z) := by
    rw [TensorCopy.readLoc_source] at hrl
    cases hsl : TensorTransfer.slotAt o.spec.descriptor x y z with
    | none => simp [hsl] at hrl
    | some slot =>
      refine ⟨slot, rfl, ?_⟩
      cases hsrc : TensorCopy.source o.spec slot with
      | global ad => simp [hsl, hsrc] at hrl; rw [← hrl]
      | fill _ _ _ => simp [hsl, hsrc] at hrl
  obtain ⟨slot, -, hsrc⟩ := hsl
  obtain ⟨-, hnw⟩ := load_source hp hX hFw hnu hissue hsrc
  exact tensor_writeByte_of_initial hX ho hissue hrl hb
    (value := (Value.float .bf16 (P.q (ctaidY L g) (ctaidX L g) y (64 * a + x))).byteAt z)
    (by simpa only [Loc.at, Nat.add_assoc] using hin) hnw

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing PTX.AsyncCopy MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hnu : NoUbInner L X)
include hp hX hFw hR hI hB hnu

/-- **A query copy's source byte is the query value's byte**: the copy `k` of the lane (its source
descriptor is `keyDesc S k`) has read, for source byte `32 r + 2 t + z`, the byte `z` of the bf16
value of head `r % 64` and feature `128 (k / 4) + 64 (r / 64) + 16 (k % 4) + t` of the query of
its CTA. -/
theorem cp_q_byte {g iC pc k r t z : Nat} {c : TcCopy.Spec}
    (hC : X.get (g, iC) = some ⟨pc, .tc (.cp c)⟩) (hk : k < 16)
    (hsrc : c.src = MmaFoot.keyDesc L.sharedBase k) {operands : MmaOperands}
    (hop : X.async.mmaOperands (g, iC) = some operands) (hr : r < 128) (ht : t < 16) (hz : z < 2) :
    operands.a[32 * r + 2 * t + z]? = some (some
      ((Value.float .bf16 (P.q (ctaidY L g) (ctaidX L g) (r % 64)
        (QueryTile.feature k r t))).byteAt z)) := by
  have hat : MmaAt L g pc := cp_mmaAt hp hX hFw hC
  obtain ⟨-, hsh, -, hct⟩ := mma_cp_spec hp hX hFw hC ⟨hat.2.1, hat.2.2⟩
  have hbl : TcCopy.byteLoc c.shape c.src (g / L.block) (32 * r + 2 * t + z) =
      some ⟨.shared, g / L.block, TensorSwizzle.offset .b128 0
        (QueryTile.linear L.sharedBase (r % 64) (QueryTile.feature k r t) z)⟩ := by
    rw [hsh, hsrc]
    exact QueryTile.qcopy_byteLoc hr ht hz
  rw [hsh, hsrc] at hbl
  have hB128 := shared_base_128 hp (L := L)
  obtain ⟨hls, hlc, hlo, hhi⟩ := MmaFoot.copy_foot hB128 hk hbl
  generalize hl : (⟨.shared, g / L.block, TensorSwizzle.offset .b128 0
    (QueryTile.linear L.sharedBase (r % 64) (QueryTile.feature k r t) z)⟩ : Loc) = l at *
  have hloc : MemRow.LocIn L (g / L.block) (.dequant 0) l :=
    ⟨hls, hlc, by simp only [Region.lo]; omega, by simp only [Region.lo, Region.size]; omega⟩
  have hidx : 32 * r + 2 * t + z < 4096 := by omega
  have hf : X.MmaFootprint (g, iC) false (32 * r + 2 * t + z) l := by
    refine Or.inr ⟨c, 0, g / L.block, ⟨pc, hC⟩, rfl, by rw [hct]; rfl, ?_, ?_⟩
    · rw [hsh]
      simp only [TcCpShape.sourceBytes, TcCpShape.rows, TcCpShape.rowBytes]
      omega
    · rw [hsh, hsrc]
      simp only [TcCpShape.sourceBytes, TcCpShape.rows, TcCpShape.rowBytes]
      rw [Nat.mod_eq_of_lt (by omega)]
      exact hbl
  obtain ⟨bo, hoB⟩ := cp_operand_byte hp hX hFw hR hI hB (c := c) ⟨pc, hC⟩ hop
    (k := 32 * r + 2 * t + z) (by rw [hct, hsh]; simp only [List.length_singleton,
      TcCpShape.sourceBytes, TcCpShape.rows, TcCpShape.rowBytes]; omega)
  have hlane : g = mmaLane L X (g / L.block) :=
    laneOn_eq (mmaOne hp hX hFw) hC (fun _ h => by cases h) ⟨hat, mma_cp_on hp hX hFw hC hat⟩
  obtain ⟨jw, pcw, p, acq, sc, hjf, hpoll, -⟩ := UnitHandoff.exists_poll
    (m := mbarLoc L (g / L.block) .qTma) (h := g) (f := iC) (c := 0)
    (mma_cp_qWait hp hX hFw hC hat).ge
  have hw4 : warp L g = 4 := hat.1
  generalize hc : g / L.block = c' at *
  subst hlane
  obtain ⟨iT, pcT, al, x, y, j, s, bT, hT, hwl, hW⟩ :=
    q_tload_write hp hX hFw hR hI hB hpoll hw4 hc hloc
  have hatT := mma_qLoad_at hp hX hFw hw4 hT
  have hq := mma_cp_qWait hp hX hFw hC hat
  have hcov : Acc.Covers { loc := l, size := 1 } l :=
    Acc.covers_at (k := 0) (show 0 < 1 by decide)
  have hrd : X.MemReads (.async (mmaLane L X c', iC) (.mmaRead false (32 * r + 2 * t + z)))
      { loc := l, size := 1 } [some bo] := ⟨some bo, ⟨hf, operands, hop, hoB⟩, rfl, rfl⟩
  have hprior := q_tload_after hp hX hFw hR hI hB hT hatT hC hq ⟨_, true, hW.intent, hcov⟩
    (q := .mmaRead false (32 * r + 2 * t + z)) ⟨_, false, ⟨rfl, rfl, hf⟩, hcov⟩
  have horder : ∀ w a bs, X.MemWrites w a bs → a.Covers l →
      w = .async (mmaLane L X c', iT) (.write (.load x y j)) ∨
        modelCausality L X l w (.async (mmaLane L X c', iT) (.write (.load x y j))) ∨
        modelCausality L X l (.async (mmaLane L X c', iC) (.mmaRead false (32 * r + 2 * t + z)))
          w := by
    intro w a bs hw hcw
    cases hcl : dq_classify hp hX hFw hw.intent hcw hloc with
    | dq hW' hat' hcov' hc' =>
      exact .inr (.inr (q_cp_dq hp hX hFw hR hI hB hC hat hf hls hW' hat' hcov'
        (hc'.trans hc.symm)))
    | stage _ _ hr _ _ _ => exact absurd hr (by decide)
    | tload _ hT' hatT' hrl hc' =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
        q_tload_ww hp hX hFw hT hatT hwl hT' hatT' hrl (hc.trans hc'.symm)
      exact .inl rfl
  have hrb := read_byte_of_ordered_reuse hX hrd (k := 0) Nat.zero_lt_one hW
    (by simpa [Loc.at] using hcov) (by simpa [Loc.at] using hprior)
    (fun w a bs hw' hc' => by simpa [Loc.at] using horder w a bs hw' (by simpa [Loc.at] using hc'))
  have hbo : some bo = some bT := by simpa [wbyte, Loc.at] using hrb
  obtain ⟨o', addr, b', ho', hiss', hwl', hwb, -, hbs, -⟩ := hW
  obtain ⟨pc', hget⟩ := hiss'
  rw [hT] at hget
  obtain ⟨-, hk'⟩ := Event.mk.inj (Option.some.inj hget)
  obtain ⟨-, hs⟩ := Kind.tensorIssue.inj hk'
  subst hs
  have hbb : bT = b' := List.singleton_inj.mp hbs
  obtain ⟨a', ha', hx, hy, hz', hl', hb'⟩ := q_tload_byte hp hX hFw hnu hT hatT ho' hwl hwb
  obtain ⟨-, -, hoff⟩ := Loc.mk.inj (hl.trans hl')
  have hlin := congrArg (TensorSwizzle.offset .b128 0) hoff
  rw [TensorSwizzle.offset_involutive, TensorSwizzle.offset_involutive] at hlin
  have h3 : y = r % 64 ∧ 64 * a' + x = QueryTile.feature k r t ∧ j = z := by
    simp only [QueryTile.linear, QueryTile.feature] at hlin ⊢
    omega
  obtain ⟨rfl, hf2, rfl⟩ := h3
  rw [hoB, Option.some.inj hbo, hbb, hb', hf2]

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
open PTX MbarRow PTX.Kit

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The QK pc is injective in `k`. -/
theorem qkPc_injective {k k' : Nat} (h : TmemRow.qkPc k = TmemRow.qkPc k') : k = k' := by
  simp only [TmemRow.qkPc] at h
  split_ifs at h <;> omega

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hT : TmemRows P L X) (hO : MmaOne L X) (hR : MbarRows P L X) (hI : InitRows L X)
  (hB : Bar0Rows L X) (ht : Tmem.One.Tmem1Facts L X 0) (hmd : Tmem.AccessCp.AsyncDoneDealloc L X)
  (hnu : NoUbInner L X)
include hp hX hFw hT hO hR hI hB ht hmd hnu

/-- **The A operand bytes of a QK MMA**: byte `32 r + 2 t + z` of a done QK MMA `k`'s snapshot is
byte `z` of the bf16 value of the query at head `r % 64`, feature
`QueryTile.feature k r t`, of the MMA's CTA. -/
theorem qk_a_byte {g i k : Nat} {s : TcMma.OperandSpec} {mask : List Nat}
    (he : X.get (g, i) = some ⟨TmemRow.qkPc k, .tc (.mma 400 s (k != 0) mask)⟩) (hk : k < 16)
    {ops : AsyncCopy.MmaOperands} (hops : X.async.mmaOperands (g, i) = some ops)
    {r t z : Nat} (hr : r < 128) (htt : t < 16) (hz : z < 2) :
    ops.a[32 * r + 2 * t + z]? = some (some ((Value.float .bf16
      (P.q (ctaidY L g) (ctaidX L g) (r % 64) (QueryTile.feature k r t))).byteAt z)) := by
  obtain ⟨k', hk', hpc, -, -, -, hs⟩ := qk_pc hT hX he
  obtain rfl : k = k' := qkPc_injective hpc
  have hidx : 32 * r + 2 * t + z < 4096 := by omega
  obtain ⟨cell, hac⟩ := TmemRow.qk_aCell_ex hk hs hidx
  obtain ⟨-, hcell⟩ := TmemRow.qk_aCell_cell hk hs hac
  have hmma : X.MmaACell (g, i) cell := ⟨400, s, _, mask, _, _, ⟨_, he⟩, hac⟩
  obtain ⟨source, value, hsrc, hwr⟩ := a_source hp hX hFw hT hO hR hI hB ht hmd
    (cp_defined hp hX hFw hR hI hB) hmma
  have hwr0 := hwr
  obtain ⟨gs, ic⟩ := source
  obtain ⟨hcta, hcl⟩ := writer_cases hp hX hT hwr.tmemWrite
  have hcol : cell.column = 256 + 8 * k + (32 * r + 2 * t + z) % 32 / 4 := by rw [hcell]
  rcases hcl with ⟨k1, -, h1, -⟩ | ⟨b, -, hb, hb2, h1, h2⟩ |
    ⟨k1, ⟨pc', c, hk1, he', hon', haddr, hsh'⟩, h1, h2⟩ | ⟨-, h1, -⟩
  · omega
  · omega
  swap
  · omega
  obtain rfl : k1 = k := by omega
  have hr' := hon'.1.2
  have hsrcK := mma_cp_addr hp hX hFw he' hr' haddr
  have hfmt := mma_cp_fmt hp hX hFw he' hr'
  obtain ⟨-, hsh2, -, hct2⟩ := mma_cp_spec hp hX hFw he' hr'
  have hcpv : TcMma.CpValue X (gs, ic) cell value := by
    rcases hwr with h | ⟨a, vals, sh, j, ⟨pcS, hS⟩, -⟩ | h |
        ⟨_, _, ⟨⟨s2, ⟨pcS, hS⟩, -⟩, -, -, -⟩, -⟩
    · obtain ⟨d, s', acc, mask', pcM, hM⟩ := h.mmaIssue
      cases get_tc_inj he' hM
    · cases get_tc_inj he' hS
    · exact h
    · cases get_tc_inj he' hS
  obtain ⟨c0, kk, cta, opsC, row, col, lane, ⟨pc0, hC0⟩, hctk, hopC, hrow, hcolC, hlane, hcellEq,
    hword⟩ := hcpv
  obtain rfl : c0 = c := TcKind.cp.inj (get_tc_inj hC0 he')
  rw [hct2] at hctk
  obtain ⟨rfl, hctE⟩ : kk = 0 ∧ gs / L.block = cta := by
    cases kk with
    | zero => exact ⟨rfl, by simpa using hctk⟩
    | succ n => simp at hctk
  rw [hsh2] at hrow hcolC hlane hword
  rw [hsh2, haddr] at hcellEq
  simp only [TcCpShape.rows, TcCpShape.rowBytes] at hrow hcolC
  simp [TcCpShape.lanes] at hlane
  simp only [TcCopy.cell, TcCpShape.rowBytes] at hcellEq
  have e1 : (256 + 8 * k1) / 2 ^ 16 = 0 := Nat.div_eq_of_lt (by omega)
  have e2 : (256 + 8 * k1) % 2 ^ 16 = 256 + 8 * k1 := Nat.mod_eq_of_lt (by omega)
  rw [e1, e2] at hcellEq
  have hcc := hcell.symm.trans hcellEq
  simp only [TcMma.Cell.mk.injEq] at hcc
  obtain ⟨hcc1, hcc2, hcc3⟩ := hcc
  have hrowr : row = r := by omega
  have hcolr : col = (32 * r + 2 * t + z) % 32 / 4 := by omega
  rw [TcCopy.cpWord_none hfmt, Nat.zero_mul, List.drop_zero, hsh2] at hword
  have hbytes : ∀ u < 4, ∃ f x w, opsC.a.getD (row * 32 + 4 * col + u) none =
      some ((Value.float f x).byteAt w) := by
    intro u hu
    refine ⟨.bf16, P.q (ctaidY L gs) (ctaidX L gs) (r % 64)
      (QueryTile.feature k1 r ((4 * col + u) / 2)), (4 * col + u) % 2, ?_⟩
    have := cp_q_byte hp hX hFw hR hI hB hnu hC0 hk hsrcK hopC (r := r) (t := (4 * col + u) / 2)
      (z := (4 * col + u) % 2) (by omega) (by omega) (by omega)
    rw [List.getD_eq_getElem?_getD]
    rw [show row * 32 + 4 * col + u = 32 * r + 2 * ((4 * col + u) / 2) + (4 * col + u) % 2 by
      omega, this]
    rfl
  obtain ⟨hb4, hall⟩ := word_byteAt hword hbytes
  obtain ⟨f, x, w, hg, hv⟩ := hall ((32 * r + 2 * t + z) % 4) (by omega)
  have hspec := cp_q_byte hp hX hFw hR hI hB hnu hC0 hk hsrcK hopC (r := r) (t := t) (z := z)
    hr htt hz
  have hg' : opsC.a.getD (row * 32 + 4 * col + (32 * r + 2 * t + z) % 4) none =
      some ((Value.float f x).byteAt w) := hg
  rw [List.getD_eq_getElem?_getD, show row * 32 + 4 * col + (32 * r + 2 * t + z) % 4 =
    32 * r + 2 * t + z by omega, hspec, Option.getD_some] at hg'
  have hpos : (32 * r + 2 * t + z) % 4 < value.bytes := by rw [hb4]; omega
  have hread := hX.tcRead.2 (g, i) (32 * r + 2 * t + z) cell ((32 * r + 2 * t + z) % 4)
    (gs, ic) value ops ⟨400, s, _, mask, ⟨_, he⟩, hac⟩ hsrc hwr0 hops hpos
  have hsame : gs / L.block = g / L.block := by
    obtain ⟨hlo, hhi⟩ := ops_cta hp (V5.Frame.lt_of_get hX he) (.inl rfl) hs
    rw [← hcta, hcell]
    split <;> assumption
  rw [hread, hv, Option.some.inj hg'.symm]
  simp only [ctaidX, ctaidY, ctaOf, hsame]

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
open PTX MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hT : TmemRows P L X) (hO : MmaOne L X) (hR : MbarRows P L X) (hI : InitRows L X)
  (hB : Bar0Rows L X) (ht : Tmem.One.Tmem1Facts L X 0) (hmd : Tmem.AccessCp.AsyncDoneDealloc L X)
  (hnu : NoUbInner L X)
include hp hX hFw hT hO hR hI hB ht hmd hnu

/-- **The A element of a QK MMA** is the query value. -/
theorem qk_a_elem {g i k : Nat} {s : TcMma.OperandSpec} {mask : List Nat}
    (he : X.get (g, i) = some ⟨TmemRow.qkPc k, .tc (.mma 400 s (k != 0) mask)⟩) (hk : k < 16)
    {ops : AsyncCopy.MmaOperands} (hops : X.async.mmaOperands (g, i) = some ops)
    {r t : Nat} (hr : r < 128) (htt : t < 16) :
    Assumption.idealMmaElement (.f16 .bf16 .f32) .a ops.a r t =
      .ok (P.q (ctaidY L g) (ctaidX L g) (r % 64) (QueryTile.feature k r t)) := by
  apply Result.bf16MmaElement_of_bytes
  have h0 := qk_a_byte hp hX hFw hT hO hR hI hB ht hmd hnu he hk hops hr htt (z := 0) (by omega)
  have h1 := qk_a_byte hp hX hFw hT hO hR hI hB ht hmd hnu he hk hops hr htt (z := 1) (by omega)
  rw [show 32 * r + 2 * t + 0 = 2 * (r * 16 + t) by omega] at h0
  rw [show 32 * r + 2 * t + 1 = 2 * (r * 16 + t) + 1 by omega] at h1
  rw [TcMma.take_two h0 h1]
  rfl

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace

end

section

-- domain: valid-rows
public section

/-! # The result of QK MMA 15 at a cell is the sum of the products of the lane's features

The chain of QK MMA 15 of block `r` at a cell (`qk_chain`) is the sum over the MMAs `k < 16` and
the elements `t < 16` of the product of the A element (the query value of head `lane % 64`,
feature `QueryTile.feature k lane t`, `qk_a_elem`) and the B element (the dequantized value of the
block's slot `column - 400` at the same feature, `qk_b_slot`, for a valid slot): `qk_cell_sum`.
Each MMA of the chain is the one of the same block (`24 r + k`). -/

/-! # The B elements of a QK MMA are the slot's dequantized values

B element `(col, t)` of QK MMA `k` of block `d` (`col < 128`, `t < 16`) is the bf16 number
`e4m3Val x * ue8m0Val b` of the chunk store of the use (`dq_b_elem`); the byte is the chunk
`(8 (y % 16) + F % 64 / 8, y / 16, F / 64)` of the dequantizer lane, byte `2 (F % 8)`, where
`y = col % 64` is the token and `F` the feature (`qk_b_addr`, `dqChunk_inj`). The store is of use
`d / 2` of tile `d % 2`, so its block is `d`, and `dq_store_slot` gives the value of the slot at
position `y` of block `d` when that slot is valid (`qk_b_slot`). -/

/-! # The QK chain: the result of QK MMA `k` is the sum of the products of slots `0 .. k`

QK MMA `k` of a block accumulates the result of QK MMA `k - 1` of the same block at the same cell
(`acc_source_qk`), and QK MMA 0 overwrites. With the value of one result (`mma_result_sum`) this
gives, by induction on `k`, `QkChain`: the result at a cell is the single-precision number
`Σ_{k' ≤ k} Σ_{t < 16} x_{k'} t y_{k'} t`, the terms `x`, `y` the decoded operand elements of the
MMAs `0 .. k` of one block (`QkTerm`: the MMA's own A row and B column of the cell). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
open PTX MbarRow

noncomputable section

/-- **One term of the chain**: QK MMA `k` at event `(g, j)` has the operand snapshot `ops`, the
cell is its output `(row, col)`, and `a` is the sum of the sixteen products of the decoded
elements of its A row and its B column. -/
@[expose]
def QkTerm (X : Execution) (g j k : Nat) (cell : TcMma.Cell) (a : ℝ) : Prop :=
  ∃ (s : TcMma.OperandSpec) (ops : AsyncCopy.MmaOperands) (row col : Nat) (x y : Nat → ℝ),
    X.get (g, j) = some ⟨TmemRow.qkPc k, .tc (.mma 400 s (k != 0) [0, 0, 0, 0])⟩ ∧
    X.async.mmaOperands (g, j) = some ops ∧
    TcMma.writeCell s 400 [0, 0, 0, 0] row col = some cell ∧
    (∀ t < 16, Assumption.idealMmaElement (.f16 .bf16 .f32) .a ops.a
      (TcMma.operandRow s.descriptor row col) t = .ok (x t)) ∧
    (∀ t < 16, Assumption.idealMmaElement (.f16 .bf16 .f32) .b ops.b col t = .ok (y t)) ∧
    a = ∑ t ∈ Finset.range 16, x t * y t

/-- **The chain of a result**: the events `j 0 < … < j k = i` of the lane (the MMA issues
`24 r + 0 … 24 r + k` of one block `r`), their terms `a k'`, and the value
`Σ_{k' ≤ k} a k'`. -/
@[expose]
def QkChain (X : Execution) (g i k : Nat) (cell : TcMma.Cell) (v : Value) : Prop :=
  ∃ (j : Nat → Nat) (a : Nat → ℝ), j k = i ∧ (∀ k' ≤ k, QkTerm X g (j k') k' cell (a k')) ∧
    (∀ k' < k, j k' < j (k' + 1)) ∧
    (∃ r, ∀ k' ≤ k, mmaIssues ((X.tr g).take (j k')) = 24 * r + k') ∧
    v = .float .f32 (∑ k' ∈ Finset.range (k + 1), a k')

private theorem qkPc_inj {k k' : Nat} (h : TmemRow.qkPc k = TmemRow.qkPc k') : k = k' := by
  simp only [TmemRow.qkPc] at h
  split_ifs at h <;> omega

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hT : TmemRows P L X) (hO : MmaOne L X) (hPS : PvStoreOrder L X)
  (hG : SyncGuarded L kernel X) (ht : Tmem.One.Tmem1Facts L X 0)
  (hmd : Tmem.AccessCp.AsyncDoneDealloc L X) (hE : QkElements X) (b : EvId)
  (hold : ∀ i src old cell, (i = b ∨ Relation.TransGen (TcMma.TcStep L X) i b) →
      Relation.TransGen (TcMma.TcStep L X) src i →
      ((X.async.mmaDone src = true ∧ TcMma.Result L Assumptions.all X src cell old) ∨
        TcMma.StoreValue L X src cell old) → ∃ r : ℝ, valFloat .f32 old = .ok r)
include hp hX hFw hT hO hPS hG ht hmd hE hold

/-- **The QK chain**: a done QK MMA `k` of the lane at event `(g, i)`, with its result at a
cell, has the chain of slots `0 .. k`. -/
theorem qk_chain {g : Nat} : ∀ k, k < 16 → ∀ {i : Nat} {s : TcMma.OperandSpec} {mask : List Nat}
    {cell : TcMma.Cell} {v : Value},
    X.get (g, i) = some ⟨TmemRow.qkPc k, .tc (.mma 400 s (k != 0) mask)⟩ →
    X.async.mmaDone (g, i) = true → TcMma.Result L Assumptions.all X (g, i) cell v →
    ((g, i) = b ∨ Relation.TransGen (TcMma.TcStep L X) (g, i) b) →
    QkChain X g i k cell v := by
  intro k
  induction k with
  | zero =>
    intro hk i s mask cell v he hd hr hb
    obtain ⟨d, s', acc, mask', row, col, ops, x, y, prev, hi, hpos, hops, hx, hy, hv, hprev⟩ :=
      mma_result_sum hp hX hT hO hG (hE g i _ s _ mask he)
        (fun src old hdep h => hold (g, i) src old cell hb hdep h) hd hr
    obtain ⟨pc, he'⟩ := id hi
    rw [he] at he'
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he'
    obtain ⟨-, rfl, rfl, rfl, rfl⟩ := he'
    obtain ⟨-, -, -, -, hm0, -⟩ := qk_pc hT hX he
    subst hm0
    obtain ⟨-, hp0⟩ := hprev.resolve_right (by simp)
    obtain ⟨r, hr⟩ := mma_qkCount hp hX hFw he hk
    refine ⟨fun _ => i, fun _ => ∑ t ∈ Finset.range 16, x t * y t, rfl, fun k' hk' => ?_,
      fun k' h => absurd h (by omega), ⟨r, fun k' hk' => ?_⟩, ?_⟩
    · obtain rfl : k' = 0 := by omega
      exact ⟨s, ops, row, col, x, y, he, hops, hpos, hx, hy, rfl⟩
    · obtain rfl : k' = 0 := by omega
      simpa using hr
    · rw [hv, hp0]
      simp
  | succ k ih =>
    intro hk i s mask cell v he hd hr hb
    obtain ⟨d, s', acc, mask', row, col, ops, x, y, prev, hi, hpos, hops, hx, hy, hv, hprev⟩ :=
      mma_result_sum hp hX hT hO hG (hE g i _ s _ mask he)
        (fun src old hdep h => hold (g, i) src old cell hb hdep h) hd hr
    obtain ⟨pc, he'⟩ := id hi
    rw [he] at he'
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he'
    obtain ⟨-, rfl, rfl, rfl, rfl⟩ := he'
    obtain ⟨-, -, -, -, hm0, -⟩ := qk_pc hT hX he
    subst hm0
    have hacc : ((k + 1) != 0) = true := by simp
    rw [hacc] at he hprev
    obtain ⟨-, src, old, hsrc, hold', hpv⟩ := hprev.resolve_left (by simp)
    have hrd : X.MmaReadCell (g, i) cell :=
      ⟨_, _, _, row, col, hi, TcMma.writeCell_resultCell hpos⟩
    obtain ⟨j, hji, ⟨s2, a2, m2, hj⟩, hrr, hmc, hsrc'⟩ :=
      acc_source_qk hp hX hFw hT hO hPS hG ht hmd (k := k + 1) he (by omega) hk hrd
    have hsj : src = (g, j) := TcMma.readSource_unique hX hG hsrc hsrc'
    subst hsj
    have hdj := acc_mma_done hp hX hT hO hG hd hrd hsrc' hmc
    have hb' : (g, j) = b ∨ Relation.TransGen (TcMma.TcStep L X) (g, j) b := by
      rcases hb with h | h
      · exact .inr (h ▸ hsrc'.2.2.1.tcStep)
      · exact .inr (hsrc'.2.2.1.tcStep.trans h)
    rcases hold' with hres | ⟨a3, vals, sh, jj, ⟨pcs, hst⟩, -, -⟩
    · have hkk : k + 1 - 1 = k := by omega
      rw [hkk] at hj
      obtain ⟨k3, -, hpc3, ha3, -⟩ := qk_pc hT hX hj
      obtain rfl := qkPc_inj hpc3
      rw [ha3] at hj
      obtain ⟨jf, af, hjf, hterms, hmono, ⟨r, hr'⟩, hold2⟩ :=
        ih (by omega) (s := s2) (mask := m2) hj hdj hres hb'

      obtain ⟨r0, hr0, hr1⟩ := hrr
      have hrj := hr' k le_rfl
      rw [hjf] at hrj
      have hrr0 : r = r0 := by omega
      subst hrr0
      have hpr : prev = ∑ k' ∈ Finset.range (k + 1), af k' := by
        rw [hold2] at hpv
        simp [valFloat] at hpv
        exact (Except.ok.inj hpv).symm
      refine ⟨fun k' => if k' = k + 1 then i else jf k',
        fun k' => if k' = k + 1 then ∑ t ∈ Finset.range 16, x t * y t else af k',
        by simp, fun k' hk' => ?_, fun k' hk' => ?_, ⟨r, fun k' hk' => ?_⟩, ?_⟩
      · by_cases h : k' = k + 1
        · subst h
          simp only [ite_true]
          exact ⟨s, ops, row, col, x, y, by rw [hacc]; exact he, hops, hpos, hx, hy, rfl⟩
        · simp only [h, ite_false]
          exact hterms k' (by omega)
      · by_cases h : k' = k
        · subst h
          simp only [hjf, ite_true, show k' ≠ k' + 1 by omega, ite_false]
          exact hji
        · simp only [show k' ≠ k + 1 by omega, show k' + 1 ≠ k + 1 by omega, ite_false]
          exact hmono k' (by omega)
      · by_cases h : k' = k + 1
        · subst h
          simpa using hr0
        · simp only [h, ite_false]
          exact hr' k' (by omega)
      · have hs : ∑ k' ∈ Finset.range (k + 1), (if k' = k + 1 then
            (∑ t ∈ Finset.range 16, x t * y t) else af k') = ∑ k' ∈ Finset.range (k + 1), af k' :=
          Finset.sum_congr rfl fun k' hk' => by
            simp only [Finset.mem_range] at hk'
            simp [show k' ≠ k + 1 by omega]
        rw [hv, hpr, Finset.sum_range_succ _ (k + 1), hs, add_comm]
        simp
    · cases get_tc_inj hj hst

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow PTX.AsyncCopy MmaFoot

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : DequantInputs L X)
  (hRaw : RawInputs L X) (hNc : CoordInputs L X)
  (hv : ∀ h k, NoUbBefore X h k → DqValid X h k)
include hp hX hFw hR hI hB hN hRaw hNc hv

/-- **A QK MMA's B element is the slot's dequantized value** (valid data): for the block `d` of the
MMA, B element `(col, t)` of QK MMA `k` is a number, which is `slotValue` of the slot at position
`col % 64` of block `d`, feature `QueryTile.feature k col t`, when that slot is valid. -/
theorem qk_b_slot {g i pc : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    {ops : MmaOperands} (he : X.get (g, i) = some ⟨pc, .tc (.mma 400 s acc mask)⟩)
    (hat : MbarRow.MmaAt L g pc) (hops : X.async.mmaOperands (g, i) = some ops) {col t : Nat}
    (hc : col < 128) (ht : t < 16) :
    ∃ d k, k < 16 ∧ mmaIssues ((X.tr g).take i) = 24 * d + k ∧
      ∃ y : ℝ, Assumption.idealMmaElement (.f16 .bf16 .f32) .b ops.b col t = .ok y ∧
        (slotValid P (ctaidY L g) (ctaidX L g) (w0BlockExtra P (ctaidY L g) d)
            (w0BlockSlot P (ctaidY L g) d (col % 64)) →
          y = slotValue P (ctaidY L g) (ctaidX L g) (w0BlockExtra P (ctaidY L g) d)
            (w0BlockSlot P (ctaidY L g) d (col % 64)) (QueryTile.feature k col t)) := by
  obtain ⟨d, k, hk16, hiss, hD, hsb, hlow, hall⟩ := mma_qkB hp hX hFw he hat
  have hS1024 : L.sharedBase % 1024 = 0 := hp.sharedBase ▸ hp.sharedAlignment
  have hb2 : d % 2 < 2 := Nat.mod_lt _ (by decide)
  obtain ⟨hmu, -⟩ := hall ⟨d % 2, hb2⟩ rfl
  have hu' : ringUses 2 (d % 2) d = d / 2 := V5.ringUses_here rfl hb2
  have hF : QueryTile.feature k col t < 512 := by simp only [QueryTile.feature]; omega
  have hl : s.byteLoc .b (2 * (col * 16 + t)) = some ⟨.shared, s.lowCta,
      TensorSwizzle.offset .b128 0 (QueryTile.linear (L.sharedBase + 65536 * (d % 2))
        (col % 64) (QueryTile.feature k col t) 0)⟩ := by
    have := QueryTile.qk_b_loc hD hsb hc ht (z := 0) (by omega)
    rwa [show 32 * col + 2 * t + 0 = 2 * (col * 16 + t) by omega] at this
  have hadr := QueryTile.qk_b_addr (Bt := L.sharedBase + 65536 * (d % 2)) (k := k) (col := col)
    (t := t) (z := 0) (by omega) (by omega)
  have hi0 : 8 * (col % 64 % 16) + QueryTile.feature k col t % 64 / 8 < 128 := by omega
  have hlt0 := MemRow.dqChunk_lt (i := 8 * (col % 64 % 16) + QueryTile.feature k col t % 64 / 8)
    (r := col % 64 / 16) (s := QueryTile.feature k col t / 64) hi0 (by omega) (by omega)
  have hal0 := MemRow.dqChunk_al (i := 8 * (col % 64 % 16) + QueryTile.feature k col t % 64 / 8)
    (r := col % 64 / 16) (s := QueryTile.feature k col t / 64) hi0
  have hlg : MemRow.LocIn L (g / L.block) (.dequant ⟨d % 2, hb2⟩) ⟨.shared, s.lowCta,
      TensorSwizzle.offset .b128 0 (QueryTile.linear (L.sharedBase + 65536 * (d % 2))
        (col % 64) (QueryTile.feature k col t) 0)⟩ := by
    refine ⟨rfl, hlow, ?_, ?_⟩ <;> simp only [Region.lo, Region.size] <;> rw [hadr] <;> omega
  obtain ⟨x, hx, h, k2, pcw, ac, bs, bw, r, s', j, hW, hpcw, hcta, hws, harr, hcov, hj8, hladdr,
      hxval⟩ := dq_b_elem hp hX hFw hR hI hB hN hv he hat hops (n := col * 16 + t)
    (by rw [hD]; rfl) (by rw [hsb]; simp only [keyDesc]; exact ⟨by omega, trivial, trivial⟩) hl
    hlg hmu
  have hA : ac.loc.addr =
      L.sharedBase + ((Region.dequant bw).lo + MemRow.dqChunk (h % 128) r s') := by
    rw [hws.1]; rfl
  have hL2 : TensorSwizzle.offset .b128 0 (QueryTile.linear (L.sharedBase + 65536 * (d % 2))
      (col % 64) (QueryTile.feature k col t) 0) = ac.loc.addr + 2 * j := hladdr
  rw [hadr, hA] at hL2
  have hltr := MemRow.dqChunk_lt (i := h % 128) (r := r) (s := s') (Nat.mod_lt _ (by decide))
    r.isLt s'.isLt
  have hal1 := MemRow.dqChunk_al (i := h % 128) (r := r) (s := s') (Nat.mod_lt _ (by decide))
  simp only [Region.lo] at hL2
  have hbwl := bw.isLt
  obtain ⟨hbv, hch, hjj⟩ : bw.val = d % 2 ∧
      MemRow.dqChunk (h % 128) r s' = MemRow.dqChunk
        (8 * (col % 64 % 16) + QueryTile.feature k col t % 64 / 8) (col % 64 / 16)
        (QueryTile.feature k col t / 64) ∧ j = QueryTile.feature k col t % 8 := by omega
  obtain ⟨hi', hr', hs'⟩ := MemRow.dqChunk_inj (Nat.mod_lt _ (by decide)) hi0 r.isLt
    (by omega) hch
  have hbw : bw = ⟨d % 2, hb2⟩ := Fin.ext hbv
  subst hbw
  have hW' : X.get (h, k2) = some ⟨dqStorePc r s', .wr ac bs⟩ := hpcw ▸ hW
  have harr' : arrivals (mbarLoc L (h / L.block) (.dequantReady ⟨d % 2, hb2⟩))
      ((X.tr h).take k2) = d / 2 := by
    rw [hcta, harr]; exact hu'
  have hslot := dq_store_slot hp hX hFw hR hI hB hRaw (noUbInner hX) hNc r.isLt
    s'.isLt hW' (hv h k2 (noUbBefore_of_get hX hW')) hws harr' (j := j) hj8
  refine ⟨d, k, hk16, hiss, x, Result.bf16MmaElement_of_bytes hx, fun hvalid => ?_⟩
  have e1 : 2 * (d / 2) + d % 2 = d := by omega
  have e2 : h % 128 / 8 + 16 * r.val = col % 64 := by omega
  have e3 : ctaidY L h = ctaidY L g := by simp only [ctaidY, ctaOf, hcta]
  have e4 : ctaidX L h = ctaidX L g := by simp only [ctaidX, ctaOf, hcta]
  have e5 : 64 * s'.val + 8 * (h % 8) + j = QueryTile.feature k col t := by omega
  simp only [e1, e2, e3, e4, e5] at hslot
  exact hxval.trans (hslot hvalid)

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
open PTX MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hT : TmemRows P L X) (hO : MmaOne L X) (hR : MbarRows P L X)
  (hI : InitRows L X) (hB : Bar0Rows L X) (hN : DequantInputs L X)
  (hRaw : RawInputs L X) (hNc : CoordInputs L X)
  (hv : ∀ h k, NoUbBefore X h k → DqValid X h k)
  (hPS : PvStoreOrder L X) (hG : SyncGuarded L kernel X)
  (ht : Tmem.One.Tmem1Facts L X 0) (hmd : Tmem.AccessCp.AsyncDoneDealloc L X)
  (hE : QkElements X) (b : EvId)
  (hold : ∀ i src old cell, (i = b ∨ Relation.TransGen (TcMma.TcStep L X) i b) →
      Relation.TransGen (TcMma.TcStep L X) src i →
      ((X.async.mmaDone src = true ∧ TcMma.Result L Assumptions.all X src cell old) ∨
        TcMma.StoreValue L X src cell old) → ∃ r : ℝ, valFloat .f32 old = .ok r)
include hp hX hFw hT hO hR hI hB hN hRaw hNc hv hPS hG ht hmd hE hold

/-- **The result of QK MMA 15 of block `r` at a cell**: the sum over the sixteen MMAs and elements
of the query value times the slot's value, at the feature of the cell's lane, for a valid slot. -/
theorem qk_cell_sum {g i r : Nat} {s : TcMma.OperandSpec} {mask : List Nat} {cell : TcMma.Cell}
    {v : Value} (he : X.get (g, i) = some ⟨TmemRow.qkPc 15, .tc (.mma 400 s true mask)⟩)
    (hd : X.async.mmaDone (g, i) = true) (hr : TcMma.Result L Assumptions.all X (g, i) cell v)
    (hb : (g, i) = b ∨ Relation.TransGen (TcMma.TcStep L X) (g, i) b)
    (hiss : mmaIssues ((X.tr g).take i) = 24 * r + 15)
    (hvalid : slotValid P (ctaidY L g) (ctaidX L g) (w0BlockExtra P (ctaidY L g) r)
      (w0BlockSlot P (ctaidY L g) r (cell.column - 400))) :
    v = .float .f32 (∑ k ∈ Finset.range 16, ∑ t ∈ Finset.range 16,
      P.q (ctaidY L g) (ctaidX L g) (cell.lane % 64) (QueryTile.feature k cell.lane t) *
        slotValue P (ctaidY L g) (ctaidX L g) (w0BlockExtra P (ctaidY L g) r)
          (w0BlockSlot P (ctaidY L g) r (cell.column - 400))
          (QueryTile.feature k cell.lane t)) := by
  obtain ⟨j, a, hj, hterm, -, ⟨r', hcnt0⟩, hval⟩ :=
    qk_chain hp hX hFw hT hO hPS hG ht hmd hE b hold 15 (by omega) he hd hr hb
  have hrr : r' = r := by
    have := hcnt0 15 le_rfl
    rw [hj, hiss] at this
    omega
  have hcnt : ∀ k' ≤ 15, mmaIssues ((X.tr g).take (j k')) = 24 * r + k' := hrr ▸ hcnt0
  rw [hval]
  congr 1
  refine Finset.sum_congr rfl fun k' hk' => ?_
  have hk16 : k' < 16 := by simpa using hk'
  obtain ⟨s', ops, row, col, x, y, he', hops, hpos, hx, hy, hsum⟩ := hterm k' (by omega)
  obtain ⟨_, -, -, -, -, hon, hmo⟩ := qk_pc hT hX he'
  have hD : s'.descriptor = MmaFoot.qkD := MmaFoot.qkD_eq hmo.2.1
  obtain ⟨hrow, hcol, hlane, hcolumn, hopr⟩ := MmaFoot.qk_cell_geom hD hpos
  have hcl : cell.column - 400 = col % 64 := by omega
  rw [hsum]
  refine Finset.sum_congr rfl fun t htm => ?_
  have htt : t < 16 := by simpa using htm
  have hfe : QueryTile.feature k' col t = QueryTile.feature k' cell.lane t := by
    simp only [QueryTile.feature]
    omega
  have hxe := qk_a_elem hp hX hFw hT hO hR hI hB ht hmd (noUbInner hX) he' hk16 hops
    (r := TcMma.operandRow s'.descriptor row col) (by omega) htt
  obtain ⟨d, kk, hkk16, hcn, yy, hyy, hyv⟩ :=
    qk_b_slot hp hX hFw hR hI hB hN hRaw hNc hv he' hon.1 hops hcol htt
  have hdr : d = r ∧ kk = k' := by
    have := hcnt k' (by omega)
    omega
  obtain ⟨rfl, rfl⟩ := hdr
  have hxv := hx t htt
  have hyv' := hy t htt
  rw [hxe] at hxv
  rw [hyy] at hyv'
  rw [← Except.ok.inj hxv, ← Except.ok.inj hyv']
  have hvv := hyv (by rw [hcl] at hvalid; exact hvalid)
  rw [hopr, hvv, hfe, hcl]

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace

end
end
end
end
end

section
-- domain: valid-rows
public section

/-! # The B elements of a PV MMA are the slots' dequantized values

B element `(col, kk)` of PV MMA `k'` of block `d` (`col < 256`, `kk < 16`) is the bf16 number
`e4m3Val x * ue8m0Val b` of the chunk store of the use (`dq_b_elem`); its byte is the chunk
`(8 kk + F % 64 / 8, k' / 2, F / 64)` of the dequantizer lane, byte `2 (F % 8)`, `F = 256 (k' % 2)
+ col` the feature (`pv_b_addr`, `dqChunk_inj`): the token is the slot `16 (k' / 2) + kk` of block
`d`, and `dq_store_slot` gives its value at feature `F` when the slot is valid (`pv_b_slot`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow PTX.AsyncCopy MmaFoot

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : DequantInputs L X)
  (hRaw : RawInputs L X) (hNc : CoordInputs L X)
  (hv : ∀ h k, NoUbBefore X h k → DqValid X h k)
include hp hX hFw hR hI hB hN hRaw hNc hv

/-- **A PV MMA's B element is the slot's dequantized value** (valid data): for the block `d` and
step `k'` of the MMA, B element `(col, kk)` is a number, which is `slotValue` of the slot
`16 (k' / 2) + kk` of block `d`, feature `256 (k' % 2) + col`, when that slot is valid. -/
theorem pv_b_slot {g i pc bb : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    {ops : MmaOperands} (he : X.get (g, i) = some ⟨pc, .tc (.mma bb s acc mask)⟩)
    (hat : MbarRow.MmaAt L g pc) (hbb : bb < 256)
    (hops : X.async.mmaOperands (g, i) = some ops) {col kk : Nat} (hc : col < 256)
    (hkk : kk < 16) :
    ∃ d k', k' < 8 ∧ pc = TmemRow.pvPc k' ∧ mmaIssues ((X.tr g).take i) = 24 * d + 16 + k' ∧
      ∃ y : ℝ, Assumption.idealMmaElement (.f16 .bf16 .f32) .b ops.b col kk = .ok y ∧
        (slotValid P (ctaidY L g) (ctaidX L g) (w0BlockExtra P (ctaidY L g) d)
            (w0BlockSlot P (ctaidY L g) d (16 * (k' / 2) + kk)) →
          y = slotValue P (ctaidY L g) (ctaidX L g) (w0BlockExtra P (ctaidY L g) d)
            (w0BlockSlot P (ctaidY L g) d (16 * (k' / 2) + kk)) (256 * (k' % 2) + col)) := by
  obtain ⟨d, k, hk8, hpc, -, hiss, -, hD, haT, -, -, hsb, hlow, hall⟩ :=
    mma_pvAt hp hX hFw he hat hbb
  have hS1024 : L.sharedBase % 1024 = 0 := hp.sharedBase ▸ hp.sharedAlignment
  have hb2 : d % 2 < 2 := Nat.mod_lt _ (by decide)
  obtain ⟨hmu, -⟩ := hall ⟨d % 2, hb2⟩ rfl
  have hu' : ringUses 2 (d % 2) d = d / 2 := V5.ringUses_here rfl hb2
  have hl : s.byteLoc .b (2 * (col * 16 + kk)) = some ⟨.shared, s.lowCta,
      TensorSwizzle.offset .b128 0 (QueryTile.linear (L.sharedBase + 65536 * (d % 2))
        (16 * (k / 2) + kk) (256 * (k % 2) + col) 0)⟩ := by
    have := QueryTile.pv_b_loc hD hsb hc hkk (z := 0) (by omega)
    rwa [show 32 * col + 2 * kk + 0 = 2 * (col * 16 + kk) by omega] at this
  have hadr := QueryTile.pv_b_addr (Bt := L.sharedBase + 65536 * (d % 2)) (k := k) (col := col)
    (kk := kk) (z := 0) (by omega) hkk (by omega)
  have hi0 : 8 * kk + (256 * (k % 2) + col) % 64 / 8 < 128 := by omega
  have hlt0 := MemRow.dqChunk_lt (i := 8 * kk + (256 * (k % 2) + col) % 64 / 8)
    (r := k / 2) (s := (256 * (k % 2) + col) / 64) hi0 (by omega) (by omega)
  have hal0 := MemRow.dqChunk_al (i := 8 * kk + (256 * (k % 2) + col) % 64 / 8)
    (r := k / 2) (s := (256 * (k % 2) + col) / 64) hi0
  have hlg : MemRow.LocIn L (g / L.block) (.dequant ⟨d % 2, hb2⟩) ⟨.shared, s.lowCta,
      TensorSwizzle.offset .b128 0 (QueryTile.linear (L.sharedBase + 65536 * (d % 2))
        (16 * (k / 2) + kk) (256 * (k % 2) + col) 0)⟩ := by
    refine ⟨rfl, hlow, ?_, ?_⟩ <;> simp only [Region.lo, Region.size] <;> rw [hadr] <;> omega
  obtain ⟨x, hx, h, k2, pcw, ac, bs, bw, r, s', j, hW, hpcw, hcta, hws, harr, hcov, hj8, hladdr,
      hxval⟩ := dq_b_elem hp hX hFw hR hI hB hN hv he hat hops (n := col * 16 + kk)
    (by rw [hD]; rfl) (by rw [hsb]; simp only [valueDesc]; exact ⟨by omega, trivial, trivial⟩) hl
    hlg hmu
  have hA : ac.loc.addr =
      L.sharedBase + ((Region.dequant bw).lo + MemRow.dqChunk (h % 128) r s') := by
    rw [hws.1]; rfl
  have hL2 : TensorSwizzle.offset .b128 0 (QueryTile.linear (L.sharedBase + 65536 * (d % 2))
      (16 * (k / 2) + kk) (256 * (k % 2) + col) 0) = ac.loc.addr + 2 * j := hladdr
  rw [hadr, hA] at hL2
  have hltr := MemRow.dqChunk_lt (i := h % 128) (r := r) (s := s') (Nat.mod_lt _ (by decide))
    r.isLt s'.isLt
  have hal1 := MemRow.dqChunk_al (i := h % 128) (r := r) (s := s') (Nat.mod_lt _ (by decide))
  simp only [Region.lo] at hL2
  have hbwl := bw.isLt
  obtain ⟨hbv, hch, hjj⟩ : bw.val = d % 2 ∧
      MemRow.dqChunk (h % 128) r s' = MemRow.dqChunk
        (8 * kk + (256 * (k % 2) + col) % 64 / 8) (k / 2) ((256 * (k % 2) + col) / 64) ∧
      j = (256 * (k % 2) + col) % 8 := by omega
  obtain ⟨hi', hr', hs'⟩ := MemRow.dqChunk_inj (Nat.mod_lt _ (by decide)) hi0 r.isLt
    (by omega) hch
  have hbw : bw = ⟨d % 2, hb2⟩ := Fin.ext hbv
  subst hbw
  have hW' : X.get (h, k2) = some ⟨dqStorePc r s', .wr ac bs⟩ := hpcw ▸ hW
  have harr' : arrivals (mbarLoc L (h / L.block) (.dequantReady ⟨d % 2, hb2⟩))
      ((X.tr h).take k2) = d / 2 := by
    rw [hcta, harr]; exact hu'
  have hslot := dq_store_slot hp hX hFw hR hI hB hRaw (noUbInner hX) hNc r.isLt
    s'.isLt hW' (hv h k2 (noUbBefore_of_get hX hW')) hws harr' (j := j) hj8
  refine ⟨d, k, hk8, hpc, hiss, x, Result.bf16MmaElement_of_bytes hx, fun hvalid => ?_⟩
  have e1 : 2 * (d / 2) + d % 2 = d := by omega
  have e2 : h % 128 / 8 + 16 * r.val = 16 * (k / 2) + kk := by omega
  have e3 : ctaidY L h = ctaidY L g := by simp only [ctaidY, ctaOf, hcta]
  have e4 : ctaidX L h = ctaidX L g := by simp only [ctaidX, ctaOf, hcta]
  have e5 : 64 * s'.val + 8 * (h % 8) + j = 256 * (k % 2) + col := by omega
  simp only [e1, e2, e3, e4, e5] at hslot
  exact hxval.trans (hslot hvalid)

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: consistent
public section

/-! # The A elements of the PV MMAs

`PvAElements X`: the contraction elements of the A operand of every completed PV MMA (D below
column 256), the probability tile warpgroup 0 stored (`pExchange`), decode to numbers. It is the
part of `MmaElements` that is not proved from the query tile and the dequantized tiles: the
stored words are the rescaled exponentials of warpgroup 0's loop, finite when its words are
(`W0Trace`). It is proved from that guard in `Protocol/Values/PvAProof.lean` (`pv_a_elements`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

/-- **The A elements of the completed PV MMAs are numbers.** -/
@[expose]
def PvAElements (X : Execution) : Prop :=
  ∀ i d s acc mask ops row col cell, X.MmaIssue i d s acc mask → X.async.mmaDone i = true →
    X.async.mmaOperands i = some ops → TcMma.writeCell s d mask row col = some cell → d < 256 →
    ∀ k < 16, ∃ x, Assumption.idealMmaElement (.f16 .bf16 .f32) .a ops.a
      (TcMma.operandRow s.descriptor row col) k = .ok x

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: valid-rows
public section

/-! # The operand elements of the completed MMAs are numbers, but the P tile's

`mma_elements`: every completed MMA's operand elements decode (`MmaElements`) given that the PV
MMAs' A elements do (`PvAElements`). The B elements of QK and PV MMAs are elements of the
dequantized tile the MMA reads (`mma_b_elem`, from `dq_b_elem`: valid data, no undefined
behaviour); the A elements of the QK MMAs are the query values (`qk_a_elem`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
open PTX MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **An MMA of the MMA warp is a QK or a PV MMA.** -/
theorem mma_kind (hT : TmemRows P L X) (hX : Consistent L kernel Assumptions.all m X)
    {g i pc d : Nat} {s : TcMma.OperandSpec} {a : Bool} {mask : List Nat}
    (he : X.get (g, i) = some ⟨pc, .tc (.mma d s a mask)⟩) :
    (d = 400 ∧ ∃ k, k < 16 ∧ pc = TmemRow.qkPc k ∧ a = (k != 0) ∧ mask = [0, 0, 0, 0] ∧
      MmaOn L g pc ∧ TmemRow.MmaOps L g s (some (256 + 8 * k)) TmemRow.qkIdesc) ∨
    (d < 256 ∧ ∃ k, k < 8 ∧ pc = TmemRow.pvPc k ∧ MmaOn L g pc ∧
      TmemRow.MmaOps L g s none TmemRow.pvIdesc) := by
  have hg := V5.Frame.lt_of_get hX he
  rcases tc_role hT hg he rfl with ⟨-, hW⟩ | ⟨hat, hM⟩ | ⟨_, _, _, hc'⟩
  · rcases hW with h | h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨-, _, _, h⟩ <;> cases h
  · rcases hM with h | ⟨_, _, -, -, h, -⟩ | ⟨_, h, -⟩ | ⟨_, k, hk, hpc, h, hops⟩ |
      ⟨_, _, k, hk, hpc, h, -, hops⟩ <;> simp only [Kind.tc.injEq, TcKind.mma.injEq] at h
    · cases h
    · cases h
    · cases h
    · obtain ⟨hd, rfl, rfl, rfl⟩ := h
      refine .inl ⟨hd, k, hk, hpc, rfl, rfl, ⟨hat, ?_⟩, hops⟩
      simp only [TmemRow.qkPc] at hpc
      split at hpc <;> omega
    · obtain ⟨hd, rfl, rfl, rfl⟩ := h
      refine .inr ⟨by omega, k, hk, hpc, ⟨hat, ?_⟩, hops⟩
      simp only [TmemRow.pvPc] at hpc
      split at hpc <;> omega
  · cases hc'

/-- **The column and row of a written cell are within the MMA's shape.** -/
theorem writeCell_col {s : TcMma.OperandSpec} {base row col : Nat} {mask : List Nat}
    {cell : TcMma.Cell} (h : TcMma.writeCell s base mask row col = some cell) :
    col < s.descriptor.n ∧ row < s.descriptor.m := by
  cases hr : TcMma.resultCell s base row col with
  | none => simp [TcMma.writeCell, hr] at h
  | some c =>
    unfold TcMma.resultCell at hr
    by_cases hh : TcMma.Valid s.descriptor ∧ TcMma.LaneAligned s.descriptor (base / 2 ^ 16) ∧
      row < s.descriptor.m ∧ col < s.descriptor.n ∧
      base % 2 ^ 16 + TcMma.resultColumns s.descriptor ≤ 512
    · obtain ⟨-, -, hrow', hcol', -⟩ := hh
      exact ⟨hcol', hrow'⟩
    · exact absurd hr (by simp only [hh]; simp)

/-- The A row of a QK MMA's cell is below 128. -/
theorem qk_operandRow_lt : ∀ row < 64, ∀ col < 128, TcMma.operandRow MmaFoot.qkD row col < 128 := by
  decide +kernel

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : DequantInputs L X)
  (hv : ∀ h k, NoUbBefore X h k → DqValid X h k)
  (hS : ∀ i d s acc mask, X.MmaIssue i d s acc mask → TcMma.IssueShape L i d s mask)
include hp hX hFw hR hI hB hN hv hS

/-- **The B elements of an MMA are numbers**: the B operand of a QK or PV MMA is a dequantized
tile (valid data). -/
theorem mma_b_elem {g j pc d : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    {ops : AsyncCopy.MmaOperands} (he : X.get (g, j) = some ⟨pc, .tc (.mma d s acc mask)⟩)
    (hat : MbarRow.MmaAt L g pc) (hops : X.async.mmaOperands (g, j) = some ops)
    (hk : s.descriptor.kind = .f16 .bf16 .f32) {col k : Nat} (hc : col < s.descriptor.n)
    (hk16 : k < 16) :
    ∃ y, Assumption.idealMmaElement (.f16 .bf16 .f32) .b ops.b col k = .ok y := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨-, hvalid, -, -, -, ⟨-, -, -, hs1, hs2, hs3⟩, -, -, -, hex⟩ :=
    hS _ _ _ _ _ (show X.MmaIssue (g, j) d s acc mask from ⟨pc, he⟩)
  have hidx : 2 * (col * 16 + k) < TcMma.Operand.b.bytes s.descriptor := by
    simp only [TcMma.Operand.bytes, TcMma.Operand.rows, TcMma.Operand.extent, hk,
      TcMma.Kind.k, TcMma.Kind.width, reduceCtorEq, false_and, ↓reduceIte]
    omega
  obtain ⟨l, hl⟩ : ∃ l, s.byteLoc .b (2 * (col * 16 + k)) = some l := by
    rcases hex .b _ hidx with h | ⟨h, -⟩
    · exact h
    · cases h
  have hf : X.MmaFootprint (g, j) true (2 * (col * 16 + k)) l :=
    Or.inl ⟨d, s, acc, mask, ⟨pc, he⟩, by simpa using hl⟩
  obtain ⟨b0, hlg⟩ : ∃ b0, MemRow.LocIn L (g / L.block) (.dequant b0) l := by
    rcases mmaFoot_pv hp hX hFw hg he hat hf with h | ⟨-, -, hh⟩
    · exact h
    · obtain ⟨-, -, -, -, -, -, -, hfalse⟩ := hh
      cases hfalse
  obtain ⟨-, u, hmu, -⟩ := mma_dqUse hp hX hFw he hat hf hlg
  obtain ⟨x, hx, -⟩ := dq_b_elem hp hX hFw hR hI hB hN hv he hat hops hk
    ⟨by omega, by omega, by omega⟩ hl hlg hmu
  exact ⟨x, Result.bf16MmaElement_of_bytes hx⟩

variable (hT : TmemRows P L X) (hO : MmaOne L X) (ht : Tmem.One.Tmem1Facts L X 0)
  (hmd : Tmem.AccessCp.AsyncDoneDealloc L X)
include hT hO ht hmd

/-- **The operand elements of every completed MMA are numbers**, given the PV MMAs' A elements:
the QK MMAs' A elements are the query values and every B element is a dequantized value. -/
theorem mma_elem_at (i : EvId)
    (hPA : ∀ d s acc mask ops row col cell, X.MmaIssue i d s acc mask →
      X.async.mmaDone i = true → X.async.mmaOperands i = some ops →
      TcMma.writeCell s d mask row col = some cell → d < 256 →
      ∀ k < 16, ∃ x, Assumption.idealMmaElement (.f16 .bf16 .f32) .a ops.a
        (TcMma.operandRow s.descriptor row col) k = .ok x) : MmaElemAt X i := by
  intro d s acc mask ops row col cell hi hdone hops hcell
  obtain ⟨g, j⟩ := i
  obtain ⟨pc, he⟩ := hi
  obtain ⟨hcol, hrow⟩ := writeCell_col hcell
  rcases mma_kind hT hX he with ⟨rfl, k, hk, rfl, rfl, rfl, hon, hmo⟩ |
    ⟨hd256, k, hk, rfl, hon, hmo⟩
  · have hD := MmaFoot.qkD_eq hmo.2.1
    have hkd := (desc_bf16 (Or.inl rfl) hmo.2.1).1
    refine ⟨fun t htt => ?_, fun t htt => ?_⟩
    · have hr : TcMma.operandRow s.descriptor row col < 128 := by
        rw [hD] at hrow hcol ⊢
        exact qk_operandRow_lt row (by simpa [MmaFoot.qkD] using hrow) col
          (by simpa [MmaFoot.qkD] using hcol)
      exact ⟨_, qk_a_elem hp hX hFw hT hO hR hI hB ht hmd (noUbInner hX) he hk hops
        hr htt⟩
    · exact mma_b_elem hp hX hFw hR hI hB hN hv hS he hon.1 hops hkd hcol htt
  · have hkd := (desc_bf16 (Or.inr rfl) hmo.2.1).1
    refine ⟨fun t htt => ?_, fun t htt => ?_⟩
    · exact hPA d s acc mask ops row col cell ⟨_, he⟩ hdone hops hcell hd256 t htt
    · exact mma_b_elem hp hX hFw hR hI hB hN hv hS he hon.1 hops hkd hcol htt

/-- **The operand elements of every completed MMA are numbers**, given the PV MMAs' A elements. -/
theorem mma_elements (hPA : PvAElements X) : MmaElements X :=
  fun i => mma_elem_at hp hX hFw hR hI hB hN hv hS hT hO ht hmd i (hPA i)

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
end
end

section
-- domain: valid-rows
public section

/-! # A done MMA's result is a number

Every `TcMma.Result` of a done MMA reads as a real (`result_float`), by induction along the
tcgen05 order: `mma_result_sum` gives the result as the sum of the products plus the number its
accumulator source's word reads as, and that source is an earlier done MMA's result (the
induction) or a store's word (`hS`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
open PTX MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The results of a done MMA read as numbers**: the claim of `result_float` at one event. -/
@[expose]
def RfClaim (L : Launch) (X : Execution) (w : EvId) : Prop :=
  ∀ cell old, X.async.mmaDone w = true → TcMma.Result L Assumptions.all X w cell old →
    ∃ r : ℝ, valFloat .f32 old = .ok r

/-- **One step of the induction on the tcgen05 order**: a done MMA's result reads as a number when
the results of the done MMAs before it do (`ih`), the words stores before it write do (`hS`) and
its operand elements decode (`hE`). -/
theorem result_float_step (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hT : TmemRows P L X) (hO : MmaOne L X) (hG : SyncGuarded L kernel X) {w : EvId}
    (hE : MmaElemAt X w)
    (hS : ∀ s e, X.get s = some e → Relation.TransGen (TcMma.TcStep L X) s w →
      ∀ cell old, TcMma.StoreValue L X s cell old → ∃ r : ℝ, OkF old r)
    (ih : ∀ s e, X.get s = some e → Relation.TransGen (TcMma.TcStep L X) s w → RfClaim L X s) :
    RfClaim L X w := by
  intro cell old hd hr
  obtain ⟨-, -, -, -, -, -, -, x, y, prev, -, -, -, -, -, hv, -⟩ :=
    mma_result_sum hp hX hT hO hG hE (cell := cell) (v := old) (fun src old' hdep h => by
      rcases h with ⟨hds, hres⟩ | hst
      · obtain ⟨d, s, a, mk, pc, hsrc⟩ := hres.mmaIssue
        exact ih src _ hsrc hdep cell old' hds hres
      · obtain ⟨a, vals, sh, j, ⟨pc, hsrc⟩, -⟩ := id hst
        obtain ⟨r, -, hr'⟩ := hS src _ hsrc hdep cell old' hst
        exact ⟨r, hr'⟩) hd hr
  exact ⟨_, by rw [hv]; rfl⟩

/-- **A done MMA's result reads as a number**, given that the words stores write do. -/
theorem result_float (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hT : TmemRows P L X) (hO : MmaOne L X) (hG : SyncGuarded L kernel X) (hE : MmaElements X)
    (hS : ∀ w e, X.get w = some e → ∀ cell old, TcMma.StoreValue L X w cell old →
      ∃ r : ℝ, OkF old r)
    {w : EvId} {e : Event} (he : X.get w = some e) {cell : TcMma.Cell} {old : Value}
    (hd : X.async.mmaDone w = true) (hr : TcMma.Result L Assumptions.all X w cell old) :
    ∃ r : ℝ, valFloat .f32 old = .ok r :=
  PTX.Frame.values_by_tcStep hX hG (RfClaim L X) (fun w _ _ ih => result_float_step hp hX hT hO hG
    (hE w) (fun s e hs _ => hS s e hs) ih) w e he cell old hd hr

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
end
end

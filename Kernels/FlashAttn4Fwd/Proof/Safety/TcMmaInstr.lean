-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Interface.Score
public import Kernels.FlashAttn4Fwd.Proof.Interface.Tc
public import Kernels.FlashAttn4Fwd.Proof.Interface.TcMmaThread

public section

/-! # Tensor Memory load sources and MMA instruction safety -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Safety

open PTX PTX.Proof TcMma

noncomputable section

section

variable {L : Launch} {X : Execution}

/-- Each register of a softmax load has a source of its cell, with a written value. -/
@[expose] def SoftLoadSources (L : Launch) (X : Execution) : Prop :=
  ∀ h i a vals j, h < L.threads → warpOf L h < 8 → X.TLd (h, i) a vals .s32x32b → j < vals.length →
    ∃ src value, ReadSource L X .ld src (h, i) (tcDataCell32 L h a j) ∧
      Wrote L asms X src (tcDataCell32 L h a j) value

/-- Each register of a correction load has a source of its cell, with a written value. -/
@[expose] def CorrLoadSources (L : Launch) (X : Execution) : Prop :=
  ∀ h i a vals j, h < L.threads → 8 ≤ warpOf L h → warpOf L h < 12 → X.TLd (h, i) a vals .s32x32b →
    j < vals.length → ∃ src value, ReadSource L X .ld src (h, i) (tcDataCell32 L h a j) ∧
      Wrote L asms X src (tcDataCell32 L h a j) value

/-- **Every loaded register has a source with a written value.** -/
theorem tc_supported (ht : ScoreFacts L X) (hs : SoftLoadSources L X)
    (hc : CorrLoadSources L X) :
    ∀ e j cell, LoadCell L X e j cell →
      ∃ source value, ReadSource L X .ld source e cell ∧ Wrote L asms X source cell value := by
  rintro ⟨h, i⟩ j cell hcell
  obtain ⟨a, vals, hld, hj, rfl⟩ := ht.loadCell hcell
  obtain ⟨hh, h12⟩ := ht.tc_role (.inl hld)
  by_cases h8 : warpOf L h < 8
  · exact hs h i a vals j hh h8 hld hj
  · exact hc h i a vals j hh (by omega) h12 hld hj

end

section

variable {L : Launch} {X : Execution}

/-- **MmaValues**: every completed MMA's unmasked results have values. -/
@[expose] def MmaValues (L : Launch) (X : Execution) : Prop :=
  ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat},
    X.MmaIssue i d s acc mask → CompletedValues L asms X i

/-- **AccSources**: every accumulator read of a completed MMA has a read source with a value. -/
@[expose] def AccSources (L : Launch) (X : Execution) : Prop :=
  ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat},
    X.MmaIssue i d s acc mask → X.async.mmaDone i = true → ∀ cell, X.MmaReadCell i cell →
      ∃ source value, ReadSource L X .acc source i cell ∧ Wrote L asms X source cell value

/-- **ASources**: every A byte a completed MMA read from Tensor Memory has a read source with a
value. -/
@[expose] def ASources (L : Launch) (X : Execution) : Prop :=
  ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat},
    X.MmaIssue i d s acc mask → X.async.mmaDone i = true → ∀ cell, X.MmaACell i cell →
      ∃ source value, ReadSource L X .a source i cell ∧ Wrote L asms X source cell value

/-- **PvAStores**: each A cell of a completed PV MMA of tile `u` is written by a softmax store of
tile `u` of the cell's stage, with a value, live until the read. -/
@[expose] def PvAStores (L : Launch) (X : Execution) : Prop :=
  ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat} {index pos : Nat}
    {cell : Cell}, X.MmaIssue i d s acc mask → X.async.mmaDone i = true →
    aCell s index = some (cell, pos) →
      ∃ h k a j vals value, h < L.threads ∧ warpOf L h < 8 ∧ X.TSt (h, k) a vals .s32x32b ∧
        j < vals.length ∧ cell = tcDataCell32 L h a j ∧
        sPolls L X h (warpOf L h / 4) k = pPolls L X i.1 (warpOf L h / 4) i.2 ∧
        Wrote L asms X (h, k) cell value ∧ SourceLive L X (h, k) i cell

/-- **No MMA instruction is unsafe.** -/
theorem no_instruction_unsafe (ht : ScoreFacts L X) (htc : TcFacts L X)
    (htt : TcMmaThreadFacts L X) (hmv : MmaValues L X) : ¬ InstructionUnsafe L asms X := fun hn =>
  hn ⟨fun _ _ _ _ _ hi => ⟨htc.mma_shape hi, hmv hi⟩,
    fun _ _ hcp => absurd hcp (ht.no_cp _ _),
    TcMma.collectorSafe_of_noReuse fun _ _ _ _ _ hu => htt.mma_collector hu⟩

/-- **The accumulator and A clauses of the read-source check** (`TcMma.sourceSafe_iff`). -/
theorem sources_acc_a (has : AccSources L X) (haa : ASources L X) :
    (∀ i cell, X.async.mmaDone i = true → X.MmaReadCell i cell →
      ∃ source value, ReadSource L X .acc source i cell ∧ Wrote L asms X source cell value) ∧
    (∀ i cell, X.async.mmaDone i = true → X.MmaACell i cell →
      ∃ source value, ReadSource L X .a source i cell ∧ Wrote L asms X source cell value) :=
  ⟨fun _ cell hd hc => by
      obtain ⟨d, s, mask, row, col, hi, -⟩ := id hc
      exact has hi hd cell hc,
    fun _ cell hd hc => by
      obtain ⟨d, s, acc, mask, index, b, hi, -⟩ := id hc
      exact haa hi hd cell hc⟩

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Safety

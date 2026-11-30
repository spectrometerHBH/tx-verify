-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Progress.AccWaits
import Kernels.Fp16Gemm8192.Proof.Protocol.TmemRing.ConsExport
import Kernels.Fp16Gemm8192.Proof.Protocol.ClcRing.Readers
import Kernels.Fp16Gemm8192.Proof.Region.Accessors

public section

/-! # The consumer's accumulator-full blocker is proved

This file sits at the top of the proof tree, outside the layer order: the conclusion layers see the
lower layers only through `Interface.lean` (`tests/test_proof_lint.py`), so the protocol export is
instantiated here, where both the protocol and the progress layer are visible.

`ConsAccBlocked` (`Progress/AccWaits.lean`) follows from the protocol export `ConsAccBlockedX`
(`Protocol/TmemRing/ConsExport.lean`), whose CLC reader facts (`readerValues`) take the region
layer's response writers (`Region.responseWriters`). The thread facts and the no-UB premise are the
same as the accumulator wait classes take. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

private theorem cons_acc_blocked_of_export {L : Launch} {mem0 : Mem0}
    (hub : ∀ Y : Execution, Consistent L kernel Prod mem0 Y → ∀ g k pc f,
      Y.get (g, k) ≠ some ⟨pc, .ub f⟩)
    (hE : ∀ Y : Execution, Consistent L kernel Prod mem0 Y →
      (∀ g k pc f, Y.get (g, k) ≠ some ⟨pc, .ub f⟩) → ConsAccBlockedX L Y) :
    Progress.ConsAccBlocked L mem0 := by
  intro Y g c pc sc before hmax hg hσ hs hlast hstate hpar
  rcases hE Y hmax.1 (hub Y hmax.1) g c pc sc before hg hσ hs hlast hstate hpar with
    ⟨i, s, r, m, hcom, htg, hnot⟩ |
    ⟨h, hh, hhc, hhw, htr, hne, d, hd, hx, hbound⟩ |
    ⟨h, hh, hhc, hhw, htr, hnex, hstopped⟩
  · refine ⟨.commit, ?_, ?_⟩
    · show ¬ ∀ i' s' r' m', Y.Commit i' s' → TcCommit.target s' r' = some m' →
        r' ∈ Y.tcNotified i'
      exact fun hall => hnot (hall i s r m hcom htg)
    · show 2 < blockAt (consCount L g (Y.tr g)) + 4200
      unfold blockAt blockSpan
      omega
  · refine ⟨.thread h, ⟨hh, fun hc => htr hc.1, hne⟩, ?_⟩
    have hT := Progress.threadTime_of hd hx
    simp only [Progress.rank, hT]
    split_ifs <;> omega
  · refine ⟨.thread h, ⟨hh, fun hc => htr hc.1, hstopped⟩, ?_⟩
    have hT : Progress.threadTime L Y h = 0 := by simp only [Progress.threadTime, hnex]
    simp only [Progress.rank, hT]
    split_ifs <;> (unfold blockAt blockSpan; omega)

/-- **The consumer's accumulator-full blocker** (`ConsAccBlocked`). -/
theorem cons_acc_blocked_proved {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0)
    (hF : ∀ Y : Execution, Consistent L kernel Prod mem0 Y → ThreadFacts L Y)
    (hub : ∀ Y : Execution, Consistent L kernel Prod mem0 Y → ∀ g k pc f,
      Y.get (g, k) ≠ some ⟨pc, .ub f⟩) :
    Progress.ConsAccBlocked L mem0 :=
  cons_acc_blocked_of_export hub fun Y hY hub' =>
    TmemRing.cons_acc_blocked_x hpre hY (hF Y hY)
      (ClcRing.readerValues hpre hY (hF Y hY) (Region.responseWriters hpre hY (hF Y hY))) hub'

end
end PTX.Kernels.Fp16Gemm8192.Proof

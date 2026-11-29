-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Spec
import Kernels.InklingRelDecode.Proof.Lib.NoEvents
import Kernels.InklingRelDecode.Proof.Lib.StaticCode
import Lemmas.Flow.NotBulk
import Lemmas.Flow.NotWait
import Lemmas.Flow.OpPcsFast
import Lemmas.Flow.WaitLoopPcs

namespace PTX.Kernels.InklingRelDecode.Proof.Top.Safe
open PTX PTX.Proof PTX.Flow

set_option maxRecDepth 100000

private def waitPcs : List Nat := [1257, 2239, 2374, 2462, 2510, 2565]

private def isWaitOp : Op → Bool
  | .mbarWait .. => true
  | _ => false

private theorem kernel_wait_pcs : OpPcsFast kernel.code isWaitOp waitPcs = true := by
  decide +kernel

private def spinOk (pc : Nat) : Bool :=
  (kernel.spinExit? pc).isSome &&
    (match kernel.pollDst pc with
      | some p => kernel.spinPred p
      | none => false)

private theorem kernel_spins : waitPcs.all spinOk = true := by decide +kernel

private theorem canonical_of_spinOk {pc : Nat} (h : spinOk pc = true) :
    ∃ exit, kernel.CanonicalSpin pc exit := by
  unfold spinOk at h
  cases hs : kernel.spinExit? pc with
  | none => simp [hs] at h
  | some ex =>
    cases hp : kernel.pollDst pc with
    | none => simp [hs, hp] at h
    | some p =>
      simp only [hs, hp, Option.isSome_some, Bool.true_and] at h
      exact ⟨ex, hs, p, hp, h⟩

private theorem poll_spins {L : Launch} {mem0 : Mem0} {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) {e : EvId} {pc : Nat} {m : Loc}
    {p : Nat} {ok acq : Bool} {sc : MbarScope}
    (he : X.get e = some ⟨pc, .wait m p ok acq sc⟩) : ∃ exit, kernel.CanonicalSpin pc exit := by
  rcases Flow.get_source hX he with ⟨f, hf⟩ | ⟨t, ins, o, -, hc, hf⟩
  · cases hf
  · by_cases hw : ∃ q b off par a s, ins.op = .mbarWait q b off par a s
    · obtain ⟨q, b, off, par, a, s, hop⟩ := hw
      have hop' : isWaitOp ins.op = true := by rw [hop]; rfl
      have hmem := OpPcsFast.mem kernel_wait_pcs hc hop'
      have hall := List.all_eq_true.mp kernel_spins _ hmem
      exact canonical_of_spinOk hall
    · push Not at hw
      exact absurd rfl (Flow.fires_notWait (Flow.eventTmpl_notWait hw) hf m p ok acq sc)

public section

variable {Q : Params} {L : Launch} {m : Mem0}

theorem noClc {X : Execution} (hX : Consistent L kernel Assumptions.all m X) :
    ¬ ClcUnsafe L X := by
  rintro ⟨_, _, _, _, _, _, ⟨pc, he⟩, _⟩
  exact Lib.no_clc hX he

theorem noCluster {X : Execution} (hX : Consistent L kernel Assumptions.all m X) :
    ¬ ClusterFault L X :=
  Lib.noClusterFault hX

theorem noMatrix {X : Execution} (hX : Consistent L kernel Assumptions.all m X) :
    ¬ MatrixUnsafe L Assumptions.all X :=
  Lib.noMatrixUnsafe hX

theorem noPollShape {X : Execution} (hX : Consistent L kernel Assumptions.all m X) :
    ¬ PollShapeUnsafe kernel X := by
  rintro ⟨e, pc, loc, q, ok, acq, sc, he, hns, -⟩
  exact hns (poll_spins hX he)

theorem noTcCommit (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) :
    ¬ TcCommitUnsafe L X :=
  Lib.noTcCommitUnsafe hp hX

theorem noTensorStore {X : Execution} (hX : Consistent L kernel Assumptions.all m X) :
    ¬ TensorStoreUnsafe Assumptions.all X := by
  rintro (⟨i, o, -, -, -, hio, -⟩ | ⟨i, s, -, -, ⟨pc, hi⟩, -⟩)
  · obtain ⟨⟨addr, pc, hi⟩, -⟩ := hX.store i o hio
    exact Lib.no_tensorStore hX hi
  · exact Lib.no_copy hX hi

end

end PTX.Kernels.InklingRelDecode.Proof.Top.Safe

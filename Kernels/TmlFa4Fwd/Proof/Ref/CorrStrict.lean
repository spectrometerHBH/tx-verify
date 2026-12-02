-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.SoftRounds
public import Kernels.TmlFa4Fwd.Proof.Ref.LocalUb
public import Kernels.TmlFa4Fwd.Proof.Ref.ValuesCorr
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceCorr
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
public import Kernels.TmlFa4Fwd.Data.Shard6Code
import Kernels.TmlFa4Fwd.Proof.Cert.Regs
public import Kernels.TmlFa4Fwd.Assumptions.Transparency
public import Lemmas.V5.Cert.ShardLookup
public import Lemmas.V5.Step.OutRun
public import Lemmas.V5.Step.Combinators
public import Lemmas.V5.Core.Tmpl
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.Exec.Assumption.Facts
public import Lemmas.Exec.Execution.EventFrameSource
public import Lemmas.Hw.Register.RegisterFrame
import Tactics.KernelRfl
import Tactics.PccClose
import Mathlib.Tactic.FinCases
public import Kernels.TmlFa4Fwd.Proof.Ref.StrictEvent
public import Kernels.TmlFa4Fwd.Proof.Ref.CorrStrictBase
public import Kernels.TmlFa4Fwd.Proof.Ref.CorrStrict0
public import Kernels.TmlFa4Fwd.Proof.Ref.CorrStrict1
public import Kernels.TmlFa4Fwd.Proof.Ref.CorrStrict2
public import Kernels.TmlFa4Fwd.Proof.Ref.CorrStrict3
public import Kernels.TmlFa4Fwd.Proof.Ref.CorrStrict4

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Cert PTX.V5.Step
noncomputable section
theorem landAt {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) :
    ∀ s ∈ regList, LandAt L g s startEnv := by
  simp only [regList]
  refine List.forall_mem_cons.mpr ⟨@landS7747 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS7752 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS7754 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS7761 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS7762 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS7781 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS7785 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS7789 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS7793 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS7797 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS7821 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS7823 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS7844 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS7847 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS7850 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS7853 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS7856 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS7873 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS7880 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS7955 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS7956 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS7959 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS7985 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS7987 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS7988 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8006 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8007 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8009 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8038 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8064 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8090 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8116 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8142 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8168 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8194 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8220 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8221 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8223 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8224 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8225 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8226 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8228 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8257 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8283 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8309 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8335 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8361 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8387 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8413 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8439 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8440 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8442 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8443 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8464 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8465 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8466 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8467 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8473 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8476 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8480 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8485 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8492 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8496 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8499 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8504 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8511 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8515 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8518 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8523 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8530 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8534 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8537 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8542 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8549 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8553 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8555 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8560 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8567 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8570 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8572 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8577 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8584 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8587 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8589 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8594 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8601 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8604 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8606 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8611 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8618 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8621 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8623 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8628 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8635 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8638 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8640 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8645 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8652 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8655 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8657 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8662 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8669 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8672 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8674 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8679 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8686 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8689 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8691 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8696 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8703 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8706 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8708 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8713 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8720 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8723 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8725 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8730 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8737 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8740 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8742 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8747 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8754 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8757 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8758 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8759 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8760 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8761 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8762 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8763 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8769 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8772 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8776 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8781 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8788 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8792 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8795 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8800 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8807 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8811 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8814 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8819 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8826 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8830 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8833 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8838 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8845 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8849 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8851 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8856 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8863 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8866 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8868 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8873 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8880 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8883 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8885 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8890 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8897 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8900 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8902 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8907 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8914 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8917 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8919 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8924 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8931 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8934 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8936 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8941 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8948 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8951 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8953 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8958 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8965 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8968 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8970 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8975 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8982 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8985 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8987 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8992 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS8999 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9002 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9004 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9009 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9016 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9019 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9021 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9026 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9033 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9036 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9038 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9043 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9050 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9053 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9054 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9055 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9082 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9089 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9090 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9110 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9113 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9116 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9119 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9122 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9144 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9146 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9167 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9170 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9173 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9176 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9179 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9194 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9199 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9200 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9201 p L m g hp, ?_⟩
  refine List.forall_mem_cons.mpr ⟨@landS9204 p L m g hp, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil

theorem landRld {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (st : Fin 2) (c : Fin 8) :
    LandAt L g (Correction.Site.pc (.rldw st c)) (atdF st.val c.val ++ startEnv) ∧
    LandAt L g (Correction.Site.pc (.rldw st c)) (atdB st.val c.val ++ startEnv) := by
  fin_cases st <;> fin_cases c
  exacts [⟨@landS8012_0 p L m g hp, @landS8012_1 p L m g hp⟩,
    ⟨@landS8039_0 p L m g hp, @landS8039_1 p L m g hp⟩,
    ⟨@landS8065_0 p L m g hp, @landS8065_1 p L m g hp⟩,
    ⟨@landS8091_0 p L m g hp, @landS8091_1 p L m g hp⟩,
    ⟨@landS8117_0 p L m g hp, @landS8117_1 p L m g hp⟩,
    ⟨@landS8143_0 p L m g hp, @landS8143_1 p L m g hp⟩,
    ⟨@landS8169_0 p L m g hp, @landS8169_1 p L m g hp⟩,
    ⟨@landS8195_0 p L m g hp, @landS8195_1 p L m g hp⟩,
    ⟨@landS8231_0 p L m g hp, @landS8231_1 p L m g hp⟩,
    ⟨@landS8258_0 p L m g hp, @landS8258_1 p L m g hp⟩,
    ⟨@landS8284_0 p L m g hp, @landS8284_1 p L m g hp⟩,
    ⟨@landS8310_0 p L m g hp, @landS8310_1 p L m g hp⟩,
    ⟨@landS8336_0 p L m g hp, @landS8336_1 p L m g hp⟩,
    ⟨@landS8362_0 p L m g hp, @landS8362_1 p L m g hp⟩,
    ⟨@landS8388_0 p L m g hp, @landS8388_1 p L m g hp⟩,
    ⟨@landS8414_0 p L m g hp, @landS8414_1 p L m g hp⟩]

end
end PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict

namespace PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Cert PTX.V5.Step PTX.Kernels.TmlFa4Fwd.Proof.Cert
open PTX.Kernels.TmlFa4Fwd.Proof.SoftOps PTX.V5.Core
open PTX.Kernels.TmlFa4Fwd.Proof.StrictEvent
open PTX.Kernels.TmlFa4Fwd.Proof.Correction (Site)
noncomputable section
variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}
/-- **The landing obligation of the correction sites**, given those of the value-dependent
sites (`handSite`). -/
theorem corrLand (hp : Pre p L m)
    (hhand : ∀ (d d' : Correction.D) (e : Event), handSite d.site = true →
      (Correction.Data.code p L g).next d e = some (some d') →
      LocalUb.CorrStrict.CorrLandQ p L g QC d e)
    {d d' : Correction.D} {e : Event}
    (hn : (Correction.Data.code p L g).next d e = some (some d')) :
    LocalUb.CorrStrict.CorrLandQ p L g QC d e := by
  by_cases hh : handSite d.site = true
  · exact hhand d d' e hh hn
  intro ins ha hi hc hq hf
  rename_i t u
  obtain ⟨⟨hpc, hsub, hacc, hflt, hst, hsr⟩, hdat⟩ := ha
  have hse := startEnv_of hst
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hla := landAt (L := L) (g := g) hp
  unfold QC at hq
  rw [hpc] at hq
  rcases d with ⟨site, v, kk⟩
  have hk0 : ∀ s, (∀ k, ¬ Site.midOk s k) → s = site → kk = 0 := fun s hs he => by
    subst he; exact hi.elim id fun h => absurd h (hs kk)
  cases site with
  | setmax =>
    have h77 : EnvTyped ([(7277, .bits 32)] ++ startEnv) t := by
      intro r tg hl
      simp only [List.cons_append, List.nil_append, List.lookup_cons] at hl
      split at hl
      · rename_i hr
        cases hl
        simp only [beq_iff_eq] at hr
        subst hr
        have h := hsr
        simp only [Correction.Control.SiteRegs, Correction.Control.erase, dst7745] at h
        exact ⟨_, h, _, rfl⟩
      · exact hse r tg hl
    exact land_nw f_single.2.2.2.2.2.2 hc hpc hflt hq h77 hf (landW_of (@landS7746 p L m g hp))
  | bar1 => exact land_nw f_single.1 hc hpc hflt hq hse hf (landW_of (hla _ f_single.2.1))
  | arr k => exact land_nw (f_arr k).1 hc hpc hflt hq hse hf (landW_of (hla _ (f_arr k).2))
  | nb k => exact land_nw (f_nb k).1 hc hpc hflt hq hse hf (landW_of (hla _ (f_nb k).2))
  | free => exact land_nw f_single.2.2.1 hc hpc hflt hq hse hf (landW_of (hla _ f_single.2.2.2.1))
  | rbar k => exact land_nw (f_rbar k).1 hc hpc hflt hq hse hf (landW_of (hla _ (f_rbar k).2))
  | rwait k => exact land_nw (f_rwait k).1 hc hpc hflt hq hse hf (landW_of (hla _ (f_rwait k).2))
  | rarr st k =>
    exact land_nw (f_rarr st k).1 hc hpc hflt hq hse hf (landW_of (hla _ (f_rarr st k).2))
  | rst st c =>
    exact land_nw (f_rst st c).1 hc hpc hflt hq hse hf (landW_of (hla _ (f_rst st c).2))
  | farr0 =>
    exact land_nw f_single.2.2.2.2.1 hc hpc hflt hq hse hf
      (landW_of (hla _ f_single.2.2.2.2.2.1))
  | fbar k => exact land_nw (f_fbar k).1 hc hpc hflt hq hse hf (landW_of (hla _ (f_fbar k).2))
  | fwl st j =>
    exact land_nw (f_fwl st j).1 hc hpc hflt hq hse hf (landW_of (hla _ (f_fwl st j).2))
  | fst st j h =>
    exact land_nw (f_fst st j h).1 hc hpc hflt hq hse hf (landW_of (hla _ (f_fst st j h).2))
  | fence k =>
    exact land_nw (f_fence k).1 hc hpc hflt hq hse hf (landW_of (hla _ (f_fence k).2))
  | fdone st k =>
    have hne : ¬ (st.val = 1 ∧ k.val = 1) := fun ⟨h1, h2⟩ => hh (by
      simp [handSite, h1, h2])
    exact land_nw (f_fdone st k hne).1 hc hpc hflt hq hse hf
      (landW_of (hla _ (f_fdone st k hne).2))
  | lse h =>
    have hcase : ∀ h : Fin 2, ¬ (h.val == 0) = true → h = 1 := by decide
    have h1 : h = 1 := hcase h (by simpa [handSite] using hh)
    subst h1
    exact land_nw f_lse1.1 hc hpc hflt hq hse hf (landW_of (hla _ f_lse1.2))
  | barEnd l =>
    exact land_nw (f_barEnd l).1 hc hpc hflt hq hse hf (landW_of (hla _ (f_barEnd l).2))
  | exit l => simp [Correction.Data.code, Correction.succ] at hn
  | farr st => exact absurd rfl hh
  | total k => exact absurd rfl hh
  | tiles l =>
    cases l with
    | false => exact absurd rfl hh
    | true =>
      have h0 := hk0 (.tiles true) (fun _ h => h) rfl
      subst h0
      refine land_sh f_tiles.1 hc hpc hflt hq hse hf ?_ (landW_of (hla _ f_tiles.2))
      intro md a b c recv ok he
      subst he
      simp only [Correction.Data.code, Correction.succ] at hn
      split at hn
      · exact ⟨_, rfl⟩
      · cases hn
  | word k =>
    have h0 := hk0 (.word k) (fun _ h => h) rfl
    subst h0
    refine land_ld (f_word k).1 hc hpc hsub hacc hflt hq hse hf ?_ (landW_of (hla _ (f_word k).2))
    intro acc bs he
    subst he
    simp only [Correction.Data.code, Correction.succ] at hn
    cases hrb : rebuild 3 bs <;> simp only [hrb, reduceCtorEq] at hn
    obtain ⟨x, rfl⟩ := word32_some hn
    exact ⟨_, rfl, x, rfl⟩
  | q0 =>
    have h0 := hk0 .q0 (fun _ h => h) rfl
    subst h0
    refine land_ld f_q.1 hc hpc hsub hacc hflt hq hse hf ?_ (landW_of (hla _ f_q.2.1))
    intro acc bs he
    subst he
    simp only [Correction.Data.code, Correction.succ] at hn
    cases hrb : rebuild 3 bs <;> simp only [hrb, reduceCtorEq] at hn
    obtain ⟨x, rfl⟩ := word32_some hn
    exact ⟨_, rfl, x, rfl⟩
  | q1 =>
    have h0 := hk0 .q1 (fun _ h => h) rfl
    subst h0
    refine land_ld f_q.2.2.1 hc hpc hsub hacc hflt hq hse hf ?_ (landW_of (hla _ f_q.2.2.2.1))
    intro acc bs he
    subst he
    simp only [Correction.Data.code, Correction.succ] at hn
    cases hrb : rebuild 3 bs <;> simp only [hrb, reduceCtorEq] at hn
    obtain ⟨x, rfl⟩ := word32_some hn
    exact ⟨_, rfl, x, rfl⟩
  | uk =>
    have h0 := hk0 .uk (fun _ h => h) rfl
    subst h0
    refine land_ld f_q.2.2.2.2.1 hc hpc hsub hacc hflt hq hse hf ?_
      (landW_of (hla _ f_q.2.2.2.2.2))
    intro acc bs he
    subst he
    simp only [Correction.Data.code, Correction.succ] at hn
    cases hrb : rebuild 3 bs <;> simp only [hrb, reduceCtorEq] at hn
    obtain ⟨x, rfl⟩ := word32_some hn
    exact ⟨_, rfl, x, rfl⟩
  | rscale st =>
    have h0 := hk0 (.rscale st) (fun _ h => h) rfl
    subst h0
    refine land_ld (f_rscale st).1 hc hpc hsub hacc hflt hq hse hf ?_
      (landW_of (hla _ (f_rscale st).2))
    intro acc bs he
    subst he
    simp only [Correction.Data.code, Correction.succ] at hn
    cases hrb : rebuild 3 bs <;> simp only [hrb, reduceCtorEq] at hn
    exact ⟨_, rfl, scale32_some hn⟩
  | fsum st =>
    have h0 := hk0 (.fsum st) (fun _ h => h) rfl
    subst h0
    refine land_ld (f_fsum st).1 hc hpc hsub hacc hflt hq hse hf ?_
      (landW_of (hla _ (f_fsum st).2))
    intro acc bs he
    subst he
    simp only [Correction.Data.code, Correction.succ] at hn
    cases hrb : rebuild 3 bs <;> simp only [hrb, reduceCtorEq] at hn
    obtain ⟨x, rfl⟩ := real32_some hn
    exact ⟨_, rfl, x, rfl⟩
  | fmax st =>
    have h0 := hk0 (.fmax st) (fun _ h => h) rfl
    subst h0
    refine land_ld (f_fmax st).1 hc hpc hsub hacc hflt hq hse hf ?_
      (landW_of (hla _ (f_fmax st).2))
    intro acc bs he
    subst he
    simp only [Correction.Data.code, Correction.succ] at hn
    cases hrb : rebuild 3 bs <;> simp only [hrb, reduceCtorEq] at hn
    exact ⟨_, rfl, max32_some hn⟩
  | down k =>
    refine land_sh (f_down k).1 hc hpc hflt hq hse hf ?_ (landW_of (hla _ (f_down k).2))
    intro md a b c recv ok he
    subst he
    simp only [Correction.Data.code, Correction.succ] at hn
    exact word32_some hn
  | up k j =>
    refine land_sh (f_up k j).1 hc hpc hflt hq hse hf ?_ (landW_of (hla _ (f_up k j).2))
    intro md a b c recv ok he
    subst he
    simp only [Correction.Data.code, Correction.succ] at hn
    exact word32_some hn
  | pre l =>
    refine land_sh (f_pre l).1 hc hpc hflt hq hse hf ?_ (landW_of (hla _ (f_pre l).2))
    intro md a b c recv ok he
    subst he
    simp only [Correction.Data.code, Correction.succ] at hn
    exact word32_some hn
  | vote l => exact land_vt hb32 (f_vote l).1 hc hpc hflt hq hse hf (landW_of (hla _ (f_vote l).2))
  | rvote st =>
    exact land_vt hb32 (f_rvote st).1 hc hpc hflt hq hse hf (landW_of (hla _ (f_rvote st).2))
  | fw st k => exact land_wt (f_fw st k).1 hc hpc hflt hq hse hf (landW_of (hla _ (f_fw st k).2))
  | wend l => exact land_wt (f_wend l).1 hc hpc hflt hq hse hf (landW_of (hla _ (f_wend l).2))
  | fld st j =>
    refine land_tl (f_fld st j).1 hc hpc hflt hq hse hf ?_ (landW_of (hla _ (f_fld st j).2.1))
    intro a vals sh hl he
    subst he
    simp only [Correction.Data.code, Correction.succ] at hn
    split at hn
    · rename_i ys hys
      exact flN_all hys (hl.trans (f_fld st j).2.2)
    · cases hn
  | rld st c =>
    by_cases hk : kk = 0
    · subst hk
      exact land_rld (f_rld st c).1 hc hpc hsub hflt hq hf
    · simp [Correction.Data.code, Correction.succ, hk] at hn
  | rldw st c =>
    by_cases hk : kk = 1
    · subst hk
      have hsub1 : t.sub ≠ 0 := by rw [hsub]; show (1 : Nat) ≠ 0; decide
      obtain ⟨hsc, hpr, hxs⟩ := hdat
      have hev : EnvTyped (evT (Site.pc (.rldw st c))) t := by
        rw [(f_rldw st c).1]
        refine envTyped_f32 fun r hr => ?_
        simp only [List.mem_map, List.mem_range] at hr
        obtain ⟨i, hi, rfl⟩ := hr
        exact ⟨_, hxs ⟨i, hi⟩⟩
      have hscr := (f_rldw st c).2.1
      have hprr := (f_rldw st c).2.2
      rw [hscr] at hsc
      cases hsv : Correction.sOf v st with
      | num x =>
        rw [hsv] at hsc hpr
        refine land_rldw (f_rld st c).1 hc hpc hsub1 hflt hq ?_ hev hf (landRld hp st c).1
        refine envTyped_atd ⟨_, hsc, x, rfl⟩ (fun hc0 => ?_) hse
        rw [← hprr]
        exact ⟨_, hpr (Nat.pos_of_ne_zero hc0), x, x, rfl⟩
      | one =>
        rw [hsv] at hsc hpr
        refine land_rldw (f_rld st c).2 hc hpc hsub1 hflt hq ?_ hev hf (landRld hp st c).2
        refine envTyped_atd ⟨_, hsc, _, rfl⟩ (fun hc0 => ?_) hse
        rw [← hprr]
        exact ⟨_, hpr (Nat.pos_of_ne_zero hc0), _, rfl⟩
    · simp [Correction.Data.code, Correction.succ, hk] at hn

end
end PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict

namespace PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

theorem qtab_startup : ∀ s : Startup.Site, qtab s.pc = [] := by
  intro s
  cases s with
  | sh j => revert j; decide +kernel
  | elect j => revert j; decide +kernel
  | init n => revert n; decide +kernel
  | fence => decide +kernel
  | bar => decide +kernel
  | enter r => cases r <;> decide +kernel

/-- The carried invariant holds at every startup state (no tags are carried there). -/
theorem startQ : LocalUb.NoUb.StartQ p L (fun _ => QC) := by
  intro g _ s t ha
  unfold QC
  rw [ha.1, qtab_startup]
  exact envTyped_nil

/-- **The correction lanes make no undefined behaviour and stop only at their exit**, given the
landings of the value-dependent sites. -/
theorem roleNoUb_corr_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) {S : TraceSched.CollSched L}
    {pr : Nat → Nat → Bool} (hsc : ValuesCorr.Sched p L X S pr)
    (hin : ∀ g < L.threads, Iface.IsCorr L g → ∀ k,
      ValuesCorr.CorrIn L X (Thread.tileMap p L) g k)
    (hhand : ∀ g < L.threads, ∀ (d d' : Correction.D) (e : Event), handSite d.site = true →
      (Correction.Data.code p L g).next d e = some (some d') →
      LocalUb.CorrStrict.CorrLandQ p L g QC d e) :
    LocalUb.NoUb.RoleNoUb p L X .correction := by
  obtain ⟨hI, hK, hS, hrb⟩ := hsc
  refine LocalUb.NoUb.roleNoUb_codeQ hp hX (Q := fun _ => QC) startQ ?_ ?_ ?_
    (LocalUb.Corr.roleStop_corr hp hX
      (LocalUb.GReads.corrReads_of hp hX hI hK hS hrb hin)
      (LocalUb.Corr.corrDiv hp hX hI hK hS hrb))
  · exact LocalUb.CorrStrict.codeStrictQ_corr hp fun g hg _ _ d e d' _ _ hn =>
      corrLand hp (hhand g hg) hn
  · intro g hg hw k d e t o ins he hs ha hi _ hc hf
    exact CorrSiteNoUb.codeSite_corr' hp g hg hw k d e t o ins he hs ha hi hc hf
  · intro g hg hw k c hc
    have hwc := TraceCorr.isCorr_of hw
    exact ValuesCorr.code_follows hp hX ht ⟨hI, hK, hS, hrb⟩ hg hwc (hin g hg hwc) k c hc

/-- **The landings of the value-dependent sites.** -/
theorem hand_all (hp : Pre p L m) : ∀ g < L.threads, ∀ (d d' : Correction.D) (e : Event),
    handSite d.site = true → (Correction.Data.code p L g).next d e = some (some d') →
    LocalUb.CorrStrict.CorrLandQ p L g QC d e := by
  intro g hg d d' e hh hn
  rcases d with ⟨site, v, kk⟩
  cases site with
  | tiles l =>
    cases l with
    | false => exact hand_tiles hp v kk e d' hn
    | true => simp [handSite] at hh
  | farr st => exact hand_farr hp st v kk e
  | total k =>
    cases k with
    | first => exact hand_tfirst hp hg v kk e d' hn
    | loop => exact hand_tloop hp hg v kk e d' hn
    | second => exact hand_tsecond hp hg v kk e d' hn
    | loop2 => exact hand_tloop2 hp hg v kk e d' hn
  | fdone st k =>
    have hcase : ∀ st k : Fin 2, (st.val == 1 && k.val == 1) = true → st = 1 ∧ k = 1 := by
      decide
    obtain ⟨rfl, rfl⟩ := hcase st k (by simpa [handSite] using hh)
    exact @hand_fdone p L m g hp v kk e d' hn
  | lse h =>
    have hcase : ∀ h : Fin 2, (h.val == 0) = true → h = 0 := by decide
    obtain rfl := hcase h (by simpa [handSite] using hh)
    exact @hand_lse0 p L m g hp v kk e d' hn
  | _ => simp [handSite] at hh

/-- **The correction lanes make no undefined behaviour and stop only at their exit**
(`LocalUb.NoUb.RoleNoUb … .correction`), from the lanes' inputs and the collective schedule. -/
theorem roleNoUb_corr (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) {S : TraceSched.CollSched L}
    {pr : Nat → Nat → Bool} (hsc : ValuesCorr.Sched p L X S pr)
    (hin : ∀ g < L.threads, Iface.IsCorr L g → ∀ k,
      ValuesCorr.CorrIn L X (Thread.tileMap p L) g k) :
    LocalUb.NoUb.RoleNoUb p L X .correction :=
  roleNoUb_corr_of hp hX ht hsc hin (hand_all hp)

end
end PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict

-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Spec
public import Lemmas.Kernel.Goals
import Kernels.InklingRelDecode.Proof.Top.Followed
import Kernels.InklingRelDecode.Proof.Top.Safe.Late
import Kernels.InklingRelDecode.Proof.Top.Safe.Base
import Kernels.InklingRelDecode.Proof.Top.Safe.Static
import Kernels.InklingRelDecode.Proof.Lib.StaticCode
import Kernels.InklingRelDecode.Proof.Top.Result.Output
import Kernels.InklingRelDecode.Proof.Top.Result.Lse
import Kernels.InklingRelDecode.Proof.Top.Result.Frame
import Kernels.InklingRelDecode.Proof.Protocol.Shared.ReadValues
import Kernels.InklingRelDecode.Proof.Top.Inputs
import Kernels.InklingRelDecode.Proof.Protocol.Shared.BaseZero
import Kernels.InklingRelDecode.Proof.Top.Safe.UbWeaken
import Kernels.InklingRelDecode.Proof.Protocol.Shared.GlobalReads
import Kernels.InklingRelDecode.Proof.Protocol.Shared.KvCopyForm

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

theorem safe (hp : Pre Q L m) : SafeGoal kernel Assumptions.all L m := by
  refine ⟨Lib.tcGroupUniform, fun X hX => ?_⟩
  have hf := followed hp hX
  have init := initRows_of hp hX hf
  have rows := mbarRows_of hp hX hf
  have words : RoleBytes L X := fun h => Protocol.Shared.role_bytes hp hX h
  have hu := Safe.noUb hp hX hf
  have gr := Protocol.Shared.global_reads hp hX hf (Protocol.Shared.tensor_input_bytes hp hX hf)
  have nub : ¬ Assumptions.inputReadOnly.ub L m X := fun h =>
    Safe.noAssumptionUb hp hX (Result.output_placed hp hX hf) ⟨_,by simp [Assumptions.all],h⟩
  have race := Safe.noRace hp hX hf rows init words (.of_noUb hu) gr nub
  have aligned := Safe.noAligned hp (Protocol.Shared.base_read hp hX hf) hX hf race
  simp only [Unsafe,
    Safe.noUb hp hX hf,
    Safe.noUnalloc hp hX hf rows init gr (Result.output_placed hp hX hf),
    race,
    Safe.noMixed hp hX hf rows init words hu gr nub,
    Safe.noBarMismatch hp hX aligned,
    Safe.noTma hp hX hf rows init,
    Safe.noTmemSource hp (Protocol.Shared.base_read hp hX hf) hX hf hu race rows init
      (Safe.completed hp hX hf hu race rows init nub),
    Safe.noAssumptionUb hp hX (Result.output_placed hp hX hf),
    aligned,
    Safe.noSharedLifetime hp (Protocol.Shared.base_read hp hX hf) hX hf hu rows init,
    Safe.noClc hX,
    Safe.noTensor hp hX,
    Safe.noTensorStore hX,
    Safe.noTensorAllocation hp hX hf,
    Safe.noTmemResource hp (Protocol.Shared.base_read hp hX hf) hX hf,
    Safe.noTmemRelease hp (Protocol.Shared.base_read hp hX hf) hX hf,
    Safe.noPollShape hX,
    Safe.noTmemAccess hp (Protocol.Shared.base_read hp hX hf) hX hf hu race rows init,
    Safe.noTcCommit hp hX,
    Safe.noTmemWrites hp (Protocol.Shared.base_read hp hX hf) hX hf hu race rows init,
    Safe.noTmemInstruction hp (Protocol.Shared.base_read hp hX hf)
      (Safe.completed hp hX hf hu race rows init nub) hX hf,
    Safe.noTmemReads hp (Protocol.Shared.base_read hp hX hf) hX hf hu race rows init,
    Safe.noRegister hp hX hf,
    Safe.noCtaBar hp hX hf words race,
    Safe.noCluster hX,
    Safe.noWarpDivergence hp hX hf rows,
    Safe.noMatrix hX,
    Safe.noUninit init, or_self, not_false_eq_true]

end PTX.Kernels.InklingRelDecode.Proof.Top

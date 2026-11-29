-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Spec
public import Lemmas.Clc.ClcExecution
public import Lemmas.Flow.NotMatrix
import Lemmas.Flow.NotClc
import Lemmas.V5.Cert.StaticSafe

public section

/-! # The classes of `Unsafe` the decoded code excludes: CLC, matrix, cluster

Static scans of the decoded program, each evaluated once (`decide +kernel`) and delegated to
`Lemmas.V5.Cert.StaticSafe`: no cancellation request (`noClcUnsafe`), no warp matrix instruction
(`noMatrixUnsafe`), no cluster collective (`noClusterFault`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow PTX.V5.Cert

variable {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}

/-! ### Cancellation, matrix and cluster instructions -/

private theorem noClcCode : kernel.code.all (fun ins => !clcOp ins.op) = true := by
  decide +kernel

/-- No cancellation request is issued. -/
theorem noClcIssue (hX : Consistent l kernel A m X) {i : EvId} {s : Clc.Spec}
    {targets : List Nat} (hi : X.ClcIssue i s targets) : False := by
  obtain ⟨_, he⟩ := hi
  exact no_kind_of_code hX clcOp (fun k => ∃ s t, k = .clcIssue s t)
    (fun _ ⟨_, _, h⟩ => by cases h) (fun hf ⟨_, _, hk⟩ => fires_clcIssue_op hf hk)
    noClcCode he ⟨_, _, rfl⟩

/-- **ERR-CLC**: no cancellation request, so no cancellation fault. -/
theorem noClcUnsafe (hX : Consistent l kernel A m X) : ¬ ClcUnsafe l X :=
  noClcUnsafe_of_scan hX noClcCode

private theorem noMatrixCode : kernel.code.all (fun ins => !matrixOp ins.op) = true := by
  decide +kernel

/-- **ERR-WARP-MATRIX**: the kernel issues no warp-level matrix instruction. -/
theorem noMatrixUnsafe (hX : Consistent l kernel A m X) : ¬ MatrixUnsafe l A X :=
  not_matrixUnsafe_of_none l (fun _ _ h => no_matrix_of_code hX noMatrixCode h)

/-- **No event is a warp-level matrix instruction.** -/
theorem noMatrixEvent (hX : Consistent l kernel A m X) {i : EvId} {e : Event}
    (he : X.get i = some e) : isMatrix e = false :=
  no_matrix_of_code hX noMatrixCode he

private theorem noClusterCode : kernel.code.all (fun ins => !clusterOp ins.op) = true := by
  decide +kernel

theorem noClusterEvent (hX : Consistent l kernel A m X) {i : EvId} {pc : Nat} {op : ClusterOp}
    (he : X.get i = some ⟨pc, .cluster op⟩) : False :=
  noClusterEvent_of_scan hX noClusterCode he

/-- **ERR-CLUSTER-BARRIER**: an exit record cannot fail, and no cluster collective is issued. -/
theorem noClusterFault (hX : Consistent l kernel A m X) : ¬ ClusterFault l X :=
  noClusterFault_of_scan hX noClusterCode

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

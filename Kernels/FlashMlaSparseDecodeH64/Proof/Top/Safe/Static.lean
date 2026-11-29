-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Assumptions
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.StaticCode
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.StaticCommit
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.StaticPoll

public section

/-! # Static safety classes

The seven safety classes of Core's `Unsafe` that are static checks of the decoded program
(`Lib/StaticCode.lean`, `Lib/StaticPoll.lean`, `Lib/StaticCommit.lean`): no cancellation fault,
no cluster barrier fault, no undefined warp matrix instance, canonical poll shapes, valid commit
groups, no unruled tensor-store reduction, and no warp-divergent uniform instruction. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **ERR-CLC**: no cancellation fault. -/
theorem Safe.noClc (_hp : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) :
    ¬ ClcUnsafe L X :=
  noClcUnsafe hX

/-- **ERR-CLUSTER-BARRIER**: no cluster barrier fault. -/
theorem Safe.noClusterFault (_hp : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) :
    ¬ ClusterFault L X :=
  Proof.noClusterFault hX

/-- **ERR-WARP-MATRIX**: no undefined warp matrix instance. -/
theorem Safe.noMatrix (_hp : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) :
    ¬ MatrixUnsafe L Assumptions.all X :=
  noMatrixUnsafe hX

/-- **ERR-POLL-SHAPE**: every poll is a canonical spin. -/
theorem Safe.noPollShape (_hp : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) :
    ¬ PollShapeUnsafe kernel X :=
  noPollShapeUnsafe hX

/-- **ERR-TC-COMMIT**: every commit targets an existing group. -/
theorem Safe.noTcCommit (hp : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) :
    ¬ TcCommitUnsafe L X :=
  noTcCommitUnsafe hp hX

/-- **ERR-REDUCTION-NO-RULE**: no reduction without a rule. -/
theorem Safe.noTensorStore (_hp : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) :
    ¬ TensorStoreUnsafe Assumptions.all X :=
  noTensorStoreUnsafe hX

/-- **ERR-NONUNIFORM-GUARD**: no warp-divergent control flow at a uniform instruction. -/
theorem Safe.noWarpDivergence (_hp : Pre P L mem0) {X : Execution}
    (_hX : Consistent L kernel Assumptions.all mem0 X) :
    ¬ WarpDivergent L kernel Assumptions.all X :=
  noWarpDivergent

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top

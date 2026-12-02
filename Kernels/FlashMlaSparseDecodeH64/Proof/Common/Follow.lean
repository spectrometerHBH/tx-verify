-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Lemmas.V5.Progress.Rank
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Generic
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Table
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Time

public section

/-! # The following premise of one execution

`Follow P L X`: every launched thread of `X` is followed by the glued thread machine
(`Common/Roles.lean`) with the role table's invariant at each of its events
(`V5.Frame.FollowedAt`, `Common/Table.lean`). It is the name the exports and the classes
above the roles take (`(hFw : Follow P L X)`), without its body: a theorem that takes it does not
read the machine or the role table, so a role lane's change of either rebuilds only the proofs that
open it (`Common/FollowView.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

/-- **The thread machine follows every launched thread of `X`.** -/
@[expose]
def Follow (P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ g < L.threads, ∀ k, V5.Frame.FollowedAt (threadSite P L) (table P L).J X g k

/-- **The glued time table** of the progress layer: the thread machine with the time of each
state (`Common/Time.lean`), by name only (its body is `Common/FollowView.lean`'s `timed_eq`). -/
@[expose]
noncomputable def timed (P : Params) (L : Launch) :
    V5.Progress.Timed .deferred kernel Assumptions.all L :=
  ⟨threadSite P L, time P L⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

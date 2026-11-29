-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MbarRows.Base
public import Kernels.FlashMlaSparseDecodeH64.Proof.Index.Cnt
public import Kernels.FlashMlaSparseDecodeH64.Proof.Index.Machine
public import Kernels.FlashMlaSparseDecodeH64.Proof.Index.Ref
public import Kernels.FlashMlaSparseDecodeH64.Proof.Index.Shape
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.IndexLive
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Where

public section

/-! # Role-scoped view of the thread machine for the index warp

Exposes the index warp's state and firing lemmas on top of `Common.Follow` and `Index.*`, hiding
`Common.{Roles,Where,IndexLive}` behind private imports so edits to other roles do not rebuild
`Index/Export/*`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.RoleView
open PTX PTX.Proof PTX.Flow MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- **A trace event at a pc of the index code** is fired from an index state whose reference
invariant holds at the thread's prefix counts. -/
theorem index_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 2332 ≤ e.pc ∧ e.pc < 2587) :
    ∃ d, Index.Ref P L g d (fun c => ((X.tr g).take k).countP (Index.cls c)) ∧
      Index.Ev P L g d e ∧ warp L g = 7 :=
  Proof.index_at hp hX hFw he hub hr

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.RoleView

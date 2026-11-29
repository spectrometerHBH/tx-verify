-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MbarRows.Base
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Cnt
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control.Machine
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Ref
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Shape
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Where

public section

/-! # Role-scoped view of the thread machine for warpgroup 0

Exposes warpgroup 0's state lemma on top of `Common.Follow` and `Wg0.*`, hiding
`Common.{Roles,Where}` behind private imports so edits to other roles do not rebuild
`Wg0/Export/*`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.RoleView
open PTX PTX.Proof PTX.Flow MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- **A trace event at a pc of warpgroup 0's code** is fired from a warpgroup-0 state whose
reference invariant holds at the thread's prefix counts. -/
theorem wg0_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 103 ≤ e.pc ∧ e.pc < 1842) :
    ∃ d : (Wg0.Control.code P L g (warpW L g)).D,
      Wg0.Ref P L g d (fun c => ((X.tr g).take k).countP (Wg0.cls c)) ∧
      Wg0.Ev P L g (warpW L g) d e ∧ warp L g < 4 :=
  Proof.wg0_at hp hX hFw he hub hr

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.RoleView

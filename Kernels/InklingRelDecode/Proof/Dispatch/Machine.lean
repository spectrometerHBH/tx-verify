-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Contracts
public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5Regs

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Dispatch
open PTX PTX.Proof

noncomputable section


export Ref.Dispatch (Site.pc target readTarget D next)

/-- Inherited live registers survive every dispatch round. The address register 536 is
recomputed by the add at 2339 from the shared base and the startup shuffle result. -/
@[expose] def valueOf (L : Launch) (g : Nat) (x : BitVec 64) (inherited : Nat → Value) : Nat → Value
  | 3 => .pred (decide (g % L.block < 32))
  | 465 => .bits 32 x
  | 534 => .bits 32 (truncBits 32 (BitVec.ofNat 64 (L.sharedBase + 0)))
  | 536 => .bits 32 (truncBits 32 (
      truncBits 32 (truncBits 32 (BitVec.ofNat 64 (L.sharedBase + 0))) +
      truncBits 32 x))
  | r => inherited r


end
end PTX.Kernels.InklingRelDecode.Proof.Dispatch

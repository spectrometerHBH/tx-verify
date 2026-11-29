-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Spec
public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Proof.Common.LateThread

public section

/-! # The entry of the epilogue, as importers see it -/

namespace PTX.Kernels.InklingRelDecode.Proof

/-- **The lane enters the epilogue typed** at its event `i` (`EpiAt`). -/
@[expose] def EpiEntry (Q : Params) (L : Launch) (X : Execution) (g i : Nat) : Prop :=
  EpiAt Q L X g i

end PTX.Kernels.InklingRelDecode.Proof

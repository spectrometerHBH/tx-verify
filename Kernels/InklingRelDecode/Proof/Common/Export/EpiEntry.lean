-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Lemmas.V5.Core.Exec
public import Lemmas.V5.Cert.SymExec
public import Lemmas.V5.Machine
import Lemmas.V5.Core.Tmpl
public import Kernels.InklingRelDecode.Proof.Common.Staged.LateThread
public import Kernels.InklingRelDecode.Spec
public import Kernels.InklingRelDecode.Assumptions

/-! ## Common.Export.EpiEntry -/

section

public section

/-! # The entry of the epilogue, as importers see it -/

namespace PTX.Kernels.InklingRelDecode.Proof

/-- **The lane enters the epilogue typed** at its event `i` (`EpiAt`). -/
@[expose] def EpiEntry (Q : Params) (L : Launch) (X : Execution) (g i : Nat) : Prop :=
  EpiAt Q L X g i

end PTX.Kernels.InklingRelDecode.Proof

end
end

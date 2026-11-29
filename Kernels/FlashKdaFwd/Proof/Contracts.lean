-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashKdaFwd.Proof.Top.Final

@[expose] public section

/-! # Pure-PCC v5.3 contracts for `FlashKdaFwd`

State-free, PC-free, register-free, AST-free interface between the thread refinement layer
(`Ref/`) and the upper layers (`Top/`, `Protocol/`, `Progress/`, `Math/`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof
open PTX

/-- The top-level contract structure required from the reference and value layers. -/
abbrev KernelContracts := Top.Contracts

end PTX.Kernels.FlashKdaFwd.Proof

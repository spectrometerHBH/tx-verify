-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashAttn4Fwd.Proof.SafeFacts
import Kernels.FlashAttn4Fwd.Proof.ResultFacts
import Kernels.FlashAttn4Fwd.Proof.Progress.Assembly
import Kernels.FlashAttn4Fwd.Proof.Ref.FactsMachine
import Kernels.FlashAttn4Fwd.Proof.Ref.FactsWaits
import Kernels.FlashAttn4Fwd.Proof.Ref.FactsAccessRoles
import Kernels.FlashAttn4Fwd.Proof.Ref.FactsBar2
import Kernels.FlashAttn4Fwd.Proof.Ref.FactsWarp
import Kernels.FlashAttn4Fwd.Proof.Ref.FactsWarpRoles
import Kernels.FlashAttn4Fwd.Proof.Ref.FactsCollSched
import Kernels.FlashAttn4Fwd.Proof.Ref.FactsWarpColl
import Kernels.FlashAttn4Fwd.Proof.Ref.FactsSchedTc

public section

/-! # The thread facts not yet proved: none

This file bundled, as `Open`, the statements the assembly of the thread layer's interface
(`FactsAll*.lean`) still took as premises. Every one is now proved, so it holds nothing; it keeps
the imports the assembly files share. -/

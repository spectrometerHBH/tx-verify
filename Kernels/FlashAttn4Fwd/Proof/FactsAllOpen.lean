-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashAttn4Fwd.Proof.SafeFacts
import Kernels.FlashAttn4Fwd.Proof.ResultFacts
import Kernels.FlashAttn4Fwd.Proof.Progress.Assembly
import Kernels.FlashAttn4Fwd.Proof.Thread.FactsMachine
import Kernels.FlashAttn4Fwd.Proof.Thread.FactsWaits
import Kernels.FlashAttn4Fwd.Proof.Thread.FactsAccessRoles
import Kernels.FlashAttn4Fwd.Proof.Thread.FactsBar2
import Kernels.FlashAttn4Fwd.Proof.Thread.FactsWarp
import Kernels.FlashAttn4Fwd.Proof.Thread.FactsWarpRoles
import Kernels.FlashAttn4Fwd.Proof.Thread.FactsCollSched
import Kernels.FlashAttn4Fwd.Proof.Thread.FactsWarpColl
import Kernels.FlashAttn4Fwd.Proof.Thread.FactsSchedTc

public section

/-! # The thread facts not yet proved: none

This file bundled, as `Open`, the statements the assembly of the thread layer's interface
(`FactsAll*.lean`) still took as premises. Every one is now proved, so it holds nothing; it keeps
the imports the assembly files share. -/

-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Contracts
public import Kernels.FlashAttn4Fwd.Proof.Ref.Sites
public import Lemmas.V5.Domain.Trace

public section

namespace PTX.Kernels.FlashAttn4Fwd.Proof

theorem kernel_wait_loops_middle :
    PTX.V5.Domain.waitLoopPcs kernel ((Ref.Sites.mbarWait.toList.drop 14).take 14) = true := by
  decide +kernel

end PTX.Kernels.FlashAttn4Fwd.Proof

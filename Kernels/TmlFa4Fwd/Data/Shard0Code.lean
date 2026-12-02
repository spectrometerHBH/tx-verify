-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Data.Decoded

@[expose] public section

/-! Generated instruction data for the Shard0 certificate. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Cert.Shard0
open PTX

abbrev basePc : Nat := 0

def shardCode : List Instr := PTX.Kernels.TmlFa4Fwd.Decoded.code0 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code1 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code2 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code3 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code4 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code5

end PTX.Kernels.TmlFa4Fwd.Proof.Cert.Shard0

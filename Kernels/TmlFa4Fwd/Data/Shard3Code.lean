-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Data.Decoded

@[expose] public section

/-! Generated instruction data for the Shard3 certificate. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Cert.Shard3
open PTX

abbrev basePc : Nat := 2784

def shardCode : List Instr := PTX.Kernels.TmlFa4Fwd.Decoded.code87 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code88 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code89 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code90 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code91 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code92 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code93 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code94 ++ PTX.Kernels.TmlFa4Fwd.Decoded.code95 ++
    PTX.Kernels.TmlFa4Fwd.Decoded.code96

end PTX.Kernels.TmlFa4Fwd.Proof.Cert.Shard3

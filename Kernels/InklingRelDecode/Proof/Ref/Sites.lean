-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.Live0
public import Kernels.InklingRelDecode.Proof.Ref.Live1
public import Kernels.InklingRelDecode.Proof.Ref.Live2
public import Kernels.InklingRelDecode.Proof.Ref.Live3
public import Kernels.InklingRelDecode.Proof.Ref.Live4
public import Kernels.InklingRelDecode.Proof.Ref.Live5
import Kernels.InklingRelDecode.Proof.Cert.Exhaustive
import Kernels.InklingRelDecode.Proof.Cert.Shard0
import Kernels.InklingRelDecode.Proof.Cert.Shard1
import Kernels.InklingRelDecode.Proof.Cert.Shard2
import Kernels.InklingRelDecode.Proof.Cert.Shard3
import Kernels.InklingRelDecode.Proof.Cert.Shard4
import Kernels.InklingRelDecode.Proof.Cert.Shard5

public section

namespace PTX.Kernels.InklingRelDecode.Flow

/-- Registers live before instruction `pc`. -/
@[expose] noncomputable def live (pc : Nat) : List Nat :=
  bif Nat.blt pc 2856 then
    (bif Nat.blt pc 1500 then
      (bif Nat.blt pc 500 then
        liveIn_0 pc
      else
        (bif Nat.blt pc 1000 then
          liveIn_1 pc
        else
          liveIn_2 pc
        )
      )
    else
      (bif Nat.blt pc 2000 then
        liveIn_3 pc
      else
        (bif Nat.blt pc 2500 then
          liveIn_4 pc
        else
          liveIn_5 pc
        )
      )
    )
  else []

end PTX.Kernels.InklingRelDecode.Flow

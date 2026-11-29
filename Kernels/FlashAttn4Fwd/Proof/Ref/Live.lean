-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.Live0
public import Kernels.FlashAttn4Fwd.Proof.Ref.Live1
public import Kernels.FlashAttn4Fwd.Proof.Ref.Live2
public import Kernels.FlashAttn4Fwd.Proof.Ref.Live3
public import Kernels.FlashAttn4Fwd.Proof.Ref.Live4
public import Kernels.FlashAttn4Fwd.Proof.Ref.Live5
public import Kernels.FlashAttn4Fwd.Proof.Ref.Live6
public import Kernels.FlashAttn4Fwd.Proof.Ref.Live7
public import Kernels.FlashAttn4Fwd.Proof.Ref.Live8
public import Kernels.FlashAttn4Fwd.Proof.Ref.Live9

public section

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Ref.Live

@[expose] def live (pc : Nat) : List Nat :=
  bif Nat.blt pc 4897 then
    (bif Nat.blt pc 2500 then
      (bif Nat.blt pc 1000 then
        (bif Nat.blt pc 500 then liveIn_0 pc else liveIn_1 pc)
      else
        (bif Nat.blt pc 1500 then liveIn_2 pc
        else (bif Nat.blt pc 2000 then liveIn_3 pc else liveIn_4 pc)))
    else
      (bif Nat.blt pc 3500 then
        (bif Nat.blt pc 3000 then liveIn_5 pc else liveIn_6 pc)
      else
        (bif Nat.blt pc 4000 then liveIn_7 pc
        else (bif Nat.blt pc 4500 then liveIn_8 pc else liveIn_9 pc))))
  else []

end PTX.Kernels.FlashAttn4Fwd.Proof.Ref.Live

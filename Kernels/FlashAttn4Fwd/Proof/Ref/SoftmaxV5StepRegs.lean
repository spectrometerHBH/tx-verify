-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxDef

public section

/-! # Register aliases for softmax arithmetic continuations -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
/-! ## Register names

The scalar registers the integer pieces below hold, named after the instructions that read or
write them (`SoftmaxDef`: `rStatsPar`, `rTilePar`, ...; checked by `nregs_eq`). -/

/-- The parities of the statistics and score polls, `n - 1`, the trip, the warp index. -/
abbrev nStatsPar : Nat := 3934
abbrev nTilePar : Nat := 3935
abbrev nTripsM1 : Nat := 404
abbrev nTrip : Nat := 3931
abbrev nWarp : Nat := 336
/-- The stage's row base, the thread index, the sequence length. -/
abbrev nRow0 : Nat := 2053
abbrev nTid : Nat := 2054
abbrev nSk : Nat := 665
/-- A loop trip's Tensor Memory addresses (loads `0 … 3`, stores `1`, `3`). -/
abbrev nLd0 : Nat := 2057
abbrev nLd1 : Nat := 2059
abbrev nLd2 : Nat := 2060
abbrev nLd3 : Nat := 2058
abbrev nSt1 : Nat := 2062
abbrev nSt3 : Nat := 2061
/-- The tests `n ≤ 1` (after the first tile) and `t + 2 < n` (after a loop tile). -/
abbrev nNoLoop : Nat := 278
abbrev nLoopT : Nat := 286

theorem nregs_eq : rStatsPar = nStatsPar ∧ rTilePar = nTilePar ∧
    rTripsM1 = nTripsM1 ∧ rTrip = nTrip ∧ rWarp = nWarp ∧ rRow0 = nRow0 ∧ rTid = nTid ∧
    rSk = nSk ∧ rLdAddr true 0 = nLd0 ∧ rLdAddr true 1 = nLd1 ∧ rLdAddr true 2 = nLd2 ∧
    rLdAddr true 3 = nLd3 ∧ rStAddr true 1 = nSt1 ∧ rStAddr true 3 = nSt3 ∧
    rNoLoop = nNoLoop ∧ dstAt (Site.pc .lSt - 10) = nLoopT := by
  decide +kernel

end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

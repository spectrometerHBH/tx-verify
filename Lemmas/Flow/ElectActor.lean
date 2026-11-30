-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.Flow.Elect
public import Lemmas.V5.Domain.Ops

@[expose] public section

/-! # One elected thread per warp

Re-exports `PTX.sameWarp_eq_of_lane_eq` and `PTX.selected_elect_thread_unique` from
`Lemmas.V5.Domain.Ops`. -/

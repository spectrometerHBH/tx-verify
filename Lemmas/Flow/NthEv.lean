-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Core.Exec

@[expose] public section

/-! # The `n`-th event of a thread matching a predicate

Re-exports `nthEv` and its lemmas from `Lemmas.V5.Core.Exec`. -/

namespace PTX.Flow
export PTX.V5.Core (exists_nth eq_of_count_eq countP_take_mono countP_take_le_length
  nthEv countP_take_succ nthEv_unique exists_nthEv nthEv_spec nthEv_eq nthEv_lt_iff
  nthEv_spec_of_get nthEv_lt)
end PTX.Flow

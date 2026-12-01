-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Assumptions

@[expose] public section

/-!
# Audit: `tcgen05.ld` data flow

Each check evaluates the decoded program. The assumptions do not depend on these theorems: each
constructor applies only at its listed sites (and `tcLdDataflowAt` only where `ldConsumedAt`
holds); the checks confirm that the lists name the instructions `DECISIONS.md` describes.

The sites are split into parts so that each `decide +kernel` check stays small.
-/

namespace PTX.Kernels.FlashAttn4Fwd.Assumptions
open PTX

/-- The listed loads pass the data-flow check of `tcLdDataflowAt`. -/
theorem tcLdSites_consumed_0a0 :
    [1266].all
      (Assumption.ldConsumedAt kernel) = true := by
  decide +kernel

/-- The listed loads pass the data-flow check of `tcLdDataflowAt`. -/
theorem tcLdSites_consumed_0a1 :
    [1283].all
      (Assumption.ldConsumedAt kernel) = true := by
  decide +kernel

/-- The listed loads pass the data-flow check of `tcLdDataflowAt`. -/
theorem tcLdSites_consumed_0b0 :
    [1300].all
      (Assumption.ldConsumedAt kernel) = true := by
  decide +kernel

/-- The listed loads pass the data-flow check of `tcLdDataflowAt`. -/
theorem tcLdSites_consumed_0b1 :
    [1317].all
      (Assumption.ldConsumedAt kernel) = true := by
  decide +kernel

/-- The listed loads pass the data-flow check of `tcLdDataflowAt`. -/
theorem tcLdSites_consumed_0c :
    [2728, 2745].all
      (Assumption.ldConsumedAt kernel) = true := by
  decide +kernel

/-- The listed loads pass the data-flow check of `tcLdDataflowAt`. -/
theorem tcLdSites_consumed_0d :
    [2762, 2779].all
      (Assumption.ldConsumedAt kernel) = true := by
  decide +kernel

/-- The listed loads pass the data-flow check of `tcLdDataflowAt`. -/
theorem tcLdSites_consumed_0e :
    [3858, 3885].all
      (Assumption.ldConsumedAt kernel) = true := by
  decide +kernel

/-- The listed loads pass the data-flow check of `tcLdDataflowAt`. -/
theorem tcLdSites_consumed_1 :
    [3911, 3937, 3963, 3989, 4015, 4041, 4077, 4104, 4130, 4156].all
      (Assumption.ldConsumedAt kernel) = true := by
  decide +kernel

/-- The listed loads pass the data-flow check of `tcLdDataflowAt`. -/
theorem tcLdSites_consumed_2 :
    [4182, 4208, 4234, 4260, 4308, 4343, 4378, 4413, 4448, 4483].all
      (Assumption.ldConsumedAt kernel) = true := by
  decide +kernel

/-- The listed loads pass the data-flow check of `tcLdDataflowAt`. -/
theorem tcLdSites_consumed_3 :
    [4518, 4553, 4604, 4639, 4674, 4709, 4744, 4779, 4814, 4849].all
      (Assumption.ldConsumedAt kernel) = true := by
  decide +kernel

end PTX.Kernels.FlashAttn4Fwd.Assumptions

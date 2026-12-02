-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Assumptions
import Kernels.FlashAttn4Fwd.Audit.TcLdConsumed1
import Kernels.FlashAttn4Fwd.Audit.TcLdConsumed2
import Kernels.FlashAttn4Fwd.Audit.TcLdConsumed3

public section

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX

/-- The correction loads have the implicit wait, using the audited data-flow checks. -/
theorem corr_tcLdWait {pc : Nat} (hs : pc ∈ Assumptions.tcLdSites.drop 8) :
    Assumptions.tcLd.tcLdWait pc = true := by
  have hall : (Assumptions.tcLdSites.drop 8).all (Assumption.ldConsumedAt kernel) = true := by
    change ([3858, 3885] ++ [3911, 3937, 3963, 3989, 4015, 4041, 4077, 4104, 4130, 4156] ++
      [4182, 4208, 4234, 4260, 4308, 4343, 4378, 4413, 4448, 4483] ++
      [4518, 4553, 4604, 4639, 4674, 4709, 4744, 4779, 4814, 4849]).all
      (Assumption.ldConsumedAt kernel) = true
    simp only [List.all_append, Assumptions.tcLdSites_consumed_0e,
      Assumptions.tcLdSites_consumed_1, Assumptions.tcLdSites_consumed_2,
      Assumptions.tcLdSites_consumed_3, Bool.and_self]
  have hc := List.all_eq_true.mp hall pc hs
  have hm : Assumptions.tcLdSites.contains pc = true :=
    List.contains_iff_mem.mpr (List.mem_of_mem_drop hs)
  simpa [Assumptions.tcLd, Assumption.tcLdDataflowAt, hc] using hm

end PTX.Kernels.FlashAttn4Fwd.Proof.Correction

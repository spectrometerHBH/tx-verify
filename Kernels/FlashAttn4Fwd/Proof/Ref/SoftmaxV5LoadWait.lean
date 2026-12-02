-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxDef
import Kernels.FlashAttn4Fwd.Audit.TcLdConsumed0a0
import Kernels.FlashAttn4Fwd.Audit.TcLdConsumed0a1
import Kernels.FlashAttn4Fwd.Audit.TcLdConsumed0b0
import Kernels.FlashAttn4Fwd.Audit.TcLdConsumed0b1
import Kernels.FlashAttn4Fwd.Audit.TcLdConsumed0c
import Kernels.FlashAttn4Fwd.Audit.TcLdConsumed0d

public section

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX

/-- A listed load that passes the data-flow check has the implicit wait. -/
theorem tcLdWait_of {pc : Nat} (hs : Assumptions.tcLdSites.contains pc = true)
    (hc : Assumption.ldConsumedAt kernel pc = true) : asms.any (·.tcLdWait pc) = true :=
  List.any_eq_true.mpr ⟨Assumptions.tcLd, by simp [asms, Assumptions.all],
    by simpa [Assumptions.tcLd, Assumption.tcLdDataflowAt, hc] using hs⟩

/-- The score loads have the implicit wait (the audit's data-flow checks). -/
theorem wait_ld (lp : Bool) (c : Fin 4) : asms.any (·.tcLdWait (Site.ld lp c).pc) = true := by
  have c0 := List.all_eq_true.mp Assumptions.tcLdSites_consumed_0c
  have d0 := List.all_eq_true.mp Assumptions.tcLdSites_consumed_0d
  cases lp <;> rcases fin4_cases c with rfl | rfl | rfl | rfl
  · exact tcLdWait_of (pc := 1266) (by decide) (by simpa using Assumptions.tcLdSites_consumed_0a0)
  · exact tcLdWait_of (pc := 1283) (by decide) (by simpa using Assumptions.tcLdSites_consumed_0a1)
  · exact tcLdWait_of (pc := 1300) (by decide) (by simpa using Assumptions.tcLdSites_consumed_0b0)
  · exact tcLdWait_of (pc := 1317) (by decide) (by simpa using Assumptions.tcLdSites_consumed_0b1)
  · exact tcLdWait_of (pc := 2728) (by decide) (c0 _ (by simp))
  · exact tcLdWait_of (pc := 2745) (by decide) (c0 _ (by simp))
  · exact tcLdWait_of (pc := 2762) (by decide) (d0 _ (by simp))
  · exact tcLdWait_of (pc := 2779) (by decide) (d0 _ (by simp))

end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

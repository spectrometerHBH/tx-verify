-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionV5Ops
public import Lemmas.V5.Step.Combinators
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Cert.Paths7
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard8
import Kernels.FlashAttn4Fwd.Proof.Cert.Paths8
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9
import Kernels.FlashAttn4Fwd.Proof.Cert.Paths9
import Lemmas.V5.Arith
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tma
import Tactics.PccClose
import Mathlib.Tactic.FinCases
public import Kernels.FlashAttn4Fwd.Proof.Ref.ValueOpsRun

public section

/-! # Invariant tactic for correction successors -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step

/-- The invariant of a successor whose item, trip and word are the state's or follow from it. -/
macro "inv_tac" hi:term : tactic => `(tactic| (
  obtain ⟨_, _, _, _, _⟩ := $hi
  constructor <;> simp_all [Site.inItem, Site.inTrip, Site.rescale]))

end PTX.Kernels.FlashAttn4Fwd.Proof.Correction

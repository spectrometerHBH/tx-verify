-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionV5Ctl
public import Kernels.FlashAttn4Fwd.Proof.Ref.ValueOpsRun
public import Lemmas.V5.ThreadKit
public import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionV5Scalar
public import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionV5Setup
public import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionV5Events

public section

/-! # Step obligations and entry of the correction warps -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction

section
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-- **Every correction state discharges its step obligation.** -/
theorem steps (hpre : Pre P L mem0) (hg : g < L.threads) : ∀ d, (machine L g).StepAt d := by
  intro d
  cases hs : d.site with
  | setMaxReg => exact step_setMaxReg d hs
  | bar0 => exact step_bar0 hpre hg d hs
  | free st =>
    obtain rfl | rfl := fin2_cases st
    · exact step_free0 hpre hg d hs
    · exact step_free1 hpre hg d hs
  | sync st gen =>
    obtain rfl | rfl := fin2_cases st <;> cases gen
    · exact step_sync00 d hs
    · exact step_sync01 d hs
    · exact step_sync02 d hs
    · exact step_sync10 hpre d hs
    · exact step_sync11 d hs
    · exact step_sync12 d hs
  | credit c =>
    fin_cases c
    · exact step_credit0 d hs
    · exact step_credit1 d hs
    · exact step_credit2 hpre d hs
    · exact step_credit3 d hs
    · exact step_credit4 d hs
    · exact step_credit5 d hs
  | ldA st =>
    obtain rfl | rfl := fin2_cases st
    · exact step_ldA0 hpre d hs
    · exact step_ldA1 hpre d hs
  | vote st =>
    obtain rfl | rfl := fin2_cases st
    · exact step_vote0 hpre d hs
    · exact step_vote1 hpre d hs
  | rld st j => exact step_rld st j d hs
  | rldW st j => exact step_rldW st j d hs
  | rst st j => exact step_rst st j d hs
  | rwait st =>
    obtain rfl | rfl := fin2_cases st
    · exact step_rwait0 d hs
    · exact step_rwait1 d hs
  | oFree st fin =>
    obtain rfl | rfl := fin2_cases st <;> cases fin
    · exact step_oFree0 d hs
    · exact step_oFreeF0 d hs
    · exact step_oFree1 d hs
    · exact step_oFreeF1 d hs
  | ldL st =>
    obtain rfl | rfl := fin2_cases st
    · exact step_ldL0 hpre d hs
    · exact step_ldL1 hpre d hs
  | oWait st =>
    obtain rfl | rfl := fin2_cases st
    · exact step_oWait0 d hs
    · exact step_oWait1 d hs
  | fWait st =>
    obtain rfl | rfl := fin2_cases st
    · exact step_fWait0 d hs
    · exact step_fWait1 d hs
  | fld st j => exact step_fld st j d hs
  | fldW st j => exact step_fldW st j d hs
  | fst st j h el => exact step_fst st j h el d hs
  | fence st =>
    obtain rfl | rfl := fin2_cases st
    · exact step_fence0 d hs
    · exact step_fence1 d hs
  | staged st =>
    obtain rfl | rfl := fin2_cases st
    · exact step_staged0 d hs
    · exact step_staged1 hpre d hs
  | tailWait => exact step_tailWait d hs
  | barEnd => exact step_barEnd d hs
  | exit => exact step_exit d hs

/-- **The correction role's machine is sound** from its entry: every state discharges its step
obligation, and the prologue's hand-off is a good state of `start`. -/
theorem entry_good {t : TState} (he : Entry L g .corr t) :
    (machine L g).Good (some (machine L g).init) t :=
  PTX.V5.SiteMachine.good_of_atD (entry he).1 (entry he).2

end

end PTX.Kernels.FlashAttn4Fwd.Proof.Correction

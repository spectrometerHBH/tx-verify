-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Softmax
public import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxControlV5
import Kernels.TmlFa4Fwd.Assumptions.Transparency
import Kernels.TmlFa4Fwd.Proof.Cert.Shard0
import Kernels.TmlFa4Fwd.Proof.Cert.Shard3
import Kernels.TmlFa4Fwd.Proof.Cert.Shard4
import Kernels.TmlFa4Fwd.Proof.Cert.Shard5
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
import Kernels.TmlFa4Fwd.Proof.Cert.Regs
import Lemmas.Hw.Register.RegisterFrame
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.SiteStep.Mem
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tc
import Lemmas.V5.SiteStep.Tma
import Lemmas.V5.Step.Combinators
import Lemmas.V5.Step.OutRun
import Tactics.PccClose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

import Kernels.TmlFa4Fwd.Proof.Ref.SoftOpsRun
import Tactics.KernelRfl
import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxDataV5Base
import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxDataV50
import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxDataV51
import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxDataV52

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Arith PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open Cert
noncomputable section
set_option maxRecDepth 8192
/-! ## Data dispatcher -/

private theorem dataStep {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (d : D) : Step0 p L g d := by
  rcases d with ⟨site, v, k, acc⟩
  cases site with
  | sld r c => exact dataStep_sld r c v k acc
  | sldw c => exact dataStep_sldw c v k acc
  | bld b c => exact dataStep_bld b c v k acc
  | ws r => exact dataStep_ws r v k acc
  | wb b => exact dataStep_wb b v k acc
  | pwend r => exact dataStep_pwend r v k acc
  | fence b => exact dataStep_fence b v k acc
  | bsync b => exact dataStep_bsync b v k acc
  | barr b => exact dataStep_barr b v k acc
  | stat pl => exact dataStep_stat pl v k acc
  | narr r => exact dataStep_narr hp r v k acc
  | pst r q => exact dataStep_pst r q v k acc
  | pwst r j => exact dataStep_pwst r j v k acc
  | parr r => exact dataStep_parr r v k acc
  | pws r => exact dataStep_pws r v k acc
  | pel r => exact dataStep_pel r v k acc
  | parr2 r => exact dataStep_parr2 r v k acc
  | setmax | bar1 | word _ | down _ | up _ _ | total _ | vote _ | pre _ | tiles _ | q0 | q1
  | uk | wq | fin _ | finarr | wend _ | barEnd _ | exit _ => exact dT_step rfl


end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data


namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Arith PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open Cert
noncomputable section
set_option maxRecDepth 8192
/-- **The tracked-register step of every site**. -/
private theorem trkStep {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (hw : g % L.block / 32 < 8) (d : D) : TrkStep p L g d := by
  rcases d with ⟨site, v, k, acc⟩
  cases site with
  | sld r c => exact trk_sld r c v k acc
  | sldw c => exact trkStep_sldw hp hg hw c v k acc
  | bld b c => exact trk_bld b c v k acc
  | ws r => exact trk_ws r v k acc
  | wb b => exact trk_wb b v k acc
  | fence b => exact trk_fence b v k acc
  | stat pl => exact trk_stat pl v k acc
  | pwst r j => exact trk_pwst r j v k acc
  | pws r => exact trk_pws r v k acc
  | pel r => exact trk_pel r v k acc
  | parr2 r => exact trk_parr2 r v k acc
  | fin j => exact trk_fin j v k acc
  | bsync b =>
    cases b
    · exact trkStep_bsync_false hp hg hw v k acc
    · exact trkStep_bsync_true hp hg hw v k acc
  | barr b =>
    cases b
    · exact trkStep_barr_false hp hg hw v k acc
    · exact trkStep_barr_true hp hg hw v k acc
  | narr r =>
    cases r
    · exact trkStep_narr_first hp hg hw v k acc
    · exact trkStep_narr_bias hp hg hw v k acc
    · exact trkStep_narr_plain hp hg hw v k acc
  | pst r q =>
    cases r
    · exact trkStep_pst_first hp hg hw q v k acc
    · exact trkStep_pst_bias hp hg hw q v k acc
    · exact trkStep_pst_plain hp hg hw q v k acc
  | parr r =>
    cases r
    · exact trkStep_parr_first hp hg hw v k acc
    · exact trkStep_parr_bias hp hg hw v k acc
    · exact trkStep_parr_plain hp hg hw v k acc
  | pwend r =>
    cases r
    · exact trkStep_pwend_first hp hg hw v k acc
    · exact trkStep_pwend_bias hp hg hw v k acc
    · exact trkStep_pwend_plain hp hg hw v k acc
  | setmax | bar1 | word _ | down _ | up _ _ | total _ | vote _ | pre _ | tiles _ | q0 | q1
  | uk | wq | finarr | wend _ | barEnd _ | exit _ => exact tN_step rfl


/-! ## Top-level `Data.shape`, `Data.stepAt` and `Data.warpCode_stepAt` -/

/-- **Event-shape theorem for the softmax data machine (`Ev`)**, from `Control.shape`. -/
public theorem shape {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : AtD p L g d t) (hi : Control.Inv (erase d))
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev p L g d e :=
  Control.shape hp hg hat.1 hi hc hf

/-- Every data site obeys its step obligation (`hw`: the softmax warp bound, as for
`Control.stepAt`). -/
public theorem stepAt {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (hw : g % L.block / 32 < 8) (d : D) : (code p L g).StepAt d :=
  (over p L g).stepAtC (Control.stepAt hp hg hw) (dataStepC (dataStep hp d) (trkStep hp hg hw d))

/-- **A strict softmax data step with a carried invariant**: from the control machine's
local-fault landings (`Control.stepAtL`), an unfaulted run of every continuing post-state to a
non-local site instruction whose guard holds at a state satisfying `Q` (`hl`), and the absence of
undefined behaviour at a concrete control state of the successor satisfying `Q` (`hsite`). -/
public theorem stepForQ {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (hw : g % L.block / 32 < 8) {d : D} {e : Event} {d0 : D}
    (hn : (code p L g).next d e = some (some d0)) {Q : TState → Prop}
    (hl : ∀ {t u : TState} (ins : Instr), (code p L g).AtD d t → (code p L g).inv d →
      kernel.code[(code p L g).pc d]? = some ins → Q t →
      Fires ((code p L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e (some u) →
      ∃ t' ins', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧
        t'.fault = none ∧ kernel.code[t'.pc]? = some ins' ∧ ins'.op.isLocal = false ∧
        guardHolds t' ins'.guard = .ok true ∧ Q t')
    (hsite : ∀ t', (Control.code p L g).AtD (erase d0) t' → (Control.code p L g).inv (erase d0) →
      Q t' → ∀ f, out kernel Assumptions.all L g t' ≠ .ev (.ub f)) :
    (code p L g).StepForQ Q (fun _ => True) d e :=
  SiteMachine.Over.stepForQ_of_ctlL (over p L g) (Control.stepAt hp hg hw)
    (Control.stepAtL hp hg hw (erase d)) (dataStepC (dataStep hp d) (trkStep hp hg hw d)) hn hl
    hsite

/-- The warp-bounded data machine obeys every step obligation (its invariant carries `hw`). -/
public theorem warpCode_stepAt {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (d : D) : (warpCode p L g).StepAt d where
  site hi := (stepAt hp hg hi.2 d).site hi.1
  step ins hat hi hc hf := by
    rcases (stepAt hp hg hi.2 d).step ins hat hi.1 hc hf with
      (h | ⟨d', t', hn, hr, hgd⟩) | h
    · exact .inl (.inl h)
    · refine .inl (.inr ⟨d', t', hn, hr, ?_⟩)
      rcases hgd with ⟨ha, hi'⟩ | hub
      · exact .inl ⟨ha, hi', hi.2⟩
      · exact .inr hub
    · exact .inr h

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data


/-! # The softmax data machine follows the control machine (`Data.keep`)

Where the control machine steps, the data machine steps to a state erasing to the control
successor, given the data checks of the event (`Keep`): a score load returns `f32` numbers only
and a Bias word read rebuilds to a value the machine accepts (`biasOk`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.V5

noncomputable section

variable {p : Params} {L : Launch} {g : Nat}

/-- The data checks of an event at a data state. -/
@[expose] def Keep (d : D) (e : Event) : Prop :=
  (∀ a vals sh, e.kind = .tc (.ld a vals sh) → (flAll vals).isSome = true) ∧
  (∀ b c a bs x, d.site = .bld b c → e.kind = .rd a bs → rebuild 3 bs = .ok x →
    biasOk x = true)

theorem erase_afterRound (p : Params) (L : Launch) (g : Nat) (d : D) (r : Rd) :
    erase (afterRound p L g d r) = Control.afterRound p L g (erase d) r := by
  unfold afterRound
  generalize Control.afterRound p L g (erase d) r = c
  cases c with | mk s v k acc => cases v; rfl

/-- **The data machine follows where the control machine does**, under `Keep`. -/
theorem keep {d : D} {e : Event} {c' : Control.D}
    (hc : Control.succ p L g (erase d) e = some (some c')) (hk : Keep d e) :
    ∃ d', succ p L g d e = some (some d') ∧ erase d' = c' := by
  obtain ⟨hld, hb⟩ := hk
  obtain ⟨site, v, k, acc⟩ := d
  unfold succ
  cases ht : dataTag site with
  | none =>
    change Control.succ p L g ⟨site, v.ctl, k, acc⟩ e = _ at hc
    have : erase ⟨site, v, k, acc⟩ = ⟨site, v.ctl, k, acc⟩ := rfl
    simp only
    rw [this, hc]
    exact ⟨_, rfl, erase_liftCtl _ _⟩
  | some tag =>
    rcases tag with ⟨r, cc⟩ | ⟨b, cc⟩ | r
    · have hs : site = .sld r cc := by
        cases site
        all_goals simp [dataTag] at ht
        rw [ht.1, ht.2]
      subst hs
      change Control.succ p L g ⟨.sld r cc, v.ctl, k, acc⟩ e = _ at hc
      cases he : e.kind with
      | tc tk =>
        cases tk with
        | ld a vals sh =>
          obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.mp (hld a vals sh he)
          simp only [Control.succ, he] at hc
          simp only [hxs]
          cases r <;> simp only [Option.some.injEq] at hc ⊢ <;> subst hc <;> exact ⟨_, rfl, rfl⟩
        | _ => simp [Control.succ, he] at hc
      | _ => simp [Control.succ, he] at hc
    · have hs : site = .bld b cc := by
        cases site
        all_goals simp [dataTag] at ht
        rw [ht.1, ht.2]
      subst hs
      change Control.succ p L g ⟨.bld b cc, v.ctl, k, acc⟩ e = _ at hc
      cases he : e.kind with
      | rd a bs =>
        cases hr : rebuild 3 bs with
        | error f => simp [Control.succ, he, hr] at hc
        | ok x =>
          have hx := hb b cc a bs x rfl he hr
          simp only [Control.succ, he, hr] at hc
          simp only [hr, hx, ite_true]
          by_cases hk : k.val < 3
          · simp only [hk, ite_true, Option.some.injEq] at hc ⊢
            subst hc; exact ⟨_, rfl, rfl⟩
          · simp only [hk, ite_false, Option.some.injEq] at hc ⊢
            subst hc; exact ⟨_, rfl, rfl⟩
      | _ => simp [Control.succ, he] at hc
    · have hs : site = .pwend r := by
        cases site
        all_goals simp [dataTag] at ht
        rw [ht]
      subst hs
      change Control.succ p L g ⟨.pwend r, v.ctl, k, acc⟩ e = _ at hc
      cases he : e.kind with
      | wait l par ok acq sc =>
        simp only [Control.succ, he, Option.some.injEq] at hc
        subst hc
        cases ok
        · exact ⟨_, rfl, rfl⟩
        · exact ⟨_, rfl, erase_afterRound p L g _ r⟩
      | _ => simp [Control.succ, he] at hc

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data

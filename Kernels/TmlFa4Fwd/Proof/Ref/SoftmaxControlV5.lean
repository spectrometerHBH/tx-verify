-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Softmax
public import Kernels.TmlFa4Fwd.Proof.Ref.Correction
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
import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxControlV5Base
import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxControlV50
import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxControlV51
import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxControlV52
import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxControlV53

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Control
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Arith PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open Cert
noncomputable section
set_option maxRecDepth 8192
set_option maxRecDepth 8192
/-- The events of the refinement have their prescribed shapes. -/
theorem shape {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : AtD p L g d t) (hi : Inv d) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev p L g d e :=
  shapeProof hp hg hat hi hc hf

/-! ## 7. Top-level `Control.stepAt` and `Control.warpCode_stepAt` -/

private theorem stepAt_gen {p : Params} {L : Launch} {g : Nat} {s : Site} {v : V} {k : Fin 4}
    {acc : List Value} (hf : s.first = true) (hb : ∀ b c, s ≠ .bld b c)
    (hm : ∀ k acc, ¬ midOk s k acc) (h : StepAtL (code p L g) (D.mk' s v)) :
    StepAtL (code p L g) ⟨s, v, k, acc⟩ :=
  stepAt_canon (d := ⟨s, v, k, acc⟩) (canon_of_first hf hb hm) h

private theorem stepAt_sldw_gen {p : Params} {L : Launch} {g : Nat} (c : Fin 4) (v : V)
    (k : Fin 4) (acc : List Value) : StepAtL (code p L g) ⟨.sldw c, v, k, acc⟩ := by
  by_cases hi : Inv (⟨.sldw c, v, k, acc⟩ : D)
  · have h : k = 1 ∧ acc = [] := by
      simp only [Inv, Site.first, midOk] at hi
      rcases hi with ⟨-, -, h⟩ | h
      · exact absurd h (by decide)
      · exact h
    obtain ⟨rfl, rfl⟩ := h
    exact stepAt_sldw c v
  · exact ⟨fun h' => absurd h' hi, fun _ _ h' => absurd h' hi⟩

local macro "sm_gen" : tactic =>
  `(tactic| refine stepAt_gen rfl (fun _ _ h => by cases h) (fun _ _ h => by
    simp only [midOk] at h) ?_)

/-- Every control site obeys its step obligation with local-fault landings (`hw`: the softmax
warp bound, needed only at the closing `barEnd`, whose code falls through to another role on warps
8 to 11). -/
theorem stepAtL {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (hw : g % L.block / 32 < 8) (d : D) : StepAtL (code p L g) d := by
  rcases d with ⟨site, v, k, acc⟩
  cases site with
  | bld b c => exact stepAt_bld b c v k acc
  | pst r q => exact stepAt_pst r q v k acc
  | sldw c => exact stepAt_sldw_gen c v k acc
  | setmax => sm_gen; exact stepAt_setmax
  | bar1 => sm_gen; exact stepAt_bar1 v
  | word sc =>
    sm_gen
    cases sc
    · exact stepAt_word_first v
    · exact stepAt_word_loop v
    · exact stepAt_word_second v
    · exact stepAt_word_loop2 v
  | down sc =>
    sm_gen
    cases sc
    · exact stepAt_down_first hp v
    · exact stepAt_down_loop v
    · exact stepAt_down_second hp v
    · exact stepAt_down_loop2 v
  | up sc j =>
    sm_gen
    cases sc
    · exact stepAt_up_first j v
    · exact stepAt_up_loop j v
    · exact stepAt_up_second j v
    · exact stepAt_up_loop2 j v
  | total sc =>
    sm_gen
    cases sc
    · exact stepAt_total_first hp hg v
    · exact stepAt_total_loop hp hg v
    · exact stepAt_total_second hp hg v
    · exact stepAt_total_loop2 hp hg v
  | vote l => sm_gen; exact stepAt_vote hp l v
  | pre l => sm_gen; exact stepAt_pre hp l v
  | tiles l =>
    sm_gen
    cases l
    · exact stepAt_tiles_false v
    · exact stepAt_tiles_true v
  | q0 => sm_gen; exact stepAt_q0 v
  | q1 => sm_gen; exact stepAt_q1 v
  | uk => sm_gen; exact stepAt_uk v
  | wq => sm_gen; exact stepAt_wq v
  | ws r => sm_gen; exact stepAt_ws r v
  | sld r c =>
    sm_gen
    cases r
    · exact stepAt_sld_first c v
    · exact stepAt_sld_bias c v
    · exact stepAt_sld_plain c v
  | wb b => sm_gen; exact stepAt_wb b v
  | fence b => sm_gen; exact stepAt_fence b v
  | bsync b => sm_gen; exact stepAt_bsync hp b v
  | barr b => sm_gen; exact stepAt_barr hp b v
  | stat pl => sm_gen; exact stepAt_stat pl v
  | narr r => sm_gen; exact stepAt_narr r v
  | pwst r j => sm_gen; exact stepAt_pwst r j v
  | parr r => sm_gen; exact stepAt_parr r v
  | pws r => sm_gen; exact stepAt_pws r v
  | pel r => sm_gen; exact stepAt_pel r v
  | parr2 r => sm_gen; exact stepAt_parr2 r v
  | pwend r => sm_gen; exact stepAt_pwend hp r v
  | fin j => sm_gen; exact stepAt_fin j v
  | finarr => sm_gen; exact stepAt_finarr v
  | wend l => sm_gen; exact stepAt_wend l v
  | barEnd l => sm_gen; exact stepAt_barEnd hw l v
  | exit l => sm_gen; exact stepAt_exit

/-- Every control site obeys its step obligation (`hw`: the softmax warp bound, needed only at
the closing `barEnd`). -/
theorem stepAt {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (hw : g % L.block / 32 < 8) (d : D) : (code p L g).StepAt d :=
  (stepAtL hp hg hw d).stepAt

/-- The warp-bounded control machine obeys every step obligation (its invariant carries `hw`). -/
theorem warpCode_stepAt {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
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
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Control

namespace PTX.V5.SiteMachine
open PTX PTX.V5.Core PTX.V5.Step

variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

/-- **A strict value step from a `StepAtL` control step**: the control machine lands on its
successor (its local-fault landings are excluded by the unfaulted run to a site, `hl`), and the
value machine's data step holds there unless the thread dies, which the site obligation at the
control landing (`hsite`: no undefined behaviour at a concrete state of the successor satisfying
`Q`) excludes. -/
theorem Over.stepForQ_of_ctlL {C' C : SiteMachine .deferred K A L g} {er : C'.D → C.D}
    {DataAt : C'.D → TState → Prop} (hO : Over C' C er DataAt) (hS : ∀ c, C.StepAt c)
    {d : C'.D} (hL : StepAtL C (er d)) (hD : Over.DataStepC C' C er DataAt d) {e : Event}
    {d0 : C'.D} (hn : C'.next d e = some (some d0)) {Q : TState → Prop}
    (hl : ∀ {t u : TState} (ins : Instr), C'.AtD d t → C'.inv d → K.code[C'.pc d]? = some ins →
      Q t → Fires (C'.pc d) (eventTmpl A L g t ins.op) e (some u) →
      ∃ t' ins', Relation.ReflTransGen (Tau K A L g) u t' ∧ t'.fault = none ∧
        K.code[t'.pc]? = some ins' ∧ ins'.op.isLocal = false ∧
        guardHolds t' ins'.guard = .ok true ∧ Q t')
    (hsite : ∀ t', C.AtD (er d0) t' → C.inv (er d0) → Q t' → ∀ f,
      out K A L g t' ≠ .ev (.ub f)) :
    C'.StepForQ Q (fun _ => True) d e := by
  intro t u ins ha hi hc hq _ hf
  obtain ⟨t2, ins', hr2, hf2, hc2, hl2, hg2, hq2⟩ := hl ins ha hi hc hq hf
  have htc : C.AtD (er d) t := ((hO.atD d t).mp ha).1
  have hic := (hO.inv d).mp hi
  have hcc : K.code[C.pc (er d)]? = some ins := by rw [← hO.pc]; exact hc
  have hfc : Fires (C.pc (er d)) (eventTmpl A L g t ins.op) e (some u) := by
    rw [← hO.pc]; exact hf
  have hs2 : Stops K A L g t2 := ⟨_, out_event hf2 hc2 hg2 hl2⟩
  have hx := hO.next hn
  rcases hL.step ins htc hic hcc hfc with (h1 | ⟨c', t', hc', hr, hg⟩) | ⟨h4, -⟩
  · rw [hx] at h1; cases h1
  · rw [hx] at hc'
    cases hc'
    rcases hg with ⟨ha', hi'⟩ | hfa
    · have hs1 := stops_of_atD hS ha' hi'
      obtain rfl := stop_unique hr hr2 hs1 hs2
      rcases hD ins ha hi hc hf hn with hF | hdead
      · exact .inl ⟨d0, t', hn, hr, (hO.atD d0 t').mpr ⟨ha', hF t' hr hs1 ha'⟩,
          (hO.inv d0).mpr hi', hq2⟩
      · obtain ⟨f, ho⟩ := hdead.all hr hs1
        exact absurd ho (hsite t' ha' hi' hq2 f)
    · exact absurd ⟨t', hr, hfa⟩ (not_faultEnd hr2 hf2 hc2 hl2 hg2)
  · rw [hx] at h4; cases h4

end PTX.V5.SiteMachine

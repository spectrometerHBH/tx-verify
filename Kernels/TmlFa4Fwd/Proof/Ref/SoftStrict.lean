-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.SoftRounds
public import Kernels.TmlFa4Fwd.Proof.Ref.ValuesSoft
public import Kernels.TmlFa4Fwd.Proof.Ref.LocalUb
public import Kernels.TmlFa4Fwd.Assumptions.Transparency
public import Lemmas.V5.Cert.ShardLookup
public import Lemmas.V5.Cert.TypedRun
public import Lemmas.V5.Step.OutRun
public import Lemmas.V5.Step.Combinators
public import Lemmas.V5.Step.TypedBlock
public import Lemmas.V5.Core.Tmpl
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.Exec.Assumption.Facts
public import Kernels.TmlFa4Fwd.Proof.Ref.StrictEvent
import Kernels.TmlFa4Fwd.Proof.Cert.Shard0
public import Kernels.TmlFa4Fwd.Data.Shard0Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard3
public import Kernels.TmlFa4Fwd.Data.Shard3Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard4
public import Kernels.TmlFa4Fwd.Data.Shard4Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard5
public import Kernels.TmlFa4Fwd.Data.Shard5Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
public import Kernels.TmlFa4Fwd.Data.Shard6Code
import Tactics.KernelRfl
import Tactics.PccClose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxDataV5
public import Kernels.TmlFa4Fwd.Proof.Ref.SoftStrictBase
public import Kernels.TmlFa4Fwd.Proof.Ref.SoftStrict0
public import Kernels.TmlFa4Fwd.Proof.Ref.SoftStrict1
public import Kernels.TmlFa4Fwd.Proof.Ref.SoftStrict2
public import Kernels.TmlFa4Fwd.Proof.Ref.SoftStrict3
public import Kernels.TmlFa4Fwd.Proof.Ref.SoftStrict4
public import Kernels.TmlFa4Fwd.Proof.Ref.SoftStrict5
public import Kernels.TmlFa4Fwd.Proof.Ref.SoftStrict6
public import Kernels.TmlFa4Fwd.Proof.Ref.SoftStrict7

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.V5 PTX.V5.Core PTX.V5.Step PTX.Kernels.TmlFa4Fwd.Proof
noncomputable section
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **`CodeStrictQ` for the softmax lanes** from the landing obligations at the followed value
states that step and the control-level site obligation. -/
theorem codeStrictQ_soft (hp : Pre p L m) {Q : Nat → TState → Prop}
    (hl : ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = .softmax →
      ∀ j (d : (Softmax.Data.code p L g).D) e d', X.get (g, j) = some e →
      V5.Frame.stateAt (Thread.code p L) X g j = some (some (.inr ⟨.softmax, d⟩)) →
      (Softmax.Data.code p L g).next d e = some (some d') → SoftLandQ p L g (Q g) d e)
    (hs : ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = .softmax → SoftSiteC p L g (Q g)) :
    LocalUb.NoUb.CodeStrictQ p L X .softmax Q := by
  intro g hg hw j d e d' he hσ hn t u ins ha hi hc hq hW hf
  have h := Softmax.Data.stepForQ hp hg hi.2 hn (Q := Q g)
    (fun ins ha' hi' hc' hq' hf' => hl g hg hw j d e d' he hσ hn ins ha' hi' hc' hq' hf')
    (fun t' ha' hi' hq' => hs g hg hw _ t' ha' hi' hq') ins ha hi.1 hc hq hW hf
  rcases h with ⟨d1, t1, h1, h2, h3, h4, h5⟩ | h
  · exact .inl ⟨d1, t1, h1, h2, h3, ⟨h4, hi.2⟩, h5⟩
  · exact .inr h

/-- **The role-level site obligation** from the control-level one. -/
theorem siteQ_soft (hp : Pre p L m) {Q : Nat → TState → Prop}
    (hs : ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = .softmax → SoftSiteC p L g (Q g)) :
    ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = .softmax →
    ∀ k (d : (Thread.role p L g .softmax).D) e t o ins,
    X.get (g, k) = some e →
    V5.Frame.stateAt (Thread.code p L) X g k = some (some (.inr ⟨.softmax, d⟩)) →
    (Thread.role p L g .softmax).AtD d t → (Thread.role p L g .softmax).inv d → Q g t →
    kernel.code[(Thread.role p L g .softmax).pc d]? = some ins →
    Fires ((Thread.role p L g .softmax).pc d) (eventTmpl Assumptions.all L g t ins.op) e o →
    ∀ f, e.kind ≠ .ub f := by
  intro g hg hw k d e t o ins _ _ ha hi hq hc hf f hk
  obtain ⟨ins', hc', hl, hgd⟩ := (Softmax.Data.stepAt hp hg hi.2 d).site hi.1
  rw [hc] at hc'
  cases hc'
  have hm := fires_ub hf hk
  have ho := out_event (K := kernel) (A := Assumptions.all) (L := L) (g := g) ha.1.2.1
    (by rw [ha.1.1]; exact hc) (by simp only at hgd; rw [hgd]; rfl) hl
  rw [hm] at ho
  exact hs g hg hw _ t ha.1 hi.1 hq f ho

end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict

-- ===== V3231 =====
/-! # The tile-count division site `tiles false` (pc 3231): the value path through both
divisions, then the typed crossing from 3274 -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open PTX.Kernels.TmlFa4Fwd.Proof

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- **The generated crossings** after every softmax site with one. -/
theorem landAll (hp : Pre p L m) : ∀ s ∈ landSites, LandAfter p L g s := by
  simp only [landSites]
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3102 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3103 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3110 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3111 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3130 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3134 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3138 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3142 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3146 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 hT =>
    landN3150 hp h1 h2 h3 h4 h5 h6 hT, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3169 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3171 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3192 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3195 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3198 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3201 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3204 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 hT =>
    landN3207 hp h1 h2 h3 h4 h5 h6 hT, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3220 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3227 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3369 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3370 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3373 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3420 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3425 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3428 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3446 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3463 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3481 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3498 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3501 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3506 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3511 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3516 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3521 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3526 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3531 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3536 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3541 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3546 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3551 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3556 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3561 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3566 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3571 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3576 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3581 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3583 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN3590 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN4397 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN4826 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN4835 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN4844 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN4845 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN4847 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN4856 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN4857 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN4858 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN4859 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN4867 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN4874 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN5109 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN5112 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN5129 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN5146 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN5163 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN5181 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN5189 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN5194 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN5199 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN5204 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN5209 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN5214 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN5219 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN5224 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN5229 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN5234 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN5239 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN5244 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN5249 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN5254 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN5259 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN5264 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN5269 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN5271 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN5278 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN5682 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN5683 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN6508 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN6517 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN6526 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN6527 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN6532 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN6541 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN6542 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN6543 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN6544 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN6552 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN6558 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN6676 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN6679 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN6696 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN6713 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN6730 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN6890 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN6891 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN7416 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN7425 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN7434 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN7435 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN7437 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN7446 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN7447 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN7448 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN7449 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN7457 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN7463 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN7614 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN7615 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN7616 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN7621 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN7622 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN7642 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN7645 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN7648 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN7651 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN7654 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 hT =>
    landN7657 hp h1 h2 h3 h4 h5 h6 hT, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN7677 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN7679 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN7700 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN7703 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN7706 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN7709 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN7712 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 hT =>
    landN7715 hp h1 h2 h3 h4 h5 h6 hT, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN7726 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN7731 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN7732 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN7738 hp h1 h2 h3 h4 h5 h6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun {_} h1 h2 h3 h4 h5 h6 _ =>
    landN7741 hp h1 h2 h3 h4 h5 h6, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil

theorem ofWarp_lt {w : Nat} (h : Role.ofWarp w = .softmax) : w < 8 := by
  unfold Role.ofWarp at h; split_ifs at h; omega

/-- The continuing softmax step lands using the generated crossings and tile-count landing. -/
theorem softLand (hp : Pre p L m) (hg : g < L.threads) (hw : g % L.block / 32 < 8)
    (hN : ∀ s ∈ landSites, LandAfter p L g s) {d d' : Softmax.D} {e : Event}
    (hn : (Softmax.Data.code p L g).next d e = some (some d')) :
    SoftLandQ p L g (QS p g) d e :=
  softLand_of_tiles hp hg hw (Tiles.land3231 hp) hN hn

/-- **HLAND**: the event-bridging premise `hl` of `codeStrictQ_soft` with `Q g := QS p g`. -/
theorem hland {X : Execution} (hp : Pre p L m) :
    ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = .softmax →
      ∀ j (d : (Softmax.Data.code p L g).D) e d', X.get (g, j) = some e →
      V5.Frame.stateAt (Thread.code p L) X g j = some (some (.inr ⟨.softmax, d⟩)) →
      (Softmax.Data.code p L g).next d e = some (some d') → SoftLandQ p L g (QS p g) d e :=
  fun _ hg hw _ _ _ _ _ _ hn => softLand hp hg (ofWarp_lt hw) (landAll hp) hn

/-- `codeStrictQ_soft` with HLAND discharged: only the site obligation (HSITE) remains. -/
theorem codeStrictQ_soft' {X : Execution} (hp : Pre p L m)
    (hs : ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = .softmax → SoftSiteC p L g (QS p g)) :
    LocalUb.NoUb.CodeStrictQ p L X .softmax (fun g => QS p g) :=
  codeStrictQ_soft hp (hland hp) hs

end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict

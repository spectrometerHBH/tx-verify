-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Progress.Shfl
public import Lemmas.Hw.Step.RegIssueAny

@[expose] public section

/-! # Progress at a register request (V5)

Zero-`Lemmas/Flow` descent steppers over `PTX.V5.SiteMachine mode` for `setmaxnreg`.

* `setMaxReg_steps`: a released thread that has started and reaches a register request by local
  steps issues it (`Step.reg_issue_extension_any`): the request is appended alone, its warp
  rendezvous (DEP-SETMAXNREG-RENDEZVOUS) is the readiness of the request as the thread's last
  event.
* `setMaxReg_site_steps`: the same from a followed state whose site template is a register
  request or undefined behaviour.
* `released_of_sameRequest`: a lane whose last event is the same request as a released lane's
  last event is released.
* `setMaxReg_blocked_steps`: a thread whose last event is a request that is not ready has a lane
  of its warp without the matching request; an obligation of smaller rank for that lane makes the
  thread step. -/

namespace PTX.V5.Descent

open PTX PTX.V5 PTX.V5.Core

noncomputable section

variable {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0} {X : Execution}
  {ι : Sort _} {Obl : Execution → ι → Prop} {rank : Execution → ι → Nat} {o : ι}
  {mode : SafetyMode} {C : (g : Nat) → SiteMachine mode K A L g}

/-- A register request template. -/
def SetMaxRegTmpl : Tmpl → Prop
  | .setMaxReg .. => True
  | _ => False

/-- **A released thread that has started issues the register request its run reaches.** -/
theorem setMaxReg_steps (hA : Assumption.WfFree L mem0 A) (hX : Consistent L K A mem0 X)
    {g : Nat} (hg : g < L.threads) (hne : X.tr g ≠ []) (hrel : Step.Released L X g)
    {t t1 : TState} (hrun : Run K A L g {} (X.tr g) (some t))
    (hl : Relation.ReflTransGen (Tau K A L g) t t1) {inc : Bool} {n : Nat} {u : TState}
    (hout : out K A L g t1 = .ev (.setMaxReg inc n u)) : Steps L K A mem0 Obl rank X o :=
  .inl (Step.reg_issue_extension_any (inst := 0) hX hg hne hrel.ready hrun hl
    ⟨_, hout, 0, rfl, rfl⟩ (fun a ha => hA a ha _))

/-- **Progress at a register request site.** A released pending thread that has started, at a
followed state whose site template is a register request or undefined behaviour, steps. -/
theorem setMaxReg_site_steps (hA : Assumption.WfFree L mem0 A) (hmax : Maximal L K A mem0 X)
    (hub : ¬ HasUb X) (hC : ∀ g < L.threads, (C g).Sound) {g : Nat} (hp : Frame.Pending L X g)
    (hrel : Step.Released L X g) (hne : X.tr g ≠ []) {d : (C g).D}
    (hσ : Frame.stateAt C X g (X.tr g).length = some (some d))
    (hfire : ∀ t ins, (C g).AtD d t → (C g).inv d → K.code[(C g).pc d]? = some ins →
      (∃ f, eventTmpl A L g t ins.op = .ub f) ∨ SetMaxRegTmpl (eventTmpl A L g t ins.op)) :
    Steps L K A mem0 Obl rank X o := by
  refine site_steps hA hmax hub hC hp hrel (.inl hne) hσ (fun _ => SetMaxRegTmpl) hfire ?_
  intro t t1 m hrun hl hout hm
  cases m with
  | setMaxReg inc n u => exact setMaxReg_steps hA hmax.1 hp.1 hne hrel hrun hl hout
  | _ => exact hm.elim

/-- **A lane at the same request as a released lane is released**: the two last events are
requests of one warp with one ordinal and operands, so they need the same lanes. -/
theorem released_of_sameRequest {g h : Nat} (hrel : Step.Released L X g) (hw : SameWarp L g h)
    {pc n ig ih : Nat} {inc : Bool}
    (hqg : X.get (g, (X.tr g).length - 1) = some ⟨pc, .setMaxReg inc n ig⟩)
    (hqh : X.get (h, (X.tr h).length - 1) = some ⟨pc, .setMaxReg inc n ih⟩)
    (hord : SetMaxNReg.ordinal X (g, (X.tr g).length - 1) =
      SetMaxNReg.ordinal X (h, (X.tr h).length - 1)) : Step.Released L X h := by
  have hsame : SetMaxNReg.SameRequest L X (g, (X.tr g).length - 1) (h, (X.tr h).length - 1) :=
    ⟨hw, hord, pc, inc, n, ig, ih, hqg, hqh⟩
  have hgh := SetMaxNReg.ready_of_sameRequest hqg hsame (hrel.ready pc _ hqg rfl)
  refine ⟨fun pc' k hq _ => ?_⟩
  rw [hqh] at hq
  cases hq
  exact hgh

/-- **Progress at a request that is not ready.** A thread whose last event is a register request
that is not ready has a lane `l` of its warp with no matching request (DEP-SETMAXNREG-RENDEZVOUS);
when such a lane gives an obligation of smaller rank (`hlow`), the thread steps. -/
theorem setMaxReg_blocked_steps (hmax : Maximal L K A mem0 X) {g pc n inst : Nat} {inc : Bool}
    (hq : X.get (g, (X.tr g).length - 1) = some ⟨pc, .setMaxReg inc n inst⟩)
    (hnr : ¬ Ready L X (g, (X.tr g).length - 1))
    (hlow : ∀ l, l < 32 → (∀ j, ¬ SetMaxNReg.SameRequest L X (g, (X.tr g).length - 1)
      (warpLane L g l, j)) → ∃ o', Obl X o' ∧ rank X o' < rank X o) :
    Steps L K A mem0 Obl rank X o := by
  have hex : ∃ l, l < 32 ∧ ∀ j, ¬ SetMaxNReg.SameRequest L X (g, (X.tr g).length - 1)
      (warpLane L g l, j) := by
    by_contra hall
    push Not at hall
    apply hnr
    rw [SetMaxNReg.ready_iff hq]
    intro l hl
    obtain ⟨j, hj⟩ := hall l hl
    obtain ⟨-, -, _, _, _, _, _, -, hf⟩ := id hj
    exact ⟨j, ⟨_, hf⟩, hj⟩
  obtain ⟨l, hl, hno⟩ := hex
  obtain ⟨o', hobl, hlt⟩ := hlow l hl hno
  exact .inr ⟨X, o', hmax, hobl, hlt⟩

end

end PTX.V5.Descent

-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Progress.Shfl
public import Lemmas.Hw.Step.BulkWaitReady

@[expose] public section

/-! # Progress at a bulk-group wait (V5)

Zero-`Lemmas/Flow` descent steppers over `PTX.V5.SiteMachine mode` for
`cp.async.bulk.wait_group`.

* `bulkWait_steps`: a released thread that has started and reaches a bulk-group wait by local
  steps performs it (`Step.BulkWait.bulk_wait_counted_extension`). The wait blocks until the
  operations it covers have their stages: that is the readiness of the wait as the thread's last
  event, which the release of the thread's next event demands.
* `bulkWait_site_steps`: the same from a followed state whose site template is a bulk-group wait
  or undefined behaviour.
* `bulkWait_blocked_steps`: a thread whose last event is a bulk-group wait that is not ready has a
  tensor store that has not finished or a bulk-group copy that has not read and written
  (`Step.BulkWait.ready_of_drained`); obligations of smaller rank for those make it step. -/

namespace PTX.V5.Descent

open PTX PTX.V5 PTX.V5.Core AsyncCopy Classical

noncomputable section

variable {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0} {X : Execution}
  {ι : Sort _} {Obl : Execution → ι → Prop} {rank : Execution → ι → Nat} {o : ι}
  {mode : SafetyMode} {C : (g : Nat) → SiteMachine mode K A L g}

/-- A bulk-group wait template. -/
def BulkWaitTmpl : Tmpl → Prop
  | .bulkWait .. => True
  | _ => False

/-- **A released thread that has started performs the bulk-group wait its run reaches.** -/
theorem bulkWait_steps (hA : Assumption.WfFree L mem0 A) (hX : Consistent L K A mem0 X)
    {g : Nat} (hg : g < L.threads) (hne : X.tr g ≠ []) (hrel : Step.Released L X g)
    {t t1 : TState} (hrun : Run K A L g {} (X.tr g) (some t))
    (hl : Relation.ReflTransGen (Tau K A L g) t t1) {wm : BulkGroup.WaitMode} {n : Nat}
    {u : TState} (hout : out K A L g t1 = .ev (.bulkWait wm n u)) :
    Steps L K A mem0 Obl rank X o :=
  .inl (Step.BulkWait.bulk_wait_counted_extension hX hg hne hrel (fun a ha => hA a ha _) hrun hl
    ⟨_, hout, rfl, rfl⟩)

/-- **Progress at a bulk-group wait site.** A released pending thread that has started, at a
followed state whose site template is a bulk-group wait or undefined behaviour, steps. -/
theorem bulkWait_site_steps (hA : Assumption.WfFree L mem0 A) (hmax : Maximal L K A mem0 X)
    (hub : ¬ HasUb X) (hC : ∀ g < L.threads, (C g).Sound) {g : Nat} (hp : Frame.Pending L X g)
    (hrel : Step.Released L X g) (hne : X.tr g ≠ []) {d : (C g).D}
    (hσ : Frame.stateAt C X g (X.tr g).length = some (some d))
    (hfire : ∀ t ins, (C g).AtD d t → (C g).inv d → K.code[(C g).pc d]? = some ins →
      (∃ f, eventTmpl A L g t ins.op = .ub f) ∨ BulkWaitTmpl (eventTmpl A L g t ins.op)) :
    Steps L K A mem0 Obl rank X o := by
  refine site_steps hA hmax hub hC hp hrel (.inl hne) hσ (fun _ => BulkWaitTmpl) hfire ?_
  intro t t1 m hrun hl hout hm
  cases m with
  | bulkWait wm n u => exact bulkWait_steps hA hmax.1 hp.1 hne hrel hrun hl hout
  | _ => exact hm.elim

/-- **Progress at a bulk-group wait that is not ready.** A thread whose last event is a bulk-group
wait that is not ready has a tensor store whose effects have not all finished or a bulk-group copy
that has not read and written; obligations of smaller rank for those (`hstore`, `hcopy`) make the
thread step. -/
theorem bulkWait_blocked_steps (hmax : Maximal L K A mem0 X) {w : EvId} {pc : Nat}
    {wm : BulkGroup.WaitMode} {n : Nat} (hw : X.get w = some ⟨pc, .bulkWait wm n⟩)
    (hnr : ¬ Ready L X w)
    (hstore : ∀ i address spec, X.TensorStoreIssue i address spec →
      (¬ ∃ s, X.tensorStores i = some s ∧ s.effects.fullDone = true) →
      ∃ o', Obl X o' ∧ rank X o' < rank X o)
    (hcopy : ∀ i s, X.Copy i s → s.completion = .bulkGroup →
      ¬ (X.AsyncPresent i (.read .copy) ∧ X.AsyncPresent i (.write .copy)) →
      ∃ o', Obl X o' ∧ rank X o' < rank X o) :
    Steps L K A mem0 Obl rank X o := by
  by_cases hs : ∃ i address spec, X.TensorStoreIssue i address spec ∧
      ¬ ∃ s, X.tensorStores i = some s ∧ s.effects.fullDone = true
  · obtain ⟨i, address, spec, hi, hn⟩ := hs
    obtain ⟨o', hobl, hlt⟩ := hstore i address spec hi hn
    exact .inr ⟨X, o', hmax, hobl, hlt⟩
  by_cases hc : ∃ i s, X.Copy i s ∧ s.completion = .bulkGroup ∧
      ¬ (X.AsyncPresent i (.read .copy) ∧ X.AsyncPresent i (.write .copy))
  · obtain ⟨i, s, hi, hb, hn⟩ := hc
    obtain ⟨o', hobl, hlt⟩ := hcopy i s hi hb hn
    exact .inr ⟨X, o', hmax, hobl, hlt⟩
  push Not at hs hc
  exact (hnr (Step.BulkWait.ready_of_drained hmax.1 hw hs hc)).elim

end

end PTX.V5.Descent

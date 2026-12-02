-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Progress.Shfl
public import Lemmas.Exec.Order.GuardSnoc

@[expose] public section

/-! # Progress at a TMA issue (V5)

Zero-`Lemmas/Flow` descent steppers over `PTX.V5.SiteMachine mode` for the issue of a tensor copy
(`cp.async.bulk.tensor` load), a tensor store (`cp.async.bulk.tensor` store) or a linear bulk copy
(`cp.async.bulk`). The copy's effects are independent observations, none at issue, so the issue is
appended alone in a safe prefix (`Step.issue_counted_extension`); its effects are separate steps.

* `tma_steps`: a released thread that has started and reaches such an issue template by local
  steps performs it.
* `tma_site_steps`: the same from a followed state whose site template is such an issue or
  undefined behaviour. -/

namespace PTX.V5.Descent

open PTX PTX.V5 PTX.V5.Core

noncomputable section

variable {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0} {X : Execution}
  {ι : Sort _} {Obl : Execution → ι → Prop} {rank : Execution → ι → Nat} {o : ι}
  {mode : SafetyMode} {C : (g : Nat) → SiteMachine mode K A L g}

/-- The issue template of a tensor copy, a tensor store or a linear bulk copy. -/
def TmaTmpl : Tmpl → Prop
  | .tensorIssue .. | .tensorStore .. | .copy .. => True
  | _ => False

/-- **A released thread that has started issues the tensor copy, tensor store or linear bulk copy
its run reaches**, in a safe prefix whose writes, read-modify-writes and fences carry no release
semantics. -/
theorem tma_steps (hA : Assumption.WfFree L mem0 A) (hX : Consistent L K A mem0 X)
    (hsafe : ¬ Unsafe L K A mem0 X) (hst : StrongOrdered L X) (hsg : SyncGuarded L K X)
    (hnr : ∀ e pc a bs, X.get e = some ⟨pc, .wr a bs⟩ → a.release = false)
    (hnrmw : ∀ e pc a o n, X.get e = some ⟨pc, .rmw a o n⟩ → a.release = false)
    (hnf : ∀ e sem s, ¬ X.ThreadFence e sem s)
    {g : Nat} (hg : g < L.threads) (hne : X.tr g ≠ []) (hrel : Step.Released L X g)
    {t t1 : TState} (hrun : Run K A L g {} (X.tr g) (some t))
    (hl : Relation.ReflTransGen (Tau K A L g) t t1) {m : Tmpl}
    (hout : out K A L g t1 = .ev m) (hm : TmaTmpl m) : Steps L K A mem0 Obl rank X o := by
  have hmx : ¬ Mixed L X := fun h => hsafe (.inr (.inr (.inr (.inl h))))
  have hrc : ¬ Race L X := fun h => hsafe (.inr (.inr (.inl h)))
  cases m with
  | tensorIssue a s u =>
    exact .inl (Step.issue_counted_extension hX hmx hrc hst hg hne hrel hrun hl
      ⟨_, hout, rfl, rfl⟩ (.inl ⟨a, s, rfl⟩) (fun x hx => hA x hx _)
      (hsg.snoc hnr hnrmw hnf nofun nofun nofun nofun))
  | tensorStore a s u =>
    exact .inl (Step.issue_counted_extension hX hmx hrc hst hg hne hrel hrun hl
      ⟨_, hout, rfl, rfl⟩ (.inr (.inl ⟨a, s, rfl⟩)) (fun x hx => hA x hx _)
      (hsg.snoc hnr hnrmw hnf nofun nofun nofun nofun))
  | copy s u =>
    exact .inl (Step.issue_counted_extension hX hmx hrc hst hg hne hrel hrun hl
      ⟨_, hout, rfl, rfl⟩ (.inr (.inr ⟨s, rfl⟩)) (fun x hx => hA x hx _)
      (hsg.snoc hnr hnrmw hnf nofun nofun nofun nofun))
  | _ => exact hm.elim

/-- **Progress at a TMA issue site.** A released pending thread that has started, at a followed
state whose site template is the issue of a tensor copy, a tensor store or a linear bulk copy, or
undefined behaviour, steps, in a safe prefix whose writes, read-modify-writes and fences carry no
release semantics. -/
theorem tma_site_steps (hA : Assumption.WfFree L mem0 A) (hmax : Maximal L K A mem0 X)
    (hsafe : ¬ Unsafe L K A mem0 X) (hst : StrongOrdered L X) (hsg : SyncGuarded L K X)
    (hnr : ∀ e pc a bs, X.get e = some ⟨pc, .wr a bs⟩ → a.release = false)
    (hnrmw : ∀ e pc a o n, X.get e = some ⟨pc, .rmw a o n⟩ → a.release = false)
    (hnf : ∀ e sem s, ¬ X.ThreadFence e sem s) (hC : ∀ g < L.threads, (C g).Sound) {g : Nat}
    (hp : Frame.Pending L X g) (hrel : Step.Released L X g) (hne : X.tr g ≠ []) {d : (C g).D}
    (hσ : Frame.stateAt C X g (X.tr g).length = some (some d))
    (hfire : ∀ t ins, (C g).AtD d t → (C g).inv d → K.code[(C g).pc d]? = some ins →
      (∃ f, eventTmpl A L g t ins.op = .ub f) ∨ TmaTmpl (eventTmpl A L g t ins.op)) :
    Steps L K A mem0 Obl rank X o :=
  site_steps hA hmax (fun h => hsafe (.inl h)) hC hp hrel (.inl hne) hσ (fun _ => TmaTmpl) hfire
    fun _ _ _ hrun hl hout hm =>
      tma_steps hA hmax.1 hsafe hst hsg hnr hnrmw hnf hp.1 hne hrel hrun hl hout hm

end

end PTX.V5.Descent

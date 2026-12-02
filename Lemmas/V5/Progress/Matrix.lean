-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Progress.Shfl
public import Lemmas.Hw.Step.WarpMatrix

@[expose] public section

/-! # Progress at a warp-level matrix instruction (V5)

Zero-`Lemmas/Flow` descent stepper over `PTX.V5.SiteMachine mode` for the warp-level matrix
instructions (`mma.sync`, `ldmatrix`, `stmatrix`, `movmatrix`): the instance of the generic
warp-collective step `Descent.warp_site_steps` for matrix templates of one operation at one
position (`MatrixAt`). The warp performs one instance (`Step.matrix_counted_extension`); a
lane's contribution may differ by lane, and the received bytes are chosen by the step.

Only the `.matrix` events are appended here. The row read of an `ldmatrix` supplier lane before
its matrix event and the row write of an `stmatrix` supplier lane after it are ordinary events of
one lane. -/

namespace PTX.V5.Descent

open PTX PTX.V5 PTX.V5.Core Classical

noncomputable section

variable {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0} {X : Execution}
  {ι : Sort _} {Obl : Execution → ι → Prop} {rank : Execution → ι → Nat} {o : ι}
  {mode : SafetyMode} {C : (g : Nat) → SiteMachine mode K A L g}

/-- A matrix template of operation `op` at `pc`. -/
def MatrixAt (pc : Nat) (op : MatrixOp) (t : TState) : Tmpl → Prop
  | .matrix op' _ _ => t.pc = pc ∧ op' = op
  | _ => False

/-- **Progress at a warp-level matrix instruction.** Thread `g`'s warp lanes are each at a matrix
site of the class `S` or below `o`; a lane at such a site is pending, released and started or
launched, and its site template is undefined behaviour or a matrix template of the operation
`op` at `pc`, whose results read the 32 lanes only (`MatrixOp.LaneClosed`). Then `g` steps: some
lane performs its undefined behaviour or the warp performs one matrix instance. -/
theorem matrix_steps (hA : Assumption.WfFree L mem0 A) (hmax : Maximal L K A mem0 X)
    (hub : ¬ HasUb X) (hC : ∀ g < L.threads, (C g).Sound) (hb : L.block % 32 = 0) {g : Nat}
    (hg : g < L.threads) (S : (h : Nat) → (C h).D → Prop) (pc : Nat) {op : MatrixOp}
    (hop : op.LaneClosed)
    (hlane : ∀ h, SameWarp L g h → ∀ d, Frame.stateAt C X h (X.tr h).length = some (some d) →
      S h d → Frame.Pending L X h ∧ Step.Released L X h ∧ (X.tr h ≠ [] ∨ Step.Launched L X h))
    (hfire : ∀ h, SameWarp L g h → ∀ d t ins,
      Frame.stateAt C X h (X.tr h).length = some (some d) → S h d → (C h).AtD d t →
      (C h).inv d → K.code[(C h).pc d]? = some ins →
      (∃ f, eventTmpl A L h t ins.op = .ub f) ∨ MatrixAt pc op t (eventTmpl A L h t ins.op))
    (hlow : ∀ h, SameWarp L g h →
      ¬ (∃ d, Frame.stateAt C X h (X.tr h).length = some (some d) ∧ S h d) →
      ∃ o', Obl X o' ∧ rank X o' < rank X o) :
    Steps L K A mem0 Obl rank X o := by
  refine warp_site_steps hA hmax hub hC S (fun _ t => MatrixAt pc op t) hlane hfire hlow ?_
  intro hall
  have hex : ∀ h, ∃ own : List (Option Byte), SameWarp L g h → ∃ t t1 k,
      Run K A L h {} (X.tr h) (some t) ∧ Relation.ReflTransGen (Tau K A L h) t t1 ∧
      out K A L h t1 = .ev (.matrix op own k) ∧ t1.pc = pc := by
    intro h
    by_cases hw : SameWarp L g h
    · obtain ⟨-, -, t, t1, tm, hrun, hl, hout, hP⟩ := hall h hw
      cases tm with
      | matrix op' own k =>
        obtain ⟨hpc, rfl⟩ := hP
        exact ⟨own, fun _ => ⟨t, t1, k, hrun, hl, hout, hpc⟩⟩
      | _ => exact hP.elim
    · exact ⟨[], fun h' => (hw h').elim⟩
  choose own hown using hex
  refine Step.matrix_counted_extension hmax.1 hb (pc := pc) hop own hg
    (fun h hw => (hall h hw).2.1) (fun h hw => (hall h hw).1) ?_ (fun _ _ a ha => hA a ha _)
  intro h hw recv
  obtain ⟨t, t1, k, hrun, hl, hout, hpc⟩ := hown h hw
  exact ⟨t, t1, _, hrun, hl, hpc ▸ Step.estep_matrix hout recv⟩

end

end PTX.V5.Descent

-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.Protocol.MbarRow
public import Lemmas.V5.NotEvent

@[expose] public section
namespace PTX.MbarRow
open PTX

private def isObjectKind : Kind → Prop
  | .mbInit .. | .mbInval .. | .arrive .. | .wait .. | .tensorIssue .. | .copy _
  | .asyncArrive .. | .clcIssue .. => True
  | .tc (.commit _) => True
  | _ => False

private def isObjectOp : Op → Bool
  | .mbarInit .. | .mbarInval .. | .mbarArrive .. | .mbarWait .. | .cpTensor .. | .cpBulk ..
  | .asyncStore .. | .cpAsync .. | .cpAsyncArrive .. | .tcCommit .. | .clcTryCancel .. => true
  | _ => false

private def isObjectClass : PTX.V5.EventClass → Bool
  | .mbInit | .mbInval | .arrive | .wait | .tensorIssue | .copy
  | .asyncArrive | .tcCommit | .clcIssue => true
  | _ => false

private theorem isObjectOp_eq_class (op : Op) :
    isObjectOp op = isObjectClass (PTX.V5.opEventClass op) := by
  cases op with
  | mem a => cases ha : a.kind <;> simp [isObjectOp, PTX.V5.opEventClass, isObjectClass, ha]
  | warp w =>
    cases hw : w.kind with
    | vote md _ => cases md <;> simp [isObjectOp, PTX.V5.opEventClass, isObjectClass, hw]
    | _ => simp [isObjectOp, PTX.V5.opEventClass, isObjectClass, hw]
  | fence f => cases f <;> rfl
  | _ => rfl

private theorem not_object_of_class {c : PTX.V5.EventClass} {k : Kind}
    (hc : isObjectClass c = false) (hm : PTX.V5.EventInClass c k) : ¬ isObjectKind k := by
  intro hk
  cases k with
  | tc tk =>
    cases tk <;> simp only [isObjectKind] at hk
    cases c <;> simp only [isObjectClass, Bool.true_eq_false] at hc <;> exact hm
  | _ =>
    simp only [isObjectKind] at hk
    try (cases c <;> simp only [isObjectClass, Bool.true_eq_false] at hc <;> exact hm)

private theorem notObject_of_op {A : List Assumption} {L : Launch} {g pc : Nat}
    {t : TState} {op : Op} {e : Event} {o : Option TState}
    (hop : isObjectOp op = false) (hf : Fires pc (eventTmpl A L g t op) e o) :
    ¬ isObjectKind e.kind := by
  rw [isObjectOp_eq_class] at hop
  exact not_object_of_class hop (PTX.V5.fires_eventClass hf)

private theorem fires_none_notObject {pc : Nat} {m : Tmpl} {e : Event}
    (hf : Fires pc m e none) : ¬ isObjectKind e.kind := by
  intro hk
  cases m <;> simp [Fires] at hf
  all_goals subst hf; simp [isObjectKind] at hk

/-- A classified event fired from one of the checked instructions in its region. -/
theorem region_source {K : Kernel} {A : List Assumption} {L : Launch} {m : Mem0}
    {X : Execution} {g k lo hi : Nat} {sites : List Site} {e : Event} {l : Loc}
    (check : regionOk K.code lo hi sites = true) (hX : Consistent L K A m X)
    (he : X.get (g,k) = some e) (hm : Frame.MbarOf e l) (hlo : lo ≤ e.pc) (hhi : e.pc < hi) :
    ∃ s ∈ sites, s.pc = e.pc ∧ ∃ t ins u, t.pc = e.pc ∧ K.code[e.pc]? = some ins ∧
      s.shape.ok ins.op = true ∧ Fires e.pc (eventTmpl A L g t ins.op) e (some u) := by
  have hk : isObjectKind e.kind := objectKind hm
  obtain ⟨f,hf⟩ | ⟨t,ins,o,ht,hc,hf⟩ := PTX.V5.Core.get_source hX he
  · rw [hf] at hk
    exact hk.elim
  have hop : isObjectOp ins.op = true := by
    cases h : isObjectOp ins.op
    · exact False.elim (notObject_of_op h hf hk)
    · rfl
  have hin : (ins,e.pc) ∈ K.code.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simpa using hc)
  obtain ⟨hall,_⟩ := Bool.and_eq_true_iff.mp check
  have hs := List.all_eq_true.mp hall (ins,e.pc) hin
  change (!(lo ≤ e.pc && e.pc < hi && isObjectOp ins.op) ||
    sites.any (fun s => s.pc == e.pc && s.guard == ins.guard && s.shape.ok ins.op)) = true at hs
  simp only [decide_eq_true hlo, decide_eq_true hhi, hop, Bool.and_self, Bool.not_true,
    Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨s,hs,⟨hpc,_⟩,hsh⟩ := hs
  cases o with
  | none => exact False.elim (fires_none_notObject hf hk)
  | some u => exact ⟨s,hs,hpc,t,ins,u,ht,hc,hsh,hf⟩

end PTX.MbarRow

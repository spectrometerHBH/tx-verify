-- SPDX-License-Identifier: Apache-2.0
module
public import Core.Thread.Run
import Lemmas.V5.Core.Values

public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

/-- A unicast tensor load resolves its copy after any cache policy operand is read. -/
private theorem tensorIssueTemplate {L : Launch} {g : Nat} {t : TState} {ca grp : Bool}
    {dst mb : Nat} {off moff : Int} {map : Opnd} {cs : List Opnd} {lm : TensorMode}
    {pol : Option Opnd} :
    (∃ f, tensorTmpl L g t (.cpTensor ca grp dst off map cs mb moff none lm pol) = .ub f) ∨
      ∃ a s, tensorLoadCopy L g t ca grp dst off map cs mb moff lm = .ok (a, s) ∧
        tensorTmpl L g t (.cpTensor ca grp dst off map cs mb moff none lm pol) =
          .tensorIssue a s (PTX.next t) := by
  cases hp : cachePolicyRead L g t pol with
  | error f => exact .inl ⟨f, by simp only [tensorTmpl, hp, bind, Except.bind, ofExec]⟩
  | ok p =>
    have hnone : cachePolicyRead L g t none = .ok p := by cases p; rfl
    have ht : tensorTmpl L g t (.cpTensor ca grp dst off map cs mb moff none lm pol) =
        tensorTmpl L g t (.cpTensor ca grp dst off map cs mb moff none lm) := by
      simp only [tensorTmpl, hp, hnone, bind, Except.bind]
    rcases V5.Core.tensorTmpl_cpTensor_unicast
      (L := L) (g := g) (t := t) (ca := ca) (grp := grp) (dst := dst)
      (mb := mb) (off := off) (moff := moff) (map := map) (cs := cs) (lm := lm) with
      ⟨f, hbad⟩ | ⟨a, s, hcopy⟩
    · exact .inl ⟨f, ht.trans hbad⟩
    · exact .inr ⟨a, s, V5.Core.tensorTmpl_unicast_issue hcopy, ht.trans hcopy⟩

/-- A tensor load issue carries the copy resolved by its instruction. -/
theorem tensorIssueCopy {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {o : Option TState} {ca grp : Bool} {dst mb : Nat} {off moff : Int} {map : Opnd}
    {cs : List Opnd} {lm : TensorMode} {pol : Option Opnd} {pc : Nat} {e : Event}
    (hf : Fires pc (eventTmpl A L g t (.cpTensor ca grp dst off map cs mb moff none lm pol)) e o)
    {a : Nat} {s : TensorCopy.Spec} (hk : e.kind = .tensorIssue a s) :
    tensorLoadCopy L g t ca grp dst off map cs mb moff lm = .ok (a, s) := by
  change Fires pc (tensorTmpl L g t (.cpTensor ca grp dst off map cs mb moff none lm pol)) e o at hf
  rcases tensorIssueTemplate (L := L) (g := g) (t := t) (ca := ca) (grp := grp) (dst := dst)
    (mb := mb) (off := off) (moff := moff) (map := map) (cs := cs) (lm := lm) (pol := pol) with
    ⟨f, hbad⟩ | ⟨a', s', hcopy, ht⟩
  · rw [hbad] at hf
    cases (congrArg Event.kind hf.1).symm.trans hk
  · rw [ht] at hf
    cases (congrArg Event.kind hf.1).symm.trans hk
    exact hcopy

/-- A continuing unicast tensor load advances one instruction. -/
theorem tensorIssueNext {A : List Assumption} {L : Launch} {g : Nat} {t u : TState}
    {ca grp : Bool} {dst mb : Nat} {off moff : Int} {map : Opnd}
    {cs : List Opnd} {lm : TensorMode} {pol : Option Opnd} {pc : Nat} {e : Event}
    (hf : Fires pc (eventTmpl A L g t (.cpTensor ca grp dst off map cs mb moff none lm pol)) e
      (some u)) : u = PTX.next t := by
  change Fires pc (tensorTmpl L g t (.cpTensor ca grp dst off map cs mb moff none lm pol)) e
    (some u) at hf
  rcases tensorIssueTemplate (L := L) (g := g) (t := t) (ca := ca) (grp := grp) (dst := dst)
    (mb := mb) (off := off) (moff := moff) (map := map) (cs := cs) (lm := lm) (pol := pol) with
    ⟨f, hbad⟩ | ⟨a, s, _, ht⟩
  · rw [hbad] at hf
    cases hf.2
  · rw [ht] at hf
    exact Option.some.inj hf.2

/-- A map operand holding a 64-bit word addresses that word. -/
theorem tensorMapAddress_regBits {L : Launch} {g : Nat} {t : TState} {r : Nat} {x : BitVec 64}
    (hr : t.regs r = some (.bits 64 x)) : tensorMapAddress L g t (.reg r) = .ok x.toNat := by
  simp [tensorMapAddress, readValue, readBits, readReg, hr, truncBits, bind,
    Except.bind, pure, Except.pure]
  exact x.isLt


/-- A unicast tensor load either issues to its resolved barrier or faults. -/
theorem tensorIssueAt {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {o : Option TState} {ca grp : Bool} {dst mb : Nat} {off moff : Int} {map : Opnd}
    {cs : List Opnd} {lm : TensorMode} {pol : Option Opnd} {pc : Nat} {e : Event} {m : Loc}
    (hm : (if ca then mbarClusterLoc L g t mb moff else mbarLoc L g t mb moff) = .ok m)
    (hf : Fires pc (eventTmpl A L g t (.cpTensor ca grp dst off map cs mb moff none lm pol)) e o) :
    (∃ a s, e.kind = .tensorIssue a s ∧ s.mbar = m) ∨ ∃ f, e.kind = .ub f := by
  change Fires pc (tensorTmpl L g t (.cpTensor ca grp dst off map cs mb moff none lm pol)) e o at hf
  rcases tensorIssueTemplate (L := L) (g := g) (t := t) (ca := ca) (grp := grp) (dst := dst)
    (mb := mb) (off := off) (moff := moff) (map := map) (cs := cs) (lm := lm) (pol := pol) with
    ⟨f, hbad⟩ | ⟨a, s, hcopy, ht⟩
  · rw [hbad] at hf
    exact .inr ⟨f, congrArg Event.kind hf.1⟩
  · rw [ht] at hf
    exact .inl ⟨a, s, congrArg Event.kind hf.1,
      Except.ok.inj ((tensorLoadCopy_ok hcopy).2.1.symm.trans hm)⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

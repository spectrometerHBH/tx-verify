-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.LaneEvent
public import Kernels.InklingRelDecode.Proof.Softmax.ControlCounts

/-! ## Common.DataInvNext -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem soft_inv_next {ent L g s dn ev} (hi : (softCode5 ent L g).inv s)
    (move : (softCode5 ent L g).next s ev=some (some dn)) : (softCode5 ent L g).inv dn := by
  rcases s with d|⟨_,d⟩
  · obtain ⟨sn,step,rfl⟩ := T5.branch_inl_some move
    have keep := Softmax.Control.inv_next hi.1 step
    by_cases ex : sn.site=.epilogue
    · simp only [V5.SiteMachine.enter,epiExit5,ex,↓reduceIte]
      trivial
    · simp only [V5.SiteMachine.enter,epiExit5,ex,↓reduceIte]
      exact ⟨keep,by simp⟩
  · obtain ⟨sn,step,rfl⟩ := T5.branch_inr_some move
    exact Epilogue.Control.inv_next hi step

theorem data_inv_next {Q L m X g k w d n sn ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ev)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (.inr ⟨.inl (.prologue w),d⟩,n)))
    (ok : (dataCode5 Q L g w).inv d) (move : (dataCode5 Q L g w).next d ev=some (some sn)) :
    (dataCode5 Q L g w).inv sn := by
  rcases d with d|⟨_,d⟩
  · obtain ⟨dn,step,rfl⟩ := T5.branch_inl_some move
    have hist := pro_known hp hX (List.getElem?_eq_some_iff.mp he).1.le hs
    have vals := pro_known_step hp hX he hs hist step
    have payload : Prologue.Control.Payload dn := by
      constructor
      · intro h
        rw [vals.first (by omega)]
        rfl
      · intro h
        rw [vals.first (by omega),vals.last (by omega)]
        exact ⟨_,rfl⟩
    have keep := Prologue.Control.inv_next ok.1.1 step
    by_cases ex : dn.site=.exit
    · have pc : dn.site.pc=574 := ex ▸ rfl
      have words := And.intro (payload.1 (by omega)) (payload.2 (by omega))
      simp only [V5.SiteMachine.enter,dataExit5,ex,↓reduceIte]
      exact ⟨soft_initial_inv hp (lt_of_get hX he) words,rfl⟩
    · simp only [V5.SiteMachine.enter,dataExit5,ex,↓reduceIte]
      exact ⟨⟨keep,payload⟩,by simp⟩
  · obtain ⟨_,step,rfl⟩ := T5.branch_inr_some move
    exact soft_inv_next ok step

end PTX.Kernels.InklingRelDecode.Proof

end
end

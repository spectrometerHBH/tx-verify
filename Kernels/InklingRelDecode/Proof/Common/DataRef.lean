-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.Staged.DataStart
public import Kernels.InklingRelDecode.Proof.Softmax.ControlHistory

/-! ## Common.DataRefStep -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

@[expose] def softRef {ent L g} (s : (softCode5 ent L g).D) (n : Cls → Nat) : Prop :=
  match s with
  | .inl d => Softmax.Ref (g%L.block) d (softCounts n) ∧ n (.poll 2565)=0
  | .inr ⟨_,d⟩ => Epilogue.Ref d (n (.poll 2565))

@[expose] def dataRef {Q L g w} (s : (dataCode5 Q L g w).D) (n : Cls → Nat) : Prop :=
  match s with
  | .inl d => Prologue.History Q L g d (proCounts L g n) ∧
    softCounts n=⟨0,0,0⟩ ∧ n (.poll 2565)=0
  | .inr ⟨_,s⟩ => softRef s n

private theorem soft_enter_DataRefStep {ent L g n} (d : Softmax.Control.D)
    (ref : Softmax.Ref (g%L.block) d (softCounts n)) (zero : n (.poll 2565)=0) :
    softRef (V5.SiteMachine.enter (softEx ent L g)
      (fun _ : Unit => Ref.Epilogue.machine (epiEntry5 ent (g%L.block)) L g) epiExit5 d) n := by
  by_cases ex : d.site=.epilogue
  · have h0 : Epilogue.Ref (Ref.Epilogue.machine (epiEntry5 ent (g%L.block)) L g).init 0 :=
      Epilogue.ref_init
    simpa [V5.SiteMachine.enter,epiExit5,ex,softRef,zero] using h0
  · simpa only [V5.SiteMachine.enter,epiExit5,ex,↓reduceIte,softRef] using And.intro ref zero

private theorem pro_enter_DataRefStep {Q L g w n} (d : Prologue.Control.D)
    (hist : Prologue.History Q L g d (proCounts L g n)) (clear : softCounts n=⟨0,0,0⟩)
    (final : n (.poll 2565)=0) :
    dataRef (V5.SiteMachine.enter (Ref.Prologue.machine Q L g w) (fun ent => softCode5 ent L g)
      (dataExit5 Q L g w) d) n := by
  by_cases ex : d.site=.exit
  · simp only [V5.SiteMachine.enter,dataExit5,ex,↓reduceIte,dataRef]
    change @softRef (dataEntry5 Q L g w d) L g (softCode5 (dataEntry5 Q L g w d) L g).init n

    exact ⟨clear ▸ Softmax.initial_ref _,final⟩
  · simpa only [V5.SiteMachine.enter,dataExit5,ex,↓reduceIte,dataRef] using
      And.intro hist ⟨clear,final⟩

private theorem poll_off {p ev} (ne : ev.pc≠p) : V5.okPollAt p ev=false := by
  cases ev with | mk pc kd =>
    cases kd <;> try rfl
    rename_i yes _ _
    cases yes <;> simp_all [V5.okPollAt]

theorem data_ref_next {Q L m X g k w s n ev sn} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g,k)=some ev) (hu : ∀ f, ev.kind≠.ub f)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (.inr ⟨.inl (.prologue w),s⟩,n)))
    (old : dataRef s n) (move : (dataCode5 Q L g w).next s ev=some (some sn)) :
    dataRef sn (V5.SiteMachine.bump cls n ev) := by
  obtain ⟨t,ins,o,ht,inv,hc,fire⟩ := thread_fired hp hX he hs hu
  have pc := event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
  rcases s with d|⟨ent,s⟩
  · obtain ⟨dn,step,rfl⟩ := T5.branch_inl_some move
    obtain ⟨hist,clear,final⟩ := old
    change ev.pc=d.site.pc at pc
    have small (s : Prologue.Site) (h : s≠.exit) : s.pc<574 := by
      revert h
      cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
    have live : d.site≠.exit := by
      intro ex
      have h : dataExit5 Q L g w d=none := inv.2
      simp [dataExit5,ex] at h
    have hi := pc ▸ small d.site live
    have stay (p : Nat) (big : 574≤p) : V5.SiteMachine.bump cls n ev (.poll p)=n (.poll p) := by
      simp [V5.SiteMachine.bump,cls,poll_off (show ev.pc≠p by omega)]
    apply pro_enter_DataRefStep
    · rw [pro_count_bump]
      exact Prologue.history_next hp hX he ht hc fire pc hi hist step
    · simpa only [softCounts,poll_off (show ev.pc≠1257 by omega),
        poll_off (show ev.pc≠2239 by omega),
        V5.SiteMachine.bump,cls,show (ev.pc==1013)=false from beq_eq_false_iff_ne.mpr (by omega),
        Bool.false_eq_true,↓reduceIte,Nat.add_zero] using clear
    · exact (stay 2565 (by decide)).trans final
  · obtain ⟨_,step,rfl⟩ := T5.branch_inr_some move
    rcases s with d|⟨_,d⟩
    · obtain ⟨dn,localStep,rfl⟩ := T5.branch_inl_some step
      obtain ⟨ref,final⟩ := old
      change ev.pc=d.site.pc at pc
      have clear (s : Softmax.Site) (h : s≠.epilogue) : s.pc≠2565 := by
        revert h
        cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
      have live : d.site≠.epilogue := by
        intro ex
        have h : epiExit5 d=none := inv.2
        simp [epiExit5,ex] at h
      have bump (c) : V5.SiteMachine.bump cls n ev c=n c+(cls c ev).toNat := by
        unfold V5.SiteMachine.bump
        cases cls c ev <;> rfl
      apply soft_enter_DataRefStep
      · simpa only [softCounts,Softmax.Cnt.bump,bump,cls] using
          Softmax.ref_next inv.1 ref pc localStep
      · simp [bump,cls,poll_off (pc ▸ clear d.site live),final]
    · obtain ⟨dn,localStep,rfl⟩ := T5.branch_inr_some step
      have next := Epilogue.ref_next old pc localStep
      change Epilogue.Ref dn (n (.poll 2565) + (if V5.okPollAt 2565 ev then 1 else 0))
      cases hh : V5.okPollAt 2565 ev <;> simpa [hh] using next

end PTX.Kernels.InklingRelDecode.Proof

end
end

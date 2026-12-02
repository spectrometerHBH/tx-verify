-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Lemmas.Hw.Step.BarArrival
import Lemmas.Hw.Step.BulkWait
public import Kernels.InklingRelDecode.Proof.Common.DataMachine
public import Kernels.InklingRelDecode.Proof.Common.WorkerMachine
public import Kernels.InklingRelDecode.Proof.Epilogue.Sites
public import Kernels.InklingRelDecode.Proof.Mma.Machine
public import Kernels.InklingRelDecode.Proof.Softmax.ControlTrace

/-! ## Common.Roles -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof
open PTX.V5 (arrivesOn)
open PTX.V5.Domain (issuesTo)

noncomputable section
inductive Role where
  | prologue (word : Value)
  | dispatch (word : Value) (x : BitVec 64)

@[expose] def Role.entryPc : Role → Nat
  | .prologue .. => 27
  | .dispatch .. => 2337

@[expose] def Startup.enterOf (d : Startup.D) : Option Startup.Entry :=
  match d.site with
  | .enter r => some r
  | _ => none

@[expose] def sel (_ : Launch) (_ : Nat) : Startup.Entry → Startup.D → Option Role
  | .dp, d => some (.prologue d.w)
  | .worker, d => some (.dispatch d.w d.x)

/-- The events of each class. -/
@[expose] def cls : Cls → Event → Bool
  | .atPc pc => fun event => event.pc == pc
  | .poll pc => V5.okPollAt pc
  | .elect => fun e => match e.kind with | .elect .. => true | _ => false
  | .voteAt p l => fun e => e.pc == p && match e.kind with
    | .elect _ _ lead => lead == l
    | _ => false
  | .arrivalTo l => V5.arrivesOn l
  | .issueTo l => issuesTo l
  | .winner l => fun e => match e.kind with | .elect _ _ lead => lead == l | _ => false
  | .shfl => Execution.isShfl
  | .all => fun _ => true
  | .bar i => fun e => match e.kind with | .bar j _ _ => j == i | _ => false
  | .coll => V5.Progress.isWarpColl
  | .skip => Mma.skipEv
  | .init => fun e => match e.kind with | .mbInit _ _ => true | _ => false
  | .arrive => fun e => match e.kind with | .arrive .. => true | _ => false
  | .copy => fun e => match e.kind with | .tensorIssue _ _ => true | _ => false
  | .ub => fun e => match e.kind with | .ub _ => true | _ => false
  | .fence => fun e => match e.kind with
    | .fenceProxy (.async (some (.shared .cta))) none => true
    | _ => false

/-- The native machine of each role: the worker dispatch loop or the data role. -/
@[expose, reducible] def roleV (Q : Params) (L : Launch) (g : Nat) :
    Role → V5.SiteMachine .deferred kernel Assumptions.all L g
  | .dispatch w x => workerCode5 Q L g w x
  | .prologue w => dataCode5 Q L g w

/-- The roles, and a stub at the first pc of an entry no role takes. -/
@[expose, reducible] def fragV (Q : Params) (L : Launch) (g : Nat) :
    Role ⊕ Startup.Entry → V5.SiteMachine .deferred kernel Assumptions.all L g :=
  T5.withStubs (roleV Q L g) Startup.Entry.pc

/-- The startup followed by the role selected at its exit. -/
@[expose, reducible] def threadBody (Q : Params) (L : Launch) (g : Nat) :
    V5.SiteMachine .deferred kernel Assumptions.all L g :=
  V5.SiteMachine.branch (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
    (T5.gatedExit Startup.enterOf (sel L g))

/-- The native startup and roles with the ghost ledger. -/
@[expose, reducible] def threadN (Q : Params) (L : Launch) (g : Nat) :
    V5.SiteMachine .deferred kernel Assumptions.all L g :=
  (threadBody Q L g).counted cls

/-- **The thread machine** as a deferred V5 site machine (`threadN`). -/
@[expose, reducible] def thread (Q : Params) (L : Launch) (g : Nat) :
    V5.SiteMachine .deferred kernel Assumptions.all L g :=
  threadN Q L g

/-- A continuing thread step separates into the site transition and the ledger update. -/
theorem thread_counted_next {Q : Params} {L : Launch} {g : Nat}
    {s s' : (threadBody Q L g).D} {n n' : Cls → Nat} {e : Event}
    (h : (thread Q L g).next (s, n) e = some (some (s', n'))) :
    (threadBody Q L g).next s e = some (some s') ∧ n' = V5.SiteMachine.bump cls n e :=
  V5.SiteMachine.counted_next_some h

/-- A continuing startup step enters the selected role or keeps running startup. -/
theorem thread_start_next {Q : Params} {L : Launch} {g : Nat} {d : Startup.D}
    {s' : (threadBody Q L g).D} {e : Event}
    (h : (threadBody Q L g).next (.inl d) e = some (some s')) :
    ∃ d', Startup.succ L g d e = some (some d') ∧ s' =
      V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
        (T5.gatedExit Startup.enterOf (sel L g)) d' := by
  change (Startup.succ L g d e).map (Option.map _) = _ at h
  rcases hn : Startup.succ L g d e with _ | _ | d' <;> rw [hn] at h
  · cases h
  · cases h
  · exact ⟨d', rfl, (Option.some.inj (Option.some.inj h)).symm⟩

/-- A continuing step after startup stays in the selected role. -/
theorem thread_role_next {Q : Params} {L : Launch} {g : Nat} {r : Role ⊕ Startup.Entry}
    {d : (fragV Q L g r).D} {s' : (threadBody Q L g).D} {e : Event}
    (h : (threadBody Q L g).next (.inr ⟨r, d⟩) e = some (some s')) :
    ∃ d', (fragV Q L g r).next d e = some (some d') ∧ s' = .inr ⟨r, d'⟩ := by
  change ((fragV Q L g r).next d e).map (Option.map _) = _ at h
  rcases hn : (fragV Q L g r).next d e with _ | _ | d' <;> rw [hn] at h
  · cases h
  · cases h
  · exact ⟨d', rfl, (Option.some.inj (Option.some.inj h)).symm⟩

/-- The pc of the thread's first state is the startup's. -/
theorem thread_init_pc {Q : Params} {L : Launch} {g : Nat} :
    (thread Q L g).pc (thread Q L g).init = (Startup.init L g).site.pc := by
  by_cases h : g % L.block < 32 <;>
    simp [V5.SiteMachine.enter, T5.gatedExit, Startup.init, h, Startup.enterOf,
      Ref.Startup.machine]

/-- The thread's first state is the startup's. -/
theorem thread_init_eq {Q : Params} {L : Launch} {g : Nat} :
    (thread Q L g).init = (.inl (Startup.init L g), fun _ => 0) := by
  by_cases h : g % L.block < 32 <;>
    simp [V5.SiteMachine.enter, T5.gatedExit, Startup.init, h, Startup.enterOf]

end

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.DataRank -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

@[expose] def softMaxRank := 91*2^31+156

@[expose] def softRank {e L g} : (softCode5 e L g).D → Nat
  | .inl d => 75 + min softMaxRank (Softmax.measure e d)
  | .inr ⟨_,d⟩ => Epilogue.measure d

@[expose] def dataRank {Q L g w} : (dataCode5 Q L g w).D → Nat
  | .inl d => 75 + softMaxRank + Prologue.measure d
  | .inr ⟨_,s⟩ => softRank s

private theorem soft_enter_le {e L g} (d : Softmax.Control.D) :
    softRank (V5.SiteMachine.enter (softEx e L g)
      (fun _ : Unit => Ref.Epilogue.machine (epiEntry5 e (g%L.block)) L g) epiExit5 d) ≤
      75+min softMaxRank (Softmax.measure e d) := by
  unfold V5.SiteMachine.enter epiExit5
  split <;> first | exact Nat.le_refl _ |
    exact (Epilogue.measure_bound _).trans (Nat.le_add_right ..)

private theorem soft_rank_next {e L g s sn ev} (hi : (softCode5 e L g).inv s)
    (move : (softCode5 e L g).next s ev=some (some sn)) :
    softRank sn+ev.counts.toNat≤softRank s := by
  rcases s with d|⟨_,d⟩
  · obtain ⟨dn,step,rfl⟩ := T5.branch_inl_some move
    have le := Softmax.measure_next hi.1 step
    have cap : Softmax.measure e d ≤ softMaxRank := Softmax.measure_bound hi.1
    have reach := soft_enter_le (e := e) (L := L) (g := g) dn
    change _≤75+min softMaxRank (Softmax.measure e d)
    omega
  · obtain ⟨dn,step,rfl⟩ := T5.branch_inr_some move
    exact Epilogue.measure_next step

private theorem pro_enter_le {Q L g w} (d : Prologue.Control.D) :
    dataRank (V5.SiteMachine.enter (Ref.Prologue.machine Q L g w) (fun e => softCode5 e L g)
      (dataExit5 Q L g w) d) ≤ 75+softMaxRank+Prologue.measure d := by
  unfold V5.SiteMachine.enter dataExit5
  split
  · change 75+min _ _≤_
    omega
  · rfl

theorem data_rank_next {Q L g w s sn ev} (hi : (dataCode5 Q L g w).inv s)
    (move : (dataCode5 Q L g w).next s ev=some (some sn)) :
    dataRank sn+ev.counts.toNat≤dataRank s := by
  rcases s with d|⟨e,s⟩
  · obtain ⟨dn,step,rfl⟩ := T5.branch_inl_some move
    have le := Prologue.measure_next step
    have reach := pro_enter_le (Q := Q) (L := L) (g := g) (w := w) dn
    have cnt : ev.counts.toNat≤1 := by cases ev.counts <;> decide
    change _≤75+softMaxRank+Prologue.measure d
    omega
  · obtain ⟨_,step,rfl⟩ := T5.branch_inr_some move
    exact soft_rank_next hi step

end PTX.Kernels.InklingRelDecode.Proof

end
end

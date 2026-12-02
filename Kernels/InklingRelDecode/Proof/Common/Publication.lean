-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Lemmas.Hw.Step.BarArrival
import Lemmas.Hw.Step.BulkWait
public import Kernels.InklingRelDecode.Proof.Common.DataMachine
public import Kernels.InklingRelDecode.Proof.Common.WorkerMachine
public import Kernels.InklingRelDecode.Proof.Dispatch.Meta
public import Kernels.InklingRelDecode.Proof.Epilogue.Sites
public import Kernels.InklingRelDecode.Proof.Loader.Ref
public import Kernels.InklingRelDecode.Proof.Mma.Machine
public import Kernels.InklingRelDecode.Proof.Softmax.ControlFacts

/-! ## Common.Publication -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX
noncomputable section

@[expose] def softPublication {ent L g} : (softCode5 ent L g).D → Nat
  | .inl s => Softmax.publicationPhase s.site
  | .inr ⟨_,s⟩ => Epilogue.publicationPhase s.site

private theorem soft_enter_Publication {ent L g} (s : Softmax.Control.D) :
    softPublication (V5.SiteMachine.enter (softEx ent L g)
      (fun _ : Unit => Ref.Epilogue.machine (epiEntry5 ent (g%L.block)) L g) epiExit5 s) =
      Softmax.publicationPhase s.site := by
  obtain ⟨s,i,v⟩ := s
  cases s <;> rfl

private theorem soft_next_Publication {ent L g d ev dn}
    (hn : (softCode5 ent L g).next d ev = some (some dn)) :
    softPublication dn = softPublication d + (if (softCode5 ent L g).pc d ∈ Lib.barOneSites
      then 1 else 0) := by
  rcases d with s | ⟨_,s⟩
  · obtain ⟨sn,step,rfl⟩ := T5.branch_inl_some hn
    rw [soft_enter_Publication]
    exact Softmax.publication_next step
  · obtain ⟨sn,step,rfl⟩ := T5.branch_inr_some hn
    exact Epilogue.publication_next step

@[expose] def dataPublication {Q L g w} : (dataCode5 Q L g w).D → Nat
  | .inl s => Prologue.publicationPhase s.site
  | .inr ⟨_,s⟩ => softPublication s

private theorem data_enter_Publication {Q L g w} (s : Prologue.Control.D) :
    dataPublication (V5.SiteMachine.enter (Ref.Prologue.machine Q L g w)
      (fun e => softCode5 e L g) (dataExit5 Q L g w) s) = Prologue.publicationPhase s.site := by
  obtain ⟨s,a,b,c,v⟩ := s
  cases s <;> rfl

theorem data_publication_next {Q L g w d ev dn}
    (hn : (dataCode5 Q L g w).next d ev = some (some dn)) :
    dataPublication dn = dataPublication d + (if (dataCode5 Q L g w).pc d ∈ Lib.barOneSites
      then 1 else 0) := by
  rcases d with s | ⟨_,s⟩
  · obtain ⟨sn,step,rfl⟩ := T5.branch_inl_some hn
    rw [data_enter_Publication]
    exact Prologue.publication_next step
  · obtain ⟨sn,step,rfl⟩ := T5.branch_inr_some hn
    exact soft_next_Publication step

@[expose] def workerPublication {Q L g w x} : (workerCode5 Q L g w x).D → Nat
  | .inl s => Dispatch.publicationPhase s
  | .inr ⟨.loader n,s⟩ => 3*n + Loader.publicationPhase s.site
  | .inr ⟨.mma n,s⟩ => 3*n + Mma.publicationPhase s.site

private theorem worker_enter_Publication {Q L g w x} (s : (dispatchHead5 Q L g w x).D) :
    workerPublication (V5.SiteMachine.enter (dispatchHead5 Q L g w x)
      (workerFrag5 Q L g w x) workerEntry s) = Dispatch.publicationPhase s := by
  obtain ⟨s,n⟩ := s
  cases s <;> rfl

private theorem worker_back_Publication {Q L g w x} (r) (s : (workerFrag5 Q L g w x r).D) :
    workerPublication (V5.SiteMachine.backEnter (dispatchHead5 Q L g w x)
      (workerFrag5 Q L g w x) workerEntry (workerBack5 Q L g w x) r s) =
      workerPublication (Q := Q) (L := L) (g := g) (w := w) (x := x) (.inr ⟨r,s⟩) := by
  cases r <;> obtain ⟨site,rest⟩ := s <;> cases site <;> rfl

theorem worker_publication_next {Q L g w x d ev dn}
    (hn : (workerCode5 Q L g w x).next d ev = some (some dn)) :
    workerPublication dn = workerPublication d + (if (workerCode5 Q L g w x).pc d ∈ Lib.barOneSites
      then 1 else 0) := by
  rcases d with s | ⟨r,s⟩
  · change (Dispatch.next L g s ev).map _ = _ at hn
    obtain ⟨_,step,h⟩ := Option.map_eq_some_iff.mp hn
    obtain ⟨sn,rfl,h⟩ := Option.map_eq_some_iff.mp h
    subst dn
    rw [worker_enter_Publication]
    exact Dispatch.publication_next step
  · change ((workerFrag5 Q L g w x r).next s ev).map _ = _ at hn
    obtain ⟨_,step,h⟩ := Option.map_eq_some_iff.mp hn
    obtain ⟨sn,rfl,h⟩ := Option.map_eq_some_iff.mp h
    subst dn
    rw [worker_back_Publication]
    cases r with
    | loader n =>
      exact (congrArg (3*n + ·) (Loader.publication_next step)).trans (Nat.add_assoc ..).symm
    | mma n =>
      exact (congrArg (3*n + ·) (Mma.publication_next step)).trans (Nat.add_assoc ..).symm

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.Requests -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX
noncomputable section

@[expose] def softRequests {ent L g} : (softCode5 ent L g).D → Nat
  | .inl s => Softmax.requestPhase s.site
  | .inr ⟨_,s⟩ => Epilogue.requestPhase s.site

private theorem soft_enter_Requests {ent L g} (s : Softmax.Control.D) :
    softRequests (V5.SiteMachine.enter (softEx ent L g)
      (fun _ : Unit => Ref.Epilogue.machine (epiEntry5 ent (g%L.block)) L g) epiExit5 s) =
      Softmax.requestPhase s.site := by
  obtain ⟨s,i,v⟩ := s
  cases s <;> rfl

private theorem soft_next_Requests {ent L g d ev dn}
    (hn : (softCode5 ent L g).next d ev = some (some dn)) :
    softRequests dn = softRequests d + (if (softCode5 ent L g).pc d ∈ Lib.requestPcs
      then 1 else 0) := by
  rcases d with s | ⟨_,s⟩
  · obtain ⟨sn,step,rfl⟩ := T5.branch_inl_some hn
    rw [soft_enter_Requests]
    exact Softmax.request_next step
  · obtain ⟨sn,step,rfl⟩ := T5.branch_inr_some hn
    exact Epilogue.request_next step

@[expose] def dataRequests {Q L g w} : (dataCode5 Q L g w).D → Nat
  | .inl s => Prologue.requestPhase s.site
  | .inr ⟨_,s⟩ => softRequests s

private theorem data_enter_Requests {Q L g w} (s : Prologue.Control.D) :
    dataRequests (V5.SiteMachine.enter (Ref.Prologue.machine Q L g w)
      (fun e => softCode5 e L g) (dataExit5 Q L g w) s) = Prologue.requestPhase s.site := by
  obtain ⟨s,a,b,c,v⟩ := s
  cases s <;> rfl

theorem data_requests_next {Q L g w d ev dn}
    (hn : (dataCode5 Q L g w).next d ev = some (some dn)) :
    dataRequests dn = dataRequests d + (if (dataCode5 Q L g w).pc d ∈ Lib.requestPcs
      then 1 else 0) := by
  rcases d with s | ⟨_,s⟩
  · obtain ⟨sn,step,rfl⟩ := T5.branch_inl_some hn
    rw [data_enter_Requests]
    exact Prologue.request_next step
  · obtain ⟨sn,step,rfl⟩ := T5.branch_inr_some hn
    exact soft_next_Requests step

@[expose] def workerRequests {Q L g w x} : (workerCode5 Q L g w x).D → Nat
  | .inl s => Dispatch.requestPhase s
  | .inr ⟨.loader n,s⟩ => 3*n + Loader.requestPhase s.site
  | .inr ⟨.mma n,s⟩ => 3*n + Mma.requestPhase s.site

/-- The dispatch states off the retry after an invalid byte, and the rounds at which the roles
are entered (the first) and the thread exits (every later one). -/
@[expose] def DispatchClean (s : Dispatch.D) : Prop :=
  s.site ≠ .badSync ∧ s.site ≠ .badSyncAgain ∧
    (s.site = .idleDec ∨ s.site = .idleSync ∨ s.site = .idleSyncAgain ∨ s.site = .idleInc ∨
      s.site = .loaderEntry ∨ s.site = .mmaEntry → s.round = 0) ∧
    (s.site = .exitSync ∨ s.site = .exitDealloc ∨ s.site = .ret → 1 ≤ s.round)

@[expose] def workerClean {Q L g w x} : (workerCode5 Q L g w x).D → Prop
  | .inl s => DispatchClean s
  | .inr ⟨.loader n,_⟩ | .inr ⟨.mma n,_⟩ => n = 0

private theorem worker_enter_Requests {Q L g w x} (s : (dispatchHead5 Q L g w x).D) :
    workerRequests (V5.SiteMachine.enter (dispatchHead5 Q L g w x)
      (workerFrag5 Q L g w x) workerEntry s) = Dispatch.requestPhase s := by
  obtain ⟨s,n⟩ := s
  cases s <;> rfl

private theorem worker_back_Requests {Q L g w x} (r) (s : (workerFrag5 Q L g w x r).D) :
    workerRequests (V5.SiteMachine.backEnter (dispatchHead5 Q L g w x)
      (workerFrag5 Q L g w x) workerEntry (workerBack5 Q L g w x) r s) =
      workerRequests (Q := Q) (L := L) (g := g) (w := w) (x := x) (.inr ⟨r,s⟩) := by
  cases r <;> obtain ⟨site,rest⟩ := s <;> cases site <;> rfl

theorem worker_requests_next {Q L g w x d ev dn} (ok : workerClean (Q := Q) (L := L) (g := g)
      (w := w) (x := x) d)
    (hn : (workerCode5 Q L g w x).next d ev = some (some dn)) :
    workerRequests dn = workerRequests d + (if (workerCode5 Q L g w x).pc d ∈ Lib.requestPcs
      then 1 else 0) := by
  rcases d with s | ⟨r,s⟩
  · change (Dispatch.next L g s ev).map _ = _ at hn
    obtain ⟨_,step,h⟩ := Option.map_eq_some_iff.mp hn
    obtain ⟨sn,rfl,h⟩ := Option.map_eq_some_iff.mp h
    subst dn
    rw [worker_enter_Requests]
    exact Dispatch.request_next ok.2.1 step
  · change ((workerFrag5 Q L g w x r).next s ev).map _ = _ at hn
    obtain ⟨_,step,h⟩ := Option.map_eq_some_iff.mp hn
    obtain ⟨sn,rfl,h⟩ := Option.map_eq_some_iff.mp h
    subst dn
    rw [worker_back_Requests]
    cases r with
    | loader n =>
      exact (congrArg (3*n + ·) (Loader.request_next step)).trans (Nat.add_assoc ..).symm
    | mma n =>
      exact (congrArg (3*n + ·) (Mma.request_next step)).trans (Nat.add_assoc ..).symm

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

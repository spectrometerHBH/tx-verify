-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Kernels.InklingRelDecode.Spec
public import Kernels.InklingRelDecode.Assumptions
import Lemmas.Step.ExitLast
public import Lemmas.V5.Core.Exec
public import Kernels.InklingRelDecode.Proof.Common.BarPhasedW
public import Kernels.InklingRelDecode.Proof.Dispatch.Meta
public import Kernels.InklingRelDecode.Proof.Epilogue.Sites
public import Kernels.InklingRelDecode.Proof.Loader.Ref
public import Kernels.InklingRelDecode.Proof.Mma.Machine
public import Kernels.InklingRelDecode.Proof.Prologue.Sites
public import Kernels.InklingRelDecode.Proof.Softmax.Sites
public import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
public import Kernels.InklingRelDecode.Proof.Iface.Objects
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
public import Lemmas.CtaBarrier.CtaBarrierIdSourceCount
public import Kernels.InklingRelDecode.Proof.Ref.Epilogue
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
import Kernels.InklingRelDecode.Proof.Ref.PrologueValsV5
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5
import Kernels.InklingRelDecode.Proof.Ref.EpiStrictV5Run
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5Words
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5Blk
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5ShFacts
import Kernels.InklingRelDecode.Proof.Ref.EpilogueV5
import Kernels.InklingRelDecode.Proof.Ref.StartupV5
import Tactics.KernelRfl
public import Kernels.InklingRelDecode.Proof.Common.Export.V5Ops
import Kernels.InklingRelDecode.Proof.Cert.Shard5
import Lemmas.V5.Core.Values
public import Lemmas.Tmem.TmemPairOrder
public import Lemmas.Tmem.TmemPairHistory
public import Lemmas.Tmem.TmemRun
public import Lemmas.Tmem.TmemPairRecord
public import Kernels.InklingRelDecode.Proof.Startup.Machine

/-! ## Common.UbPrefix -/

section

public section

/-! # How producer lemmas state undefined behaviour

A producer lemma never takes the global no-undefined-behaviour hypothesis. It takes the lane prefix
`NoUbBefore X g k` (free from `noUbBefore_of_get` at a known event), the whole-lane form
`NoUbLane`, or
`NoUbOutside L X`: an undefined-behaviour event occurs only in a data lane
(`g % L.block < 128`)
at a pc from 574 on (the softmax, the epilogue and the shared exit; the prologue's pcs are
excluded by `Prologue.Export.noUb_prologue`). Every worker lane is then fault-free
(`NoUbOutside.worker`). -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX
variable {L : Launch}

/-- The pcs of the softmax and epilogue regions and the exit. -/
@[expose] def SoftEpiPc (pc : Nat) : Prop := 574 ≤ pc

/-- Undefined behaviour occurs only in a data lane at a pc from 574 on. -/
@[expose] def NoUbOutside (L : Launch) (X : Execution) : Prop :=
  ∀ g k pc f, X.get (g,k) = some ⟨pc,.ub f⟩ → g % L.block < 128 ∧ SoftEpiPc pc

/-- No event of the lane is undefined behaviour. -/
@[expose] def NoUbLane (X : Execution) (g : Nat) : Prop := Frame5.NoUbBefore X g (X.tr g).length

/-- A worker lane (index 128 or more in its block) never faults. -/
theorem NoUbOutside.worker {L : Launch} {X : Execution} (h : NoUbOutside L X) {g : Nat}
    (hw : 128 ≤ g % L.block) : NoUbLane X g := by
  rintro j _ ⟨pc,kd⟩ he f rfl
  have := (h g j pc f he).1
  omega

/-- A lane that exited has no undefined-behaviour event: both end the lane's thread. -/
theorem NoUbLane.of_exit {m : Mem0} {X : Execution} {g k pc : Nat}
    (hX : Consistent L kernel Assumptions.all m X) (exit : X.get (g, k) = some ⟨pc, .exit⟩) :
    NoUbLane X g := by
  intro j hj e he f hf
  obtain ⟨pj, kd⟩ := e
  change kd = .ub f at hf
  subst hf
  have last := Execution.exit_last hX (V5.Frame.lt_of_get hX exit) exit
  have le := Frame5.ub_last hX he exit
  have : j = k := by change j < (X.tr g).length at hj; omega
  subst this
  rw [he] at exit
  cases exit

theorem NoUbLane.before {X : Execution} {g : Nat} (h : NoUbLane X g) (k : Nat) :
    Frame5.NoUbBefore X g k := by
  intro j hj e he
  exact h j (by
    have := (List.getElem?_eq_some_iff.mp he).1
    exact this) e he

theorem NoUbLane.kind {X : Execution} {g k : Nat} {e : Event} (h : NoUbLane X g)
    (he : X.get (g,k) = some e) : ∀ f, e.kind ≠ .ub f :=
  h k (List.getElem?_eq_some_iff.mp he).1 e he

theorem NoUbBefore.mono {X : Execution} {g j k : Nat} (h : Frame5.NoUbBefore X g k) (le : j ≤ k) :
    Frame5.NoUbBefore X g j := fun u hu => h u (by omega)

/-- A known nonfaulting event extends the prefix of its own lane. -/
theorem NoUbBefore.succ {m : Mem0} {X : Execution} {g k : Nat} {e : Event}
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k) = some e)
    (hk : ∀ f, e.kind ≠ .ub f) : Frame5.NoUbBefore X g (k+1) := by
  intro u hu e' he'
  rcases Nat.lt_or_ge u k with h|h
  · exact Frame5.noUbBefore_of_get hX he u h e' he'
  · obtain rfl : u = k := by omega
    rw [he] at he'
    cases he'
    exact hk

theorem noUbUpto {m : Mem0} {X : Execution} {g k j : Nat} {e : Event}
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k) = some e)
    (hk : ∀ f, e.kind ≠ .ub f) (le : j ≤ k+1) : Frame5.NoUbBefore X g j :=
  NoUbBefore.mono (NoUbBefore.succ hX he hk) le

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.Occurs -/

section

public section

/-! # An event at a position of a lane's trace, or the lane's next event

`Occurs L X g k ev`: `ev` is the event at position `k` of lane `g`, or `k` is the end of the lane's
trace and the thread semantics fires `ev` from the lane's state there. A fact about the state
that fires an event (an event's address, its role) is proved for `Occurs`, so that it holds of the
event a pending lane is about to perform, which is in no execution yet. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof

/-- The local steps of lane `g` from `t` to `t1`. -/
abbrev TauTo (L : Launch) (g : Nat) (t t1 : TState) : Prop :=
  Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t1

@[expose] def Occurs (L : Launch) (X : Execution) (g k : Nat) (ev : Event) : Prop :=
  X.get (g, k) = some ev ∨ (g < L.threads ∧ k = (X.tr g).length ∧ Frame5.NoUbBefore X g k ∧
    ∃ t t1 mm u, Run kernel Assumptions.all L g {} (X.tr g) (some t) ∧
      TauTo L g t t1 ∧
      out kernel Assumptions.all L g t1 = .ev mm ∧ Fires t1.pc mm ev u)

variable {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {ev : Event}

theorem Occurs.lt (hX : Consistent L kernel Assumptions.all m X) (h : Occurs L X g k ev) :
    g < L.threads := by
  rcases h with h | ⟨hg, -⟩
  · exact V5.Frame.lt_of_get hX h
  · exact hg

theorem Occurs.le (h : Occurs L X g k ev) : k ≤ (X.tr g).length := by
  rcases h with h | ⟨-, rfl, -⟩
  · exact (List.getElem?_eq_some_iff.mp h).1.le
  · exact le_rfl

theorem Occurs.noUb (hX : Consistent L kernel Assumptions.all m X) (h : Occurs L X g k ev) :
    Frame5.NoUbBefore X g k := by
  rcases h with h | ⟨-, -, nu, -⟩
  · exact Frame5.noUbBefore_of_get hX h
  · exact nu

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.DispatchRef -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

/-- A lane that has called no role has made no poll of the two loops and no final collective. -/
@[expose] def noWorkerPolls (n : Cls → Nat) :=
  n (.poll 2374) = 0 ∧ n (.poll 2462) = 0 ∧ n (.poll 2510) = 0 ∧
    n (.atPc 2550) + n (.atPc 2551) = 0

/-- **What a dispatch state knows of the counts** (`lo`, `hi` the loader's and the MMA's bounds):
in the first round nothing was polled; in a later round the role has returned, so the loader has
made every poll, the MMA warp every poll and both final collectives. -/
@[expose] def DispatchRef (warp lo hi : Nat) (d : Dispatch.D) (n : Cls → Nat) : Prop :=
  Dispatch.Allowed d ∧ Dispatch.Busy warp d ∧ (d.round = 0 → noWorkerPolls n) ∧
    (d.round ≠ 0 → (warp = 6 → n (.poll 2374) = hi - lo) ∧
      (warp = 7 → n (.poll 2462) = Mma.runCount hi ∧ n (.poll 2510) = Mma.runCount hi ∧
        n (.atPc 2550) + n (.atPc 2551) = 2))

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.FinalStep -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX
noncomputable section

private theorem early_pc {p : Nat} (h : p<2850) :
    Lib.afterFinal p=0 ∧ Lib.finalSync p=false := by
  simp [Lib.afterFinal,Lib.finalSync,show p ≠ 2850 by omega,show p ≠ 2851 by omega,
    show p ≠ 2853 by omega,show p ≠ 2854 by omega,show p ≠ 2855 by omega]

private theorem early_step {a b : Nat} (ha : a<2850) (hb : b<2850) :
    Lib.afterFinal b = Lib.afterFinal a + (Lib.finalSync a).toNat := by
  simp [(early_pc ha).1,(early_pc ha).2,(early_pc hb).1]

private theorem soft_low (s : Softmax.Site) : s.pc<2850 := by
  rcases s.pc_range with h|eq
  · omega
  · rw [eq]; decide

private abbrev softFinal {ent L g} (d : (softCode5 ent L g).D) :=
  Lib.afterFinal ((softCode5 ent L g).pc d)

private theorem soft_enter {ent L g} (s : Softmax.Control.D) :
    softFinal (V5.SiteMachine.enter (softEx ent L g)
      (fun _ : Unit => Ref.Epilogue.machine (epiEntry5 ent (g%L.block)) L g) epiExit5 s) =
      Lib.afterFinal s.site.pc := by
  obtain ⟨s,i,v⟩ := s
  cases s <;> rfl

private theorem soft_next {ent L g d ev dn} (hn : (softCode5 ent L g).next d ev = some (some dn)) :
    softFinal dn = softFinal d + (Lib.finalSync ((softCode5 ent L g).pc d)).toNat := by
  rcases d with s | ⟨_,s⟩
  · obtain ⟨sn,step,rfl⟩ := T5.branch_inl_some hn
    rw [soft_enter]
    exact early_step (soft_low s.site) (soft_low sn.site)
  · obtain ⟨sn,step,rfl⟩ := T5.branch_inr_some hn
    exact Epilogue.final_step step

abbrev dataFinal {Q L g w} (d : (dataCode5 Q L g w).D) :=
  Lib.afterFinal ((dataCode5 Q L g w).pc d)

private theorem data_enter_FinalStep {Q L g w} (s : Prologue.Control.D) :
    dataFinal (V5.SiteMachine.enter (Ref.Prologue.machine Q L g w)
      (fun e => softCode5 e L g) (dataExit5 Q L g w) s) = Lib.afterFinal s.site.pc := by
  obtain ⟨s,a,b,c,v⟩ := s
  cases s <;> rfl

theorem data_final_next {Q L g w d ev dn}
    (hn : (dataCode5 Q L g w).next d ev = some (some dn)) :
    dataFinal dn = dataFinal d + (Lib.finalSync ((dataCode5 Q L g w).pc d)).toNat := by
  rcases d with s | ⟨_,s⟩
  · obtain ⟨sn,step,rfl⟩ := T5.branch_inl_some hn
    rw [data_enter_FinalStep]
    have old := s.site.pc_range
    have new := sn.site.pc_range
    exact early_step (a := s.site.pc) (b := sn.site.pc) (by omega) (by omega)
  · obtain ⟨sn,step,rfl⟩ := T5.branch_inr_some hn
    exact soft_next step

abbrev workerFinal {Q L g w x} (d : (workerCode5 Q L g w x).D) :=
  Lib.afterFinal ((workerCode5 Q L g w x).pc d)

private theorem worker_enter {Q L g w x} (s : (dispatchHead5 Q L g w x).D) :
    workerFinal (V5.SiteMachine.enter (dispatchHead5 Q L g w x)
      (workerFrag5 Q L g w x) workerEntry s) = Lib.afterFinal s.site.pc := by
  obtain ⟨s,n⟩ := s
  cases s <;> rfl

private theorem worker_back_FinalStep {Q L g w x} (r) (s : (workerFrag5 Q L g w x r).D) :
    workerFinal (V5.SiteMachine.backEnter (dispatchHead5 Q L g w x)
      (workerFrag5 Q L g w x) workerEntry (workerBack5 Q L g w x) r s) =
      workerFinal (Q := Q) (L := L) (g := g) (w := w) (x := x) (.inr ⟨r,s⟩) := by
  cases r <;> obtain ⟨site,rest⟩ := s <;> cases site <;> rfl

theorem worker_final_next {Q L g w x d ev dn}
    (hn : (workerCode5 Q L g w x).next d ev = some (some dn)) :
    workerFinal dn = workerFinal d + (Lib.finalSync ((workerCode5 Q L g w x).pc d)).toNat := by
  rcases d with s | ⟨r,s⟩
  · change (Dispatch.next L g s ev).map _ = _ at hn
    obtain ⟨_,step,h⟩ := Option.map_eq_some_iff.mp hn
    obtain ⟨sn,rfl,h⟩ := Option.map_eq_some_iff.mp h
    subst dn
    rw [worker_enter]
    exact Dispatch.final_step step
  · change ((workerFrag5 Q L g w x r).next s ev).map _ = _ at hn
    obtain ⟨_,step,h⟩ := Option.map_eq_some_iff.mp hn
    obtain ⟨sn,rfl,h⟩ := Option.map_eq_some_iff.mp h
    subst dn
    rw [worker_back_FinalStep]
    have low (d : (workerFrag5 Q L g w x r).D) : (workerFrag5 Q L g w x r).pc d < 2850 := by
      cases r with
      | loader =>
        change d.site.pc<2850
        generalize d.site = site
        cases site <;> repeat' first | decide +kernel | (rename_i j; revert j)
      | mma =>
        change d.site.pc<2850
        generalize d.site = site
        cases site <;> repeat' first | decide +kernel | (rename_i j; revert j)
    exact early_step (low s) (low sn)

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.FollowStep -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof

noncomputable section

/-- A transition ends the lane or continues at an active site of the glue. -/
@[expose] def AdvancesIn {α : Type} (P : α → Prop) : Option (Option α) → Prop
  | none => True
  | some none => False
  | some (some d) => P d

theorem advances_map {α β : Type} {P : β → Prop} {f : α → β} {o : Option (Option α)}
    (h : o ≠ some none) (hf : ∀ d, P (f d)) : AdvancesIn P (o.map (Option.map f)) := by
  rcases o with _ | _ | d
  · trivial
  · exact (h rfl).elim
  · exact hf d

theorem advances_lift {α β : Type} {P : α → Prop} {R : β → Prop} {f : α → β}
    {o : Option (Option α)} (h : AdvancesIn P o) (hf : ∀ d, P d → R (f d)) :
    AdvancesIn R (o.map (Option.map f)) := by
  rcases o with _ | _ | d
  · trivial
  · exact h.elim
  · exact hf d h

@[expose] def WorkerActive {Q L g w x} : (workerCode5 Q L g w x).D → Prop
  | .inl d => d.site ≠ .loaderEntry ∧ d.site ≠ .mmaEntry
  | .inr ⟨.loader _,d⟩ => d.site ≠ .dispatch
  | .inr ⟨.mma _,d⟩ => d.site ≠ .dispatch

private theorem dispatch_enter {Q L g w x} (d : Dispatch.D) : WorkerActive
    (V5.SiteMachine.enter (dispatchHead5 Q L g w x) (workerFrag5 Q L g w x)
      workerEntry d) := by
  obtain ⟨s,n⟩ := d
  cases s <;> first | exact ⟨nofun,nofun⟩ | exact nofun

private theorem worker_back_FollowStep {Q L g w x} (i : Worker) (d : (workerFrag5 Q L g w x i).D) :
    WorkerActive (V5.SiteMachine.backEnter (dispatchHead5 Q L g w x)
      (workerFrag5 Q L g w x) workerEntry (workerBack5 Q L g w x) i d) := by
  unfold V5.SiteMachine.backEnter
  split
  · apply dispatch_enter
  · rename_i h
    cases i <;> simp only [workerBack5] at h <;> split at h <;>
      first | (unfold WorkerActive; assumption) | cases h

theorem worker_advances {Q L g w x} (d : (workerCode5 Q L g w x).D) (e : Event)
    (h : WorkerActive d) : AdvancesIn WorkerActive ((workerCode5 Q L g w x).next d e) := by
  rcases d with d | ⟨i,d⟩
  · exact advances_map (Dispatch.no_stop h) dispatch_enter
  · apply advances_map _ (worker_back_FollowStep i)
    cases i with
    | loader => exact Loader.no_stop h
    | mma => exact Mma.no_stop h

@[expose] def DataActive {Q L g w} : (dataCode5 Q L g w).D → Prop
  | .inl d => d.site ≠ .exit
  | .inr ⟨_,.inl d⟩ => d.site ≠ .epilogue
  | .inr ⟨_,.inr _⟩ => True

private theorem data_enter_FollowStep {Q L g w} (d : Prologue.Control.D) :
    DataActive (V5.SiteMachine.enter (Ref.Prologue.machine Q L g w) (fun e => softCode5 e L g)
      (dataExit5 Q L g w) d) := by
  by_cases h : d.site = .exit
  · rw [V5.SiteMachine.enter_some (i := dataEntry5 Q L g w d) (by simp [dataExit5,h])]
    exact nofun
  · rw [V5.SiteMachine.enter_none (by simp [dataExit5,h])]
    exact h

private def SoftActive {ent L g} : (softCode5 ent L g).D → Prop
  | .inl d => d.site ≠ .epilogue
  | .inr _ => True

private theorem soft_advances {ent L g} (d : (softCode5 ent L g).D) (e : Event)
    (h : SoftActive d) : AdvancesIn SoftActive ((softCode5 ent L g).next d e) := by
  rcases d with d | ⟨⟨⟩,d⟩
  · apply advances_map (Softmax.Control.no_stop h)
    intro d'
    by_cases hx : d'.site = .epilogue
    · rw [V5.SiteMachine.enter_some (i := ()) (by simp [epiExit5,hx])]
      trivial
    · rw [V5.SiteMachine.enter_none (by simp [epiExit5,hx])]
      exact hx
  · exact advances_map Epilogue.Control.no_stop (fun _ => trivial)

theorem data_advances {Q L g w} (d : (dataCode5 Q L g w).D) (e : Event)
    (h : DataActive d) : AdvancesIn DataActive ((dataCode5 Q L g w).next d e) := by
  rcases d with d | ⟨ent,d⟩
  · exact advances_map (Prologue.Control.no_stop h) data_enter_FollowStep
  · have hx : SoftActive d := by cases d <;> exact h
    apply advances_lift (β := (dataCode5 Q L g w).D) (soft_advances d e hx)
      (f := fun d' => .inr ⟨ent,d'⟩)
    intro t ht
    cases t <;> exact ht

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.Table -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof

@[expose] def iterCount (Q : Params) (L : Launch) (c : Nat) :=
  Lib.blocksOf Q L c

/-- The two worker loops' interpretation of the shared bounds and their successful-poll
ordinals. Dispatch can select either machine on any byte; the reference table records
which warp actually reaches each of them. -/
@[expose] def workerInv (Q : Params) (L : Launch) (g : Nat) (w : Value) (x : BitVec 64)
    (d : (workerCode5 Q L g w x).D) (n : Cls → Nat) : Prop :=
  let lo := Iface.preloadCount Q L (g / L.block)
  let hi := iterCount Q L (g / L.block)
  match d with
  | .inl s => DispatchRef (g % L.block / 32) lo hi s n
  | .inr ⟨.loader r, s⟩ => g % L.block / 32 = 6 ∧ Loader.Ref lo hi s ∧
    n (.poll 2374) = Loader.polls lo hi s ∧
    Loader.PageRef (Lib.PageAt Q ((L.ctaidOf (g / L.block)).get .z)
      ((L.ctaidOf (g / L.block)).get .x)) s ∧ r = 0
  | .inr ⟨.mma r, s⟩ => g % L.block / 32 = 7 ∧ Mma.Ref hi s ∧
    n (.poll 2462) = (Mma.polls s).1 ∧ n (.poll 2510) = (Mma.polls s).2 ∧
    n (.atPc 2550) + n (.atPc 2551) = s.site.fin ∧ r = 0

@[expose] def softCounts (n : Cls → Nat) : Softmax.Cnt :=
  ⟨n (.poll 1257),n (.poll 2239),n (.atPc 1013)⟩

@[expose] def proCounts (L : Launch) (g : Nat) (n : Cls → Nat) : Prologue.Counts :=
  let l := fun b => MbarRow.loc L g (Iface.kvReady b)
  ⟨fun p => n (.atPc p),fun p => n (.voteAt p (laneOf L g)),fun b => n (.arrivalTo (l b)),
   fun b => n (.issueTo (l b)),fun i => n (.bar i)⟩

@[expose] def tableInv (Q : Params) (L : Launch) (g : Nat) (d : (thread Q L g).D) : Prop :=
  (thread Q L g).inv d ∧ match d with
    | (.inr ⟨.inl (.dispatch w x), s⟩, n) => workerInv Q L g w x s n
    | (.inr ⟨.inl (.prologue _), .inl s⟩, n) =>
      g%L.block<128 ∧ Prologue.History Q L g s (proCounts L g n)
    | (.inr ⟨.inl (.prologue _), .inr ⟨_,.inl s⟩⟩, n) => Softmax.Ref (g%L.block) s (softCounts n)
    | (.inr ⟨.inl (.prologue _), .inr ⟨_,.inr ⟨_,s⟩⟩⟩, n) => Epilogue.Ref s (n (.poll 2565))
    | _ => True

/-- Ghost information is needed only until the lane's first fault. The count is
taken from the outer, continuously counted thread across all role handoffs. -/
@[expose] def guardedTable (Q : Params) (L : Launch) (g : Nat) (s : (thread Q L g).D) : Prop :=
  s.2 .ub = 0 → tableInv Q L g s

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.Follow -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof

@[expose] def Follow (Q : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ g, g < L.threads → ∀ k, V5.Frame.FollowedAt (thread Q L) (guardedTable Q L) X g k

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.WorkerSound -/

section

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX.V5.Core (b32)
open PTX PTX.Proof

variable {Q : Params} {L : Launch} {g : Nat} {w : Value} {x : BitVec 64} {m : Mem0}

/-- **The template of every state of the workers' machine is not undefined behaviour**, at a
concrete state of the native worker view. -/
public theorem worker_safe (hp : Pre Q L m) (hg : g < L.threads) (hw0 : w = b32 0)
    (hx : x.toNat < 8) {n : Cls → Nat} (d : (workerCode5 Q L g w x).D)
    (inv : workerInv Q L g w x d n) {t : TState} {ins : Instr}
    (hat : (workerCode5 Q L g w x).AtD d t)
    (hc : kernel.code[(workerCode5 Q L g w x).pc d]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  have hb : L.block % 32 = 0 := by rw [hp.block]
  have hr := hp.sharedRange
  unfold sharedBytes at hr
  have hhi : iterCount Q L (g / L.block) < 2 ^ 31 := by
    exact Lib.blocksOf_lt hp hg
  rcases d with dsite | ⟨i, s⟩
  · have hat' : Ref.Dispatch.AtD (workerKeep5 Q L g w x) L g x.toNat dsite t := hat
    have h463 : t.regs 463 = some w :=
      (hat'.2.2.2.2.1 463 (by decide +kernel)).trans (workerRegs5_463 (Q := Q) (L := L) (g := g))
    subst hw0
    exact Dispatch.safe_site hb hr hx hat' (fun _ => ⟨_, _, h463⟩) hc f
  · cases i with
    | loader r =>
      obtain ⟨R, hK, hat'⟩ := hat
      exact Loader.safe_site hp hg (workerKeep5_entry hK) rfl hhi inv.2.1 hat' hc f
    | mma r =>
      have hz : workerRegs5 Q L g w x 463 = some (b32 0) := by
        rw [workerRegs5_463, hw0]
      exact Mma.safe_site hp hg hz workerRegs5_464 hat hc f

/-- **The workers' machine dies only on the exit**, at a concrete state of the native worker
view. -/
public theorem worker_live (hp : Pre Q L m) (hg : g < L.threads)
    (warp : 4 ≤ g % L.block / 32 ∧ g % L.block / 32 < 8) (initial : Bool)
    {n : Cls → Nat} (d : (workerCode5 Q L g w x).D) (inv : workerInv Q L g w x d n)
    {t : TState} {ins : Instr} {o : Option TState} {v : Event}
    (hat : (workerCode5 Q L g w x).AtD d t)
    (hc : kernel.code[(workerCode5 Q L g w x).pc d]? = some ins)
    (hf : Fires ((workerCode5 Q L g w x).pc d) (eventTmpl Assumptions.all L g t ins.op) v o)
    (hu : ∀ f, v.kind ≠ .ub f)
    (words : ∀ r, d = .inl r → r.site = .read → ∀ ac bs, v.kind = .rd ac bs →
      bs = [(b32 (if initial then 16777730 else 50529027)).toBytes[g % L.block / 32 - 4]?])
    (loads : ∀ r s, d = .inr ⟨.loader r, s⟩ →
      (s.site = .first ∨ s.site = .second ∨ ∃ u, s.site = .page u) →
      ∀ ac bs, v.kind = .rd ac bs → ∃ x, rebuild 3 bs = .ok x)
    (count : ∀ r s, d = .inr ⟨.mma r, s⟩ → s.site = .ldNum →
      ∀ ac bs, v.kind = .rd ac bs → ∃ x, rebuild 3 bs = .ok x)
    (hn : (workerCode5 Q L g w x).next d v = none) : v.kind = .exit := by
  have hhi : iterCount Q L (g / L.block) < 2 ^ 31 := by
    exact Lib.blocksOf_lt hp hg
  rcases d with dsite | ⟨i, s⟩
  · exact Dispatch.live_site warp.1 warp.2 initial hu hc hf (words dsite rfl)
      (Option.map_eq_none_iff.mp hn)
  · cases i with
    | loader r =>
      obtain ⟨R, -, hat'⟩ := hat
      exact absurd (Option.map_eq_none_iff.mp hn)
        (Loader.live_site hp hg rfl hhi inv.2.1 hat' hc hf hu (loads r s rfl))
    | mma r =>
      exact absurd (Option.map_eq_none_iff.mp hn) (Mma.live_site hp hat hc hf hu (count r s rfl))

end PTX.Kernels.InklingRelDecode.Proof

end

/-! ## Common.Staged.Early -/

section

public section

/-! # The first stage of the following: every thread up to its second barrier

No state of the startup before its second barrier stops on what an event returned
(`Startup.succ`: the base word's load records whatever value it returns and dies where the bytes
rebuild to no value). So, with no source and no fact about another
thread, every launched thread stands where its count of barrier-0 events says (`early`): while
no undefined behaviour has happened, its machine is

* dead, or
* at the allocation, its store or the first barrier, with no barrier-0 event before it,
* at the base word's load or the second barrier, with one,
* or anywhere else (or not followed any more) with at least two.

`early_at` reads this at an event whose thread has made at most one barrier-0 event before it:
the event is fired from a startup state of the first two kinds, with the startup's shape. This is
what `BaseRead` needs of the other threads (their writes before their second barrier, the sources
of barrier 0's first two instances, no exit before them), and it does not depend on `BaseRead`. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof
open PTX.Kernels.InklingRelDecode

noncomputable section

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- The ledger's class of barrier-0 events is `Execution.isBarId 0`. -/
theorem cls_bar0 : cls (.bar 0) = Execution.isBarId 0 := by
  funext e
  obtain ⟨pc, k⟩ := e
  cases k <;> rfl

/-- Where a state stands, by the barrier-0 count `c` of its ledger. -/
@[expose] def EarlyPos : (thread Q L g).D → Prop
  | (.inl s, n) =>
    match s.site with
    | .alloc | .allocWr | .bar0 => n (.bar 0) = 0
    | .ld0 | .bar1 => n (.bar 0) = 1
    | _ => 2 ≤ n (.bar 0)
  | (.inr _, n) => 2 ≤ n (.bar 0)

/-- The startup's step from a state, through the branch and the ledger. -/
theorem next_start {s : Startup.D} {n : Cls → Nat} {e : Event} :
    (thread Q L g).next (.inl s, n) e = (Startup.succ L g s e).map (Option.map fun s' =>
      (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
        (T5.gatedExit Startup.enterOf (sel L g)) s', V5.SiteMachine.bump cls n e)) := by
  show Option.map _ (Option.map _ (Startup.succ L g s e)) = _
  rcases Startup.succ L g s e with _ | _ | s' <;> rfl

/-- A startup state that is no exit enters itself. -/
theorem enter_inl {s' : Startup.D} (hx : Startup.enterOf s' = none) :
    V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s' = .inl s' :=
  V5.SiteMachine.enter_none (T5.gatedExit_none.mpr hx)

/-- A startup state that is no exit enters itself (register-table glue). -/
theorem enter_inlF {s' : Startup.D} (hx : Startup.enterOf s' = none) :
    V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s' = .inl s' := by
  simp [V5.SiteMachine.enter, T5.gatedExit, hx]

/-- A role state steps to a role state. -/
theorem next_role {x} {n : Cls → Nat} {e : Event} {σ' : (thread Q L g).D}
    (h : (thread Q L g).next (.inr x, n) e = some (some σ')) :
    (∃ y, σ'.1 = .inr y) ∧ σ'.2 = V5.SiteMachine.bump cls n e := by
  obtain ⟨i, d⟩ := x
  rcases h' : (fragV Q L g i).next d e with _ | _ | d'
  all_goals simp [h'] at h
  subst h
  exact ⟨⟨_, rfl⟩, rfl⟩

theorem bump_bar0 (n : Cls → Nat) (e : Event) :
    V5.SiteMachine.bump cls n e (.bar 0) = n (.bar 0) + if Execution.isBarId 0 e then 1 else 0 := by
  simp only [V5.SiteMachine.bump, cls_bar0]

/-- A startup step into a state that is no exit. -/
theorem to_state {s s' : Startup.D} {n : Cls → Nat} {e : Event}
    (hsu : Startup.succ L g s e = some (some s')) (hx : Startup.enterOf s' = none) :
    (thread Q L g).next (.inl s, n) e = some (some (.inl s', V5.SiteMachine.bump cls n e)) := by
  rw [next_start, hsu]
  show some (some (_, _)) = _
  rw [enter_inl hx]

/-- **A startup step keeps the position**, for an event of the startup's shape. -/
theorem start_pos {s : Startup.D} {n : Cls → Nat} {e : Event} (hev : Startup.Ev L g s e)
    (hP : EarlyPos (Q := Q) (L := L) (g := g) (.inl s, n)) :
    (thread Q L g).next (.inl s, n) e = none ∨
      ((thread Q L g).next (.inl s, n) e = some none ∧
        2 ≤ n (.bar 0) + if Execution.isBarId 0 e then 1 else 0) ∨
      ∃ σ, (thread Q L g).next (.inl s, n) e = some (some σ) ∧ EarlyPos σ := by
  obtain ⟨site, tm, x, bw⟩ := s
  cases site with
  | alloc =>
    have hP' : n (.bar 0) = 0 := hP
    simp only [Startup.Ev] at hev
    subst hev
    by_cases hl : laneOf L g = 0
    · exact .inr (.inr ⟨_, to_state (s' := ⟨.allocWr, tm, x, bw⟩) (by simp [Startup.succ, hl]) rfl,
        by show _ = 0; rw [bump_bar0]; simp [Execution.isBarId, hP']⟩)
    · exact .inr (.inr ⟨_, to_state (s' := ⟨.bar0, tm, x, bw⟩) (by simp [Startup.succ, hl]) rfl,
        by show _ = 0; rw [bump_bar0]; simp [Execution.isBarId, hP']⟩)
  | allocWr =>
    have hP' : n (.bar 0) = 0 := hP
    simp only [Startup.Ev] at hev
    obtain ⟨col, -, rfl⟩ := hev
    exact .inr (.inr ⟨_, to_state (s' := ⟨.bar0, tm, x, bw⟩) (by simp [Startup.succ]) rfl,
      by show _ = 0; rw [bump_bar0]; simp [Execution.isBarId, hP']⟩)
  | bar0 =>
    have hP' : n (.bar 0) = 0 := hP
    simp only [Startup.Ev] at hev
    subst hev
    exact .inr (.inr ⟨_, to_state (s' := ⟨.ld0, tm, x, bw⟩) (by simp [Startup.succ]) rfl,
      by show _ = 1; rw [bump_bar0]; simp [Execution.isBarId, hP']⟩)
  | ld0 =>
    have hP' : n (.bar 0) = 1 := hP
    simp only [Startup.Ev] at hev
    obtain ⟨ac, bs, rfl, -⟩ := hev
    cases hr : rebuild 3 bs with
    | error f => exact .inl (by rw [next_start]; simp [Startup.succ, hr])
    | ok v =>
      cases hw : Startup.word32 v with
      | none => exact .inr (.inr ⟨_,
          to_state (s' := ⟨.bar1, 0, x, v⟩) (by simp [Startup.succ, hr, hw]) rfl,
          by show _ = 1; rw [bump_bar0]; simp [Execution.isBarId, hP']⟩)
      | some w => exact .inr (.inr ⟨_,
          to_state (s' := ⟨.bar1, w, x, v⟩) (by simp [Startup.succ, hr, hw]) rfl,
          by show _ = 1; rw [bump_bar0]; simp [Execution.isBarId, hP']⟩)
  | bar1 =>
    have hP' : n (.bar 0) = 1 := hP
    simp only [Startup.Ev] at hev
    subst hev
    by_cases hl : g % L.block < 32
    · exact .inr (.inr ⟨_, to_state (s' := ⟨.relinq, tm, x, bw⟩) (by simp [Startup.succ, hl]) rfl,
        by show 2 ≤ _; rw [bump_bar0]; simp [Execution.isBarId, hP']⟩)
    · exact .inr (.inr ⟨_, to_state (s' := ⟨.shfl, tm, x, bw⟩) (by simp [Startup.succ, hl]) rfl,
        by show 2 ≤ _; rw [bump_bar0]; simp [Execution.isBarId, hP']⟩)
  | relinq =>
    have hP' : 2 ≤ n (.bar 0) := hP
    exact .inr (.inr ⟨_, to_state (s' := ⟨.shfl, tm, x, bw⟩) (by simp [Startup.succ]) rfl,
      by show 2 ≤ _; rw [bump_bar0]; omega⟩)
  | shfl =>
    have hP' : 2 ≤ n (.bar 0) := hP
    rcases hsu : Startup.succ L g ⟨.shfl, tm, x, bw⟩ e with _ | _ | s'
    · exact .inl (by rw [next_start, hsu]; rfl)
    · exact .inr (.inl ⟨by rw [next_start, hsu]; rfl, by omega⟩)
    · refine .inr (.inr ⟨_, by rw [next_start, hsu]; rfl, ?_⟩)
      simp only [V5.SiteMachine.enter]
      split
      · show 2 ≤ V5.SiteMachine.bump cls n e (.bar 0); rw [bump_bar0]; omega
      · rename_i hx
        have hs' : ∃ r, s'.site = .enter r := by
          simp only [Startup.succ] at hsu
          split at hsu <;> (try split at hsu) <;> simp only [Option.some.injEq,
            reduceCtorEq] at hsu
          subst hsu
          exact ⟨_, rfl⟩
        obtain ⟨r, hr⟩ := hs'
        simp [T5.gatedExit, Startup.enterOf, hr] at hx
  | enter r => exact .inl (by rw [next_start]; simp [Startup.succ])

/-- **Where a thread stands before its `k`-th event**, while no undefined behaviour has
happened. -/
theorem early (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) :
    ∀ k, (∀ j < k, ∀ pc f, X.get (g, j) ≠ some ⟨pc, .ub f⟩) →
      V5.Frame.stateAt (thread Q L) X g k = none ∨
        (V5.Frame.stateAt (thread Q L) X g k = some none ∧ 2 ≤ c0 X g k) ∨
        ∃ σ, V5.Frame.stateAt (thread Q L) X g k = some (some σ) ∧ EarlyPos σ := by
  intro k
  induction k with
  | zero =>
    intro _
    refine .inr (.inr ⟨_, V5.Frame.stateAt_zero, ?_⟩)
    show EarlyPos (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) (Startup.init L g), fun _ => 0)
    rw [enter_inl enterOf_init]
    unfold Startup.init
    split <;> rfl
  | succ k ih =>
    intro hnu
    have ih' := ih fun j hj => hnu j (by omega)
    by_cases hk : (X.tr g).length ≤ k
    · have h1 := V5.Frame.stateAt_of_le (C := thread Q L) (X := X) (g := g) hk
      have h2 := V5.Frame.stateAt_of_le (C := thread Q L) (X := X) (g := g)
        (show (X.tr g).length ≤ k + 1 by omega)
      have hc : c0 X g (k + 1) = c0 X g k := by
        unfold c0
        rw [List.take_of_length_le hk, List.take_of_length_le (by omega)]
      rw [h2, ← h1, hc]
      exact ih'
    obtain ⟨e, he⟩ : ∃ e, (X.tr g)[k]? = some e :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hnu' : ∀ f, e.kind ≠ .ub f := fun f hf => by
      obtain ⟨pc, kd⟩ := e
      simp only at hf
      subst hf
      exact hnu k (by omega) pc f he
    have hs := V5.Frame.stateAt_succ (C := thread Q L) (X := X) (g := g) he
    have hc := c0_succ he
    rcases ih' with h0 | ⟨h0, h2⟩ | ⟨σ, hσ, hP⟩
    · left; rw [hs, h0]; rfl
    · right; left
      rw [hs, h0]
      exact ⟨rfl, by omega⟩
    · rw [hs, hσ]
      have hcn : σ.2 (.bar 0) = c0 X g k := by
        have := fcount hσ (.bar 0)
        rw [this, cls_bar0]
      obtain ⟨x, n⟩ := σ
      simp only at hcn
      simp only [Option.bind_some]
      change (thread Q L g).next (x, n) e = none ∨
        ((thread Q L g).next (x, n) e = some none ∧ 2 ≤ c0 X g (k + 1)) ∨
        ∃ σ, (thread Q L g).next (x, n) e = some (some σ) ∧ EarlyPos σ
      rcases x with s | y
      · -- a startup state
        have hst := start_pos (Q := Q) (hP := hP) (start_ev hp hX he hσ hnu')
        rcases hst with h | ⟨h, h2⟩ | h
        · exact .inl h
        · refine .inr (.inl ⟨h, ?_⟩)
          rw [hc, ← hcn]; exact h2
        · exact .inr (.inr h)
      · -- a role state
        have hP' : 2 ≤ n (.bar 0) := hP
        rcases h : (thread Q L g).next (.inr y, n) e with _ | _ | σ'
        · exact .inl rfl
        · exact .inr (.inl ⟨rfl, by rw [hc, ← hcn]; split <;> omega⟩)
        · obtain ⟨⟨y', hy⟩, hn⟩ := next_role h
          refine .inr (.inr ⟨σ', rfl, ?_⟩)
          obtain ⟨x', n'⟩ := σ'
          simp only at hy hn
          subst hy hn
          show 2 ≤ _
          rw [bump_bar0]
          omega

/-- No undefined behaviour before a thread's event. -/
theorem noUb_before (hX : Consistent L kernel Assumptions.all m X) {k : Nat} {e : Event}
    (he : X.get (g, k) = some e) :
    ∀ j < k, ∀ pc f, X.get (g, j) ≠ some ⟨pc, .ub f⟩ := by
  intro j hj pc f hf
  have := Frame5.ub_last hX hf he
  omega

/-- **An event of a thread with at most one barrier-0 event before it is fired from a startup
state before the second barrier, with the startup's shape**, when it is no undefined
behaviour. -/
theorem early_at (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) {k : Nat}
    {e : Event} (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) (hc : c0 X g k ≤ 1) :
    ∃ s n, V5.Frame.stateAt (thread Q L) X g k = some (some (.inl s, n)) ∧
      (s.site = .alloc ∨ s.site = .allocWr ∨ s.site = .bar0 ∨ s.site = .ld0 ∨
        s.site = .bar1) ∧ n (.bar 0) = c0 X g k ∧ Startup.Ev L g s e := by
  rcases early hp hX k (noUb_before hX he) with h0 | ⟨h0, h2⟩ | ⟨σ, hσ, hP⟩
  · rcases Frame5.firedU (fun g hg => thread_sound hp hg) hX he with ⟨σ, o, hσ', -⟩ |
      ⟨-, pc, f, hf⟩
    · rw [h0] at hσ'; cases hσ'
    · exact absurd (by rw [hf]) (hu f)
  · omega
  · have hcn : σ.2 (.bar 0) = c0 X g k := by
      rw [fcount hσ (.bar 0), cls_bar0]
    obtain ⟨x, n⟩ := σ
    simp only at hcn
    rcases x with s | y
    · obtain ⟨site, tm, x, bw⟩ := s
      refine ⟨⟨site, tm, x, bw⟩, n, hσ, ?_, hcn, start_ev hp hX he hσ hu⟩
      cases site <;> simp only [EarlyPos] at hP <;> simp <;> omega
    · simp only [EarlyPos] at hP
      omega

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.ValueMachine5 -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX.V5.Core (Stops)
open PTX PTX.V5

noncomputable section

/-- The bias inputs handed to the softmax by the prologue. -/
structure SoftEntryValues (e : Softmax.Control.Entry) (R : Nat → Option Value) : Prop where
  prior : R 482 = some e.prior
  quotient : R 484 = some (.bits 32 (Ref.Prologue.div128 (Ref.Prologue.word e.prior)))
  blocks : R 483 = some (.bits 32 (Ref.Prologue.shru
    (Ref.Prologue.positive (Ref.Prologue.addi (Ref.Prologue.word e.prior) (-1023))) 7))
  zeroHalf : R 199 = some (.bits 16 0)

private def softEntryRegCheck (ins : Instr) (pc : Nat) : Bool :=
  if (574 ≤ pc ∧ pc < 2332) ∨ (2560 ≤ pc ∧ pc < 2566) then
    (Ref.Softmax.writesOf ins.op).all fun r => !([482, 484, 483, 199].contains r)
  else true

private theorem softEntryReg_keep {r : Nat} (hr : r ∈ [482, 484, 483, 199]) :
    r ∉ Ref.Softmax.softmaxWrites := by
  intro hw
  obtain ⟨pc, hpc, hm⟩ := List.mem_flatMap.mp hw
  have hzone : (574 ≤ pc ∧ pc < 2332) ∨ (2560 ≤ pc ∧ pc < 2566) := by
    simpa [Ref.Softmax.regionPcs, List.mem_range'_1] using hpc
  cases hc : kernel.code[pc]? with
  | none => simp [Ref.Softmax.instrAt, hc, Ref.Softmax.writesOf, Proof.writesRegs] at hm
  | some ins =>
    have cert : (kernel.code.zipIdx.all fun p => softEntryRegCheck p.1 p.2) = true := by
      decide +kernel
    have hin : (ins, pc) ∈ kernel.code.zipIdx := by
      apply List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mpr
      exact ⟨Nat.zero_le _, by simpa using hc⟩
    have hcheck := List.all_eq_true.mp cert (ins, pc) hin
    simp only [softEntryRegCheck, hzone, ↓reduceIte] at hcheck
    simp only [Ref.Softmax.instrAt, hc, Option.getD_some] at hm
    have hno := List.all_eq_true.mp hcheck r hm
    simp [hr] at hno

private theorem softEntryValues_frame {e : Softmax.Control.Entry} {R : Nat → Option Value}
    {t : TState} (hf : Ref.Softmax.Frame R t) :
    SoftEntryValues e t.regs ↔ SoftEntryValues e R := by
  have keep : ∀ r ∈ [482, 484, 483, 199], t.regs r = R r :=
    fun r h => hf r (softEntryReg_keep h)
  constructor <;> intro h <;> constructor
  · exact (keep 482 (by simp)).symm.trans h.prior
  · exact (keep 484 (by simp)).symm.trans h.quotient
  · exact (keep 483 (by simp)).symm.trans h.blocks
  · exact (keep 199 (by simp)).symm.trans h.zeroHalf
  · exact (keep 482 (by simp)).trans h.prior
  · exact (keep 484 (by simp)).trans h.quotient
  · exact (keep 483 (by simp)).trans h.blocks
  · exact (keep 199 (by simp)).trans h.zeroHalf

/-- The facts of a softmax value state but the first window's snapshot: the register file at
the prologue hand-off hidden. -/
@[expose] def SoftValAt0 (e : Softmax.Control.Entry) (L : Launch) (g : Nat)
    (d : Softmax.Data.D) (t : TState) : Prop :=
  ∃ R, SoftIn e L g R ∧ SoftEntryValues e R ∧
    (Ref.SoftmaxVals.machine e L g R).AtD d t ∧ Ref.SoftmaxVals.ScorePairs d t.regs ∧
    Ref.SoftmaxVals.SumAt d t.regs ∧ Ref.SoftmaxVals.WordsAt d t.regs ∧
    Ref.SoftmaxVals.DerAt e L g d t.regs ∧ Ref.SoftmaxVals.BlkAt e d t.regs ∧
    Ref.SoftmaxVals.AdrAt e L g d t.regs

/-- **The first window's snapshot**: a state at the shuffle of pc 1838 is a local run from the
event of the wait of the score load (pc 1298) of a value state with its facts. -/
@[expose] def W1At (e : Softmax.Control.Entry) (L : Launch) (g : Nat) (d : Softmax.Data.D)
    (t : TState) : Prop :=
  d.c.site = .shfl5 → ∃ (d0 : Softmax.Data.D) (s : TState) (ev : Event) (u : TState)
    (ins : Instr), d0.c.site = .waitLd ∧ SoftValAt0 e L g d0 s ∧ kernel.code[1298]? = some ins ∧
    Fires 1298 (eventTmpl Assumptions.all L g s ins.op) ev (some u) ∧
    Softmax.Data.succ e L g d0 ev = some (some d) ∧
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t

/-- A state that stops without undefined behaviour. -/
@[expose] def RunStop (L : Launch) (g : Nat) (t : TState) : Prop :=
  Stops kernel Assumptions.all L g t ∧ ∀ f, out kernel Assumptions.all L g t ≠ .ev (.ub f)

/-- **The exponent window's snapshot**: a state at the shuffle of pc 2234 is a local run from
the event of the shuffle of pc 1838 of a value state with its facts and its first window's
snapshot. -/
@[expose] def XWin (e : Softmax.Control.Entry) (L : Launch) (g : Nat) (d1 : Softmax.Data.D)
    (t1 : TState) : Prop :=
  ∃ (d0 : Softmax.Data.D) (s : TState) (ev : Event) (u : TState) (ins : Instr),
    d0.c.site = .shfl5 ∧ SoftValAt0 e L g d0 s ∧ W1At e L g d0 s ∧
    kernel.code[1838]? = some ins ∧
    Fires 1838 (eventTmpl Assumptions.all L g s ins.op) ev (some u) ∧
    Softmax.Data.succ e L g d0 ev = some (some d1) ∧
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t1

/-- **A state of the round**: a window's snapshot whose input words are the state's and whose
exponentials the state holds; the snapshot is the state itself or stops cleanly. -/
@[expose] def XRound (e : Softmax.Control.Entry) (L : Launch) (g : Nat) (d : Softmax.Data.D)
    (t : TState) : Prop :=
  ∃ (d1 : Softmax.Data.D) (t1 : TState), XWin e L g d1 t1 ∧
    Softmax.Data.xKey d = Softmax.Data.xKey d1 ∧
    (∀ r ∈ Softmax.Data.xKeys5, t.regs r = t1.regs r) ∧
    ((d.c.site = .shfl6 ∧ t1 = t) ∨ RunStop L g t1)

/-- **The pack's snapshot**: a state at the barrier of pc 999 is a local run from the event of
a state of the round with its facts. -/
@[expose] def XBar (e : Softmax.Control.Entry) (L : Launch) (g : Nat) (d : Softmax.Data.D)
    (t : TState) : Prop :=
  ∃ (dr : Softmax.Data.D) (tr : TState) (ev : Event) (u : TState) (ins : Instr),
    Softmax.Data.inRound dr.c.site = true ∧ SoftValAt0 e L g dr tr ∧ XRound e L g dr tr ∧
    kernel.code[Ref.Softmax.Site.pc dr.c.site]? = some ins ∧
    Fires (Ref.Softmax.Site.pc dr.c.site) (eventTmpl Assumptions.all L g tr ins.op) ev (some u) ∧
    Softmax.Data.succ e L g dr ev = some (some d) ∧
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t

/-- A state that is a local run from the event of a value state `d0` with the facts `P`. -/
@[expose] def PrevRun (P : Softmax.Data.D → TState → Prop) (e : Softmax.Control.Entry)
    (L : Launch) (g : Nat) (d : Softmax.Data.D) (t : TState) : Prop :=
  ∃ (d0 : Softmax.Data.D) (s : TState) (ev : Event) (u : TState) (ins : Instr), P d0 s ∧
    kernel.code[Ref.Softmax.Site.pc d0.c.site]? = some ins ∧
    Fires (Ref.Softmax.Site.pc d0.c.site) (eventTmpl Assumptions.all L g s ins.op) ev (some u) ∧
    Softmax.Data.succ e L g d0 ev = some (some d) ∧
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t

/-- The sites after a reduction shuffle or the scratch load, whose words the event carried. -/
@[expose] def heldSite : Softmax.Site → Bool
  | .shfl8 | .shfl9 | .shfl10 | .store10 | .shfl11 => true
  | _ => false

/-- **The reduction's snapshots**: a state after a reduction shuffle or the scratch load is a
local run from the event of its predecessor, and the second decision shuffle's predecessor has
its own snapshot. -/
@[expose] def HeldAt (e : Softmax.Control.Entry) (L : Launch) (g : Nat) (d : Softmax.Data.D)
    (t : TState) : Prop :=
  (heldSite d.c.site = true → PrevRun (SoftValAt0 e L g) e L g d t) ∧
  (d.c.site = .shfl12 → PrevRun (fun d0 s => SoftValAt0 e L g d0 s ∧
    (heldSite d0.c.site = true → PrevRun (SoftValAt0 e L g) e L g d0 s)) e L g d t)

/-- **The exponent window's and the pack's snapshots** at the sites of the round, the barrier of
pc 999 and the store of pc 1009 (a local run from the barrier's event), and the reduction's. -/
@[expose] def XAt (e : Softmax.Control.Entry) (L : Launch) (g : Nat) (d : Softmax.Data.D)
    (t : TState) : Prop :=
  (Softmax.Data.inRound d.c.site = true → XRound e L g d t) ∧
  (d.c.site = .bar20 → XBar e L g d t) ∧
  (d.c.site = .tmemSt → ∃ (d2 : Softmax.Data.D) (t2 : TState) (ev : Event) (u : TState)
    (ins : Instr), d2.c.site = .bar20 ∧ SoftValAt0 e L g d2 t2 ∧ XBar e L g d2 t2 ∧
    kernel.code[999]? = some ins ∧
    Fires 999 (eventTmpl Assumptions.all L g t2 ins.op) ev (some u) ∧
    Softmax.Data.succ e L g d2 ev = some (some d) ∧
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t) ∧
  HeldAt e L g d t

/-- The softmax value machine with the register file at the prologue hand-off hidden. -/
@[expose, reducible] def softValEx (e : Softmax.Control.Entry) (L : Launch) (g : Nat) :
    SiteMachine .deferred kernel Assumptions.all L g where
  D := Softmax.Data.D
  init := {}
  pc d := (softEx e L g).pc d.c
  sub d := (softEx e L g).sub d.c
  acc d := (softEx e L g).acc d.c
  AtD d t := SoftValAt0 e L g d t ∧ W1At e L g d t ∧ XAt e L g d t
  atD_pc h := by
    obtain ⟨⟨_, _, _, h, -⟩, -⟩ := h
    exact Ref.Softmax.atD_pc h.1
  atD_fault h := by
    obtain ⟨⟨_, _, _, h, -⟩, -⟩ := h
    exact Ref.Softmax.atD_fault h.1
  guardOk d := (softEx e L g).guardOk d.c
  guardOk_sound h hg := by
    obtain ⟨⟨_, _, _, h, -⟩, -⟩ := h
    exact Ref.Softmax.guardOk_sound h.1 hg
  inv d := (softEx e L g).inv d.c
  next := Softmax.Data.succ e L g

theorem softVal_dataAt {e : Softmax.Control.Entry} {L : Launch} {g : Nat}
    {d : Softmax.Data.D} {t : TState} (h : (softValEx e L g).AtD d t) :
    Ref.SoftmaxVals.DataAt L d t := by
  obtain ⟨⟨_, _, _, ⟨_, hdata⟩, -⟩, -⟩ := h
  exact hdata

theorem softVal_entryValues {e : Softmax.Control.Entry} {L : Launch} {g : Nat}
    {d : Softmax.Data.D} {t : TState} (h : (softValEx e L g).AtD d t) :
    SoftEntryValues e t.regs := by
  obtain ⟨⟨_, _, hR, ⟨ha, _⟩, -⟩, -⟩ := h
  exact (softEntryValues_frame ha.2.2.2.2.1).mpr hR

theorem softVal_words {e : Softmax.Control.Entry} {L : Launch} {g : Nat}
    {d : Softmax.Data.D} {t : TState} (h : (softValEx e L g).AtD d t) :
    Ref.SoftmaxVals.WordsAt d t.regs := by
  obtain ⟨⟨_, _, _, _, _, _, hw, _⟩, -⟩ := h
  exact hw

theorem softVal_sum {e : Softmax.Control.Entry} {L : Launch} {g : Nat}
    {d : Softmax.Data.D} {t : TState} (h : (softValEx e L g).AtD d t) :
    Ref.SoftmaxVals.SumAt d t.regs := by
  obtain ⟨⟨_, _, _, _, _, hs, _⟩, -⟩ := h
  exact hs

theorem softVal_der {e : Softmax.Control.Entry} {L : Launch} {g : Nat}
    {d : Softmax.Data.D} {t : TState} (h : (softValEx e L g).AtD d t) :
    Ref.SoftmaxVals.DerAt e L g d t.regs := by
  obtain ⟨⟨_, _, _, _, _, _, _, hd, -⟩, -⟩ := h
  exact hd

theorem softVal_adr {e : Softmax.Control.Entry} {L : Launch} {g : Nat}
    {d : Softmax.Data.D} {t : TState} (h : (softValEx e L g).AtD d t) :
    ∀ a ∈ Ref.SoftmaxVals.adAt (Ref.Softmax.Site.pc d.c.site), a.holds e L g t.regs := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, hd⟩, -⟩ := h
  exact hd

theorem softVal_blk {e : Softmax.Control.Entry} {L : Launch} {g : Nat}
    {d : Softmax.Data.D} {t : TState} (h : (softValEx e L g).AtD d t) :
    ∀ a ∈ Ref.SoftmaxVals.bkAt (Ref.Softmax.Site.pc d.c.site), a.holds e t.regs := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, hb, _⟩, -⟩ := h
  exact hb

theorem softVal_at0 {e : Softmax.Control.Entry} {L : Launch} {g : Nat}
    {d : Softmax.Data.D} {t : TState} (h : (softValEx e L g).AtD d t) : SoftValAt0 e L g d t :=
  h.1

theorem softValAt0_entryValues {e : Softmax.Control.Entry} {L : Launch} {g : Nat}
    {d : Softmax.Data.D} {t : TState} (h : SoftValAt0 e L g d t) : SoftEntryValues e t.regs := by
  obtain ⟨_, _, hR, ⟨ha, _⟩, -⟩ := h
  exact (softEntryValues_frame ha.2.2.2.2.1).mpr hR

/-- The round's key column at the wait of the score load. -/
theorem softValAt0_1912 {e : Softmax.Control.Entry} {L : Launch} {g : Nat}
    {d : Softmax.Data.D} {t : TState} (hs : d.c.site = .waitLd) (h : SoftValAt0 e L g d t) :
    t.regs 1912 = some (Ref.Softmax.u32 ((e.split + d.c.i * e.splits) * 128)) := by
  obtain ⟨_, _, _, ⟨hA, _⟩, _, _, _, _, hB, -⟩ := h
  have hC := hA.2.2.2.2.2.1
  simp only [Ref.Softmax.Ctl, hs] at hC
  obtain ⟨-, ⟨-, -, -, hN, -, -⟩, -, -⟩ := hC
  rw [show Ref.Softmax.rN = 1913 by kernel_rfl] at hN
  exact Ref.SoftmaxVals.blk_waitLd hs hB hN

theorem softVal_w1 {e : Softmax.Control.Entry} {L : Launch} {g : Nat}
    {d : Softmax.Data.D} {t : TState} (h : (softValEx e L g).AtD d t) : W1At e L g d t :=
  h.2.1

theorem softVal_x {e : Softmax.Control.Entry} {L : Launch} {g : Nat}
    {d : Softmax.Data.D} {t : TState} (h : (softValEx e L g).AtD d t) : XAt e L g d t :=
  h.2.2

theorem softVal_plain {e : Softmax.Control.Entry} {L : Launch} {g : Nat}
    {d : Softmax.Data.D} {t : TState} (h : (softValEx e L g).AtD d t) :
    t.sub = 0 ∧ t.acc = [] ∧ t.fault = none := by
  obtain ⟨⟨_, _, _, ⟨ha, _⟩, _⟩, -⟩ := h
  exact ⟨ha.2.1, ha.2.2.1, ha.2.2.2.1⟩

/-- The softmax value machine followed by the epilogue. -/
@[expose, reducible] def softValCode5 (e : Softmax.Control.Entry) (L : Launch) (g : Nat) :
    SiteMachine .deferred kernel Assumptions.all L g :=
  SiteMachine.branch (softValEx e L g)
    (fun _ : Unit => Ref.Epilogue.machine (epiEntry5 e (g % L.block)) L g)
    (fun d => epiExit5 d.c)

/-- The native V5 data-role value machine. -/
@[expose, reducible] def dataValCode5 (Q : Params) (L : Launch) (g : Nat) (w : Value) :
    SiteMachine .deferred kernel Assumptions.all L g :=
  SiteMachine.branch (Ref.PrologueVals.machine Q L g w) (fun e => softValCode5 e L g)
    (fun d => dataExit5 Q L g w d.c)

variable {Q : Params} {L : Launch} {g : Nat} {w : Value} {m : Mem0}

/-- The first window's snapshot after a step: the wait of the score load establishes it. -/
theorem w1At_step {e : Softmax.Control.Entry} {d d' : Softmax.Data.D} {t u t' : TState}
    {ev : Event} {ins : Instr} (hat : SoftValAt0 e L g d t)
    (hc : kernel.code[(softValEx e L g).pc d]? = some ins)
    (hf : Fires ((softValEx e L g).pc d) (eventTmpl Assumptions.all L g t ins.op) ev (some u))
    (hn : Softmax.Data.succ e L g d ev = some (some d'))
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t') : W1At e L g d' t' := by
  intro h5
  obtain ⟨c', hnc, rfl⟩ := Ref.SoftmaxVals.succ_inv hn
  have hs : d.c.site = .waitLd := Ref.SoftmaxVals.next_shfl5 hnc h5
  have hpc : (softValEx e L g).pc d = 1298 := by
    show Ref.Softmax.Site.pc d.c.site = 1298
    rw [hs]
    rfl
  rw [hpc] at hc hf
  exact ⟨d, t, ev, u, ins, hs, hat, hc, hf, hn, hr⟩

/-- The exponent window's and the pack's snapshots after a step. -/
theorem xAt_step {e : Softmax.Control.Entry} {R0 : Nat → Option Value} {d d' : Softmax.Data.D}
    {t u t' : TState} {ev : Event} {ins : Instr} (hat : SoftValAt0 e L g d t)
    (hw : W1At e L g d t) (hx : XAt e L g d t)
    (hc : kernel.code[(softValEx e L g).pc d]? = some ins)
    (hf : Fires ((softValEx e L g).pc d) (eventTmpl Assumptions.all L g t ins.op) ev (some u))
    (hn : Softmax.Data.succ e L g d ev = some (some d'))
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t')
    (ha' : Ref.Softmax.AtD e L g R0 d'.c t') : XAt e L g d' t' := by
  obtain ⟨c', hnc, rfl⟩ := Ref.SoftmaxVals.succ_inv hn
  have hp := Ref.SoftmaxVals.next_xPred hnc
  simp only [Ref.SoftmaxVals.xPred, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at hp
  obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp
  change kernel.code[Ref.Softmax.Site.pc d.c.site]? = some ins at hc
  change Fires (Ref.Softmax.Site.pc d.c.site) _ ev (some u) at hf
  obtain ⟨R, -, -, ⟨⟨hpc, -, -, hft, -⟩, -⟩, -⟩ := id hat
  refine ⟨fun hr' => ?_, fun hb => ?_, fun hm => ?_, ?_⟩
  · rcases hp1 with (h | h) | h
    · simp [hr'] at h
    · have hpc' : Ref.Softmax.Site.pc d.c.site = 1838 := by rw [h]; rfl
      rw [hpc'] at hc hf
      refine ⟨_, t', ⟨d, t, ev, u, ins, h, hat, hw, hc, hf, hn, hr⟩, rfl, fun _ _ => rfl,
        .inl ⟨?_, rfl⟩⟩
      simp only [Proof.Softmax.Control.next, h, Option.some.injEq] at hnc
      subst hnc
      rfl
    · obtain ⟨d1, t1, hW, hk, hfr, hst⟩ := hx.1 h
      obtain ⟨R, -, -, ⟨hA, -⟩, -⟩ := id hat
      refine ⟨d1, t1, hW, (Ref.SoftmaxVals.xKey_step h hn hr').trans hk,
        fun r hr2 => (Ref.SoftmaxVals.x_frame h hA hc hf hr ha'.2.2.2.1 r hr2).trans (hfr r hr2),
        .inr ?_⟩
      rcases hst with ⟨h6, rfl⟩ | hst
      · have hpc' : Ref.Softmax.Site.pc d.c.site = 2234 := by rw [h6]; rfl
        rw [hpc'] at hc hf
        exact Ref.SoftmaxVals.fired_stop (by decide +kernel) (hpc.trans hpc') hft hc hf
      · exact hst
  · have h := hp2.resolve_left (fun h' => h' hb)
    exact ⟨d, t, ev, u, ins, h, hat, hx.1 h, hc, hf, hn, hr⟩
  · have h := hp3.resolve_left (fun h' => h' hm)
    have hpc' : Ref.Softmax.Site.pc d.c.site = 999 := by rw [h]; rfl
    rw [hpc'] at hc hf
    exact ⟨d, t, ev, u, ins, h, hat, hx.2.1 h, hc, hf, hn, hr⟩
  · exact ⟨fun _ => ⟨d, t, ev, u, ins, hat, hc, hf, hn, hr⟩,
      fun _ => ⟨d, t, ev, u, ins, ⟨hat, hx.2.2.2.1⟩, hc, hf, hn, hr⟩⟩

theorem softValEx_stepAt {e : Softmax.Control.Entry} {d : Softmax.Data.D}
    (hS : ∀ R0, Ref.Softmax.EntryRegs e L g R0 →
      ∀ d, (Ref.SoftmaxVals.machine e L g R0).StepAt d) :
    (softValEx e L g).StepAt d := by
  refine ⟨fun hi => ?_, ?_⟩
  · exact (softEx_stepAt (d := d.c) (e := e) (L := L) (g := g)
      (fun _ h => Ref.Softmax.stepAt' h d.c)).site hi
  · rintro t ev u ins ⟨hat0, hw0, hx0⟩ hi hc hf
    obtain ⟨R0, hin, hentry, ha, _, hsum, hwords, hder, hblk, hadr⟩ := id hat0
    have hval := (softEntryValues_frame ha.1.2.2.2.2.1).mpr hentry
    have h199 : t.regs 199 = some Softmax.Data.dflt := hval.zeroHalf
    rcases (hS R0 hin.1 d).step ins ha hi hc hf with
      (hn | ⟨d', t', hn, hr, hg⟩) | ⟨hn, hd'⟩
    · exact .inl (.inl hn)
    · rcases Ref.SoftmaxVals.scorePairs_step d ins ha hi hc hf hn with hPairs | hDead
      · rcases Ref.SoftmaxVals.derStep d ins ha hi hin.1 hval.prior hder hc hf hn with
          hDer | hDead
        · rcases Ref.SoftmaxVals.blkStep d ins ha hi hin.1 hblk hc hf hn with hBlk | hDead
          swap
          · obtain ⟨x, f, hrun, hUb⟩ := hDead
            exact .inl (.inr ⟨d', x, hn, hrun, .inr ⟨f, hUb⟩⟩)
          rcases Ref.SoftmaxVals.adrStep d ins ha hi hin.1 hadr hc hf hn with hAdr | hDead
          swap
          · obtain ⟨x, f, hrun, hUb⟩ := hDead
            exact .inl (.inr ⟨d', x, hn, hrun, .inr ⟨f, hUb⟩⟩)
          have hs := SiteMachine.out_eq_steps (hS R0 hin.1) hg
          have hPair := hPairs t' hr ⟨_, hs⟩
          refine .inl (.inr ⟨d', t', hn, hr, ?_⟩)
          rcases hg with ⟨ha', hi'⟩ | hUb
          · exact .inl ⟨⟨⟨R0, hin, hentry, ha', hPair,
              Ref.SoftmaxVals.sumStep d ins ha hsum hc hf hn hr ha',
              Ref.SoftmaxVals.wordsStep d ins ha hwords h199 hc hf hn hr ha',
              hDer t' hr ⟨_, hs⟩, hBlk t' hr ⟨_, hs⟩, hAdr t' hr ⟨_, hs⟩⟩,
              w1At_step hat0 hc hf hn hr,
              xAt_step hat0 hw0 hx0 hc hf hn hr ha'.1⟩, hi'⟩
          · exact .inr hUb
        · obtain ⟨x, f, hrun, hUb⟩ := hDead
          exact .inl (.inr ⟨d', x, hn, hrun, .inr ⟨f, hUb⟩⟩)
      · obtain ⟨x, f, hrun, hUb⟩ := hDead
        exact .inl (.inr ⟨d', x, hn, hrun, .inr ⟨f, hUb⟩⟩)
    · exact .inr ⟨hn, hd'⟩

theorem softVal_handoff5 {e : Softmax.Control.Entry} :
    SiteMachine.Handoff (softValEx e L g)
      (fun _ : Unit => Ref.Epilogue.machine (epiEntry5 e (g % L.block)) L g)
      (fun d => epiExit5 d.c) := by
  rintro d i t hx ⟨⟨R0, hin, -, ⟨ha, _⟩, -⟩, -⟩ hi
  exact soft_handoff5 d.c i t hx ⟨R0, hin, ha⟩ hi

/-- The hand-off inputs of the row pointer the prologue computes. -/
private theorem entry_inp {c : Prologue.Control.D} {t : TState} {R0p : Nat → Option Value}
    (hEp : Ref.Prologue.Entry Q L g w R0p) (hFp : Ref.Prologue.Frame R0p t)
    (hReq : Ref.Prologue.Request Q L g c t) :
    t.regs 527 = some (V5.Core.b32 (dataEntry5 Q L g w c).stride) ∧
      t.regs 2019 = some (V5.Core.b64 (dataEntry5 Q L g w c).rel) ∧
      t.regs 485 = some (V5.Core.b32 (dataEntry5 Q L g w c).biasOffset) := by
  obtain ⟨-, -, -, -, -, hoff, -⟩ := hReq
  refine ⟨?_, ?_, ?_⟩
  · exact (hFp 527 (by decide +kernel)).trans hEp.strideRel
  · exact (hFp 2019 (by decide +kernel)).trans hEp.rel
  · rw [show Ref.Prologue.regBiasOff = 485 by kernel_rfl] at hoff
    rw [hoff]
    simp only [dataEntry5, V5.Core.b32, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem dataVal_handoff5 (hp : Pre Q L m) (hg : g < L.threads) :
    SiteMachine.Handoff (Ref.PrologueVals.machine Q L g w) (fun e => softValCode5 e L g)
      (fun d => dataExit5 Q L g w d.c) := by
  intro d e t hx ha hi
  obtain ⟨hs, hinv⟩ := data_handoff5 (w := w) hp hg d.c e t hx ha.1 hi
  have hscale : t.regs 525 = some (Softmax.Data.scaleVal L) :=
    Ref.PrologueVals.scale_at ha
  have hdata : Ref.SoftmaxVals.DataAt L ({} : Softmax.Data.D) t := by
    intro p h
    obtain rfl : p = Softmax.Data.entryFact L := List.mem_singleton.mp h
    exact hscale
  have hAt : Ref.Prologue.AtD Q L g w d.c t := ha.1
  have ⟨hs', he⟩ : d.c.site = .exit ∧ e = dataEntry5 Q L g w d.c := by
    change dataExit5 Q L g w d.c = some e at hx
    unfold dataExit5 at hx
    split at hx
    · exact ⟨by assumption, (Option.some.inj hx).symm⟩
    · cases hx
  obtain ⟨R0p, -, -, -, -, hEp, hFp, hRegs⟩ := hAt
  simp only [Ref.Prologue.Regs, hs'] at hRegs
  obtain ⟨-, hReq, -, hPre, hTail⟩ := hRegs.1
  obtain ⟨-, -, hprior, hblocks, hquot, -⟩ := id hReq
  have h1912 := hPre.2.2.1
  rw [show Ref.Prologue.regSplit128 = 1912 by kernel_rfl] at h1912
  have hz := hTail.2.2.2.2
  rw [show Ref.Prologue.regPrior = 482 by kernel_rfl] at hprior
  rw [show Ref.Prologue.regNbias = 483 by kernel_rfl] at hblocks
  rw [show Ref.Prologue.regPast7 = 484 by kernel_rfl] at hquot
  rw [show Ref.Prologue.regZero16 = 199 by kernel_rfl] at hz
  have hValues : SoftEntryValues e t.regs := by
    subst e
    exact ⟨hprior, hquot, hblocks, hz⟩
  obtain ⟨R, hin, ha'⟩ := hs
  have hInit := (softEntryValues_frame ha'.2.2.2.2.1).mp hValues
  obtain ⟨h462, -, h478, -, -, -, h532, h490, -⟩ := Ref.Softmax.input_regs hin.1 ha'.2.2.2.2.1
  have hBlk : Ref.SoftmaxVals.BlkAt e ({} : Softmax.Data.D) t.regs := by
    intro a ha
    simp only [show Ref.Softmax.Site.pc ({} : Softmax.Data.D).c.site = 574 from rfl,
      show Ref.SoftmaxVals.bkAt 574 = [.k0] from rfl, List.mem_singleton] at ha
    subst ha
    refine ⟨h478, h532, ?_⟩
    subst e
    exact h1912
  have hAdr : Ref.SoftmaxVals.AdrAt e L g ({} : Softmax.Data.D) t.regs := by
    have hfr := ha'.2.2.2.2.1
    obtain ⟨h527, h2019, h485⟩ := entry_inp hEp hFp hReq
    have h610 : t.regs 610 = some e.firstWord := by
      rw [hfr 610 Ref.SoftmaxVals.first_fresh]
      have h := hin.2.first
      rwa [show Ref.Epilogue.rFirst = 610 by kernel_rfl] at h
    refine Ref.SoftmaxVals.adr_entry ?_ h610 hinv.1.entry.firstBits (by rw [he]; exact h527)
      (by rw [he]; exact h2019) (by rw [he]; exact h485)
      h490 h532 ⟨_, h1912⟩
    have h666 : t.regs 666 = some (Ref.Softmax.u32 L.sharedBase) :=
      (ha'.2.2.2.2.1 666 Ref.Softmax.smem_fresh).trans hin.1.smem
    have h792 : t.regs 792 = some (Ref.Softmax.u32 (L.sharedBase + 212992)) := by
      have h := hRegs.2
      unfold Ref.Prologue.Final at h
      rw [show Ref.Prologue.regFinal = 792 by kernel_rfl] at h
      exact h
    exact ⟨by rw [hp.block]; exact Nat.mod_lt _ (by norm_num), h462, h666, h792⟩
  exact ⟨⟨⟨R, hin, hInit, ⟨ha', hdata⟩, (fun h => by cases h), (fun _ h => by cases h),
    fun _ h => by simp [Softmax.Data.wF, Softmax.Data.wFS, Softmax.Data.wP, Softmax.Data.wN,
      Softmax.Data.wordF] at h, trivial, hBlk, hAdr⟩, (fun h => by cases h),
    (fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
    (fun h => by cases h), (fun h => by cases h)⟩, hinv⟩

/-- The data-role step obligations from the softmax's value-computing steps. -/
theorem dataVal_steps5 (hp : Pre Q L m) (hg : g < L.threads)
    (hSoft : ∀ e R0, Ref.Softmax.EntryRegs e L g R0 →
      ∀ d, (Ref.SoftmaxVals.machine e L g R0).StepAt d) :
    ∀ d, (dataValCode5 Q L g w).StepAt d :=
  SiteMachine.branch_steps (fun d _ => Ref.PrologueVals.stepAt_all hp d)
    (fun e => SiteMachine.branch_steps
      (fun d _ => softValEx_stepAt (d := d) (hSoft e))
      (fun _ d => Ref.Epilogue.stepAt hp d) softVal_handoff5)
    (dataVal_handoff5 hp hg)

/-- Drop the values recorded by the softmax. -/
@[expose] def softValErase5 (e : Softmax.Control.Entry) (L : Launch) (g : Nat) :
    (softValCode5 e L g).D → (softCode5 e L g).D
  | .inl d => .inl d.c
  | .inr d => .inr d

/-- Drop the values recorded by the prologue and softmax. -/
@[expose] def dataValErase5 (Q : Params) (L : Launch) (g : Nat) (w : Value) :
    (dataValCode5 Q L g w).D → (dataCode5 Q L g w).D
  | .inl d => .inl d.c
  | .inr ⟨e, d⟩ => .inr ⟨e, softValErase5 e L g d⟩

theorem softValNext5 {e : Softmax.Control.Entry} (d : (softValCode5 e L g).D) (ev : Event) :
    ((softValCode5 e L g).next d ev).map (Option.map (softValErase5 e L g)) =
      (softCode5 e L g).next (softValErase5 e L g d) ev := by
  rcases d with d | ⟨i, d⟩
  · change ((Softmax.Data.succ e L g d ev).map _).map _ =
      (Softmax.Control.next e L g d.c ev).map _
    unfold Softmax.Data.succ
    rcases Softmax.Control.next e L g d.c ev with _ | _ | c
    · rfl
    · rfl
    · simp only [Option.map_some]
      unfold SiteMachine.enter
      dsimp only
      cases epiExit5 c <;> rfl
  · change (((Ref.Epilogue.machine (epiEntry5 e (g % L.block)) L g).next d ev).map _).map _ =
      ((Ref.Epilogue.machine (epiEntry5 e (g % L.block)) L g).next d ev).map _
    rcases (Ref.Epilogue.machine (epiEntry5 e (g % L.block)) L g).next d ev with _ | _ | d' <;>
      rfl

theorem dataValNext5 (d : (dataValCode5 Q L g w).D) (ev : Event) :
    ((dataValCode5 Q L g w).next d ev).map (Option.map (dataValErase5 Q L g w)) =
      (dataCode5 Q L g w).next (dataValErase5 Q L g w d) ev := by
  rcases d with d | ⟨e, d⟩
  · change ((Ref.PrologueVals.succ Q L g d ev).map _).map _ =
      (Ref.Prologue.next Q L g d.c ev).map _
    unfold Ref.PrologueVals.succ
    rcases Ref.Prologue.next Q L g d.c ev with _ | _ | c
    · rfl
    · rfl
    · simp only [Option.map_some]
      unfold SiteMachine.enter
      dsimp only
      cases dataExit5 Q L g w c <;> rfl
  · have h := softValNext5 d ev
    change (((softValCode5 e L g).next d ev).map _).map _ =
      ((softCode5 e L g).next (softValErase5 e L g d) ev).map _
    rw [← h]
    rcases (softValCode5 e L g).next d ev with _ | _ | d' <;> rfl

theorem dataVal_init5 :
    dataValErase5 Q L g w (dataValCode5 Q L g w).init = (dataCode5 Q L g w).init := by
  rfl

/-- The startup hands off both the prologue entry registers and the scale parameter. -/
theorem dataVal_enter5 (hp : Pre Q L m) {tm : Nat} {x : BitVec 64} {t : TState}
    (h : Ref.Startup.AtD Q L g ⟨.enter .dp, tm, x, w⟩ t) :
    (dataValCode5 Q L g w).AtD (dataValCode5 Q L g w).init t ∧
      (dataValCode5 Q L g w).inv (dataValCode5 Q L g w).init := by
  obtain ⟨⟨R0, hpc, hsub, hacc, hf, hE, hF, -⟩, hi⟩ := data_enter5 h
  have h525 : t.regs 525 = some (Prologue.Data.scaleVal L) := by
    have hparams : Ref.Startup.DpParams Q L t := h.2.2.2.2.2.2.2.2
    have hscale := hparams.2.2.1
    rw [show Ref.Startup.regScale = 525 by kernel_rfl] at hscale
    exact hscale
  exact ⟨Ref.PrologueVals.atD_init hp hpc hsub hacc hf hE hF h525, hi⟩

/-- The native data and dispatch slots of the value thread. -/
@[expose, reducible] def valueRole5 (Q : Params) (L : Launch) (g : Nat) (r : Role) :
    SiteMachine .deferred kernel Assumptions.all L g :=
  match r with
  | .prologue w => dataValCode5 Q L g w
  | .dispatch w x => workerCode5 Q L g w x

end

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.BcastIdx -/

section

public section

/-! # The two warp broadcasts are index shuffles

A clean shuffle event of a data lane at the pc of a warp-index broadcast (1261 or 2603) has the
mode `idx`, the lane operand 0 and the clamp 31. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

theorem bcast_idx (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) {i : Nat} {pc : Nat} {mode a b c recv ok}
    (hev : X.get (g, i) = some ⟨pc, .shfl mode a b c recv ok⟩) (hpc : pc = 1261 ∨ pc = 2603) :
    mode = .idx ∧ b = 0 ∧ c = 31 := by
  have hg := V5.Frame.lt_of_get hX hev
  have clean : ∀ f, (Kind.shfl mode a b c recv ok) ≠ .ub f := fun f h => by cases h
  obtain ⟨s, hs, -⟩ := Frame5.good_stateU (C := thread Q L) (J := guardedTable Q L)
    (fun g hg => thread_sound hp hg) hX hev (fun pc f h => clean f (congrArg Event.kind h))
    (hf g hg i)
  have pos := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX hev hs clean
  exact bcast_shape hp hX hev hs (by rw [← pos]; exact hpc) rfl

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.NextState -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.V5.Progress

/-- Transfer the reference at the end of the current lane to its witnessing trace.
Only this lane prefix is required to agree. -/
theorem next_state {Q L m X g ev} (hp : Pre Q L m) (hf : Follow Q L X)
    (hn : NextEv L kernel Assumptions.all m X g ev) (hu : ∀ f, ev.kind≠.ub f) :
    ∃ s : (thread Q L g).D, V5.Frame.stateAt (thread Q L) X g (X.tr g).length = some (some s) ∧
      tableInv Q L g s ∧ ev.pc=(thread Q L g).pc s ∧
      ∃ t ins o, (thread Q L g).AtD s t ∧ kernel.code[ev.pc]?=some ins ∧
        Fires ev.pc (eventTmpl Assumptions.all L g t ins.op) ev o := by
  have hg := hn.lt
  obtain ⟨Y,hY,pre,get⟩ := hn
  have eq := stateAt_congr (C := thread Q L) (by simpa using pre :
    (Y.tr g).take (X.tr g).length = (X.tr g).take (X.tr g).length)
  have prev := hf g hg (X.tr g).length
  change FollowedAt _ _ X g _ at prev
  unfold FollowedAt at prev
  rw [←eq] at prev
  obtain ⟨s,hs,_⟩ := good_stateU (fun g h => thread_sound hp h) hY get
    (fun _ f h => hu f (congrArg Event.kind h)) prev
  have pc := event_pcU (fun g h => thread_sound hp h) hY get hs hu
  obtain ⟨t,ins,o,ht,_,hc,fire⟩ := fired_siteU (fun g h => thread_sound hp h) hY get hs hu
  exact ⟨s,eq ▸ hs,prev.2 s hs (prefix_ub_zero hs (noUbBefore_of_get hY get)),
    pc,t,ins,o,ht,pc ▸ hc,pc ▸ fire⟩

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.OccursSite -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {ev : Event}

private theorem occurs_site_of {C : ∀ g, V5.SiteMachine .deferred kernel Assumptions.all L g}
    (hC : ∀ g < L.threads, (C g).Sound) (hX : Consistent L kernel Assumptions.all m X)
    (hTrack : V5.Frame.Tracked C X) (h : Occurs L X g k ev) (hu : ∀ f, ev.kind ≠ .ub f) :
    ∃ s, V5.Frame.stateAt C X g k = some (some s) ∧ ev.pc = (C g).pc s ∧
      ∃ t ins o, (C g).AtD s t ∧ (C g).inv s ∧ kernel.code[(C g).pc s]? = some ins ∧
        Fires ((C g).pc s) (eventTmpl Assumptions.all L g t ins.op) ev o := by
  rcases h with he | ⟨hg, rfl, nu, t, t1, mm, u, hrun, hl, hout, hfire⟩
  · have hg := V5.Frame.lt_of_get hX he
    obtain ⟨s, hs, _⟩ := Frame5.good_stateU (J := fun _ _ => True) hC hX he
      (fun _ f h => hu f (congrArg Event.kind h)) ⟨hTrack g k hg, fun _ _ => trivial⟩
    obtain ⟨t, ins, u, ht, hI, hc, fire⟩ :=
      Frame5.fired_siteU hC hX he hs hu
    exact ⟨s, hs, Frame5.event_pcU hC hX he hs hu, t, ins, u, ht, hI,
      hc, fire⟩
  · have dead : V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t →
        False := by
      rintro ⟨t', f, hl', hout'⟩
      obtain rfl := V5.Core.stop_unique hl hl' ⟨_, hout⟩ ⟨_, hout'⟩
      obtain rfl := Out.ev.inj (hout.symm.trans hout')
      exact hu f (congrArg Event.kind hfire.1)
    cases hst : V5.Frame.stateAt C X g (X.tr g).length with
    | none => exact (dead (Frame5.end_deadU hC hg hrun hst)).elim
    | some o =>
      cases o with
      | none => exact absurd hst (hTrack g _ hg)
      | some σ =>
        rcases Frame5.end_atU hC hg hrun hst with
          ⟨s, ins, hl', hat, hi, hins, hout'⟩ | hd
        · obtain rfl := V5.Core.stop_unique hl hl' ⟨_, hout⟩ ⟨_, hout'⟩
          obtain rfl := Out.ev.inj (hout.symm.trans hout')
          have hpc : t1.pc = (C g).pc σ := (C g).atD_pc hat
          exact ⟨σ, rfl, hpc ▸ EventFrame.fires_source_pc hfire, _, ins, u, hat, hi, hins,
            hpc ▸ hfire⟩
        · exact (dead hd).elim

/-- **The state that fires an occurring event**, with its instruction and the firing. -/
theorem Occurs.site (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (h : Occurs L X g k ev) (hu : ∀ f, ev.kind ≠ .ub f) :
    ∃ s, V5.Frame.stateAt (thread Q L) X g k = some (some s) ∧ ev.pc = (thread Q L g).pc s ∧
      ∃ t ins o, (thread Q L g).AtD s t ∧ (thread Q L g).inv s ∧
        kernel.code[(thread Q L g).pc s]? = some ins ∧
        Fires ((thread Q L g).pc s) (eventTmpl Assumptions.all L g t ins.op) ev o :=
  occurs_site_of (fun _ hg => thread_sound hp hg) hX (fun g k hg => (hf g hg k).1) h hu

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.FollowHead -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX.V5.Core (b32)
open PTX PTX.Proof

noncomputable section

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat}

/-- Before the first shuffle a transition either ends the lane or stays in startup. -/
private theorem before_step (s : Startup.D) (e : Event) (hn : Execution.isShfl e = false) :
    Startup.succ L g s e = none ∨ ∃ t, Startup.succ L g s e = some (some t) ∧
      Startup.enterOf t = none := by
  obtain ⟨pc,kind⟩ := e
  obtain ⟨site,tm,x,w⟩ := s
  cases site <;> simp only [Startup.succ]
  all_goals repeat' split
  all_goals first | exact .inl rfl | exact .inr ⟨_,rfl,rfl⟩ |
    simp_all [Execution.isShfl]

/-- A prefix containing no shuffle has yet to cross the startup handoff. -/
private theorem before_first (hc : ((X.tr g).take k).countP Execution.isShfl = 0) :
    V5.Frame.stateAt (thread Q L) X g k = none ∨ ∃ s n,
      V5.Frame.stateAt (thread Q L) X g k = some (some (.inl s,n)) ∧ Startup.enterOf s = none := by
  induction k with
  | zero =>
    refine .inr ⟨Startup.init L g,fun _ => 0,?_,enterOf_init⟩
    rw [V5.Frame.stateAt_zero]
    change some (some (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) (Startup.init L g), _)) = _
    rw [enter_inl enterOf_init]
  | succ k ih =>
    by_cases hk : (X.tr g).length ≤ k
    · have hk' : (X.tr g).length ≤ k+1 := by omega
      rw [List.take_of_length_le hk'] at hc
      have ih' := ih (by rwa [List.take_of_length_le hk])
      rwa [V5.Frame.stateAt_of_le hk, ←V5.Frame.stateAt_of_le (k := k+1) hk'] at ih'
    have he := List.getElem?_eq_getElem (l := X.tr g) (i := k) (by omega)
    rw [List.take_add_one,he,Option.toList_some,List.countP_append,List.countP_singleton] at hc
    rcases ih (by omega) with dead | ⟨s,n,live,-⟩
    · left
      rw [V5.Frame.stateAt_succ he,dead]
      rfl
    have hn : Execution.isShfl ((X.tr g)[k]) = false := by split at hc <;> simp_all
    rcases before_step (L := L) (g := g) s _ hn with dead | ⟨t,ht,active⟩
    · left
      rw [V5.Frame.stateAt_succ he,live]
      change (thread Q L g).next _ _ = _
      rw [next_start,dead]
      rfl
    · refine .inr ⟨t,V5.SiteMachine.bump cls n ((X.tr g)[k]),?_,active⟩
      rw [V5.Frame.stateAt_succ he,live]
      exact to_state ht active

private theorem first_kind (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    {e : Event} (he : X.get (g,k) = some e) (hu : ∀ f, e.kind ≠ .ub f)
    (hc : ((X.tr g).take k).countP Execution.isShfl = 0) :
    e.kind ≠ .exit ∧ (Execution.isShfl e = true →
      ∃ recv ok, e = ⟨17,.shfl .idx (b32 (g%L.block/32)) 0 31 recv ok⟩) := by
  rcases before_first (Q := Q) hc with dead | ⟨s,n,live,active⟩
  · rcases Frame5.firedU (fun g hg => thread_sound hp hg) hX he with ⟨_,_,hs,-⟩ | ⟨-,pc,f,hf⟩
    · rw [dead] at hs
      cases hs
    · exact absurd (by rw [hf]) (hu f)
  have ev := start_ev hp hX he live hu
  obtain ⟨site,tm,x,w⟩ := s
  cases site <;> simp only [Startup.Ev] at ev
  · subst ev; exact ⟨by simp,by simp [Execution.isShfl]⟩
  · obtain ⟨_,_,rfl⟩ := ev; exact ⟨by simp,by simp [Execution.isShfl]⟩
  · subst ev; exact ⟨by simp,by simp [Execution.isShfl]⟩
  · obtain ⟨_,_,rfl,-⟩ := ev; exact ⟨by simp,by simp [Execution.isShfl]⟩
  · subst ev; exact ⟨by simp,by simp [Execution.isShfl]⟩
  · subst ev; exact ⟨by simp,by simp [Execution.isShfl]⟩
  · obtain ⟨recv,ok,rfl⟩ := ev; exact ⟨by simp,fun _ => ⟨recv,ok,rfl⟩⟩
  · cases active

/-- The first shuffle receives its own warp index. The source is still in startup
at ordinal zero, including when considering the alternative of an early exit. -/
theorem startup_recv (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    {recv : Value} {ok : Bool}
    (he : X.get (g,k) = some ⟨17,.shfl .idx (b32 (g%L.block/32)) 0 31 recv ok⟩)
    (hc : ((X.tr g).take k).countP Execution.isShfl = 0) : recv = b32 (g%L.block/32) := by
  have hb : L.block % 32 = 0 := by rw [hp.block]
  have sl := Step.shflSource_lt ShflMode.idx
    (show laneOf L g < 32 from Nat.mod_lt _ (by decide)) 0 31
  obtain ⟨-,warp,-⟩ := Proof.Export.V5Facts.lane_facts hb (V5.Frame.lt_of_get hX he) rfl sl
  obtain ⟨-,src | exited⟩ := hX.shfl _ _ 0 _ _ _ _ _ _ _ he ⟨⟨_,_,_,_,_,_,_,he⟩,hc⟩
  · obtain ⟨j,pc,b,c,r,o,ord,source⟩ := src
    obtain ⟨recv',ok',eq⟩ := (first_kind hp hX source (by simp) ord.2).2 rfl
    simp only [Event.mk.injEq,Kind.shfl.injEq] at eq
    obtain ⟨-, -, val,-⟩ := eq
    rw [val,warp]
  · obtain ⟨j,pc,ex,ord⟩ := exited
    exact ((first_kind hp hX ex (by simp) (by omega)).1 rfl).elim

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.Staged.Bar0 -/

section

public section

/-! # Barrier 0's first two instances

Every thread's first two barrier-0 events are the startup's `bar.sync 0` at pcs 12 and 14, of
all eight warps with no thread count (`bar0_sources`, from the first stage of the following,
`early_at`), and no thread exits before them (`bar0_exit`). So the first two instances hand off
from every thread of the CTA to every other (`bar0_before`, `Handoff.of_barEarly` with `N = 1`):
an event of `g` with at most one barrier-0 event up to and including it happens before an event
of `h` after more barrier-0 events of `h`. Nothing here depends on `BaseRead`. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof
open PTX.Kernels.InklingRelDecode

noncomputable section

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- An early startup state's event that is a barrier-0 event is `bar.sync 0` with no count. -/
theorem early_bar {s : Startup.D} {e : Event}
    (hs : s.site = .alloc ∨ s.site = .allocWr ∨ s.site = .bar0 ∨ s.site = .ld0 ∨
      s.site = .bar1) (hev : Startup.Ev L g s e) :
    (Execution.isBarId 0 e = true → ∃ pc, e = ⟨pc, .bar 0 none .sync⟩) ∧ e.kind ≠ .exit := by
  obtain ⟨site, tm, x, bw⟩ := s
  simp only at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp only [Startup.Ev] at hev
  · subst hev; simp [Execution.isBarId]
  · obtain ⟨col, -, rfl⟩ := hev; simp [Execution.isBarId]
  · subst hev; exact ⟨fun _ => ⟨_, rfl⟩, by simp⟩
  · obtain ⟨ac, bs, rfl, -⟩ := hev; simp [Execution.isBarId]
  · subst hev; exact ⟨fun _ => ⟨_, rfl⟩, by simp⟩

/-- **The sources of barrier 0's first two instances**: all eight warps, no thread count. -/
theorem bar0_sources (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) :
    NamedBar.EarlySources L X none (Finset.range (CtaBarrier.warps L.block)) 0 1 := by
  intro e pc cnt ⟨mode, he⟩ hg hn
  have hu : ∀ f, (⟨pc, .bar 0 cnt mode⟩ : Event).kind ≠ .ub f := by simp
  obtain ⟨s, n, -, hs, -, hev⟩ := early_at (Q := Q) hp hX he hu hn
  obtain ⟨pc', heq⟩ := (early_bar hs hev).1 (by simp [Execution.isBarId])
  simp only [Event.mk.injEq, Kind.bar.injEq] at heq
  refine ⟨?_, heq.2.2.1⟩
  have hb : L.block = 256 := hp.block
  simp only [Finset.mem_range, CtaBarrier.warps, hb]
  omega

/-- **No thread exits before its second barrier-0 event.** -/
theorem bar0_exit (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) {j pc : Nat}
    (he : X.get (g, j) = some ⟨pc, .exit⟩) : 1 + 1 ≤ c0 X g j := by
  by_contra hlt
  obtain ⟨s, n, -, hs, -, hev⟩ := early_at (Q := Q) hp hX he (by simp) (by omega)
  exact (early_bar hs hev).2 rfl

/-- **Barrier 0's first two instances order the CTA**: an event of `g` with at most one
barrier-0 event up to and including it happens before an event of `h` of the same CTA after more
barrier-0 events of `h`. -/
theorem bar0_before (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) {h e f : Nat}
    (hsame : SameCta L g h) (hf : f < (X.tr h).length) (hlt : c0 X g (e + 1) < c0 X h f)
    (hle : c0 X g (e + 1) ≤ 1) : baseCausality L X (g, e) (h, f) := by
  have hb : L.block = 256 := hp.block
  refine BarOrder.Handoff.of_barEarly hX (n := CtaBarrier.warps L.block)
    (by simp [CtaBarrier.warps, hb]) rfl (Finset.card_range _)
    (fun w hw => by simp only [Finset.mem_range, CtaBarrier.warps, hb] at hw ⊢; omega)
    (by decide) (bar0_sources (Q := Q) hp hX) (fun g _ _ j pc he => bar0_exit (Q := Q) hp hX he)
    hsame ?_ hf hlt hle
  simp only [Finset.mem_range, CtaBarrier.warps, hb]
  omega

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.LateThread -/

section

public section

/-! # The value thread machine without the softmax's launch constants

`lateThread` is the native V5 value thread machine the strict windows of a data lane run on (the
softmax's and the epilogue's, `Softmax/Soft/Window.lean`, `Epilogue/Strict/Lane.lean`): the
startup, then the native value slot its exit selects (`lateFragV`). The step map to the control
thread (`lateThread_stepMap`) gives the followed states (`lateFollowed`). -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX.V5.Core (b32)
open PTX PTX.Proof Softmax

noncomputable section

variable {Q : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The native value slots: the data role's value machine, the workers and the stubs. -/
@[expose, reducible] def lateFragV (Q : Params) (L : Launch) (g : Nat) :
    Role ⊕ Startup.Entry → V5.SiteMachine .deferred kernel Assumptions.all L g :=
  T5.withStubs (valueRole5 Q L g) Startup.Entry.pc

/-- The value thread machine for the strict late window. -/
@[expose, reducible]
def lateThread (Q : Params) (L : Launch) (g : Nat) :
    V5.SiteMachine .deferred kernel Assumptions.all L g :=
  (V5.SiteMachine.branch (Ref.Startup.machine Q L g).toDeferred (lateFragV Q L g)
    (T5.gatedExit Startup.enterOf (sel L g))).counted cls

theorem lateThread_init_eq :
    (lateThread Q L g).init = (.inl (Startup.init L g), fun _ => 0) := by
  have hn : Startup.enterOf (Startup.init L g) = none := by
    unfold Startup.init
    split <;> rfl
  simp only [lateThread, V5.SiteMachine.counted, V5.SiteMachine.branch]
  rw [V5.SiteMachine.enter_none (T5.gatedExit_none.mpr hn)]

/-- The hand-off of the native value thread machine from the startup to the roles. -/
theorem lateThread_handoff5 (hp : Pre Q L m) :
    V5.SiteMachine.Handoff (Ref.Startup.machine Q L g).toDeferred (lateFragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) := by
  intro d j t hx hat hinv
  obtain ⟨site, tm, x, w⟩ := d
  cases site <;> simp [T5.gatedExit, Startup.enterOf] at hx
  rename_i r
  cases r
  · simp only [sel] at hx
    subst hx
    exact dataVal_enter5 hp hat
  · simp only [sel] at hx
    subst hx
    exact worker_start5 hp hat

/-- **The value thread machine without the constants is sound.** -/
theorem lateThread_sound (hp : Pre Q L m) (hg : g < L.threads) : (lateThread Q L g).Sound := by
  obtain ⟨t0, hr, ha, hi⟩ := Ref.Startup.start (g := g) hp
  apply V5.SiteMachine.counted_sound
  apply V5.SiteMachine.branch_sound
    ⟨t0, hr, V5.SiteMachine.good_of_atD (C := (Ref.Startup.machine Q L g).toDeferred) ha hi⟩
  · intro d hx
    exact (Ref.Startup.stepAt hp d (exit_of_enterOf (T5.gatedExit_none.mp hx))).toDeferred
  · rintro ((⟨w⟩ | ⟨w, x⟩) | r) d
    · have steps := dataVal_steps5 (w := w) hp hg (fun _ _ hE => Ref.SoftmaxVals.stepAt hE
        (Ref.SoftmaxVals.alpha_run (L := L) (g := g))) d
      exact ⟨steps.site, steps.step⟩
    · exact worker_steps5 hp d
    · exact T5.stop_steps (by cases r <;> decide +kernel) d
  · exact lateThread_handoff5 hp

/-- Read the native value predicate at a softmax event of the value trace. -/
theorem softVal_fired_at {X : Execution} {k : Nat} {w : Value} {ent : Control.Entry}
    {y : Data.D} {n : Cls → Nat} {ev : Event} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g, k) = some ev)
    (hs : V5.Frame.stateAt (lateThread Q L) X g k =
      some (some (.inr ⟨.inl (.prologue w), .inr ⟨ent, .inl y⟩⟩, n)))
    (hu : ∀ f, ev.kind ≠ .ub f) :
    ∃ t ins o, (softValEx ent L g).AtD y t ∧ kernel.code[y.c.site.pc]? = some ins ∧
      Fires y.c.site.pc (eventTmpl Assumptions.all L g t ins.op) ev o := by
  obtain ⟨t, ins, o, ht, -, hc, hf⟩ :=
    Frame5.fired_siteU (fun g hg => lateThread_sound hp hg) hX he hs hu
  have hpc : Ref.Softmax.Site.pc y.c.site = y.c.site.pc := by
    cases y.c.site <;> rfl
  change kernel.code[Ref.Softmax.Site.pc y.c.site]? = some ins at hc
  change Fires (Ref.Softmax.Site.pc y.c.site) (eventTmpl Assumptions.all L g t ins.op) ev o at hf
  rw [hpc] at hc hf
  exact ⟨t, ins, o, ht, hc, hf⟩

/-- Drop the recorded words in a data slot. -/
@[expose] def eraseLateSlot (Q : Params) (L : Launch) (g : Nat) :
    (j : Role ⊕ Startup.Entry) → (lateFragV Q L g j).D → (fragV Q L g j).D
  | .inl (.prologue w) => dataValErase5 Q L g w
  | .inl (.dispatch _ _) => id
  | .inr _ => id

/-- Drop the recorded words while retaining the role and event counts. -/
@[expose] def lateErase (Q : Params) (L : Launch) (g : Nat) :
    (lateThread Q L g).D → (thread Q L g).D
  | (.inl d, n) => (.inl d, n)
  | (.inr ⟨j, d⟩, n) => (.inr ⟨j, eraseLateSlot Q L g j d⟩, n)

private theorem slotErase_init (j : Role ⊕ Startup.Entry) :
    eraseLateSlot Q L g j (lateFragV Q L g j).init = (fragV Q L g j).init := by
  rcases j with (⟨w⟩ | ⟨w, x⟩) | r <;> rfl

private theorem slotErase_next (j : Role ⊕ Startup.Entry) (d : (lateFragV Q L g j).D)
    (ev : Event) :
    ((lateFragV Q L g j).next d ev).map (Option.map (eraseLateSlot Q L g j)) =
      (fragV Q L g j).next (eraseLateSlot Q L g j d) ev := by
  rcases j with (⟨w⟩ | ⟨w, x⟩) | r
  · exact dataValNext5 d ev
  · change ((workerCode5 Q L g w x).next d ev).map _ = (workerCode5 Q L g w x).next d ev
    rcases (workerCode5 Q L g w x).next d ev with _ | _ | d' <;> rfl
  · rfl

theorem lateThread_stepMap : Frame5.StepMap (lateThread Q L) (thread Q L) (lateErase Q L) where
  init g := by
    rw [thread_init_eq]
    have hn : Startup.enterOf (Startup.init L g) = none := by
      unfold Startup.init
      split <;> rfl
    have hx : T5.gatedExit Startup.enterOf (sel L g) (Startup.init L g) = none :=
      T5.gatedExit_none.mpr hn
    simp only [lateThread, V5.SiteMachine.counted, V5.SiteMachine.branch, lateErase]
    rw [V5.SiteMachine.enter_none hx]
  next g s ev := by
    obtain ⟨d | ⟨j, d⟩, n⟩ := s
    · simp only [lateThread, thread, threadN, V5.SiteMachine.counted, V5.SiteMachine.branch,
        lateErase]
      rcases Startup.succ L g d ev with _ | _ | d'
      · rfl
      · rfl
      · simp only [Option.map_some]
        unfold V5.SiteMachine.enter
        cases (T5.gatedExit Startup.enterOf (sel L g) d') with
        | none => rfl
        | some r =>
          simp [lateErase]
          exact slotErase_init r
    · have h := slotErase_next j d ev
      change ((lateFragV Q L g j).next d ev |>.map _ |>.map _ |>.map _) =
        ((fragV Q L g j).next (eraseLateSlot Q L g j d) ev |>.map _ |>.map _)
      rw [← h]
      rcases (lateFragV Q L g j).next d ev with _ | _ | d' <;> rfl

/-- Lift a followed Softmax control state to the native value state of the same site. -/
theorem lateSoft_of_control {X : Execution} {k : Nat} {w : Value} {ent : Control.Entry}
    {d : Control.D} {n : Cls → Nat}
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some (softState w ent d n))) :
    ∃ y : Data.D, y.c = d ∧ V5.Frame.stateAt (lateThread Q L) X g k =
      some (some (.inr ⟨.inl (.prologue w), .inr ⟨ent, .inl y⟩⟩, n)) := by
  have hm := Frame5.stateAt_map (lateThread_stepMap (Q := Q) (L := L)) X g k
  rw [hs] at hm
  rcases hn : V5.Frame.stateAt (lateThread Q L) X g k with _ | _ | ⟨s | ⟨j, s⟩, cnt⟩
  · rw [hn] at hm
    cases hm
  · rw [hn] at hm
    cases hm
  · rw [hn] at hm
    cases hm
  · rw [hn] at hm
    rcases j with (⟨word⟩ | ⟨word, x⟩) | r
    · rcases s with d0 | ⟨entry, y | ⟨u, z⟩⟩
      · cases hm
      · cases hm
        exact ⟨y, rfl, rfl⟩
      · cases hm
    · cases hm
    · cases hm

/-- **The value thread machine without the constants follows the lane.** -/
theorem lateFollowed {X : Execution} (hf : Follow Q L X) (hg : g < L.threads) (k : Nat) :
    V5.Frame.FollowedAt (lateThread Q L) (fun g σ => guardedTable Q L g (lateErase Q L g σ)) X g
      k := by
  have hm := Frame5.stateAt_map (lateThread_stepMap (Q := Q) (L := L)) X g k
  refine ⟨fun h => ?_, fun d hd => ?_⟩
  · rw [h] at hm
    exact (hf g hg k).1 hm.symm
  · exact (hf g hg k).2 _ (Frame5.stateAt_map_some lateThread_stepMap hd)


/-! ## The first state of the epilogue -/

private theorem v5_enter_inr {P : V5.SiteMachine .deferred kernel Assumptions.all L g} {ι : Type}
    {R : ι → V5.SiteMachine .deferred kernel Assumptions.all L g} {exit : P.D → Option ι}
    {d : P.D} {i : ι} {r : (R i).D} (h : V5.SiteMachine.enter P R exit d = .inr ⟨i, r⟩) :
    r = (R i).init := by
  unfold V5.SiteMachine.enter at h
  split at h
  · simp only [Sum.inr.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    exact (eq_of_heq h).symm
  · cases h

private theorem v5_next_inr {P : V5.SiteMachine .deferred kernel Assumptions.all L g} {ι : Type}
    {R : ι → V5.SiteMachine .deferred kernel Assumptions.all L g} {exit : P.D → Option ι}
    {i : ι} {d : (R i).D} {e : Event} {x : (V5.SiteMachine.branch P R exit).D}
    (h : (V5.SiteMachine.branch P R exit).next (.inr ⟨i, d⟩) e = some (some x)) :
    ∃ d', (R i).next d e = some (some d') ∧ x = .inr ⟨i, d'⟩ := by
  rw [V5.SiteMachine.branch_next_inr] at h
  rcases h' : (R i).next d e with _ | _ | d' <;> rw [h'] at h <;> simp at h
  exact ⟨d', rfl, h.symm⟩

private theorem v5_next_inl {P : V5.SiteMachine .deferred kernel Assumptions.all L g} {ι : Type}
    {R : ι → V5.SiteMachine .deferred kernel Assumptions.all L g} {exit : P.D → Option ι}
    {d : P.D} {e : Event} {x : (V5.SiteMachine.branch P R exit).D}
    (h : (V5.SiteMachine.branch P R exit).next (.inl d) e = some (some x)) :
    ∃ d', P.next d e = some (some d') ∧ x = V5.SiteMachine.enter P R exit d' := by
  change (P.next d e).map (Option.map (V5.SiteMachine.enter P R exit)) = _ at h
  rcases h' : P.next d e with _ | _ | d' <;> rw [h'] at h <;> simp at h
  exact ⟨d', rfl, h.symm⟩

/-- The epilogue's state entered from the softmax's slot is its first state. -/
private theorem soft_init {ent : Softmax.Control.Entry} {z : Epilogue.Control.D}
    (h : (softValCode5 ent L g).init = .inr ⟨(), z⟩) : z = {} := by
  change V5.SiteMachine.enter (softValEx ent L g)
    (fun _ : Unit => Ref.Epilogue.machine (epiEntry5 ent (g % L.block)) L g)
    (fun d => epiExit5 d.c) (softValEx ent L g).init = _ at h
  exact v5_enter_inr h

private theorem lateData_init {w : Value} {ent : Softmax.Control.Entry} {z : Epilogue.Control.D}
    (h : (dataValCode5 Q L g w).init = .inr ⟨ent, .inr ⟨(), z⟩⟩) : z = {} :=
  soft_init (v5_enter_inr (P := Ref.PrologueVals.machine Q L g w)
    (R := fun e => softValCode5 e L g) (exit := fun d => dataExit5 Q L g w d.c)
    (d := (Ref.PrologueVals.machine Q L g w).init) (i := ent) h).symm

theorem first_epi {σ : (lateThread Q L g).D} {e : Event} {w : Value}
    {ent : Softmax.Control.Entry} {z : Epilogue.Control.D} {n : Cls → Nat}
    (hn : (lateThread Q L g).next σ e =
      some (some (.inr ⟨.inl (.prologue w), .inr ⟨ent, .inr ⟨(), z⟩⟩⟩, n)))
    (hpc : (lateThread Q L g).pc σ < 2565) : z = {} := by
  obtain ⟨σ0, n0⟩ := σ
  rw [V5.SiteMachine.counted_next] at hn
  rcases hx : (V5.SiteMachine.branch (Ref.Startup.machine Q L g).toDeferred (lateFragV Q L g)
    (T5.gatedExit Startup.enterOf (sel L g))).next σ0 e with _ | _ | x <;> rw [hx] at hn
  · cases hn
  · cases hn
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hn
  obtain ⟨rfl, -⟩ := hn
  rcases σ0 with s | ⟨j, d⟩
  · obtain ⟨s', -, hs'⟩ := v5_next_inl hx
    have h2 : (dataValCode5 Q L g w).init = .inr ⟨ent, .inr ⟨(), z⟩⟩ := (v5_enter_inr hs'.symm).symm
    exact lateData_init h2
  · obtain ⟨d', hd', hx'⟩ := v5_next_inr hx
    simp only [Sum.inr.injEq, Sigma.mk.injEq] at hx'
    obtain ⟨rfl, hx'⟩ := hx'
    have hx'' := (eq_of_heq hx').symm
    subst hx''
    rcases d with p | ⟨ent0, sd | ⟨u, z0⟩⟩
    · obtain ⟨p', -, hp'⟩ := v5_next_inl (P := Ref.PrologueVals.machine Q L g w)
        (R := fun e => softValCode5 e L g) (exit := fun d => dataExit5 Q L g w d.c) hd'
      have h3 := (v5_enter_inr hp'.symm).symm
      exact soft_init h3
    · obtain ⟨d2, hd2, hx2⟩ := v5_next_inr (P := Ref.PrologueVals.machine Q L g w)
        (R := fun e => softValCode5 e L g) (exit := fun d => dataExit5 Q L g w d.c) hd'
      obtain ⟨rfl, hx3⟩ := Sigma.mk.inj (Sum.inr.inj hx2)
      obtain rfl := (eq_of_heq hx3).symm
      obtain ⟨s', -, hs'⟩ := v5_next_inl (P := softValEx ent L g)
        (R := fun _ : Unit => Ref.Epilogue.machine (epiEntry5 ent (g % L.block)) L g)
        (exit := fun d => epiExit5 d.c) hd2
      exact v5_enter_inr hs'.symm
    · exfalso
      change Epilogue.Site.pc z0.site < 2565 at hpc
      cases z0 with | mk s v => cases s <;> simp [Epilogue.Site.pc, Epilogue.storePc] at hpc; omega

/-- The state before an event of the value thread machine. -/
theorem lateThread_prev {X : Execution} {k : Nat} {e : Event} {x : (lateThread Q L g).D}
    (he : (X.tr g)[k]? = some e)
    (hs : V5.Frame.stateAt (lateThread Q L) X g (k + 1) = some (some x)) :
    ∃ σ, V5.Frame.stateAt (lateThread Q L) X g k = some (some σ) ∧
      (lateThread Q L g).next σ e = some (some x) := by
  rw [V5.Frame.stateAt_succ he] at hs
  rcases h : V5.Frame.stateAt (lateThread Q L) X g k with _ | _ | σ <;> rw [h] at hs
  · cases hs
  · cases hs
  · exact ⟨σ, rfl, hs⟩

/-- **The lane enters the epilogue at its first state**: an epilogue state of the value thread
machine whose previous event is an ordinary event before pc 2565 is the epilogue's first state. -/
theorem epi_first_state (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) {i : Nat} {w : Value}
    {ent : Softmax.Control.Entry} {z : Epilogue.Control.D} {n : Cls → Nat} {e' : Event}
    (hs : V5.Frame.stateAt (lateThread Q L) X g (i + 1) =
      some (some (.inr ⟨.inl (.prologue w), .inr ⟨ent, .inr ⟨(), z⟩⟩⟩, n)))
    (he' : X.get (g, i) = some e') (hpc : e'.pc < 2565) (hu : ∀ f, e'.kind ≠ .ub f) :
    z = {} := by
  obtain ⟨σ, hσ, hn⟩ := lateThread_prev he' hs
  have h1 : e'.pc = (lateThread Q L g).pc σ :=
    Frame5.event_pcU (C := lateThread Q L) (fun g hg => lateThread_sound hp hg) hX he' hσ hu
  dsimp only at hn
  exact first_epi hn (by omega)

/-- **The lane is at the first state of the epilogue before its event `i`**: the value thread
machine's state there and the entry's facts the epilogue's window needs; from the lane's state
after its first `i` events, local steps reach a concrete state of the machine's state whose row
sum (register 1915) and LSE word (register 524) are `.f32` data. -/
structure EpiAt (Q : Params) (L : Launch) (X : Execution) (g i : Nat) : Prop where
  state : ∃ w ent n, V5.Frame.stateAt (lateThread Q L) X g i =
    some (some (.inr ⟨.inl (.prologue w), .inr ⟨ent, .inr ⟨(), {}⟩⟩⟩, n)) ∧
    ent.base = b32 0 ∧ ent.outBase % 4 = 0 ∧ ent.lseBase % 4 = 0
  start : ∀ d t0, V5.Frame.stateAt (lateThread Q L) X g i = some (some d) →
    Run kernel Assumptions.all L g {} ((X.tr g).take i) (some t0) →
    ∃ t1, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0 t1 ∧
      (lateThread Q L g).AtD d t1 ∧ (lateThread Q L g).inv d ∧
      (∃ x, t1.regs 1915 = some x ∧ Ref.Epilogue.D32 x) ∧
      (∃ x, t1.regs 524 = some x ∧ Ref.Epilogue.D32 x)

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.EpilogueEvent -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX.V5.Core (b32)
open PTX PTX.Proof

/-- The epilogue's `o_final` poll (pc 2565) from the native entry registers: the final object
at parity zero. -/
theorem epilogue_final_wait {Q L m g t ins ev o} (hp : Pre Q L m)
    (addr : t.regs Ref.Epilogue.rFinal = some (b32 ((L.sharedBase + Ref.Epilogue.oFinal) % 2^32)))
    (par : t.regs Ref.Epilogue.rZero = some (b32 0)) (hc : kernel.code[2565]? = some ins)
    (hf : Fires 2565 (eventTmpl Assumptions.all L g t ins.op) ev o) :
    RowCert.Wait ev (MbarRow.loc L g Iface.oFinal) 0 := by
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard5.code_mbarWait_5)
  rw [Ref.Epilogue.rFinal_eq] at addr
  rw [Ref.Epilogue.rZero_eq] at par
  have range := hp.sharedRange
  have align := hp.sharedAlignment
  have small : L.sharedBase + Iface.oFinal < 2^32 := by
    change L.sharedBase+213328 < 2^32
    unfold sharedBytes at range; omega
  change t.regs 624 = some (b32 ((L.sharedBase+Iface.oFinal)%2^32)) at addr
  rw [Nat.mod_eq_of_lt small] at addr
  have loc : mbarLoc L g t 624 0 = .ok (MbarRow.loc L g Iface.oFinal) := by
    apply V5.Core.mbarLoc_b32 addr small
    unfold Iface.oFinal; omega
  exact Export.V5Ops.fires_wait_exact (by rfl) loc (V5.Core.readBits_b32 (a := 0) par (by decide))
    hf

/-- The epilogue's poll at pc 2565, from a native epilogue state there. -/
theorem epilogue_wait_shape {Q L m g e d t ins ev o} (hp : Pre Q L m)
    (ht : Ref.Epilogue.AtD e L g d t) (pc : d.site.pc = 2565) (hc : kernel.code[2565]? = some ins)
    (hf : Fires 2565 (eventTmpl Assumptions.all L g t ins.op) ev o) :
    RowCert.Wait ev (MbarRow.loc L g Iface.oFinal) 0 := by
  obtain ⟨s,v⟩ := d
  have wait : s = .wait := by
    by_contra ne
    exact Epilogue.final_only s ne pc
  subst wait
  obtain ⟨-,-,-,-,⟨-,-,addr,par⟩⟩ := ht
  exact epilogue_final_wait hp addr par hc hf

/-- The state of a thread at an epilogue event, with the entry it carries. -/
theorem epilogue_occ_entry {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (he : Occurs L X g k ev)
    (nu : ∀ f, ev.kind≠.ub f) (lo : 2565≤ev.pc) (hi : ev.pc<2853) :
    ∃ w e d n t ins u, V5.Frame.stateAt (thread Q L) X g k = some (some (epiState w e d n)) ∧
      Ref.Epilogue.AtD (epiEntry e (g%L.block)) L g d t ∧
      Epilogue.Control.Inv (epiEntry e (g%L.block)) (g%L.block) d ∧ ev.pc=d.site.pc ∧
      kernel.code[d.site.pc]?=some ins ∧ Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op)
        ev u := by
  have hg := he.lt hX
  obtain ⟨s,hs,pc,t,ins,u,ht,hI,hc,fire⟩ := he.site hp hX hf nu
  have inv := ((hf g hg k).2 _ hs (prefix_ub_zero hs (he.noUb hX))).1
  obtain ⟨w,e,d,n,rfl⟩ := (pc ▸ state_role s).epilogue lo hi inv
  exact ⟨w,e,d,n,t,ins,u,hs,ht,inv,pc,hc,fire⟩

theorem epilogue_event_entry {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (he : X.get (g,k)=some ev)
    (nu : ∀ f, ev.kind≠.ub f) (lo : 2565≤ev.pc) (hi : ev.pc<2853) :
    ∃ w e d n t ins u, V5.Frame.stateAt (thread Q L) X g k = some (some (epiState w e d n)) ∧
      Ref.Epilogue.AtD (epiEntry e (g%L.block)) L g d t ∧
      Epilogue.Control.Inv (epiEntry e (g%L.block)) (g%L.block) d ∧ ev.pc=d.site.pc ∧
      kernel.code[d.site.pc]?=some ins ∧ Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op)
        ev u :=
  epilogue_occ_entry hp hX hf (.inl he) nu lo hi

theorem epilogue_occ {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (he : Occurs L X g k ev)
    (nu : ∀ f, ev.kind≠.ub f) (lo : 2565≤ev.pc) (hi : ev.pc<2853) :
    ∃ ent d t ins u, Ref.Epilogue.AtD ent L g d t ∧ ev.pc=d.site.pc ∧
      kernel.code[d.site.pc]?=some ins ∧ Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op)
        ev u := by
  obtain ⟨_,e,d,_,t,ins,u,_,ht,_,pc,hc,fire⟩ := epilogue_occ_entry hp hX hf he nu lo hi
  exact ⟨_,d,t,ins,u,ht,pc,hc,fire⟩

theorem epilogue_event {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (he : X.get (g,k)=some ev)
    (nu : ∀ f, ev.kind≠.ub f) (lo : 2565≤ev.pc) (hi : ev.pc<2853) :
    ∃ ent d t ins u, Ref.Epilogue.AtD ent L g d t ∧ ev.pc=d.site.pc ∧
      kernel.code[d.site.pc]?=some ins ∧ Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op)
        ev u :=
  epilogue_occ hp hX hf (.inl he) nu lo hi

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.PrologueEvent -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof

/-- The prologue state that fires an occurring event: the concrete state is
`Ref.Prologue.AtD`. -/
theorem prologue_occ5 {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (he : Occurs L X g k ev)
    (hu : ∀ f, ev.kind≠.ub f) (lo : 27<ev.pc) (hi : ev.pc<574) :
    ∃ w d t ins u, Ref.Prologue.AtD Q L g w d t ∧
      Prologue.Control.Inv (g%L.block) d ∧ ev.pc=d.site.pc ∧ kernel.code[d.site.pc]?=some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) ev u ∧ g%L.block<128 ∧
      Prologue.History Q L g d (proCounts L g fun c => ((X.tr g).take k).countP (cls c)) := by
  have hg := he.lt hX
  obtain ⟨s,hs,pc,t,ins,u,ht,inv,hc,fire⟩ := he.site hp hX hf hu
  obtain ⟨w,d,n,rfl⟩ := (pc ▸ state_role s).prologue lo hi
  obtain ⟨warp,hist⟩ := ((hf g hg k).2 _ hs (prefix_ub_zero hs (he.noUb hX))).2
  have eq : n = fun c => ((X.tr g).take k).countP (cls c) := funext (fcount hs)
  exact ⟨w,d,t,ins,u,ht,inv.1.1,pc,hc,fire,warp,eq ▸ hist⟩

/-- `prologue_occ5` for a recorded event. -/
theorem prologue_event5 {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (he : X.get (g,k)=some ev)
    (hu : ∀ f, ev.kind≠.ub f) (lo : 27<ev.pc) (hi : ev.pc<574) :
    ∃ w d t ins u, Ref.Prologue.AtD Q L g w d t ∧
      Prologue.Control.Inv (g%L.block) d ∧ ev.pc=d.site.pc ∧ kernel.code[d.site.pc]?=some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) ev u ∧ g%L.block<128 ∧
      Prologue.History Q L g d (proCounts L g fun c => ((X.tr g).take k).countP (cls c)) :=
  prologue_occ5 hp hX hf (.inl he) hu lo hi

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.Staged.Alloc -/

section

public section

/-! # The allocation's store writes column 0, and it is the only early store

`early_write`: a store of a thread with at most one barrier-0 event before it is the allocation's
store of a CTA's thread 0, its second event, and it writes the 32-bit word 0 at the CTA's shared
base. From the first stage of the following and barrier 0's first two instances only (no
`BaseRead`):

* by the startup's shape, an early store is fired from the `allocWr` state, which only the
  `alloc` state of a thread of warp 0's lane 0 steps into, and that is the thread's first state
  (`allocWr_at`);
* the allocation is lane 0 of a `cta_group::1` record of the CTA's Tensor Memory history
  (`alloc_record`);
* no record precedes it (`alloc_head`): the lane-0 event of an earlier record is a resource event
  of a thread of the CTA; before that thread's first barrier-0 event it is that thread's
  allocation (the startup's shape), so the allocation itself; after it, the allocation is before
  it by barrier 0's first instance (`bar0_before`); either way `ObjectCoherent.not_precedes`
  excludes the order;
* the history's first record allocates from the empty allocator, so at column 0
  (`perform_alloc`), and the stored word is the allocator's column (`Consistent.tmemPairResult`).
 -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX.V5.Core (b32)
open PTX PTX.Proof Tmem.Pair
open PTX.Kernels.InklingRelDecode

noncomputable section

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- A startup state that a startup step enters is that step's successor. -/
theorem enter_eq {s' t : Startup.D}
    (h : V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s' = .inl t) : s' = t := by
  unfold V5.SiteMachine.enter at h
  split at h
  · cases h
  · exact Sum.inl.inj h

/-- The thread machine's step into a startup state is a startup step. -/
theorem pred_start {σ : (thread Q L g).D} {e : Event} {t : Startup.D} {n' : Cls → Nat}
    (h : (thread Q L g).next σ e = some (some (.inl t, n'))) :
    ∃ s n, σ = (.inl s, n) ∧ Startup.succ L g s e = some (some t) := by
  obtain ⟨x, n⟩ := σ
  rcases x with s | y
  · rw [next_start] at h
    rcases hs : Startup.succ L g s e with _ | _ | s'
    · rw [hs] at h; cases h
    · rw [hs] at h; cases h
    · rw [hs] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨s, n, rfl, by rw [← enter_eq h.1]; exact hs⟩
  · obtain ⟨⟨y', hy⟩, -⟩ := next_role h
    simp at hy

/-- The startup's state before position `k + 1`, when the state at `k + 1` is a startup state. -/
theorem prev_start {k : Nat} {t : Startup.D}
    {n' : Cls → Nat} (hk : k < (X.tr g).length)
    (h : V5.Frame.stateAt (thread Q L) X g (k + 1) = some (some (.inl t, n'))) :
    ∃ s n e, V5.Frame.stateAt (thread Q L) X g k = some (some (.inl s, n)) ∧
      X.get (g, k) = some e ∧ Startup.succ L g s e = some (some t) := by
  obtain ⟨e, he⟩ : ∃ e, (X.tr g)[k]? = some e := ⟨_, List.getElem?_eq_getElem hk⟩
  rw [V5.Frame.stateAt_succ he] at h
  cases hk0 : V5.Frame.stateAt (thread Q L) X g k with
  | none => rw [hk0] at h; cases h
  | some o =>
    cases o with
    | none => rw [hk0] at h; cases h
    | some σ =>
      rw [hk0] at h
      obtain ⟨s, n, rfl, hs⟩ := pred_start (σ := σ) h
      exact ⟨s, n, e, rfl, he, hs⟩

/-- **The allocation's state is a thread's first state**, of warp 0. -/
theorem alloc_at {k : Nat} {s : Startup.D}
    {n : Cls → Nat} (hk : k ≤ (X.tr g).length) (hs : s.site = .alloc)
    (h : V5.Frame.stateAt (thread Q L) X g k = some (some (.inl s, n))) :
    k = 0 ∧ g % L.block < 32 := by
  cases k with
  | zero =>
    refine ⟨rfl, ?_⟩
    rw [V5.Frame.stateAt_zero] at h
    rw [thread_init_eq] at h
    have h2 := congrArg Prod.fst (Option.some.inj (Option.some.inj h))
    have h3 := Sum.inl.inj h2
    by_contra hw
    unfold Startup.init at h3
    simp only [hw, ↓reduceIte] at h3
    rw [← h3] at hs
    cases hs
  | succ k0 =>
    exfalso
    obtain ⟨s0, n0, e0, -, -, hsu⟩ := prev_start (by omega) h
    obtain ⟨site, tm, x, bw⟩ := s0
    cases site <;> simp only [Startup.succ] at hsu <;>
      (repeat' split at hsu) <;> simp only [Option.some.injEq, reduceCtorEq] at hsu <;>
      (try subst hsu) <;> simp_all

/-- **The allocation's store is the second event of a thread of warp 0's lane 0.** -/
theorem allocWr_at {k : Nat} {s : Startup.D}
    {n : Cls → Nat} (hk : k ≤ (X.tr g).length) (hs : s.site = .allocWr)
    (h : V5.Frame.stateAt (thread Q L) X g k = some (some (.inl s, n))) :
    k = 1 ∧ g % L.block = 0 ∧
      ∃ s0 n0, V5.Frame.stateAt (thread Q L) X g 0 = some (some (.inl s0, n0)) ∧
        s0.site = .alloc := by
  cases k with
  | zero =>
    exfalso
    rw [V5.Frame.stateAt_zero] at h
    rw [thread_init_eq] at h
    have h2 := congrArg Prod.fst (Option.some.inj (Option.some.inj h))
    have h3 := Sum.inl.inj h2
    unfold Startup.init at h3
    split at h3 <;> (rw [← h3] at hs; cases hs)
  | succ k0 =>
    obtain ⟨s0, n0, e0, h0, -, hsu⟩ := prev_start (by omega) h
    obtain ⟨site, tm, x, bw⟩ := s0
    have hal : site = .alloc ∧ laneOf L g = 0 := by
      cases site <;> simp only [Startup.succ] at hsu <;>
        (repeat' split at hsu) <;> simp only [Option.some.injEq, reduceCtorEq] at hsu <;>
        (try subst hsu) <;> simp_all
    obtain ⟨rfl, hl⟩ := hal
    obtain ⟨rfl, hw⟩ := alloc_at (by omega) rfl h0
    refine ⟨rfl, ?_, _, _, h0, rfl⟩
    unfold laneOf at hl
    omega

/-- **The allocation of a CTA's thread 0 is a record of the CTA's history**, with the
allocation as its lane 0 (the first tree's `alloc_record`). -/
theorem alloc_record (hX : Consistent L kernel Assumptions.all m X) {cta k pc : Nat}
    {dst : Option Loc} {act : Tmem.Request} (hb : 0 < L.block)
    (he : X.get (cta * L.block, k) = some ⟨pc, .tc (.resource .one dst act)⟩)
    (hk : k + 1 < (X.tr (cta * L.block)).length) :
    ∃ r ∈ X.tmemHistory cta, r.own.event L 0 = (cta * L.block, k) := by
  obtain ⟨ws, hws, q, hq, lane, hl⟩ :=
    hX.tmemPairBlocking.covered ⟨pc, _, _, _, he, by cases act <;> simp⟩ hk
  rcases hws with ⟨cta', x, hx, -, rfl⟩ | ⟨p, hp, rfl⟩
  · rw [List.mem_singleton.mp hq] at hl
    obtain ⟨hval, hown, -⟩ := hX.tmemPair.1 cta'
    have hv := (hval x hx).2.2
    obtain ⟨h1, -, -⟩ := WarpRequest.event_props hv lane
    rw [hl] at h1
    have hcx : x.own.cta = cta := by
      rw [← h1]
      exact Nat.mul_div_cancel cta hb
    have hcc : cta' = cta := (hown x hx).symm.trans hcx
    subst hcc
    simp only [WarpRequest.event, Prod.mk.injEq] at hl
    obtain ⟨hl1, hl2⟩ := hl
    rw [hcx] at hl1
    have hlane : lane = 0 := by
      ext
      simp only [Fin.val_zero]
      omega
    subst hlane
    refine ⟨x, hx, ?_⟩
    simp only [WarpRequest.event, Fin.val_zero, Prod.mk.injEq]
    exact ⟨by rw [hcx]; omega, hl2⟩
  · exfalso
    obtain ⟨⟨-, hv1, hv2, -⟩, -⟩ := hX.tmemPair.2.1 p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · have h := hv1.2.2.1 lane
      rw [hl, he] at h
      simp at h
    · have h := hv2.2.2.1 lane
      rw [hl, he] at h
      simp at h

/-- **No record precedes the allocation of a CTA's thread 0 in the CTA's history.** -/
theorem alloc_head (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    {cta pc : Nat} {dst : Option Loc} {act : Tmem.Request} {r : Requests}
    (hr : r ∈ X.tmemHistory cta) (hg : cta * L.block < L.threads)
    (hwi : r.own.event L 0 = (cta * L.block, 0))
    (he : X.get (cta * L.block, 0) = some ⟨pc, .tc (.resource .one dst act)⟩) :
    ∃ rest, X.tmemHistory cta = r :: rest := by
  have hbk : L.block = 256 := hp.block
  have hb : 0 < L.block := by omega
  obtain ⟨l, hl, hlr⟩ := List.getElem_of_mem hr
  rcases Nat.eq_zero_or_pos l with rfl | hpos
  · cases hH : X.tmemHistory cta with
    | nil => simp [hH] at hl
    | cons x rest =>
      refine ⟨rest, ?_⟩
      simp only [hH, List.getElem_cons_zero] at hlr
      rw [hlr]
  · exfalso
    obtain ⟨x, hx0⟩ : ∃ x, (X.tmemHistory cta)[0]? = some x :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hx : x ∈ X.tmemHistory cta := List.mem_of_getElem? hx0
    obtain ⟨-, -, hv⟩ := (hX.tmemPair.1 cta).1 x hx
    have hown : x.own.cta = cta := (hX.tmemPair.1 cta).2.1 x hx
    have hget := hv.2.2.1 0
    obtain ⟨h1, h2, h3⟩ := WarpRequest.event_props hv 0
    have hP : Precedes L X cta (x.own.event L 0) (cta * L.block, 0) :=
      ⟨0, l, x, r, hx0, by rw [List.getElem?_eq_getElem hl, hlr], hpos, ⟨0, rfl⟩, ⟨0, hwi⟩⟩
    have hev : x.own.event L 0 = (cta * L.block + x.own.warp * 32, x.own.indices 0) := by
      simp [WarpRequest.event, hown]
    rw [hev] at hget h1 h2 h3 hP
    simp only at h1 h2 h3
    generalize hh : cta * L.block + x.own.warp * 32 = h at hget h1 h2 h3 hP
    generalize hi : x.own.indices 0 = i at hget h1 h2 h3 hP
    have hil : i < (X.tr h).length := (List.getElem?_eq_some_iff.mp hget).1
    have hcta0 : cta * L.block / L.block = cta := Nat.mul_div_cancel cta hb
    by_cases hc : c0 X h i = 0
    · -- before its thread's first barrier: the allocation of a thread of warp 0, at position 0
      obtain ⟨s, n, hσ, hs, -, hE⟩ := early_at (Q := Q) hp hX hget (by simp) (by omega)
      have hsite : s.site = .alloc := by
        obtain ⟨site, tm, xx, bw⟩ := s
        simp only at hs ⊢
        rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp only [Startup.Ev] at hE
        · rfl
        · obtain ⟨col, -, hE⟩ := hE; simp at hE
        · simp at hE
        · obtain ⟨_, _, hE, _⟩ := hE; simp at hE
        · simp at hE
      obtain ⟨rfl, hl32⟩ := alloc_at hil.le hsite hσ
      have hw0 : x.own.warp = 0 := by omega
      rw [hw0] at hh
      simp only [Nat.zero_mul, Nat.add_zero] at hh
      subst hh
      exact hX.object.not_precedes hP .refl
    · -- after it: the allocation is before the event by barrier 0's first instance
      have hsame : SameCta L (cta * L.block) h := ⟨hg, h3, by rw [hcta0, h1, hown]⟩
      have hc1 : c0 X (cta * L.block) (0 + 1) = 0 := by
        rw [c0_succ (show (X.tr (cta * L.block))[0]? = _ from he)]
        simp [c0, Execution.isBarId]
      have hbc : baseCausality L X (cta * L.block, 0) (h, i) :=
        bar0_before (Q := Q) hp hX hsame hil (by omega) (by omega)
      have e1 : stageCausality L X (.thread (cta * L.block, 0), true)
          (.thread (h, i), false) :=
        .inr (.inl ⟨rfl, rfl, _, _, rfl, rfl, hbc⟩)
      have e2 : stageCausality L X (.thread (h, i), false) (.thread (h, i), true) :=
        .inl (.inl ⟨rfl, rfl, rfl, ⟨_, hget⟩⟩)
      exact hX.object.not_precedes hP (.tail (.single e1) e2)

/-- **An early store is the allocation's store of a CTA's thread 0, and it writes the word 0 at
the CTA's shared base.** -/
theorem early_write (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) {k pc : Nat}
    {a : Acc} {bs : List Byte} (hget : X.get (g, k) = some ⟨pc, .wr a bs⟩) (hc : c0 X g k ≤ 1) :
    k = 1 ∧ g % L.block = 0 ∧
      a = { loc := ⟨.shared, g / L.block, L.sharedBase⟩, size := 4 } ∧
      bs = (b32 0).toBytes := by
  have hg : g < L.threads := V5.Frame.lt_of_get hX hget
  have hbk : L.block = 256 := hp.block
  have hklt : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp hget).1
  obtain ⟨s, n, hσ, hs, -, hE⟩ := early_at (Q := Q) hp hX hget (by simp) hc
  have hsite : s.site = .allocWr := by
    obtain ⟨site, tm, xx, bw⟩ := s
    simp only at hs ⊢
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp only [Startup.Ev] at hE
    · simp at hE
    · rfl
    · simp at hE
    · obtain ⟨_, _, hE, _⟩ := hE; simp at hE
    · simp at hE
  have hE' := hE
  obtain ⟨site, tm, xx, bw⟩ := s
  simp only at hsite
  subst hsite
  simp only [Startup.Ev] at hE'
  obtain ⟨col, -, hE'⟩ := hE'
  simp only [Event.mk.injEq, Kind.wr.injEq] at hE'
  obtain ⟨-, rfl, rfl⟩ := hE'
  obtain ⟨rfl, hg0, s0, n0, h0, hs0⟩ := allocWr_at hklt.le rfl hσ
  refine ⟨rfl, hg0, rfl, ?_⟩
  -- the allocation event at position 0
  have hu0 : ∀ f, ∀ e0, X.get (g, 0) = some e0 → e0.kind ≠ .ub f := by
    intro f e0 h0' hk
    obtain ⟨pc0, kd⟩ := e0
    simp only at hk
    subst hk
    have := Frame5.ub_last hX h0' hget
    omega
  obtain ⟨e0, he0⟩ : ∃ e0, X.get (g, 0) = some e0 :=
    ⟨_, List.getElem?_eq_getElem (show 0 < (X.tr g).length by omega)⟩
  have hE0 := start_ev hp hX he0 h0 (fun f => hu0 f e0 he0)
  obtain ⟨site0, tm0, x0, bw⟩ := s0
  simp only at hs0
  subst hs0
  simp only [Startup.Ev] at hE0
  subst hE0
  obtain ⟨cta, hcta⟩ : ∃ cta, g = cta * L.block := ⟨g / L.block, by
    have := Nat.div_add_mod g L.block
    rw [Nat.mul_comm] at this
    omega⟩
  subst hcta
  have hcd : cta * L.block / L.block = cta := Nat.mul_div_cancel cta (by omega)
  obtain ⟨r, hr, hwi⟩ := alloc_record hX (by omega) he0 (by omega)
  obtain ⟨rest, hh⟩ := alloc_head (Q := Q) hp hX hr hg hwi he0
  obtain ⟨base, hwa⟩ : ∃ base, r.action = .alloc 512 base := by
    obtain ⟨-, hreq, hv⟩ := (hX.tmemPair.1 cta).1 r hr
    have hev := hv.2.2.1 0
    rw [hwi, he0] at hev
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq,
      TcKind.resource.injEq] at hev
    obtain ⟨-, -, -, haction⟩ := hev
    exact Tmem.Action.request_eq_alloc (hreq.trans haction.symm)
  have hbase : base = 0 := by
    have hrun := (hX.tmemPair.1 cta).2.2
    rw [hh] at hrun
    by_contra hc'
    apply hrun
    simp [runRequests, hwa, perform_alloc, hc']
  subst hbase
  exact hX.tmemPairResult (cta * L.block, 0) _ .one _ 512 he0 cta r 0 hr hwi hwa _ _ _ hget

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.FollowStartup -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX.V5.Core (b32)
open PTX PTX.Proof

noncomputable section
variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat}

private theorem start_active {s t : Startup.D} {e : Event}
    (h : Startup.succ L g s e = some (some t)) : Startup.enterOf s = none := by
  obtain ⟨site,tm,x,w⟩ := s
  cases site <;> first | rfl | cases h

private theorem no_shfl_to_start {s t : Startup.D} {e : Event}
    (hs : Startup.succ L g s e = some (some t)) (ht : Startup.enterOf t = none)
    (shape : Execution.isShfl e = true → Startup.Ev L g s e) : Execution.isShfl e = false := by
  cases sh : Execution.isShfl e with
  | false => rfl
  | true =>
    have ev := shape sh
    obtain ⟨site,tm,x,w⟩ := s
    cases site <;> simp only [Startup.Ev] at ev
    all_goals try first | (solve | subst ev; cases sh) |
      (solve | obtain ⟨_,_,rfl⟩ := ev; cases sh) |
      (solve | obtain ⟨_,_,rfl,-⟩ := ev; cases sh) | (solve | cases hs)
    obtain ⟨recv,ok,rfl⟩ := ev
    simp only [Startup.succ] at hs
    split at hs <;> cases hs
    cases ht

/-- A live startup position precedes its lane's first shuffle. This direction uses
the shape of ordinary events, including the shuffle's transition into a role. -/
theorem startup_ordinal (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    {t : Startup.D} {n} (hk : k ≤ (X.tr g).length) (ht : Startup.enterOf t = none)
    (live : V5.Frame.stateAt (thread Q L) X g k = some (some (.inl t,n))) :
    ((X.tr g).take k).countP Execution.isShfl = 0 := by
  induction k generalizing t n with
  | zero => simp
  | succ k ih =>
    obtain ⟨s,n,e,hs,he,hn⟩ := prev_start (by omega) live
    have ord := ih (by omega) (start_active hn) hs
    have clear := no_shfl_to_start hn ht fun sh => start_ev hp hX he hs (by
      rintro f hf
      obtain ⟨pc,kd⟩ := e
      cases hf
      cases sh)
    change (X.tr g)[k]? = some e at he
    simp [List.take_add_one,he,ord,clear]

/-- No event stops a reached startup state. A shuffle that could otherwise
stop on a non-word receives the first source lane's warp index. -/
theorem startup_no_stop (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    {s : Startup.D} {n} {e : Event} (he : X.get (g,k) = some e)
    (live : V5.Frame.stateAt (thread Q L) X g k = some (some (.inl s,n))) :
    Startup.succ L g s e ≠ some none := by
  by_cases sh : s.site = .shfl
  · obtain ⟨pc,kd⟩ := e
    cases kd <;> simp only [Startup.succ,sh] <;> try trivial
    have ev := start_ev hp hX he live (by simp)
    rw [Startup.Ev,sh] at ev
    obtain ⟨recv,ok,eq⟩ := ev
    cases eq
    have hk : k < (X.tr g).length := by
      by_contra! h
      change (X.tr g)[k]? = some _ at he
      rw [List.getElem?_eq_none h] at he
      cases he
    have active : Startup.enterOf s = none := by simp [Startup.enterOf,sh]
    have word := startup_recv hp hX he (startup_ordinal hp hX hk.le active live)
    rw [word]
    simp [b32]
  · intro stop
    obtain ⟨site,tm,x,w⟩ := s
    cases site <;> simp only [Startup.succ] at stop
    all_goals repeat' first | (solve | cases stop) | (solve | exact sh rfl) | split at stop

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.FollowControl -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof

noncomputable section

private def active {Q L g} : (thread Q L g).D → Prop
  | (.inl _,_) => True
  | (.inr ⟨.inl (.dispatch ..),d⟩,_) => WorkerActive d
  | (.inr ⟨.inl (.prologue _),d⟩,_) => DataActive d
  | (.inr ⟨.inr _,_⟩,_) => False

private theorem enter_active {Q L g} (s : Startup.D) (n : Cls → Nat) : active
    (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s,n) := by
  obtain ⟨site,tm,x,w⟩ := s
  cases site <;> try trivial
  rename_i r
  cases r
  · exact nofun
  · exact ⟨nofun,nofun⟩

private theorem active_step {Q L m X g k} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) {s : (thread Q L g).D} {e}
    (he : X.get (g,k) = some e) (hs : V5.Frame.stateAt (thread Q L) X g k = some (some s))
    (h : active s) : AdvancesIn active ((thread Q L g).next s e) := by
  obtain ⟨s,n⟩ := s
  rcases s with s | ⟨r,d⟩
  · rw [next_start]
    exact advances_map (startup_no_stop hp hX he hs) (fun _ => enter_active ..)
  rcases r with r | r
  · cases r with
    | dispatch w x =>
      have next := worker_advances d e h
      change AdvancesIn active ((((workerCode5 Q L g w x).next d e).map
        (Option.map (fun t => Sum.inr ⟨.inl (.dispatch w x),t⟩))).map
          (Option.map fun t => (t,V5.SiteMachine.bump cls n e)))
      rcases hn : (workerCode5 Q L g w x).next d e with _ | _ | t <;> rw [hn] at next <;> exact next
    | prologue w =>
      have next := data_advances d e h
      change AdvancesIn active ((((dataCode5 Q L g w).next d e).map
        (Option.map (fun t => Sum.inr ⟨.inl (.prologue w),t⟩))).map
          (Option.map fun t => (t,V5.SiteMachine.bump cls n e)))
      rcases hn : (dataCode5 Q L g w).next d e with _ | _ | t <;> rw [hn] at next <;> exact next
  · exact h.elim

/-- The control machine follows all seven fragments, for every value of the shared
words. Establish this before interpreting any load across threads. -/
theorem control_tracked {Q L m X} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) :
    V5.Frame.Tracked (thread Q L) X := by
  apply Frame5.tracked_of_followed (J := fun _ => active) (Frame5.inductive_lex (fun _ => 0))
  · intro g _
    exact enter_active ..
  · intro g k d e he hs act _
    have good := active_step hp hX he hs act
    unfold Frame5.StepGood
    rcases hn : (thread Q L g).next d e with _ | _ | t <;> rw [hn] at good
    · exact ⟨nofun,fun _ => nofun⟩
    · exact good.elim
    · exact ⟨nofun,fun d eq => by cases eq; exact good⟩

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.FinalPrefix -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5
noncomputable section

abbrev finalPos {Q L g} (s : (thread Q L g).D) := Lib.afterFinal ((thread Q L g).pc s)

private theorem startup_clear (s : Startup.Site) :
    Lib.afterFinal s.pc = 0 ∧ Lib.finalSync s.pc = false := by
  cases s <;> first | decide | (rename_i r; cases r <;> decide)

private theorem enter_phase {Q L g} (s : Startup.D) (n : Cls → Nat) :
    finalPos (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s,n) = 0 := by
  obtain ⟨s,t,x,w⟩ := s
  cases s <;> first | rfl | (rename_i r; cases r <;> rfl)

private theorem phase_next {Q L g} {s sn : (thread Q L g).D} {ev}
    (hn : (thread Q L g).next s ev = some (some sn)) :
    finalPos sn = finalPos s + (Lib.finalSync ((thread Q L g).pc s)).toNat := by
  obtain ⟨s,n⟩ := s
  obtain ⟨sn,nn⟩ := sn
  obtain ⟨step,_⟩ := thread_counted_next hn
  rcases s with s | ⟨r,s⟩
  · obtain ⟨_,_,rfl⟩ := thread_start_next step
    rw [enter_phase]
    change 0 = Lib.afterFinal s.site.pc + (Lib.finalSync s.site.pc).toNat
    simp [(startup_clear s.site).1,(startup_clear s.site).2]
  · obtain ⟨_,sub,rfl⟩ := thread_role_next step
    rcases r with r | r
    · cases r with
      | dispatch w x => exact worker_final_next sub
      | prologue w => exact data_final_next sub
    · cases sub

private def phaseTable (Q L) : RoleTable (thread Q L) where
  J _ _ := True
  Ev g s e := e.pc = (thread Q L g).pc s

/-- The phase is the exact count on the trace before this state. This induction
uses only tracking of the control machine, including at worker dispatch. -/
theorem final_prefix {Q L m X g k s} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hg : g < L.threads)
    (nu : NoUbBefore X g k) (hs : V5.Frame.stateAt (thread Q L) X g k = some (some s)) :
    ((X.tr g).take k).countP (fun e => Lib.finalSync e.pc) = finalPos s := by
  apply RoleTable.countInvU (T := phaseTable Q L) (fun g hg => thread_sound hp hg) hX
    (S := fun g => g < L.threads) _ _ hg (fun e => Lib.finalSync e.pc)
    (P := fun d n => n = finalPos d) _ _ k _ nu hs
  · exact ⟨fun _ _ _ _ _ _ _ _ _ _ hc fire _ => EventFrame.fires_source_pc fire⟩
  · exact fun g hg k => ⟨control_tracked hp hX g k hg,fun _ _ => trivial⟩
  · exact (enter_phase ..).symm
  · intro d e dn n _ _ hit prev step _
    rw [phase_next step,←prev]
    change e.pc = _ at hit
    simp only [hit]
    cases Lib.finalSync ((thread Q L g).pc d) <;> rfl

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.ReferenceInduction -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

/-- Induction on the observed prefix of a continuously counted thread. In the
successor case the zero global fault count excludes a faulting event. -/
theorem reference_induction {Q L X g} (P : (thread Q L g).D → Prop)
    (start : P (thread Q L g).init)
    (step : ∀ {k s ev sn}, X.get (g,k)=some ev → V5.Frame.stateAt (thread Q L) X g k=some (some s) →
      (∀ f, ev.kind≠.ub f) → P s → (thread Q L g).next s ev=some (some sn) → P sn)
    {j s} (bound : j≤(X.tr g).length) (hs : V5.Frame.stateAt (thread Q L) X g j=some (some s))
    (clear : s.2 .ub=0) : P s := by
  induction j generalizing s with
  | zero => rw [stateAt_zero] at hs; cases hs; exact start
  | succ j ih =>
    have ev := List.getElem?_eq_getElem (l := X.tr g) (i := j) (by omega)
    rw [stateAt_succ ev] at hs
    rcases prev : V5.Frame.stateAt (thread Q L) X g j with _|_|old <;> rw [prev] at hs <;>
      try solve | cases hs
    obtain ⟨_,cnt⟩ := thread_counted_next hs
    rw [cnt] at clear
    apply step ev prev _ (ih (by omega) prev (zero_before_bump clear)) hs
    intro f fault
    change _ + (if cls .ub _ then 1 else 0)=0 at clear
    simp [cls,fault] at clear

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.SoftSite -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof

/-- The role state at a nonfaulting event of the Softmax interior. -/
theorem at_site_inv {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ev)
    (clean : ∀ f, ev.kind≠.ub f) (lo : 574<ev.pc) (hi : ev.pc<2331) :
    ∃ w ent d n, V5.Frame.stateAt (thread Q L) X g k=some (some (softState w ent d n)) ∧
      Softmax.Control.Inv ent (g % L.block) d ∧ ev.pc=d.site.pc := by
  have nu : ∀ pc f, ev ≠ ⟨pc,.ub f⟩ := fun _ f eq => clean f (congrArg Event.kind eq)
  obtain ⟨s,hs,_⟩ := Frame5.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX he nu ⟨control_tracked hp hX g k (V5.Frame.lt_of_get hX he),fun _ _ => trivial⟩
  obtain ⟨_, _, _, _, hinv, _, hfire⟩ :=
    Frame5.fired_siteU (fun g hg => thread_sound hp hg) hX he hs clean
  have loc := EventFrame.fires_source_pc hfire
  obtain ⟨w,ent,d,n,rfl⟩ := (loc ▸ state_role s).softmax lo hi
  exact ⟨w, ent, d, n, hs, hinv.1, loc⟩

/-- The role state at a nonfaulting event of the Softmax interior. -/
theorem at_site {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ev)
    (clean : ∀ f, ev.kind≠.ub f) (lo : 574<ev.pc) (hi : ev.pc<2331) :
    ∃ w ent d n, V5.Frame.stateAt (thread Q L) X g k=some (some (softState w ent d n)) ∧
      ev.pc=d.site.pc := by
  obtain ⟨w, ent, d, n, hs, _, hpc⟩ := at_site_inv hp hX he clean lo hi
  exact ⟨w, ent, d, n, hs, hpc⟩

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.DataStart -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

structure LaunchCounts (n : Cls → Nat) (bars : Nat) : Prop where
  visit : ∀ p, 27≤p → n (.atPc p)=0
  arrival : ∀ l, n (.arrivalTo l)=0
  copy : ∀ l, n (.issueTo l)=0
  poll : ∀ p, 27≤p → n (.poll p)=0
  first : n (.bar 0)=bars
  second : n (.bar 1)=0

theorem launch_counts_init {L g} :
    LaunchCounts (fun _ => 0) (Startup.barriers (Startup.init L g).site) := by
  refine ⟨by simp,by simp,by simp,by simp,?_,rfl⟩
  unfold Startup.init
  split <;> rfl

theorem launch_counts_step {L g d dn n ev} (prev : LaunchCounts n (Startup.barriers d.site))
    (shape : Startup.Ev L g d ev) (move : Startup.succ L g d ev=some (some dn)) :
    LaunchCounts (V5.SiteMachine.bump cls n ev) (Startup.barriers dn.site) := by
  obtain ⟨⟨pc,arr,copy,one⟩,phase⟩ := Startup.startup_ledger shape move
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro p h
    simp [V5.SiteMachine.bump,cls,prev.visit p h,show ev.pc≠p by omega]
  · intro l
    simp [V5.SiteMachine.bump,cls,prev.arrival,arr]
  · intro l
    simp [V5.SiteMachine.bump,cls,prev.copy,copy]
  · intro p h
    have off : V5.okPollAt p ev=false := by
      have ne : ev.pc≠p := by omega
      cases ev with | mk pc kd =>
        cases kd <;> try rfl
        rename_i yes _ _
        cases yes <;> simp_all [V5.okPollAt]
    simp [V5.SiteMachine.bump,cls,prev.poll p h,off]
  · change n (.bar 0)+(if Execution.isBarId 0 ev then 1 else 0)=_
    rw [prev.first,phase]
    cases Execution.isBarId 0 ev <;> rfl
  · change n (.bar 1)+(if Execution.isBarId 1 ev then 1 else 0)=_
    simp [prev.second,one]

theorem pro_history_start {Q L g n} (start : LaunchCounts n 2) :
    Prologue.History Q L g {} (proCounts L g n) := by
  refine ⟨⟨?_,?_⟩,Prologue.known_init ..,?_,?_,?_,?_,?_⟩
  · intro p lo _; exact (start.visit p (by omega)).le.trans (by decide)
  · intro p lo _ _; exact start.visit p (by omega)
  · intro _ h; cases h
  · intro _ h; cases h
  · intro b; exact (start.arrival _).le.trans (Nat.zero_le _)
  · intro b; exact (start.copy _).le.trans (Nat.zero_le _)
  · exact fun _ => ⟨start.first,start.second⟩

theorem pro_count_bump {L g n ev} :
    proCounts L g (V5.SiteMachine.bump cls n ev) = (proCounts L g n).bump L g ev := by
  have bump (c) : V5.SiteMachine.bump cls n ev c=n c+(cls c ev).toNat := by
    unfold V5.SiteMachine.bump
    cases cls c ev <;> rfl
  simp only [proCounts,Prologue.Counts.bump,bump]
  rfl

end PTX.Kernels.InklingRelDecode.Proof

end
end

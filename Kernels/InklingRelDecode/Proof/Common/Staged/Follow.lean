-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.ControlRoles
public import Kernels.InklingRelDecode.Proof.Dispatch.Meta
public import Kernels.InklingRelDecode.Proof.Loader.Ref
public import Kernels.InklingRelDecode.Proof.Softmax.Sites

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

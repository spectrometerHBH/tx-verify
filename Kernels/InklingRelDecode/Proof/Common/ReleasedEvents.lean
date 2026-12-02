-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Lemmas.V5.Progress.BarPhased
public import Lemmas.V5.Kernel.Next
public import Lemmas.V5.Domain.Trace
import Lemmas.Hw.Step.BarArrival
import Lemmas.Hw.Step.BulkWait
public import Lemmas.V5.Cert.StaticSafe
public import Tactics.KernelRfl
public import Lemmas.V5.Glue
import Lemmas.V5.Arith
public import Lemmas.V5.Progress.Warp
public import Kernels.InklingRelDecode.Assumptions

/-! ## Common.ReleasedEvents -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.ReleasedEvents

open MBarrier AsyncCopy V5.Domain

/-- The class of an instruction's event. -/
inductive NextKind where
  | wait | warp | cluster | bar | reg | alloc | tmem | init | arrive | tensorLoad | tensorStore
  | mma | commit | bulkWait | tcLoad | read | quiet | store | exit | other
  deriving DecidableEq

/-- **The class of an instruction.** -/
@[expose] def opKind : Op → NextKind
  | .ret | .exit => .exit
  | .mem a => match a.kind, a.sem, a.nc with
    | .load, .weak, false | .load, .acquire, false => .read
    | .store, .weak, _ => .store
    | _, _, _ => .other
  | .fence (.proxy ..) | .fenceMbarInit | .bulkCommit | .clcQuery .. => .quiet
  | .mbarInit .. => .init
  | .mbarArrive .. => .arrive
  | .mbarWait .. => .wait
  | .bulkWait .. => .bulkWait
  | .cpTensor .. => .tensorLoad
  | .cpTensorStore .. => .tensorStore
  | .tcCommit .. => .commit
  | .tcMma .. => .mma
  | .tcLd .. | .tcWaitLd => .tcLoad
  | .tcAlloc .. => .alloc
  | .tcDealloc .. | .tcRelinquish .. => .tmem
  | .cluster _ => .cluster
  | .barSync .. | .barSyncN .. | .barArrive .. => .bar
  | .setMaxReg .. => .reg
  | .warp _ => .warp
  | _ => .other

/-- The templates of each kind, apart from undefined behaviour. -/
@[expose] def KindTmpl : NextKind → Tmpl → Prop
  | .exit, m => m = .exit
  | .read, m => ∃ a k, m = .read a k
  | .store, m => ∃ a bs t, m = .write a bs t ∧ a.release = false
  | .quiet, m => (∃ k o t, m = .fenceProxy k o t) ∨ (∃ t, m = .fenceMbarInit t) ∨
    (∃ q r t, m = .clcQuery q r t) ∨ ∃ t, m = .bulkCommit t
  | .init, m => ∃ l c t, m = .mbInit l c t
  | .arrive, m => ∃ l tx t c r s, m = .arrive l tx t c r s
  | .bulkWait, m => ∃ md n t, m = .bulkWait md n t
  | .tensorLoad, m => ∃ a s t, m = .tensorIssue a s t
  | .tensorStore, m => ∃ a s t, m = .tensorStore a s t
  | .commit, m => ∃ s t, m = .tc (.commit s) t
  | .mma, m => ∃ d s acc ms t, m = .tc (.mma d s acc ms) t
  | .tcLoad, m => (∃ a n sh k, m = .tcLd a n sh k) ∨ ∃ t, m = .tc .waitLd t
  | .tmem, m => ∃ grp act t, m = .tc (.resource grp none act) t ∧ ∀ n, act ≠ .alloc n
  | .cluster, m => ∃ op t, m = .cluster op t
  | .bar, m => ∃ id t c md, m = .bar id t c md
  | _, _ => True

/-- **An event of an instruction's class is of its kind.** -/
private theorem opEv_kind {L : Launch} {g : Nat} {op : Op} {m : Tmpl} (h : OpEv L g op m) :
    KindTmpl (opKind op) m := by
  cases op
  case cluster => obtain ⟨t, rfl⟩ := h; exact ⟨_, _, rfl⟩
  case fence f =>
    cases f <;> simp only [OpEv, opKind, KindTmpl] at h ⊢
    obtain ⟨t, rfl⟩ := h; exact .inl ⟨_, _, _, rfl⟩
  case mem a =>
    simp only [OpEv, opKind] at h ⊢
    revert h
    cases a.kind <;> cases a.sem <;> cases a.nc <;> simp [KindTmpl]
    intro x y h _; exact ⟨x, y, h⟩
  all_goals simp only [OpEv, opKind, KindTmpl] at h ⊢
  all_goals first
    | trivial
    | exact .inr h
    | exact .inr (.inr (.inl h))
    | exact .inr (.inr (.inr h))
    | (obtain ⟨t, rfl⟩ := h; simp)
    | (obtain ⟨id, t, c, rfl⟩ := h; exact ⟨_, _, _, _, rfl⟩)

/-- **The template at a concrete state is undefined behaviour or of its instruction's kind.** -/
theorem tmpl_kind {A : List Assumption} {L : Launch} {g : Nat} {t : TState} (op : Op) :
    (∃ f, eventTmpl A L g t op = .ub f) ∨ KindTmpl (opKind op) (eventTmpl A L g t op) := by
  rcases eventTmpl_opTmpl (A := A) (L := L) (g := g) (t := t) op with h | h
  · exact .inl h
  · exact .inr (opEv_kind h)

variable {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- Facts that let a released lane extend the execution under the quiet assumptions. -/
structure Env (L : Launch) (K : Kernel) (A : List Assumption) (mem0 : Mem0)
    (X : Execution) : Prop where
  max : Maximal L K A mem0 X
  noUb : ¬ HasUb X
  wf : Assumption.WfQuiet (fun _ => true) L K mem0 A
  reads : ReadsOrdered L X
  guard : SyncGuarded L K X
  no_release : ∀ e pc a bs, X.get e = some ⟨pc, .wr a bs⟩ → a.release = false
  no_release_rmw : ∀ e pc a o n, X.get e = some ⟨pc, .rmw a o n⟩ → a.release = false
  no_fence : ∀ e sem s, ¬ X.ThreadFence e sem s
  layout : TcMma.LayoutInjective X
  words : ∀ s cell v, TcMma.Wrote L A X s cell v → v.bytes = 4

/-- An extension by an event that is neither a read nor an exit keeps the assumptions'
constraints. -/
theorem Env.snoc_wf (hc : Env L K A mem0 X) {g : Nat} {e : Event}
    {r : Nat → Option AsyncCopy.Ref} (h : e.kind.readsMem = false)
    (hx : e.kind.isExit = false := by exact rfl) :
    ∀ a ∈ A, a.wf L mem0 (X.snoc g e r) :=
  hc.wf.quiet hc.max.1 le_snoc rfl (Execution.quietExt_snoc h hx)

/-- The event of lane 0 of a recorded warp request is made by lane 0 of its warp. -/
private theorem laneOf_event_zero (hX : Consistent L K A mem0 X) {cta : Nat}
    {x : Tmem.Pair.Requests} (hx : x ∈ X.tmemHistory cta) : laneOf L (x.own.event L 0).1 = 0 := by
  obtain ⟨-, hw, -⟩ := ((hX.tmemPair.1 cta).1 x hx).2.2
  simp only [laneOf, Tmem.Pair.WarpRequest.event, Fin.val_zero, Nat.add_zero]
  rw [show x.own.cta * L.block + x.own.warp * 32 = x.own.warp * 32 + L.block * x.own.cta by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show x.own.warp * 32 < L.block by omega),
    Nat.mul_mod_left]

variable {ι : Sort _} {Obl : Execution → ι → Prop} {rank : Execution → ι → Nat} {o : ι}

variable (hc : Env L K A mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g) (hne : X.tr g ≠ [])
  (hrel : Step.Released L X g) {t t1 : TState} (hrun : Run K A L g {} (X.tr g) (some t))
  (hl : Relation.ReflTransGen (Tau K A L g) t t1) {m : Tmpl} (hout : out K A L g t1 = .ev m)

include hc hp hne hrel hrun hl hout

/-- **The exit**, when the assumptions' constraints hold of the execution with the thread's exit
appended. -/
theorem exit_steps (hexit : ∀ pc r, ∀ a ∈ A, a.wf L mem0 (X.snoc g ⟨pc, .exit⟩ r))
    (hm : m = .exit) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  subst hm
  exact .inl (Step.plain_counted_extension hc.max.1 hp.1 (.inl hne) hrel hrun hl (o := none)
    (e := ⟨t1.pc, .exit⟩) ⟨_, hout, rfl, rfl⟩ trivial rfl
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) rfl
    (hc.max.1.tmemPairResult.snoc_not_wr nofun) (hexit _ _))

theorem quiet_steps (hm : (∃ k o t, m = .fenceProxy k o t) ∨ (∃ t, m = .fenceMbarInit t) ∨
      (∃ q r t, m = .clcQuery q r t) ∨ ∃ t, m = .bulkCommit t) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  have hq := fun {k : Kind} {u : TState} (hf : Fires t1.pc m ⟨t1.pc, k⟩ (some u))
      (hk : (∃ f s, k = .fenceProxy f s) ∨ k = .fenceMbarInit ∨
        (∃ q r, k = .clcQuery q r) ∨ k = .bulkCommit) =>
    V5.Descent.quiet_steps_q (Obl := Obl) (rank := rank) (o := o) hc.wf hc.max.1 hc.reads hc.guard
      hc.no_release hc.no_release_rmw hc.no_fence hp.1 (.inl hne) hrel hrun hl hout hf hk
  rcases hm with ⟨k, o', u, rfl⟩ | ⟨u, rfl⟩ | ⟨q, r, u, rfl⟩ | ⟨u, rfl⟩
  · exact hq ⟨rfl, rfl⟩ (.inl ⟨_, _, rfl⟩)
  · exact hq ⟨rfl, rfl⟩ (.inr (.inl rfl))
  · exact hq ⟨rfl, rfl⟩ (.inr (.inr (.inl ⟨_, _, rfl⟩)))
  · exact hq ⟨rfl, rfl⟩ (.inr (.inr (.inr rfl)))

theorem arrive_steps (hm : ∃ l tx t c r s, m = .arrive l tx t c r s) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  obtain ⟨l, tx, u, c, rl, sc, rfl⟩ := hm
  refine V5.Descent.object_steps_q hc.wf hc.max.1 hc.reads hc.guard
    hc.no_release hc.no_release_rmw hc.no_fence hp.1 (.inl hne) hrel hrun hl hout ⟨rfl, rfl⟩
    (.inl ⟨l, tx, c, rl, sc, rfl⟩) (mb := l) (act := .arrive c tx) (fun _ _ h => by cases h)
    fun l' => ?_
  by_cases h : l' = l
  · subst h
    simp [objectAction, snoc_get_new]
  · simp [objectAction, snoc_get_new, h, Ne.symm h]

theorem tensorLoad_steps (hm : ∃ a s t, m = .tensorIssue a s t) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  obtain ⟨a, s, u, rfl⟩ := hm
  exact .inl (Step.issue_counted_extension_reads hc.max.1 hc.reads hp.1 hne hrel hrun hl
    (e := ⟨t1.pc, .tensorIssue a s⟩) (o := some u) ⟨_, hout, rfl, rfl⟩
    (.inl ⟨a, s, rfl⟩)
    (hc.snoc_wf rfl)
    (hc.guard.snoc hc.no_release hc.no_release_rmw hc.no_fence (fun _ _ h => by cases h)
        (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)))

theorem tensorStore_steps (hm : ∃ a s t, m = .tensorStore a s t) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  obtain ⟨a, s, u, rfl⟩ := hm
  exact .inl (Step.issue_counted_extension_reads hc.max.1 hc.reads hp.1 hne hrel hrun hl
    (e := ⟨t1.pc, .tensorStore a s⟩) (o := some u) ⟨_, hout, rfl, rfl⟩
    (.inr (.inl ⟨a, s, rfl⟩)) (hc.snoc_wf rfl)
    (hc.guard.snoc hc.no_release hc.no_release_rmw hc.no_fence (fun _ _ h => by cases h)
        (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)))

theorem mma_steps (hm : ∃ d s acc ms t, m = .tc (.mma d s acc ms) t) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  obtain ⟨dc, s, acc, ms, u, rfl⟩ := hm
  exact .inl (Step.tc_counted_extension_reads hc.max.1 hc.reads hp.1 hne hrel hrun hl
    (o := some u) ⟨_, hout, rfl, rfl⟩ rfl (hc.snoc_wf rfl)
    (hc.guard.snoc hc.no_release hc.no_release_rmw hc.no_fence (fun _ _ h => by cases h)
        (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)))

theorem commit_steps (hm : ∃ s t, m = .tc (.commit s) t) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  obtain ⟨s, u, rfl⟩ := hm
  exact .inl (Step.tc_counted_extension_reads hc.max.1 hc.reads hp.1 hne hrel hrun hl
    (o := some u) ⟨_, hout, rfl, rfl⟩ rfl (hc.snoc_wf rfl)
    (hc.guard.snoc hc.no_release hc.no_release_rmw hc.no_fence (fun _ _ h => by cases h)
        (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)))

theorem cluster_steps (hm : ∃ op t, m = .cluster op t) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  obtain ⟨op, u, rfl⟩ := hm
  exact .inl (Step.cluster_counted_extension hc.max.1 hp.1 hne hrel (hc.snoc_wf rfl) hrun hl
    (o := some u) ⟨_, hout, rfl, rfl⟩)

theorem bar_steps (hm : ∃ id t c md, m = .bar id t c md) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  obtain ⟨id, u, c, md, rfl⟩ := hm
  exact .inl (Step.barArrival_counted_extension hc.max.1 hp.1 (.inl hne) hrel (hc.snoc_wf rfl)
    hrun hl (o := some u) ⟨_, hout, rfl, rfl⟩)

theorem tmem_steps
    (hm : ∃ grp act t, m = .tc (.resource grp none act) t ∧ ∀ n, act ≠ .alloc n) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  obtain ⟨grp, act, u, rfl, -⟩ := hm
  exact .inl (Step.tccoll_counted_extension hc.max.1 hp.1 (.inl hne) hrel hrun hl (o := some u)
    ⟨_, hout, rfl, rfl⟩ rfl (hc.max.1.tmemPairResult.snoc_not_wr nofun)
    (hc.max.1.tcRead_snoc_tc fun _ _ _ h => by cases h) (hc.snoc_wf rfl))

theorem bulkWait_steps (hm : ∃ md n t, m = .bulkWait md n t) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  obtain ⟨mode, n, u, rfl⟩ := hm
  exact .inl (Step.BulkWait.bulk_wait_counted_extension hc.max.1 hp.1 hne hrel (hc.snoc_wf rfl)
    hrun hl (u := u) ⟨_, hout, rfl, rfl⟩)

theorem tcLoad_steps (hm : (∃ a n sh k, m = .tcLd a n sh k) ∨ ∃ t, m = .tc .waitLd t) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  rcases hm with ⟨a, n, sh, k, rfl⟩ | ⟨u, rfl⟩
  · refine .inl (Step.tc_load_counted_extension hc.max.1 hp.1 hne hrel hrun hl
      (o := some (k (Step.loadVals L A X g sh a n)))
      ⟨_, hout, _, Step.loadVals_length, rfl, rfl⟩ ?_ (hc.snoc_wf rfl))
    intro j v hj hv
    rw [Step.loadVals_length] at hj
    refine ⟨Step.loadVals_spec hc.max.1 hc.guard hc.layout hj hv, ?_⟩
    obtain ⟨s, hs, -⟩ := hv
    exact hc.words _ _ _ hs
  · exact .inl (Step.tccoll_counted_extension hc.max.1 hp.1 (.inl hne) hrel hrun hl (o := some u)
      ⟨_, hout, rfl, rfl⟩ rfl (hc.max.1.tmemPairResult.snoc_not_wr nofun)
      (hc.max.1.tcRead_snoc_tc nofun) (hc.snoc_wf rfl))

/-- A store, when the thread's last event is no allocation request of lane 0 of its warp. -/
theorem store_steps (hm : ∃ a bs t, m = .write a bs t ∧ a.release = false)
    (hlast : ∀ pc grp dst n, X.get (g, (X.tr g).length - 1) =
      some ⟨pc, .tc (.resource grp dst (.alloc n))⟩ → laneOf L g ≠ 0) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  obtain ⟨a, bs, u, rfl, hr⟩ := hm
  have hres : Tmem.Pair.ResultOk L (X.snoc g ⟨t1.pc, .wr a bs⟩ (fun _ => none)) :=
    hc.max.1.tmemPairResult.snoc_last fun _ _ _ _ hget cta x hx hwi => by
      have h0 := laneOf_event_zero hc.max.1 hx
      rw [hwi] at h0
      exact hlast _ _ _ _ hget h0
  exact .inl (Step.plain_counted_extension hc.max.1 hp.1 (.inl hne) hrel hrun hl (o := some u)
    (e := ⟨t1.pc, .wr a bs⟩) ⟨_, hout, rfl, rfl⟩ hr (by simp [Kind.isTma, hr])
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) rfl
    hres (hc.snoc_wf rfl))

theorem init_steps (hm : ∃ l c t, m = .mbInit l c t) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  obtain ⟨l, c, u, rfl⟩ := hm
  refine V5.Descent.object_steps_q hc.wf hc.max.1 hc.reads hc.guard
    hc.no_release hc.no_release_rmw hc.no_fence hp.1 (.inl hne) hrel hrun hl hout ⟨rfl, rfl⟩
    (.inr ⟨l, c, rfl⟩) (mb := l) (act := .init c) (fun _ _ h => by cases h) fun l' => ?_
  by_cases h : l' = l
  · subst h
    simp [objectAction, snoc_get_new]
  · simp [objectAction, snoc_get_new, h, Ne.symm h]

end PTX.Kernels.InklingRelDecode.Proof.ReleasedEvents

end
end

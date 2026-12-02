-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Lemmas.CtaBarrier.CtaBarrierIdSourceCount
public import Lemmas.V5.Progress.BarPhased
public import Lemmas.V5.Frame
public import Lemmas.V5.Kernel.Next
public import Lemmas.V5.Domain.Trace
import Lemmas.Step.BarArrival
import Lemmas.Step.BulkWait
import Lemmas.Step.Issue
public import Kernels.InklingRelDecode.Spec
public import Lemmas.V5.Cert.StaticSafe
public import Tactics.KernelRfl
public import Kernels.InklingRelDecode.Proof.Dispatch.Machine
public import Kernels.InklingRelDecode.Proof.Startup.Machine
public import Kernels.InklingRelDecode.Proof.Loader.Machine
public import Kernels.InklingRelDecode.Proof.Mma.Machine
public import Lemmas.V5.Glue
import Mathlib.Tactic.FinCases
import Kernels.InklingRelDecode.Proof.Ref.DispatchV5
import Kernels.InklingRelDecode.Proof.Ref.StartupV5
import Kernels.InklingRelDecode.Proof.Ref.LoaderV5
import Kernels.InklingRelDecode.Proof.Ref.MmaV5
public import Lemmas.V5.Core.Exec
public import Kernels.InklingRelDecode.Proof.Lib.Word32
public import Kernels.InklingRelDecode.Proof.Prologue.Sites
public import Kernels.InklingRelDecode.Proof.Softmax.Sites
public import Kernels.InklingRelDecode.Proof.Epilogue.Sites
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
public import Kernels.InklingRelDecode.Proof.Ref.Softmax
public import Kernels.InklingRelDecode.Proof.Ref.Epilogue
import Kernels.InklingRelDecode.Proof.Ref.EpilogueV5
import Lemmas.V5.Arith
public import Kernels.InklingRelDecode.Proof.Contracts
public import Lemmas.V5.Machine
public import Lemmas.V5.Progress.Warp
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Kernels.InklingRelDecode.Proof.Dispatch.Meta
public import Kernels.InklingRelDecode.Proof.Loader.Ref
import Kernels.InklingRelDecode.Proof.Ref.PrologueV5
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5
import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
import Kernels.InklingRelDecode.Proof.Cert.Shard2
import Kernels.InklingRelDecode.Proof.Cert.Shard5
import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
public import Kernels.InklingRelDecode.Proof.Iface.Objects

/-! ## Common.BarCount0 -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

variable {X : Execution} {g : Nat}

/-- The barrier-0 count of a thread before position `k`. -/
abbrev c0 (X : Execution) (g k : Nat) : Nat := ((X.tr g).take k).countP (Execution.isBarId 0)

theorem c0_mono {k j : Nat} (h : k ≤ j) : c0 X g k ≤ c0 X g j :=
  (List.take_sublist_take_left h).countP_le

theorem c0_succ {k : Nat} {e : Event} (he : (X.tr g)[k]? = some e) :
    c0 X g (k + 1) = c0 X g k + if Execution.isBarId 0 e then 1 else 0 := by
  unfold c0
  rw [List.take_add_one, he, Option.toList_some, List.countP_append]
  by_cases hb : Execution.isBarId 0 e <;> simp [hb]

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.BarPhasedW -/

section

public section

/-! # Progress at a blocked `bar.sync` of a phased named barrier, under in-order assumptions

`V5.Descent.barPhased_steps` and `V5.Descent.barFinal_steps` with assumptions whose constraints
survive the extensions (`Assumption.WfStep`) in place of assumptions without constraints
(`Assumption.WfFree`): the kernel's assumptions constrain the commits. -/

namespace PTX.Kernels.InklingRelDecode.Proof

open PTX PTX.V5 Classical
open PTX.V5.Descent (BarFinalArr)

noncomputable section

variable {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0} {X : Execution}
  {ι : Sort _} {Obl : Execution → ι → Prop} {rank : Execution → ι → Nat} {o : ι}

/-- **A blocked `bar.sync` of a phased barrier steps** when its group `p` is the loop group or its
ordinal is below `start`: a participant lane that has made at most as many arrivals on the barrier
as the thread before its event is below `o` (`hlow`); otherwise every participant has its arrival
of the thread's ordinal (of the thread's count, `hcnt`), and an execution with the same traces
releases the thread (`hrelY`). -/
theorem barPhased_stepsW [Fact K.NoBarArrive]
    (hwf : Assumption.WfStep (fun _ => true) L K mem0 A)
    (hf : ∀ Y, Consistent L K A mem0 Y → ¬ CtaBarFault L Y)
    {D : Finset Nat} {cD : Option Nat} {start nD : Nat}
    (hD : D ⊆ Finset.range (CtaBarrier.warps L.block)) (hcard : D.card = nD)
    (hnD : nD ≠ CtaBarrier.warps L.block) (hcD : CtaBarrier.target L.block cD = .ok nD)
    {id : Nat} (hS : NamedBar.PhSources L X D cD start id) {count : Option Nat}
    {p : Finset Nat} (hG : NamedBar.Shape L count p id) (hmax : Maximal L K A mem0 X)
    {g pc : Nat} (hg : g < L.threads)
    (hlast : X.IsBarrier (g, (X.tr g).length - 1) id count pc)
    (hgp : g % L.block / 32 ∈ p)
    (hgw : ∀ w ∈ p, w ∈ D ∨
      ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId id) < start)
    (hcnt : ∀ y j pc' cnt' m, y < L.threads → y / L.block = g / L.block →
      y % L.block / 32 ∈ p → X.get (y, j) = some ⟨pc', .bar id cnt' m⟩ →
      ((X.tr y).take j).countP (Execution.isBarId id) =
        ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId id) → cnt' = count)
    (hlow : ∀ y, y < L.threads → y / L.block = g / L.block → y % L.block / 32 ∈ p →
      (X.tr y).countP (Execution.isBarId id) ≤
        ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId id) →
      ∃ o', Obl X o' ∧ rank X o' < rank X o)
    (hrelY : ∀ Y, Maximal L K A mem0 Y → Y.tr = X.tr → Step.Released L Y g →
      ∃ o', Obl Y o' ∧ rank Y o' < rank X o) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  have hb : 0 < L.block := NamedBar.block_pos_of_thread_lt hg
  have hc := NamedBar.cta_lt hg
  by_cases hlag : ∃ y, y < L.block ∧ y / 32 ∈ p ∧
      (X.tr (g / L.block * L.block + y)).countP (Execution.isBarId id) ≤
        ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId id)
  · obtain ⟨y, hy, hyp, hle⟩ := hlag
    obtain ⟨hdiv, hmod⟩ := NamedBar.lane_cta (c := g / L.block) hb hy
    obtain ⟨o', hobl, hlt⟩ := hlow _ (NamedBar.cta_thread_lt hc hy) hdiv
      (by rw [hmod]; exact hyp) hle
    exact .inr ⟨X, o', hmax, hobl, hlt⟩
  · push Not at hlag
    obtain ⟨Y, hY, htr, hrel⟩ := NamedBar.sync_release_phased hmax
      hwf hf hD hcard hnD hcD hS hG hg hgp hlast hgw
      (fun y hy hyp => by
        obtain ⟨j, ev, hj, hq, hjo⟩ :=
          NamedBar.exists_ordinal (Execution.isBarId id) _ (hlag y hy hyp)
        obtain ⟨pcj, cntj, mj, rfl⟩ := NamedBar.isBarId_form hq
        have hget : X.get (g / L.block * L.block + y, j) = some ⟨pcj, .bar id cntj mj⟩ := hj
        obtain ⟨hdiv, hmod⟩ := NamedBar.lane_cta (c := g / L.block) hb hy
        have hcj := hcnt _ j pcj cntj mj (NamedBar.cta_thread_lt hc hy) hdiv
          (by rw [hmod]; exact hyp) hget hjo
        subst hcj
        exact ⟨j, pcj, mj, hget, hjo⟩)
    obtain ⟨o', hobl, hlt⟩ := hrelY Y hY htr hrel
    exact .inr ⟨Y, o', hY, hobl, hlt⟩

/-- **A blocked `bar.sync` of the last generation steps.** A lane of the CTA without a
last-generation arrival is below `o` (`hlow`); otherwise every lane has one, the lanes of a warp
agree on its ordinal (`hlock`), the thread's lane has only the one it blocks on (`hone`), and an
execution with the same traces releases the thread (`hrelY`). -/
theorem barFinal_stepsW [Fact K.NoBarArrive]
    (hwf : Assumption.WfStep (fun _ => true) L K mem0 A)
    (hf : ∀ Y, Consistent L K A mem0 Y → ¬ CtaBarFault L Y)
    {D : Finset Nat} {cD : Option Nat} {start nD id : Nat}
    (hD : D ⊆ Finset.range (CtaBarrier.warps L.block)) (hcard : D.card = nD)
    (hnD : nD ≠ CtaBarrier.warps L.block) (hcD : CtaBarrier.target L.block cD = .ok nD)
    (hS : NamedBar.PhSources L X D cD start id)
    (hG : NamedBar.Shape L none (Finset.range (CtaBarrier.warps L.block)) id)
    (hmax : Maximal L K A mem0 X) {g pc : Nat} (hg : g < L.threads)
    (hlast : X.IsBarrier (g, (X.tr g).length - 1) id none pc)
    (hstartG : start ≤ ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId id))
    (hone : ∀ j, BarFinalArr X id start g j → j = (X.tr g).length - 1)
    (hlock : ∀ y y' j j', y < L.threads → y' < L.threads → y / L.block = g / L.block →
      y' / L.block = g / L.block → y % L.block / 32 = y' % L.block / 32 →
      BarFinalArr X id start y j → BarFinalArr X id start y' j' →
      ((X.tr y).take j).countP (Execution.isBarId id) =
        ((X.tr y').take j').countP (Execution.isBarId id))
    (hlow : ∀ y, y < L.threads → y / L.block = g / L.block →
      (∀ j, ¬ BarFinalArr X id start y j) → ∃ o', Obl X o' ∧ rank X o' < rank X o)
    (hrelY : ∀ Y, Maximal L K A mem0 Y → Y.tr = X.tr → Step.Released L Y g →
      ∃ o', Obl Y o' ∧ rank Y o' < rank X o) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  have hb : 0 < L.block := NamedBar.block_pos_of_thread_lt hg
  have hc := NamedBar.cta_lt hg
  by_cases hlag : ∃ y, y < L.block ∧ ∀ j, ¬ BarFinalArr X id start (g / L.block * L.block + y) j
  · obtain ⟨y, hy, hno⟩ := hlag
    obtain ⟨o', hobl, hlt⟩ := hlow _ (NamedBar.cta_thread_lt hc hy)
      (NamedBar.lane_cta (c := g / L.block) hb hy).1 hno
    exact .inr ⟨X, o', hmax, hobl, hlt⟩
  push Not at hlag
  -- every lane has a last-generation arrival; the lanes of a warp agree on its ordinal
  let Gw : Nat → Nat := fun w =>
    if h : ∃ j, BarFinalArr X id start (g / L.block * L.block + w * 32) j then
      ((X.tr (g / L.block * L.block + w * 32)).take h.choose).countP (Execution.isBarId id)
    else 0
  have hGw : ∀ w (hex : ∃ j, BarFinalArr X id start (g / L.block * L.block + w * 32) j),
      Gw w = ((X.tr (g / L.block * L.block + w * 32)).take hex.choose).countP
        (Execution.isBarId id) := fun w hex => by
    simp only [Gw, hex, ↓reduceDIte]
  have hlane : ∀ y, y < L.block → ∃ j pc m,
      X.get (g / L.block * L.block + y, j) = some ⟨pc, .bar id none m⟩ ∧
      ((X.tr (g / L.block * L.block + y)).take j).countP (Execution.isBarId id) =
        Gw (y / 32) := by
    intro y hy
    obtain ⟨j, pcj, mj, hget, hord0⟩ := hlag y hy
    have hr : y / 32 * 32 < L.block := by omega
    have hex := hlag _ hr
    refine ⟨j, pcj, mj, hget, ?_⟩
    rw [hGw _ hex]
    obtain ⟨hdiv, hmod⟩ := NamedBar.lane_cta (c := g / L.block) hb hy
    obtain ⟨hdivr, hmodr⟩ := NamedBar.lane_cta (c := g / L.block) hb hr
    exact hlock _ _ _ _ (NamedBar.cta_thread_lt hc hy) (NamedBar.cta_thread_lt hc hr) hdiv hdivr
      (by rw [hmod, hmodr]; omega) ⟨pcj, mj, hget, hord0⟩ hex.choose_spec
  have hgl : g % L.block < L.block := Nat.mod_lt _ hb
  have hFg : BarFinalArr X id start g ((X.tr g).length - 1) := ⟨pc, .sync, hlast, hstartG⟩
  have hGg : Gw (g % L.block / 32) =
      ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId id) := by
    have hr : g % L.block / 32 * 32 < L.block := by omega
    have hex := hlag _ hr
    rw [hGw _ hex]
    obtain ⟨hdivr, hmodr⟩ := NamedBar.lane_cta (c := g / L.block) hb hr
    exact hlock _ _ _ _ (NamedBar.cta_thread_lt hc hr) hg hdivr rfl (by rw [hmodr]; omega)
      hex.choose_spec hFg
  have hstart : ∀ w ∈ Finset.range (CtaBarrier.warps L.block), start ≤ Gw w := by
    intro w hw
    have hr : w * 32 < L.block := by have := hG.bound w hw; omega
    have hex := hlag _ hr
    rw [hGw _ hex]
    obtain ⟨-, -, -, h2⟩ := hex.choose_spec
    exact h2
  obtain ⟨Y, hY, htr, hrel⟩ := NamedBar.sync_release_final hmax
    hwf hf hD hcard hnD hcD hS hG hg hlast hGg hstart hlane
    (fun j pc' m h1 h2 => hone j ⟨pc', m, h1, h2⟩)
  obtain ⟨o', hobl, hlt⟩ := hrelY Y hY htr hrel
  exact .inr ⟨Y, o', hY, hobl, hlt⟩

end

end PTX.Kernels.InklingRelDecode.Proof

end
end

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

/-! ## Common.Sites -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

/-- The instruction ranges of a role and the sites where it hands off control. -/
structure RoleDecl where
  region : List (Nat × Nat)
  exits : List Nat

/-- The program counters an instruction may reach on the next local step. -/
@[expose] def successors (pc : Nat) (ins : Instr) : List Nat :=
  match ins.op with
  | .bra target _ => if ins.guard.isSome then [target, pc + 1] else [target]
  | .brx _ targets _ => if ins.guard.isSome then (pc + 1) :: targets else targets
  | .ret | .exit | .trap => if ins.guard.isSome then [pc + 1] else []
  | _ => [pc + 1]

/-- Whether the role's intervals include this instruction. -/
@[expose] def RoleDecl.contains (d : RoleDecl) (pc : Nat) : Bool :=
  d.region.any fun (lo, hi) => lo ≤ pc && pc < hi

/-- Check that each instruction keeps control within the role, except at the declared exits. -/
@[expose] def RoleDecl.closedFrom (d : RoleDecl) : Nat → List Instr → Bool
  | _, [] => true
  | pc, ins :: rest =>
    (!d.contains pc || d.exits.contains pc || (successors pc ins).all d.contains) &&
      d.closedFrom (pc + 1) rest

/-- List the role's event instructions. -/
@[expose] def RoleDecl.sitesFrom (d : RoleDecl) : Nat → List Instr → List Nat
  | _, [] => []
  | pc, ins :: rest =>
    if d.contains pc && !ins.op.isLocal then pc :: d.sitesFrom (pc + 1) rest
    else d.sitesFrom (pc + 1) rest

@[expose] def startupDecl : RoleDecl := ⟨[(0, 28), (2331, 2333), (2337, 2338)], [27, 2337]⟩
@[expose] def proADecl : RoleDecl := ⟨[(27, 575)], [574]⟩
@[expose] def smDecl : RoleDecl := ⟨[(574, 2331), (2560, 2566)], [2565]⟩
@[expose] def epiDecl : RoleDecl := ⟨[(2565, 2853), (2855, 2856)], []⟩
@[expose] def dispatchDecl : RoleDecl :=
  ⟨[(2337, 2345), (2422, 2423), (2333, 2334), (2853, 2854), (2557, 2558)],
    [2344, 2422, 2333, 2853, 2557]⟩
@[expose] def loaderDecl : RoleDecl := ⟨[(2344, 2422), (2337, 2338)], [2337]⟩
@[expose] def mmaDecl : RoleDecl := ⟨[(2422, 2557), (2337, 2338)], [2337]⟩
@[expose] def idleDecl : RoleDecl := ⟨[(2333, 2338)], [2337]⟩
@[expose] def badRoleDecl : RoleDecl := ⟨[(2557, 2560), (2337, 2338)], [2337]⟩
@[expose] def workerExitDecl : RoleDecl := ⟨[(2853, 2856)], []⟩

/-- Every region is closed up to its exits. -/
theorem closed : [startupDecl, proADecl, smDecl, epiDecl, dispatchDecl, loaderDecl, mmaDecl,
    idleDecl, badRoleDecl, workerExitDecl].all
    (fun d => d.closedFrom 0 kernel.code) = true := by
  kernel_rfl

/-- The startup's event instructions: its sites and the two roles' first instructions. -/
@[expose] def startupSites : List Nat := [11, 12, 13, 14, 15, 17, 27, 2337]

theorem startup_sites : startupDecl.sitesFrom 0 kernel.code = startupSites := by
  kernel_rfl

/-- The prologue's event instructions: its sites and the softmax region's first instruction. -/
@[expose] def proASites : List Nat :=
  [27, 34, 37, 41, 130, 134, 135, 138, 139, 142, 143, 146, 147, 150, 151, 154, 155, 158,
    159, 162, 163, 166, 167, 170, 171, 174, 175, 178, 179, 180, 192, 193, 197, 201, 202, 203,
    211, 212, 213, 217, 220, 222, 223, 226, 227, 228, 231, 236, 237, 241, 243, 244, 245, 253,
    254, 255, 259, 262, 264, 265, 268, 269, 270, 273, 278, 279, 283, 285, 286, 287, 295, 296,
    297, 301, 304, 306, 307, 310, 311, 312, 315, 388, 390, 392, 394, 396, 398, 400, 402, 404,
    406, 408, 410, 412, 414, 416, 418, 420, 422, 424, 426, 428, 430, 432, 434, 436, 438, 440,
    442, 444, 446, 448, 450, 452, 454, 456, 458, 460, 462, 464, 466, 468, 470, 472, 474, 476,
    478, 480, 482, 484, 486, 488, 490, 492, 494, 496, 498, 500, 502, 504, 506, 508, 510, 512,
    514, 526, 532, 538, 544, 550, 556, 562, 568, 569, 570, 571, 573, 574]

theorem proA_sites : proADecl.sitesFrom 0 kernel.code = proASites := by
  kernel_rfl

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.WorkerMachine5 -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof PTX.V5

noncomputable section

inductive Worker where
  | loader (round : Nat)
  | mma (round : Nat)

@[expose] def workerEntry (d : Dispatch.D) : Option Worker :=
  match d.site with
  | .loaderEntry => some (.loader d.round)
  | .mmaEntry => some (.mma d.round)
  | _ => none

@[expose] def startRegs (Q : Params) (L : Launch) (g : Nat) (w : Value) (x : BitVec 64) :=
  Startup.valueOf Q L g ⟨.enter .worker, 0, x, w⟩

@[expose] def dispatchRegs (Q : Params) (L : Launch) (g : Nat) (w : Value) (x : BitVec 64) :=
  Dispatch.valueOf L g x (startRegs Q L g w x)

/-- Register values established at the startup exit and kept by the worker roles. -/
@[expose] def workerRegs5 (Q : Params) (L : Launch) (g : Nat) (w : Value) (x : BitVec 64)
    (r : Nat) : Option Value := some (dispatchRegs Q L g w x r)

/-- The registers shared across dispatch rounds and required by the two worker roles. -/
@[expose] def workerKeep5 (Q : Params) (L : Launch) (g : Nat) (w : Value) (x : BitVec 64)
    (regs : Nat → Option Value) : Prop :=
  ∀ r ∈ Ref.Mma.keepRegs, regs r = workerRegs5 Q L g w x r

@[expose, reducible] def dispatchHead5 (Q : Params) (L : Launch) (g : Nat)
    (w : Value) (x : BitVec 64) : V5.SiteMachine .deferred kernel Assumptions.all L g :=
  Ref.Dispatch.machine (workerKeep5 Q L g w x) L g x.toNat 0

@[expose, reducible] def workerFrag5 (Q : Params) (L : Launch) (g : Nat)
    (w : Value) (x : BitVec 64) : Worker → V5.SiteMachine .deferred kernel Assumptions.all L g
  | .loader _ => Ref.Loader.machineFor Q L g (workerKeep5 Q L g w x)
  | .mma _ => Ref.Mma.machine (workerRegs5 Q L g w x) L g

/-- Each native worker role returns to the next round of the dispatch loop. -/
@[expose] def workerBack5 (Q : Params) (L : Launch) (g : Nat) (w : Value) (x : BitVec 64) :
    (i : Worker) → (workerFrag5 Q L g w x i).D → Option Dispatch.D
  | .loader n, d => if d.site = .dispatch then some ⟨.head, n + 1⟩ else none
  | .mma n, d => if d.site = .dispatch then some ⟨.head, n + 1⟩ else none

/-- Worker dispatch, the selected role, and its return to dispatch. -/
@[expose, reducible] def workerCode5 (Q : Params) (L : Launch) (g : Nat)
    (w : Value) (x : BitVec 64) : V5.SiteMachine .deferred kernel Assumptions.all L g :=
  SiteMachine.loop (dispatchHead5 Q L g w x) (workerFrag5 Q L g w x) workerEntry
    (workerBack5 Q L g w x)

variable {Q : Params} {L : Launch} {g : Nat} {w : Value} {x : BitVec 64} {m : Mem0}

local notation "Keep" => workerKeep5 Q L g w x
local notation "expected" => workerRegs5 Q L g w x
local notation "head5" => dispatchHead5 Q L g w x
local notation "roles5" => workerFrag5 Q L g w x

private theorem noDispatchWrites : ∀ r ∈ Ref.Mma.keepRegs, r ∉ Ref.Dispatch.dispatchWrites := by
  decide +kernel

private theorem noLoaderWrites : ∀ r ∈ Ref.Mma.keepRegs, r ∉ Ref.Loader.loaderWrites := by
  decide +kernel

private theorem keep_stable : Ref.Dispatch.KeepStable Keep := by
  intro regs r v hr hkeep k hk
  have hne : k ≠ r := fun e => noDispatchWrites k hk (e ▸ hr)
  rw [Function.update_of_ne hne]
  exact hkeep k hk

private theorem splits_shift (n : Nat) :
    Value.bits 32 (Loader.Word32.shl (BitVec.ofNat 64 (n % 2 ^ 32)) 7) =
      V5.Core.b32 (n * 128 % 2 ^ 32) := by
  have hi : (Loader.Word32.i32 (7 : Int)).toNat = 7 := by decide
  simp only [Loader.Word32.shl]
  rw [hi]
  simp only [show ¬ (7 ≥ 32) by decide, ite_false, V5.Core.b32, Value.bits.injEq, true_and]
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, Loader.Word32.r32, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq]
  omega

/-- The registers the dispatch keeps are the loader's entry contract. -/
theorem workerKeep5_entry {R : Nat → Option Value} (h : Keep R) :
    Ref.Loader.Entry Q L g R := by
  constructor
  · rw [show Ref.Loader.rTid = 462 by kernel_rfl, h _ (by decide +kernel)]
    rfl
  · rw [show Ref.Loader.rSplits7 = 466 by kernel_rfl, h _ (by decide +kernel)]
    exact congrArg some (splits_shift _)
  · rw [show Ref.Loader.rStrideBt = 528 by kernel_rfl, h _ (by decide +kernel)]
    rfl
  · rw [show Ref.Loader.rPageRows = 529 by kernel_rfl, h _ (by decide +kernel)]
    rfl
  · rw [show Ref.Loader.rHeadRows = 530 by kernel_rfl, h _ (by decide +kernel)]
    rfl
  · rw [show Ref.Loader.rHeadCols = 531 by kernel_rfl, h _ (by decide +kernel)]
    rfl
  · rw [show Ref.Loader.rSplits = 532 by kernel_rfl, h _ (by decide +kernel)]
    rfl
  · rw [show Ref.Loader.rBt = 2020 by kernel_rfl, h _ (by decide +kernel)]
    rfl
  · rw [show Ref.Loader.rMap = 1949 by kernel_rfl, h _ (by decide +kernel)]
    rfl

/-- The dispatch hands the TMEM base word `w` over in `%r463`. -/
theorem workerRegs5_463 : expected 463 = some w := rfl

/-- The dispatch hands the warp index over in `%r464`, a 32-bit word. -/
theorem workerRegs5_464 : ∃ y, expected 464 = some (.bits 32 y) := ⟨_, rfl⟩

theorem worker_enter5 : SiteMachine.Handoff head5 roles5 workerEntry := by
  rintro ⟨s, n⟩ i t hs ha _
  cases s <;> simp only [workerEntry, reduceCtorEq, Option.some.injEq] at hs
  · subst i
    obtain ⟨hpc, hsub, hacc, hf, hkeep, -⟩ := ha
    have hinit := Ref.Loader.atD_init_self (Q := Q) (L := L) (g := g) hpc hsub hacc hf
    exact ⟨⟨t.regs, hkeep, hinit⟩, nofun⟩
  · subst i
    obtain ⟨hpc, hsub, hacc, hf, hkeep, _, _, hb⟩ := ha
    have heq : Ref.Dispatch.regSmemBase = Ref.Mma.regSmem := by kernel_rfl
    exact ⟨⟨hpc, hsub, hacc, hf, hkeep, heq ▸ hb, trivial⟩, rfl⟩

private theorem expected_base (hp : Pre Q L m) :
    expected 534 = some (V5.Core.b32 L.sharedBase) := by
  simp only [workerRegs5, dispatchRegs, Dispatch.valueOf, Nat.add_zero, V5.Core.b32]
  have h := hp.sharedRange
  unfold sharedBytes at h
  rw [Startup.trunc32, Nat.mod_eq_of_lt (by omega)]

private theorem expected_word : expected 465 = some (V5.Core.b32 x.toNat) := by
  change some (Value.bits 32 x) = some (Value.bits 32 (BitVec.ofNat 64 x.toNat))
  have hx : BitVec.ofNat 64 x.toNat = x := by simp
  rw [hx]

/-- The worker dispatch begins in the register state supplied by the startup exit. -/
theorem worker_start5 (hp : Pre Q L m) {tm : Nat} {t : TState}
    (h : Ref.Startup.AtD Q L g ⟨.enter .worker, tm, x, w⟩ t) :
    (workerCode5 Q L g w x).AtD (workerCode5 Q L g w x).init t ∧
      (workerCode5 Q L g w x).inv (workerCode5 Q L g w x).init := by
  obtain ⟨hpc, hsub, hacc, hf, hcommon, hworker⟩ := h
  obtain ⟨a3, a462, a532, a531, a530, a529, a528, a2020, a1949, a534, a463, a464, a465, _,
    _, _, _, _, _, _, a466⟩ := Ref.Startup.anchors
  obtain ⟨c3, c462, c532, c531, c530, c529, c528, c2020, c1949, c534⟩ := hcommon
  obtain ⟨c463, c464, c465, c466⟩ := hworker
  rw [a3] at c3
  rw [a462] at c462
  rw [a532] at c532
  rw [a531] at c531
  rw [a530] at c530
  rw [a529] at c529
  rw [a528] at c528
  rw [a2020] at c2020
  rw [a1949] at c1949
  rw [a534] at c534
  rw [a463] at c463
  rw [a464] at c464
  rw [a465] at c465
  rw [a466] at c466
  have sc := hp.scalarsRange
  have ss := hp.splitsRange
  have hk : Keep t.regs := by
    intro r hr
    rw [Ref.Mma.keepRegs_eq] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    all_goals first
      | exact c3
      | exact c462
      | exact c463
      | exact c464
      | exact c465
      | exact c2020
      | exact c1949
      | exact c534.trans (expected_base hp).symm
      | exact c466.trans (congrArg some (splits_shift _)).symm
      | simp only [workerRegs5, dispatchRegs, Dispatch.valueOf, startRegs, Startup.valueOf,
          Startup.values, Startup.table, Startup.tableRegisters_eq, List.zip_cons_cons,
          List.zip_nil_left, List.lookup, Nat.reduceBEq, Option.getD_some]
        rwa [Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨hpc, hsub, hacc, hf, hk, ?_, ?_, ?_⟩, nofun, rfl⟩
  · rw [show Ref.Dispatch.regLow = 3 by kernel_rfl]
    exact hk 3 (by decide +kernel)
  · rw [show Ref.Dispatch.regWarpWord = 465 by kernel_rfl]
    exact (hk 465 (by decide +kernel)).trans expected_word
  · rw [show Ref.Dispatch.regSmemBase = 534 by kernel_rfl]
    exact (hk 534 (by decide +kernel)).trans (expected_base hp)

theorem worker_return5 (hp : Pre Q L m) :
    SiteMachine.Back head5 roles5 (workerBack5 Q L g w x) := by
  intro i d p t he ha _
  cases i with
  | loader n =>
    change (if d.site = .dispatch then some _ else none) = some p at he
    split at he
    next hs =>
      obtain rfl := Option.some.inj he
      obtain ⟨R, hkeep, hat⟩ := ha
      obtain ⟨hpc, hsub, hacc, hf, hF⟩ := Ref.Loader.exit_contract hs hat
      have hk : Keep t.regs := fun r hr => (hF r (noLoaderWrites r hr)).trans (hkeep r hr)
      refine ⟨⟨hpc, hsub, hacc, hf, hk, ?_, ?_, ?_⟩, nofun⟩
      · rw [show Ref.Dispatch.regLow = 3 by kernel_rfl]
        exact hk 3 (by decide +kernel)
      · rw [show Ref.Dispatch.regWarpWord = 465 by kernel_rfl]
        exact (hk 465 (by decide +kernel)).trans expected_word
      · rw [show Ref.Dispatch.regSmemBase = 534 by kernel_rfl]
        exact (hk 534 (by decide +kernel)).trans (expected_base hp)
    next => cases he
  | mma n =>
    change (if d.site = .dispatch then some _ else none) = some p at he
    split at he
    next hs =>
      obtain rfl := Option.some.inj he
      exact ⟨Ref.Mma.exit_dispatch ha hs (fun _ h => h) rfl expected_word, nofun⟩
    next => cases he

theorem worker_steps5 (hp : Pre Q L m) (d : (workerCode5 Q L g w x).D) :
    (workerCode5 Q L g w x).StepAt d := by
  apply SiteMachine.loop_steps (fun d _ => Ref.Dispatch.stepAt keep_stable d) _
    worker_enter5 (worker_return5 hp) _ d
  · rintro (n | n) s _
    · exact Ref.Loader.stepAt_machineFor hp (fun _ => workerKeep5_entry)
        ⟨expected, fun _ _ => rfl⟩ s
    · exact Ref.Mma.stepAt hp s
  · rintro (n | n) <;> rfl

/-- The words a strict step of a loader state needs: the loop's counter and limit at the loop
test, the page words a read returns. -/
@[expose] def LoaderTyped (s : Ref.Loader.D) (e : Event) : Prop :=
  (s.site = .beginBar → (Ref.Loader.wordOf s.counter).isSome ∧
    (Ref.Loader.wordOf s.limit).isSome) ∧
  ((∃ u, s.site = .page u) →
    ∀ a bs v, e.kind = .rd a bs → rebuild 3 bs = .ok v → ∃ p, v = .bits 32 p)

/-- The words a strict step of an MMA state needs: the loaded iteration count at the loop entry,
the words the broadcasts deliver. -/
@[expose] def MmaTyped (s : Ref.Mma.D) (e : Event) : Prop :=
  (s.site = .bar0 → (Ref.Mma.wordBits s.word).isSome) ∧
  ((s.site = .qkShfl ∨ s.site = .pvShfl) →
    ∀ a b c y ok, e.kind = .shfl .idx a b c y ok → (Ref.Mma.wordBits y).isSome)

/-- **The native worker machine steps strictly** when the TMEM base word is a `b32` and the
words its loader and MMA states read are words. -/
theorem worker_stepFor5 (hp : Pre Q L m) (h463 : ∃ n, expected 463 = some (V5.Core.b32 n))
    (d : (workerCode5 Q L g w x).D) (e : Event)
    (hload : ∀ r s, d = .inr ⟨.loader r, s⟩ → LoaderTyped s e)
    (hmma : ∀ r s, d = .inr ⟨.mma r, s⟩ → MmaTyped s e) :
    (workerCode5 Q L g w x).StepFor d e := by
  have hinit : ∀ i, workerBack5 Q L g w x i (roles5 i).init = none := by
    rintro (n | n) <;> rfl
  intro t u ins ha hi hc hf
  rcases d with s | ⟨i, s⟩
  · exact SiteMachine.loop_inl_stepFor (P := head5) (R := roles5) (exit := workerEntry)
      (back := workerBack5 Q L g w x) (fun _ => Ref.Dispatch.stepFor keep_stable s e)
      worker_enter5 hinit ins ha hi hc hf
  · cases i with
    | loader r =>
      obtain ⟨hw, hty⟩ := hload r s rfl
      exact SiteMachine.loop_inr_stepFor (P := head5) (R := roles5) (exit := workerEntry)
        (back := workerBack5 Q L g w x) (i := .loader r)
        (fun _ => Ref.Loader.stepFor_machineFor hp (fun _ => workerKeep5_entry) s e hw hty)
        worker_enter5 (worker_return5 hp) hinit ins ha hi hc hf
    | mma r =>
      obtain ⟨hw, hty⟩ := hmma r s rfl
      exact SiteMachine.loop_inr_stepFor (P := head5) (R := roles5) (exit := workerEntry)
        (back := workerBack5 Q L g w x) (i := .mma r)
        (fun _ => Ref.Mma.stepFor hp s e h463 hw hty)
        worker_enter5 (worker_return5 hp) hinit ins ha hi hc hf


end
end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.Data -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX.V5.Core (b32)
open PTX PTX.Proof Loader.Word32

noncomputable section

/-- The register values passed at pc 574. The signed quotient in 486 and
its nonnegative part in 487 remain distinct for arbitrary sequence words. -/
@[expose] def dataEntry (Q : Params) (L : Launch) (g : Nat) (w : Value) (d : Prologue.Control.D) :
    Softmax.Control.Entry :=
  let c := L.ctaidOf (g/L.block)
  let x := addi (Lib.word d.seq) 127
  let blocks := Prologue.Control.iters Q.splits (c.get .x) (Prologue.Control.div128 x)
  {base := w
   split := c.get .x
   qlen := (Prologue.Control.qlen d).toNat
   prior := Prologue.Control.subValue d.seq (Prologue.Control.subValue d.last d.first)
   nbias := (shru (Prologue.Control.positive (addi (Prologue.Control.past d) (-1023))) 7).toNat
   biasOffset := (andi (add32 x (shru (shrs x 31) 25)) (-128)).toNat
   blocks := blocks.toNat
   limit := (Prologue.Control.positive blocks).toNat
   head := c.get .y * 6
   firstWord := d.first
   stride := Q.strideRel
   splits := Q.splits
   tokens := Q.nTok
   rel := Q.relBase
   outBase := Q.oBase
   lseBase := Q.lseBase}

@[expose] def dataExit (Q : Params) (L : Launch) (g : Nat) (w : Value) (d : Prologue.Control.D) :=
  if d.site = .exit then some (dataEntry Q L g w d) else none

open Classical in
/-- The address numbers of the epilogue: those of the Softmax entry when it passed the handoff
checks (`Softmax.Control.Entry.Ok`), zeros otherwise. -/
@[expose] def epiAddr (e : Softmax.Control.Entry) : Epilogue.Control.Addr :=
  if h : (Ref.Mma.wordBits e.firstWord).isSome ∧ e.tokens * e.split + 11 < 2^31 then
    ⟨e.split,e.head,e.tokens,e.firstWord,e.outBase,e.lseBase,h⟩
  else ⟨0,0,0,b32 0,0,0,⟨rfl,by decide⟩⟩

@[expose] def epiEntry (e : Softmax.Control.Entry) (t : Nat) : Epilogue.Control.Entry :=
  ⟨e.base,decide (e.blocks=0 ∨ 2^31≤e.blocks),Softmax.Control.validRow e t,epiAddr e⟩

theorem epiEntry_eq' {e : Softmax.Control.Entry}
    (h : (Ref.Mma.wordBits e.firstWord).isSome ∧ e.tokens * e.split + 11 < 2^31) (t : Nat) :
    epiEntry e t = ⟨e.base,decide (e.blocks=0 ∨ 2^31≤e.blocks),Softmax.Control.validRow e t,
      ⟨e.split,e.head,e.tokens,e.firstWord,e.outBase,e.lseBase,h⟩⟩ := by
  simp only [epiEntry, epiAddr, h.1, h.2, and_self, ↓reduceDIte]

theorem epiEntry_eq {e : Softmax.Control.Entry} (ok : e.Ok) (t : Nat) :
    epiEntry e t = ⟨e.base,decide (e.blocks=0 ∨ 2^31≤e.blocks),Softmax.Control.validRow e t,
      ⟨e.split,e.head,e.tokens,e.firstWord,e.outBase,e.lseBase,
        ⟨ok.firstRegBits,ok.addrRange⟩⟩⟩ :=
  epiEntry_eq' ⟨ok.firstRegBits,ok.addrRange⟩ t

@[expose] def epiExit (d : Softmax.Control.D) : Option Unit :=
  if d.site = .epilogue then some () else none

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.DataBounds -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof Loader.Word32

private theorem limit_eq_DataBounds (b : BitVec 64) (hb : b.toNat<2^32) :
    (Prologue.Control.positive b).toNat = if b.toNat < 2^31 then b.toNat else 0 := by
  simp only [Prologue.Control.positive,scmpi,PTX.compare,r32,truncBits,BitVec.toNat_ofNat,
    toSigned,Int.reducePow]
  generalize b.toNat = z at hb ⊢
  split_ifs <;> simp_all <;> omega

private theorem toNat_andi_le (x : BitVec 64) (n : Int) :
    (andi x n).toNat ≤ (i32 n).toNat := by
  simp only [andi, BitVec.toNat_and]
  exact Nat.and_le_right

private theorem word_bound_DataBounds (v : BitVec 64) : (truncBits 32 v).toNat < 2^32 := by
  simp only [truncBits,BitVec.toNat_ofNat]; omega

theorem dataEntry_ok {Q L m g w d} (hp : Pre Q L m) (hg : g<L.threads)
    (words : Prologue.Control.Words d) : (dataEntry Q L g w d).Ok := by
  let split := (L.ctaidOf (g/L.block)).get .x
  let x := addi (Lib.word d.seq) 127
  let blocks := Prologue.Control.iters Q.splits split (Prologue.Control.div128 x)
  have hb : blocks.toNat < 2^32 := word_bound_DataBounds _
  refine ⟨hb,limit_eq_DataBounds blocks hb,words.1,word_bound_DataBounds _,?_,?_,
    Prologue.Control.key_range hp split (Lib.coordinate_bounds hp hg).1 x,?_⟩
  · change (shru _ 7).toNat < _
    change ((r32 _) >>> 7).toNat < _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    unfold r32
    have := word_bound_DataBounds
        (Prologue.Control.positive (addi (Prologue.Control.past d) (-1023)))
    omega
  · change (andi _ (-128)).toNat < _
    exact lt_of_le_of_lt (toNat_andi_le ..) (by decide)
  · exact Lib.split_index_small hp (Lib.coordinate_bounds hp hg).1

theorem soft_initial_inv {Q L m g w d} (hp : Pre Q L m) (hg : g<L.threads)
    (words : Prologue.Control.Words d) :
    Softmax.Control.Inv (dataEntry Q L g w d) (g%L.block) {} := by
  refine ⟨dataEntry_ok hp hg words,?_,Nat.zero_le _,fun _ => rfl,?_,?_,?_,?_⟩
  · rw [hp.block]; omega
  · intro _ h; cases h
  · intro _ h; cases h
  · intro h; cases h
  · intro _ h; exact (h rfl).elim

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.DataMachine5 -/

section

public section

/-! # The data role as native V5 machines (`Common/DataMachine5.lean`)

The data warps run the prologue (`Ref.Prologue.machine`), hand over at pc 574 to the softmax
(`Ref.Softmax.machine`, parameterised by the hand-off register file `R0`) and at pc 2565 to the
epilogue (`Ref.Epilogue.machine`). This module glues the three native machines with
`SiteMachine.branch`:

* `softEx e L g`: the softmax machine with its register file hidden: a concrete state is one of
  `Ref.Softmax.machine e L g R0` for some `R0` meeting `SoftIn` (the softmax entry contract and
  the hand-off registers the epilogue reads and the softmax never writes);
* `softCode5 e L g`: `softEx` followed by the epilogue of `epiEntry5 e (g % L.block)`;
* `dataCode5 Q L g w`: the prologue followed by `softCode5 (dataEntry5 Q L g w d)`.

The hand-offs `data_handoff5` (pc 574) and `soft_handoff5` (pc 2565) are proved here;
`data_steps5` takes the step obligations of the native prologue and softmax as hypotheses.
`data_enter5` is the startup's `.dp` exit to the first prologue state.

`dataEntry5`, `epiEntry5`, `dataExit5`, `epiExit5` transcribe `dataEntry`, `epiEntry`,
`dataExit`, `epiExit` of `Common/Data.lean` in the Flow-free vocabulary of `Ref/Prologue.lean`
and `Ref/Epilogue.lean`; they are the legacy definitions by `rfl` (`epiEntry5_eq_legacy`). -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5 PTX.V5.Core

noncomputable section

/-! ## The hand-off records -/

section Records
open Ref.Prologue

/-- The softmax entry at pc 574 (`dataEntry` of `Common/Data.lean`): the register values the
prologue computes, read as natural numbers. -/
@[expose] def dataEntry5 (Q : Params) (L : Launch) (g : Nat) (w : Value)
    (d : Prologue.Control.D) : Softmax.Control.Entry :=
  {base := w
   split := ctaX L g
   qlen := (word (lenV d)).toNat
   prior := priorV d
   nbias := (shru (positive (addi (word (priorV d)) (-1023))) 7).toNat
   biasOffset := (andi (biased d) (-128)).toNat
   blocks := (numW Q L g d).toNat
   limit := (positive (numW Q L g d)).toNat
   head := ctaY L g * 6
   firstWord := d.first
   stride := Q.strideRel
   splits := Q.splits
   tokens := Q.nTok
   rel := Q.relBase
   outBase := Q.oBase
   lseBase := Q.lseBase}

/-- The prologue hands over at its last site. -/
@[expose] def dataExit5 (Q : Params) (L : Launch) (g : Nat) (w : Value)
    (d : Prologue.Control.D) : Option Softmax.Control.Entry :=
  if d.site = .exit then some (dataEntry5 Q L g w d) else none

end Records

open Classical in
/-- The address numbers of the epilogue (`epiAddr`): those of the softmax entry when the first
token reads as bits and the row index fits, zeros otherwise. -/
@[expose] def epiAddr5 (e : Softmax.Control.Entry) : Epilogue.Control.Addr :=
  if h : (Epilogue.Control.bitsOf e.firstWord).isSome ∧ e.tokens * e.split + 11 < 2^31 then
    ⟨e.split, e.head, e.tokens, e.firstWord, e.outBase, e.lseBase, h⟩
  else ⟨0, 0, 0, b32 0, 0, 0, ⟨rfl, by decide⟩⟩

/-- The epilogue entry of thread `t` (`epiEntry`). -/
@[expose] def epiEntry5 (e : Softmax.Control.Entry) (t : Nat) : Epilogue.Control.Entry :=
  ⟨e.base, decide (e.blocks = 0 ∨ 2^31 ≤ e.blocks), Softmax.Control.validRow e t, epiAddr5 e⟩

/-- The softmax hands over at its first epilogue poll. -/
@[expose] def epiExit5 (d : Softmax.Control.D) : Option Unit :=
  if d.site = .epilogue then some () else none

theorem epiEntry5_eq {e : Softmax.Control.Entry}
    (h : (Epilogue.Control.bitsOf e.firstWord).isSome ∧ e.tokens * e.split + 11 < 2^31)
    (t : Nat) :
    epiEntry5 e t = ⟨e.base, decide (e.blocks = 0 ∨ 2^31 ≤ e.blocks),
      Softmax.Control.validRow e t, ⟨e.split, e.head, e.tokens, e.firstWord, e.outBase,
        e.lseBase, h⟩⟩ := by
  simp only [epiEntry5, epiAddr5, h.1, h.2, and_self, ↓reduceDIte]

/-! ## The softmax with its hand-off register file hidden -/

open Ref.Epilogue (rLow rBase rWarp rTmBase rTokens rFirst rLseBase rOut rFinal oFinal) in
/-- The hand-off registers the epilogue reads at pc 2565 that the softmax code never writes. -/
structure EpiIn (e : Softmax.Control.Entry) (L : Launch) (g : Nat)
    (R0 : Nat → Option Value) : Prop where
  low : R0 rLow = some (.pred (decide (g % L.block < 32)))
  base : R0 rBase = some e.base
  warp : R0 rWarp = some (b32 (g % L.block / 32))
  tmBase : R0 rTmBase = some (Ref.Epilogue.addBase e.base 256)
  tokens : R0 rTokens = some (b32 e.tokens)
  first : R0 rFirst = some e.firstWord
  lse : R0 rLseBase = some (b64 e.lseBase)
  out : R0 rOut = some (b64 e.outBase)
  final : R0 rFinal = some (b32 ((L.sharedBase + oFinal) % 2^32))
  /-- The address of `o_done`, polled by the softmax. -/
  oDone : R0 623 = some (b32 ((L.sharedBase + 213312) % 2^32))

/-- **The softmax hand-off contract**: the softmax entry registers and those of `EpiIn`. -/
@[expose] def SoftIn (e : Softmax.Control.Entry) (L : Launch) (g : Nat)
    (R0 : Nat → Option Value) : Prop :=
  Ref.Softmax.EntryRegs e L g R0 ∧ EpiIn e L g R0

/-- **The softmax machine with the hand-off register file hidden**: the states, pcs, guards,
invariant and transition of `Ref.Softmax.machine e L g R0`, which do not depend on `R0`. -/
@[expose, reducible] def softEx (e : Softmax.Control.Entry) (L : Launch) (g : Nat) :
    SiteMachine .deferred kernel Assumptions.all L g where
  D := Ref.Softmax.D
  init := {}
  pc d := Ref.Softmax.Site.pc d.site
  AtD d t := ∃ R0, SoftIn e L g R0 ∧ Ref.Softmax.AtD e L g R0 d t
  atD_pc h := by obtain ⟨_, _, h⟩ := h; exact Ref.Softmax.atD_pc h
  atD_fault h := by obtain ⟨_, _, h⟩ := h; exact Ref.Softmax.atD_fault h
  guardOk := Ref.Softmax.guardOk
  guardOk_sound h hg := by obtain ⟨_, _, h⟩ := h; exact Ref.Softmax.guardOk_sound h hg
  inv := Softmax.Control.Inv e (g % L.block)
  next := Softmax.Control.next e L g

/-- The softmax followed by its epilogue. -/
@[expose, reducible] def softCode5 (e : Softmax.Control.Entry) (L : Launch) (g : Nat) :
    SiteMachine .deferred kernel Assumptions.all L g :=
  SiteMachine.branch (softEx e L g)
    (fun _ : Unit => Ref.Epilogue.machine (epiEntry5 e (g % L.block)) L g) epiExit5

/-- **The data role**: the prologue, the softmax and the epilogue. -/
@[expose, reducible] def dataCode5 (Q : Params) (L : Launch) (g : Nat) (w : Value) :
    SiteMachine .deferred kernel Assumptions.all L g :=
  SiteMachine.branch (Ref.Prologue.machine Q L g w) (fun e => softCode5 e L g)
    (dataExit5 Q L g w)

variable {Q : Params} {L : Launch} {g : Nat} {w : Value} {m : Mem0}

/-! ## Steps of the hidden softmax -/

/-- A register file meeting the softmax entry contract of any entry. -/
private def witness (e : Softmax.Control.Entry) (L : Launch) (g : Nat) :
    Nat → Option Value := fun r =>
  if r = 462 then some (b32 (g % L.block)) else
  if r = 481 then some (b32 e.qlen) else
  if r = 478 then some (b32 e.split) else
  if r = 483 then some (b32 e.nbias) else
  if r = 486 then some (b32 e.blocks) else
  if r = 487 then some (b32 e.limit) else
  if r = 532 then some (b32 e.splits) else
  if r = 490 then some (b32 e.head) else
  if r = 177 then some (.pred (decide (g % L.block % 128 = 0))) else
  if r = 666 then some (Ref.Softmax.u32 L.sharedBase) else
  if r = 463 then some e.base else
  if r = 491 then some (b32 256) else none

private theorem witness_entry (e : Softmax.Control.Entry) (L : Launch) (g : Nat) :
    Ref.Softmax.EntryRegs e L g (witness e L g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, fun _ => rfl⟩
  · rw [show Ref.Softmax.rTid = 462 by kernel_rfl]; rfl
  · rw [show Ref.Softmax.rQlen = 481 by kernel_rfl]; rfl
  · rw [show Ref.Softmax.rSplit = 478 by kernel_rfl]; rfl
  · rw [show Ref.Softmax.rNbias = 483 by kernel_rfl]; rfl
  · rw [show Ref.Softmax.rBlocks = 486 by kernel_rfl]; rfl
  · rw [show Ref.Softmax.rLimitW = 487 by kernel_rfl]; rfl
  · rw [show Ref.Softmax.rSplits = 532 by kernel_rfl]; rfl
  · rw [show Ref.Softmax.rHead = 490 by kernel_rfl]; rfl
  · rw [show Ref.Softmax.rLead = 177 by kernel_rfl]; rfl

/-- **Steps of the hidden softmax** from those of the softmax for every entry register file. -/
theorem softEx_stepAt {e : Softmax.Control.Entry} {d : Ref.Softmax.D}
    (hS : ∀ R0, Ref.Softmax.EntryRegs e L g R0 → (Ref.Softmax.machine e L g R0).StepAt d) :
    (softEx e L g).StepAt d := by
  refine ⟨fun hi => (hS _ (witness_entry e L g)).site hi, ?_⟩
  rintro t ev u ins ⟨R0, hin, ha⟩ hi hc hf
  rcases (hS R0 hin.1).step ins ha hi hc hf with (hn | ⟨d', t', hn, hr, hg⟩) | ⟨hn, hd⟩
  · exact .inl (.inl hn)
  · refine .inl (.inr ⟨d', t', hn, hr, ?_⟩)
    rcases hg with ⟨ha', hi'⟩ | hUb
    · exact .inl ⟨⟨R0, hin, ha'⟩, hi'⟩
    · exact .inr hUb
  · exact .inr ⟨hn, hd⟩

/-! ## The epilogue hand-off (pc 2565) -/

private theorem noSoftWrites :
    ∀ r ∈ [3, 462, 463, 464, 478, 491, 533, 610, 624, 2023, 2024],
      r ∉ Ref.Softmax.softmaxWrites := by
  decide +kernel

private theorem token_eq (t : Nat) : Softmax.Control.token t = Epilogue.Control.token t := rfl

private theorem head_eq (h t : Nat) :
    Ref.Softmax.u32 (h + Softmax.Control.headInGroup t) =
      b32 ((h + Epilogue.Control.headInGroup t) % 2^32) := rfl

private theorem bitsOf_eq (v : Value) :
    Softmax.Control.bitsOf v = Epilogue.Control.bitsOf v := by
  cases v <;> rfl

/-- **The softmax-to-epilogue hand-off**: a concrete state of the softmax's exit is one of the
epilogue's first state for `epiEntry5`. -/
theorem soft_handoff5 {e : Softmax.Control.Entry} :
    SiteMachine.Handoff (softEx e L g)
      (fun _ : Unit => Ref.Epilogue.machine (epiEntry5 e (g % L.block)) L g) epiExit5 := by
  rintro ⟨s, i, v⟩ _ t hx ⟨R0, ⟨hE, hK⟩, hpc, hsub, hacc, hf, hF, hC, -⟩ hinv
  change (if s = .epilogue then some () else none) = some _ at hx
  split at hx
  · rename_i hs
    subst hs
    obtain ⟨⟨hTok, hHead, hValid, hCol⟩, hSkip, hPar⟩ := hC
    have ok := hinv.entry
    have hgood : (Epilogue.Control.bitsOf e.firstWord).isSome ∧
        e.tokens * e.split + 11 < 2^31 := ⟨bitsOf_eq _ ▸ ok.firstBits, ok.addrRange⟩
    have fr : ∀ r ∈ [3, 462, 463, 464, 478, 491, 533, 610, 624, 2023, 2024],
        t.regs r = R0 r := fun r hr => hF r (noSoftWrites r hr)
    refine ⟨⟨hpc, hsub, hacc, hf, ?_⟩, trivial⟩
    rw [epiEntry5_eq hgood]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [Ref.Epilogue.rLow_eq, fr 3 (by simp)]
      have h := hK.low; rwa [Ref.Epilogue.rLow_eq] at h
    · rw [Ref.Epilogue.rBase_eq, fr 463 (by simp)]
      have h := hK.base; rwa [Ref.Epilogue.rBase_eq] at h
    · rw [Ref.Epilogue.rValid_eq]
      rw [show Ref.Softmax.rValid = 175 by kernel_rfl] at hValid
      exact hValid
    · rw [Ref.Epilogue.rTid_eq, fr 462 (by simp)]
      have h := hE.tid; rwa [show Ref.Softmax.rTid = 462 by kernel_rfl] at h
    · rw [Ref.Epilogue.rWarp_eq, fr 464 (by simp)]
      have h := hK.warp; rwa [Ref.Epilogue.rWarp_eq] at h
    · rw [Ref.Epilogue.rTmBase_eq, fr 491 (by simp)]
      have h := hK.tmBase; rwa [Ref.Epilogue.rTmBase_eq] at h
    · rw [Ref.Epilogue.rTokens_eq, fr 533 (by simp)]
      have h := hK.tokens; rwa [Ref.Epilogue.rTokens_eq] at h
    · rw [Ref.Epilogue.rSplit_eq, fr 478 (by simp)]
      have h := hE.split; rwa [show Ref.Softmax.rSplit = 478 by kernel_rfl] at h
    · rw [Ref.Epilogue.rToken_eq]
      rw [show Ref.Softmax.rTok = 496 by kernel_rfl] at hTok
      exact hTok
    · rw [Ref.Epilogue.rHead_eq]
      rw [show Ref.Softmax.rHeadRow = 497 by kernel_rfl] at hHead
      exact hHead
    · rw [Ref.Epilogue.rFirst_eq, fr 610 (by simp)]
      have h := hK.first; rwa [Ref.Epilogue.rFirst_eq] at h
    · rw [Ref.Epilogue.rLseBase_eq, fr 2024 (by simp)]
      have h := hK.lse; rwa [Ref.Epilogue.rLseBase_eq] at h
    · rw [show Ref.Epilogue.rOut = 2023 by kernel_rfl, fr 2023 (by simp)]
      have h := hK.out; rwa [show Ref.Epilogue.rOut = 2023 by kernel_rfl] at h
    · rw [show Ref.Epilogue.rHalf = 1956 by kernel_rfl]
      rw [show Ref.Softmax.rCol = 1956 by kernel_rfl] at hCol
      exact hCol
    · rw [Ref.Epilogue.rSkip_eq]
      rw [show Ref.Softmax.rSkip = 173 by kernel_rfl] at hSkip
      exact hSkip
    · rw [Ref.Epilogue.rFinal_eq, fr 624 (by simp)]
      have h := hK.final; rwa [Ref.Epilogue.rFinal_eq] at h
    · rw [Ref.Epilogue.rZero_eq]
      rw [show Ref.Softmax.rPar0 = 1760 by kernel_rfl] at hPar
      exact hPar
  · cases hx

/-! ## Bounds of the softmax entry (`dataEntry_ok` of `Common/DataBounds.lean`) -/

section Bounds
open Loader.Word32

private theorem add_not_word {n q : Nat} (hq : q < n) (hn : n < 2 ^ 31) :
    add32 (W n) (not32 (W q)) = W (n - 1 - q) := by
  apply BitVec.eq_of_toNat_eq
  have hq' : q < 2 ^ 32 := by omega
  simp only [add32, not32, r32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_not]
  rw [Nat.mod_eq_of_lt (show q < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt hq', Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega)]
  omega

private theorem word_bound_DataMachine5 (v : BitVec 64) : (truncBits 32 v).toNat < 2^32 := by
  simp only [truncBits, BitVec.toNat_ofNat]; omega

private theorem limit_eq_DataMachine5 (b : BitVec 64) (hb : b.toNat < 2^32) :
    (Ref.Prologue.positive b).toNat = if b.toNat < 2^31 then b.toNat else 0 := by
  simp only [Ref.Prologue.positive, Ref.Prologue.scmpi, Ref.Prologue.r32, Ref.Prologue.i32,
    PTX.compare, truncBits, BitVec.toNat_ofNat, toSigned, Int.reducePow]
  generalize b.toNat = z at hb ⊢
  split_ifs <;> simp_all <;> omega

private theorem shift_range (x : BitVec 64) :
    ∃ y : Int, -(2^24) ≤ y ∧ y < 2^24 ∧ Ref.Prologue.div128 x = i32 y := by
  let v := add32 x (shru (shrs x 31) 25)
  let z := toSigned 32 (r32 v)
  have hz : -(2 ^ 31) ≤ z ∧ z < 2 ^ 31 := by
    simp only [z, toSigned, r32, truncBits, BitVec.toNat_ofNat]
    split_ifs <;> omega
  obtain ⟨lo, hi⟩ := hz
  refine ⟨z/128, ?_, ?_, rfl⟩ <;> dsimp only [z] <;> omega

private theorem signed_add (s : Nat) (z : Int) (lo : -(2^31) ≤ s+z) (hi : s+z < 2^31) :
    intOf .s 32 (r32 (add32 (W s) (i32 z))) = s+z := by
  simp only [intOf, ite_true, toSigned, r32, add32, i32, W, truncBits, BitVec.toNat_ofNat,
    BitVec.toNat_add, BitVec.toNat_ofInt]
  split <;> omega

private theorem signed_i32 (z : Int) (lo : -(2^31) ≤ z) (hi : z < 2^31) :
    toSigned 32 (r32 (i32 z)) = z := by
  simp only [toSigned, r32, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  split <;> omega

private theorem nat_i32 (z : Int) (lo : 0 ≤ z) (hi : z < 2^31) :
    (r32 (i32 z)).toNat = z.toNat := by
  simp only [r32, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

private theorem div_bounds (a : Int) (b : Nat) : min a 0 ≤ a.tdiv b ∧ a.tdiv b ≤ max a 0 ∧
    (a.tdiv b).toNat*b ≤ a.toNat := by
  cases a with
  | ofNat n =>
    have h := Nat.div_le_self n b
    have h' := Nat.div_mul_le_self n b
    change min (n:Int) 0 ≤ (↑(n/b):Int) ∧ (↑(n/b):Int) ≤ max (n:Int) 0 ∧ (n/b)*b≤n
    generalize n/b = k at *
    omega
  | negSucc n =>
    have h := Nat.div_le_self (n+1) b
    change min (Int.negSucc n) 0 ≤ -(↑((n+1)/b):Int) ∧
      -(↑((n+1)/b):Int) ≤ max (Int.negSucc n) 0 ∧ (-(↑((n+1)/b):Int)).toNat*b≤0
    rw [Int.toNat_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg _))]
    simp only [Int.negSucc_eq, zero_mul]
    generalize (n+1)/b = k at *
    omega

/-- The next softmax key stays a signed word (`Prologue.Control.key_range`). -/
private theorem key_range5 (hp : Pre Q L m) (s : Nat) (hs : s < Q.splits) (x : BitVec 64) :
    s + ((Ref.Prologue.positive (Ref.Prologue.iters Q.splits s (Ref.Prologue.div128 x))).toNat
      + 1) * Q.splits < 2^31 := by
  obtain ⟨y, lo, hi, hy⟩ := shift_range x
  let p := Q.splits-1-s
  let z : Int := p+y
  let q := z.tdiv (Q.splits : Int)
  have hp₁ := hp.splitsRange
  have pos := hp.splitsPos
  have small : Q.splits < 2^29 := by
    have le : Q.splits ≤ Q.splits*Q.nTok := Nat.le_mul_of_pos_right _ hp.nTokPos
    have slack := hp.outRangeSlack
    unfold heads headDim at slack
    omega
  have hz₁ : -(2^31) ≤ z := by dsimp [z, p]; omega
  have hz₂ : z < 2^31 := by dsimp [z, p]; omega
  have denom : intOf .s 32 (r32 (W Q.splits)) = Q.splits := by
    change toSigned 32 (r32 (W Q.splits)) = _
    rw [r32_W (by omega), toSigned_W (by omega)]
  have eq : Ref.Prologue.iters Q.splits s (Ref.Prologue.div128 x) = i32 q := by
    change intBits 32 ((intOf .s 32 (r32 (add32 (add32 (W Q.splits) (not32 (W s)))
      (Ref.Prologue.div128 x)))).tdiv (intOf .s 32 (r32 (W Q.splits)))) = i32 q
    rw [hy, add_not_word hs (by omega), signed_add _ _ hz₁ hz₂, denom]
    rfl
  rw [eq]
  obtain ⟨lb, ub, quot⟩ := div_bounds z Q.splits
  change min z 0 ≤ q at lb
  change q ≤ max z 0 at ub
  change q.toNat*Q.splits ≤ z.toNat at quot
  have hq₁ : -(2^31) ≤ q := by omega
  have hq₂ : q < 2^31 := by omega
  have test : Ref.Prologue.scmpi .gt .s (i32 q) 0 = decide (0<q) := by
    change decide (toSigned 32 (r32 (i32 q)) > toSigned 32 (i32 0)) = _
    rw [signed_i32 q hq₁ hq₂]
    rfl
  simp only [Ref.Prologue.positive, test, decide_eq_true_eq]
  split
  · rw [nat_i32 q (by omega) hq₂]
    rw [Nat.add_mul, Nat.one_mul]
    dsimp only [z, p] at quot
    omega
  · simp; omega

private theorem bitsOf_soft (v : Value) : Softmax.Control.bitsOf v = Ref.Prologue.bitsOf v := by
  cases v <;> rfl

/-- **The softmax entry is in range** (`dataEntry_ok`). -/
theorem dataEntry5_ok (hp : Pre Q L m) (hg : g < L.threads) {d : Prologue.Control.D}
    (hfirst : (Ref.Prologue.bitsOf d.first).isSome) : (dataEntry5 Q L g w d).Ok := by
  have hx := (Lib.coordinate_bounds hp hg).1
  have hb : (Ref.Prologue.numW Q L g d).toNat < 2^32 := word_bound_DataMachine5 _
  refine ⟨hb, limit_eq_DataMachine5 _ hb, bitsOf_soft _ ▸ hfirst, word_bound_DataMachine5 _, ?_, ?_,
    key_range5 hp _ hx _, Lib.split_index_small hp hx⟩
  · change (Ref.Prologue.shru _ 7).toNat < _
    change ((r32 _) >>> 7).toNat < _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := word_bound_DataMachine5
      (Ref.Prologue.positive (Ref.Prologue.addi (Ref.Prologue.word (Ref.Prologue.priorV d))
        (-1023)))
    unfold r32
    omega
  · change (r32 _ &&& i32 (-128)).toNat < _
    rw [BitVec.toNat_and]
    exact lt_of_le_of_lt Nat.and_le_right (word_bound_DataMachine5 _)

/-- The softmax's first invariant at the hand-off (`soft_initial_inv`). -/
theorem soft_initial_inv5 (hp : Pre Q L m) (hg : g < L.threads) {d : Prologue.Control.D}
    (hfirst : (Ref.Prologue.bitsOf d.first).isSome) :
    Softmax.Control.Inv (dataEntry5 Q L g w d) (g % L.block) {} := by
  refine ⟨dataEntry5_ok hp hg hfirst, ?_, Nat.zero_le _, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · rw [hp.block]; omega
  · intro _ h; cases h
  · intro _ h; cases h
  · intro h; cases h
  · intro _ h; exact (h rfl).elim

end Bounds

/-! ## The softmax hand-off (pc 574) -/

private theorem noProWrites :
    ∀ r ∈ [3, 462, 463, 464, 532], r ∉ Ref.Prologue.prologueWrites := by
  decide +kernel

private theorem trunc_trunc (x : BitVec 64) : truncBits 32 (truncBits 32 x) = truncBits 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat]
  omega

private theorem b32_toNat (x : BitVec 64) : b32 x.toNat = .bits 32 x := by
  simp [b32]

private theorem u32_small {n : Nat} (h : n < 2^32) : Ref.Prologue.u32 n = b32 n := by
  rw [Ref.Prologue.u32, Nat.mod_eq_of_lt h]

/-- A query length that survives as an integer reads back as its word. -/
private theorem len_word {a b : Value} (h : ∃ x, Ref.Prologue.subValue a b = .bits 32 x) :
    b32 (Ref.Prologue.word (Ref.Prologue.subValue a b)).toNat = Ref.Prologue.subValue a b := by
  obtain ⟨x, hx⟩ := h
  have bits_word (y : BitVec 64) : b32 (Ref.Prologue.word (.bits 32 (truncBits 32 y))).toNat =
      .bits 32 (truncBits 32 y) := by
    show b32 (truncBits 32 (truncBits 32 y)).toNat = _
    rw [trunc_trunc, b32_toNat]
  cases a with
  | ptr => simp [Ref.Prologue.subValue] at hx
  | _ => exact bits_word _

private theorem addBase_eq (v : Value) (δ : Nat) :
    Ref.Prologue.addBase v δ = Ref.Epilogue.addBase v δ := by
  cases v <;> rfl

/-- **The prologue-to-softmax hand-off**: a concrete state of the prologue's exit is one of the
hidden softmax's first state for `dataEntry5`, with its invariant. -/
theorem data_handoff5 (hp : Pre Q L m) (hg : g < L.threads) :
    SiteMachine.Handoff (Ref.Prologue.machine Q L g w) (fun e => softCode5 e L g)
      (dataExit5 Q L g w) := by
  rintro ⟨site, first, last, seq, el, br⟩ e t hx ⟨R0, hpc, hsub, hacc, hf, hE, hF, hR⟩ ⟨-, hpay⟩
  change (if site = .exit then some _ else none) = some e at hx
  split at hx
  · rename_i hs
    subst hs
    obtain rfl := Option.some.inj hx
    obtain ⟨⟨hX, -, -⟩, hRq, hMb, hPl, hTl⟩ := hR.1
    obtain ⟨hFirst, hLen, -, hNbias, -, -, -, hNum, hLimit, -, hHead, -, -⟩ := hRq
    obtain ⟨-, -, -, hArr⟩ := hPl
    obtain ⟨hTok, hLse, hOut, hBase, -⟩ := hTl
    have fr : ∀ r ∈ [3, 462, 463, 464, 532], t.regs r = R0 r :=
      fun r hr => hF r (noProWrites r hr)
    have coords := Lib.coordinate_bounds hp hg
    have hx' : Ref.Prologue.ctaX L g < 2^32 := by
      show (L.ctaidOf (g / L.block)).get .x < 2^32
      have := coords.1; have := hp.splitsRange; omega
    have hy' : Ref.Prologue.ctaY L g * 6 < 2^32 := by
      show (L.ctaidOf (g / L.block)).get .y * 6 < 2^32
      have := coords.2.1; unfold kvHeads at this; omega
    have hn' : Q.nTok < 2^32 := by have := hp.nTokRange; omega
    have hfirst : (Ref.Prologue.bitsOf first).isSome := hpay.1 (show 41 ≤ 574 by decide)
    have hlen := len_word (hpay.2 (show 130 ≤ 574 by decide))
    have hentry : Ref.Softmax.EntryRegs (dataEntry5 Q L g w ⟨.exit, first, last, seq, el, br⟩)
        L g t.regs := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [show Ref.Softmax.rTid = 462 by kernel_rfl, fr 462 (by simp)]
        have h := hE.tid; rwa [show Ref.Startup.regTid = 462 by kernel_rfl] at h
      · rw [show Ref.Softmax.rQlen = 481 by kernel_rfl]
        rw [show Ref.Prologue.regLen = 481 by kernel_rfl] at hLen
        rw [hLen]
        exact congrArg some hlen.symm
      · rw [show Ref.Softmax.rSplit = 478 by kernel_rfl]
        rw [show Ref.Prologue.regX = 478 by kernel_rfl, u32_small hx'] at hX
        exact hX
      · rw [show Ref.Softmax.rNbias = 483 by kernel_rfl]
        rw [show Ref.Prologue.regNbias = 483 by kernel_rfl] at hNbias
        rw [hNbias]
        exact congrArg some (b32_toNat _).symm
      · rw [show Ref.Softmax.rBlocks = 486 by kernel_rfl]
        rw [show Ref.Prologue.regNum = 486 by kernel_rfl] at hNum
        rw [hNum]
        exact congrArg some (b32_toNat _).symm
      · rw [show Ref.Softmax.rLimitW = 487 by kernel_rfl]
        rw [show Ref.Prologue.regLimit = 487 by kernel_rfl] at hLimit
        rw [hLimit]
        exact congrArg some (b32_toNat _).symm
      · rw [show Ref.Softmax.rSplits = 532 by kernel_rfl, fr 532 (by simp)]
        have h := hE.splits; rwa [show Ref.Startup.regSplits = 532 by kernel_rfl] at h
      · rw [show Ref.Softmax.rHead = 490 by kernel_rfl]
        rw [show Ref.Prologue.regHead6 = 490 by kernel_rfl, u32_small hy'] at hHead
        exact hHead
      · rw [show Ref.Softmax.rLead = 177 by kernel_rfl]
        rw [show Ref.Prologue.regArrG = 177 by kernel_rfl] at hArr
        exact hArr
      · have h := hMb.1
        rwa [show Ref.Prologue.regSmem = 666 by kernel_rfl] at h
      · rw [fr 463 (by simp)]
        have h := hE.tmem; rwa [show Ref.Startup.regTmem = 463 by kernel_rfl] at h
      · intro h0
        rw [show Ref.Prologue.regBase256 = 491 by kernel_rfl] at hBase
        rw [hBase]
        rw [show w = b32 0 from h0]
        rfl
    have hepi : EpiIn (dataEntry5 Q L g w ⟨.exit, first, last, seq, el, br⟩) L g t.regs := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Ref.Epilogue.rLow_eq, fr 3 (by simp)]
        have h := hE.p3; rwa [show Ref.Startup.regP3 = 3 by kernel_rfl] at h
      · rw [Ref.Epilogue.rBase_eq, fr 463 (by simp)]
        have h := hE.tmem; rwa [show Ref.Startup.regTmem = 463 by kernel_rfl] at h
      · rw [Ref.Epilogue.rWarp_eq, fr 464 (by simp)]
        have h := hE.warp; rwa [show Ref.Startup.regWarp = 464 by kernel_rfl] at h
      · rw [Ref.Epilogue.rTmBase_eq]
        rw [show Ref.Prologue.regBase256 = 491 by kernel_rfl, addBase_eq] at hBase
        exact hBase
      · rw [Ref.Epilogue.rTokens_eq]
        rw [show Ref.Prologue.regTokens = 533 by kernel_rfl, u32_small hn'] at hTok
        exact hTok
      · rw [Ref.Epilogue.rFirst_eq]
        rw [show Ref.Prologue.regFirst = 610 by kernel_rfl] at hFirst
        exact hFirst
      · rw [Ref.Epilogue.rLseBase_eq]
        rw [show Ref.Prologue.regLse = 2024 by kernel_rfl] at hLse
        exact hLse
      · rw [show Ref.Epilogue.rOut = 2023 by kernel_rfl]
        rw [show Ref.Prologue.regOut = 2023 by kernel_rfl] at hOut
        exact hOut
      · rw [Ref.Epilogue.rFinal_eq]
        have h := hMb.2 11 (by decide)
        rw [show Ref.Prologue.regMbar 11 = 624 by kernel_rfl] at h
        exact h
      · have h := hMb.2 10 (by decide)
        rw [show Ref.Prologue.regMbar 10 = 623 by kernel_rfl] at h
        exact h
    refine ⟨⟨t.regs, ⟨hentry, hepi⟩, hpc, hsub, hacc, hf, fun _ _ => rfl, trivial, nofun⟩,
      soft_initial_inv5 hp hg hfirst, rfl⟩
  · cases hx

/-! ## Steps of the data role -/

/-- **Steps of the data role**, from the steps of the native prologue at its non-exit states and
of the native softmax for every entry register file; the epilogue's are `Ref.Epilogue.stepAt`. -/
theorem data_steps5 (hp : Pre Q L m) (hg : g < L.threads)
    (hPro : ∀ d : Prologue.Control.D, d.site ≠ .exit → (Ref.Prologue.machine Q L g w).StepAt d)
    (hSoft : ∀ e R0, Ref.Softmax.EntryRegs e L g R0 →
      ∀ d, (Ref.Softmax.machine e L g R0).StepAt d) :
    ∀ d, (dataCode5 Q L g w).StepAt d :=
  SiteMachine.branch_steps
    (fun d hx => hPro d (fun hs => by simp [dataExit5, hs] at hx))
    (fun e => SiteMachine.branch_steps (fun d _ => softEx_stepAt (fun R0 h => hSoft e R0 h d))
      (fun _ d => Ref.Epilogue.stepAt hp d) soft_handoff5)
    (data_handoff5 hp hg)

/-! ## The startup's `.dp` exit -/

/-- **Entry of the data role**: a concrete state of the startup's `.dp` exit is one of the data
role's first state (the prologue's `setmaxnreg` at pc 27), with its invariant. -/
theorem data_enter5 {tm : Nat} {x : BitVec 64} {t : TState}
    (h : Ref.Startup.AtD Q L g ⟨.enter .dp, tm, x, w⟩ t) :
    (dataCode5 Q L g w).AtD (dataCode5 Q L g w).init t ∧
      (dataCode5 Q L g w).inv (dataCode5 Q L g w).init := by
  obtain ⟨hpc, hsub, hacc, hf, hc, hr⟩ := h
  obtain ⟨c3, c462, cS, cHc, cHr, cPr, cSb, cBt, cKv, cSm⟩ := hc
  obtain ⟨r463, r464, -, rRel, rQs, -, rCu, rSeq, rRl, rQ⟩ := hr
  refine ⟨⟨t.regs, hpc, hsub, hacc, hf, ⟨c3, c462, r463, r464, cS, cHc, cHr, cPr, cSb, cBt, cKv,
    cSm, rRel, rQs, rCu, rSeq, rRl, rQ⟩, fun _ _ => rfl, trivial⟩,
    ⟨⟨rfl, rfl, rfl⟩, fun h => absurd (show 41 ≤ 27 from h) (by decide),
      fun h => absurd (show 130 ≤ 27 from h) (by decide)⟩, rfl⟩

/-! ## The legacy hand-off records -/

theorem epiEntry5_eq_legacy : epiEntry5 = epiEntry := rfl

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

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

/-! ## Common.Sound -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof

variable {Q : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- A startup state that enters no role is no exit of the native startup. -/
theorem exit_of_enterOf {d : Startup.D} (h : Startup.enterOf d = none) :
    Ref.Startup.exit d = none := by
  obtain ⟨site, tm, x, w⟩ := d
  cases site <;> simp_all [Startup.enterOf, Ref.Startup.exit]

/-- The hand-off of the native startup to the roles and stubs. -/
theorem thread_handoff5 (hp : Pre Q L m) :
    V5.SiteMachine.Handoff (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) := by
  intro d j t hx hat hinv
  obtain ⟨site, tm, x, w⟩ := d
  cases site <;> simp [T5.gatedExit, Startup.enterOf] at hx
  rename_i r
  cases r
  · simp only [sel] at hx
    subst hx
    exact data_enter5 hat
  · simp only [sel] at hx
    subst hx
    exact worker_start5 hp hat

/-- The thread's first state is a concrete state of the startup's. -/
theorem thread_start (hp : Pre Q L m) :
    ∃ t, Relation.ReflTransGen (Tau kernel Assumptions.all L g) {} t ∧
      (thread Q L g).AtD (thread Q L g).init t ∧ (thread Q L g).inv (thread Q L g).init := by
  obtain ⟨t, ht, ha, hi⟩ := Ref.Startup.start (g := g) hp
  have hx : Startup.enterOf (Startup.init L g) = none := by unfold Startup.init; split <;> rfl
  refine ⟨t, ht, ?_⟩
  rw [thread_init_eq]
  exact ⟨ha, hi, T5.gatedExit_none.mpr hx⟩

/-- **The thread machine is sound.** -/
theorem thread_sound (hp : Pre Q L m) (hg : g < L.threads) : (thread Q L g).Sound := by
  obtain ⟨t0, ht0, hg0⟩ := Ref.Startup.start (g := g) hp
  apply V5.SiteMachine.counted_sound
  apply V5.SiteMachine.branch_sound
    ⟨t0, ht0, V5.SiteMachine.good_of_atD (C := (Ref.Startup.machine Q L g).toDeferred) hg0.1 hg0.2⟩
  · intro d hx
    apply V5.SiteMachine.StepAt.toDeferred
    exact Ref.Startup.stepAt hp d (exit_of_enterOf (T5.gatedExit_none.mp hx))
  · rintro (i | r) d
    · cases i with
      | dispatch => exact worker_steps5 hp d
      | prologue =>
        exact data_steps5 hp hg (fun d _ => Ref.Prologue.stepAt_all hp d)
          (fun _ _ hE => Ref.Softmax.stepAt' hE) d
    · exact T5.stop_steps (by cases r <;> decide +kernel) d
  · exact thread_handoff5 hp

/-- The concrete state that fires an event of the thread machine. -/
theorem thread_fired {X : Execution} {k : Nat} {e : Event} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) {d : (thread Q L g).D}
    (he : X.get (g, k) = some e) (hs : V5.Frame.stateAt (thread Q L) X g k = some (some d))
    (hu : ∀ f, e.kind ≠ .ub f) :
    ∃ t ins o, (thread Q L g).AtD d t ∧ (thread Q L g).inv d ∧
      kernel.code[(thread Q L g).pc d]? = some ins ∧
      Fires ((thread Q L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e o :=
  Frame5.fired_siteU (fun _ hg => thread_sound hp hg) hX he hs hu

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.Where -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof

variable {Q : Params} {L : Launch} {g : Nat}

abbrev workerState {Q L g} (w : Value) (x : BitVec 64) (r : Worker)
    (d : (workerFrag5 Q L g w x r).D) (n : Cls → Nat) : (thread Q L g).D :=
  (.inr ⟨.inl (.dispatch w x), .inr ⟨r, d⟩⟩, n)

abbrev softState {Q L g} (w : Value) (e : Softmax.Control.Entry) (s : Softmax.Control.D)
    (n : Cls → Nat) : (thread Q L g).D := (.inr ⟨.inl (.prologue w),.inr ⟨e,.inl s⟩⟩,n)

abbrev epiState {Q L g} (w : Value) (e : Softmax.Control.Entry) (s : Epilogue.Control.D)
    (n : Cls → Nat) : (thread Q L g).D := (.inr ⟨.inl (.prologue w),.inr ⟨e,.inr ⟨(),s⟩⟩⟩,n)

abbrev proState {Q L g} (w : Value) (s : Prologue.Control.D) (n : Cls → Nat) :
    (thread Q L g).D := (.inr ⟨.inl (.prologue w),.inl s⟩,n)

/-- Interior PC intervals exclude shared handoff PCs. -/
structure Placement (d : (thread Q L g).D) (p : Nat) : Prop where
  worker : 2344 < p → p < 2557 → p ≠ 2422 →
    ∃ w x r s n, d = workerState w x r s n
  softmax : 574 < p → p < 2331 → ∃ w e s n, d = softState w e s n
  prologue : 27 < p → p < 574 → ∃ w s n, d = proState w s n

  epilogue : 2565 ≤ p → p < 2853 → (thread Q L g).inv d → ∃ w e s n, d = epiState w e s n

  startup : p < 27 → ∃ s n, d = (.inl s,n)

  dispatchRead : p=2340 → ∃ w x r n, d=(.inr ⟨.inl (.dispatch w x),.inl ⟨.read,r⟩⟩,n)

private theorem apart (p : Nat) (worker : ¬ (2344 < p ∧ p < 2557 ∧ p ≠ 2422))
    (soft : ¬ (574 < p ∧ p < 2331)) (pro : ¬ (27 < p ∧ p < 574))
    (epi : ¬ (2565 ≤ p ∧ p < 2853)) (d : (thread Q L g).D)
    (hs : p < 27 → ∃ s n, d = (.inl s,n))
    (hd : p=2340 → ∃ w x r n, d=(.inr ⟨.inl (.dispatch w x),.inl ⟨.read,r⟩⟩,n)) :
    Placement d p :=
  ⟨fun a b c => (worker ⟨a,b,c⟩).elim,fun a b => (soft ⟨a,b⟩).elim,
    fun a b => (pro ⟨a,b⟩).elim,fun a b _ => (epi ⟨a,b⟩).elim,hs,hd⟩

theorem state_role (d : (thread Q L g).D) : Placement d ((thread Q L g).pc d) := by
  obtain ⟨s,n⟩ := d
  rcases s with ⟨s,tm,x,w⟩ | ⟨r,s⟩
  · apply apart s.pc
    case hs => exact fun _ => ⟨_,_,rfl⟩
    case hd =>
      intro eq; exfalso; revert eq
      cases s <;> first | decide | (rename_i r; cases r <;> decide)
    all_goals cases s <;> first | decide | (rename_i r; cases r <;> decide)
  · rcases r with r | r
    · cases r with
      | prologue w =>
        rcases s with s|⟨e,s|⟨⟨⟩,s⟩⟩
        · have range := s.site.pc_range
          apply Placement.mk (p := s.site.pc)
          · omega
          · omega
          · exact fun _ _ => ⟨w,s,n,rfl⟩
          · omega
          · omega
          · omega
        · have range := s.site.pc_range
          have lower : 574 ≤ s.site.pc := by
            rcases range with h|h
            · exact h.1
            · rw [h]; decide
          apply Placement.mk (p := s.site.pc)
          · rcases range with h|h
            · omega
            · rw [h]; change 2344 < 2565 → 2565 < 2557 → _; omega
          · exact fun _ _ => ⟨w,e,s,n,rfl⟩
          · omega
          · intro lo _ inv
            rcases range with h|h
            · omega
            · have no : epiExit s = none := inv.2
              simp [epiExit,h] at no
          · omega
          · rcases range with h|h
            · omega
            · rw [h]; intro eq; cases eq
        · have range := s.site.pc_range
          apply Placement.mk (p := s.site.pc)
          · omega
          · omega
          · omega
          · exact fun _ _ _ => ⟨w,e,s,n,rfl⟩
          · omega
          · omega
      | dispatch w x =>
        rcases s with ⟨s,i⟩ | ⟨r,s⟩
        · apply apart s.pc
          case hs => intro h; exact False.elim ((by cases s <;> decide : ¬ s.pc < 27) h)
          case hd => cases s <;> intro eq <;> first | exact ⟨w,x,i,n,rfl⟩ | cases eq
          all_goals cases s <;> decide
        · have bounds : 2337 ≤ (workerFrag5 Q L g w x r).pc s ∧
              (workerFrag5 Q L g w x r).pc s < 2565 := by
            cases r with
            | mma =>
              change 2337 ≤ Ref.Mma.Site.pc s.site ∧ Ref.Mma.Site.pc s.site < 2565
              generalize s.site = site
              cases site <;> first | decide | (rename_i j; fin_cases j <;> decide)
            | loader =>
              change 2337 ≤ Ref.Loader.Site.pc s.site ∧ Ref.Loader.Site.pc s.site < 2565
              generalize s.site = site
              cases site <;> first | decide | (rename_i j; fin_cases j <;> decide) |
                (rename_i j b; fin_cases j <;> cases b <;> decide)
          apply Placement.mk (p := (workerFrag5 Q L g w x r).pc s)
          · exact fun _ _ _ => ⟨w,x,r,s,n,rfl⟩
          · omega
          · omega
          · omega
          · omega
          · intro eq
            exfalso
            cases r <;> first | change Ref.Mma.Site.pc s.site = 2340 at eq |
              change Ref.Loader.Site.pc s.site = 2340 at eq
            all_goals generalize s.site=z at eq; revert eq
            all_goals cases z <;> repeat' first | decide +kernel | (rename_i j; revert j)
    · cases r with
      | dp => exact apart 27 (by decide) (by decide) (by decide) (by decide) _ (by omega) (by omega)
      | worker =>
        exact apart 2337 (by decide) (by decide) (by decide) (by decide) _ (by omega) (by omega)

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.WorkerInvNext -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

private theorem enter_worker_inv {Q L g w x} (d : Dispatch.D)
    (ok : d.site=.exitDealloc → g%L.block<32) :
    (workerCode5 Q L g w x).inv (V5.SiteMachine.enter (dispatchHead5 Q L g w x)
      (workerFrag5 Q L g w x) workerEntry d) := by
  obtain ⟨s,r⟩ := d
  cases s <;> first | exact ⟨ok,rfl⟩ | exact ⟨rfl,rfl⟩ | exact ⟨nofun,rfl⟩

private theorem return_worker_inv {Q L g w x i} (d : (workerFrag5 Q L g w x i).D)
    (ok : (workerFrag5 Q L g w x i).inv d) :
    (workerCode5 Q L g w x).inv (V5.SiteMachine.backEnter (dispatchHead5 Q L g w x)
      (workerFrag5 Q L g w x) workerEntry (workerBack5 Q L g w x) i d) := by
  cases i <;> obtain ⟨s,rest⟩ := d <;> cases s <;> first | exact ⟨ok,rfl⟩ | exact ⟨nofun,rfl⟩

theorem worker_inv_next {Q L g w x d dn ev} (hi : (workerCode5 Q L g w x).inv d)
    (move : (workerCode5 Q L g w x).next d ev=some (some dn)) : (workerCode5 Q L g w x).inv dn := by
  rcases d with d|⟨i,d⟩
  · change (Dispatch.next L g d ev).map _ = _ at move
    obtain ⟨_,step,h⟩ := Option.map_eq_some_iff.mp move
    obtain ⟨sn,rfl,rfl⟩ := Option.map_eq_some_iff.mp h
    exact enter_worker_inv _ (Dispatch.inv_next step)
  · change ((workerFrag5 Q L g w x i).next d ev).map _ = _ at move
    obtain ⟨_,step,h⟩ := Option.map_eq_some_iff.mp move
    obtain ⟨sn,rfl,rfl⟩ := Option.map_eq_some_iff.mp h
    apply return_worker_inv
    cases i with
    | loader => exact Loader.inv_next step
    | mma => exact Mma.inv_next hi.1 step

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.StartupEvents -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

theorem fcount {k : Nat} {σ : (thread Q L g).D}
    (h : V5.Frame.stateAt (thread Q L) X g k = some (some σ)) (c : Cls) :
    σ.2 c = ((X.tr g).take k).countP (cls c) :=
  (Frame5.count_closed (C := thread Q L) (cls c) (fun d => d.2 c) rfl
    (fun _ _ _ _ _ _ _ hn => congrFun (thread_counted_next hn).2 c) k σ h).symm

/-- A fault-free trace prefix has zero faults in the glued machine's ledger. -/
theorem prefix_ub_zero {k : Nat} {s : (thread Q L g).D}
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some s)) (hu : Frame5.NoUbBefore X g k) :
    s.2 .ub = 0 := by
  rw [fcount hs]
  apply List.countP_eq_zero.mpr
  intro e hm
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hm
  rw [List.length_take] at hj
  have hjk : j<k := by omega
  have get : X.get (g,j)=some (((X.tr g).take k)[j]) := by
    change (X.tr g)[j]?=_
    rw [← List.getElem?_take_of_lt hjk]
    exact List.getElem?_eq_getElem _
  have clear := hu j hjk _ get
  generalize ((X.tr g).take k)[j] = ev at *
  cases h : ev.kind <;> first | exact (clear _ h).elim | simp [cls,h]

theorem zero_before_bump {n : Cls → Nat} {ev : Event}
    (h : V5.SiteMachine.bump cls n ev .ub=0) : n .ub=0 := Nat.eq_zero_of_add_eq_zero_right h

theorem enterOf_init : Startup.enterOf (Startup.init L g) = none := by
  unfold Startup.init; split <;> rfl

theorem start_ev (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) {k : Nat}
    {e : Event} {s : Startup.D} {n : Cls → Nat} (he : X.get (g, k) = some e)
    (hσ : V5.Frame.stateAt (thread Q L) X g k = some (some (.inl s, n)))
    (hu : ∀ f, e.kind ≠ .ub f) : Startup.Ev L g s e := by
  obtain ⟨_, _, _, hat, _, hc, hf⟩ := Frame5.fired_siteU
    (fun g hg => thread_sound hp hg) hX he hσ hu
  exact Ref.Startup.shape hp hat hc hf

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.ShuffleShape -/

section

public section

/-! # The warp-index broadcasts are index shuffles of lane zero

A data thread broadcasts its warp index twice: in each Softmax round before the S load (pc 1261)
and once in the epilogue before the O load (pc 2603). Both are `shfl.sync.idx` with source lane 0
and clamp 31. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

/-- A shuffle event at a state whose site is one of the two broadcasts has mode `idx`, lane
operand 0 and clamp 31. -/
theorem bcast_shape {Q L m X g k s ev mode a b c recv ok} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (get : X.get (g,k) = some ev)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some s))
    (pc : (thread Q L g).pc s = 1261 ∨ (thread Q L g).pc s = 2603)
    (kind : ev.kind = .shfl mode a b c recv ok) : mode = .idx ∧ b = 0 ∧ c = 31 := by
  obtain ⟨t,ins,o,ht,_,hc,fire⟩ := Frame5.fired_siteU (fun g hg => thread_sound hp hg) hX get hs
    (fun _ h => by rw [kind] at h; cases h)
  rcases pc with pc | pc
  · rw [pc] at hc fire
    obtain rfl := Option.some.inj (hc.symm.trans (code_at% 1261))
    obtain ⟨-, mode', bval, cval⟩ := Lib.shfl_operand (n := 0) rfl rfl fire kind
    exact ⟨mode', bval, cval⟩
  · rw [pc] at hc fire
    obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2603))
    obtain ⟨-, mode', bval, cval⟩ := Lib.shfl_operand (n := 0) rfl rfl fire kind
    exact ⟨mode', bval, cval⟩

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.BaseWord -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX.V5.Core (b32)
open PTX PTX.Proof PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem startup_word {L X g k d dn ev} (base : Iface.BaseRead L X)
    (he : X.get (g,k)=some ev) (shape : Startup.Ev L g d ev)
    (move : Startup.succ L g d ev=some (some dn)) (old : d.w=b32 0) : dn.w=b32 0 := by
  obtain ⟨s,t,x,w⟩ := d
  cases s
  case ld0 =>
    obtain ⟨a,bs,rfl,loc,size,_⟩ := shape
    have bytes := base he loc size
    simp only [Startup.succ, bytes, V5.Core.rebuild_b32] at move
    cases move
    rfl
  all_goals simp only [Startup.succ] at move
  all_goals repeat' split at move
  all_goals cases move
  all_goals exact old

@[expose] def recordedZero {Q L g} : (thread Q L g).D → Prop
  | (.inl d,_) => d.w=b32 0
  | (.inr ⟨.inl (.dispatch w _),_⟩,_) => w=b32 0
  | (.inr ⟨.inl (.prologue w),.inl _⟩,_) => w=b32 0
  | (.inr ⟨.inl (.prologue _),.inr ⟨ent,_⟩⟩,_) => ent.base=b32 0
  | _ => True

private theorem word_enter {Q L g} (n : Cls → Nat) (s : Startup.D) (h : s.w=b32 0) :
    recordedZero (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s,n) := by
  obtain ⟨s,t,x,w⟩ := s
  cases s <;> try exact h
  rename_i r
  cases r <;> exact h

theorem recorded_zero {Q L m X g k s}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (base : Iface.BaseRead L X) (hk : k≤(X.tr g).length) (clean : NoUbBefore X g k)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some s)) : recordedZero s := by
  induction k generalizing s with
  | zero =>
    rw [stateAt_zero] at hs
    cases hs
    apply word_enter
    change (Startup.init L g).w=b32 0
    unfold Startup.init
    split <;> rfl
  | succ j ih =>
    have he := List.getElem?_eq_getElem (l := X.tr g) (i := j) (by omega)
    rw [stateAt_succ he] at hs
    rcases prev : V5.Frame.stateAt (thread Q L) X g j with _|_|old <;> rw [prev] at hs <;>
      try solve | cases hs
    have prior := ih (by omega) (noUbBefore_of_get hX he) prev
    obtain ⟨old,n⟩ := old
    obtain ⟨sn,nn⟩ := s
    obtain ⟨move,_⟩ := thread_counted_next hs
    rcases old with d|⟨r,d⟩
    · obtain ⟨dn,go,rfl⟩ := thread_start_next move
      exact word_enter _ _ (startup_word base he (start_ev hp hX he prev (clean j (by omega) _ he))
        go prior)
    · obtain ⟨dn,go,rfl⟩ := thread_role_next move
      rcases r with (r|r)
      · cases r with
        | dispatch => exact prior
        | prologue w =>
          change (dataCode5 Q L g w).next d (X.tr g)[j] = some (some dn) at go
          rcases d with d|⟨e,d⟩
          · obtain ⟨s,_,rfl⟩ := T5.branch_inl_some go
            obtain ⟨site,a,b,c,v⟩ := s
            cases site <;> exact prior
          · obtain ⟨_,_,rfl⟩ := T5.branch_inr_some go
            exact prior
      · trivial

end PTX.Kernels.InklingRelDecode.Proof

end
end

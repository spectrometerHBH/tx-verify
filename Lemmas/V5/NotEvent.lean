-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Core.Exec
public import Lemmas.V5.Cert.CodeCert

@[expose] public section

/-! # Exhaustive Parametric Non-Event Engine (`NotEvent`)

Replaces all 30 per-event-class `Lemmas/Flow/Not*` files with one parametric classification:
1. `EventClass`: finite taxonomy covering every `Core.Kind` constructor;
2. `opEventClass : Op → EventClass`: total static classifier over all 54 `Core.Op` constructors;
3. `EventInClass : EventClass → Kind → Prop`: semantic soundness relation (with `.ub _` in every
   class);
4. `fires_eventClass`: single exhaustive soundness theorem over `eventTmpl` (including
   `widenMbarScope`, `ofExec`, `tcLdTmpl`, `tcStTmpl`, `memTmpl`, `warpTmpl`);
5. `checkSliceExcludes` + soundness over both full `K.code` and `Cert.checkCodeSlice`, so any
   kernel discharges `NotBulk`, `NotClc`, `NotCommit`, `NotTensor`, `NotRmw`, `NotTcData`,
   `NotTcMma`, `NotTcSt`, `NotObject`, `NotVote`, `NotWarpColl`, `NotMatrix`, etc. in one line
   via `decide +kernel`. -/

namespace PTX.V5
open PTX PTX.V5.Core

/-- Finite taxonomy of thread event kinds produced by `Core.Op`. -/
inductive EventClass where
  | none
  | load
  | store
  | rmw
  | barSync
  | barArrive
  | cluster
  | setMaxReg
  | warpBar
  | elect
  | shfl
  | vote
  | voteMode
  | redux
  | match_
  | activemask
  | matrix
  | exit
  | sreg
  | fence
  | fenceProxy
  | fenceMbarInit
  | mbInit
  | mbInval
  | arrive
  | wait
  | copy
  | bulkPrefetch
  | asyncCommit
  | asyncWait
  | asyncArrive
  | tensorIssue
  | tensorStore
  | tensorPrefetch
  | bulkCommit
  | bulkWait
  | clcIssue
  | clcQuery
  | tcAlloc
  | tcResource
  | tcMma
  | tcCommit
  | tcFence
  | tcLd
  | tcWaitLd
  | tcSt
  | tcWaitSt
  | tcCp
  | tcShift
  deriving DecidableEq, Repr

/-- Total static classifier mapping every `Core.Op` constructor to its `EventClass`. -/
def opEventClass : Op → EventClass
  | .mem a =>
    match a.kind with
    | .load => .load
    | .store | .bulkInit => .store
    | _ => .rmw
  | .warp w =>
    match w.kind with
    | .shfl _ => .shfl
    | .vote .ballot _ => .vote
    | .vote _ _ => .voteMode
    | .redux _ _ _ => .redux
    | .match_ _ => .match_
    | .activemask => .activemask
    | .elect => .elect
    | .barWarp => .warpBar
  | .matrix _ => .matrix
  | .barSync .. | .barSyncN .. => .barSync
  | .barArrive .. => .barArrive
  | .cluster _ => .cluster
  | .setMaxReg .. => .setMaxReg
  | .cpTensor .. => .tensorIssue
  | .prefetchTensor .. => .tensorPrefetch
  | .prefetchBulk .. => .bulkPrefetch
  | .cpAsync .. | .cpBulk .. | .asyncStore _ => .copy
  | .cpAsyncCommit => .asyncCommit
  | .cpAsyncWait .. => .asyncWait
  | .cpAsyncArrive .. => .asyncArrive
  | .cpTensorStore .. => .tensorStore
  | .bulkCommit => .bulkCommit
  | .bulkWait .. => .bulkWait
  | .clcTryCancel .. => .clcIssue
  | .clcQuery .. => .clcQuery
  | .ret | .exit => .exit
  | .int _ | .move _ | .cvt _ => .sreg
  | .fence (.thread ..) => .fence
  | .fence (.proxy ..) => .fenceProxy
  | .fenceMbarInit => .fenceMbarInit
  | .mbarInit .. => .mbInit
  | .mbarInval .. => .mbInval
  | .mbarArrive .. => .arrive
  | .mbarWait .. => .wait
  | .tcAlloc .. => .tcAlloc
  | .tcDealloc .. | .tcRelinquish .. => .tcResource
  | .tcMma _ => .tcMma
  | .tcCommit .. => .tcCommit
  | .tcFenceBefore | .tcFenceAfter => .tcFence
  | .tcLd .. => .tcLd
  | .tcWaitLd => .tcWaitLd
  | .tcSt .. => .tcSt
  | .tcWaitSt => .tcWaitSt
  | .tcCp .. => .tcCp
  | .tcShift .. => .tcShift
  | .prefetchTensorMap .. | .addr _ | .misc _ | .float _ | .bra .. | .brx ..
  | .trap | .unmodeled _ => .none

/-- Semantic membership of a `Core.Kind` in an `EventClass`. Undefined behaviour (`.ub`) belongs
to every class since any failing instruction may fault. -/
def EventInClass : EventClass → Kind → Prop
  | _, .ub _ => True
  | .none, _ => False
  | .load, .rd .. | .load, .nc .. => True
  | .store, .wr .. => True
  | .rmw, .rmw .. => True
  | .barSync, .bar _ _ .sync => True
  | .barArrive, .bar _ _ .arrive => True
  | .cluster, .cluster _ => True
  | .setMaxReg, .setMaxReg .. => True
  | .warpBar, .warpBar .. => True
  | .elect, .elect .. => True
  | .shfl, .shfl .. => True
  | .vote, .vote .. => True
  | .voteMode, .voteMode .. => True
  | .redux, .redux .. => True
  | .match_, .match_ .. => True
  | .activemask, .activemask _ => True
  | .matrix, .matrix .. | .matrix, .rd .. | .matrix, .wr .. => True
  | .exit, .exit => True
  | .sreg, .sreg .. => True
  | .fence, .fence .. => True
  | .fenceProxy, .fenceProxy .. => True
  | .fenceMbarInit, .fenceMbarInit => True
  | .mbInit, .mbInit .. => True
  | .mbInval, .mbInval .. => True
  | .arrive, .arrive .. => True
  | .wait, .wait .. => True
  | .copy, .copy _ => True
  | .bulkPrefetch, .bulkPrefetch _ => True
  | .asyncCommit, .asyncCommit => True
  | .asyncWait, .asyncWait _ | .asyncWait, .asyncCommit => True
  | .asyncArrive, .asyncArrive .. => True
  | .tensorIssue, .tensorIssue .. => True
  | .tensorStore, .tensorStore .. => True
  | .tensorPrefetch, .tensorPrefetch .. => True
  | .bulkCommit, .bulkCommit => True
  | .bulkWait, .bulkWait .. => True
  | .clcIssue, .clcIssue .. => True
  | .clcQuery, .clcQuery .. => True
  | .tcAlloc, .tc (.resource ..) | .tcAlloc, .wr .. => True
  | .tcResource, .tc (.resource ..) => True
  | .tcMma, .tc (.mma ..) => True
  | .tcCommit, .tc (.commit ..) => True
  | .tcFence, .tc .fenceBefore | .tcFence, .tc .fenceAfter => True
  | .tcLd, .tc (.ld ..) | .tcLd, .tc .waitLd => True
  | .tcWaitLd, .tc .waitLd => True
  | .tcSt, .tc (.st ..) | .tcSt, .tc .waitLd => True
  | .tcWaitSt, .tc .waitSt => True
  | .tcCp, .tc (.cp ..) => True
  | .tcShift, .tc (.shift ..) => True
  | _, _ => False

noncomputable section

/-- Template-level lift of `EventInClass`: every event fired by `m` belongs to class `c`. -/
def TmplInClass (c : EventClass) (m : Tmpl) : Prop :=
  ∀ pc e o, Fires pc m e o → EventInClass c e.kind

private theorem tmplInClass_ub (c : EventClass) (f : Fault) : TmplInClass c (.ub f) := by
  intro pc e o hf
  obtain ⟨rfl, -⟩ := hf
  trivial

private theorem tmplInClass_ofExec {c : EventClass} {x : Exec Tmpl}
    (h : EventFrame.AllOk (TmplInClass c) x) : TmplInClass c (ofExec x) := by
  cases x with
  | error f => exact tmplInClass_ub c f
  | ok m => exact h

private theorem allOk_throw {α : Type} {P : α → Prop} {f : Fault} :
    EventFrame.AllOk P (throw f : Exec α) := trivial

private theorem allOk_throw_bind {α β : Type} {P : β → Prop} {f : Fault} {k : α → Exec β} :
    EventFrame.AllOk P ((throw f : Exec α) >>= k) := trivial

private theorem allOk_ite {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {a b : Exec α}
    (ha : EventFrame.AllOk P a) (hb : EventFrame.AllOk P b) :
    EventFrame.AllOk P (if c then a else b) := by
  split_ifs <;> assumption

private theorem tmplInClass_widenMbarScope {A : List Assumption} {pc : Nat} {c : EventClass}
    {m : Tmpl} (h : TmplInClass c m) : TmplInClass c (widenMbarScope A pc m) := by
  unfold widenMbarScope
  split
  · cases m with
    | arrive l tx t count rel sc =>
      cases rel <;> cases sc
      · exact h
      · exact h
      · exact h
      · exact h
      · intro pc' e o hf
        obtain ⟨rfl, -⟩ := hf
        have h0 := h pc' ⟨pc', .arrive l tx count true .cta⟩ (some t) ⟨rfl, rfl⟩
        cases c <;> exact h0
      · exact h
      · exact h
      · exact h
    | wait l par k acq sc =>
      cases acq <;> cases sc
      · exact h
      · exact h
      · exact h
      · exact h
      · intro pc' e o hf
        obtain ⟨ok, rfl, -⟩ := hf
        have h0 := h pc' ⟨pc', .wait l par ok true .cta⟩ (some (k ok)) ⟨ok, rfl, rfl⟩
        cases c <;> exact h0
      · exact h
      · exact h
      · exact h
    | _ => exact h
  · exact h

private theorem tmplInClass_thenWaitLd {pc : Nat} {c : EventClass} {m : Tmpl}
    (h : TmplInClass c m) : TmplInClass c (m.thenWaitLd pc) := by
  cases m with
  | tcLd a n shape k =>
    intro pc' e o hf
    obtain ⟨vals, hl, rfl, -⟩ := hf
    exact h pc' ⟨pc', .tc (.ld a vals shape)⟩ (some (k vals)) ⟨vals, hl, rfl, rfl⟩
  | _ => exact h

/-- Helper tactic closing a leaf `TmplInClass c m` where `m` is a concrete `Tmpl` constructor. -/
local macro "close_leaf_tmpl" : tactic =>
  `(tactic| (
    try simp only [pure, Except.pure]
    intro pc e o hf
    simp only [Fires] at hf
    first
      | (obtain ⟨he, -⟩ := hf; rw [he]; trivial)
      | (obtain ⟨_, he, -⟩ := hf; rw [he]; trivial)
      | (obtain ⟨_, _, he, -⟩ := hf; rw [he]; trivial)
      | (obtain ⟨_, _, _, he, -⟩ := hf; rw [he]; trivial)))

/-- Linear-time `AllOk (TmplInClass c)` solver avoiding join-point duplication. -/
local macro "close_allOk_class" : tactic =>
  `(tactic| (
    repeat' first
      | exact allOk_throw_bind
      | exact allOk_throw
      | exact True.intro
      | (apply EventFrame.allOk_bind; intro _)
      | (apply allOk_ite)
      | close_leaf_tmpl
      | (dsimp only; split)
      | split))

/-- Helper tactic for closing `TmplInClass` goals over `ofExec` and `match`/`if` trees. -/
local macro "close_tmpl_class" : tactic =>
  `(tactic| (
    repeat' first
      | exact tmplInClass_ub _ _
      | (apply tmplInClass_widenMbarScope)
      | (apply tmplInClass_ofExec; close_allOk_class)
      | close_leaf_tmpl
      | split))

private theorem tmplInClass_loadTmpl {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {sp : Space} {nc : Bool} {w : Nat} {ds : List Nat} {base : Nat} {off : Int} :
    TmplInClass .load (loadTmpl A L g t sp nc w ds base off) := by
  unfold loadTmpl; close_tmpl_class

private theorem tmplInClass_acquireLoadTmpl {A : List Assumption} {L : Launch} {g : Nat}
    {t : TState} {sc : MbarScope} {sp : Space} {w d base : Nat} {off : Int} :
    TmplInClass .load (acquireLoadTmpl A L g t sc sp w d base off) := by
  unfold acquireLoadTmpl
  split
  · close_leaf_tmpl
  · exact tmplInClass_loadTmpl

private theorem tmplInClass_storeTmpl {L : Launch} {g : Nat} {t : TState}
    {sp : Space} {w base : Nat} {off : Int} {srcs : List Opnd} :
    TmplInClass .store (storeTmpl L g t sp w base off srcs) := by
  unfold storeTmpl; close_tmpl_class

private theorem tmplInClass_releaseStoreTmpl {L : Launch} {g : Nat} {t : TState}
    {sc : MbarScope} {sp : Space} {w base : Nat} {off : Int} {v : Opnd} :
    TmplInClass .store (releaseStoreTmpl L g t sc sp w base off v) := by
  unfold releaseStoreTmpl
  split
  · close_leaf_tmpl
  · exact tmplInClass_storeTmpl

private theorem tmplInClass_accessTmpl {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {a : MemAccess} :
    TmplInClass (opEventClass (.mem a)) (accessTmpl A L g t a) := by
  unfold accessTmpl
  cases hk : a.kind with
  | load => simp only [opEventClass, hk]; close_tmpl_class
  | store => simp only [opEventClass, hk]; close_tmpl_class
  | bulkInit => simp only [opEventClass, hk]; unfold bulkInitTmpl; dsimp only; close_tmpl_class
  | rmw _ | reduce _ | loadUniform | loadReadonly | discard =>
    simp only [opEventClass, hk]; exact tmplInClass_ub _ _

private theorem tmplInClass_memTmpl {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {a : MemAccess} :
    TmplInClass (opEventClass (.mem a)) (memTmpl A L g t a) := by
  unfold memTmpl
  split
  · split
    · rename_i hload _ _
      simp only [opEventClass, hload]
      exact tmplInClass_acquireLoadTmpl
    · rename_i hload _
      simp only [opEventClass, hload]
      exact tmplInClass_loadTmpl
    · rename_i hstore _ _
      simp only [opEventClass, hstore]
      exact tmplInClass_releaseStoreTmpl
    · rename_i hstore _
      simp only [opEventClass, hstore]
      exact tmplInClass_storeTmpl
    · exact tmplInClass_accessTmpl
  · unfold atomTmpl
    dsimp only
    split
    · exact tmplInClass_ub _ _
    · rename_i op acc vs hres
      cases hk : a.kind with
      | load | store | bulkInit | loadUniform | loadReadonly | discard =>
        simp [hk, MemKind.atomOp?, throw, throwThe, MonadExceptOf.throw] at hres
      | rmw _ | reduce _ =>
        simp only [opEventClass, hk]
        intro pc e o hf
        obtain ⟨_, -, rfl, -⟩ := hf
        trivial
  · split
    · exact tmplInClass_accessTmpl
    · exact tmplInClass_ub _ _

private theorem tmplInClass_warpTmpl {L : Launch} {g : Nat} {t : TState} {w : WarpInstr} :
    TmplInClass (opEventClass (.warp w)) (warpTmpl L g t w) := by
  unfold warpTmpl
  cases hkind : w.kind with
  | shfl _ =>
    simp only [opEventClass, hkind]
    split <;> first | contradiction | (unfold shflTmpl; close_tmpl_class) | exact tmplInClass_ub _ _
  | vote mode _ =>
    cases mode with
    | ballot =>
      simp only [opEventClass, hkind]
      split <;> first
        | (simp_all; done) | (unfold voteTmpl; close_tmpl_class) | exact tmplInClass_ub _ _
    | all | any | uni =>
      simp only [opEventClass, hkind]
      split <;> first
        | (simp_all; done) | (unfold voteModeTmpl; close_tmpl_class) | exact tmplInClass_ub _ _
  | redux _ _ _ =>
    simp only [opEventClass, hkind]
    split <;> first
      | contradiction | (unfold reduxTmpl; close_tmpl_class) | exact tmplInClass_ub _ _
  | match_ _ =>
    simp only [opEventClass, hkind]
    split <;> first
      | contradiction | (unfold matchTmpl; close_tmpl_class) | exact tmplInClass_ub _ _
  | activemask =>
    simp only [opEventClass, hkind]
    split <;> first
      | contradiction | (unfold activemaskTmpl; close_leaf_tmpl) | exact tmplInClass_ub _ _
  | elect =>
    simp only [opEventClass, hkind]
    split <;> first
      | contradiction | (unfold electTmpl; close_tmpl_class) | exact tmplInClass_ub _ _
  | barWarp =>
    simp only [opEventClass, hkind]
    split <;> first
      | contradiction | (unfold warpBarTmpl; close_tmpl_class) | exact tmplInClass_ub _ _

private theorem tmplInClass_localSreg {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {r : RuleId} {op : Op} : TmplInClass .sreg (localSregTmpl A L g t r op) := by
  unfold localSregTmpl
  split <;> first | (unfold sregTmpl; close_leaf_tmpl) | exact tmplInClass_ub _ _

private theorem tmplInClass_cpBulk {L : Launch} {g : Nat} {t : TState} {c : BulkCopy} :
    TmplInClass .copy (tmaTmpl L g t (.cpBulk c)) := by
  simp only [tmaTmpl]
  cases c.dir <;> close_tmpl_class

private theorem tmplInClass_tcMma {L : Launch} {g : Nat} {t : TState} {m : TcMmaInstr} :
    TmplInClass .tcMma (tcTmpl L g t (.tcMma m)) := by
  simp only [tcTmpl, mmaTmpl]
  split
  · unfold mmaSmemTmpl; close_tmpl_class
  · unfold mmaTmemTmpl; close_tmpl_class
  · exact tmplInClass_ub _ _

private theorem tmplInClass_eventTmpl (A : List Assumption) (L : Launch) (g : Nat) (t : TState) :
    ∀ op : Op, TmplInClass (opEventClass op) (eventTmpl A L g t op)
  | .mem _ => tmplInClass_memTmpl
  | .warp _ => tmplInClass_warpTmpl
  | .int _ | .move _ | .cvt _ => by
    simp only [eventTmpl, opEventClass]
    split
    · exact tmplInClass_localSreg
    · exact tmplInClass_ub _ _
  | .matrix _ => by
    simp only [eventTmpl, opEventClass, matrixTmpl, matrixMoveTmpl]
    close_tmpl_class
  | .barSync .. | .barSyncN .. | .barArrive .. => by
    simp only [eventTmpl, opEventClass, barTmpl]
    close_tmpl_class
  | .cluster _ => by
    simp only [eventTmpl, opEventClass]
    close_leaf_tmpl
  | .setMaxReg .. => by
    simp only [eventTmpl, opEventClass, SetMaxNReg.tmpl]
    close_tmpl_class
  | .cpTensor .. => by
    simp only [eventTmpl, opEventClass, tensorTmpl]
    close_tmpl_class
  | .prefetchTensor .. | .prefetchBulk .. => by
    simp only [eventTmpl, opEventClass, tensorPrefetchTmpl]
    close_tmpl_class
  | .cpAsync .. | .cpAsyncCommit | .cpAsyncArrive .. => by
    simp only [eventTmpl, opEventClass, cpAsyncTmpl]
    close_tmpl_class
  | .cpAsyncWait all _ => by
    simp only [eventTmpl, opEventClass, cpAsyncTmpl]
    cases all <;> close_tmpl_class
  | .asyncStore _ => by
    simp only [eventTmpl, opEventClass, asyncStoreTmpl]
    close_tmpl_class
  | .cpTensorStore .. | .bulkCommit | .bulkWait .. => by
    simp only [eventTmpl, opEventClass, tensorStoreTmpl]
    close_tmpl_class
  | .clcTryCancel .. | .clcQuery .. => by
    simp only [eventTmpl, opEventClass, clcTmpl]
    close_tmpl_class
  | .ret | .exit => by
    simp only [eventTmpl, opEventClass]
    close_leaf_tmpl
  | .fence fi => by
    cases fi with
    | thread _ _ => simp only [eventTmpl, opEventClass, fenceTmpl]; close_leaf_tmpl
    | proxy _ _ a =>
      cases a <;> simp only [eventTmpl, opEventClass, fenceTmpl] <;> close_tmpl_class
  | .fenceMbarInit | .mbarInit .. | .mbarInval .. | .mbarArrive .. | .mbarWait .. => by
    simp only [eventTmpl, opEventClass]
    apply tmplInClass_widenMbarScope
    simp only [tmaTmpl]
    close_tmpl_class
  | .cpBulk _ => by
    simp only [eventTmpl, opEventClass]
    exact tmplInClass_widenMbarScope tmplInClass_cpBulk
  | .tcCommit .. => by
    simp only [eventTmpl, opEventClass, tcCommitTmpl]
    close_tmpl_class
  | .tcLd _ _ sh red => by
    simp only [eventTmpl, opEventClass, tcLdTmpl]
    split
    · split
      · apply tmplInClass_thenWaitLd
        cases red <;> cases sh <;> simp only [tcTmpl] <;> close_tmpl_class
      · close_leaf_tmpl
    · cases red <;> cases sh <;> simp only [tcTmpl] <;> close_tmpl_class
  | .tcSt _ _ sh => by
    simp only [eventTmpl, opEventClass, tcStTmpl]
    split
    · split
      · close_tmpl_class
      · cases sh <;> simp only [tcTmpl] <;> close_tmpl_class
    · cases sh <;> simp only [tcTmpl] <;> close_tmpl_class
  | .tcAlloc .. | .tcDealloc .. | .tcRelinquish .. | .tcFenceBefore | .tcFenceAfter
  | .tcWaitLd | .tcWaitSt | .tcCp .. | .tcShift .. => by
    simp only [eventTmpl, opEventClass, tcTmpl]
    close_tmpl_class
  | .tcMma _ => tmplInClass_tcMma
  | .prefetchTensorMap .. | .addr _ | .misc _ | .float _ | .bra .. | .brx ..
  | .trap | .unmodeled _ => by
    simp only [eventTmpl, opEventClass]
    exact tmplInClass_ub _ _

/-- **Master Exhaustive Classification Theorem**: every event fired by `eventTmpl A L g t op`
belongs to `EventInClass (opEventClass op)`. -/
theorem fires_eventClass {A : List Assumption} {L : Launch} {g pc : Nat}
    {t : TState} {op : Op} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t op) e o) :
    EventInClass (opEventClass op) e.kind :=
  tmplInClass_eventTmpl A L g t op pc e o hf

end

/-! ## Slice and Whole-Code Exclusion Certificates -/

/-- Decidable check that no instruction in `code` belongs to any `EventClass` flagged by `bad`. -/
def checkSliceExcludes (code : List Instr) (bad : EventClass → Bool) : Bool :=
  code.all (fun ins => !bad (opEventClass ins.op))

/-- Soundness of `checkSliceExcludes` for any single instruction in a verified `checkCodeSlice`. -/
theorem not_event_of_slice {K : Kernel} {A : List Assumption} {L : Launch} {g lo pc : Nat}
    {shardCode : List Instr} {bad : EventClass → Bool} {pred : Kind → Prop}
    (hslice : Cert.checkCodeSlice K lo shardCode)
    (hscan : checkSliceExcludes shardCode bad = true)
    (hbad : ∀ c k, EventInClass c k → pred k → bad c = true)
    (hlo : lo ≤ pc) (hhi : pc < lo + shardCode.length)
    {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hc : K.code[pc]? = some ins)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    ¬ pred e.kind := by
  intro hp
  have hi : pc - lo < shardCode.length := by omega
  have hcode : K.code[lo + (pc - lo)]? = some shardCode[pc - lo] :=
    Cert.codeSlice_getElem? hslice hi
  rw [show lo + (pc - lo) = pc by omega, hc] at hcode
  cases hcode
  have hall := List.all_eq_true.mp hscan shardCode[pc - lo] (List.getElem_mem hi)
  have hb := hbad (opEventClass shardCode[pc - lo].op) e.kind (fires_eventClass hf) hp
  simp [hb] at hall

/-- Soundness of `checkSliceExcludes` over the whole kernel `K.code`: no event of a consistent
execution satisfies `pred` (when `pred` excludes `.ub`). -/
theorem not_event_of_code {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0}
    {X : Execution} (hX : Consistent L K A mem0 X)
    {bad : EventClass → Bool} {pred : Kind → Prop}
    (hscan : checkSliceExcludes K.code bad = true)
    (hub : ∀ f, ¬ pred (.ub f))
    (hbad : ∀ c k, EventInClass c k → pred k → bad c = true)
    {i : EvId} {e : Event} (he : X.get i = some e) :
    ¬ pred e.kind := by
  intro hp
  rcases get_source hX he with ⟨f, hf⟩ | ⟨t, ins, o, -, hc, hf⟩
  · exact hub f (hf ▸ hp)
  · have hall := List.all_eq_true.mp hscan ins (List.mem_of_getElem? hc)
    have hb := hbad (opEventClass ins.op) e.kind (fires_eventClass hf) hp
    simp [hb] at hall

/-- Soundness of `checkSliceExcludes` over a verified `checkCodeSlice` for events of a consistent
execution whose PC falls in `[lo, lo + shardCode.length)`. -/
theorem not_event_of_exec_slice {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0}
    {X : Execution} (hX : Consistent L K A mem0 X)
    {lo : Nat} {shardCode : List Instr} {bad : EventClass → Bool} {pred : Kind → Prop}
    (hslice : Cert.checkCodeSlice K lo shardCode)
    (hscan : checkSliceExcludes shardCode bad = true)
    (hub : ∀ f, ¬ pred (.ub f))
    (hbad : ∀ c k, EventInClass c k → pred k → bad c = true)
    {i : EvId} {e : Event} (he : X.get i = some e)
    (hlo : lo ≤ e.pc) (hhi : e.pc < lo + shardCode.length) :
    ¬ pred e.kind := by
  intro hp
  rcases get_source hX he with ⟨f, hf⟩ | ⟨t, ins, o, -, hc, hf⟩
  · exact hub f (hf ▸ hp)
  · exact not_event_of_slice hslice hscan hbad hlo hhi hc hf hp

/-! ## Standard Reusable EventClass Predicates -/

def isBulkClass : EventClass → Bool
  | .copy | .bulkPrefetch | .bulkCommit | .bulkWait | .tensorStore => true
  | _ => false

def isClcClass : EventClass → Bool
  | .clcIssue | .clcQuery => true
  | _ => false

def isCommitClass : EventClass → Bool
  | .bulkCommit | .asyncCommit | .tcCommit => true
  | _ => false

def isTensorClass : EventClass → Bool
  | .tensorIssue | .tensorStore | .tensorPrefetch => true
  | _ => false

def isTensorPrefetchClass : EventClass → Bool
  | .tensorPrefetch => true
  | _ => false

def isRmwClass : EventClass → Bool
  | .rmw => true
  | _ => false

def isTcAnyClass : EventClass → Bool
  | .tcAlloc | .tcResource | .tcMma | .tcCommit | .tcFence
  | .tcLd | .tcWaitLd | .tcSt | .tcWaitSt | .tcCp | .tcShift => true
  | _ => false

def isTcDataClass : EventClass → Bool
  | .tcLd | .tcSt => true
  | _ => false

def isTcMmaClass : EventClass → Bool
  | .tcMma => true
  | _ => false

def isTcStClass : EventClass → Bool
  | .tcSt => true
  | _ => false

def isTcCpClass : EventClass → Bool
  | .tcCp => true
  | _ => false

def isMbarObjectClass : EventClass → Bool
  | .mbInit | .mbInval | .arrive | .wait | .fenceMbarInit
  | .asyncArrive | .tensorIssue | .clcIssue | .tcCommit | .copy => true
  | _ => false

def isVoteClass : EventClass → Bool
  | .vote | .voteMode => true
  | _ => false

def isWarpCollClass : EventClass → Bool
  | .warpBar | .elect | .shfl | .vote | .voteMode | .redux | .match_ | .activemask => true
  | _ => false

def isMatrixClass : EventClass → Bool
  | .matrix => true
  | _ => false

def isSetMaxRegClass : EventClass → Bool
  | .setMaxReg => true
  | _ => false

def isWaitClass : EventClass → Bool
  | .wait => true
  | _ => false

def isThreadFenceClass : EventClass → Bool
  | .fence => true
  | _ => false

def isBarArriveClass : EventClass → Bool
  | .barArrive => true
  | _ => false

end PTX.V5

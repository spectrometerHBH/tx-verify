-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Lemmas.Hw.Step.RegIssueAny
import Lemmas.Hw.Step.BarArrival
public import Kernels.InklingRelDecode.Proof.Common.Export.WorkerPoll
public import Kernels.InklingRelDecode.Proof.Common.Export.WorkerPublication
public import Kernels.InklingRelDecode.Proof.Common.ReleasedEvents
public import Kernels.InklingRelDecode.Proof.Common.Staged.DataNext
public import Kernels.InklingRelDecode.Proof.Common.WorkerRef
import Kernels.InklingRelDecode.Proof.Epilogue.Export.BarCap
import Kernels.InklingRelDecode.Proof.Loader.Export.BarCap
import Kernels.InklingRelDecode.Proof.Mma.CommitHistory
public import Kernels.InklingRelDecode.Proof.Softmax.MbarFrames
import Kernels.InklingRelDecode.Proof.Startup.Export.AllocSteps

/-! ## Common.PendStep -/

section

public section

/-! # A pending released lane steps by the class of its next instruction

The lane's state is taken privately from `Follow`. A plain read, a poll and a warp collective
are the caller's (`hread`, `hpoll`, `hwarp`), stated of the lane's run; every other class is the
library's step. A first event of a launched lane is the allocation or the first barrier. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX ReleasedEvents V5.Core

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- The next instruction of a pending lane: its run, the local steps, the instruction there. -/
structure PendAt (L : Launch) (X : Execution) (g : Nat) (t1 : TState) (ins : Instr) : Prop where
  run : ∃ t, Run kernel Assumptions.all L g {} (X.tr g) (some t) ∧ TauTo L g t t1
  code : kernel.code[t1.pc]? = some ins
  out : out kernel Assumptions.all L g t1 = .ev (eventTmpl Assumptions.all L g t1 ins.op)

private def allocOp : Op → Bool
  | .tcAlloc .. => true
  | _ => false

/-- A Tensor Memory store or a store wait. -/
private def tcStoreOp : Op → Bool
  | .tcSt .. | .tcWaitSt => true
  | _ => false

/-- The template of such an operation: undefined behaviour, or a warp-collective event that is
neither a load nor an MMA. -/
private def TcStTmpl (m : Tmpl) : Prop :=
  (∃ f, m = .ub f) ∨
    ∃ k u, m = .tc k u ∧ (k = .waitLd ∨ k = .waitSt ∨ ∃ a v s, k = .st a v s)

private theorem ofExec_tcSt {r : Exec Tmpl} (h : ∀ m, r = .ok m → TcStTmpl m) :
    TcStTmpl (ofExec r) := by
  cases r with
  | error f => exact .inl ⟨f, rfl⟩
  | ok m => exact h m rfl

private theorem tcSt_core {L : Launch} {g : Nat} {t : TState} {ta : Nat}
    {ss : List Opnd} {sh : TcShape} :
    TcStTmpl (tcTmpl L g t (.tcSt ta ss sh)) := by
  cases sh <;> simp only [tcTmpl] <;> refine ofExec_tcSt fun m hm => ?_
  all_goals
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hm
    repeat' split at hm
    all_goals first
      | (cases hm; done)
      | (cases hm; exact .inr ⟨_, _, rfl, .inr (.inr ⟨_, _, _, rfl⟩)⟩)

private theorem tcStore_tmpl {A : List Assumption} {L : Launch} {g : Nat}
    {t : TState} {op : Op} (h : tcStoreOp op = true) :
    TcStTmpl (eventTmpl A L g t op) := by
  cases op <;> simp only [tcStoreOp, Bool.false_eq_true] at h
  case tcSt ta ss sh =>
    simp only [eventTmpl, tcStTmpl]
    split
    · split
      · split
        · exact .inr ⟨_, _, rfl, .inl rfl⟩
        · exact .inl ⟨_, rfl⟩
      · exact tcSt_core
    · exact tcSt_core
  case tcWaitSt =>
    simp only [eventTmpl, tcTmpl]
    refine ofExec_tcSt fun m hm => ?_
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hm
    repeat' split at hm
    all_goals first
      | (cases hm; done)
      | (cases hm; exact .inr ⟨_, _, rfl, .inr (.inl rfl)⟩)

private def restOk (ins : Instr) : Bool :=
  (opKind ins.op != .reg || V5.Cert.Scan.setMaxRegOp ins.op) &&
  (opKind ins.op != .alloc || allocOp ins.op) &&
  (opKind ins.op != .other || ins.op.isLocal || tcStoreOp ins.op)

private theorem restOk_all : kernel.code.all restOk = true := by decide +kernel

private theorem restOk_at {pc : Nat} {ins : Instr} (h : kernel.code[pc]? = some ins) :
    restOk ins = true :=
  List.all_eq_true.mp restOk_all _ (List.mem_of_getElem? h)

private theorem code_11 : ∀ ins, kernel.code[11]? = some ins → allocOp ins.op = true := by
  decide +kernel

private theorem code_11' : ∀ ins, kernel.code[11]? = some ins → opKind ins.op ≠ .store := by
  decide +kernel

private theorem code_12 : ∀ ins, kernel.code[12]? = some ins → opKind ins.op = .bar := by
  decide +kernel

variable (hc : ReleasedEvents.Env L kernel Assumptions.all m X) (hpd : V5.Frame.Pending L X g)
  (hrel : Step.Released L X g)

include hc hpd hrel in
theorem pend_fault_step {t t1 : TState} {f : Fault} (hl : TauTo L g t t1)
    (hrun : Run kernel Assumptions.all L g {} (X.tr g) (some t))
    (hne : X.tr g ≠ [] ∨ Step.Launched L X g)
    (hout : out kernel Assumptions.all L g t1 = .ev (.ub f)) :
    V5.Progress.Steps (scheduleV Q L) m X (.thread g) :=
  .inl (Step.plain_counted_extension hc.max.1 hpd.1 hne hrel hrun hl (o := none)
    ⟨_, hout, rfl, rfl⟩ trivial rfl nofun nofun nofun rfl
    (hc.max.1.tmemPairResult.snoc_not_wr nofun) (hc.snoc_wf rfl))

include hc hpd hrel in
/-- A register request (`setmaxnreg`). -/
private theorem reg_at {t t1 : TState} (hne : X.tr g ≠ [])
    (hrun : Run kernel Assumptions.all L g {} (X.tr g) (some t)) (hl : TauTo L g t t1)
    {ins : Instr} (hop : V5.Cert.Scan.setMaxRegOp ins.op = true)
    (hout : out kernel Assumptions.all L g t1 = .ev (eventTmpl Assumptions.all L g t1 ins.op)) :
    V5.Progress.Steps (scheduleV Q L) m X (.thread g) := by
  rcases V5.Domain.eventTmpl_opTmpl (A := Assumptions.all) (L := L) (g := g) (t := t1) ins.op with
    ⟨f, hf⟩ | hm
  · rw [hf] at hout
    exact pend_fault_step hc hpd hrel hl hrun (.inl hne) hout
  · generalize ins.op = op at hop hm hout
    cases op <;> simp [V5.Cert.Scan.setMaxRegOp] at hop
    obtain ⟨inc, n, u, hm⟩ := hm
    rw [hm] at hout
    exact .inl (Step.reg_issue_extension_any (inst := 0) hc.max.1 hpd.1 hne hrel.ready hrun hl
      (o := some u) ⟨_, hout, 0, rfl, rfl⟩
      (hc.wf.quiet hc.max.1 le_snoc rfl (Execution.quietExt_snoc rfl)))

include hc hpd hrel in
/-- A Tensor Memory allocation: the request, or lane 0's store of the allocation's column, when
every recorded allocation is at column 0. -/
private theorem alloc_pending_step {t t1 : TState} (hne : X.tr g ≠ [] ∨ Step.Launched L X g)
    (hrun : Run kernel Assumptions.all L g {} (X.tr g) (some t)) (hl : TauTo L g t t1)
    {ins : Instr} (hop : allocOp ins.op = true)
    (hout : out kernel Assumptions.all L g t1 = .ev (eventTmpl Assumptions.all L g t1 ins.op))
    (hzero : ∀ {cta : Nat} {r : Tmem.Pair.Requests}, r ∈ X.tmemHistory cta →
      ∀ n col, r.action = .alloc n col → col = 0) :
    V5.Progress.Steps (scheduleV Q L) m X (.thread g) := by
  have hX := hc.max.1
  rcases V5.Domain.eventTmpl_opTmpl (A := Assumptions.all) (L := L) (g := g) (t := t1) ins.op with
    ⟨f, hf⟩ | hm
  · rw [hf] at hout
    exact pend_fault_step hc hpd hrel hl hrun hne hout
  · generalize ins.op = op at hop hm hout
    cases op <;> simp [allocOp] at hop
    rcases hm with ⟨grp, dst, n, u, hm⟩ | ⟨dst, u, hm⟩
    · rw [hm] at hout
      exact .inl (Step.tccoll_counted_extension hX hpd.1 hne hrel hrun hl (o := some u)
        ⟨_, hout, rfl, rfl⟩ rfl (hX.tmemPairResult.snoc_not_wr nofun)
        (hX.tcRead_snoc_tc fun _ _ _ h => by cases h)
        (hc.wf.quiet hX le_snoc rfl (Execution.quietExt_snoc rfl)))
    · rw [hm] at hout
      let e : Event := ⟨t1.pc, .wr { loc := dst, size := 4 }
        (Value.bits 32 (BitVec.ofNat 64 0)).toBytes⟩
      have hres : Tmem.Pair.ResultOk L (X.snoc g e (fun _ => none)) := by
        apply hX.tmemPairResult.snoc
        intro pc a bs he _ pc' grp dst' n hget key x base hx hwi hwa
        simp only [e, Event.mk.injEq, Kind.wr.injEq] at he
        obtain ⟨-, -, rfl⟩ := he
        rw [hzero hx n base hwa]
      exact .inl (Step.plain_counted_extension hX hpd.1 hne hrel hrun hl (o := some u)
        (e := e) ⟨_, hout, 0, by decide, rfl, rfl⟩ rfl (by simp [e, Kind.isTma])
        (fun _ _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
        rfl hres (hc.wf.quiet hX le_snoc rfl (Execution.quietExt_snoc rfl)))

include hc hpd hrel in
/-- A Tensor Memory store or a store wait. -/
private theorem tcStore_at {t t1 : TState} (hne : X.tr g ≠ [])
    (hrun : Run kernel Assumptions.all L g {} (X.tr g) (some t)) (hl : TauTo L g t t1)
    {ins : Instr} (hop : tcStoreOp ins.op = true)
    (hout : out kernel Assumptions.all L g t1 = .ev (eventTmpl Assumptions.all L g t1 ins.op)) :
    V5.Progress.Steps (scheduleV Q L) m X (.thread g) := by
  have hX := hc.max.1
  rcases tcStore_tmpl (A := Assumptions.all) (L := L) (g := g) (t := t1) hop with
    ⟨f, hf⟩ | ⟨k, u, hf, hkk⟩
  · rw [hf] at hout
    exact pend_fault_step hc hpd hrel hl hrun (.inl hne) hout
  · rw [hf] at hout
    have hcoll : isTcColl ⟨t1.pc, .tc k⟩ = true := by
      rcases hkk with rfl | rfl | ⟨_, _, _, rfl⟩ <;> rfl
    refine .inl (Step.tccoll_counted_extension hX hpd.1 (.inl hne) hrel hrun hl (o := some u)
      ⟨_, hout, rfl, rfl⟩ hcoll (hX.tmemPairResult.snoc_not_wr ?_) (hX.tcRead_snoc_tc ?_)
      (hc.wf.quiet hX le_snoc rfl (Execution.quietExt_snoc rfl)))
    · rcases hkk with rfl | rfl | ⟨_, _, _, rfl⟩ <;> nofun
    · rcases hkk with rfl | rfl | ⟨_, _, _, rfl⟩ <;> nofun

include hc hpd hrel in
/-- The lane's first event (empty trace): the allocation (pc 11) or the first barrier (pc 12). -/
private theorem first_step (hlaunch : Step.Launched L X g)
    (hzero : ∀ {cta : Nat} {r : Tmem.Pair.Requests}, r ∈ X.tmemHistory cta →
      ∀ n col, r.action = .alloc n col → col = 0)
    {d : (thread Q L g).D}
    (hσ : V5.Frame.stateAt (thread Q L) X g (X.tr g).length = some (some d))
    (hnil : X.tr g = []) {t t1 : TState} {ins : Instr}
    (hrun : Run kernel Assumptions.all L g {} (X.tr g) (some t)) (hl : TauTo L g t t1)
    (hins : kernel.code[(thread Q L g).pc d]? = some ins)
    (hout : out kernel Assumptions.all L g t1 = .ev (eventTmpl Assumptions.all L g t1 ins.op)) :
    V5.Progress.Steps (scheduleV Q L) m X (.thread g) := by
  have hd : d = (thread Q L g).init := by
    rw [hnil, List.length_nil, V5.Frame.stateAt_zero] at hσ
    exact (Option.some.inj (Option.some.inj hσ)).symm
  have hpc : (thread Q L g).pc d = 11 ∨ (thread Q L g).pc d = 12 := hd ▸ init_pc
  rcases hpc with hpc | hpc
  · rw [hpc] at hins
    exact alloc_pending_step hc hpd hrel (.inr hlaunch) hrun hl (code_11 ins hins) hout hzero
  · rw [hpc] at hins
    rcases tmpl_kind (A := Assumptions.all) (L := L) (g := g) (t := t1) ins.op with ⟨f, hf⟩ | hk
    · rw [hf] at hout
      exact pend_fault_step hc hpd hrel hl hrun (.inr hlaunch) hout
    rw [code_12 ins hins] at hk
    obtain ⟨id, u, c, md, hm⟩ := hk
    rw [hm] at hout
    exact .inl (Step.barArrival_counted_extension hc.max.1 hpd.1 (.inr hlaunch) hrel
      (hc.snoc_wf rfl) hrun hl (o := some u) ⟨_, hout, rfl, rfl⟩)

include hc hpd in
/-- The event a pending store is about to perform, when the lane's last event is the request of
an allocation by lane 0, is the allocation's own (pc 11): no store follows the request. -/
private theorem last_not_store (hp : Pre Q L m) (hf : Follow Q L X) {t t1 : TState}
    (hrun : Run kernel Assumptions.all L g {} (X.tr g) (some t)) (hl : TauTo L g t t1)
    {a : Acc} {bs : List Byte} {u : TState}
    (hout : out kernel Assumptions.all L g t1 = .ev (.write a bs u)) {ins : Instr}
    (hins : kernel.code[t1.pc]? = some ins) (hk : opKind ins.op = .store) {pc n : Nat} {grp dst}
    (hget : X.get (g, (X.tr g).length - 1) = some ⟨pc, .tc (.resource grp dst (.alloc n))⟩) :
    laneOf L g ≠ 0 := by
  intro h0
  have hX := hc.max.1
  have hlen : 0 < (X.tr g).length := (List.getElem?_eq_some_iff.mp hget).1.pos
  have hub := hc.noUb
  have nu : Frame5.NoUbBefore X g (X.tr g).length := fun j _ e he f hf' =>
    hub ⟨(g, j), e.pc, f, by obtain ⟨pc, kd⟩ := e; simp only at hf'; subst hf'; exact he⟩
  have hn : Occurs L X g ((X.tr g).length - 1 + 1) ⟨t1.pc, .wr a bs⟩ :=
    .inr ⟨hpd.1, by omega, by rwa [Nat.sub_add_cancel hlen], t, t1, _, u, hrun, hl, hout,
      rfl, rfl⟩
  have h11 : t1.pc = 11 := Startup.Export.alloc_next_pc hp hX hf hget h0 hn (fun _ => nofun)
  exact code_11' ins (by rwa [h11] at hins) hk

include hc hpd hrel in
private theorem next_at (hp : Pre Q L m) (hf : Follow Q L X)
    (hread : ∀ {t t1 : TState} {a k}, X.tr g ≠ [] →
      Run kernel Assumptions.all L g {} (X.tr g) (some t) → TauTo L g t t1 →
      out kernel Assumptions.all L g t1 = .ev (.read a k) →
      V5.Progress.Steps (scheduleV Q L) m X (.thread g))
    (hpoll : ∀ {t1 ins}, PendAt L X g t1 ins → opKind ins.op = .wait →
      V5.Progress.Steps (scheduleV Q L) m X (.thread g) ∨ ∃ pc, FailsAt L m X g pc)
    (hwarp : ∀ {d : (thread Q L g).D},
      V5.Frame.stateAt (thread Q L) X g (X.tr g).length = some (some d) → CollAt Q L g d →
      V5.Progress.Steps (scheduleV Q L) m X (.thread g))
    {d : (thread Q L g).D}
    (hσ : V5.Frame.stateAt (thread Q L) X g (X.tr g).length = some (some d)) :
    V5.Progress.Steps (scheduleV Q L) m X (.thread g) ∨ ∃ pc, FailsAt L m X g pc := by
  have hX := hc.max.1
  have hlaunch : Step.Launched L X g := fun ⟨_, _, _, ⟨_, hi⟩⟩ => (Lib.no_clc hX hi).elim
  have hzero : ∀ {cta : Nat} {r : Tmem.Pair.Requests}, r ∈ X.tmemHistory cta →
      ∀ n col, r.action = .alloc n col → col = 0 := fun hr n col h =>
    (Tmem.One.alloc_zero hX (Export.tmem_ops hp hX hf) hr n col h).2
  obtain ⟨t, hrun⟩ := V5.Frame.run_some hX hc.noUb hpd
  rcases V5.Frame.end_at_or_dead (fun _ hg => thread_sound hp hg) hpd.1 hrun hσ with
    ⟨t1, ins, hl, hat, hi, hins, hout⟩ | ⟨u, f, hl, hout⟩
  case inr =>
    exact .inl (pend_fault_step hc hpd hrel hl hrun (.inr hlaunch) hout)
  have hpc : t1.pc = (thread Q L g).pc d := (thread Q L g).atD_pc hat
  have hins' : kernel.code[t1.pc]? = some ins := by rwa [hpc]
  by_cases hnil : X.tr g = []
  · exact .inl (first_step hc hpd hrel hlaunch hzero hσ hnil hrun hl hins hout)
  have hne : X.tr g ≠ [] := hnil
  rcases tmpl_kind (A := Assumptions.all) (L := L) (g := g) (t := t1) ins.op with ⟨f, hf⟩ | hkt
  · rw [hf] at hout
    exact .inl (pend_fault_step hc hpd hrel hl hrun (.inl hne) hout)
  have hrs := restOk_at hins
  have hat' : PendAt L X g t1 ins := ⟨⟨t, hrun, hl⟩, hins', hout⟩
  have hloc : ins.op.isLocal = false := by
    obtain ⟨i2, h2, hl2, -⟩ := ((thread_sound hp hpd.1).steps d).site hi
    rw [hins] at h2
    cases h2
    exact hl2
  cases hkd : opKind ins.op
  case wait => exact hpoll hat' hkd
  case warp =>
    have hwarpOp : isWarpInstruction ins.op = true := by
      cases hop : ins.op <;> simp [isWarpInstruction, opKind, hop] at hkd ⊢
      all_goals repeat' (split at hkd <;> simp_all)
    exact .inl (hwarp hσ ⟨ins, hins, hwarpOp⟩)
  case read =>
    rw [hkd] at hkt
    obtain ⟨a, k, hm⟩ := hkt
    rw [hm] at hout
    exact .inl (hread hne hrun hl hout)
  case reg =>
    exact .inl (reg_at hc hpd hrel hne hrun hl (by simpa [restOk, hkd] using hrs) hout)
  case alloc =>
    exact .inl (alloc_pending_step hc hpd hrel (.inl hne) hrun hl
      (by simpa [restOk, hkd] using hrs) hout hzero)
  case other =>
    exact .inl (tcStore_at hc hpd hrel hne hrun hl (by simpa [restOk, hkd, hloc] using hrs) hout)
  case store =>
    rw [hkd] at hkt
    refine .inl (ReleasedEvents.store_steps hc hpd hne hrel hrun hl hout hkt ?_)
    intro pc grp dst n hget
    obtain ⟨a, bs, u, hm, -⟩ := hkt
    rw [hm] at hout
    exact last_not_store hc hpd hp hf hrun hl hout hins' hkd hget
  case exit =>
    rw [hkd] at hkt
    exact .inl (ReleasedEvents.exit_steps hc hpd hne hrel hrun hl hout (fun _ _ a ha =>
      Lib.assumptions_step _ _ hX le_snoc (Execution.notifiedInOrder_of_eq rfl)
        (Execution.noNewRead_snoc (e := ⟨_, .exit⟩) rfl) a ha) hkt)
  all_goals rw [hkd] at hkt
  case quiet =>
    exact .inl (ReleasedEvents.quiet_steps hc hpd hne hrel hrun hl hout hkt)
  case init =>
    exact .inl (ReleasedEvents.init_steps hc hpd hne hrel hrun hl hout hkt)
  case arrive =>
    exact .inl (ReleasedEvents.arrive_steps hc hpd hne hrel hrun hl hout hkt)
  case bulkWait =>
    exact .inl (ReleasedEvents.bulkWait_steps hc hpd hne hrel hrun hl hout hkt)
  case tensorLoad =>
    exact .inl (ReleasedEvents.tensorLoad_steps hc hpd hne hrel hrun hl hout hkt)
  case tensorStore =>
    exact .inl (ReleasedEvents.tensorStore_steps hc hpd hne hrel hrun hl hout hkt)
  case commit =>
    exact .inl (ReleasedEvents.commit_steps hc hpd hne hrel hrun hl hout hkt)
  case mma =>
    exact .inl (ReleasedEvents.mma_steps hc hpd hne hrel hrun hl hout hkt)
  case tcLoad =>
    exact .inl (ReleasedEvents.tcLoad_steps hc hpd hne hrel hrun hl hout hkt)
  case tmem =>
    exact .inl (ReleasedEvents.tmem_steps hc hpd hne hrel hrun hl hout hkt)
  case cluster =>
    exact .inl (ReleasedEvents.cluster_steps hc hpd hne hrel hrun hl hout hkt)
  case bar =>
    exact .inl (ReleasedEvents.bar_steps hc hpd hne hrel hrun hl hout hkt)

include hc hpd hrel in
/-- **A pending released lane of a maximal execution steps, or its next event is a failed
poll.** A plain read, a poll and a warp collective are the caller's. -/
theorem pend_step (hp : Pre Q L m) (hf : Follow Q L X)
    (hread : ∀ {t t1 : TState} {a k}, X.tr g ≠ [] →
      Run kernel Assumptions.all L g {} (X.tr g) (some t) → TauTo L g t t1 →
      out kernel Assumptions.all L g t1 = .ev (.read a k) →
      V5.Progress.Steps (scheduleV Q L) m X (.thread g))
    (hpoll : ∀ {t1 ins}, PendAt L X g t1 ins → opKind ins.op = .wait →
      V5.Progress.Steps (scheduleV Q L) m X (.thread g) ∨ ∃ pc, FailsAt L m X g pc)
    (hwarp : ∀ {d : (thread Q L g).D},
      V5.Frame.stateAt (thread Q L) X g (X.tr g).length = some (some d) → CollAt Q L g d →
      V5.Progress.Steps (scheduleV Q L) m X (.thread g)) :
    V5.Progress.Steps (scheduleV Q L) m X (.thread g) ∨ ∃ pc, FailsAt L m X g pc := by
  have hG := hf g hpd.1 (X.tr g).length
  cases hs : V5.Frame.stateAt (thread Q L) X g (X.tr g).length with
  | none =>
    exact .inl (V5.Descent.dead_steps_q hc.wf hc.max hc.noUb
      (fun _ hg => thread_sound hp hg) hpd hs hrel)
  | some o =>
    cases o with
    | none => exact absurd hs hG.1
    | some d => exact next_at hc hpd hrel hp hf hread hpoll hwarp hs

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.Export.Followed -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Export

/-- The glued machine follows all lanes when the worker loads read the
published bytes. The shared-memory protocol proves both trace facts. -/
public theorem followed {Q L m X} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (roles : RoleBytes L X)
    (counts : CountBytes Q L X) : Follow Q L X := follow_reads hp hX roles counts

end PTX.Kernels.InklingRelDecode.Proof.Export

end

/-! ## Common.Export.PollSite -/

section

public section

/-! # The object of a poll at one of the code's six poll sites

A lane at a poll (the Softmax S-ready and O-done polls, the loader's empty poll, the MMA's
K-ready and P-ready polls, the epilogue's final poll), whether the poll is in its trace or is its
next event, polls one of the twelve objects its CTA's prologue initializes, and has passed the two
publication barriers. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX MbarRow

/-- The pcs of the polls. -/
@[expose] def pollSite (pc : Nat) : Prop :=
  pc = 1257 ∨ pc = 2239 ∨ pc = 2374 ∨ pc = 2462 ∨ pc = 2510 ∨ pc = 2565

private theorem init_of (off : Nat)
    (h : (∃ s : Fin 3, off = Iface.kvReady s) ∨ (∃ s : Fin 3, off = Iface.kvEmpty s) ∨
      (∃ s : Fin 2, off = Iface.sReady s) ∨ (∃ s : Fin 2, off = Iface.pReady s) ∨
      off = Iface.oDone ∨ off = Iface.oFinal) : ∃ j : Fin 12, initOffset j = off := by
  rcases h with ⟨s,rfl⟩ | ⟨s,rfl⟩ | ⟨s,rfl⟩ | ⟨s,rfl⟩ | rfl | rfl
  · fin_cases s <;> decide
  · fin_cases s <;> decide
  · fin_cases s <;> decide
  · fin_cases s <;> decide
  · exact ⟨10, by decide⟩
  · exact ⟨11, by decide⟩

/-- **The poll that occurs is of an initialized object**, after the publication barriers. -/
public theorem poll_site {Q L m X g k pc l q ok acq sc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : Occurs L X g k ⟨pc, .wait l q ok acq sc⟩) (site : pollSite pc) :
    (∃ j : Fin 12, l = loc L g (initOffset j)) ∧ afterInit pc := by
  have nu : ∀ f, (Event.mk pc (.wait l q ok acq sc)).kind ≠ .ub f := fun _ => nofun
  have hm : RowCert.MbarOf ⟨pc, .wait l q ok acq sc⟩ l := rfl
  have place := place_occ hp hX hf he hm
  refine ⟨?_, by rcases site with rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩
  simp only [StartupAt, PrologueAt, SoftmaxAt, EpilogueAt, DispatchAt, LoaderAt, MmaAt] at place
  unfold pollSite at site
  have fin : ∀ off, ((∃ s : Fin 3, off = Iface.kvReady s) ∨ (∃ s : Fin 3, off = Iface.kvEmpty s) ∨
      (∃ s : Fin 2, off = Iface.sReady s) ∨ (∃ s : Fin 2, off = Iface.pReady s) ∨
      off = Iface.oDone ∨ off = Iface.oFinal) → l = loc L g off →
      ∃ j : Fin 12, l = loc L g (initOffset j) := fun off h hl => by
    obtain ⟨j,hj⟩ := init_of off h
    exact ⟨j, by rw [hj]; exact hl⟩
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases Softmax.Export.wait_occ hp hX hf he nu (.inl rfl) with ⟨-,ok',hk⟩ | ⟨h',-⟩
    · obtain ⟨rfl,-⟩ := Kind.wait.inj (show Kind.wait l q ok acq sc = _ from hk)
      exact fin _ (.inr (.inr (.inl ⟨_,rfl⟩))) rfl
    · exact absurd (show (1257:Nat) = 2239 from h') (by decide)
  · rcases Softmax.Export.wait_occ hp hX hf he nu (.inr rfl) with ⟨h',-⟩ | ⟨-,ok',hk⟩
    · exact absurd (show (2239:Nat) = 1257 from h') (by decide)
    · obtain ⟨rfl,-⟩ := Kind.wait.inj (show Kind.wait l q ok acq sc = _ from hk)
      exact fin _ (.inr (.inr (.inr (.inr (.inl rfl))))) rfl
  · have hw : g % L.block / 32 = 6 := by
      rcases place with h | h | h | h | h | h | h <;> omega
    obtain ⟨rfl,rfl,rfl,rfl⟩ := Loader.Export.poll hp hX hf hw he
    exact fin _ (.inr (.inl ⟨_,rfl⟩)) rfl
  · have hw : g % L.block / 32 = 7 := by
      rcases place with h | h | h | h | h | h | h <;> omega
    obtain ⟨-,-,⟨-,rfl,rfl⟩ | ⟨h',-⟩⟩ := Mma.Export.poll hp hX hf hw (.inl rfl) he
    · exact fin _ (.inl ⟨_,rfl⟩) rfl
    · omega
  · have hw : g % L.block / 32 = 7 := by
      rcases place with h | h | h | h | h | h | h <;> omega
    obtain ⟨-,-,⟨h',-⟩ | ⟨-,rfl,rfl⟩⟩ := Mma.Export.poll hp hX hf hw (.inr rfl) he
    · omega
    · exact fin _ (.inr (.inr (.inr (.inl ⟨_,rfl⟩)))) rfl
  · obtain ⟨ok',hk⟩ := Epilogue.Export.wait_occ hp hX hf he nu rfl
    obtain ⟨rfl,-⟩ := Kind.wait.inj (show Kind.wait l q ok acq sc = _ from hk)
    exact fin _ (.inr (.inr (.inr (.inr (.inr rfl))))) rfl

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end

-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Next
public import Lemmas.Hw.Step.CpAsyncIssueProgress
public import Lemmas.Hw.Step.BarArrival
public import Lemmas.Hw.Step.BulkWait
public import Lemmas.Hw.Step.ReadSource
public import Lemmas.V5.NotEvent
public import Lemmas.Exec.Order.GuardSnoc
public import Lemmas.Hw.Isa.Tmpl
public import Lemmas.Kernel.PlainStep
public import Lemmas.Exec.Execution.EventFrameBase

public section

/-! # The single-thread steps of a released thread (`Ref/NextIssue.lean`)

`NextPrem.issue` (`Ref/Next.lean`): a released pending thread whose site template is neither
`handled` nor a warp collective (`collTmpl`) steps by itself. By the kernel's event classes
(`kernelCls`, a scan of the decoded code) the template is one of: a read (a source for every
byte, `Step.newRead_exists`, and the input read-only constraint from the safety goal), a write
(no release semantics in the code; the allocation-result rule is the premise `IssuePrem.wr`), a
`bar.arrive`, an mbarrier initialization or arrival (`object_steps_q`), a `cp.async` copy, a
tensor copy or store, a `cp.async` group commit or no-increment arrive-on
(`Step.deferred_transfer_issue_counted_extension`), a bulk-group wait, or a special-register
read. The other templates cannot occur (`fires_eventClass`, `fires_not_nc`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Next
open PTX PTX.V5 PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.Time

noncomputable section

/-! ## Static facts -/

/-- The event classes of the decoded code. -/
@[expose] def kernelCls (c : EventClass) : Bool :=
  c ∈ [EventClass.sreg, .load, .shfl, .none, .elect, .mbInit, .fenceMbarInit, .barSync,
    .setMaxReg, .vote, .store, .wait, .copy, .asyncCommit, .asyncArrive, .arrive, .tensorIssue,
    .tcAlloc, .tcMma, .tcCommit, .tcResource, .tensorStore, .bulkCommit, .bulkWait, .tcLd,
    .fenceProxy, .barArrive, .tcSt, .tcWaitSt, .warpBar, .tcWaitLd, .exit]

private theorem kernelClsCode :
    kernel.code.all (fun ins => kernelCls (opEventClass ins.op)) = true := by
  decide +kernel

private theorem noReleaseCode :
    kernel.code.all (fun ins => !V5.Domain.releaseOp ins.op) = true := by
  decide +kernel

/-- Every `cp.async.mbarrier.arrive` of the code is `.noinc`. -/
@[expose] def noincOk : Op → Bool
  | .cpAsyncArrive noinc _ _ _ => noinc
  | _ => true

private theorem noincCode : kernel.code.all (fun ins => noincOk ins.op) = true := by
  decide +kernel

/-- No assumption of the kernel allows a non-coherent load. -/
theorem noNcLoads (pc : Nat) : Assumptions.all.any (·.ncLoads pc) = false := by
  simp [Assumptions.all, Assumptions.numeric, Assumptions.synchronization,
    Assumptions.inputReadOnly, Assumptions.idealArith, Assumptions.approx, Assumptions.lg2,
    Assumptions.bf16Convert, Assumptions.swExp2, Assumptions.pollAgree,
    Assumptions.commitOrder, Assumptions.tcLdDataflow, Assumptions.delayedTmem,
    Assumption.segmentExact, Assumption.pollAgreeAt, Assumption.commitOrderAt,
    Assumption.tcLdDataflowAt]

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- An event fired by an instruction of the code is in one of the code's classes. -/
theorem absurd_cls {g pc pc' : Nat} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hc : kernel.code[pc]? = some ins)
    (hf : Fires pc' (eventTmpl Assumptions.all L g t ins.op) e o)
    (hbad : ∀ c, kernelCls c = true → ¬ EventInClass c e.kind) : False :=
  hbad _ (List.all_eq_true.mp kernelClsCode ins (List.mem_of_getElem? hc))
    (fires_eventClass hf)

/-- **The template of a released thread is its site instruction's.** -/
theorem released_tmpl (hp : Pre p L m) {g : Nat} {tm : Tmpl} (hR : ReleasedAt p L X g tm) :
    ∃ (σ : (ctl p L g).D) (t t1 : TState) (ins : Instr),
      Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ) ∧
      Run kernel Assumptions.all L g {} (X.tr g) (some t) ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t1 ∧
      out kernel Assumptions.all L g t1 = .ev tm ∧
      kernel.code[t1.pc]? = some ins ∧ tm = eventTmpl Assumptions.all L g t1 ins.op := by
  obtain ⟨hpd, -, -, σ, t, t1, hσ, hrun, hl, hat, hinv, hout⟩ := hR
  obtain ⟨ins, hc, hout'⟩ :=
    SiteMachine.site_out_steps (ctl_sound hp hpd.1).steps hat hinv
  rw [hout] at hout'
  refine ⟨σ, t, t1, ins, hσ, hrun, hl, hout, ?_, by cases hout'; rfl⟩
  rw [(ctl p L g).atD_pc hat]
  exact hc

/-! ## The premise -/

/-- **What a single-thread step needs beyond the code and the safety goal**: a write's
allocation result (the allocation's address store is a `tcAllocStore` template, a warp
collective, so the last event of a thread at a plain write template is no allocation of a
recorded lane 0; a role fact of the MMA warp's startup). -/
structure IssuePrem (p : Params) (L : Launch) (X : Execution) : Prop where
  wr : ∀ {g a bs} {t' : TState}, ReleasedAt p L X g (.write a bs t') →
    ∀ pc group dst n, X.get (g, (X.tr g).length - 1) =
      some ⟨pc, .tc (.resource group dst (.alloc n))⟩ →
      ∀ cta x, x ∈ X.tmemHistory cta → x.own.event L 0 ≠ (g, (X.tr g).length - 1)
  /-- A special-register read reads within positive bounds (`SReg.readBound`). -/
  sreg : ∀ {g reads} {k : List Nat → TState}, ReleasedAt p L X g (.sreg reads k) →
    ∀ r ∈ reads, 0 < r.2

/-! ## The steps -/

private theorem forall₂_zero {reads : List (SReg × Nat)} (hb : ∀ r ∈ reads, 0 < r.2) :
    List.Forall₂ (fun v r => v < r.2) (reads.map fun _ => 0) reads := by
  induction reads with
  | nil => exact .nil
  | cons r rs ih =>
    exact .cons (hb r (by simp)) (ih fun r' h => hb r' (List.mem_cons_of_mem _ h))

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
private theorem asyncArrive_noinc {g pc : Nat} {t : TState} {ins : Instr} {l : Loc}
    {noinc : Bool} {t' : TState} (hc : kernel.code[pc]? = some ins)
    (htm : Tmpl.asyncArrive l noinc t' = eventTmpl Assumptions.all L g t ins.op) :
    noinc = true := by
  have hok := List.all_eq_true.mp noincCode ins (List.mem_of_getElem? hc)
  have hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) ⟨pc, .asyncArrive l noinc⟩
      (some t') := by rw [← htm]; exact ⟨rfl, rfl⟩
  have hcls := fires_eventClass hf
  generalize ins.op = op at hok htm hcls
  cases op <;> simp only [opEventClass, EventInClass] at hcls
  all_goals first
    | (rename_i a; cases a.kind <;> simp at hcls)
    | (rename_i w; cases hw : w.kind <;> simp [hw] at hcls <;>
        (rename_i vk _; cases vk <;> simp at hcls))
    | (rename_i f; cases f <;> simp at hcls)
    | skip
  rename_i noinc' b o gen
  simp only [noincOk] at hok
  subst hok
  simp only [eventTmpl, cpAsyncTmpl, ofExec] at htm
  split at htm
  · rename_i hx
    subst htm
    revert hx
    split
    · cases genericSharedLoc L g t false b o with
      | error f => intro h; cases h
      | ok v =>
        by_cases h8 : v.addr % 8 = 0
        · intro h
          simp only [bind, Except.bind, h8, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
            Tmpl.asyncArrive.injEq] at h
          exact h.2.1.symm
        · intro h
          simp [bind, Except.bind, h8, throw, throwThe, MonadExceptOf.throw] at h
    · cases mbarLoc L g t b o with
      | error f => intro h; cases h
      | ok v =>
        intro h
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq,
          Tmpl.asyncArrive.injEq] at h
        exact h.2.1.symm
  · cases htm

private theorem bad_rmw (a : Acc) (o : List (Option Byte)) (n : Option (List Byte)) :
    ∀ c, kernelCls c = true → ¬ EventInClass c (.rmw a o n) := by
  intro c hc h; cases c <;> simp_all [EventInClass, kernelCls]
private theorem bad_cluster (op : ClusterOp) :
    ∀ c, kernelCls c = true → ¬ EventInClass c (.cluster op) := by
  intro c hc h; cases c <;> simp_all [EventInClass, kernelCls]
private theorem bad_clcQuery (q : ClcQuery) (r : ClcResponse) :
    ∀ c, kernelCls c = true → ¬ EventInClass c (.clcQuery q r) := by
  intro c hc h; cases c <;> simp_all [EventInClass, kernelCls]
private theorem bad_clcIssue (s : Clc.Spec) (ts : List Nat) :
    ∀ c, kernelCls c = true → ¬ EventInClass c (.clcIssue s ts) := by
  intro c hc h; cases c <;> simp_all [EventInClass, kernelCls]
private theorem bad_mbInval (l : Loc) :
    ∀ c, kernelCls c = true → ¬ EventInClass c (.mbInval l) := by
  intro c hc h; cases c <;> simp_all [EventInClass, kernelCls]
private theorem bad_fence (sem : FenceSem) (sc : MbarScope) :
    ∀ c, kernelCls c = true → ¬ EventInClass c (.fence sem sc) := by
  intro c hc h; cases c <;> simp_all [EventInClass, kernelCls]
private theorem bad_bulkPrefetch (a : Acc) :
    ∀ c, kernelCls c = true → ¬ EventInClass c (.bulkPrefetch a) := by
  intro c hc h; cases c <;> simp_all [EventInClass, kernelCls]
private theorem bad_asyncWait (n : Nat) :
    ∀ c, kernelCls c = true → ¬ EventInClass c (.asyncWait n) := by
  intro c hc h; cases c <;> simp_all [EventInClass, kernelCls]
private theorem bad_tensorPrefetch (a : Nat) (s : TensorPrefetch.Spec) :
    ∀ c, kernelCls c = true → ¬ EventInClass c (.tensorPrefetch a s) := by
  intro c hc h; cases c <;> simp_all [EventInClass, kernelCls]

/-- **A released thread at a template that is neither handled in `Ref/Next.lean` nor a warp
collective steps.** -/
theorem issue_steps (hp : Pre p L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hmax : Maximal L kernel Assumptions.all m X) (hstr : StrongOrdered L X)
    (hI : IssuePrem p L X) {g : Nat} {tm : Tmpl} (hR : ReleasedAt p L X g tm)
    (hh : handled tm = false) (hcl : collTmpl tm = false) : StepsAt p L m X g := by
  have hX := hmax.1
  have hsafe := hs.2 X hX
  obtain ⟨hpd, hrel, h0, -⟩ := id hR
  have hg := hpd.1
  have hsg : SyncGuarded L kernel X :=
    guardedOfTmaSafe hX fun hT => hsafe (.inr (.inr (.inr (.inr (.inr (.inl hT))))))
  have hord : ReadsOrdered L X :=
    ReadsOrdered.of_safe (noMixed_of_safe hsafe) (noRace_of_safe hsafe) hstr
  have hnr : ∀ e pc a bs, X.get e = some ⟨pc, .wr a bs⟩ → a.release = false :=
    fun _ _ _ _ he => noReleasingStore hX he
  have hnrmw : ∀ e pc a o n, X.get e = some ⟨pc, .rmw a o n⟩ → a.release = false :=
    fun _ _ _ _ _ he => (noAtomicEvent hX he).elim
  have hnf : ∀ e sem s, ¬ X.ThreadFence e sem s := fun _ _ _ => noThreadFence hX
  obtain ⟨σ, t, t1, ins, hσ, hrun, hl, hout, hc, htm⟩ := released_tmpl hp hR
  have hasm : ∀ {e : Event}, e.kind.readsMem = false → e.kind.isExit = false →
      ∀ a ∈ Assumptions.all, a.wf L m (X.snoc g e (fun _ => none)) :=
    fun hr hx => V5.Descent.wf_snoc_q wfQuiet hX hr hx
  have fire : ∀ {e o}, Fires t1.pc tm e o →
      Fires t1.pc (eventTmpl Assumptions.all L g t1 ins.op) e o := fun h => htm ▸ h
  cases tm with
  | read a k =>
    refine .inl (Step.read_source_counted_extension hX hg h0 hrel hrun hl hout
      (fun bs r hread => Assumptions.wf_snoc_read hX (hread ⟨t1.pc, .rd a bs⟩) ?_) hsg)
    intro _ k _ hin w a' bs' hw hcov
    exact hsafe (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨_, inputReadOnly_mem, w, a', _, hw.intent, hcov, hin⟩))))))))
  | readNC a k =>
    exact (V5.Cert.fires_not_nc (noNcLoads t1.pc)
      (fire ⟨List.replicate a.size none, by simp, rfl, rfl⟩) rfl).elim
  | write a bs t' =>
    have hf := fire (e := ⟨t1.pc, .wr a bs⟩) (o := some t') ⟨rfl, rfl⟩
    have hrel' : a.release = false := V5.Domain.fires_write_release hf
      (by simpa using List.all_eq_true.mp noReleaseCode ins (List.mem_of_getElem? hc)) rfl
    exact V5.Descent.write_steps_q wfQuiet hX hg (.inl h0) hrel hrun hl ⟨_, hout, rfl, rfl⟩
      hrel' (hX.tmemPairResult.snoc_last (hI.wr hR))
  | bar id t' cnt mode =>
    cases mode with
    | sync => simp [handled] at hh
    | arrive =>
      exact .inl (Step.barArrival_counted_extension hX hg (.inl h0) hrel (hasm rfl rfl) hrun hl
        ⟨_, hout, rfl, rfl⟩)
  | tensorIssue a s t' =>
    exact .inl (Step.deferred_transfer_issue_counted_extension hX hg h0 hrel hrun hl
      ⟨_, hout, rfl, rfl⟩ (.inl (.inr ⟨a, s, rfl⟩)) (hasm rfl rfl))
  | tensorStore a s t' =>
    exact .inl (Step.deferred_transfer_issue_counted_extension hX hg h0 hrel hrun hl
      ⟨_, hout, rfl, rfl⟩ (.inr (.inl ⟨a, s, rfl⟩)) (hasm rfl rfl))
  | asyncCommit t' =>
    exact .inl (Step.deferred_transfer_issue_counted_extension hX hg h0 hrel hrun hl
      ⟨_, hout, rfl, rfl⟩ (.inl (.inl (.inr (.inl rfl)))) (hasm rfl rfl))
  | asyncArrive l noinc t' =>
    have hn := asyncArrive_noinc hc htm
    subst hn
    exact .inl (Step.deferred_transfer_issue_counted_extension hX hg h0 hrel hrun hl
      ⟨_, hout, rfl, rfl⟩ (.inl (.inl (.inr (.inr ⟨l, rfl⟩)))) (hasm rfl rfl))
  | copy s t' =>
    exact .inl (Step.issue_counted_extension_reads hX hord hg h0 hrel hrun hl
      ⟨_, hout, rfl, rfl⟩ (.inr (.inr ⟨s, rfl⟩)) (hasm rfl rfl)
      (hsg.snoc hnr hnrmw hnf (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)))
  | bulkWait md n t' =>
    exact .inl (Step.BulkWait.bulk_wait_counted_extension hX hg h0 hrel (hasm rfl rfl) hrun hl
      ⟨_, hout, rfl, rfl⟩)
  | mbInit l c t' =>
    refine V5.Descent.object_steps_q wfQuiet hX hord hsg hnr hnrmw hnf hg (.inl h0) hrel hrun hl
      hout ⟨rfl, rfl⟩ (.inr ⟨l, c, rfl⟩) (mb := l) (act := .init c) (fun _ _ h => by cases h)
      fun l' => ?_
    by_cases h : l' = l
    · subst h; simp [AsyncCopy.objectAction, snoc_get_new]
    · simp [AsyncCopy.objectAction, snoc_get_new, h, Ne.symm h]
  | arrive l tx t' cnt rl sc =>
    refine V5.Descent.object_steps_q wfQuiet hX hord hsg hnr hnrmw hnf hg (.inl h0) hrel hrun hl
      hout ⟨rfl, rfl⟩ (.inl ⟨l, tx, cnt, rl, sc, rfl⟩) (mb := l) (act := .arrive cnt tx)
      (fun _ _ h => by cases h) fun l' => ?_
    by_cases h : l' = l
    · subst h; simp [AsyncCopy.objectAction, snoc_get_new]
    · simp [AsyncCopy.objectAction, snoc_get_new, h, Ne.symm h]
  | sreg reads k =>
    have hb := hI.sreg hR
    refine V5.Descent.plain_steps_q wfQuiet hX hg (.inl h0) hrel hrun hl
      (e := ⟨t1.pc, .sreg (reads.map Prod.fst) (reads.map fun _ => 0)⟩) ⟨_, hout, _, ?_, rfl, rfl⟩
      trivial rfl (fun _ _ _ _ _ _ h => by cases h) rfl rfl rfl
      (hX.tmemPairResult.snoc_not_wr fun _ _ _ h => by cases h)
    exact forall₂_zero hb
  | rmw a f k =>
    exact (absurd_cls hc (fire ⟨List.replicate a.size none, by simp, rfl, rfl⟩)
      (bad_rmw _ _ _)).elim
  | cluster op t' =>
    exact (absurd_cls hc (fire ⟨rfl, rfl⟩)
      (bad_cluster _)).elim
  | clcQuery q r t' =>
    exact (absurd_cls hc (fire ⟨rfl, rfl⟩)
      (bad_clcQuery _ _)).elim
  | clcIssue s ts t' =>
    exact (absurd_cls hc (fire ⟨rfl, rfl⟩)
      (bad_clcIssue _ _)).elim
  | mbInval l t' =>
    exact (absurd_cls hc (fire ⟨rfl, rfl⟩)
      (bad_mbInval _)).elim
  | fence sem sc t' =>
    exact (absurd_cls hc (fire ⟨rfl, rfl⟩)
      (bad_fence _ _)).elim
  | bulkPrefetch a t' =>
    exact (absurd_cls hc (fire ⟨rfl, rfl⟩)
      (bad_bulkPrefetch _)).elim
  | asyncWait n t' =>
    exact (absurd_cls hc (fire ⟨rfl, rfl⟩)
      (bad_asyncWait _)).elim
  | tensorPrefetch a s t' =>
    exact (absurd_cls hc (fire ⟨rfl, rfl⟩)
      (bad_tensorPrefetch _ _)).elim
  | _ => simp [handled, collTmpl] at hh hcl

/-- **`NextPrem.issue`.** -/
theorem nextIssue_of (hp : Pre p L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hmax : Maximal L kernel Assumptions.all m X) (hstr : StrongOrdered L X)
    (hI : IssuePrem p L X) :
    ∀ {g tm}, ReleasedAt p L X g tm → handled tm = false → collTmpl tm = false →
      StepsAt p L m X g :=
  fun hR hh hcl => issue_steps hp hs hmax hstr hI hR hh hcl

/-! ## No strong operation: `StrongOrdered` -/

/-- Every memory instruction of the code is weak, and the code has no matrix instruction. -/
private theorem weakCode : kernel.code.all (fun ins => match ins.op with
    | .mem a => decide (a.sem = .weak)
    | .matrix _ => false
    | _ => true) = true := by
  decide +kernel

/-- Every copy-class instruction of the code is a `cp.async`. -/
private theorem copyCode : kernel.code.all (fun ins => match ins.op with
    | .cpBulk _ | .asyncStore _ => false
    | _ => true) = true := by
  decide +kernel

private theorem not_strong_of {a : Acc} (h1 : a.acquire = false) (h2 : a.release = false)
    (h3 : a.relaxed = false) : ¬ a.Strong := by
  simp [Acc.Strong, h1, h2, h3]

private theorem bind_elemAcc_weak {r : Exec Loc} {n c j : Nat} {a : Acc}
    (h : (r >>= fun loc => elemAcc loc n c j) = .ok a) : ¬ a.Strong := by
  cases r with
  | error f => cases h
  | ok loc =>
    obtain ⟨h1, h2, h3⟩ := elemAcc_weak (show elemAcc loc n c j = .ok a from h)
    exact not_strong_of h1 h2 h3

private theorem accessTmpl_weak {A : List Assumption} {g : Nat} {t : TState} {a : MemAccess}
    (hsem : a.sem = .weak) {acc : Acc}
    (h : (∃ k, accessTmpl A L g t a = .read acc k) ∨
      ∃ bs u, accessTmpl A L g t a = .write acc bs u) : ¬ acc.Strong := by
  have hacc : ∀ {acc0 : Acc}, accessAcc L g t a = .ok acc0 → ¬ acc0.Strong := fun hk =>
    have ⟨h1, h2, h3⟩ := accessAcc_weak hk hsem
    not_strong_of h1 h2 h3
  rcases h with ⟨k, h⟩ | ⟨bs, u, h⟩ <;> unfold accessTmpl at h <;> dsimp only at h <;>
    repeat' first
      | (simp only [Tmpl.read.injEq] at h; obtain ⟨rfl, -⟩ := h; exact hacc ‹_›)
      | (simp only [Tmpl.write.injEq] at h; obtain ⟨rfl, -, -⟩ := h
         first | exact hacc ‹_› | exact not_strong_of rfl rfl rfl)
      | cases h
      | split at h
      | (unfold bulkInitTmpl at h; dsimp only at h)

private theorem memTmpl_weak {A : List Assumption} {g : Nat} {t : TState} {a : MemAccess}
    (hsem : a.sem = .weak) {acc : Acc}
    (h : (∃ k, memTmpl A L g t a = .read acc k) ∨ ∃ bs u, memTmpl A L g t a = .write acc bs u) :
    ¬ acc.Strong := by
  have hacc := fun h' => accessTmpl_weak (A := A) (L := L) (g := g) (t := t) hsem (acc := acc) h'
  rcases h with ⟨k, h⟩ | ⟨bs, u, h⟩ <;> unfold memTmpl at h <;>
    repeat' first
      | exact hacc (.inl ⟨k, h⟩)
      | exact hacc (.inr ⟨bs, u, h⟩)
      | (simp only [hsem, reduceCtorEq] at *; done)
      | (simp only [Tmpl.read.injEq] at h; obtain ⟨rfl, -⟩ := h; exact bind_elemAcc_weak ‹_›)
      | (simp only [Tmpl.write.injEq] at h; obtain ⟨rfl, -, -⟩ := h
         exact bind_elemAcc_weak ‹_›)
      | cases h
      | split at h
      | (unfold loadTmpl at h; dsimp only at h)
      | (unfold storeTmpl at h; dsimp only at h)
      | (unfold atomTmpl at h; dsimp only at h)

/-- An instruction whose event class holds a read or a write is a memory, matrix or Tensor
Memory allocation instruction. -/
private theorem rw_op {op : Op} {k : Kind} (hk : (∃ a bs, k = .rd a bs) ∨ ∃ a bs, k = .wr a bs)
    (h : EventInClass (opEventClass op) k) :
    (∃ ma, op = .mem ma) ∨ (∃ mi, op = .matrix mi) ∨
      ∃ grp base off nc, op = .tcAlloc grp base off nc := by
  rcases hk with ⟨a, bs, rfl⟩ | ⟨a, bs, rfl⟩ <;>
  cases op with
  | mem ma => exact .inl ⟨ma, rfl⟩
  | matrix mi => exact .inr (.inl ⟨mi, rfl⟩)
  | tcAlloc grp base off nc => exact .inr (.inr ⟨grp, base, off, nc, rfl⟩)
  | fence f => cases f <;> simp [opEventClass, EventInClass] at h
  | warp w =>
    cases hw : w.kind with
    | vote vm _ => cases vm <;> simp [hw, opEventClass, EventInClass] at h
    | _ => simp [hw, opEventClass, EventInClass] at h
  | _ => simp [opEventClass, EventInClass] at h

/-- A Tensor Memory allocation fires no plain write template. -/
private theorem tcAlloc_noWrite {A : List Assumption} {g : Nat} {t : TState} {grp : CtaGroup}
    {base : Nat} {off : Int} {nc : Opnd} {a : Acc} {bs : List Byte} {u : TState} :
    eventTmpl A L g t (.tcAlloc grp base off nc) ≠ .write a bs u := by
  intro hm
  simp only [eventTmpl, tcTmpl, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at hm
  repeat' (first | split at hm | simp [ofExec] at hm)

/-- **Every thread access of the code is weak.** -/
theorem access_weak (hX : Consistent L kernel Assumptions.all m X) {i : EvId} {a : Acc}
    {w : Bool} (h : X.Access i a w) : ¬ a.Strong := by
  rcases h with ⟨bs, ⟨pc, he⟩, -⟩ | ⟨bs, ⟨pc, he⟩, -⟩ | ⟨old, new, he⟩
  · rcases get_source hX he with ⟨f, hf⟩ | ⟨t, ins, o, -, hc, hf⟩
    · cases hf
    have hw' := List.all_eq_true.mp weakCode ins (List.mem_of_getElem? hc)
    obtain ⟨k, hm⟩ := Domain.fires_read_tmpl hf
    rcases rw_op (.inl ⟨a, bs, rfl⟩) (fires_eventClass hf) with
      ⟨ma, ho⟩ | ⟨mi, ho⟩ | ⟨grp, base, off, nc, ho⟩ <;> rw [ho] at hw' hm
    · exact memTmpl_weak (by simpa using hw') (.inl ⟨k, hm⟩)
    · simp at hw'
    · simp only [eventTmpl, tcTmpl, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at hm
      repeat' (first | split at hm | simp [ofExec] at hm)
  · rcases get_source hX he with ⟨f, hf⟩ | ⟨t, ins, o, -, hc, hf⟩
    · cases hf
    have hw' := List.all_eq_true.mp weakCode ins (List.mem_of_getElem? hc)
    rcases Domain.fires_write_tmpl hf with ⟨u, hm⟩ | ⟨u, -, ha⟩
    swap
    · rw [ha]; exact not_strong_of rfl rfl rfl
    rcases rw_op (.inr ⟨a, bs, rfl⟩) (fires_eventClass hf) with
      ⟨ma, ho⟩ | ⟨mi, ho⟩ | ⟨grp, base, off, nc, ho⟩ <;> rw [ho] at hw' hm
    · exact memTmpl_weak (by simpa using hw') (.inr ⟨bs, u, hm⟩)
    · simp at hw'
    · exact (tcAlloc_noWrite hm).elim
  · exact (noActualRmw hX he).elim

/-- A `cp.async` copy has no strong scope. -/
private theorem cpAsync_scope {g pc dst src size : Nat} {t : TState} {dstOff srcOff : Int}
    {source : CpAsyncSource} {policy : Option Opnd} {s : AsyncCopy.Spec} {o : Option TState}
    (h : Fires pc (cpAsyncTmpl L g t (.cpAsync dst dstOff src srcOff size source policy))
      ⟨pc, .copy s⟩ o) : s.scope = none := by
  unfold cpAsyncTmpl at h
  cases hD : effAddr L g t .shared dst dstOff with
  | error f => simp [hD, bind, Except.bind, ofExec, Fires] at h
  | ok d =>
    cases hS : effAddr L g t .global src srcOff with
    | error f => simp [hD, hS, bind, Except.bind, ofExec, Fires] at h
    | ok a =>
      by_cases hA : 0 < size ∧ d.addr % size = 0 ∧ a.addr % size = 0
      · cases hN : cpAsyncSourceSize L g t size source with
        | error f => simp [hD, hS, hA, hN, bind, Except.bind, ofExec, Fires] at h
        | ok n =>
          cases hP : bulkPolicy L g t policy with
          | error f => simp [hD, hS, hA, hN, hP, bind, Except.bind, ofExec, Fires] at h
          | ok _ =>
            simp [hD, hS, hA, hN, hP, bind, Except.bind, ofExec, Fires, pure, Except.pure] at h
            obtain ⟨rfl, _⟩ := h
            rfl
      · simp [hD, hS, hA, bind, Except.bind, ofExec, Fires, throw, throwThe,
          MonadExceptOf.throw] at h

/-- **Every linear copy of the code is weak** (no strong scope). -/
theorem copy_scope (hX : Consistent L kernel Assumptions.all m X) {i : EvId}
    {s : AsyncCopy.Spec} (hc : X.Copy i s) : s.scope = none := by
  obtain ⟨pc, he⟩ := hc
  rcases get_source hX he with ⟨f, hf⟩ | ⟨t, ins, o, -, hcode, hf⟩
  · cases hf
  have hk := List.all_eq_true.mp copyCode ins (List.mem_of_getElem? hcode)
  have hcls := fires_eventClass hf
  cases ho : ins.op with
  | cpAsync dst dOff src sOff size source policy =>
    rw [ho] at hf
    exact cpAsync_scope hf
  | cpBulk _ => simp [ho] at hk
  | asyncStore _ => simp [ho] at hk
  | mem ma =>
    rw [ho] at hcls
    cases hk' : ma.kind <;> simp [hk', opEventClass, EventInClass] at hcls
  | fence f => rw [ho] at hcls; cases f <;> simp [opEventClass, EventInClass] at hcls
  | warp w =>
    rw [ho] at hcls
    cases hw : w.kind with
    | vote vm _ => cases vm <;> simp [hw, opEventClass, EventInClass] at hcls
    | _ => simp [hw, opEventClass, EventInClass] at hcls
  | _ => rw [ho] at hcls; simp [opEventClass, EventInClass] at hcls

/-- **No operation of a consistent execution is strong** (`StrongScoped`): thread accesses are
weak, copies have no scope and write whole, tensor stores do not reduce. -/
theorem not_strongScoped (hX : Consistent L kernel Assumptions.all m X) (r : AsyncCopy.Ref)
    (a : Acc) (g : Nat) : ¬ StrongScoped L X r a g := by
  intro h
  rcases r with i | ⟨i, part⟩
  · exact access_weak hX h.1.choose_spec h.2.1
  · cases part <;> simp only [StrongScoped] at h
    all_goals first
      | (obtain ⟨⟨addr, s, op, hs, hr⟩, -⟩ := h
         rw [(actualTensorStoreForm hX hs).2.2] at hr; cases hr)
      | (obtain ⟨s, r, sc, hc, hw, -⟩ := h
         rw [(actualCopyShape hX hc).whole] at hw; cases hw)
      | (obtain ⟨s, sc, hc, -, hsc, -⟩ := h
         rw [copy_scope hX hc] at hsc; cases hsc)

/-- **`StrongOrdered`**: a consistent execution has no strong operation, so every strong pair is
vacuously ordered. -/
theorem strongOrdered (hX : Consistent L kernel Assumptions.all m X) : StrongOrdered L X :=
  fun _ _ _ _ _ _ _ _ hs => (not_strongScoped hX _ _ _ hs.1).elim

/-- **`NextPrem.issue`** without the order premise. -/
theorem nextIssue (hp : Pre p L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hmax : Maximal L kernel Assumptions.all m X) (hI : IssuePrem p L X) :
    ∀ {g tm}, ReleasedAt p L X g tm → handled tm = false → collTmpl tm = false →
      StepsAt p L m X g :=
  nextIssue_of hp hs hmax (strongOrdered hmax.1) hI

/-! ## The issue premise from the code

`IssuePrem.sreg`: every template of the code reads special registers within positive bounds
(`eventTmpl_sregBounded'`, the THREAD-SREG bounds `SReg.readBound_pos`). `IssuePrem.wr`: a lane 0
whose last event is an allocation stays at the allocation (`sub = 1`) and its next template is the
address store (`wr_not_lane0`), while the allocator's records name lane 0 of the warp. -/

private theorem sregI_ofExec {x : Exec Tmpl} (h : EventFrame.AllOk Tmpl.SregBounded x) :
    (ofExec x).SregBounded := by
  cases x with
  | error f => trivial
  | ok m => exact h

private theorem sregI_throw {α : Type} {P : α → Prop} {f : Fault} :
    EventFrame.AllOk P (throw f : Exec α) := trivial

private theorem sregI_throw_bind {α β : Type} {P : β → Prop} {f : Fault} {k : α → Exec β} :
    EventFrame.AllOk P ((throw f : Exec α) >>= k) := trivial

private theorem sregI_widen {A : List Assumption} {pc : Nat} {m : Tmpl} (h : m.SregBounded) :
    (widenMbarScope A pc m).SregBounded := by
  unfold widenMbarScope
  split
  · cases m <;> first | exact h | (repeat' split) <;> trivial
  · exact h

private theorem sregI_thenWaitLd {pc : Nat} {m : Tmpl} (h : m.SregBounded) :
    (m.thenWaitLd pc).SregBounded := by
  cases m <;> exact h

local macro "sregI_leaf" : tactic =>
  `(tactic| (try simp only [pure, Except.pure]) <;> exact trivial)

local macro "sregI_allOk" : tactic =>
  `(tactic| (
    repeat' first
      | exact sregI_throw_bind
      | exact sregI_throw
      | exact True.intro
      | (apply EventFrame.allOk_bind; intro _)
      | (apply EventFrame.allOk_ite)
      | sregI_leaf
      | (dsimp only; split)
      | split))

local macro "sregI_close" : tactic =>
  `(tactic| (
    repeat' first
      | exact True.intro
      | (apply sregI_widen)
      | (apply sregI_ofExec; sregI_allOk)
      | sregI_leaf
      | split))

theorem eventTmpl_sregBounded' (A : List Assumption) (L : Launch) (g : Nat) (t : TState) :
    ∀ op : Op, (eventTmpl A L g t op).SregBounded
  | .mem a => by
    have hm := memTmpl_isMem (A := A) (L := L) (g := g) (t := t) (a := a)
    simp only [eventTmpl]
    generalize memTmpl A L g t a = m at hm ⊢
    cases m <;> trivial
  | .warp w => by
    have hm := warpTmpl_isWarp (L := L) (g := g) (t := t) (w := w)
    simp only [eventTmpl]
    generalize warpTmpl L g t w = m at hm ⊢
    cases m <;> trivial
  | .int _ | .move _ | .cvt _ => by
    simp only [eventTmpl]
    split
    · rename_i r _
      cases r <;> simp only [localSregTmpl, sregTmpl, Tmpl.SregBounded]
      all_goals exact sreg_reads_pos
    · trivial
  | .matrix _ => by simp only [eventTmpl, matrixTmpl, matrixMoveTmpl]; sregI_close
  | .barSync .. | .barSyncN .. | .barArrive .. => by simp only [eventTmpl, barTmpl]; sregI_close
  | .cluster _ => by simp only [eventTmpl]; trivial
  | .setMaxReg .. => by simp only [eventTmpl, SetMaxNReg.tmpl]; sregI_close
  | .cpTensor .. => by simp only [eventTmpl, tensorTmpl]; sregI_close
  | .prefetchTensor .. | .prefetchBulk .. => by
    simp only [eventTmpl, tensorPrefetchTmpl]; sregI_close
  | .cpAsync .. | .cpAsyncCommit | .cpAsyncArrive .. => by
    simp only [eventTmpl, cpAsyncTmpl]; sregI_close
  | .cpAsyncWait all _ => by simp only [eventTmpl, cpAsyncTmpl]; cases all <;> sregI_close
  | .asyncStore _ => by simp only [eventTmpl, asyncStoreTmpl]; sregI_close
  | .cpTensorStore .. | .bulkCommit | .bulkWait .. => by
    simp only [eventTmpl, tensorStoreTmpl]; sregI_close
  | .clcTryCancel .. | .clcQuery .. => by simp only [eventTmpl, clcTmpl]; sregI_close
  | .ret | .exit => by simp only [eventTmpl]; trivial
  | .fence fi => by
    cases fi with
    | thread _ _ => simp only [eventTmpl, fenceTmpl]; trivial
    | proxy _ _ a => cases a <;> simp only [eventTmpl, fenceTmpl] <;> sregI_close
  | .fenceMbarInit | .mbarInit .. | .mbarInval .. | .mbarArrive .. | .mbarWait .. => by
    simp only [eventTmpl]; apply sregI_widen; simp only [tmaTmpl]; sregI_close
  | .cpBulk c => by
    simp only [eventTmpl]; apply sregI_widen; simp only [tmaTmpl]; cases c.dir <;> sregI_close
  | .tcCommit .. => by simp only [eventTmpl, tcCommitTmpl]; sregI_close
  | .tcLd _ _ sh red => by
    simp only [eventTmpl, tcLdTmpl]
    split
    · split
      · apply sregI_thenWaitLd
        cases red <;> cases sh <;> simp only [tcTmpl] <;> sregI_close
      · sregI_leaf
    · cases red <;> cases sh <;> simp only [tcTmpl] <;> sregI_close
  | .tcSt _ _ sh => by
    simp only [eventTmpl, tcStTmpl]
    split
    · split
      · sregI_close
      · cases sh <;> simp only [tcTmpl] <;> sregI_close
    · cases sh <;> simp only [tcTmpl] <;> sregI_close
  | .tcAlloc .. | .tcDealloc .. | .tcRelinquish .. | .tcFenceBefore | .tcFenceAfter
  | .tcWaitLd | .tcWaitSt | .tcCp .. | .tcShift .. => by simp only [eventTmpl, tcTmpl]; sregI_close
  | .tcMma _ => by
    simp only [eventTmpl, tcTmpl, mmaTmpl]
    split
    · unfold mmaSmemTmpl; sregI_close
    · unfold mmaTmemTmpl; sregI_close
    · trivial
  | .prefetchTensorMap .. | .addr _ | .misc _ | .float _ | .bra .. | .brx ..
  | .trap | .unmodeled _ => by simp only [eventTmpl]; trivial

/-- The template of an `ofExec` block fires through one of its results. -/
private theorem wrI_ofExec {pc : Nat} {e : Event} {u : TState} {P : Tmpl → Prop}
    (hP : ∀ m, Fires pc m e (some u) → P m) {x : Exec Tmpl}
    (hx : EventFrame.AllOk (fun m => P m → False) x) (hf : Fires pc (ofExec x) e (some u)) :
    False := by
  cases x with
  | error f => obtain ⟨-, h⟩ := hf; cases h
  | ok m => exact hx (hP m hf)

/-- **The step that fires an allocation**: a `tcgen05.alloc` at its first sub-step. -/
private theorem wrI_alloc_fire {A : List Assumption} {L : Launch} {g pc : Nat} {t u : TState}
    {op : Op} {e : Event} {grp : CtaGroup} {dst : Option Loc} {n : Nat}
    (hf : Fires pc (eventTmpl A L g t op) e (some u))
    (he : e.kind = .tc (.resource grp dst (.alloc n))) :
    (∃ group base off nc, op = .tcAlloc group base off nc) ∧ t.sub = 0 ∧
      u = (if laneOf L g = 0 then { t with sub := 1 } else next t) := by
  have hc := fires_eventClass hf
  rw [he] at hc
  cases op <;> simp only [opEventClass, EventInClass] at hc
  case mem a =>
    generalize a.kind = k at hc
    cases k <;> exact hc.elim
  case warp w =>
    generalize w.kind = k at hc
    cases k <;> try (rename_i vm _; cases vm)
    all_goals exact hc.elim
  case fence f => cases f <;> exact hc.elim
  case tcAlloc group base off nc =>
    refine ⟨⟨group, base, off, nc, rfl⟩, ?_⟩
    simp only [eventTmpl, tcTmpl] at hf
    have key : ∀ x : Exec Tmpl, EventFrame.AllOk (fun m => ∀ e u, Fires pc m e (some u) →
        e.kind = .tc (.resource grp dst (.alloc n)) →
        t.sub = 0 ∧ u = (if laneOf L g = 0 then { t with sub := 1 } else next t)) x →
        Fires pc (ofExec x) e (some u) →
        t.sub = 0 ∧ u = (if laneOf L g = 0 then { t with sub := 1 } else next t) := by
      intro x hx hfx
      cases x with
      | error f => obtain ⟨-, h⟩ := hfx; cases h
      | ok m => exact hx e u hfx he
    refine key _ ?_ hf
    repeat' first
      | trivial
      | (apply EventFrame.allOk_bind; intro _)
      | split
    all_goals (intro e' u' hf' he'; simp only [Fires] at hf')
    all_goals first
      | (obtain ⟨rfl, h2⟩ := hf'
         exact ⟨by assumption, by simp_all⟩)
      | (obtain ⟨_, _, rfl, -⟩ := hf'; cases he')
  case tcDealloc | tcRelinquish =>
    exfalso
    simp only [eventTmpl, tcTmpl] at hf
    refine wrI_ofExec (P := fun m => Fires pc m e (some u)) (fun _ h => h) ?_ hf
    repeat' first
      | trivial
      | (apply EventFrame.allOk_bind; intro _)
      | split
    all_goals (intro hf'; simp only [Fires] at hf'; obtain ⟨rfl, -⟩ := hf'; cases he)

/-- An event outcome of `out` that is no undefined behaviour is the instruction's template. -/
private theorem wrI_out_ev {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    {t : TState} {m : Tmpl} (h : out K A L g t = .ev m) (hnu : ∀ f, m ≠ .ub f) :
    t.fault = none ∧ ∃ ins, K.code[t.pc]? = some ins ∧ guardHolds t ins.guard = .ok true ∧
      ins.op.isLocal = false ∧ m = eventTmpl A L g t ins.op := by
  unfold out at h
  cases hf : t.fault with
  | some f => simp only [hf] at h; cases h; exact (hnu f rfl).elim
  | none =>
    simp only [hf] at h
    refine ⟨rfl, ?_⟩
    cases hc : K.code[t.pc]? with
    | none => simp only [hc] at h; cases h; exact (hnu _ rfl).elim
    | some ins =>
      simp only [hc] at h
      cases hg : guardHolds t ins.guard with
      | error f => simp only [hg] at h; cases h; exact (hnu f rfl).elim
      | ok b =>
        simp only [hg] at h
        cases b with
        | false => cases h
        | true =>
          by_cases hl : ins.op.isLocal = true
          · simp only [hl, ↓reduceIte] at h
            cases he : execLocalA A L g t ins.op with
            | ok t' => simp only [he] at h; cases h
            | error f => simp only [he] at h; cases h; exact (hnu f rfl).elim
          · simp only [hl] at h
            cases h
            exact ⟨ins, rfl, hg, by simpa using hl, rfl⟩

private theorem wrI_ofExec_ne {a : Acc} {bs : List Byte} {t' : TState} {x : Exec Tmpl}
    (hx : EventFrame.AllOk (fun m => m ≠ .write a bs t') x) : ofExec x ≠ .write a bs t' := by
  cases x with
  | error f => intro h; cases h
  | ok m => exact hx

/-- The second sub-step of an allocation is its address store, no plain write. -/
private theorem wrI_alloc_store {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {group : CtaGroup} {base : Nat} {off : Int} {nc : Opnd} {a : Acc} {bs : List Byte}
    {t' : TState} (hs : t.sub = 1) :
    eventTmpl A L g t (.tcAlloc group base off nc) ≠ .write a bs t' := by
  simp only [eventTmpl, tcTmpl, hs, Nat.one_ne_zero, ↓reduceIte]
  apply wrI_ofExec_ne
  repeat' first
    | trivial
    | (apply EventFrame.allOk_bind; intro _)
    | split
  all_goals (intro h; cases h)

/-- A trace's last event comes after the states of its prefix. -/
private theorem wrI_run_snoc {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    {t t' : TState} {l : List Event} {e : Event}
    (h : Run K A L g t (l ++ [e]) (some t')) :
    ∃ t0 t1, Run K A L g t l (some t0) ∧ Relation.ReflTransGen (Tau K A L g) t0 t1 ∧
      EStep K A L g t1 e (some t') := by
  induction l generalizing t with
  | nil =>
    cases h with
    | step hl he hr => cases hr; exact ⟨t, _, .nil t, hl, he⟩
  | cons e0 rest ih =>
    rw [List.cons_append] at h
    generalize hx : rest ++ [e] = l' at h
    generalize ho : (some t' : Option TState) = o at h
    cases h with
    | step hl he hr =>
      subst hx ho
      obtain ⟨t0, t1, h1, h2, h3⟩ := ih hr
      exact ⟨t0, t1, .step hl he h1, h2, h3⟩
    | last hl he => cases ho

/-- **A thread whose last event allocated is no lane 0 when its next template is a write**: lane
0 stays at the allocation for its address store. -/
theorem wr_not_lane0 {g : Nat} {a : Acc} {bs : List Byte} {t' : TState}
    (hR : ReleasedAt p L X g (.write a bs t')) {pc : Nat} {group : CtaGroup} {dst : Option Loc}
    {n : Nat} (hlast : X.get (g, (X.tr g).length - 1) =
      some ⟨pc, .tc (.resource group dst (.alloc n))⟩) : laneOf L g ≠ 0 := by
  obtain ⟨-, -, hne, -, t, t1, -, hrun, hl, -, -, hout⟩ := hR
  have hlen : 0 < (X.tr g).length := List.length_pos_iff.mpr hne
  have hsplit : X.tr g = (X.tr g).take ((X.tr g).length - 1) ++
      [⟨pc, .tc (.resource group dst (.alloc n))⟩] := by
    conv_lhs => rw [← List.take_append_drop ((X.tr g).length - 1) (X.tr g)]
    congr 1
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
    have h := hlast
    simp only [Execution.get, List.getElem?_eq_getElem (show (X.tr g).length - 1 <
      (X.tr g).length by omega), Option.some.injEq] at h
    rw [h]
  rw [hsplit] at hrun
  obtain ⟨t0, t0', -, -, mt, hm, hfm⟩ := wrI_run_snoc hrun
  have hnu : ∀ f, mt ≠ .ub f := by
    rintro f rfl; obtain ⟨-, h⟩ := hfm; cases h
  obtain ⟨hfault, ins, hc, hgd, hloc, rfl⟩ := wrI_out_ev hm hnu
  obtain ⟨⟨group', base, off, nc, hop⟩, hsub, hu⟩ := wrI_alloc_fire hfm rfl
  intro hlane
  simp only [hlane, ↓reduceIte] at hu
  subst hu
  have hgd' : guardHolds { t0' with sub := 1 } ins.guard = .ok true := by
    rw [← hgd]; rcases ins.guard with _ | ⟨_, _⟩ <;> rfl
  have hout' := V5.Core.out_event (K := kernel) (A := Assumptions.all) (L := L) (g := g)
    (t := { t0' with sub := 1 }) hfault hc hgd' hloc
  rcases Relation.ReflTransGen.cases_head hl with rfl | ⟨c, hc', -⟩
  · rw [hout'] at hout
    simp only [Out.ev.injEq] at hout
    rw [hop] at hout
    exact wrI_alloc_store rfl hout
  · have h1 : out kernel Assumptions.all L g { t0' with sub := 1 } = .tau c := hc'
    rw [hout'] at h1; cases h1

/-- **`IssuePrem`** from the code alone. -/
theorem issuePrem (hp : Pre p L m) : IssuePrem p L X where
  wr := by
    intro g a bs t' hR pc group dst n hlast cta x _ heq
    apply wr_not_lane0 hR hlast
    have hg : g = x.own.cta * L.block + x.own.warp * 32 + 0 := by
      simp only [Tmem.Pair.WarpRequest.event, Prod.mk.injEq] at heq
      exact heq.1.symm
    have hb := hp.block
    simp only [laneOf, hg, hb]
    omega
  sreg := by
    intro g reads k hR
    obtain ⟨-, -, t1, ins, -, -, -, -, -, htm⟩ := released_tmpl hp hR
    have h := eventTmpl_sregBounded' Assumptions.all L g t1 ins.op
    rw [← htm] at h
    exact h

end
end PTX.Kernels.TmlFa4Fwd.Proof.Next

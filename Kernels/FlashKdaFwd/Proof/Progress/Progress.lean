-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashKdaFwd.Proof.Progress.Wf
public import Lemmas.Hw.Step.TensorDrainInOrder
public import Lemmas.Hw.Step.StoreDoneInOrder
public import Lemmas.Hw.Step.BarArrival
public import Lemmas.Hw.Step.Object
public import Lemmas.Hw.Step.ReadSource
public import Lemmas.V5.Progress.Poll
public import Lemmas.Protocol.NamedBarSources
public import Lemmas.Hw.Step.CtaBarFinishExit
public import Lemmas.V5.Progress.Warp
public import Lemmas.Hw.Step.WarpMatrix
public import Lemmas.V5.Kernel.Descent
public import Lemmas.Kernel.Progress.Blocked
public import Lemmas.Hw.Step.BulkWaitReady
public import Kernels.FlashKdaFwd.Assumptions
public import Lemmas.Exec.Snoc.PlainAsyncExtend
public import Kernels.FlashKdaFwd.Data.Decoded
public import Lemmas.Exec.Execution.NoBarArrive
public import Lemmas.V5.Cert.StaticSafe
public import Kernels.FlashKdaFwd.Spec
public import Lemmas.Exec.Order.GuardSnoc
public import Kernels.FlashKdaFwd.Proof.Top.Safety
public import Lemmas.V5.Kernel.Bound

/-! # Waiting, advancement and progress -/

section

public section

/-!
# A maximal execution has completed every tensor load, under a same-trace premise

Kernel-independent restatement of `Lemmas/Step/TensorDrainInOrder.lean` (a candidate to replace
it). The original takes `Assumption.WfStep`, which a kernel with an assumption about elections
cannot prove (`Wf.lean`), and uses it only for extensions that record one stage of a tensor
load: its empty observation, one source byte read, one byte written, its notification. Those
extensions have the same thread events and the same commit arrive-ons, so the premise here is
`WfSameTr` (`Wf.lean`). The statements and proofs are the original's, with that premise; the
text of the seven theorems was produced from the library file by substitution.

* `tensor_empty_consistent_sameTr`, `tensor_read_counted_extension_sameTr`,
  `tensor_write_counted_extension_sameTr`, `tensor_notify_counted_extension_sameTr`: the four
  stages.
* `tensor_first_step_sameTr`, `pending_tensor_sameTr`: an unnotified load whose global source
  bytes are defined at launch and never written (`TensorSources`) extends the execution by a
  counted stage.
* `tensor_all_notified_sameTr`: a maximal execution has completed every issued load.
* `tensor_stepsE`: the open tensor obligation of a maximal execution steps (the counterpart of
  `Sched.tensor_steps`).
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Progress

open PTX PTX.V5.Progress AsyncCopy TensorCopy

noncomputable section

variable {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- Record a tensor load's empty observation. -/
theorem tensor_empty_consistent_sameTr (hA : WfSameTr L K mem0 A)
    (hX : Consistent L K A mem0 X) {i : EvId} {mapAddress : Nat} {spec : TensorCopy.Spec}
    (hi : X.TensorIssue i mapAddress spec) (hrouting : RoutingOk L (i.1 / L.block) spec)
    (hvalid : TensorDescriptor.Valid spec.descriptor) (ho : X.tensor i = none) :
    Consistent L K A mem0 (X.recordTensorEffects i (emptyObservation spec) X.rf) := by
  have hcopy : CopyOk (emptyObservation spec).spec (emptyObservation spec).effects := by
    constructor
    · intro q b hb; cases hb
    · intro q c hc; cases hc
    · intro hn; cases hn
  apply consistent_recordTensorEffects (o := emptyObservation spec) hX ⟨mapAddress, hi⟩
    hcopy hrouting hvalid (by rw [ho]; rfl)
  · exact tensorEmptyFrame_rf hX ho
  · exact (tensorEmptyFrame_sinkFrame hX ho).orderOk hX.orderOk
  · exact tensorEmptyFrame_noFuture hX ho
  · exact tensorEmptyFrame_hidden hX ho
  · intro e k
    rfl
  · intro _ _ _ _
    rfl
  · exact hA hX (tensorEmptyFrame_le ho) rfl rfl
  · intro _ _ _
    rfl

/-- Record an initialized global source byte of a pending tensor load. -/
theorem tensor_read_counted_extension_sameTr (hA : WfSameTr L K mem0 A)
    {i : EvId} {o : TensorCopy.Observation}
    {slot : TensorTransfer.Slot o.spec.descriptor} {value : Byte} {address : Nat}
    (hX : Consistent L K A mem0 X)
    (ho : X.tensor i = some o) (hn : o.effects.notified = false)
    (hmissing : o.effects.read slot = none)
    (hs : TensorCopy.source o.spec slot = .global address)
    (hmem : mem0 ⟨.global, 0, address⟩ = some (some value))
    (hnw : ∀ w dst bytes, X.MemWrites w dst bytes → ¬ dst.Covers ⟨.global, 0, address⟩) :
    ∃ Y, Consistent L K A mem0 Y ∧ X.le Y ∧ X.size L < Y.size L := by
  obtain ⟨⟨mapAddress, hi⟩, hcopy, hrouting, hvalid⟩ := hX.tensor i o ho
  have hg : i.1 < L.threads := by
    by_contra hh
    have hempty := hX.outside i.1 (by omega)
    obtain ⟨pc, he⟩ := hi
    simp only [Execution.get, hempty, List.getElem?_nil] at he
    cases he
  have hindex : i.2 < (X.tr i.1).length := len_of_get hi.choose_spec
  have hconsistent : Consistent L K A mem0 (X.recordTensorRead i o slot value) := by
    apply consistent_recordTensorEffects (o := o.readSlot slot value) hX ⟨mapAddress, hi⟩
      (readSlot_copyOk hcopy hs hmissing) hrouting hvalid
      (by rw [ho]; rfl)
    · exact tensorReadMemory_rf hX ho hs hmem
    · exact tensorReadWaiting_order hX ho hmissing hs
    · exact tensorReadMemory_noFuture hX ho hn
    · exact tensorReadMemory_hidden hX ho hn hs hnw
    · intro e k
      simp [tensorSlotReadRef]
    · intro _ _ _ _
      simp [tensorSlotReadRef]
    · exact hA hX (tensorReadFrame_le ho hmissing) rfl rfl
    · intro _ _ _
      simp [tensorSlotReadRef]
  exact ⟨_, hconsistent, tensorReadFrame_le ho hmissing,
    tensorReadFrame_size ho hmissing hg hindex⟩

/-- Record one valid pending tensor write without changing reads or RF. -/
theorem tensor_write_counted_extension_sameTr (hA : WfSameTr L K mem0 A)
    {i : EvId} {o : TensorCopy.Observation}
    {slot : TensorTransfer.Slot o.spec.descriptor} {value : Content}
    (hX : Consistent L K A mem0 X)
    (ho : X.tensor i = some o) (hn : o.effects.notified = false)
    (hmissing : o.effects.write slot = none)
    (hv : TensorCopy.WriteValue o slot value) :
    ∃ Y, Consistent L K A mem0 Y ∧ X.le Y ∧ X.size L < Y.size L := by
  obtain ⟨⟨mapAddress, hi⟩, hcopy, hrouting, hvalid⟩ := hX.tensor i o ho
  have hg : i.1 < L.threads := by
    by_contra hh
    have hempty := hX.outside i.1 (by omega)
    obtain ⟨pc, he⟩ := hi
    simp only [Execution.get, hempty, List.getElem?_nil] at he
    cases he
  have hindex : i.2 < (X.tr i.1).length := len_of_get hi.choose_spec
  have hconsistent : Consistent L K A mem0 (X.recordTensorWrite i o slot value) := by
    apply consistent_recordTensorEffects (o := o.writeSlot slot value) hX ⟨mapAddress, hi⟩
      (writeSlot_copyOk hcopy hn hv) hrouting hvalid
      (by rw [ho]; rfl)
    · exact tensorWriteMemory_rf hX ho hmissing
    · exact tensorWriteWaiting_order hX ho hn
    · exact tensorWriteMemory_noFuture hX ho hn
    · exact tensorWriteMemory_hidden hX ho hn
    · intro e k
      rfl
    · intro _ _ _ _
      rfl
    · exact hA hX (tensorWriteFrame_le ho hmissing) rfl rfl
    · intro _ _ _
      rfl
  exact ⟨_, hconsistent, tensorWriteFrame_le ho hmissing,
    tensorWriteFrame_size ho hmissing hg hindex⟩

/-- Record the notification of a bytewise-complete tensor load. -/
theorem tensor_notify_counted_extension_sameTr (hA : WfSameTr L K mem0 A)
    {i : EvId} {o : TensorCopy.Observation}
    (hX : Consistent L K A mem0 X)
    (ho : X.tensor i = some o) (hn : o.effects.notified = false)
    (hw : ∀ slot, ∃ value, o.effects.write slot = some value) :
    ∃ Y, Consistent L K A mem0 Y ∧ X.le Y ∧ X.size L < Y.size L := by
  obtain ⟨⟨address, hi⟩, hcopy, hrouting, hvalid⟩ := hX.tensor i o ho
  have hg : i.1 < L.threads := by
    by_contra hh
    have hempty := hX.outside i.1 (by omega)
    obtain ⟨pc, he⟩ := hi
    simp only [Execution.get, hempty, List.getElem?_nil] at he
    cases he
  have hindex : i.2 < (X.tr i.1).length := len_of_get hi.choose_spec
  let action := MBarrier.Action.completeTx (TensorTransfer.bytes o.spec.descriptor)
  let before := MBarrier.stateBefore (X.objects o.spec.mbar) (X.objects o.spec.mbar).length
  obtain ⟨rec, hid, ha, hok⟩ : ∃ rec : MBarrier.Record Ref,
      rec.id = .async i (.notify .load) ∧ rec.action = action ∧
        MBarrier.RecordOk before rec := by
    cases hp : MBarrier.perform before action with
    | ok reply =>
      refine ⟨⟨.async i (.notify .load), action, reply, none⟩, rfl, rfl, ?_⟩
      simp [MBarrier.RecordOk, hp]
    | error err =>
      refine ⟨⟨.async i (.notify .load), action, ⟨before, none, none⟩, some err⟩,
        rfl, rfl, ?_⟩
      simp [MBarrier.RecordOk, hp]
  have hle : X.le (X.recordTensorNotification i o.notifiedObservation o.spec.mbar rec) := by
    apply Execution.le_recordTensorNotification
    intro prior hp
    have heq := Option.some.inj (ho.symm.trans hp)
    subst prior
    exact TensorCopy.notifiedObservation_extends o
  have hchecked := tensorNotification_checked_snoc hX.tma.2.2.1 (by simp [ho, hn]) hid hok
  have hconsistent : Consistent L K A mem0
      (X.recordTensorNotification i o.notifiedObservation o.spec.mbar rec) := by
    apply consistent_recordTensorNotification (o := o.notifiedObservation) hX hi
      (TensorCopy.notifiedObservation_copyOk hcopy hw) hrouting hvalid rfl rfl
      (by simp [ho, hn]) hid ha hchecked
    · exact tensorNotifyFrame_rf hX ho
    · exact (tensorNotifyFrame_sinkFrame hX ho hn hid).orderOk hX.orderOk
    · exact tensorNotifyFrame_noFuture hX ho hn hid
    · exact tensorNotifyFrame_hidden hX ho hn hid
    · exact hA hX hle rfl rfl
  exact ⟨_, hconsistent, hle, notifiedObservation_counted ho hn hg hindex⟩

/-- A load's first step: record its empty observation and read or fill one byte. -/
theorem tensor_first_step_sameTr (hA : WfSameTr L K mem0 A)
    (hX : Consistent L K A mem0 X)
    (hts : TensorSources L mem0 X)
    {i : EvId} {addr : Nat} {spec : TensorCopy.Spec} (hi : X.TensorIssue i addr spec)
    (ho : X.tensor i = none) :
    ∃ Y, Consistent L K A mem0 Y ∧ X.le Y ∧ X.size L < Y.size L := by
  classical
  obtain ⟨hroute, hvalid, hbytes, hsrc⟩ := hts i addr spec hi
  let Z := X.recordTensorEffects i (emptyObservation spec) X.rf
  have hZ : Consistent L K A mem0 Z := tensor_empty_consistent_sameTr hA hX hi hroute hvalid ho
  have hzo : Z.tensor i = some (emptyObservation spec) := by
    simp [Z, Execution.recordTensorEffects]
  have hxz : X.le Z := tensorEmptyFrame_le ho
  have hsizeZ : Z.size L = X.size L := tensorEmptyFrame_size ho
  have hcard : 0 < Fintype.card (TensorTransfer.Slot spec.descriptor) := by
    rw [TensorTransfer.slot_card]
    exact hbytes
  obtain ⟨slot⟩ := Fintype.card_pos_iff.mp hcard
  cases hs : source spec slot with
  | global a =>
    obtain ⟨v, hmem, hnw⟩ := hsrc slot a hs
    have hnw' : ∀ w dst bytes, Z.MemWrites w dst bytes → ¬ dst.Covers ⟨.global, 0, a⟩ := by
      intro w dst bytes hw
      exact hnw w dst bytes (recordEmpty_memWrites hw)
    obtain ⟨Y, hY, hle, hsize⟩ :=
      tensor_read_counted_extension_sameTr hA hZ hzo rfl rfl hs hmem hnw'
    exact ⟨Y, hY, Execution.le_trans hxz hle, by simpa only [hsizeZ] using hsize⟩
  | fill mode format byte =>
    have hv : WriteValue (emptyObservation spec) slot (.filled mode format byte) := by
      simp only [WriteValue, emptyObservation, hs]
    obtain ⟨Y, hY, hle, hsize⟩ := tensor_write_counted_extension_sameTr hA hZ hzo rfl rfl hv
    exact ⟨Y, hY, Execution.le_trans hxz hle, by simpa only [hsizeZ] using hsize⟩

/-- **An unnotified load extends the execution.** -/
theorem pending_tensor_sameTr (hA : WfSameTr L K mem0 A)
    (hX : Consistent L K A mem0 X)
    (hts : TensorSources L mem0 X)
    {i : EvId} {addr : Nat} {spec : TensorCopy.Spec} (hi : X.TensorIssue i addr spec)
    (hn : (X.tensor i).any (fun old => old.effects.notified) = false) :
    ∃ Y, Consistent L K A mem0 Y ∧ X.le Y ∧ X.size L < Y.size L := by
  classical
  cases ho : X.tensor i with
  | none => exact tensor_first_step_sameTr hA hX hts hi ho
  | some old =>
    have hnotified : old.effects.notified = false := by simpa only [ho, Option.any_some] using hn
    by_cases hw : ∀ slot, ∃ value, old.effects.write slot = some value
    · exact tensor_notify_counted_extension_sameTr hA hX ho hnotified hw
    · obtain ⟨slot, hslot⟩ : ∃ slot, old.effects.write slot = none := by
        by_contra hno
        apply hw
        intro slot
        cases hs : old.effects.write slot with
        | none => exact (hno ⟨slot, hs⟩).elim
        | some value => exact ⟨value, rfl⟩
      cases hs : source old.spec slot with
      | global a =>
        cases hr : old.effects.read slot with
        | none =>
          obtain ⟨⟨addr', hi'⟩, -⟩ := hX.tensor i old ho
          obtain ⟨v, hmem, hnw⟩ := (hts i addr' old.spec hi').2.2.2 slot a hs
          exact tensor_read_counted_extension_sameTr hA hX ho hnotified hr hs hmem hnw
        | some value =>
          have hv : WriteValue old slot (.copied value) := by simp [WriteValue, hs, hr]
          exact tensor_write_counted_extension_sameTr hA hX ho hnotified hslot hv
      | fill mode format byte =>
        have hv : WriteValue old slot (.filled mode format byte) := by simp [WriteValue, hs]
        exact tensor_write_counted_extension_sameTr hA hX ho hnotified hslot hv

/-- **A maximal execution has completed its tensor loads**, when their sources are fixed. -/
theorem tensor_all_notified_sameTr (hA : WfSameTr L K mem0 A)
    (hmax : Maximal L K A mem0 X)
    (hts : TensorSources L mem0 X) {i : EvId} {addr : Nat} {spec : TensorCopy.Spec}
    (hi : X.TensorIssue i addr spec) :
    ∃ o, X.tensor i = some o ∧ o.effects.notified = true := by
  have hnotified : (X.tensor i).any (fun old => old.effects.notified) = true := by
    by_contra hn
    exact hmax.not_grows (pending_tensor_sameTr hA hmax.1 hts hi (Bool.eq_false_iff.mpr hn))
  cases ho : X.tensor i with
  | none => simp only [ho, Option.any_none, Bool.false_eq_true] at hnotified
  | some old => exact ⟨old, rfl, by simpa only [ho, Option.any_some] using hnotified⟩

/-- **A maximal execution whose tensor loads' sources are fixed has completed every load.** -/
theorem tensor_stepsE {M : Timed .inline K A L} (hA : WfSameTr L K mem0 A)
    (hmax : Maximal L K A mem0 X) (hts : TensorSources L mem0 X)
    (ho : Descent.Obl L X .tensor) : Steps M mem0 X .tensor :=
  (ho fun _ _ _ hi => tensor_all_notified_sameTr hA hmax hts hi).elim

end

end PTX.Kernels.FlashKdaFwd.Proof.Progress

end
end

section

public section

/-!
# A released thread at an event that needs no partner, under `WfStepE`

Kernel-independent restatements of library theorems (candidates for
`Lemmas/Kernel/Progress/Released.lean`, `Lemmas/Kernel/NextReads.lean`,
`Lemmas/Kernel/NextInOrder.lean`). The originals take `Assumption.WfStep`, which a kernel with
an assumption about elections cannot prove (`Wf.lean`). Each theorem here has the original's
statement with `WfStepE` in its place, and the original's proof: the extension it builds
appends one event that reads no memory and is no election, so the assumptions' constraints
survive it (`WfStepE.snoc`, `WfStepE.snocObject`).

* `ub_stepsE`, `dead_stepsE`: a released thread whose run reaches undefined behaviour, or whose
  machine has stopped, performs the undefined behaviour (`Descent.ub_steps_inOrder`,
  `Descent.dead_steps_inOrder`).
* `quiet_kind_stepsE`, `object_stepsE`: a fence or a bulk commit; an mbarrier initialization or
  arrival (`Descent.quiet_steps_inOrder`, `Descent.object_steps_inOrder`).
* `NextEnvE` and the per-template steps `exit_stepsE`, `quiet_stepsE`, `arrive_stepsE`,
  `init_stepsE`, `tensorLoad_stepsE`, `tensorStore_stepsE`, `bar_stepsE`, `bulkWait_stepsE`,
  `read_stepsE` and `store_stepsE` cover the free events of the kernel.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Progress

open PTX PTX.Descent MBarrier AsyncCopy

noncomputable section

variable {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0} {X : Execution}
  {sel : Nat → Bool}
variable {ι : Sort _} {Obl : Execution → ι → Prop} {rank : Execution → ι → Nat} {o : ι}

/-- **A released thread whose template is undefined behaviour steps.** -/
theorem ub_stepsE (hA : WfStepE sel L K mem0 A) (hX : Consistent L K A mem0 X) {g : Nat}
    (hg : g < L.threads) (hne : X.tr g ≠ [] ∨ Step.Launched L X g)
    (hrel : Step.Released L X g) {t t1 : TState} (hrun : Run K A L g {} (X.tr g) (some t))
    (hl : Relation.ReflTransGen (Tau K A L g) t t1) {f : Fault}
    (hout : out K A L g t1 = .ev (.ub f)) : V5.Descent.Steps L K A mem0 Obl rank X o :=
  .inl (Step.plain_counted_extension hX hg hne hrel hrun hl (o := none) ⟨_, hout, rfl, rfl⟩
    trivial rfl nofun nofun nofun rfl (hX.tmemPairResult.snoc_not_wr nofun)
    (hA.snoc hX rfl rfl))

/-- **A released pending thread whose machine stopped steps.** -/
theorem dead_stepsE {C : (g : Nat) → V5.SiteMachine .inline K A L g} (hA : WfStepE sel L K mem0 A)
    (hmax : Maximal L K A mem0 X) (hub : ¬ HasUb X) {h : Nat}
    (hC : ∀ g < L.threads, (C g).Sound) (hp : V5.Frame.Pending L X h)
    (hσ : V5.Frame.stateAt C X h (X.tr h).length = none) (hrel : Step.Released L X h) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  have hX := hmax.1
  obtain ⟨u, hrun⟩ := V5.Frame.run_some hX hub hp
  have hne : X.tr h ≠ [] := by
    rintro hnil
    rw [hnil, List.length_nil, V5.Frame.stateAt_zero] at hσ
    cases hσ
  exact .inl (Step.dead_counted_extension hX hp.1 hne hrel
    (fun _ _ => hA.snoc hX rfl rfl) hrun (V5.Frame.end_dead hC hp.1 hrun hσ))

/-- **A released thread performs a proxy fence, an mbarrier-initialization fence, a CLC response
query or a bulk commit.** -/
theorem quiet_kind_stepsE (hA : WfStepE sel L K mem0 A)
    (hX : Consistent L K A mem0 X) (hord : ReadsOrdered L X) (hsg : SyncGuarded L K X)
    (hnr : ∀ e pc a bs, X.get e = some ⟨pc, .wr a bs⟩ → a.release = false)
    (hnrmw : ∀ e pc a o n, X.get e = some ⟨pc, .rmw a o n⟩ → a.release = false)
    (hnf : ∀ e sem s, ¬ X.ThreadFence e sem s)
    {g : Nat} (hg : g < L.threads) (hne : X.tr g ≠ [] ∨ Step.Launched L X g)
    (hrel : Step.Released L X g)
    {t t1 : TState} (hrun : Run K A L g {} (X.tr g) (some t))
    (hl : Relation.ReflTransGen (Tau K A L g) t t1) {m : Tmpl} {k : Kind} {u : TState}
    (hout : out K A L g t1 = .ev m) (hf : Fires t1.pc m ⟨t1.pc, k⟩ (some u))
    (hk : (∃ f s, k = .fenceProxy f s) ∨ k = .fenceMbarInit ∨ (∃ q r, k = .clcQuery q r) ∨
      k = .bulkCommit) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  refine .inl (Step.quiet_counted_extension_reads hX hord hg hne hrel hrun hl ⟨_, hout, hf⟩ ?_ ?_
    (Step.objectAction_snoc_new ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (hA.snoc hX ?_ ?_)
    (hsg.snoc hnr hnrmw hnf ?_ ?_ ?_ ?_)) <;>
  rcases hk with ⟨f, s, rfl⟩ | rfl | ⟨q, r, rfl⟩ | rfl <;>
    first | trivial | (intros; simp_all)

/-- **A released thread initializes or arrives on an mbarrier.** -/
theorem object_stepsE (hA : WfStepE sel L K mem0 A)
    (hX : Consistent L K A mem0 X) (hord : ReadsOrdered L X) (hsg : SyncGuarded L K X)
    (hnr : ∀ e pc a bs, X.get e = some ⟨pc, .wr a bs⟩ → a.release = false)
    (hnrmw : ∀ e pc a o n, X.get e = some ⟨pc, .rmw a o n⟩ → a.release = false)
    (hnf : ∀ e sem s, ¬ X.ThreadFence e sem s)
    {g : Nat} (hg : g < L.threads) (hne : X.tr g ≠ [] ∨ Step.Launched L X g)
    (hrel : Step.Released L X g)
    {t t1 : TState} (hrun : Run K A L g {} (X.tr g) (some t))
    (hl : Relation.ReflTransGen (Tau K A L g) t t1) {m : Tmpl} {k : Kind} {u : TState}
    (hout : out K A L g t1 = .ev m) (hf : Fires t1.pc m ⟨t1.pc, k⟩ (some u))
    (hk : (∃ l tx c rl sc, k = .arrive l tx c rl sc) ∨ ∃ l c, k = .mbInit l c)
    {mb : Loc} {act : Action} (hnp : ∀ p ok, act ≠ .pollParity p ok)
    (hact : ∀ l, objectAction (X.snoc g ⟨t1.pc, k⟩ (fun _ => none)) X.async l
      (.thread (g, (X.tr g).length)) = if l = mb then some act else none) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  refine .inl (Step.object_counted_extension_reads hX hord hg hne hrel hrun hl ⟨_, hout, hf⟩
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hnp hact
    (fun _ => hA.snocObject hX ?_ ?_)
    (fun _ hw => hsg.snocObject hnr hnrmw hnf ?_ ?_ ?_ ?_ hw)) <;>
  rcases hk with ⟨l, tx, c, rl, sc, rfl⟩ | ⟨l, c, rfl⟩ <;>
    first
      | exact Kind.WaitFree.mk trivial (fun _ h => by cases h)
      | trivial
      | (intros; simp_all)

/-! ### The environment and the steps of each template -/

/-- The execution facts and extension obligations for a released thread. -/
structure NextEnvE (L : Launch) (K : Kernel) (A : List Assumption) (mem0 : Mem0)
    (X : Execution) : Prop where
  max : Maximal L K A mem0 X
  noUb : ¬ HasUb X
  wf : WfStepE (fun _ => true) L K mem0 A
  readWf : ∀ g pc a bs r, (∀ e, NewRead L mem0 X g e r a bs) →
    ∀ a' ∈ A, a'.wf L mem0 (X.snoc g ⟨pc, .rd a bs⟩ r)
  reads : ReadsOrdered L X
  guard : SyncGuarded L K X
  no_release : ∀ e pc a bs, X.get e = some ⟨pc, .wr a bs⟩ → a.release = false
  no_release_rmw : ∀ e pc a o n, X.get e = some ⟨pc, .rmw a o n⟩ → a.release = false
  no_fence : ∀ e sem s, ¬ X.ThreadFence e sem s

variable (hc : NextEnvE L K A mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g) (hne : X.tr g ≠ [])
  (hrel : Step.Released L X g) {t t1 : TState} (hrun : Run K A L g {} (X.tr g) (some t))
  (hl : Relation.ReflTransGen (Tau K A L g) t t1) {m : Tmpl} (hout : out K A L g t1 = .ev m)
include hc hp hne hrel hrun hl hout

/-- Templates for fences, bulk commits and cancellation queries. -/
@[expose]
def QuietTmpl (m : Tmpl) : Prop :=
  (∃ k o t, m = .fenceProxy k o t) ∨ (∃ t, m = .fenceMbarInit t) ∨
    (∃ q r t, m = .clcQuery q r t) ∨ ∃ t, m = .bulkCommit t

theorem exit_stepsE (hm : m = .exit) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  subst hm
  exact .inl (Step.plain_counted_extension hc.max.1 hp.1 (.inl hne) hrel hrun hl (o := none)
    (e := ⟨t1.pc, .exit⟩) ⟨_, hout, rfl, rfl⟩ trivial rfl
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) rfl
    (hc.max.1.tmemPairResult.snoc_not_wr nofun) (hc.wf.snoc hc.max.1 rfl rfl))

theorem quiet_stepsE (hm : QuietTmpl m) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  have hq := fun {k : Kind} {u : TState} (hf : Fires t1.pc m ⟨t1.pc, k⟩ (some u))
      (hk : (∃ f s, k = .fenceProxy f s) ∨ k = .fenceMbarInit ∨ (∃ q r, k = .clcQuery q r) ∨
        k = .bulkCommit) =>
    quiet_kind_stepsE (Obl := Obl) (rank := rank) (o := o) hc.wf hc.max.1 hc.reads hc.guard
      hc.no_release hc.no_release_rmw hc.no_fence hp.1 (.inl hne) hrel hrun hl hout hf hk
  rcases hm with ⟨k, o', u, rfl⟩ | ⟨u, rfl⟩ | ⟨q, r, u, rfl⟩ | ⟨u, rfl⟩
  · exact hq ⟨rfl, rfl⟩ (.inl ⟨_, _, rfl⟩)
  · exact hq ⟨rfl, rfl⟩ (.inr (.inl rfl))
  · exact hq ⟨rfl, rfl⟩ (.inr (.inr (.inl ⟨_, _, rfl⟩)))
  · exact hq ⟨rfl, rfl⟩ (.inr (.inr (.inr rfl)))

theorem arrive_stepsE (hm : ∃ l tx u c r sc, m = .arrive l tx u c r sc) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  obtain ⟨l, tx, u, c, rl, sc, rfl⟩ := hm
  refine object_stepsE hc.wf hc.max.1 hc.reads hc.guard
    hc.no_release hc.no_release_rmw hc.no_fence hp.1 (.inl hne) hrel hrun hl hout ⟨rfl, rfl⟩
    (.inl ⟨l, tx, c, rl, sc, rfl⟩) (mb := l) (act := .arrive c tx) (fun _ _ h => by cases h)
    fun l' => ?_
  by_cases h : l' = l
  · subst h
    simp [objectAction, snoc_get_new]
  · simp [objectAction, snoc_get_new, h, Ne.symm h]

theorem init_stepsE (hm : ∃ l c u, m = .mbInit l c u) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  obtain ⟨l, c, u, rfl⟩ := hm
  refine object_stepsE hc.wf hc.max.1 hc.reads hc.guard
    hc.no_release hc.no_release_rmw hc.no_fence hp.1 (.inl hne) hrel hrun hl hout ⟨rfl, rfl⟩
    (.inr ⟨l, c, rfl⟩) (mb := l) (act := .init c) (fun _ _ h => by cases h) fun l' => ?_
  by_cases h : l' = l
  · subst h
    simp [objectAction, snoc_get_new]
  · simp [objectAction, snoc_get_new, h, Ne.symm h]

theorem tensorLoad_stepsE (hm : ∃ a sp u, m = .tensorIssue a sp u) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  obtain ⟨a, s, u, rfl⟩ := hm
  exact .inl (Step.issue_counted_extension_reads hc.max.1 hc.reads hp.1 hne hrel hrun hl
    (e := ⟨t1.pc, .tensorIssue a s⟩) (o := some u) ⟨_, hout, rfl, rfl⟩ (.inl ⟨a, s, rfl⟩)
    (hc.wf.snoc hc.max.1 rfl rfl)
    (hc.guard.snoc hc.no_release hc.no_release_rmw hc.no_fence (fun _ _ h => by cases h)
        (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)))

theorem tensorStore_stepsE (hm : ∃ a sp u, m = .tensorStore a sp u) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  obtain ⟨a, s, u, rfl⟩ := hm
  exact .inl (Step.issue_counted_extension_reads hc.max.1 hc.reads hp.1 hne hrel hrun hl
    (e := ⟨t1.pc, .tensorStore a s⟩) (o := some u) ⟨_, hout, rfl, rfl⟩
    (.inr (.inl ⟨a, s, rfl⟩)) (hc.wf.snoc hc.max.1 rfl rfl)
    (hc.guard.snoc hc.no_release hc.no_release_rmw hc.no_fence (fun _ _ h => by cases h)
        (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)))

theorem bar_stepsE (hm : ∃ id u c mode, m = .bar id u c mode) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  obtain ⟨id, u, c, md, rfl⟩ := hm
  exact .inl (Step.barArrival_counted_extension hc.max.1 hp.1 (.inl hne) hrel
    (hc.wf.snoc hc.max.1 rfl rfl) hrun hl (o := some u) ⟨_, hout, rfl, rfl⟩)

theorem bulkWait_stepsE (hm : ∃ mode n u, m = .bulkWait mode n u) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  obtain ⟨mode, n, u, rfl⟩ := hm
  exact .inl (Step.BulkWait.bulk_wait_counted_extension hc.max.1 hp.1 hne hrel
    (hc.wf.snoc hc.max.1 rfl rfl) hrun hl (u := u) ⟨_, hout, rfl, rfl⟩)

theorem read_stepsE (hm : ∃ a k, m = .read a k) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  obtain ⟨a, k, rfl⟩ := hm
  exact .inl (Step.read_source_counted_extension hc.max.1 hp.1 hne hrel hrun hl hout
    (fun bs r h => hc.readWf g t1.pc a bs r h) hc.guard)

/-- A store after a thread event that does not request a Tensor Memory allocation. -/
theorem store_stepsE (hm : ∃ a bs u, m = .write a bs u ∧ a.release = false)
    (hlast : ∀ pc grp dst n, X.get (g, (X.tr g).length - 1) ≠
      some ⟨pc, .tc (.resource grp dst (.alloc n))⟩) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  obtain ⟨a, bs, u, rfl, hr⟩ := hm
  have hres : Tmem.Pair.ResultOk L (X.snoc g ⟨t1.pc, .wr a bs⟩ (fun _ => none)) :=
    hc.max.1.tmemPairResult.snoc_last fun pc grp dst n hget _ _ _ _ =>
      (hlast pc grp dst n hget).elim
  exact .inl (Step.plain_counted_extension hc.max.1 hp.1 (.inl hne) hrel hrun hl (o := some u)
    (e := ⟨t1.pc, .wr a bs⟩) ⟨_, hout, rfl, rfl⟩ hr (by simp [Kind.isTma, hr])
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) rfl
    hres (hc.wf.snoc hc.max.1 rfl rfl))

end

end PTX.Kernels.FlashKdaFwd.Proof.Progress

end

public section

/-!
# Progress at an mbarrier wait, under `WfStepE`

A poll event preserves the execution constraints captured by `WfStepE`. The proof builds
a successful or failed poll with `WfStepE.snocObject`.

* `mbar_wait_stepsE` (`Descent.mbar_wait_steps_inOrder`): a released pending thread whose next
  event polls a barrier performs the successful poll when the barrier is ready; otherwise the
  failed poll is appended, the execution stays maximal, and the caller names an open obligation
  of smaller rank there.
* `mbar_at_stepsE` (`Sched.mbar_at_steps`): the same with the ranks of a time table.
* `wait_site_stepsE` (`Sched.wait_site_steps`): the same from the shape of the events the
  thread's machine state fires and a blocker in the execution itself.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Progress

open PTX PTX.Descent PTX.V5.Progress MBarrier AsyncCopy

noncomputable section

variable {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0} {X : Execution}
  {sel : Nat → Bool}

section
variable {ι : Sort _} {Obl : Execution → ι → Prop} {rank : Execution → ι → Nat} {o : ι}

/-- **A pending thread at an mbarrier wait steps.** -/
theorem mbar_wait_stepsE (hA : WfStepE sel L K mem0 A) (hub : ¬ HasUb X)
    (hmax : Maximal L K A mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g)
    (hrel : Step.Released L X g) (hne : X.tr g ≠ []) {m : Loc} {pcw par : Nat}
    {Q : MbarScope → Prop}
    (hpoll : ∀ t, Run K A L g {} (X.tr g) (some t) → ∀ ok : Bool, ∃ t1 u sc,
      Relation.ReflTransGen (Tau K A L g) t t1 ∧
      EStep K A L g t1 ⟨pcw, .wait m par ok true sc⟩ (some u) ∧ (ok = false → Q sc))
    {before : State} (hstate : stateBefore (X.objects m) (X.objects m).length = some before)
    (hblk : ∀ sc, Q sc → before.phase % 2 = par % 2 →
      Maximal L K A mem0 (Step.failedPoll X g pcw par m true sc before) →
      ∃ o', Obl (Step.failedPoll X g pcw par m true sc before) o' ∧
        rank (Step.failedPoll X g pcw par m true sc before) o' < rank X o) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  have hX := hmax.1
  have hg := hp.1
  obtain ⟨t, hrun⟩ := V5.Frame.run_some hX hub hp
  have hasm : ∀ (ok : Bool) {sc' : MbarScope}, ∀ a ∈ A, ∀ {rec : Record Ref},
      rec.id = .thread (g, (X.tr g).length) →
      a.wf L mem0 (X.snocObject g ⟨pcw, .wait m par ok true sc'⟩ (fun _ => none) m rec) :=
    fun _ _ a ha _ _ => hA.snocObject hX rfl rfl a ha
  by_cases hready : before.phase % 2 ≠ par % 2
  · obtain ⟨t1, u, sc, hl, he, -⟩ := hpoll t hrun true
    exact .inl (Step.poll_counted_extension hX hg hne hrel (hasm true) hrun hl he
      hstate hready)
  · push Not at hready
    obtain ⟨t1, u, sc, hl, he, hq⟩ := hpoll t hrun false
    have hYmax := Step.failed_poll_maximal hmax hg hne hrel (hasm false) hrun hl he hstate
    obtain ⟨o', hobl, hlt⟩ := hblk sc (hq rfl) hready hYmax
    exact .inr ⟨_, o', hYmax, hobl, hlt⟩

end

/-- A failed wait is blocked by an asynchronous operation or an earlier pending thread. -/
@[expose]
def PollBlocker (M : Timed .inline K A L) (X : Execution) (g : Nat) : Prop :=
  (∃ o, V5.Progress.AsyncObl o ∧ Descent.Obl L X o) ∨
    ∃ h, V5.Frame.Pending L X h ∧ threadTime M X h < threadTime M X g

variable {M : Timed .inline K A L}

/-- **A released thread at an mbarrier wait steps**, when its blockers are earlier than its
time. -/
theorem mbar_at_stepsE (hA : WfStepE sel L K mem0 A) (hub : ¬ HasUb X)
    (hmax : Maximal L K A mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g)
    (hrel : Step.Released L X g) (hne : X.tr g ≠ []) {b : Nat} (h : MbarAt M mem0 X g b)
    (hb : b < threadTime M X g) (h2 : 2 ≤ threadTime M X g) : Steps M mem0 X (.thread g) := by
  obtain ⟨m, pcw, par, Q, before, hpoll, hstate, hB⟩ := h
  refine mbar_wait_stepsE hA hub hmax hp hrel hne hpoll hstate ?_
  intro sc hq hpar hY
  rw [rank_released hrel]
  exact (hB sc hq hpar hY).rank_lt hb h2

/-- The poll instructions for which the schedule owes a released-thread progress proof. -/
@[expose]
def isAcquiringWait : Op → Bool
  | .mbarWait _ _ _ _ acquire _ => acquire
  | _ => false

/-- **Progress at a wait, from the shapes of the state and the facts of a poll event.** A
released pending thread whose next instruction is an acquiring `mbarrier.try_wait` steps, given
the shape of the events its state fires (`P`), a state of every barrier such a shape polls, and
a blocker whenever that state has the poll's parity. -/
theorem wait_site_stepsE (hA : WfStepE sel L K mem0 A)
    (hmax : Maximal L K A mem0 X) (hub : ¬ HasUb X) (hC : ∀ g < L.threads, (M.code g).Sound)
    {g : Nat} (hp : V5.Frame.Pending L X g) {d : (M.code g).D}
    (hσ : V5.Frame.stateAt M.code X g (X.tr g).length = some (some d)) (hne : X.tr g ≠ [])
    (hrel : Step.Released L X g)
    (hk : ∀ ins, K.code[(M.code g).pc d]? = some ins → isAcquiringWait ins.op = true)
    {P : Event → Prop}
    (hS : ∀ {t : TState} {ins : Instr} {e : Event} {o : Option TState}, (M.code g).AtD d t →
      (M.code g).inv d → K.code[(M.code g).pc d]? = some ins →
      Fires ((M.code g).pc d) (eventTmpl A L g t ins.op) e o → P e)
    (hfin : ∀ l q ok sc, P ⟨(M.code g).pc d, .wait l q ok true sc⟩ →
      ∃ before, stateBefore (X.objects l) (X.objects l).length = some before)
    (hblk : ∀ l q sc before, P ⟨(M.code g).pc d, .wait l q false true sc⟩ →
      stateBefore (X.objects l) (X.objects l).length = some before →
      (∃ Y, Consistent L K A mem0 Y ∧ (Y.tr g).take (X.tr g).length = X.tr g ∧
        Y.get (g, (X.tr g).length) = some ⟨(M.code g).pc d, .wait l q false true sc⟩) →
      before.phase % 2 = q % 2 → PollBlocker M X g)
    (h2 : 2 ≤ M.time g d) : Steps M mem0 X (.thread g) := by
  have hX := hmax.1
  obtain ⟨t, hrun⟩ := V5.Frame.run_some hX hub hp
  obtain ⟨t1, ins, hl, hat, hinv, hins, hout⟩ := V5.Frame.end_at hC hp.1 hrun hσ (.inl rfl)
  have hop := hk ins hins
  obtain ⟨gd, op⟩ := ins
  cases op <;> simp [isAcquiringWait] at hop
  rename_i pr b off par acq sc0
  subst hop
  have hpc : t1.pc = (M.code g).pc d := (M.code g).atD_pc hat
  let tmpl := eventTmpl A L g t1 (.mbarWait pr b off par true sc0)
  have hshape : (∃ f, tmpl = .ub f) ∨ ∃ l q k sc, tmpl = .wait l q k true sc := by
    dsimp only [tmpl, eventTmpl, tmaTmpl, bind, Except.bind, pure, Except.pure]
    cases mbarLoc L g t1 b off with
    | error f => exact .inl ⟨f, by simp [ofExec, widenMbarScope]⟩
    | ok loc =>
      cases readBits L g t1 32 par with
      | error f => exact .inl ⟨f, by simp [ofExec, widenMbarScope]⟩
      | ok parity =>
        right
        cases sc0 <;> simp only [ofExec, widenMbarScope] <;> split_ifs <;> exact ⟨_, _, _, _, rfl⟩
  rcases hshape with ⟨f, hf⟩ | ⟨l, q, k, sc, htm⟩
  · change eventTmpl A L g t1 (.mbarWait pr b off par true sc0) = .ub f at hf
    rw [hf] at hout
    exact ub_stepsE hA hX hp.1 (.inl hne) hrel hrun hl hout
  change eventTmpl A L g t1 (.mbarWait pr b off par true sc0) = .wait l q k true sc at htm
  have hfire : ∀ ok, Fires ((M.code g).pc d) (eventTmpl A L g t1 (.mbarWait pr b off par true sc0))
      ⟨(M.code g).pc d, .wait l q ok true sc⟩ (some (k ok)) := fun ok => by
    rw [htm]; exact ⟨ok, rfl, rfl⟩
  have hP : ∀ ok, P ⟨(M.code g).pc d, .wait l q ok true sc⟩ := fun ok => hS hat hinv hins (hfire ok)
  obtain ⟨before, hst⟩ := hfin l q true sc (hP true)
  have htime : threadTime M X g = M.time g d := threadTime_of hσ
  refine mbar_at_stepsE (b := threadTime M X g - 1) hA hub hmax hp hrel hne
    ⟨l, (M.code g).pc d, q, fun s => s = sc, before, fun t' hr' ok => ?_, hst, ?_⟩ (by omega)
    (by omega)
  · obtain rfl : t' = t := Option.some.inj (V5.Core.run_det hr' hrun)
    exact ⟨t1, k ok, sc, hl, ⟨_, hout, by rw [hpc]; exact hfire ok⟩, fun _ => rfl⟩
  · rintro s rfl hpar hY
    have hblocked := hblk l q s before (hP false) hst ⟨_, hY.1, ?_, ?_⟩ hpar
    · rcases hblocked with ⟨o, ho, hobl⟩ | ⟨h, hp, hlt⟩
      · exact .inl ⟨o, ho, V5.Progress.obl_failedPoll ho hobl⟩
      · have hne : h ≠ g := fun he => by subst h; omega
        have htr : (Step.failedPoll X g ((M.code g).pc d) q l true s before).tr h =
            X.tr h := by
          simp only [Step.failedPoll_tr, hne, ↓reduceIte]
        refine .inr ⟨h, ⟨hp.1, ?_, ?_⟩, ?_⟩
        · rintro ⟨hi, hx⟩
          exact hp.2.1 ⟨by rw [← htr]; exact hi, hx⟩
        · rw [htr]
          exact hp.2.2
        · rw [threadTime_congr htr]
          omega
    · simp [Step.failedPoll, Execution.snocObject, Execution.appendObject, Execution.snoc]
    · simp [Step.failedPoll, Execution.snocObject, Execution.appendObject, Execution.snoc,
        Execution.get]

end

end PTX.Kernels.FlashKdaFwd.Proof.Progress

end

end

section

public section

/-!
# Progress at a blocked `bar.sync`, under a same-trace premise

Kernel-independent restatements of `Sched.bar_sync_steps` (`Lemmas/Kernel/Progress/Bar.lean`)
and `Sched.barGroup_sync_steps` (`Lemmas/Kernel/Progress/BarGroup.lean`). The originals take
`Assumption.WfStep`; they use it only to append records to a CTA barrier's history, an extension
with the same thread events. Here the premise is `WfSameTr` (`Wf.lean`), and the release of the
thread is the library's `NamedBar.sync_release_of_wf`, which asks exactly for the constraints of
such extensions (`Assumption.WfCtaHistory`).

A pending thread whose last event is a `bar.sync` whose generation is not done steps: a
participant lane that has made no more events on the barrier than the thread had made before
its arrival is a pending thread at an earlier time; otherwise every participant has arrived and
an execution with the same thread events releases the thread, in which it ranks one lower.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Progress

open PTX PTX.V5.Progress

noncomputable section

variable {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0} {M : Timed .inline K A L}
  {X : Execution}

/-- **Progress at a `bar.sync` whose generation is not done**, given the barrier's group and
the lag of a participant that has not made its arrival of the thread's ordinal. -/
theorem bar_sync_stepsE (hwf : WfSameTr L K mem0 A)
    (hfault : ∀ Y, Consistent L K A mem0 Y → ¬ CtaBarFault L Y) (hmax : Maximal L K A mem0 X)
    {g : Nat} (hp : V5.Frame.Pending L X g) (hnr : ¬ Step.Released L X g) {id pc : Nat}
    {cnt : Option Nat} (hlen : 0 < (X.tr g).length)
    (hlast : X.IsBarrier (g, (X.tr g).length - 1) id cnt pc)
    {p : Finset Nat} (hG : NamedBar.Shape L cnt p id) (hS : NamedBar.Sources L X cnt p id)
    (hlag : ∀ y, y < L.block → y / 32 ∈ p →
      (X.tr (g / L.block * L.block + y)).countP (Execution.isBarId id) ≤
        ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId id) →
      (∀ k pc, X.get (g / L.block * L.block + y, k) ≠ some ⟨pc, .exit⟩) ∧
        threadTime M X (g / L.block * L.block + y) < threadTime M X g) :
    Steps M mem0 X (.thread g) := by
  have hX := hmax.1
  have hg := hp.1
  have hne : X.tr g ≠ [] := List.ne_nil_of_length_pos hlen
  have hb : 0 < L.block := NamedBar.block_pos_of_thread_lt hg
  have hc := NamedBar.cta_lt hg
  by_cases hA : ∃ y, y < L.block ∧ y / 32 ∈ p ∧
      (X.tr (g / L.block * L.block + y)).countP (Execution.isBarId id) ≤
        ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId id)
  · obtain ⟨y, hy, hyp, hle⟩ := hA
    have hyt := NamedBar.cta_thread_lt hc hy
    have hdiv := (NamedBar.lane_cta (c := g / L.block) hb hy).1
    obtain ⟨hnx, hlt⟩ := hlag y hy hyp hle
    exact earlier_steps hmax hnr (pending_of_noExit hX hg hne hyt (by rw [hdiv]) hnx) hlt
  · push Not at hA
    obtain ⟨Y, hY, htr, hrel⟩ := NamedBar.sync_release_of_wf hmax hwf.ctaHistory hfault hG hS hg
      hlast (fun y hy hyp => by
        obtain ⟨j, ev, hj, hq, hjo⟩ :=
          NamedBar.exists_ordinal (Execution.isBarId id) _ (hA y hy hyp)
        obtain ⟨pcj, cntj, mj, rfl⟩ := NamedBar.isBarId_form hq
        have hget : X.get (g / L.block * L.block + y, j) = some ⟨pcj, .bar id cntj mj⟩ := hj
        have hcj := (hS (_, j) pcj cntj ⟨mj, hget⟩ (NamedBar.cta_thread_lt hc hy)).2
        subst hcj
        exact ⟨j, pcj, mj, hget, hjo⟩)
    exact same_trace_steps hp hne hnr hY htr hrel

/-- **Progress at a blocked `bar.sync` of a barrier with a participant group.** -/
theorem barGroup_sync_stepsE (hwf : WfSameTr L K mem0 A)
    (hC : ∀ g < L.threads, (M.code g).Sound) (hs : SafeGoal K A L mem0)
    {G : Nat → Nat → Prop}
    (hgroup : ∀ {g i pc id : Nat} {cnt : Option Nat} {m : BarMode}, g < L.threads →
      X.get (g, i) = some ⟨pc, .bar id cnt m⟩ →
      ∃ p : Finset Nat, NamedBar.Shape L cnt p id ∧ NamedBar.Sources L X cnt p id ∧
        ∀ w ∈ p, G id w)
    (hafter : ∀ {g j pc id : Nat} {cnt : Option Nat} {m : BarMode} {d : (M.code g).D},
      g < L.threads → X.get (g, j) = some ⟨pc, .bar id cnt m⟩ →
      V5.Frame.stateAt M.code X g j = some (some d) →
      (∃ d', V5.Frame.stateAt M.code X g (j + 1) = some (some d') ∧ M.time g d < M.time g d') ∨
        V5.Frame.stateAt M.code X g (j + 1) = none)
    (hlag_sync : ∀ {g y j pc id : Nat} {cnt : Option Nat} {d : (M.code g).D},
      g < L.threads → y < L.threads → y / L.block = g / L.block → G id (y % L.block / 32) →
      X.get (g, j) = some ⟨pc, .bar id cnt .sync⟩ → V5.Frame.stateAt M.code X g j = some (some d) →
      (X.tr y).countP (Execution.isBarId id) ≤ ((X.tr g).take j).countP (Execution.isBarId id) →
        (∀ k pc', X.get (y, k) ≠ some ⟨pc', .exit⟩) ∧ threadTime M X y ≤ M.time g d)
    (htr : V5.Frame.Tracked M.code X) (hmax : Maximal L K A mem0 X) {g : Nat}
    (hp : V5.Frame.Pending L X g) (hnr : ¬ Step.Released L X g) (hw : BarWait L X g) :
    Steps M mem0 X (.thread g) := by
  have hX := hmax.1
  obtain ⟨id, cnt, pc, hlen, hlast, -⟩ := hw
  have hg := hp.1
  have hb : 0 < L.block := NamedBar.block_pos_of_thread_lt hg
  obtain ⟨p, hG, hS, hpg⟩ := hgroup hg hlast
  obtain ⟨db, hdb⟩ := V5.Frame.state_of_noUb hC hX htr (safe_noUb (hs.2 X hX)) hlast
  have hgt : M.time g db < threadTime M X g := by
    have hstep := hafter hg hlast hdb
    rw [Nat.sub_add_cancel hlen] at hstep
    rcases hstep with ⟨d', hd', hlt⟩ | hstop
    · rw [threadTime_of hd']
      exact hlt
    · rw [threadTime_stop hdb hstop]
      omega
  have hfault (Y : Execution) (hY : Consistent L K A mem0 Y) : ¬ CtaBarFault L Y :=
    fun hf => hs.2 Y hY (by unfold Unsafe; simp [hf])
  refine bar_sync_stepsE hwf hfault hmax hp hnr hlen hlast
    hG hS fun y hy hyp hle => ?_
  obtain ⟨hdiv, hmod⟩ := NamedBar.lane_cta (c := g / L.block) hb hy
  obtain ⟨hnx, hlt⟩ := hlag_sync hg (NamedBar.cta_thread_lt (NamedBar.cta_lt hg) hy) hdiv
    (by rw [hmod]; exact hpg _ hyp) hlast hdb hle
  exact ⟨hnx, by omega⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Progress

end

public section

/-! # Warp collectives when an assumption constrains elections

Kernel-independent proof tools (candidates for `Lemmas/Kernel/Progress/`). They are the
library's progress template for a shuffle or an election, restated for a kernel one of whose
assumptions constrains the leader an election returns.

Why the library's own templates do not fit such a kernel. `Sched.warpColl_steps` and
`Sched.warpColl_steps_rel` ask that the assumptions' execution constraints (`Assumption.wf`)
survive the append of *any* events that read no memory (`happ`). An assumption "every full-mask
election elects lane 0" does not survive the append of an election with another leader, so that
premise is false for it. And `Sched.coll_batch` takes the leader of a first election from
`Step.exists_leader`, which picks the lane of the pending thread, not the lane the assumption
demands.

What is here instead.

* `QuietFor lead k`: the event kind `k` reads no memory, and if it is an election its leader is
  `lead`. These are the events the constraint of such an assumption survives.
* `coll_batch_lead`: the lanes of a warp, all released and all at one shuffle or one election,
  perform one instance; an election elects `lead`. It calls the per-kind extension lemmas
  (`Step.shfl_counted_extension_with_assumptions`, `Step.elect_counted_extension`), which ask
  for the assumptions' constraints of the one extension they build.
* `CollLead`, `warpColl_steps_lead`: the progress step of a released pending thread at a warp
  collective (the counterpart of `Sched.warpColl_steps_rel`).
* `quietFor_matrixBatch`: the matrix events of a warp matrix instance are quiet. The library's
  template for them, `Sched.matrix_steps`, asks for the constraints of one matrix instance
  only, so it applies as it is.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Progress

open PTX PTX.V5.Progress PTX.Step

noncomputable section

variable {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0} {M : Timed .inline K A L}
  {X : Execution} {κ : Type}

/-- **The facts of a kernel's warp collectives**, with the lanes' release as a premise. -/
structure WarpCollRel (mem0 : Mem0) (M : Timed .inline K A L) (X : Execution) (key : Nat → κ)
    (AtColl : ∀ g, (M.code g).D → Prop) : Prop where
  /-- The static part of a lane's `n`-th warp collective and the position of its next one are a
  function of the warp and `n`; every mask names the whole warp. -/
  shape : ∃ F : κ → Nat → Nat × CollShape,
    (∀ c n, (F c n).2.Full) ∧
    (∀ {g k : Nat} {e : Event} {d : (M.code g).D}, g < L.threads →
      V5.Frame.stateAt M.code X g k = some (some d) → X.get (g, k) = some e →
      isWarpColl e = true →
      kindShape e.kind = some (F (key g) (((X.tr g).take k).countP isWarpColl)).2) ∧
    (∀ {g : Nat} {d : (M.code g).D} {t : TState} {m : Tmpl}, g < L.threads →
      V5.Frame.stateAt M.code X g (X.tr g).length = some (some d) → AtColl g d →
      (M.code g).AtD d t → (M.code g).inv d → out K A L g t = .ev m → (∃ f, m = .ub f) ∨
        (t.pc = (F (key g) ((X.tr g).countP isWarpColl)).1 ∧
          tmplShape m = some (F (key g) ((X.tr g).countP isWarpColl)).2))
  /-- Two lanes of a warp at one of its collectives, the one released: the other is released, or
  the execution has an extension (a lane's last event may block and wait for a record, for example
  an arrival at a named barrier whose warp is complete). -/
  released : ∀ {g h : Nat} {d : (M.code g).D} {d' : (M.code h).D}, g < L.threads →
    SameWarp L g h → V5.Frame.stateAt M.code X g (X.tr g).length = some (some d) → AtColl g d →
    V5.Frame.stateAt M.code X h (X.tr h).length = some (some d') → AtColl h d' →
    (X.tr h).countP isWarpColl = (X.tr g).countP isWarpColl → Step.Released L X g →
    Step.Released L X h ∨ ∃ Y, Consistent L K A mem0 Y ∧ X.le Y ∧ X.size L < Y.size L
  /-- A lane exits after a number of warp collectives fixed by its warp, more than a lane at a
  warp collective has made. -/
  exit : ∃ T : κ → Nat,
    (∀ {g : Nat} {d : (M.code g).D}, g < L.threads →
      V5.Frame.stateAt M.code X g (X.tr g).length = some (some d) → AtColl g d →
      (X.tr g).countP isWarpColl < T (key g)) ∧
    (∀ {g k pc : Nat} {d : (M.code g).D}, g < L.threads →
      V5.Frame.stateAt M.code X g k = some (some d) → X.get (g, k) = some ⟨pc, .exit⟩ →
      T (key g) ≤ ((X.tr g).take k).countP isWarpColl)
  /-- A pending lane whose machine stopped is released. -/
  dead : ∀ {h : Nat}, V5.Frame.Pending L X h →
    V5.Frame.stateAt M.code X h (X.tr h).length = none → Step.Released L X h
  /-- A lane of the warp of a thread at its `n`-th warp collective that has made at most `n` of
  them and is not at its `n`-th is earlier. -/
  lag : ∀ {g h : Nat} {d : (M.code g).D}, g < L.threads → h < L.threads → SameWarp L g h →
    V5.Frame.stateAt M.code X g (X.tr g).length = some (some d) → AtColl g d →
    (X.tr h).countP isWarpColl ≤ (X.tr g).countP isWarpColl →
    ¬ ((X.tr h).countP isWarpColl = (X.tr g).countP isWarpColl ∧
      ∃ d', V5.Frame.stateAt M.code X h (X.tr h).length = some (some d') ∧ AtColl h d') →
    V5.Frame.stateAt M.code X h (X.tr h).length ≠ none →
    threadTime M X h < M.time g d

variable {key : Nat → κ} {AtColl : ∀ g, (M.code g).D → Prop}

/-- **A lane of the warp of a lane at a warp collective has not exited** when it has made at most
as many warp collectives. -/
theorem WarpCollRel.lane_noExit (hw : WarpCollRel mem0 M X key AtColl)
    (hkey : ∀ {g h : Nat}, SameWarp L g h → key g = key h) (hX : Consistent L K A mem0 X)
    (hsound : ∀ g < L.threads, (M.code g).Sound) (htr : V5.Frame.Tracked M.code X)
    (hub : ¬ HasUb X) (hcl : ∀ h, ¬ ClcCanceled L X h) {g h : Nat} {d : (M.code g).D}
    (hg : g < L.threads) (hs : SameWarp L g h)
    (hσ : V5.Frame.stateAt M.code X g (X.tr g).length = some (some d)) (hk : AtColl g d)
    (hle : (X.tr h).countP isWarpColl ≤ (X.tr g).countP isWarpColl) :
    V5.Frame.Pending L X h := by
  obtain ⟨T, hT1, hT2⟩ := hw.exit
  refine ⟨hs.1.2.1, hcl h, fun pc hl => ?_⟩
  have hex := exit_get hl
  obtain ⟨dx, hdx⟩ := V5.Frame.state_of_noUb hsound hX htr hub hex
  have h1 := hT1 hg hσ hk
  have h2 := hT2 hs.1.2.1 hdx hex
  have h3 := (List.take_sublist ((X.tr h).length - 1) (X.tr h)).countP_le (p := isWarpColl)
  rw [← hkey hs] at h2
  omega

section

/-- The lanes of `g`'s warp reach, by local steps, matrix templates of operation `op` at `pc`. -/
abbrev MatrixLanesAt (K : Kernel) (A : List Assumption) (L : Launch) (X : Execution)
    (g pc : Nat) (op : MatrixOp) : Prop :=
  ∀ h, SameWarp L g h → ∃ t t1 own k, Run K A L h {} (X.tr h) (some t) ∧
    Relation.ReflTransGen (Tau K A L h) t t1 ∧ out K A L h t1 = .ev (.matrix op own k) ∧
    t1.pc = pc

/-- **The warp performs one instance of the matrix instruction**: a counted extension. The
assumptions keep their constraints when the matrix events of an instance are appended to the
warp (`hasm`). The premise is about these events only, not about every event that reads no
memory, so that a kernel whose assumptions constrain other events of that class (for example the
leader an election returns) can prove it. -/
theorem matrix_batch (hX : Consistent L K A mem0 X) (hb : L.block % 32 = 0) {g pc : Nat}
    {op : MatrixOp} (hg : g < L.threads) (hop : op.LaneClosed)
    (hl : MatrixLanesAt K A L X g pc op)
    (hst : ∀ h, SameWarp L g h → X.tr h ≠ [] ∨ Step.Launched L X h)
    (hasm : ∀ (parts recv : Nat → List (Option Byte)), ∀ a ∈ A, a.wf L mem0
      (X.appendLanes (Step.warpThreads L g) (Step.matrixBatch L pc op parts recv)))
    (hrels : ∀ h, SameWarp L g h → Step.Released L X h) :
    ∃ Y, Consistent L K A mem0 Y ∧ X.le Y ∧ X.size L < Y.size L := by
  have hex : ∀ h, ∃ own : List (Option Byte), SameWarp L g h → ∃ t t1 k,
      Run K A L h {} (X.tr h) (some t) ∧ Relation.ReflTransGen (Tau K A L h) t t1 ∧
      out K A L h t1 = .ev (.matrix op own k) ∧ t1.pc = pc := by
    intro h
    by_cases hs : SameWarp L g h
    · obtain ⟨t, t1, own, k, hr, hτ, hout, hpc⟩ := hl h hs
      exact ⟨own, fun _ => ⟨t, t1, k, hr, hτ, hout, hpc⟩⟩
    · exact ⟨[], fun h' => (hs h').elim⟩
  choose own hown using hex
  refine Step.matrix_counted_extension_with_assumptions hX hb (pc := pc) hop own hg hst hrels
    (fun h hs recv => ?_) (fun recv _ => hasm _ recv)
  obtain ⟨t, t1, k, hr, hτ, hout, hpc⟩ := hown h hs
  exact ⟨t, t1, _, hr, hτ, hpc ▸ Step.estep_matrix hout recv⟩

/-- **The facts of a kernel's warp-level matrix instructions**, for the states classified as at
a matrix event (`AtMatrix`), with the lanes' warp key `key`. The counterpart of
`Sched.WarpCollFacts`; the ordinals count the thread's matrix events (`isMatrix`). -/
structure MatrixFacts (M : Timed .inline K A L) (X : Execution) (key : Nat → κ)
    (AtMatrix : ∀ g, (M.code g).D → Prop) : Prop where
  /-- The position and the operation of a lane's `n`-th matrix event are a function of the warp
  and `n`, and the operation's results read the 32 lanes only (`MatrixOp.LaneClosed`: every
  supported form but an MMA with sparsity metadata; decidable for a given operation). A lane at
  the event fires that matrix template, or reaches undefined behaviour. -/
  shape : ∃ F : κ → Nat → Nat × MatrixOp,
    (∀ c n, (F c n).2.LaneClosed) ∧
    (∀ {g : Nat} {d : (M.code g).D} {t : TState} {m : Tmpl}, g < L.threads →
      V5.Frame.stateAt M.code X g (X.tr g).length = some (some d) → AtMatrix g d →
      (M.code g).AtD d t → out K A L g t = .ev m → (∃ f, m = .ub f) ∨
        (t.pc = (F (key g) ((X.tr g).countP isMatrix)).1 ∧
          ∃ own k, m = .matrix (F (key g) ((X.tr g).countP isMatrix)).2 own k))
  /-- A lane's last event before a matrix site does not block it. -/
  last : ∀ {g : Nat} {d : (M.code g).D}, g < L.threads →
    V5.Frame.stateAt M.code X g (X.tr g).length = some (some d) → AtMatrix g d →
    ∀ q, X.get (g, (X.tr g).length - 1) = some q → Unblocking q.kind
  /-- A lane exits after a number of matrix events fixed by its warp, more than a lane at a
  matrix event has made. -/
  exit : ∃ T : κ → Nat,
    (∀ {g : Nat} {d : (M.code g).D}, g < L.threads →
      V5.Frame.stateAt M.code X g (X.tr g).length = some (some d) → AtMatrix g d →
      (X.tr g).countP isMatrix < T (key g)) ∧
    (∀ {g k pc : Nat} {d : (M.code g).D}, g < L.threads →
      V5.Frame.stateAt M.code X g k = some (some d) → X.get (g, k) = some ⟨pc, .exit⟩ →
      T (key g) ≤ ((X.tr g).take k).countP isMatrix)
  /-- A lane of the warp of a thread at its `n`-th matrix event that has made at most `n` of
  them and is not at its `n`-th is earlier. -/
  lag : ∀ {g h : Nat} {d : (M.code g).D}, g < L.threads → h < L.threads → SameWarp L g h →
    V5.Frame.stateAt M.code X g (X.tr g).length = some (some d) → AtMatrix g d →
    (X.tr h).countP isMatrix ≤ (X.tr g).countP isMatrix →
    ¬ ((X.tr h).countP isMatrix = (X.tr g).countP isMatrix ∧
      ∃ d', V5.Frame.stateAt M.code X h (X.tr h).length = some (some d') ∧ AtMatrix h d') →
    threadTime M X h < M.time g d

variable {key : Nat → κ} {AtMatrix : ∀ g, (M.code g).D → Prop}

private theorem MatrixFacts.lane_released (hw : MatrixFacts M X key AtMatrix)
    {h : Nat} (hh : h < L.threads) {d : (M.code h).D}
    (hσ : V5.Frame.stateAt M.code X h (X.tr h).length = some (some d))
    (hk : AtMatrix h d) : Step.Released L X h := by
  by_cases hnil : X.tr h = []
  · exact released_nil hnil
  have hlen := List.length_pos_of_ne_nil hnil
  obtain ⟨e, he⟩ : ∃ e, X.get (h, (X.tr h).length - 1) = some e :=
    ⟨_, List.getElem?_eq_getElem (show (X.tr h).length - 1 < (X.tr h).length by omega)⟩
  exact released_of_unblocking he (hw.last hh hσ hk e he)

/-- **A lane of the warp of a lane at a matrix event has not exited** when it has made at most
as many matrix events. -/
theorem MatrixFacts.lane_noExit (hw : MatrixFacts M X key AtMatrix)
    (hkey : ∀ {g h : Nat}, SameWarp L g h → key g = key h) (hX : Consistent L K A mem0 X)
    (hsound : ∀ g < L.threads, (M.code g).Sound) (htr : V5.Frame.Tracked M.code X)
    (hub : ¬ HasUb X) (hcl : ∀ h, ¬ ClcCanceled L X h) {g h : Nat} {d : (M.code g).D}
    (hg : g < L.threads) (hs : SameWarp L g h)
    (hσ : V5.Frame.stateAt M.code X g (X.tr g).length = some (some d)) (hk : AtMatrix g d)
    (hle : (X.tr h).countP isMatrix ≤ (X.tr g).countP isMatrix) :
    V5.Frame.Pending L X h := by
  obtain ⟨T, hT1, hT2⟩ := hw.exit
  refine ⟨hs.1.2.1, hcl h, fun pc hl => ?_⟩
  have hex := exit_get hl
  obtain ⟨dx, hdx⟩ := V5.Frame.state_of_noUb hsound hX htr hub hex
  have h1 := hT1 hg hσ hk
  have h2 := hT2 hs.1.2.1 hdx hex
  have h3 := (List.take_sublist ((X.tr h).length - 1) (X.tr h)).countP_le (p := isMatrix)
  rw [← hkey hs] at h2
  omega

/-- **Progress at a warp-level matrix instruction.** A released pending thread whose state at
its trace's end is at a matrix event steps: the execution has a counted consistent extension (the
warp's instance, or the undefined behaviour of a lane), or a lane of its warp is a pending thread
of smaller rank. In a maximal execution only the second holds, so no warp stays with all its
lanes at one matrix instruction. -/
theorem matrix_steps (hkey : ∀ {g h : Nat}, SameWarp L g h → key g = key h)
    (hsound : ∀ g < L.threads, (M.code g).Sound) (hs : SafeGoal K A L mem0)
    (htr : V5.Frame.Tracked M.code X) (hw : MatrixFacts M X key AtMatrix)
    (hb : L.block % 32 = 0) (hlaunch : ∀ h, Step.Launched L X h)
    (hcl : ∀ h, ¬ ClcCanceled L X h)
    (happ : ∀ (g pc : Nat) (op : MatrixOp) (parts recv : Nat → List (Option Byte)), ∀ a ∈ A,
      a.wf L mem0 (X.appendLanes (Step.warpThreads L g) (Step.matrixBatch L pc op parts recv)))
    (hubx : ∀ {h : Nat} {t t1 : TState} {f : Fault}, h < L.threads → Step.Released L X h →
      Run K A L h {} (X.tr h) (some t) → Relation.ReflTransGen (Tau K A L h) t t1 →
      out K A L h t1 = .ev (.ub f) → ∃ Y, Consistent L K A mem0 Y ∧ X.le Y ∧ X.size L < Y.size L)
    (hmax : Maximal L K A mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g) {d : (M.code g).D}
    (hσ : V5.Frame.stateAt M.code X g (X.tr g).length = some (some d)) (hk : AtMatrix g d)
    (hrel : Step.Released L X g) : Steps M mem0 X (.thread g) := by
  have hX := hmax.1
  have hg := hp.1
  have hub := safe_noUb (hs.2 X hX)
  obtain ⟨tg, hrg⟩ := V5.Frame.run_some hX hub hp
  have hle : ∀ h, SameWarp L g h → (X.tr h).countP isMatrix ≤ (X.tr g).countP isMatrix :=
    fun h hsw => Step.matrix_count_le hX hsw fun _ _ => hrg.no_exit
  obtain ⟨F, hclosed, hshape⟩ := hw.shape
  by_cases hall : ∀ h, SameWarp L g h →
      (X.tr h).countP isMatrix = (X.tr g).countP isMatrix ∧
      ∃ dh, V5.Frame.stateAt M.code X h (X.tr h).length = some (some dh) ∧ AtMatrix h dh
  · -- every lane at the matrix event
    have hrels : ∀ h, SameWarp L g h → Step.Released L X h := fun h hsw => by
      obtain ⟨_, dh, hσh, hkh⟩ := hall h hsw
      exact hw.lane_released hsw.1.2.1 hσh hkh
    have hfire : ∀ h, SameWarp L g h → ∃ t t1 m, Run K A L h {} (X.tr h) (some t) ∧
        Relation.ReflTransGen (Tau K A L h) t t1 ∧ out K A L h t1 = .ev m ∧
        ((∃ f, m = .ub f) ∨ (t1.pc = (F (key g) ((X.tr g).countP isMatrix)).1 ∧
          ∃ own k, m = .matrix (F (key g) ((X.tr g).countP isMatrix)).2 own k)) := by
      intro h hsw
      obtain ⟨hn, dh, hσh, hkh⟩ := hall h hsw
      have hh := hsw.1.2.1
      obtain ⟨t, hr⟩ := V5.Frame.run_some hX hub
        (hw.lane_noExit hkey hX hsound htr hub hcl hg hsw hσ hk (hle h hsw))
      obtain ⟨t1, ins, hτ, hat, -, -, hout⟩ := V5.Frame.end_at hsound hh hr hσh (.inl rfl)
      have hsh := hshape hh hσh hkh hat hout
      rw [hn, ← hkey hsw] at hsh
      exact ⟨t, t1, _, hr, hτ, hout, hsh⟩
    by_cases hubl : ∃ h, SameWarp L g h ∧ ∃ t t1 f, Run K A L h {} (X.tr h) (some t) ∧
        Relation.ReflTransGen (Tau K A L h) t t1 ∧ out K A L h t1 = .ev (.ub f)
    · obtain ⟨h, hsw, t, t1, f, hr, hτ, hout⟩ := hubl
      exact .inl (hubx hsw.1.2.1 (hrels h hsw) hr hτ hout)
    · push Not at hubl
      refine .inl (matrix_batch hX hb hg (pc := (F (key g) ((X.tr g).countP isMatrix)).1)
        (hclosed (key g) ((X.tr g).countP isMatrix)) (fun h hsw => ?_)
        (fun h _ => .inr (hlaunch h)) (happ g _ _) hrels)
      obtain ⟨t, t1, m, hr, hτ, hout, hm⟩ := hfire h hsw
      rcases hm with ⟨f, rfl⟩ | ⟨hpc, own, k, rfl⟩
      · exact (hubl h hsw t t1 f hr hτ hout).elim
      · exact ⟨t, t1, own, k, hr, hτ, hout, hpc⟩
  · -- a lane not at the matrix event is earlier
    push Not at hall
    obtain ⟨h, hsw, hnot⟩ := hall
    have hlag := hw.lag hg hsw.1.2.1 hsw hσ hk (hle h hsw) fun ⟨hn, dh, hσh, hkh⟩ =>
      hnot hn dh hσh hkh
    have hph := hw.lane_noExit hkey hX hsound htr hub hcl hg hsw hσ hk (hle h hsw)
    have htime : threadTime M X h < threadTime M X g := by
      rw [threadTime_of hσ]
      exact hlag
    refine .inr ⟨X, .thread h, hmax, hph, ?_⟩
    rw [rank_released hrel]
    exact rank_lt_of_time_lt htime

end

/-- The event kind reads no memory, and an election among such kinds elects `lead`. -/
@[expose]
def QuietFor (lead : Nat) (k : Kind) : Prop :=
  k.readsMem = false ∧ ∀ mask inst l, k = .elect mask inst l → l = lead

/-- A kind that reads no memory and is no election is quiet for every leader. -/
theorem QuietFor.of_not_elect {lead : Nat} {k : Kind} (hr : k.readsMem = false)
    (he : ∀ mask inst l, k ≠ .elect mask inst l) : QuietFor lead k :=
  ⟨hr, fun mask inst l h => (he mask inst l h).elim⟩

/-- **The warp performs one instance of a shuffle or of an election that elects `lead`**: a
counted extension. `lead` is a lane, and the leader of every earlier full-mask election of the
warp (`hdet`). The assumptions keep their constraints when events that are quiet for `lead` are
appended to the warp (`hasm`). -/
theorem coll_batch_lead (hX : Consistent L K A mem0 X) (hb : L.block % 32 = 0) {g pc lead : Nat}
    {s : CollShape} (hg : g < L.threads) (hfull : s.Full) (hse : s.tag ≤ 1)
    (hl : LanesAt K A L X g pc s)
    (hst : ∀ h, SameWarp L g h → X.tr h ≠ [] ∨ Step.Launched L X h)
    (hlead : electMember 4294967295 lead)
    (hdet : ∀ e pc' inst l, SameWarp L g e.1 → X.Elect e pc' 4294967295 inst l → l = lead)
    (hasm : ∀ ev : Nat → Event, (∀ x, QuietFor lead (ev x).kind) →
      ∀ a ∈ A, a.wf L mem0 (X.appendLanes (warpThreads L g) ev))
    (hrels : ∀ h, SameWarp L g h → Step.Released L X h) :
    ∃ Y, Consistent L K A mem0 Y ∧ X.le Y ∧ X.size L < Y.size L := by
  have hmem : ∀ h, electMember 4294967295 (laneOf L h) := fun h =>
    full_member (Nat.mod_lt _ (by decide))
  cases s with
  | shfl md b c =>
    have hex : ∀ h, ∃ a : Value, SameWarp L g h → ∃ t t1 k, Run K A L h {} (X.tr h)
        (some t) ∧ Relation.ReflTransGen (Tau K A L h) t t1 ∧
        out K A L h t1 = .ev (.shfl md a b c k) ∧ t1.pc = pc := by
      intro h
      obtain ⟨t, t1, m, -, -, -, -, hm⟩ := hl g ⟨⟨hg, hg, rfl⟩, rfl⟩
      obtain ⟨a0, -, -⟩ := tmplShape_shfl hm
      by_cases hs : SameWarp L g h
      · obtain ⟨t, t1, m, hr, hτ, hout, hpc, hm⟩ := hl h hs
        obtain ⟨a, k, rfl⟩ := tmplShape_shfl hm
        exact ⟨a, fun _ => ⟨t, t1, k, hr, hτ, hout, hpc⟩⟩
      · exact ⟨a0, fun h' => (hs h').elim⟩
    choose a ha using hex
    refine Step.shfl_counted_extension_with_assumptions hX hb (pc := pc) (m := md) a
      (fun _ => b) (fun _ => c) hg hst hrels (fun h hs recv ok => ?_)
      (hasm _ fun _ => ⟨rfl, fun _ _ _ h => by cases h⟩)
    obtain ⟨t, t1, k, hr, hτ, hout, hpc⟩ := ha h hs
    exact ⟨t, t1, _, hr, hτ, _, hout, recv, ok, by rw [hpc], rfl⟩
  | elect mask =>
    have hm : mask = 4294967295 := hfull
    subst hm
    refine Step.elect_counted_extension hX (pc := pc) hg
      (fun lane hl => Step.warp_full hb hg hl.1) (fun h _ => hmem h) hlead hdet hst hrels
      (fun h hs inst => ?_)
      (fun inst => hasm _ fun _ => ⟨rfl, fun _ _ _ h => by cases h; rfl⟩)
    obtain ⟨t, t1, m, hr, hτ, hout, hpc, hm⟩ := hl h hs
    obtain ⟨k, rfl⟩ := tmplShape_elect hm
    exact ⟨t, t1, _, hr, hτ, _, hout, inst, lead, by rw [hpc], rfl⟩
  | warpBar mask => simp [CollShape.tag] at hse
  | vote mask => simp [CollShape.tag] at hse

/-- **The facts of a kernel's warp collectives, all of them shuffles and elections.** The
library's facts with the lanes' release as a premise (`Sched.WarpCollRel`), and: a template
fired at a state classified as at a collective is a shuffle or an election (`kind`). -/
structure CollLead (mem0 : Mem0) (M : Timed .inline K A L) (X : Execution) (key : Nat → κ)
    (AtColl : ∀ g, (M.code g).D → Prop) : Prop where
  /-- Shapes in order, the lanes' release, the exit count and the lag of a lane behind. -/
  rel : WarpCollRel mem0 M X key AtColl
  /-- The template at a collective state is a shuffle (tag 0) or an election (tag 1). -/
  kind : ∀ {g : Nat} {d : (M.code g).D} {t : TState} {m : Tmpl} {s : CollShape},
    g < L.threads → V5.Frame.stateAt M.code X g (X.tr g).length = some (some d) → AtColl g d →
    (M.code g).AtD d t → (M.code g).inv d → out K A L g t = .ev m → tmplShape m = some s →
    s.tag ≤ 1

variable {key : Nat → κ} {AtColl : ∀ g, (M.code g).D → Prop}

/-- **Progress at a warp collective, with the elected lane fixed by an assumption.** A released
pending thread whose state at its trace's end is at a shuffle or an election steps: the
execution has a counted consistent extension (the warp's instance with leader `lead`, or the
undefined behaviour of a lane), or a lane of its warp is a pending thread of smaller rank. -/
theorem warpColl_steps_lead (hK : K.code.all (fun ins => !voteModeOp ins.op) = true)
    (hkey : ∀ {g h : Nat}, SameWarp L g h → key g = key h)
    (hsound : ∀ g < L.threads, (M.code g).Sound) (hs : SafeGoal K A L mem0)
    (htr : V5.Frame.Tracked M.code X) (hw : CollLead mem0 M X key AtColl)
    (hb : L.block % 32 = 0) (hlaunch : ∀ h, Step.Launched L X h)
    (hcl : ∀ h, ¬ ClcCanceled L X h) {lead : Nat} (hlead : electMember 4294967295 lead)
    (hdet : ∀ e pc inst l, X.Elect e pc 4294967295 inst l → l = lead)
    (happ : ∀ (g : Nat) (ev : Nat → Event), (∀ x, QuietFor lead (ev x).kind) →
      ∀ a ∈ A, a.wf L mem0 (X.appendLanes (warpThreads L g) ev))
    (hubx : ∀ {h : Nat} {t t1 : TState} {f : Fault}, h < L.threads → Step.Released L X h →
      Run K A L h {} (X.tr h) (some t) → Relation.ReflTransGen (Tau K A L h) t t1 →
      out K A L h t1 = .ev (.ub f) → ∃ Y, Consistent L K A mem0 Y ∧ X.le Y ∧ X.size L < Y.size L)
    (hmax : Maximal L K A mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g) {d : (M.code g).D}
    (hσ : V5.Frame.stateAt M.code X g (X.tr g).length = some (some d)) (hk : AtColl g d)
    (hrel : Step.Released L X g) : Steps M mem0 X (.thread g) := by
  have hX := hmax.1
  have hg := hp.1
  have hub := safe_noUb (hs.2 X hX)
  have hwrec : WarpRec M.code X key := by
    obtain ⟨F, hfull, hrec, -⟩ := hw.rel.shape
    exact ⟨fun c n => (F c n).2, hfull, hrec⟩
  obtain ⟨tg, hrg⟩ := V5.Frame.run_some hX hub hp
  have hle : ∀ h, SameWarp L g h → (X.tr h).countP isWarpColl ≤ (X.tr g).countP isWarpColl :=
    fun h hsw => Nat.le_of_not_lt fun hlt =>
      no_ahead hK hkey hX hsound htr hub hwrec hg hsw hrg hlt
  obtain ⟨F, hfullF, -, hshape⟩ := hw.rel.shape
  by_cases hall : ∀ h, SameWarp L g h →
      (X.tr h).countP isWarpColl = (X.tr g).countP isWarpColl ∧
      ∃ dh, V5.Frame.stateAt M.code X h (X.tr h).length = some (some dh) ∧ AtColl h dh
  · -- every lane at the collective
    by_cases hext : ∃ Y, Consistent L K A mem0 Y ∧ X.le Y ∧ X.size L < Y.size L
    · exact .inl hext
    have hrels : ∀ h, SameWarp L g h → Step.Released L X h := fun h hsw => by
      obtain ⟨hn, dh, hσh, hkh⟩ := hall h hsw
      exact (hw.rel.released hg hsw hσ hk hσh hkh hn hrel).resolve_right hext
    have hfire : ∀ h, SameWarp L g h → ∃ t t1 m, Run K A L h {} (X.tr h) (some t) ∧
        Relation.ReflTransGen (Tau K A L h) t t1 ∧ out K A L h t1 = .ev m ∧
        ((∃ f, m = .ub f) ∨ (t1.pc = (F (key g) ((X.tr g).countP isWarpColl)).1 ∧
          tmplShape m = some (F (key g) ((X.tr g).countP isWarpColl)).2)) := by
      intro h hsw
      obtain ⟨hn, dh, hσh, hkh⟩ := hall h hsw
      have hh := hsw.1.2.1
      obtain ⟨t, hr⟩ := V5.Frame.run_some hX hub
        (hw.rel.lane_noExit hkey hX hsound htr hub hcl hg hsw hσ hk (hle h hsw))
      obtain ⟨t1, ins, hτ, hat, hinv, -, hout⟩ := V5.Frame.end_at hsound hh hr hσh (.inl rfl)
      have hsh := hshape hh hσh hkh hat hinv hout
      rw [hn, ← hkey hsw] at hsh
      exact ⟨t, t1, _, hr, hτ, hout, hsh⟩
    by_cases hubl : ∃ h, SameWarp L g h ∧ ∃ t t1 f, Run K A L h {} (X.tr h) (some t) ∧
        Relation.ReflTransGen (Tau K A L h) t t1 ∧ out K A L h t1 = .ev (.ub f)
    · obtain ⟨h, hsw, t, t1, f, hr, hτ, hout⟩ := hubl
      exact .inl (hubx hsw.1.2.1 (hrels h hsw) hr hτ hout)
    · push Not at hubl
      -- the thread's own template gives the kind of the collective
      have htag : (F (key g) ((X.tr g).countP isWarpColl)).2.tag ≤ 1 := by
        obtain ⟨t1, ins, hτ, hat, hinv, -, hout⟩ := V5.Frame.end_at hsound hg hrg hσ (.inl rfl)
        rcases hshape hg hσ hk hat hinv hout with ⟨f, hf⟩ | ⟨-, hsh⟩
        · rw [hf] at hout
          exact (hubl g ⟨⟨hg, hg, rfl⟩, rfl⟩ tg t1 f hrg hτ hout).elim
        · exact hw.kind hg hσ hk hat hinv hout hsh
      refine .inl (coll_batch_lead hX hb hg (pc := (F (key g) ((X.tr g).countP isWarpColl)).1)
        (hfullF (key g) ((X.tr g).countP isWarpColl)) htag (fun h hsw => ?_)
        (fun h _ => .inr (hlaunch h)) hlead (fun e pc' inst l _ he => hdet e pc' inst l he)
        (happ g) hrels)
      obtain ⟨t, t1, m, hr, hτ, hout, hm⟩ := hfire h hsw
      rcases hm with ⟨f, rfl⟩ | ⟨hpc, hsh⟩
      · exact (hubl h hsw t t1 f hr hτ hout).elim
      · exact ⟨t, t1, m, hr, hτ, hout, hpc, hsh⟩
  · -- a lane not at the collective is earlier
    push Not at hall
    obtain ⟨h, hsw, hnot⟩ := hall
    have hph := hw.rel.lane_noExit hkey hX hsound htr hub hcl hg hsw hσ hk (hle h hsw)
    by_cases hnone : V5.Frame.stateAt M.code X h (X.tr h).length = none
    · obtain ⟨t, hr⟩ := V5.Frame.run_some hX hub hph
      obtain ⟨t1, f, hτ, hout⟩ := V5.Frame.end_dead hsound hph.1 hr hnone
      exact .inl (hubx hph.1 (hw.rel.dead hph hnone) hr hτ hout)
    have hlag := hw.rel.lag hg hsw.1.2.1 hsw hσ hk (hle h hsw) (fun ⟨hn, dh, hσh, hkh⟩ =>
      hnot hn dh hσh hkh) hnone
    have htime : threadTime M X h < threadTime M X g := by
      rw [threadTime_of hσ]
      exact hlag
    refine .inr ⟨X, .thread h, hmax, hph, ?_⟩
    rw [rank_released hrel]
    exact rank_lt_of_time_lt htime

/-! ### Warp matrix instructions -/

/-- The events of a matrix instance are quiet for every leader: the premise `happ` of the
library's `Sched.matrix_steps` (`Lemmas/Kernel/Progress/Matrix.lean`) follows from the
constraints of quiet events. -/
theorem quietFor_matrixBatch {lead pc : Nat} {op : MatrixOp}
    {parts recv : Nat → List (Option Byte)} (x : Nat) :
    QuietFor lead (matrixBatch L pc op parts recv x).kind :=
  ⟨rfl, fun _ _ _ h => by cases h⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Progress

end

public section

/-!
# The progress skeleton: every maximal execution is complete, from one premise per class

`Correct.progress` says that a maximal consistent execution (one that no consistent execution
extends by a counted event) is complete: every thread has exited and every asynchronous
operation has finished. The proof is the library's ranked descent
(`V5.Descent.progress_of_steps`): an incomplete execution has an open obligation (a pending thread
or an unfinished asynchronous operation, `Descent.cover`), and every open obligation of a
maximal execution either yields a counted consistent extension, which a maximal execution does
not have, or points to an open obligation of smaller rank. The rank of a pending thread is
read off a time table `M : Timed .inline K A L` (a site machine per thread and a time for each
of its states): twice the time of the thread's state, plus one while its
last event blocks.

This file is the dispatcher. It is generic in the kernel `K` and its assumption list `A`, and
takes the facts it does not prove as three structures of premises:

* `AsmOk`: what the progress library needs of the assumptions' execution constraints;
* `CodeOk`: which kinds of event the kernel never fires (facts of the code);
* `Premises`: one group of fields per class of pending thread or operation. Each field is
  exactly a hypothesis of the library template that steps the class, stated for the abstract
  machines `M.code`, so that the fields are what the thread layer and the protocol layer have
  to supply.

The classes, and the template each one is stepped by. Where the library's template takes
`Assumption.WfStep`, which a kernel with an assumption about elections cannot prove, the
restatement under `WfStepE` or `WfSameTr` of this directory is used (`Wf.lean`):

* a released thread whose machine has stopped: `dead_stepsE` (`Free.lean`);
* a released thread at a "free" event (class `Cls.free`: a read, a store, a fence, a bulk
  commit, an mbarrier initialization or arrival, a bulk-group wait, the issue of a tensor load
  or store, a barrier arrival, an exit; or undefined behaviour, for example a trap): the
  per-template steps of `Free.lean` (`read_stepsE`, ...) and `ub_stepsE`;
* a released thread at an `mbarrier.try_wait` (`Cls.poll`): `wait_site_stepsE` (`Wait.lean`);
* a released thread at a shuffle or an election (`Cls.coll`): `warpColl_steps_lead`
  (`Lead.lean`);
* a released thread at a warp matrix event (`Cls.matrix`): the library's `Sched.matrix_steps`;
* a thread blocked at a `bar.sync`: `barGroup_sync_stepsE` (`Barrier.lean`);
* a thread blocked at a bulk-group wait: the store obligation is open and ranks lower
  (`Step.BulkWait.ready_of_drained`, `Sched.rank_store_lt`);
* an unfinished tensor load: `tensor_stepsE` (`TensorLoad.lean`); an unfinished tensor store:
  the library's `Step.StoreDone.pending_issue_visible_of_effects`;
* the other obligations and blocking kinds: absent by `CodeOk.kinds`.

Status: everything here is proved from the premises, and no premise is known to be false for
the FlashKDA kernel: `Kda.lean` proves `AsmOk` and `CodeOk` for it.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Progress

open PTX PTX.V5.Progress PTX.Step

noncomputable section

/-- The event kinds a kernel of this shape never fires: cluster-barrier operations, register
requests, `cp.async` group waits, Tensor Core events, linear bulk copies, `cp.async` mbarrier
arrivals, cancellation requests and `bar.arrive`. -/
@[expose]
def absent : Kind → Bool
  | .cluster _ | .setMaxReg .. | .asyncWait _ | .tc _ | .copy _ | .asyncArrive .. | .clcIssue .. =>
    true
  | .bar _ _ .arrive => true
  | _ => false

/-- The class of a machine state, by the next event of a thread at it. -/
inductive Cls where
  /-- An event the thread performs alone and that waits for nothing. -/
  | free
  /-- An `mbarrier.try_wait` poll. -/
  | poll
  /-- A shuffle or an election: the 32 lanes of the warp perform one instance together. -/
  | coll
  /-- The matrix event of a warp matrix instruction: the 32 lanes perform it together. -/
  | matrix
@[expose] section
deriving instance DecidableEq for Cls
end

/-- The templates of the free events: an exit, a read, a store without release semantics, a
fence or a bulk commit, an mbarrier initialization, an mbarrier arrival, a bulk-group wait, the
issue of a tensor load or of a tensor store, a named-barrier arrival. -/
inductive FreeTmpl (m : Tmpl) : Prop where
  | exit : (m = .exit) → FreeTmpl m
  | read : (∃ a k, m = .read a k) → FreeTmpl m
  | store : (∃ a bs u, m = .write a bs u ∧ a.release = false) → FreeTmpl m
  | quiet : (QuietTmpl m) → FreeTmpl m
  | init : (∃ l c u, m = .mbInit l c u) → FreeTmpl m
  | arrive : (∃ l tx u c r sc, m = .arrive l tx u c r sc) → FreeTmpl m
  | bulkWait : (∃ mode n u, m = .bulkWait mode n u) → FreeTmpl m
  | tensorLoad : (∃ a sp u, m = .tensorIssue a sp u) → FreeTmpl m
  | tensorStore : (∃ a sp u, m = .tensorStore a sp u) → FreeTmpl m
  | bar : (∃ id u c mode, m = .bar id u c mode) → FreeTmpl m

variable (L : Launch) (K : Kernel) (mem0 : Mem0) (A : List Assumption)

/-- **What the progress library needs of the assumptions' execution constraints.** -/
structure AsmOk (lead : Nat) : Prop where
  /-- The constraints survive every extension of a consistent execution that adds no memory
  read and no election (and performs commit arrive-ons in order): the interface for the steps
  that append one event or one asynchronous stage (`Wf.lean`). -/
  step : WfStepE (fun _ => true) L K mem0 A
  /-- The constraints survive the append, to the lanes of a warp, of events that read no memory
  and whose elections elect `lead`. -/
  lanes : ∀ X, Consistent L K A mem0 X → ∀ (g : Nat) (ev : Nat → Event),
    (∀ x, QuietFor lead (ev x).kind) →
    ∀ a ∈ A, a.wf L mem0 (X.appendLanes (warpThreads L g) ev)
  /-- `lead` is a lane. -/
  member : electMember 4294967295 lead
  /-- Every full-mask election of a consistent execution elects `lead`. -/
  det : ∀ X, Consistent L K A mem0 X → ∀ e pc inst l, X.Elect e pc 4294967295 inst l → l = lead

/-- **The facts of the code**: no mode vote, and no event of an absent kind. -/
structure CodeOk : Prop where
  noVoteMode : K.code.all (fun ins => !voteModeOp ins.op) = true
  kinds : ∀ X, Consistent L K A mem0 X → ∀ i e, X.get i = some e → absent e.kind = false

variable {L K mem0 A}

/-- A tensor store is valid, writes without reduction, and has visible read sources. -/
@[expose]
def StoreSources (L : Launch) (X : Execution) : Prop :=
  ∀ i a s, X.TensorStoreIssue i a s → TensorStore.Valid (i.1 / L.block) s ∧ s.reduce = none ∧
    Step.StoreDone.VisibleReadSources L X i s

/-- **The premises of the progress skeleton**, for a time table `M`, a classification `cls` of
the machine states, the warp key `key` of a thread, the shape `pollEv` of the events a poll
state fires, and the participant warps `G id w` of the named barrier `id`. -/
structure Premises (M : Timed .inline K A L) (mem0 : Mem0)
    (cls : ∀ g, (M.code g).D → Cls) {κ : Type}
    (key : Nat → κ) (pollEv : ∀ g, (M.code g).D → Event → Prop) (G : Nat → Nat → Prop) :
    Prop where
  -- Thread layer: the machines.
  /-- Every thread's site machine is sound. -/
  sound : ∀ g < L.threads, (M.code g).Sound
  /-- Every consistent execution is followed by the machines. -/
  tracked : ∀ X, Consistent L K A mem0 X → V5.Frame.Tracked M.code X
  /-- A CTA is a whole number of warps. -/
  block32 : L.block % 32 = 0
  /-- The warp key is the same for the lanes of a warp. -/
  keyWarp : ∀ {g h : Nat}, SameWarp L g h → key g = key h
  /-- A thread at a free event or at a poll has made an event (the first event of every thread
  is a warp collective). -/
  started : ∀ X, Consistent L K A mem0 X → ∀ {g : Nat} {d : (M.code g).D}, g < L.threads →
    V5.Frame.stateAt M.code X g (X.tr g).length = some (some d) →
    cls g d = .free ∨ cls g d = .poll → X.tr g ≠ []
  -- Released thread at a free event (`read_stepsE` and its siblings, `Free.lean`).
  /-- The template a free state reaches is undefined behaviour or a free template. -/
  freeTmpl : ∀ X, Consistent L K A mem0 X → ∀ {g : Nat} {d : (M.code g).D} {t : TState}
    {m : Tmpl}, g < L.threads → V5.Frame.stateAt M.code X g (X.tr g).length = some (some d) →
    cls g d = .free → (M.code g).AtD d t → (M.code g).inv d → out K A L g t = .ev m →
    (∃ f, m = .ub f) ∨ FreeTmpl m
  /-- An appended read whose bytes have sources keeps the assumptions' constraints. -/
  readWf : ∀ X, Maximal L K A mem0 X → ∀ g pc a bs r, (∀ e, NewRead L mem0 X g e r a bs) →
    ∀ a' ∈ A, a'.wf L mem0 (X.snoc g ⟨pc, .rd a bs⟩ r)
  /-- The conflicts at the bytes that are read are ordered (from data-race freedom). -/
  reads : ∀ X, Consistent L K A mem0 X → ReadsOrdered L X
  /-- Synchronization is guarded: successful polls are at canonical spin loops, no ordering
  comes from a release/acquire pair or a thread fence, no mbarrier record faults. -/
  guard : ∀ X, Consistent L K A mem0 X → SyncGuarded L K X
  /-- No store has release semantics. -/
  noRelease : ∀ X, Consistent L K A mem0 X → ∀ e pc a bs,
    X.get e = some ⟨pc, .wr a bs⟩ → a.release = false
  /-- No atomic has release semantics. -/
  noReleaseRmw : ∀ X, Consistent L K A mem0 X → ∀ e pc a o n,
    X.get e = some ⟨pc, .rmw a o n⟩ → a.release = false
  /-- The kernel makes no thread fence. -/
  noFence : ∀ X, Consistent L K A mem0 X → ∀ e sem s, ¬ X.ThreadFence e sem s
  -- Released thread at a poll (`wait_site_stepsE`).
  /-- The instruction of a poll state is an acquiring `mbarrier.try_wait`. -/
  pollOp : ∀ {g : Nat} {d : (M.code g).D}, cls g d = .poll →
    ∀ ins, K.code[(M.code g).pc d]? = some ins → isAcquiringWait ins.op = true
  /-- The events a poll state fires have the state's shape. -/
  pollShape : ∀ {g : Nat} {d : (M.code g).D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState}, g < L.threads → cls g d = .poll → (M.code g).AtD d t →
    (M.code g).inv d → K.code[(M.code g).pc d]? = some ins →
    Fires ((M.code g).pc d) (eventTmpl A L g t ins.op) e o → pollEv g d e
  /-- The barrier a released thread at a poll state polls has a state (it was initialized).
  The thread's release matters at a poll that directly follows a barrier: only the release of
  that barrier shows that the thread that initializes the mbarrier has passed it. -/
  pollState : ∀ X, Maximal L K A mem0 X → ∀ {g : Nat} {d : (M.code g).D}, V5.Frame.Pending L X g →
    Step.Released L X g →
    V5.Frame.stateAt M.code X g (X.tr g).length = some (some d) → cls g d = .poll →
    ∀ l q ok sc, pollEv g d ⟨(M.code g).pc d, .wait l q ok true sc⟩ →
    ∃ before, MBarrier.stateBefore (X.objects l) (X.objects l).length = some before
  /-- When the polled barrier's phase has the poll's parity (the poll would fail), the thread
  has a blocker: an unfinished asynchronous operation, or a pending thread at an earlier time.
  The proof may use a consistent execution in which the failed poll is the thread's next
  event. -/
  pollBlk : ∀ X, Maximal L K A mem0 X → ∀ {g : Nat} {d : (M.code g).D}, V5.Frame.Pending L X g →
    Step.Released L X g → V5.Frame.stateAt M.code X g (X.tr g).length = some (some d) →
    cls g d = .poll → ∀ l q sc before,
    pollEv g d ⟨(M.code g).pc d, .wait l q false true sc⟩ →
    MBarrier.stateBefore (X.objects l) (X.objects l).length = some before →
    (∃ Y, Consistent L K A mem0 Y ∧ (Y.tr g).take (X.tr g).length = X.tr g ∧
      Y.get (g, (X.tr g).length) = some ⟨(M.code g).pc d, .wait l q false true sc⟩) →
    before.phase % 2 = q % 2 → PollBlocker M X g
  /-- A poll state is at time 2 or later (the asynchronous obligations rank 0 and 1). -/
  pollTime : ∀ {g : Nat} {d : (M.code g).D}, cls g d = .poll → 2 ≤ M.time g d
  -- Released thread at a shuffle or an election (`warpColl_steps_lead`).
  coll : ∀ X, Maximal L K A mem0 X → CollLead mem0 M X key (fun g d => cls g d = .coll)
  -- Released thread at a warp matrix event (`Sched.matrix_steps`).
  matrix : ∀ X, Maximal L K A mem0 X → MatrixFacts M X key (fun g d => cls g d = .matrix)
  -- Thread blocked at a `bar.sync` (`barGroup_sync_stepsE`).
  /-- Every barrier event's barrier has a participant group: the warps `G id`. -/
  barGroup : ∀ X, Maximal L K A mem0 X → ∀ {g i pc id : Nat} {cnt : Option Nat} {m : BarMode},
    g < L.threads → X.get (g, i) = some ⟨pc, .bar id cnt m⟩ →
    ∃ p : Finset Nat, NamedBar.Shape L cnt p id ∧ NamedBar.Sources L X cnt p id ∧
      ∀ w ∈ p, G id w
  /-- After a barrier event the thread is at a later time, or its machine has stopped. -/
  barAfter : ∀ X, Maximal L K A mem0 X → ∀ {g j pc id : Nat} {cnt : Option Nat} {m : BarMode}
    {d : (M.code g).D}, g < L.threads → X.get (g, j) = some ⟨pc, .bar id cnt m⟩ →
    V5.Frame.stateAt M.code X g j = some (some d) →
    (∃ d', V5.Frame.stateAt M.code X g (j + 1) = some (some d') ∧ M.time g d < M.time g d') ∨
      V5.Frame.stateAt M.code X g (j + 1) = none
  /-- A participant lane that has made no more events on the barrier than the thread had made
  before its arrival has not exited and is no later than the thread's state at the arrival. -/
  barLag : ∀ X, Maximal L K A mem0 X → ∀ {g y j pc id : Nat} {cnt : Option Nat}
    {d : (M.code g).D}, g < L.threads → y < L.threads → y / L.block = g / L.block →
    G id (y % L.block / 32) → X.get (g, j) = some ⟨pc, .bar id cnt .sync⟩ →
    V5.Frame.stateAt M.code X g j = some (some d) →
    (X.tr y).countP (Execution.isBarId id) ≤ ((X.tr g).take j).countP (Execution.isBarId id) →
      (∀ k pc', X.get (y, k) ≠ some ⟨pc', .exit⟩) ∧ threadTime M X y ≤ M.time g d
  -- The asynchronous operations (`tensor_stepsE`, `store_stepsE`).
  /-- Every tensor load is routed to its own CTA, has a valid non-empty descriptor, and reads
  global bytes that the launch defines and no operation of the execution writes. -/
  tensorSources : ∀ X, Maximal L K A mem0 X → TensorSources L mem0 X
  /-- Every tensor store is valid, is no reduction, and each shared byte it reads has a
  visible source write with a defined byte. -/
  storeSources : ∀ X, Maximal L K A mem0 X → StoreSources L X

variable {M : Timed .inline K A L} {cls : ∀ g, (M.code g).D → Cls} {κ : Type} {key : Nat → κ}
  {pollEv : ∀ g, (M.code g).D → Event → Prop} {G : Nat → Nat → Prop} {lead : Nat}
  {X : Execution}

/-! ### Consequences of the absent kinds -/

theorem CodeOk.no_kind (hc : CodeOk L K mem0 A) (hX : Consistent L K A mem0 X) {i : EvId}
    {pc : Nat} {k : Kind} (hk : absent k = true) : X.get i ≠ some ⟨pc, k⟩ := fun he => by
  have := hc.kinds X hX i _ he
  rw [hk] at this
  cases this

/-- No cancellation request: every thread may make its first event. -/
theorem CodeOk.launched (hc : CodeOk L K mem0 A) (hX : Consistent L K A mem0 X) :
    ∀ h, Step.Launched L X h :=
  fun _ ⟨i, _, _, _, hi⟩ => (hc.no_kind hX (i := i) rfl hi).elim

/-- No cancellation request: no thread is canceled. -/
theorem CodeOk.notCanceled (hc : CodeOk L K mem0 A) (hX : Consistent L K A mem0 X) :
    ∀ h, ¬ ClcCanceled L X h := by
  rintro h ⟨-, r, hr⟩
  obtain ⟨i, s, ts, -, ⟨pc, hi⟩, -⟩ := hX.clc.canceled_has_issue hr
  exact hc.no_kind hX rfl hi

/-- **A released thread whose run reaches undefined behaviour performs it**: a counted
extension. -/
theorem ub_ext (ha : AsmOk L K mem0 A lead) (hc : CodeOk L K mem0 A)
    (hX : Consistent L K A mem0 X) {h : Nat} {t t1 : TState} {f : Fault} (hh : h < L.threads)
    (hrl : Step.Released L X h) (hrun : Run K A L h {} (X.tr h) (some t))
    (hl : Relation.ReflTransGen (Tau K A L h) t t1) (hout : out K A L h t1 = .ev (.ub f)) :
    ∃ Y, Consistent L K A mem0 Y ∧ X.le Y ∧ X.size L < Y.size L :=
  Step.plain_counted_extension hX hh (.inr (hc.launched hX _)) hrl hrun hl (o := none)
    ⟨_, hout, rfl, rfl⟩ trivial rfl nofun nofun nofun rfl
    (hX.tmemPairResult.snoc_not_wr nofun) (ha.step.snoc hX rfl rfl)

/-- **An open store obligation steps** (`Sched.store_steps` under a same-trace premise): an
issued tensor store that is not fully done, whose bytes have visible sources, extends the
execution by a counted stage. -/
theorem store_stepsE' (hA : WfSameTr L K mem0 A) (hmax : Maximal L K A mem0 X)
    (hsg : SyncGuarded L K X) (hss : StoreSources L X) (ho : Descent.Obl L X .store) :
    Steps M mem0 X .store := by
  obtain ⟨i, a, s, hi, hn⟩ : ∃ i a s, X.TensorStoreIssue i a s ∧
      ¬ ∃ o, X.tensorStores i = some o ∧ o.effects.fullDone = true := by
    by_contra hc
    push Not at hc
    exact ho fun i a s hi => hc i a s hi
  obtain ⟨hv, hred, hsrc⟩ := hss i a s hi
  exact .inl (Step.StoreDone.pending_issue_visible_of_effects hmax.1 hA.store ⟨a, hi⟩ hv hn hsrc
    hsg hred)

/-! ### The classes -/

section
variable (ha : AsmOk L K mem0 A lead) (hc : CodeOk L K mem0 A)
  (P : Premises M mem0 cls key pollEv G) (hs : SafeGoal K A L mem0)
include ha hc P hs

/-- **A released pending thread at a free event steps.** -/
theorem free_steps (hmax : Maximal L K A mem0 X) {g : Nat} (hpd : V5.Frame.Pending L X g)
    (hrel : Step.Released L X g) {d : (M.code g).D}
    (hσ : V5.Frame.stateAt M.code X g (X.tr g).length = some (some d)) (hcls : cls g d = .free) :
    Steps M mem0 X (.thread g) := by
  have hX := hmax.1
  have hub := safe_noUb (hs.2 X hX)
  have hne := P.started X hX hpd.1 hσ (.inl hcls)
  obtain ⟨t, hrun⟩ := V5.Frame.run_some hX hub hpd
  obtain ⟨t1, ins, hl, hat, hinv, -, hout⟩ := V5.Frame.end_at P.sound hpd.1 hrun hσ (.inl rfl)
  have henv : NextEnvE L K A mem0 X :=
    { max := hmax
      noUb := hub
      wf := ha.step
      readWf := P.readWf X hmax
      reads := P.reads X hX
      guard := P.guard X hX
      no_release := P.noRelease X hX
      no_release_rmw := P.noReleaseRmw X hX
      no_fence := P.noFence X hX }
  rcases P.freeTmpl X hX hpd.1 hσ hcls hat hinv hout with ⟨f, hf⟩ | hm
  · rw [hf] at hout
    exact ub_stepsE ha.step hX hpd.1 (.inl hne) hrel hrun hl hout
  · cases hm with
    | exit h => exact exit_stepsE henv hpd hne hrel hrun hl hout h
    | read h => exact read_stepsE henv hpd hne hrel hrun hl hout h
    | store h =>
      exact store_stepsE henv hpd hne hrel hrun hl hout h
        (fun _ _ _ _ he => (hc.no_kind hX rfl he).elim)
    | quiet h => exact quiet_stepsE henv hpd hne hrel hrun hl hout h
    | init h => exact init_stepsE henv hpd hne hrel hrun hl hout h
    | arrive h => exact arrive_stepsE henv hpd hne hrel hrun hl hout h
    | bulkWait h => exact bulkWait_stepsE henv hpd hne hrel hrun hl hout h
    | tensorLoad h => exact tensorLoad_stepsE henv hpd hne hrel hrun hl hout h
    | tensorStore h => exact tensorStore_stepsE henv hpd hne hrel hrun hl hout h
    | bar h => exact bar_stepsE henv hpd hne hrel hrun hl hout h

omit hc in
/-- **A released pending thread at a poll steps**: the poll succeeds, or the failed poll is
appended and a blocker ranks lower. -/
theorem poll_steps (hmax : Maximal L K A mem0 X) {g : Nat} (hpd : V5.Frame.Pending L X g)
    (hrel : Step.Released L X g) {d : (M.code g).D}
    (hσ : V5.Frame.stateAt M.code X g (X.tr g).length = some (some d)) (hcls : cls g d = .poll) :
    Steps M mem0 X (.thread g) := by
  have hX := hmax.1
  have hub := safe_noUb (hs.2 X hX)
  exact wait_site_stepsE ha.step hmax hub P.sound hpd hσ (P.started X hX hpd.1 hσ (.inr hcls))
    hrel (P.pollOp hcls) (P := pollEv g d)
    (fun hat hinv hi hf => P.pollShape hpd.1 hcls hat hinv hi hf)
    (fun l q ok sc hP => P.pollState X hmax hpd hrel hσ hcls l q ok sc hP)
    (fun l q sc before hP hst hY hpar =>
      P.pollBlk X hmax hpd hrel hσ hcls l q sc before hP hst hY hpar)
    (P.pollTime hcls)

/-- **A pending thread whose last event blocks steps**: it is at a `bar.sync` whose generation
is not done, or at a bulk-group wait that is not ready. -/
theorem blocked_steps (hmax : Maximal L K A mem0 X) {g : Nat} (hpd : V5.Frame.Pending L X g)
    (hrel : ¬ Step.Released L X g) : Steps M mem0 X (.thread g) := by
  have hX := hmax.1
  rcases thread_cases hX hpd.1 (fun _ _ he => hc.no_kind hX rfl he) hrel with
    h | h | h | h | h | h | h
  · obtain ⟨pc, op, he, -⟩ := h
    exact (hc.no_kind hX rfl he).elim
  · obtain ⟨pc, inc, n, inst, he, -⟩ := h
    exact (hc.no_kind hX rfl he).elim
  · obtain ⟨pc, grp, dst, act, he, -⟩ := h
    exact (hc.no_kind hX rfl he).elim
  · exact barGroup_sync_stepsE ha.step.sameTr P.sound hs (P.barGroup X hmax) (P.barAfter X hmax)
      (P.barLag X hmax) (P.tracked X hX) hmax hpd hrel h
  · obtain ⟨k, -, ⟨⟨q, hq, hcq⟩, -⟩, -⟩ := h
    obtain ⟨pcq, kd, rfl⟩ := isTcColl_tc hcq
    exact (hc.no_kind hX rfl hq).elim
  · obtain ⟨pc, id, cnt, he, -⟩ := h
    exact (hc.no_kind hX rfl he).elim
  · -- a bulk-group wait waits for the tensor stores: the store obligation is open
    obtain ⟨pc, mode, n, hq, hr⟩ := h
    refine .inr ⟨X, .store, hmax, fun hd => hr ?_, rank_store_lt hrel⟩
    exact Step.BulkWait.ready_of_drained hX hq hd
      fun i s ⟨_, hi⟩ => (hc.no_kind hX (i := i) rfl hi).elim

/-- **A pending thread of a maximal execution steps.** -/
theorem thread_steps (hmax : Maximal L K A mem0 X) {g : Nat} (hpd : V5.Frame.Pending L X g) :
    Steps M mem0 X (.thread g) := by
  have hX := hmax.1
  have hub := safe_noUb (hs.2 X hX)
  have htr := P.tracked X hX
  by_cases hrel : Step.Released L X g
  swap
  · exact blocked_steps ha hc P hs hmax hpd hrel
  cases hσ : V5.Frame.stateAt M.code X g (X.tr g).length with
  | none => exact dead_stepsE ha.step hmax hub P.sound hpd hσ hrel
  | some o =>
    cases o with
    | none => exact absurd hσ (htr g _ hpd.1)
    | some d =>
      have hubx : ∀ {h : Nat} {t t1 : TState} {f : Fault}, h < L.threads →
          Step.Released L X h → Run K A L h {} (X.tr h) (some t) →
          Relation.ReflTransGen (Tau K A L h) t t1 → out K A L h t1 = .ev (.ub f) →
          ∃ Y, Consistent L K A mem0 Y ∧ X.le Y ∧ X.size L < Y.size L :=
        fun hh hrl hrun hl hout => ub_ext ha hc hX hh hrl hrun hl hout
      cases hcls : cls g d with
      | free => exact free_steps ha hc P hs hmax hpd hrel hσ hcls
      | poll => exact poll_steps ha P hs hmax hpd hrel hσ hcls
      | coll =>
        exact warpColl_steps_lead hc.noVoteMode P.keyWarp P.sound hs htr (P.coll X hmax)
          P.block32 (hc.launched hX) (hc.notCanceled hX) ha.member (ha.det X hX)
          (ha.lanes X hX) hubx hmax hpd hσ hcls hrel
      | matrix =>
        exact matrix_steps P.keyWarp P.sound hs htr (P.matrix X hmax) P.block32
          (hc.launched hX) (hc.notCanceled hX)
          (fun g _ _ _ _ => ha.lanes X hX g _ fun x => quietFor_matrixBatch x) hubx hmax hpd hσ
          hcls hrel

omit hs in
/-- **An open asynchronous obligation of a maximal execution steps**: an unfinished tensor load
or tensor store; the kernel has no other asynchronous operation. -/
theorem async_steps (hmax : Maximal L K A mem0 X) {o : Descent.Obligation}
    (hth : ∀ g, o ≠ .thread g) (ho : Descent.Obl L X o) : Steps M mem0 X o := by
  have hX := hmax.1
  cases o with
  | thread g => exact absurd rfl (hth g)
  | bulk => exact (ho fun i _ ⟨_, hi⟩ => (hc.no_kind hX (i := i) rfl hi).elim).elim
  | arriveOn => exact (ho fun i _ _ ⟨_, hi⟩ => (hc.no_kind hX (i := i) rfl hi).elim).elim
  | mma =>
    refine (ho fun i hi => ?_).elim
    rcases hi with ⟨_, _, _, _, _, hi⟩ | ⟨_, _, hi⟩ | ⟨_, _, hi⟩ <;>
      exact (hc.no_kind hX (i := i) rfl hi).elim
  | clc => exact (ho fun i _ _ ⟨_, hi⟩ => (hc.no_kind hX (i := i) rfl hi).elim).elim
  | tensor => exact tensor_stepsE ha.step.sameTr hmax (P.tensorSources X hmax) ho
  | store => exact store_stepsE' ha.step.sameTr hmax (P.guard X hX) (P.storeSources X hmax) ho
  | commit => exact (ho fun i _ _ _ ⟨_, hi⟩ => (hc.no_kind hX (i := i) rfl hi).elim).elim
  | tmem => exact (ho fun i _ _ _ _ hi => (hc.no_kind hX (i := i) rfl hi).elim).elim

/-- **Progress by ranked descent**: every maximal execution is complete. -/
theorem progress_of : ProgressGoal K A L mem0 :=
  V5.Descent.progress_of_steps (Descent.Obl L) (rank M) (fun _ _ hn => Descent.cover hn)
    fun _ o hmax ho => by
      cases o with
      | thread g => exact thread_steps ha hc P hs hmax ho
      | _ => exact async_steps ha hc P hmax (fun g h => by cases h) ho

end

end

end PTX.Kernels.FlashKdaFwd.Proof.Progress

end

end

section

public section

/-!
# The assumptions' execution constraints on the extensions a progress proof builds

A progress proof extends a consistent execution by one more event (or by one instance of a
warp-wide event, or by one stage of an asynchronous operation), and the extension must again
satisfy the execution constraint (`Assumption.wf`) of every assumption of the kernel. Two of the
six assumptions of this kernel have a constraint:

* `electZero`: every election over the full member mask elects lane 0 (`LeaderZero`);
* `inputReadOnly`: a plain read at one of the 21 loads of the packed-offsets array returns, at
  every byte of that array whose launch content is known, the launch content.

Both constraints look only at the threads' events. So they survive an extension that adds no
memory read and whose new full-mask elections elect lane 0 (`wf_ext`). The corollaries below
are the forms the extension lemmas of the library ask for (`hasm` premises):

* `wf_snoc`, `wf_snocObject`: one appended event that is no read and no election (a store, a
  fence, an mbarrier operation, a poll, a barrier arrival, an issue of a copy, an exit, an
  undefined-behaviour event);
* `wf_appendLanes`: events appended to the lanes of a warp, none a read, every election
  electing lane 0 (`QuietFor 0`): a shuffle, a matrix instance, an election with leader 0;
* `wf_tr`, `wfStoreExtensions_all`, `wfCtaHistory_all`: an extension with the same thread
  events (a stage of an asynchronous copy, appended barrier records);
* `wf_snoc_read`: one appended read whose bytes have sources (`NewRead`), when at an offsets
  load no write of the execution covers a byte of the offsets array that it reads (then every
  such byte comes from launch memory, which is what `inputReadOnly` demands);
  `wf_snoc_read_of_noOffsetWrite` derives that from the absence of the assumption's undefined
  behaviour, which the safety proof establishes.

`wfStepE_all` states the same in the shape of the library's `Assumption.WfStep`, with one more
premise: the extension adds no election (`WfStepE`, `Wf.lean`). It is the hypothesis of the
progress steps of this directory. The library's `Assumption.WfStep` itself (every extension
that adds no read) is FALSE for this assumption list, because an extension may add an election
with a leader other than 0 (`not_wfStep`).
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Progress

open PTX PTX.Step PTX.Kernels.FlashKdaFwd

variable {L : Launch} {K : Kernel} {mem0 : Mem0} {X Y : Execution}

/-- Every full-mask election of `Y` is an election of `X` or elects lane 0. -/
@[expose]
def ElectsZeroOver (X Y : Execution) : Prop :=
  ∀ e pc inst leader, Y.Elect e pc 0xffffffff inst leader →
    X.Elect e pc 0xffffffff inst leader ∨ leader = 0

/-- **The constraints survive an extension that adds no read and whose new full-mask elections
elect lane 0.** -/
theorem wf_ext (hX : ∀ a ∈ Assumptions.all, a.wf L mem0 X) (hr : X.NoNewRead Y)
    (he : ElectsZeroOver X Y) : ∀ a ∈ Assumptions.all, a.wf L mem0 Y := by
  intro a ha
  have hz : Assumptions.LeaderZero X := hX Assumptions.electZero (by simp [Assumptions.all])
  have hi := hX Assumptions.inputReadOnly (by simp [Assumptions.all])
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · trivial
  · trivial
  · intro e pc inst leader h
    rcases he e pc inst leader h with h' | h'
    · exact hz e pc inst leader h'
    · exact h'
  · intro e pc acc bs hget hs
    exact hi e pc acc bs (hr e _ hget rfl) hs

/-- The constraints of a consistent execution. -/
theorem wf_of_consistent (hX : Consistent L K Assumptions.all mem0 X) :
    ∀ a ∈ Assumptions.all, a.wf L mem0 X := fun a ha => hX.asm a ha

/-- **Every full-mask election of a consistent execution elects lane 0.** -/
theorem leaderZero (hX : Consistent L K Assumptions.all mem0 X) :
    ∀ e pc inst l, X.Elect e pc 4294967295 inst l → l = 0 :=
  hX.asm Assumptions.electZero (by simp [Assumptions.all])

/-- Lane 0 is a member of the full mask. -/
theorem zero_member : electMember 4294967295 0 := V5.Progress.full_member (by decide)

/-- **One appended event that is no read and no election keeps the constraints.** -/
theorem wf_snoc (hX : Consistent L K Assumptions.all mem0 X) {g : Nat} {e : Event}
    {r : Nat → Option AsyncCopy.Ref} (hr : e.kind.readsMem = false)
    (he : ∀ mask inst l, e.kind ≠ .elect mask inst l) :
    ∀ a ∈ Assumptions.all, a.wf L mem0 (X.snoc g e r) := by
  refine wf_ext (wf_of_consistent hX) (Execution.noNewRead_snoc hr) ?_
  intro v pc inst leader h
  unfold Execution.Elect at h ⊢
  rw [snoc_get] at h
  split_ifs at h
  · exact absurd (by rw [Option.some.inj h]) (he 4294967295 inst leader)
  · exact .inl h

/-- **One appended event with a record in an object's history keeps the constraints**, when the
event is no read and no election (an mbarrier initialization, arrival or poll). -/
theorem wf_snocObject (hX : Consistent L K Assumptions.all mem0 X) {g : Nat} {e : Event}
    {r : Nat → Option AsyncCopy.Ref} {mb : Loc} {rec : MBarrier.Record AsyncCopy.Ref}
    (hr : e.kind.readsMem = false) (he : ∀ mask inst l, e.kind ≠ .elect mask inst l) :
    ∀ a ∈ Assumptions.all, a.wf L mem0 (X.snocObject g e r mb rec) := by
  refine wf_ext (wf_of_consistent hX)
    ((Execution.noNewRead_snoc (r := r) hr).trans (Execution.noNewRead_of_tr rfl)) ?_
  intro v pc inst leader h
  unfold Execution.Elect at h ⊢
  change (X.snoc g e r).get v = _ at h
  rw [snoc_get] at h
  split_ifs at h
  · exact absurd (by rw [Option.some.inj h]) (he 4294967295 inst leader)
  · exact .inl h

/-- **Events appended to the lanes of a warp keep the constraints**, when none is a read and
every election among them elects lane 0. -/
theorem wf_appendLanes (hX : Consistent L K Assumptions.all mem0 X) (ds : List Nat)
    (ev : Nat → Event) (h : ∀ x, QuietFor 0 (ev x).kind) :
    ∀ a ∈ Assumptions.all, a.wf L mem0 (X.appendLanes ds ev) := by
  refine wf_ext (wf_of_consistent hX) (noNewRead_appendLanes fun x => (h x).1) ?_
  intro v pc inst leader hv
  rcases appendLanes_get_cases hv with ⟨-, hx⟩ | ⟨-, -, hq⟩
  · exact .inl hx
  · exact .inr ((h v.1).2 4294967295 inst leader (by rw [← hq]))

/-- **An extension with the same thread events keeps the constraints.** -/
theorem wf_tr (hX : Consistent L K Assumptions.all mem0 X) (htr : Y.tr = X.tr) :
    ∀ a ∈ Assumptions.all, a.wf L mem0 Y := by
  refine wf_ext (wf_of_consistent hX) (Execution.noNewRead_of_tr htr) ?_
  intro v pc inst leader h
  unfold Execution.Elect Execution.get at h ⊢
  rw [htr] at h
  exact .inl h

/-- **The constraints survive the stages of a tensor store**: the premise of the library's
store-completion lemmas (`Step.StoreDone.pending_issue_visible_of_effects`). -/
theorem wfStoreExtensions_all :
    Step.StoreDone.WfStoreExtensions L K mem0 Assumptions.all :=
  fun _ _ hX _ htr _ _ => wf_tr hX htr

/-- **The constraints survive the append of records to a CTA barrier's history**: the premise of
the library's release of a `bar.sync` whose participants have all arrived, in the form that does
not go through `Assumption.WfStep` (`NamedBar.sync_release_of_wf`). -/
theorem wfCtaHistory_all :
    Assumption.WfCtaHistory (L := L) (K := K) (mem0 := mem0) Assumptions.all :=
  fun _ _ _ hX => wf_tr hX rfl

/-- **One appended read whose bytes have sources keeps the constraints**, when at a load of the
packed-offsets array no write of the execution covers a byte of the array that it reads: each
such byte then has no write source, so it is the launch byte. -/
theorem wf_snoc_read (hX : Consistent L K Assumptions.all mem0 X) {g pc : Nat} {e : Event}
    {r : Nat → Option AsyncCopy.Ref} {a : Acc} {bs : List (Option Byte)}
    (hread : NewRead L mem0 X g e r a bs)
    (hfresh : Assumptions.inputReadSites.contains pc = true →
      ∀ k < a.size, Assumptions.OffsetByte L (a.loc.at k) →
      ∀ w a' bs', X.MemWrites w a' bs' → ¬ a'.Covers (a.loc.at k)) :
    ∀ a' ∈ Assumptions.all, a'.wf L mem0 (X.snoc g ⟨pc, .rd a bs⟩ r) := by
  intro a' ha'
  have hz := leaderZero hX
  have hi := hX.asm Assumptions.inputReadOnly (by simp [Assumptions.all])
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha'
  rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · trivial
  · trivial
  · intro v pc' inst leader h
    unfold Execution.Elect at h
    rw [snoc_get] at h
    split_ifs at h
    · cases h
    · exact hz v pc' inst leader h
  · intro v pc' acc bs' hv hs
    rw [snoc_get] at hv
    split_ifs at hv
    · simp only [Option.some.injEq, Event.mk.injEq, Kind.rd.injEq] at hv
      obtain ⟨rfl, rfl, rfl⟩ := hv
      intro k hk hoff c hc
      have hsrc := hread.src k hk
      cases hrk : r k with
      | none =>
        rw [hrk] at hsrc
        simpa [Execution.initialByte] using hsrc _ hc
      | some w =>
        rw [hrk] at hsrc
        obtain ⟨a'', bs'', hw, hcov, -⟩ := hsrc
        exact absurd hcov (hfresh hs k hk hoff w a'' bs'' hw)
    · exact hi v pc' acc bs' hv hs

/-- **An appended read keeps the constraints when no operation of the execution writes a byte
of the packed-offsets array**, that is, when the undefined-behaviour clause of `inputReadOnly`
does not hold. The safety proof shows exactly that (it is one disjunct of `Unsafe`), so the
premise `readWf` of the progress skeleton needs no fact about the addresses of the loads. -/
theorem wf_snoc_read_of_noOffsetWrite (hX : Consistent L K Assumptions.all mem0 X)
    (hub : ¬ Assumptions.inputReadOnly.ub L mem0 X) {g pc : Nat} {e : Event}
    {r : Nat → Option AsyncCopy.Ref} {a : Acc} {bs : List (Option Byte)}
    (hread : NewRead L mem0 X g e r a bs) :
    ∀ a' ∈ Assumptions.all, a'.wf L mem0 (X.snoc g ⟨pc, .rd a bs⟩ r) :=
  wf_snoc_read hX hread fun _ _ _ hoff w a' _ hw hcov => hub ⟨w, a', _, hw.intent, hcov, hoff⟩

/-! ### The interface of the progress steps -/

/-- **The constraints survive every extension of a consistent execution that adds no memory
read and no election** (`WfStepE`, `Wf.lean`): the hypothesis under which the progress steps of
this directory are stated. It is the library's `Assumption.WfStep` with one more premise. -/
theorem wfStepE_all {sel : Nat → Bool} : WfStepE sel L K mem0 Assumptions.all :=
  fun _ _ hX _ _ hr he =>
    wf_ext (wf_of_consistent hX) hr fun e _ _ _ h => .inl (he e _ h rfl)

/-- **The library's `Assumption.WfStep` is false for this assumption list**, as soon as one
consistent execution exists: appending to it an election over the full mask with leader 5 adds
no memory read and performs no commit arrive-on, and breaks `LeaderZero`. So the progress
templates that take `Assumption.WfStep` as a hypothesis cannot be applied to this kernel; the
restatements under `WfStepE` (`Free.lean`, `Wait.lean`, `Barrier.lean`, `TensorLoad.lean`) are
used instead, with `wfStepE_all`. -/
theorem not_wfStep {sel : Nat → Bool} (hX : Consistent L K Assumptions.all mem0 X) :
    ¬ Assumption.WfStep sel L K mem0 Assumptions.all := by
  intro h
  have hz : Assumptions.LeaderZero
      (X.snoc 0 ⟨0, .elect 4294967295 0 5⟩ (fun _ => none)) :=
    h X _ hX le_snoc (Execution.notifiedInOrder_of_eq rfl) (Execution.noNewRead_snoc rfl)
      Assumptions.electZero (by simp [Assumptions.all])
  have h5 := hz (0, (X.tr 0).length) 0 0 5 (by
    unfold Execution.Elect
    rw [snoc_get]
    simp)
  cases h5

end PTX.Kernels.FlashKdaFwd.Proof.Progress

end
end

section

public section

/-!
# The assumption and code premises of the progress skeleton, for the FlashKDA kernel

`Progress.lean` proves progress for any kernel from three structures of premises. Two of them
are proved here for the FlashKDA kernel:

* `codeOk`: the facts of the code. The 3,836 instructions contain no mode vote, no
  cluster-barrier operation, no `setmaxnreg`, no `cp.async.wait_group`, no `tcgen05`
  instruction, no linear bulk copy, no `cp.async.mbarrier.arrive`, no cancellation request and
  no `bar.arrive` (each a check of the decoded code by kernel evaluation), so no consistent
  execution has an event of such a kind.
* `asmOk`: the assumptions' execution constraints, with elected lane `0`: `wfStepE_all`,
  `wf_appendLanes`, `zero_member` and `leaderZero` of `Asm.lean`.

Also here: `readWf_of_safe` proves the field `Premises.readWf` of the third structure from the
safety goal (no operation writes the packed-offsets array).

The third structure, `Premises`, is what remains: one group of facts per class of pending
thread or operation, to be supplied by the thread layer and the protocol layer. `Machine.lean`
states the theorem against the kernel's thread machine.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Progress

open PTX PTX.V5.Progress PTX.Step PTX.Kernels.FlashKdaFwd PTX.V5.Cert

noncomputable section

/-! ### The facts of the code -/

/-- The code has no mode vote. -/
theorem kernel_noVoteMode :
    Decoded.kernel.code.all (fun ins => !voteModeOp ins.op) = true := by decide +kernel

/-- The code has no cluster-barrier operation. -/
theorem kernel_noCluster :
    Decoded.kernel.code.all (fun ins => !Scan.clusterOp ins.op) = true := by decide +kernel

/-- The code has no `setmaxnreg`. -/
theorem kernel_noSetMaxReg :
    Decoded.kernel.code.all (fun ins => !Scan.setMaxRegOp ins.op) = true := by decide +kernel

/-- The code has no `cp.async.wait_group`. -/
theorem kernel_noAsyncWait :
    Decoded.kernel.code.all (fun ins => !Scan.asyncWaitOp ins.op) = true := by decide +kernel

/-- The code has no `tcgen05` instruction. -/
theorem kernel_noTc :
    Decoded.kernel.code.all (fun ins => !Scan.tcAnyOp ins.op) = true := by decide +kernel

/-- The code has no linear bulk copy. -/
theorem kernel_noBulk :
    Decoded.kernel.code.all (fun ins => !Scan.bulkOp ins.op) = true := by decide +kernel

/-- The code has no `cp.async.mbarrier.arrive`. -/
theorem kernel_noAsyncArrive :
    Decoded.kernel.code.all (fun ins => !Scan.asyncArriveOp ins.op) = true := by decide +kernel

/-- The code has no cancellation request. -/
theorem kernel_noClc :
    Decoded.kernel.code.all (fun ins => !Scan.clcOp ins.op) = true := by decide +kernel

/-- The code has no `bar.arrive`. -/
theorem kernel_noBarArrive : Decoded.kernel.NoBarArrive := by
  unfold Kernel.NoBarArrive
  decide +kernel

variable {L : Launch} {mem0 : Mem0} {A : List Assumption} {X : Execution}

/-- **No event of a consistent execution has an absent kind.** -/
theorem kernel_kinds (hX : Consistent L Decoded.kernel A mem0 X) {i : EvId} {e : Event}
    (he : X.get i = some e) : absent e.kind = false := by
  obtain ⟨pc, k⟩ := e
  cases k
  case cluster => exact (noClusterEvent_of_scan hX kernel_noCluster he).elim
  case setMaxReg => exact (noRegisterEvent_of_scan hX kernel_noSetMaxReg he).elim
  case asyncWait => exact (noAsyncWait_of_scan hX kernel_noAsyncWait he).elim
  case tc => exact (noTc_of_scan hX kernel_noTc i pc _ he).elim
  case copy => exact (noCopy_of_scan hX kernel_noBulk ⟨pc, he⟩).elim
  case asyncArrive => exact (noAsyncArrive_of_scan hX kernel_noAsyncArrive he).elim
  case clcIssue => exact (noClcIssue_of_scan hX kernel_noClc he).elim
  case bar id cnt mode =>
    cases mode
    · rfl
    · exact (Consistent.noBarArrive kernel_noBarArrive hX i pc id cnt he).elim
  all_goals rfl

/-- **The facts of the code** (proved). -/
theorem codeOk : CodeOk L Decoded.kernel mem0 A :=
  ⟨kernel_noVoteMode, fun _ hX _ _ he => kernel_kinds hX he⟩

/-! ### The assumptions -/

/-- **The assumption interface, with elected lane 0** (proved). -/
theorem asmOk {K : Kernel} : AsmOk L K mem0 Assumptions.all 0 where
  step := wfStepE_all
  lanes _ hX _ ev h := wf_appendLanes hX _ ev h
  member := zero_member
  det _ hX := leaderZero hX

/-- **No operation of a consistent execution writes a byte of the packed-offsets array**, given
safety: such a write is the undefined behaviour the assumption `inputReadOnly` declares, one
disjunct of `Unsafe`. -/
theorem noOffsetWrite {K : Kernel} (hs : SafeGoal K Assumptions.all L mem0)
    (hX : Consistent L K Assumptions.all mem0 X) :
    ¬ Assumptions.inputReadOnly.ub L mem0 X := fun h => by
  have hub : ∃ a ∈ Assumptions.all, a.ub L mem0 X :=
    ⟨Assumptions.inputReadOnly, by simp [Assumptions.all], h⟩
  exact hs.2 X hX (by unfold Unsafe; simp [hub])

/-- **The premise `Premises.readWf` of the skeleton, proved from safety**: an appended read
whose bytes have sources keeps the assumptions' constraints, because no operation writes the
packed-offsets array. -/
theorem readWf_of_safe {K : Kernel} (hs : SafeGoal K Assumptions.all L mem0)
    (hX : Consistent L K Assumptions.all mem0 X) (g pc : Nat) (a : Acc)
    (bs : List (Option Byte)) (r : Nat → Option AsyncCopy.Ref)
    (h : ∀ e, NewRead L mem0 X g e r a bs) :
    ∀ a' ∈ Assumptions.all, a'.wf L mem0 (X.snoc g ⟨pc, .rd a bs⟩ r) :=
  wf_snoc_read_of_noOffsetWrite hX (noOffsetWrite hs hX) (h ⟨pc, .rd a bs⟩)

end

end PTX.Kernels.FlashKdaFwd.Proof.Progress

/-! # Three code facts the progress proof needs

No store of the kernel has release semantics, the kernel has no atomic instruction, and it has
no thread-level `fence` (its fences are the proxy fences and the mbarrier-initialization
fences). Each is one evaluated scan of the decoded program; they are the premises `noRelease`,
`noReleaseRmw` and `noFence` of `Progress.lean`. With the canonical polls of `Top/Static.lean`
they give the premise `guard` on every execution that is not unsafe (`syncGuarded`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Progress
open PTX PTX.Proof PTX.V5.Cert

variable {L : Launch} {mem0 : Mem0} {A : List Assumption} {X : Execution}

set_option maxRecDepth 100000 in
private theorem noReleaseCode :
    kernel.code.all (fun ins => !Scan.releaseWriteOp ins.op) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem noAtomicCode : kernel.code.all (fun ins => !Scan.rmwOp ins.op) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem noThreadFenceCode :
    kernel.code.all (fun ins => !Scan.fenceThreadOp ins.op) = true := by
  decide +kernel

/-- No store of the kernel has release semantics. -/
theorem noReleasingStore (hX : Consistent L kernel A mem0 X) {i : EvId} {pc : Nat} {a : Acc}
    {bs : List Byte} (he : X.get i = some ⟨pc, .wr a bs⟩) : a.release = false :=
  noReleaseWrite_of_scan hX noReleaseCode he

/-- The kernel makes no atomic read-modify-write event. -/
theorem noAtomicEvent (hX : Consistent L kernel A mem0 X) {i : EvId} {pc : Nat} {a : Acc}
    {old : List (Option Byte)} {new : Option (List Byte)}
    (he : X.get i = some ⟨pc, .rmw a old new⟩) : False :=
  noRmw_of_scan hX noAtomicCode he

/-- The kernel makes no thread-level fence. -/
theorem noThreadFence (hX : Consistent L kernel A mem0 X) {i : EvId} {s : FenceSem}
    {scope : MbarScope} : ¬ X.ThreadFence i s scope := by
  rintro ⟨_, he⟩
  exact noThreadFence_at_of_scan hX noThreadFenceCode he

/-- **Synchronization is guarded** in every consistent execution that is not unsafe: successful
polls are at canonical spin loops (`Top.poll_canonical`), no memory order comes from a
release/acquire pair or a thread fence (the code has neither), and no mbarrier record faults
(a fault is undefined behaviour). -/
theorem syncGuarded (hX : Consistent L kernel Assumptions.all mem0 X)
    (hsafe : ¬ Unsafe L kernel Assumptions.all mem0 X) : SyncGuarded L kernel X where
  spin _ _ _ _ _ _ he := Top.poll_canonical hX he
  noMemSync e f := ⟨noSynchronizesWith_of (fun _ _ _ _ he => noReleasingStore hX he)
    (fun _ _ _ _ _ he => (noAtomicEvent hX he).elim) e f,
    not_fenceSync_of_noFence (fun _ _ _ => noThreadFence hX) e f⟩
  noFault m _ _ r _ hr _ _ _ := by
    cases hf : r.fault with
    | none => rfl
    | some f =>
      refine absurd ?_ hsafe
      exact .inr (.inr (.inr (.inr (.inr (.inl (.inl
        ⟨m, r, List.mem_of_getElem? hr, by simp [hf]⟩))))))

end PTX.Kernels.FlashKdaFwd.Proof.Progress

end

public section

/-!
# The termination skeleton: bounded executions, from a rank on the machines' states

`Correct.terminates` says that one number bounds the counted size of every consistent
execution (`BoundGoal`: `∃ N, ∀ X, Consistent L K A mem0 X → X.size L ≤ N`). The size counts
the threads' events except failed `mbarrier.try_wait` polls, plus the stages of the
asynchronous operations those events issue. The statement asks only for the existence of the
bound, so no closed formula appears in the theorem; the proof supplies a bound `n` on the
counted events of one thread, and the library turns it into a bound on the size
(`terminates_of_count`: it multiplies by the number of threads and by a grid-dependent bound on
the asynchronous stages of one event).

The bound on one thread is a rank argument (`V5.Frame.count_le`): a natural number `rank g d` for
every state `d` of thread `g`'s site machine such that no step of the machine raises it and
every counted event lowers it by at least one. Then the thread's counted events are at most the
rank of its first state plus two (an event into a dead state, and its undefined behaviour). The
step condition is asked only along consistent executions and from states that satisfy the
machine's invariant, so the rank may use what the invariant knows (for instance that the tile
counter of a loop state is at most the tile count of the thread's sequence).

Failed polls need no bound: they are not counted, and the rank is not asked to fall at them.

`BoundPremises` are the premises (the machines, the rank, its step condition, the bound on the
first states). `bound_of` is the generic theorem; `terminates` is its instance for the FlashKDA
kernel, which needs no further hypothesis: the kernel issues no linear bulk copy (`codeOk`), so
the library's condition on copy sizes is vacuous. Unlike the progress skeleton, nothing here
depends on the assumptions' execution constraints.

The rank for this kernel (`Proof/Ref/Assembly/ProgressNums.lean` defines it): per role, the
events left before the tile loop, plus `(T - t) * W` for the tiles not yet started (`T` the tile
count of the CTA's sequence, `t` the loop counter, `W` the counted events of one tile: 268 for
a compute thread, 72 for the load leader, at most 2,163 for the store leader), plus the events
left in the current tile and after the loop.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Progress

open PTX PTX.Kernels.FlashKdaFwd

noncomputable section

variable {K : Kernel} {A : List Assumption} {L : Launch}

/-- **The premises of the termination skeleton**: sound machines that follow every consistent
execution, and a rank on their states, at most `n` at the first state, that every step along a
consistent execution lowers by the event's count. -/
structure BoundPremises (C : (g : Nat) → V5.SiteMachine .inline K A L g) (mem0 : Mem0)
    (rank : (g : Nat) → (C g).D → Nat) (n : Nat) : Prop where
  /-- Every thread's site machine is sound. -/
  sound : ∀ g < L.threads, (C g).Sound
  /-- Every consistent execution is followed by the machines. -/
  tracked : ∀ X, Consistent L K A mem0 X → V5.Frame.Tracked C X
  /-- A step from the state before the thread's `k`-th event, which satisfies the machine's
  invariant, does not raise the rank, and lowers it when the event is counted (every event but
  a failed poll). -/
  dec : ∀ X, Consistent L K A mem0 X → ∀ g < L.threads, ∀ k d d' e,
    (X.tr g)[k]? = some e → V5.Frame.stateAt C X g k = some (some d) → (C g).inv d →
    (C g).next d e = some (some d') → rank g d' + (if e.counts then 1 else 0) ≤ rank g d
  /-- The rank of a thread's first state is at most `n`. -/
  init : ∀ g < L.threads, rank g (C g).init ≤ n

/-- **A thread's counted events are at most `n + 2`.** -/
theorem BoundPremises.counts_le {C : (g : Nat) → V5.SiteMachine .inline K A L g} {mem0 : Mem0}
    {rank : (g : Nat) → (C g).D → Nat} {n : Nat} (B : BoundPremises C mem0 rank n)
    {X : Execution} (hX : Consistent L K A mem0 X) {g : Nat} (hg : g < L.threads) :
    (X.tr g).countP Event.counts ≤ n + 2 := by
  have h := V5.Frame.count_le B.sound hX hg (B.tracked X hX) (rank g) (fun _ => false) 0
    fun k d d' e he hσ hinv hn => by simpa using B.dec X hX g hg k d d' e he hσ hinv hn
  have h0 := B.init g hg
  simp only [Nat.zero_mul, Nat.add_zero] at h
  omega

/-- **Bounded executions**, for a kernel that issues no linear bulk copy. -/
theorem bound_of {C : (g : Nat) → V5.SiteMachine .inline K A L g} {mem0 : Mem0}
    {rank : (g : Nat) → (C g).D → Nat} {n : Nat} (hc : CodeOk L K mem0 A)
    (B : BoundPremises C mem0 rank n) : BoundGoal K A L mem0 :=
  terminates_of_count (n + 2) (fun _ hX _ hg => B.counts_le hX hg)
    fun _ hX i _ ⟨_, hi⟩ => (hc.no_kind hX (i := i) rfl hi).elim

/-- **Termination of the FlashKDA kernel**, from the rank premises. -/
theorem terminates
    {C : (g : Nat) → V5.SiteMachine .inline Decoded.kernel Assumptions.all L g} {mem0 : Mem0}
    {rank : (g : Nat) → (C g).D → Nat} {n : Nat} (B : BoundPremises C mem0 rank n) :
    BoundGoal Decoded.kernel Assumptions.all L mem0 :=
  bound_of codeOk B

end

end PTX.Kernels.FlashKdaFwd.Proof.Progress

end

end

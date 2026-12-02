-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Cert.CodeCert
public import Lemmas.V5.Cert.StaticSafe
public import Lemmas.V5.Cert.StaticTc
public import Lemmas.V5.Domain.WarpUniform
public import Lemmas.Exec.Execution.NoAsync
public import Lemmas.Kernel.SharedLifetime
public import Lemmas.Hw.CtaBarrier.CtaBarrierFault
public import Lemmas.Hw.MBarrier.BarrierOrdinal
public import Lemmas.Protocol.RegionOrder
public import Lemmas.Kernel.Obligation
public import Lemmas.Hw.Step.Released
public import Lemmas.V5.NotEvent

@[expose] public section

/-! # Safety for kernels with statically restricted instructions or events

Connects the static instruction scan to safety proofs for plain kernels and kernels using
mbarriers, bulk copies, and Tensor Core operations. -/

namespace PTX.V5
open PTX PTX.V5.Cert PTX.V5.Core

noncomputable section

variable {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0} {X : Execution}

/-! ## Zero-context `Op` predicate equivalences (`cases op <;> rfl`) -/

private theorem not_isTcOp_eq (op : Op) : (!isTcOp op) = (!Scan.tcAnyOp op) := by
  cases op <;> rfl

private theorem clc_flag_imp (op : Op)
    (h : (match op with | .clcTryCancel .. | .clcQuery .. => false | _ => true) = true) :
    (!Scan.clcOp op) = true := by
  cases op <;> simp_all [Scan.clcOp]

private theorem cluster_flag_eq (op : Op) :
    (match op with | .cluster .. => false | _ => true) = (!Scan.clusterOp op) := by
  cases op <;> rfl

private theorem setMaxReg_flag_eq (op : Op) :
    (match op with | .setMaxReg .. => false | _ => true) = (!Scan.setMaxRegOp op) := by
  cases op <;> rfl

private theorem bulk_rel_imp_not_bulkOp (op : Op)
    (hR : (match op with
      | .mem m => m.sem != .release
      | .asyncStore _ => false
      | _ => true) = true)
    (hB : !isBulkOp op = true) :
    (!Scan.bulkOp op) = true := by
  cases op with
  | mem m => cases m.sem <;> simp_all [Scan.bulkOp]
  | _ => cases hB; try rfl
         all_goals simp_all

private theorem mbarInval_flag_eq (op : Op) :
    (match op with | .mbarInval .. => false | _ => true) = (!Scan.invalOp op) := by
  cases op <;> rfl

private theorem tensorPrefetch_flag_imp (op : Op)
    (h : (match op with | .prefetchTensor .. | .prefetchBulk .. => false | _ => true) = true) :
    (!Scan.tensorPrefetchOp op) = true := by
  cases op <;> simp_all [Scan.tensorPrefetchOp]

private theorem barArrive_flag_eq (op : Op) :
    (match op with | .barArrive .. => false | _ => true) = (!op.isBarArrive) := by
  cases op <;> rfl

private def isBarClass : EventClass → Bool
  | .barSync | .barArrive => true
  | _ => false

private theorem bar_flag_eq (op : Op) :
    (match op with | .barSync .. | .barSyncN .. | .barArrive .. => false | _ => true) =
      (!isBarClass (opEventClass op)) := by
  cases op with
  | mem a =>
    simp only [opEventClass]
    split <;> rfl
  | warp w =>
    simp only [opEventClass]
    split <;> rfl
  | fence f => cases f <;> rfl
  | _ => rfl

private theorem reuseMma_flag_eq (op : Op) :
    (match op with | .tcMma m => !m.collectorA.reuses && !m.collectorB.reuses | _ => true) =
      noReuseOp op := by
  cases op <;> rfl

private theorem packedTcSt_flag_eq (op : Op) :
    (match op with | .tcSt _ _ (.packed16 _) => false | _ => true) = notPackedTcSt op := by
  cases op with
  | tcSt _ _ sh => cases sh <;> rfl
  | _ => rfl

private theorem not_aligned_imp_not_matrix (op : Op) (h : (!op.aligned) = true) :
    (!isMatrixClass (opEventClass op)) = true := by
  cases op with
  | mem ma =>
    simp only [opEventClass]
    split <;> rfl
  | warp w =>
    simp only [opEventClass]
    split <;> rfl
  | fence f => cases f <;> rfl
  | matrix i => simp [Op.aligned] at h
  | _ => rfl

private theorem not_aligned_imp_not_setMaxReg (op : Op) (h : (!op.aligned) = true) :
    (!Scan.setMaxRegOp op) = true := by
  cases op <;> simp_all [Op.aligned, Scan.setMaxRegOp]

/-! ## Individual flag bridges -/

theorem noTc_of_flags (hX : Consistent L K A mem0 X)
    (hf : (scanStaticFlags K.code).noTc = true) : X.NoTc := by
  have hall := scanStaticFlags_mem (proj := StaticFlags.noTc)
    (p := fun ins => !isTcOp ins.op) (fun _ _ => rfl) rfl hf
  refine noTc_of_scan hX (List.all_eq_true.mpr fun ⟨_, op⟩ hm => ?_)
  rw [← not_isTcOp_eq]
  exact List.all_eq_true.mp hall _ hm

theorem noClc_of_flags (hX : Consistent L K A mem0 X)
    (hf : (scanStaticFlags K.code).noClc = true) : ¬ ClcUnsafe L X := by
  have hall := scanStaticFlags_mem (proj := StaticFlags.noClc)
    (p := fun ins => match ins.op with | .clcTryCancel .. | .clcQuery .. => false | _ => true)
    (fun _ _ => rfl) rfl hf
  refine noClcUnsafe_of_scan hX (List.all_eq_true.mpr fun ⟨_, op⟩ hm => ?_)
  exact clc_flag_imp op (List.all_eq_true.mp hall _ hm)

theorem noCluster_of_flags (hX : Consistent L K A mem0 X)
    (hf : (scanStaticFlags K.code).noCluster = true) : ¬ ClusterFault L X := by
  have hall := scanStaticFlags_mem (proj := StaticFlags.noCluster)
    (p := fun ins => match ins.op with | .cluster .. => false | _ => true)
    (fun _ _ => rfl) rfl hf
  refine noClusterFault_of_scan hX (List.all_eq_true.mpr fun ⟨_, op⟩ hm => ?_)
  rw [← cluster_flag_eq]
  exact List.all_eq_true.mp hall _ hm

theorem noSetMaxReg_of_flags (hX : Consistent L K A mem0 X)
    (hf : (scanStaticFlags K.code).noSetMaxReg = true) : ¬ SetMaxNReg.UnsafeAt A L X := by
  have hall := scanStaticFlags_mem (proj := StaticFlags.noSetMaxReg)
    (p := fun ins => match ins.op with | .setMaxReg .. => false | _ => true)
    (fun _ _ => rfl) rfl hf
  refine noRegisterUnsafe_of_scan hX (List.all_eq_true.mpr fun ⟨_, op⟩ hm => ?_)
  rw [← setMaxReg_flag_eq]
  exact List.all_eq_true.mp hall _ hm

theorem noCopy_of_flags (hX : Consistent L K A mem0 X)
    (hbulk : (scanStaticFlags K.code).noBulk = true)
    (hrel : (scanStaticFlags K.code).noRelease = true)
    {i : EvId} {s : AsyncCopy.Spec} (hc : X.Copy i s) : False := by
  have hallB := scanStaticFlags_mem (proj := StaticFlags.noBulk)
    (p := fun ins => !isBulkOp ins.op) (fun _ _ => rfl) rfl hbulk
  have hallR := scanStaticFlags_mem (proj := StaticFlags.noRelease)
    (p := fun ins => match ins.op with
      | .mem m => m.sem != .release | .asyncStore _ => false | _ => true)
    (fun _ _ => rfl) rfl hrel
  refine noCopy_of_scan hX (List.all_eq_true.mpr fun ⟨_, op⟩ hm => ?_) hc
  exact bulk_rel_imp_not_bulkOp op
    (List.all_eq_true.mp hallR _ hm) (List.all_eq_true.mp hallB _ hm)

theorem noMbarInval_of_flags (hX : Consistent L K A mem0 X)
    (hf : (scanStaticFlags K.code).noMbarInval = true)
    {v : EvId} {m : Loc} (hi : X.MbInval v m) : False := by
  have hall := scanStaticFlags_mem (proj := StaticFlags.noMbarInval)
    (p := fun ins => match ins.op with | .mbarInval .. => false | _ => true)
    (fun _ _ => rfl) rfl hf
  refine noMbarInval_of_scan hX (List.all_eq_true.mpr fun ⟨_, op⟩ hm => ?_) hi
  rw [← mbarInval_flag_eq]
  exact List.all_eq_true.mp hall _ hm

theorem noTensorPrefetch_of_flags (hX : Consistent L K A mem0 X)
    (hf : (scanStaticFlags K.code).noTensorPrefetch = true)
    {i : EvId} {al : Nat} {s : TensorPrefetch.Spec}
    (hp : X.TensorPrefetchIssue i al s) : False := by
  have hall := scanStaticFlags_mem (proj := StaticFlags.noTensorPrefetch)
    (p := fun ins => match ins.op with
      | .prefetchTensor .. | .prefetchBulk .. => false | _ => true)
    (fun _ _ => rfl) rfl hf
  refine noTensorPrefetch_of_scan hX (List.all_eq_true.mpr fun ⟨_, op⟩ hm => ?_) hp
  exact tensorPrefetch_flag_imp op (List.all_eq_true.mp hall _ hm)

theorem noBarArrive_of_flags (hf : (scanStaticFlags K.code).noBarArrive = true) :
    K.NoBarArrive := by
  have hall := scanStaticFlags_mem (proj := StaticFlags.noBarArrive)
    (p := fun ins => match ins.op with | .barArrive .. => false | _ => true)
    (fun _ _ => rfl) rfl hf
  refine List.all_eq_true.mpr fun ⟨_, op⟩ hm => ?_
  rw [← barArrive_flag_eq]
  exact List.all_eq_true.mp hall _ hm

theorem noBar_of_flags (hX : Consistent L K A mem0 X)
    (hf : (scanStaticFlags K.code).noBar = true) :
    ∀ e id count pc, ¬ X.IsBarrier e id count pc := by
  have hall := scanStaticFlags_mem (proj := StaticFlags.noBar)
    (p := fun ins => match ins.op with
      | .barSync .. | .barSyncN .. | .barArrive .. => false | _ => true)
    (fun _ _ => rfl) rfl hf
  have hbar : checkSliceExcludes K.code isBarClass = true :=
    List.all_eq_true.mpr fun ⟨_, op⟩ hm => by
      rw [← bar_flag_eq]; exact List.all_eq_true.mp hall _ hm
  intro e id count pc hb
  exact not_event_of_code hX hbar (pred := (· = .bar id count .sync))
    (by intro f h; cases h)
    (by rintro c _ h rfl; cases c <;> first | rfl | cases h) hb rfl

theorem noRmw_of_flags (hX : Consistent L K A mem0 X)
    (hf : (scanStaticFlags K.code).noRmw = true)
    {i : EvId} {pc : Nat} {a : Acc} {old : List (Option Byte)} {new : Option (List Byte)}
    (he : X.get i = some ⟨pc, .rmw a old new⟩) : False := by
  have hall := scanStaticFlags_mem (proj := StaticFlags.noRmw)
    (p := fun ins => match ins.op with
      | .mem m => match m.kind with | .rmw _ | .reduce _ => false | _ => true
      | .asyncStore s => s.reduce.isNone
      | _ => true)
    (fun _ _ => rfl) rfl hf
  refine noAtomicEvent_of_scan hX (List.all_eq_true.mpr fun ⟨_, op⟩ hm => ?_) he
  have h := List.all_eq_true.mp hall _ hm
  cases op with
  | mem m =>
    have hnr : m.rule ≠ some .threadAtomic := by
      unfold MemAccess.rule
      dsimp only
      split
      · split_ifs <;> simp
      · split_ifs <;> simp
      · split_ifs <;> simp
      · split_ifs <;> simp
      · simp_all
      · simp_all
      · simp
    simp [Scan.atomicOp, hnr]
  | _ => simp [Scan.atomicOp]

theorem collectorSafe_of_flags (hX : Consistent L K A mem0 X)
    (hf : (scanStaticFlags K.code).noReuseMma = true) : TcMma.CollectorSafe X := by
  have hall := scanStaticFlags_mem (proj := StaticFlags.noReuseMma)
    (p := fun ins => match ins.op with
      | .tcMma m => !m.collectorA.reuses && !m.collectorB.reuses | _ => true)
    (fun _ _ => rfl) rfl hf
  refine collectorSafe_of_scan hX (List.all_eq_true.mpr fun ⟨_, op⟩ hm => ?_)
  rw [← reuseMma_flag_eq]
  exact List.all_eq_true.mp hall _ hm

theorem tcSt_value_bytes_of_flags (hX : Consistent L K A mem0 X)
    (hf : (scanStaticFlags K.code).noPackedTcSt = true)
    {st : EvId} {a : Nat} {vals : List Value} {sh : TcShape}
    (hs : X.TSt st a vals sh) {v : Value} (hv : v ∈ vals) : v.bytes = 4 := by
  have hall := scanStaticFlags_mem (proj := StaticFlags.noPackedTcSt)
    (p := fun ins => match ins.op with | .tcSt _ _ (.packed16 _) => false | _ => true)
    (fun _ _ => rfl) rfl hf
  refine tcSt_value_bytes_of_scan hX (List.all_eq_true.mpr fun ⟨_, op⟩ hm => ?_) hs hv
  rw [← packedTcSt_flag_eq]
  exact List.all_eq_true.mp hall _ hm

theorem noTma_of_flags (hX : Consistent L K A mem0 X) (hK : K.NoTma) : X.NoTma :=
  noTma_of_consistent hK hX

/-- Any kernel with `noAligned = true` and `noTc = true` has no `AlignedMismatch`. -/
theorem noAlignedMismatch_of_flags (hX : Consistent L K A mem0 X)
    (hal : (scanStaticFlags K.code).noAligned = true)
    (htc : (scanStaticFlags K.code).noTc = true) : ¬ AlignedMismatch L K X := by
  have hallA := scanStaticFlags_mem (proj := StaticFlags.noAligned)
    (p := fun ins => !ins.op.aligned) (fun _ _ => rfl) rfl hal
  have hnoTc := noTc_of_flags hX htc
  have hnoMat : checkSliceExcludes K.code isMatrixClass = true :=
    List.all_eq_true.mpr fun ⟨_, op⟩ hm =>
      not_aligned_imp_not_matrix op (List.all_eq_true.mp hallA _ hm)
  have hnoReg : K.code.all (fun ins => !Scan.setMaxRegOp ins.op) = true :=
    List.all_eq_true.mpr fun ⟨_, op⟩ hm =>
      not_aligned_imp_not_setMaxReg op (List.all_eq_true.mp hallA _ hm)
  have hbar_not_al : ∀ {e : EvId} {pc : Nat} {k : Kind},
      X.get e = some ⟨pc, k⟩ → Execution.isBar ⟨pc, k⟩ = true →
      K.alignedAt pc = false := by
    intro e pc k he hbar
    rcases Core.get_source hX he with ⟨_, hf⟩ | ⟨_, ins, _, _, hc, _⟩
    · cases hf; simp [Execution.isBar] at hbar
    · have ha := List.all_eq_true.mp hallA ins (List.mem_of_getElem? hc)
      simp only [Kernel.alignedAt, hc]
      simpa using ha
  have hcl_not_al : ∀ {e : EvId} {pc : Nat} {op : ClusterOp},
      X.get e = some ⟨pc, .cluster op⟩ → op.aligned = false := by
    intro e pc op he
    rcases Core.get_source hX he with ⟨_, hf⟩ | ⟨_, ins, _, _, hc, hf⟩
    · cases hf
    · have hclass : opEventClass ins.op = .cluster := by
        have h := fires_eventClass hf
        generalize opEventClass ins.op = c at h ⊢
        cases c <;> first | rfl | cases h
      have ha := List.all_eq_true.mp hallA ins (List.mem_of_getElem? hc)
      cases hop : ins.op
      all_goals simp only [hop, opEventClass] at hclass
      all_goals try contradiction
      all_goals try (split at hclass <;> contradiction)
      case cluster src =>
        rw [hop, Core.cluster_tmpl] at hf
        obtain rfl := (Kind.cluster.inj (congrArg Event.kind hf.1)).symm
        simpa [hop, Op.aligned] using ha
  have hno_ev : ∀ c : AlignedClass, ∀ {e : EvId} {ev : Event},
      X.get e = some ev → c.member ev = true → c.aligned K ev = true → False := by
    intro c e ⟨pc, k⟩ he hm ha
    cases c with
    | tc =>
      obtain ⟨a, rfl⟩ := isTcColl_kind hm
      exact hnoTc e pc a he
    | bar =>
      have := hbar_not_al he hm
      simp [AlignedClass.aligned, this] at ha
    | cluster =>
      cases k <;> simp [AlignedClass.member, isCluster] at hm
      rename_i op
      have := hcl_not_al he
      simp [AlignedClass.aligned, this] at ha
    | setMaxReg =>
      cases k <;> simp [AlignedClass.member, SetMaxNReg.isRequest] at hm
      exact noRegisterEvent_of_scan hX hnoReg he
    | matrix =>
      cases k <;> simp [AlignedClass.member, isMatrix] at hm
      exact not_event_of_code hX hnoMat (pred := fun k => ∃ op a b, k = .matrix op a b)
        (by rintro f ⟨_, _, _, h⟩; cases h)
        (by rintro cls _ h ⟨_, _, _, rfl⟩; cases cls <;> simp_all [EventInClass, isMatrixClass])
        he ⟨_, _, _, rfl⟩
  rintro ⟨c, ⟨e, f, pe, pf, ke, kf, -, he, hf, hme, hmf, -, hal2, -⟩ |
    ⟨e, f, ⟨pe, ke⟩, -, he, hme, hae, -⟩⟩
  · rcases Bool.or_eq_true _ _ |>.mp hal2 with ha | ha
    · exact hno_ev c he hme ha
    · exact hno_ev c hf hmf ha
  · cases c with
    | bar =>
      cases ke <;> simp [AlignedClass.exitMember, Kernel.isAlignedCtaBar] at hme
      have := hbar_not_al he rfl
      simp [AlignedClass.aligned, this] at hae
    | _ =>
      simp only [AlignedClass.exitMember] at hme
      exact hno_ev _ he hme hae

/-! ## Static warp uniformity -/

private theorem visit_guard {K : Kernel} {L : Launch} {g : Nat} {t : TState}
    {ev : Option Event} {b : Bool} (h : (visit K L g t ev).guard = some b) :
    ∃ ins, K.code[t.pc]? = some ins ∧ ins.op.uniform = true ∧ ins.guard.isSome = true := by
  unfold visit at h
  simp only at h
  split at h
  · rename_i ins hins
    split_ifs at h with hc
    · simp only [Bool.and_eq_true] at hc
      exact ⟨ins, hins, hc.1, hc.2⟩
  · cases h

/-- The instruction of a record with a guard value compares a lane value between the threads of
its uniform scope. -/
private theorem visit_compared_guard {K : Kernel} {L : Launch} {g : Nat} {t : TState}
    {ev : Option Event} {b : Bool} (h : (visit K L g t ev).guard = some b) :
    ∃ ins, K.code[t.pc]? = some ins ∧ Domain.laneCompared ins = true := by
  obtain ⟨ins, hins, hu, hg⟩ := visit_guard h
  exact ⟨ins, hins, by simp [Domain.laneCompared, hu, hg]⟩

/-- The instruction of a record with an index compares a lane value between the threads of its
uniform scope. -/
private theorem visit_compared_index {K : Kernel} {L : Launch} {g : Nat} {t : TState}
    {ev : Option Event} {x : Nat} (h : (visit K L g t ev).index = some x) :
    ∃ ins, K.code[t.pc]? = some ins ∧ Domain.laneCompared ins = true := by
  dsimp only [visit] at h
  split at h
  · rename_i ins hins
    refine ⟨ins, hins, ?_⟩
    unfold uniIndex at h
    split at h
    · simp_all [Domain.laneCompared]
    · cases h
  · cases h

private theorem walk_state {L : Launch} {K : Kernel} {A : List Assumption} {g : Nat}
    {t : TState} {es : List Event} {vs : List Visit} (h : Walk K A L g t es vs)
    {i : Nat} {v : Visit} (hv : vs[i]? = some v) : ∃ s ev, v = visit K L g s ev := by
  induction h generalizing i with
  | stop => simp at hv
  | @tau t _ _ _ _ _ ih =>
    cases i with
    | zero => exact ⟨t, none, (Option.some.inj hv).symm⟩
    | succ i => exact ih hv
  | @ev t _ e _ _ _ _ ih =>
    cases i with
    | zero => exact ⟨t, some e, (Option.some.inj hv).symm⟩
    | succ i => exact ih hv
  | @last t e _ =>
    have hi : i = 0 := by have := (List.getElem?_eq_some_iff.mp hv).1; simpa using this
    subst i
    exact ⟨t, some e, (Option.some.inj hv).symm⟩

/-- **No warp-divergent execution** for a kernel without instructions that compare a guard or an
index between lanes. -/
theorem not_warpDivergent {L : Launch} {K : Kernel} {A : List Assumption} {X : Execution}
    (hK : (K.code.all fun ins => !Domain.laneCompared ins) = true) : ¬ WarpDivergent L K A X := by
  rintro ⟨g, h, hg, hh, hgh, eg, eh, vg, vh, hpg, hph, hwg, hwh, i, j, pc, vi, vj, hvi, hvj,
    hpi, hpj, hgrp, hdis, hng, hnh, hnot⟩
  obtain ⟨s, ev, rfl⟩ := walk_state hwg hvi
  obtain ⟨ins, hins, hl⟩ : ∃ ins, K.code[s.pc]? = some ins ∧ Domain.laneCompared ins = true := by
    rcases hdis with ⟨b, -, hb, -, -⟩ | ⟨x, -, hx, -, -⟩
    · exact visit_compared_guard hb
    · exact visit_compared_index hx
  have hall := List.all_eq_true.mp hK ins (List.mem_of_getElem? hins)
  simp [hl] at hall

/-- Static exclusion of all instructions that compare values between lanes. -/
theorem noWarpDivergent_of_flags
    (hK : (K.code.all fun ins => !Domain.laneCompared ins) = true) :
    ¬ WarpDivergent L K A X :=
  not_warpDivergent hK

/-! ## Safety for restricted event classes -/

/-- A cluster fault requires an event that issues a cluster instruction. -/
private theorem not_clusterFault_of_no_event
    (hc : ∀ v pc op, X.get v ≠ some ⟨pc, .cluster op⟩) : ¬ ClusterFault L X := by
  rintro ⟨c, -, s, -, r, err, hsrc, -, hp, hf⟩
  cases r with
  | exit g e =>
    simp only [ClusterBarrier.Record.perform, ClusterBarrier.perform] at hp
    split at hp
    · cases hp; simp [ClusterBarrier.Error.isFault] at hf
    · cases hp
  | arrival cta warp release lanes =>
    simp only [ClusterBarrier.Record.perform] at hp
    split at hp
    · rename_i hv
      obtain ⟨p, hp'⟩ := List.exists_mem_of_ne_nil lanes (fun hnil => by
        have := (of_decide_eq_true hv).2.2.2.1
        simp only [ne_eq, List.map_eq_nil_iff] at this
        exact this hnil)
      obtain ⟨-, -, pc, al, hg⟩ := hsrc p hp'
      exact hc _ _ _ hg
    · cases hp; simp [ClusterBarrier.Error.isFault] at hf
  | wait cta warp lanes =>
    simp only [ClusterBarrier.Record.perform] at hp
    split at hp
    · rename_i hv
      obtain ⟨p, hp'⟩ := List.exists_mem_of_ne_nil lanes (fun hnil => by
        have := (of_decide_eq_true hv).2.2.2.1
        simp only [ne_eq, List.map_eq_nil_iff] at this
        exact this hnil)
      obtain ⟨-, -, pc, al, hg⟩ := hsrc p hp'
      exact hc _ _ _ hg
    · cases hp; simp [ClusterBarrier.Error.isFault] at hf

namespace PlainSafety

variable {L : Launch} {K : Kernel} {A : List Assumption} {mem0 : Mem0} {X : Execution}

/-- Without asynchronous events no stage completes an issued operation: every completing stage
names an issuing event of an asynchronous instruction. -/
theorem not_finalStage (hn : X.NoTma) {i : EvId} {p : AsyncCopy.Part} :
    ¬ AsyncCopy.FinalStage X i p := by
  rintro (⟨s, m, ⟨pc, hi⟩, -⟩ | ⟨s, ⟨pc, hi⟩, -⟩ | ⟨m, noinc, ⟨pc, hi⟩, -⟩ |
    ⟨⟨d, s, accum, mask, ⟨pc, hi⟩⟩ | ⟨c, ⟨pc, hi⟩⟩ | ⟨s, ⟨pc, hi⟩⟩, -⟩ |
    ⟨s, targets, c, ⟨pc, hi⟩, -⟩ | ⟨a, s, ⟨pc, hi⟩, -⟩ | ⟨a, s, ⟨pc, hi⟩, -⟩ |
    ⟨s, rank, m, ⟨pc, hi⟩, -⟩) <;> cases hn _ _ _ hi

/-- Without asynchronous events, every shared use is an access of the accessing thread's own
CTA, which completes before that thread's exit. -/
theorem no_sharedLifetimeUnsafe (hn : X.NoTma) (hout : ∀ g, L.threads ≤ g → X.tr g = [])
    (hlocal : ∀ e a w, X.Access e a w → a.loc.space = .shared → a.loc.cta = e.1 / L.block) :
    ¬ SharedLifetimeUnsafe L K A X := by
  rintro ⟨e, owner, hu, hbad⟩
  rcases hu with ⟨-, ⟨a, w, ha, hs, hcta⟩ | ⟨addr, action, ha⟩⟩ | ⟨i, s, -, ⟨pc, hi⟩, -⟩ |
    ⟨i, address, s, x, y, k, -, ⟨pc, hi⟩, -⟩ | ⟨i, address, s, -, ⟨pc, hi⟩, -⟩ |
    ⟨i, p, -, hf, -⟩
  · obtain ⟨i, rfl, ha⟩ := PTX.Execution.NoTma.intent_thread hn ha
    have hown : owner = i.1 / L.block := hcta.symm.trans (hlocal _ _ _ ha hs)
    rcases hbad with ⟨hne, -⟩ | ⟨hx, hfin⟩
    · exact hne hown
    · exact hfin (SharedFinished.of_access hout ha hown.symm hx)
  · rw [hn.objectAction_none] at ha; cases ha
  · cases hn _ _ _ hi
  · cases hn _ _ _ hi
  · cases hn _ _ _ hi
  · exact not_finalStage hn hf

/-- The event class excludes cluster-barrier faults. -/
theorem no_clusterFault (hn : X.NoTma) : ¬ ClusterFault L X :=
  not_clusterFault_of_no_event fun v pc _ he => by cases hn v pc _ he

/-- Without barrier events, barriers are matched. -/
theorem no_barMismatch_of (hn : X.NoTma) (hnb : ∀ e id count pc, ¬ X.IsBarrier e id count pc) :
    ¬ BarMismatch L X := by
  rintro (⟨g, h, i, j, id, id', count, count', pc, pc', -, hb, -⟩ |
    ⟨g, h, i, j, id, id', count, count', mode', pc, pc', -, hb, -⟩)
  · exact hnb _ _ _ _ hb
  · cases hn _ _ _ hb

/-- Without barrier events, no CTA barrier faults. -/
theorem no_ctaBarFault_of [Fact K.NoBarArrive] (hX : Consistent L K A mem0 X)
    (hnb : ∀ e id count pc, ¬ X.IsBarrier e id count pc) : ¬ CtaBarFault L X :=
  not_ctaBarFault hX fun _ _ _ _ _ _ _ _ h _ => (hnb _ _ _ _ h).elim

/-- **No unsafe execution without asynchronous events**, given the branches the kernel's own
events decide. -/
theorem not_unsafe (hn : X.NoTma) (hX : Consistent L K A mem0 X) (hub : ¬ HasUb X)
    (hun : ¬ Unalloc mem0 X) (hord : ConflictsOrdered L X fun _ => True)
    (hbar : ¬ BarMismatch L X) (hfault : ¬ CtaBarFault L X)
    (hasm : ¬ ∃ a ∈ A, a.ub L mem0 X) (halign : ¬ AlignedMismatch L K X)
    (hwd : ¬ WarpDivergent L K A X)
    (hlocal : ∀ e a w, X.Access e a w → a.loc.space = .shared → a.loc.cta = e.1 / L.block) :
    ¬ Unsafe L K A mem0 X := by
  have nt : ∀ i address s, ¬ X.TensorIssue i address s := by
    rintro i address s ⟨pc, hi⟩; cases hn _ _ _ hi
  have ns : ∀ i address s, ¬ X.TensorStoreIssue i address s := by
    rintro i address s ⟨pc, hi⟩; cases hn _ _ _ hi
  have np : ∀ i address s, ¬ X.TensorPrefetchIssue i address s := by
    rintro i address s ⟨pc, hi⟩; cases hn _ _ _ hi
  have nc : ∀ i s ts, ¬ X.ClcIssue i s ts := by
    rintro i s ts ⟨pc, hi⟩; cases hn _ _ _ hi
  have hempty : ∀ i, X.tensor i = none := fun i => (hn.other_empty hX i).1
  intro hu
  rcases hu with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h
  · exact hub h
  · exact hun h
  · exact hord.no_race h
  · exact hord.no_mixed h
  · exact hbar h
  · exact hn.not_tmaUnsafe (hn.objects_empty hX) h
  · exact h hn.sourceSafe
  · exact hasm h
  · exact halign h
  · exact no_sharedLifetimeUnsafe hn hX.outside hlocal h
  · simp [ClcUnsafe, nc] at h
  · simp [TensorUnsafe, hempty] at h
  · rcases h with ⟨i, o, -, -, -, hio, -⟩ | ⟨i, s, -, -, ⟨pc, hi⟩, -⟩
    · obtain ⟨⟨addr, hi⟩, -⟩ := hX.store i o hio
      exact ns i addr o.spec hi
    · cases hn _ _ _ hi
  · simp [TensorAllocationUnsafe, nt, ns, np] at h
  · exact hn.noTc.not_resourceUnsafe hX.tmemPair h
  · exact hn.noTc.not_releaseUnsafe hX.tmemPair h
  · obtain ⟨e, pc, m, q, ok, acq, sc, he, -⟩ := h
    cases hn _ _ _ he
  · exact hn.noTc.not_accessUnsafe h
  · obtain ⟨_, _, hc, _⟩ := h
    exact hn.noTc.not_commit hc
  · exact hn.noTc.not_writesUnsafe h
  · exact hn.noTc.not_instructionUnsafe h
  · exact hn.noTc.not_readsUnsafe h
  · obtain ⟨e, pc, inc, n, inst, hi, -⟩ := h
    cases hn _ _ _ hi
  · exact hfault h
  · exact no_clusterFault hn h
  · exact hwd h
  · refine not_matrixUnsafe_of_none (L := L) (fun e ev he => ?_) h
    obtain ⟨pc, k⟩ := ev
    have hk := hn _ _ _ he
    cases k <;> first | rfl | (simp [Kind.isTma] at hk)
  · obtain ⟨e, m, hu, -⟩ := h
    exact hn.not_usesMbar hu

end PlainSafety

/-- Whether an event kind is of the mbarrier/bulk class: not a tensor copy or prefetch, a
cluster launch control event, a cluster barrier operation, a `tcgen05` instruction, a register
request or a warp collective. -/
def Kind.isMbarBulk : Kind → Bool
  | .setMaxReg .. | .warpBar .. | .elect .. | .cluster .. | .clcQuery .. | .clcIssue ..
  | .tensorIssue .. | .tensorStore .. | .shfl .. | .tc .. | .tensorPrefetch .. | .matrix ..
  | .asyncArrive .. => false
  | _ => true

/-- Every event of `X` is of the mbarrier/bulk class. -/
def Execution.MbarBulk (X : Execution) : Prop :=
  ∀ v pc k, X.get v = some ⟨pc, k⟩ → Kind.isMbarBulk k = true

/-- Whether an event kind is of the Tensor Core/mbarrier/bulk class: not a tensor copy or
prefetch, a cluster launch control event, a cluster barrier operation, a register request, a
warp collective or a Tensor Core copy (`tcgen05.cp`). -/
def Kind.isTcBulk : Kind → Bool
  | .setMaxReg .. | .warpBar .. | .elect .. | .cluster .. | .clcQuery .. | .clcIssue ..
  | .tensorIssue .. | .tensorStore .. | .shfl .. | .tensorPrefetch .. | .matrix ..
  | .asyncArrive .. | .tc (.cp ..) => false
  | _ => true

/-- Every event of `X` is of the Tensor Core/mbarrier/bulk class. -/
def Execution.TcBulk (X : Execution) : Prop :=
  ∀ v pc k, X.get v = some ⟨pc, k⟩ → Kind.isTcBulk k = true

namespace Execution.TcBulk

variable {L : Launch} {K : Kernel} {A : List Assumption} {mem0 : Mem0} {X : Execution}

/-- The event class excludes cluster-barrier faults. -/
theorem no_clusterFault (hn : Execution.TcBulk X) : ¬ ClusterFault L X :=
  not_clusterFault_of_no_event fun v pc _ he => by
    have := hn v pc _ he
    simp [Kind.isTcBulk] at this

/-- **No unsafe execution of the Tensor Core/mbarrier/bulk class**, given the branches the
kernel's own events decide: those of `Execution.MbarBulk.not_unsafe`, the Tensor Memory read
sources (`TcMma.SourceUnsafe`), the allocator's resources, releases and accesses, the commits, the
Tensor Memory writes and reads and the MMA instructions, and the shared-memory lifetimes. -/
theorem not_unsafe (hn : Execution.TcBulk X) (hX : Consistent L K A mem0 X) (hub : ¬ HasUb X)
    (hun : ¬ Unalloc mem0 X) (hord : ConflictsOrdered L X fun _ => True)
    (hbar : ¬ BarMismatch L X) (hfault : ¬ CtaBarFault L X) (htma : ¬ TmaUnsafe L mem0 X)
    (hsrc : ¬ TcMma.SourceUnsafe L A X) (hasm : ¬ ∃ a ∈ A, a.ub L mem0 X)
    (halign : ¬ AlignedMismatch L K X) (hwd : ¬ WarpDivergent L K A X)
    (hlife : ¬ SharedLifetimeUnsafe L K A X) (hpoll : ¬ PollShapeUnsafe K X)
    (huninit : ¬ MbarUninit L X) (hcred : ¬ TensorStore.CopyReduceNoRule A X)
    (hres : ¬ Tmem.Pair.ResourceUnsafe L X) (hrel : ¬ Tmem.Pair.ReleaseUnsafe L X)
    (hacc : ¬ Tmem.Pair.AccessUnsafe L X) (hcommit : ¬ TcCommitUnsafe L X)
    (hw : ¬ TcMma.WritesUnsafe L X) (hi : ¬ TcMma.InstructionUnsafe L A X)
    (hr : ¬ TcMma.ReadsUnsafe L X) :
    ¬ Unsafe L K A mem0 X := by
  have bad : ∀ {v pc k}, X.get v = some ⟨pc, k⟩ → Kind.isTcBulk k = false → False :=
    fun he hk => by rw [hn _ _ _ he] at hk; cases hk
  have nt : ∀ i address s, ¬ X.TensorIssue i address s := by
    rintro i address s ⟨pc, hi⟩; exact bad hi rfl
  have ns : ∀ i address s, ¬ X.TensorStoreIssue i address s := by
    rintro i address s ⟨pc, hi⟩; exact bad hi rfl
  have np : ∀ i address s, ¬ X.TensorPrefetchIssue i address s := by
    rintro i address s ⟨pc, hi⟩; exact bad hi rfl
  have nc : ∀ i s ts, ¬ X.ClcIssue i s ts := by
    rintro i s ts ⟨pc, hi⟩; exact bad hi rfl
  have hempty : ∀ i, X.tensor i = none := fun i => by
    cases he : X.tensor i with
    | none => rfl
    | some o =>
      obtain ⟨addr, hi⟩ := (hX.tensor i o he).1
      exact (nt _ _ _ hi).elim
  intro hu
  rcases hu with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h
  · exact hub h
  · exact hun h
  · exact hord.no_race h
  · exact hord.no_mixed h
  · exact hbar h
  · exact htma h
  · exact hsrc h
  · exact hasm h
  · exact halign h
  · exact hlife h
  · simp [ClcUnsafe, nc] at h
  · simp [TensorUnsafe, hempty] at h
  · have nred : ¬ TensorStore.ReduceNoRule A X := by
      rintro ⟨i, o, -, -, -, hio, -⟩
      obtain ⟨⟨addr, hi⟩, -⟩ := hX.store i o hio
      exact ns i addr o.spec hi
    exact h.elim nred hcred
  · simp [TensorAllocationUnsafe, nt, ns, np] at h
  · exact hres h
  · exact hrel h
  · exact hpoll h
  · exact hacc h
  · exact hcommit h
  · exact hw h
  · exact hi h
  · exact hr h
  · obtain ⟨e, pc, inc, n, inst, hi, -⟩ := h
    exact bad hi rfl
  · exact hfault h
  · exact TcBulk.no_clusterFault hn h
  · exact hwd h
  · refine not_matrixUnsafe_of_none (L := L) (fun e ev he => ?_) h
    obtain ⟨pc, k⟩ := ev
    cases k <;> first | rfl | exact (bad he rfl).elim
  · exact huninit h

/-- **The open obligations** of an execution of the class are pending threads, unfinished bulk
copies and MMAs, undelivered commits and uncovered Tensor Memory allocator operations. -/
theorem open_cases (hn : Execution.TcBulk X) {o : PTX.Descent.Obligation}
    (ho : PTX.Descent.Obl L X o) :
    (∃ g, o = .thread g) ∨ o = .bulk ∨ o = .mma ∨ o = .commit ∨ o = .tmem := by
  have bad : ∀ {v pc k}, X.get v = some ⟨pc, k⟩ → Kind.isTcBulk k = false → False :=
    fun he hk => by rw [hn _ _ _ he] at hk; cases hk
  cases o with
  | thread g => exact .inl ⟨g, rfl⟩
  | bulk => exact .inr (.inl rfl)
  | mma => exact .inr (.inr (.inl rfl))
  | commit => exact .inr (.inr (.inr (.inl rfl)))
  | tmem => exact .inr (.inr (.inr (.inr rfl)))
  | arriveOn => exact (ho fun _ _ _ ⟨_, hi⟩ => (bad hi rfl).elim).elim
  | clc => exact (ho fun _ _ _ ⟨_, hi⟩ => (bad hi rfl).elim).elim
  | tensor => exact (ho fun _ _ _ ⟨_, hi⟩ => (bad hi rfl).elim).elim
  | store => exact (ho fun _ _ _ ⟨_, hi⟩ => (bad hi rfl).elim).elim

/-- **A thread of the class is released** when its last event, if a CTA barrier operation, a
group wait or a blocking `tcgen05` event, is ready: no cluster barrier or register request
occurs. -/
theorem released (hn : Execution.TcBulk X) {g : Nat}
    (hbar : ∀ pc id count mode, X.get (g, (X.tr g).length - 1) =
      some ⟨pc, .bar id count mode⟩ → Ready L X (g, (X.tr g).length - 1))
    (hgw : ∀ pc k, X.get (g, (X.tr g).length - 1) = some ⟨pc, k⟩ →
      (∃ mode n, k = .bulkWait mode n) ∨ (∃ n, k = .asyncWait n) →
      Ready L X (g, (X.tr g).length - 1))
    (htc : ∀ pc t, X.get (g, (X.tr g).length - 1) = some ⟨pc, .tc t⟩ →
      t.resume = .blocking false → Ready L X (g, (X.tr g).length - 1)) :
    Step.Released L X g := by
  refine ⟨fun pc k hq hk => ?_⟩
  have hc := hn _ _ _ hq
  cases k
  case bar id count mode => exact hbar pc id count mode hq
  case bulkWait mode n => exact hgw pc _ hq (.inl ⟨mode, n, rfl⟩)
  case asyncWait n => exact hgw pc _ hq (.inr ⟨n, rfl⟩)
  case tc t => exact htc pc t hq hk
  all_goals simp [Kind.isTcBulk, Kind.resume] at hc hk

end Execution.TcBulk

namespace Execution.MbarBulk

variable {L : Launch} {K : Kernel} {A : List Assumption} {mem0 : Mem0} {X : Execution}

/-- No event of the class is a `tcgen05` instruction. -/
theorem noTc (hn : Execution.MbarBulk X) : X.NoTc := fun e pc k he => by
  have := hn e pc _ he
  simp [Kind.isMbarBulk] at this

/-- An execution of the mbarrier/bulk class is of the Tensor Core/mbarrier/bulk class. -/
theorem tcBulk (hn : Execution.MbarBulk X) : Execution.TcBulk X := fun v pc k he => by
  have := hn v pc k he
  cases k <;> simp_all [Kind.isMbarBulk, Kind.isTcBulk]

/-- **No unsafe execution of the mbarrier/bulk class**, given the branches the kernel's own
events decide. -/
theorem not_unsafe (hn : Execution.MbarBulk X) (hX : Consistent L K A mem0 X) (hub : ¬ HasUb X)
    (hun : ¬ Unalloc mem0 X) (hord : ConflictsOrdered L X fun _ => True)
    (hbar : ¬ BarMismatch L X) (hfault : ¬ CtaBarFault L X) (htma : ¬ TmaUnsafe L mem0 X)
    (hasm : ¬ ∃ a ∈ A, a.ub L mem0 X) (halign : ¬ AlignedMismatch L K X)
    (hwd : ¬ WarpDivergent L K A X) (hlife : ¬ SharedLifetimeUnsafe L K A X)
    (hpoll : ¬ PollShapeUnsafe K X) (huninit : ¬ MbarUninit L X)
    (hcred : ¬ TensorStore.CopyReduceNoRule A X) :
    ¬ Unsafe L K A mem0 X :=
  hn.tcBulk.not_unsafe hX hub hun hord hbar hfault htma (fun h => h hn.noTc.sourceSafe) hasm
    halign hwd hlife hpoll huninit hcred
    (hn.noTc.not_resourceUnsafe hX.tmemPair)
    (hn.noTc.not_releaseUnsafe hX.tmemPair) hn.noTc.not_accessUnsafe
    (fun ⟨_, _, hc, _⟩ => hn.noTc.not_commit hc)
    hn.noTc.not_writesUnsafe hn.noTc.not_instructionUnsafe hn.noTc.not_readsUnsafe

/-- **The open obligations** of an execution of the class are pending threads and unfinished
bulk copies. -/
theorem open_cases (hn : Execution.MbarBulk X) {o : PTX.Descent.Obligation}
    (ho : PTX.Descent.Obl L X o) :
    (∃ g, o = .thread g) ∨ o = .bulk := by
  have bad : ∀ {v pc k}, X.get v = some ⟨pc, k⟩ → Kind.isMbarBulk k = false → False :=
    fun he hk => by rw [hn _ _ _ he] at hk; cases hk
  cases o with
  | thread g => exact .inl ⟨g, rfl⟩
  | bulk => exact .inr rfl
  | arriveOn => exact (ho fun _ _ _ ⟨_, hi⟩ => (bad hi rfl).elim).elim
  | mma =>
    refine (ho fun _ hi => ?_).elim
    rcases hi with ⟨_, _, _, _, _, hi⟩ | ⟨_, _, hi⟩ | ⟨_, _, hi⟩ <;> exact (bad hi rfl).elim
  | clc => exact (ho fun _ _ _ ⟨_, hi⟩ => (bad hi rfl).elim).elim
  | tensor => exact (ho fun _ _ _ ⟨_, hi⟩ => (bad hi rfl).elim).elim
  | store => exact (ho fun _ _ _ ⟨_, hi⟩ => (bad hi rfl).elim).elim
  | commit => exact (ho fun _ _ _ _ ⟨_, hi⟩ => (bad hi rfl).elim).elim
  | tmem => exact (ho fun _ _ _ _ _ hi => (bad hi rfl).elim).elim

/-- **A thread of the class is released** when its last event, if a CTA barrier operation or a
group wait, is ready: no cluster barrier, register request or `tcgen05` instruction occurs. -/
theorem released (hn : Execution.MbarBulk X) {g : Nat}
    (hbar : ∀ pc id count mode, X.get (g, (X.tr g).length - 1) =
      some ⟨pc, .bar id count mode⟩ → Ready L X (g, (X.tr g).length - 1))
    (hgw : ∀ pc k, X.get (g, (X.tr g).length - 1) = some ⟨pc, k⟩ →
      (∃ mode n, k = .bulkWait mode n) ∨ (∃ n, k = .asyncWait n) →
      Ready L X (g, (X.tr g).length - 1)) :
    Step.Released L X g :=
  hn.tcBulk.released hbar hgw fun _ _ hq => (hn.noTc _ _ _ hq).elim

end Execution.MbarBulk

/-! ## One-call plain-kernel safety wrapper -/

/-- One-call wrapper around `PlainSafety.not_unsafe` that automatically discharges `NoTma`,
`NoBarArrive`, `BarMismatch`, `CtaBarFault`, `AlignedMismatch`, and `WarpDivergent` from
`scanStaticFlags K.code`, the absence of TMA instructions, and the absence of lane comparisons. -/
theorem plain_not_unsafe_of_flags (hX : Consistent L K A mem0 X)
    (hnoTma : K.NoTma)
    (hnoUni : (K.code.all fun ins => !Domain.laneCompared ins) = true)
    (hba : (scanStaticFlags K.code).noBarArrive = true)
    (hb : (scanStaticFlags K.code).noBar = true)
    (hal : (scanStaticFlags K.code).noAligned = true)
    (htc : (scanStaticFlags K.code).noTc = true)
    (hub : ¬ HasUb X)
    (hun : ¬ Unalloc mem0 X)
    (hord : ConflictsOrdered L X fun _ => True)
    (hasm : ¬ ∃ a ∈ A, a.ub L mem0 X)
    (hlocal : ∀ e a w, X.Access e a w → a.loc.space = .shared → a.loc.cta = e.1 / L.block) :
    ¬ Unsafe L K A mem0 X := by
  have : Fact K.NoBarArrive := ⟨noBarArrive_of_flags hba⟩
  have hn := noTma_of_consistent hnoTma hX
  have hnb := noBar_of_flags hX hb
  exact PlainSafety.not_unsafe hn hX hub hun hord (PlainSafety.no_barMismatch_of hn hnb)
    (PlainSafety.no_ctaBarFault_of hX hnb) hasm
    (noAlignedMismatch_of_flags hX hal htc) (not_warpDivergent hnoUni) hlocal

end
end PTX.V5

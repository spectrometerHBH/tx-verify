-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Cert.CodeCert
public import Lemmas.V5.Cert.StaticSafe
public import Lemmas.V5.Cert.StaticTc
public import Lemmas.Kernel.PlainSafety
public import Lemmas.V5.NotEvent

@[expose] public section

/-! # Single-pass `StaticFlags` safety combinators (`SafetyKit`)

Connects `scanStaticFlags K.code` from `CodeCert` directly to the static UB-elimination lemmas in
`StaticSafe`, `StaticTc`, and `PlainSafety`, plus one-call `plain_not_unsafe_of_flags` and
`noBar_at_pc_of_flags` wrappers. All `Op`-predicate equivalences are factored into zero-context
`rfl` helpers so this module compiles in < 2s. -/

namespace PTX.V5
open PTX PTX.Flow PTX.V5.Cert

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

theorem noWarpDivergent_of_flags (hK : K.noUniformGuards = true) : ¬ WarpDivergent L K A X :=
  not_warpDivergent hK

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

/-! ## One-call plain-kernel safety wrapper -/

/-- One-call wrapper around `Execution.NoTma.not_unsafe` that automatically discharges `NoTma`,
`NoBarArrive`, `BarMismatch`, `CtaBarFault`, `AlignedMismatch`, and `WarpDivergent` from
`scanStaticFlags K.code` together with `K.NoTma` and `K.noUniformGuards = true`. -/
theorem plain_not_unsafe_of_flags (hX : Consistent L K A mem0 X)
    (hnoTma : K.NoTma)
    (hnoUni : K.noUniformGuards = true)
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
  exact hn.not_unsafe hX hub hun hord (Execution.NoTma.no_barMismatch_of hn hnb)
    (Execution.NoTma.no_ctaBarFault_of hX hnb) hasm
    (noAlignedMismatch_of_flags hX hal htc) (not_warpDivergent hnoUni) hlocal

end
end PTX.V5

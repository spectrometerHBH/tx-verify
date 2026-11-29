-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.Execution.NoBarArrive
public import Lemmas.Execution.NoTma
public import Lemmas.Flow.NotBulk
public import Lemmas.Flow.NotClc
public import Lemmas.Flow.NotRegister
public import Lemmas.Flow.NotTcAny
public import Lemmas.Flow.NotTensorPrefetch
public import Lemmas.Flow.NotWait

@[expose] public section

/-! # One-shot static UB-class elimination from `Decoded.kernel`

Many of the 28 `Unsafe` classes in `Core/Assembly/Execution.lean` are ruled out statically by a
single Boolean scan of `K.code` (without tracking any thread state). Instead of duplicating 15–27
one-file-per-UB-class wrappers (`Top/Safe/No*.lean`) in every kernel, each kernel calls the
one-line lemmas below with `by decide +kernel`. -/

namespace PTX.V5.Cert
open PTX PTX.Flow

variable {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- No `tcgen05` instruction in `K.code` implies `X.NoTc`, discharging all 8 TC/TMEM UB classes. -/
theorem noTc_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !tcAnyOp ins.op) = true) : X.NoTc := by
  intro e pc k he
  rcases get_source hX he with ⟨f, hf⟩ | ⟨t, ins, o, -, hc, hf⟩
  · cases hf
  · have hop : tcAnyOp ins.op = false := by
      have h := List.all_eq_true.mp hscan ins (List.mem_of_getElem? hc)
      simpa using h
    exact fires_notTc hop hf k rfl

theorem noClcUnsafe_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !clcOp ins.op) = true) : ¬ ClcUnsafe L X := by
  rintro ⟨_, _, _, _, _, _, ⟨_, he⟩, _⟩
  exact no_kind_of_code hX clcOp (fun k => ∃ s t, k = .clcIssue s t)
    (fun _ ⟨_, _, h⟩ => by cases h) (fun hf ⟨_, _, hk⟩ => fires_clcIssue_op hf hk)
    hscan he ⟨_, _, rfl⟩

theorem noClusterEvent_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !clusterOp ins.op) = true)
    {i : EvId} {pc : Nat} {op : ClusterOp} (he : X.get i = some ⟨pc, .cluster op⟩) : False :=
  no_kind_of_code hX clusterOp (fun k => ∃ op, k = .cluster op)
    (fun _ ⟨_, h⟩ => by cases h)
    (fun hf ⟨_, hk⟩ => by simp [fires_cluster_op hf hk, clusterOp])
    hscan he ⟨op, rfl⟩

theorem noClusterFault_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !clusterOp ins.op) = true) : ¬ ClusterFault L X := by
  rintro ⟨c, _, s, _, record, err, hsrc, _, hperform, herr⟩
  cases record with
  | exit =>
    simp only [ClusterBarrier.Record.perform, ClusterBarrier.perform] at hperform
    split at hperform
    · cases hperform; cases herr
    · cases hperform
  | arrival cta warp release lanes =>
    cases lanes with
    | nil =>
      simp only [ClusterBarrier.Record.perform, List.map_nil, List.any_nil, Bool.false_eq_true,
        ↓reduceIte, ClusterBarrier.performAll] at hperform
      split at hperform <;> cases hperform
      cases herr
    | cons pair rest =>
      obtain ⟨_, _, pc, aligned, he⟩ := hsrc pair (by simp)
      exact noClusterEvent_of_scan hX hscan he
  | wait cta warp lanes =>
    cases lanes with
    | nil =>
      simp only [ClusterBarrier.Record.perform, List.map_nil, ClusterBarrier.performAll] at hperform
      split at hperform <;> cases hperform
      cases herr
    | cons pair rest =>
      obtain ⟨_, _, pc, aligned, he⟩ := hsrc pair (by simp)
      exact noClusterEvent_of_scan hX hscan he

theorem noRegisterEvent_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !setMaxRegOp ins.op) = true)
    {i : EvId} {pc : Nat} {inc : Bool} {n inst : Nat}
    (he : X.get i = some ⟨pc, .setMaxReg inc n inst⟩) : False :=
  no_kind_of_code hX setMaxRegOp (fun k => ∃ inc n inst, k = .setMaxReg inc n inst)
    (fun _ ⟨_, _, _, h⟩ => by cases h)
    (fun hf ⟨_, _, _, hk⟩ => by simp [fires_setMaxReg_op hf hk, setMaxRegOp])
    hscan he ⟨inc, n, inst, rfl⟩

theorem noRegisterUnsafe_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !setMaxRegOp ins.op) = true) :
    ¬ SetMaxNReg.UnsafeAt A L X := by
  rintro ⟨_, _, _, _, _, hr, -⟩
  exact noRegisterEvent_of_scan hX hscan hr

theorem noCopy_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !bulkOp ins.op) = true)
    {i : EvId} {s : AsyncCopy.Spec} (h : X.Copy i s) : False := by
  obtain ⟨_, he⟩ := h
  exact no_kind_of_code hX bulkOp (fun k => ∃ sp, k = .copy sp)
    (fun _ ⟨_, h⟩ => by cases h) (fun hf ⟨_, hk⟩ => fires_bulk_op hf hk)
    hscan he ⟨s, rfl⟩

theorem noMbarInval_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !invalOp ins.op) = true)
    {v : EvId} {m : Loc} (h : X.MbInval v m) : False := by
  obtain ⟨_, he⟩ := h
  exact no_kind_of_code hX invalOp (fun k => ∃ m, k = .mbInval m)
    (fun _ ⟨_, h⟩ => by cases h) (fun hf ⟨_, hk⟩ => fires_mbInval_op hf hk)
    hscan he ⟨m, rfl⟩

theorem noTensorPrefetch_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !tensorPrefetchOp ins.op) = true)
    {i : EvId} {al : Nat} {s : TensorPrefetch.Spec} (h : X.TensorPrefetchIssue i al s) : False := by
  obtain ⟨_, he⟩ := h
  exact no_kind_of_code hX tensorPrefetchOp (fun k => ∃ a sp, k = .tensorPrefetch a sp)
    (fun _ ⟨_, _, h⟩ => by cases h) (fun hf ⟨_, _, hk⟩ => fires_tensorPrefetch_op hf hk)
    hscan he ⟨al, s, rfl⟩

end PTX.V5.Cert

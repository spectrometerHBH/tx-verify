-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.NotEvent
public import Lemmas.V5.Domain.Ops

@[expose] public section

/-! # One-shot static UB-class elimination from `Decoded.kernel`

Many of the 28 `Unsafe` classes in `Core/Assembly/Execution.lean` are ruled out statically by a
single Boolean scan of `K.code` (without tracking any thread state). Instead of duplicating 15–27
one-file-per-UB-class wrappers (`Top/Safe/No*.lean`) in every kernel, each kernel calls the
one-line lemmas below with `by decide +kernel`. -/

namespace PTX.V5.Cert
open PTX

namespace Scan

-- Keep the original scan predicates reducible for existing certificates.
def tcAnyOp : Op → Bool
  | .tcCommit .. | .tcLd .. | .tcAlloc .. | .tcDealloc .. | .tcRelinquish .. | .tcMma ..
  | .tcFenceBefore | .tcFenceAfter | .tcWaitLd | .tcSt .. | .tcWaitSt
  | .tcCp .. | .tcShift .. => true
  | _ => false

def clcOp : Op → Bool
  | .clcTryCancel .. => true
  | _ => false

def clusterOp : Op → Bool
  | .cluster .. => true
  | _ => false

def setMaxRegOp : Op → Bool
  | .setMaxReg .. => true
  | _ => false

def bulkOp : Op → Bool
  | .cpBulk .. | .asyncStore .. | .cpAsync .. => true
  | _ => false

def invalOp : Op → Bool
  | .mbarInval .. => true
  | _ => false

def tensorPrefetchOp : Op → Bool
  | .prefetchTensor .. => true
  | _ => false

end Scan

variable {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0} {X : Execution}

private theorem not_event_of_scan (hX : Consistent L K A mem0 X) {p : Op → Bool}
    (hscan : K.code.all (fun ins => !p ins.op) = true)
    {i : EvId} {pc : Nat} {k : Kind} (he : X.get i = some ⟨pc, k⟩)
    (hub : ∀ f, k ≠ .ub f)
    {bad : EventClass → Bool}
    (hop : ∀ op, bad (opEventClass op) = p op)
    (hk : ∀ c, EventInClass c k → bad c = true) : False := by
  exact not_event_of_code hX (bad := bad) (pred := (· = k))
    (List.all_eq_true.mpr fun ins hi => by
      simpa only [hop] using List.all_eq_true.mp hscan ins hi)
    (fun f h => hub f h.symm) (fun c _ h hEq => hk c (hEq ▸ h)) he rfl

private structure ScanClassEq (op : Op) : Prop where
  tc : isTcAnyClass (opEventClass op) = Scan.tcAnyOp op
  clc : (opEventClass op == .clcIssue) = Scan.clcOp op
  cluster : (opEventClass op == .cluster) = Scan.clusterOp op
  register : isSetMaxRegClass (opEventClass op) = Scan.setMaxRegOp op
  copy : (opEventClass op == .copy) = Scan.bulkOp op
  invalidation : (opEventClass op == .mbInval) = Scan.invalOp op
  prefetch : isTensorPrefetchClass (opEventClass op) = Scan.tensorPrefetchOp op

private theorem scan_class_eq (op : Op) : ScanClassEq op := by
  cases op with
  | mem a => constructor <;> simp only [opEventClass] <;> split <;> rfl
  | warp w => constructor <;> simp only [opEventClass] <;> split <;> rfl
  | fence f => cases f <;> constructor <;> rfl
  | _ => constructor <;> rfl

/-- Exclude an event kind using a scan and its instruction-level firing condition. -/
theorem no_kind_of_code (hX : Consistent L K A mem0 X)
    (p : Op → Bool) (bad : Kind → Prop) (hub : ∀ f, ¬ bad (.ub f))
    (hfire : ∀ {g pc t op e o}, Fires pc (eventTmpl A L g t op) e o →
      bad e.kind → p op = true)
    (hscan : K.code.all (fun ins => !p ins.op) = true) {i : EvId} {e : Event}
    (he : X.get i = some e) : ¬ bad e.kind := by
  intro hb
  rcases Core.get_source hX he with ⟨f, hf⟩ | ⟨_, ins, _, _, hc, hf⟩
  · exact hub f (hf ▸ hb)
  · have hp := hfire hf hb
    have hall := List.all_eq_true.mp hscan ins (List.mem_of_getElem? hc)
    simp [hp] at hall

/-- A cancellation request can only come from a cancellation instruction. -/
theorem fires_clcIssue_op {g : Nat} {t : TState} {op : Op} {pc : Nat} {e : Event}
    {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) e o)
    {sp : Clc.Spec} {tg : List Nat} (hk : e.kind = .clcIssue sp tg) :
    Scan.clcOp op = true := by
  have h := hk ▸ fires_eventClass hf
  rw [← (scan_class_eq op).clc]
  generalize opEventClass op = c at h ⊢
  cases c <;> first | rfl | cases h

/-- No `tcgen05` instruction in `K.code` implies `X.NoTc`, discharging all 8 TC/TMEM UB classes. -/
theorem noTc_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !Scan.tcAnyOp ins.op) = true) : X.NoTc := by
  intro e pc k he
  refine not_event_of_scan hX hscan he (by intro f h; cases h)
    (fun op => (scan_class_eq op).tc) ?_
  intro c h
  cases c <;> try rfl
  all_goals cases k <;> cases h

theorem noClcUnsafe_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !Scan.clcOp ins.op) = true) : ¬ ClcUnsafe L X := by
  rintro ⟨_, _, _, _, _, _, ⟨_, he⟩, _⟩
  refine not_event_of_scan hX hscan he (by intro f h; cases h) (bad := (· == .clcIssue))
    (fun op => (scan_class_eq op).clc) ?_
  intro c h
  cases c <;> first | rfl | cases h

theorem noClusterEvent_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !Scan.clusterOp ins.op) = true)
    {i : EvId} {pc : Nat} {op : ClusterOp} (he : X.get i = some ⟨pc, .cluster op⟩) : False := by
  refine not_event_of_scan hX hscan he (by intro f h; cases h) (bad := (· == .cluster))
    (fun op => (scan_class_eq op).cluster) ?_
  intro c h
  cases c <;> first | rfl | cases h

theorem noClusterFault_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !Scan.clusterOp ins.op) = true) : ¬ ClusterFault L X := by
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
    (hscan : K.code.all (fun ins => !Scan.setMaxRegOp ins.op) = true)
    {i : EvId} {pc : Nat} {inc : Bool} {n inst : Nat}
    (he : X.get i = some ⟨pc, .setMaxReg inc n inst⟩) : False := by
  refine not_event_of_scan hX hscan he (by intro f h; cases h)
    (fun op => (scan_class_eq op).register) ?_
  intro c h
  cases c <;> first | rfl | cases h

theorem noRegisterUnsafe_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !Scan.setMaxRegOp ins.op) = true) :
    ¬ SetMaxNReg.UnsafeAt A L X := by
  rintro ⟨_, _, _, _, _, hr, -⟩
  exact noRegisterEvent_of_scan hX hscan hr

theorem noCopy_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !Scan.bulkOp ins.op) = true)
    {i : EvId} {s : AsyncCopy.Spec} (h : X.Copy i s) : False := by
  obtain ⟨_, he⟩ := h
  refine not_event_of_scan hX hscan he (by intro f h; cases h) (bad := (· == .copy))
    (fun op => (scan_class_eq op).copy) ?_
  intro c h
  cases c <;> first | rfl | cases h

theorem noMbarInval_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !Scan.invalOp ins.op) = true)
    {v : EvId} {m : Loc} (h : X.MbInval v m) : False := by
  obtain ⟨_, he⟩ := h
  refine not_event_of_scan hX hscan he (by intro f h; cases h) (bad := (· == .mbInval))
    (fun op => (scan_class_eq op).invalidation) ?_
  intro c h
  cases c <;> first | rfl | cases h

theorem noTensorPrefetch_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !Scan.tensorPrefetchOp ins.op) = true)
    {i : EvId} {al : Nat} {s : TensorPrefetch.Spec} (h : X.TensorPrefetchIssue i al s) : False := by
  obtain ⟨_, he⟩ := h
  refine not_event_of_scan hX hscan he (by intro f h; cases h)
    (fun op => (scan_class_eq op).prefetch) ?_
  intro c h
  cases c <;> first | rfl | cases h

end PTX.V5.Cert

namespace PTX

-- Make the scan names available in existing kernel namespaces.
export V5.Cert.Scan (tcAnyOp clusterOp setMaxRegOp bulkOp invalOp tensorPrefetchOp)
export V5.Cert (no_kind_of_code fires_clcIssue_op)
export V5.Core (get_source)

end PTX

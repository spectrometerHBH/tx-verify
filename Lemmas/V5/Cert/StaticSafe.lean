-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.NotEvent
public import Lemmas.Exec.Execution.NoTma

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

def asyncArriveOp : Op → Bool
  | .cpAsyncArrive .. => true
  | _ => false

def bulkPrefetchOp : Op → Bool
  | .prefetchBulk .. => true
  | _ => false

def clcQueryOp : Op → Bool
  | .clcQuery .. => true
  | _ => false

def matrixOp : Op → Bool
  | .matrix _ => true
  | _ => false

def ncOp : Op → Bool
  | .mem a => a.kind == .load && a.nc
  | _ => false

def proxyFenceOp : Op → Bool
  | .fence (.proxy ..) => true
  | _ => false

def rmwOp : Op → Bool
  | .mem a => match a.kind with
    | .load | .store | .bulkInit => false
    | _ => true
  | _ => false

def tcCpOp : Op → Bool
  | .tcCp .. => true
  | _ => false

def tcMmaOp : Op → Bool
  | .tcMma _ => true
  | _ => false

def shiftTcOp : Op → Bool
  | .tcShift .. => true
  | _ => false

def tensorOp : Op → Bool
  | .cpTensor .. => true
  | _ => false

def tensorStoreOp : Op → Bool
  | .cpTensorStore .. => true
  | _ => false

def fenceThreadOp : Op → Bool
  | .fence (.thread ..) => true
  | _ => false

def waitOp : Op → Bool
  | .mbarWait .. => true
  | _ => false

def tcCommitOp : Op → Bool
  | .tcCommit .. => true
  | _ => false

def asyncCommitOp : Op → Bool
  | .cpAsyncCommit | .cpAsyncWait .. => true
  | _ => false

def asyncWaitOp : Op → Bool
  | .cpAsyncWait .. => true
  | _ => false

def bulkCommitOp : Op → Bool
  | .bulkCommit => true
  | _ => false

def bulkWaitOp : Op → Bool
  | .bulkWait .. => true
  | _ => false

def arriveOp : Op → Bool
  | .mbarArrive .. => true
  | _ => false

def mbInitOp : Op → Bool
  | .mbarInit .. => true
  | _ => false

def releaseWriteOp : Op → Bool
  | .mem a => match a.kind, a.sem with
    | .store, .release | .store, .acqRel => true
    | _, _ => false
  | _ => false

def sizedWrite : Op → Bool
  | .matrix m => match m.op with
    | .move mv => !mv.store
    | _ => true
  | _ => true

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
  clcQuery : (opEventClass op == .clcQuery) = Scan.clcQueryOp op
  cluster : (opEventClass op == .cluster) = Scan.clusterOp op
  register : isSetMaxRegClass (opEventClass op) = Scan.setMaxRegOp op
  copy : (opEventClass op == .copy) = Scan.bulkOp op
  invalidation : (opEventClass op == .mbInval) = Scan.invalOp op
  prefetch : isTensorPrefetchClass (opEventClass op) = Scan.tensorPrefetchOp op
  asyncArrive : (opEventClass op == .asyncArrive) = Scan.asyncArriveOp op
  bulkPrefetch : (opEventClass op == .bulkPrefetch) = Scan.bulkPrefetchOp op
  matrix : isMatrixClass (opEventClass op) = Scan.matrixOp op
  proxyFence : (opEventClass op == .fenceProxy) = Scan.proxyFenceOp op
  rmw : isRmwClass (opEventClass op) = Scan.rmwOp op
  tcCp : isTcCpClass (opEventClass op) = Scan.tcCpOp op
  tcMma : isTcMmaClass (opEventClass op) = Scan.tcMmaOp op
  tcShift : (opEventClass op == .tcShift) = Scan.shiftTcOp op
  tensor : (opEventClass op == .tensorIssue) = Scan.tensorOp op
  tensorStore : (opEventClass op == .tensorStore) = Scan.tensorStoreOp op
  threadFence : isThreadFenceClass (opEventClass op) = Scan.fenceThreadOp op
  wait : isWaitClass (opEventClass op) = Scan.waitOp op
  tcCommit : (opEventClass op == .tcCommit) = Scan.tcCommitOp op
  asyncCommit : ((opEventClass op == .asyncCommit) || (opEventClass op == .asyncWait)) =
    Scan.asyncCommitOp op
  asyncWait : (opEventClass op == .asyncWait) = Scan.asyncWaitOp op
  bulkCommit : (opEventClass op == .bulkCommit) = Scan.bulkCommitOp op
  bulkWait : (opEventClass op == .bulkWait) = Scan.bulkWaitOp op
  arrive : (opEventClass op == .arrive) = Scan.arriveOp op
  mbInit : (opEventClass op == .mbInit) = Scan.mbInitOp op

private theorem scan_class_eq (op : Op) : ScanClassEq op := by
  cases op with
  | mem a =>
    cases hk : a.kind <;> constructor <;> simp only [opEventClass, Scan.rmwOp, hk] <;> rfl
  | warp w =>
    cases hk : w.kind with
    | vote m _ => cases m <;> constructor <;> simp only [opEventClass, hk] <;> rfl
    | _ => constructor <;> simp only [opEventClass, hk] <;> rfl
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

/-! ## Additional static event-absence checkers -/

theorem fires_asyncArrive_op {g : Nat} {t : TState} {op : Op} {pc : Nat} {e : Event}
    {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) e o)
    {m : Loc} {noinc : Bool} (hk : e.kind = .asyncArrive m noinc) :
    Scan.asyncArriveOp op = true := by
  have h := hk ▸ fires_eventClass hf
  rw [← (scan_class_eq op).asyncArrive]
  generalize opEventClass op = c at h ⊢
  cases c <;> first | rfl | cases h

theorem noAsyncArrive_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !Scan.asyncArriveOp ins.op) = true)
    {i : EvId} {pc : Nat} {m : Loc} {noinc : Bool}
    (he : X.get i = some ⟨pc, .asyncArrive m noinc⟩) : False := by
  refine not_event_of_scan hX hscan he (by intro f h; cases h) (bad := (· == .asyncArrive))
    (fun op => (scan_class_eq op).asyncArrive) ?_
  intro c h
  cases c <;> first | rfl | cases h

theorem fires_bulkPrefetch_op {g : Nat} {t : TState} {op : Op} {pc : Nat} {e : Event}
    {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) e o)
    {a : Acc} (hk : e.kind = .bulkPrefetch a) : Scan.bulkPrefetchOp op = true := by
  have h := hk ▸ fires_eventClass hf
  rw [← (scan_class_eq op).bulkPrefetch]
  generalize opEventClass op = c at h ⊢
  cases c <;> first | rfl | cases h

theorem noBulkPrefetch_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !Scan.bulkPrefetchOp ins.op) = true)
    {i : EvId} {pc : Nat} {a : Acc} (he : X.get i = some ⟨pc, .bulkPrefetch a⟩) : False := by
  refine not_event_of_scan hX hscan he (by intro f h; cases h) (bad := (· == .bulkPrefetch))
    (fun op => (scan_class_eq op).bulkPrefetch) ?_
  intro c h
  cases c <;> first | rfl | cases h

theorem noClcIssue_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !Scan.clcOp ins.op) = true)
    {i : EvId} {pc : Nat} {sp : Clc.Spec} {tg : List Nat}
    (he : X.get i = some ⟨pc, .clcIssue sp tg⟩) : False := by
  refine not_event_of_scan hX hscan he (by intro f h; cases h) (bad := (· == .clcIssue))
    (fun op => (scan_class_eq op).clc) ?_
  intro c h
  cases c <;> first | rfl | cases h

theorem noClcQuery_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !Scan.clcQueryOp ins.op) = true)
    {i : EvId} {pc : Nat} {q : ClcQuery} {r : ClcResponse}
    (he : X.get i = some ⟨pc, .clcQuery q r⟩) : False := by
  refine not_event_of_scan hX hscan he (by intro f h; cases h) (bad := (· == .clcQuery))
    (fun op => (scan_class_eq op).clcQuery) ?_
  intro c h
  cases c <;> first | rfl | cases h

theorem noMatrix_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !Scan.matrixOp ins.op) = true)
    {i : EvId} {pc : Nat} {op : MatrixOp} {own recv : List (Option Byte)}
    (he : X.get i = some ⟨pc, .matrix op own recv⟩) : False := by
  refine not_event_of_scan hX hscan he (by intro f h; cases h)
    (fun op => (scan_class_eq op).matrix) ?_
  intro c h
  cases c <;> first | rfl | cases h

theorem noProxyFence_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !Scan.proxyFenceOp ins.op) = true)
    {i : EvId} {pc : Nat} {k : ProxyFence} {sc : Option MbarScope}
    (he : X.get i = some ⟨pc, .fenceProxy k sc⟩) : False := by
  refine not_event_of_scan hX hscan he (by intro f h; cases h) (bad := (· == .fenceProxy))
    (fun op => (scan_class_eq op).proxyFence) ?_
  intro c h
  cases c <;> first | rfl | cases h

theorem noRmw_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !Scan.rmwOp ins.op) = true)
    {i : EvId} {pc : Nat} {a : Acc} {old : List (Option Byte)} {new : Option (List Byte)}
    (he : X.get i = some ⟨pc, .rmw a old new⟩) : False := by
  refine not_event_of_scan hX hscan he (by intro f h; cases h)
    (fun op => (scan_class_eq op).rmw) ?_
  intro c h
  cases c <;> first | rfl | cases h

theorem noTcCp_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !Scan.tcCpOp ins.op) = true)
    {i : EvId} {pc : Nat} {s : TcCopy.Spec}
    (he : X.get i = some ⟨pc, .tc (.cp s)⟩) : False := by
  refine not_event_of_scan hX hscan he (by intro f h; cases h)
    (fun op => (scan_class_eq op).tcCp) ?_
  intro c h
  cases c <;> first | rfl | cases h

theorem noTcMma_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !Scan.tcMmaOp ins.op) = true)
    {i : EvId} {pc : Nat} {d : Nat} {ops : TcMma.OperandSpec} {acc : Bool} {dis : List Nat}
    (he : X.get i = some ⟨pc, .tc (.mma d ops acc dis)⟩) : False := by
  refine not_event_of_scan hX hscan he (by intro f h; cases h)
    (fun op => (scan_class_eq op).tcMma) ?_
  intro c h
  cases c <;> first | rfl | cases h

theorem noTcShift_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !Scan.shiftTcOp ins.op) = true)
    {i : EvId} {pc : Nat} {s : TcShift.Spec}
    (he : X.get i = some ⟨pc, .tc (.shift s)⟩) : False := by
  refine not_event_of_scan hX hscan he (by intro f h; cases h) (bad := (· == .tcShift))
    (fun op => (scan_class_eq op).tcShift) ?_
  intro c h
  cases c <;> first | rfl | cases h

theorem noTensorIssue_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !Scan.tensorOp ins.op) = true)
    {i : EvId} {pc : Nat} {a : Nat} {s : TensorCopy.Spec}
    (he : X.get i = some ⟨pc, .tensorIssue a s⟩) : False := by
  refine not_event_of_scan hX hscan he (by intro f h; cases h) (bad := (· == .tensorIssue))
    (fun op => (scan_class_eq op).tensor) ?_
  intro c h
  cases c <;> first | rfl | cases h

theorem noTensorStore_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !Scan.tensorStoreOp ins.op) = true)
    {i : EvId} {pc : Nat} {a : Nat} {s : TensorStore.Spec}
    (he : X.get i = some ⟨pc, .tensorStore a s⟩) : False := by
  refine not_event_of_scan hX hscan he (by intro f h; cases h) (bad := (· == .tensorStore))
    (fun op => (scan_class_eq op).tensorStore) ?_
  intro c h
  cases c <;> first | rfl | cases h

theorem noThreadFence_at_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !Scan.fenceThreadOp ins.op) = true)
    {i : EvId} {pc : Nat} {sem : FenceSem} {sc : MbarScope}
    (he : X.get i = some ⟨pc, .fence sem sc⟩) : False := by
  refine not_event_of_scan hX hscan he (by intro f h; cases h)
    (fun op => (scan_class_eq op).threadFence) ?_
  intro c h
  cases c <;> first | rfl | cases h

theorem noWait_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !Scan.waitOp ins.op) = true)
    {i : EvId} {pc : Nat} {m : Loc} {par : Nat} {ok acq : Bool} {sc : MbarScope}
    (he : X.get i = some ⟨pc, .wait m par ok acq sc⟩) : False := by
  refine not_event_of_scan hX hscan he (by intro f h; cases h)
    (fun op => (scan_class_eq op).wait) ?_
  intro c h
  cases c <;> first | rfl | cases h

theorem noTcCommit_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !Scan.tcCommitOp ins.op) = true)
    {i : EvId} {pc : Nat} {s : TcCommit.Spec}
    (he : X.get i = some ⟨pc, .tc (.commit s)⟩) : False := by
  refine not_event_of_scan hX hscan he (by intro f h; cases h) (bad := (· == .tcCommit))
    (fun op => (scan_class_eq op).tcCommit) ?_
  intro c h
  cases c <;> first | rfl | cases h

theorem noAsyncCommit_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !Scan.asyncCommitOp ins.op) = true)
    {i : EvId} {pc : Nat} (he : X.get i = some ⟨pc, .asyncCommit⟩) : False := by
  refine not_event_of_scan hX hscan he (by intro f h; cases h)
    (bad := fun c => (c == .asyncCommit) || (c == .asyncWait))
    (fun op => (scan_class_eq op).asyncCommit) ?_
  intro c h
  cases c <;> first | rfl | cases h

theorem noAsyncWait_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !Scan.asyncWaitOp ins.op) = true)
    {i : EvId} {pc : Nat} {rem : Nat} (he : X.get i = some ⟨pc, .asyncWait rem⟩) : False := by
  refine not_event_of_scan hX hscan he (by intro f h; cases h) (bad := (· == .asyncWait))
    (fun op => (scan_class_eq op).asyncWait) ?_
  intro c h
  cases c <;> first | rfl | cases h

theorem noBulkCommit_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !Scan.bulkCommitOp ins.op) = true)
    {i : EvId} {pc : Nat} (he : X.get i = some ⟨pc, .bulkCommit⟩) : False := by
  refine not_event_of_scan hX hscan he (by intro f h; cases h) (bad := (· == .bulkCommit))
    (fun op => (scan_class_eq op).bulkCommit) ?_
  intro c h
  cases c <;> first | rfl | cases h

theorem noBulkWait_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !Scan.bulkWaitOp ins.op) = true)
    {i : EvId} {pc : Nat} {m : BulkGroup.WaitMode} {rem : Nat}
    (he : X.get i = some ⟨pc, .bulkWait m rem⟩) : False := by
  refine not_event_of_scan hX hscan he (by intro f h; cases h) (bad := (· == .bulkWait))
    (fun op => (scan_class_eq op).bulkWait) ?_
  intro c h
  cases c <;> first | rfl | cases h

theorem noArrive_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !Scan.arriveOp ins.op) = true)
    {i : EvId} {pc : Nat} {m : Loc} {tx c : Nat} {rel : Bool} {sc : MbarScope}
    (he : X.get i = some ⟨pc, .arrive m tx c rel sc⟩) : False := by
  refine not_event_of_scan hX hscan he (by intro f h; cases h) (bad := (· == .arrive))
    (fun op => (scan_class_eq op).arrive) ?_
  intro c h
  cases c <;> first | rfl | cases h

theorem noMbInit_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !Scan.mbInitOp ins.op) = true)
    {i : EvId} {pc : Nat} {m : Loc} {n : Nat}
    (he : X.get i = some ⟨pc, .mbInit m n⟩) : False := by
  refine not_event_of_scan hX hscan he (by intro f h; cases h) (bad := (· == .mbInit))
    (fun op => (scan_class_eq op).mbInit) ?_
  intro c h
  cases c <;> first | rfl | cases h

/-! ## Non-coherent loads (`NotNc`) -/

private theorem loadTmpl_nc_info {g : Nat} {t : TState} {sp : Space} {nc : Bool} {w : Nat}
    {ds : List Nat} {base : Nat} {off : Int} {pc : Nat} {e : Event} {o : Option TState}
    {a : Acc} {bs : List (Option Byte)}
    (hf : Fires pc (loadTmpl A L g t sp nc w ds base off) e o) (hk : e.kind = .nc a bs) :
    nc = true ∧ A.any (·.ncLoads t.pc) = true := by
  unfold loadTmpl at hf
  split at hf
  · obtain ⟨rfl, -⟩ := hf; cases hk
  · split at hf
    · rename_i hnc
      split at hf
      · rename_i hcond
        exact ⟨hnc, hcond.2⟩
      · obtain ⟨rfl, -⟩ := hf; cases hk
    · obtain ⟨_, _, rfl, -⟩ := hf; cases hk

private theorem accessTmpl_nc_info {g : Nat} {t : TState} {ma : MemAccess} {pc : Nat} {e : Event}
    {o : Option TState} {a : Acc} {bs : List (Option Byte)}
    (hf : Fires pc (accessTmpl A L g t ma) e o) (hk : e.kind = .nc a bs) :
    ma.nc = true ∧ A.any (·.ncLoads t.pc) = true := by
  unfold accessTmpl bulkInitTmpl at hf
  dsimp only at hf
  repeat' (first
    | (split at hf)
    | (obtain ⟨rfl, -⟩ := hf; cases hk)
    | (obtain ⟨_, _, rfl, -⟩ := hf; cases hk))
  exact ⟨‹ma.nc = true›, ‹A.any (·.ncLoads t.pc) = true›⟩

/-- A non-coherent read can only be fired by an `ld.*.nc` instruction when `A` allows it. -/
theorem fires_nc_info {g : Nat} {t : TState} {op : Op} {pc : Nat} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t op) e o) {a : Acc} {bs : List (Option Byte)}
    (hk : e.kind = .nc a bs) : Scan.ncOp op = true ∧ A.any (·.ncLoads t.pc) = true := by
  have hcls := hk ▸ fires_eventClass hf
  have hload : opEventClass op = .load := by
    cases h : opEventClass op <;> simp [h, EventInClass] at hcls ⊢
  cases op with
  | mem ma =>
    have hmk : ma.kind = .load := by
      cases hk' : ma.kind <;> simp [opEventClass, hk'] at hload
      rfl
    simp only [Scan.ncOp, hmk, beq_self_eq_true, Bool.true_and]
    simp only [eventTmpl, memTmpl] at hf
    split at hf
    · split at hf
      · unfold acquireLoadTmpl at hf
        split at hf
        · obtain ⟨_, _, rfl, -⟩ := hf; cases hk
        · exact absurd (loadTmpl_nc_info hf hk).1 (by simp)
      · exact loadTmpl_nc_info hf hk
      · rename_i hst _ _; rw [hmk] at hst; cases hst
      · rename_i hst _; rw [hmk] at hst; cases hst
      · exact accessTmpl_nc_info hf hk
    · unfold atomTmpl at hf
      dsimp only at hf
      split at hf
      · obtain ⟨rfl, -⟩ := hf; cases hk
      · obtain ⟨_, _, rfl, -⟩ := hf; cases hk
    · split at hf
      · exact accessTmpl_nc_info hf hk
      · obtain ⟨rfl, -⟩ := hf; cases hk
  | warp w =>
    cases hw : w.kind with
    | vote m _ => cases m <;> simp [opEventClass, hw] at hload
    | _ => simp [opEventClass, hw] at hload
  | fence f => cases f <;> simp [opEventClass] at hload
  | _ => simp [opEventClass] at hload

theorem fires_not_nc {g : Nat} {t : TState} {op : Op} {pc : Nat} {e : Event} {o : Option TState}
    (hA : A.any (·.ncLoads t.pc) = false) (hf : Fires pc (eventTmpl A L g t op) e o)
    {a : Acc} {bs : List (Option Byte)} : e.kind ≠ .nc a bs := by
  intro hk
  have h := (fires_nc_info hf hk).2
  rw [hA] at h
  cases h

theorem noNc_of_assumptions (hX : Consistent L K A mem0 X)
    (hA : ∀ pc, A.any (·.ncLoads pc) = false)
    {i : EvId} {pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (he : X.get i = some ⟨pc, .nc a bs⟩) : False := by
  rcases Core.get_source hX he with ⟨_, hf⟩ | ⟨t, _, _, _, _, hf⟩
  · cases hf
  · exact fires_not_nc (hA t.pc) hf rfl

theorem noNc_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !Scan.ncOp ins.op) = true)
    {i : EvId} {pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (he : X.get i = some ⟨pc, .nc a bs⟩) : False :=
  no_kind_of_code hX Scan.ncOp (fun k => k = .nc a bs) (fun _ h => by cases h)
    (fun hf hk => (fires_nc_info hf hk).1) hscan he rfl

/-! ## Write byte-length and release semantics (`WriteBytes`) -/

noncomputable section WriteBytes

private theorem storeValue_bytes {w : Nat} {v v' : Value} (h : storeValue w v = .ok v') :
    v'.bytes = w / 8 := by
  unfold storeValue at h
  split at h
  · rename_i hv
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact hv
  · split at h
    · split at h
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        rfl
      · cases h
    · cases h

private theorem bind_storeValue_bytes {w : Nat} {r : Exec Value} {v' : Value}
    (h : (r >>= storeValue w) = .ok v') : v'.bytes = w / 8 := by
  cases r with
  | error _ => simp only [bind, Except.bind] at h; cases h
  | ok _ => exact storeValue_bytes h

private theorem semAcc_size (a : MemAccess) (acc : Acc) : (a.semAcc acc).size = acc.size := by
  cases h : a.sem <;> simp [MemAccess.semAcc, h]

private theorem semAcc_release (a : MemAccess) (acc : Acc) (hr : acc.release = false) :
    (a.semAcc acc).release = true ↔ a.sem = .release ∨ a.sem = .acqRel := by
  cases h : a.sem <;> simp [MemAccess.semAcc, h, hr]

private theorem accessAcc_info {g : Nat} {t : TState} {a : MemAccess} {acc : Acc}
    (h : accessAcc L g t a = .ok acc) :
    acc.size = a.elem.width / 8 ∧
      (acc.release = true ↔ a.sem = .release ∨ a.sem = .acqRel) := by
  have hmap : ∀ {α : Type} {f : α → Acc} {x : Exec α} {r : Acc}, f <$> x = .ok r →
      ∃ y, x = .ok y ∧ f y = r := by
    intro α f x r hx
    cases x with
    | error _ => simp at hx
    | ok y => exact ⟨y, rfl, by simpa using hx⟩
  unfold accessAcc at h
  simp only [bind, Except.bind] at h
  repeat' (first | split at h | contradiction)
  obtain ⟨acc0, h0, he⟩ := hmap h
  unfold elemAcc at h0
  split at h0
  · cases h0
  · simp only [pure, Except.pure, Except.ok.injEq] at h0
    subst h0
    subst he
    exact ⟨semAcc_size a _, semAcc_release a _ rfl⟩

private theorem storeTmpl_bytes {g : Nat} {t : TState} {sp : Space} {w : Nat}
    {base : Nat} {off : Int} {srcs : List Opnd} {a : Acc} {bs : List Byte} {u : TState}
    (h : storeTmpl L g t sp w base off srcs = .write a bs u) :
    bs.length = a.size ∧ a.release = false := by
  unfold storeTmpl at h
  split at h
  · cases h
  · rename_i a' heq
    simp only [bind, Except.bind] at heq
    split at heq
    · cases heq
    · unfold elemAcc at heq
      split at heq
      · cases heq
      · simp only [pure, Except.pure, Except.ok.injEq] at heq
        subst heq
        repeat' (first | split at h | (cases h; done))
        simp only [Tmpl.write.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        rename_i v _ hv
        exact ⟨by simpa [Value.toBytes] using bind_storeValue_bytes hv, rfl⟩

private theorem accessTmpl_bytes {g : Nat} {t : TState} {ma : MemAccess} {a : Acc}
    {bs : List Byte} {u : TState} (h : accessTmpl A L g t ma = .write a bs u) :
    bs.length = a.size ∧
      (a.release = true ↔ ma.kind = .store ∧ (ma.sem = .release ∨ ma.sem = .acqRel)) := by
  unfold accessTmpl bulkInitTmpl at h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · simp only [Tmpl.write.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      obtain hk : ma.kind = .bulkInit := by assumption
      exact ⟨by simp, by simp [hk]⟩
  · repeat' (first | split at h | cases h)
  · split at h
    · cases h
    · rename_i acc hacc
      repeat' (first | split at h | (cases h; done))
      simp only [Tmpl.write.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      rename_i v _ hv
      obtain ⟨hsz, hrel⟩ := accessAcc_info hacc
      obtain hk : ma.kind = .store := by assumption
      exact ⟨by simpa [Value.toBytes, hsz] using bind_storeValue_bytes hv, by simpa [hk] using hrel⟩
  · cases h

private theorem release_of_access {g : Nat} {t : TState} {ma : MemAccess} {a : Acc}
    {bs : List Byte} {u : TState}
    (hm : accessTmpl A L g t ma = .write a bs u) (hr : Scan.releaseWriteOp (.mem ma) = false) :
    a.release = false := by
  by_cases h : a.release = true
  · obtain ⟨hk, hs⟩ := (accessTmpl_bytes hm).2.mp h
    rcases hs with hs | hs <;> simp [Scan.releaseWriteOp, hk, hs] at hr
  · simpa using h

private theorem atomTmpl_noWrite {g : Nat} {t : TState} {ma : MemAccess} {a : Acc}
    {bs : List Byte} {u : TState} : atomTmpl A L g t ma ≠ .write a bs u := by
  unfold atomTmpl
  dsimp only
  repeat' first | split | (intro h; cases h)

private theorem matrixTmpl_write_spec {g : Nat} {t : TState} {i : MatrixInstr} {a : Acc}
    {bs : List Byte} {u : TState} (h : matrixTmpl L g t i = .write a bs u) :
    (∃ mv, i.op = .move mv ∧ mv.store = true) ∧ a.release = false := by
  unfold matrixTmpl at h
  split at h
  · split at h
    · rename_i mv _ hop
      unfold matrixMoveTmpl at h
      dsimp only at h
      split at h
      · split at h
        · split at h <;> cases h
        · split at h
          · cases h
          · simp only [Tmpl.write.injEq] at h
            obtain ⟨rfl, -, -⟩ := h
            exact ⟨⟨mv, hop, by assumption⟩, rfl⟩
      · split at h
        · split at h <;> cases h
        · cases h
    all_goals (first | (split at h <;> cases h) | cases h)
  · cases h

private theorem fires_write_tmpl {pc : Nat} {m : Tmpl} {epc : Nat} {a : Acc} {bs : List Byte}
    {o : Option TState} (hf : Fires pc m ⟨epc, .wr a bs⟩ o) :
    (∃ u, m = .write a bs u) ∨ (∃ dst u, m = .tcAllocStore dst u ∧ a.release = false) := by
  cases m <;> simp only [Fires] at hf
  case write => exact .inl ⟨_, by aesop⟩
  case tcAllocStore dst u =>
    obtain ⟨col, -, he, -⟩ := hf
    simp only [Event.mk.injEq, Kind.wr.injEq] at he
    obtain ⟨-, rfl, -⟩ := he
    exact .inr ⟨dst, u, rfl, rfl⟩
  all_goals aesop

private theorem fires_write_class {g : Nat} {t : TState} {op : Op} {pc : Nat} {e : Event}
    {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) e o)
    {a : Acc} {bs : List Byte} (hk : e.kind = .wr a bs) :
    opEventClass op = .store ∨ opEventClass op = .matrix ∨ opEventClass op = .tcAlloc := by
  have h := hk ▸ fires_eventClass hf
  cases hc : opEventClass op <;> simp [hc, EventInClass] at h ⊢

/-- A write fired by a `sizedWrite` instruction carries as many bytes as its footprint. -/
theorem fires_write_length {g : Nat} {t : TState} {op : Op} {pc : Nat} {e : Event}
    {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) e o)
    {a : Acc} {bs : List Byte} (hk : e.kind = .wr a bs) (hs : Scan.sizedWrite op = true) :
    bs.length = a.size := by
  have hcls := fires_write_class hf hk
  obtain ⟨epc, ek⟩ := e
  simp only at hk
  subst hk
  rcases fires_write_tmpl hf with ⟨u, hm⟩ | ⟨dst, u, hm, _⟩
  · cases op
    case mem ma =>
      have hmk : ma.kind = .store ∨ ma.kind = .bulkInit := by
        cases h : ma.kind <;> simp [opEventClass, h] at hcls ⊢
      simp only [eventTmpl, memTmpl] at hm
      split at hm
      · split at hm
        · have hk' : ma.kind = .load := by assumption
          rcases hmk with h | h <;> rw [h] at hk' <;> cases hk'
        · have hk' : ma.kind = .load := by assumption
          rcases hmk with h | h <;> rw [h] at hk' <;> cases hk'
        · simp only [releaseStoreTmpl] at hm
          split at hm
          · rename_i a0 bs0 t0 h0
            simp only [Tmpl.write.injEq] at hm
            obtain ⟨rfl, rfl, -⟩ := hm
            exact (storeTmpl_bytes h0).1
          · rename_i hne
            exact absurd hm (hne a bs u)
        · exact (storeTmpl_bytes hm).1
        · rcases hmk with hk' | hk' <;> exact (accessTmpl_bytes hm).1
      · exact absurd hm atomTmpl_noWrite
      · split at hm
        · exact (accessTmpl_bytes hm).1
        · cases hm
    case matrix m =>
      obtain ⟨⟨mv, hmo, hst⟩, -⟩ := matrixTmpl_write_spec hm
      simp [Scan.sizedWrite, hmo, hst] at hs
    case tcAlloc group base off nc =>
      simp only [eventTmpl, tcTmpl, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at hm
      repeat' (first | split at hm | simp [ofExec] at hm)
    case warp w =>
      cases hw : w.kind with
      | vote m _ => cases m <;> simp [opEventClass, hw] at hcls
      | _ => simp [opEventClass, hw] at hcls
    case fence f => cases f <;> simp [opEventClass] at hcls
    all_goals simp [opEventClass] at hcls
  · simp only [Fires, hm] at hf
    obtain ⟨col, -, he, -⟩ := hf
    simp only [Event.mk.injEq, Kind.wr.injEq] at he
    obtain ⟨-, h1, rfl⟩ := he
    rw [h1]
    simp [Value.toBytes, Value.bytes]

/-- A write releases only when fired by a `releaseWriteOp` instruction. -/
theorem fires_write_release {g : Nat} {t : TState} {op : Op} {pc : Nat} {e : Event}
    {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) e o)
    {a : Acc} {bs : List Byte} (hk : e.kind = .wr a bs) (hr : Scan.releaseWriteOp op = false) :
    a.release = false := by
  have hcls := fires_write_class hf hk
  obtain ⟨epc, ek⟩ := e
  simp only at hk
  subst hk
  rcases fires_write_tmpl hf with ⟨u, hm⟩ | ⟨dst, u, _, ha⟩
  · cases op
    case mem ma =>
      have hmk : ma.kind = .store ∨ ma.kind = .bulkInit := by
        cases h : ma.kind <;> simp [opEventClass, h] at hcls ⊢
      simp only [eventTmpl, memTmpl] at hm
      split at hm
      · split at hm
        · have hk' : ma.kind = .load := by assumption
          rcases hmk with h | h <;> rw [h] at hk' <;> cases hk'
        · have hk' : ma.kind = .load := by assumption
          rcases hmk with h | h <;> rw [h] at hk' <;> cases hk'
        · have hk' : ma.kind = .store := by assumption
          have hs' : ma.sem = .release := by assumption
          simp [Scan.releaseWriteOp, hk', hs'] at hr
        · exact (storeTmpl_bytes hm).2
        · exact release_of_access hm hr
      · exact absurd hm atomTmpl_noWrite
      · split at hm
        · exact release_of_access hm hr
        · cases hm
    case matrix m => exact (matrixTmpl_write_spec hm).2
    case tcAlloc group base off nc =>
      simp only [eventTmpl, tcTmpl, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at hm
      repeat' (first | split at hm | simp [ofExec] at hm)
    case warp w =>
      cases hw : w.kind with
      | vote m _ => cases m <;> simp [opEventClass, hw] at hcls
      | _ => simp [opEventClass, hw] at hcls
    case fence f => cases f <;> simp [opEventClass] at hcls
    all_goals simp [opEventClass] at hcls
  · exact ha

/-- Static code scan: if every instruction satisfies `sizedWrite`, every write carries
`bs.length = a.size`. -/
theorem write_length_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => Scan.sizedWrite ins.op) = true)
    {i : EvId} {pc : Nat} {a : Acc} {bs : List Byte}
    (he : X.get i = some ⟨pc, .wr a bs⟩) : bs.length = a.size := by
  rcases Core.get_source hX he with ⟨_, hf⟩ | ⟨_, ins, _, _, hc, hf⟩
  · cases hf
  · exact fires_write_length hf rfl (List.all_eq_true.mp hscan ins (List.mem_of_getElem? hc))

/-- Static code scan: if no instruction satisfies `releaseWriteOp`, no write has
`a.release = true`. -/
theorem noReleaseWrite_of_scan (hX : Consistent L K A mem0 X)
    (hscan : K.code.all (fun ins => !Scan.releaseWriteOp ins.op) = true)
    {i : EvId} {pc : Nat} {a : Acc} {bs : List Byte}
    (he : X.get i = some ⟨pc, .wr a bs⟩) : a.release = false := by
  rcases Core.get_source hX he with ⟨_, hf⟩ | ⟨_, ins, _, _, hc, hf⟩
  · cases hf
  · have h := List.all_eq_true.mp hscan ins (List.mem_of_getElem? hc)
    exact fires_write_release hf rfl (by simpa using h)

end WriteBytes

end PTX.V5.Cert

namespace PTX

-- Make the scan names available in existing kernel namespaces.
export V5.Cert.Scan (tcAnyOp clusterOp setMaxRegOp bulkOp invalOp tensorPrefetchOp
  asyncArriveOp bulkPrefetchOp clcQueryOp matrixOp ncOp proxyFenceOp rmwOp
  tcCpOp tcMmaOp shiftTcOp tensorOp tensorStoreOp fenceThreadOp waitOp
  tcCommitOp asyncCommitOp asyncWaitOp bulkCommitOp bulkWaitOp arriveOp mbInitOp
  releaseWriteOp sizedWrite)
export V5.Cert (no_kind_of_code fires_clcIssue_op fires_asyncArrive_op fires_bulkPrefetch_op
  fires_nc_info fires_not_nc fires_write_length fires_write_release)
export V5.Core (get_source)

end PTX

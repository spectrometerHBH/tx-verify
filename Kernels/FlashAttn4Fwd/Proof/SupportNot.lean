-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Cert.StaticSafe
public import Lemmas.V5.Cert.StaticTc
public import Lemmas.V5.Domain.Ops
public import Lemmas.V5.Domain.Trace
public import Lemmas.Kernel.PlainStep

public section

/-! # Flow-free `Not*` wrappers for `FlashAttn4Fwd`

The FA4 upper layers name instruction classifiers and their firing lemmas after the retired
`Lemmas/Flow/Not*.lean` files. This file keeps those names in `PTX.Flow`, proved over the V5
event classification (`PTX.V5.opEventClass`, `PTX.V5.fires_eventClass`): an event of a kind fires
only from an instruction of the kind's class (`ClassEq` relates each classifier to its classes).

Classifiers already in `PTX` (exported by `Lemmas.V5.Cert.StaticSafe` / `StaticTc`) are reused:
`asyncWaitOp bulkOp invalOp bulkCommitOp clusterOp matrixOp setMaxRegOp rmwOp tcAnyOp tcMmaOp
tcShiftOp tensorOp tensorPrefetchOp threadFenceOp waitOp`, and `PTX.V5.Domain.objectOp`. New here:
`barOp commitOp initOp readOp tcStOp`, and the template predicates `NotWait NotCommit NotTensor
NotRead NotMatrix` with their `eventTmpl_not*` / `fires_not*` lemmas.

Old -> new differences (statements otherwise unchanged):
* `Flow.atomicOp` (rule `THREAD-ATOMIC`) -> `PTX.rmwOp` (kind is a read-modify-write):
  `fires_rmw_op` concludes `rmwOp op = true`.
* `Flow.readOp` now also counts every `.matrix` instruction (the class of matrix events).
* Names that already exist in V5 are not redefined: `fires_exit_op fires_write_op writeOp
  fires_tensorStore_op tensorStoreOp fires_bulkWait_op bulkWaitOp fires_tcData_op tcDataOp
  isTcData commitsTo_of_kind` (`PTX.V5.Domain`), `fires_clcIssue_op fires_asyncArrive_op
  fires_bulkPrefetch_op fires_not_nc no_kind_of_code get_source` (`PTX`). -/

namespace PTX.Flow
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-! ## New classifiers -/

/-- Whether an instruction is a CTA barrier (`bar.sync`, `barrier.sync`, `bar.arrive`). -/
@[expose] def barOp : Op → Bool
  | .barSync .. | .barSyncN .. | .barArrive .. => true
  | _ => false

/-- Whether an instruction is a `tcgen05.commit`. -/
@[expose] def commitOp : Op → Bool
  | .tcCommit .. => true
  | _ => false

/-- Whether an instruction is an `mbarrier.init`. -/
@[expose] def initOp : Op → Bool
  | .mbarInit .. => true
  | _ => false

/-- Whether an instruction may fire a read: a load, or a warp matrix instruction. -/
@[expose] def readOp : Op → Bool
  | .mem a => match a.kind with
    | .load => true
    | _ => false
  | .matrix _ => true
  | _ => false

/-- Whether an instruction is a `tcgen05.st`. -/
@[expose] def tcStOp : Op → Bool
  | .tcSt .. => true
  | _ => false

/-- The event kinds that name a barrier object or a completion mechanism. -/
@[expose] def ObjectKind : Kind → Prop
  | .mbInit .. | .mbInval .. | .arrive .. | .wait .. | .tensorIssue .. | .copy _
  | .asyncArrive .. | .clcIssue .. => True
  | .tc (.commit _) => True
  | _ => False

/-! ## Classifiers against the event classes -/

/-- Whether a class is one of `cs`. -/
private def inCls (cs : List EventClass) (c : EventClass) : Bool := cs.contains c

private structure ClassEq (op : Op) : Prop where
  asyncWait : inCls [.asyncWait] (opEventClass op) = asyncWaitOp op
  copy : inCls [.copy] (opEventClass op) = bulkOp op
  inval : inCls [.mbInval] (opEventClass op) = invalOp op
  bar : inCls [.barSync, .barArrive] (opEventClass op) = barOp op
  bulkCommit : inCls [.bulkCommit] (opEventClass op) = bulkCommitOp op
  cluster : inCls [.cluster] (opEventClass op) = clusterOp op
  commit : inCls [.tcCommit] (opEventClass op) = commitOp op
  init : inCls [.mbInit] (opEventClass op) = initOp op
  matrix : inCls [.matrix] (opEventClass op) = matrixOp op
  read : inCls [.load, .matrix] (opEventClass op) = readOp op
  setMaxReg : inCls [.setMaxReg] (opEventClass op) = setMaxRegOp op
  rmw : inCls [.rmw] (opEventClass op) = rmwOp op
  shfl : inCls [.shfl] (opEventClass op) = op.isShfl
  tc : inCls [.tcAlloc, .tcResource, .tcMma, .tcCommit, .tcFence, .tcLd, .tcWaitLd, .tcSt,
    .tcWaitSt, .tcCp, .tcShift] (opEventClass op) = tcAnyOp op
  tcMma : inCls [.tcMma] (opEventClass op) = tcMmaOp op
  tcShift : inCls [.tcShift] (opEventClass op) = tcShiftOp op
  tcSt : inCls [.tcSt] (opEventClass op) = tcStOp op
  tensor : inCls [.tensorIssue] (opEventClass op) = tensorOp op
  tensorPrefetch : inCls [.tensorPrefetch] (opEventClass op) = tensorPrefetchOp op
  threadFence : inCls [.fence] (opEventClass op) = threadFenceOp op
  wait : inCls [.wait] (opEventClass op) = waitOp op
  object : inCls [.mbInit, .mbInval, .arrive, .wait, .tensorIssue, .copy, .asyncArrive,
    .clcIssue, .tcCommit] (opEventClass op) = objectOp op

private theorem class_eq (op : Op) : ClassEq op := by
  cases op with
  | mem a =>
    cases hk : a.kind <;> constructor <;>
      simp only [opEventClass, rmwOp, V5.Cert.Scan.rmwOp, readOp, hk] <;> rfl
  | warp w =>
    obtain ⟨kind, ty, ds, ss, mask⟩ := w
    cases kind with
    | vote m _ => cases m <;> constructor <;> rfl
    | _ => constructor <;> rfl
  | fence f => cases f <;> constructor <;> rfl
  | _ => constructor <;> rfl

/-- The class of an event of kind `k` fired by `op`. -/
private theorem class_of {A : List Assumption} {L : Launch} {g pc : Nat} {t : TState} {op : Op}
    {e : Event} {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) e o) {k : Kind}
    (hk : e.kind = k) : EventInClass (opEventClass op) k := by
  rw [← hk]; exact fires_eventClass hf

/-- Every class containing a kind is a class of the given set (by cases on the class). -/
local macro "class_tac" : tactic =>
  `(tactic| (intro c h; cases c <;> first | rfl | cases h))

/-- A classifier holds of an instruction whose class contains the kind of one of its events. -/
private theorem class_true {c : EventClass} {k : Kind} {cs : List EventClass} {p : Bool}
    (heq : inCls cs c = p) (h : EventInClass c k) (hb : ∀ c, EventInClass c k → inCls cs c = true) :
    p = true := heq ▸ hb c h

/-! ## Firing lemmas -/

variable {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op} {pc : Nat}
  {e : Event} {o : Option TState}

theorem fires_asyncWait_op (hf : Fires pc (eventTmpl A L g t op) e o) {n : Nat}
    (hk : e.kind = .asyncWait n) : asyncWaitOp op = true := by
  have h := class_of hf hk
  exact class_true (class_eq op).asyncWait h (by class_tac)

theorem fires_bulk_op (hf : Fires pc (eventTmpl A L g t op) e o) {s : AsyncCopy.Spec}
    (hk : e.kind = .copy s) : bulkOp op = true := by
  have h := class_of hf hk
  exact class_true (class_eq op).copy h (by class_tac)

theorem fires_mbInval_op (hf : Fires pc (eventTmpl A L g t op) e o) {m : Loc}
    (hk : e.kind = .mbInval m) : invalOp op = true := by
  have h := class_of hf hk
  exact class_true (class_eq op).inval h (by class_tac)

theorem fires_bar_op (hf : Fires pc (eventTmpl A L g t op) e o) {id : Nat} {c : Option Nat}
    {m : BarMode} (hk : e.kind = .bar id c m) : barOp op = true := by
  have h := class_of hf hk
  cases m <;> exact class_true (class_eq op).bar h (by class_tac)

theorem fires_bulkCommit_op (hf : Fires pc (eventTmpl A L g t op) e o)
    (hk : e.kind = .bulkCommit) : bulkCommitOp op = true := by
  have h := class_of hf hk
  exact class_true (class_eq op).bulkCommit h (by class_tac)

theorem fires_matrix_op (hf : Fires pc (eventTmpl A L g t op) e o) {mo : MatrixOp}
    {own recv : List (Option Byte)} (hk : e.kind = .matrix mo own recv) :
    matrixOp op = true := by
  have h := class_of hf hk
  exact class_true (class_eq op).matrix h (by class_tac)

theorem fires_read_op (hf : Fires pc (eventTmpl A L g t op) e o) {a : Acc}
    {bs : List (Option Byte)} (hk : e.kind = .rd a bs) : readOp op = true := by
  have h := class_of hf hk
  exact class_true (class_eq op).read h (by class_tac)

theorem fires_rmw_op (hf : Fires pc (eventTmpl A L g t op) e o) {a : Acc}
    {old : List (Option Byte)} {new : Option (List Byte)} (hk : e.kind = .rmw a old new) :
    rmwOp op = true := by
  have h := class_of hf hk
  exact class_true (class_eq op).rmw h (by class_tac)

theorem fires_shfl_op (hf : Fires pc (eventTmpl A L g t op) e o)
    (hs : Execution.isShfl e = true) : op.isShfl = true := by
  obtain ⟨epc, ek⟩ := e
  cases ek <;> simp only [Execution.isShfl, Bool.false_eq_true] at hs
  have h := class_of hf rfl
  exact class_true (class_eq op).shfl h (by class_tac)

theorem fires_tcMma_op (hf : Fires pc (eventTmpl A L g t op) e o) {dst : Nat}
    {sp : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (hk : e.kind = .tc (.mma dst sp acc mask)) : tcMmaOp op = true := by
  have h := class_of hf hk
  exact class_true (class_eq op).tcMma h (by class_tac)

theorem fires_tcShift_op (hf : Fires pc (eventTmpl A L g t op) e o) {spec : TcShift.Spec}
    (hk : e.kind = .tc (.shift spec)) : tcShiftOp op = true := by
  have h := class_of hf hk
  exact class_true (class_eq op).tcShift h (by class_tac)

theorem fires_tcSt_op (hf : Fires pc (eventTmpl A L g t op) e o) {a : Nat} {vals : List Value}
    {sh : TcShape} (hk : e.kind = .tc (.st a vals sh)) : tcStOp op = true := by
  have h := class_of hf hk
  exact class_true (class_eq op).tcSt h (by class_tac)

theorem fires_tensorPrefetch_op (hf : Fires pc (eventTmpl A L g t op) e o) {a : Nat}
    {s : TensorPrefetch.Spec} (hk : e.kind = .tensorPrefetch a s) :
    tensorPrefetchOp op = true := by
  have h := class_of hf hk
  exact class_true (class_eq op).tensorPrefetch h (by class_tac)

theorem fires_threadFence_op (hf : Fires pc (eventTmpl A L g t op) e o) {sem : FenceSem}
    {sc : MbarScope} (hk : e.kind = .fence sem sc) : threadFenceOp op = true := by
  have h := class_of hf hk
  exact class_true (class_eq op).threadFence h (by class_tac)

/-- An instruction without a `tcgen05` operation fires no `tcgen05` event. -/
theorem fires_notTc (hop : tcAnyOp op = false) (hf : Fires pc (eventTmpl A L g t op) e o) :
    ∀ k, e.kind ≠ .tc k := by
  intro k hk
  have h := class_of hf hk
  have h' : tcAnyOp op = true := by
    cases k <;> exact class_true (class_eq op).tc h (by class_tac)
  rw [hop] at h'
  cases h'

/-- An instruction that is not an `mbarrier.init` fires no initialization. -/
theorem notInit_of_op (hop : initOp op = false) (hf : Fires pc (eventTmpl A L g t op) e o) :
    ∀ l c, e.kind ≠ .mbInit l c := by
  intro l c hk
  have h := class_of hf hk
  have h' : initOp op = true := class_true (class_eq op).init h (by class_tac)
  rw [hop] at h'
  cases h'

/-- An instruction without a barrier object fires no event on one. -/
theorem notObject_of_op (hop : objectOp op = false) (hf : Fires pc (eventTmpl A L g t op) e o) :
    ¬ ObjectKind e.kind := by
  intro hk
  obtain ⟨epc, ek⟩ := e
  have h := class_of hf (k := ek) rfl
  have h' : objectOp op = true := by
    rw [← (class_eq op).object]
    generalize opEventClass op = c at h ⊢
    cases ek <;> simp only [ObjectKind] at hk
    all_goals first
      | (cases c <;> first | rfl | cases h)
      | (rename_i tk; cases tk <;>
          first | exact (hk : False).elim | (cases c <;> first | rfl | cases h))
  rw [hop] at h'
  cases h'

/-- A `barrier.cluster` instruction fires the cluster event of its own operation. -/
theorem fires_cluster_op (hf : Fires pc (eventTmpl A L g t op) e o) {cop : ClusterOp}
    (hk : e.kind = .cluster cop) : op = .cluster cop := by
  have h := class_of hf hk
  have hq : clusterOp op = true := class_true (class_eq op).cluster h (by class_tac)
  cases op <;> simp only [clusterOp, V5.Cert.Scan.clusterOp, Bool.false_eq_true] at hq
  rename_i cop'
  simp only [eventTmpl, Fires] at hf
  rw [hf.1] at hk
  cases hk
  rfl

/-- A `setmaxnreg` event is fired by the `setmaxnreg` instruction of its own operands. -/
theorem fires_setMaxReg_op (hf : Fires pc (eventTmpl A L g t op) e o) {inc : Bool}
    {n inst : Nat} (hk : e.kind = .setMaxReg inc n inst) : op = .setMaxReg inc n := by
  have h := class_of hf hk
  have hq : setMaxRegOp op = true := class_true (class_eq op).setMaxReg h (by class_tac)
  cases op <;> simp only [setMaxRegOp, V5.Cert.Scan.setMaxRegOp, Bool.false_eq_true] at hq
  rename_i inc' n'
  simp only [eventTmpl, SetMaxNReg.tmpl] at hf
  split at hf
  · obtain ⟨inst', he, -⟩ := hf
    rw [he] at hk
    simp only [Kind.setMaxReg.injEq] at hk
    obtain ⟨rfl, rfl, -⟩ := hk
    rfl
  · simp only [Fires] at hf
    rw [hf.1] at hk
    cases hk

/-- A valid `setmaxnreg` fires its own request. -/
theorem fires_of_setMaxReg_op {inc : Bool} {n : Nat} (hv : SetMaxNReg.validCount n = true)
    (hf : Fires pc (eventTmpl A L g t (.setMaxReg inc n)) e o) :
    ∃ inst, e = ⟨pc, .setMaxReg inc n inst⟩ := by
  simp only [eventTmpl, SetMaxNReg.tmpl, hv, ite_true] at hf
  obtain ⟨inst, he, -⟩ := hf
  exact ⟨inst, he⟩

/-- A full-warp `shfl.sync.idx` from lane 0 of register `r` fires a shuffle whose operand is the
register's value. -/
theorem fires_shfl_idx {d r : Nat} {p : Option Nat} {ty : Option DType} {mask : Opnd}
    {v : Value} (hr : t.regs r = some v)
    (hf : Fires pc (eventTmpl A L g t (.warp ⟨.shfl .idx, ty, some d :: (p.map some).toList,
      [.reg r, .imm 0, .imm 31], some mask⟩)) e o)
    (hs : Execution.isShfl e = true) : ∃ recv ok, e = ⟨pc, .shfl .idx v 0 31 recv ok⟩ := by
  have hp : (p.map some).toList.head?.join = p := by cases p <;> rfl
  simp only [eventTmpl] at hf
  rcases warpTmpl_shfl (L := L) (g := g) (t := t) (mode := .idx) (ty := ty) (d := d)
    (ps := (p.map some).toList) (a := .reg r) (b := .imm 0) (c := .imm 31) (mask := mask) with
    h | h <;> rw [h] at hf
  swap
  · obtain ⟨epc, ek⟩ := e
    simp_all [Fires, Execution.isShfl]
  rw [hp] at hf
  simp only [shflTmpl, readValue, readReg, hr, readBits] at hf
  repeat' (split at hf)
  all_goals simp_all [Fires, pure, Except.pure, bind, Except.bind, Execution.isShfl]
  all_goals subst_vars
  all_goals aesop

/-- A poll is on an mbarrier of the thread's own CTA. -/
theorem fires_wait_local (hf : Fires pc (eventTmpl A L g t op) e o) {m : Loc} {p : Nat}
    {ok acq : Bool} {sc : MbarScope} (hk : e.kind = .wait m p ok acq sc) :
    m.space = .shared ∧ m.cta = g / L.block := by
  have h := class_of hf hk
  have hq : waitOp op = true := class_true (class_eq op).wait h (by class_tac)
  cases op <;> simp only [waitOp, V5.Cert.Scan.waitOp, Bool.false_eq_true] at hq
  rename_i q b off par a s
  cases hm : mbarLoc L g t b off with
  | error f =>
    simp only [eventTmpl, tmaTmpl, hm, bind, Except.bind, ofExec] at hf
    simp only [widenMbarScope, ite_self, Fires] at hf
    rw [hf.1] at hk
    cases hk
  | ok m' =>
    simp only [eventTmpl, tmaTmpl, hm, bind, Except.bind, pure, Except.pure] at hf
    cases hq : readBits L g t 32 par with
    | error f =>
      simp only [hq, ofExec, widenMbarScope, ite_self, Fires] at hf
      rw [hf.1] at hk
      cases hk
    | ok q' =>
      simp only [hq, ofExec] at hf
      cases a <;> cases s <;> simp only [widenMbarScope] at hf <;> split_ifs at hf <;>
      · obtain ⟨ok', he, -⟩ := hf
        rw [he] at hk
        cases hk
        exact mbarLoc_local hm

/-- A poll is on the object its address evaluates to. -/
theorem fires_wait_loc {p base : Nat} {off : Int} {par : Opnd} {acq : Bool} {sc : MbarScope}
    {m : Loc} (hm : mbarLoc L g t base off = .ok m)
    (hf : Fires pc (eventTmpl A L g t (.mbarWait p base off par acq sc)) e o) :
    ∀ m' q ok acq' sc', e.kind = .wait m' q ok acq' sc' → m' = m := by
  intro m' q ok acq' sc' hk
  simp only [eventTmpl, tmaTmpl, hm, bind, Except.bind, pure, Except.pure] at hf
  cases hq : readBits L g t 32 par with
  | error f =>
    simp only [hq, ofExec, widenMbarScope, ite_self, Fires] at hf
    rw [hf.1] at hk
    cases hk
  | ok q' =>
    simp only [hq, ofExec] at hf
    cases acq <;> cases sc <;> simp only [widenMbarScope] at hf <;> split_ifs at hf <;>
    · obtain ⟨ok', he, -⟩ := hf
      rw [he] at hk
      cases hk
      rfl

/-! ## Template predicates -/

/-- A template that does not poll an mbarrier. -/
@[expose] def NotWait : Tmpl → Prop
  | .wait .. => False
  | _ => True

/-- A template that fires no Tensor Core commit. -/
@[expose] def NotCommit : Tmpl → Prop
  | .tc (.commit _) _ => False
  | _ => True

/-- A template that issues no tensor load. -/
@[expose] def NotTensor : Tmpl → Prop
  | .tensorIssue .. => False
  | _ => True

/-- A template that reads no memory. -/
@[expose] def NotRead : Tmpl → Prop
  | .read .. => False
  | _ => True

/-- A template that performs no warp matrix operation. -/
@[expose] def NotMatrix : Tmpl → Prop
  | .matrix .. => False
  | _ => True

theorem fires_notWait {m : Tmpl} (hm : NotWait m) (hf : Fires pc m e o) :
    ∀ l p ok acq sc, e.kind ≠ .wait l p ok acq sc := by
  intro l p ok acq sc he
  cases m <;> simp only [NotWait] at hm <;> simp only [Fires] at hf <;> aesop

theorem fires_notCommit {m : Tmpl} (hm : NotCommit m) (hf : Fires pc m e o) :
    ∀ sp, e.kind ≠ .tc (.commit sp) := by
  intro sp he
  cases m <;> simp only [NotCommit] at hm <;> simp only [Fires] at hf <;> try aesop

theorem fires_notTensor {m : Tmpl} (hm : NotTensor m) (hf : Fires pc m e o) :
    ∀ (a : Nat) (s : TensorCopy.Spec), e.kind ≠ .tensorIssue a s := by
  intro a s he
  cases m <;> simp only [NotTensor] at hm <;> simp only [Fires] at hf <;> aesop

theorem commitOp_ne (h : commitOp op = false) :
    ∀ (group : CtaGroup) (base : Nat) (off : Int) (mask : Option Opnd),
      op ≠ .tcCommit group base off mask := by
  intro group base off mask hop
  subst hop
  simp [commitOp] at h

theorem commitsTo_of_notCommit {m : Loc} (h : ∀ sp, e.kind ≠ .tc (.commit sp)) :
    commitsTo m e = false := by
  unfold commitsTo
  split
  · rename_i sp heq
    exact absurd heq (h sp)
  · rfl

theorem issues_snoc (m : Loc) (es : List Event) (e : Event) :
    (es ++ [e]).countP (issuesTo m) = es.countP (issuesTo m) + if issuesTo m e then 1 else 0 := by
  simp only [List.countP_append, List.countP_singleton]

/-- From a template of a given shape and a firing of it, the class of the instruction. -/
private theorem tmpl_class {m : Tmpl} (hm : eventTmpl A L g t op = m) {k : Kind}
    {u : Option TState} (hf : Fires 0 m ⟨0, k⟩ u) : EventInClass (opEventClass op) k := by
  subst hm
  exact fires_eventClass hf

theorem eventTmpl_notWait (hop : ∀ p b o par a s, op ≠ .mbarWait p b o par a s) :
    NotWait (eventTmpl A L g t op) := by
  cases hm : eventTmpl A L g t op <;> simp only [NotWait]
  rename_i l q k a s
  have h := tmpl_class hm (k := .wait l q true a s) ⟨true, rfl, rfl⟩
  have hq : waitOp op = true := class_true (class_eq op).wait h (by class_tac)
  cases op <;> simp only [waitOp, V5.Cert.Scan.waitOp, Bool.false_eq_true] at hq
  exact hop _ _ _ _ _ _ rfl

theorem eventTmpl_notCommit
    (hop : ∀ (group : CtaGroup) (base : Nat) (off : Int) (mask : Option Opnd),
      op ≠ .tcCommit group base off mask) :
    NotCommit (eventTmpl A L g t op) := by
  cases hm : eventTmpl A L g t op <;> simp only [NotCommit]
  rename_i k u
  cases k <;> try trivial
  rename_i sp
  have h := tmpl_class hm (k := .tc (.commit sp)) ⟨rfl, rfl⟩
  have hq : commitOp op = true := class_true (class_eq op).commit h (by class_tac)
  cases op <;> simp only [commitOp, Bool.false_eq_true] at hq
  exact hop _ _ _ _ rfl

theorem eventTmpl_notTensor (hop : tensorOp op = false) : NotTensor (eventTmpl A L g t op) := by
  cases hm : eventTmpl A L g t op <;> simp only [NotTensor]
  rename_i a s u
  have h := tmpl_class hm (k := .tensorIssue a s) ⟨rfl, rfl⟩
  have hq : tensorOp op = true := class_true (class_eq op).tensor h (by class_tac)
  rw [hop] at hq
  cases hq

theorem eventTmpl_notRead (hop : readOp op = false) : NotRead (eventTmpl A L g t op) := by
  cases hm : eventTmpl A L g t op <;> simp only [NotRead]
  rename_i a k
  have h := tmpl_class hm (k := .rd a (List.replicate a.size none))
    ⟨_, List.length_replicate, rfl, rfl⟩
  have hq : readOp op = true := class_true (class_eq op).read h (by class_tac)
  rw [hop] at hq
  cases hq

theorem eventTmpl_notMatrix (hop : matrixOp op = false) : NotMatrix (eventTmpl A L g t op) := by
  cases hm : eventTmpl A L g t op <;> simp only [NotMatrix]
  rename_i mo own k
  have h := tmpl_class hm (k := .matrix mo own []) ⟨[], rfl, rfl⟩
  have hq : matrixOp op = true := class_true (class_eq op).matrix h (by class_tac)
  rw [hop] at hq
  cases hq

theorem widen_notMatrix {site : Nat} {m : Tmpl} (h : NotMatrix m) :
    NotMatrix (widenMbarScope A site m) := by
  unfold widenMbarScope
  split
  · cases m <;> first
      | exact h
      | (split <;> trivial)
  · exact h

theorem ofExec_notMatrix {r : Exec Tmpl} (h : PTX.EventFrame.AllOk NotMatrix r) :
    NotMatrix (ofExec r) := by
  cases r with
  | error => trivial
  | ok m => exact h

/-- A kernel without warp matrix instructions has no warp matrix event. -/
theorem no_matrix_of_code {K : Kernel} {mem0 : Mem0} {X : Execution}
    (hX : Consistent L K A mem0 X) (hCode : K.code.all (fun ins => !matrixOp ins.op) = true)
    {i : EvId} {e : Event} (he : X.get i = some e) : isMatrix e = false := by
  obtain ⟨pc, k⟩ := e
  cases k <;> try rfl
  exact absurd ⟨_, _, _, rfl⟩ (no_kind_of_code hX matrixOp
    (fun k => ∃ op own recv, k = .matrix op own recv) (fun _ ⟨_, _, _, h⟩ => by cases h)
    (fun hf ⟨_, _, _, hk⟩ => fires_matrix_op hf hk) hCode he)

end
end PTX.Flow

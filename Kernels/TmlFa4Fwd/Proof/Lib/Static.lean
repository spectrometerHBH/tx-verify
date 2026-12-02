-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Assumptions.WellFormed
public import Kernels.TmlFa4Fwd.Spec
public import Lemmas.Hw.Clc.ClcExecution
public import Lemmas.Exec.Execution.ShapeExecution
public import Lemmas.Kernel.Memory
public import Lemmas.Kernel.ReadValue
public import Lemmas.Exec.Order.GuardSnoc
public import Lemmas.Exec.Order.Order
public import Lemmas.Protocol.Region
public import Lemmas.V5.Cert.StaticSafe
public import Lemmas.V5.Cert.StaticTc
public import Lemmas.V5.Core.Values
public import Lemmas.V5.Domain.LocalMem
public import Lemmas.V5.Domain.Ops
public import Lemmas.V5.Domain.Trace
public import Lemmas.V5.NotEvent
import Std.Tactic.BVDecide.Normalize.Prop
import Tactics.KernelRfl

public section
set_option maxRecDepth 100000

/-! # Consolidated static-scan, event-classification, and read-only lemmas (Flow-free) -/

/-! ## From Obj.lean -/
namespace PTX.Kernels.TmlFa4Fwd.Proof
open PTX

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {L : Launch} {g : Nat}

/-- The shared object at the shared base plus `o` of a lane's CTA. -/
abbrev obj (L : Launch) (g o : Nat) : Loc := ⟨.shared, g / L.block, L.sharedBase + o⟩

theorem obj_off {h o o' : Nat} (hl : obj L g o = obj L h o') :
    h / L.block = g / L.block ∧ o' = o := by
  simp only [obj, Loc.mk.injEq, true_and] at hl
  omega

theorem obj_inj {o o' : Nat} (h : obj L g o = obj L g o') : o = o' :=
  (obj_off h).2.symm

theorem obj_cta {h : Nat} (hc : h / L.block = g / L.block) (o : Nat) : obj L h o = obj L g o := by
  simp only [obj, hc]

end
end PTX.Kernels.TmlFa4Fwd.Proof

/-! ## From MemKind.lean -/
namespace PTX.Kernels.TmlFa4Fwd.Proof
open PTX

/-- The event accesses memory. -/
@[expose] def MemKind : Kind → Prop
  | .rd .. | .wr .. | .nc .. | .rmw .. | .copy .. | .tensorIssue .. | .tensorStore .. => True
  | .tc (.mma ..) => True
  | _ => False

/-- **The footprint is one word of the launch's scheduler inputs or of its page table.** -/
@[expose] def InWord (p : Params) (a : Acc) : Prop :=
  a.size = 4 ∧
    ((∃ i ≤ p.batch, a.loc = globalLoc (p.cuQBase + 4 * i)) ∨
      (∃ i < p.batch, a.loc = globalLoc (p.usedKBase + 4 * i)) ∨
      ∃ i < p.batch, ∃ q < (p.kLength i + 15) / 16,
        a.loc = globalLoc (p.pageTableBase + 4 * (i * p.pageTableStride + q)))

end PTX.Kernels.TmlFa4Fwd.Proof

/-! ## From CtaGroup.lean -/
namespace PTX.Kernels.TmlFa4Fwd.Mma
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain PTX.V5.Cert

/-- A CTA's group of qualifier `one` is the CTA. -/
theorem singleCtaGroup {p : Params} {l : Launch} {m : Mem0} (hp : Pre p l m)
    {g : Nat} (hg : g < l.threads) : l.ctaGroup (g / l.block) .one = some [g / l.block] := by
  have hBlock : 0 < l.block := by rw [hp.block]; decide
  have hCta := (Nat.div_lt_iff_lt_mul hBlock).2 (show g < l.grid * l.block from hg)
  have hOne := hp.cluster.2.2
  have hSize := hp.cluster.1
  rw [Launch.ctaGroup_one]
  simp [Launch.peerCta, Launch.oneDim_rankOfCta hOne, Launch.oneDim_clusterOfCta hOne,
    Launch.oneDim_clusterSizeOf hOne, Launch.oneDim_clusterStart hOne, hSize, Nat.mod_one, hCta]

end PTX.Kernels.TmlFa4Fwd.Mma

/-! ## Combined single-pass static scan over `Decoded.kernel.code` -/
namespace PTX.Kernels.TmlFa4Fwd
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain PTX.V5.Cert PTX.V5.Cert.Scan

private def singleCommitOp : Op → Bool
  | .tcCommit group .. => group == .one
  | _ => true

private def plainTileStore : Op → Bool
  | .cpTensorStore _ _ _ _ _ .tile none => true
  | op => !tensorStoreOp op

private def ctaFence : Op → Bool
  | .fence (.proxy k o addr) => k == .async (some (.shared .cta)) && o.isNone && addr.isNone
  | _ => true

private def localStoreOp : Op → Bool
  | .mem ma =>
    ma.space == some .local && ma.kind == .store &&
      match ma.addr.base with
      | .reg .. => true
      | _ => false
  | _ => false

private def ordinaryCopyOp : Op → Bool
  | .cpAsync _ _ _ _ width _ _ => width == 16
  | _ => false

private def multicastInputOp : Op → Bool
  | .cpTensor _ _ _ _ _ _ _ _ (some _) _ _ => true
  | _ => false

private def allStaticPred (ins : Instr) : Bool :=
  !clcOp ins.op && !matrixOp ins.op && !invalOp ins.op && !clusterOp ins.op &&
  singleCommitOp ins.op && !tensorPrefetchOp ins.op && plainTileStore ins.op &&
  ctaFence ins.op && !PTX.releaseOp ins.op && !atomicOp ins.op &&
  !threadFenceOp ins.op && !Scan.rmwOp ins.op &&
  (!bulkOp ins.op || ordinaryCopyOp ins.op) && !multicastInputOp ins.op &&
  (!writeOp ins.op || !dynamicAccess ins.op || localStoreOp ins.op) &&
  (storeSpace ins.op != some .local) && (storeSpace ins.op != some .const)

private theorem allStaticCode : Decoded.kernel.code.all allStaticPred = true := by
  kernel_rfl

private theorem codeAll_of_static {q : Instr → Bool}
    (hq : ∀ ins, allStaticPred ins = true → q ins = true) :
    Decoded.kernel.code.all q = true := by
  rw [List.all_eq_true]
  intro ins hmem
  exact hq ins (List.all_eq_true.mp allStaticCode ins hmem)

/-! ## From StaticCode.lean -/

/-- The frozen kernel has no cluster launch cancellation instruction. -/
theorem kernel_noClc : Decoded.kernel.code.all (fun ins => !clcOp ins.op) = true :=
  codeAll_of_static fun ins h => by
    simp only [allStaticPred, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1

/-- No cancellation request can be issued by any prefix of the frozen kernel. -/
theorem noClcIssue {A : List Assumption} {l : Launch} {m : Mem0} {X : Execution}
    (hX : Consistent l Decoded.kernel A m X) {i : EvId} {s : Clc.Spec} {targets : List Nat}
    (hi : X.ClcIssue i s targets) : False := by
  obtain ⟨_, he⟩ := hi
  exact no_kind_of_code hX clcOp (fun k => ∃ s t, k = .clcIssue s t)
    (fun _ ⟨_, _, h⟩ => by cases h) (fun hf ⟨_, _, hk⟩ => fires_clcIssue_op hf hk)
    kernel_noClc he ⟨_, _, rfl⟩

/-- A canceled cluster requires a cancellation request in the actual execution. -/
theorem noCanceled {A : List Assumption} {l : Launch} {m : Mem0} {X : Execution}
    (hX : Consistent l Decoded.kernel A m X) {g : Nat} : ¬ ClcCanceled l X g := by
  rintro ⟨_, req, ho⟩
  obtain ⟨i, s, targets, -, hi, -⟩ := ClcOk.canceled_has_issue hX.clc ho
  exact noClcIssue hX hi

/-- All instructions that specify a Tensor Core CTA group use the same group. -/
theorem tcGroupUniform : kernel.TcGroupUniform := by
  unfold Kernel.TcGroupUniform
  kernel_rfl

/-- Only the read-only input assumption marks executions unsafe: those that write an input
byte. -/
theorem noAssumptionUb {l : Launch} {m : Mem0} {X : Execution}
    (hInput : ¬ Assumptions.inputReadOnly.ub l m X) :
    ¬ ∃ a ∈ Assumptions.all, a.ub l m X := by
  rintro ⟨a, ha, hu⟩
  simp only [Assumptions.all, Assumptions.numeric, Assumptions.synchronization, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
  repeat' rcases ha with rfl | ha
  all_goals first
    | exact (show False from hu)
    | exact hInput hu

theorem noClcUnsafe {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}
    (hX : Consistent l kernel A m X) : ¬ ClcUnsafe l X :=
  V5.Cert.noClcUnsafe_of_scan hX kernel_noClc

private theorem noMatrixCode : kernel.code.all (fun ins => !matrixOp ins.op) = true :=
  codeAll_of_static fun ins h => by
    simp only [allStaticPred, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

/-- The frozen kernel has no warp-level matrix events. -/
theorem noMatrixEvent {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}
    (hX : Consistent l kernel A m X) {i : EvId} {e : Event}
    (he : X.get i = some e) : isMatrix e = false := by
  obtain ⟨pc, k⟩ := e
  cases k with
  | matrix op own recv => exact (V5.Cert.noMatrix_of_scan hX noMatrixCode he).elim
  | _ => rfl

/-- The kernel issues CTA-group tensor MMAs and no warp matrix instructions. -/
theorem noMatrixUnsafe {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}
    (hX : Consistent l kernel A m X) : ¬ MatrixUnsafe l A X :=
  not_matrixUnsafe_of_none l (fun _ _ h => noMatrixEvent hX h)

private theorem noMbarInvalCode : kernel.code.all (fun ins => !invalOp ins.op) = true :=
  codeAll_of_static fun ins h => by
    simp only [allStaticPred, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

/-- The kernel keeps each initialized mbarrier for the lifetime of its CTA. -/
theorem noMbarInval {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}
    (hX : Consistent l kernel A m X) {i : EvId} {loc : Loc} (hi : X.MbInval i loc) : False :=
  V5.Cert.noMbarInval_of_scan hX noMbarInvalCode hi

private theorem noClusterCode : kernel.code.all (fun ins => !clusterOp ins.op) = true :=
  codeAll_of_static fun ins h => by
    simp only [allStaticPred, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.2

theorem noClusterEvent {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}
    (hX : Consistent l kernel A m X) {i : EvId} {pc : Nat} {op : ClusterOp}
    (he : X.get i = some ⟨pc, .cluster op⟩) : False :=
  V5.Cert.noClusterEvent_of_scan hX noClusterCode he

/-- An exit record can only fail with a malformed thread and no cluster collective is issued. -/
theorem noClusterFault {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}
    (hX : Consistent l kernel A m X) : ¬ ClusterFault l X :=
  V5.Cert.noClusterFault_of_scan hX noClusterCode

private theorem singleCommitCode : kernel.code.all (fun i => singleCommitOp i.op) = true :=
  codeAll_of_static fun ins h => by
    simp only [allStaticPred, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.1.1.1.1.1.2

/-- The resolved commit uses the frozen single-CTA qualifier. -/
theorem singleCommitResolved {A : List Assumption} {l : Launch} {m : Mem0}
    {X : Execution} (hX : Consistent l kernel A m X) {i : EvId} {s : TcCommit.Spec}
    (hi : X.Commit i s) :
    s.group = .one ∧ TcCommit.resolve l s.group (i.1 / l.block) s.mbar s.mask = some s := by
  obtain ⟨pc, he⟩ := hi
  rcases get_source hX he with ⟨_, hf⟩ | ⟨t, ins, _, _, hCode, hf⟩
  · cases hf
  have hcls := fires_eventClass hf
  have hSingle := List.all_eq_true.mp singleCommitCode ins (List.mem_of_getElem? hCode)
  cases hOp : ins.op <;> simp only [hOp, opEventClass] at hcls <;>
    (try split at hcls) <;> simp only [EventInClass] at hcls <;> try contradiction
  case tcCommit group base off mask =>
    simp only [hOp, singleCommitOp, beq_iff_eq] at hSingle
    rw [hOp, hSingle] at hf
    simp only [eventTmpl, tcCommitTmpl, ofExec, bind, Except.bind, pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw] at hf
    by_cases hlt : i.1 < l.threads
    · simp only [hlt, ↓reduceIte] at hf
      cases hbar : mbarClusterLoc l i.1 t base off with
      | error _ => simp [hbar, Fires] at hf
      | ok bar =>
        simp only [hbar] at hf
        cases mask with
        | none =>
          simp only at hf
          cases hres : TcCommit.resolve l .one (i.1 / l.block) bar
              (BitVec.ofNat 16 (2 ^ l.rankOfCta bar.cta)) with
          | none => simp [hres, Fires] at hf
          | some s' =>
            simp only [hres, Fires] at hf
            obtain ⟨h1, -⟩ := hf
            have hEq : s = s' := by injection h1 with _ hk; injection hk with htk; injection htk
            subst hEq
            unfold TcCommit.resolve at hres
            split at hres
            · cases hres; exact ⟨rfl, ite_eq_left ‹_›⟩
            · cases hres
        | some mk =>
          cases hmk : readBits l i.1 t 16 mk with
          | error _ => simp [hmk, Fires] at hf
          | ok bits =>
            simp only [hmk] at hf
            cases hres : TcCommit.resolve l .one (i.1 / l.block) bar
                (BitVec.ofNat 16 bits.toNat) with
            | none => rw [hres] at hf; simp [Fires] at hf
            | some s' =>
              rw [hres] at hf; simp only [Fires] at hf
              obtain ⟨h1, -⟩ := hf
              have hEq : s = s' := by injection h1 with _ hk; injection hk with htk; injection htk
              subst hEq
              unfold TcCommit.resolve at hres
              split at hres
              · cases hres; exact ⟨rfl, ite_eq_left ‹_›⟩
              · cases hres
    · simp [hlt, Fires] at hf

/-- A Tensor Core commit resolves to the issuing CTA, which belongs to its own one-CTA group. -/
theorem noTcCommitUnsafe {p : Params} {l : Launch} {m : Mem0} {A : List Assumption}
    {X : Execution} (hp : Pre p l m) (hX : Consistent l kernel A m X) :
    ¬ TcCommitUnsafe l X := by
  rintro ⟨i, s, hi, hBad⟩
  obtain ⟨pc, he⟩ := hi
  have hg := PTX.Proof.event_thread_lt hX he
  have hCTA : i.1 / l.block < l.grid := by
    rw [Launch.threads, hp.block] at hg
    rw [hp.block]
    omega
  obtain ⟨hGroup, hResolve⟩ := singleCommitResolved hX ⟨pc, he⟩
  apply hBad
  refine ⟨hg, hResolve, ?_⟩
  rw [hGroup, Launch.ctaGroup_ne_none_iff l _ .one hCTA]
  · rw [Launch.oneDim_rankOfCta hp.cluster.2.2, Launch.oneDim_clusterSizeOf hp.cluster.2.2,
      hp.cluster.1]
    simp [CtaGroup.size, Nat.mod_one]
  · intro r hr
    rw [Launch.oneDim_clusterSizeOf hp.cluster.2.2, hp.cluster.1] at hr
    rw [Launch.oneDim_clusterStart hp.cluster.2.2, Launch.oneDim_clusterOfCta hp.cluster.2.2,
      hp.cluster.1]
    simpa only [Nat.div_one, Nat.mul_one, Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hr),
      Nat.add_zero] using hCTA

end PTX.Kernels.TmlFa4Fwd

/-! ## From StoreForm.lean -/
namespace PTX.Kernels.TmlFa4Fwd.Proof
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain PTX.V5.Cert

private theorem noTensorPrefetchCode :
    kernel.code.all (fun i => !tensorPrefetchOp i.op) = true :=
  codeAll_of_static fun ins h => by
    simp only [allStaticPred, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.2

/-- The startup prefetches are of map descriptors; no tensor element prefetch is issued. -/
theorem noTensorPrefetch {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}
    (hX : Consistent l kernel A m X) {i : EvId} {address : Nat} {s : TensorPrefetch.Spec}
    (hi : X.TensorPrefetchIssue i address s) : False :=
  V5.Cert.noTensorPrefetch_of_scan hX noTensorPrefetchCode hi

private theorem plainTileStoreCode : kernel.code.all (fun i => plainTileStore i.op) = true :=
  codeAll_of_static fun ins h => by
    simp only [allStaticPred, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.2

/-- Every issued output store resolves to a valid tile write without a reduction. -/
theorem actualTensorStoreForm {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}
    (hX : Consistent l kernel A m X) {i : EvId} {addr : Nat} {s : TensorStore.Spec}
    (hi : X.TensorStoreIssue i addr s) :
    TensorStore.Valid (i.1 / l.block) s ∧ s.rows = none ∧ s.reduce = none := by
  obtain ⟨_, he⟩ := hi
  rcases get_source hX he with ⟨_, hf⟩ | ⟨_, ins, _, _, hCode, hf⟩
  · cases hf
  have hop := fires_tensorStore_op hf rfl
  have hs := List.all_eq_true.mp plainTileStoreCode ins (List.mem_of_getElem? hCode)
  cases hIns : ins.op <;> simp only [hIns, Domain.tensorStoreOp, Bool.false_eq_true] at hop
  case cpTensorStore map cs r off policy mode reduce =>
    cases mode <;> cases reduce <;> simp [hIns, plainTileStore, tensorStoreOp] at hs
    rw [hIns] at hf
    exact fires_cpTensorStore_form hf addr s rfl

end PTX.Kernels.TmlFa4Fwd.Proof

/-! ## From ProxyFence.lean -/
namespace PTX.Kernels.TmlFa4Fwd.Proof
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain PTX.V5.Cert

noncomputable section
set_option maxRecDepth 100000

variable {L : Launch} {m : Mem0} {X : Execution}

private theorem ctaFence_code : kernel.code.all (fun i => ctaFence i.op) = true :=
  codeAll_of_static fun ins h => by
    simp only [allStaticPred, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.2

/-- Every proxy fence is `fence.proxy.async.shared::cta`. -/
theorem proxy_fence (hX : Consistent L kernel Assumptions.all m X) {i : EvId} {pc : Nat}
    {f : ProxyFence} {sc : Option MbarScope} (he : X.get i = some ⟨pc, .fenceProxy f sc⟩) :
    f = .async (some (.shared .cta)) ∧ sc = none := by
  rcases get_source hX he with ⟨_, hf⟩ | ⟨_, ins, _, _, hCode, hf⟩
  · cases hf
  have hcls := fires_eventClass hf
  have hu := List.all_eq_true.mp ctaFence_code ins (List.mem_of_getElem? hCode)
  cases hOp : ins.op <;> simp only [hOp, opEventClass] at hcls <;>
    (try split at hcls) <;> simp only [EventInClass] at hcls <;> try contradiction
  rename_i fi kk o addr hfi
  rw [hfi] at hOp
  simp only [hOp, ctaFence, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hu
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hu
  rw [hOp] at hf
  have hE : ∀ A L g t, eventTmpl A L g t
      (.fence (.proxy (.async (some (.shared .cta))) none none)) =
      .fenceProxy (.async (some (.shared .cta))) none (next t) := fun _ _ _ _ => rfl
  rw [hE] at hf
  simp only [Fires] at hf
  have := congrArg Event.kind hf.1
  simp only [Kind.fenceProxy.injEq] at this
  exact this

end
end PTX.Kernels.TmlFa4Fwd.Proof

/-! ## From InputRead.lean -/
namespace PTX.Kernels.TmlFa4Fwd.Epilogue
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain PTX.V5.Cert

/-- Each actual scalar read of this cumulative query offset returns its launch bytes. -/
@[expose] def CuQWordReadsFromLaunch (p : Params) (X : Execution) (index : Nat) : Prop :=
  ∀ i bs, X.Reads i {loc := globalLoc (p.cuQBase + 4 * index), size := 4} bs →
    bs = (b32 (p.qOffset index)).toBytes.map some

/-- Byte agreement at ordinary reads of in-range cumulative query offsets. -/
@[expose] def CuQReadsFromLaunch (p : Params) (X : Execution) : Prop :=
  ∀ index ≤ p.batch, CuQWordReadsFromLaunch p X index

end PTX.Kernels.TmlFa4Fwd.Epilogue

namespace PTX.Kernels.TmlFa4Fwd
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain PTX.V5.Cert

noncomputable section

/-- Instructions that may read global memory: a load that names global memory or no space. -/
@[expose] def nonSharedReadOp (op : Op) : Bool :=
  match op with
  | .mem ma => (ma.kind == .load) && (ma.space == some .global || ma.space == none)
  | _ => false

@[expose] def loadSpace : Op → Option StateSpace
  | .mem ma => if ma.kind == .load then ma.space else none
  | _ => none

/-- **The reads of the program that may read global memory are at the sites.** -/
theorem kernel_nonShared_reads :
    OpPcsFast kernel.code nonSharedReadOp Assumptions.inputReadSites = true := by
  kernel_rfl

/-- **Each site is a load of global memory.** -/
theorem kernel_sites_global : Assumptions.inputReadSites.all (fun pc =>
    (kernel.code[pc]?).any fun ins => loadSpace ins.op == some .global) = true := by
  kernel_rfl

theorem inputReadOnly_mem : Assumptions.inputReadOnly ∈ Assumptions.all := by
  simp [Assumptions.all]

private theorem loadTmpl_space {A : List Assumption} {l : Launch} {g : Nat} {t : TState}
    {sp : Space} {nc : Bool} {w : Nat} {ds : List Nat} {base : Nat} {off : Int}
    {a : Acc} {k : List (Option Byte) → TState}
    (h : loadTmpl A l g t sp nc w ds base off = .read a k) : a.loc.space = sp := by
  unfold loadTmpl at h
  simp only [bind, Except.bind] at h
  cases h2 : effAddr l g t sp base off with
  | error _ => simp [h2] at h
  | ok loc =>
    simp only [h2] at h
    cases ha : elemAcc loc (w / 8) ds.length t.sub with
    | error _ => simp [ha] at h
    | ok a' =>
      simp only [ha] at h
      split at h
      · split at h <;> cases h
      · simp only [Tmpl.read.injEq] at h; obtain ⟨rfl, -⟩ := h
        unfold elemAcc at ha
        split at ha
        · cases ha
        · simp only [pure, Except.pure, Except.ok.injEq] at ha
          rw [← ha]; simpa [Loc.at] using effAddr_space h2

private theorem acquireLoadTmpl_space {A : List Assumption} {l : Launch} {g : Nat} {t : TState}
    {sc : MbarScope} {sp : Space} {w d base : Nat} {off : Int}
    {a : Acc} {k : List (Option Byte) → TState}
    (h : acquireLoadTmpl A l g t sc sp w d base off = .read a k) : a.loc.space = sp := by
  unfold acquireLoadTmpl at h
  cases h0 : loadTmpl A l g t sp false w [d] base off with
  | read a0 k0 =>
    simp only [h0, Tmpl.read.injEq] at h
    obtain ⟨rfl, -⟩ := h
    have := loadTmpl_space h0
    simpa using this
  | _ => simp [h0] at h

private theorem sharedEffAddr_space {l : Launch} {g : Nat} {t : TState} {cl : Bool}
    {base : Nat} {off : Int} {loc : Loc} (h : sharedEffAddr l g t cl base off = .ok loc) :
    loc.space = .shared := by
  unfold sharedEffAddr at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases hr : readReg t base with
  | error _ => simp [hr] at h
  | ok v =>
    simp only [hr] at h
    cases v with
    | ptr w gen tgt o =>
      cases tgt with
      | shared issuer cta =>
        simp only at h
        cases hrs : readSharedAddress l g t w false cl (.reg base) with
        | error _ => simp [hrs] at h
        | ok v0 =>
          simp only [hrs, Except.ok.injEq] at h
          rw [← h]
          unfold readSharedAddress readValue at hrs
          simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw] at hrs
          split at hrs
          · rw [hr] at hrs; simp only at hrs
            split at hrs
            · split at hrs
              · split at hrs
                · split at hrs
                  · split at hrs
                    · simp only [Except.ok.injEq] at hrs; rw [← hrs]
                    · cases hrs
                  · cases hrs
                · cases hrs
              · cases hrs
            · cases hrs
          · cases hrs
      | _ =>
        cases hrb : readBits l g t 32 (.reg base) with
        | error _ => simp [hrb] at h
        | ok _ => simp only [hrb, Except.ok.injEq] at h; rw [← h]
    | _ =>
      cases hrb : readBits l g t 32 (.reg base) with
      | error _ => simp [hrb] at h
      | ok _ => simp only [hrb, Except.ok.injEq] at h; rw [← h]

private theorem accessLoc_space_ne_global {l : Launch} {g : Nat} {t : TState} {ma : MemAccess}
    {loc : Loc} (h : accessLoc l g t ma = .ok loc)
    (hsp : ma.space ≠ some .global ∧ ma.space ≠ none) : loc.space ≠ .global := by
  unfold accessLoc at h
  cases hms : ma.space with
  | none => exact absurd hms hsp.2
  | some sp =>
    cases sp with
    | global => exact absurd hms hsp.1
    | shared win =>
      cases hb : ma.addr.base with
      | sharedSym o => simp only [hms, hb, pure, Except.pure, Except.ok.injEq] at h; rw [← h]; simp
      | reg r w =>
        simp only [hms, hb, bind, Except.bind, pure, Except.pure, throw, throwThe,
          MonadExceptOf.throw] at h
        cases hr : readReg t r with
        | error _ => simp [hr] at h
        | ok v =>
          simp only [hr] at h
          cases v with
          | ptr _ _ tgt _ =>
            cases tgt with
            | shared _ _ => rw [sharedEffAddr_space h]; simp
            | _ =>
              cases hrb : readBits l g t w (.reg r) with
              | error _ => simp [hrb] at h
              | ok x =>
                simp only [hrb] at h
                split at h
                · simp only [Except.ok.injEq] at h; rw [← h]; simp
                · cases h
          | _ =>
            cases hrb : readBits l g t w (.reg r) with
            | error _ => simp [hrb] at h
            | ok x =>
              simp only [hrb] at h
              split at h
              · simp only [Except.ok.injEq] at h; rw [← h]; simp
              · cases h
      | _ => simp [hms, hb, throw, throwThe, MonadExceptOf.throw] at h
    | «local» =>
      cases hb : ma.addr.base with
      | imm x | localSym x =>
        simp only [hms, hb] at h
        unfold absLoc at h; split at h
        · simp only [pure, Except.pure, Except.ok.injEq] at h; rw [← h]; simp
        · cases h
      | reg r w =>
        simp only [hms, hb, bind, Except.bind, pure, Except.pure] at h
        cases hrb : readBits l g t w (.reg r) with
        | error _ => simp [hrb] at h
        | ok x => simp only [hrb, Except.ok.injEq] at h; rw [← h]; simp
      | _ => simp [hms, hb, throw, throwThe, MonadExceptOf.throw] at h
    | const =>
      cases hb : ma.addr.base with
      | imm x | constSym x =>
        simp only [hms, hb] at h
        unfold absLoc at h; split at h
        · simp only [pure, Except.pure, Except.ok.injEq] at h; rw [← h]; simp
        · cases h
      | reg r w =>
        simp only [hms, hb, bind, Except.bind, pure, Except.pure] at h
        cases hrb : readBits l g t w (.reg r) with
        | error _ => simp [hrb] at h
        | ok x => simp only [hrb, Except.ok.injEq] at h; rw [← h]; simp
      | _ => simp [hms, hb, throw, throwThe, MonadExceptOf.throw] at h
    | param | paramFunc =>
      cases hb : ma.addr.base <;> simp [hms, hb, throw, throwThe, MonadExceptOf.throw] at h

private theorem accessTmpl_space {A : List Assumption} {l : Launch} {g : Nat} {t : TState}
    {ma : MemAccess} {a : Acc} {k : List (Option Byte) → TState}
    (hkind : ma.kind = .load)
    (h : accessTmpl A l g t ma = .read a k) (hsp : a.loc.space = .global) :
    ma.space = some .global ∨ ma.space = none := by
  by_contra hne
  have hne' : ma.space ≠ some .global ∧ ma.space ≠ none := not_or.mp hne
  unfold accessTmpl at h
  rw [hkind] at h
  simp only at h
  cases h1 : accessAcc l g t ma with
  | error _ => simp [h1] at h
  | ok a' =>
    simp only [h1] at h
    split at h
    · split at h <;> cases h
    · simp only [Tmpl.read.injEq] at h
      obtain ⟨rfl, -⟩ := h
      unfold accessAcc at h1
      simp only [bind, Except.bind] at h1
      cases hloc : accessLoc l g t ma with
      | error _ => simp [hloc] at h1
      | ok loc =>
        simp only [hloc, elemAcc, pure, Except.pure, Functor.map, Except.map,
          throw, throwThe, MonadExceptOf.throw] at h1
        split at h1
        · cases h1
        · split at h1
          · split at h1
            · cases h1
            · rename_i v hv
              cases h1
              split at hv
              · cases hv
              · cases hv
                exact accessLoc_space_ne_global hloc hne' (by
                  cases hs : ma.sem <;>
                    simp only [hs, MemAccess.semAcc, Loc.at] at hsp <;> exact hsp)
          · cases h1

/-- A read of global memory is fired at a site. -/
theorem fired_global_site {A : List Assumption} {l : Launch} {g : Nat} {t : TState} {pc : Nat}
    {ins : Instr} {e : Event} {o : Option TState} {a : Acc} {bs : List (Option Byte)}
    (hc : kernel.code[pc]? = some ins) (hf : Fires pc (eventTmpl A l g t ins.op) e o)
    (hk : e.kind = .rd a bs) (hsp : a.loc.space = .global) :
    Assumptions.inputReadSites.contains pc = true := by
  have hcls := fires_eventClass hf
  rw [hk] at hcls
  have hnm := List.all_eq_true.mp noMatrixCode ins (List.mem_of_getElem? hc)
  cases hOp : ins.op with
  | mem ma =>
    cases hkind : ma.kind <;> simp [hOp, hkind, opEventClass, EventInClass] at hcls
    obtain ⟨epc, ek⟩ := e; simp only at hk; subst hk
    obtain ⟨k, hm⟩ := fires_read_tmpl hf
    rw [hOp] at hm
    simp only [eventTmpl, memTmpl, hkind] at hm
    have hns : ma.space = some .global ∨ ma.space = none := by
      split at hm
      · rename_i sp base w hrule hloc _
        split at hm
        · have hs := acquireLoadTmpl_space hm
          rw [hsp] at hs; subst hs
          unfold MemAccess.locSpace? at hloc
          split at hloc
          · split at hloc <;> try cases hloc
            exact .inl ‹_›
          · cases hloc
        · have hs := loadTmpl_space hm
          rw [hsp] at hs; subst hs
          unfold MemAccess.locSpace? at hloc
          split at hloc
          · split at hloc <;> try cases hloc
            exact .inl ‹_›
          · cases hloc
        · contradiction
        · contradiction
        · exact accessTmpl_space hkind hm hsp
      · unfold atomTmpl at hm; dsimp only at hm; repeat' (first | split at hm | cases hm)
      · split at hm
        · exact accessTmpl_space hkind hm hsp
        · cases hm
    have hm' := OpPcsFast.mem kernel_nonShared_reads hc (by
      rw [hOp]; rcases hns with h | h <;> simp [nonSharedReadOp, hkind, h])
    simpa using hm'
  | matrix _ => simp [hOp, matrixOp] at hnm
  | fence f => cases f <;> simp [hOp, opEventClass, EventInClass] at hcls
  | warp w =>
    cases hw : w.kind with
    | vote vm _ => cases vm <;> simp [hOp, hw, opEventClass, EventInClass] at hcls
    | _ => simp [hOp, hw, opEventClass, EventInClass] at hcls
  | _ => simp [hOp, opEventClass, EventInClass] at hcls

/-- **A read event of global memory is at a site.** -/
theorem read_site_global {A : List Assumption} {l : Launch} {m : Mem0} {X : Execution}
    (hX : Consistent l kernel A m X) {e : EvId} {pc : Nat} {a : Acc}
    {bs : List (Option Byte)} (he : X.get e = some ⟨pc, .rd a bs⟩)
    (hsp : a.loc.space = .global) : Assumptions.inputReadSites.contains pc = true := by
  rcases get_source hX he with ⟨f, hf⟩ | ⟨t, ins, o, -, hc, hfi⟩
  · cases hf
  · exact fired_global_site hc hfi rfl hsp

/-- An input byte of the launch's parameters is an input byte of the launch. -/
theorem Pre.inputByte {p : Params} {l : Launch} {m : Mem0} (hp : Pre p l m)
    {r : Region} (hr : r ∈ p.inputRegions) {loc : Loc} (hl : r.Contains loc) :
    Assumptions.InputByte l m loc :=
  ⟨p, hp, r, hr, hl⟩

/-- **Every read of an input byte returns its launch byte**, by `Assumptions.inputReadOnly`. -/
theorem inputReadValue {p : Params} {l : Launch} {m : Mem0} {X : Execution}
    (hp : Pre p l m) (hX : Consistent l kernel Assumptions.all m X)
    {i : EvId} {a : Acc} {bs : List (Option Byte)} (hRead : X.Reads i a bs)
    {v : Value} (hSize : a.size = v.bytes)
    (hIn : ∀ k < a.size, ∃ r ∈ p.inputRegions, r.Contains (a.loc.at k))
    (hLaunch : ∀ k < a.size, m (a.loc.at k) = some (some (v.byteAt k))) :
    bs = v.toBytes.map some := by
  obtain ⟨pc, he⟩ := hRead
  have hLen := hX.read_length (e := .thread i) (.inl ⟨pc, he⟩)
  apply List.ext_getElem?
  intro k
  by_cases hk : k < a.size
  · obtain ⟨r, hr, hc⟩ := hIn k hk
    have hsp : a.loc.space = .global := hc.1
    have hs := read_site_global hX he hsp
    rw [hX.asm _ inputReadOnly_mem i pc a bs he hs k hk (hp.inputByte hr hc) _ (hLaunch k hk)]
    simp [Value.toBytes, ← hSize, hk]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp [Value.toBytes]; omega)]

/-- Each in-range cumulative query word is an input word. -/
theorem cuQ_input {p : Params} {index : Nat} (hi : index ≤ p.batch) :
    ∀ k < 4, ∃ r ∈ p.inputRegions, r.Contains ((globalLoc (p.cuQBase + 4 * index)).at k) := by
  intro k hk
  refine ⟨⟨p.cuQBase, 4 * (p.batch + 1)⟩, by simp [Params.inputRegions], ?_⟩
  simp only [Region.Contains, globalLoc, Loc.at, true_and]
  omega

/-- **Every read of an in-range `cu_seqlens_q` word returns its launch word.** -/
theorem cuQWordReads {p : Params} {l : Launch} {m : Mem0} {X : Execution}
    (hp : Pre p l m) (hX : Consistent l kernel Assumptions.all m X) {index : Nat}
    (hi : index ≤ p.batch) : Epilogue.CuQWordReadsFromLaunch p X index :=
  fun _ _ hRead => inputReadValue hp hX hRead rfl (cuQ_input hi) (hp.cuQ index hi)

theorem cuQReadsFromLaunch {p : Params} {l : Launch} {m : Mem0} {X : Execution}
    (hp : Pre p l m) (hX : Consistent l kernel Assumptions.all m X) :
    Epilogue.CuQReadsFromLaunch p X :=
  fun _ hi => cuQWordReads hp hX hi

end
end PTX.Kernels.TmlFa4Fwd

/-! ## Canonical poll spins (O(N) scan) -/
namespace PTX.Kernels.TmlFa4Fwd.Proof
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain PTX.V5.Cert

private def mbarWaitPcs : List Nat :=
  [517, 679, 704, 730, 756, 782, 960, 1146, 1175, 1206, 1361, 1430, 1611, 1866, 1877, 1888,
   1893, 2141, 2145, 2210, 2294, 2297, 2335, 2352, 2419, 2450, 2545, 2548, 2586, 2595, 2626,
   2958, 2972, 3420, 3425, 3498, 4874, 5109, 5181, 6558, 6676, 7463, 7738, 8473, 8476, 8769,
   8772, 9201]

private def isMbarPoll : Op → Bool
  | .mbarWait .. => true
  | _ => false

private theorem checkedPollSites :
    OpPcsFast kernel.code isMbarPoll mbarWaitPcs = true := by
  kernel_rfl

private def protectedPollPcs : List Nat :=
  mbarWaitPcs.flatMap (fun pc => [pc + 1, pc + 2])

private def avoidsPollInterior (op : Op) : Bool :=
  match op with
  | .bra tgt _ => !protectedPollPcs.contains tgt
  | .brx .. => false
  | _ => true

private theorem protectedPollPcs_checked :
    kernel.code.all (fun i => avoidsPollInterior i.op) = true := by
  kernel_rfl

private theorem protectedPollPcs_notTargeted {pc : Nat} (hp : pc ∈ protectedPollPcs) :
    kernel.targeted pc = false := by
  unfold Kernel.targeted
  apply List.any_eq_false.mpr
  intro ins hi
  have h := List.all_eq_true.mp protectedPollPcs_checked ins hi
  cases ho : ins.op with
  | bra target uni =>
    simp only [avoidsPollInterior, ho] at h
    by_cases he : target = pc
    · subst target
      have hNot : pc ∉ protectedPollPcs := by simpa using h
      exact (hNot hp).elim
    · simpa [ho, beq_iff_eq] using he
  | brx ra targets uni => simp [avoidsPollInterior, ho] at h
  | _ => simp

private def rawPollExit (pc : Nat) : Option Nat :=
  match kernel.pollDst pc, kernel.code[pc + 1]?, kernel.code[pc + 2]? with
  | some p, some ⟨some (q, false), .bra ex _⟩, some ⟨none, .bra back _⟩ =>
    if q == p && back == pc && (ex < pc || pc + 2 < ex) then some ex else none
  | some p, some ⟨some (q, true), .bra back _⟩, _ =>
    if q == p && back == pc then some (pc + 2) else none
  | _, _, _ => none

private theorem rawPollExit_eq {pc : Nat} (hp : pc ∈ mbarWaitPcs) :
    rawPollExit pc = kernel.spinExit? pc := by
  have h1 := protectedPollPcs_notTargeted
    (show pc + 1 ∈ protectedPollPcs from List.mem_flatMap.mpr ⟨pc, hp, by simp⟩)
  have h2 := protectedPollPcs_notTargeted
    (show pc + 2 ∈ protectedPollPcs from List.mem_flatMap.mpr ⟨pc, hp, by simp⟩)
  unfold rawPollExit Kernel.spinExit?
  split <;> simp_all [Bool.and_assoc]

private def canonicalPoll (pc : Nat) : Bool :=
  (rawPollExit pc).isSome && (kernel.pollDst pc).any (fun p => decide (9500 ≤ p))

private def pollGroup (i : Nat) : List Nat := (mbarWaitPcs.drop (8 * i)).take 8

private theorem checkedPollGroup0 : (pollGroup 0).all canonicalPoll = true := by kernel_rfl
private theorem checkedPollGroup1 : (pollGroup 1).all canonicalPoll = true := by kernel_rfl
private theorem checkedPollGroup2 : (pollGroup 2).all canonicalPoll = true := by kernel_rfl
private theorem checkedPollGroup3 : (pollGroup 3).all canonicalPoll = true := by kernel_rfl
private theorem checkedPollGroup4 : (pollGroup 4).all canonicalPoll = true := by kernel_rfl
private theorem checkedPollGroup5 : (pollGroup 5).all canonicalPoll = true := by kernel_rfl

private theorem checkedPollShapes : mbarWaitPcs.all canonicalPoll = true := by
  have h : mbarWaitPcs =
      pollGroup 0 ++ pollGroup 1 ++ pollGroup 2 ++ pollGroup 3 ++ pollGroup 4 ++ pollGroup 5 := by
    decide +kernel
  rw [h]
  simp only [List.all_append, checkedPollGroup0, checkedPollGroup1, checkedPollGroup2,
    checkedPollGroup3, checkedPollGroup4, checkedPollGroup5, Bool.and_self]

private def pollPredicates : List Nat :=
  [9606, 9607, 9608, 9609, 9610, 9611, 9612, 9613, 9614, 9615, 9616, 9617, 9618, 9619, 9620,
    9621, 9622, 9634, 9635, 9652, 9669, 9670, 9680, 9681, 9698, 9708, 9725, 9726, 9736,
    9737, 9747, 9748, 9749, 9750, 9751, 9752, 9753, 9754, 9755, 9820, 9821, 9886, 9887,
    9888, 9889, 9890, 9891, 9892]

private theorem pollPredicates_eq : mbarWaitPcs.filterMap kernel.pollDst = pollPredicates := by
  kernel_rfl

private def instrInputs (ins : Instr) : Option (List Nat) :=
  ins.op.readRegs.map (fun regs => (ins.guard.toList.map Prod.fst) ++ regs)

private def checkedPollRead (p i : Nat) : Bool :=
  if 9500 ≤ p ∧ pollPredicates.contains p then
    decide (1 ≤ i) && mbarWaitPcs.contains (i - 1) && kernel.pollDst (i - 1) == some p
  else true

private def checkedPollInputs (pair : Instr × Nat) : Bool :=
  (instrInputs pair.1).any (fun rs => rs.all (checkedPollRead · pair.2))

private theorem allPollInputsChecked : kernel.code.zipIdx.all checkedPollInputs = true := by
  kernel_rfl

private theorem spinPredOfChecked {pc p : Nat} (hs : pc ∈ mbarWaitPcs)
    (hDst : kernel.pollDst pc = some p) (hBound : 9500 ≤ p) : kernel.SpinPred p := by
  have hPred : p ∈ pollPredicates := pollPredicates_eq ▸ List.mem_filterMap.mpr ⟨pc, hs, hDst⟩
  have hContains : pollPredicates.contains p = true := List.contains_iff_mem.mpr hPred
  apply List.all_eq_true.mpr
  rintro ⟨ins, i⟩ hi
  have hAll := List.all_eq_true.mp allPollInputsChecked (ins, i) hi
  cases hr : ins.op.readRegs with
  | none => simp [checkedPollInputs, instrInputs, hr] at hAll
  | some rs =>
    simp only [checkedPollInputs, instrInputs, hr, Option.map_some, Option.any_some] at hAll
    by_cases hUses : ins.readsReg p = true
    · have hMem : p ∈ ins.guard.toList.map Prod.fst ++ rs := by
        simp only [Instr.readsReg, hr, Option.map_some, Option.getD_some,
          Bool.or_eq_true] at hUses
        apply List.mem_append.mpr
        rcases hUses with hG | hR
        · left
          cases hh : ins.guard with
          | none => simp [hh] at hG
          | some gp =>
            have he : gp.1 = p := by simpa [hh] using hG
            simp [he]
        · exact .inr (List.contains_iff_mem.mp hR)
      have h := List.all_eq_true.mp hAll p hMem
      simp only [checkedPollRead, hBound, hContains, and_self, ↓reduceIte, Bool.and_eq_true] at h
      have hp := List.contains_iff_mem.mp h.1.2
      have hAt := List.all_eq_true.mp checkedPollShapes (i - 1) hp
      simp only [canonicalPoll, Bool.and_eq_true] at hAt
      have hExit : (kernel.spinExit? (i - 1)).isSome = true := by
        rw [← rawPollExit_eq hp]
        exact hAt.1
      simp only [hUses, Bool.not_true, Bool.false_or, Bool.and_eq_true]
      exact ⟨⟨h.1.1, hExit⟩, h.2⟩
    · simp [show ins.readsReg p = false by simpa using hUses]

private theorem actualMbarPollSite {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}
    (hX : Consistent l kernel A m X) {i : EvId} {pc phase : Nat} {mb : Loc}
    {ok acq : Bool} {scope : MbarScope}
    (he : X.get i = some ⟨pc, .wait mb phase ok acq scope⟩) :
    pc ∈ mbarWaitPcs := by
  rcases get_source hX he with ⟨_, hi⟩ | ⟨_, ins, _, _, hc, hf⟩
  · cases hi
  have hs : isMbarPoll ins.op = true := by
    have hcls := fires_eventClass hf
    cases ho : ins.op <;> simp only [ho, opEventClass] at hcls <;>
      (try split at hcls) <;> simp only [EventInClass] at hcls <;> try contradiction
    rfl
  exact OpPcsFast.mem checkedPollSites hc hs

theorem poll_canonical {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}
    (hX : Consistent l kernel A m X) {i : EvId} {pc phase : Nat} {mb : Loc}
    {ok acq : Bool} {scope : MbarScope}
    (he : X.get i = some ⟨pc, .wait mb phase ok acq scope⟩) :
    ∃ next, kernel.CanonicalSpin pc next := by
  have hSite := actualMbarPollSite hX he
  have hShape := List.all_eq_true.mp checkedPollShapes pc hSite
  simp only [canonicalPoll, Bool.and_eq_true] at hShape
  obtain ⟨ex, hEx⟩ := Option.isSome_iff_exists.mp hShape.1
  cases hp : kernel.pollDst pc with
  | none => simp [hp] at hShape
  | some p =>
    exact ⟨ex, (rawPollExit_eq hSite).symm.trans hEx, p, hp,
      spinPredOfChecked hSite hp (by simpa [hp] using hShape.2)⟩

end PTX.Kernels.TmlFa4Fwd.Proof

/-! ## From Guarded.lean -/
namespace PTX.Kernels.TmlFa4Fwd.Proof
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain PTX.V5.Cert

variable {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}

private theorem noReleaseCode : kernel.code.all (fun ins => !PTX.releaseOp ins.op) = true :=
  codeAll_of_static fun ins h => by
    simp only [allStaticPred, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.2

theorem noReleasingStore (hX : Consistent l kernel A m X) {i : EvId} {pc : Nat} {a : Acc}
    {bs : List Byte} (he : X.get i = some ⟨pc, .wr a bs⟩) : a.release = false :=
  V5.Cert.noReleasingStore_of_scan hX noReleaseCode he

private theorem noAtomicCode : kernel.code.all (fun ins => !atomicOp ins.op) = true :=
  codeAll_of_static fun ins h => by
    simp only [allStaticPred, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.2

theorem noAtomicEvent (hX : Consistent l kernel A m X) {i : EvId} {pc : Nat} {a : Acc}
    {old : List (Option Byte)} {new : Option (List Byte)} (he : X.get i = some ⟨pc, .rmw a old new⟩)
    : False :=
  V5.Cert.noAtomicEvent_of_scan hX noAtomicCode he

private theorem noThreadFenceCode :
    kernel.code.all (fun ins => !threadFenceOp ins.op) = true :=
  codeAll_of_static fun ins h => by
    simp only [allStaticPred, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.2

theorem noThreadFence (hX : Consistent l kernel A m X) {i : EvId} {s : FenceSem} {scope : MbarScope}
    : ¬ X.ThreadFence i s scope :=
  V5.Cert.noThreadFence_of_scan hX noThreadFenceCode

/-- Canonical polls and the absence of ordinary release or thread-fence events reduce
guarded synchronization to history prefixes ending in successful polls. -/
theorem guardedOfNoFaultBeforeSuccess (hX : Consistent l kernel A m X)
    (hf : ∀ mb (i j : Nat) (r w : MBarrier.Record AsyncCopy.Ref),
      (X.objects mb)[i]? = some r → (X.objects mb)[j]? = some w →
      w.reply.waited = some true → i ≤ j → r.fault = none) : SyncGuarded l kernel X where
  spin _ _ _ _ _ _ he := poll_canonical hX he
  noMemSync i j := ⟨noSynchronizesWith_of (fun _ _ _ _ he => noReleasingStore hX he)
    (fun _ _ _ _ _ he => (noAtomicEvent hX he).elim) i j,
    not_fenceSync_of_noFence (fun _ _ _ => noThreadFence hX) i j⟩
  noFault := hf

/-- Fault-free object histories suffice for guarded synchronization. -/
theorem guardedOfNoObjectFault (hX : Consistent l kernel A m X)
    (hf : ∀ mb r, r ∈ X.objects mb → r.fault = none) : SyncGuarded l kernel X :=
  V5.Cert.guarded_of_scans hX noReleaseCode noAtomicCode noThreadFenceCode
    (fun _ _ _ _ _ _ he => poll_canonical hX he) hf

theorem guardedOfTmaSafe (hX : Consistent l kernel A m X) (hSafe : ¬ TmaUnsafe l m X)
    : SyncGuarded l kernel X := by
  apply guardedOfNoObjectFault hX
  intro mb r hr
  cases hf : r.fault with
  | none => rfl
  | some f => exact (hSafe (.inl ⟨mb, r, hr, by simp [hf]⟩)).elim

end PTX.Kernels.TmlFa4Fwd.Proof

/-! ## From GlobalWrites.lean -/
namespace PTX.Kernels.TmlFa4Fwd.Proof
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain PTX.V5.Cert PTX.V5.Cert.Scan

noncomputable section

/-- No cancellation request can be issued by any prefix of the frozen kernel. -/
private theorem noClcIssue_gw {A : List Assumption} {l : Launch} {m : Mem0} {X : Execution}
    (hX : Consistent l Decoded.kernel A m X) {i : EvId} {s : Clc.Spec} {targets : List Nat}
    (hi : X.ClcIssue i s targets) : False :=
  noClcIssue hX hi

/-- The two scalar global stores are the stage-wise LSE outputs. -/
@[expose] def lseStoreSites : List Nat := [9073, 9082]

/-- The four boxes of each of the two output stages are the only tensor stores. -/
@[expose] def outputStoreSites : List Nat := [2963, 2965, 2967, 2969, 2976, 2977, 2978, 2979]

private def globalStoreOp (op : Op) : Bool :=
  storeSpace op == some .global || (writeOp op && dynamicAccess op && !localStoreOp op)

private theorem localStoreShape {op : Op} (h : localStoreOp op = true) :
    ∃ ma base width, op = .mem ma ∧ ma.space = some .local ∧ ma.kind = .store ∧
      ma.addr.base = .reg base width := by
  cases op <;> simp only [localStoreOp, Bool.false_eq_true] at h
  rename_i ma
  cases hb : ma.addr.base <;> simp [hb] at h
  exact ⟨_, _, _, rfl, h.1, h.2, hb⟩

private theorem globalStoreCode :
    OpPcsFast Decoded.kernel.code globalStoreOp lseStoreSites = true := by
  kernel_rfl

private theorem outputStoreCode :
    OpPcsFast Decoded.kernel.code tensorStoreOp outputStoreSites = true := by
  kernel_rfl

private theorem noAtomCode :
    Decoded.kernel.code.all (fun i => !Scan.rmwOp i.op) = true :=
  codeAll_of_static fun ins h => by
    simp only [allStaticPred, Bool.and_eq_true] at h; exact h.1.1.1.1.1.2

private theorem ordinaryCopyCode :
    Decoded.kernel.code.all (fun i => !bulkOp i.op || ordinaryCopyOp i.op) = true :=
  codeAll_of_static fun ins h => by
    simp only [allStaticPred, Bool.and_eq_true] at h; exact h.1.1.1.1.2

private theorem cpAsyncSourceSize_le {l : Launch} {g width n : Nat} {t : TState}
    {source : CpAsyncSource} (h : cpAsyncSourceSize l g t width source = .ok n) : n ≤ width := by
  cases source with
  | full => cases h; exact Nat.le_refl _
  | ignore p =>
    unfold cpAsyncSourceSize at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · cases h
      split <;> omega
  | size op =>
    unfold cpAsyncSourceSize at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · cases h
        omega
      · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- A whole ordinary async copy has its regular LSU source and no embedded data. -/
structure OrdinaryCopyShape (s : AsyncCopy.Spec) (width : Nat) : Prop where
  srcGlobal : s.src.loc.space = .global
  dstShared : s.dst.loc.space = .shared
  whole : s.writes = .whole
  completion : s.completion = .asyncGroup
  noData : s.data = none
  widthEq : s.dst.size = width
  srcSize : s.src.size ≤ s.dst.size

/-- The model's ordinary asynchronous copy is a whole write to shared memory. -/
private theorem cpAsyncShape {l : Launch} {g pc dst src size : Nat}
    {t : TState} {dstOff srcOff : Int} {source : CpAsyncSource} {policy : Option Opnd}
    {s : AsyncCopy.Spec} {o : Option TState}
    (h : Fires pc (cpAsyncTmpl l g t (.cpAsync dst dstOff src srcOff size source policy))
      ⟨pc, .copy s⟩ o) :
    OrdinaryCopyShape s size ∧ s.dst.loc.cta = g / l.block := by
  unfold cpAsyncTmpl at h
  cases hD : effAddr l g t .shared dst dstOff with
  | error f => simp [hD, bind, Except.bind, ofExec, Fires] at h
  | ok d =>
    cases hS : effAddr l g t .global src srcOff with
    | error f => simp [hD, hS, bind, Except.bind, ofExec, Fires] at h
    | ok a =>
      by_cases hA : 0 < size ∧ d.addr % size = 0 ∧ a.addr % size = 0
      · cases hN : cpAsyncSourceSize l g t size source with
        | error f => simp [hD, hS, hA, hN, bind, Except.bind, ofExec, Fires] at h
        | ok n =>
          cases hP : bulkPolicy l g t policy with
          | error f => simp [hD, hS, hA, hN, hP, bind, Except.bind, ofExec, Fires] at h
          | ok _ =>
            simp [hD, hS, hA, hN, hP, bind, Except.bind, ofExec, Fires, pure, Except.pure] at h
            obtain ⟨rfl, _⟩ := h
            refine ⟨?_, (effAddr_shared hD).2⟩
            exact ⟨effAddr_space hS, effAddr_space hD, rfl, rfl, rfl, rfl, cpAsyncSourceSize_le hN⟩
      · simp [hD, hS, hA, bind, Except.bind, ofExec, Fires, throw, throwThe,
          MonadExceptOf.throw] at h

variable {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}

/-- Every ordinary async copy writes one 16-byte KV vector into its CTA. -/
theorem actualCopyFrame (hX : Consistent l Decoded.kernel A m X) {i : EvId} {s : AsyncCopy.Spec}
    (hCopy : X.Copy i s) : OrdinaryCopyShape s 16 ∧ s.dst.loc.cta = i.1 / l.block := by
  obtain ⟨pc, hEvent⟩ := hCopy
  rcases get_source hX hEvent with ⟨_, hf⟩ | ⟨t, ins, o, _, hc, hf⟩
  · cases hf
  have hIsCopy : bulkOp ins.op = true := by
    have hcls := fires_eventClass hf
    cases ho : ins.op with
    | cpAsync _ _ _ _ _ _ _ | cpBulk _ | asyncStore _ => rfl
    | mem ma => cases hk : ma.kind <;> simp [ho, hk, opEventClass, EventInClass] at hcls
    | fence f => cases f <;> simp [ho, opEventClass, EventInClass] at hcls
    | warp w =>
      cases hw : w.kind with
      | vote vm _ => cases vm <;> simp [ho, hw, opEventClass, EventInClass] at hcls
      | _ => simp [ho, hw, opEventClass, EventInClass] at hcls
    | _ => simp [ho, opEventClass, EventInClass] at hcls
  have ha := List.all_eq_true.mp ordinaryCopyCode ins (List.mem_of_getElem? hc)
  have hOrd : ordinaryCopyOp ins.op = true := by simpa only [hIsCopy, Bool.not_true,
    Bool.false_or] using ha
  cases ho : ins.op <;> simp only [ho, ordinaryCopyOp, Bool.false_eq_true] at hOrd
  rename_i dst doff src soff size source policy
  rw [ho] at hf
  simpa only [beq_iff_eq.mp hOrd] using cpAsyncShape hf

/-- Every ordinary async copy writes a whole 16-byte vector. -/
theorem actualCopyShape (hX : Consistent l Decoded.kernel A m X) {i : EvId} {s : AsyncCopy.Spec}
    (hCopy : X.Copy i s) : OrdinaryCopyShape s 16 :=
  (actualCopyFrame hX hCopy).1

private theorem noMulticastInputCode :
    Decoded.kernel.code.all (fun i => !multicastInputOp i.op) = true :=
  codeAll_of_static fun ins h => by
    simp only [allStaticPred, Bool.and_eq_true] at h; exact h.1.1.1.2

private theorem unicastRoute {A : List Assumption} {l : Launch}
    {g pc dst mb addr : Nat} {t : TState} {ca group : Bool} {off mbarOff : Int}
    {map : Opnd} {coord : List Opnd} {mode : TensorMode} {policy : Option Opnd}
    {sp : TensorCopy.Spec} {o : Option TState}
    (hf : Fires pc (eventTmpl A l g t
        (.cpTensor ca group dst off map coord mb mbarOff none mode policy))
      ⟨pc, .tensorIssue addr sp⟩ o) : TensorCopy.RoutingOk l (g / l.block) sp := by
  change Fires pc (tensorTmpl l g t
    (.cpTensor ca group dst off map coord mb mbarOff none mode policy)) _ _ at hf
  simp only [tensorTmpl, ofExec, bind, Except.bind, pure, Except.pure] at hf
  rcases hp : cachePolicyRead l g t policy with fault | success
  · simp [hp, Fires] at hf
  rcases hc : tensorLoadCopy l g t ca group dst off map coord mb mbarOff mode with fault | ⟨a, s⟩
  · simp [hp, hc, Fires] at hf
  by_cases hr : TensorRoute l (g / l.block) s.clusterAddress s.group s.sharedBase s.mbar
  · simp [hp, hc, hr, Fires] at hf
    obtain ⟨⟨_, hSpec⟩, _⟩ := hf
    rw [hSpec]
    exact hr
  · simp [hp, hc, hr, Fires, throw, throwThe, MonadExceptOf.throw] at hf

/-- Every tensor load is unicast and satisfies the checked route of its actual issue. -/
theorem actualTensorRoute {A : List Assumption} {l : Launch} {m : Mem0}
    {X : Execution} (hX : Consistent l Decoded.kernel A m X)
    {i : EvId} {addr : Nat} {s : TensorCopy.Spec} (hTensor : X.TensorIssue i addr s) :
    TensorCopy.RoutingOk l (i.1 / l.block) s := by
  obtain ⟨pc, he⟩ := hTensor
  rcases get_source hX he with ⟨_, hu⟩ | ⟨_, ins, _, _, hCode, hf⟩
  · cases hu
  have hcls := fires_eventClass hf
  have hn := List.all_eq_true.mp noMulticastInputCode ins (List.mem_of_getElem? hCode)
  cases hOp : ins.op with
  | cpTensor ca group dst off map coord mb moff mask mode policy =>
    cases mask with
    | none => rw [hOp] at hf; exact unicastRoute hf
    | some mask => simp [hOp, multicastInputOp] at hn
  | mem ma => cases hk : ma.kind <;> simp [hOp, hk, opEventClass, EventInClass] at hcls
  | fence f => cases f <;> simp [hOp, opEventClass, EventInClass] at hcls
  | warp w =>
    cases hw : w.kind with
    | vote vm _ => cases vm <;> simp [hOp, hw, opEventClass, EventInClass] at hcls
    | _ => simp [hOp, hw, opEventClass, EventInClass] at hcls
  | _ => simp [hOp, opEventClass, EventInClass] at hcls

/-- Every issued tensor store is one of the output stage's eight decoded sites. -/
theorem tensorStoreSite (hX : Consistent l Decoded.kernel A m X) {i : EvId} {pc addr : Nat}
    {s : TensorStore.Spec} (he : X.get i = some ⟨pc, .tensorStore addr s⟩)
    : pc ∈ outputStoreSites := by
  rcases get_source hX he with ⟨_, hf⟩ | ⟨_, _, _, _, hc, hf⟩
  · cases hf
  exact OpPcsFast.mem outputStoreCode hc (fires_tensorStore_op hf rfl)

private theorem fires_localStore {l : Launch} {A : List Assumption} {g pc base width : Nat}
    {t : TState} {ma : MemAccess} {a : Acc} {bs : List Byte} {o : Option TState}
    (hSpace : ma.space = some .local) (hKind : ma.kind = .store)
    (hBase : ma.addr.base = .reg base width)
    (hFire : Fires pc (eventTmpl A l g t (.mem ma)) ⟨pc, .wr a bs⟩ o) :
    a.loc.space = .local ∧ a.loc.cta = g := by
  have hAcc : accessAcc l g t ma = .ok a := by
    rcases fires_write_tmpl hFire with ⟨u, hTmpl⟩ | ⟨u, hTmpl, _⟩
    swap
    · have h := memTmpl_isMem (A := A) (L := l) (g := g) (t := t) (a := ma)
      simp only [eventTmpl] at hTmpl; rw [hTmpl] at h; exact h.elim
    have hDirect : ma.locSpace? = none := by simp [MemAccess.locSpace?, hSpace]
    change memTmpl A l g t ma = .write a bs u at hTmpl
    simp only [memTmpl, hDirect, hBase] at hTmpl
    split at hTmpl
    · contradiction
    · exact (atomTmpl_noWrite hTmpl).elim
    · split at hTmpl
      swap; · cases hTmpl
      simp only [accessTmpl, hKind] at hTmpl
      cases ha : accessAcc l g t ma with
      | error f => simp [ha] at hTmpl
      | ok acc =>
        simp only [ha] at hTmpl
        split at hTmpl
        · cases hTmpl
        · split at hTmpl
          · cases hTmpl
          · obtain ⟨rfl, _, _⟩ := Tmpl.write.inj hTmpl; rfl
  have hsp : a.loc.space = .local := by
    unfold accessAcc at hAcc
    simp only [bind, Except.bind, Functor.map, Except.map] at hAcc
    cases hloc : accessLoc l g t ma with
    | error _ => simp [hloc] at hAcc
    | ok loc =>
      have hlsp : loc.space = .local := by
        unfold accessLoc at hloc
        simp only [hSpace, hBase, bind, Except.bind, pure, Except.pure] at hloc
        repeat' (first | split at hloc | (cases hloc; done))
        all_goals (simp only [Except.ok.injEq] at hloc; subst hloc; rfl)
      simp only [hloc, elemAcc, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hAcc
      split at hAcc
      · cases hAcc
      · split at hAcc
        · split at hAcc
          · cases hAcc
          · rename_i v hv
            cases hAcc
            split at hv
            · cases hv
            · cases hv
              cases hs : ma.sem <;> simpa [hs, MemAccess.semAcc, Loc.at] using hlsp
        · cases hAcc
  exact ⟨hsp, accessAcc_local_owner hAcc hsp⟩

private theorem effAddr_shared_cta {L : Launch} {g : Nat} {t : TState}
    {base : Nat} {off : Int} {loc : Loc} (h : effAddr L g t .shared base off = .ok loc) :
    loc.cta = g / L.block := by
  unfold effAddr sharedEffAddr at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases hr : readReg t base with
  | error _ => simp [hr] at h
  | ok v =>
    simp only [hr] at h
    cases v with
    | ptr w gen tgt o =>
      cases tgt with
      | shared issuer cta =>
        simp only at h
        cases hrs : readSharedAddress L g t w false false (.reg base) with
        | error _ => simp [hrs] at h
        | ok v0 =>
          simp only [hrs, Except.ok.injEq] at h
          rw [← h]
          unfold readSharedAddress readValue at hrs
          simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw] at hrs
          split at hrs
          · rw [hr] at hrs; simp only at hrs
            split at hrs
            · split at hrs
              · simp at hrs
              · cases hrs
            · cases hrs
          · cases hrs
      | _ =>
        cases hrb : readBits L g t 32 (.reg base) with
        | error _ => simp [hrb] at h
        | ok _ => simp only [hrb, Except.ok.injEq] at h; rw [← h]
    | _ =>
      cases hrb : readBits L g t 32 (.reg base) with
      | error _ => simp [hrb] at h
      | ok _ => simp only [hrb, Except.ok.injEq] at h; rw [← h]

private theorem storeTmpl_shared_cta {L : Launch} {g : Nat} {t : TState}
    {w base : Nat} {off : Int} {srcs : List Opnd} {a : Acc} {bs : List Byte} {u : TState}
    (h : storeTmpl L g t .shared w base off srcs = .write a bs u) : a.loc.cta = g / L.block := by
  unfold storeTmpl at h
  simp only [bind, Except.bind] at h
  cases heff : effAddr L g t .shared base off with
  | error _ => simp [heff] at h
  | ok loc =>
    simp only [heff] at h
    cases hea : elemAcc loc (w / 8) srcs.length t.sub with
    | error _ => simp [hea] at h
    | ok a0 =>
      simp only [hea] at h
      split at h
      · cases h
      · split at h
        · cases h
        · obtain ⟨rfl, -, -⟩ := Tmpl.write.inj h
          unfold elemAcc at hea
          split at hea
          · cases hea
          · simp only [pure, Except.pure, Except.ok.injEq] at hea
            rw [← hea]; simpa [Loc.at] using effAddr_shared_cta heff

private theorem fires_write_loc {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    {pc : Nat} {e : Event} {o : Option TState} (hnm : !matrixOp op = true)
    (hf : Fires pc (eventTmpl A L g t op) e o) {a : Acc} {bs : List Byte} (hk : e.kind = .wr a bs) :
    (storeSpace op = some a.loc.space ∧ (a.loc.space = .shared → a.loc.cta = g / L.block)) ∨
      dynamicAccess op = true := by
  by_cases hd : dynamicAccess op = true
  · exact .inr hd
  rcases fires_write_space hf hk with hs | hd'
  · refine .inl ⟨hs, fun hsh => ?_⟩
    obtain ⟨epc, ek⟩ := e; simp only at hk; subst hk
    rw [hsh] at hs
    rcases fires_write_tmpl hf with ⟨u, hm⟩ | ⟨u, hm, -⟩
    · cases op with
      | mem m =>
        simp only [storeSpace] at hs
        cases hmk : m.kind with
        | store =>
          simp only [hmk] at hs
          simp only [eventTmpl, memTmpl, hmk] at hm
          split at hm
          · rename_i sp base w hrule hloc _
            have hsp : sp = .shared := Option.some.inj (hloc.symm.trans hs)
            subst hsp
            split at hm
            · contradiction
            · contradiction
            · rename_i v _ _ _
              simp only [releaseStoreTmpl] at hm
              cases h0 : storeTmpl L g t .shared m.elem.width base m.addr.off [v] with
              | write a0 bs0 t0 =>
                simp only [h0, Tmpl.write.injEq] at hm
                obtain ⟨rfl, -, -⟩ := hm
                simpa using storeTmpl_shared_cta h0
              | _ => rw [h0] at hm; simp only at hm; cases hm
            · exact storeTmpl_shared_cta hm
            · unfold accessTmpl at hm
              simp only [hmk] at hm
              cases ha : accessAcc L g t m with
              | error _ => simp [ha] at hm
              | ok a0 =>
                simp only [ha] at hm
                repeat' (first | split at hm | cases hm)
                have ⟨hms, r, hb⟩ : m.space = some (.shared .cta) ∧
                    ∃ r, m.addr.base = .reg r 32 := by
                  unfold MemAccess.locSpace? at hloc
                  split at hloc
                  · split at hloc <;> simp_all
                  · cases hloc
                unfold accessAcc at ha
                simp only [bind, Except.bind, Functor.map, Except.map, throw, throwThe,
                  MonadExceptOf.throw] at ha
                cases hloc' : accessLoc L g t m with
                | error _ => simp [hloc'] at ha
                | ok loc =>
                  have hcta : loc.cta = g / L.block := by
                    unfold accessLoc at hloc'
                    simp only [hms, hb, bind, Except.bind, pure, Except.pure, throw, throwThe,
                      MonadExceptOf.throw] at hloc'
                    cases hr : readReg t r with
                    | error _ => simp [hr] at hloc'
                    | ok v =>
                      simp only [hr] at hloc'
                      cases v with
                      | ptr _ _ tgt _ =>
                        cases tgt with
                        | shared _ _ => exact effAddr_shared_cta hloc'
                        | _ =>
                          cases hrb : readBits L g t 32 (.reg r) with
                          | error _ => simp [hrb] at hloc'
                          | ok x =>
                            simp only [hrb] at hloc'
                            split at hloc'
                            · simp only [Except.ok.injEq] at hloc'; rw [← hloc']
                            · cases hloc'
                      | _ =>
                        cases hrb : readBits L g t 32 (.reg r) with
                        | error _ => simp [hrb] at hloc'
                        | ok x =>
                          simp only [hrb] at hloc'
                          split at hloc'
                          · simp only [Except.ok.injEq] at hloc'; rw [← hloc']
                          · cases hloc'
                  simp only [hloc', elemAcc, pure, Except.pure] at ha
                  split at ha
                  · cases ha
                  · split at ha
                    · split at ha
                      · cases ha
                      · rename_i v hv
                        cases ha
                        split at hv
                        · cases hv
                        · cases hv
                          cases hs' : m.sem <;> simpa [hs', MemAccess.semAcc, Loc.at] using hcta
                    · cases ha
          · unfold atomTmpl at hm; dsimp only at hm; repeat' (first | split at hm | cases hm)
          · rename_i _ _ _ _ hno
            split at hm
            · rename_i hru
              exfalso
              cases hbase : m.addr.base with
              | reg r w => exact hno .shared r w hru hs hbase
              | _ => exact hd (by simp [dynamicAccess, hru, hs, hbase])
            · cases hm
        | _ => simp [hmk, MemAccess.locSpace?] at hs
      | matrix _ => simp [matrixOp] at hnm
      | tcAlloc _ _ _ _ =>
        simp only [eventTmpl, tcTmpl, bind, Except.bind, pure, Except.pure, throw, throwThe,
          MonadExceptOf.throw] at hm
        repeat' (first | split at hm | simp [ofExec] at hm)
      | _ => simp [storeSpace] at hs
    · cases op with
      | mem m =>
        have h := memTmpl_isMem (A := A) (L := L) (g := g) (t := t) (a := m)
        simp only [eventTmpl] at hm; rw [hm] at h; exact h.elim
      | matrix _ => simp [matrixOp] at hnm
      | tcAlloc group base off nc =>
        simp only [eventTmpl, tcTmpl, bind, Except.bind, pure, Except.pure, throw, throwThe,
          MonadExceptOf.throw] at hm
        repeat' (first | split at hm | (simp [ofExec] at hm; done))
        simp only [ofExec, Tmpl.tcAllocStore.injEq] at hm
        obtain ⟨hloc, -⟩ := hm
        rw [← hloc]
        exact effAddr_shared_cta (by assumption)
      | _ => simp [storeSpace] at hs
  · exact .inr hd'

/-- Every global write footprint, including an uncompleted tensor store, is issued
by an LSE store or by a checked output tensor-store site. -/
theorem globalWriteIntentSources (hX : Consistent l Decoded.kernel A m X) {w : AsyncCopy.Ref}
    {a : Acc} (hWrite : X.Intent w a true) (hGlobal : a.loc.space = .global) :
    (∃ i pc bs, w = .thread i ∧ pc ∈ lseStoreSites ∧ X.get i = some ⟨pc, .wr a bs⟩) ∨
    (∃ i x y k pc addr spec, w = .async i (.write (.store x y k)) ∧
      pc ∈ outputStoreSites ∧ X.get i = some ⟨pc, .tensorStore addr spec⟩ ∧
      TensorStore.writeLoc spec x y k = some a.loc ∧ a.size = 1) := by
  rcases w with e | ⟨i, part⟩
  · rcases hWrite with ⟨_, _, hBad⟩ | ⟨bs, ⟨pc, he⟩, _⟩ | ⟨old, new, pc, he⟩
    · cases hBad
    · rcases get_source hX he with ⟨_, hf⟩ | ⟨_, ins, _, _, hc, hf⟩
      · cases hf
      have hOp : globalStoreOp ins.op = true := by
        rcases fires_write_space hf rfl with hs | hd
        · simp [globalStoreOp, hs, hGlobal]
        · cases hLocal : localStoreOp ins.op
          · simp [globalStoreOp, fires_write_op hf rfl, hd, hLocal]
          · obtain ⟨ma, base, width, hMa, hs, hk, hb⟩ := localStoreShape hLocal
            rw [hMa] at hf
            have hSpace := (fires_localStore hs hk hb hf).1
            exact Space.noConfusion (hSpace.symm.trans hGlobal)
      exact .inl ⟨e, pc, bs, rfl, OpPcsFast.mem globalStoreCode hc hOp, he⟩
    · exact False.elim (noRmw_of_scan hX noAtomCode he)
  · obtain ⟨hw, hfp⟩ := hWrite
    cases part <;> try cases hw
    case async.writeStore.refl x y k =>
      obtain ⟨s, addr, ⟨pc, he⟩, hLoc, hSize⟩ := hfp
      exact .inr ⟨i, x, y, k, pc, addr, s, rfl, tensorStoreSite hX he, he, hLoc, hSize⟩
    case async.writeLoad.refl x y k =>
      obtain ⟨s, addr, hIssue, hLoc, _⟩ := hfp
      have hs := (actualTensorRoute hX hIssue).2.1
      simp only [TensorCopy.writeLoc, Option.map_eq_some_iff] at hLoc
      obtain ⟨_, _, hLoc⟩ := hLoc
      rw [← hLoc] at hGlobal
      simp only [TensorBox.sharedLoc, hs] at hGlobal
      cases hGlobal
    case async.writeCta.refl c =>
      obtain ⟨s, targets, hi, _, _⟩ := hfp
      exact (noClcIssue hX hi).elim
    case async.writeCopy.refl =>
      obtain ⟨s, hCopy, _, rfl⟩ := hfp
      exact False.elim (Space.noConfusion ((actualCopyShape hX hCopy).dstShared.symm.trans hGlobal))
    case async.writePrefetch.refl => exact False.elim hfp
    case async.writeElem.refl j =>
      obtain ⟨s, hCopy, hElem⟩ := hfp
      simp [AsyncCopy.Spec.elems, AsyncCopy.Spec.elemOffsets, (actualCopyShape hX hCopy).whole]
        at hElem

private theorem localDynamicStores :
    Decoded.kernel.code.all (fun i => !writeOp i.op || !dynamicAccess i.op || localStoreOp i.op) =
      true :=
  codeAll_of_static fun ins h => by
    simp only [allStaticPred, Bool.and_eq_true] at h; exact h.1.1.2

private theorem noDirectLocalStores :
    Decoded.kernel.code.all (fun i => storeSpace i.op != some .local) = true :=
  codeAll_of_static fun ins h => by
    simp only [allStaticPred, Bool.and_eq_true] at h; exact h.1.2

private theorem noConstStores :
    Decoded.kernel.code.all (fun i => storeSpace i.op != some .const) = true :=
  codeAll_of_static fun ins h => by
    simp only [allStaticPred, Bool.and_eq_true] at h; exact h.2

/-- The frozen kernel never performs an atomic read-modify-write. -/
theorem noActualRmw (hX : Consistent l Decoded.kernel A m X) {i : EvId} {a : Acc}
    {old : List (Option Byte)} {new : Option (List Byte)} (he : X.Rmw i a old new) : False := by
  obtain ⟨pc, he⟩ := he
  exact noRmw_of_scan hX noAtomCode he

/-- Ordinary shared writes originate at an instruction with a statically decoded shared
destination and address the issuing CTA. -/
theorem sharedWriteInstruction (hX : Consistent l Decoded.kernel A m X) {i : EvId} {a : Acc}
    {bs : List Byte} (he : X.Writes i a bs) (hShared : a.loc.space = .shared) :
    ∃ pc ins, X.get i = some ⟨pc, .wr a bs⟩ ∧ Decoded.kernel.code[pc]? = some ins ∧
      storeSpace ins.op = some .shared ∧ a.loc.cta = i.1 / l.block := by
  obtain ⟨pc, he⟩ := he
  rcases get_source hX he with ⟨_, hf⟩ | ⟨_, ins, _, _, hc, hf⟩
  · cases hf
  have hnm := List.all_eq_true.mp noMatrixCode ins (List.mem_of_getElem? hc)
  rcases fires_write_loc hnm hf rfl with ⟨hSpace, hOwner⟩ | hd
  · exact ⟨pc, ins, he, hc, hShared ▸ hSpace, hOwner hShared⟩
  · have hChecked := List.all_eq_true.mp localDynamicStores ins (List.mem_of_getElem? hc)
    have hop : localStoreOp ins.op = true := by
      simpa only [fires_write_op hf rfl, hd, Bool.not_true, Bool.false_or] using hChecked
    obtain ⟨ma, base, width, hMa, hSpace, hKind, hBase⟩ := localStoreShape hop
    rw [hMa] at hf
    rw [(fires_localStore hSpace hKind hBase hf).1] at hShared
    cases hShared

/-- Ordinary shared stores address the issuing CTA. The only dynamic stores are local. -/
theorem sharedWriteOwned (hX : Consistent l Decoded.kernel A m X) {i : EvId} {a : Acc}
    {bs : List Byte} (he : X.Writes i a bs) (hShared : a.loc.space = .shared) :
    a.loc.cta = i.1 / l.block := by
  obtain ⟨_, _, _, _, _, hOwner⟩ := sharedWriteInstruction hX he hShared
  exact hOwner

/-- All dynamic stores address the loader stack, and no static store addresses constant memory. -/
theorem noConstantWrite (hX : Consistent l Decoded.kernel A m X) {i : EvId} {a : Acc}
    {bytes : List Byte} (hWrite : X.Writes i a bytes) : a.loc.space ≠ .const := by
  intro hConst
  obtain ⟨_, he⟩ := hWrite
  rcases get_source hX he with ⟨_, hf⟩ | ⟨_, ins, _, _, hc, hf⟩
  · cases hf
  have hnm := List.all_eq_true.mp noMatrixCode ins (List.mem_of_getElem? hc)
  rcases fires_write_loc hnm hf rfl with ⟨hSpace, _⟩ | hDynamic
  · have hNo := List.all_eq_true.mp noConstStores ins (List.mem_of_getElem? hc)
    simp [hSpace, hConst] at hNo
  · have hChecked := List.all_eq_true.mp localDynamicStores ins (List.mem_of_getElem? hc)
    obtain ⟨ma, base, width, hOp, hs, hk, hb⟩ := localStoreShape (by
      simpa only [fires_write_op hf rfl, hDynamic, Bool.not_true, Bool.false_or] using hChecked)
    rw [hOp] at hf
    rw [(fires_localStore hs hk hb hf).1] at hConst
    cases hConst

/-- Every write covering a local byte is a normal store by the thread that owns that byte.
The decoded kernel's asynchronous operations have shared or global destinations. -/
theorem localWriteOwner (hX : Consistent l Decoded.kernel A m X) {w : AsyncCopy.Ref} {a : Acc}
    {bs : List Byte} (hWrite : X.MemWrites w a bs) {loc : Loc} (hLocal : loc.space = .local)
    (hCover : a.Covers loc) :
    ∃ j, w = .thread (loc.cta, j) ∧ X.Access (loc.cta, j) a true := by
  have hsLoc : a.loc.space = .local := hCover.1.symm.trans hLocal
  have hIntent := hWrite.intent
  rcases w with e | ⟨i, part⟩
  · rcases hIntent with ⟨_, _, hBad⟩ | ⟨data, ⟨pc, he⟩, _⟩ | ⟨old, new, pc, he⟩
    · cases hBad
    · rcases get_source hX he with ⟨_, hf⟩ | ⟨_, ins, _, _, hc, hf⟩
      · cases hf
      have hm := List.mem_of_getElem? hc
      rcases fires_write_space hf rfl with hs | hd
      · have hm' := List.all_eq_true.mp noDirectLocalStores ins hm
        simp [hs, hsLoc] at hm'
      · have hm' := List.all_eq_true.mp localDynamicStores ins hm
        have hOp : localStoreOp ins.op = true := by
          simpa only [fires_write_op hf rfl, hd, Bool.not_true, Bool.false_or] using hm'
        obtain ⟨ma, base, width, hMa, hs, hk, hb⟩ := localStoreShape hOp
        rw [hMa] at hf
        have hOwn := (fires_localStore hs hk hb hf).2
        have hEq : e.1 = loc.cta := hOwn.symm.trans hCover.2.1.symm
        have he' : X.get (loc.cta, e.2) = some ⟨pc, .wr a data⟩ := by
          rw [← hEq]
          exact he
        refine ⟨e.2, ?_, .inr (.inl ⟨data, ⟨pc, he'⟩, rfl⟩)⟩
        obtain ⟨g, j⟩ := e
        change g = loc.cta at hEq
        rw [hEq]
    · exact False.elim (noRmw_of_scan hX noAtomCode he)
  · obtain ⟨hw, hfp⟩ := hIntent
    cases part <;> try cases hw
    case async.writeStore.refl x y k =>
      obtain ⟨s, addr, _, hLoc, _⟩ := hfp
      exact False.elim (Space.noConfusion ((Execution.store_writeLoc_global hLoc).symm.trans hsLoc))
    case async.writeLoad.refl x y k =>
      obtain ⟨s, addr, hIssue, hLoc, _⟩ := hfp
      have hs := (actualTensorRoute hX hIssue).2.1
      simp only [TensorCopy.writeLoc, Option.map_eq_some_iff] at hLoc
      obtain ⟨_, _, hLoc⟩ := hLoc
      rw [← hLoc] at hsLoc
      simp only [TensorBox.sharedLoc, hs] at hsLoc
      cases hsLoc
    case async.writeCta.refl c =>
      obtain ⟨s, targets, hi, _, _⟩ := hfp
      exact (noClcIssue hX hi).elim
    case async.writeCopy.refl =>
      obtain ⟨s, hCopy, _, rfl⟩ := hfp
      exact False.elim (Space.noConfusion ((actualCopyShape hX hCopy).dstShared.symm.trans hsLoc))
    case async.writePrefetch.refl => exact False.elim hfp
    case async.writeElem.refl j =>
      obtain ⟨s, hCopy, hElem⟩ := hfp
      simp [AsyncCopy.Spec.elems, AsyncCopy.Spec.elemOffsets, (actualCopyShape hX hCopy).whole]
        at hElem

/-- A recorded global write keeps the same issue classification and its actual bytes. -/
theorem globalWriteSources (hX : Consistent l Decoded.kernel A m X) {w : AsyncCopy.Ref} {a : Acc}
    {bs : List Byte} (hWrite : X.MemWrites w a bs) (hGlobal : a.loc.space = .global) :
    (∃ i pc, w = .thread i ∧ pc ∈ lseStoreSites ∧ X.get i = some ⟨pc, .wr a bs⟩) ∨
    (∃ i x y k pc addr spec, w = .async i (.write (.store x y k)) ∧
      pc ∈ outputStoreSites ∧ X.get i = some ⟨pc, .tensorStore addr spec⟩ ∧
      TensorStore.writeLoc spec x y k = some a.loc ∧ a.size = 1) := by
  rcases globalWriteIntentSources hX hWrite.intent hGlobal with ⟨i, pc, written, rfl, hSite, he⟩ | h
  · rcases hWrite with ⟨pc', h'⟩ | ⟨_, pc', h'⟩
    · rw [he] at h'
      have heq := Option.some.inj h'
      cases heq
      exact .inl ⟨i, pc, rfl, hSite, he⟩
    · rw [he] at h'
      cases h'
  · exact .inr h

end
end PTX.Kernels.TmlFa4Fwd.Proof

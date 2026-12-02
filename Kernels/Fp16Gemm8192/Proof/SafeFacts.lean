-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Lemmas.Protocol.ClusterLaneCount
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
public import Kernels.Fp16Gemm8192.Proof.Support
public import Lemmas.Exec.Order.GuardOrder
public import Lemmas.Protocol.RegionOrder
public import Kernels.Fp16Gemm8192.Proof.Safety.TcInstr
public import Kernels.Fp16Gemm8192.Spec
public import Kernels.Fp16Gemm8192.Assumptions
public import Lemmas.Kernel.Correct
import Kernels.Fp16Gemm8192.Proof.Safety.Memory
import Kernels.Fp16Gemm8192.Proof.Protocol.TmemRing.Cover
import Kernels.Fp16Gemm8192.Proof.Protocol.InputRing.Cover
import Kernels.Fp16Gemm8192.Proof.Protocol.ClcRing.Tasks
import Kernels.Fp16Gemm8192.Proof.Protocol.ClcRing.Observes
import Kernels.Fp16Gemm8192.Proof.Region
import Kernels.Fp16Gemm8192.Proof.Ref.Facts
import Kernels.Fp16Gemm8192.Proof.Safety.Tmem
import Kernels.Fp16Gemm8192.Proof.Protocol.Core
import Kernels.Fp16Gemm8192.Proof.Safety.Tma
import Kernels.Fp16Gemm8192.Proof.Protocol.InputRing.Ring
import Kernels.Fp16Gemm8192.Proof.Protocol.TmemRing.Order
import Kernels.Fp16Gemm8192.Proof.Protocol.ClcRing.Values
import Kernels.Fp16Gemm8192.Proof.Protocol.InputRing.Sources
import Kernels.Fp16Gemm8192.Proof.Protocol.OutputRing.Values
import Kernels.Fp16Gemm8192.Proof.Protocol.TmemRing.Sources
import Kernels.Fp16Gemm8192.Proof.Safety.Sync
import Kernels.Fp16Gemm8192.Proof.PollFacts
import Kernels.Fp16Gemm8192.Proof.Ref.RingTrace
import Lemmas.Hw.CtaBarrier.CtaBarrierFault
import Kernels.Fp16Gemm8192.Proof.Ref.PrologueTrace

public section

section
/-! # The lanes of the cluster barrier, and `ClusterFault`

The cluster barrier object lets a lane arrive again without a wait, so the alternation of a lane's
records comes from the program. Each thread's `n`-th cluster operation is `clEvent n`
(`ThreadFacts.cl_ops`): arrivals at `n = 0, 2`, waits at `n = 1, 3` (`ops_alternate`). From the
program's alternation the library gives the lanes' (`ClusterLanes.alt_of_ops`): an arrival record
of a lane comes after an even number of the lane's records and a wait record after an odd number
(`cluster_alt`), and neither collective faults (`no_cluster_fault`,
`ClusterLanes.no_fault_of_ops`). This file sits at the top of the proof tree, outside the
layer order: the safety root and the progress layer both use it. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX PTX.V5 ClusterBarrier ClusterLanes ClusterPhase

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A state at a cluster operation has made at most three. -/
theorem clOps_le_of_atCluster {d : ThreadD} (h : d.AtCluster) : d.clOps ≤ 3 := by
  rcases d with ⟨site, w⟩ | (⟨site, m, n, q, cp, r, x⟩ | ⟨site, w, q, fp, ap, cp, r, x⟩ |
      ⟨site, ap, cp, r, x⟩ | ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩)
  all_goals simp only [ThreadD.AtCluster] at h
  all_goals rcases h with rfl | rfl <;> simp [ThreadD.clOps]

/-- A thread's cluster operation at position `k` is every thread's operation of its count. -/
theorem cl_event (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {g k pc : Nat}
    {op : ClusterOp} (hg : g < L.threads) (he : X.get (g, k) = some ⟨pc, .cluster op⟩) :
    ((X.tr g).take k).countP isCluster ≤ 3 ∧
      (⟨pc, .cluster op⟩ : Event) = clEvent (((X.tr g).take k).countP isCluster) := by
  obtain ⟨d, hd⟩ := V5.Frame.event_state ht.sound hX ht.tracked he nofun
  obtain ⟨hn, hev⟩ := ht.cl_ops hg hd
  obtain ⟨heq, hat⟩ := (hev _ he).1 rfl
  change clOps _ ≤ 3 ∧ _ = clEvent (clOps _)
  rw [hn]
  exact ⟨clOps_le_of_atCluster hat, heq⟩

theorem clEvent_arrive_even {k pc : Nat} {rel al : Bool} (hk : k ≤ 3)
    (h : (⟨pc, .cluster (.arrive rel al)⟩ : Event) = clEvent k) : k % 2 = 0 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    first | rfl | simp [clEvent] at h

theorem clEvent_wait_odd {k pc : Nat} {al : Bool} (hk : k ≤ 3)
    (h : (⟨pc, .cluster (.wait al)⟩ : Event) = clEvent k) : k % 2 = 1 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    first | rfl | simp [clEvent] at h

/-- **The kernel's cluster operations alternate**: each thread's `n`-th operation is
`clEvent n`, an arrival for even `n` and a wait for odd `n`. -/
theorem ops_alternate (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) :
    OpsAlternate X := by
  intro g k pc op he
  have hg : g < L.threads := V5.Frame.lt_of_get hX he
  obtain ⟨h3, h4⟩ := cl_event hX ht hg he
  cases op with
  | arrive rel al => exact clEvent_arrive_even h3 h4
  | wait al => exact clEvent_wait_odd h3 h4

/-- **A lane's records alternate**: its arrival records come after an even number of its records
and its wait records after an odd number. -/
theorem cluster_alt (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {c x : Nat}
    (hc : c < L.nclusters) (hx : x < L.block * L.clusterSizeAt c) : Alt x (X.clusters c) :=
  alt_of_ops hX.cluster (ClusterBlocking.of_consistent hX) hX.object (ops_alternate hX ht) hc hx

/-- **No cluster barrier collective of the kernel faults.** -/
theorem no_cluster_fault (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) :
    ¬ ClusterFault L X :=
  no_fault_of_ops hX.cluster (ClusterBlocking.of_consistent hX) hX.object (ops_alternate hX ht)

end

end PTX.Kernels.Fp16Gemm8192.Proof
end

section
/-! # The commit branch of `Unsafe`, and the shared memory lifetimes

This file sits at the top of the proof tree, outside the layer order (as `TensorFacts.lean` does):
it supplies the safety layer's commit branch (`Safety.no_commit_unsafe`) with the thread facts, and
its shared memory lifetime branch (`Safety.Memory.no_sharedLifetimeUnsafe`) with the protocols'
exports, all from the thread facts (`threadFacts`) and the CLC readers' values
(`ClcRing.readerValues`, over the region layer's response writers): the commits' notifications
(`commitNotified`), the exit order and the exit protocol (`exitOrder`, `ClcRing.exitNotified`), the
input ring's exit coverage (`InputRing.tensorExitFinished`), the MMAs' completions
(`InputRing.mmaExitDone`) and their operand reads (`InputRing.readsFinished`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- Every commit notified an exited CTA it targets, from the thread facts. -/
theorem commit_notified (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) :
    CommitNotified L X :=
  have ht := threadFacts hpre hX
  commitNotified hpre hX ht (ClcRing.allResponsesAgree hpre hX ht
    (Region.responseWriters hpre hX ht))

/-- **No commit is unsafe.** -/
theorem no_tcCommitUnsafe (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) :
    ¬ TcCommitUnsafe L X :=
  Safety.no_commit_unsafe hpre hX (threadFacts hpre hX)

/-- **No shared memory use is unsafe.** -/
theorem no_sharedLifetimeUnsafe (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) :
    ¬ SharedLifetimeUnsafe L kernel Prod X :=
  have ht := threadFacts hpre hX
  have hrw := Region.responseWriters hpre hX ht
  have hcn := commit_notified hpre hX
  Safety.Memory.no_sharedLifetimeUnsafe hpre hX ht (exitOrder hpre hX ht)
    (ClcRing.exitNotified hpre hX ht (ClcRing.readerValues hpre hX ht hrw)) hcn
    (InputRing.tensorExitFinished hpre hX ht (ClcRing.allResponsesAgree hpre hX ht hrw))
    (InputRing.mmaExitDone hpre hX ht hcn) (InputRing.readsFinished hpre hX ht hcn)

end

end PTX.Kernels.Fp16Gemm8192.Proof
end

section
/-! # Guarded synchronization

Every consistent execution of the kernel has guarded synchronization (`SyncGuarded`): from the
code, every position spins and no write releases; from the rings, no mbarrier record faults
(`Safety.syncGuarded`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **A consistent execution's synchronization is guarded.** -/
theorem sync_guarded (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) :
    SyncGuarded L kernel X :=
  have ht := threadFacts hpre hX
  Safety.syncGuarded hpre hX ht (inputFacts hpre hX ht) (tmemFacts hpre hX ht)
    (clcFacts hpre hX ht)

end
end PTX.Kernels.Fp16Gemm8192.Proof
end

section
/-! # The memory branches of `Unsafe`

This file sits at the top of the proof tree, outside the layer order (as `ProgressFacts.lean` does):
it supplies the safety layer's memory branches (`Safety.Memory`) with the region layer's exports
(the shared window, the base word and response buffer orders) and the protocols' (the input and
output rings' orders, the output tiles' uniqueness), all from the thread facts. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX PTX.Proof

noncomputable section

namespace Memory

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- Every byte's conflicting accesses are ordered. -/
theorem conflicts_ordered (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) :
    ConflictsOrdered L X fun _ => True :=
  have ht := threadFacts hpre hX
  Safety.Memory.conflicts_ordered hpre hX ht (Region.sharedWindow hpre hX ht)
    (Region.baseOrdered hpre hX ht) (Region.responseOrdered hpre hX ht)
    (InputRing.inputOrdered hpre hX ht (Region.inputAccessors hpre hX ht))
    (OutputRing.stagingOrdered hpre hX ht
      (ClcRing.allResponsesAgree hpre hX ht (Region.responseWriters hpre hX ht))
      (Region.stagingAccessors hpre hX ht))
    (ClcRing.outputUnique hpre hX ht
      (ClcRing.readerValues hpre hX ht (Region.responseWriters hpre hX ht)))

/-- **No race.** -/
theorem no_race (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) :
    ¬ Race L X :=
  (conflicts_ordered hpre hX).no_race

/-- **No mixed-size conflict.** -/
theorem no_mixed (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) : ¬ Mixed L X :=
  (conflicts_ordered hpre hX).no_mixed

/-- **Every touched byte is allocated.** -/
theorem no_unalloc (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) :
    ¬ Unalloc mem0 X :=
  have ht := threadFacts hpre hX
  Safety.Memory.no_unalloc hpre hX ht (Region.sharedWindow hpre hX ht)

end Memory

end

end PTX.Kernels.Fp16Gemm8192.Proof
end

section
/-! # The Tensor Memory access branch of `Unsafe`

This file sits at the top of the proof tree, outside the layer order (as `TensorFacts.lean` does):
it supplies the safety layer's Tensor Memory access branch (`Safety.no_access_unsafe`) with the
accumulator ring's completion before the release
(`TmemRing.tmemExitDone`), from the thread facts (`threadFacts`) and the CLC readers' agreement
(`ClcRing.allResponsesAgree`, over the region layer's response writers). The same completion gives
the MMA instruction branch its accumulators' lifetimes (`mmaReleased`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX PTX.Proof

noncomputable section

/-- **Every release of an MMA's accumulator follows the MMA's completion.** -/
theorem mmaReleased {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) : Safety.MmaReleased L X :=
  have ht := threadFacts hpre hX
  Safety.mma_released hpre hX ht (TmemRing.tmemExitDone hpre hX ht
    (ClcRing.allResponsesAgree hpre hX ht (Region.responseWriters hpre hX ht)))

/-- **No Tensor Memory access is unallocated or outlives its allocation.** -/
theorem no_tmemAccessUnsafe {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) :
    ¬ Tmem.Pair.AccessUnsafe L X :=
  have ht := threadFacts hpre hX
  Safety.no_access_unsafe hpre hX ht
    (TmemRing.tmemExitDone hpre hX ht
      (ClcRing.allResponsesAgree hpre hX ht (Region.responseWriters hpre hX ht)))

end

end PTX.Kernels.Fp16Gemm8192.Proof
end

section
/-! # The MMA instruction branch of `Unsafe`

This file sits at the top of the proof tree, outside the layer order (as `TensorFacts.lean` does):
it supplies the safety layer's MMA instruction branch (`Safety.no_instructionUnsafe`) with the input
ring's operand copies (`InputRing.operandCopies`, over the region layer's input accessors) and the
accumulators' lifetimes (`mmaReleased`, from the Tensor Memory access branch), all from the thread
facts (`threadFacts`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX PTX.Proof

noncomputable section

/-- **No MMA instruction is misused.** -/
theorem no_instructionUnsafe {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) :
    ¬ TcMma.InstructionUnsafe L Prod X :=
  have ht := threadFacts hpre hX
  Safety.no_instructionUnsafe hpre hX ht
    (InputRing.operandCopies hpre hX ht (Region.inputAccessors hpre hX ht)) (mmaReleased hpre hX)

end

end PTX.Kernels.Fp16Gemm8192.Proof
end

section
/-! # The Tensor Memory loads' branch of `Unsafe`, and the undefined-behaviour branch

This file sits at the top of the proof tree, outside the layer order (as `TensorFacts.lean` does):
it supplies the accumulator ring's load sources (`TmemRing.loadSources`), from the thread facts, the
MMAs' completed values (`no_instructionUnsafe`) and the Tensor Memory accesses' lifetimes
(`tmem_live`, from the accumulator ring's completion before the release); with them the loaded
words (`Safety.loadWords_of`) and the undefined-behaviour branch (`Safety.no_ub`, with the CLC
readers' values and the base word). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **Every Tensor Memory access is allocated and done before the releases of its covering
allocations** (`TmemLive`). -/
theorem tmem_live (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) : TmemLive L X :=
  have ht := threadFacts hpre hX
  Safety.tmem_live hpre hX ht
    (TmemRing.tmemExitDone hpre hX ht
      (ClcRing.allResponsesAgree hpre hX ht (Region.responseWriters hpre hX ht)))

/-- **Every required Tensor Memory read has a source** (`TcMma.SourceSafe`): a load register by
the accumulator ring (`TmemRing.loadSources`), an MMA's accumulator and A reads by the MMAs'
results (`Safety.mma_sources`). -/
theorem tc_supported (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) :
    TcMma.SourceSafe L Prod X :=
  have ht := threadFacts hpre hX
  have hm := Safety.mma_sources hpre hX ht
    (InputRing.operandCopies hpre hX ht (Region.inputAccessors hpre hX ht)) (mmaReleased hpre hX)
  TcMma.sourceSafe_iff.mpr ⟨TmemRing.loadSources hpre hX ht
    (Classical.not_not.mp (no_instructionUnsafe hpre hX)) (tmem_live hpre hX), hm.1, hm.2⟩

/-- **Every word a Tensor Memory load returns is a single-precision float** (`LoadWords`). -/
theorem load_words (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) : LoadWords X :=
  Safety.loadWords_of hX (TmemRing.tmemWords hX (threadFacts hpre hX)) (tc_supported hpre hX)

/-- **No event is undefined behaviour.** -/
theorem no_ub (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) : ¬ HasUb X :=
  have ht := threadFacts hpre hX
  Safety.no_ub hX ht (ClcRing.readerValues hpre hX ht (Region.responseWriters hpre hX ht))
    (Safety.baseWord_of_value (TmemAlloc.baseValue hpre hX ht)) (load_words hpre hX)

end

end PTX.Kernels.Fp16Gemm8192.Proof
end

section
/-! # The tensor branch of `Unsafe`

This file sits at the top of the proof tree, outside the layer order (as `MemoryFacts.lean` does):
it supplies the safety layer's tensor branch (`Safety.no_tensorUnsafe`) with the thread facts
(`threadFacts`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX PTX.Proof

noncomputable section

/-- **No tensor load is unsafe.** -/
theorem no_tensorUnsafe {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) : ¬ TensorUnsafe X :=
  Safety.no_tensorUnsafe hX (threadFacts hpre hX)

end

end PTX.Kernels.Fp16Gemm8192.Proof
end

section
/-! # `SafeGoal`

The root of the safety layer: every branch of `Unsafe` is dispatched to its theorem, from the
thread facts (`threadFacts`) and the protocols' exports. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section

/-- **Every poll of the kernel is the poll of a canonical spin**, whether or not it succeeds: it
fires from a listed poll of the code, which heads a wait loop (as `wait_spins`). -/
theorem poll_spins {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {e : EvId} {pc : Nat} {m : Loc}
    {p : Nat} {ok acq : Bool} {sc : MbarScope}
    (he : X.get e = some ⟨pc, .wait m p ok acq sc⟩) :
    ∃ exit, kernel.CanonicalSpin pc exit := by
  obtain ⟨g, k⟩ := e
  obtain ⟨d, hσ⟩ := PTX.V5.Frame.event_state (fun _ => sound hpre) hX (tracked hpre hX) he
    (fun _ _ h => by cases h)
  obtain ⟨t, ins, o, -, -, hc, hf⟩ :=
    PTX.V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hpc := EventFrame.fires_source_pc hf
  simp only at hpc
  subst hpc
  obtain ⟨q, b, off, par, s, hop, -⟩ := fires_wait_flags hf rfl
  exact canonicalSpin_of_waitLoopPcs kernel_poll_pcs kernel_wait_loops hc hop

/-- **No consistent execution is unsafe.** -/
theorem safe_goal {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0) :
    SafeGoal kernel Prod L mem0 := by
  refine ⟨Safety.tc_group_uniform, fun X hX hu => ?_⟩
  have ht := threadFacts hpre hX
  have hrw := Region.responseWriters hpre hX ht
  have hagree := ClcRing.allResponsesAgree hpre hX ht hrw
  have hrv := ClcRing.readerValues hpre hX ht hrw
  have hbv := TmemAlloc.baseValue hpre hX ht
  rcases hu with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h
  · exact no_ub hpre hX h
  · exact Memory.no_unalloc hpre hX h
  · exact Memory.no_race hpre hX h
  · exact Memory.no_mixed hpre hX h
  · exact Safety.no_barMismatch hX ht h
  · exact Safety.no_tmaUnsafe hpre hX ht (inputFacts hpre hX ht)
      (tmemFacts hpre hX ht) (clcFacts hpre hX ht) (Region.sharedWindow hpre hX ht) h
  · exact h (tc_supported hpre hX)
  · exact Safety.no_assumption_ub h
  · obtain ⟨htcd, htcx⟩ := Safety.no_tc_unsafe hX ht hagree hbv
    obtain ⟨hcld, hclx⟩ := Safety.no_cluster_mismatch hX ht
    rcases (alignedMismatch_iff L).mp h with (h | h) | (h | h) | (h | h) | (h | h) | (h | h)
    · exact htcd h
    · exact htcx h
    · exact Safety.no_barDivergent hX ht h
    · exact Safety.no_barExited hX ht h
    · exact hcld h
    · exact hclx h
    · exact Safety.no_setMaxReg_divergent hX ht h
    · exact Safety.no_setMaxReg_exited hX ht h
    · obtain ⟨g, i, pc, op, own, recv, n, hget, -⟩ := AlignedClass.divergent_matrix_old L h
      have := Safety.no_matrix hX ht hget
      simp [isMatrix] at this
    · obtain ⟨g, i, pc, op, own, recv, n, hget, -⟩ := AlignedClass.exited_matrix_old L h
      have := Safety.no_matrix hX ht hget
      simp [isMatrix] at this
  · exact no_sharedLifetimeUnsafe hpre hX h
  · exact Safety.failed_query_safe hpre hX ht (ClcRing.issueBeforeObservers hpre hX ht)
      (ClcRing.requestsBeforeFailure hpre hX ht hrv) hrv h
  · exact no_tensorUnsafe hpre hX h
  · exact Safety.no_tensorStoreUnsafe hX ht h
  · exact Safety.no_tensor_allocation_unsafe hX ht h
  · exact Tmem.Pair.no_resource_unsafe hX (Safety.pairFacts hpre hX ht hbv) h
  · exact Tmem.Pair.no_release_unsafe hX (Safety.pairFacts hpre hX ht hbv) h
  · obtain ⟨e, pc, m, q, ok, acq, sc, he, hns, -⟩ := h
    exact hns (poll_spins hpre hX he)
  · exact no_tmemAccessUnsafe hpre hX h
  · exact no_tcCommitUnsafe hpre hX h
  · exact Safety.no_writes_unsafe hpre hX ht h
  · exact no_instructionUnsafe hpre hX h
  · exact Safety.no_reads_unsafe hpre hX ht h
  · exact Safety.no_reg_unsafe hpre hX ht h.unsafe
  · refine not_ctaBarFault hX (fun e f id cnt cnt' pc pc' _ he hf => ?_) h
    obtain ⟨-, -, -, -, h1, -⟩ := Safety.bar_info (g := e.1) (i := e.2) hX ht he
    obtain ⟨-, -, -, -, h2, -⟩ := Safety.bar_info (g := f.1) (i := f.2) hX ht hf
    rw [h1, h2]
  · exact no_cluster_fault hX ht h
  · exact PTX.V5.Domain.not_warpDivergent_polls poll_guards local_frames
      (poll_obj_uniform hpre hX ht) (poll_ordered hpre hX ht) h
  · exact not_matrixUnsafe_of_none L (fun e ev he => Safety.no_matrix hX ht he) h
  · exact Safety.no_mbarUninit hpre hX ht h

end
end PTX.Kernels.Fp16Gemm8192.Proof
end

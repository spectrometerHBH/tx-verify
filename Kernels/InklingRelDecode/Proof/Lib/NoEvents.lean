-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Spec
public import Kernels.InklingRelDecode.Assumptions
import Lemmas.Flow.NotBulk
import Lemmas.Flow.NotAsyncArrive
import Lemmas.Flow.NotClc
import Lemmas.Flow.NotBulkPrefetch
import Lemmas.Flow.NotTensorPrefetch
import Lemmas.Flow.NotNc
import Lemmas.Execution.NoTcCp
import Lemmas.V5.Cert.StaticSafe

public section

/-! Event kinds excluded by the kernel code or its assumptions. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof PTX.Flow
open PTX.Kernels.InklingRelDecode

noncomputable section

variable {L : Launch} {mem0 : Mem0} {X : Execution}

private theorem kernel_noBulk : kernel.code.all (fun ins => !bulkOp ins.op) = true := by
  decide +kernel

private theorem kernel_noClc : kernel.code.all (fun ins => !clcOp ins.op) = true := by
  decide +kernel

private theorem kernel_noTensorStore :
    kernel.code.all (fun ins => !tensorStoreOp ins.op) = true := by
  decide +kernel

private theorem kernel_noInval : kernel.code.all (fun ins => !invalOp ins.op) = true := by
  decide +kernel

private theorem kernel_noAsyncArrive :
    kernel.code.all (fun ins => !asyncArriveOp ins.op) = true := by
  decide +kernel

/-- **The kernel has no `mbarrier.inval`.** -/
theorem no_inval (hX : Consistent L kernel Assumptions.all mem0 X) :
    ∀ {i : EvId} {pc : Nat} {m : Loc}, X.get i ≠ some ⟨pc, .mbInval m⟩ :=
  fun he => PTX.V5.Cert.noMbarInval_of_scan hX kernel_noInval ⟨_, he⟩

/-- **The kernel has no `cp.async.mbarrier.arrive`.** -/
theorem no_asyncArrive (hX : Consistent L kernel Assumptions.all mem0 X) :
    ∀ {i : EvId} {pc : Nat} {m : Loc} {n : Bool}, X.get i ≠ some ⟨pc, .asyncArrive m n⟩ :=
  fun he => no_kind_of_code hX asyncArriveOp (fun k => ∃ m n, k = .asyncArrive m n)
    (fun _ ⟨_, _, h⟩ => by cases h) (fun hf ⟨_, _, hk⟩ => fires_asyncArrive_op hf hk)
    kernel_noAsyncArrive he ⟨_, _, rfl⟩

/-- **The kernel has no bulk copy.** -/
theorem no_copy (hX : Consistent L kernel Assumptions.all mem0 X) :
    ∀ {i : EvId} {pc : Nat} {s : AsyncCopy.Spec}, X.get i ≠ some ⟨pc, .copy s⟩ :=
  fun he => PTX.V5.Cert.noCopy_of_scan hX kernel_noBulk ⟨_, he⟩

/-- **The kernel has no cancellation request.** -/
theorem no_clc (hX : Consistent L kernel Assumptions.all mem0 X) :
    ∀ {i : EvId} {pc : Nat} {s : Clc.Spec} {t : List Nat},
      X.get i ≠ some ⟨pc, .clcIssue s t⟩ :=
  fun he => no_kind_of_code hX clcOp (fun k => ∃ s t, k = .clcIssue s t)
    (fun _ ⟨_, _, h⟩ => by cases h) (fun hf ⟨_, _, hk⟩ => fires_clcIssue_op hf hk)
    kernel_noClc he ⟨_, _, rfl⟩

/-- **The kernel has no tensor store.** -/
theorem no_tensorStore (hX : Consistent L kernel Assumptions.all mem0 X) :
    ∀ {i : EvId} {pc a : Nat} {s : TensorStore.Spec},
      X.get i ≠ some ⟨pc, .tensorStore a s⟩ :=
  fun he => no_kind_of_code hX tensorStoreOp (fun k => ∃ a s, k = .tensorStore a s)
    (fun _ ⟨_, _, h⟩ => by cases h) (fun hf ⟨_, _, hk⟩ => fires_tensorStore_op hf hk)
    kernel_noTensorStore he ⟨_, _, rfl⟩


private theorem kernel_noBulkPrefetch :
    kernel.code.all (fun ins => !bulkPrefetchOp ins.op) = true := by
  decide +kernel

/-- **The kernel has no bulk prefetch.** -/
theorem no_bulkPrefetch (hX : Consistent L kernel Assumptions.all mem0 X) :
    ∀ {i : EvId} {pc : Nat} {a : Acc}, X.get i ≠ some ⟨pc, .bulkPrefetch a⟩ :=
  fun he => no_kind_of_code hX bulkPrefetchOp (fun k => ∃ a, k = .bulkPrefetch a)
    (fun _ ⟨_, h⟩ => by cases h) (fun hf ⟨_, hk⟩ => fires_bulkPrefetch_op hf hk)
    kernel_noBulkPrefetch he ⟨_, rfl⟩

private theorem kernel_noTensorPrefetch :
    kernel.code.all (fun ins => !tensorPrefetchOp ins.op) = true := by decide +kernel

/-- **The kernel has no tensor prefetch.** -/
theorem no_tensorPrefetch (hX : Consistent L kernel Assumptions.all mem0 X) :
    ∀ {i : EvId} {pc a : Nat} {s : TensorPrefetch.Spec},
      X.get i ≠ some ⟨pc, .tensorPrefetch a s⟩ :=
  fun he => PTX.V5.Cert.noTensorPrefetch_of_scan hX kernel_noTensorPrefetch ⟨_, he⟩

/-- **The kernel has no non-coherent load**: no assumption of the kernel allows one at any
position (`Assumption.ncLoads`). -/
theorem no_nc (hX : Consistent L kernel Assumptions.all mem0 X) :
    ∀ {i : EvId} {pc : Nat} {a : Acc} {bs : List (Option Byte)},
      X.get i ≠ some ⟨pc, .nc a bs⟩ := by
  intro i pc a bs he
  rcases get_source hX he with ⟨f, hf⟩ | ⟨t, ins, o, htpc, -, hfire⟩
  · cases hf
  · exact fires_not_nc (by rw [htpc]; rfl) hfire rfl

private theorem kernel_noTcCp : kernel.NoTcCp = true := by decide +kernel

/-- **The kernel issues no `tcgen05.cp`.** -/
theorem no_cp (hX : Consistent L kernel Assumptions.all mem0 X) : ∀ i c, ¬ X.CpIssue i c :=
  noCp_of_consistent kernel_noTcCp hX
end
end PTX.Kernels.InklingRelDecode.Proof.Lib

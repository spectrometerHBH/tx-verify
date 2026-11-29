-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Spec
public import Lemmas.Order.GuardSnoc
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.StaticPoll
import Lemmas.V5.Cert.StaticTc

public section

/-! # Guarded synchronization

The decoded program has no releasing store, no atomic and no thread fence (static scans, evaluated
once), and every poll spins (`poll_canonical`); so synchronization is guarded where no mbarrier
record faults (`guardedOfNoObjectFault`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Flow PTX.V5.Cert

variable {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}

private theorem noReleaseCode : kernel.code.all (fun ins => !PTX.releaseOp ins.op) = true := by
  decide +kernel

/-- No write releases. -/
theorem noReleasingStore (hX : Consistent l kernel A m X) {i : EvId} {pc : Nat} {a : Acc}
    {bs : List Byte} (he : X.get i = some ⟨pc, .wr a bs⟩) : a.release = false :=
  noReleasingStore_of_scan hX noReleaseCode he

private theorem noAtomicCode : kernel.code.all (fun ins => !atomicOp ins.op) = true := by
  decide +kernel

/-- No event is an atomic. -/
theorem noAtomicEvent (hX : Consistent l kernel A m X) {i : EvId} {pc : Nat} {a : Acc}
    {old : List (Option Byte)} {new : Option (List Byte)}
    (he : X.get i = some ⟨pc, .rmw a old new⟩) : False :=
  noAtomicEvent_of_scan hX noAtomicCode he

private theorem noThreadFenceCode :
    kernel.code.all (fun ins => !threadFenceOp ins.op) = true := by
  decide +kernel

/-- No event is a thread fence. -/
theorem noThreadFence (hX : Consistent l kernel A m X) {i : EvId} {s : FenceSem}
    {scope : MbarScope} : ¬ X.ThreadFence i s scope :=
  noThreadFence_of_scan hX noThreadFenceCode

/-- **Fault-free object histories make synchronization guarded.** -/
theorem guardedOfNoObjectFault (hX : Consistent l kernel A m X)
    (hf : ∀ mb r, r ∈ X.objects mb → r.fault = none) : SyncGuarded l kernel X :=
  guarded_of_scans hX noReleaseCode noAtomicCode noThreadFenceCode
    (fun _ _ _ _ _ _ he => poll_canonical hX he) hf

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

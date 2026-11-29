-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Lib.PollSpin
import Lemmas.V5.Cert.StaticTc

public section

/-! # Guarded synchronization

The code has no releasing store, no atomic and no thread fence, and every poll spins
(`poll_canonical`); so synchronization is guarded where no mbarrier record faults
(`guardedOfNoObjectFault`, `guardedOfTmaSafe`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof
open PTX PTX.Flow

variable {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}

private theorem noReleaseCode : kernel.code.all (fun ins => !PTX.releaseOp ins.op) = true := by
  decide +kernel

theorem noReleasingStore (hX : Consistent l kernel A m X) {i : EvId} {pc : Nat} {a : Acc}
    {bs : List Byte} (he : X.get i = some ⟨pc, .wr a bs⟩) : a.release = false :=
  V5.Cert.noReleasingStore_of_scan hX noReleaseCode he

private theorem noAtomicCode : kernel.code.all (fun ins => !atomicOp ins.op) = true := by
  decide +kernel

theorem noAtomicEvent (hX : Consistent l kernel A m X) {i : EvId} {pc : Nat} {a : Acc}
    {old : List (Option Byte)} {new : Option (List Byte)} (he : X.get i = some ⟨pc, .rmw a old new⟩)
    : False :=
  V5.Cert.noAtomicEvent_of_scan hX noAtomicCode he

private theorem noThreadFenceCode :
    kernel.code.all (fun ins => !threadFenceOp ins.op) = true := by
  decide +kernel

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

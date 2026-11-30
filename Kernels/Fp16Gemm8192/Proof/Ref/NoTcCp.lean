-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Support.AssumptionFacts
public import Kernels.Fp16Gemm8192.Proof.Ref.Machine
import Kernels.Fp16Gemm8192.Proof.Ref.RingUsers
public import Lemmas.V5.Frame
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst

public section

/-! # The kernel issues no Tensor Core copy, Tensor Memory store or tensor prefetch

The kernel has no `tcgen05.cp`, no `tcgen05.st` and no `cp.async.bulk.prefetch.tensor`
instruction (decided on the code), so no event of a followed thread is a Tensor Core copy
(`no_tc_cp`), a Tensor Memory store (`no_tc_st`) or a tensor prefetch (`no_tensor_prefetch`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- No event of a followed thread is a Tensor Core copy. -/
theorem no_tc_cp {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (_hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g k : Nat} {e : Event}
    {d : ThreadD} (_hg : g < L.threads) (he : X.get (g, k) = some e)
    (_hσ : Frame.stateAt (code L) X g k =
      some (some d)) {s : TcCopy.Spec} :
    e.kind ≠ .tc (.cp s) :=
  fun hk => not_event_of_code hX (bad := isTcCpClass) (pred := fun k => ∃ s, k = .tc (.cp s))
    (by decide +kernel) (fun _ ⟨_, h⟩ => by cases h)
    (fun c k hc ⟨_, hk'⟩ => by rw [hk'] at hc; cases c <;> simp [EventInClass, isTcCpClass] at hc ⊢)
    he ⟨s, hk⟩

/-- No event of a followed thread is a Tensor Memory store. -/
theorem no_tc_st {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (_hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g k : Nat} {e : Event}
    {d : ThreadD} (_hg : g < L.threads) (he : X.get (g, k) = some e)
    (_hσ : Frame.stateAt (code L) X g k = some (some d)) {a : Nat} {vals : List Value}
    {sh : TcShape} :
    e.kind ≠ .tc (.st a vals sh) :=
  fun hk => not_event_of_code hX (bad := isTcStClass)
    (pred := fun k => ∃ a vals sh, k = .tc (.st a vals sh)) (by decide +kernel)
    (fun _ ⟨_, _, _, h⟩ => by cases h)
    (fun c k hc ⟨_, _, _, hk'⟩ => by
      rw [hk'] at hc; cases c <;> simp [EventInClass, isTcStClass] at hc ⊢)
    he ⟨a, vals, sh, hk⟩

/-- No event of a followed thread is a tensor prefetch. -/
theorem no_tensor_prefetch {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (_hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g k : Nat} {e : Event}
    {d : ThreadD} (_hg : g < L.threads) (he : X.get (g, k) = some e)
    (_hσ : Frame.stateAt (code L) X g k = some (some d)) {a : Nat} {s : TensorPrefetch.Spec} :
    e.kind ≠ .tensorPrefetch a s :=
  fun hk => not_event_of_code hX (bad := isTensorPrefetchClass)
    (pred := fun k => ∃ a s, k = .tensorPrefetch a s) (by decide +kernel)
    (fun _ ⟨_, _, h⟩ => by cases h)
    (fun c k hc ⟨_, _, hk'⟩ => by
      rw [hk'] at hc; cases c <;> simp [EventInClass, isTensorPrefetchClass] at hc ⊢)
    he ⟨a, s, hk⟩

end

end PTX.Kernels.Fp16Gemm8192.Proof

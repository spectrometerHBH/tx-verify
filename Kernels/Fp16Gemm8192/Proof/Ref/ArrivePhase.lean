-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
import Kernels.Fp16Gemm8192.Proof.Ref.Fire
import Kernels.Fp16Gemm8192.Proof.Ref.LoaderArrivals
import Kernels.Fp16Gemm8192.Proof.Ref.MmaLeader
public import Lemmas.V5.Frame
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst

public section

/-! # mbarrier arrivals come before the exit arrival

An mbarrier arrival is fired at a site of the arrival kind (`site_kindOp`), and no such site is in
a role's exit stage: the thread has made at most its first cluster arrival (`arrive_phase_fact`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-- The sites of the arrival kind are before the exit stage. -/
theorem arrive_kind_phase {d : ThreadD} (h : nextKind d = .arrive) : d.clPhase ≤ 1 := by
  rcases d with p | (l | m | s | c)
  · cases hs : p.site <;> simp [nextKind, prologueKind, hs] at h
  · cases hs : l.site <;> simp [nextKind, loaderKind, hs, ThreadD.clPhase] at h ⊢
  · cases hs : m.site <;> simp [nextKind, mmaKind, hs, ThreadD.clPhase] at h ⊢
  · cases hs : s.site <;> simp [nextKind, schedKind, hs, ThreadD.clPhase] at h ⊢
  · cases hs : c.site <;> simp [nextKind, consKind, hs, ThreadD.clPhase] at h ⊢

/-- **An mbarrier arrival is before the thread's exit arrival.** -/
theorem arrive_phase_fact {X : Execution} (hpre : Pre P L mem0)
    (hX : Consistent L kernel Prod mem0 X) {k : Nat} {e : Event} {d : ThreadD}
    (he : X.get (g, k) = some e) (hσ : Frame.stateAt (code L) X g k = some (some d)) {m : Loc}
    {tx c : Nat} {rel : Bool} {sc : MbarScope} (hk : e.kind = .arrive m tx c rel sc) :
    d.clPhase ≤ 1 := by
  obtain ⟨t, ins, o, -, -, hc, hf⟩ :=
    PTX.V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hop : arriveOp ins.op = true := by
    cases h : arriveOp ins.op
    · exact absurd hk (notArrive_of_arriveOp h hf _ _ _ _ _)
    · rfl
  have hk' := site_kindOp d hc
  apply arrive_kind_phase
  have hc' : opEventClass ins.op = .arrive := by simpa [arriveOp] using hop
  cases hop' : ins.op <;> simp [hop', opEventClass] at hc'
  case mem a => cases hkind : a.kind <;> simp [hkind] at hc'
  case warp w =>
    cases hkind : w.kind <;> simp [hkind] at hc'
    cases ‹VoteMode› <;> simp_all
  case fence f => cases f <;> simp at hc'
  case mbarArrive =>
    rw [hop'] at hk'
    cases hkind : nextKind d <;> simp [hkind, kindOp] at hk' ⊢

end

end PTX.Kernels.Fp16Gemm8192.Proof

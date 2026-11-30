-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Ref.Mma
public import Kernels.Fp16Gemm8192.Proof.Ref.MmaV5
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
public import Lemmas.Flow.Events

public section

/-! # The MMA warps' input-ring events

At slot `s` of a trip the MMA thread polls slot `s`'s full barrier in its own CTA (the
cluster's leader) with the trip's full parity, and after its four MMAs commits to slot `s`'s
empty barriers in both CTAs of the cluster (mask 3). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Mma
open PTX PTX.Proof PTX.Flow

noncomputable section

/-- The poll at slot `s` names slot `s`'s full barrier in the thread's CTA and the trip's full
parity. -/
theorem full_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (s : Fin 4)
    (hs : d.site = .full s) (hi : Inv d) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok acq sc, e = ⟨d.site.pc, .wait ⟨.shared, g / L.block, L.sharedBase + 8 + 8 * s.val⟩
      d.fp ok acq sc⟩ := by
  obtain ⟨ok, sc, he⟩ := full_event_v5 hpre s hs hi h hc hf
  exact ⟨ok, true, sc, he⟩

/-- The commit at slot `s` resolves to `commitSpec`. -/
theorem commit_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (s : Fin 4) (hs : d.site = .commit s) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨d.site.pc, .tc (.commit (commitSpec L g s))⟩ :=
  (commit_event_v5 hpre hg s hs h hc hf).1

end
end PTX.Kernels.Fp16Gemm8192.Proof.Mma

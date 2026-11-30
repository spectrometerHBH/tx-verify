-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Protocol.InputRing.Objects
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
public import Kernels.Fp16Gemm8192.Proof.Ref.LoaderV5
public import Lemmas.Flow.Events
import Kernels.Fp16Gemm8192.Proof.Cert.Shard1

public section

/-! # The loader's input-ring events

At block `b` of a trip the loader polls slot `b % 4`'s empty barrier in its own CTA with
the block's parity; on the cluster's leader CTA it then arrives on the slot's full barrier,
expecting the tile's 98304 bytes. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Loader
open PTX PTX.Proof PTX.Flow

noncomputable section

abbrev waitPred : Fin 8 → Nat := rWaitPred
abbrev waitBase : Fin 8 → Nat := rWaitAddr
abbrev waitPar : Fin 8 → Nat := rWaitPar

theorem code_wait_ops : ∀ b : Fin 8, kernel.code[(Site.wait b).pc]? =
    some ⟨none, .mbarWait (waitPred b) (waitBase b) 0 (.reg (waitPar b)) true .cta⟩
  | 0 => Cert.Shard1.code_mbarWait_0 | 1 => Cert.Shard1.code_mbarWait_1
  | 2 => Cert.Shard1.code_mbarWait_2 | 3 => Cert.Shard1.code_mbarWait_3
  | 4 => Cert.Shard1.code_mbarWait_4 | 5 => Cert.Shard1.code_mbarWait_5
  | 6 => Cert.Shard1.code_mbarWait_6 | 7 => Cert.Shard1.code_mbarWait_7

/-- The poll at block `b` names slot `b % 4`'s empty barrier in the loader's CTA and the
block's parity. -/
theorem wait_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (b : Fin 8)
    (hs : d.site = .wait b) (h : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok acq sc, e = ⟨d.site.pc, .wait (InputRing.emptyLoc L (g / L.block) (InputRing.slotOf b))
      (InputRing.producerParity b) ok acq sc⟩ := by
  obtain ⟨ok, sc, he, -⟩ := wait_event_step hpre b hs h hc hf
  exact ⟨ok, true, sc, he⟩

abbrev arriveBase (b : Fin 8) : Nat := rFullPtr (InputRing.slotOf b)
abbrev arriveTx : Fin 8 → Nat := rArriveTx

theorem code_arrive_ops : ∀ b : Fin 8, kernel.code[(Site.arrive b).pc]? =
    some ⟨none, .mbarArrive (arriveBase b) 0 (.reg (arriveTx b)) (.imm 1) true true .cta⟩
  | 0 => Cert.Shard1.code_mbarArrive_0 | 1 => Cert.Shard1.code_mbarArrive_1
  | 2 => Cert.Shard1.code_mbarArrive_2 | 3 => Cert.Shard1.code_mbarArrive_3
  | 4 => Cert.Shard1.code_mbarArrive_4 | 5 => Cert.Shard1.code_mbarArrive_5
  | 6 => Cert.Shard1.code_mbarArrive_6 | 7 => Cert.Shard1.code_mbarArrive_7

/-- The arrival at block `b` names slot `b % 4`'s full barrier in the cluster's leader CTA,
expecting 98304 bytes, with arrival count 1. -/
theorem arrive_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (b : Fin 8) (hs : d.site = .arrive b) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    ∃ rel sc, e = ⟨d.site.pc, .arrive (InputRing.fullLoc L ((g / L.block) / 2) (InputRing.slotOf b))
      98304 1 rel sc⟩ := by
  obtain ⟨sc, he, -⟩ := arrive_event_step hpre hg b hs h hc hf
  exact ⟨true, sc, he⟩

end
end PTX.Kernels.Fp16Gemm8192.Proof.Loader

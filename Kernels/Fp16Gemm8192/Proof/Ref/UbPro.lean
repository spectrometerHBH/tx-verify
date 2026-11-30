-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Support.AssumptionFacts
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
import Kernels.Fp16Gemm8192.Proof.Ref.PrologueV5
import Kernels.Fp16Gemm8192.Proof.Cert.Shard0

public section

/-! # The prologue's sites are not undefined behaviour

At every site of the prologue, the instruction's event is not undefined behaviour
(`Prologue.tmpl_ok`), derived directly from Pure-PCC `Prologue.no_ub`. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}

namespace Prologue

/-- **No site of the prologue has an undefined-behaviour template.** -/
theorem tmpl_ok (hpre : Pre P L mem0) {d : D} {ins : Instr}
    (hat : (code L g).AtD (.inl d) t) (hc : kernel.code[d.site.pc]? = some ins) (f : Fault) :
    eventTmpl Prod L g t ins.op ≠ .ub f := by
  intro hub
  obtain ⟨s, w⟩ := d
  have hnl : ins.op.isLocal = false := by
    cases s with
    | shfl => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_shfl_0); rfl
    | elect => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_0); rfl
    | init i => obtain rfl := Option.some.inj (hc.symm.trans (code_init i)); rfl
    | alloc => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_tc_0); rfl
    | allocWrite => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_tc_0); rfl
    | warpBar => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_bar_0); rfl
    | fence => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_fence_0); rfl
    | fenceInit => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_fence_1); rfl
    | arrive => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_bar_1); rfl
    | wait => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_bar_2); rfl
    | setMaxReg => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_setMaxReg_0); rfl
    | roleElect => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_1); rfl
  have hout : out kernel Prod L g t = .ev (.ub f) := by
    rw [PTX.Proof.out_event (Prologue.atD_fault hat) (by rw [Prologue.atD_pc hat]; exact hc)
      (Prologue.guardOk hat hc) hnl, hub]
  exact Prologue.no_ub hpre hat f hout

end Prologue

end

end PTX.Kernels.Fp16Gemm8192.Proof

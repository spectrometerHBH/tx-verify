-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Ref.Prologue
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
import Kernels.Fp16Gemm8192.Proof.Ref.PrologueV5
import Kernels.Fp16Gemm8192.Proof.Cert.Shard0

public section

/-! # The operations of the prologue's instructions

Facts about which operations the prologue performs, shared by the roles' invariants. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Prologue

/-- No prologue instruction is a poll. -/
theorem code_notPoll (s : Site) {ins : Instr} (hc : kernel.code[s.pc]? = some ins) :
    ∀ p b off par a sc, ins.op ≠ .mbarWait p b off par a sc := by
  intro p b off par a sc hop
  cases s with
  | shfl => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_shfl_0); cases hop
  | elect => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_0); cases hop
  | init i => obtain rfl := Option.some.inj (hc.symm.trans (code_init i)); cases hop
  | alloc => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_tc_0); cases hop
  | allocWrite => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_tc_0); cases hop
  | warpBar => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_bar_0); cases hop
  | fence => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_fence_0); cases hop
  | fenceInit => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_fence_1); cases hop
  | arrive => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_bar_1); cases hop
  | wait => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_bar_2); cases hop
  | setMaxReg =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_setMaxReg_0); cases hop
  | roleElect => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_1); cases hop

end Prologue

end
end PTX.Kernels.Fp16Gemm8192.Proof

-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
public import Kernels.Fp16Gemm8192.Proof.Ref.MmaV5

public section

/-! # The MMA thread's sites are not undefined behaviour

Re-exports `Mma.QueryResp` and `Mma.tmpl_ok` from `Ref.MmaV5`. -/

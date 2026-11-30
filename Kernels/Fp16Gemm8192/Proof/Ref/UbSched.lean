-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
public import Kernels.Fp16Gemm8192.Proof.Ref.SchedulerV5

public section

/-! # The scheduler's sites are not undefined behaviour

At every site of the scheduler, the instruction's event is not undefined behaviour
(`Scheduler.tmpl_ok`): the election uses the full mask, the request names a 16-byte aligned
response buffer and its barrier, the polls and arrivals name their barriers, and the queries hold a
response, a cancelling one for the first-CTA query (`Scheduler.QueryResp`).

Both `Scheduler.QueryResp` and `Scheduler.tmpl_ok` are proved directly in `Ref.SchedulerV5` and
re-exported here for callers. -/

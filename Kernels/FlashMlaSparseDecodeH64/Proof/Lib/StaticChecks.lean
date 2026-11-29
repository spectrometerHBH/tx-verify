-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Spec
public import Lemmas.Flow.WaitLoopPcs
public import Lemmas.Flow.NotAsyncArrive
public import Lemmas.Flow.NotBulk
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.StaticCode
public import Lemmas.Execution.NoBarArrive
public import Core.Tc.TcMmaCollector
import Lemmas.V5.Cert.StaticTc

public section
-- Merged from StaticSpinA.lean
/-! # The wait loops of the polls 264 to 2205

The library's wait-loop check (`Kernel.waitLoopPcs`) reads the whole code at every poll, so it is
evaluated two polls at a time (`Lib/StaticPoll.lean` combines the halves). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Flow

set_option maxRecDepth 100000 in
theorem waitLoops0 : kernel.waitLoopPcs [264, 272] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem waitLoops1 : kernel.waitLoopPcs [1184, 1931] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem waitLoops2 : kernel.waitLoopPcs [1983, 2012] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem waitLoops3 : kernel.waitLoopPcs [2107, 2205] = true := by
  decide +kernel

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from StaticSpinB.lean
/-! # The wait loops of the polls 2209 to 2684

The library's wait-loop check (`Kernel.waitLoopPcs`) reads the whole code at every poll, so it is
evaluated two polls at a time (`Lib/StaticPoll.lean` combines the halves). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Flow

set_option maxRecDepth 100000 in
theorem waitLoops4 : kernel.waitLoopPcs [2209, 2234] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem waitLoops5 : kernel.waitLoopPcs [2245, 2446] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem waitLoops6 : kernel.waitLoopPcs [2534, 2644] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem waitLoops7 : kernel.waitLoopPcs [2677, 2684] = true := by
  decide +kernel

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from StaticAsync.lean
/-! # No `cp.async.mbarrier.arrive`

A static scan of the decoded program, evaluated once (`decide +kernel`): no instruction is a
`cp.async.mbarrier.arrive`, so no event of a consistent execution is an asynchronous arrive-on
(`noAsyncArrive`), by the library's code check `no_kind_of_code`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Flow

variable {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}

private theorem noAsyncArriveCode : kernel.code.all (fun ins => !asyncArriveOp ins.op) = true := by
  decide +kernel

/-- No asynchronous arrive-on is issued. -/
theorem noAsyncArrive (hX : Consistent l kernel A m X) {i : EvId} {lc : Loc} {noinc : Bool}
    (h : X.AsyncArrive i lc noinc) : False := by
  obtain ⟨_, he⟩ := h
  exact no_kind_of_code hX asyncArriveOp (fun k => ∃ lc noinc, k = .asyncArrive lc noinc)
    (fun _ ⟨_, _, h⟩ => by cases h) (fun hf ⟨_, _, hk⟩ => fires_asyncArrive_op hf hk)
    noAsyncArriveCode he ⟨_, _, rfl⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from StaticClc.lean
/-! # No cancellation request, as a fact of the trace

The trace form of `noClcIssue` (`Lib/StaticCode.lean`, the static scan `Top/Safe/NoClc.lean`
uses): no event of a consistent execution is a cluster launch control request. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

variable {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}

/-- **No event is a cancellation request.** -/
theorem no_clcGet (hX : Consistent l kernel A m X) {i : EvId} {pc : Nat} {sp : Clc.Spec}
    {tg : List Nat} : X.get i ≠ some ⟨pc, .clcIssue sp tg⟩ :=
  fun he => noClcIssue hX ⟨pc, he⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from NoBarArrive.lean
/-! # The kernel has no `bar.arrive`

A static check of the code, for the named-barrier tools that need every arrival to be a
`bar.sync` (`Fact kernel.NoBarArrive`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

/-- **No instruction of the kernel is a `bar.arrive`.** -/
theorem kernel_noBarArrive : kernel.NoBarArrive := by
  unfold Kernel.NoBarArrive
  decide +kernel

@[expose]
instance : Fact kernel.NoBarArrive := ⟨kernel_noBarArrive⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from MmaCollector.lean
/-! # No MMA of the code reuses a collector buffer

A static scan: every `tcgen05.mma` of the code has the collector usage `fill` or `discard` for A
and B, so every issue's `Collectors` reuse nothing and `CollectorSafe` holds
(`collectorSafe_of_scan`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.V5.Cert

noncomputable section

private theorem noReuseCode : kernel.code.all (fun i => noReuseOp i.op) = true := by
  decide +kernel

/-- **No MMA issue reuses a collector buffer.** -/
theorem mmaNoReuse {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}
    (hX : Consistent l kernel A m X) {i : EvId} {dst : Nat} {s : TcMma.OperandSpec}
    {acc : Bool} {mask : List Nat} (hi : X.MmaIssue i dst s acc mask) :
    s.collector.a.reuses = false ∧ s.collector.b.reuses = false :=
  mmaNoReuse_of_scan hX noReuseCode hi

/-- **`CollectorSafe`**: no issue reuses a buffer. -/
theorem collectorSafe_mma {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}
    (hX : Consistent l kernel A m X) : TcMma.CollectorSafe X :=
  collectorSafe_of_scan hX noReuseCode

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

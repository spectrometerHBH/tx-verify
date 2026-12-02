<!-- SPDX-License-Identifier: Apache-2.0 -->

# TxVerify v5 Proof Architecture Guide

This document describes the standard proof architecture for verifying PTX kernels in TxVerify
(**TxVerify v5**). The proof target is the frozen `.ptx` file, regardless of the compiler that
produced it. The public theorem identifies the specification and model assumptions used to
verify that program against the shared Core semantics.

## 1. Design Goals

1. **Minimal handwritten proof volume**: mechanical PTX work (CFG, liveness, straight-line SSA
   evaluation, unrolled-loop families, static UB-class elimination, site-to-object classification)
   uses generated data and reusable reflective checkers in `Lemmas/V5/`.
2. **Minimal edit blast radius (`modcost`) & fast incremental builds**:
   - **Contract-first dependency inversion**: `Protocol/`, `Progress/`, `Top/`, and `Math/` never
     import `Ref/` or `Cert/`. They are parameterized over state-free contract structures in
     `Proof/Contracts.lean`.
   - **Lean 4.35 `module` encapsulation** keeps proof-only imports private. Public signatures
     state the facts clients need, so edits to implementation details can stay local.
   - **Longitudinal `Phase` × Transverse `Ctrl / Addr / Val` stratification** (`Lemmas/V5/Phase.lean`):
     thread proofs use site machines, split sequentially into `Phase`s (`Phase.Traces.seq`)
     and transversely into `Ctrl` (counters/ledgers) → `Addr` (footprints/alignment) → `Val`
     (floating/real values via `Phase.Traces.liftAxis`).

## 2. Kernel layout

This layout shows the V5 dependency boundaries. A kernel may group related proof layers in
fewer files or use different phase names.

```text
Kernels/<K>/
  <k>.ptx                       # Frozen compiler output checked against the generated AST
  Ptx.lean                      # Generated AST (Tools/export_lean.py)
  Spec.lean                     # Reviewed: Pre, Post, kernel := Decoded.kernel
  Assumptions.lean              # Reviewed: scoped hardware/numeric assumptions
  Theorem.lean                  # Reviewed: public import Spec/Assumptions; private import Proof.Correct; public section
  Data/Decoded.lean             # Generated Core decoder cache (certified by Audit/Decode.lean)
  Proof/
    Cert/                       # Generated instruction, register, and path certificates
    Contracts.lean              # Contract records used by the upper layers
    Protocol/                   # Handoffs, object order, and memory lifetimes over contracts
    Progress/                   # Blockers, schedules, and descent over contracts
    Math/                       # Pure Mathlib algebra over Spec (zero Core/Thread imports)
    Top/                        # Kernel-wide goals and correctness assembly
    Ref/
      <Phase_1>/
        Ctrl.lean               # Control counters & event ledgers
        Addr.lean               # Footprints & alignment (private import Ctrl)
        Val.lean                # Floating/real values (private import Ctrl)
        Export.lean             # Phase's contribution to Contracts (private import Ctrl/Addr/Val!)
      ...
    Assembly/                   # Private import Ref/*/Export + Math; builds Contracts instance
    Correct.lean                # Private import Protocol + Progress + Top + Assembly; public section
```

## 3. Shared library and PTX tools

| Category | Role |
| --- | --- |
| [Arith/](../Lemmas/Arith/) | Integer, real, layout, and matrix arithmetic |
| [Exec/](../Lemmas/Exec/) | Execution framing, append lemmas, and causal and object orders |
| [Hw/](../Lemmas/Hw/) | PTX instruction and hardware-resource lemmas |
| [Kernel/](../Lemmas/Kernel/) | Kernel-wide safety, progress, bounds, and results |
| [Protocol/](../Lemmas/Protocol/) | Shared handoff, ring, and memory-region proofs |
| [V5/](../Lemmas/V5/) | Site machines, certificate checkers, and V5 proof interfaces |

| Module / Tool | Role |
| --- | --- |
| `Lemmas/V5/Phase.lean` | `Phase`, `Phase.Traces.seq`, and `Phase.Traces.liftAxis` (`Ctrl` → `Addr` → `Val`) |
| `Lemmas/V5/Contracts.lean` | `CorrectBundle` and `CorrectBundle.toCorrect` compose the four kernel goals |
| `Lemmas/V5/Cert/StaticSafe.lean` | One-shot `decide +kernel` elimination of absent `Unsafe` classes (`noTc`, `noClc`, `noCluster`, `noRegister`, `noCopy`, `noMbarInval`, `noTensorPrefetch`) |
| `Lemmas/V5/Cert/StaticTc.lean` | Kernel-independent `collectorSafe_of_scan`, `guarded_of_scans`, `cpWord_bytes`, `tcSt_value_bytes_of_scan` |
| `Lemmas/V5/Cert/UnrollCheck.lean` | $O(1)$ parameterized unroll-family checker (`checkAll_sound`, `unroll_sound`) |
| [`Lemmas/V5/Protocol/`](../Lemmas/V5/Protocol/) | Mbarrier rings and shared-memory lifetimes |
| [`Tools/ptx_cert/sym_cert.py`](../Tools/ptx_cert/sym_cert.py) | Generates sharded instruction, register, and path certificates from frozen PTX |
| [`Tools/v5_lint.py`](../Tools/v5_lint.py) | Checks contract dependencies, phase rebuild boundaries, encapsulation, heartbeat overrides, proof-module reachability, and pure-PCC certificate and source conventions |
| `Tools/bench_metrics.py` | Tracks handwritten/generated LOC, `maxHeartbeats`, and `modcost` blast-radius deltas |

## 4. Verification commands

```bash
Tools/build.sh --wfail Kernels.<K>.Theorem Kernels.<K>.Audit.Decode
lake env lean Tests/Kernel/Statements.lean
python3 Tools/v5_lint.py <K>
python3 Tools/reading_uses.py --lean
python3 Tools/bench_metrics.py
```

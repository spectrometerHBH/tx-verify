<!-- SPDX-License-Identifier: Apache-2.0 -->

# TxVerify v5 Proof Architecture Guide

This document describes the standard proof architecture for verifying PTX kernels in TxVerify
(**TxVerify v5**). It relies **exclusively on the frozen `.ptx` file** (no frontend compiler
assumptions — CuTeDSL, Gluon, CUTLASS, and TIRx are all treated identically as untrusted PTX
producers) and never modifies `Core/`.

## 1. Design Goals

1. **Minimal handwritten proof volume**: mechanical PTX work (CFG, liveness, straight-line SSA
   evaluation, unrolled-loop families, static UB-class elimination, site-to-object classification)
   is extracted into compact pure-data certificates verified by reusable reflective checkers in
   `Lemmas/V5/`.
2. **Minimal edit blast radius (`modcost`) & fast incremental builds**:
   - **Contract-first dependency inversion**: `Protocol/`, `Progress/`, `Top/`, and `Math/` never
     import `Ref/` or `Cert/`. They are parameterized over state-free contract structures in
     `Proof/Contracts.lean`.
   - **Lean 4.35 `module` encapsulation**: proof implementation modules use `public section`
     (opaque `def`s, signatures only) and private `import` (not `public import`) for proof-only
     dependencies. Editing a proof body or private helper leaves `.olean` unchanged and rebuilds
     only **1 file**.
   - **Longitudinal `Phase` × Transverse `Ctrl / Addr / Val` stratification** (`Lemmas/V5/Phase.lean`):
     threads share one generated site machine, split sequentially into `Phase`s (`Phase.Traces.seq`)
     and transversely into `Ctrl` (counters/ledgers) → `Addr` (footprints/alignment) → `Val`
     (floating/real values via `Phase.Traces.liftAxis`).

## 2. Standard Kernel Layout

```text
Kernels/<K>/
  <k>.ptx                       # Frozen compiler output (trusted source of truth via EXT-IMPORT)
  Ptx.lean                      # Generated AST (Tools/export_lean.py)
  Spec.lean                     # Reviewed: Pre, Post, kernel := Decoded.kernel
  Assumptions.lean              # Reviewed: scoped hardware/numeric assumptions
  Theorem.lean                  # Reviewed: public import Spec/Assumptions; private import Proof.Correct; public section
  Data/Decoded.lean             # Generated Core decoder cache (certified by Audit/Decode.lean)
  Flow/                         # Generated CFG + site-only live (`--site-live-only`) + Decoded-based Code (`--no-alias-root`)
  Cert/                         # Generated pure-data PCC certificates (Thread machine, Block/Unroll/SiteClass)
  Proof/
    Contracts.lean              # ONLY @[expose] boundary in Proof/: state-free contract records
    Protocol/                   # Imports ONLY Spec + Contracts + Lemmas/V5/Protocol/{Arena,Ring}
    Progress/                   # Imports ONLY Spec + Contracts + Lemmas/V5/Progress
    Math/                       # Pure Mathlib algebra over Spec (zero Core/Thread imports)
    Top/                        # StaticSafe (1-line scans) + correct_of_contracts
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

## 3. Shared v5 Library (`Lemmas/V5/`) & PTX Tools (`Tools/`)

| Module / Tool | Role |
| --- | --- |
| `Lemmas/V5/Phase.lean` | `Phase`, `Phase.Traces.seq`, and `Phase.Traces.liftAxis` (`Ctrl` → `Addr` → `Val`) |
| `Lemmas/V5/Contracts.lean` | `CorrectBundle` and `CorrectBundle.toCorrect` dependency-inversion root |
| `Lemmas/V5/Cert/StaticSafe.lean` | One-shot `decide +kernel` elimination of absent `Unsafe` classes (`noTc`, `noClc`, `noCluster`, `noRegister`, `noCopy`, `noMbarInval`, `noTensorPrefetch`) |
| `Lemmas/V5/Cert/StaticTc.lean` | Kernel-independent `collectorSafe_of_scan`, `guarded_of_scans`, `cpWord_bytes`, `tcSt_value_bytes_of_scan` |
| `Lemmas/V5/Cert/UnrollCheck.lean` | $O(1)$ parameterized unroll-family checker (`checkAll_sound`, `unroll_sound`) |
| `Lemmas/V5/Cert/SiteClass.lean` | Decidable static site-to-object / site-to-region classification (`checkSiteTags_sound`) |
| `Lemmas/V5/Protocol/Arena.lean` | Multi-region declarative conflict ordering (`conflictsOrdered_readOnly`, `uniqueWrite`, `iUnion`, `union`) |
| `Tools/ptx_cert/sym_cert.py` | Pure-PTX v5.2 O(N) reflective code/site/static/unroll certificate & semantic-anchor generator |
| `Tools/flow_gen.py --site-live-only` | Emits `live_<pc>` only at sites & cut points (~70% smaller `Flow/Sites`) |
| `Tools/code_table.py --no-alias-root` | Emits `code_<pc>` over `Decoded.kernel` without redundant site aliases |
| `Tools/v5_lint.py` | Enforces dependency inversion, zero cross-phase rebuild leakage, `public section` encapsulation, `0 maxHeartbeats`, and zero unreachable modules |
| `Tools/bench_metrics.py` | Tracks handwritten/generated LOC, `maxHeartbeats`, and `modcost` blast-radius deltas |

## 4. Verification Checklist for Any New Kernel

```bash
Tools/build.sh Kernels.<K>.Theorem Kernels.<K>.Audit.Decode
lake env lean Tests/Kernel/Statements.lean
python3 Tools/v5_lint.py <K>
python3 Tools/reading_uses.py --lean
python3 Tools/bench_metrics.py
```

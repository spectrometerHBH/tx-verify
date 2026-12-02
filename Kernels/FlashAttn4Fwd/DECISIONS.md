# FlashAttention-4 forward decisions

The [kernel overview](README.md) describes the inputs and public results. This record
explains the proof structure and the model choices for this CuTeDSL specialization.
The pre-V5 Flow migration history is preserved in Git at `origin/main` and `15231d6bb`.

## Frozen program and statement

[flash_fwd_sm100.ptx](flash_fwd_sm100.ptx) is the verification target. The
[manifest](manifest.json) pins the upstream revision, toolchain, configuration and
artifact fingerprint. [Ptx.lean](Ptx.lean) contains the generated AST and the
[decoding audit](Audit/) checks its correspondence with the decoded program.

[Spec.lean](Spec.lean) states the supported symbolic shapes, launch, tensor maps,
and initial memory. The frozen program uses FP16 data and computes noncausal dense
attention. Its tiled implementation is related to the real-number reference in
`Post`, with final memory constrained by the output and frame clauses.

[Theorem.lean](Theorem.lean) states safety, progress, termination, and the result
under `Pre` and `Assumptions.all`. It also exports a complete execution and
realizability of the specified result. Those statements identify the Core readings
on which the verification relies.

## Numerical decisions

The [kernel assumption list](Assumptions.lean) uses the real model of attention.
The scope of each arithmetic interpretation is specified by instruction form or site.

- `idealArith` models the FP16 QK and PV MMAs and the listed FP32 operations as exact.
  The packing of probabilities and outputs preserves the finite payloads in this
  model. The proof identifies the corresponding matrix products, row maxima and
  probability values with their real counterparts.
- `approx` models the hardware exponentials and reciprocals as exact on finite
  values. This covers softmax scaling and normalization. The theorem does not give
  a hardware approximation error bound.
- `swExp2` uses [Exp2Template.lean](Assumptions/Exp2Template.lean) to recognize the
  software exponential at 24 sites. The template matches the clamp, the integer and
  fraction split, the cubic, and the exponent adjustment in the decoded program.
  The model assigns the exact exponential to the matched lanes. The assumption
  abstracts the clamp and polynomial approximation as a unit.

The [result proof](Proof/Result/All.lean) uses the actual data read by the MMA,
softmax, correction, and store roles. The reference calculation relates the
online softmax statistics and rescaled output to direct attention.

## Synchronization and address decisions

The two CTAs in a cluster exchange work through shared mbarriers and Tensor Memory.
The assumption list states the specific cases where the proof uses a reading beyond
Core's general rule.

- `clusterMbar` supplies cluster-scope synchronization for the selected
  CTA-scope arrivals and acquires involving the peer CTA. This covers remote shared
  barrier arrivals, multicast commits and completions of paired tensor loads. A
  barrier in the issuing CTA receives no additional edge from this interpretation.
- `peerBit` interprets clearing bit 24 of the shared pointer at six sites as
  naming the same offset in the even CTA of the pair. The even CTA owns the full
  barriers signaled by the paired loads.
- `tcLd` covers the 40 Tensor Memory load sites. The subsequent instructions
  consume the destinations before the next event. The model uses this completion
  for ordering later cell writes and deallocation.
- `commitOrder` covers the last Q-empty commit at pc 995. The odd CTA observes
  a later notification from the same issuing thread. The selected order relates
  that observation to completion of the earlier arrive-on before exit.
- `pollAgree` handles the guarded uniform branches after lane-local mbarrier
  polls. It accounts for the lack of ordering between the individual lane polls
  on the same object, including across rounds.

The [audit](Audit/) checks the instruction evidence, and the
[protocol proofs](Proof/Protocol/) establish facts about the actual dynamic
occurrences. Per-object history and observations supply each ring handoff and
the completion facts for memory lifetime.

## V5 proof composition

The [certificate shards](Proof/Cert/) contain checked data for instruction
lookup, register anchors, and path reasoning. [Exhaustive.lean](Proof/Cert/Exhaustive.lean)
provides the site coverage check. The shared machinery for site machines and
certificate lookup lives in [Lemmas/V5](../../Lemmas/V5/).

[Contracts.lean](Proof/Contracts.lean) and the [interfaces](Proof/Interface/)
provide the language for the obligations discharged by the thread layer.
The [refinements](Proof/Ref/) follow the loader, MMA, softmax, correction and
store roles using V5 trace facts. [Facts.lean](Proof/Facts.lean) collects the
field theorems that the final proof uses.

The [safety proof](Proof/Safety/Kernel.lean) combines static exclusions and
dynamic lifetime and access arguments. [ProgressFacts.lean](Proof/ProgressFacts.lean)
assembles the progress arguments about next events and their blockers.
[Bound/All.lean](Proof/Bound/All.lean) bounds the per-thread activity and
execution size. [Correct.lean](Proof/Correct.lean) combines the four conclusions.

## Validation

```bash
Tools/build.sh --wfail Kernels.FlashAttn4Fwd.Theorem Kernels.FlashAttn4Fwd.Audit.Decode
Tools/build.sh --wfail Tests.Kernel.Statements
python3 Tools/v5_lint.py FlashAttn4Fwd
python3 Tools/reading_uses.py --lean
```

The [shared library decisions](../../Lemmas/DECISIONS.md) describe the proof
boundaries used by these layers. The theorem audit checks the public statements
and the axioms used by the proofs.

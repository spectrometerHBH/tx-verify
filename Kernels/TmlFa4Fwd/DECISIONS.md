# tml-fa4 SM100 forward decisions

The [kernel overview](README.md) describes the launch scope and the public results. This
record explains the current proof structure and the choices made for the frozen program.
The pre-V5 Flow migration history is preserved in Git at `origin/main` and `15231d6bb`.

## Frozen program

The proof checks [full_p16_s1.ptx](full_p16_s1.ptx), the CuTeDSL output for `sm_100a`.
[gen_ptx.py](gen_ptx.py) records the compilation arguments. The archived generation inputs
and the checked artifact have these fingerprints.

| Input or output | Revision or SHA-256 |
| --- | --- |
| [tml-fa4 source](https://github.com/vllm-project/tml-fa4/tree/75765e76a9c2c012c1f6ecd64577eb646eb4d303) | `75765e76a9c2c012c1f6ecd64577eb646eb4d303` |
| [Inkling 2 patch](https://github.com/vllm-project/vllm/blob/d664cd1e96052857aea2aa844eeba571c24758b4/cmake/patches/tml_fa4_inkling2.patch), PR 67325 | `fb911fdc186b875ad434f5f0ddc50922a19f78091a70f5853d79bde1b400767c` |
| Archived `scripts/gen_ptx_inkling2.py` | `3d4d4e19db39247d1d29d0db42f3079eb122b36cc8317f433214971f8fdaadab` |
| `full_p16_s1.ptx` | `45cf1b7068f65ab66ddf3a112994babd3f55e1bc6310ac8338fd431320a8d16c` |

The fixed specialization uses BF16 input and relative bias, FP32 output and LSE, head
dimension 128, causal attention, page size 16, and one split. Within that specialization
[Spec.lean](Spec.lean) expresses runtime ragged lengths, batch, heads, pages, and page-table
bounds. Its storage, tensor-map and launch requirements identify which executions are covered.

## Numerical assumptions

The result states attention and log-sum-exp over real arithmetic. The definitions in
[Assumptions.lean](Assumptions.lean) delimit the instruction forms and positions where
the model uses exact arithmetic.

- `idealArith` covers the BF16 QK and PV MMAs and the listed FP32 scalar, packed,
  maximum and comparison forms. This lets the proof identify products and row statistics
  with the real expressions in the specification.
- `approx` gives finite hardware exponentials and the finite row-sum reciprocal their
  exact functions. The code chooses a nonzero reciprocal operand for the zero-mass case.
  Core's nonfinite rules cover, for example, `exp2(-∞) = 0`.
- `lg2` gives the two LSE logarithm sites exact base-two semantics on positive finite
  inputs. The Core rule handles the remaining inputs including zero.
- `bf16Convert` preserves the finite bias payload on widening and finite probability
  payloads on packing. The proof uses Core's conversion for the negative-infinity mask.
- `swExp2` matches the software exponential template at the selected sites. It models the
  exact exponential on finite values and the zero output for the negative-infinity encoding.
  The masked biased path needs the latter even when a padding row reaches the template.

## Synchronization and input assumptions

The selected assumptions correspond to the code paths that use each reading. Their exact
positions are defined in [Synchronization.lean](Assumptions/Synchronization.lean),
[DelayedTmem.lean](Assumptions/DelayedTmem.lean), and the kernel's assumption list.

- `pollAgree` handles the 44 guarded uniform branches after individual lane polls. The four
  plain branches in the MMA loop have their own control treatment.
- `commitOrder` covers the first Q-empty commit at pc 2537. The loader's tail observes
  the issuing lane's subsequent commit at pc 2541. The assumption supplies the ordering
  for the first-stage notification since that tail does not observe it directly.
- `tcLdDataflow` covers the unbiased score loads and correction rescale loads whose
  register results are consumed before the next relevant event. The output loads have
  explicit waits.
- `delayedTmem` covers the biased scores, where consumption follows a bias wait. Completion
  is available at the first probability store of each round, after the score FMAs consume
  all the loaded values.
- `inputReadOnly` protects the input tensor regions specified in
  [InputReadOnly.lean](Assumptions/InputReadOnly.lean).

[READINGS.md](READINGS.md) records the Core interpretations used in the theorem, including
the rules that connect observed completion and the associated memory order.

## Proof decomposition

The [decoder audit](Audit/) relates [Ptx.lean](Ptx.lean) to the decoded program.
The [sharded certificates](Proof/Cert/) provide site, code, path and register facts against
that program. [Exhaustive.lean](Proof/Cert/Exhaustive.lean) checks site coverage.

[Contracts.lean](Proof/Contracts.lean) and the [interfaces](Proof/Iface/) provide the
facts required by the upper layers. [Machine.lean](Proof/Ref/Machine.lean) and the role
proofs in [Ref](Proof/Ref/) link those facts to concrete V5 thread traces. Startup and the
scheduler recover the assigned work. The loader, MMA, softmax, correction and epilogue
refinements describe what each warp does on that work.

[Protocol](Proof/Protocol/) proves how the roles synchronize. The load-ring proofs
identify the current Q and KV transfers, their matching observed credits, and safe stage
reuse. The Tensor Memory proofs connect the MMA outputs, softmax inputs and probability
stores, and correction loads before reuse and release. Global and shared-memory lifetime
facts constrain the possible writers and sources of the data read by the threads.

[Progress](Proof/Progress/) accounts for named barriers, asynchronous operations, and
descent across blockers. The [result proof](Proof/Top/Result.lean) combines the actual
operand and write facts with [real attention algebra](Proof/Math/). In particular, the
[online recurrence](Proof/Math/Online.lean) relates the blockwise rescaling of mass and
numerator to the direct attention expression, and [LSE](Proof/Math/Lse.lean) connects
the resulting statistics to the stored logarithm.

[Assembly/Main.lean](Proof/Assembly/Main.lean) discharges the proof obligations from
`Pre`. [Theorem.lean](Theorem.lean) exports safety, progress, termination and the result,
along with existence of a complete execution and realizability of the final memory.

## Validation

```bash
Tools/build.sh --wfail Kernels.TmlFa4Fwd.Theorem Kernels.TmlFa4Fwd.Audit.Decode
Tools/build.sh --wfail Tests.Kernel.Statements
python3 Tools/v5_lint.py TmlFa4Fwd
python3 Tools/reading_uses.py --lean
```

The [shared library decisions](../../Lemmas/DECISIONS.md) document the contracts, V5
machines and certificate checks common to the kernels.

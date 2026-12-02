# Shared proof library decisions

The library separates PTX semantics, reusable proof machinery, and kernel-specific evidence.
The current organization follows the [V5 proof architecture](../docs/proof-architecture.md).
The pre-V5 Flow migration history is preserved in Git at `origin/main` and `15231d6bb`.

## Semantic boundary

The frozen PTX identifies the program being verified. The kernel's generated AST is decoded
by Core, and the decoding audit connects the checked program to that AST. Kernel proofs
use that decoded program, including its instruction indices and register identifiers.

[Core](../Core/) defines the execution model, the hypotheses under which it admits a
step, and the meaning of `Correct`. [Assumption](../Assumption/) provides reusable
constructors for explicit model extensions. Reviewing a kernel therefore starts with its
`Spec.lean`, `Assumptions.lean`, and `Theorem.lean`, together with the Core readings named
in the theorem file.

An implementation lemma cannot add a premise to a public theorem. For a given launch,
specification and assumption list, the proof must establish safety, progress, a finite
execution bound, and the result of every complete execution.

## Library layout

| Category | Contents |
| --- | --- |
| [Arith](Arith/) | Integer and real arithmetic, indexing, and matrix fragments |
| [Exec](Exec/) | Consistent execution prefixes, append lemmas, causal and object orders |
| [Hw](Hw/) | Instruction and resource facts for barriers, async operations, registers, and Tensor Memory |
| [Kernel](Kernel/) | Kernel-wide goal interfaces, safety, progress, and existence |
| [Protocol](Protocol/) | Handoffs, object histories, reusable rings, and memory-region ordering |
| [V5](V5/) | Site machines, reflective certificate checks, trace interfaces, and V5 assembly |

The dependencies follow the facts being proved. A byte layout calculation belongs in
[Arith/Matrix](Arith/Matrix/). A lemma that connects a warp's recorded events to that
calculation belongs in the hardware or execution layer.

Ordering is explicit. The execution library provides append and observation lemmas,
including [JointWaits](Exec/Order/JointWaits.lean) for arguments that need the joint wait
relation. The protocol layer derives round and slot relationships from actual records and
their object order. The kernel proof supplies evidence linking each relevant dynamic
instruction to the correct object and round.

## Reflective evidence

[sym_cert.py](../Tools/ptx_cert/sym_cert.py) extracts data from the frozen PTX. A
kernel's `Proof/Cert/` may contain instruction shards, register anchors, paths, and
coverage data. The generator can be rerun with the same input when the PTX changes or when
reviewing provenance.

Lean checks certificate claims against the decoded code. [CodeCert](V5/Cert/CodeCert.lean)
defines the data and checks for instruction and operand information. [ShardLookup](V5/Cert/ShardLookup.lean)
retrieves instruction and path facts from the checked shards. Keeping data definitions
lightweight also limits the dependencies of generated modules.

[StaticSafe](V5/Cert/StaticSafe.lean) discharges relevant unsafe classes when a scan
establishes the absence of the corresponding instructions. The remaining classes require
dynamic evidence such as address containment, lifetime ordering, or initialization before
use. [UnrollCheck](V5/Cert/UnrollCheck.lean) handles regular repeated instruction families
by checking a parameterized form against their occurrences.

## Thread traces and phases

[Machine](V5/Machine.lean) defines the site machine and its soundness obligations. A site
describes the abstract state before an event, the transition for a reported result, and
possible termination. The safety mode determines whether checks are discharged inline
or deferred to separate safety arguments.

[Frame](V5/Frame.lean) relates the per-thread machine to an execution and indexes its
tracked state by event position. [Glue](V5/Glue.lean) composes dispatch, role and sub-role
machines. [Phase](V5/Phase.lean) provides sequential trace composition and supports adding
invariants over the same trace. This lets a proof develop control counters before address
footprints and value invariants.

[NotEvent](V5/NotEvent.lean) classifies operations and relates them to fired events.
This is used both for ruling out events on particular paths and for restricting the next
event to a small class during safety or progress proofs.

## Contracts and composition

A kernel's `Proof/Contracts.lean` states the obligations consumed by its upper proof
layers. Trace evidence and implementation-specific certificate lookups sit below that
interface. Protocol clients can then use closed-form counts, sites and object facts while
the refinement layer proves how they follow from the program.

The [V5 kernel helpers](V5/Kernel/) lift thread facts to execution-wide obligations.
Progress turns concrete pending events into either enabled steps or blockers that descend
in a well-founded order. The bound controls the number of thread events and the environment
stages that can follow them. Safety identifies the reason each reachable undefined
behavior case is impossible.

The result proof connects reads and writes to the specification using observed sources,
ordered memory accesses, and the layout and arithmetic lemmas. For a complete execution,
it identifies the specified output writes and establishes any final-memory frame.

[Goals](Kernel/Goals.lean) and [Correct](Kernel/Correct.lean) provide shared interfaces
for the four obligations. [Existence](Kernel/Existence.lean) supports the completed
execution and realizable result theorems. [CorrectBundle](V5/Contracts.lean) is available
when a kernel assembles its conclusions via a record.

## Validation

The [V5 linter](../Tools/v5_lint.py) checks dependency inversion, phase rebuild
boundaries, proof encapsulation, proof heartbeat settings, proof-module reachability,
and certificate conventions. Its default target set is the kernels with
`Proof/Contracts.lean`.

[Tests/Kernel/Statements.lean](../Tests/Kernel/Statements.lean) audits the public kernel
statements and their axioms. The [reading-use checker](../Tools/reading_uses.py) compares
the declared model readings with those found in the Lean proofs.

```bash
Tools/build.sh --wfail
python3 Tools/v5_lint.py
python3 Tools/reading_uses.py --lean
```

-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashKdaFwd.Assumptions
public import Kernels.FlashKdaFwd.Spec
public import Lemmas.Exec.Execution.NoBarArrive
public import Lemmas.Exec.Execution.NoTma
import Lemmas.V5.Cert.StaticSafe
import Lemmas.V5.Domain.Ops
import Lemmas.V5.Domain.Trace
import Lemmas.V5.SafetyKit
public import Lemmas.Hw.CtaBarrier.CtaBarrierFault
public import Lemmas.Kernel.Goals
public import Lemmas.Kernel.SharedLifetime
import Lemmas.V5.Protocol.SharedLife
public import Lemmas.Protocol.PairTmaRing.Hyp
import Lemmas.Protocol.FirstPublished
import Kernels.FlashKdaFwd.Proof.Protocol.Layout
public import Core.Sync.Aligned
public import Lemmas.Arith.Matrix.Mma
public import Lemmas.Protocol.RegionOrder
public import Lemmas.Exec.Order.Order
public import Lemmas.Kernel.Memory
public import Lemmas.Hw.Tcgen05.MemFloat
public import Lemmas.Kernel.Existence

public section

/-! # The safety classes that the decoded program excludes

`Correct.safe` asks that no consistent execution is `Unsafe`, a disjunction of 28 classes of
undefined behaviour (`Core/Assembly/Execution.lean`). Fourteen of them cannot occur in this
kernel for a reason that is visible in its 3,836 decoded instructions alone, without following
any thread. This file proves those fourteen, each from one evaluated scan of the code.

It also provides the scans that the remaining classes use: no `bar.arrive` (`noBarArrive`), no
mbarrier invalidation (`noMbarInval`), no linear copy (`noCopy`), no tensor prefetch
(`noTensorPrefetch`), and that the read-only assumption on the packed-offsets array is the only
assumption of the kernel that declares undefined behaviour (`noAssumptionUb`).

The scans are over `kernel.code` (`Spec.lean`: `kernel` abbreviates the decoded program). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Top
open PTX PTX.V5.Cert

variable {L : Launch} {mem0 : Mem0} {A : List Assumption} {X : Execution}

/-! ## No Tensor Core instruction -/

private theorem noTcCode : kernel.code.all (fun ins => !tcAnyOp ins.op) = true := by
  decide +kernel

/-- **No event of the kernel is a Tensor Core (`tcgen05`) event.** -/
theorem noTc (hX : Consistent L kernel A mem0 X) : X.NoTc :=
  noTc_of_scan hX noTcCode

/-- ERR-TMEM-READ-SOURCE: no Tensor Memory read needs a source. -/
theorem noTmemSource (hX : Consistent L kernel A mem0 X) : ¬ TcMma.SourceUnsafe L A X :=
  fun h => h (noTc hX).sourceSafe

/-- ERR-TMEM-RESOURCE: the Tensor Memory allocator has no request. -/
theorem noTmemResource (hX : Consistent L kernel A mem0 X) : ¬ Tmem.Pair.ResourceUnsafe L X :=
  (noTc hX).not_resourceUnsafe hX.tmemPair

/-- ERR-TMEM-NOT-RELEASED: nothing is allocated, so nothing is left allocated. -/
theorem noTmemRelease (hX : Consistent L kernel A mem0 X) : ¬ Tmem.Pair.ReleaseUnsafe L X :=
  (noTc hX).not_releaseUnsafe hX.tmemPair

/-- ERR-TMEM-ACCESS: no Tensor Memory access. -/
theorem noTmemAccess (hX : Consistent L kernel A mem0 X) : ¬ Tmem.Pair.AccessUnsafe L X :=
  (noTc hX).not_accessUnsafe

/-- ERR-TC-COMMIT: no `tcgen05.commit`. -/
theorem noTcCommit (hX : Consistent L kernel A mem0 X) : ¬ TcCommitUnsafe L X :=
  fun ⟨_, _, hc, _⟩ => (noTc hX).not_commit hc

/-- ERR-TMEM-RACE (writes): no Tensor Memory write. -/
theorem noTmemWrites (hX : Consistent L kernel A mem0 X) : ¬ TcMma.WritesUnsafe L X :=
  (noTc hX).not_writesUnsafe

/-- ERR-TC-MMA: no Tensor Core multiply-accumulate and no `tcgen05.cp`. -/
theorem noTmemInstruction (hX : Consistent L kernel A mem0 X) :
    ¬ TcMma.InstructionUnsafe L A X :=
  (noTc hX).not_instructionUnsafe

/-- ERR-TMEM-RACE (reads): no Tensor Memory read. -/
theorem noTmemReads (hX : Consistent L kernel A mem0 X) : ¬ TcMma.ReadsUnsafe L X :=
  (noTc hX).not_readsUnsafe

/-! ## No cluster launch control, cluster barrier or register request -/

private theorem noClcCode : kernel.code.all (fun ins => !Scan.clcOp ins.op) = true := by
  decide +kernel

/-- No cluster-launch-control request is issued. -/
theorem noClcIssue (hX : Consistent L kernel A mem0 X) {i : EvId} {s : Clc.Spec}
    {targets : List Nat} (hi : X.ClcIssue i s targets) : False := by
  obtain ⟨_, he⟩ := hi
  exact noClcIssue_of_scan hX noClcCode he

/-- ERR-CLC-REQUEST-AFTER-FAILURE: there is no request. -/
theorem noClcUnsafe (hX : Consistent L kernel A mem0 X) : ¬ ClcUnsafe L X :=
  noClcUnsafe_of_scan hX noClcCode

private theorem noClusterCode : kernel.code.all (fun ins => !clusterOp ins.op) = true := by
  decide +kernel

/-- No event is a cluster barrier operation (`barrier.cluster`). -/
theorem noClusterEvent (hX : Consistent L kernel A mem0 X) {i : EvId} {pc : Nat}
    {op : ClusterOp} (he : X.get i = some ⟨pc, .cluster op⟩) : False :=
  noClusterEvent_of_scan hX noClusterCode he

/-- ERR-CLUSTER-BARRIER: no cluster barrier event occurs. -/
theorem noClusterFault (hX : Consistent L kernel A mem0 X) : ¬ ClusterFault L X :=
  noClusterFault_of_scan hX noClusterCode

private theorem noRegisterCode : kernel.code.all (fun ins => !setMaxRegOp ins.op) = true := by
  decide +kernel

/-- No event is a `setmaxnreg` request. -/
theorem noRegisterEvent (hX : Consistent L kernel A mem0 X) {i : EvId} {pc : Nat} {inc : Bool}
    {n inst : Nat} (he : X.get i = some ⟨pc, .setMaxReg inc n inst⟩) : False :=
  noRegisterEvent_of_scan hX noRegisterCode he

/-- ERR-SETMAXNREG: there is no register request. -/
theorem noRegister (hX : Consistent L kernel A mem0 X) : ¬ SetMaxNReg.UnsafeAt A L X :=
  noRegisterUnsafe_of_scan hX noRegisterCode

/-! ## Copies, invalidations, prefetches and the form of the tensor stores -/

private theorem noCopyCode : kernel.code.all (fun ins => !bulkOp ins.op) = true := by
  decide +kernel

/-- **No linear asynchronous copy** (`cp.async`, `cp.async.bulk` without a tensor map) is
issued: every copy of the kernel goes through a tensor map. -/
theorem noCopy (hX : Consistent L kernel A mem0 X) (i : EvId) (s : AsyncCopy.Spec) :
    ¬ X.Copy i s :=
  noCopy_of_scan hX noCopyCode

private theorem noInvalCode : kernel.code.all (fun ins => !invalOp ins.op) = true := by
  decide +kernel

/-- **No mbarrier is invalidated**: an initialized mbarrier object lives until its CTA ends. -/
theorem noMbarInval (hX : Consistent L kernel A mem0 X) (v : EvId) (m : Loc) :
    ¬ X.MbInval v m :=
  noMbarInval_of_scan hX noInvalCode

private theorem noPrefetchCode :
    kernel.code.all (fun ins => !tensorPrefetchOp ins.op) = true := by
  decide +kernel

/-- **No tensor prefetch** is issued. -/
theorem noTensorPrefetch (hX : Consistent L kernel A mem0 X) {i : EvId} {address : Nat}
    {s : TensorPrefetch.Spec} (hi : X.TensorPrefetchIssue i address s) : False :=
  noTensorPrefetch_of_scan hX noPrefetchCode hi

/-- A tensor store instruction is a plain tile write: no reduction, no gather. -/
private def plainTileStore : Op → Bool
  | .cpTensorStore _ _ _ _ _ .tile none => true
  | op => !V5.Domain.tensorStoreOp op

private theorem plainTileStoreCode : kernel.code.all (fun i => plainTileStore i.op) = true := by
  decide +kernel

/-- **Every issued tensor store is a valid tile write without a reduction.** The kernel's 32
tensor stores (16 of an output tile, 16 of the final state) copy bytes; none adds to memory. -/
theorem tensorStore_form (hX : Consistent L kernel A mem0 X) {i : EvId} {addr : Nat}
    {s : TensorStore.Spec} (hi : X.TensorStoreIssue i addr s) :
    TensorStore.Valid (i.1 / L.block) s ∧ s.rows = none ∧ s.reduce = none := by
  obtain ⟨_, he⟩ := hi
  rcases get_source hX he with ⟨_, hf⟩ | ⟨_, ins, _, _, hCode, hf⟩
  · cases hf
  have hop := V5.Domain.fires_tensorStore_op hf rfl
  have hs := List.all_eq_true.mp plainTileStoreCode ins (List.mem_of_getElem? hCode)
  cases hIns : ins.op <;> simp [hIns, V5.Domain.tensorStoreOp] at hop
  case cpTensorStore map cs r off policy mode reduce =>
    cases mode <;> cases reduce <;> simp [hIns, plainTileStore, V5.Domain.tensorStoreOp] at hs
    rw [hIns] at hf
    exact V5.Domain.fires_cpTensorStore_form hf addr s rfl

/-- ERR-REDUCTION-NO-RULE: no tensor store reduces and there is no linear copy. -/
theorem noTensorStoreUnsafe (hX : Consistent L kernel A mem0 X) : ¬ TensorStoreUnsafe A X := by
  rintro (⟨i, o, red, _, _, ho, hRed, _⟩ | hCopy)
  · obtain ⟨⟨address, hi⟩, _⟩ := hX.store i o ho
    change o.spec.reduce = some red at hRed
    rw [(tensorStore_form hX hi).2.2] at hRed
    cases hRed
  · exact TensorStore.not_copyReduceNoRule_of_none
      (fun i s hi => (noCopy hX i s hi).elim) hCopy

/-! ## Guards and polls -/

private theorem noUniformGuards :
    (kernel.code.all fun ins => !V5.Domain.laneCompared ins) = true := by decide +kernel

/-- ERR-NONUNIFORM-GUARD: no instruction whose guard (or branch index) the lanes of a warp must
agree on is guarded. Every `elect.sync`, `shfl.sync`, warp matrix instruction, `bar.sync` and
`bra.uni` of the kernel is unguarded. -/
theorem noWarpDivergent : ¬ WarpDivergent L kernel A X :=
  V5.noWarpDivergent_of_flags noUniformGuards

/-- The positions of the ten `mbarrier.try_wait` instructions, read off the code. -/
private def pollPcs : List Nat :=
  (kernel.code.zipIdx.filter fun x => V5.Domain.pollOp x.1.op).map (·.2)

private theorem pollPcs_all : V5.Domain.OpPcsFast kernel.code V5.Domain.pollOp pollPcs = true := by
  decide +kernel

private theorem pollPcs_loops : V5.Domain.waitLoopPcs kernel pollPcs = true := by
  decide +kernel

/-- **Every poll is a canonical spin**: the event of a `mbarrier.try_wait` is at one of the ten
poll instructions, each of which heads a wait loop of the CUTLASS shape. -/
theorem poll_canonical (hX : Consistent L kernel A mem0 X) {i : EvId} {pc q : Nat} {m : Loc}
    {ok acq : Bool} {sc : MbarScope} (he : X.get i = some ⟨pc, .wait m q ok acq sc⟩) :
    ∃ exit, kernel.CanonicalSpin pc exit := by
  rcases get_source hX he with ⟨_, hf⟩ | ⟨t, ins, o, -, hc, hf⟩
  · cases hf
  obtain ⟨p, b, off, par, a, s, ho⟩ := V5.Domain.fires_poll_op hf rfl
  exact V5.Domain.canonicalSpin_of_waitLoopPcs pollPcs_all pollPcs_loops hc ho

/-- ERR-POLL-SHAPE: every poll is a canonical spin. -/
theorem noPollShapeUnsafe (hX : Consistent L kernel A mem0 X) : ¬ PollShapeUnsafe kernel X := by
  rintro ⟨i, pc, m, q, ok, acq, sc, he, hn, _⟩
  exact hn (poll_canonical hX he)

/-! ## Barriers: the form of the instructions -/

/-- The kernel has `bar.sync` only, no `bar.arrive`. -/
theorem noBarArrive : kernel.NoBarArrive := by
  unfold Kernel.NoBarArrive
  decide +kernel

instance : Fact kernel.NoBarArrive := ⟨noBarArrive⟩

/-! ## Assumptions -/

/-- **Only the read-only assumption on the packed-offsets array declares undefined behaviour**
(a write of a byte of that array). The other five assumptions of `Assumptions.all` have no `ub`
clause. -/
theorem noAssumptionUb (hInput : ¬ Assumptions.inputReadOnly.ub L mem0 X) :
    ¬ ∃ a ∈ Assumptions.all, a.ub L mem0 X := by
  rintro ⟨a, ha, hu⟩
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hu
  · exact hu
  · exact hu
  · exact hu
  · exact hu
  · exact hInput hu

end PTX.Kernels.FlashKdaFwd.Proof.Top

end

public section

/-! # Safety by class, from stated premises (top-level skeleton)

`Correct.safe` asks that no consistent execution of the kernel is `Unsafe`
(`Core/Assembly/Execution.lean`): a disjunction of 28 classes of undefined behaviour. This file
is the fixed dispatcher over those classes. Fourteen classes are closed by the decoded program
alone (`Top/Static.lean`). The other fourteen are derived here, with the library lemma of each
class, from a structure of premises about one consistent execution, `SafetyFacts`. Each field
of the structure is one kernel-specific fact, stated in the vocabulary of the trusted model
(events, footprints, orders), so that it can be proved on its own from the thread layer (what
every event of a thread looks like) or from the protocol layer (which accesses are ordered).
`Top/Wire.lean` and `Top/Final.lean` fill the structure from the contracts of the layers
below.

Words used below. A *CTA* is one thread block: 192 threads, of which threads 0 to 127 (four
warps) are the *compute* threads, 128 to 159 the *load* warp and 160 to 191 the *store* warp. A
*lane* is a thread's index in its warp of 32 threads. An *mbarrier* is an 8-byte synchronization
object in shared memory; the kernel has eleven per CTA, at the offsets `98304 + 8 j` (`j < 11`)
of its shared-memory window, after 98304 bytes of data. *TMA* is the hardware copy engine: a
*tensor load* copies a box of a global tensor into shared memory and a *tensor store* copies
shared memory into a global tensor, both asynchronously. A *tile* is 16 consecutive tokens of
the CTA's sequence. An *intent* (`Execution.Intent`) is a memory access with its footprint,
whether already performed or still pending in an issued asynchronous operation.

The classes and the premises they use:

| class of `Unsafe` | library lemma | premises |
| --- | --- | --- |
| `HasUb` | (per role) | `computeNoUb`, `loadNoUb`, `storeNoUb` |
| `Unalloc` | (direct) | the five frames |
| `Race`, `Mixed` | `ConflictsOrdered.no_race`, `.no_mixed` | `accOrdered`, `bufOrdered`, frames |
| `BarMismatch` | `Protocol.noBarMismatch_of_schedule` | `barShape` |
| `CtaBarFault` | `not_ctaBarFault` | `barShape` |
| `AlignedMismatch` | `noAlignedMismatch_of_schedule` | the four schedule fields |
| `TmaUnsafe` | `objectPublished_of_first` | the three mbarrier history fields, frames |
| `MbarUninit` | (direct) | `mbarInitBefore` |
| assumption `ub` | (direct) | `writeFrame` |
| `SharedLifetimeUnsafe` | `V5.sharedLifetime_of_cta_local_thread` | `sharedOwn`, `asyncFinished` |
| `TensorUnsafe` | `TensorCopy.CopyOk.writes` | `loadFill` |
| `TensorAllocationUnsafe` | (direct) | `loadBounds`, `storeBounds` |
| `MatrixUnsafe` | `WarpMatrix.mma_ne_error` | `mmaOperands` |

The frames are `memSpaces`, `sharedFrame`, `globalReadFrame`, `writeFrame`, `globalWriteOnce` and
`mbarFrame`; the schedule fields are `barShape`, `wholeBars`, `matrixShape` and `matrixCount`;
the mbarrier history fields are `mbarInitFirst`, `mbarPublished` and `mbarFaultFree`.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Top
open PTX Recurrence

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-! ## The schedules of the barrier and matrix instructions -/

/-- The sequence that the CTA of thread `g` works on: the kernel reads it as `%ctaid.x`, which
`Pre.clusterPlaces` makes the CTA number modulo the number of sequences. -/
@[expose]
def seqOf (P : Params) (L : Launch) (g : Nat) : Nat := g / L.block % P.sequences

/-- The number of tiles of the sequence of thread `g`'s CTA: the trip count of the tile loop. -/
@[expose]
def tilesOf (P : Params) (L : Launch) (g : Nat) : Nat := tiles (P.length (seqOf P L g))

/-- The positions of the `bar.sync 0` instructions (barrier 0, the whole CTA), in code order. -/
@[expose]
def wholeBarPcs : List Nat :=
  (kernel.code.zipIdx.filter fun x => match x.1.op with | .barSync .. => true | _ => false).map
    (·.2)

/-- The positions of the `bar.sync id, count` instructions (a named barrier among a stated
number of threads), in code order. -/
@[expose]
def namedBarPcs : List Nat :=
  (kernel.code.zipIdx.filter fun x => match x.1.op with | .barSyncN .. => true | _ => false).map
    (·.2)

/-- The warp matrix instructions (`ldmatrix`, `stmatrix`, `movmatrix`, `mma.sync`) of the code,
in code order: position and operation. All of them are in the body of the tile loop, which has
no branch between the first and the last of them. -/
@[expose]
def matrixSites : List (Nat × MatrixOp) :=
  kernel.code.zipIdx.filterMap fun x => match x.1.op with
    | .matrix m => some (x.2, m.op)
    | _ => none

/-- The kernel has nine `bar.sync 0`, six of them before its one named barrier, which is in the
tile loop of the compute threads. -/
theorem barSites_shape : wholeBarPcs.length = 9 ∧ namedBarPcs.length = 1 ∧
    (wholeBarPcs.filter (· < namedBarPcs.getD 0 0)).length = 6 := by
  decide +kernel

/-- The kernel has 182 warp matrix instructions. -/
theorem matrixSites_length : matrixSites.length = 182 := by decide +kernel

/-- Every `bar.sync 0` is an aligned instruction (the PTX form `bar.sync` is
`barrier.sync.aligned`), so its events are the ones the exit clause of ERR-ALIGNED-MISMATCH
counts (`Kernel.isAlignedCtaBar`). -/
theorem wholeBars_aligned : wholeBarPcs.all kernel.alignedAt = true := by decide +kernel

/-- Every warp-level multiply-accumulate of the code is the form
`mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32` (`WarpMatrix.mma16`), the one form that
the library's value lemmas cover. -/
theorem matrixSites_mma : matrixSites.all (fun x => match x.2 with
    | .mma s => decide (s = WarpMatrix.mma16)
    | _ => true) = true := by
  decide +kernel

/-- **The barrier schedule**: the position, barrier id and thread count of the `k`-th barrier
event of thread `g` (counting from zero). Every thread arrives nine times on barrier 0 with the
whole CTA: six times before the tile loop and three times after it. A compute thread also
arrives once per tile, between the sixth and the seventh of these, on barrier 8 with the 128
compute threads. -/
@[expose]
def barSchedule (P : Params) (L : Launch) (g k : Nat) : Nat × Nat × Option Nat :=
  if g % L.block < 128 then
    if k < 6 then (wholeBarPcs.getD k 0, 0, none)
    else if k < 6 + tilesOf P L g then (namedBarPcs.getD 0 0, 8, some 128)
    else (wholeBarPcs.getD (k - tilesOf P L g) 0, 0, none)
  else (wholeBarPcs.getD k 0, 0, none)

/-- The number of warp matrix events of thread `g` in a complete run: 182 per tile for a compute
thread, none for the load and store warps. -/
@[expose]
def matrixTotal (P : Params) (L : Launch) (g : Nat) : Nat :=
  if g % L.block < 128 then 182 * tilesOf P L g else 0

/-- Two lanes of a warp have one barrier schedule: they are both compute threads or both not,
and their CTA has one sequence. -/
theorem barSchedule_sameWarp {g h : Nat} (hw : SameWarp L g h) :
    barSchedule P L g = barSchedule P L h := by
  obtain ⟨⟨-, -, hc⟩, hq⟩ := hw
  funext k
  unfold barSchedule tilesOf seqOf
  rw [hc]
  by_cases hg : g % L.block < 128
  · rw [ite_eq_left hg, ite_eq_left (show h % L.block < 128 by omega)]
  · rw [ite_eq_right hg, ite_eq_right (show ¬ h % L.block < 128 by omega)]

/-- Two lanes of a warp have one matrix total. -/
theorem matrixTotal_sameWarp {g h : Nat} (hw : SameWarp L g h) :
    matrixTotal P L g = matrixTotal P L h := by
  obtain ⟨⟨-, -, hc⟩, hq⟩ := hw
  unfold matrixTotal tilesOf seqOf
  rw [hc]
  by_cases hg : g % L.block < 128
  · rw [ite_eq_left hg, ite_eq_left (show h % L.block < 128 by omega)]
  · rw [ite_eq_right hg, ite_eq_right (show ¬ h % L.block < 128 by omega)]

/-- A scheduled barrier is barrier 0 of the whole CTA or barrier 8 of 128 threads: the barrier
id determines the count. -/
theorem barSchedule_count (P : Params) (L : Launch) (g k : Nat) :
    (barSchedule P L g k).2 = (0, none) ∨ (barSchedule P L g k).2 = (8, some 128) := by
  unfold barSchedule
  split_ifs <;> simp

/-! ## The premises -/

/-- **The kernel-specific facts about one consistent execution `X` from which every class of
`Unsafe` that the decoded program does not exclude is derived.** One group of fields per class;
some fields serve several classes. -/
structure SafetyFacts (P : Params) (L : Launch) (mem0 : Mem0) (X : Execution) : Prop where
  -- ERR-UNDEFINED-INSTRUCTION (`HasUb`), one field per role. A thread makes an
  -- undefined-behaviour event when an instruction faults: a register read before it is written, an
  -- operand of the wrong kind or width, a misaligned address, a floating instruction on a value
  -- that is no finite number of its format, received bytes that do not form a value, an executed
  -- `brkpt`.
  /-- No compute thread (index below 128 in its CTA) makes an undefined-behaviour event. -/
  computeNoUb : ∀ g k pc f, g % L.block < 128 → X.get (g, k) ≠ some ⟨pc, .ub f⟩
  /-- No thread of the load warp (index 128 to 159) makes an undefined-behaviour event. -/
  loadNoUb : ∀ g k pc f, 128 ≤ g % L.block → g % L.block < 160 →
    X.get (g, k) ≠ some ⟨pc, .ub f⟩
  /-- No thread of the store warp (index 160 and above) makes an undefined-behaviour event. -/
  storeNoUb : ∀ g k pc f, 160 ≤ g % L.block → X.get (g, k) ≠ some ⟨pc, .ub f⟩
  -- The memory frames: where the accesses of the kernel lie. They serve ERR-UNALLOCATED-ACCESS,
  -- the race classes, the mbarrier lifetime class and the read-only assumption.
  /-- Every access, of a thread or of an asynchronous operation, pending or performed, is to
  shared or to global memory: the kernel uses no local and no constant memory. -/
  memSpaces : ∀ e a, X.MemTouches e a → a.loc.space = .shared ∨ a.loc.space = .global
  /-- Every access to shared memory is to the data part (the first 98304 bytes) of the
  shared-memory window of the issuing thread's own CTA. The mbarrier objects lie behind it. -/
  sharedFrame : ∀ e a, X.MemTouches e a → a.loc.space = .shared →
    a.loc.cta = e.issuer.1 / L.block ∧ P.sharedBase ≤ a.loc.addr ∧
      a.loc.addr + a.size ≤ P.sharedBase + 98304
  /-- Every byte of global memory that is read (by a load of the packed-offsets array or by the
  source read of a tensor load) is allocated and is no output byte and no final-state byte: the
  kernel reads only its inputs. -/
  globalReadFrame : ∀ e a l, X.MemTouches e a → ¬ X.Intent e a true → a.Covers l →
    l.space = .global → mem0 l ≠ none ∧ ¬ P.OutputByte l ∧ ¬ P.StateByte l
  /-- Every byte of global memory that some operation writes or will write (a store of the
  partial last tile, a byte of a tensor store) is an output byte of a token of the batch or a
  byte of the final state. -/
  writeFrame : ∀ w a l, X.Intent w a true → a.Covers l → l.space = .global →
    P.OutputByte l ∨ P.StateByte l
  /-- No byte of global memory has two writers: two write intents that cover one global byte are
  one access. (Different CTAs write different rows of the output and different planes of the
  final state; the tiles of one CTA write different tokens; the sixteen stores of a tile write
  different features; the slots of one store write different bytes.) -/
  globalWriteOnce : ∀ e f a b l, X.Intent e a true → X.Intent f b true → a.Covers l →
    b.Covers l → l.space = .global → e = f
  /-- Every mbarrier that an event names (an initialization, an arrival, a poll, the completion
  object of a tensor load) is one of the eleven mbarriers of the event's own CTA. -/
  mbarFrame : ∀ e m, X.UsesMbar e m → m.space = .shared ∧ m.cta = e.1 / L.block ∧
    ∃ j < 11, m.addr = P.sharedBase + 98304 + 8 * j
  -- ERR-DATA-RACE and ERR-MIXED-SIZE in shared memory.
  /-- Conflicting accesses of a byte of the bfloat16 state copy `state_acc` (the first 32768
  bytes of the window) are ordered: the conversion loop writes it, three CTA barriers later each
  compute lane reads and writes its own sixteen 16-byte rows with `ldmatrix` and `stmatrix`. -/
  accOrdered : ConflictsOrdered L X fun l => l.space = .shared ∧ l.addr < P.sharedBase + 32768
  /-- Conflicting accesses of a byte of the buffer region (from byte 32768 of the window: the
  FP32 state buffer, which shares its storage with the three input stages and the two output
  stages) are ordered: by the state mbarrier and CTA barriers in the prologue, by the load
  pipeline and the store pipeline with their proxy fences in the tile loop, and by CTA barriers,
  a proxy fence and the group wait in the epilogue. -/
  bufOrdered : ConflictsOrdered L X fun l => l.space = .shared ∧ P.sharedBase + 32768 ≤ l.addr
  -- ERR-BARRIER-MISMATCH, ERR-CTA-BARRIER and the barrier part of ERR-ALIGNED-MISMATCH.
  /-- Every barrier event of a thread is at the position and has the barrier id and thread count
  that `barSchedule` gives for its ordinal among the thread's barrier events. -/
  barShape : ∀ g k pc id cnt mode, X.get (g, k) = some ⟨pc, .bar id cnt mode⟩ →
    (pc, id, cnt) = barSchedule P L g (((X.tr g).take k).countP Execution.isBar)
  /-- A thread arrives at most nine times on the whole-CTA barrier, and exactly nine times if it
  exits: no thread leaves while another still waits for it at a `bar.sync 0`. -/
  wholeBars : ∀ g, (X.tr g).countP kernel.isAlignedCtaBar ≤ 9 ∧
    ∀ j pc, X.get (g, j) = some ⟨pc, .exit⟩ → (X.tr g).countP kernel.isAlignedCtaBar = 9
  -- The matrix part of ERR-ALIGNED-MISMATCH, and ERR-WARP-MATRIX.
  /-- The `n`-th warp matrix event of a thread is at the `n mod 182`-th matrix instruction of
  the code and has its operation: the tile loop runs the 182 instructions in code order. -/
  matrixShape : ∀ g k pc op own recv, X.get (g, k) = some ⟨pc, .matrix op own recv⟩ →
    matrixSites[((X.tr g).take k).countP isMatrix % 182]? = some (pc, op)
  /-- A thread makes at most `matrixTotal` matrix events, and exactly that many if it exits: no
  lane leaves the tile loop while another lane of its warp is still at a matrix instruction. -/
  matrixCount : ∀ g, (X.tr g).countP isMatrix ≤ matrixTotal P L g ∧
    ∀ j pc, X.get (g, j) = some ⟨pc, .exit⟩ → (X.tr g).countP isMatrix = matrixTotal P L g
  /-- In every instance of a warp-level multiply-accumulate (all 32 lanes of a warp at their
  `n`-th matrix event, an `mma`), the instruction is the bf16 `m16n8k16` form and the registers
  the lanes contribute hold real matrices: the A and B registers are packed pairs of bfloat16
  payloads, and a C register is an FP32 payload or the zero word (`WarpMatrix.Operands`). -/
  mmaOperands : ∀ w n pc s parts, laneOf L w = 0 →
    WarpMatrix.WarpInstance X w n pc (.mma s) parts →
    s = WarpMatrix.mma16 ∧ ∃ ra rb rc a b c, WarpMatrix.Operands ra rb rc a b c ∧
      ∀ l < 32, parts l = WarpMatrix.mmaParts ra rb rc l
  -- ERR-OBJECT-LIFETIME (`TmaUnsafe`) and ERR-MBAR-UNINITIALIZED (`MbarUninit`).
  /-- The history of every mbarrier object that has a record starts with its one fault-free
  initialization. -/
  mbarInitFirst : ∀ m, X.objects m ≠ [] → ∃ c, PairTmaRing.InitFirst X m c
  /-- The initialization of an mbarrier is published to the issuer of every other record of
  its history (an arrival, a poll, the completion of a tensor load). -/
  mbarPublished : ∀ m e c, X.MbInit e m c → ∀ s ∈ X.objects m, (∀ n, s.action ≠ .init n) →
    InitPublished L X e s.id.issuer m
  /-- No record of an mbarrier history other than an initialization faults: no arrival
  underflows the pending count, none comes before its phase was observed, and the byte counts
  of the tensor loads of a phase add up to the expected count. -/
  mbarFaultFree : ∀ m r, r ∈ X.objects m → (∀ n, r.action ≠ .init n) → r.fault = none
  /-- Every event that names an mbarrier and is not an initialization of it comes, in the
  causal order of the memory model, after an initialization of that mbarrier. -/
  mbarInitBefore : ∀ e m, X.UsesMbar e m → (∀ count, ¬ X.MbInit e m count) →
    ∃ i count, X.MbInit i m count ∧ baseCausality L X i e
  -- ERR-SHARED-LIFETIME.
  /-- Every use of shared memory, by a thread or by an asynchronous stage, is of the shared
  memory of the issuing thread's own CTA. -/
  sharedOwn : ∀ e c, SharedUse L X e c → c = e.issuer.1 / L.block
  /-- Once all threads of a CTA have exited, every asynchronous use of its shared memory (each
  byte write and the completion of a tensor load, the end of the source reads of a tensor
  store) has occurred and completed before the exit of one of its threads. -/
  asyncFinished : ∀ i p c, SharedUse L X (.async i p) c → CtaExited L X c →
    SharedFinished L kernel Assumptions.all X (.async i p) c
  -- ERR-TENSOR-FILL-VALUE and ERR-TENSOR-LARGE-OOB.
  /-- Every tensor load goes through a map that fills out-of-bounds elements with zero and
  whose elements are not 64-bit floats (the nine load maps of `Pre` are bf16 or f32). -/
  loadFill : ∀ i address s, X.TensorIssue i address s →
    s.descriptor.fill = .zero ∧ s.descriptor.format ≠ .f64
  /-- A tensor load that selects an out-of-bounds element through a large-class map is a load
  of the values `v` or of the gate logits `beta`, the two arrays for which `Pre` supplies the
  device's backing. -/
  loadBounds : ∀ i address s, X.TensorIssue i address s →
    TensorHasOob s.descriptor s.origin s.rows → s.descriptor.allocationClass = .large →
    (s.descriptor.base = P.valuesBase ∧ P.allocation 0 = .large) ∨
      (s.descriptor.base = P.logitsBase ∧ P.allocation 1 = .large)
  /-- No tensor store selects an out-of-bounds element. -/
  storeBounds : ∀ i address s, X.TensorStoreIssue i address s →
    ¬ TensorHasOob s.descriptor s.origin s.rows

/-! ## Global memory: the ranges of the output and of the final state -/

/-- A token of a sequence of the batch is one of the `T_total` tokens. -/
theorem firstToken_add_lt {length : ℕ → ℕ} {n s t : ℕ} (hs : s < n) (ht : t < length s) :
    firstToken length s + t < firstToken length n := by
  have h1 : firstToken length (s + 1) = firstToken length s + length s := by
    unfold firstToken
    rw [Finset.sum_range_succ]
  have h2 : firstToken length (s + 1) ≤ firstToken length n := by
    unfold firstToken
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  omega

/-- An output byte is a byte of the array `out`. -/
theorem outputByte_range {l : Loc} (h : P.OutputByte l) :
    ∃ k < P.tokenBytes, l = ⟨.global, 0, P.outputBase + k⟩ := by
  obtain ⟨s, hs, hd, hhd, t, ht, v, k, hk, rfl⟩ := h
  have htok := firstToken_add_lt hs ht
  have hv := v.isLt
  have h1 : (firstToken P.length s + t) * P.heads + hd + 1 ≤
      firstToken P.length P.sequences * P.heads := by
    have h2 : (firstToken P.length s + t + 1) * P.heads ≤
        firstToken P.length P.sequences * P.heads := Nat.mul_le_mul_right _ (by omega)
    have h3 : (firstToken P.length s + t + 1) * P.heads =
        (firstToken P.length s + t) * P.heads + P.heads := by ring
    omega
  refine ⟨256 * ((firstToken P.length s + t) * P.heads + hd) + 2 * v.val + k, ?_, ?_⟩
  · unfold Params.tokenBytes Params.total
    omega
  · simp only [Params.outLoc, Loc.at, Loc.mk.injEq, true_and]
    omega

/-- A final-state byte is a byte of the final-state array. -/
theorem stateByte_range {l : Loc} (h : P.StateByte l) :
    ∃ k < P.stateBytes, l = ⟨.global, 0, P.finalBase + k⟩ := by
  obtain ⟨s, hs, hd, hhd, v, k, b, hb, rfl⟩ := h
  have hv := v.isLt
  have hk := k.isLt
  have h1 : s * P.heads + hd + 1 ≤ P.sequences * P.heads := by
    have h2 : (s + 1) * P.heads ≤ P.sequences * P.heads := Nat.mul_le_mul_right _ (by omega)
    have h3 : (s + 1) * P.heads = s * P.heads + P.heads := by ring
    omega
  refine ⟨65536 * (s * P.heads + hd) + 512 * v.val + 4 * k.val + b, ?_, ?_⟩
  · unfold Params.stateBytes
    omega
  · simp only [Params.stateLoc, Loc.at, Loc.mk.injEq, true_and]
    omega

/-- A byte that the kernel may write in global memory is allocated. -/
theorem written_allocated (hp : Pre P L mem0) {l : Loc} (h : P.OutputByte l ∨ P.StateByte l) :
    mem0 l ≠ none := by
  rcases h with h | h
  · obtain ⟨k, hk, rfl⟩ := outputByte_range h
    exact hp.outputAllocated k hk
  · obtain ⟨k, hk, rfl⟩ := stateByte_range h
    exact hp.finalAllocated k hk

/-- The name under which the read-only assumption looks up the packed-offsets pointer is the
name of parameter 15 in `Pre`. -/
theorem offsetsParam_eq : Assumptions.offsetsParam = param "15" := by
  unfold Assumptions.offsetsParam param
  rw [String.append_assoc]
  rfl

/-- A byte that the kernel may write in global memory is no byte of the packed-offsets array:
the output and the final state do not overlap it (`Pre.outputApartInputs`,
`Pre.finalApartInputs`). -/
theorem written_not_offset (hp : Pre P L mem0) {l : Loc}
    (h : P.OutputByte l ∨ P.StateByte l) : ¬ Assumptions.OffsetByte L l := by
  rintro ⟨-, -, base, hbase, hlo, hhi⟩
  rw [offsetsParam_eq, hp.paramOffsets] at hbase
  have hx : L.nctaid.x = P.sequences := by rw [hp.gridShape]
  have hr := hp.offsetsRange
  have hob : P.offsetBytes = 8 * (P.sequences + 1) := rfl
  have hto : base.toNat = P.offsetsBase := by
    rw [← Option.some.inj hbase, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hto] at hlo hhi
  rw [hx] at hhi
  rcases h with h | h
  · obtain ⟨k, hk, rfl⟩ := outputByte_range h
    have ha := hp.outputApartInputs.offsets
    unfold Apart at ha
    simp only at hlo hhi
    omega
  · obtain ⟨k, hk, rfl⟩ := stateByte_range h
    have ha := hp.finalApartInputs.offsets
    unfold Apart at ha
    simp only at hlo hhi
    omega

/-! ## The classes -/

/-- The CTA of a launched thread is a CTA of the grid. -/
theorem cta_lt {g : Nat} (hg : g < L.threads) : g / L.block < L.grid := by
  unfold Launch.threads at hg
  exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])

/-- The thread that issues an access is a thread of the launch. -/
theorem touches_issuer_lt (hX : Consistent L kernel Assumptions.all mem0 X) {e : AsyncCopy.Ref}
    {a : Acc} (h : X.MemTouches e a) : e.issuer.1 < L.threads := by
  rcases h with ⟨w, hi⟩ | ⟨i, bs, rfl, pc, he⟩
  · obtain ⟨ev, he, -⟩ := Protocol.intent_issuer hi
    exact V5.Frame.lt_of_get hX (g := e.issuer.1) (k := e.issuer.2) he
  · exact V5.Frame.lt_of_get hX (g := i.1) (k := i.2) he

/-- **ERR-UNDEFINED-INSTRUCTION**: no thread of any of the three roles makes an
undefined-behaviour event. -/
theorem noUb (F : SafetyFacts P L mem0 X) : ¬ HasUb X := by
  rintro ⟨⟨g, k⟩, pc, f, he⟩
  by_cases h1 : g % L.block < 128
  · exact F.computeNoUb g k pc f h1 he
  by_cases h2 : g % L.block < 160
  · exact F.loadNoUb g k pc f (by omega) h2 he
  · exact F.storeNoUb g k pc f (by omega) he

/-- **ERR-UNALLOCATED-ACCESS**: a shared access lies in the allocated window of a launched CTA,
a global read reads an input, a global write writes the output or the final state, and every
mbarrier is one of the eleven objects of the window. -/
theorem noUnalloc (hp : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (F : SafetyFacts P L mem0 X) : ¬ Unalloc mem0 X := by
  rintro (⟨e, a, l, hm, hl, h0⟩ | ⟨e, m, l, hu, hl, h0⟩)
  · obtain ⟨hsp, hcta, hlo, hhi⟩ := hl
    rcases F.memSpaces e a hm with hs | hg
    · obtain ⟨hc, hbase, hend⟩ := F.sharedFrame e a hm hs
      have hgrid := cta_lt (touches_issuer_lt hX hm)
      have hbyte : l.addr - P.sharedBase < sharedBytes := by
        unfold sharedBytes
        omega
      have hloc : l = ⟨.shared, e.issuer.1 / L.block, P.sharedBase + (l.addr - P.sharedBase)⟩ := by
        obtain ⟨sp, c, ad⟩ := l
        simp only at hsp hcta hlo hhi ⊢
        rw [hsp, hs, hcta, hc]
        congr 1
        omega
      rw [hloc] at h0
      exact hp.sharedAllocated _ hgrid _ hbyte h0
    · have hlg : l.space = .global := hsp.trans hg
      by_cases hw : X.Intent e a true
      · exact written_allocated hp (F.writeFrame e a l hw ⟨hsp, hcta, hlo, hhi⟩ hlg) h0
      · exact (F.globalReadFrame e a l hm hw ⟨hsp, hcta, hlo, hhi⟩ hlg).1 h0
  · obtain ⟨hms, hmc, j, hj, hma⟩ := F.mbarFrame e m hu
    obtain ⟨ev, hev, -⟩ := Protocol.usesMbar_mbarOf hu
    have hgrid := cta_lt (V5.Frame.lt_of_get hX (g := e.1) (k := e.2) hev)
    obtain ⟨hsp, hcta, hlo, hhi⟩ := hl
    simp only at hsp hcta hlo hhi
    have hbyte : l.addr - P.sharedBase < sharedBytes := by
      unfold sharedBytes
      omega
    have hloc : l = ⟨.shared, e.1 / L.block, P.sharedBase + (l.addr - P.sharedBase)⟩ := by
      obtain ⟨sp, c, ad⟩ := l
      simp only at hsp hcta hlo hhi ⊢
      rw [hsp, hms, hcta, hmc]
      congr 1
      omega
    rw [hloc] at h0
    exact hp.sharedAllocated _ hgrid _ hbyte h0

/-- **Every conflict is ordered.** A conflict in shared memory is in the bfloat16 state copy or
in the buffer region, whose protocols order it. Global memory has no conflict: a written byte
has one writer and is never read. -/
theorem conflictsOrdered (F : SafetyFacts P L mem0 X) : ConflictsOrdered L X fun _ => True := by
  intro e f a b l hc ha hb _
  have hc' := hc
  obtain ⟨hne, we, wf, hie, hif, hw, -⟩ := hc
  rcases F.memSpaces e a (.inl ⟨we, hie⟩) with hs | hg
  · have hl : l.space = .shared := ha.1.trans hs
    by_cases h : l.addr < P.sharedBase + 32768
    · exact F.accOrdered e f a b l hc' ha hb ⟨hl, h⟩
    · exact F.bufOrdered e f a b l hc' ha hb ⟨hl, by omega⟩
  · exfalso
    have hl : l.space = .global := ha.1.trans hg
    by_cases hwe : X.Intent e a true
    · by_cases hwf : X.Intent f b true
      · exact hne (F.globalWriteOnce e f a b l hwe hwf ha hb hl)
      · have hr := F.globalReadFrame f b l (.inl ⟨wf, hif⟩) hwf hb hl
        rcases F.writeFrame e a l hwe ha hl with ho | hst
        · exact hr.2.1 ho
        · exact hr.2.2 hst
    · have hwf : X.Intent f b true := by
        rcases hw with rfl | rfl
        · exact absurd hie hwe
        · exact hif
      have hr := F.globalReadFrame e a l (.inl ⟨we, hie⟩) hwe ha hl
      rcases F.writeFrame f b l hwf hb hl with ho | hst
      · exact hr.2.1 ho
      · exact hr.2.2 hst

/-- A barrier event is a `bar.sync`: the kernel has no `bar.arrive`. -/
theorem bar_sync (hX : Consistent L kernel Assumptions.all mem0 X) {g k pc id : Nat}
    {cnt : Option Nat} {mode : BarMode} (he : X.get (g, k) = some ⟨pc, .bar id cnt mode⟩) :
    mode = .sync := by
  have h : X.IsBarrier (g, k) id cnt pc := hX.isBarrier_of_arrival noBarArrive ⟨mode, he⟩
  unfold Execution.IsBarrier at h
  rw [he] at h
  simpa using h

/-- **ERR-BARRIER-MISMATCH**: the lanes of a warp have one barrier schedule. -/
theorem noBarMismatch (hX : Consistent L kernel Assumptions.all mem0 X)
    (F : SafetyFacts P L mem0 X) : ¬ BarMismatch L X :=
  Protocol.noBarMismatch_of_schedule
    (fun g k => ((barSchedule P L g k).2.1, (barSchedule P L g k).2.2, .sync))
    (fun g k pc id cnt mode _ he => by
      have h := F.barShape g k pc id cnt mode he
      rw [← h, bar_sync hX he])
    (fun g h hw => by rw [barSchedule_sameWarp hw])

/-- **ERR-CTA-BARRIER**: all arrivals of a CTA at one barrier carry one thread count (barrier 0
the whole CTA, barrier 8 the 128 compute threads), and there is no `bar.arrive`. -/
theorem noCtaBarFault (hX : Consistent L kernel Assumptions.all mem0 X)
    (F : SafetyFacts P L mem0 X) : ¬ CtaBarFault L X := by
  refine not_ctaBarFault hX fun e f id cnt cnt' pc pc' _ he hf => ?_
  have h1 := F.barShape e.1 e.2 pc id cnt .sync he
  have h2 := F.barShape f.1 f.2 pc' id cnt' .sync hf
  have c1 := barSchedule_count P L e.1 (((X.tr e.1).take e.2).countP Execution.isBar)
  have c2 := barSchedule_count P L f.1 (((X.tr f.1).take f.2).countP Execution.isBar)
  rw [← h1] at c1
  rw [← h2] at c2
  simp only [Prod.mk.injEq] at c1 c2
  rcases c1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases c2 with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
    first | rfl | omega

/-- A thread that has no event of a kind has none in its trace. -/
theorem countP_none {p : Event → Bool} {g : Nat}
    (h : ∀ k e, X.get (g, k) = some e → p e = false) : (X.tr g).countP p = 0 := by
  rw [List.countP_eq_zero]
  intro e he
  obtain ⟨k, hk⟩ := List.getElem?_of_mem he
  simpa using h k e hk

/-- **ERR-ALIGNED-MISMATCH from schedules.** For every class of aligned instructions: the `k`-th
event of the class of a thread is at the source position and has the operands `P c g k`, the same
for two lanes of a warp (`hP`, `hW`); and every participant makes `N c g` events of the class's exit
numbering, the same for two participants, all of them if it exits (`hNp`, `hle`, `hex`). -/
private theorem noAlignedMismatch_of_schedule {K : Kernel}
    (P : AlignedClass → Nat → Nat → Nat × Option Kind)
    (hP : ∀ c g k pe ke, X.get (g, k) = some ⟨pe, ke⟩ → c.member ⟨pe, ke⟩ = true →
      (pe, c.operands ke) = P c g (((X.tr g).take k).countP c.member))
    (hW : ∀ c g h, SameWarp L g h → P c g = P c h)
    (N : AlignedClass → Nat → Nat)
    (hNp : ∀ c g h, c.Participants L g h → N c g = N c h)
    (hle : ∀ c g, (X.tr g).countP (c.exitMember K) ≤ N c g)
    (hex : ∀ c g j pc, X.get (g, j) = some ⟨pc, .exit⟩ →
      (X.tr g).countP (c.exitMember K) = N c g) :
    ¬ AlignedMismatch L K X := by
  rintro ⟨c, ⟨e, f, pe, pf, ke, kf, hs, he, hf, hme, hmf, hk, -, hne⟩ |
    ⟨e, f, ev, hpar, he, hm, -, ⟨pc, hx⟩, hshort⟩⟩
  · have e1 := hP c e.1 e.2 pe ke he hme
    have e2 := hP c f.1 f.2 pf kf hf hmf
    rw [← hk, ← hW c e.1 f.1 hs, ← e1] at e2
    simp only [Prod.mk.injEq] at e2
    rcases hne with h1 | h1
    · exact h1 e2.1.symm
    · exact h1 e2.2.symm
  · have hcount := V5.Core.countP_take_succ (p := c.exitMember K) he hm
    have h1 := (List.take_sublist (e.2 + 1) (X.tr e.1)).countP_le (p := c.exitMember K)
    rw [hcount] at h1
    have h2 := hle c e.1
    have h3 := hex c f.1 f.2 pc hx
    have h4 := hNp c e.1 f.1 hpar
    omega

/-- **ERR-ALIGNED-MISMATCH**. The aligned instructions of the kernel are its `bar.sync` and its
warp matrix instructions. The lanes of a warp perform them at the same positions (the barrier
schedule; the 182 matrix instructions in code order), every thread makes the same number of
whole-CTA barrier arrivals before it exits, and every lane of a warp the same number of matrix
events. The other three classes of aligned instructions do not occur. -/
theorem noAlignedMismatch (hX : Consistent L kernel Assumptions.all mem0 X)
    (F : SafetyFacts P L mem0 X) : ¬ AlignedMismatch L kernel X := by
  have htc : ∀ g k e, X.get (g, k) = some e → isTcColl e = false := by
    intro g k ⟨pc, kd⟩ he
    cases hm : isTcColl ⟨pc, kd⟩
    · rfl
    · obtain ⟨a, rfl⟩ := isTcColl_kind hm
      exact absurd he (noTc hX _ _ _)
  have hcl : ∀ g k e, X.get (g, k) = some e → isCluster e = false := by
    intro g k ⟨pc, kd⟩ he
    cases hm : isCluster ⟨pc, kd⟩
    · rfl
    · obtain ⟨op, rfl⟩ := isCluster_kind hm
      exact (noClusterEvent hX he).elim
  have hrq : ∀ g k e, X.get (g, k) = some e → SetMaxNReg.isRequest e = false := by
    intro g k ⟨pc, kd⟩ he
    cases hm : SetMaxNReg.isRequest ⟨pc, kd⟩
    · rfl
    · obtain ⟨inc, n, inst, rfl⟩ := isRequest_kind hm
      exact (noRegisterEvent hX he).elim
  refine noAlignedMismatch_of_schedule
    (P := fun c g k => match c with
      | .bar => ((barSchedule P L g k).1, none)
      | .matrix => match matrixSites[k % 182]? with
        | some (pc, op) => (pc, some (.matrix op [] []))
        | none => (0, none)
      | _ => (0, none))
    ?_ ?_
    (fun c g => match c with
      | .bar => 9
      | .matrix => matrixTotal P L g
      | _ => 0)
    ?_ ?_ ?_
  · intro c g k pe ke he hm
    cases c with
    | tc =>
      change isTcColl ⟨pe, ke⟩ = true at hm
      rw [htc g k _ he] at hm
      cases hm
    | cluster =>
      change isCluster ⟨pe, ke⟩ = true at hm
      rw [hcl g k _ he] at hm
      cases hm
    | setMaxReg =>
      change SetMaxNReg.isRequest ⟨pe, ke⟩ = true at hm
      rw [hrq g k _ he] at hm
      cases hm
    | bar =>
      have hk : ∃ id cnt mode, ke = .bar id cnt mode := by
        cases ke <;> simp_all [AlignedClass.member, Execution.isBar]
      obtain ⟨id, cnt, mode, rfl⟩ := hk
      have h := F.barShape g k pe id cnt mode he
      simp only [AlignedClass.operands, AlignedClass.member]
      rw [← h]
    | matrix =>
      obtain ⟨op, own, recv, rfl⟩ := isMatrix_kind hm
      have h := F.matrixShape g k pe op own recv he
      simp only [AlignedClass.operands, AlignedClass.member, h]
  · intro c g h hw
    cases c with
    | bar => funext k; simp only [barSchedule_sameWarp hw]
    | _ => rfl
  · intro c g h hpar
    cases c with
    | matrix => exact matrixTotal_sameWarp hpar
    | _ => rfl
  · intro c g
    cases c with
    | tc => exact (countP_none (htc g)).le
    | cluster => exact (countP_none (hcl g)).le
    | setMaxReg => exact (countP_none (hrq g)).le
    | bar => exact (F.wholeBars g).1
    | matrix => exact (F.matrixCount g).1
  · intro c g j pc hx
    cases c with
    | tc => exact countP_none (htc g)
    | cluster => exact countP_none (hcl g)
    | setMaxReg => exact countP_none (hrq g)
    | bar => exact (F.wholeBars g).2 j pc hx
    | matrix => exact (F.matrixCount g).2 j pc hx

/-- **ERR-OBJECT-LIFETIME** (`TmaUnsafe`): no mbarrier is invalidated and there is no linear
copy (`Top/Static.lean`); every object is initialized first and its initialization is published
to its other operations, which do not fault; and no memory access touches the bytes of an
mbarrier, because the accesses of shared memory stay in the data part of the window. -/
theorem noTmaUnsafe (hX : Consistent L kernel Assumptions.all mem0 X)
    (F : SafetyFacts P L mem0 X) : ¬ TmaUnsafe L mem0 X := by
  have firstRecord {m : Loc} {r : MBarrier.Record AsyncCopy.Ref} (hr : r ∈ X.objects m) :
      ∃ c r0, (X.objects m)[0]? = some r0 ∧ r0.action = .init c ∧ r0.fault = none ∧
        ∀ q ∈ X.objects m, (∃ n, q.action = .init n) → q = r0 := by
    obtain ⟨c, hc⟩ := F.mbarInitFirst m (List.ne_nil_of_mem hr)
    exact ⟨c, hc r hr⟩
  rintro (⟨m, r, hr, hf⟩ | ⟨m, r, hr, hp⟩ |
    ⟨e, a, w, i, m, c, l, hint, hi, hla, hlm, -⟩ | hov | hmask)
  · obtain ⟨_, r0, -, -, hf0, hone⟩ := firstRecord hr
    by_cases hinit : ∃ n, r.action = .init n
    · simp [fault_of_first hf0 hone hr hinit] at hf
    · rw [F.mbarFaultFree m r hr fun n h => hinit ⟨n, h⟩] at hf
      cases hf
  · obtain ⟨c, r0, h0, ha0, hf0, -⟩ := firstRecord hr
    cases AsyncCopy.record_source hX.tma.2.2.1 (List.mem_of_getElem? h0) with
    | @init g j pc c' hid he ha' =>
      rw [ha0] at ha'
      cases ha'
      exact hp (objectPublished_of_first hX h0 hid ha0 hf0 ⟨pc, he⟩ (noMbarInval hX)
        (fun s hs hnon => F.mbarPublished m (g, j) c ⟨pc, he⟩ s hs hnon) hr)
    | inval _ _ ha' | arrive _ _ ha' | wait _ _ ha' | tensor _ _ _ ha' | commit _ _ _ ha'
    | clc _ _ _ _ ha' | increment _ _ ha' | arriveOn _ _ _ _ ha' | bulk _ _ _ _ ha' =>
      rw [ha0] at ha'
      cases ha'
  · obtain ⟨hms, -, j, -, hma⟩ := F.mbarFrame i m (.of_init hi)
    obtain ⟨hsp, -, -, hhi⟩ := hla
    obtain ⟨hsp', -, hlo', -⟩ := hlm
    simp only at hsp' hlo'
    have hs : a.loc.space = .shared := by rw [← hsp, hsp', hms]
    obtain ⟨-, -, hend⟩ := F.sharedFrame e a (.inl ⟨w, hint⟩) hs
    omega
  · exact not_cpAsyncOverlap_of_none (fun i s h _ => noCopy hX i s h) hov
  · exact not_maskedRangeUnalloc_of_none (fun i s _ h _ => noCopy hX i s h) hmask

/-- **ERR-MBAR-UNINITIALIZED**: an initialization is published, through the causal order, to
every other event that names the mbarrier. -/
theorem noMbarUninit (F : SafetyFacts P L mem0 X) : ¬ MbarUninit L X := by
  rintro ⟨e, m, hu, hni, hno⟩
  obtain ⟨i, count, hi, hb⟩ := F.mbarInitBefore e m hu hni
  exact hno ⟨i, count, hi, .inl hb⟩

/-- **The assumptions declare no undefined behaviour**: no operation writes a byte of the
packed-offsets array (the `ub` clause of the read-only assumption). -/
theorem noAssumptionUnsafe (hp : Pre P L mem0) (F : SafetyFacts P L mem0 X) :
    ¬ ∃ a ∈ Assumptions.all, a.ub L mem0 X := by
  refine noAssumptionUb ?_
  rintro ⟨w, a, l, hi, hc, ho⟩
  exact written_not_offset hp (F.writeFrame w a l hi hc ho.1) ho

/-- **ERR-SHARED-LIFETIME**: every use of shared memory is of the issuer's own CTA, and the
asynchronous uses finish before the CTA has exited. -/
theorem noSharedLifetime (hX : Consistent L kernel Assumptions.all mem0 X)
    (F : SafetyFacts P L mem0 X) : ¬ SharedLifetimeUnsafe L kernel Assumptions.all X := by
  refine V5.sharedLifetime_of_cta_local_thread hX.outside F.sharedOwn ?_
  intro e owner hu
  cases e with
  | async i part => exact .inr (F.asyncFinished i part owner hu)
  | thread i =>
    refine .inl ⟨i, ?_⟩
    rcases hu with ⟨-, ⟨a, wr, ha, -⟩ | ⟨addr, action, ho⟩⟩ | ⟨j, spec, he, ⟨pc, hc⟩, -⟩ |
      ⟨_, _, _, _, _, _, he, -⟩ | ⟨_, _, _, he, -⟩ | ⟨_, _, he, -⟩
    · rcases ha with ⟨bs, ⟨pc, he⟩, -⟩ | ⟨bs, ⟨pc, he⟩, -⟩ | ⟨old, new, pc, he⟩
      all_goals exact ⟨_, rfl, he, fun _ h => by cases h⟩
    · obtain ⟨ev, he, hne⟩ := objectAction_thread ho
      exact ⟨ev, rfl, he, hne⟩
    · cases he
      exact ⟨_, rfl, hc, fun _ h => by cases h⟩
    · cases he
    · cases he
    · cases he

/-- **ERR-TENSOR-FILL-VALUE**: a tensor load writes copied bytes or the bytes of a bf16 or f32
zero. -/
theorem noTensorUnsafe (hX : Consistent L kernel Assumptions.all mem0 X)
    (F : SafetyFacts P L mem0 X) : ¬ TensorUnsafe X := by
  rintro ⟨i, o, slot, content, ho, hw, hBad⟩
  obtain ⟨⟨address, hi⟩, hok, -⟩ := hX.tensor i o ho
  obtain ⟨hFill, hFormat⟩ := F.loadFill i address o.spec hi
  have he := hok.writes slot content hw
  unfold TensorCopy.source at he
  cases hLoc : o.spec.globalAddress slot with
  | none =>
    simp only [hLoc, hFill] at he
    subst content
    cases hf : o.spec.descriptor.format <;>
      simp_all [TensorCopy.Content.byte, TensorCopy.zeroValue]
  | some a =>
    rw [hLoc] at he
    obtain ⟨b, -, rfl⟩ := he
    cases hBad

/-- **ERR-TENSOR-LARGE-OOB**: only loads of `v` and `beta` reach out of bounds, and `Pre`
supplies their backing; there is no tensor prefetch. -/
theorem noTensorAllocation (hp : Pre P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (F : SafetyFacts P L mem0 X) :
    ¬ TensorAllocationUnsafe L mem0 X := by
  rintro ⟨i, ⟨address, s, hi, hBad⟩ | ⟨address, s, hi, hBad⟩ | ⟨address, s, hi, -⟩⟩
  · rcases F.loadBounds i address s hi hBad.2.1 hBad.1 with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · exact hBad.2.2 (hb ▸ hp.valuesBacking hc)
    · exact hBad.2.2 (hb ▸ hp.logitsBacking hc)
  · exact F.storeBounds i address s hi hBad.2.1
  · exact noTensorPrefetch hX hi

/-- The multiply-accumulate of the kernel is read by the ideal-real assumption `idealArith`,
the first of the list. -/
theorem idealMma : WarpMatrix.IdealMma Assumptions.all :=
  WarpMatrix.IdealMma.cons_idealReal _ _ (by simp [WarpMatrix.bfTypes]) _

/-- **ERR-WARP-MATRIX**: the result of every lane of every matrix instance can be computed. A
load, a store and a `movmatrix` only move bytes and have no failing case. A multiply-accumulate
is defined because its operands are real matrices in registers of the right kinds
(`mmaOperands`), which the ideal-real rule multiplies. -/
theorem noMatrixUnsafe (hp : Pre P L mem0) (F : SafetyFacts P L mem0 X) :
    ¬ MatrixUnsafe L Assumptions.all X := by
  rintro ⟨g, i, pc, op, own, recv, n, -, -, parts, f, hI, herr⟩
  have hb : L.block % 32 = 0 := by rw [hp.block]
  cases op with
  | move m => rw [WarpMatrix.matrixRecv_move] at herr; cases herr
  | transpose => rw [WarpMatrix.matrixRecv_transpose] at herr; cases herr
  | mma s =>
    have hI' : WarpMatrix.WarpInstance X (g - laneOf L g) n pc (.mma s) parts := hI
    obtain ⟨rfl, ra, rb, rc, a, b, c, hops, hparts⟩ :=
      F.mmaOperands _ n pc s parts (WarpMatrix.laneOf_base hb g) hI'
    exact WarpMatrix.mma_ne_error idealMma (hI'.congr hparts) hops hI'
      (Nat.mod_lt _ (by decide)) f herr

/-! ## Safety -/

/-- **No consistent execution with the premises is unsafe**: the 28 classes of `Unsafe` in
order, fourteen from the premises and fourteen from the decoded program. -/
theorem not_unsafe (hp : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (F : SafetyFacts P L mem0 X) : ¬ Unsafe L kernel Assumptions.all mem0 X := by
  have hord := conflictsOrdered F
  intro hu
  rcases hu with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h
  · exact noUb F h
  · exact noUnalloc hp hX F h
  · exact hord.no_race h
  · exact hord.no_mixed h
  · exact noBarMismatch hX F h
  · exact noTmaUnsafe hX F h
  · exact noTmemSource hX h
  · exact noAssumptionUnsafe hp F h
  · exact noAlignedMismatch hX F h
  · exact noSharedLifetime hX F h
  · exact noClcUnsafe hX h
  · exact noTensorUnsafe hX F h
  · exact noTensorStoreUnsafe hX h
  · exact noTensorAllocation hp hX F h
  · exact noTmemResource hX h
  · exact noTmemRelease hX h
  · exact noPollShapeUnsafe hX h
  · exact noTmemAccess hX h
  · exact noTcCommit hX h
  · exact noTmemWrites hX h
  · exact noTmemInstruction hX h
  · exact noTmemReads hX h
  · exact noRegister hX h
  · exact noCtaBarFault hX F h
  · exact noClusterFault hX h
  · exact noWarpDivergent h
  · exact noMatrixUnsafe hp F h
  · exact noMbarUninit F h

/-- **Safety from the premises**: if every consistent execution of a launch that satisfies
`Pre` has the facts of `SafetyFacts`, the kernel is safe on that launch. -/
theorem safe_of_facts (hp : Pre P L mem0)
    (hF : ∀ X, Consistent L kernel Assumptions.all mem0 X → SafetyFacts P L mem0 X) :
    SafeGoal kernel Assumptions.all L mem0 :=
  ⟨kernel_groupUniform, fun X hX => not_unsafe hp hX (hF X hX)⟩

end PTX.Kernels.FlashKdaFwd.Proof.Top

/-! # The conflicts at the bytes that are read are ordered

A premise of the progress proof (`Progress.lean`, `reads`): it follows from the safety facts,
which order every conflicting pair of accesses. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **The conflicts at the bytes that are read are ordered.** -/
theorem readsOrdered (F : SafetyFacts P L mem0 X) : ReadsOrdered L X :=
  let h := conflictsOrdered F
  ReadsOrdered.of_safe h.no_mixed h.no_race h.strongOrdered

end PTX.Kernels.FlashKdaFwd.Proof.Top

end

public section

/-! # The result, from stated premises (top-level skeleton)

`Correct.result` asks that the global memory after every complete consistent execution
satisfies `Post` (`Spec.lean`): the two bytes of every output element are the bytes of the
bfloat16 payload of the scaled inner product of the state after its token with the token's
query, the four bytes of every final-state entry are the bytes of the binary32 payload of the
state after the last token, and every other global byte is as before the launch. (`Post` is
stated on bytes, in the form in which `Pre` asks for the initial state; reading the bytes as
numbers, `memFloat`, is a corollary stated with the kernel's theorem.)

This file derives `Post` from the definition of the final memory (`IsFinal`: the final content
of a byte is the byte of the write that no other write of the byte follows, and the launch
content if no write covers it) and from kernel-specific facts about one consistent execution:

* two of the memory frames of the safety proof (`SafetyFacts`, `Top/Safety.lean`): every write
  to global memory lies in an output byte or a final-state byte (`writeFrame`), and no global
  byte has two writers (`globalWriteOnce`);
* the four fields of `ResultFacts`: in a complete execution every output byte and every
  final-state byte has a performed write (`outputWritten`, `stateWritten`), and a performed
  write of such a byte writes the byte of the specified number, stored as a floating-point
  payload (`outputValue`, `stateValue`).

The chain is "final byte, its one writer, the byte it wrote": with one writer per byte, the
final memory holds that writer's byte (`IsFinal.unique`), which the value premises say is the
payload byte of the specified number; and a byte no write covers keeps its launch content
(`IsFinal.unwritten`).

Who writes what, for the proofs of the fields. An output
element of a full tile (16 live tokens) is written by one byte write of one of the sixteen
tensor stores that the store warp's elected lane issues for the tile, and an element of the
partial last tile by a `st.global.b16` of that lane; both copy the output staging buffer, which
the compute warps filled with `stmatrix`. A final-state element is written by a byte write of
one of the sixteen tensor stores of the FP32 state buffer, which the compute threads filled
with their 128 `st.b32` each. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Top
open PTX Recurrence

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **The kernel-specific facts about one consistent execution `X` from which, with two frames
of `SafetyFacts`, the postcondition follows.** -/
structure ResultFacts (P : Params) (L : Launch) (mem0 : Mem0) (X : Execution) : Prop where
  /-- In a complete execution every byte of the output of every token of the batch has a
  performed write: the tensor stores of the full tiles have written all their bytes, and the
  store lane has passed the stores of the live rows of the partial last tile. -/
  outputWritten : Complete L X → ∀ s < P.sequences, ∀ h < P.heads, ∀ t < P.length s,
    ∀ v : Fin 128, ∀ k < 2, ∃ w a bs, X.MemWrites w a bs ∧ a.Covers ((P.outLoc s h t v).at k)
  /-- A performed write of a byte of the output of token `t` writes that byte of the bfloat16
  payload of the specified output `scale * ⟨state after token t, query t⟩`. -/
  outputValue : ∀ s < P.sequences, ∀ h < P.heads, ∀ t < P.length s, ∀ v : Fin 128, ∀ k < 2,
    ∀ w a bs, X.MemWrites w a bs → a.Covers ((P.outLoc s h t v).at k) →
      wbyte a bs ((P.outLoc s h t v).at k) =
        some ((Value.float .bf16 (P.output s h t v)).byteAt k)
  /-- In a complete execution every byte of the final state of every sequence and head has a
  performed write: the sixteen tensor stores of the state buffer have written all their
  bytes. -/
  stateWritten : Complete L X → ∀ s < P.sequences, ∀ h < P.heads, ∀ v k : Fin 128, ∀ b < 4,
    ∃ w a bs, X.MemWrites w a bs ∧ a.Covers ((P.stateLoc s h v k).at b)
  /-- A performed write of a byte of a final-state entry writes that byte of the binary32
  payload of the state after the last token of the sequence. -/
  stateValue : ∀ s < P.sequences, ∀ h < P.heads, ∀ v k : Fin 128, ∀ b < 4,
    ∀ w a bs, X.MemWrites w a bs → a.Covers ((P.stateLoc s h v k).at b) →
      wbyte a bs ((P.stateLoc s h v k).at b) =
        some ((Value.float .f32 (P.state s h v (P.length s) k)).byteAt b)

/-- **The final content of a global byte that has a performed write is that write's byte**: it
is the byte's only writer. -/
theorem final_of_write (S : SafetyFacts P L mem0 X) {m : FinalMem} (hf : IsFinal L mem0 X m)
    {l : Loc} (hl : l.space = .global) {w : AsyncCopy.Ref} {a : Acc} {bs : List Byte}
    (hw : X.MemWrites w a bs) (hc : a.Covers l) : m l = some (wbyte a bs l) :=
  hf.unique hw hc fun w' a' _ hw' hc' =>
    S.globalWriteOnce w' w a' a l hw'.intent hw.intent hc' hc hl

/-- **The postcondition from the premises**: the final memory of a complete execution holds
the specified outputs and final state, and nothing else in global memory changed. -/
theorem post_of_facts (S : SafetyFacts P L mem0 X) (R : ResultFacts P L mem0 X)
    (hd : Complete L X) {m : FinalMem} (hf : IsFinal L mem0 X m) : Post P mem0 m := by
  refine ⟨fun s hs h hh t ht v => ?_, fun s hs h hh v k => ?_, fun l hl hno hns => ?_⟩
  · intro k hk
    obtain ⟨w, a, bs, hw, hc⟩ := R.outputWritten hd s hs h hh t ht v k hk
    rw [final_of_write S hf rfl hw hc, R.outputValue s hs h hh t ht v k hk w a bs hw hc]
  · intro b hb
    obtain ⟨w, a, bs, hw, hc⟩ := R.stateWritten hd s hs h hh v k b hb
    rw [final_of_write S hf rfl hw hc, R.stateValue s hs h hh v k b hb w a bs hw hc]
  · refine hf.unwritten fun w a bs hw hc => ?_
    rcases S.writeFrame w a l hw.intent hc hl with ho | hst
    · exact hno ho
    · exact hns hst

end PTX.Kernels.FlashKdaFwd.Proof.Top

/-! # Reading the postcondition as numbers

`Post` states the results byte by byte, as float payloads (the form in which `Pre` asks for the
initial state). Read as a load and a floating-point instruction read memory (`memFloat`), these
bytes are the real numbers of the recurrence. -/

namespace PTX.Kernels.FlashKdaFwd
open PTX

/-- Two bytes that are a bfloat16 payload read as its number. -/
theorem bf16At.memFloat {m : Mem0} {l : Loc} {x : ℝ} (h : bf16At m l x) :
    memFloat .bf16 m l = .ok x :=
  memFloat_float fun k hk => h k hk

/-- Four bytes that are a binary32 payload read as its number. -/
theorem f32At.memFloat {m : Mem0} {l : Loc} {x : ℝ} (h : f32At m l x) :
    memFloat .f32 m l = .ok x :=
  memFloat_float fun k hk => h k hk

/-- **The postcondition, read as numbers**: every output of every token and every entry of the
final state reads as the real number of the recurrence. -/
theorem Post.reads {P : Params} {mem0 : Mem0} {m : FinalMem} (h : Post P mem0 m) :
    (∀ s < P.sequences, ∀ hd < P.heads, ∀ t < P.length s, ∀ v : Fin 128,
      memFloat .bf16 m (P.outLoc s hd t v) = .ok (P.output s hd t v)) ∧
    (∀ s < P.sequences, ∀ hd < P.heads, ∀ v k : Fin 128,
      memFloat .f32 m (P.stateLoc s hd v k) = .ok (P.state s hd v (P.length s) k)) :=
  ⟨fun s hs hd hh t ht v => (h.1 s hs hd hh t ht v).memFloat,
    fun s hs hd hh v k => (h.2.1 s hs hd hh v k).memFloat⟩

end PTX.Kernels.FlashKdaFwd

end

public section

/-! # The kernel is correct, from stated premises (top-level skeleton)

`Correct` has four parts: safety (no consistent execution has undefined behaviour or a data
race), progress (an execution that cannot be extended is complete), termination (a bound on the
number of counted events) and the result (the final memory satisfies `Post`). This file
assembles them with `correct_of` from the premises that are still to be proved, collected in
`Premises`:

* `safety`: the facts of `SafetyFacts` (`Top/Safety.lean`) for every consistent execution;
* `progress` and `bound`: the two goals themselves, taken as they are (their decomposition is
  planned separately; progress may use safety);
* `result`: the facts of `ResultFacts` (`Top/Result.lean`) for every consistent execution.

When every field of `Premises` is a theorem under `Pre`, `correct_of_premises` is the kernel's
theorem `correct`. Nothing here is assumed about the kernel beyond `Pre` and `Premises`; the
fourteen safety classes that the decoded program excludes are proved in `Top/Static.lean`. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **The remaining work of the proof**, for one launch: the safety facts and the result facts
of every consistent execution, progress given safety, and the termination bound. -/
structure Premises (P : Params) (L : Launch) (mem0 : Mem0) : Prop where
  /-- The kernel-specific safety facts hold of every consistent execution. -/
  safety : ∀ X, Consistent L kernel Assumptions.all mem0 X → SafetyFacts P L mem0 X
  /-- Given safety, an execution that no consistent execution extends by a counted event is
  complete: every thread has exited and every asynchronous operation has finished. -/
  progress : SafeGoal kernel Assumptions.all L mem0 → ProgressGoal kernel Assumptions.all L mem0
  /-- Some number bounds the size of every consistent execution. -/
  bound : BoundGoal kernel Assumptions.all L mem0
  /-- The kernel-specific result facts hold of every consistent execution. -/
  result : ∀ X, Consistent L kernel Assumptions.all mem0 X → ResultFacts P L mem0 X

/-- **The kernel is correct on every launch that satisfies `Pre` and the premises.** -/
theorem correct_of_premises (hp : Pre P L mem0) (H : Premises P L mem0) :
    Correct kernel Assumptions.all L mem0 (Post P mem0) :=
  correct_of (safe_of_facts hp H.safety) H.progress H.bound fun X _ hX hd hf =>
    post_of_facts (H.safety X hX) (H.result X hX) hd hf

end PTX.Kernels.FlashKdaFwd.Proof.Top

/-! # A completed execution exists

`Correct` speaks about every consistent execution; that there is one, and one that completes
with the specified result, follows from it once the assumptions' execution constraints hold of
the empty execution (it has no election and no read). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- The assumptions' execution constraints hold of the empty execution, which has no event. -/
theorem assumptions_wf : ∀ a ∈ Assumptions.all, a.wf L mem0 Execution.empty := by
  intro a ha
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | trivial
    | (intro e pc x y h; simp [Execution.Elect, Execution.get, Execution.empty] at h)

/-- The model admits a completed execution on every launch for which the kernel is correct. -/
theorem completed_execution_of_correct (hpre : Pre P L mem0)
    (hc : Correct kernel Assumptions.all L mem0 (Post P mem0)) :
    ∃ X, Consistent L kernel Assumptions.all mem0 X ∧ Complete L X :=
  hc.complete_exists hpre.launchValid assumptions_wf

/-- A completed execution with the specified result exists. -/
theorem realizable_result_of_correct (hpre : Pre P L mem0)
    (hc : Correct kernel Assumptions.all L mem0 (Post P mem0)) :
    ∃ X mf, Consistent L kernel Assumptions.all mem0 X ∧ Complete L X ∧
      IsFinal L mem0 X mf ∧ Post P mem0 mf :=
  hc.output_exists hpre.launchValid assumptions_wf

end PTX.Kernels.FlashKdaFwd.Proof.Top

end

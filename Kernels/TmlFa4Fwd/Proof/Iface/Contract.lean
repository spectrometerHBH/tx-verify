-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Iface.Time
public import Kernels.TmlFa4Fwd.Proof.Iface.Values
public import Lemmas.Kernel.Goals
public import Lemmas.Hw.Step.Released
public import Lemmas.Hw.Step.TensorDrain
public import Lemmas.Hw.Tcgen05.MmaFinishTmemA
public import Lemmas.Hw.Tcgen05.TcMmaSource

public section

/-! # The kernel's contract

`Contract p L m T` describes the thread layer for a launch that satisfies `Pre` and uses the
tile map `T`. `Assembly.correct_of_contract` combines it with the protocol facts to prove
`Correct`.

* `facts`: the per-thread trace facts (`ThreadFacts`) of every consistent execution;
* `tiles`: coverage of the tile map `T`, and the value facts (`ValueFacts`) of every
  consistent execution for it and for some row data of the softmax lanes;
* `locals`: the classes of `Unsafe` that one thread's (or one warp's) events decide
  (`LocalSafety`), proved on the thread machine;
* `async`: the machine and static facts of the asynchronous obligations (`AsyncFacts`);
* `mem`: the memory events of each role (`MemEvents`);
* `progress`: a sound time table, its lag contracts (`TimeFacts`), and the classification of
  the pending threads of a safe maximal execution (`ThreadNext`);
* `bound`, `copies`: the premises of `terminates_of_count`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Iface
open PTX PTX.V5 PTX.V5.Progress

noncomputable section

/-- **The classes of `Unsafe` proved on the thread machine** (warp-local or event-local):
undefined behaviour, unallocated accesses, the kernel assumptions' own undefined behaviour (an
input write), aligned instructions, warp divergence of polls, and the classes the decoded program
decides (`Lib/Static.lean`). -/
structure LocalSafety (L : Launch) (m : Mem0) (X : Execution) : Prop where
  noUb : ¬ HasUb X
  noUnalloc : ¬ Unalloc m X
  noAssume : ∀ a ∈ Assumptions.all, ¬ a.ub L m X
  noAligned : ¬ AlignedMismatch L kernel X
  noWarpDivergent : ¬ WarpDivergent L kernel Assumptions.all X
  noClc : ¬ ClcUnsafe L X
  noTensor : ¬ TensorUnsafe X
  noTensorStore : ¬ TensorStoreUnsafe Assumptions.all X
  noTensorAllocation : ¬ TensorAllocationUnsafe L m X
  noPollShape : ¬ PollShapeUnsafe kernel X
  noTcCommit : ¬ TcCommitUnsafe L X
  noCluster : ¬ ClusterFault L X
  noMatrix : ¬ MatrixUnsafe L Assumptions.all X
  /-- Every generic global write is a correction lane's (the LSE words; the output goes through
  tensor stores). -/
  globalWr : ∀ {g k e} {a : Acc} {bs : List Byte}, g < L.threads → X.get (g, k) = some e →
    e.kind = .wr a bs → a.loc.space = .global → IsCorr L g
  /-- Every shared use (access, copy or tensor operation byte, named mbarrier, commit) is of the
  issuer's own CTA (cluster of one CTA). -/
  sharedOwn : ∀ e c, SharedUse L X e c → c = e.issuer.1 / L.block

/-- **The memory events of each role** (the words of the ordinary accesses, who issues copies,
tensor loads and stores and MMAs, and where writes go), proved per role from the sites and the
decoded program. -/
structure MemEvents (p : Params) (L : Launch) (X : Execution) : Prop where
  /-- Ordinary shared reads: Bias words, statistics words, the allocation word. -/
  rd_sh : ∀ {g k pc a bs}, g < L.threads → At X g k ⟨pc, .rd a bs⟩ → a.loc.space = .shared →
    (IsSoft L g ∧ BiasRdAt L g a) ∨ (IsCorr L g ∧ StatRdAt L g a) ∨ (IsMma L g ∧ AllocAt L g a)
  /-- Ordinary shared writes: statistics words, final O words, the allocation word. -/
  wr_sh : ∀ {g k pc a bs}, g < L.threads → At X g k ⟨pc, .wr a bs⟩ → a.loc.space = .shared →
    (IsSoft L g ∧ StatWrAt L g a) ∨ (IsCorr L g ∧ ∃ st, FstAt L g st a) ∨
      (IsMma L g ∧ AllocAt L g a)
  /-- Ordinary local reads are of the lane's own local memory. -/
  rd_local : ∀ {g k pc a bs}, g < L.threads → At X g k ⟨pc, .rd a bs⟩ → a.loc.space = .local →
    a.loc.cta = g
  /-- Only the loader lanes issue `cp.async` copies. -/
  copy_ld : ∀ {g k pc sp}, g < L.threads → At X g k ⟨pc, .copy sp⟩ → IsLd L g
  /-- The tensor loads are warp 14's, into a Q stage or a Bias stage, completing on its object. -/
  tma_box : ∀ {g k pc al sp x y z l}, g < L.threads → At X g k ⟨pc, .tensorIssue al sp⟩ →
    TensorCopy.writeLoc sp x y z = some l → warp L g = 14 ∧ ∃ st : Fin 2,
      (sp.mbar = (Mb.qFull st).loc L (cta L g) ∧ Sh.Contains L (cta L g) (.q st) l) ∨
      (sp.mbar = (Mb.biasFull st).loc L (cta L g) ∧ Sh.Contains L (cta L g) (.bias st) l)
  /-- Only the output warp issues tensor stores. -/
  store_epi : ∀ {g k pc al sp}, g < L.threads → At X g k ⟨pc, .tensorStore al sp⟩ → IsEpi L g
  /-- No bulk prefetch. -/
  no_bulkPrefetch : ∀ {g k pc a}, g < L.threads → At X g k ⟨pc, .bulkPrefetch a⟩ → False
  /-- Every write is to shared, local or global memory. -/
  wr_space : ∀ {r a}, X.Intent r a true →
    a.loc.space = .shared ∨ a.loc.space = .local ∨ a.loc.space = .global
  /-- Every global write is of the output or the LSE. -/
  wr_global : ∀ {r a l}, X.Intent r a true → a.loc.space = .global → a.Covers l →
    p.oRegion.Contains l ∨ p.lseRegion.Contains l

/-- The sources of the `cp.async` copies (the shape of `Sched.CpSources`, stated here because its
library is not Flow-free): whole copies completing through async groups, no group wait covers
them, and their source bytes are initial and never written. -/
@[expose] def CpSrc (m : Mem0) (X : Execution) : Prop :=
  ∀ i spec, X.Copy i spec → spec.completion = .asyncGroup ∧ spec.writes = .whole ∧
    spec.data = none ∧ (∀ k w, ¬ GroupWaitsFor X k i w) ∧ spec.src.size ≤ spec.dst.size ∧
    (∀ k < spec.src.size, m (spec.src.loc.at k) ≠ none) ∧
    ∀ k < spec.src.size, ∀ w target bytes, X.MemWrites w target bytes →
      ¬ target.Covers (spec.src.loc.at k)

/-- **The machine and static facts of the asynchronous obligations** (`Progress/Async`): the
sources of the TMA and `cp.async` copies, the MMAs' Tensor Memory A cells and output layouts, no
releasing write, read-modify-write or thread fence, and every poll a canonical spin. The protocol
facts (`OperandVisible`, `StoreSources`) are the upper layers'. -/
structure AsyncFacts (L : Launch) (m : Mem0) (X : Execution) : Prop where
  tensor : TensorSources L m X
  cp : CpSrc m X
  apart : TcMma.ATmemApart X
  layout : TcMma.LayoutInjective X
  noRelease : ∀ e pc a bs, X.get e = some ⟨pc, .wr a bs⟩ → a.release = false
  noRmw : ∀ e pc a o n, X.get e ≠ some ⟨pc, .rmw a o n⟩
  noFence : ∀ e sem s, ¬ X.ThreadFence e sem s
  spin : ∀ w pc mb q ok acq sc, X.get w = some ⟨pc, .wait mb q ok acq sc⟩ →
    ∃ exit, kernel.CanonicalSpin pc exit

/-- **What a pending thread of a maximal execution does next**, as the thread layer classifies
it: it steps by itself (a local step, a collective of its warp, a `tcgen05` wait, a
`setmaxnreg`, its undefined behaviour, ...), or it is released at a poll of one of its role's
objects, or it is blocked at a CTA barrier. The upper layers step the last two from the lag
contracts. -/
@[expose] def ThreadNext (L : Launch) (m : Mem0) (M : Timed L) (X : Execution) (g : Nat) : Prop :=
  Steps M m X (.thread g) ∨
  (∃ b : Mb, b.Poller L g ∧ Step.Released L X g ∧ X.tr g ≠ [] ∧
    PollsOn kernel Assumptions.all L X g (b.loc L (cta L g)) b.pollOffset ∧
    ∃ j pc cnt, X.get (g, j) = some ⟨pc, .bar barStart cnt .sync⟩ ∧ j + 1 < (X.tr g).length) ∨
  (∃ id cnt pc, ¬ Step.Released L X g ∧ 0 < (X.tr g).length ∧
    X.IsBarrier (g, (X.tr g).length - 1) id cnt pc)

/-- **The kernel's contract** for the launch `L` and initial memory `m` of parameters `p`. -/
structure Contract (p : Params) (L : Launch) (m : Mem0) (T : TileMap) : Prop where
  facts : ∀ X, Consistent L kernel Assumptions.all m X → ThreadFacts L X
  tiles : TileCover p L T ∧
    ∀ X, Consistent L kernel Assumptions.all m X → ∃ D, ValueFacts p L X T D
  locals : ∀ X, Consistent L kernel Assumptions.all m X → LocalSafety L m X
  async : ∀ X, Consistent L kernel Assumptions.all m X → AsyncFacts L m X
  mem : ∀ X, Consistent L kernel Assumptions.all m X → MemEvents p L X
  progress : ∃ M : Timed L, (∀ g < L.threads, (M.code g).Sound) ∧
    (∀ X, Consistent L kernel Assumptions.all m X → TimeFacts L M X) ∧
    (SafeGoal kernel Assumptions.all L m → ∀ X g, Maximal L kernel Assumptions.all m X →
      Frame.Pending L X g → ThreadNext L m M X g)
  bound : ∃ n, ∀ X, Consistent L kernel Assumptions.all m X → ∀ g < L.threads,
    (X.tr g).countP Event.counts ≤ n
  copies : ∀ X, Consistent L kernel Assumptions.all m X → ∀ i s, X.Copy i s →
    s.dst.size ≤ 2 ^ 32

end
end PTX.Kernels.TmlFa4Fwd.Proof.Iface

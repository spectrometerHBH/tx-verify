-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Generic
import Lemmas.Hw.Async.AsyncOrigins
public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.DequantWords
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Shared.Reads
public import Lemmas.V5.Progress.Blocked
import Lemmas.V5.Kernel.Next
public import Lemmas.Hw.Step.StoreDone
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Bar
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.RoleView
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.CollWg1
import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Export
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg1.Export.All
import Kernels.FlashMlaSparseDecodeH64.Proof.Mma.Export
import Kernels.FlashMlaSparseDecodeH64.Proof.Index.Export.Rows
import Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Export
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.MiscA
import Kernels.FlashMlaSparseDecodeH64.Proof.Tma.Export
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Life
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Values.Operands
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Wg0
public import Lemmas.Hw.Tmem.Tmem1Protocol
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.TcSteps
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Values.Inputs
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.Collective
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Values.Scores
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Rescale
public import Core.Tmem.TmemPairRelease
public import Kernels.FlashMlaSparseDecodeH64.Spec
import Lemmas.Protocol.NamedBarArrive
import Lemmas.Protocol.NamedBarSources
public import Lemmas.Kernel.Goals
public import Lemmas.Exec.Order.GuardOrder
public import Lemmas.Hw.Step.TensorDrain
import Lemmas.Exec.Quiet.Step.TensorDrainInOrder
import Lemmas.Exec.Quiet.Step.MmaDrainTmemA
public import Lemmas.Hw.Tcgen05.MmaSources
public import Lemmas.Hw.Step.MmaVisible
import Lemmas.Exec.Quiet.Step.MmaVisible
import Lemmas.V5.Cert.StaticSafe
import Lemmas.V5.Cert.StaticTc
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Out
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Index
import Lemmas.Hw.Tmem.AllocResult
import Lemmas.Hw.Tmem.Tmem1Ready
import Lemmas.Hw.Tmem.Tmem1ReadyG
import Lemmas.Hw.Tmem.TmemPairHistory
import Lemmas.Hw.Tcgen05.TcExtend
import Lemmas.V5.Progress.BulkWait
public import Core.Data.TmemPairTypes
import Lemmas.V5.Progress.Rank
import Lemmas.Hw.Tmem.Alloc512

public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.VProgress
open AsyncCopy MmaSources

noncomputable section

variable {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0} {X : Execution}
  {sel : Nat → Bool} {i : EvId} {c : TcCopy.Spec}

/-- A copy issue is no MMA issue. -/
private theorem cpIssue_not_mma (hi : X.CpIssue i c) {d : Nat} {s : TcMma.OperandSpec} {a : Bool}
    {ms : List Nat} (hm : X.MmaIssue i d s a ms) : False := by
  obtain ⟨_, h⟩ := hi
  obtain ⟨_, h'⟩ := hm
  rw [h] at h'
  cases h'

/-- The operand bytes of a copy are bytes of A below its source size. -/
private theorem cpIssue_footprint_bound (hi : X.CpIssue i c) {isB : Bool} {k : Nat} {l : Loc}
    (h : X.MmaFootprint i isB k l) : isB = false ∧ k < c.ctas.length * c.shape.sourceBytes := by
  rcases h with ⟨_, _, _, _, hm, _⟩ | ⟨c', n, cta, hc, hb, hcta, hdiv, _⟩
  · exact (cpIssue_not_mma hi hm).elim
  · have he := Kind.tc.inj (congrArg Event.kind
      (Option.some.inj (hi.choose_spec.symm.trans hc.choose_spec)))
    obtain rfl := TcKind.cp.inj he
    refine ⟨hb, ?_⟩
    have hlt := (List.getElem?_eq_some_iff.mp hcta).1
    have hp : 0 < c.shape.sourceBytes := by
      cases c.shape <;> simp [TcCpShape.sourceBytes, TcCpShape.rows, TcCpShape.rowBytes]
    apply (Nat.div_lt_iff_lt_mul hp).mp
    exact hdiv ▸ hlt

/-- **A copy has no completion predecessor.** -/
private theorem cpIssue_completionReady (hi : X.CpIssue i c) : TcMma.CompletionReady L X i := by
  intro j hj
  obtain ⟨_, _, _, ⟨_, _, _, _, _, _, _, _, _, hm, _⟩, _⟩ := TcMma.completionPrecedes_iff.mp hj
  exact (cpIssue_not_mma hi hm).elim

/-- **A copy whose bytes have not been read finishes**, reading each source byte from a write
every other write of the byte is ordered with, when the Tensor Memory read rule survives its
finish. -/
private theorem pending_cp_extensionQ (hA : Assumption.WfQuiet sel L K mem0 A)
    (hX : Consistent L K A mem0 X) (hi : X.CpIssue i c)
    (hn : X.async.mmaOperands i = none) (hd : X.async.mmaDone i = false)
    (hguarded : SyncGuarded L K X)
    (hread : ∀ (v : MmaOperands) (ra rb : Nat → Option Ref),
      TcMma.ReadOk L A (X.finishMma i v ra rb))
    (source : Fin (c.ctas.length * c.shape.sourceBytes) → ByteSource X)
    (hfoot : ∀ k, X.MmaFootprint i false k.val (source k).loc)
    (horder : ∀ k w a bs, X.MemWrites w a bs → a.Covers (source k).loc →
      w = (source k).ref ∨ modelCausality L X (source k).loc w (source k).ref ∨
        modelCausality L X (source k).loc (.async i (.mmaRead false k.val)) w) :
    ∃ Y, Consistent L K A mem0 Y ∧ X.le Y ∧ X.size L < Y.size L := by
  let n := c.ctas.length * c.shape.sourceBytes
  let bytes : (isB : Bool) → Fin (if isB then 0 else n) → ByteSource X
    | false => source
    | true => Fin.elim0
  have hfoot' (isB : Bool) (k : Fin (if isB then 0 else n)) :
      X.MmaFootprint i isB k.val (bytes isB k).loc := by
    cases isB
    · exact hfoot k
    · exact Fin.elim0 k
  have hbound {isB k l} (hf : X.MmaFootprint i isB k l) : k < if isB then 0 else n := by
    obtain ⟨rfl, hlt⟩ := cpIssue_footprint_bound hi hf
    exact hlt
  let v := newOperands bytes
  let ra := newSource bytes false
  let rb := newSource bytes true
  have hle : X.le (X.finishMma i v ra rb) := le_finishMma_unstarted hn
  have hov : Hidden L (X.finishMma i v ra rb) := by
    apply newOperands_hidden hX hguarded bytes hle hd hfoot' (fun _ _ _ => hbound)
    intro isB k w a bs hw hc
    cases isB
    · exact horder k w a bs hw hc
    · exact Fin.elim0 k
  have hlength := (newOperands_lengths bytes).1
  have hempty : v.b = [] := List.length_eq_zero_iff.mp (newOperands_lengths bytes).2
  refine ⟨_, consistent_finishCp hX hi hd (cpIssue_completionReady hi) hlength hempty
    (newOperands_rf hX bytes hle hfoot') (finishMma_noFuture hX hle hd) hov
    (hread v ra rb) (hA.quiet hX hle rfl (Execution.quietExt_of_tr rfl)), hle, ?_⟩
  exact finishMma_size (V5.Frame.lt_of_get hX hi.choose_spec) (len_of_get hi.choose_spec) hd

/-- **The sources of the pending copies**: a copy whose bytes have not been read keeps the Tensor
Memory read rule when it finishes, and each of its source bytes has a write every other write of
the byte is ordered with. -/
@[expose]
def CpSourcesT (L : Launch) (A : List Assumption) (X : Execution) : Prop :=
  ∀ i c, X.CpIssue i c → X.async.mmaOperands i = none → X.async.mmaDone i = false →
    (∀ (v : MmaOperands) (ra rb : Nat → Option Ref), TcMma.ReadOk L A (X.finishMma i v ra rb)) ∧
    ∀ k : Fin (c.ctas.length * c.shape.sourceBytes), ∃ src : ByteSource X,
      X.MmaFootprint i false k.val src.loc ∧ ∀ w a bs, X.MemWrites w a bs → a.Covers src.loc →
        w = src.ref ∨ modelCausality L X src.loc w src.ref ∨
          modelCausality L X src.loc (.async i (.mmaRead false k.val)) w

/-- **A maximal execution has completed every copy** whose pending bytes have sources. -/
theorem cp_doneQ (hA : Assumption.WfQuiet sel L K mem0 A)
    (hmax : Maximal L K A mem0 X) (hsg : SyncGuarded L K X) (hcs : CpSourcesT L A X)
    (hi : X.CpIssue i c) : X.async.mmaDone i = true := by
  classical
  by_contra hd
  rw [Bool.not_eq_true] at hd
  cases hn : X.async.mmaOperands i with
  | none =>
    obtain ⟨hread, hsrc⟩ := hcs i c hi hn hd
    exact hmax.not_grows (pending_cp_extensionQ hA hmax.1 hi hn hd hsg hread
      (fun k => (hsrc k).choose) (fun k => (hsrc k).choose_spec.1)
      (fun k => (hsrc k).choose_spec.2))
  | some v =>
    have hs : X.async.mmaStarted i = true := by simp [Snapshot.mmaStarted, hn]
    exact hmax.not_grows (started_mma_inOrderQ hA hmax.1 hs hd (cpIssue_completionReady hi))


end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.VProgress

end

section

public section

/-! # Static safety classes

The seven safety classes of Core's `Unsafe` that are static checks of the decoded program
(`Lib/StaticCode.lean`, `Lib/StaticPoll.lean`, `Lib/StaticCommit.lean`): no cancellation fault,
no cluster barrier fault, no undefined warp matrix instance, canonical poll shapes, valid commit
groups, no unruled tensor-store reduction, and no warp-divergent uniform instruction. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **ERR-CLC**: no cancellation fault. -/
theorem Safe.noClc (_hp : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) :
    ¬ ClcUnsafe L X :=
  noClcUnsafe hX

/-- **ERR-CLUSTER-BARRIER**: no cluster barrier fault. -/
theorem Safe.noClusterFault (_hp : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) :
    ¬ ClusterFault L X :=
  Proof.noClusterFault hX

/-- **ERR-WARP-MATRIX**: no undefined warp matrix instance. -/
theorem Safe.noMatrix (_hp : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) :
    ¬ MatrixUnsafe L Assumptions.all X :=
  noMatrixUnsafe hX

/-- **ERR-POLL-SHAPE**: every poll is a canonical spin. -/
theorem Safe.noPollShape (_hp : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) :
    ¬ PollShapeUnsafe kernel X :=
  noPollShapeUnsafe hX

/-- **ERR-TC-COMMIT**: every commit targets an existing group. -/
theorem Safe.noTcCommit (hp : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) :
    ¬ TcCommitUnsafe L X :=
  noTcCommitUnsafe hp hX

/-- **ERR-REDUCTION-NO-RULE**: no reduction without a rule. -/
theorem Safe.noTensorStore (_hp : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) :
    ¬ TensorStoreUnsafe Assumptions.all X :=
  noTensorStoreUnsafe hX

/-- **ERR-NONUNIFORM-GUARD**: no warp-divergent control flow at a uniform instruction. -/
theorem Safe.noWarpDivergence (_hp : Pre P L mem0) {X : Execution}
    (_hX : Consistent L kernel Assumptions.all mem0 X) :
    ¬ WarpDivergent L kernel Assumptions.all X :=
  noWarpDivergent

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top

end

section

public section

/-! # The progress classes

An open obligation of a maximal, followed execution of a safe launch (`Descent.Obl`) is of one
class, by the next event of a lane (never by its state):

* a pending released lane that steps or whose next event is a failed poll (`next_cls`, from the
  roles' rows `NextRow.Next`, proved: `Prog.nextRow`);
* a failed poll at one of the sixteen `mbarrier` waits (`poll_pcs`), grouped by channel:
  `qTma` (1931, proved: `Prog/QTmaPoll.lean`), the MMA lane's `qUtccp` (1983, proved:
  `Prog/QUtccpPoll.lean`), `dequantReady` (2012, proved: `Prog/DequantReadyPoll.lean`),
  `close` (2209, proved: `Prog/ClosePoll.lean`), the other `qUtccp` waiters (2205, 2644),
  `coord` (ready waits 264, 2234, proved: `Prog/CoordReadyPoll.lean`; free waits 2446, 2534),
  `qkDone` (272, proved: `Prog/QkDonePoll.lean`), `svDone` (1184, 2684, proved:
  `Prog/SvDonePoll.lean`), `soReady` (2107, proved: `Prog/SoReadyPoll.lean`), the raw ring's
  free wait (2245, proved: `Prog/RawFreePoll.lean`) and ready wait (2677, proved:
  `Prog/RawReadyPoll.lean`) (`Prog.PollSteps`);
* a pending lane that is not released: it is blocked by its last event (`Prog.BlockedSteps`;
  proved: `Prog/Blocked.lean`);
* the asynchronous items: the tensor loads (`tensor`), the `tcgen05.mma`/`cp` completions and
  their commits (`tc`, proved: `Prog/Tc.lean`), the tensor stores' drain (`store`, proved from
  the stores' publication
  `Prog.StorePub`, from warpgroup 0's output facts `Prog.outRows`: `Prog/Store.lean`), the
  tensor memory's release (`tmem`, proved: `Prog/Tmem.lean`),
  and the bulk copies, asynchronous arrivals and cluster launch control (`other`, proved:
  `Prog/Other.lean`) (`Prog.AsyncSteps`).

Every class is proved; the inputs of the classes are the premise `Top.Inputs`
(`Top/Inputs.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

/-- The `qTma` wait. -/
@[expose]
def Prog.qTmaSites : List Nat := [1931]
/-- The MMA lane's `qUtccp` wait. -/
@[expose]
def Prog.qUtccpMmaSites : List Nat := [1983]

/-- The other `qUtccp` waits: the TMA lane's and the dequant lanes'. -/
@[expose]
def Prog.qUtccpSites : List Nat := [2205, 2644]
/-- The coordination ring's waits. -/
@[expose]
def Prog.coordSites : List Nat := [264, 2234, 2446, 2534]
/-- The coordination ring's ready waits (warpgroup 0's and the TMA lane's). -/
@[expose]
def Prog.coordReadySites : List Nat := [264, 2234]
/-- The coordination ring's free waits (the index lanes'). -/
@[expose]
def Prog.coordFreeSites : List Nat := [2446, 2534]
/-- The `S = QK` completion wait. -/
@[expose]
def Prog.qkDoneSites : List Nat := [272]
/-- The `O += SV` completion waits. -/
@[expose]
def Prog.svDoneSites : List Nat := [1184, 2684]
/-- The dequantized tile's wait. -/
@[expose]
def Prog.dequantReadySites : List Nat := [2012]
/-- The softmax output's wait. -/
@[expose]
def Prog.soReadySites : List Nat := [2107]
/-- The closing wait of the TMA lane. -/
@[expose]
def Prog.closeSites : List Nat := [2209]
/-- The raw tile ring's free wait (the TMA lane's). -/
@[expose]
def Prog.rawFreeSites : List Nat := [2245]
/-- The raw tile ring's ready wait (the dequant lanes'). -/
@[expose]
def Prog.rawReadySites : List Nat := [2677]

/-- **A failed poll at a pc of `pcs` steps.** -/
@[expose]
def Prog.PollSteps (P : Params) (L : Launch) (m : Mem0) (pcs : List Nat) : Prop :=
  SafeGoal kernel Assumptions.all L m → ∀ X, Maximal L kernel Assumptions.all m X →
    Follow P L X → ∀ {g pc : Nat}, pc ∈ pcs → V5.Frame.Pending L X g → Step.Released L X g →
    FailsAt L m X g pc → V5.Progress.Steps (timed P L) m X (.thread g)

/-- **A pending lane that is not released steps.** -/
@[expose]
def Prog.BlockedSteps (P : Params) (L : Launch) (m : Mem0) : Prop :=
  SafeGoal kernel Assumptions.all L m → ∀ X, Maximal L kernel Assumptions.all m X →
    Follow P L X → ∀ {g : Nat}, V5.Frame.Pending L X g → ¬ Step.Released L X g →
    V5.Progress.Steps (timed P L) m X (.thread g)

/-- **An open asynchronous obligation of `os` steps.** -/
@[expose]
def Prog.AsyncSteps (P : Params) (L : Launch) (m : Mem0) (os : List Descent.Obligation) : Prop :=
  SafeGoal kernel Assumptions.all L m → ∀ X, Maximal L kernel Assumptions.all m X →
    Follow P L X → ∀ o ∈ os, Descent.Obl L X o → V5.Progress.Steps (timed P L) m X o

/-- **The output stores' publication** (the open part of the store class, `split_of`
`prog.store`): in a consistent followed execution, each source byte of an output tensor store
(warpgroup 0's elected lanes, pcs 1358, 1516, 1673, 1831) has a covering write ordered before the
store's read of it (`Step.StoreDone.VisibleReadSources`, its first half). The writes are warpgroup
0's staging stores (`MemRow.Wg0Stage`, inside the store's box `wg0Stage_box`): each lane stores its
row of the chunk, makes a proxy fence and passes barrier 9 (128 threads) before the elected lane
issues the store. -/
@[expose]
def Prog.StorePub (P : Params) (L : Launch) (m : Mem0) : Prop :=
  ∀ X, Consistent L kernel Assumptions.all m X → Follow P L X → ¬ HasUb X →
    ∀ i a s, X.TensorStoreIssue i a s → ∀ slot loc, TensorStore.destination s slot = some loc →
      ∃ w b bs, X.MemWrites w b bs ∧ b.Covers (s.sharedLoc slot) ∧
        ByteCausality L X (s.sharedLoc slot) w (storeSlotReadRef i slot)

/-- The coordination ring's waits are its ready and its free waits. -/
theorem Prog.coord_split {pc : Nat} (h : pc ∈ Prog.coordSites) :
    pc ∈ Prog.coordReadySites ∨ pc ∈ Prog.coordFreeSites := by
  simp only [Prog.coordSites, Prog.coordReadySites, Prog.coordFreeSites, List.mem_cons,
    List.not_mem_nil, or_false] at h ⊢
  omega

/-- **The sixteen waits by class.** -/
theorem Prog.sites_cls {pc : Nat}
    (h : pc ∈ [264, 272, 1184, 1931, 1983, 2012, 2107, 2205, 2209, 2234, 2245, 2446, 2534,
      2644, 2677, 2684]) :
    pc ∈ Prog.qTmaSites ∨ pc ∈ Prog.qUtccpMmaSites ∨ pc ∈ Prog.qUtccpSites ∨
      pc ∈ Prog.coordSites ∨ pc ∈ Prog.qkDoneSites ∨ pc ∈ Prog.svDoneSites ∨
      pc ∈ Prog.dequantReadySites ∨ pc ∈ Prog.soReadySites ∨ pc ∈ Prog.closeSites ∨
      pc ∈ Prog.rawFreeSites ∨ pc ∈ Prog.rawReadySites := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp only [Prog.qTmaSites, Prog.qUtccpMmaSites, Prog.qUtccpSites, Prog.coordSites,
    Prog.qkDoneSites, Prog.svDoneSites, Prog.dequantReadySites, Prog.soReadySites,
    Prog.closeSites, Prog.rawFreeSites, Prog.rawReadySites, List.mem_cons, List.not_mem_nil,
    or_false]
  omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top

end

section

public section

/-! # The inputs: the rows the roles owe, in one bundle

`Top.Inputs P L m` carries to the progress and the safety classes the trace-level rows of the
roles. It has no field left: `Inputs.of_pre` proves it from `Pre`. The full bundles the classes
consume (`MbarRows`, `BarRows`, `RawInputs`, `CoordInputs`,
`WaitRows`, `QueryTime`) are assembled below (`Inputs.mbar`, `Inputs.bar`, `Inputs.raw`,
`Inputs.coord`, `Inputs.wait`, `Inputs.query`) from `Pre`, the following premise of the
execution and the roles' export lemmas.

The dequantized buffer ring's rows are proved: `Inputs.dequant` (the MMA lane's commits,
`mma_svArr`) and `Inputs.drTime` (`DrTime`: `mma_drWait`, `deq_drEarly`, `deq_drExit`).

The mbarrier records' fault freedom (ERR-OBJECT-LIFETIME, `Safe.noTma`) is proved: `Inputs.faults`
(`Protocol/Mbar/Faults.lean`); so is the footprints' disjointness from the mbarriers
(`Safe.threadBytes`, `Safe.asyncBytes`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX PTX.MbarRing

/-- **The rows the roles owe**: none are left, so the structure has no field (`Inputs.of_pre`);
the safety and progress classes still take it as the carrier of the assembled bundles below. -/
structure Inputs (P : Params) (L : Launch) (m : Mem0) : Prop

variable {P : Params} {L : Launch} {m : Mem0}

/-- **The inputs hold** under `Pre`: every row is a role's export (assembled below). -/
theorem Inputs.of_pre (_hp : Pre P L m) : Inputs P L m := ⟨⟩

/-- **The mbarrier rows of every role**, from the roles' exports. -/
theorem Inputs.mbar (_hIn : Inputs P L m) (hp : Pre P L m) (X : Execution)
    (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X) : MbarRows P L X :=
  ⟨mbarRow_startup hp hX hFw, mbarRow_wg1 hp hX hFw, mbarRow_mma hp hX hFw,
    mbarRow_tma hp hX hFw, mbarRow_index hp hX hFw, mbarRow_dequant hp hX hFw,
    mbarRow_wg0 hp hX hFw, mbarRow_place hp hX hFw⟩

/-- **The named-barrier rows of every role**, from the roles' exports. -/
theorem Inputs.bar (_hIn : Inputs P L m) (hp : Pre P L m) (X : Execution)
    (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X) : BarRows P L X :=
  ⟨barRow_startup hp hX hFw, barRow_wg0 hp hX hFw, barRow_wg1 hp hX hFw, barRow_mma hp hX hFw,
    barRow_tma hp hX hFw, barRow_index hp hX hFw, barRow_dequant hp hX hFw,
    barRow_place hp hX hFw⟩

/-- The TMA thread of CTA `c` is a lane of warp 5 of the CTA. -/
private theorem tmaThread_warp (hp : Pre P L m) (X : Execution) (c : Nat) :
    MbarRow.warp L (tmaThread L X c) = 5 ∧ tmaThread L X c / L.block = c := by
  have h := tmaThread_mod (X := X) hp c
  simp only [MbarRow.warp, tidOf_x_eq hp, hp.block]
  omega

/-- **The raw ring's counts**: the TMA lane's (`tmaOne`, `tma_rawArr`, `tma_rawIss`) and the
dequant lanes' arrivals (`dequant_freeArr`). -/
theorem Inputs.raw (_hIn : Inputs P L m) (hp : Pre P L m) (X : Execution)
    (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X) : RawInputs L X :=
  ⟨tmaOne hp hX hFw,
    fun he => tma_rawArr hp hX hFw (tmaThread_warp hp X _).1 (tmaThread_warp hp X _).2 he,
    fun he hm => tma_rawIss hp hX hFw (tmaThread_warp hp X _).1 (tmaThread_warp hp X _).2 he hm,
    fun {c _ _ _ b _} he => dequant_freeArr hp hX hFw
    (by have hb := b.isLt; simp only [MbarRow.warp, deqLane, tidOf_x_eq hp, hp.block]; omega) he⟩

/-- **The coordination ring's counts**: the index lanes', warpgroup 0's and the TMA lane's
arrivals from `index_idxArr`, `wg0_coordArr` and `tma_coordArr`. -/
theorem Inputs.coord (_hIn : Inputs P L m) (hp : Pre P L m) (X : Execution)
    (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X) : CoordInputs L X :=
  ⟨tmaOne hp hX hFw, fun he => index_idxArr hp hX hFw he,
    fun hb he => wg0_coordArr hp hX hFw hb he,
    fun he => tma_coordArr hp hX hFw (tmaThread_warp hp X _).1 (tmaThread_warp hp X _).2 he⟩

/-- **The wait-step rows**: warpgroup 0's, the TMA lane's, the index warp's and the dequant
lanes' from `wg0_waitRow`, `tma_waitRow`, `index_waitRow`, `dequant_waitRow`. -/
theorem Inputs.wait (_hIn : Inputs P L m) (hp : Pre P L m) (X : Execution)
    (_hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X) : WaitRows P L m X :=
  ⟨wg0_waitRow hp hFw, tma_waitRow hp hFw, index_waitRow hp hFw, dequant_waitRow hp hFw⟩

/-- **The `qUtccp` waiters' slot facts**: the TMA lane's from `tma_query_slot`, the dequant
lanes' from `dequant_slot_wait`. -/
theorem Inputs.query (_hIn : Inputs P L m) (hp : Pre P L m) (X : Execution)
    (_hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X) : QueryTime P L m X :=
  ⟨fun hat hn => tma_query_slot hp hFw hat hn, fun hd hn => (dequant_slot_wait hp hFw hd hn).ge⟩

/-- **The barrier-0 rows** (`Protocol/Mbar/Bar0.lean`): the count from the barrier rows
(`bar0_count`), the exit from `bar0_exit`. -/
theorem Inputs.bar0 (hIn : Inputs P L m) (hp : Pre P L m) (X : Execution)
    (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X) : Bar0Rows L X :=
  ⟨fun ha hg => bar0_count (hIn.bar hp X hX hFw) ha hg, fun _ he => bar0_exit hp hX hFw he⟩

/-- **The barrier ordinals**: the startup's barrier first and every later one after a barrier
(`bar_first`, `bar_later`), warpgroup 0's lanes of one warp at one ordinal at one pc
(`barOrd_wg0`). -/
theorem Inputs.barOrd (_hIn : Inputs P L m) (hp : Pre P L m) (X : Execution)
    (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X) : BarInputs L X :=
  ⟨bar_first hp hX hFw, fun _ he hpc hb => bar_later hp hX hFw he hpc hb,
    fun hs he he' ha ha' hb hb' hc => barOrd_wg0 hp hX hFw hs he he' ha ha' hb hb' hc⟩

/-- **The startup's initialization rows**: `won` from the startup's history
(`startup_init_won`; an initialization is the startup's, `mbar_use`), `winner` from the
barrier-0 rows (`init_winner`). -/
theorem Inputs.initRows (hIn : Inputs P L m) (hp : Pre P L m) (X : Execution)
    (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X) : InitRows L X where
  won := by
    intro g k n e l hg he hk
    have hm : MbarRow.Names e l := by
      obtain ⟨pc, kd⟩ := e
      simp only at hk
      subst hk
      rfl
    rcases mbar_use (hIn.mbar hp X hX hFw) hg he hm with ⟨hw, -⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ |
      ⟨-, h⟩ | ⟨-, h⟩
    · exact startup_init_won hp hX hFw hg he hk hw
    all_goals
      cases h <;> simp_all [MbarRow.Wait, MbarRow.Arrive, MbarRow.Commit, MbarRow.Issue]
  winner := fun {h f} hh hpass hpos =>
    init_winner hp hX hFw (hIn.bar0 hp X hX hFw) hh hpass hpos

/-- **The dequantized buffer ring's commit row**: the MMA lane's commit of use `u` to `svDone s`
follows `u + 1` successful polls of `dequantReady s` (`mma_svArr`; the lane committing is of
warp 4, `mma_commit_warp`). -/
theorem Inputs.dequant (_hIn : Inputs P L m) (hp : Pre P L m) (X : Execution)
    (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X) : DequantInputs L X :=
  ⟨fun he hm => mma_svArr hp hX hFw (mma_commit_warp hp hX hFw he) he hm⟩

/-- **The time facts of the dequantized buffer ring** (`DrTime`): the MMA lane's wait
(`mma_drWait`), the dequant lanes' arrivals (`deq_drEarly`) and exit (`deq_drExit`). -/
theorem Inputs.drTime (_hIn : Inputs P L m) (hp : Pre P L m) (X : Execution)
    (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X) : DrTime P L m X :=
  ⟨fun hn => mma_drWait hp hX hFw hn,
    fun hub {c a _} hy hlt =>
      deq_drEarly hp hX hFw hub (deqLane_warp hp c a) hy (deqLane_cta hp c a) hlt,
    fun {c _ _ a _} hx => deq_drExit hp hX hFw (deqLane_warp hp c a) (deqLane_cta hp c a) hx⟩

/-- **No record of an mbarrier object faults** (the objects of every family and CTA,
`mbar_fault`), from the rows of the roles. -/
theorem Inputs.faults (hIn : Inputs P L m) (hp : Pre P L m) (X : Execution)
    (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X) (c : Nat) (f : MbarFam) :
    ∀ r ∈ X.objects (mbarLoc L c f), r.fault = none :=
  mbar_fault hp hX hFw (hIn.mbar hp X hX hFw) (hIn.initRows hp X hX hFw) (hIn.bar0 hp X hX hFw)
    (hIn.dequant hp X hX hFw) (hIn.raw hp X hX hFw) (hIn.coord hp X hX hFw) c f

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top

end

section

section
public section
-- Merged from NoTmemInstruction.lean
/-! # ERR-TC-MMA: MMA and copy instances are valid

The safety class of Core's `Unsafe` this file owns (`TcMma.InstructionUnsafe`).
`Safe.W0TraceValid` is the validity of warpgroup 0's trace, proved by `Safe.w0TraceValid`;
`Safe.completed` (`Top/Safe/Completed.lean`) proves the completed MMAs' values from it, and
`Safe.noTmemInstruction` proves the class from those. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **The validity of warpgroup 0's trace**, proved by `Safe.w0TraceValid` (the joint
induction `Safe.w0Joint`). -/
structure Safe.W0TraceValid (P : Params) (L : Launch) (mem0 : Mem0) : Prop where
  /-- The words of warpgroup 0's loop are valid (`W0Trace`, `Iface/W0Epi.lean`): the rescale
  stores' words (`w0_rescale_step`) are then numbers when the accumulator words they scale are. -/
  w0Trace : ∀ X, Consistent L kernel Assumptions.all mem0 X → Follow P L X → ¬ HasUb X →
    ∀ g, MbarRow.warp L g < 4 → W0Trace P X g

/-- **Every MMA issue passes its checks**: an MMA event is the MMA warp's (`TmRace.mma_on`) and
its row states its descriptors. -/
theorem Safe.issueShape (hp : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {i : EvId} {d : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (hi : X.MmaIssue i d s acc mask) : TcMma.IssueShape L i d s mask := by
  obtain ⟨g, k⟩ := i
  obtain ⟨pc, he⟩ := hi
  obtain ⟨-, ⟨⟨-, hlo, hhi⟩, -⟩, -⟩ := TmRace.mma_on hX (tmem_rows hp hX hFw) he
  exact mma_issueShape hp hX hFw he ⟨hlo, hhi⟩

/-- **Every copy issue passes its checks.** -/
theorem Safe.copySafe (hp : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {i : EvId} {c : TcCopy.Spec} (hi : X.CpIssue i c) : TcMma.CopySafe c := by
  obtain ⟨g, k⟩ := i
  obtain ⟨pc, he⟩ := hi
  have hg := V5.Frame.lt_of_get hX he
  rcases TmRace.tc_role (tmem_rows hp hX hFw) hg he rfl with ⟨-, hW⟩ | ⟨⟨-, hlo, hhi⟩, hM⟩ |
    ⟨_, _, _, hc'⟩
  · rcases hW with h | h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨-, _, _, h⟩ <;> cases h
  · exact mma_cpSafe hp hX hFw he ⟨hlo, hhi⟩
  · cases hc'

/-- **ERR-TC-MMA**: MMA and copy instances are valid. -/
theorem Safe.noTmemInstruction (hp : Pre P L mem0) {X : Execution}
    (hCV : ∀ i d s acc mask, X.MmaIssue i d s acc mask →
      TcMma.CompletedValues L Assumptions.all X i)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) :
    ¬ TcMma.InstructionUnsafe L Assumptions.all X :=
  fun hU => hU ⟨fun _ _ _ _ _ hi => ⟨Safe.issueShape hp hX hFw hi,
    hCV _ _ _ _ _ hi⟩, fun _ _ hi => Safe.copySafe hp hX hFw hi,
    collectorSafe_mma hX⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoTmemResource.lean
/-! # ERR-TMEM-RESOURCE: Tensor Memory allocations are valid

The safety class of Core's `Unsafe` this file owns (`Tmem.Pair.ResourceUnsafe`), by the library's
`cta_group::1` protocol (`Lemmas/Tmem/Tmem1Protocol.lean`): warp 0 of each
CTA makes every paired Tensor Memory operation, in group 1, its `n`-th of shape `n` (allocation
of 512 columns, relinquishment, deallocation of 512), the deallocation frees column 0, and a lane
of warp 0 exits after its three (`Safe.tmemOne`). Which operations there are and where is the
rows' (`tmem_res`); the counts and the deallocation's request are the roles' exports
(`startup_tmemShape` through `tmemOps_warp0`, `wg0_deallocOps`, `wg0_exitOps`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **The `cta_group::1` facts of warp 0**, from the rows and the inputs. -/
theorem Safe.tmemOne (hp : Pre P L mem0) (_hIn : Top.Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) :
    Tmem.One.Tmem1Facts L X 0 := by
  have hR := tmem_rows hp hX hFw
  refine { toTmem1Ops := tmemOps_warp0 hp hX hFw, dealloc := ?_, exit := ?_ }
  · intro g k pc grp dst a n hg he
    obtain ⟨rfl, ⟨-, -, h | h⟩ | ⟨hA, -⟩⟩ := tmem_res hR hg he rfl
    · cases h
    · cases h
    · obtain ⟨-, h, -⟩ := wg0_deallocOps hp hX hFw he hA rfl
      cases h
      rfl
  · intro g k pc hg hgw he
    exact wg0_exitOps hp hX hFw he ((warp0_iff hp).2 hgw)

/-- **ERR-TMEM-RESOURCE**: Tensor Memory allocations are valid. -/
theorem Safe.noTmemResource (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) :
    ¬ Tmem.Pair.ResourceUnsafe L X :=
  Tmem.One.no_resource_unsafe hX (Safe.tmemOne hp hIn hX hFw)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoTmemWrites.lean
/-! # ERR-TMEM-RACE (two writes): Tensor Memory writes are ordered

The safety class of Core's `Unsafe` this file owns (`TcMma.WritesUnsafe`). By column class
(`TmRace.writes_safe`, `Protocol/TmemRace/Order.lean`): QK and PV MMAs of one D column are the
one MMA lane's, pipelined in program order; each copy fires once; warpgroup 0's stores of one
lane are one thread's, pipelined. What is still open (`Safe.NoTmemWrites.Rest`) is the
cross-role order of a PV MMA and a rescale store of warpgroup 0 in columns `[0, 256)`
(`TmRace.PvStoreOrder`), which `Top/Safe/NoTmemReads.lean` uses too. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **The PV/rescale order** of a followed execution, from the shared inputs. -/
theorem Safe.pvStore (hp : Pre P L mem0) (hIn : Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) :
    TmRace.PvStoreOrder L X :=
  TmRace.pvStore_order hp hX hFw (hIn.mbar hp X hX hFw) (hIn.initRows hp X hX hFw)
    (hIn.bar0 hp X hX hFw) (tmem_rows hp hX hFw)

/-- **ERR-TMEM-RACE (two writes)**: Tensor Memory writes are ordered. -/
theorem Safe.noTmemWrites (hp : Pre P L mem0) (hIn : Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) :
    ¬ TcMma.WritesUnsafe L X := fun hu =>
  hu (TmRace.writes_safe hp hX hFw (tmem_rows hp hX hFw) (mmaOne hp hX hFw)
    (Safe.pvStore hp hIn hX hFw))

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoUninit.lean
/-! # ERR-MBAR-UNINITIALIZED: every mbarrier operand is initialized and published

The safety class of Core's `Unsafe` this file owns (`MbarUninit`), proved from the mbarrier
channel's startup side (`Protocol/Mbar/`) and the inputs `mbar`, `init`, `bar0` of `Top.Inputs`
(`Safe.init_pub`, also used by `Safe.noTma`).

An event `(h, k)` that names the object `l` and does not initialize it is a use of `h`'s role row
(`mbar_use`), so `l` is the object of a family `f` of `h`'s CTA (`use_cta`), and it follows a
barrier-0 event of `h` (`use_after_bar0`). The CTA has a winner `g` of the pc-31 election that
reaches barrier 0 (`InitRows.winner`), which initializes `f`'s object of the CTA before its
barrier-0 event (`won_inits`); barrier 0 publishes that initialization to `(h, k)` in base
causality order (`bar0_pub`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **An mbarrier use is published**: an event that names the object `l` and does not
initialize it has an initialization of `l` (the CTA winner's, before its barrier 0) that happens
before it. -/
theorem Safe.init_pub (hp : Pre P L mem0) (hIn : Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) {h k : Nat}
    {ev : Event} {l : Loc} (hget : X.get (h, k) = some ev) (hm : MbarRow.Names ev l)
    (hni : ∀ n, ev.kind ≠ .mbInit l n) :
    ∃ c f i, l = mbarLoc L c f ∧ X.MbInit i l f.count ∧ baseCausality L X i (h, k) := by
  have hh := V5.Frame.lt_of_get hX hget
  obtain ⟨f, rfl⟩ := use_cta (mbar_use (hIn.mbar hp X hX hFw) hh hget hm)
  have hpos := use_after_bar0 hp hX hFw hget hm hni
  have hlen : k < (X.tr h).length :=
    (List.getElem?_eq_some_iff.mp (show (X.tr h)[k]? = some ev from hget)).1
  obtain ⟨g, j, kb, mk, inst, pcb, cnt, mode, hcg, hj, hb, h0j, h0b⟩ :=
    (hIn.initRows hp X hX hFw).winner hh (.inl hlen) hpos
  obtain ⟨i, hikb, pc, hgi⟩ := won_inits hp hX hFw hj rfl hb h0j h0b f
  rw [hcg] at hgi
  exact ⟨_, f, (g, i), rfl, ⟨pc, hgi⟩, bar0_pub hp hX hFw (hIn.bar0 hp X hX hFw)
    ⟨V5.Frame.lt_of_get hX hgi, hh, hcg⟩ (bar0_none hikb h0b) hlen hpos⟩

/-- A recorded mbarrier use has an event naming that object. -/
private theorem names_of_use {X : Execution} {i : EvId} {l : Loc} (h : X.UsesMbar i l) :
    ∃ e, X.get i = some e ∧ MbarRow.Names e l := by
  rcases h with ⟨tx, c, r, sc, pc, he⟩ | ⟨s, ⟨pc, he⟩, hc⟩ | ⟨n, pc, he⟩ |
    ⟨s, rank, ⟨pc, he⟩, ht⟩ | ⟨pc, q, ok, acq, sc, he⟩ | ⟨pc, he⟩ |
    ⟨addr, s, ⟨pc, he⟩, hm⟩ | ⟨s, targets, c, ⟨pc, he⟩, hc, hm⟩ | ⟨c, pc, he⟩
  · exact ⟨_, he, rfl⟩
  · exact ⟨_, he, hc⟩
  · exact ⟨_, he, rfl⟩
  · exact ⟨_, he, ⟨rank, ht⟩⟩
  · exact ⟨_, he, rfl⟩
  · exact ⟨_, he, rfl⟩
  · exact ⟨_, he, hm⟩
  · exact ⟨_, he, ⟨c, hc, hm⟩⟩
  · exact ⟨_, he, rfl⟩

/-- **ERR-MBAR-UNINITIALIZED**: every mbarrier operand is initialized and published. -/
theorem Safe.noUninit (hp : Pre P L mem0) (hIn : Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) :
    ¬ MbarUninit L X := by
  rintro ⟨⟨h, k⟩, l, hu, hni, hbad⟩
  obtain ⟨⟨pce, kd⟩, hget, hm⟩ := names_of_use hu
  obtain ⟨-, f, i, -, hi, hc⟩ := Safe.init_pub hp hIn hX hFw hget hm
    fun n hn => hni n ⟨pce, hn ▸ hget⟩
  exact hbad ⟨i, f.count, hi, .inl hc⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoTma.lean
/-! # ERR-OBJECT-LIFETIME: the mbarriers' lifetimes, faults and bytes

The safety class of Core's `Unsafe` this file owns (`TmaUnsafe`), by the library's skeleton for a
kernel without linear copies (`noTmaUnsafeNoCopy`):

* no invalidation (`no_inval`, from the mbarrier rows);
* an object with a record is a family's object of a CTA (`record_issuer`, `use_cta`) and is
  initialized first (`initFirst`);
* the one initialization of an object is published to the issue of each other record
  (`Safe.init_pub`, the CTA winner's initialization before barrier 0, which is the object's one
  initialization by `init_unique`);
* no bulk copy (`noCopy`, a static scan), so no `cp.async` group overlap and no masked range;
* the other records' fault freedom (`Inputs.faults`, from the rings' gates);
* the footprints' disjointness from the objects: a thread's access (`Safe.threadBytes`,
  `mem_noMbar`) and an asynchronous stage's (`Safe.asyncBytes`, `async_below`) end below the
  first mbarrier. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- An initialized mbarrier is a shared object at or above `Region.mbars.lo` of the workspace
(one of the families', `mbar_use`). -/
private theorem mbInit_loc (hp : Pre P L mem0) (hIn : Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) {i : EvId} {l : Loc}
    {c : Nat} (hM : X.MbInit i l c) :
    l.space = .shared ∧ L.sharedBase + Region.mbars.lo ≤ l.addr := by
  obtain ⟨pci, hgi⟩ := hM
  have hmo : MbarRow.Names ⟨pci, .mbInit l c⟩ l := by simp [MbarRow.Names]
  have hgiValid := V5.Frame.lt_of_get hX hgi
  obtain ⟨f, rfl⟩ := use_cta (mbar_use (hIn.mbar hp X hX hFw) hgiValid hgi hmo)
  have hoff := (MbarFam.off_range f).1
  simp only [MbarRow.loc, mbarLoc, Region.lo]
  exact ⟨trivial, by omega⟩

/-- **No access of a thread covers a byte of an initialized mbarrier**: the mbarrier is at or
above `Region.mbars.lo` of the workspace (`mbInit_loc`), and every memory access of a launched
lane is global, or shared and ending below the mbarriers (`access_place`). -/
theorem Safe.threadBytes (hp : Pre P L mem0) (hIn : Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) {e : EvId} {a : Acc}
    {w : Bool} {i : EvId} {l : Loc} {c : Nat} {b : Loc} (hI : X.Access e a w)
    (hM : X.MbInit i l c) (hc : a.Covers b) : ¬ Acc.Covers { loc := l, size := 8 } b := by
  obtain ⟨hls, hla⟩ := mbInit_loc hp hIn hX hFw hM
  obtain ⟨g, k⟩ := e
  rintro ⟨hs, -, hlo, -⟩
  have hs' : b.space = l.space := hs
  have hlo' : l.addr ≤ b.addr := hlo
  obtain ⟨hbs, -, -, hhi⟩ := hc
  rcases access_place hp hX hFw hI with hg | ⟨-, -, -, hb⟩
  · rw [hs', hls, hg] at hbs
    cases hbs
  · omega

/-- **No asynchronous stage covers a byte of an initialized mbarrier**: the mbarrier is at or
above `Region.mbars.lo` (`mbInit_loc`), and every shared byte an asynchronous stage accesses is
below it (`async_below`). -/
theorem Safe.asyncBytes (hp : Pre P L mem0) (hIn : Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) {i : EvId}
    {p : AsyncCopy.Part} {a : Acc} {w : Bool} {j : EvId} {l : Loc} {c : Nat} {b : Loc}
    (hI : X.Intent (.async i p) a w) (hM : X.MbInit j l c) (hc : a.Covers b) :
    ¬ Acc.Covers { loc := l, size := 8 } b := by
  obtain ⟨hls, hla⟩ := mbInit_loc hp hIn hX hFw hM
  rintro ⟨hs, -, hlo, -⟩
  have hs' : b.space = .shared := (show b.space = l.space from hs).trans hls
  have hlo' : l.addr ≤ b.addr := hlo
  obtain ⟨g, k⟩ := i
  obtain ⟨-, -, hb⟩ := async_below hp hX hFw hI hc hs'
  omega

/-- **ERR-OBJECT-LIFETIME**: no mbarrier fault, every record inside its object's lifetime, no
access of an object's bytes, no linear copy fault. -/
theorem Safe.noTma (hp : Pre P L mem0) (hIn : Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) :
    ¬ TmaUnsafe L mem0 X := by
  have hR := hIn.mbar hp X hX hFw
  have hI := hIn.initRows hp X hX hFw
  have hloc : ∀ {l r}, r ∈ X.objects l → ∃ c f, l = mbarLoc L c f := by
    intro l r hr
    obtain ⟨ev, hget, hm, -⟩ := record_issuer hX hr
    generalize r.id.issuer = u at hget
    obtain ⟨h, k⟩ := u
    obtain ⟨f, hl⟩ := use_cta (mbar_use hR (V5.Frame.lt_of_get hX hget) hget hm)
    exact ⟨_, f, hl⟩
  refine noTmaUnsafeNoCopy hX (no_inval hX hR) (fun l hne => ?_)
    (fun l e c he s hs hn => ?_) (fun l r hr hn => ?_)
    (fun e a w i l c b hI hM hc => ?_)
    (fun _ _ h => noCopy hX h)
  · obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨c, f, rfl⟩ := hloc hr
    exact ⟨_, initFirst hp hX hFw hR hI (hIn.bar0 hp X hX hFw) c f⟩
  · obtain ⟨c, f, rfl⟩ := hloc hs
    obtain ⟨ev, hget, hm, hii⟩ := record_issuer hX hs
    generalize s.id.issuer = u at hget ⊢
    obtain ⟨h, k⟩ := u
    have hni : ∀ n, ev.kind ≠ .mbInit (mbarLoc L c f) n := fun n hk => by
      obtain ⟨n', hn'⟩ := hii ⟨n, hk⟩
      exact hn n' hn'
    obtain ⟨_, _, i, -, ⟨pci, hi⟩, hc⟩ := Safe.init_pub hp hIn hX hFw hget hm hni
    obtain ⟨pce, he⟩ := he
    obtain ⟨rfl, -⟩ := init_unique hp hX hFw hR hI hi he
    exact .inl hc
  · obtain ⟨c, f, rfl⟩ := hloc hr
    exact hIn.faults hp X hX hFw c f r hr
  · cases e with
    | thread e => exact Safe.threadBytes hp hIn hX hFw hI hM hc
    | async i' p => exact Safe.asyncBytes hp hIn hX hFw hI hM hc

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from TmEnv.lean
/-! # The facts the values of the Tensor Memory words are built on

`Safe.TmEnv`: the facts every proof about the values of the MMA lane's results and of the words a
lane loads takes (the mbarrier records do not fault, the allocation outlives the MMAs, the
dequantized tiles are valid, the operand elements decode, the rescale stores' words are numbers);
`Safe.tmEnv` proves them from the inputs and the validity of warpgroup 0's trace. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **The mbarrier records do not fault**, so the Tensor Core order is acyclic. -/
theorem Safe.guarded (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) :
    SyncGuarded L kernel X :=
  guardedOfNoObjectFault hX fun l r hr => by
    cases hf : r.fault with
    | none => rfl
    | some f => exact absurd (.inl ⟨l, r, hr, by simp [hf]⟩) (Safe.noTma hp hIn hX hFw)

/-- **The facts of the values that need no validity of warpgroup 0's words**: the allocation
outlives the MMAs and the dequantized tiles are valid. -/
structure Safe.TmBase (L : Launch) (X : Execution) : Prop where
  hmd : Tmem.AccessCp.AsyncDoneDealloc L X
  hv : ∀ h k, NoUbBefore X h k → DqValid X h k

/-- **The base facts of the values hold.** -/
theorem Safe.tmBase (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) : Safe.TmBase L X :=
  ⟨TmRace.dealloc_async hp hX hFw (hIn.bar hp X hX hFw) (hIn.mbar hp X hX hFw)
    (hIn.initRows hp X hX hFw) (hIn.bar0 hp X hX hFw) (hIn.dequant hp X hX hFw),
   fun h k => dq_valid hp hX hFw (hIn.mbar hp X hX hFw) (hIn.initRows hp X hX hFw)
    (hIn.bar0 hp X hX hFw) (hIn.raw hp X hX hFw) (noUbInner hX) (hIn.coord hp X hX hFw) h k⟩

/-- **The facts of the values**: the allocation outlives the MMAs, the dequantized tiles are valid,
the operand elements of every done MMA decode, the rescale stores' words are numbers. -/
structure Safe.TmEnv (L : Launch) (X : Execution) : Prop where
  hmd : Tmem.AccessCp.AsyncDoneDealloc L X
  hv : ∀ h k, NoUbBefore X h k → DqValid X h k
  hE : MmaElements X
  hS : RescaleStep L X

/-- **The facts of the values hold.** -/
theorem Safe.tmEnv (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hR : Safe.W0TraceValid P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X) :
    Safe.TmEnv L X := by
  have hb := Safe.tmBase hp hIn hX hFw
  exact ⟨hb.hmd, hb.hv,
    TmRace.mma_elements hp hX hFw (hIn.mbar hp X hX hFw) (hIn.initRows hp X hX hFw)
      (hIn.bar0 hp X hX hFw) (hIn.dequant hp X hX hFw) hb.hv
      (fun _ _ _ _ _ hi => Safe.issueShape hp hX hFw hi) (tmem_rows hp hX hFw)
      (mmaOne hp hX hFw) (Safe.tmemOne hp hIn hX hFw) hb.hmd
      (TmRace.pv_a_elements hp hX hFw (hIn.mbar hp X hX hFw) (hIn.initRows hp X hX hFw)
        (hIn.bar0 hp X hX hFw) (hIn.bar hp X hX hFw)
        (fun _ _ _ _ _ hi => Safe.issueShape hp hX hFw hi) (tmem_rows hp hX hFw)
        (hR.w0Trace X hX hFw hnu)),
    w0_rescale_step hp hX hFw (hR.w0Trace X hX hFw hnu)⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from QkElem.lean
/-! # The operand elements of the QK MMAs need no validity of warpgroup 0's words

The A elements of a QK MMA are the query tile's, the B elements the dequantized tiles': neither
reads a word warpgroup 0 stores. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **The operand elements of the QK MMAs decode.** -/
theorem Safe.qkElements (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) :
    QkElements X := by
  have hb := Safe.tmBase hp hIn hX hFw
  intro g i pc s acc mask he
  refine TmRace.mma_elem_at hp hX hFw (hIn.mbar hp X hX hFw) (hIn.initRows hp X hX hFw)
    (hIn.bar0 hp X hX hFw) (hIn.dequant hp X hX hFw) hb.hv
    (fun _ _ _ _ _ hi => Safe.issueShape hp hX hFw hi) (tmem_rows hp hX hFw)
    (mmaOne hp hX hFw) (Safe.tmemOne hp hIn hX hFw) hb.hmd (g, i) ?_
  intro d s' acc' mask' ops row col cell hi _ _ _ hd256
  obtain ⟨pc', he'⟩ := hi
  rw [he] at he'
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he'
  omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from Completed.lean
/-! # The values of the completed MMAs

Every completed MMA's unmasked result is defined (`TcMma.CompletedValues`): by induction along the
the tcgen05 order (`TmRace.completed_values`), from the finiteness of the operand elements and
the validity of warpgroup 0's trace, which makes its rescale stores' words numbers
(`Safe.W0TraceValid`). The class's other checks and the sources of
the reads are proved in `NoTmemInstruction.lean` and `NoTmemSource.lean`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **Every completed MMA has its result**: the unmasked cells of a done MMA have a value. -/
theorem Safe.completed (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hR : Safe.W0TraceValid P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X) :
    ∀ i d s acc mask, X.MmaIssue i d s acc mask →
      TcMma.CompletedValues L Assumptions.all X i := by
  intro i d s acc mask hi
  have env := Safe.tmEnv hp hIn hR hX hFw hnu
  exact TmRace.completed_values hp hX hFw (tmem_rows hp hX hFw) (mmaOne hp hX hFw)
    (Safe.pvStore hp hIn hX hFw) (Safe.guarded hp hIn hX hFw) (Safe.tmemOne hp hIn hX hFw) env.hmd
    (hIn.mbar hp X hX hFw) (hIn.initRows hp X hX hFw) (hIn.bar0 hp X hX hFw)
    (hIn.dequant hp X hX hFw) (hIn.bar hp X hX hFw) env.hE env.hS hi

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end
end

section
public section
-- Merged from NoAssumptionUb.lean
/-! # the assumptions' conditions: no assumption declares the execution unsafe

The safety class of Core's `Unsafe` this file owns (`a.ub`). Of the kernel's assumptions only
the read-only declaration of the `.nc` loads (`Assumptions.ncReadOnly`) has a condition: no
operation writes a byte an `.nc` load of the declared sites covers. The `.nc` loads read the
launch's length arrays, the sink and the index rows, whose bytes `Pre` places apart from the two
buffers the kernel writes (`nc_alloc`: `NcRead.apart`), and every write of the kernel to a global
byte is to one of those two buffers (`global_at`). Nothing is open. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **No write to an `.nc` read's byte**: the read-only declaration's condition fails. -/
theorem Safe.noNcWrite (hp : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X) :
    ¬ Assumptions.ncReadOnly.ub L mem0 X := by
  rintro ⟨⟨g, k⟩, pc, a, bs, w, a', l, he, -, hc, hi, hc'⟩
  have hR := nc_alloc hp hX hFw hnu he rfl l hc
  have hs : l.space ≠ .shared := by rw [hR.space]; decide
  cases global_at hp hX hFw hnu hi hc' hs with
  | lse _ _ hl _ _ => exact hR.apart.2 hl
  | store _ _ _ _ _ _ _ _ hl => exact hR.apart.1 hl

/-- **the assumptions' conditions**: no assumption declares the execution unsafe. -/
theorem Safe.noAssumptionUb (hp : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X) :
    ¬ ∃ a ∈ Assumptions.all, a.ub L mem0 X := by
  rintro ⟨a, ha, hu⟩
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact (show False from hu)
    | exact Safe.noNcWrite hp hX hFw hnu hu

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoRegister.lean
/-! # ERR-SETMAXNREG: setmaxnreg requests are legal

The safety class of Core's `Unsafe` this file owns (`SetMaxNReg.UnsafeAt`). Every thread makes
one request, its first (`request_first`), at its warpgroup's pc (`request_pc`): `dec`/`inc`
and the count are the instruction's there, the same for the lanes of a warpgroup
(`regCount`, `noSetMaxNRegFirst`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX PTX.Proof MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **ERR-SETMAXNREG**: setmaxnreg requests are legal. -/
theorem Safe.noRegister (hp : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X) :
    ¬ SetMaxNReg.UnsafeAt Assumptions.all L X :=
  noSetMaxNRegFirst ⟨by rw [hp.block]; decide, by rw [hp.block]⟩
    (fun g => regCount (warp L g))
    (fun g k pc inc n inst he => request_value hp hX hFw hnu he)
    (fun g h hs => regCount_group hp hs)
    (fun ⟨g, k⟩ pc inc n inst he => request_first hp hX hFw hnu he)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoTensor.lean
/-! # ERR-TENSOR-FILL-VALUE: tensor loads fill with a defined value

The safety class of Core's `Unsafe` this file owns (`TensorUnsafe`), proved by `Safe.noTensor`:
every tensor load reads through the query map or a cache map (`tensor_load_map`), each with the
zero fill of a format that has a zero (bf16, u32), so every written byte is a copied byte or a
byte of the zero. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- The fill and format of the kernel's load maps. -/
private theorem load_fill (hp : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) {i : EvId} {a : Nat}
    {s : TensorCopy.Spec} (h : X.TensorIssue i a s) :
    s.descriptor.fill = .zero ∧ (TensorCopy.zeroValue s.descriptor.format).isSome := by
  have hQ : ∀ y : Σ n, TensorDescriptor.Descriptor n,
      y = ⟨3, mapQ P.qBase 512 32768 (P.s_q * 32768) P.s_q P.b .zero P.qClass⟩ →
      y.2.fill = .zero ∧ (TensorCopy.zeroValue y.2.format).isSome := by
    rintro y rfl
    exact ⟨rfl, rfl⟩
  have hK : ∀ y : Σ n, TensorDescriptor.Descriptor n, KvMap P y →
      (TensorMode.fourRows.transfer y.2).fill = .zero ∧
        (TensorCopy.zeroValue (TensorMode.fourRows.transfer y.2).format).isSome := by
    rintro y (rfl | ⟨-, rfl⟩) <;> exact ⟨rfl, rfl⟩
  rcases tensor_load_map hp hX hFw h with hq | ⟨d0, hd, hk⟩
  · exact hQ _ hq
  · rw [hd]
    exact hK _ hk

/-- **ERR-TENSOR-FILL-VALUE**: tensor loads fill with a defined value. -/
theorem Safe.noTensor (hp : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) :
    ¬ TensorUnsafe X := by
  rintro ⟨i, o, slot, content, ho, hw, hBad⟩
  obtain ⟨⟨address, pc, hi⟩, hok, _⟩ := hX.tensor i o ho
  obtain ⟨hFill, hFormat⟩ := load_fill hp hX hFw ⟨pc, hi⟩
  have he := hok.writes slot content hw
  unfold TensorCopy.source at he
  cases hLoc : o.spec.globalAddress slot with
  | none =>
    simp only [hLoc, hFill] at he
    subst content
    simp only [TensorCopy.Content.byte, Option.map_eq_none_iff] at hBad
    rw [hBad] at hFormat
    cases hFormat
  | some a =>
    rw [hLoc] at he
    obtain ⟨b, _, rfl⟩ := he
    cases hBad

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoTensorAllocation.lean
/-! # ERR-TENSOR-LARGE-OOB: tensor accesses have their backing

The safety class of Core's `Unsafe` this file owns (`TensorAllocationUnsafe`). No tensor prefetch
is issued (`noTensorPrefetch`); a tensor load is a query load or a gather through a cache map
(`tensor_load_map`), a tensor store goes through the output map (`tensor_store_map`). A gather's
map is the main or the extra cache's, whose large class has its backing in `Pre`
(`kvBacking`, `extraKvBacking`).

The query loads and the output stores have their box origin (`tensor_load_origin`,
`tensor_store_origin`), which is inside the tensor (`tile_inBounds`), so they select no
out-of-bounds element. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **ERR-TENSOR-LARGE-OOB**: tensor accesses have their backing. -/
theorem Safe.noTensorAllocation (hp : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X) :
    ¬ TensorAllocationUnsafe L mem0 X := by
  rintro ⟨⟨g, k⟩, ⟨a, s, hi, hBad⟩ | ⟨a, s, hi, hBad⟩ | ⟨a, s, hi, -⟩⟩
  · rcases tensor_load_map hp hX hFw hi with hq | ⟨d0, hd, hK⟩
    · obtain ⟨hrows, c, hc, hor⟩ := tensor_load_origin hp hX hFw hi hq
      have hlt := ctaid_lt hp g
      have hO := hBad.2.1
      rw [hrows] at hO
      exact tile_inBounds hq (x := 64 * c) (by omega) hlt.1 hlt.2 hor hO
    · obtain ⟨hc, -, hb⟩ := hBad
      have hcls : s.descriptor.allocationClass = d0.allocationClass := by rw [hd]; rfl
      have hbase : s.descriptor.base = d0.base := by rw [hd]; rfl
      have key : ∀ {n : Nat} {y : TensorDescriptor.Descriptor n},
          (⟨s.outer, d0⟩ : Σ n, TensorDescriptor.Descriptor n) = ⟨n, y⟩ →
          s.descriptor.allocationClass = y.allocationClass ∧ s.descriptor.base = y.base :=
        fun h => ⟨hcls.trans (congrArg (fun p : Σ n, TensorDescriptor.Descriptor n =>
          p.2.allocationClass) h), hbase.trans (congrArg (fun p : Σ n, TensorDescriptor.Descriptor n
            => p.2.base) h)⟩
      rcases hK with hK | ⟨hex, hK⟩
      · obtain ⟨h1, h2⟩ := key hK
        apply hb
        rw [h2]
        exact hp.kvBacking (h1.symm.trans hc)
      · obtain ⟨h1, h2⟩ := key hK
        apply hb
        rw [h2]
        exact hp.extraKvBacking hex (h1.symm.trans hc)
  · obtain ⟨hw, hrows, c, hc, -, hor⟩ := tensor_store_origin hp hX hFw hnu hi
    have hlt := ctaid_lt hp g
    have hO := hBad.2.1
    rw [hrows] at hO
    have hcol : [0, 64, 256, 320].getD c 0 ≤ 320 := by
      interval_cases c <;> simp
    exact tile_inBounds (tensor_store_map hp hX hFw hi) (x := 128 * MbarRow.warp L g +
      [0, 64, 256, 320].getD c 0) (by omega) hlt.1 hlt.2 hor hO
  · exact noTensorPrefetch hX hi

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoAligned.lean
/-! # ERR-ALIGNED: aligned collectives are warp-uniform

The safety class of Core's `Unsafe` this file owns (`AlignedMismatch`), by class: the code has no
cluster barrier (`noClusterEvent`) and no warp matrix instruction (`noMatrixEvent`); the
`setmaxnreg` class holds because every thread makes one request, its first (`request_first`), at
its warpgroup's pc (`request_pc`), and an `exit` follows it (`request_exit`); the barrier class
is the barrier rows' and ordinals' (`bar_pc`, `bar_unexited`); the warp-collective `tcgen05`
class is `tc_uniform` and `tc_unexited` (`Common/Export/TcAligned.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX PTX.Proof MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0}

private theorem req_kind {pc : Nat} {k : Kind} (h : SetMaxNReg.isRequest ⟨pc, k⟩ = true) :
    ∃ inc n inst, k = .setMaxReg inc n inst := by
  cases k <;> simp_all [SetMaxNReg.isRequest]

/-- The requests of the lanes of a warp are at one pc. -/
private theorem req_pc (hp : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) {e f : EvId} {pe pf : Nat} {ke kf : Kind}
    (hw : SameWarp L e.1 f.1) (he : X.get e = some ⟨pe, ke⟩) (hf : X.get f = some ⟨pf, kf⟩)
    (hme : SetMaxNReg.isRequest ⟨pe, ke⟩ = true) (hmf : SetMaxNReg.isRequest ⟨pf, kf⟩ = true) :
    pe = pf := by
  obtain ⟨inc, n, inst, rfl⟩ := req_kind hme
  obtain ⟨inc', n', inst', rfl⟩ := req_kind hmf
  have h1 := request_pc hp hX hFw hnu he
  have h2 := request_pc hp hX hFw hnu hf
  have hwe := warp_of_sameWarp hp hw
  omega

/-- **ERR-ALIGNED**: aligned collectives are warp-uniform. -/
theorem Safe.noAligned (hp : Pre P L mem0) (hIn : Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X) :
    ¬ AlignedMismatch L kernel X := by
  rintro ⟨c, hc⟩
  cases c with
  | tc =>
    rcases hc with hc | hc
    · obtain ⟨e, f, k, pc, pc', ke, kf, hw, ⟨⟨ev, he1, hev⟩, hk⟩, ⟨⟨fv, hf1, hfv⟩, hk'⟩, he, hf,
        hne⟩ := (AlignedClass.divergent_tc_iff L).mp hc
      rw [he] at he1
      rw [hf] at hf1
      cases he1
      cases hf1
      obtain ⟨hpc, hst⟩ := tc_uniform hp hX hFw hnu hw he hf hev hfv hk hk'
      exact hne.elim (fun h => h hpc) (fun h => h (hst ke kf rfl rfl))
    · obtain ⟨e, f, k, hw, ⟨⟨ev, he, hev⟩, hk⟩, ⟨⟨pcx, hxe⟩, hle⟩⟩ :=
        (AlignedClass.exited_tc_iff L).mp hc
      exact tc_unexited hp hX hFw hnu hw he hev hk hxe hle
  | bar =>
    have hB := hIn.bar hp X hX hFw
    have hO := hIn.barOrd hp X hX hFw
    rcases hc with hc | hc
    · obtain ⟨g, h, i, j, id, id', cnt, cnt', md, md', pc, pc', hw, he, hf, hk, ha, hne⟩ :=
        (AlignedClass.divergent_bar_iff L).mp hc
      exact hne (bar_pc hp hB hO hw he hf rfl rfl hk ha)
    · obtain ⟨e, f, k, hs, ⟨ev, he, hm⟩, rfl, hx⟩ := (AlignedClass.exited_bar_iff L).mp hc
      exact bar_unexited hp hX hFw hB hO hs he hm hx
  | cluster =>
    have hno : ∀ e ev, X.get e = some ev → isCluster ev = false := by
      intro e ⟨pc, k⟩ he
      cases k <;> try rfl
      rename_i op
      exact (noClusterEvent hX he).elim
    rcases hc with ⟨e, f, pe, pf, ke, kf, -, he, -, hme, -⟩ | ⟨e, f, ev, -, he, hme, -⟩
    · rw [AlignedClass.member, hno _ _ he] at hme; cases hme
    · have hme' : isCluster ev = true := hme
      rw [hno _ _ he] at hme'; cases hme'
  | matrix =>
    rcases hc with ⟨e, f, pe, pf, ke, kf, -, he, -, hme, -⟩ | ⟨e, f, ev, -, he, hme, -⟩
    · rw [AlignedClass.member, noMatrixEvent hX he] at hme; cases hme
    · have hme' : isMatrix ev = true := hme
      rw [noMatrixEvent hX he] at hme'; cases hme'
  | setMaxReg =>
    rcases hc with ⟨e, f, pe, pf, ke, kf, hw, he, hf, hme, hmf, -, -, hne⟩ |
      ⟨e, f, ev, -, he, hme, -, ⟨pc, hx⟩, hle⟩
    · have h1 := req_pc hp hX hFw hnu hw he hf hme hmf
      exact hne.elim (fun h => h h1) (fun h => h rfl)
    · obtain ⟨pe, ke⟩ := ev
      obtain ⟨inc, n, inst, rfl⟩ := req_kind hme
      have h0 := request_first hp hX hFw hnu he
      have h1 := request_exit hp hX hFw hnu hx
      have h2 : ((X.tr f.1).take f.2).countP SetMaxNReg.isRequest ≤
          (X.tr f.1).countP SetMaxNReg.isRequest := (List.take_sublist _ _).countP_le
      have h4 : (X.tr f.1).countP SetMaxNReg.isRequest ≤
          ((X.tr e.1).take e.2).countP SetMaxNReg.isRequest := hle
      omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoBarMismatch.lean
/-! # ERR-BARRIER-MISMATCH: the lanes of a warp agree at each barrier

The safety class of Core's `Unsafe` this file owns (`BarMismatch`), proved from the named-barrier
rows and the barrier ordinals (inputs `bar`, `barOrd` of `Top.Inputs`): two lanes of one warp at
their `k`-th barrier event name one barrier with one count (`bar_same`), and no barrier event is a
`bar.arrive` (`bar_sync`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **ERR-BARRIER-MISMATCH**: the lanes of a warp agree on the barrier, count and form. -/
theorem Safe.noBarMismatch (hp : Pre P L mem0) (hIn : Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) :
    ¬ BarMismatch L X := by
  have hR := hIn.bar hp X hX hFw
  rintro (⟨g, h, i, j, id, id', cnt, cnt', pc, pc', hw, hi, hj, hk, hne⟩ |
    ⟨g, h, i, j, id, id', cnt, cnt', md', pc, pc', hw, hi, hj, -, -⟩)
  · have hs := bar_same hp hR (hIn.barOrd hp X hX hFw) hw hi hj rfl rfl hk
    simp only [Kind.bar.injEq] at hs
    obtain ⟨rfl, rfl, -⟩ := hs
    simp at hne
  · obtain ⟨⟨hg, -⟩, -⟩ := hw
    cases bar_sync hR hg hi

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoCtaBar.lean
/-! # ERR-CTA-BARRIER: no CTA barrier arrival faults

The safety class of Core's `Unsafe` this file owns (`CtaBarFault`), by the library's
`NamedBar.no_duplicate_arrival`: the arrivals of one CTA on one barrier pass one count (`bar_cnt`:
the count is the barrier's, `barCnt`), and no arrival is a `bar.arrive` (`bar_sync`), so no
generation is left open by one; both from the named-barrier rows (input `bar` of `Top.Inputs`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **ERR-CTA-BARRIER**: no CTA barrier arrival faults. -/
theorem Safe.noCtaBar (hp : Pre P L mem0) (hIn : Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) :
    ¬ CtaBarFault L X := by
  have hR := hIn.bar hp X hX hFw
  refine NamedBar.no_duplicate_arrival hX
    (fun ⟨g, k⟩ ⟨h, j⟩ id cnt cnt' pc pc' m m' _ he hf => ?_)
    (fun ⟨g, k⟩ key pc cnt j ev _ he _ _ _ => ?_)
  · rw [bar_cnt hR (V5.Frame.lt_of_get hX he) he, bar_cnt hR (V5.Frame.lt_of_get hX hf) hf]
  · cases bar_sync hR (V5.Frame.lt_of_get hX he) he

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoSharedLifetime.lean
/-! # ERR-SHARED-LIFETIME: shared memory outlives its asynchronous uses

The safety class of Core's `Unsafe` this file owns (`SharedLifetimeUnsafe`), by
`Life.no_sharedLifetime` (`Protocol/Life/Use.lean`): every use of shared memory is of the issuing
lane's CTA (`Life.life_own`), a thread's instruction precedes its lane's exit, and an asynchronous
use finishes before an exit of its exited CTA when its operation does:

* a tensor store's source reads (`Life.life_store`: the assumption `storeDrain`);
* an MMA or copy (`Life.life_mma`: the last `svDone` commit, which warpgroup 0's poll at pc 1184
  observes);
* a tensor load's arrival (`Life.life_loads`: a gather's by the dequant lanes' polls of `rawReady`,
  a query load's by the MMA lane's poll of `qTma`);
* a commit's arrival (`Life.life_commit`: the query copy's and the QK commits' by the polls of the
  exited CTA's lanes, the PV commits' by warpgroup 0's poll at pc 1184 and, for an earlier block,
  by the assumption `commitOrder`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **ERR-SHARED-LIFETIME**: shared memory outlives its asynchronous uses. -/
theorem Safe.noSharedLifetime (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X) :
    ¬ SharedLifetimeUnsafe L kernel Assumptions.all X :=
  Life.no_sharedLifetime hp hX hFw (hIn.mbar hp X hX hFw)
    (Life.life_loads hp hX hFw (hIn.mbar hp X hX hFw) (hIn.initRows hp X hX hFw)
      (hIn.bar0 hp X hX hFw) (hIn.raw hp X hX hFw))
    (Life.life_mma hp hX hFw (hIn.bar hp X hX hFw) (hIn.mbar hp X hX hFw)
      (hIn.initRows hp X hX hFw) (hIn.bar0 hp X hX hFw) (hIn.dequant hp X hX hFw))
    (Life.life_commit hp hX hFw (hIn.bar hp X hX hFw) (hIn.mbar hp X hX hFw)
      (hIn.initRows hp X hX hFw) (hIn.bar0 hp X hX hFw) (hIn.dequant hp X hX hFw))
    (Life.life_store hp hX hFw hnu)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoUnalloc.lean
/-! # ERR-UNALLOCATED: every access is to allocated memory

The safety class of Core's `Unsafe` this file owns (`Unalloc`). `Safe.noUnalloc` proves it from
the shared window (`Pre.sharedAllocated`) and the launch's inputs:

* a thread's shared access is a shared read or write of its CTA between the shared base and the
  first mbarrier (`mem_noMbar`); its global access is the LSE store, inside the LSE output
  (`thread_global`, `Pre.lseAllocated`);
* an asynchronous stage's shared byte is a byte of its issuer's CTA below the first mbarrier
  (`async_below`); its global byte is an in-bounds byte of a tensor map, an input or an allocated
  output (`async_global`);
* an mbarrier operand is a family's object of the issuer's CTA (`mbar_use`, `use_cta`), whose 8
  bytes lie below `sharedBytes` (`MbarFam.off_range`);
* a non-coherent read is a length load, the sink's load or an index pair's load of its role,
  whose bytes `Pre` allocates (`nc_alloc`), the idle code's two length loads among them
  (`wg1_ncAlloc`). Nothing is open. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- A byte of a launched CTA's shared window is allocated. -/
private theorem sh_alloc (hp : Pre P L mem0) {c : Nat} (hc : c < L.grid) {l : Loc}
    (hs : l.space = .shared) (hcta : l.cta = c) (hlo : L.sharedBase ≤ l.addr)
    (hhi : l.addr < L.sharedBase + sharedBytes) : mem0 l ≠ none := by
  have h := hp.sharedAllocated c hc (l.addr - L.sharedBase) (by omega)
  obtain ⟨s, c', x⟩ := l
  simp only at hs hcta hlo hhi
  subst hs hcta
  rw [← hp.sharedBase, show L.sharedBase + (x - L.sharedBase) = x by omega] at h
  exact h

/-- A thread's shared byte is allocated (`access_place`). -/
private theorem thread_shared (hp : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) {g k : Nat}
    {a : Acc} {w : Bool} {l : Loc} (hI : X.Access (g, k) a w) (hc : a.Covers l)
    (hs : l.space = .shared) : mem0 l ≠ none := by
  obtain ⟨hcs, hcc, hlo, hhi⟩ := hc
  rcases access_place hp hX hFw hI with hgl | ⟨-, hc', hb, hb'⟩
  · rw [hs, hgl] at hcs
    cases hcs
  · obtain ⟨ev, hget⟩ := PTX.intent_issuer (show X.Intent (.thread (g, k)) a w from hI)
    refine sh_alloc hp (NamedBar.cta_lt (V5.Frame.lt_of_get hX (g := g) (k := k) hget)) hs
      (hcc.trans hc') (by omega) ?_
    simp only [sharedBytes, Region.lo] at hb' ⊢
    omega

/-- **ERR-UNALLOCATED**: every access is to allocated memory. -/
theorem Safe.noUnalloc (hp : Pre P L mem0) (hIn : Inputs P L mem0)
    {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X) :
    ¬ Unalloc mem0 X := by
  rintro (⟨r, a, l, ht, hc, hn⟩ | ⟨e, o, l, hu, hc, hn⟩)
  · rcases ht with ⟨w, hi⟩ | ⟨i, bs, -, hr⟩
    swap
    · obtain ⟨pc, he⟩ := hr
      exact (nc_alloc hp hX hFw hnu he rfl l hc).alloc hn
    by_cases hs : l.space = .shared
    swap
    · cases r with
      | thread e =>
        obtain ⟨g, k⟩ := e
        exact thread_global hp hX hFw hi hc hs hn
      | async i p =>
        obtain ⟨g, k⟩ := i
        exact async_global hp hX hFw hi hc hs hn
    cases r with
    | thread e =>
      obtain ⟨g, k⟩ := e
      exact thread_shared hp hX hFw hi hc hs hn
    | async i p =>
      obtain ⟨g, k⟩ := i
      obtain ⟨h1, h2, h3⟩ := async_below hp hX hFw hi hc hs
      have h3' : l.addr < L.sharedBase + sharedBytes := by
        simp only [sharedBytes, Region.lo] at h3 ⊢; omega
      refine sh_alloc hp (NamedBar.cta_lt ?_) hs h1 h2 h3' hn
      obtain ⟨ev, he⟩ := PTX.intent_issuer hi
      exact V5.Frame.lt_of_get hX (g := g) (k := k) he
  · obtain ⟨ev, he, hm⟩ := names_of_use hu
    obtain ⟨g, k⟩ := e
    have hg := V5.Frame.lt_of_get hX he
    obtain ⟨f, rfl⟩ := use_cta (mbar_use (hIn.mbar hp X hX hFw) hg he hm)
    have hoff := MbarFam.off_range f
    obtain ⟨hs, hcc, hlo, hhi⟩ := hc
    simp only [MbarRow.loc, mbarLoc] at hs hcc hlo hhi
    exact sh_alloc hp (NamedBar.cta_lt hg) hs hcc (by omega)
      (by simp only [sharedBytes]; omega) hn

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoTmemAccess.lean
/-! # ERR-TMEM-ACCESS: Tensor Memory accesses are allocated and in the warp's lanes

The safety class of Core's `Unsafe` this file owns (`Tmem.Pair.AccessUnsafe`), by
`Tmem.AccessCp.no_access_unsafe_cp` (`Lemmas/Tmem/AccessCp.lean`) for the allocating warp 0:

* `Tmem1Facts L X 0`: the `cta_group::1` facts of warp 0 (`Safe.tmemOne`);
* `AccessInfoCp`: every access is a launched thread's MMA, copy, load or store of a cell of its
  CTA below column 512, and no shift is issued (`TmRace.access_info`,
  `Protocol/TmemRace/Access.lean`, from the Tensor Memory rows);
* the allocation by lane 0 of warp 0 (pc 91) happens before every access (through `bar.sync 0`
  at pc 97: `TmRace.alloc_before`, `Protocol/TmemRace/Alloc.lean`);
* the deallocation's orders (`TmRace.dealloc_ldst`, `TmRace.dealloc_async`,
  `Protocol/TmemRace/Dealloc.lean`): every load and store is waited for before the deallocation
  (pc 1840, after barrier 12), and every MMA and copy is done (by the commit that warpgroup 0's
  poll of `svDone` at pc 1184 observes) before it. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **ERR-TMEM-ACCESS**: Tensor Memory accesses are allocated and in the warp's lanes. -/
theorem Safe.noTmemAccess (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) :
    ¬ Tmem.Pair.AccessUnsafe L X :=
  Tmem.AccessCp.no_access_unsafe_cp hX (Safe.tmemOne hp hIn hX hFw)
    (TmRace.access_info hp hX (tmem_rows hp hX hFw))
    ⟨fun hop => TmRace.alloc_before hp hX hFw (hIn.bar0 hp X hX hFw) hop,
      fun hd hc => TmRace.dealloc_ldst hp hX hFw (hIn.bar hp X hX hFw) hd hc⟩
    (TmRace.dealloc_async hp hX hFw (hIn.bar hp X hX hFw) (hIn.mbar hp X hX hFw)
      (hIn.initRows hp X hX hFw) (hIn.bar0 hp X hX hFw) (hIn.dequant hp X hX hFw))

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoTmemReads.lean
/-! # ERR-TMEM-RACE (MMA reads): MMA reads are ordered with writes

The safety class of Core's `Unsafe` this file owns (`TcMma.ReadsUnsafe`), proved from the
PV/rescale order of the writes class (`Safe.pvStore`) and nothing else (`TmRace.reads_safe`):
an accumulator read is a write of the same MMA, ordered as the writes are; an A read of QK MMA
`k` reads only copy `k`'s cells, written before it in the MMA lane's program order (the
pipelined copy→A-read pair); the kernel fires no shift. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **ERR-TMEM-RACE (MMA reads)**: MMA reads are ordered with writes. -/
theorem Safe.noTmemReads (hp : Pre P L mem0) (hIn : Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) :
    ¬ TcMma.ReadsUnsafe L X := fun hu =>
  hu (TmRace.reads_safe hp hX hFw (tmem_rows hp hX hFw) (mmaOne hp hX hFw)
    (Safe.pvStore hp hIn hX hFw))

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoTmemRelease.lean
/-! # ERR-TMEM-NOT-RELEASED: Tensor Memory is released

The safety class of Core's `Unsafe` this file owns (`Tmem.Pair.ReleaseUnsafe`), by the library's
`cta_group::1` protocol (`Tmem.One.no_release_unsafe`) from warp 0's facts (`Safe.tmemOne`): once
every lane has exited, warp 0 has made its three operations, and the deallocation of its
allocation leaves the allocator empty. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **ERR-TMEM-NOT-RELEASED**: Tensor Memory is released. -/
theorem Safe.noTmemRelease (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) :
    ¬ Tmem.Pair.ReleaseUnsafe L X :=
  Tmem.One.no_release_unsafe hX (Safe.tmemOne hp hIn hX hFw)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoTmemSource.lean
/-! # ERR-TMEM-READ-SOURCE: Tensor Memory reads have a source

The safety class of Core's `Unsafe` this file owns (`TcMma.SourceUnsafe`). It has no open part of
its own: the word a source left exists once the completed MMAs have their results
(`TmRace.ld_wrote`, `TmRace.acc_wrote`), which `Safe.completed` proves (`ERR-TC-MMA`); the A reads'
words are `cp_defined`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **ERR-TMEM-READ-SOURCE**: Tensor Memory reads have a source. -/
theorem Safe.noTmemSource (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hR : Safe.W0TraceValid P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X) :
    ¬ TcMma.SourceUnsafe L Assumptions.all X := by
  unfold TcMma.SourceUnsafe
  rw [not_not, TcMma.sourceSafe_iff]
  have hT := tmem_rows hp hX hFw
  have hG : SyncGuarded L kernel X := Safe.guarded hp hIn hX hFw
  have hCV := Safe.completed hp hIn hR hX hFw hnu
  have hCp : TmRace.CpDefined X := cp_defined hp hX hFw (hIn.mbar hp X hX hFw)
    (hIn.initRows hp X hX hFw) (hIn.bar0 hp X hX hFw)
  have hO : MmaOne L X := mmaOne hp hX hFw
  have hmd : Tmem.AccessCp.AsyncDoneDealloc L X :=
    TmRace.dealloc_async hp hX hFw (hIn.bar hp X hX hFw) (hIn.mbar hp X hX hFw)
    (hIn.initRows hp X hX hFw) (hIn.bar0 hp X hX hFw) (hIn.dequant hp X hX hFw)
  refine ⟨fun e j cell hc => ?_, fun i cell hd hc => ?_, fun i cell hd ha => ?_⟩
  · obtain ⟨a, vals, sh, hld, hj, hcell⟩ := hc
    obtain ⟨source, hs⟩ := TmRace.ld_source hp hX hFw (hIn.mbar hp X hX hFw)
      (hIn.initRows hp X hX hFw) (hIn.bar0 hp X hX hFw) (hIn.dequant hp X hX hFw)
      (hIn.bar hp X hX hFw) (Safe.pvStore hp hIn hX hFw) hG (Safe.tmemOne hp hIn hX hFw)
      ⟨a, vals, sh, hld, hj, hcell⟩
      (TmRace.ld_write hp hX hFw (hIn.mbar hp X hX hFw) (hIn.initRows hp X hX hFw)
        (hIn.bar0 hp X hX hFw) (hIn.dequant hp X hX hFw) hld hj hcell)
    obtain ⟨value, hv⟩ := TmRace.ld_wrote hX hCV hCp hld hs
    exact ⟨source, value, hs, hv⟩
  · obtain ⟨source, hs⟩ := TmRace.acc_source hp hX hFw hT hO
      (Safe.pvStore hp hIn hX hFw) hG (Safe.tmemOne hp hIn hX hFw) hmd hc
    obtain ⟨value, hv⟩ := TmRace.acc_wrote hp hX hT hO hG hCV hCp hd hc hs
    exact ⟨source, value, hs, hv⟩
  · exact TmRace.a_source hp hX hFw hT hO
      (hIn.mbar hp X hX hFw) (hIn.initRows hp X hX hFw) (hIn.bar0 hp X hX hFw)
      (Safe.tmemOne hp hIn hX hFw) hmd
      hCp ha

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end
end

end

section

section

public section
-- Merged from QTmaPoll.lean
/-! # Progress class: the failed poll of `qTma` (pc 1931)

A failed poll at pc 1931 is, by the mbarrier rows of the execution that performs it, the MMA
lane's poll of its CTA's `qTma` with parity 0 (`MbarRow.MmaUse.qWait`). The channel blocks it
(`qTma_blk`: an open tensor load), the object's records being fault-free by safety, and the MMA
lane's wait-step row `mma_wait` steps it. Inputs: `Top.Inputs` (`mbar`, `init`, `bar0`); one
MMA lane per CTA is `mmaOne`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0}

/-- The records of an object of a safe launch's consistent execution are fault-free. -/
theorem Prog.fault_free (hs : SafeGoal kernel Assumptions.all L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (l : Loc) :
    ∀ r ∈ X.objects l, r.fault = none := by
  intro r hr
  cases hf : r.fault with
  | none => rfl
  | some f =>
    exact (hs.2 X hX (.inr (.inr (.inr (.inr (.inr (.inl (.inl ⟨l, r, hr, by simp [hf]⟩))))))))
      |>.elim

/-- **The failed poll of `qTma` steps.** -/
theorem Prog.qTmaPoll (hp : Pre P L m) (hIn : Top.Inputs P L m)
    (hF : ∀ X, Consistent L kernel Assumptions.all m X → Follow P L X) :
    Prog.PollSteps P L m Prog.qTmaSites := by
  intro hs X hmax hFw g pc hpc hpd hrel hf
  simp only [Prog.qTmaSites, List.mem_singleton] at hpc
  subst hpc
  obtain ⟨l, q, sc, hn⟩ := hf
  have hn' := hn
  obtain ⟨Y, hY, -, he⟩ := hn'
  have hg := hn.lt
  rcases mbar_use (hIn.mbar hp Y hY (hF Y hY)) hg he rfl with ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, h⟩ |
    ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, -⟩
  · simp only [StartupAt] at hw; omega
  · simp only [Wg0At] at hw; omega
  · cases h with
    | qWait _ hl hk _ =>
      obtain ⟨ok, hk⟩ := hk
      simp only [Kind.wait.injEq] at hk
      obtain ⟨-, rfl, -, -, rfl⟩ := hk
      subst hl
      obtain ⟨-, hblk⟩ := qTma_blk hp hmax.1 hFw (fun Y hY => hIn.mbar hp Y hY (hF Y hY))
        (hIn.initRows hp X hmax.1 hFw) (hIn.bar0 hp X hmax.1 hFw) (mmaOne hp hmax.1 hFw)
        (Prog.fault_free hs hmax.1 _) hn
      exact mma_wait hp hFw hmax (V5.Progress.safe_noUb (hs.2 X hmax.1)) hpd hrel
        (by decide) hn hblk
    | qLoad hpc _ _ => simp [qLoadPcs] at hpc
    | qArrive hpc _ _ | qCommit hpc _ _ | qCopyWait hpc _ _ _ | kvWait hpc _ _
    | qkCommit hpc _ _ | soWait hpc _ _ | svCommit hpc _ _ => simp at hpc
  · simp only [TmaAt] at hw; omega
  · simp only [IndexAt] at hw; omega
  · simp only [DequantAt] at hw; omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from ClosePoll.lean
/-! # Progress class: the TMA lane's failed poll of `lastStoreDone` (pc 2209)

A failed poll at pc 2209 is, by the mbarrier rows of the execution that performs it, the TMA
lane's first poll of its CTA's `lastStoreDone` with parity 0 (`MbarRow.TmaUse.lastWait`). The
channel blocks it (`lastStore_blk`: a warpgroup-0 lane that has not arrived lags behind the
waiter on the time table), the object's records being fault-free by safety, and the TMA lane's
wait-step row `tma_wait` steps it. Inputs: `Top.Inputs` (`mbar`, `init`, `bar0`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0}

/-- **The TMA lane's failed poll of `lastStoreDone` steps.** -/
theorem Prog.closePoll (hp : Pre P L m) (hIn : Top.Inputs P L m)
    (hF : ∀ X, Consistent L kernel Assumptions.all m X → Follow P L X) :
    Prog.PollSteps P L m Prog.closeSites := by
  intro hs X hmax hFw g pc hpc hpd hrel hf
  simp only [Prog.closeSites, List.mem_singleton] at hpc
  subst hpc
  obtain ⟨l, q, sc, hn⟩ := hf
  have hn' := hn
  obtain ⟨Y, hY, htk, he⟩ := hn'
  have hg := hn.lt
  rcases mbar_use (hIn.mbar hp Y hY (hF Y hY)) hg he rfl with ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, -⟩ |
    ⟨hw, h⟩ | ⟨hw, -⟩ | ⟨hw, -⟩
  · simp only [StartupAt] at hw; omega
  · simp only [Wg0At] at hw; omega
  · simp only [MmaAt] at hw; omega
  · cases h with
    | lastWait _ hl hk _ =>
      obtain ⟨ok, hk⟩ := hk
      simp only [Kind.wait.injEq] at hk
      obtain ⟨-, rfl, -, -, rfl⟩ := hk
      subst hl
      have hblk := lastStore_blk hp hmax.1 hFw (hIn.mbar hp X hmax.1 hFw)
        (hIn.initRows hp X hmax.1 hFw) (hIn.bar0 hp X hmax.1 hFw)
        (V5.Progress.safe_noUb (hs.2 X hmax.1)) (Prog.fault_free hs hmax.1 _) hn
      exact tma_wait hp hFw hmax (V5.Progress.safe_noUb (hs.2 X hmax.1)) hpd hrel
        (by decide) hn hblk
    | rawLoad hpc _ _ => simp [rawLoadPcs] at hpc
    | qWait hpc _ _ _ | coordWait hpc _ _ | freeWait hpc _ _ | rawArrive hpc _ _
    | coordFree hpc _ _ => simp at hpc
  · simp only [IndexAt] at hw; omega
  · simp only [DequantAt] at hw; omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from CoordFreePoll.lean
/-! # Progress class: an index lane's failed poll of `coordFree` (pcs 2446, 2534)

A failed poll at pc 2446 or 2534 is, by the mbarrier rows of the execution that performs it, an
index lane's poll of its CTA's `coordFree j` with the parity of its successful polls plus one
(`MbarRow.IndexUse.freeWait`). The channel blocks it (`coordFree_blk`: a consumer of the ring,
warpgroup 0's lane or the CTA's TMA producer, short of the use lags behind the waiter on the
time table; before the first successful poll the object is in phase 0), the object's records
being fault-free by safety, and the index lane's wait-step row (`index_wait`) steps it. Inputs:
`Top.Inputs` (`mbar`, `init`, `bar0`; the ring's proved counts `Inputs.coord`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0}

/-- **An index lane's failed poll of `coordFree` steps.** -/
theorem Prog.coordFreePoll (hp : Pre P L m) (hIn : Top.Inputs P L m)
    (hF : ∀ X, Consistent L kernel Assumptions.all m X → Follow P L X) :
    Prog.PollSteps P L m Prog.coordFreeSites := by
  intro hs X hmax hFw g pc hpc hpd hrel hf
  simp only [Prog.coordFreeSites, List.mem_cons, List.not_mem_nil, or_false] at hpc
  obtain ⟨l, q, sc, hn⟩ := hf
  have hn' := hn
  obtain ⟨Y, hY, htk, he⟩ := hn'
  have hg := hn.lt
  have hub := V5.Progress.safe_noUb (hs.2 X hmax.1)
  rcases mbar_use (hIn.mbar hp Y hY (hF Y hY)) hg he rfl with ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, -⟩ |
    ⟨hw, -⟩ | ⟨hw, h⟩ | ⟨hw, -⟩
  · simp only [StartupAt] at hw; omega
  · simp only [Wg0At] at hw; omega
  · simp only [MmaAt] at hw; omega
  · simp only [TmaAt] at hw; omega
  · cases h with
    | freeWait hpc' hl hk =>
      obtain ⟨ok, hk⟩ := hk
      simp only [Kind.wait.injEq] at hk
      obtain ⟨-, hq, -, -, rfl⟩ := hk
      rw [htk] at hl hq
      subst hl
      have hblk := coordFree_blk hp hmax.1 hFw (hIn.mbar hp X hmax.1 hFw)
        (hIn.initRows hp X hmax.1 hFw) (hIn.bar0 hp X hmax.1 hFw) (hIn.coord hp X hmax.1 hFw)
        hub hpc' (Prog.fault_free hs hmax.1 _) hq hrel hn
      exact index_wait hp hFw hmax hub hpd hrel hw.2 hn hblk
    | readyArrive hpc' _ _ => simp only at hpc'; omega
  · simp only [DequantAt] at hw; omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from CoordReadyPoll.lean
/-! # Progress class: a consumer's failed poll of `coordReady` (pcs 264, 2234)

A failed poll at pc 264 or 2234 is, by the mbarrier rows of the execution that performs it, a
warpgroup-0 lane's (`MbarRow.Wg0Use.coordReady`) or the TMA lane's (`MbarRow.TmaUse.coordWait`)
poll of its CTA's `coordReady j` with the parity of its successful polls. The channel blocks it
(`coordReady_blk`: an index lane short of the use lags behind the waiter on the time table), the
object's records being fault-free by safety, and the lane's wait-step row (`wg0_wait`,
`tma_wait`) steps it. Inputs: `Top.Inputs` (`mbar`, `init`, `bar0`; the ring's proved counts
`Inputs.coord`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0}

/-- **A consumer's failed poll of `coordReady` steps.** -/
theorem Prog.coordReadyPoll (hp : Pre P L m) (hIn : Top.Inputs P L m)
    (hF : ∀ X, Consistent L kernel Assumptions.all m X → Follow P L X) :
    Prog.PollSteps P L m Prog.coordReadySites := by
  intro hs X hmax hFw g pc hpc hpd hrel hf
  obtain ⟨l, q, sc, hn⟩ := hf
  have hn' := hn
  obtain ⟨Y, hY, htk, he⟩ := hn'
  have hg := hn.lt
  have hub := V5.Progress.safe_noUb (hs.2 X hmax.1)
  have hblk := fun {pc : Nat} {s : Fin 4} (hc : pc = 264 ∧ warp L g < 4 ∨ pc = 2234)
      (hq : q = V5.okPolls (loc L g (.coordReady s)) (X.tr g) % 2)
      (hn : VProgress.NextEv L kernel Assumptions.all m X g
        ⟨pc, .wait (loc L g (.coordReady s)) q false true sc⟩) =>
    coordReady_blk hp hmax.1 hFw (hIn.mbar hp X hmax.1 hFw) (hIn.initRows hp X hmax.1 hFw)
      (hIn.bar0 hp X hmax.1 hFw) (hIn.coord hp X hmax.1 hFw) hub hc
      (Prog.fault_free hs hmax.1 _) hq hrel hn
  simp only [Prog.coordReadySites, List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases mbar_use (hIn.mbar hp Y hY (hF Y hY)) hg he rfl with ⟨hw, -⟩ | ⟨hw, h⟩ | ⟨hw, -⟩ |
    ⟨hw, h⟩ | ⟨hw, -⟩ | ⟨hw, -⟩
  · simp only [StartupAt] at hw; omega
  · cases h with
    | coordReady _ hl hk =>
      obtain ⟨ok, hk⟩ := hk
      simp only [Kind.wait.injEq] at hk
      obtain ⟨-, hq, -, -, rfl⟩ := hk
      rw [htk] at hl hq
      subst hl
      rcases hpc with rfl | rfl
      · exact wg0_wait hp hFw hmax hub hpd hrel (by decide) hn
          (hblk (.inl ⟨rfl, hw.1⟩) hq hn)
      · simp only [Wg0At] at hw; omega
    | lastStore hpc' _ _ | qkDone hpc' _ _ | coordFree hpc' _ _ | soReady hpc' _ _
    | svDone hpc' _ _ => simp only at hpc'; omega
  · simp only [MmaAt] at hw; omega
  · cases h with
    | coordWait _ hl hk =>
      obtain ⟨ok, hk⟩ := hk
      simp only [Kind.wait.injEq] at hk
      obtain ⟨-, hq, -, -, rfl⟩ := hk
      rw [htk] at hl hq
      subst hl
      rcases hpc with rfl | rfl
      · simp only [TmaAt] at hw; omega
      · exact tma_wait hp hFw hmax hub hpd hrel (by decide) hn (hblk (.inr rfl) hq hn)
    | rawLoad hpc' _ _ =>
      simp only at hpc'
      rcases hpc with rfl | rfl <;> simp [rawLoadPcs] at hpc'
    | qWait hpc' _ _ _ | lastWait hpc' _ _ _ | freeWait hpc' _ _ | rawArrive hpc' _ _
    | coordFree hpc' _ _ => simp only at hpc'; omega
  · simp only [IndexAt] at hw; omega
  · simp only [DequantAt] at hw; omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from DequantReadyPoll.lean
/-! # Progress class: the MMA lane's failed poll of `dequantReady` (pc 2012)

A failed poll at pc 2012 is, by the mbarrier rows of the execution that performs it, the MMA
lane's poll of its CTA's `dequantReady j` with the parity of its successful polls
(`MbarRow.MmaUse.kvWait`). The channel blocks it (`dequantReady_blk`: a dequant lane short of the
use lags behind the waiter on the time table), the object's records being fault-free by safety,
and the MMA lane's wait-step row `mma_wait` steps it. Inputs: `Top.Inputs` (`mbar`, `init`,
`bar0`; the ring's proved rows `Inputs.dequant`, `Inputs.drTime`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0}

/-- **The MMA lane's failed poll of `dequantReady` steps.** -/
theorem Prog.dequantReadyPoll (hp : Pre P L m) (hIn : Top.Inputs P L m)
    (hF : ∀ X, Consistent L kernel Assumptions.all m X → Follow P L X) :
    Prog.PollSteps P L m Prog.dequantReadySites := by
  intro hs X hmax hFw g pc hpc hpd hrel hf
  simp only [Prog.dequantReadySites, List.mem_singleton] at hpc
  subst hpc
  obtain ⟨l, q, sc, hn⟩ := hf
  have hn' := hn
  obtain ⟨Y, hY, htk, he⟩ := hn'
  have hg := hn.lt
  rcases mbar_use (hIn.mbar hp Y hY (hF Y hY)) hg he rfl with ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, h⟩ |
    ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, -⟩
  · simp only [StartupAt] at hw; omega
  · simp only [Wg0At] at hw; omega
  · cases h with
    | kvWait _ hl hk =>
      obtain ⟨ok, hk⟩ := hk
      simp only [Kind.wait.injEq] at hk
      obtain ⟨-, hq, -, -, rfl⟩ := hk
      rw [htk] at hl hq
      subst hl
      have hblk := dequantReady_blk hp hmax.1 hFw (hIn.mbar hp X hmax.1 hFw)
        (hIn.initRows hp X hmax.1 hFw) (hIn.bar0 hp X hmax.1 hFw) (hIn.dequant hp X hmax.1 hFw)
        (hIn.drTime hp X hmax.1 hFw)
        (V5.Progress.safe_noUb (hs.2 X hmax.1)) (Prog.fault_free hs hmax.1 _) hq hn
      exact mma_wait hp hFw hmax (V5.Progress.safe_noUb (hs.2 X hmax.1)) hpd hrel
        (by decide) hn hblk
    | qLoad hpc _ _ => simp [qLoadPcs] at hpc
    | qArrive hpc _ _ | qWait hpc _ _ _ | qCommit hpc _ _ | qCopyWait hpc _ _ _
    | qkCommit hpc _ _ | soWait hpc _ _ | svCommit hpc _ _ => simp at hpc
  · simp only [TmaAt] at hw; omega
  · simp only [IndexAt] at hw; omega
  · simp only [DequantAt] at hw; omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from QUtccpPoll.lean
/-! # Progress class: the MMA lane's failed poll of `qUtccp` (pc 1983)

A failed poll at pc 1983 is, by the mbarrier rows of the execution that performs it, the MMA
lane's poll of its CTA's `qUtccp` with parity 0 (`MbarRow.MmaUse.qCopyWait`), right after its own
commit. The channel blocks it (`qUtccp_mmaBlk`: the commit's notification is undelivered while
the object's phase is even), the object's records being fault-free by safety, and the MMA lane's
wait-step row `mma_wait` steps it. Inputs: `Top.Inputs` (`mbar`, `init`, `bar0`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0}

/-- **The MMA lane's failed poll of `qUtccp` steps.** -/
theorem Prog.qUtccpMmaPoll (hp : Pre P L m) (hIn : Top.Inputs P L m)
    (hF : ∀ X, Consistent L kernel Assumptions.all m X → Follow P L X) :
    Prog.PollSteps P L m Prog.qUtccpMmaSites := by
  intro hs X hmax hFw g pc hpc hpd hrel hf
  simp only [Prog.qUtccpMmaSites, List.mem_singleton] at hpc
  subst hpc
  obtain ⟨l, q, sc, hn⟩ := hf
  have hn' := hn
  obtain ⟨Y, hY, -, he⟩ := hn'
  have hg := hn.lt
  rcases mbar_use (hIn.mbar hp Y hY (hF Y hY)) hg he rfl with ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, h⟩ |
    ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, -⟩
  · simp only [StartupAt] at hw; omega
  · simp only [Wg0At] at hw; omega
  · cases h with
    | qCopyWait _ hl hk _ =>
      obtain ⟨ok, hk⟩ := hk
      simp only [Kind.wait.injEq] at hk
      obtain ⟨-, rfl, -, -, rfl⟩ := hk
      subst hl
      obtain ⟨hw4, hlo, hhi⟩ := hw
      have hblk := qUtccp_mmaBlk hp hmax.1 hFw (hIn.mbar hp X hmax.1 hFw)
        (hIn.initRows hp X hmax.1 hFw) (hIn.bar0 hp X hmax.1 hFw) (Prog.fault_free hs hmax.1 _)
        hw4 ⟨hlo, hhi⟩ hn
      exact mma_wait hp hFw hmax (V5.Progress.safe_noUb (hs.2 X hmax.1)) hpd hrel
        (by decide) hn hblk
    | qLoad hpc _ _ => simp [qLoadPcs] at hpc
    | qWait hpc _ _ _ | qArrive hpc _ _ | qCommit hpc _ _ | kvWait hpc _ _
    | qkCommit hpc _ _ | soWait hpc _ _ | svCommit hpc _ _ => simp at hpc
  · simp only [TmaAt] at hw; omega
  · simp only [IndexAt] at hw; omega
  · simp only [DequantAt] at hw; omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from QUtccpRestPoll.lean
/-! # Progress class: the TMA and dequant lanes' failed polls of `qUtccp` (pcs 2205, 2644)

A failed poll at pc 2205 or 2644 is, by the mbarrier rows of the execution that performs it, the
TMA lane's (`MbarRow.TmaUse.qWait`) or a dequant lane's (`MbarRow.DequantUse.qWait`) first poll
of its CTA's `qUtccp` with parity 0. The channel blocks it (`qUtccp_restBlk`: the MMA commit's
notification is undelivered, or the CTA's MMA producer has not committed and lags behind the
waiter on the time table), the object's records being fault-free by safety, and the lane's
wait-step row (`tma_wait`, `dequant_wait`) steps it. Inputs: `Top.Inputs` (`mbar`, `init`,
`bar0`; the waiters' slot facts `Inputs.query`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0}

/-- **A failed poll of `qUtccp` by the TMA or a dequant lane steps.** -/
theorem Prog.qUtccpRestPoll (hp : Pre P L m) (hIn : Top.Inputs P L m)
    (hF : ∀ X, Consistent L kernel Assumptions.all m X → Follow P L X) :
    Prog.PollSteps P L m Prog.qUtccpSites := by
  intro hs X hmax hFw g pc hpc hpd hrel hf
  simp only [Prog.qUtccpSites, List.mem_cons, List.not_mem_nil, or_false] at hpc
  obtain ⟨l, q, sc, hn⟩ := hf
  have hn' := hn
  obtain ⟨Y, hY, -, he⟩ := hn'
  have hg := hn.lt
  have hub := V5.Progress.safe_noUb (hs.2 X hmax.1)
  rcases mbar_use (hIn.mbar hp Y hY (hF Y hY)) hg he rfl with ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, -⟩ |
    ⟨hw, h⟩ | ⟨hw, -⟩ | ⟨hw, h⟩
  · simp only [StartupAt] at hw; omega
  · simp only [Wg0At] at hw; omega
  · simp only [MmaAt] at hw; omega
  · cases h with
    | qWait hpc' hl hk _ =>
      obtain ⟨ok, hk⟩ := hk
      simp only [Kind.wait.injEq] at hk
      obtain ⟨-, rfl, -, -, rfl⟩ := hk
      subst hl
      simp only at hpc'
      subst hpc'
      exact tma_wait hp hFw hmax hub hpd hrel (by decide) hn
        (qUtccp_restBlk hp hmax.1 hFw (fun Y hY => hIn.mbar hp Y hY (hF Y hY))
          (hIn.initRows hp X hmax.1 hFw) (hIn.bar0 hp X hmax.1 hFw)
          (hIn.query hp X hmax.1 hFw) hub (.inr (.inl ⟨hw, rfl⟩))
          (Prog.fault_free hs hmax.1 _) hrel hn)
    | rawLoad hpc' _ _ =>
      simp only at hpc'
      rcases hpc with rfl | rfl <;> simp [rawLoadPcs] at hpc'
    | lastWait hpc' _ _ _ | coordWait hpc' _ _ | freeWait hpc' _ _ | rawArrive hpc' _ _
    | coordFree hpc' _ _ => simp only at hpc'; omega
  · simp only [IndexAt] at hw; omega
  · cases h with
    | qWait hpc' hl hk _ =>
      obtain ⟨ok, hk⟩ := hk
      simp only [Kind.wait.injEq] at hk
      obtain ⟨-, rfl, -, -, rfl⟩ := hk
      subst hl
      simp only at hpc'
      subst hpc'
      exact dequant_wait hp hFw hmax hub hpd hrel (by decide) hn
        (qUtccp_restBlk hp hmax.1 hFw (fun Y hY => hIn.mbar hp Y hY (hF Y hY))
          (hIn.initRows hp X hmax.1 hFw) (hIn.bar0 hp X hmax.1 hFw)
          (hIn.query hp X hmax.1 hFw) hub (.inr (.inr ⟨hw, rfl⟩))
          (Prog.fault_free hs hmax.1 _) hrel hn)
    | rawWait hpc' _ _ | svWait hpc' _ _ | readyArrive hpc' _ _ | freeArrive hpc' _ _ =>
      simp only at hpc'; omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from QkDonePoll.lean
/-! # Progress class: warpgroup 0's failed poll of `qkDone` (pc 272)

A failed poll at pc 272 is, by the mbarrier rows of the execution that performs it, a
warpgroup-0 lane's poll of its CTA's `qkDone j` with the parity of its successful polls
(`MbarRow.Wg0Use.qkDone`). The channel blocks it (`qkDone_blk`: an undelivered commit
notification, or the CTA's MMA producer short of the use lags behind the waiter on the time table;
the reuse paths from the score ring, `qkReach`), the object's records being fault-free by safety,
and warpgroup 0's wait-step row `wg0_wait` steps it. Inputs: `Top.Inputs` (`mbar`, `init`,
`bar0`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0}

/-- **Warpgroup 0's failed poll of `qkDone` steps.** -/
theorem Prog.qkDonePoll (hp : Pre P L m) (hIn : Top.Inputs P L m)
    (hF : ∀ X, Consistent L kernel Assumptions.all m X → Follow P L X) :
    Prog.PollSteps P L m Prog.qkDoneSites := by
  intro hs X hmax hFw g pc hpc hpd hrel hf
  simp only [Prog.qkDoneSites, List.mem_singleton] at hpc
  subst hpc
  obtain ⟨l, q, sc, hn⟩ := hf
  have hn' := hn
  obtain ⟨Y, hY, htk, he⟩ := hn'
  have hg := hn.lt
  rcases mbar_use (hIn.mbar hp Y hY (hF Y hY)) hg he rfl with ⟨hw, -⟩ | ⟨hw, h⟩ | ⟨hw, -⟩ |
    ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, -⟩
  · simp only [StartupAt] at hw; omega
  · cases h with
    | qkDone _ hl hk =>
      obtain ⟨ok, hk⟩ := hk
      simp only [Kind.wait.injEq] at hk
      obtain ⟨-, hq, -, -, rfl⟩ := hk
      rw [htk] at hl hq
      subst hl
      have hblk := qkDone_blk hp hmax.1 hFw (hIn.mbar hp X hmax.1 hFw)
        (hIn.initRows hp X hmax.1 hFw) (hIn.bar0 hp X hmax.1 hFw)
        (V5.Progress.safe_noUb (hs.2 X hmax.1)) hw (Prog.fault_free hs hmax.1 _) hq hrel hn
      exact wg0_wait hp hFw hmax (V5.Progress.safe_noUb (hs.2 X hmax.1)) hpd hrel
        (by decide) hn hblk
    | lastStore hpc _ _ | coordReady hpc _ _ | coordFree hpc _ _ | soReady hpc _ _
    | svDone hpc _ _ => simp at hpc
  · simp only [MmaAt] at hw; omega
  · simp only [TmaAt] at hw; omega
  · simp only [IndexAt] at hw; omega
  · simp only [DequantAt] at hw; omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from RawFreePoll.lean
/-! # Progress class: the TMA lane's failed poll of `rawFree` (pc 2245)

A failed poll at pc 2245 is, by the mbarrier rows of the execution that performs it, the TMA
lane's poll of its CTA's `rawFree j` with the parity of its successful polls plus one
(`MbarRow.TmaUse.freeWait`). The channel blocks it (`rawFree_blk`: a dequant lane short of the
use lags behind the waiter on the time table), the object's records being fault-free by safety,
and the TMA lane's wait-step row `tma_wait` steps it. Inputs: `Top.Inputs` (`mbar`, `init`,
`bar0`; the raw ring's proved counts `Inputs.raw`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0}

/-- **The TMA lane's failed poll of `rawFree` steps.** -/
theorem Prog.rawFreePoll (hp : Pre P L m) (hIn : Top.Inputs P L m)
    (hF : ∀ X, Consistent L kernel Assumptions.all m X → Follow P L X) :
    Prog.PollSteps P L m Prog.rawFreeSites := by
  intro hs X hmax hFw g pc hpc hpd hrel hf
  simp only [Prog.rawFreeSites, List.mem_singleton] at hpc
  subst hpc
  obtain ⟨l, q, sc, hn⟩ := hf
  have hn' := hn
  obtain ⟨Y, hY, htk, he⟩ := hn'
  have hg := hn.lt
  rcases mbar_use (hIn.mbar hp Y hY (hF Y hY)) hg he rfl with ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, -⟩ |
    ⟨hw, h⟩ | ⟨hw, -⟩ | ⟨hw, -⟩
  · simp only [StartupAt] at hw; omega
  · simp only [Wg0At] at hw; omega
  · simp only [MmaAt] at hw; omega
  · cases h with
    | freeWait _ hl hk =>
      obtain ⟨ok, hk⟩ := hk
      simp only [Kind.wait.injEq] at hk
      obtain ⟨-, hq, -, -, rfl⟩ := hk
      rw [htk] at hl hq
      subst hl
      have hblk := rawFree_blk hp hmax.1 hFw (hIn.mbar hp X hmax.1 hFw)
        (hIn.initRows hp X hmax.1 hFw) (hIn.bar0 hp X hmax.1 hFw) (hIn.raw hp X hmax.1 hFw)
        (V5.Progress.safe_noUb (hs.2 X hmax.1)) (Prog.fault_free hs hmax.1 _) hq hn
      exact tma_wait hp hFw hmax (V5.Progress.safe_noUb (hs.2 X hmax.1)) hpd hrel
        (by decide) hn hblk
    | rawLoad hpc _ _ => simp [rawLoadPcs] at hpc
    | qWait hpc _ _ _ | lastWait hpc _ _ _ | coordWait hpc _ _ | rawArrive hpc _ _
    | coordFree hpc _ _ => simp at hpc
  · simp only [IndexAt] at hw; omega
  · simp only [DequantAt] at hw; omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from RawReadyPoll.lean
/-! # Progress class: a dequant lane's failed poll of `rawReady` (pc 2677)

A failed poll at pc 2677 is, by the mbarrier rows of the execution that performs it, a dequant
lane's poll of its CTA's `rawReady j` with the parity of its successful polls
(`MbarRow.DequantUse.rawWait`). The channel blocks it (`rawReady_blk`: the CTA's TMA producer,
`tma_producer`, short of the use lags behind the waiter on the time table, or a tensor load is
open), the object's records being fault-free by safety and the lane past barrier 0
(`bar0_before`), and warpgroup 2's wait-step row `dequant_wait` steps it. Inputs: `Top.Inputs`
(`mbar`, `init`, `bar0`; the ring's proved rows `Inputs.raw`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0}

/-- **A dequant lane's failed poll of `rawReady` steps.** -/
theorem Prog.rawReadyPoll (hp : Pre P L m) (hIn : Top.Inputs P L m)
    (hF : ∀ X, Consistent L kernel Assumptions.all m X → Follow P L X) :
    Prog.PollSteps P L m Prog.rawReadySites := by
  intro hs X hmax hFw g pc hpc hpd hrel hf
  simp only [Prog.rawReadySites, List.mem_singleton] at hpc
  subst hpc
  obtain ⟨l, q, sc, hn⟩ := hf
  have hn' := hn
  obtain ⟨Y, hY, htk, he⟩ := hn'
  have hg := hn.lt
  have hub := V5.Progress.safe_noUb (hs.2 X hmax.1)
  rcases mbar_use (hIn.mbar hp Y hY (hF Y hY)) hg he rfl with ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, -⟩ |
    ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, h⟩
  · simp only [StartupAt] at hw; omega
  · simp only [Wg0At] at hw; omega
  · simp only [MmaAt] at hw; omega
  · simp only [TmaAt] at hw; omega
  · simp only [IndexAt] at hw; omega
  · cases h with
    | rawWait _ hl hk =>
      obtain ⟨ok, hk⟩ := hk
      simp only [Kind.wait.injEq] at hk
      obtain ⟨-, hq, -, -, rfl⟩ := hk
      have hb0 := bar0_before hp hY (hF Y hY) he (fun _ h => by cases h) (by simp)
      rw [htk] at hl hq hb0
      subst hl
      have hblk := rawReady_blk hp hmax.1 hFw (hIn.mbar hp X hmax.1 hFw)
        (hIn.initRows hp X hmax.1 hFw) (hIn.bar0 hp X hmax.1 hFw) (hIn.raw hp X hmax.1 hFw) hub
        (fun c hc => by
          obtain ⟨y, hyt, ⟨hyc, hyw, hpre⟩, hone⟩ := tma_producer hp hmax.1 hFw hub hc
          exact ⟨y, hyc, hyt, hyw, hone, hpre⟩)
        hb0 (Prog.fault_free hs hmax.1 _) hq hrel hn
      exact dequant_wait hp hFw hmax hub hpd hrel (by decide) hn hblk
    | qWait hpc _ _ _ | svWait hpc _ _ | readyArrive hpc _ _ | freeArrive hpc _ _ =>
      simp at hpc

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from SoReadyPoll.lean
/-! # Progress class: the MMA lane's failed poll of `soReady` (pc 2107)

A failed poll at pc 2107 is, by the mbarrier rows of the execution that performs it, the MMA
lane's poll of its CTA's `soReady j` with the parity of its successful polls
(`MbarRow.MmaUse.soWait`). The channel blocks it (`soReady_blk`: a warpgroup-0 lane short of the
use lags behind the waiter on the time table; the reuse paths from the score ring, `soReach`),
the object's records being fault-free by safety, and the MMA lane's wait-step row `mma_wait`
steps it. Inputs: `Top.Inputs` (`mbar`, `init`, `bar0`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0}

/-- **The MMA lane's failed poll of `soReady` steps.** -/
theorem Prog.soReadyPoll (hp : Pre P L m) (hIn : Top.Inputs P L m)
    (hF : ∀ X, Consistent L kernel Assumptions.all m X → Follow P L X) :
    Prog.PollSteps P L m Prog.soReadySites := by
  intro hs X hmax hFw g pc hpc hpd hrel hf
  simp only [Prog.soReadySites, List.mem_singleton] at hpc
  subst hpc
  obtain ⟨l, q, sc, hn⟩ := hf
  have hn' := hn
  obtain ⟨Y, hY, htk, he⟩ := hn'
  have hg := hn.lt
  rcases mbar_use (hIn.mbar hp Y hY (hF Y hY)) hg he rfl with ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, h⟩ |
    ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, -⟩
  · simp only [StartupAt] at hw; omega
  · simp only [Wg0At] at hw; omega
  · cases h with
    | soWait _ hl hk =>
      obtain ⟨ok, hk⟩ := hk
      simp only [Kind.wait.injEq] at hk
      obtain ⟨-, hq, -, -, rfl⟩ := hk
      rw [htk] at hl hq
      subst hl
      have hblk := soReady_blk hp hmax.1 hFw (hIn.mbar hp X hmax.1 hFw)
        (hIn.initRows hp X hmax.1 hFw) (hIn.bar0 hp X hmax.1 hFw)
        (V5.Progress.safe_noUb (hs.2 X hmax.1)) (Prog.fault_free hs hmax.1 _) hq hn
      exact mma_wait hp hFw hmax (V5.Progress.safe_noUb (hs.2 X hmax.1)) hpd hrel
        (by decide) hn hblk
    | qLoad hpc _ _ => simp [qLoadPcs] at hpc
    | qArrive hpc _ _ | qWait hpc _ _ _ | qCommit hpc _ _ | qCopyWait hpc _ _ _
    | qkCommit hpc _ _ | kvWait hpc _ _ | svCommit hpc _ _ => simp at hpc
  · simp only [TmaAt] at hw; omega
  · simp only [IndexAt] at hw; omega
  · simp only [DequantAt] at hw; omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from SvDonePoll.lean
/-! # Progress class: a failed poll of `svDone` (pcs 1184, 2684)

A failed poll at pc 1184 or 2684 is, by the mbarrier rows of the execution that performs it,
warpgroup 0's one poll of its CTA's `svDone` after its last block (`MbarRow.Wg0Use.svDone`) or a
dequant lane's poll of `svDone j` with the parity of its successful polls plus one
(`MbarRow.DequantUse.svWait`). The channel blocks it (`svDone_w0Blk`, `svDone_dqBlk`: an
undelivered commit notification, or the CTA's MMA producer short of the waited use lags behind
the waiter on the time table), the object's records being fault-free by safety, and the lane's
wait-step row (`wg0_wait`, `dequant_wait`) steps it. Inputs: `Top.Inputs` (`mbar`, `init`,
`bar0`; the dequantized buffer ring's proved counts `Inputs.dequant`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0}

/-- **A failed poll of `svDone` steps.** -/
theorem Prog.svDonePoll (hp : Pre P L m) (hIn : Top.Inputs P L m)
    (hF : ∀ X, Consistent L kernel Assumptions.all m X → Follow P L X) :
    Prog.PollSteps P L m Prog.svDoneSites := by
  intro hs X hmax hFw g pc hpc hpd hrel hf
  obtain ⟨l, q, sc, hn⟩ := hf
  have hn' := hn
  obtain ⟨Y, hY, htk, he⟩ := hn'
  have hg := hn.lt
  have hub := V5.Progress.safe_noUb (hs.2 X hmax.1)
  simp only [Prog.svDoneSites, List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases mbar_use (hIn.mbar hp Y hY (hF Y hY)) hg he rfl with ⟨hw, -⟩ | ⟨hw, h⟩ | ⟨hw, -⟩ |
    ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, h⟩
  · simp only [StartupAt] at hw; omega
  · cases h with
    | svDone _ hl hk =>
      obtain ⟨ok, hk⟩ := hk
      simp only [Kind.wait.injEq] at hk
      obtain ⟨-, -, -, -, rfl⟩ := hk
      rw [htk] at hl
      subst hl
      rcases hpc with rfl | rfl
      · exact wg0_wait hp hFw hmax hub hpd hrel (by decide) hn
          (svDone_w0Blk hp hmax.1 hFw (hIn.mbar hp X hmax.1 hFw) (hIn.initRows hp X hmax.1 hFw)
            (hIn.bar0 hp X hmax.1 hFw) hub (Prog.fault_free hs hmax.1 _) hrel hn)
      · simp only [Wg0At] at hw; omega
    | lastStore hpc' _ _ | qkDone hpc' _ _ | coordReady hpc' _ _ | coordFree hpc' _ _
    | soReady hpc' _ _ => simp only at hpc'; omega
  · simp only [MmaAt] at hw; omega
  · simp only [TmaAt] at hw; omega
  · simp only [IndexAt] at hw; omega
  · cases h with
    | svWait _ hl hk =>
      obtain ⟨ok, hk⟩ := hk
      simp only [Kind.wait.injEq] at hk
      obtain ⟨-, hq, -, -, rfl⟩ := hk
      have hb0 := bar0_before hp hY (hF Y hY) he (fun _ h => by cases h) (by simp only; omega)
      rw [htk] at hl hq hb0
      subst hl
      rcases hpc with rfl | rfl
      · simp only [DequantAt] at hw; omega
      · exact dequant_wait hp hFw hmax hub hpd hrel (by decide) hn
          (svDone_dqBlk hp hmax.1 hFw (hIn.mbar hp X hmax.1 hFw) (hIn.initRows hp X hmax.1 hFw)
            (hIn.bar0 hp X hmax.1 hFw) (hIn.dequant hp X hmax.1 hFw) hub hb0
            (Prog.fault_free hs hmax.1 _) hq hrel hn)
    | rawWait hpc' _ _ | qWait hpc' _ _ _ | readyArrive hpc' _ _ | freeArrive hpc' _ _ =>
      simp only at hpc'; omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

end

section

public section
-- Merged from Guard.lean
/-! # Synchronization is guarded in a safe launch

The premise `SyncGuarded` of the library's asynchronous and released-lane steps
(`Prog.store`, `Prog.tc`, `VProgress.NextEnvQ.guard`): the objects' records are
fault-free by safety (`Prog.fault_free`) and the program has no releasing store, atomic or thread
fence and spins at every poll (`guardedOfNoObjectFault`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {L : Launch} {m : Mem0}

/-- **Synchronization is guarded** in a consistent execution of a safe launch. -/
theorem Prog.guarded (hs : SafeGoal kernel Assumptions.all L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) : SyncGuarded L kernel X :=
  guardedOfNoObjectFault hX fun l r hr => Prog.fault_free hs hX l r hr

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from Store.lean
/-! # Progress class: the tensor stores' drain

An issued output store that is not fully done steps when the stores'
sources are fixed (`Prog.storeSources`): every tensor store of the program
is a valid tile write without a reduction (`tensorStoreForm`), each byte it reads has a covering
write ordered before the read (the stores' publication, `Prog.storePub`, from warpgroup 0's
output facts, `Prog.outRows`), and every such
write has a byte there (`wbyte_of_write`). Synchronization is guarded by safety (`Prog.guarded`)
and the assumptions' constraints survive the quiet extension (`wfQuiet_all`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {m : Mem0}

/-- **The tensor stores' sources are fixed** in a consistent followed execution. -/
theorem Prog.storeSources (hpub : Prog.StorePub P L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X) (hnu : ¬ HasUb X) :
    ∀ i a s, X.TensorStoreIssue i a s → TensorStore.Valid (i.1 / L.block) s ∧
      s.reduce = none ∧ Step.StoreDone.VisibleReadSources L X i s := by
  intro i a s hi
  obtain ⟨hv, -, hred⟩ := tensorStoreForm hX hi
  exact ⟨hv, hred, fun slot loc hd =>
    ⟨hpub X hX hFw hnu i a s hi slot loc hd, fun _ _ _ hw hc _ => wbyte_of_write hX hw hc⟩⟩

/-- **Warpgroup 0's output trace facts** (`OutRows`): its exports `wg0_outIssue`,
`wg0_outStage`, `wg0_outExit`. -/
theorem Prog.outRows (hp : Pre P L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X) (hnu : ¬ HasUb X) :
    OutRows P L X where
  issue hi := wg0_outIssue hp hX hFw hnu hi
  stage hy hw hc he hcnt := wg0_outStage hp hX hFw hnu hy hw hc he hcnt
  exit hw he := by
    have := wg0_outExit hp hX hFw hw he
    simp only [outOrd]
    omega

/-- **The output stores' publication** (`out_pub`), from the barrier rows and warpgroup 0's
output facts. -/
theorem Prog.storePub (hp : Pre P L m)
    (hB : ∀ X, Consistent L kernel Assumptions.all m X → Follow P L X → BarRows P L X) :
    Prog.StorePub P L m :=
  fun X hX hFw hnu _ _ _ hi slot _ _ =>
    out_pub hp hX (hB X hX hFw) (Prog.outRows hp hX hFw hnu) hi slot

/-- **An open store obligation steps.** -/
theorem Prog.store (hpub : Prog.StorePub P L m) : Prog.AsyncSteps P L m [.store] := by
  intro hs X hmax hFw o ho hob
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  subst ho
  obtain ⟨i, a, s, hi, hn⟩ : ∃ i a s, X.TensorStoreIssue i a s ∧
      ¬ ∃ o, X.tensorStores i = some o ∧ o.effects.fullDone = true := by
    by_contra hc
    push Not at hc
    exact hob (fun i a s hi => hc i a s hi)
  have hnu := V5.Progress.safe_noUb (hs.2 X hmax.1)
  obtain ⟨hv, hred, hsrc⟩ := Prog.storeSources hpub hmax.1 hFw hnu i a s hi
  exact .inl (Step.StoreDone.pending_issue_visible_inOrderQ wfQuiet_all hmax.1
    ⟨a, hi⟩ hv hn hsrc (Prog.guarded hs hmax.1) hred)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from Other.lean
/-! # Progress class: bulk copies, asynchronous arrivals, cluster launch control

The decoded program issues no linear bulk copy (`noCopy`), no `cp.async.mbarrier.arrive`
(`noAsyncArrive`) and no cancellation request (`noClcIssue`), so none of the three obligations is
open in a consistent execution. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {m : Mem0}

/-- **The bulk, arrive-on and CLC obligations are never open.** -/
theorem Prog.other : Prog.AsyncSteps P L m [.bulk, .arriveOn, .clc] := by
  intro _ X hmax _ o ho hob
  have hX := hmax.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · exact (hob fun i s hc => (noCopy hX hc).elim).elim
  · exact (hob fun i _ _ ha => (noAsyncArrive hX ha).elim).elim
  · exact (hob fun i s t hc => (noClcIssue hX hc).elim).elim

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from Tc.lean
/-! # Progress class: the `tcgen05` completions and commits

An open MMA obligation steps when every MMA operand byte has a visible
write (`Prog.operandVisible`: the B bytes are the dequantized tile's, `dq_visible`; the PV MMA's A
bytes are the P tile's, `pv_visible`; a QK MMA reads no A byte from shared memory), the copies'
sources are fixed (`Prog.cpSources`: the copy's read keeps the Tensor Memory rule, `cp_readOk`, and
each source byte has its query load, `cp_bytes`), the A operands in Tensor Memory are apart from
the writes (`mma_aApart`), the layouts are injective and the kernel has no shift. An open commit
obligation steps when the MMAs it tracks have started, and otherwise the
descent goes to an open MMA, which has no pending copy or MMA after the drain. Inputs:
`Top.Inputs` (`mbar`, `initRows`, `bar0`, `dequant`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {m : Mem0}

/-- **The MMAs' operand bytes have visible writes.** -/
theorem Prog.operandVisible (hp : Pre P L m) (hIn : Top.Inputs P L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X) :
    OperandVisible L X := by
  have hT := tmem_rows hp hX hFw
  have hR := hIn.mbar hp X hX hFw
  have hI := hIn.initRows hp X hX hFw
  have hB := hIn.bar0 hp X hX hFw
  have hN := hIn.dequant hp X hX hFw
  refine ⟨TmRace.mma_warpUnique hX hT (mmaOne hp hX hFw), ?_⟩
  rintro ⟨g, i⟩ bb sp acc mask ⟨pc, hx⟩ -
  obtain ⟨hg, hon, hv⟩ := TmRace.mma_on hX hT hx
  refine ⟨hv, fun isB idx loc hF => ⟨?_, fun w a bs hw hc _ => wbyte_of_write hX hw hc⟩⟩
  rcases mmaFoot_pv hp hX hFw hg hx hon.1 hF with
    ⟨b0, hl⟩ | ⟨hl, hl8, pc', b', s', acc', mask', hev, hb, hisB⟩
  · exact dq_visible hp hX hFw hR hI hB hN hx hon.1 hF hl
  · simp only [Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at hev
    obtain ⟨-, rfl, -, -, -⟩ := hev
    subst hisB
    exact pv_visible hp hX hFw hR hI hB hx hb hon.1 hF hl hl8

/-- **The copies' sources are fixed** (`VProgress.CpSourcesT`). -/
theorem Prog.cpSources (hp : Pre P L m) (hIn : Top.Inputs P L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X) :
    VProgress.CpSourcesT L Assumptions.all X := by
  have hR := hIn.mbar hp X hX hFw
  have hI := hIn.initRows hp X hX hFw
  have hB := hIn.bar0 hp X hX hFw
  rintro ⟨g, i⟩ c hi - hd
  obtain ⟨pc, hcp⟩ := id hi
  exact ⟨cp_readOk hp hX hFw hR hI hB hi hd hcp, fun k => cp_bytes hp hX hFw hR hI hB hi k.isLt⟩

/-- A thread's commits target the same ranks. -/
private theorem Prog.commitPrev (hp : Pre P L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) :
    ∀ (g j j' pc pc' : Nat) (sp sp' : TcCommit.Spec) (rank : Fin 16) (l : Loc),
      X.get (g, j) = some ⟨pc, .tc (.commit sp)⟩ → (fun _ => true) pc = true →
      X.get (g, j') = some ⟨pc', .tc (.commit sp')⟩ → j < j' →
      TcCommit.target sp' rank = some l → ∃ l', TcCommit.target sp rank = some l' :=
  fun _ _ _ _ _ _ _ _ _ he _ he' _ hit => mma_commitPrev hp hX he he' hit

/-- **An open MMA or commit obligation steps.** -/
theorem Prog.tc (hp : Pre P L m) (hIn : Top.Inputs P L m) :
    Prog.AsyncSteps P L m [.mma, .commit] := by
  intro hs X hmax hFw o ho hob
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl
  · have hg := Prog.guarded hs hmax.1
    refine (hob fun i hi => ?_).elim
    rcases hi with ⟨_, _, _, _, hm⟩ | ⟨c, hc⟩ | ⟨s, pc, he⟩
    · exact Maximal.mma_all_done_visibleQ wfQuiet_all hmax hg
        (Prog.operandVisible hp hIn hmax.1 hFw)
        (TmRace.mma_aApart hp hmax.1 (tmem_rows hp hmax.1 hFw))
        (mmaLayoutInjective hmax.1) hm
    · exact VProgress.cp_doneQ wfQuiet_all hmax hg (Prog.cpSources hp hIn hmax.1 hFw) hc
    · exact (V5.Cert.no_shift_of_code hmax.1 code_noShift he s rfl).elim
  · by_cases starts : ∀ x i, AsyncCopy.TracksMma X x i → X.async.mmaStarted x = true
    · exact (hob fun _ _ _ _ hi ht =>
        Maximal.commit_notified_inOrderQ wfQuiet_all hmax (Prog.commitPrev hp hmax.1) hi ht
          (fun x hx => starts x _ hx)).elim
    · push Not at starts
      obtain ⟨x, _, tracked, missing⟩ := starts
      obtain ⟨_, _, issue, _⟩ := tracked
      refine .inr ⟨X, .mma, hmax, fun drained => ?_, by simp [V5.Progress.rank]⟩
      exact missing (hmax.1.tma.2.1.2 x (drained x issue))

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from Tensor.lean
/-! # Progress class: the tensor loads

An issued tensor load steps when its sources are fixed
(`TensorSources`): every load is routed with a valid nonempty descriptor (`tensorLoadForm`, a
scan of the code), and each global byte of its box is an initialized byte of the query or of a
cache that no write covers (`load_source`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {m : Mem0}

/-- **The tensor loads' sources are fixed** in a consistent followed execution. -/
theorem Prog.tensorSources (hp : Pre P L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X) (hnu : ¬ HasUb X) :
    TensorSources L m X := by
  intro i a s hi
  obtain ⟨hr, hv, hb⟩ := tensorLoadForm hX hi
  refine ⟨hr, hv, hb, fun _ _ hs => ?_⟩
  obtain ⟨⟨v, hv'⟩, hw⟩ := load_source hp hX hFw hnu hi hs
  exact ⟨v, hv', hw⟩

/-- **An open tensor-load obligation steps.** -/
theorem Prog.tensor (hp : Pre P L m) : Prog.AsyncSteps P L m [.tensor] := by
  intro hs X hmax hFw o ho hob
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  subst ho
  have hts := Prog.tensorSources hp hmax.1 hFw (V5.Progress.safe_noUb (hs.2 X hmax.1))
  exact (hob fun _ _ _ hi => Maximal.tensor_all_notified_inOrderQ wfQuiet_all hmax hts hi).elim

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from Tmem.lean
/-! # Progress class: the Tensor Memory's release

Warp 0 of each CTA makes every paired Tensor Memory operation, in group 1 (`Safe.tmemOne`, the
`cta_group::1` facts of safety), so the library's `VProgress.tmem_one_stepsQ` steps an open `.tmem`
obligation: the launch's cluster grid is valid (`Pre.launchValid`), safety excludes
ERR-ALIGNED-MISMATCH, and the assumptions' constraints survive the quiet extension
(`wfQuiet_all`). Inputs: `Top.Inputs` (`tmemStartup`, `tmemWg0`, through `Safe.tmemOne`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {m : Mem0}

/-- **An open Tensor Memory obligation steps.** -/
theorem Prog.tmem (hp : Pre P L m) (hIn : Top.Inputs P L m) :
    Prog.AsyncSteps P L m [.tmem] := by
  intro hs X hmax hFw o ho hob
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  subst ho
  exact VProgress.tmem_one_stepsQ (M := timed P L) wfQuiet_all hmax
    (Safe.tmemOne hp hIn hmax.1 hFw).toTmem1Ops
    hp.launchValid.1 (fun h => hs.2 X hmax.1 (by simp [Unsafe, h])) hob

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from TmemBlocked.lean
/-! # A lane blocked at a Tensor Memory resource operation steps

The template is tml-fa4's `Top/Prog/TmemBulk.lean`. A resource operation is a warp-collective
`tcgen05` event (warp 0 of the CTA, `Safe.tmemOne`). When a lane of the warp has not made the
collective, `tc_steps` applies. When every lane has, the operation is not performed and the
allocator can perform it (`Tmem.One.entry_readyG`), or it is performed and the event waits for
the allocation's result: lane 0 has not stored it (its event after the allocation is the store,
`alloc_next_wr`), so its last event is the allocation and it is earlier than the blocked lane
(`alloc_earlier`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX PTX.Proof

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A lane whose allocation is performed but not published steps**: lane 0 of its warp is
at the store, earlier. -/
theorem Prog.publish_steps (hp : Pre P L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hmax : Maximal L kernel Assumptions.all m X) (hFw : Follow P L X) {g pc n : Nat}
    {grp : CtaGroup} {dst : Option Loc} (hg : V5.Frame.Pending L X g) (hrel : ¬ Step.Released L X g)
    (he : X.get (g, (X.tr g).length - 1) = some ⟨pc, .tc (.resource grp dst (.alloc n))⟩)
    (hperf : Tmem.Pair.Performed L X (g, (X.tr g).length - 1)) (hl : PTX.laneOf L g ≠ 0)
    (hmiss : ¬ ∃ store out, Tmem.Pair.AllocResult L X store (g, (X.tr g).length - 1) out) :
    V5.Progress.Steps (timed P L) m X (.thread g) := by
  have hX := hmax.1
  have hnu := V5.Progress.safe_noUb (hs.2 X hX)
  obtain ⟨cta, r, hr, lane, hlane⟩ := hperf
  have hv := ((hX.tmemPair.1 cta).1 r hr).2.2
  have hlen : 0 < (X.tr g).length := by
    have := (List.getElem?_eq_some_iff.mp
      (show (X.tr g)[(X.tr g).length - 1]? = some _ from he)).1
    omega
  have hget := hv.2.2.1 lane
  rw [hlane, he] at hget
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.resource.injEq] at hget
  obtain ⟨rfl, rfl, rfl, hact⟩ := hget
  have hl0 := hv.2.2.1 0
  rw [← hact] at hl0
  have hprop := Tmem.Pair.WarpRequest.event_props hv 0
  have hlt := hprop.2.2
  have hzero : PTX.laneOf L (r.own.event L 0).1 = 0 := by
    have hwl : r.own.warp * 32 < L.block := by have := hv.2.1; omega
    simp only [PTX.laneOf, Tmem.Pair.WarpRequest.event, Fin.val_zero, Nat.add_zero]
    rw [Nat.mul_comm r.own.cta, Nat.mul_add_mod, Nat.mod_eq_of_lt hwl]
    simp
  have hpc0 := alloc_pc hp hX hFw hlt hl0
  have hcta : (r.own.event L 0).1 / L.block = r.own.cta := hprop.1
  have hll := (List.getElem?_eq_some_iff.mp hl0).1
  by_cases hlater : (r.own.event L 0).2 + 1 < (X.tr (r.own.event L 0).1).length
  · exfalso
    have hst : X.get ((r.own.event L 0).1, (r.own.event L 0).2 + 1) = some _ :=
      List.getElem?_eq_getElem hlater
    obtain ⟨h91, bytes, hs⟩ := alloc_next_wr hp hX hFw hnu hl0 hpc0 hzero hst
    rw [hs] at hst
    obtain ⟨-, hc⟩ := startup_tc hp hX hFw hl0 hpc0 rfl
    rcases hc with hc | hc
    · simp only [TcKind.resource.injEq] at hc
      obtain ⟨-, hdst, -⟩ := hc
      rw [← h91] at hst
      have hres := Tmem.Pair.AllocResult.of_warpRequest hv hact.symm hdst rfl
        (by simpa [wsLoc, Tmem.Pair.WarpRequest.event] using hcta) hst lane
      rw [hlane] at hres
      exact hmiss ⟨_, _, hres⟩
    · simp at hc
  · have hsw : SameWarp L (r.own.event L 0).1 g := by
      have := Tmem.Pair.WarpRequest.event_sameWarp hv 0 lane
      rwa [hlane] at this
    have hlast : (r.own.event L 0).2 + 1 = (X.tr (r.own.event L 0).1).length := by omega
    have hph : V5.Frame.Pending L X (r.own.event L 0).1 := by
      refine ⟨hlt, V5.Progress.not_canceled_of_peer hX hg.1 (List.ne_nil_of_length_pos hlen)
        (V5.Progress.cluster_of_sameWarp (sameWarp_symm hsw)), fun _ hExit => ?_⟩
      have h1 := V5.Progress.exit_get hExit
      rw [show (X.tr (r.own.event L 0).1).length - 1 = (r.own.event L 0).2 by omega] at h1
      rw [show X.get ((r.own.event L 0).1, (r.own.event L 0).2) = _ from hl0] at h1
      cases h1
    exact V5.Progress.earlier_steps hmax hrel hph (alloc_earlier hp hX hFw hl0 hpc0 hlast.symm hzero
      he (alloc_pc hp hX hFw hg.1 he) (by omega) hl)

/-- **A lane blocked at a Tensor Memory resource operation steps.** -/
theorem Prog.tmem_steps (hp : Pre P L m) (hIn : Top.Inputs P L m)
    (hs : SafeGoal kernel Assumptions.all L m) (hmax : Maximal L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g : Nat} (hpd : V5.Frame.Pending L X g) (hrel : ¬ Step.Released L X g)
    (h : V5.Progress.TmemWait L X g) : V5.Progress.Steps (timed P L) m X (.thread g) := by
  have hX := hmax.1
  have hto := (Safe.tmemOne hp hIn hX hFw).toTmem1Ops
  obtain ⟨pc, grp, dst, act, he, hnr⟩ := h
  have hlen : 0 < (X.tr g).length := by
    have := (List.getElem?_eq_some_iff.mp
      (show (X.tr g)[(X.tr g).length - 1]? = some _ from he)).1
    omega
  by_cases hperf : Tmem.Pair.Performed L X (g, (X.tr g).length - 1)
  · have hm : ∃ n, act = .alloc n ∧ PTX.laneOf L g ≠ 0 ∧
        ¬ ∃ store out, Tmem.Pair.AllocResult L X store (g, (X.tr g).length - 1) out := by
      by_contra hn
      refine hnr (Tmem.Pair.ReturnReady.ready hX.tmemPair he
        ⟨hperf, fun _ => Tmem.One.covered_of_performed hX hto hperf⟩ fun n hna hl => ?_)
      by_contra hmiss
      exact hn ⟨n, hna, hl, hmiss⟩
    obtain ⟨n, rfl, hl, hmiss⟩ := hm
    exact Prog.publish_steps hp hs hmax hFw hpd hrel he hperf hl hmiss
  · have hk : X.TcK (g, (X.tr g).length - 1)
        (((X.tr g).take ((X.tr g).length - 1)).countP isTcColl) := ⟨⟨_, he, rfl⟩, rfl⟩
    by_cases hall : ∀ h, h < L.threads → SameWarp L g h →
        ∃ j, X.TcK (h, j) (((X.tr g).take ((X.tr g).length - 1)).countP isTcColl)
    · have hsafe := hs.2 X hX
      obtain ⟨c, r, hR⟩ := Tmem.One.entry_readyG hX hto hp.launchValid.1
        (fun h => hsafe (by simp [Unsafe, h])) hpd.1 he hperf hk hall
      obtain ⟨Y, hY, hle, hsize, -⟩ := Step.entry_counted hX hR
        (wfQuiet_all.quiet hX Tmem.Pair.le_recordEntry rfl (Execution.quietExt_of_tr rfl))
      exact .inl ⟨Y, hY, hle, hsize⟩
    · exact tc_steps hp hs hmax hFw hpd hrel ⟨_, hlen, hk, hall⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from Blocked.lean
/-! # Progress class: a blocked pending lane

`V5.Progress.pending_cases` classifies the last event of a blocked pending lane as a
cluster-barrier operation, a register request, a paired Tensor Memory operation, a `bar.sync`, a
warp-collective `tcgen05` event, a `bar.arrive` or a bulk-group wait (a `cp.async.wait_group` is
excluded by the premise `hna`). The template is tml-fa4's `Top/Prog/Blocked.lean`.

Proved here, from the code and the rows:

* the code has no `cp.async.wait_group` (`noAsyncWaitCode`) and no cluster operation
  (`noClusterEvent`);
* no barrier event is a `bar.arrive` (`bar_sync`, from the barrier rows `Inputs.bar`);
* a lane blocked at a `bar.sync` steps (`bar_steps`, `Common/Export/BarSteps.lean`: every
  barrier has its participant group, `bar_group`, and the time table's barrier facts);
* a lane blocked at a `setmaxnreg` steps (`reg_steps`, `Common/Export/Reg.lean`: the requests of
  a warp match, an `exit` follows a request, and the time table places a lane without a request
  no later than its warp's request);
* a lane blocked at a warp-collective `tcgen05` event steps (`tc_steps`,
  `Common/Export/TcSteps.lean`: the lanes of warps 0–3 make their collectives in one order up to
  the votes, which lanes of a warp receive alike, and the time table places a lane with fewer
  collectives no later);
* a lane blocked at a Tensor Memory resource operation steps (`Prog.tmem_steps`,
  `Prog/TmemBlocked.lean`);
* a bulk-group wait waits for the tensor stores' reads (`bulk_steps`): the code issues no
  bulk copy (`noCopy`), so a wait that is not ready has an undrained store, and the open store
  obligation ranks below the lane (`V5.Progress.rank_store_lt`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem noAsyncWaitCode :
    kernel.code.all (fun ins => !PTX.V5.Cert.Scan.asyncWaitOp ins.op) = true := by
  decide +kernel

/-- **A lane blocked at a bulk-group wait steps**: the code issues no bulk copy, so the wait
waits for the tensor stores, whose open obligation ranks below the lane. -/
theorem Prog.bulk_steps (hmax : Maximal L kernel Assumptions.all m X) {g : Nat}
    (hrel : ¬ Step.Released L X g) (hw : V5.Progress.BulkWait L X g) :
    V5.Progress.Steps (timed P L) m X (.thread g) := by
  obtain ⟨pc, mode, n, hq, hr⟩ := hw
  refine V5.Descent.bulkWait_blocked_steps hmax hq hr ?_ ?_
  · exact fun i addr spec hi hstore =>
      ⟨.store, fun hdone => hstore (hdone i addr spec hi), V5.Progress.rank_store_lt hrel⟩
  · exact fun _ _ hi _ _ => (noCopy hmax.1 hi).elim

/-- **A pending lane that is not released steps.** -/
theorem Prog.blocked (hp : Pre P L m) (hIn : Top.Inputs P L m) :
    Prog.BlockedSteps P L m := by
  intro hs X hmax hFw g hpd hrel
  have hX := hmax.1
  have hna : ∀ pc n, X.get (g, (X.tr g).length - 1) ≠ some ⟨pc, .asyncWait n⟩ :=
    fun _ _ he => PTX.V5.Cert.noAsyncWait_of_scan hX noAsyncWaitCode he
  rcases V5.Progress.pending_cases hX hpd hna with h | h | h | h | h | h | h | h
  · exact (hrel h).elim
  · obtain ⟨pc, op, he, -⟩ := h
    exact (noClusterEvent hX he).elim
  · exact reg_steps hp hs hmax hFw hpd hrel h
  · exact Prog.tmem_steps hp hIn hs hmax hFw hpd hrel h
  · have hR := Inputs.bar hIn hp X hX hFw
    exact bar_steps hp hs hmax hFw hR (bar_group hp hR) hpd hrel h
  · exact tc_steps hp hs hmax hFw hpd hrel h
  · obtain ⟨pc, id, cnt, he, -⟩ := h
    have := bar_sync (Inputs.bar hIn hp X hX hFw) hpd.1 he
    cases this
  · exact Prog.bulk_steps hmax hrel h

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

end

section

public section
-- Merged from NextEnv.lean
/-! # The execution facts of a released lane's step (`VProgress.NextEnvQ`)

The quiet rows (`NextRow.Quiet`, `Common/Export/Next.lean`) step a released lane by
`VProgress.released_stepsUQ`, whose execution facts are `VProgress.NextEnvQ`. In a maximal execution
of a safe launch the static and safety ones hold (`Prog.nextEnv`): no undefined behaviour
(`V5.Progress.safe_noUb`), the quiet extension keeps the assumptions (`wfQuiet_all`), and
synchronization is guarded (`Prog.guarded`), and no store, atomic or thread fence releases. The
MMAs' layouts are injective (`mmaLayoutInjective`, `cta_group::1`), every Tensor Memory word is
4 bytes wide (`tmem_words`: the MMAs are `kind::f16` with an f32 accumulator by their
instruction descriptor words, `Prog.mmaKind`), and the read bytes' conflicting accesses are
ordered (`ReadsOrdered.of_safe`: no race, no mixed-size conflict, and no strong operation,
`strongOrdered`), and a new weak read keeps the assumptions (`wf_snoc_read`: the read-only
constraint is about the `ld.global.nc` reads only). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {m : Mem0}

/-- **Every MMA is `kind::f16` with bf16 inputs and an f32 accumulator**: the MMA warp's QK and
PV instruction descriptor words (`TmemRow.MmaTc`) decode to `qkD` and `pvD`. -/
theorem Prog.mmaKind (hp : Pre P L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) :
    ∀ i d s acc mask, X.MmaIssue i d s acc mask → s.descriptor.kind = .f16 .bf16 .f32 := by
  rintro ⟨g, k⟩ d s acc mask ⟨pc, he⟩
  have hR := tmem_rows hp hX (follow_of hp X hX)
  have hg := V5.Frame.lt_of_get hX he
  rcases TmRace.tc_role hR hg he rfl with ⟨-, h⟩ | ⟨-, h⟩ | ⟨_, _, _, h⟩
  · simp [TmemRow.Wg0Tc] at h
  · rcases h with h | ⟨_, _, -, -, h, -⟩ | ⟨_, h, -⟩ | ⟨s', _, -, -, h, -, hd, -⟩ |
      ⟨s', _, _, -, -, h, -, -, hd, -⟩ <;>
      simp only [Kind.tc.injEq, reduceCtorEq, TcKind.mma.injEq] at h
    · obtain ⟨-, rfl, -, -⟩ := h
      rw [MmaFoot.qkD_eq hd]
      rfl
    · obtain ⟨-, rfl, -, -⟩ := h
      rw [MmaFoot.pvD_eq hd]
      rfl
  · cases h

/-- The read bytes' conflicting accesses are ordered in a maximal execution of a safe launch. -/
theorem Prog.readsOrdered (hs : SafeGoal kernel Assumptions.all L m) {X : Execution}
    (hmax : Maximal L kernel Assumptions.all m X) : ReadsOrdered L X :=
  have hu := hs.2 X hmax.1
  ReadsOrdered.of_safe (V5.noMixed_of_safe hu) (V5.noRace_of_safe hu) (strongOrdered hmax.1)

/-- **The execution facts of a released lane's step**, from safety. -/
theorem Prog.nextEnv (hp : Pre P L m) (hs : SafeGoal kernel Assumptions.all L m)
    {X : Execution} (hmax : Maximal L kernel Assumptions.all m X) :
    VProgress.NextEnvQ L kernel Assumptions.all m X where
  max := hmax
  noUb := V5.Progress.safe_noUb (hs.2 X hmax.1)
  wf := wfQuiet_all
  readWf _ _ _ _ _ _ := wf_snoc_read hmax.1
  reads := Prog.readsOrdered hs hmax
  guard := Prog.guarded hs hmax.1
  no_release _ _ _ _ h := noReleasingStore hmax.1 h
  no_release_rmw _ _ _ _ _ h := (noAtomicEvent hmax.1 h).elim
  no_fence _ _ _ := noThreadFence hmax.1
  layout := mmaLayoutInjective hmax.1
  words := tmem_words hmax.1 (Prog.mmaKind hp hmax.1)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from Quiet.lean
/-! # The quiet rows: a released lane at an ordinary instruction steps

In a maximal execution of a safe launch every lane has drained its selected tensor stores
(`Prog.drained`: `V5.Descent.drained_q` with the stores' visible sources, `Prog.storeSources`), and
the execution facts of a released step hold (`Prog.nextEnv`). So a released pending lane whose
next event is at an instruction outside `Descent.NextKind.Rest` steps (`Prog.ordinary`,
`ordinary_steps`): every exit, fence, barrier, initialization, arrival, read, store, copy, MMA,
commit and Tensor Memory load of every role. The final `ret`'s row follows (`Prog.tail`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {m : Mem0}

/-- **Every lane has drained its selected tensor stores** in a maximal execution of a safe
launch. -/
theorem Prog.drained (hp : Pre P L m) (hpub : Prog.StorePub P L m)
    (hs : SafeGoal kernel Assumptions.all L m) {X : Execution}
    (hmax : Maximal L kernel Assumptions.all m X) (g : Nat) : TensorStore.Drained drainSel X g :=
  V5.Descent.drained_q wfQuiet_all hmax (Prog.guarded hs hmax.1)
    (Prog.storeSources hpub hmax.1 (follow_of hp X hmax.1) (V5.Progress.safe_noUb (hs.2 X hmax.1)))
    drainSel g

/-- **A released pending lane whose next event is at an instruction outside `Rest` steps.** -/
theorem Prog.ordinary (hp : Pre P L m) (hpub : Prog.StorePub P L m)
    (hs : SafeGoal kernel Assumptions.all L m) {X : Execution}
    (hmax : Maximal L kernel Assumptions.all m X) {g : Nat} {e : Event}
    (hpd : V5.Frame.Pending L X g) (hrel : Step.Released L X g)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g e) (hub : ∀ f, e.kind ≠ .ub f)
    (hk : ∀ ins, kernel.code[e.pc]? = some ins → (VProgress.opKind ins.op).Rest = false) :
    V5.Progress.Steps (timed P L) m X (.thread g) :=
  ordinary_steps hp (Prog.nextEnv hp hs hmax) (follow_of hp X hmax.1) hpd hrel hn hub hk
    fun _ _ _ => Prog.drained hp hpub hs hmax g

private theorem code3611_exit :
    ∀ ins, kernel.code[3611]? = some ins → (VProgress.opKind ins.op).Rest = false := by
  intro ins h
  have : kernel.code[3611]?.map (fun i => (VProgress.opKind i.op).Rest) = some false := by
    decide +kernel
  rw [h] at this
  simpa using this

/-- **The final `ret`'s quiet row.** -/
theorem Prog.tail (hp : Pre P L m) (hpub : Prog.StorePub P L m) (X : Execution) :
    NextRow.Quiet P L m X fun _ pc => pc = 3611 :=
  fun hs hmax _ _ hpd hrel hn hub h _ =>
    Prog.ordinary hp hpub hs hmax hpd hrel hn hub (h ▸ code3611_exit)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from QuietRows.lean
/-! # The quiet rows of the roles

A released pending lane whose next event is at an instruction that needs no partner steps
(`Prog.quietIns`): an instruction outside `Rest` (`Prog.ordinary`), a non-coherent load, a
`tcgen05` fence, copy or shift, a Tensor Memory store or store wait (`other_steps`), or the
register request (`reg_quiet_steps`). A role's quiet row is then a static check of its code (every
pc holds such an instruction or a wait) and, at a wait that cannot fail, the polled object's final
state (`objects_final`: the lane is past barrier 0, `bar0_next`).

Proved: warpgroup 2's row (`Prog.dequantRow`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {m : Mem0}

/-- The instructions a released lane performs without a partner. -/
@[expose]
def quietOp (op : Op) : Bool :=
  !(VProgress.opKind op).Rest || VProgress.otherOp op || VProgress.tcStoreOp op ||
    VProgress.regOp op

/-- `quietOp`, or an instruction at which no next event without undefined behaviour is: a local
instruction or `trap`. -/
@[expose]
def quietOk (op : Op) : Bool :=
  quietOp op || op.isLocal || match op with | .trap => true | _ => false

/-- **A released pending lane at an instruction of `quietOk` steps.** -/
theorem Prog.quietIns (hp : Pre P L m) (hpub : Prog.StorePub P L m)
    (hs : SafeGoal kernel Assumptions.all L m) {X : Execution}
    (hmax : Maximal L kernel Assumptions.all m X) {g : Nat} {e : Event}
    (hpd : V5.Frame.Pending L X g) (hrel : Step.Released L X g)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g e) (hub : ∀ f, e.kind ≠ .ub f)
    (hk : ∀ ins, kernel.code[e.pc]? = some ins → quietOk ins.op = true) :
    V5.Progress.Steps (timed P L) m X (.thread g) := by
  have hc := Prog.nextEnv hp hs hmax
  have hFw := follow_of hp X hmax.1
  obtain ⟨ins, hins, hloc⟩ := next_site hp hFw hn hub
  have hone : ∀ {Q : Instr → Prop}, Q ins → ∀ ins', kernel.code[e.pc]? = some ins' → Q ins' :=
    fun hq ins' h' => by
      rw [hins] at h'
      cases h'
      exact hq
  have htrap : ∀ {gd}, ins ≠ ⟨gd, .trap⟩ := by
    rintro gd rfl
    obtain ⟨Y, hY, -, he⟩ := hn
    rcases get_source hY he with ⟨f, hf⟩ | ⟨t, ins', o, -, hc', hfire⟩
    · exact hub f hf
    rw [hins] at hc'
    cases hc'
    obtain ⟨he', -⟩ := hfire
    exact hub _ (by rw [he'])
  have h := hk ins hins
  have hq : quietOp ins.op = true := by
    obtain ⟨gd, op⟩ := ins
    cases op <;> simp_all [quietOk]
  simp only [quietOp, Bool.or_eq_true, Bool.not_eq_true'] at hq
  rcases hq with ((h | h) | h) | h
  · exact Prog.ordinary hp hpub hs hmax hpd hrel hn hub (hone (Q := fun i => _ = _) h)
  · exact other_steps hp hc hFw hpd hrel hn hub
      (hone (Q := fun i => _ = _) (by simp [h]))
  · exact other_steps hp hc hFw hpd hrel hn hub
      (hone (Q := fun i => _ = _) (by simp [h]))
  · exact reg_quiet_steps hp hc hFw hpd hrel hn hub (hone (Q := fun i => _ = _) h)

/-- **The polled object of a lane past pc 97 has a final state**, for a family of its CTA. -/
theorem Prog.objFinal (hIn : Top.Inputs P L m) (hp : Pre P L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) {g : Nat} {e : Event}
    (hrel : Step.Released L X g) (hn : VProgress.NextEv L kernel Assumptions.all m X g e)
    (hub : ∀ f, e.kind ≠ .ub f) (hpc : 97 < e.pc) (hg : g < L.threads) (f : MbarFam) :
    ∃ st, MBarrier.stateBefore (X.objects (MbarRow.loc L g f))
      (X.objects (MbarRow.loc L g f)).length = some st := by
  have hFw := follow_of hp X hX
  have hb := bar0_next hp hFw hn hub hpc
  rw [← List.take_length (l := X.tr g)] at hb
  exact objects_final hp hX hFw (hIn.mbar hp X hX hFw) (hIn.initRows hp X hX hFw)
    (hIn.bar0 hp X hX hFw) hg (.inr ⟨rfl, hrel⟩) hb f

private theorem deq_code_all : (((kernel.code.drop 2606).take 1005).zipIdx).all
    (fun p => p.2 + 2606 == 2644 || p.2 + 2606 == 2677 || p.2 + 2606 == 2684 ||
      quietOk p.1.op) = true := by
  decide +kernel

/-- Warpgroup 2's code: every pc holds a quiet instruction or one of its three waits. -/
private theorem deq_code : ∀ pc, 2606 ≤ pc → pc < 2606 + 1005 → ∀ ins,
    kernel.code[pc]? = some ins → pc = 2644 ∨ pc = 2677 ∨ pc = 2684 ∨ quietOk ins.op = true := by
  intro pc hlo hhi ins hins
  have hm : (ins, pc - 2606) ∈ ((kernel.code.drop 2606).take 1005).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_take, List.getElem?_drop]
    simpa [show pc - 2606 < 1005 by omega, show 2606 + (pc - 2606) = pc by omega] using hins
  have h := List.all_eq_true.mp deq_code_all _ hm
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((h | h) | h) | h
  · exact .inl (by omega)
  · exact .inr (.inl (by omega))
  · exact .inr (.inr (.inl (by omega)))
  · exact .inr (.inr (.inr h))

private theorem deq_wait : ∀ pc ∈ [2644, 2677, 2684], ∀ ins, kernel.code[pc]? = some ins →
    VProgress.waitOp ins.op = true := by
  have : [2644, 2677, 2684].all (fun pc => kernel.code[pc]?.all fun i => VProgress.waitOp i.op) =
      true := by decide +kernel
  intro pc hpc ins hins
  have h := List.all_eq_true.mp this pc hpc
  rw [hins] at h
  simpa using h

/-- **Warpgroup 2's quiet row.** -/
theorem Prog.dequantRow (hIn : Top.Inputs P L m) (hp : Pre P L m) (hpub : Prog.StorePub P L m)
    (X : Execution) : NextRow.Quiet P L m X (MbarRow.DequantAt L) := by
  intro hs hmax g e hpd hrel hn hub hat hf
  obtain ⟨-, -, hlo, hhi⟩ := hat
  have hX := hmax.1
  have hFw := follow_of hp X hX
  have hnu := V5.Progress.safe_noUb (hs.2 X hX)
  by_cases hw : e.pc = 2644 ∨ e.pc = 2677 ∨ e.pc = 2684
  · obtain ⟨ins, hins⟩ : ∃ ins, kernel.code[e.pc]? = some ins :=
      Option.isSome_iff_exists.mp (by rcases hw with h | h | h <;> rw [h] <;> decide +kernel)
    have hwo := deq_wait e.pc (by rcases hw with h | h | h <;> simp [h]) ins hins
    obtain ⟨l, q, ok, sc, hkd⟩ := next_wait hn hub hins hwo
    obtain ⟨pc, kd⟩ := e
    simp only at hkd hlo hhi hw hf hins
    subst hkd
    have hfin := Prog.objFinal hIn hp hX hrel hn hub (by show 97 < pc; omega) hpd.1
    rcases dequant_next hp hFw hn hub ⟨hlo, by show pc ≤ 3610; omega⟩ with
      ⟨-, ok', hk⟩ | ⟨-, b, q', ok', hk⟩ | ⟨-, b, q', ok', hk⟩ | ⟨h3610, -⟩ | ⟨hnw, -⟩
    · simp only [Kind.wait.injEq] at hk
      obtain ⟨rfl, -⟩ := hk
      exact dequant_quietWait hp hFw hmax hnu hpd hrel ⟨hlo, by omega⟩ hn hf (hfin .qUtccp)
    · simp only [Kind.wait.injEq] at hk
      obtain ⟨rfl, -⟩ := hk
      exact dequant_quietWait hp hFw hmax hnu hpd hrel ⟨hlo, by omega⟩ hn hf (hfin _)
    · simp only [Kind.wait.injEq] at hk
      obtain ⟨rfl, -⟩ := hk
      exact dequant_quietWait hp hFw hmax hnu hpd hrel ⟨hlo, by omega⟩ hn hf (hfin _)
    · simp only at h3610
      omega
    · exact (hnw l q ok true sc rfl).elim
  · refine Prog.quietIns hp hpub hs hmax hpd hrel hn hub fun ins hins => ?_
    rcases deq_code e.pc hlo (by omega) ins hins with h | h | h | h
    · exact (hw (.inl h)).elim
    · exact (hw (.inr (.inl h))).elim
    · exact (hw (.inr (.inr h))).elim
    · exact h

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from QuietColl.lean
/-! # Quiet instructions and warp collectives

`Prog.quietColl`: a released pending lane whose next event is at an instruction that is quiet
(`quietOk`) or a warp collective with a static part (`CollIns`) steps; the collective's facts are
`coll_rel`, with every barrier's participant group (`bar_group`). `code_scan` turns a static check
of a pc range of the code into a statement about the instruction at each pc. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {m : Mem0}

/-- **A check of a pc range of the code**, as a statement about each pc of the range. -/
theorem code_scan {a n : Nat} {F : Nat → Instr → Bool}
    (h : (((kernel.code.drop a).take n).zipIdx).all (fun p => F (p.2 + a) p.1) = true) :
    ∀ pc, a ≤ pc → pc < a + n → ∀ ins, kernel.code[pc]? = some ins → F pc ins = true := by
  intro pc hlo hhi ins hins
  have hm : (ins, pc - a) ∈ ((kernel.code.drop a).take n).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_take, List.getElem?_drop]
    simpa [show pc - a < n by omega, show a + (pc - a) = pc by omega] using hins
  have := List.all_eq_true.mp h _ hm
  rwa [show pc - a + a = pc by omega] at this

/-- **A check of a pc range**: every pc holds a pc of the list `ps`, a quiet instruction or a warp
collective. -/
theorem Prog.scanOf {a n : Nat} {ps : List Nat}
    (h : (((kernel.code.drop a).take n).zipIdx).all
      (fun p => decide (p.2 + a ∈ ps) || quietOk p.1.op || collInsB p.1) = true) :
    ∀ pc, a ≤ pc → pc < a + n → ∀ ins, kernel.code[pc]? = some ins →
      pc ∈ ps ∨ quietOk ins.op = true ∨ CollIns ins := by
  intro pc hlo hhi ins hins
  have := code_scan (F := fun pc i => decide (pc ∈ ps) || quietOk i.op || collInsB i) h pc hlo hhi
    ins hins
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with (h | h) | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (by simpa [collInsB, CollIns] using h))

/-- **The pcs of a list hold waits.** -/
theorem Prog.waitPcs {ps : List Nat}
    (h : ps.all (fun pc => kernel.code[pc]?.any fun i => VProgress.waitOp i.op) = true) :
    ∀ pc ∈ ps, ∃ ins, kernel.code[pc]? = some ins ∧ VProgress.waitOp ins.op = true := by
  intro pc hpc
  have := List.all_eq_true.mp h pc hpc
  cases hc : kernel.code[pc]? with
  | none => simp [hc] at this
  | some ins => simp only [hc, Option.any_some] at this; exact ⟨ins, rfl, this⟩

/-- **A released pending lane at a quiet instruction or a warp collective steps.** -/
theorem Prog.quietColl (hIn : Top.Inputs P L m) (hp : Pre P L m) (hpub : Prog.StorePub P L m)
    (hs : SafeGoal kernel Assumptions.all L m) {X : Execution}
    (hmax : Maximal L kernel Assumptions.all m X) {g : Nat} {e : Event}
    (hpd : V5.Frame.Pending L X g) (hrel : Step.Released L X g)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g e) (hub : ∀ f, e.kind ≠ .ub f)
    (hk : ∀ ins, kernel.code[e.pc]? = some ins → quietOk ins.op = true ∨ CollIns ins) :
    V5.Progress.Steps (timed P L) m X (.thread g) := by
  by_cases hq : ∀ ins, kernel.code[e.pc]? = some ins → quietOk ins.op = true
  · exact Prog.quietIns hp hpub hs hmax hpd hrel hn hub hq
  have hX := hmax.1
  have hFw := follow_of hp X hX
  have hnu := V5.Progress.safe_noUb (hs.2 X hX)
  have hR := hIn.bar hp X hX hFw
  refine coll_quiet_steps hp (Prog.nextEnv hp hs hmax) hs hFw
    (fun h => Prog.drained hp hpub hs hmax h)
    (coll_rel hp hX hFw hnu fun hg he => ?_) hpd hrel hn hub fun ins hins => ?_
  · obtain ⟨q, h1, h2, -⟩ := bar_group hp hR hg he
    exact ⟨q, h1, h2⟩
  · rcases hk ins hins with h | h
    · exact (hq fun ins' h' => by rw [hins] at h'; cases h'; exact h).elim
    · exact h

/-- **A quiet row of a role with waits** (`Wp`: the pcs of its waits). Every pc of the role
(`At`) holds a quiet instruction, a warp collective with a static part, or a wait; a wait that
cannot fail as a next event polls an object of the lane's CTA (`hloc`) with a final state
(`Prog.objFinal`) and steps by the role's `<role>_quietWait` (`hstep`). -/
theorem Prog.rowGen (hIn : Top.Inputs P L m) (hp : Pre P L m) (hpub : Prog.StorePub P L m)
    (X : Execution) {At : Nat → Nat → Prop} {Wp : Nat → Prop}
    (hscan : ∀ {g pc}, At g pc → ∀ ins, kernel.code[pc]? = some ins →
      Wp pc ∨ quietOk ins.op = true ∨ CollIns ins)
    (hwait : ∀ {pc}, Wp pc → ∃ ins, kernel.code[pc]? = some ins ∧ VProgress.waitOp ins.op = true)
    (hloc : ∀ {g pc l q ok sc}, At g pc → Wp pc → Consistent L kernel Assumptions.all m X →
      Follow P L X → VProgress.NextEv L kernel Assumptions.all m X g ⟨pc, .wait l q ok true sc⟩ →
      ∃ f, l = MbarRow.loc L g f ∧ 97 < pc)
    (hstep : ∀ {g pc l q ok sc}, At g pc → Wp pc → Follow P L X →
      Maximal L kernel Assumptions.all m X → ¬ HasUb X → V5.Frame.Pending L X g →
      Step.Released L X g →
      VProgress.NextEv L kernel Assumptions.all m X g ⟨pc, .wait l q ok true sc⟩ →
      ¬ FailsAt L m X g pc →
      (∃ before, MBarrier.stateBefore (X.objects l) (X.objects l).length = some before) →
      V5.Progress.Steps (timed P L) m X (.thread g)) :
    NextRow.Quiet P L m X At := by
  intro hs hmax g e hpd hrel hn hub hat hf
  have hX := hmax.1
  have hFw := follow_of hp X hX
  have hnu := V5.Progress.safe_noUb (hs.2 X hX)
  by_cases hw : Wp e.pc
  · obtain ⟨ins, hins, hwo⟩ := hwait hw
    obtain ⟨l, q, ok, sc, hkd⟩ := next_wait hn hub hins hwo
    obtain ⟨pc, kd⟩ := e
    simp only at hkd hw hat hf
    subst hkd
    obtain ⟨f, rfl, h97⟩ := hloc hat hw hX hFw hn
    exact hstep hat hw hFw hmax hnu hpd hrel hn hf (Prog.objFinal hIn hp hX hrel hn hub h97 hpd.1 f)
  · refine Prog.quietColl hIn hp hpub hs hmax hpd hrel hn hub fun ins hins => ?_
    rcases hscan hat ins hins with h | h | h
    · exact (hw h).elim
    · exact .inl h
    · exact .inr h

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from QuietAlloc.lean
/-! # Every recorded allocation is at column 0

The code's only allocation is the startup's of 512 columns (`tmem_res`), and a 512-column
allocation of a replayable history is at column 0 (`Consistent.alloc512_base`; the history replays
without a fault by `Safe.noTmemResource`). It is the hypothesis of the library's step of a lane at
the allocation (`alloc_quiet_steps`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {m : Mem0}

/-- **Every recorded Tensor Memory allocation is at column 0.** -/
theorem Prog.allocZero (hIn : Top.Inputs P L m) (hp : Pre P L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
    {cta : Nat} {r : Tmem.Pair.Requests} (hr : r ∈ X.tmemHistory cta) (n col : Nat)
    (hact : r.action = .alloc n col) : col = 0 := by
  have hv := ((hX.tmemPair.1 cta).1 r hr).2.2
  have hreq := ((hX.tmemPair.1 cta).1 r hr).2.1
  have hlt := (Tmem.Pair.WarpRequest.event_props hv 0).2.2
  have hl0 := hv.2.2.1 0
  have hreq' : r.own.request = .alloc n := by rw [← hreq, hact]; rfl
  rw [hreq'] at hl0
  have hn : n = 512 := by
    obtain ⟨-, h⟩ := tmem_res (tmem_rows hp hX hFw) hlt hl0 rfl
    rcases h with ⟨-, -, h | h⟩ | ⟨hA, -⟩
    · exact Tmem.Request.alloc.inj h
    · cases h
    · obtain ⟨-, h, -⟩ := wg0_deallocOps hp hX hFw hl0 hA rfl
      cases h
  subst hn
  exact hX.alloc512_base (tmemNoFault_of_safe (Safe.noTmemResource hp hIn hX hFw) cta)
    hr hact

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from QuietIndex.lean
/-! # The index warp's quiet row

Every pc of the index code (2332-2586) holds a quiet instruction, a warp collective with a static
part (the four shuffles 2464, 2467, 2553, 2556), or one of the two waits (2446, 2534), which
cannot fail as a next event and whose polled slot has a final state. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {m : Mem0}

private theorem ix_code_all : (((kernel.code.drop 2332).take 255).zipIdx).all
    (fun p => p.2 + 2332 == 2446 || p.2 + 2332 == 2534 || quietOk p.1.op || collInsB p.1) =
      true := by
  decide +kernel

/-- **The index warp's quiet row.** -/
theorem Prog.indexRow (hIn : Top.Inputs P L m) (hp : Pre P L m) (hpub : Prog.StorePub P L m)
    (X : Execution) : NextRow.Quiet P L m X (MbarRow.IndexAt L) := by
  intro hs hmax g e hpd hrel hn hub hat hf
  obtain ⟨-, hlo, hhi⟩ := hat
  have hX := hmax.1
  have hFw := follow_of hp X hX
  have hnu := V5.Progress.safe_noUb (hs.2 X hX)
  by_cases hw : e.pc = 2446 ∨ e.pc = 2534
  · obtain ⟨ins, hins⟩ : ∃ ins, kernel.code[e.pc]? = some ins :=
      Option.isSome_iff_exists.mp (by rcases hw with h | h <;> rw [h] <;> decide +kernel)
    have hwo : VProgress.waitOp ins.op = true := by
      have : [2446, 2534].all (fun pc => kernel.code[pc]?.all fun i => VProgress.waitOp i.op) =
          true := by decide +kernel
      have h := List.all_eq_true.mp this e.pc (by rcases hw with h | h <;> simp [h])
      rw [hins] at h
      simpa using h
    obtain ⟨l, q, ok, sc, hkd⟩ := next_wait hn hub hins hwo
    obtain ⟨pc, kd⟩ := e
    simp only at hkd hlo hhi hw hf hins
    subst hkd
    have hfin := Prog.objFinal hIn hp hX hrel hn hub (by show 97 < pc; omega) hpd.1
    rcases index_next hp hFw hn hub ⟨hlo, hhi⟩ with ⟨-, b, q', ok', hk⟩ | ⟨-, b, q', ok', hk⟩ |
        ⟨h2585, -⟩ | ⟨hnw, -⟩
    · simp only [Kind.wait.injEq] at hk
      obtain ⟨rfl, -⟩ := hk
      exact index_quietWait hp hFw hmax hnu hpd hrel ⟨hlo, hhi⟩ hn hf (hfin _)
    · simp only [Kind.wait.injEq] at hk
      obtain ⟨rfl, -⟩ := hk
      exact index_quietWait hp hFw hmax hnu hpd hrel ⟨hlo, hhi⟩ hn hf (hfin _)
    · simp only at h2585
      omega
    · exact (hnw l q ok true sc rfl).elim
  · refine Prog.quietColl hIn hp hpub hs hmax hpd hrel hn hub fun ins hins => ?_
    have h := code_scan (a := 2332) (n := 255) (F := fun pc i =>
      pc == 2446 || pc == 2534 || quietOk i.op || collInsB i) ix_code_all e.pc hlo
      (by omega) ins hins
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ((h | h) | h) | h
    · exact (hw (.inl (by omega))).elim
    · exact (hw (.inr (by omega))).elim
    · exact .inl h
    · exact .inr (by simpa [collInsB, CollIns] using h)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from QuietMma.lean
/-! # The MMA warp's quiet row

Every pc of the MMA code (1850-2161) holds a quiet instruction, the election (1853, a warp
collective with the full mask) or one of four waits, which cannot fail as a next event
(`Prog.rowGen`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {m : Mem0}

private theorem mma_code_all : (((kernel.code.drop 1850).take 312).zipIdx).all
    (fun p => decide (p.2 + 1850 ∈ [1931, 1983, 2012, 2107]) || quietOk p.1.op ||
      collInsB p.1) = true := by
  decide +kernel

private theorem mma_wait_ops : [1931, 1983, 2012, 2107].all
    (fun pc => kernel.code[pc]?.any fun i => VProgress.waitOp i.op) = true := by
  decide +kernel

/-- **The MMA warp's quiet row.** -/
theorem Prog.mmaRow (hIn : Top.Inputs P L m) (hp : Pre P L m) (hpub : Prog.StorePub P L m)
    (X : Execution) : NextRow.Quiet P L m X (MbarRow.MmaAt L) :=
  Prog.rowGen hIn hp hpub X (Wp := (· ∈ [1931, 1983, 2012, 2107]))
    (fun {g pc} hat ins hins => by
      obtain ⟨-, hlo, hhi⟩ := hat
      exact Prog.scanOf mma_code_all pc hlo (by omega) ins hins)
    (fun {pc} hw => Prog.waitPcs mma_wait_ops pc hw)
    (fun {g pc l q ok sc} hat hw _ hFw hn => by
      obtain ⟨-, hlo, hhi⟩ := hat
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      have hr : 1853 ≤ pc ∧ pc ≤ 2160 := by omega
      rcases mma_next hp hFw hn (fun f h => by cases h) hr with
        ⟨-, _, hk⟩ | ⟨-, _, hk⟩ | ⟨-, _, _, _, hk⟩ | ⟨-, _, _, _, hk⟩ | ⟨hnw, -⟩
      all_goals first
        | exact (hnw _ _ _ _ _ rfl).elim
        | (simp only [Kind.wait.injEq] at hk; obtain ⟨rfl, -⟩ := hk; exact ⟨_, rfl, by omega⟩))
    (fun {g pc l q ok sc} hat _ hFw hmax hnu hpd hrel hn hf hfin => by
      obtain ⟨-, hlo, hhi⟩ := hat
      exact mma_quietWait hp hFw hmax hnu hpd hrel ⟨hlo, hhi⟩ hn hf hfin)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from QuietStartup.lean
/-! # The startup's quiet row

Every pc of the startup (below 103) holds a quiet instruction, a warp collective (the shuffles 6
and 9, the elections 16 and 31), or the allocation at pc 91, which steps because every recorded
allocation is at column 0 (`Prog.allocZero`). The startup polls no mbarrier. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {m : Mem0}

private theorem st_code_all : (((kernel.code.drop 0).take 103).zipIdx).all
    (fun p => decide (p.2 + 0 ∈ [91]) || quietOk p.1.op || collInsB p.1) = true := by
  decide +kernel

private theorem st_alloc : kernel.code[91]?.all (fun i => VProgress.allocOp i.op) = true := by
  decide +kernel

/-- **The startup's quiet row.** -/
theorem Prog.startupRow (hIn : Top.Inputs P L m) (hp : Pre P L m) (hpub : Prog.StorePub P L m)
    (X : Execution) : NextRow.Quiet P L m X fun _ pc => MbarRow.StartupAt pc := by
  intro hs hmax g e hpd hrel hn hub hat hf
  by_cases h91 : e.pc = 91
  · have hX := hmax.1
    have hFw := follow_of hp X hX
    refine alloc_quiet_steps hp (Prog.nextEnv hp hs hmax) hFw hpd hrel hn hub (fun ins hins => ?_)
      fun hr n col h => Prog.allocZero hIn hp hX hFw hr n col h
    rw [h91] at hins
    simpa [hins] using st_alloc
  · refine Prog.rowGen hIn hp hpub X (At := fun _ pc => MbarRow.StartupAt pc ∧ pc ≠ 91)
      (Wp := (· ∈ ([] : List Nat))) ?_ (fun hw => (List.not_mem_nil hw).elim)
      (fun _ hw => (List.not_mem_nil hw).elim) (fun _ hw => (List.not_mem_nil hw).elim) hs hmax
      hpd hrel hn hub ⟨hat, h91⟩ hf
    intro g pc hat ins hins
    obtain ⟨h103, h91'⟩ := hat
    rcases Prog.scanOf (a := 0) st_code_all pc (Nat.zero_le _)
      (by simp only [MbarRow.StartupAt] at h103; omega) ins hins with h | h | h
    · exact (h91' (by simpa using h)).elim
    · exact .inr (.inl h)
    · exact .inr (.inr h)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from QuietTma.lean
/-! # The TMA warp's quiet row

Every pc of the TMA code (2162-2331) holds a quiet instruction, the election (2165, a warp
collective with the full mask) or one of four waits, which cannot fail as a next event
(`Prog.rowGen`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {m : Mem0}

private theorem tma_code_all : (((kernel.code.drop 2162).take 170).zipIdx).all
    (fun p => decide (p.2 + 2162 ∈ [2205, 2209, 2234, 2245]) || quietOk p.1.op ||
      collInsB p.1) = true := by
  decide +kernel

private theorem tma_wait_ops : [2205, 2209, 2234, 2245].all
    (fun pc => kernel.code[pc]?.any fun i => VProgress.waitOp i.op) = true := by
  decide +kernel

/-- **The TMA warp's quiet row.** -/
theorem Prog.tmaRow (hIn : Top.Inputs P L m) (hp : Pre P L m) (hpub : Prog.StorePub P L m)
    (X : Execution) : NextRow.Quiet P L m X (MbarRow.TmaAt L) :=
  Prog.rowGen hIn hp hpub X (Wp := (· ∈ [2205, 2209, 2234, 2245]))
    (fun {g pc} hat ins hins => by
      obtain ⟨-, hlo, hhi⟩ := hat
      exact Prog.scanOf tma_code_all pc hlo (by omega) ins hins)
    (fun {pc} hw => Prog.waitPcs tma_wait_ops pc hw)
    (fun {g pc l q ok sc} hat _ _ hFw hn => by
      obtain ⟨-, hlo, hhi⟩ := hat
      rcases tma_next hp hFw hn (fun f h => by cases h) ⟨hlo, hhi⟩ with
        ⟨-, _, hk⟩ | ⟨-, _, hk⟩ | ⟨-, _, _, _, hk⟩ | ⟨-, _, _, _, hk⟩ | ⟨hnw, -⟩
      all_goals first
        | exact (hnw _ _ _ _ _ rfl).elim
        | (simp only [Kind.wait.injEq] at hk; obtain ⟨rfl, -⟩ := hk; exact ⟨_, rfl, by omega⟩))
    (fun {g pc l q ok sc} hat _ hFw hmax hnu hpd hrel hn hf hfin => by
      obtain ⟨-, hlo, hhi⟩ := hat
      exact tma_quietWait hp hFw hmax hnu hpd hrel ⟨hlo, hhi⟩ hn hf hfin)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from QuietWg0.lean
/-! # Warpgroup 0's quiet row

Every pc of warpgroup 0's code (103-1841) holds a quiet instruction, a warp collective with a
static part (the elections), one of three waits (264, 272, 1184), or the mode vote at 578. The
waits cannot fail as a next event (`Prog.rowGen`), the vote steps with the other lanes of its
warp (`vote_quiet_steps`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {m : Mem0}

private theorem wg0_code_all : (((kernel.code.drop 103).take 1739).zipIdx).all
    (fun p => decide (p.2 + 103 ∈ [264, 272, 1184, 578]) || quietOk p.1.op ||
      collInsB p.1) = true := by
  decide +kernel

private theorem wg0_wait_ops : [264, 272, 1184].all
    (fun pc => kernel.code[pc]?.any fun i => VProgress.waitOp i.op) = true := by
  decide +kernel

/-- **Warpgroup 0's quiet row.** -/
theorem Prog.wg0Row (hIn : Top.Inputs P L m) (hp : Pre P L m) (hpub : Prog.StorePub P L m)
    (X : Execution) : NextRow.Quiet P L m X (MbarRow.Wg0At L) := by
  intro hs hmax g e hpd hrel hn hub hat hf
  by_cases hv : e.pc = 578
  · have hX := hmax.1
    have hFw := follow_of hp X hX
    have hnu := V5.Progress.safe_noUb (hs.2 X hX)
    have hR := hIn.bar hp X hX hFw
    exact vote_quiet_steps hp (Prog.nextEnv hp hs hmax) hs hFw
      (fun h => Prog.drained hp hpub hs hmax h)
      (vote_rel hp hX hFw hnu fun hg he => by
        obtain ⟨q, h1, h2, -⟩ := bar_group hp hR hg he
        exact ⟨q, h1, h2⟩) hpd hn hub hv
  · refine Prog.rowGen hIn hp hpub X (At := fun g pc => MbarRow.Wg0At L g pc ∧ pc ≠ 578)
      (Wp := (· ∈ [264, 272, 1184])) ?_ (fun {pc} hw => Prog.waitPcs wg0_wait_ops pc hw)
      ?_ ?_ hs hmax hpd hrel hn hub ⟨hat, hv⟩ hf
    · intro g pc hat ins hins
      obtain ⟨⟨-, hlo, hhi⟩, h578⟩ := hat
      rcases Prog.scanOf wg0_code_all pc hlo (by omega) ins hins with h | h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h
        · exact .inl (by simp [h])
        · exact .inl (by simp [h])
        · exact .inl (by simp [h])
        · exact (h578 h).elim
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · intro g pc l q ok sc hat hw hX hFw hn
      obtain ⟨⟨-, hlo, hhi⟩, -⟩ := hat
      rcases wg0_next hp hX hFw hn (fun f h => by cases h) ⟨hlo, hhi⟩ with
        ⟨-, _, hk⟩ | ⟨-, _, hk⟩ | ⟨-, _, hk⟩ | ⟨hnw, -⟩
      all_goals first
        | exact (hnw _ _ _ _ _ rfl).elim
        | (simp only [Kind.wait.injEq] at hk
           obtain ⟨rfl, -⟩ := hk
           exact ⟨_, rfl, by omega⟩)
    · intro g pc l q ok sc hat hw hFw hmax hnu hpd hrel hn hf hfin
      obtain ⟨⟨-, hlo, hhi⟩, -⟩ := hat
      exact wg0_quietWait hp hFw hmax hnu hpd hrel ⟨hlo, hhi⟩ hn hf hfin

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from QuietWg1.lean
/-! # Warpgroup 1's head and idle code: the quiet row

Pcs 1842-1849 (the register request, the shuffle at 1843 that reads the warp index, and the
dispatch) and 2587-2605 (the idle code) hold a quiet instruction or the shuffle, a warp collective
with an immediate static part. The code polls no mbarrier. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {m : Mem0}

private theorem wg1_head_all : (((kernel.code.drop 1842).take 8).zipIdx).all
    (fun p => quietOk p.1.op || collInsB p.1) = true := by
  decide +kernel

private theorem wg1_idle_all : (((kernel.code.drop 2587).take 19).zipIdx).all
    (fun p => quietOk p.1.op || collInsB p.1) = true := by
  decide +kernel

/-- **Warpgroup 1's quiet row.** -/
theorem Prog.wg1Row (hIn : Top.Inputs P L m) (hp : Pre P L m) (hpub : Prog.StorePub P L m)
    (X : Execution) : NextRow.Quiet P L m X (MbarRow.Wg1At L) := by
  intro hs hmax g e hpd hrel hn hub hat hf
  obtain ⟨-, -, hpc⟩ := hat
  refine Prog.quietColl hIn hp hpub hs hmax hpd hrel hn hub fun ins hins => ?_
  have h : quietOk ins.op || collInsB ins = true := by
    rcases hpc with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · exact code_scan (a := 1842) (n := 8) (F := fun _ i => quietOk i.op || collInsB i)
        wg1_head_all e.pc hlo (by omega) ins hins
    · exact code_scan (a := 2587) (n := 19) (F := fun _ i => quietOk i.op || collInsB i)
        wg1_idle_all e.pc hlo (by omega) ins hins
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact .inl h
  · exact .inr (by simpa [collInsB, CollIns] using h)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NextRow.lean
/-! # A released lane steps, or has a next event

`Prog.nextRow`: the `next` row of the progress classes (`NextRow.Next`). A pending released lane
of a maximal execution of a safe launch steps, or its trace extends consistently by an event that
is no undefined behaviour (`next_all`, `Common/Export/NextAll.lean`), given what the lane's
instruction needs of the execution: its facts (`Prog.nextEnv`), every lane's drained stores
(`Prog.drained`), the warp facts (`coll_rel`, `vote_rel`, from every barrier's participant group,
`bar_group`), the allocations at column 0 (`Prog.allocZero`) and the final state of every
mbarrier of the lane's CTA once it has passed barrier 0 (`objects_final`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {m : Mem0}

/-- **A pending released lane steps or has a next event.** -/
theorem Prog.nextRow (hIn : Top.Inputs P L m) (hp : Pre P L m) (hpub : Prog.StorePub P L m)
    (X : Execution) : NextRow.Next P L m X := by
  intro hs hmax g hpd hrel
  have hX := hmax.1
  have hFw := follow_of hp X hX
  have hnu := V5.Progress.safe_noUb (hs.2 X hX)
  have hR := hIn.bar hp X hX hFw
  have hgrp : ∀ {g i pc id : Nat} {cnt : Option Nat} {md : BarMode}, g < L.threads →
      X.get (g, i) = some ⟨pc, .bar id cnt md⟩ →
      ∃ q : Finset Nat, NamedBar.Shape L cnt q id ∧ NamedBar.Sources L X cnt q id :=
    fun hg he => by
      obtain ⟨q, h1, h2, -⟩ := bar_group hp hR hg he
      exact ⟨q, h1, h2⟩
  exact next_all hp (Prog.nextEnv hp hs hmax) hs hFw (fun h => Prog.drained hp hpub hs hmax h)
    (coll_rel hp hX hFw hnu hgrp) (vote_rel hp hX hFw hnu hgrp)
    (fun hr n col hact => Prog.allocZero hIn hp hX hFw hr n col hact)
    (fun f hb => by
      rw [← List.take_length (l := X.tr g)] at hb
      exact objects_final hp hX hFw (hIn.mbar hp X hX hFw) (hIn.initRows hp X hX hFw)
        (hIn.bar0 hp X hX hFw) hpd.1 (.inr ⟨rfl, hrel⟩) hb f)
    hpd hrel

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

end

end
